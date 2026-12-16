/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.E2E.Dsl.CompositionHaltedReds  -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.PrefixRedHalted  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixDynXBounds  -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux  -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.PqxdhSim  -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.PqxdhSimTypes  -- proof-setup: allow-public-import
public import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge  -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.OpQueryE2EBij  -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.OpQueryModelSim  -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.OpQuerySess  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.ReSamp  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedNativeHolesInst  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.Inst1  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.Inst2  -- proof-setup: allow-public-import
import ProofLib.Solvers
import Computational.Proofs.E2E.Dsl.E2EStateRepr
import Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs
import Computational.Proofs.E2E.Dsl.M2Interfaces
import Computational.Proofs.E2E.Dsl.M3Interfaces
import Computational.Proofs.E2E.Dsl.PqxdhSimBranches
import Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind
import Computational.Proofs.E2E.Dsl.RedsHaltedHandleCostLBKi
import Computational.Proofs.E2E.Dsl.StartAndExtSm
import Computational.Proofs.E2E.Dsl.StartAndExtSmAux
import Computational.Proofs.E2E.Dsl.TablesHonest
import Computational.Proofs.ReductionDsl.CostAlg.Work
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.CompMFTable
import Computational.Proofs.WordRAM.Compile.DynSites
import Computational.Proofs.WordRAM.Compile.InlineParsePreKey
import Computational.Proofs.WordRAM.Compile.InlinePartneredInner
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.QueryG
import Computational.Proofs.WordRAM.Compile.Templates.BlobEqW
import Computational.Proofs.WordRAM.DslBitCodecProofs
import Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedPrefixDynXCoreBase
import Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer
import Computational.Proofs.WordRAM.Form1.Composition.HaltedInst
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPhaseWrappers
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedDefs
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSOKD
import Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst
import Computational.Proofs.WordRAM.Form1.Composition.WireBij
import Computational.Proofs.WordRAM.Native.Des
import Computational.Proofs.WordRAM.Native.DesCost
import Computational.Proofs.WordRAM.Native.DesSlope
import Computational.Proofs.WordRAM.Native.Layout
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Native.SessAnsBridge
import Computational.Proofs.WordRAM.Native.SessLay
import Computational.Specifications.Session.PrimOracle

/-!
# Unified Key-Ind, Session-Start, & External-SM `dynX` Regime (`CompRegimeDynXKiStart`)

Untrusted, proofs only (`Computational/Proofs/`). Unifies the former `HaltedPrefixDynXKi` and
`HaltedPrefixDynXStartExt` modules, exposing the four online `dynX` closers consumed by
`HaltedPrefixDynXOnline`:
1. `dynX_prefixKiStepHaltedC_le` (shared `.ki` arm in Stage 1 & Stage 2),
2. `dynX_prefixHandlePre_ctl_le` (Stage-1 `.ctl` arm: `localStartHaltedClampedC` + `promoteSlotKC`),
3. `dynX_prefixHandlePost_ctl_le` (Stage-2 `.ctl` arm: `localStartHaltedClampedC`),
4. `dynX_prefixHandlePost_extSm_le` (Stage-2 promoted-session `extSmStepHaltedC` arm).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.CompRegimeDynXKiStart

open scoped BigOperators
open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec LawfulBitCodec RAMWordWindow)
open _root_.SignalPqxdh (CryptoWellFormedPrimitivesδ HandshakeHdr KeyIndQuery PreKeyBundleInput
  QueryBudget SessionId Setup)
open _root_.SignalPqxdh.Security.Abstract (SetupFits32 SpqrOutBounded)
open _root_.CryptoGames.LibsignalSession (PublicKey)
open CryptoVerification.E2E (Bytes e2eTargetGameCodec)
open CryptoVerification.E2E.Abstract (sessionIOBound)
open CryptoVerification.E2E.Costed (E2ESessionTag e2eOps e2ePureOps e2eSig)
open CryptoVerification.E2E.Costed renaming e2eSessionTargetIface → e2eSessIf
open CryptoVerification.E2E.RAM (BhG ModelPrimArgs SessG)
open _root_.ReductionDsl (AtomicPqxdhOp AtomicPureOp AtomicSort B BV256 Comp Env Expr Iface Ops
  PB Sig Ty U32 U8 Var atomicE2EOps atomicPureOps atomicSig bits bundleT bundleV drKeyT
  e2eSessionTargetIface hdrT hdrV keyIndQT keyIndQenc keyIndRT prefixCtxT sidT sidV smQT smQenc)
open Computational.Proofs.E2E.Dsl.CompositionHaltedReds (prefixSubprogramsHalted redsHalted)
open Computational.Proofs.E2E.Dsl.E2EStateRepr (bhBaseMirrorE bhDrvAcceptIkOkE bhDrvInitiateIkOkE
  bhDrvKiQueryOkE bhE2EMirrorE bhNoOpkRespPromotedE bhOpkRespPromotedE drvBase drvConsumedOpks
  drvCorrPrins drvRevSpks e2eDrvStateTy e2eInstMetaTy e2eMirrorBaseTy e2eMirrorPrinEntryTy
  kiQueryOkE kqAsAcceptOPK? kqAsCorruptIK? kqAsGenOPK? kqAsGenSPK? kqAsInitPrin?
  kqAsInitiateNoOPK? kqAsInitiateOPK? kqAsRevealSpkSk? kqInitSend? kqR1 kqR10 kqR11 kqR12 kqR2
  kqR3 kqR4 kqR5 kqR6 kqR7 kqR8 kqR9 krAsAcceptFreshResp? krAsBundleResp? krAsCorrResp?
  krAsDrKeyResp? krAsHdrResp? krAsInitPrinResp? krAsPkResp? krAsSpkSkResp? krR1 krR2 krR3 krR4
  krR5 krR6 krR7 krR8 krR9 mbBundles mbOpks mbPrins mbSends optSumLeft? optSumRight? optZipE
  sumLeft? sumRight?)
open Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs (drvTy extSmStepHaltedC
  initKemFailSessionTrackE2EE initKemTrackE2EE initV1BraidStE2EE kiStepBodyClampedC
  kiStepHaltedClampedC localStartBodyClampedC localStartHaltedClampedC promoteSlotKHaltedC
  sessHTy)
open Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux (castComp castExpr lift1Comp
  liftE2EExpr liftE2EOp liftE2EOp_cod liftE2EOp_dom liftSamp liftSessionComp liftSessionTag
  snocAtomicE)
open Computational.Proofs.E2E.Dsl.M3Interfaces (defaultPrefixCtxE drvSetStE e2eModelInstTy
  respNotRevealedE)
open Computational.Proofs.E2E.Dsl.PqxdhSimBranches (acceptNoOpkBFuel acceptOpkBFuel corruptBFuel
  genOpkBFuel genSpkBFuel initPrin1KeyBFuel initiateCFuel initiateNoOpkBFuel initiateOpkBFuel
  natEqE registerB revealBFuel revealSpkBFuel ro1KeyRealB testBFuel)
open Computational.Proofs.E2E.Dsl.PqxdhSimTypes (Ext acceptKeysC anyMV bePqPk bePqSk beSpkPk
  beSpkSk bindV bndIkB bndOpkB bndPqB bndPqSig bndSpkB bndSpkSig buildSecretsE caseOptV
  checkProvCFuel checkSeenEFuel dhNonZeroE dhOptNonZeroE e2eInitiatorEntryTy e2eKeyIndStateTy
  e2eOpkEntryTy e2ePrincipalEntryTy e2eRespEntryTy e2eSpkBundleEntryTy eAny eCaseOpt eCaseSum
  eFind eLet encECWideE findHonestCFuel finValE hdrEkA hdrIkA hdrKemCt honestPeerCFuel isAdvRegC
  isGameOpkCFuel isGameSpkCFuel isSomeE isTestableEFuel koskBundleOkCFuel koskSenderOkCFuel letV
  mkStepAPqxdhHooks nat2EqE nat3EqE nat4EqE oePk oeSk optEqByE optMapE optPb32EqE optPow8C
  optPu32EqE orE partnerC partnerRandKeyCFuel peIkPk peSec0 peSecSign rBundleE rDrKeyE rNoneE
  rSpkSkE recordRespCFuel resolveSigPkCFuel rsE sBytes32C sDrKey96C sKemKeyGenC sRandom64C
  setAcceptNoOpkE setAcceptOpkE setRespE setSessE sidEqE sidKeyE stOpk stPrin stResp stSeen
  stSess stSpk v zero32E)
open Computational.Proofs.E2E.Dsl.PrefixRedHalted (drvHaltedTy prefixHandlePostHalted
  prefixHandlePreHalted prefixKiStepHaltedC prefixRedHalted)
open Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind (onlineClampedBudget)
open Computational.Proofs.E2E.Dsl.StartAndExtSm (bhE2EDrvInstCleanE bhE2EInstIkACorrE corrTblE
  extSmStepC filterDeliverE filterInjectE filterSmQueryE forwardExtSmC isBobAcceptSmRE
  isBobRecvSmQE mkDeliverSmQE mkInjectSmQE promoteSlotKC promoteSlotKE)
open Computational.Proofs.E2E.Dsl.TablesHonest (cost_e2eCryptoOp cost_e2ePureOp e2eCryptoOp
  e2ePureOp)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (liftCtx liftTy liftVar)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork)
open Computational.Proofs.ReductionDsl.OpQuery (Iface.addRest OpQTbl liftC qFree withOpQ)
open Computational.Proofs.ReductionDsl.OpQueryE2EBij (e2eIface e2eRawTbl modelRawTbl pqxdhRawEnc
  pqxdhRawEntry)
open Computational.Proofs.ReductionDsl.OpQueryModelSim (modelE)
open Computational.Proofs.ReductionDsl.OpQuerySess (noStbl)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_bytes_len)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compSz encode_publicKey_length)
open Computational.Proofs.WordRAM.Compile.DynSites (dynX)
open Computational.Proofs.WordRAM.Compile.QueryG (regQ)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampC)
open Computational.Proofs.WordRAM.DslBitCodecProofs (encode_nat_length encode_nat_length_le)
open Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedPrefixDynXCoreBase (OpFreeExpr
  exprWork_eq_zero_of_opFree qFree_of_opFree)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer (e2eOpCod_adm e2eOpCod_layK_le
  e2eOpGuardCap e2eOpRawExt e2eOpSer e2eOpSer_bits e2eOpSer_time_le isDynAnsE2EOp isPow8E2EOp
  layKB layK_sLay_le pqxdhOpDomSer_time_le prefixLiftQueryCode)
open Computational.Proofs.ReductionDsl.OpQueryE2E renaming pqxdhQ → pqQ
open Computational.Proofs.WordRAM.Form1.Composition.HaltedNativeHolesInst renaming
  PrefixLiftQueryCodecSpec → PLQCS
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPhaseWrappers (two_pow_28_le_sessionIOBound)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixDynXBounds (CSpec CSpecE2E
  DrKeyShort E2EComp E2EExpr ESpec ESpecE2E HdrShort InitEntryShort Pow8CodecOK PrefixTrackAInv
  RespEntryShort WSpec bundle32OkProp_initiateNoOPK_iff bundle32OkProp_initiateOPK_iff
  castExpr_eq_self cspecE2E_bind cspecE2E_caseOptV cspecE2E_elim cspecE2E_ite cspecE2E_ite_max
  cspecE2E_letV_opFree cspecE2E_ret_opFree cspecE2E_ret_opFree_le cspec_bind cspec_caseOpt_max
  cspec_caseSum cspec_caseSum_opFree cspec_ite_opFree cspec_let_opFree cspec_lift1Comp
  cspec_query cspec_reSamp_cast_sample cspec_ret cspec_sample_noStbl env_get_succ env_get_zero
  especE2E_and especE2E_bv256ToPbytes32 especE2E_cons especE2E_eAny especE2E_eCaseOpt
  especE2E_eCaseSum_max especE2E_eFind especE2E_eMap especE2E_eqN especE2E_fst
  especE2E_idKeyOfPbytes especE2E_ite_opFree especE2E_not especE2E_orE especE2E_pbytesCat_short
  especE2E_pbytesCons1568_wire especE2E_pbytesCons_short especE2E_pbytesLit32
  especE2E_pbytesWiden_short especE2E_snd especE2E_some especE2E_u32OfNat espec_caseOpt_max
  espec_caseOpt_opFree espec_castExpr espec_cast_op espec_cons espec_guardQ_binary espec_ite
  espec_letE_opFree espec_opFree espec_opFree_true espec_op_some espec_pair espec_qFree espec_snd
  foldrX_le_const lift_eval_v_cons lift_eval_v_refl pow8CodecOK_inst qFree_castExpr siteDInl
  siteDInlR siteDPureE2E tightLiftSiteD0 tightPureOpW tightPureOpW_finVal_le
  tightPureOpW_pbytesTakeK_le tightSiteD)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixDynXBounds renaming
  especE2E_opFree_true → eOFT, especE2E_opFree → eOF, especE2E_pairT → ePrT,
  especE2E_andT → eAndT, especE2E_pbytesEq_pair_left → ePbL, especE2E_pbytesEq_pair_right → ePbR,
  especE2E_pbytesEq_short → ePbS, especE2E_eqNT → eEqNT, especE2E_notT → eNotT,
  especE2E_iteT → eIteT, especE2E_pairConj → ePrC, especE2E_someT → eSomeT,
  especE2E_consT → eConsT, especE2E_leT → eLeT, especE2E_le → eLe, especE2E_mono → eMono,
  cspecE2E_leT → cLeT, cspecE2E_le → cLe, cspecE2E_mono → cMono, cspecE2E_bindV → cBind,
  cspecE2E_letV → cLet, cspecE2E_ret → cRet, especE2E_pair → ePr, especE2E_finVal → eFv,
  especE2E_finEq → eFinEq, especE2E_pu32Eq → eU32Eq, especE2E_pu32OfNat32 → eU32N,
  especE2E_pu32ToNat → eU32ToN, especE2E_u32Lit → eU32Lit, especE2E_eCaseSum_opFree → eSumOF,
  especE2E_eLet_opFree → eLetOF, especE2E_eCaseOpt_max → eOptM, especE2E_eCaseOpt_opFree → eOptOF,
  especE2E_eAny_opFree → eAnyOF, especE2E_eFind_opFree → eFindOF, especE2E_eLet → eLetE,
  especE2E_opFree_list → eOFL, especE2E_opFree_mem → eOFM, especE2E_pureOp → ePure,
  especE2E_pow8_tight → ePow8T, especE2E_pbytesLen_wire → ePbLenW, especE2E_pbytesLen32 → ePbLen32,
  especE2E_pbytesToBv256 → ePbBv, especE2E_inlT → eInlT, especE2E_inrT → eInrT,
  cspecE2E_anyMV → cAnyMV, cspecE2E_findMV → cFindMV, cspecE2E_caseOptV_max → cOptM,
  cspecE2E_ite_opFree → cIteOF, cspecE2E_caseOptV_opFree → cOptOF, cspecE2E_caseSumV_opFree → cSumOF
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedDefs (Bundle32OkProp)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSOKD (PrefixExecSigmaTy
  prefixLiftQueryCode_XQ_sess_tight_le)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst (hwFour)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst renaming
  prefixLiftQueryCodecSpecInst → qcsInst
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.Inst2 (e2eSessionWireBijR isNonHmacE2EOp
  prefixLiftIface prefixWireBij)
open Computational.Proofs.WordRAM.Form1.Composition.Inst2 renaming
  e2eSessionTargetIfaceR → sessIfaceR, e2eSessionReSampFn → sessReSamp
open Computational.Proofs.WordRAM.Native.DesCost (layK ndesTD)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (adm_noTbl)
open Computational.Proofs.WordRAM.Native.SessLay (sLay)

private abbrev EPB {ℓ : ℕ} := @CryptoVerification.E2E.Costed.PB ℓ
private abbrev EFinT {ℓ : ℕ} := @CryptoVerification.E2E.Costed.FinT ℓ
private abbrev EPU32 {ℓ : ℕ} := @CryptoVerification.E2E.Costed.PU32 ℓ
private abbrev EBV256 {ℓ : ℕ} := @CryptoVerification.E2E.Costed.BV256 ℓ
private abbrev EBundleT {ℓ : ℕ} := @CryptoVerification.E2E.Costed.bundleT ℓ
private abbrev EHdrT {ℓ : ℕ} := @CryptoVerification.E2E.Costed.hdrT ℓ
private abbrev EDrKeyT {ℓ : ℕ} := @CryptoVerification.E2E.Costed.drKeyT ℓ
private abbrev EKiQT {ℓ : ℕ} := @CryptoVerification.E2E.Costed.keyIndQT ℓ
private abbrev EKiRT {ℓ : ℕ} := @CryptoVerification.E2E.Costed.keyIndRT ℓ
private abbrev ESidT {ℓ : ℕ} := @CryptoVerification.E2E.Costed.sidT ℓ

private abbrev H0 (ℓ : ℕ) {Pt : Type} (MP : ModelPrimArgs ℓ Pt) :=
  mkStepAPqxdhHooks ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT (e2eSessIf ℓ)

local macro "ev_dsimp" : tactic => `(tactic|
  dsimp only [v, Ext.wk, Ext.step, Ext.refl, liftE2EExpr, liftCtx, liftVar, Expr.eval,
    lift_eval_v_cons, lift_eval_v_refl, Env.get, HaltedPrefixDynXBounds.env_get_zero,
    HaltedPrefixDynXBounds.env_get_succ])

local macro "ev_dsimp" "at" hs:ident+ : tactic => `(tactic|
  dsimp only [v, Ext.wk, Ext.step, Ext.refl, liftE2EExpr, liftCtx, liftVar, Expr.eval,
    lift_eval_v_cons, lift_eval_v_refl, Env.get, HaltedPrefixDynXBounds.env_get_zero,
    HaltedPrefixDynXBounds.env_get_succ] at $hs:ident*)

/-! ## §1. Wire-Length Lemmas, Lifted `ESpecE2E` / `CSpecE2E` Combinators, & `AtomicPqxdhOp` Specs -/

private theorem p32_val : (32 : ℕ+).val = 32 := rfl

private theorem sessionIOBound_ge_pow23 (ℓ qep n : ℕ) : 2 ^ 23 ≤ sessionIOBound ℓ qep n := by
  bound_solve [sessionIOBound]

local macro "ki_wire_tac" : tactic => `(tactic| (
  change (false :: false :: BitCodec.encode _).length ≥ _
  delta SignalPqxdh.NativeCodecs.instBitCodecKeyIndQuery
  simp only [SignalPqxdh.NativeCodecs.enc, List.length_cons, List.length_append, encode_bytes_len]
  bound_solve))

private theorem encode_bundle_fields_le (bnd : PreKeyBundleInput) :
    9 * bnd.spkSig.length + 9 * bnd.pqspkB.length + 9 * bnd.pqspkSig.length ≤ (BitCodec.encode bnd).length := by
  delta SignalPqxdh.NativeCodecs.instBitCodecPreKeyBundleInput
  simp only [SignalPqxdh.NativeCodecs.enc, List.length_append, encode_bytes_len]; bound_solve

private theorem encode_hdr_fields_le (hdr : HandshakeHdr) :
    9 * hdr.ikAPk.length + 9 * hdr.ekAPk.length + 9 * hdr.kemCt.length ≤ (BitCodec.encode hdr).length := by
  delta SignalPqxdh.NativeCodecs.instBitCodecHandshakeHdr
  simp only [SignalPqxdh.NativeCodecs.enc, List.length_append, encode_bytes_len]; bound_solve

private theorem hite_some_left {α : Type} {P : Prop} [Decidable P] {x v : α}
    (h : (if P then some x else none) = some v) : x = v := by
  by_cases hP : P <;> simp only [hP, ↓reduceIte] at h
  · injection h
  · cases h

private theorem tightPureOpW_ghostStateJoin_init_le (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (w : ℕ)
    (isB : Bool) (ver : BitVec 32) (locId : (_root_.ReductionDsl.IdKey (ℓ := ℓ) (Pt := Pt)).denote)
    (remId? : Option (_root_.ReductionDsl.IdKey (ℓ := ℓ) (Pt := Pt)).denote)
    (rk : BitVec 256) (prevCtr : BitVec 32) (pend : Bool)
    (cEps : List ℕ) (hcEps : cEps = [] ∨ cEps = [0])
    (sc? : Option (_root_.ReductionDsl.drSenderChainT (ℓ := ℓ) (Pt := Pt)).denote)
    (rcs : List (_root_.ReductionDsl.drRecvChainT (ℓ := ℓ) (Pt := Pt)).denote)
    (hrcs : rcs = [] ∨ ∃ pk ck?, rcs = [(pk, (ck?, []))])
    (pqSt : Bytes) (hpq : pqSt.length ≤ 8200) :
    tightPureOpW ℓ Pt w .ghostStateJoin
      (isB, (ver, (locId, (remId?, (rk, (prevCtr, (pend, (0, (cEps, (sc?, (rcs, pqSt))))))))))) ≤
      1200000 := by
  have hb0 : bits 0 = 1 := rfl
  rcases remId? with _ | _ <;> rcases sc? with _ | ⟨⟨_, _⟩, ⟨_, _⟩⟩ <;>
  rcases hcEps with rfl | rfl <;> rcases hrcs with rfl | ⟨pk0, (_ | ⟨_, _⟩), rfl⟩ <;>
  { dsimp only [tightPureOpW, compSz, atomicPureOps, AtomicPureOp.cost, AtomicPureOp.dom,
      AtomicPureOp.cod, AtomicPureOp.eval, Ops.ioW, Ty.io, Sig.io, atomicSig,
      _root_.ReductionDsl.AtomicSort.io, _root_.ReductionDsl.ghostPartsT,
      _root_.ReductionDsl.drSenderChainT, _root_.ReductionDsl.drRecvChainT,
      U32, B, BV256, _root_.ReductionDsl.PK, _root_.ReductionDsl.IdKey, p32_val,
      _root_.ReductionDsl.ghostStIo, _root_.ReductionDsl.ghostJoinEval,
      List.take, List.map, List.sum, List.foldr, Option.map]
    simp only [hb0, show 1 / 256 = 0 from rfl]; bound_solve }

section LiftedCombinators

variable {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt]
  {ℓ w : ℕ} {MP : ModelPrimArgs ℓ Pt} {hWin : RAMWordWindow w} {capS : ℕ}
  {qcs : PLQCS ℓ MP w (hwPos hWin) capS}
  {Γ : List (Ty (e2eSig ℓ))} {ρ : Env (liftCtx (Pt := Pt) Γ)}

local notation "EE" => ESpecE2E ℓ w MP hWin qcs
local notation "CE" => CSpecE2E ℓ w MP hWin qcs
local notation "Ex" => E2EExpr ℓ MP
local notation "Cp" => E2EComp ℓ MP
local notation "LF" => liftE2EExpr (Pt := Pt)
local notation "LT" => liftTy (Pt := Pt)
local notation "Tr" => (fun _ => True)

private theorem ofT {t : Ty (e2eSig ℓ)} {e : Ex Γ t}
    (hof : OpFreeExpr (LF e) = true := by rfl) : EE e ρ Tr 0 :=
  eOFT (hWin := hWin) (qcs := qcs) hof

private theorem retOF_le {t : Ty (e2eSig ℓ)} {e : Ex Γ t} {B : ℕ}
    (hof : OpFreeExpr (LF e) = true := by rfl) : CE (.ret e) ρ Tr B :=
  cspecE2E_ret_opFree_le (hWin := hWin) (qcs := qcs) hof

private theorem retOF0 {t : Ty (e2eSig ℓ)} {e : Ex Γ t}
    (hof : OpFreeExpr (LF e) = true := by rfl) : CE (.ret e) ρ Tr 0 :=
  cspecE2E_ret_opFree (hWin := hWin) (qcs := qcs) hof

private theorem retNone0 {a : Ty (e2eSig ℓ)} {P : (LT a).denote → Prop} :
    CE (.ret (.none : Ex Γ (.opt a))) ρ (fun o => ∀ x ∈ o, P x) 0 :=
  cRet (eOF rfl (fun _ h => nomatch h))

private theorem cspecE2E_ite_sub {t : Ty (e2eSig ℓ)} {b : Ex Γ .bool} {c d : Cp Γ t}
    {Qb : Bool → Prop} {Q : (LT t).denote → Prop} {Bb B : ℕ}
    (hb : EE b ρ Qb Bb) (hBb : Bb ≤ B) (hc : Qb true → CE c ρ Q (B - Bb))
    (hd : Qb false → CE d ρ Q (B - Bb)) : CE (.ite b c d) ρ Q B :=
  cLe (cspecE2E_ite hb hc hd) (Nat.add_sub_of_le hBb).le

private theorem cLetO {a b : Ty (e2eSig ℓ)} {e : Ex Γ a} {k : Var (a :: Γ) a → Cp (a :: Γ) b}
    {Qa : (LT a).denote → Prop} {Q : (LT b).denote → Prop} {B : ℕ}
    (he : OpFreeExpr (LF e) = true) (hQa : Qa ((LF e).eval ρ))
    (hk : ∀ x, Qa x → CE (k .zero) (.cons x ρ) Q B) : CE (letV e k) ρ Q B :=
  cLe (cLet (eOF he hQa) hk) (Nat.zero_add B).le

private theorem cIte0 {t : Ty (e2eSig ℓ)} {b : Ex Γ .bool} {c d : Cp Γ t}
    {Qb : Bool → Prop} {Q : (LT t).denote → Prop} {Bb B : ℕ}
    (hb : EE b ρ Qb Bb) (hc : Qb true → CE c ρ Q 0)
    (hd : Qb false → CE d ρ Q B) : CE (.ite b c d) ρ Q (Bb + B) :=
  cspecE2E_ite hb (fun h => cLe (hc h) (Nat.zero_le B)) hd

private theorem cIteO0 {t : Ty (e2eSig ℓ)} {b : Ex Γ .bool} {c d : Cp Γ t}
    {Q : (LT t).denote → Prop} {B : ℕ} (hb : OpFreeExpr (LF b) = true := by rfl)
    (hc : CE c ρ Q 0) (hd : CE d ρ Q B) : CE (.ite b c d) ρ Q B :=
  cLe (cIte0 (eOFT hb) (fun _ => hc) (fun _ => hd)) (Nat.zero_add B).le

private theorem cOpt0 {a t : Ty (e2eSig ℓ)} {e : Ex Γ (.opt a)}
    {n : Cp Γ t} {s : Var (a :: Γ) a → Cp (a :: Γ) t}
    {Qe : Option (LT a).denote → Prop} {Q : (LT t).denote → Prop} {Be B : ℕ}
    (he : EE e ρ Qe Be) (hn : Qe none → CE n ρ Q 0)
    (hs : ∀ v0, Qe (some v0) → CE (s .zero) (.cons v0 ρ) Q B) : CE (caseOptV e n s) ρ Q (Be + B) :=
  cspecE2E_caseOptV he (fun h => cLe (hn h) (Nat.zero_le B)) hs

private theorem cOptO0 {a t : Ty (e2eSig ℓ)} {e : Ex Γ (.opt a)}
    {n : Cp Γ t} {s : Var (a :: Γ) a → Cp (a :: Γ) t}
    {P : (LT a).denote → Prop} {Q : (LT t).denote → Prop} {B : ℕ}
    (he : OpFreeExpr (LF e) = true) (hP : ∀ x ∈ (LF e).eval ρ, P x)
    (hn : CE n ρ Q 0) (hs : ∀ v0, P v0 → CE (s .zero) (.cons v0 ρ) Q B) : CE (caseOptV e n s) ρ Q B :=
  cLe (cOpt0 (eOFM he hP) (fun _ => hn) (fun v0 hv0 => hs v0 (hv0 v0 rfl))) (Nat.zero_add B).le

private theorem eLetO {a b : Ty (e2eSig ℓ)} {e : Ex Γ a} {k : Var (a :: Γ) a → Ex (a :: Γ) b}
    {Qa : (LT a).denote → Prop} {Q : (LT b).denote → Prop} {B : ℕ}
    (he : OpFreeExpr (LF e) = true) (hQa : Qa ((LF e).eval ρ))
    (hk : ∀ x, Qa x → EE (k .zero) (.cons x ρ) Q B) : EE (eLet e k) ρ Q B :=
  eLe (eLetE (eOF he hQa) hk) (Nat.zero_add B).le

private theorem eOptO0 {a t : Ty (e2eSig ℓ)} {e : Ex Γ (.opt a)}
    {n : Ex Γ t} {s : Var (a :: Γ) a → Ex (a :: Γ) t}
    {P : (LT a).denote → Prop} {Q : (LT t).denote → Prop} {B : ℕ}
    (he : OpFreeExpr (LF e) = true) (hP : ∀ x ∈ (LF e).eval ρ, P x)
    (hn : EE n ρ Q 0) (hs : ∀ v0, P v0 → EE (s .zero) (.cons v0 ρ) Q B) : EE (eCaseOpt e n s) ρ Q B :=
  eLe (especE2E_eCaseOpt (eOFM he hP)
    (fun _ => eLe hn (Nat.zero_le B)) (fun v0 hv0 => hs v0 (hv0 v0 rfl))) (Nat.zero_add B).le

private theorem eFindM {a : Ty (e2eSig ℓ)} (K Bp : ℕ) {ls : Ex Γ (.list a)}
    {p : Var (a :: Γ) a → Ex (a :: Γ) .bool} {P : (LT a).denote → Prop}
    (hls : OpFreeExpr (LF ls) = true) (hP : ∀ e ∈ (LF ls).eval ρ, P e)
    (hp : ∀ e, P e → EE (p .zero) (.cons e ρ) Tr Bp) : EE (eFind K ls p) ρ (fun o => ∀ e ∈ o, P e) (K * Bp) :=
  eLe (especE2E_eFind K (Ql := fun xs => ∀ e ∈ xs, P e) (Bp := Bp)
    (eOFL hls hP) (fun _ hxs e he => hp e (hxs e (List.mem_of_mem_take he)))
    (fun _ hxs => ⟨(fun _ h => nomatch h), fun v0 hv0 e he => by
      cases he; exact hxs v0 (List.mem_of_mem_take hv0)⟩)) (Nat.zero_add _).le

private theorem eAnyO {a : Ty (e2eSig ℓ)} (K Bp : ℕ) {ls : Ex Γ (.list a)}
    {p : Var (a :: Γ) a → Ex (a :: Γ) .bool} {P : (LT a).denote → Prop}
    (hls : OpFreeExpr (LF ls) = true) (hP : ∀ e ∈ (LF ls).eval ρ, P e)
    (hp : ∀ e, P e → EE (p .zero) (.cons e ρ) Tr Bp) : EE (eAny K ls p) ρ Tr (K * Bp) :=
  eLe (especE2E_eAny K (Ql := fun xs => ∀ e ∈ xs, P e) (Bp := Bp)
    (eOFL hls hP) (fun _ hxs e he => hp e (hxs e (List.mem_of_mem_take he)))) (Nat.zero_add _).le

private theorem eLen32 {xE : Ex Γ (EPB 32)} {L : ℕ}
    (hx : OpFreeExpr (LF xE) = true) (hL : 9 * ((LF xE).eval ρ).length ≤ L) :
    EE (natEqE (e2ePureOp (.pbytesLen 32) xE) (.nat 32)) ρ
      (fun b => b = true → ((LF xE).eval ρ).length = 32) (12 * L + 120000) :=
  eLe (especE2E_eqN (ePbLenW 32 (by decide) (L := L) (P0 := fun x => x = (LF xE).eval ρ)
      (eOF hx ⟨hL, rfl⟩)) (eOF (e := (.nat 32)) rfl (Q := fun y => y = 32) rfl)
    (fun _ _ ⟨_, hx1, hx2⟩ hy ht => by cases hx1; cases hy; cases hx2; exact of_decide_eq_true ht))
    (by omega)

private theorem eAndR {a b : Ex Γ .bool} {P : Prop} {Ba Bb : ℕ}
    (ha : EE a ρ Tr Ba) (hb : EE b ρ (fun v => v = true → P) Bb) :
    EE (.and a b) ρ (fun v => v = true → P) (Ba + Bb) :=
  especE2E_and ha hb (fun _ _ _ h2 ht => h2 (Bool.and_eq_true_iff.1 ht).2)

private theorem eAndB {a b : Ex Γ .bool} {P Q : Prop} {Ba Bb : ℕ}
    (ha : EE a ρ (fun v => v = true → P) Ba) (hb : EE b ρ (fun v => v = true → Q) Bb) :
    EE (.and a b) ρ (fun v => v = true → P ∧ Q) (Ba + Bb) :=
  especE2E_and ha hb (fun _ _ h1 h2 ht =>
    let ⟨ht1, ht2⟩ := Bool.and_eq_true_iff.1 ht; ⟨h1 ht1, h2 ht2⟩)

private theorem eNotF {a : Ex Γ .bool} {P : Prop} {Ba : ℕ}
    (ha : EE a ρ (fun v => v = true → P) Ba) : EE (.not a) ρ (fun v => v = false → P) Ba :=
  especE2E_not ha (fun b hb hf => match b, hb, hf with | true, hb, _ => hb rfl)

private theorem eIteQ {t : Ty (e2eSig ℓ)} {c : Ex Γ .bool} {a b : Ex Γ t}
    {Q : (LT t).denote → Prop} {Bc Ba Bb : ℕ}
    (hc : EE c ρ Tr Bc) (ha : True → EE a ρ Q Ba) (hb : True → EE b ρ Q Bb) :
    EE (.ite c a b) ρ Q (Bc + max Ba Bb) :=
  espec_ite hc (ha trivial) (hb trivial) (fun _ _ h => h) (fun _ _ h => h)

private theorem eFstT {t₁ t₂ : Ty (e2eSig ℓ)} {e : Ex Γ (.prod t₁ t₂)} {Q : (LT (.prod t₁ t₂)).denote → Prop} {B : ℕ}
    (he : EE e ρ Q B) : EE (.fst e) ρ Tr B := especE2E_fst he fun _ _ => trivial

private theorem eSndT {t₁ t₂ : Ty (e2eSig ℓ)} {e : Ex Γ (.prod t₁ t₂)} {Q : (LT (.prod t₁ t₂)).denote → Prop} {B : ℕ}
    (he : EE e ρ Q B) : EE (.snd e) ρ Tr B := especE2E_snd he fun _ _ => trivial

private theorem eFindT {a : Ty (e2eSig ℓ)} (K Bp : ℕ) {ls : Ex Γ (.list a)}
    {p : Var (a :: Γ) a → Ex (a :: Γ) .bool} (hls : OpFreeExpr (LF ls) = true)
    (hp : ∀ e, EE (p .zero) (.cons e ρ) Tr Bp) : EE (eFind K ls p) ρ Tr (K * Bp) :=
  eLeT (eFindM K Bp hls (P := Tr) (fun _ _ => trivial) fun e _ => hp e) le_rfl

private theorem cCaseOptM {a t : Ty (e2eSig ℓ)} {e : Ex Γ (.opt a)} {n : Cp Γ t} {s : Cp (a :: Γ) t}
    {Qe : Option (LT a).denote → Prop} {Q : (LT t).denote → Prop} {Be Bn Bs : ℕ}
    (he : EE e ρ Qe Be) (hn : Qe none → CE n ρ Q Bn) (hs : ∀ v0, Qe (some v0) → CE s (.cons v0 ρ) Q Bs) :
    CE (.caseOpt e n s) ρ Q (Be + max Bn Bs) := cspec_caseOpt_max he hn hs

private theorem eCaseOptM {a t : Ty (e2eSig ℓ)} {e : Ex Γ (.opt a)} {n : Ex Γ t} {s : Ex (a :: Γ) t}
    {Qe : Option (LT a).denote → Prop} {Q : (LT t).denote → Prop} {Be Bn Bs : ℕ}
    (he : EE e ρ Qe Be) (hn : Qe none → EE n ρ Q Bn) (hs : ∀ v0, Qe (some v0) → EE s (.cons v0 ρ) Q Bs) :
    EE (.caseOpt e n s) ρ Q (Be + max Bn Bs) := espec_caseOpt_max he hn hs

private theorem ePrS {t₁ t₂ : Ty (e2eSig ℓ)} {a : Ex Γ t₁} {b : Ex Γ t₂}
    {Qa : (LT t₁).denote → Prop} {Qb : (LT t₂).denote → Prop} {Ba Bb : ℕ}
    (ha : EE a ρ Qa Ba) (hb : EE b ρ Qb Bb) : EE (.pair a b) ρ (fun p => Qb p.2) (Ba + Bb) :=
  ePr ha hb fun _ _ _ h => h

private theorem eEq32L {a b : Ex Γ (EPB 32)} {Qb : SignalPqxdh.Bytes → Prop} {Ba Bb : ℕ}
    (ha : EE a ρ (fun x => x.length ≤ 32) Ba) (hb : EE b ρ Qb Bb) :
    EE (e2ePureOp (.pbytesEq 32 32) (.pair a b)) ρ Tr (Ba + Bb + 3500) :=
  ePbL 32 32 (cap := 32) (by decide) ha hb

private theorem eEq32R {a b : Ex Γ (EPB 32)} {Qa : SignalPqxdh.Bytes → Prop} {Ba Bb : ℕ}
    (ha : EE a ρ Qa Ba) (hb : EE b ρ (fun y => y.length ≤ 32) Bb) :
    EE (e2ePureOp (.pbytesEq 32 32) (.pair a b)) ρ Tr (Ba + Bb + 3500) :=
  ePbR 32 32 (cap := 32) (by decide) ha hb

private theorem eEq1568L {a b : Ex Γ (EPB 1568)} {Qb : SignalPqxdh.Bytes → Prop} {Ba Bb : ℕ}
    (ha : EE a ρ (fun x => x.length ≤ 1568) Ba) (hb : EE b ρ Qb Bb) :
    EE (e2ePureOp (.pbytesEq 1568 1568) (.pair a b)) ρ Tr (Ba + Bb + 3500) :=
  ePbL 1568 1568 (cap := 1568) (by decide) ha hb

private theorem eEq1568R {a b : Ex Γ (EPB 1568)} {Qa : SignalPqxdh.Bytes → Prop} {Ba Bb : ℕ}
    (ha : EE a ρ Qa Ba) (hb : EE b ρ (fun y => y.length ≤ 1568) Bb) :
    EE (e2ePureOp (.pbytesEq 1568 1568) (.pair a b)) ρ Tr (Ba + Bb + 3500) :=
  ePbR 1568 1568 (cap := 1568) (by decide) ha hb

private theorem eTgetT {t : Ty (e2eSig ℓ)} {tE : Ex Γ (.tbl t)} {iE : Ex Γ .nat}
    {Qt : (ℕ → (LT t).denote) → Prop} {Qi : ℕ → Prop} {Bt Bi : ℕ}
    (ht : EE tE ρ Qt Bt) (hi : EE iE ρ Qi Bi) : EE (.tget tE iE) ρ Tr (Bt + Bi) :=
  espec_guardQ_binary (fun t i => .tget t i) (fun t i => t i) rfl
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) ht hi (fun _ _ _ _ => trivial)

private theorem especE2E_defaultPrefixCtxE :
    EE (defaultPrefixCtxE (ℓ := ℓ) (Pt := Pt)) ρ Tr 410000 := by
  dsimp only [defaultPrefixCtxE]
  exact eLe (ePrT (especE2E_idKeyOfPbytes (especE2E_pbytesLit32 [] (by decide)))
    (ePrT (especE2E_idKeyOfPbytes (especE2E_pbytesLit32 [] (by decide)))
      (eLe (B' := 50000) (ePure (Q := Tr) (Bo := 50000) (.bv256Lit 0#256) (ofT rfl) fun _ _ => ⟨trivial, by
        dsimp only [tightPureOpW, E2E.Dsl.HaltedPrefixSubprogsAux.liftPureOp, compSz,
          atomicPureOps, AtomicPureOp.cost, AtomicPureOp.dom, AtomicPureOp.cod,
          AtomicPureOp.eval, Ops.ioW, Ty.io, Sig.io, atomicSig, AtomicSort.io, BV256]
        omega⟩) (by omega)))) (by omega)

omit [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt] in
private theorem opFree_listGetOptE (K : ℕ) {τ : Ty (e2eSig ℓ)}
    {l : Ex Γ (.list τ)} {idx : Ex Γ .nat}
    (hl : OpFreeExpr (LF l) = true := by rfl) (hi : OpFreeExpr (LF idx) = true := by rfl) :
    OpFreeExpr (LF (E2E.Dsl.StartAndExtSmAux.listGetOptE K l idx)) = true := by
  simp only [E2E.Dsl.StartAndExtSmAux.listGetOptE, eLet, v, Ext.wk, Expr.v0, Expr.v1, Expr.v2,
    liftE2EExpr, OpFreeExpr, hl, hi, Bool.and_self]

omit [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt] in
private theorem eval_listGetOptE_mem (K : ℕ) {τ : Ty (e2eSig ℓ)} (l : Ex Γ (.list τ))
    (idx : Ex Γ .nat) {x : (LT τ).denote}
    (h : (LF (E2E.Dsl.StartAndExtSmAux.listGetOptE K l idx)).eval ρ = some x) :
    x ∈ (LF l).eval ρ := by
  have hfold : ∀ (xs : List (LT τ).denote) (i tot : ℕ) (y : (LT τ).denote),
      (xs.foldr (fun x (acc : ℕ × Option (LT τ).denote) =>
        (acc.1 + 1, if decide (i + (acc.1 + 1) = tot) = true then some x else acc.2))
        (0, none)).2 = some y → y ∈ xs := by
    intro xs i tot; induction xs with
    | nil => intro _ h; nomatch h
    | cons a xs ih =>
        intro y hy; dsimp only [List.foldr] at hy; split_ifs at hy
        · cases hy; exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih y hy)
  dsimp only [E2E.Dsl.StartAndExtSmAux.listGetOptE, eLet, v, Ext.wk, Ext.refl, Expr.v0, Expr.v1,
    Expr.v2, liftE2EExpr, Expr.eval, Env.get, HaltedPrefixDynXBounds.env_get_zero,
    HaltedPrefixDynXBounds.env_get_succ, liftVar] at h
  exact List.mem_of_mem_take (hfold _ _ _ x h)

private theorem eOMap {a b : Ty (e2eSig ℓ)} {e : Ex Γ (.opt a)}
    {f : Var (a :: Γ) a → Ex (a :: Γ) b} {Qe : Option (LT a).denote → Prop}
    {Q : Option (LT b).denote → Prop} {Be Bf : ℕ}
    (he : EE e ρ Qe Be) (hn : Qe none → Q none)
    (hf : ∀ x, Qe (some x) → EE (f .zero) (.cons x ρ) (fun y => Q (some y)) Bf) :
    EE (optMapE e f) ρ Q (Be + Bf) :=
  eLe (eOptM he (fun h => eOF rfl (hn h))
    (fun x hx => especE2E_some (hf x hx) (fun _ hy => hy))) (by omega)

private theorem especE2E_parsePreKeyWire {aE : Ex Γ (CryptoVerification.E2E.Costed.B 32)} {n : ℕ}
    {Q : (LT ((e2ePureOps ℓ).cod .parsePreKeyWire)).denote → Prop}
    (ha : OpFreeExpr (LF aE) = true) (hlen : ((LF aE).eval ρ).length = n)
    (hQ : ∀ o, (∀ p ∈ o, p.2.2.length ≤ n) → Q o) :
    EE (e2ePureOp .parsePreKeyWire aE) ρ Q (40 * n + 66000) := by
  refine eLe (ePure (Bo := 40 * n + 66000) .parsePreKeyWire
    (eOF (Q := fun (bs : Bytes) => bs.length = n) ha hlen)
    fun bs hbs => ⟨hQ _ ?_, ?_⟩) (by omega)
  · change ∀ p ∈ Option.map (fun m => (m.regId, _root_.ReductionDsl.hdrV
        (_root_.ReductionDsl.e2eHdrOfPreKeyMsg m), m.inner.take bs.length))
        (_root_.ReductionDsl.e2eDecodePreKeyMsg bs), p.2.2.length ≤ n
    rcases _root_.ReductionDsl.e2eDecodePreKeyMsg bs with _ | m
    · intro _ h; nomatch h
    · intro p hp; cases hp; subst hbs; exact List.length_take_le _ _
  · change tightPureOpW ℓ Pt w .parsePreKeyWire bs ≤ 40 * n + 66000
    dsimp only [tightPureOpW, Computational.Proofs.WordRAM.Compile.InlineParsePreKey.parsePreKeyX]; rw [hbs]

private theorem especE2E_partneredInnerBytes
    {aE : Ex Γ (.prod .bool (.prod CryptoVerification.E2E.Costed.U32
      (.prod CryptoVerification.E2E.Costed.hdrT (CryptoVerification.E2E.Costed.B 32))))}
    {Ba n : ℕ} {Q : (LT ((e2ePureOps ℓ).cod .partneredInnerBytes)).denote → Prop}
    (ha : EE aE ρ (fun x => x.2.2.2.length = n) Ba)
    (hQ : ∀ o, (∀ inner ∈ o, inner.length ≤ n) → Q o) :
    EE (e2ePureOp .partneredInnerBytes aE) ρ Q (Ba + (40 * n + 120000)) := by
  refine ePure (Bo := 40 * n + 120000) .partneredInnerBytes ha fun x hx => ⟨hQ _ ?_, ?_⟩
  · change ∀ inner ∈ _root_.ReductionDsl.e2ePartneredInnerBytes x.1 x.2.1
        (_root_.ReductionDsl.hdrOfV x.2.2.1) x.2.2.2, inner.length ≤ n
    intro inner h; unfold _root_.ReductionDsl.e2ePartneredInnerBytes at h; rw [← hx]
    rcases x with ⟨b, _, _, c⟩; dsimp only at h ⊢; cases b
    · simp only [Bool.not_false, ↓reduceIte] at h
      rcases hdec : _root_.ReductionDsl.e2eDecodePreKeyMsg c with _ | m <;> rw [hdec] at h
      · nomatch h
      · dsimp only at h; have heq := hite_some_left h; subst heq; exact List.length_take_le _ _
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      rcases hdec : _root_.ReductionDsl.e2eDecodePreKeyMsg c with _ | m <;> rw [hdec] at h
      · dsimp only at h; rcases c with _ | ⟨t, body⟩
        · nomatch h
        · dsimp only at h; have heq := hite_some_left h; subst heq; simp
      · dsimp only at h; have heq := hite_some_left h; subst heq; exact List.length_take_le _ _
  · change tightPureOpW ℓ Pt w .partneredInnerBytes x ≤ 40 * n + 120000
    dsimp only [tightPureOpW, Computational.Proofs.WordRAM.Compile.InlinePartneredInner.partX]; rw [hx]

end LiftedCombinators

/-! ### Tight `AtomicPqxdhOp` `XQ`, Post-Op, & `CSpecE2E` Bounds -/

private def isKiPqxdhOp : AtomicPqxdhOp → Bool
  | .pow8 | .sigPkGen => false
  | _ => true

private theorem prefixLiftQueryCode_XQ_pqxdh_nonpow8 (ℓ w capM capS : ℕ) (Pt : Type)
    [BitCodec Pt] [Inhabited Pt] (MP : ModelPrimArgs ℓ Pt) (hw0 : 0 < w) (hw4 : 4 ≤ w)
    (op : AtomicPqxdhOp) (hki : isKiPqxdhOp op = true)
    (x : (AtomicPqxdhOp.dom ℓ Pt op).denote) :
    let g0 : (prefixLiftIface ℓ Pt MP w hw0).Tag :=
      .inl (.inl ⟨.inr (.inr (.inr (.inr op))), rfl⟩)
    (prefixLiftQueryCode ℓ Pt MP w hw0 hw4 capM capS).XQ g0 x ≤
      98 * (BitCodec.encode (⟨g0, x⟩ : Σ g' : (prefixLiftIface ℓ Pt MP w hw0).Tag,
          ((prefixLiftIface ℓ Pt MP w hw0).dom g').denote)).length +
        10 * w + 35000000 := by
  intro g0; let Bij := prefixWireBij ℓ Pt MP w hw0
  let o0 : (atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).Op :=
    .inr (.inr (.inr (.inr op)))
  change (prefixLiftQueryCode ℓ Pt MP w hw0 hw4 capM capS).XQ (.inl (.inl ⟨o0, rfl⟩)) x ≤
    98 * (BitCodec.encode (Bij.toQ (.inl (.inl ⟨o0, rfl⟩)) x)).length + 10 * w + 35000000
  have hnh : isNonHmacE2EOp o0 = true := rfl
  have hpowF : isPow8E2EOp o0 = false := by cases op <;> first | exact Bool.noConfusion hki | rfl
  have hst : (e2eOpSer MP (sessIfaceR ℓ Pt w hw0) w o0 rfl hnh).1 = 0 := rfl
  have hRawStat : ∀ n, e2eOpRawExt ℓ o0 n = 2 ^ 17 := fun _ => rfl
  have hCap : e2eOpGuardCap ℓ o0 ≤ 65536 := by
    cases op <;> first | exact Bool.noConfusion hki | bound_solve [o0, e2eOpGuardCap]
  have hb : ((e2eOpSer MP (sessIfaceR ℓ Pt w hw0) w o0 rfl hnh).2.bits x).length =
      (BitCodec.encode (Bij.toQ (.inl (.inl ⟨o0, rfl⟩)) x)).length :=
    congrArg List.length (e2eOpSer_bits MP (sessIfaceR ℓ Pt w hw0)
      (e2eSessionWireBijR ℓ Pt w hw0) w o0 rfl hnh x)
  have ht : (e2eOpSer MP (sessIfaceR ℓ Pt w hw0) w o0 rfl hnh).2.time x ≤
      48 * ((e2eOpSer MP (sessIfaceR ℓ Pt w hw0) w o0 rfl hnh).2.bits x).length + 200 :=
    pqxdhOpDomSer_time_le (ℓ := ℓ) (Pt := Pt) w (by decide : 13 ≤ regQ.val) [false, false] op x
  rw [hb] at ht
  have hk : layK (sLay ℓ Pt
      ((e2eIface ℓ Pt (SessG ℓ) MP (sessIfaceR ℓ Pt w hw0)).cod (.inl (.inl ⟨o0, rfl⟩)))
      (adm_noTbl _ (e2eOpCod_adm MP (sessIfaceR ℓ Pt w hw0) o0 rfl))) ≤ 500 := by
    cases op <;> (
      refine le_trans (layK_sLay_le ℓ Pt _ _) ?_
      dsimp only [o0, e2eIface, Computational.Proofs.ReductionDsl.OpQuery.liftIface, Iface.addRest,
        withOpQ, Sum.elim, Option.get, modelRawTbl, e2eRawTbl, pqxdhRawEntry, AtomicPqxdhOp.cod,
        drKeyT, PB, layKB]
      decide)
  have hmul := Nat.mul_le_mul (Nat.add_le_add_right hk 1) (Nat.add_le_add_right hCap 1)
  simp +zeta only [prefixLiftQueryCode, hnh, ↓reduceDIte, hpowF, Bool.false_eq_true, ↓reduceIte, hRawStat]
  dsimp only [Bij] at hst ht hmul ⊢; bound_solve [ndesTD]

private def PqxdhCodecOK {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [Inhabited Pt] {ℓ w capS : ℕ} (MP : ModelPrimArgs ℓ Pt)
    (hWin : RAMWordWindow w) (qcs : PLQCS ℓ MP w (hwPos hWin) capS) : Prop :=
  Pow8CodecOK MP hWin qcs ∧
  (∀ (op : AtomicPqxdhOp), isKiPqxdhOp op = true → ∀ (x : (AtomicPqxdhOp.dom ℓ Pt op).denote),
    qcs.qc.XQ (.inl (.inl ⟨.inr (.inr (.inr (.inr op))), rfl⟩)) x + 6 ≤
      98 * (2 + (BitCodec.encode (pqQ ℓ Pt op x)).length) + 36000000) ∧
  (∀ (op : AtomicPqxdhOp), isKiPqxdhOp op = true →
    ∀ (x : (AtomicPqxdhOp.dom ℓ Pt op).denote) (r : (AtomicPqxdhOp.cod ℓ Pt op).denote),
      qcs.A (.inl (.inl ⟨.inr (.inr (.inr (.inr op))), rfl⟩)) x r →
      (BitCodec.encode (pqxdhRawEnc ℓ Pt op x r)).length ≤ 65536)

private theorem pqxdhCodecOK_inst {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [Inhabited Pt] (ℓ qep w n : ℕ) (MP : ModelPrimArgs ℓ Pt)
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P) :
    PqxdhCodecOK MP hWin (qcsInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr) := by
  refine ⟨pow8CodecOK_inst ℓ qep w n MP hWin hLaw hPtW hP hSpqr, fun op hki x => ?_,
    fun op hki x r hAns => ?_⟩
  · have hXQ := prefixLiftQueryCode_XQ_pqxdh_nonpow8 ℓ w (9 * ℓ + 2 ^ 23) (sessionIOBound ℓ qep n)
      Pt MP (hwPos hWin) (hwFour hWin) op hki x
    have hw192 : w ≤ 192 := hWin.2
    have hbij : (BitCodec.encode (⟨.inl (.inl ⟨.inr (.inr (.inr (.inr op))), rfl⟩), x⟩ :
          Σ g' : (prefixLiftIface ℓ Pt MP w (hwPos hWin)).Tag,
            ((prefixLiftIface ℓ Pt MP w (hwPos hWin)).dom g').denote)).length =
        2 + (BitCodec.encode (pqQ ℓ Pt op x)).length := by
      change (false :: false :: BitCodec.encode (pqQ ℓ Pt op x)).length = _
      list_solve
    dsimp only [qcsInst] at hXQ ⊢; rw [hbij] at hXQ; bound_solve
  · have hnh : isNonHmacE2EOp (ℓ := ℓ) (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
        (decT := MP.sp.decT) (encT := MP.sp.encT) (.inr (.inr (.inr (.inr op)))) = true := by
      cases op <;> rfl
    have hgcap : e2eOpGuardCap ℓ (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
        (decT := MP.sp.decT) (encT := MP.sp.encT) (.inr (.inr (.inr (.inr op)))) ≤ 65536 := by
      cases op <;> first | exact Bool.noConfusion hki | bound_solve [e2eOpGuardCap]
    have hShort : (false :: false :: (BitCodec.encode (pqQ ℓ Pt op x) ++
        BitCodec.encode (pqxdhRawEnc ℓ Pt op x r))).length ≤
      (false :: false :: BitCodec.encode (pqQ ℓ Pt op x)).length +
      e2eOpGuardCap ℓ (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
        (decT := MP.sp.decT) (encT := MP.sp.encT) (.inr (.inr (.inr (.inr op)))) := hAns hnh
    list_solve

section PqxdhPrimSpecs

variable {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt]
  {ℓ w : ℕ} {MP : ModelPrimArgs ℓ Pt} {hWin : RAMWordWindow w} {capS : ℕ}
  {qcs : PLQCS ℓ MP w (hwPos hWin) capS}
  {Γ : List (Ty (e2eSig ℓ))} {ρ : Env (liftCtx (Pt := Pt) Γ)}

local notation "EE" => ESpecE2E ℓ w MP hWin qcs
local notation "CE" => CSpecE2E ℓ w MP hWin qcs
local notation "Ex" => E2EExpr ℓ MP
local notation "Cp" => E2EComp ℓ MP
local notation "Tr" => (fun _ => True)

private theorem ePow8 (hPq : PqxdhCodecOK MP hWin qcs) {aE : Ex Γ (EPB 32)} {Ba : ℕ}
    (ha : EE aE ρ (fun pk => pk.length ≤ 32) Ba) :
    EE (e2eCryptoOp .pow8 aE) ρ (fun out => out.length ≤ 32) (Ba + 1300000) := ePow8T hPq.1 ha

private theorem cPow8 (hPq : PqxdhCodecOK MP hWin qcs) {aE : Ex Γ (EPB 32)} {Ba : ℕ}
    (ha : EE aE ρ (fun pk => pk.length ≤ 32) Ba) :
    CE (.ret (e2eCryptoOp .pow8 aE)) ρ (fun out => out.length ≤ 32) (Ba + 1300000) := cRet (ePow8 hPq ha)

local macro "cspec_prim " op:term:arg ha:term:arg bq:term:arg bp:term:arg : tactic => `(tactic| (
  unfold CSpecE2E
  dsimp only [mkStepAPqxdhHooks, e2eCryptoOp, liftSessionComp, liftE2EExpr, liftE2EOp, reSampC]
  refine WSpec.mono (cspec_ret (espec_cast_op _ _ _ _ _
    (espec_op_some (O := atomicE2EOps _ _ _ _ _ _)
      (Sum.inr (Sum.inr (Sum.inr (Sum.inr ($op : AtomicPqxdhOp))))) rfl $ha
      (Bq := $bq) (Bp := $bp) ?_ ?_))) (fun _ hy => hy) (by omega)))

local macro "pqxdh_hq " hPq:term:arg op:term:arg x:term:arg n:term:arg bn:term:arg : tactic => `(tactic| (
  dsimp only [tightLiftSiteD0, siteDPureE2E, siteDInlR, siteDInl, tightSiteD,
    AutoCompHaltedPrefixDynXCoreBase.siteDInlR, AutoCompHaltedPrefixDynXCoreBase.siteDInl]
  have hq := ($hPq).2.1 ($op : AtomicPqxdhOp) rfl $x
  dsimp only [pqQ] at hq
  delta SignalPqxdh.NativeCodecs.instBitCodecPrimQuery at hq
  simp only [SignalPqxdh.NativeCodecs.enc, List.length_append, encode_bytes_len] at hq
  have := encode_nat_length_le $n; have : bits $n ≤ $bn := by decide))

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt] in
private theorem takeK_post_le (K : ℕ+) (hK : K.val ≤ 64) (rawOut : SignalPqxdh.Bytes)
    (hlen : (BitCodec.encode rawOut).length ≤ 65536) :
    (rawOut.take K.val).length ≤ K.val ∧
      0 + tightPureOpW ℓ Pt w (.pbytesTakeK K K) rawOut ≤ 900000 + 100000 * (K.val / 64) := by
  refine ⟨List.length_take_le K.val _, ?_⟩
  have hle := tightPureOpW_pbytesTakeK_le (ℓ := ℓ) (Pt := Pt) (w := w) K rawOut
  rw [encode_bytes_len] at hlen; bound_solve

private theorem cX25519B (hPq : PqxdhCodecOK MP hWin qcs) {aE : Ex Γ (EPB 32)} {Ba : ℕ}
    (ha : EE aE ρ (fun sk => sk.length ≤ 32) Ba) :
    CE (.ret (e2eCryptoOp .x25519Base aE)) ρ (fun out => out.length ≤ 32) (Ba + 37000000) := by
  cspec_prim .x25519Base ha 36100000 900000
  · intro sk hsk; change SignalPqxdh.Bytes at sk; pqxdh_hq hPq .x25519Base sk 1 2
    change sk.length ≤ 32 at hsk; bound_solve
  · intro sk rawOut _ hAns; exact takeK_post_le 32 (by decide) rawOut (hPq.2.2 .x25519Base rfl sk rawOut hAns)

private theorem cX25519 (hPq : PqxdhCodecOK MP hWin qcs) {aE : Ex Γ (.prod (EPB 32) (EPB 32))} {Ba : ℕ}
    (ha : EE aE ρ (fun p => p.1.length ≤ 32 ∧ p.2.length ≤ 32) Ba) :
    CE (.ret (e2eCryptoOp .x25519 aE)) ρ (fun out => out.length ≤ 32) (Ba + 37000000) := by
  cspec_prim .x25519 ha 36100000 900000
  · rintro ⟨b1, b2⟩ ⟨h1, h2⟩; pqxdh_hq hPq .x25519 (b1, b2) 0 2
    change SignalPqxdh.Bytes at b1 b2; dsimp only at h1 h2
    change b1.length ≤ 32 at h1; change b2.length ≤ 32 at h2; bound_solve
  · intro p rawOut _ hAns; exact takeK_post_le 32 (by decide) rawOut (hPq.2.2 .x25519 rfl p rawOut hAns)

private theorem cIsCan (hPq : PqxdhCodecOK MP hWin qcs) {aE : Ex Γ (EPB 32)} {Ba : ℕ}
    (ha : EE aE ρ (fun pk => pk.length ≤ 32) Ba) :
    CE (.ret (e2eCryptoOp .isCanonical aE)) ρ Tr (Ba + 36100000) := by
  cspec_prim .isCanonical ha 36100000 0
  · intro pk hpk; change SignalPqxdh.Bytes at pk; pqxdh_hq hPq .isCanonical pk 2 3
    change pk.length ≤ 32 at hpk; bound_solve
  · exact fun _ _ _ _ => ⟨trivial, le_rfl⟩

private theorem cSigSign (hPq : PqxdhCodecOK MP hWin qcs)
    {aE : Ex Γ (.prod (EPB 32) (.prod (EPB 1569) (EPB 64)))} {Ba : ℕ}
    (ha : EE aE ρ (fun x => x.1.length ≤ 32 ∧ x.2.1.length ≤ 1569 ∧ x.2.2.length ≤ 64) Ba) :
    CE (.ret (e2eCryptoOp .sigSign aE)) ρ (fun out => out.length ≤ 64) (Ba + 39000000) := by
  cspec_prim .sigSign ha 38000000 1000000
  · rintro ⟨b1, b2, b3⟩ ⟨h1, h2, h3⟩; pqxdh_hq hPq .sigSign (b1, b2, b3) 5 4
    change SignalPqxdh.Bytes at b1 b2 b3; dsimp only at h1 h2 h3
    change b1.length ≤ 32 at h1; change b2.length ≤ 1569 at h2; change b3.length ≤ 64 at h3; bound_solve
  · intro x rawOut _ hAns; exact takeK_post_le 64 (by decide) rawOut (hPq.2.2 .sigSign rfl x rawOut hAns)

private theorem cSigVer (hPq : PqxdhCodecOK MP hWin qcs)
    {aE : Ex Γ (.prod (EPB 32) (.prod (EPB 1569) (EPB 64)))} {Ba L : ℕ}
    (ha : EE aE ρ (fun x => x.1.length ≤ 32 ∧ 9 * x.2.1.length + 9 * x.2.2.length ≤ L) Ba) :
    CE (.ret (e2eCryptoOp .sigVerify aE)) ρ Tr (Ba + 98 * L + 36100000) := by
  cspec_prim .sigVerify ha (98 * L + 36100000) 0
  · rintro ⟨b1, b2, b3⟩ ⟨h1, h2⟩; pqxdh_hq hPq .sigVerify (b1, b2, b3) 6 4
    change SignalPqxdh.Bytes at b1 b2 b3; dsimp only at h1 h2
    change b1.length ≤ 32 at h1; change 9 * b2.length + 9 * b3.length ≤ L at h2; bound_solve
  · exact fun _ _ _ _ => ⟨trivial, le_rfl⟩

private theorem cKemKG (hPq : PqxdhCodecOK MP hWin qcs) {aE : Ex Γ (EPB 64)} {Ba : ℕ}
    (ha : EE aE ρ (fun seed => seed.length ≤ 64) Ba) :
    CE (.ret (e2eCryptoOp .kemKeyGen aE)) ρ
      (fun out => out.1.length ≤ 1568 ∧ out.2.length ≤ 3168) (Ba + 53000000) := by
  cspec_prim .kemKeyGen ha 36100000 16900000
  · intro seed hseed; change SignalPqxdh.Bytes at seed; pqxdh_hq hPq .kemKeyGen seed 7 4
    change seed.length ≤ 64 at hseed; bound_solve
  · intro seed rawOut _ hAns; have hlen := hPq.2.2 .kemKeyGen rfl seed rawOut hAns
    refine ⟨⟨List.length_take_le 1568 _, List.length_take_le 3168 _⟩, ?_⟩
    change (0 + tightPureOpW ℓ Pt w (.pbytesTakeK 1568 1568) rawOut.1) +
      (0 + tightPureOpW ℓ Pt w (.pbytesTakeK 3168 3168) rawOut.2) ≤ 16900000
    have := tightPureOpW_pbytesTakeK_le (ℓ := ℓ) (Pt := Pt) (w := w) 1568 rawOut.1
    have := tightPureOpW_pbytesTakeK_le (ℓ := ℓ) (Pt := Pt) (w := w) 3168 rawOut.2
    change SignalPqxdh.Bytes × SignalPqxdh.Bytes at rawOut
    change (BitCodec.encode rawOut.1 ++ BitCodec.encode rawOut.2).length ≤ 65536 at hlen
    rw [List.length_append, encode_bytes_len, encode_bytes_len] at hlen
    have : (1568 : ℕ+).val = 1568 := rfl; have : (3168 : ℕ+).val = 3168 := rfl; bound_solve

private theorem cKemEnc (hPq : PqxdhCodecOK MP hWin qcs) {aE : Ex Γ (.prod (EPB 1568) (EPB 32))} {Ba L : ℕ}
    (ha : EE aE ρ (fun p => 9 * p.1.length ≤ L ∧ p.2.length ≤ 32) Ba) :
    CE (.ret (e2eCryptoOp .kemEncaps aE)) ρ
      (fun out => ∀ sc ∈ out, sc.1.length ≤ 32 ∧ sc.2.length ≤ 1568) (Ba + 98 * L + 43000000) := by
  cspec_prim .kemEncaps ha (98 * L + 36100000) 6900000
  · rintro ⟨b1, b2⟩ ⟨h1, h2⟩; pqxdh_hq hPq .kemEncaps (b1, b2) 8 5
    change SignalPqxdh.Bytes at b1 b2; dsimp only at h1 h2
    change 9 * b1.length ≤ L at h1; change b2.length ≤ 32 at h2; bound_solve
  · intro p rawOut _ hAns; have hlen := hPq.2.2 .kemEncaps rfl p rawOut hAns
    rcases rawOut with _ | ⟨s1, c1⟩
    · exact ⟨(fun _ h => nomatch h), Nat.zero_le _⟩
    · change SignalPqxdh.Bytes at s1 c1
      change (true :: (BitCodec.encode s1 ++ BitCodec.encode c1)).length ≤ 65536 at hlen
      simp only [List.length_cons, List.length_append, encode_bytes_len] at hlen
      refine ⟨fun sc hsc => by
          change sc ∈ (some (s1.take 32, c1.take 1568) : Option (SignalPqxdh.Bytes × SignalPqxdh.Bytes)) at hsc
          cases hsc; exact ⟨List.length_take_le 32 s1, List.length_take_le 1568 c1⟩, ?_⟩
      change 0 + ((0 + tightPureOpW ℓ Pt w (.pbytesTakeK 32 32) s1) +
        (0 + tightPureOpW ℓ Pt w (.pbytesTakeK 1568 1568) c1)) ≤ 6900000
      have := tightPureOpW_pbytesTakeK_le (ℓ := ℓ) (Pt := Pt) (w := w) 32 s1
      have := tightPureOpW_pbytesTakeK_le (ℓ := ℓ) (Pt := Pt) (w := w) 1568 c1
      have := p32_val; have : (1568 : ℕ+).val = 1568 := rfl; bound_solve

private theorem cKemDec (hPq : PqxdhCodecOK MP hWin qcs) {aE : Ex Γ (.prod (EPB 3168) (EPB 1568))} {Ba L : ℕ}
    (ha : EE aE ρ (fun p => p.1.length ≤ 3168 ∧ 9 * p.2.length ≤ L) Ba) :
    CE (.ret (e2eCryptoOp .kemDecaps aE)) ρ
      (fun out => ∀ ss ∈ out, ss.length ≤ 32) (Ba + 98 * L + 40000000) := by
  cspec_prim .kemDecaps ha (98 * L + 39000000) 1000000
  · rintro ⟨b1, b2⟩ ⟨h1, h2⟩; pqxdh_hq hPq .kemDecaps (b1, b2) 9 5
    change SignalPqxdh.Bytes at b1 b2; dsimp only at h1 h2
    change b1.length ≤ 3168 at h1; change 9 * b2.length ≤ L at h2; bound_solve
  · intro p rawOut _ hAns; have hlen := hPq.2.2 .kemDecaps rfl p rawOut hAns
    rcases rawOut with _ | s1
    · exact ⟨(fun _ h => nomatch h), Nat.zero_le _⟩
    · change SignalPqxdh.Bytes at s1
      change (true :: BitCodec.encode s1).length ≤ 65536 at hlen
      simp only [List.length_cons, encode_bytes_len] at hlen
      refine ⟨fun s0 hs0 => by
          change s0 ∈ (some (s1.take 32) : Option SignalPqxdh.Bytes) at hs0
          cases hs0; exact List.length_take_le 32 s1, ?_⟩
      change 0 + (0 + tightPureOpW ℓ Pt w (.pbytesTakeK 32 32) s1) ≤ 1000000
      have := tightPureOpW_pbytesTakeK_le (ℓ := ℓ) (Pt := Pt) (w := w) 32 s1
      have := p32_val; bound_solve

private theorem cHkdf96 (hPq : PqxdhCodecOK MP hWin qcs) {aE : Ex Γ (EPB 192)} {Ba L : ℕ}
    (ha : EE aE ρ (fun ikm => 9 * ikm.length ≤ L) Ba) :
    CE (.ret (e2eCryptoOp .hkdfDerive96 aE)) ρ
      (fun dk => DrKeyShort (ℓ := ℓ) (Pt := Pt) dk) (Ba + 98 * L + 39000000) := by
  cspec_prim .hkdfDerive96 ha (98 * L + 36100000) 2900000
  · intro ikm hikm; change SignalPqxdh.Bytes at ikm; pqxdh_hq hPq .hkdfDerive96 ikm 10 5
    change 9 * ikm.length ≤ L at hikm; bound_solve
  · intro ikm rawOut _ hAns; have hlen := hPq.2.2 .hkdfDerive96 rfl ikm rawOut hAns
    refine ⟨⟨List.length_take_le 32 _, List.length_take_le 32 _, List.length_take_le 32 _⟩, ?_⟩
    change (0 + tightPureOpW ℓ Pt w (.pbytesTakeK 32 32) rawOut.1) +
      ((0 + tightPureOpW ℓ Pt w (.pbytesTakeK 32 32) rawOut.2.1) +
        (0 + tightPureOpW ℓ Pt w (.pbytesTakeK 32 32) rawOut.2.2)) ≤ 2900000
    have := tightPureOpW_pbytesTakeK_le (ℓ := ℓ) (Pt := Pt) (w := w) 32 rawOut.1
    have := tightPureOpW_pbytesTakeK_le (ℓ := ℓ) (Pt := Pt) (w := w) 32 rawOut.2.1
    have := tightPureOpW_pbytesTakeK_le (ℓ := ℓ) (Pt := Pt) (w := w) 32 rawOut.2.2
    change SignalPqxdh.Bytes × SignalPqxdh.Bytes × SignalPqxdh.Bytes at rawOut
    change (BitCodec.encode (_root_.ReductionDsl.drKeyOfV (ℓ := ℓ) (Pt := Pt) rawOut :
      SignalPqxdh.DRKey)).length ≤ 65536 at hlen
    delta SignalPqxdh.NativeCodecs.instBitCodecDRKey at hlen; dsimp only [_root_.ReductionDsl.drKeyOfV] at hlen
    change (BitCodec.encode rawOut.1 ++ BitCodec.encode rawOut.2.1 ++
      BitCodec.encode rawOut.2.2).length ≤ 65536 at hlen
    simp only [List.length_append, encode_bytes_len] at hlen; have := p32_val; bound_solve

end PqxdhPrimSpecs

/-! ## §2. Key-Ind State Invariant, Shared Helpers, & 14-Arm Branch Bounds -/

private abbrev KiStDen (S : Setup) (ℓ : ℕ) (Pt : Type) : Type :=
  Bool ×
    List (ℕ × (liftTy (ℓ := ℓ) (Pt := Pt) e2ePrincipalEntryTy).denote) ×
    List ((ℕ × ℕ) × (liftTy (ℓ := ℓ) (Pt := Pt) e2eSpkBundleEntryTy).denote) ×
    List ((ℕ × ℕ × ℕ) × (liftTy (ℓ := ℓ) (Pt := Pt) e2eOpkEntryTy).denote) ×
    List (liftTy (Pt := Pt) (e2eInitiatorEntryTy ℓ S)).denote ×
    List (liftTy (Pt := Pt) (e2eRespEntryTy ℓ S)).denote ×
    List (ℕ × ℕ × ℕ) × List (ℕ × ℕ × ℕ) ×
    List (ℕ × UInt32 × UInt32 × SignalPqxdh.Bytes) ×
    List (SignalPqxdh.Bytes × (drKeyT (ℓ := ℓ) (Pt := Pt)).denote) ×
    List (SignalPqxdh.Bytes × SignalPqxdh.Bytes)

private structure KiStInv {S : Setup} {ℓ : ℕ} {Pt : Type} (st : KiStDen S ℓ Pt) : Prop where
  prin : ∀ e ∈ st.2.1, e.2.1.length ≤ 32 ∧ e.2.2.1.length ≤ 32 ∧
    e.2.2.2.1.length ≤ 32 ∧ e.2.2.2.2.1.length ≤ 32
  spk : ∀ e ∈ st.2.2.1, e.2.1.length ≤ 32 ∧ e.2.2.1.length ≤ 32 ∧ e.2.2.2.1.length ≤ 64 ∧
    e.2.2.2.2.1.length ≤ 3168 ∧ e.2.2.2.2.2.1.length ≤ 1568 ∧ e.2.2.2.2.2.2.1.length ≤ 64
  opk : ∀ e ∈ st.2.2.2.1, e.2.1.length ≤ 32 ∧ e.2.2.1.length ≤ 32
  sess : ∀ ie ∈ st.2.2.2.2.1, InitEntryShort (S := S) (ℓ := ℓ) (Pt := Pt) ie
  resp : ∀ re ∈ st.2.2.2.2.2.1, RespEntryShort (S := S) (ℓ := ℓ) (Pt := Pt) re
  seen : ∀ ke ∈ st.2.2.2.2.2.2.2.2.1, ke.2.2.2.length ≤ 32
  adv : ∀ ae ∈ st.2.2.2.2.2.2.2.2.2.2, ae.1.length ≤ 32 ∧ ae.2.length ≤ 32

private theorem kiStInv_of_trackAInv {S : Setup} {ℓ : ℕ} {b : QueryBudget} {qStart : ℕ}
    {Pt : Type} {s : (PrefixExecSigmaTy S ℓ Pt).denote}
    (hs : PrefixTrackAInv S ℓ b qStart s) :
    KiStInv (S := S) (ℓ := ℓ) (Pt := Pt) s.1.2.2.2.2.2.1 :=
  ⟨fun e he =>
      ⟨(hs.1.2.2.1 e he).1, hs.1.2.1.1.1 e he, (hs.1.2.2.1 e he).2, hs.2.stPrin_signPk e he⟩,
   fun e he =>
      ⟨hs.1.2.2.2.1 e he, hs.1.2.1.1.2.1 e he, (hs.2.stSpk_extra e he).1,
       (hs.2.stSpk_extra e he).2.1, (hs.2.stSpk_extra e he).2.2.1,
       (hs.2.stSpk_extra e he).2.2.2⟩,
   fun e he => ⟨hs.2.stOpk_sk e he, hs.1.2.1.1.2.2.1 e he⟩,
   hs.2.stSess_short, hs.2.stResp_short, hs.2.stSeen_short,
   fun e he => ⟨hs.2.stAdv_sk e he, hs.1.2.1.1.2.2.2 e he⟩⟩

private def Kr1Short {ℓ : ℕ} {Pt : Type} (kr : (keyIndRT (ℓ := ℓ) (Pt := Pt)).denote) : Prop :=
  ∀ dk, kr = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl dk)))))))) →
    DrKeyShort (ℓ := ℓ) (Pt := Pt) dk

private def Kr2Short {ℓ : ℕ} {Pt : Type} (kr : (keyIndRT (ℓ := ℓ) (Pt := Pt)).denote) : Prop :=
  ∀ sk, kr = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr sk))))))))) →
    sk.length ≤ 32

private theorem cspecE2E_sampBv256 {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [Inhabited Pt] {ℓ w : ℕ} {MP : ModelPrimArgs ℓ Pt}
    {hWin : RAMWordWindow w} {capS : ℕ}
    {qcs : PLQCS ℓ MP w (hwPos hWin) capS}
    {Γ : List (Ty (e2eSig ℓ))} {ρ : Env (liftCtx (Pt := Pt) Γ)} :
    CSpecE2E ℓ w MP hWin qcs (H0 ℓ MP).sampBv256 ρ (fun _ => True) 6 := by
  unfold CSpecE2E
  dsimp only [H0, mkStepAPqxdhHooks, liftSessionComp, liftSamp, liftE2EExpr]
  refine cspec_reSamp_cast_sample _ _ _ _ _ ρ (WSpec.mono
    (cspec_sample_noStbl (I := sessIfaceR ℓ Pt w (hwPos hWin))
      (E := modelE ℓ Pt (SessG ℓ)) (tbl := modelRawTbl ℓ Pt (SessG ℓ) MP)
      (A := fun g x y => qcs.A (.inl g) x y) (W := tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs)
      (.base .bv256) (Qe := fun _ => True) (Q := fun _ => True) (Be := 0) (Bs := 6)
      (espec_qFree .unit ρ rfl (Q := fun _ => True) trivial le_rfl)
      (fun _ _ => ⟨by
        dsimp only [tightLiftSiteD0, siteDPureE2E, siteDInlR, siteDInl, tightSiteD,
          AutoCompHaltedPrefixDynXCoreBase.siteDInlR, AutoCompHaltedPrefixDynXCoreBase.siteDInl]
        exact le_rfl, fun _ _ => trivial⟩))
    (fun _ _ => trivial) (by omega))

section KiCore

attribute [local irreducible] ESpecE2E CSpecE2E

variable {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt]
  {ℓ w : ℕ} {MP : ModelPrimArgs ℓ Pt} {hWin : RAMWordWindow w} {capS : ℕ}
  {qcs : PLQCS ℓ MP w (hwPos hWin) capS}
  {S : Setup} {Γ : List (Ty (e2eSig ℓ))} {ρ : Env (liftCtx (Pt := Pt) Γ)}

local notation "EE" => ESpecE2E ℓ w MP hWin qcs
local notation "CE" => CSpecE2E ℓ w MP hWin qcs
local notation "Ex" => E2EExpr ℓ MP
local notation "Cp" => E2EComp ℓ MP
local notation "LF" => liftE2EExpr (Pt := Pt)
local notation "LT" => liftTy (Pt := Pt)
local notation "Tr" => (fun _ => True)

private theorem eFvH0 {N : ℕ} (hN : N ≤ 2 ^ 32) {aE : Ex Γ (EFinT N)} {Ba : ℕ}
    (ha : EE aE ρ Tr Ba) : EE (finValE (H0 ℓ MP) aE) ρ (fun y => y < 2 ^ 32) (Ba + 5000) := eFv hN ha

private theorem eFvH0T {N : ℕ} (hN : N ≤ 2 ^ 32) {aE : Ex Γ (EFinT N)} {Ba : ℕ}
    (ha : EE aE ρ Tr Ba) : EE (finValE (H0 ℓ MP) aE) ρ Tr (Ba + 5000) := eLeT (eFvH0 hN ha) le_rfl

private theorem cSBytes32 : CE (sBytes32C (H0 ℓ MP)) ρ (fun out => out.length ≤ 32) 70000 :=
  cLe (cBind cspecE2E_sampBv256 fun _ _ => cRet (especE2E_bv256ToPbytes32 ofT)) (by omega)

private theorem cSRand64 : CE (sRandom64C (H0 ℓ MP)) ρ (fun out => out.length ≤ 64) 500000 :=
  cLe (cBind cSBytes32 fun _ hb1 => cBind cSBytes32 fun _ hb2 =>
    cRet (especE2E_pbytesCat_short 32 32 (by decide) (by decide) (eOF rfl ⟨hb1, hb2⟩))) (by omega)

private theorem cSDrKey : CE (sDrKey96C (H0 ℓ MP)) ρ (fun dk => DrKeyShort (ℓ := ℓ) (Pt := Pt) dk) 250000 :=
  cLe (cBind cSBytes32 fun _ hrk => cBind cSBytes32 fun _ hck => cBind cSBytes32 fun _ hpk =>
    cRet (eOF rfl ⟨hrk, hck, hpk⟩)) (by omega)

private theorem cSKemKG (hPq : PqxdhCodecOK MP hWin qcs) :
    CE (sKemKeyGenC (H0 ℓ MP)) ρ (fun out => out.1.length ≤ 1568 ∧ out.2.length ≤ 3168) 54000000 :=
  cLe (cBind cSRand64 fun _ hseed => cKemKG hPq (eOF rfl hseed)) (by omega)

private theorem eEncECW {pkE : Ex Γ (EPB 32)} {Ba : ℕ} (hpk : EE pkE ρ (fun pk => pk.length ≤ 32) Ba) :
    EE (encECWideE (H0 ℓ MP) pkE) ρ (fun out => out.length ≤ 33) (Ba + 5500000) := by
  dsimp only [encECWideE, H0, mkStepAPqxdhHooks]
  exact eLe (especE2E_pbytesWiden_short 33 1536 (by decide) (by decide) (cap := 33)
    (especE2E_pbytesCons_short SignalPqxdh.TAG_EC_DJB 32 (by decide) hpk) (by decide)) (by omega)

private theorem eDhNZ {dhE : Ex Γ (EPB 32)} {Ba : ℕ} (hdh : EE dhE ρ Tr Ba) :
    EE (dhNonZeroE (H0 ℓ MP) dhE) ρ Tr (Ba + 120000) := by
  dsimp only [dhNonZeroE, zero32E, H0, mkStepAPqxdhHooks]
  exact eLeT (eNotT (ePbS 32 32 (cap := 32)
    (ePr hdh (especE2E_pbytesLit32 (List.replicate 32 0) (by simp))
      (fun _ z _ hz => (Nat.min_le_right _ _).trans hz)) (by decide))) (by omega)

private theorem eBuildSec {dh1 dh2 dh3 : Ex Γ (EPB 32)} {dh4? : Ex Γ (.opt (EPB 32))} {ss : Ex Γ (EPB 32)}
    (h1 : OpFreeExpr (LF dh1) = true) (h1L : ((LF dh1).eval ρ).length ≤ 32)
    (h2 : OpFreeExpr (LF dh2) = true) (h2L : ((LF dh2).eval ρ).length ≤ 32)
    (h3 : OpFreeExpr (LF dh3) = true) (h3L : ((LF dh3).eval ρ).length ≤ 32)
    (h4 : OpFreeExpr (LF dh4?) = true) (h4L : ∀ d ∈ (LF dh4?).eval ρ, d.length ≤ 32)
    (h5 : OpFreeExpr (LF ss) = true) (h5L : ((LF ss).eval ρ).length ≤ 32) :
    EE (buildSecretsE (H0 ℓ MP) dh1 dh2 dh3 dh4? ss) ρ (fun out => out.length ≤ 192) 5000000 := by
  dsimp only [buildSecretsE, H0, mkStepAPqxdhHooks]
  have hc1 := especE2E_pbytesCat_short (hWin := hWin) (qcs := qcs) 32 32 (by decide) (by decide)
    (ePrC (especE2E_pbytesLit32 SignalPqxdh.F_X25519 (by decide)) (eOF (Q := fun (x : SignalPqxdh.Bytes) => x.length ≤ 32) h1 h1L))
  have hc2 := especE2E_pbytesCat_short (hWin := hWin) (qcs := qcs) 64 32 (by decide) (by decide)
    (ePrC hc1 (eOF (Q := fun (x : SignalPqxdh.Bytes) => x.length ≤ 32) h2 h2L))
  have hc3 := especE2E_pbytesCat_short (hWin := hWin) (qcs := qcs) 96 32 (by decide) (by decide)
    (ePrC hc2 (eOF (Q := fun (x : SignalPqxdh.Bytes) => x.length ≤ 32) h3 h3L))
  have h45 := eOF (hWin := hWin) (qcs := qcs) (e := .pair dh4? ss) (ρ := ρ)
    (Q := fun (q : Option SignalPqxdh.Bytes × SignalPqxdh.Bytes) => (∀ d ∈ q.1, d.length ≤ 32) ∧ q.2.length ≤ 32)
    (by dsimp only [liftE2EExpr, OpFreeExpr]; rw [h4, h5]; rfl) ⟨h4L, h5L⟩
  exact eLe (eLetE (ePr hc3 h45 (Q := fun (p : SignalPqxdh.Bytes × Option SignalPqxdh.Bytes × SignalPqxdh.Bytes) =>
      p.1.length ≤ 128 ∧ (∀ d ∈ p.2.1, d.length ≤ 32) ∧ p.2.2.length ≤ 32) (fun _ _ a b => ⟨a, b.1, b.2⟩))
    fun _ ⟨hp1, hp4, hp5⟩ => eOptM (eOFM rfl hp4)
      (fun _ => eMono (especE2E_pbytesWiden_short 160 32 (by decide) (by decide) (cap := 160)
        (especE2E_pbytesCat_short 128 32 (by decide) (by decide) (eOF rfl ⟨hp1, hp5⟩)) (by decide))
        (fun _ hy => by omega) le_rfl)
      (fun d hd => eMono (especE2E_pbytesCat_short 160 32 (by decide) (by decide)
        (ePr (especE2E_pbytesCat_short 128 32 (by decide) (by decide) (eOF rfl ⟨hp1, hd d rfl⟩))
          (eOF (Q := fun (x : SignalPqxdh.Bytes) => x.length ≤ 32) rfl hp5) fun _ _ h1 h2 => ⟨h1, h2⟩))
        (fun _ hy => by dsimp only [PNat.val_ofNat] at hy; omega) le_rfl)) (by omega)

private theorem eN2Eq {a b : Ex Γ (.prod .nat .nat)} {Ba Bb : ℕ}
    (ha : EE a ρ Tr Ba) (hb : EE b ρ Tr Bb) : EE (nat2EqE a b) ρ Tr (2 * Ba + 2 * Bb) :=
  eLeT (eAndT (eEqNT (eFstT ha) (eFstT hb)) (eEqNT (eSndT ha) (eSndT hb))) (by omega)

private theorem eN3Eq {a b : Ex Γ (.prod .nat (.prod .nat .nat))} {Ba Bb : ℕ}
    (ha : EE a ρ Tr Ba) (hb : EE b ρ Tr Bb) : EE (nat3EqE a b) ρ Tr (3 * Ba + 3 * Bb) :=
  eLeT (eAndT (eEqNT (eFstT ha) (eFstT hb)) (eN2Eq (eSndT ha) (eSndT hb))) (by omega)

private theorem eSidEq (hS : SetupFits32 S) {a b : Ex Γ (ESidT S)}
    (ha : OpFreeExpr (LF a) = true := by rfl) (hb : OpFreeExpr (LF b) = true := by rfl) :
    EE (sidEqE (H0 ℓ MP) a b) ρ Tr 120000 := by
  have hSk : ∀ {sE : Ex Γ (ESidT S)}, OpFreeExpr (LF sE) = true → EE (sidKeyE (H0 ℓ MP) sE) ρ Tr 15000 := by
    intro sE hsE; obtain ⟨hId, hRecv, hOpk, hNoOpk, hSOpk, hSNoOpk⟩ := hS
    dsimp only [sidKeyE, finValE, H0, mkStepAPqxdhHooks]
    exact eLeT (especE2E_eCaseSum_max (eOFT hsE)
      (fun _ _ => ePrT ofT (ePrT (eFv hId ofT) (ePrT (eFv hSOpk ofT) ofT)))
      (fun _ _ => especE2E_eCaseSum_max ofT
        (fun _ _ => ePrT ofT (ePrT (eFv hId ofT) (ePrT (eFv hSNoOpk ofT) ofT)))
        (fun _ _ => especE2E_eCaseSum_max ofT
          (fun _ _ => ePrT ofT (ePrT (eFv hId ofT) (ePrT (eFv hRecv ofT) (eFv hOpk ofT))))
          (fun _ _ => ePrT ofT (ePrT (eFv hId ofT) (ePrT (eFv hRecv ofT) (eFv hNoOpk ofT))))))) (by omega)
  dsimp only [sidEqE, nat4EqE]
  exact eLeT (eAndT (eEqNT (eFstT (hSk ha)) (eFstT (hSk hb))) (eN3Eq (eSndT (hSk ha)) (eSndT (hSk hb)))) (by omega)

private theorem eChkSeen (nFuel : ℕ) {usedE : Ex Γ (.list (.prod .nat (.prod EPU32 (.prod EPU32 (EPB 32)))))}
    {kE : Ex Γ .nat} {pqIdE spkIdE : Ex Γ EPU32} {ekAE : Ex Γ (EPB 32)} {Bk : ℕ}
    (hu : OpFreeExpr (LF usedE) = true) (huL : ∀ ke ∈ (LF usedE).eval ρ, ke.2.2.2.length ≤ 32)
    (hk : EE kE ρ Tr Bk) (hpq : OpFreeExpr (LF pqIdE) = true) (hspk : OpFreeExpr (LF spkIdE) = true)
    (hek : OpFreeExpr (LF ekAE) = true) :
    EE (checkSeenEFuel (S := S) (H0 ℓ MP) nFuel usedE kE pqIdE spkIdE ekAE) ρ Tr (Bk + 20000 * min nFuel S.N_recv_tot) := by
  dsimp only [checkSeenEFuel, H0, mkStepAPqxdhHooks]
  exact eLeT (eLetE (ePr (Q := fun p => ∀ ke ∈ p.1, ke.2.2.2.length ≤ 32)
      (eOFL hu huL) (ePrT hk (ePrT (eOFT hpq) (ePrT (eOFT hspk) (eOFT hek)))) fun _ _ h1 _ => h1)
    fun _ hp => eIteT (eAnyO (min nFuel S.N_recv_tot) 20000 rfl hp fun _ he =>
      eLeT (eAndT ofT (eAndT (eU32Eq ofT) (eAndT (eU32Eq ofT)
        (eEq32L (eOF rfl he) ofT)))) (by omega)) ofT ofT) (by omega)

private theorem cFindHon (hPq : PqxdhCodecOK MP hWin qcs) (nFuel : ℕ)
    {psE : Ex Γ (.list (.prod .nat e2ePrincipalEntryTy))} {ikE : Ex Γ (EPB 32)}
    (hps : OpFreeExpr (LF psE) = true) (hpsL : ∀ e ∈ (LF psE).eval ρ, e.2.2.1.length ≤ 32)
    (hik : OpFreeExpr (LF ikE) = true) (hikL : ((LF ikE).eval ρ).length ≤ 32) :
    CE (findHonestCFuel (S := S) (H0 ℓ MP) nFuel psE ikE) ρ
      (fun out => ∀ pe ∈ out, pe ∈ (LF psE).eval ρ) (1303500 * min nFuel S.N_id + 1300000) := by
  let tPE := LT (.prod .nat (e2ePrincipalEntryTy (ℓ := ℓ))); let ps0 := (LF psE).eval ρ
  dsimp only [findHonestCFuel, H0, mkStepAPqxdhHooks]
  exact cLe (cLetO (Qa := fun (pi : List tPE.denote × SignalPqxdh.Bytes) =>
      pi.1 = ps0 ∧ (∀ e ∈ pi.1, e.2.2.1.length ≤ 32) ∧ pi.2.length ≤ 32)
    (by dsimp only [liftE2EExpr, OpFreeExpr]; rw [hps, hik]; rfl) ⟨rfl, hpsL, hikL⟩
    fun _ ⟨hpi0, hpi1, hpi2⟩ => cBind (cPow8 hPq (eOF rfl hpi2)) fun _ hpIk =>
      cFindMV (min nFuel S.N_id) (Ql := fun xs => xs = ps0 ∧ ∀ e ∈ xs, e.2.2.1.length ≤ 32) (Bp := 1303500)
        (eOF rfl ⟨hpi0, hpi1⟩)
        (fun _ hxs e he => cLeT (cBind (cPow8 hPq (eOF rfl (hxs.2 e (List.mem_of_mem_take he))))
          fun _ _ => cRet (eEq32L (eOF rfl hpIk) ofT)) (by omega))
        (fun _ hxs => ⟨(fun _ h => nomatch h), fun _ hv0 _ hpe => by
          cases hpe; change _ ∈ ps0; rw [← hxs.1]; exact List.mem_of_mem_take hv0⟩)) (by omega)

private theorem cPow8Any (hPq : PqxdhCodecOK MP hWin qcs) {τ : Ty (e2eSig ℓ)} (K : ℕ)
    {lsE : Ex Γ (.list τ)} {pkE : Ex Γ (EPB 32)}
    (proj : (LT τ).denote → SignalPqxdh.Bytes)
    (projE : Var (τ :: EPB 32 :: .prod (.list τ) (EPB 32) :: Γ) τ →
      Ex (τ :: EPB 32 :: .prod (.list τ) (EPB 32) :: Γ) (EPB 32))
    (swap : Bool)
    (hls : OpFreeExpr (LF lsE) = true) (hlsL : ∀ e ∈ (LF lsE).eval ρ, (proj e).length ≤ 32)
    (hpk : OpFreeExpr (LF pkE) = true) (hpkL : ((LF pkE).eval ρ).length ≤ 32)
    (hprojOF : OpFreeExpr (LF (projE .zero)) = true)
    (hprojEv : ∀ x ρ', (LF (projE .zero)).eval (.cons x ρ') = proj x) :
    CE (letV (.pair lsE pkE) fun p =>
      bindV (.ret (e2eCryptoOp .pow8 (.snd (v p)))) fun hp =>
        anyMV K (.fst (v p)) fun e =>
          bindV (.ret (e2eCryptoOp .pow8 (projE e))) fun he =>
            .ret (e2ePureOp (.pbytesEq 32 32)
              (if swap then .pair (v he) (v hp) else .pair (v hp) (v he))))
      ρ Tr (1303500 * K + 1300000) :=
  cLe (cLetO (Qa := fun (ap : List (LT τ).denote × SignalPqxdh.Bytes) =>
      (∀ e ∈ ap.1, (proj e).length ≤ 32) ∧ ap.2.length ≤ 32)
    (by dsimp only [liftE2EExpr, OpFreeExpr]; rw [hls, hpk]; rfl) ⟨hlsL, hpkL⟩
    fun _ ⟨h1, h2⟩ => cBind (cPow8 hPq (eOF rfl h2)) fun _ hpPk =>
      cAnyMV K (Bp := 1303500) (eOFL rfl h1) fun _ hxs e he =>
        cLeT (cBind (cPow8 hPq (eOF hprojOF (by rw [hprojEv]; exact hxs e (List.mem_of_mem_take he))))
          fun _ hhe => cRet (B := 3500) (by
            cases swap <;> simp only [Bool.false_eq_true, eq_self, ↓reduceIte]
            · exact eEq32L (eOF rfl (by ev_dsimp; exact hpPk)) ofT
            · exact eEq32L (eOF rfl (by ev_dsimp; exact hhe)) ofT))
          (by omega)) (by omega)

private theorem cIsAdv (hPq : PqxdhCodecOK MP hWin qcs) (nAdv : ℕ)
    {advE : Ex Γ (.list (.prod (EPB 32) (EPB 32)))} {pkE : Ex Γ (EPB 32)}
    (ha : OpFreeExpr (LF advE) = true) (haL : ∀ e ∈ (LF advE).eval ρ, e.2.length ≤ 32)
    (hpk : OpFreeExpr (LF pkE) = true) (hpkL : ((LF pkE).eval ρ).length ≤ 32) :
    CE (isAdvRegC (H0 ℓ MP) nAdv advE pkE) ρ Tr (1303500 * nAdv + 1300000) := by
  dsimp only [isAdvRegC, H0, mkStepAPqxdhHooks]
  exact cPow8Any hPq nAdv Prod.snd (fun e => .snd (v e)) false ha haL hpk hpkL rfl (fun _ _ => rfl)

private theorem cKoskBnd (hPq : PqxdhCodecOK MP hWin qcs) (nFuel : ℕ)
    {stE : Ex Γ (e2eKeyIndStateTy ℓ S)} {bndE : Ex Γ EBundleT}
    (hst : OpFreeExpr (LF stE) = true) (hstInv : KiStInv (S := S) (ℓ := ℓ) (Pt := Pt) ((LF stE).eval ρ))
    (hbnd : OpFreeExpr (LF bndE) = true) (hbIk : ((LF bndE).eval ρ).1.length ≤ 32)
    (hbSpk : ((LF bndE).eval ρ).2.2.1.length ≤ 32) (hbOpk : ∀ o ∈ ((LF bndE).eval ρ).2.2.2.2.1, o.2.length ≤ 32) :
    CE (koskBundleOkCFuel (H0 ℓ MP) nFuel stE bndE) ρ Tr
      (1303500 * min nFuel S.N_id + 1303500 * min nFuel S.N_spk_tot +
        1303500 * min nFuel S.N_opk_tot + 3910500 * nFuel + 8000000) := by
  dsimp only [koskBundleOkCFuel, isGameSpkCFuel, isGameOpkCFuel, H0, mkStepAPqxdhHooks]
  exact cLe (cLetO (Qa := fun (sb : KiStDen S ℓ Pt × (LT EBundleT).denote) =>
      KiStInv (S := S) (ℓ := ℓ) (Pt := Pt) sb.1 ∧ sb.2.1.length ≤ 32 ∧
      sb.2.2.2.1.length ≤ 32 ∧ (∀ o ∈ sb.2.2.2.2.2.1, o.2.length ≤ 32))
    (by dsimp only [liftE2EExpr, OpFreeExpr]; rw [hst, hbnd]; rfl) ⟨hstInv, hbIk, hbSpk, hbOpk⟩
    fun _ ⟨hsb, hik, hspk, hopk⟩ =>
    cBind (cFindHon (S := S) hPq nFuel rfl (fun e he => (hsb.prin e he).2.1) rfl hik) fun _ _ =>
    cBind (cIsAdv hPq nFuel rfl (fun e he => (hsb.adv e he).2) rfl hik) fun _ _ =>
    cBind (cPow8Any (τ := .prod (.prod .nat .nat) e2eSpkBundleEntryTy) hPq (min nFuel S.N_spk_tot)
      (fun e => e.2.2.1) (fun b => beSpkPk (.snd (v b)))
      true rfl (fun e he => (hsb.spk e he).2.1) rfl hspk rfl (fun _ _ => rfl)) fun _ _ =>
    cBind (cIsAdv hPq nFuel rfl (fun e he => (hsb.adv e he).2) rfl hspk) fun _ _ =>
    cBind (cOptO0 rfl hopk retOF0 fun _ hopk1 =>
      cBind (cPow8Any (τ := .prod (.prod .nat (.prod .nat .nat)) e2eOpkEntryTy) hPq (min nFuel S.N_opk_tot)
        (fun e => e.2.2.1) (fun o => oePk (.snd (v o)))
        true rfl (fun e he => (hsb.opk e he).2) rfl hopk1 rfl (fun _ _ => rfl)) fun _ _ =>
      cBind (cIsAdv hPq nFuel rfl (fun e he => (hsb.adv e he).2) rfl hopk1) fun _ _ => retOF0) fun _ _ => retOF0)
    (by omega)

private theorem cKoskSnd (hPq : PqxdhCodecOK MP hWin qcs) (nFuel : ℕ)
    {stE : Ex Γ (e2eKeyIndStateTy ℓ S)} {ikE : Ex Γ (EPB 32)}
    (hst : OpFreeExpr (LF stE) = true) (hstInv : KiStInv (S := S) (ℓ := ℓ) (Pt := Pt) ((LF stE).eval ρ))
    (hik : OpFreeExpr (LF ikE) = true) (hikL : ((LF ikE).eval ρ).length ≤ 32) :
    CE (koskSenderOkCFuel (H0 ℓ MP) nFuel stE ikE) ρ Tr (1303500 * min nFuel S.N_id + 1303500 * nFuel + 2600000) := by
  dsimp only [koskSenderOkCFuel]
  exact cLe (cLetO (Qa := fun (si : KiStDen S ℓ Pt × SignalPqxdh.Bytes) =>
      KiStInv (S := S) (ℓ := ℓ) (Pt := Pt) si.1 ∧ si.2.length ≤ 32)
    (by dsimp only [liftE2EExpr, OpFreeExpr]; rw [hst, hik]; rfl) ⟨hstInv, hikL⟩ fun _ ⟨hsi, hik1⟩ =>
    cBind (cFindHon (S := S) hPq nFuel rfl (fun e he => (hsi.prin e he).2.1) rfl hik1) fun _ _ =>
    cBind (cIsAdv hPq nFuel rfl (fun e he => (hsi.adv e he).2) rfl hik1) fun _ _ => retOF0) (by omega)

private theorem cChkProv (hPq : PqxdhCodecOK MP hWin qcs) (nFuel : ℕ)
    {stE : Ex Γ (e2eKeyIndStateTy ℓ S)} {bndE : Ex Γ EBundleT}
    (hst : OpFreeExpr (LF stE) = true) (hstInv : KiStInv (S := S) (ℓ := ℓ) (Pt := Pt) ((LF stE).eval ρ))
    (hbnd : OpFreeExpr (LF bndE) = true) (hbIk : ((LF bndE).eval ρ).1.length ≤ 32)
    (hbSpk : ((LF bndE).eval ρ).2.2.1.length ≤ 32) (hbOpk : ∀ o ∈ ((LF bndE).eval ρ).2.2.2.2.1, o.2.length ≤ 32) :
    CE (checkProvCFuel (H0 ℓ MP) nFuel stE bndE) ρ Tr
      (1303500 * min nFuel S.N_id + 1307000 * min nFuel S.N_spk_tot + 1303500 * min nFuel S.N_opk_tot + 4000000) := by
  dsimp only [checkProvCFuel, H0, mkStepAPqxdhHooks]
  exact cLe (cLetO (Qa := fun (sb : KiStDen S ℓ Pt × (LT EBundleT).denote) =>
      KiStInv (S := S) (ℓ := ℓ) (Pt := Pt) sb.1 ∧ sb.2.1.length ≤ 32 ∧
      sb.2.2.2.1.length ≤ 32 ∧ (∀ o ∈ sb.2.2.2.2.2.1, o.2.length ≤ 32))
    (by dsimp only [liftE2EExpr, OpFreeExpr]; rw [hst, hbnd]; rfl) ⟨hstInv, hbIk, hbSpk, hbOpk⟩
    fun _ ⟨hsb, hik, hspk, hopk⟩ =>
    cBind (cFindHon (S := S) hPq nFuel rfl (fun e he => (hsb.prin e he).2.1) rfl hik) fun _ _ =>
    cOptO0 rfl (fun _ _ => trivial) retOF0 fun _ _ =>
    cBind (cPow8 hPq (eOF rfl hspk)) fun _ hpBndSpk =>
    cBind (cAnyMV (min nFuel S.N_spk_tot) (Bp := 1303500) (eOFL rfl (fun e he => (hsb.spk e he).2.1)) fun _ hxs b hb =>
      cLeT (cBind (cPow8 hPq (eOF rfl (hxs b (List.mem_of_mem_take hb))))
        fun _ _ => cRet (eAndT ofT (eEq32R ofT (eOF rfl hpBndSpk)))) (by omega)) fun _ _ =>
    cLet (eAnyO (min nFuel S.N_spk_tot) 3500 rfl (fun e he => (hsb.spk e he).2.2.2.2.1) fun _ hb =>
      eLeT (eAndT ofT (eEq1568L (eOF rfl hb) ofT)) (by omega)) fun _ _ =>
    cBind (cOptO0 rfl hopk retOF0 fun _ hopk1 => cBind (cPow8 hPq (eOF rfl hopk1)) fun _ hpOpk =>
      cAnyMV (min nFuel S.N_opk_tot) (Bp := 1303500) (eOFL rfl (fun e he => (hsb.opk e he).2)) fun _ hxs o ho =>
        cLeT (cBind (cPow8 hPq (eOF rfl (hxs o (List.mem_of_mem_take ho))))
          fun _ _ => cRet (eAndT ofT (eEq32R ofT (eOF rfl hpOpk)))) (by omega))
      fun _ _ => retOF0) (by omega)

private theorem cPartner (hPq : PqxdhCodecOK MP hWin qcs)
    {sE : Ex Γ (e2eInitiatorEntryTy ℓ S)} {rE : Ex Γ (e2eRespEntryTy ℓ S)}
    (hs : OpFreeExpr (LF sE) = true) (hsL : InitEntryShort (S := S) (ℓ := ℓ) (Pt := Pt) ((LF sE).eval ρ))
    (hr : OpFreeExpr (LF rE) = true) (hrL : RespEntryShort (S := S) (ℓ := ℓ) (Pt := Pt) ((LF rE).eval ρ)) :
    CE (partnerC (H0 ℓ MP) sE rE) ρ Tr 10430000 := by
  have cOptP8 : ∀ {Δ} {ρ' : Env (liftCtx (Pt := Pt) Δ)} {pkE : Ex Δ (.opt (EPB 32))},
      OpFreeExpr (LF pkE) = true → (∀ u ∈ (LF pkE).eval ρ', u.length ≤ 32) →
      CE (optPow8C (H0 ℓ MP) pkE) ρ' (fun out => ∀ u ∈ out, u.length ≤ 32) 1300000 := fun hpk hpkL =>
    cLe (cOptO0 hpk hpkL retNone0 fun _ hpk1 =>
      cBind (cPow8 hPq (eOF rfl hpk1)) fun _ hp => cRet (eOF rfl fun _ hu => by cases hu; exact hp)) (by omega)
  dsimp only [partnerC, H0, mkStepAPqxdhHooks]
  exact cLe (cLetO (Qa := fun (sr : (LT (e2eInitiatorEntryTy ℓ S)).denote × (LT (e2eRespEntryTy ℓ S)).denote) =>
      InitEntryShort (S := S) (ℓ := ℓ) (Pt := Pt) sr.1 ∧ RespEntryShort (S := S) (ℓ := ℓ) (Pt := Pt) sr.2)
    (by dsimp only [liftE2EExpr, OpFreeExpr]; rw [hs, hr]; rfl) ⟨hsL, hrL⟩ fun _ ⟨hs1, hr1⟩ =>
    cBind (cPow8 hPq (eOF rfl hs1.2.2.2.2.2.2.1)) fun _ hsIkA =>
    cBind (cPow8 hPq (eOF rfl hr1.2.2.2.2.1.1)) fun _ _ =>
    cBind (cPow8 hPq (eOF rfl hs1.1)) fun _ hsIkB =>
    cBind (cPow8 hPq (eOF rfl hr1.1)) fun _ _ =>
    cBind (cPow8 hPq (eOF rfl hs1.2.1)) fun _ hsSpk =>
    cBind (cPow8 hPq (eOF rfl hr1.2.1)) fun _ _ =>
    cBind (cOptP8 rfl hs1.2.2.1) fun _ hsOpk => cBind (cOptP8 rfl hr1.2.2.1) fun _ _ =>
    cRet (eAndT (eAndT (eAndT (eAndT (B₂ := 3500) (eAndT (eAndT
      (eEq32L (eOF rfl hsIkA) ofT) (eEq32L (eOF rfl hsIkB) ofT)) (eEq32L (eOF rfl hsSpk) ofT))
      (by dsimp only [optPb32EqE, optEqByE, H0, mkStepAPqxdhHooks]
          apply eLeT (B' := 3500)
          · apply eLetO (Qa := fun (ab : Option SignalPqxdh.Bytes × Option SignalPqxdh.Bytes) => ∀ u ∈ ab.1, u.length ≤ 32) rfl hsOpk
            intro _ hab; apply eOptO0 rfl hab ofT; intro _ hx
            exact eOptO0 rfl (fun _ _ => trivial) ofT fun _ _ => eEq32L (eOF rfl hx) ofT
          · omega))
      (eEq32L (eOF rfl hs1.2.2.2.2.2.2.2.1) ofT))
      (eEq1568R ofT (eOF rfl hr1.2.2.2.1)))
      (eEq1568L (eOF rfl hs1.2.2.2.2.2.2.2.2) ofT))) (by omega)

private theorem cAccKeys (hPq : PqxdhCodecOK MP hWin qcs)
    {ikBSk spkBSk : Ex Γ (EPB 32)} {opkBSk? : Ex Γ (.opt (EPB 32))}
    {pqspkBSk : Ex Γ (EPB 3168)} {tp rp : Ex Γ .bool} {hdrE : Ex Γ EHdrT} {L : ℕ}
    (h1 : OpFreeExpr (LF ikBSk) = true) (h1L : ((LF ikBSk).eval ρ).length ≤ 32)
    (h2 : OpFreeExpr (LF spkBSk) = true) (h2L : ((LF spkBSk).eval ρ).length ≤ 32)
    (h3 : OpFreeExpr (LF opkBSk?) = true) (h3L : ∀ sk ∈ (LF opkBSk?).eval ρ, sk.length ≤ 32)
    (h4 : OpFreeExpr (LF pqspkBSk) = true) (h4L : ((LF pqspkBSk).eval ρ).length ≤ 3168)
    (h5 : OpFreeExpr (LF tp) = true) (h6 : OpFreeExpr (LF rp) = true)
    (h7 : OpFreeExpr (LF hdrE) = true) (h7Ik : ((LF hdrE).eval ρ).1.length ≤ 32)
    (h7Ek : ((LF hdrE).eval ρ).2.1.length ≤ 32) (h7Ct : 9 * ((LF hdrE).eval ρ).2.2.2.2.2.length ≤ L) :
    CE (acceptKeysC (H0 ℓ MP) ikBSk spkBSk opkBSk? pqspkBSk tp rp hdrE) ρ
      (fun out => ∀ dk ∈ out, DrKeyShort (ℓ := ℓ) (Pt := Pt) dk) (110 * L + 275000000) := by
  let tInp := LT (Computational.Proofs.E2E.Dsl.PqxdhSimTypes.accInpTy ℓ)
  dsimp only [acceptKeysC, H0, mkStepAPqxdhHooks]
  refine cLe (cLetO (Qa := fun (inp : tInp.denote) =>
      inp.1.length ≤ 32 ∧ inp.2.1.length ≤ 32 ∧ (∀ sk ∈ inp.2.2.1, sk.length ≤ 32) ∧
      inp.2.2.2.1.length ≤ 3168 ∧ inp.2.2.2.2.2.2.1.length ≤ 32 ∧
      inp.2.2.2.2.2.2.2.1.length ≤ 32 ∧ 9 * inp.2.2.2.2.2.2.2.2.2.2.2.length ≤ L)
    (by dsimp only [OpFreeExpr, liftE2EExpr]; rw [h1, h2, h3, h4, h5, h6, h7]; rfl)
    ⟨h1L, h2L, h3L, h4L, h7Ik, h7Ek, h7Ct⟩ fun inp ⟨hikB, hspkB, hopkB, hpqB, hikA, hekA, hct⟩ =>
    cIte0 (eNotT (eAndT ofT (eAndT ofT (eAndT
      (eEqNT (ePbLenW 32 (by decide) (L := 288) (P0 := Tr)
        (eOF rfl ⟨by change 9 * inp.2.2.2.2.2.2.1.length ≤ 288; omega, trivial⟩)) ofT)
      (eEqNT (ePbLenW 32 (by decide) (L := 288) (P0 := Tr)
        (eOF rfl ⟨by change 9 * inp.2.2.2.2.2.2.2.1.length ≤ 288; omega, trivial⟩)) ofT)))))
      (fun _ => retNone0) fun _ =>
    cBind (cIsCan hPq (eOF rfl hekA)) fun _ _ => cIteO0 rfl retNone0 <|
    cBind (cX25519 hPq (eOF rfl ⟨hspkB, hikA⟩)) fun _ hdh1 => cIte0 (eNotT (eDhNZ ofT)) (fun _ => retNone0) fun _ =>
    cBind (cX25519 hPq (eOF rfl ⟨hikB, hekA⟩)) fun _ hdh2 => cIte0 (eNotT (eDhNZ ofT)) (fun _ => retNone0) fun _ =>
    cBind (cX25519 hPq (eOF rfl ⟨hspkB, hekA⟩)) fun _ hdh3 => cIte0 (eNotT (eDhNZ ofT)) (fun _ => retNone0) fun _ =>
    cBind (Qa := fun (out : Option (Option SignalPqxdh.Bytes)) => ∀ o ∈ out, ∀ d ∈ o, d.length ≤ 32)
      (cOptO0 rfl (fun _ _ => trivial)
        (cOptO0 rfl (fun _ _ => trivial) (cRet (eOF rfl fun _ ho => by cases ho; intro _ hd; nomatch hd)) fun _ _ => retNone0)
        fun _ _ => cOptO0 rfl hopkB retNone0 fun _ hosk =>
          cBind (cX25519 hPq (eOF rfl ⟨hosk, hekA⟩)) fun _ hdh4 =>
            cRet (eOF rfl fun _ ho => by cases ho; intro _ hd; cases hd; exact hdh4)) fun _ hdh4Opt =>
    cOptO0 rfl hdh4Opt retNone0 fun _ hdh4? =>
    cIte0 (eNotT (by dsimp only [dhOptNonZeroE]; exact eLeT (B' := 120000) (eOptM ofT (fun _ => ofT) fun _ _ => eDhNZ ofT) (by omega)))
      (fun _ => retNone0) fun _ =>
    cIte0 (eNotT (eEqNT (ePbLenW 1568 (by decide) (L := L) (P0 := Tr) (eOF rfl ⟨hct, trivial⟩)) ofT)) (fun _ => retNone0) fun _ =>
    cBind (cKemDec hPq (L := L) (eOF rfl ⟨hpqB, hct⟩)) fun _ hss? =>
    cOptO0 rfl hss? retNone0 fun _ hss =>
    cBind (cHkdf96 hPq (L := 1728)
      (eMono (eBuildSec rfl hdh1 rfl hdh2 rfl hdh3 rfl hdh4? rfl hss) (fun _ hy => by omega) le_rfl)) fun _ hdk =>
    cRet (eOF rfl fun _ hd => by cases hd; exact hdk)) (by omega)

private theorem especE2E_kiQueryOkE (hS : SetupFits32 S) (hPq : PqxdhCodecOK MP hWin qcs) (nPrins nInst : ℕ)
    (σv : (LT (e2eDrvStateTy S ℓ)).denote) (kq : KeyIndQuery S)
    (hmb : ∀ e ∈ σv.1.1, e.2.length ≤ 32) (hb32 : Bundle32OkProp (S := S) (ℓ := ℓ) (.inl (.inl kq))) :
    ESpecE2E ℓ w MP hWin qcs (kiQueryOkE nPrins nInst (.fst (.var .zero)) (.snd (.var .zero)))
      (Env.cons (σv, keyIndQenc (ℓ := ℓ) (Pt := Pt) kq) .nil : Env (liftCtx (Pt := Pt) [.prod (e2eDrvStateTy S ℓ) (EKiQT S)]))
      Tr (1307000 * nPrins + 76000 * nInst + 1305000) := by
  let tMP := (LT (e2eMirrorPrinEntryTy (ℓ := ℓ) S)).denote
  have hInitIk : ∀ {Δ} {ρ' : Env (liftCtx (Pt := Pt) Δ)} (dsE : Ex Δ (e2eMirrorBaseTy S ℓ)) (bndE : Ex Δ EBundleT),
      OpFreeExpr (LF dsE) = true → (∀ e ∈ ((LF dsE).eval ρ').1, e.2.length ≤ 32) →
      OpFreeExpr (LF bndE) = true → ((LF bndE).eval ρ').1.length ≤ 32 →
      EE (bhDrvInitiateIkOkE nPrins dsE bndE) ρ' Tr (1307000 * nPrins + 1300000) := fun dsE bndE hds hmb' hbnd hbIk => by
    dsimp only [bhDrvInitiateIkOkE]
    exact eLe (eLetE (ePrC (eOF (e := mbPrins dsE) (Q := fun (xs : List tMP) => ∀ e ∈ xs, e.2.length ≤ 32) hds hmb')
        (ePrC (eOF (e := bndIkB bndE) (Q := fun (x : SignalPqxdh.Bytes) => x.length ≤ 32) hbnd hbIk)
          (ePow8 hPq (eOF (e := bndIkB bndE) hbnd hbIk)))) fun _ ⟨hp1, _, _⟩ =>
      eNotT (eAnyO nPrins 1307000 rfl hp1 fun _ he => eLeT (eAndT
        (eEq32L (ePow8 hPq (eOF rfl he)) ofT) (eNotT (eEq32L (eOF rfl he) ofT))) (by omega))) (by omega)
  have hOpk : ∀ uib ∈ (LF (kqAsInitiateOPK? (.var .zero : Ex [EKiQT S] (EKiQT S)))).eval
      (.cons (keyIndQenc (ℓ := ℓ) (Pt := Pt) kq) .nil), uib.2.2.1.length ≤ 32 := by
    cases kq <;> intro _ huib <;>
      dsimp only [kqAsInitiateOPK?, kqR4, kqR3, kqR2, kqR1, optSumLeft?, optSumRight?, sumRight?,
        liftE2EExpr, liftVar, Expr.v0, Expr.eval, Env.get, keyIndQenc, bundleV] at huib <;>
      cases huib; exact hb32.1.le
  have hNoOpk : ∀ uib ∈ (LF (kqAsInitiateNoOPK? (.var .zero : Ex [EKiQT S] (EKiQT S)))).eval
      (.cons (keyIndQenc (ℓ := ℓ) (Pt := Pt) kq) .nil), uib.2.2.1.length ≤ 32 := by
    cases kq <;> intro _ huib <;>
      dsimp only [kqAsInitiateNoOPK?, kqR5, kqR4, kqR3, kqR2, kqR1, optSumLeft?, optSumRight?, sumRight?,
        liftE2EExpr, liftVar, Expr.v0, Expr.eval, Env.get, keyIndQenc, bundleV] at huib <;>
      cases huib; exact hb32.1.le
  dsimp only [kiQueryOkE, bhDrvKiQueryOkE]
  apply eLe
  · apply eLetO (Qa := fun (p : (LT (.prod (e2eDrvStateTy S ℓ) (EKiQT S))).denote) =>
        (∀ e ∈ p.1.1.1, e.2.length ≤ 32) ∧ p.2 = keyIndQenc (ℓ := ℓ) (Pt := Pt) kq) rfl (by ev_dsimp; exact ⟨hmb, rfl⟩)
    rintro _ ⟨hpMb, hpKq⟩
    refine eAndT (Q₁ := Tr) (Q₂ := Tr) (B₁ := 1307000 * nPrins + 1300000) (B₂ := 76000 * nInst + 5000) ?_ ?_
    · exact eLeT (eLetO (Qa := fun (dq : (LT (.prod (e2eMirrorBaseTy S ℓ) (EKiQT S))).denote) =>
          (∀ e ∈ dq.1.1, e.2.length ≤ 32) ∧ dq.2 = keyIndQenc (ℓ := ℓ) (Pt := Pt) kq)
        rfl ⟨hpMb, hpKq⟩ fun _ ⟨hdqMb, hdqKq⟩ => eIteT ofT ofT (eOptM
          (eOFM rfl (by dsimp only [kqAsInitiateOPK?, kqR4, kqR3, kqR2, kqR1, optSumLeft?, optSumRight?,
              sumRight?, Expr.v0]; ev_dsimp; rw [hdqKq]; exact hOpk))
          (fun _ => eOptM (eOFM rfl (by dsimp only [kqAsInitiateNoOPK?, kqR5, kqR4, kqR3, kqR2, kqR1, optSumLeft?,
              optSumRight?, sumRight?, Expr.v0]; ev_dsimp; rw [hdqKq]; exact hNoOpk))
            (fun _ => eOptO0 rfl (fun _ _ => trivial) ofT fun _ _ => by
              dsimp only [bhDrvAcceptIkOkE]
              exact eLetO (Qa := fun (p : List tMP × SignalPqxdh.Bytes) => ∀ e ∈ p.1, e.2.length ≤ 32)
                rfl (by ev_dsimp; exact hdqMb) fun _ hp =>
                eAnyO nPrins 3500 rfl hp fun _ he => eLeT (eEq32L (eOF rfl he) ofT) (by omega))
            (fun uib huib => eAndT ofT (hInitIk _ _ rfl (by ev_dsimp; exact hdqMb) rfl (by ev_dsimp; exact huib uib rfl))))
          (fun uib huib => eAndT ofT (hInitIk _ _ rfl (by ev_dsimp; exact hdqMb) rfl (by ev_dsimp; exact huib uib rfl))))) (by omega)
    · exact eLeT (eOptM ofT
        (fun _ => eOptO0 rfl (fun _ _ => trivial) ofT fun _ _ => by
          dsimp only [bhOpkRespPromotedE]
          exact eNotT (eLetE (ePrT ofT (ePrT ofT (ePrT ofT (eFv hS.2.2.1 ofT)))) fun _ _ =>
            eAnyO nInst 76000 rfl (fun _ _ => trivial) fun _ _ => eLeT (eAndT (eAndT
              (eOptO0 rfl (fun _ _ => trivial) ofT fun _ _ => eFinEq hS.1 ofT)
              (eOptO0 rfl (fun _ _ => trivial) ofT fun _ _ => eFinEq hS.2.1 ofT))
              (eOptO0 rfl (fun _ _ => trivial) ofT fun _ _ => eEqNT (eU32ToN ofT) ofT)) (by omega)))
        (fun _ _ => by
          dsimp only [bhNoOpkRespPromotedE]
          exact eNotT (eLetO (Qa := Tr) rfl trivial fun _ _ => eAnyO nInst 10000 rfl (fun _ _ => trivial) fun _ _ =>
            eLeT (eAndT (eOptO0 rfl (fun _ _ => trivial) ofT fun _ _ => eFinEq hS.1 ofT) ofT) (by omega)))) (by omega)
  · omega

/-! ### Per-Branch `CSpecE2E` Bounds for All 14 `pqxdh1KeyRealBodyClampedG` Arms -/

private theorem cspecE2E_genSpkBFuel (hS : SetupFits32 S) (hPq : PqxdhCodecOK MP hWin qcs) (nFuel : ℕ)
    (stV : Var Γ (e2eKeyIndStateTy ℓ S)) (uE : Ex Γ (EFinT S.N_id)) (jE : Ex Γ (EFinT S.N_recv))
    (hstInv : KiStInv (S := S) (ℓ := ℓ) (Pt := Pt) (ρ.get (liftVar stV)))
    (hu : OpFreeExpr (LF uE) = true) (hj : OpFreeExpr (LF jE) = true) :
    CE (genSpkBFuel (H0 ℓ MP) nFuel stV uE jE) ρ Tr 200000000 := by
  dsimp only [genSpkBFuel, finValE, H0, mkStepAPqxdhHooks]
  exact cLe (cLet (ePr (Q := fun p => p.2 < 2 ^ 32) (eFv hS.1 (eOFT hu)) (eFv hS.2.1 (eOFT hj)) fun _ _ _ h2 => h2)
    fun _ huj => cIteO0 rfl retOF0 <| cOpt0
      (eFindM (min nFuel S.N_id) 0 rfl
        (by dsimp only [stPrin]; ev_dsimp; exact fun e he => (hstInv.prin e he).2.2.1) fun _ _ => ofT)
      (fun _ => retOF0) fun uFound huFound =>
      let hsecSign : uFound.2.2.2.1.length ≤ 32 := huFound uFound rfl
      cBind cSBytes32 fun _ hspkSk => cBind (cX25519B hPq (eOF rfl hspkSk)) fun _ hspkPk =>
      cBind cSRand64 fun _ hrSpk => cBind (cSigSign hPq (ePr
        (eOF (Q := fun (x : SignalPqxdh.Bytes) => x.length ≤ 32) rfl (by dsimp only [peSecSign]; ev_dsimp; exact hsecSign))
        (ePrC (eMono (Q' := fun (y : SignalPqxdh.Bytes) => y.length ≤ 1569) (eEncECW (eOF rfl (by ev_dsimp; exact hspkPk)))
          (fun _ hy => by omega) le_rfl) (eOF (Q := fun (x : SignalPqxdh.Bytes) => x.length ≤ 64) rfl (by ev_dsimp; exact hrSpk)))
        fun _ _ a b => ⟨a, b.1, b.2⟩)) fun _ _ =>
      cBind (cSKemKG hPq) fun _ hpqKp => cBind cSRand64 fun _ hrPq =>
      cBind (cSigSign hPq (ePr
        (eOF (Q := fun (x : SignalPqxdh.Bytes) => x.length ≤ 32) rfl (by dsimp only [peSecSign]; ev_dsimp; exact hsecSign))
        (ePrC (especE2E_pbytesCons_short SignalPqxdh.TAG_KYBER_1024 1568 (by decide) (eOF rfl (by ev_dsimp; exact hpqKp.1)))
          (eOF (Q := fun (x : SignalPqxdh.Bytes) => x.length ≤ 64) rfl (by ev_dsimp; exact hrPq)))
        fun _ _ a b => ⟨a, b.1, b.2⟩)) fun _ _ =>
      cRet (ePrT (by dsimp only [rBundleE]
                     exact eInrT (eInrT (eInrT (eInrT (eInlT (ePrT ofT (ePrT (eU32N (eOF rfl huj))
                       (ePrT ofT (ePrT ofT (ePrT ofT (ePrT (eU32N (eOF rfl huj)) ofT))))))))))) ofT)) (by omega)

private theorem cspecE2E_initiateCFuel (hS : SetupFits32 S) (hPq : PqxdhCodecOK MP hWin qcs)
    (nFuel L : ℕ) (stV : Var Γ (e2eKeyIndStateTy ℓ S)) (sidE : Ex Γ (ESidT S))
    (uE : Ex Γ (EFinT S.N_id)) (bndE : Ex Γ EBundleT)
    (hstInv : KiStInv (S := S) (ℓ := ℓ) (Pt := Pt) (ρ.get (liftVar stV)))
    (hsid : OpFreeExpr (LF sidE) = true) (hu : OpFreeExpr (LF uE) = true) (hbnd : OpFreeExpr (LF bndE) = true)
    (hbIk : ((LF bndE).eval ρ).1.length ≤ 32) (hbSpk : ((LF bndE).eval ρ).2.2.1.length ≤ 32)
    (hbOpk : ∀ o ∈ ((LF bndE).eval ρ).2.2.2.2.1, o.2.length ≤ 32)
    (hbWire : 9 * ((LF bndE).eval ρ).2.2.2.1.length + 9 * ((LF bndE).eval ρ).2.2.2.2.2.2.1.length +
      9 * ((LF bndE).eval ρ).2.2.2.2.2.2.2.length ≤ L) :
    CE (initiateCFuel (H0 ℓ MP) nFuel stV sidE uE bndE) ρ Tr
      (6517500 * min nFuel S.N_id + 2610500 * min nFuel S.N_spk_tot + 2607000 * min nFuel S.N_opk_tot +
        120000 * min nFuel S.N_send_tot + 10430000 * min nFuel S.N_recv_tot + 3910500 * nFuel + 306 * L + 400000000) := by
  let BndDen := SignalPqxdh.Bytes × UInt32 × SignalPqxdh.Bytes × SignalPqxdh.Bytes ×
    Option (UInt32 × SignalPqxdh.Bytes) × UInt32 × SignalPqxdh.Bytes × SignalPqxdh.Bytes
  let BndOk : BndDen → Prop := fun b =>
    b.1.length ≤ 32 ∧ b.2.2.1.length ≤ 32 ∧ (∀ o ∈ b.2.2.2.2.1, o.2.length ≤ 32) ∧
    9 * b.2.2.2.1.length + 9 * b.2.2.2.2.2.2.1.length + 9 * b.2.2.2.2.2.2.2.length ≤ L
  dsimp only [initiateCFuel]; apply cLe
  · apply cLet (Qa := fun (sub : (LT (ESidT S)).denote × ℕ × BndDen) => BndOk sub.2.2)
      (ePr (eOFT hsid) (ePr (Q := fun (p : ℕ × BndDen) => BndOk p.2) (eFvH0 hS.1 (eOFT hu))
        (eOF (Q := BndOk) hbnd ⟨hbIk, hbSpk, hbOpk, hbWire⟩) fun _ _ _ h => h) fun _ _ _ h => h)
    rintro sub ⟨hsIk, hsSpk, hsOpk, hsWire⟩
    apply cIte0 (eAnyO (min nFuel S.N_send_tot) 120000 rfl (fun _ _ => trivial) fun _ _ => eSidEq hS) (fun _ => retOF0)
    intro _
    apply cOpt0 (eFindM (min nFuel S.N_id) 0 rfl
        (P := fun (e : (LT (.prod .nat e2ePrincipalEntryTy)).denote) => e.2.1.length ≤ 32 ∧ e.2.2.1.length ≤ 32)
        (by dsimp only [stPrin]; ev_dsimp; exact fun e he => ⟨(hstInv.prin e he).1, (hstInv.prin e he).2.1⟩) fun _ _ => ofT)
      (fun _ => retOF0)
    intro uFound huFound
    have huSec0 : uFound.2.1.length ≤ 32 := (huFound uFound rfl).1
    have huIkPk : uFound.2.2.1.length ≤ 32 := (huFound uFound rfl).2
    apply cBind (cKoskBnd hPq nFuel rfl (by ev_dsimp; exact hstInv) rfl (by ev_dsimp; exact hsIk)
      (by ev_dsimp; exact hsSpk) (by ev_dsimp; exact hsOpk))
    intro _ _; apply cIteO0 rfl retOF0
    apply cBind cSBytes32; intro _ hekASk; apply cBind cSBytes32; intro _ hkemCoins
    apply cBind (Qa := fun (pk : SignalPqxdh.Bytes) => pk.length ≤ 32) (by
      dsimp only [resolveSigPkCFuel]; apply cLe (B' := 1303500 * min nFuel S.N_id + 1300000)
      · apply cLetO (Qa := fun (pi : List (LT (.prod .nat e2ePrincipalEntryTy)).denote × SignalPqxdh.Bytes) =>
          (∀ e ∈ pi.1, e.2.2.1.length ≤ 32) ∧ (∀ e ∈ pi.1, e.2.2.2.2.1.length ≤ 32) ∧ pi.2.length ≤ 32)
          rfl (by dsimp only [stPrin, bndIkB]; ev_dsimp; exact ⟨fun e he => (hstInv.prin e he).2.1, fun e he => (hstInv.prin e he).2.2.2, hsIk⟩)
        rintro _ ⟨h1, h2, h3⟩
        apply cBind (cFindHon (S := S) hPq nFuel rfl (by ev_dsimp; exact h1) rfl (by ev_dsimp; exact h3))
        intro h hh; apply cRet; apply eOF rfl
        cases h with | none => exact h3 | some pe => exact h2 pe (hh pe rfl)
      · omega)
    intro _ hsigPkB
    apply cLe (B' := 3910500 * min nFuel S.N_id + 1307000 * min nFuel S.N_spk_tot +
      1303500 * min nFuel S.N_opk_tot + 10430000 * min nFuel S.N_recv_tot + 306 * L + 361000000)
    · apply cBind (cSigVer hPq (L := L + 297) (ePr (eOF (Q := fun (z : SignalPqxdh.Bytes) => z.length ≤ 32) rfl (by ev_dsimp; exact hsigPkB))
        (ePr (Q := fun (p : SignalPqxdh.Bytes × SignalPqxdh.Bytes) => 9 * p.1.length + 9 * p.2.length ≤ L + 297)
          (eEncECW (eOF rfl (by dsimp only [bndSpkB]; ev_dsimp; exact hsSpk)))
          (eOF (Q := fun (z : SignalPqxdh.Bytes) => 9 * z.length ≤ L) rfl (by dsimp only [bndSpkSig]; ev_dsimp; omega))
          fun _ _ h1 h2 => by dsimp only; omega) fun _ _ a b => ⟨a, b⟩))
      intro _ _
      apply cBind (cSigVer hPq (L := L + 9) (ePr (eOF (Q := fun (z : SignalPqxdh.Bytes) => z.length ≤ 32) rfl (by ev_dsimp; exact hsigPkB))
        (ePr (Q := fun (p : SignalPqxdh.Bytes × SignalPqxdh.Bytes) => 9 * p.1.length + 9 * p.2.length ≤ L + 9)
          (eLe (B' := 12 * L + 2600000) (especE2E_pbytesCons1568_wire SignalPqxdh.TAG_KYBER_1024
            (L := 9 * sub.2.2.2.2.2.2.2.2.1.length) (eOF rfl (by dsimp only [bndPqB]; ev_dsimp; exact le_rfl))) (by omega))
          (eOF (Q := fun (z : SignalPqxdh.Bytes) => 9 * z.length ≤ 9 * sub.2.2.2.2.2.2.2.2.2.length)
            rfl (by dsimp only [bndPqSig]; ev_dsimp; exact le_rfl))
          fun _ _ h1 h2 => by dsimp only; omega) fun _ _ a b => ⟨a, b⟩))
      intro _ _; apply cIteO0 rfl retOF0
      apply cBind (cKemEnc hPq (L := L) (eOF rfl (by dsimp only [bndPqB]; ev_dsimp; exact ⟨by omega, hkemCoins⟩)))
      intro _ henc?; apply cOptO0 rfl henc? retOF0; rintro _ ⟨hsc1, hsc2⟩
      apply cLe (B' := 3910500 * min nFuel S.N_id + 1307000 * min nFuel S.N_spk_tot +
        1303500 * min nFuel S.N_opk_tot + 10430000 * min nFuel S.N_recv_tot + 237000000)
      · apply cBind (cX25519B hPq (eOF rfl (by ev_dsimp; exact hekASk))); intro _ hekAPk
        apply cBind (cX25519 hPq (eOF rfl (by dsimp only [bndSpkB]; ev_dsimp; exact ⟨huSec0, hsSpk⟩))); intro _ hdh1
        apply cBind (cX25519 hPq (eOF rfl (by dsimp only [bndIkB]; ev_dsimp; exact ⟨hekASk, hsIk⟩))); intro _ hdh2
        apply cBind (cX25519 hPq (eOF rfl (by dsimp only [bndSpkB]; ev_dsimp; exact ⟨hekASk, hsSpk⟩))); intro _ hdh3
        apply cBind (Qa := fun (o : Option SignalPqxdh.Bytes) => ∀ d ∈ o, d.length ≤ 32)
          (cOptO0 rfl (by dsimp only [bndOpkB]; ev_dsimp; exact hsOpk) retNone0 fun _ hopk1 =>
            cBind (cX25519 hPq (eOF rfl (by ev_dsimp; exact ⟨hekASk, hopk1⟩))) fun _ hd =>
              cRet (eOF rfl fun _ hu => by cases hu; exact hd))
        intro _ hdh4?
        apply cBind (cHkdf96 hPq (L := 1728) (eMono (eBuildSec rfl (by ev_dsimp; exact hdh1)
          rfl (by ev_dsimp; exact hdh2) rfl (by ev_dsimp; exact hdh3) rfl (by ev_dsimp; exact hdh4?)
          rfl (by ev_dsimp; exact hsc1)) (fun _ hy => by omega) le_rfl))
        intro _ hdrKeyReal
        apply cBind (by
          dsimp only [honestPeerCFuel]
          exact cLeT (B' := 1303500 * min nFuel S.N_id + 1300000) (cBind (cFindHon (S := S) hPq nFuel rfl
            (by dsimp only [stPrin]; ev_dsimp; exact fun e he => (hstInv.prin e he).2.1)
            rfl (by dsimp only [bndIkB]; ev_dsimp; exact hsIk)) fun _ _ => retOF0) (by omega))
        intro _ _
        apply cBind (cChkProv hPq nFuel rfl (by ev_dsimp; exact hstInv) rfl
          (by ev_dsimp; exact hsIk) (by ev_dsimp; exact hsSpk)
          (by ev_dsimp; exact hsOpk))
        intro _ _
        apply cLetO (Qa := fun (hdrOut : (hdrT (ℓ := ℓ) (Pt := Pt)).denote) => HdrShort (ℓ := ℓ) (Pt := Pt) hdrOut)
          rfl (by ev_dsimp; exact ⟨huIkPk, hekAPk, hsc2⟩)
        intro _ hhdrOut
        apply cLetO (Qa := fun (sessV : (LT (e2eInitiatorEntryTy ℓ S)).denote) => InitEntryShort (S := S) (ℓ := ℓ) (Pt := Pt) sessV)
          rfl (by
            dsimp only [InitEntryShort, bndIkB, bndSpkB, optMapE, eCaseOpt, bndOpkB, hdrT]; ev_dsimp
            refine ⟨hsIk, hsSpk, fun _ hpk => ?_, hekASk, hdrKeyReal, hdrKeyReal, hhdrOut⟩
            cases hopt : sub.2.2.2.2.2.2.1 with
            | none => rw [hopt] at hpk; nomatch hpk
            | some o0 => rw [hopt] at hpk; cases hpk; exact hsOpk o0 (by simp [hopt]))
        intro _ hsessV
        apply cBind (Qa := fun (o : Option (LT EDrKeyT).denote) => ∀ dk ∈ o, DrKeyShort (ℓ := ℓ) (Pt := Pt) dk) (by
          dsimp only [partnerRandKeyCFuel]; apply cLe (B' := 10430000 * min nFuel S.N_recv_tot)
          · apply cLetO (Qa := fun (rs : List (LT (e2eRespEntryTy ℓ S)).denote × (LT (e2eInitiatorEntryTy ℓ S)).denote) =>
              (∀ re ∈ rs.1, RespEntryShort (S := S) (ℓ := ℓ) (Pt := Pt) re) ∧ InitEntryShort (S := S) (ℓ := ℓ) (Pt := Pt) rs.2)
              rfl (by dsimp only [stResp]; ev_dsimp; exact ⟨hstInv.resp, hsessV⟩)
            rintro _ ⟨hrs1, hs1⟩
            apply cBind (cFindMV (min nFuel S.N_recv_tot) (Bp := 10430000)
              (Q := fun (fnd : Option (LT (e2eRespEntryTy ℓ S)).denote) => ∀ re ∈ fnd, RespEntryShort (S := S) (ℓ := ℓ) (Pt := Pt) re)
              (eOFL rfl (by ev_dsimp; exact hrs1)) (fun _ hxs r hr => cPartner hPq rfl (by ev_dsimp; exact hs1) rfl (hxs r (List.mem_of_mem_take hr)))
              (fun _ hxs => ⟨(fun _ h => nomatch h), fun r hr _ hre => by cases hre; exact hxs r (List.mem_of_mem_take hr)⟩))
            intro fnd hfnd; apply cRet; apply eOF rfl
            cases fnd with
            | none => exact fun _ h => nomatch h
            | some r0 => intro _ hrk; cases hrk; exact (hfnd r0 rfl).2.2.2.2.2.2
          · omega)
        intro _ _
        apply cBind (cOptM ofT (fun _ => cLeT cSDrKey le_rfl) fun _ _ => retOF0); intro _ _
        exact cBind (cFindHon (S := S) hPq nFuel rfl
          (by dsimp only [stPrin]; ev_dsimp; exact fun e he => (hstInv.prin e he).2.1)
          rfl (by dsimp only [bndIkB]; ev_dsimp; exact hsIk)) fun _ _ => retOF0
      · omega
    · omega
  · omega

local macro "accept_common_mid " hS:ident hPq:ident nFuel:ident hstInv:ident hIk32:ident
    kFound:ident hk0:ident bFound:ident hb0:ident : tactic => `(tactic| (
  apply cBind
  · exact cKoskSnd $hPq $nFuel rfl (by ev_dsimp; exact $hstInv) rfl (by dsimp only [hdrIkA]; ev_dsimp; exact $hIk32)
  intro _ _; apply cIteO0 rfl retOF0
  apply cOpt0 (eFindM (min $nFuel S.N_id) 5000 rfl
      (P := fun (e : (LT (.prod .nat e2ePrincipalEntryTy)).denote) => e.2.1.length ≤ 32 ∧ e.2.2.1.length ≤ 32)
      (by dsimp only [stPrin]; ev_dsimp; exact fun e he => ⟨($hstInv).prin e he |>.1, ($hstInv).prin e he |>.2.1⟩)
      fun _ _ => eLeT (eEqNT ofT (eFvH0 ($hS).1 ofT)) (by omega)) (fun _ => retOF0)
  intro $kFound hkFound; have $hk0 := hkFound $kFound rfl
  apply cOpt0 (eFindM (min $nFuel S.N_spk_tot) 20000 rfl
      (P := fun (e : (LT (.prod (.prod .nat .nat) e2eSpkBundleEntryTy)).denote) =>
        e.2.1.length ≤ 32 ∧ e.2.2.1.length ≤ 32 ∧ e.2.2.2.2.1.length ≤ 3168 ∧ e.2.2.2.2.2.1.length ≤ 1568)
      (by dsimp only [stSpk]; ev_dsimp; exact fun e he =>
        ⟨($hstInv).spk e he |>.1, ($hstInv).spk e he |>.2.1, ($hstInv).spk e he |>.2.2.2.1, ($hstInv).spk e he |>.2.2.2.2.1⟩)
      fun _ _ => eLeT (eN2Eq ofT (ePrT (eFvH0 ($hS).1 ofT) (eFvH0 ($hS).2.1 ofT))) (by omega)) (fun _ => retOF0)
  intro $bFound hbFound; have $hb0 := hbFound $bFound rfl))

local macro "accept_common_tail " hS:ident hPq:ident nFuel:ident L:ident hstInv:ident
    hk0:ident hb0:ident hIk32:ident hEk32:ident hCtL:ident hopkSk:term:arg bSt:term:arg hStE:term:arg hopkPk:term:arg : tactic => `(tactic| (
  apply cLet (eChkSeen (S := S) $nFuel rfl (by dsimp only [stSeen]; ev_dsimp; exact ($hstInv).seen) (eFvH0T ($hS).1 ofT) rfl rfl rfl)
  intro _ _
  apply cBind
  · exact cAccKeys $hPq (L := $L) rfl (by dsimp only [peSec0]; ev_dsimp; exact ($hk0).1)
      rfl (by dsimp only [beSpkSk]; ev_dsimp; exact ($hb0).1) rfl $hopkSk
      rfl (by dsimp only [bePqSk]; ev_dsimp; exact ($hb0).2.2.1)
      rfl rfl rfl (by ev_dsimp; exact $hIk32) (by ev_dsimp; exact $hEk32) (by ev_dsimp; exact $hCtL)
  intro _ hacc?; apply cOptO0 rfl hacc? retOF0; intro _ hdrk
  refine cBind (cFindHon (S := S) $hPq $nFuel rfl
      (by dsimp only [stPrin]; ev_dsimp; exact fun e he => (($hstInv).prin e he).2.1)
      rfl (by dsimp only [hdrIkA]; ev_dsimp; exact $hIk32)) fun _ _ =>
    cBind (by dsimp only [recordRespCFuel]
              exact cLe (B' := 10430000 * min $nFuel S.N_send_tot + $bSt + 300000)
                (cLet (ePrC (B₁ := $bSt) (Q₁ := fun (st : KiStDen S ℓ Pt) => ∀ ie ∈ st.2.2.2.2.1, InitEntryShort (S := S) (ℓ := ℓ) (Pt := Pt) ie) ($hStE) (eOF rfl (by
                  dsimp only [RespEntryShort, peIkPk, beSpkPk, oePk, bePqPk, isSomeE]; ev_dsimp
                  exact ⟨($hk0).2, ($hb0).2.1, $hopkPk, ($hb0).2.2.2, ⟨$hIk32, $hEk32⟩, hdrk, hdrk⟩))) fun _ ⟨hs1, hr1⟩ =>
                cBind (cFindMV (min $nFuel S.N_send_tot) (Q := Tr) (Bp := 10430000) (eOFL rfl hs1)
                    (fun _ hxs s hs0 => cPartner $hPq rfl (hxs s (List.mem_of_mem_take hs0)) rfl hr1)
                    (fun _ _ => ⟨trivial, fun _ _ => trivial⟩)) fun _ _ =>
                  cBind (cOptM ofT (fun _ => cLeT cSDrKey le_rfl) fun _ _ => retOF0) fun _ _ => retOF0) (by omega))
      fun _ _ => retOF0))

private theorem cspecE2E_acceptOpkBFuel (hS : SetupFits32 S) (hPq : PqxdhCodecOK MP hWin qcs)
    (nFuel L : ℕ) (stV : Var Γ (e2eKeyIndStateTy ℓ S))
    (kE : Ex Γ (EFinT S.N_id)) (jE : Ex Γ (EFinT S.N_recv)) (oE : Ex Γ (EFinT S.N_opk)) (hdrE : Ex Γ EHdrT)
    (hstInv : KiStInv (S := S) (ℓ := ℓ) (Pt := Pt) (ρ.get (liftVar stV)))
    (hk : OpFreeExpr (LF kE) = true) (hj : OpFreeExpr (LF jE) = true)
    (ho : OpFreeExpr (LF oE) = true) (hhdr : OpFreeExpr (LF hdrE) = true)
    (hWire : 9 * ((LF hdrE).eval ρ).1.length + 9 * ((LF hdrE).eval ρ).2.1.length + 9 * ((LF hdrE).eval ρ).2.2.2.2.2.length ≤ L) :
    CE (acceptOpkBFuel (H0 ℓ MP) nFuel stV kE jE oE hdrE) ρ Tr
      (2612000 * min nFuel S.N_id + 20000 * min nFuel S.N_spk_tot + 135000 * min nFuel S.N_opk_tot +
        10430000 * min nFuel S.N_send_tot + 20000 * min nFuel S.N_recv_tot + 1303500 * nFuel + 134 * L + 285000000) := by
  dsimp only [acceptOpkBFuel]; apply cLe
  · apply cLetO (Qa := fun (args : (Fin S.N_id × Fin S.N_recv × Fin S.N_opk) × (hdrT (ℓ := ℓ) (Pt := Pt)).denote) =>
        9 * args.2.1.length + 9 * args.2.2.1.length + 9 * args.2.2.2.2.2.2.length ≤ L)
      (by dsimp only [OpFreeExpr, liftE2EExpr]; rw [hk, hj, ho, hhdr]; rfl) hWire
    intro args hargs
    apply cIte0 (by dsimp only [finValE, optPu32EqE, optEqByE, H0, mkStepAPqxdhHooks]
                    exact eNotF (eAndR (eU32Eq (ePrT ofT (eU32N (eFv hS.2.1 ofT))))
                      (eAndR (eU32Eq (ePrT ofT (eU32N (eFv hS.2.1 ofT))))
                        (eAndR (eLeT (B' := 20000) (eLetE (ePrT ofT (eSomeT (eU32N (eFv hS.2.2.1 ofT)))) fun _ _ =>
                          eOptM ofT (fun _ => ofT) fun _ _ => eOptM ofT (fun _ => ofT) fun _ _ => eU32Eq ofT) (by omega))
                          (eAndB (eLen32 (L := L) rfl (by dsimp only [hdrIkA]; ev_dsimp; omega))
                                 (eLen32 (L := L) rfl (by dsimp only [hdrEkA]; ev_dsimp; omega))))))) (fun _ => retOF0)
    intro hb; have hIk32 : args.2.1.length ≤ 32 := (hb rfl).1.le
    have hEk32 : args.2.2.1.length ≤ 32 := (hb rfl).2.le; have hCtL : 9 * args.2.2.2.2.2.2.length ≤ L := by omega
    apply cIte0 (eAnyO (min nFuel S.N_opk_tot) 45000 rfl (fun _ _ => trivial) fun _ _ =>
        eLeT (eN3Eq ofT (ePrT (eFvH0 hS.1 ofT) (ePrT (eFvH0 hS.2.1 ofT) (eFvH0 hS.2.2.1 ofT)))) (by omega))
      (fun _ => retOF0)
    intro _; accept_common_mid hS hPq nFuel hstInv hIk32 kFound hk0 bFound hb0
    apply cOpt0 (eFindM (min nFuel S.N_opk_tot) 45000 rfl
        (P := fun (e : (LT (.prod (.prod .nat (.prod .nat .nat)) e2eOpkEntryTy)).denote) => e.2.1.length ≤ 32 ∧ e.2.2.1.length ≤ 32)
        (by dsimp only [stOpk]; ev_dsimp; exact hstInv.opk)
        fun _ _ => eLeT (eN3Eq ofT (ePrT (eFvH0 hS.1 ofT) (ePrT (eFvH0 hS.2.1 ofT) (eFvH0 hS.2.2.1 ofT)))) (by omega))
      (fun _ => retOF0)
    intro oFound hoFound; have ho0 := hoFound oFound rfl; apply cIteO0 rfl retOF0
    accept_common_tail hS hPq nFuel L hstInv hk0 hb0 hIk32 hEk32 hCtL
      (by dsimp only [oeSk]; ev_dsimp; intro _ hsk; cases hsk; exact ho0.1)
      (45000 * min nFuel S.N_opk_tot + 15000)
      (by dsimp only [setAcceptOpkE]; apply eLe (B' := 45000 * min nFuel S.N_opk_tot + 15000)
          · apply eLetE (ePrC (eOF (Q := fun (st : KiStDen S ℓ Pt) =>
                ∀ ie ∈ st.2.2.2.2.1, InitEntryShort (S := S) (ℓ := ℓ) (Pt := Pt) ie) rfl (by ev_dsimp; exact hstInv.sess))
              (ePrT (especE2E_eMap (min nFuel S.N_opk_tot) (Qf := Tr) (Bf := 45000) ofT fun _ _ _ _ =>
                eLeT (eIteT (eN3Eq ofT (ePrT (eFvH0 hS.1 ofT) (ePrT (eFvH0 hS.2.1 ofT) (eFvH0 hS.2.2.1 ofT)))) ofT ofT) (by omega))
                (ePrT (eConsT (ePrT (eFvH0 hS.1 ofT) (ePrT (eFvH0 hS.2.1 ofT) (eFvH0 hS.2.2.1 ofT))) ofT) ofT)))
            intro _ hp; apply eOF rfl; exact hp.1
          · omega)
      (fun _ hpk => by cases hpk; exact ho0.2)
  · omega

private theorem cspecE2E_acceptNoOpkBFuel (hS : SetupFits32 S) (hPq : PqxdhCodecOK MP hWin qcs)
    (nFuel L : ℕ) (stV : Var Γ (e2eKeyIndStateTy ℓ S))
    (kE : Ex Γ (EFinT S.N_id)) (jE : Ex Γ (EFinT S.N_recv)) (lE : Ex Γ (EFinT S.N_no_opk)) (hdrE : Ex Γ EHdrT)
    (hstInv : KiStInv (S := S) (ℓ := ℓ) (Pt := Pt) (ρ.get (liftVar stV)))
    (hk : OpFreeExpr (LF kE) = true) (hj : OpFreeExpr (LF jE) = true)
    (hl : OpFreeExpr (LF lE) = true) (hhdr : OpFreeExpr (LF hdrE) = true)
    (hWire : 9 * ((LF hdrE).eval ρ).1.length + 9 * ((LF hdrE).eval ρ).2.1.length + 9 * ((LF hdrE).eval ρ).2.2.2.2.2.length ≤ L) :
    CE (acceptNoOpkBFuel (H0 ℓ MP) nFuel stV kE jE lE hdrE) ρ Tr
      (2612000 * min nFuel S.N_id + 20000 * min nFuel S.N_spk_tot + 45000 * min nFuel S.N_no_opk_tot +
        10430000 * min nFuel S.N_send_tot + 20000 * min nFuel S.N_recv_tot + 1303500 * nFuel + 134 * L + 285000000) := by
  dsimp only [acceptNoOpkBFuel]; apply cLe
  · apply cLetO (Qa := fun (args : (Fin S.N_id × Fin S.N_recv × Fin S.N_no_opk) × (hdrT (ℓ := ℓ) (Pt := Pt)).denote) =>
        9 * args.2.1.length + 9 * args.2.2.1.length + 9 * args.2.2.2.2.2.2.length ≤ L)
      (by dsimp only [OpFreeExpr, liftE2EExpr]; rw [hk, hj, hl, hhdr]; rfl) hWire
    intro args hargs
    apply cIte0 (by dsimp only [finValE, H0, mkStepAPqxdhHooks]
                    exact eNotF (eAndR (eU32Eq (ePrT ofT (eU32N (eFv hS.2.1 ofT))))
                      (eAndR (eU32Eq (ePrT ofT (eU32N (eFv hS.2.1 ofT))))
                        (eAndR ofT (eAndB (eLen32 (L := L) rfl (by dsimp only [hdrIkA]; ev_dsimp; omega))
                                          (eLen32 (L := L) rfl (by dsimp only [hdrEkA]; ev_dsimp; omega))))))) (fun _ => retOF0)
    intro hb; have hIk32 : args.2.1.length ≤ 32 := (hb rfl).1.le
    have hEk32 : args.2.2.1.length ≤ 32 := (hb rfl).2.le; have hCtL : 9 * args.2.2.2.2.2.2.length ≤ L := by omega
    apply cIte0 (eAnyO (min nFuel S.N_no_opk_tot) 45000 rfl (fun _ _ => trivial) fun _ _ =>
        eLeT (eN3Eq ofT (ePrT (eFvH0 hS.1 ofT) (ePrT (eFvH0 hS.2.1 ofT) (eFvH0 hS.2.2.2.1 ofT)))) (by omega))
      (fun _ => retOF0)
    intro _; accept_common_mid hS hPq nFuel hstInv hIk32 kFound hk0 bFound hb0
    accept_common_tail hS hPq nFuel L hstInv hk0 hb0 hIk32 hEk32 hCtL (fun _ hsk => nomatch hsk) 15000
      (by dsimp only [setAcceptNoOpkE]; apply eLe (B' := 15000)
          · apply eLetE (ePrC (eOF (Q := fun (st : KiStDen S ℓ Pt) =>
                ∀ ie ∈ st.2.2.2.2.1, InitEntryShort (S := S) (ℓ := ℓ) (Pt := Pt) ie) rfl (by ev_dsimp; exact hstInv.sess))
              (ePrT (eConsT (ePrT (eFvH0 hS.1 ofT) (ePrT (eFvH0 hS.2.1 ofT) (eFvH0 hS.2.2.2.1 ofT))) ofT) ofT))
            intro _ hp; apply eOF rfl; exact hp.1
          · omega)
      (fun _ hpk => nomatch hpk)
  · omega

private def TestOutPost (st0 : (LT (e2eKeyIndStateTy ℓ S)).denote)
    (out : (LT (.prod EKiRT (e2eKeyIndStateTy ℓ S))).denote) : Prop :=
  out.2.2.2.1 = st0.2.2.1 ∧
  ∀ dk, out.1 = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl dk)))))))) →
    (∃ ie ∈ st0.2.2.2.2.1, dk = ie.2.2.2.2.2.2.2.2.2.2.2.1 ∨ dk = ie.2.2.2.2.2.2.2.2.2.2.2.2.1) ∨
    (∃ re ∈ st0.2.2.2.2.2.1, dk = re.2.2.2.2.2.2.2.1 ∨ dk = re.2.2.2.2.2.2.2.2.1)

local macro "test_set_map " hS:ident stV:ident K:term:arg : tactic => `(tactic| (
  exact eLe (B' := 120000 * $K) (eLetE (Qx := fun (p : KiStDen S ℓ Pt × _) => p.1.2.2.1 = (ρ.get (liftVar $stV)).2.2.1)
    (Bb := 0) (ePr (Q₁ := fun x => x = ρ.get (liftVar $stV)) (Q₂ := Tr) (eOF rfl (by ev_dsimp))
      (eLeT (especE2E_eMap $K (Qf := Tr) (Bf := 120000) ofT fun _ _ _ _ => eLeT (eIteT (eSidEq $hS) ofT ofT) (by omega)) le_rfl)
      fun _ _ h1 _ => congrArg (fun x => x.2.2.1) h1) fun _ hp => eOF rfl hp) (by omega)))

private theorem cspecE2E_testBFuel_post (hS : SetupFits32 S) (nFuel : ℕ)
    (stV : Var Γ (e2eKeyIndStateTy ℓ S)) (sidE : Ex Γ (ESidT S)) (hsid : OpFreeExpr (LF sidE) = true) :
    CE (testBFuel (H0 ℓ MP) nFuel stV sidE) ρ (TestOutPost (ℓ := ℓ) (Pt := Pt) (ρ.get (liftVar stV)))
      (360000 * min nFuel S.N_send_tot + 360000 * min nFuel S.N_recv_tot) := by
  have hDrk : ∀ {Δ} {ρ' : Env (liftCtx (Pt := Pt) Δ)} (c : Ex Δ .bool) (t f : Ex Δ EDrKeyT),
      OpFreeExpr (LF c) = true → OpFreeExpr (LF t) = true → OpFreeExpr (LF f) = true →
      EE (rDrKeyE (.ite c t f)) ρ' (fun out1 => ∀ dk, out1 = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl dk)))))))) →
        dk = (LF t).eval ρ' ∨ dk = (LF f).eval ρ') 0 := fun c t f hc ht hf =>
    eOF (by simp [rDrKeyE, liftE2EExpr, OpFreeExpr, hc, ht, hf]) fun dk hdk => by
      dsimp only [rDrKeyE, liftE2EExpr, Expr.eval] at hdk
      split_ifs at hdk <;> (rcases hdk; first | exact Or.inl rfl | exact Or.inr rfl)
  dsimp only [testBFuel, isTestableEFuel]
  exact cLe (cLetO (Qa := Tr) hsid trivial fun _ _ => cIte0
    (eNotT (eLeT (B' := 120000 * min nFuel S.N_send_tot + 120000 * min nFuel S.N_recv_tot) (eLetO (Qa := Tr) rfl trivial fun _ _ =>
      eOptM (eFindT (min nFuel S.N_send_tot) 120000 rfl fun _ => eSidEq hS)
        (fun _ => eOptM (eFindT (min nFuel S.N_recv_tot) 120000 rfl fun _ => eSidEq hS) (fun _ => ofT) fun _ _ => ofT)
        fun _ _ => ofT) (by omega)))
    (fun _ => cRet (eOF rfl (by dsimp only [TestOutPost, rsE, rNoneE]; ev_dsimp; exact ⟨rfl, fun _ h => by cases h⟩)))
    fun _ => cOptM (eFindM (min nFuel S.N_send_tot) 120000 rfl (P := fun e => e ∈ (ρ.get (liftVar stV)).2.2.2.2.1)
        (by dsimp only [stSess]; ev_dsimp; exact fun _ h => h) fun _ _ => eSidEq hS)
      (fun _ => cOpt0 (eFindM (min nFuel S.N_recv_tot) 120000 rfl (P := fun r => r ∈ (ρ.get (liftVar stV)).2.2.2.2.2.1)
          (by dsimp only [stResp]; ev_dsimp; exact fun _ h => h) fun _ _ => eSidEq hS)
        (fun _ => cRet (eOF rfl (by dsimp only [TestOutPost, rsE, rNoneE]; ev_dsimp; exact ⟨rfl, fun _ h => by cases h⟩)))
        fun r hr => cRet (ePr (Q₂ := fun (st' : KiStDen S ℓ Pt) => st'.2.2.1 = (ρ.get (liftVar stV)).2.2.1) (hDrk _ _ _ rfl rfl rfl)
          (by dsimp only [setRespE]; test_set_map hS stV (min nFuel S.N_recv_tot))
          fun _ _ h1 h2 => ⟨h2, fun dk hdk => Or.inr ⟨r, hr r rfl, by ev_dsimp at h1; exact h1 dk hdk⟩⟩))
      fun e he => cRet (ePr (Q₂ := fun (st' : KiStDen S ℓ Pt) => st'.2.2.1 = (ρ.get (liftVar stV)).2.2.1) (hDrk _ _ _ rfl rfl rfl)
        (by dsimp only [setSessE]; test_set_map hS stV (min nFuel S.N_send_tot))
        fun _ _ h1 h2 => ⟨h2, fun dk hdk => Or.inl ⟨e, he e rfl, by ev_dsimp at h1; exact h1 dk hdk⟩⟩)) (by omega)

private theorem cBindPairSt {sT aT outT : Ty (e2eSig ℓ)} {stE : Ex Γ sT} {argE : Ex Γ aT}
    {body : Cp (sT :: .prod sT aT :: Γ) outT} {Q : (LT outT).denote → Prop} {B : ℕ}
    (hst : OpFreeExpr (LF stE) = true) (harg : OpFreeExpr (LF argE) = true)
    (hb : CE body (.cons ((LF stE).eval ρ) (.cons ((LF stE).eval ρ, (LF argE).eval ρ) ρ)) Q B) :
    CE (.bind (.ret (.pair stE argE)) (.bind (.ret (.fst .v0)) body)) ρ Q B := by
  refine cMono ?_ (fun _ hy => hy) (by omega : 0 + (0 + B) ≤ B)
  refine cspecE2E_bind (Qa := fun p0 => p0 = ((LF stE).eval ρ, (LF argE).eval ρ)) (Bk := 0 + B)
    (cRet (eOF (by dsimp only [liftE2EExpr, OpFreeExpr]; rw [hst, harg]; rfl) rfl)) fun _ hp0 => ?_
  subst hp0
  exact cspecE2E_bind (Qa := fun st0 => st0 = (LF stE).eval ρ) (Bk := B)
    (cRet (eOF (Q := fun st0 => st0 = (LF stE).eval ρ) rfl rfl)) fun _ hst0 => by subst hst0; exact hb

private theorem cspecE2E_pqxdhTestStepC (hS : SetupFits32 S) (q : ℕ)
    (stE : Ex Γ (e2eKeyIndStateTy ℓ S)) (sidE : Ex Γ (ESidT S))
    (hst : OpFreeExpr (LF stE) = true) (hsid : OpFreeExpr (LF sidE) = true)
    (hSpkSk : ∀ b ∈ ((LF stE).eval ρ).2.2.1, b.2.1.length ≤ 32)
    (hSessDr : ∀ ie ∈ ((LF stE).eval ρ).2.2.2.2.1,
      DrKeyShort (ℓ := ℓ) (Pt := Pt) ie.2.2.2.2.2.2.2.2.2.2.2.1 ∧ DrKeyShort (ℓ := ℓ) (Pt := Pt) ie.2.2.2.2.2.2.2.2.2.2.2.2.1)
    (hRespDr : ∀ re ∈ ((LF stE).eval ρ).2.2.2.2.2.1,
      DrKeyShort (ℓ := ℓ) (Pt := Pt) re.2.2.2.2.2.2.2.1 ∧ DrKeyShort (ℓ := ℓ) (Pt := Pt) re.2.2.2.2.2.2.2.2.1) :
    CE (Computational.Proofs.E2E.Dsl.PqxdhSim.pqxdhTestStepC (Pt := Pt) ℓ S MP.P MP.sp.C MP.sp.K
      MP.sp.decT MP.sp.encT (e2eSessIf ℓ) q stE sidE)
      ρ (fun out => Kr1Short (ℓ := ℓ) (Pt := Pt) out.1 ∧ ∀ b ∈ out.2.2.2.1, b.2.1.length ≤ 32) (800000 * q + 10000) := by
  dsimp only [Computational.Proofs.E2E.Dsl.PqxdhSim.pqxdhTestStepC, Computational.Proofs.E2E.Dsl.PqxdhSim.pqxdhTestStepG]
  exact cBindPairSt hst hsid (cMono (cspecE2E_testBFuel_post hS q .zero (.snd (.var (.succ .zero))) rfl)
    (fun out ⟨hSpkEq, hDk⟩ => ⟨fun dk h => by
      rcases hDk dk h with ⟨ie, hie, rfl | rfl⟩ | ⟨re, hre, rfl | rfl⟩
      · exact (hSessDr ie hie).1
      · exact (hSessDr ie hie).2
      · exact (hRespDr re hre).1
      · exact (hRespDr re hre).2, fun b hb => hSpkSk b (hSpkEq ▸ hb)⟩) (by omega))

private theorem cspecE2E_revealSpkBFuel_post (hS : SetupFits32 S) (nFuel : ℕ)
    (stV : Var Γ (e2eKeyIndStateTy ℓ S)) (uE : Ex Γ (EFinT S.N_id)) (jE : Ex Γ (EFinT S.N_recv))
    (hu : OpFreeExpr (LF uE) = true) (hj : OpFreeExpr (LF jE) = true) :
    CE (revealSpkBFuel (H0 ℓ MP) nFuel stV uE jE) ρ
      (fun out => ∀ sk, out.1 = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr sk))))))))) →
        ∃ b ∈ (ρ.get (liftVar stV)).2.2.1, b.2.1 = sk) 20000 := by
  dsimp only [revealSpkBFuel, finValE]; set st0 := ρ.get (liftVar stV)
  exact cLe (cLet (ePrT (eFv hS.1 (eOFT hu)) (eFv hS.2.1 (eOFT hj))) fun _ _ =>
    cOpt0 (eFindM (min nFuel S.N_spk_tot) 0 rfl (P := fun b => b ∈ st0.2.2.1) (fun _ h => h) fun _ _ => ofT)
      (fun _ => cRet (eOF rfl fun _ h => by cases h))
      fun bFound hbFound => cRet (eOF rfl fun _ hsk => ⟨bFound, hbFound bFound rfl, by
        dsimp only [rsE, rSpkSkE, beSpkSk, liftE2EExpr, Expr.eval, HaltedPrefixDynXBounds.env_get_zero] at hsk
        repeat injection hsk with hsk⟩)) (by omega)

private theorem cspecE2E_pqxdhRevealSpkStepC (hS : SetupFits32 S) (q : ℕ)
    (stE : Ex Γ (e2eKeyIndStateTy ℓ S)) (uE : Ex Γ (EFinT S.N_id)) (jE : Ex Γ (EFinT S.N_recv))
    (hst : OpFreeExpr (LF stE) = true) (hu : OpFreeExpr (LF uE) = true) (hj : OpFreeExpr (LF jE) = true)
    (hSpkSk : ∀ b ∈ ((LF stE).eval ρ).2.2.1, b.2.1.length ≤ 32) :
    CE (Computational.Proofs.E2E.Dsl.PqxdhSim.pqxdhRevealSpkStepC (Pt := Pt) ℓ S MP.P MP.sp.C
      MP.sp.K MP.sp.decT MP.sp.encT (e2eSessIf ℓ) q stE uE jE) ρ (fun out => Kr2Short (ℓ := ℓ) (Pt := Pt) out.1) 30000 := by
  dsimp only [Computational.Proofs.E2E.Dsl.PqxdhSim.pqxdhRevealSpkStepC, Computational.Proofs.E2E.Dsl.PqxdhSim.pqxdhRevealSpkStepG]
  exact cBindPairSt hst (by dsimp only [liftE2EExpr, OpFreeExpr]; rw [hu, hj]; rfl)
    (cMono (cspecE2E_revealSpkBFuel_post hS q .zero (.fst (.snd (.var (.succ .zero)))) (.snd (.snd (.var (.succ .zero)))) rfl rfl)
      (fun _ h sk hsk => by obtain ⟨b, hb, rfl⟩ := h sk hsk; exact hSpkSk b hb) (by omega))

end KiCore

/-! ## §3. Static Cost Lower Bounds & `.ki` Arm Main Closer `dynX_prefixKiStepHaltedC_le` -/

section StaticCostLB
variable {ℓ : ℕ} {S : Setup} {Pt : Type} {MP : ModelPrimArgs ℓ Pt}

private theorem lb_initIk_loc (nPrins : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (dsE : E2EExpr ℓ MP Γ (e2eMirrorBaseTy S ℓ)) (bndE : E2EExpr ℓ MP Γ EBundleT) :
    151 * nPrins ≤ (bhDrvInitiateIkOkE nPrins dsE bndE).cost := by
  simp only [bhDrvInitiateIkOkE, mbPrins, bndIkB, eLet, eAny, v, Ext.wk, Expr.cost, cost_e2ePureOp,
    CryptoVerification.E2E.Costed.E2EPureOp.cost, cost_e2eCryptoOp,
    CryptoVerification.E2E.Costed.E2ECryptoOp.cost, p32_val, Nat.reduceAdd]; bound_solve

private theorem lb_kiOk_loc (nPrins qStart : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (σE : E2EExpr ℓ MP Γ (e2eDrvStateTy S ℓ)) (kqE : E2EExpr ℓ MP Γ (EKiQT S)) :
    151 * nPrins ≤ (kiQueryOkE nPrins qStart σE kqE).cost := by
  cost_lb_walk unfold [kiQueryOkE, bhDrvKiQueryOkE] [lb_initIk_loc (ℓ := ℓ) (S := S) (MP := MP) nPrins _ _]

private theorem redsHalted_prefixRed_handlePre_Post_cost_ge_ki (S : Setup) (ℓ : ℕ)
    (MP : ModelPrimArgs ℓ Pt) (qep : ℕ) (b : QueryBudget) (qStart qDR qInst k : ℕ) :
    151 * (onlineClampedBudget b).q_total + 4 ≤
      min ((redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT b qStart qDR qInst).prefixRed k).handlePre.cost
        ((redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT b qStart qDR qInst).prefixRed k).handlePost.cost := by
  cost_lb_walk unfold [redsHalted, prefixRedHalted, prefixHandlePreHalted, prefixHandlePostHalted,
      prefixKiStepHaltedC, prefixSubprogramsHalted, kiStepHaltedClampedC, kiStepBodyClampedC]
    [lb_kiOk_loc (ℓ := ℓ) (S := S) (MP := MP) (onlineClampedBudget b).q_total
      (min qStart (min (onlineClampedBudget b).q_total S.N_send_tot)) (.fst .v0) (.snd .v0)]

private theorem lb_koskBundleOkCFuel (nFuel : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (st : E2EExpr ℓ MP Γ (e2eKeyIndStateTy ℓ S)) (bnd : E2EExpr ℓ MP Γ EBundleT) :
    72 * min nFuel S.N_id + 72 * min nFuel S.N_spk_tot + 72 * min nFuel S.N_opk_tot + 216 * nFuel ≤
      (koskBundleOkCFuel (S := S) (H0 ℓ MP) nFuel st bnd).cost := by
  dsimp only [koskBundleOkCFuel, findHonestCFuel, isAdvRegC, isGameSpkCFuel, isGameOpkCFuel, H0, mkStepAPqxdhHooks]
  cost_lb_walk

private theorem lb_koskSenderOkCFuel (nFuel : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (st : E2EExpr ℓ MP Γ (e2eKeyIndStateTy ℓ S)) (ik : E2EExpr ℓ MP Γ (EPB 32)) :
    72 * min nFuel S.N_id + 72 * nFuel ≤ (koskSenderOkCFuel (S := S) (H0 ℓ MP) nFuel st ik).cost := by
  dsimp only [koskSenderOkCFuel, findHonestCFuel, isAdvRegC, H0, mkStepAPqxdhHooks]; cost_lb_walk

private theorem lb_checkProvCFuel (nFuel : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (st : E2EExpr ℓ MP Γ (e2eKeyIndStateTy ℓ S)) (bnd : E2EExpr ℓ MP Γ EBundleT) :
    72 * min nFuel S.N_id + 3208 * min nFuel S.N_spk_tot + 72 * min nFuel S.N_opk_tot ≤
      (checkProvCFuel (S := S) (H0 ℓ MP) nFuel st bnd).cost := by
  dsimp only [checkProvCFuel, findHonestCFuel, H0, mkStepAPqxdhHooks]; cost_lb_walk

private theorem lb_partnerRandKeyCFuel (nFuel : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (rs : E2EExpr ℓ MP Γ (.list (e2eRespEntryTy ℓ S))) (s : E2EExpr ℓ MP Γ (e2eInitiatorEntryTy ℓ S)) :
    6200 * min nFuel S.N_recv_tot ≤ (partnerRandKeyCFuel (H0 ℓ MP) nFuel rs s).cost := by
  dsimp only [partnerRandKeyCFuel, partnerC, H0, mkStepAPqxdhHooks]; cost_lb_walk

private theorem lb_recordRespCFuel (nFuel : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (st : E2EExpr ℓ MP Γ (e2eKeyIndStateTy ℓ S)) (r : E2EExpr ℓ MP Γ (e2eRespEntryTy ℓ S)) :
    6200 * min nFuel S.N_send_tot ≤ (recordRespCFuel (H0 ℓ MP) nFuel st r).cost := by
  dsimp only [recordRespCFuel, partnerC, H0, mkStepAPqxdhHooks]; cost_lb_walk

private theorem lb_initiateOpkBFuel (nFuel : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (st : Var Γ (e2eKeyIndStateTy ℓ S)) (u : E2EExpr ℓ MP Γ (EFinT S.N_id))
    (i : E2EExpr ℓ MP Γ (EFinT S.N_send_opk)) (bnd : E2EExpr ℓ MP Γ EBundleT) :
    360 * min nFuel S.N_id + 3280 * min nFuel S.N_spk_tot + 144 * min nFuel S.N_opk_tot +
      6200 * min nFuel S.N_recv_tot + 216 * nFuel ≤ (initiateOpkBFuel (H0 ℓ MP) nFuel st u i bnd).cost := by
  dsimp only [initiateOpkBFuel, initiateCFuel, resolveSigPkCFuel, honestPeerCFuel, findHonestCFuel]
  cost_lb_walk [lb_koskBundleOkCFuel (S := S) (MP := MP) nFuel _ _,
    lb_checkProvCFuel (S := S) (MP := MP) nFuel _ _, lb_partnerRandKeyCFuel (S := S) (MP := MP) nFuel _ _]

private theorem lb_acceptOpkBFuel (nFuel : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (st : Var Γ (e2eKeyIndStateTy ℓ S)) (k : E2EExpr ℓ MP Γ (EFinT S.N_id))
    (j : E2EExpr ℓ MP Γ (EFinT S.N_recv)) (o : E2EExpr ℓ MP Γ (EFinT S.N_opk)) (hdr : E2EExpr ℓ MP Γ EHdrT) :
    144 * min nFuel S.N_id + 6200 * min nFuel S.N_send_tot + 72 * nFuel ≤
      (acceptOpkBFuel (H0 ℓ MP) nFuel st k j o hdr).cost := by
  dsimp only [acceptOpkBFuel, findHonestCFuel]
  cost_lb_walk [lb_koskSenderOkCFuel (S := S) (MP := MP) nFuel _ _, lb_recordRespCFuel (S := S) (MP := MP) nFuel _ _]

private theorem lb_kiStepBodyClamped_both (qStart : ℕ) (b_on : QueryBudget) :
    (367 * b_on.q_total + 360 * min b_on.q_total S.N_id + 3280 * min b_on.q_total S.N_spk_tot +
      144 * min b_on.q_total S.N_opk_tot + 6200 * min b_on.q_total S.N_recv_tot ≤
      (kiStepBodyClampedC (S := S) (ℓ := ℓ) (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
        (decT := MP.sp.decT) (encT := MP.sp.encT) qStart b_on).cost) ∧
    (223 * b_on.q_total + 144 * min b_on.q_total S.N_id + 6200 * min b_on.q_total S.N_send_tot ≤
      (kiStepBodyClampedC (S := S) (ℓ := ℓ) (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
        (decT := MP.sp.decT) (encT := MP.sp.encT) qStart b_on).cost) :=
  ⟨by cost_lb_walk unfold [kiStepBodyClampedC, Computational.Proofs.E2E.Dsl.PqxdhSim.pqxdh1KeyRealStepClampedC,
        Computational.Proofs.E2E.Dsl.PqxdhSim.pqxdh1KeyRealStepClampedG,
        Computational.Proofs.E2E.Dsl.PqxdhSim.pqxdh1KeyRealBodyClampedG]
      [lb_kiOk_loc (ℓ := ℓ) (S := S) (MP := MP) b_on.q_total (min qStart (min b_on.q_total S.N_send_tot)) (.fst .v0) (.snd .v0),
       lb_initiateOpkBFuel (ℓ := ℓ) (S := S) (MP := MP) b_on.q_total _ _ _ _],
   by cost_lb_walk unfold [kiStepBodyClampedC, Computational.Proofs.E2E.Dsl.PqxdhSim.pqxdh1KeyRealStepClampedC,
        Computational.Proofs.E2E.Dsl.PqxdhSim.pqxdh1KeyRealStepClampedG,
        Computational.Proofs.E2E.Dsl.PqxdhSim.pqxdh1KeyRealBodyClampedG]
      [lb_kiOk_loc (ℓ := ℓ) (S := S) (MP := MP) b_on.q_total (min qStart (min b_on.q_total S.N_send_tot)) (.fst .v0) (.snd .v0),
       lb_acceptOpkBFuel (ℓ := ℓ) (S := S) (MP := MP) b_on.q_total _ _ _ _ _]⟩

private theorem kiStepBodyClamped_le_redsHalted_min_cost (S : Setup) (ℓ : ℕ)
    (MP : ModelPrimArgs ℓ Pt) (qep : ℕ) (b : QueryBudget) (qStart qDR qInst k : ℕ) :
    (kiStepBodyClampedC (S := S) (ℓ := ℓ) (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
        (decT := MP.sp.decT) (encT := MP.sp.encT) qStart (onlineClampedBudget b)).cost ≤
      min ((redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT b qStart qDR qInst).prefixRed k).handlePre.cost
        ((redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT b qStart qDR qInst).prefixRed k).handlePost.cost := by
  have h0 : (kiStepBodyClampedC (S := S) (ℓ := ℓ) (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
      (decT := MP.sp.decT) (encT := MP.sp.encT) qStart (onlineClampedBudget b)).cost ≤ _ := le_rfl
  cost_lb_walk unfold [redsHalted, prefixRedHalted, prefixHandlePreHalted, prefixHandlePostHalted,
    prefixKiStepHaltedC, prefixSubprogramsHalted, kiStepHaltedClampedC]

end StaticCostLB

section KiMain
attribute [local irreducible] ESpecE2E CSpecE2E

private abbrev kiDispB (q qStart N_send_tot M_cost nIO : ℕ) : ℕ :=
  22000 * M_cost + 480 * (nIO + 1) - (1307000 * q + 76000 * min qStart (min q N_send_tot) + 1305000)

section KiBody
variable {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt]
  {ℓ w : ℕ} {MP : ModelPrimArgs ℓ Pt} {hWin : RAMWordWindow w} {capS : ℕ} {qcs : PLQCS ℓ MP w (hwPos hWin) capS}

local notation "EE" => ESpecE2E ℓ w MP hWin qcs
local notation "CE" => CSpecE2E ℓ w MP hWin qcs
local notation "Ex" => E2EExpr ℓ MP
local notation "Cp" => E2EComp ℓ MP
local notation "LF" => liftE2EExpr (Pt := Pt)
local notation "LT" => liftTy (Pt := Pt)
local notation "Tr" => (fun _ => True)

private theorem cSumE {Γ : List (Ty (e2eSig ℓ))} {t₁ t₂ t : Ty (e2eSig ℓ)} {e : Ex Γ (.sum t₁ t₂)}
    {l : Cp (t₁ :: Γ) t} {r : Cp (t₂ :: Γ) t} {ρ : Env (liftCtx (Pt := Pt) Γ)}
    {Q : (LT t).denote → Prop} {B : ℕ} (he : OpFreeExpr (LF e) = true := by rfl)
    (hl : ∀ x, (LF e).eval ρ = .inl x → CE l (.cons x ρ) Q B)
    (hr : ∀ y, (LF e).eval ρ = .inr y → CE r (.cons y ρ) Q B) : CE (.caseSum e l r) ρ Q B := by
  unfold CSpecE2E at hl hr ⊢
  exact WSpec.mono (cspec_caseSum (Qe := fun z => z = (LF e).eval ρ) (Be := 0) (B := B)
    (espec_opFree _ _ he rfl) (fun x hx => hl x hx.symm) (fun y hy => hr y hy.symm)) (fun _ hy => hy) (Nat.zero_add B).le

private theorem cSum0 {Γ : List (Ty (e2eSig ℓ))} {t₁ t₂ t : Ty (e2eSig ℓ)}
    {l : Cp (t₁ :: .sum t₁ t₂ :: Γ) t} {r : Cp (t₂ :: .sum t₁ t₂ :: Γ) t} {x : (LT (.sum t₁ t₂)).denote}
    {ρ : Env (liftCtx (Pt := Pt) Γ)} {Q : (LT t).denote → Prop} {B : ℕ}
    (hl : ∀ a, x = .inl a → CE l (.cons a (.cons x ρ)) Q B)
    (hr : ∀ b, x = .inr b → CE r (.cons b (.cons x ρ)) Q B) :
    CE (.caseSum (.var .zero) l r) (.cons x ρ) Q B :=
  cSumE rfl hl hr

local macro "peel_kq " kq:ident h0:ident "(" t:tactic ")" : tactic => `(tactic| (
  $t; cases $kq:ident <;> cases $h0:ident))

private theorem kiDispB_bounds {S : Setup} {q qStart M_cost nIO : ℕ} (hnIO23 : 2 ^ 23 ≤ nIO)
    (hLB1 : 367 * q + 360 * min q S.N_id + 3280 * min q S.N_spk_tot +
      144 * min q S.N_opk_tot + 6200 * min q S.N_recv_tot ≤ M_cost)
    (hLB2 : 223 * q + 144 * min q S.N_id + 6200 * min q S.N_send_tot ≤ M_cost) :
    (∀ c ≤ 200000000, c ≤ kiDispB q qStart S.N_send_tot M_cost nIO) ∧
    (∀ a c, a ≤ 98 → c ≤ 39000000 → a * nIO + c ≤ kiDispB q qStart S.N_send_tot M_cost nIO) ∧
    (∀ a ≤ 360000, a * min q S.N_send_tot + a * min q S.N_recv_tot ≤ kiDispB q qStart S.N_send_tot M_cost nIO) ∧
    (6517500 * min q S.N_id + 2610500 * min q S.N_spk_tot + 2607000 * min q S.N_opk_tot +
      120000 * min q S.N_send_tot + 10430000 * min q S.N_recv_tot + 3910500 * q + 306 * nIO + 400000000 ≤
      kiDispB q qStart S.N_send_tot M_cost nIO) ∧
    (∀ N_extra, 2612000 * min q S.N_id + 20000 * min q S.N_spk_tot + 135000 * min q N_extra +
      10430000 * min q S.N_send_tot + 20000 * min q S.N_recv_tot + 1303500 * q + 134 * nIO + 285000000 ≤
      kiDispB q qStart S.N_send_tot M_cost nIO) := by
  have hminQ : min qStart (min q S.N_send_tot) ≤ q := by bound_solve
  refine ⟨fun c hc => by bound_solve [kiDispB],
    fun a c ha hc => by have := Nat.mul_le_mul_right nIO ha; bound_solve [kiDispB],
    fun a ha => by
      have := Nat.mul_le_mul_right (min q S.N_send_tot) ha
      have := Nat.mul_le_mul_right (min q S.N_recv_tot) ha; bound_solve [kiDispB],
    by clear hLB2; bound_solve [kiDispB],
    fun N_extra => by clear hLB1; bound_solve [kiDispB]⟩

private theorem cspecE2E_pqxdh1KeyRealBodyClampedG_of_lb {S : Setup} (hS : SetupFits32 S) (hPq : PqxdhCodecOK MP hWin qcs)
    (b_on : QueryBudget) (qStart M_cost nIO : ℕ) (hnIO23 : 2 ^ 23 ≤ nIO)
    (hLB1 : 367 * b_on.q_total + 360 * min b_on.q_total S.N_id + 3280 * min b_on.q_total S.N_spk_tot +
      144 * min b_on.q_total S.N_opk_tot + 6200 * min b_on.q_total S.N_recv_tot ≤ M_cost)
    (hLB2 : 223 * b_on.q_total + 144 * min b_on.q_total S.N_id + 6200 * min b_on.q_total S.N_send_tot ≤ M_cost)
    {Γ₀ : List (Ty (e2eSig ℓ))} (st0 : (LT (e2eKeyIndStateTy ℓ S)).denote) (kq : KeyIndQuery S)
    (ρ₀ : Env (liftCtx (Pt := Pt) Γ₀)) (hstInv : KiStInv (S := S) (ℓ := ℓ) (Pt := Pt) st0)
    (ht : (BitCodec.encode (.inl (.inl kq) : (BhG S ℓ).Domain)).length ≤ nIO)
    (hb32 : Bundle32OkProp (S := S) (ℓ := ℓ) (.inl (.inl kq))) :
    CE (Computational.Proofs.E2E.Dsl.PqxdhSim.pqxdh1KeyRealBodyClampedG (H0 ℓ MP) b_on.q_total .zero (.snd (.var (.succ .zero))))
      (.cons st0 (.cons (st0, keyIndQenc (ℓ := ℓ) (Pt := Pt) kq) ρ₀)) Tr (kiDispB b_on.q_total qStart S.N_send_tot M_cost nIO) := by
  let q := b_on.q_total
  obtain ⟨hConst, hWireB, hTestB, hBInit, hBAcc⟩ := kiDispB_bounds (S := S) (qStart := qStart) hnIO23 hLB1 hLB2
  dsimp only [Computational.Proofs.E2E.Dsl.PqxdhSim.pqxdh1KeyRealBodyClampedG]
  refine cSumE rfl (fun _ _ => ?_) (fun r1 hr1 => ?_)
  · exact cLe (by dsimp only [initPrin1KeyBFuel, finValE]
                  exact cLeT (cLet (eFv hS.1 (eOFT rfl)) fun _ _ =>
                    cIteO0 rfl retOF0 (cBind cSBytes32 fun _ hsec => cBind (cX25519B hPq (eOF rfl hsec)) fun _ _ => retOF0)) (by omega))
      (hConst 40000000 (by decide))
  have hr1 : keyIndQenc (ℓ := ℓ) (Pt := Pt) kq = .inr r1 := hr1
  refine cSum0 (fun _ _ => ?_) (fun r2 hr2 => ?_)
  · exact cLe (by dsimp only [corruptBFuel, finValE]
                  exact cLeT (cLet (eFv hS.1 (eOFT rfl)) fun _ _ => cOptO0 rfl (fun _ _ => trivial) retOF0 fun _ _ => retOF0) (by omega))
      (hConst 10000 (by decide))
  refine cSum0 (fun _ _ => ?_) (fun r3 hr3 => ?_)
  · exact cLe (cspecE2E_genSpkBFuel hS hPq q _ _ _ hstInv rfl rfl) (hConst 200000000 (by decide))
  refine cSum0 (fun _ _ => ?_) (fun r4 hr4 => ?_)
  · exact cLe (by dsimp only [genOpkBFuel, finValE]
                  exact cLeT (cLet (ePrT (eFv hS.1 (eOFT rfl)) (ePrT (eFv hS.2.1 (eOFT rfl)) (eFv hS.2.2.1 (eOFT rfl)))) fun _ _ =>
                    cIteO0 rfl retOF0 (cBind cSBytes32 fun _ hopkSk => cBind (cX25519B hPq (eOF rfl hopkSk)) fun _ _ => retOF0)) (by omega))
      (hConst 40000000 (by decide))
  refine cSum0 (fun x5 h5 => ?_) (fun r5 hr5 => ?_)
  · peel_kq kq hr1 (rw [hr2, hr3, hr4, h5] at hr1); rename_i u i bnd
    obtain ⟨hbIk, hbSpk, hbOpk⟩ := (bundle32OkProp_initiateOPK_iff _ _ _).1 hb32
    have hWire : 9 * bnd.spkSig.length + 9 * bnd.pqspkB.length + 9 * bnd.pqspkSig.length ≤ nIO :=
      (by have := encode_bundle_fields_le bnd; ki_wire_tac : _ ≤ _).trans ht
    dsimp only [initiateOpkBFuel]
    exact cLe (cspecE2E_ite (eOFT rfl) (fun _ => retOF_le) fun _ => cspecE2E_initiateCFuel hS hPq q nIO _ _ _ _ hstInv rfl rfl rfl
      (by ev_dsimp; dsimp only [bundleV]; exact hbIk.le) (by ev_dsimp; dsimp only [bundleV]; exact hbSpk.le)
      (by ev_dsimp; dsimp only [bundleV]; exact fun ⟨oid, opkB⟩ ho => (hbOpk oid opkB ho).le) (by ev_dsimp; dsimp only [bundleV]; exact hWire))
      (by simpa only [Nat.zero_add, Nat.zero_max] using hBInit)
  refine cSum0 (fun x6 h6 => ?_) (fun r6 hr6 => ?_)
  · peel_kq kq hr1 (rw [hr2, hr3, hr4, hr5, h6] at hr1); rename_i u i bnd
    obtain ⟨hbIk, hbSpk, hbOpk⟩ := (bundle32OkProp_initiateNoOPK_iff _ _ _).1 hb32
    have hWire : 9 * bnd.spkSig.length + 9 * bnd.pqspkB.length + 9 * bnd.pqspkSig.length ≤ nIO :=
      (by have := encode_bundle_fields_le bnd; ki_wire_tac : _ ≤ _).trans ht
    dsimp only [initiateNoOpkBFuel]
    exact cLe (cspecE2E_ite (eOFT rfl) (fun _ => retOF_le) fun _ => cspecE2E_initiateCFuel hS hPq q nIO _ _ _ _ hstInv rfl rfl rfl
      (by ev_dsimp; dsimp only [bundleV]; exact hbIk.le) (by ev_dsimp; dsimp only [bundleV]; exact hbSpk.le)
      (by ev_dsimp; dsimp only [bundleV]; exact fun ⟨oid, opkB⟩ ho => (hbOpk oid opkB ho).le) (by ev_dsimp; dsimp only [bundleV]; exact hWire))
      (by simpa only [Nat.zero_add, Nat.zero_max] using hBInit)
  refine cSum0 (fun x7 h7 => ?_) (fun r7 hr7 => ?_)
  · peel_kq kq hr1 (rw [hr2, hr3, hr4, hr5, hr6, h7] at hr1); rename_i k j o hdr
    have hWire : 9 * hdr.ikAPk.length + 9 * hdr.ekAPk.length + 9 * hdr.kemCt.length ≤ nIO :=
      (by have := encode_hdr_fields_le hdr; ki_wire_tac : _ ≤ _).trans ht
    exact cLe (cspecE2E_acceptOpkBFuel hS hPq q nIO _ _ _ _ _ hstInv rfl rfl rfl rfl (by ev_dsimp; exact hWire)) (hBAcc S.N_opk_tot)
  refine cSum0 (fun x8 h8 => ?_) (fun r8 hr8 => ?_)
  · peel_kq kq hr1 (rw [hr2, hr3, hr4, hr5, hr6, hr7, h8] at hr1); rename_i k j l hdr
    have hWire : 9 * hdr.ikAPk.length + 9 * hdr.ekAPk.length + 9 * hdr.kemCt.length ≤ nIO :=
      (by have := encode_hdr_fields_le hdr; ki_wire_tac : _ ≤ _).trans ht
    exact cLe (cspecE2E_acceptNoOpkBFuel hS hPq q nIO _ _ _ _ _ hstInv rfl rfl rfl rfl (by ev_dsimp; exact hWire))
      (le_trans (by omega) (hBAcc S.N_no_opk_tot))
  refine cSum0 (fun _ _ => ?_) (fun r9 hr9 => ?_)
  · exact cLe (cLeT (cspecE2E_testBFuel_post hS q _ _ rfl) le_rfl) (hTestB 360000 (by decide))
  refine cSum0 (fun x10 h10 => ?_) (fun r10 hr10 => ?_)
  · peel_kq kq hr1 (rw [hr2, hr3, hr4, hr5, hr6, hr7, hr8, hr9, h10] at hr1)
    have hWire : 9 * x10.length ≤ nIO := (by ki_wire_tac : _ ≤ _).trans ht
    exact cLe (by dsimp only [ro1KeyRealB]; exact cLeT (cBind (cHkdf96 hPq (L := nIO) (eOF rfl (by ev_dsimp; exact hWire))) fun _ _ => retOF0) (by omega))
      (hWireB 98 39000000 (by decide) (by decide))
  refine cSum0 (fun _ _ => retOF_le) (fun r11 hr11 => ?_)
  refine cSum0 (fun _ _ => ?_) (fun r12 hr12 => ?_)
  · exact cLe (by dsimp only [revealBFuel]
                  exact cLeT (cLetO (Qa := Tr) rfl trivial fun _ _ => cOptM
                    (eFindT (min q S.N_send_tot) 120000 rfl fun _ => eSidEq hS)
                    (fun _ => cOpt0 (eFindT (min q S.N_recv_tot) 120000 rfl fun _ => eSidEq hS) (fun _ => retOF0) fun _ _ =>
                      cIteO0 rfl retOF0 (cRet (ePrT ofT (eLetE (ePrT ofT (especE2E_eMap (min q S.N_recv_tot) (Qf := Tr) (Bf := 120000) ofT
                        fun _ _ _ _ => eLeT (eIteT (eSidEq hS) ofT ofT) (by omega))) fun _ _ => ofT))))
                    fun _ _ => cIteO0 rfl retOF0 (cRet (ePrT ofT (eLetE (ePrT ofT (especE2E_eMap (min q S.N_send_tot) (Qf := Tr) (Bf := 120000) ofT
                      fun _ _ _ _ => eLeT (eIteT (eSidEq hS) ofT ofT) (by omega))) fun _ _ => ofT)))) (by omega))
      (hTestB 240000 (by decide))
  refine cSum0 (fun x13 h13 => ?_) (fun _ _ => ?_)
  · peel_kq kq hr1 (rw [hr2, hr3, hr4, hr5, hr6, hr7, hr8, hr9, hr10, hr11, hr12, h13] at hr1)
    have hWire : 9 * x13.length ≤ nIO := (by ki_wire_tac : _ ≤ _).trans ht
    exact cLe (by dsimp only [registerB, H0, mkStepAPqxdhHooks]
                  exact cLeT (cLetO (Qa := fun (sk0 : SignalPqxdh.Bytes) => 9 * sk0.length ≤ nIO) rfl (by ev_dsimp; exact hWire)
                    fun _ hsk0 => cIte0 (eNotF (eLen32 (L := nIO) rfl hsk0)) (fun _ => retOF0) fun hb =>
                      cBind (cX25519B hPq (eOF rfl (hb rfl).le)) fun _ _ => retOF0) (by omega))
      (hWireB 12 38000000 (by decide) (by decide))
  · exact cLe (cLeT (cspecE2E_revealSpkBFuel_post hS q _ _ _ rfl rfl) le_rfl) (hConst 20000 (by decide))

private theorem cspec_kiStepShell {S : Setup} (B_tot : ℕ)
    (body : Cp [.prod (e2eDrvStateTy S ℓ) (EKiQT S)] (.prod EKiRT (e2eDrvStateTy S ℓ)))
    (s : (Ty.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt))).denote) (kq : KeyIndQuery S)
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (vS : Var Γ (.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt)))) (vQ : Var Γ (keyIndQT (ℓ := ℓ) (Pt := Pt) S))
    (ρ : Env Γ) (hρS : ρ.get vS = s) (hρQ : ρ.get vQ = keyIndQenc kq)
    (hBody : CE body (.cons (s.1, keyIndQenc (ℓ := ℓ) (Pt := Pt) kq) .nil) Tr B_tot) :
    CSpec (sessIfaceR ℓ Pt w (hwPos hWin)) (modelE ℓ Pt (SessG ℓ))
      (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _) (fun g x y => qcs.A (.inl g) x y)
      (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs)
      (reSampC (sessReSamp ℓ Pt w (hwPos hWin))
        (.bind (.ret (.pair (.var vS) (.var vQ))) (.bind (.bind (lift1Comp (.pair (.fst (.fst .v0)) (.snd .v0))
            body) (.ret (O := atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
            (I := e2eSessionTargetIface ℓ Pt) (t := .prod (e2eTargetGameCodec S ℓ Pt).R (drvTy S ℓ Pt))
            (.pair (.inl (.inl (.fst .v0))) (.snd .v0))))
          (.ret (.pair (.fst .v0) (.pair (.snd .v0) (.snd (.fst .v1)))))))) ρ Tr B_tot := by
  dsimp only [reSampC]
  refine WSpec.mono (cspec_bind (Qa := fun p => p = (s, keyIndQenc (ℓ := ℓ) (Pt := Pt) kq)) (Bc := 0) (Bk := B_tot)
    (cspec_ret (espec_opFree (.pair (.var vS) (.var vQ)) ρ rfl (by dsimp only [Expr.eval]; rw [hρS, hρQ]))) fun p hp => ?_)
    (fun _ h => h) (Nat.zero_add B_tot).le
  refine cspec_bind (Qa := Tr) (Bc := B_tot) (Bk := 0)
    (cspec_bind (Qa := Tr) (Bc := B_tot) (Bk := 0)
      (WSpec.mono (cspec_lift1Comp (sessReSamp ℓ Pt w (hwPos hWin)) _ body (.cons p ρ)
        (Qa := fun x => x = (s.1, keyIndQenc (ℓ := ℓ) (Pt := Pt) kq)) (Q := Tr) (Ba := 0) (Bb := B_tot)
        (espec_opFree _ _ rfl (by rw [hp]; rfl)) fun x hx => by subst hx; exact cspecE2E_elim hBody)
        (fun _ _ => trivial) (Nat.zero_add B_tot).le)
      (fun _ _ => cspec_ret (espec_opFree _ _ rfl trivial)))
    (fun _ _ => cspec_ret (espec_opFree _ _ rfl trivial))

end KiBody

private theorem OpFreeExpr_kiStep_ret {Pt : Type} {S : Setup} {ℓ : ℕ} {MP : ModelPrimArgs ℓ Pt} :
    OpFreeExpr (liftE2EExpr (Pt := Pt)
      (Expr.pair (O := e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
        (Γ := [.prod EKiRT (e2eKeyIndStateTy ℓ S), .prod (e2eDrvStateTy S ℓ) (EKiQT S)])
        (.fst .v0) (bhE2EMirrorE (drvSetStE (.fst (.var (.succ .zero))) (.snd .v0))
          (.snd (.var (.succ .zero))) (.fst .v0)))) = true := by
  simp only [bhE2EMirrorE, bhBaseMirrorE, drvSetStE, kqAsCorruptIK?, kqAsRevealSpkSk?, kqAsAcceptOPK?,
    kqInitSend?, kqAsInitPrin?, kqAsGenSPK?, kqAsGenOPK?, kqAsInitiateOPK?, kqAsInitiateNoOPK?,
    kqR1, kqR2, kqR3, kqR4, kqR5, kqR6, kqR7, kqR8, kqR9, kqR10, kqR11, kqR12,
    krAsCorrResp?, krAsSpkSkResp?, krAsAcceptFreshResp?, krAsDrKeyResp?, krAsInitPrinResp?,
    krAsPkResp?, krAsBundleResp?, krAsHdrResp?, krR1, krR2, krR3, krR4, krR5, krR6, krR7, krR8, krR9,
    optZipE, optSumLeft?, optSumRight?, sumLeft?, sumRight?, optMapE, mbPrins, mbBundles, mbOpks, mbSends,
    bndSpkB, bndPqB, drvBase, drvCorrPrins, drvRevSpks, drvConsumedOpks, orE, isSomeE,
    eLet, eCaseOpt, v, Expr.v0, liftE2EExpr, OpFreeExpr, Bool.and_self]

/-- **Guarded `dynX` bound (`cXH = 22000`, wire slope `480`) on shared `prefixKiStepHaltedC`**
at the shared call-site context of `prefixHandlePreHalted` and `prefixHandlePostHalted`. -/
theorem dynX_prefixKiStepHaltedC_le {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ)
    (hS : SetupFits32 S) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (b : QueryBudget) (qStart qDR qInst k : ℕ)
    (s : (drvHaltedTy (prefixSubprogramsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT qStart)).denote)
    (hs : PrefixTrackAInv S ℓ b qStart s) (kq : KeyIndQuery S)
    (ht : (BitCodec.encode (.inl (.inl kq) : (BhG S ℓ).Domain)).length ≤ sessionIOBound ℓ qep n)
    (hb32 : Bundle32OkProp (S := S) (ℓ := ℓ) (.inl (.inl kq)))
    (ρ : Env [keyIndQT (ℓ := ℓ) (Pt := Pt) S, .sum (keyIndQT (ℓ := ℓ) (Pt := Pt) S) (sidT (ℓ := ℓ) (Pt := Pt) S),
      drvHaltedTy (prefixSubprogramsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT qStart),
      (e2eTargetGameCodec S ℓ Pt).Q])
    (hρS : ρ.get (.succ (.succ .zero)) = s) (hρQ : ρ.get .zero = keyIndQenc kq) :
    let subs0 := prefixSubprogramsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT qStart
    let qcs := qcsInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr
    let nIO := sessionIOBound ℓ qep n
    dynX (fun g x y => qcs.A (.inl g) x y) (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs)
      (liftC (sessIfaceR ℓ Pt w (hwPos hWin)) (modelE ℓ Pt (SessG ℓ))
        (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _)
        (reSampC (sessReSamp ℓ Pt w (hwPos hWin)) (prefixKiStepHaltedC subs0 (onlineClampedBudget b) .v2 .v0))) ρ ≤
      22000 * min ((redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT b qStart qDR qInst).prefixRed k).handlePre.cost
        ((redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT b qStart qDR qInst).prefixRed k).handlePost.cost +
      480 * (nIO + 1) := by
  intro subs0 qcs nIO; let b_on := onlineClampedBudget b
  let M_cost := min ((redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT b qStart qDR qInst).prefixRed k).handlePre.cost
    ((redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT b qStart qDR qInst).prefixRed k).handlePost.cost
  let B_tot := 22000 * M_cost + 480 * (nIO + 1)
  have hM0 := kiStepBodyClamped_le_redsHalted_min_cost S ℓ MP qep b qStart qDR qInst k
  have hPq := pqxdhCodecOK_inst ℓ qep w n MP hWin hLaw hPtW hP hSpqr
  have hnIO23 := sessionIOBound_ge_pow23 ℓ qep n
  obtain ⟨hLB1', hLB2'⟩ := lb_kiStepBodyClamped_both (S := S) (MP := MP) qStart b_on
  have hLB1 := hLB1'.trans hM0; have hLB2 := hLB2'.trans hM0
  have hCondLe : 1307000 * b_on.q_total + 76000 * min qStart (min b_on.q_total S.N_send_tot) + 1305000 ≤ B_tot := by
    dsimp only [B_tot]; omega
  have hStep : CSpecE2E ℓ w MP hWin qcs
      (Computational.Proofs.E2E.Dsl.PqxdhSim.pqxdh1KeyRealStepClampedC (Pt := Pt) ℓ S MP.P MP.sp.C MP.sp.K
        MP.sp.decT MP.sp.encT (e2eSessIf ℓ) b_on.q_total (Computational.Proofs.E2E.Dsl.StartAndExtSmAux.drvSt (.fst .v0)) (.snd .v0))
      (Env.cons (s.1, keyIndQenc (ℓ := ℓ) (Pt := Pt) kq) .nil : Env (liftCtx (Pt := Pt) [.prod (e2eDrvStateTy S ℓ) (EKiQT S)]))
      (fun _ => True) (kiDispB b_on.q_total qStart S.N_send_tot M_cost nIO) :=
    cBindPairSt rfl rfl (cspecE2E_pqxdh1KeyRealBodyClampedG_of_lb hS hPq b_on qStart M_cost nIO hnIO23 hLB1 hLB2
      (Γ₀ := [.prod (e2eDrvStateTy S ℓ) (EKiQT S)]) s.1.2.2.2.2.2.1 kq
      (Env.cons (s.1, keyIndQenc (ℓ := ℓ) (Pt := Pt) kq) .nil) (kiStInv_of_trackAInv hs) ht hb32)
  have hBody : CSpecE2E ℓ w MP hWin qcs (kiStepBodyClampedC (Pt := Pt) qStart b_on)
      (Env.cons (s.1, keyIndQenc (ℓ := ℓ) (Pt := Pt) kq) .nil : Env (liftCtx (Pt := Pt) [.prod (e2eDrvStateTy S ℓ) (EKiQT S)]))
      (fun _ => True) B_tot := by
    dsimp only [kiStepBodyClampedC]
    exact cspecE2E_ite_sub (especE2E_kiQueryOkE hS hPq b_on.q_total
        (min qStart (min b_on.q_total S.N_send_tot)) s.1 kq hs.2.mbPrins_short hb32) hCondLe
      (fun _ => cLe (cspecE2E_bind (Q := fun _ => True) hStep
        fun _ _ => cRet (eOFT (OpFreeExpr_kiStep_ret (S := S) (MP := MP)))) (Nat.add_zero _).le)
      (fun _ => retOF_le)
  exact (cspec_kiStepShell (qcs := qcs) B_tot (kiStepBodyClampedC (Pt := Pt) qStart b_on)
    s kq (.succ (.succ .zero)) .zero ρ hρS hρQ hBody).2

end KiMain

/-! ## §4. Session-Start & Slot-Promotion Bounds (`dynX_prefixHandlePre_ctl_le`, `dynX_prefixHandlePost_ctl_le`) -/

private abbrev ESpecA {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [Inhabited Pt] {ℓ w capS : ℕ} (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)
    (qcs : PLQCS ℓ MP w (hwPos hWin) capS) {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} :=
  ESpec (sessIfaceR ℓ Pt w (hwPos hWin)) (modelE ℓ Pt (SessG ℓ)) (modelRawTbl ℓ Pt (SessG ℓ) MP)
    (noStbl _) (fun g x y => qcs.A (.inl g) x y) (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs) (Γ := Γ) (t := t)

private abbrev CSpecA {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [Inhabited Pt] {ℓ w capS : ℕ} (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)
    (qcs : PLQCS ℓ MP w (hwPos hWin) capS) {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} :=
  CSpec (sessIfaceR ℓ Pt w (hwPos hWin)) (modelE ℓ Pt (SessG ℓ)) (modelRawTbl ℓ Pt (SessG ℓ) MP)
    (noStbl _) (fun g x y => qcs.A (.inl g) x y) (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs) (Γ := Γ) (t := t)

private theorem castExpr_var_zero_arg {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] (MP : ModelPrimArgs ℓ Pt)
    (hWin : RAMWordWindow w) (gS : _root_.ReductionDsl.E2ESessionTag) {t₁ : Ty (atomicSig ℓ Pt)}
    (h : t₁ = (sessIfaceR ℓ Pt w (hwPos hWin)).dom gS) {Δ : List (Ty (atomicSig ℓ Pt))}
    (x : t₁.denote) (ρ0 : Env Δ) (y : ((sessIfaceR ℓ Pt w (hwPos hWin)).dom gS).denote) (hy : HEq x y) :
    (BitCodec.encode (⟨.inl (.inr (.inr gS)),
      (castExpr h (Expr.var (O := atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
        (t := t₁) Var.zero)).eval (.cons x ρ0)⟩ :
      Σ g' : (prefixLiftIface ℓ Pt MP w (hwPos hWin)).Tag,
        ((prefixLiftIface ℓ Pt MP w (hwPos hWin)).dom g').denote)).length =
    (BitCodec.encode (⟨.inl (.inr (.inr gS)), y⟩ :
      Σ g' : (prefixLiftIface ℓ Pt MP w (hwPos hWin)).Tag,
        ((prefixLiftIface ℓ Pt MP w (hwPos hWin)).dom g').denote)).length := by
  cases h; cases eq_of_heq hy; rfl

private theorem encode_bytes_bv8_len : ∀ (bs : Bytes), (BitCodec.encode bs).length = 9 * bs.length + 1
  | [] => rfl
  | b :: bs => by
      change (true :: (BitCodec.encode b ++ BitCodec.encode bs)).length = 9 * (bs.length + 1) + 1
      have hb : (BitCodec.encode b).length = 8 := by simp [BitCodec.encode]
      have ih := encode_bytes_bv8_len bs; list_solve

private theorem encode_nat_lt32_le (m : ℕ) (hm : m < 32) : (BitCodec.encode m).length ≤ 12 := by
  have h1 := encode_nat_length_le m
  by_cases h0 : m = 0
  · subst h0; have hb0 : bits 0 = 1 := rfl; bound_solve
  · have hlog : Nat.log 2 m < 5 := (Nat.log_lt_iff_lt_pow (by decide) h0).2 hm
    have hb : bits m = Nat.log 2 m + 1 := rfl; bound_solve

private theorem prefixLiftQueryCode_XQ_static_op_le (ℓ w capM capS C R : ℕ) (Pt : Type)
    [BitCodec Pt] [Inhabited Pt] (MP : ModelPrimArgs ℓ Pt) (hw0 : 0 < w) (hw4 : 4 ≤ w)
    (o : (atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).Op)
    (ho : (modelRawTbl ℓ Pt (SessG ℓ) MP o).isSome = true) (hnh : isNonHmacE2EOp o = true)
    (hpowF : isPow8E2EOp o = false) (_hdynF : isDynAnsE2EOp o = false)
    (hRawStat : ∀ n, e2eOpRawExt ℓ o n = R) (hCap : e2eOpGuardCap ℓ o ≤ C)
    (x : ((prefixLiftIface ℓ Pt MP w hw0).dom (.inl (.inl ⟨o, ho⟩))).denote) :
    (prefixLiftQueryCode ℓ Pt MP w hw0 hw4 capM capS).XQ (.inl (.inl ⟨o, ho⟩)) x ≤
      325 * (BitCodec.encode ((prefixWireBij ℓ Pt MP w hw0).toQ (.inl (.inl ⟨o, ho⟩)) x)).length +
        10100 * (C + 1) + 2 * R + 10 * w + 18000 := by
  let Bij := prefixWireBij ℓ Pt MP w hw0
  have hst := Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer.e2eOpSer_stk_le
    MP (sessIfaceR ℓ Pt w hw0) w o ho hnh
  have hb : ((e2eOpSer MP (sessIfaceR ℓ Pt w hw0) w o ho hnh).2.bits x).length =
      (BitCodec.encode (Bij.toQ (.inl (.inl ⟨o, ho⟩)) x)).length :=
    congrArg List.length (e2eOpSer_bits MP (sessIfaceR ℓ Pt w hw0)
      (e2eSessionWireBijR ℓ Pt w hw0) w o ho hnh x)
  have ht := e2eOpSer_time_le MP (sessIfaceR ℓ Pt w hw0) w o ho hnh x
  rw [hb] at ht
  have hmul := Nat.mul_le_mul (Nat.add_le_add_right (e2eOpCod_layK_le MP (sessIfaceR ℓ Pt w hw0) o ho) 1)
    (Nat.add_le_add_right hCap 1)
  simp +zeta only [prefixLiftQueryCode, hnh, ↓reduceDIte, hpowF, Bool.false_eq_true, ↓reduceIte, hRawStat]
  dsimp only [Bij] at ht hmul ⊢; bound_solve [ndesTD]

local macro "ePrAT " a:term:arg b:term:arg : term => `(espec_pair (Q := fun _ => True) $a $b (fun _ _ _ _ => trivial))

section StartPrimSpecs

variable {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt]
  {ℓ qep w n : ℕ} {MP : ModelPrimArgs ℓ Pt} {hWin : RAMWordWindow w}
  {hLaw : LawfulBitCodec Pt} {hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k}
  {hP : CryptoWellFormedPrimitivesδ MP.P} {hSpqr : SpqrOutBounded MP.P}

local notation "QCS" => qcsInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr
local notation "EE" => ESpecE2E ℓ w MP hWin QCS
local notation "Ex" => E2EExpr ℓ MP
local notation "LF" => liftE2EExpr (Pt := Pt)
local notation "Tr" => (fun _ => True)

private theorem spqrOpIdx_len_le (op : SessionPrim.AtomicSpqrKemOp) :
    (BitCodec.encode (SessionPrim.spqrOpList.idxOf op)).length ≤ 12 :=
  encode_nat_lt32_le _ (by have := List.idxOf_le_length (a := op) (l := SessionPrim.spqrOpList)
                           have : SessionPrim.spqrOpList.length = 12 := rfl; bound_solve)

private theorem symOpIdx_len_le (op : SessionPrim.AtomicSymOp) :
    (BitCodec.encode (SessionPrim.symOpList.idxOf op + 1)).length ≤ 12 :=
  encode_nat_lt32_le _ (by have := List.idxOf_le_length (a := op) (l := SessionPrim.symOpList)
                           have : SessionPrim.symOpList.length = 10 := rfl; bound_solve)

private theorem xq_static_op_20M (o : (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).Op)
    (ho : (modelRawTbl ℓ Pt (SessG ℓ) MP o).isSome = true) (hnh : isNonHmacE2EOp o = true)
    (hpowF : isPow8E2EOp o = false) (hdynF : isDynAnsE2EOp o = false)
    (hRaw : ∀ m, e2eOpRawExt ℓ o m = 2 ^ 17) (hCap : e2eOpGuardCap ℓ o ≤ 1024)
    (x : ((prefixLiftIface ℓ Pt MP w (hwPos hWin)).dom (.inl (.inl ⟨o, ho⟩))).denote)
    (hLen : (BitCodec.encode ((prefixWireBij ℓ Pt MP w (hwPos hWin)).toQ (.inl (.inl ⟨o, ho⟩)) x)).length ≤ 1000) :
    (QCS).qc.XQ (.inl (.inl ⟨o, ho⟩)) x + 6 ≤ 20000000 := by
  have hw2 : w ≤ 192 := hWin.2
  have hXQ := prefixLiftQueryCode_XQ_static_op_le ℓ w (9 * ℓ + 2 ^ 23) (sessionIOBound ℓ qep n)
    1024 (2 ^ 17) Pt MP (hwPos hWin) (hwFour hWin) o ho hnh hpowF hdynF hRaw hCap x
  change (prefixLiftQueryCode ℓ Pt MP w (hwPos hWin) (hwFour hWin) (9 * ℓ + 2 ^ 23)
    (sessionIOBound ℓ qep n)).XQ (.inl (.inl ⟨o, ho⟩)) x + 6 ≤ 20000000; bound_solve

private theorem especE2E_spqrV1InitOp {Γ : List (Ty (e2eSig ℓ))}
    (a : Ex Γ (.prod .bool EBV256)) (ρ : Env (liftCtx (Pt := Pt) Γ))
    (ha : OpFreeExpr (LF a) = true := by rfl) :
    EE (e2eCryptoOp .spqrV1InitOp a) ρ (fun (pqSt : Bytes) => pqSt.length ≤ 8200) 670000000 := by
  unfold ESpecE2E; dsimp only [e2eCryptoOp, liftE2EExpr]
  refine (castExpr_eq_self _ _).symm ▸ WSpec.mono
    (espec_op_some (O := atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (.inr (.inr (.inr (.inl .spqrV1InitOp)))) rfl
      (Qa := Tr) (Q := fun (pqSt : Bytes) => pqSt.length ≤ 8200) (Ba := 0) (Bq := 670000000) (Bp := 0)
      (espec_castExpr _ _ ρ (espec_opFree_true _ ρ ha))
      (fun ⟨isA, k0⟩ _ => by
        have hw2 : w ≤ 192 := hWin.2
        have hXQ := prefixLiftQueryCode_XQ_static_op_le ℓ w (9 * ℓ + 2 ^ 23) (sessionIOBound ℓ qep n)
          (2 ^ 16) (2 ^ 17) Pt MP (hwPos hWin) (hwFour hWin) (.inr (.inr (.inr (.inl .spqrV1InitOp))))
          rfl rfl rfl rfl (fun _ => rfl) le_rfl (isA, k0)
        have hLen : (BitCodec.encode ((prefixWireBij ℓ Pt MP w (hwPos hWin)).toQ
            (.inl (.inl ⟨.inr (.inr (.inr (.inl .spqrV1InitOp))), rfl⟩)) (isA, k0))).length ≤ 400 := by
          change (false :: true :: (BitCodec.encode (2 : ℕ) ++
            BitCodec.encode (SessionPrim.spqrOpList.idxOf .spqrV1InitOp) ++
            (BitCodec.encode isA ++ BitCodec.encode k0))).length ≤ 400
          have hk0 : (BitCodec.encode (k0 : BitVec 256)).length = 256 := MainSecurity.BitCodecProofs.encode_bitVec_length k0
          have := encode_nat_lt32_le 2 (by decide); have := spqrOpIdx_len_le .spqrV1InitOp
          have : (BitCodec.encode isA).length = 1 := by cases isA <;> rfl
          simp only [List.length_cons, List.length_append]; omega
        change (prefixLiftQueryCode ℓ Pt MP w (hwPos hWin) (hwFour hWin) (9 * ℓ + 2 ^ 23)
          (sessionIOBound ℓ qep n)).XQ (.inl (.inl ⟨.inr (.inr (.inr (.inl .spqrV1InitOp))), rfl⟩)) (isA, k0) + 6 ≤ 670000000
        omega)
      fun ⟨isA, k0⟩ (rawOut : Bytes) _ hAns => by
        dsimp only [modelRawTbl, e2eRawTbl, Expr.eval, Env.get]
        refine ⟨?_, le_rfl⟩; change rawOut.length ≤ 8200
        have hShort := hAns rfl; unfold _root_.MainSecurity.ShortAnsAt at hShort
        change (BitCodec.encode ((prefixWireBij ℓ Pt MP w (hwPos hWin)).toQ
            (.inl (.inl ⟨.inr (.inr (.inr (.inl .spqrV1InitOp))), rfl⟩)) (isA, k0)) ++ BitCodec.encode rawOut).length ≤
          (BitCodec.encode ((prefixWireBij ℓ Pt MP w (hwPos hWin)).toQ
            (.inl (.inl ⟨.inr (.inr (.inr (.inl .spqrV1InitOp))), rfl⟩)) (isA, k0))).length + 2 ^ 16 at hShort
        rw [List.length_append, encode_bytes_bv8_len rawOut] at hShort; omega) (fun _ h => h) (by omega)

private theorem especE2E_initFixedSpkGsE {Γ : List (Ty (e2eSig ℓ))}
    (idsE : Ex Γ (.prod CryptoVerification.E2E.Costed.IdKey CryptoVerification.E2E.Costed.IdKey))
    (argE : Ex Γ (.prod EBV256 (.prod (.prod (.prod EBV256 EBV256) (.prod EBV256 EBV256)) .bool)))
    (ρ : Env (liftCtx (Pt := Pt) Γ))
    (hi : OpFreeExpr (LF idsE) = true := by rfl) (ha : OpFreeExpr (LF argE) = true := by rfl) :
    EE (E2E.Dsl.StartAndExtSmAux.initFixedSpkGsE idsE argE) ρ Tr 1450000000 := by
  have hKP : ∀ {Δ} (a : Ex Δ EBV256) (σ0 : Env (liftCtx (Pt := Pt) Δ)), OpFreeExpr (LF a) = true →
      EE (e2eCryptoOp .sessionKeyPairGen a) σ0 Tr 20000000 := fun a σ0 ha0 => by
    unfold ESpecE2E; dsimp only [e2eCryptoOp, liftE2EExpr]
    refine (castExpr_eq_self _ _).symm ▸ WSpec.mono
      (espec_op_some (O := atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
        (.inr (.inr (.inl .sessionKeyPairGen))) rfl (Qa := Tr) (Q := Tr) (Ba := 0) (Bq := 20000000) (Bp := 0)
        (espec_castExpr _ _ σ0 (espec_opFree_true _ σ0 ha0))
        (fun (x : BitVec 256) _ => xq_static_op_20M (.inr (.inr (.inl .sessionKeyPairGen))) rfl rfl rfl rfl (fun _ => rfl) le_rfl x (by
          change (false :: true :: (BitCodec.encode (0 : ℕ) ++
            BitCodec.encode (SessionPrim.symOpList.idxOf .sessionKeyPairGen + 1) ++ BitCodec.encode x)).length ≤ 1000
          have hx : (BitCodec.encode x).length = 256 := MainSecurity.BitCodecProofs.encode_bitVec_length x
          have := encode_nat_lt32_le 0 (by decide); have := symOpIdx_len_le .sessionKeyPairGen
          simp only [List.length_cons, List.length_append]; bound_solve))
        (fun _ _ _ _ => ⟨trivial, le_rfl⟩)) (fun _ _ => trivial) (by omega)
  have hRt : ∀ {Δ} (a : Ex Δ (.prod EBV256 (.prod CryptoVerification.E2E.Costed.PK EBV256)))
      (σ0 : Env (liftCtx (Pt := Pt) Δ)), OpFreeExpr (LF a) = true →
      EE (e2eCryptoOp .sessionRootCreateChain a) σ0 Tr 20000000 := fun a σ0 ha0 => by
    unfold ESpecE2E; dsimp only [e2eCryptoOp, liftE2EExpr]
    refine (castExpr_eq_self _ _).symm ▸ WSpec.mono
      (espec_op_some (O := atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
        (.inr (.inr (.inl .sessionRootCreateChain))) rfl (Qa := Tr) (Q := Tr) (Ba := 0) (Bq := 20000000) (Bp := 0)
        (espec_castExpr _ _ σ0 (espec_opFree_true _ σ0 ha0))
        (fun ⟨rk, pk, sk⟩ _ => xq_static_op_20M (.inr (.inr (.inl .sessionRootCreateChain))) rfl rfl rfl rfl (fun _ => rfl) le_rfl (rk, pk, sk) (by
          change (false :: true :: (BitCodec.encode (0 : ℕ) ++
            BitCodec.encode (SessionPrim.symOpList.idxOf .sessionRootCreateChain + 1) ++
            (BitCodec.encode rk ++ (BitCodec.encode pk ++ BitCodec.encode sk)))).length ≤ 1000
          have hrk : (BitCodec.encode (rk : BitVec 256)).length = 256 := MainSecurity.BitCodecProofs.encode_bitVec_length rk
          have hsk : (BitCodec.encode (sk : BitVec 256)).length = 256 := MainSecurity.BitCodecProofs.encode_bitVec_length sk
          have hpk : (BitCodec.encode (pk : PublicKey)).length = 256 := encode_publicKey_length pk
          have := encode_nat_lt32_le 0 (by decide); have := symOpIdx_len_le .sessionRootCreateChain
          simp only [List.length_cons, List.length_append]; bound_solve))
        (fun _ _ _ _ => ⟨trivial, le_rfl⟩)) (fun _ _ => trivial) (by omega)
  have hJoin : ∀ {Δ} {σ0 : Env (liftCtx (Pt := Pt) Δ)}
      {e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12} {B1 B2 B3 B4 B5 B6 B7 B8 B9 B10 B11 B12 : ℕ},
      EE e1 σ0 Tr B1 → EE e2 σ0 Tr B2 → EE e3 σ0 Tr B3 → EE e4 σ0 Tr B4 → EE e5 σ0 Tr B5 →
      EE e6 σ0 Tr B6 → EE e7 σ0 Tr B7 → EE e8 σ0 (fun x => x = 0) B8 →
      EE e9 σ0 (fun xs => xs = [] ∨ xs = [0]) B9 → EE e10 σ0 Tr B10 →
      EE e11 σ0 (fun rs => rs = [] ∨ ∃ pk ck?, rs = [(pk, (ck?, []))]) B11 →
      EE e12 σ0 (fun (bs : Bytes) => bs.length ≤ 8200) B12 →
      EE (e2ePureOp .ghostStateJoin (.pair e1 (.pair e2 (.pair e3 (.pair e4 (.pair e5 (.pair e6 (.pair e7
          (.pair e8 (.pair e9 (.pair e10 (.pair e11 e12)))))))))))) σ0 Tr
        ((B1 + (B2 + (B3 + (B4 + (B5 + (B6 + (B7 + (B8 + (B9 + (B10 + (B11 + B12))))))))))) + 1200000) :=
    fun h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 =>
      ePure .ghostStateJoin (ePrS h1 (ePrS h2 (ePrS h3 (ePrS h4 (ePrS h5 (ePrS h6
          (ePrS h7 (ePrC h8 (ePrC h9 (ePrS h10 (ePrC h11 h12)))))))))))
        fun ⟨isB, ver, locId, remId?, rk, prevCtr, pend, _, cEps, sc?, rcs, pqSt⟩ ⟨h0, hE, hR, hP⟩ => by
          dsimp only at h0 hE hR hP; subst h0
          exact ⟨trivial, tightPureOpW_ghostStateJoin_init_le ℓ Pt w isB ver locId remId? rk prevCtr pend cEps hE sc? rcs hR pqSt hP⟩
  have hRcs : ∀ {Δ} (σ0 : Env (liftCtx (Pt := Pt) Δ))
      (pkE : Ex Δ CryptoVerification.E2E.Costed.PK) (ckE : Ex Δ EBV256),
      OpFreeExpr (LF pkE) = true → OpFreeExpr (LF ckE) = true →
      EE (.cons (.pair pkE (.pair (.some (.pair ckE (e2ePureOp (.u32Lit 0#32) .unit))) .nil)) .nil)
        σ0 (fun rs => rs = [] ∨ ∃ pk ck?, rs = [(pk, (ck?, []))]) 5000 := fun σ0 pkE ckE hp hc =>
    eLe (especE2E_cons (B₁ := 0 + (0 + 5000 + 0)) (B₂ := 0)
      (Q₁ := fun (e : (liftTy (Pt := Pt) CryptoVerification.E2E.Costed.drRecvChainT).denote) => [] = e.2.2)
      (Q₂ := fun rs => rs = [])
      (ePrS (ofT hp) (ePrS (eSomeT (ePrT (ofT hc) (eU32Lit _))) (eOF rfl rfl)))
      (eOF rfl rfl) fun ⟨pk, ck?, ms⟩ _ he hnil => by
        change [] = ms at he; subst he; subst hnil; exact Or.inr ⟨pk, ck?, rfl⟩) (by omega)
  dsimp only [E2E.Dsl.StartAndExtSmAux.initFixedSpkGsE, E2E.Dsl.StartAndExtSmAux.initFixedSpkAliceE,
    E2E.Dsl.StartAndExtSmAux.initFixedSpkBobE]
  exact eLe (eLetOF (by simp only [liftE2EExpr, OpFreeExpr, hi, ha, Bool.and_self])
      (ePrT (ePrT
        (eLetOF rfl (eLetE (Qx := fun (mid : PublicKey × (PublicKey × BitVec 256) × Bytes) => mid.2.2.length ≤ 8200)
          (ePrS (eFstT (hKP _ _ rfl)) (ePrS (hKP _ _ rfl) (especE2E_spqrV1InitOp _ _ rfl)))
          fun _ hmid => eOptM (hRt _ _ rfl)
            (fun _ => hJoin (B11 := 5000) (ofT rfl) (eU32Lit _) (ofT rfl) (ofT rfl) (ofT rfl) (eU32Lit _)
              (ofT rfl) (eOF rfl rfl) (eOF rfl (Or.inr rfl)) (ofT rfl) (hRcs _ _ _ rfl rfl) (eOF rfl hmid))
            (fun _ _ => hJoin (B11 := 5000) (ofT rfl) (eU32Lit _) (ofT rfl) (ofT rfl) (ofT rfl) (eU32Lit _)
              (ofT rfl) (eOF rfl rfl) (eOF rfl (Or.inr rfl))
              (eSomeT (ePrT (ofT rfl) (ePrT (ofT rfl) (eU32Lit _)))) (hRcs _ _ _ rfl rfl) (eOF rfl hmid))))
        (eLetOF rfl (eLetE (Qx := Tr) (hKP _ _ rfl)
          fun _ _ => eLetE (Qx := fun (pqSt : Bytes) => pqSt.length ≤ 8200)
            (especE2E_spqrV1InitOp _ _ rfl) fun _ hpq =>
              hJoin (ofT rfl) (eU32Lit _) (ofT rfl) (ofT rfl) (ofT rfl) (eU32Lit _) (ofT rfl)
                (eOF rfl rfl) (eOF rfl (Or.inl rfl))
                (eSomeT (ePrT (ofT rfl) (ePrT (ofT rfl) (eU32Lit _))))
                (eOF rfl (Or.inl rfl)) (eOF rfl hpq))))
        (ofT rfl))) (by omega)

private theorem espec_initV1BraidStE2EE (isAlice : Bool) {Γ : List (Ty (atomicSig ℓ Pt))}
    (pqrKeyE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (BV256 (ℓ := ℓ) (Pt := Pt)))
    (ρ : Env Γ) (hqf : OpFreeExpr pqrKeyE = true := by rfl) :
    ESpecA MP hWin QCS (initV1BraidStE2EE isAlice pqrKeyE) ρ Tr 11200000000 := by
  dsimp only [initV1BraidStE2EE, Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs.e2eSpqrE]
  have hNil : ∀ {Δ} (σ0 : Env Δ), ESpecA MP hWin QCS
      (Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs.e2ePureE (.bytesLit 32 []) .unit) σ0 Tr 80000 := fun σ0 =>
    espec_qFree (B := 80000) _ σ0 rfl trivial (by
      dsimp only [Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs.e2ePureE, exprWork,
        tightLiftSiteD0, siteDPureE2E, siteDInlR, siteDInl,
        AutoCompHaltedPrefixDynXCoreBase.siteDInlR, AutoCompHaltedPrefixDynXCoreBase.siteDInl,
        tightSiteD, tightPureOpW, compSz, atomicPureOps, AtomicPureOp.cost, AtomicPureOp.dom,
        AtomicPureOp.cod, AtomicPureOp.eval, Ops.ioW, Ty.io, Sig.io, atomicSig, AtomicSort.io, B, p32_val, List.length_nil]
      omega)
  refine WSpec.mono (espec_caseOpt_max (Qe := Tr) (Q := Tr) (Be := 11100000000) (Bn := 80000) (Bs := 80000)
    ?_ (fun _ => hNil ρ) (fun o1 _ => WSpec.mono (espec_caseOpt_opFree (Q := Tr) (Bn := 80000) (Bs := 0) rfl
      (fun _ => hNil (.cons o1 ρ)) (fun _ _ => espec_opFree_true _ _ rfl)) (fun _ _ => trivial) (by omega)))
    (fun _ _ => trivial) (by omega)
  refine WSpec.mono (espec_snd (Qa := Tr) (Q := Tr) (B := 100000 + (11000000000 + 0)) ?_ (fun _ _ => trivial))
    (fun _ _ => trivial) (by omega)
  refine espec_op_some (O := atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
    (.inr (.inr (.inr (.inl .spqrNegotiateInit)))) rfl
    (Qa := fun (x : BitVec 8 × (BitVec 32 × Bytes)) => x.2.2.length ≤ 32) (Q := Tr)
    (Ba := 100000) (Bq := 11000000000) (Bp := 0) ?_
    (fun ⟨ver, dir, ak⟩ hx => by
      have hw2 : w ≤ 192 := hWin.2
      have hXQ := prefixLiftQueryCode_XQ_static_op_le ℓ w (9 * ℓ + 2 ^ 23) (sessionIOBound ℓ qep n)
        (2 ^ 20) (2 ^ 20) Pt MP (hwPos hWin) (hwFour hWin) (.inr (.inr (.inr (.inl .spqrNegotiateInit))))
        rfl rfl rfl rfl (fun _ => rfl) le_rfl (ver, (dir, ak))
      have hLen : (BitCodec.encode ((prefixWireBij ℓ Pt MP w (hwPos hWin)).toQ
          (.inl (.inl ⟨.inr (.inr (.inr (.inl .spqrNegotiateInit))), rfl⟩)) (ver, (dir, ak)))).length ≤ 500 := by
        change (false :: true :: (BitCodec.encode (2 : ℕ) ++
          BitCodec.encode (SessionPrim.spqrOpList.idxOf .spqrNegotiateInit) ++
          (BitCodec.encode ver ++ (BitCodec.encode dir ++ BitCodec.encode ak)))).length ≤ 500
        have hv : (BitCodec.encode (ver : BitVec 8)).length = 8 := by simp [BitCodec.encode]
        have hd : (BitCodec.encode (dir : BitVec 32)).length = 32 := by simp [BitCodec.encode]
        have hak := encode_bytes_bv8_len ak
        have := encode_nat_lt32_le 2 (by decide); have := spqrOpIdx_len_le .spqrNegotiateInit
        dsimp only at hx; list_solve
      change (prefixLiftQueryCode ℓ Pt MP w (hwPos hWin) (hwFour hWin) (9 * ℓ + 2 ^ 23)
        (sessionIOBound ℓ qep n)).XQ (.inl (.inl ⟨.inr (.inr (.inr (.inl .spqrNegotiateInit))), rfl⟩)) (ver, (dir, ak)) + 6 ≤ 11000000000
      omega)
    (fun _ _ _ _ => ⟨trivial, le_rfl⟩)
  refine espec_qFree (B := 100000) _ ρ
    (by change (true && true && (true && true && (true && qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) pqrKeyE))) = true
        rw [qFree_of_opFree _ _ hqf]; rfl)
    (by change (CryptoGames.HMAC.keyToBytes32 (pqrKeyE.eval ρ)).length ≤ 32; simp [CryptoGames.HMAC.keyToBytes32]) ?_
  have hwk0 := exprWork_eq_zero_of_opFree (tightLiftSiteD0 ℓ w MP (hwPos hWin) QCS).f pqrKeyE ρ hqf
  change 0 + tightPureOpW ℓ Pt w (.u8Lit 1#8) () + (0 + tightPureOpW ℓ Pt w (.u32Lit (if isAlice then 0#32 else 1#32)) () +
      (exprWork (tightLiftSiteD0 ℓ w MP (hwPos hWin) QCS).f pqrKeyE ρ + tightPureOpW ℓ Pt w .bv256ToBytes32 (pqrKeyE.eval ρ))) ≤ 100000
  rw [hwk0]
  dsimp only [tightPureOpW, compSz, atomicPureOps, AtomicPureOp.cost, AtomicPureOp.dom,
    AtomicPureOp.cod, AtomicPureOp.eval, Ops.ioW, U8, U32, B, Ty.io, Sig.io, atomicSig, AtomicSort.io, BV256, p32_val]
  have hklen : (CryptoGames.HMAC.keyToBytes32 (pqrKeyE.eval ρ)).length = 32 := by simp [CryptoGames.HMAC.keyToBytes32]
  rw [hklen]; omega

private theorem espec_initKemFailSessionTrackE2EE {Γ : List (Ty (atomicSig ℓ Pt))}
    (pqrKeyE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (BV256 (ℓ := ℓ) (Pt := Pt)))
    (ρ : Env Γ) (hqf : OpFreeExpr pqrKeyE = true := by rfl) :
    ESpecA MP hWin QCS (initKemFailSessionTrackE2EE pqrKeyE) ρ Tr 22500000000 := by
  dsimp only [initKemFailSessionTrackE2EE, initKemTrackE2EE]
  refine WSpec.mono (espec_pair (Q₁ := Tr) (Q₂ := Tr) (Q := Tr) (B₁ := 22430000000) (B₂ := 0) ?_
    (espec_opFree_true _ ρ rfl) (fun _ _ _ _ => trivial)) (fun _ _ => trivial) (by omega)
  refine espec_letE_opFree hqf (WSpec.mono (espec_pair (Q₁ := Tr) (Q₂ := Tr) (Q := Tr) (B₁ := 30000) (B₂ := 22400000000) ?_ ?_
    (fun _ _ _ _ => trivial)) (fun _ _ => trivial) (by omega))
  · exact espec_qFree (B := 30000) _ _ rfl trivial (by
      dsimp only [Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs.e2ePureE, exprWork,
        tightLiftSiteD0, siteDPureE2E, siteDInlR, siteDInl,
        AutoCompHaltedPrefixDynXCoreBase.siteDInlR, AutoCompHaltedPrefixDynXCoreBase.siteDInl,
        tightSiteD, tightPureOpW, compSz, atomicPureOps, AtomicPureOp.cost, AtomicPureOp.dom,
        AtomicPureOp.cod, AtomicPureOp.eval, Ops.ioW, Ty.io, Sig.io, atomicSig, AtomicSort.io, U32]
      omega)
  · exact WSpec.mono (ePrAT (espec_opFree_true _ _ rfl) (ePrAT (ePrAT
      (espec_initV1BraidStE2EE true (.var .zero) _ rfl) (espec_initV1BraidStE2EE false (.var .zero) _ rfl))
      (espec_opFree_true _ _ rfl))) (fun _ _ => trivial) (by omega)

end StartPrimSpecs

section GuardE2E

variable {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt]
  {S : Setup} {ℓ w : ℕ} {MP : ModelPrimArgs ℓ Pt} {hWin : RAMWordWindow w} {capS : ℕ}
  {qcs : PLQCS ℓ MP w (hwPos hWin) capS}
  {Γ : List (Ty (e2eSig ℓ))} {ρ : Env (liftCtx (Pt := Pt) Γ)}

local notation "EE" => ESpecE2E ℓ w MP hWin qcs
local notation "Ex" => E2EExpr ℓ MP
local notation "LF" => liftE2EExpr (Pt := Pt)
local notation "Tr" => (fun _ => True)

private theorem especE2E_start_e2eSidEqE (hS : SetupFits32 S) {a b : Ex Γ (ESidT S)}
    (ha : OpFreeExpr (LF a) = true := by rfl) (hb : OpFreeExpr (LF b) = true := by rfl) :
    EE (E2E.Dsl.StartAndExtSmAux.e2eSidEqE a b) ρ Tr 35000 := by
  obtain ⟨hId, hRecv, hOpk, hNoOpk, hSOpk, hSNo⟩ := hS
  dsimp only [E2E.Dsl.StartAndExtSmAux.e2eSidEqE]
  refine eLe (eLetOF (by simp only [liftE2EExpr, OpFreeExpr, ha, hb, Bool.and_self])
    (eSumOF rfl
      (fun _ _ => eSumOF rfl (fun _ _ => eAndT (eFinEq hId ofT) (eFinEq hSOpk ofT)) (fun _ _ => ofT rfl))
      fun _ _ => eSumOF rfl (fun _ _ => ofT rfl) fun _ _ => eSumOF rfl
        (fun _ _ => eSumOF rfl (fun _ _ => eAndT (eFinEq hId ofT) (eFinEq hSNo ofT)) (fun _ _ => ofT rfl))
        fun _ _ => eSumOF rfl (fun _ _ => ofT rfl) fun _ _ => eSumOF rfl
          (fun _ _ => eSumOF rfl
            (fun _ _ => eAndT (eFinEq hId ofT) (eAndT (eFinEq hRecv ofT) (eFinEq hOpk ofT)))
            (fun _ _ => ofT rfl))
          fun _ _ => eSumOF rfl (fun _ _ => ofT rfl) fun _ _ =>
            eAndT (eFinEq hId ofT) (eAndT (eFinEq hRecv ofT) (eFinEq hNoOpk ofT)))) (by omega)

local macro "guard_find_bundle_s " hS:ident nSpk:ident hBundles:ident : tactic => `(tactic| (
  exact eLe (B' := 55000 * $nSpk) (eLetOF rfl (eOMap (Qe := Tr) (eMono
    (eFindOF $nSpk rfl (Bp := 55000) fun e he => by
      have heb := $hBundles e (by
        dsimp only [E2E.Dsl.StartAndExtSmAux.mbBundles, E2E.Dsl.StartAndExtSmAux.drvBase] at he
        ev_dsimp at he; exact List.mem_of_mem_take he)
      exact eLe (eAndT (eAndT (eEq32L (eOF rfl (by ev_dsimp; exact heb.1)) ofT)
          (eEq1568L (eOF rfl (by ev_dsimp; exact heb.2)) ofT))
        (eAndT (eU32Eq (ePrT ofT (eU32N (eFv ($hS).2.1 ofT))))
          (eU32Eq (ePrT ofT (eU32N (eFv ($hS).2.1 ofT)))))) (by omega))
    (fun _ _ => trivial) le_rfl) (fun _ => trivial) (fun _ _ => ofT rfl))) (by omega)))

local macro "guard_find_bundle_r " hS:ident nSpk:ident hBundles:ident : tactic => `(tactic| (
  exact eLe (B' := 55000 * $nSpk) (eLetOF rfl (eOMap (Qe := Tr) (eMono
    (eFindOF $nSpk rfl (Bp := 55000) fun e he => by
      have heb := $hBundles e (by
        dsimp only [E2E.Dsl.E2EStateRepr.mbBundles, E2E.Dsl.E2EStateRepr.drvBase] at he
        ev_dsimp at he; exact List.mem_of_mem_take he)
      exact eLe (eAndT (eAndT (eAndT (eEq32L (eOF rfl (by ev_dsimp; exact heb.1)) ofT)
          (eEq1568L (eOF rfl (by ev_dsimp; exact heb.2)) ofT))
        (eU32Eq (ePrT ofT (eU32N (eFv ($hS).2.1 ofT)))))
        (eU32Eq (ePrT ofT (eU32N (eFv ($hS).2.1 ofT))))) (by omega))
    (fun _ _ => trivial) le_rfl) (fun _ => trivial) (fun _ _ => ofT rfl))) (by omega)))

local macro "guard_checks_tail " hS:ident nInst:ident q:ident : tactic => `(tactic| (
  · exact eLe (eLetOF (by dsimp only [liftE2EExpr, OpFreeExpr, bndOpkB]; rfl) (eOptOF rfl (fun _ => ofT rfl) fun _ _ =>
      eAndT (eNotT (eAnyOF $nInst rfl (Bp := 29000) fun _ _ => eLe
          (eAndT (eAndT (eOptOF rfl (fun _ => ofT rfl) fun _ _ => eFinEq ($hS).1 ofT)
            (eOptOF rfl (fun _ => ofT rfl) fun _ _ => eFinEq ($hS).2.1 ofT))
            (eOptOF rfl (fun _ => ofT rfl) fun _ _ => eU32Eq ofT)) (by omega)))
        (eNotT (eAnyOF $q rfl (Bp := 80000) fun _ _ => eLe
          (eAndT (eAndT (eFinEq ($hS).1 ofT) (eFinEq ($hS).2.1 ofT))
            (eEqNT (eFv ($hS).2.2.1 ofT) (eU32ToN ofT))) (by omega))))) (by omega)
  · exact eLe (eLetOF (by dsimp only [liftE2EExpr, OpFreeExpr, bndOpkB]; rfl)
      (eOptOF rfl (fun _ => eNotT (eAnyOF $q rfl (Bp := 10000) fun _ _ => eLe (eFinEq ($hS).1 ofT) (by omega)))
        (fun _ _ => ofT rfl))) (by omega)))

local macro "guard_checks_s " hS:ident nInst:ident q:ident hPrins:ident hOpks:ident : tactic => `(tactic| (
  refine eAndT (Q₁ := Tr) (Q₂ := Tr) (B₁ := 125000 * $q + (29000 * $nInst + 80000 * $q)) (B₂ := 10000 * $q)
    (eAndT (Q₁ := Tr) (Q₂ := Tr) (B₁ := 125000 * $q) (B₂ := 29000 * $nInst + 80000 * $q) ?_ ?_) ?_
  · exact eLe (eLetOF rfl (eAndT
      (eAnyOF $q rfl (Bp := 15000) fun e he => eLe (eAndT (eFinEq ($hS).1 ofT) (eEq32L (eOF rfl (by
        dsimp only [E2E.Dsl.StartAndExtSmAux.drvBase] at he
        ev_dsimp at he; ev_dsimp; exact $hPrins e (List.mem_of_mem_take he))) ofT)) (by omega))
      (eLetOF rfl (eOptOF rfl (fun _ => ofT rfl) fun _ _ => eAnyOF $q rfl (Bp := 110000) fun e he => eLe
        (eAndT (eAndT (eFinEq ($hS).1 ofT) (eFinEq ($hS).2.1 ofT))
          (eAndT (eAndT (eU32Eq (ePrT (eU32N (eFv ($hS).2.2.1 ofT)) ofT))
            (eEqNT (eFv ($hS).2.2.1 ofT) (eU32ToN ofT))) (eEq32L (eOF rfl (by
              dsimp only [E2E.Dsl.StartAndExtSmAux.drvBase] at he
              ev_dsimp at he; ev_dsimp; exact $hOpks e (List.mem_of_mem_take he))) ofT))) (by omega))))) (by omega)
  guard_checks_tail $hS $nInst $q))

local macro "guard_checks_r " hS:ident nInst:ident q:ident hPrins:ident hOpks:ident : tactic => `(tactic| (
  refine eAndT (Q₁ := Tr) (Q₂ := Tr) (B₁ := 125000 * $q + (29000 * $nInst + 80000 * $q)) (B₂ := 10000 * $q)
    (eAndT (Q₁ := Tr) (Q₂ := Tr) (B₁ := 125000 * $q) (B₂ := 29000 * $nInst + 80000 * $q) ?_ ?_) ?_
  · exact eLe (eLetOF rfl (eAndT
      (eAnyOF $q rfl (Bp := 15000) fun e he => eLe (eAndT (eFinEq ($hS).1 ofT) (eEq32L (eOF rfl (by
        dsimp only [E2E.Dsl.E2EStateRepr.drvBase] at he
        ev_dsimp at he; ev_dsimp; exact $hPrins e (List.mem_of_mem_take he))) ofT)) (by omega))
      (eLetOF rfl (eOptOF rfl (fun _ => ofT rfl) fun _ _ => eAnyOF $q rfl (Bp := 110000) fun e he => eLe
        (eAndT (eAndT (eAndT (eAndT (eFinEq ($hS).1 ofT) (eFinEq ($hS).2.1 ofT))
          (eU32Eq (ePrT (eU32N (eFv ($hS).2.2.1 ofT)) ofT)))
          (eEqNT (eFv ($hS).2.2.1 ofT) (eU32ToN ofT))) (eEq32L (eOF rfl (by
            dsimp only [E2E.Dsl.E2EStateRepr.drvBase] at he
            ev_dsimp at he; ev_dsimp; exact $hOpks e (List.mem_of_mem_take he))) ofT)) (by omega))))) (by omega)
  guard_checks_tail $hS $nInst $q))

private theorem especE2E_start_bhE2EGuardE (hS : SetupFits32 S)
    (nInst q nSpk : ℕ) (hnInst : nInst ≤ q) (hnSpk : nSpk ≤ q)
    {σE : Ex Γ (e2eDrvStateTy S ℓ)} {sidE : Ex Γ (ESidT S)}
    (hσ : OpFreeExpr (LF σE) = true := by rfl) (hs : OpFreeExpr (LF sidE) = true := by rfl)
    (hPrins : ∀ e ∈ ((LF σE).eval ρ).1.1, e.2.length ≤ 32)
    (hBundles : ∀ e ∈ ((LF σE).eval ρ).1.2.1, e.2.1.length ≤ 32 ∧ e.2.2.length ≤ 1568)
    (hOpks : ∀ e ∈ ((LF σE).eval ρ).1.2.2.1, e.2.length ≤ 32)
    (hSends : ∀ e ∈ ((LF σE).eval ρ).1.2.2.2,
      e.2.1.1.length ≤ 32 ∧ e.2.1.2.2.1.length ≤ 32 ∧
      (∀ opk ∈ e.2.1.2.2.2.2.1, opk.2.length ≤ 32) ∧ HdrShort (ℓ := ℓ) (Pt := Pt) e.2.2)
    (hInstHdr : ∀ d ∈ ((LF σE).eval ρ).2.2.2.1, HdrShort (ℓ := ℓ) (Pt := Pt) d.2.1) :
    EE (E2E.Dsl.StartAndExtSmAux.bhE2EGuardE nInst q nSpk q q σE sidE) ρ
      (fun optG => ∀ gHit ∈ optG, gHit.1.1.length ≤ 32 ∧ gHit.2.1.1.length ≤ 32)
      (400000 * q + 10000) := by
  dsimp only [E2E.Dsl.StartAndExtSmAux.bhE2EGuardE]
  exact eLe (eLetOF (by simp only [liftE2EExpr, OpFreeExpr, hσ, hs, Bool.and_self])
      (eIteQ (eAnyOF nInst rfl (Bp := 35000) fun _ _ => especE2E_start_e2eSidEqE hS)
        (fun _ => eOF rfl (fun _ h => nomatch h)) fun _ =>
          eOptM (eFindOF q rfl (Bp := 35000) fun _ _ => especE2E_start_e2eSidEqE hS)
            (fun _ => eOF rfl (fun _ h => nomatch h)) fun sbh hsbh0 =>
            let hsbh := hSends sbh (List.mem_of_mem_take (hsbh0 sbh rfl))
            eIteQ (eAnyOF nInst rfl (Bp := 3500) fun d hd =>
                eEq32L (eOF rfl (by dsimp only [E2E.Dsl.StartAndExtSmAux.miHdr, hdrEkA]; ev_dsimp
                                    exact (hInstHdr d (List.mem_of_mem_take hd)).2.1)) ofT)
              (fun _ => eOF rfl (fun _ h => nomatch h)) fun _ =>
                eOptM (Qe := Tr) (by dsimp only [E2E.Dsl.StartAndExtSmAux.guardFindBundleE]
                                     guard_find_bundle_s hS nSpk hBundles)
                  (fun _ => eOF rfl (fun _ h => nomatch h)) fun _ _ =>
                    eIteQ (by dsimp only [E2E.Dsl.StartAndExtSmAux.guardCheckPrinOpkE,
                                E2E.Dsl.StartAndExtSmAux.bhBaseOpkOkE, E2E.Dsl.StartAndExtSmAux.guardOpkAvailableE,
                                E2E.Dsl.StartAndExtSmAux.guardCorrOkE]
                              guard_checks_s hS nInst q hPrins hOpks)
                      (fun _ => eOF rfl (fun _ hg => by ev_dsimp at hg; cases hg; exact ⟨hsbh.2.2.2.1, hsbh.1⟩))
                      (fun _ => eOF rfl (fun _ h => nomatch h)))) (by omega)

private theorem especE2E_repr_prepStartSpkE (hS : SetupFits32 S)
    (nInst q nSpk : ℕ) (hnInst : nInst ≤ q) (hnSpk : nSpk ≤ q)
    {σE : Ex Γ (e2eDrvStateTy S ℓ)} {sidE : Ex Γ (ESidT S)}
    (hσ : OpFreeExpr (LF σE) = true := by rfl) (hs : OpFreeExpr (LF sidE) = true := by rfl)
    (hPrins : ∀ e ∈ ((LF σE).eval ρ).1.1, e.2.length ≤ 32)
    (hBundles : ∀ e ∈ ((LF σE).eval ρ).1.2.1, e.2.1.length ≤ 32 ∧ e.2.2.length ≤ 1568)
    (hOpks : ∀ e ∈ ((LF σE).eval ρ).1.2.2.1, e.2.length ≤ 32)
    (hInstHdr : ∀ d ∈ ((LF σE).eval ρ).2.2.2.1, HdrShort (ℓ := ℓ) (Pt := Pt) d.2.1) :
    EE (E2E.Dsl.E2EStateRepr.prepStartSpkE nInst q nSpk q q σE sidE) ρ Tr (600000 * q + 10000) := by
  have hReprSid : ∀ {Δ} {σ0 : Env (liftCtx (Pt := Pt) Δ)} {a b : Ex Δ (ESidT S)},
      OpFreeExpr (LF a) = true → OpFreeExpr (LF b) = true →
      EE (E2E.Dsl.E2EStateRepr.e2eSidEqE a b) σ0 Tr 130000 := fun ha hb => by
    dsimp only [E2E.Dsl.E2EStateRepr.e2eSidEqE]
    exact eLe (eLetOF (by simp only [liftE2EExpr, OpFreeExpr, ha, hb, Bool.and_self]) (eSidEq hS rfl rfl)) (by omega)
  dsimp only [E2E.Dsl.E2EStateRepr.prepStartSpkE, E2E.Dsl.E2EStateRepr.bhE2EGuardE]
  exact eLe (eOMap (Qe := Tr)
      (eLetOF (by simp only [liftE2EExpr, OpFreeExpr, hσ, hs, Bool.and_self])
        (eIteT (eAnyOF nInst rfl (Bp := 130000) fun _ _ => hReprSid rfl rfl)
          (ofT rfl) (eOptM (eFindOF q rfl (Bp := 130000) fun _ _ => hReprSid rfl rfl)
            (fun _ => ofT rfl) fun _ _ => eIteT
              (eAnyOF nInst rfl (Bp := 3500) fun d hd =>
                eEq32L (eOF rfl (by dsimp only [E2E.Dsl.E2EStateRepr.miHdr, hdrEkA]; ev_dsimp
                                    exact (hInstHdr d (List.mem_of_mem_take hd)).2.1)) ofT)
              (ofT rfl) (eOptM (Qe := Tr) (by dsimp only [E2E.Dsl.E2EStateRepr.guardFindBundleE]
                                              guard_find_bundle_r hS nSpk hBundles)
                (fun _ => ofT rfl) fun _ _ => eIteT (by
                    dsimp only [E2E.Dsl.E2EStateRepr.guardCheckPrinOpkE, E2E.Dsl.E2EStateRepr.bhBaseOpkOkE,
                      E2E.Dsl.E2EStateRepr.guardOpkAvailableE, E2E.Dsl.E2EStateRepr.guardCorrOkE]
                    guard_checks_r hS nInst q hPrins hOpks)
                  (ofT rfl) (ofT rfl)))))
      (fun _ => trivial) (fun _ _ => ofT rfl)) (by omega)

local macro "peel_sum_r " h:ident : tactic => `(tactic| (apply eSumOF rfl (fun _ _ => ofT rfl); intro _ $h))

private theorem especE2E_extractDrKey32E {krE : Ex Γ EKiRT}
    (hkr : OpFreeExpr (LF krE) = true := by rfl)
    (hShort : Kr1Short (ℓ := ℓ) (Pt := Pt) ((LF krE).eval ρ)) :
    EE (E2E.Dsl.StartAndExtSmAux.extractDrKey32E krE) ρ Tr 300000 := by
  dsimp only [E2E.Dsl.StartAndExtSmAux.extractDrKey32E]; apply eLe
  · apply eSumOF hkr (fun _ _ => ofT rfl); intro _ h1
    peel_sum_r h2; peel_sum_r h3; peel_sum_r h4; peel_sum_r h5; peel_sum_r h6; peel_sum_r h7; peel_sum_r h8
    exact eSumOF rfl (fun dk hdk0 => by
      ev_dsimp at h1 h2 h3 h4 h5 h6 h7 h8 hdk0
      have hdk := hShort dk (by rw [h1, h2, h3, h4, h5, h6, h7, h8, hdk0])
      exact eIteT (eAndT (eAndT (eEqNT (ePbLen32 (eOF rfl (by ev_dsimp; exact hdk.1))) ofT)
          (eEqNT (ePbLen32 (eOF rfl (by ev_dsimp; exact hdk.2.1))) ofT)) (eEqNT (ePbLen32 (eOF rfl (by ev_dsimp; exact hdk.2.2))) ofT))
        (eSomeT (ePrT (ePrT (ePbBv (eOF rfl (by ev_dsimp; exact hdk.1))) (ePbBv (eOF rfl (by ev_dsimp; exact hdk.2.1))))
          (ePbBv (eOF rfl (by ev_dsimp; exact hdk.2.2))))) (ofT rfl)) (fun _ _ => ofT rfl)
  · omega

private theorem especE2E_extractSpkSk32E {krE : Ex Γ EKiRT}
    (hkr : OpFreeExpr (LF krE) = true := by rfl)
    (hShort : Kr2Short (ℓ := ℓ) (Pt := Pt) ((LF krE).eval ρ)) :
    EE (E2E.Dsl.StartAndExtSmAux.extractSpkSk32E krE) ρ Tr 100000 := by
  dsimp only [E2E.Dsl.StartAndExtSmAux.extractSpkSk32E]; apply eLe
  · apply eSumOF hkr (fun _ _ => ofT rfl); intro _ h1
    peel_sum_r h2; peel_sum_r h3; peel_sum_r h4; peel_sum_r h5; peel_sum_r h6
    peel_sum_r h7; peel_sum_r h8; peel_sum_r h9; apply eSumOF rfl (fun _ _ => ofT rfl); intro sk hsk0
    ev_dsimp at h1 h2 h3 h4 h5 h6 h7 h8 h9 hsk0
    have hsk := hShort sk (by rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, hsk0])
    exact eIteT (eEqNT (ePbLen32 (eOF rfl (by ev_dsimp; exact hsk))) ofT)
      (eSomeT (ePbBv (eOF rfl (by ev_dsimp; exact hsk)))) (ofT rfl)
  · omega

end GuardE2E

local macro "of_drv_tac" : tactic => `(tactic|
  simp only [E2E.Dsl.StartAndExtSmAux.drvSetInstsAndMetaE, E2E.Dsl.StartAndExtSmAux.drvSetInstsAndPausedE,
    E2E.Dsl.StartAndExtSmAux.drvSetInstMetaE, E2E.Dsl.StartAndExtSmAux.drvBase,
    E2E.Dsl.StartAndExtSmAux.drvCorrPrins, E2E.Dsl.StartAndExtSmAux.drvRevAndConsumed,
    E2E.Dsl.StartAndExtSmAux.drvInsts, E2E.Dsl.StartAndExtSmAux.drvInstMeta,
    E2E.Dsl.StartAndExtSmAux.drvSt, E2E.Dsl.StartAndExtSmAux.drvB,
    E2E.Dsl.StartAndExtSmAux.miSetGsE, E2E.Dsl.StartAndExtSmAux.miSid,
    E2E.Dsl.StartAndExtSmAux.miHdr, E2E.Dsl.StartAndExtSmAux.miIdA,
    E2E.Dsl.StartAndExtSmAux.miIdB, E2E.Dsl.StartAndExtSmAux.miSpkCoins,
    E2E.Dsl.StartAndExtSmAux.listSetE, E2E.Dsl.StartAndExtSmAux.listSnocE,
    E2E.Dsl.StartAndExtSmAux.bhDrvSessionInitPrinE, E2E.Dsl.StartAndExtSmAux.imIkACorr,
    E2E.Dsl.StartAndExtSmAux.imBobAccepted, isBobAcceptSmRE, isBobRecvSmQE, isSomeE,
    drvSetStE, eLet, eCaseOpt, eCaseSum, v, Ext.wk, Expr.v0, Expr.v1, Expr.v2,
    liftE2EExpr, OpFreeExpr, Bool.and_self])

section StartCtl

variable {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt]

local notation "LF" => liftE2EExpr (Pt := Pt)
local notation "Tr" => (fun _ => True)

private theorem especE2E_finishStartSpkGenE {S : Setup} {ℓ qep w n : ℕ} {MP : ModelPrimArgs ℓ Pt}
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P) (hS : SetupFits32 S)
    (nInst q nSpk : ℕ) (hnInst : nInst ≤ q) (hnSpk : nSpk ≤ q)
    {Γ : List (Ty (e2eSig ℓ))} {ρ : Env (liftCtx (Pt := Pt) Γ)}
    {bModeE : E2EExpr ℓ MP Γ (.opt .bool)} {σE : E2EExpr ℓ MP Γ (e2eDrvStateTy S ℓ)}
    {argsE : E2EExpr ℓ MP Γ (.prod (ESidT S) (.prod EKiRT (.prod EKiRT EBV256)))}
    (hb : OpFreeExpr (LF bModeE) = true) (hσ : OpFreeExpr (LF σE) = true) (ha : OpFreeExpr (LF argsE) = true)
    (hPrins : ∀ e ∈ ((LF σE).eval ρ).1.1, e.2.length ≤ 32)
    (hBundles : ∀ e ∈ ((LF σE).eval ρ).1.2.1, e.2.1.length ≤ 32 ∧ e.2.2.length ≤ 1568)
    (hOpks : ∀ e ∈ ((LF σE).eval ρ).1.2.2.1, e.2.length ≤ 32)
    (hSends : ∀ e ∈ ((LF σE).eval ρ).1.2.2.2,
      e.2.1.1.length ≤ 32 ∧ e.2.1.2.2.1.length ≤ 32 ∧
      (∀ opk ∈ e.2.1.2.2.2.2.1, opk.2.length ≤ 32) ∧ HdrShort (ℓ := ℓ) (Pt := Pt) e.2.2)
    (hInstHdr : ∀ d ∈ ((LF σE).eval ρ).2.2.2.1, HdrShort (ℓ := ℓ) (Pt := Pt) d.2.1)
    (hKr1 : Kr1Short (ℓ := ℓ) (Pt := Pt) ((LF argsE).eval ρ).2.1)
    (hKr2 : Kr2Short (ℓ := ℓ) (Pt := Pt) ((LF argsE).eval ρ).2.2.1) :
    ESpecE2E ℓ w MP hWin (qcsInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr)
      (E2E.Dsl.StartAndExtSmAux.finishStartSpkGenE nInst q nSpk q q bModeE σE argsE) ρ
      Tr (400000 * q + 1550000000) := by
  dsimp only [E2E.Dsl.StartAndExtSmAux.finishStartSpkGenE]
  refine eLe (eLetOF (by dsimp only [liftE2EExpr, OpFreeExpr]; rw [hb, hσ, ha]; rfl)
    (eOptM (especE2E_start_bhE2EGuardE hS nInst q nSpk hnInst hnSpk
      rfl rfl hPrins hBundles hOpks hSends hInstHdr) (fun _ => ofT rfl) fun gHit hgHit =>
      let hg32 := hgHit gHit rfl
      eOptM (Qe := fun _ => True)
        (by dsimp only [E2E.Dsl.StartAndExtSmAux.finishStartSlotE]
            exact eLetOF rfl (eOptM (Qe := fun _ => True)
              (especE2E_extractDrKey32E rfl (by ev_dsimp; exact hKr1)) (fun _ => ofT rfl) fun _ _ =>
            eOptM (Qe := fun _ => True)
              (especE2E_extractSpkSk32E rfl (by ev_dsimp; exact hKr2)) (fun _ => ofT rfl) fun _ _ =>
              eLetE (Qx := fun _ => True) (ePrT (ePrT
                (especE2E_idKeyOfPbytes (eOF rfl (by dsimp only [hdrIkA]; ev_dsimp; exact hg32.1)))
                (especE2E_idKeyOfPbytes (eOF rfl (by dsimp only [bndIkB]; ev_dsimp; exact hg32.2))))
                ofT) fun _ _ => eSomeT (ePrT (ePrT ofT (ePrT ofT (ePrT ofT (ePrT ofT
                  (ePrT ofT (eOptOF rfl (fun _ => ofT rfl) fun _ _ =>
                    eSomeT (especE2E_initFixedSpkGsE _ _ _ rfl rfl))))))) ofT)))
        (fun _ => ofT rfl) fun _ _ => ofT (by of_drv_tac))) (by dynx_arith)

private theorem cspec_localStartHaltedClampedC (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt)
    (qep w n : ℕ) (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P) (hS : SetupFits32 S)
    (b : QueryBudget) (qStart : ℕ) (bm : Bool) {Γ : List (Ty (atomicSig ℓ Pt))}
    (σHE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      (.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt))))
    (sidE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (sidT (ℓ := ℓ) (Pt := Pt) S))
    (ρ : Env Γ) (hqf_σ : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) σHE = true)
    (hwk_σ : exprWork (tightLiftSiteD0 ℓ w MP (hwPos hWin)
      (qcsInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr)).f σHE ρ = 0)
    (hqf_sid : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) sidE = true)
    (hwk_sid : exprWork (tightLiftSiteD0 ℓ w MP (hwPos hWin)
      (qcsInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr)).f sidE ρ = 0)
    (hs : PrefixTrackAInv S ℓ b qStart (σHE.eval ρ)) :
    let qcs := qcsInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr
    let q := (onlineClampedBudget b).q_total
    CSpecA MP hWin qcs (reSampC (sessReSamp ℓ Pt w (hwPos hWin))
        (localStartHaltedClampedC (onlineClampedBudget b) qStart bm σHE sidE))
      ρ Tr (1850000 * q + 24600000000) := by
  intro qcs q
  let b_on := onlineClampedBudget b
  let nInst := min qStart (min q S.N_send_tot)
  let nSpk := min q S.N_spk_tot
  have hnInst : nInst ≤ q := (Nat.min_le_right _ _).trans (Nat.min_le_left _ _)
  have hnSpk : nSpk ≤ q := Nat.min_le_left _ _
  have hSessDr0 : ∀ ie ∈ (σHE.eval ρ).1.2.2.2.2.2.1.2.2.2.2.1,
      DrKeyShort (ℓ := ℓ) (Pt := Pt) ie.2.2.2.2.2.2.2.2.2.2.2.1 ∧
      DrKeyShort (ℓ := ℓ) (Pt := Pt) ie.2.2.2.2.2.2.2.2.2.2.2.2.1 :=
    fun ie hie => ⟨(hs.2.stSess_short ie hie).2.2.2.2.1, (hs.2.stSess_short ie hie).2.2.2.2.2.1⟩
  have hRespDr0 : ∀ re ∈ (σHE.eval ρ).1.2.2.2.2.2.1.2.2.2.2.2.1,
      DrKeyShort (ℓ := ℓ) (Pt := Pt) re.2.2.2.2.2.2.2.1 ∧
      DrKeyShort (ℓ := ℓ) (Pt := Pt) re.2.2.2.2.2.2.2.2.1 :=
    fun re hre => ⟨(hs.2.stResp_short re hre).2.2.2.2.2.1, (hs.2.stResp_short re hre).2.2.2.2.2.2⟩
  dsimp only [localStartHaltedClampedC, reSampC]
  refine WSpec.mono (cspec_bind (Qa := fun p0 => p0 = (σHE.eval ρ, sidE.eval ρ))
    (Q := fun _ => True) (Bc := 0) (Bk := 1850000 * q + 24600000000)
    (cspec_ret (espec_qFree (B := 0) _ ρ (by simp [qFree, hqf_σ, hqf_sid]) rfl
      (by simp [qcs, exprWork, hwk_σ, hwk_sid]))) fun p0 hp0 => ?_) (fun _ _ => trivial) (Nat.zero_add _).le
  subst hp0
  refine WSpec.mono (cspec_bind (Qa := fun _ => True) (Q := fun _ => True)
    (Bc := 0 + (1850000 * q + 2000000000)) (Bk := 22500000000) ?_ fun _ _ => ?_)
    (fun _ _ => trivial) (by dynx_arith)
  · refine cspec_lift1Comp (sessReSamp ℓ Pt w (hwPos hWin))
      (.pair (.fst (.fst (.var .zero))) (.snd (.var .zero)))
      (localStartBodyClampedC (Pt := Pt) b_on qStart bm) _
      (Qa := fun v0 => v0 = ((σHE.eval ρ).1, sidE.eval ρ)) (Q := fun _ => True)
      (Ba := 0) (Bb := 1850000 * q + 2000000000) (espec_opFree _ _ rfl rfl) fun v0 hv0 => ?_
    subst hv0
    change CSpecE2E ℓ w MP hWin qcs (localStartBodyClampedC (Pt := Pt) b_on qStart bm)
      (.cons ((σHE.eval ρ).1, sidE.eval ρ) .nil) Tr (1850000 * q + 2000000000)
    dsimp only [localStartBodyClampedC]
    refine cLe (cCaseOptM (Qe := fun _ => True)
      (especE2E_repr_prepStartSpkE hS nInst q nSpk hnInst hnSpk rfl rfl
        hs.2.mbPrins_short hs.2.mbBundles_short hs.2.mbOpks_short hs.2.insts_hdr_short)
      (fun _ => retOF0) fun _ _ => cspecE2E_bind
        (cspecE2E_pqxdhTestStepC hS q _ _ rfl rfl hs.1.2.2.2.1 hSessDr0 hRespDr0) fun _ ⟨hkr1, hSpkSk1⟩ =>
      cIteOF (by simp only [Computational.Proofs.E2E.Dsl.M3Interfaces.krIsDrKeyRespE, Expr.v0,
          liftE2EExpr, OpFreeExpr, Bool.and_self])
        (fun _ => cspecE2E_bind (cspecE2E_pqxdhRevealSpkStepC hS q _ _ _ rfl rfl rfl hSpkSk1) fun _ hkr2 =>
          cspecE2E_bind (by dsimp only [Computational.Proofs.E2E.Dsl.StartAndExtSm.sampleBv256C]
                            exact cspecE2E_sampBv256) fun _ _ =>
            cspecE2E_bind (by
              dsimp only [Computational.Proofs.E2E.Dsl.StartAndExtSm.finishStartSpkC]
              exact cRet (especE2E_finishStartSpkGenE hWin hLaw hPtW hP hSpqr hS nInst q nSpk
                hnInst hnSpk rfl (by simp only [drvSetStE, liftE2EExpr, OpFreeExpr, Bool.and_self]) rfl
                hs.2.mbPrins_short hs.2.mbBundles_short hs.2.mbOpks_short hs.2.mbSends_short
                hs.2.insts_hdr_short hkr1 hkr2))
              fun _ _ => cRet (ePrT ofT (eCaseOptM (Qe := fun _ => True)
                (especE2E_extractDrKey32E rfl hkr1) (fun _ => ofT rfl) (fun _ _ => ofT rfl))))
        (fun _ => retOF0 (by simp only [drvSetStE, liftE2EExpr, OpFreeExpr, Bool.and_self]))) (by dynx_arith)
  · exact cspec_ret (WSpec.mono (ePrAT (espec_opFree_true _ _ rfl) (ePrAT (espec_opFree_true _ _ rfl)
      (espec_caseOpt_opFree (Q := Tr) (Bn := 0) (Bs := 22500000000) rfl
        (fun _ => espec_opFree_true _ _ rfl) fun _ _ =>
          espec_caseOpt_opFree (Q := Tr) (Bn := 0) (Bs := 22500000000) rfl
            (fun _ => espec_opFree_true _ _ rfl) fun _ _ => by
              dsimp only [snocAtomicE]
              exact WSpec.mono (espec_guardQ_binary (Q₁ := Tr) (Q₂ := Tr) (Q := Tr)
                (fun u v => .appendL (nInst + 1) u v) (fun u v => (u ++ v).take (nInst + 1))
                rfl (fun _ _ _ => rfl) (fun _ _ _ => rfl) (espec_opFree_true _ _ rfl)
                (espec_cons (Q₁ := Tr) (Q₂ := Tr) (Q := Tr)
                  (espec_initKemFailSessionTrackE2EE (.var .zero) _ rfl) (espec_opFree_true _ _ rfl)
                  (fun _ _ _ _ => trivial)) (fun _ _ _ _ => trivial)) (fun _ _ => trivial) (by omega))))
      (fun _ _ => trivial) (by omega))

private theorem cspec_promoteSlotKHaltedC (S : Setup) (ℓ w : ℕ) (MP : ModelPrimArgs ℓ Pt)
    (hWin : RAMWordWindow w) {capS : ℕ} (qcs : PLQCS ℓ MP w (hwPos hWin) capS)
    (qSt : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))}
    (kE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ .nat)
    (idxOptE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (.opt .nat))
    (σE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (drvTy S ℓ Pt))
    (ρ : Env Γ) (hk : OpFreeExpr kE = true := by rfl)
    (hi : OpFreeExpr idxOptE = true := by rfl) (hσ : OpFreeExpr σE = true := by rfl) :
    CSpecA MP hWin qcs (reSampC (sessReSamp ℓ Pt w (hwPos hWin)) (promoteSlotKHaltedC qSt kE idxOptE σE))
      ρ Tr 450000 := by
  dsimp only [promoteSlotKHaltedC]
  refine WSpec.mono (B := 0 + 450000) (Q := fun _ => True) ?_ (fun _ _ => trivial) (by omega)
  refine cspec_lift1Comp (a := .prod .nat (.prod (.opt .nat) (e2eDrvStateTy S ℓ)))
    (sessReSamp ℓ Pt w (hwPos hWin)) (.pair kE (.pair idxOptE σE))
    (promoteSlotKC (e2eSessIf ℓ) qSt (.fst .v0) (.fst (.snd .v0)) (.snd (.snd .v0))) ρ
    (Qa := fun _ => True) (Q := fun _ => True) (Ba := 0) (Bb := 450000)
    (espec_opFree_true _ ρ (by simp only [OpFreeExpr, hk, hi, hσ, Bool.and_self])) fun v0 _ => ?_
  change CSpecE2E (Γ := [.prod .nat (.prod (.opt .nat) (e2eDrvStateTy S ℓ))]) ℓ w MP hWin qcs
    (promoteSlotKC (e2eSessIf ℓ) qSt (.fst .v0) (.fst (.snd .v0)) (.snd (.snd .v0))) (.cons v0 .nil) Tr 450000
  dsimp only [promoteSlotKC, promoteSlotKE]
  refine cRet (eLe (eLetOF rfl (especE2E_ite_opFree rfl
    (eOptOF (opFree_listGetOptE qSt rfl rfl)
      (fun _ => eInrT (ePrT especE2E_defaultPrefixCtxE (ePrT ofT (ofT (by of_drv_tac)))))
      (fun _ _ => ofT (by of_drv_tac))) (ofT rfl))) (by omega))

omit [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt] in
private theorem ctl_bound_of_cost (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt)
    (qep n : ℕ) (b : QueryBudget) (qStart qDR qInst k c : ℕ) (hc : c ≤ 24900000000) :
    1850000 * (onlineClampedBudget b).q_total + c ≤
      22000 * min ((redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT
          b qStart qDR qInst).prefixRed k).handlePre.cost
        ((redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT
          b qStart qDR qInst).prefixRed k).handlePost.cost +
        480 * (sessionIOBound ℓ qep n + 1) := by
  have hLB := redsHalted_prefixRed_handlePre_Post_cost_ge_ki S ℓ MP qep b qStart qDR qInst k
  have hnIO := two_pow_28_le_sessionIOBound ℓ qep n
  bound_solve

/-- **Stage-1 `.ctl` arm `dynX` bound** (`localStartHaltedClampedC ... true` + `promoteSlotKC` +
continue/pause packaging in `prefixHandlePreHalted`). -/
theorem dynX_prefixHandlePre_ctl_le (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt)
    (qep w n : ℕ) (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P) (hS : SetupFits32 S)
    (b : QueryBudget) (qStart qDR qInst k : ℕ)
    (s : (PrefixExecSigmaTy S ℓ Pt).denote) (hs : PrefixTrackAInv S ℓ b qStart s)
    (sid : SessionId S) :
    let qcs := qcsInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr
    let b_on := onlineClampedBudget b
    let nInst := min qStart (min b_on.q_total S.N_send_tot)
    let subs0 := prefixSubprogramsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K
      MP.sp.decT MP.sp.encT qStart
    let Γ_ctl : List (Ty (atomicSig ℓ Pt)) :=
      [sidT S, .sum (keyIndQT S) (sidT S), drvHaltedTy subs0, (e2eTargetGameCodec S ℓ Pt).Q]
    let ρ_ctl : Env Γ_ctl :=
      .cons (sidV sid) (.cons (.inr (sidV sid)) (.cons s (.cons (.inl (.inr (sidV sid))) .nil)))
    let c_ctl : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
        (e2eSessionTargetIface ℓ Pt) Γ_ctl
        (.sum (.prod (e2eTargetGameCodec S ℓ Pt).R (drvHaltedTy subs0))
          (.prod (prefixCtxT (ℓ := ℓ) (Pt := Pt)) (.prod (.opt .nat) (drvHaltedTy subs0)))) :=
      .bind (subs0.localStartHaltedC b_on qStart true .v2 .v0)
        (.bind (subs0.promoteSlotKC nInst (.nat (min k nInst)) (.fst .v0) (.fst (.snd .v0)))
          (.caseSum .v0
            (.ret (.inl (.pair (.inl (.inr (.fst .v0))) (.pair (.snd .v0) (.snd (.snd .v2))))))
            (.ret (.inr (.pair (.fst .v0)
              (.pair (.fst (.snd .v0)) (.pair (.snd (.snd .v0)) (.snd (.snd .v2)))))))))
    dynX (fun g x y => qcs.A (.inl g) x y) (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs)
      (liftC (sessIfaceR ℓ Pt w (hwPos hWin)) (modelE ℓ Pt (SessG ℓ))
        (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _)
        (reSampC (sessReSamp ℓ Pt w (hwPos hWin)) c_ctl)) ρ_ctl ≤
      22000 * min ((redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT
          b qStart qDR qInst).prefixRed k).handlePre.cost
        ((redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT
          b qStart qDR qInst).prefixRed k).handlePost.cost +
        480 * (sessionIOBound ℓ qep n + 1) := by
  intro qcs b_on nInst subs0 Γ_ctl ρ_ctl c_ctl
  refine le_trans ?_ (ctl_bound_of_cost S ℓ MP qep n b qStart qDR qInst k 24900000000 le_rfl)
  suffices hCS : CSpecA MP hWin qcs (reSampC (sessReSamp ℓ Pt w (hwPos hWin)) c_ctl) ρ_ctl
      Tr (1850000 * b_on.q_total + 24900000000) from hCS.2
  dsimp only [c_ctl, subs0, prefixSubprogramsHalted, reSampC]
  exact WSpec.mono (cspec_bind (Q := fun _ => True) (Bc := 1850000 * b_on.q_total + 24600000000) (Bk := 450000)
    (cspec_localStartHaltedClampedC S ℓ MP qep w n hWin hLaw hPtW hP hSpqr hS b qStart true
      .v2 .v0 ρ_ctl rfl rfl rfl rfl hs) fun _ _ =>
      WSpec.mono (cspec_bind (Q := fun _ => True) (Bc := 450000) (Bk := 0)
        (cspec_let_opFree rfl (WSpec.mono (cspec_ite_opFree (Q := fun _ => True) (Bc := 450000) (Bd := 0) rfl
          (fun _ => cspec_promoteSlotKHaltedC S ℓ w MP hWin qcs nInst (.fst .v0) (.fst (.snd .v0)) (.snd (.snd .v0)) _)
          (fun _ => cspec_ret (espec_opFree_true _ _ rfl))) (fun _ _ => trivial) (by omega)))
        fun _ _ => WSpec.mono (cspec_caseSum_opFree (Q := fun _ => True) (Bl := 0) (Br := 0) rfl
          (fun _ _ => cspec_ret (espec_opFree_true _ _ rfl))
          (fun _ _ => cspec_ret (espec_opFree_true _ _ rfl))) (fun _ _ => trivial) (by omega))
        (fun _ _ => trivial) (by omega)) (fun _ _ => trivial) (by omega)

/-- **Stage-2 `.ctl` arm `dynX` bound** (`localStartHaltedClampedC ... false` in
`prefixHandlePostHalted`). -/
theorem dynX_prefixHandlePost_ctl_le (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt)
    (qep w n : ℕ) (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P) (hS : SetupFits32 S)
    (b : QueryBudget) (qStart qDR qInst k : ℕ)
    (s : (PrefixExecSigmaTy S ℓ Pt).denote) (hs : PrefixTrackAInv S ℓ b qStart s)
    (sid : SessionId S) :
    let qcs := qcsInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr
    let b_on := onlineClampedBudget b
    let subs0 := prefixSubprogramsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K
      MP.sp.decT MP.sp.encT qStart
    let Γ_ctl : List (Ty (atomicSig ℓ Pt)) :=
      [sidT S, .sum (keyIndQT S) (sidT S), drvHaltedTy subs0, (e2eTargetGameCodec S ℓ Pt).Q]
    let ρ_ctl : Env Γ_ctl :=
      .cons (sidV sid) (.cons (.inr (sidV sid)) (.cons s (.cons (.inl (.inr (sidV sid))) .nil)))
    let c_ctl : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
        (e2eSessionTargetIface ℓ Pt) Γ_ctl
        (.prod (e2eTargetGameCodec S ℓ Pt).R (drvHaltedTy subs0)) :=
      .bind (subs0.localStartHaltedC b_on qStart false .v2 .v0)
        (.ret (.pair (.inl (.inr (.fst .v0))) (.snd .v0)))
    dynX (fun g x y => qcs.A (.inl g) x y) (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs)
      (liftC (sessIfaceR ℓ Pt w (hwPos hWin)) (modelE ℓ Pt (SessG ℓ))
        (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _)
        (reSampC (sessReSamp ℓ Pt w (hwPos hWin)) c_ctl)) ρ_ctl ≤
      22000 * min ((redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT
          b qStart qDR qInst).prefixRed k).handlePre.cost
        ((redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT
          b qStart qDR qInst).prefixRed k).handlePost.cost +
        480 * (sessionIOBound ℓ qep n + 1) := by
  intro qcs b_on subs0 Γ_ctl ρ_ctl c_ctl
  refine le_trans ?_ (ctl_bound_of_cost S ℓ MP qep n b qStart qDR qInst k 24600000000 (by omega))
  suffices hCS : CSpecA MP hWin qcs (reSampC (sessReSamp ℓ Pt w (hwPos hWin)) c_ctl) ρ_ctl
      Tr (1850000 * b_on.q_total + 24600000000) from hCS.2
  dsimp only [c_ctl, subs0, prefixSubprogramsHalted, reSampC]
  exact WSpec.mono (cspec_bind (Q := fun _ => True) (Bc := 1850000 * b_on.q_total + 24600000000) (Bk := 0)
    (cspec_localStartHaltedClampedC S ℓ MP qep w n hWin hLaw hPtW hP hSpqr hS b qStart false
      .v2 .v0 ρ_ctl rfl rfl rfl rfl hs)
    fun _ _ => cspec_ret (espec_opFree_true _ _ rfl)) (fun _ _ => trivial) (by omega)

end StartCtl

/-! ## §5. Stage-2 External Promoted-Session `extSmStepHaltedC` Bound (`dynX_prefixHandlePost_extSm_le`) -/

section ExtSmBounds

private def smQWireCipherLen {ℓ : ℕ} {Pt : Type} : (smQT (ℓ := ℓ) (Pt := Pt)).denote → ℕ
  | .inr (.inr (.inl (_, c))) => c.length
  | .inr (.inr (.inr (.inl (_, c)))) => c.length
  | _ => 0

section ExtHelpers

variable {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt]
  {S : Setup} {ℓ w : ℕ} {MP : ModelPrimArgs ℓ Pt} {hWin : RAMWordWindow w} {capS : ℕ}
  {qcs : PLQCS ℓ MP w (hwPos hWin) capS}
  {Γ : List (Ty (e2eSig ℓ))} {ρ : Env (liftCtx (Pt := Pt) Γ)}

local notation "EE" => ESpecE2E ℓ w MP hWin qcs
local notation "Ex" => E2EExpr ℓ MP
local notation "LF" => liftE2EExpr (Pt := Pt)
local notation "Tr" => (fun _ => True)

private theorem especE2E_bhE2EDrvInstCleanE (hS : SetupFits32 S) (qSt q : ℕ)
    {σE : Ex Γ (e2eDrvStateTy S ℓ)} {kE : Ex Γ .nat}
    (hσ : OpFreeExpr (LF σE) = true := by rfl) (hk : OpFreeExpr (LF kE) = true := by rfl) :
    EE (bhE2EDrvInstCleanE qSt q σE kE) ρ Tr (20000 * q) := by
  dsimp only [bhE2EDrvInstCleanE]
  refine eLe (eLetOF (by simp only [liftE2EExpr, OpFreeExpr, hσ, hk, Bool.and_self])
    (eOptOF (opFree_listGetOptE qSt rfl rfl) (fun _ => ofT rfl) fun _ _ =>
      eOptOF (opFree_listGetOptE qSt rfl rfl) (fun _ => ofT rfl) fun _ _ =>
        eAndT (ofT (by of_drv_tac)) (by
          dsimp only [respNotRevealedE]
          exact eLetOF rfl (eOptOF rfl (fun _ => ofT rfl) fun _ _ => eOptOF rfl (fun _ => ofT rfl) fun _ _ =>
            especE2E_ite_opFree rfl (ofT rfl) (eNotT (eAnyOF q rfl (Bp := 20000)
              fun _ _ => eLe (eAndT (eFinEq hS.1 ofT) (eFinEq hS.2.1 ofT)) (by omega))))))) (by omega)

private theorem especE2E_bhE2EInstIkACorrE (hS : SetupFits32 S) (q : ℕ)
    {σE : Ex Γ (e2eDrvStateTy S ℓ)} {dE : Ex Γ (e2eModelInstTy S ℓ)}
    (hσ : OpFreeExpr (LF σE) = true := by rfl) (hd : OpFreeExpr (LF dE) = true := by rfl)
    (hPrins : ∀ e ∈ ((LF σE).eval ρ).1.1, e.2.length ≤ 32) :
    EE (bhE2EInstIkACorrE q q σE dE) ρ Tr (20000 * q + 10000) := by
  have hCorr : ∀ {Δ} {σ0 : Env (liftCtx (Pt := Pt) Δ)} {cE : Ex Δ (.list (EFinT S.N_id))},
      OpFreeExpr (LF cE) = true → EE (corrTblE q cE) σ0 Tr (5000 * q) := fun {Δ σ0 cE} hc => by
    refine espec_qFree (B := 5000 * q) _ σ0 (by
      dsimp only [corrTblE, Expr.v1, e2ePureOp, liftE2EExpr, qFree]; rw [qFree_of_opFree _ _ hc]
      have hqf : ∀ {tD tC : Ty (atomicSig ℓ Pt)} (o : (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).Op)
          (ho : (modelRawTbl ℓ Pt (SessG ℓ) MP o).isSome = false) (hd : tD = _) (hc : _ = tC)
          (a : Expr _ (liftCtx (Pt := Pt) (EFinT S.N_id :: .tbl .bool :: Δ)) tD),
          qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) a = true →
          qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) (castExpr hc (.op o (castExpr hd a))) = true := by
        rintro _ _ o ho rfl rfl a ha; dsimp only [castExpr, qFree]; rw [ho, ha]; rfl
      simp only [Bool.true_and, Bool.and_true]
      exact hqf _ rfl (liftE2EOp_dom (Pt := Pt) (.inl (.finVal S.N_id)))
        (liftE2EOp_cod (Pt := Pt) (.inl (.finVal S.N_id))).symm _ rfl) trivial ?_
    dsimp only [corrTblE, liftE2EExpr, exprWork]; rw [exprWork_eq_zero_of_opFree _ _ _ hc, Nat.zero_add]
    refine (foldrX_le_const _ _ 5000 (fun x acc => by
      have hfv := tightPureOpW_finVal_le ℓ Pt w hS.1 x
      have h0 : exprWork (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs).f
          (LF (e2ePureOp (.finVal S.N_id) (Expr.v0 (Γ := .tbl .bool :: Δ))))
          (.cons x (.cons acc σ0) : Env (liftCtx (Pt := Pt) (EFinT S.N_id :: .tbl .bool :: Δ))) ≤ 5000 := by
        change 0 + tightPureOpW ℓ Pt w (.finVal S.N_id) x ≤ 5000; omega
      dsimp only [Expr.v1, liftE2EExpr, exprWork] at h0 ⊢; omega) _ _).trans
      ((Nat.mul_le_mul_right 5000 (List.length_take_le q _)).trans (by omega))
  dsimp only [bhE2EInstIkACorrE]
  exact eLe (eLetOF (by simp only [liftE2EExpr, OpFreeExpr, hσ, hd, Bool.and_self])
    (eLetE (Qx := Tr) (hCorr rfl) fun _ _ =>
      especE2E_orE (eOptOF (by of_drv_tac) (fun _ => ofT rfl) fun _ _ => eTgetT ofT (eFv hS.1 ofT))
        (eAnyOF q rfl (Bp := 10000) fun pe hpe => eLe (eAndT
          (eEq32L (eOF rfl (by ev_dsimp; exact hPrins pe (List.mem_of_mem_take hpe))) ofT)
          (eTgetT ofT (eFv hS.1 ofT))) (by omega)))) (by omega)

private theorem especE2E_hdrEqE {a b : Ex Γ EHdrT}
    (ha : OpFreeExpr (LF a) = true := by rfl) (hb : OpFreeExpr (LF b) = true := by rfl)
    (hShort : HdrShort (ℓ := ℓ) (Pt := Pt) ((LF b).eval ρ)) :
    EE (E2E.Dsl.StartAndExtSmAux.hdrEqE a b) ρ Tr 40000 := by
  dsimp only [E2E.Dsl.StartAndExtSmAux.hdrEqE]
  exact eLe (eLetOF (by simp only [liftE2EExpr, OpFreeExpr, ha, hb, Bool.and_self])
    (eAndT (eAndT
        (eEq32R ofT (eOF rfl (by dsimp only [hdrIkA]; ev_dsimp; exact hShort.1)))
        (eEq32R ofT (eOF rfl (by dsimp only [hdrEkA]; ev_dsimp; exact hShort.2.1))))
      (eAndT (eAndT (eU32Eq ofT) (by
          dsimp only [E2E.Dsl.StartAndExtSmAux.optPu32EqE]
          exact eLetOF rfl (eOptOF rfl (fun _ => eOptOF rfl (fun _ => ofT rfl) (fun _ _ => ofT rfl))
            (fun _ _ => eOptOF rfl (fun _ => ofT rfl) (fun _ _ => eU32Eq ofT)))))
        (eAndT (eU32Eq ofT) (eEq1568R ofT (eOF rfl (by dsimp only [hdrKemCt]; ev_dsimp; exact hShort.2.2))))))) (by omega)

private def FiltPost (sqv : (smQT (ℓ := ℓ) (Pt := Pt)).denote)
    (optSq' : Option (smQT (ℓ := ℓ) (Pt := Pt)).denote) : Prop :=
  ∀ sq' ∈ optSq', sq' = sqv ∨
    (∃ b c', sq' = .inr (.inr (.inl (b, c'))) ∧ c'.length ≤ smQWireCipherLen (ℓ := ℓ) (Pt := Pt) sqv) ∨
    (∃ b c', sq' = .inr (.inr (.inr (.inl (b, c')))) ∧ c'.length ≤ smQWireCipherLen (ℓ := ℓ) (Pt := Pt) sqv)

private theorem especE2E_filterSmQueryE (hS : SetupFits32 S)
    {dE : Ex Γ (e2eModelInstTy S ℓ)} {imE : Ex Γ (e2eInstMetaTy S ℓ)}
    {sqE : Ex Γ CryptoVerification.E2E.Costed.smQT} {sqv : (smQT (ℓ := ℓ) (Pt := Pt)).denote}
    (hd : OpFreeExpr (LF dE) = true) (him : OpFreeExpr (LF imE) = true) (hsq : OpFreeExpr (LF sqE) = true)
    (hsqv : (LF sqE).eval ρ = sqv) (hHdr : HdrShort (ℓ := ℓ) (Pt := Pt) ((LF dE).eval ρ).2.1) :
    EE (filterSmQueryE dE imE sqE) ρ
      (FiltPost (ℓ := ℓ) (Pt := Pt) sqv) (40 * smQWireCipherLen (ℓ := ℓ) (Pt := Pt) sqv + 200000) := by
  let cLen := smQWireCipherLen (ℓ := ℓ) (Pt := Pt) sqv
  have hIsSomeParse : ∀ {Δ} {σ0 : Env (liftCtx (Pt := Pt) Δ)} {cE : Ex Δ (CryptoVerification.E2E.Costed.B 32)},
      OpFreeExpr (LF cE) = true → ((LF cE).eval σ0).length = cLen →
      EE (isSomeE (e2ePureOp .parsePreKeyWire cE)) σ0 Tr (40 * cLen + 66000) := fun hcE hL => by
    dsimp only [isSomeE]
    exact eLe (eCaseOptM (Qe := fun o => ∀ p ∈ o, p.2.2.length ≤ cLen)
      (especE2E_parsePreKeyWire (qcs := qcs) (hWin := hWin) (n := cLen) hcE hL fun _ h => h)
      (fun _ => ofT rfl) (fun _ _ => ofT rfl)) (by omega)
  dsimp only [filterSmQueryE]
  apply eLe
  · apply eLetOF (by simp only [liftE2EExpr, OpFreeExpr, hd, him, hsq, Bool.and_self])
    apply eSumOF rfl (fun _ _ => eOF rfl (fun _ h => by ev_dsimp at h; cases h; exact Or.inl hsqv))
    intro _ h1; apply eSumOF rfl (fun _ _ => eOF rfl (fun _ h => by ev_dsimp at h; cases h; exact Or.inl hsqv))
    intro _ h2; apply eSumOF rfl
    · intro dl hdl; ev_dsimp at h1 h2 hdl
      have hsqEq : sqv = .inr (.inr (.inl dl)) := by rw [← hsqv, h1, h2, hdl]
      have hLen : cLen = dl.2.length := by dsimp only [cLen]; rw [hsqEq]; rfl
      dsimp only [filterDeliverE]
      apply eLetOF rfl; apply especE2E_ite_opFree rfl
      · apply especE2E_ite_opFree rfl
        · apply eOMap (Qe := fun o => ∀ inner ∈ o, inner.length ≤ cLen)
          · apply especE2E_partneredInnerBytes (qcs := qcs) (hWin := hWin) (Ba := 0 + (15000 + (0 + 0))) (n := cLen) _ (fun _ h => h)
            apply ePr (Q₁ := Tr) (Q₂ := fun (x : BitVec 32 × (hdrT (ℓ := ℓ) (Pt := Pt)).denote × Bytes) => x.2.2.length = cLen) (ofT rfl) _ (fun _ _ _ h => h)
            apply ePr (Q₁ := Tr) (Q₂ := fun (x : (hdrT (ℓ := ℓ) (Pt := Pt)).denote × Bytes) => x.2.length = cLen) _ _ (fun _ _ _ h => h)
            · dsimp only [E2E.Dsl.StartAndExtSmAux.bhInitRegIdE]; apply eLe (B' := 15000)
              · exact eOptOF (by simp only [E2E.Dsl.StartAndExtSmAux.bhDrvSessionInitPrinE,
                  E2E.Dsl.StartAndExtSmAux.miSid, eCaseSum, v, Ext.wk, liftE2EExpr, OpFreeExpr, Bool.and_self])
                  (fun _ => eU32Lit 0#32) (fun _ _ => especE2E_u32OfNat (eMono (eFv hS.1 (ofT rfl))
                    (fun _ h => lt_trans h (by norm_num : (2 : ℕ) ^ 32 < 2 ^ 64)) le_rfl))
              · omega
            · apply ePr (Q₁ := Tr) (Q₂ := fun (c : Bytes) => c.length = cLen) (ofT rfl) _ (fun _ _ _ h => h)
              exact eOF rfl (by ev_dsimp; exact hLen.symm)
          · exact fun _ _ h => nomatch h
          · exact fun inner hin => eOF rfl fun _ h => by
              dsimp only [mkDeliverSmQE] at h; ev_dsimp at h; cases h
              exact Or.inr (Or.inl ⟨true, inner, rfl, hin inner rfl⟩)
        · exact eOptM (Qe := fun o => ∀ p ∈ o, p.2.2.length ≤ cLen)
            (especE2E_parsePreKeyWire (qcs := qcs) (hWin := hWin) (n := cLen) rfl
              (by ev_dsimp; exact hLen.symm) fun _ h => h)
            (fun _ => eOF rfl fun _ h => by
              dsimp only [mkDeliverSmQE] at h; ev_dsimp at h; cases h
              exact Or.inr (Or.inl ⟨true, dl.2, rfl, hLen ▸ le_rfl⟩))
            fun parsed hparsed => eIteQ
              (especE2E_hdrEqE rfl rfl (by dsimp only [E2E.Dsl.StartAndExtSmAux.miHdr]; ev_dsimp; exact hHdr))
              (fun _ => eOF rfl fun _ h => by
                dsimp only [mkDeliverSmQE] at h; ev_dsimp at h; cases h
                exact Or.inr (Or.inl ⟨true, parsed.2.2, rfl, hparsed parsed rfl⟩))
              (fun _ => eOF rfl fun _ h => nomatch h)
      · exact eIteQ (hIsSomeParse rfl (by ev_dsimp; exact hLen.symm))
          (fun _ => eOF rfl fun _ h => nomatch h)
          (fun _ => eOF rfl fun _ h => by
            dsimp only [mkDeliverSmQE] at h; ev_dsimp at h; cases h
            exact Or.inr (Or.inl ⟨false, dl.2, rfl, hLen ▸ le_rfl⟩))
    · intro _ h3; apply eSumOF rfl
      · intro ij hij; ev_dsimp at h1 h2 h3 hij
        have hsqEq : sqv = .inr (.inr (.inr (.inl ij))) := by rw [← hsqv, h1, h2, h3, hij]
        have hLen : cLen = ij.2.length := by dsimp only [cLen]; rw [hsqEq]; rfl
        dsimp only [filterInjectE]
        apply eLetOF rfl; apply especE2E_ite_opFree rfl
        · apply especE2E_ite_opFree rfl (eOF rfl fun _ h => nomatch h)
          exact eOptM (Qe := fun o => ∀ p ∈ o, p.2.2.length ≤ cLen)
            (especE2E_parsePreKeyWire (qcs := qcs) (hWin := hWin) (n := cLen) rfl
              (by ev_dsimp; exact hLen.symm) fun _ h => h)
            (fun _ => eOF rfl fun _ h => by
              dsimp only [mkInjectSmQE] at h; ev_dsimp at h; cases h
              exact Or.inr (Or.inr ⟨true, ij.2, rfl, hLen ▸ le_rfl⟩))
            fun parsed hparsed => eIteQ (eAndT
              (especE2E_hdrEqE rfl rfl (by dsimp only [E2E.Dsl.StartAndExtSmAux.miHdr]; ev_dsimp; exact hHdr))
              (eLe (B' := 37) (ePure (Q := Tr) (Bo := 37) .checkShortCiphertext (ofT rfl)
                fun _ _ => ⟨trivial, le_rfl⟩) (by omega)))
              (fun _ => eOF rfl fun _ h => by
                dsimp only [mkInjectSmQE] at h; ev_dsimp at h; cases h
                exact Or.inr (Or.inr ⟨true, parsed.2.2, rfl, hparsed parsed rfl⟩))
              (fun _ => eOF rfl fun _ h => nomatch h)
        · exact eIteQ (hIsSomeParse rfl (by ev_dsimp; exact hLen.symm))
            (fun _ => eOF rfl fun _ h => nomatch h)
            (fun _ => eOF rfl fun _ h => by
              dsimp only [mkInjectSmQE] at h; ev_dsimp at h; cases h
              exact Or.inr (Or.inr ⟨false, ij.2, rfl, hLen ▸ le_rfl⟩))
      · exact fun _ _ => eOF rfl (fun _ h => by ev_dsimp at h; cases h; exact Or.inl hsqv)
  · change _ ≤ 40 * cLen + 200000; dynx_arith

end ExtHelpers

private theorem bh_sm_encode_bounds {S : Setup} {ℓ : ℕ} (i : ℕ) (sq : (SessG ℓ).Domain) (nIO : ℕ)
    (ht : (BitCodec.encode (.inr (i, sq) : (BhG S ℓ).Domain)).length ≤ nIO) :
    (BitCodec.encode sq).length + 1 ≤ nIO ∧
      9 * smQWireCipherLen (ℓ := ℓ) (Pt := Unit) (smQenc sq) ≤ nIO := by
  have hEq : (BitCodec.encode (.inr (i, sq) : (BhG S ℓ).Domain)).length =
      1 + (BitCodec.encode i).length + (BitCodec.encode sq).length := by
    change (true :: (BitCodec.encode i ++ BitCodec.encode sq)).length = _; list_solve
  have hiPos : 1 ≤ (BitCodec.encode i).length := by
    rw [encode_nat_length i]; bound_solve
  refine ⟨by bound_solve, ?_⟩
  rcases sq with (((⟨p, m, r⟩ | ⟨p, m0, m1, r⟩) | ⟨p, c⟩) | ⟨p, c⟩) | p
  · simp [smQenc, smQWireCipherLen]
  · simp [smQenc, smQWireCipherLen]
  · have : (BitCodec.encode (.inl (.inl (.inr (p, c))) : (SessG ℓ).Domain)).length =
        3 + (BitCodec.encode p).length + (9 * c.length + 1) := by
      change ([false, false, true] ++ (BitCodec.encode p ++ BitCodec.encode c)).length = _
      have := encode_bytes_bv8_len c; list_solve
    dsimp only [smQenc, smQWireCipherLen]; bound_solve
  · have : (BitCodec.encode (.inl (.inr (p, c)) : (SessG ℓ).Domain)).length =
        2 + (BitCodec.encode p).length + (9 * c.length + 1) := by
      change ([false, true] ++ (BitCodec.encode p ++ BitCodec.encode c)).length = _
      have := encode_bytes_bv8_len c; list_solve
    dsimp only [smQenc, smQWireCipherLen]; bound_solve
  · simp [smQenc, smQWireCipherLen]

private theorem reSampC_castComp {S₀ : Sig} {O₀ : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} (f : Computational.Proofs.WordRAM.Compile.ReSamp.SampFn I)
    {Δ : List (Ty S₀)} {t₁ t₂ : Ty S₀} (h : t₁ = t₂) (c : Comp O₀ I Δ t₁) :
    reSampC f (castComp h c) = castComp h (reSampC f c) := by cases h; rfl

private theorem cspec_castComp_true {S₀ : Sig} {O₀ : Ops S₀} {ι ι' : Type} {T : OracleSpec ι}
    {T' : OracleSpec ι'} {I : Iface S₀ T} {E : Computational.Proofs.ReductionDsl.OpQuery.TEmbed T T'}
    {tbl : OpQTbl O₀ T'}
    {A : Computational.Proofs.WordRAM.Compile.Interface.AnsPred (withOpQ I E tbl (noStbl I))}
    {W : Computational.Proofs.WordRAM.Compile.DynSites.SiteD O₀ (withOpQ I E tbl (noStbl I))}
    {Δ : List (Ty S₀)} {t₁ t₂ : Ty S₀} (h : t₁ = t₂) (c : Comp O₀ I Δ t₁) (ρ : Env Δ) {B : ℕ}
    (hc : CSpec I E tbl (noStbl I) A W c ρ (fun _ => True) B) :
    CSpec I E tbl (noStbl I) A W (castComp h c) ρ (fun _ => True) B := by cases h; exact hc

private theorem cspecE2E_forwardExtSmC {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [Inhabited Pt]
    (ℓ qep w n : ℕ) (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    {Γ : List (Ty (e2eSig ℓ))} (sq'E : E2EExpr ℓ MP Γ CryptoVerification.E2E.Costed.smQT)
    (ρ : Env (liftCtx (Pt := Pt) Γ)) (hsq' : OpFreeExpr (liftE2EExpr (Pt := Pt) sq'E) = true)
    (sqOrig : (SessG ℓ).Domain) (hSqLen : (BitCodec.encode sqOrig).length + 1 ≤ sessionIOBound ℓ qep n)
    (hOrigOrSub : FiltPost (ℓ := ℓ) (Pt := Pt) (smQenc sqOrig) (some ((liftE2EExpr (Pt := Pt) sq'E).eval ρ))) :
    let qcs := qcsInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr
    let nIO := sessionIOBound ℓ qep n
    let cLen := smQWireCipherLen (ℓ := ℓ) (Pt := Pt) (smQenc sqOrig)
    CSpecE2E ℓ w MP hWin qcs (forwardExtSmC sq'E) ρ (fun _ => True)
      (382 * nIO + max (98 * nIO) (882 * cLen + 1000) + 10 * w + 3000) := by
  intro qcs nIO cLen
  let Bq := 382 * nIO + max (98 * nIO) (882 * cLen + 1000) + 10 * w + 3000
  let encS (gS : _root_.ReductionDsl.E2ESessionTag) (y : ((sessIfaceR ℓ Pt w (hwPos hWin)).dom gS).denote) : ℕ :=
    (BitCodec.encode (⟨.inl (.inr (.inr gS)), y⟩ :
      Σ g' : (prefixLiftIface ℓ Pt MP w (hwPos hWin)).Tag, ((prefixLiftIface ℓ Pt MP w (hwPos hWin)).dom g').denote)).length
  have hP1 : ∀ p : _root_.CryptoGames.Party, (BitCodec.encode p).length = 1 := fun p => by cases p <;> rfl
  have hB2P : ∀ p : _root_.CryptoGames.Party, _root_.ReductionDsl.boolToParty (_root_.ReductionDsl.partyToBool p) = p :=
    fun p => by cases p <;> rfl
  have hArm : ∀ (gS : E2ESessionTag) {Δ : List (Ty (e2eSig ℓ))} {tR : Ty (e2eSig ℓ)}
      (x : (liftTy (Pt := Pt) ((e2eSessIf ℓ).dom gS)).denote) (σ0 : Env (liftCtx (Pt := Pt) Δ))
      (k : Var ((e2eSessIf ℓ).cod gS :: (e2eSessIf ℓ).dom gS :: Δ) ((e2eSessIf ℓ).cod gS) →
        E2EComp ℓ MP ((e2eSessIf ℓ).cod gS :: (e2eSessIf ℓ).dom gS :: Δ) tR)
      (hk : ∀ r, CSpecE2E ℓ w MP hWin qcs (k .zero) (.cons r (.cons x σ0)) (fun _ => True) 0)
      (y : ((sessIfaceR ℓ Pt w (hwPos hWin)).dom (liftSessionTag gS)).denote) (hy : HEq x y)
      (hEncB : 98 * encS (liftSessionTag gS) y ≤ max (98 * nIO) (882 * cLen + 1000)),
      CSpecE2E (Γ := (e2eSessIf ℓ).dom gS :: Δ) ℓ w MP hWin qcs
        (bindV (.query (I := e2eSessIf ℓ) gS (v (Var.zero : Var ((e2eSessIf ℓ).dom gS :: Δ) _))) k)
        (.cons x σ0) (fun _ => True) Bq := by
    intro gS Δ tR x σ0 k hk y hy hEncB
    refine WSpec.mono (cBind (Qa := fun _ => True) (Bc := Bq) (Bk := 0) ?_ fun r _ => hk r)
      (fun _ _ => trivial) (Nat.add_zero Bq).le
    unfold CSpecE2E; dsimp only [v, Ext.wk, liftSessionComp]; rw [reSampC_castComp]
    refine cspec_castComp_true _ _ _ ?_; dsimp only [reSampC, liftE2EExpr, liftVar]
    have hD : liftTy (Pt := Pt) ((e2eSessIf ℓ).dom gS) = (sessIfaceR ℓ Pt w (hwPos hWin)).dom (liftSessionTag gS) := by
      cases gS <;> rfl
    let argE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
        (liftTy (Pt := Pt) ((e2eSessIf ℓ).dom gS) :: liftCtx (Pt := Pt) Δ)
        ((sessIfaceR ℓ Pt w (hwPos hWin)).dom (liftSessionTag gS)) := castExpr hD (.var .zero)
    refine WSpec.mono (B := 0 + Bq) (Q := fun _ => True) (cspec_query (I := sessIfaceR ℓ Pt w (hwPos hWin))
      (liftSessionTag gS) (Qe := fun v => v = argE.eval (.cons x σ0)) (Q := fun _ => True) (Be := 0) (Bq := Bq)
      (espec_qFree (B := 0) _ _ (qFree_castExpr _ _ _) rfl (by
        have hW0 : ∀ {a b : Ty (atomicSig ℓ Pt)} (h : a = b) (e : Expr _ _ a),
            exprWork (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs).f (castExpr h e) (.cons x σ0) =
              exprWork (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs).f e (.cons x σ0) := by rintro _ _ rfl _; rfl
        exact (hW0 hD (.var .zero)).le)) fun v hv => ⟨by
        subst hv
        have hXQ := prefixLiftQueryCode_XQ_sess_tight_le ℓ w (9 * ℓ + 2 ^ 23) nIO Pt MP
          (hwPos hWin) (hwFour hWin) (liftSessionTag gS) (argE.eval (.cons x σ0))
        have hEqL := castExpr_var_zero_arg MP hWin (liftSessionTag gS) hD x σ0 y hy
        dsimp only [tightLiftSiteD0, siteDPureE2E, siteDInlR, siteDInl,
          AutoCompHaltedPrefixDynXCoreBase.siteDInlR, AutoCompHaltedPrefixDynXCoreBase.siteDInl,
          tightSiteD, qcs, nIO, qcsInst, Bq, argE, encS] at hXQ hEncB ⊢; omega,
        fun _ _ => trivial⟩) (fun _ _ => trivial) (Nat.zero_add Bq).le
  have hOS := hOrigOrSub _ rfl; dsimp only [forwardExtSmC]
  refine cLe (B := max Bq (max Bq (max Bq (max Bq Bq)))) ?_ (by simp only [Nat.max_self]; exact le_rfl)
  refine cSumOF hsq' (fun tr htr => hArm .tr tr ρ _ (fun _ => retOF0) tr HEq.rfl (by
    rcases hOS with hEq | ⟨_, _, hEq, _⟩ | ⟨_, _, hEq, _⟩
    · rw [htr] at hEq; rcases sqOrig with (((⟨p0, m0, r0⟩ | _) | _) | _) | _ <;> (dsimp only [smQenc] at hEq; cases hEq)
      have h1 : encS .tr (_root_.ReductionDsl.partyToBool p0, m0, r0) =
          (BitCodec.encode (.inl (.inl (.inl (.inl (p0, m0, r0)))) : (SessG ℓ).Domain)).length + 1 := by
        change (true :: ([false, false, false, false] ++ (BitCodec.encode (_root_.ReductionDsl.boolToParty
          (_root_.ReductionDsl.partyToBool p0)) ++ (BitCodec.encode m0 ++ BitCodec.encode r0)))).length = _
        rw [hB2P p0]; rfl
      dsimp only [liftSessionTag]; rw [h1]; exact (Nat.mul_le_mul_left 98 hSqLen).trans (Nat.le_max_left _ _)
    all_goals (rw [htr] at hEq; nomatch hEq))) fun s1 hs1 =>
    cSumOF rfl (fun ch hch => by
      ev_dsimp at hch; subst hch; refine hArm .ch ch _ _ (fun _ => retOF0) ch HEq.rfl ?_
      rcases hOS with hEq | ⟨_, _, hEq, _⟩ | ⟨_, _, hEq, _⟩
      · rw [hs1] at hEq; rcases sqOrig with (((_ | ⟨p0, m0, m1, r0⟩) | _) | _) | _ <;> (dsimp only [smQenc] at hEq; cases hEq)
        have h1 : encS .ch (_root_.ReductionDsl.partyToBool p0, m0, m1, r0) =
            (BitCodec.encode (.inl (.inl (.inl (.inr (p0, m0, m1, r0)))) : (SessG ℓ).Domain)).length + 1 := by
          change (true :: ([false, false, false, true] ++ (BitCodec.encode (_root_.ReductionDsl.boolToParty
            (_root_.ReductionDsl.partyToBool p0)) ++ (BitCodec.encode m0 ++ (BitCodec.encode m1 ++ BitCodec.encode r0))))).length = _
          rw [hB2P p0]; rfl
        dsimp only [liftSessionTag]; rw [h1]; exact (Nat.mul_le_mul_left 98 hSqLen).trans (Nat.le_max_left _ _)
      all_goals (rw [hs1] at hEq; nomatch hEq)) fun s2 hs2 => by
      ev_dsimp at hs2; subst hs2
      refine cSumOF rfl (fun dl hdl => by
        ev_dsimp at hdl; subst hdl; refine hArm .dl dl _ _ (fun _ => retOF0) dl HEq.rfl ?_
        have hDlC : dl.2.length ≤ cLen := by
          rcases hOS with hEq | ⟨_, _, hEq, hc'⟩ | ⟨_, _, hEq, _⟩
          · rw [hs1] at hEq; rcases sqOrig with (((_ | _) | ⟨_, _⟩) | _) | _ <;> (dsimp only [smQenc] at hEq; cases hEq); exact le_rfl
          · rw [hs1] at hEq; cases hEq; exact hc'
          · rw [hs1] at hEq; nomatch hEq
        have h1 : encS .dl dl = 9 * dl.2.length + 6 := by
          change (true :: ([false, false, true] ++ (BitCodec.encode (_root_.ReductionDsl.boolToParty dl.1) ++ BitCodec.encode dl.2))).length = _
          have := encode_bytes_bv8_len dl.2; have := hP1 (_root_.ReductionDsl.boolToParty dl.1); list_solve
        dsimp only [liftSessionTag]; rw [h1]; omega) fun s3 hs3 => by
        ev_dsimp at hs3; subst hs3
        refine cSumOF rfl (fun ij hij => by
          ev_dsimp at hij; subst hij; refine hArm .ij ij _ _ (fun _ => retOF0) ij HEq.rfl ?_
          have hIjC : ij.2.length ≤ cLen := by
            rcases hOS with hEq | ⟨_, _, hEq, _⟩ | ⟨_, _, hEq, hc'⟩
            · rw [hs1] at hEq; rcases sqOrig with (((_ | _) | _) | ⟨_, _⟩) | _ <;> (dsimp only [smQenc] at hEq; cases hEq); exact le_rfl
            · rw [hs1] at hEq; nomatch hEq
            · rw [hs1] at hEq; cases hEq; exact hc'
          have h1 : encS .ij ij = 9 * ij.2.length + 5 := by
            change (true :: ([false, true] ++ (BitCodec.encode (_root_.ReductionDsl.boolToParty ij.1) ++ BitCodec.encode ij.2))).length = _
            have := encode_bytes_bv8_len ij.2; have := hP1 (_root_.ReductionDsl.boolToParty ij.1); list_solve
          dsimp only [liftSessionTag]; rw [h1]; omega) fun cr hcr => by
          ev_dsimp at hcr; subst hcr; refine hArm .cr cr _ _ (fun _ => retOF0) cr HEq.rfl ?_
          have h1 : encS .cr cr ≤ 10 := by
            change (true :: (true :: BitCodec.encode (_root_.ReductionDsl.boolToParty cr))).length ≤ 10
            have := hP1 (_root_.ReductionDsl.boolToParty cr); list_solve
          dsimp only [liftSessionTag]; omega

/-- **Stage-2 external promoted-session arm `dynX` bound** (`extSmStepHaltedC` + packaging in
`prefixHandlePostHalted`), bounded by `22000 * min Pre.cost Post.cost + 485 * nIO`. -/
theorem dynX_prefixHandlePost_extSm_le {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P) (hS : SetupFits32 S)
    (b : QueryBudget) (qStart qDR qInst k i i_clamped : ℕ)
    (s : (PrefixExecSigmaTy S ℓ Pt).denote) (hs : PrefixTrackAInv S ℓ b qStart s)
    (sq : (SessG ℓ).Domain)
    (ht : (BitCodec.encode (.inr (i, sq) : (BhG S ℓ).Domain)).length ≤ sessionIOBound ℓ qep n) :
    let qcs := qcsInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr
    let b_on := onlineClampedBudget b
    let nInst := min qStart (min b_on.q_total S.N_send_tot)
    let subs0 := prefixSubprogramsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K
      MP.sp.decT MP.sp.encT qStart
    let Γ_sm : List (Ty (atomicSig ℓ Pt)) :=
      [.prod .nat (smQT (ℓ := ℓ) (Pt := Pt)), drvHaltedTy subs0, (e2eTargetGameCodec S ℓ Pt).Q]
    let ρ_sm : Env Γ_sm :=
      .cons (i_clamped, smQenc sq) (.cons s (.cons (.inr (i_clamped, smQenc sq)) .nil))
    let c_ext : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
        (e2eSessionTargetIface ℓ Pt) Γ_sm
        (.prod (e2eTargetGameCodec S ℓ Pt).R (drvHaltedTy subs0)) :=
      .bind (subs0.extSmStepC b_on qStart (.nat (min k nInst)) (.fst .v1) (.snd .v0))
        (.ret (.pair (.inr (.fst .v0)) (.pair (.snd .v0) (.snd .v2))))
    dynX (fun g x y => qcs.A (.inl g) x y) (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs)
      (liftC (sessIfaceR ℓ Pt w (hwPos hWin)) (modelE ℓ Pt (SessG ℓ))
        (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _)
        (reSampC (sessReSamp ℓ Pt w (hwPos hWin)) c_ext)) ρ_sm ≤
      22000 * min ((redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT
          b qStart qDR qInst).prefixRed k).handlePre.cost
        ((redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT
          b qStart qDR qInst).prefixRed k).handlePost.cost +
        485 * sessionIOBound ℓ qep n := by
  intro qcs b_on nInst subs0 Γ_sm ρ_sm c_ext
  let q := b_on.q_total
  let nIO := sessionIOBound ℓ qep n
  let cLen := smQWireCipherLen (ℓ := ℓ) (Pt := Pt) (smQenc sq)
  obtain ⟨hSqLen, hcLen9⟩ := bh_sm_encode_bounds i sq nIO ht
  have hSmEq : smQWireCipherLen (ℓ := ℓ) (Pt := Pt) (smQenc sq) =
      smQWireCipherLen (ℓ := ℓ) (Pt := Unit) (smQenc sq) := by
    rcases sq with (((_ | _) | ⟨_, _⟩) | ⟨_, _⟩) | _ <;> rfl
  rw [← hSmEq] at hcLen9
  have hw2 : w ≤ 192 := hWin.2
  have hnIO_min := two_pow_28_le_sessionIOBound ℓ qep n
  let B_ext := 60000 * q + 40 * cLen + 382 * nIO + max (98 * nIO) (882 * cLen + 1000) + 300000
  suffices hCS : CSpecA MP hWin qcs (reSampC (sessReSamp ℓ Pt w (hwPos hWin)) c_ext) ρ_sm (fun _ => True) B_ext by
    have hLB := redsHalted_prefixRed_handlePre_Post_cost_ge_ki S ℓ MP qep b qStart qDR qInst k
    refine hCS.2.trans ?_
    clear hCS c_ext ρ_sm Γ_sm subs0 qcs hs ht hSmEq hSqLen
    dsimp only [B_ext, q, b_on, nIO, cLen] at hcLen9 ⊢
    omega
  dsimp only [c_ext, subs0, prefixSubprogramsHalted, extSmStepHaltedC, reSampC]
  refine WSpec.mono (cspec_bind (Qa := fun _ => True) (Q := fun _ => True) (Bc := 0 + B_ext) (Bk := 0) ?_
    fun _ _ => cspec_ret (espec_opFree_true _ _ rfl)) (fun _ _ => trivial) (by rw [Nat.zero_add, Nat.add_zero])
  refine cspec_lift1Comp (a := .prod .nat (.prod (e2eDrvStateTy S ℓ) CryptoVerification.E2E.Costed.smQT))
    (sessReSamp ℓ Pt w (hwPos hWin)) (.pair (.nat (min k nInst)) (.pair (.fst .v1) (.snd .v0)))
    (extSmStepC nInst q q (.fst .v0) (.fst (.snd .v0)) (.snd (.snd .v0))) ρ_sm
    (Qa := fun v0 => v0 = (min k nInst, (s.1, smQenc sq))) (Q := fun _ => True)
    (Ba := 0) (Bb := B_ext) (espec_opFree _ ρ_sm rfl rfl) fun v0 hv0 => ?_
  subst hv0
  change CSpecE2E (Γ := [.prod .nat (.prod (e2eDrvStateTy S ℓ) CryptoVerification.E2E.Costed.smQT)])
    ℓ w MP hWin qcs (extSmStepC nInst q q (.fst .v0) (.fst (.snd .v0)) (.snd (.snd .v0)))
    (.cons (min k nInst, (s.1, smQenc sq)) .nil) (fun _ => True) B_ext
  dsimp only [extSmStepC]
  apply cLe
  · exact cspecE2E_letV_opFree rfl (cspecE2E_ite_max
      (eNotT (especE2E_bhE2EDrvInstCleanE hS nInst q rfl rfl)) (fun _ => retOF0) fun _ =>
        cOptOF (opFree_listGetOptE nInst rfl rfl) (fun _ => retOF0) fun d0 hd0 =>
        let hdHdr : HdrShort (ℓ := ℓ) (Pt := Pt) d0.2.1 :=
          hs.2.insts_hdr_short d0 (eval_listGetOptE_mem nInst _ _ hd0)
        cOptOF (opFree_listGetOptE nInst rfl rfl) (fun _ => retOF0) fun _ _ =>
          cspecE2E_ite_max (eAndT (ofT (by of_drv_tac))
              (especE2E_bhE2EInstIkACorrE hS q rfl rfl hs.2.mbPrins_short))
            (fun _ => retOF0 (by of_drv_tac))
            fun _ => cOptM (Qe := FiltPost (ℓ := ℓ) (Pt := Pt) (smQenc sq))
              (especE2E_filterSmQueryE hS rfl rfl rfl (by ev_dsimp; rfl) (by ev_dsimp; exact hdHdr)) (fun _ => retOF0) fun sq' hsq' =>
                cBind (Qa := fun _ => True)
                  (cspecE2E_forwardExtSmC ℓ qep w n MP hWin hLaw hPtW hP hSpqr (.var .zero) _ rfl
                    sq hSqLen (fun x hx => by cases hx; exact hsq' sq' rfl)) fun _ _ =>
                  cRet (ePrT ofT (by
                    dsimp only [E2E.Dsl.StartAndExtSmAux.drvSetInstMetaE, E2E.Dsl.StartAndExtSmAux.listSetE]
                    exact eLetE (Qx := fun _ => True) (ePrT ofT (eLetE (Qx := fun _ => True)
                      (ePrT ofT (ePrT ofT (ePrT (especE2E_ite_opFree (by of_drv_tac)
                        (ePrT ofT (ePrT (especE2E_bhE2EInstIkACorrE hS q rfl rfl hs.2.mbPrins_short) ofT))
                        (ofT rfl)) ofT))) (fun _ _ => ofT rfl))) (fun _ _ => ofT rfl))))
  · have hnInst : nInst ≤ q := (min_le_right _ _).trans (min_le_left _ _)
    dsimp only [B_ext, nIO, cLen]
    generalize sessionIOBound ℓ qep n = N0
    generalize smQWireCipherLen (ℓ := ℓ) (Pt := Pt) (smQenc sq) = C0
    clear hnIO_min hSqLen hcLen9 hSmEq c_ext ρ_sm Γ_sm subs0 qcs hs ht
    simp only [Nat.zero_add, Nat.add_zero, Nat.zero_max, Nat.max_zero]
    omega

end ExtSmBounds

end Computational.Proofs.WordRAM.Form1.Composition.CompRegimeDynXKiStart
