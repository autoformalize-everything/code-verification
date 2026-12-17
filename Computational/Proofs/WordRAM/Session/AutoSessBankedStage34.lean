/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.MainSecurity.OracleWordRAM
public import Computational.Specifications.MainSecurity.RAMCore
public import Computational.Proofs.IntermediateSpecs.Session.NativeCodecs
public import Computational.Proofs.ReductionDsl.OpQuery -- proof-setup: allow-public-import TEmbed and WireBij appear in exported signatures
public import Computational.Proofs.ReductionDsl.OpQuerySess -- proof-setup: allow-public-import sessTblL appears in exported wFig8Prim/wFig8Game defs
public import Computational.Proofs.WordRAM.Compile.CompileCodec -- proof-setup: allow-public-import CodecCode appears in exported signatures
public import Computational.Proofs.WordRAM.Compile.CompileRed -- proof-setup: allow-public-import PhaseCode and phaseProg appear in exported signatures
public import Computational.Proofs.WordRAM.Compile.CompileSim -- proof-setup: allow-public-import AllGameQueries, DesSerOKG, RedHolesRB, and compileRedB appear in exported signatures
public import Computational.Proofs.WordRAM.Compile.ExtAssembleC -- proof-setup: allow-public-import QueryCode appears in exported signatures
public import Computational.Proofs.WordRAM.Compile.InlineOps -- proof-setup: allow-public-import InlineTbl appears in exported compileDynOuterSessRed_r_tStepK signature
public import Computational.Proofs.WordRAM.Compile.Interface -- proof-setup: allow-public-import AnsPred, gsupp, numRegs, wireEval, and wireSpec appear in exported signatures
public import Computational.Proofs.WordRAM.Compile.Phase -- proof-setup: allow-public-import InvN appears in exported clamped_sess_hQOutSem_of_desSer signature
public import Computational.Proofs.WordRAM.Compile.ReSamp -- proof-setup: allow-public-import SampFn, reSampI, and reSampR appear in exported signatures
public import Computational.Proofs.WordRAM.Compile.Simulation -- proof-setup: allow-public-import Coup and wireRed appear in exported signatures
public import Computational.Proofs.WordRAM.Compile.Spec -- proof-setup: allow-public-import compFitsW appears in exported clamped_sess_hQOutSem_of_desSer signature
public import Computational.Proofs.WordRAM.Compile.Transducer -- proof-setup: allow-public-import mkTransducer appears in exported transport_transducer_progs signature
public import Computational.Proofs.WordRAM.Form1.RestrictSupport -- proof-setup: allow-public-import implWhere and specWhere appear in exported signatures
public import Computational.Proofs.WordRAM.Link.BankedChainStages -- proof-setup: allow-public-import stageQBufOKWhere appears in exported signatures
public import Computational.Proofs.WordRAM.Link.BankedChainStep -- proof-setup: allow-public-import PassAInMode appears in exported SessAdv1Spec signatures
public import Computational.Proofs.WordRAM.Link.TransducerCompose -- proof-setup: allow-public-import simPrimAdv appears in exported signatures
public import Computational.Proofs.WordRAM.Native.PqLay -- proof-setup: allow-public-import aEnc appears in exported signatures
public import Computational.Proofs.WordRAM.Session.BankedSessionCanonQ -- proof-setup: allow-public-import dfAnsA₀_opCap, dfClampFn, fig8AnsA₀_opCap, fig8ClampFn, fsAnsA₀_opCap, fsClampFn, and isNonChalTag appear in exported signatures
public import Computational.Proofs.WordRAM.Session.BankedSessionPhaseQ -- proof-setup: allow-public-import GenClampOKC, NoChalInLoops, clampImplWhere, and wtStageExtra appear in exported signatures
public import Computational.Proofs.WordRAM.Session.BankedSessionSpecs -- proof-setup: allow-public-import AllGameQueriesWhere, SessAdv1Spec, and sessAllPrimCap appear in exported signatures
public import Computational.Proofs.WordRAM.Session.DynIdBase -- proof-setup: allow-public-import defaultIdKey and dynInTy appear in exported signatures
public import Computational.Proofs.WordRAM.Session.DynIdsTransducers -- proof-setup: allow-public-import compileDynOuterSessRed appears in exported signatures
public import Computational.Proofs.WordRAM.Session.Fig8Compile -- proof-setup: allow-public-import fig8ToSessOps, liftSessBaseRed, ptStbl, reSampEC, sessBaseIface, sessReSampFn, sessReSampWireBij, and withAtomicSmp appear in exported signatures
public import Computational.Proofs.WordRAM.Session.Fig8DynNoChalLoops -- proof-setup: allow-public-import LoopQueriesIn and RedLoopQueriesIn appear in exported signatures
public import Computational.Proofs.WordRAM.Session.Fig8ExtCode -- proof-setup: allow-public-import reSampQC, sessBaseExtCodeC, sessFlatTag, and sessPureExtCode appear in exported signatures
public import Computational.Proofs.WordRAM.Session.Fig8LiftCostsClamped -- proof-setup: allow-public-import wOpSamp appears in exported wFig8Prim def
public import Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs -- proof-setup: allow-public-import fig8SmRTSer appears in exported fig8SmRTSer_bits_arm0_eq signature
public import Computational.Proofs.WordRAM.Session.LiftCompile -- proof-setup: allow-public-import wireBridgeT appears in exported signatures
public import Computational.Proofs.WordRAM.Session.LiftCompileSessPt -- proof-setup: allow-public-import wBaseQ appears in exported wFig8Game def
public import Computational.Proofs.WordRAM.Session.LinkInst -- proof-setup: allow-public-import pos_of_ramWordWindow appears in exported signatures
public import Computational.Proofs.WordRAM.Session.SessOpAnsCap -- proof-setup: allow-public-import dfChalAnsA_opCap, fig8ChalAnsA_opCap, fsChalAnsA_opCap, mkSessQueryCodeOfChal_opCap, sessAnsPred_opCap, sessOpAnsCap, and sessOpOfBaseTag appear in exported signatures
public import Computational.Proofs.WordRAM.Session.SpkExtCode -- proof-setup: allow-public-import nativeRC appears in exported signatures
public import Computational.Proofs.WordRAM.Session.WireTransport -- proof-setup: allow-public-import WireIso appears in exported signatures
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.CanonQueries
import Computational.Proofs.WordRAM.Compile.Compose
import Computational.Proofs.WordRAM.Compile.ExprCompile
import Computational.Proofs.WordRAM.Compile.PhaseSim
import Computational.Proofs.WordRAM.Form1.ModelRunSim
import Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe
import Computational.Proofs.WordRAM.Link.NativeRelocCap
import Computational.Proofs.WordRAM.Native.DesComb
import Computational.Proofs.WordRAM.Native.Layout
import Computational.Proofs.WordRAM.Native.SessAnsBridge
import Computational.Proofs.WordRAM.Native.SessLay
import Computational.Proofs.WordRAM.Native.SessLayPt
import Computational.Proofs.WordRAM.Native.SessQuerySer
import Computational.Proofs.WordRAM.RamLib.Spec
import Computational.Proofs.WordRAM.Session.AutoSessBankedCore
import Computational.Proofs.WordRAM.Session.Fig8ChallCodecs
import Computational.Proofs.WordRAM.Session.Fig8TightCodecs
import Computational.Proofs.WordRAM.Session.Fig8WireBij
import Computational.Proofs.WordRAM.Session.LiftCompileJ
import Computational.Proofs.WordRAM.Session.LinkSlices
import Computational.Proofs.WordRAM.Session.OuterDFChalAt
import Computational.Proofs.WordRAM.Session.SessionTouchedSlices34Fig8
import Computational.Proofs.WordRAM.Session.WireBijIso

/-!
# Shared Stage 3/4 (`Fig8`, `OuterDF`, `OuterSess`) Combinators & `hQOutSem` Engine (`AutoSessBankedStage34`)

**Not trusted.** Shard-internal reusable library consolidating Stage 3/4 proof infrastructure:
tag weights, query-domain guards, transducer transports, clamped `A₀ → A ∘ clamp` bridges,
and the polymorphic unclamped & clamped `hQOutSem` coupling engine.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (Fig8DFG Fig8G FsG SessG SessPrimArgs advWire gameOf)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open _root_.MainSecurity (BitCodec Fits GameWireCodec OracleRAMTransducer OracleRangeCodec
  RAMCfg RAMMacros RAMProgram RAMSnapshot RAMWordWindow ShortAnsAt TransducerWireSpec WireCodec
  ansBudgetSum evalRAMPhase ramProgramBits ramRunPhase restrictAnsAt runRAMHandleLoop specAnsAt
  stepFuel)
open _root_.MainSecurity.RAMBound (unifBridge)
open _root_.ReductionDsl (AtomicBaseUnif BV256 Comp CostedReduction Env FSAEADTag GameCodec Iface
  Ops PK PlainT PtT SMTag SMTagDF Sig Ty atomicFig8Ops atomicPureOps atomicSessionOps atomicSig
  ckaStOfV ckaStT e2eSessionCodec fig8CtOfV fig8CtT fig8SmIface fig8SmIfaceDF fig8StOfV fig8StT
  fsRecvStOfV fsRecvStT fsSendStOfV fsSendStT fsaeadHeaderIface lctOfV lctT lpubOfV lpubT smRrDec
  smRrT)
open SessionPrim (SessOp SessPrimQuery sessPrimSpec)

namespace Computational.Proofs.WordRAM.Session.AutoSessBankedStage34

open Computational.Proofs.ReductionDsl.OpQuery (TEmbed WireBij simulateQ_liftRed_eval)
open Computational.Proofs.ReductionDsl.OpQuerySess (sessTblL)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (shortAnsAt_sum_inl_iff
  shortAnsAt_sum_inr_iff)
open Computational.Proofs.WordRAM.Compile.CanonQueries (wireQDom_of_compQFit)
open Computational.Proofs.WordRAM.Compile.CompileCodec (CodecCode)
open Computational.Proofs.WordRAM.Compile.CompileRed (PhaseCode phaseFuel phaseProg)
open Computational.Proofs.WordRAM.Compile.CompileSim (AllGameQueries AnswersInQ DesSerOKG
  GuardedQueriesWithin RedHolesRB answersInQ_comp_wireBridge compQFit compileRedB
  compileRedB_eval_eqR_q simulateQ_ansGuard_run_q)
open Computational.Proofs.WordRAM.Compile.Compose (FramePre.mono_head)
open Computational.Proofs.WordRAM.Compile.ExprCompile (Gen)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineTbl)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred FrameDiscipline ValFitsW ansGuard
  gsupp guardRun numRegs wireBridge wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.Phase (InvN fits_mono)
open Computational.Proofs.WordRAM.Compile.PhaseSim (coup_of_joint haltOut haltSnap ramLoad_pc)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn queries_reSampC reSampC reSampI reSampR)
open Computational.Proofs.WordRAM.Compile.Simulation (Coup optionT_lift_inj runRAMHandleLoop_inl
  runRAMHandleLoop_inr simulateQ_wireRedR stepFuel_nil_of wireHandlerImpl wireRed wireRedR)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Compile.Transducer (mkTransducer)
open Computational.Proofs.WordRAM.Form1.ModelRunSim (wQ)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe (answersInQ_implWhere
  shortAnsAt_wireIso_iff wireQueriesWithin_map_iff)
open Computational.Proofs.WordRAM.Form1.RestrictSupport (implWhere specWhere)
open Computational.Proofs.WordRAM.Link.BankedChainStages (stageQBufOKWhere)
open Computational.Proofs.WordRAM.Link.BankedChainStep (PassAInMode)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (isQueryBoundP_mono_nat)
open Computational.Proofs.WordRAM.Link.TransducerCompose (simPrimAdv)
open Computational.Proofs.WordRAM.Native.DesComb (layEnc_prod)
open Computational.Proofs.WordRAM.Native.Layout (Lay layEnc layEncList)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (adm_noTbl fsaeadHeaderCod_adm grpCod_adm
  sLay_ckaSt_layEnc sLay_fig8Ct_layEnc sLay_fsRecvSt_layEnc sLay_fsRr_layEnc sLay_fsSendSt_layEnc
  sLay_lct_layEnc sLay_lpub_layEnc sLay_opt_map_layEnc sLay_smRr_layEnc spqrCod_adm symCod_adm)
open Computational.Proofs.WordRAM.Native.SessLay (sLay sLay_layEnc)
open Computational.Proofs.WordRAM.Native.SessLayPt (ptBitsOf_spec sLayPt sLayPt_layEnc_eq_sLay)
open Computational.Proofs.WordRAM.Native.SessQuerySer (curveOpDomSer_bits encode_boolToParty
  grpOpDomSer_bits ptDecDomSer_bits ptEncDomSer_bits regQ_ge13 samplePtDomSer_bits
  spqrFlatOpDomSer_bits spqrOpFlat symOpDomSer_bits)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt BlockSpec)
open Computational.Proofs.WordRAM.Session.AutoSessBankedCore (compQFit_true getD_mem_or_none
  layEncList_take_le layEnc_sLayPt_list layEnc_sLayPt_prod layEnc_sLayPt_some layEnc_sLay_none
  layEnc_sLay_prod layEnc_sLay_some ramPhaseHaltsStepAt_mono_post range_map_getD_self
  sLay_list_map_layEnc wtStageExtra_1024_le_ser_des)
open Computational.Proofs.WordRAM.Session.BankedSessionCanonQ (dfAnsA₀_eq_on_nonChal dfAnsA₀_opCap
  dfClampFn dfClampFn_eq_on_nonChal fig8AnsA₀_eq_on_nonChal fig8AnsA₀_opCap fig8ClampFn
  fig8ClampFn_eq_on_nonChal fsAnsA₀_eq_on_nonChal fsAnsA₀_opCap fsClampFn fsClampFn_eq_on_nonChal
  isNonChalTag)
open Computational.Proofs.WordRAM.Session.BankedSessionPhaseQ (GenClampOKC NoChalInLoops
  clampImplWhere clampWire guardedQueriesWithin_clampWire_of_wireQDom phase3_sim_eq
  simulateQ_implWhere_clampWire_eq wtStageExtra wtStageGame wtStagePrim)
open Computational.Proofs.WordRAM.Session.BankedSessionSpecs (AllGameQueriesWhere SessAdv1Spec
  isQueryBoundP_bind_add sessAllPrimCap)
open Computational.Proofs.WordRAM.Session.DynIdBase (defaultIdKey dynInTy)
open Computational.Proofs.WordRAM.Session.DynIdsTransducers (compileDynOuterSessRed)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (clampCr clampCrRaw clampNat
  fig8ChalAnsA_at fig8Cod_adm_ne_cr fig8CrRawT fig8CrRawT_adm fig8DFCod_adm_ne_cr fsChalAnsA_at
  layEnc_clampNat_length_le natLeavesLt_clampNat ofCrRaw ofCrRawSt toCrRaw valFitsW_clampNat)
open Computational.Proofs.WordRAM.Session.Fig8Compile (ansOK_sessPt_simAdv
  coinPathSub_simAdv_reSampR dropSamplePtC dropSamplePtC_queries fig8ToSessOps fig8ToSessOps_eval
  inlOpsC liftSessBaseRed liftSessBaseRed_eval ptStbl reSampEC sessBaseIface sessBaseWireBij
  sessPtWireBij sessReSampFn sessReSampWireBij sessReSamp_bridgeCompat withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8DynNoChalLoops (LoopQueriesIn RedLoopQueriesIn)
open Computational.Proofs.WordRAM.Session.Fig8ExtCode (mkSessQueryCodeOfChal primAddAnsBits
  reSampQC sessBaseExtCodeC sessFlatTag sessPureExtCode sessWireAnsA)
open Computational.Proofs.WordRAM.Session.Fig8LiftCostsClamped (wOpSamp)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs (fig8SmRTSer)
open Computational.Proofs.WordRAM.Session.Fig8TightCodecs (mkSessQueryCodeOfChal_cap)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (fig8AnsFwd fig8DFAnsFwd fig8DFToQ fig8ToQ
  fsHdrAnsFwd fsHdrToQ)
open Computational.Proofs.WordRAM.Session.LiftCompile (wireBridgeT wireBridgeT_toQueryImpl)
open Computational.Proofs.WordRAM.Session.LiftCompileJ (compileJ_eval_wire)
open Computational.Proofs.WordRAM.Session.LiftCompileSessPt (liftC_queries_wBaseQ_eq wBaseQ)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (NatLeavesLt)
open Computational.Proofs.WordRAM.Session.OuterDFChalAt (dfChalAnsA_at)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (dfChalAnsA_opCap fig8ChalAnsA_opCap
  fsChalAnsA_opCap mkSessQueryCodeOfChal_opCap sessAnsPred_opCap sessOpAnsCap sessOpOfBaseTag
  sessPrimImpl_ans_bits_le_opCap)
open Computational.Proofs.WordRAM.Session.SessionTouchedSlices34Fig8 (shortAnsAt_le_sessWireAnsA)
open Computational.Proofs.WordRAM.Session.SpkExtCode (nativeRC)
open Computational.Proofs.WordRAM.Session.WireBijIso (WireIso.ofBij)
open Computational.Proofs.WordRAM.Session.WireTransport (WireIso evalKernel_transport)

/-! ## §1. Tag Weights, Query Guards, Transducer Transports, & `SessAdv1Spec` Combinators -/

@[expose] def wFig8Prim {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} (W : OracleSpec ιW) (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) :
    (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).Tag → ℕ :=
  wOpSamp (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
    (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)

@[expose] def wFig8Game {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} (W : OracleSpec ιW) (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) :
    (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).Tag → ℕ :=
  wBaseQ (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
    (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) (fun _ => 1)

@[expose] def sessChalQDomWhere {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I) (n_out : ℕ)
    (qPredOut : W.Domain → Prop) :
    ∀ g : (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).Tag,
      ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).dom g).denote → Prop
  | .inr (.inr g₀), x => (BitCodec.encode (hI.toQ g₀ x)).length ≤ n_out ∧ qPredOut (hI.toQ g₀ x)
  | _, _ => True

theorem stageQBufOKWhere_of_sessChalQDomWhere {ℓ w n_out : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hw0 : 0 < w)
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I) (qPredOut : W.Domain → Prop) :
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let J_re := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f
    let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI
    letI := BR.domCodec
    ∀ (g : J_re.Tag) (x : (J_re.dom g).denote),
      sessChalQDomWhere (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) hI n_out qPredOut g x →
      stageQBufOKWhere (sessPrimSpec ℓ Pt) W n_out qPredOut
        (BitCodec.encode (⟨g, x⟩ : (wireSpec J_re).Domain)).length
        (BitCodec.encode (⟨g, x⟩ : (wireSpec J_re).Domain)) := by
  intro f J_re BR; let _ := BR.domCodec; intro g x hQ
  have hAux : ∀ (q : (sessPrimSpec ℓ Pt + W).Domain),
      (match q with | .inl _ => True | .inr gq => (BitCodec.encode gq).length ≤ n_out ∧ qPredOut gq) →
      stageQBufOKWhere (sessPrimSpec ℓ Pt) W n_out qPredOut
        (BitCodec.encode (α := (sessPrimSpec ℓ Pt + W).Domain) q).length
        (BitCodec.encode (α := (sessPrimSpec ℓ Pt + W).Domain) q)
    | .inl pq, _ => ⟨pq, rfl⟩
    | .inr gq, ⟨hlen, hp⟩ => ⟨Nat.succ_le_succ hlen, gq, hp, rfl⟩
  refine hAux (BR.toQ g x) ?_
  rcases g with ⟨(((p | (⟨⟩ | _)) | _) | (⟨⟩ | (_ | _))) | _, ho⟩ | (⟨_ | _ | (_ | _ | _ | _), hs⟩ | _) <;>
    first | (solve | cases ho) | (solve | cases hs) | trivial

theorem wtStage_toQ_le {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (hw0 : 0 < w)
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I) :
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let J_re := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f
    let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI
    letI := BR.domCodec; letI := BR.pairCodec; let e := WireIso.ofBij BR
    (∀ (g : J_re.Tag) x, wtStagePrim (e.toQ ⟨g, x⟩) ≤ wFig8Prim W C K Dh encPt encT decT lam I g) ∧
    (∀ (g : J_re.Tag) x, wtStageGame (e.toQ ⟨g, x⟩) ≤ wFig8Game W C K Dh encPt encT decT lam I g) ∧
    (∀ g : J_re.Tag, 1 ≤ wFig8Prim W C K Dh encPt encT decT lam I g + wFig8Game W C K Dh encPt encT decT lam I g) := by
  intro f J_re BR e; refine ⟨?_, ?_, fun g => by rcases g with _ | (_ | _) <;> simp [wFig8Prim, wFig8Game, wOpSamp, wBaseQ]⟩ <;>
    (rintro (⟨(((p | (⟨⟩ | _)) | _) | (⟨⟩ | (_ | _))) | _, ho⟩ | (⟨_ | _ | (_ | _ | _ | _), hs⟩ | _)) _ <;>
      first | (solve | cases ho) | (solve | cases hs) | exact le_rfl)

theorem noChalInLoops_of_loopQueriesIn {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {U_eq : I.Tag → Prop} :
    ∀ {Γ : List (Ty S)} {t : Ty S} {cm : Comp O I Γ t}, LoopQueriesIn U_eq cm → NoChalInLoops U_eq cm
  | _, _, .ret _, _ | _, _, .sample _ _, _ | _, _, .query _ _, _ => trivial
  | _, _, .bind _ _, h | _, _, .ite _ _ _, h | _, _, .caseOpt _ _ _, h | _, _, .caseSum _ _ _, h =>
      ⟨noChalInLoops_of_loopQueriesIn h.1, noChalInLoops_of_loopQueriesIn h.2⟩
  | _, _, .iter _ _ _, h | _, _, .findM _ _ _, h | _, _, .anyM _ _ _, h | _, _, .mapM _ _ _, h
  | _, _, .consumeFirstM _ _ _ _, h | _, _, .foldM _ _ _ _, h => h

theorem redLoopQueriesIn_isNonChalTag {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I_chal : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    {f : SampFn (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I_chal)}
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G} {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    {R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I_chal) f) G Cd rIn aIn aOut out}
    {P : (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I_chal) f).Tag → Prop}
    (hP : ∀ g, P g → isNonChalTag g)
    (h : RedLoopQueriesIn (I := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I_chal) f) P R) :
    RedLoopQueriesIn isNonChalTag R := RedLoopQueriesIn.mono hP R h

theorem transport_transducer_phases
    (P : (r : ℕ) → RAMProgram r → ℕ → RAMProgram r → ℕ → RAMProgram r → ℕ → Prop)
    {T₁ T₂ : OracleRAMTransducer} (hr : T₁.r = T₂.r) (hiP : HEq T₁.initP T₂.initP)
    (hsP : HEq T₁.handleP T₂.handleP) (hfP : HEq T₁.finishP T₂.finishP)
    (htI : T₁.tInit = T₂.tInit) (htF : T₁.tFin = T₂.tFin)
    (h : P T₁.r T₁.initP T₁.tInit T₁.handleP T₁.tStep T₁.finishP T₁.tFin) :
    P T₂.r T₂.initP T₂.tInit T₂.handleP T₁.tStep T₂.finishP T₂.tFin := by
  rcases T₁ with ⟨_, _, _, _, _, _, _, _⟩; rcases T₂ with ⟨_, _, _, _, _, _, _, _⟩
  dsimp only at hr hiP hsP hfP htI htF h ⊢
  subst hr; cases hiP; cases hsP; cases hfP; subst htI; subst htF; exact h

theorem transport_transducer_progs (P : (r : ℕ) → RAMProgram r → RAMProgram r → RAMProgram r → Prop)
    {T₁ T₂ : OracleRAMTransducer} {iP hP fP : RAMProgram numRegs} {ti₁ ts₁ tf₁ ti₂ ts₂ tf₂ : ℕ}
    (h₁ : T₁ = mkTransducer iP hP fP ti₁ ts₁ tf₁) (h₂ : T₂ = mkTransducer iP hP fP ti₂ ts₂ tf₂)
    (h : P T₁.r T₁.initP T₁.handleP T₁.finishP) : P T₂.r T₂.initP T₂.handleP T₂.finishP := by
  rcases T₁ with ⟨_, _, _, _, _, _, _, _⟩; rcases T₂ with ⟨_, _, _, _, _, _, _, _⟩
  dsimp only [mkTransducer] at h₁ h₂; cases h₁; cases h₂; exact h

private theorem inlOpsC_queries_local {S : Sig} {O₁ O₂ : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (wQ : I.Tag → ℕ) (wS : I.smp.Samp → ℕ) {Γ : List (Ty S)} {t : Ty S} (c : Comp O₁ I Γ t) :
    (inlOpsC (O₂ := O₂) c).queries wQ wS = c.queries wQ wS := by
  induction c <;> simp only [inlOpsC, Comp.queries, *]

theorem reSamp_liftFig8_phase_queries_wGame {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hw0 : 0 < w)
    {ιW : Type} {W : OracleSpec ιW} {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {κ : Type} {G : OracleSpec κ}
    {Cd : GameCodec (atomicSig ℓ Pt) G} {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) G Cd rIn aIn aOut out) :
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I (fig8ToSessOps K decT R₀))
    let wG := wFig8Game W C K Dh encPt encT decT lam I
    Comp.queries (I := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f) wG (fun _ => 0) R_re.init = R₀.init.queries (fun _ => 1) (fun _ => 0) ∧
    Comp.queries (I := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f) wG (fun _ => 0) R_re.handle = R₀.handle.queries (fun _ => 1) (fun _ => 0) ∧
    Comp.queries (I := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f) wG (fun _ => 0) R_re.finish = R₀.finish.queries (fun _ => 1) (fun _ => 0) := by
  intro f R_re wG
  let J := Computational.Proofs.WordRAM.Session.Fig8Compile.sessPtIface ℓ Pt W C K Dh encPt encT decT lam I
  have key : ∀ {Γ t} (c : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) Γ t) (h : _),
      Comp.queries (I := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f) wG (fun _ => 0)
        (reSampC f (dropSamplePtC (J := J) (Computational.Proofs.ReductionDsl.OpQuery.liftC (withAtomicSmp I)
          (TEmbed.mid (sessPrimSpec ℓ Pt) W) (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
          (inlOpsC (inlOpsC c))) h)) = c.queries (fun _ => 1) (fun _ => 0) := fun c h => by
    have hL := liftC_queries_wBaseQ_eq (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
      (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) (fun _ => 1) (inlOpsC (inlOpsC c))
    rw [inlOpsC_queries_local, inlOpsC_queries_local] at hL
    exact (queries_reSampC (I := sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) (f := f) wG (fun _ => 0) _).trans
      ((dropSamplePtC_queries (J := J) wG _ h).trans hL)
  exact ⟨key R₀.init _, key R₀.handle _, key R₀.finish _⟩

theorem phaseQueries_of_total_le_two_add_two_mul {i h f : ℕ}
    (hAll : ∀ qRun : ℕ, i + qRun * h + f ≤ 2 + 2 * qRun) : i ≤ 2 ∧ h ≤ 2 ∧ f ≤ 2 := by
  have := hAll 0; have := hAll 3; omega

@[expose] def SessStaticOK (R : OracleRAMTransducer) : Prop :=
  ramProgramBits R.initP + ramProgramBits R.handleP + ramProgramBits R.finishP ≤ 2 ^ 55 ∧
  R.initP.length + R.handleP.length + R.finishP.length ≤ 2 ^ 42

theorem sessStaticOK_congr_R {R₁ R₂ : OracleRAMTransducer} (hEq : R₁ = R₂)
    (h : SessStaticOK R₁) : SessStaticOK R₂ := hEq ▸ h

theorem sessAdv1Spec_congr_R {ℓ w n_red qF qOut c_map tBudget n_in n_out : ℕ}
    {Pt : Type} [BitCodec Pt] [Inhabited Pt] {ιG ιW : Type} {G_in : OracleSpec ιG} {G_out : OracleSpec ιW}
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)] [OracleRangeCodec G_in]
    [BitCodec G_out.Domain] [BitCodec (Σ q : G_out.Domain, G_out.Range q)]
    {ansG_in : G_in.Domain → ℕ} {ansG_out : G_out.Domain → ℕ}
    {In aIn : Type} [BitCodec In] [BitCodec aIn] {dA : aIn} {paMode : PassAInMode}
    {primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp}
    {qPredIn : G_in.Domain → Prop} {qPredOut : G_out.Domain → Prop}
    {ansPredIn : (gq : G_in.Domain) → G_in.Range gq → Prop}
    {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ} {R₁ R₂ : OracleRAMTransducer} (hEq : R₁ = R₂)
    (hSpec : SessAdv1Spec ℓ Pt G_in G_out ansG_in n_in ansG_out n_out In aIn dA paMode
      w n_red qF qOut c_map tBudget primImpl R₂ qPredIn qPredOut ansPredIn bPrim) :
    SessAdv1Spec ℓ Pt G_in G_out ansG_in n_in ansG_out n_out In aIn dA paMode
      w n_red qF qOut c_map tBudget primImpl R₁ qPredIn qPredOut ansPredIn bPrim := hEq ▸ hSpec

theorem sessAdv1Spec_mono_ansG_in {ℓ w n_red qF qOut c_map tBudget n_in n_out : ℕ}
    {Pt : Type} [BitCodec Pt] [Inhabited Pt] {ιG ιW : Type} {G_in : OracleSpec ιG} {G_out : OracleSpec ιW}
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)] [OracleRangeCodec G_in]
    [BitCodec G_out.Domain] [BitCodec (Σ q : G_out.Domain, G_out.Range q)]
    {ansG_in₁ ansG_in₂ : G_in.Domain → ℕ} (hLe : ∀ gq, ansG_in₁ gq ≤ ansG_in₂ gq)
    {ansG_out : G_out.Domain → ℕ} {In aIn : Type} [BitCodec In] [BitCodec aIn] {dA : aIn} {paMode : PassAInMode}
    {primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp} {R : OracleRAMTransducer}
    {qPredIn : G_in.Domain → Prop} {qPredOut : G_out.Domain → Prop}
    {ansPredIn : (gq : G_in.Domain) → G_in.Range gq → Prop} {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ}
    (hSpec : SessAdv1Spec ℓ Pt G_in G_out ansG_in₁ n_in ansG_out n_out In aIn dA paMode
      w n_red qF qOut c_map tBudget primImpl R qPredIn qPredOut ansPredIn bPrim) :
    SessAdv1Spec ℓ Pt G_in G_out ansG_in₂ n_in ansG_out n_out In aIn dA paMode
      w n_red qF qOut c_map tBudget primImpl R qPredIn qPredOut ansPredIn bPrim := by
  refine { hSpec with hPhases := ?_ }
  obtain ⟨tInit, tStep, tFin, Q_init, Q_step, Q_fin, Inv,
    htI, htS, htF, hTime, hqPrim, hqGI, hqGS, hqGF, hbI, hbS, hbF, hwExtra, hPerX⟩ := hSpec.hPhases
  refine ⟨tInit, tStep, tFin, Q_init, Q_step, Q_fin, Inv,
    htI, htS, htF, hTime, hqPrim, hqGI, hqGS, hqGF, hbI, hbS, hbF, hwExtra, fun x hx => ?_⟩
  obtain ⟨hI, hS, hF⟩ := hPerX x hx
  exact ⟨hI, fun fuel snap hInv gq hqP hgq =>
    let ⟨hSHalt, hSCan, hSQ⟩ := hS fuel snap hInv gq hqP hgq
    ⟨ramPhaseHaltsStepAt_mono_post (fun _ _ ⟨hLen, hPair, hAns, hInv'⟩ => ⟨hLen.trans (hLe gq), hPair, hAns, hInv'⟩) hSHalt, hSCan, hSQ⟩, hF⟩

theorem compileDynOuterSessRed_r_tStepK {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (w : ℕ) (hw0 : 0 < w) (n q : ℕ)
    (extraTbl : InlineTbl (atomicPureOps ℓ Pt))
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I)
      (SessG ℓ) (e2eSessionCodec ℓ Pt) (dynInTy .unit) .unit .bool .bool) :
    (compileDynOuterSessRed C K Dh encPt encT decT lam I w hw0 n q extraTbl qc R).r = 16 ∧
    (compileDynOuterSessRed C K Dh encPt encT decT lam I w hw0 n q extraTbl qc R).tStepK = [] := ⟨rfl, rfl⟩

theorem sessAllPrimCap_le_sessOpAnsCap (ℓ : ℕ) (o : SessOp) :
    sessAllPrimCap ℓ o ≤ sessOpAnsCap ℓ o := by
  rcases o with o | o | o | _ | _ | o | _ <;>
    first | (cases o <;> dsimp only [sessAllPrimCap, sessOpAnsCap] <;> omega)
          | (dsimp only [sessAllPrimCap, sessOpAnsCap]; omega)

theorem mul_1024_wtStageExtra_le_opCap_XQ {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw64 : 64 ≤ w) (hw0 : 0 < w)
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)] [OracleRangeCodec W]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I) (chalQC : QueryCode I)
    {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ} (hbPrim : ∀ pq, bPrim pq ≤ sessOpAnsCap ℓ pq.1) :
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let J_re := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f
    let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI
    let qc := reSampQC f (mkSessQueryCodeOfChal_opCap hI w hw0 (sessOpAnsCap ℓ) chalQC)
    ∀ (g : J_re.Tag),
      sessFlatTag (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (I := I) g = true →
      ∀ (x : (J_re.dom g).denote), 1024 * wtStageExtra (G := W) w bPrim 512 (BR.toQ g x) ≤ qc.XQ g x := by
  intro f J_re BR qc g hU x
  rcases g with ⟨(((p | (⟨⟩ | o)) | o) | (⟨⟩ | o)) | o, h⟩ | (⟨s, h⟩ | g₀)
  · exact nomatch h
  · exact wtStageExtra_1024_le_ser_des (W := W) hw64 .ptEnc rfl x ⟨.ptEnc, x⟩ (hbPrim _)
      (ptEncDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] x) PK trivial (fun h' => nomatch h')
  · exact wtStageExtra_1024_le_ser_des (W := W) hw64 (.sym o) rfl x
      ⟨.sym o, Computational.Proofs.ReductionDsl.OpQuerySess.symIn ℓ Pt o x⟩ (hbPrim _)
      (symOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o x) _ (adm_noTbl _ (symCod_adm o)) (fun h' => by cases o <;> cases h')
  · exact wtStageExtra_1024_le_ser_des (W := W) hw64 (.grp o) rfl x
      ⟨.grp o, Computational.Proofs.ReductionDsl.OpQuerySess.grpIn ℓ Pt o x⟩ (hbPrim _)
      (grpOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o x) _ (adm_noTbl _ (grpCod_adm o)) (fun h' => by cases o <;> cases h')
  · exact wtStageExtra_1024_le_ser_des (W := W) hw64 .ptDec rfl x ⟨.ptDec, x⟩ (hbPrim _)
      (ptDecDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] x) (.opt PtT) trivial (fun h' => nomatch h')
  · cases o with
    | decEncCheck =>
        exact wtStageExtra_1024_le_ser_des (W := W) hw64 (.curve .decEncCheck) rfl x ⟨.curve .decEncCheck, x⟩ (hbPrim _)
          (curveOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] .decEncCheck x) .bool trivial (fun h' => nomatch h')
    | checkRatchetKeyOnCurve =>
        exact wtStageExtra_1024_le_ser_des (W := W) hw64 (.curve .checkRatchetKeyOnCurve) rfl x ⟨.curve .checkRatchetKeyOnCurve, x⟩ (hbPrim _)
          (curveOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] .checkRatchetKeyOnCurve x) .bool trivial (fun h' => nomatch h')
  · have ho : spqrOpFlat o = true := hU
    dsimp only [qc, reSampQC, mkSessQueryCodeOfChal_opCap, mkSessQueryCodeOfChal_cap, mkSessQueryCodeOfChal, sessOpOfBaseTag]
    simp only [ho, ↓reduceDIte]
    exact wtStageExtra_1024_le_ser_des (W := W) hw64 (.spqr o) ho x
      ⟨.spqr o, Computational.Proofs.ReductionDsl.OpQuerySess.spqrIn ℓ Pt o x⟩ (hbPrim _)
      (spqrFlatOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o ho x) _ (adm_noTbl _ (spqrCod_adm o)) (fun h' => by cases o <;> cases h')
  · rcases s with _ | _ | (_ | _ | _ | _) <;>
      first | (solve | cases h) | (cases x; exact wtStageExtra_1024_le_ser_des (W := W) hw64 .samplePt rfl () ⟨.samplePt, ()⟩ (hbPrim _) (samplePtDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] ()) PtT trivial (fun h' => nomatch h'))
  · dsimp only [BR, sessReSampWireBij, sessPtWireBij, sessBaseWireBij, wtStageExtra]; exact Nat.zero_le _

theorem sessOpOfBaseTag_ansB_le {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw0 : 0 < w)
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ q' : W.Domain, W.Range q')]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hBij : WireBij W I)
    {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ} (hbPrim_le : ∀ pq, bPrim pq ≤ sessOpAnsCap ℓ pq.1)
    (ansG_out : W.Domain → ℕ) :
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let J_re := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f
    let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hBij
    letI := BR.domCodec; letI := BR.pairCodec; let e := WireIso.ofBij BR
    ∀ (g : J_re.Tag) (x' : (J_re.dom g).denote) (o : SessOp),
      sessOpOfBaseTag (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (I := I) g = some o →
      ansBudgetSum bPrim ansG_out (e.toQ ⟨g, x'⟩) ≤ sessOpAnsCap ℓ o := by
  intro f J_re BR; let _ := BR.domCodec; let _ := BR.pairCodec; intro e
  rintro (⟨(((p | (⟨⟩ | o')) | o') | (⟨⟩ | (_ | _))) | o', ho⟩ | (⟨_ | _ | (_ | _ | _ | _), hs⟩ | g₀)) x' o hEq <;>
    first | (solve | cases ho) | (solve | cases hs) | (solve | cases hEq) | (cases hEq; exact hbPrim_le _)

theorem shortAnsAt_opCap_nonChal {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw0 : 0 < w)
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ q' : W.Domain, W.Range q')] [OracleRangeCodec W]
    (hSplit : ∀ (gq : W.Domain) (a : W.Range gq),
      BitCodec.encode (⟨gq, a⟩ : Σ q', W.Range q') = BitCodec.encode gq ++ (OracleRangeCodec.codec (G := W) gq).encode a)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hBij : WireBij W I)
    {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ} (hbPrim_le : ∀ pq, bPrim pq ≤ sessOpAnsCap ℓ pq.1)
    (ansG_out : W.Domain → ℕ) :
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let J_re := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f
    let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hBij
    letI := BR.domCodec; letI := BR.pairCodec; let e := WireIso.ofBij BR; let ansW := ansBudgetSum bPrim ansG_out
    (∀ {chalPred : ∀ g₀ : I.Tag, (I.dom g₀).denote → (I.cod g₀).denote → Prop} g₁ x' y',
      ShortAnsAt (wireSpec J_re) (ansW ∘ e.toQ) ⟨.inl g₁, x'⟩ y' →
      sessAnsPred_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
        hBij (sessOpAnsCap ℓ) chalPred (.inl g₁) x' y') ∧
    (∀ {chalPred : ∀ g₀ : I.Tag, (I.dom g₀).denote → (I.cod g₀).denote → Prop} g₂ x' y',
      ShortAnsAt (wireSpec J_re) (ansW ∘ e.toQ) ⟨.inr (.inl g₂), x'⟩ y' →
      sessAnsPred_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
        hBij (sessOpAnsCap ℓ) chalPred (.inr (.inl g₂)) x' y') := by
  intro f J_re BR; let _ := BR.domCodec; let _ := BR.pairCodec; intro e ansW
  have hCapOp := sessOpOfBaseTag_ansB_le (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hw0 hBij hbPrim_le ansG_out
  refine ⟨?_, ?_⟩
  · rintro chalPred ⟨(((p | (⟨⟩ | o')) | o') | (⟨⟩ | (_ | _))) | o', ho⟩ x' y' hS
    · exact nomatch ho
    all_goals exact shortAnsAt_le_sessWireAnsA hw0 hSplit hBij e ansW _ (sessOpAnsCap ℓ _) (fun z => hCapOp _ z _ rfl) x' y' hS
  · rintro chalPred ⟨_ | _ | (_ | _ | _ | _), hs⟩ x' y' hS <;>
      first | (solve | cases hs) | exact shortAnsAt_le_sessWireAnsA hw0 hSplit hBij e ansW _ (sessOpAnsCap ℓ .samplePt) (fun z => hCapOp _ z .samplePt rfl) x' y' hS

/-! ## §2. Clamped `A₀ → A ∘ clamp` Bridges (`FsG`, `Fig8G`, `Fig8DFG`) -/

theorem fig8SmRTSer_bits_arm0_eq {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : ℕ)
    (ct? : Option (fig8CtT (ℓ := ℓ) (Pt := Pt)).denote) :
    (fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inl ct?) = BitCodec.encode (ct?.map fig8CtOfV) := by
  have h1 : (fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inl ct?) =
      ((Ty.opt (fig8CtT (ℓ := ℓ) (Pt := Pt))).bitCodec (adm_noTbl _ rfl)).encode ct? :=
    Computational.Proofs.WordRAM.Native.SessQuerySer.flatSer_bits regQ_ge13 (.opt fig8CtT) rfl [true] ct?
  rw [h1, ← sLay_layEnc (.opt fig8CtT) (adm_noTbl _ rfl) ct?]
  exact sLay_opt_map_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := fig8CtT) (adm_noTbl _ rfl) fig8CtOfV (sLay_fig8Ct_layEnc _) ct?

private theorem layEnc_sLay_lpubPlain {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (p : (Ty.prod (lpubT (ℓ := ℓ) (Pt := Pt)) (PlainT (ℓ := ℓ) (Pt := Pt))).denote) :
    layEnc (aEnc ℓ Pt) (sLay ℓ Pt (.prod lpubT PlainT) (adm_noTbl (.prod lpubT PlainT) rfl)) p =
      BitCodec.encode (lpubOfV p.1, p.2) := by
  rcases p with ⟨pv, m⟩; rw [sLay, layEnc_prod, sLay_lpub_layEnc _ pv, sLay_layEnc PlainT _ m]; rfl

private theorem clampNat_ans_props {ℓ w capNat cap : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hcap : Fits w cap) (hcapNat : Fits w capNat) (t : Ty (atomicSig ℓ Pt)) (hnt : t.NoTbl)
    {bits : t.denote → List Bool}
    (hEq : ∀ v, bits v = layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt t hnt) v) (y : t.denote) (hy : (bits y).length ≤ cap) :
    (bits (clampNat capNat t hnt y)).length ≤ cap ∧
    ValFitsW w (aEnc ℓ Pt) t (clampNat capNat t hnt y) ∧
    NatLeavesLt (capNat + 1) t (clampNat capNat t hnt y) := by
  rw [hEq y] at hy
  exact ⟨by rw [hEq]; exact (layEnc_clampNat_length_le _ hnt y).trans hy,
    valFitsW_clampNat hcapNat t hnt y (fits_mono hy hcap), natLeavesLt_clampNat capNat t hnt y⟩

private theorem fsHdrAns_layEnc_pt {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] [SampleableType Pt]
    (g₀ : FSAEADTag) (x : ((fsaeadHeaderIface ℓ Pt).dom g₀).denote) (y : ((fsaeadHeaderIface ℓ Pt).cod g₀).denote) :
    primAddAnsBits (ℓ := ℓ) (Pt := Pt) (W := FsG Pt ℓ) (.inr (fsHdrToQ ℓ Pt g₀ x)) (fsHdrAnsFwd ℓ Pt g₀ x y) =
      layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt ((fsaeadHeaderIface ℓ Pt).cod g₀) (adm_noTbl _ (fsaeadHeaderCod_adm g₀))) y := by
  rw [sLayPt_layEnc_eq_sLay]
  cases g₀ with
  | tr | ch => exact (sLay_opt_map_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := lctT) _ lctOfV (sLay_lct_layEnc _) y).symm
  | cs => exact (sLay_opt_map_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := fsSendStT) _ fsSendStOfV (sLay_fsSendSt_layEnc _) y).symm
  | cr =>
      exact (sLay_opt_map_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := .prod fsSendStT fsRecvStT)
        (adm_noTbl (.prod fsSendStT fsRecvStT) rfl) (fun (ss, rs) => (fsSendStOfV ss, fsRecvStOfV rs))
        (fun ⟨ss, rs⟩ => by rw [sLay, layEnc_prod, sLay_fsSendSt_layEnc _ ss, sLay_fsRecvSt_layEnc _ rs]; rfl) y).symm
  | dl | ij =>
      exact (sLay_opt_map_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := ReductionDsl.fsRrT (.prod lpubT PlainT)) _
        (ReductionDsl.fsRrDec (msgT := .prod lpubT PlainT) fun p => (lpubOfV p.1, p.2))
        (sLay_fsRr_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := .prod lpubT PlainT) _ (fun p => (lpubOfV p.1, p.2)) layEnc_sLay_lpubPlain) y).symm

theorem fsAnsA₀_to_A_clamp {ℓ w capNat : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {capOp : SessOp → ℕ} {capTag : FSAEADTag → ℕ}
    (hw0 : 0 < w) (hcapTag : ∀ g₀, Fits w (capTag g₀)) (hcapNat : Fits w capNat) :
    let f := sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0
    let J_re := reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)) f
    ∀ (g : J_re.Tag) (x : (J_re.dom g).denote) (y : (J_re.cod g).denote),
      fsAnsA₀_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) capOp capTag g x y →
      fsChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) w capOp capTag capNat g x (fsClampFn hw0 capNat g x y) := by
  intro f J_re g x y hy0
  rcases g with g₁ | (g₂ | g₀)
  · rw [fsClampFn_eq_on_nonChal hw0 (.inl g₁) x y trivial]; exact (fsAnsA₀_eq_on_nonChal capOp capTag (.inl g₁) x y trivial).mp hy0
  · rw [fsClampFn_eq_on_nonChal hw0 (.inr (.inl g₂)) x y trivial]; exact (fsAnsA₀_eq_on_nonChal capOp capTag (.inr (.inl g₂)) x y trivial).mp hy0
  · exact clampNat_ans_props (hcapTag g₀) hcapNat _ (adm_noTbl _ (fsaeadHeaderCod_adm g₀)) (fsHdrAns_layEnc_pt g₀ x) y hy0

private theorem fig8SmAns_layEnc_ne_cr_pt {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [Zero Pt] [SampleableType Pt] (g₀ : SMTag) (hne : g₀ ≠ .cr)
    (x : ((fig8SmIface ℓ Pt).dom g₀).denote) (y : ((fig8SmIface ℓ Pt).cod g₀).denote) :
    primAddAnsBits (ℓ := ℓ) (Pt := Pt) (W := Fig8G Pt ℓ) (.inr (fig8ToQ ℓ Pt g₀ x)) (fig8AnsFwd ℓ Pt g₀ x y) =
      layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt ((fig8SmIface ℓ Pt).cod g₀) (adm_noTbl _ (fig8Cod_adm_ne_cr g₀ hne))) y := by
  rw [sLayPt_layEnc_eq_sLay]
  cases g₀ with
  | tr | ch => exact (sLay_opt_map_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := fig8CtT) _ fig8CtOfV (sLay_fig8Ct_layEnc _) y).symm
  | dl | ij =>
      exact (sLay_opt_map_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := smRrT (.prod lpubT PlainT)) _
        (smRrDec (msgT := .prod lpubT PlainT) fun p => (lpubOfV p.1, p.2))
        (sLay_smRr_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := .prod lpubT PlainT) _ (fun p => (lpubOfV p.1, p.2)) layEnc_sLay_lpubPlain) y).symm
  | cr => exact absurd rfl hne

private theorem fig8SmDFAns_layEnc_ne_cr_pt {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [Zero Pt] [SampleableType Pt] (g₀ : SMTagDF) (hne : g₀ ≠ .cr)
    (x : ((fig8SmIfaceDF ℓ Pt).dom g₀).denote) (y : ((fig8SmIfaceDF ℓ Pt).cod g₀).denote) :
    primAddAnsBits (ℓ := ℓ) (Pt := Pt) (W := Fig8DFG Pt ℓ) (.inr (fig8DFToQ ℓ Pt g₀ x)) (fig8DFAnsFwd ℓ Pt g₀ x y) =
      layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt ((fig8SmIfaceDF ℓ Pt).cod g₀) (adm_noTbl _ (fig8DFCod_adm_ne_cr g₀ hne))) y := by
  rw [sLayPt_layEnc_eq_sLay]
  cases g₀ with
  | tr | ch => exact (sLay_opt_map_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := fig8CtT) _ fig8CtOfV (sLay_fig8Ct_layEnc _) y).symm
  | dl | ij | df =>
      exact (sLay_opt_map_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := smRrT (.prod lpubT PlainT)) _
        (smRrDec (msgT := .prod lpubT PlainT) fun p => (lpubOfV p.1, p.2))
        (sLay_smRr_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := .prod lpubT PlainT) _ (fun p => (lpubOfV p.1, p.2)) layEnc_sLay_lpubPlain) y).symm
  | cr => exact absurd rfl hne

private theorem fig8St_layEnc_toCrRaw {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (a : (Ty.opt (fig8StT (ℓ := ℓ) (Pt := Pt))).denote) :
    BitCodec.encode (a.map fig8StOfV) =
      layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt fig8CrRawT (adm_noTbl _ fig8CrRawT_adm)) (toCrRaw a) := by
  rw [sLayPt_layEnc_eq_sLay]
  cases a with
  | none => exact (layEnc_sLay_none (Pt := Pt) _).symm
  | some v =>
      rcases v with ⟨p, rk, vs?, vrTbl, γv, cur?, tc⟩
      have hvs := sLay_opt_map_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := fsSendStT) (adm_noTbl fsSendStT rfl) fsSendStOfV (sLay_fsSendSt_layEnc _) vs?
      have hvr := sLay_list_map_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := .opt fsRecvStT) (adm_noTbl (.opt fsRecvStT) rfl)
        (Option.map fsRecvStOfV) (sLay_opt_map_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := fsRecvStT) (adm_noTbl fsRecvStT rfl) fsRecvStOfV (sLay_fsRecvSt_layEnc _))
        ((List.range (tc + 1)).map vrTbl)
      rw [List.map_map] at hvr
      have hcka := sLay_ckaSt_layEnc (ℓ := ℓ) (Pt := Pt) (adm_noTbl ckaStT rfl) γv
      have hcur := sLay_layEnc (ℓ := ℓ) (Pt := Pt) (.opt PtT) (adm_noTbl (.opt PtT) rfl) cur?
      change true :: (BitCodec.encode (ReductionDsl.boolToParty p) ++ (BitCodec.encode rk ++ (BitCodec.encode (vs?.map fsSendStOfV) ++
        (BitCodec.encode (List.map (Option.map fsRecvStOfV ∘ vrTbl) (List.range (tc + 1))) ++
          (BitCodec.encode (ckaStOfV γv) ++ (BitCodec.encode cur? ++ BitCodec.encode tc)))))) = _
      rw [show toCrRaw (some (p, (rk, (vs?, (vrTbl, (γv, (cur?, tc))))))) =
          some (p, (rk, (vs?, ((List.range (tc + 1)).map vrTbl, (γv, (cur?, tc)))))) from rfl,
        layEnc_sLay_some (Pt := Pt)]
      repeat rw [layEnc_sLay_prod (Pt := Pt)]
      dsimp only
      rw [show layEnc (aEnc ℓ Pt) (sLay ℓ Pt .bool trivial) p = BitCodec.encode p by simp [sLay, layEnc]; rfl,
        show layEnc (aEnc ℓ Pt) (sLay ℓ Pt BV256 trivial) rk = BitCodec.encode rk by simp [sLay, layEnc]; rfl,
        show layEnc (aEnc ℓ Pt) (sLay ℓ Pt .nat trivial) tc = BitCodec.encode tc by simp [sLay, layEnc],
        hvs, hvr, hcka, hcur, encode_boolToParty]

private theorem toCrRaw_clampCr_length_le {ℓ capNat : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (a : (Ty.opt (fig8StT (ℓ := ℓ) (Pt := Pt))).denote) :
    (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt fig8CrRawT (adm_noTbl _ fig8CrRawT_adm)) (toCrRaw (clampCr capNat a))).length ≤
    (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt fig8CrRawT (adm_noTbl _ fig8CrRawT_adm)) (toCrRaw a)).length := by
  refine le_trans (b := (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt fig8CrRawT (adm_noTbl _ fig8CrRawT_adm)) (clampCrRaw capNat a)).length) ?_
    (layEnc_clampNat_length_le (capNat := capNat) fig8CrRawT (adm_noTbl _ fig8CrRawT_adm) (toCrRaw a))
  cases a with
  | none => exact le_rfl
  | some v =>
      rcases v with ⟨p, rk, vs?, vrTbl, γv, cur?, tc⟩
      let hntRaw := adm_noTbl (fig8CrRawT (ℓ := ℓ) (Pt := Pt)) fig8CrRawT_adm
      let vrList' := ((List.range (tc + 1)).map vrTbl).map (clampNat capNat (.opt fsRecvStT) hntRaw.2.2.2.1)
      let tc' := min tc capNat
      have hmap : (List.range (tc' + 1)).map (fun k => (vrList'.take (tc' + 1)).getD k none) = vrList'.take (tc' + 1) := by
        have h0 := range_map_getD_self (vrList'.take (tc' + 1)); rwa [show (vrList'.take (tc' + 1)).length = tc' + 1 by simp [vrList', tc']] at h0
      have hLHS : toCrRaw (clampCr capNat (some (p, (rk, (vs?, (vrTbl, (γv, (cur?, tc)))))))) =
          some (p, (rk, (clampNat capNat (.opt fsSendStT) hntRaw.2.2.1 vs?, (vrList'.take (tc' + 1),
            (clampNat capNat ckaStT hntRaw.2.2.2.2.1 γv, (clampNat capNat (.opt PtT) hntRaw.2.2.2.2.2.1 cur?, tc')))))) := by
        change some (p, (rk, (_, ((List.range (tc' + 1)).map (fun k => (vrList'.take (tc' + 1)).getD k none), (_, (_, tc')))))) = _
        rw [hmap]
      have hRHS : clampCrRaw capNat (some (p, (rk, (vs?, (vrTbl, (γv, (cur?, tc))))))) =
          some (p, (rk, (clampNat capNat (.opt fsSendStT) hntRaw.2.2.1 vs?, (vrList',
            (clampNat capNat ckaStT hntRaw.2.2.2.2.1 γv, (clampNat capNat (.opt PtT) hntRaw.2.2.2.2.2.1 cur?, tc')))))) := rfl
      have htake := layEncList_take_le (aEnc ℓ Pt) (sLay ℓ Pt (.opt fsRecvStT) hntRaw.2.2.2.1) vrList' (tc' + 1)
      rw [hLHS, hRHS, sLayPt_layEnc_eq_sLay, sLayPt_layEnc_eq_sLay]
      rw [layEnc_sLay_some (Pt := Pt), layEnc_sLay_some (Pt := Pt)]
      repeat rw [layEnc_sLay_prod (Pt := Pt)]
      simp only [sLay, layEnc, List.length_cons, List.length_append] at htake ⊢; omega

private theorem cr_clamp_props {ℓ w capNat capCr : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hcapCr : Fits w capCr) (hcapNat : Fits w capNat) (y : (Ty.opt (fig8StT (ℓ := ℓ) (Pt := Pt))).denote)
    (hy0 : (BitCodec.encode (y.map fig8StOfV)).length ≤ capCr) :
    (BitCodec.encode ((clampCr capNat y).map fig8StOfV)).length ≤ capCr ∧
    ValFitsW w (aEnc ℓ Pt) (.opt (fig8StT (ℓ := ℓ) (Pt := Pt))) (clampCr capNat y) ∧
    NatLeavesLt (capNat + 1) (.opt (fig8StT (ℓ := ℓ) (Pt := Pt))) (clampCr capNat y) ∧
    (∀ yps, (clampCr capNat y).map fig8StOfV = some yps → ∀ k, yps.tcur < k → yps.vR k = none) := by
  let hnt := adm_noTbl (fig8CrRawT (ℓ := ℓ) (Pt := Pt)) fig8CrRawT_adm
  have hyw := hy0; rw [fig8St_layEnc_toCrRaw y] at hyw
  have hvfRaw : ValFitsW w (aEnc ℓ Pt) fig8CrRawT (clampCrRaw capNat y) :=
    valFitsW_clampNat hcapNat fig8CrRawT hnt (toCrRaw y) (fits_mono hyw hcapCr)
  have hnlRaw : NatLeavesLt (capNat + 1) fig8CrRawT (clampCrRaw capNat y) :=
    natLeavesLt_clampNat capNat fig8CrRawT hnt (toCrRaw y)
  refine ⟨by rw [fig8St_layEnc_toCrRaw]; exact (toCrRaw_clampCr_length_le y).trans hyw, ?_, ?_, ?_⟩
  · unfold clampCr; cases hr : clampCrRaw capNat y with
    | none => exact trivial
    | some v =>
        rw [hr] at hvfRaw; rcases v with ⟨p, rk, vs?, vrList, γv, cur?, tc⟩
        obtain ⟨hp, hrk, hvs, ⟨_, hvr⟩, hγ, hcur, htc⟩ := hvfRaw
        refine ⟨hp, hrk, hvs, fun k _ => ?_, hγ, hcur, htc⟩
        change ValFitsW w (aEnc ℓ Pt) (.opt fsRecvStT) ((vrList.take (tc + 1)).getD k none)
        rcases getD_mem_or_none (vrList.take (tc + 1)) k with h0 | hm
        · rw [h0]; exact trivial
        · exact hvr _ (List.mem_of_mem_take hm)
  · unfold clampCr; cases hr : clampCrRaw capNat y with
    | none => exact trivial
    | some v =>
        rw [hr] at hnlRaw; rcases v with ⟨p, rk, vs?, vrList, γv, cur?, tc⟩
        obtain ⟨hp, hrk, hvs, hvr, hγ, hcur, htc⟩ := hnlRaw
        refine ⟨hp, hrk, hvs, fun k => ?_, hγ, hcur, htc⟩
        change NatLeavesLt (capNat + 1) (.opt fsRecvStT) ((vrList.take (tc + 1)).getD k none)
        rcases getD_mem_or_none (vrList.take (tc + 1)) k with h0 | hm
        · rw [h0]; exact trivial
        · exact hvr _ (List.mem_of_mem_take hm)
  · intro yps hyps k hk; unfold clampCr at hyps; cases hr : clampCrRaw capNat y with
    | none => rw [hr] at hyps; cases hyps
    | some v =>
        rw [hr] at hyps; rcases v with ⟨p, rk, vs?, vrList, γv, cur?, tc⟩
        dsimp only [ofCrRaw, Option.map] at hyps; cases hyps
        have htc : (fig8StOfV (ofCrRawSt (p, (rk, (vs?, (vrList, (γv, (cur?, tc)))))))).tcur = tc := rfl
        rw [htc] at hk
        have hge : (vrList.take (tc + 1)).length ≤ k := by have := List.length_take_le (tc + 1) vrList; omega
        change (((vrList.take (tc + 1)).getD k none).map fsRecvStOfV) = none
        simp only [List.getD, List.getElem?_eq_none hge, Option.getD_none, Option.map]

theorem fig8AnsA₀_to_A_clamp {ℓ w capNat : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {capOp : SessOp → ℕ} {capTag : SMTag → ℕ}
    (hw0 : 0 < w) (hcapTag : ∀ g₀, Fits w (capTag g₀)) (hcapNat : Fits w capNat) :
    let f := sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0
    let J_re := reSampI (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)) f
    ∀ (g : J_re.Tag) (x : (J_re.dom g).denote) (y : (J_re.cod g).denote),
      fig8AnsA₀_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) capOp capTag g x y →
      fig8ChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) w capOp capTag capNat g x (fig8ClampFn hw0 capNat g x y) := by
  intro f J_re g x y hy0
  rcases g with g₁ | (g₂ | g₀)
  · rw [fig8ClampFn_eq_on_nonChal hw0 (.inl g₁) x y trivial]; exact (fig8AnsA₀_eq_on_nonChal capOp capTag (.inl g₁) x y trivial).mp hy0
  · rw [fig8ClampFn_eq_on_nonChal hw0 (.inr (.inl g₂)) x y trivial]; exact (fig8AnsA₀_eq_on_nonChal capOp capTag (.inr (.inl g₂)) x y trivial).mp hy0
  · by_cases hcr : g₀ = .cr
    · subst hcr; exact cr_clamp_props (hcapTag .cr) hcapNat y hy0
    · cases g₀ <;> first | exact absurd rfl hcr |
        exact clampNat_ans_props (hcapTag _) hcapNat _ (adm_noTbl _ (fig8Cod_adm_ne_cr _ hcr))
          (fig8SmAns_layEnc_ne_cr_pt _ hcr x) y hy0

theorem dfAnsA₀_to_A_clamp {ℓ w capNat : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {capOp : SessOp → ℕ} {capTag : SMTagDF → ℕ}
    (hw0 : 0 < w) (hcapTag : ∀ g₀, Fits w (capTag g₀)) (hcapNat : Fits w capNat) :
    let f := sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0
    let J_re := reSampI (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)) f
    ∀ (g : J_re.Tag) (x : (J_re.dom g).denote) (y : (J_re.cod g).denote),
      dfAnsA₀_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) capOp capTag g x y →
      dfChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) w capOp capTag capNat g x (dfClampFn hw0 capNat g x y) := by
  intro f J_re g x y hy0
  rcases g with g₁ | (g₂ | g₀)
  · rw [dfClampFn_eq_on_nonChal hw0 (.inl g₁) x y trivial]; exact (dfAnsA₀_eq_on_nonChal capOp capTag (.inl g₁) x y trivial).mp hy0
  · rw [dfClampFn_eq_on_nonChal hw0 (.inr (.inl g₂)) x y trivial]; exact (dfAnsA₀_eq_on_nonChal capOp capTag (.inr (.inl g₂)) x y trivial).mp hy0
  · by_cases hcr : g₀ = .cr
    · subst hcr; exact cr_clamp_props (hcapTag .cr) hcapNat y hy0
    · cases g₀ <;> first | exact absurd rfl hcr |
        exact clampNat_ans_props (hcapTag _) hcapNat _ (adm_noTbl _ (fig8DFCod_adm_ne_cr _ hcr))
          (fig8SmDFAns_layEnc_ne_cr_pt _ hcr x) y hy0

/-! ## §3. Polymorphic Unclamped & Clamped `hQOutSem` Coupling Engine -/

theorem totalQueries_zero {S : Sig} {O : Ops S} {ι κ : Type} {T : OracleSpec ι}
    {I : Iface S T} {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut out : Ty S}
    (R : CostedReduction O I G Cd rIn aIn aOut out) (qF : ℕ) :
    R.totalQueries (fun _ => 0) (fun _ => 0) qF ≤ 0 := by
  have hz : ∀ {Γ t} (c : Comp O I Γ t), c.queries (fun _ => 0) (fun _ => 0) = 0 := by
    intro Γ t c; induction c <;> simp [Comp.queries, *]
  simp [CostedReduction.totalQueries, hz]

theorem allGameQueries_of_where {ι : Type} {G : OracleSpec ι} [BitCodec G.Domain]
    {n : ℕ} {P Q : G.Domain → Prop} (hPQ : ∀ t, P t → Q t)
    {α : Type} {oa : OracleComp (unifSpec + G) α} (h : AllGameQueriesWhere n P oa) : AllGameQueries Q oa := by
  induction oa using OracleComp.inductionOn with
  | pure _ => trivial
  | query_bind q mx ih =>
      simp only [AllGameQueriesWhere, AllGameQueries, construct_query_bind] at h ⊢
      rcases q with u | t
      · exact fun r => ih r (h r)
      · exact ⟨hPQ t h.1, fun a => ih a (h.2.2 a)⟩

theorem simulateQ_unifBridge_id {ιW : Type} (W : OracleSpec ιW) {α : Type}
    (X : OracleComp (unifSpec + W) α) : simulateQ (unifBridge W).toQueryImpl X = X := by
  induction X using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind q mx ih =>
      rcases q with u | wq <;>
        (simp only [simulateQ_bind, simulateQ_spec_query, _root_.MainSecurity.TargetWireBridge.toQueryImpl, unifBridge]
         exact bind_congr fun r => ih r)

private theorem sessReSampFn_support_sub {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {w : ℕ} (hw0 : 0 < w)
    (s : (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).smp.Samp)
    (x : ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).smp.sDom s).denote) :
    ∀ v ∈ support (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0 s x),
      v ∈ support ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).smp.samp s x) := by
  rcases s with _ | _ | (_ | _ | _)
  · exact fun _ hv => hv
  · exact fun _ hv => hv
  all_goals
    intro _ _
    simp [sessBaseIface, Computational.Proofs.WordRAM.Session.Fig8Compile.withBaseSmp,
      _root_.ReductionDsl.atomicBaseSamplers, _root_.ReductionDsl.unifSamplers, AtomicBaseUnif.sort]
    exact Set.mem_univ _

private theorem sessBase_apply_wire {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    (g' : (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).Tag)
    (x' : ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).dom g').denote)
    {F : (i : (unifSpec + (sessPrimSpec ℓ Pt + W)).Domain) → (unifSpec + (sessPrimSpec ℓ Pt + W)).Range i → Prop}
    {P_ans : ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).cod g').denote → Prop}
    (h : ∀ u : (sessPrimSpec ℓ Pt + W).Range ((sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).toQ g' x'),
      F (.inr ((sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).toQ g' x')) u →
      P_ans ((sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).ansBack g' x' u)) :
    ∀ u : (unifSpec + (sessPrimSpec ℓ Pt + W)).Range ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).enc g' x'),
      F ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).enc g' x') u →
      P_ans ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).dec g' x' u) := by
  let J := sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I
  let B := sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI
  change ∀ u : (unifSpec + (sessPrimSpec ℓ Pt + W)).Range (J.enc g' x'), F (J.enc g' x') u → P_ans (J.dec g' x' u)
  have hi := B.enc_eq g' x'; have hdec := B.dec_heq g' x'
  revert hdec; generalize J.dec g' x' = dec; revert dec; generalize J.enc g' x' = i at hi ⊢; subst hi
  intro dec hdec; rw [eq_of_heq hdec]; exact h

private theorem sessBase_toQ_inl_op {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I) (g₁ : _)
    (x' : ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).dom (.inl g₁)).denote) :
    ∃ pq : SessPrimQuery ℓ Pt,
      sessOpOfBaseTag (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (I := I) (.inl g₁) = some pq.1 ∧
      (sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).toQ (.inl g₁) x' = .inl pq := by
  rcases g₁ with ⟨((((p | (⟨⟩ | o)) | o) | (⟨⟩ | (_ | _))) | o), h⟩
  · exact nomatch h
  all_goals exact ⟨_, rfl, rfl⟩

private theorem sessBase_toQ_smp_op {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I) (g₂ : _)
    (x' : ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).dom (.inr (.inl g₂))).denote) :
    sessOpOfBaseTag (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (I := I) (.inr (.inl g₂)) = some .samplePt ∧
    (sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).toQ (.inr (.inl g₂)) x' = .inl ⟨.samplePt, ()⟩ := by
  rcases g₂ with ⟨_ | _ | (_ | _ | _ | _), h⟩ <;> first | (solve | cases h) | exact ⟨rfl, rfl⟩

theorem isQueryBoundP_simulateQ_one_right {ι₁ ι₂ : Type} {W₁ : OracleSpec ι₁} {W₂ : OracleSpec ι₂}
    (impl : QueryImpl (unifSpec + W₁) (OracleComp (unifSpec + W₂)))
    (hInl : ∀ u, IsQueryBoundP (impl (.inl u)) (fun qy => qy.isRight = true) 0)
    (hInr : ∀ wq, IsQueryBoundP (impl (.inr wq)) (fun qy => qy.isRight = true) 1) :
    ∀ {α : Type} (Z : OracleComp (unifSpec + W₁) α) {m : ℕ},
      IsQueryBoundP Z (fun qy => qy.isRight = true) m →
      IsQueryBoundP (simulateQ impl Z) (fun qy => qy.isRight = true) m := by
  intro α Z; induction Z using OracleComp.inductionOn with
  | pure _ => intro _ _; simp
  | query_bind q mx ih =>
      intro m hZ; rw [isQueryBoundP_query_bind_iff] at hZ; simp only [simulateQ_query_bind]
      rcases q with u | wq
      · exact isQueryBoundP_mono_nat (isQueryBoundP_bind_add (hInl u) (fun r _ => ih r (by simpa using hZ.2 r))) (by omega)
      · have hm_pos : 1 ≤ m := by
          rcases hZ.1 with hF | hLt
          · exact absurd rfl hF
          · omega
        exact isQueryBoundP_mono_nat (isQueryBoundP_bind_add (hInr wq) (fun r _ => ih r (m := m - 1) (by simpa using hZ.2 r))) (by omega)

private theorem isQueryBoundP_unif_query {ι : Type} {W : OracleSpec ι} (u : unifSpec.Domain) :
    IsQueryBoundP (query (spec := unifSpec + W) (.inl u) : OracleComp (unifSpec + W) _) (fun qy => qy.isRight = true) 0 := by
  rw [show (query (spec := unifSpec + W) (.inl u) : OracleComp (unifSpec + W) _) =
      (liftM ((unifSpec + W).query (.inl u)) >>= pure) by simp, isQueryBoundP_query_bind_iff]
  exact ⟨Or.inl (by simp), fun _ => by simp⟩

private theorem isQueryBoundP_map_right_query {ι : Type} {W : OracleSpec ι} (wq : W.Domain)
    {β : Type} (f : W.Range wq → β) :
    IsQueryBoundP (f <$> (query (spec := unifSpec + W) (.inr wq) : OracleComp (unifSpec + W) _)) (fun qy => qy.isRight = true) 1 := by
  rw [map_eq_bind_pure_comp, show (query (spec := unifSpec + W) (.inr wq) : OracleComp (unifSpec + W) _) =
      liftM ((unifSpec + W).query (.inr wq)) by simp, isQueryBoundP_query_bind_iff]
  exact ⟨Or.inr (by decide), fun _ => by simp⟩

private theorem mem_support_simAdv_inl {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} (W : OracleSpec ιW) (P : SessPrimArgs ℓ Pt)
    (pq : (sessPrimSpec ℓ Pt).Domain) {v : (sessPrimSpec ℓ Pt + W).Range (.inl pq)}
    (hv : v ∈ support (P.simAdv W (.inr (.inl pq)))) : v ∈ support (P.impl pq) := by
  change v ∈ support (liftM (P.impl pq) : OracleComp (unifSpec + W) _) at hv
  rwa [← liftComp_eq_liftM, support_liftComp] at hv

private theorem simulateQ_liftM_coins_eq {ι₁ ι₂ : Type} {W₁ : OracleSpec ι₁} {W₂ : OracleSpec ι₂}
    (impl : QueryImpl (unifSpec + W₁) (OracleComp (unifSpec + W₂)))
    (hInl : ∀ u, impl (.inl u) = (query (spec := unifSpec + W₂) (.inl u) : OracleComp (unifSpec + W₂) _))
    {β : Type} (u : ProbComp β) :
    simulateQ impl (liftM u : OracleComp (unifSpec + W₁) β) = (liftM u : OracleComp (unifSpec + W₂) β) := by
  rw [← liftComp_eq_liftM, ← liftComp_eq_liftM]
  induction u using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind n mu ihu =>
      simp only [liftComp_bind, liftComp_query, simulateQ_bind]
      change (simulateQ impl (query (spec := unifSpec + W₁) (.inl n)) >>= _) = ((query (spec := unifSpec + W₂) (.inl n) : OracleComp (unifSpec + W₂) _) >>= _)
      rw [simulateQ_HasQuery_query, hInl n]; exact bind_congr fun r => ihu r

private theorem isQueryBoundP_simAdv_reSampR_of_eval {ℓ w q qOut : ℕ} {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {κ ιW : Type} {G_in : OracleSpec κ} {W : OracleSpec ιW} {Cd : GameCodec (atomicSig ℓ Pt) G_in}
    (hw0 : 0 < w) (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    {I_chal : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (hFwdU : ∀ u, I_chal.fwdU u = (liftM ((unifSpec + W).query (.inl u)) : OracleComp (unifSpec + W) (unifSpec.Range u)))
    (R_dyn : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I_chal) G_in Cd (dynInTy .unit) .unit .bool .bool)
    (idA idB : IdentityKey) (A : Unit → OracleComp (unifSpec + G_in) Bool)
    (_hQA : IsQueryBoundP (A ()) (fun qy => qy.isRight = true) q)
    (hEvalQOut : IsQueryBoundP ((fig8ToSessOps K decT R_dyn).eval (fun _ => A ()) ((idA, idB), ())) (fun qy => qy.isRight = true) qOut) :
    let P : SessPrimArgs ℓ Pt := ⟨C, K, Dh, encPt, encT, decT, lam⟩
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I_chal w hw0
    let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I_chal (fig8ToSessOps K decT R_dyn))
    IsQueryBoundP (simulateQ (P.simAdv W) (R_re.eval A ((idA, idB), ()))) (fun qy => qy.isRight = true) qOut := by
  intro P f R_re
  have hbase_sim : simulateQ (P.simAdv W) ((liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I_chal (fig8ToSessOps K decT R_dyn)).eval A ((idA, idB), ())) =
      (fig8ToSessOps K decT R_dyn).eval A ((idA, idB), ()) := by
    rw [liftSessBaseRed_eval, simulateQ_liftRed_eval (ansOK_sessPt_simAdv P W I_chal hFwdU)]
  have hsub := hbase_sim ▸ coinPathSub_simAdv_reSampR P hFwdU f (sessReSampFn_support_sub hw0)
    (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I_chal (fig8ToSessOps K decT R_dyn)) A ((idA, idB), ())
  have hEvalBound : IsQueryBoundP ((fig8ToSessOps K decT R_dyn).eval A ((idA, idB), ())) (fun qy => qy.isRight = true) qOut := by
    rw [show A = fun _ => A () by funext ⟨⟩; rfl]; exact hEvalQOut
  exact (hsub.isQueryBoundP (wQ _) (fun _ => by simp [wQ])
    (hEvalBound.of_imp fun qy hqy => by rcases qy with _ | _ <;> simp [wQ] at hqy ⊢)).of_imp
    fun qy hqy => by rcases qy with _ | _ <;> simp [wQ] at hqy ⊢

/-- Polymorphic semantic `hQOutSem` closer for unclamped `G_in → W` reductions (`Fig8G` and `Fig8DFG`
hops targeting `CkaG Pt` or `PrngG Pt`). -/
theorem unclamped_sess_hQOutSem {ℓ w q qOut : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {κ ιW : Type} {G_in : OracleSpec κ} {W : OracleSpec ιW}
    [BitCodec G_in.Domain] [BitCodec (Σ t : G_in.Domain, G_in.Range t)] [OracleRangeCodec G_in]
    [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)] [OracleRangeCodec W]
    {Cd : GameCodec (atomicSig ℓ Pt) G_in} (hWin : RAMWordWindow w)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    {I_chal : Iface (atomicSig ℓ Pt) (unifSpec + W)} (wb : WireBij W I_chal)
    (hFwdU : ∀ u, I_chal.fwdU u = (liftM ((unifSpec + W).query (.inl u)) : OracleComp (unifSpec + W) (unifSpec.Range u)))
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I_chal))
    (capChal : (g₀ : I_chal.Tag) → (I_chal.dom g₀).denote → (I_chal.cod g₀).denote → Prop)
    (hChalAns : ∀ g₀ x' (v : W.Range (wb.toQ g₀ x')),
      sessAnsPred_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) wb (sessOpAnsCap ℓ) capChal (.inr (.inr g₀)) x' (wb.ansBack g₀ x' v))
    {primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp}
    (hPrim : primImpl = (SessPrimArgs.mk C K Dh encPt encT decT lam).impl)
    {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ} {ansG_out : W.Domain → ℕ}
    (R_dyn : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I_chal) G_in Cd (dynInTy .unit) .unit .bool .bool)
    (cc : CodecCode (atomicSig ℓ Pt)) (FB HB dst xI xS xF : ℕ)
    (Q_in : G_in.Domain → Prop) (qMax : ℕ) (qPredIn : G_in.Domain → Prop) (hPredToQIn : ∀ t, qPredIn t → Q_in t)
    (T : OracleRAMTransducer)
    (hTeq :
      let hw0 := pos_of_ramWordWindow hWin
      let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I_chal w hw0
      let E := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
      let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
      let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I_chal (fig8ToSessOps K decT R_dyn))
      let rc_re := nativeRC E EC_re R_re cc FB HB dst xI xS xF
      T = compileRedB 35 w E EC_re R_re rc_re)
    (hHoles : ∀ (idA idB : IdentityKey),
      let hw0 := pos_of_ramWordWindow hWin
      let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I_chal w hw0
      let J_re := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I_chal) f
      let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I_chal w hw0 wb
      let E := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
      let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
      let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I_chal (fig8ToSessOps K decT R_dyn))
      let rc_re := nativeRC E EC_re R_re cc FB HB dst xI xS xF
      let Ans : AnsPred J_re := sessAnsPred_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) wb (sessOpAnsCap ℓ) capChal
      ∃ (Inv_rel : ℕ → RAMSnapshot numRegs → R_re.σ.denote → Prop) (Reach_dyn : ℕ → R_re.σ.denote → Prop),
        @RedHolesRB _ _ _ _ J_re _ _ _ _ _ _ _ BR.domCodec BR.pairCodec
          35 w RAMMacros.none (aEnc ℓ Pt) Ans Q_in E EC_re R_re rc_re
          ((advWire ℓ Pt W (gameOf G_in) ((defaultIdKey, defaultIdKey), ()) ()).withBridge (wireBridgeT J_re)) Inv_rel Reach_dyn ((idA, idB), ()) q)
    (hEvalQOut : ∀ (idA idB : IdentityKey) (X : OracleComp (unifSpec + G_in) Bool),
      IsQueryBoundP X (fun qy => qy.isRight = true) q →
      IsQueryBoundP ((fig8ToSessOps K decT R_dyn).eval (fun _ => X) ((idA, idB), ())) (fun qy => qy.isRight = true) qOut) :
    (∀ pq a, a ∈ support (primImpl pq) → ShortAnsAt (sessPrimSpec ℓ Pt) bPrim pq a) →
    ∀ (A : Unit → OracleComp (unifSpec + G_in) Bool),
      (∀ a, IsQueryBoundP (A a) (fun qy => qy.isRight = true) q) →
      (∀ a, AllGameQueriesWhere qMax qPredIn (A a)) →
      ∀ (x dIn : (IdentityKey × IdentityKey) × Unit), (BitCodec.encode x).length ≤ 4096 →
        IsQueryBoundP
          (simulateQ (restrictAnsAt (spec := W) ansG_out)
            (simulateQ (simPrimAdv primImpl W)
              (T.evalKernel w RAMMacros.none (advWire ℓ Pt W (gameOf G_in) dIn ()) A x q)))
          (fun qy => qy.isRight = true) qOut := by
  subst hPrim; intro _ A hQA hFitA ⟨⟨idA, idB⟩, ⟨⟩⟩ dIn _
  let hw0 := pos_of_ramWordWindow hWin
  let P : SessPrimArgs ℓ Pt := ⟨C, K, Dh, encPt, encT, decT, lam⟩
  rw [show simPrimAdv P.impl W = P.simAdv W by funext qy; rcases qy with _ | (_ | _) <;> rfl]
  let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I_chal w hw0
  let J_re := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I_chal) f
  let B0 := sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I_chal wb
  let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I_chal w hw0 wb
  let _ := BR.domCodec; let _ := BR.pairCodec
  let E := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
  let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
  let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I_chal (fig8ToSessOps K decT R_dyn))
  let rc_re := nativeRC E EC_re R_re cc FB HB dst xI xS xF
  let Ans : AnsPred J_re := sessAnsPred_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) wb (sessOpAnsCap ℓ) capChal
  obtain ⟨hPt512, hPt⟩ := ptBitsOf_spec hPtF
  have hPtLe : ∀ pt : Pt, (BitCodec.encode pt).length ≤ 512 := fun pt => (hPt pt).le.trans hPt512
  obtain ⟨Inv_rel, Reach_dyn, hRB⟩ := hHoles idA idB
  let wt0 := advWire ℓ Pt W (gameOf G_in) ((defaultIdKey, defaultIdKey), ()) ()
  have hKerEq : T.evalKernel w RAMMacros.none (advWire ℓ Pt W (gameOf G_in) dIn ()) A ((idA, idB), ()) q =
      T.eval w RAMMacros.none wt0 A ((idA, idB), ()) q := by
    rw [show T.evalKernel w RAMMacros.none (advWire ℓ Pt W (gameOf G_in) dIn ()) A ((idA, idB), ()) q =
        T.evalKernel w RAMMacros.none wt0 A ((idA, idB), ()) q from rfl, OracleRAMTransducer.eval]
    exact (simulateQ_unifBridge_id _ _).symm
  rw [hKerEq, hTeq, compileJ_eval_wire (B := 35) (w := w) (M := RAMMacros.none) (E := E) (EC := EC_re) R_re rc_re
    (WireIso.ofBij BR) wt0 (sessReSamp_bridgeCompat (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hw0 wb hFwdU) A ((idA, idB), ()) q]
  have hPrimArm : ∀ (g' : (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I_chal).Tag)
      (x' : ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I_chal).dom g').denote) (pq : SessPrimQuery ℓ Pt),
      sessOpOfBaseTag (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (I := I_chal) g' = some pq.1 →
      B0.toQ g' x' = .inl pq →
      ∀ u, u ∈ support (P.simAdv W (J_re.enc g' x')) → Ans g' x' (J_re.dec g' x' u) := fun g' x' pq hop hpq u hu => by
    refine sessBase_apply_wire (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) wb g' x'
      (F := fun i v => v ∈ support (P.simAdv W i)) (fun v hv => ?_) u hu
    have hA : sessWireAnsA (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) wb (sessOpAnsCap ℓ pq.1) g' x' (B0.ansBack g' x' v) → Ans g' x' (B0.ansBack g' x' v) := by
      rcases g' with g₁ | (⟨_ | _ | (_ | _ | _ | _), hs⟩ | g₀) <;>
        first | (solve | cases hs) | (solve | cases hop) | (dsimp only [Ans, sessAnsPred_opCap]; rw [hop]; exact id) | (injection hop with hEq; rw [← hEq]; exact id)
    refine hA ?_; clear hA
    change (primAddAnsBits (B0.toQ g' x') (B0.ansFwd g' x' (B0.ansBack g' x' v))).length ≤ sessOpAnsCap ℓ pq.1
    rw [B0.fwd_back]; revert v hv
    change ∀ v : (sessPrimSpec ℓ Pt + W).Range (B0.toQ g' x'), v ∈ support (P.simAdv W (.inr (B0.toQ g' x'))) →
      (primAddAnsBits (B0.toQ g' x') v).length ≤ sessOpAnsCap ℓ pq.1
    rw [hpq]; intro v hv; exact sessPrimImpl_ans_bits_le_opCap ℓ Pt hPtLe C K Dh encPt encT decT lam pq v (mem_support_simAdv_inl W P pq hv)
  have hAns : AnswersInQ (P.simAdv W ∘ₛ wireBridge J_re) (fun _ _ => True) Ans :=
    answersInQ_comp_wireBridge (P.simAdv W) (fun _ _ => True) Ans fun g' x' _ u hu => by
      rcases g' with g₁ | (g₂ | g₀)
      · obtain ⟨pq, hop, hpq⟩ := sessBase_toQ_inl_op (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) wb g₁ x'
        exact hPrimArm (.inl g₁) x' pq hop hpq u hu
      · obtain ⟨hop, hpq⟩ := sessBase_toQ_smp_op (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) wb g₂ x'
        exact hPrimArm (.inr (.inl g₂)) x' ⟨.samplePt, ()⟩ hop hpq u hu
      · exact sessBase_apply_wire (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) wb (.inr (.inr g₀)) x'
          (F := fun i v => v ∈ support (P.simAdv W i)) (fun v _ => hChalAns g₀ x' v) u hu
  rw [compileRedB_eval_eqR_q R_re rc_re (wt0.withBridge (wireBridgeT J_re)) Inv_rel Reach_dyn ((idA, idB), ()) q 0 (fun _ _ => True) (fun _ => 0) (fun _ => 0)
    hRB (by decide) (by have := hWin.2; omega) (wireBridgeT_toQueryImpl J_re) (compQFit_true Ans R_re.init _)
    (fun _ _ _ _ _ _ => compQFit_true Ans R_re.handle _) (fun _ _ _ _ _ => compQFit_true Ans R_re.finish _)
    (totalQueries_zero R_re q) A hQA (fun a => allGameQueries_of_where hPredToQIn (hFitA a)) (P.simAdv W) hAns]
  exact isQueryBoundP_simulateQ_one_right (restrictAnsAt (spec := W) ansG_out)
    (fun u => isQueryBoundP_unif_query u) (fun gq => isQueryBoundP_map_right_query gq Subtype.val) _
    (isQueryBoundP_simAdv_reSampR_of_eval hw0 C K Dh encPt encT decT lam hFwdU R_dyn idA idB A (hQA ()) (hEvalQOut idA idB (A ()) (hQA ())))

theorem phase_clamp_coup {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (w : ℕ) (enc : (b : S.Base) → S.den b → List Bool) (A A₀ : AnsPred I)
    (clampTag : (g : I.Tag) → (I.dom g).denote → (I.cod g).denote → (I.cod g).denote)
    (Q_dom : ∀ g : I.Tag, (I.dom g).denote → Prop) (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    (pc : PhaseCode) {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t)
    {g : Gen} {lB req B : ℕ} {X : Env Γ → ℕ} (hClampGen : GenClampOKC A₀ clampTag w enc A B g lB req X cm)
    (hroom : req ≤ pc.room) (tB fuel : ℕ) (hFuel : pc.tPre + tB + pc.tSuf + 1 ≤ fuel)
    (snap : RAMSnapshot numRegs) (bs : List Bool) (ρ : Env Γ) (hFB : B * cm.cost + X ρ ≤ tB)
    {β : Type} (m : t.denote → β) (Rel : List Bool × RAMSnapshot numRegs → β → Prop)
    (hfits : compFitsW w enc A cm ρ)
    (hDS : DesSerOKG I w RAMMacros.none enc A pc (phaseProg pc (g pc.offs pc.dst pc.pre.length)) lB tB snap bs cm ρ m Rel)
    (hPA₀ : ∀ g' x a, Q_dom g' x → P ⟨g', x⟩ a → A₀ g' x a)
    (hA_clamp : ∀ g' x a, Q_dom g' x → A₀ g' x a → A g' x (clampTag g' x a))
    (hQfit : compQFit A Q_dom cm ρ) :
    Coup (spec := unifSpec + specWhere (wireSpec I) P)
      (fun (outSnap : List Bool × RAMSnapshot numRegs) (v : t.denote) => v ∈ gsupp I A (wireEval cm ρ) ∧ Rel outSnap (m v))
      (OptionT.lift (simulateQ (implWhere P) (evalRAMPhase (spec := wireSpec I) w RAMMacros.none
        (phaseProg pc (g pc.offs pc.dst pc.pre.length)) fuel snap bs)))
      (OptionT.lift (simulateQ (clampImplWhere P clampTag) (wireEval cm ρ))) := by
  obtain ⟨hl, time, htb, hok⟩ := hClampGen
  let body := g pc.offs pc.dst pc.pre.length; let p := phaseProg pc body
  have hbl : body.length = lB := hl pc.offs pc.dst pc.pre.length
  have hblk : BlockAt p pc.pre.length body := fun i hi => by
    simp only [p, phaseProg, List.append_assoc]; rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_append_left hi, List.getElem?_eq_getElem hi]
  have hhalt : p[pc.pre.length + lB + pc.suf.length]? = some (.halt pc.ptr pc.len) := by
    simp only [p, phaseProg, List.append_assoc]
    rw [List.getElem?_append_right (by omega), show pc.pre.length + lB + pc.suf.length - pc.pre.length = lB + pc.suf.length by omega,
      List.getElem?_append_right (by rw [hbl]; omega), show lB + pc.suf.length - body.length = pc.suf.length by rw [hbl]; omega, List.getElem?_append_right le_rfl]; simp
  have htime : time ρ ≤ tB := (htb ρ).trans hFB
  obtain ⟨c0, tP, tS, hw, gP, gS, hb, PreS, hload, htP, htS, hP, hpre, hS, hsuf⟩ := hDS
  have hP1 : (gP c0).pc = pc.pre.length := by obtain ⟨⟨hpc, -⟩, -⟩ := hP.post c0 ⟨ramLoad_pc hload, rfl⟩ (gP c0) (by simp); simpa using hpc
  have hpreT := FramePre.mono_head hpre htime
  obtain ⟨F, ⟨_, hJ⟩, hEqA₀⟩ := hok p pc.offs pc.dst pc.room pc.pre.length hroom hblk ρ hb
  have hB1 : BlockSpec (spec := wireSpec I) w RAMMacros.none p pc.pre.length lB (fun c => c = gP c0) (fun _ _ => True) (time ρ) (fun _ => Option.map Prod.snd <$> F (gP c0)) :=
    (hJ.toBlockSpec.mono (fun c hc => ⟨hc.1, by rw [hc.2]; exact ⟨hpreT, hfits⟩⟩) (fun _ _ _ h => ⟨h.1, trivial⟩) le_rfl).congr_f (fun c hc => by rw [hc.2])
  have hexit : ∀ z, some z ∈ support (F (gP c0)) → z.2.pc = pc.pre.length + lB ∧
      FrameDiscipline w enc t hb pc.dst pc.room (time ρ) (gP c0) z.1 z.2 ∧ z.1 ∈ gsupp I A (wireEval cm ρ) := fun z hz =>
    let hp := hJ.post (gP c0) hP1 ⟨hpreT, hfits⟩ z.1 z.2 hz; ⟨hp.1, hp.2.2⟩
  have hGQ0 := guardedQueriesWithin_clampWire_of_wireQDom hA_clamp (wireEval cm ρ) (wireQDom_of_compQFit I cm ρ hQfit)
  have hGuardMap : ∀ {α : Type} (oa : OracleComp (unifSpec + wireSpec I) (Option α)),
      guardRun I A₀ oa = Option.join <$> (simulateQ (ansGuard I A₀) oa).run := fun oa => by unfold guardRun; rw [map_eq_bind_pure_comp]; rfl
  have hGQF0 : GuardedQueriesWithin I A₀ Q_dom (fun _ => 0) 0 (F (gP c0)) := by
    unfold GuardedQueriesWithin at hGQ0 ⊢; have h1 := hGQ0; rw [← hEqA₀ (gP c0), hGuardMap, Functor.map_map, wireQueriesWithin_map_iff] at h1; exact h1
  have hAQ0 := answersInQ_implWhere A₀ Q_dom P hPA₀
  have hEq : Option.map Prod.fst <$> simulateQ (implWhere P) (F (gP c0)) = some <$> simulateQ (clampImplWhere P clampTag) (wireEval cm ρ) := by
    have h := congrArg (simulateQ (implWhere P)) (hEqA₀ (gP c0))
    rw [hGuardMap, simulateQ_map, simulateQ_map, simulateQ_ansGuard_run_q (implWhere P) Q_dom (fun _ => 0) A₀ hAQ0 (F (gP c0)) hGQF0,
      Functor.map_map, Functor.map_map, simulateQ_ansGuard_run_q (implWhere P) Q_dom (fun _ => 0) A₀ hAQ0
        (simulateQ (clampWire clampTag) (wireEval cm ρ)) hGQ0, simulateQ_implWhere_clampWire_eq] at h
    exact h
  have hnn : none ∉ support (simulateQ (implWhere P) (F (gP c0))) := fun hn => by
    have h1 : none ∈ support (Option.map Prod.fst <$> simulateQ (implWhere P) (F (gP c0))) := by rw [support_map]; exact ⟨none, hn, rfl⟩
    rw [hEq, support_map] at h1; obtain ⟨_, -, he⟩ := h1; cases he
  have hsufz := fun z (hz : some z ∈ support (F (gP c0))) => hsuf (time ρ) htime z.1 z.2 (hexit z hz).1 (hexit z hz).2.1 (hexit z hz).2.2
  have hPhaseEq := phase3_sim_eq (implWhere P) w RAMMacros.none p fuel snap bs hload hP (F (gP c0))
    hB1 PreS (fun z hz _ => (hsufz z hz).1) hS pc.ptr pc.len hhalt (by omega) hnn (fun z hz => (hsufz z hz).2.1) (fun z hz => (hsufz z hz).2.2.1)
  have hEvalEq : simulateQ (implWhere P) (evalRAMPhase w RAMMacros.none p fuel snap bs) =
      (fun o : Option (t.denote × RAMCfg numRegs) => (o.map fun z => (haltOut w pc.ptr pc.len (gS z.2), haltSnap w pc.ptr pc.len (gS z.2))).getD ([], RAMSnapshot.empty numRegs)) <$>
        simulateQ (implWhere P) (F (gP c0)) := by
    have hev : evalRAMPhase (spec := wireSpec I) w RAMMacros.none p fuel snap bs =
        (fun o : Option (List Bool × RAMCfg numRegs) => match o with | some (out, c) => (out, ⟨c.data, c.touched⟩) | none => ([], RAMSnapshot.empty numRegs)) <$>
          ramRunPhase (spec := wireSpec I) w RAMMacros.none p fuel snap bs := by
      unfold evalRAMPhase; rw [map_eq_bind_pure_comp]; exact bind_congr fun o => by rcases o with _ | ⟨_, _⟩ <;> rfl
    rw [hev, simulateQ_map, hPhaseEq, Functor.map_map]; congr 1; funext oz; rcases oz with _ | z <;> rfl
  exact coup_of_joint (simulateQ (implWhere P) (F (gP c0)))
    (fun z => (haltOut w pc.ptr pc.len (gS z.2), haltSnap w pc.ptr pc.len (gS z.2))) Prod.fst ([], RAMSnapshot.empty numRegs)
    hEvalEq hEq.symm (fun z hz => let hzF := Computational.Proofs.WordRAM.Compile.PhaseSim.support_simulateQ_subset (implWhere P) _ hz; ⟨(hexit z hzF).2.2, (hsufz z hzF).2.2.2⟩)

theorem runRAMHandleLoop_coup2_qIn {ιG ιW ιD : Type}
    {G' : OracleSpec ιG} {W₁ W₂ : OracleSpec ιW} {D : OracleSpec ιD}
    [BitCodec W₁.Domain] [BitCodec (Σ q : W₁.Domain, W₁.Range q)] {aOut' σ : Type}
    (wd : ℕ) (M : RAMMacros) (handleP : RAMProgram numRegs) (tStep : ℕ)
    (game : GameWireCodec G') (cAOut : WireCodec aOut')
    (impl₁ : QueryImpl (unifSpec + W₁) (OracleComp (unifSpec + D)))
    (impl₂ : QueryImpl (unifSpec + W₂) (OracleComp (unifSpec + D)))
    (hInl₁ : ∀ u, impl₁ (.inl u) = (query (spec := unifSpec + D) (.inl u) : OracleComp (unifSpec + D) (unifSpec.Range u)))
    (hInl₂ : ∀ u, impl₂ (.inl u) = (query (spec := unifSpec + D) (.inl u) : OracleComp (unifSpec + D) (unifSpec.Range u)))
    (wImpl : QueryImpl (unifSpec + G') (StateT σ (OracleComp (unifSpec + W₂))))
    (hwu : ∀ u, wImpl (.inl u) = StateT.lift (query (spec := unifSpec + W₂) (.inl u) : OracleComp (unifSpec + W₂) (unifSpec.Range u)))
    (Q_in : G'.Domain → Prop) (InvN' : ℕ → RAMSnapshot numRegs → σ → Prop)
    (hstep : ∀ n t snap s, Q_in t → InvN' (n + 1) snap s →
      Coup (fun (p : List Bool × RAMSnapshot numRegs) (q : G'.Range t × σ) => game.decR t p.1 = q.1 ∧ InvN' n p.2 q.2)
        (OptionT.lift (simulateQ impl₁ (evalRAMPhase (spec := W₁) wd M handleP tStep snap (game.encQ t))))
        (OptionT.lift (simulateQ impl₂ ((wImpl (.inr t)).run s))))
    (oa : OracleComp (unifSpec + G') aOut') :
    ∀ (n : ℕ) (snap : RAMSnapshot numRegs) (s : σ),
      IsQueryBoundP oa (fun q => q.isRight = true) n → AllGameQueries Q_in oa → InvN' n snap s →
      Coup (fun (p : aOut' × RAMSnapshot numRegs) (q : aOut' × σ) => p.1 = q.1 ∧ ∃ m ≤ n, InvN' m p.2 q.2)
        (OptionT.lift (simulateQ impl₁ (runRAMHandleLoop (W_chal := W₁) wd M handleP (fun _ => tStep) game cAOut oa n snap)))
        (OptionT.lift (simulateQ impl₂ ((simulateQ wImpl oa).run s))) := by
  induction oa using OracleComp.inductionOn with
  | pure a => intro n snap s _ _ hInv; simp only [runRAMHandleLoop, simulateQ_pure, StateT.run_pure]; exact Coup.pure ⟨rfl, n, le_rfl, hInv⟩
  | query_bind q mx ih =>
      intro n snap s hb hG hInv; rw [isQueryBoundP_query_bind_iff] at hb; simp only [AllGameQueries, construct_query_bind] at hG
      rcases q with u | t
      · rw [runRAMHandleLoop_inl]
        have hL : OptionT.lift (simulateQ impl₁ ((query (spec := unifSpec + W₁) (.inl u) : OracleComp (unifSpec + W₁) _) >>= fun x =>
            runRAMHandleLoop (W_chal := W₁) wd M handleP (fun _ => tStep) game cAOut (mx x) n snap)) =
            OptionT.lift (query (spec := unifSpec + D) (.inl u)) >>= fun x =>
              OptionT.lift (simulateQ impl₁ (runRAMHandleLoop (W_chal := W₁) wd M handleP (fun _ => tStep) game cAOut (mx x) n snap)) := by
          apply OptionT.ext; simp [OptionT.run_lift, OptionT.run_bind, simulateQ_bind, simulateQ_query, hInl₁]
        have hR : OptionT.lift (simulateQ impl₂ ((simulateQ wImpl (liftM ((unifSpec + G').query (.inl u)) >>= mx)).run s)) =
            OptionT.lift (query (spec := unifSpec + D) (.inl u)) >>= fun x =>
              OptionT.lift (simulateQ impl₂ ((simulateQ wImpl (mx x)).run s)) := by
          apply OptionT.ext; simp [OptionT.run_lift, OptionT.run_bind, simulateQ_bind, StateT.run_bind, simulateQ_query, hwu, StateT.run_lift, hInl₂]
        rw [hL, hR]
        exact (Coup.refl (OptionT.lift (query (spec := unifSpec + D) (.inl u)))).bind fun a b hab => by
          subst hab; exact ih a n snap s (by simpa using hb.2 a) (hG a) hInv
      · have hn_pos : 1 ≤ n := by
          rcases hb.1 with hF | hLt
          · exact absurd rfl hF
          · exact hLt
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel hn_pos).symm⟩
        rw [runRAMHandleLoop_inr]
        have hL : OptionT.lift (simulateQ impl₁ (evalRAMPhase (spec := W₁) wd M handleP tStep snap (game.encQ t) >>= fun p =>
            runRAMHandleLoop (W_chal := W₁) wd M handleP (fun _ => tStep) game cAOut (mx (game.decR t p.1)) m p.2)) =
            OptionT.lift (simulateQ impl₁ (evalRAMPhase (spec := W₁) wd M handleP tStep snap (game.encQ t))) >>= fun p =>
              OptionT.lift (simulateQ impl₁ (runRAMHandleLoop (W_chal := W₁) wd M handleP (fun _ => tStep) game cAOut (mx (game.decR t p.1)) m p.2)) := by
          apply OptionT.ext; simp [OptionT.run_lift, OptionT.run_bind, simulateQ_bind]
        have hR : OptionT.lift (simulateQ impl₂ ((simulateQ wImpl (liftM ((unifSpec + G').query (.inr t)) >>= mx)).run s)) =
            OptionT.lift (simulateQ impl₂ ((wImpl (.inr t)).run s)) >>= fun q =>
              OptionT.lift (simulateQ impl₂ ((simulateQ wImpl (mx q.1)).run q.2)) := by
          apply OptionT.ext; simp [OptionT.run_lift, OptionT.run_bind, simulateQ_bind, StateT.run_bind, simulateQ_query]
        rw [hL, hR]
        refine (hstep m t snap s hG.1 hInv).bind fun p q hpq => ?_
        rw [hpq.1]; exact (ih q.1 m p.2 q.2 (by simpa using hb.2 q.1) (hG.2 q.1) hpq.2).mono fun a b ⟨h1, m', hm', h2⟩ => ⟨h1, m', by omega, h2⟩

theorem evalKernel_eq2_qIn {ιG ιW ιT ιD : Type}
    {G' : OracleSpec ιG} {W₁ W₂ : OracleSpec ιW} {T' : OracleSpec ιT} {D : OracleSpec ιD}
    [BitCodec W₁.Domain] [BitCodec (Σ q : W₁.Domain, W₁.Range q)] {In aIn' aOut' Out σ : Type}
    (Rram : OracleRAMTransducer) (wd : ℕ) (M : RAMMacros)
    (ws : TransducerWireSpec G' W₁ T' In aIn' aOut' Out) (dOut : Out)
    (impl₁ : QueryImpl (unifSpec + W₁) (OracleComp (unifSpec + D)))
    (impl₂ : QueryImpl (unifSpec + W₂) (OracleComp (unifSpec + D)))
    (hInl₁ : ∀ u, impl₁ (.inl u) = (query (spec := unifSpec + D) (.inl u) : OracleComp (unifSpec + D) (unifSpec.Range u)))
    (hInl₂ : ∀ u, impl₂ (.inl u) = (query (spec := unifSpec + D) (.inl u) : OracleComp (unifSpec + D) (unifSpec.Range u)))
    (initW : OracleComp (unifSpec + W₂) (aIn' × σ))
    (wImpl : QueryImpl (unifSpec + G') (StateT σ (OracleComp (unifSpec + W₂))))
    (finW : σ → aOut' → OracleComp (unifSpec + W₂) Out)
    (hwu : ∀ u, wImpl (.inl u) = StateT.lift (query (spec := unifSpec + W₂) (.inl u) : OracleComp (unifSpec + W₂) (unifSpec.Range u)))
    (Q_in : G'.Domain → Prop) (InvN' : ℕ → RAMSnapshot Rram.r → σ → Prop) (x : In) (qFuel : ℕ)
    (hinit : Coup (fun (p : List Bool × RAMSnapshot Rram.r) (q : aIn' × σ) => ws.cAIn.decodeOut p.1 = q.1 ∧ InvN' qFuel p.2 q.2)
      (OptionT.lift (simulateQ impl₁ (evalRAMPhase (spec := W₁) wd M Rram.initP Rram.tInit (RAMSnapshot.empty Rram.r) (ws.cIn.encode x))))
      (OptionT.lift (simulateQ impl₂ initW)))
    (hstep : ∀ n t snap s, n < qFuel → Q_in t → InvN' (n + 1) snap s →
      Coup (fun (p : List Bool × RAMSnapshot Rram.r) (q : G'.Range t × σ) => ws.game.decR t p.1 = q.1 ∧ InvN' n p.2 q.2)
        (OptionT.lift (simulateQ impl₁ (evalRAMPhase (spec := W₁) wd M Rram.handleP Rram.tStep snap (ws.game.encQ t))))
        (OptionT.lift (simulateQ impl₂ ((wImpl (.inr t)).run s))))
    (hfin : ∀ n snap s b, n ≤ qFuel → InvN' n snap s →
      Coup (fun (p : List Bool × RAMSnapshot Rram.r) (o : Out) => ws.cOut.decodeOut p.1 = o)
        (OptionT.lift (simulateQ impl₁ (evalRAMPhase (spec := W₁) wd M Rram.finishP Rram.tFin snap (ws.cAOut.encode b))))
        (OptionT.lift (simulateQ impl₂ (finW s b))))
    (Adv : aIn' → OracleComp (unifSpec + G') aOut')
    (hQ : ∀ a, IsQueryBoundP (Adv a) (fun q => q.isRight = true) qFuel)
    (hG : ∀ a, AllGameQueries Q_in (Adv a)) (hRnum : Rram.r = numRegs) (hTK : Rram.tStepK = [] := by rfl) :
    simulateQ impl₁ (Rram.evalKernel wd M ws Adv x qFuel) = simulateQ impl₂ (wireRed initW wImpl finW Adv) := by
  rcases Rram with ⟨r_ram, initP, handleP, finishP, tInit, tStep, tFin, tStepK⟩
  dsimp only at hRnum hTK InvN' hinit hstep hfin ⊢; subst hRnum
  refine optionT_lift_inj dOut (Coup.eq ?_)
  have hL : OptionT.lift (simulateQ impl₁ (OracleRAMTransducer.evalKernel ⟨numRegs, initP, handleP, finishP, tInit, tStep, tFin, tStepK⟩ wd M ws Adv x qFuel)) =
      OptionT.lift (simulateQ impl₁ (evalRAMPhase (spec := W₁) wd M initP tInit (RAMSnapshot.empty numRegs) (ws.cIn.encode x))) >>= fun p =>
        OptionT.lift (simulateQ impl₁ (runRAMHandleLoop (W_chal := W₁) wd M handleP (fun _ => tStep) ws.game ws.cAOut (Adv (ws.cAIn.decodeOut p.1)) qFuel p.2)) >>= fun p' =>
        OptionT.lift (simulateQ impl₁ (evalRAMPhase (spec := W₁) wd M finishP tFin p'.2 (ws.cAOut.encode p'.1))) >>= fun p'' => pure (ws.cOut.decodeOut p''.1) := by
    apply OptionT.ext; simp [OracleRAMTransducer.evalKernel, stepFuel_nil_of hTK, OptionT.run_lift, OptionT.run_bind, simulateQ_bind]
  have hR : OptionT.lift (simulateQ impl₂ (wireRed initW wImpl finW Adv)) =
      OptionT.lift (simulateQ impl₂ initW) >>= fun q =>
        OptionT.lift (simulateQ impl₂ ((simulateQ wImpl (Adv q.1)).run q.2)) >>= fun q' =>
        OptionT.lift (simulateQ impl₂ (finW q'.2 q'.1)) >>= pure := by
    apply OptionT.ext; simp [wireRed, OptionT.run_lift, OptionT.run_bind, simulateQ_bind]
  rw [hL, hR]
  refine hinit.bind fun p q hpq => by
    rw [hpq.1]
    refine (runRAMHandleLoop_coup2_qIn wd M handleP tStep ws.game ws.cAOut impl₁ impl₂ hInl₁ hInl₂ wImpl hwu Q_in
      (fun n snap s => n ≤ qFuel ∧ InvN' n snap s)
      (fun n t snap s ht h => (hstep n t snap s (by omega) ht h.2).mono fun a b hab => ⟨hab.1, by omega, hab.2⟩)
      (Adv q.1) qFuel p.2 q.2 (hQ q.1) (hG q.1) ⟨le_rfl, hpq.2⟩).bind fun p' q' hpq' => by
      rw [hpq'.1]; obtain ⟨m, -, hm, hI⟩ := hpq'.2
      exact (hfin m p'.2 q'.2 q'.1 hm hI).bind fun _ _ h'' => Coup.pure h''

@[expose] def simPrimAdvResImpl {ι₀ ιW : Type} {S₀ : OracleSpec ι₀} {W_leaf : OracleSpec ιW}
    [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)]
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    {bS₀ : S₀.Domain → ℕ} {ansW : W_leaf.Domain → ℕ} (s0Impl : QueryImpl S₀ ProbComp)
    (hShort : ∀ (pq : S₀.Domain) (a : S₀.Range pq), a ∈ support (s0Impl pq) → ShortAnsAt S₀ bS₀ pq a) :
    QueryImpl (unifSpec + specAnsAt (S₀ + W_leaf) (ansBudgetSum bS₀ ansW)) (OracleComp (unifSpec + specAnsAt W_leaf ansW))
  | .inl u => (query (spec := unifSpec + specAnsAt W_leaf ansW) (.inl u) : OracleComp (unifSpec + specAnsAt W_leaf ansW) (unifSpec.Range u))
  | .inr (.inl pq) =>
      (fun x : { a : S₀.Range pq // a ∈ support (s0Impl pq) } =>
        (⟨x.1, (shortAnsAt_sum_inl_iff S₀ W_leaf bS₀ ansW pq x.1).2 (hShort pq x.1 x.2)⟩ :
          { a : (S₀ + W_leaf).Range (.inl pq) // ShortAnsAt (S₀ + W_leaf) (ansBudgetSum bS₀ ansW) (.inl pq) a })) <$>
        liftM (MonadAttach.attach (s0Impl pq))
  | .inr (.inr wq) =>
      (fun a : { x : W_leaf.Range wq // ShortAnsAt W_leaf ansW wq x } =>
        (⟨a.1, (shortAnsAt_sum_inr_iff S₀ W_leaf bS₀ ansW wq a.1).2 a.2⟩ :
          { x : (S₀ + W_leaf).Range (.inr wq) // ShortAnsAt (S₀ + W_leaf) (ansBudgetSum bS₀ ansW) (.inr wq) x })) <$>
        (query (spec := unifSpec + specAnsAt W_leaf ansW) (.inr wq) : OracleComp (unifSpec + specAnsAt W_leaf ansW) ((specAnsAt W_leaf ansW).Range wq))

theorem restrictAnsAt_simPrimAdv_factor {ι₀ ιW : Type} {S₀ : OracleSpec ι₀} {W_leaf : OracleSpec ιW}
    [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)]
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    {bS₀ : S₀.Domain → ℕ} {ansW : W_leaf.Domain → ℕ} (s0Impl : QueryImpl S₀ ProbComp)
    (hShort : ∀ (pq : S₀.Domain) (a : S₀.Range pq), a ∈ support (s0Impl pq) → ShortAnsAt S₀ bS₀ pq a)
    {α : Type} (X : OracleComp (unifSpec + (S₀ + W_leaf)) α) :
    simulateQ (restrictAnsAt (spec := W_leaf) ansW) (simulateQ (simPrimAdv s0Impl W_leaf) X) =
      simulateQ (simPrimAdvResImpl s0Impl hShort) (simulateQ (restrictAnsAt (spec := S₀ + W_leaf) (ansBudgetSum bS₀ ansW)) X) := by
  have hSub := fun {β : Type} (u : ProbComp β) => simulateQ_liftM_coins_eq (restrictAnsAt (spec := W_leaf) ansW) (fun _ => rfl) u
  induction X using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind q mx ih =>
      rcases q with u | (pq | wq)
      · simp [simPrimAdv, restrictAnsAt, simPrimAdvResImpl]; exact bind_congr fun r => ih r
      · conv_lhs =>
          simp only [simulateQ_bind, simulateQ_spec_query, simPrimAdv]
          rw [← WeaklyLawfulMonadAttach.map_attach (x := s0Impl pq), liftM_map, simulateQ_map]
          simp only [map_eq_bind_pure_comp, bind_assoc, hSub, Function.comp_def, pure_bind]
        conv_rhs => simp [restrictAnsAt, simPrimAdvResImpl]
        exact bind_congr fun x => ih x.1
      · conv_lhs => simp [simPrimAdv, restrictAnsAt]
        conv_rhs => simp [restrictAnsAt, simPrimAdvResImpl]
        exact bind_congr fun a => ih a.1

@[expose] def wireIsoWhereImpl {ιS ιS' : Type} {S : OracleSpec ιS} {S' : OracleSpec ιS'}
    [BitCodec S.Domain] [BitCodec (Σ q : S.Domain, S.Range q)]
    [BitCodec S'.Domain] [BitCodec (Σ q : S'.Domain, S'.Range q)] (e : WireIso S S') (ansB : S'.Domain → ℕ) :
    QueryImpl (unifSpec + specWhere S (ShortAnsAt S (ansB ∘ e.toQ))) (OracleComp (unifSpec + specAnsAt S' ansB))
  | .inl u => (query (spec := unifSpec + specAnsAt S' ansB) (.inl u) : OracleComp (unifSpec + specAnsAt S' ansB) (unifSpec.Range u))
  | .inr q =>
      (fun a : { y : S'.Range (e.toQ q) // ShortAnsAt S' ansB (e.toQ q) y } =>
        (⟨e.ansBack q a.1, (shortAnsAt_wireIso_iff e ansB q a.1).1 a.2⟩ : { y : S.Range q // ShortAnsAt S (ansB ∘ e.toQ) q y })) <$>
        (query (spec := unifSpec + specAnsAt S' ansB) (.inr (e.toQ q)) : OracleComp (unifSpec + specAnsAt S' ansB) ((specAnsAt S' ansB).Range (e.toQ q)))

theorem restrictAnsAt_comp_wireIso_eq {ιS ιS' : Type} {S : OracleSpec ιS} {S' : OracleSpec ιS'}
    [BitCodec S.Domain] [BitCodec (Σ q : S.Domain, S.Range q)]
    [BitCodec S'.Domain] [BitCodec (Σ q : S'.Domain, S'.Range q)] (e : WireIso S S') (ansB : S'.Domain → ℕ) :
    restrictAnsAt (spec := S') ansB ∘ₛ e.impl = wireIsoWhereImpl e ansB ∘ₛ implWhere (ShortAnsAt S (ansB ∘ e.toQ)) := by
  funext qy; rcases qy with u | q <;> simp [WireIso.impl, restrictAnsAt, implWhere, wireIsoWhereImpl, Functor.map_map]

@[expose] def chalClampSpecImpl {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (hw0 : 0 < w) {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    {I_chal : Iface (atomicSig ℓ Pt) (unifSpec + W)} (wb : WireBij W I_chal) (ansG_out : W.Domain → ℕ)
    (clFn : let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I_chal w hw0
      let J_re := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I_chal) f
      (g : J_re.Tag) → (J_re.dom g).denote → (J_re.cod g).denote → (J_re.cod g).denote) :
    QueryImpl (unifSpec + W) (OracleComp (unifSpec + specAnsAt W ansG_out))
  | .inl u => (query (spec := unifSpec + specAnsAt W ansG_out) (.inl u) : OracleComp (unifSpec + specAnsAt W ansG_out) (unifSpec.Range u))
  | .inr gq =>
      let gx := wb.ofQ gq
      (fun s : { a : W.Range gq // ShortAnsAt W ansG_out gq a } =>
        (wb.toQ_ofQ gq) ▸ wb.ansFwd gx.1 gx.2 (clFn (.inr (.inr gx.1)) gx.2 (wb.ansBack gx.1 gx.2 ((wb.toQ_ofQ gq).symm ▸ s.1)))) <$>
        (query (spec := unifSpec + specAnsAt W ansG_out) (.inr gq) : OracleComp (unifSpec + specAnsAt W ansG_out) ((specAnsAt W ansG_out).Range gq))

theorem simPrimAdv_clamp_comp_eq {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (hw0 : 0 < w) {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    {I_chal : Iface (atomicSig ℓ Pt) (unifSpec + W)} (wb : WireBij W I_chal)
    (hFwdU : ∀ u, I_chal.fwdU u = (liftM ((unifSpec + W).query (.inl u)) : OracleComp (unifSpec + W) (unifSpec.Range u)))
    {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ} (ansG_out : W.Domain → ℕ)
    (hPrimShort : ∀ pq a, a ∈ support ((SessPrimArgs.mk C K Dh encPt encT decT lam).impl pq) →
      ShortAnsAt (sessPrimSpec ℓ Pt) bPrim pq a) :
    let P : SessPrimArgs ℓ Pt := ⟨C, K, Dh, encPt, encT, decT, lam⟩
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I_chal w hw0
    let J_re := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I_chal) f
    let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I_chal w hw0 wb
    letI := BR.domCodec; letI := BR.pairCodec; let e := WireIso.ofBij BR
    let ansB := ansBudgetSum bPrim ansG_out; let P_short := ShortAnsAt (wireSpec J_re) (ansB ∘ e.toQ)
    ∀ (clFn : (g : J_re.Tag) → (J_re.dom g).denote → (J_re.cod g).denote → (J_re.cod g).denote),
      (∀ g x' a, isNonChalTag g → clFn g x' a = a) →
      (simPrimAdvResImpl P.impl hPrimShort ∘ₛ (wireIsoWhereImpl e ansB ∘ₛ clampImplWhere P_short clFn)) =
      (chalClampSpecImpl hw0 C K Dh encPt encT decT lam wb ansG_out clFn ∘ₛ (P.simAdv W ∘ₛ wireBridge J_re)) := by
  intro P f J_re BR; let _ := BR.domCodec; let _ := BR.pairCodec; intro e ansB P_short clFn hIdNonChal
  let B0 := sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I_chal wb
  let chalCl := chalClampSpecImpl hw0 C K Dh encPt encT decT lam wb ansG_out clFn
  let S_W := unifSpec + specAnsAt W ansG_out
  have hSubCoins := fun {β : Type} (u : ProbComp β) => simulateQ_liftM_coins_eq chalCl (fun _ => rfl) u
  have hAttach : ∀ {α : Type} (m : ProbComp α), (liftM m : OracleComp S_W α) = Subtype.val <$> liftM (MonadAttach.attach m) :=
    fun m => by rw [← liftM_map, WeaklyLawfulMonadAttach.map_attach]
  funext qy; rcases qy with u | ⟨g', x'⟩
  · have hJ_u : J_re.fwdU u = (query (spec := unifSpec + (sessPrimSpec ℓ Pt + W)) (.inl u) : OracleComp _ _) := by
      change simulateQ (TEmbed.mid (sessPrimSpec ℓ Pt) W).impl (I_chal.fwdU u) = _; rw [hFwdU, simulateQ_spec_query]; rfl
    simp [clampImplWhere, wireIsoWhereImpl, simPrimAdvResImpl, wireBridge, hJ_u, SessPrimArgs.simAdv, chalClampSpecImpl]
  · have hLHS : (simPrimAdvResImpl P.impl hPrimShort ∘ₛ (wireIsoWhereImpl e ansB ∘ₛ clampImplWhere P_short clFn)) (.inr ⟨g', x'⟩) =
        (simulateQ (simPrimAdvResImpl P.impl hPrimShort) (query (spec := unifSpec + specAnsAt (sessPrimSpec ℓ Pt + W) ansB) (.inr (e.toQ ⟨g', x'⟩))) >>=
          fun a => pure (clFn g' x' (e.ansBack ⟨g', x'⟩ a.1))) := by
      rw [QueryImpl.apply_compose, QueryImpl.apply_compose]
      change simulateQ (simPrimAdvResImpl P.impl hPrimShort) (simulateQ (wireIsoWhereImpl e ansB)
        (liftM ((unifSpec + specWhere (wireSpec J_re) P_short).query (.inr ⟨g', x'⟩)) >>= fun sub => pure (clFn g' x' sub.1))) = _
      rw [simulateQ_bind, simulateQ_spec_query, simulateQ_bind]
      change (simulateQ (simPrimAdvResImpl P.impl hPrimShort)
        ((fun a : { y : (sessPrimSpec ℓ Pt + W).Range (e.toQ ⟨g', x'⟩) // ShortAnsAt (sessPrimSpec ℓ Pt + W) ansB (e.toQ ⟨g', x'⟩) y } =>
          (⟨e.ansBack ⟨g', x'⟩ a.1, (shortAnsAt_wireIso_iff e ansB ⟨g', x'⟩ a.1).1 a.2⟩ : { y : (wireSpec J_re).Range ⟨g', x'⟩ // P_short ⟨g', x'⟩ y })) <$>
          (query (spec := unifSpec + specAnsAt (sessPrimSpec ℓ Pt + W) ansB) (.inr (e.toQ ⟨g', x'⟩)) : OracleComp _ _)) >>=
        fun sub => simulateQ (simPrimAdvResImpl P.impl hPrimShort) (pure (clFn g' x' sub.1))) = _
      rw [simulateQ_map, map_eq_bind_pure_comp, bind_assoc]
      exact bind_congr fun a => by rw [Function.comp_apply, pure_bind, simulateQ_pure]
    have hRHS : (chalCl ∘ₛ (P.simAdv W ∘ₛ wireBridge J_re)) (.inr ⟨g', x'⟩) =
        (simulateQ chalCl (P.simAdv W (J_re.enc g' x')) >>= fun a => pure (J_re.dec g' x' a)) := by
      rw [QueryImpl.apply_compose, QueryImpl.apply_compose]
      change simulateQ chalCl (simulateQ (P.simAdv W) (J_re.dec g' x' <$> liftM ((unifSpec + (sessPrimSpec ℓ Pt + W)).query (J_re.enc g' x')))) = _
      rw [simulateQ_map, simulateQ_spec_query, simulateQ_map, map_eq_bind_pure_comp]; rfl
    rw [hLHS, hRHS]
    have hPrimCase : ∀ (hnc : isNonChalTag g') (pq : SessPrimQuery ℓ Pt), B0.toQ g' x' = .inl pq →
        (simulateQ (simPrimAdvResImpl P.impl hPrimShort) (query (spec := unifSpec + specAnsAt (sessPrimSpec ℓ Pt + W) ansB) (.inr (e.toQ ⟨g', x'⟩))) >>=
          fun a => pure (clFn g' x' (e.ansBack ⟨g', x'⟩ a.1))) =
        (simulateQ chalCl (P.simAdv W (J_re.enc g' x')) >>= fun a => pure (J_re.dec g' x' a)) := fun hnc pq hpq => by
      have heq_toQ : e.toQ ⟨g', x'⟩ = B0.toQ g' x' := rfl
      have heq_back : HEq (e.ansBack ⟨g', x'⟩) (B0.ansBack g' x') := HEq.rfl
      have henc : J_re.enc g' x' = .inr (B0.toQ g' x') := B0.enc_eq g' x'
      have hdec : HEq (J_re.dec g' x') (B0.ansBack g' x') := B0.dec_heq g' x'
      revert heq_back hdec; generalize e.ansBack ⟨g', x'⟩ = eb; generalize J_re.dec g' x' = jd
      revert eb jd; rw [heq_toQ, henc]; intro eb jd heb hjd; cases heb; cases hjd
      generalize B0.ansBack g' x' = ansB0; revert ansB0; rw [hpq]; intro ansB0
      rw [simulateQ_HasQuery_query]
      change (((fun x : { a : (sessPrimSpec ℓ Pt).Range pq // a ∈ support (P.impl pq) } =>
          (⟨x.1, (shortAnsAt_sum_inl_iff (sessPrimSpec ℓ Pt) W bPrim ansG_out pq x.1).2 (hPrimShort pq x.1 x.2)⟩ :
            { a : (sessPrimSpec ℓ Pt + W).Range (.inl pq) // ShortAnsAt (sessPrimSpec ℓ Pt + W) ansB (.inl pq) a })) <$>
          liftM (MonadAttach.attach (P.impl pq))) >>= fun a => pure (clFn g' x' (ansB0 a.1))) =
        (simulateQ chalCl (liftM (P.impl pq)) >>= fun a => pure (ansB0 a))
      rw [hSubCoins, hAttach (P.impl pq), map_eq_bind_pure_comp, map_eq_bind_pure_comp, bind_assoc, bind_assoc]
      exact bind_congr fun x => (pure_bind _ _).trans ((congrArg pure (hIdNonChal g' x' (ansB0 x.1) hnc)).trans (pure_bind x.1 (fun a => pure (ansB0 a))).symm)
    rcases g' with g₁ | (g₂ | g₀)
    · exact let ⟨pq, _, hpq⟩ := sessBase_toQ_inl_op (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) wb g₁ x'; hPrimCase trivial pq hpq
    · exact hPrimCase trivial ⟨.samplePt, ()⟩ (sessBase_toQ_smp_op (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) wb g₂ x').2
    · have henc : J_re.enc (.inr (.inr g₀)) x' = .inr (.inr (wb.toQ g₀ x')) := by
        change (TEmbed.mid (sessPrimSpec ℓ Pt) W).emb (I_chal.enc g₀ x') = _; rw [wb.enc_eq g₀ x']; rfl
      have hdec : HEq (J_re.dec (.inr (.inr g₀)) x') (wb.ansBack g₀ x') := B0.dec_heq (.inr (.inr g₀)) x'
      have heq_toQ : e.toQ ⟨.inr (.inr g₀), x'⟩ = .inr (wb.toQ g₀ x') := rfl
      have heq_back : HEq (e.ansBack ⟨.inr (.inr g₀), x'⟩) (wb.ansBack g₀ x') := HEq.rfl
      revert heq_back hdec; generalize e.ansBack ⟨.inr (.inr g₀), x'⟩ = eb; generalize J_re.dec (.inr (.inr g₀)) x' = jd
      revert eb jd; rw [heq_toQ, henc]; intro eb jd heb hjd; cases heb; cases hjd
      rw [simulateQ_HasQuery_query, show P.simAdv W (.inr (.inr (wb.toQ g₀ x'))) = (query (spec := unifSpec + W) (.inr (wb.toQ g₀ x')) : OracleComp _ _) by simp [SessPrimArgs.simAdv], simulateQ_HasQuery_query]
      change (((fun a : { x : W.Range (wb.toQ g₀ x') // ShortAnsAt W ansG_out (wb.toQ g₀ x') x } =>
          (⟨a.1, (shortAnsAt_sum_inr_iff (sessPrimSpec ℓ Pt) W bPrim ansG_out (wb.toQ g₀ x') a.1).2 a.2⟩ :
            { x : (sessPrimSpec ℓ Pt + W).Range (.inr (wb.toQ g₀ x')) // ShortAnsAt (sessPrimSpec ℓ Pt + W) ansB (.inr (wb.toQ g₀ x')) x })) <$>
          (query (spec := S_W) (.inr (wb.toQ g₀ x')) : OracleComp S_W _)) >>= fun a => pure (clFn (.inr (.inr g₀)) x' (wb.ansBack g₀ x' a.1))) =
        (((fun s : { a : W.Range (wb.toQ g₀ x') // ShortAnsAt W ansG_out (wb.toQ g₀ x') a } =>
          (wb.toQ_ofQ (wb.toQ g₀ x')) ▸ wb.ansFwd (wb.ofQ (wb.toQ g₀ x')).1 (wb.ofQ (wb.toQ g₀ x')).2
            (clFn (.inr (.inr (wb.ofQ (wb.toQ g₀ x')).1)) (wb.ofQ (wb.toQ g₀ x')).2
              (wb.ansBack (wb.ofQ (wb.toQ g₀ x')).1 (wb.ofQ (wb.toQ g₀ x')).2 ((wb.toQ_ofQ (wb.toQ g₀ x')).symm ▸ s.1)))) <$>
          (query (spec := S_W) (.inr (wb.toQ g₀ x')) : OracleComp S_W _)) >>= fun a => pure (wb.ansBack g₀ x' a))
      rw [map_eq_bind_pure_comp, map_eq_bind_pure_comp, bind_assoc, bind_assoc]
      refine bind_congr fun s => by
        rw [Function.comp_apply, Function.comp_apply, pure_bind, pure_bind]; refine congrArg pure ?_
        have h1 : ∀ (gx : Σ g₁ : I_chal.Tag, (I_chal.dom g₁).denote) (hgx : gx = ⟨g₀, x'⟩) (hq : wb.toQ gx.1 gx.2 = wb.toQ g₀ x'),
            wb.ansBack g₀ x' (hq ▸ wb.ansFwd gx.1 gx.2 (clFn (.inr (.inr gx.1)) gx.2 (wb.ansBack gx.1 gx.2 (hq.symm ▸ s.1)))) =
            clFn (.inr (.inr g₀)) x' (wb.ansBack g₀ x' s.1) := by
          rintro ⟨g₁, x₁⟩ hgx hq; cases hgx; rw [Subsingleton.elim hq rfl]; exact wb.back_fwd g₀ x' _
        exact (h1 (wb.ofQ (wb.toQ g₀ x')) (wb.ofQ_toQ g₀ x') (wb.toQ_ofQ (wb.toQ g₀ x'))).symm

theorem isQueryBoundP_chalClampSpecImpl {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hw0 : 0 < w)
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    {I_chal : Iface (atomicSig ℓ Pt) (unifSpec + W)} (wb : WireBij W I_chal) (ansG_out : W.Domain → ℕ)
    (clFn : let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I_chal w hw0
      let J_re := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I_chal) f
      (g : J_re.Tag) → (J_re.dom g).denote → (J_re.cod g).denote → (J_re.cod g).denote)
    {α : Type} (oa : OracleComp (unifSpec + W) α) {qOut : ℕ}
    (hSim : IsQueryBoundP oa (fun qy => qy.isRight = true) qOut) :
    IsQueryBoundP (simulateQ (chalClampSpecImpl hw0 C K Dh encPt encT decT lam wb ansG_out clFn) oa)
      (fun qy => qy.isRight = true) qOut :=
  isQueryBoundP_simulateQ_one_right (chalClampSpecImpl hw0 C K Dh encPt encT decT lam wb ansG_out clFn)
    (fun u => isQueryBoundP_unif_query u) (fun gq => isQueryBoundP_map_right_query gq _) _ hSim

theorem desSerOKG_mono_gsupp {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {w : ℕ} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool} {Ans : AnsPred I}
    {pc : PhaseCode} {p : RAMProgram numRegs} {lB tB : ℕ} {snap : RAMSnapshot numRegs}
    {bs : List Bool} {Γ : List (Ty S)} {t : Ty S} {cm : Comp O I Γ t} {ρ : Env Γ} {β : Type}
    {m : t.denote → β} {Rel₁ Rel₂ : List Bool × RAMSnapshot numRegs → β → Prop}
    (h : DesSerOKG I w M enc Ans pc p lB tB snap bs cm ρ m Rel₁)
    (hImp : ∀ outSnap v, v ∈ gsupp I Ans (wireEval cm ρ) → Rel₁ outSnap (m v) → Rel₂ outSnap (m v)) :
    DesSerOKG I w M enc Ans pc p lB tB snap bs cm ρ m Rel₂ := by
  obtain ⟨c0, tP, tS, hw, gP, gS, hb, PreS, h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨c0, tP, tS, hw, gP, gS, hb, PreS, h1, h2, h3, h4, h5, h6, fun tm htm v c' hpc hfd hv =>
    let ⟨a1, a2, a3, a4⟩ := h7 tm htm v c' hpc hfd hv; ⟨a1, a2, a3, hImp _ v hv a4⟩⟩

/-- Polymorphic clamped `hQOutSem` closer given per-phase `DesSerOKG` bundles and `GenClampOKC`
witnesses (`Fig8G` and `Fig8DFG` hops targeting `FsG Pt ℓ` or other clamped challenger games). -/
theorem clamped_sess_hQOutSem_of_desSer {ℓ w q qOut : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {κ ιW : Type} {G_in : OracleSpec κ} {W : OracleSpec ιW}
    [BitCodec G_in.Domain] [BitCodec (Σ t : G_in.Domain, G_in.Range t)] [OracleRangeCodec G_in]
    [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)] [OracleRangeCodec W]
    {Cd : GameCodec (atomicSig ℓ Pt) G_in} (hWin : RAMWordWindow w)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    {I_chal : Iface (atomicSig ℓ Pt) (unifSpec + W)} (wb : WireBij W I_chal)
    (hFwdU : ∀ u, I_chal.fwdU u = (liftM ((unifSpec + W).query (.inl u)) : OracleComp (unifSpec + W) (unifSpec.Range u)))
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I_chal))
    {primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp}
    (hPrim : primImpl = (SessPrimArgs.mk C K Dh encPt encT decT lam).impl)
    {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ} {ansG_out : W.Domain → ℕ}
    (R_dyn : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I_chal) G_in Cd (dynInTy .unit) .unit .bool .bool)
    (cc : CodecCode (atomicSig ℓ Pt)) (FB HB dst xI xS xF Δ : ℕ)
    (Q_in : G_in.Domain → Prop) (qMax : ℕ) (qPredIn : G_in.Domain → Prop) (hPredToQIn : ∀ t, qPredIn t → Q_in t)
    (T : OracleRAMTransducer)
    (hTeq :
      let hw0 := pos_of_ramWordWindow hWin
      let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I_chal w hw0
      let E := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
      let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
      let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I_chal (fig8ToSessOps K decT R_dyn))
      let rc_re := nativeRC E EC_re R_re cc FB HB dst xI xS xF
      T = compileRedB 35 w E EC_re R_re rc_re)
    (hCoupData : ∀ (idA idB : IdentityKey),
      let hw0 := pos_of_ramWordWindow hWin
      let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I_chal w hw0
      let J_re := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I_chal) f
      let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I_chal w hw0 wb
      letI := BR.domCodec; letI := BR.pairCodec; let e := WireIso.ofBij BR
      let E := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
      let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
      let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I_chal (fig8ToSessOps K decT R_dyn))
      let rc_re := nativeRC E EC_re R_re cc FB HB dst xI xS xF
      let P_short := ShortAnsAt (wireSpec J_re) (ansBudgetSum bPrim ansG_out ∘ e.toQ)
      ∃ (Ans A₀ : AnsPred J_re)
        (clFn : (g : J_re.Tag) → (J_re.dom g).denote → (J_re.cod g).denote → (J_re.cod g).denote)
        (Reach_dyn : ℕ → R_re.σ.denote → Prop)
        (XI : Env [dynInTy .unit] → ℕ) (XS : Env [R_re.σ, Cd.Q] → ℕ) (XF : Env [R_re.σ, .bool] → ℕ),
        (∀ g x' a, isNonChalTag g → clFn g x' a = a) ∧
        (∀ g x' a, P_short ⟨g, x'⟩ a → A₀ g x' a) ∧
        (∀ g x' a, A₀ g x' a → Ans g x' (clFn g x' a)) ∧
        GenClampOKC A₀ clFn w (aEnc ℓ Pt) Ans 35 (Computational.Proofs.WordRAM.Compile.CompCompile.compileComp w E EC_re R_re.init)
          (Computational.Proofs.WordRAM.Compile.CompCompile.compLen E EC_re R_re.init) (Computational.Proofs.WordRAM.Compile.CompCompile.compReq E EC_re R_re.init) XI R_re.init ∧
        GenClampOKC A₀ clFn w (aEnc ℓ Pt) Ans 35 (Computational.Proofs.WordRAM.Compile.CompCompile.compileComp w E EC_re R_re.handle)
          (Computational.Proofs.WordRAM.Compile.CompCompile.compLen E EC_re R_re.handle) (Computational.Proofs.WordRAM.Compile.CompCompile.compReq E EC_re R_re.handle) XS R_re.handle ∧
        GenClampOKC A₀ clFn w (aEnc ℓ Pt) Ans 35 (Computational.Proofs.WordRAM.Compile.CompCompile.compileComp w E EC_re R_re.finish)
          (Computational.Proofs.WordRAM.Compile.CompCompile.compLen E EC_re R_re.finish) (Computational.Proofs.WordRAM.Compile.CompCompile.compReq E EC_re R_re.finish) XF R_re.finish ∧
        XI (.cons ((idA, idB), ()) .nil) ≤ xI ∧
        compFitsW w (aEnc ℓ Pt) Ans R_re.init (.cons ((idA, idB), ()) .nil) ∧
        (∀ v ∈ gsupp J_re Ans (wireEval R_re.init (.cons ((idA, idB), ()) .nil)), Reach_dyn q v.2) ∧
        DesSerOKG J_re w RAMMacros.none (aEnc ℓ Pt) Ans rc_re.init (Computational.Proofs.WordRAM.Compile.CompileRed.compilePhase w E EC_re rc_re.init R_re.init)
          (Computational.Proofs.WordRAM.Compile.CompCompile.compLen E EC_re R_re.init) (35 * R_re.init.cost + xI) (RAMSnapshot.empty numRegs)
          (BitCodec.encode ((idA, idB), ())) R_re.init (.cons ((idA, idB), ()) .nil) id (fun p v => (() = v.1) ∧ InvN w (aEnc ℓ Pt) HB Δ q R_re.σ q p.2 v.2) ∧
        (∀ k t snap s, k < q → Q_in t → InvN w (aEnc ℓ Pt) HB Δ q R_re.σ (k + 1) snap s → Reach_dyn (k + 1) s →
          XS (.cons s (.cons (Cd.qenc t) .nil)) ≤ xS ∧
          compFitsW w (aEnc ℓ Pt) Ans R_re.handle (.cons s (.cons (Cd.qenc t) .nil)) ∧
          (∀ v ∈ gsupp J_re Ans (wireEval R_re.handle (.cons s (.cons (Cd.qenc t) .nil))), Reach_dyn k v.2) ∧
          DesSerOKG J_re w RAMMacros.none (aEnc ℓ Pt) Ans rc_re.step (Computational.Proofs.WordRAM.Compile.CompileRed.compilePhase w E EC_re rc_re.step R_re.handle)
            (Computational.Proofs.WordRAM.Compile.CompCompile.compLen E EC_re R_re.handle) (35 * R_re.handle.cost + xS) snap (BitCodec.encode t) R_re.handle
            (.cons s (.cons (Cd.qenc t) .nil)) id (fun p v => (gameOf G_in).decR t p.1 = Cd.rdec t v.1 ∧ InvN w (aEnc ℓ Pt) HB Δ q R_re.σ k p.2 v.2)) ∧
        (∀ k snap s b, k ≤ q → InvN w (aEnc ℓ Pt) HB Δ q R_re.σ k snap s → Reach_dyn k s →
          XF (.cons s (.cons b .nil)) ≤ xF ∧
          compFitsW w (aEnc ℓ Pt) Ans R_re.finish (.cons s (.cons b .nil)) ∧
          DesSerOKG J_re w RAMMacros.none (aEnc ℓ Pt) Ans rc_re.fin (Computational.Proofs.WordRAM.Compile.CompileRed.compilePhase w E EC_re rc_re.fin R_re.finish)
            (Computational.Proofs.WordRAM.Compile.CompCompile.compLen E EC_re R_re.finish) (35 * R_re.finish.cost + xF) snap (BitCodec.encode b) R_re.finish
            (.cons s (.cons b .nil)) id (fun p o => (_root_.MainSecurity.RAMBound.nativeWire false).decodeOut p.1 = o)))
    (hEvalQOut : ∀ (idA idB : IdentityKey) (X : OracleComp (unifSpec + G_in) Bool),
      IsQueryBoundP X (fun qy => qy.isRight = true) q →
      IsQueryBoundP ((fig8ToSessOps K decT R_dyn).eval (fun _ => X) ((idA, idB), ())) (fun qy => qy.isRight = true) qOut) :
    (∀ pq a, a ∈ support (primImpl pq) → ShortAnsAt (sessPrimSpec ℓ Pt) bPrim pq a) →
    ∀ (A : Unit → OracleComp (unifSpec + G_in) Bool),
      (∀ a, IsQueryBoundP (A a) (fun qy => qy.isRight = true) q) →
      (∀ a, AllGameQueriesWhere qMax qPredIn (A a)) →
      ∀ (x dIn : (IdentityKey × IdentityKey) × Unit), (BitCodec.encode x).length ≤ 4096 →
        IsQueryBoundP
          (simulateQ (restrictAnsAt (spec := W) ansG_out)
            (simulateQ (simPrimAdv primImpl W)
              (T.evalKernel w RAMMacros.none (advWire ℓ Pt W (gameOf G_in) dIn ()) A x q)))
          (fun qy => qy.isRight = true) qOut := by
  subst hPrim; intro hPrimShort A hQA hFitA ⟨⟨idA, idB⟩, ⟨⟩⟩ dIn _
  let hw0 := pos_of_ramWordWindow hWin
  let P : SessPrimArgs ℓ Pt := ⟨C, K, Dh, encPt, encT, decT, lam⟩
  let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I_chal w hw0
  let J_re := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I_chal) f
  let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I_chal w hw0 wb
  let _ := BR.domCodec; let _ := BR.pairCodec; let e := WireIso.ofBij BR
  let E := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
  let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
  let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I_chal (fig8ToSessOps K decT R_dyn))
  let rc_re := nativeRC E EC_re R_re cc FB HB dst xI xS xF
  let ansB := ansBudgetSum bPrim ansG_out; let P_short := ShortAnsAt (wireSpec J_re) (ansB ∘ e.toQ)
  let T_re := compileRedB 35 w E EC_re R_re rc_re
  let wt0 := advWire ℓ Pt W (gameOf G_in) ((defaultIdKey, defaultIdKey), ()) ()
  let ws := wt0.withBridge (wireBridgeT J_re)
  obtain ⟨Ans, A₀, clFn, Reach_dyn, XI, XS, XF, hIdNonChal, hPA₀, hA_clamp,
    hClampI, hClampS, hClampF, hXI_le, hFitsI, hReachI, hDSGI, hStepAll, hFinAll⟩ := hCoupData idA idB
  have hKerCoup : simulateQ (implWhere P_short) (T_re.evalKernel w RAMMacros.none ws A ((idA, idB), ()) q) =
      simulateQ (clampImplWhere P_short clFn) (wireRedR R_re A ((idA, idB), ())) := by
    refine evalKernel_eq2_qIn T_re w RAMMacros.none ws false (implWhere P_short) (clampImplWhere P_short clFn)
      (fun _ => rfl) (fun _ => rfl) (wireEval R_re.init (.cons ((idA, idB), ()) .nil)) (wireHandlerImpl R_re.handle)
      (fun s b => wireEval R_re.finish (.cons s (.cons b .nil))) (fun _ => rfl)
      Q_in (fun n snap s => InvN w (aEnc ℓ Pt) HB Δ q R_re.σ n snap s ∧ Reach_dyn n s) ((idA, idB), ()) q ?_ ?_ ?_
      A hQA (fun a => allGameQueries_of_where hPredToQIn (hFitA a)) rfl rfl
    · exact (phase_clamp_coup w (aEnc ℓ Pt) Ans A₀ clFn (fun _ _ => True) P_short rc_re.init R_re.init hClampI le_rfl
        (35 * R_re.init.cost + xI) T_re.tInit (by dsimp [T_re, compileRedB, mkTransducer, phaseFuel]; exact le_rfl)
        (RAMSnapshot.empty numRegs) (BitCodec.encode ((idA, idB), ())) (.cons ((idA, idB), ()) .nil) (Nat.add_le_add_left hXI_le _)
        id _ hFitsI hDSGI (fun g x' a _ hS => hPA₀ g x' a hS) (fun g x' a _ ha => hA_clamp g x' a ha) (compQFit_true Ans R_re.init _)).mono
        fun _ v ⟨hv, _, hinv⟩ => ⟨rfl, hinv, hReachI v hv⟩
    · intro n t snap s hn ht ⟨hinv, hR⟩
      obtain ⟨hXS_le, hFitsS, hReachS, hDSGS⟩ := hStepAll n t snap s hn ht hinv hR
      have hC2 := (phase_clamp_coup w (aEnc ℓ Pt) Ans A₀ clFn (fun _ _ => True) P_short rc_re.step R_re.handle hClampS le_rfl
        (35 * R_re.handle.cost + xS) T_re.tStep (by dsimp [T_re, compileRedB, mkTransducer, phaseFuel]; exact le_rfl)
        snap (BitCodec.encode t) (.cons s (.cons (Cd.qenc t) .nil)) (Nat.add_le_add_left hXS_le _) id _ hFitsS hDSGS
        (fun g x' a _ hS => hPA₀ g x' a hS) (fun g x' a _ ha => hA_clamp g x' a ha) (compQFit_true Ans R_re.handle _)).map
        (f := id) (g := fun v : Cd.R.denote × R_re.σ.denote => (Cd.rdec t v.1, v.2))
        (R' := fun (p : List Bool × RAMSnapshot numRegs) (qv : G_in.Range t × R_re.σ.denote) =>
          ws.game.decR t p.1 = qv.1 ∧ (InvN w (aEnc ℓ Pt) HB Δ q R_re.σ n p.2 qv.2 ∧ Reach_dyn n qv.2))
        (fun _ v ⟨hv, hdec, hinv'⟩ => ⟨hdec, hinv', hReachS v hv⟩)
      have hMapR : ((fun v => (Cd.rdec t v.1, v.2)) <$> OptionT.lift (simulateQ (clampImplWhere P_short clFn) (wireEval R_re.handle (.cons s (.cons (Cd.qenc t) .nil))))) =
          OptionT.lift (simulateQ (clampImplWhere P_short clFn) (((wireHandlerImpl R_re.handle) (.inr t)).run s)) := by
        apply OptionT.ext; simp [wireHandlerImpl, StateT.run_mk, OptionT.run_lift, OptionT.run_map, simulateQ_map, Functor.map_map]
      rw [id_map, hMapR] at hC2; exact hC2
    · intro n snap s b hn ⟨hinv, hR⟩
      obtain ⟨hXF_le, hFitsF, hDSGF⟩ := hFinAll n snap s b hn hinv hR
      exact (phase_clamp_coup w (aEnc ℓ Pt) Ans A₀ clFn (fun _ _ => True) P_short rc_re.fin R_re.finish hClampF le_rfl
        (35 * R_re.finish.cost + xF) T_re.tFin (by dsimp [T_re, compileRedB, mkTransducer, phaseFuel]; exact le_rfl)
        snap (BitCodec.encode b) (.cons s (.cons b .nil)) (Nat.add_le_add_left hXF_le _) id _ hFitsF hDSGF
        (fun g x' a _ hS => hPA₀ g x' a hS) (fun g x' a _ ha => hA_clamp g x' a ha) (compQFit_true Ans R_re.finish _)).mono fun _ _ ⟨_, hdec⟩ => hdec
  have hInnerEq : simulateQ (restrictAnsAt ansB) (simulateQ e.impl (T_re.evalKernel w RAMMacros.none ws A ((idA, idB), ()) q)) =
      simulateQ (wireIsoWhereImpl e ansB ∘ₛ clampImplWhere P_short clFn) (wireRedR R_re A ((idA, idB), ())) := by
    rw [← QueryImpl.simulateQ_compose, restrictAnsAt_comp_wireIso_eq e ansB, QueryImpl.simulateQ_compose, hKerCoup, ← QueryImpl.simulateQ_compose]
  rw [show T.evalKernel w RAMMacros.none (advWire ℓ Pt W (gameOf G_in) dIn ()) A ((idA, idB), ()) q =
        T_re.evalKernel w RAMMacros.none wt0 A ((idA, idB), ()) q by rw [hTeq]; rfl,
    restrictAnsAt_simPrimAdv_factor P.impl hPrimShort, evalKernel_transport e T_re w RAMMacros.none wt0 (wireBridgeT J_re),
    hInnerEq, ← QueryImpl.simulateQ_compose, simPrimAdv_clamp_comp_eq hw0 C K Dh encPt encT decT lam wb hFwdU ansG_out hPrimShort clFn hIdNonChal,
    QueryImpl.simulateQ_compose, QueryImpl.simulateQ_compose, simulateQ_wireRedR]
  exact isQueryBoundP_chalClampSpecImpl hw0 C K Dh encPt encT decT lam wb ansG_out clFn _
    (isQueryBoundP_simAdv_reSampR_of_eval hw0 C K Dh encPt encT decT lam hFwdU R_dyn idA idB A (hQA ()) (hEvalQOut idA idB (A ()) (hQA ())))

end Computational.Proofs.WordRAM.Session.AutoSessBankedStage34
