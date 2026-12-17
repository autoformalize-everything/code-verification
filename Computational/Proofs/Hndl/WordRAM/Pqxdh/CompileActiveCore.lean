/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveCostX -- proof-setup: allow-public-import
public import Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveHandleInv -- proof-setup: allow-public-import
public import Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveProgs -- proof-setup: allow-public-import
public import Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveStateBounds -- proof-setup: allow-public-import
public import Computational.Proofs.Hndl.WordRAM.Pqxdh.CompileBase -- proof-setup: allow-public-import
public import Computational.Proofs.Hndl.WordRAM.Pqxdh.CompileShared -- proof-setup: allow-public-import
public import Computational.Proofs.Hndl.WordRAM.Pqxdh.DhRespSer -- proof-setup: allow-public-import
public import Computational.Proofs.Hndl.WordRAM.Pqxdh.Link1 -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompCompile -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompXBExact -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompileSim -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Interface -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.MacroWord.Ser -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.PqMFTable -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.PqMFTightRawKeyInd -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.PqMFTightNoQHM -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.PqMFTightKeyInd -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.PqMFTightReloc -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.PqSampR -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Native.PqAnsBridge -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Native.PqQuerySer -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.ReSamp -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Spec -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.GenOKCAt -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.KindFuel -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.Link -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonArmHoles -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiQueryCaps -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.WireIso -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Native.Des -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Native.DesSlope -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Native.Layout -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Native.PqPhaseLaySer -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Session.LiftCompile -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Session.LiftCompileJ -- proof-setup: allow-public-import
public import Computational.Proofs.Hndl.WordRAM.Pqxdh.Wire -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CodeSize -- proof-setup: allow-public-import compLitW appears in activeTransducer_rawStats signature
public import Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile -- proof-setup: allow-public-import pqECNatReSamp appears in public signatures

import Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveFitsQueries
import Computational.Proofs.WordRAM.Compile.CompileRed
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.Phase
import Computational.Proofs.WordRAM.Compile.Touched.NativePhase
import Computational.Proofs.WordRAM.Form1.PhaseOKGHalts
import Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonExecBridge
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndExec
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiChainHonClose
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonPhaseLeaf
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonRes
import Computational.Proofs.WordRAM.Form1.RestrictSupport
import Computational.Proofs.WordRAM.Native.PqPhaseCodec
import Computational.Proofs.WordRAM.Native.PqPhaseCodecAt
import Computational.Proofs.WordRAM.Session.WireTransport

/-!
# Parameterized Native Word-RAM Compilation Core for HNDL Active Reductions (`CompileActiveCore`)

Unifies the shared native Word-RAM phase/run/honest/query-cap/kernel-simulation pipeline across
`CompileKemCca`, `CompileHkdfPrf`, and `HndlMode3MPrimLink` (for any `ChallengerOracle` and any
`hndlKeyIndAnsBound S b 0 + 2 ^ 18 ≤ nIO`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Hndl.WordRAM.Pqxdh.CompileActiveCore

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits OracleRAMTransducer RAMCfg RAMMacros RAMSnapshot
  RAMWidthOK RAMWordWindow ShortAnsAt TransducerWireSpec decodeOrDefault evalRAMPhase
  nativeWire ramRunPhase stepFuel supportAnsAt)
open _root_.MainSecurity.RAMBound (unifAssocBridge)
open _root_.ReductionDsl (Comp CostedReduction Iface Ty pqAtomicOps pqAtomicSig pqKeyIndCodec)
open _root_.SignalPqxdh (Bytes KeyIndQuery PrimBaseSpec QueryBudget Setup SetupFits32 keyIndSpec
  primSpec primQueryBudget)
open _root_.SignalPqxdh.Costed (ChallengerOracle pqAuthChalIface)
open _root_.SignalPqxdh.Security (keyIndKindCounts keyIndQueryKind)
open _root_.SignalPqxdh.Security.RAM (keyIndGame)
open _root_.SignalPqxdh.Security.Abstract (ramWireMin)
open _root_.SignalPqxdh.Hndl (hndlKeyIndAnsBound hndlKeyIndAnsBudget)
open Computational.Proofs.MainSecurity.BitCodecProofs (lawfulBitCodec_bool)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_bool_len)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB ExtCodeC compLen compReq)
open Computational.Proofs.WordRAM.Compile.CompXBExact (exactX)
open Computational.Proofs.WordRAM.Compile.CompileRed (PhaseCode compilePhase phaseFuel)
open Computational.Proofs.WordRAM.Compile.CompileSim (GuardedQueriesWithin PhaseOKG
  compileRedB compileRedB_tFin compileRedB_tInit)
open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_bind mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred ValFitsW gsupp numRegs wireEval
  wireSpec)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.Phase (LayoutOK)
open Computational.Proofs.WordRAM.Compile.PqMFTable (pqEMF)
open Computational.Proofs.WordRAM.Compile.ReSamp (cost_reSampC reSampC reSampI reSampR)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Compile.Touched.NativePhase (boolSer_t unitSer_t)
open Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt (GenOKCFHT)
open Computational.Proofs.WordRAM.Form1.GenOKCAt (costAtS costAtS_le_cost)
open Computational.Proofs.WordRAM.Form1.KindFuel (withKindFuels)
open Computational.Proofs.WordRAM.Form1.PhaseOKGHalts (phaseOKG_where_halts
  supportWhere_subset_gsupp)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (KernelSim1 pqBaseSampFn pqBaseSampFn_deq)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe (phaseOKG_where_halts_queries)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonArmHoles (Arm1PhaseFacts Arm1RunFacts)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonExecBridge (evalRAMPhase_honest_of_where
  handleChainHaltsByKind_of_inv supportAnsAt_eq_supportWhere)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndExec (canonSpace)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiChainHonClose
  (phaseOKG_guarded_where_halts_queries)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiQueryCaps (assocPred
  reSampR_eval_isQueryBoundP res1_assoc_queryCaps_of_kernelSim1_q wireQueriesWithin_true)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonPhaseLeaf (supportWhere_iso_subset)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonRes (pqCanonQFix pqCanonQKind pqCanonTSplit
  pqCanonTSplit_1stage_le_ramTimeSplit pqCanonTUnif pqCanonTUnif_1stage_le_ramTime)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt (RedGenOK1HT canon1_hp_le_hm
  canonSpace_lt_two_pow_w_of_ramWidthOK natInit_phaseOKG_and_touched_at pqCanonFB pqCanonHB
  pqCanonHm pqCanonHm_add_ts_le pqCanonHm_natWidthAt_of_ramWidthOK pqCanonLayoutOK pqCanonTSMax
  pqCanon_overhead_slack_4x q_total_le_two_pow_192_of_ramWidthOK
  touched_lt_of_phaseOKG_wireIso wireAnsPred)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (AdvGameBounded KeyIndAdvOK
  pqChalAnsBudget pqxdhRAMTimeMin supportHonest)
open Computational.Proofs.WordRAM.Form1.Pqxdh.WireIso (WireSec)
open Computational.Proofs.WordRAM.Form1.RestrictSupport (supportWhere)
open Computational.Proofs.WordRAM.Native.Des (LayW)
open Computational.Proofs.WordRAM.Native.DesSlope (NoListLay ndesSlopeTD)
open Computational.Proofs.WordRAM.Native.Layout (Lay LayOK layEnc)
open Computational.Proofs.WordRAM.Native.PqPhaseCodec (boolSer_tS_le keyIndQ_ndesSlopeTD_le
  layW_bool layW_keyIndQ unitSer_tS_le)
open Computational.Proofs.WordRAM.Native.PqPhaseCodecAt (NatInvAt)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (boolLay boolSer boolSer_bits bool_layEnc
  bool_layOK keyIndGame_decR_encode keyIndQLay keyIndQLay_noList keyIndQ_layEnc keyIndQ_layOK
  unitSer unit_layEnc unit_layOK valFitsW_of_noNatList)
open Computational.Proofs.WordRAM.Session.LiftCompile (wireBridgeT)
open Computational.Proofs.WordRAM.Session.LiftCompileJ (BridgeCompatJ)
open Computational.Proofs.WordRAM.Session.WireTransport (ramRunPhase_transport)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveProgs (activeMDh activeMOn
  activeMSend hndlStateT)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveStateBounds (DrKeyLenLe HndlRespHonest
  HndlRespInv HndlRespTagMatchesQuery HndlStateInv hndlRespHonest_encode_len_le_budget
  hndlStateInv_mono)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveHandleInv (StateOK)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveFitsQueries (activeMSend_add_12_le_pqCanonQKind0
  one_le_pqCanonQKind1)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveCostX (hndlArmSplitNums
  hndlArmSplitNums_split_le hndlCanonRC hndlCanonRC_all_fuels_ok hndlCanonRC_step_def
  hndlCanonRC_step_parts hndlDelta hndlFinishQuadC hndlFinishQuadC_cost_le
  hndlFinishQuadC_queries_zero hndlKeyIndRSer_time_kind0_le hndlKeyIndRSer_time_kind1_le
  hndlKs hndlXFin stepFuel_kind0_le stepFuel_kind1_le)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.DhRespSer (hndlHandlePC hndlKeyIndRSer
  hndlKeyIndRSer_bits)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.Link1 (HndlRAMHandleChainHonestResp HndlRes1)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.CompileShared (boolLay_ndesSlopeTD_le
  card_touched_le_of_lt compilePhase_hndlHandlePC_tS_eq evalRAMPhase_withKindFuels_handle
  evalRAMPhase_withKindFuels_init hndlHandleChainHonestResp_of_inv hndlHp_step0_arith
  hndlHp_step1_arith hndlKeyIndRSer_t hndlStep_phaseOKG_and_touched_at inOK_of_le_nIO_hndl
  kernelSim1_of_arm1PhaseFacts mem_gsupp_dispatchKeyIndQ_ro natFin_phaseOKG_bits_and_touched_at
  phaseOKG_mono_rel queries_reSampR_parts ramWordWindow_ge64 ramWordWindow_le192
  ramWordWindow_pos reSampR_handle_eq)

/-- Shared `roQuery` response shape theorem for both `hndlKemCcaHandleC` and `hndlHkdfPrfHandleC`. -/
theorem hndlActiveHandleC_ro_resp_shape {C : ChallengerOracle} {S : Setup} {b : QueryBudget}
    {A : AnsPred (pqAuthChalIface C)}
    (roMode : Bool) {st : (hndlStateT S).denote} (sec : Bytes)
    {v : (_root_.ReductionDsl.keyIndRT : Ty pqAtomicSig).denote × (hndlStateT S).denote}
    (hInv : HndlRespInv S b 14563 v.1)
    (hRo : v ∈ gsupp (pqAuthChalIface C) A
      (wireEval (ActiveProgs.roQueryArm (C := C) S roMode)
        (.cons sec (.cons st (.cons ((pqKeyIndCodec S).qenc (.roQuery sec)) .nil))))) :
    v.1 = .inl () ∨
      ∃ dk, v.1 = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl dk)))))))) ∧
        DrKeyLenLe 14563 dk := by
  dsimp only [ActiveProgs.roQueryArm] at hRo
  cases roMode
  · simp only [Bool.false_eq_true, ↓reduceIte, wireEval] at hRo
    left; exact congrArg Prod.fst (mem_gsupp_pure hRo)
  · simp only [↓reduceIte, ActiveProgs.bindV, wireEval] at hRo
    obtain ⟨dk, -, hv'⟩ := mem_gsupp_bind hRo
    have hV1 : v.1 = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl dk)))))))) :=
      congrArg Prod.fst (mem_gsupp_pure hv')
    right; refine ⟨dk, hV1, ?_⟩; rw [hV1] at hInv; exact hInv

/-- Shared `tS0 ≤ pqCanonTSMax nIO` bound from the weaker `hndlKeyIndAnsBound S b 0 + 2 ^ 18 ≤ nIO`. -/
theorem tS0_le_pqCanonTSMax_of_ansIO {S : Setup} {b : QueryBudget} {w nIO : ℕ}
    (hnAns : hndlKeyIndAnsBound S b 0 + 2 ^ 18 ≤ nIO) :
    10000 * activeMDh S b + 50000000 ≤ pqCanonTSMax nIO := by
  have h0 := (hndlKeyIndRSer_time_kind0_le (S := S) (b := b) (w := w) (n := 0)
    (r := .inl ()) trivial).2
  unfold pqCanonTSMax _root_.SignalPqxdh.Hndl.hndlKeyIndIOBound at h0
  unfold pqCanonTSMax
  omega

/-- Parameter package capturing all oracle-specific pieces of compiling an active HNDL reduction
(`KemIndCca` or `HkdfPrf`) into a native macro-free `OracleRAMTransducer`. -/
structure ActiveCompilePkg (S : Setup) (b : QueryBudget)
    (hybridCheck : Bool)
    (w : ℕ) (hWin : RAMWordWindow w) (n nIO : ℕ)
    (C : ChallengerOracle)
    [BitCodec C.spec.Domain] [BitCodec (Σ q : C.spec.Domain, C.spec.Range q)]
    (inTy : Ty pqAtomicSig) [BitCodec inTy.denote] where
  dIn : inTy.denote
  ws0 : WireSec (primSpec + C.spec) (PrimBaseSpec + C.spec) (pqAuthChalIface C)
  hCompat : @BridgeCompatJ _ _ _ (pqAuthChalIface C) ws0.domCodec ws0.pairCodec _ _ _ _
    ws0.wireIso (unifAssocBridge primSpec C.spec)
  A_nat : AnsPred (pqAuthChalIface C)
  A_hon : AnsPred (pqAuthChalIface C)
  EC : ExtCodeC pqAtomicOps (reSampI (pqAuthChalIface C) (pqBaseSampFn w (ramWordWindow_pos hWin)))
  inLay : Lay inTy
  hInLayW : LayW w inLay
  hInNoList : NoListLay inLay = true
  hInLayEnc : ∀ x, layEnc sEnc inLay x = BitCodec.encode x
  hInLayOK : ∀ x, LayOK sEnc inLay x
  hInValFitsW : ∀ x, Fits w (BitCodec.encode x).length → ValFitsW w sEnc inTy x
  hInDesSlope : ∀ x : inTy.denote, (BitCodec.encode x).length ≤ nIO →
    ndesSlopeTD inLay w (BitCodec.encode x).length ≤ 70 * (nIO + 1) + 30000
  initC : Comp pqAtomicOps (pqAuthChalIface C) [inTy] (.prod .unit (hndlStateT S))
  handleC : Comp pqAtomicOps (pqAuthChalIface C) [hndlStateT S, (pqKeyIndCodec S).Q]
    (.prod (pqKeyIndCodec S).R (hndlStateT S))
  qBud : ℕ
  isKem : Bool
  InHonest : inTy.denote → Prop
  AnsHonest : (q : (primSpec + C.spec).Domain) → (primSpec + C.spec).Range q → Prop
  chalPreds : Fin 2 → (primSpec + C.spec).Domain → Bool
  hInitCostLe : initC.cost ≤ 3 * activeMOn S b + 5000
  hHdlCostLe : handleC.cost ≤ 50000 * (activeMOn S b + 1)
  hRedGen :
    let hw0 := ramWordWindow_pos hWin
    let f := pqBaseSampFn w hw0
    letI := (ws0.reSamp f).domCodec
    letI := (ws0.reSamp f).pairCodec
    let R₀ : CostedReduction pqAtomicOps (pqAuthChalIface C) (keyIndSpec S) (pqKeyIndCodec S)
        inTy .unit .bool .bool :=
      ⟨hndlStateT S, initC, handleC, hndlFinishQuadC (C := C) S b hybridCheck⟩
    RedGenOK1HT (I := reSampI (pqAuthChalIface C) f) 35 w RAMMacros.none sEnc A_nat (pqEMF w) EC
      (reSampR f R₀)
  hXBInit :
    let hw0 := ramWordWindow_pos hWin
    let f := pqBaseSampFn w hw0
    CompXB (I := reSampI (pqAuthChalIface C) f) A_nat (pqEMF w) EC (reSampC f initC)
      (exactX (I := reSampI (pqAuthChalIface C) f) A_nat (pqEMF w) EC (reSampC f initC))
  hXBHdl :
    let hw0 := ramWordWindow_pos hWin
    let f := pqBaseSampFn w hw0
    CompXB (I := reSampI (pqAuthChalIface C) f) A_nat (pqEMF w) EC (reSampC f handleC)
      (exactX (I := reSampI (pqAuthChalIface C) f) A_nat (pqEMF w) EC (reSampC f handleC))
  hXBFin :
    let hw0 := ramWordWindow_pos hWin
    let f := pqBaseSampFn w hw0
    CompXB (I := reSampI (pqAuthChalIface C) f) A_nat (pqEMF w) EC
      (reSampC f (hndlFinishQuadC (C := C) S b hybridCheck))
      (exactX (I := reSampI (pqAuthChalIface C) f) A_nat (pqEMF w) EC
        (reSampC f (hndlFinishQuadC (C := C) S b hybridCheck)))
  hReqLe :
    let hw0 := ramWordWindow_pos hWin
    let f := pqBaseSampFn w hw0
    compReq (pqEMF w) EC (reSampC f initC) ≤ 2000000 ∧
      compReq (pqEMF w) EC (reSampC f handleC) ≤ 2000000 ∧
      compReq (pqEMF w) EC (reSampC f (hndlFinishQuadC (C := C) S b hybridCheck)) ≤ 2000000
  hFitsReSamp : ∀ {Γ t} (c : Comp pqAtomicOps (pqAuthChalIface C) Γ t) (ρ : _root_.ReductionDsl.Env Γ),
    compFitsW (I := reSampI (pqAuthChalIface C) (pqBaseSampFn w (ramWordWindow_pos hWin)))
      w sEnc A_nat (reSampC (pqBaseSampFn w (ramWordWindow_pos hWin)) c) ρ ↔
      compFitsW (I := pqAuthChalIface C) w sEnc A_nat c ρ
  hGsuppReSamp : ∀ {Γ t} (A : AnsPred (pqAuthChalIface C))
    (c : Comp pqAtomicOps (pqAuthChalIface C) Γ t) (ρ : _root_.ReductionDsl.Env Γ),
    gsupp (reSampI (pqAuthChalIface C) (pqBaseSampFn w (ramWordWindow_pos hWin))) A
      (wireEval (reSampC (pqBaseSampFn w (ramWordWindow_pos hWin)) c) ρ) =
      gsupp (pqAuthChalIface C) A (wireEval c ρ)
  hInitFits : ∀ x : inTy.denote, (BitCodec.encode x).length ≤ nIO →
    compFitsW (I := pqAuthChalIface C) w sEnc A_nat initC (.cons x .nil)
  hHdlFits : ∀ {st}, HndlStateInv S b qBud 14563 st → ∀ t, ((keyIndGame S).encQ t).length ≤ n →
    compFitsW (I := pqAuthChalIface C) w sEnc A_nat handleC
      (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil))
  hFinFits : ∀ {st}, HndlStateInv S b qBud 14563 st → ∀ c₀ : Bool,
    compFitsW (I := pqAuthChalIface C) w sEnc A_nat (hndlFinishQuadC (C := C) S b hybridCheck)
      (.cons st (.cons c₀ .nil))
  hExInit : ∀ x,
    exactX (I := reSampI (pqAuthChalIface C) (pqBaseSampFn w (ramWordWindow_pos hWin)))
      A_nat (pqEMF w) EC (reSampC (pqBaseSampFn w (ramWordWindow_pos hWin)) initC) (.cons x .nil) ≤
      1000000000
  hExFin : ∀ {st}, HndlStateInv S b qBud 14563 st → ∀ c₀ : Bool,
    exactX (I := reSampI (pqAuthChalIface C) (pqBaseSampFn w (ramWordWindow_pos hWin)))
      A_nat (pqEMF w) EC
      (reSampC (pqBaseSampFn w (ramWordWindow_pos hWin)) (hndlFinishQuadC (C := C) S b hybridCheck))
      (.cons st (.cons c₀ .nil)) ≤ hndlXFin S b
  hExHdl0 : ∀ {st}, HndlStateInv S b qBud 14563 st → ∀ t, ((keyIndGame S).encQ t).length ≤ n →
    keyIndQueryKind t = 0 →
    exactX (I := reSampI (pqAuthChalIface C) (pqBaseSampFn w (ramWordWindow_pos hWin)))
      A_nat (pqEMF w) EC (reSampC (pqBaseSampFn w (ramWordWindow_pos hWin)) handleC)
      (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)) ≤
      3999000000 * (activeMOn S b + 1) + 150 * (n + 1)
  hExHdl1 : ∀ {st}, HndlStateInv S b qBud 14563 st → ∀ t, ((keyIndGame S).encQ t).length ≤ n →
    keyIndQueryKind t ≠ 0 →
    exactX (I := reSampI (pqAuthChalIface C) (pqBaseSampFn w (ramWordWindow_pos hWin)))
      A_nat (pqEMF w) EC (reSampC (pqBaseSampFn w (ramWordWindow_pos hWin)) handleC)
      (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)) ≤ 49 * (n + 1) + 9100000
  hRoCostAtS : ∀ st sec,
    costAtS (reSampC (pqBaseSampFn w (ramWordWindow_pos hWin)) handleC)
      (.cons st (.cons ((pqKeyIndCodec S).qenc (.roQuery sec)) .nil)) ≤ 500
  hRoGuarded : ∀ st sec,
    GuardedQueriesWithin (reSampI (pqAuthChalIface C) (pqBaseSampFn w (ramWordWindow_pos hWin)))
      (fun g x y => A_nat g x y) (fun _ _ => True) (fun _ => 1) 1
      (wireEval (reSampC (pqBaseSampFn w (ramWordWindow_pos hWin)) handleC)
        (.cons st (.cons ((pqKeyIndCodec S).qenc (.roQuery sec)) .nil)))
  hInitQZero : initC.queries (fun _ => 1) (fun _ => 0) = 0
  hHdlQLe : handleC.queries (fun _ => 1) (fun _ => 0) ≤ activeMSend S b + 12
  hInitInvNat : ∀ x v, v ∈ gsupp (pqAuthChalIface C) A_nat (wireEval initC (.cons x .nil)) →
    HndlStateInv S b qBud 14563 v.2
  hInitInvHon : ∀ x, InHonest x → ∀ v,
    v ∈ gsupp (pqAuthChalIface C) A_hon (wireEval initC (.cons x .nil)) →
    StateOK S b qBud 3168 isKem true v.2
  hHdlInvNat : ∀ {st}, HndlStateInv S b qBud 14563 st → ∀ t v,
    v ∈ gsupp (pqAuthChalIface C) A_nat
      (wireEval handleC (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil))) →
    HndlRespInv S b 14563 v.1 ∧ HndlStateInv S b qBud 14563 v.2
  hHdlInvHon : ∀ {st}, StateOK S b qBud 3168 isKem true st → ∀ t v,
    v ∈ gsupp (pqAuthChalIface C) A_hon
      (wireEval handleC (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil))) →
    HndlRespHonest S b v.1 ∧ StateOK S b qBud 3168 isKem true v.2
  hHdlRespTag : ∀ st t v,
    v ∈ gsupp (pqAuthChalIface C) A_hon
      (wireEval handleC (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil))) →
    HndlRespTagMatchesQuery t v.1
  hHdlRoShape : ∀ {st}, HndlStateInv S b qBud 14563 st → ∀ sec v,
    v ∈ gsupp (pqAuthChalIface C) A_nat
      (wireEval handleC (.cons st (.cons ((pqKeyIndCodec S).qenc (.roQuery sec)) .nil))) →
    v.1 = .inl () ∨
      ∃ dk, v.1 = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl dk)))))))) ∧
        DrKeyLenLe 14563 dk
  hShortToNat : ∀ g x a,
    ShortAnsAt (primSpec + C.spec) pqChalAnsBudget (ws0.toQ g x) a →
    A_nat g x (ws0.ansBack g x a)
  hHonToNat : ∀ g x a, AnsHonest (ws0.toQ g x) a → A_nat g x (ws0.ansBack g x a)
  hHonToHon : ∀ g x a, AnsHonest (ws0.toQ g x) a → A_hon g x (ws0.ansBack g x a)
  hInHonLen : ∀ x, InHonest x → (BitCodec.encode x).length ≤ nIO
  hQueryCapsEval : ∀ (oa : OracleComp (unifSpec + keyIndSpec S) Bool),
    AdvGameBounded (keyIndGame S) b.q_total (keyIndKindCounts b) n oa →
    ∀ x (j : Fin 2),
      let R₀ : CostedReduction pqAtomicOps (pqAuthChalIface C) (keyIndSpec S) (pqKeyIndCodec S)
          inTy .unit .bool .bool :=
        ⟨hndlStateT S, initC, handleC, hndlFinishQuadC (C := C) S b hybridCheck⟩
      (R₀.eval (fun _ => oa) x).IsQueryBoundP
        (fun t => assocPred (chalPreds j) t = true) (![qBud, primQueryBudget S b] j)

namespace ActiveCompilePkg

variable {S : Setup} {b : QueryBudget} {hybridCheck : Bool}
  {w n nIO : ℕ} {hWin : RAMWordWindow w} {C : ChallengerOracle}
  [BitCodec C.spec.Domain] [BitCodec (Σ q : C.spec.Domain, C.spec.Range q)]
  {inTy : Ty pqAtomicSig} [BitCodec inTy.denote]

/-- The bundled `CostedReduction` (`σ = hndlStateT S`, `finish = hndlFinishQuadC`). -/
@[expose] def red (P : ActiveCompilePkg S b hybridCheck w hWin n nIO C inTy) :
    CostedReduction pqAtomicOps (pqAuthChalIface C) (keyIndSpec S) (pqKeyIndCodec S)
      inTy .unit .bool .bool where
  σ := hndlStateT S
  init := P.initC
  handle := P.handleC
  finish := hndlFinishQuadC (C := C) S b hybridCheck

/-- Canonical `TransducerWireSpec` (`nativeWire P.dIn`, `keyIndGame S`, `unifAssocBridge`). -/
@[expose] def wire (P : ActiveCompilePkg S b hybridCheck w hWin n nIO C inTy) :
    TransducerWireSpec (keyIndSpec S) (primSpec + C.spec) (PrimBaseSpec + C.spec)
      inTy.denote Unit Bool Bool where
  cIn := nativeWire P.dIn
  cAIn := nativeWire ()
  cAOut := nativeWire false
  cOut := nativeWire false
  game := keyIndGame S
  bridge := unifAssocBridge primSpec C.spec

/-- Canonical `RedCode` for `P`. -/
@[expose] def rc (P : ActiveCompilePkg S b hybridCheck w hWin n nIO C inTy) :
    Computational.Proofs.WordRAM.Compile.CompileRed.RedCode :=
  hndlCanonRC (ramWordWindow_pos hWin) (ramWordWindow_ge64 hWin) (pqEMF w) P.EC
    (reSampR (pqBaseSampFn w (ramWordWindow_pos hWin)) P.red) P.inLay P.hInLayW b n nIO

/-- Compiled native macro-free `OracleRAMTransducer` for `P`. -/
@[expose] def transducer
    (P : ActiveCompilePkg S b hybridCheck w hWin n nIO C inTy) :
    OracleRAMTransducer :=
  withKindFuels
    (compileRedB 35 w (pqEMF w) P.EC
      (reSampR (pqBaseSampFn w (ramWordWindow_pos hWin)) P.red) P.rc)
    (hndlKs S b n)

private def hp (P : ActiveCompilePkg S b hybridCheck w hWin n nIO C inTy)
    (c0 c1 : ℕ) : ℕ :=
  pqCanonHB w nIO +
    ((70 * (nIO + 1) + 30000) + (35 * P.initC.cost + 1000000000)) +
    c0 * hndlDelta S b n 0 + c1 * hndlDelta S b n 1

private def inv (P : ActiveCompilePkg S b hybridCheck w hWin n nIO C inTy)
    (_k : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot numRegs) (st : (hndlStateT S).denote) : Prop :=
  rem 0 ≤ keyIndKindCounts b 0 ∧ rem 1 ≤ keyIndKindCounts b 1 ∧
  NatInvAt w sEnc (pqCanonHB w nIO)
    (P.hp (keyIndKindCounts b 0 - rem 0) (keyIndKindCounts b 1 - rem 1))
    (pqCanonHm S b b.q_ro nIO n) (hndlStateT S) snap st

private theorem hp_add_fin_le_hm
    (P : ActiveCompilePkg S b hybridCheck w hWin n nIO C inTy)
    (hn : n ≤ nIO) (hOK : RAMWidthOK w (2 * pqxdhRAMTimeMin S b b.q_ro nIO) nIO)
    {c0 c1 : ℕ} (hc0 : c0 ≤ keyIndKindCounts b 0) (hc1 : c1 ≤ keyIndKindCounts b 1) :
    P.hp c0 c1 + ((70 * (nIO + 1) + 30000) + (35 * P.red.finish.cost + hndlXFin S b)) ≤
      pqCanonHm S b b.q_ro nIO n := by
  have hq192 := q_total_le_two_pow_192_of_ramWidthOK hWin hOK
  have hIC := P.hInitCostLe
  have hFC := hndlFinishQuadC_cost_le (C := C) S b hybridCheck
  have hMquad : activeMOn S b ≤ activeMOn S b * (activeMOn S b + 1) :=
    Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have hFix : 35 * (P.initC.cost + P.red.finish.cost) ≤
      8000 * (hndlArmSplitNums S b).cFix + 200000000 := by
    change 35 * (P.initC.cost + (hndlFinishQuadC (C := C) S b hybridCheck).cost) ≤
      8000 * (1000 * (activeMOn S b * (activeMOn S b + 1)) + 1000) + 200000000
    omega
  exact canon1_hp_le_hm S b (w := w) (n := n) (nIO := nIO) (q_off := b.q_ro)
    (cInit := P.initC.cost) (cFin := P.red.finish.cost)
    (xFin := hndlXFin S b) (mult := 8000) (kSl0 := 250) (kSl1 := 150) (constOn := 6800050000)
    (by have := hWin.1; omega) hn hq192 (keyIndKindCounts b) rfl rfl hc0 hc1
    (by decide) (by decide) (by decide)
    (by unfold hndlXFin activeMOn keyIndKindCounts; dsimp only; omega)
    (hndlArmSplitNums S b) hFix (hndlArmSplitNums_split_le S b)

private theorem init_both
    (P : ActiveCompilePkg S b hybridCheck w hWin n nIO C inTy)
    (hn : n ≤ nIO) (hOK : RAMWidthOK w (2 * pqxdhRAMTimeMin S b b.q_ro nIO) nIO)
    (x : inTy.denote) (hx : (P.wire.cIn.encode x).length ≤ nIO) :
    let hw0 : 0 < w := ramWordWindow_pos hWin
    let f := pqBaseSampFn w hw0
    let ws := P.ws0.reSamp f
    letI := ws.domCodec
    letI := ws.pairCodec
    let R' := reSampR f P.red
    PhaseOKG (I := reSampI (pqAuthChalIface C) f) w RAMMacros.none sEnc P.A_nat
      (compileRedB 35 w (pqEMF w) P.EC R' P.rc).initP
      (compileRedB 35 w (pqEMF w) P.EC R' P.rc).tInit
      (RAMSnapshot.empty numRegs) (P.wire.cIn.encode x) R'.init (.cons x .nil) id
      (fun (p : List Bool × RAMSnapshot numRegs) (q : Unit × (hndlStateT S).denote) =>
        (P.wire.withBridge (wireBridgeT (reSampI (pqAuthChalIface C) f))).cAIn.decodeOut p.1 = q.1 ∧
          P.inv b.q_total (keyIndKindCounts b) p.2 q.2) ∧
    (∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere (wireAnsPred
          (I := reSampI (pqAuthChalIface C) f) P.A_nat)
        (ramRunPhase (spec := wireSpec (reSampI (pqAuthChalIface C) f)) w RAMMacros.none
          (compileRedB 35 w (pqEMF w) P.EC R' P.rc).initP
          (compileRedB 35 w (pqEMF w) P.EC R' P.rc).tInit
          (RAMSnapshot.empty numRegs) (P.wire.cIn.encode x)) →
      ∀ a ∈ c_end.touched, a < canonSpace S b b.q_ro nIO) := by
  intro hw0 f ws R'
  let _ := ws.domCodec
  let _ := ws.pairCodec
  have hw64 : 64 ≤ w := ramWordWindow_ge64 hWin
  have hin := inOK_of_le_nIO_hndl hw64 hOK _ hx
  have hHm : P.hp 0 0 ≤ pqCanonHm S b b.q_ro nIO n := by
    have h1 := P.hp_add_fin_le_hm hn hOK (Nat.zero_le _) (Nat.zero_le _)
    omega
  have hcostEq : R'.init.cost = P.initC.cost := by
    change (reSampC f P.initC).cost = P.initC.cost; exact cost_reSampC f P.initC
  have hboth := natInit_phaseOKG_and_touched_at (I := reSampI (pqAuthChalIface C) f)
    (B := canonSpace S b b.q_ro nIO) hw0 RAMMacros.none sEnc P.A_nat
    (pqEMF w) P.EC (pqCanonFB w nIO) (pqCanonHB w nIO) 3
    (compReq (pqEMF w) P.EC R'.init)
    (P.hp 0 0) (pqCanonHm S b b.q_ro nIO n) 1000000000
    (35 * P.initC.cost + 1000000000) (70 * (nIO + 1) + 30000) 10000
    (compileRedB 35 w (pqEMF w) P.EC R' P.rc).tInit
    (pqCanonHm_add_ts_le S b (by unfold pqCanonTSMax; omega))
    P.inLay P.hInLayW P.hInNoList (unitSer w []) (unitSer_t w []) R'.init
    (P.hRedGen.init P.hXBInit) le_rfl (nativeWire ()).decodeOut
    (pqCanonHm_natWidthAt_of_ramWidthOK hw0 (by unfold pqCanonTSMax; omega) hOK)
    (pqCanonLayoutOK P.hReqLe.1)
    (by dsimp only [hp]; omega) hHm
    (P.wire.cIn.encode x) hin (P.hInLayEnc x).symm (P.hInLayOK x)
    (P.hInValFitsW x hin.1) (P.hInDesSlope x hx) (unitSer_tS_le w)
    (fun _ => rfl)
    (by change 35 * R'.init.cost + _ ≤ _; rw [hcostEq]; exact Nat.add_le_add_left (P.hExInit x) _)
    (by simp only [compileRedB_tInit, hcostEq]; rfl)
    ((P.hFitsReSamp P.initC (.cons x .nil)).mpr (P.hInitFits x hx))
  refine ⟨phaseOKG_mono_rel hboth.1 fun p q ⟨h1, h2⟩ => ⟨h1, le_rfl, le_rfl, ?_⟩, hboth.2⟩
  rw [Nat.sub_self, Nat.sub_self]
  exact h2

private theorem fin_both
    (P : ActiveCompilePkg S b hybridCheck w hWin n nIO C inTy)
    (hn : n ≤ nIO) (hnIO18 : 2 ^ 18 ≤ nIO)
    (hOK : RAMWidthOK w (2 * pqxdhRAMTimeMin S b b.q_ro nIO) nIO)
    {B : ℕ} (k : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot numRegs) (st : (hndlStateT S).denote)
    (c₀ : Bool) (hInv : P.inv k rem snap st) (hSt : HndlStateInv S b P.qBud 14563 st)
    (hB : canonSpace S b b.q_ro nIO ≤ B) (htch0 : ∀ a ∈ snap.touched, a < B) :
    let hw0 : 0 < w := ramWordWindow_pos hWin
    let f := pqBaseSampFn w hw0
    let ws := P.ws0.reSamp f
    letI := ws.domCodec
    letI := ws.pairCodec
    let R' := reSampR f P.red
    PhaseOKG (I := reSampI (pqAuthChalIface C) f) w RAMMacros.none sEnc P.A_nat
      (compileRedB 35 w (pqEMF w) P.EC R' P.rc).finishP
      (compileRedB 35 w (pqEMF w) P.EC R' P.rc).tFin
      snap (P.wire.cAOut.encode c₀) R'.finish (.cons st (.cons c₀ .nil)) id
      (fun p o => p.1 = (boolSer w []).bits o) ∧
    (∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere (wireAnsPred
          (I := reSampI (pqAuthChalIface C) f) P.A_nat)
        (ramRunPhase (spec := wireSpec (reSampI (pqAuthChalIface C) f)) w RAMMacros.none
          (compileRedB 35 w (pqEMF w) P.EC R' P.rc).finishP
          (compileRedB 35 w (pqEMF w) P.EC R' P.rc).tFin
          snap (P.wire.cAOut.encode c₀)) →
      ∀ a ∈ c_end.touched, a < B) := by
  intro hw0 f ws R'
  let _ := ws.domCodec
  let _ := ws.pairCodec
  obtain ⟨_, _, hNInv⟩ := hInv
  have hw64 : 64 ≤ w := ramWordWindow_ge64 hWin
  have hcLen : (P.wire.cAOut.encode c₀).length ≤ nIO := by
    change (BitCodec.encode c₀).length ≤ nIO; rw [encode_bool_len]; omega
  have hin := inOK_of_le_nIO_hndl hw64 hOK _ hcLen
  have hcostEq : R'.finish.cost = P.red.finish.cost := by
    change (reSampC f P.red.finish).cost = P.red.finish.cost; exact cost_reSampC f P.red.finish
  have hHm := P.hp_add_fin_le_hm hn hOK
    (Nat.sub_le (keyIndKindCounts b 0) (rem 0)) (Nat.sub_le (keyIndKindCounts b 1) (rem 1))
  exact natFin_phaseOKG_bits_and_touched_at (J := reSampI (pqAuthChalIface C) f)
    (B := B) hw0 P.A_nat
    (pqEMF w) P.EC (pqCanonFB w nIO) (pqCanonHB w nIO) 3
    (compReq (pqEMF w) P.EC R'.finish)
    (P.hp (keyIndKindCounts b 0 - rem 0) (keyIndKindCounts b 1 - rem 1))
    (pqCanonHm S b b.q_ro nIO n) (hndlXFin S b)
    (35 * P.red.finish.cost + hndlXFin S b) (70 * (nIO + 1) + 30000)
    (100 * (nIO + 1) + 40000000)
    (compileRedB 35 w (pqEMF w) P.EC R' P.rc).tFin
    ((pqCanonHm_add_ts_le S b (by unfold pqCanonTSMax; omega)).trans hB)
    boolLay (layW_bool w) rfl (boolSer w []) (boolSer_t w []) R'.finish
    (P.hRedGen.finish P.hXBFin) le_rfl
    (fun _ => True) (fun _ _ => trivial)
    (pqCanonHm_natWidthAt_of_ramWidthOK hw0 (by unfold pqCanonTSMax; omega) hOK)
    (pqCanonLayoutOK P.hReqLe.2.2) hHm
    (fun o _ => (boolSer_tS_le w nIO o).trans (by omega))
    snap htch0 hNInv (P.wire.cAOut.encode c₀) hin (bool_layEnc c₀).symm (bool_layOK c₀)
    (valFitsW_of_noNatList sEnc boolLay rfl c₀ (by rw [bool_layEnc]; exact hin.1))
    (by
      show ndesSlopeTD boolLay w (BitCodec.encode c₀).length ≤ _
      rw [encode_bool_len]; exact boolLay_ndesSlopeTD_le (ramWordWindow_le192 hWin))
    (by
      change 35 * R'.finish.cost + _ ≤ _
      rw [hcostEq]
      exact Nat.add_le_add_left (P.hExFin hSt c₀) _)
    (by simp only [compileRedB_tFin, hcostEq]; rfl)
    ((P.hFitsReSamp P.red.finish (.cons st (.cons c₀ .nil))).mpr (P.hFinFits hSt c₀))

private theorem step_both_gen
    (P : ActiveCompilePkg S b hybridCheck w hWin n nIO C inTy)
    {B : ℕ} {σ : Ty pqAtomicSig}
    [BitCodec (Σ g : (reSampI (pqAuthChalIface C) (pqBaseSampFn w (ramWordWindow_pos hWin))).Tag,
      ((reSampI (pqAuthChalIface C) (pqBaseSampFn w (ramWordWindow_pos hWin))).dom g).denote)]
    [BitCodec (Σ q : (Σ g : (reSampI (pqAuthChalIface C) (pqBaseSampFn w (ramWordWindow_pos hWin))).Tag,
      ((reSampI (pqAuthChalIface C) (pqBaseSampFn w (ramWordWindow_pos hWin))).dom g).denote),
      (wireSpec (reSampI (pqAuthChalIface C) (pqBaseSampFn w (ramWordWindow_pos hWin)))).Range q)]
    (hn : n ≤ nIO) (hnAns : hndlKeyIndAnsBound S b 0 + 2 ^ 18 ≤ nIO)
    (hOK : RAMWidthOK w (2 * pqxdhRAMTimeMin S b b.q_ro nIO) nIO)
    (rem : Fin 2 → ℕ) (snap : RAMSnapshot numRegs) (st : σ.denote)
    (t : KeyIndQuery S) (kk : Fin 2)
    (hkind : (keyIndGame S).kind t = kk.val) (hrem : 0 < rem kk)
    (hq : ((keyIndGame S).encQ t).length ≤ n)
    (hr0 : rem 0 ≤ keyIndKindCounts b 0) (hr1 : rem 1 ≤ keyIndKindCounts b 1)
    (hNInv : NatInvAt w sEnc (pqCanonHB w nIO)
      (P.hp (keyIndKindCounts b 0 - rem 0) (keyIndKindCounts b 1 - rem 1))
      (pqCanonHm S b b.q_ro nIO n) σ snap st)
    (hB : canonSpace S b b.q_ro nIO ≤ B) (htch0 : ∀ a ∈ snap.touched, a < B)
    (cm : Comp pqAtomicOps (reSampI (pqAuthChalIface C) (pqBaseSampFn w (ramWordWindow_pos hWin)))
      [σ, (pqKeyIndCodec S).Q] (.prod (pqKeyIndCodec S).R σ))
    (rcStep : PhaseCode)
    (hStepPre : rcStep.tPre = (70 * (n + 1) + 30000) + 5)
    (hStepXMax : rcStep.xMax = 4000000000 * (b.q_total + 1) + 150 * (n + 1))
    (hStepSuf : rcStep.tSuf = 7 + (2 + 2 * (26 * (n + 1) + 50000000)))
    (hPC_eq : ∀ tS,
      compilePhase w (pqEMF w) P.EC
        (hndlHandlePC (ramWordWindow_pos hWin) (pqCanonFB w nIO)
          (compReq (pqEMF w) P.EC cm)
          (4000000000 * (b.q_total + 1) + 150 * (n + 1))
          (compLen (pqEMF w) P.EC cm)
          (70 * (n + 1) + 30000) tS (keyIndQLay S) (layW_keyIndQ S (ramWordWindow_ge64 hWin))
          (hndlKeyIndRSer w []) 3) cm =
      compilePhase w (pqEMF w) P.EC rcStep cm)
    (hHdlC : cm.cost ≤ 50000 * (activeMOn S b + 1))
    (hLayout : LayoutOK (pqCanonFB w nIO) (pqCanonHB w nIO) 3 (compReq (pqEMF w) P.EC cm))
    (hg : GenOKCFHT
      (wireAnsPred (I := reSampI (pqAuthChalIface C) (pqBaseSampFn w (ramWordWindow_pos hWin))) P.A_nat)
      w RAMMacros.none sEnc P.A_nat
      (Computational.Proofs.WordRAM.Compile.CompCompile.compileComp w (pqEMF w) P.EC cm)
      (compLen (pqEMF w) P.EC cm) (compReq (pqEMF w) P.EC cm)
      (fun ρ => 35 * costAtS cm ρ +
        exactX (I := reSampI (pqAuthChalIface C) (pqBaseSampFn w (ramWordWindow_pos hWin)))
          P.A_nat (pqEMF w) P.EC cm ρ) cm)
    (hfits : compFitsW (I := reSampI (pqAuthChalIface C) (pqBaseSampFn w (ramWordWindow_pos hWin)))
      w sEnc P.A_nat cm (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)))
    (htB0 : keyIndQueryKind t = 0 →
      35 * costAtS cm (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)) +
        exactX (I := reSampI (pqAuthChalIface C) (pqBaseSampFn w (ramWordWindow_pos hWin)))
          P.A_nat (pqEMF w) P.EC cm (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)) ≤
        35 * cm.cost + (3999000000 * (activeMOn S b + 1) + 150 * (n + 1)))
    (htB1 : keyIndQueryKind t ≠ 0 →
      35 * costAtS cm (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)) +
        exactX (I := reSampI (pqAuthChalIface C) (pqBaseSampFn w (ramWordWindow_pos hWin)))
          P.A_nat (pqEMF w) P.EC cm (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)) ≤
        35 * 500 + (49 * (n + 1) + 9100000))
    (hResp0 : ∀ v ∈ gsupp (reSampI (pqAuthChalIface C) (pqBaseSampFn w (ramWordWindow_pos hWin)))
        P.A_nat (wireEval cm (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil))),
      HndlRespInv S b 14563 v.1)
    (hResp1 : ∀ sec, t = .roQuery sec →
      ∀ v ∈ gsupp (reSampI (pqAuthChalIface C) (pqBaseSampFn w (ramWordWindow_pos hWin)))
        P.A_nat (wireEval cm (.cons st (.cons ((pqKeyIndCodec S).qenc (.roQuery sec)) .nil))),
      v.1 = .inl () ∨
        ∃ dk, v.1 = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl dk)))))))) ∧
          DrKeyLenLe 14563 dk) :
    let hw0 : 0 < w := ramWordWindow_pos hWin
    let f := pqBaseSampFn w hw0
    let fuel := stepFuel w (phaseFuel 35 rcStep cm) (hndlKs S b n) (keyIndGame S) t
    PhaseOKG (I := reSampI (pqAuthChalIface C) f) w RAMMacros.none sEnc P.A_nat
      (compilePhase w (pqEMF w) P.EC rcStep cm) fuel snap ((keyIndGame S).encQ t)
      cm (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)) id
      (fun (p : List Bool × RAMSnapshot numRegs) (v : (pqKeyIndCodec S).R.denote × σ.denote) =>
        p.1 = BitCodec.encode ((pqKeyIndCodec S).rdec t v.1) ∧
          (Function.update rem kk (rem kk - 1)) 0 ≤ keyIndKindCounts b 0 ∧
          (Function.update rem kk (rem kk - 1)) 1 ≤ keyIndKindCounts b 1 ∧
          NatInvAt w sEnc (pqCanonHB w nIO)
            (P.hp
              (keyIndKindCounts b 0 - (Function.update rem kk (rem kk - 1)) 0)
              (keyIndKindCounts b 1 - (Function.update rem kk (rem kk - 1)) 1))
            (pqCanonHm S b b.q_ro nIO n) σ p.2 v.2) ∧
    (∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere (wireAnsPred (I := reSampI (pqAuthChalIface C) f) P.A_nat)
        (ramRunPhase (spec := wireSpec (reSampI (pqAuthChalIface C) f)) w RAMMacros.none
          (compilePhase w (pqEMF w) P.EC rcStep cm) fuel snap ((keyIndGame S).encQ t)) →
      ∀ a ∈ c_end.touched, a < B) := by
  intro hw0 f fuel
  have hw64 : 64 ≤ w := ramWordWindow_ge64 hWin
  have hin := inOK_of_le_nIO_hndl hw64 hOK _ (hq.trans hn)
  have htD : ndesSlopeTD (keyIndQLay S) w ((keyIndGame S).encQ t).length ≤ 70 * (n + 1) + 30000 :=
    (keyIndQ_ndesSlopeTD_le S t hq).trans (by have := ramWordWindow_le192 hWin; omega)
  have hqEnc : (keyIndGame S).encQ t = layEnc sEnc (keyIndQLay S) ((pqKeyIndCodec S).qenc t) :=
    keyIndQ_layEnc S t
  have hqOK := keyIndQ_layOK S t
  have hqFit := valFitsW_of_noNatList sEnc (keyIndQLay S) (keyIndQLay_noList S)
    ((pqKeyIndCodec S).qenc t) (by rw [← hqEnc]; exact hin.1)
  rcases kk with ⟨_ | _ | kk_n, hkk_lt⟩
  · have hkk : (⟨0, hkk_lt⟩ : Fin 2) = 0 := rfl
    rw [hkk] at hkind hrem ⊢
    have hk0 : keyIndQueryKind t = 0 := Fin.ext hkind
    set rem' := Function.update rem 0 (rem 0 - 1)
    have hr0' : rem' 0 ≤ keyIndKindCounts b 0 := by simp only [rem', Function.update_self]; omega
    have hr1' : rem' 1 ≤ keyIndKindCounts b 1 := by
      simp only [rem', Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]; exact hr1
    have hsub0 : keyIndKindCounts b 0 - rem' 0 = (keyIndKindCounts b 0 - rem 0) + 1 := by
      simp only [rem', Function.update_self]; omega
    have hsub1 : keyIndKindCounts b 1 - rem' 1 = keyIndKindCounts b 1 - rem 1 := by
      simp only [rem', Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
    have hHm' : P.hp (keyIndKindCounts b 0 - rem' 0) (keyIndKindCounts b 1 - rem' 1) ≤
        pqCanonHm S b b.q_ro nIO n := by
      have h1 := P.hp_add_fin_le_hm hn hOK
        (Nat.sub_le (keyIndKindCounts b 0) (rem' 0)) (Nat.sub_le (keyIndKindCounts b 1) (rem' 1))
      omega
    set tB0 := 35 * cm.cost + (3999000000 * (activeMOn S b + 1) + 150 * (n + 1))
    set tS0 := 10000 * activeMDh S b + 50000000
    have htS0_max : tS0 ≤ pqCanonTSMax nIO := tS0_le_pqCanonTSMax_of_ansIO (w := w) hnAns
    have hDelta0 : P.hp (keyIndKindCounts b 0 - rem 0) (keyIndKindCounts b 1 - rem 1) +
        ((70 * (n + 1) + 30000) + tB0) ≤
        P.hp (keyIndKindCounts b 0 - rem' 0) (keyIndKindCounts b 1 - rem' 1) := by
      rw [hsub0, hsub1]; exact hndlHp_step0_arith hHdlC
    have hFuel0 : (hndlHandlePC hw0 (pqCanonFB w nIO)
        (compReq (pqEMF w) P.EC cm)
        (4000000000 * (b.q_total + 1) + 150 * (n + 1))
        (compLen (pqEMF w) P.EC cm)
        (70 * (n + 1) + 30000) tS0 (keyIndQLay S) (layW_keyIndQ S hw64)
        (hndlKeyIndRSer w []) 3).tPre + tB0 +
      (hndlHandlePC hw0 (pqCanonFB w nIO)
        (compReq (pqEMF w) P.EC cm)
        (4000000000 * (b.q_total + 1) + 150 * (n + 1))
        (compLen (pqEMF w) P.EC cm)
        (70 * (n + 1) + 30000) tS0 (keyIndQLay S) (layW_keyIndQ S hw64)
        (hndlKeyIndRSer w []) 3).tSuf + 1 ≤ fuel :=
      stepFuel_kind0_le rcStep hStepPre hStepXMax hStepSuf t hkind hHdlC rfl rfl rfl
    have hboth := hndlStep_phaseOKG_and_touched_at (I := reSampI (pqAuthChalIface C) f)
      (B := B) hw0 RAMMacros.none sEnc P.A_nat
      (pqEMF w) P.EC (pqCanonFB w nIO) (pqCanonHB w nIO) 3
      (compReq (pqEMF w) P.EC cm)
      (P.hp (keyIndKindCounts b 0 - rem 0) (keyIndKindCounts b 1 - rem 1))
      (P.hp (keyIndKindCounts b 0 - rem' 0) (keyIndKindCounts b 1 - rem' 1))
      (pqCanonHm S b b.q_ro nIO n)
      (4000000000 * (b.q_total + 1) + 150 * (n + 1))
      tB0 (70 * (n + 1) + 30000) tS0 fuel
      ((pqCanonHm_add_ts_le S b htS0_max).trans hB)
      (keyIndQLay S) (layW_keyIndQ S hw64) (keyIndQLay_noList S)
      (hndlKeyIndRSer w []) (hndlKeyIndRSer_t w [])
      cm hg le_rfl (fun r => BitCodec.encode ((pqKeyIndCodec S).rdec t r)) id
      (HndlRespInv S b 14563) hResp0
      (pqCanonHm_natWidthAt_of_ramWidthOK hw0 htS0_max hOK)
      hLayout hDelta0 hHm'
      (fun r hr => (hndlKeyIndRSer_time_kind0_le (n := n) hr).1)
      (fun r _ => hndlKeyIndRSer_bits w [] t r)
      snap htch0 hNInv ((keyIndGame S).encQ t) hin hqEnc hqOK hqFit htD (htB0 hk0) hFuel0 hfits
    dsimp only at hboth
    rw [hPC_eq tS0] at hboth
    exact ⟨phaseOKG_mono_rel hboth.1 fun p v ⟨h1, h2⟩ => ⟨h1, hr0', hr1', h2⟩, hboth.2⟩
  · have hkk : (⟨1, hkk_lt⟩ : Fin 2) = 1 := rfl
    rw [hkk] at hkind hrem ⊢
    have hk1ne : keyIndQueryKind t ≠ 0 := by
      intro he; change (keyIndQueryKind t).val = 1 at hkind; rw [he] at hkind; cases hkind
    obtain ⟨sec, rfl⟩ : ∃ sec, t = .roQuery sec := by
      change (keyIndQueryKind t).val = 1 at hkind
      cases t with
      | roQuery sec => exact ⟨sec, rfl⟩
      | _ => simp [keyIndQueryKind] at hkind
    set rem' := Function.update rem 1 (rem 1 - 1)
    have hr0' : rem' 0 ≤ keyIndKindCounts b 0 := by
      simp only [rem', Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]; exact hr0
    have hr1' : rem' 1 ≤ keyIndKindCounts b 1 := by simp only [rem', Function.update_self]; omega
    have hsub0 : keyIndKindCounts b 0 - rem' 0 = keyIndKindCounts b 0 - rem 0 := by
      simp only [rem', Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
    have hsub1 : keyIndKindCounts b 1 - rem' 1 = (keyIndKindCounts b 1 - rem 1) + 1 := by
      simp only [rem', Function.update_self]; omega
    have hHm' : P.hp (keyIndKindCounts b 0 - rem' 0) (keyIndKindCounts b 1 - rem' 1) ≤
        pqCanonHm S b b.q_ro nIO n := by
      have h1 := P.hp_add_fin_le_hm hn hOK
        (Nat.sub_le (keyIndKindCounts b 0) (rem' 0)) (Nat.sub_le (keyIndKindCounts b 1) (rem' 1))
      omega
    set tB1 := 35 * 500 + (49 * (n + 1) + 9100000)
    set tS1 := 15000000
    have htS1_max : tS1 ≤ pqCanonTSMax nIO := by unfold pqCanonTSMax; omega
    have hDelta1 : P.hp (keyIndKindCounts b 0 - rem 0) (keyIndKindCounts b 1 - rem 1) +
        ((70 * (n + 1) + 30000) + tB1) ≤
        P.hp (keyIndKindCounts b 0 - rem' 0) (keyIndKindCounts b 1 - rem' 1) := by
      rw [hsub0, hsub1]; exact hndlHp_step1_arith
    have hFuel1 : (hndlHandlePC hw0 (pqCanonFB w nIO)
        (compReq (pqEMF w) P.EC cm)
        (4000000000 * (b.q_total + 1) + 150 * (n + 1))
        (compLen (pqEMF w) P.EC cm)
        (70 * (n + 1) + 30000) tS1 (keyIndQLay S) (layW_keyIndQ S hw64)
        (hndlKeyIndRSer w []) 3).tPre + tB1 +
      (hndlHandlePC hw0 (pqCanonFB w nIO)
        (compReq (pqEMF w) P.EC cm)
        (4000000000 * (b.q_total + 1) + 150 * (n + 1))
        (compLen (pqEMF w) P.EC cm)
        (70 * (n + 1) + 30000) tS1 (keyIndQLay S) (layW_keyIndQ S hw64)
        (hndlKeyIndRSer w []) 3).tSuf + 1 ≤ fuel :=
      stepFuel_kind1_le rcStep hStepPre hStepXMax hStepSuf (.roQuery sec) hkind
    have hboth := hndlStep_phaseOKG_and_touched_at (I := reSampI (pqAuthChalIface C) f)
      (B := B) hw0 RAMMacros.none sEnc P.A_nat
      (pqEMF w) P.EC (pqCanonFB w nIO) (pqCanonHB w nIO) 3
      (compReq (pqEMF w) P.EC cm)
      (P.hp (keyIndKindCounts b 0 - rem 0) (keyIndKindCounts b 1 - rem 1))
      (P.hp (keyIndKindCounts b 0 - rem' 0) (keyIndKindCounts b 1 - rem' 1))
      (pqCanonHm S b b.q_ro nIO n)
      (4000000000 * (b.q_total + 1) + 150 * (n + 1))
      tB1 (70 * (n + 1) + 30000) tS1 fuel
      ((pqCanonHm_add_ts_le S b htS1_max).trans hB)
      (keyIndQLay S) (layW_keyIndQ S hw64) (keyIndQLay_noList S)
      (hndlKeyIndRSer w []) (hndlKeyIndRSer_t w [])
      cm hg le_rfl (fun r => BitCodec.encode ((pqKeyIndCodec S).rdec (.roQuery sec) r)) id
      (fun r => r = .inl () ∨
        ∃ dk, r = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl dk)))))))) ∧
          DrKeyLenLe 14563 dk)
      (hResp1 sec rfl)
      (pqCanonHm_natWidthAt_of_ramWidthOK hw0 htS1_max hOK)
      hLayout hDelta1 hHm'
      (fun r hr => (hndlKeyIndRSer_time_kind1_le (S := S) (b := b) (n := n) hr).1)
      (fun r _ => hndlKeyIndRSer_bits w [] (.roQuery sec) r)
      snap htch0 hNInv ((keyIndGame S).encQ (.roQuery sec)) hin hqEnc hqOK hqFit htD
      (htB1 hk1ne) hFuel1 hfits
    dsimp only at hboth
    rw [hPC_eq tS1] at hboth
    exact ⟨phaseOKG_mono_rel hboth.1 fun p v ⟨h1, h2⟩ => ⟨h1, hr0', hr1', h2⟩, hboth.2⟩
  · omega

private theorem step_both
    (P : ActiveCompilePkg S b hybridCheck w hWin n nIO C inTy)
    {B : ℕ} (hn : n ≤ nIO) (hnAns : hndlKeyIndAnsBound S b 0 + 2 ^ 18 ≤ nIO)
    (hOK : RAMWidthOK w (2 * pqxdhRAMTimeMin S b b.q_ro nIO) nIO)
    (k : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot numRegs) (st : (hndlStateT S).denote)
    (t : KeyIndQuery S) (kk : Fin 2)
    (hkind : (keyIndGame S).kind t = kk.val) (hrem : 0 < rem kk)
    (hq : ((keyIndGame S).encQ t).length ≤ n)
    (hInv : P.inv (k + 1) rem snap st) (hSt : HndlStateInv S b P.qBud 14563 st)
    (hB : canonSpace S b b.q_ro nIO ≤ B) (htch0 : ∀ a ∈ snap.touched, a < B) :
    let hw0 : 0 < w := ramWordWindow_pos hWin
    let f := pqBaseSampFn w hw0
    let ws := P.ws0.reSamp f
    letI := ws.domCodec
    letI := ws.pairCodec
    let R' := reSampR f P.red
    let fuel := stepFuel w (phaseFuel 35 P.rc.step R'.handle) (hndlKs S b n) (keyIndGame S) t
    PhaseOKG (I := reSampI (pqAuthChalIface C) f) w RAMMacros.none sEnc P.A_nat
      (compilePhase w (pqEMF w) P.EC P.rc.step R'.handle) fuel snap ((keyIndGame S).encQ t)
      R'.handle (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)) id
      (fun (p : List Bool × RAMSnapshot numRegs)
          (v : (_root_.ReductionDsl.keyIndRT : Ty pqAtomicSig).denote × (hndlStateT S).denote) =>
        p.1 = BitCodec.encode ((pqKeyIndCodec S).rdec t v.1) ∧
          P.inv k (Function.update rem kk (rem kk - 1)) p.2 v.2) ∧
    (∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere (wireAnsPred (I := reSampI (pqAuthChalIface C) f) P.A_nat)
        (ramRunPhase (spec := wireSpec (reSampI (pqAuthChalIface C) f)) w RAMMacros.none
          (compilePhase w (pqEMF w) P.EC P.rc.step R'.handle) fuel snap ((keyIndGame S).encQ t)) →
      ∀ a ∈ c_end.touched, a < B) := by
  intro hw0 f ws R' fuel
  let _ := ws.domCodec
  let _ := ws.pairCodec
  have hw64 : 64 ≤ w := ramWordWindow_ge64 hWin
  have hParts := hndlCanonRC_step_parts hw0 hw64 (pqEMF w) P.EC R' P.inLay P.hInLayW b n nIO
  have hEqH : R'.handle = reSampC f P.handleC := rfl
  have hPC : ∀ tS,
      compilePhase w (pqEMF w) P.EC
        (hndlHandlePC hw0 (pqCanonFB w nIO) (compReq (pqEMF w) P.EC R'.handle)
          (4000000000 * (b.q_total + 1) + 150 * (n + 1)) (compLen (pqEMF w) P.EC R'.handle)
          (70 * (n + 1) + 30000) tS (keyIndQLay S) (layW_keyIndQ S hw64)
          (hndlKeyIndRSer w []) 3) R'.handle =
      compilePhase w (pqEMF w) P.EC P.rc.step R'.handle := fun tS =>
    (compilePhase_hndlHandlePC_tS_eq hw0 (pqEMF w) P.EC _ _ _ _ _ tS (26 * (n + 1) + 50000000)
      (keyIndQLay S) (layW_keyIndQ S hw64) (hndlKeyIndRSer w []) 3 R'.handle).trans
      (congrArg (fun pc => compilePhase w (pqEMF w) P.EC pc R'.handle)
        (hndlCanonRC_step_def hw0 hw64 (pqEMF w) P.EC R' P.inLay P.hInLayW b n nIO).symm)
  have hCost : R'.handle.cost ≤ 50000 * (activeMOn S b + 1) := by
    change (reSampC f P.handleC).cost ≤ _; rw [cost_reSampC f P.handleC]; exact P.hHdlCostLe
  have hLay : LayoutOK (pqCanonFB w nIO) (pqCanonHB w nIO) 3 (compReq (pqEMF w) P.EC R'.handle) :=
    pqCanonLayoutOK P.hReqLe.2.1
  have hTB0 : keyIndQueryKind t = 0 →
      35 * costAtS R'.handle (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)) +
        exactX (I := reSampI (pqAuthChalIface C) f) P.A_nat (pqEMF w) P.EC
          R'.handle (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)) ≤
        35 * R'.handle.cost + (3999000000 * (activeMOn S b + 1) + 150 * (n + 1)) := fun hk0 =>
    Nat.add_le_add (Nat.mul_le_mul_left 35 (costAtS_le_cost _ _)) (P.hExHdl0 hSt t hq hk0)
  have hTB1 : keyIndQueryKind t ≠ 0 →
      35 * costAtS R'.handle (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)) +
        exactX (I := reSampI (pqAuthChalIface C) f) P.A_nat (pqEMF w) P.EC
          R'.handle (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)) ≤
        35 * 500 + (49 * (n + 1) + 9100000) := fun hk1ne => by
    obtain ⟨sec, rfl⟩ : ∃ sec, t = .roQuery sec := by
      cases t with
      | roQuery sec => exact ⟨sec, rfl⟩
      | _ => simp [keyIndQueryKind] at hk1ne
    exact Nat.add_le_add (Nat.mul_le_mul_left 35 (P.hRoCostAtS st sec))
      (P.hExHdl1 hSt (.roQuery sec) hq hk1ne)
  have hR0 : ∀ v ∈ gsupp (reSampI (pqAuthChalIface C) f) P.A_nat
      (wireEval R'.handle (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil))),
      HndlRespInv S b 14563 v.1 := fun v hv =>
    (P.hHdlInvNat hSt t v ((congrArg (v ∈ ·) (P.hGsuppReSamp P.A_nat P.handleC _)).mp hv)).1
  have hR1 : ∀ sec, t = .roQuery sec →
      ∀ v ∈ gsupp (reSampI (pqAuthChalIface C) f) P.A_nat
        (wireEval R'.handle (.cons st (.cons ((pqKeyIndCodec S).qenc (.roQuery sec)) .nil))),
      v.1 = .inl () ∨
        ∃ dk, v.1 = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl dk)))))))) ∧
          DrKeyLenLe 14563 dk := fun sec _ v hv =>
    P.hHdlRoShape hSt sec v ((congrArg (v ∈ ·) (P.hGsuppReSamp P.A_nat P.handleC _)).mp hv)
  exact P.step_both_gen hn hnAns hOK rem snap st t kk hkind hrem hq hInv.1 hInv.2.1 hInv.2.2
    hB htch0 R'.handle P.rc.step hParts.1 hParts.2.1 hParts.2.2 hPC hCost hLay
    (P.hRedGen.handleAt P.hXBHdl)
    ((P.hFitsReSamp P.handleC _).mpr (P.hHdlFits hSt t hq)) hTB0 hTB1 hR0 hR1

/-- Unified `Arm1PhaseFacts` builder for any `ActiveCompilePkg`. -/
noncomputable def phaseFacts
    (P : ActiveCompilePkg S b hybridCheck w hWin n nIO C inTy)
    (hn : n ≤ nIO) (hnAns : hndlKeyIndAnsBound S b 0 + 2 ^ 18 ≤ nIO)
    (hOK : RAMWidthOK w (2 * pqxdhRAMTimeMin S b b.q_ro nIO) nIO) :
    let hw0 : 0 < w := ramWordWindow_pos hWin
    let f := pqBaseSampFn w hw0
    let ws := P.ws0.reSamp f
    letI := ws.domCodec
    letI := ws.pairCodec
    Arm1PhaseFacts b w n nIO (keyIndKindCounts b) P.wire
      (wireBridgeT (reSampI (pqAuthChalIface C) f)) 35 sEnc P.A_nat
      (pqEMF w) P.EC (reSampR f P.red) P.rc (hndlKs S b n) := by
  intro hw0 f ws
  let _ := ws.domCodec
  let _ := ws.pairCodec
  have hnIO18 : 2 ^ 18 ≤ nIO := by omega
  exact {
    Inv := P.inv
    Reach := fun _ _ st => HndlStateInv S b P.qBud 14563 st
    init := fun x hx => (P.init_both hn hOK x hx).1
    reachInit := fun x _ v hv =>
      P.hInitInvNat x v ((congrArg (v ∈ ·) (P.hGsuppReSamp P.A_nat P.initC _)).mp hv)
    step := fun k rem snap st t kk hkind hrem hq hInv hSt =>
      phaseOKG_mono_rel
        (P.step_both (B := max (canonSpace S b b.q_ro nIO) (snap.touched.sup id + 1))
          hn hnAns hOK k rem snap st t kk hkind hrem hq hInv hSt (le_max_left _ _)
          (fun a ha => lt_of_le_of_lt (Finset.le_sup (f := id) ha)
            (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)))).1
        fun p v ⟨h1, h2⟩ =>
          ⟨by rw [h1]; exact keyIndGame_decR_encode S t ((pqKeyIndCodec S).rdec t v.1), h2⟩
    reachStep := fun _ _ st t _ _ _ _ hSt v hv =>
      (P.hHdlInvNat hSt t v ((congrArg (v ∈ ·) (P.hGsuppReSamp P.A_nat P.handleC _)).mp hv)).2
    fin := fun k rem snap st c₀ _ hInv hSt =>
      phaseOKG_mono_rel
        (P.fin_both (B := max (canonSpace S b b.q_ro nIO) (snap.touched.sup id + 1))
          hn hnIO18 hOK k rem snap st c₀ hInv hSt (le_max_left _ _)
          (fun a ha => lt_of_le_of_lt (Finset.le_sup (f := id) ha)
            (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)))).1
        fun p o h => by
          rw [h, boolSer_bits]
          change decodeOrDefault false (BitCodec.encode o) = o
          have hB := lawfulBitCodec_bool o []
          simp only [List.append_nil] at hB
          simp only [decodeOrDefault, hB] }

/-- Unified `Arm1RunFacts` builder for any `ActiveCompilePkg`. -/
theorem runFacts
    (P : ActiveCompilePkg S b hybridCheck w hWin n nIO C inTy)
    (hn : n ≤ nIO) (hnAns : hndlKeyIndAnsBound S b 0 + 2 ^ 18 ≤ nIO)
    (hOK : RAMWidthOK w (2 * pqxdhRAMTimeMin S b b.q_ro nIO) nIO) :
    let hw0 : 0 < w := ramWordWindow_pos hWin
    let f := pqBaseSampFn w hw0
    let ws := P.ws0.reSamp f
    letI := ws.domCodec
    letI := ws.pairCodec
    Arm1RunFacts S (P.phaseFacts hn hnAns hOK) b.q_ro
      (pqCanonQFix S b b.q_ro) (pqCanonQKind S b b.q_ro) (pqCanonQFix S b b.q_ro)
      pqChalAnsBudget ws.wireIso := by
  intro hw0 f ws
  let _ := ws.domCodec
  let _ := ws.pairCodec
  have hnIO18 : 2 ^ 18 ≤ nIO := by omega
  obtain ⟨hQInitR, hQHandR, hQFinR⟩ := queries_reSampR_parts f P.red
  refine ⟨P.hShortToNat, ?_, ?_, ?_⟩
  · intro x hx o ho out c heq
    subst heq
    have hboth := P.init_both hn hOK x hx
    have htch := touched_lt_of_phaseOKG_wireIso ws.wireIso hboth.1 P.hShortToNat hboth.2 ho
    have ho0 : some (out, c) ∈ supportWhere (ShortAnsAt (primSpec + C.spec) pqChalAnsBudget) _ :=
      (congrArg (some (out, c) ∈ ·) (supportAnsAt_eq_supportWhere _ _)).mp ho
    have ho' := supportWhere_iso_subset ws.wireIso (ShortAnsAt (primSpec + C.spec) pqChalAnsBudget) _
      ((congrArg (some (out, c) ∈ supportWhere (ShortAnsAt (primSpec + C.spec) pqChalAnsBudget) ·)
        (ramRunPhase_transport ws.wireIso _ _ _ _ _ _)).mp ho0)
    obtain ⟨out', c', hEq', -, hQ, _, -, -, -⟩ :=
      phaseOKG_where_halts_queries (I := reSampI (pqAuthChalIface C) f) w RAMMacros.none
        sEnc P.A_nat _ _ _ _ _ _ id _ hboth.1 _
        (fun g x' y ⟨a', h1, h2⟩ => h2 ▸ P.hShortToNat g x' a' h1) _ ho'
    cases hEq'
    have hQ0 : (reSampR f P.red).init.queries (I := reSampI (pqAuthChalIface C) f)
        (fun _ => 1) (fun _ => 0) = 0 := hQInitR.trans P.hInitQZero
    exact ⟨(hQ.trans (le_of_eq hQ0)).trans (Nat.zero_le _), card_touched_le_of_lt htch, htch,
      (), out, rfl⟩
  · intro k rem snap st t kk hkind hrem hq hInv hSt htch0 o ho out c heq
    subst heq
    have hboth := P.step_both hn hnAns hOK k rem snap st t kk hkind hrem hq hInv hSt le_rfl htch0
    have htch := touched_lt_of_phaseOKG_wireIso ws.wireIso hboth.1 P.hShortToNat hboth.2 ho
    have ho0 : some (out, c) ∈ supportWhere (ShortAnsAt (primSpec + C.spec) pqChalAnsBudget) _ :=
      (congrArg (some (out, c) ∈ ·) (supportAnsAt_eq_supportWhere _ _)).mp ho
    have ho' := supportWhere_iso_subset ws.wireIso (ShortAnsAt (primSpec + C.spec) pqChalAnsBudget) _
      ((congrArg (some (out, c) ∈ supportWhere (ShortAnsAt (primSpec + C.spec) pqChalAnsBudget) ·)
        (ramRunPhase_transport ws.wireIso _ _ _ _ _ _)).mp ho0)
    obtain ⟨out', c', hEq', -, hQall, v, -, -, hRel⟩ :=
      phaseOKG_where_halts_queries (I := reSampI (pqAuthChalIface C) f) w RAMMacros.none
        sEnc P.A_nat _ _ _ _ _ _ id _ hboth.1 _
        (fun g x' y ⟨a', h1, h2⟩ => h2 ▸ P.hShortToNat g x' a' h1) _ ho'
    cases hEq'
    let v1 : (_root_.ReductionDsl.keyIndRT : Ty pqAtomicSig).denote := v.1
    have hOutEq : out = BitCodec.encode ((pqKeyIndCodec S).rdec t v1) := hRel.1
    have hOutCan : out = BitCodec.encode ((keyIndGame S).decR t out) := by
      rw [hOutEq, keyIndGame_decR_encode S t ((pqKeyIndCodec S).rdec t v1)]
    refine ⟨?_, card_touched_le_of_lt htch, htch, hOutCan⟩
    rcases kk with ⟨_ | _ | kk_n, hkk_lt⟩
    · have hkk : (⟨0, hkk_lt⟩ : Fin 2) = 0 := rfl
      rw [hkk]
      have hQle : (reSampR f P.red).handle.queries (I := reSampI (pqAuthChalIface C) f)
          (fun _ => 1) (fun _ => 0) ≤ activeMSend S b + 12 :=
        (le_of_eq hQHandR).trans P.hHdlQLe
      exact (hQall.trans hQle).trans (activeMSend_add_12_le_pqCanonQKind0 S b b.q_ro)
    · have hkk : (⟨1, hkk_lt⟩ : Fin 2) = 1 := rfl
      rw [hkk] at hkind ⊢
      obtain ⟨sec, rfl⟩ : ∃ sec, t = .roQuery sec := by
        change (keyIndQueryKind t).val = 1 at hkind
        cases t with
        | roQuery sec => exact ⟨sec, rfl⟩
        | _ => simp [keyIndQueryKind] at hkind
      obtain ⟨out'', c'', hEq'', -, hQ1⟩ :=
        phaseOKG_guarded_where_halts_queries (I := reSampI (pqAuthChalIface C) f) w RAMMacros.none
          sEnc P.A_nat (fun _ _ => True) 1 _ _ _ _ _ _ id _ hboth.1 (P.hRoGuarded st sec)
          _ (fun g x' y _ ⟨a', h1, h2⟩ => h2 ▸ P.hShortToNat g x' a' h1) _ ho'
      cases hEq''
      exact hQ1.trans (one_le_pqCanonQKind1 S b b.q_ro)
    · omega
  · intro k rem snap st c₀ _ hInv hSt htch0 o ho out c heq
    subst heq
    have hboth := P.fin_both hn hnIO18 hOK k rem snap st c₀ hInv hSt le_rfl htch0
    have htch := touched_lt_of_phaseOKG_wireIso ws.wireIso hboth.1 P.hShortToNat hboth.2 ho
    have ho0 : some (out, c) ∈ supportWhere (ShortAnsAt (primSpec + C.spec) pqChalAnsBudget) _ :=
      (congrArg (some (out, c) ∈ ·) (supportAnsAt_eq_supportWhere _ _)).mp ho
    have ho' := supportWhere_iso_subset ws.wireIso (ShortAnsAt (primSpec + C.spec) pqChalAnsBudget) _
      ((congrArg (some (out, c) ∈ supportWhere (ShortAnsAt (primSpec + C.spec) pqChalAnsBudget) ·)
        (ramRunPhase_transport ws.wireIso _ _ _ _ _ _)).mp ho0)
    obtain ⟨out', c', hEq', -, hQ, v, -, -, hRel⟩ :=
      phaseOKG_where_halts_queries (I := reSampI (pqAuthChalIface C) f) w RAMMacros.none
        sEnc P.A_nat _ _ _ _ _ _ id _ hboth.1 _
        (fun g x' y ⟨a', h1, h2⟩ => h2 ▸ P.hShortToNat g x' a' h1) _ ho'
    cases hEq'
    let vB : Bool := v
    have hOutEq : out = (boolSer w []).bits vB := hRel
    have hQ0 : (reSampR f P.red).finish.queries (I := reSampI (pqAuthChalIface C) f)
        (fun _ => 1) (fun _ => 0) = 0 :=
      hQFinR.trans (hndlFinishQuadC_queries_zero S b hybridCheck)
    have hDec : P.wire.cOut.decode out = some (vB, []) := by
      change BitCodec.decode out = some (vB, [])
      rw [hOutEq, boolSer_bits]
      simpa only [List.append_nil] using lawfulBitCodec_bool vB []
    exact ⟨(hQ.trans (le_of_eq hQ0)).trans (Nat.zero_le _), card_touched_le_of_lt htch, htch,
      vB, [], hDec⟩

/-- Unified honest-response chain closure for any `ActiveCompilePkg`. -/
theorem honestResp
    (P : ActiveCompilePkg S b hybridCheck w hWin n nIO C inTy)
    (nAns : ℕ) (hn : n ≤ nIO) (hnAns : hndlKeyIndAnsBound S b 0 + 2 ^ 18 ≤ nIO)
    (hOK : RAMWidthOK w (2 * pqxdhRAMTimeMin S b b.q_ro nIO) nIO) :
    HndlRAMHandleChainHonestResp P.wire P.transducer w RAMMacros.none 2 b.q_total
      (keyIndKindCounts b) n (hndlKeyIndAnsBudget S b nAns) P.InHonest P.AnsHonest := by
  have hw0 : 0 < w := ramWordWindow_pos hWin
  let f := pqBaseSampFn w hw0
  let ws := P.ws0.reSamp f
  let _ := ws.domCodec
  let _ := ws.pairCodec
  let R' := reSampR f P.red
  let P_hon : ∀ q : (wireSpec (reSampI (pqAuthChalIface C) f)).Domain,
      (wireSpec (reSampI (pqAuthChalIface C) f)).Range q → Prop :=
    fun q y => ∃ a', P.AnsHonest (ws.wireIso.toQ q) a' ∧ ws.wireIso.ansBack q a' = y
  have hPA_nat : ∀ g x y, P_hon ⟨g, x⟩ y → P.A_nat g x y := by
    rintro g x y ⟨a', ha', rfl⟩; exact P.hHonToNat g x a' ha'
  have hPA_hon : ∀ g x y, P_hon ⟨g, x⟩ y → P.A_hon g x y := by
    rintro g x y ⟨a', ha', rfl⟩; exact P.hHonToHon g x a' ha'
  let InvH : ℕ → (Fin 2 → ℕ) → RAMSnapshot numRegs → Prop := fun k rem snap =>
    ∃ st, P.inv k rem snap st ∧ StateOK S b P.qBud 3168 P.isKem true st
  unfold transducer
  refine hndlHandleChainHonestResp_of_inv P.wire
    (withKindFuels (compileRedB 35 w (pqEMF w) P.EC R' P.rc) (hndlKs S b n))
    w RAMMacros.none 2 b.q_total (keyIndKindCounts b) n (hndlKeyIndAnsBudget S b nAns)
    P.InHonest P.AnsHonest InvH ?_ ?_
  · intro x hx p₀ hp₀
    have hxIO : (P.wire.cIn.encode x).length ≤ nIO := P.hInHonLen x hx
    have hph := (P.init_both hn hOK x hxIO).1
    have hp₀' : p₀ ∈ supportHonest P.AnsHonest
        (evalRAMPhase (spec := primSpec + C.spec) w RAMMacros.none
          (compileRedB 35 w (pqEMF w) P.EC R' P.rc).initP
          (compileRedB 35 w (pqEMF w) P.EC R' P.rc).tInit
          (RAMSnapshot.empty numRegs) (P.wire.cIn.encode x)) :=
      (congrArg (p₀ ∈ supportHonest P.AnsHonest ·)
        (evalRAMPhase_withKindFuels_init (W := primSpec + C.spec) 35 w RAMMacros.none
          (pqEMF w) P.EC R' P.rc (hndlKs S b n) (P.wire.cIn.encode x))).mp hp₀
    exact evalRAMPhase_honest_of_where w RAMMacros.none
      (compileRedB 35 w (pqEMF w) P.EC R' P.rc).initP
      (compileRedB 35 w (pqEMF w) P.EC R' P.rc).tInit
      (RAMSnapshot.empty numRegs) (P.wire.cIn.encode x) P.AnsHonest P.AnsHonest
      (fun _ _ h => h) (fun _ snap' => InvH b.q_total (keyIndKindCounts b) snap') (fun o ho => by
        have ho1 : o ∈ supportWhere P.AnsHonest
            (simulateQ ws.wireIso.impl
              (ramRunPhase (spec := wireSpec (reSampI (pqAuthChalIface C) f)) w RAMMacros.none
                (compileRedB 35 w (pqEMF w) P.EC R' P.rc).initP
                (compileRedB 35 w (pqEMF w) P.EC R' P.rc).tInit
                (RAMSnapshot.empty numRegs) (P.wire.cIn.encode x))) :=
          (congrArg (o ∈ supportWhere P.AnsHonest ·)
            (ramRunPhase_transport ws.wireIso w RAMMacros.none
              (compileRedB 35 w (pqEMF w) P.EC R' P.rc).initP
              (compileRedB 35 w (pqEMF w) P.EC R' P.rc).tInit
              (RAMSnapshot.empty numRegs) (P.wire.cIn.encode x))).mp ho
        obtain ⟨out, c, rfl, -, v, hvW, -, hRel⟩ :=
          phaseOKG_where_halts (I := reSampI (pqAuthChalIface C) f) w RAMMacros.none sEnc
            P.A_nat _ _ _ _ R'.init (.cons x .nil) id _ hph P_hon hPA_nat _
            (supportWhere_iso_subset ws.wireIso P.AnsHonest _ ho1)
        have hvG : v ∈ gsupp (reSampI (pqAuthChalIface C) f) P.A_hon
            (wireEval R'.init (.cons x .nil)) :=
          supportWhere_subset_gsupp (I := reSampI (pqAuthChalIface C) f) P.A_hon P_hon hPA_hon _ hvW
        have hvG' : v ∈ gsupp (pqAuthChalIface C) P.A_hon (wireEval P.initC (.cons x .nil)) :=
          (congrArg (v ∈ ·) (P.hGsuppReSamp P.A_hon P.initC _)).mp hvG
        exact ⟨out, c, rfl, v.2, hRel.2, P.hInitInvHon x hx v hvG'⟩) p₀ hp₀'
  · intro k rem snap hInvH t kk hkind hrem hq p hp
    obtain ⟨st, hInv, hStHon⟩ := hInvH
    have hStNat : HndlStateInv S b P.qBud 14563 st := hndlStateInv_mono (by decide) hStHon.1
    have hph := (P.step_both (B := max (canonSpace S b b.q_ro nIO) (snap.touched.sup id + 1))
      hn hnAns hOK k rem snap st t kk hkind hrem hq hInv hStNat (le_max_left _ _)
      (fun a ha => lt_of_le_of_lt (Finset.le_sup (f := id) ha)
        (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)))).1
    have hp' : p ∈ supportHonest P.AnsHonest
        (evalRAMPhase (spec := primSpec + C.spec) w RAMMacros.none
          (compilePhase w (pqEMF w) P.EC P.rc.step R'.handle)
          (stepFuel w (phaseFuel 35 P.rc.step R'.handle) (hndlKs S b n) (keyIndGame S) t)
          snap ((keyIndGame S).encQ t)) :=
      (congrArg (p ∈ supportHonest P.AnsHonest ·)
        (evalRAMPhase_withKindFuels_handle (W := primSpec + C.spec) 35 w RAMMacros.none
          (pqEMF w) P.EC R' P.rc (hndlKs S b n) (keyIndGame S) t snap)).mp hp
    exact evalRAMPhase_honest_of_where w RAMMacros.none
      (compilePhase w (pqEMF w) P.EC P.rc.step R'.handle)
      (stepFuel w (phaseFuel 35 P.rc.step R'.handle) (hndlKs S b n) (keyIndGame S) t)
      snap ((keyIndGame S).encQ t) P.AnsHonest P.AnsHonest
      (fun _ _ h => h)
      (fun out snap' =>
        out = BitCodec.encode ((keyIndGame S).decR t out) ∧
        out.length ≤ hndlKeyIndAnsBudget S b nAns t ∧
        InvH k (Function.update rem kk (rem kk - 1)) snap')
      (fun o ho => by
        have ho1 : o ∈ supportWhere P.AnsHonest
            (simulateQ ws.wireIso.impl
              (ramRunPhase (spec := wireSpec (reSampI (pqAuthChalIface C) f)) w RAMMacros.none
                (compilePhase w (pqEMF w) P.EC P.rc.step R'.handle)
                (stepFuel w (phaseFuel 35 P.rc.step R'.handle) (hndlKs S b n) (keyIndGame S) t)
                snap ((keyIndGame S).encQ t))) :=
          (congrArg (o ∈ supportWhere P.AnsHonest ·)
            (ramRunPhase_transport ws.wireIso w RAMMacros.none
              (compilePhase w (pqEMF w) P.EC P.rc.step R'.handle)
              (stepFuel w (phaseFuel 35 P.rc.step R'.handle) (hndlKs S b n) (keyIndGame S) t)
              snap ((keyIndGame S).encQ t))).mp ho
        obtain ⟨out, c, rfl, -, v, hvW, -, hRel⟩ :=
          phaseOKG_where_halts (I := reSampI (pqAuthChalIface C) f) w RAMMacros.none sEnc
            P.A_nat _ _ _ _ R'.handle (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)) id _
            hph P_hon hPA_nat _ (supportWhere_iso_subset ws.wireIso P.AnsHonest _ ho1)
        have hvG : v ∈ gsupp (reSampI (pqAuthChalIface C) f) P.A_hon
            (wireEval R'.handle (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil))) :=
          supportWhere_subset_gsupp (I := reSampI (pqAuthChalIface C) f) P.A_hon P_hon hPA_hon _ hvW
        have hvG' : v ∈ gsupp (pqAuthChalIface C) P.A_hon
            (wireEval P.handleC (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil))) :=
          (congrArg (v ∈ ·) (P.hGsuppReSamp P.A_hon P.handleC _)).mp hvG
        obtain ⟨hRespHon, hStHon'⟩ := P.hHdlInvHon hStHon t v hvG'
        have hTag := P.hHdlRespTag st t v hvG'
        let v1 : (_root_.ReductionDsl.keyIndRT : Ty pqAtomicSig).denote := v.1
        have hOutEq : out = BitCodec.encode ((pqKeyIndCodec S).rdec t v1) := hRel.1
        refine ⟨out, c, rfl, ?_, ?_, v.2, hRel.2, hStHon'⟩
        · rw [hOutEq, keyIndGame_decR_encode S t ((pqKeyIndCodec S).rdec t v1)]
        · rw [hOutEq]; exact hndlRespHonest_encode_len_le_budget (n := nAns) t hRespHon hTag) p hp'

/-- Unified `KernelSim1` certificate for any `ActiveCompilePkg`. -/
theorem kernelSim1
    (P : ActiveCompilePkg S b hybridCheck w hWin n nIO C inTy)
    (hnMin : ramWireMin ≤ n) (hn : n ≤ nIO) (hnAns : hndlKeyIndAnsBound S b 0 + 2 ^ 18 ≤ nIO)
    (hOK : RAMWidthOK w (2 * pqxdhRAMTimeMin S b b.q_ro nIO) nIO)
    (oa : OracleComp (unifSpec + keyIndSpec S) Bool)
    (hAdvBnd : AdvGameBounded (keyIndGame S) b.q_total (keyIndKindCounts b) n oa)
    (x : inTy.denote) (hx : (P.wire.cIn.encode x).length ≤ nIO) :
    let hw0 : 0 < w := ramWordWindow_pos hWin
    KernelSim1 P.ws0 (pqBaseSampFn w hw0) P.A_nat P.red P.wire P.transducer w b.q_total oa x := by
  intro hw0
  exact kernelSim1_of_arm1PhaseFacts P.ws0 (pqBaseSampFn w hw0) P.A_nat P.red P.wire
    (fun t => (keyIndQueryKind t).isLt) (P.phaseFacts hn hnAns hOK) oa x hx
    (fun c₀ => by
      change (BitCodec.encode c₀).length ≤ n
      rw [encode_bool_len]; unfold ramWireMin at hnMin; omega)
    hAdvBnd.1 hAdvBnd.2.1 hAdvBnd.2.2

/-- Unified `HndlRes1` certificate for any `ActiveCompilePkg` at general `hnAns`. -/
theorem hndlRes1
    (P : ActiveCompilePkg S b hybridCheck w hWin n nIO C inTy)
    (nAns : ℕ) (hnMin : ramWireMin ≤ n) (hn : n ≤ nIO) (hnAns : hndlKeyIndAnsBound S b 0 + 2 ^ 18 ≤ nIO)
    (hOK : RAMWidthOK w (2 * pqxdhRAMTimeMin S b b.q_ro nIO) nIO) :
    HndlRes1 S b w n (hndlKeyIndAnsBudget S b nAns) nIO b.q_ro (keyIndKindCounts b)
      pqChalAnsBudget P.InHonest P.AnsHonest P.chalPreds ![P.qBud, primQueryBudget S b]
      P.wire P.transducer (KeyIndAdvOK S b) := by
  have hw0 : 0 < w := ramWordWindow_pos hWin
  have hnIO18 : 2 ^ 18 ≤ nIO := by omega
  let f := pqBaseSampFn w hw0
  let ws := P.ws0.reSamp f
  let _ := ws.domCodec
  let _ := ws.pairCodec
  let R' := reSampR f P.red
  have hFuels := hndlCanonRC_all_fuels_ok S b (ramWordWindow_ge64 hWin)
    (by unfold ramWireMin at hnMin; omega) hn (pqEMF w) P.EC R' P.inLay P.hInLayW
    (by change (reSampC f P.initC).cost ≤ _; rw [cost_reSampC f P.initC]
        exact P.hInitCostLe.trans (by omega))
    (by change (reSampC f P.handleC).cost ≤ _; rw [cost_reSampC f P.handleC]
        exact P.hHdlCostLe)
    (by change (reSampC f P.red.finish).cost ≤ _; rw [cost_reSampC f P.red.finish]
        exact hndlFinishQuadC_cost_le (C := C) S b hybridCheck)
  refine {
    budgetAndChain := by
      refine ⟨pqCanonTUnif S b nIO, pqCanonTSplit S b b.q_ro nIO,
        pqCanonQFix S b b.q_ro, pqCanonQFix S b b.q_ro, pqCanonQKind S b b.q_ro,
        pqCanonTUnif_1stage_le_ramTime S b b.q_ro hnIO18,
        pqCanonTSplit_1stage_le_ramTimeSplit S b b.q_ro hnIO18 le_rfl le_rfl,
        hFuels.1, hFuels.2.1, hFuels.2.2, ?_⟩
      let L := (P.phaseFacts hn hnAns hOK).toPhaseLeaves (P.runFacts hn hnAns hOK)
      exact handleChainHaltsByKind_of_inv P.wire P.transducer w RAMMacros.none 2 b.q_total
        (keyIndKindCounts b) (pqCanonQFix S b b.q_ro) (pqCanonQKind S b b.q_ro)
        (pqCanonQFix S b b.q_ro) n nIO (canonSpace S b b.q_ro nIO) pqChalAnsBudget
        L.Good L.init L.fin L.step
    honestResp := P.honestResp nAns hn hnAns hOK
    queryCaps := fun x _ hx oa hAdvBnd _ j => by
      have hSim := P.kernelSim1 hnMin hn hnAns hOK oa hAdvBnd x hx
      refine res1_assoc_queryCaps_of_kernelSim1_q P.ws0 P.hCompat f P.A_nat (fun _ _ => True)
        P.red P.wire P.transducer w b.q_total P.chalPreds ![P.qBud, primQueryBudget S b]
        (fun g x' a _ ha => P.hShortToNat g x' a ha) oa x hSim
        (wireQueriesWithin_true (reSampI (pqAuthChalIface C) f) _)
        (fun j' =>
          reSampR_eval_isQueryBoundP f (pqBaseSampFn_deq w hw0) (fun _ => rfl)
            (fun t => assocPred (P.chalPreds j') t = true)
            (fun u => by simp [assocPred]) P.red (fun _ => oa) x
            (P.hQueryCapsEval oa hAdvBnd x j'))
        j }

end ActiveCompilePkg

/-- Shared `pqCanonFB, pqCanonHB ≤ 2 ^ 192` bound from `RAMWidthOK`. -/
theorem pqCanonFB_HB_le_two_pow_192_active {S : Setup} {b : QueryBudget} {w q_off nIO : ℕ}
    (hWin : RAMWordWindow w) (hOK : RAMWidthOK w (2 * pqxdhRAMTimeMin S b q_off nIO) nIO) :
    pqCanonFB w nIO ≤ 2 ^ 192 ∧ pqCanonHB w nIO ≤ 2 ^ 192 := by
  have hsp := canonSpace_lt_two_pow_w_of_ramWidthOK hOK
  have h4 := pqCanon_overhead_slack_4x S b (w := w) (q_off := q_off) (nIO := nIO)
    (by have := hWin.1; omega)
  have hpow : 2 ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) hWin.2
  dsimp only [canonSpace, pqCanonHB] at hsp h4 ⊢
  omega

/-- Shared `compLen ≤ 905000` bound from `compKSB`. -/
theorem compLen_le_905000_of_ksb {ιT ιW : Type} {T : OracleSpec ιT} {Wspec : OracleSpec ιW}
    [BitCodec Wspec.Domain] [BitCodec (Σ q : Wspec.Domain, Wspec.Range q)]
    {I : Iface pqAtomicSig T} {B : Computational.Proofs.WordRAM.Native.PqAnsBridge.PqIfaceAnsBridge I Wspec}
    {w : ℕ} (hWin : RAMWordWindow w)
    (f : Computational.Proofs.WordRAM.Compile.ReSamp.SampFn I)
    (hI : (reSampI I f).smp = Computational.Proofs.WordRAM.Compile.PqSampR.pqSampR w (ramWordWindow_pos hWin))
    (Sr : Computational.Proofs.WordRAM.Native.PqQuerySer.PqIfaceQuerySer B w) {Γ t}
    (c : Comp pqAtomicOps I Γ t) {K : Computational.Proofs.WordRAM.Compile.PqMFTightKeyInd.KStats}
    (hk : Computational.Proofs.WordRAM.Compile.PqMFTightKeyInd.compKSB K c = true)
    (hK : K.len + 420 * K.qrys ≤ 905000) :
    compLen (pqEMF w)
      (Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile.pqECNatReSamp w
        (ramWordWindow_pos hWin) f hI Sr
        Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles.keyIndAnsCap)
      (reSampC f c) ≤ 905000 := by
  have hcl := Computational.Proofs.WordRAM.Compile.PqMFTightKeyInd.compLen_pqECNatReSamp_le
    (cap := Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles.keyIndAnsCap)
    hWin.1 f hI Sr (reSampC f c)
  rw [Computational.Proofs.WordRAM.Compile.PqMFTightKeyInd.pqTightCompLen_reSampC,
    Computational.Proofs.WordRAM.Compile.PqMFTightKeyInd.compQueries_reSampC] at hcl
  obtain ⟨-, hL, -, hQ, -⟩ :=
    Computational.Proofs.WordRAM.Compile.PqMFTightKeyInd.compKS_bounds_of_ksb hk
  have hq420 := Nat.mul_le_mul_left 420 hQ
  exact hcl.trans (by omega)

/-- Unified `RawStats1` builder for active HNDL transducers compiled via `hndlCanonRC`,
delegating the phase-stats proof to `CompileShared.rawStats1_of_ksb`. -/
theorem activeTransducer_rawStats {ιW : Type} {Wspec : OracleSpec ιW}
    [BitCodec Wspec.Domain] [BitCodec (Σ q : Wspec.Domain, Wspec.Range q)]
    {C : ChallengerOracle} {B : Computational.Proofs.WordRAM.Native.PqAnsBridge.PqIfaceAnsBridge (pqAuthChalIface C) Wspec}
    {inTy : Ty pqAtomicSig}
    (S : Setup) (b : QueryBudget) {w n nIO L1 L2 L3 W_sum Q_cnt H_cnt : ℕ}
    (hWin : RAMWordWindow w) (hOK : RAMWidthOK w (2 * pqxdhRAMTimeMin S b b.q_ro nIO) nIO)
    (Sr : Computational.Proofs.WordRAM.Native.PqQuerySer.PqIfaceQuerySer B w)
    (hSr : Computational.Proofs.WordRAM.Compile.PqMFTightNoQHM.QuerySerNoQHM Sr)
    (R₀ : CostedReduction pqAtomicOps (pqAuthChalIface C) (keyIndSpec S) (pqKeyIndCodec S)
      inTy .unit .bool .bool)
    (inLay : Lay inTy) (hInLayW : LayW w inLay)
    {K1 K2 K3 : Computational.Proofs.WordRAM.Compile.PqMFTightKeyInd.KStats}
    (hk1 : Computational.Proofs.WordRAM.Compile.PqMFTightKeyInd.compKSB K1 R₀.init = true)
    (hk2 : Computational.Proofs.WordRAM.Compile.PqMFTightKeyInd.compKSB K2 R₀.handle = true)
    (hk3 : Computational.Proofs.WordRAM.Compile.PqMFTightKeyInd.compKSB K3 R₀.finish = true)
    (hK1_905 : K1.len + 420 * K1.qrys ≤ 905000)
    (hK2_905 : K2.len + 420 * K2.qrys ≤ 905000)
    (hK3_905 : K3.len + 420 * K3.qrys ≤ 905000)
    {litW : ℕ}
    (hLit : Computational.Proofs.WordRAM.Compile.CodeSize.compLitW R₀.init +
      Computational.Proofs.WordRAM.Compile.CodeSize.compLitW R₀.handle +
      Computational.Proofs.WordRAM.Compile.CodeSize.compLitW R₀.finish ≤ litW)
    (hL1 : K1.len + 420 * K1.qrys + 12001 ≤ L1)
    (hL2 : K2.len + 420 * K2.qrys + 12001 ≤ L2)
    (hL3 : K3.len + 420 * K3.qrys + 12001 ≤ L3)
    (hL20 : L1 ≤ 2 ^ 20 ∧ L2 ≤ 2 ^ 20 ∧ L3 ≤ 2 ^ 20)
    (hR1 : 3 + 7 * K1.nodes ≤ 2 ^ 20)
    (hR2 : 3 + 7 * K2.nodes ≤ 2 ^ 20)
    (hR3 : 3 + 7 * K3.nodes ≤ 2 ^ 20)
    (hW : 1552 + litW + (K1.opW + K2.opW + K3.opW) +
      (K1.samps + K2.samps + K3.samps) * (47 * 386) +
      (K1.qrys + K2.qrys + K3.qrys) * (5 * 386) ≤ W_sum)
    (hQ : K1.qrys + K2.qrys + K3.qrys ≤ Q_cnt)
    (hH : Q_cnt + 3 ≤ H_cnt)
    (hInitPC :
      ∀ (EC : ExtCodeC pqAtomicOps (reSampI (pqAuthChalIface C) (pqBaseSampFn w (ramWordWindow_pos hWin)))),
        compLen (pqEMF w) EC (reSampR (pqBaseSampFn w (ramWordWindow_pos hWin)) R₀).init ≤ 905000 →
        Computational.Proofs.WordRAM.Compile.PqMFTightKeyInd.NatPhaseOK (2 ^ 20) 12000 776 3
          (hndlCanonRC (ramWordWindow_pos hWin) (ramWordWindow_ge64 hWin) (pqEMF w) EC
            (reSampR (pqBaseSampFn w (ramWordWindow_pos hWin)) R₀) inLay hInLayW b n nIO).init) :
    let hw0 := ramWordWindow_pos hWin
    let EC := Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile.pqECNatReSamp w hw0
      (pqBaseSampFn w hw0) rfl Sr Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles.keyIndAnsCap
    let rc := hndlCanonRC hw0 (ramWordWindow_ge64 hWin) (pqEMF w) EC
      (reSampR (pqBaseSampFn w hw0) R₀) inLay hInLayW b n nIO
    Computational.Proofs.WordRAM.Compile.PqMFTightReloc.RawStats1 (2 ^ 20) L1 L2 L3 W_sum
      Q_cnt H_cnt 0
      (withKindFuels (compileRedB 35 w (pqEMF w) EC (reSampR (pqBaseSampFn w hw0) R₀) rc)
        (hndlKs S b n)) := by
  intro hw0 EC rc
  obtain ⟨hFB, _⟩ := pqCanonFB_HB_le_two_pow_192_active hWin hOK
  have hre1 : (reSampR (pqBaseSampFn w hw0) R₀).init = reSampC (pqBaseSampFn w hw0) R₀.init := rfl
  have hre2 : (reSampR (pqBaseSampFn w hw0) R₀).handle = reSampC (pqBaseSampFn w hw0) R₀.handle := rfl
  have hre3 : (reSampR (pqBaseSampFn w hw0) R₀).finish = reSampC (pqBaseSampFn w hw0) R₀.finish := rfl
  have hL1_905 : compLen (pqEMF w) EC (reSampR (pqBaseSampFn w hw0) R₀).init ≤ 905000 :=
    hre1.symm ▸ compLen_le_905000_of_ksb hWin (pqBaseSampFn w hw0) rfl Sr R₀.init hk1 hK1_905
  have hL2_905 : compLen (pqEMF w) EC (reSampR (pqBaseSampFn w hw0) R₀).handle ≤ 905000 :=
    hre2.symm ▸ compLen_le_905000_of_ksb hWin (pqBaseSampFn w hw0) rfl Sr R₀.handle hk2 hK2_905
  have hL3_905 : compLen (pqEMF w) EC (reSampR (pqBaseSampFn w hw0) R₀).finish ≤ 905000 :=
    hre3.symm ▸ compLen_le_905000_of_ksb hWin (pqBaseSampFn w hw0) rfl Sr R₀.finish hk3 hK3_905
  have hpc1 : Computational.Proofs.WordRAM.Compile.PqMFTightKeyInd.NatPhaseOK (2 ^ 20) 12000 776 3 rc.init :=
    hInitPC EC hL1_905
  have hpc2 : Computational.Proofs.WordRAM.Compile.PqMFTightKeyInd.NatPhaseOK (2 ^ 20) 12000 388 3 rc.step :=
    CompileShared.hndlHandlePC_phaseOK20 S (room := compReq (pqEMF w) EC (reSampR (pqBaseSampFn w hw0) R₀).handle)
      (xMax := 4000000000 * (b.q_total + 1) + 150 * (n + 1)) (tD := 70 * (n + 1) + 30000)
      (tS := 26 * (n + 1) + 50000000) (dst := 3) hWin.1 hWin.2 hFB (by decide) hL2_905
  have hpc3 : Computational.Proofs.WordRAM.Compile.PqMFTightKeyInd.NatPhaseOK (2 ^ 20) 12000 388 3 rc.fin :=
    CompileShared.natFinishPC_phaseOK20_bool (room := compReq (pqEMF w) EC (reSampR (pqBaseSampFn w hw0) R₀).finish)
      (xMax := Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveCostX.hndlXFin S b)
      (tD := 70 * (nIO + 1) + 30000) (tS := 100 * (nIO + 1) + 40000000) (dst := 3)
      hWin.1 hWin.2 hFB (by decide) hL3_905
  have hRes := CompileShared.rawStats1_of_ksb (cap := Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles.keyIndAnsCap)
    hWin.1 hWin.2 (by unfold Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles.keyIndAnsCap; decide)
    (pqBaseSampFn w hw0) rfl Sr hSr R₀ rc (hndlKs S b n) hpc1 hpc2 hpc3
    (Computational.Proofs.WordRAM.Compile.PqMFTightNoQHM.noQHM_natInitPC _ _ _ _ _ _ _ _ _ _
      (Computational.Proofs.WordRAM.Compile.PqMFTightNoQHM.noQHM_unitSer w []) _)
    (DhRespSer.noQHM_hndlHandlePC _ _ _ _ _ _ _ _ _ (DhRespSer.noQHM_hndlKeyIndRSer w []) _)
    (Computational.Proofs.WordRAM.Compile.PqMFTightNoQHM.noQHM_natFinishPC _ _ _ _ _ _ _ _ _
      (Computational.Proofs.WordRAM.Compile.PqMFTightNoQHM.noQHM_boolSer w []) _)
    hk1 hk2 hk3 hLit hL1 hL2 hL3 hL20 hR1 hR2 hR3 hW hQ hH
  exact hRes

end Computational.Proofs.Hndl.WordRAM.Pqxdh.CompileActiveCore
