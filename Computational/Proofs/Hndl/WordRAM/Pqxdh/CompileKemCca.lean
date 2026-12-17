/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveEval -- proof-setup: allow-public-import
public import Computational.Proofs.Hndl.WordRAM.Pqxdh.Link1 -- proof-setup: allow-public-import
public import Computational.Proofs.Hndl.WordRAM.Pqxdh.Wire -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.PqMFTightReloc -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly -- proof-setup: allow-public-import
import Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveCostX
import Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveExactX
import Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveFitsQueries
import Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveHandleInv
import Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveProgs
import Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveStateBounds
import Computational.Proofs.Hndl.WordRAM.Pqxdh.CompileActiveCore
import Computational.Proofs.Hndl.WordRAM.Pqxdh.CompileBase
import Computational.Proofs.Hndl.WordRAM.Pqxdh.CompileShared
import Computational.Proofs.Hndl.WordRAM.Pqxdh.DhRespSer
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.CompileSim
import Computational.Proofs.WordRAM.Compile.CompCompile
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.MacroWord.Ser
import Computational.Proofs.WordRAM.Compile.PqMFTable
import Computational.Proofs.WordRAM.Compile.PqMFTightKeyInd
import Computational.Proofs.WordRAM.Compile.PqMFTightNoQHM
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Compile.ReSampDist
import Computational.Proofs.WordRAM.Form1.AdvTransfer
import Computational.Proofs.WordRAM.Form1.KindFuel
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp
import Computational.Proofs.WordRAM.Form1.Pqxdh.Desc
import Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile
import Computational.Proofs.WordRAM.Form1.Pqxdh.Link
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiQueryCaps
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt
import Computational.Proofs.WordRAM.Link.PqxdhLink1Witness
import Computational.Proofs.WordRAM.Link.PqxdhLink2Witness
import Computational.Proofs.WordRAM.Native.DesSlope
import Computational.Proofs.WordRAM.Native.PqPhaseLaySer

/-!
# Native Word-RAM Compilation & `InSecKemIndCca` Closure for HNDL Active Reductions (`CompileKemCca`)

Instantiates `CompileActiveCore.ActiveCompilePkg` for `hndlKemCcaRunRed`, exporting
`hndlKemCcaTransducer`, `kemHndlRes1`, `kemCcaAdvOf_eq_dslKemCcaAdv`, and `dslKemCcaAdv_le_inSec`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Hndl.WordRAM.Pqxdh.CompileKemCca

open scoped ENNReal
open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits GameAdvRAMWithinAt OracleRAMTransducer RAMMacros
  RAMWidthOK RAMWordWindow ShortAnsAt ansBudgetSum capQ₀ ramWireMax)
open _root_.ReductionDsl (pqKeyIndCodec)
open _root_.SignalPqxdh (BoundedAdv Bytes CryptoWellFormedPrimitivesδ KeyIndAdversary
  Primitives QueryBudget Setup SetupFits32 isPrimQuery keyIndSpec kyberCtLen kyberPkLen
  primBaseImpl primImpl primQueryBudget primSpec sampleBytes32 sampleKemKeyGen)
open _root_.SignalPqxdh.Security (keyIndKindCounts)
open _root_.SignalPqxdh.Security.RAM (keyIndGame)
open _root_.SignalPqxdh.Security.Abstract (SpqrOutBounded pqxdhAddrBudget pqxdhDescH pqxdhTimeH
  primAnsBudget ramWireMin)
open _root_.SignalPqxdh.Hndl (InSecKemIndCca KemIndCca hndlKemDecQueryBudget hndlKeyIndAnsBound
  hndlKeyIndAnsBudget hndlKeyIndIOBound kemCcaAnsBudget kemCcaSpec kemIndCcaExp)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_bytes_len
  encode_option_none_len encode_option_some_len encode_prod_len primImpl_shortAnsAt
  shortAnsAt_sigmaCodec_iff shortAnsAt_sum_inl_iff shortAnsAt_sum_inr_iff)
open Computational.Proofs.WordRAM.Compile.CompileSim (compileRedB)
open Computational.Proofs.WordRAM.Compile.CompCompile (compLen compReq)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.PqMFTable (pqEMF)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampC reSampI reSampR)
open Computational.Proofs.WordRAM.Compile.ReSampDist (liftImpl run_liftImpl)
open Computational.Proofs.WordRAM.Form1.AdvTransfer (ImplClass RunEqD)
open Computational.Proofs.WordRAM.Form1.KindFuel (withKindFuels)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn runEqD_wire_of_kernelSim1)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiQueryCaps (assocPred)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (keyIndAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt (q_total_le_two_pow_192_of_ramWidthOK)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (AdvGameBounded KeyIndAdvOK
  isQueryBoundP_mono_pred liftChalPred pqChalAnsBudget pqxdhRAMTimeMin)
open Computational.Proofs.WordRAM.Link.PqxdhLink1Witness (assocDom capQ_simulateQ_routeUnifAssoc
  sampleBytes32_len simulateQ_routeUnifAssoc_split unifAssocBridge_toQueryImpl)
open Computational.Proofs.WordRAM.Link.PqxdhLink2Witness (simulateQ_capQ_eq_of_restrictAnsAt)
open Computational.Proofs.WordRAM.Native.DesSlope (ndesSlopeTD)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.Wire (KemCcaAnsHonest KemCcaInHonest hndlKemCcaWire
  kemCcaChalPreds kemCcaOracle le_inSecKemIndCca noQHM_pqKemCcaQuerySer pqChalAnsBudget_eq_kemCca
  pqKemCcaIface pqKemCcaQuerySer)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.DhRespSer (hndlKeyIndRSer kemInLay kemInLay_layConst
  kemInLay_layEnc kemInLay_layOK kemInLay_laySlope kemInLay_noList kemIn_valFitsW_of_fits
  layW_kemIn noQHM_hndlHandlePC noQHM_hndlKeyIndRSer)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.Link1 (HndlRes1 hndl_kemCca_link_tight kemCcaAdvOf
  mkHndlKeyIndCtxAt)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.CompileBase (pqECNatKemCca pqKemCcaW_bridgeCompat
  pqKemCcaWireSecW)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.CompileShared (evalDistEq_bind_right_of_support_loc
  eval_reSampR_deq_kemCca hndlHandlePC_phaseOK20 hndlKemCcaNativeAns
  kemCcaAnsHonest_to_hndlKemCcaNativeAns mem_gsupp_dispatchKeyIndQ_ro natFinishPC_phaseOK20_bool
  natInitPC_phaseOK20_kem pqKemCca_pqEMF_redGenOK1HT ramWidthOK_two_ramTimeMin_of_addr
  ramWordWindow_ge64 ramWordWindow_ge8 ramWordWindow_le192 ramWordWindow_pos
  shortAnsAt_pqChal_to_hndlKemCcaNativeAns)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.CompileActiveCore (ActiveCompilePkg
  activeTransducer_rawStats compLen_le_905000_of_ksb hndlActiveHandleC_ro_resp_shape
  pqCanonFB_HB_le_two_pow_192_active)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveProgs (hndlKemCcaHandleC)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveEval (dslKemCcaAdv)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveStateBounds (eval_hndlKemCcaClampedRed_eq_of_honest
  hndlKemCcaClampedInitC hndlKemCcaClampedInitC_inv hndlKemCcaClampedRed
  hndlKemCcaClampedRed_handle_ksb hndlKemCcaClampedRed_init_ksb hndlKemCcaHonestAns
  kemCcaAnsHonest_to_hndlKemCcaHonestAns)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveHandleInv (compFitsW_reSampC_kemCca_iff
  gsupp_reSampC_kemCca_eq hndlKemCcaHandleC_honest_inv hndlKemCcaHandleC_native_inv
  hndlKemCcaHandleC_respTag)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveFitsQueries (hndlKemCcaClampedInitC_compFitsW
  hndlKemCcaClampedInitC_queries_zero hndlKemCcaClampedRed_eval_qDec_bound
  hndlKemCcaClampedRed_eval_qPrim_bound hndlKemCcaHandleC_compFitsW hndlKemCcaHandleC_queries_le
  reSampC_kemCcaHandle_ro_guarded)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveCostX (costAtS_reSampC_kemCcaHandle_ro_le
  hndlCanonRC hndlFinishQuadC_ksb hndlKemCcaClampedInitC_cost_le hndlKemCcaFinishQuadC_compFitsW
  hndlKemCcaHandleC_cost_le hndlKemCcaRunRed hndlKemCcaRunRed_compReq_le hndlKemCcaRunRed_compXB
  hndlKemCcaRunRed_eval hndlKemCcaRunRed_hndlQueryTag hndlKemCcaRunRed_litW_le
  hndlKemCcaRunRed_opsB hndlKs hndlTightCert1_kemCca)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveExactX (exactX_finishQuad_kemCca_le
  exactX_kemCcaHandle_kind0_le exactX_kemCcaHandle_kind1_le exactX_kemCcaInit_le)

local instance : BitCodec kemCcaOracle.spec.Domain :=
  inferInstanceAs (BitCodec kemCcaSpec.Domain)
local instance : BitCodec (Σ q : kemCcaOracle.spec.Domain, kemCcaOracle.spec.Range q) :=
  inferInstanceAs (BitCodec (Σ q : kemCcaSpec.Domain, kemCcaSpec.Range q))

/-- Compiled native macro-free Word-RAM transducer for the HNDL `KemIndCca` active reduction. -/
def hndlKemCcaTransducer (S : Setup) (b : QueryBudget)
    (roMode allowRevealDh hybridCheck : Bool) {w : ℕ} (hWin : RAMWordWindow w) (n nIO : ℕ) :
    OracleRAMTransducer :=
  let hw0 : 0 < w := ramWordWindow_pos hWin
  let hw64 : 64 ≤ w := ramWordWindow_ge64 hWin
  let R₀ := hndlKemCcaRunRed S b roMode allowRevealDh hybridCheck
  let EC := pqECNatKemCca w hw0 keyIndAnsCap
  let rc := hndlCanonRC hw0 hw64 (pqEMF w) EC (reSampR (pqBaseSampFn w hw0) R₀)
    kemInLay (layW_kemIn (ramWordWindow_ge8 hWin)) b n nIO
  withKindFuels (compileRedB 35 w (pqEMF w) EC (reSampR (pqBaseSampFn w hw0) R₀) rc)
    (hndlKs S b n)

/-- Static `RawStats1` certificate for `hndlKemCcaTransducer` (`L = 14k/245k/31k`, `Q ≤ 75`). -/
theorem hndlKemCcaTransducer_rawStats (S : Setup) (b : QueryBudget)
    (roMode allowRevealDh hybridCheck : Bool) {w n nIO : ℕ}
    (hWin : RAMWordWindow w) (hOK : RAMWidthOK w (2 * pqxdhRAMTimeMin S b b.q_ro nIO) nIO) :
    Computational.Proofs.WordRAM.Compile.PqMFTightReloc.RawStats1 (2 ^ 20)
      14000 245000 31000 7500000 75 78 0
      (hndlKemCcaTransducer S b roMode allowRevealDh hybridCheck hWin n nIO) := by
  dsimp only [hndlKemCcaTransducer]
  have hw0 : 0 < w := ramWordWindow_pos hWin
  let R₀ := hndlKemCcaRunRed S b roMode allowRevealDh hybridCheck
  have hq192 := q_total_le_two_pow_192_of_ramWidthOK hWin hOK
  obtain ⟨hFB, hHB⟩ := pqCanonFB_HB_le_two_pow_192_active hWin hOK
  have hk1 : Computational.Proofs.WordRAM.Compile.PqMFTightKeyInd.compKSB _ R₀.init = true :=
    hndlKemCcaClampedRed_init_ksb S b roMode allowRevealDh hybridCheck
  have hk2 : Computational.Proofs.WordRAM.Compile.PqMFTightKeyInd.compKSB _ R₀.handle = true :=
    hndlKemCcaClampedRed_handle_ksb S b roMode allowRevealDh hybridCheck
  have hk3 : Computational.Proofs.WordRAM.Compile.PqMFTightKeyInd.compKSB _ R₀.finish = true :=
    hndlFinishQuadC_ksb (C := kemCcaOracle) S b hybridCheck
  exact activeTransducer_rawStats (L1 := 14000) (L2 := 245000) (L3 := 31000)
    (W_sum := 7500000) (Q_cnt := 75) (H_cnt := 78) S b hWin hOK
    (pqKemCcaQuerySer hw0) (noQHM_pqKemCcaQuerySer hw0) R₀
    kemInLay (layW_kemIn (ramWordWindow_ge8 hWin)) hk1 hk2 hk3 (by decide) (by decide) (by decide)
    (hndlKemCcaRunRed_litW_le S hq192 roMode allowRevealDh hybridCheck)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (fun EC hL1 => natInitPC_phaseOK20_kem
      (room := compReq (pqEMF w) EC (reSampR (pqBaseSampFn w hw0) R₀).init)
      (xMax := 1000000000) (tD := 70 * (nIO + 1) + 30000)
      (tS := 10000) (dst := 3) hWin.1 hWin.2 hFB hHB (by decide) hL1)

private theorem kemCcaIn_honest_len_le {pk ct ss : Bytes}
    (hPk : pk.length = kyberPkLen) (hCt : ct.length = kyberCtLen) (hSs : ss.length = 32) :
    (BitCodec.encode (pk, ct, ss)).length ≤ ramWireMin := by
  rw [encode_prod_len, encode_prod_len]
  dsimp only
  rw [encode_bytes_len, encode_bytes_len, encode_bytes_len, hPk, hCt, hSs]
  unfold kyberPkLen kyberCtLen ramWireMin
  decide

private theorem sampleKemKeyGen_pk_len_loc {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    {kp : Bytes × Bytes} (hkp : kp ∈ support (sampleKemKeyGen P)) :
    kp.1.length = kyberPkLen := by
  simp only [sampleKemKeyGen, support_bind, Set.mem_iUnion, support_pure, Set.mem_singleton_iff] at hkp
  obtain ⟨seed, -, rfl⟩ := hkp
  exact (hP.kemKeyGen_valid seed).1

section IrredPkg
attribute [local irreducible]
  Computational.Proofs.WordRAM.Compile.Interface.wireEval
  Computational.Proofs.WordRAM.Compile.Interface.gsupp

private noncomputable def kemCompilePkg (S : Setup) (b : QueryBudget)
    (roMode allowRevealDh hybridCheck : Bool) {w n nIO : ℕ}
    (hS : SetupFits32 S) (hWin : RAMWordWindow w) (hnMin : ramWireMin ≤ n) (hn : n ≤ nIO)
    (hOK : RAMWidthOK w (2 * pqxdhRAMTimeMin S b b.q_ro nIO) nIO) :
    ActiveCompilePkg S b hybridCheck w hWin n nIO kemCcaOracle
      ActiveProgs.kemChalInT where
  dIn := ([], [], [])
  ws0 := pqKemCcaWireSecW tightWidths
  hCompat := pqKemCcaW_bridgeCompat tightWidths
  A_nat := hndlKemCcaNativeAns keyIndAnsCap
  A_hon := hndlKemCcaHonestAns
  EC := pqECNatKemCca w (ramWordWindow_pos hWin) keyIndAnsCap
  inLay := kemInLay
  hInLayW := layW_kemIn (ramWordWindow_ge8 hWin)
  hInNoList := kemInLay_noList
  hInLayEnc := kemInLay_layEnc
  hInLayOK := kemInLay_layOK
  hInValFitsW := fun x h => kemIn_valFitsW_of_fits x h
  hInDesSlope := fun x hx => by
    simp only [ndesSlopeTD, kemInLay_laySlope, kemInLay_layConst]
    have := ramWordWindow_le192 hWin; omega
  initC := hndlKemCcaClampedInitC S b
  handleC := hndlKemCcaHandleC S b roMode allowRevealDh
  qBud := hndlKemDecQueryBudget S b
  isKem := true
  InHonest := KemCcaInHonest
  AnsHonest := KemCcaAnsHonest
  chalPreds := kemCcaChalPreds
  hInitCostLe := hndlKemCcaClampedInitC_cost_le S b
  hHdlCostLe := hndlKemCcaHandleC_cost_le S (q_total_le_two_pow_192_of_ramWidthOK hWin hOK)
    roMode allowRevealDh
  hRedGen := pqKemCca_pqEMF_redGenOK1HT tightWidths w keyIndAnsCap (ramWordWindow_ge64 hWin)
    (ramWordWindow_le192 hWin)
    (by unfold Fits keyIndAnsCap
        exact (show 2 ^ 17 < 2 ^ 64 by decide).trans_le
          (Nat.pow_le_pow_right (by decide) (ramWordWindow_ge64 hWin)))
    (hndlKemCcaRunRed S b roMode allowRevealDh hybridCheck)
    (hndlKemCcaRunRed_hndlQueryTag S b roMode allowRevealDh hybridCheck)
    (hndlKemCcaRunRed_opsB S b roMode allowRevealDh hybridCheck)
  hXBInit := (hndlKemCcaRunRed_compXB (cap := keyIndAnsCap) S b roMode allowRevealDh hybridCheck
    (ramWordWindow_pos hWin) (pqECNatKemCca w (ramWordWindow_pos hWin) keyIndAnsCap)).1
  hXBHdl := (hndlKemCcaRunRed_compXB (cap := keyIndAnsCap) S b roMode allowRevealDh hybridCheck
    (ramWordWindow_pos hWin) (pqECNatKemCca w (ramWordWindow_pos hWin) keyIndAnsCap)).2.1
  hXBFin := (hndlKemCcaRunRed_compXB (cap := keyIndAnsCap) S b roMode allowRevealDh hybridCheck
    (ramWordWindow_pos hWin) (pqECNatKemCca w (ramWordWindow_pos hWin) keyIndAnsCap)).2.2
  hReqLe := hndlKemCcaRunRed_compReq_le S b roMode allowRevealDh hybridCheck (ramWordWindow_ge64 hWin)
  hFitsReSamp := fun c ρ => compFitsW_reSampC_kemCca_iff (ramWordWindow_pos hWin) sEnc
    (hndlKemCcaNativeAns keyIndAnsCap) c ρ
  hGsuppReSamp := fun A c ρ => gsupp_reSampC_kemCca_eq (ramWordWindow_pos hWin) A c ρ
  hInitFits := fun x hx => hndlKemCcaClampedInitC_compFitsW hWin hOK x hx
  hHdlFits := fun hSt t hq => hndlKemCcaHandleC_compFitsW roMode allowRevealDh hS hWin hn hOK hSt t hq
  hFinFits := fun hSt c₀ => hndlKemCcaFinishQuadC_compFitsW hybridCheck hS hWin hOK hSt c₀
  hExInit := fun x => exactX_kemCcaInit_le S b roMode allowRevealDh hybridCheck hWin x
  hExFin := fun hSt c₀ => exactX_finishQuad_kemCca_le S b roMode allowRevealDh hybridCheck hWin hS hSt c₀
  hExHdl0 := fun hSt t hq hk0 =>
    exactX_kemCcaHandle_kind0_le S b roMode allowRevealDh hybridCheck hWin hS hSt t hq hk0
  hExHdl1 := fun hSt t hq hk1 =>
    exactX_kemCcaHandle_kind1_le S b roMode allowRevealDh hybridCheck hWin hS hSt t hq hk1
  hRoCostAtS := fun st sec =>
    costAtS_reSampC_kemCcaHandle_ro_le S b roMode allowRevealDh (ramWordWindow_pos hWin) st sec
  hRoGuarded := fun st sec =>
    reSampC_kemCcaHandle_ro_guarded (pqBaseSampFn w (ramWordWindow_pos hWin))
      (hndlKemCcaNativeAns keyIndAnsCap) S b roMode allowRevealDh st sec
  hInitQZero := hndlKemCcaClampedInitC_queries_zero S b
  hHdlQLe := hndlKemCcaHandleC_queries_le S b roMode allowRevealDh
  hInitInvNat := fun x _ hv =>
    (hndlKemCcaClampedInitC_inv S b (hndlKemCcaNativeAns keyIndAnsCap) 14563 x hv).1
  hInitInvHon := fun x hx _ hv =>
    let hI := hndlKemCcaClampedInitC_inv S b hndlKemCcaHonestAns 3168 x hv
    ⟨hI.1, fun _ => hI.2 hx⟩
  hHdlInvNat := fun hSt t _ hv => hndlKemCcaHandleC_native_inv S b roMode allowRevealDh hSt t hv
  hHdlInvHon := fun hSt t _ hv => hndlKemCcaHandleC_honest_inv S b roMode allowRevealDh hSt t hv
  hHdlRespTag := fun st t _ hv => hndlKemCcaHandleC_respTag S b roMode allowRevealDh st t hv
  hHdlRoShape := fun hSt sec _ hv => by
    have hInv := (hndlKemCcaHandleC_native_inv S b roMode allowRevealDh hSt (.roQuery sec) hv).1
    unfold hndlKemCcaHandleC at hv
    exact hndlActiveHandleC_ro_resp_shape roMode sec hInv (mem_gsupp_dispatchKeyIndQ_ro S sec hv)
  hShortToNat := shortAnsAt_pqChal_to_hndlKemCcaNativeAns tightWidths (ramWordWindow_pos hWin)
  hHonToNat := kemCcaAnsHonest_to_hndlKemCcaNativeAns tightWidths (ramWordWindow_pos hWin)
  hHonToHon := kemCcaAnsHonest_to_hndlKemCcaHonestAns (W := tightWidths) (ramWordWindow_pos hWin)
  hInHonLen := fun _ hx => (kemCcaIn_honest_len_le hx.1 hx.2.1 hx.2.2).trans (hnMin.trans hn)
  hQueryCapsEval := fun oa hAdvBnd x j' => by
    change ((hndlKemCcaRunRed S b roMode allowRevealDh hybridCheck).eval (fun _ => oa) x).IsQueryBoundP
      (fun t => assocPred (kemCcaChalPreds j') t = true) (![hndlKemDecQueryBudget S b, primQueryBudget S b] j')
    rw [hndlKemCcaRunRed_eval S b roMode allowRevealDh hybridCheck (fun _ => oa) x]
    fin_cases j'
    · refine isQueryBoundP_mono_pred _ (fun t ht => ?_)
        (hndlKemCcaClampedRed_eval_qDec_bound S b roMode allowRevealDh hybridCheck (fun _ => oa) x)
      rcases t with (u | pq) | xq <;> simp [assocPred, kemCcaChalPreds] at ht ⊢
    · have hGameBnd : oa.IsQueryBoundP (_root_.ReductionDsl.isGameQuery (G := keyIndSpec S)) b.q_total :=
        isQueryBoundP_mono_pred _
          (fun q hq => by cases q <;> simp [_root_.ReductionDsl.isGameQuery] at hq ⊢) hAdvBnd.1
      refine isQueryBoundP_mono_pred _ (fun t ht => ?_)
        (hndlKemCcaClampedRed_eval_qPrim_bound S b roMode allowRevealDh hybridCheck
          (fun _ => oa) hGameBnd x)
      rcases t with (u | pq) | xq <;> simp [assocPred, kemCcaChalPreds, isPrimQuery] at ht ⊢

end IrredPkg

private theorem kemCompilePkg_transducer_eq (S : Setup) (b : QueryBudget)
    (roMode allowRevealDh hybridCheck : Bool) {w n nIO : ℕ}
    (hS : SetupFits32 S) (hWin : RAMWordWindow w) (hnMin : ramWireMin ≤ n) (hn : n ≤ nIO)
    (hOK : RAMWidthOK w (2 * pqxdhRAMTimeMin S b b.q_ro nIO) nIO) :
    (kemCompilePkg S b roMode allowRevealDh hybridCheck hS hWin hnMin hn hOK).transducer =
      hndlKemCcaTransducer S b roMode allowRevealDh hybridCheck hWin n nIO := by
  let pkg := kemCompilePkg S b roMode allowRevealDh hybridCheck hS hWin hnMin hn hOK
  have hRed : pkg.red = hndlKemCcaRunRed S b roMode allowRevealDh hybridCheck := rfl
  change withKindFuels (compileRedB 35 w (pqEMF w) (pqECNatKemCca w (ramWordWindow_pos hWin) keyIndAnsCap)
    (reSampR (pqBaseSampFn w (ramWordWindow_pos hWin)) pkg.red)
    (hndlCanonRC (ramWordWindow_pos hWin) (ramWordWindow_ge64 hWin) (pqEMF w)
      (pqECNatKemCca w (ramWordWindow_pos hWin) keyIndAnsCap)
      (reSampR (pqBaseSampFn w (ramWordWindow_pos hWin)) pkg.red)
      kemInLay (layW_kemIn (ramWordWindow_ge8 hWin)) b n nIO)) (hndlKs S b n) = _
  rw [hRed]; rfl

/-- Unified `HndlRes1` certificate for `hndlKemCcaTransducer` at general
`hndlKeyIndAnsBound S b 0 + 2 ^ 18 ≤ nIO`. -/
theorem kemHndlRes1 (S : Setup) (b : QueryBudget) (roMode allowRevealDh hybridCheck : Bool)
    {w n nIO : ℕ} (nAns : ℕ) (hS : SetupFits32 S) (hWin : RAMWordWindow w) (hnMin : ramWireMin ≤ n)
    (hn : n ≤ nIO) (hnAns : hndlKeyIndAnsBound S b 0 + 2 ^ 18 ≤ nIO)
    (hOK : RAMWidthOK w (2 * pqxdhRAMTimeMin S b b.q_ro nIO) nIO) :
    HndlRes1 S b w n (hndlKeyIndAnsBudget S b nAns) nIO b.q_ro (keyIndKindCounts b)
      pqChalAnsBudget KemCcaInHonest KemCcaAnsHonest kemCcaChalPreds
      ![hndlKemDecQueryBudget S b, primQueryBudget S b]
      (hndlKemCcaWire (keyIndGame S))
      (hndlKemCcaTransducer S b roMode allowRevealDh hybridCheck hWin n nIO)
      (KeyIndAdvOK S b) := by
  rw [← kemCompilePkg_transducer_eq S b roMode allowRevealDh hybridCheck hS hWin hnMin hn hOK]
  exact (kemCompilePkg S b roMode allowRevealDh hybridCheck hS hWin hnMin hn hOK).hndlRes1
    nAns hnMin hn hnAns hOK

/-- Exact `KemIndCca` advantage equality between `kemCcaAdvOf w hndlKemCcaTransducer` and
`dslKemCcaAdv`, at general `hndlKeyIndAnsBound S b 0 + 2 ^ 18 ≤ nIO`. -/
theorem kemCcaAdvOf_eq_dslKemCcaAdv (S : Setup) (P : Primitives) (b : QueryBudget)
    (hP : CryptoWellFormedPrimitivesδ P) (hSpqr : SpqrOutBounded P)
    (roMode allowRevealDh hybridCheck : Bool) {w n nIO : ℕ}
    (hS : SetupFits32 S) (hWin : RAMWordWindow w) (hnMin : ramWireMin ≤ n) (hn : n ≤ nIO)
    (hnAns : hndlKeyIndAnsBound S b 0 + 2 ^ 18 ≤ nIO)
    (hOK : RAMWidthOK w (2 * pqxdhRAMTimeMin S b b.q_ro nIO) nIO)
    (A : BoundedAdv (KeyIndAdversary S) b)
    (hAdvBnd : AdvGameBounded (keyIndGame S) b.q_total (keyIndKindCounts b) n A.1.run) :
    KemIndCca P (kemCcaAdvOf w
      (hndlKemCcaTransducer S b roMode allowRevealDh hybridCheck hWin n nIO)
      (keyIndGame S) A.1.run b.q_total (hndlKemDecQueryBudget S b) (primQueryBudget S b)) =
      KemIndCca P (dslKemCcaAdv S b roMode allowRevealDh hybridCheck A.1) := by
  have hw0 : 0 < w := ramWordWindow_pos hWin
  let f := pqBaseSampFn w hw0
  let R₀ := hndlKemCcaRunRed S b roMode allowRevealDh hybridCheck
  let R_cca := hndlKemCcaTransducer S b roMode allowRevealDh hybridCheck hWin n nIO
  let pkg := kemCompilePkg S b roMode allowRevealDh hybridCheck hS hWin hnMin hn hOK
  have hRes := kemHndlRes1 S b roMode allowRevealDh hybridCheck n hS hWin hnMin hn hnAns hOK
  have hTrEq := kemCompilePkg_transducer_eq S b roMode allowRevealDh hybridCheck hS hWin hnMin hn hOK
  suffices hExp : kemIndCcaExp P
      (kemCcaAdvOf w R_cca (keyIndGame S) A.1.run b.q_total
        (hndlKemDecQueryBudget S b) (primQueryBudget S b)) =ᵈ
      kemIndCcaExp P (dslKemCcaAdv S b roMode allowRevealDh hybridCheck A.1) by
    unfold KemIndCca; rw [hExp.evalDist_eq]
  unfold kemIndCcaExp
  refine evalDistEq_bind_right_of_support_loc _ fun bBit _ =>
    evalDistEq_bind_right_of_support_loc _ fun kp hkp =>
    evalDistEq_bind_right_of_support_loc _ fun r _ => ?_
  rcases hEnc : P.kemEncaps kp.1 r with _ | ⟨ss0, ctStar⟩
  · exact EvalDistEq.refl _
  · dsimp only
    refine evalDistEq_bind_right_of_support_loc _ fun ss1 hss1 => ?_
    have hPkLen : kp.1.length = kyberPkLen := sampleKemKeyGen_pk_len_loc hP hkp
    have hEncLen := hP.kemEncaps_len kp.1 r ss0 ctStar hEnc
    have hSs1Len : ss1.length = 32 := sampleBytes32_len hss1
    let ssStar := if bBit then ss0 else ss1
    have hSsLen : ssStar.length = 32 := by
      dsimp only [ssStar]; cases bBit <;> [exact hSs1Len; exact hEncLen.1]
    have hHonIn : KemCcaInHonest (kp.1, ctStar, ssStar) := ⟨hPkLen, hEncLen.2, hSsLen⟩
    have hInIO : ((hndlKemCcaWire (keyIndGame S)).cIn.encode (kp.1, ctStar, ssStar)).length ≤ nIO :=
      (kemCcaIn_honest_len_le hPkLen hEncLen.2 hSsLen).trans (hnMin.trans hn)
    let decImpl : QueryImpl kemCcaSpec ProbComp := fun (.decaps ct) =>
      if ct == ctStar || ct.length != kyberCtLen then pure none else pure (P.kemDecaps kp.2 ct)
    have hHonImpl : ∀ q a, a ∈ support ((primImpl P + decImpl) q) →
        KemCcaAnsHonest q a ∧ ShortAnsAt (primSpec + kemCcaSpec)
          (ansBudgetSum primAnsBudget kemCcaAnsBudget) q a := by
      intro q a ha
      rcases q with q₁ | q₂
      · simp only [QueryImpl.add_apply_inl] at ha
        exact ⟨⟨P, hP, hSpqr, ha⟩,
          (shortAnsAt_sum_inl_iff ..).2 (primImpl_shortAnsAt hP hSpqr q₁ a ha)⟩
      · rcases q₂ with ⟨ct⟩
        simp only [QueryImpl.add_apply_inr, decImpl] at ha
        split_ifs at ha
        · simp only [support_pure, Set.mem_singleton_iff] at ha; subst ha
          refine ⟨trivial, (shortAnsAt_sum_inr_iff ..).2 ?_⟩
          rw [shortAnsAt_sigmaCodec_iff]
          change (BitCodec.encode (none : Option Bytes)).length ≤ 2 ^ 17
          rw [encode_option_none_len]; decide
        · simp only [support_pure, Set.mem_singleton_iff] at ha; subst ha
          rcases hDec : P.kemDecaps kp.2 ct with _ | ss
          · refine ⟨by simp [KemCcaAnsHonest], (shortAnsAt_sum_inr_iff ..).2 ?_⟩
            rw [shortAnsAt_sigmaCodec_iff]
            change (BitCodec.encode (none : Option Bytes)).length ≤ 2 ^ 17
            rw [encode_option_none_len]; decide
          · have hLenSs := hP.kemDecaps_len kp.2 ct ss hDec
            refine ⟨by simp [KemCcaAnsHonest, hLenSs], (shortAnsAt_sum_inr_iff ..).2 ?_⟩
            rw [shortAnsAt_sigmaCodec_iff]
            change (BitCodec.encode (some ss)).length ≤ 2 ^ 17
            rw [encode_option_some_len, encode_bytes_len, hLenSs]; decide
    refine EvalDistEq.bind_left ?_ (fun b' => pure (b' == bBit))
    have hStrip :
        simulateQ (primBaseImpl P + decImpl)
          ((kemCcaAdvOf w R_cca (keyIndGame S) A.1.run b.q_total
            (hndlKemDecQueryBudget S b) (primQueryBudget S b)).run kp.1 ctStar ssStar) =
        simulateQ (primBaseImpl P + decImpl)
          (R_cca.eval w RAMMacros.none (hndlKemCcaWire (keyIndGame S)) (fun _ => A.1.run)
            (kp.1, ctStar, ssStar) b.q_total) := by
      dsimp only [kemCcaAdvOf, hndlKemCcaWire, OracleRAMTransducer.eval]
      rw [unifAssocBridge_toQueryImpl primSpec kemCcaSpec]; unfold capQ₀
      rw [capQ_simulateQ_routeUnifAssoc, simulateQ_routeUnifAssoc_split, simulateQ_routeUnifAssoc_split]
      change simulateQ (QueryImpl.ofLift unifSpec ProbComp + (primImpl P + decImpl)) _ = _
      exact simulateQ_capQ_eq_of_restrictAnsAt _ _ _ (fun q a ha => (hHonImpl q a ha).2) _ fun j => by
        have hQ0 := hRes.queryCaps (kp.1, ctStar, ssStar) hHonIn hInIO A.1.run hAdvBnd A.2 j
        rw [pqChalAnsBudget_eq_kemCca] at hQ0
        refine isQueryBoundP_mono_pred _ (fun t ht => ?_) hQ0
        fin_cases j <;> (rcases t with _ | (_ | _) <;>
          simp [assocDom, isPrimQuery, liftChalPred, kemCcaChalPreds] at ht ⊢)
    rw [hStrip]
    let implT : QueryImpl (_root_.SignalPqxdh.PrimBaseSpec + kemCcaSpec) ProbComp :=
      primBaseImpl P + decImpl
    let Good : ImplClass (_root_.SignalPqxdh.PrimBaseSpec + kemCcaSpec) :=
      fun σ impl s => ∃ hσ : σ = Unit, hσ ▸ impl = liftImpl implT ∧ hσ ▸ s = ()
    have hSim : Computational.Proofs.WordRAM.Form1.Pqxdh.Link.KernelSim1
        (pqKemCcaWireSecW tightWidths) f (hndlKemCcaNativeAns keyIndAnsCap) R₀
        (hndlKemCcaWire (keyIndGame S)) R_cca w b.q_total A.1.run (kp.1, ctStar, ssStar) := by
      have hRedEq : pkg.red = R₀ := rfl
      have hSim0 := pkg.kernelSim1 hnMin hn hnAns hOK A.1.run hAdvBnd (kp.1, ctStar, ssStar) hInIO
      rw [hRedEq, hTrEq] at hSim0
      exact hSim0
    have hRun1 : RunEqD Good
        (R_cca.eval w RAMMacros.none (hndlKemCcaWire (keyIndGame S)) (fun _ => A.1.run)
          (kp.1, ctStar, ssStar) b.q_total)
        ((reSampR f R₀).eval (fun _ => A.1.run) (kp.1, ctStar, ssStar)) :=
      runEqD_wire_of_kernelSim1 (pqKemCcaWireSecW tightWidths) (pqKemCcaW_bridgeCompat tightWidths)
        f (hndlKemCcaNativeAns keyIndAnsCap) R₀ (hndlKemCcaWire (keyIndGame S)) rfl R_cca w
        b.q_total A.1.run (kp.1, ctStar, ssStar) hSim fun σ impl s ⟨hσ, hImpl, _⟩ => by
          subst hσ; dsimp only at hImpl; subst hImpl
          refine ⟨fun _ => True, ⟨fun _ _ _ _ _ => trivial, fun g x' _ _ p hp => ⟨?_, trivial⟩⟩, trivial⟩
          let ws := (pqKemCcaWireSecW tightWidths).reSamp f
          let _ := ws.domCodec; let _ := ws.pairCodec
          rcases p with ⟨p1, p2⟩
          let p1' : ((reSampI pqKemCcaIface f).cod g).denote := p1
          have hp' : (p1', p2) ∈ (fun q : _ × Unit => ((reSampI pqKemCcaIface f).dec g x' q.1, q.2)) ''
              support ((liftImpl implT ((reSampI pqKemCcaIface f).enc g x')).run ()) := by
            have hp0 : (p1', p2) ∈ support ((simulateQ (liftImpl implT)
              ((reSampI pqKemCcaIface f).dec g x' <$>
                liftM ((_root_.SignalPqxdh.PrimBaseSpec + kemCcaSpec).query
                  ((reSampI pqKemCcaIface f).enc g x')))).run ()) := hp
            simpa only [simulateQ_map, simulateQ_spec_query, StateT.run_map, support_map] using hp0
          obtain ⟨⟨u', _⟩, hu, hEqp⟩ := hp'
          have hP1 : (reSampI pqKemCcaIface f).dec g x' u' = p1' := congrArg Prod.fst hEqp
          simp only [liftImpl, StateT.run_lift, support_bind, support_pure, Set.mem_iUnion,
            Set.mem_singleton_iff, Prod.mk.injEq] at hu
          obtain ⟨u, hu', hUeq, -⟩ := hu
          rw [hUeq] at hP1
          change hndlKemCcaNativeAns keyIndAnsCap g x' p1'
          rw [← hP1]
          rcases g with (t | fm) | ⟨⟩
          · cases t <;>
              exact kemCcaAnsHonest_to_hndlKemCcaNativeAns tightWidths hw0 _ x' u (hHonImpl _ _ hu').1
          · cases fm <;>
              exact kemCcaAnsHonest_to_hndlKemCcaNativeAns tightWidths hw0 _ x' u (hHonImpl _ _ hu').1
          · exact kemCcaAnsHonest_to_hndlKemCcaNativeAns tightWidths hw0 (.inr ()) x' u
              (hHonImpl _ _ hu').1
    have hRun2 : RunEqD Good
        ((reSampR f R₀).eval (fun _ => A.1.run) (kp.1, ctStar, ssStar))
        (R₀.eval (fun _ => A.1.run) (kp.1, ctStar, ssStar)) :=
      RunEqD.of_DEqS (eval_reSampR_deq_kemCca hw0 R₀ (fun _ => A.1.run) (kp.1, ctStar, ssStar))
        fun σ impl s ⟨hσ, hImpl, _⟩ => by
          subst hσ; dsimp only at hImpl; subst hImpl
          intro m st
          change (simulateQ (liftImpl implT)
            (liftM ((_root_.SignalPqxdh.PrimBaseSpec + kemCcaSpec).query (.inl (.inl m))))).run st =ᵈ _
          rw [run_liftImpl, simulateQ_query]
          change ((fun x => (x, st)) <$> primBaseImpl P (.inl m)) =ᵈ _
          rw [Computational.Proofs.WordRAM.Form1.Pqxdh.Link.primBaseImpl_inl]
          exact EvalDistEq.refl _
    have hDist := (hRun1.trans hRun2).probComp implT ⟨rfl, rfl, rfl⟩
    have hR0Eq : R₀.eval (fun _ => A.1.run) (kp.1, ctStar, ssStar) =
        (dslKemCcaAdv S b roMode allowRevealDh hybridCheck A.1).run kp.1 ctStar ssStar := by
      rw [hndlKemCcaRunRed_eval, eval_hndlKemCcaClampedRed_eq_of_honest S b roMode allowRevealDh
        hybridCheck (fun _ => A.1.run) hHonIn]
      rfl
    rw [hR0Eq] at hDist
    exact hDist

/-- **Unified native Word-RAM `InSecKemIndCca` closure for all 3 HNDL active modes**
(`(roMode, allowRevealDh, hybridCheck)` ∈ `{(false,true,false), (true,false,true), (true,true,false)}`)
and any `2 ^ 60 ≤ addrBound ≤ 8 * 2 ^ (w - 4)`. -/
theorem dslKemCcaAdv_le_inSec {S : Setup} {P : Primitives}
    (hS : SetupFits32 S) (hP : CryptoWellFormedPrimitivesδ P) (hSpqr : SpqrOutBounded P)
    {b : QueryBudget} {addrBound w n T_A D_A : ℕ}
    (hw : RAMWordWindow w) (hAddrLo : 2 ^ 60 ≤ addrBound) (hAddrHi : addrBound ≤ 8 * 2 ^ (w - 4))
    (hnMin : ramWireMin ≤ n) (hnMax : n ≤ ramWireMax)
    (hOK : RAMWidthOK w (16 * pqxdhAddrBudget S b T_A (hndlKeyIndIOBound S b n))
      (hndlKeyIndIOBound S b n))
    (hDA : Fits w D_A)
    (roMode allowRevealDh hybridCheck : Bool)
    (A : BoundedAdv (KeyIndAdversary S) b)
    (hA : GameAdvRAMWithinAt (keyIndSpec S) addrBound w n (hndlKeyIndAnsBudget S b n)
      T_A b.q_total D_A A.1.run) :
    KemIndCca P (dslKemCcaAdv S b roMode allowRevealDh hybridCheck A.1) ≤
      InSecKemIndCca P w
        (pqxdhTimeH S b b.q_ro T_A (hndlKeyIndIOBound S b n))
        (pqxdhDescH (2 ^ 27) D_A)
        (hndlKemDecQueryBudget S b) (primQueryBudget S b) := by
  let ctx := mkHndlKeyIndCtxAt hP hSpqr hw hAddrLo hAddrHi hnMin hnMax hOK hDA A hA
  have hOK2 := ramWidthOK_two_ramTimeMin_of_addr (q_off := b.q_ro) (Nat.le_add_right b.q_ro b.q_roRoot) hOK
  have hnLeIO : n ≤ hndlKeyIndIOBound S b n := by
    unfold hndlKeyIndIOBound hndlKeyIndAnsBound; omega
  have hnAns : hndlKeyIndAnsBound S b 0 + 2 ^ 18 ≤ hndlKeyIndIOBound S b n := by
    unfold hndlKeyIndIOBound hndlKeyIndAnsBound; omega
  have hCert : Link1.HndlTightCert1 (2 ^ 27)
      (hndlKemCcaTransducer S b roMode allowRevealDh hybridCheck hw n (hndlKeyIndIOBound S b n)) :=
    hndlTightCert1_kemCca (n := n) S b roMode allowRevealDh hybridCheck hw hOK2
  have hRes := kemHndlRes1 S b roMode allowRevealDh hybridCheck n hS hw hnMin hnLeIO hnAns hOK2
  obtain ⟨ccaNat, hBnd, hRAM, hEqNat⟩ := hndl_kemCca_link_tight ctx hCert hRes
  have hEqDsl := kemCcaAdvOf_eq_dslKemCcaAdv S P b hP hSpqr roMode allowRevealDh hybridCheck
    hS hw hnMin hnLeIO hnAns hOK2 A ctx.hAdvBnd
  rw [← hEqDsl, hEqNat]
  exact le_inSecKemIndCca hBnd hRAM

end Computational.Proofs.Hndl.WordRAM.Pqxdh.CompileKemCca
