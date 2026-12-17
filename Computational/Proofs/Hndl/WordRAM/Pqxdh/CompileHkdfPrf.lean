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
import Computational.Proofs.WordRAM.Native.DesSlope
import Computational.Proofs.WordRAM.Native.PqPhaseCodec
import Computational.Proofs.WordRAM.Native.PqPhaseLaySer

/-!
# Native Word-RAM Compilation & `InSecHkdfPrf` Closure for HNDL Active Reductions (`CompileHkdfPrf`)

Instantiates `CompileActiveCore.ActiveCompilePkg` for `hndlHkdfPrfRunRed`, exporting
`hndlHkdfPrfTransducer`, `hkdfPrfHndlRes1`, `hkdfPrfAdvOf_eq_dslHkdfPrfAdv`, and
`dslHkdfPrfAdv_le_inSec`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Hndl.WordRAM.Pqxdh.CompileHkdfPrf

open scoped ENNReal
open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits GameAdvRAMWithinAt OracleRAMTransducer RAMMacros
  RAMWidthOK RAMWordWindow ShortAnsAt ansBudgetSum capQ₀ ramWireMax)
open _root_.ReductionDsl (pqKeyIndCodec)
open _root_.SignalPqxdh (BoundedAdv CryptoWellFormedPrimitivesδ DRKey KeyIndAdversary
  Primitives QueryBudget Setup SetupFits32 isPrimQuery keyIndSpec primBaseImpl primQueryBudget
  primSpec sampleDRKey96)
open _root_.SignalPqxdh.Security (keyIndKindCounts)
open _root_.SignalPqxdh.Security.RAM (keyIndGame)
open _root_.SignalPqxdh.Security.Abstract (SpqrOutBounded pqxdhAddrBudget pqxdhDescH pqxdhTimeH
  primAnsBudget ramWireMin)
open _root_.SignalPqxdh.Hndl (HkdfPrf HkdfPrfQuery InSecHkdfPrf hndlHkdfPrfQueryBudget
  hndlKeyIndAnsBound hndlKeyIndAnsBudget hndlKeyIndIOBound hkdfPrfAnsBudget hkdfPrfExp hkdfPrfSpec)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_drKey_len_of_32
  hkdfDerive96_byte_lens primImpl_shortAnsAt shortAnsAt_sum_inl_iff shortAnsAt_sum_inr_iff)
open Computational.Proofs.WordRAM.Compile.CompileSim (compileRedB)
open Computational.Proofs.WordRAM.Compile.CompCompile (compLen compReq)
open Computational.Proofs.WordRAM.Compile.Interface (wireBridge)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.PqMFTable (pqEMF)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampC reSampI reSampR)
open Computational.Proofs.WordRAM.Form1.AdvTransfer (ImplClass RunEqD)
open Computational.Proofs.WordRAM.Form1.KindFuel (withKindFuels)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn runEqD_wire_of_kernelSim1)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiQueryCaps (assocPred)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (keyIndAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt (q_total_le_two_pow_192_of_ramWidthOK)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (AdvGameBounded KeyIndAdvOK
  UnitInHonest isQueryBoundP_mono_pred liftChalPred pqChalAnsBudget pqxdhRAMTimeMin)
open Computational.Proofs.WordRAM.Link.PqxdhLink1Witness (assocDom capQ_simulateQ_routeUnifAssoc
  primBaseImpl_liftTarget_inl_run primBaseImpl_liftTarget_inr_mem sampleBytes32_len
  simulateQ_routeUnifAssoc_split simulateQ_stateful_capQ_eq_of_restrictAnsAt
  unifAssocBridge_toQueryImpl)
open Computational.Proofs.WordRAM.Native.DesSlope (layConst laySlope ndesSlopeTD)
open Computational.Proofs.WordRAM.Native.PqPhaseCodec (layW_unit)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (unitLay unit_layEnc unit_layOK
  valFitsW_of_noNatList)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.Wire (HkdfPrfAnsHonest hkdfPrfChalPreds hkdfPrfOracle
  hndlHkdfPrfWire le_inSecHkdfPrf noQHM_pqHkdfPrfQuerySer pqChalAnsBudget_eq_hkdfPrf
  pqHkdfPrfIface pqHkdfPrfQuerySer)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.DhRespSer (hndlKeyIndRSer noQHM_hndlHandlePC
  noQHM_hndlKeyIndRSer)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.Link1 (HndlRes1 hkdfPrfAdvOf hndl_hkdfPrf_link_tight
  mkHndlKeyIndCtxAt)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.CompileBase (pqECNatHkdfPrf pqHkdfPrfW_bridgeCompat
  pqHkdfPrfWireSecW)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.CompileShared (evalDistEq_bind_right_of_support_loc
  eval_reSampR_deq_hkdfPrf hkdfPrfAnsHonest_to_hndlHkdfPrfNativeAns hndlHandlePC_phaseOK20
  hndlHkdfPrfNativeAns mem_gsupp_dispatchKeyIndQ_ro natFinishPC_phaseOK20_bool
  natInitPC_phaseOK20_unit pqHkdfPrf_pqEMF_redGenOK1HT ramWidthOK_two_ramTimeMin_of_addr
  ramWordWindow_ge64 ramWordWindow_le192 ramWordWindow_pos shortAnsAt_pqChal_to_hndlHkdfPrfNativeAns)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.CompileActiveCore (ActiveCompilePkg
  activeTransducer_rawStats compLen_le_905000_of_ksb hndlActiveHandleC_ro_resp_shape
  pqCanonFB_HB_le_two_pow_192_active)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveProgs (hndlHkdfPrfActiveRed
  hndlHkdfPrfActiveRed_handle_ksb hndlHkdfPrfActiveRed_init_ksb hndlHkdfPrfHandleC hndlHkdfPrfInitC)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveEval (dslHkdfPrfAdv)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveStateBounds
  (hkdfPrfAnsHonest_to_hndlHkdfPrfHonestAns hndlHkdfPrfHonestAns hndlHkdfPrfInitC_inv)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveHandleInv (compFitsW_reSampC_hkdfPrf_iff
  gsupp_reSampC_hkdfPrf_eq hndlHkdfPrfHandleC_honest_inv hndlHkdfPrfHandleC_native_inv
  hndlHkdfPrfHandleC_respTag)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveFitsQueries (hndlHkdfPrfActiveRed_eval_qPrf_bound
  hndlHkdfPrfActiveRed_eval_qPrim_bound hndlHkdfPrfHandleC_compFitsW hndlHkdfPrfHandleC_queries_le
  hndlHkdfPrfInitC_compFitsW hndlHkdfPrfInitC_queries_zero reSampC_hkdfPrfHandle_ro_guarded)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveCostX (costAtS_reSampC_hkdfPrfHandle_ro_le
  hndlCanonRC hndlFinishQuadC_ksb hndlHkdfPrfFinishQuadC_compFitsW hndlHkdfPrfHandleC_cost_le
  hndlHkdfPrfInitC_cost_le hndlHkdfPrfRunRed hndlHkdfPrfRunRed_compReq_le hndlHkdfPrfRunRed_compXB
  hndlHkdfPrfRunRed_eval hndlHkdfPrfRunRed_hndlQueryTag hndlHkdfPrfRunRed_litW_le
  hndlHkdfPrfRunRed_opsB hndlKs hndlTightCert1_hkdfPrf)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveExactX (exactX_finishQuad_hkdfPrf_le
  exactX_hkdfPrfHandle_kind0_le exactX_hkdfPrfHandle_kind1_le exactX_hkdfPrfInit_le)

local instance : BitCodec hkdfPrfOracle.spec.Domain :=
  inferInstanceAs (BitCodec hkdfPrfSpec.Domain)
local instance : BitCodec (Σ q : hkdfPrfOracle.spec.Domain, hkdfPrfOracle.spec.Range q) :=
  inferInstanceAs (BitCodec (Σ q : hkdfPrfSpec.Domain, hkdfPrfSpec.Range q))

/-- Compiled native macro-free Word-RAM transducer for the HNDL `HkdfPrf` active reduction. -/
def hndlHkdfPrfTransducer (S : Setup) (b : QueryBudget)
    (roMode allowRevealDh hybridCheck : Bool) {w : ℕ} (hWin : RAMWordWindow w) (n nIO : ℕ) :
    OracleRAMTransducer :=
  let hw0 : 0 < w := ramWordWindow_pos hWin
  let hw64 : 64 ≤ w := ramWordWindow_ge64 hWin
  let R₀ := hndlHkdfPrfRunRed S b roMode allowRevealDh hybridCheck
  let EC := pqECNatHkdfPrf w hw0 keyIndAnsCap
  let rc := hndlCanonRC hw0 hw64 (pqEMF w) EC (reSampR (pqBaseSampFn w hw0) R₀)
    unitLay (layW_unit w) b n nIO
  withKindFuels (compileRedB 35 w (pqEMF w) EC (reSampR (pqBaseSampFn w hw0) R₀) rc)
    (hndlKs S b n)

/-- Static `RawStats1` certificate for `hndlHkdfPrfTransducer` (`L = 14k/268k/31k`, `Q ≤ 84`). -/
theorem hndlHkdfPrfTransducer_rawStats (S : Setup) (b : QueryBudget)
    (roMode allowRevealDh hybridCheck : Bool) {w n nIO : ℕ}
    (hWin : RAMWordWindow w) (hOK : RAMWidthOK w (2 * pqxdhRAMTimeMin S b b.q_ro nIO) nIO) :
    Computational.Proofs.WordRAM.Compile.PqMFTightReloc.RawStats1 (2 ^ 20)
      14000 268000 31000 7800000 84 87 0
      (hndlHkdfPrfTransducer S b roMode allowRevealDh hybridCheck hWin n nIO) := by
  dsimp only [hndlHkdfPrfTransducer]
  have hw0 : 0 < w := ramWordWindow_pos hWin
  let R₀ := hndlHkdfPrfRunRed S b roMode allowRevealDh hybridCheck
  have hq192 := q_total_le_two_pow_192_of_ramWidthOK hWin hOK
  obtain ⟨hFB, hHB⟩ := pqCanonFB_HB_le_two_pow_192_active hWin hOK
  have hk1 : Computational.Proofs.WordRAM.Compile.PqMFTightKeyInd.compKSB _ R₀.init = true :=
    hndlHkdfPrfActiveRed_init_ksb S b roMode allowRevealDh hybridCheck
  have hk2 : Computational.Proofs.WordRAM.Compile.PqMFTightKeyInd.compKSB _ R₀.handle = true :=
    hndlHkdfPrfActiveRed_handle_ksb S b roMode allowRevealDh hybridCheck
  have hk3 : Computational.Proofs.WordRAM.Compile.PqMFTightKeyInd.compKSB _ R₀.finish = true :=
    hndlFinishQuadC_ksb (C := hkdfPrfOracle) S b hybridCheck
  exact activeTransducer_rawStats (L1 := 14000) (L2 := 268000) (L3 := 31000)
    (W_sum := 7800000) (Q_cnt := 84) (H_cnt := 87) S b hWin hOK
    (pqHkdfPrfQuerySer hw0) (noQHM_pqHkdfPrfQuerySer hw0) R₀
    unitLay (layW_unit w) hk1 hk2 hk3 (by decide) (by decide) (by decide)
    (hndlHkdfPrfRunRed_litW_le S hq192 roMode allowRevealDh hybridCheck)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (fun EC hL1 => natInitPC_phaseOK20_unit
      (room := compReq (pqEMF w) EC (reSampR (pqBaseSampFn w hw0) R₀).init)
      (xMax := 1000000000) (tD := 70 * (nIO + 1) + 30000)
      (tS := 10000) (dst := 3) hWin.1 hWin.2 hFB hHB (by decide) hL1)

private theorem sampleDRKey96_lens_loc {dk : DRKey} (hdk : dk ∈ support sampleDRKey96) :
    dk.rootKey.length = 32 ∧ dk.chainKey.length = 32 ∧ dk.pqrKey.length = 32 := by
  simp only [sampleDRKey96, support_bind, Set.mem_iUnion, support_pure, Set.mem_singleton_iff] at hdk
  obtain ⟨rk, hrk, ck, hck, pq, hpq, rfl⟩ := hdk
  exact ⟨sampleBytes32_len hrk, sampleBytes32_len hck, sampleBytes32_len hpq⟩

private theorem prfCache_step_loc {K V : Type} {P_v : V → Prop}
    (b : Bool) (real : K → V) (samp : ProbComp V) (pred : K × V → Bool)
    (hReal : ∀ k, P_v (real k)) (hSamp : ∀ v ∈ support samp, P_v v)
    (s : List (K × V)) (hs : ∀ e ∈ s, P_v e.2) (k : K) (out : V × List (K × V))
    (h1 : b = true → out = (real k, s))
    (h2 : b = false → (∀ k' v, s.find? pred = some (k', v) → out = (v, s)) ∧
      (s.find? pred = none → ∃ v ∈ support samp, out = (v, (k, v) :: s))) :
    P_v out.1 ∧ (∀ e ∈ out.2, P_v e.2) := by
  cases b
  · rcases hf : s.find? pred with _ | ⟨k', v⟩
    · obtain ⟨v, hv, rfl⟩ := (h2 rfl).2 hf
      exact ⟨hSamp v hv, fun e he => by
        rcases List.mem_cons.mp he with rfl | hr
        · exact hSamp v hv
        · exact hs e hr⟩
    · obtain rfl := (h2 rfl).1 k' v hf
      exact ⟨hs (k', v) (List.mem_of_find?_eq_some hf), hs⟩
  · obtain rfl := h1 rfl; exact ⟨hReal k, hs⟩

section IrredPkg
attribute [local irreducible]
  Computational.Proofs.WordRAM.Compile.Interface.wireEval
  Computational.Proofs.WordRAM.Compile.Interface.gsupp

private noncomputable def hkdfPrfCompilePkg (S : Setup) (b : QueryBudget)
    (roMode allowRevealDh hybridCheck : Bool) {w n nIO : ℕ}
    (hS : SetupFits32 S) (hWin : RAMWordWindow w) (hn : n ≤ nIO)
    (hOK : RAMWidthOK w (2 * pqxdhRAMTimeMin S b b.q_ro nIO) nIO) :
    ActiveCompilePkg S b hybridCheck w hWin n nIO hkdfPrfOracle .unit where
  dIn := ()
  ws0 := pqHkdfPrfWireSecW tightWidths
  hCompat := pqHkdfPrfW_bridgeCompat tightWidths
  A_nat := hndlHkdfPrfNativeAns keyIndAnsCap
  A_hon := hndlHkdfPrfHonestAns
  EC := pqECNatHkdfPrf w (ramWordWindow_pos hWin) keyIndAnsCap
  inLay := unitLay
  hInLayW := layW_unit w
  hInNoList := rfl
  hInLayEnc := unit_layEnc
  hInLayOK := unit_layOK
  hInValFitsW := fun x h => valFitsW_of_noNatList sEnc unitLay rfl x (by rw [unit_layEnc]; exact h)
  hInDesSlope := fun x _ => by
    cases x; simp only [ndesSlopeTD, unitLay, laySlope, layConst]
    have := ramWordWindow_le192 hWin; omega
  initC := hndlHkdfPrfInitC S b
  handleC := hndlHkdfPrfHandleC S b roMode allowRevealDh
  qBud := hndlHkdfPrfQueryBudget S b
  isKem := false
  InHonest := UnitInHonest
  AnsHonest := HkdfPrfAnsHonest
  chalPreds := hkdfPrfChalPreds
  hInitCostLe := hndlHkdfPrfInitC_cost_le S b
  hHdlCostLe := hndlHkdfPrfHandleC_cost_le S (q_total_le_two_pow_192_of_ramWidthOK hWin hOK)
    roMode allowRevealDh
  hRedGen := pqHkdfPrf_pqEMF_redGenOK1HT tightWidths w keyIndAnsCap (ramWordWindow_ge64 hWin)
    (ramWordWindow_le192 hWin)
    (by unfold Fits keyIndAnsCap
        exact (show 2 ^ 17 < 2 ^ 64 by decide).trans_le
          (Nat.pow_le_pow_right (by decide) (ramWordWindow_ge64 hWin)))
    (hndlHkdfPrfRunRed S b roMode allowRevealDh hybridCheck)
    (hndlHkdfPrfRunRed_hndlQueryTag S b roMode allowRevealDh hybridCheck)
    (hndlHkdfPrfRunRed_opsB S b roMode allowRevealDh hybridCheck)
  hXBInit := (hndlHkdfPrfRunRed_compXB (cap := keyIndAnsCap) S b roMode allowRevealDh hybridCheck
    (ramWordWindow_pos hWin) (pqECNatHkdfPrf w (ramWordWindow_pos hWin) keyIndAnsCap)).1
  hXBHdl := (hndlHkdfPrfRunRed_compXB (cap := keyIndAnsCap) S b roMode allowRevealDh hybridCheck
    (ramWordWindow_pos hWin) (pqECNatHkdfPrf w (ramWordWindow_pos hWin) keyIndAnsCap)).2.1
  hXBFin := (hndlHkdfPrfRunRed_compXB (cap := keyIndAnsCap) S b roMode allowRevealDh hybridCheck
    (ramWordWindow_pos hWin) (pqECNatHkdfPrf w (ramWordWindow_pos hWin) keyIndAnsCap)).2.2
  hReqLe := hndlHkdfPrfRunRed_compReq_le S b roMode allowRevealDh hybridCheck (ramWordWindow_ge64 hWin)
  hFitsReSamp := fun c ρ => compFitsW_reSampC_hkdfPrf_iff (ramWordWindow_pos hWin) sEnc
    (hndlHkdfPrfNativeAns keyIndAnsCap) c ρ
  hGsuppReSamp := fun A c ρ => gsupp_reSampC_hkdfPrf_eq (ramWordWindow_pos hWin) A c ρ
  hInitFits := fun x _ => by cases x; exact hndlHkdfPrfInitC_compFitsW hWin hOK
  hHdlFits := fun hSt t hq => hndlHkdfPrfHandleC_compFitsW roMode allowRevealDh hS hWin hn hOK hSt t hq
  hFinFits := fun hSt c₀ => hndlHkdfPrfFinishQuadC_compFitsW hybridCheck hS hWin hOK hSt c₀
  hExInit := fun x => by cases x; exact exactX_hkdfPrfInit_le S b roMode allowRevealDh hybridCheck hWin
  hExFin := fun hSt c₀ => exactX_finishQuad_hkdfPrf_le S b roMode allowRevealDh hybridCheck hWin hS hSt c₀
  hExHdl0 := fun hSt t hq hk0 =>
    exactX_hkdfPrfHandle_kind0_le S b roMode allowRevealDh hybridCheck hWin hS hSt t hq hk0
  hExHdl1 := fun hSt t hq hk1 =>
    exactX_hkdfPrfHandle_kind1_le S b roMode allowRevealDh hybridCheck hWin hS hSt t hq hk1
  hRoCostAtS := fun st sec =>
    costAtS_reSampC_hkdfPrfHandle_ro_le S b roMode allowRevealDh (ramWordWindow_pos hWin) st sec
  hRoGuarded := fun st sec =>
    reSampC_hkdfPrfHandle_ro_guarded (pqBaseSampFn w (ramWordWindow_pos hWin))
      (hndlHkdfPrfNativeAns keyIndAnsCap) S b roMode allowRevealDh st sec
  hInitQZero := hndlHkdfPrfInitC_queries_zero S b
  hHdlQLe := hndlHkdfPrfHandleC_queries_le S b roMode allowRevealDh
  hInitInvNat := fun x _ hv => by
    cases x; exact (hndlHkdfPrfInitC_inv S b (hndlHkdfPrfNativeAns keyIndAnsCap) 14563 hv).1
  hInitInvHon := fun x _ _ hv => by
    cases x
    let hI := hndlHkdfPrfInitC_inv S b hndlHkdfPrfHonestAns 3168 hv
    exact ⟨hI.1, fun _ => hI.2⟩
  hHdlInvNat := fun hSt t _ hv => hndlHkdfPrfHandleC_native_inv S b roMode allowRevealDh hSt t hv
  hHdlInvHon := fun hSt t _ hv => hndlHkdfPrfHandleC_honest_inv S b roMode allowRevealDh hSt t hv
  hHdlRespTag := fun st t _ hv => hndlHkdfPrfHandleC_respTag S b roMode allowRevealDh st t hv
  hHdlRoShape := fun hSt sec _ hv => by
    have hInv := (hndlHkdfPrfHandleC_native_inv S b roMode allowRevealDh hSt (.roQuery sec) hv).1
    unfold hndlHkdfPrfHandleC at hv
    exact hndlActiveHandleC_ro_resp_shape roMode sec hInv (mem_gsupp_dispatchKeyIndQ_ro S sec hv)
  hShortToNat := shortAnsAt_pqChal_to_hndlHkdfPrfNativeAns tightWidths (ramWordWindow_pos hWin)
  hHonToNat := hkdfPrfAnsHonest_to_hndlHkdfPrfNativeAns tightWidths (ramWordWindow_pos hWin)
  hHonToHon := hkdfPrfAnsHonest_to_hndlHkdfPrfHonestAns (W := tightWidths) (ramWordWindow_pos hWin)
  hInHonLen := fun x _ => by cases x; exact Nat.zero_le _
  hQueryCapsEval := fun oa hAdvBnd x j' => by
    cases x
    change ((hndlHkdfPrfRunRed S b roMode allowRevealDh hybridCheck).eval (fun _ => oa) ()).IsQueryBoundP
      (fun t => assocPred (hkdfPrfChalPreds j') t = true) (![hndlHkdfPrfQueryBudget S b, primQueryBudget S b] j')
    rw [hndlHkdfPrfRunRed_eval S b roMode allowRevealDh hybridCheck (fun _ => oa)]
    fin_cases j'
    · refine isQueryBoundP_mono_pred _ (fun t ht => ?_)
        (hndlHkdfPrfActiveRed_eval_qPrf_bound S b roMode allowRevealDh hybridCheck (fun _ => oa))
      rcases t with (u | pq) | xq <;> simp [assocPred, hkdfPrfChalPreds] at ht ⊢
    · have hGameBnd : oa.IsQueryBoundP (_root_.ReductionDsl.isGameQuery (G := keyIndSpec S)) b.q_total :=
        isQueryBoundP_mono_pred _
          (fun q hq => by cases q <;> simp [_root_.ReductionDsl.isGameQuery] at hq ⊢) hAdvBnd.1
      refine isQueryBoundP_mono_pred _ (fun t ht => ?_)
        (hndlHkdfPrfActiveRed_eval_qPrim_bound S b roMode allowRevealDh hybridCheck
          (fun _ => oa) hGameBnd)
      rcases t with (u | pq) | xq <;> simp [assocPred, hkdfPrfChalPreds, isPrimQuery] at ht ⊢

end IrredPkg

/-- Unified `HndlRes1` certificate for `hndlHkdfPrfTransducer` at general
`hndlKeyIndAnsBound S b 0 + 2 ^ 18 ≤ nIO`. -/
theorem hkdfPrfHndlRes1 (S : Setup) (b : QueryBudget) (roMode allowRevealDh hybridCheck : Bool)
    {w n nIO : ℕ} (nAns : ℕ) (hS : SetupFits32 S) (hWin : RAMWordWindow w) (hnMin : ramWireMin ≤ n)
    (hn : n ≤ nIO) (hnAns : hndlKeyIndAnsBound S b 0 + 2 ^ 18 ≤ nIO)
    (hOK : RAMWidthOK w (2 * pqxdhRAMTimeMin S b b.q_ro nIO) nIO) :
    HndlRes1 S b w n (hndlKeyIndAnsBudget S b nAns) nIO b.q_ro (keyIndKindCounts b)
      pqChalAnsBudget UnitInHonest HkdfPrfAnsHonest hkdfPrfChalPreds
      ![hndlHkdfPrfQueryBudget S b, primQueryBudget S b]
      (hndlHkdfPrfWire (keyIndGame S))
      (hndlHkdfPrfTransducer S b roMode allowRevealDh hybridCheck hWin n nIO)
      (KeyIndAdvOK S b) :=
  (hkdfPrfCompilePkg S b roMode allowRevealDh hybridCheck hS hWin hn hOK).hndlRes1
    nAns hnMin hn hnAns hOK

/-- Exact `HkdfPrf` advantage equality between `hkdfPrfAdvOf w hndlHkdfPrfTransducer` and
`dslHkdfPrfAdv`, at general `hndlKeyIndAnsBound S b 0 + 2 ^ 18 ≤ nIO`. -/
theorem hkdfPrfAdvOf_eq_dslHkdfPrfAdv (S : Setup) (P : Primitives) (b : QueryBudget)
    (hP : CryptoWellFormedPrimitivesδ P) (hSpqr : SpqrOutBounded P)
    (roMode allowRevealDh hybridCheck : Bool) {w n nIO : ℕ}
    (hS : SetupFits32 S) (hWin : RAMWordWindow w) (hnMin : ramWireMin ≤ n) (hn : n ≤ nIO)
    (hnAns : hndlKeyIndAnsBound S b 0 + 2 ^ 18 ≤ nIO)
    (hOK : RAMWidthOK w (2 * pqxdhRAMTimeMin S b b.q_ro nIO) nIO)
    (A : BoundedAdv (KeyIndAdversary S) b)
    (hAdvBnd : AdvGameBounded (keyIndGame S) b.q_total (keyIndKindCounts b) n A.1.run) :
    HkdfPrf P (hkdfPrfAdvOf w
      (hndlHkdfPrfTransducer S b roMode allowRevealDh hybridCheck hWin n nIO)
      (keyIndGame S) A.1.run b.q_total (hndlHkdfPrfQueryBudget S b) (primQueryBudget S b)) =
      HkdfPrf P (dslHkdfPrfAdv S b roMode allowRevealDh hybridCheck A.1) := by
  have hw0 : 0 < w := ramWordWindow_pos hWin
  let f := pqBaseSampFn w hw0
  let R₀ := hndlHkdfPrfRunRed S b roMode allowRevealDh hybridCheck
  let R_prf := hndlHkdfPrfTransducer S b roMode allowRevealDh hybridCheck hWin n nIO
  let pkg := hkdfPrfCompilePkg S b roMode allowRevealDh hybridCheck hS hWin hn hOK
  have hRes := hkdfPrfHndlRes1 S b roMode allowRevealDh hybridCheck n hS hWin hnMin hn hnAns hOK
  suffices hExp : hkdfPrfExp P
      (hkdfPrfAdvOf w R_prf (keyIndGame S) A.1.run b.q_total
        (hndlHkdfPrfQueryBudget S b) (primQueryBudget S b)) =ᵈ
      hkdfPrfExp P (dslHkdfPrfAdv S b roMode allowRevealDh hybridCheck A.1) by
    unfold HkdfPrf; rw [hExp.evalDist_eq]
  unfold hkdfPrfExp
  let P_dk : DRKey → Prop := fun dk =>
    dk.rootKey.length = 32 ∧ dk.chainKey.length = 32 ∧ dk.pqrKey.length = 32
  refine evalDistEq_bind_right_of_support_loc _ fun bBit _ =>
    evalDistEq_bind_right_of_support_loc _ fun ss _ => ?_
  let implPrf : QueryImpl hkdfPrfSpec (StateT (List (HkdfPrfQuery × DRKey)) ProbComp) :=
    fun q => do
      if bBit then return P.hkdfDerive96 (q.buildIkm ss)
      else
        let cache ← get
        match cache.find? (fun (q', _) => q' == q) with
        | some (_, dk) => return dk
        | none =>
          let dk ← liftM sampleDRKey96
          set ((q, dk) :: cache)
          return dk
  let chalImplS : QueryImpl (primSpec + hkdfPrfSpec)
      (StateT (List (HkdfPrfQuery × DRKey)) ProbComp) :=
    (fun q₁ => ((primBaseImpl P).liftTarget (StateT (List (HkdfPrfQuery × DRKey)) ProbComp)) (.inr q₁)) +
      implPrf
  let fullImpl : QueryImpl (_root_.SignalPqxdh.PrimBaseSpec + hkdfPrfSpec)
      (StateT (List (HkdfPrfQuery × DRKey)) ProbComp) :=
    (primBaseImpl P).liftTarget (StateT (List (HkdfPrfQuery × DRKey)) ProbComp) + implPrf
  have hHonChal : ∀ (s : List (HkdfPrfQuery × DRKey)), (∀ e ∈ s, P_dk e.2) →
      ∀ (q : (primSpec + hkdfPrfSpec).Domain) out, out ∈ support ((chalImplS q).run s) →
        (HkdfPrfAnsHonest q out.1 ∧
          ShortAnsAt (primSpec + hkdfPrfSpec)
            (ansBudgetSum primAnsBudget hkdfPrfAnsBudget) q out.1) ∧
        (∀ e ∈ out.2, P_dk e.2) := by
    intro s hs q out hout
    rcases q with q₁ | q₂
    · obtain ⟨ha, hsEq⟩ := primBaseImpl_liftTarget_inr_mem hout; rw [hsEq]
      exact ⟨⟨⟨P, hP, hSpqr, ha⟩,
        (shortAnsAt_sum_inl_iff ..).2 (primImpl_shortAnsAt hP hSpqr q₁ out.1 ha)⟩, hs⟩
    · change out ∈ support ((implPrf q₂).run s) at hout
      dsimp only [implPrf] at hout
      obtain ⟨hV, hs'⟩ := prfCache_step_loc bBit (fun q : HkdfPrfQuery => P.hkdfDerive96 (q.buildIkm ss))
        sampleDRKey96 (fun x => x.1 == q₂) (fun q => hkdfDerive96_byte_lens hP (q.buildIkm ss))
        (fun _ => sampleDRKey96_lens_loc) s hs q₂ out
        (fun hb => by subst hb; simpa [StateT.run_pure] using hout)
        (fun hb => by
          subst hb
          simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get, pure_bind] at hout
          exact ⟨fun _ _ hf => by rw [hf] at hout; simpa [StateT.run_pure] using hout,
            fun hf => by
              rw [hf] at hout
              simp only [StateT.run_bind, StateT.run_set, StateT.run_pure,
                support_bind, Set.mem_iUnion, support_pure, Set.mem_singleton_iff] at hout
              obtain ⟨⟨v, s'⟩, hv, _, rfl, rfl⟩ := hout
              change (v, s') ∈ support (sampleDRKey96 >>= fun a => pure (a, s)) at hv
              simp only [support_bind, Set.mem_iUnion, support_pure, Set.mem_singleton_iff,
                Prod.mk.injEq] at hv
              obtain ⟨v', hv', rfl, -⟩ := hv; exact ⟨v, hv', rfl⟩⟩)
      refine ⟨⟨hV, (shortAnsAt_sum_inr_iff ..).2 ?_⟩, hs'⟩
      unfold ShortAnsAt
      let dk : DRKey := out.1
      change (BitCodec.encode q₂ ++ BitCodec.encode dk).length ≤
        (BitCodec.encode q₂).length + 2 ^ 17
      rw [List.length_append, encode_drKey_len_of_32 hV]
      exact Nat.add_le_add_left (by decide) _
  refine EvalDistEq.bind_left ?_ (fun (p : Bool × List (HkdfPrfQuery × DRKey)) => pure (p.1 == bBit))
  have hStrip :
      (simulateQ fullImpl
        (hkdfPrfAdvOf w R_prf (keyIndGame S) A.1.run b.q_total
          (hndlHkdfPrfQueryBudget S b) (primQueryBudget S b)).run).run [] =
      (simulateQ fullImpl
        (R_prf.eval w RAMMacros.none (hndlHkdfPrfWire (keyIndGame S)) (fun _ => A.1.run)
          () b.q_total)).run [] := by
    dsimp only [hkdfPrfAdvOf, hndlHkdfPrfWire, OracleRAMTransducer.eval, fullImpl]
    rw [unifAssocBridge_toQueryImpl primSpec hkdfPrfSpec]; unfold capQ₀
    rw [capQ_simulateQ_routeUnifAssoc, simulateQ_routeUnifAssoc_split, simulateQ_routeUnifAssoc_split]
    change (simulateQ ((fun u => ((primBaseImpl P).liftTarget _) (.inl u)) + chalImplS)
      (MainSecurity.capQ (fun j t => (![fun q => q.isRight, isPrimQuery] : Fin 2 → _) j (assocDom t))
        ![hndlHkdfPrfQueryBudget S b, primQueryBudget S b] _
        (R_prf.evalKernel w RAMMacros.none (hndlHkdfPrfWire (keyIndGame S)) (fun _ => A.1.run) () b.q_total))).run [] = _
    exact simulateQ_stateful_capQ_eq_of_restrictAnsAt _ _ _ (primBaseImpl_liftTarget_inl_run P)
      (fun s hs q out hout => ⟨(hHonChal s hs q out hout).1.2, (hHonChal s hs q out hout).2⟩) _
      (fun j => by
        have hQ0 := hRes.queryCaps () trivial (Nat.zero_le _) A.1.run hAdvBnd A.2 j
        rw [pqChalAnsBudget_eq_hkdfPrf] at hQ0
        refine isQueryBoundP_mono_pred _ (fun t ht => ?_) hQ0
        fin_cases j <;> (rcases t with _ | (_ | _) <;>
          simp [assocDom, isPrimQuery, liftChalPred, hkdfPrfChalPreds] at ht ⊢))
      [] (fun _ h => by simp at h)
  change (simulateQ fullImpl _).run [] =ᵈ (simulateQ fullImpl _).run []
  refine Eq.ndrec (motive := fun x => x =ᵈ _) ?_ hStrip.symm
  let Good : ImplClass (_root_.SignalPqxdh.PrimBaseSpec + hkdfPrfSpec) :=
    fun σ impl s =>
      ∃ hσ : σ = List (HkdfPrfQuery × DRKey), hσ ▸ impl = fullImpl ∧ ∀ e ∈ hσ ▸ s, P_dk e.2
  have hSim := pkg.kernelSim1 hnMin hn hnAns hOK A.1.run hAdvBnd () (Nat.zero_le _)
  have hRun1 : RunEqD Good
      (R_prf.eval w RAMMacros.none (hndlHkdfPrfWire (keyIndGame S)) (fun _ => A.1.run) () b.q_total)
      ((reSampR f R₀).eval (fun _ => A.1.run) ()) :=
    runEqD_wire_of_kernelSim1 (pqHkdfPrfWireSecW tightWidths) (pqHkdfPrfW_bridgeCompat tightWidths)
      f (hndlHkdfPrfNativeAns keyIndAnsCap) R₀ (hndlHkdfPrfWire (keyIndGame S)) rfl R_prf w
      b.q_total A.1.run () hSim fun σ impl s ⟨hσ, hImpl, hS0⟩ => by
        subst hσ; dsimp only at hImpl; subst hImpl
        refine ⟨fun s' => ∀ e ∈ s', P_dk e.2, ⟨?_, ?_⟩, hS0⟩
        · intro m st hInvS p hMem
          have hRunU := primBaseImpl_liftTarget_inl_run (σ := List (HkdfPrfQuery × DRKey)) P m st
          have hFwd : (reSampI pqHkdfPrfIface f).fwdU m =
              liftM ((_root_.SignalPqxdh.PrimBaseSpec + hkdfPrfSpec).query (.inl (.inl m))) := rfl
          have hMem' : p ∈ support (((primBaseImpl P).liftTarget
              (StateT (List (HkdfPrfQuery × DRKey)) ProbComp) (.inl m)).run st) := by
            simp only [QueryImpl.compose, wireBridge, hFwd, simulateQ_spec_query, fullImpl,
              QueryImpl.add_apply_inl] at hMem
            exact hMem
          rw [hRunU, support_map] at hMem'
          obtain ⟨_, _, hEq⟩ := hMem'
          exact (congrArg Prod.snd hEq) ▸ hInvS
        · intro g x' st hInvS p hp
          let ws := (pqHkdfPrfWireSecW tightWidths).reSamp f
          let _ := ws.domCodec; let _ := ws.pairCodec
          rcases p with ⟨p1, st'⟩
          let p1' : ((reSampI pqHkdfPrfIface f).cod g).denote := p1
          have hp' : (p1', st') ∈ (fun q : _ × List (HkdfPrfQuery × DRKey) =>
                ((reSampI pqHkdfPrfIface f).dec g x' q.1, q.2)) ''
              support ((fullImpl ((reSampI pqHkdfPrfIface f).enc g x')).run st) := by
            have hp0 : (p1', st') ∈ support ((simulateQ fullImpl
              ((reSampI pqHkdfPrfIface f).dec g x' <$>
                liftM ((_root_.SignalPqxdh.PrimBaseSpec + hkdfPrfSpec).query
                  ((reSampI pqHkdfPrfIface f).enc g x')))).run st) := hp
            simpa only [simulateQ_map, simulateQ_spec_query, StateT.run_map, support_map] using hp0
          obtain ⟨⟨u, st''⟩, hu, hEqp⟩ := hp'
          have hP1 : (reSampI pqHkdfPrfIface f).dec g x' u = p1' := congrArg Prod.fst hEqp
          have hStEq : st'' = st' := congrArg Prod.snd hEqp
          subst hStEq
          change hndlHkdfPrfNativeAns keyIndAnsCap g x' p1' ∧ ∀ e ∈ st'', P_dk e.2
          rw [← hP1]
          rcases g with (t | fm) | c
          · have hCh := hHonChal st hInvS (.inl (t.enc x')) (u, st'') hu
            exact ⟨by cases t <;>
              exact hkdfPrfAnsHonest_to_hndlHkdfPrfNativeAns tightWidths hw0 _ x' u hCh.1.1, hCh.2⟩
          · have hCh := hHonChal st hInvS (.inl (fm.enc x')) (u, st'') hu
            exact ⟨by cases fm <;>
              exact hkdfPrfAnsHonest_to_hndlHkdfPrfNativeAns tightWidths hw0 _ x' u hCh.1.1, hCh.2⟩
          · have hCh := hHonChal st hInvS (.inr (hkdfPrfOracle.enc c x')) (u, st'') hu
            exact ⟨by cases c <;>
              exact hkdfPrfAnsHonest_to_hndlHkdfPrfNativeAns tightWidths hw0 _ x' u hCh.1.1, hCh.2⟩
  have hRun2 : RunEqD Good
      ((reSampR f R₀).eval (fun _ => A.1.run) ()) (R₀.eval (fun _ => A.1.run) ()) :=
    RunEqD.of_DEqS (eval_reSampR_deq_hkdfPrf hw0 R₀ (fun _ => A.1.run) ())
      fun σ impl s ⟨hσ, hImpl, _⟩ => by
        subst hσ; dsimp only at hImpl; subst hImpl
        intro m st
        change (simulateQ fullImpl
          (liftM ((_root_.SignalPqxdh.PrimBaseSpec + hkdfPrfSpec).query (.inl (.inl m))))).run st =ᵈ _
        rw [simulateQ_query]
        change (((primBaseImpl P).liftTarget
          (StateT (List (HkdfPrfQuery × DRKey)) ProbComp) (.inl m)).run st) =ᵈ _
        rw [primBaseImpl_liftTarget_inl_run P m st]
        exact EvalDistEq.refl _
  have hDist := (hRun1.trans hRun2) (List (HkdfPrfQuery × DRKey)) fullImpl []
    ⟨rfl, rfl, fun _ h => by simp at h⟩
  have hR0Eq : R₀.eval (fun _ => A.1.run) () =
      (dslHkdfPrfAdv S b roMode allowRevealDh hybridCheck A.1).run := by
    rw [hndlHkdfPrfRunRed_eval]; rfl
  rw [hR0Eq] at hDist
  exact hDist

/-- **Unified native Word-RAM `InSecHkdfPrf` closure for all 3 HNDL active modes**
(`(roMode, allowRevealDh, hybridCheck)` ∈ `{(false,true,false), (true,false,true), (true,true,false)}`)
and any `2 ^ 60 ≤ addrBound ≤ 8 * 2 ^ (w - 4)`. -/
theorem dslHkdfPrfAdv_le_inSec {S : Setup} {P : Primitives}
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
    HkdfPrf P (dslHkdfPrfAdv S b roMode allowRevealDh hybridCheck A.1) ≤
      InSecHkdfPrf P w
        (pqxdhTimeH S b b.q_ro T_A (hndlKeyIndIOBound S b n))
        (pqxdhDescH (2 ^ 27) D_A)
        (hndlHkdfPrfQueryBudget S b) (primQueryBudget S b) := by
  let ctx := mkHndlKeyIndCtxAt hP hSpqr hw hAddrLo hAddrHi hnMin hnMax hOK hDA A hA
  have hOK2 := ramWidthOK_two_ramTimeMin_of_addr (q_off := b.q_ro) (Nat.le_add_right b.q_ro b.q_roRoot) hOK
  have hnLeIO : n ≤ hndlKeyIndIOBound S b n := by
    unfold hndlKeyIndIOBound hndlKeyIndAnsBound; omega
  have hnAns : hndlKeyIndAnsBound S b 0 + 2 ^ 18 ≤ hndlKeyIndIOBound S b n := by
    unfold hndlKeyIndIOBound hndlKeyIndAnsBound; omega
  have hCert : Link1.HndlTightCert1 (2 ^ 27)
      (hndlHkdfPrfTransducer S b roMode allowRevealDh hybridCheck hw n (hndlKeyIndIOBound S b n)) :=
    hndlTightCert1_hkdfPrf (n := n) S b roMode allowRevealDh hybridCheck hw hOK2
  have hRes := hkdfPrfHndlRes1 S b roMode allowRevealDh hybridCheck n hS hw hnMin hnLeIO hnAns hOK2
  obtain ⟨prfNat, hBnd, hRAM, hEqNat⟩ := hndl_hkdfPrf_link_tight ctx hCert hRes
  have hEqDsl := hkdfPrfAdvOf_eq_dslHkdfPrfAdv S P b hP hSpqr roMode allowRevealDh hybridCheck
    hS hw hnMin hnLeIO hnAns hOK2 A ctx.hAdvBnd
  rw [← hEqDsl, hEqNat]
  exact le_inSecHkdfPrf hBnd hRAM

end Computational.Proofs.Hndl.WordRAM.Pqxdh.CompileHkdfPrf
