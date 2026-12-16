/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.KiV2ShcrFits  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonFuels  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonRes  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.PqMFSampR
import Computational.Proofs.WordRAM.Form1.Pqxdh.AutoPqCanonMiscRen
import Computational.Proofs.WordRAM.Form1.Pqxdh.KeyIndKernelSim
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrRespFit
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSplitCosts

/-! # V2 `exactX`, Per-Kind `tB`, & `Comp.queries` Bounds for `KeyInd.shcr` (`KiV2ShcrDX`) -/

public section

set_option autoImplicit false

open Computational.Proofs.SignalPqxdh.AtomicLift (compRename mapComp tlPrimKeyInd)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs (shcr1KeyKindBaseInit
  shcr1KeyKindInitC)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH (shcr1KeyKindHandlePostCH
  shcr1KeyKindHandlePreCH shcrKeyInd1KeyKindAtomicProgH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK (dispatchKeyIndQ
  keyIndCoreFuels roAvlTy roListAtomicTy roShadowQueryC runAt2 runAt3 runAt4 runAt5 runAt6
  shcrActiveGenSpkLeg shcrCorruptLeg shcrExtractLeg shcrGenOpkLeg shcrInitPrin1KeyLeg
  shcrKindFinishC shcrLiftLegArmK shcrRegKeyLeg shcrResumePreRoC shcrRevDhLeg shcrRevSessLeg
  shcrRevSpkLeg shcrRoArmK shcrRoListAtomicE shcrTestLeg wkRen1)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKH (shcrAccArmPostKH
  shcrAcceptPostRoCH shcrAcceptPreRoCH shcrInitArmPostKH shcrInitArmPreKH
  shcrInitiatePostRoCH shcrInitiatePreRoCH shcrKindResumeCH shcrResumePostRoCH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (avlHeightCap
  avlPathItemTy)
open Computational.Proofs.WordRAM.Compile.CompCompileOpsOn (compOpsB)
open Computational.Proofs.WordRAM.Compile.CompXBExact (exactX)
open Computational.Proofs.WordRAM.Compile.CompileSim (GuardedQueriesWithin compQFit
  wireEval_queriesWithin)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred wireEval)
open Computational.Proofs.WordRAM.Compile.NatRangeCut (wireEval_rename)
open Computational.Proofs.WordRAM.Compile.PqMFSampR (redOps2B)
open Computational.Proofs.WordRAM.Compile.PqMFTable (pqEMF pqMFOpB)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampC)
open Computational.Proofs.WordRAM.Form1.GenOKCAt (costAtS)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval (BShpOK)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AutoPqCanonMiscRen (avlInsertAtPathC_cost_ge
  avlSearchB192C_costAtS_ge compRename_costAtS costAtS_bind_ge_left costAtS_bind_none_eq
  costAtS_bind_ret_ge reSampC_compRename_gen)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (canonAuthPrimC
  canonAuthPrimC_queries canonAuthPrimR2 mapQueryComp tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile (pqECNatAuthPrim)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KiV2ShcrFits (cl3 kiLift kiShcr_phase_fin
  kiShcr_phase_handle_both kiShcr_phase_res)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampFixedE clampFixedE_eval
  clampIn2 clampPhase1 clampPhase3 needsClamp redOps2B_pqMFOpB_clampIn2 renClamp3)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonFuels (canonKeyIndNatFuels)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline (canonKeyIndHeadlineFuels
  canonKeyIndSplitNums canonKiShcrHR2_costAtS_le)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndArmLeaves (kiPrJ)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrArms (DispatchSteps KiC KiCA
  KiCtx KiE KiPause KiQ KiR KiShcrSt KiSt KiTy L_ki RoShadowArgTy canonX_compRename
  canonX_eq_canonAuthPrimC dispatchKeyIndQ_elim dynX_canonX_rename eW kiAuthF kiDispatch
  polyPre pqPrimToAuthC_compRename rawDX rawDX_bind_ret renHead1 roShadowBody
  roShadow_eq_bind_closed shcr1KeyKindHandlePostCH_dispatch_eq
  shcr1KeyKindHandlePreCH_dispatch_eq tryPauseC wrapPreInl)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrCerts (kiPauseShp kiRawAns
  kiRawTightSiteD ki_exactX_le_rawDynX polyFin polyResume polyRo pqEMF_opX_eq_pqAuthEMF
  resume2G stShpRaw tryPauseBody)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrDynX (kiIn2 kiQArg kiShcrRd
  kiShcrW)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrLeaves (kiShcr_exactX_cd_eq_zero
  kiShcr_exactX_init_le kiShcr_hw0)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrResClose (KiShcrWidthHyps
  kiShcrNBase kiShcrNTop pair_bytes_sum_le_of_encode)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrRespFit (canonKiShcrHR2_cd_eq
  canonKiShcrHR2_fin_eq canonKiShcrHR2_init_eq canonKiShcrHR2_post_eq canonKiShcrHR2_pre_eq
  canonKiShcrHR2_res_eq)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonMFOps (shcrKH_pqMFOpB)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonRes (pqCanonQFix pqCanonQKind)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (keyIndAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSplitCosts (shcrKeyInd1KeyKindAtomicProgH_splitCert)
open Computational.Proofs.WordRAM.Form1.Pqxdh.WireIso (pqPrimToAuthC pqPrimToAuthR2)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (pqAuthPrimAnsBridge)
open ReductionDsl (Comp Env Iface PB Var bits pqAtomicOps pqAtomicSig pqPrimIface)
open SignalPqxdh (Bytes KeyIndQuery QueryBudget Setup)
open SignalPqxdh.Costed (AuthPTag pqAuthPrimIface)
open SignalPqxdh.Security (keyIndKindCounts stepCostBudgetRAM stepCostBudgetSplitRAM)
open SignalPqxdh.Security.RAM (keyIndGame)

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.KiV2ShcrDX

open OracleSpec
open _root_.ReductionDsl (Expr)
open SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH (shcr1KeyKindResumeCH)
open SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (avlInsertAtPathC)

abbrev qU {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T} {Γ : KiCtx} {t : KiTy}
    (c : Comp pqAtomicOps I Γ t) : ℕ :=
  c.queries (fun _ => 1) (fun _ => 0)

private theorem qU_rename {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ Δ : KiCtx} {t : KiTy} (ξ : ∀ {a}, Var Γ a → Var Δ a) (c : Comp pqAtomicOps I Γ t) :
    (compRename ξ c).queries (fun _ => 1) (fun _ => 0) = c.queries (fun _ => 1) (fun _ => 0) := by
  induction c generalizing Δ <;> simp [compRename, ReductionDsl.Comp.queries, *]

@[expose] def kiShcrBodyTB (S : Setup) (b : QueryBudget) (kk : Fin 2) : ℕ :=
  let N := canonKeyIndSplitNums S b
  if kk.val = 0 then 8120 * N.shcr.cOn + 1120000000 * keyIndKindCounts b 0 + 3760000000
  else 8120 * N.shcr.cOff + 5000000

noncomputable abbrev kiEX {w : ℕ} (hw0 : 0 < w) {Γ : KiCtx} {t : KiTy}
    (c : Comp pqAtomicOps (kiPrJ w hw0) Γ t) (ρ : Env Γ) : ℕ :=
  exactX (I := kiPrJ w hw0) (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap) (pqEMF w)
    (pqECNatAuthPrim w hw0 keyIndAnsCap) c ρ

private theorem shcr_canon_opsB (S : Setup) (b : QueryBudget) :
    let R := canonAuthPrimR2 tightWidths (pqPrimToAuthR2 (clampIn2 (shcrKeyInd1KeyKindAtomicProgH S b)))
    compOpsB pqMFOpB R.handlePre = true ∧ compOpsB pqMFOpB R.resume = true ∧
    compOpsB pqMFOpB R.handlePost = true ∧ compOpsB pqMFOpB R.finish = true := by
  have h := shcrKH_pqMFOpB S b
  rw [← redOps2B_pqMFOpB_clampIn2, ← KeyIndKernelSim.redOps2B_pqPrimToAuthR2,
    ← KeyIndKernelSim.redOps2B_canonAuthPrimR2] at h
  simp only [redOps2B, Bool.and_eq_true] at h
  exact ⟨h.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

theorem kiShcr_exactX_init_headline_le {S : Setup} {b : QueryBudget} {w n : ℕ} (hw64 : 64 ≤ w)
    {x : Bytes × Bytes} (hx : ((kiShcrW S).cIn₁.encode x).length ≤ UnboundedAssembly.keyIndNIO n) :
    kiEX (kiShcr_hw0 hw64) (kiShcrRd S b (kiShcr_hw0 hw64)).init (.cons x .nil) ≤
      (canonKeyIndHeadlineFuels S b n).shcrXI := by
  have := kiShcr_exactX_init_le S b hw64 (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap) keyIndAnsCap x
  have := pair_bytes_sum_le_of_encode hx
  dsimp only [kiEX, kiShcrRd, canonKeyIndHeadlineFuels, canonKeyIndNatFuels] at *
  omega

theorem kiShcr_exactX_cd_headline_le {S : Setup} {b : QueryBudget} {w n : ℕ} (hw64 : 64 ≤ w)
    (s : KiSt.denote) (c : Bool) :
    kiEX (kiShcr_hw0 hw64) (kiShcrRd S b (kiShcr_hw0 hw64)).chDone (.cons s (.cons c .nil)) ≤
      (canonKeyIndHeadlineFuels S b n).shcrXC :=
  (kiShcr_exactX_cd_eq_zero S b (kiShcr_hw0 hw64) _ _ _ s c).le.trans (Nat.zero_le _)

private theorem exactX_clampPhase3_le {w : ℕ} (hw64 : 64 ≤ w) {t₀ t₁ out : KiTy}
    (c0 : KiC [t₀, t₁, .prod (PB 32) (PB 1568)] out)
    (hops : compOpsB pqMFOpB (canonAuthPrimC tightWidths (pqPrimToAuthC (clampPhase3 c0))) = true)
    (v₀ : t₀.denote) (v₁ : t₁.denote) (y : Bytes × Bytes) :
    kiEX (kiShcr_hw0 hw64) (kiLift (kiShcr_hw0 hw64) (clampPhase3 c0)) (.cons v₀ (.cons v₁ (.cons y .nil))) ≤
      (38 * y.1.length + 66) + (38 * y.2.length + 66) + rawDX w c0 (.cons v₀ (.cons v₁ (.cons (cl3 y) .nil))) := by
  refine (ki_exactX_le_rawDynX hw64 (kiShcr_hw0 hw64) _ hops _).trans (le_of_eq ?_)
  have hTake : ∀ (k : ℕ+) (bs : Bytes), (Compile.PqAuthMFTable.pqAuthEMF w).opX (.pbytesTakeK k k) bs =
      38 * bs.length + 66 := fun k bs =>
    (pqEMF_opX_eq_pqAuthEMF hw64 (.pbytesTakeK k k) rfl bs).symm.trans (congrArg (38 * · + 66) (List.length_map _))
  let ρ0 : Env [t₀, t₁, .prod (PB 32) (PB 1568)] := .cons v₀ (.cons v₁ (.cons y .nil))
  rw [← canonX_eq_canonAuthPrimC]
  change rawDX w (clampPhase3 c0) ρ0 = _
  unfold clampPhase3
  simp only [show needsClamp (.prod (PB 32) (PB 1568)) = true from rfl, ↓reduceIte]
  rw [rawDX_bind_ret, rawDX, dynX_canonX_rename kiRawAns (kiRawTightSiteD w) renClamp3 c0
    (.cons v₀ (.cons v₁ (.cons (cl3 y) .nil))) (.cons ((clampFixedE (.prod (PB 32) (PB 1568)) (.var (.succ (.succ .zero)))).eval ρ0) ρ0)
    (fun | .zero | .succ .zero => rfl | .succ (.succ .zero) => (clampFixedE_eval _ _ _).trans rfl
         | .succ (.succ (.succ v)) => nomatch v)]
  simp only [eW, clampFixedE, ReductionDsl.CostAlg.Work.exprWork, ReductionDsl.Expr.eval, ReductionDsl.Env.get, ρ0, hTake, Nat.zero_add]

private theorem nBase_top (S : Setup) (b : QueryBudget) : kiShcrNBase S b + 40000 ≤ kiShcrNTop S b := by
  unfold kiShcrNTop
  omega

theorem kiShcr_exactX_fin_headline_le {S : Setup} {b : QueryBudget} {w n : ℕ}
    (h : KiShcrWidthHyps S b w n) {s : KiSt.denote} (hsR : BShpOK L_ki KiSt stShpRaw s) (c : Bool)
    {y : Bytes × Bytes} (hy : kiIn2 S n y) :
    kiEX (kiShcr_hw0 h.hw64) (kiShcrRd S b (kiShcr_hw0 h.hw64)).finish (.cons s (.cons c (.cons y .nil))) ≤
      (canonKeyIndHeadlineFuels S b n).shcrXF := by
  let hw0 := kiShcr_hw0 h.hw64
  change kiEX hw0 (kiShcrRd S b hw0).finish _ ≤ _
  rw [canonKiShcrHR2_fin_eq S b hw0]
  refine (exactX_clampPhase3_le h.hw64 (shcrKindFinishC (keyIndCoreFuels S b).M_on)
    (shcr_canon_opsB S b).2.2.2 s c y).trans ?_
  have h2 := (kiShcr_phase_fin h hw0 le_rfl (nBase_top S b) hsR c y).1
  have := pair_bytes_sum_le_of_encode hy
  have : n + 1 ≤ (keyIndKindCounts b 0 + 1) * (n + 1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have : (keyIndCoreFuels S b).M_on = keyIndKindCounts b 0 := rfl
  dsimp only [polyFin, Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval.FuelPoly.eval, Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval.FuelPoly.zero, kiAuthF, L_ki] at h2
  dsimp only [canonKeyIndHeadlineFuels, canonKeyIndNatFuels, UnboundedAssembly.keyIndNIO] at *
  omega

theorem kiShcr_exactX_res_tight_le {S : Setup} {b : QueryBudget} {w n : ℕ}
    (h : KiShcrWidthHyps S b w n) {s : KiSt.denote} {pv : (SignalPqxdh.AtomicLift.embedTy KiPause).denote}
    (hsR : BShpOK L_ki KiSt stShpRaw s) (hpR : BShpOK L_ki _ (kiPauseShp 14563) pv)
    {y : Bytes × Bytes} (hy : kiIn2 S n y) :
    kiEX (kiShcr_hw0 h.hw64) (kiShcrRd S b (kiShcr_hw0 h.hw64)).resume (.cons s (.cons pv (.cons y .nil))) ≤
      (canonKeyIndHeadlineFuels S b n).shcrXR := by
  let hw0 := kiShcr_hw0 h.hw64
  change kiEX hw0 (kiShcrRd S b hw0).resume _ ≤ _
  rw [canonKiShcrHR2_res_eq S b hw0]
  refine (exactX_clampPhase3_le h.hw64 (resume2G S (keyIndCoreFuels S b).M_on (keyIndCoreFuels S b).roCap)
    (shcr_canon_opsB S b).2.1 s pv y).trans ?_
  have h2 := ((kiShcr_phase_res h hw0 le_rfl (nBase_top S b) s pv y).1 hsR hpR).1
  have := pair_bytes_sum_le_of_encode hy
  have := h.bits_roCap_le_165
  have : (keyIndCoreFuels S b).M_on = keyIndKindCounts b 0 := rfl
  dsimp only [polyResume, Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval.FuelPoly.eval, Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval.FuelPoly.zero, kiAuthF, L_ki, avlHeightCap] at h2
  dsimp only [canonKeyIndHeadlineFuels, canonKeyIndNatFuels]
  omega

private theorem cOff_ge_roCap (S : Setup) (b : QueryBudget) (s : KiSt.denote) :
    3000 * bits (keyIndCoreFuels S b).roCap ≤ (canonKeyIndSplitNums S b).shcr.cOff := by
  set K := (keyIndCoreFuels S b).roCap
  refine le_trans ?_ ((shcrKeyInd1KeyKindAtomicProgH_splitCert S b).post_off_le s (.roQuery []) rfl)
  change 3000 * bits K ≤ costAtS (shcr1KeyKindHandlePostCH S b) (.cons s (.cons (kiQArg S (.roQuery [])) .nil))
  rw [shcr1KeyKindHandlePostCH_dispatch_eq S b]
  refine dispatchKeyIndQ_elim (fun c ρ => 3000 * bits K ≤ costAtS c ρ)
    (by refine ⟨fun _ _ _ _ _ he h => ?_, fun _ _ _ _ _ he h => ?_, fun c a b' ρ h => by
          dsimp only at h ⊢
          rwa [compRename_costAtS wkRen1 c (.cons a ρ) (.cons a (.cons b' ρ)) (fun | .zero | .succ _ => rfl)]⟩
        all_goals simpa only [costAtS, ReductionDsl.Expr.eval, he] using Nat.le_add_right_of_le (Nat.le_add_left_of_le h))
    s (.roQuery []) ?_
  unfold shcrRoArmK
  refine (costAtS_bind_ge_left _ _ _).trans' ?_
  rw [roShadow_eq_bind_closed]
  refine (costAtS_bind_ret_ge _ _ _).trans' ?_
  let ρ0 : Env [PB 192, KiSt, KiQ S] := .cons [] (.cons s (.cons (kiQArg S (.roQuery [])) .nil))
  let v0 := ((ReductionDsl.Expr.pair (shcrRoListAtomicE (.fst .v1))
    (.pair (.snd .v1) (.pair .v0 (SignalPqxdh.AtomicLift.aop (.pbytesToBytes 192) .v0)))).eval ρ0)
  rw [show (keyIndCoreFuels S b).roCap = K from rfl,
    compRename_costAtS renHead1 (roShadowBody K) (.cons v0 .nil) (.cons v0 ρ0) (fun | .zero => rfl)]
  dsimp only [roShadowBody]
  obtain ⟨hS, hN⟩ := avlSearchB192C_costAtS_ge (I := pqPrimIface) K (.fst (.snd .v0)) (.snd (.snd (.snd .v0))) _
  rw [costAtS_bind_none_eq _ _ _ hN]
  have hI := avlInsertAtPathC_cost_ge (I := pqPrimIface) (K := .base (.bytes 192)) (V := _root_.ReductionDsl.drKeyT)
    (Γ := [_root_.ReductionDsl.drKeyT, .prod (.opt _root_.ReductionDsl.drKeyT) (.list avlPathItemTy), RoShadowArgTy])
    K (.fst (.snd .v2)) (.snd .v1) (.snd (.snd (.snd .v2))) .v0
  dsimp only [ReductionDsl.Comp.cost]
  omega

theorem kiShcr_exactX_and_tB_both {S : Setup} {b : QueryBudget} {w n nQ : ℕ}
    (h : KiShcrWidthHyps S b w n) (hnQ : nQ ≤ 2 ^ 20) {s : KiSt.denote}
    (hsR : BShpOK L_ki KiSt stShpRaw s) {t : KeyIndQuery S} (kk : Fin 2)
    (hkind : (keyIndGame S).kind t = kk.val) (hq : ((keyIndGame S).encQ t).length ≤ nQ) :
    let hw0 := kiShcr_hw0 h.hw64
    let Rd := kiShcrRd S b hw0
    let ρ : Env [KiSt, KiQ S] := .cons s (.cons (kiQArg S t) .nil)
    (kiEX hw0 Rd.handlePre ρ ≤ (canonKeyIndHeadlineFuels S b n).shcrXP ∧
      35 * costAtS Rd.handlePre ρ + kiEX hw0 Rd.handlePre ρ ≤ kiShcrBodyTB S b kk) ∧
    (kiEX hw0 Rd.handlePost ρ ≤ (canonKeyIndHeadlineFuels S b n).shcrXO ∧
      35 * costAtS Rd.handlePost ρ + kiEX hw0 Rd.handlePost ρ ≤ kiShcrBodyTB S b kk) := by
  let hw0 := kiShcr_hw0 h.hw64
  let ρ : Env [KiSt, KiQ S] := .cons s (.cons (kiQArg S t) .nil)
  let N := (canonKeyIndSplitNums S b).shcr
  have hGen := fun {R : KiTy} (c0 : KiC [KiSt, KiQ S] R) {c} (heq : c = kiLift hw0 c0) hops
      (hdx0 : rawDX w c0 ρ ≤ if (keyIndGame S).kind t = 0 then polyPre.eval (kiAuthF S b) 0 L_ki + 25000 else polyRo.eval (kiAuthF S b) 0 L_ki)
      (hc0 : _root_.SignalPqxdh.Security.keyIndQueryKind t = 0 → 35 * costAtS c ρ ≤ 1925 * N.cOn)
      (hc1 : _root_.SignalPqxdh.Security.keyIndQueryKind t = 1 → 35 * costAtS c ρ ≤ 1925 * N.cOff) =>
    show kiEX hw0 c ρ ≤ 4000000000 * (b.q_total + 1) + 150 * (n + 1) ∧ 35 * costAtS c ρ + kiEX hw0 c ρ ≤ kiShcrBodyTB S b kk by
      have h1 := ki_exactX_le_rawDynX h.hw64 hw0 (canonAuthPrimC tightWidths (pqPrimToAuthC c0)) hops ρ
      dsimp only [kiLift] at heq
      rw [← heq, ← canonX_eq_canonAuthPrimC] at h1
      have hdx := h1.trans hdx0
      have := h.bits_roCap_le_165
      have : (keyIndCoreFuels S b).M_on ≤ b.q_total := Nat.min_le_right _ _
      have : (keyIndCoreFuels S b).M_on = keyIndKindCounts b 0 := rfl
      have := cOff_ge_roCap S b s
      dsimp only [N, kiEX, ρ, kiQArg, _root_.ReductionDsl.pqKeyIndCodec] at hdx hc0 hc1 ⊢
      rcases (by omega : kk = 0 ∨ kk = 1) with rfl | rfl <;> (
        simp only [hkind, kiShcrBodyTB, Fin.val_zero, Fin.val_one, Nat.one_ne_zero, ↓reduceIte] at hdx ⊢
        dsimp only [polyPre, polyRo, Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval.FuelPoly.eval, Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval.FuelPoly.zero, kiAuthF, L_ki, avlHeightCap] at hdx
        first | have := hc0 (Fin.ext hkind) | have := hc1 (Fin.ext hkind)
        omega)
  have hc := canonKiShcrHR2_costAtS_le S b w hw0 s t
  have hP := kiShcr_phase_handle_both h hw0 hnQ le_rfl (nBase_top S b) s hq
  exact ⟨hGen _ (canonKiShcrHR2_pre_eq S b hw0) (shcr_canon_opsB S b).1 (hP.2.1 hsR).1 (fun hk => (hc.1 hk).1) (fun hk => (hc.2 hk).1),
    hGen _ (canonKiShcrHR2_post_eq S b hw0) (shcr_canon_opsB S b).2.2.1 (hP.1.1 hsR).1 (fun hk => (hc.1 hk).2) (fun hk => (hc.2 hk).2)⟩

private abbrev LegC := Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrimIface
private abbrev legQW (g : _root_.SignalPqxdh.LegacyCosted.pqPrimIface.Tag) : ℕ :=
  if SignalPqxdh.AtomicLift.keyIndUnsupportedPrimW g == 0 then 1 else 0

private theorem qU_mapComp {Γ t} (c : LegC Γ t) : qU (mapComp tlPrimKeyInd c) = c.queries legQW (fun _ => 0) := by
  induction c with
  | sample s _ => cases s <;> rfl
  | query g _ => cases g <;> rfl
  | _ => simp [mapComp, qU, ReductionDsl.Comp.queries, *]

private theorem queries_reSamp_eq {w : ℕ} (hw0 : 0 < w) {Γ : KiCtx} {t : KiTy}
    {lhs : Comp pqAtomicOps (kiPrJ w hw0) Γ t} {rhs : KiC Γ t} (heq : lhs = kiLift hw0 rhs) : qU lhs = qU rhs := by
  have hr : ∀ {Γ' t'} (c : KiCA Γ' t'), qU (reSampC (pqBaseSampFn w hw0) c) = qU c := fun c => by
    induction c <;> simp [qU, reSampC, ReductionDsl.Comp.queries, *]
  have hp : ∀ {Γ' t'} (c : KiC Γ' t'), qU (pqPrimToAuthC c) = qU c := fun c => by
    induction c <;> simp [qU, pqPrimToAuthC, ReductionDsl.Comp.queries, *]
  rw [heq, hr]
  exact (canonAuthPrimC_queries tightWidths (fun _ => rfl) (pqPrimToAuthC rhs)).trans (hp rhs)

private theorem queries_roShadow_zero (K : ℕ) {Γ : KiCtx}
    (roL : KiE Γ roListAtomicTy) (tbl : KiE Γ roAvlTy) (sec : KiE Γ (PB 192)) :
    (roShadowQueryC tlPrimKeyInd K roL tbl sec).queries (fun _ => 1) (fun _ => 0) = 0 := by
  rw [roShadow_eq_bind_closed K roL tbl sec]
  change _ + (compRename _ _).queries (fun _ => 1) (fun _ => 0) = 0
  rw [qU_rename]
  rfl

private noncomputable def qCapLe (M : ℕ) : ∀ {Γ t}, LegC Γ t → ℕ × ℕ × Prop
  | _, _, .ret _ | _, _, .sample _ _ => (0, 0, True)
  | _, _, .query g _ => (legQW g, 0, True)
  | _, _, .bind a b =>
      let (a1, a2, ap) := qCapLe M a
      let (b1, b2, bp) := qCapLe M b
      (a1 + b1, a2 + b2, ap ∧ bp)
  | _, _, .ite _ a b | _, _, .caseOpt _ a b | _, _, .caseSum _ a b =>
      let (a1, a2, ap) := qCapLe M a
      let (b1, b2, bp) := qCapLe M b
      (max a1 b1, max a2 b2, ap ∧ bp)
  | _, _, .iter K _ b | _, _, .findM K _ b | _, _, .anyM K _ b
  | _, _, .mapM K _ b | _, _, .consumeFirstM K _ b _ | _, _, .foldM K _ _ b =>
      match qCapLe M b with
      | (0, 0, bp) => (0, 0, bp)
      | (b1, b2, bp) => (0, b1, K ≤ M ∧ b2 = 0 ∧ bp)

private theorem qCapLe_sound (M : ℕ) {Γ t} (c : LegC Γ t) (h : (qCapLe M c).2.2) :
    c.queries legQW (fun _ => 0) ≤ (qCapLe M c).1 + (qCapLe M c).2.1 * M := by
  induction c with
  | ret _ | sample _ _ => exact Nat.zero_le _
  | query _ _ => exact Nat.le_add_right _ _
  | bind a b iha ihb =>
    rcases ha : qCapLe M a with ⟨_, _, _⟩; rcases hb : qCapLe M b with ⟨_, _, _⟩
    simp only [qCapLe, ha, hb, ReductionDsl.Comp.queries, Nat.add_mul] at h iha ihb ⊢
    have := Nat.add_le_add (iha h.1) (ihb h.2); omega
  | ite _ a b iha ihb | caseOpt _ a b iha ihb | caseSum _ a b iha ihb =>
    rcases ha : qCapLe M a with ⟨a1, a2, _⟩; rcases hb : qCapLe M b with ⟨b1, b2, _⟩
    simp only [qCapLe, ha, hb, ReductionDsl.Comp.queries] at h iha ihb ⊢
    have := Nat.mul_le_mul_right M (Nat.le_max_left a2 b2)
    have := Nat.mul_le_mul_right M (Nat.le_max_right a2 b2)
    have := iha h.1; have := ihb h.2; omega
  | iter _ _ b ih | findM _ _ b ih | anyM _ _ b ih
  | mapM _ _ b ih | consumeFirstM _ _ b _ ih | foldM _ _ _ b ih =>
    rcases hb : qCapLe M b with ⟨b1, b2, _⟩
    simp only [qCapLe, hb, ReductionDsl.Comp.queries] at h ih ⊢
    match b1, b2, h with
    | 0, 0, h => rw [show b.queries legQW (fun _ => 0) = 0 by have := ih h; omega, Nat.mul_zero]; exact Nat.zero_le _
    | 0, _ + 1, h | _ + 1, _ + 1, h => exact (Nat.succ_ne_zero _ h.2.1).elim
    | b1 + 1, 0, h =>
      have := ih h.2.2
      have hm := Nat.mul_le_mul h.1 (by omega : b.queries legQW (fun _ => 0) ≤ b1 + 1)
      show _ ≤ 0 + (b1 + 1) * M
      rw [Nat.zero_add, Nat.mul_comm (b1 + 1) M]
      exact hm

private theorem qU_of_qCapLe (N0 A K : ℕ) {Γ t} (c : LegC Γ t)
    (hP : (qCapLe N0 c).2.2) (hA : Nat.ble (qCapLe N0 c).1 A = true := by rfl)
    (hK : Nat.ble (qCapLe N0 c).2.1 K = true := by rfl) :
    qU (mapComp tlPrimKeyInd c) ≤ K * N0 + A := by
  rw [qU_mapComp]; have := qCapLe_sound N0 c hP; have := Nat.le_of_ble_eq_true hA
  have := Nat.mul_le_mul_right N0 (Nat.le_of_ble_eq_true hK); omega

local macro "qCapClose" : tactic =>
  `(tactic| repeat (first | exact trivial | exact rfl | exact le_rfl | exact Nat.min_le_left _ _ | constructor))

private theorem qU_subarms_le (S : Setup) (M : ℕ) (opk : Bool) :
    let m := fun {Γ t} (c : LegC Γ t) => qU (mapComp tlPrimKeyInd c)
    m (shcrInitiatePreRoCH S M opk) ≤ 8 * min M S.N_dh + 500 ∧
    m (shcrInitiatePostRoCH S M) ≤ 12 * M + 500 ∧
    qU (tryPauseC S M opk) ≤ 100 * min M S.N_dh + 500 ∧
    m (shcrAcceptPreRoCH S M opk) ≤ 8 * M + 500 ∧
    m (shcrAcceptPostRoCH S M opk) ≤ 8 * M + 500 ∧
    m shcrResumePreRoC ≤ 0 * M + 500 ∧
    m (shcrResumePostRoCH S M) ≤ 16 * M + 500 ∧
    m (shcrExtractLeg M) ≤ 16 * M + 500 := by
  cases opk <;>
    refine ⟨qU_of_qCapLe _ 500 8 _ ?_, qU_of_qCapLe _ 500 12 _ ?_, qU_of_qCapLe _ 500 100 _ ?_,
      qU_of_qCapLe _ 500 8 _ ?_, qU_of_qCapLe _ 500 8 _ ?_, qU_of_qCapLe _ 500 0 _ ?_,
      qU_of_qCapLe _ 500 16 _ ?_, qU_of_qCapLe _ 500 16 _ ?_⟩ <;>
    qCapClose

attribute [local irreducible] roShadowQueryC shcrInitiatePreRoCH shcrInitiatePostRoCH
  shcrAcceptPreRoCH shcrAcceptPostRoCH shcrResumePreRoC shcrResumePostRoCH

private theorem qKind0_le_qFix (S : Setup) (b : QueryBudget) :
    pqCanonQKind S b b.q_ro 0 ≤ pqCanonQFix S b b.q_ro := by
  unfold pqCanonQFix pqCanonQKind stepCostBudgetRAM stepCostBudgetSplitRAM; dsimp only [Matrix.cons_val_zero]
  set mOn := min b.q_on b.q_total; set mOff := min b.q_ro b.q_total
  have hOn : mOn ≤ b.q_total := Nat.min_le_right _ _
  have hq : ∀ x, 24 * x + 2500 ≤ (2 ^ 16 + 64 * ((SignalPqxdh.authMaxWireLen : ℕ) - 32)) * (x + 1) * (x + 1) := fun x =>
    Nat.mul_assoc .. ▸ (show 24 * x + 2500 ≤ 587776 * ((x + 1) * (x + 1)) by nlinarith).trans
      (Nat.mul_le_mul_right _ (by decide : 587776 ≤ _))
  have := hq b.q_total; have := hq mOn
  have := Nat.mul_le_mul (show 128 ≤ 2 ^ 15 * (b.q_total + 1) by omega)
    (Nat.add_le_add (le_min ((Nat.min_le_left mOn S.N_dh).trans hOn) (Nat.min_le_right mOn S.N_dh))
      (le_min ((Nat.min_le_left mOn S.N_sess_tot).trans hOn) (Nat.min_le_right mOn S.N_sess_tot)))
  have := Nat.mul_le_mul (show 128 ≤ 2 ^ 15 * (mOn + 1) by omega) (le_refl (min mOn S.N_dh + min mOn S.N_sess_tot))
  have : 8 * mOff ≤ 2 ^ 13 * (mOff + mOn) * ((Nat.log 2 (mOff + 2 * mOn + 1) + 1) + 4) := by nlinarith
  refine le_min ?_ ?_ <;> omega

private theorem qU_init_acc (S : Setup) (b : QueryBudget) (N_s N_o : ℕ) (opk : Bool) :
    let f := keyIndCoreFuels S b; let q0 := pqCanonQKind S b b.q_ro 0
    qU (shcrInitArmPostKH S f.M_on f.roCap N_s opk) ≤ q0 ∧
    qU (shcrInitArmPreKH S f.M_on f.roCap N_s opk) ≤ q0 ∧
    qU (shcrAccArmPostKH S f.M_on f.roCap N_o opk) ≤ q0 := by
  let f := keyIndCoreFuels S b; have hsub := qU_subarms_le S f.M_on opk
  have htp := hsub.2.2.1; dsimp only [tryPauseC, tryPauseBody] at htp
  have hp : qU (shcrInitArmPostKH S f.M_on f.roCap N_s opk) ≤ 12 * f.M_on + 8 * min f.M_on S.N_dh + 1000 := by
    unfold shcrInitArmPostKH runAt2 runAt4
    simp only [qU, ReductionDsl.Comp.queries, qU_rename, queries_roShadow_zero, Nat.zero_add, Nat.add_zero] at hsub ⊢; omega
  have hpr : qU (shcrInitArmPreKH S f.M_on f.roCap N_s opk) ≤ 12 * f.M_on + 108 * min f.M_on S.N_dh + 1500 := by
    unfold shcrInitArmPreKH runAt2
    simp only [qU, ReductionDsl.Comp.queries, qU_rename, Nat.zero_add, Nat.add_zero, Nat.max_zero] at htp hp ⊢; omega
  have ha : qU (shcrAccArmPostKH S f.M_on f.roCap N_o opk) ≤ 16 * f.M_on + 1000 := by
    unfold shcrAccArmPostKH runAt2 runAt5
    simp only [qU, ReductionDsl.Comp.queries, qU_rename, queries_roShadow_zero, Nat.zero_add, Nat.add_zero] at hsub ⊢; omega
  dsimp only [f, pqCanonQKind, keyIndCoreFuels, Matrix.cons_val_zero] at hp hpr ha ⊢
  exact ⟨by omega, by omega, by omega⟩

private theorem roArmK_qU (S : Setup) (K : ℕ) : qU (shcrRoArmK S K) = 0 := by
  unfold shcrRoArmK runAt3; simp only [qU, ReductionDsl.Comp.queries, qU_rename, queries_roShadow_zero]; rfl

private theorem qU_wrapPreInl {S : Setup} {A : KiTy} (c : KiC [A, KiSt, KiQ S] (.prod (KiR S) KiSt)) :
    qU (wrapPreInl c) = qU c := by simp [wrapPreInl, qU, ReductionDsl.Comp.queries]

private theorem qU_liftLeg {S : Setup} {A : KiTy} {P}
    (payE : KiE [A, KiSt, KiQ S] (SignalPqxdh.AtomicLift.embedTy P))
    (leg : LegC [KiShcrSt, P] _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.SCS) :
    qU (shcrLiftLegArmK S payE leg) = qU (mapComp tlPrimKeyInd leg) := by
  unfold shcrLiftLegArmK runAt2; simp only [qU, ReductionDsl.Comp.queries, qU_rename, Nat.zero_add, Nat.add_zero]

private theorem kiLift_compRename {w : ℕ} (hw0 : 0 < w) {Δ₁ Δ₂ : KiCtx} {t : KiTy}
    (ξ : ∀ {a}, Var Δ₁ a → Var Δ₂ a) (c : KiC Δ₁ t) : kiLift hw0 (compRename ξ c) = compRename ξ (kiLift hw0 c) := by
  dsimp only [kiLift]
  rw [pqPrimToAuthC_compRename, ← canonX_eq_canonAuthPrimC, canonX_compRename, canonX_eq_canonAuthPrimC, reSampC_compRename_gen]

private theorem compQFit_of_queries_zero {S₁ : _root_.ReductionDsl.Sig} {O₁ : _root_.ReductionDsl.Ops S₁}
    {ι₁ : Type} {T₁ : OracleSpec ι₁} {I₁ : Iface S₁ T₁}
    (A : AnsPred I₁) (Q : ∀ g : I₁.Tag, (I₁.dom g).denote → Prop)
    {Γ : List (_root_.ReductionDsl.Ty S₁)} {t : _root_.ReductionDsl.Ty S₁} (cm : Comp O₁ I₁ Γ t) (ρ : Env Γ)
    (hq : cm.queries (fun _ => 1) (fun _ => 0) = 0) : compQFit A Q cm ρ := by
  induction cm with
  | ret _ | sample _ _ => trivial
  | query _ _ => simp [ReductionDsl.Comp.queries] at hq
  | bind _ _ i1 i2 =>
    simp only [ReductionDsl.Comp.queries, Nat.add_eq_zero_iff] at hq
    exact ⟨i1 ρ hq.1, fun x _ => i2 (.cons x ρ) hq.2⟩
  | ite e _ _ i1 i2 =>
    simp only [ReductionDsl.Comp.queries, Nat.max_eq_zero_iff] at hq; dsimp only [compQFit]
    split_ifs <;> [exact i1 ρ hq.1; exact i2 ρ hq.2]
  | caseOpt e _ _ i1 i2 | caseSum e _ _ i1 i2 =>
    simp only [ReductionDsl.Comp.queries, Nat.max_eq_zero_iff] at hq; dsimp only [compQFit]
    cases e.eval ρ <;> [exact i1 _ hq.1; exact i2 _ hq.2]
  | iter _ _ _ ih =>
    simp only [ReductionDsl.Comp.queries, Nat.mul_eq_zero] at hq
    intro _ _ _ _; rcases hq with rfl | hb <;> [omega; exact ih _ hb]
  | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih | consumeFirstM _ _ _ _ ih =>
    simp only [ReductionDsl.Comp.queries, Nat.mul_eq_zero] at hq
    intro _ hx; rcases hq with rfl | hp <;> [simp at hx; exact ih _ hp]
  | foldM _ _ _ _ ih =>
    simp only [ReductionDsl.Comp.queries, Nat.mul_eq_zero] at hq
    intro _ _ _ _ _ _; rcases hq with rfl | hf <;> [omega; exact ih _ hf]

private theorem guardedQueriesWithin_of_queries_zero {S₁ : _root_.ReductionDsl.Sig}
    {O₁ : _root_.ReductionDsl.Ops S₁} {ι₁ : Type} {T₁ : OracleSpec ι₁} {I₁ : Iface S₁ T₁}
    (A : AnsPred I₁) (Q : ∀ g : I₁.Tag, (I₁.dom g).denote → Prop) (Q_cap : ℕ)
    {Γ : List (_root_.ReductionDsl.Ty S₁)} {t : _root_.ReductionDsl.Ty S₁} (cm : Comp O₁ I₁ Γ t) (ρ : Env Γ)
    (hz : cm.queries (fun _ => 1) (fun _ => 0) = 0) :
    GuardedQueriesWithin I₁ A Q (fun _ => 1) Q_cap (wireEval cm ρ) :=
  Computational.Proofs.WordRAM.Compile.CompileSim.GuardedQueriesWithin.mono (wireEval_queriesWithin A Q (fun _ => 1) (fun _ => 0) cm ρ
    (compQFit_of_queries_zero A Q cm ρ hz)) (by omega)

attribute [local irreducible] GuardedQueriesWithin wrapPreInl shcrInitArmPreKH shcrInitArmPostKH
  shcrAccArmPostKH shcrLiftLegArmK shcrRoArmK shcr1KeyKindHandlePreCH shcr1KeyKindHandlePostCH

attribute [local irreducible] shcrInitPrin1KeyLeg shcrCorruptLeg shcrActiveGenSpkLeg shcrGenOpkLeg
  shcrTestLeg shcrRevDhLeg shcrRevSessLeg shcrRegKeyLeg shcrRevSpkLeg in
private theorem wireEval_roQuery_both (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w) (s : KiSt.denote) (sec : Bytes) :
    let q := kiQArg S (.roQuery sec)
    wireEval (kiLift hw0 (shcr1KeyKindHandlePreCH S b)) (.cons s (.cons q .nil)) =
      wireEval (kiLift hw0 (wrapPreInl (shcrRoArmK S (keyIndCoreFuels S b).roCap))) (.cons sec (.cons s (.cons q .nil))) ∧
    wireEval (kiLift hw0 (shcr1KeyKindHandlePostCH S b)) (.cons s (.cons q .nil)) =
      wireEval (kiLift hw0 (shcrRoArmK S (keyIndCoreFuels S b).roCap)) (.cons sec (.cons s (.cons q .nil))) := by
  intro q
  have hS : ∀ {R : KiTy} (tgt : OracleComp _ R.denote),
      DispatchSteps (fun {Γ} (c : KiC Γ R) (ρ : Env Γ) => wireEval (kiLift hw0 c) ρ = tgt) := fun _ => by
    refine ⟨fun _ _ _ _ _ he h => ?_, fun _ _ _ _ _ he h => ?_, fun c a b' ρ h => by
      dsimp only at h ⊢
      rw [kiLift_compRename hw0 wkRen1 c, wireEval_rename _ wkRen1 (.cons a ρ) (.cons a (.cons b' ρ)) (fun | .zero | .succ _ => rfl)]
      exact h⟩
    all_goals simpa only [kiLift, pqPrimToAuthC, canonAuthPrimC, mapQueryComp, reSampC, wireEval, ReductionDsl.Expr.eval, he] using h
  rw [shcr1KeyKindHandlePreCH_dispatch_eq S b, shcr1KeyKindHandlePostCH_dispatch_eq S b]
  exact ⟨dispatchKeyIndQ_elim _ (hS _) s (.roQuery sec) rfl, dispatchKeyIndQ_elim _ (hS _) s (.roQuery sec) rfl⟩

theorem kiShcr_queries_core (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w)
    (A : AnsPred (kiPrJ w hw0)) (Q_dom : ∀ g : AuthPTag, (pqAuthPrimIface.dom g).denote → Prop) :
    let Rd := kiShcrRd S b hw0
    qU Rd.init ≤ pqCanonQFix S b b.q_ro ∧ qU Rd.chDone ≤ pqCanonQFix S b b.q_ro ∧
    qU Rd.finish ≤ pqCanonQFix S b b.q_ro ∧ qU Rd.resume ≤ pqCanonQFix S b b.q_ro ∧
    qU Rd.handlePre ≤ pqCanonQKind S b b.q_ro 0 ∧ qU Rd.handlePost ≤ pqCanonQKind S b b.q_ro 0 ∧
    (∀ (s : KiSt.denote) (t : KeyIndQuery S), (keyIndGame S).kind t = 1 →
      GuardedQueriesWithin (kiPrJ w hw0) A Q_dom (fun _ => 1) (pqCanonQKind S b b.q_ro 1)
        (wireEval Rd.handlePre (.cons s (.cons (kiQArg S t) .nil))) ∧
      GuardedQueriesWithin (kiPrJ w hw0) A Q_dom (fun _ => 1) (pqCanonQKind S b b.q_ro 1)
        (wireEval Rd.handlePost (.cons s (.cons (kiQArg S t) .nil)))) := by
  let M := (keyIndCoreFuels S b).M_on
  let QK := pqCanonQKind S b b.q_ro
  have hQ0 : 16 * M + 2500 ≤ QK 0 := by
    dsimp only [M, QK, pqCanonQKind, keyIndCoreFuels, Matrix.cons_val_zero]
    omega
  have hCl3 := fun {t₀ t₁ out} {lhs : Comp pqAtomicOps (kiPrJ w hw0) [t₀, t₁, .prod (PB 32) (PB 1568)] out} {rhs}
      (heq : lhs = kiLift hw0 (clampPhase3 rhs)) (hQ : qU rhs ≤ 16 * M + 2500) =>
    show qU lhs ≤ pqCanonQFix S b b.q_ro by
      rw [queries_reSamp_eq hw0 heq]
      simp only [qU, clampPhase3, show needsClamp (.prod (PB 32) (PB 1568)) = true from rfl, ↓reduceIte,
        ReductionDsl.Comp.queries, qU_rename, Nat.zero_add]
      exact hQ.trans (hQ0.trans (qKind0_le_qFix S b))
  have hLeg := fun {P t} (leg : LegC [KiShcrSt, P] t) hP hA hK =>
    (qU_of_qCapLe M 500 16 leg hP hA hK).trans (by omega : 16 * M + 500 ≤ QK 0)
  obtain ⟨_, _, _, _, _, hPreR, hPostR, hExt⟩ := qU_subarms_le S M false
  have hT := qU_init_acc S b S.N_send_opk S.N_opk true
  have hF := qU_init_acc S b S.N_send_no_opk S.N_no_opk false
  have hBoth : qU (shcr1KeyKindHandlePreCH S b) ≤ QK 0 ∧ qU (shcr1KeyKindHandlePostCH S b) ≤ QK 0 := by
    rw [shcr1KeyKindHandlePreCH_dispatch_eq S b, shcr1KeyKindHandlePostCH_dispatch_eq S b]
    unfold kiDispatch dispatchKeyIndQ
    simp only [qU, id_eq, ReductionDsl.Comp.queries, qU_rename, qU_wrapPreInl, qU_liftLeg, roArmK_qU,
      max_le_iff, Nat.zero_le, true_and] at hT hF ⊢
    refine ⟨⟨?_, ?_, ?_, ?_, hT.2.1, hF.2.1, hT.2.2, hF.2.2, ?_, ?_, ?_, ?_, ?_⟩,
      ⟨?_, ?_, ?_, ?_, hT.1, hF.1, hT.2.2, hF.2.2, ?_, ?_, ?_, ?_, ?_⟩⟩ <;>
      exact hLeg _ (by qCapClose) rfl rfl
  refine ⟨by
      rw [queries_reSamp_eq hw0 (canonKiShcrHR2_init_eq S b hw0)]
      simp only [qU, clampPhase1, show needsClamp (.prod (PB 1568) (PB 3168)) = true from rfl, ↓reduceIte,
        ReductionDsl.Comp.queries, shcr1KeyKindInitC, shcr1KeyKindBaseInit]
      split_ifs <;> exact Nat.zero_le _,
    ((queries_reSamp_eq hw0 (canonKiShcrHR2_cd_eq S b hw0)).trans rfl).le.trans (Nat.zero_le _),
    hCl3 (canonKiShcrHR2_fin_eq S b hw0) (by
      change qU (shcrKindFinishC M) ≤ _
      unfold shcrKindFinishC runAt3
      simp only [qU, ReductionDsl.Comp.queries, qU_rename, Nat.zero_add] at hExt ⊢
      omega),
    hCl3 (canonKiShcrHR2_res_eq S b hw0) (by
      change qU (shcrKindResumeCH S M (keyIndCoreFuels S b).roCap) ≤ _
      unfold shcrKindResumeCH runAt3 runAt6
      simp only [qU, ReductionDsl.Comp.queries, qU_rename, queries_roShadow_zero, Nat.zero_add, Nat.add_zero] at hPreR hPostR ⊢
      omega),
    (queries_reSamp_eq hw0 (canonKiShcrHR2_pre_eq S b hw0)).trans_le hBoth.1,
    (queries_reSamp_eq hw0 (canonKiShcrHR2_post_eq S b hw0)).trans_le hBoth.2,
    fun s t hk => by
      dsimp only [keyIndGame, SignalPqxdh.Security.keyIndQueryKind] at hk
      cases t with
      | roQuery sec =>
        obtain ⟨hE1, hE2⟩ := wireEval_roQuery_both S b hw0 s sec
        let ro := shcrRoArmK S (keyIndCoreFuels S b).roCap
        rw [canonKiShcrHR2_pre_eq S b hw0, canonKiShcrHR2_post_eq S b hw0]
        exact ⟨hE1.symm ▸ guardedQueriesWithin_of_queries_zero A Q_dom _ _ _
            ((queries_reSamp_eq hw0 (rhs := wrapPreInl ro) rfl).trans ((qU_wrapPreInl ro).trans (roArmK_qU S _))),
          hE2.symm ▸ guardedQueriesWithin_of_queries_zero A Q_dom _ _ _
            ((queries_reSamp_eq hw0 (rhs := ro) rfl).trans (roArmK_qU S _))⟩
      | _ => cases hk⟩

end Computational.Proofs.WordRAM.Form1.Pqxdh.KiV2ShcrDX
