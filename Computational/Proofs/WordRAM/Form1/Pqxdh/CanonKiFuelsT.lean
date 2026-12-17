/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiResT  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonFuels  -- proof-setup: allow-public-import

/-!
# Truncating `KeyInd` Static Fuel Closure & `KeyIndCanonExecHypsT` (`CanonKiFuelsT`)
-/

public section

set_option autoImplicit false

open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH (fgKeyInd1KeyGapDhKindAtomicProgH
  sigKeyInd1KeyKindAtomicProgH)
open Computational.Proofs.WordRAM.Compile.CompileSimOn (RedQueriesIn)
open Computational.Proofs.WordRAM.Compile.ReSamp (cost_reSampC reSampR)
open Computational.Proofs.WordRAM.Form1.PqTagCapSig (gdhH_totalCost_le_RAM
  sigH_totalCost_le_RAM)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (AuthSigDdhTagInRange mapQueryRed
  tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonCompInst (gdhKH_toAuth_inRange
  sigKH_toAuth_inRange)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiCompInst (CanonKeyIndKernelSimHT)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiResT (KeyIndCanonPhaseHypsT
  canonKiTGdhNatRCG canonKiTSigNatRCG keyIndPqMFRedsT keyIndPqMFRedsTOf
  keyIndPqMFRedsT_of_ge64)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTrunc (canonKiTruncC
  canonKiTruncC_cost_le canonKiTruncR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampIn1 clampPhase1
  clampTypeCost cost_clampPhase1_le pqSigDdhToAuthR_clampIn1 redQueriesIn_clampIn1)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonFuels (ArmSplit1OK ArmSplitNums
  CanonArm1ExecOK CanonArm2ExecOK KeyIndSplitNums KeyIndSplitOK canonKeyIndNatFuels
  gdhKH_handleCost_le_RAM keyIndNIO_ge_n ki_shcr_fuels_ok natRC_all_fuels_ok
  sigKH_handleCost_le_RAM stepCostBudgetRAM_floor)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonRes (KeyIndBudgetClamped clampBudget
  pqCanonTSplit pqCanonTUnif)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (keyIndAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (GdhInHonest ShcrIn₁Honest
  ShcrIn₂Honest SigDdhAnsHonest SigInHonest UnboundedSide gdhChalPreds keyIndNIO
  pqChalAnsBudget sigChalPreds)
open Computational.Proofs.WordRAM.Form1.Pqxdh.WireIso (pqSigDdhToAuthR)
open MainSecurity.RAMBound (AllGameQueriesFit RAMKindBudget)
open Matrix (vecCons vecEmpty)
open ReductionDsl (CostedReduction GameCodec Iface Ops Sig pqAtomicOps pqAtomicSig
  pqSigAndDdhIface)
open SignalPqxdh (BoundedAdv KeyIndAdversary QueryBudget Setup keyIndSpec)
open SignalPqxdh.Security (gdhPrimQueryBudget gdhQueryBudget keyIndKindCounts
  primQueryBudget stepCostBudgetRAM stepCostBudgetSplitRAM)
open SignalPqxdh.Security.RAM (gdhWire keyIndGame ramWireMin shcrWire sigWire)

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiFuelsT

open OracleSpec
open _root_.MainSecurity (AllGameQueriesFit RAMKindBudget)
open _root_.ReductionDsl (CostedReduction GameCodec Iface Ops Sig Ty pqAtomicOps pqAtomicSig
  pqSigAndDdhIface)
open _root_.SignalPqxdh (BoundedAdv KeyIndAdversary QueryBudget Setup gdhPrimQueryBudget
  gdhQueryBudget keyIndSpec primQueryBudget)
open _root_.SignalPqxdh.Security (keyIndKindCounts stepCostBudgetRAM stepCostBudgetSplitRAM)
open _root_.SignalPqxdh.Security.RAM (gdhWire keyIndGame ramWireMin shcrWire sigWire)
open SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH
  (fgKeyInd1KeyGapDhKindAtomicProgH sigKeyInd1KeyKindAtomicProgH)
open Form1.Pqxdh.Link (pqBaseSampFn)

private theorem totalCost1_sum_le {Sg : Sig} {O : Ops Sg} {ι : Type} {T : OracleSpec ι}
    {I : Iface Sg T} {κ : Type} {G : OracleSpec κ} {Cd : GameCodec Sg G} {rIn aIn aOut out}
    (R : CostedReduction O I G Cd rIn aIn aOut out) (q : ℕ) :
    R.init.cost + q * R.handle.cost + R.finish.cost ≤ R.totalCost q := by
  unfold ReductionDsl.CostedReduction.totalCost
  have := Nat.mul_le_mul_left q
    (le_trans (Nat.le_add_right R.handle.cost Cd.codecCost) (Nat.le_max_right I.uCost _))
  omega

private theorem ki_arm_cost_triples {S : Setup} {b : QueryBudget} {w : ℕ} (hw0 : 0 < w)
    {rIn out} {Cd : GameCodec pqAtomicSig (keyIndSpec S)}
    (P0 : CostedReduction pqAtomicOps pqSigAndDdhIface (keyIndSpec S) Cd rIn .unit .bool out)
    (hT : RedQueriesIn (AuthSigDdhTagInRange tightWidths) (pqSigDdhToAuthR P0))
    (hClampC : clampTypeCost rIn + 4 ≤ 200) (hHdl0 : P0.handle.cost ≤ stepCostBudgetRAM S b)
    (hTot0 : P0.totalCost b.q_total ≤ stepCostBudgetRAM S b)
    (N : ArmSplitNums) (hSp : ArmSplit1OK P0 (keyIndKindCounts b) (stepCostBudgetSplitRAM S b b.q_ro) N) :
    let R := reSampR (pqBaseSampFn w hw0) (canonKiTruncR tightWidths (pqSigDdhToAuthR (clampIn1 P0)))
    35 * R.handle.cost ≤ 12000 * stepCostBudgetRAM S b ∧
    35 * (R.init.cost + b.q_total * R.handle.cost + R.finish.cost) ≤ 12000 * stepCostBudgetRAM S b ∧
    35 * (R.init.cost + R.finish.cost) ≤ 8120 * N.cFix + 200000000 := by
  have := stepCostBudgetRAM_floor S b
  have := totalCost1_sum_le P0 b.q_total
  have := hSp.fix_le
  have hClamp : (clampPhase1 P0.init).cost ≤ P0.init.cost + 200 :=
    (cost_clampPhase1_le _).trans (Nat.add_le_add_left hClampC _)
  have hTc : RedQueriesIn (AuthSigDdhTagInRange tightWidths) (pqSigDdhToAuthR (clampIn1 P0)) :=
    (pqSigDdhToAuthR_clampIn1 P0).symm ▸ redQueriesIn_clampIn1 _ _ hT
  have hi := canonKiTruncC_cost_le _ hTc.init
  have hh := canonKiTruncC_cost_le _ hT.handle
  have hf := canonKiTruncC_cost_le _ hT.finish
  have hm := Nat.mul_le_mul_left b.q_total hh
  rw [Nat.mul_left_comm] at hm
  dsimp only [reSampR, canonKiTruncR, mapQueryRed, canonKiTruncC, pqSigDdhToAuthR, clampIn1] at hi hh hf hm ⊢
  rw [cost_reSampC, cost_reSampC, cost_reSampC]
  exact ⟨le_trans (Nat.mul_le_mul_left 35 (le_trans hh (Nat.mul_le_mul_left 58 hHdl0))) (by omega),
    by omega, by omega⟩

attribute [local irreducible] sigKeyInd1KeyKindAtomicProgH fgKeyInd1KeyGapDhKindAtomicProgH

section Fuels

variable (S : Setup) (b : QueryBudget) {w n : ℕ} (hs : UnboundedSide S b w n) (N : KeyIndSplitNums)

theorem ki_sig_fuels_okT (hSp : ArmSplit1OK (sigKeyInd1KeyKindAtomicProgH S b)
      (keyIndKindCounts b) (stepCostBudgetSplitRAM S b b.q_ro) N.sig) :
    let R := (keyIndPqMFRedsTOf S b hs.1.1 n (canonKeyIndNatFuels b n N)).sig
    R.tStep ≤ pqCanonTUnif S b (keyIndNIO n) ∧
    R.tInit + b.q_total * R.tStep + R.tFin ≤ pqCanonTUnif S b (keyIndNIO n) ∧
    RAMKindBudget R w n 2 (keyIndKindCounts b) (pqCanonTSplit S b b.q_ro (keyIndNIO n)) := by
  obtain ⟨hHdl, hTot, hFix⟩ := ki_arm_cost_triples (w := w) (by have := hs.1.1; omega)
    (sigKeyInd1KeyKindAtomicProgH S b) (sigKH_toAuth_inRange S b) (by decide)
    (sigKH_handleCost_le_RAM S b) (sigH_totalCost_le_RAM S b) N.sig hSp
  dsimp only [keyIndPqMFRedsTOf, canonKiTSigNatRCG, canonKeyIndNatFuels]
  exact natRC_all_fuels_ok S b hs.1.1 (le_trans (by unfold ramWireMin; decide) hs.2.1)
    (keyIndNIO_ge_n n) (keyIndKindCounts b) rfl rfl (Nat.min_le_right _ _) (Nat.min_le_right _ _)
    (by decide) (by decide) (by decide) (by decide) (Nat.le_add_right _ _)
    N.sig hHdl hTot hFix hSp.split_le

theorem ki_gdh_fuels_okT (hSp : ArmSplit1OK (fgKeyInd1KeyGapDhKindAtomicProgH S b)
      (keyIndKindCounts b) (stepCostBudgetSplitRAM S b b.q_ro) N.gdh) :
    let R := (keyIndPqMFRedsTOf S b hs.1.1 n (canonKeyIndNatFuels b n N)).gdh
    R.tStep ≤ pqCanonTUnif S b (keyIndNIO n) ∧
    R.tInit + b.q_total * R.tStep + R.tFin ≤ pqCanonTUnif S b (keyIndNIO n) ∧
    RAMKindBudget R w n 2 (keyIndKindCounts b) (pqCanonTSplit S b b.q_ro (keyIndNIO n)) := by
  obtain ⟨hHdl, hTot, hFix⟩ := ki_arm_cost_triples (w := w) (by have := hs.1.1; omega)
    (fgKeyInd1KeyGapDhKindAtomicProgH S b) (gdhKH_toAuth_inRange S b) (by decide)
    (gdhKH_handleCost_le_RAM S b) (gdhH_totalCost_le_RAM S b) N.gdh hSp
  dsimp only [keyIndPqMFRedsTOf, canonKiTGdhNatRCG, canonKeyIndNatFuels]
  exact natRC_all_fuels_ok S b hs.1.1 (le_trans (by unfold ramWireMin; decide) hs.2.1)
    (keyIndNIO_ge_n n) (keyIndKindCounts b) rfl rfl (Nat.min_le_right _ _) (Nat.min_le_right _ _)
    (by decide) (by decide) (by decide) (by decide)
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by decide)) _)
    N.gdh hHdl hTot hFix hSp.split_le

end Fuels

structure KeyIndCanonExecHypsT (S : Setup) where
  splits : QueryBudget → KeyIndSplitNums
  splits_ok : ∀ b, KeyIndSplitOK S b (splits b)
  sig_exec : ∀ b w n, UnboundedSide S b w n → KeyIndBudgetClamped b →
    CanonArm1ExecOK S b w n (keyIndNIO n) b.q_ro (keyIndKindCounts b) pqChalAnsBudget SigInHonest
      SigDdhAnsHonest sigChalPreds
      ![2 * min S.N_spk_tot S.N_recv, gdhQueryBudget S b, gdhPrimQueryBudget S b]
      (sigWire (keyIndGame S))
      (keyIndPqMFRedsT S (fun b' _ n' => canonKeyIndNatFuels b' n' (splits b')) b w n).sig
      (UnboundedAssembly.KeyIndAdvOK S (clampBudget b))
  gdh_exec : ∀ b w n, UnboundedSide S b w n → KeyIndBudgetClamped b →
    CanonArm1ExecOK S b w n (keyIndNIO n) b.q_ro (keyIndKindCounts b) pqChalAnsBudget GdhInHonest
      SigDdhAnsHonest gdhChalPreds
      ![gdhQueryBudget S b, 2 * min S.N_spk_tot S.N_recv, gdhPrimQueryBudget S b]
      (gdhWire (keyIndGame S))
      (keyIndPqMFRedsT S (fun b' _ n' => canonKeyIndNatFuels b' n' (splits b')) b w n).gdh
      (UnboundedAssembly.KeyIndAdvOK S (clampBudget b))
  shcr_exec : ∀ b w n, UnboundedSide S b w n → KeyIndBudgetClamped b →
    CanonArm2ExecOK S b w n (keyIndNIO n) b.q_ro (keyIndKindCounts b) ShcrIn₁Honest
      ShcrIn₂Honest (primQueryBudget S b) (shcrWire (keyIndGame S))
      (keyIndPqMFRedsT S (fun b' _ n' => canonKeyIndNatFuels b' n' (splits b')) b w n).shcr
      (fun _ => True) (UnboundedAssembly.KeyIndAdvOK S (clampBudget b))
  kernel_sim : ∀ b w n (hs : UnboundedSide S b w n), KeyIndBudgetClamped b →
    ∀ (A : BoundedAdv (KeyIndAdversary S) b), AllGameQueriesFit n A.1.run →
    CanonKeyIndKernelSimHT S b w keyIndAnsCap (by have := hs.1.1; omega)
      (keyIndPqMFRedsT S (fun b' _ n' => canonKeyIndNatFuels b' n' (splits b')) b w n) A

def KeyIndCanonExecHypsT.toPhaseHyps {S : Setup} (H : KeyIndCanonExecHypsT S) :
    KeyIndCanonPhaseHypsT S where
  fuels b _ n := canonKeyIndNatFuels b n (H.splits b)
  sig_phase b w n hs hb := by
    obtain ⟨h1, h2, h3⟩ := ki_sig_fuels_okT S b hs (H.splits b) (H.splits_ok b).sig
    have hE := H.sig_exec b w n hs hb
    rw [keyIndPqMFRedsT_of_ge64 _ _ _ hs.1.1] at hE
    exact ⟨h1, h2, h3, hE.chain_halts, hE.honestResp, hE.queryCaps⟩
  gdh_phase b w n hs hb := by
    obtain ⟨h1, h2, h3⟩ := ki_gdh_fuels_okT S b hs (H.splits b) (H.splits_ok b).gdh
    have hE := H.gdh_exec b w n hs hb
    rw [keyIndPqMFRedsT_of_ge64 _ _ _ hs.1.1] at hE
    exact ⟨h1, h2, h3, hE.chain_halts, hE.honestResp, hE.queryCaps⟩
  shcr_phase b w n hs hb := by
    obtain ⟨h1, h2, h3, h4⟩ := ki_shcr_fuels_ok S b hs (H.splits b) (H.splits_ok b).shcr
    have hE := H.shcr_exec b w n hs hb
    rw [keyIndPqMFRedsT_of_ge64 _ _ _ hs.1.1] at hE
    exact ⟨h1, h2, h3, h4, hE.chain_halts, hE.honestResp, hE.queryCaps⟩
  kernel_sim b w n hs hb A hFit := by
    have hK := H.kernel_sim b w n hs hb A hFit
    rwa [keyIndPqMFRedsT_of_ge64 _ _ _ hs.1.1] at hK

end Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiFuelsT
