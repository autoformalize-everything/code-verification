/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiFuelsT  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndArmLeaves  -- proof-setup: allow-public-import

/-!
# Truncating `KeyInd` PQXDH Lemma 1 Word-RAM Headline Assembly (`CanonKiHeadlineT`)
-/

public section

set_option autoImplicit false

open Computational.Proofs.WordRAM.Compile.Interface (AnsPred)
open Computational.Proofs.WordRAM.Compile.PqMFTable (pqEMF)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Assembly (KeyIndReds)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiCompInst (CanonKeyIndKernelSimHT
  canonKiTGdhR canonKiTSigR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiFuelsT (KeyIndCanonExecHypsT)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiResT (canonKiTGdhNatRCG
  canonKiTSigNatRCG form1KeyIndForAbstract_35_of_canonPhaseHypsT keyIndPqMFRedsT
  keyIndPqMFRedsTOf keyIndPqMFRedsT_of_ge64 pqxdhKeyIndAbstractδAt_35_of_canonPhaseHypsT)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonArmHoles (Arm1HonestFacts
  Arm1PhaseFacts Arm1RunFacts)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline (Arm1ChainHonest Arm1QueryCap
  Arm2ChainHonest Arm2QueryCap canonKeyIndHeadlineFuels canonKeyIndHeadlineReds
  canonKeyIndHeadlineReds_of_ge64 canonKeyIndSplitNums canonKeyIndSplitOK)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndArmLeaves (kiSdJ kiSdWS)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndExec (Arm1HonestLeaves
  Arm1PhaseLeaves)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonRes (KeyIndBudgetClamped clampBudget)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (keyIndAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (pqECNatAuthSigDdhG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (Form1KeyIndForAbstract
  GdhInHonest ShcrIn₁Honest ShcrIn₂Honest SigDdhAnsHonest SigInHonest UnboundedSide
  gdhChalPreds keyIndNIO pqChalAnsBudget sigChalPreds)
open Computational.Proofs.WordRAM.Link.PqxdhLinksClosed (keyIndTransducerLinks_at)
open Computational.Proofs.WordRAM.Session.LiftCompile (wireBridgeT)
open MainSecurity.RAMBound (AllGameQueriesFit)
open Matrix (vecCons vecEmpty)
open ReductionDsl (pqAtomicSig)
open SignalPqxdh (BoundedAdv KeyIndAdversary QueryBudget Setup)
open SignalPqxdh.Security (gdhPrimQueryBudget gdhQueryBudget keyIndKindCounts
  primQueryBudget)
open SignalPqxdh.Security.Abstract (PqxdhKeyIndAbstractδAt)
open SignalPqxdh.Security.RAM (gdhWire keyIndGame shcrWire sigWire)

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiHeadlineT

open OracleSpec
open _root_.MainSecurity (AllGameQueriesFit)
open _root_.ReductionDsl (pqAtomicSig)
open _root_.SignalPqxdh (BoundedAdv KeyIndAdversary QueryBudget Setup gdhPrimQueryBudget
  gdhQueryBudget primQueryBudget)
open _root_.SignalPqxdh.Security (keyIndKindCounts)
open _root_.SignalPqxdh.Security.Abstract (PqxdhKeyIndAbstractδAt)
open _root_.SignalPqxdh.Security.RAM (gdhWire keyIndGame shcrWire sigWire)

@[expose] def canonKeyIndHeadlineRedsT (S : Setup) (b : QueryBudget) (w n : ℕ) : KeyIndReds :=
  keyIndPqMFRedsT S (fun b' _ n' => canonKeyIndHeadlineFuels S b' n') b w n

section Phase

variable (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w) (n : ℕ)

theorem canonKeyIndHeadlineRedsT_of_ge64 :
    canonKeyIndHeadlineRedsT S b w n = keyIndPqMFRedsTOf S b hw n (canonKeyIndHeadlineFuels S b n) :=
  keyIndPqMFRedsT_of_ge64 S (fun b' _ n' => canonKeyIndHeadlineFuels S b' n') b hw n

include hw in
theorem canonKeyIndHeadlineRedsT_shcr_eq :
    (canonKeyIndHeadlineRedsT S b w n).shcr = (canonKeyIndHeadlineReds S b w n).shcr := by
  rw [canonKeyIndHeadlineRedsT_of_ge64 S b hw n, canonKeyIndHeadlineReds_of_ge64 S b hw n]
  rfl

abbrev KiTSigPhaseFacts (enc : (b : pqAtomicSig.Base) → pqAtomicSig.den b → List Bool)
    (A : AnsPred (kiSdJ w (by omega))) : Type :=
  letI := (kiSdWS w (by omega)).domCodec
  letI := (kiSdWS w (by omega)).pairCodec
  Arm1PhaseFacts b w n (keyIndNIO n) (keyIndKindCounts b) (sigWire (keyIndGame S))
    (wireBridgeT (kiSdJ w (by omega))) 35 enc A (pqEMF w) (pqECNatAuthSigDdhG w (by omega) (2 ^ 15))
    (canonKiTSigR S b w (by omega)) (canonKiTSigNatRCG S b hw n (canonKeyIndHeadlineFuels S b n))
    (canonKeyIndHeadlineFuels S b n).sigKs

abbrev KiTGdhPhaseFacts (enc : (b : pqAtomicSig.Base) → pqAtomicSig.den b → List Bool)
    (A : AnsPred (kiSdJ w (by omega))) : Type :=
  letI := (kiSdWS w (by omega)).domCodec
  letI := (kiSdWS w (by omega)).pairCodec
  Arm1PhaseFacts b w n (keyIndNIO n) (keyIndKindCounts b) (gdhWire (keyIndGame S))
    (wireBridgeT (kiSdJ w (by omega))) 35 enc A (pqEMF w) (pqECNatAuthSigDdhG w (by omega) (2 ^ 15))
    (canonKiTGdhR S b w (by omega)) (canonKiTGdhNatRCG S b hw n (canonKeyIndHeadlineFuels S b n))
    (canonKeyIndHeadlineFuels S b n).gdhKs

section ArmLeaves

variable {enc : (b : pqAtomicSig.Base) → pqAtomicSig.den b → List Bool}
  {A : AnsPred (kiSdJ w (by omega))}

@[expose] noncomputable def keyIndTSigPhaseLeaves {qI qF : ℕ} {qK : Fin 2 → ℕ}
    (P : KiTSigPhaseFacts S b hw n enc A)
    (R : letI := (kiSdWS w (by omega)).domCodec
      letI := (kiSdWS w (by omega)).pairCodec
      Arm1RunFacts S P b.q_ro qI qK qF pqChalAnsBudget (kiSdWS w (by omega)).wireIso) :
    Arm1PhaseLeaves S b w n (keyIndNIO n) b.q_ro (keyIndKindCounts b) qI qK qF pqChalAnsBudget
      (sigWire (keyIndGame S)) (canonKeyIndHeadlineRedsT S b w n).sig := by
  rw [canonKeyIndHeadlineRedsT_of_ge64 S b hw n]
  letI := (kiSdWS w (by omega)).domCodec
  letI := (kiSdWS w (by omega)).pairCodec
  exact P.toPhaseLeaves R

@[expose] noncomputable def keyIndTSigHonestLeaves (P : KiTSigPhaseFacts S b hw n enc A)
    (H : letI := (kiSdWS w (by omega)).domCodec
      letI := (kiSdWS w (by omega)).pairCodec
      Arm1HonestFacts P SigInHonest SigDdhAnsHonest (kiSdWS w (by omega)).wireIso) :
    Arm1HonestLeaves b w n (keyIndKindCounts b) SigInHonest SigDdhAnsHonest
      (sigWire (keyIndGame S)) (canonKeyIndHeadlineRedsT S b w n).sig := by
  rw [canonKeyIndHeadlineRedsT_of_ge64 S b hw n]
  letI := (kiSdWS w (by omega)).domCodec
  letI := (kiSdWS w (by omega)).pairCodec
  exact P.toHonestLeaves H

@[expose] noncomputable def keyIndTGdhPhaseLeaves {qI qF : ℕ} {qK : Fin 2 → ℕ}
    (P : KiTGdhPhaseFacts S b hw n enc A)
    (R : letI := (kiSdWS w (by omega)).domCodec
      letI := (kiSdWS w (by omega)).pairCodec
      Arm1RunFacts S P b.q_ro qI qK qF pqChalAnsBudget (kiSdWS w (by omega)).wireIso) :
    Arm1PhaseLeaves S b w n (keyIndNIO n) b.q_ro (keyIndKindCounts b) qI qK qF pqChalAnsBudget
      (gdhWire (keyIndGame S)) (canonKeyIndHeadlineRedsT S b w n).gdh := by
  rw [canonKeyIndHeadlineRedsT_of_ge64 S b hw n]
  letI := (kiSdWS w (by omega)).domCodec
  letI := (kiSdWS w (by omega)).pairCodec
  exact P.toPhaseLeaves R

@[expose] noncomputable def keyIndTGdhHonestLeaves (P : KiTGdhPhaseFacts S b hw n enc A)
    (H : letI := (kiSdWS w (by omega)).domCodec
      letI := (kiSdWS w (by omega)).pairCodec
      Arm1HonestFacts P GdhInHonest SigDdhAnsHonest (kiSdWS w (by omega)).wireIso) :
    Arm1HonestLeaves b w n (keyIndKindCounts b) GdhInHonest SigDdhAnsHonest
      (gdhWire (keyIndGame S)) (canonKeyIndHeadlineRedsT S b w n).gdh := by
  rw [canonKeyIndHeadlineRedsT_of_ge64 S b hw n]
  letI := (kiSdWS w (by omega)).domCodec
  letI := (kiSdWS w (by omega)).pairCodec
  exact P.toHonestLeaves H

end ArmLeaves

end Phase

structure KeyIndChainHonestHypsT (S : Setup) : Prop where
  sig : ∀ b w n, UnboundedSide S b w n → KeyIndBudgetClamped b →
    Arm1ChainHonest S b w n (keyIndNIO n) b.q_ro (keyIndKindCounts b) pqChalAnsBudget
      SigInHonest SigDdhAnsHonest (sigWire (keyIndGame S)) (canonKeyIndHeadlineRedsT S b w n).sig
  gdh : ∀ b w n, UnboundedSide S b w n → KeyIndBudgetClamped b →
    Arm1ChainHonest S b w n (keyIndNIO n) b.q_ro (keyIndKindCounts b) pqChalAnsBudget
      GdhInHonest SigDdhAnsHonest (gdhWire (keyIndGame S)) (canonKeyIndHeadlineRedsT S b w n).gdh
  shcr : ∀ b w n, UnboundedSide S b w n → KeyIndBudgetClamped b →
    Arm2ChainHonest S b w n (keyIndNIO n) b.q_ro (keyIndKindCounts b) ShcrIn₁Honest
      ShcrIn₂Honest (shcrWire (keyIndGame S)) (canonKeyIndHeadlineRedsT S b w n).shcr

structure KeyIndQueryCapHypsT (S : Setup) : Prop where
  sig : ∀ b w n, UnboundedSide S b w n → KeyIndBudgetClamped b →
    Arm1QueryCap b w n (keyIndNIO n) (keyIndKindCounts b) pqChalAnsBudget SigInHonest sigChalPreds
      ![2 * min S.N_spk_tot S.N_recv, gdhQueryBudget S b, gdhPrimQueryBudget S b]
      (sigWire (keyIndGame S)) (canonKeyIndHeadlineRedsT S b w n).sig
      (UnboundedAssembly.KeyIndAdvOK S (clampBudget b))
  gdh : ∀ b w n, UnboundedSide S b w n → KeyIndBudgetClamped b →
    Arm1QueryCap b w n (keyIndNIO n) (keyIndKindCounts b) pqChalAnsBudget GdhInHonest gdhChalPreds
      ![gdhQueryBudget S b, 2 * min S.N_spk_tot S.N_recv, gdhPrimQueryBudget S b]
      (gdhWire (keyIndGame S)) (canonKeyIndHeadlineRedsT S b w n).gdh
      (UnboundedAssembly.KeyIndAdvOK S (clampBudget b))
  shcr : ∀ b w n, UnboundedSide S b w n → KeyIndBudgetClamped b →
    Arm2QueryCap b w n (keyIndNIO n) (keyIndKindCounts b) (primQueryBudget S b)
      (shcrWire (keyIndGame S)) (canonKeyIndHeadlineRedsT S b w n).shcr
      (UnboundedAssembly.KeyIndAdvOK S (clampBudget b))

structure KeyIndSimHoleHypsT (S : Setup) where
  kernel_sim : ∀ b w n (hs : UnboundedSide S b w n), KeyIndBudgetClamped b →
    ∀ (A : BoundedAdv (KeyIndAdversary S) b), AllGameQueriesFit n A.1.run →
    CanonKeyIndKernelSimHT S b w keyIndAnsCap (by have := hs.1.1; omega)
      (canonKeyIndHeadlineRedsT S b w n) A

section Leaves

variable {S : Setup} (hCH : KeyIndChainHonestHypsT S) (hQC : KeyIndQueryCapHypsT S)
  (hSim : KeyIndSimHoleHypsT S)
include hCH hQC hSim

def keyIndCanonExecHypsT_of_leaves : KeyIndCanonExecHypsT S where
  splits := canonKeyIndSplitNums S
  splits_ok := canonKeyIndSplitOK S
  sig_exec b w n hs hb :=
    ⟨(hCH.sig b w n hs hb).chain_halts, (hCH.sig b w n hs hb).honestResp, (hQC.sig b w n hs hb).queryCaps⟩
  gdh_exec b w n hs hb :=
    ⟨(hCH.gdh b w n hs hb).chain_halts, (hCH.gdh b w n hs hb).honestResp, (hQC.gdh b w n hs hb).queryCaps⟩
  shcr_exec b w n hs hb :=
    ⟨(hCH.shcr b w n hs hb).chain_halts, (hCH.shcr b w n hs hb).honestResp, (hQC.shcr b w n hs hb).queryCaps⟩
  kernel_sim := hSim.kernel_sim

theorem form1KeyIndForAbstract_35_of_leavesT : Form1KeyIndForAbstract (2 ^ 35) S :=
  form1KeyIndForAbstract_35_of_canonPhaseHypsT (keyIndCanonExecHypsT_of_leaves hCH hQC hSim).toPhaseHyps

theorem form1KeyIndForAbstract_of_leavesT : Form1KeyIndForAbstract (2 ^ 35) S :=
  form1KeyIndForAbstract_35_of_leavesT hCH hQC hSim

theorem pqxdhKeyIndAbstractδAt_35_of_leavesT : PqxdhKeyIndAbstractδAt (2 ^ 35) S :=
  pqxdhKeyIndAbstractδAt_35_of_canonPhaseHypsT (keyIndCanonExecHypsT_of_leaves hCH hQC hSim).toPhaseHyps
    (keyIndTransducerLinks_at S (by decide))

theorem pqxdhKeyIndAbstractδ_of_leavesT : PqxdhKeyIndAbstractδAt (2 ^ 35) S :=
  pqxdhKeyIndAbstractδAt_35_of_leavesT hCH hQC hSim

end Leaves

end Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiHeadlineT
