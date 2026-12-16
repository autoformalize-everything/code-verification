/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.E2E.Dsl.M3Subprograms -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.M4ReductionsIface -- proof-setup: allow-public-import
import Computational.Proofs.E2E.Dsl.M3PqxdhSize
import Computational.Proofs.E2E.Dsl.M3SessionSize
import Computational.Proofs.ReductionDsl.SizeBudgetBridge
import Computational.Proofs.ReductionDsl.KindedCost
import Computational.Proofs.E2E.Dsl.CompositionHaltedWitness
import Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind
import Computational.Proofs.E2E.Dsl.PqxdhSimBranches
import Mathlib.Tactic.Ring

/-!
# Concrete Clamped Multi-Session Composition Reduction Witness

Instantiates the clamped multi-session composition reductions (`concreteCompositionRedsClamped`)
at `m3Subprograms`, and proves total-cost, syntax-size, query-count, and per-kind cost bounds
against `bhE2ECostBudget` and `bhE2ECostBudgetByKind`.
-/

public section

set_option autoImplicit false

open scoped ENNReal BigOperators

namespace Computational.Proofs.E2E.Dsl.M4ConcreteWitness

open _root_.ReductionDsl (Ty Env Expr Comp CostedReduction TwoStageCostedReduction
  UniformSamplerTag bits bits_le_succ reductionSizeBudget)
open Computational.Proofs.ReductionDsl.SizeBudgetBridge (bits_mono size_le_budget_of_log_cost)
open CryptoGames.LibsignalSession (Crypto PublicKey maxForwardJumps)
open CryptoVerification.LibsignalSession (GRedCostByKind GRed2CostByKind)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.E2E (bhTargetGameSpec bhE2ECostBudget bhE2ECostBudgetByKind
  bhQueryKind bhKindCounts)
open CryptoVerification.E2E.Costed (E2EUnifBase E2EKeyIndTag E2EPureOp E2ECryptoOp e2eSig
  FinT sidT prefixCtxT keyIndQT keyIndQenc keyIndRT smQT e2eOps e2eKeyIndTargetIface
  e2eSessionTargetIface e2eGameCodec)
open Computational.Proofs.E2E.Dsl.TablesHonest (cost_e2ePureOp e2eCryptoOp)
open Computational.Proofs.E2E.Dsl.PqxdhSimTypes (e2eKeyIndStateTy orE isSomeE optMapE
  eLet eCaseSum eCaseOpt v Ext bindV mkStepAPqxdhHooks rsE rDrKeyE)
open Computational.Proofs.E2E.Dsl.E2EStateRepr (size_emptyDrvStateE size_initKindC
  size_kiQueryOkE size_bhE2EMirrorE size_prepStartSpkE kiQueryOkE bhDrvKiQueryOkE drvBase
  kqAsTestSession? kqAsRevealDhSecrets? kqAsInitiateOPK? kqAsInitiateNoOPK? kqAcceptHdr?
  kqAsAcceptOPK? kqAsAcceptNoOPK? kqAsCorruptIK? kqR1 kqR2 kqR3 kqR4 kqR5 kqR6 kqR7 kqR8
  kqR9 kqR10 optSumLeft? optSumRight? sumRight?)
open Computational.Proofs.E2E.Dsl.M3Interfaces (M3SubprogramsIface M3SubprogramsSizeIface
  e2eDrvStateTy e2eMirrorBaseTy drvStE drvBitE drvSetStE drvSetBitE cost_drvStE cost_drvBitE
  cost_drvSetStE cost_drvSetBitE size_drvStE size_drvBitE size_drvSetStE size_drvSetBitE e2eGameQT e2eGameRT
  mkTestSessionE mkRevealSpkSkE defaultPrefixCtxE krIsDrKeyRespE cost_krIsDrKeyRespE
  size_krIsDrKeyRespE size_mkTestSessionE size_mkRevealSpkSkE size_defaultPrefixCtxE)
open Computational.Proofs.E2E.Dsl.PqxdhSim (pqxdh1KeyRealStepClampedC
  pqxdh1KeyRealStepClampedG pqxdh1KeyRealBodyClampedG pqxdh1KeyRealStepClampedCost
  pqxdh1KeyRealStepClampedC_queries pqxdh1KeyRealStepClampedC_cost pqxdhTestStepC
  pqxdhTestStepCost pqxdhTestStepC_queries pqxdhTestStepC_cost pqxdhRevealSpkStepC
  pqxdhRevealSpkStepCost pqxdhRevealSpkStepC_queries pqxdhRevealSpkStepC_cost)
open Computational.Proofs.E2E.Dsl.DrSessionSim (drOracleStepCost)
open Computational.Proofs.E2E.Dsl.FreshnessSim (drvWonCost finishKindCost
  initStillFreshStepCost finishPrefixClampedC finishPrefixClampedCost
  finishPrefixClampedSize queries_finishPrefixClampedC cost_finishPrefixClampedC
  size_finishPrefixClampedC)
open Computational.Proofs.E2E.Dsl.StartAndExtSm (finishStartSpkCost promoteSlotKCost
  extSmStepCost)
open Computational.Proofs.E2E.Dsl.M3Subprograms (drvStateGuardFreshIface m3Subprograms
  size_finishKindE size_finishPrefixC size_promoteSlotKC size_finishStartSpkC
  size_extSmStepC m3Subprograms_startExt_finishStartSpkCost
  m3Subprograms_startExt_promoteSlotKCost m3Subprograms_startExt_extSmStepCost
  m3Subprograms_localSm_stepLocalSmCost)
open Computational.Proofs.E2E.Dsl.M3PqxdhSize (pqxdh1KeyRealStepSize
  size_pqxdh1KeyRealStepC pqxdh1KeyRealStepClampedSize pqxdhTestStepSize
  pqxdhRevealSpkStepSize pqxdh1KeyRealStepClampedSize_le_bits pqxdhTestStepSize_le_bits
  pqxdhRevealSpkStepSize_le_bits size_pqxdh1KeyRealStepClampedC size_pqxdhTestStepC
  size_pqxdhRevealSpkStepC)
open Computational.Proofs.E2E.Dsl.M3SessionSize (stepLocalSmSize size_stepLocalSmC)
open Computational.Proofs.E2E.Dsl.M4ReductionsIface (e2eTargetGameCodec
  CompositionCostedReductionsHonest twoStageTotalQueries₁ twoStageTotalQueries₂)
open Computational.Proofs.E2E.Dsl.CompositionHaltedWitness (bhE2ECostBudget_eq_factors
  totalCost_le_bhE2ECostBudget_of_step_endpoint params_bits_le_budget)
open Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind (onlineClampedBudget
  bhE2ECostBudget_mono_qTotal bhE2ECostBudgetByKind_eq_online_add_roTable
  roStep_mul_le_roTableTerm gRedCostByKind_bhQueryKind_of_online_and_ro
  gRed2CostByKind_bhQueryKind_of_online_and_ro)

private theorem maxForwardJumps_eq : maxForwardJumps = 25000 := rfl

private def m3SubprogramsSize (ℓ : ℕ) (S : SignalPqxdh.Setup) {Pt : Type}
    (P : SignalPqxdh.Primitives) (C : Crypto) (K : MlKem)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) :
    M3SubprogramsSizeIface (m3Subprograms ℓ S P C K decT encT) where
  emptyDrvStateSize := 42
  emptyDrvStateE_size := fun {_} bE =>
    Nat.le_of_eq (size_emptyDrvStateE (ℓ := ℓ) (S := S) bE)
  initKindSize := 48
  initKindC_size := fun {_} {_} I₀ {_} =>
    size_initKindC (ℓ := ℓ) (S := S) (P := P) (C := C) (K := K) (decT := decT) (encT := encT) I₀
  kiQueryOkSize := fun nPrins qStart => 3 * bits nPrins + 2 * bits qStart + 920
  kiQueryOkE_size := fun nPrins qStart {_} σE kqE =>
    le_trans (size_kiQueryOkE (ℓ := ℓ) (S := S) (P := P) (C := C) (K := K)
      (decT := decT) (encT := encT) nPrins qStart σE kqE) (by omega)
  mirrorSize := 1400
  mirrorE_size := fun {_} σE kqE krE =>
    size_bhE2EMirrorE (ℓ := ℓ) (S := S) (P := P) (C := C) (K := K)
      (decT := decT) (encT := encT) σE kqE krE
  prepStartSpkSize := fun qStart nPrins nBundles nOpks nSends =>
    3 * bits qStart + 3 * bits nPrins + bits nBundles + bits nOpks + bits nSends + 2410
  prepStartSpkE_size := fun qStart nPrins nBundles nOpks nSends {_} σE sidE =>
    le_trans (size_prepStartSpkE (ℓ := ℓ) (S := S) (P := P) (C := C) (K := K)
      (decT := decT) (encT := encT) qStart nPrins nBundles nOpks nSends σE sidE) (by omega)
  finishKindSize := fun qStart => bits qStart + 80
  finishKindE_size := fun qStart {_} σE b'E =>
    le_trans (size_finishKindE ℓ S P C K decT encT qStart σE b'E) (by omega)
  finishPrefixSize := fun qStart _ =>
    2 * bits qStart + 2 * bits S.N_send_tot + 2 * bits S.N_recv_tot +
      3 * bits S.N_id + 2 * bits S.N_spk_tot + 1800
  finishPrefixC_size := fun {_} {_} I₀ qStart nAdv {_} σE b'E flipE =>
    le_trans (size_finishPrefixC ℓ S P C K decT encT I₀ qStart nAdv σE b'E flipE) (by omega)
  pqxdhStepSize := pqxdh1KeyRealStepSize S
  pqxdhStepC_size := fun {_} {_} I₀ nAdv {_} stE qE =>
    size_pqxdh1KeyRealStepC ℓ S P C K decT encT I₀ nAdv stE qE
  stepLocalSmSize := stepLocalSmSize
  stepLocalSmC_size := fun {_} {_} I₀ qStart nCorr nPrins qBound qep {_} σE idxE qE =>
    size_stepLocalSmC (ℓ := ℓ) (S := S) (P := P) (C := C) (K := K)
      (decT := decT) (encT := encT) (I₀ := I₀) qStart nCorr nPrins qBound qep σE idxE qE
  finishStartSpkSize := fun qStart nPrins nBundles nOpks nSends =>
    5 * bits qStart + 3 * bits nPrins + bits nBundles + bits nOpks + bits nSends + 1810
  finishStartSpkC_size := fun {_} {_} I₀ qStart nPrins nBundles nOpks nSends {_}
      bModeE σE sidE kr1E kr2E acE =>
    le_trans (size_finishStartSpkC (ℓ := ℓ) (S := S) (P := P) (C := C) (K := K)
      (decT := decT) (encT := encT) I₀ qStart nPrins nBundles nOpks nSends
      bModeE σE sidE kr1E kr2E acE) (by omega)
  promoteSlotKSize := fun nInsts => 2 * bits nInsts + 420
  promoteSlotKC_size := fun {_} {_} I₀ nInsts {_} kE idxOptE σE =>
    le_trans (size_promoteSlotKC (ℓ := ℓ) (S := S) (P := P) (C := C) (K := K)
      (decT := decT) (encT := encT) I₀ nInsts kE idxOptE σE) (by omega)
  extSmStepSize := fun qStart nCorr nPrins =>
    6 * bits qStart + 3 * bits nCorr + 2 * bits nPrins + 1800
  extSmStepC_size := fun qStart nCorr nPrins {_} kE σE sqE =>
    le_trans (size_extSmStepC (ℓ := ℓ) (S := S) (P := P) (C := C) (K := K)
      (decT := decT) (encT := encT) qStart nCorr nPrins kE σE sqE) (by omega)

@[expose] def kindStartStepClampedC {ℓ : ℕ} {S : SignalPqxdh.Setup} {Pt : Type}
    {P : SignalPqxdh.Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    (subs : M3SubprogramsIface ℓ S P C K decT encT)
    (b : SignalPqxdh.QueryBudget) (qStart : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (σE : Expr (e2eOps ℓ P C K decT encT) Γ (e2eDrvStateTy S ℓ))
    (sidE : Expr (e2eOps ℓ P C K decT encT) Γ (sidT S)) :
    Comp (e2eOps ℓ P C K decT encT) (e2eKeyIndTargetIface S ℓ) Γ
      (.prod (.opt .nat) (e2eDrvStateTy S ℓ)) :=
  let nI := min qStart (min b.q_total S.N_send_tot)
  let nS := min b.q_total S.N_spk_tot
  .bind (.ret (.pair σE sidE))
    (.caseOpt
      (subs.drv.prepStartSpkE nI b.q_total nS b.q_total b.q_total (.fst .v0) (.snd .v0))
      (.ret (.pair .none (.fst .v0)))
      (.bind
        (.query E2EKeyIndTag.keyInd (mkTestSessionE (.snd .v1)))
        (.ite (krIsDrKeyRespE .v0)
          (.bind
            (.query E2EKeyIndTag.keyInd (mkRevealSpkSkE .v1))
            (.bind
              (.sample (UniformSamplerTag.base E2EUnifBase.bv256) .unit)
              (subs.startExt.finishStartSpkC (e2eKeyIndTargetIface S ℓ)
                nI b.q_total nS b.q_total b.q_total
                (.some (drvBitE (.fst .v4)))
                (.fst .v4) (.snd .v4) .v2 .v1 .v0)))
          (.ret (.pair .none (.fst .v2))))))

@[expose] def kindHandleClamped {ℓ : ℕ} {S : SignalPqxdh.Setup} {Pt : Type}
    {P : SignalPqxdh.Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    (subs : M3SubprogramsIface ℓ S P C K decT encT)
    (b : SignalPqxdh.QueryBudget) (qStart qInst qep : ℕ) :
    Comp (e2eOps ℓ P C K decT encT) (e2eKeyIndTargetIface S ℓ)
      [e2eDrvStateTy S ℓ, e2eGameQT S ℓ]
      (.prod (e2eGameRT ℓ) (e2eDrvStateTy S ℓ)) :=
  let nI := min qStart (min b.q_total S.N_send_tot)
  .caseSum .v1
    (.caseSum .v0
      (.ite (subs.drv.kiQueryOkE b.q_total nI .v2 .v0)
        (.bind (.query E2EKeyIndTag.keyInd .v0)
          (.ret (.pair (.inl (.inl .v0)) (subs.drv.mirrorE .v3 .v1 .v0))))
        (.ret (.pair (.inl (.inl (.inl .unit))) .v2)))
      (.bind (kindStartStepClampedC subs b qStart .v2 .v0)
        (.ret (.pair (.inl (.inr (.fst .v0))) (.snd .v0)))))
    (.bind
      (subs.localSm.stepLocalSmC (e2eKeyIndTargetIface S ℓ)
        nI b.q_total b.q_total qInst (min qep (qInst + 4)) .v1 (.fst .v0) (.snd .v0))
      (.ret (.pair (.inr (.fst .v0)) (.snd .v0))))

/-- Clamped one-stage handshake reduction over `e2eOps` with per-session DR cap `qInst` and
epoch cap `min qep (qInst + 4)`. -/
@[expose] def kindRedClamped {ℓ : ℕ} {S : SignalPqxdh.Setup} {Pt : Type}
    {P : SignalPqxdh.Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    (subs : M3SubprogramsIface ℓ S P C K decT encT)
    (b : SignalPqxdh.QueryBudget) (qStart qInst qep : ℕ) :
    CostedReduction (e2eOps ℓ P C K decT encT)
      (e2eKeyIndTargetIface S ℓ)
      (bhTargetGameSpec S ℓ (BitVec 512)) (e2eTargetGameCodec S ℓ)
      .unit .unit .bool .bool where
  σ := e2eDrvStateTy S ℓ
  init := .bind (subs.drv.initKindC (e2eKeyIndTargetIface S ℓ)) (.ret (.pair .unit .v0))
  handle := kindHandleClamped subs b qStart qInst qep
  finish := .ret (subs.drv.finishKindE (min qStart (min b.q_total S.N_send_tot)) .v0 .v1)

@[expose] def prefixKiStepClampedC {ℓ : ℕ} {S : SignalPqxdh.Setup} {Pt : Type}
    {P : SignalPqxdh.Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    (subs : M3SubprogramsIface ℓ S P C K decT encT)
    (b : SignalPqxdh.QueryBudget) (qStart : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (σE : Expr (e2eOps ℓ P C K decT encT) Γ (e2eDrvStateTy S ℓ))
    (kqE : Expr (e2eOps ℓ P C K decT encT) Γ (keyIndQT S)) :
    Comp (e2eOps ℓ P C K decT encT) (e2eSessionTargetIface ℓ) Γ
      (.prod (e2eGameRT ℓ) (e2eDrvStateTy S ℓ)) :=
  let nI := min qStart (min b.q_total S.N_send_tot)
  .bind (.ret (.pair σE kqE))
    (.ite (subs.drv.kiQueryOkE b.q_total nI (.fst .v0) (.snd .v0))
      (.bind
        (pqxdh1KeyRealStepClampedC (Pt := Pt) ℓ S P C K decT encT
          (e2eSessionTargetIface ℓ) b.q_total (drvStE (.fst .v0)) (.snd .v0))
        (.ret
          (.pair (.inl (.inl (.fst .v0)))
            (subs.drv.mirrorE (drvSetStE (.fst .v1) (.snd .v0)) (.snd .v1) (.fst .v0)))))
      (.ret (.pair (.inl (.inl (.inl .unit))) (.fst .v0))))

@[expose] def prefixLocalStartClampedC {ℓ : ℕ} {S : SignalPqxdh.Setup} {Pt : Type}
    {P : SignalPqxdh.Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    (subs : M3SubprogramsIface ℓ S P C K decT encT)
    (b : SignalPqxdh.QueryBudget) (qStart : ℕ) (bm : Bool) {Γ : List (Ty (e2eSig ℓ))}
    (σE : Expr (e2eOps ℓ P C K decT encT) Γ (e2eDrvStateTy S ℓ))
    (sidE : Expr (e2eOps ℓ P C K decT encT) Γ (sidT S)) :
    Comp (e2eOps ℓ P C K decT encT) (e2eSessionTargetIface ℓ) Γ
      (.prod (.opt .nat) (e2eDrvStateTy S ℓ)) :=
  let nI := min qStart (min b.q_total S.N_send_tot)
  let nS := min b.q_total S.N_spk_tot
  .bind (.ret (.pair σE sidE))
    (.caseOpt
      (subs.drv.prepStartSpkE nI b.q_total nS b.q_total b.q_total (.fst .v0) (.snd .v0))
      (.ret (.pair .none (.fst .v0)))
      (.bind
        (pqxdhTestStepC (Pt := Pt) ℓ S P C K decT encT (e2eSessionTargetIface ℓ) b.q_total
          (drvStE (.fst .v1)) (.snd .v1))
        (.ite (krIsDrKeyRespE (.fst .v0))
          (.bind
            (pqxdhRevealSpkStepC (Pt := Pt) ℓ S P C K decT encT (e2eSessionTargetIface ℓ)
              b.q_total (.snd .v0) (.fst .v1) (.snd .v1))
            (.bind
              (.sample (UniformSamplerTag.base E2EUnifBase.bv256) .unit)
              (subs.startExt.finishStartSpkC (e2eSessionTargetIface ℓ)
                nI b.q_total nS b.q_total b.q_total (.some (.bool bm))
                (drvSetStE (.fst .v4) (.snd .v1)) (.snd .v4) (.fst .v2) (.fst .v1) .v0)))
          (.ret (.pair .none (drvSetStE (.fst .v2) (.snd .v0)))))))

/-- Stage-1 handler of `prefixRedClamped`, omitting `Expr.nat k` when
`k ≥ min qStart (min b.q_total S.N_send_tot)`. -/
@[expose] def prefixHandlePreClamped {ℓ : ℕ} {S : SignalPqxdh.Setup} {Pt : Type}
    {P : SignalPqxdh.Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    (subs : M3SubprogramsIface ℓ S P C K decT encT)
    (b : SignalPqxdh.QueryBudget) (qStart qInst qep k : ℕ) :
    Comp (e2eOps ℓ P C K decT encT) (e2eSessionTargetIface ℓ)
      [e2eDrvStateTy S ℓ, e2eGameQT S ℓ]
      (.sum (.prod (e2eGameRT ℓ) (e2eDrvStateTy S ℓ))
        (.prod prefixCtxT (.prod (.opt .nat) (e2eDrvStateTy S ℓ)))) :=
  let nI := min qStart (min b.q_total S.N_send_tot)
  .caseSum .v1
    (.caseSum .v0
      (.bind (prefixKiStepClampedC subs b qStart .v2 .v0) (.ret (.inl .v0)))
      (if k < nI then
        .bind (prefixLocalStartClampedC subs b qStart true .v2 .v0)
          (.bind
            (subs.startExt.promoteSlotKC (e2eSessionTargetIface ℓ) nI
              (.nat k) (.fst .v0) (.snd .v0))
            (.caseSum .v0
              (.ret (.inl (.pair (.inl (.inr (.fst .v0))) (.snd .v0))))
              (.ret (.inr .v0))))
      else
        .bind (prefixLocalStartClampedC subs b qStart true .v2 .v0)
          (.ret (.inl (.pair (.inl (.inr (.fst .v0))) (.snd .v0))))))
    (.bind
      (subs.localSm.stepLocalSmC (e2eSessionTargetIface ℓ)
        nI b.q_total b.q_total qInst (min qep (qInst + 4)) .v1 (.fst .v0) (.snd .v0))
      (.ret (.inl (.pair (.inr (.fst .v0)) (.snd .v0)))))

/-- Stage-2 handler of `prefixRedClamped`, routing all SM queries locally without `Expr.nat k`
when `k ≥ min qStart (min b.q_total S.N_send_tot)`. -/
@[expose] def prefixHandlePostClamped {ℓ : ℕ} {S : SignalPqxdh.Setup} {Pt : Type}
    {P : SignalPqxdh.Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    (subs : M3SubprogramsIface ℓ S P C K decT encT)
    (b : SignalPqxdh.QueryBudget) (qStart qInst qep k : ℕ) :
    Comp (e2eOps ℓ P C K decT encT) (e2eSessionTargetIface ℓ)
      [e2eDrvStateTy S ℓ, e2eGameQT S ℓ]
      (.prod (e2eGameRT ℓ) (e2eDrvStateTy S ℓ)) :=
  let nI := min qStart (min b.q_total S.N_send_tot)
  .caseSum .v1
    (.caseSum .v0
      (prefixKiStepClampedC subs b qStart .v2 .v0)
      (.bind (prefixLocalStartClampedC subs b qStart false .v2 .v0)
        (.ret (.pair (.inl (.inr (.fst .v0))) (.snd .v0)))))
    (if k < nI then
      .ite (.eqN (.fst .v0) (.nat k))
        (.bind
          (subs.startExt.extSmStepC nI b.q_total b.q_total (.nat k) .v1 (.snd .v0))
          (.ret (.pair (.inr (.fst .v0)) (.snd .v0))))
        (.bind
          (subs.localSm.stepLocalSmC (e2eSessionTargetIface ℓ)
            nI b.q_total b.q_total qInst (min qep (qInst + 4)) .v1 (.fst .v0) (.snd .v0))
          (.ret (.pair (.inr (.fst .v0)) (.snd .v0))))
    else
      .bind
        (subs.localSm.stepLocalSmC (e2eSessionTargetIface ℓ)
          nI b.q_total b.q_total qInst (min qep (qInst + 4)) .v1 (.fst .v0) (.snd .v0))
        (.ret (.pair (.inr (.fst .v0)) (.snd .v0))))

/-- Clamped two-stage per-session prefix reduction over `e2eOps`. -/
@[expose] def prefixRedClamped {ℓ : ℕ} {S : SignalPqxdh.Setup} {Pt : Type}
    {P : SignalPqxdh.Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    (subs : M3SubprogramsIface ℓ S P C K decT encT)
    (b : SignalPqxdh.QueryBudget) (qStart qInst qep k : ℕ) :
    TwoStageCostedReduction (e2eOps ℓ P C K decT encT)
      (e2eSessionTargetIface ℓ)
      (bhTargetGameSpec S ℓ (BitVec 512)) (e2eTargetGameCodec S ℓ)
      .unit .unit .bool prefixCtxT .bool .bool where
  σ := e2eDrvStateTy S ℓ
  π := .opt .nat
  init := .ret (.pair .unit (subs.drv.emptyDrvStateE (.bool false)))
  handlePre := prefixHandlePreClamped subs b qStart qInst qep k
  chDone := .ret defaultPrefixCtxE
  resume := .ret (.pair (.inl (.inr .v1)) (drvSetBitE .v0 .v2))
  handlePost := prefixHandlePostClamped subs b qStart qInst qep k
  finish :=
    finishPrefixClampedC (Pt := Pt) (e2eSessionTargetIface ℓ) qStart b.q_total .v0 .v1 .v2

/-- Clamped multi-session composition reduction bundle assembled at `m3Subprograms`. -/
@[expose] def concreteCompositionRedsClamped (S : SignalPqxdh.Setup) {Pt : Type} (ℓ : ℕ)
    (P : SignalPqxdh.Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (b : SignalPqxdh.QueryBudget) (qStart _qDR qInst : ℕ) :
    CompositionCostedReductionsHonest S ℓ P C K qep decT encT :=
  let subs := m3Subprograms (Pt := Pt) ℓ S P C K decT encT
  { kindRed := kindRedClamped subs b qStart qInst qep
    prefixRed := prefixRedClamped subs b qStart qInst qep }

section ClampedPrivate

variable {ℓ : ℕ} {S : SignalPqxdh.Setup} {Pt : Type}
  {P : SignalPqxdh.Primitives} {C : Crypto} {K : MlKem}
  {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}

private abbrev cKiΓ (S : SignalPqxdh.Setup) (ℓ : ℕ) : List (Ty (e2eSig ℓ)) :=
  [keyIndQT S, .sum (keyIndQT S) (sidT S), e2eDrvStateTy S ℓ, e2eGameQT S ℓ]
private abbrev cCtlΓ (S : SignalPqxdh.Setup) (ℓ : ℕ) : List (Ty (e2eSig ℓ)) :=
  [sidT S, .sum (keyIndQT S) (sidT S), e2eDrvStateTy S ℓ, e2eGameQT S ℓ]
private abbrev cSmΓ (S : SignalPqxdh.Setup) (ℓ : ℕ) : List (Ty (e2eSig ℓ)) :=
  [.prod .nat smQT, e2eDrvStateTy S ℓ, e2eGameQT S ℓ]
private abbrev cKindStartΓ5 (S : SignalPqxdh.Setup) (ℓ : ℕ) : List (Ty (e2eSig ℓ)) :=
  (e2eKeyIndTargetIface S ℓ).smp.sTy (UniformSamplerTag.base E2EUnifBase.bv256) ::
    keyIndRT :: keyIndRT :: .prod (FinT S.N_id) (FinT S.N_recv) ::
    .prod (e2eDrvStateTy S ℓ) (sidT S) :: cCtlΓ S ℓ
private abbrev cPrefStartΓ5 (S : SignalPqxdh.Setup) (ℓ : ℕ) : List (Ty (e2eSig ℓ)) :=
  (e2eSessionTargetIface ℓ).smp.sTy (UniformSamplerTag.base E2EUnifBase.bv256) ::
    .prod keyIndRT (e2eKeyIndStateTy ℓ S) :: .prod keyIndRT (e2eKeyIndStateTy ℓ S) ::
    .prod (FinT S.N_id) (FinT S.N_recv) :: .prod (e2eDrvStateTy S ℓ) (sidT S) :: cCtlΓ S ℓ

private theorem bits_qepC_le_budget (S : SignalPqxdh.Setup) (b : SignalPqxdh.QueryBudget)
    (qStart qDR qInst qep ℓ : ℕ) :
    bits (min qep (qInst + 4)) ≤ bits (bhE2ECostBudget S b qStart qDR qInst qep ℓ) := by
  apply bits_mono
  rw [bhE2ECostBudget_eq_factors]
  set W := CompositionHaltedWitness.e2ePerStepWeightedFactor S b qStart qInst qep ℓ
  have hW : qInst + 4 ≤ 4 * W := by
    dsimp only [W, CompositionHaltedWitness.e2ePerStepWeightedFactor]; omega
  have hmul : 4 * W ≤ 2 ^ 10 * (b.q_total + qStart + qDR + 1) * W :=
    Nat.mul_le_mul_right W (by omega)
  have hm := Nat.min_le_right qep (qInst + 4)
  omega

private theorem drOracleStepCost_qepC_le (ℓ qInst qep : ℕ) :
    drOracleStepCost ℓ qInst (min qep (qInst + 4)) ≤
      5105316 + 10 * ℓ + 420 * qInst + 2 * Nat.log 2 qep + 6 := by
  have hb : bits (min qep (qInst + 4)) + bits (min qep (qInst + 4) + 1) ≤
      2 * Nat.log 2 qep + 6 := by
    have h1 : bits (min qep (qInst + 4)) ≤ Nat.log 2 qep + 1 :=
      (bits_mono (Nat.min_le_left _ _)).trans (by unfold bits; omega)
    by_cases hq : qep = 0
    · subst hq; rw [Nat.min_eq_left (Nat.zero_le _)]; decide
    · have hlt := Nat.lt_pow_succ_log_self (b := 2) (by decide) qep
      have hpow : 2 ^ (Nat.log 2 qep + 2) = 2 * 2 ^ (Nat.log 2 qep + 1) := by
        rw [Nat.pow_succ]; ring
      have hlog : Nat.log 2 (min qep (qInst + 4) + 1) < Nat.log 2 qep + 2 :=
        Nat.log_lt_of_lt_pow (by omega) (by have := Nat.min_le_left qep (qInst + 4); omega)
      have h2 : bits (min qep (qInst + 4) + 1) ≤
          Nat.log 2 (min qep (qInst + 4) + 1) + 1 := by unfold bits; omega
      omega
  unfold drOracleStepCost; omega

private theorem kindRedClamped_totalQueries_le
    (subs : M3SubprogramsIface ℓ S P C K decT encT)
    (b : SignalPqxdh.QueryBudget) (qStart qInst qep qTot : ℕ) :
    (kindRedClamped subs b qStart qInst qep).totalQueries (fun _ => 1) (fun _ => 0) qTot ≤
      2 * qTot := by
  let nI := min qStart (min b.q_total S.N_send_tot)
  let nS := min b.q_total S.N_spk_tot
  have hinit := subs.drv.initKindC_queries (e2eKeyIndTargetIface S ℓ) (Γ := [.unit]) (fun _ => 1)
  have hfin := subs.startExt.finishStartSpkC_queries (e2eKeyIndTargetIface S ℓ)
    nI b.q_total nS b.q_total b.q_total (Γ := cKindStartΓ5 S ℓ)
    (.some (drvBitE (.fst .v4))) (.fst .v4) (.snd .v4) .v2 .v1 .v0 (fun _ => 1)
  have hsm := subs.localSm.stepLocalSmC_queries (e2eKeyIndTargetIface S ℓ)
    nI b.q_total b.q_total qInst (min qep (qInst + 4))
    (Γ := cSmΓ S ℓ) .v1 (.fst .v0) (.snd .v0) (fun _ => 1)
  dsimp only [CostedReduction.totalQueries, kindRedClamped, kindHandleClamped,
    kindStartStepClampedC, Comp.queries, nI, nS] at hinit hfin hsm ⊢
  rw [hinit, hfin, hsm]; simp only [Nat.zero_add, Nat.add_zero]
  exact (Nat.mul_le_mul_left qTot
    (show max (max 1 (max 0 (1 + max (1 + 0) 0))) 0 ≤ 2 by decide)).trans (by omega)

private theorem prefixClamped_queries_aux
    (subs : M3SubprogramsIface ℓ S P C K decT encT)
    (b : SignalPqxdh.QueryBudget) (qStart qInst qep k : ℕ) :
    (prefixHandlePreClamped subs b qStart qInst qep k).queries (fun _ => 1) (fun _ => 0) = 0 ∧
    (prefixHandlePostClamped subs b qStart qInst qep k).queries (fun _ => 1) (fun _ => 0) ≤ 1 := by
  let nI := min qStart (min b.q_total S.N_send_tot)
  let nS := min b.q_total S.N_spk_tot
  have hkiQ : (prefixKiStepClampedC subs b qStart (Γ := cKiΓ S ℓ) .v2 .v0).queries
      (fun _ => 1) (fun _ => 0) = 0 := by
    let Γ1 := Ty.prod (e2eDrvStateTy S ℓ) (keyIndQT S) :: cKiΓ S ℓ
    have hpqQ := pqxdh1KeyRealStepClampedC_queries (Pt := Pt) ℓ S P C K decT encT
      (e2eSessionTargetIface ℓ) b.q_total (Γ := Γ1) (drvStE (.fst .v0)) (.snd .v0) (fun _ => 1)
    dsimp only [prefixKiStepClampedC, Γ1] at hpqQ ⊢
    generalize pqxdh1KeyRealStepClampedC ℓ S P C K decT encT (e2eSessionTargetIface ℓ)
      b.q_total (drvStE (.fst .v0)) (.snd .v0) = cStep at hpqQ ⊢
    dsimp only [Comp.queries] at hpqQ ⊢; rw [hpqQ]; rfl
  have hlocQ : ∀ bm : Bool,
      (prefixLocalStartClampedC subs b qStart bm (Γ := cCtlΓ S ℓ) .v2 .v0).queries
        (fun _ => 1) (fun _ => 0) = 0 := fun bm => by
    let Γ1 := Ty.prod (e2eDrvStateTy S ℓ) (sidT S) :: cCtlΓ S ℓ
    let Γ2 := Ty.prod (FinT S.N_id) (FinT S.N_recv) :: Γ1
    have htsQ := pqxdhTestStepC_queries (Pt := Pt) ℓ S P C K decT encT
      (e2eSessionTargetIface ℓ) b.q_total (Γ := Γ2) (drvStE (.fst .v1)) (.snd .v1) (fun _ => 1)
    have hrvQ := pqxdhRevealSpkStepC_queries (Pt := Pt) ℓ S P C K decT encT
      (e2eSessionTargetIface ℓ) b.q_total
      (Γ := Ty.prod keyIndRT (e2eKeyIndStateTy ℓ S) :: Γ2) (.snd .v0) (.fst .v1) (.snd .v1)
      (fun _ => 1)
    have hfinQ := subs.startExt.finishStartSpkC_queries (e2eSessionTargetIface ℓ)
      nI b.q_total nS b.q_total b.q_total (Γ := cPrefStartΓ5 S ℓ)
      (.some (.bool bm)) (drvSetStE (.fst .v4) (.snd .v1)) (.snd .v4) (.fst .v2) (.fst .v1) .v0
      (fun _ => 1)
    dsimp only [prefixLocalStartClampedC, Γ1, Γ2, cPrefStartΓ5, nI, nS] at htsQ hrvQ hfinQ ⊢
    generalize pqxdhTestStepC ℓ S P C K decT encT (e2eSessionTargetIface ℓ) b.q_total
      (drvStE (.fst .v1)) (.snd .v1) = cTs at htsQ ⊢
    generalize pqxdhRevealSpkStepC ℓ S P C K decT encT (e2eSessionTargetIface ℓ) b.q_total
      (.snd .v0) (.fst .v1) (.snd .v1) = cRv at hrvQ ⊢
    dsimp only [Comp.queries] at htsQ hrvQ hfinQ ⊢; rw [htsQ, hrvQ, hfinQ]; rfl
  have hprom := subs.startExt.promoteSlotKC_queries (e2eSessionTargetIface ℓ) nI
    (Γ := .prod (.opt .nat) (e2eDrvStateTy S ℓ) :: cCtlΓ S ℓ) (.nat k) (.fst .v0) (.snd .v0)
    (fun _ => 1)
  have hext := subs.startExt.extSmStepC_queries_one nI b.q_total b.q_total
    (Γ := cSmΓ S ℓ) (.nat k) .v1 (.snd .v0)
  have hsm := subs.localSm.stepLocalSmC_queries (e2eSessionTargetIface ℓ)
    nI b.q_total b.q_total qInst (min qep (qInst + 4))
    (Γ := cSmΓ S ℓ) .v1 (.fst .v0) (.snd .v0) (fun _ => 1)
  refine ⟨?_, ?_⟩
  · have hlocT := hlocQ true
    dsimp only [prefixHandlePreClamped, nI] at hprom hsm ⊢
    generalize prefixKiStepClampedC subs b qStart (Γ := cKiΓ S ℓ) .v2 .v0 = cKi at hkiQ ⊢
    generalize prefixLocalStartClampedC subs b qStart true
      (Γ := cCtlΓ S ℓ) .v2 .v0 = cLoc at hlocT ⊢
    split_ifs <;>
    · dsimp only [Comp.queries] at hkiQ hlocT hprom hsm ⊢
      simp only [hkiQ, hlocT, hprom, hsm]
      rfl
  · have hlocF := hlocQ false
    dsimp only [prefixHandlePostClamped, nI] at hext hsm ⊢
    generalize prefixKiStepClampedC subs b qStart (Γ := cKiΓ S ℓ) .v2 .v0 = cKi at hkiQ ⊢
    generalize prefixLocalStartClampedC subs b qStart false
      (Γ := cCtlΓ S ℓ) .v2 .v0 = cLoc at hlocF ⊢
    split_ifs <;>
    · dsimp only [Comp.queries] at hkiQ hlocF hext hsm ⊢
      simp only [hkiQ, hlocF, hsm]
      omega

private theorem prefixRedClamped_totalQueries₁
    (subs : M3SubprogramsIface ℓ S P C K decT encT)
    (b : SignalPqxdh.QueryBudget) (qStart qInst qep k : ℕ) :
    twoStageTotalQueries₁ (prefixRedClamped subs b qStart qInst qep k)
      (fun _ => 1) (fun _ => 0) = 0 := by
  dsimp only [twoStageTotalQueries₁, prefixRedClamped, Comp.queries]
  rw [(prefixClamped_queries_aux subs b qStart qInst qep k).1]

private theorem prefixRedClamped_totalQueries₂_le
    (subs : M3SubprogramsIface ℓ S P C K decT encT)
    (b : SignalPqxdh.QueryBudget) (qStart qInst qep k qTot : ℕ) :
    twoStageTotalQueries₂ (prefixRedClamped subs b qStart qInst qep k)
      (fun _ => 1) (fun _ => 0) qTot ≤ qTot := by
  have ⟨hpre0, hpost⟩ := prefixClamped_queries_aux subs b qStart qInst qep k
  have hfinP := queries_finishPrefixClampedC (Pt := Pt) (P := P) (C := C) (K := K)
    (decT := decT) (encT := encT) (e2eSessionTargetIface ℓ) qStart b.q_total
    (Γ := [e2eDrvStateTy S ℓ, .bool, .bool]) .v0 .v1 .v2 (fun _ => 1)
  dsimp only [twoStageTotalQueries₂, TwoStageCostedReduction.totalQueries,
    prefixRedClamped, Comp.queries]
  rw [hpre0, hfinP]; simp only [Nat.zero_max, Nat.zero_add, Nat.add_zero]
  exact (Nat.mul_le_mul_left qTot hpost).trans (Nat.mul_one qTot).le

private def clampedKindStepCost (subs : M3SubprogramsIface ℓ S P C K decT encT)
    (b : SignalPqxdh.QueryBudget) (qStart qInst qep : ℕ) : ℕ :=
  let nI := min qStart (min b.q_total S.N_send_tot)
  let nS := min b.q_total S.N_spk_tot
  let qepC := min qep (qInst + 4)
  max (max (subs.drv.kiQueryOkCost b.q_total nI + subs.drv.mirrorCost + 250)
    (subs.drv.prepStartSpkCost nI b.q_total nS b.q_total b.q_total +
      subs.startExt.finishStartSpkCost nI b.q_total nS b.q_total b.q_total + 600))
    (subs.localSm.stepLocalSmCost nI b.q_total b.q_total qInst qepC + 200)

private theorem kindRedClamped_cost_raw (subs : M3SubprogramsIface ℓ S P C K decT encT)
    (b : SignalPqxdh.QueryBudget) (qStart qInst qep : ℕ) :
    let nI := min qStart (min b.q_total S.N_send_tot)
    (kindHandleClamped subs b qStart qInst qep).cost ≤
      clampedKindStepCost subs b qStart qInst qep ∧
    (kindRedClamped subs b qStart qInst qep).init.cost +
      (kindRedClamped subs b qStart qInst qep).finish.cost + 4 ≤
      subs.drv.initKindCost + subs.drv.finishKindCost nI + 30 := by
  let nI := min qStart (min b.q_total S.N_send_tot)
  let nS := min b.q_total S.N_spk_tot
  let qepC := min qep (qInst + 4)
  let Γ1 := Ty.prod (e2eDrvStateTy S ℓ) (sidT S) :: cCtlΓ S ℓ
  let Γ2 := Ty.prod (FinT S.N_id) (FinT S.N_recv) :: Γ1
  have hinit := subs.drv.initKindC_cost (e2eKeyIndTargetIface S ℓ) (Γ := [.unit])
  have hfinE := subs.drv.finishKindE_cost nI (Γ := [e2eDrvStateTy S ℓ, .bool]) .v0 .v1
  have hok := subs.drv.kiQueryOkE_cost b.q_total nI (Γ := cKiΓ S ℓ) .v2 .v0
  have hmir := subs.drv.mirrorE_cost (Γ := keyIndRT :: cKiΓ S ℓ) .v3 .v1 .v0
  have hprep := subs.drv.prepStartSpkE_cost nI b.q_total nS b.q_total b.q_total
    (Γ := Γ1) (.fst .v0) (.snd .v0)
  have hts : (mkTestSessionE (O := e2eOps ℓ P C K decT encT) (Γ := Γ2) (.snd .v1)).cost = 11 := by
    simp [mkTestSessionE, Expr.cost, Expr.v1]
  have hrv : (mkRevealSpkSkE (O := e2eOps ℓ P C K decT encT) (Γ := keyIndRT :: Γ2) .v1).cost =
      14 := by simp [mkRevealSpkSkE, Expr.cost, Expr.v1]
  have hkr : (krIsDrKeyRespE (O := e2eOps ℓ P C K decT encT) (Γ := keyIndRT :: Γ2) .v0).cost =
      19 := by rw [cost_krIsDrKeyRespE]; rfl
  have hbit := cost_drvBitE (O := e2eOps ℓ P C K decT encT) (Γ := cKindStartΓ5 S ℓ) (.fst .v4)
  have hfinS := subs.startExt.finishStartSpkC_cost (e2eKeyIndTargetIface S ℓ)
    nI b.q_total nS b.q_total b.q_total (Γ := cKindStartΓ5 S ℓ)
    (.some (drvBitE (.fst .v4))) (.fst .v4) (.snd .v4) .v2 .v1 .v0
  have hsm := subs.localSm.stepLocalSmC_cost (e2eKeyIndTargetIface S ℓ)
    nI b.q_total b.q_total qInst qepC (Γ := cSmΓ S ℓ) .v1 (.fst .v0) (.snd .v0)
  have hstartCost : (kindStartStepClampedC subs b qStart (Γ := cCtlΓ S ℓ) .v2 .v0).cost ≤
      subs.drv.prepStartSpkCost nI b.q_total nS b.q_total b.q_total +
        subs.startExt.finishStartSpkCost nI b.q_total nS b.q_total b.q_total + 400 := by
    dsimp only [kindStartStepClampedC, Comp.cost, e2eKeyIndTargetIface, E2EUnifBase.cost,
      Expr.cost, Expr.v0, Expr.v1, Expr.v2, Expr.v4, Γ1, Γ2, cCtlΓ, cKindStartΓ5,
      nI, nS] at hprep hts hrv hkr hbit hfinS ⊢
    omega
  refine ⟨?_, ?_⟩
  · dsimp only [kindHandleClamped, clampedKindStepCost, Comp.cost, e2eKeyIndTargetIface,
      Expr.cost, Expr.v0, Expr.v1, Expr.v2, Expr.v3, cKiΓ, cCtlΓ, cSmΓ,
      nI, nS, qepC] at hok hmir hstartCost hsm ⊢
    omega
  · dsimp only [kindRedClamped, Comp.cost, Expr.cost, Expr.v0, Expr.v1, nI] at hinit hfinE ⊢
    omega

private theorem m3_drv_kiQueryOkCost (nPrins qStart : ℕ) :
    (m3Subprograms (Pt := Pt) ℓ S P C K decT encT).drv.kiQueryOkCost nPrins qStart =
      168 * nPrins + 80 * qStart + 680 := rfl
private theorem m3_drv_mirrorCost :
    (m3Subprograms (Pt := Pt) ℓ S P C K decT encT).drv.mirrorCost = 1100 := rfl
private theorem m3_drv_prepStartSpkCost (qStart nPrins nBundles nOpks nSends : ℕ) :
    (m3Subprograms (Pt := Pt) ℓ S P C K decT encT).drv.prepStartSpkCost
      qStart nPrins nBundles nOpks nSends =
      440 * qStart + 300 * nSends + 3300 * nBundles + 155 * nPrins + 160 * nOpks + 308 := rfl

private theorem e2ePerStepWeightedFactor_mono {b₁ b₂ : SignalPqxdh.QueryBudget}
    (hb : b₁.q_total ≤ b₂.q_total) (qStart qInst qep : ℕ) :
    CompositionHaltedWitness.e2ePerStepWeightedFactor S b₁ qStart qInst qep ℓ ≤
      CompositionHaltedWitness.e2ePerStepWeightedFactor S b₂ qStart qInst qep ℓ := by
  dsimp only [CompositionHaltedWitness.e2ePerStepWeightedFactor]
  have h1 : min b₁.q_total S.N_id ≤ min b₂.q_total S.N_id := min_le_min hb le_rfl
  have h2 : min b₁.q_total S.N_spk_tot ≤ min b₂.q_total S.N_spk_tot := min_le_min hb le_rfl
  have h3 : min b₁.q_total S.N_opk_tot ≤ min b₂.q_total S.N_opk_tot := min_le_min hb le_rfl
  have h4 : min b₁.q_total S.N_send_tot ≤ min b₂.q_total S.N_send_tot := min_le_min hb le_rfl
  have h5 : min b₁.q_total S.N_recv_tot ≤ min b₂.q_total S.N_recv_tot := min_le_min hb le_rfl
  have h6 : min qStart (min b₁.q_total S.N_send_tot) ≤
      min qStart (min b₂.q_total S.N_send_tot) := min_le_min le_rfl h4
  generalize min qStart (min b₁.q_total S.N_send_tot) = a0,
    min qStart (min b₂.q_total S.N_send_tot) = b0,
    min b₁.q_total S.N_id = a1, min b₂.q_total S.N_id = b1,
    min b₁.q_total S.N_spk_tot = a2, min b₂.q_total S.N_spk_tot = b2,
    min b₁.q_total S.N_opk_tot = a3, min b₂.q_total S.N_opk_tot = b3,
    min b₁.q_total S.N_send_tot = a4, min b₂.q_total S.N_send_tot = b4,
    min b₁.q_total S.N_recv_tot = a5, min b₂.q_total S.N_recv_tot = b5 at h1 h2 h3 h4 h5 h6 ⊢
  omega

private theorem e2eFreshScanInnerFactor_mono {b₁ b₂ : SignalPqxdh.QueryBudget}
    (hb : b₁.q_total ≤ b₂.q_total) :
    CompositionHaltedWitness.e2eFreshScanInnerFactor S b₁ ≤
      CompositionHaltedWitness.e2eFreshScanInnerFactor S b₂ := by
  dsimp only [CompositionHaltedWitness.e2eFreshScanInnerFactor]; omega

private theorem max_add_le {a b c d : ℕ} (ha : a + c ≤ d) (hb : b + c ≤ d) :
    max a b + c ≤ d := by omega
private theorem add_max_add_le {p a b q r d : ℕ} (ha : p + a + q + r ≤ d)
    (hb : p + b + q + r ≤ d) : p + max a b + q + r ≤ d := by omega

private theorem kindRedClamped_totalCost_le_of_le {b₁ b₂ : SignalPqxdh.QueryBudget}
    (hb : b₁.q_total ≤ b₂.q_total) (qStart qDR qInst qep : ℕ) :
    (kindRedClamped (m3Subprograms (Pt := Pt) ℓ S P C K decT encT) b₁ qStart qInst qep).totalCost
      (b₂.q_total + qStart + qDR) ≤ bhE2ECostBudget S b₂ qStart qDR qInst qep ℓ := by
  have hj := maxForwardJumps_eq
  have hdr := drOracleStepCost_qepC_le ℓ qInst qep
  have ⟨hStepRaw, hEndRaw⟩ :=
    kindRedClamped_cost_raw (m3Subprograms (Pt := Pt) ℓ S P C K decT encT) b₁ qStart qInst qep
  have hStepLeaf :
      clampedKindStepCost (m3Subprograms (Pt := Pt) ℓ S P C K decT encT) b₁ qStart qInst qep +
        64 ≤ 2 ^ 10 * CompositionHaltedWitness.e2ePerStepWeightedFactor S b₂ qStart qInst qep ℓ := by
    refine le_trans ?_ (Nat.mul_le_mul_left _
      (e2ePerStepWeightedFactor_mono (S := S) (ℓ := ℓ) hb qStart qInst qep))
    dsimp only [clampedKindStepCost]
    rw [m3_drv_kiQueryOkCost, m3_drv_mirrorCost, m3_drv_prepStartSpkCost,
      m3Subprograms_startExt_finishStartSpkCost, m3Subprograms_localSm_stepLocalSmCost]
    refine max_add_le (max_add_le ?_ ?_) ?_ <;>
    · dsimp only [finishStartSpkCost, CompositionHaltedWitness.e2ePerStepWeightedFactor]
      generalize min qStart (min b₁.q_total S.N_send_tot) = nI,
        min b₁.q_total S.N_id = m1, min b₁.q_total S.N_spk_tot = m2,
        min b₁.q_total S.N_opk_tot = m3, min b₁.q_total S.N_send_tot = m4,
        min b₁.q_total S.N_recv_tot = m5
      omega
  have hEndLeaf :
      (m3Subprograms (Pt := Pt) ℓ S P C K decT encT).drv.initKindCost +
        (m3Subprograms (Pt := Pt) ℓ S P C K decT encT).drv.finishKindCost
          (min qStart (min b₁.q_total S.N_send_tot)) + 30 ≤
      2 ^ 10 * CompositionHaltedWitness.e2ePerStepWeightedFactor S b₂ qStart qInst qep ℓ := by
    refine le_trans ?_ (Nat.mul_le_mul_left _
      (e2ePerStepWeightedFactor_mono (S := S) (ℓ := ℓ) hb qStart qInst qep))
    dsimp only [m3Subprograms, drvStateGuardFreshIface, finishKindCost, drvWonCost,
      CompositionHaltedWitness.e2ePerStepWeightedFactor]
    omega
  have hcc : (e2eTargetGameCodec S ℓ).codecCost ≤ 64 := by
    dsimp [e2eTargetGameCodec, e2eGameCodec]; omega
  have hStepW : max 1 ((kindHandleClamped (m3Subprograms (Pt := Pt) ℓ S P C K decT encT)
      b₁ qStart qInst qep).cost + (e2eTargetGameCodec S ℓ).codecCost) ≤
      2 ^ 10 * CompositionHaltedWitness.e2ePerStepWeightedFactor S b₂ qStart qInst qep ℓ :=
    Nat.max_le.mpr
      ⟨by dsimp only [CompositionHaltedWitness.e2ePerStepWeightedFactor]; omega,
        (Nat.add_le_add hStepRaw hcc).trans hStepLeaf⟩
  have hTotal := totalCost_le_bhE2ECostBudget_of_step_endpoint S b₂ qStart qDR qInst qep ℓ
    (b₂.q_total + qStart + qDR) _ _ le_rfl (hEndRaw.trans (hEndLeaf.trans (Nat.le_add_right _ _)))
    hStepW
  exact (show _ ≤ _ by dsimp only [CostedReduction.totalCost, kindRedClamped]; omega).trans hTotal

private def clampedPrefixStepCost (subs : M3SubprogramsIface ℓ S P C K decT encT)
    (b : SignalPqxdh.QueryBudget) (qStart qInst qep : ℕ) : ℕ :=
  let nI := min qStart (min b.q_total S.N_send_tot)
  let nS := min b.q_total S.N_spk_tot
  let qepC := min qep (qInst + 4)
  max (max (max
      (subs.drv.kiQueryOkCost b.q_total nI + pqxdh1KeyRealStepClampedCost S b.q_total +
        subs.drv.mirrorCost + 250)
      (subs.drv.prepStartSpkCost nI b.q_total nS b.q_total b.q_total +
        pqxdhTestStepCost S b.q_total + pqxdhRevealSpkStepCost S b.q_total +
        subs.startExt.finishStartSpkCost nI b.q_total nS b.q_total b.q_total +
        2 * nI + subs.startExt.promoteSlotKCost nI + 600))
      (subs.localSm.stepLocalSmCost nI b.q_total b.q_total qInst qepC + 200))
    (2 * nI + max (subs.startExt.extSmStepCost nI b.q_total b.q_total + 150)
      (subs.localSm.stepLocalSmCost nI b.q_total b.q_total qInst qepC + 150) + 150)

private theorem prefixRedClamped_cost_raw (subs : M3SubprogramsIface ℓ S P C K decT encT)
    (b : SignalPqxdh.QueryBudget) (qStart qInst qep k : ℕ) :
    max (prefixHandlePreClamped subs b qStart qInst qep k).cost
        (prefixHandlePostClamped subs b qStart qInst qep k).cost ≤
      clampedPrefixStepCost subs b qStart qInst qep ∧
    (prefixRedClamped subs b qStart qInst qep k).init.cost +
      max (prefixRedClamped subs b qStart qInst qep k).chDone.cost
        (prefixRedClamped subs b qStart qInst qep k).resume.cost +
      (prefixRedClamped subs b qStart qInst qep k).finish.cost + 8 ≤
      subs.drv.emptyDrvStateCost + finishPrefixClampedCost S qStart b.q_total + 250 := by
  let nI := min qStart (min b.q_total S.N_send_tot)
  let nS := min b.q_total S.N_spk_tot
  let qepC := min qep (qInst + 4)
  have hkiCost : (prefixKiStepClampedC subs b qStart (Γ := cKiΓ S ℓ) .v2 .v0).cost ≤
      subs.drv.kiQueryOkCost b.q_total nI + pqxdh1KeyRealStepClampedCost S b.q_total +
        subs.drv.mirrorCost + 150 := by
    let Γ1 := Ty.prod (e2eDrvStateTy S ℓ) (keyIndQT S) :: cKiΓ S ℓ
    have hok := subs.drv.kiQueryOkE_cost b.q_total nI (Γ := Γ1) (.fst .v0) (.snd .v0)
    have hstep := pqxdh1KeyRealStepClampedC_cost (Pt := Pt) ℓ S P C K decT encT
      (e2eSessionTargetIface ℓ) b.q_total (Γ := Γ1) (drvStE (.fst .v0)) (.snd .v0)
    have hst := cost_drvStE (O := e2eOps ℓ P C K decT encT) (Γ := Γ1) (.fst .v0)
    have hset := cost_drvSetStE (O := e2eOps ℓ P C K decT encT)
      (Γ := Ty.prod keyIndRT (e2eKeyIndStateTy ℓ S) :: Γ1) (.fst .v1) (.snd .v0)
    have hmir := subs.drv.mirrorE_cost
      (Γ := Ty.prod keyIndRT (e2eKeyIndStateTy ℓ S) :: Γ1)
      (drvSetStE (.fst .v1) (.snd .v0)) (.snd .v1) (.fst .v0)
    dsimp only [prefixKiStepClampedC, Γ1, nI] at hok hstep hst hset hmir ⊢
    generalize pqxdh1KeyRealStepClampedC ℓ S P C K decT encT (e2eSessionTargetIface ℓ)
      b.q_total (drvStE (.fst .v0)) (.snd .v0) = cStep at hstep ⊢
    dsimp only [Comp.cost, Expr.cost, Expr.v0, Expr.v1, Expr.v2,
      cKiΓ] at hok hstep hst hset hmir ⊢
    omega
  have hlocCost : ∀ bm : Bool,
      (prefixLocalStartClampedC subs b qStart bm (Γ := cCtlΓ S ℓ) .v2 .v0).cost ≤
        subs.drv.prepStartSpkCost nI b.q_total nS b.q_total b.q_total +
          pqxdhTestStepCost S b.q_total + pqxdhRevealSpkStepCost S b.q_total +
          subs.startExt.finishStartSpkCost nI b.q_total nS b.q_total b.q_total + 450 :=
      fun bm => by
    let Γ1 := Ty.prod (e2eDrvStateTy S ℓ) (sidT S) :: cCtlΓ S ℓ
    let Γ2 := Ty.prod (FinT S.N_id) (FinT S.N_recv) :: Γ1
    let Γ3 := Ty.prod keyIndRT (e2eKeyIndStateTy ℓ S) :: Γ2
    have hprep := subs.drv.prepStartSpkE_cost nI b.q_total nS b.q_total b.q_total
      (Γ := Γ1) (.fst .v0) (.snd .v0)
    have hst1 := cost_drvStE (O := e2eOps ℓ P C K decT encT) (Γ := Γ2) (.fst .v1)
    have hts := pqxdhTestStepC_cost (Pt := Pt) ℓ S P C K decT encT
      (e2eSessionTargetIface ℓ) b.q_total (Γ := Γ2) (drvStE (.fst .v1)) (.snd .v1)
    have hrv := pqxdhRevealSpkStepC_cost (Pt := Pt) ℓ S P C K decT encT
      (e2eSessionTargetIface ℓ) b.q_total (Γ := Γ3) (.snd .v0) (.fst .v1) (.snd .v1)
    have hkr : (krIsDrKeyRespE (O := e2eOps ℓ P C K decT encT) (Γ := Γ3) (.fst .v0)).cost =
        20 := by rw [cost_krIsDrKeyRespE]; rfl
    have hsetFail := cost_drvSetStE (O := e2eOps ℓ P C K decT encT)
      (Γ := Γ3) (.fst .v2) (.snd .v0)
    have hset := cost_drvSetStE (O := e2eOps ℓ P C K decT encT)
      (Γ := cPrefStartΓ5 S ℓ) (.fst .v4) (.snd .v1)
    have hfin := subs.startExt.finishStartSpkC_cost (e2eSessionTargetIface ℓ)
      nI b.q_total nS b.q_total b.q_total (Γ := cPrefStartΓ5 S ℓ)
      (.some (.bool bm)) (drvSetStE (.fst .v4) (.snd .v1)) (.snd .v4) (.fst .v2) (.fst .v1) .v0
    dsimp only [prefixLocalStartClampedC, Γ1, Γ2, Γ3, cPrefStartΓ5,
      nI, nS] at hprep hst1 hts hrv hkr hsetFail hset hfin ⊢
    generalize pqxdhTestStepC ℓ S P C K decT encT (e2eSessionTargetIface ℓ) b.q_total
      (drvStE (.fst .v1)) (.snd .v1) = cTs at hts ⊢
    generalize pqxdhRevealSpkStepC ℓ S P C K decT encT (e2eSessionTargetIface ℓ) b.q_total
      (.snd .v0) (.fst .v1) (.snd .v1) = cRv at hrv ⊢
    dsimp only [Comp.cost, E2EUnifBase.cost, Expr.cost, Expr.v0, Expr.v1, Expr.v2, Expr.v4,
      cCtlΓ] at hprep hst1 hts hrv hkr hsetFail hset hfin ⊢
    omega
  have hprom := subs.startExt.promoteSlotKC_cost (e2eSessionTargetIface ℓ) nI
    (Γ := Ty.prod (.opt .nat) (e2eDrvStateTy S ℓ) :: cCtlΓ S ℓ) (.nat k) (.fst .v0) (.snd .v0)
  have hext := subs.startExt.extSmStepC_cost nI b.q_total b.q_total
    (Γ := cSmΓ S ℓ) (.nat k) .v1 (.snd .v0)
  have hsm := subs.localSm.stepLocalSmC_cost (e2eSessionTargetIface ℓ)
    nI b.q_total b.q_total qInst qepC (Γ := cSmΓ S ℓ) .v1 (.fst .v0) (.snd .v0)
  refine ⟨Nat.max_le.mpr ⟨?_, ?_⟩, ?_⟩
  · have hlocT := hlocCost true
    dsimp only [prefixHandlePreClamped, clampedPrefixStepCost,
      nI, nS, qepC] at hkiCost hlocT hprom hsm ⊢
    apply le_max_of_le_left
    generalize prefixKiStepClampedC subs b qStart (Γ := cKiΓ S ℓ) .v2 .v0 = cKi at hkiCost ⊢
    generalize prefixLocalStartClampedC subs b qStart true
      (Γ := cCtlΓ S ℓ) .v2 .v0 = cLoc at hlocT ⊢
    generalize subs.startExt.promoteSlotKC (e2eSessionTargetIface ℓ)
      (min qStart (min b.q_total S.N_send_tot))
      (Γ := Ty.prod (.opt .nat) (e2eDrvStateTy S ℓ) :: cCtlΓ S ℓ)
      (.nat k) (.fst .v0) (.snd .v0) = cProm at hprom ⊢
    generalize subs.localSm.stepLocalSmC (e2eSessionTargetIface ℓ)
      (min qStart (min b.q_total S.N_send_tot)) b.q_total b.q_total qInst (min qep (qInst + 4))
      (Γ := cSmΓ S ℓ) .v1 (.fst .v0) (.snd .v0) = cSm at hsm ⊢
    split_ifs with hk
    · have hk_bits : bits k ≤ min qStart (min b.q_total S.N_send_tot) := (bits_le_succ k).trans hk
      dsimp only [Comp.cost, Expr.cost, Expr.v0, Expr.v1, Expr.v2,
        cKiΓ, cCtlΓ, cSmΓ] at hprom hsm ⊢
      omega
    · dsimp only [Comp.cost, Expr.cost, Expr.v0, Expr.v1, Expr.v2, cKiΓ, cCtlΓ, cSmΓ] at hsm ⊢
      omega
  · have hlocF := hlocCost false
    dsimp only [prefixHandlePostClamped, clampedPrefixStepCost,
      nI, nS, qepC] at hkiCost hlocF hext hsm ⊢
    generalize prefixKiStepClampedC subs b qStart (Γ := cKiΓ S ℓ) .v2 .v0 = cKi at hkiCost ⊢
    generalize prefixLocalStartClampedC subs b qStart false
      (Γ := cCtlΓ S ℓ) .v2 .v0 = cLoc at hlocF ⊢
    generalize subs.startExt.extSmStepC (min qStart (min b.q_total S.N_send_tot))
      b.q_total b.q_total (Γ := cSmΓ S ℓ) (.nat k) .v1 (.snd .v0) = cExt at hext ⊢
    generalize subs.localSm.stepLocalSmC (e2eSessionTargetIface ℓ)
      (min qStart (min b.q_total S.N_send_tot)) b.q_total b.q_total qInst (min qep (qInst + 4))
      (Γ := cSmΓ S ℓ) .v1 (.fst .v0) (.snd .v0) = cSm at hsm ⊢
    split_ifs with hk
    · have hk_bits : bits k ≤ min qStart (min b.q_total S.N_send_tot) := (bits_le_succ k).trans hk
      dsimp only [Comp.cost, Expr.cost, Expr.v0, Expr.v1, Expr.v2,
        cKiΓ, cCtlΓ, cSmΓ] at hext hsm ⊢
      omega
    · dsimp only [Comp.cost, Expr.cost, Expr.v0, Expr.v1, Expr.v2, cKiΓ, cCtlΓ, cSmΓ] at hsm ⊢
      apply le_max_of_le_left; omega
  · have hempty := subs.drv.emptyDrvStateE_cost (Γ := [.unit]) (.bool false)
    have hch : (defaultPrefixCtxE (ℓ := ℓ) (P := P) (C := C) (K := K)
        (decT := decT) (encT := encT) (Γ := [e2eDrvStateTy S ℓ, .bool])).cost = 137 := by
      simp [defaultPrefixCtxE, Expr.cost, cost_e2ePureOp, E2EPureOp.cost]
    have hres := cost_drvSetBitE (O := e2eOps ℓ P C K decT encT)
      (Γ := [e2eDrvStateTy S ℓ, .opt .nat, .bool]) .v0 .v2
    have hfinP := cost_finishPrefixClampedC (Pt := Pt) (P := P) (C := C) (K := K)
      (decT := decT) (encT := encT) (e2eSessionTargetIface ℓ) qStart b.q_total
      (Γ := [e2eDrvStateTy S ℓ, .bool, .bool]) .v0 .v1 .v2
    dsimp only [prefixRedClamped]
    generalize finishPrefixClampedC (Pt := Pt) (e2eSessionTargetIface ℓ) qStart b.q_total
      (Γ := [e2eDrvStateTy S ℓ, .bool, .bool]) .v0 .v1 .v2 = cFin at hfinP ⊢
    generalize defaultPrefixCtxE (ℓ := ℓ) (P := P) (C := C) (K := K)
      (decT := decT) (encT := encT) (Γ := [e2eDrvStateTy S ℓ, .bool]) = eCh at hch ⊢
    dsimp only [Comp.cost, Expr.cost, Expr.v0, Expr.v1, Expr.v2] at hempty hres hfinP ⊢
    omega

private theorem prefixRedClamped_totalCost_le_of_le {b₁ b₂ : SignalPqxdh.QueryBudget}
    (hb : b₁.q_total ≤ b₂.q_total) (qStart qDR qInst qep k : ℕ) :
    (prefixRedClamped (m3Subprograms (Pt := Pt) ℓ S P C K decT encT)
        b₁ qStart qInst qep k).totalCost (b₂.q_total + qStart + qDR) ≤
      bhE2ECostBudget S b₂ qStart qDR qInst qep ℓ := by
  have hj := maxForwardJumps_eq
  have hdr := drOracleStepCost_qepC_le ℓ qInst qep
  have ⟨hStepRaw, hEndRaw⟩ :=
    prefixRedClamped_cost_raw (m3Subprograms (Pt := Pt) ℓ S P C K decT encT) b₁ qStart qInst qep k
  have hStepLeaf :
      clampedPrefixStepCost (m3Subprograms (Pt := Pt) ℓ S P C K decT encT) b₁ qStart qInst qep +
        64 ≤ 2 ^ 10 * CompositionHaltedWitness.e2ePerStepWeightedFactor S b₂ qStart qInst qep ℓ := by
    refine le_trans ?_ (Nat.mul_le_mul_left _
      (e2ePerStepWeightedFactor_mono (S := S) (ℓ := ℓ) hb qStart qInst qep))
    dsimp only [clampedPrefixStepCost]
    rw [m3_drv_kiQueryOkCost, m3_drv_mirrorCost, m3_drv_prepStartSpkCost,
      m3Subprograms_startExt_finishStartSpkCost, m3Subprograms_startExt_promoteSlotKCost,
      m3Subprograms_startExt_extSmStepCost, m3Subprograms_localSm_stepLocalSmCost]
    refine max_add_le (max_add_le (max_add_le ?_ ?_) ?_) (add_max_add_le ?_ ?_) <;>
    · dsimp only [pqxdh1KeyRealStepClampedCost, pqxdhTestStepCost, pqxdhRevealSpkStepCost,
        finishStartSpkCost, promoteSlotKCost, extSmStepCost,
        CompositionHaltedWitness.e2ePerStepWeightedFactor]
      generalize min qStart (min b₁.q_total S.N_send_tot) = nI,
        min b₁.q_total S.N_id = m1, min b₁.q_total S.N_spk_tot = m2,
        min b₁.q_total S.N_opk_tot = m3, min b₁.q_total S.N_send_tot = m4,
        min b₁.q_total S.N_recv_tot = m5
      omega
  have hEndLeaf :
      (m3Subprograms (Pt := Pt) ℓ S P C K decT encT).drv.emptyDrvStateCost +
        finishPrefixClampedCost S qStart b₁.q_total + 250 ≤
      2 ^ 10 * CompositionHaltedWitness.e2ePerStepWeightedFactor S b₂ qStart qInst qep ℓ +
        2 ^ 13 * min qStart (min b₂.q_total S.N_send_tot) *
          CompositionHaltedWitness.e2eFreshScanInnerFactor S b₂ := by
    let nI := min qStart (min b₁.q_total S.N_send_tot)
    set F := CompositionHaltedWitness.e2eFreshScanInnerFactor S b₁
    have hScanMul :
        nI * initStillFreshStepCost (min b₁.q_total S.N_id) (min b₁.q_total S.N_spk_tot)
          (min b₁.q_total S.N_recv_tot) ≤ 2 ^ 13 * nI * F :=
      (Nat.mul_le_mul_left nI (show initStillFreshStepCost (min b₁.q_total S.N_id)
          (min b₁.q_total S.N_spk_tot) (min b₁.q_total S.N_recv_tot) ≤ 2 ^ 13 * F by
        dsimp only [initStillFreshStepCost, F,
          CompositionHaltedWitness.e2eFreshScanInnerFactor]
        omega)).trans_eq (by ring)
    have h1 :
        (m3Subprograms (Pt := Pt) ℓ S P C K decT encT).drv.emptyDrvStateCost +
          finishPrefixClampedCost S qStart b₁.q_total + 250 ≤
        2 ^ 10 * CompositionHaltedWitness.e2ePerStepWeightedFactor S b₁ qStart qInst qep ℓ +
          2 ^ 13 * nI * F := by
      dsimp only [m3Subprograms, drvStateGuardFreshIface, finishPrefixClampedCost, drvWonCost,
        CompositionHaltedWitness.e2ePerStepWeightedFactor, nI] at hScanMul ⊢
      omega
    exact h1.trans (Nat.add_le_add
      (Nat.mul_le_mul_left _ (e2ePerStepWeightedFactor_mono (S := S) (ℓ := ℓ) hb qStart qInst qep))
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by dsimp only [nI]; omega))
        (e2eFreshScanInnerFactor_mono (S := S) hb)))
  have hcc : (e2eTargetGameCodec S ℓ).codecCost ≤ 64 := by
    dsimp [e2eTargetGameCodec, e2eGameCodec]; omega
  have hStepW : max 1
      (max (prefixHandlePreClamped (m3Subprograms (Pt := Pt) ℓ S P C K decT encT)
            b₁ qStart qInst qep k).cost
          (prefixHandlePostClamped (m3Subprograms (Pt := Pt) ℓ S P C K decT encT)
            b₁ qStart qInst qep k).cost + (e2eTargetGameCodec S ℓ).codecCost) ≤
      2 ^ 10 * CompositionHaltedWitness.e2ePerStepWeightedFactor S b₂ qStart qInst qep ℓ :=
    Nat.max_le.mpr
      ⟨by dsimp only [CompositionHaltedWitness.e2ePerStepWeightedFactor]; omega,
        (Nat.add_le_add hStepRaw hcc).trans hStepLeaf⟩
  have hTotal := totalCost_le_bhE2ECostBudget_of_step_endpoint S b₂ qStart qDR qInst qep ℓ
    (b₂.q_total + qStart + qDR) _ _ le_rfl (hEndRaw.trans hEndLeaf) hStepW
  exact (show _ ≤ _ by
    dsimp only [TwoStageCostedReduction.totalCost, prefixRedClamped]; omega).trans hTotal

private theorem kindRedClamped_size_le_of_le {b₁ b₂ : SignalPqxdh.QueryBudget}
    (hb : b₁.q_total ≤ b₂.q_total) (qStart qDR qInst qep : ℕ) :
    (kindRedClamped (m3Subprograms (Pt := Pt) ℓ S P C K decT encT) b₁ qStart qInst qep).size ≤
      reductionSizeBudget + 2 ^ 12 * bits (bhE2ECostBudget S b₂ qStart qDR qInst qep ℓ) := by
  let subs := m3Subprograms (Pt := Pt) ℓ S P C K decT encT
  let sz := m3SubprogramsSize (Pt := Pt) ℓ S P C K decT encT
  let nI := min qStart (min b₁.q_total S.N_send_tot)
  let nS := min b₁.q_total S.N_spk_tot
  let qepC := min qep (qInst + 4)
  let Γ1 := Ty.prod (e2eDrvStateTy S ℓ) (sidT S) :: cCtlΓ S ℓ
  let Γ2 := Ty.prod (FinT S.N_id) (FinT S.N_recv) :: Γ1
  have hinit := sz.initKindC_size (e2eKeyIndTargetIface S ℓ) (Γ := [.unit])
  have hfinE := sz.finishKindE_size nI (Γ := [e2eDrvStateTy S ℓ, .bool]) .v0 .v1
  have hok := sz.kiQueryOkE_size b₁.q_total nI (Γ := cKiΓ S ℓ) .v2 .v0
  have hmir := sz.mirrorE_size (Γ := keyIndRT :: cKiΓ S ℓ) .v3 .v1 .v0
  have hprep := sz.prepStartSpkE_size nI b₁.q_total nS b₁.q_total b₁.q_total
    (Γ := Γ1) (.fst .v0) (.snd .v0)
  have hts := size_mkTestSessionE (O := e2eOps ℓ P C K decT encT) (Γ := Γ2) (.snd .v1)
  have hrv := size_mkRevealSpkSkE (O := e2eOps ℓ P C K decT encT) (Γ := keyIndRT :: Γ2) .v1
  have hkr : (krIsDrKeyRespE (O := e2eOps ℓ P C K decT encT) (Γ := keyIndRT :: Γ2) .v0).size =
      28 := by rw [size_krIsDrKeyRespE]; rfl
  have hbit := size_drvBitE (O := e2eOps ℓ P C K decT encT) (Γ := cKindStartΓ5 S ℓ) (.fst .v4)
  have hfinS := sz.finishStartSpkC_size (e2eKeyIndTargetIface S ℓ)
    nI b₁.q_total nS b₁.q_total b₁.q_total (Γ := cKindStartΓ5 S ℓ)
    (.some (drvBitE (.fst .v4))) (.fst .v4) (.snd .v4) .v2 .v1 .v0
  have hsm := sz.stepLocalSmC_size (e2eKeyIndTargetIface S ℓ)
    nI b₁.q_total b₁.q_total qInst qepC (Γ := cSmΓ S ℓ) .v1 (.fst .v0) (.snd .v0)
  have hraw : (kindRedClamped subs b₁ qStart qInst qep).size ≤
      sz.initKindSize + sz.finishKindSize nI + sz.kiQueryOkSize b₁.q_total nI + sz.mirrorSize +
        sz.prepStartSpkSize nI b₁.q_total nS b₁.q_total b₁.q_total +
        sz.finishStartSpkSize nI b₁.q_total nS b₁.q_total b₁.q_total +
        sz.stepLocalSmSize nI b₁.q_total b₁.q_total qInst qepC + 300 := by
    dsimp only [CostedReduction.size, kindRedClamped, kindHandleClamped, kindStartStepClampedC,
      Comp.size, Expr.size, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Γ1, Γ2, cKiΓ, cCtlΓ,
      cSmΓ, cKindStartΓ5, subs, nI, nS, qepC]
      at hinit hfinE hok hmir hprep hts hrv hkr hbit hfinS hsm ⊢
    omega
  have hp := params_bits_le_budget S b₁ qStart qDR qInst qep ℓ
  have hqepC := bits_qepC_le_budget S b₁ qStart qDR qInst qep ℓ
  have hqInst : bits qInst ≤ bits (bhE2ECostBudget S b₁ qStart qDR qInst qep ℓ) :=
    (bits_mono (Nat.le_succ _)).trans hp.2.2.2.1
  have h1 : (kindRedClamped subs b₁ qStart qInst qep).size ≤
      reductionSizeBudget + 2 ^ 12 * bits (bhE2ECostBudget S b₁ qStart qDR qInst qep ℓ) :=
    hraw.trans (size_le_budget_of_log_cost (C₀ := 100000) (C₁ := 200) (by decide) (by decide)
      (by dsimp only [sz, m3SubprogramsSize, stepLocalSmSize, nI, nS, qepC]; omega))
  exact h1.trans (Nat.add_le_add_left
    (Nat.mul_le_mul_left _ (bits_mono (bhE2ECostBudget_mono_qTotal S hb qStart qDR qInst qep ℓ))) _)

private theorem prefixRedClamped_size_le_of_le {b₁ b₂ : SignalPqxdh.QueryBudget}
    (hb : b₁.q_total ≤ b₂.q_total) (qStart qDR qInst qep k : ℕ) :
    (prefixRedClamped (m3Subprograms (Pt := Pt) ℓ S P C K decT encT)
        b₁ qStart qInst qep k).size ≤
      reductionSizeBudget + 2 ^ 12 * bits (bhE2ECostBudget S b₂ qStart qDR qInst qep ℓ) := by
  let subs := m3Subprograms (Pt := Pt) ℓ S P C K decT encT
  let sz := m3SubprogramsSize (Pt := Pt) ℓ S P C K decT encT
  let nI := min qStart (min b₁.q_total S.N_send_tot)
  let nS := min b₁.q_total S.N_spk_tot
  let qepC := min qep (qInst + 4)
  have hempty := sz.emptyDrvStateE_size (Γ := [.unit]) (.bool false)
  have hch := size_defaultPrefixCtxE (ℓ := ℓ) (P := P) (C := C) (K := K)
    (decT := decT) (encT := encT) (Γ := [e2eDrvStateTy S ℓ, .bool])
  have hres := size_drvSetBitE (O := e2eOps ℓ P C K decT encT)
    (Γ := [e2eDrvStateTy S ℓ, .opt .nat, .bool]) .v0 .v2
  have hfinP := size_finishPrefixClampedC (Pt := Pt) (P := P) (C := C) (K := K)
    (decT := decT) (encT := encT) (e2eSessionTargetIface ℓ) qStart b₁.q_total
    (Γ := [e2eDrvStateTy S ℓ, .bool, .bool]) .v0 .v1 .v2
  have hkiSz : (prefixKiStepClampedC subs b₁ qStart (Γ := cKiΓ S ℓ) .v2 .v0).size ≤
      sz.kiQueryOkSize b₁.q_total nI + pqxdh1KeyRealStepClampedSize S b₁.q_total +
        sz.mirrorSize + 200 := by
    let Γ1 := Ty.prod (e2eDrvStateTy S ℓ) (keyIndQT S) :: cKiΓ S ℓ
    have hok := sz.kiQueryOkE_size b₁.q_total nI (Γ := Γ1) (.fst .v0) (.snd .v0)
    have hstep := size_pqxdh1KeyRealStepClampedC (Pt := Pt) ℓ S P C K decT encT
      (e2eSessionTargetIface ℓ) b₁.q_total (Γ := Γ1) (drvStE (.fst .v0)) (.snd .v0)
    have hst := size_drvStE (O := e2eOps ℓ P C K decT encT) (Γ := Γ1) (.fst .v0)
    have hset := size_drvSetStE (O := e2eOps ℓ P C K decT encT)
      (Γ := Ty.prod keyIndRT (e2eKeyIndStateTy ℓ S) :: Γ1) (.fst .v1) (.snd .v0)
    have hmir := sz.mirrorE_size (Γ := Ty.prod keyIndRT (e2eKeyIndStateTy ℓ S) :: Γ1)
      (drvSetStE (.fst .v1) (.snd .v0)) (.snd .v1) (.fst .v0)
    dsimp only [prefixKiStepClampedC, Γ1, subs, nI] at hok hstep hst hset hmir ⊢
    generalize pqxdh1KeyRealStepClampedC ℓ S P C K decT encT (e2eSessionTargetIface ℓ)
      b₁.q_total (drvStE (.fst .v0)) (.snd .v0) = cStep at hstep ⊢
    dsimp only [Comp.size, Expr.size, Expr.v0, Expr.v1, Expr.v2,
      cKiΓ] at hok hstep hst hset hmir ⊢
    omega
  have hlocSz : ∀ bm : Bool,
      (prefixLocalStartClampedC subs b₁ qStart bm (Γ := cCtlΓ S ℓ) .v2 .v0).size ≤
        sz.prepStartSpkSize nI b₁.q_total nS b₁.q_total b₁.q_total +
          pqxdhTestStepSize S b₁.q_total + pqxdhRevealSpkStepSize S b₁.q_total +
          sz.finishStartSpkSize nI b₁.q_total nS b₁.q_total b₁.q_total + 320 := fun bm => by
    let Γ1 := Ty.prod (e2eDrvStateTy S ℓ) (sidT S) :: cCtlΓ S ℓ
    let Γ2 := Ty.prod (FinT S.N_id) (FinT S.N_recv) :: Γ1
    let Γ3 := Ty.prod keyIndRT (e2eKeyIndStateTy ℓ S) :: Γ2
    have hprep := sz.prepStartSpkE_size nI b₁.q_total nS b₁.q_total b₁.q_total
      (Γ := Γ1) (.fst .v0) (.snd .v0)
    have hst1 := size_drvStE (O := e2eOps ℓ P C K decT encT) (Γ := Γ2) (.fst .v1)
    have hts := size_pqxdhTestStepC (Pt := Pt) ℓ S P C K decT encT
      (e2eSessionTargetIface ℓ) b₁.q_total (Γ := Γ2) (drvStE (.fst .v1)) (.snd .v1)
    have hrv := size_pqxdhRevealSpkStepC (Pt := Pt) ℓ S P C K decT encT
      (e2eSessionTargetIface ℓ) b₁.q_total (Γ := Γ3) (.snd .v0) (.fst .v1) (.snd .v1)
    have hkr : (krIsDrKeyRespE (O := e2eOps ℓ P C K decT encT) (Γ := Γ3) (.fst .v0)).size =
        29 := by rw [size_krIsDrKeyRespE]; rfl
    have hsetFail := size_drvSetStE (O := e2eOps ℓ P C K decT encT)
      (Γ := Γ3) (.fst .v2) (.snd .v0)
    have hset := size_drvSetStE (O := e2eOps ℓ P C K decT encT)
      (Γ := cPrefStartΓ5 S ℓ) (.fst .v4) (.snd .v1)
    have hfin := sz.finishStartSpkC_size (e2eSessionTargetIface ℓ)
      nI b₁.q_total nS b₁.q_total b₁.q_total (Γ := cPrefStartΓ5 S ℓ)
      (.some (.bool bm)) (drvSetStE (.fst .v4) (.snd .v1)) (.snd .v4) (.fst .v2) (.fst .v1) .v0
    dsimp only [prefixLocalStartClampedC, Γ1, Γ2, Γ3, cPrefStartΓ5, subs,
      nI, nS] at hprep hst1 hts hrv hkr hsetFail hset hfin ⊢
    generalize pqxdhTestStepC ℓ S P C K decT encT (e2eSessionTargetIface ℓ) b₁.q_total
      (drvStE (.fst .v1)) (.snd .v1) = cTs at hts ⊢
    generalize pqxdhRevealSpkStepC ℓ S P C K decT encT (e2eSessionTargetIface ℓ) b₁.q_total
      (.snd .v0) (.fst .v1) (.snd .v1) = cRv at hrv ⊢
    dsimp only [Comp.size, Expr.size, Expr.v0, Expr.v1, Expr.v2, Expr.v4,
      cCtlΓ] at hprep hst1 hts hrv hkr hsetFail hset hfin ⊢
    omega
  have hlocT := hlocSz true
  have hlocF := hlocSz false
  have hprom := sz.promoteSlotKC_size (e2eSessionTargetIface ℓ) nI
    (Γ := Ty.prod (.opt .nat) (e2eDrvStateTy S ℓ) :: cCtlΓ S ℓ) (.nat k) (.fst .v0) (.snd .v0)
  have hext := sz.extSmStepC_size nI b₁.q_total b₁.q_total
    (Γ := cSmΓ S ℓ) (.nat k) .v1 (.snd .v0)
  have hsm := sz.stepLocalSmC_size (e2eSessionTargetIface ℓ)
    nI b₁.q_total b₁.q_total qInst qepC (Γ := cSmΓ S ℓ) .v1 (.fst .v0) (.snd .v0)
  have hraw : (prefixRedClamped subs b₁ qStart qInst qep k).size ≤
      sz.emptyDrvStateSize + finishPrefixClampedSize S qStart b₁.q_total +
        2 * (sz.kiQueryOkSize b₁.q_total nI + pqxdh1KeyRealStepClampedSize S b₁.q_total +
          sz.mirrorSize + 200) +
        2 * (sz.prepStartSpkSize nI b₁.q_total nS b₁.q_total b₁.q_total +
          pqxdhTestStepSize S b₁.q_total + pqxdhRevealSpkStepSize S b₁.q_total +
          sz.finishStartSpkSize nI b₁.q_total nS b₁.q_total b₁.q_total + 320) +
        sz.promoteSlotKSize nI + sz.extSmStepSize nI b₁.q_total b₁.q_total +
        2 * sz.stepLocalSmSize nI b₁.q_total b₁.q_total qInst qepC + 3 * bits nI + 1200 := by
    dsimp only [TwoStageCostedReduction.size, prefixRedClamped, prefixHandlePreClamped,
      prefixHandlePostClamped, nI] at hempty hch hres hfinP hkiSz hlocT hlocF hprom hext hsm ⊢
    generalize finishPrefixClampedC (Pt := Pt) (e2eSessionTargetIface ℓ) qStart b₁.q_total
      (Γ := [e2eDrvStateTy S ℓ, .bool, .bool]) .v0 .v1 .v2 = cFin at hfinP ⊢
    generalize defaultPrefixCtxE (ℓ := ℓ) (P := P) (C := C) (K := K)
      (decT := decT) (encT := encT) (Γ := [e2eDrvStateTy S ℓ, .bool]) = eCh at hch ⊢
    generalize prefixKiStepClampedC subs b₁ qStart (Γ := cKiΓ S ℓ) .v2 .v0 = cKi at hkiSz ⊢
    generalize prefixLocalStartClampedC subs b₁ qStart true
      (Γ := cCtlΓ S ℓ) .v2 .v0 = cLocT at hlocT ⊢
    generalize prefixLocalStartClampedC subs b₁ qStart false
      (Γ := cCtlΓ S ℓ) .v2 .v0 = cLocF at hlocF ⊢
    dsimp only [subs] at hempty hprom hext hsm ⊢
    split_ifs with hk
    · have hkb : bits k ≤ bits (min qStart (min b₁.q_total S.N_send_tot)) :=
        bits_mono (Nat.le_of_lt hk)
      dsimp only [Comp.size, Expr.size, Expr.v0, Expr.v1, Expr.v2, cKiΓ, cCtlΓ, cSmΓ,
        nI, nS, qepC] at hempty hch hres hfinP hkiSz hlocT hlocF hprom hext hsm hkb ⊢
      omega
    · dsimp only [Comp.size, Expr.size, Expr.v0, Expr.v1, Expr.v2, cKiΓ, cCtlΓ, cSmΓ,
        nI, nS, qepC] at hempty hch hres hfinP hkiSz hlocT hlocF hsm ⊢
      omega
  have hp := params_bits_le_budget S b₁ qStart qDR qInst qep ℓ
  have hqepC := bits_qepC_le_budget S b₁ qStart qDR qInst qep ℓ
  set B₁ := bhE2ECostBudget S b₁ qStart qDR qInst qep ℓ
  have hqInst : bits qInst ≤ bits B₁ := (bits_mono (Nat.le_succ _)).trans hp.2.2.2.1
  have hBqTot : b₁.q_total ≤ B₁ := by
    rw [show B₁ = _ from bhE2ECostBudget_eq_factors S b₁ qStart qDR qInst qep ℓ]
    set W := CompositionHaltedWitness.e2ePerStepWeightedFactor S b₁ qStart qInst qep ℓ
    have h1 : b₁.q_total ≤ 1 * W := by
      dsimp only [W, CompositionHaltedWitness.e2ePerStepWeightedFactor]; omega
    have h2 : 1 * W ≤ 2 ^ 10 * (b₁.q_total + qStart + qDR + 1) * W :=
      Nat.mul_le_mul_right W (by omega)
    omega
  have hpqSz := pqxdh1KeyRealStepClampedSize_le_bits S hBqTot
  have htsSz := pqxdhTestStepSize_le_bits S hBqTot
  have hrvSz := pqxdhRevealSpkStepSize_le_bits S hBqTot
  have h1 : (prefixRedClamped subs b₁ qStart qInst qep k).size ≤
      reductionSizeBudget + 2 ^ 12 * bits B₁ :=
    hraw.trans (size_le_budget_of_log_cost (C₀ := 200000) (C₁ := 400) (by decide) (by decide)
      (by dsimp only [sz, m3SubprogramsSize, stepLocalSmSize, finishPrefixClampedSize,
            nI, nS, qepC]
          omega))
  exact h1.trans (Nat.add_le_add_left
    (Nat.mul_le_mul_left _ (bits_mono (bhE2ECostBudget_mono_qTotal S hb qStart qDR qInst qep ℓ))) _)

set_option linter.unusedSimpArgs false in
private theorem kiQueryOkE_roQuery_costAt_le (nPrins qStart : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (σE : Expr (e2eOps ℓ P C K decT encT) Γ (e2eDrvStateTy S ℓ))
    (kqE : Expr (e2eOps ℓ P C K decT encT) Γ (keyIndQT S))
    (ρ : Env Γ) (sec : SignalPqxdh.Bytes)
    (hkq : kqE.eval ρ = keyIndQenc (.roQuery sec)) :
    (kiQueryOkE (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
      nPrins qStart σE kqE).costAt ρ ≤ σE.costAt ρ + kqE.costAt ρ + 700 := by
  let kqV : (keyIndQT (ℓ := ℓ) S).denote := keyIndQenc (ℓ := ℓ) (S := S) (.roQuery sec)
  let p0 : (Ty.prod (e2eDrvStateTy S ℓ) (keyIndQT S)).denote := (σE.eval ρ, kqV)
  let ρ1 : Env (Ty.prod (e2eDrvStateTy S ℓ) (keyIndQT S) :: Γ) := .cons p0 ρ
  let p1 : (Ty.prod (e2eMirrorBaseTy S ℓ) (keyIndQT S)).denote := ((σE.eval ρ).1, kqV)
  let ρ2 : Env (Ty.prod (e2eMirrorBaseTy S ℓ) (keyIndQT S) ::
      Ty.prod (e2eDrvStateTy S ℓ) (keyIndQT S) :: Γ) := .cons p1 ρ1
  have hCostBnd :
      (orE (isSomeE (kqAsTestSession? (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
          (.snd (.var .zero))))
        (isSomeE (kqAsRevealDhSecrets? (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
          (.snd (.var .zero))))).costAt ρ2 ≤ 200 ∧
      (kqAsInitiateOPK? (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
        (.snd (.var .zero))).costAt ρ2 ≤ 60 ∧
      (kqAsInitiateNoOPK? (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
        (.snd (.var .zero))).costAt ρ2 ≤ 60 ∧
      (kqAcceptHdr? (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
        (.snd (.var .zero))).costAt ρ2 ≤ 150 ∧
      (kqAsCorruptIK? (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
        (.snd (.var .zero))).costAt ρ1 ≤ 30 ∧
      (kqAsAcceptOPK? (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
        (.snd (.var .zero))).costAt ρ1 ≤ 80 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · refine (Expr.costAt_le_cost _ _).trans ?_
      simp only [orE, isSomeE, kqAsTestSession?, kqAsRevealDhSecrets?, kqAsInitiateOPK?,
        kqAsInitiateNoOPK?, kqAcceptHdr?, kqAsAcceptOPK?, kqAsAcceptNoOPK?, kqAsCorruptIK?,
        kqR1, kqR2, kqR3, kqR4, kqR5, kqR6, kqR7, kqR8, kqR9, kqR10, optSumLeft?,
        optSumRight?, sumRight?, optMapE, eLet, eCaseSum, eCaseOpt, v, Ext.wk, Ext.refl,
        Ext.step, Expr.cost, Expr.v0]
      omega
  obtain ⟨hcCondCost, hc4, hc5, hcAcc, hcCorr, hcAccOpk⟩ := hCostBnd
  have hOptNone : ∀ {Γ' : List (Ty (e2eSig ℓ))} {t u : Ty (e2eSig ℓ)}
      (e : Expr (e2eOps ℓ P C K decT encT) Γ' (.opt t))
      (en : Expr (e2eOps ℓ P C K decT encT) Γ' u)
      (es : Expr (e2eOps ℓ P C K decT encT) (t :: Γ') u) (ρ' : Env Γ'),
      e.eval ρ' = none →
      (Expr.caseOpt e en es).costAt ρ' = e.costAt ρ' + en.costAt ρ' + 1 :=
    fun _ _ _ _ h => by simp only [Expr.costAt, h]
  have hLetC : ∀ {Γ' : List (Ty (e2eSig ℓ))} {t u : Ty (e2eSig ℓ)}
      (e1 : Expr (e2eOps ℓ P C K decT encT) Γ' t)
      (e2 : Expr (e2eOps ℓ P C K decT encT) (t :: Γ') u) (ρ' : Env Γ'),
      (Expr.letE e1 e2).costAt ρ' = e1.costAt ρ' + e2.costAt (.cons (e1.eval ρ') ρ') + 1 :=
    fun _ _ _ => rfl
  have hAndC : ∀ {Γ' : List (Ty (e2eSig ℓ))}
      (e1 e2 : Expr (e2eOps ℓ P C K decT encT) Γ' .bool) (ρ' : Env Γ'),
      (Expr.and e1 e2).costAt ρ' = e1.costAt ρ' + e2.costAt ρ' + 1 := fun _ _ _ => rfl
  have hIteC : ∀ {Γ' : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
      (c : Expr (e2eOps ℓ P C K decT encT) Γ' .bool)
      (e1 e2 : Expr (e2eOps ℓ P C K decT encT) Γ' t) (ρ' : Env Γ'),
      (Expr.ite c e1 e2).costAt ρ' =
        c.costAt ρ' + (if c.eval ρ' = true then e1.costAt ρ' else e2.costAt ρ') + 1 :=
    fun _ _ _ _ => rfl
  unfold kiQueryOkE bhDrvKiQueryOkE
  dsimp only [eLet, eCaseOpt, v, Ext.wk, Ext.refl, Ext.step]
  rw [hLetC]
  have hp0 : (Expr.pair σE kqE).eval ρ = p0 := by dsimp [Expr.eval, p0, kqV]; rw [hkq]
  have hp0c : (Expr.pair σE kqE).costAt ρ ≤ σE.costAt ρ + kqE.costAt ρ + 1 := by
    simp only [Expr.costAt]; omega
  rw [hp0, hAndC, hLetC]
  have hp1c : (Expr.pair (O := e2eOps ℓ P C K decT encT)
      (drvBase (.fst (.var .zero))) (.snd (.var .zero))).costAt ρ1 ≤ 10 := by
    simp only [drvBase, Expr.costAt]; omega
  rw [show (Expr.pair (O := e2eOps ℓ P C K decT encT)
      (drvBase (.fst (.var .zero))) (.snd (.var .zero))).eval ρ1 = p1 from rfl, hIteC]
  rw [show (orE (isSomeE (kqAsTestSession? (P := P) (C := C) (K := K) (decT := decT)
        (encT := encT) (.snd (.var .zero))))
      (isSomeE (kqAsRevealDhSecrets? (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
        (.snd (.var .zero))))).eval ρ2 = false from rfl]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [hOptNone _ _ _ _ (rfl : (kqAsInitiateOPK? (P := P) (C := C) (K := K) (decT := decT)
        (encT := encT) (.snd (.var .zero))).eval ρ2 = none),
    hOptNone _ _ _ _ (rfl : (kqAsInitiateNoOPK? (P := P) (C := C) (K := K) (decT := decT)
        (encT := encT) (.snd (.var .zero))).eval ρ2 = none),
    hOptNone _ _ _ _ (rfl : (kqAcceptHdr? (P := P) (C := C) (K := K) (decT := decT)
        (encT := encT) (.snd (.var .zero))).eval ρ2 = none),
    hOptNone _ _ _ _ (rfl : (kqAsCorruptIK? (P := P) (C := C) (K := K) (decT := decT)
        (encT := encT) (.snd (.var .zero))).eval ρ1 = none),
    hOptNone _ _ _ _ (rfl : (kqAsAcceptOPK? (P := P) (C := C) (K := K) (decT := decT)
        (encT := encT) (.snd (.var .zero))).eval ρ1 = none),
    show (Expr.bool (O := e2eOps ℓ P C K decT encT) true).costAt (.cons p1 (.cons p0 ρ)) = 1 from
      rfl,
    show (Expr.bool (O := e2eOps ℓ P C K decT encT) true).costAt (.cons p0 ρ) = 1 from rfl]
  dsimp only [ρ1, ρ2] at hcCondCost hc4 hc5 hcAcc hcCorr hcAccOpk hp1c ⊢
  omega

set_option linter.unusedSimpArgs false in
private theorem prefixKiStepClampedC_roQuery_costAt_le (b : SignalPqxdh.QueryBudget)
    (qStart : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (σE : Expr (e2eOps ℓ P C K decT encT) Γ (e2eDrvStateTy S ℓ))
    (kqE : Expr (e2eOps ℓ P C K decT encT) Γ (keyIndQT S))
    (ρ : Env Γ) (sec : SignalPqxdh.Bytes)
    (hkq : kqE.eval ρ = keyIndQenc (.roQuery sec)) :
    (prefixKiStepClampedC (m3Subprograms (Pt := Pt) ℓ S P C K decT encT)
      b qStart σE kqE).costAt ρ ≤ σE.costAt ρ + kqE.costAt ρ + 2200 := by
  let subs := m3Subprograms (Pt := Pt) ℓ S P C K decT encT
  let nI := min qStart (min b.q_total S.N_send_tot)
  let Γ1 := Ty.prod (e2eDrvStateTy S ℓ) (keyIndQT S) :: Γ
  let ρ1 : Env Γ1 := .cons (σE.eval ρ, kqE.eval ρ) ρ
  have hkq1 : (Expr.snd (O := e2eOps ℓ P C K decT encT) (Γ := Γ1) .v0).eval ρ1 =
      keyIndQenc (.roQuery sec) := hkq
  have hok : (subs.drv.kiQueryOkE b.q_total nI (.fst .v0) (.snd .v0)).costAt ρ1 ≤ 704 :=
    (kiQueryOkE_roQuery_costAt_le b.q_total nI (.fst .v0) (.snd .v0) ρ1 sec hkq1).trans
      (by simp only [Expr.costAt, Expr.v0]; omega)
  have hst : (drvStE (O := e2eOps ℓ P C K decT encT) (S := S) (ℓ := ℓ)
      (Γ := Γ1) (.fst .v0)).costAt ρ1 ≤ 10 :=
    (Expr.costAt_le_cost _ _).trans (by dsimp [drvStE, Expr.cost, Expr.v0]; omega)
  have hpq : (pqxdh1KeyRealStepClampedC (Pt := Pt) ℓ S P C K decT encT
      (e2eSessionTargetIface ℓ) b.q_total (drvStE (.fst .v0)) (.snd .v0)).costAt ρ1 ≤ 265 := by
    have hCostOp : ∀ {Γ' : List (Ty (e2eSig ℓ))}
        (a : Expr (e2eOps ℓ P C K decT encT) Γ' (E2ECryptoOp.hkdfDerive96.dom ℓ)) (ρ' : Env Γ'),
        (e2eCryptoOp .hkdfDerive96 a).costAt ρ' = a.costAt ρ' + 16 := fun _ _ => rfl
    have hStaticOp : ∀ {Γ' : List (Ty (e2eSig ℓ))}
        (a : Expr (e2eOps ℓ P C K decT encT) Γ' (E2ECryptoOp.hkdfDerive96.dom ℓ)),
        (e2eCryptoOp .hkdfDerive96 a).cost = a.cost + 16 := fun _ => rfl
    have hkq1' : (Expr.v0 (O := e2eOps ℓ P C K decT encT) (Γ := Γ)
        (t := Ty.prod (e2eDrvStateTy S ℓ) (keyIndQT S)).eval ρ1).2 =
        keyIndQenc (.roQuery sec) := hkq
    have hstep : (pqxdh1KeyRealStepClampedC (Pt := Pt) ℓ S P C K decT encT
          (e2eSessionTargetIface ℓ) b.q_total (drvStE (.fst .v0)) (.snd .v0)).costAt ρ1 ≤
        (drvStE (O := e2eOps ℓ P C K decT encT) (S := S) (ℓ := ℓ) (Γ := Γ1) (.fst .v0)).costAt ρ1 +
        (Expr.snd (O := e2eOps ℓ P C K decT encT) (Γ := Γ1) .v0).costAt ρ1 + 250 := by
      unfold pqxdh1KeyRealStepClampedC pqxdh1KeyRealStepClampedG pqxdh1KeyRealBodyClampedG
      simp only [Comp.costAt, Comp.pureEval?, Expr.costAt, Expr.eval, Env.get, hkq1', keyIndQenc,
        PqxdhSimBranches.ro1KeyRealB, bindV, mkStepAPqxdhHooks, rsE, rDrKeyE, v,
        hCostOp, hStaticOp, Comp.cost, Expr.cost, Nat.add_eq, Nat.reduceAdd]
      omega
    dsimp only [Expr.costAt, Expr.v0] at hstep hst ⊢; omega
  let cRet : Comp (e2eOps ℓ P C K decT encT) (e2eSessionTargetIface ℓ)
      (Ty.prod keyIndRT (e2eKeyIndStateTy ℓ S) :: Γ1)
      (.prod (e2eGameRT ℓ) (e2eDrvStateTy S ℓ)) :=
    .ret (.pair (.inl (.inl (.fst .v0)))
      (subs.drv.mirrorE (drvSetStE (.fst .v1) (.snd .v0)) (.snd .v1) (.fst .v0)))
  have hret : cRet.cost ≤ 1200 := by
    have hmir := subs.drv.mirrorE_cost (Γ := Ty.prod keyIndRT (e2eKeyIndStateTy ℓ S) :: Γ1)
      (drvSetStE (.fst .v1) (.snd .v0)) (.snd .v1) (.fst .v0)
    rw [m3_drv_mirrorCost] at hmir
    have hset : (drvSetStE (O := e2eOps ℓ P C K decT encT) (S := S) (ℓ := ℓ)
        (Γ := Ty.prod keyIndRT (e2eKeyIndStateTy ℓ S) :: Γ1) (.fst .v1) (.snd .v0)).cost ≤ 50 := by
      dsimp [drvSetStE, Expr.cost, Expr.v0, Expr.v1]; omega
    dsimp only [cRet, Comp.cost, Expr.cost, Expr.v0, Expr.v1] at hmir hset ⊢; omega
  have hBind : (Comp.bind (pqxdh1KeyRealStepClampedC (Pt := Pt) ℓ S P C K decT encT
      (e2eSessionTargetIface ℓ) b.q_total (drvStE (.fst .v0)) (.snd .v0)) cRet).costAt ρ1 ≤
      1470 := by
    unfold Comp.costAt
    cases hpe : (pqxdh1KeyRealStepClampedC (Pt := Pt) ℓ S P C K decT encT
        (e2eSessionTargetIface ℓ) b.q_total (Γ := Γ1) (drvStE (.fst .v0)) (.snd .v0)).pureEval?
        ρ1 with
    | none => simp only; omega
    | some y => simp only; have hy := (Comp.costAt_le_cost cRet (.cons y ρ1)).trans hret; omega
  unfold prefixKiStepClampedC
  rw [Comp.costAt_bind_of_pureEval? _ _ _ (x := (σE.eval ρ, kqE.eval ρ)) rfl]
  have hPair : (Comp.ret (I := e2eSessionTargetIface ℓ) (.pair σE kqE)).costAt ρ ≤
      σE.costAt ρ + kqE.costAt ρ + 2 := by simp only [Comp.costAt, Expr.costAt]; omega
  change (Comp.ret (I := e2eSessionTargetIface ℓ) (.pair σE kqE)).costAt ρ +
      (Comp.ite (subs.drv.kiQueryOkE b.q_total nI (.fst .v0) (.snd .v0))
        (.bind (pqxdh1KeyRealStepClampedC (Pt := Pt) ℓ S P C K decT encT
          (e2eSessionTargetIface ℓ) b.q_total (drvStE (.fst .v0)) (.snd .v0)) cRet)
        (.ret (.pair (.inl (.inl (.inl .unit))) (.fst .v0)))).costAt ρ1 + 1 ≤ _
  rw [show ∀ {Γ' : List (Ty (e2eSig ℓ))} {u : Ty (e2eSig ℓ)}
      (c : Expr (e2eOps ℓ P C K decT encT) Γ' .bool)
      (t f : Comp (e2eOps ℓ P C K decT encT) (e2eSessionTargetIface ℓ) Γ' u) (ρ' : Env Γ'),
      (Comp.ite c t f).costAt ρ' =
        c.costAt ρ' + (if c.eval ρ' = true then t.costAt ρ' else f.costAt ρ') + 1 from
    fun _ _ _ _ => rfl]
  cases (subs.drv.kiQueryOkE b.q_total nI (.fst .v0) (.snd .v0)).eval ρ1
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hRet : (Comp.ret (O := e2eOps ℓ P C K decT encT) (I := e2eSessionTargetIface ℓ)
        (Γ := Γ1) (t := .prod (e2eGameRT ℓ) (e2eDrvStateTy S ℓ))
        (.pair (.inl (.inl (.inl .unit))) (.fst .v0))).costAt ρ1 ≤ 10 := by
      simp only [Comp.costAt, Expr.costAt, Expr.v0]; omega
    omega
  · simp only [↓reduceIte]; omega

private theorem kindRedClamped_online_gRedCostByKind (b : SignalPqxdh.QueryBudget)
    (qStart qDR qInst qep : ℕ) :
    let b_on := onlineClampedBudget b
    let qKind := bhKindCounts b qStart qDR
    let qSum := (List.ofFn qKind).sum
    let Bk := bhE2ECostBudgetByKind S b qStart qDR qInst qep ℓ
    GRedCostByKind
      (kindRedClamped (m3Subprograms (Pt := Pt) ℓ S P C K decT encT) b_on qStart qInst qep)
      (fun _ => 1) (fun _ => 0) bhQueryKind qKind (2 * qSum) Bk := by
  intro b_on qKind qSum Bk
  let subs := m3Subprograms (Pt := Pt) ℓ S P C K decT encT
  let R := kindRedClamped subs b_on qStart qInst qep
  have hRoStep : ∀ (s : (e2eDrvStateTy S ℓ).denote) (sec : SignalPqxdh.Bytes),
      (kindHandleClamped subs b_on qStart qInst qep).costAt
        (.cons s (.cons ((e2eTargetGameCodec S ℓ).qenc (.inl (.inl (.roQuery sec)))) .nil)) ≤
        2300 := fun s sec => by
    let nI := min qStart (min b_on.q_total S.N_send_tot)
    let kqV := keyIndQenc (ℓ := ℓ) (S := S) (.roQuery sec)
    let ρ_ki : Env (cKiΓ S ℓ) :=
      .cons kqV (.cons (.inl kqV) (.cons s (.cons (.inl (.inl kqV)) .nil)))
    let Γ_kr := (e2eKeyIndTargetIface S ℓ).cod E2EKeyIndTag.keyInd :: cKiΓ S ℓ
    have hok : (subs.drv.kiQueryOkE b_on.q_total nI .v2 .v0).costAt ρ_ki ≤ 702 :=
      (kiQueryOkE_roQuery_costAt_le b_on.q_total nI (Γ := cKiΓ S ℓ) .v2 .v0 ρ_ki sec rfl).trans
        (by simp only [Expr.costAt, Expr.v0, Expr.v2]; omega)
    have hmir : (subs.drv.mirrorE (Γ := Γ_kr) .v3 .v1 .v0).cost ≤ 1103 := by
      have hm := subs.drv.mirrorE_cost (Γ := Γ_kr) .v3 .v1 .v0
      rw [m3_drv_mirrorCost] at hm
      simp only [Expr.cost, Expr.v0, Expr.v1, Expr.v3] at hm ⊢; omega
    change 1 + (1 + (Comp.ite (I := e2eKeyIndTargetIface S ℓ)
        (subs.drv.kiQueryOkE b_on.q_total nI .v2 .v0)
        (.bind (.query E2EKeyIndTag.keyInd .v0)
          (.ret (.pair (.inl (.inl .v0)) (subs.drv.mirrorE .v3 .v1 .v0))))
        (.ret (.pair (.inl (.inl (.inl .unit))) .v2))).costAt ρ_ki + 1) + 1 ≤ 2300
    rw [show ∀ {Γ' : List (Ty (e2eSig ℓ))} {u : Ty (e2eSig ℓ)}
        (c : Expr (e2eOps ℓ P C K decT encT) Γ' .bool)
        (t f : Comp (e2eOps ℓ P C K decT encT) (e2eKeyIndTargetIface S ℓ) Γ' u) (ρ' : Env Γ'),
        (Comp.ite c t f).costAt ρ' =
          c.costAt ρ' + (if c.eval ρ' = true then t.costAt ρ' else f.costAt ρ') + 1 from
      fun _ _ _ _ => rfl]
    cases (subs.drv.kiQueryOkE b_on.q_total nI .v2 .v0).eval ρ_ki
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hRet : (Comp.ret (O := e2eOps ℓ P C K decT encT) (I := e2eKeyIndTargetIface S ℓ)
          (Γ := cKiΓ S ℓ) (t := .prod (e2eGameRT ℓ) (e2eDrvStateTy S ℓ))
          (.pair (.inl (.inl (.inl .unit))) .v2)).costAt ρ_ki ≤ 10 := by
        simp only [Comp.costAt, Expr.costAt, Expr.v2]; omega
      omega
    · simp only [↓reduceIte]
      have hQ : (Comp.bind (O := e2eOps ℓ P C K decT encT) (I := e2eKeyIndTargetIface S ℓ)
          (Γ := cKiΓ S ℓ) (u := .prod (e2eGameRT ℓ) (e2eDrvStateTy S ℓ))
          (.query E2EKeyIndTag.keyInd .v0)
          (.ret (.pair (.inl (.inl .v0)) (subs.drv.mirrorE .v3 .v1 .v0)))).costAt ρ_ki ≤ 1300 :=
        (Comp.costAt_le_cost _ _).trans
          (by simp only [Comp.cost, Expr.cost, e2eKeyIndTargetIface, Expr.v0, Expr.v1, Expr.v3,
                Γ_kr] at hmir ⊢
              omega)
      omega
  refine gRedCostByKind_bhQueryKind_of_online_and_ro
    R (fun _ => 1) (fun _ => 0) qKind (2 * qSum) R.handle.cost 2300 Bk le_rfl hRoStep ?_
    (kindRedClamped_totalQueries_le subs b_on qStart qInst qep qSum)
  have hOn := kindRedClamped_totalCost_le_of_le (S := S) (ℓ := ℓ) (P := P) (C := C) (K := K)
    (decT := decT) (encT := encT) (b₁ := b_on) (b₂ := b_on) le_rfl qStart qDR qInst qep
  have hRo := roStep_mul_le_roTableTerm (min b.q_on b.q_total) (min b.q_ro b.q_total) qStart qDR
    (max 1 (2300 + 64)) (by omega)
  have hSplit := bhE2ECostBudgetByKind_eq_online_add_roTable S b qStart qDR qInst qep ℓ
  rw [show qKind 0 = b_on.q_total + qStart + qDR from rfl,
    show qKind 1 = min b.q_ro b.q_total from rfl,
    show (e2eTargetGameCodec S ℓ).codecCost = 64 from rfl,
    show (e2eKeyIndTargetIface S ℓ).uCost = 1 from rfl]
  dsimp only [Bk, R, subs, b_on, CostedReduction.totalCost] at hOn hRo hSplit ⊢
  rw [hSplit]; omega

private theorem prefixRedClamped_online_gRed2CostByKind (b : SignalPqxdh.QueryBudget)
    (qStart qDR qInst qep k : ℕ) :
    let b_on := onlineClampedBudget b
    let qKind := bhKindCounts b qStart qDR
    let qSum := (List.ofFn qKind).sum
    let Bk := bhE2ECostBudgetByKind S b qStart qDR qInst qep ℓ
    GRed2CostByKind
      (prefixRedClamped (m3Subprograms (Pt := Pt) ℓ S P C K decT encT) b_on qStart qInst qep k)
      (fun _ => 1) (fun _ => 0) bhQueryKind qKind qSum Bk := by
  intro b_on qKind qSum Bk
  let subs := m3Subprograms (Pt := Pt) ℓ S P C K decT encT
  let R := prefixRedClamped subs b_on qStart qInst qep k
  have hStepRo : ∀ (s : (e2eDrvStateTy S ℓ).denote) (sec : SignalPqxdh.Bytes),
      let kqV := keyIndQenc (ℓ := ℓ) (S := S) (.roQuery sec)
      let ρ_ki : Env (cKiΓ S ℓ) :=
        .cons kqV (.cons (.inl kqV) (.cons s (.cons (.inl (.inl kqV)) .nil)))
      (prefixKiStepClampedC subs b_on qStart (Γ := cKiΓ S ℓ) .v2 .v0).costAt ρ_ki ≤ 2202 :=
    fun s sec =>
      (prefixKiStepClampedC_roQuery_costAt_le b_on qStart (Γ := cKiΓ S ℓ) .v2 .v0 _ sec rfl).trans
        (by simp only [Expr.costAt, Expr.v0, Expr.v2]; omega)
  have hPreRo : ∀ (s : (e2eDrvStateTy S ℓ).denote) (sec : SignalPqxdh.Bytes),
      (prefixHandlePreClamped subs b_on qStart qInst qep k).costAt
        (.cons s (.cons ((e2eTargetGameCodec S ℓ).qenc (.inl (.inl (.roQuery sec)))) .nil)) ≤
        2300 := fun s sec => by
    let kqV := keyIndQenc (ℓ := ℓ) (S := S) (.roQuery sec)
    let ρ_ki : Env (cKiΓ S ℓ) :=
      .cons kqV (.cons (.inl kqV) (.cons s (.cons (.inl (.inl kqV)) .nil)))
    have hStep : (prefixKiStepClampedC subs b_on qStart (Γ := cKiΓ S ℓ) .v2 .v0).costAt ρ_ki ≤
        2202 := hStepRo s sec
    change 1 + (1 + (Comp.bind (prefixKiStepClampedC subs b_on qStart .v2 .v0)
      (.ret (.inl .v0))).costAt ρ_ki + 1) + 1 ≤ 2300
    unfold Comp.costAt
    rcases (prefixKiStepClampedC subs b_on qStart (Γ := cKiΓ S ℓ) .v2 .v0).pureEval? ρ_ki with
      _ | y <;>
    · simp only [Comp.cost, Comp.costAt, Expr.cost, Expr.costAt, Expr.v0] at hStep ⊢; omega
  have hPostRo : ∀ (s : (e2eDrvStateTy S ℓ).denote) (sec : SignalPqxdh.Bytes),
      (prefixHandlePostClamped subs b_on qStart qInst qep k).costAt
        (.cons s (.cons ((e2eTargetGameCodec S ℓ).qenc (.inl (.inl (.roQuery sec)))) .nil)) ≤
        2300 := fun s sec => by
    let kqV := keyIndQenc (ℓ := ℓ) (S := S) (.roQuery sec)
    let ρ_ki : Env (cKiΓ S ℓ) :=
      .cons kqV (.cons (.inl kqV) (.cons s (.cons (.inl (.inl kqV)) .nil)))
    have hStep : (prefixKiStepClampedC subs b_on qStart (Γ := cKiΓ S ℓ) .v2 .v0).costAt ρ_ki ≤
        2202 := hStepRo s sec
    change 1 + (1 + (prefixKiStepClampedC subs b_on qStart .v2 .v0).costAt ρ_ki + 1) + 1 ≤ 2300
    omega
  refine gRed2CostByKind_bhQueryKind_of_online_and_ro
    R (fun _ => 1) (fun _ => 0) qKind qSum (max R.handlePre.cost R.handlePost.cost) 2300 Bk
    (Nat.le_max_left _ _) (Nat.le_max_right _ _) hPreRo hPostRo ?_
    (prefixRedClamped_totalQueries₁ subs b_on qStart qInst qep k)
    (prefixRedClamped_totalQueries₂_le subs b_on qStart qInst qep k qSum)
  have hOn := prefixRedClamped_totalCost_le_of_le (S := S) (ℓ := ℓ) (P := P) (C := C) (K := K)
    (decT := decT) (encT := encT) (b₁ := b_on) (b₂ := b_on) le_rfl qStart qDR qInst qep k
  have hRo := roStep_mul_le_roTableTerm (min b.q_on b.q_total) (min b.q_ro b.q_total) qStart qDR
    (max 1 (2300 + 64)) (by omega)
  have hSplit := bhE2ECostBudgetByKind_eq_online_add_roTable S b qStart qDR qInst qep ℓ
  rw [show qKind 0 = b_on.q_total + qStart + qDR from rfl,
    show qKind 1 = min b.q_ro b.q_total from rfl,
    show (e2eTargetGameCodec S ℓ).codecCost = 64 from rfl,
    show (e2eSessionTargetIface ℓ).uCost = 1 from rfl]
  dsimp only [Bk, R, subs, b_on, TwoStageCostedReduction.totalCost] at hOn hRo hSplit ⊢
  rw [hSplit]; omega

end ClampedPrivate

/-- Total-cost, syntax-size, query-count, and per-kind cost bounds for
`concreteCompositionRedsClamped` at online-clamped budget. -/
theorem concreteCompositionRedsClamped_onlineBounds {Pt : Type} (S : SignalPqxdh.Setup) (ℓ : ℕ)
    (P : SignalPqxdh.Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (b : SignalPqxdh.QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) :
    let qDR := ∑ k ∈ Finset.range qStart, qs k
    let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := b.q_total + qStart + qDR
    let B := bhE2ECostBudget S b qStart qDR qInst qep ℓ
    let qKind := bhKindCounts b qStart qDR
    let qSum := (List.ofFn qKind).sum
    let Bk := bhE2ECostBudgetByKind S b qStart qDR qInst qep ℓ
    let b_on : SignalPqxdh.QueryBudget := { b with q_total := min b.q_on b.q_total }
    let R := concreteCompositionRedsClamped (Pt := Pt) S ℓ P C K qep decT encT
      b_on qStart qDR qInst
    ((R.kindRed.totalCost qTot ≤ B ∧
        R.kindRed.size ≤ reductionSizeBudget + 2 ^ 12 * bits B ∧
        R.kindRed.totalQueries (fun _ => 1) (fun _ => 0) qTot ≤ 2 * qTot) ∧
      (∀ k < qStart,
        (R.prefixRed k).totalCost qTot ≤ B ∧
        (R.prefixRed k).size ≤ reductionSizeBudget + 2 ^ 12 * bits B ∧
        twoStageTotalQueries₁ (R.prefixRed k) (fun _ => 1) (fun _ => 0) = 0 ∧
        twoStageTotalQueries₂ (R.prefixRed k) (fun _ => 1) (fun _ => 0) qTot ≤ qTot)) ∧
    (GRedCostByKind R.kindRed (fun _ => 1) (fun _ => 0) bhQueryKind qKind (2 * qSum) Bk ∧
      (∀ k < qStart,
        GRed2CostByKind (R.prefixRed k) (fun _ => 1) (fun _ => 0) bhQueryKind qKind qSum Bk)) :=
  ⟨⟨⟨kindRedClamped_totalCost_le_of_le (S := S) (ℓ := ℓ) (P := P) (C := C) (K := K)
        (decT := decT) (encT := encT) (Nat.min_le_right _ _) qStart _ _ qep,
      kindRedClamped_size_le_of_le (S := S) (ℓ := ℓ) (P := P) (C := C) (K := K)
        (decT := decT) (encT := encT) (Nat.min_le_right _ _) qStart _ _ qep,
      kindRedClamped_totalQueries_le _ _ qStart _ qep _⟩,
    fun k _ =>
      ⟨prefixRedClamped_totalCost_le_of_le (S := S) (ℓ := ℓ) (P := P) (C := C) (K := K)
          (decT := decT) (encT := encT) (Nat.min_le_right _ _) qStart _ _ qep k,
       prefixRedClamped_size_le_of_le (S := S) (ℓ := ℓ) (P := P) (C := C) (K := K)
          (decT := decT) (encT := encT) (Nat.min_le_right _ _) qStart _ _ qep k,
       prefixRedClamped_totalQueries₁ _ _ qStart _ qep k,
       prefixRedClamped_totalQueries₂_le _ _ qStart _ qep k _⟩⟩,
   ⟨kindRedClamped_online_gRedCostByKind (S := S) (ℓ := ℓ) (P := P) (C := C) (K := K)
      (decT := decT) (encT := encT) b qStart _ _ qep,
    fun k _ => prefixRedClamped_online_gRed2CostByKind (S := S) (ℓ := ℓ) (P := P) (C := C)
      (K := K) (decT := decT) (encT := encT) b qStart _ _ qep k⟩⟩

end Computational.Proofs.E2E.Dsl.M4ConcreteWitness
