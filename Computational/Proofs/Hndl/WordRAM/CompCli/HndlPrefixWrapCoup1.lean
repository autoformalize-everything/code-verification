/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.E2E.Dsl.CompositionHaltedWitness -- proof-setup: allow-public-import HaltedTargetAdvPerInstanceBounded appears in public signature
public import Computational.Proofs.E2E.Dsl.PrefixRedHalted -- proof-setup: allow-public-import HaltedPrefixSubprograms appears in public prefixSubsHndl
public import Computational.Proofs.Hndl.CompCli.Defs -- proof-setup: allow-public-import bhHndlPrefixRedWithSessionTracked, pqxdhKeyIndImpl1KeyHndl appear in public signatures
public import Computational.Proofs.Hndl.WordRAM.CompCli.HndlPrefixDslDefs -- proof-setup: allow-public-import hndlPrefixRedRaw appears in public semantic definitions
public import Computational.Proofs.Hndl.WordRAM.CompCli.HndlPrefixRevDh -- proof-setup: allow-public-import extractDhSecretsVal, extractDhSecretsResp appear in public theorems
public import Computational.Proofs.WordRAM.Compile.ReSamp -- proof-setup: allow-public-import reSampR2 appears in public theorem signature
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedDefs -- proof-setup: allow-public-import qEncBundle32OkPureE appears in public theorem signature
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSOKD -- proof-setup: allow-public-import PrefixExecSigmaTy appears in public signatures
public import Computational.Proofs.WordRAM.Form1.Composition.Inst2 -- proof-setup: allow-public-import e2eSessionReSampFn appears in public theorem signature
public import Computational.Proofs.WordRAM.Session.MapsCongr -- proof-setup: allow-public-import AdvEq appears in public theorem signature
import Computational.Proofs.E2E.Dsl.CompositionHaltedPrefixEval
import Computational.Proofs.E2E.Dsl.CompositionHaltedPrefixInv
import Computational.Proofs.E2E.Dsl.CompositionHaltedReds
import Computational.Proofs.E2E.Dsl.CompositionHaltedRedsPrefixSim
import Computational.Proofs.E2E.Dsl.CompositionHaltedSimSpecInst
import Computational.Proofs.E2E.Dsl.CompositionHaltedSimSpecOnline
import Computational.Proofs.E2E.Dsl.CompositionHaltedWitnessInst
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSim
import Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs
import Computational.Proofs.E2E.Dsl.M3Interfaces
import Computational.Proofs.E2E.Dsl.PqxdhSimTypes
import Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind
import Computational.Proofs.E2E.Dsl.PrefixRedHaltedEval
import Computational.Proofs.E2E.Dsl.PrefixRedHaltedInst
import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge
import Computational.Proofs.Hndl.CompCli.Composition
import Computational.Proofs.LibsignalCli.MainHaltedDefs
import Computational.Proofs.LibsignalCli.MainHaltedPrefixCore
import Computational.Proofs.WordRAM.Compile.ReSampDist
import Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic
import Computational.Proofs.WordRAM.Form1.Composition.HaltedInst
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedBaseKeysKi
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedCoupling

/-!
# Semantic HNDL Prefix Reduction & Steps 1–2 Coupling (`HndlPrefixWrapCoup1`)

Part 1 of the honest kernel coupling chain for `hndlPrefixWrapTransducer`:
1. **§1 (`hndlPrefixRedSemantic`, `hndlPrefixRedSemanticGuarded`):** semantic HNDL 2-stage
   `atomicE2EOps` prefix reductions returning `dhSecretsGameRespE2EE` on `.revealDhSecrets`.
2. **§2 (`hndlPrefixRedSemantic_stage12_eq_bhHndl`):** exact `ProbComp` equality between
   `hndlPrefixRedSemantic` and `bhHndlPrefixRedWithSessionTracked (kemFailCoreTracker C.F K)`
   plus `MakesAtMostQueries ... (qs k)`.
3. **§3 (`hndlPrefixRedSemanticGuarded_eval1_and_eval2_eq`,
   `reSampR2_hndlPrefixRedSemanticGuarded_deq`):** bundle-32 guard insertion (`=`) and `reSampR2`
   diagonal `ProbComp` coupling (`=ᵈ`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Hndl.WordRAM.CompCli.HndlPrefixWrapCoup1

open scoped BigOperators ENNReal
open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec)
open _root_.ReductionDsl (AtomicPureOp Comp Env Expr Sig TwoStageCostedReduction Ty
  atomicE2EOps atomicSig bundleT dhSecretsT e2eSessionTargetIface keyIndQenc prefixCtxT)
open _root_.SignalPqxdh (CryptoWellFormedPrimitivesδ HandshakeHdr KeyIndQuery KeyIndRespEntry
  KeyIndResponse KeyIndState Primitives QueryBudget Setup WellFormedPrimitivesδ evalHkdfOrRo
  keyIndPartner keyIndPartnerRandKey? pqxdhKeyIndImpl pqxdhKeyIndImpl1KeyReal recordKeyIndResp
  registerAdvKey runKeyIndInitiate)
open _root_.CryptoGames.CBC (Plain)
open _root_.CryptoGames.LibsignalSession (Crypto GhostState IdentityKey PublicKey maxForwardJumps)
open _root_.CryptoGames.SM (MakesAtMostQueries)
open CryptoVerification.LibsignalSpqrV1 (MlKem spqrV1SessionUniformCoins)
open CryptoVerification.E2E (BHE2EDrvState BHE2ESmResp BHPrefixCtx BHTargetQuery BHTargetResp
  BhShallowTwoStageRed Bytes ModelDriverBase SampledSessionKey SessAdv bhBaseMirror
  bhDecodePreKeyMsgE bhDrvKiQueryOk bhE2ECostBudget bhE2EFinishStartSpk bhE2EGuard
  bhE2EInstIkACorr bhE2EMirror bhIsBobAcceptSMResp bhKiRefusedByInstMeta bhLiftP bhPackSmResp
  bhShallowCheckExtSm bhShallowCommitExtSm bhTargetQenc bhTargetRdec configRefuseEarlyBobCorr
  e2eTargetGameCodec isSmTargetQuery paramsIdsWithSpqr sessionSchemeFixedSpk stageOneAsProbComp)
open CryptoVerification.E2E.RAM (BhG SessG)
open Computational.Proofs.E2E.Dsl.CompositionHaltedPrefixEval (prefixRedHalted_twoStageSimSpecInst)
open Computational.Proofs.E2E.Dsl.CompositionHaltedReds (haltedDrStepOps prefixSubprogramsHalted redsHalted)
open Computational.Proofs.E2E.Dsl.PqxdhSim (pqxdh1KeyRealStepClampedCost pqxdhRevealSpkStepCost pqxdhTestStepCost)
open Computational.Proofs.E2E.Dsl.StartAndExtSm (extSmStepCost promoteSlotKCost)
open Computational.Proofs.E2E.Dsl.CompositionHaltedRedsPrefixSim
  (prefixRedHalted_twoStageSimSpecOnline)
open Computational.Proofs.E2E.Dsl.CompositionHaltedSimSpecInst (StepNextInvInst isStartQ)
open Computational.Proofs.E2E.Dsl.CompositionHaltedSimSpecOnline (TwoStageAtomicSimSpecOnline
  isOnlineKiQ isQueryBoundP_isOnlineKiQ_bOn twoStage_eval1_eq_online twoStage_eval2_eq_online
  twoStage_stage12_comp_eq_online)
open Computational.Proofs.E2E.Dsl.CompositionHaltedWitness (HaltedTargetAdvPerInstanceBounded
  bhPrefixRedWithHalted_eq_bhPrefixRedWithSessionTracked e2eFreshScanInnerFactor
  e2ePerStepWeightedFactor kemFailSessionTracker params_bits_le_budget)
open Computational.Proofs.E2E.Dsl.CompositionHaltedWitnessInst (isQueryBoundP_min isSendKiQuery)
open Computational.Proofs.E2E.Dsl.FreshnessSim (drvWonCost finishPrefixClampedCost
  finishPrefixClampedSize initStillFreshStepCost)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSim (haltedStepLocalSmCost
  haltedStepLocalSmCost_le haltedStepLocalSmGenC_eval haltedStepLocalSmSize
  haltedStepLocalSmSize_le)
open Computational.Proofs.E2E.Dsl.KindRedHaltedEval (mem_support_of_bhLiftP)
open Computational.Proofs.E2E.Dsl.PqxdhSimTypes (e2eKeyIndStateTy stListBounded)
open Computational.Proofs.SpecLemmas.Session.KemFailTrackBridge (KemFailSessionTrack)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedBaseKeysKi.Internal
  (baseKeysInv_empty)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedQb.Internal
  (of_mem_support_ite_eval of_mem_support_ret_bind_eval of_mem_support_ret_eval)
open Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs (drvTy emptyDrvStateHaltedE_eval
  extSmStepHaltedC_eval extSmStepHaltedCost extSmStepHaltedSize finishPrefixHaltedClampedC_eval
  finishPrefixHaltedClampedCost finishPrefixHaltedClampedSize kiStepHaltedClampedC_eval
  kiStepHaltedClampedCost kiStepHaltedClampedSize liftVal_e2eDrvStateEnc_eq
  localStartHaltedClampedC_eval localStartHaltedClampedCost localStartHaltedClampedSize
  promoteSlotKHaltedC_eval promoteSlotKHaltedCost promoteSlotKHaltedEnc promoteSlotKHaltedSize)
open Computational.Proofs.E2E.Dsl.M3Interfaces (bhPromoteSlotK)
open Computational.Proofs.E2E.Dsl.PrefixRedHalted (HaltedPrefixSubprograms drvHaltedEnc drvHaltedTy
  prefixHandlePostHalted prefixHandlePreHalted prefixHandlePostHalted_eval_ki
  prefixHandlePreHalted_eval_ki prefixKiStepHaltedC)
open Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind (onlineClampedBudget)
open Computational.Proofs.E2E.Dsl.PrefixRedHaltedEval (atomicGameRespEnc atomicPrefixCtxEnc
  atomicSessionTargetIface_liftP_eq_bhLiftP mapOut1Enc mapPreEnc
  mem_support_of_mem_support_stageOneAsProbComp)
open Computational.Proofs.E2E.Dsl.PrefixRedHaltedInst (KemBridgeTrackInvLocal
  ValidHaltedPrefixSubprogramsInst kemBridgeTrackInvLocal_validSimTrackInv)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (liftTy)
open Computational.Proofs.LibsignalCli.MainHaltedDefs (TargetAdvPerInstanceBounded kemFailCoreTracker)
open Computational.Proofs.LibsignalCli.MainHaltedPrefixCore (SessionHaltTracker bhClassifyTarget
  oracleImplRSessionTracked
  bhClassifyTargetOnly bhE2ELocalStartSessionTracked bhE2EStepLocalSmSessionTracked
  bhPrefixHandlePostWithSessionTracked bhPrefixHandlePreWithSessionTracked
  bhPrefixRedWithSessionTracked bhShallowStepPostLocalSessionTracked
  bhShallowStepPreCtlSessionTracked bhShallowStepPreNonCtlSessionTracked)
open Computational.Proofs.Hndl.CompCli.Composition (makesAtMostQueries_bhHndlPrefixRed_eval2)
open Computational.Proofs.Hndl.CompCli.Defs (bhHndlDrvKiQueryOk
  bhHndlPrefixHandlePostWithSessionTracked bhHndlPrefixHandlePreWithSessionTracked
  bhHndlPrefixRedWithSessionTracked bhHndlShallowFinishPrefix
  bhHndlShallowStepPostLocalSessionTracked bhHndlShallowStepPreNonCtlSessionTracked
  pqxdhKeyIndImpl1KeyHndl)
open Computational.Proofs.Hndl.WordRAM.CompCli.HndlPrefixDslDefs (finishPrefixHndlHaltedClampedC
  finishPrefixHndlHaltedClampedC_eval hndlPrefixRedRaw)
open Computational.Proofs.Hndl.WordRAM.CompCli.HndlPrefixRevDh (extractDhSecretsResp
  extractDhSecretsVal extractDhSecretsVal_eq extractDhSecretsVal_honest_eq)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampR2)
open Computational.Proofs.WordRAM.Compile.ReSampDist (eval2_reSampR2)
open Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic (atomicSampR_deq)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedInst (e2eTargetGameCodecSat_qenc_inl)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedCoupling.Internal
  (DrvBaseKeysInv drvBaseKeysInv_liftVal drvSetBitHaltedE_pres_baseKeys extSmStepHaltedC_pres_baseKeys
  haltedStepLocalSmGenC_drvSt_eq kiStepHaltedClampedC_eval_bad_qenc
  kiStepHaltedClampedC_pres_baseKeys localStartHaltedClampedC_pres_baseKeys
  prefixRedHalted_pres_inv promoteSlotKHaltedC_pres_baseKeys)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedDefs (Bundle32OkProp
  qEncBundle32OkPureE qEncBundle32OkPureE_eval)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSOKD (PrefixExecSigmaTy)
open Computational.Proofs.WordRAM.Form1.Composition.Inst2 (e2eSessionReSampFn
  isQueryBoundP_eval2_reSampR2_iff stageOne_reSampR2_deq support_stageOne_reSampR2)
open Computational.Proofs.WordRAM.Session.MapsCongr (AdvEq)

/-! ## §1. Semantic HNDL Prefix Reductions (`hndlPrefixRedSemantic`, `hndlPrefixRedSemanticGuarded`) -/

section SemanticDefs

/-- Zero-op `atomicE2EOps` predicate testing `q = .inl (.inl (keyIndQenc .revealDhSecrets))`. -/
@[expose] def isRevealDhSecretsE2EE (S : Setup) (ℓ : ℕ) {Pt : Type}
    (P : Primitives) (C : Crypto) (K : MlKem)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    {σ : Ty (atomicSig ℓ Pt)} :
    Expr (atomicE2EOps ℓ P C K decT encT) [σ, (e2eTargetGameCodec S ℓ Pt).Q] .bool :=
  .caseSum (.var (.succ .zero))
    (.caseSum (.var .zero)
      (.caseSum (.var .zero) (.bool false)
      (.caseSum (.var .zero) (.bool false)
      (.caseSum (.var .zero) (.bool false)
      (.caseSum (.var .zero) (.bool false)
      (.caseSum (.var .zero) (.bool false)
      (.caseSum (.var .zero) (.bool false)
      (.caseSum (.var .zero) (.bool false)
      (.caseSum (.var .zero) (.bool false)
      (.caseSum (.var .zero) (.bool false)
      (.caseSum (.var .zero) (.bool false)
      (.caseSum (.var .zero) (.bool true) (.bool false))))))))))))
      (.bool false))
    (.bool false)

@[expose] def isRevealDhSecretsQ {S : Setup} {A B : Type} : (KeyIndQuery S ⊕ A) ⊕ B → Bool
  | .inl (.inl .revealDhSecrets) => true
  | _ => false

theorem isRevealDhSecretsQ_revDh {S : Setup} {A B : Type} :
    isRevealDhSecretsQ (S := S) (A := A) (B := B) (.inl (.inl .revealDhSecrets)) = true := rfl

theorem isRevealDhSecretsQ_eq_false {S : Setup} {A B : Type} {t : (KeyIndQuery S ⊕ A) ⊕ B}
    (hne : t ≠ .inl (.inl .revealDhSecrets)) :
    isRevealDhSecretsQ t = false := by
  rcases t with (kq | _) | _ <;> try rfl
  cases kq with | revealDhSecrets => exact absurd rfl hne | _ => rfl

theorem env_get_zero {S₀ : Sig} {Γ : List (Ty S₀)} {t : Ty S₀}
    (x : t.denote) (ρ : Env Γ) : (Env.cons x ρ).get .zero = x := rfl

theorem env_get_succ {S₀ : Sig} {Γ : List (Ty S₀)} {t u : Ty S₀}
    (x : u.denote) (ρ : Env Γ) (v : ReductionDsl.Var Γ t) :
    (Env.cons x ρ).get (.succ v) = ρ.get v := rfl

theorem isRevealDhSecretsE2EE_eval (S : Setup) (ℓ : ℕ) {Pt : Type}
    (P : Primitives) (C : Crypto) (K : MlKem)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    {σ : Ty (atomicSig ℓ Pt)} (s : σ.denote) (t : (BhG S ℓ).Domain) :
    (isRevealDhSecretsE2EE S ℓ P C K decT encT (σ := σ)).eval
        (.cons s (.cons ((e2eTargetGameCodec S ℓ Pt).qenc t) .nil)) =
      isRevealDhSecretsQ t := by
  rcases t with (kq | _) | _ <;> try rfl
  cases kq <;> rfl

/-- Zero-op `atomicE2EOps` copy of `HndlPrefixRevDh.extractDhSecretsSumClampedE`. -/
@[expose] def extractDhSecretsSumClampedE2EE (S : Setup) (ℓ : ℕ) {Pt : Type}
    (P : Primitives) (C : Crypto) (K : MlKem)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (nDh : ℕ) :
    Expr (atomicE2EOps ℓ P C K decT encT)
      [PrefixExecSigmaTy S ℓ Pt, (e2eTargetGameCodec S ℓ Pt).Q]
      (dhSecretsT (ℓ := ℓ) (Pt := Pt)) :=
  let stOf : ∀ {Γ}, Expr (atomicE2EOps ℓ P C K decT encT) Γ (PrefixExecSigmaTy S ℓ Pt) →
      Expr (atomicE2EOps ℓ P C K decT encT) Γ
        (liftTy (Pt := Pt) (e2eKeyIndStateTy ℓ S)) :=
    fun sE => .fst (.snd (.snd (.snd (.snd (.snd (.fst sE))))))
  let st0 := stOf (.var .zero)
  let ikE := Expr.mapB (min nDh S.N_id) (.fst (.snd st0)) (.fst (.snd (.var .zero)))
  .letE ikE
    (let st1 := stOf (.var (.succ .zero))
     let rem1 := Expr.sub (.nat nDh) (.len (.var .zero))
     let spkRaw := Expr.mapB (min nDh S.N_spk_tot) (.fst (.snd (.snd st1)))
       (.fst (.snd (.var .zero)))
     .letE (.take rem1 spkRaw)
       (let st2 := stOf (.var (.succ (.succ .zero)))
        let rem2 := Expr.sub (.sub (.nat nDh) (.len (.var (.succ .zero)))) (.len (.var .zero))
        let opkRaw := Expr.mapB (min nDh S.N_opk_tot) (.fst (.snd (.snd (.snd st2))))
          (.fst (.snd (.var .zero)))
        .letE (.take rem2 opkRaw)
          (let st3 := stOf (.var (.succ (.succ (.succ .zero))))
           let rem3 := Expr.sub
             (.sub (.sub (.nat nDh) (.len (.var (.succ (.succ .zero)))))
               (.len (.var (.succ .zero))))
             (.len (.var .zero))
           let ekRaw := Expr.mapB (min nDh S.N_send_tot) (.fst (.snd (.snd (.snd (.snd st3)))))
             (.fst (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.var .zero)))))))))))
           .pair (.var (.succ (.succ .zero)))
             (.pair (.var (.succ .zero))
               (.pair (.var .zero) (.take rem3 ekRaw))))))

theorem extractDhSecretsSumClampedE2EE_eval (S : Setup) (ℓ : ℕ) {Pt : Type}
    (P : Primitives) (C : Crypto) (K : MlKem)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (nDh : ℕ)
    (s : (PrefixExecSigmaTy S ℓ Pt).denote) (q : (e2eTargetGameCodec S ℓ Pt).Q.denote) :
    (extractDhSecretsSumClampedE2EE S ℓ P C K decT encT nDh).eval (.cons s (.cons q .nil)) =
      extractDhSecretsVal S ℓ Pt nDh s := by
  rw [extractDhSecretsVal_eq]
  simp only [extractDhSecretsSumClampedE2EE, Expr.eval, Env.get]

/-- `atomicE2EOps` bundle 32-byte key-length check matching `qEncBundle32OkPureE`. -/
@[expose] def hndlBundle32OkE2EE (ℓ : ℕ) {Pt : Type} [BitCodec Pt]
    (P : Primitives) (C : Crypto) (K : MlKem)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (bE : Expr (atomicE2EOps ℓ P C K decT encT) Γ (bundleT (ℓ := ℓ) (Pt := Pt))) :
    Expr (atomicE2EOps ℓ P C K decT encT) Γ .bool :=
  let op32 : (atomicE2EOps ℓ P C K decT encT).Op := Sum.inl (Sum.inl (AtomicPureOp.pbytesLen 32))
  .letE bE
    (.and
      (.and
        (.eqN (.op op32 (.fst (.var .zero))) (.nat 32))
        (.eqN (.op op32 (.fst (.snd (.snd (.var .zero))))) (.nat 32)))
      (.caseOpt (.fst (.snd (.snd (.snd (.snd (.var .zero))))))
        (.bool true)
        (.eqN (.op op32 (.snd (.var .zero))) (.nat 32))))

@[expose] def hndlQEncBundle32OkE2EE (S : Setup) (ℓ : ℕ) {Pt : Type} [BitCodec Pt]
    (P : Primitives) (C : Crypto) (K : MlKem)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    {σ : Ty (atomicSig ℓ Pt)} :
    Expr (atomicE2EOps ℓ P C K decT encT) [σ, (e2eTargetGameCodec S ℓ Pt).Q] .bool :=
  .caseSum (.var (.succ .zero))
    (.caseSum (.var .zero)
      (.caseSum (.var .zero) (.bool true)
      (.caseSum (.var .zero) (.bool true)
      (.caseSum (.var .zero) (.bool true)
      (.caseSum (.var .zero) (.bool true)
      (.caseSum (.var .zero)
        (hndlBundle32OkE2EE ℓ P C K decT encT (.snd (.snd (.var .zero))))
        (.caseSum (.var .zero)
          (hndlBundle32OkE2EE ℓ P C K decT encT (.snd (.snd (.var .zero))))
          (.bool true)))))))
      (.bool true))
    (.bool true)

theorem hndlQEncBundle32OkE2EE_eval_eq_pure (S : Setup) (ℓ : ℕ) {Pt : Type} [BitCodec Pt]
    (P : Primitives) (C : Crypto) (K : MlKem)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    {σ : Ty (atomicSig ℓ Pt)} (ρ : Env [σ, (e2eTargetGameCodec S ℓ Pt).Q]) :
    (hndlQEncBundle32OkE2EE S ℓ P C K decT encT (σ := σ)).eval ρ =
      (qEncBundle32OkPureE S ℓ Pt (σ := σ)).eval ρ := by
  match ρ with
  | .cons s (.cons q .nil) => rcases q with (kq | _) | _ <;> rfl

/-- Lifted `.dhSecretsResp` value expression inside `(e2eTargetGameCodec S ℓ Pt).R`. -/
@[expose] def dhSecretsGameRespE2EE (S : Setup) (ℓ : ℕ) {Pt : Type}
    (P : Primitives) (C : Crypto) (K : MlKem)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (nDh : ℕ) :
    Expr (atomicE2EOps ℓ P C K decT encT)
      [PrefixExecSigmaTy S ℓ Pt, (e2eTargetGameCodec S ℓ Pt).Q]
      (e2eTargetGameCodec S ℓ Pt).R :=
  .inl (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
    (.inl (extractDhSecretsSumClampedE2EE S ℓ P C K decT encT nDh))))))))))))

theorem rdec_dhSecretsGameRespE2EE (S : Setup) (ℓ : ℕ) {Pt : Type}
    (P : Primitives) (C : Crypto) (K : MlKem)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (nDh : ℕ)
    (s : (PrefixExecSigmaTy S ℓ Pt).denote) (q : (e2eTargetGameCodec S ℓ Pt).Q.denote) :
    (e2eTargetGameCodec S ℓ Pt).rdec (.inl (.inl .revealDhSecrets))
        ((dhSecretsGameRespE2EE S ℓ P C K decT encT nDh).eval (.cons s (.cons q .nil))) =
      extractDhSecretsResp S ℓ Pt nDh s := by
  dsimp only [dhSecretsGameRespE2EE, Expr.eval]
  rw [extractDhSecretsSumClampedE2EE_eval]; rfl

/-- Semantic HNDL 2-stage prefix reduction on `atomicE2EOps`: identical to `hndlPrefixRedRaw`
except `.revealDhSecrets` deterministically returns `dhSecretsGameRespE2EE` without mutating
state. -/
@[expose] def hndlPrefixRedSemantic {Pt : Type}
    (S : Setup) (ℓ : ℕ) (P : Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (b : QueryBudget) (qStart qDR qInst k : ℕ) :
    TwoStageCostedReduction (atomicE2EOps ℓ P C K decT encT)
      (e2eSessionTargetIface ℓ Pt) (BhG S ℓ) (e2eTargetGameCodec S ℓ Pt)
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool :=
  let R0 := hndlPrefixRedRaw S ℓ P C K qep decT encT b qStart qDR qInst k
  let nDh := min (min b.q_on b.q_total) S.N_dh
  let dhR := dhSecretsGameRespE2EE S ℓ P C K decT encT nDh
  { R0 with
    handlePre := Comp.ite (isRevealDhSecretsE2EE S ℓ P C K decT encT)
      (.ret (.inl (.pair dhR (.var .zero)))) R0.handlePre
    handlePost := Comp.ite (isRevealDhSecretsE2EE S ℓ P C K decT encT)
      (.ret (.pair dhR (.var .zero))) R0.handlePost }

/-- Guarded variant of `hndlPrefixRedSemantic`: checks `isRevealDhSecretsE2EE` first, then wraps
the `else` branch with `hndlQEncBundle32OkE2EE` (matching `hndlPrefixRedGuarded` on every
non-`.revealDhSecrets` query). -/
@[expose] def hndlPrefixRedSemanticGuarded {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (P : Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (b : QueryBudget) (qStart qDR qInst k : ℕ) :
    TwoStageCostedReduction (atomicE2EOps ℓ P C K decT encT)
      (e2eSessionTargetIface ℓ Pt) (BhG S ℓ) (e2eTargetGameCodec S ℓ Pt)
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool :=
  let R0 := hndlPrefixRedRaw S ℓ P C K qep decT encT b qStart qDR qInst k
  let nDh := min (min b.q_on b.q_total) S.N_dh
  let dhR := dhSecretsGameRespE2EE S ℓ P C K decT encT nDh
  { R0 with
    handlePre := Comp.ite (isRevealDhSecretsE2EE S ℓ P C K decT encT)
      (.ret (.inl (.pair dhR (.var .zero))))
      (Comp.ite (hndlQEncBundle32OkE2EE S ℓ P C K decT encT) R0.handlePre
        (.ret (.inl (.pair (.inl (.inl (.inl .unit))) (.var .zero)))))
    handlePost := Comp.ite (isRevealDhSecretsE2EE S ℓ P C K decT encT)
      (.ret (.pair dhR (.var .zero)))
      (Comp.ite (hndlQEncBundle32OkE2EE S ℓ P C K decT encT) R0.handlePost
        (.ret (.pair (.inl (.inl (.inl .unit))) (.var .zero)))) }

theorem hndlPrefixRedSemantic_handlePre_eval {Pt : Type}
    (S : Setup) (ℓ : ℕ) (P : Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (b : QueryBudget) (qStart qDR qInst k : ℕ)
    (s : (hndlPrefixRedSemantic S ℓ P C K qep decT encT b qStart qDR qInst k).σ.denote)
    (t : (BhG S ℓ).Domain) :
    (hndlPrefixRedSemantic S ℓ P C K qep decT encT b qStart qDR qInst k).handlePre.eval
        (.cons s (.cons ((e2eTargetGameCodec S ℓ Pt).qenc t) .nil)) =
      if isRevealDhSecretsQ t = true then
        pure (.inl (((dhSecretsGameRespE2EE S ℓ P C K decT encT
          (min (min b.q_on b.q_total) S.N_dh)).eval
          (.cons s (.cons ((e2eTargetGameCodec S ℓ Pt).qenc t) .nil))), s))
      else
        (hndlPrefixRedRaw S ℓ P C K qep decT encT b qStart qDR qInst k).handlePre.eval
          (.cons s (.cons ((e2eTargetGameCodec S ℓ Pt).qenc t) .nil)) := by
  let s0 : (hndlPrefixRedRaw S ℓ P C K qep decT encT b qStart qDR qInst k).σ.denote := s
  change (if (isRevealDhSecretsE2EE S ℓ P C K decT encT).eval
        (.cons s0 (.cons ((e2eTargetGameCodec S ℓ Pt).qenc t) .nil)) = true then _ else _) = _
  rw [isRevealDhSecretsE2EE_eval]; rfl

theorem hndlPrefixRedSemantic_handlePost_eval {Pt : Type}
    (S : Setup) (ℓ : ℕ) (P : Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (b : QueryBudget) (qStart qDR qInst k : ℕ)
    (s : (hndlPrefixRedSemantic S ℓ P C K qep decT encT b qStart qDR qInst k).σ.denote)
    (t : (BhG S ℓ).Domain) :
    (hndlPrefixRedSemantic S ℓ P C K qep decT encT b qStart qDR qInst k).handlePost.eval
        (.cons s (.cons ((e2eTargetGameCodec S ℓ Pt).qenc t) .nil)) =
      if isRevealDhSecretsQ t = true then
        pure (((dhSecretsGameRespE2EE S ℓ P C K decT encT
          (min (min b.q_on b.q_total) S.N_dh)).eval
          (.cons s (.cons ((e2eTargetGameCodec S ℓ Pt).qenc t) .nil))), s)
      else
        (hndlPrefixRedRaw S ℓ P C K qep decT encT b qStart qDR qInst k).handlePost.eval
          (.cons s (.cons ((e2eTargetGameCodec S ℓ Pt).qenc t) .nil)) := by
  let s0 : (hndlPrefixRedRaw S ℓ P C K qep decT encT b qStart qDR qInst k).σ.denote := s
  change (if (isRevealDhSecretsE2EE S ℓ P C K decT encT).eval
        (.cons s0 (.cons ((e2eTargetGameCodec S ℓ Pt).qenc t) .nil)) = true then _ else _) = _
  rw [isRevealDhSecretsE2EE_eval]; rfl

theorem hndlPrefixRedSemanticGuarded_handlePre_eval {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (P : Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (b : QueryBudget) (qStart qDR qInst k : ℕ)
    (s : (hndlPrefixRedSemanticGuarded S ℓ P C K qep decT encT b qStart qDR qInst k).σ.denote)
    (t : (BhG S ℓ).Domain) :
    (hndlPrefixRedSemanticGuarded S ℓ P C K qep decT encT b qStart qDR qInst k).handlePre.eval
        (.cons s (.cons ((e2eTargetGameCodec S ℓ Pt).qenc t) .nil)) =
      if isRevealDhSecretsQ t = true then
        pure (.inl (((dhSecretsGameRespE2EE S ℓ P C K decT encT
          (min (min b.q_on b.q_total) S.N_dh)).eval
          (.cons s (.cons ((e2eTargetGameCodec S ℓ Pt).qenc t) .nil))), s))
      else if (qEncBundle32OkPureE S ℓ Pt
          (σ := (hndlPrefixRedRaw S ℓ P C K qep decT encT b qStart qDR qInst k).σ)).eval
          (.cons s (.cons ((e2eTargetGameCodec S ℓ Pt).qenc t) .nil)) = true then
        (hndlPrefixRedRaw S ℓ P C K qep decT encT b qStart qDR qInst k).handlePre.eval
          (.cons s (.cons ((e2eTargetGameCodec S ℓ Pt).qenc t) .nil))
      else
        pure (.inl (.inl (.inl (.inl ())), s)) := by
  let s0 : (hndlPrefixRedRaw S ℓ P C K qep decT encT b qStart qDR qInst k).σ.denote := s
  change (if (isRevealDhSecretsE2EE S ℓ P C K decT encT).eval
        (.cons s0 (.cons ((e2eTargetGameCodec S ℓ Pt).qenc t) .nil)) = true then _
      else if (hndlQEncBundle32OkE2EE S ℓ P C K decT encT).eval
        (.cons s0 (.cons ((e2eTargetGameCodec S ℓ Pt).qenc t) .nil)) = true then _ else _) = _
  rw [isRevealDhSecretsE2EE_eval, hndlQEncBundle32OkE2EE_eval_eq_pure]; rfl

theorem hndlPrefixRedSemanticGuarded_handlePost_eval {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (P : Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (b : QueryBudget) (qStart qDR qInst k : ℕ)
    (s : (hndlPrefixRedSemanticGuarded S ℓ P C K qep decT encT b qStart qDR qInst k).σ.denote)
    (t : (BhG S ℓ).Domain) :
    (hndlPrefixRedSemanticGuarded S ℓ P C K qep decT encT b qStart qDR qInst k).handlePost.eval
        (.cons s (.cons ((e2eTargetGameCodec S ℓ Pt).qenc t) .nil)) =
      if isRevealDhSecretsQ t = true then
        pure (((dhSecretsGameRespE2EE S ℓ P C K decT encT
          (min (min b.q_on b.q_total) S.N_dh)).eval
          (.cons s (.cons ((e2eTargetGameCodec S ℓ Pt).qenc t) .nil))), s)
      else if (qEncBundle32OkPureE S ℓ Pt
          (σ := (hndlPrefixRedRaw S ℓ P C K qep decT encT b qStart qDR qInst k).σ)).eval
          (.cons s (.cons ((e2eTargetGameCodec S ℓ Pt).qenc t) .nil)) = true then
        (hndlPrefixRedRaw S ℓ P C K qep decT encT b qStart qDR qInst k).handlePost.eval
          (.cons s (.cons ((e2eTargetGameCodec S ℓ Pt).qenc t) .nil))
      else
        pure (.inl (.inl (.inl ())), s) := by
  let s0 : (hndlPrefixRedRaw S ℓ P C K qep decT encT b qStart qDR qInst k).σ.denote := s
  change (if (isRevealDhSecretsE2EE S ℓ P C K decT encT).eval
        (.cons s0 (.cons ((e2eTargetGameCodec S ℓ Pt).qenc t) .nil)) = true then _
      else if (hndlQEncBundle32OkE2EE S ℓ P C K decT encT).eval
        (.cons s0 (.cons ((e2eTargetGameCodec S ℓ Pt).qenc t) .nil)) = true then _ else _) = _
  rw [isRevealDhSecretsE2EE_eval, hndlQEncBundle32OkE2EE_eval_eq_pure]; rfl

end SemanticDefs

/-! ## §2. Step 1 — `hndlPrefixRedSemantic` = `bhHndlPrefixRedWithSessionTracked` -/

section Step1Sim

abbrev prefixSubsHndl {Pt : Type} (S : Setup) (ℓ : ℕ)
    (P : Primitives) (C : Crypto) (K : MlKem)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (b0 : QueryBudget) (qStart : ℕ) :
    HaltedPrefixSubprograms S (Pt := Pt) ℓ P C K decT encT (KemFailSessionTrack C.F Bytes) :=
  let nInst := min qStart (min b0.q_total S.N_send_tot)
  let subs0 := prefixSubprogramsHalted (Pt := Pt) S ℓ P C K decT encT qStart
  { subs0 with
    promoteSlotKC := fun _ {_} kE idxOptE σE => subs0.promoteSlotKC nInst kE idxOptE σE
    promoteSlotKCost := fun _ => subs0.promoteSlotKCost nInst
    promoteSlotKSize := fun _ => subs0.promoteSlotKSize nInst
    promoteSlotKC_cost := fun _ {_} kE idxOptE σE => subs0.promoteSlotKC_cost nInst kE idxOptE σE
    promoteSlotKC_size := fun _ {_} kE idxOptE σE => subs0.promoteSlotKC_size nInst kE idxOptE σE
    promoteSlotKC_queries := fun _ {_} kE idxOptE σE w =>
      subs0.promoteSlotKC_queries nInst kE idxOptE σE w }

private theorem prefixHndl_endpointCost_le
    (S : Setup) (b0 : QueryBudget) (qStart qInst qep ℓ : ℕ) :
    42 + 150 + 80 + finishPrefixHaltedClampedCost S b0 qStart + 60 ≤
      2 ^ 10 * e2ePerStepWeightedFactor S b0 qStart qInst qep ℓ +
        2 ^ 13 * min qStart (min b0.q_total S.N_send_tot) * e2eFreshScanInnerFactor S b0 := by
  dsimp only [finishPrefixHaltedClampedCost, finishPrefixClampedCost]
  set F := e2eFreshScanInnerFactor S b0
  set W := e2ePerStepWeightedFactor S b0 qStart qInst qep ℓ
  set nInst := min qStart (min b0.q_total S.N_send_tot)
  have hj : maxForwardJumps = 25000 := rfl
  have hInitStep : initStillFreshStepCost (min b0.q_total S.N_id) (min b0.q_total S.N_spk_tot)
      (min b0.q_total S.N_recv_tot) ≤ 2 ^ 13 * F := by
    dsimp only [initStillFreshStepCost, F, e2eFreshScanInnerFactor]; omega
  have hSendMul : nInst * initStillFreshStepCost (min b0.q_total S.N_id) (min b0.q_total S.N_spk_tot)
      (min b0.q_total S.N_recv_tot) ≤ 2 ^ 13 * nInst * F :=
    (Nat.mul_le_mul_left nInst hInitStep).trans (le_of_eq (by ring))
  have hTail : 24 * min b0.q_total S.N_send_tot + 2 * drvWonCost nInst + 512 ≤ 2 ^ 10 * W := by
    dsimp only [drvWonCost, nInst, W, e2ePerStepWeightedFactor]; omega
  omega

private theorem prefixHndl_stepCost_le
    (S : Setup) (b0 : QueryBudget) (qStart qInst qep ℓ : ℕ) :
    let nInst := min qStart (min b0.q_total S.N_send_tot)
    max (max (kiStepHaltedClampedCost S qStart b0)
          (localStartHaltedClampedCost S b0 qStart + (promoteSlotKHaltedCost nInst + nInst + 30)))
        (max (extSmStepHaltedCost ℓ b0 nInst) (haltedStepLocalSmCost ℓ b0 qStart qInst qep)) +
      2 * nInst + 184 ≤ 2 ^ 10 * e2ePerStepWeightedFactor S b0 qStart qInst qep ℓ := by
  dsimp only
  have hdiv : ℓ / 32 ≤ ℓ := Nat.div_le_self ℓ 32
  have hj : maxForwardJumps = 25000 := rfl
  have hsm := haltedStepLocalSmCost_le ℓ b0 qStart qInst qep
  unfold kiStepHaltedClampedCost localStartHaltedClampedCost promoteSlotKHaltedCost
    extSmStepHaltedCost pqxdh1KeyRealStepClampedCost
    pqxdhTestStepCost
    pqxdhRevealSpkStepCost
    promoteSlotKCost
    extSmStepCost e2ePerStepWeightedFactor
  set nId := min b0.q_total S.N_id; set nSpk := min b0.q_total S.N_spk_tot
  set nOpk := min b0.q_total S.N_opk_tot; set nSend := min b0.q_total S.N_send_tot
  set nRecv := min b0.q_total S.N_recv_tot; set nInst := min qStart nSend
  set lq := Nat.log 2 qep
  set M := 1020 * b0.q_total + 300 * nOpk + 800 * nInst + 800 * qInst + 4 * lq +
    9000 * (nId + nSpk + nSend + nRecv) + 10 * ℓ + 19000000
  have hm : max (max
        (168 * b0.q_total + 80 * nInst + (600 * nId + 3500 * nSpk + 300 * nOpk + 7100 * nSend +
          7200 * nRecv + 300 * b0.q_total + 12200) + 2000)
        (700 * nInst + 1020 * b0.q_total + 6600 * nSpk + (1750 * nSend + 1750 * nRecv + 600) +
          (200 * nSpk + 300) + 100000 + (68 * nInst + 700 + 20 + nInst + 30)))
      (max (220 * nInst + 300 * b0.q_total + 310 * b0.q_total + 2 * (ℓ / 32) + 37100 + 20)
        (haltedStepLocalSmCost ℓ b0 qStart qInst qep)) ≤ M :=
    max_le (max_le (by dsimp only [M]; omega) (by dsimp only [M]; omega))
      (max_le (by dsimp only [M]; omega) (by dsimp only [M]; omega))
  dsimp only [M] at hm; omega

private theorem prefixHndl_sizeBound_le
    (S : Setup) (b0 : QueryBudget) (qStart qDR qInst qep ℓ : ℕ) :
    let nInst := min qStart (min b0.q_total S.N_send_tot)
    42 + 50 + 80 + finishPrefixHaltedClampedSize S b0 qStart +
      2 * kiStepHaltedClampedSize S qStart b0 + 2 * localStartHaltedClampedSize S b0 qStart +
      (promoteSlotKHaltedSize nInst + _root_.ReductionDsl.bits nInst + 30) +
      extSmStepHaltedSize b0 nInst + 2 * haltedStepLocalSmSize b0 qStart qInst qep +
      3 * _root_.ReductionDsl.bits qStart + 200 ≤
      1100000 + 1300 * _root_.ReductionDsl.bits (bhE2ECostBudget S b0 qStart qDR qInst qep ℓ) := by
  dsimp only
  have hsm := haltedStepLocalSmSize_le S ℓ b0 qStart qDR qInst qep
  obtain ⟨hbTot, hbSt, _, _, _, hbId, hbSpk, hbOpk, hbSend, hbRecv, hbInst, -⟩ :=
    params_bits_le_budget S b0 qStart qDR qInst qep ℓ
  dsimp only [finishPrefixHaltedClampedSize, finishPrefixClampedSize, kiStepHaltedClampedSize,
    localStartHaltedClampedSize, promoteSlotKHaltedSize, extSmStepHaltedSize]
  generalize _root_.ReductionDsl.bits (bhE2ECostBudget S b0 qStart qDR qInst qep ℓ) = bB at *
  omega

private theorem prefixSubsHndl_valid {Pt : Type} (S : Setup) (ℓ : ℕ)
    (P : Primitives) (C : Crypto) (K : MlKem)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (b0 : QueryBudget) (qStart qInst qep : ℕ) :
    ValidHaltedPrefixSubprogramsInst
      (prefixSubsHndl (Pt := Pt) S ℓ P C K decT encT b0 qStart)
      (kemFailSessionTracker (ℓ := ℓ) C.F K)
      (KemBridgeTrackInvLocal C.F K) b0 qStart qInst qep where
  track_valid := kemBridgeTrackInvLocal_validSimTrackInv C.F K
  endpointCost_le := prefixHndl_endpointCost_le S b0 qStart qInst qep ℓ
  stepCost_le := prefixHndl_stepCost_le S b0 qStart qInst qep ℓ
  sizeBound_le := fun qDR => ⟨1100000, 1300, by omega, by omega,
    prefixHndl_sizeBound_le S b0 qStart qDR qInst qep ℓ⟩
  kiStepC_eval := fun hP {_} hPrins hMeta hst {_} σE kqE ρ kq hσ hkq =>
    kiStepHaltedClampedC_eval qStart qep b0 hP σE kqE ρ _ kq hσ hkq hPrins hMeta hst
  localStartHaltedC_eval := fun bm {_} hMir hst hTracks {_} σHE sidE ρ sid hσH hsid =>
    localStartHaltedClampedC_eval b0 qStart bm σHE sidE ρ _ sid hσH hsid hMir hst hTracks
  promoteSlotKC_eval := fun {σH} hInstLen {Γ} kE idxOptE σE ρ k idx? hk hkE hidx hσ => by
    dsimp only [prefixSubsHndl, prefixSubprogramsHalted] at σE hσ ⊢
    set nInst := min qStart (min b0.q_total S.N_send_tot)
    have htrue : decide (k < nInst) = true := decide_eq_true hk
    simp only [Comp.eval, Expr.eval, Expr.v0, Env.get, pure_bind, hkE, hidx, htrue, ↓reduceIte]
    have hp := promoteSlotKHaltedC_eval (S := S) (ℓ := ℓ) (Pt := Pt) (P := P) (C := C) (K := K)
      (decT := decT) (encT := encT) nInst (Γ := .prod .nat (.prod (.opt .nat) (drvTy S ℓ Pt)) :: Γ)
      (.fst .v0) (.fst (.snd .v0)) (.snd (.snd .v0)) (.cons (k, (idx?, σE.eval ρ)) ρ) σH.1 hσ hInstLen
    dsimp only [Expr.eval, Expr.v0, Env.get] at hp
    refine hp.trans ?_
    change pure (promoteSlotKHaltedEnc (bhPromoteSlotK k idx? σH.1)) = _
    rcases bhPromoteSlotK k idx? σH.1 with ⟨_, _⟩ | ⟨_, _, _⟩ <;> rfl
  extSmStepC_eval := fun {_ _} hMir hMeta _ {_} kE σE sqE ρ sq _ hkE hσ hsq =>
    extSmStepHaltedC_eval b0 (min qStart (min b0.q_total S.N_send_tot)) kE σE sqE ρ _ _ sq hkE hσ hsq hMir hMeta
  haltedStepLocalSmC_eval := fun {_} hInstLen hMeta hCorr hRev hPrin hSess hEp hTrLen hTrInv
      {_} σHE idxE sqE ρ i sq hσH hidx hsq =>
    haltedStepLocalSmGenC_eval
      (haltedDrStepOps (Pt := Pt) ℓ P C K decT encT)
      (e2eSessionTargetIface ℓ Pt) rfl b0 qStart qInst qep σHE idxE sqE ρ _ i sq
      hσH hidx hsq hInstLen hMeta hCorr hRev hPrin hSess hEp hTrLen
      (fun st hst => ⟨(hTrInv st hst).1, (hTrInv st hst).2, (hTrInv st hst).3, (hTrInv st hst).4⟩)
  finishPrefixC_eval := fun hP {_} hInsts hTested hResp hst {_} σE bOutE flipE ρ bOut flip hσ hb hfl => by
    have hf := finishPrefixHaltedClampedC_eval (S := S) (ℓ := ℓ) (Pt := Pt) (P := P) (C := C) (K := K)
      (decT := decT) (encT := encT) b0 qStart hP σE bOutE flipE ρ _ hσ hInsts hTested hResp hst
    rw [hb, hfl] at hf; exact hf

private def dhSumOf {S : Setup} (st : KeyIndState S) : ℕ :=
  st.principals.length + st.spkBundles.length + st.opkEntries.length + st.sessions.length

private theorem st_run_pure_loc {σ : Type} {m : Type → Type} [Monad m] {α : Type}
    (a : α) (s : σ) : (pure a : StateT σ m α).run s = pure (a, s) := rfl

private theorem st_run_get_bind_loc {σ : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    {α : Type} (k : σ → StateT σ m α) (s : σ) : (MonadState.get >>= k).run s = (k s).run s :=
  pure_bind (s, s) _

private theorem st_run_set_bind_loc {σ : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    {α : Type} (s' : σ) (k : PUnit → StateT σ m α) (s : σ) :
    (MonadStateOf.set s' >>= k).run s = (k PUnit.unit).run s' :=
  pure_bind (PUnit.unit, s') _

private theorem st_run_set_loc {σ : Type} {m : Type → Type} [Monad m]
    (s' s : σ) : (MonadStateOf.set s' : StateT σ m PUnit).run s = pure (PUnit.unit, s') := rfl

private theorem st_run_lift_bind_loc {σ : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    {α β : Type} (x : m α) (k : α → StateT σ m β) (s : σ) :
    ((liftM x : StateT σ m α) >>= k).run s = (x >>= fun a => (k a).run s) := by
  change ((x >>= fun a => pure (a, s)) >>= fun p => (k p.1).run p.2) = _
  simp only [LawfulMonad.bind_assoc, pure_bind]

private theorem st_ite_dhSum_le {S : Setup} {c : Bool} {r : KeyIndResponse}
    {x : StateT (KeyIndState S) ProbComp KeyIndResponse}
    {st : KeyIndState S} {out : KeyIndResponse × KeyIndState S} {k : ℕ}
    (h : out ∈ support ((if c = true then pure r else x).run st))
    (hx : out ∈ support (x.run st) → dhSumOf out.2 ≤ dhSumOf st + k) :
    dhSumOf out.2 ≤ dhSumOf st + k := by
  cases c with
  | true =>
      simp only [↓reduceIte, st_run_pure_loc, support_pure, Set.mem_singleton_iff] at h
      subst h; exact Nat.le_add_right _ _
  | false => simp only [Bool.false_eq_true, ↓reduceIte] at h; exact hx h

private theorem st_pure_dhSum {S : Setup} {r : KeyIndResponse} {st : KeyIndState S}
    {out : KeyIndResponse × KeyIndState S} {k : ℕ}
    (h : out ∈ support ((pure r : StateT (KeyIndState S) ProbComp KeyIndResponse).run st)) :
    dhSumOf out.2 ≤ dhSumOf st + k := by
  simp only [st_run_pure_loc, support_pure, Set.mem_singleton_iff] at h; subst h; exact Nat.le_add_right _ _

local macro "st_opt " h:ident "," e:term : tactic =>
  `(tactic| (cases ho : $e
             case none => rw [ho] at $h:ident; exact st_pure_dhSum $h:ident
             rw [ho] at $h:ident; dsimp only at $h:ident))

private theorem st_set_pure_dhSum_le {S : Setup} {st st' : KeyIndState S} {r : KeyIndResponse}
    {out : KeyIndResponse × KeyIndState S} {k : ℕ}
    (h : out ∈ support (((MonadStateOf.set st' : StateT _ ProbComp _) >>= fun _ => pure r).run st))
    (hle : dhSumOf st' ≤ dhSumOf st + k) : dhSumOf out.2 ≤ dhSumOf st + k := by
  simp only [st_run_set_bind_loc, st_run_pure_loc, support_pure, Set.mem_singleton_iff] at h
  subst h; exact hle

private theorem recordKeyIndResp_dhSum_eq {S : Setup} {P : Primitives}
    (r : KeyIndRespEntry S) {st : KeyIndState S} {out : Unit × KeyIndState S}
    (hmem : out ∈ support ((recordKeyIndResp S P r).run st)) :
    dhSumOf out.2 = dhSumOf st := by
  unfold recordKeyIndResp at hmem; simp only [st_run_get_bind_loc] at hmem
  cases h : st.sessions.find? (fun s => keyIndPartner P s r) with
  | none =>
      rw [h] at hmem; dsimp only at hmem
      simp only [st_run_lift_bind_loc, st_run_set_loc,
        mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hmem
      rcases hmem with ⟨_, _, rfl⟩; rfl
  | some _ =>
      rw [h] at hmem; dsimp only at hmem
      simp only [pure_bind, st_run_set_loc, support_pure, Set.mem_singleton_iff] at hmem
      rcases hmem with rfl; rfl

private theorem runKeyIndInitiate_false_dhSum_step {S : Setup} {P : Primitives}
    {sid : SignalPqxdh.SessionId S} {u : Fin S.N_id} {bundle : SignalPqxdh.PreKeyBundleInput}
    {st : KeyIndState S} {out : KeyIndResponse × KeyIndState S}
    (hmem : out ∈ support ((runKeyIndInitiate false S P sid u bundle).run st)) :
    dhSumOf out.2 ≤ dhSumOf st + 1 := by
  unfold runKeyIndInitiate evalHkdfOrRo at hmem; simp only [st_run_get_bind_loc] at hmem
  refine st_ite_dhSum_le hmem fun hmem => ?_
  st_opt hmem, st.principals.find? (fun (idx, _) => idx == u.val)
  refine st_ite_dhSum_le hmem fun hmem => ?_
  simp only [st_run_lift_bind_loc, mem_support_bind_iff] at hmem
  rcases hmem with ⟨_, _, _, _, hmem⟩
  refine st_ite_dhSum_le hmem fun hmem => ?_
  st_opt hmem, P.kemEncaps bundle.pqspkB _
  simp only [Bool.not_false, ↓reduceIte, st_run_lift_bind_loc, pure_bind] at hmem
  cases h3 : keyIndPartnerRandKey? P st.respSessions _ with
  | none =>
      rw [h3] at hmem; dsimp only at hmem
      simp only [st_run_lift_bind_loc, st_run_set_bind_loc, mem_support_bind_iff] at hmem
      rcases hmem with ⟨_, _, hmem⟩
      split at hmem <;>
        (simp only [st_run_pure_loc, support_pure, Set.mem_singleton_iff] at hmem
         subst hmem; dsimp only [dhSumOf]; simp only [List.length_cons]; omega)
  | some _ =>
      rw [h3] at hmem; dsimp only at hmem
      simp only [st_run_set_bind_loc] at hmem
      split at hmem <;>
        (simp only [st_run_pure_loc, support_pure, Set.mem_singleton_iff] at hmem
         subst hmem; dsimp only [dhSumOf]; simp only [List.length_cons]; omega)

private theorem acceptResp_dhSum_step_loc {S : Setup} {P : Primitives}
    {stR : KeyIndState S} {r : KeyIndRespEntry S}
    {k : Unit → StateT (KeyIndState S) ProbComp KeyIndResponse}
    {out : KeyIndResponse × KeyIndState S}
    (hmem : out ∈ support ((recordKeyIndResp S P r >>= k).run stR))
    (hk : ∀ u s o, o ∈ support ((k u).run s) → o.2 = s) : dhSumOf out.2 = dhSumOf stR := by
  rw [StateT.run_bind, mem_support_bind_iff] at hmem
  rcases hmem with ⟨⟨u, s1⟩, hp, hrest⟩
  rw [hk u s1 out hrest]; exact recordKeyIndResp_dhSum_eq r hp

private theorem acceptOPK_dhSum_step_loc {S : Setup} {P : Primitives}
    (k : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk) (hdr : HandshakeHdr)
    {st : KeyIndState S} {out : KeyIndResponse × KeyIndState S}
    (hmem : out ∈ support ((pqxdhKeyIndImpl1KeyReal S P (.acceptOPK k j o hdr)).run st)) :
    dhSumOf out.2 ≤ dhSumOf st + 1 := by
  unfold pqxdhKeyIndImpl1KeyReal pqxdhKeyIndImpl evalHkdfOrRo at hmem
  simp only [st_run_get_bind_loc] at hmem
  refine st_ite_dhSum_le hmem fun hmem => st_ite_dhSum_le hmem fun hmem =>
    st_ite_dhSum_le hmem fun hmem => ?_
  st_opt hmem, st.principals.find? (fun (idx, _) => idx == k.val)
  st_opt hmem, st.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val))
  st_opt hmem, st.opkEntries.find? (fun (idx, _) => idx == (k.val, j.val, o.val))
  refine st_ite_dhSum_le hmem fun hmem => ?_
  st_opt hmem, SignalPqxdh.Model.acceptKeys P _
  st_opt hmem, P.kemDecaps _ _
  simp only [Bool.not_false, ↓reduceIte, st_run_lift_bind_loc, pure_bind, st_run_set_bind_loc] at hmem
  have hRec := acceptResp_dhSum_step_loc hmem fun _ _ _ ho => by
    split at ho <;> (simp only [st_run_pure_loc, support_pure, Set.mem_singleton_iff] at ho; subst ho; rfl)
  dsimp only [dhSumOf] at hRec ⊢; simp only [List.length_map] at hRec; omega

private theorem acceptNoOPK_dhSum_step_loc {S : Setup} {P : Primitives}
    (k : Fin S.N_id) (j : Fin S.N_recv) (l : Fin S.N_no_opk) (hdr : HandshakeHdr)
    {st : KeyIndState S} {out : KeyIndResponse × KeyIndState S}
    (hmem : out ∈ support ((pqxdhKeyIndImpl1KeyReal S P (.acceptNoOPK k j l hdr)).run st)) :
    dhSumOf out.2 ≤ dhSumOf st + 1 := by
  unfold pqxdhKeyIndImpl1KeyReal pqxdhKeyIndImpl evalHkdfOrRo at hmem
  simp only [st_run_get_bind_loc] at hmem
  refine st_ite_dhSum_le hmem fun hmem => st_ite_dhSum_le hmem fun hmem =>
    st_ite_dhSum_le hmem fun hmem => ?_
  st_opt hmem, st.principals.find? (fun (idx, _) => idx == k.val)
  st_opt hmem, st.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val))
  st_opt hmem, SignalPqxdh.Model.acceptKeys P _
  st_opt hmem, P.kemDecaps _ _
  simp only [Bool.not_false, ↓reduceIte, st_run_lift_bind_loc, pure_bind, st_run_set_bind_loc] at hmem
  have hRec := acceptResp_dhSum_step_loc hmem fun _ _ _ ho => by
    split at ho <;> (simp only [st_run_pure_loc, support_pure, Set.mem_singleton_iff] at ho; subst ho; rfl)
  dsimp only [dhSumOf] at hRec ⊢; omega

private def isDhZeroKiQ {S : Setup} : KeyIndQuery S → Bool
  | .roQuery _ | .testSession _ | .revealSpkSk _ _ => true
  | _ => false

private def isRoKiQ {S : Setup} : KeyIndQuery S → Bool
  | .roQuery _ => true
  | _ => false

/-- Every `pqxdhKeyIndImpl1KeyReal` query increases `dhSumOf st` by at most `1`, and `.roQuery`
/ `.testSession` / `.revealSpkSk` leave `dhSumOf st` unchanged. -/
private theorem pqxdhKeyIndImpl1KeyReal_dhSum_step {S : Setup} {P : Primitives}
    (q : KeyIndQuery S) {st : KeyIndState S} {out : KeyIndResponse × KeyIndState S}
    (hmem : out ∈ support ((pqxdhKeyIndImpl1KeyReal S P q).run st)) :
    dhSumOf out.2 ≤ dhSumOf st + (if isDhZeroKiQ q then 0 else 1) := by
  cases q with
  | initPrin u =>
      unfold pqxdhKeyIndImpl1KeyReal at hmem; simp only [st_run_get_bind_loc] at hmem
      refine st_ite_dhSum_le hmem fun hmem => ?_
      simp only [st_run_lift_bind_loc, st_run_set_bind_loc, st_run_pure_loc,
        mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hmem
      rcases hmem with ⟨_, _, rfl⟩
      dsimp only [dhSumOf, isDhZeroKiQ]; simp only [List.length_cons, Bool.false_eq_true, ↓reduceIte]; omega
  | roQuery secrets =>
      unfold pqxdhKeyIndImpl1KeyReal evalHkdfOrRo at hmem
      simp only [st_run_get_bind_loc, Bool.not_false, ↓reduceIte, st_run_lift_bind_loc,
        pure_bind, st_run_set_bind_loc, st_run_pure_loc, support_pure, Set.mem_singleton_iff] at hmem
      subst hmem; dsimp only [dhSumOf]; omega
  | revealDhSecrets =>
      unfold pqxdhKeyIndImpl1KeyReal at hmem
      simp only [st_run_pure_loc, support_pure, Set.mem_singleton_iff] at hmem
      subst hmem; dsimp only; omega
  | corruptIK u =>
      unfold pqxdhKeyIndImpl1KeyReal pqxdhKeyIndImpl at hmem; simp only [st_run_get_bind_loc] at hmem
      st_opt hmem, st.principals.find? (fun (idx, _) => idx == u.val)
      exact st_set_pure_dhSum_le hmem (by dsimp only [dhSumOf]; simp only [List.length_map]; omega)
  | genSPK u j =>
      unfold pqxdhKeyIndImpl1KeyReal pqxdhKeyIndImpl at hmem; simp only [st_run_get_bind_loc] at hmem
      refine st_ite_dhSum_le hmem fun hmem => ?_
      st_opt hmem, st.principals.find? (fun (idx, _) => idx == u.val)
      simp only [st_run_lift_bind_loc, st_run_set_bind_loc, st_run_pure_loc,
        mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hmem
      rcases hmem with ⟨_, _, _, _, ⟨_, _⟩, _, _, _, rfl⟩
      dsimp only [dhSumOf, isDhZeroKiQ]; simp only [List.length_cons, Bool.false_eq_true, ↓reduceIte]; omega
  | genOPK u j o =>
      unfold pqxdhKeyIndImpl1KeyReal pqxdhKeyIndImpl at hmem; simp only [st_run_get_bind_loc] at hmem
      refine st_ite_dhSum_le hmem fun hmem => ?_
      simp only [st_run_lift_bind_loc, st_run_set_bind_loc, st_run_pure_loc,
        mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hmem
      rcases hmem with ⟨_, _, rfl⟩
      dsimp only [dhSumOf, isDhZeroKiQ]; simp only [List.length_cons, Bool.false_eq_true, ↓reduceIte]; omega
  | initiateOPK u i bundle | initiateNoOPK u i bundle =>
      unfold pqxdhKeyIndImpl1KeyReal pqxdhKeyIndImpl at hmem; simp only [st_run_get_bind_loc] at hmem
      exact st_ite_dhSum_le hmem fun hmem => runKeyIndInitiate_false_dhSum_step hmem
  | acceptOPK k j o hdr => exact acceptOPK_dhSum_step_loc k j o hdr hmem
  | acceptNoOPK k j l hdr => exact acceptNoOPK_dhSum_step_loc k j l hdr hmem
  | testSession sid =>
      unfold pqxdhKeyIndImpl1KeyReal pqxdhKeyIndImpl at hmem; simp only [st_run_get_bind_loc] at hmem
      refine st_ite_dhSum_le hmem fun hmem => ?_
      cases h1 : st.sessions.find? (fun e => e.sid == sid) with
      | none =>
          rw [h1] at hmem; dsimp only at hmem
          st_opt hmem, st.respSessions.find? (fun e => e.sid == sid)
          exact st_set_pure_dhSum_le hmem (by dsimp only [dhSumOf]; omega)
      | some _ =>
          rw [h1] at hmem; dsimp only at hmem
          exact st_set_pure_dhSum_le hmem (by dsimp only [dhSumOf]; simp only [List.length_map]; omega)
  | revealSessionKey sid =>
      unfold pqxdhKeyIndImpl1KeyReal pqxdhKeyIndImpl at hmem; simp only [st_run_get_bind_loc] at hmem
      cases h1 : st.sessions.find? (fun e => e.sid == sid) with
      | none =>
          rw [h1] at hmem; dsimp only at hmem
          st_opt hmem, st.respSessions.find? (fun e => e.sid == sid)
          exact st_ite_dhSum_le hmem fun hmem => st_set_pure_dhSum_le hmem (by dsimp only [dhSumOf]; omega)
      | some _ =>
          rw [h1] at hmem; dsimp only at hmem
          exact st_ite_dhSum_le hmem fun hmem =>
            st_set_pure_dhSum_le hmem (by dsimp only [dhSumOf]; simp only [List.length_map]; omega)
  | revealSpkSk u j =>
      unfold pqxdhKeyIndImpl1KeyReal pqxdhKeyIndImpl at hmem; simp only [st_run_get_bind_loc] at hmem
      st_opt hmem, st.spkBundles.find? (fun (idx, _) => idx == (u.val, j.val))
      exact st_set_pure_dhSum_le hmem (by dsimp only [dhSumOf]; simp only [List.length_map]; omega)
  | registerKey sk =>
      unfold pqxdhKeyIndImpl1KeyReal pqxdhKeyIndImpl at hmem; simp only [st_run_get_bind_loc] at hmem
      st_opt hmem, registerAdvKey P st.advKeys sk
      exact st_set_pure_dhSum_le hmem (by dsimp only [dhSumOf]; omega)

private theorem bhE2EMirror_st_eq {S : Setup} {ℓ : ℕ} (σ : BHE2EDrvState S ℓ)
    (kq : KeyIndQuery S) (kr : KeyIndResponse) :
    (bhE2EMirror σ kq kr).st = σ.st := by
  cases kq <;> cases kr <;> rfl

private theorem bhE2ELocalStartSessionTracked_dhSum_eq {τ : Type} {S : Setup} {ℓ : ℕ}
    (initT : SampledSessionKey → τ) (P : Primitives) (C : Crypto) (K : MlKem)
    (bm : Option Bool) (σH : BHE2EDrvState S ℓ × List τ) (sid : SignalPqxdh.SessionId S)
    {out : Option ℕ × (BHE2EDrvState S ℓ × List τ)}
    (hmem : out ∈ support (bhE2ELocalStartSessionTracked initT (pqxdhKeyIndImpl1KeyHndl S P)
      C K bm σH sid)) :
    dhSumOf out.2.1.st ≤ dhSumOf σH.1.st := by
  unfold bhE2ELocalStartSessionTracked at hmem; dsimp only at hmem
  cases hg : bhE2EGuard σH.1 sid with
  | none =>
      rw [hg] at hmem; simp only [support_pure, Set.mem_singleton_iff] at hmem
      subst hmem; exact le_rfl
  | some tup =>
      rw [hg] at hmem; dsimp only at hmem; rw [mem_support_bind_iff] at hmem
      rcases hmem with ⟨⟨kr1, st1⟩, h1, hmem⟩
      have hs1 := pqxdhKeyIndImpl1KeyReal_dhSum_step (S := S) (P := P) (.testSession sid) h1
      simp only [isDhZeroKiQ, ↓reduceIte, Nat.add_zero] at hs1
      cases kr1 with
      | drKeyResp dk =>
          simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hmem
          rcases hmem with ⟨⟨kr2, st2⟩, h2, ac, _, rfl⟩
          have hs2 := pqxdhKeyIndImpl1KeyReal_dhSum_step (S := S) (P := P) (.revealSpkSk tup.2.2.1 tup.2.2.2) h2
          simp only [isDhZeroKiQ, ↓reduceIte, Nat.add_zero] at hs2
          have hStFin : (bhE2EFinishStartSpk C K bm
              { σH.1 with st := st2 } sid (.drKeyResp dk) kr2 ac).2.st = st2 := by
            unfold bhE2EFinishStartSpk
            cases bhE2EGuard { σH.1 with st := st2 } sid with
            | none => rfl
            | some v =>
                rcases v with ⟨_, _, ⟨_, _⟩⟩
                cases kr2 <;> try rfl
                dsimp only; split_ifs <;> rfl
          dsimp only; rw [hStFin]; omega
      | _ =>
          simp only [support_pure, Set.mem_singleton_iff] at hmem
          subst hmem; exact hs1

private theorem bhE2EStepLocalSmSessionTracked_st_eq {τ : Type} {S : Setup} {ℓ : ℕ} {Pt : Type}
    (T : SessionHaltTracker (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes SampledSessionKey τ)
    (C : Crypto) (K : MlKem) (qep : ℕ) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (σH : BHE2EDrvState S ℓ × List τ) (i : ℕ)
    (sq : (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Domain)
    {out : BHE2ESmResp ℓ × (BHE2EDrvState S ℓ × List τ)}
    (hmem : out ∈ support (bhE2EStepLocalSmSessionTracked T C K qep decT encT σH i sq)) :
    out.2.1.st = σH.1.st ∧ out.2.1.sends = σH.1.sends ∧
    out.2.1.insts.map (·.sid) = σH.1.insts.map (·.sid) := by
  unfold bhE2EStepLocalSmSessionTracked at hmem; dsimp only at hmem
  have hPure : ∀ {r}, out ∈ support (pure (r, σH) : ProbComp _) →
      out.2.1.st = σH.1.st ∧ out.2.1.sends = σH.1.sends ∧
      out.2.1.insts.map (·.sid) = σH.1.insts.map (·.sid) := fun h => by
    simp only [support_pure, Set.mem_singleton_iff] at h; subst h; exact ⟨rfl, rfl, rfl⟩
  split_ifs at hmem
  · exact hPure hmem
  cases h1 : σH.1.insts[i]? with
  | none => rw [h1] at hmem; exact hPure hmem
  | some d =>
      rw [h1] at hmem
      cases h2 : σH.1.instMeta[i]? with
      | none => rw [h2] at hmem; exact hPure hmem
      | some im =>
          rw [h2] at hmem; dsimp only at hmem
          split at hmem
          · simp only [support_pure, Set.mem_singleton_iff] at hmem; subst hmem; exact ⟨rfl, rfl, rfl⟩
          cases hgs : d.gs with
          | none => rw [hgs] at hmem; exact hPure hmem
          | some gs =>
              rw [hgs] at hmem; dsimp only at hmem
              have hRunTr : ∀ q' {o}, o ∈ support (do
                  let tr₀ := (σH.2[i]?).getD (T.init default)
                  let ((r, gs'), tr') ←
                    ((oracleImplRSessionTracked T
                      (sessionSchemeFixedSpk
                        (paramsIdsWithSpqr C
                          (spqrV1SessionUniformCoins C.F K) d.idA d.idB)
                        ℓ d.spkCoins) (2 + 1) qep (configRefuseEarlyBobCorr decT encT) q').run gs).run tr₀
                  let accepted := bhIsBobAcceptSMResp q' r
                  let im' := if !im.bobAccepted && accepted then
                      { im with bobAccepted := true, ikACorrAtAccept := bhE2EInstIkACorr σH.1 d }
                    else im
                  let σ1 := { σH.1 with insts := σH.1.insts.set i { d with gs := some gs' },
                                        instMeta := σH.1.instMeta.set i im' }
                  return (bhPackSmResp q' r, (σ1, σH.2.set i tr'))) →
                  o.2.1.st = σH.1.st ∧ o.2.1.sends = σH.1.sends ∧
                  o.2.1.insts.map (·.sid) = σH.1.insts.map (·.sid) := fun q' _ ho => by
                simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at ho
                rcases ho with ⟨⟨⟨_, _⟩, _⟩, _, rfl⟩
                refine ⟨rfl, rfl, ?_⟩
                rw [List.map_set]
                refine List.ext_getElem? fun j => ?_
                by_cases hij : j = i
                · subst j
                  have hi : i < (σH.1.insts.map (·.sid)).length := by
                    rw [List.length_map]; exact (List.getElem?_eq_some_iff.mp h1).1
                  rw [List.getElem?_set_self hi, List.getElem?_map, h1]; rfl
                · rw [List.getElem?_set_ne (Ne.symm hij)]
              rcases sq with (((_ | _) | ⟨p, c⟩) | ⟨p, c⟩) | _ <;> try exact hRunTr _ hmem
              all_goals
                cases p <;> dsimp only at hmem <;> split_ifs at hmem
                all_goals first
                  | exact hPure hmem
                  | exact hRunTr _ hmem
                  | (cases hdec : bhDecodePreKeyMsgE c with
                     | none => rw [hdec] at hmem; first | exact hPure hmem | exact hRunTr _ hmem
                     | some m =>
                         rw [hdec] at hmem; dsimp only at hmem; split_ifs at hmem <;>
                           first | exact hPure hmem | exact hRunTr _ hmem)

private theorem pqxdhKeyIndImpl1KeyHndl_eq_real {S : Setup} {P : Primitives}
    {kq : KeyIndQuery S} (hne : kq ≠ .revealDhSecrets) :
    pqxdhKeyIndImpl1KeyHndl S P kq = SignalPqxdh.pqxdhKeyIndImpl1KeyReal S P kq := by
  cases kq with | revealDhSecrets => exact absurd rfl hne | _ => rfl

private theorem bhHndlDrvKiQueryOk_eq_drvKiQueryOk {S : Setup} {P : Primitives}
    (ds : ModelDriverBase S) {kq : KeyIndQuery S}
    (hne : kq ≠ .revealDhSecrets) :
    bhHndlDrvKiQueryOk P ds kq = bhDrvKiQueryOk P ds kq := by
  cases kq with | revealDhSecrets => exact absurd rfl hne | _ => rfl

private theorem bhHndlPrefixHandle_eq_classical {τ : Type} {S : Setup} {ℓ : ℕ} {Pt : Type}
    (T : SessionHaltTracker (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes SampledSessionKey τ)
    (P : Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (k : ℕ)
    (σH : BHE2EDrvState S ℓ × List τ) {q : BHTargetQuery S ℓ (BitVec 512)}
    (hne : q ≠ .inl (.inl .revealDhSecrets)) :
    bhHndlPrefixHandlePreWithSessionTracked T P (pqxdhKeyIndImpl1KeyHndl S P) C K qep decT encT k σH q =
      bhPrefixHandlePreWithSessionTracked T P (pqxdhKeyIndImpl1KeyReal S P) C K qep decT encT k σH q ∧
    bhHndlPrefixHandlePostWithSessionTracked T P (pqxdhKeyIndImpl1KeyHndl S P) C K qep decT encT k σH q =
      bhPrefixHandlePostWithSessionTracked T P (pqxdhKeyIndImpl1KeyReal S P) C K qep decT encT k σH q := by
  rcases q with (kq | ⟨sid⟩) | ⟨i, sq⟩ <;> try exact ⟨rfl, rfl⟩
  have hk : kq ≠ .revealDhSecrets := fun h => hne (by subst h; rfl)
  constructor <;>
  · dsimp only [bhHndlPrefixHandlePreWithSessionTracked, bhPrefixHandlePreWithSessionTracked,
      bhHndlShallowStepPreNonCtlSessionTracked, bhShallowStepPreNonCtlSessionTracked,
      bhHndlPrefixHandlePostWithSessionTracked, bhPrefixHandlePostWithSessionTracked,
      bhHndlShallowStepPostLocalSessionTracked, bhShallowStepPostLocalSessionTracked]
    rw [bhHndlDrvKiQueryOk_eq_drvKiQueryOk _ hk, pqxdhKeyIndImpl1KeyHndl_eq_real hk]

private theorem bhTargetQenc_ne_revDh {S : Setup} {ℓ : ℕ} {t : (BhG S ℓ).Domain}
    (hne : t ≠ .inl (.inl .revealDhSecrets)) :
    bhTargetQenc t ≠ .inl (.inl .revealDhSecrets) := by
  rcases t with (kq | cq) | ⟨i, sq⟩
  · exact fun h => hne (by injection h with h1; injection h1 with h2; subst h2; rfl)
  · intro h; cases h
  · intro h; cases h

private theorem extractDhSecrets_honest_enc_eq {Pt : Type}
    (S : Setup) (ℓ : ℕ) (P : Primitives) (C : Crypto) (K : MlKem)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (b : QueryBudget) (qStart : ℕ) {qKiDone : ℕ}
    {σH : BHE2EDrvState S ℓ × List (KemFailSessionTrack C.F Bytes)}
    (hKiLe : qKiDone ≤ min b.q_on b.q_total) (hDhLe : dhSumOf σH.1.st ≤ qKiDone)
    (hStB : stListBounded S (onlineClampedBudget b).q_total σH.1.st) :
    let s : (PrefixExecSigmaTy S ℓ Pt).denote :=
      drvHaltedEnc (prefixSubsHndl (Pt := Pt) S ℓ P C K decT encT (onlineClampedBudget b) qStart) σH
    (extractDhSecretsSumClampedE2EE S ℓ P C K decT encT (min (min b.q_on b.q_total) S.N_dh)).eval
        (.cons s (.cons ((e2eTargetGameCodec S ℓ Pt).qenc (.inl (.inl .revealDhSecrets))) .nil)) =
      (σH.1.st.principals.map (fun (_, e) => e.secIKA0),
       σH.1.st.spkBundles.map (fun (_, b) => b.spkSk),
       σH.1.st.opkEntries.map (fun (_, o) => o.opkSk),
       σH.1.st.sessions.map (fun s => s.ekASk)) := by
  intro s
  have hSumLe : dhSumOf σH.1.st ≤ min (min b.q_on b.q_total) S.N_dh := by
    refine Nat.le_min.mpr ⟨hDhLe.trans hKiLe, ?_⟩
    unfold dhSumOf SignalPqxdh.Setup.N_dh
    have := hStB.setup.principals_le; have := hStB.setup.spkBundles_le
    have := hStB.setup.opkEntries_le; have := hStB.setup.sessions_le; omega
  have hHon := extractDhSecretsVal_honest_eq S ℓ Pt (min (min b.q_on b.q_total) S.N_dh) (s := s)
    (by dsimp only [s]; change (σH.1.st.principals.map _).length ≤ _; rw [List.length_map]; exact hStB.setup.principals_le)
    (by dsimp only [s]; change (σH.1.st.spkBundles.map _).length ≤ _; rw [List.length_map]; exact hStB.setup.spkBundles_le)
    (by dsimp only [s]; change (σH.1.st.opkEntries.map _).length ≤ _; rw [List.length_map]; exact hStB.setup.opkEntries_le)
    (by dsimp only [s]; change (σH.1.st.sessions.map _).length ≤ _; rw [List.length_map]; exact hStB.setup.sessions_le)
    (by dsimp only [s]; change (σH.1.st.principals.map _).length + (σH.1.st.spkBundles.map _).length +
          (σH.1.st.opkEntries.map _).length + (σH.1.st.sessions.map _).length ≤ _
        simp only [List.length_map]; exact hSumLe)
  refine ((extractDhSecretsSumClampedE2EE_eval S ℓ P C K decT encT
    (min (min b.q_on b.q_total) S.N_dh) s _).trans hHon).trans ?_
  dsimp only [s]
  change (List.map _ (List.map _ σH.1.st.principals), List.map _ (List.map _ σH.1.st.spkBundles),
      List.map _ (List.map _ σH.1.st.opkEntries), List.map _ (List.map _ σH.1.st.sessions)) = _
  simp only [List.map_map]; rfl

private theorem hndlKi_step_dhSum_le {τ : Type} {S : Setup} {ℓ : ℕ} {P : Primitives}
    {σH : BHE2EDrvState S ℓ × List τ} {kq : KeyIndQuery S} {r : BHTargetResp ℓ}
    {σH' : BHE2EDrvState S ℓ × List τ} {c1 c2 : Bool}
    (h1p : (r, σH') ∈ support (if c1 = true then pure (.inl (.inl .noneResp), σH)
      else if c2 = true then pure (.inl (.inl .noneResp), σH)
      else (pqxdhKeyIndImpl1KeyReal S P kq).run σH.1.st >>= fun x =>
        pure (.inl (.inl x.1), (bhE2EMirror { σH.1 with st := x.2 } kq x.1, σH.2)))) :
    dhSumOf σH'.1.st ≤ dhSumOf σH.1.st + (if isDhZeroKiQ kq then 0 else 1) := by
  split_ifs at h1p
  · simp only [support_pure, Set.mem_singleton_iff] at h1p; cases h1p; omega
  · simp only [support_pure, Set.mem_singleton_iff] at h1p; cases h1p; omega
  · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at h1p
    rcases h1p with ⟨⟨kr, st'⟩, hki, hpair⟩; cases hpair
    rw [bhE2EMirror_st_eq]; exact pqxdhKeyIndImpl1KeyReal_dhSum_step kq hki

private theorem hndlPre_step_dhSum_le {τ : Type} {S : Setup} {ℓ : ℕ} {Pt : Type}
    (T : SessionHaltTracker (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes SampledSessionKey τ)
    (P : Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (k' qKiDone : ℕ)
    {σH : BHE2EDrvState S ℓ × List τ} (hDh : dhSumOf σH.1.st ≤ qKiDone)
    {t : (BhG S ℓ).Domain} (hRev : t ≠ .inl (.inl .revealDhSecrets))
    {res : (BHTargetResp ℓ × (BHE2EDrvState S ℓ × List τ)) ⊕
      (BHPrefixCtx × Option ℕ × (BHE2EDrvState S ℓ × List τ))}
    (hres : res ∈ support ((bhHndlPrefixRedWithSessionTracked T P (pqxdhKeyIndImpl1KeyHndl S P)
      C K qep decT encT k').handlePre σH (bhTargetQenc t))) :
    match res with
    | .inl (_, σ1) => dhSumOf σ1.1.st ≤ (match t with | .inl (.inl _) => qKiDone + 1 | _ => qKiDone)
    | .inr (_, _, σp) => dhSumOf σp.1.st ≤ qKiDone := by
  rcases t with (kq | cq) | ⟨i, sq⟩
  · have hk : kq ≠ .revealDhSecrets := fun h => hRev (by subst h; rfl)
    dsimp only [bhHndlPrefixRedWithSessionTracked, bhHndlPrefixHandlePreWithSessionTracked,
      bhHndlShallowStepPreNonCtlSessionTracked, bhTargetQenc, bhLiftP] at hres
    rw [pqxdhKeyIndImpl1KeyHndl_eq_real hk] at hres
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hres
    rcases hres with ⟨⟨_, _⟩, h1, rfl⟩
    have hd := hndlKi_step_dhSum_le (mem_support_of_bhLiftP _ h1)
    dsimp only; cases h0 : isDhZeroKiQ kq <;> simp only [h0, ↓reduceIte, Bool.false_eq_true] at hd <;> omega
  · rcases cq with ⟨sid⟩
    dsimp only [bhHndlPrefixRedWithSessionTracked, bhHndlPrefixHandlePreWithSessionTracked,
      bhShallowStepPreCtlSessionTracked, bhTargetQenc, bhLiftP] at hres
    rw [mem_support_bind_iff] at hres; rcases hres with ⟨_, h1, hrest⟩
    have h1p := mem_support_of_bhLiftP _ h1
    rw [mem_support_bind_iff] at h1p; rcases h1p with ⟨⟨_, _⟩, hst, hprom⟩
    have hEqD := bhE2ELocalStartSessionTracked_dhSum_eq T.init P C K (some true) σH sid hst
    split_ifs at hprom <;>
      (simp only [support_pure, Set.mem_singleton_iff] at hprom; subst hprom
       simp only [support_pure, Set.mem_singleton_iff] at hrest; subst hrest
       exact hEqD.trans hDh)
  · dsimp only [bhHndlPrefixRedWithSessionTracked, bhHndlPrefixHandlePreWithSessionTracked,
      bhHndlShallowStepPreNonCtlSessionTracked, bhTargetQenc, bhLiftP] at hres
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hres
    rcases hres with ⟨⟨_, _⟩, h1, rfl⟩
    have h1p := mem_support_of_bhLiftP _ h1
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at h1p
    rcases h1p with ⟨⟨_, _⟩, hsm, hpair⟩; cases hpair
    dsimp only; rw [(bhE2EStepLocalSmSessionTracked_st_eq T C K qep decT encT σH i sq hsm).1]; exact hDh

private theorem hndlPost_step_dhSum_le {τ : Type} {S : Setup} {ℓ : ℕ} {Pt : Type}
    (T : SessionHaltTracker (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes SampledSessionKey τ)
    (P : Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (k' qKiDone : ℕ)
    {σH : BHE2EDrvState S ℓ × List τ} (hDh : dhSumOf σH.1.st ≤ qKiDone)
    {t : (BhG S ℓ).Domain} (hRev : t ≠ .inl (.inl .revealDhSecrets))
    {p : BHTargetResp ℓ × (BHE2EDrvState S ℓ × List τ)}
    (hp : p ∈ support ((bhHndlPrefixRedWithSessionTracked T P (pqxdhKeyIndImpl1KeyHndl S P)
      C K qep decT encT k').handlePost σH (bhTargetQenc t))) :
    dhSumOf p.2.1.st ≤ (match t with | .inl (.inl _) => qKiDone + 1 | _ => qKiDone) := by
  rcases t with (kq | cq) | ⟨i, sq⟩
  · have hk : kq ≠ .revealDhSecrets := fun h => hRev (by subst h; rfl)
    dsimp only [bhHndlPrefixRedWithSessionTracked, bhHndlPrefixHandlePostWithSessionTracked,
      bhHndlShallowStepPostLocalSessionTracked, bhTargetQenc, bhLiftP] at hp
    rw [pqxdhKeyIndImpl1KeyHndl_eq_real hk] at hp
    have hd := hndlKi_step_dhSum_le (mem_support_of_bhLiftP _ hp)
    dsimp only; cases h0 : isDhZeroKiQ kq <;> simp only [h0, ↓reduceIte, Bool.false_eq_true] at hd <;> omega
  · rcases cq with ⟨sid⟩
    dsimp only [bhHndlPrefixRedWithSessionTracked, bhHndlPrefixHandlePostWithSessionTracked,
      bhHndlShallowStepPostLocalSessionTracked, bhTargetQenc, bhLiftP] at hp
    have hp' := mem_support_of_bhLiftP _ hp
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hp'
    rcases hp' with ⟨⟨_, _⟩, hst, rfl⟩
    exact (bhE2ELocalStartSessionTracked_dhSum_eq T.init P C K (some false) σH sid hst).trans hDh
  · dsimp only [bhHndlPrefixRedWithSessionTracked, bhHndlPrefixHandlePostWithSessionTracked,
      bhHndlShallowStepPostLocalSessionTracked, bhTargetQenc, bhLiftP] at hp
    cases hc : bhShallowCheckExtSm k' σH.1 i sq with
    | inl _ =>
        rw [hc] at hp; dsimp only at hp
        have hp' := mem_support_of_bhLiftP _ hp
        simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hp'
        rcases hp' with ⟨⟨_, _⟩, hsm, rfl⟩
        rw [(bhE2EStepLocalSmSessionTracked_st_eq _ C K qep decT encT σH i sq hsm).1]; exact hDh
    | inr sq' =>
        rw [hc] at hp; dsimp only at hp
        simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hp
        rcases hp with ⟨r, _, rfl⟩
        have hStEq : (bhShallowCommitExtSm k' σH.1 sq' (bhPackSmResp sq' r)).2.st = σH.1.st := by
          unfold bhShallowCommitExtSm; dsimp only
          split_ifs
          · rfl
          · cases σH.1.insts[k']? <;> cases σH.1.instMeta[k']? <;>
              first | rfl | (dsimp only; split_ifs <;> rfl)
        dsimp only; rw [hStEq]; exact hDh

/-- Instantiation of `TwoStageAtomicSimSpecOnline` directly equating `hndlPrefixRedSemantic` and
`bhHndlPrefixRedWithSessionTracked` at slot `k'` (`k' = k` when `k < nInst`, or `k' = nInst`). -/
private def hndlPrefixRedSemantic_twoStageSimSpecOnline {Pt : Type}
    (S : Setup) (ℓ : ℕ) (P : Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (b : QueryBudget) (qStart qDR qInst k' : ℕ) (qs : ℕ → ℕ)
    (hqInst : Finset.sup (Finset.range qStart) qs ≤ qInst)
    (hP : WellFormedPrimitivesδ P)
    (hPromote :
      let b_on := onlineClampedBudget b
      let subs := prefixSubsHndl (Pt := Pt) S ℓ P C K decT encT b_on qStart
      ∀ {σH : BHE2EDrvState S ℓ × List (KemFailSessionTrack C.F Bytes)},
        σH.1.insts.length ≤ min qStart (min b_on.q_total S.N_send_tot) →
        ∀ {Γ} (kE : Expr (atomicE2EOps ℓ P C K decT encT) Γ .nat)
          (idxOptE : Expr (atomicE2EOps ℓ P C K decT encT) Γ (.opt .nat))
          (σE : Expr (atomicE2EOps ℓ P C K decT encT) Γ subs.drvTy) (ρ : Env Γ) (idx? : Option ℕ),
          kE.eval ρ = k' → idxOptE.eval ρ = idx? → σE.eval ρ = subs.drvEnc σH.1 →
          (subs.promoteSlotKC qStart kE idxOptE σE).eval ρ =
            match bhPromoteSlotK k' idx? σH.1 with
            | .inl ans => pure (.inl (ans.1, subs.drvEnc ans.2))
            | .inr (ctx, p, σ_p) => pure (.inr (atomicPrefixCtxEnc ctx, (p, subs.drvEnc σ_p))))
    (hk'Le : k' ≤ min qStart (min (onlineClampedBudget b).q_total S.N_send_tot)) :
    TwoStageAtomicSimSpecOnline S Pt ℓ (atomicE2EOps ℓ P C K decT encT) b qStart qs
      (BHE2EDrvState S ℓ × List (KemFailSessionTrack C.F Bytes)) (Option ℕ) :=
  let b_on := onlineClampedBudget b
  let subs := prefixSubsHndl (Pt := Pt) S ℓ P C K decT encT b_on qStart
  let base := prefixRedHalted_twoStageSimSpecOnline
    (prefixSubsHndl_valid (Pt := Pt) S ℓ P C K decT encT b_on qStart qInst qep) hqInst hP hPromote
  let R_raw := hndlPrefixRedRaw S ℓ P C K qep decT encT b qStart qDR qInst k'
  let R_sem := hndlPrefixRedSemantic S ℓ P C K qep decT encT b qStart qDR qInst k'
  let R_sh := bhHndlPrefixRedWithSessionTracked (kemFailSessionTracker (ℓ := ℓ) C.F K) P
    (pqxdhKeyIndImpl1KeyHndl S P) C K qep decT encT k'
  have hMinK : min k' (min qStart (min (min b.q_on b.q_total) S.N_send_tot)) = k' := Nat.min_eq_left hk'Le
  have hRaw : R_raw.handlePre = base.R.handlePre ∧ R_raw.handlePost = base.R.handlePost := by
    constructor <;> (dsimp only [R_raw, hndlPrefixRedRaw, redsHalted, base, prefixRedHalted_twoStageSimSpecOnline,
      prefixRedHalted_twoStageSimSpecInst, subs, prefixSubsHndl, b_on, onlineClampedBudget]; rw [hMinK])
  have hEq : ∀ σH {t}, t ≠ .inl (.inl .revealDhSecrets) →
      R_sh.handlePre σH (bhTargetQenc t) = base.R_ref.handlePre σH (bhTargetQenc t) ∧
      R_sh.handlePost σH (bhTargetQenc t) = base.R_ref.handlePost σH (bhTargetQenc t) := fun σH {t} hRev => by
    dsimp only [R_sh, bhHndlPrefixRedWithSessionTracked, base,
      prefixRedHalted_twoStageSimSpecOnline, prefixRedHalted_twoStageSimSpecInst]
    rw [bhPrefixRedWithHalted_eq_bhPrefixRedWithSessionTracked]
    exact bhHndlPrefixHandle_eq_classical _ P C K qep decT encT k' σH (bhTargetQenc_ne_revDh hRev)
  let dhResp (σH : BHE2EDrvState S ℓ × List (KemFailSessionTrack C.F Bytes)) : KeyIndResponse :=
    .dhSecretsResp (σH.1.st.principals.map (fun (_, e) => e.secIKA0))
      (σH.1.st.spkBundles.map (fun (_, b) => b.spkSk)) (σH.1.st.opkEntries.map (fun (_, o) => o.opkSk))
      (σH.1.st.sessions.map (fun s => s.ekASk))
  have hRev : ∀ σH,
      R_sh.handlePre σH (bhTargetQenc (.inl (.inl .revealDhSecrets))) = pure (.inl (.inl (.inl (dhResp σH)), σH)) ∧
      R_sh.handlePost σH (bhTargetQenc (.inl (.inl .revealDhSecrets))) = pure (.inl (.inl (dhResp σH)), σH) := fun σH => by
    constructor <;>
    · dsimp only [R_sh, bhHndlPrefixRedWithSessionTracked, bhHndlPrefixHandlePreWithSessionTracked,
        bhHndlShallowStepPreNonCtlSessionTracked, bhHndlPrefixHandlePostWithSessionTracked,
        bhHndlShallowStepPostLocalSessionTracked, bhTargetQenc, bhHndlDrvKiQueryOk,
        bhKiRefusedByInstMeta, pqxdhKeyIndImpl1KeyHndl, pqxdhKeyIndImpl, bhE2EMirror, bhBaseMirror, bhLiftP]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, st_run_get_bind_loc,
        st_run_pure_loc, pure_bind, simulateQ_pure]; rfl
  { R := R_sem
    R_ref := R_sh
    drvEnc := base.drvEnc
    πEnc := base.πEnc
    σ0 := base.σ0
    Inv := fun qKiDone qSendDone qStartDone qSessDone σH =>
      base.Inv qKiDone qSendDone qStartDone qSessDone σH ∧ dhSumOf σH.1.st ≤ qKiDone
    PausedInv := base.PausedInv
    qenc_eq _ := rfl
    rdec_eq _ _ := rfl
    stage1_queries_zero := by
      have h0 := base.stage1_queries_zero
      change base.R.init.queries (fun _ => 1) (fun _ => 0) +
        (Comp.ite (isRevealDhSecretsE2EE S ℓ P C K decT encT) _ R_raw.handlePre).queries
          (fun _ => 1) (fun _ => 0) + base.R.chDone.queries (fun _ => 1) (fun _ => 0) = 0
      simp only [Comp.queries, Nat.zero_max, hRaw.1]; exact h0
    init_inv := ⟨base.init_inv, by simp [base, prefixRedHalted_twoStageSimSpecOnline,
      prefixRedHalted_twoStageSimSpecInst, dhSumOf, KeyIndState.empty]⟩
    init_costed := base.init_costed
    init_ref := rfl
    chDone_eq := fun hInv bOut => base.chDone_eq hInv.1 bOut
    resume_eq := fun hInv hPau p flip => base.resume_eq hInv.1 hPau p flip
    resume_inv := fun hInv hPau _ flip _ hrs => by
      dsimp only [R_sh, bhHndlPrefixRedWithSessionTracked] at hrs
      simp only [support_pure, Set.mem_singleton_iff] at hrs; subst hrs
      exact ⟨⟨hInv.1.setBit flip, hInv.2⟩, hPau⟩
    stepPre_eq := fun {qKiDone qSendDone qStartDone qSessDone σH} hInv t hBud => by
      refine (hndlPrefixRedSemantic_handlePre_eval S ℓ P C K qep decT encT b qStart qDR qInst k'
        (base.drvEnc σH) t).trans ?_
      by_cases hRevQ : t = .inl (.inl .revealDhSecrets)
      · subst hRevQ; rw [isRevealDhSecretsQ_revDh, (hRev σH).1]
        have hEx := extractDhSecrets_honest_enc_eq (Pt := Pt) S ℓ P C K decT encT b qStart
          hInv.1.base.ki_le hInv.2 hInv.1.stListBounded_qTotal
        simp only [↓reduceIte, map_pure, mapPreEnc, atomicGameRespEnc, dhSecretsGameRespE2EE, Expr.eval]
        exact congrArg (fun x => pure (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr
          (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl x))))))))))), base.drvEnc σH))) hEx
      · rw [isRevealDhSecretsQ_eq_false hRevQ]; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [(hEq σH hRevQ).1]; change R_raw.handlePre.eval _ = _; rw [hRaw.1]
        exact base.stepPre_eq hInv.1 t hBud
    stepPre_inv := fun {qKiDone qSendDone qStartDone qSessDone σH} hInv t hBud res hres => by
      by_cases hRevQ : t = .inl (.inl .revealDhSecrets)
      · subst hRevQ; rw [(hRev σH).1, support_pure, Set.mem_singleton_iff] at hres; subst hres
        dsimp only [StepNextInvInst, isSendKiQuery]
        have hBase := base.stepPre_inv hInv.1 (.inl (.inl .revealDhSecrets)) hBud
          (.inl (.inl (.inl .noneResp), σH)) (by
            dsimp only [base, prefixRedHalted_twoStageSimSpecOnline, prefixRedHalted_twoStageSimSpecInst]
            rw [bhPrefixRedWithHalted_eq_bhPrefixRedWithSessionTracked]
            simp [bhPrefixRedWithSessionTracked, bhPrefixHandlePreWithSessionTracked,
              bhShallowStepPreNonCtlSessionTracked, bhTargetQenc, bhDrvKiQueryOk, bhLiftP])
        exact ⟨hBase, Nat.le_trans hInv.2 (Nat.le_succ _)⟩
      · have hSum := hndlPre_step_dhSum_le _ P C K qep decT encT k' qKiDone hInv.2 hRevQ hres
        rw [(hEq σH hRevQ).1] at hres
        have hBase := base.stepPre_inv hInv.1 t hBud res hres
        rcases res with ⟨_, _⟩ | ⟨_, _, _⟩
        · rcases t with (_ | _) | _ <;> exact ⟨hBase, hSum⟩
        · exact ⟨hBase.1, ⟨hBase.2.1, hSum⟩, hBase.2.2⟩
    stepPost_eq := fun {qKiDone qSendDone qStartDone qSessDone σH} hInv hPau t hBud => by
      refine (hndlPrefixRedSemantic_handlePost_eval S ℓ P C K qep decT encT b qStart qDR qInst k'
        (base.drvEnc σH) t).trans ?_
      by_cases hRevQ : t = .inl (.inl .revealDhSecrets)
      · subst hRevQ; rw [isRevealDhSecretsQ_revDh, (hRev σH).2]
        have hEx := extractDhSecrets_honest_enc_eq (Pt := Pt) S ℓ P C K decT encT b qStart
          hInv.1.base.ki_le hInv.2 hInv.1.stListBounded_qTotal
        simp only [↓reduceIte, map_pure, Prod.map, atomicGameRespEnc, dhSecretsGameRespE2EE, Expr.eval]
        exact congrArg (fun x => pure (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr
          (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl x))))))))))), base.drvEnc σH)) hEx
      · rw [isRevealDhSecretsQ_eq_false hRevQ]; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [(hEq σH hRevQ).2]; change R_raw.handlePost.eval _ = _; rw [hRaw.2]
        exact base.stepPost_eq hInv.1 hPau t hBud
    stepPost_inv := fun {qKiDone qSendDone qStartDone qSessDone σH} hInv hPau t hBud p hp => by
      by_cases hRevQ : t = .inl (.inl .revealDhSecrets)
      · subst hRevQ; rw [(hRev σH).2, support_pure, Set.mem_singleton_iff] at hp; subst hp
        have hBase := base.stepPost_inv hInv.1 hPau (.inl (.inl .revealDhSecrets)) hBud
          (.inl (.inl .noneResp), σH) (by
            dsimp only [base, prefixRedHalted_twoStageSimSpecOnline, prefixRedHalted_twoStageSimSpecInst]
            rw [bhPrefixRedWithHalted_eq_bhPrefixRedWithSessionTracked]
            simp [bhPrefixRedWithSessionTracked, bhPrefixHandlePostWithSessionTracked,
              bhShallowStepPostLocalSessionTracked, bhTargetQenc, bhDrvKiQueryOk, bhLiftP])
        exact ⟨hBase.1, ⟨hBase.2, Nat.le_trans hInv.2 (Nat.le_succ _)⟩⟩
      · have hSum := hndlPost_step_dhSum_le _ P C K qep decT encT k' qKiDone hInv.2 hRevQ hp
        rw [(hEq σH hRevQ).2] at hp
        have hBase := base.stepPost_inv hInv.1 hPau t hBud p hp
        refine ⟨hBase.1, ?_⟩
        rcases t with (_ | _) | _ <;> exact ⟨hBase.2, hSum⟩
    finish_eq := fun {qKiDone qSendDone qStartDone qSessDone σH} hInv bOut flip => by
      dsimp only [R_sem, R_sh, hndlPrefixRedSemantic, hndlPrefixRedRaw, redsHalted,
        bhHndlPrefixRedWithSessionTracked]
      have hFin := finishPrefixHndlHaltedClampedC_eval
        (S := S) (ℓ := ℓ) (Pt := Pt) (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
        (onlineClampedBudget b) qStart hP (.fst .v0) .v1 .v2
        (.cons (base.drvEnc σH) (.cons bOut (.cons flip .nil))) σH.1
        (by simp [base, prefixRedHalted_twoStageSimSpecOnline, prefixRedHalted_twoStageSimSpecInst,
          drvHaltedEnc, prefixSubsHndl, prefixSubprogramsHalted, Expr.eval, Expr.v0])
        hInv.1.base.insts_length_le hInv.1.tested_length_le
        (fun r hr => (hInv.1.resp_untested r hr).1) hInv.1.stListBounded_qTotal
      rw [atomicSessionTargetIface_liftP_eq_bhLiftP] at hFin
      exact hFin
    roPre_eq := fun hInv sec => by
      refine (hndlPrefixRedSemantic_handlePre_eval S ℓ P C K qep decT encT b qStart qDR qInst k'
        (base.drvEnc _) (.inl (.inl (.roQuery sec)))).trans ?_
      simp only [isRevealDhSecretsQ, Bool.false_eq_true, ↓reduceIte]
      rw [(hEq _ (t := .inl (.inl (.roQuery sec))) (by intro h; cases h)).1]
      change R_raw.handlePre.eval _ = _; rw [hRaw.1]; exact base.roPre_eq hInv.1 sec
    roPre_inv := fun hInv sec res hres => by
      have hBase := base.roPre_inv hInv.1 sec res ((hEq _ (t := .inl (.inl (.roQuery sec))) (by intro h; cases h)).1 ▸ hres)
      dsimp only [R_sh, bhHndlPrefixRedWithSessionTracked, bhHndlPrefixHandlePreWithSessionTracked,
        bhHndlShallowStepPreNonCtlSessionTracked, bhTargetQenc, bhLiftP] at hres
      simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hres
      rcases hres with ⟨⟨_, _⟩, h1, rfl⟩
      have hd := hndlKi_step_dhSum_le (kq := .roQuery sec) (mem_support_of_bhLiftP _ h1)
      simp only [isDhZeroKiQ, ↓reduceIte, Nat.add_zero] at hd; exact ⟨hBase, hd.trans hInv.2⟩
    roPost_eq := fun hInv hPau sec => by
      refine (hndlPrefixRedSemantic_handlePost_eval S ℓ P C K qep decT encT b qStart qDR qInst k'
        (base.drvEnc _) (.inl (.inl (.roQuery sec)))).trans ?_
      simp only [isRevealDhSecretsQ, Bool.false_eq_true, ↓reduceIte]
      rw [(hEq _ (t := .inl (.inl (.roQuery sec))) (by intro h; cases h)).2]
      change R_raw.handlePost.eval _ = _; rw [hRaw.2]; exact base.roPost_eq hInv.1 hPau sec
    roPost_inv := fun hInv hPau sec p hp => by
      have hBase := base.roPost_inv hInv.1 hPau sec p ((hEq _ (t := .inl (.inl (.roQuery sec))) (by intro h; cases h)).2 ▸ hp)
      dsimp only [R_sh, bhHndlPrefixRedWithSessionTracked, bhHndlPrefixHandlePostWithSessionTracked,
        bhHndlShallowStepPostLocalSessionTracked, bhTargetQenc, bhLiftP] at hp
      have hd := hndlKi_step_dhSum_le (kq := .roQuery sec) (mem_support_of_bhLiftP _ hp)
      simp only [isDhZeroKiQ, ↓reduceIte, Nat.add_zero] at hd; exact ⟨hBase.1, ⟨hBase.2, hd.trans hInv.2⟩⟩ }

private def shallowHndlInstsInv {S : Setup} {ℓ : ℕ} (qKiDone qStartDone : ℕ)
    (σ : BHE2EDrvState S ℓ) : Prop :=
  σ.sends.length ≤ qKiDone ∧ σ.insts.length ≤ qStartDone ∧
  (σ.insts.map (·.sid)).Nodup ∧ ∀ s ∈ σ.insts.map (·.sid), s ∈ σ.sends.map Prod.fst

private theorem bhE2ELocalStartSessionTracked_pres_shallowInv {τ : Type} {S : Setup} {ℓ : ℕ}
    (initT : SampledSessionKey → τ) (P : Primitives) (C : Crypto) (K : MlKem) (bm : Option Bool)
    {qKiDone qStartDone : ℕ} {σH : BHE2EDrvState S ℓ × List τ} {sid : SignalPqxdh.SessionId S}
    {out : Option ℕ × (BHE2EDrvState S ℓ × List τ)}
    (hInv : shallowHndlInstsInv qKiDone qStartDone σH.1)
    (hmem : out ∈ support (bhE2ELocalStartSessionTracked initT (pqxdhKeyIndImpl1KeyHndl S P) C K bm σH sid)) :
    shallowHndlInstsInv qKiDone (qStartDone + 1) out.2.1 := by
  have hNo : shallowHndlInstsInv qKiDone (qStartDone + 1) σH.1 :=
    ⟨hInv.1, Nat.le_succ_of_le hInv.2.1, hInv.2.2.1, hInv.2.2.2⟩
  unfold bhE2ELocalStartSessionTracked at hmem; dsimp only at hmem
  cases hg : bhE2EGuard σH.1 sid with
  | none => rw [hg] at hmem; simp only [support_pure, Set.mem_singleton_iff] at hmem; subst hmem; exact hNo
  | some tup =>
      rw [hg] at hmem; dsimp only at hmem; rw [mem_support_bind_iff] at hmem
      rcases hmem with ⟨⟨kr1, _⟩, _, hmem⟩
      cases kr1 with
      | drKeyResp dk =>
          simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hmem
          rcases hmem with ⟨⟨kr2, st2⟩, _, _, _, rfl⟩
          have hProps : sid ∉ σH.1.insts.map (·.sid) ∧ sid ∈ σH.1.sends.map Prod.fst := by
            unfold bhE2EGuard at hg
            by_cases hHas : (σH.1.insts.any (fun d => d.sid == sid)) = true
            · simp only [hHas, ↓reduceIte] at hg; cases hg
            · simp only [hHas, Bool.false_eq_true, ↓reduceIte] at hg
              cases hfind : σH.1.sends.find? (fun (s, _, _) => s == sid) with
              | none => rw [hfind] at hg; cases hg
              | some p =>
                  refine ⟨fun hIn => ?_, List.mem_map.mpr ⟨p, List.mem_of_find?_eq_some hfind,
                    by simpa using List.find?_some hfind⟩⟩
                  rcases List.mem_map.mp hIn with ⟨inst, hInst, hSidEq⟩
                  exact hHas (List.any_eq_true.mpr ⟨inst, hInst, by simp [hSidEq]⟩)
          unfold bhE2EFinishStartSpk
          have hG2 : bhE2EGuard { σH.1 with st := st2 } sid = some tup := hg
          rw [hG2]; rcases tup with ⟨_, _, ⟨_, _⟩⟩
          cases kr2 <;> try exact hNo
          dsimp only; split_ifs <;> try exact hNo
          refine ⟨hInv.1, by simp; have := hInv.2.1; omega, ?_, fun s hs => ?_⟩
          · rw [List.map_append, List.nodup_append]
            exact ⟨hInv.2.2.1, List.nodup_singleton _, fun _ ha _ hb => by
              simp only [List.map_singleton, List.mem_singleton] at hb; subst hb
              exact fun hEq => hProps.1 (hEq ▸ ha)⟩
          · rw [List.map_append, List.mem_append] at hs
            rcases hs with h1 | h2
            · exact hInv.2.2.2 s h1
            · simp only [List.map_singleton, List.mem_singleton] at h2; subst h2; exact hProps.2
      | _ => simp only [support_pure, Set.mem_singleton_iff] at hmem; subst hmem; exact hNo

private theorem hndlKi_pres_shallowInv {τ : Type} {S : Setup} {ℓ : ℕ} {P : Primitives}
    {qKiDone qStartDone : ℕ} {σH σ1 : BHE2EDrvState S ℓ × List τ}
    {kq : KeyIndQuery S} {r : BHTargetResp ℓ} {c1 c2 : Bool}
    (hInv : shallowHndlInstsInv qKiDone qStartDone σH.1)
    (h1p : (r, σ1) ∈ support (if c1 = true then pure (.inl (.inl .noneResp), σH)
      else if c2 = true then pure (.inl (.inl .noneResp), σH)
      else (pqxdhKeyIndImpl1KeyHndl S P kq).run σH.1.st >>= fun x =>
        pure (.inl (.inl x.1), (bhE2EMirror { σH.1 with st := x.2 } kq x.1, σH.2)))) :
    shallowHndlInstsInv (if isRoKiQ kq then qKiDone else qKiDone + 1) qStartDone σ1.1 := by
  have hSame : shallowHndlInstsInv (if isRoKiQ kq then qKiDone else qKiDone + 1) qStartDone σH.1 :=
    ⟨by cases isRoKiQ kq <;> simp <;> have := hInv.1 <;> omega, hInv.2.1, hInv.2.2.1, hInv.2.2.2⟩
  split_ifs at h1p
  · simp only [support_pure, Set.mem_singleton_iff] at h1p; cases h1p; exact hSame
  · simp only [support_pure, Set.mem_singleton_iff] at h1p; cases h1p; exact hSame
  · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at h1p
    rcases h1p with ⟨⟨kr, _⟩, _, hpair⟩; cases hpair
    cases kq with
    | roQuery _ => cases kr <;> exact hInv
    | _ =>
        refine ⟨?_, hInv.2.1, hInv.2.2.1, fun s hs => ?_⟩
        · cases kr <;> simp [isRoKiQ, bhE2EMirror, bhBaseMirror] <;> have := hInv.1 <;> omega
        · cases kr <;> simp only [bhE2EMirror, bhBaseMirror, List.map_cons, List.mem_cons] at hs ⊢
          all_goals first | exact hInv.2.2.2 s hs | exact Or.inr (hInv.2.2.2 s hs)

private theorem bhHndlPrefixRed_run1_eq_ge_nInst {τ : Type} {S : Setup} {ℓ : ℕ} {Pt : Type}
    (T : SessionHaltTracker (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes SampledSessionKey τ)
    (P : Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (b_on : QueryBudget) (qStart k1 k2 : ℕ)
    (hk1 : min qStart (min b_on.q_total S.N_send_tot) ≤ k1)
    (hk2 : min qStart (min b_on.q_total S.N_send_tot) ≤ k2)
    (dflt : Bool) (oa : OracleComp (unifSpec + BhG S ℓ) Bool) :
    ∀ (fuel qKiDone qKiRem qStartDone qStartRem : ℕ) (σH : BHE2EDrvState S ℓ × List τ),
      oa.IsQueryBoundP isOnlineKiQ qKiRem → oa.IsQueryBoundP isStartQ qStartRem →
      qKiDone + qKiRem ≤ b_on.q_total → qStartDone + qStartRem ≤ min qStart S.N_send_tot →
      shallowHndlInstsInv qKiDone qStartDone σH.1 →
      (bhHndlPrefixRedWithSessionTracked T P (pqxdhKeyIndImpl1KeyHndl S P) C K qep decT encT k1).run1 dflt oa fuel σH =
        (bhHndlPrefixRedWithSessionTracked T P (pqxdhKeyIndImpl1KeyHndl S P) C K qep decT encT k2).run1 dflt oa fuel σH ∧
      ∀ m ∈ support ((bhHndlPrefixRedWithSessionTracked T P (pqxdhKeyIndImpl1KeyHndl S P)
          C K qep decT encT k1).run1 dflt oa fuel σH), ∃ b_out s_out, m = .done b_out s_out := by
  let ki := pqxdhKeyIndImpl1KeyHndl S P
  let R1 := bhHndlPrefixRedWithSessionTracked T P ki C K qep decT encT k1
  let R2 := bhHndlPrefixRedWithSessionTracked T P ki C K qep decT encT k2
  induction oa using OracleComp.inductionOn with
  | pure a =>
      intro _ _ _ _ _ _ _ _ _ _ _
      exact ⟨rfl, fun m hm => by
        simp only [BhShallowTwoStageRed.run1_pure, support_pure, Set.mem_singleton_iff] at hm; exact ⟨a, _, hm⟩⟩
  | query_bind q mx ih =>
      intro fuel qKiDone qKiRem qStartDone qStartRem σH hOn hSt hKiB hStB hInv
      rw [isQueryBoundP_query_bind_iff] at hOn hSt
      rcases q with u | t
      · have hV := fun v => ih v fuel qKiDone qKiRem qStartDone qStartRem σH
          (by simpa [isOnlineKiQ, bhClassifyTarget] using hOn.2 v)
          (by simpa [isStartQ, bhClassifyTarget] using hSt.2 v) hKiB hStB hInv
        refine ⟨by rw [BhShallowTwoStageRed.run1_query_inl, BhShallowTwoStageRed.run1_query_inl]
                   exact bind_congr fun v => (hV v).1,
                fun m hm => by
                  rw [BhShallowTwoStageRed.run1_query_inl, mem_support_bind_iff] at hm
                  rcases hm with ⟨v, _, hmv⟩; exact (hV v).2 m hmv⟩
      · cases fuel with
        | zero =>
            exact ⟨rfl, fun m hm => by
              simp only [BhShallowTwoStageRed.run1_query_inr_zero, support_pure,
                Set.mem_singleton_iff] at hm; exact ⟨dflt, _, hm⟩⟩
        | succ f =>
            have hStep : R1.handlePre σH (bhTargetQenc t) = R2.handlePre σH (bhTargetQenc t) →
                (∀ res ∈ support (R2.handlePre σH (bhTargetQenc t)),
                  ∃ r σ1, res = .inl (r, σ1) ∧
                    (let v := bhTargetRdec (PQC := BitVec 512) t r
                     R1.run1 dflt (mx v) f σ1 = R2.run1 dflt (mx v) f σ1 ∧
                     ∀ m ∈ support (R1.run1 dflt (mx v) f σ1), ∃ b_out s_out, m = .done b_out s_out)) →
                R1.run1 dflt (liftM (OracleSpec.query (spec := unifSpec + BhG S ℓ) (.inr t)) >>= mx) (f + 1) σH =
                  R2.run1 dflt (liftM (OracleSpec.query (spec := unifSpec + BhG S ℓ) (.inr t)) >>= mx) (f + 1) σH ∧
                ∀ m ∈ support (R1.run1 dflt (liftM (OracleSpec.query (spec := unifSpec + BhG S ℓ) (.inr t)) >>= mx) (f + 1) σH),
                  ∃ b_out s_out, m = .done b_out s_out := fun hPreEq hSub => by
              refine ⟨?_, fun m hm => ?_⟩
              · rw [BhShallowTwoStageRed.run1_query_inr_succ, BhShallowTwoStageRed.run1_query_inr_succ]
                change (R1.handlePre σH (bhTargetQenc t) >>= _) = (R2.handlePre σH (bhTargetQenc t) >>= _)
                rw [hPreEq]
                exact bind_congr_of_forall_mem_support _ fun res hres => by
                  obtain ⟨r, σ1, rfl, h1, _⟩ := hSub res hres; exact h1
              · rw [BhShallowTwoStageRed.run1_query_inr_succ] at hm
                change m ∈ support (R1.handlePre σH (bhTargetQenc t) >>= _) at hm
                rw [hPreEq, mem_support_bind_iff] at hm
                rcases hm with ⟨res, hres, hmv⟩
                obtain ⟨r, σ1, rfl, _, h2⟩ := hSub res hres; exact h2 m hmv
            rcases t with (kq | cq) | ⟨i, sq⟩
            · refine hStep rfl fun res hres => ?_
              dsimp only [R2, bhHndlPrefixRedWithSessionTracked, bhHndlPrefixHandlePreWithSessionTracked,
                bhHndlShallowStepPreNonCtlSessionTracked, bhTargetQenc, bhLiftP] at hres
              simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hres
              rcases hres with ⟨⟨r, σ1⟩, h1, rfl⟩
              have hInv' := hndlKi_pres_shallowInv hInv (mem_support_of_bhLiftP _ h1)
              have hSt' : (mx (bhTargetRdec (PQC := BitVec 512) (.inl (.inl kq)) r)).IsQueryBoundP isStartQ qStartRem := by
                simpa [isStartQ, bhClassifyTarget, bhClassifyTargetOnly] using hSt.2 _
              refine ⟨r, σ1, rfl, ?_⟩
              by_cases hro : isRoKiQ kq = true
              · simp only [hro, ↓reduceIte] at hInv'
                cases kq with
                | roQuery sec =>
                    exact ih _ f qKiDone qKiRem qStartDone qStartRem σ1
                      (by simpa [isOnlineKiQ, bhClassifyTarget, bhClassifyTargetOnly] using hOn.2 _)
                      hSt' hKiB hStB hInv'
                | _ => simp [isRoKiQ] at hro
              · simp only [hro] at hInv'
                have hIsOn : isOnlineKiQ (S := S) (ℓ := ℓ) (.inr (.inl (.inl kq)) : (unifSpec + BhG S ℓ).Domain) := by
                  cases kq with | roQuery _ => exact absurd rfl hro | _ => simp [isOnlineKiQ, bhClassifyTarget, bhClassifyTargetOnly]
                have hPos : 0 < qKiRem := hOn.1.resolve_left (not_not.mpr hIsOn)
                have hOn' : (mx (bhTargetRdec (S := S) (ℓ := ℓ) (PQC := BitVec 512) (.inl (.inl kq)) r)).IsQueryBoundP
                    isOnlineKiQ (qKiRem - 1) := by
                  have h2 := hOn.2 (bhTargetRdec (S := S) (ℓ := ℓ) (PQC := BitVec 512) (.inl (.inl kq)) r)
                  split_ifs at h2; exact h2
                exact ih _ f (qKiDone + 1) (qKiRem - 1) qStartDone qStartRem σ1 hOn' hSt' (by omega) hStB hInv'
            · rcases cq with ⟨sid⟩
              have hIsSt : isStartQ (S := S) (ℓ := ℓ)
                  (.inr (.inl (.inr (.startDR sid))) : (unifSpec + BhG S ℓ).Domain) := by
                simp [isStartQ, bhClassifyTarget, bhClassifyTargetOnly]
              have hPos : 0 < qStartRem := hSt.1.resolve_left (not_not.mpr hIsSt)
              have hLenOf : ∀ (σH' : BHE2EDrvState S ℓ), shallowHndlInstsInv qKiDone (qStartDone + 1) σH' →
                  σH'.insts.length ≤ min qStart (min b_on.q_total S.N_send_tot) := fun σH' hInv' => by
                have hSub : σH'.insts.length ≤ σH'.sends.length := by
                  simpa only [List.length_map] using hInv'.2.2.1.length_le_of_subset hInv'.2.2.2
                have := hInv'.1; have := hInv'.2.1; have := hKiB; have := hStB; have := hPos; omega
              refine hStep (by
                  dsimp only [R1, R2, bhHndlPrefixRedWithSessionTracked,
                    bhHndlPrefixHandlePreWithSessionTracked, bhShallowStepPreCtlSessionTracked,
                    bhTargetQenc, bhLiftP]
                  simp only [simulateQ_bind, bind_assoc]
                  refine bind_congr_of_forall_mem_support _ fun ⟨_, σH'⟩ hst => ?_
                  have hLenLe := hLenOf σH'.1 (bhE2ELocalStartSessionTracked_pres_shallowInv T.init P C K
                    (some true) hInv (mem_support_of_bhLiftP _ hst))
                  have hlt1 : ¬ (k1 < σH'.1.insts.length) := by omega
                  have hlt2 : ¬ (k2 < σH'.1.insts.length) := by omega
                  simp only [hlt1, hlt2, ↓reduceIte])
                fun res hres => ?_
              dsimp only [R2, bhHndlPrefixRedWithSessionTracked, bhHndlPrefixHandlePreWithSessionTracked,
                bhShallowStepPreCtlSessionTracked, bhTargetQenc, bhLiftP] at hres
              rw [mem_support_bind_iff] at hres; rcases hres with ⟨_, h1, hrest⟩
              have h1p := mem_support_of_bhLiftP _ h1
              rw [mem_support_bind_iff] at h1p; rcases h1p with ⟨⟨idx?, σH'⟩, hst, hprom⟩
              have hInv' := bhE2ELocalStartSessionTracked_pres_shallowInv T.init P C K (some true) hInv hst
              have hLenLe := hLenOf σH'.1 hInv'
              have hlt2 : ¬ (k2 < σH'.1.insts.length) := by omega
              simp only [hlt2, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hprom; subst hprom
              simp only [support_pure, Set.mem_singleton_iff] at hrest; subst hrest
              exact ⟨.inl (.inr idx?), σH', rfl,
                ih _ f qKiDone qKiRem (qStartDone + 1) (qStartRem - 1) σH'
                  (by simpa [isOnlineKiQ, bhClassifyTarget, bhClassifyTargetOnly] using hOn.2 _)
                  (by simpa [isStartQ, bhClassifyTarget, bhClassifyTargetOnly] using hSt.2 _)
                  hKiB (by omega) hInv'⟩
            · refine hStep rfl fun res hres => ?_
              dsimp only [R2, bhHndlPrefixRedWithSessionTracked, bhHndlPrefixHandlePreWithSessionTracked,
                bhHndlShallowStepPreNonCtlSessionTracked, bhTargetQenc, bhLiftP] at hres
              simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hres
              rcases hres with ⟨⟨_, _⟩, h1, rfl⟩
              have h1p := mem_support_of_bhLiftP _ h1
              simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at h1p
              rcases h1p with ⟨⟨sr, σH1⟩, hsm, hpair⟩; cases hpair
              have hSmInv := bhE2EStepLocalSmSessionTracked_st_eq T C K qep decT encT σH i sq hsm
              have hLenEq : σH1.1.insts.length = σH.1.insts.length := by
                simpa only [List.length_map] using congrArg List.length hSmInv.2.2
              have hInv' : shallowHndlInstsInv qKiDone qStartDone σH1.1 := by
                unfold shallowHndlInstsInv at hInv ⊢; rw [hSmInv.2.1, hLenEq, hSmInv.2.2]; exact hInv
              exact ⟨.inr sr, σH1, rfl,
                ih _ f qKiDone qKiRem qStartDone qStartRem σH1
                  (by simpa [isOnlineKiQ, bhClassifyTarget, bhClassifyTargetOnly] using hOn.2 _)
                  (by simpa [isStartQ, bhClassifyTarget, bhClassifyTargetOnly] using hSt.2 _)
                  hKiB hStB hInv'⟩

/-- **Step 1 (Semantic DSL = Shallow HNDL Session-Tracked Prefix Reduction):**
for every slot `k < qStart`, `hndlPrefixRedSemantic` produces the exact same Stage-1/Stage-2
`ProbComp` distribution as `bhHndlPrefixRedWithSessionTracked (kemFailCoreTracker C.F K)` and
satisfies `MakesAtMostQueries ... (qs k)` on every Stage-1 support element. -/
theorem hndlPrefixRedSemantic_stage12_eq_bhHndl {Pt : Type}
    (S : Setup) (ℓ : ℕ) (P : Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (hP : WellFormedPrimitivesδ P)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (k : ℕ) (hk : k < qStart)
    (B_A : OracleComp (unifSpec + BhG S ℓ) Bool)
    (hB : HaltedTargetAdvPerInstanceBounded B_A b qStart qs) (flip : Bool) :
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := b.q_total + qStart + qDR
    let R_sem := hndlPrefixRedSemantic S ℓ P C K qep decT encT b qStart qDR qInst k
    let T := kemFailCoreTracker (St := GhostState Bytes) (Msg := Plain ℓ) (C := Bytes) C.F K
    let R_sh := bhHndlPrefixRedWithSessionTracked T P (pqxdhKeyIndImpl1KeyHndl S P) C K qep decT encT k
    (∀ {β : Type} (game2 : IdentityKey → IdentityKey → BitVec 256 → SessAdv ℓ → ProbComp β),
      (stageOneAsProbComp (R_sem.eval1 (fun _ => B_A) () qTot false) >>= fun o =>
        game2 o.1.1 o.1.2.1 o.1.2.2 (R_sem.eval2 o.2 flip qTot false)) =
      (stageOneAsProbComp (R_sh.eval1 (fun _ => B_A) () qTot false) >>= fun o =>
        game2 o.1.idA o.1.idB o.1.spkCoins (R_sh.eval2 o.2 flip qTot false))) ∧
    (∀ o ∈ support (stageOneAsProbComp (R_sem.eval1 (fun _ => B_A) () qTot false)),
      MakesAtMostQueries (R_sem.eval2 o.2 flip qTot false) (qs k)) := by
  intro qDR qInst qTot R_sem T R_sh
  set b_on := onlineClampedBudget b
  set nInst := min qStart (min b_on.q_total S.N_send_tot)
  have hTrackerEq : T = kemFailSessionTracker (ℓ := ℓ) C.F K := by
    dsimp only [T, kemFailCoreTracker, kemFailSessionTracker]; congr 1
    funext _ Q w res st
    rcases res with _ | (_ | ⟨_, _, _⟩) <;> try rfl
    have hFind : List.findIdx? (fun wp : Bytes × CryptoGames.Party =>
          @BEq.beq Bytes (@instBEqOfDecidableEq Bytes inferInstance) wp.1 w && wp.2 == Q.other) st.2.reverse =
        List.findIdx? (fun wp : Bytes × CryptoGames.Party => wp.1 == w && wp.2 == Q.other) st.2.reverse := by
      congr 1; funext wp; congr 1; exact Bool.eq_iff_iff.mpr (by simp)
    rw [hFind]; cases List.findIdx? (fun wp : Bytes × CryptoGames.Party => wp.1 == w && wp.2 == Q.other) st.2.reverse <;> rfl
  dsimp only [R_sh]; rw [hTrackerEq]
  let T_k := kemFailSessionTracker (ℓ := ℓ) C.F K
  let ki := pqxdhKeyIndImpl1KeyHndl S P
  let R_k (k' : ℕ) := bhHndlPrefixRedWithSessionTracked T_k P ki C K qep decT encT k'
  have hB_t : TargetAdvPerInstanceBounded B_A b qStart qs := hB
  have hMQ_of_spec : ∀ {DrvSt π_ref : Type}
      (spec : TwoStageAtomicSimSpecOnline S Pt ℓ (atomicE2EOps ℓ P C K decT encT) b qStart qs DrvSt π_ref),
      (∀ o_sh ∈ support (stageOneAsProbComp (spec.R_ref.eval1 (fun _ => B_A) () qTot false)),
        MakesAtMostQueries (spec.R_ref.eval2 o_sh.2 flip qTot false) (qs k)) →
      ∀ o ∈ support (stageOneAsProbComp (spec.R.eval1 (fun _ => B_A) () qTot false)),
        MakesAtMostQueries (spec.R.eval2 o.2 flip qTot false) (qs k) := fun spec hRef o ho => by
    have h1s : stageOneAsProbComp (spec.R.eval1 (fun _ => B_A) () qTot false) =
        mapOut1Enc spec.drvEnc spec.πEnc <$> stageOneAsProbComp (spec.R_ref.eval1 (fun _ => B_A) () qTot false) := by
      unfold stageOneAsProbComp; rw [twoStage_eval1_eq_online spec B_A hB qTot false, simulateQ_map]
    rw [h1s, support_map] at ho; rcases ho with ⟨o_sh, ho_sh, ho_eq⟩
    have h2 := twoStage_eval2_eq_online spec B_A hB qTot qTot false o_sh ho_sh flip
    rw [congrArg Prod.snd ho_eq.symm]; dsimp only [mapOut1Enc] at h2 ⊢; rw [h2]; exact hRef o_sh ho_sh
  by_cases hlt : k < nInst
  · let spec := hndlPrefixRedSemantic_twoStageSimSpecOnline S ℓ P C K qep decT encT b qStart qDR qInst k qs
      le_rfl hP (fun {σH} hInstLen {Γ} kE idxOptE σE ρ idx? hkE hidx hσ =>
        (prefixSubsHndl_valid S ℓ P C K decT encT b_on qStart qInst qep).promoteSlotKC_eval
          hInstLen kE idxOptE σE ρ k idx? hlt hkE hidx hσ) (Nat.le_of_lt hlt)
    exact ⟨fun game2 => twoStage_stage12_comp_eq_online spec B_A hB game2 qTot qTot false flip,
      hMQ_of_spec spec fun _ ho_sh =>
        makesAtMostQueries_bhHndlPrefixRed_eval2 (kemFailSessionTracker (ℓ := ℓ) C.F K)
          (pqxdhKeyIndImpl1KeyHndl S P) P C K qep decT encT b qStart qs B_A hB_t k hk qTot flip ho_sh⟩
  · have hk_ge : nInst ≤ k := Nat.not_lt.mp hlt
    have hRsemEq : R_sem = hndlPrefixRedSemantic S ℓ P C K qep decT encT b qStart qDR qInst nInst := by
      dsimp only [R_sem, hndlPrefixRedSemantic, hndlPrefixRedRaw, redsHalted]
      have hmin1 : min k (min qStart (min (min b.q_on b.q_total) S.N_send_tot)) = nInst := Nat.min_eq_right hk_ge
      have hmin2 : min nInst (min qStart (min (min b.q_on b.q_total) S.N_send_tot)) = nInst := Nat.min_self nInst
      rw [hmin1, hmin2]
    let spec := hndlPrefixRedSemantic_twoStageSimSpecOnline S ℓ P C K qep decT encT b qStart qDR qInst nInst qs
      le_rfl hP (fun {σH} hInstLen {Γ} kE idxOptE σE ρ idx? hkE hidx hσ => by
        have hSub : ((prefixSubsHndl (Pt := Pt) S ℓ P C K decT encT b_on qStart).promoteSlotKC qStart
            kE idxOptE σE).eval ρ = pure (.inl (idxOptE.eval ρ, σE.eval ρ)) := by
          dsimp only [prefixSubsHndl, prefixSubprogramsHalted]
          have hfl : decide (nInst < min qStart (min b_on.q_total S.N_send_tot)) = false :=
            decide_eq_false (Nat.lt_irrefl _)
          simp only [Comp.eval, Expr.eval, Expr.v0, Env.get, pure_bind, hkE, hfl, Bool.false_eq_true, ↓reduceIte]
        rw [hSub, hidx, hσ]
        have hnotlt : ¬ (nInst < σH.1.insts.length) := by dsimp only [nInst, b_on] at hInstLen ⊢; omega
        simp only [bhPromoteSlotK, hnotlt, ↓reduceIte]) le_rfl
    obtain ⟨hRun1Eq, hRun1Done⟩ :=
      bhHndlPrefixRed_run1_eq_ge_nInst T_k P C K qep decT encT
        b_on qStart nInst k le_rfl hk_ge false B_A qTot 0 b_on.q_total 0 (min qStart S.N_send_tot)
        ({}, []) (isQueryBoundP_isOnlineKiQ_bOn hB)
        (isQueryBoundP_min B_A isStartQ hB.2.2.2.2.2.2.1 hB.2.2.2.2.2.1)
        (by omega) (by omega) ⟨Nat.zero_le _, Nat.zero_le _, List.nodup_nil, fun _ h => nomatch h⟩
    have hEv1ShEq : spec.R_ref.eval1 (fun _ => B_A) () qTot false = (R_k k).eval1 (fun _ => B_A) () qTot false := by
      dsimp only [spec, hndlPrefixRedSemantic_twoStageSimSpecOnline, BhShallowTwoStageRed.eval1]
      change (pure ((), ({}, [])) >>= fun p => (R_k nInst).run1 false B_A qTot p.2 >>= _) =
        (pure ((), ({}, [])) >>= fun p => (R_k k).run1 false B_A qTot p.2 >>= _)
      simp only [pure_bind]; rw [hRun1Eq]; exact bind_congr fun m => by cases m <;> rfl
    have hEv1Done : ∀ o ∈ support (stageOneAsProbComp (spec.R_ref.eval1 (fun _ => B_A) () qTot false)),
        ∃ b_out s_out, o.2 = .done b_out s_out := fun o ho => by
      have hQb1 : (spec.R.eval1 (fun _ => B_A) () qTot false).IsQueryBoundP (isSmTargetQuery ℓ) 0 := by
        have hZ := spec.stage1_queries_zero
        exact (TwoStageCostedReduction.eval1_queryBound spec.R (isSmTargetQuery ℓ)
          (fun _ => 1) (fun _ => 0) (fun _ _ _ => le_rfl) (fun n => by
            change (liftM ((unifSpec + SessG ℓ).query (.inl n)) : OracleComp (unifSpec + SessG ℓ) _).IsQueryBoundP
              (isSmTargetQuery ℓ) 0
            rw [isQueryBoundP_query_iff]; intro h; simp [isSmTargetQuery] at h)
          (fun _ => B_A) () qTot false).mono
          (by have : spec.R.init.queries (fun _ => 1) (fun _ => 0) = 0 := by omega
              have : spec.R.handlePre.queries (fun _ => 1) (fun _ => 0) = 0 := by omega
              have : spec.R.chDone.queries (fun _ => 1) (fun _ => 0) = 0 := by omega
              simp [*])
      have hQbRef : (spec.R_ref.eval1 (fun _ => B_A) () qTot false).IsQueryBoundP (isSmTargetQuery ℓ) 0 := by
        rw [twoStage_eval1_eq_online spec B_A hB qTot false] at hQb1
        exact (OracleComp.isQueryBoundP_map_iff _ _ 0).mp hQb1
      have hraw := mem_support_of_mem_support_stageOneAsProbComp _ ho hQbRef
      dsimp only [spec, hndlPrefixRedSemantic_twoStageSimSpecOnline, BhShallowTwoStageRed.eval1] at hraw
      change o ∈ support (pure ((), ({}, [])) >>= fun p => (R_k nInst).run1 false B_A qTot p.2 >>= _) at hraw
      simp only [pure_bind, mem_support_bind_iff] at hraw
      rcases hraw with ⟨m, hm, hrest⟩
      obtain ⟨b_out, s_out, rfl⟩ := hRun1Done m hm
      simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hrest
      rcases hrest with ⟨_, -, rfl⟩; exact ⟨b_out, s_out, rfl⟩
    rw [hRsemEq]
    refine ⟨fun game2 => (twoStage_stage12_comp_eq_online spec B_A hB game2 qTot qTot false flip).trans ?_,
      hMQ_of_spec spec fun o_sh ho_sh => ?_⟩
    · rw [← hEv1ShEq]
      exact bind_congr_of_forall_mem_support _ fun o ho => by obtain ⟨_, _, hm⟩ := hEv1Done o ho; rw [hm]; rfl
    · obtain ⟨_, _, hm⟩ := hEv1Done o_sh ho_sh
      have hMQ := makesAtMostQueries_bhHndlPrefixRed_eval2 T_k ki P C K qep decT encT b qStart qs B_A hB_t k hk qTot flip
        (hEv1ShEq ▸ ho_sh)
      rw [hm] at hMQ ⊢; exact hMQ

end Step1Sim

/-! ## §3. Step 1.5 & Step 2 — Bundle-32 Guard Insertion & `reSampR2` Coupling -/

section Step15AndStep2

section
attribute [local irreducible] Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs.kiStepHaltedClampedC

private theorem hndlPrefixRedSemantic_baseKeys_inv {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (P : Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (hP : CryptoWellFormedPrimitivesδ P) (b : QueryBudget) (qStart qDR qInst k : ℕ) :
    let R_sem := hndlPrefixRedSemantic S ℓ P C K qep decT encT b qStart qDR qInst k
    (∀ p ∈ support (R_sem.init.eval (.cons () .nil)), DrvBaseKeysInv P p.2.1) ∧
    (∀ (s : R_sem.σ.denote) t res, DrvBaseKeysInv P s.1 →
      res ∈ support (R_sem.handlePre.eval (.cons s (.cons ((e2eTargetGameCodec S ℓ Pt).qenc t) .nil))) →
      match res with | .inl (_, s') => DrvBaseKeysInv P s'.1 | .inr (_, _, s') => DrvBaseKeysInv P s'.1) ∧
    (∀ (s : R_sem.σ.denote) p y q, DrvBaseKeysInv P s.1 →
      q ∈ support (R_sem.resume.eval (.cons s (.cons p (.cons y .nil)))) → DrvBaseKeysInv P q.2.1) ∧
    (∀ (s : R_sem.σ.denote) t p, DrvBaseKeysInv P s.1 →
      p ∈ support (R_sem.handlePost.eval (.cons s (.cons ((e2eTargetGameCodec S ℓ Pt).qenc t) .nil))) →
      DrvBaseKeysInv P p.2.1) := by
  intro R_sem
  let b_on := onlineClampedBudget b
  let nInst := min qStart (min b_on.q_total S.N_send_tot)
  let subs := prefixSubsHndl (Pt := Pt) S ℓ P C K decT encT b_on qStart
  have hBase := prefixRedHalted_pres_inv subs b_on qStart qInst qep (min k nInst) (DrvBaseKeysInv P)
    (fun _ _ => by
      dsimp only [subs, prefixSubsHndl, prefixSubprogramsHalted]
      rw [emptyDrvStateHaltedE_eval, ← liftVal_e2eDrvStateEnc_eq, drvBaseKeysInv_liftVal]
      exact baseKeysInv_empty P)
    (fun σE yE ρ hs => drvSetBitHaltedE_pres_baseKeys σE yE ρ hs)
    (fun σE kqE ρ _ hs hv => by
      dsimp only [subs, prefixSubsHndl, prefixSubprogramsHalted] at hv
      exact kiStepHaltedClampedC_pres_baseKeys hP qStart b_on σE kqE ρ hs hv)
    (fun bm _ σHE sidE ρ _ hs hv => localStartHaltedClampedC_pres_baseKeys b_on qStart bm σHE sidE ρ hs hv)
    (fun _ _ _ _ _ hs hv => by
      dsimp only [subs, prefixSubsHndl, prefixSubprogramsHalted] at hv
      refine of_mem_support_ret_bind_eval hv fun hv => of_mem_support_ite_eval hv
        (fun hv => promoteSlotKHaltedC_pres_baseKeys nInst _ _ _ _ (by simp only [Expr.eval, Expr.v0, env_get_zero]; exact hs) hv)
        (fun hv => of_mem_support_ret_eval hv fun hv => by rw [hv]; simp only [Sum.elim, Expr.eval, Expr.v0, env_get_zero]; exact hs))
    (fun kE σE sqE ρ _ hs hv => extSmStepHaltedC_pres_baseKeys b_on nInst kE σE sqE ρ hs hv)
    (fun σHE idxE sqE ρ _ hs hv => by
      have hEq := haltedStepLocalSmGenC_drvSt_eq
        (haltedDrStepOps (Pt := Pt) ℓ P C K decT encT)
        (e2eSessionTargetIface ℓ Pt) rfl b_on qStart qInst qep σHE idxE sqE ρ hv
      dsimp only [DrvBaseKeysInv] at hs ⊢; rwa [hEq])
  refine ⟨hBase.1, fun s t res hs hres => ?_, hBase.2.2.1, fun s t p hs hp => ?_⟩
  · rw [hndlPrefixRedSemantic_handlePre_eval] at hres
    by_cases hRev : t = .inl (.inl .revealDhSecrets)
    · subst hRev
      generalize (dhSecretsGameRespE2EE S ℓ P C K decT encT (min (min b.q_on b.q_total) S.N_dh)).eval _ = x at hres
      simp only [isRevealDhSecretsQ_revDh, ↓reduceIte] at hres
      have hEq : res = Sum.inl (x, s) := (mem_support_pure_iff _ _).mp hres; subst hEq; exact hs
    · rw [isRevealDhSecretsQ_eq_false hRev] at hres; simp only [Bool.false_eq_true, ↓reduceIte] at hres
      rcases res with ⟨_, _⟩ | ⟨_, _, _⟩ <;> exact hBase.2.1 s t _ hs hres
  · rw [hndlPrefixRedSemantic_handlePost_eval] at hp
    by_cases hRev : t = .inl (.inl .revealDhSecrets)
    · subst hRev
      generalize (dhSecretsGameRespE2EE S ℓ P C K decT encT (min (min b.q_on b.q_total) S.N_dh)).eval _ = x at hp
      simp only [isRevealDhSecretsQ_revDh, ↓reduceIte, mem_support_pure_iff] at hp; subst hp; exact hs
    · rw [isRevealDhSecretsQ_eq_false hRev] at hp; simp only [Bool.false_eq_true, ↓reduceIte] at hp
      exact hBase.2.2.2 s t p hs hp

end

/-- **Step 1.5:** inserting `hndlQEncBundle32OkE2EE` on non-`.revealDhSecrets` queries of
`hndlPrefixRedSemantic` leaves both `eval1` and `eval2` **identical** (`=`). -/
theorem hndlPrefixRedSemanticGuarded_eval1_and_eval2_eq {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (P : Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (hP : CryptoWellFormedPrimitivesδ P)
    (b : QueryBudget) (qStart qDR qInst k qTot : ℕ)
    (Adv : Unit → OracleComp (unifSpec + BhG S ℓ) Bool) (dflt : Bool) :
    let R_sem := hndlPrefixRedSemantic S ℓ P C K qep decT encT b qStart qDR qInst k
    let R_g := hndlPrefixRedSemanticGuarded S ℓ P C K qep decT encT b qStart qDR qInst k
    R_g.eval1 Adv () qTot dflt = R_sem.eval1 Adv () qTot dflt ∧
    ∀ o ∈ support (R_sem.eval1 Adv () qTot dflt), ∀ flip : Bool,
      R_g.eval2 o.2 flip qTot dflt = R_sem.eval2 o.2 flip qTot dflt := by
  intro R_sem R_g
  obtain ⟨hInit, hPresPre, hPresRes, hPresPost⟩ :=
    hndlPrefixRedSemantic_baseKeys_inv S ℓ P C K qep decT encT hP b qStart qDR qInst k
  let b_on := onlineClampedBudget b
  let nInst := min qStart (min b_on.q_total S.N_send_tot)
  let subs := prefixSubsHndl (Pt := Pt) S ℓ P C K decT encT b_on qStart
  let Cd := e2eTargetGameCodec S ℓ Pt
  have hB32_eq : ∀ (s : R_sem.σ.denote) (t : (BhG S ℓ).Domain),
      (qEncBundle32OkPureE S ℓ Pt (σ := R_sem.σ)).eval (.cons s (.cons (Cd.qenc t) .nil)) = decide (Bundle32OkProp t) := fun s t => by
    rcases t with (kq | _) | _ <;> try rfl
    have hEv := qEncBundle32OkPureE_eval (Pt := Pt) S ℓ 64 (σ := R_sem.σ) s (.inl (.inl kq))
    rw [e2eTargetGameCodecSat_qenc_inl] at hEv; exact hEv
  have hKiBad : ∀ {t1 : Ty (atomicSig ℓ Pt)} (x1 : t1.denote) (sP : (drvHaltedTy subs).denote)
      (kq : KeyIndQuery S), DrvBaseKeysInv P sP.1 → ¬ Bundle32OkProp (S := S) (ℓ := ℓ) (.inl (.inl kq)) →
      (prefixKiStepHaltedC subs b_on (Γ := [_root_.ReductionDsl.keyIndQT S, t1, drvHaltedTy subs, Cd.Q]) .v2 .v0).eval
        (.cons (keyIndQenc kq) (.cons x1 (.cons sP (.cons (Cd.qenc (.inl (.inl kq))) .nil)))) =
      pure (((.inl (.inl (.inl ())) : Cd.R.denote), sP)) := fun _ sP kq hs hp => by
    unfold prefixKiStepHaltedC; dsimp only [subs, prefixSubsHndl, prefixSubprogramsHalted, Comp.eval]
    rw [pure_bind, kiStepHaltedClampedC_eval_bad_qenc hP qStart b_on (.fst (.fst .v0)) (.snd .v0) _ kq
        (by simp only [Expr.eval, Expr.v0, Expr.v2, env_get_zero, env_get_succ])
        (by simp only [Expr.eval, Expr.v0, Expr.v2, env_get_zero, env_get_succ]; exact hs) hp, pure_bind]
    simp only [Expr.eval, Expr.v0, Expr.v1, Expr.v2, env_get_zero, env_get_succ]
    exact congrArg (fun p => pure (Sum.inl (Sum.inl (Sum.inl ())), p)) (Prod.eta sP)
  have hStepEq : ∀ (s : R_sem.σ.denote) (t : (BhG S ℓ).Domain), DrvBaseKeysInv P s.1 →
      R_g.handlePre.eval (.cons s (.cons (Cd.qenc t) .nil)) = R_sem.handlePre.eval (.cons s (.cons (Cd.qenc t) .nil)) ∧
      R_g.handlePost.eval (.cons s (.cons (Cd.qenc t) .nil)) = R_sem.handlePost.eval (.cons s (.cons (Cd.qenc t) .nil)) := fun s t hs => by
    have hGuard : ∀ {α : Type} (vRev vBad vRaw : OracleComp (unifSpec + SessG ℓ) α),
        (∀ kq, t = .inl (.inl kq) → ¬ Bundle32OkProp t → vBad = vRaw) →
        (if isRevealDhSecretsQ t = true then vRev
          else if (qEncBundle32OkPureE S ℓ Pt (σ := R_sem.σ)).eval (.cons s (.cons (Cd.qenc t) .nil)) = true then vRaw else vBad) =
        (if isRevealDhSecretsQ t = true then vRev else vRaw) := fun vRev vBad vRaw hBad => by
      by_cases hRev : t = .inl (.inl .revealDhSecrets)
      · subst hRev; simp only [isRevealDhSecretsQ_revDh, ↓reduceIte]
      · rw [isRevealDhSecretsQ_eq_false hRev, hB32_eq s t]; simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases hp : Bundle32OkProp t
        · simp only [decide_eq_true hp, ↓reduceIte]
        · simp only [decide_eq_false hp, Bool.false_eq_true, ↓reduceIte]
          rcases t with (kq | _) | _ <;> try exact absurd trivial hp
          exact hBad kq rfl hp
    refine ⟨(hndlPrefixRedSemanticGuarded_handlePre_eval S ℓ P C K qep decT encT b qStart qDR qInst k s t).trans
        ((hGuard _ _ _ fun kq hEq hp => by
          subst hEq; let sP : (drvHaltedTy subs).denote := s
          change pure (Sum.inl (Sum.inl (Sum.inl (Sum.inl ())), sP)) =
            (prefixHandlePreHalted subs b_on qStart qInst qep (min k nInst)).eval (.cons sP (.cons (Cd.qenc (.inl (.inl kq))) .nil))
          rw [prefixHandlePreHalted_eval_ki subs, hKiBad _ sP kq hs hp, pure_bind]).trans
          (hndlPrefixRedSemantic_handlePre_eval S ℓ P C K qep decT encT b qStart qDR qInst k s t).symm),
      (hndlPrefixRedSemanticGuarded_handlePost_eval S ℓ P C K qep decT encT b qStart qDR qInst k s t).trans
        ((hGuard _ _ _ fun kq hEq hp => by
          subst hEq; let sP : (drvHaltedTy subs).denote := s
          change pure (Sum.inl (Sum.inl (Sum.inl ())), sP) =
            (prefixHandlePostHalted subs b_on qStart qInst qep (min k nInst)).eval (.cons sP (.cons (Cd.qenc (.inl (.inl kq))) .nil))
          rw [prefixHandlePostHalted_eval_ki subs, hKiBad _ sP kq hs hp]).trans
          (hndlPrefixRedSemantic_handlePost_eval S ℓ P C K qep decT encT b qStart qDR qInst k s t).symm)⟩
  have hRun1 : ∀ (oa : OracleComp (unifSpec + BhG S ℓ) Bool) (f : ℕ) (s : R_sem.σ.denote),
      DrvBaseKeysInv P s.1 →
      R_g.run1 dflt oa f s = R_sem.run1 dflt oa f s ∧
      ∀ m ∈ support (R_sem.run1 dflt oa f s),
        match m with | .done _ s' => DrvBaseKeysInv P s'.1 | .paused _ _ _ s' _ => DrvBaseKeysInv P s'.1 := by
    intro oa
    induction oa using OracleComp.inductionOn with
    | pure _ =>
        intro _ _ hs; exact ⟨rfl, fun _ hm => by
          simp only [TwoStageCostedReduction.run1, OracleComp.construct_pure, support_pure,
            Set.mem_singleton_iff] at hm; subst hm; exact hs⟩
    | query_bind q _ ih =>
        intro f s hs
        rcases q with _ | t
        · refine ⟨by simp only [TwoStageCostedReduction.run1, OracleComp.construct_query_bind]
                     exact bind_congr fun v => (ih v f s hs).1,
                  fun m hm => by
                    simp only [TwoStageCostedReduction.run1, OracleComp.construct_query_bind,
                      mem_support_bind_iff] at hm
                    rcases hm with ⟨v, _, hmv⟩; exact (ih v f s hs).2 m hmv⟩
        · cases f with
          | zero =>
              exact ⟨rfl, fun _ hm => by
                simp only [TwoStageCostedReduction.run1, OracleComp.construct_query_bind,
                  support_pure, Set.mem_singleton_iff] at hm; subst hm; exact hs⟩
          | succ f' =>
              refine ⟨?_, fun m hm => ?_⟩
              · simp only [TwoStageCostedReduction.run1, OracleComp.construct_query_bind]; rw [(hStepEq s t hs).1]
                refine bind_congr_of_forall_mem_support _ fun res hres => ?_
                have hInv' := hPresPre s t res hs hres
                rcases res with ⟨_, s'⟩ | ⟨_, _, _⟩
                · exact (ih _ f' s' hInv').1
                · rfl
              · simp only [TwoStageCostedReduction.run1, OracleComp.construct_query_bind,
                  mem_support_bind_iff] at hm
                rcases hm with ⟨res, hres, hm'⟩
                have hInv' := hPresPre s t res hs hres
                rcases res with ⟨_, s'⟩ | ⟨_, _, _⟩
                · exact (ih _ f' s' hInv').2 m hm'
                · simp only [support_pure, Set.mem_singleton_iff] at hm'; subst hm'; exact hInv'
  have hRun2 : ∀ (oa : OracleComp (unifSpec + BhG S ℓ) Bool) (f : ℕ) (s : R_sem.σ.denote),
      DrvBaseKeysInv P s.1 →
      _root_.ReductionDsl.runFuel (C := e2eTargetGameCodec S ℓ Pt) R_g.handlePost dflt oa f s =
        _root_.ReductionDsl.runFuel (C := e2eTargetGameCodec S ℓ Pt) R_sem.handlePost dflt oa f s := by
    intro oa
    induction oa using OracleComp.inductionOn with
    | pure _ => intro _ _ _; rfl
    | query_bind q _ ih =>
        intro f s hs
        rcases q with _ | t
        · simp only [_root_.ReductionDsl.runFuel, OracleComp.construct_query_bind]; exact bind_congr fun v => ih v f s hs
        · cases f with
          | zero => rfl
          | succ f' =>
              simp only [_root_.ReductionDsl.runFuel, OracleComp.construct_query_bind]; rw [(hStepEq s t hs).2]
              exact bind_congr_of_forall_mem_support _ fun p hp => ih _ f' p.2 (hPresPost s t p hs hp)
  have hEv1 : R_g.eval1 Adv () qTot dflt = R_sem.eval1 Adv () qTot dflt := by
    dsimp only [TwoStageCostedReduction.eval1]
    change (R_sem.init.eval (.cons () .nil) >>= _) = (R_sem.init.eval (.cons () .nil) >>= _)
    refine bind_congr_of_forall_mem_support _ fun p hp => ?_
    rw [(hRun1 (Adv p.1) qTot p.2 (hInit p hp)).1]; exact bind_congr fun m => by cases m <;> rfl
  refine ⟨hEv1, fun o ho flip => ?_⟩
  have hInvMid : match o.2 with
      | .done _ s' => DrvBaseKeysInv P s'.1 | .paused _ _ _ s' _ => DrvBaseKeysInv P s'.1 := by
    dsimp only [TwoStageCostedReduction.eval1] at ho; simp only [mem_support_bind_iff] at ho
    rcases ho with ⟨p, hp, m, hm, hrest⟩
    have hM := (hRun1 (Adv p.1) qTot p.2 (hInit p hp)).2 m hm
    cases m with
    | done _ _ => simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hrest; rcases hrest with ⟨_, _, rfl⟩; exact hM
    | paused _ _ _ _ _ => simp only [support_pure, Set.mem_singleton_iff] at hrest; subst hrest; exact hM
  cases hm : o.2 with
  | done _ _ => rfl
  | paused _ _ pv sP _ =>
      rw [hm] at hInvMid; dsimp only [TwoStageCostedReduction.eval2]
      change (R_sem.resume.eval (.cons sP (.cons pv (.cons flip .nil))) >>= _) =
        (R_sem.resume.eval (.cons sP (.cons pv (.cons flip .nil))) >>= _)
      refine bind_congr_of_forall_mem_support _ fun q hq => ?_
      rw [hRun2 _ qTot q.2 (hPresRes sP pv flip q hInvMid hq)]; rfl

/-- **Step 2 (`reSampR2`):** diagonal `ProbComp` coupling from `hndlPrefixRedSemanticGuarded` to
`reSampR2 (e2eSessionReSampFn ℓ Pt w hw0) hndlPrefixRedSemanticGuarded`, preserving
`MakesAtMostQueries ... (qs k)`. -/
theorem reSampR2_hndlPrefixRedSemanticGuarded_deq {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (P : Primitives) (C : Crypto) (K : MlKem) (qep w : ℕ) (hw0 : 0 < w)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (b : QueryBudget) (qStart qDR qInst k qTot qMax : ℕ)
    (B_A : OracleComp (unifSpec + BhG S ℓ) Bool) (flip : Bool)
    (hMQ_g : ∀ o ∈ support (stageOneAsProbComp
        ((hndlPrefixRedSemanticGuarded S ℓ P C K qep decT encT b qStart qDR qInst k).eval1
          (fun _ => B_A) () qTot false)),
      MakesAtMostQueries
        ((hndlPrefixRedSemanticGuarded S ℓ P C K qep decT encT b qStart qDR qInst k).eval2
          o.2 flip qTot false) qMax)
    (game2 : IdentityKey → IdentityKey → BitVec 256 → SessAdv ℓ → ProbComp Bool)
    (hGame2Congr : ∀ idA idB s (X₁ X₂ : OracleComp (unifSpec + SessG ℓ) Bool),
      MakesAtMostQueries X₁ qMax → MakesAtMostQueries X₂ qMax →
      AdvEq X₁ X₂ → game2 idA idB s X₁ =ᵈ game2 idA idB s X₂) :
    let R_g := hndlPrefixRedSemanticGuarded S ℓ P C K qep decT encT b qStart qDR qInst k
    let R_rs := reSampR2 (e2eSessionReSampFn ℓ Pt w hw0) R_g
    (stageOneAsProbComp (R_g.eval1 (fun _ => B_A) () qTot false) >>= fun o =>
      game2 o.1.1 o.1.2.1 o.1.2.2 (R_g.eval2 o.2 flip qTot false)) =ᵈ
    (stageOneAsProbComp (R_rs.eval1 (fun _ => B_A) () qTot false) >>= fun o =>
      game2 o.1.1 o.1.2.1 o.1.2.2 (R_rs.eval2 o.2 flip qTot false)) ∧
    ∀ o ∈ support (stageOneAsProbComp (R_rs.eval1 (fun _ => B_A) () qTot false)),
      MakesAtMostQueries (R_rs.eval2 o.2 flip qTot false) qMax := by
  intro R_g R_rs
  have h1 : stageOneAsProbComp (R_rs.eval1 (fun _ => B_A) () qTot false) =ᵈ
      stageOneAsProbComp (R_g.eval1 (fun _ => B_A) () qTot false) :=
    stageOne_reSampR2_deq w hw0 R_g (fun _ => B_A) () qTot false
  have hSupp : support (stageOneAsProbComp (R_rs.eval1 (fun _ => B_A) () qTot false)) =
      support (stageOneAsProbComp (R_g.eval1 (fun _ => B_A) () qTot false)) :=
    support_stageOne_reSampR2 w hw0 R_g (fun _ => B_A) () qTot false
  have hMQ_rs : ∀ o ∈ support (stageOneAsProbComp (R_rs.eval1 (fun _ => B_A) () qTot false)),
      MakesAtMostQueries (R_rs.eval2 o.2 flip qTot false) qMax := fun o ho =>
    (isQueryBoundP_eval2_reSampR2_iff (e2eSessionReSampFn ℓ Pt w hw0) (atomicSampR_deq w hw0)
      (fun n u => by dsimp only [e2eSessionTargetIface]; simp)
      (fun u => by
        change (liftM ((unifSpec + SessG ℓ).query (.inl u)) :
          OracleComp (unifSpec + SessG ℓ) _).IsQueryBoundP (· matches Sum.inr _) 0
        rw [isQueryBoundP_query_iff]; intro h; simp at h)
      R_g o.2 flip qTot false qMax).mpr (hMQ_g o (hSupp ▸ ho))
  refine ⟨?_, hMQ_rs⟩
  refine (EvalDistEq.bind h1.symm fun _ => EvalDistEq.refl _).trans ?_
  let : MeasurableSpace Bool := ⊤
  refine evalDistEq_iff_evalDist_eq.mpr
    (OracleComp.evalDist_bind_congr_of_support _ _ _ fun o ho => ?_)
  have h2 := eval2_reSampR2 (e2eSessionReSampFn ℓ Pt w hw0) (atomicSampR_deq w hw0) R_g o.2 flip qTot false
  exact (hGame2Congr o.1.1 o.1.2.1 o.1.2.2 _ _ (hMQ_g o (hSupp ▸ ho)) (hMQ_rs o ho) h2.symm).evalDist_eq

end Step15AndStep2

end Computational.Proofs.Hndl.WordRAM.CompCli.HndlPrefixWrapCoup1
