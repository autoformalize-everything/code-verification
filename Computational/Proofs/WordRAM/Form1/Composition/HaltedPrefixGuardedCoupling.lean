/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedBaseKeysKi  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedDefs
import Computational.Proofs.E2E.Dsl.CompositionHaltedReds
import Computational.Proofs.E2E.Dsl.E2EStateRepr
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSim
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimDispatch
import Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs
import Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux
import Computational.Proofs.E2E.Dsl.M3Interfaces
import Computational.Proofs.E2E.Dsl.PqxdhSim
import Computational.Proofs.E2E.Dsl.PqxdhSimBranches
import Computational.Proofs.E2E.Dsl.PqxdhSimTypes
import Computational.Proofs.E2E.Dsl.PrefixRedHalted
import Computational.Proofs.E2E.Dsl.StartAndExtSm
import Computational.Proofs.E2E.Dsl.StartAndExtSmAux
import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQueryE2EBij
import Computational.Proofs.ReductionDsl.OpQueryModelSim
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Form1.Composition.HaltedInst
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedQb
import Computational.Proofs.WordRAM.Form1.Composition.Inst2
import Computational.Proofs.WordRAM.Form1.Composition.PureifyOps

/-!
# Guarded 2-Stage Prefix Reduction Syntactic & Semantic Coupling (`HaltedPrefixGuardedCoupling`)

Untrusted, proofs only (`Computational/Proofs/`). Commutes the 32-byte bundle guard across
`liftPureRed2`, `withCodec2Sat`, and `reSampR2`, and discharges it via `DrvBaseKeysInv` and
`InstsLenLe` preservation on `prefixRedHalted`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedCoupling

open scoped BigOperators ENNReal
open OracleComp OracleSpec
open _root_.SignalPqxdh (CryptoWellFormedPrimitivesδ KeyIndQuery Primitives QueryBudget Setup)
open _root_.CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open _root_.MainSecurity (BitCodec)
open _root_.ReductionDsl (AtomicPureOp Comp Env Expr GameCodec Iface Mid Ops Sig
  TwoStageCostedReduction Ty Var anyML atomicE2EOps atomicPureOps atomicSig bundleT consumeFirstML
  e2eSessionTargetIface findML foldML iterM keyIndQT keyIndQenc mapML prefixCtxT runFuel sidT
  smQT smQenc)
open CryptoVerification.E2E (e2eTargetGameCodec)
open CryptoVerification.E2E.Costed (e2eOps e2eSig)
open CryptoVerification.E2E.RAM (BhG ModelPrimArgs SessG)
open Computational.Proofs.E2E.Dsl.CompositionHaltedReds (haltedDrStepOps prefixSubprogramsHalted
  redsHalted)
open Computational.Proofs.E2E.Dsl.E2EStateRepr (bhBaseMirrorE bhE2EMirrorE drvBase drvConsumedOpks
  drvCorrPrins drvRevSpks e2eDrvStateTy eval_optZipE kqAsAcceptOPK? kqAsCorruptIK? kqAsGenOPK?
  kqAsGenSPK? kqAsInitPrin? kqAsRevealSpkSk? kqInitSend? krAsAcceptFreshResp? krAsBundleResp?
  krAsCorrResp? krAsDrKeyResp? krAsHdrResp? krAsInitPrinResp? krAsPkResp? krAsSpkSkResp? krR1 krR2
  krR3 krR4 krR5 krR6 krR7 krR8 mbBundles mbOpks mbPrins mbSends optSumLeft? optSumRight? optZipE
  sumRight?)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSim (HaltedDrStepOps atomicSmQT atomicSmRT
  haltedStepLocalSmGenC)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimDispatch (finishLocalSmE2EE finishLocalSmInTy
  prepLocalSmE2EE prepLocalSmInTy prepLocalSmOutTy)
open Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs (drvSetBitHaltedE drvTy
  emptyDrvStateHaltedE emptyDrvStateHaltedE_eval extSmStepHaltedC kiStepBodyClampedC
  kiStepHaltedClampedC liftVal_e2eDrvStateEnc_eq localStartBodyClampedC localStartHaltedClampedC
  promoteSlotKHaltedC sessHTy)
open Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux (lift1Comp_eval lift1Expr_eval)
open Computational.Proofs.E2E.Dsl.M3Interfaces (drvSetBitE drvSetStE e2eMirrorBaseTy e2eModelInstTy)
open Computational.Proofs.E2E.Dsl.PqxdhSim (pqxdh1KeyRealBodyClampedG pqxdh1KeyRealStepClampedC
  pqxdh1KeyRealStepClampedG pqxdhRevealSpkStepC pqxdhRevealSpkStepG pqxdhTestStepC pqxdhTestStepG)
open Computational.Proofs.E2E.Dsl.PqxdhSimBranches (initiateNoOpkBFuel initiateOpkBFuel)
open Computational.Proofs.E2E.Dsl.PqxdhSimTypes (Ext bindV caseOptV e2eKeyIndStateTy eCaseOpt eLet
  env_get_succ env_get_zero eval_v_cons eval_v_refl ext_refl_wk ext_step_wk isSomeE letV orE rNoneE
  rsE v)
open Computational.Proofs.E2E.Dsl.PrefixRedHalted (HaltedPrefixSubprograms drvHaltedTy
  prefixHandlePostHalted prefixHandlePostHalted_eval_ctl prefixHandlePostHalted_eval_ki
  prefixHandlePostHalted_eval_sm prefixHandlePreHalted prefixHandlePreHalted_eval_ctl
  prefixHandlePreHalted_eval_ki prefixHandlePreHalted_eval_sm prefixKiStepHaltedC prefixRedHalted)
open Computational.Proofs.E2E.Dsl.StartAndExtSm (extSmStepC finishStartSpkC promoteSlotKC
  promoteSlotKE)
open Computational.Proofs.E2E.Dsl.StartAndExtSmAux (drvInsts drvSetInstMetaE drvSetInstsAndMetaE
  drvSetInstsAndPausedE drvSt finishStartSpkGenE listSnocE)
open Computational.Proofs.E2E.Dsl.LocalSessionStepAux (listGetOptE listSetE)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (liftTy liftVal)
open Computational.Proofs.ReductionDsl.OpQuery (Comp.inlR Comp.inlR_eval liftC simulateQ_liftC_eval)
open Computational.Proofs.ReductionDsl.OpQueryE2EBij (e2eIface e2eRest modelRawTbl sim_ansOK_raw)
open Computational.Proofs.ReductionDsl.OpQueryModelSim (modelE)
open Computational.Proofs.ReductionDsl.OpQuerySess (noStbl)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampC reSampI reSampR2)
open Computational.Proofs.WordRAM.Form1.ReSampModelLink (atomicSampFn atomicSampFn_deq)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedInst (InstsLenLe e2eTargetGameCodecSat
  e2eTargetGameCodecSat_qenc_inl e2eTargetGameCodecSat_qenc_inr
  e2eTargetGameCodecSat_qenc_inr_eq_of_le withCodec2Sat withCodec2Sat_eval1_and_eval2_eq_of_inv)
open Computational.Proofs.WordRAM.Form1.Composition.Inst2 (e2eSessionReSampFn liftPureRed2)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (compUnInl compUnInl_eval)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedBaseKeysKi (BaseKeysInv)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedBaseKeysKi.Internal
  (baseKeysInv_empty initiateCFuel_eval_bad liftVal_unliftVal
    pqxdh1KeyRealStepClampedC_pres_baseKeys revealSpkBFuel_pres_baseKeys testBFuel_pres_baseKeys
    unliftVal unliftVal_liftVal unliftVal_prod_fst unliftVal_prod_snd)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedDefs (Bundle32OkProp
  guardPurePrefixRed2 qEncBundle32OkPureE qEncBundle32OkPureE_eval)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedQb.Internal
  (haltedClampedSubs of_caseOpt_eval_eq of_ite_eq of_ite_eval_eq of_mem_support_bind_eval
    of_mem_support_caseOpt_eval of_mem_support_ite of_mem_support_ite_eval
    of_mem_support_ret_bind_eval of_mem_support_ret_eval)

/-! ## §1. Driver-State Projections & Generic Lifted Invariant Preservation -/

namespace Internal

/-- Lifted `BaseKeysInv` on `(drvTy S ℓ Pt).denote`. -/
@[expose] def DrvBaseKeysInv {S : Setup} {ℓ : ℕ} {Pt : Type} (P : Primitives)
    (d : (drvTy S ℓ Pt).denote) : Prop :=
  BaseKeysInv P (unliftVal (Pt := Pt) (t := e2eDrvStateTy S ℓ) d).2.2.2.2.2.1

theorem liftVal_prod_fst {ℓ : ℕ} {Pt : Type} {a b : Ty (e2eSig ℓ)} (x : (Ty.prod a b).denote) :
    (liftVal (Pt := Pt) (t := .prod a b) x).1 = liftVal (Pt := Pt) (t := a) x.1 := rfl

theorem liftVal_prod_snd {ℓ : ℕ} {Pt : Type} {a b : Ty (e2eSig ℓ)} (x : (Ty.prod a b).denote) :
    (liftVal (Pt := Pt) (t := .prod a b) x).2 = liftVal (Pt := Pt) (t := b) x.2 := rfl

theorem liftVal_list_length {ℓ : ℕ} {Pt : Type} {a : Ty (e2eSig ℓ)} (xs : (Ty.list a).denote) :
    (liftVal (Pt := Pt) (t := .list a) xs).length = xs.length :=
  List.length_map _

end Internal

open Internal

private theorem unliftVal_drvSt_eq {S : Setup} {ℓ : ℕ} {Pt : Type}
    (d : (liftTy (Pt := Pt) (e2eDrvStateTy S ℓ)).denote) :
    (unliftVal (Pt := Pt) (t := e2eDrvStateTy S ℓ) d).2.2.2.2.2.1 =
      unliftVal (Pt := Pt) (t := e2eKeyIndStateTy ℓ S) d.2.2.2.2.2.1 := by
  rw [unliftVal_prod_snd, unliftVal_prod_snd, unliftVal_prod_snd, unliftVal_prod_snd,
    unliftVal_prod_snd, unliftVal_prod_fst]

private theorem liftVal_drvInsts_len {S : Setup} {ℓ : ℕ} {Pt : Type}
    (d : (e2eDrvStateTy S ℓ).denote) :
    (liftVal (Pt := Pt) (t := e2eDrvStateTy S ℓ) d).2.2.2.1.length = d.2.2.2.1.length := by
  rw [liftVal_prod_snd, liftVal_prod_snd, liftVal_prod_snd, liftVal_prod_fst, liftVal_list_length]

private theorem unliftVal_drvInsts_len {S : Setup} {ℓ : ℕ} {Pt : Type}
    (y : (liftTy (Pt := Pt) (e2eDrvStateTy S ℓ)).denote) :
    (unliftVal (Pt := Pt) (t := e2eDrvStateTy S ℓ) y).2.2.2.1.length = y.2.2.2.1.length := by
  rw [unliftVal_prod_snd, unliftVal_prod_snd, unliftVal_prod_snd, unliftVal_prod_fst]
  have h := congrArg List.length
    (liftVal_unliftVal (Pt := Pt) (t := .list (e2eModelInstTy S ℓ)) y.2.2.2.1)
  rwa [liftVal_list_length] at h

private theorem foldr_snoc_idx_len {α β : Type} (step : α → ℕ × List β → β) (ys : List α) :
    (ys.foldr (fun x (acc : ℕ × List β) => (acc.1 + 1, step x acc :: acc.2))
      (0, [])).2.length = ys.length := by
  induction ys with
  | nil => rfl
  | cons _ _ ih => simp only [List.foldr, List.length_cons, ih]

namespace Internal

theorem drvBaseKeysInv_liftVal {S : Setup} {ℓ : ℕ} {Pt : Type} (P : Primitives)
    (d : (e2eDrvStateTy S ℓ).denote) :
    DrvBaseKeysInv (Pt := Pt) P (liftVal (Pt := Pt) (t := e2eDrvStateTy S ℓ) d) ↔
      BaseKeysInv P d.2.2.2.2.2.1 := by
  unfold DrvBaseKeysInv
  rw [unliftVal_drvSt_eq, show (liftVal (Pt := Pt) (t := e2eDrvStateTy S ℓ) d).2.2.2.2.2.1 =
      liftVal (Pt := Pt) (t := e2eKeyIndStateTy ℓ S) d.2.2.2.2.2.1 from rfl, unliftVal_liftVal]

end Internal

section PrivDrvHelpers

variable {S : Setup} {ℓ : ℕ} {Pt : Type} {P : Primitives} {C : Crypto} {K : MlKem}
  {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}

local macro "EOps" : term => `(e2eOps ℓ P C K decT encT)
local macro "AOps" : term => `(atomicE2EOps ℓ P C K decT encT)

private theorem bhE2EMirrorE_drvSt_eq {Γ : List (Ty (e2eSig ℓ))}
    (σE : Expr EOps Γ (e2eDrvStateTy S ℓ))
    (kqE : Expr EOps Γ (CryptoVerification.E2E.Costed.keyIndQT S))
    (krE : Expr EOps Γ CryptoVerification.E2E.Costed.keyIndRT) (ρ : Env Γ) :
    ((bhE2EMirrorE σE kqE krE).eval ρ).2.2.2.2.2.1 = (σE.eval ρ).2.2.2.2.2.1 := rfl

private theorem drvSetStE_drvSt_eq {O : Ops (e2eSig ℓ)} {Γ : List (Ty (e2eSig ℓ))}
    (σE : Expr O Γ (e2eDrvStateTy S ℓ)) (stE : Expr O Γ (e2eKeyIndStateTy ℓ S)) (ρ : Env Γ) :
    ((drvSetStE σE stE).eval ρ).2.2.2.2.2.1 = stE.eval ρ := rfl

private theorem optZipE_eval_none_right {O : Ops (e2eSig ℓ)} {Γ : List (Ty (e2eSig ℓ))}
    {α β : Ty (e2eSig ℓ)} (a : Expr O Γ (.opt α)) (b : Expr O Γ (.opt β)) (ρ : Env Γ)
    (hb : b.eval ρ = none) :
    (optZipE a b).eval ρ = none := by
  rw [eval_optZipE, hb]; cases a.eval ρ <;> rfl

local macro "cl_ret" h:ident : tactic =>
  `(tactic| (simp only [Expr.eval, v, Ext.wk, Ext.refl, Ext.step, Env.get, env_get_zero,
      env_get_succ] at $h:ident; rw [$h:ident]; exact ⟨rfl, rfl⟩))

local macro "cl_inl" h:ident : tactic =>
  `(tactic| (
    simp only [Expr.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Env.get,
      env_get_zero, env_get_succ] at $h:ident
    cases $h:ident
    exact ⟨rfl, rfl⟩))

set_option linter.unusedSimpArgs false in
private theorem bhE2EMirrorE_rNone_drvSetSt_self {Γ : List (Ty (e2eSig ℓ))}
    (σE : Expr EOps Γ (e2eDrvStateTy S ℓ)) (stE : Expr EOps Γ (e2eKeyIndStateTy ℓ S))
    (kqE : Expr EOps Γ (CryptoVerification.E2E.Costed.keyIndQT S))
    (krE : Expr EOps Γ CryptoVerification.E2E.Costed.keyIndRT) (ρ : Env Γ)
    (hst : stE.eval ρ = (σE.eval ρ).2.2.2.2.2.1) (hkr : krE.eval ρ = .inl ()) :
    (bhE2EMirrorE (drvSetStE σE stE) kqE krE).eval ρ = σE.eval ρ := by
  have hSetSelf : (drvSetStE σE stE).eval ρ = σE.eval ρ := by
    dsimp only [drvSetStE, Expr.eval, Env.get]; rw [hst]
    rcases σE.eval ρ with ⟨_, _, _, _, _, _, _, _⟩; rfl
  let Δ := (e2eDrvStateTy S ℓ).prod ((CryptoVerification.E2E.Costed.keyIndQT S).prod
    CryptoVerification.E2E.Costed.keyIndRT) :: Γ
  let ρ1 : Env Δ := .cons (σE.eval ρ, (kqE.eval ρ, Sum.inl ())) ρ
  let Δb := (e2eMirrorBaseTy S ℓ).prod
    ((CryptoVerification.E2E.Costed.keyIndQT S).prod CryptoVerification.E2E.Costed.keyIndRT) :: Δ
  let ρb : Env Δb := .cons ((σE.eval ρ).1, (kqE.eval ρ, Sum.inl ())) ρ1
  let zΔ : Expr EOps Δ _ := v (.zero : Var Δ _)
  let zΔb : Expr EOps Δb _ := v (.zero : Var Δb _)
  have h1 := optZipE_eval_none_right (kqAsInitPrin? (Pt := Pt) (.fst (.snd zΔb)))
    (krAsInitPrinResp? (Pt := Pt) (.snd (.snd zΔb))) ρb rfl
  have h2 := optZipE_eval_none_right (kqAsGenSPK? (Pt := Pt) (.fst (.snd zΔb)))
    (krAsBundleResp? (Pt := Pt) (.snd (.snd zΔb))) ρb rfl
  have h3 := optZipE_eval_none_right (kqAsGenOPK? (Pt := Pt) (.fst (.snd zΔb)))
    (krAsPkResp? (Pt := Pt) (.snd (.snd zΔb))) ρb rfl
  have h4 := optZipE_eval_none_right (kqInitSend? (Pt := Pt) (.fst (.snd zΔb)))
    (krAsHdrResp? (Pt := Pt) (.snd (.snd zΔb))) ρb rfl
  have h5 := optZipE_eval_none_right (kqAsCorruptIK? (Pt := Pt) (.fst (.snd zΔ)))
    (krAsCorrResp? (Pt := Pt) (.snd (.snd zΔ))) ρ1 rfl
  have h6 := optZipE_eval_none_right (kqAsRevealSpkSk? (Pt := Pt) (.fst (.snd zΔ)))
    (krAsSpkSkResp? (Pt := Pt) (.snd (.snd zΔ))) ρ1 rfl
  dsimp only [bhE2EMirrorE, bhBaseMirrorE, eLet, Expr.eval]; rw [hSetSelf, hkr]
  dsimp only [eCaseOpt, Expr.eval]
  rw [show Env.cons ((drvBase zΔ.fst).eval ρ1, (zΔ.eval ρ1).2.1, (zΔ.eval ρ1).2.2) ρ1 = ρb from rfl,
    h1, h2, h3, h4, h5, h6]
  cases (kqAsAcceptOPK? (Pt := Pt) (.fst (.snd zΔ))).eval ρ1 with
  | none =>
    simp only [mbPrins, mbBundles, mbOpks, mbSends, drvCorrPrins, drvRevSpks, drvConsumedOpks, v,
      ext_refl_wk, ext_step_wk, Expr.eval, Env.get, env_get_zero, env_get_succ, ρb, ρ1]
  | some _ =>
    simp only [mbPrins, mbBundles, mbOpks, mbSends, drvCorrPrins, drvRevSpks, drvConsumedOpks,
      krAsAcceptFreshResp?, krAsDrKeyResp?, krR1, krR2, krR3, krR4, krR5, krR6, krR7, krR8,
      sumRight?, optSumLeft?, optSumRight?, orE, isSomeE, eCaseOpt, v, ext_refl_wk, ext_step_wk,
      Expr.eval, Env.get, env_get_zero, env_get_succ, Bool.not_false, Bool.and_self, Bool.not_true,
      Bool.false_or, Bool.false_eq_true, ↓reduceIte, ρb, ρ1]

set_option linter.unusedSimpArgs false in
private theorem finishStartSpkGenE_drvSt_eq (nInst nPrins nBundles nOpks nSends : ℕ)
    {Γ : List (Ty (e2eSig ℓ))} (bModeE : Expr EOps Γ (.opt .bool))
    (σE : Expr EOps Γ (e2eDrvStateTy S ℓ))
    (argsE : Expr EOps Γ (.prod (CryptoVerification.E2E.Costed.sidT S)
      (.prod CryptoVerification.E2E.Costed.keyIndRT
        (.prod CryptoVerification.E2E.Costed.keyIndRT CryptoVerification.E2E.Costed.BV256))))
    (ρ : Env Γ) :
    ((finishStartSpkGenE nInst nPrins nBundles nOpks nSends bModeE σE argsE).eval ρ).2.2.2.2.2.2.1 =
      (σE.eval ρ).2.2.2.2.2.1 := by
  unfold finishStartSpkGenE eLet eCaseOpt v
  simp only [Ext.wk, Ext.refl, Ext.step, Expr.eval, Env.get, env_get_zero, env_get_succ]
  split
  · rfl
  · split
    · rfl
    · unfold drvSetInstsAndMetaE eLet v
      simp only [Ext.wk, Ext.refl, Ext.step, Expr.eval, Env.get]

set_option linter.unusedSimpArgs false in
private theorem promoteSlotKE_drvSt_eq (nInst : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (kE : Expr EOps Γ .nat) (idxOptE : Expr EOps Γ (.opt .nat))
    (σE : Expr EOps Γ (e2eDrvStateTy S ℓ)) (ρ : Env Γ) :
    Sum.elim (fun p => p.2.2.2.2.2.2.1) (fun p => p.2.2.2.2.2.2.2.1)
      ((promoteSlotKE nInst kE idxOptE σE).eval ρ) = (σE.eval ρ).2.2.2.2.2.1 := by
  unfold promoteSlotKE eLet eCaseOpt v
  simp only [ext_refl_wk, ext_step_wk, drvInsts, Expr.eval, Env.get, env_get_zero, env_get_succ]
  split_ifs
  · split <;>
      simp only [Sum.elim, drvSetInstsAndPausedE, drvSt, eLet, v, ext_refl_wk, ext_step_wk,
        Expr.eval, Env.get, env_get_zero, env_get_succ]
  · rfl

set_option linter.unusedSimpArgs false in
private theorem extSmStepC_fields_eq (qStart nCorr nPrins : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (kE : Expr EOps Γ .nat) (σE : Expr EOps Γ (e2eDrvStateTy S ℓ))
    (sqE : Expr EOps Γ CryptoVerification.E2E.Costed.smQT) (ρ : Env Γ) {vOut : _}
    (hv : vOut ∈ support ((extSmStepC qStart nCorr nPrins kE σE sqE).eval ρ)) :
    vOut.2.2.2.2.2.2.1 = (σE.eval ρ).2.2.2.2.2.1 ∧
      vOut.2.2.2.2.1 = (σE.eval ρ).2.2.2.1 := by
  unfold extSmStepC letV caseOptV bindV at hv
  refine of_mem_support_ret_bind_eval hv fun hv =>
    of_mem_support_ite_eval hv (fun h => of_mem_support_ret_eval h fun h => by cl_ret h)
    fun hv => of_mem_support_caseOpt_eval hv
      (fun h => of_mem_support_ret_eval h fun h => by cl_ret h)
    fun _ hv => of_mem_support_caseOpt_eval hv
      (fun h => of_mem_support_ret_eval h fun h => by cl_ret h)
    fun _ hv => of_mem_support_ite_eval hv
      (fun h => of_mem_support_ret_eval h fun h => by
        simp only [Expr.eval, v, Ext.wk, Ext.refl, Ext.step, Env.get, env_get_zero, env_get_succ] at h
        rw [h]; unfold drvSetInstMetaE eLet v
        simp only [Expr.eval, Ext.wk, Ext.refl, Ext.step, Env.get, env_get_zero, env_get_succ]
        exact ⟨trivial, rfl⟩)
    fun hv => of_mem_support_caseOpt_eval hv
      (fun h => of_mem_support_ret_eval h fun h => by cl_ret h)
    fun _ hv => of_mem_support_bind_eval hv fun _ _ hv =>
      of_mem_support_ret_eval hv fun h => by
        simp only [Expr.eval, v, Ext.wk, Ext.refl, Ext.step, Env.get, env_get_zero, env_get_succ] at h
        rw [h]; unfold drvSetInstMetaE eLet v
        simp only [Expr.eval, Ext.wk, Ext.refl, Ext.step, Env.get, env_get_zero, env_get_succ]
        exact ⟨trivial, rfl⟩

set_option linter.unusedSimpArgs false in
private theorem prepLocalSmE2EE_inl_fields_eq (qStart nCorr nPrins : ℕ)
    (x : (prepLocalSmInTy S ℓ).denote)
    {r0 : (CryptoVerification.E2E.Costed.smRT CryptoVerification.E2E.Costed.GhostStT).denote}
    {s' : (e2eDrvStateTy S ℓ).denote}
    (h : (prepLocalSmE2EE (S := S) (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT)
      (encT := encT) qStart nCorr nPrins).eval (.cons x .nil) = .inl (r0, s')) :
    s'.2.2.2.2.2.1 = x.1.2.2.2.2.2.1 ∧ s'.2.2.2.1 = x.1.2.2.2.1 := by
  unfold prepLocalSmE2EE at h; dsimp only at h
  refine of_ite_eval_eq h (fun h => by cl_inl h)
    fun h => of_caseOpt_eval_eq h (fun h => by cl_inl h)
    fun _ h => of_caseOpt_eval_eq h (fun h => by cl_inl h)
    fun _ h => by
      change (if _ then _ else _) = _ at h
      exact of_ite_eq h (fun h => by cl_inl h)
        fun h => of_caseOpt_eval_eq h (fun h => by cl_inl h)
        fun _ h => of_caseOpt_eval_eq h (fun h => by cl_inl h)
        fun _ h => by dsimp only [Expr.eval] at h; cases h

private theorem localStartBodyClampedC_pres_baseKeys (b₀ : QueryBudget) (qStart : ℕ) (bm : Bool)
    (xArg : (Ty.prod (e2eDrvStateTy S ℓ) (CryptoVerification.E2E.Costed.sidT S)).denote)
    (hOld : BaseKeysInv P xArg.1.2.2.2.2.2.1) {res : _}
    (hd' : res ∈ support ((localStartBodyClampedC (Pt := Pt) (P := P) (C := C) (K := K)
      (decT := decT) (encT := encT) b₀ qStart bm).eval (.cons xArg .nil))) :
    BaseKeysInv P res.1.2.2.2.2.2.2.1 := by
  rcases res with ⟨⟨idx?, d'⟩, pqr?⟩; unfold localStartBodyClampedC at hd'
  refine of_mem_support_caseOpt_eval hd'
    (fun hd' => of_mem_support_ret_eval hd' fun hd' => by
      simp only [Expr.eval, env_get_zero] at hd'
      injection hd' with hp1 _; injection hp1 with _ hdEq; rw [hdEq]; exact hOld)
    fun _ hd' => of_mem_support_bind_eval hd' fun outTest hTest hd' => by
      unfold pqxdhTestStepC pqxdhTestStepG at hTest
      simp only [Comp.eval, Expr.eval, env_get_zero, env_get_succ, pure_bind] at hTest
      have hInvTest := testBFuel_pres_baseKeys b₀.q_total _ _ _
        (by simp only [drvSt, Expr.eval, env_get_zero, env_get_succ]; exact hOld) hTest
      refine of_mem_support_ite_eval hd'
        (fun hd' => of_mem_support_bind_eval hd' fun outRev hRev hd' =>
          of_mem_support_bind_eval hd' fun _ _ hd' =>
          of_mem_support_bind_eval hd' fun resSpk hSpk hd' =>
          of_mem_support_ret_eval hd' fun hd' => by
            unfold finishStartSpkC at hSpk
            refine of_mem_support_ret_eval hSpk fun hSpk => ?_
            injection hd' with hp1 _
            have hdEq : d' = resSpk.2 := congrArg Prod.snd hp1
            rw [hdEq, hSpk, finishStartSpkGenE_drvSt_eq, drvSetStE_drvSt_eq]
            unfold pqxdhRevealSpkStepC pqxdhRevealSpkStepG at hRev
            simp only [Comp.eval, Expr.eval, env_get_zero, env_get_succ, pure_bind] at hRev
            exact revealSpkBFuel_pres_baseKeys b₀.q_total _ _ _ _
              (by simp only [env_get_zero]; exact hInvTest) hRev)
        (fun hd' => of_mem_support_ret_eval hd' fun hd' => by
          simp only [Expr.eval] at hd'
          injection hd' with hp1 _; injection hp1 with _ hdEq
          rw [hdEq, drvSetStE_drvSt_eq]; exact hInvTest)

set_option linter.unusedSimpArgs false in
private theorem localStartBodyClampedC_pres_instsLen (b₀ : QueryBudget) (qStart : ℕ) (bm : Bool)
    (xArg : (Ty.prod (e2eDrvStateTy S ℓ) (CryptoVerification.E2E.Costed.sidT S)).denote)
    (hs : xArg.1.2.2.2.1.length ≤ min qStart (min b₀.q_total S.N_send_tot) + 1) {res : _}
    (hd' : res ∈ support ((localStartBodyClampedC (Pt := Pt) (P := P) (C := C) (K := K)
      (decT := decT) (encT := encT) b₀ qStart bm).eval (.cons xArg .nil))) :
    res.1.2.2.2.2.1.length ≤ min qStart (min b₀.q_total S.N_send_tot) + 1 := by
  rcases res with ⟨⟨idx?, d'⟩, pqr?⟩; unfold localStartBodyClampedC at hd'
  refine of_mem_support_caseOpt_eval hd'
    (fun hd' => of_mem_support_ret_eval hd' fun hd' => by
      simp only [Expr.eval, eval_v_refl, eval_v_cons, Env.get, env_get_zero] at hd'
      injection hd' with hp1 _; injection hp1 with _ hdEq; rw [hdEq]; exact hs)
    fun _ hd' => of_mem_support_bind_eval hd' fun _ _ hd' =>
      of_mem_support_ite_eval hd'
        (fun hd' => of_mem_support_bind_eval hd' fun _ _ hd' =>
          of_mem_support_bind_eval hd' fun _ _ hd' =>
          of_mem_support_bind_eval hd' fun resSpk hSpk hd' =>
          of_mem_support_ret_eval hd' fun hd' => by
            unfold finishStartSpkC at hSpk
            refine of_mem_support_ret_eval hSpk fun hSpk => ?_
            injection hd' with hp1 _; dsimp only [Expr.eval, Env.get] at hp1
            have hdEq : d' = resSpk.2 := congrArg Prod.snd hp1
            rw [hdEq, hSpk]; unfold finishStartSpkGenE eLet eCaseOpt v
            simp only [Ext.wk, Ext.refl, Ext.step, Expr.eval, Env.get, env_get_zero, env_get_succ]
            split
            · simp only [drvSetStE, Expr.eval, Env.get, env_get_zero]; exact hs
            · split
              · simp only [drvSetStE, Expr.eval, Env.get, env_get_zero]; exact hs
              · unfold drvSetInstsAndMetaE listSnocE eLet drvInsts v
                simp only [Ext.wk, Ext.refl, Ext.step, Expr.eval, Env.get, env_get_zero,
                  env_get_succ, List.length_append, List.length_singleton, List.length_take]
                omega)
        (fun hd' => of_mem_support_ret_eval hd' fun hd' => by
          simp only [Expr.eval, eval_v_refl, eval_v_cons, Env.get, env_get_zero, env_get_succ] at hd'
          injection hd' with hp1 _; injection hp1 with _ hdEq
          rw [hdEq]; simp only [drvSetStE, Expr.eval, Env.get, env_get_zero]; exact hs)

private theorem localStartHaltedClampedC_pres_drv (b₀ : QueryBudget) (qStart : ℕ) (bm : Bool)
    {Γ : List (Ty (atomicSig ℓ Pt))} (σHE : Expr AOps Γ (.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt))))
    (sidE : Expr AOps Γ (_root_.ReductionDsl.sidT S)) (ρ : Env Γ)
    (Inv : (e2eDrvStateTy S ℓ).denote → Prop)
    (hBody : ∀ xArg res, Inv xArg.1 →
      res ∈ support ((localStartBodyClampedC (Pt := Pt) (P := P) (C := C) (K := K)
        (decT := decT) (encT := encT) b₀ qStart bm).eval (.cons xArg .nil)) → Inv res.1.2)
    (hOld : Inv (unliftVal (Pt := Pt) (t := e2eDrvStateTy S ℓ) (σHE.eval ρ).1))
    {vOut : _} (hv : vOut ∈ support ((localStartHaltedClampedC b₀ qStart bm σHE sidE).eval ρ)) :
    Inv (unliftVal (Pt := Pt) (t := e2eDrvStateTy S ℓ) vOut.2.1) := by
  unfold localStartHaltedClampedC at hv; dsimp only [Comp.eval, Expr.eval] at hv
  rw [pure_bind, mem_support_bind_iff] at hv; obtain ⟨rBody, hrBody, hv⟩ := hv
  let τ1 : Ty (atomicSig ℓ Pt) :=
    .prod (.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt))) (_root_.ReductionDsl.sidT S)
  let ρ1 : Env (τ1 :: Γ) := .cons (t := τ1) (σHE.eval ρ, sidE.eval ρ) ρ
  let argTy : Ty (e2eSig ℓ) := .prod (e2eDrvStateTy S ℓ) (CryptoVerification.E2E.Costed.sidT S)
  let xArg := unliftVal (Pt := Pt) (t := argTy) ((σHE.eval ρ).1, sidE.eval ρ)
  have hxArg : (Expr.pair (.fst (.fst (.var .zero))) (.snd (.var .zero)) :
      Expr AOps _ (liftTy (Pt := Pt) argTy)).eval ρ1 =
      liftVal (Pt := Pt) (t := argTy) xArg := (liftVal_unliftVal (t := argTy) _).symm
  rw [lift1Comp_eval (a := argTy) _ (localStartBodyClampedC (Pt := Pt) b₀ qStart bm) ρ1 xArg hxArg,
    support_map] at hrBody
  obtain ⟨⟨⟨idx?, d'⟩, pqr?⟩, hd', rfl⟩ := hrBody
  have hx1 : xArg.1 = unliftVal (Pt := Pt) (t := e2eDrvStateTy S ℓ) (σHE.eval ρ).1 := by
    dsimp only [xArg, argTy]; rw [unliftVal_prod_fst]
  have hdInv : Inv d' := hBody xArg ((idx?, d'), pqr?) (hx1 ▸ hOld) hd'
  have hvEq : vOut.2.1 = liftVal (Pt := Pt) (t := e2eDrvStateTy S ℓ) d' := by
    cases idx? with
    | none => rw [support_pure, Set.mem_singleton_iff] at hv; rw [hv]; rfl
    | some _ => cases pqr? <;> (rw [support_pure, Set.mem_singleton_iff] at hv; rw [hv]; rfl)
  rw [hvEq, unliftVal_liftVal]; exact hdInv

end PrivDrvHelpers

namespace Internal

theorem prepLocalSmE2EE_inl_insts_eq {S : Setup} {ℓ : ℕ} {Pt : Type}
    {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    (qStart nCorr nPrins : ℕ) (x : (prepLocalSmInTy S ℓ).denote)
    {r0 : (CryptoVerification.E2E.Costed.smRT CryptoVerification.E2E.Costed.GhostStT).denote}
    {s' : (e2eDrvStateTy S ℓ).denote}
    (h : (prepLocalSmE2EE (S := S) (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT)
      (encT := encT) qStart nCorr nPrins).eval (.cons x .nil) = .inl (r0, s')) :
    s'.2.2.2.1 = x.1.2.2.2.1 :=
  (prepLocalSmE2EE_inl_fields_eq qStart nCorr nPrins x h).2

set_option linter.unusedSimpArgs false in
private theorem haltedStepLocalSmGenC_pres_drv {S : Setup} {ℓ : ℕ} {Pt : Type}
    {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    (ops : HaltedDrStepOps ℓ Pt P C K decT encT)
    {ι : Type} {T : OracleSpec ι} (I₀ : Iface (atomicSig ℓ Pt) T)
    (hsmp : I₀.smp = _root_.ReductionDsl.atomicBaseSamplers ℓ Pt)
    (b : QueryBudget) (qSt qI qep : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))}
    (σHE : Expr (atomicE2EOps ℓ P C K decT encT) Γ (.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt))))
    (idxE : Expr (atomicE2EOps ℓ P C K decT encT) Γ .nat)
    (sqE : Expr (atomicE2EOps ℓ P C K decT encT) Γ (atomicSmQT ℓ Pt))
    (ρ : Env Γ) {vOut : _}
    (hv : vOut ∈ support ((haltedStepLocalSmGenC ops I₀ hsmp b qSt qI qep σHE idxE sqE).eval ρ))
    (Q : (e2eDrvStateTy S ℓ).denote → (e2eDrvStateTy S ℓ).denote → Prop)
    (hInl : ∀ (xIn : (prepLocalSmInTy S ℓ).denote) r0 d',
      (prepLocalSmE2EE (S := S) (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
        (min qSt (min b.q_total S.N_send_tot)) b.q_total b.q_total).eval (.cons xIn .nil) =
        .inl (r0, d') → Q xIn.1 d')
    (hFin : ∀ y : (finishLocalSmInTy S ℓ).denote,
      Q y.1 ((finishLocalSmE2EE (S := S) (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT)
        (encT := encT) (min qSt (min b.q_total S.N_send_tot))).eval (.cons y .nil))) :
    Q (unliftVal (Pt := Pt) (t := e2eDrvStateTy S ℓ) (σHE.eval ρ).1)
      (unliftVal (Pt := Pt) (t := e2eDrvStateTy S ℓ) vOut.2.1) := by
  let nInst := min qSt (min b.q_total S.N_send_tot)
  unfold haltedStepLocalSmGenC at hv
  refine of_mem_support_ret_bind_eval hv fun hv => of_mem_support_ret_bind_eval hv fun hv => ?_
  let sH := σHE.eval ρ; let i := idxE.eval ρ; let sq := sqE.eval ρ
  let topT : Ty (atomicSig ℓ Pt) :=
    .prod (.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt))) (.prod .nat (atomicSmQT ℓ Pt))
  let ρIn : Env (topT :: Γ) := .cons (t := topT) (sH, (i, sq)) ρ
  let xIn := unliftVal (Pt := Pt) (t := prepLocalSmInTy S ℓ) (sH.1, (i, sq))
  have hx1 : xIn.1 = unliftVal (Pt := Pt) (t := e2eDrvStateTy S ℓ) sH.1 := by
    dsimp only [xIn, prepLocalSmInTy]; rw [unliftVal_prod_fst]
  let prepAppE : Expr (atomicE2EOps ℓ P C K decT encT) (topT :: Γ) (liftTy (Pt := Pt) (prepLocalSmOutTy S ℓ)) :=
    ops.appLiftE (prepLocalSmE2EE (S := S) nInst b.q_total b.q_total)
      (.pair (.fst (.fst .v0)) (.snd .v0))
  have happ := ops.appLiftE_eval (prepLocalSmE2EE (S := S) nInst b.q_total b.q_total)
    (.pair (.fst (.fst .v0)) (.snd .v0)) ρIn xIn (liftVal_unliftVal (t := prepLocalSmInTy S ℓ) _).symm
  change vOut ∈ support ((Comp.caseSum .v0 _ _).eval (.cons (prepAppE.eval ρIn) ρIn)) at hv
  rcases hprep : (prepLocalSmE2EE (S := S) (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT)
      (encT := encT) nInst b.q_total b.q_total).eval (.cons xIn .nil) with ⟨r0, d'⟩ | act
  · rw [hprep] at happ
    rw [happ, show liftVal (Pt := Pt) (t := prepLocalSmOutTy S ℓ) (.inl (r0, d')) =
        .inl (liftVal (Pt := Pt) r0, liftVal (Pt := Pt) (t := e2eDrvStateTy S ℓ) d') from rfl] at hv
    simp only [Comp.eval, Expr.eval, Expr.v0, Env.get, env_get_zero, support_pure,
      Set.mem_singleton_iff] at hv
    subst hv
    simp only [Expr.eval, Expr.v0, Expr.v2, Env.get, env_get_zero, env_get_succ, ρIn]
    rw [unliftVal_liftVal, ← hx1]; exact hInl xIn r0 d' hprep
  · rw [hprep] at happ
    rw [happ, show liftVal (Pt := Pt) (t := prepLocalSmOutTy S ℓ) (.inr act) =
        .inr (liftVal (Pt := Pt) act) from rfl] at hv
    simp only [Comp.eval, Expr.eval, Expr.v0, Env.get, env_get_zero, pure_bind,
      mem_support_bind_iff] at hv
    obtain ⟨w0, -, hv⟩ := hv
    rw [support_pure, Set.mem_singleton_iff] at hv; subst hv
    simp only [Expr.eval, Expr.v0, Expr.v2, Expr.v4, Env.get, env_get_zero, env_get_succ, ρIn]
    let yFin := unliftVal (Pt := Pt) (t := finishLocalSmInTy S ℓ)
      (sH.1, (i, ((liftVal (Pt := Pt) act).2.2, ((liftVal (Pt := Pt) act).2.1, (w0.1, w0.2.1)))))
    rw [ops.appLiftE_eval (finishLocalSmE2EE (S := S) nInst) _ _ yFin (by
        simp only [Expr.eval, Expr.v0, Expr.v2, Expr.v4, Env.get, env_get_zero, env_get_succ, ρIn]
        exact (liftVal_unliftVal (t := finishLocalSmInTy S ℓ) _).symm), unliftVal_liftVal]
    simpa only [yFin, finishLocalSmInTy, unliftVal_prod_fst] using hFin yFin

theorem haltedStepLocalSmGenC_drvSt_eq {S : Setup} {ℓ : ℕ} {Pt : Type}
    {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    (ops : HaltedDrStepOps ℓ Pt P C K decT encT)
    {ι : Type} {T : OracleSpec ι} (I₀ : Iface (atomicSig ℓ Pt) T)
    (hsmp : I₀.smp = _root_.ReductionDsl.atomicBaseSamplers ℓ Pt)
    (b : QueryBudget) (qSt qI qep : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))}
    (σHE : Expr (atomicE2EOps ℓ P C K decT encT) Γ (.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt))))
    (idxE : Expr (atomicE2EOps ℓ P C K decT encT) Γ .nat)
    (sqE : Expr (atomicE2EOps ℓ P C K decT encT) Γ (atomicSmQT ℓ Pt))
    (ρ : Env Γ) {vOut : _}
    (hv : vOut ∈ support ((haltedStepLocalSmGenC ops I₀ hsmp b qSt qI qep σHE idxE sqE).eval ρ)) :
    (unliftVal (Pt := Pt) (t := e2eDrvStateTy S ℓ) vOut.2.1).2.2.2.2.2.1 =
      (unliftVal (Pt := Pt) (t := e2eDrvStateTy S ℓ) (σHE.eval ρ).1).2.2.2.2.2.1 :=
  (haltedStepLocalSmGenC_pres_drv ops I₀ hsmp b qSt qI qep σHE idxE sqE ρ hv
    (fun d0 d1 => d1.2.2.2.2.2.1 = d0.2.2.2.2.2.1)
    (fun xIn _ _ h => (prepLocalSmE2EE_inl_fields_eq _ _ _ xIn h).1)
    (fun _ => rfl))

set_option linter.unusedSimpArgs false in
theorem kiStepHaltedClampedC_pres_baseKeys {S : Setup} {ℓ : ℕ} {Pt : Type}
    {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    (hP : CryptoWellFormedPrimitivesδ P) (qStart : ℕ) (b₀ : QueryBudget)
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (σE : Expr (atomicE2EOps ℓ P C K decT encT) Γ (drvTy S ℓ Pt))
    (kqE : Expr (atomicE2EOps ℓ P C K decT encT) Γ (_root_.ReductionDsl.keyIndQT S))
    (ρ : Env Γ) {vOut : _} (hOld : DrvBaseKeysInv P (σE.eval ρ))
    (hv : vOut ∈ support ((kiStepHaltedClampedC qStart b₀ σE kqE).eval ρ)) :
    DrvBaseKeysInv P vOut.2 := by
  unfold kiStepHaltedClampedC at hv
  refine of_mem_support_bind_eval hv fun r0 hr0 hv => of_mem_support_ret_eval hv fun hEq => ?_
  rw [hEq]
  let argTy : Ty (e2eSig ℓ) := .prod (e2eDrvStateTy S ℓ) (CryptoVerification.E2E.Costed.keyIndQT S)
  let xArg := unliftVal (Pt := Pt) (t := argTy) (σE.eval ρ, kqE.eval ρ)
  rw [lift1Comp_eval (a := argTy) (.pair σE kqE) (kiStepBodyClampedC (Pt := Pt) qStart b₀) ρ xArg
      (liftVal_unliftVal (t := argTy) _).symm, support_map] at hr0
  obtain ⟨⟨kr, d'⟩, hd', hr0Eq⟩ := hr0
  have hv2 : r0.2 = liftVal (Pt := Pt) (t := e2eDrvStateTy S ℓ) d' := by
    rw [← hr0Eq, liftVal_prod_snd]
  change DrvBaseKeysInv P r0.2; rw [hv2, drvBaseKeysInv_liftVal]
  have hx1 : xArg.1.2.2.2.2.2.1 =
      (unliftVal (Pt := Pt) (t := e2eDrvStateTy S ℓ) (σE.eval ρ)).2.2.2.2.2.1 := by
    dsimp only [xArg, argTy]; rw [unliftVal_prod_fst]
  unfold kiStepBodyClampedC at hd'
  refine of_mem_support_ite_eval hd'
    (fun hd' => of_mem_support_bind_eval hd' fun outKi houtKi hd' =>
      of_mem_support_ret_eval hd' fun hd' => by
        have hdEq := congrArg Prod.snd hd'
        simp only [Expr.eval, Expr.v0, eval_v_refl, eval_v_cons, Env.get, env_get_zero,
          env_get_succ] at hdEq
        rw [hdEq, bhE2EMirrorE_drvSt_eq, drvSetStE_drvSt_eq]
        exact pqxdh1KeyRealStepClampedC_pres_baseKeys hP b₀.q_total _ _ _
          (by simp only [drvSt, Expr.eval, Expr.v0, eval_v_refl, eval_v_cons, Env.get,
                env_get_zero]; rw [hx1]; exact hOld) houtKi)
    (fun hd' => of_mem_support_ret_eval hd' fun hd' => by
      have hdEq := congrArg Prod.snd hd'
      simp only [Expr.eval, Expr.v0, eval_v_refl, eval_v_cons, Env.get, env_get_zero,
        env_get_succ] at hdEq
      rw [hdEq, hx1]; exact hOld)

set_option linter.unusedSimpArgs false in
theorem kiStepHaltedClampedC_eval_bad_qenc {S : Setup} {ℓ : ℕ} {Pt : Type}
    {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    (hP : CryptoWellFormedPrimitivesδ P) (qStart : ℕ) (b₀ : QueryBudget)
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (σE : Expr (atomicE2EOps ℓ P C K decT encT) Γ (drvTy S ℓ Pt))
    (kqE : Expr (atomicE2EOps ℓ P C K decT encT) Γ (keyIndQT (ℓ := ℓ) (Pt := Pt) S))
    (ρ : Env Γ) (kq : KeyIndQuery S) (hkq : kqE.eval ρ = keyIndQenc kq)
    (hOld : DrvBaseKeysInv P (σE.eval ρ))
    (hBad : ¬ Bundle32OkProp (S := S) (ℓ := ℓ) (.inl (.inl kq))) :
    (kiStepHaltedClampedC qStart b₀ σE kqE).eval ρ =
      pure (.inl (.inl (.inl ())), σE.eval ρ) := by
  unfold kiStepHaltedClampedC; dsimp only [Comp.eval]
  let argTy : Ty (e2eSig ℓ) := .prod (e2eDrvStateTy S ℓ) (CryptoVerification.E2E.Costed.keyIndQT S)
  let d0 := unliftVal (Pt := Pt) (t := e2eDrvStateTy S ℓ) (σE.eval ρ)
  let kq0 : (CryptoVerification.E2E.Costed.keyIndQT (ℓ := ℓ) S).denote :=
    CryptoVerification.E2E.Costed.keyIndQenc kq
  have hkqLift : liftVal (Pt := Pt) (t := CryptoVerification.E2E.Costed.keyIndQT S) kq0 =
      keyIndQenc (ℓ := ℓ) (Pt := Pt) kq := by
    cases kq with
    | initiateOPK _ _ bnd | initiateNoOPK _ _ bnd =>
        rcases bnd with ⟨_, _, _, _, _ | ⟨_, _⟩, _, _, _⟩ <;> rfl
    | acceptOPK _ _ _ hdr | acceptNoOPK _ _ _ hdr => rcases hdr with ⟨_, _, _, _ | _, _, _⟩ <;> rfl
    | testSession sid | revealSessionKey sid => cases sid <;> rfl
    | _ => rfl
  have hxArg : (Expr.pair σE kqE).eval ρ = liftVal (Pt := Pt) (t := argTy) (d0, kq0) := by
    dsimp only [Expr.eval]; rw [hkq, ← hkqLift]
    exact congrArg (·, _) (liftVal_unliftVal (t := e2eDrvStateTy S ℓ) (σE.eval ρ)).symm
  rw [lift1Comp_eval (a := argTy) (.pair σE kqE) (kiStepBodyClampedC (Pt := Pt) qStart b₀) ρ
    (d0, kq0) hxArg]
  have hBody : (kiStepBodyClampedC (Pt := Pt) (P := P) (C := C) (K := K)
      (decT := decT) (encT := encT) qStart b₀).eval (.cons (d0, kq0) .nil) =
      pure (.inl (), d0) := by
    unfold kiStepBodyClampedC; dsimp only [Comp.eval]
    split_ifs
    · have hStep : (pqxdh1KeyRealStepClampedC (Pt := Pt) ℓ S P C K decT encT
          (CryptoVerification.E2E.Costed.e2eSessionTargetIface ℓ) b₀.q_total
          (drvSt (.fst .v0)) (.snd .v0)).eval (.cons (d0, kq0) .nil) =
          pure (.inl (), d0.2.2.2.2.2.1) := by
        cases kq with
        | initiateOPK _ _ bnd | initiateNoOPK _ _ bnd =>
            dsimp only [Bundle32OkProp] at hBad
            unfold pqxdh1KeyRealStepClampedC pqxdh1KeyRealStepClampedG
            simp only [Comp.eval, Expr.eval, Expr.v0, Ext.wk, Ext.refl, Ext.step, Env.get,
              env_get_zero, pure_bind]
            dsimp only [pqxdh1KeyRealBodyClampedG, initiateOpkBFuel, initiateNoOpkBFuel, kq0,
              CryptoVerification.E2E.Costed.keyIndQenc, Comp.eval, Expr.eval]
            simp only [Expr.v0, Ext.wk, Ext.refl, Ext.step, Expr.eval, Env.get, env_get_zero,
              env_get_succ]
            split_ifs
            · simp only [rsE, rNoneE, v, Ext.wk, Ext.refl, Ext.step, eval_v_refl, eval_v_cons,
                Expr.eval, Env.get, env_get_zero, drvSt]
            · exact initiateCFuel_eval_bad hP b₀.q_total _ _ _ _ _
                (by simp only [Ext.wk, Ext.refl, Ext.step, Env.get, env_get_zero, env_get_succ,
                      drvSt, Expr.eval]; exact hOld)
                (by simp only [Ext.wk, Ext.refl, Ext.step, Expr.eval, Env.get, env_get_zero,
                      env_get_succ, CryptoVerification.E2E.Costed.bundleV]; exact hBad)
        | _ => exact absurd trivial hBad
      change ((pqxdh1KeyRealStepClampedC (Pt := Pt) ℓ S P C K decT encT
          (CryptoVerification.E2E.Costed.e2eSessionTargetIface ℓ) b₀.q_total
          (drvSt (.fst .v0)) (.snd .v0)).eval (.cons (d0, kq0) .nil) >>= _) = _
      rw [hStep, pure_bind]
      exact congrArg (fun x => pure (Sum.inl (), x))
        (bhE2EMirrorE_rNone_drvSetSt_self (Pt := Pt) (.fst (.var (.succ .zero)))
          (.snd (.var .zero)) (.snd (.var (.succ .zero))) (.fst (.var .zero))
          (.cons (Sum.inl (), d0.2.2.2.2.2.1) (.cons (d0, kq0) .nil)) rfl rfl)
    · rfl
  rw [hBody, map_pure, pure_bind]; dsimp only [Expr.eval, Expr.v0, Env.get]
  exact congrArg (fun x => pure (Sum.inl (Sum.inl (Sum.inl ())), x))
    (liftVal_unliftVal (t := e2eDrvStateTy S ℓ) (σE.eval ρ))

theorem localStartHaltedClampedC_pres_baseKeys {S : Setup} {ℓ : ℕ} {Pt : Type}
    {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    (b₀ : QueryBudget) (qStart : ℕ) (bm : Bool) {Γ : List (Ty (atomicSig ℓ Pt))}
    (σHE : Expr (atomicE2EOps ℓ P C K decT encT) Γ
      (.prod (liftTy (Pt := Pt) (e2eDrvStateTy S ℓ)) (.list (sessHTy ℓ Pt))))
    (sidE : Expr (atomicE2EOps ℓ P C K decT encT) Γ (_root_.ReductionDsl.sidT S))
    (ρ : Env Γ) (hOld : DrvBaseKeysInv P (σHE.eval ρ).1)
    {vOut : _} (hv : vOut ∈ support ((localStartHaltedClampedC b₀ qStart bm σHE sidE).eval ρ)) :
    DrvBaseKeysInv P vOut.2.1 :=
  localStartHaltedClampedC_pres_drv b₀ qStart bm σHE sidE ρ (fun d => BaseKeysInv P d.2.2.2.2.2.1)
    (fun xArg _ h hd => localStartBodyClampedC_pres_baseKeys b₀ qStart bm xArg h hd) hOld hv

theorem promoteSlotKHaltedC_pres_baseKeys {S : Setup} {ℓ : ℕ} {Pt : Type}
    {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    (nInst : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))}
    (kE : Expr (atomicE2EOps ℓ P C K decT encT) Γ .nat)
    (idxOptE : Expr (atomicE2EOps ℓ P C K decT encT) Γ (.opt .nat))
    (σE : Expr (atomicE2EOps ℓ P C K decT encT) Γ (drvTy S ℓ Pt))
    (ρ : Env Γ) (hOld : DrvBaseKeysInv P (σE.eval ρ))
    {vOut : _} (hv : vOut ∈ support ((promoteSlotKHaltedC nInst kE idxOptE σE).eval ρ)) :
    Sum.elim (fun p => DrvBaseKeysInv P p.2) (fun p => DrvBaseKeysInv P p.2.2) vOut := by
  dsimp only [DrvBaseKeysInv] at hOld; unfold promoteSlotKHaltedC at hv
  let argTy : Ty (e2eSig ℓ) := .prod .nat (.prod (.opt .nat) (e2eDrvStateTy S ℓ))
  let xArg := unliftVal (Pt := Pt) (t := argTy) (kE.eval ρ, (idxOptE.eval ρ, σE.eval ρ))
  rw [lift1Comp_eval (a := argTy) (.pair kE (.pair idxOptE σE)) _ ρ xArg
    (liftVal_unliftVal (t := argTy) _).symm, support_map] at hv
  obtain ⟨res, hres, rfl⟩ := hv
  unfold promoteSlotKC at hres; dsimp only [Comp.eval] at hres
  rw [support_pure, Set.mem_singleton_iff] at hres
  have hxσ : xArg.2.2.2.2.2.2.2.1 =
      (unliftVal (Pt := Pt) (t := e2eDrvStateTy S ℓ) (σE.eval ρ)).2.2.2.2.2.1 := by
    dsimp only [xArg, argTy]; rw [unliftVal_prod_snd, unliftVal_prod_snd]
  have hProm := promoteSlotKE_drvSt_eq (Pt := Pt) (P := P) (C := C) (K := K)
    (decT := decT) (encT := encT) nInst (.fst .v0) (.fst (.snd .v0)) (.snd (.snd .v0))
    (.cons xArg .nil)
  rw [← hres] at hProm
  rcases res with ⟨_, d'⟩ | ⟨_, _, d'⟩ <;>
    (dsimp only [Sum.elim, DrvBaseKeysInv] at hProm ⊢
     change BaseKeysInv P (unliftVal (Pt := Pt) (t := e2eDrvStateTy S ℓ)
       (liftVal (Pt := Pt) (t := e2eDrvStateTy S ℓ) d')).2.2.2.2.2.1
     rw [unliftVal_liftVal, hProm]; dsimp only [Expr.eval, Expr.v0, Env.get, env_get_zero]
     rw [hxσ]; exact hOld)

theorem drvSetBitHaltedE_pres_baseKeys {S : Setup} {ℓ : ℕ} {Pt : Type}
    {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (σE : Expr (atomicE2EOps ℓ P C K decT encT) Γ (drvTy S ℓ Pt))
    (bE : Expr (atomicE2EOps ℓ P C K decT encT) Γ .bool) (ρ : Env Γ)
    (hOld : DrvBaseKeysInv P (σE.eval ρ)) :
    DrvBaseKeysInv P ((drvSetBitHaltedE (P := P) (C := C) (K := K)
      (decT := decT) (encT := encT) σE bE).eval ρ) := by
  unfold drvSetBitHaltedE
  let argTy : Ty (e2eSig ℓ) := .prod (e2eDrvStateTy S ℓ) .bool
  let xArg := unliftVal (Pt := Pt) (t := argTy) (σE.eval ρ, bE.eval ρ)
  dsimp only [DrvBaseKeysInv]
  rw [lift1Expr_eval (a := argTy) (.pair σE bE) _ ρ xArg (liftVal_unliftVal (t := argTy) _).symm,
    unliftVal_liftVal]
  unfold drvSetBitE; dsimp only [Expr.eval, env_get_zero, xArg, argTy]
  rw [unliftVal_prod_fst]; exact hOld

theorem extSmStepHaltedC_pres_baseKeys {S : Setup} {ℓ : ℕ} {Pt : Type}
    {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    (b₀ : QueryBudget) (nInst : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))}
    (kE : Expr (atomicE2EOps ℓ P C K decT encT) Γ .nat)
    (σE : Expr (atomicE2EOps ℓ P C K decT encT) Γ (drvTy S ℓ Pt))
    (sqE : Expr (atomicE2EOps ℓ P C K decT encT) Γ _root_.ReductionDsl.smQT)
    (ρ : Env Γ) (hOld : DrvBaseKeysInv P (σE.eval ρ))
    {vOut : _} (hv : vOut ∈ support ((extSmStepHaltedC b₀ nInst kE σE sqE).eval ρ)) :
    DrvBaseKeysInv P vOut.2 := by
  unfold extSmStepHaltedC at hv
  let argTy : Ty (e2eSig ℓ) := .prod .nat (.prod (e2eDrvStateTy S ℓ) CryptoVerification.E2E.Costed.smQT)
  let xArg := unliftVal (Pt := Pt) (t := argTy) (kE.eval ρ, (σE.eval ρ, sqE.eval ρ))
  rw [lift1Comp_eval (a := argTy) (.pair kE (.pair σE sqE)) _ ρ xArg
    (liftVal_unliftVal (t := argTy) _).symm, support_map] at hv
  obtain ⟨⟨sr, d'⟩, hd', rfl⟩ := hv
  have hext := (extSmStepC_fields_eq nInst b₀.q_total b₀.q_total (.fst .v0) (.fst (.snd .v0))
    (.snd (.snd .v0)) (.cons xArg .nil) hd').1
  dsimp only [Expr.eval, Expr.v0, env_get_zero] at hext
  dsimp only [DrvBaseKeysInv]
  change BaseKeysInv P (unliftVal (Pt := Pt) (t := e2eDrvStateTy S ℓ)
    (liftVal (Pt := Pt) (t := e2eDrvStateTy S ℓ) d')).2.2.2.2.2.1
  rw [unliftVal_liftVal, hext]; dsimp only [xArg, argTy]
  rw [unliftVal_prod_snd, unliftVal_prod_fst]; exact hOld

/-- Generic invariant-preservation across `prefixRedHalted subs`, keeping `subs` opaque. -/
theorem prefixRedHalted_pres_inv {S : Setup} {Pt : Type} {ℓ : ℕ}
    {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} {SessH : Type}
    (subs : HaltedPrefixSubprograms S (Pt := Pt) ℓ P C K decT encT SessH)
    (b_on : QueryBudget) (qStart qInst qep k0 : ℕ) (Inv : subs.drvTy.denote → Prop)
    (hEmpty : ∀ {Γ} (bE : Expr _ Γ .bool) ρ, Inv ((subs.emptyDrvStateE bE).eval ρ))
    (hSetBit : ∀ {Γ} (σE : Expr _ Γ subs.drvTy) bE ρ,
      Inv (σE.eval ρ) → Inv ((subs.drvSetBitE σE bE).eval ρ))
    (hKi : ∀ {Γ} (σE : Expr _ Γ subs.drvTy) kqE ρ vOut,
      Inv (σE.eval ρ) → vOut ∈ support ((subs.kiStepC b_on σE kqE).eval ρ) → Inv vOut.2)
    (hStart : ∀ bm {Γ} (σHE : Expr _ Γ (drvHaltedTy subs)) sidE ρ vOut,
      Inv (σHE.eval ρ).1 →
      vOut ∈ support ((subs.localStartHaltedC b_on qStart bm σHE sidE).eval ρ) → Inv vOut.2.1)
    (hProm : ∀ {Γ} kE idxOptE (σE : Expr _ Γ subs.drvTy) ρ vOut,
      Inv (σE.eval ρ) →
      vOut ∈ support ((subs.promoteSlotKC qStart kE idxOptE σE).eval ρ) →
      Sum.elim (fun p => Inv p.2) (fun p => Inv p.2.2) vOut)
    (hExt : ∀ {Γ} kE (σE : Expr _ Γ subs.drvTy) sqE ρ vOut,
      Inv (σE.eval ρ) →
      vOut ∈ support ((subs.extSmStepC b_on qStart kE σE sqE).eval ρ) → Inv vOut.2)
    (hSm : ∀ {Γ} (σHE : Expr _ Γ (drvHaltedTy subs)) idxE sqE ρ vOut,
      Inv (σHE.eval ρ).1 →
      vOut ∈ support ((subs.haltedStepLocalSmC b_on qStart qInst qep σHE idxE sqE).eval ρ) →
      Inv vOut.2.1) :
    (∀ p ∈ support ((prefixRedHalted subs b_on qStart qInst qep k0).init.eval
        (Env.cons (t := .unit) () .nil)), Inv p.2.1) ∧
    (∀ (s : (drvHaltedTy subs).denote) t res, Inv s.1 →
      res ∈ support ((prefixHandlePreHalted subs b_on qStart qInst qep k0).eval
        (.cons s (.cons ((e2eTargetGameCodec S ℓ Pt).qenc t) .nil))) →
      match res with | .inl (_, s') => Inv s'.1 | .inr (_, _, s') => Inv s'.1) ∧
    (∀ (s : (drvHaltedTy subs).denote) p y q, Inv s.1 →
      q ∈ support ((prefixRedHalted subs b_on qStart qInst qep k0).resume.eval
        (.cons s (.cons p (.cons y .nil)))) → Inv q.2.1) ∧
    (∀ (s : (drvHaltedTy subs).denote) t p, Inv s.1 →
      p ∈ support ((prefixHandlePostHalted subs b_on qStart qInst qep k0).eval
        (.cons s (.cons ((e2eTargetGameCodec S ℓ Pt).qenc t) .nil))) → Inv p.2.1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp; dsimp only [prefixRedHalted, Comp.eval, Expr.eval] at hp
    rw [support_pure, Set.mem_singleton_iff] at hp; subst hp
    exact hEmpty (.bool false) (Env.cons (t := .unit) () .nil)
  · intro s t res hs hres
    rcases t with (kq | ⟨sid⟩) | ⟨i, sq⟩
    · rw [prefixHandlePreHalted_eval_ki subs] at hres; dsimp only at hres
      rw [mem_support_bind_iff] at hres; obtain ⟨v0, hv0, hres⟩ := hres
      rw [support_pure, Set.mem_singleton_iff] at hres; subst hres
      unfold prefixKiStepHaltedC at hv0; dsimp only [Comp.eval] at hv0
      rw [pure_bind, mem_support_bind_iff] at hv0; obtain ⟨rKi, hrKi, hv0⟩ := hv0
      dsimp only [Expr.eval, Expr.v0, Expr.v1, Env.get] at hv0
      rw [support_pure, Set.mem_singleton_iff] at hv0; subst hv0
      refine hKi _ _ _ rKi ?_ hrKi; exact hs
    · rw [prefixHandlePreHalted_eval_ctl subs] at hres; dsimp only at hres
      rw [mem_support_bind_iff] at hres; obtain ⟨x, hx, hres⟩ := hres
      have hxInv := hStart true _ _ _ x (by exact hs) hx
      rw [mem_support_bind_iff] at hres; obtain ⟨v0, hv0, hres⟩ := hres
      have hvInv := hProm _ _ _ _ v0 (by exact hxInv) hv0
      rcases v0 with ⟨_, y⟩ | ⟨_, _, y⟩ <;>
        (dsimp only [Comp.eval, Expr.eval, Expr.v0, Env.get] at hres
         rw [support_pure, Set.mem_singleton_iff] at hres; subst hres; exact hvInv)
    · rw [prefixHandlePreHalted_eval_sm subs] at hres; dsimp only at hres
      rw [mem_support_bind_iff] at hres; obtain ⟨rSm, hrSm, hres⟩ := hres
      rw [support_pure, Set.mem_singleton_iff] at hres; subst hres
      refine hSm _ _ _ _ _ ?_ hrSm; exact hs
  · intro s p y q hs hq
    dsimp only [prefixRedHalted, Comp.eval, Expr.eval, Expr.v0, Expr.v1, Expr.v2, Env.get] at hq
    rw [support_pure, Set.mem_singleton_iff] at hq; subst hq; exact hSetBit _ _ _ hs
  · intro s t p hs hp
    rcases t with (kq | ⟨sid⟩) | ⟨i, sq⟩
    · rw [prefixHandlePostHalted_eval_ki subs] at hp
      unfold prefixKiStepHaltedC at hp; dsimp only [Comp.eval] at hp
      rw [pure_bind, mem_support_bind_iff] at hp; obtain ⟨rKi, hrKi, hp⟩ := hp
      dsimp only [Expr.eval, Expr.v0, Expr.v1, Env.get] at hp
      rw [support_pure, Set.mem_singleton_iff] at hp; subst hp
      refine hKi _ _ _ rKi ?_ hrKi; exact hs
    · rw [prefixHandlePostHalted_eval_ctl subs] at hp; dsimp only at hp
      rw [mem_support_bind_iff] at hp; obtain ⟨v0, hv0, hp⟩ := hp
      rw [support_pure, Set.mem_singleton_iff] at hp; subst hp
      refine hStart false _ _ _ v0 ?_ hv0; exact hs
    · rw [prefixHandlePostHalted_eval_sm subs] at hp; dsimp only at hp
      exact of_mem_support_ite hp
        (fun hp => by
          rw [mem_support_bind_iff] at hp; obtain ⟨rExt, hrExt, hp⟩ := hp
          rw [support_pure, Set.mem_singleton_iff] at hp; subst hp
          refine hExt _ _ _ _ rExt ?_ hrExt; exact hs)
        (fun hp => by
          rw [mem_support_bind_iff] at hp; obtain ⟨rSm, hrSm, hp⟩ := hp
          rw [support_pure, Set.mem_singleton_iff] at hp; subst hp
          refine hSm _ _ _ _ _ ?_ hrSm; exact hs)

end Internal

/-! ## §2. Syntactic Guard Commutation across `liftPureRed2` -/

private def bundle32OkE2EE {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (bE : Expr (atomicE2EOps ℓ P C K decT encT) Γ (bundleT (ℓ := ℓ) (Pt := Pt))) :
    Expr (atomicE2EOps ℓ P C K decT encT) Γ .bool :=
  let op32 : (atomicE2EOps ℓ P C K decT encT).Op := .inl (.inl (AtomicPureOp.pbytesLen 32))
  .letE bE
    (.and
      (.and
        (.eqN (.op op32 (.fst (.var .zero))) (.nat 32))
        (.eqN (.op op32 (.fst (.snd (.snd (.var .zero))))) (.nat 32)))
      (.caseOpt (.fst (.snd (.snd (.snd (.snd (.var .zero))))))
        (.bool true) (.eqN (.op op32 (.snd (.var .zero))) (.nat 32))))

namespace Internal

def qEncBundle32OkE2EE {Pt : Type} [BitCodec Pt]
    {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    (S : Setup) (ℓ : ℕ) {σ : Ty (atomicSig ℓ Pt)} :
    Expr (atomicE2EOps ℓ P C K decT encT) [σ, (e2eTargetGameCodec S ℓ Pt).Q] .bool :=
  .caseSum (.var (.succ .zero))
    (.caseSum (.var .zero)
      (.caseSum (.var .zero) (.bool true)
        (.caseSum (.var .zero) (.bool true)
          (.caseSum (.var .zero) (.bool true)
            (.caseSum (.var .zero) (.bool true)
              (.caseSum (.var .zero) (bundle32OkE2EE (.snd (.snd (.var .zero))))
                (.caseSum (.var .zero) (bundle32OkE2EE (.snd (.snd (.var .zero))))
                  (.bool true)))))))
      (.bool true))
    (.bool true)

@[expose] def guardOrigPrefixRed2 {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {Cd : GameCodec (atomicSig ℓ Pt) (BhG S ℓ)}
    (hQ : Cd.Q = (e2eTargetGameCodec S ℓ Pt).Q) (hR : Cd.R = (e2eTargetGameCodec S ℓ Pt).R)
    (R : TwoStageCostedReduction (atomicE2EOps ℓ P C K decT encT) I (BhG S ℓ)
      Cd .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool) :
    TwoStageCostedReduction (atomicE2EOps ℓ P C K decT encT) I (BhG S ℓ)
      Cd .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool where
  σ := R.σ; π := R.π; init := R.init
  handlePre := hQ ▸ hR ▸ .ite (qEncBundle32OkE2EE S ℓ) (hQ ▸ hR ▸ R.handlePre)
    (.ret (.inl (.pair (.inl (.inl (.inl .unit))) (.var .zero))))
  chDone := R.chDone; resume := R.resume
  handlePost := hQ ▸ hR ▸ .ite (qEncBundle32OkE2EE S ℓ) (hQ ▸ hR ▸ R.handlePost)
    (.ret (.pair (.inl (.inl (.inl .unit))) (.var .zero)))
  finish := R.finish

end Internal

private theorem qEncBundle32OkE2EE_eval_eq_pure {Pt : Type} [BitCodec Pt]
    {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    (S : Setup) (ℓ : ℕ) {σ : Ty (atomicSig ℓ Pt)}
    (ρ : Env [σ, (e2eTargetGameCodec S ℓ Pt).Q]) :
    (qEncBundle32OkE2EE (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
      S ℓ (σ := σ)).eval ρ =
      (qEncBundle32OkPureE S ℓ Pt (σ := σ)).eval ρ := by
  match ρ with
  | .cons _ (.cons q .nil) =>
    rcases q with (kq | _) | _
    · rcases kq with _ | (_ | (_ | (_ | (⟨_, _, bnd⟩ | (⟨_, _, bnd⟩ | _)))))
      all_goals rfl
    · rfl
    · rfl

private theorem qEncBundle32OkE2EE_eval_qenc {Pt : Type} [BitCodec Pt]
    {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    (S : Setup) (ℓ : ℕ) {σ : Ty (atomicSig ℓ Pt)} (s : σ.denote) (t : (BhG S ℓ).Domain) :
    (qEncBundle32OkE2EE (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
      S ℓ (σ := σ)).eval (.cons s (.cons ((e2eTargetGameCodec S ℓ Pt).qenc t) .nil)) =
      decide (Bundle32OkProp t) := by
  rw [qEncBundle32OkE2EE_eval_eq_pure]
  rcases t with (kq | _) | _
  · have h := qEncBundle32OkPureE_eval (Pt := Pt) S ℓ 64 (σ := σ) s (.inl (.inl kq))
    rwa [e2eTargetGameCodecSat_qenc_inl] at h
  · rfl
  · rfl

private theorem simulateQ_twoStage_eval1_eval2_of_eval_eq {S₀ : Sig} {O₁ O₂ : Ops S₀}
    {ι₁ ι₂ κ : Type} {T₁ : OracleSpec ι₁} {T₂ : OracleSpec ι₂}
    {I₁ : Iface S₀ T₁} {I₂ : Iface S₀ T₂} {G : OracleSpec κ} {Cd : GameCodec S₀ G}
    {rIn aIn aOut ch rIn2 out σ π : Ty S₀}
    (impl : QueryImpl T₁ (OracleComp T₂)) (hU : ∀ n, simulateQ impl (I₁.fwdU n) = I₂.fwdU n)
    (i1 : Comp O₁ I₁ [rIn] (.prod aIn σ))
    (pre1 : Comp O₁ I₁ [σ, Cd.Q] (.sum (.prod Cd.R σ) (.prod ch (.prod π σ))))
    (cd1 : Comp O₁ I₁ [σ, aOut] ch) (res1 : Comp O₁ I₁ [σ, π, rIn2] (.prod Cd.R σ))
    (post1 : Comp O₁ I₁ [σ, Cd.Q] (.prod Cd.R σ)) (fin1 : Comp O₁ I₁ [σ, aOut, rIn2] out)
    (i2 : Comp O₂ I₂ [rIn] (.prod aIn σ))
    (pre2 : Comp O₂ I₂ [σ, Cd.Q] (.sum (.prod Cd.R σ) (.prod ch (.prod π σ))))
    (cd2 : Comp O₂ I₂ [σ, aOut] ch) (res2 : Comp O₂ I₂ [σ, π, rIn2] (.prod Cd.R σ))
    (post2 : Comp O₂ I₂ [σ, Cd.Q] (.prod Cd.R σ)) (fin2 : Comp O₂ I₂ [σ, aOut, rIn2] out)
    (hInit : ∀ ρ, simulateQ impl (i1.eval ρ) = i2.eval ρ)
    (hPre : ∀ ρ, simulateQ impl (pre1.eval ρ) = pre2.eval ρ)
    (hCd : ∀ ρ, simulateQ impl (cd1.eval ρ) = cd2.eval ρ)
    (hRes : ∀ ρ, simulateQ impl (res1.eval ρ) = res2.eval ρ)
    (hPost : ∀ ρ, simulateQ impl (post1.eval ρ) = post2.eval ρ)
    (hFin : ∀ ρ, simulateQ impl (fin1.eval ρ) = fin2.eval ρ) :
    let R1 : TwoStageCostedReduction O₁ I₁ G Cd rIn aIn aOut ch rIn2 out :=
      ⟨σ, π, i1, pre1, cd1, res1, post1, fin1⟩
    let R2 : TwoStageCostedReduction O₂ I₂ G Cd rIn aIn aOut ch rIn2 out :=
      ⟨σ, π, i2, pre2, cd2, res2, post2, fin2⟩
    (∀ Adv x fuel dflt, simulateQ impl (R1.eval1 Adv x fuel dflt) = R2.eval1 Adv x fuel dflt) ∧
    (∀ m y fuel dflt, simulateQ impl (R1.eval2 m y fuel dflt) = R2.eval2 m y fuel dflt) := by
  intro R1 R2
  have hRun1 : ∀ {α : Type} (dflt : α) (oa : OracleComp (unifSpec + G) α) fuel s,
      simulateQ impl (R1.run1 dflt oa fuel s) = R2.run1 dflt oa fuel s := by
    intro α dflt oa
    induction oa using OracleComp.inductionOn with
    | pure _ => intro _ _; simp [TwoStageCostedReduction.run1]
    | query_bind q _ ih =>
      intro fuel s; rcases q with u | t
      · simp only [TwoStageCostedReduction.run1, construct_query_bind, simulateQ_bind, hU]
        exact bind_congr fun v => ih v fuel s
      · cases fuel with
        | zero => simp [TwoStageCostedReduction.run1]
        | succ f =>
          simp only [TwoStageCostedReduction.run1, construct_query_bind, simulateQ_bind]
          change (simulateQ impl (pre1.eval _) >>= _) = (pre2.eval _ >>= _)
          rw [hPre]
          exact bind_congr fun res => by
            rcases res with ⟨v, s'⟩ | _
            · exact ih (Cd.rdec t v) f s'
            · simp
  have hRunFuel : ∀ {α : Type} (dflt : α) (oa : OracleComp (unifSpec + G) α) fuel s,
      simulateQ impl (runFuel (C := Cd) post1 dflt oa fuel s) =
        runFuel (C := Cd) post2 dflt oa fuel s := by
    intro α dflt oa
    induction oa using OracleComp.inductionOn with
    | pure _ => intro _ _; simp [runFuel]
    | query_bind q _ ih =>
      intro fuel s; rcases q with u | t
      · simp only [runFuel, construct_query_bind, simulateQ_bind, hU]
        exact bind_congr fun v => ih v fuel s
      · cases fuel with
        | zero => simp [runFuel]
        | succ f =>
          simp only [runFuel, construct_query_bind, simulateQ_bind, hPost]
          exact bind_congr fun p => ih (Cd.rdec t p.1) f p.2
  refine ⟨fun Adv x fuel dflt => ?_, fun m y fuel dflt => ?_⟩
  · unfold TwoStageCostedReduction.eval1; dsimp only [R1, R2]
    rw [simulateQ_bind, hInit]
    refine bind_congr fun ⟨a, s0⟩ => ?_
    rw [simulateQ_bind]
    change (simulateQ impl (R1.run1 dflt (Adv a) fuel s0) >>= _) =
      (R2.run1 dflt (Adv a) fuel s0 >>= _)
    rw [hRun1]
    refine bind_congr fun m => ?_
    rcases m with ⟨_, _⟩ | ⟨_, _, _, _, _⟩
    · dsimp only; rw [simulateQ_bind, hCd]; exact bind_congr fun _ => simulateQ_pure _ _
    · exact simulateQ_pure _ _
  · cases m with
    | done _ _ => dsimp only [TwoStageCostedReduction.eval2, R1, R2]; rw [pure_bind, pure_bind, hFin]
    | paused _ _ _ _ _ =>
      dsimp only [TwoStageCostedReduction.eval2, R1, R2]
      rw [simulateQ_bind, hRes]
      refine bind_congr fun _ => ?_
      rw [simulateQ_bind, hRunFuel]; exact bind_congr fun _ => hFin _

private theorem simulateQ_liftPureRed2_phase {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [Inhabited Pt] {ιW : Type} {W : OracleSpec ιW}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (MP : ModelPrimArgs ℓ Pt)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) I Γ t)
    {hc1 hc2} (ρ : Env Γ) :
    simulateQ (MP.sim W)
      ((compUnInl (compUnInl (Comp.inlR _ (e2eRest ℓ Pt W)
        (liftC I (modelE ℓ Pt W) (modelRawTbl ℓ Pt W MP) (noStbl I) c)) hc1) hc2).eval ρ) =
      c.eval ρ :=
  (congrArg (simulateQ (MP.sim W))
    ((compUnInl_eval _ _ ρ).trans ((compUnInl_eval _ _ ρ).trans
      (Comp.inlR_eval (Rt := e2eRest ℓ Pt W) _ ρ)))).trans
    (simulateQ_liftC_eval (sim_ansOK_raw W MP I) c ρ)

private theorem guardPure_liftPureRed2_eval1_and_eval2_eq_gen {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w qTot : ℕ)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + SessG ℓ))
    (R_i : TwoStageCostedReduction
      (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      I (BhG S ℓ) (e2eTargetGameCodec S ℓ Pt)
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool)
    (Adv : Unit → OracleComp (unifSpec + BhG S ℓ) Bool) (dflt : Bool) :
    let R0_sat := withCodec2Sat w R_i
    let Rg_sat := withCodec2Sat w (guardOrigPrefixRed2 (S := S) (ℓ := ℓ) rfl rfl R_i)
    let R1 := guardPurePrefixRed2 S ℓ w (liftPureRed2 (W := SessG ℓ) (I := I) MP R0_sat)
    simulateQ (MP.sim (SessG ℓ)) (R1.eval1 Adv () qTot dflt) =
      Rg_sat.eval1 Adv () qTot dflt ∧
    ∀ (m : Mid (BhG S ℓ) Bool R_i.π.denote R_i.σ.denote (prefixCtxT (ℓ := ℓ) (Pt := Pt)).denote)
      (flip : Bool),
      simulateQ (MP.sim (SessG ℓ)) (R1.eval2 m flip qTot dflt) =
        Rg_sat.eval2 m flip qTot dflt := by
  intro R0_sat Rg_sat R1
  have hL := fun {Γ t} (c : Comp _ I Γ t) {hc1 hc2} ρ =>
    simulateQ_liftPureRed2_phase (W := SessG ℓ) MP c (hc1 := hc1) (hc2 := hc2) ρ
  have hIte : ∀ {α : Type} (b1 b2 : Bool) (c1 : OracleComp _ α) (c2 : OracleComp _ α) (d : α),
      b2 = b1 → simulateQ (MP.sim (SessG ℓ)) c1 = c2 →
      simulateQ (MP.sim (SessG ℓ)) (if b1 = true then c1 else pure d) =
        (if b2 = true then c2 else pure d) := by
    intro _ _ _ _ _ _ hB hC; rw [hB]; split_ifs
    · exact hC
    · exact simulateQ_pure _ _
  have hBoth := @simulateQ_twoStage_eval1_eval2_of_eval_eq
    (atomicSig ℓ Pt) (atomicPureOps ℓ Pt)
    (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
    _ _ _ _ _ (e2eIface ℓ Pt (SessG ℓ) MP I) I (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w)
    .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool R_i.σ R_i.π
    (MP.sim (SessG ℓ)) (sim_ansOK_raw (SessG ℓ) MP I).fwdU
    R1.init R1.handlePre R1.chDone R1.resume R1.handlePost R1.finish
    Rg_sat.init Rg_sat.handlePre Rg_sat.chDone Rg_sat.resume Rg_sat.handlePost Rg_sat.finish
    (fun ρ => hL R0_sat.init ρ)
    (fun ρ => hIte _ _ _ _ _ (qEncBundle32OkE2EE_eval_eq_pure S ℓ ρ) (hL R0_sat.handlePre ρ))
    (fun ρ => hL R0_sat.chDone ρ) (fun ρ => hL R0_sat.resume ρ)
    (fun ρ => hIte _ _ _ _ _ (qEncBundle32OkE2EE_eval_eq_pure S ℓ ρ) (hL R0_sat.handlePost ρ))
    (fun ρ => hL R0_sat.finish ρ)
  exact ⟨hBoth.1 Adv () qTot dflt, fun m flip => hBoth.2 m flip qTot dflt⟩

namespace Internal

theorem guardPure_liftPureRed2_eval1_and_eval2_eq {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w qTot : ℕ) (hw0 : 0 < w)
    (R0 : TwoStageCostedReduction
      (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eSessionTargetIface ℓ Pt) (BhG S ℓ) (e2eTargetGameCodec S ℓ Pt)
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool)
    (Adv : Unit → OracleComp (unifSpec + BhG S ℓ) Bool) (dflt : Bool) :
    let f := e2eSessionReSampFn ℓ Pt w hw0
    let Rg : TwoStageCostedReduction
      (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eSessionTargetIface ℓ Pt) (BhG S ℓ) (e2eTargetGameCodec S ℓ Pt)
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool :=
      guardOrigPrefixRed2 (S := S) (ℓ := ℓ) rfl rfl R0
    let I : Iface (atomicSig ℓ Pt) (unifSpec + SessG ℓ) := reSampI (e2eSessionTargetIface ℓ Pt) f
    let R0_sat : TwoStageCostedReduction
      (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      I (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w)
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool :=
      withCodec2Sat w (reSampR2 f R0)
    let Rg_sat : TwoStageCostedReduction
      (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      I (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w)
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool :=
      withCodec2Sat w (reSampR2 f Rg)
    let R1 := guardPurePrefixRed2 S ℓ w (liftPureRed2 (W := SessG ℓ) (I := I) MP R0_sat)
    simulateQ (MP.sim (SessG ℓ)) (R1.eval1 Adv () qTot dflt) =
      Rg_sat.eval1 Adv () qTot dflt ∧
    ∀ (m : Mid (BhG S ℓ) Bool R0.π.denote R0.σ.denote (prefixCtxT (ℓ := ℓ) (Pt := Pt)).denote)
      (flip : Bool),
      simulateQ (MP.sim (SessG ℓ))
        (R1.eval2
          (m : Mid (BhG S ℓ) Bool R1.π.denote R1.σ.denote (prefixCtxT (ℓ := ℓ) (Pt := Pt)).denote)
          flip qTot dflt) =
        Rg_sat.eval2
          (m : Mid (BhG S ℓ) Bool Rg_sat.π.denote Rg_sat.σ.denote
            (prefixCtxT (ℓ := ℓ) (Pt := Pt)).denote)
          flip qTot dflt :=
  guardPure_liftPureRed2_eval1_and_eval2_eq_gen S ℓ MP w qTot
    (reSampI (e2eSessionTargetIface ℓ Pt) (e2eSessionReSampFn ℓ Pt w hw0))
    (reSampR2 (e2eSessionReSampFn ℓ Pt w hw0) R0) Adv dflt

end Internal

/-! ## §3. Discharging the Guard via `DrvBaseKeysInv` -/

section PrivSec34

variable {Pt : Type} [BitCodec Pt]

section
attribute [local irreducible] kiStepHaltedClampedC

omit [BitCodec Pt] in
private theorem prefixRedHalted_baseKeys_inv (S : Setup) (ℓ : ℕ) (P : Primitives) (C : Crypto)
    (K : MlKem) (qep : ℕ) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (hP : CryptoWellFormedPrimitivesδ P) (b_on : QueryBudget) (qStart qInst k : ℕ) :
    let nInst := min qStart (min b_on.q_total S.N_send_tot)
    let subsP := haltedClampedSubs nInst
      (prefixSubprogramsHalted (Pt := Pt) S ℓ P C K decT encT qStart)
    let R_base := prefixRedHalted subsP b_on qStart qInst qep (min k nInst)
    (∀ p ∈ support (R_base.init.eval (.cons () .nil)), DrvBaseKeysInv P p.2.1) ∧
    (∀ (s : (drvHaltedTy subsP).denote) t res, DrvBaseKeysInv P s.1 →
      res ∈ support ((prefixHandlePreHalted subsP b_on qStart qInst qep (min k nInst)).eval
        (.cons s (.cons ((e2eTargetGameCodec S ℓ Pt).qenc t) .nil))) →
      match res with | .inl (_, s') => DrvBaseKeysInv P s'.1 | .inr (_, _, s') => DrvBaseKeysInv P s'.1) ∧
    (∀ (s : (drvHaltedTy subsP).denote) p y q, DrvBaseKeysInv P s.1 →
      q ∈ support (R_base.resume.eval (.cons s (.cons p (.cons y .nil)))) → DrvBaseKeysInv P q.2.1) ∧
    (∀ (s : (drvHaltedTy subsP).denote) t p, DrvBaseKeysInv P s.1 →
      p ∈ support ((prefixHandlePostHalted subsP b_on qStart qInst qep (min k nInst)).eval
        (.cons s (.cons ((e2eTargetGameCodec S ℓ Pt).qenc t) .nil))) → DrvBaseKeysInv P p.2.1) := by
  intro nInst subsP R_base
  obtain ⟨h1, h2, h3, h4⟩ := prefixRedHalted_pres_inv subsP b_on qStart qInst qep (min k nInst)
    (DrvBaseKeysInv P)
    (fun _ _ => by
      dsimp only [subsP, haltedClampedSubs, prefixSubprogramsHalted]
      rw [emptyDrvStateHaltedE_eval, ← liftVal_e2eDrvStateEnc_eq, drvBaseKeysInv_liftVal]
      exact baseKeysInv_empty P)
    (fun σE bE ρ hs => drvSetBitHaltedE_pres_baseKeys σE bE ρ hs)
    (fun σE kqE ρ _ hs hv => by
      dsimp only [subsP, haltedClampedSubs, prefixSubprogramsHalted] at hv
      exact kiStepHaltedClampedC_pres_baseKeys hP qStart b_on σE kqE ρ hs hv)
    (fun bm _ σHE sidE ρ _ hs hv =>
      localStartHaltedClampedC_pres_baseKeys b_on qStart bm σHE sidE ρ hs hv)
    (fun _ _ _ _ _ hs hv => by
      dsimp only [subsP, haltedClampedSubs] at hv
      refine of_mem_support_ret_bind_eval hv fun hv => of_mem_support_ite_eval hv
        (fun hv => promoteSlotKHaltedC_pres_baseKeys nInst _ _ _ _ (by exact hs) hv)
        (fun hv => of_mem_support_ret_eval hv fun hv => by
          rw [hv]; simp only [Sum.elim, Expr.eval, Expr.v0, Env.get]; exact hs))
    (fun kE σE sqE ρ _ hs hv => extSmStepHaltedC_pres_baseKeys b_on nInst kE σE sqE ρ hs hv)
    (fun σHE idxE sqE ρ _ hs hv => by
      have hEq := haltedStepLocalSmGenC_drvSt_eq (haltedDrStepOps (Pt := Pt) ℓ P C K decT encT)
        (e2eSessionTargetIface ℓ Pt) rfl b_on qStart qInst qep σHE idxE sqE ρ hv
      dsimp only [DrvBaseKeysInv] at hs ⊢; rwa [hEq])
  exact ⟨h1, fun s t res hs hres => by rcases res with ⟨_, _⟩ | ⟨_, _, _⟩ <;> exact h2 s t _ hs hres,
    h3, h4⟩

end

private theorem twoStageRed_withHandles_eval1_and_eval2_eq
    {S : Sig} {O : Ops S} {ι κ : Type} {T : OracleSpec ι} {I : Iface S T}
    {G : OracleSpec κ} {Cd : GameCodec S G} {ctxT : Ty S}
    (R : TwoStageCostedReduction O I G Cd .unit .unit .bool ctxT .bool .bool)
    (hPre₁ : Comp O I [R.σ, Cd.Q] (.sum (.prod Cd.R R.σ) (.prod ctxT (.prod R.π R.σ))))
    (hPost₁ : Comp O I [R.σ, Cd.Q] (.prod Cd.R R.σ))
    (Inv : R.σ.denote → Prop)
    (hInit : ∀ p ∈ support (R.init.eval (.cons () .nil)), Inv p.2)
    (hPresPre : ∀ s t res, Inv s →
      res ∈ support (R.handlePre.eval (.cons s (.cons (Cd.qenc t) .nil))) →
      match res with | .inl (_, s') => Inv s' | .inr (_, _, s') => Inv s')
    (hPresRes : ∀ s p y q, Inv s →
      q ∈ support (R.resume.eval (.cons s (.cons p (.cons y .nil)))) → Inv q.2)
    (hPresPost : ∀ s t p, Inv s →
      p ∈ support (R.handlePost.eval (.cons s (.cons (Cd.qenc t) .nil))) → Inv p.2)
    (hPreEq : ∀ s t, Inv s →
      hPre₁.eval (.cons s (.cons (Cd.qenc t) .nil)) =
        R.handlePre.eval (.cons s (.cons (Cd.qenc t) .nil)))
    (hPostEq : ∀ s t, Inv s →
      hPost₁.eval (.cons s (.cons (Cd.qenc t) .nil)) =
        R.handlePost.eval (.cons s (.cons (Cd.qenc t) .nil)))
    (qTot : ℕ) (Adv : Unit → OracleComp (unifSpec + G) Bool) (dflt : Bool) :
    let Rg : TwoStageCostedReduction O I G Cd .unit .unit .bool ctxT .bool .bool :=
      { R with handlePre := hPre₁, handlePost := hPost₁ }
    Rg.eval1 Adv () qTot dflt = R.eval1 Adv () qTot dflt ∧
    ∀ o ∈ support (R.eval1 Adv () qTot dflt), ∀ flip : Bool,
      Rg.eval2 o.2 flip qTot dflt = R.eval2 o.2 flip qTot dflt := by
  intro Rg
  have hRun1 : ∀ oa fuel (s : R.σ.denote), Inv s →
      Rg.run1 dflt oa fuel s = R.run1 dflt oa fuel s ∧
      ∀ m ∈ support (R.run1 dflt oa fuel s),
        match m with | .done _ s' => Inv s' | .paused _ _ _ s' _ => Inv s' := by
    intro oa; induction oa using OracleComp.inductionOn with
    | pure _ => intro _ s hs; exact ⟨rfl, fun _ hm => by simp [TwoStageCostedReduction.run1] at hm; subst hm; exact hs⟩
    | query_bind q _ ih =>
        intro fuel s hs; rcases q with u | t
        · simp only [TwoStageCostedReduction.run1, construct_query_bind, Rg]
          exact ⟨bind_congr fun v => (ih v fuel s hs).1, fun m hm => by
            rw [mem_support_bind_iff] at hm; obtain ⟨v, -, hm'⟩ := hm; exact (ih v fuel s hs).2 m hm'⟩
        · cases fuel with
          | zero => exact ⟨rfl, fun _ hm => by simp [TwoStageCostedReduction.run1] at hm; subst hm; exact hs⟩
          | succ f =>
              simp only [TwoStageCostedReduction.run1, construct_query_bind]
              refine ⟨(congrArg (· >>= _) (hPreEq s t hs)).trans
                (OracleComp.bind_congr_of_forall_mem_support _ fun res hres => by
                  rcases res with ⟨v, s'⟩ | _
                  · exact (ih (Cd.rdec t v) f s' (hPresPre s t (.inl (v, s')) hs hres)).1
                  · rfl), fun m hm => ?_⟩
              rw [mem_support_bind_iff] at hm; obtain ⟨res, hres, hm'⟩ := hm
              rcases res with ⟨v, s'⟩ | ⟨c, p, s'⟩
              · exact (ih (Cd.rdec t v) f s' (hPresPre s t (.inl (v, s')) hs hres)).2 m hm'
              · rw [support_pure, Set.mem_singleton_iff] at hm'; subst hm'
                exact hPresPre s t (.inr (c, p, s')) hs hres
  have hRunFuel : ∀ oa fuel (s : R.σ.denote), Inv s →
      runFuel (C := Cd) hPost₁ dflt oa fuel s = runFuel (C := Cd) R.handlePost dflt oa fuel s := by
    intro oa; induction oa using OracleComp.inductionOn with
    | pure _ => intro _ _ _; rfl
    | query_bind q _ ih =>
        intro fuel s hs; rcases q with u | t
        · simp only [runFuel, construct_query_bind]; exact bind_congr fun v => ih v fuel s hs
        · cases fuel with
          | zero => rfl
          | succ f =>
              simp only [runFuel, construct_query_bind]
              exact (congrArg (· >>= _) (hPostEq s t hs)).trans
                (OracleComp.bind_congr_of_forall_mem_support _ fun p hp =>
                  ih (Cd.rdec t p.1) f p.2 (hPresPost s t p hs hp))
  refine ⟨?_, ?_⟩
  · unfold TwoStageCostedReduction.eval1
    refine OracleComp.bind_congr_of_forall_mem_support _ fun ⟨a, s0⟩ hp0 => ?_
    change (Rg.run1 dflt (Adv a) qTot s0 >>= _) = (R.run1 dflt (Adv a) qTot s0 >>= _)
    rw [(hRun1 (Adv a) qTot s0 (hInit (a, s0) hp0)).1]; exact bind_congr fun m => by cases m <;> rfl
  · intro o ho flip; unfold TwoStageCostedReduction.eval1 at ho
    rw [mem_support_bind_iff] at ho; obtain ⟨⟨a, s0⟩, hp0, ho⟩ := ho
    rw [mem_support_bind_iff] at ho; obtain ⟨m, hm, ho⟩ := ho
    have hmInv := (hRun1 (Adv a) qTot s0 (hInit (a, s0) hp0)).2 m hm
    rcases m with ⟨_, _⟩ | ⟨t, _, p_idx, s', cont⟩
    · rw [mem_support_bind_iff] at ho; obtain ⟨_, -, ho⟩ := ho
      rw [support_pure, Set.mem_singleton_iff] at ho; subst ho; rfl
    · rw [support_pure, Set.mem_singleton_iff] at ho; subst ho
      dsimp only [TwoStageCostedReduction.eval2, Rg]
      exact OracleComp.bind_congr_of_forall_mem_support _ fun q hq =>
        congrArg (· >>= _) (hRunFuel (cont (Cd.rdec t q.1)) qTot q.2 (hPresRes s' p_idx flip q hmInv hq))

set_option linter.unusedSimpArgs false in
private theorem guardOrig_prefixRedHalted_eval1_and_eval2_eq (S : Setup) (ℓ : ℕ)
    (P : Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (hP : CryptoWellFormedPrimitivesδ P) (b_on : QueryBudget) (qStart qInst k qTot : ℕ)
    (Adv : Unit → OracleComp (unifSpec + BhG S ℓ) Bool) (dflt : Bool) :
    let nInst := min qStart (min b_on.q_total S.N_send_tot)
    let subsP := haltedClampedSubs nInst
      (prefixSubprogramsHalted (Pt := Pt) S ℓ P C K decT encT qStart)
    let R_base := prefixRedHalted subsP b_on qStart qInst qep (min k nInst)
    let Rg := guardOrigPrefixRed2 (S := S) (ℓ := ℓ) rfl rfl R_base
    Rg.eval1 Adv () qTot dflt = R_base.eval1 Adv () qTot dflt ∧
    ∀ o ∈ support (R_base.eval1 Adv () qTot dflt), ∀ flip : Bool,
      Rg.eval2 o.2 flip qTot dflt = R_base.eval2 o.2 flip qTot dflt := by
  intro nInst subsP R_base Rg
  obtain ⟨hInit, hPresPre, hPresRes, hPresPost⟩ :=
    prefixRedHalted_baseKeys_inv (Pt := Pt) S ℓ P C K qep decT encT hP b_on qStart qInst k
  have hKiBad : ∀ (sP : (drvHaltedTy subsP).denote) (kq : KeyIndQuery S),
      DrvBaseKeysInv P sP.1 → ¬ Bundle32OkProp (S := S) (ℓ := ℓ) (.inl (.inl kq)) →
      (prefixKiStepHaltedC subsP b_on
        (Γ := [keyIndQT S, .sum (keyIndQT S) (sidT S), drvHaltedTy subsP,
          (e2eTargetGameCodec S ℓ Pt).Q]) .v2 .v0).eval
        (.cons (keyIndQenc kq) (.cons (.inl (keyIndQenc kq))
          (.cons sP (.cons ((e2eTargetGameCodec S ℓ Pt).qenc (.inl (.inl kq))) .nil)))) =
        pure (.inl (.inl (.inl ())), sP) := by
    intro sP kq hs hp; unfold prefixKiStepHaltedC
    dsimp only [subsP, haltedClampedSubs, prefixSubprogramsHalted, Comp.eval]
    rw [pure_bind, kiStepHaltedClampedC_eval_bad_qenc hP qStart b_on (.fst (.fst .v0)) (.snd .v0) _ kq
        (by simp only [Expr.eval, Expr.v0, Expr.v2, Env.get, env_get_zero, env_get_succ])
        (by simp only [Expr.eval, Expr.v0, Expr.v2, Env.get, env_get_zero, env_get_succ]; exact hs)
        hp, pure_bind]
    simp only [Expr.eval, Expr.v0, Expr.v1, Expr.v2, Env.get, env_get_zero, env_get_succ]
    exact congrArg (fun p => pure (Sum.inl (Sum.inl (Sum.inl ())), p)) (Prod.eta sP)
  have hGuardEq : ∀ {α : Type} (s : R_base.σ.denote) (t : (BhG S ℓ).Domain)
      (c : OracleComp (unifSpec + SessG ℓ) α) (d : α),
      (∀ kq, t = .inl (.inl kq) → ¬ Bundle32OkProp t → pure d = c) →
      (if (qEncBundle32OkE2EE (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
            S ℓ (σ := R_base.σ)).eval
              (.cons (t := R_base.σ) s (.cons ((e2eTargetGameCodec S ℓ Pt).qenc t) .nil)) = true
          then c else pure d) = c := by
    intro _ s t c d hBad
    rw [qEncBundle32OkE2EE_eval_qenc (Pt := Pt) S ℓ (σ := R_base.σ) s t]
    by_cases hp : Bundle32OkProp t
    · rw [decide_eq_true hp]; rfl
    · rw [decide_eq_false hp]; simp only [Bool.false_eq_true, ↓reduceIte]
      rcases t with (kq | _) | _
      · exact hBad kq rfl hp
      · exact absurd trivial hp
      · exact absurd trivial hp
  have hPreEq : ∀ (s : R_base.σ.denote) (t : (BhG S ℓ).Domain), DrvBaseKeysInv P s.1 →
      Rg.handlePre.eval (.cons s (.cons ((e2eTargetGameCodec S ℓ Pt).qenc t) .nil)) =
        R_base.handlePre.eval (.cons s (.cons ((e2eTargetGameCodec S ℓ Pt).qenc t) .nil)) := fun s t hs =>
    hGuardEq s t _ _ fun kq ht hp => by
      subst ht; let sP : (drvHaltedTy subsP).denote := s
      change pure (Sum.inl (Sum.inl (Sum.inl (Sum.inl ())), sP)) =
        (prefixHandlePreHalted subsP b_on qStart qInst qep (min k nInst)).eval
          (.cons sP (.cons ((e2eTargetGameCodec S ℓ Pt).qenc (.inl (.inl kq))) .nil))
      rw [prefixHandlePreHalted_eval_ki subsP]; dsimp only; rw [hKiBad sP kq hs hp, pure_bind]
  have hPostEq : ∀ (s : R_base.σ.denote) (t : (BhG S ℓ).Domain), DrvBaseKeysInv P s.1 →
      Rg.handlePost.eval (.cons s (.cons ((e2eTargetGameCodec S ℓ Pt).qenc t) .nil)) =
        R_base.handlePost.eval (.cons s (.cons ((e2eTargetGameCodec S ℓ Pt).qenc t) .nil)) := fun s t hs =>
    hGuardEq s t _ _ fun kq ht hp => by
      subst ht; let sP : (drvHaltedTy subsP).denote := s
      change pure (Sum.inl (Sum.inl (Sum.inl ())), sP) =
        (prefixHandlePostHalted subsP b_on qStart qInst qep (min k nInst)).eval
          (.cons sP (.cons ((e2eTargetGameCodec S ℓ Pt).qenc (.inl (.inl kq))) .nil))
      rw [prefixHandlePostHalted_eval_ki subsP]; exact (hKiBad sP kq hs hp).symm
  exact twoStageRed_withHandles_eval1_and_eval2_eq R_base Rg.handlePre Rg.handlePost
    (fun s => DrvBaseKeysInv P s.1) hInit
    (fun s t res hs hr => by rcases res with ⟨_, _⟩ | ⟨_, _, _⟩ <;> exact hPresPre s t _ hs hr)
    hPresRes
    (fun s t p hs hp => hPresPost s t p hs hp) hPreEq hPostEq qTot Adv dflt

end PrivSec34

namespace Internal

theorem guardOrigPrefixRed2_eval1_and_eval2_eq {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (P : Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (hP : CryptoWellFormedPrimitivesδ P) (b : QueryBudget) (qStart qDR qInst k qTot : ℕ)
    (Adv : Unit → OracleComp (unifSpec + BhG S ℓ) Bool) (dflt : Bool) :
    let Re := redsHalted (Pt := Pt) S ℓ P C K qep decT encT b qStart qDR qInst
    let Rg := guardOrigPrefixRed2 (S := S) (ℓ := ℓ) rfl rfl (Re.prefixRed k)
    Rg.eval1 Adv () qTot dflt = (Re.prefixRed k).eval1 Adv () qTot dflt ∧
    ∀ o ∈ support ((Re.prefixRed k).eval1 Adv () qTot dflt), ∀ flip : Bool,
      Rg.eval2 o.2 flip qTot dflt = (Re.prefixRed k).eval2 o.2 flip qTot dflt :=
  guardOrig_prefixRedHalted_eval1_and_eval2_eq S ℓ P C K qep decT encT hP
    { b with q_total := min b.q_on b.q_total } qStart qInst k qTot Adv dflt

end Internal

/-! ## §4. Discharging `withCodec2Sat` via `InstsLenLe` -/

set_option linter.unusedSimpArgs false in
private theorem kiStepHaltedClampedC_insts_len_eq {S : Setup} {ℓ : ℕ} {Pt : Type}
    {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    (qStart : ℕ) (b₀ : QueryBudget) {Γ : List (Ty (atomicSig ℓ Pt))}
    (σE : Expr (atomicE2EOps ℓ P C K decT encT) Γ (drvTy S ℓ Pt))
    (kqE : Expr (atomicE2EOps ℓ P C K decT encT) Γ (_root_.ReductionDsl.keyIndQT S))
    (ρ : Env Γ) {vOut : _}
    (hv : vOut ∈ support ((kiStepHaltedClampedC qStart b₀ σE kqE).eval ρ)) :
    vOut.2.2.2.2.1.length = (σE.eval ρ).2.2.2.1.length := by
  unfold kiStepHaltedClampedC at hv
  refine of_mem_support_bind_eval hv fun r0 hr0 hv => of_mem_support_ret_eval hv fun hEq => ?_
  rw [hEq]
  let argTy : Ty (e2eSig ℓ) := .prod (e2eDrvStateTy S ℓ) (CryptoVerification.E2E.Costed.keyIndQT S)
  let xArg := unliftVal (Pt := Pt) (t := argTy) (σE.eval ρ, kqE.eval ρ)
  rw [lift1Comp_eval (a := argTy) (.pair σE kqE) (kiStepBodyClampedC (Pt := Pt) qStart b₀) ρ xArg
    (liftVal_unliftVal (t := argTy) _).symm, support_map] at hr0
  obtain ⟨⟨_, d'⟩, hd', hr0Eq⟩ := hr0
  have hx1 : xArg.1.2.2.2.1.length = (σE.eval ρ).2.2.2.1.length := by
    dsimp only [xArg, argTy]; rw [unliftVal_prod_fst, unliftVal_drvInsts_len]
  have hv2 : r0.2 = liftVal (Pt := Pt) (t := e2eDrvStateTy S ℓ) d' := by
    rw [← hr0Eq, liftVal_prod_snd]
  change r0.2.2.2.2.1.length = _; rw [hv2, liftVal_drvInsts_len]
  unfold kiStepBodyClampedC at hd'
  refine of_mem_support_ite_eval hd'
    (fun hd' => of_mem_support_bind_eval hd' fun _ _ hd' =>
      of_mem_support_ret_eval hd' fun hd' => by
        have hdEq := congrArg Prod.snd hd'
        simp only [Expr.eval, Expr.v0, eval_v_refl, eval_v_cons, Env.get, env_get_zero,
          env_get_succ] at hdEq
        rw [hdEq]; unfold bhE2EMirrorE eLet
        simp only [Expr.eval, eval_v_refl, eval_v_cons, drvSetStE, Env.get, env_get_zero]
        exact hx1)
    (fun hd' => of_mem_support_ret_eval hd' fun hd' => by
      have hdEq := congrArg Prod.snd hd'
      simp only [Expr.eval, Expr.v0, eval_v_refl, eval_v_cons, Env.get, env_get_zero,
        env_get_succ] at hdEq
      rw [hdEq]; exact hx1)

section
attribute [local irreducible] kiStepHaltedClampedC

set_option linter.unusedSimpArgs false in
private theorem prefixRedHalted_instsLen_inv {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (P : Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (b_on : QueryBudget) (qStart qInst k : ℕ) :
    let nInst := min qStart (min b_on.q_total S.N_send_tot)
    let subsP := haltedClampedSubs nInst
      (prefixSubprogramsHalted (Pt := Pt) S ℓ P C K decT encT qStart)
    let R_base := prefixRedHalted subsP b_on qStart qInst qep (min k nInst)
    (∀ p ∈ support (R_base.init.eval (.cons () .nil)),
      InstsLenLe (S := S) (ℓ := ℓ) (Pt := Pt) nInst p.2) ∧
    (∀ (s : (drvHaltedTy subsP).denote) t res, InstsLenLe (S := S) (ℓ := ℓ) (Pt := Pt) nInst s →
      res ∈ support ((prefixHandlePreHalted subsP b_on qStart qInst qep (min k nInst)).eval
        (.cons s (.cons ((e2eTargetGameCodec S ℓ Pt).qenc t) .nil))) →
      match res with
      | .inl (_, s') => InstsLenLe (S := S) (ℓ := ℓ) (Pt := Pt) nInst s'
      | .inr (_, _, s') => InstsLenLe (S := S) (ℓ := ℓ) (Pt := Pt) nInst s') ∧
    (∀ (s : (drvHaltedTy subsP).denote) p y q, InstsLenLe (S := S) (ℓ := ℓ) (Pt := Pt) nInst s →
      q ∈ support (R_base.resume.eval (.cons s (.cons p (.cons y .nil)))) →
      InstsLenLe (S := S) (ℓ := ℓ) (Pt := Pt) nInst q.2) ∧
    (∀ (s : (drvHaltedTy subsP).denote) t p, InstsLenLe (S := S) (ℓ := ℓ) (Pt := Pt) nInst s →
      p ∈ support ((prefixHandlePostHalted subsP b_on qStart qInst qep (min k nInst)).eval
        (.cons s (.cons ((e2eTargetGameCodec S ℓ Pt).qenc t) .nil))) →
      InstsLenLe (S := S) (ℓ := ℓ) (Pt := Pt) nInst p.2) := by
  intro nInst subsP R_base
  obtain ⟨h1, h2, h3, h4⟩ := prefixRedHalted_pres_inv subsP b_on qStart qInst qep (min k nInst)
    (fun (d : (drvTy S ℓ Pt).denote) => d.2.2.2.1.length ≤ nInst + 1)
    (fun _ _ => Nat.zero_le _)
    (fun σE bE ρ hs => by
      dsimp only [subsP, haltedClampedSubs, prefixSubprogramsHalted]; unfold drvSetBitHaltedE
      let argTy : Ty (e2eSig ℓ) := .prod (e2eDrvStateTy S ℓ) .bool
      let xArg := unliftVal (Pt := Pt) (t := argTy) (σE.eval ρ, bE.eval ρ)
      rw [lift1Expr_eval (a := argTy) (.pair σE bE) _ ρ xArg
        (liftVal_unliftVal (t := argTy) _).symm, liftVal_drvInsts_len]
      unfold drvSetBitE; simp only [Expr.eval, Env.get, env_get_zero, xArg, argTy]
      rw [unliftVal_prod_fst, unliftVal_drvInsts_len]; exact hs)
    (fun σE' kqE ρ _ hs hv' => by
      dsimp only [subsP, haltedClampedSubs, prefixSubprogramsHalted] at hv'
      rw [kiStepHaltedClampedC_insts_len_eq qStart b_on σE' kqE ρ hv']; exact hs)
    (fun bm _ σHE' sidE ρ _ hs hv' => by
      dsimp only [subsP, haltedClampedSubs, prefixSubprogramsHalted] at hv'
      have h := localStartHaltedClampedC_pres_drv b_on qStart bm σHE' sidE ρ
        (fun d => d.2.2.2.1.length ≤ nInst + 1)
        (fun xArg _ hx hd => localStartBodyClampedC_pres_instsLen b_on qStart bm xArg hx hd)
        (by rw [unliftVal_drvInsts_len]; exact hs) hv'
      rwa [unliftVal_drvInsts_len] at h)
    (fun kE idxOptE σE ρ _ hs hv => by
      dsimp only [subsP, haltedClampedSubs, prefixSubprogramsHalted] at hv
      let σE' : Expr (atomicE2EOps ℓ P C K decT encT) _ (drvTy S ℓ Pt) := σE
      refine of_mem_support_ret_bind_eval hv fun hv => of_mem_support_ite_eval hv (fun hv => ?_)
        (fun hv => of_mem_support_ret_eval hv fun hv => by
          rw [hv]; simp only [Sum.elim, Expr.eval, Expr.v0, Env.get, env_get_zero]; exact hs)
      unfold promoteSlotKHaltedC at hv
      let argTy : Ty (e2eSig ℓ) := .prod .nat (.prod (.opt .nat) (e2eDrvStateTy S ℓ))
      let xArg := unliftVal (Pt := Pt) (t := argTy) (kE.eval ρ, (idxOptE.eval ρ, σE'.eval ρ))
      have hxPair :
          (Expr.pair (.fst .v0) (.pair (.fst (.snd .v0)) (.snd (.snd .v0))) :
            Expr (atomicE2EOps ℓ P C K decT encT) _ _).eval
            (.cons ((Expr.pair kE (.pair idxOptE σE')).eval ρ) ρ) =
          liftVal (Pt := Pt) (t := argTy) xArg := by
        simp only [Expr.eval, Expr.v0, Env.get, env_get_zero]
        exact (liftVal_unliftVal (t := argTy) _).symm
      erw [lift1Comp_eval (a := argTy) _ _ _ xArg hxPair, support_map] at hv
      obtain ⟨res, hres, hvEq⟩ := hv
      unfold promoteSlotKC at hres; dsimp only [Comp.eval] at hres
      rw [support_pure, Set.mem_singleton_iff] at hres
      have hxσ : xArg.2.2.2.2.2.1.length = (σE'.eval ρ).2.2.2.1.length := by
        dsimp only [xArg, argTy]
        rw [unliftVal_prod_snd, unliftVal_prod_snd, unliftVal_drvInsts_len]
      have hProm : Sum.elim (fun p => p.2.2.2.2.1.length) (fun p => p.2.2.2.2.2.1.length) res ≤
          nInst + 1 := by
        rw [hres]; unfold promoteSlotKE eLet eCaseOpt v
        simp only [ext_refl_wk, ext_step_wk, drvInsts, Expr.v0, Expr.eval, Env.get, env_get_zero,
          env_get_succ]
        split_ifs
        · split
          · simp only [Sum.elim, drvSetInstsAndPausedE, eLet, v, ext_refl_wk, ext_step_wk, drvInsts,
              Expr.eval, Env.get, env_get_zero, env_get_succ, hxσ]; exact hs
          · simp only [Sum.elim, drvSetInstsAndPausedE,
              Computational.Proofs.E2E.Dsl.StartAndExtSmAux.listSetE, eLet, v, ext_refl_wk,
              ext_step_wk, drvInsts, Expr.v0, Expr.v1, Expr.v2, Expr.eval, Env.get, env_get_zero,
              env_get_succ]
            rw [foldr_snoc_idx_len, List.length_take]; omega
        · simp only [Sum.elim, hxσ]; exact hs
      rw [← hvEq]
      rcases res with ⟨idx1, d'⟩ | ⟨ctx1, idx2, d'⟩
      · change (liftVal (Pt := Pt) (t := .prod (.opt .nat) (e2eDrvStateTy S ℓ)) (idx1, d')).2.2.2.2.1.length ≤ _
        rw [liftVal_prod_snd, liftVal_drvInsts_len]; exact hProm
      · change (liftVal (Pt := Pt) (t := .prod _ (.prod (.opt .nat) (e2eDrvStateTy S ℓ)))
          (ctx1, (idx2, d'))).2.2.2.2.2.1.length ≤ _
        rw [liftVal_prod_snd, liftVal_prod_snd, liftVal_drvInsts_len]; exact hProm)
    (fun kE σE' sqE ρ _ hs hv' => by
      dsimp only [subsP, haltedClampedSubs, prefixSubprogramsHalted] at hv'
      unfold extSmStepHaltedC at hv'
      let argTy : Ty (e2eSig ℓ) :=
        .prod .nat (.prod (e2eDrvStateTy S ℓ) CryptoVerification.E2E.Costed.smQT)
      let xArg := unliftVal (Pt := Pt) (t := argTy) (kE.eval ρ, (σE'.eval ρ, sqE.eval ρ))
      rw [lift1Comp_eval (a := argTy) (.pair kE (.pair σE' sqE)) _ ρ xArg
        (liftVal_unliftVal (t := argTy) _).symm, support_map] at hv'
      obtain ⟨⟨sr, d'⟩, hd', rfl⟩ := hv'
      have hext := (extSmStepC_fields_eq nInst b_on.q_total b_on.q_total (.fst .v0)
        (.fst (.snd .v0)) (.snd (.snd .v0)) (.cons xArg .nil) hd').2
      dsimp only [Expr.eval, Expr.v0, env_get_zero] at hext
      change (liftVal (Pt := Pt) (t := .prod _ (e2eDrvStateTy S ℓ)) (sr, d')).2.2.2.2.1.length ≤ _
      rw [liftVal_prod_snd, liftVal_drvInsts_len, hext]
      dsimp only [xArg, argTy]; rw [unliftVal_prod_snd, unliftVal_prod_fst, unliftVal_drvInsts_len]
      exact hs)
    (fun σHE' idxE sqE ρ _ hs hv' => by
      dsimp only [subsP, haltedClampedSubs, prefixSubprogramsHalted] at hv'
      have h := haltedStepLocalSmGenC_pres_drv (haltedDrStepOps (Pt := Pt) ℓ P C K decT encT)
        (e2eSessionTargetIface ℓ Pt) rfl b_on qStart qInst qep σHE' idxE sqE ρ hv'
        (fun d0 d1 => d0.2.2.2.1.length ≤ nInst + 1 → d1.2.2.2.1.length ≤ nInst + 1)
        (fun xIn _ _ h hlen => by rw [(prepLocalSmE2EE_inl_fields_eq _ _ _ xIn h).2]; exact hlen)
        (fun _ _ => by
          unfold finishLocalSmE2EE listSetE
          simp only [Expr.eval, Expr.v0, Expr.v1, Env.get, env_get_zero, env_get_succ]
          rw [foldr_snoc_idx_len, List.length_take]; omega)
      rw [unliftVal_drvInsts_len, unliftVal_drvInsts_len] at h; exact h hs)
  exact ⟨h1, fun s t res hs hres => by rcases res with ⟨_, _⟩ | ⟨_, _, _⟩ <;> exact h2 s t _ hs hres,
    h3, h4⟩

end

private theorem reSampC_support_subset {Pt : Type} [BitCodec Pt]
    {ℓ w : ℕ} {hw0 : 0 < w} {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicE2EOps ℓ P C K decT encT) (e2eSessionTargetIface ℓ Pt) Γ t) (ρ : Env Γ) :
    support ((reSampC (e2eSessionReSampFn ℓ Pt w hw0) c).eval ρ) ⊆ support (c.eval ρ) := by
  let f := e2eSessionReSampFn ℓ Pt w hw0
  have hB : ∀ {α β : Type} {c1 c2 : OracleComp (unifSpec + SessG ℓ) α}
      {k1 k2 : α → OracleComp (unifSpec + SessG ℓ) β},
      support c1 ⊆ support c2 → (∀ x, support (k1 x) ⊆ support (k2 x)) →
      support (c1 >>= k1) ⊆ support (c2 >>= k2) := fun h1 h2 _ hv => by
    rw [mem_support_bind_iff] at hv ⊢; obtain ⟨x, hx, hv⟩ := hv; exact ⟨x, h1 hx, h2 x hv⟩
  induction c with
  | ret _ | query _ _ => exact Set.Subset.rfl
  | sample s e =>
      intro v hv; dsimp only [reSampC, Comp.eval, reSampI, Iface.liftP] at hv ⊢
      have hSim : ∀ {α} (p : ProbComp α),
          support (simulateQ (e2eSessionTargetIface ℓ Pt).fwdU p) = support p := fun p => by
        induction p using OracleComp.inductionOn with
        | pure _ => simp
        | query_bind n _ ih =>
            ext x; simp only [simulateQ_bind, simulateQ_spec_query, mem_support_bind_iff]
            exact ⟨fun ⟨u, _, hx⟩ => ⟨u, mem_support_query n u, ih u ▸ hx⟩,
              fun ⟨u, _, hx⟩ => ⟨u, mem_support_query (spec := unifSpec + SessG ℓ) (.inl n) u,
                (ih u).symm ▸ hx⟩⟩
      rw [hSim] at hv ⊢
      change v ∈ support (atomicSampFn ℓ Pt w hw0 s (e.eval ρ)) at hv
      rwa [support_eq_of_evalDistEq (atomicSampFn_deq ℓ Pt w hw0 s (e.eval ρ))] at hv
  | bind _ _ ih1 ih2 => exact hB (ih1 ρ) fun x => ih2 (.cons x ρ)
  | ite _ _ _ ih1 ih2 => dsimp only [reSampC, Comp.eval]; split_ifs <;> [exact ih1 ρ; exact ih2 ρ]
  | caseOpt e _ _ ih1 ih2 => dsimp only [reSampC, Comp.eval]; cases e.eval ρ with | none => exact ih1 ρ | some x => exact ih2 (.cons x ρ)
  | caseSum e _ _ ih1 ih2 => dsimp only [reSampC, Comp.eval]; cases e.eval ρ with | inl x => exact ih1 (.cons x ρ) | inr y => exact ih2 (.cons y ρ)
  | iter n e _ ih =>
      dsimp only [reSampC, Comp.eval]; generalize e.eval ρ = acc
      induction n generalizing acc with
      | zero => exact Set.Subset.rfl
      | succ _ ihm => exact hB (ih (.cons acc ρ)) ihm
  | findM K l _ ih =>
      dsimp only [reSampC, Comp.eval]; generalize (l.eval ρ).take K = xs
      induction xs with
      | nil => exact Set.Subset.rfl
      | cons x _ ihxs => exact hB (ih (.cons x ρ)) fun b0 => by cases b0 <;> [exact ihxs; exact Set.Subset.rfl]
  | anyM K l _ ih =>
      dsimp only [reSampC, Comp.eval]; generalize (l.eval ρ).take K = xs
      induction xs with
      | nil => exact Set.Subset.rfl
      | cons x _ ihxs => exact hB (ih (.cons x ρ)) fun b0 => by cases b0 <;> [exact ihxs; exact Set.Subset.rfl]
  | mapM K l _ ih =>
      dsimp only [reSampC, Comp.eval]; generalize (l.eval ρ).take K = xs
      induction xs with
      | nil => exact Set.Subset.rfl
      | cons x _ ihxs => exact hB (ih (.cons x ρ)) fun _ => hB ihxs fun _ => Set.Subset.rfl
  | consumeFirstM K l _ _ ih =>
      dsimp only [reSampC, Comp.eval]; generalize (l.eval ρ).take K = xs
      induction xs with
      | nil => exact Set.Subset.rfl
      | cons x _ ihxs => exact hB (ih (.cons x ρ)) fun b0 => by cases b0 <;> [exact hB ihxs fun _ => Set.Subset.rfl; exact Set.Subset.rfl]
  | foldM K l z _ ih =>
      dsimp only [reSampC, Comp.eval]; generalize (l.eval ρ).take K = xs; generalize z.eval ρ = acc
      induction xs generalizing acc with
      | nil => exact Set.Subset.rfl
      | cons x _ ihxs => exact hB (ih (.cons x (.cons acc ρ))) ihxs

private theorem reSampC_prefixHandlePreHalted_eval_sm
    {Pt : Type} [BitCodec Pt] {S : Setup} {ℓ : ℕ} {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} {SessH : Type}
    (f : Compile.ReSamp.SampFn (e2eSessionTargetIface ℓ Pt))
    (subs : HaltedPrefixSubprograms S (Pt := Pt) ℓ P C K decT encT SessH)
    (b : QueryBudget) (qStart qDR qep k : ℕ)
    (s : (drvHaltedTy subs).denote) (i : ℕ) (sq : (SessG ℓ).Domain) :
    (reSampC f (prefixHandlePreHalted subs b qStart qDR qep k)).eval
      (.cons s (.cons (t := (e2eTargetGameCodec S ℓ Pt).Q) (Sum.inr (i, smQenc sq)) .nil)) =
      (reSampC f (subs.haltedStepLocalSmC b qStart qDR qep
        (Γ := [Ty.prod .nat (smQT (ℓ := ℓ) (Pt := Pt)), drvHaltedTy subs,
          (e2eTargetGameCodec S ℓ Pt).Q]) .v1 (.fst .v0) (.snd .v0))).eval
        (.cons (i, smQenc sq)
          (.cons s (.cons (t := (e2eTargetGameCodec S ℓ Pt).Q) (Sum.inr (i, smQenc sq)) .nil))) >>=
      fun p => pure (Sum.inl (Sum.inr p.1, p.2)) := by
  dsimp only [prefixHandlePreHalted, reSampC, Comp.eval, Expr.eval, Expr.v0, Expr.v1,
    Env.get, env_get_zero, env_get_succ]
  rfl

private theorem reSampC_prefixHandlePostHalted_eval_sm_ne
    {Pt : Type} [BitCodec Pt] {S : Setup} {ℓ : ℕ} {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} {SessH : Type}
    (f : Compile.ReSamp.SampFn (e2eSessionTargetIface ℓ Pt))
    (subs : HaltedPrefixSubprograms S (Pt := Pt) ℓ P C K decT encT SessH)
    (b : QueryBudget) (qStart qDR qep k : ℕ)
    (s : (drvHaltedTy subs).denote) (i : ℕ) (sq : (SessG ℓ).Domain)
    (hne : decide (i = k) = false) :
    (reSampC f (prefixHandlePostHalted subs b qStart qDR qep k)).eval
      (.cons s (.cons (t := (e2eTargetGameCodec S ℓ Pt).Q) (Sum.inr (i, smQenc sq)) .nil)) =
      (reSampC f (subs.haltedStepLocalSmC b qStart qDR qep
        (Γ := [Ty.prod .nat (smQT (ℓ := ℓ) (Pt := Pt)), drvHaltedTy subs,
          (e2eTargetGameCodec S ℓ Pt).Q]) .v1 (.fst .v0) (.snd .v0))).eval
        (.cons (i, smQenc sq)
          (.cons s (.cons (t := (e2eTargetGameCodec S ℓ Pt).Q) (Sum.inr (i, smQenc sq)) .nil))) >>=
      fun p => pure (Sum.inr p.1, p.2) := by
  simp only [prefixHandlePostHalted, reSampC, Comp.eval, Expr.eval, Expr.v0, Expr.v1,
    Env.get, hne, Bool.false_eq_true, ↓reduceIte]

set_option linter.unusedSimpArgs false in
private theorem reSampC_haltedStepLocalSmGenC_ge_len
    {Pt : Type} [BitCodec Pt] (S : Setup) (ℓ : ℕ) (P : Primitives) (C : Crypto) (K : MlKem)
    (qep : ℕ) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (b_on : QueryBudget) (qStart qInst w : ℕ) (hw0 : 0 < w)
    (s' : (Ty.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt))).denote)
    (idx : ℕ) (sq : (SessG ℓ).Domain) (hidx : s'.1.2.2.2.1.length ≤ idx) :
    let ops := haltedDrStepOps (Pt := Pt) ℓ P C K decT encT
    let f := e2eSessionReSampFn ℓ Pt w hw0
    (reSampC f (haltedStepLocalSmGenC ops (e2eSessionTargetIface ℓ Pt) rfl
      b_on qStart qInst qep
      (Γ := [Ty.prod .nat (smQT (ℓ := ℓ) (Pt := Pt)),
        Ty.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt)),
        (e2eTargetGameCodec S ℓ Pt).Q]) .v1 (.fst .v0) (.snd .v0))).eval
      (.cons (idx, smQenc sq) (.cons s' (.cons (Sum.inr (idx, smQenc sq)) .nil))) =
      pure ((none, (none, none)), s') := by
  intro ops f
  let nInst := min qStart (min b_on.q_total S.N_send_tot)
  have hGetNone : ∀ (L i : ℕ), L ≤ i →
      ∀ (ys : List (e2eModelInstTy S ℓ).denote),
        (ys.foldr (fun x (acc : ℕ × Option _) =>
          (acc.1 + 1, if decide (acc.1 + 1 + i = L) = true then some x else acc.2)) (0, none)).2 =
        none := by
    intro L i hle ys; induction ys with
    | nil => rfl
    | cons _ _ ih =>
        dsimp only [List.foldr]; rw [decide_eq_false (by omega)]
        simp only [Bool.false_eq_true, ↓reduceIte]; exact ih
  unfold haltedStepLocalSmGenC
  simp only [reSampC, Comp.eval, Expr.eval, Expr.v0, Expr.v1, Ext.wk, Ext.refl, Ext.step,
    Env.get, env_get_zero, env_get_succ, pure_bind]
  let xIn := unliftVal (Pt := Pt) (t := prepLocalSmInTy S ℓ) (s'.1, (idx, smQenc sq))
  let ρTop : Env [Ty.prod (.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt))) (.prod .nat (atomicSmQT ℓ Pt)),
      Ty.prod .nat (smQT (ℓ := ℓ) (Pt := Pt)),
      Ty.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt)), (e2eTargetGameCodec S ℓ Pt).Q] :=
    .cons (s', (idx, smQenc sq)) (.cons (idx, smQenc sq)
      (.cons s' (.cons (t := (e2eTargetGameCodec S ℓ Pt).Q) (Sum.inr (idx, smQenc sq)) .nil)))
  have happ := ops.appLiftE_eval (prepLocalSmE2EE (S := S) nInst b_on.q_total b_on.q_total)
    (.pair (.fst (.fst (.var .zero))) (.snd (.var .zero))) ρTop xIn
    (by simp only [Expr.eval, Env.get, env_get_zero, ρTop]
        exact (liftVal_unliftVal (t := prepLocalSmInTy S ℓ) _).symm)
  have hxLen : xIn.1.2.2.2.1.length ≤ idx := by
    dsimp only [xIn, prepLocalSmInTy]
    rw [unliftVal_prod_fst, unliftVal_drvInsts_len]; exact hidx
  have hx2 : xIn.2.1 = idx := by
    dsimp only [xIn, prepLocalSmInTy]; rw [unliftVal_prod_snd, unliftVal_prod_fst]
    exact unliftVal_liftVal (Pt := Pt) (t := .nat) idx
  have hPrep : (prepLocalSmE2EE (S := S) (ℓ := ℓ) (P := P) (C := C) (K := K)
      (decT := decT) (encT := encT) nInst b_on.q_total b_on.q_total).eval (.cons xIn .nil) =
      .inl ((none, (none, none)), xIn.1) := by
    unfold prepLocalSmE2EE; simp only [Expr.eval, Expr.v0, Env.get, env_get_zero, env_get_succ]
    split_ifs
    · rfl
    · have hNone : (listGetOptE (O := e2eOps ℓ P C K decT encT) nInst
          (.fst (.snd (.snd (.snd (.fst (.var .zero))))))
          (.fst (.snd (.var .zero)))).eval (.cons xIn .nil) = none := by
        unfold listGetOptE
        simp only [Expr.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Env.get, env_get_zero,
          env_get_succ]
        rw [hx2]; exact hGetNone xIn.1.2.2.2.1.length idx hxLen (xIn.1.2.2.2.1.take nInst)
      rw [hNone]; rfl
  rw [hPrep] at happ; rw [happ]
  simp only [Comp.eval, Expr.eval, Expr.v0, Expr.v2, Env.get, env_get_zero, env_get_succ]
  have hx1 : liftVal (Pt := Pt) (t := e2eDrvStateTy S ℓ) xIn.1 = s'.1 := by
    dsimp only [xIn, prepLocalSmInTy]; rw [unliftVal_prod_fst, liftVal_unliftVal]
  change pure ((none, (none, none)), (liftVal (Pt := Pt) (t := e2eDrvStateTy S ℓ) xIn.1, s'.2)) = _
  rw [hx1, Prod.eta s']

private theorem guardOrig_withCodec2Sat_reSampR2_of_base {Pt : Type} [BitCodec Pt]
    {S : Setup} {ℓ : ℕ} {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    (w : ℕ) (hw0 : 0 < w)
    (R_base : TwoStageCostedReduction (atomicE2EOps ℓ P C K decT encT)
      (e2eSessionTargetIface ℓ Pt) (BhG S ℓ) (e2eTargetGameCodec S ℓ Pt)
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool)
    (Inv : R_base.σ.denote → Prop) (qTot : ℕ)
    (Adv : Unit → OracleComp (unifSpec + BhG S ℓ) Bool) (dflt : Bool)
    (hLenInit : ∀ p ∈ support (R_base.init.eval (.cons () .nil)), Inv p.2)
    (hLenPre : ∀ s t res, Inv s →
      res ∈ support (R_base.handlePre.eval (.cons s (.cons ((e2eTargetGameCodec S ℓ Pt).qenc t) .nil))) →
      match res with | .inl (_, s') => Inv s' | .inr (_, _, s') => Inv s')
    (hLenRes : ∀ s p y q, Inv s →
      q ∈ support (R_base.resume.eval (.cons s (.cons p (.cons y .nil)))) → Inv q.2)
    (hLenPost : ∀ s t p, Inv s →
      p ∈ support (R_base.handlePost.eval (.cons s (.cons ((e2eTargetGameCodec S ℓ Pt).qenc t) .nil))) →
      Inv p.2)
    (hStepFromBase : ∀ s i sq, Inv s →
      (reSampR2 (e2eSessionReSampFn ℓ Pt w hw0) R_base).handlePre.eval
        (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc (.inr (i, sq))) .nil)) =
        (reSampR2 (e2eSessionReSampFn ℓ Pt w hw0) R_base).handlePre.eval
          (.cons s (.cons ((e2eTargetGameCodec S ℓ Pt).qenc (.inr (i, sq))) .nil)) ∧
      (reSampR2 (e2eSessionReSampFn ℓ Pt w hw0) R_base).handlePost.eval
        (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc (.inr (i, sq))) .nil)) =
        (reSampR2 (e2eSessionReSampFn ℓ Pt w hw0) R_base).handlePost.eval
          (.cons s (.cons ((e2eTargetGameCodec S ℓ Pt).qenc (.inr (i, sq))) .nil))) :
    let Rg := guardOrigPrefixRed2 (S := S) (ℓ := ℓ) rfl rfl R_base
    let f := e2eSessionReSampFn ℓ Pt w hw0
    (withCodec2Sat w (reSampR2 f Rg)).eval1 Adv () qTot dflt =
      (reSampR2 f Rg).eval1 Adv () qTot dflt ∧
    ∀ o ∈ support ((reSampR2 f Rg).eval1 Adv () qTot dflt), ∀ flip : Bool,
      (withCodec2Sat w (reSampR2 f Rg)).eval2 o.2 flip qTot dflt =
        (reSampR2 f Rg).eval2 o.2 flip qTot dflt :=
  withCodec2Sat_eval1_and_eval2_eq_of_inv w
    (reSampR2 (e2eSessionReSampFn ℓ Pt w hw0) (guardOrigPrefixRed2 (S := S) (ℓ := ℓ) rfl rfl R_base))
    Inv () qTot qTot dflt
    (fun p hp => hLenInit p (reSampC_support_subset R_base.init _ hp))
    (fun s t hs => by rcases t with (_ | _) | ⟨i, sq⟩ <;> [rfl; rfl; exact (hStepFromBase s i sq hs).1])
    (fun s t res hs hres => of_mem_support_ite_eval hres
      (fun h1 => by
        have h0 := hLenPre s t res hs (reSampC_support_subset R_base.handlePre _ h1)
        rcases res with ⟨_, _⟩ | ⟨_, _, _⟩ <;> exact h0)
      (fun h2 => of_mem_support_ret_eval h2 fun hEq => by rw [hEq]; exact hs))
    (fun s p y q hs hq => hLenRes s p y q hs (reSampC_support_subset R_base.resume _ hq))
    (fun s t hs => by rcases t with (_ | _) | ⟨i, sq⟩ <;> [rfl; rfl; exact (hStepFromBase s i sq hs).2])
    (fun s t p hs hp => of_mem_support_ite_eval hp
      (fun h1 => hLenPost s t p hs (reSampC_support_subset R_base.handlePost _ h1))
      (fun h2 => of_mem_support_ret_eval h2 fun hEq => by rw [hEq]; exact hs))
    Adv

private theorem guardOrig_withCodec2Sat_reSampR2_eval1_and_eval2_aux {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (P : Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (b_on : QueryBudget) (qStart qInst k w qTot : ℕ) (hw0 : 0 < w)
    (hwInst : min qStart (min b_on.q_total S.N_send_tot) + 1 ≤ 2 ^ (w - 2))
    (Adv : Unit → OracleComp (unifSpec + BhG S ℓ) Bool) (dflt : Bool) :
    let nInst := min qStart (min b_on.q_total S.N_send_tot)
    let subsP := haltedClampedSubs nInst
      (prefixSubprogramsHalted (Pt := Pt) S ℓ P C K decT encT qStart)
    let R_base := prefixRedHalted subsP b_on qStart qInst qep (min k nInst)
    let Rg := guardOrigPrefixRed2 (S := S) (ℓ := ℓ) rfl rfl R_base
    let f := e2eSessionReSampFn ℓ Pt w hw0
    (withCodec2Sat w (reSampR2 f Rg)).eval1 Adv () qTot dflt =
      (reSampR2 f Rg).eval1 Adv () qTot dflt ∧
    ∀ o ∈ support ((reSampR2 f Rg).eval1 Adv () qTot dflt), ∀ flip : Bool,
      (withCodec2Sat w (reSampR2 f Rg)).eval2 o.2 flip qTot dflt =
        (reSampR2 f Rg).eval2 o.2 flip qTot dflt := by
  intro nInst subsP R_base Rg f
  obtain ⟨hLenInit, hLenPre, hLenRes, hLenPost⟩ :=
    prefixRedHalted_instsLen_inv S ℓ P C K qep decT encT b_on qStart qInst k
  have hStepFromBase : ∀ (s : (drvHaltedTy subsP).denote) (i : ℕ) (sq : (SessG ℓ).Domain),
      InstsLenLe (S := S) (ℓ := ℓ) (Pt := Pt) nInst s →
      (reSampR2 f R_base).handlePre.eval
        (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc (.inr (i, sq))) .nil)) =
        (reSampR2 f R_base).handlePre.eval
          (.cons s (.cons ((e2eTargetGameCodec S ℓ Pt).qenc (.inr (i, sq))) .nil)) ∧
      (reSampR2 f R_base).handlePost.eval
        (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc (.inr (i, sq))) .nil)) =
        (reSampR2 f R_base).handlePost.eval
          (.cons s (.cons ((e2eTargetGameCodec S ℓ Pt).qenc (.inr (i, sq))) .nil)) := by
    intro s i sq hs
    by_cases hi : i ≤ 2 ^ (w - 2)
    · rw [e2eTargetGameCodecSat_qenc_inr_eq_of_le S ℓ Pt w hi sq]; exact ⟨rfl, rfl⟩
    · have hs' : s.1.2.2.2.1.length ≤ nInst + 1 := hs
      have hi1 : s.1.2.2.2.1.length ≤ min i (2 ^ (w - 2)) := by
        rw [Nat.min_eq_right (by omega)]; exact hs'.trans hwInst
      have hi2 : s.1.2.2.2.1.length ≤ i := hi1.trans (Nat.min_le_left _ _)
      have hne1 : decide (min i (2 ^ (w - 2)) = min k nInst) = false := by
        rw [Nat.min_eq_right (by omega)]; have := Nat.min_le_right k nInst; exact decide_eq_false (by omega)
      have hne2 : decide (i = min k nInst) = false := by
        have := Nat.min_le_right k nInst; exact decide_eq_false (by omega)
      have hSmGe : ∀ idx : ℕ, s.1.2.2.2.1.length ≤ idx →
          (reSampC f (subsP.haltedStepLocalSmC b_on qStart qInst qep
            (Γ := [Ty.prod .nat (smQT (ℓ := ℓ) (Pt := Pt)), drvHaltedTy subsP,
              (e2eTargetGameCodec S ℓ Pt).Q]) .v1 (.fst .v0) (.snd .v0))).eval
            (.cons (idx, smQenc sq) (.cons s (.cons (Sum.inr (idx, smQenc sq)) .nil))) =
          pure ((none, (none, none)), s) := fun idx hidx =>
        reSampC_haltedStepLocalSmGenC_ge_len S ℓ P C K qep decT encT b_on qStart qInst w hw0 s idx sq hidx
      rw [e2eTargetGameCodecSat_qenc_inr]
      dsimp only [reSampR2, R_base, prefixRedHalted]
      refine ⟨?_, ?_⟩
      · rw [reSampC_prefixHandlePreHalted_eval_sm f subsP,
            reSampC_prefixHandlePreHalted_eval_sm f subsP,
            hSmGe _ hi1, hSmGe _ hi2]
      · rw [reSampC_prefixHandlePostHalted_eval_sm_ne f subsP (hne := hne1),
            reSampC_prefixHandlePostHalted_eval_sm_ne f subsP (hne := hne2),
            hSmGe _ hi1, hSmGe _ hi2]
  exact guardOrig_withCodec2Sat_reSampR2_of_base w hw0 R_base (InstsLenLe nInst) qTot Adv dflt
    hLenInit (fun s t res hs hres => by rcases res with ⟨_, _⟩ | ⟨_, _, _⟩ <;> exact hLenPre s t _ hs hres)
    hLenRes hLenPost hStepFromBase

namespace Internal

theorem guardOrig_withCodec2Sat_reSampR2_eval1_and_eval2 {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (P : Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (b : QueryBudget) (qStart qDR qInst k w qTot : ℕ) (hw0 : 0 < w)
    (hwInst : min qStart (min (min b.q_on b.q_total) S.N_send_tot) + 1 ≤ 2 ^ (w - 2))
    (Adv : Unit → OracleComp (unifSpec + BhG S ℓ) Bool) (dflt : Bool) :
    let Re := redsHalted (Pt := Pt) S ℓ P C K qep decT encT b qStart qDR qInst
    let Rg := guardOrigPrefixRed2 (S := S) (ℓ := ℓ) rfl rfl (Re.prefixRed k)
    let f := e2eSessionReSampFn ℓ Pt w hw0
    (withCodec2Sat w (reSampR2 f Rg)).eval1 Adv () qTot dflt =
      (reSampR2 f Rg).eval1 Adv () qTot dflt ∧
    ∀ o ∈ support ((reSampR2 f Rg).eval1 Adv () qTot dflt), ∀ flip : Bool,
      (withCodec2Sat w (reSampR2 f Rg)).eval2 o.2 flip qTot dflt =
        (reSampR2 f Rg).eval2 o.2 flip qTot dflt :=
  guardOrig_withCodec2Sat_reSampR2_eval1_and_eval2_aux S ℓ P C K qep decT encT
    { b with q_total := min b.q_on b.q_total } qStart qInst k w qTot hw0 hwInst Adv dflt

end Internal

end Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedCoupling
