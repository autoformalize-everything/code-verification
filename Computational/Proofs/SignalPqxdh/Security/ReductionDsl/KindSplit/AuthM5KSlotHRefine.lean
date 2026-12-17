/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlotH -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSendHRefine -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKSimBase
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthPrfMkHmArmsElim
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseSim
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseHRefine

/-!
# Elimination Refinement for Hoisted `ckRecv` and `mkRecv` (`AuthM5KSlotHRefine`)

Proves `ForgetSimUnderPhi` and `simulateQ` elimination equivalence between the hoisted slot-PRF
reductions (`prfCkRecv1KeyKindProgH`, `prfMkRecv1KeyKindProgH`) and their unhoisted counterparts
(`prfCkRecv1KeyKindProg`, `prfMkRecv1KeyKindProg`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlotHRefine

open OracleSpec OracleComp
open _root_.SignalPqxdh (Setup QueryBudget AuthQuery Bytes Primitives PrimBaseSpec prfMsgKeysSpec
  authSpec authMaxWireLen)
open _root_.SignalPqxdh.Costed (authCodec pqAuthPrimIface pqPrfMkIface)
open _root_.SignalPqxdh.LegacyCosted (pqSig pqxdhOps pqPrimIface msgKeyPrfOracle B)
open _root_.ReductionDsl (Ty Var Expr Env Comp Iface CostedReduction pqAtomicSig pqAtomicOps PB)
open _root_.Computational.Proofs.ReductionDsl.StepSim (mem_support_simulateQ)
open _root_.Computational.Proofs.ReductionDsl.StepSimUnderPhi (ForgetSimUnderPhi)
open _root_.Computational.Proofs.SignalPqxdh.AtomicLift (
  AtomicIface embedTy embedVal projVal embedEnv mapComp tlAuthPrim tlPrfMk aiAuthPrim aiPrfMk
  embedVal_projVal projVal_embedVal mapComp_eval)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (
  PT Ext v bindV letV caseOptV liftPrimComp eval_liftPrimComp
  samplePrim sampleChal queryPrim isSomeE pkbOpkB? aNone
  idealAuthSessionTy idealShadowTy sendQTy recvQTy drKeyTy)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfShadowRefine (
  ShElimInv ext_refl_wk get_cons_zero get_cons_succ)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfRecvShadowRefine (
  ext_step_wk)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfSendShadowRefine (shOf)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndPrimElim (
  primElim0 primElimL)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (
  AuthKindFuels)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKSimBase (
  dispatchAuthQ_eval_qenc)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthPrfMkHmArmsElim (
  hkdfRoC_ce rootRoC_ce)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase (
  authM5StateTy RSM5 authM5ShadowStTy
  preparedM5SendTy preparedM5RecvTy m5RecvSchedResTy
  roM5ShadowArmC roRootM5ShadowArmC syncM5ShadowRespC liftM5Comp1 liftM5PrimChal1
  m5InitPrin1KeyB m5CorruptB m5GenSpkB m5GenOpkB m5RegisterB
  prepareAuthM5SendKC finishUnifSendKC prepareAuthM5RecvKC finishAuthM5RecvKC
  evalIdealRootCacheKC)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseSim (
  liftM5Comp1_eval)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseH (shA)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseHRefine (
  m5IdealS m5AtomicIdealS m5ShadowIdealS
  simulateQ_primElimL_embedPrim simulateQ_primElimL_liftPrimComp
  prepareAuthM5SendHC_elim finishUnifSendHC_elim prepareAuthM5RecvHC_elim
  shadowInitC_elim_lift shadowFstC_elim_lift shadowArmC_elim_lift shadowBindC_elim_lift)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSendHRefine (
  m5InitPrin1KeyB_idealS m5CorruptB_idealS m5GenSpkB_idealS m5GenOpkB_idealS m5RegisterB_idealS
  roM5ShadowArmC_idealS roRootM5ShadowArmC_idealS syncM5ShadowRespC_idealS
  prepareAuthM5RecvKC_idealS finishAuthM5RecvKC_idealS
  mapComp_tlPrfMk_eval liftM5PrimChal1_tlPrfMk_eval
  bind_congr_eq bind_congr_map_eq mem_support_embedPrim
  prepareAuthM5SendKC_ce prepareAuthM5RecvKC_ce finishAuthM5RecvKC_ce evalIdealRootCacheKC_ce)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlot (
  m5SlotMetaTy m5SlotResLegTy m5SlotShadowStTy
  smHalted smForged smTargetKey? smNonB2 smCSlot smMkSeed smBornKeys smBornCount smUpd
  slotHaltedAtomE slotSetHaltedAtomE slotConsNonB2AtomE
  m5SlotSendKC optBKeyEqSomeE evalSlotRecvSchedPreKC
  evalSlotTargetForgedPrimKC evalSlotTargetForgedChalKC
  m5SlotRecvPrimKC m5SlotRecvChalKC
  slotSyncMetaC slotRoArmC slotRoRootArmC slotBaseArmPrimC slotBaseArmChalC
  m5SlotSendClosedKC m5SlotRecvPrimClosedKC m5SlotRecvChalClosedKC
  prfCkRecvInitLegC prfCkRecvKindInitC prfCkRecvKindHandleC prfCkRecvKindFinishC
  prfCkRecv1KeyKindProg
  prfMkRecvInitLegC prfMkRecvKindInitC prfMkRecvKindHandleC prfMkRecvKindFinishC
  prfMkRecv1KeyKindProg)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlotH (
  m5SlotShadowStHTy m5SlotSendHC m5SlotRecvPrimHC m5SlotRecvChalHC
  m5SlotSendClosedHC m5SlotRecvPrimClosedHC m5SlotRecvChalClosedHC
  ckRecvArm_sendH ckRecvArm_recvH
  prfCkRecvKindInitCH prfCkRecvKindHandleCH prfCkRecvKindFinishCH prfCkRecv1KeyKindProgH
  mkRecvArm_sendH mkRecvArm_recvH
  prfMkRecvKindInitCH prfMkRecvKindHandleCH prfMkRecvKindFinishCH prfMkRecv1KeyKindProgH)

local macro "unfold_v" : tactic => `(tactic| (
  try unfold _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bindV
  try unfold _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV
  try unfold _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.caseOptV
  try unfold _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC))

private abbrev φMk (P : Primitives) :=
  primElimL _root_.SignalPqxdh.Costed.msgKeyPrfOracle.spec P

private abbrev φMkL (P : Primitives) :=
  primElimL msgKeyPrfOracle.spec P

private theorem tlAuthPrim_unsup : ∀ g, tlAuthPrim.unsupportedW g = 0 := fun _ => rfl
private theorem tlPrfMk_unsup : ∀ g, tlPrfMk.unsupportedW g = 0 := fun g => by cases g <;> rfl

private theorem comp_query_eval_congr {ι : Type} {T : OracleSpec.{0, 0} ι}
    {I : Iface pqSig T} {Γ₁ Γ₂ : List PT}
    (q : I.Tag) {e₁ : Expr pqxdhOps Γ₁ (I.dom q)} {e₂ : Expr pqxdhOps Γ₂ (I.dom q)}
    {ρ₁ : Env Γ₁} {ρ₂ : Env Γ₂} (he : e₁.eval ρ₁ = e₂.eval ρ₂) :
    (Comp.query (O := pqxdhOps) (I := I) q e₁).eval ρ₁ =
      (Comp.query (O := pqxdhOps) (I := I) q e₂).eval ρ₂ := by
  dsimp only [Comp.eval]
  generalize e₁.eval ρ₁ = a₁ at he ⊢
  generalize e₂.eval ρ₂ = a₂ at he ⊢
  subst he; rfl

private theorem embedVal_slotInit (x : (Ty.prod authM5StateTy m5SlotMetaTy).denote) :
    (embedVal (.prod authM5StateTy m5SlotMetaTy) x).1 = embedVal authM5StateTy x.1 := rfl

private theorem embedVal_rsm5_snd (r : RSM5.denote) :
    (embedVal RSM5 r).2 = embedVal authM5StateTy r.2 := rfl

private theorem projVal_embedVal_m5 (m : authM5StateTy.denote) :
    projVal authM5StateTy (embedVal authM5StateTy m) = m :=
  projVal_embedVal authM5StateTy m

/-- The raw ideal-session list inside `m5SlotShadowStTy`. -/
@[expose, reducible] def slotIdealS (s : m5SlotShadowStTy.denote) :
    List idealAuthSessionTy.denote :=
  m5ShadowIdealS s.1

/-! ## Section 1: Cross-Context Evaluation Lemmas for Slot-Specific Blocks -/

section SlotCrossCtx

variable {K_on K_ro : ℕ}
  {Δ' Δ Γ₁' Γ₁ Γ₂' Γ₂ Γ₃' Γ₃ : List PT} {ρ' : Env Δ'} {ρ : Env Δ}

set_option maxHeartbeats 600000 in
private theorem finishUnifSendKC_ce
    {p' : Var Γ₁' preparedM5SendTy} {p : Var Γ₁ preparedM5SendTy}
    {mst' : Var Γ₂' authM5StateTy} {mst : Var Γ₂ authM5StateTy}
    {nonB2' : Var Γ₃' (.list (B 32))} {nonB2 : Var Γ₃ (.list (B 32))}
    [Ext Γ₁' Δ'] [Ext Γ₁ Δ] [Ext Γ₂' Δ'] [Ext Γ₂ Δ] [Ext Γ₃' Δ'] [Ext Γ₃ Δ]
    (h1 : ρ'.get (Ext.wk p') = ρ.get (Ext.wk p))
    (h2 : ρ'.get (Ext.wk mst') = ρ.get (Ext.wk mst))
    (h3 : ρ'.get (Ext.wk nonB2') = ρ.get (Ext.wk nonB2)) :
    (finishUnifSendKC p' mst' nonB2').eval ρ' = (finishUnifSendKC p mst nonB2).eval ρ := by
  ceAuto []

set_option maxHeartbeats 800000 in
private theorem evalSlotRecvSchedPreKC_ce
    {mst' : Var Γ₁' authM5StateTy} {mst : Var Γ₁ authM5StateTy}
    {metaV' : Var Γ₂' m5SlotMetaTy} {metaV : Var Γ₂ m5SlotMetaTy}
    {p' : Var Γ₃' preparedM5RecvTy} {p : Var Γ₃ preparedM5RecvTy}
    [Ext Γ₁' Δ'] [Ext Γ₁ Δ] [Ext Γ₂' Δ'] [Ext Γ₂ Δ] [Ext Γ₃' Δ'] [Ext Γ₃ Δ]
    (h1 : ρ'.get (Ext.wk mst') = ρ.get (Ext.wk mst))
    (h2 : ρ'.get (Ext.wk metaV') = ρ.get (Ext.wk metaV))
    (h3 : ρ'.get (Ext.wk p') = ρ.get (Ext.wk p)) :
    (evalSlotRecvSchedPreKC K_on K_ro mst' metaV' p').eval ρ' =
      (evalSlotRecvSchedPreKC K_on K_ro mst metaV p).eval ρ := by
  ceAuto [hkdfRoC_ce, rootRoC_ce, evalIdealRootCacheKC_ce]

private theorem evalSlotTargetForgedPrimKC_ce
    {ms' : Expr pqxdhOps Δ' (B 32)} {ms : Expr pqxdhOps Δ (B 32)}
    {dk' : Expr pqxdhOps Δ' drKeyTy} {dk : Expr pqxdhOps Δ drKeyTy}
    {p' : Expr pqxdhOps Δ' preparedM5RecvTy} {p : Expr pqxdhOps Δ preparedM5RecvTy}
    (h1 : ms'.eval ρ' = ms.eval ρ) (h2 : dk'.eval ρ' = dk.eval ρ) (h3 : p'.eval ρ' = p.eval ρ) :
    (evalSlotTargetForgedPrimKC ms' dk' p').eval ρ' =
      (evalSlotTargetForgedPrimKC ms dk p).eval ρ := by
  ceAuto []

private theorem evalSlotTargetForgedChalKC_ce
    {dk' : Expr pqxdhOps Δ' drKeyTy} {dk : Expr pqxdhOps Δ drKeyTy}
    {p' : Expr pqxdhOps Δ' preparedM5RecvTy} {p : Expr pqxdhOps Δ preparedM5RecvTy}
    (h1 : dk'.eval ρ' = dk.eval ρ) (h2 : p'.eval ρ' = p.eval ρ) :
    (evalSlotTargetForgedChalKC dk' p').eval ρ' =
      (evalSlotTargetForgedChalKC dk p).eval ρ := by
  unfold evalSlotTargetForgedChalKC; unfold_v
  simp only [Comp.eval, pure_bind]
  refine bind_congr_eq (by
    rw [eval_liftPrimComp, eval_liftPrimComp]; exact congrArg _
      (comp_query_eval_congr _ (by
        simp only [AuthM5KBase.pmrMsg,
          _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.pkmPqRatchetMsg,
          v, Expr.eval, ext_step_wk, ext_refl_wk, get_cons_zero, get_cons_succ, h1, h2]; rfl))) fun sp? _ => ?_
  simp only [v, Expr.eval, ext_refl_wk, get_cons_zero]
  cases sp? with
  | none => rfl
  | some sp =>
    refine bind_congr_eq (comp_query_eval_congr _ rfl) fun mk _ => ?_
    refine bind_congr_eq (by
      rw [eval_liftPrimComp, eval_liftPrimComp]; exact congrArg _
        (comp_query_eval_congr _ (by
          simp only [AuthM5KBase.pmrMsg,
            _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.pkmAeadCt,
            Expr.eval, ext_step_wk, ext_refl_wk, get_cons_zero, get_cons_succ, h2]; rfl))) fun dec? _ => ?_
    simp only [isSomeE, Expr.eval, get_cons_zero]

private theorem isTargetB2RootKeyE_eq
    {tk1 : Expr pqxdhOps Δ' (.opt AuthM5KBase.bKeyTy)} {tk2 : Expr pqxdhOps Δ (.opt AuthM5KBase.bKeyTy)}
    {rk1 : Expr pqxdhOps Δ' (B 32)} {rk2 : Expr pqxdhOps Δ (B 32)}
    (h1 : tk1.eval ρ' = tk2.eval ρ) (h2 : rk1.eval ρ' = rk2.eval ρ) :
    (AuthM5KBase.isTargetB2RootKeyE tk1 rk1).eval ρ' =
      (AuthM5KBase.isTargetB2RootKeyE tk2 rk2).eval ρ := by
  ceAuto []

end SlotCrossCtx

attribute [local irreducible] prepareAuthM5SendKC finishUnifSendKC
  prepareAuthM5RecvKC finishAuthM5RecvKC
  evalSlotRecvSchedPreKC evalSlotTargetForgedPrimKC evalSlotTargetForgedChalKC
  roM5ShadowArmC roRootM5ShadowArmC

/-! ## Section 2: Legacy Hoisted Leg Elimination Lemmas -/

set_option maxHeartbeats 600000 in
private theorem m5SlotSendClosedHC_elim (P : Primitives) (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    (mst : authM5StateTy.denote) (metaV : m5SlotMetaTy.denote) (x : sendQTy.denote) :
    simulateQ (primElim0 P)
      ((m5SlotSendClosedHC S K_on K_ro opk).eval
        (.cons (((mst, metaV), x), shOf P (m5IdealS mst)) .nil)) =
      (fun r => (r, shOf P (m5IdealS r.1.2))) <$>
        simulateQ (primElim0 P)
          ((m5SlotSendClosedKC S K_on K_ro opk).eval (.cons ((mst, metaV), x) .nil)) := by
  cases opk <;>
    (unfold m5SlotSendClosedHC m5SlotSendClosedKC m5SlotSendHC m5SlotSendKC; unfold_v;
     simp only [↓reduceIte, Bool.false_eq_true, Comp.eval, pure_bind, v, Expr.eval,
       isSomeE, pkbOpkB?, aNone, ext_step_wk, ext_refl_wk, get_cons_zero, get_cons_succ];
     split_ifs
     · simp only [simulateQ_pure, map_pure]
     · simp only [simulateQ_bind, map_bind]
       rw [prepareAuthM5SendHC_elim P false S K_on K_ro]
       refine bind_congr_eq (congrArg (simulateQ (primElim0 P)) (prepareAuthM5SendKC_ce rfl rfl rfl))
         fun p? _ => ?_
       cases p? with
       | none => simp only [simulateQ_pure, map_pure]
       | some p =>
         dsimp only
         have hTgt : ∀ {Γ₁ Γ₂ : List PT} {ρ₁ : Env Γ₁} {ρ₂ : Env Γ₂}
             {tk₁ : Expr pqxdhOps Γ₁ (.opt AuthM5KBase.bKeyTy)}
             {tk₂ : Expr pqxdhOps Γ₂ (.opt AuthM5KBase.bKeyTy)}
             {rk₁ : Expr pqxdhOps Γ₁ (B 32)} {rk₂ : Expr pqxdhOps Γ₂ (B 32)},
             tk₁.eval ρ₁ = tk₂.eval ρ₂ → rk₁.eval ρ₁ = rk₂.eval ρ₂ →
             (AuthM5KBase.isTargetB2RootKeyE tk₁ rk₁).eval ρ₁ =
               (AuthM5KBase.isTargetB2RootKeyE tk₂ rk₂).eval ρ₂ :=
           fun h1 h2 => isTargetB2RootKeyE_eq h1 h2
         split_ifs with hc1 hc2
         · simp only [simulateQ_pure, map_pure]
         · exfalso; apply hc2
           rwa [← congrArg (_ && ·) (hTgt rfl rfl)]
         · exfalso; apply hc1
           rwa [congrArg (_ && ·) (hTgt rfl rfl)]
         · simp only [simulateQ_bind, map_bind]
           rw [finishUnifSendHC_elim P _ _ _ _ _
             (by simp only [ShElimInv, shOf, v, Expr.eval, ext_step_wk, ext_refl_wk,
               get_cons_zero, get_cons_succ])]
           rw [bind_map_left]
           refine bind_congr_eq (congrArg (simulateQ (primElim0 P)) (finishUnifSendKC_ce rfl rfl rfl))
             fun r _ => by simp only [simulateQ_pure, map_pure])

private theorem m5SlotRecvPrimClosedHC_elim (P : Primitives) (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    (mst : authM5StateTy.denote) (metaV : m5SlotMetaTy.denote) (x : recvQTy.denote) :
    simulateQ (primElim0 P)
      ((m5SlotRecvPrimClosedHC S K_on K_ro opk).eval
        (.cons (((mst, metaV), x), shOf P (m5IdealS mst)) .nil)) =
      (fun r => (r, shOf P (m5IdealS r.1.2))) <$>
        simulateQ (primElim0 P)
          ((m5SlotRecvPrimClosedKC S K_on K_ro opk).eval (.cons ((mst, metaV), x) .nil)) := by
  unfold m5SlotRecvPrimClosedHC m5SlotRecvPrimClosedKC m5SlotRecvPrimHC m5SlotRecvPrimKC; unfold_v
  simp only [Comp.eval, pure_bind, Expr.eval, Env.get, simulateQ_bind, map_bind]
  rw [prepareAuthM5RecvHC_elim P false S K_on opk _ _ _ _
    (by simp only [ShElimInv, shOf, v, Expr.eval, ext_step_wk, ext_refl_wk,
      get_cons_zero, get_cons_succ])]
  refine bind_congr_eq (congrArg (simulateQ (primElim0 P)) (prepareAuthM5RecvKC_ce rfl rfl)) fun p? hp? => ?_
  simp only [v, Expr.eval, ext_refl_wk, get_cons_zero]
  cases p? with
  | none =>
    simp only [simulateQ_pure, map_pure, Expr.eval, aNone,
      ext_step_wk, ext_refl_wk, get_cons_zero, get_cons_succ]
  | some p =>
    dsimp only
    simp only [simulateQ_bind, map_bind]
    have hTag := prepareAuthM5RecvKC_idealS false S K_on opk
      (Var.zero : Var [authM5StateTy, _] _)
      (Var.zero : Var [recvQTy, m5SlotMetaTy, authM5StateTy, _] _) _
      (by with_reducible exact mem_support_simulateQ _ _ hp?)
    refine bind_congr_eq ?_ fun pre? _ => ?_
    · exact congrArg (simulateQ (primElim0 P)) (evalSlotRecvSchedPreKC_ce rfl rfl rfl)
    cases pre? with
    | none =>
      simp only [simulateQ_pure, map_pure, Expr.eval, aNone,
        ext_step_wk, ext_refl_wk, get_cons_zero, get_cons_succ]
    | some pre =>
      simp only [simulateQ_bind, map_bind, ext_step_wk, ext_refl_wk, get_cons_zero, get_cons_succ]
      refine bind_congr_eq (by
        cases pre.2.2 with
        | none => rfl
        | some dk => exact congrArg (simulateQ (primElim0 P)) (evalSlotTargetForgedPrimKC_ce rfl rfl rfl))
        fun fS _ => ?_
      refine bind_congr_eq (congrArg (simulateQ (primElim0 P))
        (finishAuthM5RecvKC_ce rfl rfl)) fun fin hfin => ?_
      have hR := finishAuthM5RecvKC_idealS false S K_on _ _ _ (mem_support_simulateQ _ _ hfin)
      simp only [simulateQ_pure, map_pure]
      exact congrArg pure (Prod.ext rfl (by
        simp only [v, Expr.eval, ext_step_wk, ext_refl_wk,
          get_cons_zero, get_cons_succ, hR, hTag]))

set_option maxHeartbeats 600000 in
private theorem m5SlotRecvChalClosedHC_elim (P : Primitives) (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    (mst : authM5StateTy.denote) (metaV : m5SlotMetaTy.denote) (x : recvQTy.denote) :
    simulateQ (φMkL P)
      ((m5SlotRecvChalClosedHC S K_on K_ro opk).eval
        (.cons (((mst, metaV), x), shOf P (m5IdealS mst)) .nil)) =
      (fun r => (r, shOf P (m5IdealS r.1.2))) <$>
        simulateQ (φMkL P)
          ((m5SlotRecvChalClosedKC S K_on K_ro opk).eval (.cons ((mst, metaV), x) .nil)) := by
  unfold m5SlotRecvChalClosedHC m5SlotRecvChalClosedKC m5SlotRecvChalHC m5SlotRecvChalKC; unfold_v
  simp only [Comp.eval, pure_bind, Expr.eval, Env.get, simulateQ_bind, map_bind]
  rw [simulateQ_primElimL_liftPrimComp, simulateQ_primElimL_liftPrimComp,
    prepareAuthM5RecvHC_elim P false S K_on opk _ _ _ _
      (by simp only [ShElimInv, shOf, v, Expr.eval, ext_step_wk, ext_refl_wk,
        get_cons_zero, get_cons_succ])]
  refine bind_congr_eq (congrArg (fun c => _root_.SignalPqxdh.Security.FgGapDh.embedPrim (spec := msgKeyPrfOracle.spec) (simulateQ (primElim0 P) c))
    (prepareAuthM5RecvKC_ce rfl rfl)) fun p? hp? => ?_
  simp only [v, Expr.eval, ext_refl_wk, get_cons_zero]
  cases p? with
  | none =>
    simp only [simulateQ_pure, map_pure, Expr.eval, aNone,
      ext_step_wk, ext_refl_wk, get_cons_zero, get_cons_succ]
  | some p =>
    dsimp only
    simp only [simulateQ_bind, map_bind]
    have hTag := prepareAuthM5RecvKC_idealS false S K_on opk
      (Var.zero : Var [authM5StateTy, _] _)
      (Var.zero : Var [recvQTy, m5SlotMetaTy, authM5StateTy, _] _) _
      (mem_support_simulateQ _ _ (mem_support_embedPrim _ hp?))
    rw [simulateQ_primElimL_liftPrimComp, simulateQ_primElimL_liftPrimComp]
    refine bind_congr_eq ?_ fun pre? _ => ?_
    · exact congrArg (fun c => _root_.SignalPqxdh.Security.FgGapDh.embedPrim (spec := msgKeyPrfOracle.spec) (simulateQ (primElim0 P) c))
        (evalSlotRecvSchedPreKC_ce rfl rfl rfl)
    cases pre? with
    | none =>
      simp only [simulateQ_pure, map_pure, Expr.eval, aNone,
        ext_step_wk, ext_refl_wk, get_cons_zero, get_cons_succ]
    | some pre =>
      simp only [simulateQ_bind, map_bind, ext_step_wk, ext_refl_wk, get_cons_zero, get_cons_succ]
      refine bind_congr_eq (by
        cases pre.2.2 with
        | none => rfl
        | some dk => exact congrArg (simulateQ (φMkL P)) (evalSlotTargetForgedChalKC_ce rfl rfl))
        fun fS _ => ?_
      rw [simulateQ_primElimL_liftPrimComp, simulateQ_primElimL_liftPrimComp]
      refine bind_congr_eq (congrArg (fun c => _root_.SignalPqxdh.Security.FgGapDh.embedPrim (spec := msgKeyPrfOracle.spec) (simulateQ (primElim0 P) c))
        (finishAuthM5RecvKC_ce rfl rfl)) fun fin hfin => ?_
      have hR := finishAuthM5RecvKC_idealS false S K_on _ _ _
        (mem_support_simulateQ _ _ (mem_support_embedPrim _ hfin))
      simp only [simulateQ_pure, map_pure]
      exact congrArg pure (Prod.ext rfl (by
        simp only [v, Expr.eval, ext_step_wk, ext_refl_wk,
          get_cons_zero, get_cons_succ, hR, hTag]))

/-! ## Section 3: Shared Atomic Shadow-Preservation Helpers -/

set_option linter.constructorNameAsVariable false in
private theorem slotRoArmC_idealS {ι : Type} {T : OracleSpec.{0, 0} ι} (A : AtomicIface T) (cap : ℕ)
    {Γ : List (Ty pqAtomicSig)} (xv : (PB 192).denote) (sR : m5SlotShadowStTy.denote) (rest : Env Γ)
    {p : (AuthCoreK.authRespAtomicTy.prod m5SlotShadowStTy).denote}
    (hp : p ∈ support ((slotRoArmC A cap (Γ := Γ)).eval (.cons xv (.cons sR rest)))) :
    slotIdealS p.2 = slotIdealS sR := by
  unfold slotRoArmC at hp
  simp only [Comp.eval, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hp
  rcases hp with ⟨q, hq, rfl⟩
  simp only [slotIdealS, Expr.eval, Expr.v0, Expr.v2, Env.get]
  simpa only [Expr.eval, Expr.v1, Env.get] using roM5ShadowArmC_idealS A false cap _ _ _ hq

private theorem slotRoRootArmC_idealS {ι : Type} {T : OracleSpec.{0, 0} ι} (A : AtomicIface T) (cap : ℕ)
    {Γ : List (Ty pqAtomicSig)} (xv : ((PB 32).prod (PB 32)).denote) (sR : m5SlotShadowStTy.denote)
    (rest : Env Γ) {p : (AuthCoreK.authRespAtomicTy.prod m5SlotShadowStTy).denote}
    (hp : p ∈ support ((slotRoRootArmC A cap (Γ := Γ)).eval (.cons xv (.cons sR rest)))) :
    slotIdealS p.2 = slotIdealS sR := by
  unfold slotRoRootArmC at hp
  simp only [Comp.eval] at hp
  split_ifs at hp
  · simp only [support_pure, Set.mem_singleton_iff] at hp; subst hp; rfl
  · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hp
    rcases hp with ⟨q, hq, rfl⟩
    simp only [slotIdealS, Expr.eval, Expr.v0, Expr.v1, Expr.v2, Env.get]
    simpa only [Expr.eval, Expr.v1, Env.get] using roRootM5ShadowArmC_idealS A false cap _ _ _ hq

attribute [local irreducible] slotRoArmC slotRoRootArmC slotSyncMetaC AuthM5KBase.syncM5ShadowRespC
  m5SlotSendClosedHC m5SlotSendClosedKC m5SlotRecvPrimClosedHC m5SlotRecvPrimClosedKC
  m5SlotRecvChalClosedHC m5SlotRecvChalClosedKC

private theorem slotSyncMetaC_idealS {ι : Type} {T : OracleSpec.{0, 0} ι} {I : Iface pqAtomicSig T}
    (cap : ℕ) {Γ : List (Ty pqAtomicSig)}
    (resE : Expr pqAtomicOps Γ (embedTy m5SlotResLegTy))
    (roBothE : Expr pqAtomicOps Γ AuthCoreK.roBothAvlTy) (ρ : Env Γ)
    {p : (AuthCoreK.authRespAtomicTy.prod m5SlotShadowStTy).denote}
    (hp : p ∈ support ((slotSyncMetaC (I := I) cap resE roBothE).eval ρ)) :
    slotIdealS p.2 = m5AtomicIdealS (resE.eval ρ).1.2 := by
  unfold slotSyncMetaC at hp
  simp only [Comp.eval, pure_bind, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hp
  rcases hp with ⟨⟨vA, vS⟩, hv, rfl⟩
  exact syncM5ShadowRespC_idealS cap _ _ _ hv

/-! ## Section 4: `prfCkRecv1KeyKindProgH` Elimination Refinement -/

private theorem prfCkRecvKindInitC_idealS (S : Setup) (b : QueryBudget)
    (x : (Ty.prod (PB 32) (PB 32)).denote) {p : (Ty.unit.prod m5SlotShadowStTy).denote}
    (hp : p ∈ support ((prfCkRecvKindInitC S b).eval (.cons x .nil))) :
    slotIdealS p.2 = [] := by
  unfold prfCkRecvKindInitC at hp
  simp only [Comp.eval] at hp
  have hEnv : Env.cons x Env.nil = embedEnv (.cons (projVal (.prod (B 32) (B 32)) x) .nil) := by
    simp [embedEnv, embedVal_projVal]
  rw [hEnv, mapComp_eval tlAuthPrim (prfCkRecvInitLegC S b)
    (by simp [prfCkRecvInitLegC, bindV, samplePrim, Comp.queries])] at hp
  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff,
    support_map, Set.mem_image] at hp
  rcases hp with ⟨_, ⟨_, h1, rfl⟩, rfl⟩
  simp only [prfCkRecvInitLegC, bindV, Comp.eval, mem_support_bind_iff, support_pure,
    Set.mem_singleton_iff] at h1
  rcases h1 with ⟨_, _, _, _, rfl⟩
  simp only [slotIdealS, m5ShadowIdealS, m5AtomicIdealS, m5IdealS, Expr.eval, Expr.v0, Env.get,
    embedVal_slotInit, projVal_embedVal_m5, AuthM5KBase.emptyAuthM5StateE,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.emptyAuthHybridStE,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.ahsMk]

private theorem projVal_slotArg (a : PT)
    (p : (embedTy (Ty.prod (Ty.prod (Ty.prod authM5StateTy m5SlotMetaTy) a) idealShadowTy)).denote) :
    projVal (Ty.prod (Ty.prod (Ty.prod authM5StateTy m5SlotMetaTy) a) idealShadowTy) p =
      (((projVal authM5StateTy p.1.1.1, projVal m5SlotMetaTy p.1.1.2), projVal a p.1.2),
       projVal idealShadowTy p.2) := rfl

private theorem projVal_slotArgO (a : PT)
    (p : (embedTy (.prod (.prod authM5StateTy m5SlotMetaTy) a)).denote) :
    projVal (.prod (.prod authM5StateTy m5SlotMetaTy) a) p =
      ((projVal authM5StateTy p.1.1, projVal m5SlotMetaTy p.1.2), projVal a p.2) := rfl

private theorem ckRecvArm_sendH_elim (P : Primitives) (S : Setup) (F : AuthKindFuels) (opk : Bool)
    (xv : AuthCoreK.authSendQAtomicTy.denote) (sR : m5SlotShadowStTy.denote)
    (qv : AuthCoreK.authQueryAtomicTy.denote) :
    simulateQ (primElim0 P)
      ((ckRecvArm_sendH S F opk).eval
        (.cons xv (.cons (sR, embedVal idealShadowTy (shOf P (slotIdealS sR))) (.cons qv .nil)))) =
    Prod.map id (fun s' => (s', embedVal idealShadowTy (shOf P (slotIdealS s')))) <$>
      simulateQ (primElim0 P)
        ((Comp.bind (liftM5Comp1 tlAuthPrim (m5SlotSendClosedKC S F.K_on F.K_ro opk)
            (.pair (.pair (.fst (.fst .v1)) (.snd .v1)) .v0))
          (slotSyncMetaC F.K_cap .v0 (.snd (.fst .v2))) :
          Comp pqAtomicOps pqAuthPrimIface [AuthCoreK.authSendQAtomicTy, m5SlotShadowStTy, AuthCoreK.authQueryAtomicTy]
            (.prod (authCodec S).R m5SlotShadowStTy)).eval (.cons xv (.cons sR (.cons qv .nil)))) := by
  unfold ckRecvArm_sendH
  exact shadowBindC_elim_lift (primElim0 P) P slotIdealS
    (liftM5Comp1 tlAuthPrim (m5SlotSendClosedHC S F.K_on F.K_ro opk)
      (.pair (.pair (.pair (.fst (.fst .v1)) (.snd .v1)) .v0) .v2))
    (liftM5Comp1 tlAuthPrim (m5SlotSendClosedKC S F.K_on F.K_ro opk)
      (.pair (.pair (.fst (.fst .v1)) (.snd .v1)) .v0))
    (slotSyncMetaC F.K_cap .v0 (.snd (.fst .v2)))
    (fun u : (embedTy m5SlotResLegTy).denote => m5AtomicIdealS u.1.2) xv sR (.cons qv .nil) (by
      rw [liftM5Comp1_eval tlAuthPrim tlAuthPrim_unsup, liftM5Comp1_eval tlAuthPrim tlAuthPrim_unsup]
      simp only [Expr.eval, Expr.v0, Expr.v1, Expr.v2, Env.get, simulateQ_map]
      rw [projVal_slotArg, projVal_slotArgO, projVal_embedVal]
      dsimp only
      rw [m5SlotSendClosedHC_elim P S F.K_on F.K_ro opk]
      simp only [Functor.map_map]; congr 1; funext r
      exact Prod.ext rfl (congrArg (fun x => embedVal idealShadowTy (shOf P x))
        (by change m5IdealS r.1.2 = m5IdealS (projVal authM5StateTy (embedVal authM5StateTy r.1.2)); rw [projVal_embedVal])))
    (fun u _ q hq => slotSyncMetaC_idealS F.K_cap .v0 (.snd (.fst .v2))
      (.cons u (.cons xv (.cons sR (.cons qv .nil)))) (mem_support_simulateQ (primElim0 P) _ hq))

private theorem ckRecvArm_recvH_elim (P : Primitives) (S : Setup) (F : AuthKindFuels) (opk : Bool)
    (xv : AuthCoreK.authRecvQAtomicTy.denote) (sR : m5SlotShadowStTy.denote)
    (qv : AuthCoreK.authQueryAtomicTy.denote) :
    simulateQ (primElim0 P)
      ((ckRecvArm_recvH S F opk).eval
        (.cons xv (.cons (sR, embedVal idealShadowTy (shOf P (slotIdealS sR))) (.cons qv .nil)))) =
    Prod.map id (fun s' => (s', embedVal idealShadowTy (shOf P (slotIdealS s')))) <$>
      simulateQ (primElim0 P)
        ((Comp.bind (liftM5Comp1 tlAuthPrim (m5SlotRecvPrimClosedKC S F.K_on F.K_ro opk)
            (.pair (.pair (.fst (.fst .v1)) (.snd .v1)) .v0))
          (slotSyncMetaC F.K_cap .v0 (.snd (.fst .v2))) :
          Comp pqAtomicOps pqAuthPrimIface [AuthCoreK.authRecvQAtomicTy, m5SlotShadowStTy, AuthCoreK.authQueryAtomicTy]
            (.prod (authCodec S).R m5SlotShadowStTy)).eval (.cons xv (.cons sR (.cons qv .nil)))) := by
  unfold ckRecvArm_recvH
  exact shadowBindC_elim_lift (primElim0 P) P slotIdealS
    (liftM5Comp1 tlAuthPrim (m5SlotRecvPrimClosedHC S F.K_on F.K_ro opk)
      (.pair (.pair (.pair (.fst (.fst .v1)) (.snd .v1)) .v0) .v2))
    (liftM5Comp1 tlAuthPrim (m5SlotRecvPrimClosedKC S F.K_on F.K_ro opk)
      (.pair (.pair (.fst (.fst .v1)) (.snd .v1)) .v0))
    (slotSyncMetaC F.K_cap .v0 (.snd (.fst .v2)))
    (fun u : (embedTy m5SlotResLegTy).denote => m5AtomicIdealS u.1.2) xv sR (.cons qv .nil) (by
      rw [liftM5Comp1_eval tlAuthPrim tlAuthPrim_unsup, liftM5Comp1_eval tlAuthPrim tlAuthPrim_unsup]
      simp only [Expr.eval, Expr.v0, Expr.v1, Expr.v2, Env.get, simulateQ_map]
      rw [projVal_slotArg, projVal_slotArgO, projVal_embedVal]
      dsimp only
      rw [m5SlotRecvPrimClosedHC_elim P S F.K_on F.K_ro opk]
      simp only [Functor.map_map]; congr 1; funext r
      exact Prod.ext rfl (congrArg (fun x => embedVal idealShadowTy (shOf P x))
        (by change m5IdealS r.1.2 = m5IdealS (projVal authM5StateTy (embedVal authM5StateTy r.1.2)); rw [projVal_embedVal])))
    (fun u _ q hq => slotSyncMetaC_idealS F.K_cap .v0 (.snd (.fst .v2))
      (.cons u (.cons xv (.cons sR (.cons qv .nil)))) (mem_support_simulateQ (primElim0 P) _ hq))

set_option linter.constructorNameAsVariable false in
set_option maxHeartbeats 600000 in
private theorem prfCkRecvKindHandleCH_step (P : Primitives) (S : Setup) (F : AuthKindFuels)
    (sR : m5SlotShadowStTy.denote) (t : AuthQuery S) :
    simulateQ (primElim0 P)
      ((prfCkRecvKindHandleCH S F).eval
        (.cons (sR, embedVal idealShadowTy (shOf P (slotIdealS sR))) (.cons ((authCodec S).qenc t) .nil))) =
    Prod.map id (fun s' => (s', embedVal idealShadowTy (shOf P (slotIdealS s')))) <$>
      simulateQ (primElim0 P)
        ((prfCkRecvKindHandleC S F).eval (.cons sR (.cons ((authCodec S).qenc t) .nil))) := by
  unfold prfCkRecvKindHandleCH prfCkRecvKindHandleC
  simp only [Comp.eval, Expr.eval, Expr.v0, Env.get]
  split_ifs
  · simp only [simulateQ_pure, map_pure, Prod.map, id]; rfl
  · have hD1 := dispatchAuthQ_eval_qenc (Γ := [m5SlotShadowStHTy, (authCodec S).Q])
      (.var (.succ .zero))
      (.cons (sR, embedVal idealShadowTy (shOf P (slotIdealS sR))) (.cons ((authCodec S).qenc t) .nil)) t rfl
      (AuthShadowWrapH.shadowArmC (slotBaseArmPrimC (fun mst u => m5InitPrin1KeyB false F.K_on mst u)))
      (AuthShadowWrapH.shadowArmC (slotBaseArmPrimC (fun mst u => m5CorruptB false F.K_on mst u)))
      (AuthShadowWrapH.shadowArmC (slotBaseArmPrimC (fun mst x => m5GenSpkB false F.K_on mst x)))
      (AuthShadowWrapH.shadowArmC (slotBaseArmPrimC (fun mst x => m5GenOpkB false F.K_on mst x)))
      (ckRecvArm_sendH S F true) (ckRecvArm_sendH S F false)
      (ckRecvArm_recvH S F true) (ckRecvArm_recvH S F false)
      (AuthShadowWrapH.shadowArmC (slotRoArmC aiAuthPrim F.K_cap))
      (AuthShadowWrapH.shadowArmC (slotRoRootArmC aiAuthPrim F.K_cap))
      (AuthShadowWrapH.shadowArmC (.ret (.pair AuthCoreK.aNoneAtomicE .v1)))
      (AuthShadowWrapH.shadowArmC (slotBaseArmPrimC (fun mst sk => m5RegisterB false mst sk)))
    have hD2 := dispatchAuthQ_eval_qenc (Γ := [m5SlotShadowStTy, (authCodec S).Q])
      (.var (.succ .zero)) (.cons sR (.cons ((authCodec S).qenc t) .nil)) t rfl
      (slotBaseArmPrimC (fun mst u => m5InitPrin1KeyB false F.K_on mst u))
      (slotBaseArmPrimC (fun mst u => m5CorruptB false F.K_on mst u))
      (slotBaseArmPrimC (fun mst x => m5GenSpkB false F.K_on mst x))
      (slotBaseArmPrimC (fun mst x => m5GenOpkB false F.K_on mst x))
      (.bind (liftM5Comp1 tlAuthPrim (m5SlotSendClosedKC S F.K_on F.K_ro true)
          (.pair (.pair (.fst (.fst .v1)) (.snd .v1)) .v0))
        (slotSyncMetaC F.K_cap .v0 (.snd (.fst .v2))))
      (.bind (liftM5Comp1 tlAuthPrim (m5SlotSendClosedKC S F.K_on F.K_ro false)
          (.pair (.pair (.fst (.fst .v1)) (.snd .v1)) .v0))
        (slotSyncMetaC F.K_cap .v0 (.snd (.fst .v2))))
      (.bind (liftM5Comp1 tlAuthPrim (m5SlotRecvPrimClosedKC S F.K_on F.K_ro true)
          (.pair (.pair (.fst (.fst .v1)) (.snd .v1)) .v0))
        (slotSyncMetaC F.K_cap .v0 (.snd (.fst .v2))))
      (.bind (liftM5Comp1 tlAuthPrim (m5SlotRecvPrimClosedKC S F.K_on F.K_ro false)
          (.pair (.pair (.fst (.fst .v1)) (.snd .v1)) .v0))
        (slotSyncMetaC F.K_cap .v0 (.snd (.fst .v2))))
      (slotRoArmC aiAuthPrim F.K_cap) (slotRoRootArmC aiAuthPrim F.K_cap)
      (.ret (.pair AuthCoreK.aNoneAtomicE .v1))
      (slotBaseArmPrimC (fun mst sk => m5RegisterB false mst sk))
    erw [hD1, hD2]
    have hBaseArm : ∀ {arg : PT}
        (step : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
          Var Γ₁ authM5StateTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSM5),
        (∀ (mst : authM5StateTy.denote) (xv : arg.denote) (r : RSM5.denote),
          r ∈ support ((step (Δ := [arg, authM5StateTy, .prod authM5StateTy arg])
            (.zero : Var [authM5StateTy, .prod authM5StateTy arg] _)
            (.zero : Var [arg, authM5StateTy, .prod authM5StateTy arg] _)).eval
              (.cons xv (.cons mst (.cons (mst, xv) .nil)))) →
          m5IdealS r.2 = m5IdealS mst) →
        ∀ (xv : (embedTy arg).denote),
          simulateQ (primElim0 P)
            ((AuthShadowWrapH.shadowArmC (sh := shA) (slotBaseArmPrimC step)).eval
              (.cons xv (.cons (sR, embedVal idealShadowTy (shOf P (slotIdealS sR)))
                (.cons ((authCodec S).qenc t) .nil)))) =
          Prod.map id (fun s' => (s', embedVal idealShadowTy (shOf P (slotIdealS s')))) <$>
            simulateQ (primElim0 P)
              ((slotBaseArmPrimC step).eval (.cons xv (.cons sR (.cons ((authCodec S).qenc t) .nil)))) := by
      intro arg step hPres xv
      refine shadowArmC_elim_lift (primElim0 P) P slotIdealS _ xv sR _ fun p hp => ?_
      have hp' := mem_support_simulateQ _ _ hp
      unfold slotBaseArmPrimC at hp'
      simp only [Comp.eval, liftM5Comp1_eval tlAuthPrim tlAuthPrim_unsup, mem_support_bind_iff,
        support_pure, Set.mem_singleton_iff, support_map, Set.mem_image] at hp'
      rcases hp' with ⟨_, ⟨r, hr, rfl⟩, rfl⟩
      simp only [letV, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
        Comp.eval, pure_bind] at hr
      have hEq := hPres (projVal authM5StateTy sR.1.1) (projVal arg xv) r hr
      simpa only [slotIdealS, m5ShadowIdealS, m5AtomicIdealS, embedVal_rsm5_snd,
        projVal_embedVal_m5, Expr.eval, Expr.v0, Env.get] using hEq
    cases t with
    | initPrin u => exact hBaseArm _ (fun _ _ _ h => m5InitPrin1KeyB_idealS false F.K_on _ _ _ h) _
    | corruptIK u => exact hBaseArm _ (fun _ _ _ h => m5CorruptB_idealS false F.K_on _ _ _ h) _
    | genSPK u j => exact hBaseArm _ (fun _ _ _ h => m5GenSpkB_idealS false F.K_on _ _ _ h) _
    | genOPK u j o => exact hBaseArm _ (fun _ _ _ h => m5GenOpkB_idealS false F.K_on _ _ _ h) _
    | registerKey sk => exact hBaseArm _ (fun _ _ _ h => m5RegisterB_idealS false _ _ _ h) _
    | revealDhSecrets =>
      refine shadowArmC_elim_lift (primElim0 P) P slotIdealS _ _ sR _ fun p hp => ?_
      have hp' := mem_support_simulateQ _ _ hp
      simp only [Comp.eval, support_pure, Set.mem_singleton_iff] at hp'
      subst hp'; rfl
    | roQuery sec =>
      exact shadowArmC_elim_lift (primElim0 P) P slotIdealS (slotRoArmC aiAuthPrim F.K_cap) sec sR
        (.cons ((authCodec S).qenc (.roQuery sec)) .nil) fun _ hp =>
          slotRoArmC_idealS aiAuthPrim F.K_cap sec sR _ (mem_support_simulateQ _ _ hp)
    | roRootQuery rk dh =>
      exact shadowArmC_elim_lift (primElim0 P) P slotIdealS (slotRoRootArmC aiAuthPrim F.K_cap) (rk, dh) sR
        (.cons ((authCodec S).qenc (.roRootQuery rk dh)) .nil) fun _ hp =>
          slotRoRootArmC_idealS aiAuthPrim F.K_cap (rk, dh) sR _ (mem_support_simulateQ _ _ hp)
    | sendOPK u i bu m0 m1 => exact ckRecvArm_sendH_elim P S F true _ sR _
    | sendNoOPK u i bu m0 m1 => exact ckRecvArm_sendH_elim P S F false _ sR _
    | recvOPK k j o msg => exact ckRecvArm_recvH_elim P S F true _ sR _
    | recvNoOPK k j l msg => exact ckRecvArm_recvH_elim P S F false _ sR _

theorem prfCkRecv1KeyKindProgH_forgetSim (P : Primitives) (S : Setup) (b : QueryBudget)
    (x : (Ty.prod (PB 32) (PB 32)).denote) :
    ForgetSimUnderPhi (primElim0 P) (prfCkRecv1KeyKindProgH S b) (prfCkRecv1KeyKindProg S b)
      Prod.fst (m := 0) (fun _ _ => False) (fun _ => 0) x
      (fun _ s => s.2 = embedVal idealShadowTy (shOf P (slotIdealS s.1))) where
  hInit := by
    have hLift := shadowInitC_elim_lift (primElim0 P) P slotIdealS
      (prfCkRecvKindInitC S b) (.cons x .nil)
      (fun _ hp => prfCkRecvKindInitC_idealS S b x (mem_support_simulateQ _ _ hp))
    dsimp only [prfCkRecv1KeyKindProgH, prfCkRecv1KeyKindProg, prfCkRecvKindInitCH]
    refine ⟨?_, ?_⟩
    · rw [simulateQ_map, hLift, Functor.map_map]; simp [Prod.map]
    · intro p hp
      rw [hLift, support_map] at hp
      rcases hp with ⟨q, _, rfl⟩; rfl
  hHandle := by
    intro _ ⟨sR, sh⟩ t _ _ hInv
    dsimp only at hInv; subst hInv
    have hStep := prfCkRecvKindHandleCH_step P S (AuthKindFuels.ofBudget S b) sR t
    dsimp only [prfCkRecv1KeyKindProgH, prfCkRecv1KeyKindProg]
    refine ⟨?_, ?_⟩
    · rw [simulateQ_map, hStep, Functor.map_map]; simp [Prod.map]
    · intro p hp
      rw [hStep, support_map] at hp
      rcases hp with ⟨q, _, rfl⟩; rfl
  hFinish := by
    intro _ ⟨sR, sh⟩ bv _ _
    exact shadowFstC_elim_lift (primElim0 P) prfCkRecvKindFinishC sR sh (.cons bv .nil)

theorem prfCkRecv1KeyKindProgH_elim (P : Primitives) (S : Setup) (b : QueryBudget)
    (A : Unit → OracleComp (unifSpec + authSpec S) Bool) (a c : Bytes) :
    simulateQ (primElim0 P) ((prfCkRecv1KeyKindProgH S b).eval A (a, c)) =
      simulateQ (primElim0 P) ((prfCkRecv1KeyKindProg S b).eval A (a, c)) :=
  (prfCkRecv1KeyKindProgH_forgetSim P S b (a, c)).eval_eq (primElim0 P) A (fun _ j => j.elim0)

/-! ## Section 5: `prfMkRecv1KeyKindProgH` Elimination Refinement -/

private theorem prfMkRecvKindInitC_idealS (S : Setup) (b : QueryBudget)
    {p : (Ty.unit.prod m5SlotShadowStTy).denote}
    (hp : p ∈ support ((prfMkRecvKindInitC S b).eval (.cons () .nil))) :
    slotIdealS p.2 = [] := by
  unfold prfMkRecvKindInitC at hp
  simp only [Comp.eval] at hp
  have hM := mapComp_tlPrfMk_eval (prfMkRecvInitLegC S b)
    (by simp [prfMkRecvInitLegC, bindV, sampleChal, Comp.queries]) (.cons () .nil)
  erw [hM] at hp
  rw [mem_support_bind_iff] at hp
  rcases hp with ⟨x, hx, hp⟩
  erw [support_map, Set.mem_image] at hx
  rcases hx with ⟨y, h1, rfl⟩
  simp only [support_pure, Set.mem_singleton_iff] at hp
  subst hp
  change y ∈ support ((prfMkRecvInitLegC S b).eval (.cons () .nil)) at h1
  simp only [prfMkRecvInitLegC, bindV, Comp.eval, mem_support_bind_iff, support_pure,
    Set.mem_singleton_iff] at h1
  rcases h1 with ⟨_, _, _, _, rfl⟩
  simp only [slotIdealS, m5ShadowIdealS, m5AtomicIdealS, m5IdealS, Expr.eval, Expr.v0, Env.get,
    embedVal_slotInit, projVal_embedVal_m5, AuthM5KBase.emptyAuthM5StateE,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.emptyAuthHybridStE,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.ahsMk]

private theorem embedPrim_map_loc {ι : Type} {spec : OracleSpec.{0, 0} ι} {α β : Type}
    (f : α → β) (m : OracleComp _root_.SignalPqxdh.PrimBaseSpec α) :
    _root_.SignalPqxdh.Security.FgGapDh.embedPrim (spec := spec) (f <$> m) =
      f <$> _root_.SignalPqxdh.Security.FgGapDh.embedPrim (spec := spec) m := by
  induction m using OracleComp.inductionOn with
  | pure a => simp [_root_.SignalPqxdh.Security.FgGapDh.embedPrim]
  | query_bind q k ih =>
    simp only [map_bind, _root_.SignalPqxdh.Security.FgGapDh.embedPrim, OracleComp.construct_query_bind]
    exact congrArg (_ >>= ·) (funext ih)

private theorem mkRecvArm_sendH_elim (P : Primitives) (S : Setup) (F : AuthKindFuels) (opk : Bool)
    (xv : AuthCoreK.authSendQAtomicTy.denote) (sR : m5SlotShadowStTy.denote)
    (qv : AuthCoreK.authQueryAtomicTy.denote) :
    simulateQ (φMk P)
      ((mkRecvArm_sendH S F opk).eval
        (.cons xv (.cons (sR, embedVal idealShadowTy (shOf P (slotIdealS sR))) (.cons qv .nil)))) =
    Prod.map id (fun s' => (s', embedVal idealShadowTy (shOf P (slotIdealS s')))) <$>
      simulateQ (φMk P)
        ((Comp.bind (liftM5PrimChal1 tlPrfMk (m5SlotSendClosedKC S F.K_on F.K_ro opk)
            (.pair (.pair (.fst (.fst .v1)) (.snd .v1)) .v0))
          (slotSyncMetaC F.K_cap .v0 (.snd (.fst .v2))) :
          Comp pqAtomicOps pqPrfMkIface [AuthCoreK.authSendQAtomicTy, m5SlotShadowStTy, AuthCoreK.authQueryAtomicTy]
            (.prod (authCodec S).R m5SlotShadowStTy)).eval (.cons xv (.cons sR (.cons qv .nil)))) := by
  unfold mkRecvArm_sendH
  exact shadowBindC_elim_lift (φMk P) P slotIdealS
    (liftM5PrimChal1 tlPrfMk (m5SlotSendClosedHC S F.K_on F.K_ro opk)
      (.pair (.pair (.pair (.fst (.fst .v1)) (.snd .v1)) .v0) .v2))
    (liftM5PrimChal1 tlPrfMk (m5SlotSendClosedKC S F.K_on F.K_ro opk)
      (.pair (.pair (.fst (.fst .v1)) (.snd .v1)) .v0))
    (slotSyncMetaC F.K_cap .v0 (.snd (.fst .v2)))
    (fun u : (embedTy m5SlotResLegTy).denote => m5AtomicIdealS u.1.2) xv sR (.cons qv .nil) (by
      erw [liftM5PrimChal1_tlPrfMk_eval, liftM5PrimChal1_tlPrfMk_eval]
      simp only [Expr.eval, Expr.v0, Expr.v1, Expr.v2, Env.get,
        simulateQ_map, simulateQ_primElimL_embedPrim]
      rw [projVal_slotArg, projVal_slotArgO, projVal_embedVal]
      dsimp only
      rw [m5SlotSendClosedHC_elim P S F.K_on F.K_ro opk, embedPrim_map_loc]
      simp only [Functor.map_map]
      congr 1; funext r
      exact Prod.ext rfl (congrArg (fun x => embedVal idealShadowTy (shOf P x))
        (by change m5IdealS r.1.2 = m5IdealS (projVal authM5StateTy (embedVal authM5StateTy r.1.2)); rw [projVal_embedVal])))
    (fun u _ q hq => slotSyncMetaC_idealS F.K_cap .v0 (.snd (.fst .v2))
      (.cons u (.cons xv (.cons sR (.cons qv .nil)))) (mem_support_simulateQ (φMk P) _ hq))

private theorem mkRecvArm_recvH_elim (P : Primitives) (S : Setup) (F : AuthKindFuels) (opk : Bool)
    (xv : AuthCoreK.authRecvQAtomicTy.denote) (sR : m5SlotShadowStTy.denote)
    (qv : AuthCoreK.authQueryAtomicTy.denote) :
    simulateQ (φMk P)
      ((mkRecvArm_recvH S F opk).eval
        (.cons xv (.cons (sR, embedVal idealShadowTy (shOf P (slotIdealS sR))) (.cons qv .nil)))) =
    Prod.map id (fun s' => (s', embedVal idealShadowTy (shOf P (slotIdealS s')))) <$>
      simulateQ (φMk P)
        ((Comp.bind (liftM5Comp1 tlPrfMk (m5SlotRecvChalClosedKC S F.K_on F.K_ro opk)
            (.pair (.pair (.fst (.fst .v1)) (.snd .v1)) .v0))
          (slotSyncMetaC F.K_cap .v0 (.snd (.fst .v2))) :
          Comp pqAtomicOps pqPrfMkIface [AuthCoreK.authRecvQAtomicTy, m5SlotShadowStTy, AuthCoreK.authQueryAtomicTy]
            (.prod (authCodec S).R m5SlotShadowStTy)).eval (.cons xv (.cons sR (.cons qv .nil)))) := by
  unfold mkRecvArm_recvH
  exact shadowBindC_elim_lift (φMk P) P slotIdealS
    (liftM5Comp1 tlPrfMk (m5SlotRecvChalClosedHC S F.K_on F.K_ro opk)
      (.pair (.pair (.pair (.fst (.fst .v1)) (.snd .v1)) .v0) .v2))
    (liftM5Comp1 tlPrfMk (m5SlotRecvChalClosedKC S F.K_on F.K_ro opk)
      (.pair (.pair (.fst (.fst .v1)) (.snd .v1)) .v0))
    (slotSyncMetaC F.K_cap .v0 (.snd (.fst .v2)))
    (fun u : (embedTy m5SlotResLegTy).denote => m5AtomicIdealS u.1.2) xv sR (.cons qv .nil) (by
      erw [liftM5Comp1_eval tlPrfMk tlPrfMk_unsup, liftM5Comp1_eval tlPrfMk tlPrfMk_unsup]
      erw [simulateQ_map, simulateQ_map]
      simp only [Expr.eval, Expr.v0, Expr.v1, Expr.v2, Env.get]
      rw [projVal_slotArg, projVal_slotArgO, projVal_embedVal]
      dsimp only
      change embedVal _ <$> simulateQ (φMkL P) _ = _
      rw [m5SlotRecvChalClosedHC_elim P S F.K_on F.K_ro opk]
      simp only [Functor.map_map]; congr 1; funext r
      exact Prod.ext rfl (congrArg (fun x => embedVal idealShadowTy (shOf P x))
        (by change m5IdealS r.1.2 = m5IdealS (projVal authM5StateTy (embedVal authM5StateTy r.1.2)); rw [projVal_embedVal])))
    (fun u _ q hq => slotSyncMetaC_idealS F.K_cap .v0 (.snd (.fst .v2))
      (.cons u (.cons xv (.cons sR (.cons qv .nil)))) (mem_support_simulateQ (φMk P) _ hq))

set_option linter.constructorNameAsVariable false in
set_option maxHeartbeats 600000 in
private theorem prfMkRecvKindHandleCH_step (P : Primitives) (S : Setup) (F : AuthKindFuels)
    (sR : m5SlotShadowStTy.denote) (t : AuthQuery S) :
    simulateQ (φMk P)
      ((prfMkRecvKindHandleCH S F).eval
        (.cons (sR, embedVal idealShadowTy (shOf P (slotIdealS sR))) (.cons ((authCodec S).qenc t) .nil))) =
    Prod.map id (fun s' => (s', embedVal idealShadowTy (shOf P (slotIdealS s')))) <$>
      simulateQ (φMk P)
        ((prfMkRecvKindHandleC S F).eval (.cons sR (.cons ((authCodec S).qenc t) .nil))) := by
  unfold prfMkRecvKindHandleCH prfMkRecvKindHandleC
  simp only [Comp.eval, Expr.eval, Expr.v0, Env.get]
  split_ifs
  · simp only [simulateQ_pure, map_pure, Prod.map, id]; rfl
  · have hD1 := dispatchAuthQ_eval_qenc (Γ := [m5SlotShadowStHTy, (authCodec S).Q])
      (.var (.succ .zero))
      (.cons (sR, embedVal idealShadowTy (shOf P (slotIdealS sR))) (.cons ((authCodec S).qenc t) .nil)) t rfl
      (AuthShadowWrapH.shadowArmC (slotBaseArmChalC (fun mst u => m5InitPrin1KeyB false F.K_on mst u)))
      (AuthShadowWrapH.shadowArmC (slotBaseArmChalC (fun mst u => m5CorruptB false F.K_on mst u)))
      (AuthShadowWrapH.shadowArmC (slotBaseArmChalC (fun mst x => m5GenSpkB false F.K_on mst x)))
      (AuthShadowWrapH.shadowArmC (slotBaseArmChalC (fun mst x => m5GenOpkB false F.K_on mst x)))
      (mkRecvArm_sendH S F true) (mkRecvArm_sendH S F false)
      (mkRecvArm_recvH S F true) (mkRecvArm_recvH S F false)
      (AuthShadowWrapH.shadowArmC (slotRoArmC aiPrfMk F.K_cap))
      (AuthShadowWrapH.shadowArmC (slotRoRootArmC aiPrfMk F.K_cap))
      (AuthShadowWrapH.shadowArmC (.ret (.pair AuthCoreK.aNoneAtomicE .v1)))
      (AuthShadowWrapH.shadowArmC (slotBaseArmChalC (fun mst sk => m5RegisterB false mst sk)))
    have hD2 := dispatchAuthQ_eval_qenc (Γ := [m5SlotShadowStTy, (authCodec S).Q])
      (.var (.succ .zero)) (.cons sR (.cons ((authCodec S).qenc t) .nil)) t rfl
      (slotBaseArmChalC (fun mst u => m5InitPrin1KeyB false F.K_on mst u))
      (slotBaseArmChalC (fun mst u => m5CorruptB false F.K_on mst u))
      (slotBaseArmChalC (fun mst x => m5GenSpkB false F.K_on mst x))
      (slotBaseArmChalC (fun mst x => m5GenOpkB false F.K_on mst x))
      (.bind (liftM5PrimChal1 tlPrfMk (m5SlotSendClosedKC S F.K_on F.K_ro true)
          (.pair (.pair (.fst (.fst .v1)) (.snd .v1)) .v0))
        (slotSyncMetaC F.K_cap .v0 (.snd (.fst .v2))))
      (.bind (liftM5PrimChal1 tlPrfMk (m5SlotSendClosedKC S F.K_on F.K_ro false)
          (.pair (.pair (.fst (.fst .v1)) (.snd .v1)) .v0))
        (slotSyncMetaC F.K_cap .v0 (.snd (.fst .v2))))
      (.bind (liftM5Comp1 tlPrfMk (m5SlotRecvChalClosedKC S F.K_on F.K_ro true)
          (.pair (.pair (.fst (.fst .v1)) (.snd .v1)) .v0))
        (slotSyncMetaC F.K_cap .v0 (.snd (.fst .v2))))
      (.bind (liftM5Comp1 tlPrfMk (m5SlotRecvChalClosedKC S F.K_on F.K_ro false)
          (.pair (.pair (.fst (.fst .v1)) (.snd .v1)) .v0))
        (slotSyncMetaC F.K_cap .v0 (.snd (.fst .v2))))
      (slotRoArmC aiPrfMk F.K_cap) (slotRoRootArmC aiPrfMk F.K_cap)
      (.ret (.pair AuthCoreK.aNoneAtomicE .v1))
      (slotBaseArmChalC (fun mst sk => m5RegisterB false mst sk))
    erw [hD1, hD2]
    have hBaseArm : ∀ {arg : PT}
        (step : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
          Var Γ₁ authM5StateTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSM5),
        (∀ (mst : authM5StateTy.denote) (xv : arg.denote) (r : RSM5.denote),
          r ∈ support ((step (Δ := [arg, authM5StateTy, .prod authM5StateTy arg])
            (.zero : Var [authM5StateTy, .prod authM5StateTy arg] _)
            (.zero : Var [arg, authM5StateTy, .prod authM5StateTy arg] _)).eval
              (.cons xv (.cons mst (.cons (mst, xv) .nil)))) →
          m5IdealS r.2 = m5IdealS mst) →
        ∀ (xv : (embedTy arg).denote),
          simulateQ (φMk P)
            ((AuthShadowWrapH.shadowArmC (sh := shA) (slotBaseArmChalC step)).eval
              (.cons xv (.cons (sR, embedVal idealShadowTy (shOf P (slotIdealS sR)))
                (.cons ((authCodec S).qenc t) .nil)))) =
          Prod.map id (fun s' => (s', embedVal idealShadowTy (shOf P (slotIdealS s')))) <$>
            simulateQ (φMk P)
              ((slotBaseArmChalC step).eval (.cons xv (.cons sR (.cons ((authCodec S).qenc t) .nil)))) := by
      intro arg step hPres xv
      refine shadowArmC_elim_lift (φMk P) P slotIdealS _ xv sR _ fun p hp => ?_
      unfold slotBaseArmChalC at hp
      simp only [Comp.eval, simulateQ_bind, simulateQ_pure, mem_support_bind_iff,
        support_pure, Set.mem_singleton_iff] at hp
      rcases hp with ⟨w, hw, rfl⟩
      have hL := liftM5PrimChal1_tlPrfMk_eval
        (letV (.fst (.var .zero)) fun mst => letV (.snd (.var (.succ .zero))) fun x => step mst x)
        (.pair (.fst (.fst .v1)) .v0) (.cons xv (.cons sR (.cons ((authCodec S).qenc t) .nil)))
      erw [hL] at hw
      rw [simulateQ_map, simulateQ_primElimL_embedPrim, support_map, Set.mem_image] at hw
      rcases hw with ⟨r, hr, rfl⟩
      have hr1 := mem_support_simulateQ _ _ (mem_support_embedPrim _ hr)
      simp only [letV, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
        Comp.eval, pure_bind] at hr1
      have hEq := hPres (projVal authM5StateTy sR.1.1) (projVal arg xv) r hr1
      simpa only [slotIdealS, m5ShadowIdealS, m5AtomicIdealS, embedVal_rsm5_snd,
        projVal_embedVal_m5, Expr.eval, Expr.v0, Env.get] using hEq
    cases t with
    | initPrin u => exact hBaseArm _ (fun _ _ _ h => m5InitPrin1KeyB_idealS false F.K_on _ _ _ h) _
    | corruptIK u => exact hBaseArm _ (fun _ _ _ h => m5CorruptB_idealS false F.K_on _ _ _ h) _
    | genSPK u j => exact hBaseArm _ (fun _ _ _ h => m5GenSpkB_idealS false F.K_on _ _ _ h) _
    | genOPK u j o => exact hBaseArm _ (fun _ _ _ h => m5GenOpkB_idealS false F.K_on _ _ _ h) _
    | registerKey sk => exact hBaseArm _ (fun _ _ _ h => m5RegisterB_idealS false _ _ _ h) _
    | revealDhSecrets =>
      refine shadowArmC_elim_lift (φMk P) P slotIdealS _ _ sR _ fun p hp => ?_
      have hp' := mem_support_simulateQ _ _ hp
      simp only [Comp.eval, support_pure, Set.mem_singleton_iff] at hp'
      subst hp'; rfl
    | roQuery sec =>
      exact shadowArmC_elim_lift (φMk P) P slotIdealS (slotRoArmC aiPrfMk F.K_cap) sec sR
        (.cons ((authCodec S).qenc (.roQuery sec)) .nil) fun _ hp =>
          slotRoArmC_idealS aiPrfMk F.K_cap sec sR _ (mem_support_simulateQ _ _ hp)
    | roRootQuery rk dh =>
      exact shadowArmC_elim_lift (φMk P) P slotIdealS (slotRoRootArmC aiPrfMk F.K_cap) (rk, dh) sR
        (.cons ((authCodec S).qenc (.roRootQuery rk dh)) .nil) fun _ hp =>
          slotRoRootArmC_idealS aiPrfMk F.K_cap (rk, dh) sR _ (mem_support_simulateQ _ _ hp)
    | sendOPK u i bu m0 m1 => exact mkRecvArm_sendH_elim P S F true _ sR _
    | sendNoOPK u i bu m0 m1 => exact mkRecvArm_sendH_elim P S F false _ sR _
    | recvOPK k j o msg => exact mkRecvArm_recvH_elim P S F true _ sR _
    | recvNoOPK k j l msg => exact mkRecvArm_recvH_elim P S F false _ sR _

private theorem prfMkRecv1KeyKindProgH_forgetSim_aux (P : Primitives) (S : Setup) (b : QueryBudget) :
    ForgetSimUnderPhi (φMk P) (prfMkRecv1KeyKindProgH S b)
      (prfMkRecv1KeyKindProg S b) Prod.fst (m := 0) (fun _ _ => False) (fun _ => 0) ()
      (fun _ s => s.2 = embedVal idealShadowTy (shOf P (slotIdealS s.1))) where
  hInit := by
    have hLift := shadowInitC_elim_lift (φMk P) P slotIdealS
      (prfMkRecvKindInitC S b) (.cons () .nil)
      (fun _ hp => prfMkRecvKindInitC_idealS S b (mem_support_simulateQ _ _ hp))
    dsimp only [prfMkRecv1KeyKindProgH, prfMkRecv1KeyKindProg, prfMkRecvKindInitCH]
    refine ⟨?_, ?_⟩
    · rw [simulateQ_map, hLift, Functor.map_map]; simp [Prod.map]
    · intro p hp
      rw [hLift, support_map] at hp
      rcases hp with ⟨q, _, rfl⟩; rfl
  hHandle := by
    intro _ ⟨sR, sh⟩ t _ _ hInv
    dsimp only at hInv; subst hInv
    have hStep := prfMkRecvKindHandleCH_step P S (AuthKindFuels.ofBudget S b) sR t
    dsimp only [prfMkRecv1KeyKindProgH, prfMkRecv1KeyKindProg]
    refine ⟨?_, ?_⟩
    · rw [simulateQ_map, hStep, Functor.map_map]; simp [Prod.map]
    · intro p hp
      rw [hStep, support_map] at hp
      rcases hp with ⟨q, _, rfl⟩; rfl
  hFinish := by
    intro _ ⟨sR, sh⟩ bv _ _
    exact shadowFstC_elim_lift (φMk P) prfMkRecvKindFinishC sR sh (.cons bv .nil)

theorem prfMkRecv1KeyKindProgH_forgetSim (P : Primitives) (S : Setup) (b : QueryBudget) :
    ForgetSimUnderPhi (primElimL prfMsgKeysSpec P) (prfMkRecv1KeyKindProgH S b)
      (prfMkRecv1KeyKindProg S b) Prod.fst (m := 0) (fun _ _ => False) (fun _ => 0) ()
      (fun _ s => s.2 = embedVal idealShadowTy (shOf P (slotIdealS s.1))) :=
  prfMkRecv1KeyKindProgH_forgetSim_aux P S b

theorem prfMkRecv1KeyKindProgH_elim (P : Primitives) (S : Setup) (b : QueryBudget)
    (A : Unit → OracleComp (unifSpec + authSpec S) Bool) :
    simulateQ (primElimL prfMsgKeysSpec P) ((prfMkRecv1KeyKindProgH S b).eval A ()) =
      simulateQ (primElimL prfMsgKeysSpec P) ((prfMkRecv1KeyKindProg S b).eval A ()) :=
  (prfMkRecv1KeyKindProgH_forgetSim P S b).eval_eq (primElimL prfMsgKeysSpec P) A (fun _ j => j.elim0)

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlotHRefine
