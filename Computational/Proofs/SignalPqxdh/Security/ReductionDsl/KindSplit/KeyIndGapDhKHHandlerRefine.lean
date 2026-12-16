/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKHNoFgLegsLift -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKHRoFrame -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKSimBase -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKSimBase -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDhEvalEq

/-!
# Handler-Level Refinement of the Hoisted One-Key Gap-DH Kind Handler (E8 lane A1)

Under `primElimL sigAndDdhSpec P`, the hoisted handler `gdh1KeyKindHandleCH` run on a
`liftKG`-lifted kind state equals `gdh1KeyKindHandleC` followed by `liftKG` on the output state.
`liftKG` applies `liftSt P` to the base of the embedded simulator state and leaves everything else
alone. The non-session legs are shared verbatim (`KeyIndGapDhKHNoFgLegsLift`), the session legs use
`KeyIndGapDhKHSessLegRefine`, and the shared RO arm uses the frame lemma of `KeyIndGapDhKHRoFrame`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKHHandlerRefine

open OracleSpec OracleComp
open _root_.SignalPqxdh (Bytes Primitives CryptoWellFormedPrimitivesδ gapDhOracleSpec Setup
  QueryBudget KeyIndQuery sigAndDdhSpec)
open _root_.ReductionDsl (Ty Var Expr Comp Env pqAtomicSig pqAtomicOps pqKeyIndCodec PB)
open _root_.SignalPqxdh.LegacyCosted (pqSig pqxdhOps pqPrimIface pqGapDhIface B sidT)
open Computational.Proofs.SignalPqxdh.AtomicLift (
  embedTy embedVal projVal embedEnv mapExpr mapComp embedVal_projVal projVal_embedVal mapComp_eval
  tlSigDdhKeyInd tlGapDhKeyInd keyIndUnsupportedPrimW finSidToNatExpr)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (aop)
open Computational.Proofs.ReductionDsl.StepSim (mem_support_simulateQ)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd (
  PT Ext v letV bindV caseOptV keyIndStateTy keyIndRespTy simTy paramsTy params2Ty gdhState2Ty
  initQTy accQTy wrapBase2 wrapSim2 corruptB testB revealB revealSpkB registerGdhB gPrim
  entryMatchesC sBytes32 sDrKey96 qX25519 qX25519Base qPow8 qIsCanonical qSigVerify qKemEncaps
  qKemDecaps sRandom64 qKemKeyGen qSigSign isGameSpkHC isGameOpkHC findHonestC honestPeerC checkProvC koskBundleOkPowsC koskSenderOkPowsC lookupSpkSkC
  chooseInitRandC chooseRespRandC resolveSigPkC partnerC isGameSpkC isGameOpkC mkSecretPosC
  computePosC computeOptPosInitC finishAcceptGdhC findMV anyMV encEC encKEM takeKB lenB
  peMk peUpd sbMk sbUpd oeMk oeUpd seMk seUpd reMk reUpd stUpd smUpd smMk stMk stPrin stSpks stOpks eMap rs
  paU paV paUp paPrinFlag paPrinIdx paSpkIdx paOpkMode paOpkIdx pa2Mk litB smBase smPows
  bundleP8C checkProvHC chooseInitRandHC findHonestHC honestPeerHC koskBundleOkPowsHC
  lookupSpkSkHC resolveSigPkHC finishAcceptGdhHC koskSenderOkPowsHC chooseRespRandHC partnerHC)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyIndGapDh (gPrim_eval embedPrim_pure')
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh (gdh1KeyStateTy liftGdhComp
  liftGdhComp_eval liftGdhToSign_pure)
open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs (gdh1KeyActiveStateTy
  initPrin1KeyActiveGdhB genSpk1KeyActiveGdhB genSpkGdhActiveB genOpkActiveGdhB optNatMatchesE)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs (
  gdh1KeyActiveKindStateTy liftSigDdhNoFgArm liftSigDdhSessArm gdhKindRoArm gdh1KeyKindHandleC
  gdhKindInitPrinLeg gdhKindGenSpkLeg gdhKindGenOpkLeg gdhWrapDelegNoFgLeg
  gdhKindInitiateSessLeg gdhKindAcceptOpkSessLeg gdhKindAcceptNoOpkSessLeg)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH (
  gdh1KeyKindHandleCH genSpkGdhActiveBH genSpk1KeyActiveGdhBH gdhKindGenSpkLegH
  gdhKindInitiateSessLegH gdhKindAcceptOpkSessLegH gdhKindAcceptNoOpkSessLegH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK (
  atomicRNoneE finPairToNatE finTripleToNatE initPayToNatE accPayToNatE dispatchKeyIndQ)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKSimBase (
  dispatchKeyIndQ_eval runAt2_eval runAt3_eval runAt4_eval)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK (
  KeyIndKFuels keyIndKFuelsOfBudget fgSessCtrTy fgShadowAtomicTy simShadowAtomicTy gdhLift1Key
  roParsedShadowAtomicC fgPatchShadowC initiateGdh2ShadowB initiateGdhActiveShadowInnerB
  acceptOpkGdh2ShadowB acceptOpkGdhCoreShadowB acceptNoOpkGdhShadowB)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKH (
  initiateGdhActiveShadowInnerBH initiateGdh2ShadowBH acceptOpkGdh2ShadowBH acceptOpkGdhCoreShadowBH
  acceptNoOpkGdhShadowBH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKSimBase (
  liftGdhComp_unsupported_keyInd entryMatchesC_unsupported_zero)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndPrimElim (primElimL)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndHoistRefine (liftSt
  qPow8_eval_elim v_eval_cons' v_zero_eval')
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKHRefine (liftSm
  simulateQ_primElimL_embedPrim)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKHLegRefine (
  CoinDropRel BaseKeysInv)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKHSessLegRefine (
  liftAS liftAR sessOutTy simulateQ_primElimL_liftGdhToSign liftGdhToSign_support_mem
  gdhKindInitiateSessLeg_ref gdhKindAcceptOpkSessLeg_ref gdhKindAcceptNoOpkSessLeg_ref)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKHNoFgLegsLift (
  liftNR gdhKindInitPrinLeg_lift gdhKindGenOpkLeg_lift gdhKindGenSpkLeg_lift gdhKindGenSpkLegH_ref
  qX25519Base_primElim0 corruptLeg_lift testLeg_lift revealLeg_lift revealSpkLeg_lift
  registerLeg_lift)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKHRoFrame (
  liftSmA liftSh avlSearchB192C_eval_nil sampleDrKey96LiftC_eval_nil runAt1_eval'
  roRawFallback_liftG roParsedPostPos_liftG roParsedShadowAtomicC_lift)

/-! ## Arm evaluation through the atomic wrappers -/

section ArmEval

theorem noFgArm_eval (S : Setup) {stTy qPayTy : PT} {PayAtomic : Ty pqAtomicSig}
    (payE : Expr pqAtomicOps
      (PayAtomic :: [.prod (embedTy stTy) fgShadowAtomicTy, (pqKeyIndCodec S).Q])
      (embedTy qPayTy))
    (arm : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface
      [stTy, qPayTy] (.prod keyIndRespTy stTy))
    (hUnsup : arm.queries tlSigDdhKeyInd.unsupportedW (fun _ => 0) = 0)
    (payA : PayAtomic.denote) (stL : stTy.denote) (sh : fgShadowAtomicTy.denote)
    (qenc : ((pqKeyIndCodec S).Q).denote) (payL : qPayTy.denote)
    (hPay : payE.eval (.cons payA (.cons (embedVal stTy stL, sh) (.cons qenc .nil))) =
      embedVal qPayTy payL) :
    (liftSigDdhNoFgArm S payE arm).eval
      (.cons payA (.cons (embedVal stTy stL, sh) (.cons qenc .nil))) =
    (fun r => (embedVal keyIndRespTy r.1, (embedVal stTy r.2, sh))) <$>
      arm.eval (.cons stL (.cons payL .nil)) := by
  unfold liftSigDdhNoFgArm
  simp only [Comp.eval, runAt2_eval, Expr.eval, Env.get, Expr.v0, Expr.v1, Expr.v2, hPay]
  have hEnv :
      (Env.cons (embedVal stTy stL) (.cons (embedVal qPayTy payL) .nil) :
        Env [embedTy stTy, embedTy qPayTy]) =
      embedEnv (.cons stL (.cons payL .nil)) := rfl
  rw [hEnv, mapComp_eval tlSigDdhKeyInd arm hUnsup]
  simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
  rfl

theorem sessArm_eval (S : Setup) {stTy qPayTy : PT}
    {PayAtomic : Ty pqAtomicSig}
    (payE : Expr pqAtomicOps
      (PayAtomic :: [.prod (embedTy stTy) fgShadowAtomicTy, (pqKeyIndCodec S).Q])
      (embedTy qPayTy))
    (arm : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface
      [.prod stTy fgSessCtrTy, qPayTy] (.prod keyIndRespTy (.prod stTy fgSessCtrTy)))
    (hUnsup : arm.queries tlSigDdhKeyInd.unsupportedW (fun _ => 0) = 0)
    (payA : PayAtomic.denote) (stL : stTy.denote) (fgSc : fgSessCtrTy.denote)
    (sh : fgShadowAtomicTy.denote)
    (hSc : (sh.1, sh.2.1) = embedVal fgSessCtrTy fgSc)
    (qEnc : (pqKeyIndCodec S).Q.denote) (payLeg : qPayTy.denote)
    (hPay : payE.eval (.cons payA (.cons (embedVal stTy stL, sh) (.cons qEnc .nil))) =
      embedVal qPayTy payLeg) :
    (liftSigDdhSessArm S payE arm).eval
        (.cons payA (.cons (embedVal stTy stL, sh) (.cons qEnc .nil))) =
      (fun r => (embedVal keyIndRespTy r.1,
        (embedVal stTy r.2.1,
          ((embedVal fgSessCtrTy r.2.2).1, ((embedVal fgSessCtrTy r.2.2).2, sh.2.2))))) <$>
        arm.eval (.cons (stL, fgSc) (.cons payLeg .nil)) := by
  simp only [liftSigDdhSessArm, Comp.eval, runAt2_eval, Expr.eval, Env.get,
    Expr.v0, Expr.v1, Expr.v2, hSc, hPay]
  change (do
    let r ← (mapComp tlSigDdhKeyInd arm).eval (embedEnv (.cons (stL, fgSc) (.cons payLeg .nil)))
    pure (r.1, (r.2.1, (r.2.2.1, (r.2.2.2, sh.2.2))))) = _
  rw [mapComp_eval tlSigDdhKeyInd arm hUnsup, map_eq_bind_pure_comp, map_eq_bind_pure_comp]
  simp only [bind_assoc, pure_bind, Function.comp_def]
  rfl

end ArmEval

/-! ## Unsupported-query lemmas -/

section Unsup

@[local simp] theorem liftBase_queries_hr
    {C : _root_.SignalPqxdh.LegacyCosted.ChallengerOracle}
    (w : (_root_.SignalPqxdh.LegacyCosted.pqChalIface C).Tag → ℕ)
    (ws : (_root_.SignalPqxdh.LegacyCosted.pqChalIface C).smp.Samp → ℕ)
    {Γ : List PT} {τ : PT} (c : Comp pqxdhOps pqPrimIface Γ τ) :
    (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.liftBase (C := C) c).queries w ws =
      Comp.queries (I := pqPrimIface) (fun g => w (.inl g)) (fun s => ws s) c := by
  induction c <;> simp_all [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.liftBase, Comp.queries]

theorem wrapBase2_unsup {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (pa : Var Γ₁ params2Ty) (sm : Var Γ₂ simTy)
    (c : Comp pqxdhOps pqPrimIface Δ (.prod keyIndRespTy keyIndStateTy)) :
    (wrapBase2 pa sm c).queries tlGapDhKeyInd.unsupportedW (fun _ => 0) =
      c.queries keyIndUnsupportedPrimW (fun _ => 0) := by
  simp [wrapBase2, gPrim, bindV, Comp.queries, tlGapDhKeyInd]

theorem wrapSim2_unsup {Γ₁ Δ : List PT} [Ext Γ₁ Δ]
    (pa : Var Γ₁ params2Ty)
    (c : Comp pqxdhOps pqGapDhIface Δ (.prod keyIndRespTy simTy)) :
    (wrapSim2 pa c).queries tlGapDhKeyInd.unsupportedW (fun _ => 0) =
      c.queries tlGapDhKeyInd.unsupportedW (fun _ => 0) := by
  simp [wrapSim2, bindV, Comp.queries]

theorem gdhWrapDelegNoFgLeg_unsup {qPayTy : PT}
    (gdhBody : Var [params2Ty, paramsTy, gdh1KeyStateTy, gdh1KeyActiveStateTy, qPayTy] params2Ty →
      Var [simTy, params2Ty, paramsTy, gdh1KeyStateTy, gdh1KeyActiveStateTy, qPayTy] simTy →
      Var [keyIndStateTy, simTy, params2Ty, paramsTy, gdh1KeyStateTy,
        gdh1KeyActiveStateTy, qPayTy] keyIndStateTy →
      Var [gdh1KeyActiveStateTy, qPayTy] qPayTy →
      Comp pqxdhOps pqGapDhIface
        [keyIndStateTy, simTy, params2Ty, paramsTy, gdh1KeyStateTy, gdh1KeyActiveStateTy, qPayTy]
        (.prod keyIndRespTy gdhState2Ty))
    (hBody : ∀ pa2 sm bSt x,
      (gdhBody pa2 sm bSt x).queries tlGapDhKeyInd.unsupportedW (fun _ => 0) = 0) :
    (gdhWrapDelegNoFgLeg gdhBody).queries tlSigDdhKeyInd.unsupportedW (fun _ => 0) = 0 := by
  simp [gdhWrapDelegNoFgLeg, liftGdhComp_unsupported_keyInd, hBody, letV, bindV, Comp.queries]

theorem corruptB_unsup (K : Nat) {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (bSt : Var Γ₁ keyIndStateTy) (u : Var Γ₂ .nat) :
    (corruptB K (Δ := Δ) bSt u).queries keyIndUnsupportedPrimW (fun _ => 0) = 0 := by
  simp [corruptB, caseOptV, Comp.queries]

theorem testB_unsup (K : Nat) {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (bSt : Var Γ₁ keyIndStateTy) (sid : Var Γ₂ sidT) :
    (testB K (Δ := Δ) bSt sid).queries keyIndUnsupportedPrimW (fun _ => 0) = 0 := by
  simp [testB, caseOptV, Comp.queries]

theorem revealB_unsup (K : Nat) {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (bSt : Var Γ₁ keyIndStateTy) (sid : Var Γ₂ sidT) :
    (revealB K (Δ := Δ) bSt sid).queries keyIndUnsupportedPrimW (fun _ => 0) = 0 := by
  simp [revealB, caseOptV, Comp.queries]

theorem revealSpkB_unsup (K : Nat) {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (bSt : Var Γ₁ keyIndStateTy) (x : Var Γ₂ (.prod .nat .nat)) :
    (revealSpkB K (Δ := Δ) bSt x).queries keyIndUnsupportedPrimW (fun _ => 0) = 0 := by
  simp [revealSpkB, caseOptV, Comp.queries]

theorem registerGdhB_unsup {Γ₂ Γ₃ Γ₄ Δ : List PT} [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ]
    (sm : Var Γ₂ simTy) (bSt : Var Γ₃ keyIndStateTy) (sk : Var Γ₄ (B 32)) :
    (registerGdhB (Δ := Δ) sm bSt sk).queries tlGapDhKeyInd.unsupportedW (fun _ => 0) = 0 := by
  simp [registerGdhB, gPrim, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.liftBase, bindV, qX25519Base, qPow8, Comp.queries, tlGapDhKeyInd,
    keyIndUnsupportedPrimW]

@[local simp] theorem sigChalQ_dsl_unsup_hr (m : ℕ+) {Γ : List PT}
    (msg : Expr pqxdhOps Γ (B m)) :
    (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.sigChalQ_dsl m msg).queries
      tlSigDdhKeyInd.unsupportedW (fun _ => 0) = 0 := rfl

theorem gdhKindInitPrinLeg_unsup (K : ℕ) :
    (gdhKindInitPrinLeg K).queries tlSigDdhKeyInd.unsupportedW (fun _ => 0) = 0 := by
  simp only [gdhKindInitPrinLeg, initPrin1KeyActiveGdhB, gPrim, liftGdhComp_unsupported_keyInd,
    liftBase_queries_hr, letV, bindV, Comp.queries]
  simp [sBytes32, qX25519Base, Comp.queries, tlGapDhKeyInd, keyIndUnsupportedPrimW]

theorem gdhKindGenSpkLeg_unsup (K : ℕ) :
    (gdhKindGenSpkLeg K).queries tlSigDdhKeyInd.unsupportedW (fun _ => 0) = 0 := by
  simp only [gdhKindGenSpkLeg, genSpk1KeyActiveGdhB, genSpkGdhActiveB, gPrim,
    liftGdhComp_unsupported_keyInd, sigChalQ_dsl_unsup_hr, liftBase_queries_hr, letV, bindV,
    caseOptV, Comp.queries]
  simp [sBytes32, sRandom64, qX25519Base, qKemKeyGen, qSigSign, Comp.queries, tlGapDhKeyInd,
    keyIndUnsupportedPrimW]

theorem gdhKindGenSpkLegH_unsup (K : ℕ) :
    (gdhKindGenSpkLegH K).queries tlSigDdhKeyInd.unsupportedW (fun _ => 0) = 0 := by
  simp only [gdhKindGenSpkLegH, genSpk1KeyActiveGdhBH, genSpkGdhActiveBH, gPrim,
    liftGdhComp_unsupported_keyInd, sigChalQ_dsl_unsup_hr, liftBase_queries_hr, letV, bindV,
    caseOptV, Comp.queries]
  simp [sBytes32, sRandom64, qX25519Base, qKemKeyGen, qSigSign, Comp.queries, tlGapDhKeyInd,
    keyIndUnsupportedPrimW]

theorem gdhKindGenOpkLeg_unsup (K : ℕ) :
    (gdhKindGenOpkLeg K).queries tlSigDdhKeyInd.unsupportedW (fun _ => 0) = 0 := by
  simp only [gdhKindGenOpkLeg, genOpkActiveGdhB, gPrim, liftGdhComp_unsupported_keyInd,
    liftBase_queries_hr, letV, bindV, Comp.queries]
  simp [sBytes32, qX25519Base, Comp.queries, tlGapDhKeyInd, keyIndUnsupportedPrimW]

theorem gdhKindInitiateSessLeg_unsup (S : Setup) (f : KeyIndKFuels) (hasOpk : Bool) :
    (gdhKindInitiateSessLeg S f hasOpk).queries tlSigDdhKeyInd.unsupportedW (fun _ => 0) = 0 := by
  simp only [gdhKindInitiateSessLeg, initiateGdhActiveShadowInnerB, fgPatchShadowC,
    entryMatchesC_unsupported_zero, gPrim, chooseInitRandC, lookupSpkSkC, computePosC,
    _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.mkPairPosC, findHonestC, honestPeerC,
    checkProvC, koskBundleOkPowsC, computeOptPosInitC, mkSecretPosC, isGameSpkC, isGameOpkC,
    resolveSigPkC, partnerC, findMV, anyMV, liftGdhComp_unsupported_keyInd, liftBase_queries_hr,
    letV, bindV, caseOptV, Comp.queries]
  simp [sBytes32, sDrKey96, qX25519, qX25519Base, qPow8, qIsCanonical,
    qSigVerify, qKemEncaps, Comp.queries, tlGapDhKeyInd, keyIndUnsupportedPrimW]

theorem gdhKindAcceptOpkSessLeg_unsup (S : Setup) (f : KeyIndKFuels) :
    (gdhKindAcceptOpkSessLeg S f).queries tlSigDdhKeyInd.unsupportedW (fun _ => 0) = 0 := by
  simp only [gdhKindAcceptOpkSessLeg, acceptOpkGdh2ShadowB, acceptOpkGdhCoreShadowB,
    fgPatchShadowC, finishAcceptGdhC, entryMatchesC_unsupported_zero, gPrim, chooseRespRandC,
    computePosC, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.mkPairPosC,
    findHonestC, koskSenderOkPowsC, mkSecretPosC, partnerC, findMV,
    liftGdhComp_unsupported_keyInd, liftBase_queries_hr, letV, bindV, caseOptV, Comp.queries]
  simp [sDrKey96, qX25519, qPow8, qIsCanonical, qKemDecaps,
    Comp.queries, tlGapDhKeyInd, keyIndUnsupportedPrimW]

theorem gdhKindAcceptNoOpkSessLeg_unsup (S : Setup) (f : KeyIndKFuels) :
    (gdhKindAcceptNoOpkSessLeg S f).queries tlSigDdhKeyInd.unsupportedW (fun _ => 0) = 0 := by
  simp only [gdhKindAcceptNoOpkSessLeg, acceptNoOpkGdhShadowB, fgPatchShadowC, finishAcceptGdhC,
    entryMatchesC_unsupported_zero, gPrim, chooseRespRandC, computePosC,
    _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.mkPairPosC, findHonestC,
    koskSenderOkPowsC, mkSecretPosC, partnerC, findMV, liftGdhComp_unsupported_keyInd,
    liftBase_queries_hr, letV, bindV, caseOptV, Comp.queries]
  simp [sDrKey96, qX25519, qPow8, qIsCanonical, qKemDecaps,
    Comp.queries, tlGapDhKeyInd, keyIndUnsupportedPrimW]

theorem gdhKindInitiateSessLegH_unsup (S : Setup) (f : KeyIndKFuels) (hasOpk : Bool) :
    (gdhKindInitiateSessLegH S f hasOpk).queries tlSigDdhKeyInd.unsupportedW (fun _ => 0) = 0 := by
  simp only [gdhKindInitiateSessLegH, initiateGdhActiveShadowInnerBH,
    fgPatchShadowC, isGameSpkHC, isGameOpkHC, partnerHC, entryMatchesC_unsupported_zero, gPrim, chooseInitRandHC, lookupSpkSkHC,
    computePosC, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.mkPairPosC, findHonestHC,
    honestPeerHC, checkProvHC, koskBundleOkPowsHC, bundleP8C, computeOptPosInitC, mkSecretPosC,
    resolveSigPkHC, findMV, anyMV, liftGdhComp_unsupported_keyInd, liftBase_queries_hr,
    letV, bindV, caseOptV, Comp.queries]
  simp [sBytes32, sDrKey96, encEC, qX25519, qX25519Base, qPow8, qIsCanonical,
    qSigVerify, qKemEncaps, Comp.queries, tlGapDhKeyInd, keyIndUnsupportedPrimW]

theorem gdhKindAcceptOpkSessLegH_unsup (S : Setup) (f : KeyIndKFuels) :
    (gdhKindAcceptOpkSessLegH S f).queries tlSigDdhKeyInd.unsupportedW (fun _ => 0) = 0 := by
  simp only [gdhKindAcceptOpkSessLegH, acceptOpkGdh2ShadowBH, acceptOpkGdhCoreShadowBH,
    fgPatchShadowC, finishAcceptGdhHC, entryMatchesC_unsupported_zero, gPrim, chooseRespRandHC,
    computePosC, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.mkPairPosC,
    findHonestHC, koskSenderOkPowsHC, mkSecretPosC, partnerHC, findMV,
    liftGdhComp_unsupported_keyInd, liftBase_queries_hr, letV, bindV, caseOptV, Comp.queries]
  simp [sDrKey96, qX25519, qPow8, qIsCanonical, qKemDecaps,
    Comp.queries, tlGapDhKeyInd, keyIndUnsupportedPrimW]

theorem gdhKindAcceptNoOpkSessLegH_unsup (S : Setup) (f : KeyIndKFuels) :
    (gdhKindAcceptNoOpkSessLegH S f).queries tlSigDdhKeyInd.unsupportedW (fun _ => 0) = 0 := by
  simp only [gdhKindAcceptNoOpkSessLegH, acceptNoOpkGdhShadowBH, fgPatchShadowC,
    finishAcceptGdhHC, entryMatchesC_unsupported_zero, gPrim, chooseRespRandHC, computePosC,
    _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.mkPairPosC, findHonestHC,
    koskSenderOkPowsHC, mkSecretPosC, partnerHC, findMV, liftGdhComp_unsupported_keyInd,
    liftBase_queries_hr, letV, bindV, caseOptV, Comp.queries]
  simp [sDrKey96, qX25519, qPow8, qIsCanonical, qKemDecaps,
    Comp.queries, tlGapDhKeyInd, keyIndUnsupportedPrimW]

end Unsup

/-! ## Kind-state lift -/

section Lift

variable (P : Primitives) (S : Setup)

/-- `liftSt P` on the base of the embedded simulator state of a one-key Gap-DH kind state. -/
@[expose] def liftKG (sK : gdh1KeyActiveKindStateTy.denote) : gdh1KeyActiveKindStateTy.denote :=
  ((((sK.1.1.1.1, liftSmA P sK.1.1.1.2), sK.1.1.2), sK.1.2), sK.2)

/-- The response/state output map. -/
@[expose] def liftKGR : ((pqKeyIndCodec S).R).denote × gdh1KeyActiveKindStateTy.denote →
    ((pqKeyIndCodec S).R).denote × gdh1KeyActiveKindStateTy.denote :=
  Prod.map id (liftKG P)

theorem liftSmA_embed (sm : simTy.denote) :
    liftSmA P (embedVal simTy sm) = embedVal simTy (liftSm P sm) := by
  rcases sm with ⟨b, x⟩
  show (embedVal keyIndStateTy (liftSt P (projVal keyIndStateTy (embedVal keyIndStateTy b))), _) = _
  rw [projVal_embedVal]
  rfl

theorem liftKG_embed (stL : gdh1KeyActiveStateTy.denote) (sh : fgShadowAtomicTy.denote) :
    liftKG P (embedVal gdh1KeyActiveStateTy stL, sh) =
      (embedVal gdh1KeyActiveStateTy (liftAS P stL), sh) := by
  rcases stL with ⟨⟨⟨pa, sm⟩, sigB⟩, rest⟩
  show ((((_, liftSmA P (embedVal simTy sm)), _), _), sh) = _
  rw [liftSmA_embed]
  rfl

theorem exists_embed (sK : gdh1KeyActiveKindStateTy.denote) :
    ∃ stL sh, sK = (embedVal gdh1KeyActiveStateTy stL, sh) :=
  ⟨projVal _ sK.1, sK.2, by rw [embedVal_projVal]⟩

end Lift

/-! ## Base-key invariant and arm preservation -/

section BaseInv

theorem supp_ret {S0 : _root_.ReductionDsl.Sig} {O : _root_.ReductionDsl.Ops S0}
    {ι : Type} {T : OracleSpec ι} {I : _root_.ReductionDsl.Iface S0 T}
    {Γ : List (Ty S0)} {u : Ty S0} {Q : u.denote → Prop}
    (e : Expr O Γ u) (env : Env Γ) (h : Q (e.eval env)) :
    ∀ r ∈ support ((Comp.ret (I := I) e).eval env), Q r := by
  intro r hr
  simp only [Comp.eval, support_pure, Set.mem_singleton_iff] at hr
  exact hr ▸ h

theorem supp_let {S0 : _root_.ReductionDsl.Sig} {O : _root_.ReductionDsl.Ops S0}
    {ι : Type} {T : OracleSpec ι} {I : _root_.ReductionDsl.Iface S0 T}
    {Γ : List (Ty S0)} {t u : Ty S0} {Q : u.denote → Prop}
    (e : Expr O Γ t) (k : Comp O I (t :: Γ) u) (env : Env Γ)
    (hk : ∀ r ∈ support (k.eval (.cons (e.eval env) env)), Q r) :
    ∀ r ∈ support ((Comp.bind (Comp.ret e) k).eval env), Q r := by
  simpa only [Comp.eval, pure_bind] using hk

theorem supp_let_eq {S0 : _root_.ReductionDsl.Sig} {O : _root_.ReductionDsl.Ops S0}
    {ι : Type} {T : OracleSpec ι} {I : _root_.ReductionDsl.Iface S0 T}
    {Γ : List (Ty S0)} {t u : Ty S0} {Q : u.denote → Prop}
    (e : Expr O Γ t) (k : Comp O I (t :: Γ) u) (env : Env Γ)
    (hk : ∀ a, a = e.eval env → ∀ r ∈ support (k.eval (.cons a env)), Q r) :
    ∀ r ∈ support ((Comp.bind (Comp.ret e) k).eval env), Q r := by
  simpa only [Comp.eval, pure_bind] using hk (e.eval env) rfl

theorem supp_let_any {S0 : _root_.ReductionDsl.Sig} {O : _root_.ReductionDsl.Ops S0}
    {ι : Type} {T : OracleSpec ι} {I : _root_.ReductionDsl.Iface S0 T}
    {Γ : List (Ty S0)} {t u : Ty S0} {Q : u.denote → Prop}
    (e : Expr O Γ t) (k : Comp O I (t :: Γ) u) (env : Env Γ)
    (hk : ∀ a, ∀ r ∈ support (k.eval (.cons a env)), Q r) :
    ∀ r ∈ support ((Comp.bind (Comp.ret e) k).eval env), Q r := by
  simpa only [Comp.eval, pure_bind] using hk (e.eval env)

theorem supp_bind {S0 : _root_.ReductionDsl.Sig} {O : _root_.ReductionDsl.Ops S0}
    {ι : Type} {T : OracleSpec ι} {I : _root_.ReductionDsl.Iface S0 T}
    {Γ : List (Ty S0)} {t u : Ty S0} {Q : u.denote → Prop}
    (c : Comp O I Γ t) (k : Comp O I (t :: Γ) u) (env : Env Γ)
    (hk : ∀ a, ∀ r ∈ support (k.eval (.cons a env)), Q r) :
    ∀ r ∈ support ((Comp.bind c k).eval env), Q r := by
  intro r hr
  simp only [Comp.eval, mem_support_bind_iff] at hr
  obtain ⟨a, _, hr'⟩ := hr
  exact hk a r hr'

theorem supp_ite {S0 : _root_.ReductionDsl.Sig} {O : _root_.ReductionDsl.Ops S0}
    {ι : Type} {T : OracleSpec ι} {I : _root_.ReductionDsl.Iface S0 T}
    {Γ : List (Ty S0)} {u : Ty S0} {Q : u.denote → Prop}
    (b : Expr O Γ .bool) (t e : Comp O I Γ u) (env : Env Γ)
    (ht : ∀ r ∈ support (t.eval env), Q r) (he : ∀ r ∈ support (e.eval env), Q r) :
    ∀ r ∈ support ((Comp.ite b t e).eval env), Q r := by
  simp only [Comp.eval]
  split_ifs
  · exact ht
  · exact he

theorem supp_caseOpt {S0 : _root_.ReductionDsl.Sig} {O : _root_.ReductionDsl.Ops S0}
    {ι : Type} {T : OracleSpec ι} {I : _root_.ReductionDsl.Iface S0 T}
    {Γ : List (Ty S0)} {t u : Ty S0} {Q : u.denote → Prop}
    (o : Expr O Γ (.opt t)) (n : Comp O I Γ u) (s : Comp O I (t :: Γ) u) (env : Env Γ)
    (hn : ∀ r ∈ support (n.eval env), Q r)
    (hs : ∀ a, ∀ r ∈ support (s.eval (.cons a env)), Q r) :
    ∀ r ∈ support ((Comp.caseOpt o n s).eval env), Q r := by
  simp only [Comp.eval]
  cases o.eval env with
  | none => exact hn
  | some a => exact hs a

theorem mem_support_bind_forall {ι₀ : Type} {spec : OracleSpec ι₀} {α β : Type}
    {m : OracleComp spec α} {k : α → OracleComp spec β} {Q : β → Prop}
    (hk : ∀ a, ∀ r ∈ support (k a), Q r) :
    ∀ r ∈ support (m >>= k), Q r := by
  intro r hr
  rw [mem_support_bind_iff] at hr
  obtain ⟨a, _, hr'⟩ := hr
  exact hk a r hr'

/-- `BaseKeysInv` on a Gap-DH simulator state `sm`. -/
abbrev SimBaseInv (P : Primitives) (sm : simTy.denote) : Prop :=
  BaseKeysInv P sm.1 sm.2.2.2.2

/-- Active Gap-DH state invariant: `(U, V, Up)` and all simulator keys are `P.x25519Base` outputs. -/
abbrev GdhActiveBaseInv (P : Primitives) (sA : gdh1KeyActiveStateTy.denote) : Prop :=
  (∃ u0, sA.1.1.1.1 = P.x25519Base u0) ∧
  (∃ v0, sA.1.1.1.2.1 = P.x25519Base v0) ∧
  (∃ up0, sA.1.1.1.2.2.1 = P.x25519Base up0) ∧
  SimBaseInv P sA.1.1.2

/-- Kind-level Gap-DH state invariant. -/
abbrev GdhKindBaseInv (P : Primitives) (sK : gdh1KeyActiveKindStateTy.denote) : Prop :=
  GdhActiveBaseInv P (projVal gdh1KeyActiveStateTy sK.1)

theorem gdhKindBaseInv_embed (P : Primitives) (stL : gdh1KeyActiveStateTy.denote)
    (sh : fgShadowAtomicTy.denote) :
    GdhKindBaseInv P (embedVal gdh1KeyActiveStateTy stL, sh) ↔ GdhActiveBaseInv P stL := by
  simp [GdhKindBaseInv, projVal_embedVal]

theorem corruptB_pres (P : Primitives) (K : ℕ) {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (bSt : Var Γ₁ keyIndStateTy) (u : Var Γ₂ .nat) (env : Env Δ) (pows : List (Bytes × Bytes))
    (hInv : BaseKeysInv P ((v bSt).eval env) pows) :
    ∀ r ∈ support ((corruptB K bSt u).eval env), BaseKeysInv P r.2 pows := by
  simp only [corruptB, caseOptV]
  refine supp_caseOpt _ _ _ _ (supp_ret _ _ hInv) fun e => supp_ret _ _ ?_
  refine ⟨?_, hInv.2.1, hInv.2.2.1, hInv.2.2.2⟩
  intro kv hkv
  simp only [rs, stUpd, stPrin, eMap, Expr.eval, v_eval_cons', v_zero_eval', List.mem_map] at hkv
  obtain ⟨x, hx, rfl⟩ := hkv
  obtain ⟨sk, hsk⟩ := hInv.1 x (List.mem_of_mem_take hx)
  split_ifs <;> exact ⟨sk, hsk⟩

theorem testB_pres (P : Primitives) (K : ℕ) {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (bSt : Var Γ₁ keyIndStateTy) (sid : Var Γ₂ sidT) (env : Env Δ) (pows : List (Bytes × Bytes))
    (hInv : BaseKeysInv P ((v bSt).eval env) pows) :
    ∀ r ∈ support ((testB K bSt sid).eval env), BaseKeysInv P r.2 pows := by
  simp only [testB, caseOptV]
  refine supp_ite _ _ _ _ (supp_ret _ _ hInv)
    (supp_caseOpt _ _ _ _ (supp_caseOpt _ _ _ _ (supp_ret _ _ hInv) fun _ => supp_ret _ _ ?_)
      fun _ => supp_ret _ _ ?_)
  · simpa [BaseKeysInv, rs, stUpd, Expr.eval, v_eval_cons'] using hInv
  · simpa [BaseKeysInv, rs, stUpd, Expr.eval, v_eval_cons'] using hInv

theorem revealB_pres (P : Primitives) (K : ℕ) {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (bSt : Var Γ₁ keyIndStateTy) (sid : Var Γ₂ sidT) (env : Env Δ) (pows : List (Bytes × Bytes))
    (hInv : BaseKeysInv P ((v bSt).eval env) pows) :
    ∀ r ∈ support ((revealB K bSt sid).eval env), BaseKeysInv P r.2 pows := by
  simp only [revealB, caseOptV]
  refine supp_caseOpt _ _ _ _
    (supp_caseOpt _ _ _ _ (supp_ret _ _ hInv) fun _ =>
      supp_ite _ _ _ _ (supp_ret _ _ hInv) (supp_ret _ _ ?_))
    fun _ => supp_ite _ _ _ _ (supp_ret _ _ hInv) (supp_ret _ _ ?_)
  · simpa [BaseKeysInv, rs, stUpd, Expr.eval, v_eval_cons'] using hInv
  · simpa [BaseKeysInv, rs, stUpd, Expr.eval, v_eval_cons'] using hInv

theorem revealSpkB_pres (P : Primitives) (K : ℕ) {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (bSt : Var Γ₁ keyIndStateTy) (x : Var Γ₂ (.prod .nat .nat)) (env : Env Δ)
    (pows : List (Bytes × Bytes)) (hInv : BaseKeysInv P ((v bSt).eval env) pows) :
    ∀ r ∈ support ((revealSpkB K bSt x).eval env), BaseKeysInv P r.2 pows := by
  simp only [revealSpkB, caseOptV]
  refine supp_caseOpt _ _ _ _ (supp_ret _ _ hInv) fun bE => supp_ret _ _ ?_
  refine ⟨hInv.1, ?_, hInv.2.2.1, hInv.2.2.2⟩
  intro kv hkv
  simp only [rs, stUpd, stSpks, eMap, Expr.eval, v_eval_cons', v_zero_eval', List.mem_map] at hkv
  obtain ⟨e, he, rfl⟩ := hkv
  obtain ⟨sk, hsk⟩ := hInv.2.1 e (List.mem_of_mem_take he)
  split_ifs <;> exact ⟨sk, hsk⟩

theorem embedPrim_support_mem {ι : Type} {X : OracleSpec.{0, 0} ι} {α : Type}
    {mx : OracleComp _root_.SignalPqxdh.PrimBaseSpec α} {x : α}
    (hx : x ∈ support (_root_.SignalPqxdh.Security.embedPrim (spec := X) mx)) :
    x ∈ support mx := by
  induction mx using OracleComp.inductionOn with
  | pure a =>
    simpa [_root_.SignalPqxdh.Security.embedPrim, support_pure] using hx
  | query_bind q k ih =>
    change x ∈ support
      (liftM (OracleSpec.query (spec := _root_.SignalPqxdh.PrimBaseSpec + X) (Sum.inl q)) >>=
        fun u => _root_.SignalPqxdh.Security.embedPrim (spec := X) (k u)) at hx
    rw [mem_support_bind_iff] at hx
    obtain ⟨u, _, hx'⟩ := hx
    rw [mem_support_bind_iff]
    exact ⟨u, mem_support_query q u, ih u hx'⟩

theorem wrapBase2_pres (P : Primitives) {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (pa : Var Γ₁ params2Ty) (sm : Var Γ₂ simTy)
    (c : Comp pqxdhOps pqPrimIface Δ (.prod keyIndRespTy keyIndStateTy)) (env : Env Δ)
    (hc : ∀ r ∈ support (c.eval env), BaseKeysInv P r.2 (((v sm).eval env).2.2.2.2)) :
    ∀ r ∈ support ((wrapBase2 pa sm c).eval env), SimBaseInv P r.2.2 := by
  intro r hr
  simp only [wrapBase2, bindV, Comp.eval, gPrim_eval, mem_support_bind_iff,
    support_pure, Set.mem_singleton_iff] at hr
  obtain ⟨r0, hr0, rfl⟩ := hr
  exact hc r0 (embedPrim_support_mem hr0)

theorem wrapSim2_pres (P : Primitives) {Γ₁ Δ : List PT} [Ext Γ₁ Δ]
    (pa : Var Γ₁ params2Ty)
    (c : Comp pqxdhOps pqGapDhIface Δ (.prod keyIndRespTy simTy)) (env : Env Δ)
    (hc : ∀ r ∈ support (simulateQ (primElimL gapDhOracleSpec P) (c.eval env)), SimBaseInv P r.2) :
    ∀ r ∈ support (simulateQ (primElimL gapDhOracleSpec P) ((wrapSim2 pa c).eval env)),
      SimBaseInv P r.2.2 := by
  intro r hr
  simp only [wrapSim2, bindV, Comp.eval, simulateQ_bind, simulateQ_pure,
    mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr
  obtain ⟨r0, hr0, rfl⟩ := hr
  exact hc r0 hr0

theorem registerGdhB_pres (P : Primitives) {Γ₂ Γ₃ Γ₄ Δ : List PT}
    [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ]
    (sm : Var Γ₂ simTy) (bSt : Var Γ₃ keyIndStateTy) (sk : Var Γ₄ (B 32)) (env : Env Δ)
    (hb : (v bSt).eval env = ((v sm).eval env).1)
    (hInv : BaseKeysInv P ((v bSt).eval env) (((v sm).eval env).2.2.2.2)) :
    ∀ r ∈ support (simulateQ (primElimL gapDhOracleSpec P) ((registerGdhB sm bSt sk).eval env)),
      SimBaseInv P r.2 := by
  simp only [registerGdhB, bindV, Comp.eval]
  split_ifs
  · intro r hr
    simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff, Expr.eval] at hr
    subst hr; simpa [SimBaseInv, hb] using hInv
  · rw [simulateQ_bind, gPrim_eval, simulateQ_primElimL_embedPrim, qX25519Base_primElim0,
      embedPrim_pure', pure_bind, simulateQ_bind, gPrim_eval, simulateQ_primElimL_embedPrim,
      qPow8_eval_elim, embedPrim_pure', pure_bind]
    intro r hr
    simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff, stUpd, smUpd, smMk, stMk,
      stPrin, stSpks, stOpks, smPows, Expr.eval, v_eval_cons', v_zero_eval'] at hr
    subst hr
    refine ⟨hInv.1, hInv.2.1, hInv.2.2.1, ?_⟩
    intro kv hkv
    simp only [List.mem_cons] at hkv
    rcases hkv with rfl | hmem
    · exact ⟨(v sk).eval env, rfl⟩
    · exact hInv.2.2.2 kv hmem

theorem initiateGdh2ShadowB_pres (P : Primitives) (S : Setup) (f : KeyIndKFuels)
    {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Δ : List PT}
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ]
    (pa : Var Γ₁ params2Ty) (sm : Var Γ₂ simTy) (bSt : Var Γ₃ keyIndStateTy)
    (fgSh : Var Γ₅ fgSessCtrTy) (hasOpk : Bool) (x : Var Γ₄ initQTy) (env : Env Δ)
    (hb : (v bSt).eval env = ((v sm).eval env).1)
    (hInv : SimBaseInv P ((v sm).eval env)) :
    ∀ r ∈ support ((initiateGdh2ShadowB S f pa sm bSt fgSh hasOpk x).eval env),
      SimBaseInv P r.2.1 := by
  simp only [initiateGdh2ShadowB, letV, bindV, caseOptV]
  refine supp_bind _ _ _ fun _ => supp_ite _ _ _ _
    (supp_ret _ _ (by simpa [Expr.eval, v_eval_cons'] using hInv))
    (supp_bind _ _ _ fun _ => supp_ite _ _ _ _
      (supp_ret _ _ (by simpa [Expr.eval, v_eval_cons'] using hInv))
      (supp_caseOpt _ _ _ _
        (supp_ret _ _ (by simpa [Expr.eval, v_eval_cons'] using hInv))
        fun _ => supp_bind _ _ _ fun _ => supp_ite _ _ _ _
          (supp_ret _ _ (by simpa [Expr.eval, v_eval_cons'] using hInv))
          (supp_bind _ _ _ fun _ => supp_bind _ _ _ fun _ => supp_bind _ _ _ fun _ =>
            supp_bind _ _ _ fun _ => supp_bind _ _ _ fun _ => supp_bind _ _ _ fun _ =>
            supp_ite _ _ _ _
              (supp_ret _ _ (by simpa [Expr.eval, v_eval_cons'] using hInv))
              (supp_bind _ _ _ fun _ => supp_caseOpt _ _ _ _
                (supp_ret _ _ (by simpa [Expr.eval, v_eval_cons'] using hInv))
                fun _ => supp_bind _ _ _ fun _ => supp_bind _ _ _ fun _ =>
                  supp_bind _ _ _ fun _ => supp_bind _ _ _ fun _ =>
                  supp_bind _ _ _ fun _ => supp_bind _ _ _ fun _ =>
                  supp_bind _ _ _ fun _ => supp_bind _ _ _ fun _ =>
                  supp_bind _ _ _ fun _ => supp_bind _ _ _ fun _ =>
                  supp_bind _ _ _ fun _ => supp_bind _ _ _ fun _ =>
                  supp_bind _ _ _ fun _ => supp_bind _ _ _ fun _ =>
                  supp_bind _ _ _ fun _ => supp_bind _ _ _ fun _ =>
                  supp_bind _ _ _ fun _ => supp_bind _ _ _ fun _ =>
                  supp_let _ _ _ (supp_bind _ _ _ fun fh => supp_ret _ _ ?_)))))
  cases fh <;>
    simpa [SimBaseInv, BaseKeysInv, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.eCaseOpt,
      smUpd, stUpd, smMk, stMk, stPrin, stSpks, stOpks, smPows,
      Expr.eval, v_eval_cons', v_zero_eval', hb] using hInv

theorem initiateGdhActiveShadowInnerB_pres (P : Primitives) (S : Setup) (f : KeyIndKFuels)
    {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Γ₆ Δ : List PT}
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ] [Ext Γ₆ Δ]
    (pa : Var Γ₁ paramsTy) (sm : Var Γ₂ simTy) (bSt : Var Γ₃ keyIndStateTy)
    (fgSh : Var Γ₆ fgSessCtrTy) (sendOpkCnt : Var Γ₅ .nat) (hasOpk : Bool)
    (x : Var Γ₄ initQTy) (env : Env Δ)
    (hb : (v bSt).eval env = ((v sm).eval env).1)
    (hInv : SimBaseInv P ((v sm).eval env)) :
    ∀ r ∈ support ((initiateGdhActiveShadowInnerB S f pa sm bSt fgSh sendOpkCnt hasOpk x).eval env),
      SimBaseInv P r.2.1.1 := by
  simp only [initiateGdhActiveShadowInnerB, letV, bindV, caseOptV]
  refine supp_bind _ _ _ fun _ => supp_ite _ _ _ _
    (supp_ret _ _ (by simpa [Expr.eval, v_eval_cons'] using hInv))
    (supp_bind _ _ _ fun _ => supp_ite _ _ _ _
      (supp_ret _ _ (by simpa [Expr.eval, v_eval_cons'] using hInv))
      (supp_caseOpt _ _ _ _
        (supp_ret _ _ (by simpa [Expr.eval, v_eval_cons'] using hInv))
        fun _ => supp_bind _ _ _ fun _ => supp_ite _ _ _ _
          (supp_ret _ _ (by simpa [Expr.eval, v_eval_cons'] using hInv))
          (supp_bind _ _ _ fun _ => supp_bind _ _ _ fun _ => supp_bind _ _ _ fun _ =>
            supp_bind _ _ _ fun _ => supp_bind _ _ _ fun _ => supp_bind _ _ _ fun _ =>
            supp_ite _ _ _ _
              (supp_ret _ _ (by simpa [Expr.eval, v_eval_cons'] using hInv))
              (supp_bind _ _ _ fun _ => supp_caseOpt _ _ _ _
                (supp_ret _ _ (by simpa [Expr.eval, v_eval_cons'] using hInv))
                fun _ => supp_bind _ _ _ fun _ => supp_bind _ _ _ fun _ =>
                  supp_bind _ _ _ fun _ => supp_bind _ _ _ fun _ =>
                  supp_bind _ _ _ fun _ => supp_bind _ _ _ fun _ =>
                  supp_bind _ _ _ fun _ => supp_bind _ _ _ fun _ =>
                  supp_bind _ _ _ fun _ => supp_bind _ _ _ fun _ =>
                  supp_bind _ _ _ fun _ => supp_bind _ _ _ fun _ =>
                  supp_bind _ _ _ fun _ => supp_bind _ _ _ fun _ =>
                  supp_bind _ _ _ fun _ => supp_bind _ _ _ fun _ =>
                  supp_bind _ _ _ fun _ => supp_bind _ _ _ fun _ =>
                  supp_let _ _ _ (supp_let _ _ _ (supp_bind _ _ _ fun fh => supp_ret _ _ ?_))))))
  cases fh <;>
    simpa [SimBaseInv, BaseKeysInv, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.eCaseOpt,
      smUpd, stUpd, smMk, stMk, stPrin, stSpks, stOpks, smPows,
      Expr.eval, v_eval_cons', v_zero_eval', hb] using hInv

theorem finishAcceptGdhC_pres (P : Primitives) (S : Setup) (K : ℕ)
    {Γ₂ Γ₃ Γ₄ Γ₅ Γ₆ Γ₇ Δ : List PT}
    [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ] [Ext Γ₆ Δ] [Ext Γ₇ Δ]
    (sm : Var Γ₂ simTy) (bSt : Var Γ₃ keyIndStateTy) (hasOpk : Bool) (x : Var Γ₄ accQTy)
    (ke : Var Γ₅ (.prod .nat _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.principalEntryTy))
    (be : Var Γ₆ (.prod (.prod .nat .nat) _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.spkBundleEntryTy))
    (opkPkOpt : Expr pqxdhOps Δ (.opt (B 32)))
    (opks' : Expr pqxdhOps Δ (.list (.prod (.prod .nat (.prod .nat .nat)) _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.opkEntryTy)))
    (usedO' usedN' : Expr pqxdhOps Δ (.list (.prod .nat (.prod .nat .nat))))
    (kyb' : Expr pqxdhOps Δ (.list (.prod .nat (.prod _root_.SignalPqxdh.LegacyCosted.U32 (.prod _root_.SignalPqxdh.LegacyCosted.U32 (B 32))))))
    (patchR : Var Γ₇ (.prod _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.drKeyTy (.list _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.fgPatchEntryTy)))
    (env : Env Δ)
    (hb : (v bSt).eval env = ((v sm).eval env).1)
    (hInv : SimBaseInv P ((v sm).eval env))
    (hOpks : ∀ kv ∈ opks'.eval env, ∃ sk, kv.2.2.1 = P.x25519Base sk) :
    ∀ r ∈ support ((finishAcceptGdhC S K sm bSt hasOpk x ke be opkPkOpt opks' usedO' usedN' kyb' patchR).eval env),
      SimBaseInv P r.2 := by
  simp only [finishAcceptGdhC, letV, bindV]
  refine supp_let _ _ _ (supp_let _ _ _ (supp_let _ _ _
    (supp_bind _ _ _ fun shOpt => supp_let _ _ _ (supp_bind _ _ _ fun _ =>
      supp_let _ _ _ (supp_ret _ _ ?_)))))
  cases shOpt <;>
    exact ⟨by simpa [stUpd, smUpd, smMk, stMk, stPrin, stSpks, stOpks, smPows,
                _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.eCaseOpt,
                Expr.eval, v_eval_cons', v_zero_eval', hb] using hInv.1,
           by simpa [stUpd, smUpd, smMk, stMk, stPrin, stSpks, stOpks, smPows,
                _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.eCaseOpt,
                Expr.eval, v_eval_cons', v_zero_eval', hb] using hInv.2.1,
           by simpa [stUpd, smUpd, smMk, stMk, stPrin, stSpks, stOpks, smPows,
                _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.eCaseOpt,
                Expr.eval, v_eval_cons', v_zero_eval', hb] using hOpks,
           by simpa [stUpd, smUpd, smMk, stMk, stPrin, stSpks, stOpks, smPows,
                _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.eCaseOpt,
                Expr.eval, v_eval_cons', v_zero_eval'] using hInv.2.2.2⟩

theorem acceptOpkGdh2ShadowB_pres (P : Primitives) (S : Setup) (f : KeyIndKFuels)
    {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Δ : List PT}
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ]
    (pa : Var Γ₁ params2Ty) (sm : Var Γ₂ simTy) (bSt : Var Γ₃ keyIndStateTy)
    (fgSh : Var Γ₅ fgSessCtrTy) (x : Var Γ₄ accQTy) (env : Env Δ)
    (hb : (v bSt).eval env = ((v sm).eval env).1)
    (hInv : SimBaseInv P ((v sm).eval env)) :
    ∀ r ∈ support ((acceptOpkGdh2ShadowB S f pa sm bSt fgSh x).eval env),
      SimBaseInv P r.2.1 := by
  have hopkMap : ∀ {Δ' : List PT} [Ext Γ₃ Δ'] (ρ : Env Δ')
      (hbi : BaseKeysInv P ((v bSt).eval ρ) (((v bSt).eval env).2.1 |> fun _ => ((v sm).eval env).2.2.2.2))
      (pred : Expr pqxdhOps _ .bool),
      ∀ kv ∈ (eMap f.kOn (stOpks (v bSt)) fun p =>
          .ite pred (.pair (.fst (v p)) (oeUpd (.snd (v p)) (consumed := .bool true))) (v p)).eval ρ,
        ∃ sk, kv.2.2.1 = P.x25519Base sk := by
    intro Δ' _ ρ hbi pred kv hkv
    simp only [eMap, stOpks, Expr.eval, List.mem_map] at hkv
    obtain ⟨p, hp, rfl⟩ := hkv
    obtain ⟨sk, hsk⟩ := hbi.2.2.1 p (List.mem_of_mem_take hp)
    simp only [v_zero_eval']
    split_ifs <;> exact ⟨sk, hsk⟩
  simp only [acceptOpkGdh2ShadowB, acceptOpkGdhCoreShadowB, letV, bindV, caseOptV]
  refine supp_bind _ _ _ fun _ => supp_ite _ _ _ _
    (supp_ret _ _ (by simpa [Expr.eval, v_eval_cons'] using hInv))
    (supp_ite _ _ _ _
      (supp_ret _ _ (by simpa [Expr.eval, v_eval_cons'] using hInv))
      (supp_bind _ _ _ fun _ => supp_ite _ _ _ _
        (supp_ret _ _ (by simpa [Expr.eval, v_eval_cons'] using hInv))
        (supp_caseOpt _ _ _ _
          (supp_ret _ _ (by simpa [Expr.eval, v_eval_cons'] using hInv))
          fun _ => supp_caseOpt _ _ _ _
            (supp_ret _ _ (by simpa [Expr.eval, v_eval_cons'] using hInv))
            fun _ => supp_caseOpt _ _ _ _
              (supp_ret _ _ (by simpa [Expr.eval, v_eval_cons'] using hInv))
              fun _ => supp_ite _ _ _ _
                (supp_ret _ _ (by simpa [Expr.eval, v_eval_cons'] using hInv))
                (supp_bind _ _ _ fun _ => supp_bind _ _ _ fun _ =>
                  supp_bind _ _ _ fun _ => supp_bind _ _ _ fun _ =>
                  supp_ite _ _ _ _
                    (supp_bind _ _ _ fun _ => supp_ite _ _ _ _
                      (supp_ret _ _ (by simpa [Expr.eval, v_eval_cons'] using hInv))
                      (supp_caseOpt _ _ _ _
                        (supp_ret _ _ (by simpa [Expr.eval, v_eval_cons'] using hInv))
                        fun _ => supp_bind _ _ _ fun _ => supp_bind _ _ _ fun _ =>
                          supp_bind _ _ _ fun _ => supp_bind _ _ _ fun _ =>
                          supp_bind _ _ _ fun _ => supp_bind _ _ _ fun _ =>
                          supp_bind _ _ _ fun _ => by
                            intro r hr
                            simp only [Comp.eval, mem_support_bind_iff, support_pure,
                              Set.mem_singleton_iff, Expr.eval, v_eval_cons', v_zero_eval'] at hr
                            obtain ⟨accRes, hacc, rfl⟩ := hr
                            exact finishAcceptGdhC_pres P S f.kOn _ _ true _ _ _ _ _ _ _ _ _ _
                              (by simp [v_eval_cons', hb])
                              (by simpa [v_eval_cons'] using hInv)
                              (hopkMap _ (by simpa [v_eval_cons', hb] using hInv) _)
                              accRes hacc))
                    (supp_bind _ _ _ fun _ => supp_bind _ _ _ fun _ => supp_ite _ _ _ _
                      (supp_ret _ _ (by simpa [Expr.eval, v_eval_cons'] using hInv))
                      (supp_caseOpt _ _ _ _
                        (supp_ret _ _ (by simpa [Expr.eval, v_eval_cons'] using hInv))
                        fun _ => supp_bind _ _ _ fun _ => supp_bind _ _ _ fun _ =>
                          supp_bind _ _ _ fun _ => supp_bind _ _ _ fun _ =>
                          supp_bind _ _ _ fun _ => supp_bind _ _ _ fun _ =>
                          supp_bind _ _ _ fun _ => by
                            intro r hr
                            simp only [Comp.eval, mem_support_bind_iff, support_pure,
                              Set.mem_singleton_iff, Expr.eval, v_eval_cons', v_zero_eval'] at hr
                            obtain ⟨accRes, hacc, rfl⟩ := hr
                            exact finishAcceptGdhC_pres P S f.kOn _ _ true _ _ _ _ _ _ _ _ _ _
                              (by simp [v_eval_cons', hb])
                              (by simpa [v_eval_cons'] using hInv)
                              (hopkMap _ (by simpa [v_eval_cons', hb] using hInv) _)
                              accRes hacc))))))

theorem acceptNoOpkGdhShadowB_pres (P : Primitives) (S : Setup) (f : KeyIndKFuels)
    {Γ₂ Γ₃ Γ₄ Γ₅ Δ : List PT}
    [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ]
    (sm : Var Γ₂ simTy) (bSt : Var Γ₃ keyIndStateTy)
    (fgSh : Var Γ₅ fgSessCtrTy) (x : Var Γ₄ accQTy) (env : Env Δ)
    (hb : (v bSt).eval env = ((v sm).eval env).1)
    (hInv : SimBaseInv P ((v sm).eval env)) :
    ∀ r ∈ support ((acceptNoOpkGdhShadowB S f sm bSt fgSh x).eval env),
      SimBaseInv P r.2.1 := by
  simp only [acceptNoOpkGdhShadowB, letV, bindV, caseOptV]
  refine supp_ite _ _ _ _
    (supp_ret _ _ (by simpa [Expr.eval, v_eval_cons'] using hInv))
    (supp_ite _ _ _ _
      (supp_ret _ _ (by simpa [Expr.eval, v_eval_cons'] using hInv))
      (supp_bind _ _ _ fun _ => supp_ite _ _ _ _
        (supp_ret _ _ (by simpa [Expr.eval, v_eval_cons'] using hInv))
        (supp_caseOpt _ _ _ _
          (supp_ret _ _ (by simpa [Expr.eval, v_eval_cons'] using hInv))
          fun _ => supp_caseOpt _ _ _ _
            (supp_ret _ _ (by simpa [Expr.eval, v_eval_cons'] using hInv))
            fun _ => supp_bind _ _ _ fun _ => supp_bind _ _ _ fun _ =>
              supp_bind _ _ _ fun _ => supp_bind _ _ _ fun _ =>
              supp_bind _ _ _ fun _ => supp_ite _ _ _ _
                (supp_ret _ _ (by simpa [Expr.eval, v_eval_cons'] using hInv))
                (supp_caseOpt _ _ _ _
                  (supp_ret _ _ (by simpa [Expr.eval, v_eval_cons'] using hInv))
                  fun _ => supp_bind _ _ _ fun _ => supp_bind _ _ _ fun _ =>
                    supp_bind _ _ _ fun _ => supp_bind _ _ _ fun _ =>
                    supp_bind _ _ _ fun _ => supp_bind _ _ _ fun _ => by
                      intro r hr
                      simp only [Comp.eval, mem_support_bind_iff, support_pure,
                        Set.mem_singleton_iff, Expr.eval, v_eval_cons', v_zero_eval'] at hr
                      obtain ⟨accRes, hacc, rfl⟩ := hr
                      exact finishAcceptGdhC_pres P S f.kOn _ _ false _ _ _ _ _ _ _ _ _ _
                        (by simp [v_eval_cons', hb])
                        (by simpa [v_eval_cons'] using hInv)
                        (by simpa [stOpks, Expr.eval, v_eval_cons', hb] using hInv.2.2.1)
                        accRes hacc))))

private def resetSmA (b0 : (embedTy keyIndStateTy).denote)
    (p0 : (embedTy (.list (.prod (B 32) (B 32)))).denote)
    (m : (embedTy simTy).denote) : (embedTy simTy).denote :=
  (b0, (m.2.1, (m.2.2.1, (m.2.2.2.1, p0))))

private def resetSh (b0 : (embedTy keyIndStateTy).denote)
    (p0 : (embedTy (.list (.prod (B 32) (B 32)))).denote)
    (s : simShadowAtomicTy.denote) : simShadowAtomicTy.denote :=
  (resetSmA b0 p0 s.1, s.2)

private theorem roParsedShadowAtomicC_reset {ι : Type} {T : OracleSpec ι}
    {A : Computational.Proofs.SignalPqxdh.AtomicLift.AtomicIface T}
    (gl : KeyIndGapDhK.GdhAtomicLift A) (f : KeyIndKFuels)
    (b0 : (embedTy keyIndStateTy).denote)
    (p0 : (embedTy (.list (.prod (B 32) (B 32)))).denote)
    (sK : simShadowAtomicTy.denote) (sec : (PB 192).denote) :
    (roParsedShadowAtomicC gl f).eval (.cons (resetSh b0 p0 sK) (.cons sec .nil)) =
      Prod.map id (resetSh b0 p0) <$>
        (roParsedShadowAtomicC gl f).eval (.cons sK (.cons sec .nil)) := by
  have hRaw : ∀ dk m sec,
      (mapExpr KeyIndGapDhK.rawMissRespSimE).eval (.cons dk (.cons (resetSmA b0 p0 m) (.cons sec .nil))) =
      (((mapExpr KeyIndGapDhK.rawMissRespSimE).eval (.cons dk (.cons m (.cons sec .nil)))).1,
        resetSmA b0 p0 ((mapExpr KeyIndGapDhK.rawMissRespSimE).eval (.cons dk (.cons m (.cons sec .nil)))).2) :=
    fun _ _ _ => rfl
  have hHit : ∀ dk m sec,
      (mapExpr KeyIndGapDhK.roHitRespSimE).eval (.cons dk (.cons (resetSmA b0 p0 m) (.cons sec .nil))) =
      (((mapExpr KeyIndGapDhK.roHitRespSimE).eval (.cons dk (.cons m (.cons sec .nil)))).1,
        resetSmA b0 p0 ((mapExpr KeyIndGapDhK.roHitRespSimE).eval (.cons dk (.cons m (.cons sec .nil)))).2) :=
    fun _ _ _ => rfl
  have hPM : ∀ dk pk m sec,
      (mapExpr KeyIndGapDhK.parsedMissRespSimE).eval
        (.cons dk (.cons pk (.cons (resetSmA b0 p0 m) (.cons sec .nil)))) =
      (((mapExpr KeyIndGapDhK.parsedMissRespSimE).eval (.cons dk (.cons pk (.cons m (.cons sec .nil))))).1,
        resetSmA b0 p0 ((mapExpr KeyIndGapDhK.parsedMissRespSimE).eval
          (.cons dk (.cons pk (.cons m (.cons sec .nil))))).2) :=
    fun _ _ _ _ => rfl
  simp only [roParsedShadowAtomicC, Comp.eval]
  have hc : ∀ (e : Expr pqAtomicOps [simShadowAtomicTy, PB 192] .bool),
      (∀ s s' : simShadowAtomicTy.denote, e.eval (.cons s (.cons sec .nil)) =
        e.eval (.cons s' (.cons sec .nil))) →
      e.eval (.cons (resetSh b0 p0 sK) (.cons sec .nil)) = e.eval (.cons sK (.cons sec .nil)) :=
    fun e he => he _ _
  rw [hc _ (fun _ _ => rfl), hc _ (fun _ _ => rfl), hc _ (fun _ _ => rfl)]
  split_ifs
  · rcases sK with ⟨m, rest⟩
    exact roRawFallback_liftG gl f (resetSmA b0 p0) hRaw hHit m rest sec
  · simp only [runAt1_eval', runAt3_eval, Expr.eval, Env.get, Expr.v0, Expr.v1,
      Expr.v2, map_bind]
    rcases sK with ⟨m, rest⟩
    exact bind_congr fun pack =>
      roParsedPostPos_liftG gl f (resetSmA b0 p0) hHit hPM pack m rest sec
  · simp only [runAt1_eval', runAt3_eval, Expr.eval, Env.get, Expr.v0, Expr.v1,
      Expr.v2, map_bind]
    rcases sK with ⟨m, rest⟩
    exact bind_congr fun pack =>
      roParsedPostPos_liftG gl f (resetSmA b0 p0) hHit hPM pack m rest sec
  · rcases sK with ⟨m, rest⟩
    exact roRawFallback_liftG gl f (resetSmA b0 p0) hRaw hHit m rest sec

theorem roParsedShadowAtomicC_pres (P : Primitives) {ι : Type} {T : OracleSpec ι}
    {A : Computational.Proofs.SignalPqxdh.AtomicLift.AtomicIface T}
    (gl : KeyIndGapDhK.GdhAtomicLift A) (f : KeyIndKFuels)
    (smA : (embedTy simTy).denote) (rest : fgShadowAtomicTy.denote) (sec : (PB 192).denote)
    (hInv : SimBaseInv P (projVal simTy smA)) :
    ∀ out ∈ support ((roParsedShadowAtomicC gl f).eval (.cons (smA, rest) (.cons sec .nil))),
      SimBaseInv P (projVal simTy out.2.1) := by
  rcases smA with ⟨b0, fg0, raw0, log0, p0⟩
  have hFrame := roParsedShadowAtomicC_reset gl f b0 p0 ((b0, fg0, raw0, log0, p0), rest) sec
  have hId : resetSh b0 p0 ((b0, fg0, raw0, log0, p0), rest) = ((b0, fg0, raw0, log0, p0), rest) := rfl
  rw [hId] at hFrame
  intro out hout
  rw [hFrame, support_map, Set.mem_image] at hout
  obtain ⟨y, _, hy⟩ := hout
  have hout1 : out.2.1 = resetSmA b0 p0 y.2.1 := (congrArg (fun p => p.2.1) hy).symm
  show BaseKeysInv P (projVal keyIndStateTy out.2.1.1)
    (projVal (.list (.prod (B 32) (B 32))) out.2.1.2.2.2.2)
  rw [hout1]
  exact hInv

theorem gdhKindInitPrinLeg_pres (P : Primitives) (K : ℕ)
    (sA : gdh1KeyActiveStateTy.denote) (u : ℕ) (hInv : GdhActiveBaseInv P sA) :
    ∀ r ∈ support (simulateQ (primElimL sigAndDdhSpec P)
        ((gdhKindInitPrinLeg K).eval (.cons sA (.cons u .nil)))),
      GdhActiveBaseInv P r.2 := by
  simp only [gdhKindInitPrinLeg, initPrin1KeyActiveGdhB, letV, bindV, Comp.eval, pure_bind]
  split_ifs
  · intro r hr
    simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff, Expr.eval,
      v_eval_cons', v_zero_eval'] at hr
    subst hr; exact hInv
  · rw [simulateQ_bind]
    refine mem_support_bind_forall fun sk0 => ?_
    rw [simulateQ_bind, liftGdhComp_eval, gPrim_eval, simulateQ_primElimL_liftGdhToSign,
      simulateQ_primElimL_embedPrim, qX25519Base_primElim0, embedPrim_pure',
      liftGdhToSign_pure, pure_bind]
    intro r hr
    simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff, peMk, stUpd, smUpd, smMk, stMk,
      stPrin, stSpks, stOpks, smPows, paUp, Expr.eval, v_eval_cons', v_zero_eval'] at hr
    subst hr
    refine ⟨hInv.1, hInv.2.1, hInv.2.2.1, ?_, hInv.2.2.2.2.1, hInv.2.2.2.2.2.1, hInv.2.2.2.2.2.2⟩
    intro kv hkv
    simp only [List.mem_cons] at hkv
    rcases hkv with rfl | hmem
    · dsimp only []
      split_ifs
      · exact hInv.2.2.1
      · exact ⟨sk0, rfl⟩
    · exact hInv.2.2.2.1 kv hmem

theorem genSpkGdhActiveB_pres (P : Primitives) (K : ℕ)
    {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ]
    (pa : Var Γ₁ paramsTy) (sm : Var Γ₂ simTy) (bSt : Var Γ₃ keyIndStateTy)
    (x : Var Γ₄ (.prod .nat .nat)) (env : Env Δ)
    (hb : (v bSt).eval env = ((v sm).eval env).1)
    (hV : ∃ v0, ((paV (v pa)).eval env) = P.x25519Base v0)
    (hInv : SimBaseInv P ((v sm).eval env)) :
    ∀ r ∈ support (simulateQ (primElimL gapDhOracleSpec P)
        ((genSpkGdhActiveB K pa sm bSt x).eval env)),
      SimBaseInv P r.2 := by
  simp only [genSpkGdhActiveB, letV, bindV, caseOptV, Comp.eval]
  split_ifs
  · intro r hr
    simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff, Expr.eval] at hr
    subst hr; exact hInv
  · cases (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.eFind K _ _).eval env with
    | none =>
      intro r hr
      simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff, Expr.eval] at hr
      subst hr; exact hInv
    | some ue =>
      simp only [pure_bind, simulateQ_bind]
      refine mem_support_bind_forall fun spkSkRaw => ?_
      rw [gPrim_eval, simulateQ_primElimL_embedPrim, qX25519Base_primElim0, embedPrim_pure',
        pure_bind]
      refine mem_support_bind_forall fun _ => mem_support_bind_forall fun _ =>
        mem_support_bind_forall fun _ => mem_support_bind_forall fun _ =>
        mem_support_bind_forall fun _ => mem_support_bind_forall fun _ => ?_
      intro r hr
      simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff, sbMk, stUpd, smUpd, smMk,
        stMk, stPrin, stSpks, stOpks, smPows, Expr.eval, v_eval_cons', v_zero_eval', hb] at hr
      subst hr
      refine ⟨hInv.1, ?_, hInv.2.2.1, hInv.2.2.2⟩
      intro kv hkv
      simp only [List.mem_cons] at hkv
      rcases hkv with rfl | hmem
      · simp only [paV, Expr.eval, v_eval_cons']
        split_ifs
        · exact by simpa [paV, Expr.eval] using hV
        · exact ⟨spkSkRaw, rfl⟩
      · exact hInv.2.1 kv hmem

theorem gdhKindGenSpkLeg_pres (P : Primitives) (K : ℕ)
    (sA : gdh1KeyActiveStateTy.denote) (x : (Ty.prod .nat .nat : PT).denote)
    (hInv : GdhActiveBaseInv P sA) :
    ∀ r ∈ support (simulateQ (primElimL sigAndDdhSpec P)
        ((gdhKindGenSpkLeg K).eval (.cons sA (.cons x .nil)))),
      GdhActiveBaseInv P r.2 := by
  simp only [gdhKindGenSpkLeg, genSpk1KeyActiveGdhB, letV, bindV, caseOptV, Comp.eval, pure_bind]
  split_ifs with hMatch hDup
  · intro r hr
    simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff, Expr.eval,
      v_eval_cons', v_zero_eval'] at hr
    subst hr; exact hInv
  · split
    · intro r hr
      simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff, Expr.eval,
        v_eval_cons', v_zero_eval'] at hr
      subst hr; exact hInv
    · split_ifs
      · intro r hr
        simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff, Expr.eval,
          v_eval_cons', v_zero_eval'] at hr
        subst hr; exact hInv
      · simp only [simulateQ_bind]
        refine mem_support_bind_forall fun spkSkRaw => ?_
        rw [liftGdhComp_eval, gPrim_eval, simulateQ_primElimL_liftGdhToSign,
          simulateQ_primElimL_embedPrim, qX25519Base_primElim0, embedPrim_pure',
          liftGdhToSign_pure, pure_bind]
        refine mem_support_bind_forall fun _ => mem_support_bind_forall fun _ =>
          mem_support_bind_forall fun _ => mem_support_bind_forall fun _ => ?_
        intro r hr
        simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff, sbMk, stUpd, smUpd, smMk,
          stMk, stPrin, stSpks, stOpks, smPows, paV, Expr.eval, v_eval_cons', v_zero_eval'] at hr
        subst hr
        refine ⟨hInv.1, hInv.2.1, hInv.2.2.1, hInv.2.2.2.1, ?_, hInv.2.2.2.2.2.1,
          hInv.2.2.2.2.2.2⟩
        intro kv hkv
        simp only [List.mem_cons] at hkv
        rcases hkv with rfl | hmem
        · dsimp only []
          split_ifs
          · exact hInv.2.1
          · exact ⟨spkSkRaw, rfl⟩
        · exact hInv.2.2.2.2.1 kv hmem
  · rw [simulateQ_bind, liftGdhComp_eval, simulateQ_primElimL_liftGdhToSign]
    intro r hr
    rw [mem_support_bind_iff] at hr
    obtain ⟨res, hres, hr'⟩ := hr
    simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff, Expr.eval,
      v_eval_cons', v_zero_eval'] at hr'
    subst hr'
    have hsm := genSpkGdhActiveB_pres P K .zero .zero .zero (.succ .zero) _ rfl
      (by simpa [paV, Expr.eval, v_eval_cons', v_zero_eval'] using hInv.2.1)
      (by simpa [Expr.eval, v_eval_cons', v_zero_eval'] using hInv.2.2.2)
      res (liftGdhToSign_support_mem hres)
    exact ⟨hInv.1, hInv.2.1, hInv.2.2.1, hsm⟩

theorem gdhKindGenOpkLeg_pres (P : Primitives) (K : ℕ)
    (sA : gdh1KeyActiveStateTy.denote) (x : (Ty.prod .nat (.prod .nat .nat) : PT).denote)
    (hInv : GdhActiveBaseInv P sA) :
    ∀ r ∈ support (simulateQ (primElimL sigAndDdhSpec P)
        ((gdhKindGenOpkLeg K).eval (.cons sA (.cons x .nil)))),
      GdhActiveBaseInv P r.2 := by
  simp only [gdhKindGenOpkLeg, genOpkActiveGdhB, letV, bindV, Comp.eval, pure_bind]
  split_ifs
  · intro r hr
    simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff, Expr.eval,
      v_eval_cons', v_zero_eval'] at hr
    subst hr; exact hInv
  · simp only [simulateQ_bind]
    refine mem_support_bind_forall fun opkSkRaw => ?_
    rw [liftGdhComp_eval, gPrim_eval, simulateQ_primElimL_liftGdhToSign,
      simulateQ_primElimL_embedPrim, qX25519Base_primElim0, embedPrim_pure',
      liftGdhToSign_pure, pure_bind]
    intro r hr
    simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff, oeMk, stUpd, smUpd, smMk, stMk,
      stPrin, stSpks, stOpks, smPows, paV, Expr.eval, v_eval_cons', v_zero_eval'] at hr
    subst hr
    refine ⟨hInv.1, hInv.2.1, hInv.2.2.1, hInv.2.2.2.1, hInv.2.2.2.2.1, ?_, hInv.2.2.2.2.2.2⟩
    intro kv hkv
    simp only [List.mem_cons] at hkv
    rcases hkv with rfl | hmem
    · dsimp only []
      split_ifs
      · exact hInv.2.1
      · exact ⟨opkSkRaw, rfl⟩
    · exact hInv.2.2.2.2.2.1 kv hmem

theorem gdhWrapDelegNoFgLeg_pres (P : Primitives) {qPayTy : PT}
    (gdhBody : Var [params2Ty, paramsTy, gdh1KeyStateTy, gdh1KeyActiveStateTy, qPayTy] params2Ty →
      Var [simTy, params2Ty, paramsTy, gdh1KeyStateTy, gdh1KeyActiveStateTy, qPayTy] simTy →
      Var [keyIndStateTy, simTy, params2Ty, paramsTy, gdh1KeyStateTy,
        gdh1KeyActiveStateTy, qPayTy] keyIndStateTy →
      Var [gdh1KeyActiveStateTy, qPayTy] qPayTy →
      Comp pqxdhOps pqGapDhIface
        [keyIndStateTy, simTy, params2Ty, paramsTy, gdh1KeyStateTy, gdh1KeyActiveStateTy, qPayTy]
        (.prod keyIndRespTy gdhState2Ty))
    (hBody : ∀ (b : keyIndStateTy.denote) (s : simTy.denote) (p2 : params2Ty.denote)
      (p : paramsTy.denote) (g : gdh1KeyStateTy.denote) (sA : gdh1KeyActiveStateTy.denote)
      (q : qPayTy.denote),
      b = s.1 → SimBaseInv P s →
      ∀ r ∈ support (simulateQ (primElimL gapDhOracleSpec P)
          ((gdhBody .zero .zero .zero (.succ .zero)).eval
            (.cons b (.cons s (.cons p2 (.cons p (.cons g (.cons sA (.cons q .nil))))))))),
        SimBaseInv P r.2.2)
    (sA : gdh1KeyActiveStateTy.denote) (q : qPayTy.denote) (hInv : GdhActiveBaseInv P sA) :
    ∀ r ∈ support (simulateQ (primElimL sigAndDdhSpec P)
        ((gdhWrapDelegNoFgLeg gdhBody).eval (.cons sA (.cons q .nil)))),
      GdhActiveBaseInv P r.2 := by
  simp only [gdhWrapDelegNoFgLeg, letV, bindV, Comp.eval, pure_bind, simulateQ_bind,
    liftGdhComp_eval, simulateQ_primElimL_liftGdhToSign]
  intro r hr
  rw [mem_support_bind_iff] at hr
  obtain ⟨res, hres, hr'⟩ := hr
  simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff, Expr.eval,
    v_eval_cons', v_zero_eval'] at hr'
  subst hr'
  exact ⟨hInv.1, hInv.2.1, hInv.2.2.1,
    hBody _ _ _ _ _ _ _ rfl hInv.2.2.2 res (liftGdhToSign_support_mem hres)⟩

end BaseInv

/-! ## Arm refinement -/

section Arms

variable (P : Primitives) (S : Setup)

/-- An arm of the hoisted handler refines the unhoisted one up to `CoinDropRel` and `liftKGR`,
while preserving `GdhKindBaseInv` on the unhoisted execution. -/
@[expose] def ArmRefG {A : Ty pqAtomicSig}
    (c c' : Comp pqAtomicOps _root_.ReductionDsl.pqSigAndDdhIface
      [A, gdh1KeyActiveKindStateTy, (pqKeyIndCodec S).Q]
      (.prod (pqKeyIndCodec S).R gdh1KeyActiveKindStateTy)) : Prop :=
  ∀ a sK q, GdhKindBaseInv P sK →
    CoinDropRel
      (simulateQ (primElimL sigAndDdhSpec P)
        (c'.eval (.cons a (.cons (liftKG P sK) (.cons q .nil)))))
      (liftKGR P S <$> simulateQ (primElimL sigAndDdhSpec P)
        (c.eval (.cons a (.cons sK (.cons q .nil))))) ∧
    ∀ p ∈ support (simulateQ (primElimL sigAndDdhSpec P)
        (c.eval (.cons a (.cons sK (.cons q .nil))))),
      GdhKindBaseInv P p.2

theorem noFgArm_ref_under {A : Ty pqAtomicSig} {Pt : PT}
    (payE : Expr pqAtomicOps [A, gdh1KeyActiveKindStateTy, (pqKeyIndCodec S).Q] (embedTy Pt))
    (leg legH : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface
      [gdh1KeyActiveStateTy, Pt] (.prod keyIndRespTy gdh1KeyActiveStateTy))
    (hU : leg.queries tlSigDdhKeyInd.unsupportedW (fun _ => 0) = 0)
    (hUH : legH.queries tlSigDdhKeyInd.unsupportedW (fun _ => 0) = 0)
    (hLeg : ∀ sA x, GdhActiveBaseInv P sA →
      simulateQ (primElimL sigAndDdhSpec P) (legH.eval (.cons (liftAS P sA) (.cons x .nil))) =
        liftNR P <$> simulateQ (primElimL sigAndDdhSpec P) (leg.eval (.cons sA (.cons x .nil))))
    (hPres : ∀ sA x, GdhActiveBaseInv P sA →
      ∀ r ∈ support (simulateQ (primElimL sigAndDdhSpec P) (leg.eval (.cons sA (.cons x .nil)))),
        GdhActiveBaseInv P r.2)
    (hPay : ∀ a sK q, payE.eval (.cons a (.cons (liftKG P sK) (.cons q .nil))) =
      payE.eval (.cons a (.cons sK (.cons q .nil)))) :
    ArmRefG P S (liftSigDdhNoFgArm S payE leg) (liftSigDdhNoFgArm S payE legH) := by
  intro a sK q hInv
  obtain ⟨stL, sh, rfl⟩ := exists_embed sK
  rw [gdhKindBaseInv_embed] at hInv
  have hp : payE.eval (.cons a (.cons (embedVal gdh1KeyActiveStateTy stL, sh) (.cons q .nil))) =
      embedVal Pt (projVal Pt
        (payE.eval (.cons a (.cons (embedVal gdh1KeyActiveStateTy stL, sh) (.cons q .nil))))) :=
    (embedVal_projVal _ _).symm
  have hp' := (hPay a _ q).trans hp
  rw [liftKG_embed] at hp'
  rw [liftKG_embed, noFgArm_eval S payE legH hUH a _ sh q _ hp',
    noFgArm_eval S payE leg hU a stL sh q _ hp, simulateQ_map, simulateQ_map]
  refine ⟨?_, ?_⟩
  · refine CoinDropRel.of_eq ?_
    rw [hLeg stL _ hInv, Functor.map_map, Functor.map_map]
    congr 1; funext r
    simp only [liftKGR, liftNR, Prod.map, id]
    rw [liftKG_embed]
  · intro p hp0
    rw [support_map, Set.mem_image] at hp0
    obtain ⟨r, hr, rfl⟩ := hp0
    rw [gdhKindBaseInv_embed]
    exact hPres stL _ hInv r hr

theorem noFgArm_ref {A : Ty pqAtomicSig} {Pt : PT}
    (payE : Expr pqAtomicOps [A, gdh1KeyActiveKindStateTy, (pqKeyIndCodec S).Q] (embedTy Pt))
    (leg : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface
      [gdh1KeyActiveStateTy, Pt] (.prod keyIndRespTy gdh1KeyActiveStateTy))
    (hUnsup : leg.queries tlSigDdhKeyInd.unsupportedW (fun _ => 0) = 0)
    (hLeg : ∀ sA x, leg.eval (.cons (liftAS P sA) (.cons x .nil)) =
      liftNR P <$> leg.eval (.cons sA (.cons x .nil)))
    (hPres : ∀ sA x, GdhActiveBaseInv P sA →
      ∀ r ∈ support (simulateQ (primElimL sigAndDdhSpec P) (leg.eval (.cons sA (.cons x .nil)))),
        GdhActiveBaseInv P r.2)
    (hPay : ∀ a sK q, payE.eval (.cons a (.cons (liftKG P sK) (.cons q .nil))) =
      payE.eval (.cons a (.cons sK (.cons q .nil)))) :
    ArmRefG P S (liftSigDdhNoFgArm S payE leg) (liftSigDdhNoFgArm S payE leg) :=
  noFgArm_ref_under P S payE leg leg hUnsup hUnsup
    (fun sA x _ => by rw [hLeg, simulateQ_map]) hPres hPay

theorem sessArm_ref {A : Ty pqAtomicSig} {Pt : PT}
    (payE : Expr pqAtomicOps [A, gdh1KeyActiveKindStateTy, (pqKeyIndCodec S).Q] (embedTy Pt))
    (leg legH : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface
      [.prod gdh1KeyActiveStateTy fgSessCtrTy, Pt] sessOutTy)
    (hU : leg.queries tlSigDdhKeyInd.unsupportedW (fun _ => 0) = 0)
    (hUH : legH.queries tlSigDdhKeyInd.unsupportedW (fun _ => 0) = 0)
    (hRef : ∀ st fg x, GdhActiveBaseInv P st →
      CoinDropRel
        (simulateQ (primElimL sigAndDdhSpec P) (legH.eval (.cons (liftAS P st, fg) (.cons x .nil))))
        (liftAR P <$> simulateQ (primElimL sigAndDdhSpec P)
          (leg.eval (.cons (st, fg) (.cons x .nil)))))
    (hPres : ∀ st fg x, GdhActiveBaseInv P st →
      ∀ r ∈ support (simulateQ (primElimL sigAndDdhSpec P)
          (leg.eval (.cons (st, fg) (.cons x .nil)))),
        GdhActiveBaseInv P r.2.1)
    (hPay : ∀ a sK q, payE.eval (.cons a (.cons (liftKG P sK) (.cons q .nil))) =
      payE.eval (.cons a (.cons sK (.cons q .nil)))) :
    ArmRefG P S (liftSigDdhSessArm S payE leg) (liftSigDdhSessArm S payE legH) := by
  intro a sK q hInv
  obtain ⟨stL, sh, rfl⟩ := exists_embed sK
  rw [gdhKindBaseInv_embed] at hInv
  have hp : payE.eval (.cons a (.cons (embedVal gdh1KeyActiveStateTy stL, sh) (.cons q .nil))) =
      embedVal Pt (projVal Pt
        (payE.eval (.cons a (.cons (embedVal gdh1KeyActiveStateTy stL, sh) (.cons q .nil))))) :=
    (embedVal_projVal _ _).symm
  have hp' := (hPay a _ q).trans hp
  rw [liftKG_embed] at hp'
  have hSc : (sh.1, sh.2.1) = embedVal fgSessCtrTy (projVal fgSessCtrTy (sh.1, sh.2.1)) :=
    (embedVal_projVal fgSessCtrTy (sh.1, sh.2.1)).symm
  rw [liftKG_embed, sessArm_eval S payE legH hUH a _ _ sh hSc q _ hp',
    sessArm_eval S payE leg hU a stL _ sh hSc q _ hp, simulateQ_map, simulateQ_map]
  refine ⟨?_, ?_⟩
  · have hm := (hRef stL (projVal fgSessCtrTy (sh.1, sh.2.1))
        (projVal Pt (payE.eval (.cons a (.cons (embedVal gdh1KeyActiveStateTy stL, sh) (.cons q .nil)))))
        hInv).map (fun r => (embedVal keyIndRespTy r.1,
        (embedVal gdh1KeyActiveStateTy r.2.1,
          ((embedVal fgSessCtrTy r.2.2).1, ((embedVal fgSessCtrTy r.2.2).2, sh.2.2)))))
    simp only [Functor.map_map] at hm ⊢
    convert hm using 2
    funext r
    simp only [liftKGR, liftAR, Prod.map, id]
    rw [liftKG_embed]
  · intro p hp0
    rw [support_map, Set.mem_image] at hp0
    obtain ⟨r, hr, rfl⟩ := hp0
    rw [gdhKindBaseInv_embed]
    exact hPres stL _ _ hInv r hr

theorem roArm_ref (f : KeyIndKFuels) :
    ArmRefG P S (gdhKindRoArm S f) (gdhKindRoArm S f) := by
  intro a sK q hInv
  rcases sK with ⟨⟨⟨⟨pa, sm⟩, sigB⟩, rest⟩, sh⟩
  have h := roParsedShadowAtomicC_lift P gdhLift1Key f (sm, sh) a
  simp only [gdhKindRoArm, Comp.eval, runAt2_eval, Expr.eval, Env.get, Expr.v0, Expr.v1, Expr.v2]
  refine ⟨?_, ?_⟩
  · refine CoinDropRel.of_eq ?_
    change simulateQ _ ((roParsedShadowAtomicC gdhLift1Key f).eval
        (.cons (liftSh P (sm, sh)) (.cons a .nil)) >>= _) = _
    rw [h, bind_map_left, simulateQ_bind, simulateQ_bind, map_bind]
    refine bind_congr fun out => ?_
    simp only [simulateQ_pure, map_pure]
    rfl
  · intro p hp0
    have hp1 := mem_support_simulateQ _ _ hp0
    rw [mem_support_bind_iff] at hp1
    obtain ⟨out, hout, hp2⟩ := hp1
    simp only [support_pure, Set.mem_singleton_iff] at hp2
    subst hp2
    have hsm := roParsedShadowAtomicC_pres P gdhLift1Key f sm sh a hInv.2.2.2 out hout
    exact ⟨hInv.1, hInv.2.1, hInv.2.2.1, hsm⟩

theorem noneArm_ref :
    ArmRefG P S (A := .unit) (.ret (.pair atomicRNoneE .v1))
      (.ret (.pair atomicRNoneE .v1)) := by
  intro a sK q hInv
  simp only [Comp.eval, simulateQ_pure, map_pure]
  refine ⟨.refl _, ?_⟩
  intro p hp
  simp only [support_pure, Set.mem_singleton_iff, Expr.eval, Env.get, Expr.v1] at hp
  exact hp ▸ hInv

/-- 14-way dispatch preserves arm refinement and `GdhKindBaseInv`. -/
theorem dispatch_ref
    {a1 a1' : Comp pqAtomicOps _root_.ReductionDsl.pqSigAndDdhIface [_, gdh1KeyActiveKindStateTy, (pqKeyIndCodec S).Q] _}
    {a2 a2' : Comp pqAtomicOps _root_.ReductionDsl.pqSigAndDdhIface [_, gdh1KeyActiveKindStateTy, (pqKeyIndCodec S).Q] _}
    {a3 a3' : Comp pqAtomicOps _root_.ReductionDsl.pqSigAndDdhIface [_, gdh1KeyActiveKindStateTy, (pqKeyIndCodec S).Q] _}
    {a4 a4' : Comp pqAtomicOps _root_.ReductionDsl.pqSigAndDdhIface [_, gdh1KeyActiveKindStateTy, (pqKeyIndCodec S).Q] _}
    {a5 a5' : Comp pqAtomicOps _root_.ReductionDsl.pqSigAndDdhIface [_, gdh1KeyActiveKindStateTy, (pqKeyIndCodec S).Q] _}
    {a6 a6' : Comp pqAtomicOps _root_.ReductionDsl.pqSigAndDdhIface [_, gdh1KeyActiveKindStateTy, (pqKeyIndCodec S).Q] _}
    {a7 a7' : Comp pqAtomicOps _root_.ReductionDsl.pqSigAndDdhIface [_, gdh1KeyActiveKindStateTy, (pqKeyIndCodec S).Q] _}
    {a8 a8' : Comp pqAtomicOps _root_.ReductionDsl.pqSigAndDdhIface [_, gdh1KeyActiveKindStateTy, (pqKeyIndCodec S).Q] _}
    {a9 a9' : Comp pqAtomicOps _root_.ReductionDsl.pqSigAndDdhIface [_, gdh1KeyActiveKindStateTy, (pqKeyIndCodec S).Q] _}
    {a10 a10' : Comp pqAtomicOps _root_.ReductionDsl.pqSigAndDdhIface [_, gdh1KeyActiveKindStateTy, (pqKeyIndCodec S).Q] _}
    {a11 a11' : Comp pqAtomicOps _root_.ReductionDsl.pqSigAndDdhIface [_, gdh1KeyActiveKindStateTy, (pqKeyIndCodec S).Q] _}
    {a12 a12' : Comp pqAtomicOps _root_.ReductionDsl.pqSigAndDdhIface [_, gdh1KeyActiveKindStateTy, (pqKeyIndCodec S).Q] _}
    {a13 a13' : Comp pqAtomicOps _root_.ReductionDsl.pqSigAndDdhIface [_, gdh1KeyActiveKindStateTy, (pqKeyIndCodec S).Q] _}
    {a14 a14' : Comp pqAtomicOps _root_.ReductionDsl.pqSigAndDdhIface [_, gdh1KeyActiveKindStateTy, (pqKeyIndCodec S).Q] _}
    (h1 : ArmRefG P S a1 a1') (h2 : ArmRefG P S a2 a2') (h3 : ArmRefG P S a3 a3')
    (h4 : ArmRefG P S a4 a4') (h5 : ArmRefG P S a5 a5') (h6 : ArmRefG P S a6 a6')
    (h7 : ArmRefG P S a7 a7') (h8 : ArmRefG P S a8 a8') (h9 : ArmRefG P S a9 a9')
    (h10 : ArmRefG P S a10 a10') (h11 : ArmRefG P S a11 a11') (h12 : ArmRefG P S a12 a12')
    (h13 : ArmRefG P S a13 a13') (h14 : ArmRefG P S a14 a14')
    (sK : gdh1KeyActiveKindStateTy.denote) (t : KeyIndQuery S) (hInv : GdhKindBaseInv P sK) :
    CoinDropRel
      (simulateQ (primElimL sigAndDdhSpec P)
        ((dispatchKeyIndQ S .v1 a1' a2' a3' a4' a5' a6' a7' a8' a9' a10' a11' a12' a13' a14').eval
          (.cons (liftKG P sK) (.cons ((pqKeyIndCodec S).qenc t) .nil))))
      (liftKGR P S <$> simulateQ (primElimL sigAndDdhSpec P)
        ((dispatchKeyIndQ S .v1 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14).eval
          (.cons sK (.cons ((pqKeyIndCodec S).qenc t) .nil)))) ∧
    ∀ p ∈ support (simulateQ (primElimL sigAndDdhSpec P)
        ((dispatchKeyIndQ S .v1 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14).eval
          (.cons sK (.cons ((pqKeyIndCodec S).qenc t) .nil)))),
      GdhKindBaseInv P p.2 := by
  rw [dispatchKeyIndQ_eval, dispatchKeyIndQ_eval]
  cases t <;> first
    | exact h1 _ _ _ hInv | exact h2 _ _ _ hInv | exact h3 _ _ _ hInv | exact h4 _ _ _ hInv
    | exact h5 _ _ _ hInv | exact h6 _ _ _ hInv | exact h7 _ _ _ hInv | exact h8 _ _ _ hInv
    | exact h9 _ _ _ hInv | exact h10 _ _ _ hInv | exact h11 _ _ _ hInv | exact h12 _ _ _ hInv
    | exact h13 _ _ _ hInv | exact h14 _ _ _ hInv

/-! ### Per-arm instances -/

theorem initPrinArm_ref (K : ℕ) :
    ArmRefG P S
      (liftSigDdhNoFgArm S (aop (.finVal S.N_id) .v0) (gdhKindInitPrinLeg K))
      (liftSigDdhNoFgArm S (aop (.finVal S.N_id) .v0) (gdhKindInitPrinLeg K)) :=
  noFgArm_ref P S _ _ (gdhKindInitPrinLeg_unsup K)
    (gdhKindInitPrinLeg_lift P K) (gdhKindInitPrinLeg_pres P K) (fun _ _ _ => rfl)

theorem corruptArm_ref (K : ℕ) :
    ArmRefG P S
      (liftSigDdhNoFgArm S (aop (.finVal S.N_id) .v0)
        (gdhWrapDelegNoFgLeg fun pa2 sm bSt u => wrapBase2 pa2 sm (corruptB K bSt u)))
      (liftSigDdhNoFgArm S (aop (.finVal S.N_id) .v0)
        (gdhWrapDelegNoFgLeg fun pa2 sm bSt u => wrapBase2 pa2 sm (corruptB K bSt u))) :=
  noFgArm_ref P S _ _
    (gdhWrapDelegNoFgLeg_unsup _ fun _ _ _ _ => by rw [wrapBase2_unsup, corruptB_unsup])
    (corruptLeg_lift P K)
    (gdhWrapDelegNoFgLeg_pres P _ fun b s _ _ _ _ _ hb hs r hr =>
      wrapBase2_pres P _ _ _ _
        (fun r0 hr0 => corruptB_pres P K _ _ _ _ (by simpa [hb] using hs) r0 hr0)
        r (mem_support_simulateQ _ _ hr))
    (fun _ _ _ => rfl)

theorem genSpkArm_ref (hP : CryptoWellFormedPrimitivesδ P) (K : ℕ) :
    ArmRefG P S
      (liftSigDdhNoFgArm S (finPairToNatE S.N_id S.N_recv .v0) (gdhKindGenSpkLeg K))
      (liftSigDdhNoFgArm S (finPairToNatE S.N_id S.N_recv .v0) (gdhKindGenSpkLegH K)) :=
  noFgArm_ref_under P S _ _ _ (gdhKindGenSpkLeg_unsup K) (gdhKindGenSpkLegH_unsup K)
    (fun sA x hInv => gdhKindGenSpkLegH_ref P K hP sA x
      (by obtain ⟨v0, hv0⟩ := hInv.2.1; rw [hv0]; exact (hP.x25519Base_len v0).le))
    (gdhKindGenSpkLeg_pres P K) (fun _ _ _ => rfl)

theorem genOpkArm_ref (K : ℕ) :
    ArmRefG P S
      (liftSigDdhNoFgArm S (finTripleToNatE S.N_id S.N_recv S.N_opk .v0) (gdhKindGenOpkLeg K))
      (liftSigDdhNoFgArm S (finTripleToNatE S.N_id S.N_recv S.N_opk .v0) (gdhKindGenOpkLeg K)) :=
  noFgArm_ref P S _ _ (gdhKindGenOpkLeg_unsup K)
    (gdhKindGenOpkLeg_lift P K) (gdhKindGenOpkLeg_pres P K) (fun _ _ _ => rfl)

private theorem gdhKindInitiateSessLeg_pres (f : KeyIndKFuels) (hasOpk : Bool)
    (st : gdh1KeyActiveStateTy.denote) (fg : fgSessCtrTy.denote) (x : initQTy.denote)
    (hInv : GdhActiveBaseInv P st) :
    ∀ r ∈ support (simulateQ (primElimL sigAndDdhSpec P)
        ((gdhKindInitiateSessLeg S f hasOpk).eval (.cons (st, fg) (.cons x .nil)))),
      GdhActiveBaseInv P r.2.1 := by
  intro r hr
  have hr0 := mem_support_simulateQ _ _ hr
  clear hr; revert r hr0
  simp only [gdhKindInitiateSessLeg, letV, bindV]
  refine supp_let_eq _ _ _ fun stA hstA =>
    supp_let_any _ _ _ fun fgSc =>
    supp_let_eq _ _ _ fun st1 hst1 =>
    supp_let_eq _ _ _ fun pa hpa =>
    supp_let_eq _ _ _ fun sm hsm =>
    supp_let_eq _ _ _ fun bSt hbSt =>
    supp_let_any _ _ _ fun sendOpkCnt => ?_
  simp only [smBase, Expr.eval, v_eval_cons', v_zero_eval'] at hstA hst1 hpa hsm hbSt
  subst hstA hst1 hpa hsm hbSt
  intro r hr0
  simp only [Comp.eval, liftGdhComp_eval, mem_support_bind_iff, support_pure,
    Set.mem_singleton_iff, Expr.eval, v_eval_cons', v_zero_eval'] at hr0
  obtain ⟨res, hres, rfl⟩ := hr0
  exact ⟨hInv.1, hInv.2.1, hInv.2.2.1,
    initiateGdhActiveShadowInnerB_pres P S f _ _ _ _ _ hasOpk _ _
      (by simp [v_eval_cons', v_zero_eval'])
      (by simpa [v_eval_cons', v_zero_eval'] using hInv.2.2.2)
      res (liftGdhToSign_support_mem hres)⟩

private theorem gdhKindAcceptOpkSessLeg_pres (f : KeyIndKFuels)
    (st : gdh1KeyActiveStateTy.denote) (fg : fgSessCtrTy.denote) (x : accQTy.denote)
    (hInv : GdhActiveBaseInv P st) :
    ∀ r ∈ support (simulateQ (primElimL sigAndDdhSpec P)
        ((gdhKindAcceptOpkSessLeg S f).eval (.cons (st, fg) (.cons x .nil)))),
      GdhActiveBaseInv P r.2.1 := by
  intro r hr
  have hr0 := mem_support_simulateQ (primElimL sigAndDdhSpec P)
    ((gdhKindAcceptOpkSessLeg S f).eval (.cons (st, fg) (.cons x .nil)))
    (by with_reducible exact hr)
  simp only [gdhKindAcceptOpkSessLeg, letV, bindV, Comp.eval, pure_bind,
    smBase, Expr.eval, v_eval_cons', v_zero_eval'] at hr0
  rw [liftGdhComp_eval, mem_support_bind_iff] at hr0
  obtain ⟨res, hres, hr'⟩ := hr0
  rw [support_pure, Set.mem_singleton_iff] at hr'
  subst hr'
  refine ⟨hInv.1, hInv.2.1, hInv.2.2.1, ?_⟩
  with_reducible refine acceptOpkGdh2ShadowB_pres P S f _ _ _ _ _ _ ?_ ?_ res (liftGdhToSign_support_mem hres)
  · simp [v_eval_cons', v_zero_eval']
  · simpa [v_eval_cons', v_zero_eval'] using hInv.2.2.2

private theorem gdhKindAcceptNoOpkSessLeg_pres (f : KeyIndKFuels)
    (st : gdh1KeyActiveStateTy.denote) (fg : fgSessCtrTy.denote) (x : accQTy.denote)
    (hInv : GdhActiveBaseInv P st) :
    ∀ r ∈ support (simulateQ (primElimL sigAndDdhSpec P)
        ((gdhKindAcceptNoOpkSessLeg S f).eval (.cons (st, fg) (.cons x .nil)))),
      GdhActiveBaseInv P r.2.1 := by
  intro r hr
  have hr0 := mem_support_simulateQ (primElimL sigAndDdhSpec P)
    ((gdhKindAcceptNoOpkSessLeg S f).eval (.cons (st, fg) (.cons x .nil)))
    (by with_reducible exact hr)
  simp only [gdhKindAcceptNoOpkSessLeg, letV, bindV, Comp.eval, pure_bind,
    smBase, Expr.eval, v_eval_cons', v_zero_eval'] at hr0
  rw [liftGdhComp_eval, mem_support_bind_iff] at hr0
  obtain ⟨res, hres, hr'⟩ := hr0
  rw [support_pure, Set.mem_singleton_iff] at hr'
  subst hr'
  refine ⟨hInv.1, hInv.2.1, hInv.2.2.1, ?_⟩
  with_reducible refine acceptNoOpkGdhShadowB_pres P S f _ _ _ _ _ ?_ ?_ res (liftGdhToSign_support_mem hres)
  · simp [v_eval_cons', v_zero_eval']
  · simpa [v_eval_cons', v_zero_eval'] using hInv.2.2.2

theorem initiateArm_ref (hP : CryptoWellFormedPrimitivesδ P) (f : KeyIndKFuels) (N_s : ℕ)
    (hasOpk : Bool) :
    ArmRefG P S
      (liftSigDdhSessArm S (initPayToNatE N_s S .v0) (gdhKindInitiateSessLeg S f hasOpk))
      (liftSigDdhSessArm S (initPayToNatE N_s S .v0) (gdhKindInitiateSessLegH S f hasOpk)) :=
  sessArm_ref (Pt := initQTy) P S (initPayToNatE N_s S .v0)
    (gdhKindInitiateSessLeg S f hasOpk) (gdhKindInitiateSessLegH S f hasOpk)
    (gdhKindInitiateSessLeg_unsup S f hasOpk)
    (gdhKindInitiateSessLegH_unsup S f hasOpk)
    (fun st fg x hInv => gdhKindInitiateSessLeg_ref P hP S f hasOpk st fg x hInv.2.2.2)
    (gdhKindInitiateSessLeg_pres P S f hasOpk)
    (fun _ _ _ => rfl)

theorem acceptOpkArm_ref (f : KeyIndKFuels) (N_o : ℕ) :
    ArmRefG P S
      (liftSigDdhSessArm S (accPayToNatE N_o S .v0) (gdhKindAcceptOpkSessLeg S f))
      (liftSigDdhSessArm S (accPayToNatE N_o S .v0) (gdhKindAcceptOpkSessLegH S f)) := by
  refine sessArm_ref (Pt := accQTy) P S (accPayToNatE N_o S .v0)
    (gdhKindAcceptOpkSessLeg S f) (gdhKindAcceptOpkSessLegH S f)
    (gdhKindAcceptOpkSessLeg_unsup S f) (gdhKindAcceptOpkSessLegH_unsup S f) ?_ ?_
    (fun _ _ _ => rfl)
  · intro st fg x _
    exact CoinDropRel.of_eq (by with_reducible exact (gdhKindAcceptOpkSessLeg_ref P S f st fg x).symm)
  · intro st fg x hInv r hr
    exact gdhKindAcceptOpkSessLeg_pres P S f st fg x hInv r (by with_reducible exact hr)

theorem acceptNoOpkArm_ref (f : KeyIndKFuels) (N_o : ℕ) :
    ArmRefG P S
      (liftSigDdhSessArm S (accPayToNatE N_o S .v0) (gdhKindAcceptNoOpkSessLeg S f))
      (liftSigDdhSessArm S (accPayToNatE N_o S .v0) (gdhKindAcceptNoOpkSessLegH S f)) := by
  refine sessArm_ref (Pt := accQTy) P S (accPayToNatE N_o S .v0)
    (gdhKindAcceptNoOpkSessLeg S f) (gdhKindAcceptNoOpkSessLegH S f)
    (gdhKindAcceptNoOpkSessLeg_unsup S f)
    (gdhKindAcceptNoOpkSessLegH_unsup S f) ?_ ?_
    (fun _ _ _ => rfl)
  · intro st fg x _
    exact CoinDropRel.of_eq (by with_reducible exact (gdhKindAcceptNoOpkSessLeg_ref P S f st fg x).symm)
  · intro st fg x hInv r hr
    exact gdhKindAcceptNoOpkSessLeg_pres P S f st fg x hInv r (by with_reducible exact hr)

theorem testArm_ref (K : ℕ) :
    ArmRefG P S
      (liftSigDdhNoFgArm S (finSidToNatExpr S .v0)
        (gdhWrapDelegNoFgLeg fun pa2 sm bSt sid => wrapBase2 pa2 sm (testB K bSt sid)))
      (liftSigDdhNoFgArm S (finSidToNatExpr S .v0)
        (gdhWrapDelegNoFgLeg fun pa2 sm bSt sid => wrapBase2 pa2 sm (testB K bSt sid))) :=
  noFgArm_ref P S _ _
    (gdhWrapDelegNoFgLeg_unsup _ fun _ _ _ _ => by rw [wrapBase2_unsup, testB_unsup])
    (testLeg_lift P K)
    (gdhWrapDelegNoFgLeg_pres P _ fun b s _ _ _ _ _ hb hs r hr =>
      wrapBase2_pres P _ _ _ _
        (fun r0 hr0 => testB_pres P K _ _ _ _ (by simpa [hb] using hs) r0 hr0)
        r (mem_support_simulateQ _ _ hr))
    (fun a _ _ => by rcases a with a | a | a | a <;> rfl)

theorem revealArm_ref (K : ℕ) :
    ArmRefG P S
      (liftSigDdhNoFgArm S (finSidToNatExpr S .v0)
        (gdhWrapDelegNoFgLeg fun pa2 sm bSt sid => wrapBase2 pa2 sm (revealB K bSt sid)))
      (liftSigDdhNoFgArm S (finSidToNatExpr S .v0)
        (gdhWrapDelegNoFgLeg fun pa2 sm bSt sid => wrapBase2 pa2 sm (revealB K bSt sid))) :=
  noFgArm_ref P S _ _
    (gdhWrapDelegNoFgLeg_unsup _ fun _ _ _ _ => by rw [wrapBase2_unsup, revealB_unsup])
    (revealLeg_lift P K)
    (gdhWrapDelegNoFgLeg_pres P _ fun b s _ _ _ _ _ hb hs r hr =>
      wrapBase2_pres P _ _ _ _
        (fun r0 hr0 => revealB_pres P K _ _ _ _ (by simpa [hb] using hs) r0 hr0)
        r (mem_support_simulateQ _ _ hr))
    (fun a _ _ => by rcases a with a | a | a | a <;> rfl)

theorem registerArm_ref :
    ArmRefG P S
      (liftSigDdhNoFgArm S .v0
        (gdhWrapDelegNoFgLeg fun pa2 sm bSt sk => wrapSim2 pa2 (registerGdhB sm bSt sk)))
      (liftSigDdhNoFgArm S .v0
        (gdhWrapDelegNoFgLeg fun pa2 sm bSt sk => wrapSim2 pa2 (registerGdhB sm bSt sk))) :=
  noFgArm_ref P S _ _
    (gdhWrapDelegNoFgLeg_unsup _ fun _ _ _ _ => by rw [wrapSim2_unsup, registerGdhB_unsup])
    (registerLeg_lift P)
    (gdhWrapDelegNoFgLeg_pres P _ fun b s _ _ _ _ _ hb hs =>
      wrapSim2_pres P _ _ _ (registerGdhB_pres P _ _ _ _ hb (by simpa [hb] using hs)))
    (fun _ _ _ => rfl)

theorem revealSpkArm_ref (K : ℕ) :
    ArmRefG P S
      (liftSigDdhNoFgArm S (finPairToNatE S.N_id S.N_recv .v0)
        (gdhWrapDelegNoFgLeg fun pa2 sm bSt x => wrapBase2 pa2 sm (revealSpkB K bSt x)))
      (liftSigDdhNoFgArm S (finPairToNatE S.N_id S.N_recv .v0)
        (gdhWrapDelegNoFgLeg fun pa2 sm bSt x => wrapBase2 pa2 sm (revealSpkB K bSt x))) :=
  noFgArm_ref P S _ _
    (gdhWrapDelegNoFgLeg_unsup _ fun _ _ _ _ => by rw [wrapBase2_unsup, revealSpkB_unsup])
    (revealSpkLeg_lift P K)
    (gdhWrapDelegNoFgLeg_pres P _ fun b s _ _ _ _ _ hb hs r hr =>
      wrapBase2_pres P _ _ _ _
        (fun r0 hr0 => revealSpkB_pres P K _ _ _ _ (by simpa [hb] using hs) r0 hr0)
        r (mem_support_simulateQ _ _ hr))
    (fun _ _ _ => rfl)

/-! ### Handler-level refinement -/

/-- **Handler-level refinement** of the hoisted one-key Gap-DH kind handler. -/
theorem gdh1KeyKindHandleCH_ref (hP : CryptoWellFormedPrimitivesδ P) (b : QueryBudget)
    (sK : gdh1KeyActiveKindStateTy.denote) (t : KeyIndQuery S) (hInv : GdhKindBaseInv P sK) :
    CoinDropRel
      (simulateQ (primElimL sigAndDdhSpec P) ((gdh1KeyKindHandleCH S b).eval
        (.cons (liftKG P sK) (.cons ((pqKeyIndCodec S).qenc t) .nil))))
      (liftKGR P S <$> simulateQ (primElimL sigAndDdhSpec P) ((gdh1KeyKindHandleC S b).eval
        (.cons sK (.cons ((pqKeyIndCodec S).qenc t) .nil)))) ∧
    ∀ p ∈ support (simulateQ (primElimL sigAndDdhSpec P) ((gdh1KeyKindHandleC S b).eval
        (.cons sK (.cons ((pqKeyIndCodec S).qenc t) .nil)))),
      GdhKindBaseInv P p.2 := by
  dsimp only [gdh1KeyKindHandleCH, gdh1KeyKindHandleC]
  exact dispatch_ref P S (initPrinArm_ref P S _) (corruptArm_ref P S _) (genSpkArm_ref P S hP _)
    (genOpkArm_ref P S _) (initiateArm_ref P S hP _ _ true) (initiateArm_ref P S hP _ _ false)
    (acceptOpkArm_ref P S _ _) (acceptNoOpkArm_ref P S _ _) (testArm_ref P S _) (roArm_ref P S _)
    (noneArm_ref P S) (revealArm_ref P S _) (registerArm_ref P S) (revealSpkArm_ref P S _) sK t hInv

end Arms

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKHHandlerRefine
