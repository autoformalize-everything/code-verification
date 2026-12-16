/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndSigKHNoSessLegsLift -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKHHandlerRefine -- proof-setup: allow-public-import

/-!
# Handler-Level Refinement of the Hoisted One-Key Sig Kind Handler (E8 lane A1)

Under `primElimL sigAndDdhSpec P`, the hoisted handler `sig1KeyKindHandleCH` run on a
`liftKS`-lifted kind state equals `sig1KeyKindHandleC` followed by `liftKS` on the output state.
`liftKS` applies `liftSmA P` to the embedded Gap-DH simulator inside the sig state and leaves
everything else alone. The non-session legs are shared verbatim (`KeyIndSigKHNoSessLegsLift`), the
session legs use `KeyIndSigKHSessLegRefine`, and the shared RO arm uses the frame lemma of
`KeyIndGapDhKHRoFrame`. The generic arm-evaluation lemmas (`noFgArm_eval`, `sessArm_eval`) and the
Gap-DH body unsupported-query lemmas are reused from `KeyIndGapDhKHHandlerRefine`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndSigKHHandlerRefine

open OracleSpec OracleComp
open _root_.SignalPqxdh (Bytes Primitives CryptoWellFormedPrimitivesδ gapDhOracleSpec Setup
  QueryBudget KeyIndQuery sigAndDdhSpec)
open _root_.ReductionDsl (Ty Var Expr Comp Env pqAtomicSig pqAtomicOps pqKeyIndCodec PB)
open _root_.SignalPqxdh.LegacyCosted (pqSig pqxdhOps pqPrimIface pqGapDhIface B sidT)
open Computational.Proofs.SignalPqxdh.AtomicLift (
  embedTy embedVal projVal embedVal_projVal projVal_embedVal tlSigDdhKeyInd tlGapDhKeyInd
  keyIndUnsupportedPrimW finSidToNatExpr embedVar mapExpr exprRename)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (aop)
open Computational.Proofs.ReductionDsl.StepSim (mem_support_simulateQ)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd (
  PT Ext v letV bindV caseOptV keyIndStateTy keyIndRespTy simTy params2Ty gdhState2Ty
  initQTy accQTy wrapBase2 wrapSim2 corruptB testB revealB revealSpkB registerGdhB gPrim s1Prim
  sBytes32 sDrKey96 sRandom64 qX25519 qX25519Base qPow8 qIsCanonical qSigVerify qKemEncaps
  qKemDecaps qKemKeyGen qSigSign qSigDdhSign entryMatchesC findHonestC honestPeerC checkProvC
  koskBundleOkPowsC koskSenderOkPowsC lookupSpkSkC chooseInitRandC chooseRespRandC resolveSigPkC
  partnerC isGameSpkC isGameOpkC mkSecretPosC computePosC computeOptPosInitC finishAcceptGdhC findMV
  anyMV encEC encKEM takeKB lenB peMk sbMk oeMk stUpd smUpd smMk stMk stPrin stSpks stOpks smBase smPows s1Base litB
  pa2Mk pa2V pa2SpkTarget pa2OpkMode pa2OpkTarget
  bundleP8C checkProvHC chooseInitRandHC findHonestHC honestPeerHC koskBundleOkPowsHC
  lookupSpkSkHC resolveSigPkHC finishAcceptGdhHC koskSenderOkPowsHC chooseRespRandHC partnerHC
  isGameSpkHC isGameOpkHC sig1KeyStTy genSpkGdh2B genOpkGdh2B liftGdhToSigDdh preKeyBundleTy
  liftGdhToSigDdh_eval embedGdhSigDdh_pure s1Prim_eval
  isSomeE s1Forgery s1Upd s1Mk s1Target s1Pk s1Budget s1Fg)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyIndGapDh (gPrim_eval embedPrim_pure')
open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs (sig1KeyActiveStTy saTP saInner
  sig1KeyActiveInitPrinB optNatMatchesE)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs (
  sig1KeyActiveKindStTy liftSigDdhNoFgArm liftSigDdhSessArm sigKindRoArm sig1KeyKindHandleC
  sigKindInitPrinLeg sigKindGenSpkLeg sigWrapGdh2NoFgLeg sigHasForgeryAtomicE sigGetFgAtomicE
  sigSetFgAtomicE sigKindInitiateSessLeg sigKindAcceptOpkSessLeg sigKindAcceptNoOpkSessLeg
  extract1KeyActiveC_unsupported sig1KeyActiveInitPrinB_unsupported
  sig1KeyTargetGenSpkB_unsupported)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH (
  sig1KeyKindHandleCH sig1KeyTargetGenSpkBH genSpkGdh2BH sigKindGenSpkLegH
  sigKindInitiateSessLegH sigKindAcceptOpkSessLegH sigKindAcceptNoOpkSessLegH
  extract1KeyActiveHC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK (
  atomicRNoneE finPairToNatE finTripleToNatE initPayToNatE accPayToNatE dispatchKeyIndQ)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKSimBase (
  dispatchKeyIndQ_eval runAt2_eval)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK (
  KeyIndKFuels keyIndKFuelsOfBudget fgSessCtrTy fgShadowAtomicTy gdhLift1Key
  roParsedShadowAtomicC fgPatchShadowC initiateGdh2ShadowB acceptOpkGdh2ShadowB
  acceptOpkGdhCoreShadowB acceptNoOpkGdhShadowB)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKH (
  initiateGdh2ShadowBH acceptOpkGdh2ShadowBH acceptOpkGdhCoreShadowBH acceptNoOpkGdhShadowBH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKSimBase (
  entryMatchesC_unsupported_zero)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndPrimElim (primElimL)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndHoistRefine (
  v_eval_cons' v_zero_eval')
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKHRefine (
  simulateQ_primElimL_embedPrim)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKHLegRefine (
  CoinDropRel BaseKeysInv)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndSigKHSessLegRefine (
  liftS1 liftSA liftSR sigSessOutTy simulateQ_primElimL_embedGdhSigDdh embedGdhSigDdh_support_mem
  sigKindInitiateSessLeg_ref sigKindAcceptOpkSessLeg_ref sigKindAcceptNoOpkSessLeg_ref)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndSigKHNoSessLegsLift (
  liftSNR sigKindInitPrinLeg_lift sigKindGenSpkLeg_lift sigKindGenSpkLegH_ref sigCorruptLeg_lift
  sigGenOpkLeg_lift sigTestLeg_lift sigRevealLeg_lift sigRegisterLeg_lift sigRevealSpkLeg_lift)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKHNoFgLegsLift (
  qX25519Base_primElim0)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKHRoFrame (
  liftSmA liftSh roParsedShadowAtomicC_lift)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKHHandlerRefine (
  noFgArm_eval sessArm_eval liftSmA_embed liftBase_queries_hr wrapBase2_unsup wrapSim2_unsup
  corruptB_unsup testB_unsup revealB_unsup revealSpkB_unsup registerGdhB_unsup
  SimBaseInv mem_support_bind_forall supp_ret supp_let_eq supp_let_any supp_bind supp_ite
  corruptB_pres testB_pres revealB_pres revealSpkB_pres
  wrapBase2_pres wrapSim2_pres registerGdhB_pres initiateGdh2ShadowB_pres acceptOpkGdh2ShadowB_pres
  acceptNoOpkGdhShadowB_pres roParsedShadowAtomicC_pres)

/-! ## Unsupported-query lemmas -/

section Unsup

theorem liftGdhToSigDdh_unsup {Γ : List PT} {t : PT} (c : Comp pqxdhOps pqGapDhIface Γ t) :
    (liftGdhToSigDdh c).queries tlSigDdhKeyInd.unsupportedW (fun _ => 0) =
      c.queries tlGapDhKeyInd.unsupportedW (fun _ => 0) := by
  induction c with
  | query g _ => rcases g with _ | ⟨⟩ <;> rfl
  | sample _ _ => rfl
  | _ => simp_all [liftGdhToSigDdh, Comp.queries]

theorem sigWrapGdh2NoFgLeg_unsup {qPayTy : PT}
    (gdhBody : Var [params2Ty, sig1KeyStTy, sig1KeyActiveStTy, qPayTy] params2Ty →
      Var [simTy, params2Ty, sig1KeyStTy, sig1KeyActiveStTy, qPayTy] simTy →
      Var [keyIndStateTy, simTy, params2Ty, sig1KeyStTy, sig1KeyActiveStTy, qPayTy] keyIndStateTy →
      Var [sig1KeyActiveStTy, qPayTy] qPayTy →
      Comp pqxdhOps pqGapDhIface
        [keyIndStateTy, simTy, params2Ty, sig1KeyStTy, sig1KeyActiveStTy, qPayTy]
        (.prod keyIndRespTy gdhState2Ty))
    (hBody : ∀ pa sm bSt x,
      (gdhBody pa sm bSt x).queries tlGapDhKeyInd.unsupportedW (fun _ => 0) = 0) :
    (sigWrapGdh2NoFgLeg gdhBody).queries tlSigDdhKeyInd.unsupportedW (fun _ => 0) = 0 := by
  simp [sigWrapGdh2NoFgLeg, liftGdhToSigDdh_unsup, hBody, letV, bindV, Comp.queries]

theorem sigKindInitPrinLeg_unsup (K : ℕ) :
    (sigKindInitPrinLeg K).queries tlSigDdhKeyInd.unsupportedW (fun _ => 0) = 0 := by
  simpa [sigKindInitPrinLeg, Comp.queries] using
    (sig1KeyActiveInitPrinB_unsupported K (st := .zero) (u := .succ .zero))

theorem genOpkGdh2B_unsup (K : ℕ) {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT}
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ]
    (pa : Var Γ₁ params2Ty) (sm : Var Γ₂ simTy) (bSt : Var Γ₃ keyIndStateTy)
    (x : Var Γ₄ (.prod .nat (.prod .nat .nat))) :
    (genOpkGdh2B (Δ := Δ) K pa sm bSt x).queries tlGapDhKeyInd.unsupportedW (fun _ => 0) = 0 := by
  simp only [genOpkGdh2B, gPrim, liftBase_queries_hr, letV, bindV, Comp.queries]
  simp [sBytes32, qX25519Base, Comp.queries, tlGapDhKeyInd, keyIndUnsupportedPrimW]

theorem genSpkGdh2B_unsup (K : ℕ) {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT}
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ]
    (pa : Var Γ₁ params2Ty) (sm : Var Γ₂ simTy) (bSt : Var Γ₃ keyIndStateTy)
    (x : Var Γ₄ (.prod .nat .nat)) :
    (genSpkGdh2B (Δ := Δ) K pa sm bSt x).queries tlGapDhKeyInd.unsupportedW (fun _ => 0) = 0 := by
  simp only [genSpkGdh2B, gPrim, liftBase_queries_hr, letV, bindV, caseOptV, Comp.queries]
  simp [sBytes32, sRandom64, qX25519Base, qKemKeyGen, qSigSign, Comp.queries, tlGapDhKeyInd,
    keyIndUnsupportedPrimW]

theorem sigKindGenSpkLeg_unsup (K : ℕ) :
    (sigKindGenSpkLeg K).queries tlSigDdhKeyInd.unsupportedW (fun _ => 0) = 0 := by
  simp [sigKindGenSpkLeg, sig1KeyTargetGenSpkB_unsupported, liftGdhToSigDdh_unsup, wrapSim2_unsup,
    genSpkGdh2B_unsup, letV, bindV, Comp.queries]

theorem genSpkGdh2BH_unsup (K : ℕ) {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT}
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ]
    (pa : Var Γ₁ params2Ty) (sm : Var Γ₂ simTy) (bSt : Var Γ₃ keyIndStateTy)
    (x : Var Γ₄ (.prod .nat .nat)) :
    (genSpkGdh2BH (Δ := Δ) K pa sm bSt x).queries tlGapDhKeyInd.unsupportedW (fun _ => 0) = 0 := by
  simp only [genSpkGdh2BH, gPrim, liftBase_queries_hr, letV, bindV, caseOptV, Comp.queries]
  simp [sBytes32, sRandom64, qX25519Base, qKemKeyGen, qSigSign, Comp.queries, tlGapDhKeyInd,
    keyIndUnsupportedPrimW]

theorem sig1KeyTargetGenSpkBH_unsup (K : ℕ) {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (s : Var Γ₁ sig1KeyStTy) (x : Var Γ₂ (.prod .nat .nat)) :
    (sig1KeyTargetGenSpkBH (Δ := Δ) K s x).queries tlSigDdhKeyInd.unsupportedW (fun _ => 0) = 0 := by
  simp only [sig1KeyTargetGenSpkBH, s1Prim, liftBase_queries_hr, bindV, caseOptV, Comp.queries]
  simp [sBytes32, sRandom64, qX25519Base, qKemKeyGen, qSigDdhSign, Comp.queries, tlSigDdhKeyInd,
    keyIndUnsupportedPrimW]

theorem sigKindGenSpkLegH_unsup (K : ℕ) :
    (sigKindGenSpkLegH K).queries tlSigDdhKeyInd.unsupportedW (fun _ => 0) = 0 := by
  simp [sigKindGenSpkLegH, sig1KeyTargetGenSpkBH_unsup, liftGdhToSigDdh_unsup, wrapSim2_unsup,
    genSpkGdh2BH_unsup, letV, bindV, Comp.queries]

theorem extract1KeyActiveHC_unsup (S : Setup) (K : ℕ) {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (st : Var Γ₁ sig1KeyActiveStTy) (bu : Var Γ₂ preKeyBundleTy) :
    (extract1KeyActiveHC (Δ := Δ) S K st bu).queries tlSigDdhKeyInd.unsupportedW (fun _ => 0) =
      0 := by
  simp only [extract1KeyActiveHC, s1Prim, honestPeerHC, findHonestHC, findMV, liftBase_queries_hr,
    letV, bindV, Comp.queries]
  simp [qPow8, qSigVerify, Comp.queries, tlSigDdhKeyInd, keyIndUnsupportedPrimW]

theorem sigKindInitiateSessLeg_unsup (S : Setup) (f : KeyIndKFuels) (hasOpk : Bool) :
    (sigKindInitiateSessLeg S f hasOpk).queries tlSigDdhKeyInd.unsupportedW (fun _ => 0) = 0 := by
  simp only [sigKindInitiateSessLeg, extract1KeyActiveC_unsupported, initiateGdh2ShadowB,
    fgPatchShadowC, entryMatchesC_unsupported_zero, liftGdhToSigDdh_unsup, gPrim, chooseInitRandC,
    lookupSpkSkC, computePosC, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.mkPairPosC,
    findHonestC, honestPeerC, checkProvC, koskBundleOkPowsC, computeOptPosInitC, mkSecretPosC,
    isGameSpkC, isGameOpkC, resolveSigPkC, partnerC, findMV, anyMV, liftBase_queries_hr, letV,
    bindV, caseOptV, Comp.queries]
  simp [sBytes32, sDrKey96, qX25519, qX25519Base, qPow8, qIsCanonical, qSigVerify, qKemEncaps,
    Comp.queries, tlGapDhKeyInd, keyIndUnsupportedPrimW]

theorem sigKindAcceptOpkSessLeg_unsup (S : Setup) (f : KeyIndKFuels) :
    (sigKindAcceptOpkSessLeg S f).queries tlSigDdhKeyInd.unsupportedW (fun _ => 0) = 0 := by
  simp only [sigKindAcceptOpkSessLeg, acceptOpkGdh2ShadowB, acceptOpkGdhCoreShadowB,
    fgPatchShadowC, finishAcceptGdhC, entryMatchesC_unsupported_zero, gPrim, chooseRespRandC,
    computePosC, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.mkPairPosC,
    findHonestC, koskSenderOkPowsC, mkSecretPosC, partnerC, findMV,
    liftGdhToSigDdh_unsup, liftBase_queries_hr, letV, bindV, caseOptV, Comp.queries]
  simp [sDrKey96, qX25519, qPow8, qIsCanonical, qKemDecaps,
    Comp.queries, tlGapDhKeyInd, keyIndUnsupportedPrimW]

theorem sigKindAcceptNoOpkSessLeg_unsup (S : Setup) (f : KeyIndKFuels) :
    (sigKindAcceptNoOpkSessLeg S f).queries tlSigDdhKeyInd.unsupportedW (fun _ => 0) = 0 := by
  simp only [sigKindAcceptNoOpkSessLeg, acceptNoOpkGdhShadowB, fgPatchShadowC, finishAcceptGdhC,
    entryMatchesC_unsupported_zero, gPrim, chooseRespRandC, computePosC,
    _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.mkPairPosC, findHonestC,
    koskSenderOkPowsC, mkSecretPosC, partnerC, findMV, liftGdhToSigDdh_unsup,
    liftBase_queries_hr, letV, bindV, caseOptV, Comp.queries]
  simp [sDrKey96, qX25519, qPow8, qIsCanonical, qKemDecaps,
    Comp.queries, tlGapDhKeyInd, keyIndUnsupportedPrimW]

theorem sigKindInitiateSessLegH_unsup (S : Setup) (f : KeyIndKFuels) (hasOpk : Bool) :
    (sigKindInitiateSessLegH S f hasOpk).queries tlSigDdhKeyInd.unsupportedW (fun _ => 0) = 0 := by
  simp only [sigKindInitiateSessLegH, extract1KeyActiveHC_unsup, initiateGdh2ShadowBH,
    fgPatchShadowC, isGameSpkHC, isGameOpkHC, partnerHC, entryMatchesC_unsupported_zero, gPrim,
    chooseInitRandHC, lookupSpkSkHC, computePosC,
    _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.mkPairPosC, findHonestHC, honestPeerHC,
    checkProvHC, koskBundleOkPowsHC, bundleP8C, computeOptPosInitC, mkSecretPosC, resolveSigPkHC,
    findMV, anyMV, liftGdhToSigDdh_unsup, liftBase_queries_hr, letV, bindV, caseOptV, Comp.queries]
  simp [sBytes32, sDrKey96, encEC, qX25519, qX25519Base, qPow8, qIsCanonical,
    qSigVerify, qKemEncaps, Comp.queries, tlGapDhKeyInd, keyIndUnsupportedPrimW]

theorem sigKindAcceptOpkSessLegH_unsup (S : Setup) (f : KeyIndKFuels) :
    (sigKindAcceptOpkSessLegH S f).queries tlSigDdhKeyInd.unsupportedW (fun _ => 0) = 0 := by
  simp only [sigKindAcceptOpkSessLegH, acceptOpkGdh2ShadowBH, acceptOpkGdhCoreShadowBH,
    fgPatchShadowC, finishAcceptGdhHC, entryMatchesC_unsupported_zero, gPrim, chooseRespRandHC,
    computePosC, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.mkPairPosC,
    findHonestHC, koskSenderOkPowsHC, mkSecretPosC, partnerHC, findMV,
    liftGdhToSigDdh_unsup, liftBase_queries_hr, letV, bindV, caseOptV, Comp.queries]
  simp [sDrKey96, qX25519, qPow8, qIsCanonical, qKemDecaps,
    Comp.queries, tlGapDhKeyInd, keyIndUnsupportedPrimW]

theorem sigKindAcceptNoOpkSessLegH_unsup (S : Setup) (f : KeyIndKFuels) :
    (sigKindAcceptNoOpkSessLegH S f).queries tlSigDdhKeyInd.unsupportedW (fun _ => 0) = 0 := by
  simp only [sigKindAcceptNoOpkSessLegH, acceptNoOpkGdhShadowBH, fgPatchShadowC,
    finishAcceptGdhHC, entryMatchesC_unsupported_zero, gPrim, chooseRespRandHC, computePosC,
    _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.mkPairPosC, findHonestHC,
    koskSenderOkPowsHC, mkSecretPosC, partnerHC, findMV, liftGdhToSigDdh_unsup,
    liftBase_queries_hr, letV, bindV, caseOptV, Comp.queries]
  simp [sDrKey96, qX25519, qPow8, qIsCanonical, qKemDecaps,
    Comp.queries, tlGapDhKeyInd, keyIndUnsupportedPrimW]

end Unsup

/-! ## Kind-state lift -/

section Lift

variable (P : Primitives) (S : Setup)

/-- `liftSmA P` on the embedded Gap-DH simulator inside a one-key sig kind state. -/
@[expose] def liftKS (sK : sig1KeyActiveKindStTy.denote) : sig1KeyActiveKindStTy.denote :=
  ((sK.1.1, (liftSmA P sK.1.2.1, sK.1.2.2)), sK.2)

/-- The response/state output map. -/
@[expose] def liftKSR : ((pqKeyIndCodec S).R).denote × sig1KeyActiveKindStTy.denote →
    ((pqKeyIndCodec S).R).denote × sig1KeyActiveKindStTy.denote :=
  Prod.map id (liftKS P)

theorem liftKS_embed (stL : sig1KeyActiveStTy.denote) (sh : fgShadowAtomicTy.denote) :
    liftKS P (embedVal sig1KeyActiveStTy stL, sh) =
      (embedVal sig1KeyActiveStTy (liftSA P stL), sh) := by
  rcases stL with ⟨tp, ⟨sm, rest⟩⟩
  show ((_, (liftSmA P (embedVal simTy sm), _)), sh) = _
  rw [liftSmA_embed]
  rfl

theorem exists_embed (sK : sig1KeyActiveKindStTy.denote) :
    ∃ stL sh, sK = (embedVal sig1KeyActiveStTy stL, sh) :=
  ⟨projVal _ sK.1, sK.2, by rw [embedVal_projVal]⟩

end Lift

/-! ## Sig base-key invariant and arm preservation -/

section BaseInv

variable (P : Primitives)

/-- Active Sig state invariant: `s1Pk` and all embedded simulator keys are `P.x25519Base` outputs. -/
abbrev SigActiveBaseInv (sA : sig1KeyActiveStTy.denote) : Prop :=
  (∃ sk0, sA.2.2.2.1 = P.x25519Base sk0) ∧ SimBaseInv P sA.2.1

/-- Kind-level Sig state invariant. -/
abbrev SigKindBaseInv (sK : sig1KeyActiveKindStTy.denote) : Prop :=
  SigActiveBaseInv P (projVal sig1KeyActiveStTy sK.1)

theorem sigKindBaseInv_embed (stL : sig1KeyActiveStTy.denote) (sh : fgShadowAtomicTy.denote) :
    SigKindBaseInv P (embedVal sig1KeyActiveStTy stL, sh) ↔ SigActiveBaseInv P stL := by
  simp [SigKindBaseInv, projVal_embedVal]

theorem sigKindInitPrinLeg_pres (K : ℕ) (sA : sig1KeyActiveStTy.denote) (u : ℕ)
    (hInv : SigActiveBaseInv P sA) :
    ∀ r ∈ support (simulateQ (primElimL sigAndDdhSpec P)
        ((sigKindInitPrinLeg K).eval (.cons sA (.cons u .nil)))),
      SigActiveBaseInv P r.2 := by
  simp only [sigKindInitPrinLeg, sig1KeyActiveInitPrinB, letV, bindV, Comp.eval, pure_bind]
  split_ifs
  · intro r hr
    simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff, Expr.eval, v_zero_eval'] at hr
    exact hr ▸ hInv
  · intro r hr
    simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff, Expr.eval, v_eval_cons', v_zero_eval'] at hr
    exact hr ▸ hInv
  · simp only [simulateQ_bind]
    refine mem_support_bind_forall fun s0 => ?_
    rw [s1Prim_eval, simulateQ_primElimL_embedPrim, qX25519Base_primElim0, embedPrim_pure', pure_bind]
    intro r hr
    simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff, peMk, stUpd, smUpd, smMk, stMk,
      stPrin, stSpks, stOpks, smPows, s1Base, s1Fg, s1Pk, s1Target, Expr.eval, v_eval_cons', v_zero_eval'] at hr
    subst hr
    refine ⟨hInv.1, fun kv hkv => ?_, hInv.2.2.1, hInv.2.2.2.1, hInv.2.2.2.2⟩
    rcases List.mem_cons.mp hkv with rfl | hmem
    · dsimp only []; split_ifs; exacts [hInv.1, ⟨s0, rfl⟩]
    · exact hInv.2.1 kv hmem

theorem genSpkGdh2B_pres (K : ℕ) {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT}
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ]
    (pa : Var Γ₁ params2Ty) (sm : Var Γ₂ simTy) (bSt : Var Γ₃ keyIndStateTy)
    (x : Var Γ₄ (.prod .nat .nat)) (env : Env Δ)
    (hb : (v bSt).eval env = ((v sm).eval env).1)
    (hV : ∃ v0, (pa2V (v pa)).eval env = P.x25519Base v0)
    (hInv : SimBaseInv P ((v sm).eval env)) :
    ∀ r ∈ support (simulateQ (primElimL gapDhOracleSpec P)
        ((genSpkGdh2B K pa sm bSt x).eval env)),
      SimBaseInv P r.2 := by
  simp only [genSpkGdh2B, letV, bindV, caseOptV, Comp.eval]
  split_ifs
  · intro r hr; simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff, Expr.eval] at hr; exact hr ▸ hInv
  · cases (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.eFind K _ _).eval env with
    | none =>
      intro r hr; simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff, Expr.eval] at hr; exact hr ▸ hInv
    | some ue =>
      simp only [pure_bind, simulateQ_bind]
      refine mem_support_bind_forall fun spkSkRaw => ?_
      rw [gPrim_eval, simulateQ_primElimL_embedPrim, qX25519Base_primElim0, embedPrim_pure', pure_bind]
      iterate 6 refine mem_support_bind_forall fun _ => ?_
      intro r hr
      simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff, sbMk, stUpd, smUpd, smMk,
        stMk, stPrin, stSpks, stOpks, smPows, Expr.eval, v_eval_cons', v_zero_eval', hb] at hr
      subst hr
      refine ⟨hInv.1, fun kv hkv => ?_, hInv.2.2.1, hInv.2.2.2⟩
      rcases List.mem_cons.mp hkv with rfl | hmem
      · simp only [pa2V, Expr.eval, v_eval_cons']
        split_ifs
        exacts [by simpa [pa2V, Expr.eval] using hV, ⟨spkSkRaw, rfl⟩]
      · exact hInv.2.1 kv hmem

theorem genOpkGdh2B_pres (K : ℕ) {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT}
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ]
    (pa : Var Γ₁ params2Ty) (sm : Var Γ₂ simTy) (bSt : Var Γ₃ keyIndStateTy)
    (x : Var Γ₄ (.prod .nat (.prod .nat .nat))) (env : Env Δ)
    (hb : (v bSt).eval env = ((v sm).eval env).1)
    (hV : ∃ v0, (pa2V (v pa)).eval env = P.x25519Base v0)
    (hInv : SimBaseInv P ((v sm).eval env)) :
    ∀ r ∈ support (simulateQ (primElimL gapDhOracleSpec P)
        ((genOpkGdh2B K pa sm bSt x).eval env)),
      SimBaseInv P r.2 := by
  simp only [genOpkGdh2B, letV, bindV, Comp.eval, pure_bind]
  split_ifs
  · intro r hr; simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff, Expr.eval] at hr; exact hr ▸ hInv
  · simp only [simulateQ_bind]
    refine mem_support_bind_forall fun opkSkRaw => ?_
    rw [gPrim_eval, simulateQ_primElimL_embedPrim, qX25519Base_primElim0, embedPrim_pure', pure_bind]
    intro r hr
    simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff, oeMk, stUpd, smUpd, smMk,
      stMk, stPrin, stSpks, stOpks, smPows, Expr.eval, v_eval_cons', v_zero_eval', hb] at hr
    subst hr
    refine ⟨hInv.1, hInv.2.1, fun kv hkv => ?_, hInv.2.2.2⟩
    rcases List.mem_cons.mp hkv with rfl | hmem
    · simp only [pa2V, Expr.eval, v_eval_cons']
      split_ifs
      exacts [by simpa [pa2V, Expr.eval] using hV, ⟨opkSkRaw, rfl⟩]
    · exact hInv.2.2.1 kv hmem

private theorem sig1KeyTargetGenSpkB_pres (K : ℕ) {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (s : Var Γ₁ sig1KeyStTy) (x : Var Γ₂ (.prod .nat .nat)) (env : Env Δ)
    (hInv : (∃ sk0, ((v s).eval env).2.2.1 = P.x25519Base sk0) ∧ SimBaseInv P ((v s).eval env).1) :
    ∀ r ∈ support (simulateQ (primElimL sigAndDdhSpec P)
        ((_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.sig1KeyTargetGenSpkB K s x).eval env)),
      (∃ sk0, r.2.2.2.1 = P.x25519Base sk0) ∧ SimBaseInv P r.2.1 := by
  simp only [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.sig1KeyTargetGenSpkB, bindV, caseOptV, Comp.eval]
  split_ifs
  · intro r hr; simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff, Expr.eval] at hr; exact hr ▸ hInv
  · split
    · intro r hr; simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff, Expr.eval] at hr; exact hr ▸ hInv
    · split_ifs
      · intro r hr
        simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff, Expr.eval, v_eval_cons'] at hr
        exact hr ▸ hInv
      · simp only [simulateQ_bind]
        refine mem_support_bind_forall fun spkSk => ?_
        rw [s1Prim_eval, simulateQ_primElimL_embedPrim, qX25519Base_primElim0, embedPrim_pure', pure_bind]
        iterate 4 refine mem_support_bind_forall fun _ => ?_
        intro r hr
        simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff, sbMk, stUpd, smUpd, smMk,
          stMk, stPrin, stSpks, stOpks, smPows, s1Base, s1Fg, Expr.eval, v_eval_cons', v_zero_eval'] at hr
        subst hr
        refine ⟨hInv.1, hInv.2.1, fun kv hkv => ?_, hInv.2.2.2.1, hInv.2.2.2.2⟩
        rcases List.mem_cons.mp hkv with rfl | hmem
        · exact ⟨spkSk, rfl⟩
        · exact hInv.2.2.1 kv hmem

theorem sigKindGenSpkLeg_pres (K : ℕ) (sA : sig1KeyActiveStTy.denote)
    (x : (Ty.prod .nat .nat : PT).denote) (hInv : SigActiveBaseInv P sA) :
    ∀ r ∈ support (simulateQ (primElimL sigAndDdhSpec P)
        ((sigKindGenSpkLeg K).eval (.cons sA (.cons x .nil)))),
      SigActiveBaseInv P r.2 := by
  simp only [sigKindGenSpkLeg, letV, bindV, Comp.eval, pure_bind]
  split_ifs
  · intro r hr
    simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff, Expr.eval, v_zero_eval'] at hr
    exact hr ▸ hInv
  · rw [simulateQ_bind]; intro r hr; obtain ⟨res, hres, hr'⟩ := (mem_support_bind_iff _ _ _).mp hr
    simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff, Expr.eval, v_eval_cons', v_zero_eval'] at hr'
    exact hr' ▸ sig1KeyTargetGenSpkB_pres P K _ _ _ (by simpa [Expr.eval, v_eval_cons', v_zero_eval'] using hInv) res hres
  · rw [simulateQ_bind, liftGdhToSigDdh_eval, simulateQ_primElimL_embedGdhSigDdh]
    intro r hr; obtain ⟨res, hres, hr'⟩ := (mem_support_bind_iff _ _ _).mp hr
    simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff, s1Pk, Expr.eval, v_eval_cons', v_zero_eval'] at hr'
    exact hr' ▸ ⟨hInv.1, wrapSim2_pres P _ _ _ (genSpkGdh2B_pres P K _ _ _ _ _
      (by simp [smBase, Expr.eval, v_eval_cons', v_zero_eval'])
      (by simpa [pa2V, pa2Mk, s1Pk, Expr.eval, v_eval_cons', v_zero_eval'] using hInv.1)
      (by simpa [s1Fg, Expr.eval, v_eval_cons', v_zero_eval'] using hInv.2)) res (embedGdhSigDdh_support_mem hres)⟩

theorem sigWrapGdh2NoFgLeg_pres {qPayTy : PT}
    (gdhBody : Var [params2Ty, sig1KeyStTy, sig1KeyActiveStTy, qPayTy] params2Ty →
      Var [simTy, params2Ty, sig1KeyStTy, sig1KeyActiveStTy, qPayTy] simTy →
      Var [keyIndStateTy, simTy, params2Ty, sig1KeyStTy, sig1KeyActiveStTy, qPayTy] keyIndStateTy →
      Var [sig1KeyActiveStTy, qPayTy] qPayTy →
      Comp pqxdhOps pqGapDhIface
        [keyIndStateTy, simTy, params2Ty, sig1KeyStTy, sig1KeyActiveStTy, qPayTy]
        (.prod keyIndRespTy gdhState2Ty))
    (hBody : ∀ (b : keyIndStateTy.denote) (s : simTy.denote) (p2 : params2Ty.denote)
      (g : sig1KeyStTy.denote) (sA : sig1KeyActiveStTy.denote) (q : qPayTy.denote),
      b = s.1 → (∃ v0, p2.2.1 = P.x25519Base v0) → SimBaseInv P s →
      ∀ r ∈ support (simulateQ (primElimL gapDhOracleSpec P)
          ((gdhBody .zero .zero .zero (.succ .zero)).eval
            (.cons b (.cons s (.cons p2 (.cons g (.cons sA (.cons q .nil)))))))),
        SimBaseInv P r.2.2)
    (sA : sig1KeyActiveStTy.denote) (q : qPayTy.denote) (hInv : SigActiveBaseInv P sA) :
    ∀ r ∈ support (simulateQ (primElimL sigAndDdhSpec P)
        ((sigWrapGdh2NoFgLeg gdhBody).eval (.cons sA (.cons q .nil)))),
      SigActiveBaseInv P r.2 := by
  simp only [sigWrapGdh2NoFgLeg, letV, bindV, Comp.eval, pure_bind]
  split_ifs
  · intro r hr
    simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff, Expr.eval, v_zero_eval'] at hr
    exact hr ▸ hInv
  · rw [simulateQ_bind, liftGdhToSigDdh_eval, simulateQ_primElimL_embedGdhSigDdh]
    intro r hr; obtain ⟨res, hres, hr'⟩ := (mem_support_bind_iff _ _ _).mp hr
    simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff, s1Pk, Expr.eval, v_eval_cons', v_zero_eval'] at hr'
    exact hr' ▸ ⟨hInv.1, hBody _ _ _ _ _ _ rfl hInv.1 hInv.2 res (embedGdhSigDdh_support_mem hres)⟩

end BaseInv

/-! ## Arm refinement -/

section Arms

variable (P : Primitives) (S : Setup)

/-- An arm of the hoisted handler refines the unhoisted one up to `CoinDropRel` and `liftKSR`,
while preserving `SigKindBaseInv` on the unhoisted execution. -/
@[expose] def ArmRefS {A : Ty pqAtomicSig}
    (c c' : Comp pqAtomicOps _root_.ReductionDsl.pqSigAndDdhIface
      [A, sig1KeyActiveKindStTy, (pqKeyIndCodec S).Q]
      (.prod (pqKeyIndCodec S).R sig1KeyActiveKindStTy)) : Prop :=
  ∀ a sK q, SigKindBaseInv P sK →
    CoinDropRel
      (simulateQ (primElimL sigAndDdhSpec P)
        (c'.eval (.cons a (.cons (liftKS P sK) (.cons q .nil)))))
      (liftKSR P S <$> simulateQ (primElimL sigAndDdhSpec P)
        (c.eval (.cons a (.cons sK (.cons q .nil))))) ∧
    ∀ p ∈ support (simulateQ (primElimL sigAndDdhSpec P)
        (c.eval (.cons a (.cons sK (.cons q .nil))))),
      SigKindBaseInv P p.2

theorem noFgArm_ref_under {A : Ty pqAtomicSig} {Pt : PT}
    (payE : Expr pqAtomicOps [A, sig1KeyActiveKindStTy, (pqKeyIndCodec S).Q] (embedTy Pt))
    (leg legH : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface
      [sig1KeyActiveStTy, Pt] (.prod keyIndRespTy sig1KeyActiveStTy))
    (hU : leg.queries tlSigDdhKeyInd.unsupportedW (fun _ => 0) = 0)
    (hUH : legH.queries tlSigDdhKeyInd.unsupportedW (fun _ => 0) = 0)
    (hLeg : ∀ sA x, SigActiveBaseInv P sA →
      simulateQ (primElimL sigAndDdhSpec P) (legH.eval (.cons (liftSA P sA) (.cons x .nil))) =
        liftSNR P <$> simulateQ (primElimL sigAndDdhSpec P) (leg.eval (.cons sA (.cons x .nil))))
    (hPres : ∀ sA x, SigActiveBaseInv P sA →
      ∀ r ∈ support (simulateQ (primElimL sigAndDdhSpec P) (leg.eval (.cons sA (.cons x .nil)))),
        SigActiveBaseInv P r.2)
    (hPay : ∀ a sK q, payE.eval (.cons a (.cons (liftKS P sK) (.cons q .nil))) =
      payE.eval (.cons a (.cons sK (.cons q .nil)))) :
    ArmRefS P S (liftSigDdhNoFgArm S payE leg) (liftSigDdhNoFgArm S payE legH) := by
  intro a sK q hInv
  obtain ⟨stL, sh, rfl⟩ := exists_embed sK
  rw [sigKindBaseInv_embed] at hInv
  have hp : payE.eval (.cons a (.cons (embedVal sig1KeyActiveStTy stL, sh) (.cons q .nil))) =
      embedVal Pt (projVal Pt
        (payE.eval (.cons a (.cons (embedVal sig1KeyActiveStTy stL, sh) (.cons q .nil))))) :=
    (embedVal_projVal _ _).symm
  have hp' := (hPay a _ q).trans hp
  rw [liftKS_embed] at hp'
  rw [liftKS_embed, noFgArm_eval S payE legH hUH a _ sh q _ hp',
    noFgArm_eval S payE leg hU a stL sh q _ hp, simulateQ_map, simulateQ_map]
  refine ⟨?_, ?_⟩
  · refine CoinDropRel.of_eq ?_
    rw [hLeg stL _ hInv, Functor.map_map, Functor.map_map]
    congr 1; funext r
    simp only [liftKSR, liftSNR, Prod.map, id]
    rw [liftKS_embed]
  · intro p hp0
    rw [support_map, Set.mem_image] at hp0
    obtain ⟨r, hr, rfl⟩ := hp0
    rw [sigKindBaseInv_embed]
    exact hPres stL _ hInv r hr

theorem noFgArm_ref {A : Ty pqAtomicSig} {Pt : PT}
    (payE : Expr pqAtomicOps [A, sig1KeyActiveKindStTy, (pqKeyIndCodec S).Q] (embedTy Pt))
    (leg : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface
      [sig1KeyActiveStTy, Pt] (.prod keyIndRespTy sig1KeyActiveStTy))
    (hUnsup : leg.queries tlSigDdhKeyInd.unsupportedW (fun _ => 0) = 0)
    (hLeg : ∀ sA x, leg.eval (.cons (liftSA P sA) (.cons x .nil)) =
      liftSNR P <$> leg.eval (.cons sA (.cons x .nil)))
    (hPres : ∀ sA x, SigActiveBaseInv P sA →
      ∀ r ∈ support (simulateQ (primElimL sigAndDdhSpec P) (leg.eval (.cons sA (.cons x .nil)))),
        SigActiveBaseInv P r.2)
    (hPay : ∀ a sK q, payE.eval (.cons a (.cons (liftKS P sK) (.cons q .nil))) =
      payE.eval (.cons a (.cons sK (.cons q .nil)))) :
    ArmRefS P S (liftSigDdhNoFgArm S payE leg) (liftSigDdhNoFgArm S payE leg) :=
  noFgArm_ref_under P S payE leg leg hUnsup hUnsup
    (fun sA x _ => by rw [hLeg, simulateQ_map]) hPres hPay

theorem sessArm_ref {A : Ty pqAtomicSig} {Pt : PT}
    (payE : Expr pqAtomicOps [A, sig1KeyActiveKindStTy, (pqKeyIndCodec S).Q] (embedTy Pt))
    (leg legH : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface
      [.prod sig1KeyActiveStTy fgSessCtrTy, Pt] sigSessOutTy)
    (hU : leg.queries tlSigDdhKeyInd.unsupportedW (fun _ => 0) = 0)
    (hUH : legH.queries tlSigDdhKeyInd.unsupportedW (fun _ => 0) = 0)
    (hRef : ∀ st fg x, SigActiveBaseInv P st →
      CoinDropRel
        (simulateQ (primElimL sigAndDdhSpec P) (legH.eval (.cons (liftSA P st, fg) (.cons x .nil))))
        (liftSR P <$> simulateQ (primElimL sigAndDdhSpec P)
          (leg.eval (.cons (st, fg) (.cons x .nil)))))
    (hPres : ∀ st fg x, SigActiveBaseInv P st →
      ∀ r ∈ support (simulateQ (primElimL sigAndDdhSpec P)
          (leg.eval (.cons (st, fg) (.cons x .nil)))),
        SigActiveBaseInv P r.2.1)
    (hPay : ∀ a sK q, payE.eval (.cons a (.cons (liftKS P sK) (.cons q .nil))) =
      payE.eval (.cons a (.cons sK (.cons q .nil)))) :
    ArmRefS P S (liftSigDdhSessArm S payE leg) (liftSigDdhSessArm S payE legH) := by
  intro a sK q hInv
  obtain ⟨stL, sh, rfl⟩ := exists_embed sK
  rw [sigKindBaseInv_embed] at hInv
  have hp : payE.eval (.cons a (.cons (embedVal sig1KeyActiveStTy stL, sh) (.cons q .nil))) =
      embedVal Pt (projVal Pt
        (payE.eval (.cons a (.cons (embedVal sig1KeyActiveStTy stL, sh) (.cons q .nil))))) :=
    (embedVal_projVal _ _).symm
  have hp' := (hPay a _ q).trans hp
  rw [liftKS_embed] at hp'
  have hSc : (sh.1, sh.2.1) = embedVal fgSessCtrTy (projVal fgSessCtrTy (sh.1, sh.2.1)) :=
    (embedVal_projVal fgSessCtrTy (sh.1, sh.2.1)).symm
  rw [liftKS_embed, sessArm_eval S payE legH hUH a _ _ sh hSc q _ hp',
    sessArm_eval S payE leg hU a stL _ sh hSc q _ hp, simulateQ_map, simulateQ_map]
  refine ⟨?_, ?_⟩
  · have hm := (hRef stL (projVal fgSessCtrTy (sh.1, sh.2.1))
        (projVal Pt (payE.eval (.cons a (.cons (embedVal sig1KeyActiveStTy stL, sh) (.cons q .nil)))))
        hInv).map (fun r => (embedVal keyIndRespTy r.1,
        (embedVal sig1KeyActiveStTy r.2.1,
          ((embedVal fgSessCtrTy r.2.2).1, ((embedVal fgSessCtrTy r.2.2).2, sh.2.2)))))
    simp only [Functor.map_map] at hm ⊢
    convert hm using 2
    funext r
    simp only [liftKSR, liftSR, Prod.map, id]
    rw [liftKS_embed]
  · intro p hp0
    rw [support_map, Set.mem_image] at hp0
    obtain ⟨r, hr, rfl⟩ := hp0
    rw [sigKindBaseInv_embed]
    exact hPres stL _ _ hInv r hr

theorem roArm_ref (f : KeyIndKFuels) :
    ArmRefS P S (sigKindRoArm S f) (sigKindRoArm S f) := by
  intro a sK q hInv
  rcases sK with ⟨⟨tp?, ⟨smA, ⟨ord, ⟨pk, ⟨bud, fg?⟩⟩⟩⟩⟩, shA⟩
  have hHasFg : ∀ (m : (embedTy simTy).denote) qVal, (sigHasForgeryAtomicE (.fst .v1) :
      Expr pqAtomicOps [PB 192, sig1KeyActiveKindStTy, (pqKeyIndCodec S).Q] .bool).eval
      (.cons a (.cons ((tp?, (m, (ord, (pk, (bud, fg?))))), shA) (.cons qVal .nil))) =
      fg?.isSome := by
    intro m qVal
    dsimp [sigHasForgeryAtomicE, isSomeE, saInner, s1Forgery, mapExpr, exprRename,
      Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK.ren1,
      Computational.Proofs.SignalPqxdh.AtomicLift.liftRen, embedVar, Expr.eval, Expr.v1, Env.get]
    cases fg? <;> rfl
  simp only [liftKS]
  cases fg? with
  | some fv =>
    simp only [sigKindRoArm, Comp.eval, hHasFg, Option.isSome_some, ↓reduceIte, simulateQ_pure,
      map_pure]
    refine ⟨.refl _, ?_⟩
    intro p hp0
    simp only [support_pure, Set.mem_singleton_iff, Expr.eval, Env.get, Expr.v1] at hp0
    exact hp0 ▸ hInv
  | none =>
    have hGetFg : (Expr.pair (sigGetFgAtomicE (.fst .v1)) (.snd .v1)).eval
        (.cons a (.cons ((tp?, (smA, (ord, (pk, (bud, none))))), shA) (.cons q .nil))) =
        (smA, shA) := by
      dsimp [sigGetFgAtomicE, saInner, s1Fg, mapExpr, exprRename,
        Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK.ren1,
        Computational.Proofs.SignalPqxdh.AtomicLift.liftRen, embedVar, Expr.eval, Expr.v1, Env.get]
      rfl
    have hV0 : (Expr.v0 : Expr pqAtomicOps [PB 192, sig1KeyActiveKindStTy, (pqKeyIndCodec S).Q]
        (PB 192)).eval
        (.cons a (.cons ((tp?, (smA, (ord, (pk, (bud, none))))), shA) (.cons q .nil))) = a := rfl
    simp only [sigKindRoArm, Comp.eval, hHasFg, Option.isSome_none, Bool.false_eq_true,
      ↓reduceIte, runAt2_eval]
    refine ⟨?_, ?_⟩
    · refine CoinDropRel.of_eq ?_
      have h := roParsedShadowAtomicC_lift P gdhLift1Key f (smA, shA) a
      change simulateQ _ ((roParsedShadowAtomicC gdhLift1Key f).eval
          (.cons (liftSh P (smA, shA)) (.cons a .nil)) >>= _) = _
      rw [h, bind_map_left, simulateQ_bind, simulateQ_bind, map_bind]
      refine bind_congr fun out => ?_
      simp only [simulateQ_pure, map_pure]
      rfl
    · intro p hp0
      rw [hGetFg, hV0] at hp0
      have hp1 := mem_support_simulateQ _ _ hp0
      rw [mem_support_bind_iff] at hp1
      obtain ⟨out, hout, hp2⟩ := hp1
      simp only [support_pure, Set.mem_singleton_iff, Expr.eval] at hp2
      subst hp2
      exact ⟨hInv.1, roParsedShadowAtomicC_pres P gdhLift1Key f smA shA a hInv.2 out
        (by with_reducible exact hout)⟩

theorem noneArm_ref :
    ArmRefS P S (A := .unit) (.ret (.pair atomicRNoneE .v1))
      (.ret (.pair atomicRNoneE .v1)) := by
  intro a sK q hInv
  simp only [Comp.eval, simulateQ_pure, map_pure]
  refine ⟨.refl _, ?_⟩
  intro p hp
  simp only [support_pure, Set.mem_singleton_iff, Expr.eval, Env.get, Expr.v1] at hp
  exact hp ▸ hInv

-- Arm computation type of the sig KeyInd kind dispatch.
set_option quotPrecheck false in
local notation "SArmC " S:max R:max =>
  Comp pqAtomicOps _root_.ReductionDsl.pqSigAndDdhIface
    [_, sig1KeyActiveKindStTy, (pqKeyIndCodec S).Q] R

/-- 14-way dispatch preserves arm refinement and `SigKindBaseInv`. -/
theorem dispatch_ref
    {a1 a1' : SArmC S _}
    {a2 a2' : SArmC S _}
    {a3 a3' : SArmC S _}
    {a4 a4' : SArmC S _}
    {a5 a5' : SArmC S _}
    {a6 a6' : SArmC S _}
    {a7 a7' : SArmC S _}
    {a8 a8' : SArmC S _}
    {a9 a9' : SArmC S _}
    {a10 a10' : SArmC S _}
    {a11 a11' : SArmC S _}
    {a12 a12' : SArmC S _}
    {a13 a13' : SArmC S _}
    {a14 a14' : SArmC S _}
    (h1 : ArmRefS P S a1 a1') (h2 : ArmRefS P S a2 a2') (h3 : ArmRefS P S a3 a3')
    (h4 : ArmRefS P S a4 a4') (h5 : ArmRefS P S a5 a5') (h6 : ArmRefS P S a6 a6')
    (h7 : ArmRefS P S a7 a7') (h8 : ArmRefS P S a8 a8') (h9 : ArmRefS P S a9 a9')
    (h10 : ArmRefS P S a10 a10') (h11 : ArmRefS P S a11 a11') (h12 : ArmRefS P S a12 a12')
    (h13 : ArmRefS P S a13 a13') (h14 : ArmRefS P S a14 a14')
    (sK : sig1KeyActiveKindStTy.denote) (t : KeyIndQuery S) (hInv : SigKindBaseInv P sK) :
    CoinDropRel
      (simulateQ (primElimL sigAndDdhSpec P)
        ((dispatchKeyIndQ S .v1 a1' a2' a3' a4' a5' a6' a7' a8' a9' a10' a11' a12' a13' a14').eval
          (.cons (liftKS P sK) (.cons ((pqKeyIndCodec S).qenc t) .nil))))
      (liftKSR P S <$> simulateQ (primElimL sigAndDdhSpec P)
        ((dispatchKeyIndQ S .v1 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14).eval
          (.cons sK (.cons ((pqKeyIndCodec S).qenc t) .nil)))) ∧
    ∀ p ∈ support (simulateQ (primElimL sigAndDdhSpec P)
        ((dispatchKeyIndQ S .v1 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14).eval
          (.cons sK (.cons ((pqKeyIndCodec S).qenc t) .nil)))),
      SigKindBaseInv P p.2 := by
  rw [dispatchKeyIndQ_eval, dispatchKeyIndQ_eval]
  cases t <;> first
    | exact h1 _ _ _ hInv | exact h2 _ _ _ hInv | exact h3 _ _ _ hInv | exact h4 _ _ _ hInv
    | exact h5 _ _ _ hInv | exact h6 _ _ _ hInv | exact h7 _ _ _ hInv | exact h8 _ _ _ hInv
    | exact h9 _ _ _ hInv | exact h10 _ _ _ hInv | exact h11 _ _ _ hInv | exact h12 _ _ _ hInv
    | exact h13 _ _ _ hInv | exact h14 _ _ _ hInv

/-! ### Per-arm instances -/

private theorem wrapBase2Arm_ref {A : Ty pqAtomicSig} {Pt : PT}
    (payE : Expr pqAtomicOps [A, sig1KeyActiveKindStTy, (pqKeyIndCodec S).Q] (embedTy Pt))
    (body : Var [keyIndStateTy, simTy, params2Ty, sig1KeyStTy, sig1KeyActiveStTy, Pt] keyIndStateTy →
      Var [sig1KeyActiveStTy, Pt] Pt →
      Comp pqxdhOps pqPrimIface [keyIndStateTy, simTy, params2Ty, sig1KeyStTy, sig1KeyActiveStTy, Pt]
        (.prod keyIndRespTy keyIndStateTy))
    (hU : ∀ bSt q, (body bSt q).queries keyIndUnsupportedPrimW (fun _ => 0) = 0)
    (hLift : ∀ sA x,
      (sigWrapGdh2NoFgLeg fun pa sm bSt q => wrapBase2 pa sm (body bSt q)).eval (.cons (liftSA P sA) (.cons x .nil)) =
        liftSNR P <$> (sigWrapGdh2NoFgLeg fun pa sm bSt q => wrapBase2 pa sm (body bSt q)).eval (.cons sA
            (.cons x .nil)))
    (hPres : ∀ (b : keyIndStateTy.denote) (s : simTy.denote) (p2 : params2Ty.denote)
      (g : sig1KeyStTy.denote) (sA : sig1KeyActiveStTy.denote) (q : Pt.denote),
      b = s.1 → SimBaseInv P s →
      ∀ r ∈ support ((body .zero (.succ .zero)).eval (.cons b (.cons s (.cons p2 (.cons g (.cons sA
          (.cons q .nil))))))),
        BaseKeysInv P r.2 s.2.2.2.2)
    (hPay : ∀ a sK q, payE.eval (.cons a (.cons (liftKS P sK) (.cons q .nil))) =
      payE.eval (.cons a (.cons sK (.cons q .nil)))) :
    ArmRefS P S
      (liftSigDdhNoFgArm S payE (sigWrapGdh2NoFgLeg fun pa sm bSt q => wrapBase2 pa sm (body bSt q)))
      (liftSigDdhNoFgArm S payE (sigWrapGdh2NoFgLeg fun pa sm bSt q => wrapBase2 pa sm (body bSt q))) :=
  noFgArm_ref P S _ _
    (sigWrapGdh2NoFgLeg_unsup _ fun _ _ bSt q => by rw [wrapBase2_unsup, hU]) hLift
    (sigWrapGdh2NoFgLeg_pres P _ fun b s p2 g sA q hb _ hs r hr =>
      wrapBase2_pres P _ _ _ _ (hPres b s p2 g sA q hb hs) r (mem_support_simulateQ _ _ hr))
    hPay

theorem initPrinArm_ref (K : ℕ) :
    ArmRefS P S
      (liftSigDdhNoFgArm S (aop (.finVal S.N_id) .v0) (sigKindInitPrinLeg K))
      (liftSigDdhNoFgArm S (aop (.finVal S.N_id) .v0) (sigKindInitPrinLeg K)) :=
  noFgArm_ref P S _ _ (sigKindInitPrinLeg_unsup K) (sigKindInitPrinLeg_lift P K)
    (sigKindInitPrinLeg_pres P K) (fun _ _ _ => rfl)

theorem corruptArm_ref (K : ℕ) :
    ArmRefS P S
      (liftSigDdhNoFgArm S (aop (.finVal S.N_id) .v0)
        (sigWrapGdh2NoFgLeg fun pa sm bSt u => wrapBase2 pa sm (corruptB K bSt u)))
      (liftSigDdhNoFgArm S (aop (.finVal S.N_id) .v0)
        (sigWrapGdh2NoFgLeg fun pa sm bSt u => wrapBase2 pa sm (corruptB K bSt u))) :=
  wrapBase2Arm_ref P S _ (fun bSt u => corruptB K bSt u) (fun _ _ => corruptB_unsup K _ _)
    (sigCorruptLeg_lift P K) (fun _ _ _ _ _ _ hb hs => corruptB_pres P K _ _ _ _
        (by simpa [hb] using hs)) (fun _ _ _ => rfl)

theorem genSpkArm_ref (hP : CryptoWellFormedPrimitivesδ P) (K : ℕ) :
    ArmRefS P S
      (liftSigDdhNoFgArm S (finPairToNatE S.N_id S.N_recv .v0) (sigKindGenSpkLeg K))
      (liftSigDdhNoFgArm S (finPairToNatE S.N_id S.N_recv .v0) (sigKindGenSpkLegH K)) :=
  noFgArm_ref_under P S _ _ _ (sigKindGenSpkLeg_unsup K) (sigKindGenSpkLegH_unsup K)
    (fun sA x hInv => sigKindGenSpkLegH_ref P K hP sA x
      (by obtain ⟨sk0, hsk0⟩ := hInv.1; rw [hsk0]; exact (hP.x25519Base_len sk0).le))
    (sigKindGenSpkLeg_pres P K) (fun _ _ _ => rfl)

theorem genOpkArm_ref (K : ℕ) :
    ArmRefS P S
      (liftSigDdhNoFgArm S (finTripleToNatE S.N_id S.N_recv S.N_opk .v0)
        (sigWrapGdh2NoFgLeg fun pa sm bSt x => wrapSim2 pa (genOpkGdh2B K pa sm bSt x)))
      (liftSigDdhNoFgArm S (finTripleToNatE S.N_id S.N_recv S.N_opk .v0)
        (sigWrapGdh2NoFgLeg fun pa sm bSt x => wrapSim2 pa (genOpkGdh2B K pa sm bSt x))) :=
  noFgArm_ref P S _ _
    (sigWrapGdh2NoFgLeg_unsup _ fun _ _ _ _ => by rw [wrapSim2_unsup, genOpkGdh2B_unsup])
    (sigGenOpkLeg_lift P K)
    (sigWrapGdh2NoFgLeg_pres P _ fun b s p2 _ _ _ hb hp2 hs =>
      wrapSim2_pres P _ _ _ (genOpkGdh2B_pres P K _ _ _ _ _ hb
        (by simpa [pa2V, Expr.eval, Env.get] using hp2) hs))
    (fun _ _ _ => rfl)

private theorem sigKindInitiateSessLeg_pres (f : KeyIndKFuels) (hasOpk : Bool)
    (st : sig1KeyActiveStTy.denote) (fg : fgSessCtrTy.denote) (x : initQTy.denote)
    (hInv : SigActiveBaseInv P st) :
    ∀ r ∈ support (simulateQ (primElimL sigAndDdhSpec P)
        ((sigKindInitiateSessLeg S f hasOpk).eval (.cons (st, fg) (.cons x .nil)))),
      SigActiveBaseInv P r.2.1 := by
  intro r hr; have hr0 := mem_support_simulateQ _ _ hr; clear hr; revert r hr0
  simp only [sigKindInitiateSessLeg, letV, bindV]
  refine supp_let_eq _ _ _ fun stA hstA => supp_let_any _ _ _ fun fgSc =>
    supp_ite _ _ _ _ (by simp only [Expr.eval, v_zero_eval'] at hstA; subst hstA; exact supp_ret _ _ (by simpa [Expr.eval, v_eval_cons', v_zero_eval'] using hInv))
      (supp_let_any _ _ _ fun bu => supp_bind _ _ _ fun fgOut =>
        supp_ite _ _ _ _ (by simp only [Expr.eval, v_zero_eval'] at hstA; subst hstA; exact supp_ret _ _ (by simpa [s1Fg, s1Pk, Expr.eval, v_eval_cons', v_zero_eval'] using hInv))
          (supp_let_eq _ _ _ fun s hs => supp_let_any _ _ _ fun pa => supp_let_eq _ _ _ fun sm hsm => supp_let_eq _ _ _ fun bSt hbSt => ?_))
  simp only [smBase, Expr.eval, v_eval_cons', v_zero_eval'] at hstA hs hsm hbSt; subst hstA hs hsm hbSt
  intro r hr1
  simp only [Comp.eval, liftGdhToSigDdh_eval, mem_support_bind_iff, support_pure, Set.mem_singleton_iff, Expr.eval,
      v_eval_cons', v_zero_eval'] at hr1
  obtain ⟨res, hres, rfl⟩ := hr1
  exact ⟨hInv.1, initiateGdh2ShadowB_pres P S f _ _ _ _ hasOpk _ _ (by simp [v_eval_cons', v_zero_eval'])
      (by simpa [v_eval_cons', v_zero_eval'] using hInv.2) res (embedGdhSigDdh_support_mem hres)⟩

private theorem supp_bind_liftGdh_ret {Δ : List PT}
    (c : Comp pqxdhOps pqGapDhIface Δ (.prod keyIndRespTy (.prod simTy fgSessCtrTy)))
    (e : Expr pqxdhOps (.prod keyIndRespTy (.prod simTy fgSessCtrTy) :: Δ) sigSessOutTy)
    (env : Env Δ) (Q : sigSessOutTy.denote → Prop)
    (h : ∀ res ∈ support (c.eval env), Q (e.eval (.cons res env))) :
    ∀ r ∈ support ((Comp.bind (liftGdhToSigDdh c) (.ret e)).eval env), Q r := by
  intro r hr
  simp only [Comp.eval, liftGdhToSigDdh_eval, mem_support_bind_iff, support_pure,
    Set.mem_singleton_iff] at hr
  obtain ⟨res, hres, rfl⟩ := hr
  exact h res (embedGdhSigDdh_support_mem hres)

private theorem sigKindAcceptOpkSessLeg_pres (f : KeyIndKFuels)
    (st : sig1KeyActiveStTy.denote) (fg : fgSessCtrTy.denote) (x : accQTy.denote)
    (hInv : SigActiveBaseInv P st) :
    ∀ r ∈ support (simulateQ (primElimL sigAndDdhSpec P)
        ((sigKindAcceptOpkSessLeg S f).eval (.cons (st, fg) (.cons x .nil)))),
      SigActiveBaseInv P r.2.1 := by
  intro r hr; have hr0 := mem_support_simulateQ _ _ hr; clear hr; revert r hr0
  unfold sigKindAcceptOpkSessLeg; dsimp only [letV, bindV]
  refine supp_let_eq _ _ _ fun stA hstA => supp_let_any _ _ _ fun fgSc =>
    supp_ite _ _ _ _ (by simp only [Expr.eval, v_zero_eval'] at hstA; subst hstA; exact supp_ret _ _ (by simpa [Expr.eval, v_eval_cons', v_zero_eval'] using hInv))
      (supp_let_eq _ _ _ fun s hs => supp_let_any _ _ _ fun pa => supp_let_eq _ _ _ fun sm hsm => supp_let_eq _ _ _ fun bSt hbSt => ?_)
  simp only [smBase, Expr.eval, v_eval_cons', v_zero_eval'] at hstA hs hsm hbSt; subst hstA hs hsm hbSt
  refine supp_bind_liftGdh_ret _ _ _ _ fun res hres => ?_
  simp only [Expr.eval, v_eval_cons', v_zero_eval']
  refine ⟨hInv.1, ?_⟩
  with_reducible refine acceptOpkGdh2ShadowB_pres P S f _ _ _ _ _ _ ?_ ?_ res hres
  · simp [v_eval_cons', v_zero_eval']
  · simpa [v_eval_cons', v_zero_eval'] using hInv.2

private theorem sigKindAcceptNoOpkSessLeg_pres (f : KeyIndKFuels)
    (st : sig1KeyActiveStTy.denote) (fg : fgSessCtrTy.denote) (x : accQTy.denote)
    (hInv : SigActiveBaseInv P st) :
    ∀ r ∈ support (simulateQ (primElimL sigAndDdhSpec P)
        ((sigKindAcceptNoOpkSessLeg S f).eval (.cons (st, fg) (.cons x .nil)))),
      SigActiveBaseInv P r.2.1 := by
  intro r hr; have hr0 := mem_support_simulateQ _ _ hr; clear hr; revert r hr0
  unfold sigKindAcceptNoOpkSessLeg; dsimp only [letV, bindV]
  refine supp_let_eq _ _ _ fun stA hstA => supp_let_any _ _ _ fun fgSc =>
    supp_ite _ _ _ _ (by simp only [Expr.eval, v_zero_eval'] at hstA; subst hstA; exact supp_ret _ _ (by simpa [Expr.eval, v_eval_cons', v_zero_eval'] using hInv))
      (supp_let_eq _ _ _ fun s hs => supp_let_eq _ _ _ fun sm hsm => supp_let_eq _ _ _ fun bSt hbSt => ?_)
  simp only [smBase, Expr.eval, v_eval_cons', v_zero_eval'] at hstA hs hsm hbSt; subst hstA hs hsm hbSt
  refine supp_bind_liftGdh_ret _ _ _ _ fun res hres => ?_
  simp only [Expr.eval, v_eval_cons', v_zero_eval']
  refine ⟨hInv.1, ?_⟩
  with_reducible refine acceptNoOpkGdhShadowB_pres P S f _ _ _ _ _ ?_ ?_ res hres
  · simp [v_eval_cons', v_zero_eval']
  · simpa [v_eval_cons', v_zero_eval'] using hInv.2

theorem initiateArm_ref (hP : CryptoWellFormedPrimitivesδ P) (f : KeyIndKFuels) (N_s : ℕ)
    (hasOpk : Bool) :
    ArmRefS P S
      (liftSigDdhSessArm S (initPayToNatE N_s S .v0) (sigKindInitiateSessLeg S f hasOpk))
      (liftSigDdhSessArm S (initPayToNatE N_s S .v0) (sigKindInitiateSessLegH S f hasOpk)) :=
  sessArm_ref (Pt := initQTy) P S (initPayToNatE N_s S .v0)
    (sigKindInitiateSessLeg S f hasOpk) (sigKindInitiateSessLegH S f hasOpk)
    (sigKindInitiateSessLeg_unsup S f hasOpk) (sigKindInitiateSessLegH_unsup S f hasOpk)
    (fun st fg x hInv => sigKindInitiateSessLeg_ref P hP S f hasOpk st fg x hInv.2)
    (sigKindInitiateSessLeg_pres P S f hasOpk) (fun _ _ _ => rfl)

theorem acceptOpkArm_ref (f : KeyIndKFuels) (N_o : ℕ) :
    ArmRefS P S
      (liftSigDdhSessArm S (accPayToNatE N_o S .v0) (sigKindAcceptOpkSessLeg S f))
      (liftSigDdhSessArm S (accPayToNatE N_o S .v0) (sigKindAcceptOpkSessLegH S f)) :=
  sessArm_ref (Pt := accQTy) P S (accPayToNatE N_o S .v0)
    (sigKindAcceptOpkSessLeg S f) (sigKindAcceptOpkSessLegH S f)
    (sigKindAcceptOpkSessLeg_unsup S f) (sigKindAcceptOpkSessLegH_unsup S f)
    (fun st fg x _ => CoinDropRel.of_eq (sigKindAcceptOpkSessLeg_ref P S f st fg x).symm)
    (sigKindAcceptOpkSessLeg_pres P S f) (fun _ _ _ => rfl)

theorem acceptNoOpkArm_ref (f : KeyIndKFuels) (N_o : ℕ) :
    ArmRefS P S
      (liftSigDdhSessArm S (accPayToNatE N_o S .v0) (sigKindAcceptNoOpkSessLeg S f))
      (liftSigDdhSessArm S (accPayToNatE N_o S .v0) (sigKindAcceptNoOpkSessLegH S f)) :=
  sessArm_ref (Pt := accQTy) P S (accPayToNatE N_o S .v0)
    (sigKindAcceptNoOpkSessLeg S f) (sigKindAcceptNoOpkSessLegH S f)
    (sigKindAcceptNoOpkSessLeg_unsup S f) (sigKindAcceptNoOpkSessLegH_unsup S f)
    (fun st fg x _ => CoinDropRel.of_eq (sigKindAcceptNoOpkSessLeg_ref P S f st fg x).symm)
    (sigKindAcceptNoOpkSessLeg_pres P S f) (fun _ _ _ => rfl)

theorem testArm_ref (K : ℕ) :
    ArmRefS P S
      (liftSigDdhNoFgArm S (finSidToNatExpr S .v0)
        (sigWrapGdh2NoFgLeg fun pa sm bSt sid => wrapBase2 pa sm (testB K bSt sid)))
      (liftSigDdhNoFgArm S (finSidToNatExpr S .v0)
        (sigWrapGdh2NoFgLeg fun pa sm bSt sid => wrapBase2 pa sm (testB K bSt sid))) :=
  wrapBase2Arm_ref P S _ (fun bSt sid => testB K bSt sid) (fun _ _ => testB_unsup K _ _)
    (sigTestLeg_lift P K) (fun _ _ _ _ _ _ hb hs => testB_pres P K _ _ _ _ (by simpa [hb] using hs))
    (fun a _ _ => by rcases a with a | a | a | a <;> rfl)

theorem revealArm_ref (K : ℕ) :
    ArmRefS P S
      (liftSigDdhNoFgArm S (finSidToNatExpr S .v0)
        (sigWrapGdh2NoFgLeg fun pa sm bSt sid => wrapBase2 pa sm (revealB K bSt sid)))
      (liftSigDdhNoFgArm S (finSidToNatExpr S .v0)
        (sigWrapGdh2NoFgLeg fun pa sm bSt sid => wrapBase2 pa sm (revealB K bSt sid))) :=
  wrapBase2Arm_ref P S _ (fun bSt sid => revealB K bSt sid) (fun _ _ => revealB_unsup K _ _)
    (sigRevealLeg_lift P K) (fun _ _ _ _ _ _ hb hs => revealB_pres P K _ _ _ _ (by simpa [hb] using hs))
    (fun a _ _ => by rcases a with a | a | a | a <;> rfl)

theorem registerArm_ref :
    ArmRefS P S
      (liftSigDdhNoFgArm S .v0
        (sigWrapGdh2NoFgLeg fun pa sm bSt sk => wrapSim2 pa (registerGdhB sm bSt sk)))
      (liftSigDdhNoFgArm S .v0
        (sigWrapGdh2NoFgLeg fun pa sm bSt sk => wrapSim2 pa (registerGdhB sm bSt sk))) :=
  noFgArm_ref P S _ _
    (sigWrapGdh2NoFgLeg_unsup _ fun _ _ _ _ => by rw [wrapSim2_unsup, registerGdhB_unsup])
    (sigRegisterLeg_lift P)
    (sigWrapGdh2NoFgLeg_pres P _ fun b s _ _ _ _ hb _ hs =>
      wrapSim2_pres P _ _ _ (registerGdhB_pres P _ _ _ _ hb (by simpa [hb] using hs)))
    (fun _ _ _ => rfl)

theorem revealSpkArm_ref (K : ℕ) :
    ArmRefS P S
      (liftSigDdhNoFgArm S (finPairToNatE S.N_id S.N_recv .v0)
        (sigWrapGdh2NoFgLeg fun pa sm bSt x => wrapBase2 pa sm (revealSpkB K bSt x)))
      (liftSigDdhNoFgArm S (finPairToNatE S.N_id S.N_recv .v0)
        (sigWrapGdh2NoFgLeg fun pa sm bSt x => wrapBase2 pa sm (revealSpkB K bSt x))) :=
  wrapBase2Arm_ref P S _ (fun bSt x => revealSpkB K bSt x) (fun _ _ => revealSpkB_unsup K _ _)
    (sigRevealSpkLeg_lift P K) (fun _ _ _ _ _ _ hb hs => revealSpkB_pres P K _ _ _ _ (by simpa [hb] using hs))
    (fun _ _ _ => rfl)

/-! ### Handler-level refinement -/

/-- **Handler-level refinement** of the hoisted one-key sig kind handler. -/
theorem sig1KeyKindHandleCH_ref (hP : CryptoWellFormedPrimitivesδ P) (b : QueryBudget)
    (sK : sig1KeyActiveKindStTy.denote) (t : KeyIndQuery S) (hInv : SigKindBaseInv P sK) :
    CoinDropRel
      (simulateQ (primElimL sigAndDdhSpec P) ((sig1KeyKindHandleCH S b).eval
        (.cons (liftKS P sK) (.cons ((pqKeyIndCodec S).qenc t) .nil))))
      (liftKSR P S <$> simulateQ (primElimL sigAndDdhSpec P) ((sig1KeyKindHandleC S b).eval
        (.cons sK (.cons ((pqKeyIndCodec S).qenc t) .nil)))) ∧
    ∀ p ∈ support (simulateQ (primElimL sigAndDdhSpec P) ((sig1KeyKindHandleC S b).eval
        (.cons sK (.cons ((pqKeyIndCodec S).qenc t) .nil)))),
      SigKindBaseInv P p.2 := by
  dsimp only [sig1KeyKindHandleCH, sig1KeyKindHandleC]
  exact dispatch_ref P S (initPrinArm_ref P S _) (corruptArm_ref P S _) (genSpkArm_ref P S hP _)
    (genOpkArm_ref P S _) (initiateArm_ref P S hP _ _ true) (initiateArm_ref P S hP _ _ false)
    (acceptOpkArm_ref P S _ _) (acceptNoOpkArm_ref P S _ _) (testArm_ref P S _) (roArm_ref P S _)
    (noneArm_ref P S) (revealArm_ref P S _) (registerArm_ref P S) (revealSpkArm_ref P S _) sK t hInv

end Arms

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndSigKHHandlerRefine
