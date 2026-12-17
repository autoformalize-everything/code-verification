/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.LegacySpec.Pqxdh.Security.Auth.Headline -- proof-setup: allow-public-import
public import Computational.Proofs.LegacySpec.Pqxdh.Security.CostedBudgets -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.Soundness -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.SoundnessTwoClass -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.AtomicLift
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthHandshakeHoist
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthHandshakeProofs
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthHandshakeGapDhProofs
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.Auth1KeyGapDhBounds
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.Auth1KeySigBounds
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.Auth1KeySigStepBounds
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.Auth1KeySigWire
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.Auth1KeyGapDhSessionSplit -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDhSessionSplit
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostBase
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKSimBase
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostOn
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostRo
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableCost

/-!
# Query caps for the hoisted one-key `Auth` `sig` (`a1s2KindProgH`) and `gdh` (`a1g2KindProgH`) programs (E8 lane A1)
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindSigGdhBoundsH

open OracleSpec OracleComp
open _root_.ReductionDsl (Ty Var Expr Comp CostedReduction pqAtomicSig pqAtomicOps PB
  isGameQuery onGame)
open _root_.SignalPqxdh (PrimBaseSpec Setup QueryBudget Bytes AuthQuery AuthAdversary
  BoundedAdv authSpec sigAndDdhSpec isPrimQuery)
open _root_.SignalPqxdh.LegacyCosted (pqSig pqxdhOps pqGapDhIface pqSigAndDdhIface
  chalIfacePrimQueryWeight)
open _root_.SignalPqxdh.Costed (pqAuthSigAndDdhIface authCodec)
open _root_.SignalPqxdh.Security (gdhPrimQueryBudget authChalIfacePrimQueryWeight
  samplerZeroQueryWeight)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd (liftBase)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh (liftGdhComp
  split_prim_eq_gdhPrimQueryBudget sigChalQ_dsl)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthHs
  (onBaseF corruptB genOpkB registerB fgRegisterC a1gInitPrin2C
   isAuthSessionQ authAdv_sessionBound_on authAdv_gameBound
   entryMatchesC ddhEqOptC ddhEqC twoSideC twoSideOptC mkSecretPosC mkPairPosC
   findHonestC resolveSigPkC koskBundleOkPowsC koskSenderOkPowsC lookupSpkSkC
   findHonestHC isGameSpkHC isGameOpkHC koskBundleOkPowsHC resolveSigPkHC
   honestPeerHC extractHC bundleLenOkE isAdvPowsC isGameSpkC isGameOpkC
   letV bindV caseOptV caseSumV findMV mapMV anyMV gdhPrimW gdhWS primW primWS
   a1gParams2Ty fgSimTy a1sRS)
open Computational.Proofs.SignalPqxdh.AtomicLift (mapComp compRename tlAuthSigDdh
  compRename_queries mapComp_queries_le tlAuthSigDdh_primW samplerZeroQueryWeight_eq authQenc_eq)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK
  (AuthKindFuels wk1 dispatchAuthQ authQueryAtomicTy authSendQAtomicTy authRecvQAtomicTy
   authRespAtomicTy aNoneAtomicE)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostBase
  (dispatchAuthQ_queries_le)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKSimBase
  (dispatchAuthQEval dispatchAuthQ_eval_qenc)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs
  (aop avlSearchResTy avlSearchPair32C avlInsertAtPathC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableCost
  (avlSearchPair32C_queries avlInsertAtPathC_queries)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK
  (seqRootEntryTy fgAuthShadowAuxTy a1g2ShadowStTy a1s2ShadowStTy fgCoreOutTy
   auxFgRootRoAvlE auxFgRootSessE auxFgRootCtrE wk0 liftCs0 liftCs1 liftGdh0 liftGdh1
   a1sCaseAPa2AtomicE a1sSimAtomicE a1sSigBAtomicE patchWithShadowC rootPatchWithShadowC
   sampleRootPair64LegC a1gInitPrin2LegC fgCorruptLegC fgGenOpkLegC fgRegisterLegC
   fgCoreArm_initPrin fgCoreArm_corrupt fgCoreArm_genOPK fgCoreArm_revealDh fgCoreArm_registerKey
   a1gWrapCoreArm a1sDelegateCoreArm a1sWrapNonSendArm
   a1gArm_initPrin a1gArm_corrupt a1gArm_genOPK a1gArm_recv a1gArm_roQuery
   a1gArm_revealDh a1gArm_registerKey
   a1sArm_initPrin a1sArm_corrupt a1sArm_genOPK a1sArm_recv a1sArm_roQuery
   a1sArm_revealDh a1sArm_registerKey)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH
  (sendBundleOkB5E fgGenSpk2CH a1gGenSpk2CH a1gGenSpk2LegCH fgCoreArm_genSPKH
   a1gArm_genSPKH a1sArm_genSPKH fgSend2ShadowCH a1sSendCheckLegCH fgCoreArm_sendH
   a1gArm_sendH a1sArm_sendH fgCoreArm_roRootQueryH a1gArm_roRootQueryH a1sArm_roRootQueryH
   a1g2KindHandleH a1s2KindHandleH a1g2KindProgH a1s2KindProgH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostRo
  (mkSecretPosAtomic_prim_le rootSessScanAtomic_prim_eq
   a1gArm_roQuery_prim_le a1sArm_roQuery_prim_le)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostOn
  (a1gArm_recv_prim_le a1sArm_recv_prim_le)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCost
  (a1g2KindInit_prim_eq a1s2KindInit_prim_eq a1g2KindFinish_prim_le a1s2KindFinish_prim_eq)

/-! ## 1. Per-arm primitive-query bounds -/

section ArmPrimBounds

private theorem liftCs1_prim_eq {a out : Ty pqSig} {Γ : List (Ty pqAtomicSig)}
    (c : Comp pqxdhOps pqSigAndDdhIface [a] out) (argE : Expr pqAtomicOps Γ (AtomicLift.embedTy a)) :
    Comp.queries (I := pqAuthSigAndDdhIface) authChalIfacePrimQueryWeight samplerZeroQueryWeight
        (liftCs1 c argE) =
      (mapComp tlAuthSigDdh c).queries authChalIfacePrimQueryWeight (fun _ => 0) :=
  (Nat.zero_add _).trans (compRename_queries (ξ := fun {_} => wk1 (Γ := Γ))
    authChalIfacePrimQueryWeight samplerZeroQueryWeight (mapComp tlAuthSigDdh c))

private theorem liftGdh1_prim_eq {a out : Ty pqSig} {Γ : List (Ty pqAtomicSig)}
    (c : Comp pqxdhOps pqGapDhIface [a] out) (argE : Expr pqAtomicOps Γ (AtomicLift.embedTy a)) :
    Comp.queries (I := pqAuthSigAndDdhIface) authChalIfacePrimQueryWeight samplerZeroQueryWeight
        (liftGdh1 c argE) =
      (mapComp tlAuthSigDdh (liftGdhComp c)).queries authChalIfacePrimQueryWeight (fun _ => 0) :=
  liftCs1_prim_eq (liftGdhComp c) argE

private theorem mapComp_prim_le {Δ : List (Ty pqSig)} {out : Ty pqSig}
    (c : Comp pqxdhOps pqSigAndDdhIface Δ out) :
    (mapComp tlAuthSigDdh c).queries authChalIfacePrimQueryWeight (fun _ => 0) ≤
      c.queries chalIfacePrimQueryWeight (fun _ => 0) :=
  mapComp_queries_le tlAuthSigDdh _ (fun _ => 0) _ tlAuthSigDdh_primW c

private theorem a1gWrapCoreArm_prim_eq (F : AuthKindFuels) {Γ : List (Ty pqAtomicSig)}
    (stE : Expr pqAtomicOps Γ a1g2ShadowStTy)
    (core : Comp pqAtomicOps pqAuthSigAndDdhIface Γ fgCoreOutTy) :
    (a1gWrapCoreArm F stE core).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight =
      core.queries authChalIfacePrimQueryWeight samplerZeroQueryWeight := by
  simp [a1gWrapCoreArm, Comp.queries, compRename_queries]

private theorem a1sDelegateCoreArm_prim_eq (F : AuthKindFuels) {Γ : List (Ty pqAtomicSig)}
    (stE : Expr pqAtomicOps Γ a1s2ShadowStTy)
    (core : Comp pqAtomicOps pqAuthSigAndDdhIface Γ fgCoreOutTy) :
    (a1sDelegateCoreArm F stE core).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight =
      core.queries authChalIfacePrimQueryWeight samplerZeroQueryWeight := by
  simp [a1sDelegateCoreArm, Comp.queries, compRename_queries]

private theorem a1sWrapNonSendArm_prim_eq (F : AuthKindFuels) {Γ : List (Ty pqAtomicSig)}
    (stE : Expr pqAtomicOps Γ a1s2ShadowStTy)
    (core : Comp pqAtomicOps pqAuthSigAndDdhIface Γ fgCoreOutTy) :
    (a1sWrapNonSendArm F stE core).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight =
      core.queries authChalIfacePrimQueryWeight samplerZeroQueryWeight := by
  simp [a1sWrapNonSendArm, a1sDelegateCoreArm, Comp.queries, compRename_queries]

local macro "leg_prim_simp" : tactic => `(tactic|
  simp [liftGdhComp, Comp.liftChal, liftBase, patchWithShadowC, rootPatchWithShadowC,
    sampleRootPair64LegC, entryMatchesC, ddhEqOptC, ddhEqC, twoSideC, twoSideOptC,
    mkSecretPosC, mkPairPosC, findHonestC, resolveSigPkC, koskBundleOkPowsC, koskSenderOkPowsC,
    lookupSpkSkC, findHonestHC, isGameSpkHC, isGameOpkHC, koskBundleOkPowsHC, resolveSigPkHC,
    honestPeerHC, extractHC, bundleLenOkE, sendBundleOkB5E, fgGenSpk2CH, a1gGenSpk2CH,
    a1gGenSpk2LegCH, isAdvPowsC, isGameSpkC, isGameOpkC, letV, bindV, caseOptV, caseSumV,
    findMV, mapMV, anyMV, Comp.iteC, Comp.letC, Comp.caseOptC, Comp.caseSumC,
    Comp.findBoundedM, Comp.anyBoundedM, Comp.mapBoundedM,
    Comp.sampleBytes32, Comp.sampleRandom64, Comp.sampleDrKey96,
    Comp.sampleBytes32C, Comp.sampleRandom64C, Comp.sampleDrKey96C,
    Comp.queryPrim, Comp.queryPrimC, Comp.queryChal,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.Comp.queryDdh,
    sigChalQ_dsl, chalIfacePrimQueryWeight, gdhPrimW, gdhWS, primW, primWS, Comp.queries])

set_option linter.unusedSimpArgs false in
private theorem fgCoreArm_sendH_prim_le (S : Setup) (F : AuthKindFuels) (opk : Bool)
    {Γ : List (Ty pqAtomicSig)}
    (paE : Expr pqAtomicOps Γ (AtomicLift.embedTy a1gParams2Ty))
    (simE : Expr pqAtomicOps Γ (AtomicLift.embedTy fgSimTy))
    (sigBE : Expr pqAtomicOps Γ .nat) (auxE : Expr pqAtomicOps Γ fgAuthShadowAuxTy)
    (xE : Expr pqAtomicOps Γ authSendQAtomicTy) :
    (fgCoreArm_sendH S F opk paE simE sigBE auxE xE).queries authChalIfacePrimQueryWeight
        samplerZeroQueryWeight ≤
      40 + 12 * min F.K_on S.N_dh := by
  unfold fgCoreArm_sendH
  simp only [Comp.queries, Nat.zero_add, Nat.add_zero]
  rw [liftGdh1_prim_eq]
  refine (mapComp_prim_le _).trans ?_
  cases opk <;> (simp only [fgSend2ShadowCH]; leg_prim_simp; omega)

theorem a1gArm_sendH_prim_le (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    (a1gArm_sendH S F opk).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤
      174 + 30 * min F.K_on S.N_dh := by
  unfold a1gArm_sendH; rw [a1gWrapCoreArm_prim_eq]
  exact (fgCoreArm_sendH_prim_le S F opk _ _ _ _ _).trans (by omega)

set_option linter.unusedSimpArgs false in
theorem a1sArm_sendH_prim_le (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    (a1sArm_sendH S F opk).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤
      176 + 32 * min F.K_on S.N_dh := by
  have h1 : (mapComp tlAuthSigDdh (a1sSendCheckLegCH S F)).queries authChalIfacePrimQueryWeight
      (fun _ => 0) ≤ 3 + 2 * min F.K_on S.N_dh := by
    refine (mapComp_prim_le _).trans ?_; simp only [a1sSendCheckLegCH]; leg_prim_simp; omega
  have h2 := fgCoreArm_sendH_prim_le S F opk (Γ := AtomicLift.embedTy .unit ::
    AtomicLift.embedTy (.sum a1sRS .unit) :: [authSendQAtomicTy, a1s2ShadowStTy, authQueryAtomicTy])
    (a1sCaseAPa2AtomicE (.fst .v3)) (a1sSimAtomicE (.fst .v3)) (a1sSigBAtomicE (.fst .v3)) (.snd .v3) .v2
  unfold a1sArm_sendH; simp only [Comp.queries, Nat.zero_max]
  rw [liftCs1_prim_eq, a1sDelegateCoreArm_prim_eq]; omega

set_option linter.unusedSimpArgs false in
private theorem lightCore_prim_le4 (F : AuthKindFuels) :
    (liftGdhComp (a1gInitPrin2LegC F)).queries chalIfacePrimQueryWeight (fun _ => 0) ≤ 4 ∧
    (liftGdhComp (fgCorruptLegC F)).queries chalIfacePrimQueryWeight (fun _ => 0) ≤ 4 ∧
    (a1gGenSpk2LegCH F).queries chalIfacePrimQueryWeight (fun _ => 0) ≤ 4 ∧
    (liftGdhComp (fgGenOpkLegC F)).queries chalIfacePrimQueryWeight (fun _ => 0) ≤ 4 ∧
    (liftGdhComp fgRegisterLegC).queries chalIfacePrimQueryWeight (fun _ => 0) ≤ 4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [a1gInitPrin2LegC, a1gInitPrin2C]; leg_prim_simp
  · simp only [fgCorruptLegC, onBaseF, corruptB]; leg_prim_simp
  · simp only [a1gGenSpk2LegCH, a1gGenSpk2CH, fgGenSpk2CH]; leg_prim_simp
  · simp only [fgGenOpkLegC, onBaseF, genOpkB]; leg_prim_simp
  · simp only [fgRegisterLegC, fgRegisterC, registerB]; leg_prim_simp

private theorem fgCoreArm_roRootQueryH_prim_le (F : AuthKindFuels) {Γ : List (Ty pqAtomicSig)}
    (simE : Expr pqAtomicOps Γ (AtomicLift.embedTy fgSimTy))
    (sigBE : Expr pqAtomicOps Γ .nat) (auxE : Expr pqAtomicOps Γ fgAuthShadowAuxTy)
    (inpE : Expr pqAtomicOps Γ (.prod (PB 32) (PB 32))) :
    (fgCoreArm_roRootQueryH F simE sigBE auxE inpE).queries authChalIfacePrimQueryWeight
        samplerZeroQueryWeight ≤ 1 := by
  let T0 : Ty pqAtomicSig := .prod (AtomicLift.embedTy fgSimTy)
    (.prod .nat (.prod fgAuthShadowAuxTy
      (.prod (.prod (PB 32) (PB 32)) (.prod (_root_.ReductionDsl.B 32) (_root_.ReductionDsl.B 32)))))
  let PT : Ty pqAtomicSig := AtomicLift.embedTy _root_.SignalPqxdh.Security.ReductionDsl.fgPosTy
  let RV : Ty pqAtomicSig := .prod (.prod (PB 32) (PB 32)) .nat
  have hPos := mkSecretPosAtomic_prim_le (Γ := T0 :: Γ)
    (aop (.pbytesTakeK 32 32) (.snd (.fst (.snd (.snd (.snd .v0))))))
  have hS := avlSearchPair32C_queries (I := pqAuthSigAndDdhIface) authChalIfacePrimQueryWeight
    samplerZeroQueryWeight F.K_cap (Γ := PT :: T0 :: Γ) (V := RV)
    (auxFgRootRoAvlE (.fst (.snd (.snd .v1)))) (.snd (.snd (.snd (.snd .v1))))
  have hScan := rootSessScanAtomic_prim_eq F.K_on (Γ := avlSearchResTy RV :: PT :: T0 :: Γ)
    (.pair (.pair (aop (.pbytesTakeK 32 32) (.fst (.fst (.snd (.snd (.snd .v2)))))) .v1)
      (.pair (.caseOpt (.fst .v0) (.nat 0) (.add (.snd .v0) (.nat 1)))
        (auxFgRootSessE (.fst (.snd (.snd .v2))))))
  have hD : (liftGdh0 (Γ := AtomicLift.embedTy (.opt seqRootEntryTy) :: avlSearchResTy RV ::
      PT :: T0 :: Γ) sampleRootPair64LegC).queries authChalIfacePrimQueryWeight
      samplerZeroQueryWeight = 0 := by
    have hq : (liftCs0 (Γ := AtomicLift.embedTy (.opt seqRootEntryTy) :: avlSearchResTy RV ::
        PT :: T0 :: Γ) (liftGdhComp sampleRootPair64LegC)).queries authChalIfacePrimQueryWeight
        samplerZeroQueryWeight =
        (mapComp tlAuthSigDdh (liftGdhComp sampleRootPair64LegC)).queries
          authChalIfacePrimQueryWeight (fun _ => 0) := by
      rw [liftCs0, samplerZeroQueryWeight_eq]
      exact compRename_queries (I := _root_.SignalPqxdh.Costed.pqAuthSigAndDdhIface)
        authChalIfacePrimQueryWeight (fun _ => 0) wk0 _
    rw [liftGdh0, hq]
    simp only [sampleRootPair64LegC, liftGdhComp, bindV, Comp.sampleBytes32C, mapComp,
      tlAuthSigDdh, AtomicLift.mapSampCast, AtomicLift.mapSampH, AtomicLift.castLegacySamp,
      AtomicLift.mapSamp, Comp.queries, Nat.add_zero]; rfl
  have hI := avlInsertAtPathC_queries (I := pqAuthSigAndDdhIface) authChalIfacePrimQueryWeight
    samplerZeroQueryWeight F.K_cap
    (Γ := .prod (PB 32) (PB 32) :: AtomicLift.embedTy (.opt seqRootEntryTy) ::
      avlSearchResTy RV :: PT :: T0 :: Γ)
    (auxFgRootRoAvlE (.fst (.snd (.snd .v4)))) (.snd .v2) (.snd (.snd (.snd (.snd .v4))))
    (.pair .v0 (auxFgRootCtrE (.fst (.snd (.snd .v4)))))
  simp only [fgCoreArm_roRootQueryH, Comp.queries, hS, hScan, hD, hI] at hPos ⊢; omega

theorem a1gArm_roRootQueryH_prim_le (F : AuthKindFuels) :
    (a1gArm_roRootQueryH F).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ 1 := by
  unfold a1gArm_roRootQueryH; rw [a1gWrapCoreArm_prim_eq]; exact fgCoreArm_roRootQueryH_prim_le F _ _ _ _

theorem a1sArm_roRootQueryH_prim_le (F : AuthKindFuels) :
    (a1sArm_roRootQueryH F).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ 1 := by
  unfold a1sArm_roRootQueryH; rw [a1sWrapNonSendArm_prim_eq]; exact fgCoreArm_roRootQueryH_prim_le F _ _ _ _

end ArmPrimBounds

/-! ## 2. Session/non-session handler split & structural `gdhPrimQueryBudget` caps -/

section StructuralPrimCaps

@[expose] def a1g2KindHandleNS (S : Setup) (b : QueryBudget) :
    Comp pqAtomicOps pqAuthSigAndDdhIface [a1g2ShadowStTy, authQueryAtomicTy]
      (.prod authRespAtomicTy a1g2ShadowStTy) :=
  let F := AuthKindFuels.ofBudget S b
  dispatchAuthQ .v1 (a1gArm_initPrin F) (a1gArm_corrupt F) (a1gArm_genSPKH F) (a1gArm_genOPK F)
    (.ret (.pair aNoneAtomicE .v1)) (.ret (.pair aNoneAtomicE .v1))
    (.ret (.pair aNoneAtomicE .v1)) (.ret (.pair aNoneAtomicE .v1))
    (a1gArm_roQuery F) (a1gArm_roRootQueryH F) (a1gArm_revealDh F) (a1gArm_registerKey F)

private def a1s2KindHandleNS (S : Setup) (b : QueryBudget) :
    Comp pqAtomicOps pqAuthSigAndDdhIface [a1s2ShadowStTy, authQueryAtomicTy]
      (.prod authRespAtomicTy a1s2ShadowStTy) :=
  let F := AuthKindFuels.ofBudget S b
  dispatchAuthQ .v1 (a1sArm_initPrin F) (a1sArm_corrupt F) (a1sArm_genSPKH F) (a1sArm_genOPK F)
    (.ret (.pair aNoneAtomicE .v1)) (.ret (.pair aNoneAtomicE .v1))
    (.ret (.pair aNoneAtomicE .v1)) (.ret (.pair aNoneAtomicE .v1))
    (a1sArm_roQuery F) (a1sArm_roRootQueryH F) (a1sArm_revealDh F) (a1sArm_registerKey F)

private theorem dispatchAuthQEval_eq_of_not_session {S : Setup} {Γ : List (Ty pqAtomicSig)}
    {out : Ty pqAtomicSig} (ρ : _root_.ReductionDsl.Env Γ) (t : AuthQuery S) (ht : isAuthSessionQ t = false)
    (a1 a2 : Comp pqAtomicOps pqAuthSigAndDdhIface (.nat :: Γ) out)
    (a3 : Comp pqAtomicOps pqAuthSigAndDdhIface (.prod .nat .nat :: Γ) out)
    (a4 : Comp pqAtomicOps pqAuthSigAndDdhIface (.prod .nat (.prod .nat .nat) :: Γ) out)
    (a5 a6 a5' a6' : Comp pqAtomicOps pqAuthSigAndDdhIface (authSendQAtomicTy :: Γ) out)
    (a7 a8 a7' a8' : Comp pqAtomicOps pqAuthSigAndDdhIface (authRecvQAtomicTy :: Γ) out)
    (a9 : Comp pqAtomicOps pqAuthSigAndDdhIface (PB 192 :: Γ) out)
    (a10 : Comp pqAtomicOps pqAuthSigAndDdhIface (.prod (PB 32) (PB 32) :: Γ) out)
    (a11 : Comp pqAtomicOps pqAuthSigAndDdhIface (.unit :: Γ) out)
    (a12 : Comp pqAtomicOps pqAuthSigAndDdhIface (PB 32 :: Γ) out) :
    dispatchAuthQEval ρ t a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 =
      dispatchAuthQEval ρ t a1 a2 a3 a4 a5' a6' a7' a8' a9 a10 a11 a12 := by
  dsimp only [dispatchAuthQEval]; rw [authQenc_eq t]
  cases t <;> simp only [isAuthSessionQ, Bool.true_eq_false] at ht <;> rfl

theorem a1g2KindHandleH_eval_NS (S : Setup) (b : QueryBudget)
    (s : a1g2ShadowStTy.denote) (t : AuthQuery S) (ht : isAuthSessionQ t = false) :
    (a1g2KindHandleH S b).eval (.cons s (.cons ((authCodec S).qenc t) .nil)) =
      (a1g2KindHandleNS S b).eval (.cons s (.cons ((authCodec S).qenc t) .nil)) := by
  dsimp only [a1g2KindHandleH, a1g2KindHandleNS]
  rw [dispatchAuthQ_eval_qenc .v1 _ t rfl, dispatchAuthQ_eval_qenc .v1 _ t rfl]
  exact dispatchAuthQEval_eq_of_not_session _ t ht _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

private theorem a1s2KindHandleH_eval_NS (S : Setup) (b : QueryBudget)
    (s : a1s2ShadowStTy.denote) (t : AuthQuery S) (ht : isAuthSessionQ t = false) :
    (a1s2KindHandleH S b).eval (.cons s (.cons ((authCodec S).qenc t) .nil)) =
      (a1s2KindHandleNS S b).eval (.cons s (.cons ((authCodec S).qenc t) .nil)) := by
  dsimp only [a1s2KindHandleH, a1s2KindHandleNS]
  rw [dispatchAuthQ_eval_qenc .v1 _ t rfl, dispatchAuthQ_eval_qenc .v1 _ t rfl]
  exact dispatchAuthQEval_eq_of_not_session _ t ht _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

private theorem a1g_light6_le (F : AuthKindFuels) :
    (a1gArm_initPrin F).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ 4 ∧
    (a1gArm_corrupt F).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ 4 ∧
    (a1gArm_genSPKH F).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ 4 ∧
    (a1gArm_genOPK F).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ 4 ∧
    (a1gArm_revealDh F).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ 4 ∧
    (a1gArm_registerKey F).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ 4 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := lightCore_prim_le4 F
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold a1gArm_initPrin fgCoreArm_initPrin; rw [a1gWrapCoreArm_prim_eq]
    simp only [Comp.queries, Nat.zero_add, Nat.add_zero]; rw [liftGdh1_prim_eq]; exact (mapComp_prim_le _).trans h1
  · unfold a1gArm_corrupt fgCoreArm_corrupt; rw [a1gWrapCoreArm_prim_eq]
    simp only [Comp.queries, Nat.zero_add, Nat.add_zero]; rw [liftGdh1_prim_eq]; exact (mapComp_prim_le _).trans h2
  · unfold a1gArm_genSPKH fgCoreArm_genSPKH; rw [a1gWrapCoreArm_prim_eq]
    simp only [Comp.queries, Nat.zero_add, Nat.add_zero]; rw [liftCs1_prim_eq]; exact (mapComp_prim_le _).trans h3
  · unfold a1gArm_genOPK fgCoreArm_genOPK; rw [a1gWrapCoreArm_prim_eq]
    simp only [Comp.queries, Nat.zero_add, Nat.add_zero]; rw [liftGdh1_prim_eq]; exact (mapComp_prim_le _).trans h4
  · unfold a1gArm_revealDh fgCoreArm_revealDh; rw [a1gWrapCoreArm_prim_eq]; simp [Comp.queries]
  · unfold a1gArm_registerKey fgCoreArm_registerKey; rw [a1gWrapCoreArm_prim_eq]
    simp only [Comp.queries, Nat.zero_add, Nat.add_zero]; rw [liftGdh1_prim_eq]; exact (mapComp_prim_le _).trans h5

private theorem a1s_light6_le (F : AuthKindFuels) :
    (a1sArm_initPrin F).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ 4 ∧
    (a1sArm_corrupt F).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ 4 ∧
    (a1sArm_genSPKH F).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ 4 ∧
    (a1sArm_genOPK F).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ 4 ∧
    (a1sArm_revealDh F).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ 4 ∧
    (a1sArm_registerKey F).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ 4 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := lightCore_prim_le4 F
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold a1sArm_initPrin fgCoreArm_initPrin; rw [a1sWrapNonSendArm_prim_eq]
    simp only [Comp.queries, Nat.zero_add, Nat.add_zero]; rw [liftGdh1_prim_eq]; exact (mapComp_prim_le _).trans h1
  · unfold a1sArm_corrupt fgCoreArm_corrupt; rw [a1sWrapNonSendArm_prim_eq]
    simp only [Comp.queries, Nat.zero_add, Nat.add_zero]; rw [liftGdh1_prim_eq]; exact (mapComp_prim_le _).trans h2
  · unfold a1sArm_genSPKH fgCoreArm_genSPKH; rw [a1sWrapNonSendArm_prim_eq]
    simp only [Comp.queries, Nat.zero_add, Nat.add_zero]; rw [liftCs1_prim_eq]; exact (mapComp_prim_le _).trans h3
  · unfold a1sArm_genOPK fgCoreArm_genOPK; rw [a1sWrapNonSendArm_prim_eq]
    simp only [Comp.queries, Nat.zero_add, Nat.add_zero]; rw [liftGdh1_prim_eq]; exact (mapComp_prim_le _).trans h4
  · unfold a1sArm_revealDh fgCoreArm_revealDh; rw [a1sWrapNonSendArm_prim_eq]; simp [Comp.queries]
  · unfold a1sArm_registerKey fgCoreArm_registerKey; rw [a1sWrapNonSendArm_prim_eq]
    simp only [Comp.queries, Nat.zero_add, Nat.add_zero]; rw [liftGdh1_prim_eq]; exact (mapComp_prim_le _).trans h5

private theorem dispatchAuthQ_prim_le {Γ : List (Ty pqAtomicSig)} {out : Ty pqAtomicSig}
    {qE : Expr pqAtomicOps Γ authQueryAtomicTy}
    {a1 a2 : Comp pqAtomicOps pqAuthSigAndDdhIface (.nat :: Γ) out}
    {a3 : Comp pqAtomicOps pqAuthSigAndDdhIface (.prod .nat .nat :: Γ) out}
    {a4 : Comp pqAtomicOps pqAuthSigAndDdhIface (.prod .nat (.prod .nat .nat) :: Γ) out}
    {a5 a6 : Comp pqAtomicOps pqAuthSigAndDdhIface (authSendQAtomicTy :: Γ) out}
    {a7 a8 : Comp pqAtomicOps pqAuthSigAndDdhIface (authRecvQAtomicTy :: Γ) out}
    {a9 : Comp pqAtomicOps pqAuthSigAndDdhIface (PB 192 :: Γ) out}
    {a10 : Comp pqAtomicOps pqAuthSigAndDdhIface (.prod (PB 32) (PB 32) :: Γ) out}
    {a11 : Comp pqAtomicOps pqAuthSigAndDdhIface (.unit :: Γ) out}
    {a12 : Comp pqAtomicOps pqAuthSigAndDdhIface (PB 32 :: Γ) out} {Q : ℕ}
    (h1 : a1.queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ Q)
    (h2 : a2.queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ Q)
    (h3 : a3.queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ Q)
    (h4 : a4.queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ Q)
    (h5 : a5.queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ Q)
    (h6 : a6.queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ Q)
    (h7 : a7.queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ Q)
    (h8 : a8.queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ Q)
    (h9 : a9.queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ Q)
    (h10 : a10.queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ Q)
    (h11 : a11.queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ Q)
    (h12 : a12.queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ Q) :
    (dispatchAuthQ qE a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12).queries
      authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ Q :=
  dispatchAuthQ_queries_le qE a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
    authChalIfacePrimQueryWeight samplerZeroQueryWeight h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12

theorem a1g2KindHandleNS_primQueries_le (S : Setup) (b : QueryBudget) :
    (a1g2KindHandleNS S b).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ 32 := by
  let F := AuthKindFuels.ofBudget S b
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := a1g_light6_le F
  dsimp only [a1g2KindHandleNS]
  exact dispatchAuthQ_prim_le (h1.trans (by omega)) (h2.trans (by omega)) (h3.trans (by omega))
    (h4.trans (by omega)) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
    ((a1gArm_roQuery_prim_le F).trans (by omega)) ((a1gArm_roRootQueryH_prim_le F).trans (by omega))
    (h5.trans (by omega)) (h6.trans (by omega))

theorem a1g2KindHandleH_primQueries_le (S : Setup) (b : QueryBudget) :
    (a1g2KindHandleH S b).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ 174 + 30 * S.N_dh := by
  let F := AuthKindFuels.ofBudget S b
  have hMin : min F.K_on S.N_dh ≤ S.N_dh := Nat.min_le_right _ _
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := a1g_light6_le F
  dsimp only [a1g2KindHandleH]
  exact dispatchAuthQ_prim_le (h1.trans (by omega)) (h2.trans (by omega)) (h3.trans (by omega))
    (h4.trans (by omega)) ((a1gArm_sendH_prim_le S F true).trans (by omega))
    ((a1gArm_sendH_prim_le S F false).trans (by omega)) ((a1gArm_recv_prim_le S F true).trans (by omega))
    ((a1gArm_recv_prim_le S F false).trans (by omega)) ((a1gArm_roQuery_prim_le F).trans (by omega))
    ((a1gArm_roRootQueryH_prim_le F).trans (by omega)) (h5.trans (by omega)) (h6.trans (by omega))

theorem pqAuthSigAndDdhIface_primW_hw :
    ∀ (g : pqAuthSigAndDdhIface.Tag) (x : (pqAuthSigAndDdhIface.dom g).denote),
      isPrimQuery (pqAuthSigAndDdhIface.enc g x) = true → 1 ≤ authChalIfacePrimQueryWeight g := by
  rintro (t | c) x hx
  · simp [authChalIfacePrimQueryWeight]
  · simp [isPrimQuery] at hx

theorem pqAuthSigAndDdhIface_fwdU_primBound (n : ℕ) :
    (pqAuthSigAndDdhIface.fwdU n).IsQueryBoundP (fun q => isPrimQuery q = true) 0 := by
  change IsQueryBoundP (liftM (OracleSpec.query (spec := PrimBaseSpec + sigAndDdhSpec) (.inl (.inl n))) :
    OracleComp (PrimBaseSpec + sigAndDdhSpec) _) (fun qr => isPrimQuery qr = true) 0
  rw [isQueryBoundP_query_iff]; simp [isPrimQuery]

theorem split_arith_kind (q k X F : ℕ) (hk : k ≤ q) (hX : 2 ≤ X) (hF : F ≤ 16 * X) :
    0 + (q * 32 + k * (16 * X - 32)) + F ≤ 32 * (q - k) + 16 * (k + 1) * X := by
  obtain ⟨r, rfl⟩ : ∃ r, q = k + r := ⟨q - k, by omega⟩
  obtain ⟨d, hd⟩ : ∃ d, 16 * X = 32 + d := ⟨16 * X - 32, by omega⟩
  have h1 : 16 * X - 32 = d := by omega
  have h2 : k + r - k = r := by omega
  have h3 : 16 * (k + 1) * X = (k + 1) * (32 + d) := by rw [← hd]; ring
  rw [h1, h2, h3]; nlinarith

private theorem primBounded_gdhPrimBudget_of (S : Setup) (b : QueryBudget) {rIn out : Ty pqAtomicSig}
    (R : CostedReduction pqAtomicOps pqAuthSigAndDdhIface (authSpec S) (authCodec S) rIn .unit .bool out)
    (hNS : Comp pqAtomicOps pqAuthSigAndDdhIface [R.σ, (authCodec S).Q] (.prod (authCodec S).R R.σ))
    (hInit : R.init.queries authChalIfacePrimQueryWeight samplerZeroQueryWeight = 0)
    (hH : R.handle.queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤
      16 * (5 * S.N_dh + S.N_sess_tot + 12))
    (hNSq : hNS.queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ 32)
    (hNSe : ∀ s t, isAuthSessionQ t = false →
      R.handle.eval (.cons s (.cons ((authCodec S).qenc t) .nil)) =
        hNS.eval (.cons s (.cons ((authCodec S).qenc t) .nil)))
    (hFin : R.finish.queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤
      16 * (5 * S.N_dh + S.N_sess_tot + 12))
    (A : BoundedAdv (AuthAdversary S) b) (x : rIn.denote) :
    (R.eval (fun _ => A.1.run) x).IsQueryBoundP (fun q => isPrimQuery q = true) (gdhPrimQueryBudget S b) := by
  refine (CostedReduction.queryBound_eval₂ R (fun q => isPrimQuery q = true)
    authChalIfacePrimQueryWeight samplerZeroQueryWeight pqAuthSigAndDdhIface_primW_hw
    pqAuthSigAndDdhIface_fwdU_primBound (fun t => isAuthSessionQ t = true)
    (kL := 32) (kH := 16 * (5 * S.N_dh + S.N_sess_tot + 12)) (by omega)
    (fun t s _ => (Comp.queryBound_eval _ _ _ pqAuthSigAndDdhIface_primW_hw
      pqAuthSigAndDdhIface_fwdU_primBound _ _).mono hH)
    (fun t s ht => by
      rw [hNSe s t (by simpa using ht)]
      exact (Comp.queryBound_eval _ _ _ pqAuthSigAndDdhIface_primW_hw
        pqAuthSigAndDdhIface_fwdU_primBound _ _).mono hNSq)
    (fun _ => A.1.run) b.q_total (min b.q_on S.N_sess_tot) (authAdv_gameBound S b A)
    (fun _ => authAdv_sessionBound_on S b A) x).mono ?_
  rw [hInit, ← split_prim_eq_gdhPrimQueryBudget S b]
  exact split_arith_kind b.q_total (min b.q_total (min b.q_on S.N_sess_tot)) _ _
    (min_le_left _ _) (by omega) hFin

/-- **Structural primitive cap** of the hoisted `gdh` program `a1g2KindProgH` at `gdhPrimQueryBudget S b`. -/
theorem a1g2KindProgH_primBounded_gdhPrimQueryBudget (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) (U V : Bytes) :
    ((a1g2KindProgH S b).eval (fun _ => A.1.run) (U, V)).IsQueryBoundP (fun q =>
        isPrimQuery q = true) (gdhPrimQueryBudget S b) :=
  primBounded_gdhPrimBudget_of S b (a1g2KindProgH S b) (a1g2KindHandleNS S b)
    (a1g2KindInit_prim_eq S b) ((a1g2KindHandleH_primQueries_le S b).trans (by omega))
    (a1g2KindHandleNS_primQueries_le S b) (a1g2KindHandleH_eval_NS S b)
    ((a1g2KindFinish_prim_le S b).trans (by omega)) A (U, V)

/-- **Structural primitive cap** of the hoisted `sig` program `a1s2KindProgH` at `gdhPrimQueryBudget S b`. -/
theorem a1s2KindProgH_primBounded_gdhPrimQueryBudget (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) (pk : Bytes) :
    ((a1s2KindProgH S b).eval (fun _ => A.1.run) pk).IsQueryBoundP (fun q =>
        isPrimQuery q = true) (gdhPrimQueryBudget S b) := by
  let F := AuthKindFuels.ofBudget S b
  have hMin : min F.K_on S.N_dh ≤ S.N_dh := Nat.min_le_right _ _
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := a1s_light6_le F
  refine primBounded_gdhPrimBudget_of S b (a1s2KindProgH S b) (a1s2KindHandleNS S b)
    (a1s2KindInit_prim_eq S b) ?_ ?_ (a1s2KindHandleH_eval_NS S b)
    (by rw [show (a1s2KindProgH S b).finish.queries _ _ = 0 from a1s2KindFinish_prim_eq]; exact Nat.zero_le _) A pk
  · dsimp only [a1s2KindProgH, a1s2KindHandleH]
    exact (dispatchAuthQ_prim_le (Q := 176 + 32 * S.N_dh) (h1.trans (by omega)) (h2.trans (by omega)) (h3.trans (by omega))
      (h4.trans (by omega)) ((a1sArm_sendH_prim_le S F true).trans (by omega))
      ((a1sArm_sendH_prim_le S F false).trans (by omega)) ((a1sArm_recv_prim_le S F true).trans (by omega))
      ((a1sArm_recv_prim_le S F false).trans (by omega)) ((a1sArm_roQuery_prim_le F).trans (by omega))
      ((a1sArm_roRootQueryH_prim_le F).trans (by omega)) (h5.trans (by omega)) (h6.trans (by omega))).trans
      (by omega)
  · dsimp only [a1s2KindHandleNS]
    exact dispatchAuthQ_prim_le (h1.trans (by omega)) (h2.trans (by omega)) (h3.trans (by omega))
      (h4.trans (by omega)) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
      ((a1sArm_roQuery_prim_le F).trans (by omega)) ((a1sArm_roRootQueryH_prim_le F).trans (by omega))
      (h5.trans (by omega)) (h6.trans (by omega))

end StructuralPrimCaps

end Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindSigGdhBoundsH
