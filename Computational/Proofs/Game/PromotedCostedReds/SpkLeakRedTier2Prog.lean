/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.E2E.SpkLeakRedModel -- proof-setup: allow-public-import
public import Computational.Proofs.Game.PromotedCostedReds.SessionProgCommon -- proof-setup: allow-public-import
public import Computational.Proofs.Game.PromotedCostedReds.HaltedSpkLeakTier2Defs
public import Computational.Proofs.Game.PromotedCostedReds.SpkLeakRedRInDefs
public import Computational.Proofs.Game.PromotedCostedReds.SpkTier2Bookkeeping -- proof-setup: allow-public-import
import Computational.Proofs.E2E.Dsl.SmReachInvParty
import Computational.Proofs.Game.PromotedCostedReds.AtomicOpsHonest
import Computational.Proofs.Game.PromotedCostedReds.SessionCostExactDefs
import Computational.Proofs.Game.PromotedCostedReds.SpkHop2Tier2Prog
import Computational.Proofs.Game.PromotedCostedReds.SpkTier2ArmsCommon
import Computational.Proofs.Game.PromotedCostedReds.SpkTier2BookkeepingProofs
import Computational.Proofs.Game.PromotedCostedReds.SpkTier2Keys
import Computational.Proofs.Game.PromotedCostedReds.SpkTier2Lift
import Computational.Proofs.ReductionDsl.SessionIoFacts
import Computational.Proofs.ReductionDsl.SpkLeakRed
import Computational.Proofs.Tactics.RdslBoundTactic

/-!
# Tier-2 `CostedReduction` Witness for `spkLeakRed`

Constructs the sub-quadratic `CostedReduction` witness `spkLeakRedTier2` over `atomicSessionOps`
using `Ty.tbl`-backed `tier2GsTy ℓ Pt` bookkeeping, proving `GRedBounded` at
`spkTier2Budget q qep ℓ` and exact `.eval` agreement with `CryptoVerification.E2E.spkLeakRed`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Game.PromotedCostedReds.SpkLeakRedTier2Prog

open OracleSpec OracleComp
open _root_.ReductionDsl (Ty Env Ops Iface Expr Comp CostedReduction UniformSamplerTag bits
  atomicSig atomicSessionOps atomicSamplers extractPtPrfIface e2eSessionCodec
  BV256 BV512 GhostStT PlainT B smQT smRT bind_congr_of_mem_support' handlerImpl smQenc)
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun)
open CryptoGames.MACScheme (prfSpec)
open CryptoGames.SM (Pos posTy orE boolEq otherE pGet RecvResult GameState
  MakesAtMostQueries partyEnc orE_eval boolEq_eval transmitR transmitImpl challR challImpl)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey GhostState)
open CryptoVerification.LibsignalSpqrV1 (MlKem spqrV1SessionUniformCoins)
open CryptoVerification.LibsignalSession (GRedBounded)
open CryptoVerification.E2E (Bytes SpkLeakRedProg spkTier2Budget paramsIdsWithSpqr
  evalSpkLeakRed sessionSchemeU configRefuseEarlyBobCorr initAOracle deliverSpk spkOracleImpl)
open CryptoVerification.E2E.Costed (simulateQ_spkOracleImpl_b)
open Computational.Proofs.E2E.Dsl.SmReachInvParty (PartyReachInv)
open Computational.Proofs.Game.PromotedCostedReds.AtomicOpsHonest (atomicSamplers_sizeHonest)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (sessGroupOp cost_sessGroupOp
  atomicDraw256 atomicDraw256_eval atomicDraw256_cost atomicDraw512_cost liftTy liftExpr
  wk1Expr wk1Expr_cost wk1Comp wk1Comp_queries wk1Comp_cost wk1Comp_eval drSendAtomicC
  drSendAtomicC_queries drSendAtomicC_eval_params)
open Computational.Proofs.Game.PromotedCostedReds.SessionCostExactDefs (liftExpr_cost_exact
  drSendAtomicC_cost_exact)
open Computational.Proofs.Game.PromotedCostedReds.SessionProgCommon (comp_eval_ret
  comp_eval_bind comp_eval_caseSum isQueryBoundP_of_makesAtMostQueries bits_succ_le
  liftExpr_size_le wk1Expr_size wk1Comp_size dummyBoolSessionRed)
open Computational.Proofs.Game.PromotedCostedReds.SpkLeakRedRInDefs (spkInitArgT spkInitGsE2EE
  cost_spkInitGsE2EE size_spkInitGsE2EE receiveSpkAtomicC receiveSpkAtomicC_queries
  receiveSpkAtomicC_cost_tier1 receiveSpkAtomicC_size_le atomicDraw256_size)
open Computational.Proofs.Game.PromotedCostedReds.HaltedSpkLeakTier2Defs (samIfNec512Tier2C
  ratchetKeyAdmissibleTier2E spkIjArmHaltedTier2C spkCrArmHaltedTier2C)
open Computational.Proofs.Game.PromotedCostedReds.SpkHop2Tier2Prog (drSendAtomicC_size_le
  size_acceptCiphertextTier2E size_inTransitTier2E size_recordCiphertextTier2E_three
  size_epMgmtTier2E_three)
open Computational.Proofs.Game.PromotedCostedReds.SpkTier2Keys (cost_spkWireKeyE_of_lt)
open Computational.Proofs.Game.PromotedCostedReds.SpkTier2BookkeepingPure (Tier2Gs Tier2GsRel)
open Computational.Proofs.Game.PromotedCostedReds.SpkTier2BookkeepingBase (tier2RecvRejE
  tier2RecvAccE tier2SmRWireE tier2SmRRecvE eval_tier2RecvAccE eval_tier2SmRRecvE
  tier2RecPos tier2RecMk eval_tier2RecPos e2eSessionCodec_rdec_tier2SmRenc tier2GsTy tier2GsEnc
  gsStTier2E gsBTier2E gsWinTier2E gsEpochTier2E gsIdxTier2E tbl1GetE cost_tbl1GetE tbl1SetE
  cost_tbl1SetE posTblSetE cost_posTblSetE initGsTier2E cost_initGsTier2E setWinTier2E
  cost_setWinTier2E safeChTier2E cost_safeChTier2E safeInjTier2E cost_safeInjTier2E epMgmtTier2E
  cost_epMgmtTier2E gsChallTier2E eval_gsChallTier2E cost_gsChallTier2E trivialTier2E
  cost_trivialTier2E corrAllowedTier2E cost_corrAllowedTier2E afterCorrAllowedTier2E
  cost_afterCorrAllowedTier2E inWindowTier2E cost_inWindowTier2E sendOKTier2E cost_sendOKTier2E
  corrOKTier2E cost_corrOKTier2E)
open Computational.Proofs.Game.PromotedCostedReds.SpkTier2Bookkeeping (acceptCiphertextTier2E
  eval_acceptCiphertextTier2E cost_acceptCiphertextTier2E inTransitTier2E cost_inTransitTier2E
  recordCiphertextTier2E)
open Computational.Proofs.Game.PromotedCostedReds.SpkTier2BookkeepingProofs
  (tier2GsRel_accept_preserves)
open Computational.Proofs.Game.PromotedCostedReds.SpkTier2Lift (OracleCompRel
  eval_eq_simulateQ_of_rel)
open Computational.Proofs.Game.PromotedCostedReds.SpkTier2ArmsCommon (extractPtPrfIface_liftP
  partyToBool_eq_partyEnc partyReachInv_accept eval_pGet_gsStTier2E eval_gsBTier2E
  eval_gsWinTier2E samIfNec512Tier2C_eval tier2RecvSpk_eval tier2_gRedBounded_ite
  tier2CrArmHalted_rel tier2SendRecord_rel transmitR_run_liftM challR_run_liftM
  tier2SendOuter_rel tier2SafeChGate_rel tier2InjectSpkArm_rel tier2DeliverSpkArm_rel
  tier2SpkInitCore_rel)

section SpkLeakRedTier2

set_option linter.unusedSectionVars false

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (C : Crypto) (K : MlKem)
  (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
  (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
  (idA idB : IdentityKey) (lam : Pt := 0)

local notation "ASig" => atomicSig ℓ Pt
local notation "AOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "PrfI" => extractPtPrfIface ℓ Pt
local notation "Pspqr" => paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) idA idB

private def spkInitTier2C :
    Comp AOps PrfI [BV256] (.prod .unit (.prod BV256 (tier2GsTy ℓ Pt))) :=
  .bind (Comp.sample (I := PrfI) UniformSamplerTag.bool .unit)
    (.bind (atomicDraw256 (I := PrfI) rfl)
      (.bind (atomicDraw256 (I := PrfI) rfl)
        (.bind (atomicDraw256 (I := PrfI) rfl)
          (.bind
            (Comp.query (I := PrfI) ()
              (sessGroupOp .ptDh
                (.pair .v4 (sessGroupOp .ptDh (.pair .v1 (sessGroupOp .ptBase .unit))))))
            (let sVar : Expr AOps _ BV256 := .var (.succ (.succ (.succ (.succ (.succ .zero)))))
             let initArgE : Expr AOps _ (liftTy (Pt := Pt) (spkInitArgT ℓ)) :=
               .pair .v4 (.pair sVar (.pair (sessGroupOp .rootExpandPrg .v0)
                 (.pair .v3 (.pair .v2 .v1))))
             let gsE2EE :=
               Expr.letE initArgE
                 (wk1Expr (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
                   (encT := encT) (decT := decT) (lam := lam)
                   (spkInitGsE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT)
                     idA idB)))
             .ret (.pair .unit (.pair sVar
               (.letE (.pair .v4 (.fst gsE2EE))
                 (initGsTier2E (.fst (.snd .v0)) (.snd (.snd .v0)) (.fst .v0))))))))))

private def spkTrArmTier2C (qep : ℕ) :
    Comp AOps PrfI
      [.prod (tier2GsTy ℓ Pt) (.prod .bool (.prod PlainT (.opt BV512)))]
      (.prod (smRT GhostStT) (tier2GsTy ℓ Pt)) :=
  .ite (orE (.not (sendOKTier2E (.fst .v0) (.fst (.snd .v0)))) (gsWinTier2E (.fst .v0)))
    (.ret (.pair (tier2SmRWireE .none) (.fst .v0)))
    (.bind (samIfNec512Tier2C C K Dh encPt encT decT lam (.snd (.snd (.snd .v0))))
      (.caseOpt (epMgmtTier2E 3 qep (.fst .v1) (.fst (.snd .v1)) (.snd .v0))
        (.ret (.pair (tier2SmRWireE .none) (.fst .v1)))
        (.bind
          (drSendAtomicC PrfI
            (.pair (pGet (gsStTier2E .v0) (.fst (.snd .v2)))
              (.pair (.fst (.snd (.snd .v2))) (.fst .v1))))
          (let st' : Expr AOps _ GhostStT := .fst .v0
           let ct' : Expr AOps _ (B 32) := .snd .v0
           let s1 : Expr AOps _ (tier2GsTy ℓ Pt) := .v1
           let p3 : Expr AOps _ .bool := .fst (.snd .v3)
           let m3 : Expr AOps _ PlainT := .fst (.snd (.snd .v3))
           let posE : Expr AOps _ posTy :=
             .pair p3 (.pair (pGet (gsEpochTier2E s1) p3) (.add (pGet (gsIdxTier2E s1) p3) (.nat 1)))
           .ret (.pair (tier2SmRWireE (.some ct'))
             (recordCiphertextTier2E 3 s1 p3 st' (tier2RecMk posE m3 ct') (.bool false)))))))

private def spkChArmTier2C (qep : ℕ) :
    Comp AOps PrfI
      [.prod (tier2GsTy ℓ Pt) (.prod .bool (.prod PlainT (.prod PlainT (.opt BV512))))]
      (.prod (smRT GhostStT) (tier2GsTy ℓ Pt)) :=
  .ite (orE (.not (sendOKTier2E (.fst .v0) (.fst (.snd .v0)))) (gsWinTier2E (.fst .v0)))
    (.ret (.pair (tier2SmRWireE .none) (.fst .v0)))
    (.bind (samIfNec512Tier2C C K Dh encPt encT decT lam (.snd (.snd (.snd (.snd .v0)))))
      (.caseOpt (epMgmtTier2E 3 qep (.fst .v1) (.fst (.snd .v1)) (.snd .v0))
        (.ret (.pair (tier2SmRWireE .none) (.fst .v1)))
        (.ite (.not (safeChTier2E 3 .v0 (.fst (.snd .v2))))
          (.ret (.pair (tier2SmRWireE .none) (.fst .v2)))
          (let mCh2 : Expr AOps _ PlainT :=
             .ite (gsBTier2E (.fst .v2))
               (.fst (.snd (.snd (.snd .v2)))) (.fst (.snd (.snd .v2)))
           .bind
             (drSendAtomicC PrfI
               (.pair (pGet (gsStTier2E .v0) (.fst (.snd .v2))) (.pair mCh2 (.fst .v1))))
             (let st' : Expr AOps _ GhostStT := .fst .v0
              let ct' : Expr AOps _ (B 32) := .snd .v0
              let s1 : Expr AOps _ (tier2GsTy ℓ Pt) := .v1
              let p3 : Expr AOps _ .bool := .fst (.snd .v3)
              let mCh3 : Expr AOps _ PlainT :=
                .ite (gsBTier2E (.fst .v3))
                  (.fst (.snd (.snd (.snd .v3)))) (.fst (.snd (.snd .v3)))
              let posE : Expr AOps _ posTy :=
                .pair p3
                  (.pair (pGet (gsEpochTier2E s1) p3) (.add (pGet (gsIdxTier2E s1) p3) (.nat 1)))
              .ret (.pair (tier2SmRWireE (.some ct'))
                (recordCiphertextTier2E 3 s1 p3 st' (tier2RecMk posE mCh3 ct') (.bool true))))))))

private def spkDlArmTier2C :
    Comp AOps PrfI
      [.prod BV256 (.prod (tier2GsTy ℓ Pt) (.prod .bool (B 32)))]
      (.prod (smRT GhostStT) (.prod BV256 (tier2GsTy ℓ Pt))) :=
  let s0 : Expr AOps _ BV256 := .fst .v0
  let gs0 : Expr AOps _ (tier2GsTy ℓ Pt) := .fst (.snd .v0)
  let p0 : Expr AOps _ .bool := .fst (.snd (.snd .v0))
  let c0 : Expr AOps _ (B 32) := .snd (.snd (.snd .v0))
  .ite (gsWinTier2E gs0)
    (.ret (.pair (tier2SmRRecvE .none) (.pair s0 gs0)))
    (.caseOpt (inTransitTier2E gs0 (otherE p0) c0)
      (.ret (.pair (tier2SmRRecvE .none) (.pair s0 gs0)))
      (.bind (atomicDraw256 (I := PrfI) rfl)
        (.bind
          (receiveSpkAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
            (decT := decT) (lam := lam) (.fst .v2)
            (pGet (gsStTier2E (.fst (.snd .v2))) (.fst (.snd (.snd .v2))))
            (.snd (.snd (.snd .v2))) .v0)
          (.caseOpt .v0
            (.ret (.pair (tier2SmRRecvE (.some tier2RecvRejE))
              (.pair (.fst .v3) (.fst (.snd .v3)))))
            (let st' : Expr AOps _ GhostStT := .fst .v0
             let t' : Expr AOps _ .nat := .fst (.snd .v0)
             let i' : Expr AOps _ .nat := .fst (.snd (.snd .v0))
             let m' : Expr AOps _ PlainT := .snd (.snd (.snd .v0))
             let rPos : Expr AOps _ posTy := tier2RecPos .v3
             let s4 : Expr AOps _ BV256 := .fst .v4
             let gs4 : Expr AOps _ (tier2GsTy ℓ Pt) := .fst (.snd .v4)
             let p4 : Expr AOps _ .bool := .fst (.snd (.snd .v4))
             let mOut : Expr AOps _ (.opt PlainT) :=
               .ite (gsChallTier2E gs4 rPos) .none (.some m')
             .ret (.pair (tier2SmRRecvE (.some (tier2RecvAccE t' i' mOut)))
               (.pair s4 (acceptCiphertextTier2E gs4 p4 st' rPos))))))))

private def spkStepTier2C (qep : ℕ) :
    Comp AOps PrfI
      [.prod BV256 (tier2GsTy ℓ Pt), smQT]
      (.prod (smRT GhostStT) (.prod BV256 (tier2GsTy ℓ Pt))) :=
  .caseSum .v1
    (.bind (.ret (.pair (.snd .v1) .v0))
      (.bind (wk1Comp (spkTrArmTier2C C K Dh encPt encT decT lam qep))
        (.ret (.pair (.fst .v0) (.pair (.fst .v3) (.snd .v0))))))
    (.caseSum .v0
      (.bind (.ret (.pair (.snd .v2) .v0))
        (.bind (wk1Comp (spkChArmTier2C C K Dh encPt encT decT lam qep))
          (.ret (.pair (.fst .v0) (.pair (.fst .v4) (.snd .v0))))))
      (.caseSum .v0
        (.bind (.ret (.pair (.fst .v3) (.pair (.snd .v3) .v0)))
          (wk1Comp (spkDlArmTier2C C K Dh encPt encT decT lam)))
        (.caseSum .v0
          (.bind (.ret (.pair (.fst .v4) (.pair (.snd .v4) .v0)))
            (wk1Comp (spkIjArmHaltedTier2C C K Dh encPt encT decT lam qep)))
          (.bind (.ret (.pair (.snd .v4) .v0))
            (.bind (wk1Comp (spkCrArmHaltedTier2C C K Dh encPt encT decT lam))
              (.ret (.pair (.fst .v0) (.pair (.fst .v6) (.snd .v0)))))))))

private theorem samIfNec512Tier2C_queries {Γ : List (Ty ASig)} (optR : Expr AOps Γ (.opt BV512)) :
    (samIfNec512Tier2C C K Dh encPt encT decT lam optR).queries (fun _ => 1) (fun _ => 0) = 0 := by
  simp [samIfNec512Tier2C, Comp.queries]

private theorem samIfNec512Tier2C_cost {Γ : List (Ty ASig)} (optR : Expr AOps Γ (.opt BV512)) :
    (samIfNec512Tier2C C K Dh encPt encT decT lam optR).cost ≤ optR.cost + 12 := by
  simp only [samIfNec512Tier2C, Comp.cost, Expr.cost, Expr.v0, atomicDraw512_cost]; omega

private theorem samIfNec512Tier2C_size {Γ : List (Ty ASig)} (optR : Expr AOps Γ (.opt BV512)) :
    (samIfNec512Tier2C C K Dh encPt encT decT lam optR).size ≤ optR.size + 12 := by
  have h512 : (AtomicSessionBridge.atomicDraw512 (O := AOps) (I := PrfI) (Γ := Γ) rfl).size = 2 := rfl
  simp only [samIfNec512Tier2C, Comp.size, Expr.size, Expr.v0, h512]; omega

private theorem cost_recordCiphertextTier2E_three {Γ : List (Ty ASig)} (hℓ : ℓ < 10 ^ 6)
    (s : Expr AOps Γ (tier2GsTy ℓ Pt)) (p : Expr AOps Γ .bool)
    (st' : Expr AOps Γ GhostStT) (recE : Expr AOps Γ (SpkTier2BookkeepingBase.tier2RecTy ℓ Pt))
    (isChall : Expr AOps Γ .bool) :
    (recordCiphertextTier2E (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) 3 s p st' recE isChall).cost ≤
      s.cost + p.cost + st'.cost + recE.cost + isChall.cost + 30 * ℓ + 17004 := by
  rdsl_ub! keeping [SpkTier2Keys.spkWireKeyE, safeChTier2E, tbl1GetE, tbl1SetE, posTblSetE]
    using [cost_spkWireKeyE_of_lt (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) hℓ,
      cost_safeChTier2E (ℓ := ℓ) (Pt := Pt) (O := AOps) 3,
      cost_tbl1GetE (O := AOps), cost_tbl1SetE (O := AOps), cost_posTblSetE (O := AOps)]

private theorem spkInitTier2C_cost :
    (spkInitTier2C (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT idA idB lam).cost ≤ 66000 := by
  have hl := liftExpr_cost_exact (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam)
    (spkInitGsE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) idA idB) rfl
  have hgsE := cost_spkInitGsE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) idA idB
  rdsl_ub! keeping [wk1Expr, liftExpr, initGsTier2E, atomicDraw256, sessGroupOp]
    using [wk1Expr_cost, hl, hgsE, cost_initGsTier2E (ℓ := ℓ) (Pt := Pt) (O := AOps),
      atomicDraw256_cost,
      cost_sessGroupOp (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam)]

private theorem spkInitTier2C_size :
    (spkInitTier2C (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT idA idB lam).size ≤ 5500 := by
  have hl := liftExpr_size_le (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam)
    (spkInitGsE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) idA idB)
  have hgsE := size_spkInitGsE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) idA idB
  have hgrp : ∀ {Γ} (op : _root_.ReductionDsl.AtomicGroupOp)
      (e : Expr AOps Γ (_root_.ReductionDsl.AtomicGroupOp.dom ℓ Pt op)),
      (sessGroupOp (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) op e).size = e.size + 1 := fun _ _ => rfl
  rdsl_ub! keeping [wk1Expr, liftExpr, atomicDraw256, sessGroupOp]
    using [wk1Expr_size, hl, hgsE, atomicDraw256_size, hgrp]

private theorem spkStepTier2C_cost (hℓ : ℓ < 10 ^ 6) (qep : ℕ) :
    (spkStepTier2C (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam qep).cost ≤
      5125000 + 31 * ℓ + 2 * bits qep := by
  have hbs := bits_succ_le qep
  have hrka : ∀ {Γ} (cE : Expr AOps Γ (B 32)),
      (ratchetKeyAdmissibleTier2E C K Dh encPt encT decT lam cE).cost = cE.cost + (ℓ / 32 + 24) :=
    fun _ => rfl
  rdsl_ub! keeping [wk1Comp, sendOKTier2E, samIfNec512Tier2C, epMgmtTier2E, safeChTier2E,
      drSendAtomicC, recordCiphertextTier2E, inTransitTier2E, atomicDraw256, receiveSpkAtomicC,
      gsChallTier2E, acceptCiphertextTier2E, safeInjTier2E, ratchetKeyAdmissibleTier2E,
      trivialTier2E, setWinTier2E, corrAllowedTier2E, inWindowTier2E, corrOKTier2E,
      afterCorrAllowedTier2E]
    using [hbs, wk1Comp_cost, atomicDraw256_cost, hrka,
      cost_sendOKTier2E (ℓ := ℓ) (Pt := Pt) (O := AOps),
      samIfNec512Tier2C_cost C K Dh encPt encT decT lam,
      cost_epMgmtTier2E (ℓ := ℓ) (Pt := Pt) (O := AOps) 3 qep,
      cost_safeChTier2E (ℓ := ℓ) (Pt := Pt) (O := AOps) 3,
      drSendAtomicC_cost_exact (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) PrfI,
      cost_recordCiphertextTier2E_three C K Dh encPt encT decT lam hℓ,
      cost_inTransitTier2E (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) hℓ,
      receiveSpkAtomicC_cost_tier1 (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam),
      cost_gsChallTier2E (ℓ := ℓ) (Pt := Pt) (O := AOps),
      cost_acceptCiphertextTier2E (ℓ := ℓ) (Pt := Pt) (O := AOps),
      cost_safeInjTier2E (ℓ := ℓ) (Pt := Pt) (O := AOps) 3,
      cost_trivialTier2E (ℓ := ℓ) (Pt := Pt) (O := AOps) 3,
      cost_setWinTier2E (ℓ := ℓ) (Pt := Pt) (O := AOps),
      cost_corrAllowedTier2E (ℓ := ℓ) (Pt := Pt) (O := AOps),
      cost_inWindowTier2E (ℓ := ℓ) (Pt := Pt) (O := AOps),
      cost_corrOKTier2E (ℓ := ℓ) (Pt := Pt) (O := AOps),
      cost_afterCorrAllowedTier2E (ℓ := ℓ) (Pt := Pt) (O := AOps)]

private theorem spkStepTier2C_size (hℓ : ℓ < 10 ^ 6) (qep : ℕ) :
    (spkStepTier2C (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam qep).size ≤
      3185000 + 5 * bits qep := by
  have hbs := bits_succ_le qep
  have hrka : ∀ {Γ} (cE : Expr AOps Γ (B 32)),
      (ratchetKeyAdmissibleTier2E C K Dh encPt encT decT lam cE).size = cE.size + 1 := fun _ => rfl
  rdsl_ub! keeping [wk1Comp, atomicDraw256, samIfNec512Tier2C, epMgmtTier2E, drSendAtomicC,
      recordCiphertextTier2E, inTransitTier2E, receiveSpkAtomicC, acceptCiphertextTier2E,
      ratchetKeyAdmissibleTier2E]
    using [hbs, wk1Comp_size, atomicDraw256_size, hrka,
      samIfNec512Tier2C_size C K Dh encPt encT decT lam,
      size_epMgmtTier2E_three (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) qep,
      drSendAtomicC_size_le (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) PrfI,
      size_recordCiphertextTier2E_three (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) hℓ,
      size_inTransitTier2E (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) hℓ,
      receiveSpkAtomicC_size_le (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam),
      size_acceptCiphertextTier2E (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam)]

private def spkLeakRedRealTier2 (ℓ qep : ℕ) :
    SpkLeakRedProg Pt ℓ C K Dh encPt encT decT lam where
  σ := .prod BV256 (tier2GsTy ℓ Pt)
  init := spkInitTier2C (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT idA idB lam
  handle := spkStepTier2C (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam qep
  finish := .ret (orE (boolEq (gsBTier2E (.snd .v0)) .v1) (gsWinTier2E (.snd .v0)))

/-- Tier-2 `CostedReduction` witness for `CryptoVerification.E2E.spkLeakRed`. -/
def spkLeakRedTier2 (ℓ _q qep : ℕ) :
    SpkLeakRedProg Pt ℓ C K Dh encPt encT decT lam :=
  if ℓ < 10 ^ 6 then
    spkLeakRedRealTier2 (Pt := Pt) C K Dh encPt encT decT idA idB lam ℓ qep
  else
    dummyBoolSessionRed (extractPtPrfIface ℓ Pt) BV256

/-- `GRedBounded` for `spkLeakRedTier2` at `spkTier2Budget q qep ℓ` under `qep ≤ q + 10`. -/
theorem spkLeakRedTier2_gRedBounded (ℓ q qep : ℕ) (hqep : qep ≤ q + 10) :
    GRedBounded (spkLeakRedTier2 (Pt := Pt) C K Dh encPt encT decT idA idB lam ℓ q qep)
      (fun _ => 1) (fun _ => 0) q (q + 1) (spkTier2Budget q qep ℓ) := by
  unfold spkLeakRedTier2
  refine tier2_gRedBounded_ite C K Dh encPt encT decT lam (extractPtPrfIface ℓ Pt)
    (atomicSamplers_sizeHonest ℓ Pt)
    (ReductionDsl.extractPtPrfIface_session_ioHonest ℓ Pt C K Dh encPt encT decT lam)
    rfl (ℓ < 10 ^ 6) (spkLeakRedRealTier2 C K Dh encPt encT decT idA idB lam ℓ qep)
    (fun _ => 1) (fun _ => 0) q qep qep (q + 1) hqep 66000 30 5125000 31 3200000
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (fun hℓ => by
      have hi := spkInitTier2C_cost (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT idA idB lam
      have hs := spkStepTier2C_cost (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam hℓ qep
      dsimp only [CostedReduction.totalCost, spkLeakRedRealTier2]
      have hf : (Comp.ret (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
          (I := extractPtPrfIface ℓ Pt) (Γ := [.prod BV256 (tier2GsTy ℓ Pt), .bool])
          (orE (boolEq (gsBTier2E (.snd .v0)) .v1) (gsWinTier2E (.snd .v0)))).cost ≤ 30 := by
        simp only [orE, boolEq, gsBTier2E, gsWinTier2E, Comp.cost, Expr.cost, Expr.v0, Expr.v1]; omega
      have hmul : q * max 1 ((spkStepTier2C (ℓ := ℓ) C K Dh encPt encT decT lam qep).cost + 16) ≤
          q * (16 + (5125000 + 31 * ℓ + 2 * bits qep)) := Nat.mul_le_mul_left q (by omega)
      omega)
    (fun hℓ => by
      have hi := spkInitTier2C_size (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT idA idB lam
      have hs := spkStepTier2C_size (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam hℓ qep
      dsimp only [CostedReduction.size, spkLeakRedRealTier2]
      have hf : (Comp.ret (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
          (I := extractPtPrfIface ℓ Pt) (Γ := [.prod BV256 (tier2GsTy ℓ Pt), .bool])
          (orE (boolEq (gsBTier2E (.snd .v0)) .v1) (gsWinTier2E (.snd .v0)))).size ≤ 30 := by
        simp only [orE, boolEq, gsBTier2E, gsWinTier2E, Comp.size, Expr.size, Expr.v0, Expr.v1]; omega
      omega)
    (fun _ => by
      have hi : (spkInitTier2C (ℓ := ℓ) C K Dh encPt encT decT idA idB lam).queries
          (fun _ => 1) (fun _ => 0) = 1 := by simp [spkInitTier2C, Comp.queries]
      have hs : (spkStepTier2C (ℓ := ℓ) C K Dh encPt encT decT lam qep).queries
          (fun _ => 1) (fun _ => 0) = 1 := by
        unfold spkStepTier2C spkTrArmTier2C spkChArmTier2C spkDlArmTier2C
          spkIjArmHaltedTier2C spkCrArmHaltedTier2C
        simp [Comp.queries, wk1Comp_queries, samIfNec512Tier2C_queries,
          drSendAtomicC_queries, receiveSpkAtomicC_queries]
      simp only [spkLeakRedRealTier2, CostedReduction.totalQueries, hi, hs, Comp.queries]; omega)

/-! ### Relational simulation against `CryptoVerification.E2E.spkLeakRed` -/

private def SpkTier2SimRel (s : BitVec 256) (_m : ℕ)
    (st₁ : (Ty.prod (S := ASig) BV256 (tier2GsTy ℓ Pt)).denote)
    (gs : GameState (GhostState Bytes) (Plain ℓ) Bytes) : Prop :=
  ∃ d : Tier2Gs ℓ, st₁ = (s, tier2GsEnc Pt d) ∧ Tier2GsRel ℓ gs d ∧
    ∀ Q : Party, PartyReachInv C K (gs.st Q)

private def spkInitImpl (s : BitVec 256) :
    OracleComp (unifSpec + prfSpec Pt (BitVec 256))
      (Unit × GameState (GhostState Bytes) (Plain ℓ) Bytes) := do
  let b ← (liftM ($ᵗ Bool : ProbComp Bool) :
    OracleComp (unifSpec + prfSpec Pt (BitVec 256)) Bool)
  let ck0 ← (liftM ($ᵗ (BitVec 256) : ProbComp (BitVec 256)) :
    OracleComp (unifSpec + prfSpec Pt (BitVec 256)) (BitVec 256))
  let rest ← (liftM ($ᵗ (BitVec 256 × BitVec 256) : ProbComp (BitVec 256 × BitVec 256)) :
    OracleComp (unifSpec + prfSpec Pt (BitVec 256)) (BitVec 256 × BitVec 256))
  let stA ← initAOracle (Pt := Pt) Pspqr Dh ck0 s rest.1 rest.2
  let stB := (Pspqr).initB ⟨0, ck0, s, rest.1, rest.2⟩
  return ((), { st := fun Q => match Q with | .A => stA | .B => stB, b := b })

private theorem spkInitTier2C_rel (qAdv : ℕ) (s : BitVec 256) :
    OracleCompRel
      (fun r₁ r₂ => r₁.1 = r₂.1 ∧ SpkTier2SimRel (ℓ := ℓ) (Pt := Pt) C K s qAdv r₁.2 r₂.2)
      ((spkInitTier2C (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT idA idB lam).eval (.cons s .nil))
      (spkInitImpl (ℓ := ℓ) (Pt := Pt) C K Dh idA idB s) :=
  tier2SpkInitCore_rel C K Dh encPt encT decT idA idB lam
    (SpkTier2SimRel (ℓ := ℓ) (Pt := Pt) C K s qAdv) _
    (fun b _ _ _ stA stB => { st := fun Q => match Q with | .A => stA | .B => stB, b := b }) s
    fun b ck0 alice pqr prk hgsT2 hrel hinv =>
      ⟨Tier2Gs.init (SpkTier2ArmsCommon.spkInitStA C K idA idB ck0 s alice pqr prk)
        ((Pspqr).initB ⟨0, ck0, s, alice, pqr⟩) b, Prod.ext rfl hgsT2, hrel, hinv⟩

private theorem spkDlArmTier2C_rel (hℓ : ℓ < 10 ^ 6) (s : BitVec 256) (m : ℕ)
    (Q : Party) (c : Bytes) (d : Tier2Gs ℓ)
    (gs : GameState (GhostState Bytes) (Plain ℓ) Bytes)
    (hrel : Tier2GsRel ℓ gs d) (hinv : ∀ Q', PartyReachInv C K (gs.st Q')) :
    OracleCompRel
      (fun r₁ r₂ =>
        (e2eSessionCodec ℓ Pt).rdec (.inl (.inl (.inr (Q, c)))) r₁.1 = r₂.1 ∧
        SpkTier2SimRel (ℓ := ℓ) (Pt := Pt) C K s m r₁.2 r₂.2)
      ((spkDlArmTier2C C K Dh encPt encT decT lam).eval
        (.cons (S := ASig) (s, (tier2GsEnc Pt d, (partyEnc Q, c))) .nil))
      ((deliverSpk (PQC := BitVec 512) Pspqr ℓ Dh encT decT s (Q, c)).run gs) := by
  let sq : (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Domain :=
    .inl (.inl (.inr (Q, c)))
  have h : OracleCompRel
      (fun r₁ r₂ =>
        (e2eSessionCodec ℓ Pt).rdec sq r₁.1 = r₂.1.1 ∧
        SpkTier2SimRel (ℓ := ℓ) (Pt := Pt) C K s m r₁.2 r₂.1.2)
      ((spkDlArmTier2C C K Dh encPt encT decT lam).eval
        (.cons (S := ASig) (s, (tier2GsEnc Pt d, (partyEnc Q, c))) .nil))
      ((fun rs => (rs, ())) <$>
        (deliverSpk (PQC := BitVec 512) Pspqr ℓ Dh encT decT s (Q, c)).run gs) := by
    rw [spkDlArmTier2C]
    exact tier2DeliverSpkArm_rel C K Dh encPt encT decT idA idB lam hℓ
      (stT := .prod BV256 (tier2GsTy ℓ Pt))
      (t0 := .prod BV256 (.prod (tier2GsTy ℓ Pt) (.prod .bool (B 32))))
      (fun st gs' (_ : Unit) => SpkTier2SimRel C K s m st gs') (fun _ => ())
      (.fst (.snd .v0)) (.fst (.snd (.snd .v0))) (.snd (.snd (.snd .v0)))
      (.pair (.fst .v0) (.fst (.snd .v0))) (.pair (.fst .v3) (.fst (.snd .v3)))
      (atomicDraw256 (I := PrfI) rfl) _ _
      (s, (tier2GsEnc Pt d, (partyEnc Q, c))) s Q c d gs hrel rfl rfl rfl
      ⟨d, rfl, hrel, hinv⟩ (fun _ _ => ⟨d, rfl, hrel, hinv⟩)
      (fun _ => by rw [atomicDraw256_eval, extractPtPrfIface_liftP])
      (fun r rc => tier2RecvSpk_eval C K Dh encPt encT decT idA idB lam _ _ _ _ _ s (gs.st Q) c rc
        rfl (by rw [eval_pGet_gsStTier2E _ _ _ d Q rfl rfl, hrel.h_st]) rfl rfl (hinv Q))
      (fun r rc st' t' i' m' hst' => by
        let ρ₄ : Env (S := ASig) [.prod GhostStT (.prod .nat (.prod .nat PlainT)),
            AtomicSessionBridge.drRecvAtomicOutT ℓ Pt, BV256, SpkTier2BookkeepingBase.tier2RecTy ℓ Pt,
            .prod BV256 (.prod (tier2GsTy ℓ Pt) (.prod .bool (B 32)))] :=
          .cons (st', (t', (i', m'))) (.cons (some (st', (t', (i', m'))))
            (.cons rc (.cons (SpkTier2BookkeepingBase.tier2RecEnc r)
              (.cons (s, (tier2GsEnc Pt d, (partyEnc Q, c))) .nil))))
        have hrpos : (tier2RecPos .v3 : Expr AOps _ posTy).eval ρ₄ = CryptoGames.SM.posEnc r.pos :=
          eval_tier2RecPos _ ρ₄ r rfl
        have hch : (gsChallTier2E (.fst (.snd .v4)) (tier2RecPos .v3) : Expr AOps _ .bool).eval ρ₄ =
            gs.chall.contains r.pos := by
          rw [eval_gsChallTier2E _ _ ρ₄ d r.pos rfl hrpos, hrel.challContains_eq r.pos]
        have hmOut : (Expr.ite (gsChallTier2E (.fst (.snd .v4)) (tier2RecPos .v3)) .none
            (.some (.snd (.snd (.snd .v0)))) : Expr AOps _ (.opt PlainT)).eval ρ₄ =
            if gs.chall.contains r.pos then none else some m' := by
          change (if (gsChallTier2E _ _).eval ρ₄ then none else some m') = _; rw [hch]
        have hacc := eval_acceptCiphertextTier2E (O := AOps)
          (.fst (.snd .v4)) (.fst (.snd (.snd .v4))) (.fst .v0) (tier2RecPos .v3) ρ₄ d Q r.pos
          rfl rfl hrpos
        refine ⟨?_, d.accept Q st' r.pos, by change (s, _) = _; rw [hacc]; rfl,
          tier2GsRel_accept_preserves hrel Q st' r.pos, partyReachInv_accept C K hinv Q hst' r.pos⟩
        rw [CryptoGames.SM.pair_eval, eval_tier2SmRRecvE]; dsimp only [Expr.eval]
        rw [eval_tier2RecvAccE, hmOut]
        exact e2eSessionCodec_rdec_tier2SmRenc (Pt := Pt) sq
          (some (.accepted t' i' (if gs.chall.contains r.pos then none else some m'))))
  rw [← bind_pure ((spkDlArmTier2C C K Dh encPt encT decT lam).eval _),
    show (deliverSpk (PQC := BitVec 512) Pspqr ℓ Dh encT decT s (Q, c)).run gs =
      ((fun rs => (rs, ())) <$>
        (deliverSpk (PQC := BitVec 512) Pspqr ℓ Dh encT decT s (Q, c)).run gs) >>=
      fun p => pure p.1 by simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind, bind_pure]]
  exact OracleCompRel.bind h fun _ _ ⟨h1, h2⟩ => .pureP ⟨h1, h2⟩

private theorem spkTrArmTier2C_rel (qep : ℕ) (Q : Party) (msg : Plain ℓ)
    (optR : Option (BitVec 512)) (d : Tier2Gs ℓ)
    (gs : GameState (GhostState Bytes) (Plain ℓ) Bytes)
    (hrel : Tier2GsRel ℓ gs d) (hinv : ∀ Q', PartyReachInv C K (gs.st Q')) :
    OracleCompRel
      (fun r₁ r₂ =>
        (e2eSessionCodec ℓ Pt).rdec (.inl (.inl (.inl (.inl (Q, msg, optR))))) r₁.1 = r₂.1 ∧
        (∃ d', r₁.2 = tier2GsEnc Pt d' ∧ Tier2GsRel ℓ r₂.2 d') ∧
        ∀ Q', PartyReachInv C K (r₂.2.st Q'))
      ((spkTrArmTier2C C K Dh encPt encT decT lam qep).eval
        (.cons (S := ASig) (tier2GsEnc Pt d, (partyEnc Q, (msg, optR))) .nil))
      (liftM ((transmitR (sessionSchemeU Pspqr ℓ) 3 qep
        (configRefuseEarlyBobCorr decT encT) (Q, msg, optR)).run gs)) := by
  let sq : (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Domain :=
    .inl (.inl (.inl (.inl (Q, msg, optR))))
  rw [spkTrArmTier2C, transmitR_run_liftM]
  refine tier2SendOuter_rel (tArg := .prod PlainT (.opt BV512)) C K Dh encPt encT decT lam qep
    ((e2eSessionCodec ℓ Pt).rdec sq) (fun w => e2eSessionCodec_rdec_tier2SmRenc (Pt := Pt) sq w)
    _ _ _ .nil Q (msg, optR) optR d gs hrel hinv ?_ ?_
  · rw [samIfNec512Tier2C_eval (lam := lam)]; rfl
  · intro coins bad gs₁ d₁ hrel₁ hinv₁
    refine tier2SendRecord_rel C K Dh encPt encT decT idA idB lam _ (.fst (.snd (.snd .v3))) _
      (fun r₁ r₂ => (e2eSessionCodec ℓ Pt).rdec sq r₁ = r₂)
      (fun ct => e2eSessionCodec_rdec_tier2SmRenc (Pt := Pt) sq (some ct))
      Q msg coins false d₁ gs₁ rfl rfl ?_ (fun _ => rfl) hrel₁ hinv₁
    have hinp : (Expr.pair (pGet (gsStTier2E .v0) (.fst (.snd .v2)))
        (.pair (.fst (.snd (.snd .v2))) (.fst .v1)) :
        Expr AOps _ (.prod GhostStT (.prod PlainT BV512))).eval
        (.cons (tier2GsEnc Pt d₁) (.cons (t := .prod BV512 .bool) (coins, bad)
          (.cons (t := .prod (tier2GsTy ℓ Pt) (.prod .bool (.prod PlainT (.opt BV512))))
            (tier2GsEnc Pt d, (partyEnc Q, (msg, optR))) .nil))) =
        (gs₁.st Q, (msg, coins)) := by
      change ((pGet _ _).eval _, (msg, coins)) = _
      rw [eval_pGet_gsStTier2E _ _ _ d₁ Q rfl rfl, hrel₁.h_st]
    rw [drSendAtomicC_eval_params (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) PrfI _ _ idA idB (by rw [hinp]; exact hinv₁ Q), hinp]; rfl

private theorem spkChArmTier2C_rel (qep : ℕ) (Q : Party) (m₀ m₁ : Plain ℓ)
    (optR : Option (BitVec 512)) (d : Tier2Gs ℓ)
    (gs : GameState (GhostState Bytes) (Plain ℓ) Bytes)
    (hrel : Tier2GsRel ℓ gs d) (hinv : ∀ Q', PartyReachInv C K (gs.st Q')) :
    OracleCompRel
      (fun r₁ r₂ =>
        (e2eSessionCodec ℓ Pt).rdec (.inl (.inl (.inl (.inr (Q, m₀, m₁, optR))))) r₁.1 = r₂.1 ∧
        (∃ d', r₁.2 = tier2GsEnc Pt d' ∧ Tier2GsRel ℓ r₂.2 d') ∧
        ∀ Q', PartyReachInv C K (r₂.2.st Q'))
      ((spkChArmTier2C C K Dh encPt encT decT lam qep).eval
        (.cons (S := ASig) (tier2GsEnc Pt d, (partyEnc Q, (m₀, (m₁, optR)))) .nil))
      (liftM ((challR (sessionSchemeU Pspqr ℓ) 3 qep
        (configRefuseEarlyBobCorr decT encT) (Q, m₀, m₁, optR)).run gs)) := by
  let sq : (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Domain :=
    .inl (.inl (.inl (.inr (Q, m₀, m₁, optR))))
  rw [spkChArmTier2C, challR_run_liftM]
  refine tier2SendOuter_rel (tArg := .prod PlainT (.prod PlainT (.opt BV512))) C K Dh encPt encT decT lam qep
    ((e2eSessionCodec ℓ Pt).rdec sq) (fun w => e2eSessionCodec_rdec_tier2SmRenc (Pt := Pt) sq w)
    _ _ _ .nil Q (m₀, (m₁, optR)) optR d gs hrel hinv ?_ ?_
  · rw [samIfNec512Tier2C_eval (lam := lam)]; rfl
  · intro coins bad gs₁ d₁ hrel₁ hinv₁
    refine tier2SafeChGate_rel (tArg := .prod PlainT (.prod PlainT (.opt BV512))) C K Dh encPt encT decT idA idB lam ((e2eSessionCodec ℓ Pt).rdec sq)
      (fun w => e2eSessionCodec_rdec_tier2SmRenc (Pt := Pt) sq w) _ .nil Q (m₀, (m₁, optR))
      m₀ m₁ coins bad d d₁ gs gs₁ hrel hinv hrel₁ ?_
    refine tier2SendRecord_rel C K Dh encPt encT decT idA idB lam _
      (.ite (gsBTier2E (.fst .v3)) (.fst (.snd (.snd (.snd .v3)))) (.fst (.snd (.snd .v3)))) _
      (fun r₁ r₂ => (e2eSessionCodec ℓ Pt).rdec sq r₁ = r₂)
      (fun ct => e2eSessionCodec_rdec_tier2SmRenc (Pt := Pt) sq (some ct))
      Q (if gs.b then m₁ else m₀) coins true d₁ gs₁ rfl rfl ?_
      (fun _ => by
        simp only [Expr.eval, gsBTier2E, tier2GsEnc, Env.get, Expr.v3]; rw [hrel.h_b])
      hrel₁ hinv₁
    have hinp : (Expr.pair (pGet (gsStTier2E .v0) (.fst (.snd .v2)))
        (.pair (.ite (gsBTier2E (.fst .v2))
          (.fst (.snd (.snd (.snd .v2)))) (.fst (.snd (.snd .v2)))) (.fst .v1)) :
        Expr AOps _ (.prod GhostStT (.prod PlainT BV512))).eval
        (.cons (tier2GsEnc Pt d₁) (.cons (t := .prod BV512 .bool) (coins, bad)
          (.cons (t := .prod (tier2GsTy ℓ Pt) (.prod .bool (.prod PlainT (.prod PlainT (.opt BV512)))))
            (tier2GsEnc Pt d, (partyEnc Q, (m₀, (m₁, optR)))) .nil))) =
        (gs₁.st Q, (if gs.b then m₁ else m₀, coins)) := by
      change ((pGet _ _).eval _, ((if (gsBTier2E _).eval _ then m₁ else m₀), coins)) = _
      rw [eval_pGet_gsStTier2E _ _ _ d₁ Q rfl rfl, hrel₁.h_st,
        eval_gsBTier2E _ _ d rfl, hrel.h_b]
    rw [drSendAtomicC_eval_params (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) PrfI _ _ idA idB
      (by rw [hinp]; exact hinv₁ Q), hinp]; rfl

private theorem spkStepTier2C_rel (hℓ : ℓ < 10 ^ 6) (qep : ℕ) (s : BitVec 256) (m : ℕ)
    (sq : (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Domain)
    (st₁ : (Ty.prod (S := ASig) BV256 (tier2GsTy ℓ Pt)).denote)
    (gs : GameState (GhostState Bytes) (Plain ℓ) Bytes)
    (hs : SpkTier2SimRel (ℓ := ℓ) (Pt := Pt) C K s (m + 1) st₁ gs) :
    OracleCompRel
      (fun r₁ r₂ => r₁.1 = r₂.1 ∧ SpkTier2SimRel (ℓ := ℓ) (Pt := Pt) C K s m r₁.2 r₂.2)
      (((spkLeakRedRealTier2 (Pt := Pt) C K Dh encPt encT decT idA idB lam ℓ qep).impl
          (.inr sq)).run st₁)
      ((spkOracleImpl Pspqr ℓ Dh encT decT qep s (.inr sq)).run gs) := by
  rcases hs with ⟨d, rfl, hrel, hinv⟩
  dsimp only [CostedReduction.impl, handlerImpl, spkLeakRedRealTier2]
  let ρs : Env (S := ASig) [.prod BV256 (tier2GsTy ℓ Pt), smQT] :=
    .cons (s, tier2GsEnc Pt d) (.cons ((e2eSessionCodec ℓ Pt).qenc sq) .nil)
  change OracleCompRel _
    ((spkStepTier2C C K Dh encPt encT decT lam qep).eval ρs >>=
      fun p => pure ((e2eSessionCodec ℓ Pt).rdec sq p.1, p.2)) _
  rcases sq with ((((⟨Q, msg, optR⟩ | ⟨Q, m₀, m₁, optR⟩) | ⟨Q, c⟩) | ⟨Q, c⟩) | Q)
  · dsimp only [spkStepTier2C, spkOracleImpl, CryptoVerification.E2E.liftSpkGameM, StateT.run_mk,
      ρs, e2eSessionCodec, smQenc, Expr.v0, Expr.v1, Expr.v2, Expr.v3]
    repeat (rw [comp_eval_caseSum]; simp only [Expr.eval, Env.get])
    simp only [partyToBool_eq_partyEnc, comp_eval_bind, wk1Comp_eval, comp_eval_ret, bind_assoc,
      pure_bind]
    rw [← bind_pure (liftM _)]
    exact OracleCompRel.bind
      (spkTrArmTier2C_rel C K Dh encPt encT decT idA idB lam qep Q msg optR d gs hrel hinv)
      fun _ _ ⟨hans, ⟨d', hd', hrel'⟩, hinv'⟩ =>
        .pureP ⟨hans, d', by simp only [Expr.eval, Env.get, hd'], hrel', hinv'⟩
  · dsimp only [spkStepTier2C, spkOracleImpl, CryptoVerification.E2E.liftSpkGameM, StateT.run_mk,
      ρs, e2eSessionCodec, smQenc, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4]
    repeat (rw [comp_eval_caseSum]; simp only [Expr.eval, Env.get])
    simp only [partyToBool_eq_partyEnc, comp_eval_bind, wk1Comp_eval, comp_eval_ret, bind_assoc,
      pure_bind]
    rw [← bind_pure (liftM _)]
    exact OracleCompRel.bind
      (spkChArmTier2C_rel C K Dh encPt encT decT idA idB lam qep Q m₀ m₁ optR d gs hrel hinv)
      fun _ _ ⟨hans, ⟨d', hd', hrel'⟩, hinv'⟩ =>
        .pureP ⟨hans, d', by simp only [Expr.eval, Env.get, hd'], hrel', hinv'⟩
  · dsimp only [spkStepTier2C, spkOracleImpl, ρs, e2eSessionCodec, smQenc,
      Expr.v0, Expr.v1, Expr.v2, Expr.v3]
    repeat (rw [comp_eval_caseSum]; simp only [Expr.eval, Env.get])
    simp only [partyToBool_eq_partyEnc, comp_eval_bind, wk1Comp_eval, comp_eval_ret, pure_bind]
    rw [← bind_pure ((deliverSpk (PQC := BitVec 512) Pspqr ℓ Dh encT decT s (Q, c)).run gs)]
    exact OracleCompRel.bind
      (spkDlArmTier2C_rel C K Dh encPt encT decT idA idB lam hℓ s m Q c d gs hrel hinv)
      fun _ _ hr => .pureP hr
  · dsimp only [spkStepTier2C, spkOracleImpl, ρs, e2eSessionCodec, smQenc,
      Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4]
    repeat (rw [comp_eval_caseSum]; simp only [Expr.eval, Env.get])
    simp only [partyToBool_eq_partyEnc, comp_eval_bind, wk1Comp_eval, comp_eval_ret, pure_bind]
    rw [← bind_pure ((CryptoVerification.E2E.injectSpk (PQC := BitVec 512) Pspqr ℓ Dh encT decT qep s (Q, c)).run gs)]
    exact OracleCompRel.bind
      (tier2InjectSpkArm_rel C K Dh encPt encT decT idA idB lam hℓ qep s Q c d gs hrel hinv)
      fun _ _ hr => .pureP hr
  · dsimp only [spkStepTier2C, spkOracleImpl, CryptoVerification.E2E.liftSpkGameM, StateT.run_mk,
      ρs, e2eSessionCodec, smQenc, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v6]
    repeat (rw [comp_eval_caseSum]; simp only [Expr.eval, Env.get])
    simp only [partyToBool_eq_partyEnc, comp_eval_bind, wk1Comp_eval, comp_eval_ret, bind_assoc,
      pure_bind]
    rw [← bind_pure (liftM _)]
    exact OracleCompRel.bind
      (tier2CrArmHalted_rel C K Dh encPt encT decT lam Q d gs hrel hinv)
      fun _ _ ⟨hans, ⟨d', hd', hrel'⟩, hinv'⟩ =>
        .pureP ⟨hans, d', by simp only [Expr.eval, Env.get, hd'], hrel', hinv'⟩

/-- Exact `evalSpkLeakRed` agreement of `spkLeakRedTier2` with `CryptoVerification.E2E.spkLeakRed`. -/
theorem spkLeakRedTier2_eval (ℓ q qep : ℕ) (s : BitVec 256)
    (A : CryptoGames.SM.Adversary (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
    (hA : CryptoGames.SM.MakesAtMostQueries A q) (hℓ : ℓ < 10 ^ 6) :
    CryptoVerification.E2E.evalSpkLeakRed
        (spkLeakRedTier2 (Pt := Pt) C K Dh encPt encT decT idA idB lam ℓ q qep) s A =
      CryptoVerification.E2E.spkLeakRed Pspqr Dh encPt encT decT qep s A := by
  change (spkLeakRedTier2 (Pt := Pt) C K Dh encPt encT decT idA idB lam ℓ q qep).eval
      (fun _ => A) s = _
  simp only [spkLeakRedTier2, hℓ, ↓reduceIte]
  rw [eval_eq_simulateQ_of_rel
    (R := spkLeakRedRealTier2 (Pt := Pt) C K Dh encPt encT decT idA idB lam ℓ qep)
    (Rel := SpkTier2SimRel (ℓ := ℓ) (Pt := Pt) C K s)
    (initImpl := spkInitImpl (ℓ := ℓ) (Pt := Pt) C K Dh idA idB)
    (so := spkOracleImpl Pspqr ℓ Dh encT decT qep s)
    (finishImpl := fun gs b' => pure (gs.b == b' || gs.win))
    (qAdv := q) (x := s)
    (hinit := spkInitTier2C_rel C K Dh encPt encT decT idA idB lam q s)
    (hU := fun _ _ => rfl)
    (hstep := fun m sq s₁ gs hs =>
      spkStepTier2C_rel C K Dh encPt encT decT idA idB lam hℓ qep s m sq s₁ gs hs)
    (hfin := fun s₁ gs b' ⟨d, hs₁, hrel, _⟩ => by
      let ρf : Env (S := atomicSig ℓ Pt) [.prod BV256 (tier2GsTy ℓ Pt), .bool] :=
        .cons s₁ (.cons b' .nil)
      dsimp only [spkLeakRedRealTier2]
      rw [comp_eval_ret, orE_eval, boolEq_eval,
        eval_gsBTier2E (.snd .v0) ρf d (by simp [ρf, hs₁, Expr.eval, Expr.v0]),
        eval_gsWinTier2E (.snd .v0) ρf d (by simp [ρf, hs₁, Expr.eval, Expr.v0]),
        hrel.h_b, hrel.h_win]; rfl)
    (hmono := fun _ h => h) (A := fun _ => A)
    (hb := fun _ => isQueryBoundP_of_makesAtMostQueries hA)]
  unfold spkInitImpl CryptoVerification.E2E.spkLeakRed; simp only [bind_assoc]
  refine bind_congr fun b => bind_congr fun ck0 => bind_congr fun rest => bind_congr fun stA => ?_
  simp only [pure_bind]
  refine bind_congr_of_mem_support' _ fun r hr => ?_
  rw [simulateQ_spkOracleImpl_b (P := Pspqr) (ℓ := ℓ) (Dh := Dh) (encT := encT) (decT := decT)
    (qep := qep) (s := s) A _ r hr]

theorem spkLeakRedTier2_eval_paramsV1 (ℓ q qep : ℕ) (s : BitVec 256)
    (A : CryptoGames.SM.Adversary (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
    (hA : CryptoGames.SM.MakesAtMostQueries A q) (hℓ : ℓ < 10 ^ 6) :
    CryptoVerification.E2E.evalSpkLeakRed
        (spkLeakRedTier2 (Pt := Pt) C K Dh encPt encT decT idA idB lam ℓ q qep) s A =
      CryptoVerification.E2E.spkLeakRed
        (CryptoVerification.E2E.paramsV1 C K idA idB) Dh encPt encT decT qep s A :=
  spkLeakRedTier2_eval C K Dh encPt encT decT idA idB lam ℓ q qep s A hA hℓ

end SpkLeakRedTier2

end Computational.Proofs.Game.PromotedCostedReds.SpkLeakRedTier2Prog
