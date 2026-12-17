/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Game.PromotedCostedReds.SpkHop2Tier2Prog -- proof-setup: allow-public-import
public import Computational.Proofs.Game.PromotedCostedReds.KemFailTrackTier2 -- proof-setup: allow-public-import
import Computational.Proofs.ReductionDsl.SessionIoFacts
import Computational.Proofs.ReductionDsl.GRedBoundedOfBounds
import Computational.Proofs.Game.PromotedCostedReds.AtomicOpsHonest
import Computational.Proofs.Game.PromotedCostedReds.SpkTier2Lift
import Computational.Proofs.Game.PromotedCostedReds.SpkTier2Keys
import Computational.Proofs.Game.PromotedCostedReds.SpkTier2BookkeepingBase
import Computational.Proofs.Game.PromotedCostedReds.SpkTier2Bookkeeping
import Computational.Proofs.Tactics.RdslBoundTactic
import ProofLib.Solvers

/-!
# Tier-2 Tracker-Halted Hop-2 Step Handler and Reductions

Constructs the table-backed tracker-halted Hop-2 state `hop2HaltedTier2StTy`, initializers,
5-arm step handler `hop2StepTier2TrackC`, and `CostedReduction`s `spkHop2PrgProgHaltedTier2` and
`spkHop2PrfProgHaltedTier2` bounded by `spkTier2Budget`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Game.PromotedCostedReds.HaltedSpkHop2Tier2Step

open OracleSpec OracleComp
open _root_.ReductionDsl (Ty Ops Iface Expr Comp CostedReduction bits bits_mono reductionSizeBudget
  atomicSig atomicSessionOps coinOnlyIface extractPtPrfIface e2eSessionCodec BV256 BV512 PtT
  GhostStT PlainT B smQT smRT)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun)
open CryptoGames.SM (posTy orE maxN pGet sendsInE)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey GhostState maxForwardJumps)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.LibsignalSession (GRedBounded)
open CryptoVerification.E2E (Bytes spkTier2Budget SpkSwapPrgHybridProg SpkSwapPrfHybridProg)
open CryptoVerification.E2E.Costed (gRedBounded_of_bounds)
open Computational.Proofs.Game.PromotedCostedReds.AtomicOpsHonest (atomicSessionOps_sizeHonest
  atomicSamplers_sizeHonest)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (wk1Expr wk1Comp
  wk1Expr_cost wk1Comp_cost wk1Comp_queries liftExpr drSendAtomicC atomicDraw512_cost)
open Computational.Proofs.Game.PromotedCostedReds.SessionProgCommon (liftExpr_size_le
  wk1Expr_size wk1Comp_size dummyBoolSessionRed dummyBoolSessionRed_totalQueries)
open Computational.Proofs.Game.PromotedCostedReds.SpkTier2Lift (tier2PureOp tier2PtEncOp)
open Computational.Proofs.Game.PromotedCostedReds.SpkTier2Keys (chunk64NatE packChunksVar0E ptKeyE)
open Computational.Proofs.Game.PromotedCostedReds.SpkTier2BookkeepingBase (tier2SmRWireE
  tier2SmRCorrE tier2RecTy tier2RecMk tier2GsTy gsStTier2E gsBTier2E gsWinTier2E gsEpochTier2E
  gsIdxTier2E gsTLTier2E gsMaxAccTier2E gsChallTblTier2E gsChallCountTier2E gsCompTblTier2E
  gsUncompCountTier2E initGsTier2E safeChTier2E leakTier2E epMgmtTier2E corrAllowedTier2E
  afterCorrAllowedTier2E inWindowTier2E sendOKTier2E corrOKTier2E cost_tier2SmRWireE
  cost_tier2RecMk cost_initGsTier2E cost_safeChTier2E cost_epMgmtTier2E cost_sendOKTier2E)
open Computational.Proofs.Game.PromotedCostedReds.SpkTier2Bookkeeping (recordCiphertextTier2E
  hop2TblTy hop2TblInitE hop2TblSetE cost_recordCiphertextTier2E cost_hop2TblInitE cost_hop2TblSetE
  spk_totalCost_le_spkTier2Budget)
open Computational.Proofs.Game.PromotedCostedReds.SpkHop2RInDefs (compCoinToPrf cost_compCoinToPrf
  size_compCoinToPrf compCoinToPrf_wk1Comp redCoinToPrf Hop2Mode prgCoinMode prgLiftedMode
  prfOracleMode queries_compCoinToPrf_zero queries_coinOnly_zero drawBoolCoin drawBoolCoin_cost
  drawBoolCoin_size draw256Coin draw256Coin_cost draw256Coin_size sPureOp sGroupOp cost_sPureOp
  cost_sGroupOp size_sPureOp size_sGroupOp hop2ChallTy hop2InitGsE2EE cost_hop2InitGsE2EE
  size_hop2InitGsE2EE noKemKeyGenExpr_hop2InitGsE2EE liftExpr_cost_exact drSendAtomicC_cost_exact)
open Computational.Proofs.Game.PromotedCostedReds.KemFailTrackTier2 (kemTrackTier2T
  honestWiresTier2T kemSessionTrackTier2T initKemFailSessionTrackTier2E
  initKemFailSessionTrackTier2E_cost_le initKemFailSessionTrackTier2E_size_le
  stepKemFailSendTier2C stepKemFailSendTier2C_cost_le stepKemFailSendTier2C_size_le
  recordHonestWireTier2E recordHonestWireTier2E_cost_le recordHonestWireTier2E_size_le
  findRevHonestWireIdxTier2E findRevHonestWireIdxTier2E_cost_le findRevHonestWireIdxTier2E_size_le
  kemOnDeliverPostTier2E kemOnDeliverPostTier2E_cost_le kemOnDeliverPostTier2E_size_le)
open Computational.Proofs.Game.PromotedCostedReds.SpkHop2Tier2Prog (draw512Coin tier2SamIfNec512C
  hop2Tier2AuxTy hop2Tier2FullStTy auxBadTier2 auxMkTier2 stSTier2 stGsTier2 stAuxTier2 stChallTier2
  stMkTier2 hop2CrArmTier2E hop2DlArmTier2C hop2IjArmTier2C hop2StepTier2C cost_hop2CrArmTier2E
  cost_hop2DlArmTier2C cost_hop2IjArmTier2C queries_hop2RecvTier2C compCoinToPrf_hop2DlArmTier2C
  compCoinToPrf_hop2IjArmTier2C drSendAtomicC_size_le size_recordCiphertextTier2E_three
  size_epMgmtTier2E_three size_hop2StepTier2C)

section Tier2HaltedStep

set_option linter.unusedSectionVars false

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
  (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (idA idB : IdentityKey) (lam : Pt)

local notation "ASig" => atomicSig ℓ Pt
local notation "AOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "HMode" => Hop2Mode (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
  (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
local notation "S2S" => stSTier2 C K Dh encPt encT decT lam
local notation "S2Aux" => stAuxTier2 C K Dh encPt encT decT lam
local notation "S2Mk" => stMkTier2 C K Dh encPt encT decT lam
local notation "Dl2" => hop2DlArmTier2C C K Dh encPt encT decT lam
local notation "Ij2" => hop2IjArmTier2C C K Dh encPt encT decT lam
local notation "Cr2" => hop2CrArmTier2E C K Dh encPt encT decT lam
local notation "liftE" => liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh)
  (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
local notation:max "PrgCM(" l ")" => prgCoinMode (ℓ := l) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
  (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
local notation:max "PrgLM(" l ")" => prgLiftedMode (ℓ := l) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
  (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
local notation:max "PrfOM(" l ")" => prfOracleMode (ℓ := l) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
  (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)

/-- Combined `Ty.tbl`-backed tracker-halted Hop-2 state type `(hop2Tier2FullStTy, kemSessionTrackTier2T)`. -/
@[expose] def hop2HaltedTier2StTy (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) :=
  .prod (hop2Tier2FullStTy ℓ Pt) (kemSessionTrackTier2T ℓ Pt)

@[expose] def hst2Base {Γ : List (Ty ASig)} (e : Expr AOps Γ (hop2HaltedTier2StTy ℓ Pt)) :
    Expr AOps Γ (hop2Tier2FullStTy ℓ Pt) := .fst e
@[expose] def hst2SessionTr {Γ : List (Ty ASig)} (e : Expr AOps Γ (hop2HaltedTier2StTy ℓ Pt)) :
    Expr AOps Γ (kemSessionTrackTier2T ℓ Pt) := .snd e
@[expose] def hst2Tr {Γ : List (Ty ASig)} (e : Expr AOps Γ (hop2HaltedTier2StTy ℓ Pt)) :
    Expr AOps Γ (kemTrackTier2T ℓ Pt) := .fst (.snd e)
@[expose] def hst2Wires {Γ : List (Ty ASig)} (e : Expr AOps Γ (hop2HaltedTier2StTy ℓ Pt)) :
    Expr AOps Γ (honestWiresTier2T ℓ Pt) := .snd (.snd e)
@[expose] def hst2Mk {Γ : List (Ty ASig)} (baseE : Expr AOps Γ (hop2Tier2FullStTy ℓ Pt))
    (trE : Expr AOps Γ (kemTrackTier2T ℓ Pt)) (wiresE : Expr AOps Γ (honestWiresTier2T ℓ Pt)) :
    Expr AOps Γ (hop2HaltedTier2StTy ℓ Pt) := .pair baseE (.pair trE wiresE)

local notation "H2Base" => hst2Base C K Dh encPt encT decT lam
local notation "H2SessTr" => hst2SessionTr C K Dh encPt encT decT lam
local notation "H2Tr" => hst2Tr C K Dh encPt encT decT lam
local notation "H2Wires" => hst2Wires C K Dh encPt encT decT lam
local notation "H2Mk" => hst2Mk C K Dh encPt encT decT lam

@[expose] def hop2InitBodyTier2TrackC (k : ℕ) :
    Comp AOps (coinOnlyIface ℓ Pt) [.prod BV256 (hop2ChallTy ℓ Pt)] (.prod .unit (hop2HaltedTier2StTy ℓ Pt)) :=
  let dB {Γ} := drawBoolCoin (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (Γ := Γ)
  let d256 {Γ} := draw256Coin (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (Γ := Γ)
  .bind dB (.bind d256 (.bind d256 (.bind d256 (.bind d256 (.bind d256
    (let ck1E : Expr AOps _ BV256 := if k = 0 then (.snd (.snd .v6)) else .v0
     let i0E : Expr AOps _ PtT := sGroupOp .ptDh (.pair .v3 (sGroupOp .ptDh (.pair .v2 (sGroupOp .ptBase .unit))))
     let initArgE : Expr AOps _ _ :=
       .pair .v5 (.pair .v3 (.pair (.pair (sPureOp (.bv256Lit 0) .unit) ck1E) (.pair .v4 (.pair .v2 .v1))))
     let abPairE : Expr AOps _ (.prod GhostStT GhostStT) :=
       .fst (.letE initArgE (wk1Expr (liftE
         (hop2InitGsE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) idA idB))))
     let gs0E : Expr AOps _ (tier2GsTy ℓ Pt) := .letE abPairE (initGsTier2E (.fst .v0) (.snd .v0) .v6)
     let emptyTbl : Expr AOps _ (hop2TblTy ℓ Pt) := hop2TblInitE
     let aux0E : Expr AOps _ (hop2Tier2AuxTy ℓ Pt) :=
       auxMkTier2 emptyTbl (hop2TblSetE emptyTbl (.nat 0) i0E ck1E)
         (.pair (.some (.nat 1)) (.some (.nat 0))) (.pair .v2 .v3) (.bool false)
     let base0E := S2Mk (.fst .v6) gs0E aux0E (.snd .v6)
     let sessTr0E := initKemFailSessionTrackTier2E .v1
     .ret (.pair .unit (.pair base0E sessTr0E))))))))

local notation:max "InitBody2(" l ")" => hop2InitBodyTier2TrackC (ℓ := l) (Pt := Pt) C K Dh encPt encT decT idA idB lam

@[expose] def hop2InitPrfTier2TrackC (k : ℕ) :
    Comp AOps (extractPtPrfIface ℓ Pt) [BV256] (.prod .unit (hop2HaltedTier2StTy ℓ Pt)) :=
  let d256 {Γ} := draw256Coin (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (Γ := Γ)
  compCoinToPrf (.bind d256 (.bind d256 (.bind (.ret (.pair .v2 (.pair .v1 .v0)))
    (wk1Comp (hop2InitBodyTier2TrackC C K Dh encPt encT decT idA idB lam k)))))

local notation:max "InitPrf2(" l ")" => hop2InitPrfTier2TrackC (ℓ := l) (Pt := Pt) C K Dh encPt encT decT idA idB lam

@[expose] def hop2TrArmTier2TrackC {ι : Type} {T : OracleSpec ι} {I : Iface ASig T}
    (M : HMode I) (qep : ℕ) {Γ : List (Ty ASig)} (gsE : Expr AOps Γ (tier2GsTy ℓ Pt))
    (sessTrE : Expr AOps Γ (kemSessionTrackTier2T ℓ Pt))
    (trArg : Expr AOps Γ (.prod .bool (.prod PlainT (.opt BV512)))) :
    Comp AOps I Γ (.prod (smRT (ℓ := ℓ) (Pt := Pt) GhostStT) (.prod (tier2GsTy ℓ Pt) (kemSessionTrackTier2T ℓ Pt))) :=
  .bind (.ret (.pair gsE (.pair sessTrE trArg)))
    (.ite (orE (.not (sendOKTier2E (.fst .v0) (.fst (.snd (.snd .v0))))) (gsWinTier2E (.fst .v0)))
      (.ret (.pair (tier2SmRWireE .none) (.pair (.fst .v0) (.fst (.snd .v0)))))
      (.bind (tier2SamIfNec512C M (.snd (.snd (.snd (.snd .v0)))))
        (.caseOpt (epMgmtTier2E 3 qep (.fst .v1) (.fst (.snd (.snd .v1))) (.snd .v0))
          (.ret (.pair (tier2SmRWireE .none) (.pair (.fst .v1) (.fst (.snd .v1)))))
          (.bind (M.embedCoin (stepKemFailSendTier2C (I := coinOnlyIface ℓ Pt)
              (.fst (.fst (.snd .v2))) (.fst (.snd (.snd .v2))) (.fst .v1)))
            (.ite (.fst .v0)
              (.ret (.pair (tier2SmRWireE .none) (.pair (.fst .v3) (.pair (.snd .v0) (.snd (.fst (.snd .v3)))))))
              (.bind (M.embedCoin (drSendAtomicC (coinOnlyIface ℓ Pt)
                  (.pair (pGet (gsStTier2E .v1) (.fst (.snd (.snd .v3))))
                    (.pair (.fst (.snd (.snd (.snd .v3)))) (.fst .v2)))))
                (let p4 : Expr AOps _ .bool := .fst (.snd (.snd .v4))
                 let posE : Expr AOps _ posTy :=
                   .pair p4 (.pair (pGet (gsEpochTier2E .v2) p4) (.add (pGet (gsIdxTier2E .v2) p4) (.nat 1)))
                 let gs' := recordCiphertextTier2E 3 .v2 p4 (.fst .v0)
                   (tier2RecMk posE (.fst (.snd (.snd (.snd .v4)))) (.snd .v0)) (.bool false)
                 let hw' := recordHonestWireTier2E (.snd (.fst (.snd .v4))) (.snd .v0) p4
                 .ret (.pair (tier2SmRWireE (.some (.snd .v0))) (.pair gs' (.pair (.snd .v1) hw'))))))))))

@[expose] def hop2ChArmTier2TrackC {ι : Type} {T : OracleSpec ι} {I : Iface ASig T}
    (M : HMode I) (qep : ℕ) {Γ : List (Ty ASig)} (gsE : Expr AOps Γ (tier2GsTy ℓ Pt))
    (sessTrE : Expr AOps Γ (kemSessionTrackTier2T ℓ Pt))
    (chArg : Expr AOps Γ (.prod .bool (.prod PlainT (.prod PlainT (.opt BV512))))) :
    Comp AOps I Γ (.prod (smRT (ℓ := ℓ) (Pt := Pt) GhostStT) (.prod (tier2GsTy ℓ Pt) (kemSessionTrackTier2T ℓ Pt))) :=
  .bind (.ret (.pair gsE (.pair sessTrE chArg)))
    (.ite (orE (.not (sendOKTier2E (.fst .v0) (.fst (.snd (.snd .v0))))) (gsWinTier2E (.fst .v0)))
      (.ret (.pair (tier2SmRWireE .none) (.pair (.fst .v0) (.fst (.snd .v0)))))
      (.bind (tier2SamIfNec512C M (.snd (.snd (.snd (.snd (.snd .v0))))))
        (.caseOpt (epMgmtTier2E 3 qep (.fst .v1) (.fst (.snd (.snd .v1))) (.snd .v0))
          (.ret (.pair (tier2SmRWireE .none) (.pair (.fst .v1) (.fst (.snd .v1)))))
          (.ite (.not (safeChTier2E 3 .v0 (.fst (.snd (.snd .v2)))))
            (.ret (.pair (tier2SmRWireE .none) (.pair (.fst .v2) (.fst (.snd .v2)))))
            (.bind (M.embedCoin (stepKemFailSendTier2C (I := coinOnlyIface ℓ Pt)
                (.fst (.fst (.snd .v2))) (.fst (.snd (.snd .v2))) (.fst .v1)))
              (.ite (.fst .v0)
                (.ret (.pair (tier2SmRWireE .none) (.pair (.fst .v3) (.pair (.snd .v0) (.snd (.fst (.snd .v3)))))))
                (let mCh3 : Expr AOps _ PlainT :=
                   .ite (gsBTier2E (.fst .v3)) (.fst (.snd (.snd (.snd (.snd .v3))))) (.fst (.snd (.snd (.snd .v3))))
                 .bind (M.embedCoin (drSendAtomicC (coinOnlyIface ℓ Pt)
                     (.pair (pGet (gsStTier2E .v1) (.fst (.snd (.snd .v3)))) (.pair mCh3 (.fst .v2)))))
                   (let p4 : Expr AOps _ .bool := .fst (.snd (.snd .v4))
                    let mCh4 : Expr AOps _ PlainT :=
                      .ite (gsBTier2E (.fst .v4)) (.fst (.snd (.snd (.snd (.snd .v4))))) (.fst (.snd (.snd (.snd .v4))))
                    let posE : Expr AOps _ posTy :=
                      .pair p4 (.pair (pGet (gsEpochTier2E .v2) p4) (.add (pGet (gsIdxTier2E .v2) p4) (.nat 1)))
                    let gs' := recordCiphertextTier2E 3 .v2 p4 (.fst .v0) (tier2RecMk posE mCh4 (.snd .v0)) (.bool true)
                    let hw' := recordHonestWireTier2E (.snd (.fst (.snd .v4))) (.snd .v0) p4
                    .ret (.pair (tier2SmRWireE (.some (.snd .v0))) (.pair gs' (.pair (.snd .v1) hw')))))))))))

local notation "Tr2" => hop2TrArmTier2TrackC C K Dh encPt encT decT lam
local notation "Ch2" => hop2ChArmTier2TrackC C K Dh encPt encT decT lam

/-- Combined 5-arm Tier-2 tracker-halted `hop2ImplTrackHalted` handler. -/
@[expose] def hop2StepTier2TrackC {ι : Type} {T : OracleSpec ι} {I : Iface ASig T}
    (M : HMode I) (qep k : ℕ) :
    Comp AOps I [hop2HaltedTier2StTy ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)]
      (.prod (smRT (ℓ := ℓ) (Pt := Pt) GhostStT) (hop2HaltedTier2StTy ℓ Pt)) :=
  .caseSum .v1
    (.bind (Tr2 M qep (.fst (.snd (H2Base .v1))) (H2SessTr .v1) .v0)
      (let b2 := H2Base .v2
       .ret (.pair (.fst .v0) (.pair (S2Mk (S2S b2) (.fst (.snd .v0)) (S2Aux b2) (.snd (.snd (.snd b2)))) (.snd (.snd .v0))))))
    (.caseSum .v0
      (.bind (Ch2 M qep (.fst (.snd (H2Base .v2))) (H2SessTr .v2) .v0)
        (let b3 := H2Base .v3
         .ret (.pair (.fst .v0) (.pair (S2Mk (S2S b3) (.fst (.snd .v0)) (S2Aux b3) (.snd (.snd (.snd b3)))) (.snd (.snd .v0))))))
      (.caseSum .v0
        (.bind (.ret (findRevHonestWireIdxTier2E (H2Wires .v3) (.fst .v0) (.snd .v0)))
          (.bind (.ret (.pair (H2Base .v4) .v1))
            (.bind (wk1Comp (Dl2 M k))
              (let tr' := kemOnDeliverPostTier2E (.fst .v3) .v2 (.fst (.snd (.fst .v0))) (H2Tr .v6)
               .ret (.pair (.fst .v0) (H2Mk (.snd .v0) tr' (H2Wires .v6)))))))
        (.caseSum .v0
          (.bind (.ret (.pair (H2Base .v4) .v0))
            (.bind (wk1Comp (Ij2 M qep k))
              (.ret (.pair (.fst .v0) (.pair (.snd .v0) (H2SessTr .v6))))))
          (.ret (.letE (Cr2 (.fst (.snd (H2Base .v4))) .v0)
            (let b5 := H2Base .v5
             .pair (.fst .v0) (.pair (S2Mk (S2S b5) (.snd .v0) (S2Aux b5) (.snd (.snd (.snd b5))))
               (H2SessTr .v5))))))))

local notation "Step2" => hop2StepTier2TrackC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam

@[expose] def hop2GameTier2TrackRed {ι : Type} {T : OracleSpec ι} {I : Iface ASig T}
    (M : HMode I) (qep k : ℕ) :
    CostedReduction AOps I (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
      (e2eSessionCodec ℓ Pt) (.prod BV256 (hop2ChallTy ℓ Pt)) .unit .bool .bool where
  σ := hop2HaltedTier2StTy ℓ Pt
  init := M.embedCoin (InitBody2(ℓ) k)
  handle := Step2 M qep k
  finish := .ret (auxBadTier2 (S2Aux (H2Base .v0)))

local notation:max "Red2(" l ")" => hop2GameTier2TrackRed (ℓ := l) C K Dh encPt encT decT idA idB lam

@[expose] def spkHop2PrgProgHaltedTier2Real (ℓ _q qep k : ℕ) :
    SpkSwapPrgHybridProg Pt ℓ C K Dh encPt encT decT lam :=
  Red2(ℓ) PrgCM(ℓ) qep k

/-- Sub-quadratic Tier-2 `CostedReduction` for `hop2PrgRedKTrackHalted`. -/
@[expose] def spkHop2PrgProgHaltedTier2 (ℓ q qep k : ℕ) :
    SpkSwapPrgHybridProg Pt ℓ C K Dh encPt encT decT lam :=
  if ℓ < 10 ^ 6 ∧ k < 16 then spkHop2PrgProgHaltedTier2Real (Pt := Pt) C K Dh encPt encT decT idA idB lam ℓ q qep k
  else dummyBoolSessionRed (coinOnlyIface ℓ Pt) (.prod BV256 (hop2ChallTy ℓ Pt))

@[expose] def spkHop2PrfProgHaltedTier2Real (ℓ _q qep k : ℕ) :
    SpkSwapPrfHybridProg Pt ℓ C K Dh encPt encT decT lam where
  σ := hop2HaltedTier2StTy ℓ Pt
  init := InitPrf2(ℓ) k
  handle := hop2StepTier2TrackC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam PrfOM(ℓ) qep k
  finish := .ret (auxBadTier2 (S2Aux (H2Base .v0)))

/-- Sub-quadratic Tier-2 `CostedReduction` for `hop2PrfRedKTrackHalted`. -/
@[expose] def spkHop2PrfProgHaltedTier2 (ℓ q qep k : ℕ) :
    SpkSwapPrfHybridProg Pt ℓ C K Dh encPt encT decT lam :=
  if ℓ < 10 ^ 6 ∧ k < 16 then spkHop2PrfProgHaltedTier2Real (Pt := Pt) C K Dh encPt encT decT idA idB lam ℓ q qep k
  else dummyBoolSessionRed (extractPtPrfIface ℓ Pt) BV256

theorem redCoinToPrf_hop2GameTier2TrackRed_prgCoinMode (qep k : ℕ) :
    redCoinToPrf (Red2(ℓ) PrgCM(ℓ) qep k) = Red2(ℓ) PrgLM(ℓ) qep k := by
  simp only [redCoinToPrf, hop2GameTier2TrackRed, hop2StepTier2TrackC, compCoinToPrf,
    compCoinToPrf_wk1Comp, compCoinToPrf_hop2DlArmTier2C, compCoinToPrf_hop2IjArmTier2C]; rfl

private theorem queries_hop2StepTier2TrackC {ι : Type} {T : OracleSpec ι} {I : Iface ASig T}
    (M : HMode I) (qep k : ℕ) :
    (Step2 M qep k).queries M.wq (fun _ => 0) ≤ M.qStep := by
  let t0 : Ty ASig := .prod (hop2Tier2FullStTy ℓ Pt) (.prod .bool (B 32))
  have hdl := queries_hop2RecvTier2C M k (Γ := [BV256, tier2RecTy ℓ Pt, t0])
    (stChallTier2 C K Dh encPt encT decT lam (.fst .v2)) (S2Aux (.fst .v2))
    (pGet (gsStTier2E (stGsTier2 C K Dh encPt encT decT lam (.fst .v2))) (.fst (.snd .v2)))
    (.snd (.snd .v2)) .v0
  have hij := queries_hop2RecvTier2C M k (Γ := [BV256, t0])
    (stChallTier2 C K Dh encPt encT decT lam (.fst .v1)) (S2Aux (.fst .v1))
    (pGet (gsStTier2E (stGsTier2 C K Dh encPt encT decT lam (.fst .v1))) (.fst (.snd .v1)))
    (.snd (.snd .v1)) .v0
  simp only [hop2StepTier2TrackC, hop2TrArmTier2TrackC, hop2ChArmTier2TrackC,
    hop2DlArmTier2C, hop2IjArmTier2C, tier2SamIfNec512C, Comp.queries,
    wk1Comp_queries, M.embedCoin_queries]; bound_solve

private theorem cost_hop2InitBodyTier2TrackC (k : ℕ) : (InitBody2(ℓ) k).cost ≤ 75000 := by
  have hgs := (liftExpr_cost_exact (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam)
    (hop2InitGsE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) idA idB)
    (noKemKeyGenExpr_hop2InitGsE2EE (ℓ := ℓ) idA idB)).trans (cost_hop2InitGsE2EE (Pt := Pt) idA idB)
  rdsl_ub [hop2InitBodyTier2TrackC, stMkTier2, auxMkTier2,
      _root_.ReductionDsl.AtomicGroupOp.cost, _root_.ReductionDsl.AtomicPureOp.cost]
    using [hgs, cost_initGsTier2E, cost_hop2TblSetE, cost_hop2TblInitE,
      initKemFailSessionTrackTier2E_cost_le, drawBoolCoin_cost, draw256Coin_cost, wk1Expr_cost,
      cost_sGroupOp, cost_sPureOp]

private theorem cost_hop2TrArmTier2TrackC (hℓ : ℓ < 10 ^ 6) {ι : Type} {T : OracleSpec ι}
    {I : Iface ASig T} (M : HMode I) (qep : ℕ) {Γ : List (Ty ASig)}
    (gsE : Expr AOps Γ (tier2GsTy ℓ Pt)) (sessTrE : Expr AOps Γ (kemSessionTrackTier2T ℓ Pt))
    (trArg : Expr AOps Γ (.prod .bool (.prod PlainT (.opt BV512)))) :
    (Tr2 M qep gsE sessTrE trArg).cost ≤
      gsE.cost + sessTrE.cost + trArg.cost + 61 * ℓ + 2 * bits qep + 1260000 := by
  have hrc := @cost_recordCiphertextTier2E ℓ Pt _ _ C K Dh encPt encT decT lam
  have hhw := @recordHonestWireTier2E_cost_le ℓ Pt _ _ C K Dh encPt encT decT lam
  have hem : ∀ {Δ t} (c : Comp AOps (coinOnlyIface ℓ Pt) Δ t), (M.embedCoin c).cost = c.cost := M.embedCoin_cost
  rdsl_ub [hop2TrArmTier2TrackC, tier2SamIfNec512C, draw512Coin, orE, pGet,
      gsWinTier2E, gsStTier2E, gsEpochTier2E, gsIdxTier2E]
    using [cost_sendOKTier2E, cost_epMgmtTier2E, stepKemFailSendTier2C_cost_le,
      drSendAtomicC_cost_exact, hrc hℓ, hhw hℓ, cost_tier2SmRWireE, cost_tier2RecMk, hem, atomicDraw512_cost]

private theorem cost_hop2ChArmTier2TrackC (hℓ : ℓ < 10 ^ 6) {ι : Type} {T : OracleSpec ι}
    {I : Iface ASig T} (M : HMode I) (qep : ℕ) {Γ : List (Ty ASig)}
    (gsE : Expr AOps Γ (tier2GsTy ℓ Pt)) (sessTrE : Expr AOps Γ (kemSessionTrackTier2T ℓ Pt))
    (chArg : Expr AOps Γ (.prod .bool (.prod PlainT (.prod PlainT (.opt BV512))))) :
    (Ch2 M qep gsE sessTrE chArg).cost ≤
      gsE.cost + sessTrE.cost + chArg.cost + 61 * ℓ + 2 * bits qep + 1261000 := by
  have hrc := @cost_recordCiphertextTier2E ℓ Pt _ _ C K Dh encPt encT decT lam
  have hhw := @recordHonestWireTier2E_cost_le ℓ Pt _ _ C K Dh encPt encT decT lam
  have hem : ∀ {Δ t} (c : Comp AOps (coinOnlyIface ℓ Pt) Δ t), (M.embedCoin c).cost = c.cost := M.embedCoin_cost
  rdsl_ub [hop2ChArmTier2TrackC, tier2SamIfNec512C, draw512Coin, orE, pGet,
      gsWinTier2E, gsBTier2E, gsStTier2E, gsEpochTier2E, gsIdxTier2E]
    using [cost_sendOKTier2E, cost_epMgmtTier2E, cost_safeChTier2E, stepKemFailSendTier2C_cost_le,
      drSendAtomicC_cost_exact, hrc hℓ, hhw hℓ, cost_tier2SmRWireE, cost_tier2RecMk, hem, atomicDraw512_cost]

private theorem cost_hop2StepTier2TrackC (hℓ : ℓ < 10 ^ 6) {k : ℕ} (hk : k < 16)
    {ι : Type} {T : OracleSpec ι} {I : Iface ASig T} (M : HMode I) (qep : ℕ) :
    (Step2 M qep k).cost ≤ 5165000 + 61 * ℓ + 2 * bits qep := by
  have htr := @cost_hop2TrArmTier2TrackC ℓ Pt _ _ _ C K Dh encPt encT decT lam hℓ
  have hch := @cost_hop2ChArmTier2TrackC ℓ Pt _ _ _ C K Dh encPt encT decT lam hℓ
  have hfind := @findRevHonestWireIdxTier2E_cost_le ℓ Pt _ _ C K Dh encPt encT decT lam
  rdsl_ub [hop2StepTier2TrackC, hst2Base, hst2SessionTr, hst2Tr, hst2Wires, hst2Mk,
      stSTier2, stAuxTier2, stMkTier2]
    using [htr, hch, hfind hℓ, cost_hop2DlArmTier2C C K Dh encPt encT decT lam hℓ hk M,
      kemOnDeliverPostTier2E_cost_le, cost_hop2IjArmTier2C C K Dh encPt encT decT lam hℓ hk M qep,
      cost_hop2CrArmTier2E, wk1Comp_cost]

private theorem size_hop2TblSetE_local {Γ : List (Ty ASig)} (tblE : Expr AOps Γ (hop2TblTy ℓ Pt))
    (tE : Expr AOps Γ .nat) (qE : Expr AOps Γ PtT) (vE : Expr AOps Γ BV256) :
    (hop2TblSetE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) tblE tE qE vE).size ≤ tblE.size + tE.size + qE.size + vE.size + 490 := by
  have hb : bits 0 = 1 ∧ bits 8 = 4 ∧ bits 16 = 5 ∧ bits 24 = 5 ∧ bits 32 = 6 ∧ bits (2 ^ 64) = 65 := by decide
  dsimp only [hop2TblSetE, ptKeyE, packChunksVar0E, chunk64NatE, tier2PureOp, tier2PtEncOp,
    Expr.size, Expr.v0, atomicSessionOps, _root_.ReductionDsl.atomicFig8Ops,
    _root_.ReductionDsl.atomicFsOps, Ops.sum, Sum.elim, _root_.ReductionDsl.atomicPureOps,
    _root_.ReductionDsl.atomicPtEncOps, _root_.ReductionDsl.AtomicPureOp.opSize]
  simp only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2]; bound_solve

private theorem size_hop2InitBodyTier2TrackC (k : ℕ) :
    (InitBody2(ℓ) k).size ≤ 6300 := by
  have hgs : (liftE (hop2InitGsE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) idA idB)).size ≤ 4950 :=
    (liftExpr_size_le _).trans (by
      have := size_hop2InitGsE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) idA idB
      bound_solve)
  rdsl_ub [hop2InitBodyTier2TrackC, stMkTier2, auxMkTier2, hop2TblInitE, initGsTier2E,
      _root_.ReductionDsl.AtomicPureOp.opSize]
    using [hgs, size_hop2TblSetE_local, initKemFailSessionTrackTier2E_size_le,
      drawBoolCoin_size, draw256Coin_size, wk1Expr_size, size_sGroupOp, size_sPureOp]

private theorem size_hop2StepTier2TrackC (hℓ : ℓ < 10 ^ 6) {k : ℕ} (hk : k < 16)
    {ι : Type} {T : OracleSpec ι} {I : Iface ASig T} (M : HMode I) (qep : ℕ) :
    (Step2 M qep k).size ≤ 7850000 + 9 * bits qep := by
  have hd512 : ∀ {Δ : List (Ty ASig)}, (draw512Coin (ℓ := ℓ) (Pt := Pt) (C := C) (K := K)
      (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (Γ := Δ)).size = 2 := rfl
  have hdij : (Dl2 M k).size + (Ij2 M qep k).size ≤ 7460000 + 5 * bits qep := by
    have hst := size_hop2StepTier2C C K Dh encPt encT decT lam hℓ hk M qep
    dsimp only [hop2StepTier2C] at hst; simp only [Comp.size, wk1Comp_size] at hst; bound_solve
  have hrc := @size_recordCiphertextTier2E_three ℓ Pt _ _ _ C K Dh encPt encT decT lam hℓ
  have hhw := @recordHonestWireTier2E_size_le ℓ Pt _ _ C K Dh encPt encT decT lam
  have hfind := @findRevHonestWireIdxTier2E_size_le ℓ Pt _ _ C K Dh encPt encT decT lam
  have hems : ∀ {Δ t} (c : Comp AOps (coinOnlyIface ℓ Pt) Δ t), (M.embedCoin c).size = c.size := M.embedCoin_size
  rdsl_ub_step [hop2StepTier2TrackC, hop2TrArmTier2TrackC, hop2ChArmTier2TrackC, hop2CrArmTier2E,
      tier2SamIfNec512C, hst2Base, hst2SessionTr, hst2Tr, hst2Wires, hst2Mk, stSTier2, stAuxTier2,
      stMkTier2, tier2SmRWireE, tier2SmRCorrE, tier2RecMk, sendOKTier2E, safeChTier2E, leakTier2E,
      sendsInE, CryptoGames.SM.healedByE, CryptoGames.SM.maxOptE, CryptoGames.SM.leN,
      corrAllowedTier2E, afterCorrAllowedTier2E, inWindowTier2E, corrOKTier2E, orE, maxN, pGet,
      gsWinTier2E, gsBTier2E, gsStTier2E, gsEpochTier2E, gsIdxTier2E, gsTLTier2E, gsMaxAccTier2E,
      gsChallTblTier2E, gsChallCountTier2E, gsCompTblTier2E, gsUncompCountTier2E]
    using [size_epMgmtTier2E_three, stepKemFailSendTier2C_size_le, drSendAtomicC_size_le,
      hrc, hhw hℓ, hfind hℓ, kemOnDeliverPostTier2E_size_le, wk1Comp_size, hems, hd512]
  bound_solve

private theorem tier2_track_gRedBounded_ite {ι : Type} {T : OracleSpec.{0, 0} ι} (I : Iface ASig T)
    (hSamp : ReductionDsl.SampSizeHonest I.smp)
    (hio : ReductionDsl.IoHonest AOps I (e2eSessionCodec ℓ Pt)) (hu : I.uCost = 1) (inT : Ty ASig)
    (R : CostedReduction AOps I (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
      (e2eSessionCodec ℓ Pt) inT .unit .bool .bool)
    (wq : I.Tag → ℕ) (ws : I.smp.Samp → ℕ) (q qep qep' k Q : ℕ) (hqep : qep ≤ q + 10) (hle : qep ≤ qep')
    (hci : ℓ < 10 ^ 6 ∧ k < 16 → R.init.cost ≤ 75100)
    (hch : ℓ < 10 ^ 6 ∧ k < 16 → R.handle.cost ≤ 5165000 + 61 * ℓ + 2 * bits qep)
    (hcf : ℓ < 10 ^ 6 ∧ k < 16 → R.finish.cost ≤ 10)
    (hsz : ℓ < 10 ^ 6 ∧ k < 16 → R.size ≤ 7860000 + 9 * bits qep)
    (hqR : ℓ < 10 ^ 6 ∧ k < 16 → R.totalQueries wq ws q ≤ Q) :
    GRedBounded (if ℓ < 10 ^ 6 ∧ k < 16 then R else dummyBoolSessionRed I inT)
      wq ws q Q (spkTier2Budget q qep' ℓ) := by
  refine gRedBounded_of_bounds _ wq ws q Q (spkTier2Budget q qep' ℓ) ?_ ?_ ?_
    (atomicSessionOps_sizeHonest ℓ Pt C K Dh encPt encT decT lam)
    hSamp (ReductionDsl.atomicSig_ioCapSound ℓ Pt)
    (ReductionDsl.atomicSessionOps_noTbl ℓ Pt C K Dh encPt encT decT lam) hio
  · split_ifs with h
    · have hbm := bits_mono hle
      have h1 := hci h; have h2 := hch h; have h3 := hcf h
      have hbud := spk_totalCost_le_spkTier2Budget q qep' ℓ 75100 10 (5165000 + 61 * ℓ + 2 * bits qep')
        (by unfold maxForwardJumps; bound_solve) (by unfold maxForwardJumps; bound_solve)
      have hmul : q * max 1 (R.handle.cost + 16) ≤ q * (16 + (5165000 + 61 * ℓ + 2 * bits qep')) :=
        Nat.mul_le_mul_left q (by bound_solve)
      dsimp only [CostedReduction.totalCost]; rw [hu]; bound_solve
    · have hbud := spk_totalCost_le_spkTier2Budget q qep' ℓ 3 3 8
        (by unfold maxForwardJumps; bound_solve) (by unfold maxForwardJumps; bound_solve)
      dsimp only [dummyBoolSessionRed, CostedReduction.totalCost, Comp.cost, Expr.cost]
      rw [hu, show max 1 (1 + (1 + 1 + 1) + 1 + 1 + 1 + 1 + 16) = 24 by decide]; bound_solve
  · have hqepB : qep ≤ spkTier2Budget q qep' ℓ := by
      have hb := spk_totalCost_le_spkTier2Budget q qep' ℓ 10 0 0
        (by unfold maxForwardJumps; bound_solve) (by unfold maxForwardJumps; bound_solve)
      bound_solve
    have hbm := bits_mono hqepB
    have hrb : (7860000 : ℕ) ≤ reductionSizeBudget := by decide
    split_ifs with h
    · have := hsz h; bound_solve
    · exact (SessionProgCommon.dummyBoolSessionRed_size_le _ _).trans (Nat.le_add_right _ _)
  · split_ifs with h
    · exact hqR h
    · rw [dummyBoolSessionRed_totalQueries]; exact Nat.zero_le _

theorem spkHop2PrgProgHaltedTier2_gRedBounded_of_le (ℓ q qep k : ℕ) {qep' : ℕ}
    (hqep : qep ≤ q + 10) (hle : qep ≤ qep') :
    GRedBounded (spkHop2PrgProgHaltedTier2 (Pt := Pt) C K Dh encPt encT decT idA idB lam ℓ q qep k)
      Empty.elim (fun _ => 0) q 0 (spkTier2Budget q qep' ℓ) := by
  unfold spkHop2PrgProgHaltedTier2
  refine tier2_track_gRedBounded_ite C K Dh encPt encT decT lam (coinOnlyIface ℓ Pt)
    (atomicSamplers_sizeHonest ℓ Pt)
    (ReductionDsl.coinOnlyIface_session_ioHonest ℓ Pt C K Dh encPt encT decT lam) rfl _ _
    Empty.elim (fun _ => 0) q qep qep' k 0 hqep hle
    (fun _ => by
      dsimp only [spkHop2PrgProgHaltedTier2Real, hop2GameTier2TrackRed, prgCoinMode]
      exact (cost_hop2InitBodyTier2TrackC C K Dh encPt encT decT idA idB lam k).trans (by decide))
    (fun h => cost_hop2StepTier2TrackC C K Dh encPt encT decT lam h.1 h.2 PrgCM(ℓ) qep)
    (fun _ => by dsimp only [spkHop2PrgProgHaltedTier2Real, hop2GameTier2TrackRed, auxBadTier2,
      stAuxTier2, hst2Base, Comp.cost, Expr.cost, Expr.v0]; decide)
    (fun h => by
      have hi : (PrgCM(ℓ).embedCoin (InitBody2(ℓ) k)).size ≤ 6300 :=
        size_hop2InitBodyTier2TrackC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT idA idB lam k
      have hs := size_hop2StepTier2TrackC (ℓ := ℓ) C K Dh encPt encT decT lam h.1 h.2 PrgCM(ℓ) qep
      dsimp only [spkHop2PrgProgHaltedTier2Real, hop2GameTier2TrackRed, CostedReduction.size,
        auxBadTier2, stAuxTier2, hst2Base, Comp.size, Expr.size, Expr.v0]; bound_solve)
    (fun _ => by
      dsimp only [spkHop2PrgProgHaltedTier2Real, hop2GameTier2TrackRed, CostedReduction.totalQueries]
      simp only [queries_coinOnly_zero]; bound_solve)

theorem spkHop2PrfProgHaltedTier2_gRedBounded_of_le (ℓ q qep k : ℕ) {qep' : ℕ}
    (hqep : qep ≤ q + 10) (hle : qep ≤ qep') :
    GRedBounded (spkHop2PrfProgHaltedTier2 (Pt := Pt) C K Dh encPt encT decT idA idB lam ℓ q qep k)
      (fun _ => 1) (fun _ => 0) q q (spkTier2Budget q qep' ℓ) := by
  unfold spkHop2PrfProgHaltedTier2
  refine tier2_track_gRedBounded_ite C K Dh encPt encT decT lam (extractPtPrfIface ℓ Pt)
    (atomicSamplers_sizeHonest ℓ Pt)
    (ReductionDsl.extractPtPrfIface_session_ioHonest ℓ Pt C K Dh encPt encT decT lam) rfl _ _
    (fun _ => 1) (fun _ => 0) q qep qep' k q hqep hle
    (fun _ => by
      dsimp only [spkHop2PrfProgHaltedTier2Real]
      rdsl_ub [hop2InitPrfTier2TrackC]
        using [cost_compCoinToPrf, cost_hop2InitBodyTier2TrackC, draw256Coin_cost, wk1Comp_cost])
    (fun h => cost_hop2StepTier2TrackC C K Dh encPt encT decT lam h.1 h.2 PrfOM(ℓ) qep)
    (fun _ => by dsimp only [spkHop2PrfProgHaltedTier2Real, auxBadTier2, stAuxTier2, hst2Base,
      Comp.cost, Expr.cost, Expr.v0]; decide)
    (fun h => by
      have hi : (InitPrf2(ℓ) k).size ≤ 6320 := by
        rdsl_ub [hop2InitPrfTier2TrackC]
          using [size_compCoinToPrf, size_hop2InitBodyTier2TrackC, draw256Coin_size, wk1Comp_size]
      have hs := size_hop2StepTier2TrackC (ℓ := ℓ) C K Dh encPt encT decT lam h.1 h.2 PrfOM(ℓ) qep
      dsimp only [spkHop2PrfProgHaltedTier2Real, CostedReduction.size, auxBadTier2, stAuxTier2,
        hst2Base, Comp.size, Expr.size, Expr.v0]; bound_solve)
    (fun _ => by
      have hq := queries_hop2StepTier2TrackC (ℓ := ℓ) C K Dh encPt encT decT lam PrfOM(ℓ) qep k
      dsimp only [prfOracleMode] at hq
      have hqi : (InitPrf2(ℓ) k).queries (fun _ => 1) (fun _ => 0) = 0 := queries_compCoinToPrf_zero _ _
      dsimp only [spkHop2PrfProgHaltedTier2Real, CostedReduction.totalQueries, Comp.queries]
      rw [hqi, Nat.zero_add, Nat.add_zero]
      exact (Nat.mul_le_mul_left q hq).trans (by rw [Nat.mul_one]))

end Tier2HaltedStep

end Computational.Proofs.Game.PromotedCostedReds.HaltedSpkHop2Tier2Step
