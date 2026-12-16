/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.E2E.HaltedSpkDefs
public import Computational.Proofs.Game.PromotedCostedReds.KemFailTrackTier2 -- proof-setup: allow-public-import
public import Computational.Proofs.Game.PromotedCostedReds.HaltedSpkLeakTier2Defs
import Computational.Proofs.ReductionDsl.SessionIoFacts
import Computational.Proofs.Game.PromotedCostedReds.SessionProgCommon
import Computational.Proofs.Game.PromotedCostedReds.SpkTier2Bookkeeping
import Computational.Proofs.Game.PromotedCostedReds.SpkTier2BookkeepingProofs
import Computational.Proofs.Game.PromotedCostedReds.SpkTier2ArmsCommon
import Computational.Proofs.Game.PromotedCostedReds.SpkTier2Lift
import Computational.Proofs.SpecLemmas.Session.ACD19.Ratchet.CostedTables
import Computational.Proofs.ReductionDsl.SpkLeakRed
import Computational.Proofs.ReductionDsl.SpkHop2Red
import Computational.Proofs.E2E.ComposedPrefixHelpers
import Computational.Proofs.E2E.Dsl.SmReachInvParty
import Computational.Proofs.E2E.Dsl.SpqrSim
import Computational.Proofs.Game.PromotedCostedReds.AtomicOpsHonest

/-!
# Tier-2 Tracker-Halted `spkLeakRed` Witness

Assembles the table-backed `CostedReduction` `spkLeakRedHaltedTier2` and proves its `GRedBounded`
bounds and exact `.eval` agreement with `spkLeakRedTrackHalted`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Game.PromotedCostedReds.HaltedSpkLeakTier2

open OracleSpec OracleComp
open _root_.ReductionDsl (Ty Env Iface Expr Comp CostedReduction bits bits_mono
  reductionSizeBudget atomicSig atomicSessionOps atomicSamplers extractPtPrfIface
  e2eSessionCodec BV256 BV512 GhostStT PlainT B smQT smRT recvResultT recvResultEnc
  bind_congr_of_mem_support' smQenc)
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun)
open CryptoGames.MACScheme (prfSpec)
open CryptoGames.SM (Pos posTy posEnc orE boolEq otherE pGet RecvResult GameState corrR
  MakesAtMostQueries partyEnc orE_eval boolEq_eval)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey GhostState)
open CryptoVerification.LibsignalSpqrV1 (MlKem spqrV1SessionUniformCoins)
open CryptoVerification.LibsignalSession (ratchetCostBudget GRedBounded)
open CryptoVerification.E2E (Bytes SpkLeakRedProg spkTier2Budget paramsIdsWithSpqr
  sessionSchemeFixedSpk sessionSchemeU configRefuseEarlyBobCorr liftSpkGameM initAOracle
  deliverSpk injectSpk spkOracleImpl oracleImplR_preserves_b)
open CryptoVerification.E2E.Costed (e2eSig e2eOps spkOracleImpl_b)
open Computational.Proofs.SpecLemmas.Session.KemFailTrackBridge
  (KemFailTrackState KemFailSessionTrack initKemFailTrack
   transmitRTrackHalted challRTrackHalted)
open Computational.Proofs.E2E.HaltedSpkDefs
  (SpkTrackHaltedM liftSpkNoTrackM deliverSpkTrackHalted spkOracleImplTrackHalted
   spkLeakRedTrackHalted transmitRTrackHalted_support challRTrackHalted_support)
open Computational.Proofs.E2E.Dsl.SmReachInvParty (PartyReachInv)
open Computational.Proofs.E2E.Dsl.SpqrSim (spqrDslHooks)
open Computational.Proofs.E2E.Dsl.DrSessionSimSend (drSendC drSendC_eval)
open Computational.Proofs.Game.PromotedCostedReds.AtomicOpsHonest (atomicSamplers_sizeHonest)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge
  (zeroPqxdhPrims atomicDraw256 atomicDraw256_eval liftEnv coinE2EIface liftCompCoins_eval
   wk1Comp_eval drRecvAtomicOutT)
open Computational.Proofs.Game.PromotedCostedReds.SessionProgCommon
  (comp_eval_ret comp_eval_bind comp_eval_bind_ret comp_eval_caseSum
   isQueryBoundP_of_makesAtMostQueries session_cost_le_ratchetCostBudget
   dummyBoolSessionRed dummyBoolSessionRed_totalQueries dummyBoolSessionRed_totalCost_le
   dummyBoolSessionRed_size_le)
open Computational.Proofs.Game.PromotedCostedReds.SpkTier2Keys (spkMaxWireLen)
open Computational.Proofs.Game.PromotedCostedReds.SpkTier2BookkeepingPure (Tier2Gs Tier2GsRel)
open Computational.Proofs.Game.PromotedCostedReds.SpkTier2BookkeepingBase
  (tier2RecvAccE eval_tier2RecvAccE eval_tier2SmRRecvE tier2RecTy tier2RecEnc tier2RecPos
   tier2RecMk eval_tier2RecPos e2eSessionCodec_rdec_tier2SmRenc tier2GsTy tier2GsEnc
   gsStTier2E gsEpochTier2E gsIdxTier2E eval_safeChTier2E eval_epMgmtTier2E gsChallTier2E
   eval_gsChallTier2E)
open Computational.Proofs.Game.PromotedCostedReds.SpkTier2Bookkeeping (eval_acceptCiphertextTier2E)
open Computational.Proofs.Game.PromotedCostedReds.SpkTier2BookkeepingProofs
  (tier2GsRel_accept_preserves)
open Computational.Proofs.Game.PromotedCostedReds.SpkTier2Lift
  (OracleCompRel eval_eq_simulateQ_of_rel)
open Computational.Proofs.Game.PromotedCostedReds.SpkTier2ArmsCommon
  (kemBridgeToSim kemBridgeToSim_init kemBridgeToSim_stepDeliver deliverPostTrack
   extractPtPrfIface_liftP partyToBool_eq_partyEnc partyReachInv_accept
   eval_pGet_gsStTier2E eval_gsBTier2E eval_gsWinTier2E tier2SendGuard_eval
   tier2RecordAndHw_eval samIfNec512Tier2C_eval tier2RecvSpk_eval tier2_gRedBounded_ite
   tier2CrArmHalted_rel Tier2TrackPost transmitRTrackHalted_run_liftM challRTrackHalted_run_liftM
   tier2SendPostEpTrack_rel tier2SendOuterTrack_rel tier2SafeChTrackGate_rel
   tier2InjectSpkArm_rel tier2DeliverSpkArm_rel tier2SpkInitCore_rel)
open Computational.Proofs.Game.PromotedCostedReds.KemFailTrackTier2
  (kemTrackTier2T honestWiresTier2T kemSessionTrackTier2T kemTrackTier2Enc honestWiresTier2Enc
   kemSessionTrackTier2Enc KemTrackTier2Inv kemTrackTier2Inv_initSim
   kemTrackTier2Inv_stepDeliverSim initKemFailSessionTrackTier2E_eval
   stepKemFailSendTier2C_eval findRevHonestWireIdxTier2E findRevHonestWireIdxTier2E_eval
   kemOnDeliverPostTier2E_eval)
open Computational.Proofs.Game.PromotedCostedReds.HaltedSpkLeakTier2Defs
  (spkHaltedTier2StTy drSendCoinsTier2C spkInitHaltedTier2C spkInitHaltedTier2C_queries
   spkInitHaltedTier2C_cost spkInitHaltedTier2C_size spkTrArmHaltedTier2C spkChArmHaltedTier2C
   spkDlArmHaltedTier2C spkStepHaltedTier2C spkStepHaltedTier2C_queries spkStepHaltedTier2C_cost
   spkStepHaltedTier2C_size spkFinishTier2C spkFinishTier2C_cost spkFinishTier2C_size)

section HaltedTier2

set_option linter.unusedSectionVars false

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
  (lam : Pt) (idA idB : IdentityKey)

local notation "ASig" => atomicSig ℓ Pt
local notation "AOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "ESig" => e2eSig ℓ
local notation "EOps" => e2eOps ℓ zeroPqxdhPrims C K decT encT
local notation "PrfI" => extractPtPrfIface ℓ Pt
local notation "Pspqr" => paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) idA idB

private def spkLeakRedHaltedRealTier2 (ℓ qep : ℕ) :
    SpkLeakRedProg Pt ℓ C K Dh encPt encT decT lam :=
  ⟨spkHaltedTier2StTy ℓ Pt,
   spkInitHaltedTier2C (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam idA idB,
   spkStepHaltedTier2C (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam qep,
   spkFinishTier2C (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam⟩

/-- Sub-quadratic Tier-2 `CostedReduction` witness for `spkLeakRedTrackHalted`. -/
def spkLeakRedHaltedTier2 (ℓ _q qep : ℕ) : SpkLeakRedProg Pt ℓ C K Dh encPt encT decT lam :=
  if ℓ < 10 ^ 6 then spkLeakRedHaltedRealTier2 (Pt := Pt) C K Dh encPt encT decT lam idA idB ℓ qep
  else dummyBoolSessionRed (extractPtPrfIface ℓ Pt) BV256

theorem spkLeakRedHaltedTier2_totalQueries_le (ℓ q qep : ℕ) :
    (spkLeakRedHaltedTier2 (Pt := Pt) C K Dh encPt encT decT lam idA idB ℓ q qep).totalQueries
      (fun _ => 1) (fun _ => 0) q ≤ q + 1 := by
  unfold spkLeakRedHaltedTier2; split_ifs with hℓ
  · simp only [spkLeakRedHaltedRealTier2, spkFinishTier2C, CostedReduction.totalQueries,
      spkInitHaltedTier2C_queries, spkStepHaltedTier2C_queries, Comp.queries]; omega
  · rw [dummyBoolSessionRed_totalQueries]; omega

theorem spkLeakRedHaltedTier2_totalCost_le_ratchet (ℓ q qep : ℕ) {qep' : ℕ} (hqep : qep ≤ qep') :
    (spkLeakRedHaltedTier2 (Pt := Pt) C K Dh encPt encT decT lam idA idB ℓ q qep).totalCost q ≤
      ratchetCostBudget q qep' := by
  unfold spkLeakRedHaltedTier2; split_ifs with hℓ
  · have hi := spkInitHaltedTier2C_cost (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam idA idB
    have hs := spkStepHaltedTier2C_cost (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam hℓ qep
    have hfin := spkFinishTier2C_cost (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam
    have hbm := bits_mono hqep
    have htot : (spkLeakRedHaltedRealTier2 (Pt := Pt) C K Dh encPt encT decT lam idA idB ℓ qep).totalCost q ≤
        75000 + q * (70000000 + 0 * q + 2 * bits qep') + 30 := by
      dsimp only [spkLeakRedHaltedRealTier2, CostedReduction.totalCost]
      have hmul : q * max 1 ((spkStepHaltedTier2C (ℓ := ℓ) C K Dh encPt encT decT lam qep).cost + 16) ≤
          q * (70000000 + 0 * q + 2 * bits qep') := Nat.mul_le_mul_left q (by omega)
      omega
    exact htot.trans (session_cost_le_ratchetCostBudget q qep' 75000 30 70000000 0 2
      (by omega) (by omega) (by omega) (by omega) (by omega))
  · exact dummyBoolSessionRed_totalCost_le _ rfl _ q qep'

theorem spkLeakRedHaltedTier2_size_le_of_clamp (ℓ q qep : ℕ) {qep' : ℕ}
    (hqep_B : qep + 1 ≤ ratchetCostBudget q qep') :
    (spkLeakRedHaltedTier2 (Pt := Pt) C K Dh encPt encT decT lam idA idB ℓ q qep).size ≤
      reductionSizeBudget + 2 ^ 12 * bits (ratchetCostBudget q qep') := by
  unfold spkLeakRedHaltedTier2; split_ifs with hℓ
  · have hi := spkInitHaltedTier2C_size (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam idA idB
    have hs := spkStepHaltedTier2C_size (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam hℓ qep
    have hfin := spkFinishTier2C_size (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam
    have hbm : bits qep ≤ bits (ratchetCostBudget q qep') := bits_mono (by omega)
    have hrb : (4000000 : ℕ) ≤ reductionSizeBudget := by decide
    dsimp only [spkLeakRedHaltedRealTier2, CostedReduction.size]; omega
  · exact (dummyBoolSessionRed_size_le _ _).trans (Nat.le_add_right _ _)

theorem spkLeakRedHaltedTier2_gRedBounded_of_le (ℓ q qep : ℕ) {qep' : ℕ}
    (hqep : qep ≤ q + 10) (hle : qep ≤ qep') :
    GRedBounded (spkLeakRedHaltedTier2 (Pt := Pt) C K Dh encPt encT decT lam idA idB ℓ q qep)
      (fun _ => 1) (fun _ => 0) q (q + 1) (spkTier2Budget q qep' ℓ) := by
  unfold spkLeakRedHaltedTier2
  exact tier2_gRedBounded_ite C K Dh encPt encT decT lam (extractPtPrfIface ℓ Pt)
    (atomicSamplers_sizeHonest ℓ Pt)
    (ReductionDsl.extractPtPrfIface_session_ioHonest ℓ Pt C K Dh encPt encT decT lam) rfl
    (ℓ < 10 ^ 6) (spkLeakRedHaltedRealTier2 (Pt := Pt) C K Dh encPt encT decT lam idA idB ℓ qep)
    (fun _ => 1) (fun _ => 0) q qep qep' (q + 1) hqep 75000 30 5160000 61 4000000
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (fun hℓ => by
      have hi := spkInitHaltedTier2C_cost (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam idA idB
      have hs := spkStepHaltedTier2C_cost (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam hℓ qep
      have hfin := spkFinishTier2C_cost (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam
      have hbm := bits_mono hle
      dsimp only [spkLeakRedHaltedRealTier2, CostedReduction.totalCost]
      have hmul : q * max 1 ((spkStepHaltedTier2C (ℓ := ℓ) C K Dh encPt encT decT lam qep).cost + 16) ≤
          q * (16 + (5160000 + 61 * ℓ + 2 * bits qep')) := Nat.mul_le_mul_left q (by omega)
      omega)
    (fun hℓ => by
      have hi := spkInitHaltedTier2C_size (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam idA idB
      have hs := spkStepHaltedTier2C_size (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam hℓ qep
      have hfin := spkFinishTier2C_size (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam
      dsimp only [spkLeakRedHaltedRealTier2, CostedReduction.size]; omega)
    (fun _ => by
      simp only [spkLeakRedHaltedRealTier2, spkFinishTier2C, CostedReduction.totalQueries,
        spkInitHaltedTier2C_queries, spkStepHaltedTier2C_queries, Comp.queries]; omega)

theorem spkLeakRedHaltedTier2_gRedBounded (ℓ q qep : ℕ) (hqep : qep ≤ q + 10) :
    GRedBounded (spkLeakRedHaltedTier2 (Pt := Pt) C K Dh encPt encT decT lam idA idB ℓ q qep)
      (fun _ => 1) (fun _ => 0) q (q + 1) (spkTier2Budget q qep ℓ) :=
  spkLeakRedHaltedTier2_gRedBounded_of_le C K Dh encPt encT decT lam idA idB ℓ q qep hqep
    (Nat.le_refl qep)

/-! ## Relational simulation -/

private def spkStepTrackRef (qep : ℕ) (s : BitVec 256)
    (sq : (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Domain)
    (st : GameState (GhostState Bytes) (Plain ℓ) Bytes)
    (trk : KemFailSessionTrack C.F Bytes) :
    OracleComp (unifSpec + prfSpec Pt (BitVec 256))
      (((CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Range sq ×
        GameState (GhostState Bytes) (Plain ℓ) Bytes) ×
       KemFailSessionTrack C.F Bytes) :=
  let cfg : CryptoGames.SM.ConfigR (GhostState Bytes) (Plain ℓ) Bytes :=
    configRefuseEarlyBobCorr (Pt := Pt) decT encT
  match sq with
  | .inl (.inl (.inl (.inl x))) =>
    liftM (((transmitRTrackHalted (Pspqr).C.F K (sessionSchemeU Pspqr ℓ) 3 qep cfg x).run st).run trk)
  | .inl (.inl (.inl (.inr x))) =>
    liftM (((challRTrackHalted (Pspqr).C.F K (sessionSchemeU Pspqr ℓ) 3 qep cfg x).run st).run trk)
  | .inl (.inl (.inr x)) =>
    (fun rs => (rs, deliverPostTrack C.F K trk x rs.1)) <$>
      (deliverSpk Pspqr ℓ Dh encT decT s x).run st
  | .inl (.inr x) =>
    (fun rs => (rs, trk)) <$> (injectSpk Pspqr ℓ Dh encT decT qep s x).run st
  | .inr x =>
    (fun rs => (rs, trk)) <$> (liftSpkGameM (corrR cfg x)).run st

private def spkInitHaltedImpl (s : BitVec 256) :
    OracleComp (unifSpec + prfSpec Pt (BitVec 256))
      (Unit × (GameState (GhostState Bytes) (Plain ℓ) Bytes × KemFailSessionTrack C.F Bytes)) := do
  let b ← (liftM ($ᵗ Bool : ProbComp Bool) : OracleComp (unifSpec + prfSpec Pt (BitVec 256)) Bool)
  let ck0 ← (liftM ($ᵗ (BitVec 256) : ProbComp (BitVec 256)) :
    OracleComp (unifSpec + prfSpec Pt (BitVec 256)) (BitVec 256))
  let rest ← (liftM ($ᵗ (BitVec 256 × BitVec 256) : ProbComp (BitVec 256 × BitVec 256)) :
    OracleComp (unifSpec + prfSpec Pt (BitVec 256)) (BitVec 256 × BitVec 256))
  let stA ← initAOracle (Pt := Pt) Pspqr Dh ck0 s rest.1 rest.2
  let stB := (Pspqr).initB ⟨0, ck0, s, rest.1, rest.2⟩
  return ((), ({ st := fun Q => match Q with | .A => stA | .B => stB, b := b },
    (initKemFailTrack C.F rest.2, [])))

private structure SpkHaltedTier2SimRel (s : BitVec 256) (_m : ℕ)
    (st₁ : (spkHaltedTier2StTy ℓ Pt).denote)
    (gst : GameState (GhostState Bytes) (Plain ℓ) Bytes × KemFailSessionTrack C.F Bytes) : Prop where
  exists_gs : ∃ d : Tier2Gs ℓ, st₁.1 = (s, tier2GsEnc Pt d) ∧ Tier2GsRel ℓ gst.1 d
  party_inv : ∀ Q : Party, PartyReachInv C K (gst.1.st Q)
  trk_enc : st₁.2 = kemSessionTrackTier2Enc ℓ (kemBridgeToSim gst.2.1, gst.2.2)
  kem_inv : KemTrackTier2Inv C.F K (kemBridgeToSim gst.2.1)
  hw_len : ∀ wp ∈ gst.2.2, wp.1.length ≤ spkMaxWireLen ℓ

private theorem drSendCoinsTier2C_eval {Γ : List (Ty ASig)}
    (inpE : Expr AOps Γ (.prod GhostStT (.prod PlainT BV512))) (ρ : Env Γ)
    (st_q : GhostState Bytes) (mSend : Plain ℓ) (rCoins : BitVec 512)
    (hinp : inpE.eval ρ = (st_q, (mSend, rCoins))) (hg : PartyReachInv C K st_q) :
    (drSendCoinsTier2C C K Dh encPt encT decT lam inpE).eval ρ =
      pure ((sessionSchemeU Pspqr ℓ).send st_q mSend rCoins) := by
  rw [drSendCoinsTier2C, comp_eval_bind_ret, hinp, wk1Comp_eval]
  let tDr : Ty ESig := .prod CryptoVerification.E2E.Costed.GhostStT
    (.prod CryptoVerification.E2E.Costed.PlainT CryptoVerification.E2E.Costed.BV512)
  let hooks := spqrDslHooks ℓ zeroPqxdhPrims C K decT encT
  have hl := liftCompCoins_eval (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) (I' := PrfI) rfl
    (drSendC hooks (coinE2EIface (ℓ := ℓ) PrfI) (.v0 : Expr EOps [tDr] _))
    (.cons (t := tDr) (st_q, (mSend, rCoins)) .nil)
  have hsend := drSendC_eval hooks (coinE2EIface (ℓ := ℓ) PrfI) (.v0 : Expr EOps [tDr] _)
    (.cons (t := tDr) (st_q, (mSend, rCoins)) .nil) idA idB 0 hg
  change _ = pure ((sessionSchemeFixedSpk Pspqr ℓ 0).send st_q mSend rCoins)
  rw [show Env.cons (t := .prod GhostStT (.prod PlainT BV512)) (st_q, (mSend, rCoins)) .nil =
      liftEnv (Pt := Pt) (.cons (t := tDr) (st_q, (mSend, rCoins)) .nil) from rfl,
    hl, hsend, map_pure]; rfl

private theorem spkInitHaltedTier2C_rel (qAdv : ℕ) (s : BitVec 256) :
    OracleCompRel
      (fun r₁ r₂ => r₁.1 = r₂.1 ∧ SpkHaltedTier2SimRel (ℓ := ℓ) (Pt := Pt) C K s qAdv r₁.2 r₂.2)
      ((spkInitHaltedTier2C (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam idA idB).eval
        (.cons s .nil))
      (spkInitHaltedImpl (ℓ := ℓ) (Pt := Pt) C K Dh idA idB s) :=
  tier2SpkInitCore_rel C K Dh encPt encT decT idA idB lam
    (SpkHaltedTier2SimRel (ℓ := ℓ) (Pt := Pt) C K s qAdv) _
    (fun b _ _ pqr stA stB =>
      ({ st := fun Q => match Q with | .A => stA | .B => stB, b := b },
       (initKemFailTrack C.F pqr, []))) s
    fun b ck0 alice pqr prk hgsT2 hrel hinv =>
      ⟨⟨Tier2Gs.init (SpkTier2ArmsCommon.spkInitStA C K idA idB ck0 s alice pqr prk)
          ((Pspqr).initB ⟨0, ck0, s, alice, pqr⟩) b,
        Prod.ext rfl hgsT2, hrel⟩, hinv,
        initKemFailSessionTrackTier2E_eval (.v1 : Expr AOps _ BV256) _ pqr rfl,
        by rw [kemBridgeToSim_init]; exact kemTrackTier2Inv_initSim C.F K pqr, by simp⟩

private theorem simRel_of_trackPost {s : BitVec 256} {m : ℕ}
    {st₁ : (spkHaltedTier2StTy ℓ Pt).denote}
    {gs' : GameState (GhostState Bytes) (Plain ℓ) Bytes}
    {trw' : KemFailSessionTrack C.F Bytes}
    (hp : Tier2TrackPost C K st₁.1.2 st₁.2 gs' trw') (hs : st₁.1.1 = s) :
    SpkHaltedTier2SimRel C K s m st₁ (gs', trw') := by
  rcases hp with ⟨⟨d', hd', hrel'⟩, hinv', htr', hkem', hhw', hlen'⟩
  exact ⟨⟨d', Prod.ext hs hd', hrel'⟩, hinv', Prod.ext htr' hhw', hkem', hlen'⟩

private theorem spkDlArmHaltedTier2C_rel (hℓ : ℓ < 10 ^ 6) (qep : ℕ) (s : BitVec 256) (m : ℕ)
    (Q : Party) (c : Bytes) (st₁ : (spkHaltedTier2StTy ℓ Pt).denote)
    (gs : GameState (GhostState Bytes) (Plain ℓ) Bytes)
    (tr : KemFailTrackState C.F) (hw : List (Bytes × Party))
    (hs : SpkHaltedTier2SimRel C K s (m + 1) st₁ (gs, (tr, hw))) :
    OracleCompRel
      (fun r₁ r₂ =>
        (e2eSessionCodec ℓ Pt).rdec (.inl (.inl (.inr (Q, c)))) r₁.1 = r₂.1.1 ∧
        SpkHaltedTier2SimRel C K s m r₁.2 (r₂.1.2, r₂.2))
      ((spkDlArmHaltedTier2C C K Dh encPt encT decT lam).eval
        (.cons (S := ASig) (st₁, (partyEnc Q, c)) .nil))
      (spkStepTrackRef C K Dh encT decT idA idB qep s (.inl (.inl (.inr (Q, c)))) gs (tr, hw)) := by
  rcases hs with ⟨⟨d, hst1, hrel⟩, hinv, htrk1, hkem, hhw⟩
  rcases st₁ with ⟨st₁_gs, st₁_trk⟩; dsimp only at hst1 htrk1; subst hst1 htrk1
  let sq : (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Domain :=
    .inl (.inl (.inr (Q, c)))
  let st₁Val : (spkHaltedTier2StTy ℓ Pt).denote :=
    ((s, tier2GsEnc Pt d), kemSessionTrackTier2Enc ℓ (kemBridgeToSim tr, hw))
  have hpres : SpkHaltedTier2SimRel C K s m st₁Val (gs, (tr, hw)) :=
    ⟨⟨d, rfl, hrel⟩, hinv, rfl, hkem, hhw⟩
  exact tier2DeliverSpkArm_rel C K Dh encPt encT decT idA idB lam hℓ
    (stT := spkHaltedTier2StTy ℓ Pt)
    (t0 := .prod (spkHaltedTier2StTy ℓ Pt) (.prod .bool (B 32)))
    (fun st gs' trk' => SpkHaltedTier2SimRel C K s m st (gs', trk'))
    (deliverPostTrack C.F K (tr, hw) (Q, c))
    (.snd (.fst (.fst .v0))) (.fst (.snd .v0)) (.snd (.snd .v0)) (.fst .v0) (.fst .v3)
    (atomicDraw256 (I := PrfI) rfl) _ _ (st₁Val, (partyEnc Q, c)) s Q c d gs hrel rfl rfl rfl
    hpres (fun _ _ => hpres)
    (fun _ => by rw [atomicDraw256_eval, extractPtPrfIface_liftP])
    (fun r rc => tier2RecvSpk_eval C K Dh encPt encT decT idA idB lam _ _ _ _ _ s (gs.st Q) c rc
      rfl (by rw [eval_pGet_gsStTier2E _ _ _ d Q rfl rfl, hrel.h_st]) rfl rfl (hinv Q))
    (fun r rc st' t' i' m' hst' => by
      let ρ₄ : Env (S := ASig) [.prod GhostStT (.prod .nat (.prod .nat PlainT)),
          drRecvAtomicOutT ℓ Pt, BV256, tier2RecTy ℓ Pt,
          .prod (spkHaltedTier2StTy ℓ Pt) (.prod .bool (B 32))] :=
        .cons (st', (t', (i', m'))) (.cons (some (st', (t', (i', m'))))
          (.cons rc (.cons (tier2RecEnc r) (.cons (st₁Val, (partyEnc Q, c)) .nil))))
      have hrpos : (tier2RecPos .v3 : Expr AOps _ posTy).eval ρ₄ = posEnc r.pos :=
        eval_tier2RecPos _ ρ₄ r rfl
      have hch : (gsChallTier2E (.snd (.fst (.fst .v4))) (tier2RecPos .v3) : Expr AOps _ .bool).eval ρ₄ =
          gs.chall.contains r.pos := by
        rw [eval_gsChallTier2E _ _ ρ₄ d r.pos rfl hrpos, hrel.challContains_eq r.pos]
      let mOpt : Option (Plain ℓ) := if gs.chall.contains r.pos then none else some m'
      have hmOut : (Expr.ite (gsChallTier2E (.snd (.fst (.fst .v4))) (tier2RecPos .v3)) .none
          (.some (.snd (.snd (.snd .v0)))) : Expr AOps _ (.opt PlainT)).eval ρ₄ = mOpt := by
        change (if (gsChallTier2E _ _).eval ρ₄ then none else some m') = _; rw [hch]
      have hacc := eval_acceptCiphertextTier2E (O := AOps)
        (.snd (.fst (.fst .v4))) (.fst (.snd .v4)) (.fst .v0) (tier2RecPos .v3) ρ₄ d Q r.pos
        rfl rfl hrpos
      let j? := hw.reverse.findIdx? (fun wp => wp.1 == c && wp.2 == Q.other)
      have hj := findRevHonestWireIdxTier2E_eval (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) hℓ
        (.snd (.snd (.fst .v4))) (.fst (.snd .v4)) (.snd (.snd .v4))
        ρ₄ hw Q c rfl (partyToBool_eq_partyEnc Q).symm rfl hhw
      let rrVal : RecvResult (Plain ℓ) := .accepted t' i' mOpt
      have hrrOpt : (Expr.some (tier2RecvAccE (.fst (.snd .v0)) (.fst (.snd (.snd .v0)))
          (.ite (gsChallTier2E (.snd (.fst (.fst .v4))) (tier2RecPos .v3)) .none
            (.some (.snd (.snd (.snd .v0)))))) :
          Expr AOps _ (.opt (recvResultT (ℓ := ℓ) (Pt := Pt)))).eval ρ₄ =
          (some rrVal).map recvResultEnc := by
        change some ((tier2RecvAccE _ _ _).eval ρ₄) = _; rw [eval_tier2RecvAccE, hmOut]; rfl
      have hpost := kemOnDeliverPostTier2E_eval (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) (.fst (.snd .v4))
        (findRevHonestWireIdxTier2E (.snd (.snd (.fst .v4))) (.fst (.snd .v4)) (.snd (.snd .v4)))
        _ (.fst (.snd (.fst .v4))) ρ₄ Q j? (some rrVal) (kemBridgeToSim tr)
        (partyToBool_eq_partyEnc Q).symm hj hrrOpt rfl hkem
      refine ⟨?_, ⟨d.accept Q st' r.pos, by change (s, _) = _; rw [hacc]; rfl,
          tier2GsRel_accept_preserves hrel Q st' r.pos⟩,
        partyReachInv_accept C K hinv Q hst' r.pos, ?_, ?_, ?_⟩
      · rw [CryptoGames.SM.pair_eval, eval_tier2SmRRecvE]; dsimp only [Expr.eval]
        rw [eval_tier2RecvAccE, hmOut]
        exact e2eSessionCodec_rdec_tier2SmRenc (Pt := Pt) sq (some rrVal)
      · change ((_ : Expr AOps _ _).eval ρ₄, honestWiresTier2Enc ℓ hw) = _
        rw [hpost]; dsimp only [deliverPostTrack, rrVal, j?]
        cases hw.reverse.findIdx? (fun wp => wp.1 == c && wp.2 == Q.other) with
        | none => rfl
        | some j => simp only [kemSessionTrackTier2Enc, kemBridgeToSim_stepDeliver]
      · dsimp only [deliverPostTrack]
        cases hw.reverse.findIdx? (fun wp => wp.1 == c && wp.2 == Q.other) with
        | none => exact hkem
        | some j =>
          rw [kemBridgeToSim_stepDeliver]; exact kemTrackTier2Inv_stepDeliverSim C.F K _ Q j hkem
      · dsimp only [deliverPostTrack]
        cases hw.reverse.findIdx? (fun wp => wp.1 == c && wp.2 == Q.other) <;> exact hhw)

@[expose] def uncurryStateT {S₁ S₂ : Type} {M : Type → Type} [Monad M] {α : Type}
    (m : StateT S₁ (StateT S₂ M) α) : StateT (S₁ × S₂) M α :=
  StateT.mk fun st => (fun z => (z.1.1, (z.1.2, z.2))) <$> ((m.run st.1).run st.2)

theorem simulateQ_uncurryStateT_run {ι₁ ι₂ : Type}
    {spec₁ : OracleSpec.{0, 0} ι₁} {spec₂ : OracleSpec.{0, 0} ι₂} {S₁ S₂ α : Type}
    (impl : QueryImpl spec₁ (StateT S₁ (StateT S₂ (OracleComp spec₂))))
    (oa : OracleComp spec₁ α) (s₁ : S₁) (s₂ : S₂) :
    (simulateQ (fun qy => uncurryStateT (impl qy)) oa).run (s₁, s₂) =
      (fun z => (z.1.1, (z.1.2, z.2))) <$> (((simulateQ impl oa).run s₁).run s₂) :=
  SpkTier2ArmsCommon.simulateQ_uncurryStateT_run impl oa s₁ s₂

private theorem spkOracleImplTrackHalted_run_inr (qep : ℕ) (s : BitVec 256)
    (sq : (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Domain)
    (st : GameState (GhostState Bytes) (Plain ℓ) Bytes)
    (trk : KemFailSessionTrack C.F Bytes) :
    (((spkOracleImplTrackHalted Pspqr K ℓ Dh encT decT qep s (.inr sq)).run st).run trk) =
      spkStepTrackRef C K Dh encT decT idA idB qep s sq st trk := by
  rcases trk with ⟨tk, hw⟩
  change (((spkOracleImplTrackHalted Pspqr K ℓ Dh encT decT qep s (.inr sq)).run st).run
    ((tk, hw) : KemFailSessionTrack (Pspqr).C.F Bytes)) = _
  rcases sq with (((x | x) | ⟨Q, w⟩) | x) | x
  · rfl
  · rfl
  · unfold spkOracleImplTrackHalted deliverSpkTrackHalted liftSpkNoTrackM
      spkStepTrackRef deliverPostTrack
    simp only [StateT.run_bind, StateT.run_mk, StateT.run_lift, StateT.run_get,
      map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
    refine bind_congr fun ⟨res, st'⟩ => ?_
    rcases res with _ | (_ | ⟨_, _, _⟩)
    · simp; rfl
    · simp; rfl
    · cases hw.reverse.findIdx? (fun wp => wp.1 == w && wp.2 == Q.other) <;> (simp; rfl)
  · unfold spkOracleImplTrackHalted liftSpkNoTrackM spkStepTrackRef; simp; rfl
  · unfold spkOracleImplTrackHalted liftSpkNoTrackM spkStepTrackRef; simp; rfl

theorem spkOracleImplTrackHalted_preserves_b (qep : ℕ) (s : BitVec 256)
    (qy : (unifSpec + CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Domain)
    (st : GameState (GhostState Bytes) (Plain ℓ) Bytes)
    (trk : KemFailSessionTrack C.F Bytes)
    {z : ((unifSpec + CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Range qy ×
      GameState (GhostState Bytes) (Plain ℓ) Bytes) × KemFailSessionTrack C.F Bytes}
    (hz : z ∈ support (((spkOracleImplTrackHalted Pspqr K ℓ Dh encT decT qep s qy).run st).run trk)) :
    z.1.2.b = st.b := by
  rcases qy with n | sq
  · change z ∈ support (((liftM
        (OracleSpec.query (spec := unifSpec + prfSpec Pt (BitVec 256)) (.inl n)) :
        OracleComp (unifSpec + prfSpec Pt (BitVec 256)) (Fin (n + 1))) >>=
        fun a => pure (a, trk)) >>= fun p => pure ((p.1, st), p.2)) at hz
    simp only [bind_assoc, pure_bind, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
    rcases hz with ⟨_, -, rfl⟩; rfl
  · rw [spkOracleImplTrackHalted_run_inr C K Dh encT decT idA idB qep s sq st trk] at hz
    rcases sq with (((x | x) | ⟨party, c⟩) | ⟨party, c⟩) | party
    · change z ∈ support (liftM (((transmitRTrackHalted C.F K (sessionSchemeU Pspqr ℓ) 3 qep
        (configRefuseEarlyBobCorr decT encT) x).run st).run trk) :
        OracleComp (unifSpec + prfSpec Pt (BitVec 256)) _) at hz
      rw [← liftComp_eq_liftM, support_liftComp] at hz
      rcases transmitRTrackHalted_support C.F K (sessionSchemeU Pspqr ℓ) 3 qep
          (configRefuseEarlyBobCorr decT encT) x st trk hz with hz0 | hz1
      · exact congrArg (fun p => p.2.b) hz0
      · exact oracleImplR_preserves_b (sessionSchemeU Pspqr ℓ) 3 qep
          (configRefuseEarlyBobCorr decT encT) (.inl (.inl (.inl (.inl x)))) st hz1
    · change z ∈ support (liftM (((challRTrackHalted C.F K (sessionSchemeU Pspqr ℓ) 3 qep
        (configRefuseEarlyBobCorr decT encT) x).run st).run trk) :
        OracleComp (unifSpec + prfSpec Pt (BitVec 256)) _) at hz
      rw [← liftComp_eq_liftM, support_liftComp] at hz
      rcases challRTrackHalted_support C.F K (sessionSchemeU Pspqr ℓ) 3 qep
          (configRefuseEarlyBobCorr decT encT) x st trk hz with hz0 | hz1
      · exact congrArg (fun p => p.2.b) hz0
      · exact oracleImplR_preserves_b (sessionSchemeU Pspqr ℓ) 3 qep
          (configRefuseEarlyBobCorr decT encT) (.inl (.inl (.inl (.inr x)))) st hz1
    · dsimp only [spkStepTrackRef] at hz
      rcases OracleComp.mem_support_map_peel _ _ hz with ⟨out, hout, rfl⟩
      exact spkOracleImpl_b Pspqr ℓ Dh encT decT s qep (.inr (.inl (.inl (.inr (party, c))))) st out hout
    · dsimp only [spkStepTrackRef] at hz
      rcases OracleComp.mem_support_map_peel _ _ hz with ⟨out, hout, rfl⟩
      exact spkOracleImpl_b Pspqr ℓ Dh encT decT s qep (.inr (.inl (.inr (party, c)))) st out hout
    · dsimp only [spkStepTrackRef] at hz
      rcases OracleComp.mem_support_map_peel _ _ hz with ⟨out, hout, rfl⟩
      exact spkOracleImpl_b Pspqr ℓ Dh encT decT s qep (.inr (.inr party)) st out hout

private theorem spkTrArmHaltedTier2C_rel (qep : ℕ) (s : BitVec 256) (m : ℕ)
    (Q : Party) (msg : Plain ℓ) (optR : Option (BitVec 512))
    (st₁ : (spkHaltedTier2StTy ℓ Pt).denote)
    (gs : GameState (GhostState Bytes) (Plain ℓ) Bytes)
    (tr : KemFailTrackState C.F) (hw : List (Bytes × Party))
    (hs : SpkHaltedTier2SimRel (ℓ := ℓ) (Pt := Pt) C K s (m + 1) st₁ (gs, (tr, hw))) :
    OracleCompRel
      (fun r₁ r₂ =>
        (e2eSessionCodec ℓ Pt).rdec (.inl (.inl (.inl (.inl (Q, msg, optR))))) r₁.1 = r₂.1.1 ∧
        SpkHaltedTier2SimRel (ℓ := ℓ) (Pt := Pt) C K s m r₁.2 (r₂.1.2, r₂.2))
      ((spkTrArmHaltedTier2C C K Dh encPt encT decT lam qep).eval
        (.cons (S := ASig) (st₁, (partyEnc Q, (msg, optR))) .nil))
      (spkStepTrackRef C K Dh encT decT idA idB qep s
        (.inl (.inl (.inl (.inl (Q, msg, optR))))) gs (tr, hw)) := by
  rcases hs with ⟨⟨d, hst1, hrel⟩, hinv, htrk1, hkem, hhw⟩
  rcases st₁ with ⟨st₁_gs, st₁_trk⟩; dsimp only at hst1 htrk1; subst hst1 htrk1
  let sq : (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Domain :=
    .inl (.inl (.inl (.inl (Q, msg, optR))))
  let ρ₀ : Env (S := ASig)
      [.prod (spkHaltedTier2StTy ℓ Pt) (.prod .bool (.prod PlainT (.opt BV512)))] :=
    .cons (((s, tier2GsEnc Pt d), kemSessionTrackTier2Enc ℓ (kemBridgeToSim tr, hw)),
      (partyEnc Q, (msg, optR))) .nil
  rw [spkTrArmHaltedTier2C]
  refine OracleCompRel.mono
    (P := fun r₁ r₂ => (e2eSessionCodec ℓ Pt).rdec sq r₁.1 = r₂.1.1 ∧
      Tier2TrackPost C K r₁.2.1.2 r₁.2.2 r₂.1.2 r₂.2 ∧ r₁.2.1.1 = s)
    (fun _ _ ⟨hr1, hpost, hsEq⟩ => ⟨hr1, simRel_of_trackPost C K hpost hsEq⟩) ?_
  dsimp only [spkStepTrackRef]
  change OracleCompRel _ _
    (liftM (((transmitRTrackHalted C.F K
      (sessionSchemeU (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) idA idB) ℓ) 3 qep
      (configRefuseEarlyBobCorr (Pt := Pt) decT encT) (Q, msg, optR)).run gs).run (tr, hw)))
  rw [transmitRTrackHalted_run_liftM]
  refine tier2SendOuterTrack_rel C K Dh encPt encT decT lam qep ((e2eSessionCodec ℓ Pt).rdec sq)
    (fun w => e2eSessionCodec_rdec_tier2SmRenc (Pt := Pt) sq w)
    (stT := spkHaltedTier2StTy ℓ Pt) (fun x => x.1.2) Prod.snd (fun x => x.1.1 = s)
    _ _ _ _ _ _ _ ρ₀ Q optR d gs tr hw hrel hinv hkem hhw ?_ ?_ ?_ ?_ ?_ ?_
  · exact tier2SendGuard_eval C K Dh encPt encT decT lam (.snd (.fst (.fst .v0))) (.fst (.snd .v0))
      ρ₀ d gs Q hrel rfl rfl
  · exact ⟨rfl, rfl, rfl⟩
  · exact samIfNec512Tier2C_eval C K Dh encPt encT decT lam _ ρ₀
  · intro coins bad
    exact eval_epMgmtTier2E 3 qep _ _ _ (.cons (t := .prod BV512 .bool) (coins, bad) ρ₀) d Q rfl rfl
  · exact fun _ _ => ⟨rfl, rfl, rfl⟩
  · intro coins bad gs₁ d₁ hrel₁ hinv₁
    refine tier2SendPostEpTrack_rel C K Dh encPt encT decT idA idB lam
      (stT := spkHaltedTier2StTy ℓ Pt) (fun x => x.1.2) Prod.snd (fun x => x.1.1 = s)
      _ _ _ _ _ ((e2eSessionCodec ℓ Pt).rdec sq)
      (fun w => e2eSessionCodec_rdec_tier2SmRenc (Pt := Pt) sq w)
      false msg Q coins d d₁ gs gs₁ tr hw hrel hinv hrel₁ hinv₁ hkem hhw ?_ ?_ ?_ ?_
    · exact stepKemFailSendTier2C_eval (I := PrfI) _ _ _ _ (kemBridgeToSim tr) Q coins rfl
        (partyToBool_eq_partyEnc Q).symm rfl (hkem.bOk Q)
    · intro kf
      exact drSendCoinsTier2C_eval C K Dh encPt encT decT lam idA idB _ _ (gs₁.st Q) msg
        coins (by
          change ((pGet (gsStTier2E .v1) (.fst (.snd .v3))).eval _, (msg, coins)) = _
          rw [eval_pGet_gsStTier2E _ _ _ d₁ Q rfl rfl, hrel₁.h_st]) (hinv₁ Q)
    · intro kf _; dsimp only; intro hkf2
      exact ⟨rfl, by change (kf.2, _) = _; rw [hkf2]; rfl, rfl⟩
    · intro kf _; dsimp only; intro hkf2
      let out := (sessionSchemeU (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) idA idB) ℓ).send
        (gs₁.st Q) msg coins
      let ρ₄ : Env _ := .cons (t := .prod GhostStT (B 32)) out (.cons kf
        (.cons (t := tier2GsTy ℓ Pt) (tier2GsEnc Pt d₁)
          (.cons (t := .prod BV512 .bool) (coins, bad) ρ₀)))
      have ⟨hgs', hhw'⟩ := tier2RecordAndHw_eval C K Dh encPt encT decT lam
        .v2 (.fst (.snd .v4)) (.fst .v0) (.snd .v0) (.fst (.snd (.snd .v4)))
        (.snd (.snd (.fst .v4))) false ρ₄ d₁ gs₁ Q out.1 out.2 msg hw hrel₁
        rfl rfl rfl rfl rfl rfl
      exact ⟨hgs', by change (kf.2, _) = _; rw [hkf2, hhw'], rfl⟩

private theorem spkChArmHaltedTier2C_rel (qep : ℕ) (s : BitVec 256) (m : ℕ)
    (Q : Party) (m₀ m₁ : Plain ℓ) (optR : Option (BitVec 512))
    (st₁ : (spkHaltedTier2StTy ℓ Pt).denote)
    (gs : GameState (GhostState Bytes) (Plain ℓ) Bytes)
    (tr : KemFailTrackState C.F) (hw : List (Bytes × Party))
    (hs : SpkHaltedTier2SimRel (ℓ := ℓ) (Pt := Pt) C K s (m + 1) st₁ (gs, (tr, hw))) :
    OracleCompRel
      (fun r₁ r₂ =>
        (e2eSessionCodec ℓ Pt).rdec (.inl (.inl (.inl (.inr (Q, m₀, m₁, optR))))) r₁.1 = r₂.1.1 ∧
        SpkHaltedTier2SimRel (ℓ := ℓ) (Pt := Pt) C K s m r₁.2 (r₂.1.2, r₂.2))
      ((spkChArmHaltedTier2C C K Dh encPt encT decT lam qep).eval
        (.cons (S := ASig) (st₁, (partyEnc Q, (m₀, (m₁, optR)))) .nil))
      (spkStepTrackRef C K Dh encT decT idA idB qep s
        (.inl (.inl (.inl (.inr (Q, m₀, m₁, optR))))) gs (tr, hw)) := by
  rcases hs with ⟨⟨d, hst1, hrel⟩, hinv, htrk1, hkem, hhw⟩
  rcases st₁ with ⟨st₁_gs, st₁_trk⟩; dsimp only at hst1 htrk1; subst hst1 htrk1
  let sq : (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Domain :=
    .inl (.inl (.inl (.inr (Q, m₀, m₁, optR))))
  let ρ₀ : Env (S := ASig)
      [.prod (spkHaltedTier2StTy ℓ Pt) (.prod .bool (.prod PlainT (.prod PlainT (.opt BV512))))] :=
    .cons (((s, tier2GsEnc Pt d), kemSessionTrackTier2Enc ℓ (kemBridgeToSim tr, hw)),
      (partyEnc Q, (m₀, (m₁, optR)))) .nil
  rw [spkChArmHaltedTier2C]
  refine OracleCompRel.mono
    (P := fun r₁ r₂ => (e2eSessionCodec ℓ Pt).rdec sq r₁.1 = r₂.1.1 ∧
      Tier2TrackPost C K r₁.2.1.2 r₁.2.2 r₂.1.2 r₂.2 ∧ r₁.2.1.1 = s)
    (fun _ _ ⟨hr1, hpost, hsEq⟩ => ⟨hr1, simRel_of_trackPost C K hpost hsEq⟩) ?_
  dsimp only [spkStepTrackRef]
  change OracleCompRel _ _
    (liftM (((challRTrackHalted C.F K
      (sessionSchemeU (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) idA idB) ℓ) 3 qep
      (configRefuseEarlyBobCorr (Pt := Pt) decT encT) (Q, m₀, m₁, optR)).run gs).run (tr, hw)))
  rw [challRTrackHalted_run_liftM]
  refine tier2SendOuterTrack_rel C K Dh encPt encT decT lam qep ((e2eSessionCodec ℓ Pt).rdec sq)
    (fun w => e2eSessionCodec_rdec_tier2SmRenc (Pt := Pt) sq w)
    (stT := spkHaltedTier2StTy ℓ Pt) (fun x => x.1.2) Prod.snd (fun x => x.1.1 = s)
    _ _ _ _ _ _ _ ρ₀ Q optR d gs tr hw hrel hinv hkem hhw ?_ ?_ ?_ ?_ ?_ ?_
  · exact tier2SendGuard_eval C K Dh encPt encT decT lam (.snd (.fst (.fst .v0))) (.fst (.snd .v0))
      ρ₀ d gs Q hrel rfl rfl
  · exact ⟨rfl, rfl, rfl⟩
  · exact samIfNec512Tier2C_eval C K Dh encPt encT decT lam _ ρ₀
  · intro coins bad
    exact eval_epMgmtTier2E 3 qep _ _ _ (.cons (t := .prod BV512 .bool) (coins, bad) ρ₀) d Q rfl rfl
  · exact fun _ _ => ⟨rfl, rfl, rfl⟩
  · intro coins bad gs₁ d₁ hrel₁ hinv₁
    refine tier2SafeChTrackGate_rel C K Dh encPt encT decT idA idB lam ((e2eSessionCodec ℓ Pt).rdec sq)
      (fun w => e2eSessionCodec_rdec_tier2SmRenc (Pt := Pt) sq w)
      (stT := spkHaltedTier2StTy ℓ Pt) (fun x => x.1.2) Prod.snd (fun x => x.1.1 = s)
      _ _ _ _ Q m₀ m₁ coins d gs gs₁ tr hw hrel hinv hkem hhw ?_ ?_ ?_
    · change (!((SpkTier2BookkeepingBase.safeChTier2E 3 (O := AOps) .v0 (.fst (.snd .v2))).eval _)) = _
      rw [eval_safeChTier2E 3 _ _ _ d₁ Q rfl rfl, hrel₁.safeCh_eq 3 Q]
    · exact ⟨rfl, rfl, rfl⟩
    · refine tier2SendPostEpTrack_rel C K Dh encPt encT decT idA idB lam
        (stT := spkHaltedTier2StTy ℓ Pt) (fun x => x.1.2) Prod.snd (fun x => x.1.1 = s)
        _ _ _ _ _ ((e2eSessionCodec ℓ Pt).rdec sq)
        (fun w => e2eSessionCodec_rdec_tier2SmRenc (Pt := Pt) sq w)
        true (if gs.b then m₁ else m₀) Q coins d d₁ gs gs₁ tr hw hrel hinv hrel₁ hinv₁ hkem hhw
        ?_ ?_ ?_ ?_
      · exact stepKemFailSendTier2C_eval (I := PrfI) _ _ _ _ (kemBridgeToSim tr) Q coins rfl
          (partyToBool_eq_partyEnc Q).symm rfl (hkem.bOk Q)
      · intro kf
        exact drSendCoinsTier2C_eval C K Dh encPt encT decT lam idA idB _ _ (gs₁.st Q)
          (if gs.b then m₁ else m₀) coins (by
            change ((pGet (gsStTier2E .v1) (.fst (.snd .v3))).eval _,
              ((if (SpkTier2BookkeepingBase.gsBTier2E _).eval _ then m₁ else m₀), coins)) = _
            rw [eval_pGet_gsStTier2E _ _ _ d₁ Q rfl rfl, hrel₁.h_st,
              eval_gsBTier2E _ _ d rfl, hrel.h_b]) (hinv₁ Q)
      · intro kf _; dsimp only; intro hkf2
        exact ⟨rfl, by change (kf.2, _) = _; rw [hkf2]; rfl, rfl⟩
      · intro kf _; dsimp only; intro hkf2
        let out := (sessionSchemeU (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) idA idB) ℓ).send
          (gs₁.st Q) (if gs.b then m₁ else m₀) coins
        let ρ₄ : Env _ := .cons (t := .prod GhostStT (B 32)) out (.cons kf
          (.cons (t := tier2GsTy ℓ Pt) (tier2GsEnc Pt d₁)
            (.cons (t := .prod BV512 .bool) (coins, bad) ρ₀)))
        have ⟨hgs', hhw'⟩ := tier2RecordAndHw_eval C K Dh encPt encT decT lam
          .v2 (.fst (.snd .v4)) (.fst .v0) (.snd .v0)
          (.ite (SpkTier2BookkeepingBase.gsBTier2E (.snd (.fst (.fst .v4))))
            (.fst (.snd (.snd (.snd .v4)))) (.fst (.snd (.snd .v4))))
          (.snd (.snd (.fst .v4))) true ρ₄ d₁ gs₁ Q out.1 out.2 (if gs.b then m₁ else m₀) hw
          hrel₁ rfl rfl rfl rfl
          (by
            change (if (SpkTier2BookkeepingBase.gsBTier2E _).eval ρ₄ then m₁ else m₀) = _
            rw [eval_gsBTier2E _ _ d rfl, hrel.h_b]) rfl
        exact ⟨hgs', by change (kf.2, _) = _; rw [hkf2, hhw'], rfl⟩

private theorem spkStepHaltedTier2C_rel (hℓ : ℓ < 10 ^ 6) (qep : ℕ) (s : BitVec 256) (m : ℕ)
    (sq : (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Domain)
    (st₁ : (spkHaltedTier2StTy ℓ Pt).denote)
    (gst : GameState (GhostState Bytes) (Plain ℓ) Bytes × KemFailSessionTrack C.F Bytes)
    (hs : SpkHaltedTier2SimRel C K s (m + 1) st₁ gst) :
    OracleCompRel (fun r₁ r₂ => r₁.1 = r₂.1 ∧ SpkHaltedTier2SimRel C K s m r₁.2 r₂.2)
      (((spkLeakRedHaltedRealTier2 C K Dh encPt encT decT lam idA idB ℓ qep).impl (.inr sq)).run st₁)
      ((uncurryStateT (spkOracleImplTrackHalted Pspqr K ℓ Dh encT decT qep s (.inr sq))).run gst) := by
  rcases gst with ⟨gs, tr, hw⟩
  have hinr : ((uncurryStateT (spkOracleImplTrackHalted Pspqr K ℓ Dh encT decT qep s (.inr sq))).run
      (gs, (tr, hw))) =
      (fun z => (z.1.1, (z.1.2, z.2))) <$> spkStepTrackRef C K Dh encT decT idA idB qep s sq gs (tr, hw) := by
    dsimp only [uncurryStateT, StateT.run_mk]
    exact congrArg (fun x => (fun z => (z.1.1, (z.1.2, z.2))) <$> x)
      (spkOracleImplTrackHalted_run_inr C K Dh encT decT idA idB qep s sq gs (tr, hw))
  let ρs : Env (S := ASig) [spkHaltedTier2StTy ℓ Pt, smQT] :=
    .cons st₁ (.cons ((e2eSessionCodec ℓ Pt).qenc sq) .nil)
  change OracleCompRel
      (fun (r₁ : (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Range sq ×
          (spkHaltedTier2StTy ℓ Pt).denote) r₂ =>
        r₁.1 = r₂.1 ∧ SpkHaltedTier2SimRel C K s m r₁.2 r₂.2)
      ((spkStepHaltedTier2C C K Dh encPt encT decT lam qep).eval ρs >>=
        fun p => pure ((e2eSessionCodec ℓ Pt).rdec sq p.1, p.2))
      ((uncurryStateT (spkOracleImplTrackHalted Pspqr K ℓ Dh encT decT qep s (.inr sq))).run
        (gs, (tr, hw)))
  rw [hinr]
  rcases sq with ((((⟨Q, msg, optR⟩ | ⟨Q, m₀, m₁, optR⟩) | ⟨Q, c⟩) | ⟨Q, c⟩) | Q)
  · dsimp only [spkStepHaltedTier2C, ρs, e2eSessionCodec, smQenc, Expr.v0, Expr.v1]
    repeat (rw [comp_eval_caseSum]; simp only [Expr.eval, Env.get])
    simp only [partyToBool_eq_partyEnc, comp_eval_bind, wk1Comp_eval, comp_eval_ret, pure_bind,
      map_eq_bind_pure_comp, Function.comp_def]
    exact OracleCompRel.bind
      (spkTrArmHaltedTier2C_rel C K Dh encPt encT decT lam idA idB qep s m Q msg optR st₁ gs tr hw hs)
      fun _ _ hr => .pureP hr
  · dsimp only [spkStepHaltedTier2C, ρs, e2eSessionCodec, smQenc, Expr.v0, Expr.v1, Expr.v2]
    repeat (rw [comp_eval_caseSum]; simp only [Expr.eval, Env.get])
    simp only [partyToBool_eq_partyEnc, comp_eval_bind, wk1Comp_eval, comp_eval_ret, pure_bind,
      map_eq_bind_pure_comp, Function.comp_def]
    exact OracleCompRel.bind
      (spkChArmHaltedTier2C_rel C K Dh encPt encT decT lam idA idB qep s m Q m₀ m₁ optR st₁ gs tr hw hs)
      fun _ _ hr => .pureP hr
  · dsimp only [spkStepHaltedTier2C, ρs, e2eSessionCodec, smQenc, Expr.v0, Expr.v1, Expr.v3]
    repeat (rw [comp_eval_caseSum]; simp only [Expr.eval, Env.get])
    simp only [partyToBool_eq_partyEnc, comp_eval_bind, wk1Comp_eval, comp_eval_ret, pure_bind,
      map_eq_bind_pure_comp, Function.comp_def]
    exact OracleCompRel.bind
      (spkDlArmHaltedTier2C_rel C K Dh encPt encT decT lam idA idB hℓ qep s m Q c st₁ gs tr hw hs)
      fun _ _ hr => .pureP hr
  · rcases hs with ⟨⟨d, hst1, hrel⟩, hinv, htrk1, hkem, hhw⟩
    rcases st₁ with ⟨st₁_gs, st₁_trk⟩; dsimp only at hst1 htrk1; subst hst1 htrk1
    dsimp only [spkStepHaltedTier2C, spkStepTrackRef, ρs, e2eSessionCodec, smQenc,
      Expr.v0, Expr.v1, Expr.v4, Expr.v6]
    repeat (rw [comp_eval_caseSum]; simp only [Expr.eval, Env.get])
    simp only [partyToBool_eq_partyEnc, comp_eval_bind, wk1Comp_eval, comp_eval_ret, bind_assoc,
      pure_bind, map_eq_bind_pure_comp, Function.comp_def]
    exact OracleCompRel.bind
      (tier2InjectSpkArm_rel C K Dh encPt encT decT idA idB lam hℓ qep s Q c d gs hrel hinv)
      fun _ _ ⟨hans, d', hd', hrel', hinv'⟩ => .pureP ⟨hans, ⟨d', hd', hrel'⟩, hinv', rfl, hkem, hhw⟩
  · rcases hs with ⟨⟨d, hst1, hrel⟩, hinv, htrk1, hkem, hhw⟩
    rcases st₁ with ⟨st₁_gs, st₁_trk⟩; dsimp only at hst1 htrk1; subst hst1 htrk1
    dsimp only [spkStepHaltedTier2C, spkStepTrackRef, ρs, e2eSessionCodec, smQenc,
      Expr.v0, Expr.v1, Expr.v4, Expr.v6]
    repeat (rw [comp_eval_caseSum]; simp only [Expr.eval, Env.get])
    simp only [partyToBool_eq_partyEnc, comp_eval_bind, wk1Comp_eval, comp_eval_ret, bind_assoc,
      pure_bind, map_eq_bind_pure_comp, Function.comp_def]
    exact OracleCompRel.bind
      (tier2CrArmHalted_rel C K Dh encPt encT decT lam Q d gs hrel hinv)
      fun _ _ ⟨hans, ⟨d', hd', hrel'⟩, hinv'⟩ =>
        .pureP ⟨hans, ⟨d', by simp only [Expr.eval, Env.get, hd'], hrel'⟩, hinv', rfl, hkem, hhw⟩

theorem simulateQ_spkOracleImplTrackHalted_preserves_b {α : Type} (qep : ℕ) (s : BitVec 256)
    (oa : OracleComp (unifSpec +
      CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes) α)
    (gs : GameState (GhostState Bytes) (Plain ℓ) Bytes)
    (trk : KemFailSessionTrack C.F Bytes)
    (z : (α × GameState (GhostState Bytes) (Plain ℓ) Bytes) × KemFailSessionTrack C.F Bytes)
    (hz0 : z ∈ support (((simulateQ (spkOracleImplTrackHalted Pspqr K ℓ Dh encT decT qep s)
      oa).run gs).run trk)) :
    z.1.2.b = gs.b := by
  let spkImpl : QueryImpl (unifSpec +
      CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
      (SpkTrackHaltedM C.F Pt ℓ) := spkOracleImplTrackHalted Pspqr K ℓ Dh encT decT qep s
  change z ∈ support (((simulateQ spkImpl oa).run gs).run trk) at hz0
  induction oa using OracleComp.inductionOn generalizing gs trk with
  | pure a =>
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz0
    subst hz0; rfl
  | query_bind qy mx ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map, StateT.run_bind, mem_support_bind_iff] at hz0
    obtain ⟨⟨⟨u, s'⟩, trk'⟩, hst, hz0⟩ := hz0
    exact (ih u s' trk' hz0).trans
      (spkOracleImplTrackHalted_preserves_b C K Dh encT decT idA idB qep s qy gs trk hst)

theorem spkLeakRedHaltedTier2_eval (ℓ q qep : ℕ) (s : BitVec 256)
    (A : CryptoGames.SM.Adversary (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
    (hA : MakesAtMostQueries A q) (hℓ : ℓ < 10 ^ 6) :
    (spkLeakRedHaltedTier2 (Pt := Pt) C K Dh encPt encT decT lam idA idB ℓ q qep).eval
        (fun _ => A) s =
      spkLeakRedTrackHalted (Pt := Pt) (ℓ := ℓ) K Pspqr Dh encPt encT decT qep s A := by
  let spkImpl : QueryImpl (unifSpec +
      CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
      (SpkTrackHaltedM C.F Pt ℓ) := spkOracleImplTrackHalted Pspqr K ℓ Dh encT decT qep s
  simp only [spkLeakRedHaltedTier2, hℓ, ↓reduceIte]
  rw [eval_eq_simulateQ_of_rel
    (R := spkLeakRedHaltedRealTier2 (Pt := Pt) C K Dh encPt encT decT lam idA idB ℓ qep)
    (Rel := SpkHaltedTier2SimRel (ℓ := ℓ) (Pt := Pt) C K s)
    (initImpl := spkInitHaltedImpl (ℓ := ℓ) (Pt := Pt) C K Dh idA idB)
    (so := fun qy => uncurryStateT (spkImpl qy))
    (finishImpl := fun gst b' => pure (gst.1.b == b' || gst.1.win))
    (qAdv := q) (x := s)
    (hinit := spkInitHaltedTier2C_rel C K Dh encPt encT decT lam idA idB q s)
    (hU := fun n ⟨gs, trk⟩ => by
      change (fun z : (Fin (n + 1) × GameState (GhostState Bytes) (Plain ℓ) Bytes) ×
          KemFailSessionTrack C.F Bytes => (z.1.1, (z.1.2, z.2))) <$>
        (((liftM (OracleSpec.query (spec := unifSpec + prfSpec Pt (BitVec 256)) (.inl n)) :
          OracleComp (unifSpec + prfSpec Pt (BitVec 256)) (Fin (n + 1))) >>=
            fun a => pure (a, trk)) >>= fun p => pure ((p.1, gs), p.2)) = _
      simp only [StateT.run_lift, map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
      rfl)
    (hstep := fun m sq st₁ gst hs =>
      spkStepHaltedTier2C_rel C K Dh encPt encT decT lam idA idB hℓ qep s m sq st₁ gst hs)
    (hfin := fun s₁ gst b' ⟨⟨d, hs₁, hrel⟩, _, _, _, _⟩ => by
      let ρf : Env (S := atomicSig ℓ Pt) [spkHaltedTier2StTy ℓ Pt, .bool] := .cons s₁ (.cons b' .nil)
      dsimp only [spkLeakRedHaltedRealTier2, spkFinishTier2C]
      have hd_ev : (Expr.snd (.fst (Expr.v0 (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam))) :
          Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) _ (tier2GsTy ℓ Pt)).eval ρf =
          tier2GsEnc Pt d := by change s₁.1.2 = _; rw [hs₁]
      rw [comp_eval_ret, orE_eval, boolEq_eval,
        eval_gsBTier2E (.snd (.fst .v0)) ρf d hd_ev,
        eval_gsWinTier2E (.snd (.fst .v0)) ρf d hd_ev, hrel.h_b, hrel.h_win]; rfl)
    (hmono := fun _ ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, h2, h3, h4, h5⟩)
    (A := fun _ => A) (hb := fun _ => isQueryBoundP_of_makesAtMostQueries hA)]
  unfold spkLeakRedTrackHalted spkInitHaltedImpl; simp only [bind_assoc, pure_bind]
  refine bind_congr fun b => bind_congr fun ck0 => bind_congr fun rest => bind_congr fun stA => ?_
  let initSt : GameState (GhostState Bytes) (Plain ℓ) Bytes :=
    { st := fun Q => match Q with | .A => stA | .B => (Pspqr).initB ⟨0, ck0, s, rest.1, rest.2⟩,
      b := b }
  let tr₀ : KemFailSessionTrack C.F Bytes := (initKemFailTrack C.F rest.2, [])
  change ((simulateQ (fun qy => uncurryStateT (spkImpl qy)) A).run (initSt, tr₀) >>=
      fun z => pure (z.2.1.b == z.1 || z.2.1.win)) =
    ((((simulateQ spkImpl A).run initSt).run tr₀) >>= fun z => pure (b == z.1.1 || z.1.2.win))
  rw [simulateQ_uncurryStateT_run spkImpl A initSt tr₀]
  simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
  refine bind_congr_of_mem_support' (((simulateQ spkImpl A).run initSt).run tr₀) ?_
  intro ⟨⟨b', finalSt⟩, finalTr⟩ hr
  have hbEq := simulateQ_spkOracleImplTrackHalted_preserves_b C K Dh encT decT idA idB qep s A
    initSt tr₀ ((b', finalSt), finalTr) hr
  dsimp only [initSt] at hbEq ⊢; rw [hbEq]

end HaltedTier2

end Computational.Proofs.Game.PromotedCostedReds.HaltedSpkLeakTier2
