/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Game.PromotedCostedReds.HaltedSpkHop2Step -- proof-setup: allow-public-import
import Computational.Proofs.Game.PromotedCostedReds.SpkHop2RInProg
public import Computational.Proofs.E2E.HaltedSpkDefs
import Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDsl
import Computational.Proofs.Game.PromotedCostedReds.SimFig8Crypto
import ProofLib.Solvers

/-!
# Evaluation and Invariant Preservation for Tracker-Halted Hop-2 Step Handler

Bridges `KemFailTrackBridge.KemFailTrackState` to `Refinement.KemFailTrackState` and proves monadic
`.eval` agreement and invariant preservation for `hop2SendAfterPreTrackC` and `hop2StepTrackC`
across all five session-manager arms.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Game.PromotedCostedReds.HaltedSpkHop2Eval

open OracleSpec OracleComp
open _root_.ReductionDsl (Ty Env Expr Comp atomicSig atomicSessionOps coinOnlyIface
  extractPtPrfIface e2eSessionCodec BV256 BV512 GhostStT PlainT B smQT smQenc partyToBool)
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun)
open CryptoGames.SM (ConfigR GameState RecvResult partyEnc posEnc samIfNec corrR
  pGet pair_eval pGet_eval orE_eval)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey GhostState ShaCompress)
open CryptoGames.Ratchet.LibsignalSim (kemTrackEnc)
open CryptoGames.LibsignalSM.Proofs.Refinement (KemFailTrackState initKemFailTrack)
open CryptoVerification.LibsignalSpqrV1 (MlKem spqrV1SessionUniformCoins)
open CryptoVerification.E2E (Bytes Hop2Aux Hop2Comp Hop2Hyb configRefuseEarlyBobCorr
  hop2Lift hop2Deliver hop2Inject paramsIdsWithSpqr sessionSchemeFixedSpk sessionSchemeU)
open Computational.Proofs.SpecLemmas.Session.KemFailTrackBridge
  (KemFailSessionTrack stepKemFailSend stepKemFailDeliver kemBraidParty
   transmitRTrackHalted challRTrackHalted)
open Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping (e2eGsTy e2eGsEnc e2eGsSt e2eGsB
  e2eGsWin e2eGsEpoch e2eGsIdx e2eSendOKE e2eEpMgmtE e2eSafeChE
  eval_e2eSendOKE eval_e2eEpMgmtE eval_e2eSafeChE eval_e2eRecordE smRenc)
open Computational.Proofs.E2E.Dsl.SpqrSim (spqrDslHooks)
open Computational.Proofs.E2E.Dsl.DrSessionSimSend (drSendC_eval)
open Computational.Proofs.E2E.Dsl.DrSessionSim (e2eSamIfNec512C_eval drCrArmC drCrArmC_eval)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (zeroPqxdhPrims
  liftTy liftVal wk1Comp_eval coinE2EIface coinE2ESamplers liftCompCoins liftCompCoins_eval)
open Computational.Proofs.Game.PromotedCostedReds.SessionProgCommon (comp_eval_ret
  comp_eval_bind comp_eval_bind_ret comp_eval_ite comp_eval_caseOpt comp_eval_caseSum)
open Computational.Proofs.E2E.Dsl.SmReachInvParty (PartyReachInv)
open Computational.Proofs.E2E.Dsl.SmReachInv (dedupComp SmReachBounded
  smReachBounded_transmitR smReachBounded_challR smReachBounded_corrR)
open Computational.Proofs.Game.PromotedCostedReds.KemFailRedInit (kemTrackT kemTrackAtomicEnc)
open Computational.Proofs.Game.PromotedCostedReds.KemFailRedSendCorrSub (trE_cand)
open Computational.Proofs.Game.PromotedCostedReds.KemFailRedDeliverWitness (KemTrackDeliverInv
  kemTrackDeliverInv_step kemTrackDeliverInv_stepSend kemOnDeliverPostAtomicE_eval)
open Computational.Proofs.Game.PromotedCostedReds.SpkHop2RInDefs (hop2AuxEnc env_get_zero
  hop2FullEnc Hop2Mode Hop2EvalSpec Hop2AuxBounded compCoinToPrf_eval_eq_liftM
  coinOnlyIface_liftP stS stGs stAux stChall stMk)
open Computational.Proofs.Game.PromotedCostedReds.SpkHop2RInProg
  (hop2DlArmC_eval_and_inv hop2IjArmC_eval_and_inv)
open Computational.Proofs.Game.PromotedCostedReds.HaltedSpkHop2Step (hop2HaltedStTy
  hstBase hstSessionTr hstTr hstWires hstMk hop2HaltedEnc eval_findHonestWireIdxE
  trPreE2EC chPreE2EC sendPostE2EC hop2SendAfterPreTrackC hop2StepTrackC)
open Computational.Proofs.E2E.HaltedSpkDefs (updateKemFailOnDeliver hop2LiftTrackHalted
  liftHop2NoTrackM hop2DeliverTrackHalted_run hop2ImplTrackHalted
  transmitRTrackHalted_support challRTrackHalted_support)

/-! ## Tracker state conversion -/

section BridgeToRefinement

local notation:max "KTrOf(" F ")" =>
  Computational.Proofs.SpecLemmas.Session.KemFailTrackBridge.KemFailTrackState F

/-- Structural conversion from `KemFailTrackBridge.KemFailTrackState` to `Refinement.KemFailTrackState`. -/
@[expose] def kemBridgeToRef {F : ShaCompress} (tr : KTrOf(F)) :
    KemFailTrackState F :=
  ⟨tr.e, tr.auth, tr.c, tr.st, tr.sentB, tr.sendCtr, tr.cand⟩

@[expose] def kemSessionBridgeToRef {F : ShaCompress} {W : Type}
    (tr : KemFailSessionTrack F W) :
    KemFailTrackState F × List (W × Party) :=
  (kemBridgeToRef tr.1, tr.2)

@[expose] def hop2BridgeHaltedEnc {ℓ : ℕ} {Pt : Type} (C : Crypto)
    (s : BitVec 256) (chall : BitVec 256 × BitVec 256)
    (gat : (GameState (GhostState Bytes) (Plain ℓ) Bytes × Hop2Aux Pt) ×
      KemFailSessionTrack C.F Bytes) :
    (hop2HaltedStTy ℓ Pt).denote :=
  hop2HaltedEnc C (ℓ := ℓ) (Pt := Pt) s chall (gat.1, kemSessionBridgeToRef gat.2)

private theorem kemBridgeToRef_stepSend (F : ShaCompress) (K : MlKem)
    (tr : KTrOf(F)) (Q : Party) (r : BitVec 512) :
    kemBridgeToRef (stepKemFailSend F K tr Q r) =
      CryptoGames.LibsignalSM.Proofs.Refinement.stepKemFailSend F K (kemBridgeToRef tr) Q r := by
  have hbp : kemBraidParty Q =
      CryptoGames.LibsignalSM.Proofs.Refinement.kemBraidParty Q := by cases Q <;> rfl
  unfold stepKemFailSend CryptoGames.LibsignalSM.Proofs.Refinement.stepKemFailSend
  rw [hbp]; dsimp only [kemBridgeToRef]
  cases (tr.st Q).send K (CryptoVerification.LibsignalSpqrV1.coinBytes r) with
  | error _ => rfl | ok p => rcases p with ⟨_, _⟩; rfl

private theorem kemBridgeToRef_stepDeliver (F : ShaCompress) (K : MlKem)
    (tr : KTrOf(F)) (Q : Party) (j : ℕ) :
    kemBridgeToRef (stepKemFailDeliver F K tr Q j) =
      CryptoGames.LibsignalSM.Proofs.Refinement.stepKemFailDeliver F K (kemBridgeToRef tr) Q j := by
  unfold stepKemFailDeliver CryptoGames.LibsignalSM.Proofs.Refinement.stepKemFailDeliver
  dsimp only [kemBridgeToRef]
  cases tr.sentB[j]? with
  | none => rfl
  | some mc =>
    rcases mc with ⟨m, _⟩; dsimp only
    cases (tr.st Q).recv K m with
    | error _ => rfl
    | ok _ =>
      dsimp only
      by_cases hm : m = CryptoVerification.SpqrV1Sync.Braid.noneMsg (tr.e + 1#64)
      · simp only [hm, ↓reduceIte]; cases tr.c <;> rfl
      · simp only [hm, ↓reduceIte]

private theorem kemTrackDeliverInv_withCand (F : ShaCompress) (K : MlKem) (L : ℕ)
    (tr : KemFailTrackState F) (c : Option (List.Vector (BitVec 8) 64 × List.Vector (BitVec 8) 32))
    (hInv : KemTrackDeliverInv F K L (kemTrackEnc tr)) :
    KemTrackDeliverInv F K L (kemTrackEnc { tr with cand := c }) :=
  ⟨hInv.sentB_len, hInv.bOk, hInv.sentB_deser⟩

end BridgeToRefinement

/-! ## Step evaluation and invariant preservation -/

section StepEval

set_option linter.unusedSectionVars false

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
  (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (idA idB : IdentityKey) (lam : Pt)

local notation "ESig" => CryptoVerification.E2E.Costed.e2eSig ℓ
local notation "EOps" => CryptoVerification.E2E.Costed.e2eOps ℓ zeroPqxdhPrims C K decT encT
local notation "ASig" => atomicSig ℓ Pt
local notation "AOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "CoinI" => coinOnlyIface ℓ Pt
local notation "PrfI" => extractPtPrfIface ℓ Pt
local notation "Gs" => GameState (GhostState Bytes) (Plain ℓ) Bytes
local notation "HMode" => Hop2Mode (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
  (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
local notation "liftCC" => liftCompCoins (Pt := Pt) (C := C) (K := K) (Dh := Dh)
  (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (I' := coinOnlyIface ℓ Pt) rfl
local notation "lv" => liftVal (Pt := Pt)
local notation "EsmRT" => CryptoVerification.E2E.Costed.smRT CryptoVerification.E2E.Costed.GhostStT
local notation "EPlainT" => CryptoVerification.E2E.Costed.PlainT
local notation "EBV512" => CryptoVerification.E2E.Costed.BV512
local notation "EGhostStT" => CryptoVerification.E2E.Costed.GhostStT
local notation "P_of" => paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) idA idB
local notation "Cfg" => configRefuseEarlyBobCorr decT encT
local notation "KTr" => Computational.Proofs.SpecLemmas.Session.KemFailTrackBridge.KemFailTrackState C.F
local notation "KSess" => KemFailSessionTrack C.F Bytes
local notation "H_Enc" => hop2BridgeHaltedEnc C (ℓ := ℓ) (Pt := Pt)
local notation "H_Tr" => hstTr C K Dh encPt encT decT lam
local notation "H_Wires" => hstWires C K Dh encPt encT decT lam
local notation "trEnc" => kemTrackAtomicEnc (ℓ := ℓ) (Pt := Pt)
local notation "bRef" => kemBridgeToRef
local notation:max "kEnc(" t ")" => kemTrackEnc (kemBridgeToRef t)
local notation "SmSpec" => CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes
local notation "SendAfter" => hop2SendAfterPreTrackC C K Dh encPt encT decT lam
local notation "StepTrk" => hop2StepTrackC C K Dh encPt encT decT lam

private theorem epMgmt_preserve_fields {Δ qep : ℕ} {st s1 : Gs} {party : Party} {bad : Bool}
    (hep : st.epMgmt Δ qep party bad = some s1) :
    s1.st = st.st ∧ s1.trans = st.trans ∧ s1.comp = st.comp := by
  unfold GameState.epMgmt at hep
  split_ifs at hep <;> simp only [Option.some.injEq] at hep <;> subst hep <;> exact ⟨rfl, rfl, rfl⟩

private theorem liftM_hop2_map {α β : Type} (f : α → β) (p : ProbComp α) :
    (liftM (f <$> p) : Hop2Comp Pt β) = f <$> (liftM p : Hop2Comp Pt α) := by
  simp only [map_eq_bind_pure_comp, Function.comp_def, liftM_bind, liftM_pure]

private theorem stateT_lift_get_run2 {S₁ S₂ : Type} {M : Type → Type} [Monad M] [LawfulMonad M]
    (s₁ : S₁) (s₂ : S₂) :
    (((StateT.lift get : StateT S₁ (StateT S₂ M) S₂).run s₁).run s₂) = pure ((s₂, s₁), s₂) := by
  simp only [StateT.run_lift, StateT.run_bind, StateT.run_get, StateT.run_pure, pure_bind]

private theorem stateT_lift_set_run2 {S₁ S₂ : Type} {M : Type → Type} [Monad M] [LawfulMonad M]
    (s₁ : S₁) (s₂ s₂' : S₂) :
    (((StateT.lift (set s₂') : StateT S₁ (StateT S₂ M) PUnit).run s₁).run s₂) = pure (((), s₁), s₂') := by
  simp only [StateT.run_lift, StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind]

private theorem stateT_lift_prob_run2 {S₁ S₂ α : Type} (p : ProbComp α) (s₁ : S₁) (s₂ : S₂) :
    (((StateT.lift (liftM p : StateT S₂ ProbComp α) : StateT S₁ (StateT S₂ ProbComp) α).run s₁).run s₂) =
      p >>= fun a => pure ((a, s₁), s₂) := by
  simp only [StateT.run_lift, StateT.run_bind, StateT.run_monadLift, monadLift_self,
    StateT.run_pure, bind_assoc, pure_bind]

private theorem liftHop2NoTrackM_run {F : ShaCompress} {α : Type}
    (m : StateT (Gs × Hop2Aux Pt) (Hop2Comp Pt) α) (sa : Gs × Hop2Aux Pt)
    (thw : KemFailSessionTrack F Bytes) :
    (((liftHop2NoTrackM (Pt := Pt) (ℓ := ℓ) (F := F) m).run sa).run thw) =
      (m.run sa >>= fun r => pure (r, thw)) := by
  simp only [liftHop2NoTrackM, StateT.run_mk, StateT.run_lift]

private theorem coinE2E_coinOnly_liftP {α : Type} (p : ProbComp α) :
    (coinE2EIface CoinI).liftP p = p :=
  coinOnlyIface_liftP (ℓ := ℓ) (Pt := Pt) p

private theorem liftCC_eval_eq {a b : Ty ESig}
    (c : Comp EOps (coinE2EIface CoinI) [a] b) (vA : (liftTy (Pt := Pt) a).denote) (vE : a.denote)
    (hv : vA = lv vE) :
    (liftCC c).eval (.cons vA .nil) = lv <$> c.eval (.cons vE .nil) := by
  subst hv; exact liftCompCoins_eval (I' := CoinI) rfl c (.cons vE .nil)

private theorem eval_trPreE2EC (qep : ℕ) (st : Gs) (party : Party)
    (m : Plain ℓ) (optR : Option (BitVec 512)) :
    let cfg := Cfg
    (trPreE2EC (ℓ := ℓ) (Pt := Pt) C K encT decT qep).eval
      (.cons (e2eGsEnc st, (partyEnc party, (m, optR))) .nil) =
    (if !(cfg.sendOK st party) || st.win then pure none
     else do
       let (rCoins, bad) ← (samIfNec optR : ProbComp (BitVec 512 × Bool))
       match st.epMgmt 3 qep party bad with
       | none => pure none | some s1 => pure (some (e2eGsEnc s1, (m, rCoins)))) := by
  intro cfg
  let t0 : Ty ESig := .prod (e2eGsTy ℓ) (.prod .bool (.prod EPlainT (.opt EBV512)))
  set ρ₁ : Env [t0] := .cons (e2eGsEnc st, (partyEnc party, (m, optR))) .nil
  have hSendOK := eval_e2eSendOKE (O' := EOps) decT encT (.fst .v0) (.fst (.snd .v0)) ρ₁ st party rfl rfl
  dsimp only [trPreE2EC]; rw [comp_eval_ite]
  simp only [orE_eval, Expr.eval, hSendOK, show (e2eGsWin (.fst (Expr.v0 (O := EOps)))).eval ρ₁ = st.win from rfl]
  cases (!(cfg.sendOK st party) || st.win)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [comp_eval_bind,
      e2eSamIfNec512C_eval (coinE2ESamplers (C := C) (K := K) (decT := decT) (encT := encT) CoinI),
      show (Expr.snd (.snd (.snd (Expr.v0 (O := EOps))))).eval ρ₁ = optR from rfl,
      coinE2E_coinOnly_liftP (ℓ := ℓ) (Pt := Pt)]
    refine bind_congr fun ⟨rCoins, bad⟩ => ?_
    rw [comp_eval_caseOpt, eval_e2eEpMgmtE 3 qep (.fst .v1) (.fst (.snd .v1)) (.snd .v0)
      (.cons (rCoins, bad) ρ₁) st party rfl rfl]
    simp only [Expr.eval, Expr.v0, env_get_zero]
    cases st.epMgmt 3 qep party bad <;> rfl
  · rfl

private theorem eval_chPreE2EC (qep : ℕ) (st : Gs) (party : Party)
    (m0 m1 : Plain ℓ) (optR : Option (BitVec 512)) :
    let cfg := Cfg
    (chPreE2EC (ℓ := ℓ) (Pt := Pt) C K encT decT qep).eval
      (.cons (e2eGsEnc st, (partyEnc party, (m0, (m1, optR)))) .nil) =
    (if !(cfg.sendOK st party) || st.win then pure none
     else do
       let (rCoins, bad) ← (samIfNec optR : ProbComp (BitVec 512 × Bool))
       match st.epMgmt 3 qep party bad with
       | none => pure none
       | some s1 =>
         if !(s1.safeCh 3 party) || !(cfg.base.challAllowedIn (s1.epoch party)) then pure none
         else pure (some (e2eGsEnc s1,
           ((cfg.base.challMsg (s1.epoch party)).getD (if st.b then m1 else m0), rCoins)))) := by
  intro cfg
  let t0 : Ty ESig := .prod (e2eGsTy ℓ) (.prod .bool (.prod EPlainT (.prod EPlainT (.opt EBV512))))
  set ρ₁ : Env [t0] := .cons (e2eGsEnc st, (partyEnc party, (m0, (m1, optR)))) .nil
  have hSendOK := eval_e2eSendOKE (O' := EOps) decT encT (.fst .v0) (.fst (.snd .v0)) ρ₁ st party rfl rfl
  dsimp only [chPreE2EC]; rw [comp_eval_ite]
  simp only [orE_eval, Expr.eval, hSendOK, show (e2eGsWin (.fst (Expr.v0 (O := EOps)))).eval ρ₁ = st.win from rfl]
  cases (!(cfg.sendOK st party) || st.win)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [comp_eval_bind,
      e2eSamIfNec512C_eval (coinE2ESamplers (C := C) (K := K) (decT := decT) (encT := encT) CoinI),
      show (Expr.snd (.snd (.snd (.snd (Expr.v0 (O := EOps)))))).eval ρ₁ = optR from rfl,
      coinE2E_coinOnly_liftP (ℓ := ℓ) (Pt := Pt)]
    refine bind_congr fun ⟨rCoins, bad⟩ => ?_
    rw [comp_eval_caseOpt, eval_e2eEpMgmtE 3 qep (.fst .v1) (.fst (.snd .v1)) (.snd .v0)
      (.cons (rCoins, bad) ρ₁) st party rfl rfl]
    simp only [Expr.eval, Expr.v0, env_get_zero]
    cases st.epMgmt 3 qep party bad with
    | none => rfl
    | some s1 =>
      simp only [Option.map_some, show cfg.base.challAllowedIn (s1.epoch party) = true from rfl,
        Bool.not_true, Bool.or_false, show cfg.base.challMsg (s1.epoch party) = none from rfl,
        Option.getD_none]
      set ρ₃ : Env [e2eGsTy ℓ, .prod EBV512 .bool, t0] := .cons (e2eGsEnc s1) (.cons (rCoins, bad) ρ₁)
      have hSafe := eval_e2eSafeChE (O' := EOps) 3 .v0 (.fst (.snd .v2)) ρ₃ s1 party rfl rfl
      dsimp only [Expr.v0] at hSafe; rw [comp_eval_ite]; simp only [Expr.eval, hSafe]
      cases s1.safeCh 3 party
      · rfl
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, comp_eval_ret,
          Expr.eval, Expr.v1, Expr.v2, e2eGsB, e2eGsEnc, ρ₃, ρ₁, Env.get]
  · rfl

private theorem eval_sendPostE2EC (q : ℕ) (isChall : Bool) (s : BitVec 256)
    (s1 : Gs) (party : Party) (m : Plain ℓ) (rCoins : BitVec 512)
    (hgParty : PartyReachInv C K (s1.st party)) (htr1_le : s1.trans.length ≤ q)
    (hcp1_le : (dedupComp s1.comp).length ≤ q) :
    let out := (sessionSchemeU P_of ℓ).send (s1.st party) m rCoins
    (sendPostE2EC (ℓ := ℓ) (Pt := Pt) C K encT decT q isChall).eval
      (.cons (e2eGsEnc s1, (partyEnc party, (m, rCoins))) .nil) =
    pure (out.2, e2eGsEnc (s1.record 3 party out.1
      ⟨⟨party, s1.epoch party, s1.idx party + 1⟩, m, out.2⟩ isChall)) := by
  intro out
  let t0 : Ty ESig := .prod (e2eGsTy ℓ) (.prod .bool (.prod EPlainT EBV512))
  let ρ₀ : Env [t0] := .cons (e2eGsEnc s1, (partyEnc party, (m, rCoins))) .nil
  have hSendIn : (Expr.pair (pGet (e2eGsSt (.fst (Expr.v0 (O := EOps))))
      (.fst (.snd .v0))) (.snd (.snd .v0))).eval ρ₀ = (s1.st party, (m, rCoins)) := by
    rw [pair_eval, pGet_eval _ _ ρ₀ s1.st party rfl rfl]; rfl
  dsimp only [sendPostE2EC]
  rw [comp_eval_bind, drSendC_eval (spqrDslHooks ℓ zeroPqxdhPrims C K decT encT)
      (coinE2EIface CoinI) _ ρ₀ idA idB s (by rw [hSendIn]; exact hgParty),
    hSendIn, show (sessionSchemeFixedSpk P_of ℓ s).send (s1.st party) m rCoins = out from rfl,
    pure_bind, comp_eval_ret]
  let ρ₁ : Env [.prod EGhostStT (CryptoVerification.E2E.Costed.B 32), t0] := .cons out ρ₀
  have hpos1 : (Expr.pair (.fst (.snd (Expr.v1 (O := EOps))))
      (.pair (pGet (e2eGsEpoch (.fst .v1)) (.fst (.snd .v1)))
        (.add (pGet (e2eGsIdx (.fst .v1)) (.fst (.snd .v1))) (.nat 1)))).eval ρ₁ =
      posEnc ⟨party, s1.epoch party, s1.idx party + 1⟩ := by
    have hep1 := pGet_eval (t := .nat)
      (e2eGsEpoch (.fst (Expr.v1 (O := EOps)))) (.fst (.snd .v1)) ρ₁ s1.epoch party rfl rfl
    have hidx1 := pGet_eval (t := .nat)
      (e2eGsIdx (.fst (Expr.v1 (O := EOps)))) (.fst (.snd .v1)) ρ₁ s1.idx party rfl rfl
    simp only [Expr.eval, hep1, hidx1]; rfl
  rw [pair_eval, eval_e2eRecordE q 3 (.fst .v1 : Expr EOps _ (e2eGsTy ℓ))
    (.fst (.snd .v1)) (.fst .v0) _ (.fst (.snd (.snd .v1))) (.snd .v0) (.bool isChall)
    ρ₁ s1 party ⟨party, s1.epoch party, s1.idx party + 1⟩ htr1_le hcp1_le rfl rfl hpos1]; rfl

private theorem hop2SendAfterPreTrackC_eval (M : HMode PrfI)
    {stepOf : BitVec 256 → Pt → Hop2Comp Pt (BitVec 256)} (hM : Hop2EvalSpec M stepOf)
    (q : ℕ) (isChall : Bool) (s : BitVec 256) (chall : BitVec 256 × BitVec 256)
    (st : Gs) (aux : Hop2Aux Pt) (tr : KTr) (honestWires : List (Bytes × Party))
    (party : Party) (preOpt : Option (Gs × (Plain ℓ × BitVec 512)))
    (hTrQ : KemTrackDeliverInv C.F K q kEnc(tr))
    (hPre : ∀ s1 m rCoins, preOpt = some (s1, (m, rCoins)) →
      PartyReachInv C K (s1.st party) ∧ s1.trans.length ≤ q ∧ (dedupComp s1.comp).length ≤ q) :
    let sm := sessionSchemeU P_of ℓ
    (SendAfter M q isChall).eval
      (.cons (H_Enc s chall ((st, aux), (tr, honestWires)),
        (partyToBool party, preOpt.map fun x => (lv (e2eGsEnc x.1), x.2))) .nil) =
    match preOpt with
    | none => pure ((none, (none, none)), H_Enc s chall ((st, aux), (tr, honestWires)))
    | some (s1, (m, rCoins)) =>
      let tr' := stepKemFailSend C.F K tr party rCoins
      if tr'.cand.isSome then
        pure ((none, (none, none)), H_Enc s chall ((st, aux), ({ tr with cand := tr'.cand }, honestWires)))
      else
        let out := sm.send (s1.st party) m rCoins
        let s' := s1.record 3 party out.1 ⟨⟨party, s1.epoch party, s1.idx party + 1⟩, m, out.2⟩ isChall
        pure ((some out.2, (none, none)), H_Enc s chall ((s', aux), (tr', (out.2, party) :: honestWires))) := by
  intro sm
  let tPre : Ty ASig := .prod (liftTy (Pt := Pt) (e2eGsTy ℓ)) (.prod PlainT BV512)
  let tIn : Ty ASig := .prod (hop2HaltedStTy ℓ Pt) (.prod .bool (.opt tPre))
  set ρ₀ : Env [tIn] := .cons (H_Enc s chall ((st, aux), (tr, honestWires)),
    (partyToBool party, preOpt.map fun x => (lv (e2eGsEnc x.1), x.2))) .nil
  dsimp only [hop2SendAfterPreTrackC]; rw [comp_eval_caseOpt]
  rw [show (Expr.snd (.snd (Expr.v0 (O := AOps)))).eval ρ₀ =
    preOpt.map (fun x => (lv (e2eGsEnc x.1), x.2)) from rfl]
  cases preOpt with
  | none => rfl
  | some val =>
    rcases val with ⟨s1, m, rCoins⟩
    obtain ⟨hgParty, htr1_le, hcp1_le⟩ := hPre s1 m rCoins rfl
    dsimp only [Option.map_some]
    set ρ₁ : Env [tPre, tIn] := .cons (lv (e2eGsEnc s1), (m, rCoins)) ρ₀
    rw [comp_eval_bind, hM.embedCoin_eq, compCoinToPrf_eval_eq_liftM]
    have hstepEval := KemFailTrackDsl.stepKemFailSendPairC_eval
      (KemFailTrackDslBase.sessionEmbed ℓ Pt C K Dh encPt encT decT lam) q (I := CoinI)
      (H_Tr (.fst .v1)) (.fst (.snd .v1)) (.snd (.snd .v0)) ρ₁
      kEnc(tr) party rCoins rfl rfl rfl (hTrQ.bOk party) hTrQ.sentB_len
    rw [hstepEval]; dsimp only
    rw [CryptoGames.Ratchet.LibsignalSim.simStepKemFailSend_kemTrackEnc, ← kemBridgeToRef_stepSend]
    set tr' := stepKemFailSend C.F K tr party rCoins
    have hwithCand : ({ kEnc(tr) with cand := kEnc(tr').cand } :
        CryptoGames.Ratchet.LibsignalSim.SimKemFailTrack C.F) = kEnc({ tr with cand := tr'.cand }) := rfl
    have hencEq : ∀ (t : CryptoGames.Ratchet.LibsignalSim.SimKemFailTrack C.F),
        KemFailTrackDslBase.kemTrackAtomicEnc (ℓ := ℓ) (Pt := Pt) t = trEnc t := fun _ => rfl
    rw [hwithCand, hencEq, hencEq]; simp only [liftM_pure, pure_bind]
    set ρ₂ : Env [.prod (kemTrackT ℓ Pt) (kemTrackT ℓ Pt), tPre, tIn] :=
      .cons (trEnc kEnc(tr'), trEnc kEnc({ tr with cand := tr'.cand })) ρ₁
    rw [comp_eval_caseOpt, show (trE_cand (.fst (Expr.v0 (O := AOps)))).eval ρ₂ =
      tr'.cand.map KemFailRedLoopAndCost.kemCandVecToBv from rfl]
    cases hcand : tr'.cand with
    | none =>
      simp only [Option.map_none, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      rw [comp_eval_bind_ret, comp_eval_bind, hM.embedCoin_eq, compCoinToPrf_eval_eq_liftM, wk1Comp_eval]
      rw [liftCC_eval_eq C K Dh encPt encT decT lam _ _
          (e2eGsEnc s1, (partyEnc party, (m, rCoins))) (by cases party <;> rfl),
        eval_sendPostE2EC C K encT decT idA idB q isChall s s1 party m rCoins hgParty htr1_le hcp1_le]
      simp only [map_pure, liftM_pure, pure_bind, comp_eval_ret]
      have hpBool : partyToBool party = partyEnc party := by cases party <;> rfl
      simp only [hop2BridgeHaltedEnc, hop2HaltedEnc, kemSessionBridgeToRef, hop2FullEnc,
        hstBase, hstWires, hstMk, stS, stAux, stChall, stMk,
        Expr.eval, Expr.v0, Expr.v2, Expr.v4, Env.get, List.map_cons, hpBool, liftVal, hcand, ρ₂, ρ₁, ρ₀]; rfl
    | some _ =>
      simp only [Option.map_some, Option.isSome_some, ↓reduceIte, comp_eval_ret,
        hop2BridgeHaltedEnc, hop2HaltedEnc, kemSessionBridgeToRef,
        hstBase, hstWires, hstMk, Expr.eval, Expr.v1, Expr.v3, Env.get, hcand, ρ₂, ρ₁, ρ₀]

/-- Shared post-send tracker invariant when `stepKemFailSend` fires (or halts on `cand.isSome`). -/
private theorem sendStepTrW_inv {qRem : ℕ} {st s1 : Gs} {tr : KTr}
    {honestWires : List (Bytes × Party)} {party : Party} {mOut : Plain ℓ}
    {rCoins : BitVec 512} {isChall : Bool} {z : (Option Bytes × Gs) × KSess}
    (hTrRem : KemTrackDeliverInv C.F K qRem kEnc(tr))
    (hWiresRem : honestWires.length ≤ qRem)
    (hz : z ∈ support ((((do
      let (tr', hw) ← StateT.lift get
      let tr'' := stepKemFailSend C.F K tr' party rCoins
      if tr''.cand.isSome then do StateT.lift (set ({ tr' with cand := tr''.cand }, hw)); return none
      else do
        let (st', c) := (sessionSchemeU P_of ℓ).send (s1.st party) mOut rCoins
        set (s1.record 3 party st' ⟨⟨party, s1.epoch party, s1.idx party + 1⟩, mOut, c⟩ isChall)
        StateT.lift (set (tr'', (c, party) :: hw)); return some c :
      StateT Gs (StateT KSess ProbComp) (Option Bytes)).run st).run (tr, honestWires)))) :
    KemTrackDeliverInv C.F K (qRem + 1) kEnc(z.2.1) ∧ z.2.2.length ≤ qRem + 1 := by
  simp only [StateT.run_bind, stateT_lift_get_run2, pure_bind] at hz
  cases hcand : (stepKemFailSend C.F K tr party rCoins).cand.isSome
  · simp only [hcand, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_set,
      pure_bind, stateT_lift_set_run2, StateT.run_pure] at hz
    supp_norm; subst hz
    refine ⟨?_, by simp only [List.length_cons]; bound_solve⟩
    rw [kemBridgeToRef_stepSend]
    exact kemTrackDeliverInv_stepSend C.F K qRem (bRef tr) party rCoins hTrRem
  · simp only [hcand, ↓reduceIte, StateT.run_bind, stateT_lift_set_run2, pure_bind, StateT.run_pure] at hz
    supp_norm; subst hz
    exact ⟨kemTrackDeliverInv_withCand C.F K (qRem + 1) (bRef tr) _
      (hTrRem.mono (Nat.le_succ qRem)), by bound_solve⟩

theorem hop2StepTrackC_eval_and_inv (M : HMode PrfI)
    {stepOf : BitVec 256 → Pt → Hop2Comp Pt (BitVec 256)} (hM : Hop2EvalSpec M stepOf)
    (q qRem qep k : ℕ) (s : BitVec 256) (chall : BitVec 256 × BitVec 256)
    (st : Gs) (aux : Hop2Aux Pt) (tr : KTr) (honestWires : List (Bytes × Party))
    (sq : (SmSpec).Domain)
    (hQ : SmReachBounded C K q st) (hRem : SmReachBounded C K qRem st)
    (hAuxQ : Hop2AuxBounded q aux) (hAuxRem : Hop2AuxBounded qRem aux)
    (hTrQ : KemTrackDeliverInv C.F K q kEnc(tr))
    (hTrRem : KemTrackDeliverInv C.F K qRem kEnc(tr))
    (hWiresQ : honestWires.length ≤ q) (hWiresRem : honestWires.length ≤ qRem) :
    let hyb : Hop2Hyb Pt := ⟨k, chall, stepOf chall.1⟩
    (StepTrk M q qep k).eval
      (.cons (H_Enc s chall ((st, aux), (tr, honestWires))) (.cons ((e2eSessionCodec ℓ Pt).qenc sq) .nil)) =
      (fun out : ((SmSpec).Range sq × (Gs × Hop2Aux Pt)) × KSess =>
        (lv (smRenc (ℓ := ℓ) (stT := EGhostStT) id sq out.1.1), H_Enc s chall (out.1.2, out.2))) <$>
        (((hop2ImplTrackHalted P_of K Dh encT decT qep s hyb (.inr sq)).run (st, aux)).run (tr, honestWires)) ∧
    (∀ r ∈ support (((hop2ImplTrackHalted P_of K Dh encT decT qep s hyb (.inr sq)).run (st, aux)).run
        (tr, honestWires)),
      SmReachBounded C K (qRem + 1) r.1.2.1 ∧ Hop2AuxBounded (qRem + 1) r.1.2.2 ∧
      KemTrackDeliverInv C.F K (qRem + 1) kEnc(r.2.1) ∧ r.2.2.length ≤ qRem + 1) := by
  intro hyb
  let cfg : ConfigR (GhostState Bytes) (Plain ℓ) Bytes := Cfg
  let runC : Hop2Comp Pt (((unifSpec + SmSpec).Range (.inr sq) × (Gs × Hop2Aux Pt)) × KSess) :=
    ((hop2ImplTrackHalted P_of K Dh encT decT qep s hyb (.inr sq)).run (st, aux)).run (tr, honestWires)
  have hTrWStay : KemTrackDeliverInv C.F K (qRem + 1) kEnc(tr) ∧ honestWires.length ≤ qRem + 1 :=
    ⟨hTrRem.mono (Nat.le_succ _), by bound_solve⟩
  let encSt : (hop2HaltedStTy ℓ Pt).denote :=
    ((s, lv (e2eGsEnc st), hop2AuxEnc (ℓ := ℓ) aux, chall),
      trEnc kEnc(tr), honestWires.map fun wp => (wp.1, partyEnc wp.2))
  have hAfterNone : ∀ (isChall : Bool) (party : Party),
      (SendAfter M q isChall).eval
        (.cons (encSt, (partyToBool party,
          liftVal (Pt := Pt) (t := .opt (.prod (e2eGsTy ℓ) (.prod EPlainT EBV512))) none)) .nil) =
      pure (liftVal (Pt := Pt) (t := EsmRT) (none, (none, none)), encSt) := fun isChall party => by
    simpa only [Option.map, hop2BridgeHaltedEnc, hop2HaltedEnc, hop2FullEnc, kemSessionBridgeToRef,
      liftVal, encSt] using
      hop2SendAfterPreTrackC_eval C K Dh encPt encT decT idA idB lam M hM
        q isChall s chall st aux tr honestWires party none hTrQ (by intro _ _ _ h; cases h)
  have hAfterSome : ∀ (isChall : Bool) (party : Party) (s1 : Gs) (mOut : Plain ℓ)
      (rCoins : BitVec 512) (bad : Bool), st.epMgmt 3 qep party bad = some s1 →
      (SendAfter M q isChall).eval
        (.cons (encSt, (partyToBool party,
          liftVal (Pt := Pt) (t := .opt (.prod (e2eGsTy ℓ) (.prod EPlainT EBV512)))
            (some (e2eGsEnc s1, (mOut, rCoins))))) .nil) =
      (liftM ((((do
        let (tr', hw) ← StateT.lift get
        let tr'' := stepKemFailSend C.F K tr' party rCoins
        if tr''.cand.isSome then do StateT.lift (set ({ tr' with cand := tr''.cand }, hw)); return none
        else do
          let (st', c) := (sessionSchemeU P_of ℓ).send (s1.st party) mOut rCoins
          set (s1.record 3 party st' ⟨⟨party, s1.epoch party, s1.idx party + 1⟩, mOut, c⟩ isChall)
          StateT.lift (set (tr'', (c, party) :: hw)); return some c :
        StateT Gs (StateT KSess ProbComp) (Option Bytes)).run st).run (tr, honestWires)) : ProbComp _) : Hop2Comp Pt _) >>=
        fun z => pure (liftVal (Pt := Pt) (t := EsmRT) (z.1.1, (none, none)),
          ((s, lv (e2eGsEnc z.1.2), hop2AuxEnc aux, chall),
            trEnc kEnc(z.2.1), z.2.2.map fun wp => (wp.1, partyEnc wp.2))) := by
    intro isChall party s1 mOut rCoins bad hep
    obtain ⟨hst1, htr1, hcp1⟩ := epMgmt_preserve_fields hep
    have hpost := hop2SendAfterPreTrackC_eval C K Dh encPt encT decT idA idB lam M hM
      q isChall s chall st aux tr honestWires party (some (s1, (mOut, rCoins))) hTrQ
      (fun _ _ _ hEq => by cases hEq; exact ⟨hst1 ▸ hQ.reach.party party, htr1 ▸ hQ.lists.trans_le,
        hcp1 ▸ hQ.lists.dedupComp_le⟩)
    have hliftSome : liftVal (Pt := Pt) (t := .opt (.prod (e2eGsTy ℓ) (.prod EPlainT EBV512)))
        (some (e2eGsEnc s1, (mOut, rCoins))) = some (lv (e2eGsEnc s1), (mOut, rCoins)) := rfl
    simp only [Option.map, hop2BridgeHaltedEnc, hop2HaltedEnc, hop2FullEnc, kemSessionBridgeToRef] at hpost
    rw [hliftSome, hpost]; simp only [StateT.run_bind, stateT_lift_get_run2, pure_bind]
    by_cases hc : (stepKemFailSend C.F K tr party rCoins).cand.isSome
    · simp only [hc, ↓reduceIte, StateT.run_bind, stateT_lift_set_run2, StateT.run_pure,
        pure_bind, liftM_pure, liftVal]; rfl
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_set,
        stateT_lift_set_run2, StateT.run_pure, pure_bind, liftM_pure, liftVal]; rfl
  change (StepTrk M q qep k).eval
      (.cons (H_Enc s chall ((st, aux), (tr, honestWires))) (.cons (t := smQT) (smQenc sq) .nil)) =
      (fun out => (lv (smRenc (ℓ := ℓ) (stT := EGhostStT) id sq out.1.1),
         H_Enc s chall (out.1.2, out.2))) <$> runC ∧
    (∀ r ∈ support runC, SmReachBounded C K (qRem + 1) r.1.2.1 ∧ Hop2AuxBounded (qRem + 1) r.1.2.2 ∧
      KemTrackDeliverInv C.F K (qRem + 1) kEnc(r.2.1) ∧ r.2.2.length ≤ qRem + 1)
  have hLiftSendInv : ∀ (m : StateT Gs (StateT KSess ProbComp) (Option Bytes))
      (hSmOf : ∀ z ∈ support ((m.run st).run (tr, honestWires)), SmReachBounded C K (qRem + 1) z.1.2)
      (hTrOf : ∀ z ∈ support ((m.run st).run (tr, honestWires)),
        KemTrackDeliverInv C.F K (qRem + 1) kEnc(z.2.1) ∧ z.2.2.length ≤ qRem + 1),
      ∀ r ∈ support (((hop2LiftTrackHalted m).run (st, aux)).run (tr, honestWires)),
        SmReachBounded C K (qRem + 1) r.1.2.1 ∧ Hop2AuxBounded (qRem + 1) r.1.2.2 ∧
        KemTrackDeliverInv C.F K (qRem + 1) kEnc(r.2.1) ∧ r.2.2.length ≤ qRem + 1 := by
    intro m hSmOf hTrOf r hr
    dsimp only [hop2LiftTrackHalted] at hr; rw [StateT.run_mk, StateT.run_mk, mem_support_bind_iff] at hr
    rcases hr with ⟨z, hz, hrEq⟩; supp_norm; subst hrEq
    rw [← liftComp_eq_liftM, support_liftComp] at hz
    exact ⟨hSmOf z hz, hAuxRem.mono (Nat.le_succ qRem), hTrOf z hz⟩
  rcases sq with (((⟨party, m, optR⟩ | ⟨party, m0, m1, optR⟩) | ⟨party, c⟩) | ⟨party, c⟩) | party
  · have hImplTr : runC = (((hop2LiftTrackHalted (transmitRTrackHalted
        C.F K (sessionSchemeU P_of ℓ) 3 qep cfg (party, m, optR))).run (st, aux)).run (tr, honestWires)) := rfl
    rw [hImplTr]; refine ⟨?_, hLiftSendInv _ (fun z hz => ?_) (fun z hz => ?_)⟩
    · dsimp only [hop2StepTrackC, smQenc]
      rw [comp_eval_caseSum]; simp only [Expr.eval, Expr.v1, Env.get]
      rw [comp_eval_bind_ret, comp_eval_bind, hM.embedCoin_eq, compCoinToPrf_eval_eq_liftM, wk1Comp_eval]
      simp only [hstBase, stGs, hop2BridgeHaltedEnc, hop2HaltedEnc, hop2FullEnc, kemSessionBridgeToRef,
        Expr.eval, Expr.v0, Env.get]
      rw [liftCC_eval_eq C K Dh encPt encT decT lam _ _
          (e2eGsEnc st, (partyEnc party, (m, optR))) (by cases party <;> cases optR <;> rfl),
        eval_trPreE2EC C K encT decT qep st party m optR, liftM_hop2_map]
      simp only [hop2LiftTrackHalted, transmitRTrackHalted, StateT.run_mk,
        StateT.run_bind, StateT.run_get, map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
      cases cfg.sendOK st party <;> cases st.win
      all_goals try (
        simp only [Bool.not_false, Bool.not_true, Bool.true_or, Bool.false_or, Bool.false_eq_true,
          ↓reduceIte, liftM_pure, pure_bind]
        rw [comp_eval_bind_ret, wk1Comp_eval]; simp only [Expr.eval, Expr.v2, Expr.v3, Env.get]
        simpa only [smRenc, StateT.run_pure, pure_bind, liftM_pure] using hAfterNone false party)
      simp only [Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
        StateT.run_bind, stateT_lift_prob_run2, pure_bind, bind_assoc, liftM_bind]
      refine bind_congr fun ⟨rCoins, bad⟩ => ?_
      cases hep : st.epMgmt 3 qep party bad with
      | none =>
        simp only [liftM_pure, pure_bind]
        rw [comp_eval_bind_ret, wk1Comp_eval]; simp only [Expr.eval, Expr.v2, Expr.v3, Env.get]
        simpa only [smRenc, StateT.run_pure, pure_bind, liftM_pure] using hAfterNone false party
      | some s1 =>
        simp only [liftM_pure, pure_bind]; rw [comp_eval_bind_ret, wk1Comp_eval]
        simp only [Expr.eval, Expr.v2, Expr.v3, Env.get]
        simpa only [smRenc, StateT.run_bind, bind_assoc, pure_bind] using
          hAfterSome false party s1 m rCoins bad hep
    · rcases transmitRTrackHalted_support C.F K (sessionSchemeU P_of ℓ) 3 qep cfg (party, m, optR)
        st (tr, honestWires) hz with h0 | h1
      · exact h0 ▸ hRem.mono (Nat.le_succ qRem)
      · exact smReachBounded_transmitR C K idA idB ℓ 3 qep qRem s cfg (party, m, optR) hRem h1
    · unfold transmitRTrackHalted at hz
      simp only [StateT.run_bind, StateT.run_get, pure_bind] at hz
      split_ifs at hz
      · simp only [StateT.run_pure] at hz; supp_norm; subst hz; exact hTrWStay
      · simp only [StateT.run_pure] at hz; supp_norm; subst hz; exact hTrWStay
      · simp only [StateT.run_bind, stateT_lift_prob_run2, bind_assoc, pure_bind, mem_support_bind_iff] at hz
        rcases hz with ⟨⟨rCoins, bad⟩, -, hz⟩
        cases hep : st.epMgmt 3 qep party bad with
        | none => simp only [hep, StateT.run_pure] at hz; supp_norm; subst hz; exact hTrWStay
        | some s1 => simp only [hep] at hz; exact sendStepTrW_inv C K idA idB hTrRem hWiresRem hz
  · have hImplCh : runC = (((hop2LiftTrackHalted (challRTrackHalted
        C.F K (sessionSchemeU P_of ℓ) 3 qep cfg (party, m0, m1, optR))).run (st, aux)).run (tr, honestWires)) := rfl
    rw [hImplCh]; refine ⟨?_, hLiftSendInv _ (fun z hz => ?_) (fun z hz => ?_)⟩
    · dsimp only [hop2StepTrackC, smQenc]
      repeat (rw [comp_eval_caseSum]; simp only [Expr.eval, Expr.v0, Expr.v1, Env.get])
      rw [comp_eval_bind_ret, comp_eval_bind, hM.embedCoin_eq, compCoinToPrf_eval_eq_liftM, wk1Comp_eval]
      simp only [hstBase, stGs, hop2BridgeHaltedEnc, hop2HaltedEnc, hop2FullEnc, kemSessionBridgeToRef,
        Expr.eval, Expr.v2, Env.get]
      rw [liftCC_eval_eq C K Dh encPt encT decT lam _ _
          (e2eGsEnc st, (partyEnc party, (m0, (m1, optR)))) (by cases party <;> cases optR <;> rfl),
        eval_chPreE2EC C K encT decT qep st party m0 m1 optR, liftM_hop2_map]
      simp only [hop2LiftTrackHalted, challRTrackHalted, StateT.run_mk,
        StateT.run_bind, StateT.run_get, map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
      cases cfg.sendOK st party <;> cases st.win
      all_goals try (
        simp only [Bool.not_false, Bool.not_true, Bool.true_or, Bool.false_or, Bool.false_eq_true,
          ↓reduceIte, liftM_pure, pure_bind]
        rw [comp_eval_bind_ret, wk1Comp_eval]; simp only [Expr.eval, Expr.v4, Env.get]
        simpa only [smRenc, StateT.run_pure, pure_bind, liftM_pure] using hAfterNone true party)
      simp only [Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
        StateT.run_bind, stateT_lift_prob_run2, pure_bind, bind_assoc, liftM_bind]
      refine bind_congr fun ⟨rCoins, bad⟩ => ?_
      cases hep : st.epMgmt 3 qep party bad with
      | none =>
        simp only [liftM_pure, pure_bind]
        rw [comp_eval_bind_ret, wk1Comp_eval]; simp only [Expr.eval, Expr.v4, Env.get]
        simpa only [smRenc, StateT.run_pure, pure_bind, liftM_pure] using hAfterNone true party
      | some s1 =>
        have hca : (Cfg : ConfigR (GhostState Bytes) (Plain ℓ) Bytes).base.challAllowedIn (s1.epoch party) = true := rfl
        have hcm : (Cfg : ConfigR (GhostState Bytes) (Plain ℓ) Bytes).base.challMsg (s1.epoch party) = none := rfl
        simp only [cfg, hca, Bool.not_true, Bool.or_false, hcm, Option.getD_none]
        cases s1.safeCh 3 party
        · simp only [Bool.not_false, ↓reduceIte, liftM_pure, pure_bind]
          rw [comp_eval_bind_ret, wk1Comp_eval]; simp only [Expr.eval, Expr.v4, Env.get]
          simpa only [smRenc, StateT.run_pure, pure_bind, liftM_pure] using hAfterNone true party
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, liftM_pure, pure_bind]
          rw [comp_eval_bind_ret, wk1Comp_eval]; simp only [Expr.eval, Expr.v4, Env.get]
          simpa only [smRenc, StateT.run_bind, bind_assoc, pure_bind] using
            hAfterSome true party s1 (if st.b then m1 else m0) rCoins bad hep
    · rcases challRTrackHalted_support C.F K (sessionSchemeU P_of ℓ) 3 qep cfg (party, m0, m1, optR)
        st (tr, honestWires) hz with h0 | h1
      · exact h0 ▸ hRem.mono (Nat.le_succ qRem)
      · exact smReachBounded_challR C K idA idB ℓ 3 qep qRem s cfg (party, m0, m1, optR) hRem h1
    · unfold challRTrackHalted at hz
      simp only [StateT.run_bind, StateT.run_get, pure_bind] at hz
      cases hok : cfg.sendOK st party <;> cases hwin : st.win
      all_goals try (simp only [hok, hwin, Bool.not_false, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte, StateT.run_pure] at hz; supp_norm; subst hz; exact hTrWStay)
      simp only [hok, hwin, Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind,
        stateT_lift_prob_run2, bind_assoc, pure_bind, mem_support_bind_iff] at hz
      rcases hz with ⟨⟨rCoins, bad⟩, -, hz⟩
      cases hep : st.epMgmt 3 qep party bad with
      | none => simp only [hep, StateT.run_pure] at hz; supp_norm; subst hz; exact hTrWStay
      | some s1 =>
        simp only [hep, show cfg.base.challAllowedIn (s1.epoch party) = true from rfl,
          Bool.not_true, Bool.or_false] at hz
        cases hsafe : s1.safeCh 3 party
        · simp only [hsafe, Bool.not_false, ↓reduceIte, StateT.run_pure] at hz; supp_norm; subst hz; exact hTrWStay
        · simp only [hsafe, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hz
          exact sendStepTrW_inv C K idA idB hTrRem hWiresRem hz
  · have hdl := hop2DlArmC_eval_and_inv C K Dh encPt encT decT idA idB lam M hM q qRem k s chall
      st aux party c hQ hRem hAuxQ hAuxRem
    have hImplDl : runC = ((fun rs => (rs, updateKemFailOnDeliver C.F K (tr, honestWires) (party, c) rs.1)) <$>
        (hop2Deliver P_of Dh encT decT s hyb (party, c)).run (st, aux)) :=
      hop2DeliverTrackHalted_run P_of K Dh encT decT s hyb (party, c) (st, aux) (tr, honestWires)
    rw [hImplDl]
    have hFindEq : List.findIdx? (fun wp : Bytes × Party =>
        @BEq.beq Bytes instBEqOfDecidableEq wp.1 c && wp.2 == party.other) honestWires.reverse =
        honestWires.reverse.findIdx? (fun wp => wp.1 == c && wp.2 == party.other) := by
      congr 1; ext ⟨w, _⟩
      rw [show @BEq.beq Bytes instBEqOfDecidableEq w c = (w == c) from Bool.eq_iff_iff.mpr (by simp)]
    refine ⟨?_, fun r hr => ?_⟩
    · dsimp only [hop2StepTrackC, smQenc, smRenc]
      repeat (rw [comp_eval_caseSum]; simp only [Expr.eval, Expr.v0, Expr.v1, Env.get])
      rw [comp_eval_bind_ret]
      have hpBool : partyToBool party = partyEnc party := by cases party <;> rfl
      rw [eval_findHonestWireIdxE C K Dh encPt encT decT lam q
        (H_Wires .v3) (.fst (.var .zero)) (.snd (.var .zero)) _
        honestWires party c rfl (by exact hpBool) rfl hWiresQ, comp_eval_bind_ret, comp_eval_bind, wk1Comp_eval]
      simp only [hstBase, hop2BridgeHaltedEnc, hop2HaltedEnc, kemSessionBridgeToRef,
        Expr.eval, Expr.v4, Env.get, hpBool]
      rw [hdl.1]; simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
      refine bind_congr fun ⟨rr?, _⟩ => ?_
      rw [comp_eval_ret]; simp only [pair_eval, hstMk, hstWires]
      rw [kemOnDeliverPostAtomicE_eval (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) q (.fst .v3) .v2 (.fst (.snd (.fst (.var .zero))))
        (H_Tr .v6) _ party (honestWires.reverse.findIdx? (fun wp => wp.1 == c && wp.2 == party.other))
        rr? (bRef tr) rfl rfl (by rcases rr? with _ | (_ | ⟨_, _, _ | _⟩) <;> rfl) rfl hTrQ]
      simp only [Expr.eval, Expr.v6, Env.get]; congr 1
      unfold updateKemFailOnDeliver; dsimp only; rw [hFindEq]
      rcases rr? with _ | (_ | ⟨_, _, _⟩)
      · rfl
      · rfl
      · cases honestWires.reverse.findIdx? (fun wp => wp.1 == c && wp.2 == party.other) with
        | none => rfl | some _ => dsimp only; rw [kemBridgeToRef_stepDeliver]; rfl
    · rw [support_map, Set.mem_image] at hr; rcases hr with ⟨rs, hrs, rfl⟩; obtain ⟨hSm, hAux⟩ := hdl.2 rs hrs
      refine ⟨hSm, hAux, ?_, by unfold updateKemFailOnDeliver; split <;> bound_solve⟩
      unfold updateKemFailOnDeliver; dsimp only; rw [hFindEq]
      rcases rs.1 with _ | (_ | ⟨_, _, _⟩)
      · exact hTrRem.mono (Nat.le_succ qRem)
      · exact hTrRem.mono (Nat.le_succ qRem)
      · cases honestWires.reverse.findIdx? (fun wp => wp.1 == c && wp.2 == party.other) with
        | none => exact hTrRem.mono (Nat.le_succ qRem)
        | some j =>
          dsimp only; rw [kemBridgeToRef_stepDeliver]
          exact (kemTrackDeliverInv_step C.F K qRem (bRef tr) party j hTrRem).mono (Nat.le_succ qRem)
  · have hij := hop2IjArmC_eval_and_inv C K Dh encPt encT decT idA idB lam M hM q qRem qep k s chall
      st aux party c hQ hRem hAuxQ hAuxRem
    have hImplIj : runC = (((liftHop2NoTrackM (Pt := Pt) (ℓ := ℓ) (F := C.F)
        (hop2Inject P_of Dh encT decT qep s hyb (party, c))).run (st, aux)).run
        (tr, honestWires)) := rfl
    rw [hImplIj, liftHop2NoTrackM_run]; refine ⟨?_, fun r hr => ?_⟩
    · dsimp only [hop2StepTrackC, smQenc, smRenc]
      repeat (rw [comp_eval_caseSum]; simp only [Expr.eval, Expr.v0, Expr.v1, Env.get])
      rw [comp_eval_bind_ret, comp_eval_bind, wk1Comp_eval]
      have hpBool : partyToBool party = partyEnc party := by cases party <;> rfl
      simp only [hstBase, hstSessionTr, hop2BridgeHaltedEnc, hop2HaltedEnc, kemSessionBridgeToRef,
        Expr.eval, Expr.v4, Env.get, hpBool]
      rw [hij.1]; simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind, comp_eval_ret]
      exact bind_congr fun _ => by simp only [Expr.eval, Expr.v6, Env.get]
    · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr
      rcases hr with ⟨rs, hrs, rfl⟩
      obtain ⟨hSm, hAux⟩ := hij.2 rs hrs; exact ⟨hSm, hAux, hTrWStay.1, hTrWStay.2⟩
  · have hImplCr : runC = (((liftHop2NoTrackM (Pt := Pt) (ℓ := ℓ) (F := C.F)
        (hop2Lift (corrR Cfg party))).run (st, aux)).run (tr, honestWires)) := rfl
    rw [hImplCr, liftHop2NoTrackM_run]; refine ⟨?_, fun r hr => ?_⟩
    · dsimp only [hop2StepTrackC, smQenc]
      repeat (rw [comp_eval_caseSum]; simp only [Expr.eval, Expr.v0, Expr.v1, Env.get])
      rw [comp_eval_bind_ret, comp_eval_bind, hM.embedCoin_eq, compCoinToPrf_eval_eq_liftM, wk1Comp_eval]
      let tCr : Ty ESig := .prod (e2eGsTy ℓ) .bool; let argCr : tCr.denote := (e2eGsEnc st, partyEnc party)
      simp only [hstBase, hstSessionTr, stS, stGs, stAux, stChall, stMk,
        hop2BridgeHaltedEnc, hop2HaltedEnc, kemSessionBridgeToRef, hop2FullEnc, Expr.eval, Expr.v4, Env.get]
      rw [liftCC_eval_eq C K Dh encPt encT decT lam
        (drCrArmC (I := coinE2EIface CoinI) (P := zeroPqxdhPrims) (C := C) (K := K)
          (decT := decT) (encT := encT) q (.fst (.var .zero) : Expr EOps [tCr] (e2eGsTy ℓ)) (.snd (.var .zero)))
        _ argCr (by dsimp only [argCr]; cases party <;> rfl)]
      have hcr := drCrArmC_eval (I := coinE2EIface CoinI) (P := zeroPqxdhPrims) (C := C) (K := K)
        (decT := decT) (encT := encT) q (.fst .v0 : Expr EOps [tCr] (e2eGsTy ℓ)) (.snd .v0)
        (.cons argCr .nil) st party hQ.lists rfl rfl
      dsimp only [Expr.v0] at hcr
      rw [hcr, coinE2E_coinOnly_liftP (ℓ := ℓ) (Pt := Pt), liftM_hop2_map, liftM_hop2_map]
      simp only [hop2Lift, StateT.run_mk, map_eq_bind_pure_comp, Function.comp_def, bind_assoc,
        pure_bind, comp_eval_ret, Prod.map, smRenc]
      exact bind_congr fun ⟨st?, _⟩ =>
        congrArg pure (by cases st? <;> simp only [Expr.eval, Expr.v6, Env.get] <;> rfl)
    · simp only [hop2Lift, StateT.run_mk, bind_assoc, pure_bind,
        mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr
      rcases hr with ⟨⟨_, gs'⟩, hgs', rfl⟩
      rw [← liftComp_eq_liftM, support_liftComp] at hgs'
      exact ⟨smReachBounded_corrR C K ℓ qRem cfg party hRem hgs', hAuxRem.mono (Nat.le_succ qRem),
        hTrWStay.1, hTrWStay.2⟩

end StepEval

end Computational.Proofs.Game.PromotedCostedReds.HaltedSpkHop2Eval
