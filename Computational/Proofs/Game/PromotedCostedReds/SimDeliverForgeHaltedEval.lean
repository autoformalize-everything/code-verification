/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHaltedBase
import Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvSameKept
import Computational.Proofs.E2E.Dsl.SpqrSimChain

/-!
# Operational `.eval` Proofs for `SimDeliverForgeHalted`

Proves forward-encoding `.eval` agreement (`dfHaltedEnc`) for the braid send step and
`dfSendStepHaltedC`.-/

public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHaltedEval

open OracleSpec OracleComp
open _root_.ReductionDsl (Ops Iface Ty Expr Comp Env
  atomicSig atomicSessionOps fig8SmIfaceDF SMTagDF PlainT BV256 BV512 U32 U64 B
  lpubT lpubV fig8CtT fig8CtV fig8CtOfV partyToBool boolToParty)
open _root_.CryptoGames (Party)
open _root_.CryptoGames.Ratchet (keyToBytesVec32)
open _root_.CryptoGames.CBC (Plain)
open _root_.CryptoGames.CKA (DHFun)
open _root_.CryptoGames.SM (partyEnc pGet pSet noBobSendInEpoch0)
open _root_.CryptoGames.SM.Construction.DeliverForge
  (AdversaryCompDF transmitQueryDF challQueryDF)
open _root_.CryptoGames.Ratchet.LibsignalInst (LibsignalMsgPublicPart)
open _root_.CryptoGames.Ratchet.LibsignalSim
  (Fig8St Fig8C kemTrackEnc mkPub SimKemFailTrack SimBraidSt simStepKemFailSend)
open _root_.CryptoGames.Ratchet.LibsignalSimC (LibsignalToModularSchemeSimState)
open _root_.CryptoGames.LibsignalSession (Crypto ShaCompress IdentityKey PublicKey)
open _root_.CryptoGames.LibsignalSM.Proofs.Refinement (KemFailTrackState stepKemFailSend)
open _root_.CryptoVerification.LibsignalSpqrV1 (MlKem V1State coinBytes coinBytes_length
  spqrV1SessionUniformCoins)
open _root_.CryptoVerification.SpqrV1Sync.SendTotal (BOkTight)
open _root_.CryptoVerification.E2E (Bytes paramsV1)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8State
  (sOpSpqr eval_eLet mWin mEpoch mIdx mSafeChE mSafeChE_eval mEpMgmtE mEpMgmtE_eval
   mNoBobEpoch0E mNoBobEpoch0E_eval ssMir ssPq ssPn ssUnackA ssStopped scBase)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8LoopAndCost (simMirT simMirEnc)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8WireSnap
  (optBytesLitE optBytesLitE_eval mkPubAtomicC_eval)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8SanCoupling (SanSnapExtra)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeSanOracle
  (dfFullT dfFullEnc dfFullDec)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepSendCorrCost
  (dfOrE dfIsSomeE dfNatNeE dfSmRNoneE dfIdxPredU32E)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepSendCorr
  (dfOrE_eval dfIsSomeE_eval dfNatNeE_eval dfIdxPredU32E_eval dfPostSendStateE_eval_enc)
open Computational.Proofs.Game.PromotedCostedReds.KemFailRedInit
  (kemCoinsT kemTrackT kemTrackAtomicEnc)
open Computational.Proofs.Game.PromotedCostedReds.KemFailRedSendCorrSub
  (boolEqE trE_e trE_c trE_st trE_sentB trE_sendCtr trE_cand trMk
   ekSideIsAE isKeysUnsampledV1E_eval isHeaderReceivedV1E_eval
   encRandBvAtomicE nextKemCoinsAtomicE stepPostKemSendE)
open Computational.Proofs.Game.PromotedCostedReds.KemFailBadHalted
  (honestExchangeFailsPolyC honestExchangeFailsPolyC_eval)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHaltedBase
  (dfHaltedT nextKemCandPolyC stepKemFailSendPolyC dfDrawRqC dfDrawRcOptC
   dfSendHaltedInpT dfSendStepHaltedC semSendTrackHalted)

@[expose] def dfHaltedEnc {ℓ : ℕ} {Pt : Type} {F : ShaCompress}
    (st : (LibsignalToModularSchemeSimState Bytes Pt ℓ × List (Fig8C Pt)) ×
      KemFailTrackState F) :
    (dfHaltedT ℓ Pt).denote :=
  (dfFullEnc st.1, kemTrackAtomicEnc (ℓ := ℓ) (Pt := Pt) (kemTrackEnc st.2))

theorem partyToBool_eq_partyEnc (Q : Party) :
    partyToBool Q = partyEnc Q := by cases Q <;> rfl

private theorem fig8CtV_fig8CtOfV {ℓ : ℕ} {Pt : Type}
    (v : (fig8CtT (ℓ := ℓ) (Pt := Pt)).denote) :
    fig8CtV (ℓ := ℓ) (Pt := Pt) (fig8CtOfV v) = v := by
  rcases v with ⟨h, n, ws, sv⟩
  simp [fig8CtV, fig8CtOfV, _root_.ReductionDsl.lctV, _root_.ReductionDsl.lctOfV,
    _root_.ReductionDsl.wireSaltCtV, _root_.ReductionDsl.wireSaltCtOfV,
    Computational.Proofs.ReductionDsl.Fig8Atomic.salt32V_salt32OfV]

theorem dfFullEnc_dfFullDec {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (v : (dfFullT ℓ Pt).denote) :
    dfFullEnc (dfFullDec v) = v := by
  rcases v with ⟨s, ex⟩
  exact Prod.ext (SimFig8StepRecvSameKept.simFullEnc_simFullDec s)
    (by simp only [List.map_map, show (fig8CtV (ℓ := ℓ) (Pt := Pt) ∘ fig8CtOfV) = id from
          funext fig8CtV_fig8CtOfV, List.map_id])

private theorem dfIface_liftP_eq {ℓ : ℕ} {Pt : Type} [SampleableType Pt] {α : Type} (p : ProbComp α) :
    (fig8SmIfaceDF ℓ Pt).liftP p =
      (liftM p : AdversaryCompDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ)
        (BitVec 256) (Fig8C Pt) α) := rfl

private theorem advDF_bind_congr {ℓ : ℕ} {Pt α β : Type}
    {mx my : AdversaryCompDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt) α}
    {f g : α → AdversaryCompDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt) β}
    (hxy : mx = my) (hfg : ∀ a, f a = g a) : (mx >>= f) = (my >>= g) := by
  rw [hxy, funext hfg]

/-! ## Braid send step `.eval` -/

section TrackerSendEval

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ℓ : ℕ} {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

local notation "ASig" => atomicSig ℓ Pt
local notation "AOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam

private theorem encRandBvAtomicE_eval_local {Γ : List (Ty ASig)} (rqE : Expr AOps Γ BV512)
    (ρ : Env Γ) (rq : BitVec 512) (hrq : rqE.eval ρ = rq) :
    (encRandBvAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) rqE).eval ρ =
      _root_.ReductionDsl.bytesToWordLE 256 (CryptoGames.Ratchet.LibsignalSim.simEncRandOf rq).toList := by
  simp only [encRandBvAtomicE, hrq, SimFig8State.eval_sOpPure,
    _root_.ReductionDsl.AtomicPureOp.eval, CryptoGames.Ratchet.LibsignalSim.simEncRandOf]
  have h1 := SimFig8LoopAndCost.keyToBytes32_bytesToKey32 ((coinBytes rq).take 32)
    (by simp [coinBytes_length])
  exact (KemFailRedLoopAndCost.bytesToWordLE256_keyToBytes32 _).symm.trans
    (congrArg (_root_.ReductionDsl.bytesToWordLE 256) h1)

private theorem spqrBraidSendEval_of_bOkTight_local (st : SimBraidSt C.F) (hbok : BOkTight st)
    (coins : BitVec 512) :
    (_root_.ReductionDsl.spqrBraidSendEval (ℓ := ℓ) (Pt := Pt) C.F K
        (V1State.encodeRaw st.into_pb) coins).2 =
      match st.send K (coinBytes coins) with
      | .error _ => none
      | .ok (sOut, _) =>
        some (V1State.encodeRaw sOut.state.into_pb, (sOut.msg.epoch,
          (sOut.key.map (fun es => (es.epoch, CryptoGames.HKDF.bytesToKey32 es.secret)),
           _root_.ReductionDsl.spqrMsgPayloadSuffix sOut.msg))) := by
  have h := Computational.Proofs.E2E.Dsl.SpqrSimChain.spqrBraidSendEval_of_bOkTight
    (ℓ := ℓ) C.F K st hbok coins
  change (Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.spqrBraidSendEval
    (ℓ := ℓ) C.F K (V1State.encodeRaw st.into_pb) coins).2 = _
  rw [h]; rcases st.send K (coinBytes coins) with ⟨err⟩ | ⟨out, _⟩
  · cases err <;> rfl
  · rfl

private theorem eval_pGet_party_local {Γ : List (Ty ASig)} {t : Ty ASig}
    (pE : Expr AOps Γ (.prod t t)) (qE : Expr AOps Γ .bool) (ρ : Env Γ)
    (f : Party → t.denote) (Q : Party)
    (hp : pE.eval ρ = (f .A, f .B)) (hq : qE.eval ρ = partyToBool Q) :
    (pGet pE qE).eval ρ = f Q := by
  cases Q <;> simp [pGet, Expr.eval, Expr.v0, hp, hq, partyToBool]

private theorem nextKemCoinsAtomicE_eval_local {Γ : List (Ty ASig)}
    (cE : Expr AOps Γ (kemCoinsT ℓ Pt)) (v1QE : Expr AOps Γ (B 32)) (rqE : Expr AOps Γ BV512)
    (ρ : Env Γ) (c : CryptoGames.Ratchet.LibsignalSim.SimKemCoins) (stQ : SimBraidSt C.F)
    (rq : BitVec 512)
    (hc : cE.eval ρ = KemFailRedInit.kemCoinsAtomicEnc c)
    (hv1 : v1QE.eval ρ = V1State.encodeRaw stQ.into_pb) (hrq : rqE.eval ρ = rq) :
    (nextKemCoinsAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) cE v1QE rqE).eval ρ =
      KemFailRedInit.kemCoinsAtomicEnc
        (CryptoGames.Ratchet.LibsignalSim.simNextKemCoins C.F c stQ (coinBytes rq)) := by
  simp only [nextKemCoinsAtomicE, SimFig8State.eval_eLet, Expr.eval, hc, hv1, hrq]
  rcases c with _ | ⟨s⟩ | ⟨s, r⟩
  · simp only [KemFailRedInit.kemCoinsAtomicEnc, Expr.eval, Expr.v0, Expr.v1, Env.get]
    rw [isKeysUnsampledV1E_eval _ _ stQ (by simp [Expr.eval])]
    cases stQ <;> simp [CryptoGames.Ratchet.LibsignalSim.simNextKemCoins, coinBytes_length,
      List.take_of_length_le, KemFailRedLoopAndCost.bytesToWordLE512_coinBytes]
  · simp only [KemFailRedInit.kemCoinsAtomicEnc, Expr.eval, Expr.v0, Expr.v2, Env.get]
    rw [isHeaderReceivedV1E_eval _ _ stQ (by simp [Expr.eval])]
    cases stQ <;> simp [CryptoGames.Ratchet.LibsignalSim.simNextKemCoins, coinBytes_length]
    exact encRandBvAtomicE_eval_local _ _ rq (by simp [Expr.eval])
  · simp only [KemFailRedInit.kemCoinsAtomicEnc, Expr.eval, Expr.v0, Env.get]
    cases stQ <;> simp [CryptoGames.Ratchet.LibsignalSim.simNextKemCoins]

private def simNextKemCand (tr : SimKemFailTrack C.F) (Q : Party) (r : BitVec 512) :
    Option (CryptoGames.Ratchet.LibsignalSim.SimKemSeed ×
      CryptoGames.Ratchet.LibsignalSim.SimKemEncRand) :=
  match tr.cand with
  | some p => some p
  | none =>
    if CryptoGames.Ratchet.LibsignalSim.simEkSideIsA tr.e != (Q == .A) then
      match tr.c, tr.st Q with
      | .seed s, .headerReceived _ =>
        if K.honestExchangeFails s (CryptoGames.Ratchet.LibsignalSim.simEncRandOf r)
        then some (s, CryptoGames.Ratchet.LibsignalSim.simEncRandOf r) else none
      | _, _ => none
    else none

private theorem nextKemCandPolyC_eval {ι : Type} {T : OracleSpec ι} {I : Iface ASig T}
    {Γ : List (Ty ASig)} (trE : Expr AOps Γ (kemTrackT ℓ Pt))
    (qBE : Expr AOps Γ .bool) (rqE : Expr AOps Γ BV512) (ρ : Env Γ)
    (tr : SimKemFailTrack C.F) (Q : Party) (rq : BitVec 512)
    (htr : trE.eval ρ = kemTrackAtomicEnc tr) (hqB : qBE.eval ρ = partyToBool Q)
    (hrq : rqE.eval ρ = rq) :
    (nextKemCandPolyC (I := I) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) trE qBE rqE).eval ρ =
      pure ((simNextKemCand (C := C) (K := K) tr Q rq).map
        KemFailRedLoopAndCost.kemCandVecToBv) := by
  simp only [nextKemCandPolyC, Comp.eval, Expr.eval, htr, hqB, hrq, pure_bind]
  set p0 : (Ty.prod (kemTrackT ℓ Pt) (Ty.prod .bool BV512)).denote :=
    (kemTrackAtomicEnc tr, (partyToBool Q, rq))
  rcases hCand : tr.cand with _ | candVal
  · have hCandE : (trE_cand (O' := AOps) (.fst .v0)).eval (.cons p0 ρ) = none := by
      simp [trE_cand, p0, kemTrackAtomicEnc, hCand, Expr.eval, Expr.v0]
    simp only [hCandE, simNextKemCand, hCand]
    have hv1Q : (pGet (trE_st (O' := AOps) (.fst .v0)) (.fst (.snd .v0))).eval (.cons p0 ρ) =
        V1State.encodeRaw (tr.st Q).into_pb :=
      eval_pGet_party_local (t := B 32) _ _ _ (fun P => V1State.encodeRaw (tr.st P).into_pb) Q
        (by simp [trE_st, p0, kemTrackAtomicEnc, Expr.eval, Expr.v0])
        (by simp [p0, Expr.eval, Expr.v0])
    have hEkEq : (boolEqE (ekSideIsAE (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) (trE_e (.fst .v0)))
        (.fst (.snd .v0))).eval (.cons p0 ρ) =
        (CryptoGames.Ratchet.LibsignalSim.simEkSideIsA tr.e != (Q == .A)) := by
      simp only [boolEqE, ekSideIsAE, trE_e, p0, kemTrackAtomicEnc, Expr.eval, Expr.v0, Env.get,
        SimFig8State.eval_sOpPure, _root_.ReductionDsl.AtomicPureOp.eval,
        CryptoGames.Ratchet.LibsignalSim.simEkSideIsA]
      cases Q <;> cases decide (tr.e.toNat % 2 = 1) <;> rfl
    simp only [hEkEq, isHeaderReceivedV1E_eval _ _ (tr.st Q) hv1Q]
    cases hSide : (CryptoGames.Ratchet.LibsignalSim.simEkSideIsA tr.e != (Q == .A))
    · simp
    · simp only [Bool.true_and, ↓reduceIte]; generalize tr.st Q = stQ at hv1Q ⊢
      rcases stQ with _ | _ | _ | _ | _ | _ | _ | hdrSt | _ | _ | _ | _ <;>
        try (rcases tr.c with _ | _ | _ <;> (simp; done))
      rcases hC : tr.c with _ | ⟨s⟩ | ⟨s, r0⟩
      · simp [trE_c, p0, kemTrackAtomicEnc, hC, KemFailRedInit.kemCoinsAtomicEnc, Expr.eval, Expr.v0]
      · set sBv : (BV512 (ℓ := ℓ) (Pt := Pt)).denote :=
          _root_.ReductionDsl.bytesToWordLE 512 s.toList
        set sInl : (Ty.sum (S := ASig) BV512 (.prod BV512 BV256)).denote := Sum.inl sBv
        have hTrC : (trE_c (O' := AOps) (.fst .v0)).eval (.cons p0 ρ) = Sum.inr sInl := by
          simp [trE_c, p0, kemTrackAtomicEnc, hC, KemFailRedInit.kemCoinsAtomicEnc,
            sInl, sBv, Expr.eval, Expr.v0]
        simp only [hTrC, show (Expr.v0 : Expr AOps _ _).eval (.cons sInl (.cons p0 ρ)) =
          Sum.inl sBv by simp [sInl, Expr.eval, Expr.v0]]
        have hHef : (honestExchangeFailsPolyC (I := I) (C := C) (K := K) (Dh := Dh)
            (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) .v0
            (encRandBvAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
              (decT := decT) (lam := lam) (.snd (.snd .v2)))).eval
            (.cons sBv (.cons sInl (.cons p0 ρ))) =
            pure (K.honestExchangeFails s (CryptoGames.Ratchet.LibsignalSim.simEncRandOf rq)) := by
          rw [honestExchangeFailsPolyC_eval _ _ _ sBv
              (_root_.ReductionDsl.bytesToWordLE 256
                (CryptoGames.Ratchet.LibsignalSim.simEncRandOf rq).toList)
              (by simp [Expr.eval, Expr.v0])
              (encRandBvAtomicE_eval_local _ _ rq (by simp [p0, Expr.eval, Expr.v2])),
            show (⟨coinBytes sBv, coinBytes_length _⟩ : List.Vector (BitVec 8) 64) = s from
              Subtype.ext (KemFailRedLoopAndCost.coinBytes_bytesToWordLE512 s.toList s.2),
            show keyToBytesVec32 (_root_.ReductionDsl.bytesToWordLE 256
                (CryptoGames.Ratchet.LibsignalSim.simEncRandOf rq).toList) =
              CryptoGames.Ratchet.LibsignalSim.simEncRandOf rq from
              Subtype.ext (KemFailRedLoopAndCost.keyToBytes32_bytesToWordLE256 _
                (CryptoGames.Ratchet.LibsignalSim.simEncRandOf rq).2)]
        rw [hHef, pure_bind]
        have hRand3 (b : Ty.bool.denote) :
            (encRandBvAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
              (decT := decT) (lam := lam) (.snd (.snd .v3))).eval
              (.cons b (.cons sBv (.cons sInl (.cons p0 ρ)))) =
            _root_.ReductionDsl.bytesToWordLE 256
              (CryptoGames.Ratchet.LibsignalSim.simEncRandOf rq).toList :=
          encRandBvAtomicE_eval_local _ _ rq (by simp [p0, Expr.eval, Expr.v3])
        cases K.honestExchangeFails s (CryptoGames.Ratchet.LibsignalSim.simEncRandOf rq) <;>
          simp [sBv, Expr.eval, Expr.v0, Expr.v1, hRand3, KemFailRedLoopAndCost.kemCandVecToBv]
      · simp [trE_c, p0, kemTrackAtomicEnc, hC, KemFailRedInit.kemCoinsAtomicEnc, Expr.eval, Expr.v0]
  · simp [trE_cand, p0, kemTrackAtomicEnc, hCand, simNextKemCand, Expr.eval, Expr.v0]

private theorem simStepKemFailSend_eq_local (tr : SimKemFailTrack C.F) (Q : Party) (r : BitVec 512) :
    simStepKemFailSend C.F K tr Q r =
      let cand' := simNextKemCand (C := C) (K := K) tr Q r; let tape := coinBytes r
      match (tr.st Q).send K tape with
      | .ok (out, _) =>
        let E := out.msg.epoch.toNat - 1; let n := tr.sendCtr Q E
        { tr with
          c := CryptoGames.Ratchet.LibsignalSim.simNextKemCoins C.F tr.c (tr.st Q) tape
          st := Function.update tr.st Q out.state
          sentB := tr.sentB ++ [(out.msg, BitVec.ofNat 32 (n + 1))]
          sendCtr := Function.update tr.sendCtr Q (Function.update (tr.sendCtr Q) E (n + 1))
          cand := cand' }
      | .error _ => { tr with cand := cand' } := by
  simp only [simStepKemFailSend, simNextKemCand]
  rcases (tr.st Q).send K (coinBytes r) with _ | ⟨out, _⟩ <;>
    (dsimp only; congr 1; rcases tr.cand with _ | _
     · by_cases hS : (CryptoGames.Ratchet.LibsignalSim.simEkSideIsA tr.e != (Q == .A)) = true
       · simp only [hS, ↓reduceIte]; rcases tr.c with _ | _ | _ <;> rcases tr.st Q <;> rfl
       · simp [hS]
     · rfl)

theorem stepKemFailSendPolyC_eval (q : ℕ) {ι : Type} {T : OracleSpec ι} {I : Iface ASig T}
    {Γ : List (Ty ASig)} (trE : Expr AOps Γ (kemTrackT ℓ Pt)) (qBE : Expr AOps Γ .bool)
    (rqE : Expr AOps Γ BV512) (ρ : Env Γ) (tr : KemFailTrackState C.F) (Q : Party)
    (rq : BitVec 512)
    (htr : trE.eval ρ = kemTrackAtomicEnc (kemTrackEnc tr)) (hqB : qBE.eval ρ = partyToBool Q)
    (hrq : rqE.eval ρ = rq) (hBOk : BOkTight (tr.st Q)) (hSentLen : tr.sentB.length ≤ q) :
    (stepKemFailSendPolyC q (I := I) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) trE qBE rqE).eval ρ =
      let tr' := stepKemFailSend C.F K tr Q rq
      pure (kemTrackAtomicEnc (kemTrackEnc tr'),
            kemTrackAtomicEnc (kemTrackEnc { tr with cand := tr'.cand })) := by
  set sTr := kemTrackEnc tr
  have hBOk' : BOkTight (sTr.st Q) := by simpa [sTr, kemTrackEnc] using hBOk
  have hSentLen' : sTr.sentB.length ≤ q := by simpa [sTr, kemTrackEnc] using hSentLen
  simp only [stepKemFailSendPolyC, Comp.eval, Expr.eval, htr, hqB, hrq, pure_bind]
  set p0 : (Ty.prod (kemTrackT ℓ Pt) (Ty.prod .bool BV512)).denote :=
    (kemTrackAtomicEnc sTr, (partyToBool Q, rq))
  rw [nextKemCandPolyC_eval _ _ _ (.cons p0 ρ) sTr Q rq
    (by simp [p0, Expr.eval, Expr.v0]) (by simp [p0, Expr.eval, Expr.v0])
    (by simp [p0, Expr.eval, Expr.v0]), pure_bind]
  set cand' := simNextKemCand (C := C) (K := K) sTr Q rq
  set candBvD : (Ty.opt (Ty.prod (S := ASig) BV512 BV256)).denote :=
    cand'.map KemFailRedLoopAndCost.kemCandVecToBv
  set ρ0 := Env.cons candBvD (.cons p0 ρ)
  set pPost : (Ty.prod (kemTrackT ℓ Pt) (Ty.prod .bool (Ty.prod BV512 (.opt (.prod BV512 BV256))))).denote :=
    (kemTrackAtomicEnc sTr, (partyToBool Q, (rq, candBvD)))
  simp only [stepPostKemSendE, SimFig8State.eval_eLet]
  rw [show (Expr.pair (O := AOps) (.fst .v1) (.pair (.fst (.snd .v1))
      (.pair (.snd (.snd .v1)) .v0))).eval ρ0 = pPost by
    simp [ρ0, p0, pPost, Expr.eval, Expr.v0, Expr.v1]]
  have hv1Q : (pGet (trE_st (O' := AOps) (.fst .v0)) (.fst (.snd .v0))).eval (.cons pPost ρ0) =
      V1State.encodeRaw (sTr.st Q).into_pb :=
    eval_pGet_party_local (t := B 32) _ _ _ (fun P => V1State.encodeRaw (sTr.st P).into_pb) Q
      (by simp [trE_st, pPost, kemTrackAtomicEnc, Expr.eval, Expr.v0])
      (by simp [pPost, Expr.eval, Expr.v0])
  have hOptEval : (Expr.snd (sOpSpqr (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) .spqrBraidSend
      (.pair (pGet (trE_st (.fst .v0)) (.fst (.snd .v0))) (.fst (.snd (.snd .v0)))))).eval
      (.cons pPost ρ0) =
      (_root_.ReductionDsl.spqrBraidSendEval (ℓ := ℓ) (Pt := Pt) C.F K
        (V1State.encodeRaw (sTr.st Q).into_pb) rq).2 := by
    simp only [Expr.eval, SimFig8State.eval_sOpSpqr, _root_.ReductionDsl.AtomicSpqrKemOp.eval]
    rw [hv1Q]; simp [pPost, Expr.eval, Expr.v0]
  rw [show ∀ {Γ' : List (Ty ASig)} {α β : Ty ASig} (e : Expr AOps Γ' (.opt α)) (nB : Expr AOps Γ' β)
        (sB : Expr AOps (α :: Γ') β) (ρ' : Env Γ'),
        (Expr.caseOpt e nB sB).eval ρ' = match e.eval ρ' with
          | none => nB.eval ρ' | some x => sB.eval (.cons x ρ') from
      fun e nB sB ρ' => by simp only [Expr.eval]; cases e.eval ρ' <;> rfl,
    hOptEval, spqrBraidSendEval_of_bOkTight_local (sTr.st Q) hBOk' rq,
    ← CryptoGames.Ratchet.LibsignalSim.simStepKemFailSend_kemTrackEnc,
    show kemTrackEnc { tr with cand := (stepKemFailSend C.F K tr Q rq).cand } =
        { sTr with cand := (simStepKemFailSend C.F K sTr Q rq).cand } by
      rw [CryptoGames.Ratchet.LibsignalSim.simStepKemFailSend_kemTrackEnc]; rfl,
    simStepKemFailSend_eq_local (C := C) (K := K) sTr Q rq]
  dsimp only
  rcases hSend : (sTr.st Q).send K (coinBytes rq) with ⟨err⟩ | ⟨out, tape'⟩
  · cases err <;> simp [trMk, trE_e, trE_c, trE_st, trE_sentB, trE_sendCtr, pPost, candBvD,
      cand', kemTrackAtomicEnc, Expr.eval, Expr.v0]
  · dsimp only
    set ρS := Env.cons (t := Ty.prod (B (ℓ := ℓ) (Pt := Pt) 32)
        (Ty.prod U64 (Ty.prod (.opt (.prod U64 BV256)) (B (ℓ := ℓ) (Pt := Pt) 64))))
      (V1State.encodeRaw out.state.into_pb, (out.msg.epoch,
        (out.key.map (fun es => (es.epoch, CryptoGames.HKDF.bytesToKey32 es.secret)),
         _root_.ReductionDsl.spqrMsgPayloadSuffix out.msg))) (.cons pPost ρ0)
    have hCtrQ : (pGet (trE_sendCtr (O' := AOps) (.fst .v1)) (.fst (.snd .v1))).eval ρS = sTr.sendCtr Q :=
      eval_pGet_party_local (trE_sendCtr (O' := AOps) (.fst .v1)) _ _ sTr.sendCtr Q
        (by simp [trE_sendCtr, ρS, pPost, kemTrackAtomicEnc, Expr.eval, Expr.v1])
        (by simp [ρS, pPost, Expr.eval, Expr.v1])
    have hC' : (nextKemCoinsAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (trE_c (.fst .v1))
        (pGet (trE_st (.fst .v1)) (.fst (.snd .v1))) (.fst (.snd (.snd .v1)))).eval ρS =
        KemFailRedInit.kemCoinsAtomicEnc
          (CryptoGames.Ratchet.LibsignalSim.simNextKemCoins C.F sTr.c (sTr.st Q) (coinBytes rq)) :=
      nextKemCoinsAtomicE_eval_local _ _ _ ρS sTr.c (sTr.st Q) rq
        (by simp [trE_c, ρS, pPost, kemTrackAtomicEnc, Expr.eval, Expr.v1])
        (eval_pGet_party_local (t := B 32) _ _ _ (fun P => V1State.encodeRaw (sTr.st P).into_pb) Q
          (by simp [trE_st, ρS, pPost, kemTrackAtomicEnc, Expr.eval, Expr.v1])
          (by simp [ρS, pPost, Expr.eval, Expr.v1]))
        (by simp [ρS, pPost, Expr.eval, Expr.v1])
    have hSt' : (pSet (trE_st (O' := AOps) (.fst .v1)) (.fst (.snd .v1)) (.fst .v0)).eval ρS =
        (V1State.encodeRaw (Function.update sTr.st Q out.state .A).into_pb,
         V1State.encodeRaw (Function.update sTr.st Q out.state .B).into_pb) := by
      cases Q <;> simp [pSet, trE_st, ρS, pPost, kemTrackAtomicEnc, partyToBool, Function.update,
        Expr.eval, Expr.v0, Expr.v1]
    simp only [trMk, Expr.eval, hC', hSt', hCtrQ, SimFig8State.eval_sOpPure,
      _root_.ReductionDsl.AtomicPureOp.eval]
    simp only [pSet, Expr.eval, hCtrQ, SimFig8State.eval_sOpPure,
      _root_.ReductionDsl.AtomicPureOp.eval]
    have hTake : (List.map (fun x => ((x.1.epoch, _root_.ReductionDsl.spqrMsgPayloadSuffix x.1), x.2))
        sTr.sentB ++ [((out.msg.epoch, _root_.ReductionDsl.spqrMsgPayloadSuffix out.msg),
          BitVec.ofNat 32 (sTr.sendCtr Q (out.msg.epoch.toNat - 1) + 1))]).take (q + 1) =
        List.map (fun x => ((x.1.epoch, _root_.ReductionDsl.spqrMsgPayloadSuffix x.1), x.2))
          (sTr.sentB ++ [(out.msg, BitVec.ofNat 32 (sTr.sendCtr Q (out.msg.epoch.toNat - 1) + 1))]) := by
      rw [List.take_of_length_le (by simp; omega), List.map_append]; rfl
    cases Q <;> (
      simp [ρS, pPost, candBvD, cand', trE_e, trE_c, trE_st, trE_sentB, trE_sendCtr,
        partyToBool, kemTrackAtomicEnc, Expr.eval, Expr.v0, Expr.v1, hTake, Function.update]
      ext j; by_cases hj : j = out.msg.epoch.toNat - 1 <;> simp [hj, Function.update])

end TrackerSendEval

theorem dfSendStepHaltedC_eval
    {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (ℓ : ℕ) (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep q : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))}
    (stHaltedE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (dfHaltedT ℓ Pt))
    (qE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ .bool)
    (m0E : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (PlainT (ℓ := ℓ) (Pt := Pt)))
    (chalE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ
      (.opt (PlainT (ℓ := ℓ) (Pt := Pt))))
    (rE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ
      (.opt (BV512 (ℓ := ℓ) (Pt := Pt))))
    (ρ : Env Γ) (sC : LibsignalToModularSchemeSimState Bytes Pt ℓ) (ex : List (Fig8C Pt))
    (tr : KemFailTrackState C.F) (Q : Party)
    (hst : stHaltedE.eval ρ = dfHaltedEnc ((sC, ex), tr)) (hq : qE.eval ρ = partyEnc Q)
    (hEx : SanSnapExtra C K sC) (hBOk : BOkTight (tr.st Q)) (hSentLen : tr.sentB.length ≤ q) :
    (dfSendStepHaltedC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) idA idB qep q stHaltedE qE m0E chalE rE).eval ρ =
    Prod.map (fun r => (r, (none, none))) dfHaltedEnc <$>
      semSendTrackHalted (paramsV1 C K idA idB) K Dh encPt encT lam qep
        sC ex tr Q (m0E.eval ρ) (chalE.eval ρ) (rE.eval ρ) := by
  let AOps := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
  generalize hm0 : m0E.eval ρ = m₀; generalize hchal : chalE.eval ρ = chal; generalize hr : rE.eval ρ = r
  dsimp only [dfSendStepHaltedC, semSendTrackHalted]
  let inp : (dfSendHaltedInpT ℓ Pt).denote := (dfHaltedEnc ((sC, ex), tr), (partyEnc Q, (m₀, (chal, r))))
  have hret : ∀ {Δ} (e : Expr AOps Δ (dfHaltedT ℓ Pt)) (ρ' : Env Δ) (tr1 : KemFailTrackState C.F),
      e.eval ρ' = dfHaltedEnc ((sC, ex), tr1) →
      (Comp.ret (O := AOps) (I := fig8SmIfaceDF ℓ Pt) (.pair dfSmRNoneE e)).eval ρ' =
      Prod.map (fun r => (r, (none, none))) dfHaltedEnc <$> pure (none, ((sC, ex), tr1)) :=
    fun e ρ' tr1 he => by simp [Comp.eval, dfSmRNoneE, Expr.eval, he]
  rw [Comp.eval, Comp.eval, show (Expr.pair stHaltedE (.pair qE (.pair m0E (.pair chalE rE)))).eval ρ =
    inp by simp [inp, Expr.eval, hst, hq, hm0, hchal, hr], pure_bind]
  let ρ0 : Env (dfSendHaltedInpT ℓ Pt :: Γ) := Env.cons inp ρ
  rw [Comp.eval, show (dfOrE (ssStopped (scBase (.fst (.fst (.fst .v0)))))
      (dfOrE (mWin (ssMir (scBase (.fst (.fst (.fst .v0))))))
        (.not (mNoBobEpoch0E (ssMir (scBase (.fst (.fst (.fst .v0))))) (.fst (.snd .v0))))) :
      Expr AOps _ .bool).eval ρ0 =
      (sC.base.stopped || sC.base.mir.win || !(noBobSendInEpoch0 sC.base.mir Q)) by
    simp only [dfOrE_eval, Expr.eval]; rw [mNoBobEpoch0E_eval _ _ ρ0 sC.base.mir Q rfl rfl]
    exact (Bool.or_assoc _ _ _).symm]
  cases hstop : (sC.base.stopped || sC.base.mir.win || !(noBobSendInEpoch0 sC.base.mir Q))
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [Comp.eval, show (mEpMgmtE qep (ssMir (scBase (.fst (.fst (.fst .v0))))) (.fst (.snd .v0))
        (dfIsSomeE (.snd (.snd (.snd (.snd .v0))))) : Expr AOps _ (.opt (simMirT ℓ Pt))).eval ρ0 =
      (sC.base.mir.epMgmt 3 qep Q r.isSome).map (simMirEnc (Pt := Pt)) by
      rw [mEpMgmtE_eval qep _ _ _ ρ0 sC.base.mir Q rfl rfl, dfIsSomeE_eval]; rfl]
    rcases hep_res : sC.base.mir.epMgmt 3 qep Q r.isSome with _ | s₁
    · exact hret _ _ _ rfl
    · dsimp only [Option.map]
      let ρ1 : Env (simMirT ℓ Pt :: dfSendHaltedInpT ℓ Pt :: Γ) := Env.cons (simMirEnc (Pt := Pt) s₁) ρ0
      rw [Comp.eval, show (Expr.and (dfIsSomeE (.fst (.snd (.snd (.snd .v1)))))
          (.not (mSafeChE .v0 (.fst (.snd .v1)))) : Expr AOps _ .bool).eval ρ1 =
          (chal.isSome && !(s₁.safeCh 3 Q)) by
        change ((dfIsSomeE _).eval ρ1 && !((mSafeChE .v0 (.fst (.snd .v1))).eval ρ1)) = _
        rw [dfIsSomeE_eval, mSafeChE_eval _ _ ρ1 s₁ Q rfl rfl]; rfl]
      cases hsf_guard : (chal.isSome && !(s₁.safeCh 3 Q))
      · simp only [Bool.false_eq_true, ↓reduceIte]; rw [Comp.eval, map_bind]
        refine advDF_bind_congr (by
          dsimp only [dfDrawRqC, Comp.eval, Expr.eval]
          cases r
          · exact dfIface_liftP_eq ($ᵗ (BitVec 512))
          · rfl) fun rq => ?_
        let ρ2 : Env (BV512 (ℓ := ℓ) (Pt := Pt) :: simMirT ℓ Pt :: dfSendHaltedInpT ℓ Pt :: Γ) := Env.cons rq ρ1
        rw [Comp.eval, stepKemFailSendPolyC_eval (C := C) (K := K) (Dh := Dh) (encPt := encPt)
          (encT := encT) (decT := decT) (lam := lam) q (I := fig8SmIfaceDF ℓ Pt)
          (.snd (.fst .v2)) (.fst (.snd .v2)) .v0 ρ2 tr Q rq rfl
          (by simp [ρ2, ρ1, ρ0, inp, Expr.eval, Expr.v2, _root_.ReductionDsl.Env.get_cons_zero,
                _root_.ReductionDsl.Env.get_cons_succ])
          rfl hBOk hSentLen, pure_bind]
        set tr' := stepKemFailSend C.F K tr Q rq
        let trPairT : Ty (atomicSig ℓ Pt) := .prod (kemTrackT ℓ Pt) (kemTrackT ℓ Pt)
        let ρ3 := Env.cons (t := trPairT)
          (kemTrackAtomicEnc (ℓ := ℓ) (Pt := Pt) (kemTrackEnc tr'),
           kemTrackAtomicEnc (ℓ := ℓ) (Pt := Pt) (kemTrackEnc { tr with cand := tr'.cand })) ρ2
        rw [Comp.eval, show (dfIsSomeE (trE_cand (.fst .v0)) : Expr AOps _ .bool).eval ρ3 =
            tr'.cand.isSome by
          rw [dfIsSomeE_eval]; dsimp only [ρ3, trE_cand, kemTrackAtomicEnc, kemTrackEnc, Expr.eval, Expr.v0]
          rw [_root_.ReductionDsl.Env.get_cons_zero]; rcases tr'.cand with _ | _ <;> rfl]
        change (if tr'.cand.isSome = true then _ else _) =
          Prod.map _ _ <$> (if tr'.cand.isSome = true then _ else _)
        cases hcand : tr'.cand.isSome
        · simp only [Bool.false_eq_true, ↓reduceIte]; rw [Comp.eval, map_bind]
          refine advDF_bind_congr (by
            dsimp only [dfDrawRcOptC, Comp.eval, Expr.eval]; cases r
            · rfl
            · simp only [dfIface_liftP_eq, Expr.eval, Expr.v0, map_eq_bind_pure_comp, Function.comp_def]; rfl) fun rc => ?_
          let Γ4 : List (Ty (atomicSig ℓ Pt)) := .opt (BV256 (ℓ := ℓ) (Pt := Pt)) :: trPairT ::
            BV512 (ℓ := ℓ) (Pt := Pt) :: simMirT ℓ Pt :: dfSendHaltedInpT ℓ Pt :: Γ
          let ρ4 : Env Γ4 := Env.cons rc ρ3
          let pn : BitVec 32 := if s₁.epoch Q ≠ sC.base.mir.epoch Q then
            BitVec.ofNat 32 (sC.base.mir.idx Q - 1) else sC.base.pn Q
          let inp4E : Expr AOps Γ4 (dfSendHaltedInpT ℓ Pt) :=
            .var (.succ (.succ (.succ (.succ .zero))))
          have hpn : (Expr.ite (dfNatNeE (pGet (mEpoch .v3) (.fst (.snd inp4E)))
              (pGet (mEpoch (ssMir (scBase (.fst (.fst (.fst inp4E)))))) (.fst (.snd inp4E))))
              (dfIdxPredU32E (pGet (mIdx (ssMir (scBase (.fst (.fst (.fst inp4E)))))) (.fst (.snd inp4E))))
              (pGet (ssPn (scBase (.fst (.fst (.fst inp4E))))) (.fst (.snd inp4E))) :
              Expr AOps _ (U32 (ℓ := ℓ) (Pt := Pt))).eval ρ4 = pn := by
            change (if (dfNatNeE _ _).eval ρ4 then (dfIdxPredU32E _).eval ρ4 else (pGet _ _).eval ρ4) = pn
            rw [dfNatNeE_eval, dfIdxPredU32E_eval,
              show (pGet (mEpoch .v3) (.fst (.snd inp4E)) : Expr AOps _ .nat).eval ρ4 = s₁.epoch Q by cases Q <;> rfl,
              show (pGet (mEpoch (ssMir (scBase (.fst (.fst (.fst inp4E)))))) (.fst (.snd inp4E)) :
                Expr AOps _ .nat).eval ρ4 = sC.base.mir.epoch Q by cases Q <;> rfl,
              show (pGet (mIdx (ssMir (scBase (.fst (.fst (.fst inp4E)))))) (.fst (.snd inp4E)) :
                Expr AOps _ .nat).eval ρ4 = sC.base.mir.idx Q by cases Q <;> rfl,
              show (pGet (ssPn (scBase (.fst (.fst (.fst inp4E))))) (.fst (.snd inp4E)) :
                Expr AOps _ (U32 (ℓ := ℓ) (Pt := Pt))).eval ρ4 = sC.base.pn Q by cases Q <;> rfl]
            dsimp only [pn]; by_cases heq : s₁.epoch Q = sC.base.mir.epoch Q <;> simp [heq]
          rw [Comp.eval, Comp.eval, hpn, pure_bind]
          let Γ5 : List (Ty (atomicSig ℓ Pt)) := U32 (ℓ := ℓ) (Pt := Pt) :: Γ4
          let ρ5 : Env Γ5 := Env.cons (t := U32 (ℓ := ℓ) (Pt := Pt)) pn ρ4
          let addr : Option Bytes :=
            if Q == Party.A && sC.base.unackA then (paramsV1 C K idA idB).addrAB else none
          rw [Comp.eval, mkPubAtomicC_eval (fig8SmIfaceDF ℓ Pt) _ ρ5 (sC.base.pq Q) rq pn addr
            (Prod.ext (by cases Q <;> rfl) (Prod.ext rfl (Prod.ext rfl (by
              change (if ((!partyEnc Q) && sC.base.unackA) = true then
                (optBytesLitE (paramsV1 C K idA idB).addrAB).eval ρ5 else none) = addr
              rw [optBytesLitE_eval]; cases Q <;> simp [addr, partyEnc])))) (hEx.1 Q), pure_bind]
          dsimp only [mkPub, paramsV1, CryptoVerification.E2E.paramsIdsWithSpqr]
          let pubPairT : Ty (atomicSig ℓ Pt) := .prod (B (ℓ := ℓ) (Pt := Pt) 32) (lpubT (ℓ := ℓ) (Pt := Pt))
          rcases hspqr : (spqrV1SessionUniformCoins C.F K).send (sC.base.pq Q) rq with _ | ⟨pq', salt, pqmsg⟩
          · dsimp only [Option.map]
            rw [Comp.eval, show (Expr.v0 : Expr AOps _ _).eval (Env.cons (t := .opt pubPairT) none ρ5) = none from rfl]
            exact hret _ _ _ rfl
          · dsimp only [Option.map]
            let pub : LibsignalMsgPublicPart := ⟨pn, pqmsg, CryptoGames.effectiveHkdfSalt32 salt, addr⟩
            let ρ6 := Env.cons (t := .opt pubPairT) (some (pq', lpubV (ℓ := ℓ) (Pt := Pt) pub)) ρ5
            let ρ7 := Env.cons (t := pubPairT) (pq', lpubV (ℓ := ℓ) (Pt := Pt) pub) ρ6
            let rc7c : Expr AOps (PlainT (ℓ := ℓ) (Pt := Pt) :: pubPairT :: .opt pubPairT :: Γ5)
                (.opt (BV256 (ℓ := ℓ) (Pt := Pt))) :=
              .var (.succ (.succ (.succ (.succ .zero))))
            have hq_lhs : (Comp.caseOpt (O := AOps) (I := fig8SmIfaceDF ℓ Pt)
                (.fst (.snd (.snd (.snd (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))
                (.query (I := fig8SmIfaceDF ℓ Pt) (g := SMTagDF.tr) (.pair (.fst (.snd (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))
                  (.pair (.pair (.snd .v0) (.fst (.snd (.snd (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))) .v3)))
                (.query (I := fig8SmIfaceDF ℓ Pt) (g := SMTagDF.ch) (.pair (.fst (.snd (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))
                  (.pair (.pair (.snd .v1) (.fst (.snd (.snd (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))
                    (.pair (.pair (.snd .v1) .v0) rc7c))))).eval ρ7 =
                Option.map (fig8CtV (ℓ := ℓ) (Pt := Pt)) <$> (match chal with
                  | none => transmitQueryDF Q (pub, m₀) rc
                  | some m₁ => challQueryDF Q (pub, m₀) (pub, m₁) rc) := by
              rcases chal with _ | m₁ <;>
                (dsimp only [Comp.eval, fig8SmIfaceDF, transmitQueryDF, challQueryDF, Expr.eval, Expr.v0,
                   Expr.v1, Expr.v3, Expr.v4, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, inp]
                 simp only [_root_.ReductionDsl.Env.get_cons_zero, _root_.ReductionDsl.Env.get_cons_succ]
                 rw [show boolToParty (partyEnc Q) = Q by cases Q <;> rfl,
                   Computational.Proofs.ReductionDsl.Fig8Atomic.lpubOfV_lpubV]; rfl)
            rw [Comp.eval, show (Expr.v0 : Expr AOps _ _).eval ρ6 = some (pq', lpubV (ℓ := ℓ) (Pt := Pt) pub) from rfl]
            dsimp only; rw [Comp.eval, hq_lhs, bind_map_left, map_bind]
            refine advDF_bind_congr (by cases chal <;> rfl) fun res => ?_
            rcases res with _ | c
            · dsimp only [Option.map]
              rw [Comp.eval, show (Expr.v0 : Expr AOps _ _).eval
                (Env.cons (t := .opt (fig8CtT (ℓ := ℓ) (Pt := Pt))) none ρ7) = none from rfl]
              exact hret _ _ _ rfl
            · dsimp only [Option.map]
              let ρ8 := Env.cons (t := .opt (fig8CtT (ℓ := ℓ) (Pt := Pt))) (some (fig8CtV (ℓ := ℓ) (Pt := Pt) c)) ρ7
              let ρ9 := Env.cons (t := fig8CtT (ℓ := ℓ) (Pt := Pt)) (fig8CtV (ℓ := ℓ) (Pt := Pt) c) ρ8
              rw [Comp.eval, show (Expr.v0 : Expr AOps _ _).eval ρ8 = some (fig8CtV (ℓ := ℓ) (Pt := Pt) c) from rfl]
              dsimp only; rw [Comp.eval, eval_eLet, map_pure]
              rw [dfPostSendStateE_eval_enc ℓ C K idA idB Dh encPt encT decT lam _ _ _ _ _ _ _ _ ρ9
                (dfFullEnc (sC, ex)) s₁ Q m₀ chal.isSome pq' pn c
                rfl rfl rfl rfl (dfIsSomeE_eval _ ρ9) rfl rfl rfl]
              simp [dfFullEnc, dfHaltedEnc, SimFig8LoopAndCost.simFullDec_simFullEnc, Expr.eval,
                Expr.v0, paramsV1, CryptoVerification.E2E.paramsIdsWithSpqr, pn, tr']
        · simp only [↓reduceIte]; exact hret _ _ _ rfl
      · simp only [↓reduceIte]; exact hret _ _ _ rfl
  · simp only [↓reduceIte]; exact hret _ _ _ rfl

end Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHaltedEval
