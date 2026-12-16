/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Game.PromotedCostedReds.SpkHop2RInDefs
import Computational.Proofs.E2E.Dsl.DrSessionSim
import Computational.Proofs.E2E.Dsl.SpqrSim
import Computational.Proofs.ReductionDsl.SM.GameCosted
import ProofLib.Solvers

/-!
# Promoted `CostedReduction` Witnesses for `hop2PrgRedK` and `hop2PrfRedK`

Proves exact `.eval` agreement of `hop2PrgRedK` and `hop2PrfRedK` over `atomicSessionOps` and
`e2eSessionCodec` with the game-level Hop-2 hybrids across all `k < spkSwapHybridCount`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Game.PromotedCostedReds.SpkHop2RInProg

open OracleSpec OracleComp
open _root_.ReductionDsl (Ty Var Env Expr Comp CostedReduction bind_congr_of_mem_support'
  atomicSig atomicSessionOps coinOnlyIface extractPtPrfIface e2eSessionCodec
  BV256 BV512 PtT PK GhostStT PlainT B smQT)
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun)
open CryptoGames.MACScheme (prfSpec)
open CryptoGames.Ratchet (extractPRF expandPRG rootExpand padOrTruncatePlain)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.Ratchet.LibsignalInst (ratchetKeyAdmissible)
open CryptoGames.SM (RecvResult GameState transmitR challR corrR
  MakesAtMostQueries partyEnc posTy posEnc orE pGet pair_eval ite_eval orE_eval pGet_eval)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey KeyPair SessionState
  RatchetState SenderChain GhostState Params SignalMessage rootCreateChain)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalSpqrV1 (MlKem spqrV1SessionUniformCoins)
open CryptoVerification.E2E (Bytes paramsIdsWithSpqr sessionSchemeU sessionSchemeFixedSpk
  configRefuseEarlyBobCorr spkSwapHybridCount evalSpkSwapPrgHybrid evalSpkSwapPrfHybrid
  Hop2Comp Hop2Hyb Hop2Aux Hop2Upd Hop2M Hop2Out hop2Unif hop2Lazy hop2Lift
  hop2RecvHalf hop2SendHalf hop2DH hop2Recv hop2BadAt hop2Commit hop2Deliver hop2Inject hop2Impl
  hop2Game)
open CryptoVerification.E2E.Costed (e2eSig e2eOps recvResultEnc)
open Computational.Proofs.E2E.Dsl.SmReachInvParty (PartyReachInv partyReachInv_receive)
open Computational.Proofs.E2E.Dsl.SmReachInv (SmReachBounded smReachBounded_transmitR
  smReachBounded_challR smReachBounded_corrR)
open Computational.Proofs.E2E.Dsl.DrSessionSimRecv (drRecvOutT)
open Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping (smRenc e2eGsTy e2eGsEnc)
open Computational.Proofs.E2E.Dsl.SpqrSim (spqrDslHooks)
open Computational.Proofs.E2E.Dsl.DrSessionSim (drTrArmC drChArmC drCrArmC
  drTrArmC_eval drChArmC_eval drCrArmC_eval)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (zeroPqxdhPrims
  liftTy liftVal liftEnv liftExpr liftExpr_eval renExpr renExpr_eval wk1Expr wk1Expr_eval
  wk1Comp_eval coinE2EIface coinE2ESamplers liftCompCoins liftCompCoins_eval
  drReceiveAtomicC drReceiveAtomicC_eval_params)
open Computational.Proofs.Game.PromotedCostedReds.SessionProgCommon (letE_eval comp_eval_ret
  comp_eval_bind comp_eval_bind_ret comp_eval_ite comp_eval_caseOpt comp_eval_caseSum
  eval_eq_simulateQ_of_enc isQueryBoundP_of_makesAtMostQueries e2eSessionCodec_rdec_liftVal_smRenc)
open Computational.Proofs.Game.PromotedCostedReds.SpkLeakRedRInDefs (eval_dlPreE2EE
  eval_dlPostE2EE eval_ijPreE2EE smReachBounded_accept)
open Computational.Proofs.Game.PromotedCostedReds.SpkHop2RInDefs (env_get_zero fst_eval snd_eval
  env_get_succ compCoinToPrf coinOnlyIface_liftP eval_redCoinToPrf compCoinToPrf_wk1Comp
  compCoinToPrf_eval_eq_liftM dlPreE2EE dlPostE2EE ijPreE2EE ijPostHop2E2EE
  eval_ijPostHop2E2EE
  hop2BadAtE2EE eval_hop2BadAtE2EE needsDHE2EE eval_needsDHE2EE
  hasSenderChainE2EE eval_hasSenderChainE2EE prepHop2DHState sPureOp sGroupOp draw256Coin_eval
  Hop2Mode prgCoinMode prgLiftedMode prfOracleMode hop2EntryTy hop2AuxTy hop2ChallTy hop2UpdTy
  hop2RecvResTy hop2SendHalfResTy hop2FullStTy hop2AuxEnc hop2UpdEnc hop2UpdDec hop2OutEnc
  auxMade auxIdx auxCoins auxBad auxSetBad hop2CommitE eval_hop2LookupE eval_hop2CommitE
  dhTargetPtAtomicE eval_dhTargetPtAtomicE finishHop2DHAtomicC hop2DHC hop2RecvC
  Hop2EvalSpec prgLiftedMode_evalSpec prfOracleMode_evalSpec Hop2AuxBounded hop2AuxBounded_commit
  hop2DecryptOut finishHop2DHAtomicC_eval_and_inv hop2FinishNoneOut hop2FinishNoneC
  hop2FinishNoneC_eval_and_inv
  hop2LazyC_eval hop2SendHalfSomeC_eval stS stGs stAux stChall stMk hop2FullEnc eval_auxSetBad
  eval_auxBad hop2DlArmC hop2IjArmC hop2StepC hop2InitPrfC hop2InitImpl
  hop2InitBodyC_eval_and_inv hop2GameRed redCoinToPrf_hop2GameRed_prgCoinMode
  hop2PrgRedKReal hop2PrgRedK hop2PrfRedKReal hop2PrfRedK)

section Hop2AtomicOps

set_option linter.unusedSectionVars false

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem}
  {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
  {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

local notation "ASig" => atomicSig ℓ Pt
local notation "AOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "ESig" => e2eSig ℓ
local notation "EOps" => e2eOps ℓ zeroPqxdhPrims C K decT encT
local notation "Gs" => GameState (GhostState Bytes) (Plain ℓ) Bytes
local notation "HMode" => Hop2Mode (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
  (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
local notation "liftE" => liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh)
  (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
local notation "lv" => liftVal (Pt := Pt)
local notation "CoinI" => coinOnlyIface ℓ Pt
local notation "PrfI" => extractPtPrfIface ℓ Pt
local notation "auxEnc" => hop2AuxEnc (ℓ := ℓ)
local notation "outEnc" => hop2OutEnc (ℓ := ℓ)
local notation "sGrp" => sGroupOp (C := C) (K := K) (Dh := Dh) (encPt := encPt)
  (encT := encT) (decT := decT) (lam := lam)
local notation "sPure" => sPureOp (C := C) (K := K) (Dh := Dh) (encPt := encPt)
  (encT := encT) (decT := decT) (lam := lam)
local notation "dhTPt" => dhTargetPtAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt)
  (encT := encT) (decT := decT) (lam := lam)
local notation:max "P_of(" a "," b ")" => paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) a b

private abbrev Hop2RecvInv (C : Crypto) (K : MlKem) {ℓ : ℕ} {Pt : Type}
    (gs : GameState (GhostState Bytes) (Plain ℓ) Bytes) (aux : Hop2Aux Pt)
    (r : Hop2Out Pt ℓ × (GameState (GhostState Bytes) (Plain ℓ) Bytes × Hop2Aux Pt)) : Prop :=
  r.2.1 = gs ∧ r.2.2.lazy.length ≤ aux.lazy.length + 1 ∧ r.2.2.made = aux.made ∧
    ∀ st' t' i' m' uOpt, r.1 = some ((st', t', i', m'), uOpt) → PartyReachInv C K st'

private theorem pullEnv_comp {Δ₁ Δ₂ : List (Ty ASig)} {u0 : Ty ASig}
    (f : ∀ {t}, Var Δ₁ t → Var Δ₂ t) (x : u0.denote) (ρ0 : Env Δ₂) :
    AtomicSessionBridge.pullEnv (fun {_} v => Var.succ (f v)) (.cons x ρ0) =
      AtomicSessionBridge.pullEnv f ρ0 := by
  induction Δ₁ with
  | nil => rfl
  | cons _ _ ih => exact congrArg (Env.cons _) (ih (fun v => f (.succ v)))

private theorem pullEnv_succ {Δ : List (Ty ASig)} {u0 : Ty ASig}
    (x : u0.denote) (ρ0 : Env Δ) :
    AtomicSessionBridge.pullEnv (fun {_} => Var.succ) (.cons x ρ0) = ρ0 := by
  rw [pullEnv_comp (f := fun v => v)]
  induction ρ0 with
  | nil => rfl
  | cons y ρ1 ih => exact congrArg (Env.cons y) ((pullEnv_comp (fun v => v) y ρ1).trans ih)

private def hop2DecryptM (P : Params Bytes (BitVec 512)) (g : GhostState Bytes)
    (sc : SenderChain) (msg : SignalMessage) (rc rk2 ckR ckS : BitVec 256)
    (upd : Hop2Upd Pt) : Hop2M Pt ℓ (Hop2Out Pt ℓ) :=
  let sess' : SessionState Bytes :=
    { g.session with
      previousCounter := if sc.chainKey.index = 0 then 0 else sc.chainKey.index - 1
      rootKey := rk2
      receiverChains := RatchetState.evictReceiverChains
        (g.session.receiverChains ++ [⟨msg.senderRatchetKey, some ⟨ckR, 0⟩, []⟩])
      senderChain := some ⟨KeyPair.generate P.C rc, ⟨ckS, 0⟩⟩ }
  match SessionState.tryDecryptFromRecord P.C P.spqr (P.expectedAddrs g.party) msg .whisper rc sess' with
  | (.error _, _) => return (none : Hop2Out Pt ℓ)
  | (.ok m, s_out) =>
    let epochs := (g.chainEpochs ++ [g.epoch + 1]).drop
      ((g.chainEpochs.length + 1) - s_out.receiverChains.length)
    return some (({ g with session := s_out, epoch := g.epoch + 1, chainEpochs := epochs },
      g.epoch + 1, msg.counter.toNat + 1, padOrTruncatePlain ℓ m), some upd)

private theorem hop2DecryptM_run (P : Params Bytes (BitVec 512)) (g : GhostState Bytes)
    (sc : SenderChain) (msg : SignalMessage) (rc rk2 ckR ckS : BitVec 256) (upd : Hop2Upd Pt)
    (gs : GameState (GhostState Bytes) (Plain ℓ) Bytes) (aux' : Hop2Aux Pt) :
    (hop2DecryptM (Pt := Pt) (ℓ := ℓ) P g sc msg rc rk2 ckR ckS upd).run (gs, aux') =
      pure (hop2DecryptOut P g sc msg rc rk2 ckR ckS upd, (gs, aux')) := by
  dsimp only [hop2DecryptM, hop2DecryptOut, prepHop2DHState]
  cases SessionState.tryDecryptFromRecord P.C P.spqr (P.expectedAddrs g.party) msg .whisper rc _ with
  | mk res _ => cases res <;> simp [StateT.run_pure]

private theorem hop2DHC_eval_and_inv (M : HMode (extractPtPrfIface ℓ Pt))
    {stepOf : BitVec 256 → Pt → Hop2Comp Pt (BitVec 256)}
    (hM : Hop2EvalSpec M stepOf) (q k : ℕ) {Γ : List (Ty ASig)}
    (challE : Expr AOps Γ (hop2ChallTy ℓ Pt)) (auxE : Expr AOps Γ (hop2AuxTy ℓ Pt))
    (tE : Expr AOps Γ .nat) (coinsE : Expr AOps Γ BV256)
    (gE : Expr AOps Γ GhostStT) (srkE : Expr AOps Γ PK)
    (cE : Expr AOps Γ (B 32)) (rcE : Expr AOps Γ BV256) (ρ : Env Γ)
    (idA idB : IdentityKey) (gs : Gs) (chall : BitVec 256 × BitVec 256) (aux : Hop2Aux Pt)
    (t : ℕ) (coins : BitVec 256) (g : GhostState Bytes) (c : Bytes) (msg : SignalMessage) (rc : BitVec 256)
    (hchallE : challE.eval ρ = chall) (hauxE : auxE.eval ρ = hop2AuxEnc (ℓ := ℓ) aux)
    (htE : tE.eval ρ = t) (hcoinsE : coinsE.eval ρ = coins)
    (hgE : gE.eval ρ = g) (hsrkE : srkE.eval ρ = msg.senderRatchetKey)
    (hcE : cE.eval ρ = c) (hrcE : rcE.eval ρ = rc)
    (hg : PartyReachInv C K g) (hlazy : aux.lazy.length ≤ q) (hmade : aux.made.length ≤ q + 1)
    (htry : SignalMessage.tryFrom protoSignalCodec c = .ok msg)
    (hnone : (g.session.receiverChains.findIdx?
      (·.senderRatchetKey == msg.senderRatchetKey)).isNone = true) :
    let hyb : Hop2Hyb Pt := ⟨k, chall, stepOf chall.1⟩
    (hop2DHC M q k challE auxE tE coinsE gE srkE cE rcE).eval ρ =
      ((fun r : Hop2Out Pt ℓ × (Gs × Hop2Aux Pt) => (hop2OutEnc (ℓ := ℓ) r.1, hop2AuxEnc (ℓ := ℓ) r.2.2)) <$>
        (hop2DH P_of(idA, idB) Dh encT decT hyb (some t) coins g msg rc).run (gs, aux)) ∧
    (∀ r ∈ support ((hop2DH P_of(idA, idB) Dh encT decT hyb (some t) coins g msg rc).run (gs, aux)),
      Hop2RecvInv C K gs aux r) := by
  dsimp only
  set P := P_of(idA, idB); set hyb : Hop2Hyb Pt := ⟨k, chall, stepOf chall.1⟩; have hPC : P.C = C := rfl
  have hdt : (dhTPt srkE).eval ρ =
      match decT msg.senderRatchetKey with
      | none => none | some T => if T = 0 ∨ encT T ≠ msg.senderRatchetKey then none else some T := by
    rw [eval_dhTargetPtAtomicE, hsrkE]; cases decT msg.senderRatchetKey <;> simp
  have hscB : (Expr.letE gE (wk1Expr (liftE
      (hasSenderChainE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT))))).eval ρ =
      g.session.senderChain.isSome := by
    rw [letE_eval, wk1Expr_eval, hgE]
    exact (liftExpr_eval (hasSenderChainE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT))
      (.cons g .nil)).trans (eval_hasSenderChainE2EE g hg.receiverChains_le)
  have htail_none : ∀ (sc : SenderChain) (rkM ckR : BitVec 256) (aux' : Hop2Aux Pt) (T : Pt),
      (do
        let newKey := KeyPair.generate P.C rc
        match ← StateT.lift (hop2SendHalf P hyb none rkM msg.senderRatchetKey newKey.privateKey (Dh.dh rc T)) with
        | none => return (none : Hop2Out Pt ℓ)
        | some (idx2, rk2, ckS, pend) =>
          hop2DecryptM P g sc msg rc rk2 ckR ckS ⟨idx2, rc, pend⟩).run (gs, aux') =
      pure (hop2FinishNoneOut P g sc msg rc rkM ckR, (gs, aux')) := by
    intro sc rkM ckR aux' T; dsimp only [hop2SendHalf, hop2FinishNoneOut]
    cases rootCreateChain P.C rkM msg.senderRatchetKey (KeyPair.generate P.C rc).privateKey with
    | error _ => simp [StateT.run_bind, StateT.run_lift, StateT.run_pure]
    | ok pair =>
      rcases pair with ⟨rk', ck⟩; rw [StateT.run_bind, StateT.run_lift, pure_bind]
      exact hop2DecryptM_run P g sc msg rc rk' ckR ck.key ⟨none, rc, none⟩ gs aux'
  have hNoneInv : ∀ r ∈ support (pure ((none : Hop2Out Pt ℓ), (gs, aux)) : Hop2Comp Pt _),
      Hop2RecvInv C K gs aux r := by
    intro r hr; supp_norm; subst hr; exact ⟨rfl, Nat.le_succ _, rfl, fun _ _ _ _ _ h => by cases h⟩
  set dtVal : Option Pt := match decT msg.senderRatchetKey with
    | none => none | some T => if T = 0 ∨ encT T ≠ msg.senderRatchetKey then none else some T
  let t0 : Ty ASig := .prod (.opt PtT) (.prod .bool (.prod (hop2ChallTy ℓ Pt) (.prod (hop2AuxTy ℓ Pt)
    (.prod .nat (.prod BV256 (.prod GhostStT (.prod PK (.prod (B 32) BV256))))))))
  let v0Val : t0.denote := (dtVal, (g.session.senderChain.isSome, (chall, (auxEnc aux,
    (t, (coins, (g, (msg.senderRatchetKey, (c, rc)))))))))
  unfold hop2DHC hop2DH; rw [comp_eval_bind_ret]
  have houter : (Expr.pair (dhTPt srkE) (.pair (Expr.letE gE (wk1Expr
      (liftE (hasSenderChainE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT)))))
      (.pair challE (.pair auxE (.pair tE (.pair coinsE (.pair gE (.pair srkE (.pair cE rcE))))))))).eval ρ = v0Val :=
    Prod.ext hdt (Prod.ext hscB (Prod.ext hchallE (Prod.ext hauxE
      (Prod.ext htE (Prod.ext hcoinsE (Prod.ext hgE (Prod.ext hsrkE (Prod.ext hcE hrcE))))))))
  rw [houter, comp_eval_caseOpt, show (Expr.fst (Expr.v0 (O := AOps))).eval (.cons v0Val ρ) = dtVal from rfl]
  dsimp only [dtVal]
  cases hdec : decT msg.senderRatchetKey with
  | none => exact ⟨by simp only [comp_eval_ret, StateT.run_pure]; rfl, by simpa only [StateT.run_pure] using hNoneInv⟩
  | some T =>
    dsimp only; by_cases hbad : T = 0 ∨ encT T ≠ msg.senderRatchetKey
    · exact ⟨by simp only [hbad, ↓reduceIte, comp_eval_ret, StateT.run_pure]; rfl,
        by simpa only [hbad, ↓reduceIte, StateT.run_pure] using hNoneInv⟩
    · simp only [hbad, ↓reduceIte]
      have hv0 : v0Val = (some T, (g.session.senderChain.isSome, (chall, (auxEnc aux,
          (t, (coins, (g, (msg.senderRatchetKey, (c, rc))))))))) := by simp [v0Val, dtVal, hdec, hbad]
      rw [hv0]
      let ρT : Env ([PtT, t0] ++ Γ) := .cons T (.cons (some T, (g.session.senderChain.isSome,
        (chall, (auxEnc aux, (t, (coins, (g, (msg.senderRatchetKey, (c, rc))))))))) ρ)
      change (Comp.ite _ _ _).eval ρT = _ ∧ _
      rw [comp_eval_ite, show (Expr.fst (.snd (Expr.v1 (O := AOps)))).eval ρT = g.session.senderChain.isSome from rfl]
      cases hsc : g.session.senderChain with
      | none =>
        exact ⟨by simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, comp_eval_ret,
          StateT.run_pure]; rfl, by simpa only [StateT.run_pure] using hNoneInv⟩
      | some sc =>
        simp only [Option.isSome_some, ↓reduceIte]; set Q := Dh.dh coins T; rw [comp_eval_ite]
        rw [show (sGrp .ptIsZero (sGrp .ptDh (.pair (.fst (.snd (.snd (.snd (.snd (.snd .v1)))))) .v0))).eval ρT =
            decide (Q = 0) from rfl]
        dsimp only [hop2RecvHalf]
        by_cases hQ0 : Q = 0
        · exact ⟨by simp [hQ0, comp_eval_ret, StateT.run_pure, Expr.eval, Expr.v1, ρT, hop2OutEnc],
            by simpa only [hQ0, ↓reduceIte, StateT.run_pure, pure_bind] using hNoneInv⟩
        · simp only [hQ0, decide_false, Bool.false_eq_true, ↓reduceIte]; rw [comp_eval_ite]
          rw [show (Expr.lt (.fst (.snd (.snd (.snd (.snd (Expr.v1 (O := AOps))))))) (.nat (k + 1))).eval ρT =
              decide (t ≤ k) from decide_eq_decide.mpr Nat.lt_succ_iff, show hyb.k = k from rfl]
          let rhsOf (rOptM : Hop2M Pt ℓ (Option (Option ℕ × BitVec 256 × BitVec 256))) :
              Hop2M Pt ℓ (Hop2Out Pt ℓ) := do
            match ← rOptM with
            | none => return (none : Hop2Out Pt ℓ)
            | some (idx1, rkM, ckR) =>
              let newKey := KeyPair.generate P.C rc
              match ← StateT.lift (hop2SendHalf P hyb idx1 rkM msg.senderRatchetKey
                  newKey.privateKey (Dh.dh rc T)) with
              | none => return none
              | some (idx2, rk2, ckS, pend) => hop2DecryptM P g sc msg rc rk2 ckR ckS ⟨idx2, rc, pend⟩
          have hfnOf : ∀ {uT : Ty ASig} (u : BitVec 256) (v1 : uT.denote) (aux1 : Hop2Aux Pt)
              (auxE1 : Expr AOps ([.prod BV256 BV256, uT, PtT, t0] ++ Γ) (hop2AuxTy ℓ Pt)),
              let ρSt : Env ([.prod BV256 BV256, uT, PtT, t0] ++ Γ) :=
                .cons ((expandPRG C.F).gen u) (.cons v1 ρT)
              let r6 : Expr AOps ([.prod BV256 BV256, uT, PtT, t0] ++ Γ) _ :=
                .snd (.snd (.snd (.snd (.snd (.snd .v3)))))
              auxE1.eval ρSt = auxEnc aux1 →
              let (rk', ck) := rootExpand P.C.F (keyToBytes32 u)
              (hop2FinishNoneC M (.fst r6) (.fst (.snd r6))
                (.fst (.snd (.snd r6))) (.snd (.snd (.snd r6)))
                (.fst .v0) (.snd .v0) auxE1).eval ρSt =
                pure (outEnc (hop2FinishNoneOut P g sc msg rc rk' ck), auxEnc aux1) ∧
              (∀ st' t' i' (m' : Plain ℓ) (uOpt : Option (Hop2Upd Pt)),
                hop2FinishNoneOut P g sc msg rc rk' ck = some ((st', t', i', m'), uOpt) →
                PartyReachInv C K st') :=
            by
              intro uT u v1 aux1 auxE1 ρSt r6 hauxE1
              exact hop2FinishNoneC_eval_and_inv M hM (.fst r6) (.fst (.snd r6))
                (.fst (.snd (.snd r6))) (.snd (.snd (.snd r6)))
                (.fst .v0) (.snd .v0) auxE1 ρSt
                idA idB g sc c msg rc ((expandPRG C.F).gen u).1 ((expandPRG C.F).gen u).2 aux1
                rfl rfl rfl rfl rfl rfl hauxE1 hg hsc htry hnone
          by_cases htk : t ≤ k
          · simp only [htk, decide_true, ↓reduceIte]
            have hlkMade := eval_hop2LookupE (C := C) (K := K) (Dh := Dh) (encPt := encPt)
              (encT := encT) (decT := decT) (lam := lam) (q + 1)
              (auxMade (.fst (.snd (.snd (.snd .v1))))) (.fst (.snd (.snd (.snd (.snd .v1)))))
              (sGrp .ptDh (.pair (.fst (.snd (.snd (.snd (.snd (.snd .v1)))))) .v0))
              ρT aux.made t Q hmade rfl rfl rfl
            rw [comp_eval_caseOpt, hlkMade]
            let rOptLe : Hop2M Pt ℓ _ := do
              match (← get).2.made.lookup (t, Dh.dh coins T) with
              | some ck => return some (some (t + 1), (0 : BitVec 256), ck)
              | none =>
                let u ← hop2Lazy t (Dh.dh coins T)
                let (rk', ck) := rootExpand P.C.F (keyToBytes32 u)
                return some (none, rk', ck)
            cases hmadeLk : aux.made.lookup (t, Q) with
            | none =>
              have hlz := hop2LazyC_eval M hM q (.fst (.snd (.snd (.snd .v1))))
                (.fst (.snd (.snd (.snd (.snd .v1)))))
                (sGrp .ptDh (.pair (.fst (.snd (.snd (.snd (.snd (.snd .v1)))))) .v0))
                ρT gs aux t Q hlazy rfl rfl rfl
              rw [comp_eval_bind, hlz.1]
              have hrhs_none : (rhsOf rOptLe).run (gs, aux) =
                  ((hop2Lazy (Pt := Pt) (ℓ := ℓ) t Q).run (gs, aux) >>= fun r =>
                    let (rk', ck) := rootExpand P.C.F (keyToBytes32 r.1)
                    pure (hop2FinishNoneOut P g sc msg rc rk' ck, (r.2.1, r.2.2))) := by
                dsimp only [rhsOf, rOptLe]
                rw [StateT.run_bind, StateT.run_bind, StateT.run_get, pure_bind]; dsimp only
                rw [show Dh.dh coins T = Q from rfl, hmadeLk, StateT.run_bind, bind_assoc]
                refine bind_congr_of_mem_support' ((hop2Lazy (Pt := Pt) (ℓ := ℓ) t Q).run (gs, aux))
                  fun ⟨u, gs1, aux1⟩ hr => ?_
                have hgs1 : gs1 = gs := (hlz.2 _ hr).1; subst hgs1
                rw [StateT.run_pure, pure_bind]; exact htail_none sc _ _ aux1 T
              change _ = _ <$> (rhsOf rOptLe).run (gs, aux) ∧ ∀ r ∈ support ((rhsOf rOptLe).run (gs, aux)), _
              rw [hrhs_none]; refine ⟨?_, fun r hr => ?_⟩
              · simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
                refine bind_congr fun ⟨u, _, aux1⟩ => ?_; rw [comp_eval_bind_ret]
                exact (hfnOf (uT := .prod BV256 (hop2AuxTy ℓ Pt)) u (u, auxEnc aux1) aux1 (.snd .v1) rfl).1
              · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr
                rcases hr with ⟨⟨u, gs1, aux1⟩, hlz_mem, rfl⟩
                obtain ⟨hgs1, hlazy1, hmade1⟩ := hlz.2 _ hlz_mem
                exact ⟨hgs1, hlazy1, hmade1, (hfnOf (uT := BV256) u u aux (.fst (.snd (.snd (.snd .v3)))) rfl).2⟩
            | some ckR =>
              let ρCk : Env ([BV256, PtT, t0] ++ Γ) := .cons ckR ρT
              have hsh := hop2SendHalfSomeC_eval M hM k (.fst (.snd (.snd .v2)))
                (.add (.fst (.snd (.snd (.snd (.snd .v2))))) (.nat 1))
                (sGrp .ptDh (.pair (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd .v2))))))))) .v1))
                ρCk P hPC chall (t + 1) (Dh.dh rc T) msg.senderRatchetKey (KeyPair.generate P.C rc).privateKey rfl rfl rfl
              dsimp only; rw [comp_eval_bind, hsh]
              have hrhs_some : (rhsOf rOptLe).run (gs, aux) =
                  (hop2SendHalf P hyb (some (t + 1)) 0 msg.senderRatchetKey (KeyPair.generate P.C rc).privateKey (Dh.dh rc T) >>=
                    fun shOpt => match shOpt with
                    | none => pure (none, (gs, aux))
                    | some (idx2, rk2, ckS, pend) => pure (hop2DecryptOut P g sc msg rc rk2 ckR ckS ⟨idx2, rc, pend⟩, (gs, aux))) := by
                dsimp only [rhsOf, rOptLe]
                rw [StateT.run_bind, StateT.run_bind, StateT.run_get, pure_bind]; dsimp only
                rw [show Dh.dh coins T = Q from rfl, hmadeLk, StateT.run_pure, pure_bind, StateT.run_bind, StateT.run_lift, bind_assoc]
                refine bind_congr fun shOpt => ?_
                rcases shOpt with _ | ⟨idx2, rk2, ckS, pend⟩
                · simp [StateT.run_pure]
                · exact hop2DecryptM_run P g sc msg rc rk2 ckR ckS ⟨idx2, rc, pend⟩ gs aux
              let tShInner : Ty ASig := .prod (.opt .nat) (.prod BV256 (.prod BV256 (.opt (hop2EntryTy ℓ Pt))))
              have hfdOf := fun idx2 rk2 ckS pend =>
                let ρSh : Env ([tShInner, hop2SendHalfResTy ℓ Pt, BV256, PtT, t0] ++ Γ) :=
                  .cons (idx2, (rk2, (ckS, pend))) (.cons (some (idx2, (rk2, (ckS, pend)))) ρCk)
                let r6 : Expr AOps ([tShInner, hop2SendHalfResTy ℓ Pt, BV256, PtT, t0] ++ Γ) _ :=
                  .snd (.snd (.snd (.snd (.snd (.snd .v4)))))
                finishHop2DHAtomicC_eval_and_inv M hM (.fst r6) (.fst (.snd r6))
                  (.fst (.snd (.snd r6))) (.snd (.snd (.snd r6)))
                  (.fst (.snd .v0)) .v2 (.fst (.snd (.snd .v0)))
                  (.pair (.fst .v0) (.pair (.snd (.snd (.snd r6))) (.snd (.snd (.snd .v0)))))
                  ρSh idA idB g sc c msg rc rk2 ckR ckS ⟨idx2, rc, pend⟩ rfl rfl rfl rfl rfl rfl rfl rfl hg hsc htry hnone
              change _ = _ <$> (rhsOf rOptLe).run (gs, aux) ∧ ∀ r ∈ support ((rhsOf rOptLe).run (gs, aux)), _
              rw [hrhs_some]; refine ⟨?_, fun r hr => ?_⟩
              · simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc]
                refine bind_congr fun shOpt => ?_; rw [comp_eval_caseOpt]
                rcases shOpt with _ | ⟨idx2, rk2, ckS, pend⟩
                · simp [comp_eval_ret, Expr.eval, Expr.v0, Expr.v3, ρT, hop2OutEnc]
                · dsimp only [Expr.eval, Expr.v0]; rw [env_get_zero]; dsimp only
                  rw [comp_eval_bind]; erw [(hfdOf idx2 rk2 ckS pend).1]; rw [pure_bind]
                  simp only [comp_eval_ret, Expr.eval, Expr.v5, Env.get, ρT]; rfl
              · rw [mem_support_bind_iff] at hr; obtain ⟨shOpt, -, hr⟩ := hr
                rcases shOpt with _ | ⟨idx2, rk2, ckS, pend⟩
                · exact hNoneInv r hr
                · supp_norm; subst hr; exact ⟨rfl, Nat.le_succ _, rfl, (hfdOf idx2 rk2 ckS pend).2⟩
          · simp only [htk, decide_false, Bool.false_eq_true, ↓reduceIte]
            have hstep := hM.stepC_eval (.fst (.fst (.snd (.snd .v1))))
              (sGrp .ptDh (.pair (.fst (.snd (.snd (.snd (.snd (.snd .v1)))))) .v0)) ρT
            rw [show (Expr.fst (.fst (.snd (.snd (Expr.v1 (O := AOps)))))).eval ρT = chall.1 from rfl,
              show (sGrp .ptDh (.pair (.fst (.snd (.snd (.snd (.snd (.snd .v1)))))) .v0)).eval ρT = Q from rfl] at hstep
            rw [comp_eval_bind, hstep]
            let rOptGt : Hop2M Pt ℓ (Option (Option ℕ × BitVec 256 × BitVec 256)) := do
              let u ← StateT.lift (hyb.step (Dh.dh coins T))
              let (rk', ck) := rootExpand P.C.F (keyToBytes32 u); return some (none, rk', ck)
            have hrhs_gt : (rhsOf rOptGt).run (gs, aux) =
                (stepOf chall.1 Q >>= fun u =>
                  let (rk', ck) := rootExpand P.C.F (keyToBytes32 u)
                  pure (hop2FinishNoneOut P g sc msg rc rk' ck, (gs, aux))) := by
              dsimp only [rhsOf, rOptGt]
              rw [StateT.run_bind, StateT.run_bind, StateT.run_lift]; simp only [bind_assoc, pure_bind]
              refine bind_congr fun u => ?_; rw [StateT.run_pure, pure_bind]; exact htail_none sc _ _ aux T
            change _ = _ <$> (rhsOf rOptGt).run (gs, aux) ∧ ∀ r ∈ support ((rhsOf rOptGt).run (gs, aux)), _
            rw [hrhs_gt]; refine ⟨?_, fun r hr => ?_⟩
            · simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
              refine bind_congr fun u => ?_; rw [comp_eval_bind_ret]
              exact (hfnOf (uT := BV256) u u aux (.fst (.snd (.snd (.snd .v3)))) rfl).1
            · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr
              rcases hr with ⟨u, -, rfl⟩
              exact ⟨rfl, Nat.le_succ _, rfl, (hfnOf (uT := BV256) u u aux (.fst (.snd (.snd (.snd .v3)))) rfl).2⟩

private theorem hop2RecvC_eval_and_inv (M : HMode (extractPtPrfIface ℓ Pt))
    {stepOf : BitVec 256 → Pt → Hop2Comp Pt (BitVec 256)} (hM : Hop2EvalSpec M stepOf)
    (q k : ℕ) {Γ : List (Ty ASig)} (challE : Expr AOps Γ (hop2ChallTy ℓ Pt))
    (auxE : Expr AOps Γ (hop2AuxTy ℓ Pt)) (gE : Expr AOps Γ GhostStT)
    (cE : Expr AOps Γ (B 32)) (rcE : Expr AOps Γ BV256) (ρ : Env Γ)
    (idA idB : IdentityKey) (gs : Gs) (chall : BitVec 256 × BitVec 256) (aux : Hop2Aux Pt)
    (g : GhostState Bytes) (c : Bytes) (rc : BitVec 256)
    (hchallE : challE.eval ρ = chall) (hauxE : auxE.eval ρ = hop2AuxEnc (ℓ := ℓ) aux)
    (hgE : gE.eval ρ = g) (hcE : cE.eval ρ = c) (hrcE : rcE.eval ρ = rc)
    (hg : PartyReachInv C K g) (hlazy : aux.lazy.length ≤ q) (hmade : aux.made.length ≤ q + 1) :
    let hyb : Hop2Hyb Pt := ⟨k, chall, stepOf chall.1⟩
    (hop2RecvC M q k challE auxE gE cE rcE).eval ρ =
      ((fun r : Hop2Out Pt ℓ × (Gs × Hop2Aux Pt) => (hop2OutEnc (ℓ := ℓ) r.1, hop2AuxEnc (ℓ := ℓ) r.2.2)) <$>
        (hop2Recv P_of(idA, idB) Dh encT decT hyb g c rc).run (gs, aux)) ∧
    (∀ r ∈ support ((hop2Recv P_of(idA, idB) Dh encT decT hyb g c rc).run (gs, aux)), Hop2RecvInv C K gs aux r) := by
  dsimp only; set P := P_of(idA, idB); set hyb : Hop2Hyb Pt := ⟨k, chall, stepOf chall.1⟩
  have hrealRecv : ∀ {Δ : List (Ty ASig)} (g1 : Expr AOps Δ GhostStT) (c1 : Expr AOps Δ (B 32))
      (rc1 : Expr AOps Δ BV256) (aux1 : Expr AOps Δ (hop2AuxTy ℓ Pt)) (ρ' : Env Δ),
      g1.eval ρ' = g → c1.eval ρ' = c → rc1.eval ρ' = rc → aux1.eval ρ' = hop2AuxEnc (ℓ := ℓ) aux →
      (Comp.bind (.ret (.pair aux1 .unit))
        (.bind (M.embedCoin (drReceiveAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt)
            (encT := encT) (decT := decT) (lam := lam) (coinOnlyIface ℓ Pt)
            (.pair (renExpr Var.succ g1) (.pair (renExpr Var.succ c1) (renExpr Var.succ rc1)))))
          (.caseOpt .v0 (.ret (.pair .none (.fst .v1)))
            (.ret (.pair (.some (.pair .v0 .none)) (.fst .v2)))))).eval ρ' =
      pure (hop2OutEnc (ℓ := ℓ) (((sessionSchemeU P ℓ).receive g c rc).map fun r => (r, none)),
        hop2AuxEnc (ℓ := ℓ) aux) := by
    intro Δ g1 c1 rc1 aux1 ρ' hg1 hc1 hrc1 haux1; rw [comp_eval_bind_ret]
    let ρ'1 : Env ([.prod (hop2AuxTy ℓ Pt) .unit] ++ Δ) := .cons (hop2AuxEnc (ℓ := ℓ) aux, ()) ρ'
    rw [show (Expr.pair aux1 .unit).eval ρ' = (hop2AuxEnc (ℓ := ℓ) aux, ()) by simp [Expr.eval, haux1],
      comp_eval_bind, hM.embedCoin_eq, compCoinToPrf_eval_eq_liftM]
    have hdrArg : (Expr.pair (renExpr Var.succ g1) (.pair (renExpr Var.succ c1) (renExpr Var.succ rc1))).eval ρ'1 = (g, (c, rc)) := by
      simp [Expr.eval, renExpr_eval, ρ'1, pullEnv_succ, hg1, hc1, hrc1]
    have hdr := drReceiveAtomicC_eval_params (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) (coinOnlyIface ℓ Pt)
      (.pair (renExpr Var.succ g1) (.pair (renExpr Var.succ c1) (renExpr Var.succ rc1)))
      ρ'1 idA idB (by rw [hdrArg]; exact hg)
    rw [hdrArg] at hdr; rw [hdr, ← liftComp_eq_liftM, liftComp_pure, pure_bind]
    dsimp only [sessionSchemeU]; cases P.receive g c rc <;> rfl
  have hrealInv : ∀ r ∈ support ((pure (((sessionSchemeU P ℓ).receive g c rc).map fun x =>
      (x, (none : Option (Hop2Upd Pt)))) : Hop2M Pt ℓ _).run (gs, aux)), Hop2RecvInv C K gs aux r := by
    intro r hr; simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hr; subst hr
    refine ⟨rfl, Nat.le_succ _, rfl, fun st' t' i' m' uOpt hout => ?_⟩
    dsimp only [sessionSchemeU] at hout
    cases hpr : P.receive g c rc with
    | none => rw [hpr] at hout; simp at hout
    | some quad =>
      rcases quad with ⟨st0, t0, i0, pt0⟩; rw [hpr] at hout
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hout
      exact hout.1.1 ▸ partyReachInv_receive C K rfl rfl hg hpr
  unfold hop2RecvC hop2Recv; rw [comp_eval_bind_ret]
  let t0 : Ty ASig := .prod (hop2ChallTy ℓ Pt) (.prod (hop2AuxTy ℓ Pt) (.prod GhostStT (.prod (B 32) BV256)))
  let ρ0 : Env ([t0] ++ Γ) := .cons (chall, (hop2AuxEnc (ℓ := ℓ) aux, (g, (c, rc)))) ρ
  rw [show (Expr.pair challE (.pair auxE (.pair gE (.pair cE rcE)))).eval ρ =
      (chall, (hop2AuxEnc (ℓ := ℓ) aux, (g, (c, rc)))) by simp [Expr.eval, hchallE, hauxE, hgE, hcE, hrcE],
    comp_eval_caseOpt, show P.codec = protoSignalCodec from rfl]
  have hparse : (sPureOp (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) .signalMsgParse (.fst (.snd (.snd (.snd .v0))))).eval ρ0 =
      match SignalMessage.tryFrom protoSignalCodec c with
      | .ok m => some ((m.messageVersion, (m.senderRatchetKey, (m.counter, m.previousCounter))),
          (m.ciphertext.take c.length, (m.pqRatchet.take c.length, m.addresses.map (·.take c.length))))
      | .error _ => none := rfl
  rw [hparse]
  cases htry : SignalMessage.tryFrom protoSignalCodec c with
  | error _ =>
    refine ⟨by simp only [comp_eval_ret, StateT.run_pure]; rfl, fun r hr => by
      supp_norm; subst hr; exact ⟨rfl, Nat.le_succ _, rfl, fun _ _ _ _ _ h => by cases h⟩⟩
  | ok msg =>
    dsimp only
    let parsedVal : (ReductionDsl.signalParsedT (ℓ := ℓ) (Pt := Pt)).denote :=
      ((msg.messageVersion, (msg.senderRatchetKey, (msg.counter, msg.previousCounter))),
       (msg.ciphertext.take c.length, (msg.pqRatchet.take c.length, msg.addresses.map (·.take c.length))))
    let ρ1 : Env ([ReductionDsl.signalParsedT, t0] ++ Γ) := .cons parsedVal ρ0
    have hpB_eq : ReductionDsl.partyToBool g.party = partyEnc g.party := by cases g.party <;> rfl
    rw [comp_eval_caseOpt, pGet_eval (auxIdx (.fst (.snd (Expr.v1 (O := AOps)))))
        (.fst (sPureOp .ghostStateSplit (.fst (.snd (.snd .v1))))) ρ1 aux.idx g.party rfl hpB_eq,
      StateT.run_bind, StateT.run_get, pure_bind]; dsimp only
    cases hidx : aux.idx g.party with
    | none => exact ⟨by rw [hrealRecv _ _ _ _ ρ1 rfl rfl rfl rfl, StateT.run_pure, map_pure], hrealInv⟩
    | some t =>
      dsimp only; let ρ2 : Env ([.nat, ReductionDsl.signalParsedT, t0] ++ Γ) := .cons t ρ1
      have hneeds : (Expr.letE (.pair (.fst (.snd (.snd .v2))) (.fst (.snd (.fst .v1))))
          (wk1Expr (liftE (needsDHE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT))))).eval ρ2 =
          (g.session.receiverChains.findIdx? (·.senderRatchetKey == msg.senderRatchetKey)).isNone := by
        rw [letE_eval, wk1Expr_eval]
        exact (liftExpr_eval (needsDHE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT))
          (.cons (g, msg.senderRatchetKey) .nil)).trans (eval_needsDHE2EE g msg.senderRatchetKey hg.receiverChains_le)
      rw [comp_eval_ite, hneeds]
      by_cases hnone : (g.session.receiverChains.findIdx? (·.senderRatchetKey == msg.senderRatchetKey)).isNone = true
      · simp only [hnone, ↓reduceIte]
        exact hop2DHC_eval_and_inv M hM q k (.fst .v2) (.fst (.snd .v2)) .v0
          (pGet (auxCoins (.fst (.snd .v2))) (.fst (sPureOp .ghostStateSplit (.fst (.snd (.snd .v2))))))
          (.fst (.snd (.snd .v2))) (.fst (.snd (.fst .v1))) (.fst (.snd (.snd (.snd .v2)))) (.snd (.snd (.snd (.snd .v2))))
          ρ2 idA idB gs chall aux t (aux.coins g.party) g c msg rc
          rfl rfl rfl (pGet_eval (S' := ASig) (O' := AOps) (t := BV256) _ _ ρ2 aux.coins g.party rfl hpB_eq)
          rfl rfl rfl rfl hg hlazy hmade htry hnone
      · simp only [hnone, Bool.false_eq_true, ↓reduceIte]
        exact ⟨by rw [hrealRecv _ _ _ _ ρ2 rfl rfl rfl rfl, StateT.run_pure, map_pure], hrealInv⟩

end Hop2AtomicOps

section Hop2Reductions

set_option linter.unusedSectionVars false

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (C : Crypto) (K : MlKem)
  (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
  (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
  (idA idB : IdentityKey) (lam : Pt)

local notation "ASig" => atomicSig ℓ Pt
local notation "AOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "ESig" => e2eSig ℓ
local notation "EOps" => e2eOps ℓ zeroPqxdhPrims C K decT encT
local notation "Gs" => GameState (GhostState Bytes) (Plain ℓ) Bytes
local notation "HMode" => Hop2Mode (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
  (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
local notation "liftE" => liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh)
  (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
local notation "liftCC" => liftCompCoins (Pt := Pt) (C := C) (K := K) (Dh := Dh)
  (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (I' := coinOnlyIface ℓ Pt) rfl
local notation "lv" => liftVal (Pt := Pt)
local notation "CoinI" => coinOnlyIface ℓ Pt
local notation "PrfI" => extractPtPrfIface ℓ Pt
local notation "EsmRT" => CryptoVerification.E2E.Costed.smRT CryptoVerification.E2E.Costed.GhostStT
local notation "EGhostStT" => CryptoVerification.E2E.Costed.GhostStT
local notation "EPlainT" => CryptoVerification.E2E.Costed.PlainT
local notation "EBV512" => CryptoVerification.E2E.Costed.BV512
local notation "SmSpec" => CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes
local notation "P_of" => paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) idA idB
local notation "Cfg" => configRefuseEarlyBobCorr decT encT
local notation "S_S" => stS C K Dh encPt encT decT lam
local notation "S_Gs" => stGs C K Dh encPt encT decT lam
local notation "S_Aux" => stAux C K Dh encPt encT decT lam
local notation "S_Ch" => stChall C K Dh encPt encT decT lam
local notation "S_Mk" => stMk C K Dh encPt encT decT lam
local notation "dlPre" => dlPreE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT)
local notation "dlPost" => dlPostE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT)
local notation "ijPre" => ijPreE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT)
local notation "ijPost" => ijPostHop2E2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT)
local notation "badAtE2E" => hop2BadAtE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT)
local notation "auxEnc" => hop2AuxEnc (ℓ := ℓ)
local notation "updEnc" => hop2UpdEnc (ℓ := ℓ)
local notation "updDec" => hop2UpdDec (ℓ := ℓ)

private theorem liftM_hop2_map {α β : Type} (f : α → β) (p : ProbComp α) :
    (liftM (f <$> p) : Hop2Comp Pt β) = f <$> (liftM p : Hop2Comp Pt α) := by
  simp only [← liftComp_eq_liftM, liftComp_map]

private theorem support_hop2Lift {α : Type} {st : Gs} {aux : Hop2Aux Pt}
    {m : StateT Gs ProbComp α} {r : α × (Gs × Hop2Aux Pt)}
    (hr : r ∈ support ((hop2Lift (Pt := Pt) m).run (st, aux))) :
    (r.1, r.2.1) ∈ support (m.run st) ∧ r.2.2 = aux := by
  dsimp only [hop2Lift] at hr
  simp only [StateT.run_mk, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr
  rcases hr with ⟨⟨a, gs'⟩, hgs', rfl⟩; rw [← liftComp_eq_liftM, support_liftComp] at hgs'; exact ⟨hgs', rfl⟩

private theorem eval_hop2BadAt_let {Γ : List (Ty ASig)} (ρ : Env Γ)
    (sE : Expr AOps Γ BV256) (gE : Expr AOps Γ GhostStT) (cE : Expr AOps Γ (B 32))
    (s : BitVec 256) (g : GhostState Bytes) (c : Bytes)
    (hs : sE.eval ρ = s) (hg : gE.eval ρ = g) (hc : cE.eval ρ = c) (hreach : PartyReachInv C K g) :
    (Expr.letE (.pair sE (.pair gE cE)) (wk1Expr (liftE badAtE2E))).eval ρ =
      hop2BadAt P_of s g c := by
  rw [letE_eval, wk1Expr_eval, pair_eval, pair_eval, hs, hg, hc]
  exact (liftExpr_eval badAtE2E (.cons (s, (g, c)) .nil)).trans
    (eval_hop2BadAtE2EE (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (decT := decT) (encT := encT)
      _ rfl rfl s g c hreach.receiverChains_le (hreach.aligned.trans_le hreach.receiverChains_le))

theorem hop2DlArmC_eval_and_inv (M : HMode (extractPtPrfIface ℓ Pt))
    {stepOf : BitVec 256 → Pt → Hop2Comp Pt (BitVec 256)} (hM : Hop2EvalSpec M stepOf)
    (q qRem k : ℕ) (s : BitVec 256) (chall : BitVec 256 × BitVec 256)
    (st : Gs) (aux : Hop2Aux Pt) (party : Party) (c : Bytes)
    (hQ : SmReachBounded C K q st) (hRem : SmReachBounded C K qRem st)
    (hAuxQ : Hop2AuxBounded q aux) (hAuxRem : Hop2AuxBounded qRem aux) :
    let hyb : Hop2Hyb Pt := ⟨k, chall, stepOf chall.1⟩
    (hop2DlArmC C K Dh encPt encT decT lam M q k).eval (.cons (hop2FullEnc s chall (st, aux), (partyEnc party, c)) .nil) =
      (fun out : Option (RecvResult (Plain ℓ)) × (Gs × Hop2Aux Pt) =>
        (liftVal (Pt := Pt) (t := EsmRT) (none, (out.1.map recvResultEnc, none)), hop2FullEnc s chall out.2)) <$>
        (hop2Deliver P_of Dh encT decT s hyb (party, c)).run (st, aux) ∧
    (∀ r ∈ support ((hop2Deliver P_of Dh encT decT s hyb (party, c)).run (st, aux)),
      SmReachBounded C K (qRem + 1) r.2.1 ∧ Hop2AuxBounded (qRem + 1) r.2.2) := by
  dsimp only; set P := P_of; set hyb : Hop2Hyb Pt := ⟨k, chall, stepOf chall.1⟩
  let t0 : Ty ASig := .prod (hop2FullStTy ℓ Pt) (.prod .bool (B 32))
  let ρ₀ : Env [t0] := .cons (hop2FullEnc s chall (st, aux), (partyEnc party, c)) .nil
  have hpre : (Expr.letE (.pair (S_Gs (.fst .v0)) (.snd .v0)) (wk1Expr (liftE (dlPre q)))).eval ρ₀ =
      lv ((dlPre q).eval (.cons (e2eGsEnc st, (partyEnc party, c)) .nil)) := by
    rw [letE_eval, wk1Expr_eval]; exact liftExpr_eval (dlPre q) (.cons (e2eGsEnc st, (partyEnc party, c)) .nil)
  unfold hop2DlArmC hop2Deliver
  rw [comp_eval_caseSum, hpre,
    eval_dlPreE2EE q st party c hQ.lists.trans_le, StateT.run_bind, StateT.run_get, pure_bind]; dsimp only
  have hSkip : (pure ((liftVal (Pt := Pt) (t := EsmRT) (none, (none, none))), hop2FullEnc s chall (st, aux)) : Hop2Comp Pt _) =
      (fun out : Option (RecvResult (Plain ℓ)) × _ =>
        (liftVal (Pt := Pt) (t := EsmRT) (none, (out.1.map recvResultEnc, none)), hop2FullEnc s chall out.2)) <$>
        pure ((none : Option (RecvResult (Plain ℓ))), (st, aux)) ∧
      ∀ r ∈ support (pure ((none : Option (RecvResult (Plain ℓ))), (st, aux)) : Hop2Comp Pt _),
        SmReachBounded C K (qRem + 1) r.2.1 ∧ Hop2AuxBounded (qRem + 1) r.2.2 :=
    ⟨by rw [map_pure]; rfl, fun r hr => by
      supp_norm; subst hr; exact ⟨hRem.mono (Nat.le_succ _), hAuxRem.mono (Nat.le_succ _)⟩⟩
  by_cases hwin : st.win
  · simp only [hwin, ↓reduceIte, liftVal, comp_eval_ret, StateT.run_pure]; exact hSkip
  · simp only [hwin, Bool.false_eq_true, ↓reduceIte]
    cases htr : st.inTransit party.other c with
    | none => simp only [liftVal, comp_eval_ret, StateT.run_pure]; exact hSkip
    | some rec_ =>
      dsimp only [liftVal]; rw [StateT.run_bind, StateT.run_lift, bind_assoc]
      let tInr : Ty ASig := .prod GhostStT (liftTy (Pt := Pt) posTy)
      let ρ₁ : Env [tInr, t0] := .cons (st.st party, liftVal (Pt := Pt) (posEnc rec_.pos)) ρ₀
      have hunif : (liftM ($ᵗ (BitVec 256) : ProbComp (BitVec 256)) : Hop2Comp Pt (BitVec 256)) = hop2Unif (Pt := Pt) := rfl
      have hrecvOf := fun rc => hop2RecvC_eval_and_inv M hM q k (S_Ch (.fst .v2)) (S_Aux (.fst .v2))
        (.fst .v1) (.snd (.snd .v2)) .v0 (.cons rc ρ₁ : Env [BV256, tInr, t0])
        idA idB st chall aux (st.st party) c rc rfl rfl rfl rfl rfl (hQ.reach.party party) hAuxQ.1 hAuxQ.2
      refine ⟨?_, fun fin hfin => ?_⟩
      · rw [map_eq_bind_pure_comp]; simp only [Function.comp_def, bind_assoc]
        rw [comp_eval_bind, hM.embedCoin_eq, compCoinToPrf_eval_eq_liftM, draw256Coin_eval, hunif]
        refine bind_congr fun rc => ?_
        let ρ₂ : Env [BV256, tInr, t0] := .cons rc ρ₁
        rw [comp_eval_bind, pure_bind, StateT.run_bind, bind_assoc]; dsimp only; erw [(hrecvOf rc).1]; rw [bind_map_left]
        refine bind_congr_of_mem_support' ((hop2Recv P Dh encT decT hyb (st.st party) c rc).run (st, aux))
          fun ⟨res, gs2, aux2⟩ hr => ?_
        have hgs2 : gs2 = st := ((hrecvOf rc).2 _ hr).1; subst gs2
        rcases res with _ | ⟨⟨st', t', i', m'⟩, uOpt⟩
        · dsimp only [hop2OutEnc, Option.map]; rw [comp_eval_caseOpt]
          dsimp only [Expr.eval, Expr.v0]; rw [env_get_zero, comp_eval_ret]
          have hpostL := liftExpr_eval (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
            (decT := decT) (lam := lam) (dlPost q) (.cons ((e2eGsEnc st, (partyEnc party, c)), (posEnc rec_.pos, none)) .nil)
          dsimp only [stS, stGs, stChall, stMk, hop2FullEnc, Expr.eval, Expr.v0, Expr.v2, Expr.v3, ρ₂, ρ₁, ρ₀]
          simp only [env_get_zero, env_get_succ]; rw [wk1Expr_eval]; erw [hpostL]
          rw [eval_dlPostE2EE q st party c rec_.pos none hQ.lists]; simp [StateT.run_pure, liftVal]
        · dsimp only [hop2OutEnc, Option.map]; rw [comp_eval_caseOpt]
          dsimp only [Expr.eval, Expr.v0]; rw [env_get_zero, comp_eval_ret]
          let outE2E : (drRecvOutT ℓ).denote := some (st', (t', (i', m')))
          let tQuad : Ty ASig := .prod (.prod GhostStT (.prod .nat (.prod .nat PlainT))) (.opt (hop2UpdTy ℓ Pt))
          let ρ₄ : Env [tQuad, hop2RecvResTy ℓ Pt, BV256, tInr, t0] :=
            .cons ((st', (t', (i', m'))), uOpt.map updEnc)
              (.cons (some ((st', (t', (i', m'))), uOpt.map updEnc), auxEnc aux2) ρ₂)
          let badAtE : Expr AOps [tQuad, hop2RecvResTy ℓ Pt, BV256, tInr, t0] .bool :=
            Expr.letE (.pair (S_S (.fst .v4)) (.pair (.fst .v3) (.snd (.snd .v4)))) (wk1Expr (liftE badAtE2E))
          have hbadAtEval : badAtE.eval ρ₄ = hop2BadAt P s (st.st party) c :=
            eval_hop2BadAt_let C K Dh encPt encT decT idA idB lam ρ₄ (S_S (.fst .v4)) (.fst .v3) (.snd (.snd .v4))
              s (st.st party) c rfl rfl rfl (hQ.reach.party party)
          have hcommEval := eval_hop2CommitE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
            (.snd .v1) (.fst (.snd .v4)) (.snd .v0) ρ₄ aux2 party (uOpt.map updEnc) rfl rfl rfl
          rw [show (uOpt.map updEnc).map updDec = uOpt by rcases uOpt with _ | ⟨_, _, _⟩ <;> rfl] at hcommEval
          have hauxEval := eval_auxSetBad C K Dh encPt encT decT lam (hop2CommitE (.snd .v1) (.fst (.snd .v4)) (.snd .v0))
            (orE (auxBad (.snd .v1)) badAtE) ρ₄ (hop2Commit aux2 party uOpt) (aux2.bad || hop2BadAt P s (st.st party) c) hcommEval
            (by rw [orE_eval, eval_auxBad C K Dh encPt encT decT lam (.snd .v1) ρ₄ aux2 rfl, hbadAtEval])
          have hpostEval : (Expr.letE (.pair (.pair (S_Gs (.fst .v4)) (.snd .v4)) (.pair (.snd .v3) (.some (.fst .v0))))
              (wk1Expr (liftE (dlPost q)))).eval ρ₄ =
              lv ((dlPost q).eval (.cons ((e2eGsEnc st, (partyEnc party, c)), (posEnc rec_.pos, outE2E)) .nil)) := by
            rw [letE_eval, wk1Expr_eval]
            exact liftExpr_eval (dlPost q) (.cons ((e2eGsEnc st, (partyEnc party, c)), (posEnc rec_.pos, outE2E)) .nil)
          change pure ((Expr.pair _ _).eval ρ₄) = _; dsimp only [badAtE, Expr.v0] at hpostEval hauxEval
          simp only [pair_eval, stMk, fst_eval, snd_eval, hpostEval,
            eval_dlPostE2EE q st party c rec_.pos outE2E hQ.lists, hauxEval, outE2E,
            StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_pure, pure_bind]; rfl
      · simp only [mem_support_bind_iff, pure_bind, StateT.run_bind] at hfin
        rcases hfin with ⟨rc, -, ⟨res, gs2, aux2⟩, hr, hfin⟩
        have ⟨hgs2, hlazy2, hmade2, hstInv⟩ := (hrecvOf rc).2 _ hr
        dsimp only at hgs2 hlazy2 hmade2 hstInv; subst gs2
        have hlazyRem : aux2.lazy.length ≤ qRem + 1 := by have := hAuxRem.1; bound_solve
        have hmadeRem : aux2.made.length ≤ qRem + 1 := hmade2.symm ▸ hAuxRem.2
        rcases res with _ | ⟨⟨st', t', i', m'⟩, uOpt⟩
        · supp_norm; subst hfin; exact ⟨hRem.mono (Nat.le_succ qRem), ⟨hlazyRem, by bound_solve⟩⟩
        · simp only [StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_pure, pure_bind,
            support_pure, Set.mem_singleton_iff] at hfin; subst hfin
          exact ⟨smReachBounded_accept C K hRem party (hstInv st' t' i' m' uOpt rfl) rec_.pos,
            hop2AuxBounded_commit party uOpt hlazyRem hmadeRem⟩

theorem hop2IjArmC_eval_and_inv (M : HMode (extractPtPrfIface ℓ Pt))
    {stepOf : BitVec 256 → Pt → Hop2Comp Pt (BitVec 256)} (hM : Hop2EvalSpec M stepOf)
    (q qRem qep k : ℕ) (s : BitVec 256) (chall : BitVec 256 × BitVec 256)
    (st : Gs) (aux : Hop2Aux Pt) (party : Party) (c : Bytes)
    (hQ : SmReachBounded C K q st) (hRem : SmReachBounded C K qRem st)
    (hAuxQ : Hop2AuxBounded q aux) (hAuxRem : Hop2AuxBounded qRem aux) :
    let hyb : Hop2Hyb Pt := ⟨k, chall, stepOf chall.1⟩
    (hop2IjArmC C K Dh encPt encT decT lam M q qep k).eval (.cons (hop2FullEnc s chall (st, aux), (partyEnc party, c)) .nil) =
      (fun out : Option (RecvResult (Plain ℓ)) × (Gs × Hop2Aux Pt) =>
        (liftVal (Pt := Pt) (t := EsmRT) (none, (out.1.map recvResultEnc, none)), hop2FullEnc s chall out.2)) <$>
        (hop2Inject P_of Dh encT decT qep s hyb (party, c)).run (st, aux) ∧
    (∀ r ∈ support ((hop2Inject P_of Dh encT decT qep s hyb (party, c)).run (st, aux)),
      SmReachBounded C K (qRem + 1) r.2.1 ∧ Hop2AuxBounded (qRem + 1) r.2.2) := by
  dsimp only; set P := P_of; set hyb : Hop2Hyb Pt := ⟨k, chall, stepOf chall.1⟩
  let t0 : Ty ASig := .prod (hop2FullStTy ℓ Pt) (.prod .bool (B 32))
  let ρ₀ : Env [t0] := .cons (hop2FullEnc s chall (st, aux), (partyEnc party, c)) .nil
  have hpre : (Expr.letE (.pair (S_Gs (.fst .v0)) (.snd .v0)) (wk1Expr (liftE (ijPre q (2 + 1))))).eval ρ₀ =
      lv ((ijPre q (2 + 1)).eval (.cons (e2eGsEnc st, (partyEnc party, c)) .nil)) := by
    rw [letE_eval, wk1Expr_eval]; exact liftExpr_eval (ijPre q (2 + 1)) (.cons (e2eGsEnc st, (partyEnc party, c)) .nil)
  unfold hop2IjArmC hop2Inject
  rw [comp_eval_caseSum, hpre,
    eval_ijPreE2EE q (2 + 1) st party c hQ.lists.trans_le, StateT.run_bind, StateT.run_get, pure_bind]; dsimp only [Nat.reduceAdd]
  by_cases href : st.win || (st.inTransit party.other c).isSome || !(st.safeInj 3) ||
      !(ratchetKeyAdmissible protoSignalCodec decT encT c)
  · simp only [href, ↓reduceIte, liftVal, comp_eval_ret, StateT.run_pure, map_pure]
    exact ⟨rfl, fun r hr => by supp_norm; subst hr; exact ⟨hRem.mono (Nat.le_succ _), hAuxRem.mono (Nat.le_succ _)⟩⟩
  · simp only [href, Bool.false_eq_true, ↓reduceIte, liftVal]; rw [StateT.run_bind, StateT.run_lift, bind_assoc]
    let ρ₁ : Env [GhostStT, t0] := .cons (st.st party) ρ₀
    have hunif : (liftM ($ᵗ (BitVec 256) : ProbComp (BitVec 256)) : Hop2Comp Pt (BitVec 256)) = hop2Unif (Pt := Pt) := rfl
    have hrecvOf := fun rc => hop2RecvC_eval_and_inv M hM q k (S_Ch (.fst .v2)) (S_Aux (.fst .v2))
      .v1 (.snd (.snd .v2)) .v0 (.cons rc ρ₁ : Env [BV256, GhostStT, t0])
      idA idB st chall aux (st.st party) c rc rfl rfl rfl rfl rfl (hQ.reach.party party) hAuxQ.1 hAuxQ.2
    refine ⟨?_, fun fin hfin => ?_⟩
    · rw [map_eq_bind_pure_comp]; simp only [Function.comp_def, bind_assoc]
      rw [comp_eval_bind, hM.embedCoin_eq, compCoinToPrf_eval_eq_liftM, draw256Coin_eval, hunif]
      refine bind_congr fun rc => ?_
      let ρ₂ : Env [BV256, GhostStT, t0] := .cons rc ρ₁
      rw [comp_eval_bind, pure_bind, StateT.run_bind, bind_assoc]; dsimp only; erw [(hrecvOf rc).1]; rw [bind_map_left]
      refine bind_congr_of_mem_support' ((hop2Recv P Dh encT decT hyb (st.st party) c rc).run (st, aux))
        fun ⟨res, gs2, aux2⟩ hr => ?_
      have hgs2 : gs2 = st := ((hrecvOf rc).2 _ hr).1; subst gs2
      rcases res with _ | ⟨⟨st', t', i', m'⟩, uOpt⟩
      · dsimp only [hop2OutEnc, Option.map]; rw [comp_eval_caseOpt]
        dsimp only [Expr.eval, Expr.v0]; rw [env_get_zero, comp_eval_ret]
        have hpostL := liftExpr_eval (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) (ijPost q 3 qep) (.cons ((e2eGsEnc st, (partyEnc party, c)), none) .nil)
        dsimp only [stS, stGs, stChall, stMk, hop2FullEnc, Expr.eval, Expr.v0, Expr.v3, ρ₂, ρ₁, ρ₀]
        simp only [env_get_zero, env_get_succ]; rw [wk1Expr_eval]; erw [hpostL]
        rw [eval_ijPostHop2E2EE q 3 qep st party c none hQ.lists]; simp [StateT.run_pure, liftVal]
      · dsimp only [hop2OutEnc, Option.map]; rw [comp_eval_caseOpt]
        dsimp only [Expr.eval, Expr.v0]; rw [env_get_zero, comp_eval_ret]
        let outE2E : (drRecvOutT ℓ).denote := some (st', (t', (i', m')))
        let tQuad : Ty ASig := .prod (.prod GhostStT (.prod .nat (.prod .nat PlainT))) (.opt (hop2UpdTy ℓ Pt))
        let ρ₄ : Env [tQuad, hop2RecvResTy ℓ Pt, BV256, GhostStT, t0] :=
          .cons ((st', (t', (i', m'))), uOpt.map updEnc)
            (.cons (some ((st', (t', (i', m'))), uOpt.map updEnc), auxEnc aux2) ρ₂)
        let badAtE : Expr AOps [tQuad, hop2RecvResTy ℓ Pt, BV256, GhostStT, t0] .bool :=
          Expr.letE (.pair (S_S (.fst .v4)) (.pair .v3 (.snd (.snd .v4)))) (wk1Expr (liftE badAtE2E))
        have hbadAtEval : badAtE.eval ρ₄ = hop2BadAt P s (st.st party) c :=
          eval_hop2BadAt_let C K Dh encPt encT decT idA idB lam ρ₄ (S_S (.fst .v4)) .v3 (.snd (.snd .v4))
            s (st.st party) c rfl rfl rfl (hQ.reach.party party)
        let aux1 : Hop2Aux Pt := { aux2 with bad := aux2.bad || hop2BadAt P s (st.st party) c }
        have haux1Eval := eval_auxSetBad C K Dh encPt encT decT lam (.snd .v1)
          (orE (auxBad (.snd .v1)) badAtE) ρ₄ aux2 (aux2.bad || hop2BadAt P s (st.st party) c) rfl
          (by rw [orE_eval, eval_auxBad C K Dh encPt encT decT lam (.snd .v1) ρ₄ aux2 rfl, hbadAtEval])
        have hcommEval := eval_hop2CommitE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
          (auxSetBad (.snd .v1) (orE (auxBad (.snd .v1)) badAtE)) (.fst (.snd .v4)) (.snd .v0) ρ₄
          aux1 party (uOpt.map updEnc) haux1Eval rfl rfl
        rw [show (uOpt.map updEnc).map updDec = uOpt by rcases uOpt with _ | ⟨_, _, _⟩ <;> rfl] at hcommEval
        have hpostEval : (Expr.letE (.pair (.pair (S_Gs (.fst .v4)) (.snd .v4)) (.some (.fst .v0)))
            (wk1Expr (liftE (ijPost q 3 qep)))).eval ρ₄ =
            lv ((ijPost q 3 qep).eval (.cons ((e2eGsEnc st, (partyEnc party, c)), outE2E) .nil)) := by
          rw [letE_eval, wk1Expr_eval]
          exact liftExpr_eval (ijPost q 3 qep) (.cons ((e2eGsEnc st, (partyEnc party, c)), outE2E) .nil)
        have hlv : ∀ (a : (EsmRT).denote) (b : (e2eGsTy ℓ).denote) (f : Bool),
            liftVal (Pt := Pt) (t := .prod EsmRT (.prod (e2eGsTy ℓ) .bool)) (a, (b, f)) = (lv a, (lv b, f)) := fun _ _ _ => rfl
        change pure ((Expr.pair _ _).eval ρ₄) = _; dsimp only [badAtE, aux1, Expr.v0] at hpostEval haux1Eval hcommEval
        simp only [pair_eval, stMk, fst_eval, snd_eval, ite_eval, hpostEval,
          eval_ijPostHop2E2EE q 3 qep st party c outE2E hQ.lists, hlv, haux1Eval, hcommEval, outE2E,
          StateT.run_bind, StateT.run_get, pure_bind]
        by_cases hqep : qep + 1 < t'
        · simp only [hqep, ↓reduceIte, Bool.false_eq_true, StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind]; rfl
        · by_cases htriv : st.trivial 3 ⟨party.other, t', i'⟩
          · simp only [hqep, htriv, ↓reduceIte, StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind]; rfl
          · simp only [hqep, htriv, ↓reduceIte, Bool.false_eq_true, StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind]; rfl
    · simp only [mem_support_bind_iff, pure_bind, StateT.run_bind] at hfin
      rcases hfin with ⟨rc, -, ⟨res, gs2, aux2⟩, hr, hfin⟩
      have ⟨hgs2, hlazy2, hmade2, hstInv⟩ := (hrecvOf rc).2 _ hr
      dsimp only at hgs2 hlazy2 hmade2 hstInv; subst gs2
      have hlazyRem : aux2.lazy.length ≤ qRem + 1 := by have := hAuxRem.1; bound_solve
      have hmadeRem : aux2.made.length ≤ qRem + 1 := hmade2.symm ▸ hAuxRem.2
      rcases res with _ | ⟨⟨st', t', i', m'⟩, uOpt⟩
      · supp_norm; subst hfin; exact ⟨hRem.mono (Nat.le_succ qRem), ⟨hlazyRem, by bound_solve⟩⟩
      · simp only [StateT.run_bind, StateT.run_get, pure_bind] at hfin
        split_ifs at hfin <;>
          (simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, support_pure, Set.mem_singleton_iff] at hfin; subst hfin)
        · exact ⟨hRem.mono (Nat.le_succ qRem), ⟨hlazyRem, by bound_solve⟩⟩
        · exact ⟨smReachBounded_accept C K hRem party (hstInv st' t' i' m' uOpt rfl) ⟨party.other, t', i'⟩,
            hop2AuxBounded_commit party uOpt hlazyRem hmadeRem⟩
        · exact ⟨⟨⟨hRem.reach.alice, hRem.reach.bob⟩, (hRem.lists.setWin true).mono (Nat.le_succ qRem)⟩,
            ⟨hlazyRem, by bound_solve⟩⟩

private theorem hop2CoinArm_eval_and_inv {tIn : Ty ESig} {sq : (SmSpec).Domain}
    {qRem : ℕ} {s : BitVec 256} {chall : BitVec 256 × BitVec 256} {st : Gs} {aux : Hop2Aux Pt}
    (hAuxRem : Hop2AuxBounded qRem aux)
    (armC : Comp EOps (coinE2EIface CoinI) [tIn] (.prod EsmRT (e2eGsTy ℓ)))
    (argE2E : tIn.denote) (argA : (liftTy (Pt := Pt) tIn).denote)
    (harg : Env.cons (t := liftTy (Pt := Pt) tIn) argA .nil = liftEnv (Pt := Pt) (.cons argE2E .nil))
    (m : StateT Gs ProbComp ((SmSpec).Range sq))
    (harm : armC.eval (.cons argE2E .nil) =
      Prod.map (smRenc (ℓ := ℓ) (stT := EGhostStT) id sq) e2eGsEnc <$>
        (coinE2EIface CoinI).liftP (m.run st))
    (hinv : ∀ z ∈ support (m.run st), SmReachBounded C K (qRem + 1) z.2) :
    ((liftM ((liftCC armC).eval (.cons argA .nil)) : Hop2Comp Pt _) >>= fun p =>
        pure (p.1, (s, (p.2, (hop2AuxEnc (ℓ := ℓ) aux, chall))))) =
      (fun out => (lv (smRenc (ℓ := ℓ) (stT := EGhostStT) id sq out.1),
        hop2FullEnc (ℓ := ℓ) s chall out.2)) <$> (hop2Lift (Pt := Pt) m).run (st, aux) ∧
    (∀ r ∈ support ((hop2Lift (Pt := Pt) m).run (st, aux)),
      SmReachBounded C K (qRem + 1) r.2.1 ∧ Hop2AuxBounded (qRem + 1) r.2.2) := by
  have hstep := liftCompCoins_eval (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) (I' := CoinI) rfl armC (.cons argE2E .nil)
  rw [harg, hstep, harm, show (coinE2EIface CoinI).liftP (m.run st) = m.run st from
      coinOnlyIface_liftP (ℓ := ℓ) (Pt := Pt) _, liftM_hop2_map, liftM_hop2_map]
  refine ⟨?_, fun r hr => by
    obtain ⟨hgs', haux'⟩ := support_hop2Lift hr
    exact ⟨hinv _ hgs', haux' ▸ hAuxRem.mono (Nat.le_succ qRem)⟩⟩
  simp only [hop2Lift, StateT.run_mk, map_eq_bind_pure_comp, Function.comp_def,
    bind_assoc, pure_bind, Prod.map]
  exact bind_congr fun ⟨_, _⟩ => rfl

private theorem hop2StepC_eval_and_inv (M : HMode PrfI)
    {stepOf : BitVec 256 → Pt → Hop2Comp Pt (BitVec 256)} (hM : Hop2EvalSpec M stepOf)
    (q qRem qep k : ℕ) (s : BitVec 256) (chall : BitVec 256 × BitVec 256)
    (st : Gs) (aux : Hop2Aux Pt) (sq : (SmSpec).Domain)
    (hQ : SmReachBounded C K q st) (hRem : SmReachBounded C K qRem st)
    (hAuxQ : Hop2AuxBounded q aux) (hAuxRem : Hop2AuxBounded qRem aux) :
    let hyb : Hop2Hyb Pt := ⟨k, chall, stepOf chall.1⟩
    (hop2StepC C K Dh encPt encT decT lam M q qep k).eval
      (.cons (hop2FullEnc (ℓ := ℓ) s chall (st, aux)) (.cons ((e2eSessionCodec ℓ Pt).qenc sq) .nil)) =
      (fun out : (SmSpec).Range sq × (Gs × Hop2Aux Pt) =>
        (lv (smRenc (ℓ := ℓ) (stT := EGhostStT) id sq out.1),
         hop2FullEnc (ℓ := ℓ) s chall out.2)) <$>
        (hop2Impl P_of Dh encT decT qep s hyb (.inr sq)).run (st, aux) ∧
    (∀ r ∈ support ((hop2Impl P_of Dh encT decT qep s hyb (.inr sq)).run (st, aux)),
      SmReachBounded C K (qRem + 1) r.2.1 ∧ Hop2AuxBounded (qRem + 1) r.2.2) := by
  intro hyb
  let hooks := spqrDslHooks ℓ zeroPqxdhPrims C K decT encT
  let coins := coinE2ESamplers (C := C) (K := K) (decT := decT) (encT := encT) CoinI
  have hparty : ∀ p : Party, ReductionDsl.partyToBool p = partyEnc p := fun p => by cases p <;> rfl
  change (hop2StepC C K Dh encPt encT decT lam M q qep k).eval
      (.cons (hop2FullEnc (ℓ := ℓ) s chall (st, aux)) (.cons (t := smQT) (ReductionDsl.smQenc sq) .nil)) = _ ∧ _
  rcases sq with (((⟨party, m, optR⟩ | ⟨party, m0, m1, optR⟩) | ⟨party, c⟩) | ⟨party, c⟩) | party
  · dsimp only [hop2StepC, hop2Impl, ReductionDsl.smQenc]
    rw [comp_eval_caseSum]; simp only [Expr.eval, Expr.v1, Env.get]
    rw [comp_eval_bind_ret, comp_eval_bind, hM.embedCoin_eq, compCoinToPrf_eval_eq_liftM, wk1Comp_eval]
    simp only [comp_eval_ret, stS, stGs, stAux, stChall, stMk, hop2FullEnc,
      Expr.eval, Expr.v0, Expr.v3, Env.get, hparty]
    let tTr : Ty ESig := .prod (e2eGsTy ℓ) (.prod .bool (.prod EPlainT (.opt EBV512)))
    exact hop2CoinArm_eval_and_inv (sq := .inl (.inl (.inl (.inl (party, m, optR)))))
      C K Dh encPt encT decT lam hAuxRem
      (drTrArmC hooks coins q (2 + 1) qep (.fst .v0 : Expr EOps [tTr] (e2eGsTy ℓ)) (.snd .v0))
      (e2eGsEnc st, (partyEnc party, (m, optR))) (lv (e2eGsEnc st), (partyEnc party, (m, optR)))
      (by cases optR <;> rfl)
      (transmitR (sessionSchemeU P_of ℓ) 3 qep Cfg (party, m, optR))
      (drTrArmC_eval hooks coins q (2 + 1) qep (.fst (.var .zero) : Expr EOps [tTr] (e2eGsTy ℓ)) (.snd (.var .zero))
        (.cons (e2eGsEnc st, (partyEnc party, (m, optR))) .nil) idA idB s st party m optR hQ rfl rfl)
      (fun _ h => smReachBounded_transmitR C K idA idB ℓ 3 qep qRem s Cfg (party, m, optR) hRem h)
  · dsimp only [hop2StepC, hop2Impl, ReductionDsl.smQenc]
    repeat (rw [comp_eval_caseSum]; simp only [Expr.eval, Expr.v0, Expr.v1, Env.get])
    rw [comp_eval_bind_ret, comp_eval_bind, hM.embedCoin_eq, compCoinToPrf_eval_eq_liftM, wk1Comp_eval]
    simp only [comp_eval_ret, stS, stGs, stAux, stChall, stMk, hop2FullEnc,
      Expr.eval, Expr.v2, Expr.v4, Env.get, hparty]
    let tCh : Ty ESig := .prod (e2eGsTy ℓ) (.prod .bool (.prod EPlainT (.prod EPlainT (.opt EBV512))))
    exact hop2CoinArm_eval_and_inv (sq := .inl (.inl (.inl (.inr (party, m0, m1, optR)))))
      C K Dh encPt encT decT lam hAuxRem
      (drChArmC hooks coins q (2 + 1) qep (.fst .v0 : Expr EOps [tCh] (e2eGsTy ℓ)) (.snd .v0))
      (e2eGsEnc st, (partyEnc party, (m0, (m1, optR))))
      (lv (e2eGsEnc st), (partyEnc party, (m0, (m1, optR))))
      (by cases optR <;> rfl)
      (challR (sessionSchemeU P_of ℓ) 3 qep Cfg (party, m0, m1, optR))
      (drChArmC_eval hooks coins q (2 + 1) qep (.fst (.var .zero) : Expr EOps [tCh] (e2eGsTy ℓ)) (.snd (.var .zero))
        (.cons (e2eGsEnc st, (partyEnc party, (m0, (m1, optR)))) .nil) idA idB s st party m0 m1 optR hQ rfl rfl)
      (fun _ h => smReachBounded_challR C K idA idB ℓ 3 qep qRem s Cfg (party, m0, m1, optR) hRem h)
  · dsimp only [hop2StepC, hop2Impl, ReductionDsl.smQenc, smRenc]
    repeat (rw [comp_eval_caseSum]; simp only [Expr.eval, Expr.v0, Expr.v1, Env.get])
    rw [comp_eval_bind_ret, wk1Comp_eval]; simp only [Expr.eval, Expr.v3, Env.get, hparty]
    exact hop2DlArmC_eval_and_inv C K Dh encPt encT decT idA idB lam M hM
      q qRem k s chall st aux party c hQ hRem hAuxQ hAuxRem
  · dsimp only [hop2StepC, hop2Impl, ReductionDsl.smQenc, smRenc]
    repeat (rw [comp_eval_caseSum]; simp only [Expr.eval, Expr.v0, Expr.v1, Env.get])
    rw [comp_eval_bind_ret, wk1Comp_eval]; simp only [Expr.eval, Expr.v4, Env.get, hparty]
    exact hop2IjArmC_eval_and_inv C K Dh encPt encT decT idA idB lam M hM
      q qRem qep k s chall st aux party c hQ hRem hAuxQ hAuxRem
  · dsimp only [hop2StepC, hop2Impl, ReductionDsl.smQenc]
    repeat (rw [comp_eval_caseSum]; simp only [Expr.eval, Expr.v0, Expr.v1, Env.get])
    rw [comp_eval_bind_ret, comp_eval_bind, hM.embedCoin_eq, compCoinToPrf_eval_eq_liftM, wk1Comp_eval]
    simp only [comp_eval_ret, stS, stGs, stAux, stChall, stMk, hop2FullEnc,
      Expr.eval, Expr.v4, Expr.v6, Env.get, hparty]
    let tCr : Ty ESig := .prod (e2eGsTy ℓ) .bool
    exact hop2CoinArm_eval_and_inv (sq := .inr party) C K Dh encPt encT decT lam hAuxRem
      (drCrArmC (I := coinE2EIface CoinI) (P := zeroPqxdhPrims) (C := C) (K := K)
        (decT := decT) (encT := encT) q (.fst .v0 : Expr EOps [tCr] (e2eGsTy ℓ)) (.snd .v0))
      (e2eGsEnc st, partyEnc party) (lv (e2eGsEnc st), partyEnc party) rfl
      (corrR Cfg party)
      (by dsimp only [Expr.v0]
          rw [drCrArmC_eval (I := coinE2EIface CoinI) (P := zeroPqxdhPrims) (C := C) (K := K)
            (decT := decT) (encT := encT) q (.fst (.var .zero) : Expr EOps [tCr] (e2eGsTy ℓ))
            (.snd (.var .zero)) (.cons (e2eGsEnc st, partyEnc party) .nil) st party hQ.lists rfl rfl]
          congr 1; ext ⟨st?, _⟩ <;> simp [smRenc])
      (fun _ h => smReachBounded_corrR C K ℓ qRem Cfg party hRem h)

private theorem hop2GameRed_eval (M : HMode PrfI)
    {stepOf : BitVec 256 → Pt → Hop2Comp Pt (BitVec 256)} (hM : Hop2EvalSpec M stepOf)
    (q qep k : ℕ) (s : BitVec 256) (chall : BitVec 256 × BitVec 256)
    (A : CryptoGames.SM.Adversary (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
    (hA : MakesAtMostQueries A q) :
    (hop2GameRed (ℓ := ℓ) C K Dh encPt encT decT idA idB lam M q qep k).eval (fun _ => A) (s, chall) =
    hop2Game P_of ℓ Dh encT decT qep s ⟨k, chall, stepOf chall.1⟩ A := by
  let hyb : Hop2Hyb Pt := ⟨k, chall, stepOf chall.1⟩
  let so := hop2Impl (ℓ := ℓ) P_of Dh encT decT qep s hyb
  let enc := hop2FullEnc (ℓ := ℓ) (Pt := Pt) s chall
  let Inv : ℕ → Gs × Hop2Aux Pt → Prop :=
    fun m ga => m ≤ q ∧ SmReachBounded C K (q - m) ga.1 ∧ Hop2AuxBounded (q - m) ga.2
  have hinitBoth := hop2InitBodyC_eval_and_inv (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT idA idB lam k s chall
  have hsim := eval_eq_simulateQ_of_enc
    (hop2GameRed (ℓ := ℓ) C K Dh encPt encT decT idA idB lam M q qep k)
    enc Inv (hop2InitImpl (ℓ := ℓ) (Pt := Pt) C K Dh idA idB k) so
    (fun ga _ => (pure ga.2.bad : Hop2Comp Pt Bool))
    q (s, chall) (by dsimp only [hop2GameRed]; rw [hM.embedCoin_eq]; exact hinitBoth.1)
    (fun r hr => ⟨Nat.le_refl q, by rw [Nat.sub_self]; exact hinitBoth.2 r hr⟩) (fun _ _ => rfl)
    (fun m sq ⟨st, aux⟩ hga => by
      have hstep := hop2StepC_eval_and_inv C K Dh encPt encT decT idA idB lam M hM
        q (q - (m + 1)) qep k s chall st aux sq
        (hga.2.1.mono (by bound_solve)) hga.2.1 (hga.2.2.mono (by bound_solve)) hga.2.2
      refine ⟨?_, fun r hr => ?_⟩
      · change ((hop2StepC C K Dh encPt encT decT lam M q qep k).eval
              (.cons (enc (st, aux)) (.cons ((e2eSessionCodec ℓ Pt).qenc sq) .nil)) >>=
            fun p => pure ((e2eSessionCodec ℓ Pt).rdec sq p.1, p.2)) =
          Prod.map id enc <$> (so (.inr sq)).run (st, aux)
        rw [hstep.1]; simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
        exact bind_congr fun ⟨ans, _⟩ =>
          congrArg pure (Prod.ext (e2eSessionCodec_rdec_liftVal_smRenc Pt sq ans) rfl)
      · have hr' := hstep.2 r hr; have heq : q - (m + 1) + 1 = q - m := by bound_solve
        exact ⟨by bound_solve, heq ▸ hr'.1, heq ▸ hr'.2⟩)
    (fun _ _ _ => rfl)
    (fun {m n} _ hmn hn => ⟨by bound_solve, hn.2.1.mono (by bound_solve), hn.2.2.mono (by bound_solve)⟩)
    (fun _ => A) (fun _ => isQueryBoundP_of_makesAtMostQueries hA)
  rw [hsim]; unfold hop2Game hop2InitImpl; simp only [bind_assoc, pure_bind]
  refine bind_congr fun _ => bind_congr fun _ => bind_congr fun _ =>
    bind_congr fun _ => bind_congr fun _ => bind_congr fun _ => bind_congr fun x => by cases x; rfl

/-- Exact `evalSpkSwapPrgHybrid` agreement of `hop2PrgRedK` for all `k < spkSwapHybridCount`. -/
theorem hop2PrgRedK_eval (ℓ q qep k : ℕ) (s : BitVec 256)
    (A : CryptoGames.SM.Adversary (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
    (hk : k < spkSwapHybridCount) (hA : MakesAtMostQueries A q) (hℓ : ℓ < 10 ^ 6) :
    evalSpkSwapPrgHybrid (hop2PrgRedK (Pt := Pt) C K Dh encPt encT decT idA idB lam ℓ q qep k) s A =
    CryptoVerification.E2E.hop2PrgRedK P_of ℓ Dh encPt encT decT qep s k A := by
  have hk16 : k < 16 := by unfold spkSwapHybridCount at hk; bound_solve
  funext chall; dsimp only [evalSpkSwapPrgHybrid]; unfold hop2PrgRedK
  simp only [hℓ, hk16, and_self, ↓reduceIte, hop2PrgRedKReal]
  let prfReal : QueryImpl (prfSpec Pt (BitVec 256)) ProbComp := fun I => pure ((extractPRF C.F encPt).tag chall.1 I)
  rw [eval_redCoinToPrf (hop2GameRed (ℓ := ℓ) C K Dh encPt encT decT idA idB lam (prgCoinMode (ℓ := ℓ) (Pt := Pt)) q qep k)
      prfReal (fun _ => A) (s, chall),
    redCoinToPrf_hop2GameRed_prgCoinMode C K Dh encPt encT decT idA idB lam q qep k,
    hop2GameRed_eval C K Dh encPt encT decT idA idB lam (prgLiftedMode (ℓ := ℓ) (Pt := Pt))
      prgLiftedMode_evalSpec q qep k s chall A hA]; rfl

theorem hop2PrfRedK_eval (ℓ q qep k : ℕ) (s : BitVec 256)
    (A : CryptoGames.SM.Adversary (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
    (hk : k < spkSwapHybridCount) (hA : MakesAtMostQueries A q) (hℓ : ℓ < 10 ^ 6) :
    evalSpkSwapPrfHybrid (hop2PrfRedK (Pt := Pt) C K Dh encPt encT decT idA idB lam ℓ q qep k) s A =
    CryptoVerification.E2E.hop2PrfRedK P_of ℓ Dh encT decT qep s k A := by
  have hk16 : k < 16 := by unfold spkSwapHybridCount at hk; bound_solve
  dsimp only [evalSpkSwapPrfHybrid]; unfold hop2PrfRedK; simp only [hℓ, hk16, and_self, ↓reduceIte]
  let RG := hop2GameRed (ℓ := ℓ) C K Dh encPt encT decT idA idB lam (prfOracleMode (ℓ := ℓ) (Pt := Pt)) q qep k
  have hinit : (hop2InitPrfC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT idA idB lam k).eval (.cons s .nil) =
      (do let r ← hop2Unif (Pt := Pt); let c ← hop2Unif (Pt := Pt); RG.init.eval (.cons (s, (r, c)) .nil)) := by
    dsimp only [hop2InitPrfC, RG, hop2GameRed, prfOracleMode, compCoinToPrf]
    rw [compCoinToPrf_wk1Comp]; simp only [comp_eval_bind, compCoinToPrf_eval_eq_liftM, draw256Coin_eval, wk1Comp_eval]; rfl
  dsimp only [CostedReduction.eval, hop2PrfRedKReal, RG, hop2GameRed] at hinit ⊢
  rw [hinit]; simp only [bind_assoc]; unfold CryptoVerification.E2E.hop2PrfRedK
  refine bind_congr fun r => bind_congr fun c =>
    hop2GameRed_eval C K Dh encPt encT decT idA idB lam (prfOracleMode (ℓ := ℓ) (Pt := Pt))
      prfOracleMode_evalSpec q qep k s (r, c) A hA

end Hop2Reductions

end Computational.Proofs.Game.PromotedCostedReds.SpkHop2RInProg
