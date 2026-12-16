/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Game.PromotedCostedReds.UniformStartDistinguisherProg -- proof-setup: allow-public-import
public import Computational.Proofs.SpecLemmas.Session.ACD19.Ratchet.LibsignalSim -- proof-setup: allow-public-import
import Computational.Proofs.Game.PromotedCostedReds.DrSessionSimSize
public import Computational.Proofs.E2E.Dsl.DrSessionSim -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.SpqrSim -- proof-setup: allow-public-import
public import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge -- proof-setup: allow-public-import
public import Computational.Proofs.Game.PromotedCostedReds.SessionProgCommon -- proof-setup: allow-public-import
import Computational.Proofs.ReductionDsl.SM.GameCosted
import Computational.Proofs.Tactics.RdslBoundTactic

/-!
# Promoted `CostedReduction` Witness for `epoch0Distinguisher`

Constructs `epoch0Red`, the `ReductionDsl.CostedReduction` witness over `atomicSessionOps` and
`coinOnlyIface` for `epoch0Distinguisher`, and proves `GRedBounded` and exact `.eval` agreement
for bounded-query adversaries.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Game.PromotedCostedReds.Epoch0DistinguisherProg

open OracleSpec OracleComp
open _root_.ReductionDsl (Ty Env Iface Expr Comp CostedReduction bits
  atomicSessionOps coinOnlyIface e2eSessionCodec BV256)
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.Ratchet (RootKey)
open CryptoGames.Ratchet.LibsignalInst (ratchetKeyAdmissible)
open CryptoGames.Ratchet.LibsignalSim (configEpoch0Distinguisher epoch0Distinguisher)
open CryptoGames.SM (GameState injectR corrR oracleImplR runR MakesAtMostQueries
  partyEnc posTy posEnc orE isSomeE otherE pGet
  pair_eval some_eval orE_eval isSomeE_eval otherE_eval pGet_eval ite_eval)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey GhostState)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalSpqrV1 (MlKem spqrV1SessionUniformCoins)
open CryptoVerification.LibsignalSession (ratchetCostBudget GRedBounded)
open CryptoVerification.E2E (Bytes paramsIdsWithSpqr paramsV1 sessionSchemeFixedSpk)
open CryptoVerification.E2E.Costed (e2eSig e2eOps E2EPureOp GhostStT PlainT B smQT smQenc smRT)
open Computational.Proofs.E2E.Dsl.TablesHonest (e2ePureOp eval_e2ePureOp
  cost_e2ePureOp size_e2ePureOp)
open Computational.Proofs.E2E.Dsl.SmReachInvParty (PartyReachInv)
open Computational.Proofs.E2E.Dsl.SmReachInv (SmReachBounded)
open Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping (partyToBool_eq_partyEnc
  smRenc recvResultRejE recvResultAccE smRRecvE smRCorrE
  eval_recvResultRejE eval_recvResultAccE eval_smRRecvE
  cost_recvResultRejE cost_recvResultAccE cost_smRRecvE cost_smRCorrE
  ratchetKeyAdmissibleE eval_ratchetKeyAdmissibleE cost_ratchetKeyAdmissibleE
  e2eGsTy e2eGsEnc e2eGsSt e2eGsWin e2eGsMaxAcc e2eGsCorrs
  e2eGsSetWin eval_e2eGsSetWin cost_e2eGsSetWin_le
  e2eSafeInjE eval_e2eSafeInjE cost_e2eSafeInjE_le
  e2eInTransitE eval_e2eInTransitE cost_e2eInTransitE_le
  e2eAcceptE eval_e2eAcceptE cost_e2eAcceptE_le
  e2eTrivialE eval_e2eTrivialE cost_e2eTrivialE_le
  e2eCorrAllowedE cost_e2eCorrAllowedE_le
  e2eInWindowE cost_e2eInWindowE_le
  e2eAfterCorrAllowedE cost_e2eAfterCorrAllowedE_le)
open Computational.Proofs.E2E.Dsl.SpqrSim (spqrDslHooks)
open Computational.Proofs.E2E.Dsl.DrSessionSimHooks (SpqrDslHooks gpCEps)
open Computational.Proofs.E2E.Dsl.DrSessionSimRecv (drRecvOutT
  drReceiveC drReceiveC_queries drReceiveC_cost drReceiveC_eval)
open Computational.Proofs.E2E.Dsl.DrSessionSim (E2ECoinSamplers
  drTrArmC drChArmC drDlArmC drTrArmC_cost drChArmC_cost drDlArmC_cost
  drTrArmC_eval drChArmC_eval drDlArmC_eval)
open Computational.Proofs.Game.PromotedCostedReds.DrSessionSimSize (drReceiveC_spqr_size_le
  size_ratchetKeyAdmissibleE size_e2eGsSetWin_le size_e2eSafeInjE_le size_e2eAcceptE_le
  size_e2eTrivialE_le size_e2eCorrAllowedE_le size_e2eAfterCorrAllowedE_le
  size_e2eInWindowE_le size_e2eInTransitE_le
  drTrArmC_spqr_size_le drChArmC_spqr_size_le drDlArmC_spqr_size_le)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (zeroPqxdhPrims
  liftTy liftExpr coinE2EIface coinE2ESamplers liftCompCoins)
open Computational.Proofs.Game.PromotedCostedReds.SessionProgCommon (initEpoch0GsC epoch0InitImpl
  dummyBoolSessionRed)
open Computational.Proofs.Game.PromotedCostedReds.UniformStartDistinguisherProg (noAliceBelow10E
  eval_noAliceBelow10E cost_noAliceBelow10E_le size_noAliceBelow10E_le
  e2eCrArmC_eval_core epoch0SessionRed_gRedBounded_succ_core epoch0SessionRed_eval_core)

private theorem liftP_pure {S0 : ReductionDsl.Sig} {ι : Type} {T : OracleSpec ι}
    (I : Iface S0 T) {α : Type} (a : α) : I.liftP (pure a) = pure a := by
  simp [Iface.liftP]

private theorem liftP_bind {S0 : ReductionDsl.Sig} {ι : Type} {T : OracleSpec ι}
    (I : Iface S0 T) {α β : Type} (oa : ProbComp α) (f : α → ProbComp β) :
    I.liftP (oa >>= f) = I.liftP oa >>= fun x => I.liftP (f x) := by
  simp [Iface.liftP]

/-! ## Step handlers and finish predicate -/

section StepE2E

set_option linter.unusedSectionVars false

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem}
  {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}

local notation "ESig" => e2eSig ℓ
local notation "EOps" => e2eOps ℓ zeroPqxdhPrims C K decT encT
local notation "spqrH" => SpqrDslHooks ℓ zeroPqxdhPrims C K decT encT
local notation "e2eC" => E2ECoinSamplers ℓ zeroPqxdhPrims C K decT encT
local notation "GsT" => e2eGsTy ℓ
local notation "GS" => GameState (GhostState Bytes) (Plain ℓ) Bytes
local notation "ArmOut" => Ty.prod (smRT GhostStT) (e2eGsTy ℓ)
local notation "IjArg" => Ty.prod Ty.bool (B 32)
local notation "cfgEp0" => configEpoch0Distinguisher (ratchetKeyAdmissible protoSignalCodec decT encT)
local notation "hooksZ" => spqrDslHooks ℓ zeroPqxdhPrims C K decT encT
local notation "coinsZ" => coinE2ESamplers (C := C) (K := K) (decT := decT) (encT := encT) (coinOnlyIface ℓ Pt)
local notation "cIface" => coinE2EIface (coinOnlyIface ℓ Pt)
local notation "ET" => Ty ESig

@[expose] def epoch0CorrOKE {Γ : List ET} (gsE : Expr EOps Γ GsT) (pE : Expr EOps Γ .bool) :
    Expr EOps Γ .bool :=
  .and (noAliceBelow10E gsE pE)
    (.not (.and (.not pE)
      (.anyB 5 (gpCEps (e2ePureOp .ghostStateSplit (.fst (e2eGsSt gsE)))) (.eqN .v0 (.nat 0)))))

local notation "mkCorr" => epoch0CorrOKE (C := C) (K := K) (decT := decT) (encT := encT)

private theorem eval_epoch0CorrOKE {q : ℕ} {Γ : List ET} (gsE : Expr EOps Γ GsT)
    (pE : Expr EOps Γ .bool) (ρ : Env Γ) (st : GS) (party : Party) (h : SmReachBounded C K q st)
    (hgs : gsE.eval ρ = e2eGsEnc st) (hp : pE.eval ρ = partyEnc party) :
    (mkCorr gsE pE).eval ρ = (cfgEp0).corrOK st party := by
  have hceps : (gpCEps (e2ePureOp (P := zeroPqxdhPrims) (C := C) (K := K) (decT := decT) (encT := encT)
      .ghostStateSplit (.fst (e2eGsSt gsE)))).eval ρ = (st.st .A).chainEpochs := by
    simp [gpCEps, eval_e2ePureOp, E2EPureOp.eval, CryptoVerification.E2E.Costed.ghostSplitEval,
      e2eGsSt, e2eGsEnc, hgs, Expr.eval]
  have hany : (Expr.anyB 5 (gpCEps (e2ePureOp (P := zeroPqxdhPrims) (C := C) (K := K)
      (decT := decT) (encT := encT) .ghostStateSplit (.fst (e2eGsSt gsE)))) (.eqN .v0 (.nat 0))).eval ρ =
      (st.st .A).chainEpochs.contains 0 := by
    simp only [Expr.eval, hceps, List.take_of_length_le
      (h.reach.alice.aligned ▸ h.reach.alice.receiverChains_le_five), Expr.v0, Env.get]
    rw [show (fun x : ℕ => decide (x = 0)) = (0 == ·) from funext fun x => by cases x <;> rfl, List.any_beq]
  unfold epoch0CorrOKE configEpoch0Distinguisher
  change (_ && !(!_ && _)) = _
  rw [eval_noAliceBelow10E gsE pE ρ st party hgs hp, hany, hp]; cases party <;> rfl

private theorem cost_epoch0CorrOKE_le {Γ : List ET} (gsE : Expr EOps Γ GsT) (pE : Expr EOps Γ .bool) :
    (mkCorr gsE pE).cost ≤ 2 * gsE.cost + 2 * pE.cost + 80 := by
  rdsl_ub [epoch0CorrOKE, gpCEps, e2eGsSt, E2EPureOp.cost]
    using [cost_e2ePureOp, cost_noAliceBelow10E_le]

private theorem size_epoch0CorrOKE_le {Γ : List ET} (gsE : Expr EOps Γ GsT) (pE : Expr EOps Γ .bool) :
    (mkCorr gsE pE).size ≤ 2 * gsE.size + 2 * pE.size + 50 := by
  rdsl_ub [epoch0CorrOKE, gpCEps, e2eGsSt, E2EPureOp.opSize]
    using [size_e2ePureOp, size_noAliceBelow10E_le]

@[expose] def epoch0IjArmC (hooks : spqrH) {ι : Type} {T : OracleSpec ι} {I : Iface ESig T}
    (coins : e2eC I) (q Δ qep : ℕ) {Γ : List ET} (gsE : Expr EOps Γ GsT) (ijArg : Expr EOps Γ IjArg) :
    Comp EOps I Γ ArmOut :=
  .bind (.ret (.pair gsE ijArg))
    (let gs0 : Expr EOps _ GsT := .fst .v0
     let p0 : Expr EOps _ .bool := .fst (.snd .v0)
     let c0 : Expr EOps _ (B 32) := .snd (.snd .v0)
     let refuseCond : Expr EOps _ .bool :=
       orE (e2eGsWin gs0)
         (orE (isSomeE (e2eInTransitE q gs0 (otherE p0) c0))
           (orE (.not (e2eSafeInjE Δ gs0)) (.not (ratchetKeyAdmissibleE c0))))
     .ite refuseCond
       (.ret (.pair (smRRecvE .none) gs0))
       (.bind coins.draw256
         (.bind (drReceiveC hooks I
             (.pair (pGet (e2eGsSt (.fst .v1)) (.fst (.snd .v1)))
               (.pair (.snd (.snd .v1)) .v0)))
           (.caseOpt .v0
             (.ret (.pair (smRRecvE (.some recvResultRejE)) (.fst .v2)))
             (let st' : Expr EOps _ GhostStT := .fst .v0
              let t' : Expr EOps _ .nat := .fst (.snd .v0)
              let i' : Expr EOps _ .nat := .fst (.snd (.snd .v0))
              let m' : Expr EOps _ PlainT := .snd (.snd (.snd .v0))
              let gs3 : Expr EOps _ GsT := .fst .v3
              let p3 : Expr EOps _ .bool := .fst (.snd .v3)
              .ite (.lt (.nat (qep + 1)) t')
                (.ret (.pair (smRRecvE (.some recvResultRejE)) gs3))
                (let posE : Expr EOps _ posTy := .pair (otherE p3) (.pair t' i')
                 .ite (e2eTrivialE q Δ gs3 posE)
                   (.ret (.pair (smRRecvE (.some (recvResultAccE t' i' (.some m'))))
                     (e2eAcceptE q gs3 p3 st' posE)))
                   (.ret (.pair (smRRecvE (.some recvResultRejE))
                     (.ite (.eqN t' (.nat 0))
                       (e2eGsSetWin gs3 (.bool true)) gs3)))))))))

theorem epoch0IjArmC_cost (hooks : spqrH) {ι : Type} {T : OracleSpec ι} {I : Iface ESig T}
    (coins : e2eC I) (q Δ qep : ℕ) {Γ : List ET} (gsE : Expr EOps Γ GsT) (ijArg : Expr EOps Γ IjArg) :
    (epoch0IjArmC hooks coins q Δ qep gsE ijArg).cost ≤
      gsE.cost + ijArg.cost + 5105250 + 10 * (ℓ / 32 + 1) + 420 * q +
        2 * bits Δ + bits (qep + 1) := by
  rdsl_ub [epoch0IjArmC, orE, isSomeE, otherE, pGet, e2eGsSt, e2eGsWin]
    using [cost_e2eInTransitE_le, cost_e2eSafeInjE_le, E2ECoinSamplers.draw256_cost,
      drReceiveC_cost, cost_e2eTrivialE_le, cost_e2eAcceptE_le, cost_e2eGsSetWin_le,
      cost_ratchetKeyAdmissibleE, cost_smRRecvE, cost_recvResultRejE, cost_recvResultAccE]

theorem epoch0IjArmC_spqr_size_le {ι : Type} {T : OracleSpec ι} {I : Iface ESig T}
    (coins : e2eC I) (h256 : ∀ {Γ'}, (coins.draw256 (Γ := Γ')).size ≤ 4)
    (q Δ qep : ℕ) {Γ : List ET} (gsE : Expr EOps Γ GsT) (ijArg : Expr EOps Γ IjArg) :
    (epoch0IjArmC hooksZ coins q Δ qep gsE ijArg).size ≤
      gsE.size + ijArg.size + 6 * bits q + 2 * bits Δ + bits (qep + 1) + 79000 := by
  rdsl_ub [epoch0IjArmC, orE, isSomeE, otherE, pGet, e2eGsSt, e2eGsWin, smRRecvE, recvResultRejE,
    recvResultAccE]
    using [size_e2eInTransitE_le, size_e2eSafeInjE_le, h256, drReceiveC_spqr_size_le,
      size_e2eTrivialE_le, size_e2eAcceptE_le, size_e2eGsSetWin_le, size_ratchetKeyAdmissibleE]

theorem epoch0IjArmC_eval (hooks : spqrH) {ι : Type} {T : OracleSpec ι} {I : Iface ESig T}
    (coins : e2eC I) (q Δ qep : ℕ) {Γ : List ET} (gsE : Expr EOps Γ GsT)
    (ijArg : Expr EOps Γ IjArg) (ρ : Env Γ)
    (idA idB : IdentityKey) (spkCoins : BitVec 256) (st : GS) (party : Party) (c : Bytes)
    (h : SmReachBounded C K q st)
    (hgs : gsE.eval ρ = e2eGsEnc st) (harg : ijArg.eval ρ = (partyEnc party, c)) :
    (epoch0IjArmC hooks coins q Δ qep gsE ijArg).eval ρ =
      Prod.map (fun rr => (none, (rr.map CryptoVerification.E2E.Costed.recvResultEnc, none)))
        e2eGsEnc <$>
        I.liftP ((injectR
          (sessionSchemeFixedSpk
            (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) idA idB) ℓ spkCoins)
          Δ qep cfgEp0 (party, c)).run st) := by
  set sm := sessionSchemeFixedSpk
    (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) idA idB) ℓ spkCoins
  set cfg := cfgEp0
  unfold epoch0IjArmC injectR; dsimp only [Comp.eval]; rw [pair_eval, hgs, harg, pure_bind]
  set ρ₁ : Env (.prod GsT IjArg :: Γ) := .cons (e2eGsEnc st, (partyEnc party, c)) ρ
  have hOther : (otherE (.fst (.snd (Expr.v0 (O := EOps))))).eval ρ₁ = partyEnc party.other := by
    rw [otherE_eval]; cases party <;> rfl
  rw [show (orE (e2eGsWin (.fst (Expr.v0 (O := EOps))))
      (orE (isSomeE (e2eInTransitE q (.fst .v0) (otherE (.fst (.snd .v0))) (.snd (.snd .v0))))
        (orE (.not (e2eSafeInjE Δ (.fst .v0))) (.not (ratchetKeyAdmissibleE (.snd (.snd .v0))))))).eval ρ₁ =
      (st.win || (st.inTransit party.other c).isSome || !st.safeInj Δ || !cfg.injOK c) by
    simp only [orE_eval, isSomeE_eval, Expr.eval,
      eval_e2eInTransitE q (.fst (Expr.v0 (O := EOps))) (otherE (.fst (.snd .v0))) (.snd (.snd .v0))
        ρ₁ st party.other h.lists.trans_le rfl hOther,
      Option.isSome_map, eval_e2eSafeInjE Δ (.fst (Expr.v0 (O := EOps))) ρ₁ st rfl,
      eval_ratchetKeyAdmissibleE]
    simp only [Expr.eval, ρ₁, cfg, configEpoch0Distinguisher,
      CryptoGames.Ratchet.LibsignalInst.configR1OnCurve, e2eGsWin, e2eGsEnc, Expr.v0,
      Env.get, Bool.or_assoc]]
  by_cases href : st.win || (st.inTransit party.other c).isSome || !st.safeInj Δ || !cfg.injOK c
  · simp only [href, ↓reduceIte, StateT.run_bind, StateT.run_get, StateT.run_pure,
      pure_bind, liftP_pure, map_pure, Prod.map]; rfl
  · simp only [href, Bool.false_eq_true, ↓reduceIte, coins.draw256_eval, StateT.run_bind,
      StateT.run_get, StateT.run_monadLift, monadLift_self, pure_bind, bind_assoc, liftP_bind, map_bind]
    refine bind_congr fun rc => ?_
    set ρ₂ : Env (CryptoVerification.E2E.Costed.BV256 :: _) := .cons rc ρ₁
    have hRecvIn : (Expr.pair (pGet (e2eGsSt (.fst (Expr.v1 (O := EOps)))) (.fst (.snd .v1)))
        (.pair (.snd (.snd .v1)) .v0)).eval ρ₂ = (st.st party, (c, rc)) := by
      rw [pair_eval, pGet_eval _ _ ρ₂ st.st party rfl rfl]; rfl
    rw [drReceiveC_eval hooks I _ ρ₂ idA idB spkCoins (hRecvIn.symm ▸ h.reach.party party), hRecvIn, pure_bind]
    rcases hrecv : sm.receive (st.st party) c rc with _ | ⟨st', t', i', m'⟩
    · simp only [StateT.run_pure, liftP_pure, map_pure, Prod.map]; rfl
    · rw [show (Expr.v0 (O := EOps)).eval
          (Env.cons (t := drRecvOutT ℓ) (some (st', (t', (i', m')))) ρ₂) =
          some (st', (t', (i', m'))) from rfl]
      dsimp only
      set ρ₃ : Env (.prod GhostStT (.prod .nat (.prod .nat PlainT)) :: drRecvOutT ℓ :: _) :=
        .cons (st', (t', (i', m'))) (.cons (some (st', (t', (i', m')))) ρ₂)
      rw [show (Expr.lt (.nat (qep + 1)) (.fst (.snd (Expr.v0 (O := EOps))))).eval ρ₃ =
        decide (qep + 1 < t') from rfl]
      by_cases hqep : qep + 1 < t'
      · simp only [hqep, decide_true, ↓reduceIte, StateT.run_pure, liftP_pure, map_pure, Prod.map]; rfl
      · have hpos3 : (Expr.pair (otherE (.fst (.snd (Expr.v3 (O := EOps)))))
            (.pair (.fst (.snd .v0)) (.fst (.snd (.snd .v0))))).eval ρ₃ =
            posEnc ⟨party.other, t', i'⟩ := by
          have ho3 : (otherE (.fst (.snd (Expr.v3 (O := EOps))))).eval ρ₃ = partyEnc party.other := by
            rw [otherE_eval]; cases party <;> rfl
          simp only [Expr.eval, ho3]; rfl
        simp only [hqep, decide_false, Bool.false_eq_true, ↓reduceIte]
        rw [eval_e2eTrivialE q Δ (.fst (Expr.v3 (O := EOps))) _ ρ₃ st ⟨party.other, t', i'⟩ h.lists rfl hpos3]
        by_cases htriv : st.trivial Δ ⟨party.other, t', i'⟩
        · simp only [htriv, ↓reduceIte, StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
            liftP_pure, map_pure, Prod.map, pair_eval, eval_smRRecvE, some_eval, eval_recvResultAccE,
            eval_e2eAcceptE q (.fst (Expr.v3 (O := EOps))) (.fst (.snd .v3)) (.fst .v0) _
              ρ₃ st party ⟨party.other, t', i'⟩ h.lists rfl rfl hpos3]; rfl
        · simp only [htriv, Bool.false_eq_true, ↓reduceIte, show cfg.base.injectFull t' = (t' == 0) from rfl]
          by_cases ht0 : t' == 0 <;>
            (simp only [ht0, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_set,
              StateT.run_pure, pure_bind, liftP_pure, map_pure, Prod.map, pair_eval, ite_eval,
              eval_smRRecvE, some_eval, eval_recvResultRejE,
              show (Expr.eqN (.fst (.snd (Expr.v0 (O := EOps)))) (.nat 0)).eval ρ₃ = (t' == 0) from rfl,
              eval_e2eGsSetWin (.fst (Expr.v3 (O := EOps))) (.bool true) ρ₃ st rfl]; rfl)

@[expose] def epoch0CrArmC {ι : Type} {T : OracleSpec ι} {I : Iface ESig T}
    (q : ℕ) {Γ : List ET} (gsE : Expr EOps Γ GsT) (crArg : Expr EOps Γ .bool) :
    Comp EOps I Γ ArmOut :=
  .bind (.ret (.pair gsE crArg))
    (let gs0 : Expr EOps _ GsT := .fst .v0
     let p0 : Expr EOps _ .bool := .snd .v0
     let refuseCond : Expr EOps _ .bool :=
       orE (e2eGsWin gs0)
         (orE (.not (e2eCorrAllowedE q gs0 p0))
           (orE (e2eInWindowE gs0 p0) (.not (epoch0CorrOKE gs0 p0))))
     .ite refuseCond
       (.ret (.pair (smRCorrE .none) gs0))
       (.ret (.pair (smRCorrE (.some (pGet (e2eGsSt gs0) p0)))
         (e2eAfterCorrAllowedE gs0 p0))))

local notation "mkCr" I:arg => epoch0CrArmC (C := C) (K := K) (decT := decT) (encT := encT) (I := I)

theorem epoch0CrArmC_cost {ι : Type} {T : OracleSpec ι} {I : Iface ESig T}
    (q : ℕ) {Γ : List ET} (gsE : Expr EOps Γ GsT) (crArg : Expr EOps Γ .bool) :
    ((mkCr I) q gsE crArg).cost ≤ gsE.cost + crArg.cost + 75 * q + 650 := by
  rdsl_ub [epoch0CrArmC, orE, pGet, e2eGsSt, e2eGsWin]
    using [cost_e2eCorrAllowedE_le, cost_e2eInWindowE_le, cost_epoch0CorrOKE_le,
      cost_e2eAfterCorrAllowedE_le, cost_smRCorrE]

theorem epoch0CrArmC_size_le {ι : Type} {T : OracleSpec ι} {I : Iface ESig T}
    (q : ℕ) {Γ : List ET} (gsE : Expr EOps Γ GsT) (crArg : Expr EOps Γ .bool) :
    ((mkCr I) q gsE crArg).size ≤ gsE.size + crArg.size + 2 * bits q + 900 := by
  rdsl_ub [epoch0CrArmC, orE, pGet, e2eGsSt, e2eGsWin, smRCorrE]
    using [size_e2eCorrAllowedE_le, size_e2eInWindowE_le, size_epoch0CorrOKE_le,
      size_e2eAfterCorrAllowedE_le]

theorem epoch0CrArmC_eval {ι : Type} {T : OracleSpec ι} {I : Iface ESig T}
    (q : ℕ) {Γ : List ET} (gsE : Expr EOps Γ GsT) (crArg : Expr EOps Γ .bool) (ρ : Env Γ)
    (st : GS) (party : Party) (h : SmReachBounded C K q st)
    (hgs : gsE.eval ρ = e2eGsEnc st) (harg : crArg.eval ρ = partyEnc party) :
    ((mkCr I) q gsE crArg).eval ρ =
      Prod.map (fun st? => (none, (none, st?))) e2eGsEnc <$> I.liftP ((corrR cfgEp0 party).run st) :=
  e2eCrArmC_eval_core q (fun g p => mkCorr g p) _ rfl gsE crArg ρ st party h.lists hgs harg
    fun ρ₁ hg hp => eval_epoch0CorrOKE _ _ ρ₁ st party h hg hp

/-- Combined 5-oracle step handler for `configEpoch0Distinguisher` over `EOps`. -/
@[expose] def epoch0OracleStepE2EC (q Δ qep : ℕ) {Γ : List ET} (gsE : Expr EOps Γ GsT)
    (qryE : Expr EOps Γ smQT) : Comp EOps cIface Γ ArmOut :=
  .bind (.ret (.pair gsE qryE))
    (.caseSum (.snd .v0)
      (drTrArmC hooksZ coinsZ q Δ qep (.fst .v1) .v0)
      (.caseSum .v0
        (drChArmC hooksZ coinsZ q Δ qep (.fst .v2) .v0)
        (.caseSum .v0
          (drDlArmC hooksZ coinsZ q (.fst .v3) .v0)
          (.caseSum .v0
            (epoch0IjArmC hooksZ coinsZ q Δ qep (.fst .v4) .v0)
            (epoch0CrArmC q (.fst .v4) .v0)))))

local notation "mkEp0Step" => epoch0OracleStepE2EC (Pt := Pt) (C := C) (K := K) (decT := decT) (encT := encT)

private theorem epoch0OracleStepE2EC_cost (q Δ qep : ℕ) {Γ : List ET} (gsE : Expr EOps Γ GsT)
    (qryE : Expr EOps Γ smQT) :
    (mkEp0Step q Δ qep gsE qryE).cost ≤
      gsE.cost + qryE.cost + 5106000 + 10 * (ℓ / 32 + 1) + 420 * q +
        3 * bits Δ + bits qep + bits (qep + 1) := by
  rdsl_ub [epoch0OracleStepE2EC]
    using [drTrArmC_cost, drChArmC_cost, drDlArmC_cost, epoch0IjArmC_cost, epoch0CrArmC_cost]

private theorem epoch0OracleStepE2EC_size_le (q Δ qep : ℕ) {Γ : List ET} (gsE : Expr EOps Γ GsT)
    (qryE : Expr EOps Γ smQT) :
    (mkEp0Step q Δ qep gsE qryE).size ≤
      gsE.size + qryE.size + 17 * bits q + 7 * bits Δ + 4 * bits qep +
        bits (qep + 1) + 200000 := by
  have hc256 : ∀ {Γ'}, ((coinsZ).draw256 (Γ := Γ')).size ≤ 4 := fun {_} => by change 2 ≤ 4; decide
  have hc512 : ∀ {Γ'}, ((coinsZ).draw512 (Γ := Γ')).size ≤ 4 := fun {_} => by change 2 ≤ 4; decide
  rdsl_ub [epoch0OracleStepE2EC]
    using [drTrArmC_spqr_size_le coinsZ hc512, drChArmC_spqr_size_le coinsZ hc512,
      drDlArmC_spqr_size_le coinsZ hc256, epoch0IjArmC_spqr_size_le coinsZ hc256, epoch0CrArmC_size_le]

private theorem epoch0OracleStepE2EC_eval (q Δ qep : ℕ) {Γ : List ET} (gsE : Expr EOps Γ GsT)
    (qryE : Expr EOps Γ smQT) (ρ : Env Γ) (idA idB : IdentityKey) (spkCoins : BitVec 256) (st : GS)
    (sq : (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Domain)
    (h : SmReachBounded C K q st) (hgs : gsE.eval ρ = e2eGsEnc st) (hqry : qryE.eval ρ = smQenc sq) :
    (mkEp0Step q Δ qep gsE qryE).eval ρ =
      Prod.map (smRenc (stT := GhostStT) id sq) e2eGsEnc <$>
        (cIface).liftP ((oracleImplR
          (sessionSchemeFixedSpk
            (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) idA idB) ℓ spkCoins)
          Δ qep cfgEp0 sq).run st) := by
  unfold epoch0OracleStepE2EC; simp only [Comp.eval, Expr.eval, hgs, hqry, pure_bind]
  rcases sq with (((⟨p, m, r⟩ | ⟨p, m0, m1, r⟩) | ⟨p, c⟩) | ⟨p, c⟩) | p <;>
    dsimp only [smQenc, partyToBool_eq_partyEnc]
  · exact drTrArmC_eval hooksZ coinsZ q Δ qep _ _ _ idA idB spkCoins st p m r h rfl rfl
  · exact drChArmC_eval hooksZ coinsZ q Δ qep _ _ _ idA idB spkCoins st p m0 m1 r h rfl rfl
  · exact drDlArmC_eval hooksZ coinsZ q _ _ _ idA idB spkCoins st p c h rfl rfl
  · exact epoch0IjArmC_eval hooksZ coinsZ q Δ qep _ _ _ idA idB spkCoins st p c h rfl rfl
  · refine (epoch0CrArmC_eval q _ _ _ st p h rfl rfl).trans ?_
    dsimp only [oracleImplR]; congr 1; funext ⟨st?, _⟩; cases st? <;> rfl

@[expose] def epoch0FinishE (q : ℕ) : Expr EOps [GsT, .bool] .bool :=
  .and (orE (.lt (.nat 0) (.tget (.fst (e2eGsMaxAcc .v0)) (.nat 0))) (e2eGsWin .v0))
    (.not (.anyB q (e2eGsCorrs .v0) (.and (.fst .v0) (.eqN (.snd .v0) (.nat 0)))))

local notation "mkFin" => epoch0FinishE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT)

theorem eval_epoch0FinishE (q : ℕ) (s : GS) (b' : Bool) (hcorrs : s.corrs.length ≤ q) :
    (mkFin q).eval (.cons (e2eGsEnc s) (.cons b' .nil)) =
      ((decide (0 < s.maxAcc .A 0) || s.win) && !(s.corrs.contains (.B, 0))) := by
  have hany : ((s.corrs.map (fun pe => (partyEnc pe.1, pe.2))).take q).any
      (fun x => x.1 && decide (x.2 = 0)) = s.corrs.contains (.B, 0) := by
    rw [List.take_of_length_le (by simpa using hcorrs), List.any_map,
      show ((fun x : Bool × ℕ => x.1 && decide (x.2 = 0)) ∘ fun pe : Party × ℕ =>
        (partyEnc pe.1, pe.2)) = ((.B, 0) == ·) from funext fun ⟨p, ep⟩ => by cases p <;> cases ep <;> rfl,
      List.any_beq]
  simp only [epoch0FinishE, orE_eval, e2eGsMaxAcc, e2eGsWin, e2eGsCorrs, e2eGsEnc,
    Expr.eval, Expr.v0, Env.get, hany]

theorem cost_epoch0FinishE_le (q : ℕ) : (mkFin q).cost ≤ 12 * q + 150 := by
  rdsl_ub [epoch0FinishE, orE, e2eGsMaxAcc, e2eGsWin, e2eGsCorrs]

theorem size_epoch0FinishE_le (q : ℕ) : (mkFin q).size ≤ bits q + 50 := by
  rdsl_ub [epoch0FinishE, orE, e2eGsMaxAcc, e2eGsWin, e2eGsCorrs]

end StepE2E

/-! ## Promoted `CostedReduction` definition -/

section Reduction

variable (C : Crypto) (K : MlKem) {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (Dh : CryptoGames.CKA.DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
  (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
  (idA idB : IdentityKey) (lam : Pt) (ℓ q qep : ℕ)

local notation "AOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "SmSpec" => CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes
local notation "liftCoins" => liftCompCoins (Pt := Pt) (C := C) (K := K) (Dh := Dh)
  (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (I' := coinOnlyIface ℓ Pt) rfl
local notation "liftE" => liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh)
  (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
local notation "mkEp0Step" => epoch0OracleStepE2EC (ℓ := ℓ) (Pt := Pt) (C := C) (K := K)
  (decT := decT) (encT := encT)
local notation "mkFin" => epoch0FinishE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT)

@[expose] def epoch0RedReal :
    CostedReduction AOps (coinOnlyIface ℓ Pt) SmSpec
      (e2eSessionCodec ℓ Pt) (.prod BV256 BV256) .unit .bool .bool where
  σ := liftTy (Pt := Pt) (e2eGsTy ℓ)
  init := initEpoch0GsC (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) idA idB
  handle := liftCoins (mkEp0Step q (2 + 1) qep (Γ := [e2eGsTy ℓ, smQT]) .v0 .v1)
  finish := .ret (liftE (mkFin q))

/-- Promoted `CostedReduction` witness for `epoch0Distinguisher`. -/
@[expose] def epoch0Red :
    CostedReduction AOps (coinOnlyIface ℓ Pt) SmSpec
      (e2eSessionCodec ℓ Pt) (.prod BV256 BV256) .unit .bool .bool :=
  if ℓ < 10 ^ 6 then
    epoch0RedReal C K Dh encPt encT decT idA idB lam ℓ q qep
  else
    dummyBoolSessionRed (coinOnlyIface ℓ Pt) (.prod BV256 BV256)

theorem epoch0Red_gRedBounded_succ (hqep : qep ≤ q + 10) :
    GRedBounded (epoch0Red C K Dh encPt encT decT idA idB lam ℓ q qep)
      Empty.elim (fun _ => 0) q 0 (ratchetCostBudget q (qep + 1)) :=
  epoch0SessionRed_gRedBounded_succ_core C K Dh encPt encT decT idA idB lam ℓ q qep hqep _ _
    (by have h := epoch0OracleStepE2EC_cost (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (decT := decT)
          (encT := encT) q (2 + 1) qep (Γ := [e2eGsTy ℓ, smQT]) .v0 .v1
        simp only [Expr.v0, Expr.v1, Expr.cost] at h ⊢; omega)
    (by have h := epoch0OracleStepE2EC_size_le (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (decT := decT)
          (encT := encT) q (2 + 1) qep (Γ := [e2eGsTy ℓ, smQT]) .v0 .v1
        simp only [Expr.v0, Expr.v1, Expr.size] at h ⊢; omega)
    (cost_epoch0FinishE_le (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) q)
    (size_epoch0FinishE_le (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) q)

theorem epoch0Red_eval
    (A : CryptoGames.SM.Adversary (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
    (rc : RootKey × BitVec 256)
    (hA : MakesAtMostQueries A q) (hℓ : ℓ < 10 ^ 6) :
    (epoch0Red C K Dh encPt encT decT idA idB lam ℓ q qep).eval (fun _ => A) rc =
      epoch0Distinguisher (paramsV1 C K idA idB) ℓ
        (ratchetKeyAdmissible protoSignalCodec decT encT) qep A rc := by
  unfold epoch0Red epoch0RedReal; simp only [hℓ, ↓reduceIte]
  rw [epoch0SessionRed_eval_core C K Dh encPt encT decT idA idB lam ℓ q qep
    (configEpoch0Distinguisher (ratchetKeyAdmissible protoSignalCodec decT encT)) _ _
    (fun s₁ _ => (decide (0 < s₁.maxAcc .A 0) || s₁.win) && !(s₁.corrs.contains (.B, 0))) A rc hA
    (fun s sq hreach => epoch0OracleStepE2EC_eval q (2 + 1) qep _ _ _ idA idB 0 s sq hreach rfl rfl)
    (fun s₁ b' hreach => eval_epoch0FinishE q s₁ b' hreach.lists.corrs_le)]
  unfold epoch0Distinguisher runR epoch0InitImpl
  simp only [bind_assoc, pure_bind]

end Reduction

end Computational.Proofs.Game.PromotedCostedReds.Epoch0DistinguisherProg
