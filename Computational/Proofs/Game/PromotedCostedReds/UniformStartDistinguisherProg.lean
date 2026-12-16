/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Game.PromotedCostedReds.SessionProgCommon -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.DrSessionSim -- proof-setup: allow-public-import
import Computational.Proofs.ReductionDsl.SizeBudgetBridge
import Computational.Proofs.E2E.ComposedPrefixHelpers
public import Computational.Proofs.E2E.Dsl.SpqrSim -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.SpqrSimRecv -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.SpqrSimSend -- proof-setup: allow-public-import
public import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge -- proof-setup: allow-public-import
public import Computational.Proofs.SpecLemmas.Session.UniformStart -- proof-setup: allow-public-import
import Computational.Proofs.Game.PromotedCostedReds.DrSessionSimSize
import Computational.Proofs.Game.PromotedCostedReds.AtomicOpsHonest
import Computational.Proofs.ReductionDsl.Bridge
import Computational.Proofs.ReductionDsl.GRedBoundedOfBounds
import Computational.Proofs.ReductionDsl.SessionIoFacts
import Computational.Proofs.ReductionDsl.SM.GameCosted
import Computational.Proofs.Tactics.RdslBoundTactic

/-!
# Promoted `CostedReduction` Witness for `uniformStartDistinguisher`

Constructs the `CostedReduction` witness `uniformStartRed` for `uniformStartDistinguisher` and
proves its `GRedBounded` cost bounds and `.eval` equivalence.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Game.PromotedCostedReds.UniformStartDistinguisherProg

open OracleSpec OracleComp
open _root_.ReductionDsl (Ty Env Iface Expr Comp CostedReduction bits bits_mono
  bind_congr_of_mem_support' atomicSessionOps coinOnlyIface e2eSessionCodec BV256
  reductionSizeBudget)
open Computational.Proofs.ReductionDsl.SizeBudgetBridge (size_le_budget_of_log_cost)
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.Ratchet (RootKey)
open CryptoGames.Ratchet.LibsignalInst (libsignalSessionSchemeFromEpoch0Keys ratchetKeyAdmissible
  configR1OnCurve)
open CryptoGames.SM (GameState initState corrR oracleImplR runR MakesAtMostQueries
  noAliceCorrWhileAliceBelowEpoch10 inWindow partyEnc orE boolEq pGet orE_eval boolEq_eval
  pGet_eval some_eval)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey GhostState)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalSpqrV1 (MlKem spqrV1SessionUniformCoins)
open CryptoVerification.LibsignalSession (ratchetCostBudget GRedBounded)
open CryptoVerification.E2E (Bytes paramsIdsWithSpqr paramsV1 sessionSchemeFixedSpk
  uniformStartDistinguisher oracleImplR_preserves_b)
open CryptoVerification.E2E.Costed (e2eSig e2eOps GhostStT smQT smQenc smRT
  gRedBounded_of_bounds)
open Computational.Proofs.E2E.Dsl.SmReachInv (SmListBounded SmReachBounded
  smReachBounded_oracleImplR)
open Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping (partyToBool_eq_partyEnc smRenc smRCorrE
  eval_smRCorrE cost_smRCorrE e2eGsTy e2eGsEnc e2eGsSt e2eGsB e2eGsWin e2eGsEpoch
  e2eCorrAllowedE eval_e2eCorrAllowedE cost_e2eCorrAllowedE_le
  e2eInWindowE eval_e2eInWindowE cost_e2eInWindowE_le
  e2eAfterCorrAllowedE eval_e2eAfterCorrAllowedE cost_e2eAfterCorrAllowedE_le)
open Computational.Proofs.E2E.Dsl.SpqrSim (spqrDslHooks)
open Computational.Proofs.E2E.Dsl.DrSessionSim (drTrArmC drChArmC drDlArmC drIjArmC
  drTrArmC_queries_zero drChArmC_queries_zero drDlArmC_queries_zero drIjArmC_queries_zero
  drTrArmC_cost drChArmC_cost drDlArmC_cost drIjArmC_cost
  drTrArmC_eval drChArmC_eval drDlArmC_eval drIjArmC_eval)
open Computational.Proofs.Game.PromotedCostedReds.AtomicOpsHonest (atomicSessionOps_sizeHonest
  atomicSamplers_sizeHonest)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (zeroPqxdhPrims
  liftTy liftVal liftExpr liftExpr_cost liftExpr_eval coinE2EIface coinE2ESamplers
  liftCompCoins liftCompCoins_queries_zero liftCompCoins_cost liftCompCoins_eval)
open Computational.Proofs.Game.PromotedCostedReds.SessionProgCommon (eval_eq_simulateQ_of_enc
  isQueryBoundP_of_makesAtMostQueries liftP_unif_eq_self liftVal_smQenc
  e2eSessionCodec_rdec_liftVal_smRenc liftExpr_size_le liftCompCoins_size_le
  initEpoch0GsC initEpoch0GsC_queries_zero initEpoch0GsC_cost initEpoch0GsC_size_le
  initEpoch0GsC_eval epoch0InitImpl smReachBounded_epoch0InitImpl oracleImplR_epoch0Keys_eq_fixedSpk
  bits_succ_le session_cost_le_ratchetCostBudget
  dummyBoolSessionRed dummyBoolSessionRed_totalQueries dummyBoolSessionRed_totalCost_le
  dummyBoolSessionRed_size_le)
open Computational.Proofs.Game.PromotedCostedReds.DrSessionSimSize (
  size_smRCorrE_le size_e2eCorrAllowedE_le size_e2eAfterCorrAllowedE_le size_e2eInWindowE_le
  drTrArmC_spqr_size_le drChArmC_spqr_size_le drDlArmC_spqr_size_le drIjArmC_spqr_size_le)

private theorem liftP_pure {S0 : ReductionDsl.Sig} {ι : Type} {T : OracleSpec ι}
    (I : Iface S0 T) {α : Type} (a : α) : I.liftP (pure a) = pure a := by
  simp [Iface.liftP]

/-! ## Step handler over `EOps` -/

section StepE2E

set_option linter.unusedSectionVars false

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem}
  {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}

local notation "ESig" => e2eSig ℓ
local notation "EOps" => e2eOps ℓ zeroPqxdhPrims C K decT encT

@[expose] def noAliceBelow10E {Γ : List (Ty ESig)}
    (gsE : Expr EOps Γ (e2eGsTy ℓ)) (pE : Expr EOps Γ .bool) : Expr EOps Γ .bool :=
  .not (.and (.not pE) (.lt (.fst (e2eGsEpoch gsE)) (.nat 10)))

theorem eval_noAliceBelow10E {Γ : List (Ty ESig)}
    (gsE : Expr EOps Γ (e2eGsTy ℓ)) (pE : Expr EOps Γ .bool) (ρ : Env Γ)
    (st : GameState (GhostState Bytes) (Plain ℓ) Bytes) (party : Party)
    (hgs : gsE.eval ρ = e2eGsEnc st) (hp : pE.eval ρ = partyEnc party) :
    (noAliceBelow10E (C := C) (K := K) (decT := decT) (encT := encT) gsE pE).eval ρ =
      noAliceCorrWhileAliceBelowEpoch10 st party := by
  cases party <;>
    simp [noAliceBelow10E, noAliceCorrWhileAliceBelowEpoch10, e2eGsEpoch, e2eGsEnc, partyEnc,
      hgs, hp, Expr.eval]

theorem cost_noAliceBelow10E_le {Γ : List (Ty ESig)}
    (gsE : Expr EOps Γ (e2eGsTy ℓ)) (pE : Expr EOps Γ .bool) :
    (noAliceBelow10E (C := C) (K := K) (decT := decT) (encT := encT) gsE pE).cost ≤
      gsE.cost + pE.cost + 15 := by
  rdsl_ub [noAliceBelow10E, e2eGsEpoch]

theorem size_noAliceBelow10E_le {Γ : List (Ty ESig)}
    (gsE : Expr EOps Γ (e2eGsTy ℓ)) (pE : Expr EOps Γ .bool) :
    (noAliceBelow10E (C := C) (K := K) (decT := decT) (encT := encT) gsE pE).size ≤
      gsE.size + pE.size + 15 := by
  rdsl_ub [noAliceBelow10E, e2eGsEpoch]

@[expose] def r1CrArmC {ι : Type} {T : OracleSpec ι} {I : Iface ESig T}
    (q : ℕ) {Γ : List (Ty ESig)}
    (gsE : Expr EOps Γ (e2eGsTy ℓ)) (crArg : Expr EOps Γ .bool) :
    Comp EOps I Γ (.prod (smRT GhostStT) (e2eGsTy ℓ)) :=
  .bind (.ret (.pair gsE crArg))
    (let gs0 : Expr EOps _ (e2eGsTy ℓ) := .fst .v0
     let p0 : Expr EOps _ .bool := .snd .v0
     let refuseCond : Expr EOps _ .bool :=
       orE (e2eGsWin gs0)
         (orE (.not (e2eCorrAllowedE q gs0 p0))
           (orE (e2eInWindowE gs0 p0) (.not (noAliceBelow10E gs0 p0))))
     .ite refuseCond
       (.ret (.pair (smRCorrE .none) gs0))
       (.ret (.pair (smRCorrE (.some (pGet (e2eGsSt gs0) p0)))
         (e2eAfterCorrAllowedE gs0 p0))))

theorem r1CrArmC_queries {ι : Type} {T : OracleSpec ι} {I : Iface ESig T}
    (q : ℕ) {Γ : List (Ty ESig)}
    (gsE : Expr EOps Γ (e2eGsTy ℓ)) (crArg : Expr EOps Γ .bool)
    (w : I.Tag → ℕ) (ws : I.smp.Samp → ℕ) :
    (r1CrArmC (C := C) (K := K) (decT := decT) (encT := encT) (I := I) q gsE crArg).queries
      w ws = 0 := by
  simp [r1CrArmC, Comp.queries]

theorem r1CrArmC_cost {ι : Type} {T : OracleSpec ι} {I : Iface ESig T}
    (q : ℕ) {Γ : List (Ty ESig)}
    (gsE : Expr EOps Γ (e2eGsTy ℓ)) (crArg : Expr EOps Γ .bool) :
    (r1CrArmC (C := C) (K := K) (decT := decT) (encT := encT) (I := I) q gsE crArg).cost ≤
      gsE.cost + crArg.cost + 75 * q + 550 := by
  rdsl_ub [r1CrArmC, orE, pGet, e2eGsSt, e2eGsWin]
    using [cost_e2eCorrAllowedE_le, cost_e2eInWindowE_le, cost_noAliceBelow10E_le,
      cost_e2eAfterCorrAllowedE_le, cost_smRCorrE]

theorem r1CrArmC_size_le {ι : Type} {T : OracleSpec ι} {I : Iface ESig T}
    (q : ℕ) {Γ : List (Ty ESig)}
    (gsE : Expr EOps Γ (e2eGsTy ℓ)) (crArg : Expr EOps Γ .bool) :
    (r1CrArmC (C := C) (K := K) (decT := decT) (encT := encT) (I := I) q gsE crArg).size ≤
      gsE.size + crArg.size + 650 + 2 * bits q := by
  rdsl_ub [r1CrArmC, orE, pGet, e2eGsSt, e2eGsWin]
    using [size_e2eCorrAllowedE_le, size_e2eInWindowE_le, size_noAliceBelow10E_le,
      size_e2eAfterCorrAllowedE_le, size_smRCorrE_le]

theorem e2eCrArmC_eval_core {ι : Type} {T : OracleSpec ι} {I : Iface ESig T}
    (q : ℕ) {Γ : List (Ty ESig)}
    (corrOKE : ∀ {Δ : List (Ty ESig)},
      Expr EOps Δ (e2eGsTy ℓ) → Expr EOps Δ .bool → Expr EOps Δ .bool)
    (cfg : CryptoGames.SM.ConfigR (GhostState Bytes) (Plain ℓ) Bytes)
    (hr1 : cfg.r1 = true)
    (gsE : Expr EOps Γ (e2eGsTy ℓ)) (crArg : Expr EOps Γ .bool) (ρ : Env Γ)
    (st : GameState (GhostState Bytes) (Plain ℓ) Bytes) (party : Party)
    (h : SmListBounded q st)
    (hgs : gsE.eval ρ = e2eGsEnc st) (harg : crArg.eval ρ = partyEnc party)
    (hCorrOK : ∀ (ρ₁ : Env (.prod (e2eGsTy ℓ) .bool :: Γ)),
      (Expr.fst (Expr.v0 (O := EOps))).eval ρ₁ = e2eGsEnc st →
      (Expr.snd (Expr.v0 (O := EOps))).eval ρ₁ = partyEnc party →
      (corrOKE (.fst .v0) (.snd .v0)).eval ρ₁ = cfg.corrOK st party) :
    (Comp.bind (I := I) (.ret (.pair gsE crArg))
      (let gs0 : Expr EOps _ (e2eGsTy ℓ) := .fst .v0
       let p0 : Expr EOps _ .bool := .snd .v0
       .ite (orE (e2eGsWin gs0) (orE (.not (e2eCorrAllowedE q gs0 p0))
           (orE (e2eInWindowE gs0 p0) (.not (corrOKE gs0 p0)))))
         (.ret (.pair (smRCorrE .none) gs0))
         (.ret (.pair (smRCorrE (.some (pGet (e2eGsSt gs0) p0)))
           (e2eAfterCorrAllowedE gs0 p0))))).eval ρ =
      Prod.map (fun st? => (none, (none, st?))) e2eGsEnc <$>
        I.liftP ((corrR cfg party).run st) := by
  unfold corrR; simp only [Comp.eval, Expr.eval, hgs, harg, pure_bind]
  set ρ₁ : Env (.prod (e2eGsTy ℓ) .bool :: Γ) := .cons (e2eGsEnc st, partyEnc party) ρ
  have hRefuse :
      (orE (e2eGsWin (.fst (Expr.v0 (O := EOps))))
        (orE (.not (e2eCorrAllowedE q (.fst .v0) (.snd .v0)))
          (orE (e2eInWindowE (.fst .v0) (.snd .v0))
            (.not (corrOKE (.fst .v0) (.snd .v0)))))).eval ρ₁ =
      (st.win || !st.corrAllowed party || (cfg.r1 && inWindow st party) ||
        !cfg.corrOK st party) := by
    simp only [orE_eval, Expr.eval,
      eval_e2eCorrAllowedE q (.fst (Expr.v0 (O := EOps))) (.snd .v0) ρ₁ st party h rfl rfl,
      eval_e2eInWindowE (.fst (Expr.v0 (O := EOps))) (.snd .v0) ρ₁ st party rfl rfl,
      hCorrOK ρ₁ rfl rfl, hr1, Bool.true_and]
    simp [ρ₁, e2eGsWin, e2eGsEnc, Expr.eval, Expr.v0, Bool.or_assoc]
  rw [hRefuse]
  by_cases href :
      st.win || !st.corrAllowed party || (cfg.r1 && inWindow st party) || !cfg.corrOK st party
  · simp only [href, ↓reduceIte, StateT.run_bind, StateT.run_get, StateT.run_pure,
      pure_bind, liftP_pure, map_pure, Prod.map]; rfl
  · have hallow : st.corrAllowed party = true := by cases hc : st.corrAllowed party <;> simp_all
    simp only [href, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get,
      StateT.run_set, StateT.run_pure, pure_bind, liftP_pure, map_pure, Prod.map, eval_smRCorrE,
      some_eval, pGet_eval (e2eGsSt (.fst (Expr.v0 (O := EOps)))) (.snd .v0) ρ₁ st.st party rfl rfl,
      eval_e2eAfterCorrAllowedE (.fst (Expr.v0 (O := EOps))) (.snd .v0) ρ₁ st party hallow rfl rfl]

theorem r1CrArmC_eval {ι : Type} {T : OracleSpec ι} {I : Iface ESig T}
    (q : ℕ) {Γ : List (Ty ESig)}
    (gsE : Expr EOps Γ (e2eGsTy ℓ)) (crArg : Expr EOps Γ .bool) (ρ : Env Γ)
    (st : GameState (GhostState Bytes) (Plain ℓ) Bytes) (party : Party)
    (h : SmListBounded q st)
    (hgs : gsE.eval ρ = e2eGsEnc st) (harg : crArg.eval ρ = partyEnc party) :
    (r1CrArmC (C := C) (K := K) (decT := decT) (encT := encT) (I := I) q gsE crArg).eval ρ =
      Prod.map (fun st? => (none, (none, st?))) e2eGsEnc <$>
        I.liftP ((corrR (configR1OnCurve (ratchetKeyAdmissible protoSignalCodec decT encT))
          party).run st) :=
  e2eCrArmC_eval_core q
    (fun g p => noAliceBelow10E (C := C) (K := K) (decT := decT) (encT := encT) g p)
    _ rfl gsE crArg ρ st party h hgs harg fun ρ₁ hg hp =>
      eval_noAliceBelow10E _ _ ρ₁ st party hg hp

@[expose] def r1OracleStepE2EC (q Δ qep : ℕ) {Γ : List (Ty ESig)}
    (gsE : Expr EOps Γ (e2eGsTy ℓ)) (qryE : Expr EOps Γ smQT) :
    Comp EOps (coinE2EIface (coinOnlyIface ℓ Pt)) Γ (.prod (smRT GhostStT) (e2eGsTy ℓ)) :=
  let hooks := spqrDslHooks ℓ zeroPqxdhPrims C K decT encT
  let coins := coinE2ESamplers (C := C) (K := K) (decT := decT) (encT := encT) (coinOnlyIface ℓ Pt)
  .bind (.ret (.pair gsE qryE))
    (.caseSum (.snd .v0)
      (drTrArmC hooks coins q Δ qep (.fst .v1) .v0)
      (.caseSum .v0
        (drChArmC hooks coins q Δ qep (.fst .v2) .v0)
        (.caseSum .v0
          (drDlArmC hooks coins q (.fst .v3) .v0)
          (.caseSum .v0
            (drIjArmC hooks coins q Δ qep (.fst .v4) .v0)
            (r1CrArmC q (.fst .v4) .v0)))))

private theorem r1OracleStepE2EC_cost (q Δ qep : ℕ) {Γ : List (Ty ESig)}
    (gsE : Expr EOps Γ (e2eGsTy ℓ)) (qryE : Expr EOps Γ smQT) :
    (r1OracleStepE2EC (Pt := Pt) (C := C) (K := K) (decT := decT) (encT := encT)
      q Δ qep gsE qryE).cost ≤
      gsE.cost + qryE.cost + 5106000 + 10 * (ℓ / 32 + 1) + 420 * q +
        3 * bits Δ + bits qep + bits (qep + 1) := by
  rdsl_ub [r1OracleStepE2EC]
    using [drTrArmC_cost, drChArmC_cost, drDlArmC_cost, drIjArmC_cost, r1CrArmC_cost]

private theorem r1OracleStepE2EC_size_le (q Δ qep : ℕ) {Γ : List (Ty ESig)}
    (gsE : Expr EOps Γ (e2eGsTy ℓ)) (qryE : Expr EOps Γ smQT) :
    (r1OracleStepE2EC (Pt := Pt) (C := C) (K := K) (decT := decT) (encT := encT)
      q Δ qep gsE qryE).size ≤
      gsE.size + qryE.size + 110000 + 17 * bits q + 7 * bits Δ + 4 * bits qep +
        bits (qep + 1) := by
  let coins := coinE2ESamplers (C := C) (K := K) (decT := decT) (encT := encT) (coinOnlyIface ℓ Pt)
  have h512 : ∀ {Γ'}, (coins.draw512 (Γ := Γ')).size ≤ 4 := fun {_} => by change 2 ≤ 4; decide
  have h256 : ∀ {Γ'}, (coins.draw256 (Γ := Γ')).size ≤ 4 := fun {_} => by change 2 ≤ 4; decide
  rdsl_ub [r1OracleStepE2EC]
    using [drTrArmC_spqr_size_le coins h512, drChArmC_spqr_size_le coins h512,
      drDlArmC_spqr_size_le coins h256, drIjArmC_spqr_size_le coins h256, r1CrArmC_size_le]

private theorem r1OracleStepE2EC_eval (q Δ qep : ℕ) {Γ : List (Ty ESig)}
    (gsE : Expr EOps Γ (e2eGsTy ℓ)) (qryE : Expr EOps Γ smQT) (ρ : Env Γ)
    (idA idB : IdentityKey) (spkCoins : BitVec 256)
    (st : GameState (GhostState Bytes) (Plain ℓ) Bytes)
    (sq : (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Domain)
    (h : SmReachBounded C K q st)
    (hgs : gsE.eval ρ = e2eGsEnc st) (hqry : qryE.eval ρ = smQenc sq) :
    (r1OracleStepE2EC (Pt := Pt) (C := C) (K := K) (decT := decT) (encT := encT)
      q Δ qep gsE qryE).eval ρ =
      Prod.map (smRenc (stT := GhostStT) id sq) e2eGsEnc <$>
        (coinE2EIface (coinOnlyIface ℓ Pt)).liftP ((oracleImplR
          (sessionSchemeFixedSpk
            (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) idA idB) ℓ spkCoins)
          Δ qep (configR1OnCurve (ratchetKeyAdmissible protoSignalCodec decT encT)) sq).run st) := by
  let hooks := spqrDslHooks ℓ zeroPqxdhPrims C K decT encT
  let coins := coinE2ESamplers (C := C) (K := K) (decT := decT) (encT := encT) (coinOnlyIface ℓ Pt)
  unfold r1OracleStepE2EC; simp only [Comp.eval, Expr.eval, hgs, hqry, pure_bind]
  rcases sq with (((⟨p, m, r⟩ | ⟨p, m0, m1, r⟩) | ⟨p, c⟩) | ⟨p, c⟩) | p <;>
    dsimp only [smQenc, partyToBool_eq_partyEnc]
  · exact drTrArmC_eval hooks coins q Δ qep _ _ _ idA idB spkCoins st p m r h rfl rfl
  · exact drChArmC_eval hooks coins q Δ qep _ _ _ idA idB spkCoins st p m0 m1 r h rfl rfl
  · exact drDlArmC_eval hooks coins q _ _ _ idA idB spkCoins st p c h rfl rfl
  · exact drIjArmC_eval hooks coins q Δ qep _ _ _ idA idB spkCoins st p c h rfl rfl
  · refine (r1CrArmC_eval q _ _ _ st p h.lists rfl rfl).trans ?_
    dsimp only [oracleImplR]; congr 1; funext ⟨st?, _⟩; cases st? <;> rfl

end StepE2E

/-! ## `CostedReduction` witness -/

section Reduction

variable (C : Crypto) (K : MlKem) {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (Dh : CryptoGames.CKA.DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
  (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
  (idA idB : IdentityKey) (lam : Pt) (ℓ q qep : ℕ)

local notation "AOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "EOps" => e2eOps ℓ zeroPqxdhPrims C K decT encT
local notation "SmSpec" => CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes
local notation "liftCoins" => liftCompCoins (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (I' := coinOnlyIface ℓ Pt) rfl
local notation "liftE" => liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
local notation "initGs" => initEpoch0GsC (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)

@[expose] def uniformStartRedReal :
    CostedReduction AOps (coinOnlyIface ℓ Pt) SmSpec (e2eSessionCodec ℓ Pt)
      (.prod BV256 BV256) .unit .bool .bool where
  σ := liftTy (Pt := Pt) (e2eGsTy ℓ)
  init := initGs idA idB
  handle := liftCoins (r1OracleStepE2EC (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (decT := decT) (encT := encT)
    q (2 + 1) qep (Γ := [e2eGsTy ℓ, smQT]) .v0 .v1)
  finish := .ret (liftE (orE (O' := EOps) (Γ := [e2eGsTy ℓ, .bool]) (boolEq (e2eGsB .v0) .v1) (e2eGsWin .v0)))

/-- Promoted `CostedReduction` for `uniformStartDistinguisher`, guarded by `if ℓ < 10 ^ 6`. -/
@[expose] def uniformStartRed :
    CostedReduction AOps (coinOnlyIface ℓ Pt) SmSpec (e2eSessionCodec ℓ Pt)
      (.prod BV256 BV256) .unit .bool .bool :=
  if ℓ < 10 ^ 6 then uniformStartRedReal C K Dh encPt encT decT idA idB lam ℓ q qep
  else dummyBoolSessionRed (coinOnlyIface ℓ Pt) (.prod BV256 BV256)

/-! ## Shared bounds and `.eval` core -/

abbrev mkEpoch0SessionRedReal
    (stepE2E : Comp EOps (coinE2EIface (coinOnlyIface ℓ Pt)) [e2eGsTy ℓ, smQT] (.prod (smRT GhostStT) (e2eGsTy ℓ)))
    (finE2E : Expr EOps [e2eGsTy ℓ, .bool] .bool) :
    CostedReduction AOps (coinOnlyIface ℓ Pt) SmSpec (e2eSessionCodec ℓ Pt)
      (.prod BV256 BV256) .unit .bool .bool where
  σ := liftTy (Pt := Pt) (e2eGsTy ℓ)
  init := initGs idA idB
  handle := liftCoins stepE2E
  finish := .ret (liftE finE2E)

theorem epoch0SessionRed_gRedBounded_succ_core (hqep : qep ≤ q + 10)
    (stepE2E : Comp EOps (coinE2EIface (coinOnlyIface ℓ Pt)) [e2eGsTy ℓ, smQT] (.prod (smRT GhostStT) (e2eGsTy ℓ)))
    (finE2E : Expr EOps [e2eGsTy ℓ, .bool] .bool)
    (hstepC : stepE2E.cost ≤ 5106010 + 10 * (ℓ / 32 + 1) + 420 * q + 3 * bits (2 + 1) + bits qep + bits (qep + 1))
    (hstepS : stepE2E.size ≤ 200002 + 17 * bits q + 7 * bits (2 + 1) + 4 * bits qep + bits (qep + 1))
    (hfinC : finE2E.cost ≤ 12 * q + 150) (hfinS : finE2E.size ≤ bits q + 50) :
    GRedBounded
      (if ℓ < 10 ^ 6 then mkEpoch0SessionRedReal C K Dh encPt encT decT idA idB lam ℓ stepE2E finE2E
       else dummyBoolSessionRed (coinOnlyIface ℓ Pt) (.prod BV256 BV256))
      Empty.elim (fun _ => 0) q 0 (ratchetCostBudget q (qep + 1)) := by
  have hb3 : bits (2 + 1) = 2 := by decide
  refine gRedBounded_of_bounds _ Empty.elim (fun _ => 0) q 0 (ratchetCostBudget q (qep + 1))
    ?_ ?_ (Nat.le_of_eq ?_)
    (atomicSessionOps_sizeHonest ℓ Pt C K Dh encPt encT decT lam) (atomicSamplers_sizeHonest ℓ Pt)
    (ReductionDsl.atomicSig_ioCapSound ℓ Pt)
    (ReductionDsl.atomicSessionOps_noTbl ℓ Pt C K Dh encPt encT decT lam)
    (ReductionDsl.coinOnlyIface_session_ioHonest ℓ Pt C K Dh encPt encT decT lam)
  · split_ifs with hℓ
    · have := initEpoch0GsC_cost (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) idA idB
      have := liftCompCoins_cost (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) (I' := coinOnlyIface ℓ Pt) rfl stepE2E
      have := liftExpr_cost (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) finE2E
      have := bits_mono (show qep ≤ qep + 1 by omega)
      have := Nat.mul_le_mul_left q
        (show max 1 ((liftCoins stepE2E).cost + 16) ≤ 173600000 + 13440 * q + 64 * bits (qep + 1) by omega)
      exact (show _ ≤ 3020000 + q * (173600000 + 13440 * q + 64 * bits (qep + 1)) + (5000 + 400 * q) by
        dsimp only [mkEpoch0SessionRedReal, CostedReduction.totalCost, coinOnlyIface,
          e2eSessionCodec, Comp.cost]; omega).trans
        (session_cost_le_ratchetCostBudget q (qep + 1) 3020000 (5000 + 400 * q)
          173600000 13440 64 (by omega) (by omega) (by omega) (by omega) (by omega))
    · exact dummyBoolSessionRed_totalCost_le _ rfl _ q (qep + 1)
  · split_ifs with hℓ
    · have hqB : q + 11 ≤ ratchetCostBudget q (qep + 1) := by
        have := session_cost_le_ratchetCostBudget q (qep + 1) 100 (400 * q) 0 0 0
          (by omega) (by omega) (by omega) (by omega) (by omega); omega
      have := bits_mono (show q ≤ ratchetCostBudget q (qep + 1) by omega)
      have := bits_mono (show qep ≤ ratchetCostBudget q (qep + 1) by omega)
      have := bits_mono (show qep + 1 ≤ ratchetCostBudget q (qep + 1) by omega)
      have := initEpoch0GsC_size_le (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) idA idB
      have := liftCompCoins_size_le (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) (I' := coinOnlyIface ℓ Pt) rfl stepE2E
      have := liftExpr_size_le (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) finE2E
      exact size_le_budget_of_log_cost (C₀ := 1810000) (C₁ := 207) (by decide) (by decide)
        (by dsimp only [mkEpoch0SessionRedReal, CostedReduction.size, Comp.size]; omega)
    · exact (dummyBoolSessionRed_size_le (coinOnlyIface ℓ Pt) (.prod BV256 BV256)).trans (Nat.le_add_right _ _)
  · split_ifs with hℓ
    · simp [mkEpoch0SessionRedReal, CostedReduction.totalQueries, initEpoch0GsC_queries_zero,
        liftCompCoins_queries_zero, Comp.queries]
    · exact dummyBoolSessionRed_totalQueries _ _ _ _ _

theorem epoch0SessionRed_eval_core
    (cfg : CryptoGames.SM.ConfigR (GhostState Bytes) (Plain ℓ) Bytes)
    (stepE2E : Comp EOps (coinE2EIface (coinOnlyIface ℓ Pt)) [e2eGsTy ℓ, smQT] (.prod (smRT GhostStT) (e2eGsTy ℓ)))
    (finE2E : Expr EOps [e2eGsTy ℓ, .bool] .bool)
    (finSem : GameState (GhostState Bytes) (Plain ℓ) Bytes → Bool → Bool)
    (A : CryptoGames.SM.Adversary (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
    (rc : RootKey × BitVec 256) (hA : MakesAtMostQueries A q)
    (hstep : ∀ (s : GameState (GhostState Bytes) (Plain ℓ) Bytes) (sq : (SmSpec).Domain),
      SmReachBounded C K q s →
      stepE2E.eval (.cons (e2eGsEnc s) (.cons (smQenc (St := GhostState Bytes) sq) .nil)) =
        Prod.map (smRenc (stT := GhostStT) id sq) e2eGsEnc <$>
          (coinE2EIface (coinOnlyIface ℓ Pt)).liftP ((oracleImplR
            (sessionSchemeFixedSpk (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) idA idB) ℓ 0)
            3 qep cfg sq).run s))
    (hfin : ∀ (s : GameState (GhostState Bytes) (Plain ℓ) Bytes) (b' : Bool),
      SmReachBounded C K q s → finE2E.eval (.cons (e2eGsEnc s) (.cons b' .nil)) = finSem s b') :
    (mkEpoch0SessionRedReal C K Dh encPt encT decT idA idB lam ℓ stepE2E finE2E).eval (fun _ => A) rc =
      (do
        let r ← epoch0InitImpl C K idA idB ℓ rc
        let out ← (simulateQ
          ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
              (StateT (GameState (GhostState Bytes) (Plain ℓ) Bytes) ProbComp) +
            oracleImplR (libsignalSessionSchemeFromEpoch0Keys (paramsV1 C K idA idB) ℓ rc.1 rc.2)
              3 qep cfg) A).run r.2
        pure (finSem out.2 out.1)) := by
  set sm := libsignalSessionSchemeFromEpoch0Keys (paramsV1 C K idA idB) ℓ rc.1 rc.2
  let so : QueryImpl (unifSpec + CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
      (StateT (GameState (GhostState Bytes) (Plain ℓ) Bytes) ProbComp) :=
    (QueryImpl.ofLift unifSpec ProbComp).liftTarget
      (StateT (GameState (GhostState Bytes) (Plain ℓ) Bytes) ProbComp) + oracleImplR sm 3 qep cfg
  let enc : GameState (GhostState Bytes) (Plain ℓ) Bytes → (liftTy (Pt := Pt) (e2eGsTy ℓ)).denote :=
    fun st => liftVal (Pt := Pt) (e2eGsEnc st)
  exact eval_eq_simulateQ_of_enc
    (mkEpoch0SessionRedReal C K Dh encPt encT decT idA idB lam ℓ stepE2E finE2E)
    enc (fun m st => m ≤ q ∧ SmReachBounded C K (q - m) st)
    (epoch0InitImpl C K idA idB ℓ) so (fun s₁ b' => pure (finSem s₁ b')) q rc
    (initEpoch0GsC_eval idA idB rc)
    (fun r hr => ⟨Nat.le_refl q, (Nat.sub_self q).symm ▸ smReachBounded_epoch0InitImpl C K idA idB ℓ rc hr⟩)
    (fun _ _ => rfl)
    (fun m sq s hs => by
      have horacle := oracleImplR_epoch0Keys_eq_fixedSpk C K idA idB ℓ 3 qep rc 0 cfg
      refine ⟨?_, fun r hr => ?_⟩
      · have hev := liftCompCoins_eval (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
          (encT := encT) (decT := decT) (lam := lam) (I' := coinOnlyIface ℓ Pt) rfl stepE2E
          (.cons (e2eGsEnc s) (.cons (smQenc (St := GhostState Bytes) sq) .nil))
        change (liftCompCoins rfl stepE2E).eval (.cons (enc s) (.cons (liftVal (Pt := Pt) _) .nil)) =
          liftVal (Pt := Pt) <$> _ at hev
        rw [liftVal_smQenc] at hev
        change (liftCompCoins rfl stepE2E).eval _ >>= _ = _
        rw [hev, hstep s sq (hs.2.mono (by omega)),
          liftP_unif_eq_self (coinE2EIface (coinOnlyIface ℓ Pt)) (fun _ => rfl), ← horacle]
        simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
        exact bind_congr fun ⟨ans, s'⟩ => congrArg pure
          (Prod.ext (e2eSessionCodec_rdec_liftVal_smRenc (Pt := Pt) sq ans) rfl)
      · dsimp only [so, Sum.elim_inr] at hr; rw [horacle] at hr
        exact ⟨by omega, (show q - (m + 1) + 1 = q - m by omega) ▸
          smReachBounded_oracleImplR C K idA idB ℓ 3 qep (q - (m + 1)) 0 cfg sq hs.2 hr⟩)
    (fun s₁ b' hs => by
      dsimp only [mkEpoch0SessionRedReal, Comp.eval]
      have hev := liftExpr_eval (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) finE2E (.cons (e2eGsEnc s₁) (.cons b' .nil))
      change (liftExpr finE2E).eval (.cons (enc s₁) (.cons b' .nil)) = _ at hev
      rw [hev, hfin s₁ b' (Nat.sub_zero q ▸ hs.2)]; rfl)
    (fun {m n} s hmn hn => ⟨by omega, hn.2.mono (by omega)⟩)
    (fun _ => A) (fun _ => isQueryBoundP_of_makesAtMostQueries hA)

theorem uniformStartRed_gRedBounded_succ (hqep : qep ≤ q + 10) :
    GRedBounded (uniformStartRed C K Dh encPt encT decT idA idB lam ℓ q qep)
      Empty.elim (fun _ => 0) q 0 (ratchetCostBudget q (qep + 1)) :=
  epoch0SessionRed_gRedBounded_succ_core C K Dh encPt encT decT idA idB lam ℓ q qep hqep _ _
    (by have h := r1OracleStepE2EC_cost (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (decT := decT)
          (encT := encT) q (2 + 1) qep (Γ := [e2eGsTy ℓ, smQT]) .v0 .v1
        simp only [Expr.v0, Expr.v1, Expr.cost] at h ⊢; omega)
    (by have h := r1OracleStepE2EC_size_le (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (decT := decT)
          (encT := encT) q (2 + 1) qep (Γ := [e2eGsTy ℓ, smQT]) .v0 .v1
        simp only [Expr.v0, Expr.v1, Expr.size] at h ⊢; omega)
    (by simp only [orE, boolEq, e2eGsB, e2eGsWin, Expr.v0, Expr.v1, Expr.cost]; omega)
    (by simp only [orE, boolEq, e2eGsB, e2eGsWin, Expr.v0, Expr.v1, Expr.size]; omega)

theorem uniformStartRed_eval
    (A : CryptoGames.SM.Adversary (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
    (rc : RootKey × BitVec 256)
    (hA : MakesAtMostQueries A q) (hℓ : ℓ < 10 ^ 6) :
    (uniformStartRed C K Dh encPt encT decT idA idB lam ℓ q qep).eval (fun _ => A) rc =
      uniformStartDistinguisher (paramsV1 C K idA idB) ℓ
        (configR1OnCurve (ratchetKeyAdmissible protoSignalCodec decT encT)) qep A rc := by
  unfold uniformStartRed uniformStartRedReal; simp only [hℓ, ↓reduceIte]
  set cfg := configR1OnCurve (ratchetKeyAdmissible protoSignalCodec decT encT)
  set sm := libsignalSessionSchemeFromEpoch0Keys (paramsV1 C K idA idB) ℓ rc.1 rc.2
  rw [epoch0SessionRed_eval_core C K Dh encPt encT decT idA idB lam ℓ q qep cfg _ _
    (fun s₁ b' => s₁.b == b' || s₁.win) A rc hA
    (fun s sq hreach => r1OracleStepE2EC_eval q (2 + 1) qep _ _ _ idA idB 0 s sq hreach rfl rfl)
    (fun s₁ b' _ => by
      simp [orE_eval, boolEq_eval, e2eGsB, e2eGsWin, e2eGsEnc, Expr.eval, Expr.v0, Expr.v1])]
  unfold uniformStartDistinguisher runR epoch0InitImpl
  simp only [bind_assoc, pure_bind]
  refine bind_congr fun b => bind_congr fun k =>
    bind_congr_of_mem_support' _ fun ⟨b', s₁⟩ hr => ?_
  have hb_pres : ∀ {α : Type} {oa : OracleComp _ α} (s : GameState (GhostState Bytes) (Plain ℓ) Bytes)
      (r : α × GameState (GhostState Bytes) (Plain ℓ) Bytes),
      r ∈ support ((simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
        (StateT (GameState (GhostState Bytes) (Plain ℓ) Bytes) ProbComp) +
        oracleImplR sm 3 qep cfg) oa).run s) → r.2.b = s.b := by
    intro α oa; induction oa using OracleComp.inductionOn with
    | pure _ => intro _ _ h0; simp at h0; subst h0; rfl
    | query_bind qy _ ih =>
      intro s r h0; rw [run_simulateQ_query_bind, mem_support_bind_iff] at h0
      obtain ⟨⟨u, s'⟩, hst, h0⟩ := h0; refine (ih u s' r h0).trans ?_
      rcases qy with n | sq
      · change (u, s') ∈ support ((StateT.lift (query (spec := unifSpec) n)).run s) at hst
        simp only [StateT.run_lift, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hst
        obtain ⟨_, -, h1⟩ := hst; exact congrArg GameState.b (Prod.mk.inj h1).2
      · exact oracleImplR_preserves_b sm 3 qep cfg sq s hst
  rw [hb_pres (initState sm.sendPart k b) (b', s₁) hr]; rfl

end Reduction

end Computational.Proofs.Game.PromotedCostedReds.UniformStartDistinguisherProg
