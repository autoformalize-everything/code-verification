/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHaltedBase
import Computational.Proofs.ReductionDsl.SessionIoFacts
import Computational.Proofs.Game.PromotedCostedReds.KemFailRedInitCost
import Computational.Proofs.ReductionDsl.GRedBoundedOfBounds
import Computational.Proofs.ReductionDsl.SizeBudgetBridge
import Computational.Proofs.SessionCostedBase
import Computational.Proofs.Tactics.RdslBoundTactic

/-!
# Static Cost, Size, Query, and `GRedBounded` Proofs for `SimDeliverForgeHalted`

Proves total query, execution cost, syntactic size, and `GRedBounded` bounds for
`simDeliverForgeRedProgHalted`.-/

public section

namespace Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHaltedCost

set_option autoImplicit false
set_option linter.unusedSectionVars false

open OracleSpec OracleComp
open _root_.ReductionDsl (Iface Ty Expr Comp CostedReduction bits reductionSizeBudget
  isGameQuery atomicSig atomicSessionOps fig8SmIfaceDF e2eSessionCodec
  PlainT BV256 BV512 U32 B smQT fig8CtT)
open _root_.CryptoGames.CBC (Plain)
open _root_.CryptoGames.CKA (DHFun)
open _root_.CryptoGames.SM.Construction.DeliverForge (MakesAtMostQueriesDF specDF)
open _root_.CryptoGames.Ratchet.LibsignalInst (LibsignalMsgPublicPart)
open _root_.CryptoGames.Ratchet.LibsignalSim (Fig8St Fig8C)
open _root_.CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey GhostState)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.LibsignalSession (GRedBounded ratchetCostBudget ratchetCostBudget_pos)
open CryptoVerification.E2E (Bytes paramsV1)
open CryptoVerification.E2E.Costed (gRedBounded_of_bounds)
open Computational.Proofs.ReductionDsl.SizeBudgetBridge (bits_mono bits_mul_le)
open Computational.Proofs.Game.PromotedCostedReds.AtomicOpsHonest
  (atomicSamplers_sizeHonest atomicSessionOps_sizeHonest)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge
  (sessPureOp sessSpqrKemOp atomicDraw256 atomicDraw256_cost atomicDraw256_queries_zero)
open Computational.Proofs.Game.PromotedCostedReds.SessionProgCommon
  (dummyBoolSessionRed_totalQueries dummyBoolSessionRed_totalCost_le
   dummyBoolSessionRed_size_le session_cost_le_ratchetCostBudget)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8LoopAndCost
  (simMirT initSimCE cost_initSimCE two_mul_expr_size_le_atomicExprDescBits
   two_mul_comp_size_le_atomicCompDescBits)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8State (mSafeChE mEpMgmtE mNoBobEpoch0E)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8WireSnap
  (optBytesLitE mkPubAtomicC mkPubAtomicC_queries)
open Computational.Proofs.Game.PromotedCostedReds.KemFailRedLoopAndCost
  (atomicSessionOpDescBits atomicExprDescBits atomicCompDescBits)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeSanOracle (dfFullT)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepSendCorrCost
  (dfIdxPredU32E dfPostSendStateE dfPostSendStateE_cost dfPostSendStateE_descBits_le)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepSendCorr
  (simDeliverForgeSendCorrSpec)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepRecvFwd
  (dfRecvHookC dfRecvHookC_queries dfRecvHookC_cost dfRecvHookC_descBits_le)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeBase
  (two_mul_atomicSessionOps_opSize_le)
open Computational.Proofs.Game.PromotedCostedReds.KemFailRedInit (kemTrackT initKemTrackAtomicE)
open Computational.Proofs.Game.PromotedCostedReds.KemFailRedInitCost (initKemTrackAtomicE_cost)
open Computational.Proofs.Game.PromotedCostedReds.KemFailRedDeliverWitnessSub
  (findRevHonestIdxE kemOnDeliverPostAtomicE findRevHonestIdxE_cost
   findRevHonestIdxE_descBits_le kemOnDeliverPostAtomicE_cost kemOnDeliverPostAtomicE_descBits_le)
open Computational.Proofs.Game.PromotedCostedReds.KemFailBadHalted
  (honestExchangeFailsPolyC_queries_zero honestExchangeFailsPolyC_cost_le
   honestExchangeFailsPolyC_size_le)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHaltedBase
  (dfHaltedT nextKemCandPolyC stepKemFailSendPolyC dfDrawRqC dfDrawRcOptC
   dfSendStepHaltedC wkTop1CompH dfSendArgTH dfRecvArgTH dfStepHaltedC
   simDeliverForgeInitHaltedC simDeliverForgeFinishHaltedC simDeliverForgeRedProgHalted)

section Bounds

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ℓ : ℕ} {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

local notation "ASig" => atomicSig ℓ Pt
local notation "AOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "DFIface" => fig8SmIfaceDF ℓ Pt
local notation "eBits" => atomicExprDescBits atomicSessionOpDescBits
local notation "cBits" => atomicCompDescBits atomicSessionOpDescBits (fun _ => 8) (fun _ => 8)

private theorem stepKemFailSendPolyC_queries_zero (q : ℕ) {ι : Type} {T : OracleSpec ι}
    {I : Iface ASig T} {Γ : List (Ty ASig)}
    (trE : Expr AOps Γ (kemTrackT ℓ Pt)) (qBE : Expr AOps Γ .bool) (rqE : Expr AOps Γ BV512)
    (w : I.Tag → ℕ) (ws : I.smp.Samp → ℕ) :
    (stepKemFailSendPolyC q (I := I) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) trE qBE rqE).queries w ws = 0 := by
  simp [stepKemFailSendPolyC, nextKemCandPolyC, Comp.queries, honestExchangeFailsPolyC_queries_zero]

private theorem dfSendStepHaltedC_queries (idA idB : IdentityKey) (qep q : ℕ)
    {Γ : List (Ty ASig)} (stHaltedE : Expr AOps Γ (dfHaltedT ℓ Pt))
    (qE : Expr AOps Γ .bool) (m0E : Expr AOps Γ PlainT)
    (chalE : Expr AOps Γ (.opt PlainT)) (rE : Expr AOps Γ (.opt BV512)) :
    (dfSendStepHaltedC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) idA idB qep q stHaltedE qE m0E chalE rE).queries
      (fun _ => 1) (fun _ => 0) ≤ 1 := by
  simp only [dfSendStepHaltedC, dfDrawRqC, dfDrawRcOptC, Comp.queries,
    stepKemFailSendPolyC_queries_zero, mkPubAtomicC_queries]; omega

private theorem dfStepHaltedC_queries (idA idB : IdentityKey) (qep q : ℕ) :
    (dfStepHaltedC ℓ C K idA idB Dh encPt encT decT lam qep q).queries
      (fun _ => 1) (fun _ => 0) ≤ 1 := by
  let Γs : List (Ty ASig) := [dfSendArgTH ℓ Pt, dfHaltedT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)]
  let Γc : List (Ty ASig) :=
    [.bool, .sum (dfRecvArgTH ℓ Pt) .bool, dfHaltedT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)]
  have hs := dfSendStepHaltedC_queries (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) idA idB qep q (Γ := Γs)
    (.var (.succ .zero)) (.fst (.var .zero)) (.fst (.snd (.var .zero)))
    (.fst (.snd (.snd (.var .zero)))) (.snd (.snd (.snd (.var .zero))))
  have hr : Comp.queries (O := AOps) (I := DFIface) (fun _ => 1) (fun _ => 0)
      (dfRecvHookC (Pt := Pt) (ℓ := ℓ) C K idA idB Dh encPt encT decT lam qep q) ≤ 1 :=
    dfRecvHookC_queries (Pt := Pt) (ℓ := ℓ) C K idA idB Dh encPt encT decT lam qep q
  have hc := (simDeliverForgeSendCorrSpec ℓ C K idA idB Dh encPt encT decT lam qep q).hcorr_q
    (Γ := Γc) (.fst (.var (.succ (.succ .zero)))) (.var .zero)
  simp only [dfStepHaltedC, wkTop1CompH, Comp.queries, Comp.renameM_queries] at hs hr hc ⊢; omega

theorem simDeliverForgeInitHaltedC_queries_zero
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (w : (fig8SmIfaceDF ℓ Pt).Tag → ℕ) :
    (simDeliverForgeInitHaltedC (ℓ := ℓ) (Pt := Pt)
      C K Dh encPt encT decT lam).queries w (fun _ => 0) = 0 := by
  simp [simDeliverForgeInitHaltedC, Comp.queries, atomicDraw256_queries_zero]

theorem simDeliverForgeFinishHaltedC_queries_zero
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (w : (fig8SmIfaceDF ℓ Pt).Tag → ℕ) :
    (simDeliverForgeFinishHaltedC (ℓ := ℓ) (Pt := Pt)
      C K Dh encPt encT decT lam).queries w (fun _ => 0) = 0 := rfl

theorem simDeliverForgeRedProgHalted_totalQueries_le
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep q : ℕ) :
    (simDeliverForgeRedProgHalted ℓ C K idA idB Dh encPt encT decT lam qep q).totalQueries
      (fun _ => 1) (fun _ => 0) q ≤ q := by
  unfold simDeliverForgeRedProgHalted; split_ifs with hℓ
  · simp only [CostedReduction.totalQueries, simDeliverForgeInitHaltedC_queries_zero,
      simDeliverForgeFinishHaltedC_queries_zero, zero_add, add_zero]
    exact (Nat.mul_le_mul_left q (dfStepHaltedC_queries (ℓ := ℓ) (Pt := Pt) (C := C) (K := K)
      (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) idA idB qep q)).trans
      (by omega)
  · rw [dummyBoolSessionRed_totalQueries]; exact Nat.zero_le q

theorem simDeliverForgeRedProgHalted_makesAtMostQueriesDF
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep q : ℕ)
    (A : CryptoGames.SM.Adversary (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
    (hq : CryptoGames.SM.MakesAtMostQueries A q) :
    MakesAtMostQueriesDF
      ((simDeliverForgeRedProgHalted ℓ C K idA idB Dh encPt encT decT lam qep q).eval
        (fun _ => A) ()) q := by
  rw [CryptoGames.Ratchet.LibsignalSim.makesAtMostQueriesDF_iff_isGameQuery]
  exact (CostedReduction.queryBound_eval
    (simDeliverForgeRedProgHalted ℓ C K idA idB Dh encPt encT decT lam qep q)
    (isGameQuery (G := specDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt)))
    (fun _ => 1) (fun _ => 0) (fun _ _ _ => le_rfl)
    (fun n => by simp [isGameQuery, OracleComp.isQueryBoundP_query_iff])
    (fun _ => A) q (fun _ => SessionProgCommon.isQueryBoundP_of_makesAtMostQueries hq) ()).mono
    (simDeliverForgeRedProgHalted_totalQueries_le C K idA idB Dh encPt encT decT lam qep q)

private theorem stepKemFailSendPolyC_cost_le (q : ℕ) {ι : Type} {T : OracleSpec ι}
    {I : Iface ASig T} {Γ : List (Ty ASig)}
    (trE : Expr AOps Γ (kemTrackT ℓ Pt)) (qBE : Expr AOps Γ .bool) (rqE : Expr AOps Γ BV512) :
    (stepKemFailSendPolyC q (I := I) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) trE qBE rqE).cost ≤
      trE.cost + qBE.cost + rqE.cost + 4 * q + 1160000 := by
  rdsl_ub! using [honestExchangeFailsPolyC_cost_le, SimFig8State.cost_sOpSpqr,
    SimFig8State.cost_sOpPure, List.length_singleton, PNat.val_ofNat]

private theorem dfSendStepHaltedC_cost (idA idB : IdentityKey) (qep q : ℕ) (hℓ : ℓ < 10 ^ 6)
    {Γ : List (Ty ASig)} (stHaltedE : Expr AOps Γ (dfHaltedT ℓ Pt))
    (qE : Expr AOps Γ .bool) (m0E : Expr AOps Γ PlainT)
    (chalE : Expr AOps Γ (.opt PlainT)) (rE : Expr AOps Γ (.opt BV512)) :
    (dfSendStepHaltedC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) idA idB qep q stHaltedE qE m0E chalE rE).cost ≤
      stHaltedE.cost + qE.cost + m0E.cost + chalE.cost + rE.cost +
        10000000 + 100 * q + 512 * bits (qep + 1) := by
  have _ : bits qep ≤ bits (qep + 1) := bits_mono (Nat.le_succ qep)
  have hdrq : ∀ {Δ} (r : Expr AOps Δ (.opt BV512)), (dfDrawRqC r).cost ≤ r.cost + 50 := fun _ => by
    dsimp only [dfDrawRqC, fig8SmIfaceDF, _root_.ReductionDsl.atomicSamplers,
      _root_.ReductionDsl.unifSamplers, _root_.ReductionDsl.AtomicUnifBase.cost,
      Expr.v0, Comp.cost, Expr.cost]; omega
  have hdrc : ∀ {Δ} (r : Expr AOps Δ (.opt BV512)), (dfDrawRcOptC r).cost ≤ r.cost + 50 := fun _ => by
    dsimp only [dfDrawRcOptC, fig8SmIfaceDF, _root_.ReductionDsl.atomicSamplers,
      _root_.ReductionDsl.unifSamplers, _root_.ReductionDsl.AtomicUnifBase.cost,
      Expr.v0, Comp.cost, Expr.cost]; omega
  have hidx : ∀ {Δ} (i : Expr AOps Δ .nat), (dfIdxPredU32E i).cost ≤ i.cost + 50 := fun _ => by
    rdsl_ub! using [SimFig8State.cost_sOpPure]
  have hab : ∀ {Δ}, (optBytesLitE (Γ := Δ) (paramsV1 C K idA idB).addrAB : Expr AOps Δ _).cost ≤ 70 :=
    fun {_} => SimFig8WireSnap.optBytesLitE_cost _ 36
      (SimFig8Crypto.serializedPartyAddresses_len_le_36 .A .B)
  rdsl_ub! using [SimFig8State.cost_mNoBobEpoch0E, SimFig8State.cost_mEpMgmtE,
    SimFig8State.cost_mSafeChE, hdrq, stepKemFailSendPolyC_cost_le, hdrc,
    hidx, SimFig8WireSnap.mkPubAtomicC_cost, hab, dfPostSendStateE_cost]

private theorem dfStepHaltedC_cost (idA idB : IdentityKey) (qep q : ℕ) (hℓ : ℓ < 10 ^ 6) :
    (dfStepHaltedC ℓ C K idA idB Dh encPt encT decT lam qep q).cost ≤
      199000000 + 100000000 * q + 4096 * bits (qep + 1) := by
  have hrc : Comp.cost (O := AOps) (I := DFIface)
      (dfRecvHookC (Pt := Pt) (ℓ := ℓ) C K idA idB Dh encPt encT decT lam qep q) ≤
      185000000 + 40000000 * q + 512 * bits (qep + 1) :=
    dfRecvHookC_cost (Pt := Pt) (ℓ := ℓ) C K idA idB Dh encPt encT decT lam qep q hℓ
  have hcc : ∀ {Δ : List (Ty ASig)} (s : Expr AOps Δ _) (q0 : Expr AOps Δ _),
      ((simDeliverForgeSendCorrSpec ℓ C K idA idB Dh encPt encT decT lam qep q).corrC s q0).cost ≤
        s.cost + q0.cost + 20000000 + 30000000 * q :=
    fun s q0 => (simDeliverForgeSendCorrSpec ℓ C K idA idB Dh encPt encT decT lam qep q).hcorr_c hℓ s q0
  rdsl_ub! using [dfSendStepHaltedC_cost, findRevHonestIdxE_cost, hrc,
    kemOnDeliverPostAtomicE_cost, hcc, Comp.renameM_cost]

theorem simDeliverForgeInitHaltedC_cost_le
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    (simDeliverForgeInitHaltedC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam).cost ≤ 5000 := by
  have hc := cost_initSimCE (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) (Γ := [BV256, .unit])
    (sessSpqrKemOp .spqrV1InitOp (.pair (.bool true) (.var .zero)))
    (sessSpqrKemOp .spqrV1InitOp (.pair (.bool false) (.var .zero)))
  have htr := initKemTrackAtomicE_cost (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (Γ := [BV256, .unit]) (.var .zero)
  have hdraw := atomicDraw256_cost (ℓ := ℓ) (Pt := Pt)
    (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := fig8SmIfaceDF ℓ Pt)
    (Γ := [.unit]) rfl
  dsimp only [simDeliverForgeInitHaltedC]
  generalize initKemTrackAtomicE (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) (.var .zero) = etr at htr ⊢
  dsimp only [Comp.cost, Expr.cost] at hc htr ⊢; rw [hdraw]
  dsimp only [sessSpqrKemOp, _root_.ReductionDsl.atomicSessionOps, _root_.ReductionDsl.Ops.sum,
    _root_.ReductionDsl.atomicSpqrKemOps, _root_.ReductionDsl.AtomicSpqrKemOp.cost, Sum.elim] at hc htr ⊢
  omega

theorem simDeliverForgeFinishHaltedC_cost_le
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    (simDeliverForgeFinishHaltedC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam).cost ≤ 4 := by
  simp [simDeliverForgeFinishHaltedC, Comp.cost, Expr.cost]

theorem simDeliverForgeRedProgHalted_totalCost_le
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep q : ℕ) :
    (simDeliverForgeRedProgHalted ℓ C K idA idB Dh encPt encT decT lam qep q).totalCost q ≤
      ratchetCostBudget q (qep + 1) := by
  unfold simDeliverForgeRedProgHalted; split_ifs with hℓ
  · have hi := simDeliverForgeInitHaltedC_cost_le (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam
    have hf := simDeliverForgeFinishHaltedC_cost_le (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam
    have hs := dfStepHaltedC_cost (ℓ := ℓ) (Pt := Pt) (C := C) (K := K)
      (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) idA idB qep q hℓ
    have hmul := Nat.mul_le_mul_left q (show max 1
      ((dfStepHaltedC ℓ C K idA idB Dh encPt encT decT lam qep q).cost + 16) ≤
      199000020 + 100000000 * q + 4096 * bits (qep + 1) by omega)
    exact (show CostedReduction.totalCost _ q ≤
        5000 + q * (199000020 + 100000000 * q + 4096 * bits (qep + 1)) + 4 by
      dsimp only [CostedReduction.totalCost]; omega).trans
      (session_cost_le_ratchetCostBudget q (qep + 1)
        5000 4 199000020 100000000 4096 (by omega) (by omega) (by omega) (by omega) (by omega))
  · exact dummyBoolSessionRed_totalCost_le (fig8SmIfaceDF ℓ Pt) rfl .unit q (qep + 1)

private theorem expr_sz_of_bits {Γ : List (Ty ASig)} {t : Ty ASig} (e : Expr AOps Γ t) {b : ℕ}
    (h : eBits e ≤ b) : e.size ≤ b / 2 := by
  have := two_mul_expr_size_le_atomicExprDescBits atomicSessionOpDescBits e
    two_mul_atomicSessionOps_opSize_le; omega

private theorem comp_sz_of_bits {Γ : List (Ty ASig)} {t : Ty ASig} (c : Comp AOps DFIface Γ t) {b : ℕ}
    (h : cBits c ≤ b) : c.size ≤ b / 2 := by
  have := two_mul_comp_size_le_atomicCompDescBits atomicSessionOpDescBits (fun _ => 8) (fun _ => 8)
    c two_mul_atomicSessionOps_opSize_le; omega

private theorem stepKemFailSendPolyC_size_le (q : ℕ) {ι : Type} {T : OracleSpec ι}
    {I : Iface ASig T} {Γ : List (Ty ASig)}
    (trE : Expr AOps Γ (kemTrackT ℓ Pt)) (qBE : Expr AOps Γ .bool) (rqE : Expr AOps Γ BV512) :
    (stepKemFailSendPolyC q (I := I) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) trE qBE rqE).size ≤
      trE.size + qBE.size + rqE.size + bits (q + 1) + 920 := by
  have hop : ∀ (o : _root_.ReductionDsl.AtomicPureOp),
      (AOps).opSize (.inl (.inl (.inl (.inl o)))) = o.opSize := fun _ => rfl
  have hspqr : ∀ (o : _root_.ReductionDsl.AtomicSpqrKemOp), (AOps).opSize (.inr o) = 0 := fun _ => rfl
  rdsl_ub! using [hop, hspqr, honestExchangeFailsPolyC_size_le, List.length_cons, List.length_nil]

private theorem dfSendStepHaltedC_size_le (idA idB : IdentityKey) (qep q : ℕ)
    {Γ : List (Ty ASig)} (stHaltedE : Expr AOps Γ (dfHaltedT ℓ Pt))
    (qE : Expr AOps Γ .bool) (m0E : Expr AOps Γ PlainT)
    (chalE : Expr AOps Γ (.opt PlainT)) (rE : Expr AOps Γ (.opt BV512)) :
    (dfSendStepHaltedC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) idA idB qep q stHaltedE qE m0E chalE rE).size ≤
      stHaltedE.size + qE.size + m0E.size + chalE.size + rE.size +
        890000 + 8 * bits (q + 1) + 8 * bits (qep + 1) := by
  have _ : bits qep ≤ bits (qep + 1) := bits_mono (Nat.le_succ qep)
  have hmnb : ∀ {Δ} (s q0 : Expr AOps Δ _), (mNoBobEpoch0E s q0).size ≤ (eBits s + eBits q0) / 2 + 500 :=
    fun s q0 => (expr_sz_of_bits _ (SimFig8State.mNoBobEpoch0E_descBits_le _ s q0)).trans (by omega)
  have hmep : ∀ {Δ} (s q0 r0 : Expr AOps Δ _),
      (mEpMgmtE qep s q0 r0).size ≤ (eBits s + eBits q0 + eBits r0) / 2 + 2 * bits qep + 2300 :=
    fun s q0 r0 => (expr_sz_of_bits _ (SimFig8State.mEpMgmtE_descBits_le _ qep s q0 r0)).trans (by omega)
  have hmsc : ∀ {Δ} (s q0 : Expr AOps Δ _), (mSafeChE s q0).size ≤ eBits s + eBits q0 / 2 + 200 :=
    fun s q0 => (expr_sz_of_bits _ (SimFig8State.mSafeChE_descBits_le _ s q0)).trans (by omega)
  have hpub : ∀ {Δ} (inp : Expr AOps Δ _), (mkPubAtomicC DFIface inp).size ≤ eBits inp / 2 + 13500 :=
    fun inp => (comp_sz_of_bits _ (SimFig8WireSnap.mkPubAtomicC_descBits_le
      DFIface (fun _ => 8) (fun _ => 8) inp)).trans (by omega)
  have hab : ∀ {Δ}, eBits (optBytesLitE (Γ := Δ) (paramsV1 C K idA idB).addrAB : Expr AOps Δ _) ≤ 1100 :=
    fun {_} => SimFig8WireSnap.optBytesLitE_descBits_le _
      (fun v hv => (SimFig8Crypto.serializedPartyAddresses_len_le_36 .A .B v hv).trans (by omega))
  have hpost : ∀ {Δ} (stE : Expr AOps Δ (dfFullT ℓ Pt)) (s1E : Expr AOps Δ (simMirT ℓ Pt))
      (qE : Expr AOps Δ .bool) (m0E : Expr AOps Δ PlainT) (isCh : Expr AOps Δ .bool)
      (pq'E : Expr AOps Δ (B 32)) (pnE : Expr AOps Δ U32)
      (cE : Expr AOps Δ (fig8CtT (ℓ := ℓ) (Pt := Pt))),
      (dfPostSendStateE idA idB stE s1E qE m0E isCh pq'E pnE cE).size ≤
      eBits stE + eBits s1E + eBits qE + eBits m0E + eBits isCh + eBits pq'E + eBits pnE +
        eBits cE + 18000 :=
    fun stE s1E qE m0E isCh pq'E pnE cE =>
      (expr_sz_of_bits _ (dfPostSendStateE_descBits_le ℓ C K idA idB Dh encPt encT decT lam
        stE s1E qE m0E isCh pq'E pnE cE)).trans (by omega)
  have hop : ∀ (o : _root_.ReductionDsl.AtomicPureOp),
      (AOps).opSize (.inl (.inl (.inl (.inl o)))) = o.opSize := fun _ => rfl
  rdsl_ub! using [hop, hmnb, hmep, hmsc, stepKemFailSendPolyC_size_le, hpub, hab, hpost]

private theorem dfStepHaltedC_size_le (idA idB : IdentityKey) (qep q : ℕ) (hℓ : ℓ < 10 ^ 6) :
    (dfStepHaltedC ℓ C K idA idB Dh encPt encT decT lam qep q).size ≤
      2 ^ 21 + 3800 * bits (ratchetCostBudget q (qep + 1) + (qep + 1)) := by
  have _ : bits (qep + 1) ≤ bits (ratchetCostBudget q (qep + 1) + (qep + 1)) :=
    bits_mono (Nat.le_add_left _ _)
  have _ : bits (q + 1) ≤ bits (ratchetCostBudget q (qep + 1) + (qep + 1)) := by
    have := ratchetCostBudget_pos q (qep + 1); exact bits_mono (by omega)
  have _ : bits q ≤ bits (q + 1) := bits_mono (Nat.le_succ q)
  have hfnd : ∀ {Δ} (h0 q0 w0 : Expr AOps Δ _),
      (findRevHonestIdxE q h0 q0 w0).size ≤ (eBits h0 + eBits q0 + eBits w0) / 2 + 4 * bits q + 1000 :=
    fun h0 q0 w0 => (expr_sz_of_bits _ (findRevHonestIdxE_descBits_le q h0 q0 w0)).trans (by omega)
  have hr : (dfRecvHookC (Pt := Pt) (ℓ := ℓ) C K idA idB Dh encPt encT decT lam qep q).size ≤
      2 ^ 20 + 2600 * bits (ratchetCostBudget q (qep + 1) + (qep + 1)) :=
    (comp_sz_of_bits _ (dfRecvHookC_descBits_le (Pt := Pt) (ℓ := ℓ)
      C K idA idB Dh encPt encT decT lam qep q hℓ)).trans (by omega)
  have hdel : ∀ {Δ} (a b c d : Expr AOps Δ _),
      (kemOnDeliverPostAtomicE q a b c d).size ≤
        (eBits a + eBits b + eBits c + eBits d) / 2 + 20 * bits (q + 1) + 20000 :=
    fun a b c d => (expr_sz_of_bits _ (kemOnDeliverPostAtomicE_descBits_le q a b c d)).trans (by omega)
  have hcorr : ∀ {Δ} (s q0 : Expr AOps Δ _),
      ((simDeliverForgeSendCorrSpec ℓ C K idA idB Dh encPt encT decT lam qep q).corrC s q0).size ≤
        4 * (eBits s + eBits q0) + 2 ^ 17 + 512 * bits (ratchetCostBudget q (qep + 1) + (qep + 1)) :=
    fun s q0 => (comp_sz_of_bits _ ((simDeliverForgeSendCorrSpec ℓ C K idA idB Dh encPt encT decT lam
      qep q).hcorr_d hℓ s q0)).trans (by omega)
  rdsl_ub! using [dfSendStepHaltedC_size_le, hfnd, hr, hdel, hcorr, Comp.renameM_size]

theorem simDeliverForgeInitHaltedC_size_le
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    (simDeliverForgeInitHaltedC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam).size ≤ 2000 := by
  have hb0 : bits 0 = 1 := by decide
  dsimp only [simDeliverForgeInitHaltedC, atomicDraw256, initSimCE, SimFig8LoopAndCost.initSimMirE,
    SimFig8LoopAndCost.keptUnknownE, initKemTrackAtomicE, KemFailRedInit.initV1BraidStAtomicE,
    SimFig8State.eLet, sessPureOp, sessSpqrKemOp]
  simp only [Comp.size, Expr.size, hb0]
  dsimp only [atomicSessionOps, _root_.ReductionDsl.atomicFig8Ops, _root_.ReductionDsl.atomicFsOps,
    _root_.ReductionDsl.atomicPureOps, _root_.ReductionDsl.atomicSpqrKemOps,
    _root_.ReductionDsl.Ops.sum, Sum.elim, _root_.ReductionDsl.AtomicPureOp.opSize,
    List.length_cons, List.length_nil]
  omega

theorem simDeliverForgeFinishHaltedC_size_le
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    (simDeliverForgeFinishHaltedC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam).size ≤ 10 := by
  simp [simDeliverForgeFinishHaltedC, Comp.size, Expr.size]

theorem simDeliverForgeRedProgHalted_size_le
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep q : ℕ) (hqep : qep ≤ q + 10) :
    (simDeliverForgeRedProgHalted ℓ C K idA idB Dh encPt encT decT lam qep q).size ≤
      reductionSizeBudget + 2 ^ 12 * bits (ratchetCostBudget q (qep + 1)) := by
  unfold simDeliverForgeRedProgHalted; split_ifs with hℓ
  · set B := ratchetCostBudget q (qep + 1)
    have hBpos : 16777216 * (q + 1) ≤ B := ratchetCostBudget_pos q (qep + 1)
    have hbits : bits (B + (qep + 1)) ≤ 2 + bits B := by
      have hm1 := bits_mono (show B + (qep + 1) ≤ 2 * B by omega)
      have hm2 := bits_mul_le 2 B; rw [show bits 2 = 2 by decide] at hm2; exact hm1.trans hm2
    have hi := simDeliverForgeInitHaltedC_size_le (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam
    have hf := simDeliverForgeFinishHaltedC_size_le (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam
    have hs := dfStepHaltedC_size_le (ℓ := ℓ) (Pt := Pt) (C := C) (K := K)
      (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) idA idB qep q hℓ
    change (dfStepHaltedC ℓ C K idA idB Dh encPt encT decT lam qep q).size ≤
      2 ^ 21 + 3800 * bits (B + (qep + 1)) at hs
    have hred : 2 ^ 21 + 2000 + 10 + 3800 * 2 ≤ reductionSizeBudget := by decide
    dsimp only [CostedReduction.size]; omega
  · have hd := dummyBoolSessionRed_size_le
      (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (fig8SmIfaceDF ℓ Pt) .unit; omega

/-- Proves `GRedBounded` for `simDeliverForgeRedProgHalted` under `hqep : qep ≤ q + 10`. -/
theorem simDeliverForgeRedProgHalted_gRedBounded
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep q : ℕ) (hqep : qep ≤ q + 10) :
    GRedBounded (simDeliverForgeRedProgHalted ℓ C K idA idB Dh encPt encT decT lam qep q)
      (fun _ => 1) (fun _ => 0) q q (ratchetCostBudget q (qep + 1)) :=
  gRedBounded_of_bounds _ (fun _ => 1) (fun _ => 0) q q (ratchetCostBudget q (qep + 1))
    (simDeliverForgeRedProgHalted_totalCost_le C K idA idB Dh encPt encT decT lam qep q)
    (simDeliverForgeRedProgHalted_size_le C K idA idB Dh encPt encT decT lam qep q hqep)
    (simDeliverForgeRedProgHalted_totalQueries_le C K idA idB Dh encPt encT decT lam qep q)
    (atomicSessionOps_sizeHonest ℓ Pt C K Dh encPt encT decT lam)
    (atomicSamplers_sizeHonest ℓ Pt)
    (ReductionDsl.atomicSig_ioCapSound ℓ Pt)
    (ReductionDsl.atomicSessionOps_noTbl ℓ Pt C K Dh encPt encT decT lam)
    (ReductionDsl.fig8SmIfaceDF_session_ioHonest ℓ Pt C K Dh encPt encT decT lam)

end Bounds

end Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHaltedCost
