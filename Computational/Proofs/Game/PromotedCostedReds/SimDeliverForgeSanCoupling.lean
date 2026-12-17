/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeSanOracle -- proof-setup: allow-public-import
import Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeSanSem
public import Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeSanGame -- proof-setup: allow-public-import
import Computational.Proofs.HeadlineV1.HiddenSaltLazyFirstNEClamp2
public import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgePaperCKA -- proof-setup: allow-public-import
import Computational.Proofs.HeadlineV1.HiddenSaltLazyFirstNECouple3
import VCVio.EvalDist.Monad.Basic
public import Computational.Proofs.Game.PromotedCostedReds.SimFig8SanCoupling -- proof-setup: allow-public-import
public import Computational.Proofs.Game.PromotedCostedReds.SimFig8SanGame -- proof-setup: allow-public-import
public import Computational.Proofs.HeadlineV1.HiddenSaltLazyFirstNECell -- proof-setup: allow-public-import

/-!
# Sanitized-to-Unclamped Coupling for `SimDeliverForge`

Couples `simDeliverForgeClampSanQ` (and `simDeliverForgeProgOfStep.eval`) at `B = 2 ^ 32` to
`Refinement.simDeliverForge` inside `forgeGuessedAdvantageCellPaper` and
`forgeBucketAdvantagePaper`.-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeSanCoupling

open OracleSpec OracleComp
open _root_.ReductionDsl (Comp handlerImpl atomicSessionOps e2eSessionCodec
  GhostStT fig8SmIfaceDF smQT smRT isGameQuery)
open _root_.CryptoGames (Party SMScheme)
open _root_.CryptoGames.CBC (Plain)
open _root_.CryptoGames.CKA (DHFun)
open _root_.CryptoGames.Ratchet (RootKey)
open _root_.CryptoGames.Ratchet.LibsignalInst (LibsignalMsgPublicPart lFig8)
open _root_.CryptoGames.Ratchet.LibsignalSim (Fig8St Fig8C SimFig8St SimFig8C initSim
  SimCStateBounded deliverForgeSemHook semRecvHook semCorrHookDedup simDeliverForgeOracleDedup
  simDeliverForgeClamp makesAtMostQueries_iff_isGameQuery stateT_lift_run)
open _root_.CryptoGames.Ratchet.LibsignalSimC (LibsignalToModularSchemeSimState initSimC)
open _root_.CryptoGames.SM (GameState Config authLosingConditionsAvoided initState)
open _root_.CryptoGames.SM.Thm1 (Mirror)
open _root_.CryptoGames.SM.Construction.DeliverForge (sameHdrScheme challSimDF'Paper specDF
  AdversaryDF AdversaryCompDF simImplDF'Paper simOraclesDF'Paper simCoinsDF
  transmitQueryDF challQueryDF fullImplBaseDFPaper withWinEpDF bucketAuthCfg
  fullImplBaseDFPaperBucket forgeGameBucketPaper)
open _root_.CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey GhostState Params)
open _root_.CryptoVerification.LibsignalSpqrV1 (MlKem)
open _root_.CryptoVerification.E2E (Bytes idsOf paramsV1
  forgeGuessedAdvantageCellPaper_challSimDF'Paper_simDeliverForgeClamp_eq)
open _root_.CryptoVerification.LibsignalSession.HeadlineV1
  (cellShift fullImplBaseDFCellTPaper fullImplBaseDFCellTPaper_of_not_B1
   fullImplBaseDFShiftedPaper_zero_eq_fullImplBaseDFPaper
   forgeGuessedAdvantageCellPaperT_eq_runBaseDFCellTPaper)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8SanGame
  (KeptInv keptInv_unknown GameSanInv gameSanInv_init)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8SanCoupling
  (SanSnapExtra sanSnapExtra_init simulateQ_runner_eq_of_inv SanInv SanRunner
   sanInv_init semRecvHook_sanInv_gen semCorrHookDedup_sanInv_gen)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeSanOracle
  (dfFullT dfFullDec simDeliverForgeOracleSanQ simDeliverForgeClampSan simDeliverForgeClampSanQ
   simDeliverForgeProgOfStep simDeliverForgeProgOfStep_eval_sanQ)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeSanSem
  (sanSnapExtra_step_df run'_simulateQ_simDeliverForgeOracleDedup_eq_public)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeSanGame
  (implDF_liftM_probComp simulateQ_nested_eq_runDF DFRunnerSpec
   runBaseDFCellTPaper_challSimDF'Paper_simDeliverForgeClampSan_eq)

theorem idsOf_eq_paramsV1_id (C : Crypto) (K : MlKem) (idA idB : IdentityKey) :
    idsOf idA idB =
      fun R => if R == CryptoGames.Party.A then (paramsV1 C K idA idB).idA
               else (paramsV1 C K idA idB).idB := by
  funext R; cases R <;> rfl

theorem simDeliverForgeProgOfStep_eval_sanQ_snap {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (qep q : ℕ) (hℓ : ℓ < 10 ^ 6)
    (step : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (fig8SmIfaceDF ℓ Pt)
      [dfFullT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)]
      (.prod (smRT (ℓ := ℓ) (Pt := Pt) GhostStT) (dfFullT ℓ Pt)))
    (hstep : ∀ t (s_raw : (dfFullT ℓ Pt).denote),
      SimCStateBounded q (dfFullDec s_raw).1 → (dfFullDec s_raw).2.length ≤ q →
      SanSnapExtra C K (dfFullDec s_raw).1 →
      (Prod.map id (dfFullDec (ℓ := ℓ) (Pt := Pt)) <$>
        ((handlerImpl (C := e2eSessionCodec ℓ Pt) step (.inr t)).run s_raw)) =
      ((simDeliverForgeOracleSanQ (paramsV1 C K idA idB) Dh encPt encT decT lam qep q
        (.inr t)).run (dfFullDec s_raw)))
    (A : CryptoGames.SM.Adversary (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
    (hq : CryptoGames.SM.MakesAtMostQueries A q) :
    (simDeliverForgeProgOfStep C K Dh encPt encT decT lam step).eval (fun _ => A) () =
      simDeliverForgeClampSanQ (paramsV1 C K idA idB) ℓ Dh encPt encT decT lam qep q A :=
  simDeliverForgeProgOfStep_eval_sanQ C K idA idB Dh encPt encT decT lam qep q hℓ
    (SanSnapExtra C K) (sanSnapExtra_init C K idA idB)
    (sanSnapExtra_step_df C K idA idB Dh encPt encT decT lam qep
      (2 ^ 32) (50000 * q) (25001 * q + 25000) (25000 * q)) step hstep A hq

theorem forgeGuessedAdvantageCellPaper_challSimDF'Paper_simDeliverForgeClampSanQ_eq
    {PQ PQC Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType PQC] {ℓ : ℕ}
    (P : Params PQ PQC) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep q : ℕ) (tL : Option ℕ) (t : ℕ) (idOf : Party → IdentityKey)
    (hid : idOf = fun R => if R == CryptoGames.Party.A then P.idA else P.idB)
    (A : CryptoGames.SM.Adversary (GhostState PQ) (Plain ℓ) PQC Bytes)
    (hq : CryptoGames.SM.MakesAtMostQueries A q) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) :
    let fig := lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam
    CryptoGames.SM.Construction.DeliverForge.forgeGuessedAdvantageCellPaper fig (qep + 1)
        CryptoGames.SM.Construction.DeliverForge.sameHdrScheme tL t
        (CryptoGames.SM.Construction.DeliverForge.challSimDF'Paper (2 + 1) (qep + 1)
          (simDeliverForgeClampSanQ P ℓ Dh encPt encT decT lam qep q A)) =
      CryptoGames.SM.Construction.DeliverForge.forgeGuessedAdvantageCellPaper fig (qep + 1)
        CryptoGames.SM.Construction.DeliverForge.sameHdrScheme tL t
        (CryptoGames.SM.Construction.DeliverForge.challSimDF'Paper (2 + 1) (qep + 1)
          (CryptoGames.LibsignalSM.Proofs.Refinement.simDeliverForge
            P ℓ Dh encPt encT decT idOf lam qep A)) := by
  dsimp only [simDeliverForgeClampSanQ]
  rw [forgeGuessedAdvantageCellPaperT_eq_runBaseDFCellTPaper,
    runBaseDFCellTPaper_challSimDF'Paper_simDeliverForgeClampSan_eq
      P Dh encPt encT decT lam qep (2 ^ 32) (50000 * q) (25001 * q + 25000) (25000 * q)
      tL t idOf hid A q hq (by omega) le_rfl le_rfl,
    ← forgeGuessedAdvantageCellPaperT_eq_runBaseDFCellTPaper]
  exact forgeGuessedAdvantageCellPaper_challSimDF'Paper_simDeliverForgeClamp_eq
    P Dh encPt encT decT lam qep tL t idOf hid A q hq hq32

/-! ## Bucket advantage coupling -/

abbrev BucketState (Pt : Type) (ℓ : ℕ) :=
  Mirror (LibsignalMsgPublicPart × Plain ℓ) (SimFig8C Pt) ×
    (GameState (SimFig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (SimFig8C Pt) × Option ℕ)

private theorem mem_support_simulateQ_withWinEpDF {St Msg Coins C S α : Type}
    (ctEpoch : C → ℕ) (hasWin : S → Bool)
    (impl : QueryImpl (unifSpec + specDF St Msg Coins C) (StateT S ProbComp))
    (oa : AdversaryCompDF St Msg Coins C α) (s : S) (w : Option ℕ) {a : α} {s' : S}
    {w' : Option ℕ}
    (h : (a, (s', w')) ∈ support ((simulateQ (withWinEpDF ctEpoch hasWin impl) oa).run (s, w))) :
    (a, s') ∈ support ((simulateQ impl oa).run s) := by
  induction oa using OracleComp.inductionOn generalizing s w with
  | pure a₀ =>
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff,
      Prod.mk.injEq] at h ⊢
    exact ⟨h.1, h.2.1⟩
  | query_bind q u ih =>
    rw [simulateQ_query_bind, StateT.run_bind] at h ⊢
    dsimp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq, liftM, monadLift,
      MonadLift.monadLift, withWinEpDF] at h ⊢
    simp only [StateT.run_mk, bind_assoc, pure_bind, mem_support_bind_iff] at h ⊢
    obtain ⟨⟨r, s₁⟩, h1, h2⟩ := h; exact ⟨(r, s₁), h1, ih r s₁ _ h2⟩

theorem fullImplBaseDFPaper_eq_cellT_none_zero
    {Key St Msg Coins C : Type} [DecidableEq Msg] [DecidableEq C] [SampleableType Coins]
    (sm : SMScheme Key St Msg Coins C) (qep : ℕ) (sameHdr : C → C → Bool) (cfg : Config Msg) :
    fullImplBaseDFPaper sm (2 + 1) (qep + 1) sameHdr cfg =
      fullImplBaseDFCellTPaper sm (qep + 1) none 0 sameHdr cfg := by
  have h1 : ¬(2 ≤ 0 ∧ (none : Option ℕ) = some (0 - 2)) := by simp
  have hshift : cellShift none 0 = 0 := by unfold cellShift; simp
  rw [fullImplBaseDFCellTPaper_of_not_B1 sm (qep + 1) none 0 h1 sameHdr cfg, hshift,
    fullImplBaseDFShiftedPaper_zero_eq_fullImplBaseDFPaper]

structure DFBucketSanInv {PQ Pt : Type} {ℓ : ℕ} (q m : ℕ)
    (sC : LibsignalToModularSchemeSimState PQ Pt ℓ) (ms : BucketState Pt ℓ) : Prop where
  hgame : GameSanInv q m ms.2.1
  hkept : ∀ R : Party, KeptInv (25000 * (q - m)) (sC.kept R)
  hchains : ∀ R : Party, ∀ g ∈ sC.base.chains R, g.last ≤ 25001 * (q - m)
  hhonest : ∀ wc ∈ sC.base.honest, wc.2.2.1 ≤ q - m

theorem DFBucketSanInv.mono {PQ Pt : Type} {ℓ q m₁ m₂ : ℕ}
    {sC : LibsignalToModularSchemeSimState PQ Pt ℓ} {ms : BucketState Pt ℓ}
    (hle : m₁ ≤ m₂) (h : DFBucketSanInv q m₂ sC ms) : DFBucketSanInv q m₁ sC ms :=
  ⟨h.hgame.mono hle, fun R => (h.hkept R).mono (Nat.mul_le_mul_left 25000 (by omega)),
    fun R g hg => (h.hchains R g hg).trans (Nat.mul_le_mul_left 25001 (by omega)),
    fun wc hwc => (h.hhonest wc hwc).trans (by omega)⟩

theorem dfBucketSanInv_init {PQ PQC Pt : Type} [Zero Pt] {ℓ : ℕ}
    (P : Params PQ PQC) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (lam : Pt) (q : ℕ) (k : RootKey × BitVec 256)
    (pqrKey : BitVec 256) (b mirB : Bool) (w₀ : Option ℕ) :
    DFBucketSanInv (PQ := PQ) (Pt := Pt) (ℓ := ℓ) q q
      (initSimC (P.spqr.init .a2b pqrKey) (P.spqr.init .b2a pqrKey))
      ({ st := fun _ => (), b := mirB },
        (initState (lFig8 Dh encPt P.C P.codec ℓ encT
          (fun R => if R == Party.A then P.idA else P.idB) 25000 lam) k b, w₀)) where
  hgame := gameSanInv_init Dh encPt P.C P.codec encT
    (fun R => if R == Party.A then P.idA else P.idB) lam q k b
  hkept _ := by simp only [Nat.sub_self, Nat.mul_zero, initSimC]; exact keptInv_unknown 0
  hchains R g hg := by cases R <;> simp [initSimC, initSim] at hg ⊢; subst hg; rfl
  hhonest _ hwc := nomatch hwc

section BucketDefs

variable {PQ PQC Pt : Type} [DecidableEq Pt] [Zero Pt] {ℓ : ℕ}
  (P : Params PQ PQC) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (lam : Pt)
  (qep : ℕ) (tL : Option ℕ) (par : Bool)

@[expose] def bucketImplDF : QueryImpl
    (unifSpec + specDF (SimFig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (SimFig8C Pt))
    (StateT (BucketState Pt ℓ) ProbComp) := fun q s => do
  let fig := lFig8 Dh encPt P.C P.codec ℓ encT
    (fun R => if R == Party.A then P.idA else P.idB) 25000 lam
  let ((a, mir'), gsw') ←
    (simulateQ (fullImplBaseDFPaperBucket fig 1 (qep + 1) sameHdrScheme tL par)
      ((simImplDF'Paper (2 + 1) (qep + 1) q).run s.1)).run s.2
  return (a, (mir', gsw'))

theorem bucketImplDF_run
    (q : (unifSpec +
      specDF (SimFig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (SimFig8C Pt)).Domain)
    (mir : Mirror (LibsignalMsgPublicPart × Plain ℓ) (SimFig8C Pt))
    (gsw : GameState (SimFig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (SimFig8C Pt) × Option ℕ) :
    (bucketImplDF P Dh encPt encT lam qep tL par q).run (mir, gsw) =
      (do
        let fig := lFig8 Dh encPt P.C P.codec ℓ encT
          (fun R => if R == Party.A then P.idA else P.idB) 25000 lam
        let ((a, mir'), gsw') ←
          (simulateQ (fullImplBaseDFPaperBucket fig 1 (qep + 1) sameHdrScheme tL par)
            ((simImplDF'Paper (2 + 1) (qep + 1) q).run mir)).run gsw
        return (a, (mir', gsw'))) := rfl

@[expose] def runBucketDF {α : Type}
    (oa : AdversaryCompDF (SimFig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256)
      (SimFig8C Pt) α)
    (ms₀ : BucketState Pt ℓ) : ProbComp (α × BucketState Pt ℓ) :=
  (simulateQ (bucketImplDF P Dh encPt encT lam qep tL par) oa).run ms₀

theorem runBucketDF_bind {α β : Type}
    (x : AdversaryCompDF (SimFig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256)
      (SimFig8C Pt) α)
    (f : α → AdversaryCompDF (SimFig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256)
      (SimFig8C Pt) β)
    (s₀ : BucketState Pt ℓ) :
    runBucketDF P Dh encPt encT lam qep tL par (x >>= f) s₀ =
      (runBucketDF P Dh encPt encT lam qep tL par x s₀ >>= fun ⟨a, s'⟩ =>
        runBucketDF P Dh encPt encT lam qep tL par (f a) s') := by
  dsimp only [runBucketDF]; rw [simulateQ_bind, StateT.run_bind]

theorem bucketImplDF_inl (n : unifSpec.Domain) (s : BucketState Pt ℓ) :
    bucketImplDF P Dh encPt encT lam qep tL par (.inl n) s =
      (query (spec := unifSpec) n >>= fun r => pure (r, s)) := by
  rcases s with ⟨mir, gs, w⟩
  unfold bucketImplDF simImplDF'Paper simCoinsDF fullImplBaseDFPaperBucket withWinEpDF
    fullImplBaseDFPaper
  cases gs.win <;> simp

theorem bucketImplDF_liftM_probComp {α : Type} (p : ProbComp α) (s₀ : BucketState Pt ℓ) :
    (simulateQ (bucketImplDF P Dh encPt encT lam qep tL par)
      (liftM p : AdversaryCompDF
        (SimFig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (SimFig8C Pt) α)).run s₀ =
      (p >>= fun a => pure (a, s₀)) :=
  implDF_liftM_probComp _ (bucketImplDF_inl P Dh encPt encT lam qep tL par) p s₀

theorem bucketRunnerSpec :
    DFRunnerSpec (ℓ := ℓ) (St := BucketState Pt ℓ) P Dh encPt encT lam qep none 0
      (bucketAuthCfg 1 tL par) (bucketImplDF P Dh encPt encT lam qep tL par)
      Prod.fst (fun ms => ms.2.1) where
  inl_eq := bucketImplDF_inl P Dh encPt encT lam qep tL par
  inr_mem q₀ s r s' hmem := by
    rcases s with ⟨mir, gs, w⟩; rcases s' with ⟨mir', gs', w'⟩
    rw [bucketImplDF_run] at hmem
    simp only [simImplDF'Paper, QueryImpl.add_apply_inr, mem_support_bind_iff, support_pure,
      Set.mem_singleton_iff, Prod.mk.injEq] at hmem
    obtain ⟨⟨⟨r', mir₁⟩, gs₁, w₁⟩, hmem, rfl, rfl, rfl, rfl⟩ := hmem
    have hbase := mem_support_simulateQ_withWinEpDF _ _ _ _ gs w hmem
    rwa [fullImplBaseDFPaper_eq_cellT_none_zero] at hbase

theorem forgeGameBucketPaper_challSimDF'Paper_eq_runBucketDF
    (oa : AdversaryDF (SimFig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (SimFig8C Pt)) :
    let fig := lFig8 Dh encPt P.C P.codec ℓ encT
      (fun R => if R == Party.A then P.idA else P.idB) 25000 lam
    forgeGameBucketPaper fig 1 (qep + 1) sameHdrScheme tL par (challSimDF'Paper (2 + 1) (qep + 1) oa) =
    (do
      let k ← ($ᵗ (RootKey × BitVec 256) : ProbComp (RootKey × BitVec 256))
      let b ← ($ᵗ Bool : ProbComp Bool)
      let (_, _, (gs', winEp')) ← runBucketDF P Dh encPt encT lam qep tL par oa
        ({ st := fun _ => (), b := b }, (initState fig k false, none))
      return match winEp' with
        | none => false
        | some tWin => gs'.win && authLosingConditionsAvoided (2 + 1) tL tWin gs') := by
  dsimp only [forgeGameBucketPaper, challSimDF'Paper]; refine bind_congr fun k => ?_
  rw [simulateQ_bind]
  change ((StateT.lift ($ᵗ Bool : ProbComp Bool) >>= fun b =>
    simulateQ _ ((simulateQ (simImplDF'Paper (2 + 1) (qep + 1)) oa).run'
      { st := fun _ => (), b := b })).run _ >>= _) = _
  simp only [StateT.run_bind, stateT_lift_run, StateT.run'_eq, map_eq_bind_pure_comp,
    Function.comp_def, simulateQ_bind, simulateQ_pure, StateT.run_pure, bind_assoc, pure_bind]
  refine bind_congr fun b => ?_
  have hfl : ∀ x : Bool, (!x && x) = false := by intro x; cases x <;> rfl
  simp only [fullImplBaseDFPaperBucket, hfl, Bool.false_eq_true, ↓reduceIte]
  change ((simulateQ (fullImplBaseDFPaperBucket _ 1 (qep + 1) sameHdrScheme tL par)
    ((simulateQ (simImplDF'Paper (2 + 1) (qep + 1)) oa).run { st := fun _ => (), b := b })).run
      (initState _ k false, none) >>= _) = _
  rw [simulateQ_nested_eq_runDF qep]
  simp only [runBucketDF, bind_assoc, pure_bind]
  exact bind_congr fun ⟨_, _, _, _⟩ => rfl

end BucketDefs

section BucketHookInv

variable {PQ PQC Pt : Type} [DecidableEq Pt] [Zero Pt] {ℓ q m qep : ℕ}
  {tL : Option ℕ} {par : Bool}
  (P : Params PQ PQC) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (lam : Pt)

theorem runBucketDF_transmitQueryDF_inv (Q : Party) (msg : LibsignalMsgPublicPart × Plain ℓ)
    (rc : Option (BitVec 256)) (ms ms' : BucketState Pt ℓ) (res : Option (Fig8C Pt))
    (hInv : GameSanInv q (m + 1) ms.2.1)
    (hy : (res, ms') ∈ support (runBucketDF P Dh encPt encT lam qep tL par
      (transmitQueryDF Q msg rc) ms)) :
    GameSanInv q m ms'.2.1 ∧ ∀ c, res = some c → c.2.1 ≤ q - m :=
  (bucketRunnerSpec P Dh encPt encT lam qep tL par).transmitQueryDF_sanInv Q msg rc ms ms' res hInv hy

theorem runBucketDF_challQueryDF_inv (Q : Party) (m₀ m₁ : LibsignalMsgPublicPart × Plain ℓ)
    (rc : Option (BitVec 256)) (ms ms' : BucketState Pt ℓ) (res : Option (Fig8C Pt))
    (hInv : GameSanInv q (m + 1) ms.2.1)
    (hy : (res, ms') ∈ support (runBucketDF P Dh encPt encT lam qep tL par
      (challQueryDF Q m₀ m₁ rc) ms)) :
    GameSanInv q m ms'.2.1 ∧ ∀ c, res = some c → c.2.1 ≤ q - m :=
  (bucketRunnerSpec P Dh encPt encT lam qep tL par).challQueryDF_sanInv Q m₀ m₁ rc ms ms' res hInv hy

theorem runBucketDF_onCr_inv [SampleableType PQC] (Q : Party) (ex ex' : List (Fig8C Pt))
    (ms ms' : BucketState Pt ℓ) (res : Option (Fig8St Pt)) (hInv : GameSanInv q (m + 1) ms.2.1)
    (hy : ((res, ex'), ms') ∈ support (runBucketDF P Dh encPt encT lam qep tL par
      ((deliverForgeSemHook (PQC := PQC) (Pt := Pt) (ℓ := ℓ)).onCr Q ex) ms)) :
    GameSanInv q m ms'.2.1 ∧ ∀ fig8st, res = some fig8st → fig8st = ms.2.1.st Q :=
  (bucketRunnerSpec P Dh encPt encT lam qep tL par).onCr_sanInv Q ex ex' ms ms' res hInv hy

theorem semRecvHook_bucket_dfSanInv [SampleableType PQC] (decT : PublicKey → Option Pt) (B : ℕ)
    (sC : LibsignalToModularSchemeSimState PQ Pt ℓ) (ex : List (Fig8C Pt)) (ms : BucketState Pt ℓ)
    (Q : Party) (w : Bytes) (isDel : Bool) (hInv : DFBucketSanInv q (m + 1) sC ms) :
    ∀ x ∈ support (runBucketDF P Dh encPt encT lam qep tL par
        (semRecvHook P Dh encPt encT decT lam
          (deliverForgeSemHook (PQC := PQC) (Pt := Pt) (ℓ := ℓ)) qep B sC ex Q w isDel) ms),
      DFBucketSanInv q m x.1.2.1 x.2 := fun x hx =>
  have h := semRecvHook_sanInv_gen
    ((bucketRunnerSpec P Dh encPt encT lam qep tL par).toSanRunner (q := q))
    P Dh encPt encT decT lam sC ex ms Q w isDel ⟨hInv.1, hInv.2, hInv.3, hInv.4⟩ x hx
  ⟨h.1, h.2, h.3, h.4⟩

theorem semCorrHookDedup_bucket_dfSanInv [SampleableType PQC]
    (sC : LibsignalToModularSchemeSimState PQ Pt ℓ) (ex : List (Fig8C Pt)) (ms : BucketState Pt ℓ)
    (Q : Party) (hInv : DFBucketSanInv q (m + 1) sC ms) :
    ∀ x ∈ support (runBucketDF P Dh encPt encT lam qep tL par
        (semCorrHookDedup P Dh encT
          (deliverForgeSemHook (PQC := PQC) (Pt := Pt) (ℓ := ℓ)) sC ex Q) ms),
      DFBucketSanInv q m x.1.2.1 x.2 := fun x hx =>
  have h := semCorrHookDedup_sanInv_gen
    ((bucketRunnerSpec P Dh encPt encT lam qep tL par).toSanRunner (q := q))
    P Dh encT sC ex ms Q ⟨hInv.1, hInv.2, hInv.3, hInv.4⟩ x hx
  ⟨h.1, h.2, h.3, h.4⟩

theorem simulateQ_runBucketDF_eq_of_inv {St : Type}
    (O₁ O₂ : QueryImpl (unifSpec + CryptoGames.SM.spec (GhostState PQ) (Plain ℓ) PQC Bytes)
      (StateT St (AdversaryCompDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ)
        (BitVec 256) (Fig8C Pt))))
    (proj : St → LibsignalToModularSchemeSimState PQ Pt ℓ)
    (hinl₁ : ∀ n, O₁ (.inl n) = StateT.lift (query (spec := unifSpec +
      specDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt)) (.inl n)))
    (hinl₂ : ∀ n, O₂ (.inl n) = StateT.lift (query (spec := unifSpec +
      specDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt)) (.inl n)))
    (hstepEq : ∀ m' t st ms, DFBucketSanInv q (m' + 1) (proj st) ms →
      runBucketDF P Dh encPt encT lam qep tL par ((O₁ (.inr t)).run st) ms =
        runBucketDF P Dh encPt encT lam qep tL par ((O₂ (.inr t)).run st) ms)
    (hstepInv : ∀ m' t st ms, DFBucketSanInv q (m' + 1) (proj st) ms →
      ∀ x ∈ support (runBucketDF P Dh encPt encT lam qep tL par ((O₂ (.inr t)).run st) ms),
        DFBucketSanInv q m' (proj x.1.2) x.2)
    {α : Type}
    (oa : OracleComp (unifSpec + CryptoGames.SM.spec (GhostState PQ) (Plain ℓ) PQC Bytes) α)
    (m : ℕ) (hq : oa.IsQueryBoundP
      (isGameQuery (G := CryptoGames.SM.spec (GhostState PQ) (Plain ℓ) PQC Bytes)) m)
    (st : St) (ms : BucketState Pt ℓ) (hInv : DFBucketSanInv q m (proj st) ms) :
    runBucketDF P Dh encPt encT lam qep tL par ((simulateQ O₁ oa).run st) ms =
      runBucketDF P Dh encPt encT lam qep tL par ((simulateQ O₂ oa).run st) ms :=
  have hb := bucketRunnerSpec P Dh encPt encT lam qep tL par
  simulateQ_runner_eq_of_inv (bucketImplDF P Dh encPt encT lam qep tL par) O₁ O₂
    (hb.inl_lift O₁ hinl₁) (hb.inl_lift O₂ hinl₂)
    (fun m st ms => DFBucketSanInv q m (proj st) ms) hstepEq hstepInv oa m hq st ms hInv

end BucketHookInv

theorem forgeGameBucketPaper_challSimDF'Paper_simDeliverForgeClampSan_eq
    {PQ PQC Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType PQC] {ℓ : ℕ}
    (P : Params PQ PQC) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep B T Kc Bsk : ℕ) (tL : Option ℕ) (par : Bool)
    (idOf : Party → IdentityKey) (hid : idOf = fun R => if R == Party.A then P.idA else P.idB)
    (A : CryptoGames.SM.Adversary (GhostState PQ) (Plain ℓ) PQC Bytes)
    (q : ℕ) (hq : CryptoGames.SM.MakesAtMostQueries A q)
    (hT : 25000 * q ≤ T) (hKc : 25001 * q + 25000 ≤ Kc) (hBsk : 25000 * q ≤ Bsk) :
    let fig := lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam
    forgeGameBucketPaper fig 1 (qep + 1) sameHdrScheme tL par
        (challSimDF'Paper (2 + 1) (qep + 1)
          (simDeliverForgeClampSan P ℓ Dh encPt encT decT lam qep B T Kc Bsk A)) =
      forgeGameBucketPaper fig 1 (qep + 1) sameHdrScheme tL par
        (challSimDF'Paper (2 + 1) (qep + 1)
          (simDeliverForgeClamp P Dh encPt encT decT lam qep B A)) := by
  subst hid; dsimp only
  have hClamp : simDeliverForgeClamp P Dh encPt encT decT lam qep B A =
      ((liftM ($ᵗ (BitVec 256) : ProbComp (BitVec 256)) :
        AdversaryCompDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt)
          (BitVec 256)) >>= fun pqrKey =>
        (simulateQ (simDeliverForgeOracleDedup P Dh encPt encT decT lam qep B) A).run'
          (initSimC (P.spqr.init .a2b pqrKey) (P.spqr.init .b2a pqrKey), [])) :=
    bind_congr fun pqrKey =>
      (run'_simulateQ_simDeliverForgeOracleDedup_eq_public P Dh encPt encT decT lam qep B A _).symm
  rw [hClamp, forgeGameBucketPaper_challSimDF'Paper_eq_runBucketDF,
    forgeGameBucketPaper_challSimDF'Paper_eq_runBucketDF]
  refine bind_congr fun k => bind_congr fun b => ?_
  unfold simDeliverForgeClampSan
  simp only [runBucketDF, simulateQ_bind, StateT.run_bind, bucketImplDF_liftM_probComp,
    StateT.run'_eq, map_eq_bind_pure_comp, Function.comp_def, simulateQ_pure, StateT.run_pure,
    bind_assoc, pure_bind]
  refine bind_congr fun pqrKey => ?_
  rw [(bucketRunnerSpec P Dh encPt encT lam qep tL par).simulateQ_simDeliverForgeOracleSan_eq
    decT B T Kc Bsk A q ((makesAtMostQueries_iff_isGameQuery A q).mp hq)
    (initSimC (P.spqr.init .a2b pqrKey) (P.spqr.init .b2a pqrKey)) []
    ({ st := fun _ => (), b := b }, (initState _ k false, none))
    hT hKc hBsk (sanInv_init P Dh encPt encT lam q k pqrKey false)]

end Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeSanCoupling
