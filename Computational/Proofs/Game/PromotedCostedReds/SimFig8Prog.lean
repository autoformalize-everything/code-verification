/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Game.PromotedCostedReds.SimFig8Step -- proof-setup: allow-public-import
public import Computational.Proofs.HeadlineV1.SendShortC -- proof-setup: allow-public-import
import Computational.Proofs.Game.PromotedCostedReds.SimFig8QepCap
import Computational.Proofs.Game.PromotedCostedReds.SimFig8SanSem
import Computational.Proofs.SessionCostedBase

/-!
# Top-Level `simFig8` Costed Reduction Program

Assembles `simFig8RedProg` from `SimFig8Step.simFig8RawStepSpec` and proves its `GRedBounded`,
description-bit, and `GuardedSMShort` query invariants.
-/

set_option autoImplicit false

namespace Computational.Proofs.Game.PromotedCostedReds.SimFig8Prog

open OracleSpec OracleComp
open _root_.CryptoGames (Party)
open _root_.CryptoGames.CBC (Plain)
open _root_.CryptoGames.CKA (DHFun)
open _root_.CryptoGames.SM (noBobSendInEpoch0)
open _root_.CryptoGames.Ratchet.LibsignalInst
  (LibsignalMsgPublicPart LibsignalCiphertextWithSalt32 lFig8)
open _root_.CryptoGames.Ratchet.LibsignalSim
  (Fig8St Fig8C Fig8Comp semDrawSendCoins semSendHook mkPub)
open _root_.CryptoGames.Ratchet.LibsignalSimC (LibsignalToModularSchemeSimState initSimC)
open _root_.CryptoGames.LibsignalSession (Params Crypto IdentityKey PublicKey GhostState)
open _root_.CryptoGames.LibsignalSM.Refine (libsignalToModularSchemeSim)
open _root_.CryptoGames.LibsignalSM.Proofs.Refinement (simCNoneWinEvent)
open _root_.CryptoGames.LibsignalSM.Proofs.SessionShort (SendMsgsOk GuardedSMShort)
open _root_.CryptoGames.LibsignalSM.Proofs.SessionShort.SimAndSM
  (badSendMsg smRespShort smRecvLong SimShortInv simShortInv_initSim simShortInv_record
   hQu_smRecvLong epMgmt_trans_eq)
open _root_.CryptoGames.GuardedSafe (GuardedSafePost)
open _root_.CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open _root_.CryptoVerification.LibsignalSpqrV1 (MlKem)
open _root_.CryptoVerification.LibsignalSession (ratchetCostBudget ratchetCostBudget_pos GRedBounded)
open _root_.CryptoVerification.LibsignalSession.HeadlineV1
  (AtomicLengthsOk atomicLengthsOk_paramsIdsWithSpqr_v1 QAtomicShort hQu_QAtomicShort
   atomicShortPubB_mkPub)
open _root_.CryptoVerification.E2E (Bytes idsOf paramsV1)
open Computational.Proofs.ReductionDsl.Fig8Atomic (atomicShortPubB)
open Computational.Proofs.Game.PromotedCostedReds.SanOracleCore (semHandleHookDedupS)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8SanOracle
  (simFig8OracleSan simFig8ClampSan simFig8ProgOfStep_eval_san)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8SanSem
  (simFig8ClampSan_queries simFig8ClampSan_zero_of_send
   simFig8ClampSan_equalPub simFig8ClampSan_sendShort
   Fig8SafePost semRecvHookS_safePost semCorrHookTGB_safePost)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8SanCoupling
  (SanSnapExtra sanSnapExtra_init sanSnapExtra_step sm_run_simFig8ClampSan_eq)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8LoopAndCost
  (fig8IdSemHook lengthsOk_paramsIdsWithSpqr_v1 SimFig8RedProg SimFig8EvalOk
   simFig8ProgOfStep simFig8ProgOfStep_gRedBounded_of_clamp_linear)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8Step (simFig8RawStepSpec)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8QepCap
  (libsignalToModularSchemeSim_queries sm_run_lFig8_qep_eq
   sm_run_libsignalToModularSchemeSim_qep_eq)

/-- Clamped epoch cap `min qep (q + 4)` keeping AST literal sizes bounded by `ratchetCostBudget`
while preserving `q`-query game semantics. -/
public abbrev simFig8QepClamp (qep q : ℕ) : ℕ := min qep (q + 4)

section PrivateHelpers

private theorem paramsV1_idsOf_eq (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (R : Party) :
    (if R == Party.A then (paramsV1 C K idA idB).idA else (paramsV1 C K idA idB).idB) =
      idsOf idA idB R := by
  cases R <;> rfl

private theorem sm_run_simFig8ClampSan_qepClamp_eq
    {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ℓ : ℕ}
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep q : ℕ)
    (cfg : CryptoGames.SM.Config (LibsignalMsgPublicPart × Plain ℓ)) (b : Bool)
    (A : CryptoGames.SM.Adversary (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
    (hq : CryptoGames.SM.MakesAtMostQueries A q) :
    let P := paramsV1 C K idA idB
    let fig := lFig8 Dh encPt C protoSignalCodec ℓ encT (idsOf idA idB) 25000 lam
    CryptoGames.SM.run fig 3 (qep + 1) cfg b
      (simFig8ClampSan P ℓ Dh encPt encT decT lam (simFig8QepClamp qep q)
        (2 ^ 32 + q + 2) (50000 * q) (25001 * q + 25000) (25000 * q) A) =
    CryptoGames.SM.run fig 3 (qep + 1) cfg b
      (libsignalToModularSchemeSim P ℓ Dh encPt encT decT (idsOf idA idB) lam qep A) := by
  intro P fig
  by_cases hle : qep ≤ q + 4
  · dsimp only [simFig8QepClamp]; rw [Nat.min_eq_left hle]
    exact sm_run_simFig8ClampSan_eq P Dh encPt encT decT (idsOf idA idB)
      (paramsV1_idsOf_eq C K idA idB) lam qep
      (2 ^ 32 + q + 2) (50000 * q) (25001 * q + 25000) (25000 * q)
      cfg b hq (by omega) (by omega) le_rfl le_rfl le_rfl
  · let qep₀ := simFig8QepClamp qep q
    have hmin : qep₀ = q + 4 := Nat.min_eq_right (by omega)
    have h1 := sm_run_lFig8_qep_eq C protoSignalCodec Dh encPt encT (idsOf idA idB) lam
      q (qep + 1) (qep₀ + 1) (by omega) (by omega) cfg b _
      (simFig8ClampSan_queries P Dh encPt encT decT lam qep₀
        (2 ^ 32 + q + 2) (50000 * q) (25001 * q + 25000) (25000 * q) hq)
    have h2 := sm_run_simFig8ClampSan_eq P Dh encPt encT decT (idsOf idA idB)
      (paramsV1_idsOf_eq C K idA idB) lam qep₀
      (2 ^ 32 + q + 2) (50000 * q) (25001 * q + 25000) (25000 * q)
      cfg b hq (by omega) (by omega) le_rfl le_rfl le_rfl
    have h3 := sm_run_libsignalToModularSchemeSim_qep_eq P Dh encPt encT decT (idsOf idA idB) lam
      q (qep₀ + 1) qep₀ qep (by omega) (by omega) (by omega) cfg b A hq
    have h4 := sm_run_lFig8_qep_eq C protoSignalCodec Dh encPt encT (idsOf idA idB) lam
      q (qep₀ + 1) (qep + 1) (by omega) (by omega) cfg b _
      (libsignalToModularSchemeSim_queries P Dh encPt encT decT (idsOf idA idB) lam qep q A hq)
    exact h1.trans (h2.trans (h3.trans h4))

private theorem semSendHook_safePost {PQ PQC Pt : Type} [Inhabited PQ] [DecidableEq Pt] [Zero Pt]
    [SampleableType PQC] {ℓ : ℕ} (P : Params PQ PQC) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (lam : Pt) (qep : ℕ)
    (sC : LibsignalToModularSchemeSimState PQ Pt ℓ) (hs : SimShortInv sC.base)
    (Q : Party) (m₀ : Plain ℓ) (chal : Option (Plain ℓ)) (r : Option PQC) :
    Fig8SafePost PQ Pt ℓ
      (semSendHook P Dh encPt encT lam
        (fig8IdSemHook (PQC := PQC) (Pt := Pt) (ℓ := ℓ) none) qep sC () Q m₀ chal r) := by
  unfold semSendHook
  by_cases hc1 : (sC.base.stopped || sC.base.mir.win || !(noBobSendInEpoch0 sC.base.mir Q)) = true
  · simp only [hc1, ↓reduceIte]; exact GuardedSafePost.pure hs
  · simp only [hc1, Bool.false_eq_true, ↓reduceIte]
    rcases hep : sC.base.mir.epMgmt 3 qep Q r.isSome with _ | s₁
    · exact GuardedSafePost.pure hs
    · have htr₁ : s₁.trans = sC.base.mir.trans := epMgmt_trans_eq hep
      dsimp only []
      by_cases hc2 : (chal.isSome && !(s₁.safeCh 3 Q)) = true
      · simp only [hc2, ↓reduceIte]; exact GuardedSafePost.pure hs
      · simp only [hc2, Bool.false_eq_true, ↓reduceIte]
        have hdraw : GuardedSafePost
            (smRespShort (St := Fig8St Pt) (Msg := LibsignalMsgPublicPart × Plain ℓ)
              (Coins := BitVec 256) (T := Pt))
            (smRecvLong (St := Fig8St Pt) (Msg := LibsignalMsgPublicPart × Plain ℓ)
              (Coins := BitVec 256) (T := Pt))
            (fun _ => True)
            (semDrawSendCoins (fig8IdSemHook (PQC := PQC) (Pt := Pt) (ℓ := ℓ) none) r) := by
          cases r with
          | none =>
            exact (GuardedSafePost.liftComp_unif hQu_smRecvLong ($ᵗ PQC)).bind fun _ _ =>
              GuardedSafePost.pure trivial
          | some _ =>
            exact (GuardedSafePost.liftComp_unif hQu_smRecvLong ($ᵗ (BitVec 256))).bind fun _ _ =>
              GuardedSafePost.pure trivial
        refine hdraw.bind fun ⟨rq, rc⟩ _ => ?_
        dsimp only [fig8IdSemHook]; rw [pure_bind]
        set pn : BitVec 32 := if s₁.epoch Q ≠ sC.base.mir.epoch Q
          then BitVec.ofNat 32 (sC.base.mir.idx Q - 1) else sC.base.pn Q
        rcases mkPub (P := P) sC.base Q rq pn with _ | ⟨pq', pub⟩
        · exact GuardedSafePost.pure hs
        · dsimp only []
          cases chal <;>
            (dsimp only [CryptoGames.SM.transmitQuery, CryptoGames.SM.challQuery]; rw [bind_assoc]
             refine GuardedSafePost.query_bind not_false fun res hres => ?_
             rw [pure_bind]
             rcases res with _ | c
             · exact GuardedSafePost.pure hs
             · exact GuardedSafePost.pure
                 (simShortInv_record hs htr₁ Q m₀ _ pq' pn c (hres c rfl)))

end PrivateHelpers

public section

section CoreProg

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (ℓ : ℕ) (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
  (lam : Pt) (qep q : ℕ)

abbrev simFig8RedProg : SimFig8RedProg Pt ℓ C K Dh encPt encT decT lam :=
  simFig8ProgOfStep C K Dh encPt encT decT lam
    (simFig8RawStepSpec (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam
      (simFig8QepClamp qep q) q).step

theorem simFig8RedProg_gRedBounded :
    GRedBounded (simFig8RedProg ℓ C K idA idB Dh encPt encT decT lam qep q)
      (fun _ => 1) (fun _ => 0) q q (ratchetCostBudget q (qep + 1)) := by
  let qep₀ := simFig8QepClamp qep q
  let S := simFig8RawStepSpec (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep₀ q
  have hle : qep₀ ≤ q + 4 := Nat.min_le_right qep (q + 4)
  have hpos := ratchetCostBudget_pos q (qep + 1)
  exact simFig8ProgOfStep_gRedBounded_of_clamp_linear C K Dh encPt encT decT lam qep₀ qep q
    (Nat.min_le_left qep (q + 4)) (by omega) S.step S.hstep_q S.hstep_c S.hstep_d

end CoreProg

theorem simFig8RedProg_eval_san {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ℓ : ℕ} (hℓ : ℓ < 10 ^ 6) (C : Crypto) (K : MlKem) (idA idB : IdentityKey)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep q : ℕ)
    (A : CryptoGames.SM.Adversary (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
    (hq : CryptoGames.SM.MakesAtMostQueries A q) :
    (simFig8RedProg ℓ C K idA idB Dh encPt encT decT lam qep q).eval (fun _ => A) () =
      simFig8ClampSan (paramsV1 C K idA idB) ℓ Dh encPt encT decT lam (simFig8QepClamp qep q)
        (2 ^ 32 + q + 2) (50000 * q) (25001 * q + 25000) (25000 * q) A := by
  let qep₀ := simFig8QepClamp qep q
  let S := simFig8RawStepSpec (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep₀ q
  exact simFig8ProgOfStep_eval_san C K idA idB Dh encPt encT decT lam
    q qep₀ (2 ^ 32 + q + 2) (50000 * q) (25001 * q + 25000) (25000 * q) hℓ
    (SanSnapExtra C K) (sanSnapExtra_init C K idA idB)
    (sanSnapExtra_step C K idA idB Dh encPt encT decT lam qep₀
      (2 ^ 32 + q + 2) (50000 * q) (25001 * q + 25000) (25000 * q))
    S.step (S.hstep hℓ) A q hq le_rfl

theorem simFig8RedProg_evalOk {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (ℓ : ℕ) (C : Crypto) (K : MlKem) (idA idB : IdentityKey)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep q : ℕ) :
    SimFig8EvalOk Pt ℓ C K idA idB Dh encPt encT decT lam qep q
      (simFig8RedProg ℓ C K idA idB Dh encPt encT decT lam qep q) where
  queries hℓ A hq := by
    rw [simFig8RedProg_eval_san hℓ C K idA idB Dh encPt encT decT lam qep q A hq]
    exact simFig8ClampSan_queries (paramsV1 C K idA idB) Dh encPt encT decT lam
      (simFig8QepClamp qep q) (2 ^ 32 + q + 2) (50000 * q) (25001 * q + 25000) (25000 * q) hq
  equalPub hℓ A hq := by
    rw [simFig8RedProg_eval_san hℓ C K idA idB Dh encPt encT decT lam qep q A hq]
    exact simFig8ClampSan_equalPub (paramsV1 C K idA idB) Dh encPt encT decT lam
      (simFig8QepClamp qep q) (2 ^ 32 + q + 2) (50000 * q) (25001 * q + 25000) (25000 * q) A
  sendShort hℓ A hq := by
    rw [simFig8RedProg_eval_san hℓ C K idA idB Dh encPt encT decT lam qep q A hq]
    exact simFig8ClampSan_sendShort (paramsV1 C K idA idB)
      (lengthsOk_paramsIdsWithSpqr_v1 C K idA idB (by omega))
      Dh encPt encT decT lam (simFig8QepClamp qep q)
      (2 ^ 32 + q + 2) (50000 * q) (25001 * q + 25000) (25000 * q) A
  sm_game_eq hℓ cfg A hq := by
    rw [simFig8RedProg_eval_san hℓ C K idA idB Dh encPt encT decT lam qep q A hq]
    exact congrArg (_ >>= ·) (funext fun b => by
      dsimp only
      rw [sm_run_simFig8ClampSan_qepClamp_eq C K idA idB Dh encPt encT decT lam qep q cfg b A hq])
  simCNoneWinEvent_eq hℓ A hq := by
    rw [simFig8RedProg_eval_san hℓ C K idA idB Dh encPt encT decT lam qep q A hq]
    exact congrArg (_ >>= ·) (funext fun b => by
      dsimp only
      rw [sm_run_simFig8ClampSan_qepClamp_eq C K idA idB Dh encPt encT decT lam qep q
        CryptoGames.SM.Config.h1 b A hq]; rfl)

section EvalProjections

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ℓ : ℕ}
  (hℓ : ℓ < 10 ^ 6) (C : Crypto) (K : MlKem) (idA idB : IdentityKey)
  (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
  (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
  (lam : Pt) (qep q : ℕ)

include hℓ in
theorem simFig8RedProg_queries
    (A : CryptoGames.SM.Adversary (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
    (hq : CryptoGames.SM.MakesAtMostQueries A q) :
    CryptoGames.SM.MakesAtMostQueries
      ((simFig8RedProg ℓ C K idA idB Dh encPt encT decT lam qep q).eval (fun _ => A) ()) q :=
  (simFig8RedProg_evalOk ℓ C K idA idB Dh encPt encT decT lam qep q).queries hℓ A hq

include hℓ in
theorem simFig8RedProg_equalPub
    (A : CryptoGames.SM.Adversary (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
    (hq : CryptoGames.SM.MakesAtMostQueries A q) :
    CryptoGames.SM.EqualPubChalls (fun m : LibsignalMsgPublicPart × Plain ℓ => m.1)
      ((simFig8RedProg ℓ C K idA idB Dh encPt encT decT lam qep q).eval (fun _ => A) ()) :=
  (simFig8RedProg_evalOk ℓ C K idA idB Dh encPt encT decT lam qep q).equalPub hℓ A hq

include hℓ in
theorem simFig8RedProg_sm_game_eq (cfg : CryptoGames.SM.Config _)
    (A : CryptoGames.SM.Adversary (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
    (hq : CryptoGames.SM.MakesAtMostQueries A q) :
    CryptoGames.SM.game (lFig8 Dh encPt C protoSignalCodec ℓ encT (idsOf idA idB) 25000 lam)
        3 (qep + 1) cfg
        ((simFig8RedProg ℓ C K idA idB Dh encPt encT decT lam qep q).eval (fun _ => A) ()) =
      CryptoGames.SM.game (lFig8 Dh encPt C protoSignalCodec ℓ encT (idsOf idA idB) 25000 lam)
        3 (qep + 1) cfg
        (libsignalToModularSchemeSim (paramsV1 C K idA idB) ℓ
          Dh encPt encT decT (idsOf idA idB) lam qep A) :=
  (simFig8RedProg_evalOk ℓ C K idA idB Dh encPt encT decT lam qep q).sm_game_eq hℓ cfg A hq

include hℓ in
theorem simFig8RedProg_simCNoneWinEvent_eq
    (A : CryptoGames.SM.Adversary (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
    (hq : CryptoGames.SM.MakesAtMostQueries A q) :
    simCNoneWinEvent (paramsV1 C K idA idB) ℓ
        Dh encPt encT decT (idsOf idA idB) lam qep A =
      (do
        let b ← $ᵗ Bool
        let (_, s) ← CryptoGames.SM.run
          (lFig8 Dh encPt C protoSignalCodec ℓ encT (idsOf idA idB) 25000 lam)
          3 (qep + 1) CryptoGames.SM.Config.h1 b
          ((simFig8RedProg ℓ C K idA idB Dh encPt encT decT lam qep q).eval (fun _ => A) ())
        return s.win) :=
  (simFig8RedProg_evalOk ℓ C K idA idB Dh encPt encT decT lam qep q).simCNoneWinEvent_eq hℓ A hq

include hℓ in
theorem simFig8RedProg_sendAtomicShort
    (A : CryptoGames.SM.Adversary (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
    (hq : CryptoGames.SM.MakesAtMostQueries A q) :
    SendMsgsOk (fun m : LibsignalMsgPublicPart × Plain ℓ => atomicShortPubB m.1)
      ((simFig8RedProg ℓ C K idA idB Dh encPt encT decT lam qep q).eval (fun _ => A) ()) := by
  rw [simFig8RedProg_eval_san hℓ C K idA idB Dh encPt encT decT lam qep q A hq]
  exact simFig8ClampSan_zero_of_send (paramsV1 C K idA idB) Dh encPt encT decT lam
    (simFig8QepClamp qep q) (2 ^ 32 + q + 2) (50000 * q) (25001 * q + 25000) (25000 * q)
    (p := QAtomicShort Pt ℓ) hQu_QAtomicShort
    (fun _ _ h => nomatch h) (fun _ _ h => nomatch h) (fun _ h => nomatch h)
    (fun sC Q _ chal _ _ ⟨rq, pn, _, hmk⟩ h => by
      have hpub := atomicShortPubB_mkPub
        (atomicLengthsOk_paramsIdsWithSpqr_v1 C K idA idB ℓ hℓ) sC.base Q rq pn hmk
      cases chal <;> simp [QAtomicShort, badSendMsg, hpub] at h) A

end EvalProjections

theorem simFig8ClampSan_sendAtomicShort {PQ PQC Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType PQC] {ℓ : ℕ} (P : Params PQ PQC) (hL : AtomicLengthsOk P ℓ)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep B T Kc Bsk : ℕ)
    (A : CryptoGames.SM.Adversary (GhostState PQ) (Plain ℓ) PQC Bytes) :
    SendMsgsOk (fun m : LibsignalMsgPublicPart × Plain ℓ => atomicShortPubB m.1)
      (simFig8ClampSan P ℓ Dh encPt encT decT lam qep B T Kc Bsk A) :=
  simFig8ClampSan_zero_of_send P Dh encPt encT decT lam qep B T Kc Bsk
    (p := QAtomicShort Pt ℓ) hQu_QAtomicShort
    (fun _ _ h => nomatch h) (fun _ _ h => nomatch h) (fun _ h => nomatch h)
    (fun sC Q _ chal _ _ ⟨rq, pn, _, hmk⟩ h => by
      have hpub := atomicShortPubB_mkPub hL sC.base Q rq pn hmk
      cases chal <;> simp [QAtomicShort, badSendMsg, hpub] at h) A

theorem simFig8ClampSan_guardedSMShort {PQ PQC Pt : Type} [Inhabited PQ] [DecidableEq Pt] [Zero Pt]
    [SampleableType PQC] {ℓ : ℕ} (P : Params PQ PQC)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep B T Kc Bsk : ℕ)
    (A : CryptoGames.SM.Adversary (GhostState PQ) (Plain ℓ) PQC Bytes) :
    GuardedSMShort (simFig8ClampSan P ℓ Dh encPt encT decT lam qep B T Kc Bsk A) := by
  unfold GuardedSMShort simFig8ClampSan
  refine (GuardedSafePost.liftComp_unif hQu_smRecvLong ($ᵗ BitVec 256)).bind fun pqrKey _ => ?_
  rw [StateT.run'_eq]
  refine (GuardedSafePost.simulateQ_run
      (I := fun sC : LibsignalToModularSchemeSimState PQ Pt ℓ => SimShortInv sC.base)
      (GuardedSafePost.true_of_false A) ?_ (simShortInv_initSim _ _)).map
    (R := fun _ => True) Prod.fst fun _ _ => trivial
  rintro (n | o) _ sC hs
  · dsimp only [simFig8OracleSan, StateT.lift, StateT.run, StateT.mk]
    exact (GuardedSafePost.query (hQu_smRecvLong n)).bind fun _ _ =>
      GuardedSafePost.pure ⟨trivial, hs⟩
  · dsimp only [simFig8OracleSan, StateT.run, StateT.mk]
    refine GuardedSafePost.map (Prod.map id Prod.fst) ?_ (fun _ hp => ⟨trivial, hp⟩)
    rcases o with ((((⟨Q, m, r⟩ | ⟨Q, m₀, m₁, r⟩) | ⟨Q, w⟩) | ⟨Q, w⟩) | Q)
    · exact semSendHook_safePost P Dh encPt encT lam qep sC hs Q m none r
    · exact semSendHook_safePost P Dh encPt encT lam qep sC hs Q m₀ (some m₁) r
    · dsimp only [semHandleHookDedupS, fig8IdSemHook]
      exact (semRecvHookS_safePost P Dh encPt encT decT lam T Kc qep B sC hs Q w true).bind
        fun ⟨_, _, _⟩ hs₁ => by rw [pure_bind]; exact GuardedSafePost.pure hs₁
    · exact semRecvHookS_safePost P Dh encPt encT decT lam T Kc qep B sC hs Q w false
    · exact semCorrHookTGB_safePost P Dh encT Bsk sC hs Q

theorem simFig8RedProg_guardedSMShort {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ℓ : ℕ} (hℓ : ℓ < 10 ^ 6) (C : Crypto) (K : MlKem) (idA idB : IdentityKey)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep q : ℕ)
    (A : CryptoGames.SM.Adversary (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
    (hq : CryptoGames.SM.MakesAtMostQueries A q) :
    GuardedSMShort
      ((simFig8RedProg ℓ C K idA idB Dh encPt encT decT lam qep q).eval (fun _ => A) ()) := by
  rw [simFig8RedProg_eval_san hℓ C K idA idB Dh encPt encT decT lam qep q A hq]
  exact simFig8ClampSan_guardedSMShort (paramsV1 C K idA idB) Dh encPt encT decT lam
    (simFig8QepClamp qep q)
    (2 ^ 32 + q + 2) (50000 * q) (25001 * q + 25000) (25000 * q) A

end

end Computational.Proofs.Game.PromotedCostedReds.SimFig8Prog
