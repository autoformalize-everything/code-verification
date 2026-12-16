/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeSanOracle -- proof-setup: allow-public-import
public import Computational.Proofs.Game.PromotedCostedReds.SimFig8SanGame -- proof-setup: allow-public-import
public import Computational.Proofs.Game.PromotedCostedReds.SimFig8SanCoupling -- proof-setup: allow-public-import
import Computational.Proofs.GameHop.CompDedup
import Computational.Proofs.Game.PromotedCostedReds.SimFig8SanSem

/-!
# Step Invariant Preservation and Sanitized-vs-Dedup Agreement for `SimDeliverForge`

Proves single-step preservation of `SanSnapExtra` along `simDeliverForgeOracleSan`, and single-step
agreement between `simDeliverForgeOracleSan`, `simDeliverForgeOracleDedup`, and
`simDeliverForgeOracle`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeSanSem

open OracleSpec OracleComp
open _root_.CryptoGames (Party)
open _root_.CryptoGames.CBC (Plain)
open _root_.CryptoGames.CKA (DHFun)
open _root_.CryptoGames.Ratchet.LibsignalInst (LibsignalMsgPublicPart)
open _root_.CryptoGames.Ratchet.LibsignalSim (Fig8St Fig8C inReceiveOnlyEpoch
  semCorrHookDedup semHandleHookDedup simStateCCanon simStateCCanon_idem
  deliverForgeSemHook simDeliverForgeOracle simDeliverForgeOracleDedup)
open _root_.CryptoGames.Ratchet.LibsignalSimC (LibsignalToModularSchemeSimState)
open _root_.CryptoGames.SM (RecvResult noAliceCorrWhileAliceBelowEpoch10)
open Computational.Proofs.GameHop.CompDedup (run'_simulateQ_eq_of_idem_proj)
open _root_.CryptoGames.SM.Construction.DeliverForge (specDF)
open _root_.CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey GhostState Params)
open CryptoVerification.LibsignalSpqrV1 (MlKem spqrV1 coinBytes)
open CryptoVerification.SpqrV1Sync.SendTotal (TopStateTight topStateTight_send topStateTight_recv)
open CryptoVerification.E2E (Bytes paramsV1)
open Computational.Proofs.Game.PromotedCostedReds.SanOracleCore
  (fig8StTruncSkB semCorrHookTGB semHandleHookDedupS)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8SanSem (semHandleHookDedupS_pq)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8LoopAndCost
  (semHandleHookDedup_simStateCCanon' semHandleHook_simStateCCanon')
open Computational.Proofs.Game.PromotedCostedReds.SimFig8SanGame (SkippedLenLe KeptInv)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8SanCoupling
  (SanSnapExtra semHandleHookDedupS_inl_eq semHandleHookDedupS_chainSnapWF)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeSanOracle
  (simDeliverForgeOracleSan)

theorem sanSnapExtra_step_df {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (qep B T Kc Bsk : ℕ) :
    ∀ t (s : LibsignalToModularSchemeSimState Bytes Pt ℓ × List (Fig8C Pt)),
      SanSnapExtra C K s.1 →
      ∀ x ∈ support ((simDeliverForgeOracleSan (paramsV1 C K idA idB) Dh encPt encT decT lam
          qep B T Kc Bsk (.inr t)).run s), SanSnapExtra C K x.2.1 := by
  rintro t ⟨sC, sent⟩ ⟨hEx, hCS⟩ x hx
  dsimp only [simDeliverForgeOracleSan, StateT.run, StateT.mk] at hx
  exact ⟨semHandleHookDedupS_pq (paramsV1 C K idA idB) Dh encPt encT decT lam
      (fun _ _ _ ⟨_, _⟩ hpq h => topStateTight_send C.F K hpq h)
      (fun _ _ _ _ hpq h => topStateTight_recv C.F K hpq h)
      T Kc Bsk (deliverForgeSemHook (PQC := BitVec 512) (Pt := Pt) (ℓ := ℓ)) qep B t sC sent
      hEx x hx,
    semHandleHookDedupS_chainSnapWF (paramsV1 C K idA idB) Dh encPt encT decT lam
      T Kc Bsk (deliverForgeSemHook (PQC := BitVec 512) (Pt := Pt) (ℓ := ℓ)) qep B t sC sent
      hCS x hx⟩

theorem fig8StTruncSkB_eq_self {Pt : Type} {B0 Bsk : ℕ} {st : Fig8St Pt}
    (hsk : ∀ t v, st.vR t = some v → SkippedLenLe B0 v) (hle : B0 ≤ Bsk) :
    fig8StTruncSkB Bsk st = st := by
  rcases st with ⟨id0, root0, vS0, vR0, γ0, curCkaMsg0, tcur0⟩
  dsimp [fig8StTruncSkB] at hsk ⊢; congr 1; funext t
  rcases hv : vR0 t with _ | ⟨ck, li, sk⟩
  · rfl
  · dsimp [Option.map]; congr 2
    exact List.take_of_length_le ((hsk t _ hv).trans hle)

/-- On non-corrupt game queries (`t = .inl t₀`), `simDeliverForgeOracleSan` agrees identically
with `simDeliverForgeOracleDedup` under `KeptInv B0` (`B0 ≤ T`) and bounded chain `last`
(`g.last + 25000 ≤ Kc`). -/
theorem simDeliverForgeOracleSan_inr_inl_eq {PQ PQC Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType PQC] {ℓ B0 T Kc Bsk B : ℕ}
    (P : Params PQ PQC) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (qep : ℕ)
    (t₀ : (((Party × Plain ℓ × Option PQC →ₒ Option Bytes) +
      (Party × Plain ℓ × Plain ℓ × Option PQC →ₒ Option Bytes) +
      (Party × Bytes →ₒ Option (RecvResult (Plain ℓ)))) +
      (Party × Bytes →ₒ Option (RecvResult (Plain ℓ)))).Domain)
    (s : LibsignalToModularSchemeSimState PQ Pt ℓ × List (Fig8C Pt))
    (hT : B0 ≤ T) (hk : ∀ R, KeptInv B0 (s.1.kept R))
    (hK0 : 25000 ≤ Kc) (hchains : ∀ R, ∀ g ∈ s.1.base.chains R, g.last + 25000 ≤ Kc) :
    (simDeliverForgeOracleSan P Dh encPt encT decT lam qep B T Kc Bsk (.inr (.inl t₀))).run s =
      (simDeliverForgeOracleDedup P Dh encPt encT decT lam qep B (.inr (.inl t₀))).run s :=
  semHandleHookDedupS_inl_eq P Dh encPt encT decT lam
    (deliverForgeSemHook (PQC := PQC) (Pt := Pt) (ℓ := ℓ)) qep t₀ s.1 s.2 hT hk hK0 hchains

/-- On corrupt game queries (`t = .inr Q`), running `simDeliverForgeOracleSan` under any outer
`QueryImpl` agrees with `simDeliverForgeOracleDedup` whenever every `some fig8st` returned by
`deliverForgeSemHook.onCr Q` satisfies `SkippedLenLe Bsk fig8st`. -/
theorem simDeliverForgeOracleSan_inr_inr_eq_of_support {PQ PQC Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType PQC] {ℓ T Kc Bsk B : ℕ} {σ : Type}
    (P : Params PQ PQC) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (qep : ℕ) (Q : Party)
    (s : LibsignalToModularSchemeSimState PQ Pt ℓ × List (Fig8C Pt))
    (impl : QueryImpl
      (unifSpec + specDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt))
      (StateT σ ProbComp))
    (ms : σ)
    (hcr : ∀ x ∈ support ((simulateQ impl
        ((deliverForgeSemHook (PQC := PQC) (Pt := Pt) (ℓ := ℓ)).onCr Q s.2)).run ms),
      ∀ fig8st, x.1.1 = some fig8st → ∀ t v, fig8st.vR t = some v → SkippedLenLe Bsk v) :
    (simulateQ impl
      ((simDeliverForgeOracleSan P Dh encPt encT decT lam qep B T Kc Bsk (.inr (.inr Q))).run s)).run ms =
    (simulateQ impl
      ((simDeliverForgeOracleDedup P Dh encPt encT decT lam qep B (.inr (.inr Q))).run s)).run ms := by
  rcases s with ⟨sC, sent⟩
  dsimp only [simDeliverForgeOracleSan, simDeliverForgeOracleDedup,
    semHandleHookDedupS, semHandleHookDedup, semCorrHookTGB, semCorrHookDedup,
    StateT.run, StateT.mk]
  by_cases href :
      (sC.base.stopped || sC.base.mir.win || !(sC.base.mir.corrAllowed Q) ||
       inReceiveOnlyEpoch sC.base.mir Q || !(noAliceCorrWhileAliceBelowEpoch10 sC.base.mir Q)) = true
  · simp only [href, ↓reduceIte]
  · simp only [href, Bool.false_eq_true, ↓reduceIte, simulateQ_bind]
    refine bind_congr_of_forall_mem_support _ fun ⟨⟨res, ex₁⟩, ms'⟩ hx => ?_
    rcases res with _ | fig8st
    · rfl
    · dsimp only
      rw [fig8StTruncSkB_eq_self (hcr _ hx fig8st rfl) le_rfl]
      cases fig8st.γ <;> rfl

theorem run'_simulateQ_simDeliverForgeOracleDedup_eq_public {PQ PQC Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType PQC] {ℓ : ℕ}
    (P : Params PQ PQC) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (qep B : ℕ)
    (A : CryptoGames.SM.Adversary (GhostState PQ) (Plain ℓ) PQC Bytes)
    (st : LibsignalToModularSchemeSimState PQ Pt ℓ × List (Fig8C Pt)) :
    (simulateQ (simDeliverForgeOracleDedup P Dh encPt encT decT lam qep B) A).run' st =
      (simulateQ (simDeliverForgeOracle P Dh encPt encT decT lam qep B) A).run' st := by
  refine run'_simulateQ_eq_of_idem_proj
    (simDeliverForgeOracleDedup P Dh encPt encT decT lam qep B)
    (simDeliverForgeOracle P Dh encPt encT decT lam qep B)
    (Prod.map simStateCCanon id) ?_ ?_ A rfl
  · rintro (n | t) ⟨sC, ex⟩
    · simp [simDeliverForgeOracleDedup, simDeliverForgeOracle, StateT.run_lift, Prod.map,
        simStateCCanon_idem]
    · exact semHandleHookDedup_simStateCCanon' P Dh encPt encT decT lam deliverForgeSemHook
        qep B t sC ex
  · rintro (n | t) ⟨sC, ex⟩
    · simp [simDeliverForgeOracle, StateT.run_lift, Prod.map, simStateCCanon_idem]
    · exact semHandleHook_simStateCCanon' P Dh encPt encT decT lam deliverForgeSemHook
        qep B t sC ex

end Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeSanSem
