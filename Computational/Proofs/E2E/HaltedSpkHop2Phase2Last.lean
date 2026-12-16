/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.E2E.HaltedSpkHop2Core -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.SpkHop2 -- proof-setup: allow-public-import
import Computational.Proofs.E2E.HeadlineSpkSession

/-!
# Tracker-Halted Hop-2 Terminal Hybrid

Specializes `HeadlineSpk.evalDist_hop2Cfg_last_le` to `haltedRunCfg`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.E2E.HaltedSpkHop2Phase2Last

open scoped ENNReal
open OracleComp
open Computational.Proofs.SpecLemmas.Session.KemFailTrackBridge (initKemFailTrack)
open Computational.Proofs.E2E.HaltedSpkDefs (hop2GameTrackHalted hop2PrfRedKTrackHalted)
open Computational.Proofs.E2E.HaltedSpkHop2Core (haltedRunCfg hop2ImplTrackHalted_eq_cfg)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (GhostState LengthsOk Params PublicKey)
open CryptoGames.Ratchet (extractPRF)
open CryptoGames.Ratchet.LibsignalInst (X25519RealizesDh)
open CryptoGames.SM (Adversary MakesAtMostQueries)
open CryptoVerification.E2E (Bytes spkSwapCreationPointHitTerm spkSwapHybridCount
  spkSwapSpuriousStepTerm)
open CryptoVerification.E2E.HeadlineSpk (evalDist_hop2Cfg_last_le)
open CryptoVerification.E2E.SpkHop1 (evalDist_branch_true_eq_lazyImpl hop2HybLast hop2InitState
  lazyImpl runHop2Cfg sampleHop2Init sampleHop2Init_congr simulateQ_lazyImpl_hop2Prefix
  simulateQ_lazyImpl_hop2Unif stateT_run'_lift_bind)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalSpqrV1 (MlKem)

section Phase2Last

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]

/-- Terminal `k = spkSwapHybridCount - 1` random-function bound for `hop2PrfRedKTrackHalted`. -/
theorem evalDist_hop2PrfRedKTrackHalted_last_le {ℓ : ℕ}
    (P : Params Bytes (BitVec 512)) (K : MlKem)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (qep q : ℕ)
    (hX : X25519RealizesDh P.C Dh encPt encT) (hdec : ∀ T, decT (encT T) = some T)
    (hDh : Dh.Commutes) (s : BitVec 256)
    (hker : ∀ (x : BitVec 256) (P₁ P₂ : Pt), Dh.dh x P₁ = Dh.dh x P₂ ↔ Dh.dh s P₁ = Dh.dh s P₂)
    (hcodec : P.codec = protoSignalCodec) (hL : LengthsOk P ℓ)
    (A : Adversary (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
    (hq : MakesAtMostQueries A q) :
    𝒟[(extractPRF P.C.F encPt).branch true
        (hop2PrfRedKTrackHalted P K ℓ Dh encT decT qep s (spkSwapHybridCount - 1) A)] {true} ≤
      spkSwapSpuriousStepTerm P.C.F q + spkSwapCreationPointHitTerm Dh q := by
  rw [evalDist_branch_true_eq_lazyImpl]
  have hunfold : (simulateQ (lazyImpl (Pt := Pt))
        (hop2PrfRedKTrackHalted P K ℓ Dh encT decT qep s (spkSwapHybridCount - 1) A)).run' [] =
      (($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun r =>
        ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun c_chall =>
        sampleHop2Init fun b ck0 x alice pqr u1 =>
          runHop2Cfg (haltedRunCfg P K decT encT qep) Dh s (hop2HybLast r c_chall) A
            (hop2InitState P Dh b ck0 x alice pqr u1) (initKemFailTrack P.C.F pqr, []) []) := by
    unfold hop2PrfRedKTrackHalted hop2GameTrackHalted
    rw [simulateQ_bind, simulateQ_lazyImpl_hop2Unif, stateT_run'_lift_bind]; refine bind_congr fun _ => ?_
    rw [simulateQ_bind, simulateQ_lazyImpl_hop2Unif, stateT_run'_lift_bind]; refine bind_congr fun _ => ?_
    rw [simulateQ_lazyImpl_hop2Prefix]
    refine sampleHop2Init_congr fun _ _ _ _ _ _ => ?_
    unfold runHop2Cfg hop2InitState hop2HybLast; dsimp only []; rw [hop2ImplTrackHalted_eq_cfg]; rfl
  rw [hunfold]
  exact evalDist_hop2Cfg_last_le (haltedRunCfg P K decT encT qep) Dh encPt hX hdec hDh s hker
    hcodec hL q (fun pqr => (initKemFailTrack P.C.F pqr, [])) A hq

end Phase2Last

end Computational.Proofs.E2E.HaltedSpkHop2Phase2Last
