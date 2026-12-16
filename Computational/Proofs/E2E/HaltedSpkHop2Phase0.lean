/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.E2E.HaltedSpkDefs -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.SpkHop2 -- proof-setup: allow-public-import
import Computational.Proofs.E2E.HaltedSpkHop2Core
import Computational.Proofs.E2E.SpkHop1Phases01

/-!
# Tracker-Halted Hop-2 Hybrid Step (`k → k + 1`)

Specializes `SpkHop1.evalDist_hop2Cfg_prf_le_prg_succ` to `haltedRunCfg` to prove
`evalDist_hop2PrfRedKTrackHalted_true_le_hop2PrgRedKTrackHalted_succ`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.E2E.HaltedSpkHop2Phase0

open scoped ENNReal
open OracleComp
open Computational.Proofs.SpecLemmas.Session.KemFailTrackBridge (initKemFailTrack)
open Computational.Proofs.E2E.HaltedSpkDefs (hop2GameTrackHalted hop2PrfRedKTrackHalted
  hop2PrgRedKTrackHalted)
open Computational.Proofs.E2E.HaltedSpkHop2Core (haltedRunCfg hop2ImplTrackHalted_eq_cfg
  simulateQ_prfReal_hop2ImplTrackHalted_eq_runHop2Cfg)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (GhostState LengthsOk Params PublicKey)
open CryptoGames.Ratchet (expandPRG extractPRF)
open CryptoGames.Ratchet.LibsignalInst (X25519RealizesDh)
open CryptoGames.SM (Adversary MakesAtMostQueries)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.SpkHop1 (evalDist_branch_true_eq_lazyImpl
  evalDist_hop2Cfg_prf_le_prg_succ hop2HybPrf hop2HybPrg hop2InitState lazyImpl pureStepHyb
  pureStepImpl runHop2Cfg sampleHop2Init sampleHop2Init_congr simulateQ_lazyImpl_hop2Prefix
  simulateQ_lazyImpl_hop2Unif simulateQ_pureStepImpl_hop2Prefix stateT_run'_lift_bind)
open CryptoVerification.E2E.SpkHop2 (hop2CreateCollUnit)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalSpqrV1 (MlKem)

section Phase0

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]

/-- Tracker-halted Hop-2 hybrid step `k → k + 1` bound connecting Phases 2, 1, and 0. -/
theorem evalDist_hop2PrfRedKTrackHalted_true_le_hop2PrgRedKTrackHalted_succ {ℓ : ℕ}
    (P : Params Bytes (BitVec 512)) (K : MlKem)
    (hcodec : P.codec = protoSignalCodec) (hL : LengthsOk P ℓ)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (hX : X25519RealizesDh P.C Dh encPt encT) (hdec : ∀ T, decT (encT T) = some T)
    (hz : ∀ x, Dh.dh x 0 = 0)
    (qep q : ℕ) (s : BitVec 256) (k : ℕ)
    (A : Adversary (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
    (hq : MakesAtMostQueries A q) :
    𝒟[(extractPRF P.C.F encPt).branch true
        (hop2PrfRedKTrackHalted P K ℓ Dh encT decT qep s k A)] {true} ≤
      𝒟[(expandPRG P.C.F).prgRealExperiment
        (hop2PrgRedKTrackHalted P K ℓ Dh encPt encT decT qep s (k + 1) A)] {true} +
        ((6 * q : ℕ) : ℝ≥0∞) * hop2CreateCollUnit Dh := by
  rw [evalDist_branch_true_eq_lazyImpl]
  have hPrf :
      (simulateQ (lazyImpl (Pt := Pt))
        (hop2PrfRedKTrackHalted P K ℓ Dh encT decT qep s k A)).run' [] =
      (($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun r =>
        ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun c_chall =>
        sampleHop2Init fun b ck0 x alice pqr u1 =>
          runHop2Cfg (haltedRunCfg P K decT encT qep) Dh s (hop2HybPrf k (r, c_chall)) A
            (hop2InitState P Dh b ck0 x alice pqr (if k = 0 then c_chall else u1))
            (initKemFailTrack P.C.F pqr, []) []) := by
    unfold hop2PrfRedKTrackHalted hop2GameTrackHalted
    rw [simulateQ_bind, simulateQ_lazyImpl_hop2Unif, stateT_run'_lift_bind]; refine bind_congr fun r => ?_
    rw [simulateQ_bind, simulateQ_lazyImpl_hop2Unif, stateT_run'_lift_bind]; refine bind_congr fun c_chall => ?_
    rw [simulateQ_lazyImpl_hop2Prefix]
    refine sampleHop2Init_congr fun _ _ _ _ _ _ => ?_
    unfold runHop2Cfg hop2InitState hop2HybPrf; dsimp only []; rw [hop2ImplTrackHalted_eq_cfg]; rfl
  have hPrg :
      (expandPRG P.C.F).prgRealExperiment
        (hop2PrgRedKTrackHalted P K ℓ Dh encPt encT decT qep s (k + 1) A) =
      (($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun u_chall =>
        sampleHop2Init fun b ck0 x alice pqr u1 =>
          runHop2Cfg (haltedRunCfg P K decT encT qep) Dh s
            (hop2HybPrg P encPt (k + 1) u_chall) A
            (hop2InitState P Dh b ck0 x alice pqr u1)
            (initKemFailTrack P.C.F pqr, []) []) := by
    unfold PRGScheme.prgRealExperiment hop2PrgRedKTrackHalted; refine bind_congr fun u_chall => ?_
    change simulateQ (pureStepImpl _)
      (hop2GameTrackHalted P K ℓ Dh encT decT qep s (pureStepHyb (k + 1) _ _) A) = _
    unfold hop2GameTrackHalted; rw [simulateQ_pureStepImpl_hop2Prefix]
    exact sampleHop2Init_congr fun _ _ _ _ _ _ =>
      simulateQ_prfReal_hop2ImplTrackHalted_eq_runHop2Cfg P K Dh encT decT qep s (k + 1) _ _ A _ _
  rw [hPrf, hPrg]
  exact evalDist_hop2Cfg_prf_le_prg_succ (haltedRunCfg P K decT encT qep) hcodec hL
    hX hdec hz q s k (fun pqr => (initKemFailTrack P.C.F pqr, [])) A hq

end Phase0

end Computational.Proofs.E2E.HaltedSpkHop2Phase0
