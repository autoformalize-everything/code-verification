/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.E2E.HaltedSpkDefs -- proof-setup: allow-public-import
import Computational.Proofs.E2E.HaltedSpkHop2Core
import Computational.Proofs.E2E.HaltedSpkHop2InitAux
import Computational.Proofs.E2E.SpkHop1InitBridge

/-!
# Tracker-Halted Initial Hop-2 Bridge

Couples `spkLeakRedTrackHalted`, `spkLeakRedU (spkLeakRedTrackHalted K)`, and
`hop2PrgRedKTrackHalted` at `k = 0` by specializing `SpkHop1.evalDist_spkLeakRedCfg_apply_le_prg0`
to `haltedRunCfg`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.E2E.HaltedSpkHop2Init

open scoped ENNReal
open OracleComp OracleSpec
open Computational.Proofs.SpecLemmas.Session.KemFailTrackBridge (initKemFailTrack)
open Computational.Proofs.E2E.HaltedSpkDefs (hop2GameTrackHalted hop2PrgRedKTrackHalted
  spkLeakRedTrackHalted)
open Computational.Proofs.E2E.HaltedSpkHop2Core (haltedRunCfg
  simulateQ_prfReal_hop2ImplTrackHalted_eq_runHop2Cfg)
open Computational.Proofs.E2E.HaltedSpkHop2InitAux (spkOracleImplTrackHalted_eq_cfg)
open CryptoGames (MACScheme)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (GhostState LengthsOk Params PublicKey)
open CryptoGames.MACScheme (prfSpec)
open CryptoGames.Ratchet (expandPRG extractPRF)
open CryptoGames.Ratchet.LibsignalInst (X25519RealizesDh)
open CryptoGames.SM (Adversary MakesAtMostQueries)
open CryptoVerification.E2E (Bytes epoch0ChainForgeryTerm spkLeakRedU spkSwapHiddenScalarGuessTerm)
open CryptoVerification.E2E.SpkHop1 (evalDist_spkLeakRedCfg_apply_le_prg0 pureStepHyb pureStepImpl
  sampleHop2Init_congr simulateQ_pureStepImpl_hop2Prefix spkLeakRedCfg spkLeakRedUCfg)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalSpqrV1 (MlKem)

/-- Couples `spkLeakRedTrackHalted`, `spkLeakRedU (spkLeakRedTrackHalted K)`, and
`hop2PrgRedKTrackHalted` at `k = 0` across a shared `KemFailSessionTrack` state. -/
theorem evalDist_spkLeakRedTrackHalted_apply_le_hop2PrgRedKTrackHalted_zero
    {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ℓ : ℕ}
    (P : Params Bytes (BitVec 512)) (K : MlKem)
    (hcodec : P.codec = protoSignalCodec) (hL : LengthsOk P ℓ)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (hX : X25519RealizesDh P.C Dh encPt encT) (hdec : ∀ T, decT (encT T) = some T)
    (hz : ∀ x, Dh.dh x 0 = 0)
    (qep q : ℕ) (s : BitVec 256)
    (hker : ∀ (x : BitVec 256) (P₁ P₂ : Pt), Dh.dh x P₁ = Dh.dh x P₂ ↔ Dh.dh s P₁ = Dh.dh s P₂)
    (A : Adversary (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
    (hq : MakesAtMostQueries A q) (v : Bool) :
    𝒟[MACScheme.branch (extractPRF P.C.F encPt) true
        (spkLeakRedTrackHalted K P Dh encPt encT decT qep s A)] {v} ≤
      𝒟[MACScheme.branch (extractPRF P.C.F encPt) true
        (spkLeakRedU (spkLeakRedTrackHalted K) P Dh encPt encT decT qep A)] {v} +
        ((epoch0ChainForgeryTerm P.C.F q + spkSwapHiddenScalarGuessTerm Dh q) +
          𝒟[(expandPRG P.C.F).prgRealExperiment
            (hop2PrgRedKTrackHalted P K ℓ Dh encPt encT decT qep s 0 A)] {true}) := by
  let cfg := haltedRunCfg (ℓ := ℓ) P K decT encT qep
  let tr₀ := fun pqr => (initKemFailTrack P.C.F pqr, ([] : List (Bytes × CryptoGames.Party)))
  have hred : ∀ z, spkLeakRedTrackHalted K P Dh encPt encT decT qep z A =
      spkLeakRedCfg cfg Dh tr₀ z A := fun z => by
    unfold spkLeakRedTrackHalted spkLeakRedCfg
    refine bind_congr fun _ => bind_congr fun _ => bind_congr fun _ => bind_congr fun _ => ?_
    dsimp only [cfg, tr₀]
    rw [spkOracleImplTrackHalted_eq_cfg]; rfl
  rw [hred s, show spkLeakRedU (spkLeakRedTrackHalted K) P Dh encPt encT decT qep A =
      spkLeakRedUCfg cfg Dh tr₀ A by
    unfold spkLeakRedU spkLeakRedUCfg; exact bind_congr hred]
  refine evalDist_spkLeakRedCfg_apply_le_prg0 cfg hcodec hL Dh encPt hX hdec hz q s hker A hq
    tr₀ v _ ?_
  unfold PRGScheme.prgRealExperiment hop2PrgRedKTrackHalted; refine bind_congr fun _ => ?_
  change simulateQ (pureStepImpl _)
    (hop2GameTrackHalted P K ℓ Dh encT decT qep s (pureStepHyb 0 _ _) A) = _
  unfold hop2GameTrackHalted; rw [simulateQ_pureStepImpl_hop2Prefix]
  exact sampleHop2Init_congr fun _ _ _ _ _ _ =>
    simulateQ_prfReal_hop2ImplTrackHalted_eq_runHop2Cfg P K Dh encT decT qep s 0 _ _ A _ _

end Computational.Proofs.E2E.HaltedSpkHop2Init
