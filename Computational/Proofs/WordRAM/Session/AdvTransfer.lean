/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.DslMaps  -- proof-setup: allow-public-import dslMaps appears in public theorem signatures
public import Computational.Proofs.WordRAM.Session.MapsCongr  -- proof-setup: allow-public-import Classes/SessAgree/SessPres appear in session_bias_le_G_of_agree
public import Computational.Proofs.LibsignalCli.HeadlineSession  -- proof-setup: allow-public-import v1SessionRedsHaltedClamped appears in public theorem signatures
public import Computational.Proofs.LegacySpec.Reductions.Pqxdh.StatementPqReds  -- proof-setup: allow-public-import bhPrefixFullBoundMixV1With appears in CLI bridge signatures

/-!
# Session advantage transfer to plain adversary maps

Transfers the clamped `ReductionDsl` Session bias bound (`v1SessionRedsHaltedClamped`) to plain
`SessionMaps` bundles agreeing with `dslMaps` (exactly or via `SessAgreeW` / `SessCongrW`), plus
the CLI prefix bound bridge `bhPrefixFullBoundMixV1With_eq_G`.
-/

public section

set_option autoImplicit false

open scoped BigOperators MeasureTheory ENNReal
open OracleComp OracleSpec
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto GhostState IdentityKey PublicKey)
open CryptoGames.Ratchet.LibsignalInst (X25519RealizesDh dummyKey lWire)
open CryptoGames.SM (Adversary MakesAtMostQueries gameR)
open CryptoVerification.E2E (Bytes CompositionCostedReductions DhKerUniform Encaps1Total
  SessionCostedReductionFamily SessionMaps bhPrefixFullBoundMixV1With bhTargetGameSpec
  boolBias_gameRTrackHalted_session_le configRefuseEarlyBobCorr paramsIdsWithSpqr
  sessionAdvantageBound sessionAdvantageBoundG sessionKemFailProb sessionSchemeFixedSpk
  stageOneAsProbComp v1SessionRedsHaltedClamped)
open CryptoVerification.E2E.RefuseB0 (refuseCorrB0)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalSpqrV1 (MlKem spqrV1SessionUniformCoins)
open Computational.Proofs.SpecLemmas.Session.KemFailTrackBridge
  (boolBias_session_le_trackHalted_add_two_mul_sessionKemFailProb)
open Computational.Proofs.WordRAM.Session.DslMaps (dslMaps sessionAdvantageBound_eq_G)

namespace Computational.Proofs.WordRAM.Session.AdvTransfer

section BiasTransfer

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (ℓ : ℕ)
  (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
  (hK : Encaps1Total K) (hD : ∀ k x, C.D k (C.E k x) = x) (hℓ : ℓ < 10 ^ 6)
  (hDh : Dh.Commutes) (hX : X25519RealizesDh C Dh encPt encT)
  (hdec : ∀ T, decT (encT T) = some T) (hdum : ∀ T, encT T ≠ dummyKey)
  (hz : ∀ x, Dh.dh x 0 = 0) (hker : DhKerUniform Dh)
  (qep q : ℕ) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (δ : ℝ≥0∞)
  (hδ : ∀ Q : Pt, 𝒟[($ᵗ BitVec 256 : ProbComp (BitVec 256))] {x | Dh.dh x Dh.base = Q} ≤ δ)
  {α : Type} (oa : ProbComp α) (ida idb : α → IdentityKey) (s : α → BitVec 256)
  (A : α → Adversary (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
  (hA : ∀ o ∈ support oa, MakesAtMostQueries (A o) q)

include hK hD hℓ hDh hX hdec hdum hz hker hq32 hδ hA

/-- The `ReductionDsl` Session bias bound at `v1SessionRedsHaltedClamped`. -/
theorem session_bias_le_clamped :
    𝒟[oa >>= fun o =>
        gameR (sessionSchemeFixedSpk
            (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) (ida o) (idb o)) ℓ (s o))
          3 qep (configRefuseEarlyBobCorr decT encT) (A o)].boolBias ≤
      sessionAdvantageBound ℓ (v1SessionRedsHaltedClamped (Pt := Pt) ℓ)
          C K Dh encPt encT decT qep q δ oa ida idb s A
        + 2 * sessionKemFailProb C K ℓ decT encT qep oa ida idb s A :=
  (boolBias_session_le_trackHalted_add_two_mul_sessionKemFailProb
      C K ℓ decT encT qep oa ida idb s A).trans
    (add_le_add
      (boolBias_gameRTrackHalted_session_le ℓ C K Dh encPt encT decT
        hK hD hℓ hDh hX hdec hdum hz hker qep q hq32 δ hδ oa ida idb s A hA)
      le_rfl)

/-- Advantage transfer at any `M o` equal to `dslMaps` of `v1SessionRedsHaltedClamped`. -/
theorem session_bias_le_G_of_maps_eq (M : α → SessionMaps Pt ℓ)
    (hM : ∀ o, M o = dslMaps q
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K (ida o) (idb o) Dh encPt encT decT 0 qep q)) :
    𝒟[oa >>= fun o =>
        gameR (sessionSchemeFixedSpk
            (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) (ida o) (idb o)) ℓ (s o))
          3 qep (configRefuseEarlyBobCorr decT encT) (A o)].boolBias ≤
      sessionAdvantageBoundG C Dh encPt qep q δ oa s M A
        + 2 * sessionKemFailProb C K ℓ decT encT qep oa ida idb s A := by
  rw [show M = fun o => dslMaps q
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K (ida o) (idb o) Dh encPt encT decT 0 qep q)
    from funext hM, ← sessionAdvantageBound_eq_G]
  exact session_bias_le_clamped ℓ C K Dh encPt encT decT hK hD hℓ hDh hX hdec hdum hz hker
    qep q hq32 δ hδ oa ida idb s A hA

/-- `WF`-indexed advantage transfer at class-agreeing maps (`w = 64` compatible). -/
theorem session_bias_le_G_of_agreeW (WF : MapsCongr.WFits Pt ℓ)
    (hWire : ∀ t y, MapsCongr.wireGameFit (lWire C protoSignalCodec ℓ) t y → WF.wire t y)
    (Kc : MapsCongr.Classes Pt ℓ) (M : α → SessionMaps Pt ℓ)
    (hCg : ∀ o ∈ support oa, MapsCongr.SessCongrW WF Kc qep q (M o))
    (hAg : ∀ o ∈ support oa, MapsCongr.SessAgreeW WF Kc qep q (M o) (dslMaps q
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K (ida o) (idb o) Dh encPt encT decT 0 qep q)))
    (hP : ∀ o ∈ support oa, MapsCongr.SessPres Kc qep q (dslMaps q
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K (ida o) (idb o) Dh encPt encT decT 0 qep q)))
    (hR : ∀ X, Kc.sess X → Kc.sess (refuseCorrB0 X))
    (hKA : ∀ o ∈ support oa, Kc.sess (A o)) :
    𝒟[oa >>= fun o =>
        gameR (sessionSchemeFixedSpk
            (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) (ida o) (idb o)) ℓ (s o))
          3 qep (configRefuseEarlyBobCorr decT encT) (A o)].boolBias ≤
      sessionAdvantageBoundG C Dh encPt qep q δ oa s M A
        + 2 * sessionKemFailProb C K ℓ decT encT qep oa ida idb s A := by
  rw [MapsCongr.sessionAdvantageBoundG_congrW C Dh encPt hWire δ oa s M
    (fun o => dslMaps q
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K (ida o) (idb o) Dh encPt encT decT 0 qep q))
    A hCg hAg hP hR hKA]
  exact session_bias_le_G_of_maps_eq ℓ C K Dh encPt encT decT hK hD hℓ hDh hX hdec hdum hz hker
    qep q hq32 δ hδ oa ida idb s A hA _ fun _ => rfl

end BiasTransfer

/-- CLI bridge: `bhPrefixFullBoundMixV1With` equals `sessionAdvantageBoundG` at `dslMaps`. -/
theorem bhPrefixFullBoundMixV1With_eq_G
    {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (S : SignalPqxdh.Setup) (P : SignalPqxdh.Primitives)
    (ℓ : ℕ) (D : SessionCostedReductionFamily Pt ℓ)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (qep qTot q : ℕ) (δ : ℝ≥0∞) (k : ℕ) (flip : Bool)
    (R_e2e : CompositionCostedReductions S ℓ P C K qep decT encT)
    (B_A : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool) :
    bhPrefixFullBoundMixV1With S P ℓ D C K Dh encPt encT decT qep qTot q δ k flip R_e2e B_A =
      sessionAdvantageBoundG C Dh encPt qep q δ
        (stageOneAsProbComp ((R_e2e.prefixRed k).eval1 (fun _ => B_A) () qTot false))
        (fun o => o.1.2.2)
        (fun o => dslMaps q (D C K o.1.1 o.1.2.1 Dh encPt encT decT 0 qep q))
        (fun o => (R_e2e.prefixRed k).eval2 o.2 flip qTot false) := by
  rw [← sessionAdvantageBound_eq_G]; rfl

end Computational.Proofs.WordRAM.Session.AdvTransfer
