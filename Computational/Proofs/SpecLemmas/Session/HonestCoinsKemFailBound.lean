/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.Session.ComposedNative
public import Computational.Proofs.SpecLemmas.Session.KemFailTrackBridge -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.LibsignalSpqrV1.MlKemCorrect
public import LibsignalBinary.Specifications.CryptoGames.SM.Game
public import LibsignalBinary.UntrustedSpecs.SpqrV1.SyncSendDefs
import Computational.Proofs.SpecLemmas.Session.GameRCoinLogged
import LibsignalBinary.UntrustedSpecs.SpqrV1.SyncSendTotal
import LibsignalBinary.UntrustedSpecs.SpqrV1.SyncChain
import Computational.Proofs.GameHop.Rnd
import Mathlib.Tactic.Ring
import ProofLib.Solvers
import VCVio.EvalDist.MeasureTVDist.Event
import VCVio.EvalDist.Monad.Basic
import VCVio.EvalDist.ProbabilityBounds
import VCVio.OracleComp.EvalDist.Measure
import VCVio.OracleComp.SimSemantics.SimulateQ

/-!
# Honest-Send-Coins SPQR V1 ML-KEM Failure Supermartingale (Single-Session)

**Checked by Lean.** Under `SMHonestSendCoins A` (every `transmit`/`chall` query passes `r = none`,
so the game draws fresh uniform 64-byte send coins `$ᵗ BitVec 512`), `Encaps1Total K`, and
`K.CorrectWith δ_spqr`, bounds the halt event of `gameRTrackHalted` by `q * δ_spqr` via a
1-step `ℝ≥0∞` supermartingale on the braid tracker's well-formedness (`TrackBOk`) and pending-seed
failure potential (`sessExtra`), and couples `SM.gameR` directly to `gameRTrackHalted` without
passing through the quadratic coin-log predicate `KemFailBad`.

Also exports the reusable per-session building blocks (`expVal`, `TrackBOk`, `pFail`, `sessExtra`,
`nextTrack`, `trackBOk_init`, `trackBOk_nextTrack`, `trackBOk_stepKemFailDeliver`,
`expVal_sessExtra_nextTrack_le`, `sessExtra_stepKemFailDeliver_le`, and the `boolDist`/`boolBias`
coupling helpers) for the multi-session additive supermartingale in `HonestCoinsMultiSessionBound`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SpecLemmas.Session.HonestCoinsKemFailBound

open MeasureTheory (Measure IsProbabilityMeasure lintegral_congr lintegral_indicator)
open OracleComp OracleSpec
open scoped ENNReal
open CryptoGames (Party SMSchemeR)
open CryptoGames.CBC (Plain)
open CryptoGames.LibsignalSession (Crypto GhostState IdentityKey PublicKey ShaCompress)
open CryptoGames.SM (Adversary ConfigR GameState MakesAtMostQueries RecvResult
  corrR deliverR gameR initState injectR oracleImplR samIfNec spec)
open CryptoVerification.E2E (Bytes Encaps1Total SMHonestSendCoins SampledSessionKey
  configRefuseEarlyBobCorr paramsIdsWithSpqr sessionSchemeFixedSpk smChoosesCoins
  smSpecChoosesCoins)
open CryptoVerification.LibsignalSpqrV1 (Authenticator Epoch MlKem SHARED_SECRET_SIZE States
  bytesToVector? coinBytes coinBytes_length encaps1 expectEncodeBytes hkdfToVecUnchecked
  hkdfToVec_of_le sckaKeyInfoPrefix spqrAuthApi spqrPolyApi spqrV1SessionUniformCoins u64ToBeBytes)
open CryptoVerification.SpqrV1Sync.InSync (Seed freshDec)
open CryptoVerification.SpqrV1Sync.Braid (EncRand coinEquiv ekSide encRandOf nextCoins)
open CryptoVerification.SpqrV1Sync.SendTotal (AuthOk BOk DecWF isEkSide)
open Computational.Proofs.GameHop.Rnd (evalDistEq_marginal_snd_of_bijective
  evalDistEq_uniformSample_equiv)
open Computational.Proofs.SpecLemmas.Session.GameRCoinLogged (liftM_state_run liftStateT_run_state
  stateT_run_modify)
open Computational.Proofs.SpecLemmas.Session.KemFailTrackBridge (KemFailSessionTrack
  KemFailTrackState challRTrackHalted deliverRTrackHalted gameRTrackHalted initKemFailTrack
  kemBraidParty oracleImplRTrackHalted stepKemFailDeliver stepKemFailSend
  trackHalted_good_le_gameR transmitRTrackHalted)
open LibsignalBinary.UntrustedSpecs.SpqrV1.SyncChain (decoderNew_eq coinEquiv_apply
  nextCoins_init_coin nextCoins_seed_coin toLEBytes_injective toLEBytes_length)
open LibsignalBinary.UntrustedSpecs.SpqrV1.SyncSendTotal (st_bRecvCt st_bRecvEk st_bSendClosed
  st_decAdd st_decFresh st_decMsg st_encNew st_encNext)

attribute [local supp_simp]
  mem_support_bind_iff support_pure Set.mem_singleton_iff
  StateT.run_pure StateT.run_bind StateT.run_get StateT.run_set StateT.run_lift
  StateT.run_monadLift monadLift_self liftM_state_run liftStateT_run_state stateT_run_modify

/-! ## 0. Discrete `ℝ≥0∞` expectation helpers (`expVal`) and coupling utilities -/

/-- Discrete expectation of an `ℝ≥0∞`-valued function over a `ProbComp`. -/
@[expose] noncomputable def expVal {α : Type} (m : ProbComp α) (f : α → ℝ≥0∞) : ℝ≥0∞ :=
  letI : MeasurableSpace α := ⊤
  ∫⁻ x, f x ∂𝒟[m]

theorem prEvent_bind_pure {α β : Type} (m : ProbComp α) (f : α → β) (p : β → Prop) :
    Pr{let y ← (m >>= fun a => pure (f a))}[p y] = Pr{let a ← m}[p (f a)] := by
  rw [← Function.comp_def, ← map_eq_bind_pure_comp, prEvent_map]

theorem expVal_pure {α : Type} (a : α) (f : α → ℝ≥0∞) :
    expVal (pure a : ProbComp α) f = f a := by
  let : MeasurableSpace α := ⊤
  change ∫⁻ x, f x ∂𝒟[(pure a : ProbComp α)] = f a
  rw [evalDist_pure, MeasureTheory.lintegral_dirac' _ Measurable.of_discrete]

theorem expVal_bind {α β : Type} (m : ProbComp α) (k : α → ProbComp β) (f : β → ℝ≥0∞) :
    expVal (m >>= k) f = expVal m (fun a => expVal (k a) f) := by
  let : MeasurableSpace α := ⊤; let : MeasurableSpace β := ⊤
  change ∫⁻ b, f b ∂𝒟[m >>= k] = ∫⁻ a, (∫⁻ b, f b ∂𝒟[k a]) ∂𝒟[m]
  rw [evalDist_bind]
  · exact MeasureTheory.Measure.lintegral_bind
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
  · exact Measurable.of_discrete

theorem expVal_const {α : Type} (m : ProbComp α) (c : ℝ≥0∞) :
    expVal m (fun _ => c) = c := by
  let : MeasurableSpace α := ⊤
  change ∫⁻ _, c ∂𝒟[m] = c
  rw [MeasureTheory.lintegral_const, MeasureTheory.measure_univ, mul_one]

theorem expVal_add_const {α : Type} (m : ProbComp α) (f : α → ℝ≥0∞) (c : ℝ≥0∞) :
    expVal m (fun x => f x + c) = expVal m f + c := by
  let : MeasurableSpace α := ⊤
  change ∫⁻ x, (f x + c) ∂𝒟[m] = (∫⁻ x, f x ∂𝒟[m]) + c
  rw [MeasureTheory.lintegral_add_right _ Measurable.of_discrete,
    MeasureTheory.lintegral_const, MeasureTheory.measure_univ, mul_one]

theorem expVal_const_add {α : Type} (m : ProbComp α) (c : ℝ≥0∞) (f : α → ℝ≥0∞) :
    expVal m (fun x => c + f x) = c + expVal m f := by
  let : MeasurableSpace α := ⊤
  change ∫⁻ x, (c + f x) ∂𝒟[m] = c + ∫⁻ x, f x ∂𝒟[m]
  rw [MeasureTheory.lintegral_add_left Measurable.of_discrete,
    MeasureTheory.lintegral_const, MeasureTheory.measure_univ, mul_one]

theorem expVal_congr {α : Type} (m : ProbComp α) {f g : α → ℝ≥0∞} (h : ∀ x, f x = g x) :
    expVal m f = expVal m g := by
  let : MeasurableSpace α := ⊤; exact lintegral_congr h

theorem expVal_mono {α : Type} (m : ProbComp α) {f g : α → ℝ≥0∞} (h : ∀ x, f x ≤ g x) :
    expVal m f ≤ expVal m g := by
  let : MeasurableSpace α := ⊤; exact MeasureTheory.lintegral_mono h

theorem expVal_mono_of_support {α : Type} (m : ProbComp α) {f g : α → ℝ≥0∞}
    (h : ∀ x ∈ support m, f x ≤ g x) :
    expVal m f ≤ expVal m g := by
  let : MeasurableSpace α := ⊤
  refine MeasureTheory.lintegral_mono_ae ?_
  rw [MeasureTheory.ae_iff]
  have hnull : (𝒟[m]) (support m)ᶜ = 0 := by
    change (𝒟[m]) {x | x ∉ support m} = 0
    rw [← prEvent_eq_evalDist_of_discrete]
    exact prEvent_eq_zero_of_forall_mem_support _ _ fun _ hx hnot => hnot hx
  have hsub : {x : α | ¬ f x ≤ g x} ⊆ (support m)ᶜ := fun x hx hmem => hx (h x hmem)
  exact MeasureTheory.measure_mono_null hsub hnull

theorem prEvent_bind_eq_expVal {α β : Type} (m : ProbComp α) (k : α → ProbComp β) (p : β → Prop) :
    Pr{let b ← (m >>= k)}[p b] = expVal m (fun a => Pr{let b ← k a}[p b]) := by
  let : MeasurableSpace α := ⊤; exact prEvent_bind_eq_lintegral_of_discrete m k p

theorem prEvent_le_expVal {α : Type} (m : ProbComp α) (p : α → Prop) (f : α → ℝ≥0∞)
    (h : ∀ x, p x → 1 ≤ f x) :
    Pr{let x ← m}[p x] ≤ expVal m f := by
  let : MeasurableSpace α := ⊤
  rw [prEvent_eq_evalDist_of_discrete,
    ← MeasureTheory.lintegral_indicator_one MeasurableSet.of_discrete]
  refine MeasureTheory.lintegral_mono fun x => ?_
  by_cases hp : p x
  · simp only [Set.indicator_of_mem (show x ∈ {y | p y} from hp), Pi.one_apply]; exact h x hp
  · simp only [Set.indicator_of_notMem (show x ∉ {y | p y} from hp)]; exact bot_le

theorem boolDist_fst_le_prEvent_of_good_le {β : Type}
    (exp : ProbComp (Bool × β)) (exp₀ : ProbComp Bool) (badEv : Bool × β → Prop)
    (hgood : ∀ b : Bool, Pr{let z ← exp}[z.1 = b ∧ ¬ badEv z] ≤ Pr{let b' ← exp₀}[b' = b]) :
    (𝒟[Prod.fst <$> exp]).boolDist (𝒟[exp₀]) ≤ Pr{let z ← exp}[badEv z] :=
  GameRCoinLogged.boolDist_fst_le_prEvent_of_good_le exp exp₀ badEv hgood

theorem boolBias_le_add_two_mul_of_boolDist_le (μ ν : Measure Bool)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (ε : ℝ≥0∞) (h : μ.boolDist ν ≤ ε) :
    μ.boolBias ≤ ν.boolBias + 2 * ε :=
  GameRCoinLogged.boolBias_le_add_two_mul_of_boolDist_le μ ν ε h

/-! ## 1. Uniformity of `coinEquiv` and `encRandOf` -/

private def splitCoinsLocal : BitVec 512 ≃ BitVec 256 × BitVec 256 where
  toFun r := (r.extractLsb' 256 256, r.extractLsb' 0 256)
  invFun p := p.1 ++ p.2
  left_inv r := BitVec.extractLsb'_append_extractLsb' (w := 256) (len := 256)
  right_inv p := by
    obtain ⟨a, b⟩ := p
    simp only [Prod.mk.injEq]
    constructor
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
      simp [hi, show ¬ 256 + i < 256 by omega]
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
      simp [hi]

private def encRandVec (x : BitVec 256) : EncRand :=
  ⟨CryptoVerification.LibsignalAesCbc.toLEBytes 32 x, toLEBytes_length 32 x⟩

private theorem encRandOf_eq_encRandVec_splitCoins (r : BitVec 512) :
    encRandOf r = encRandVec (splitCoinsLocal r).2 := by
  apply List.Vector.eq
  change (coinBytes r).take 32 =
    CryptoVerification.LibsignalAesCbc.toLEBytes 32 (r.extractLsb' 0 256)
  apply List.ext_getElem
  · simp [coinBytes, CryptoVerification.LibsignalAesCbc.toLEBytes]
  · intro j _ hj2
    have hj32 : j < 32 := by simpa [CryptoVerification.LibsignalAesCbc.toLEBytes] using hj2
    simp only [coinBytes, CryptoVerification.LibsignalAesCbc.toLEBytes, List.getElem_take,
      List.getElem_ofFn]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi, show 8 * j + i < 256 by omega]

private theorem encRandVec_bijective : Function.Bijective encRandVec := by
  refine ⟨fun _ _ h => toLEBytes_injective 32 (congrArg List.Vector.toList h), fun v => ?_⟩
  let v64 : Seed := ⟨v.toList ++ List.replicate 32 0#8, by simp⟩
  let r : BitVec 512 := coinEquiv.symm v64
  refine ⟨(splitCoinsLocal r).2, ?_⟩
  rw [← encRandOf_eq_encRandVec_splitCoins r]
  apply List.Vector.eq
  change (coinBytes r).take 32 = v.toList
  have hr : coinBytes r = v64.toList := by rw [← coinEquiv_apply r]; simp [r]
  rw [hr]; simp [v64]

/-- `coinEquiv` pushes `$ᵗ BitVec 512` forward to `$ᵗ Seed`. -/
theorem evalDistEq_map_coinEquiv :
    coinEquiv <$> ($ᵗ BitVec 512 : ProbComp (BitVec 512)) =ᵈ ($ᵗ Seed : ProbComp Seed) :=
  evalDistEq_uniformSample_equiv coinEquiv

/-- `encRandOf` pushes `$ᵗ BitVec 512` forward to `$ᵗ EncRand`. -/
theorem evalDistEq_map_encRandOf :
    encRandOf <$> ($ᵗ BitVec 512 : ProbComp (BitVec 512)) =ᵈ ($ᵗ EncRand : ProbComp EncRand) := by
  let g : BitVec 512 → BitVec 256 × EncRand :=
    fun r => ((splitCoinsLocal r).1, encRandVec (splitCoinsLocal r).2)
  have hg : Function.Bijective g :=
    (Prod.map_bijective.mpr ⟨Function.bijective_id, encRandVec_bijective⟩).comp
      splitCoinsLocal.bijective
  rw [show encRandOf = fun r => (g r).2 from funext encRandOf_eq_encRandVec_splitCoins]
  exact evalDistEq_marginal_snd_of_bijective hg

/-! ## 2. Braid tracker well-formedness (`TrackBOk`) and `.headerReceived` send totality -/

/-- Both party braid states in a `KemFailTrackState` satisfy `SendTotal.BOk`. -/
@[expose] def TrackBOk {F : ShaCompress} (tr : KemFailTrackState F) : Prop :=
  ∀ P : Party, BOk (tr.st P)

/-- Post-step `KemFailTrackState` after one halted send attempt by `Q` with coins `r`
(matches both `transmitRTrackHalted`/`challRTrackHalted` and `kemFailCoreTracker.onSend`). -/
@[expose] def nextTrack (F : ShaCompress) (K : MlKem) (tr : KemFailTrackState F) (Q : Party)
    (r : BitVec 512) : KemFailTrackState F :=
  let tr' := stepKemFailSend F K tr Q r
  if tr'.cand.isSome then { tr with cand := tr'.cand } else tr'

theorem trackBOk_init (F : ShaCompress) (k : BitVec 256) :
    TrackBOk (initKemFailTrack F k) := by
  have hAuth : AuthOk (Authenticator.new F (CryptoGames.HMAC.keyToBytes32 k) 1#64) := by
    unfold AuthOk Authenticator.new Authenticator.update
      CryptoVerification.LibsignalSpqrV1.hkdfToVecUnchecked
      CryptoVerification.LibsignalSpqrV1.hkdfToSliceUnchecked
    simp [CryptoVerification.LibsignalSpqrV1.length_hkdfExpand]
  have hDec : DecWF 48 (freshDec 96) := by
    obtain ⟨d, hd, hwf⟩ := st_decFresh 96 (by decide)
    rw [decoderNew_eq 96 (by decide)] at hd; cases hd; simpa using hwf
  rintro (_ | _)
  · exact hAuth
  · exact ⟨hAuth, hDec⟩

theorem trackBOk_stepKemFailSend {F : ShaCompress} {K : MlKem}
    {tr : KemFailTrackState F} (hB : TrackBOk tr) (Q : Party) (r : BitVec 512) :
    TrackBOk (stepKemFailSend F K tr Q r) := by
  intro P; unfold stepKemFailSend
  cases hsend : (tr.st Q).send K (coinBytes r) with
  | error _ => exact hB P
  | ok val =>
    rcases val with ⟨⟨m, key, st'⟩, tape'⟩; dsimp only
    by_cases hPQ : P = Q
    · subst hPQ; simp only [Function.update_self]
      exact st_bSendClosed F K st_encNew st_encNext (tr.st P) st' (coinBytes r) tape' m key
        (hB P) hsend
    · simp only [Function.update_of_ne hPQ]; exact hB P

theorem trackBOk_nextTrack {F : ShaCompress} {K : MlKem}
    {tr : KemFailTrackState F} (hB : TrackBOk tr) (Q : Party) (r : BitVec 512) :
    TrackBOk (nextTrack F K tr Q r) := by
  unfold nextTrack; dsimp only; split_ifs
  · exact hB
  · exact trackBOk_stepKemFailSend hB Q r

theorem trackBOk_stepKemFailDeliver {F : ShaCompress} {K : MlKem}
    {tr : KemFailTrackState F} (hB : TrackBOk tr) (Q : Party) (j : ℕ) :
    TrackBOk (stepKemFailDeliver F K tr Q j) := by
  intro P; unfold stepKemFailDeliver
  cases hget : tr.sentB[j]? with
  | none => exact hB P
  | some p =>
    rcases p with ⟨m, _⟩; dsimp only
    cases hrecv : (tr.st Q).recv K m with
    | error _ => exact hB P
    | ok out =>
      rcases out with ⟨key, st'⟩
      have hst' : BOk st' := by
        cases hek : isEkSide (tr.st Q)
        · exact st_bRecvCt F K st_decFresh st_decAdd st_decMsg st_encNew
            (tr.st Q) st' m key hek (hB Q) hrecv
        · exact st_bRecvEk F K st_decFresh st_decAdd st_decMsg st_encNew
            (tr.st Q) st' m key hek (hB Q) hrecv
      have hupd : BOk (Function.update tr.st Q st' P) := by
        by_cases hPQ : P = Q
        · subst hPQ; simp only [Function.update_self]; exact hst'
        · simp only [Function.update_of_ne hPQ]; exact hB P
      dsimp only; split_ifs
      · cases tr.c <;> exact hupd
      · exact hupd

/-- On a `BOk` `.headerReceived` state and a 64-byte tape under `Encaps1Total K`, `States.send`
always succeeds. -/
theorem headerReceived_send_ok {F : ShaCompress} {K : MlKem}
    (hK : Encaps1Total K)
    (hr : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.HeaderReceived
      spqrPolyApi (spqrAuthApi F))
    (hbok : BOk (States.headerReceived hr)) (tape : List (BitVec 8)) (htape : 64 ≤ tape.length) :
    ∃ (v : CryptoVerification.LibsignalSpqrV1.V1Send spqrPolyApi (spqrAuthApi F))
      (tape' : List (BitVec 8)),
      (States.headerReceived hr).send K tape = Except.ok (v, tape') := by
  have htake32 : (tape.take SHARED_SECRET_SIZE).length = SHARED_SECRET_SIZE := by
    simp [SHARED_SECRET_SIZE]; omega
  let rand : List.Vector (BitVec 8) SHARED_SECRET_SIZE := ⟨tape.take SHARED_SECRET_SIZE, htake32⟩
  have hbv32 : bytesToVector? SHARED_SECRET_SIZE (tape.take SHARED_SECRET_SIZE) = some rand := by
    simp [bytesToVector?, htake32, rand]
  obtain ⟨⟨ct1V, esV, ssV⟩, henc1⟩ := Option.isSome_iff_exists.mp (hK hr.uc.hdr rand hbok.2.1)
  have hencaps : encaps1 K hr.uc.hdr tape =
      Except.ok ((ct1V.toList, esV.toList, ssV.toList), tape.drop SHARED_SECRET_SIZE) := by
    simp [encaps1, hbv32, henc1]
  have hhkdf : (spqrAuthApi F).hkdf_to_vec (List.replicate 32 0#8) ssV.toList
      (sckaKeyInfoPrefix ++ u64ToBeBytes hr.uc.epoch) 32 =
      Except.ok (hkdfToVecUnchecked F (List.replicate 32 0#8) ssV.toList
        (sckaKeyInfoPrefix ++ u64ToBeBytes hr.uc.epoch) 32) :=
    hkdfToVec_of_le F (List.replicate 32 0#8) ssV.toList
      (sckaKeyInfoPrefix ++ u64ToBeBytes hr.uc.epoch) (okmLen := 32) (by decide)
  have hct1_len : ct1V.toList.length = 960 := ct1V.2
  obtain ⟨e0, henc0, hwf0⟩ := st_encNew ct1V.toList (by rw [hct1_len]) (by rw [hct1_len]; decide)
  have henc : expectEncodeBytes spqrPolyApi "v1/chunked/send_ct.rs:131" ct1V.toList =
      Except.ok e0 := by
    simp [expectEncodeBytes, spqrPolyApi, henc0, Except.mapError, Bind.bind, Except.bind,
      liftM, monadLift, MonadLift.monadLift, CryptoVerification.LibsignalSpqrV1.liftSpqrPanic]
  obtain ⟨e1, c1, hnc0, _⟩ := st_encNext ct1V.toList.length e0 hwf0 (by rw [hct1_len]; decide)
  have hnc : spqrPolyApi.next_chunk e0 = Except.ok (e1, c1) := by
    simp [spqrPolyApi, hnc0, Except.mapError]
  dsimp only [States.send,
    CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.HeaderReceived.send_ct1_chunk,
    CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.HeaderReceived.send_ct1]
  rw [hencaps]; dsimp only [Bind.bind, Except.bind]
  rw [hhkdf]; dsimp only [Bind.bind, Except.bind, liftM, monadLift, MonadLift.monadLift,
    CryptoVerification.LibsignalSpqrV1.liftSpqrPanic, spqrAuthApi]
  rw [henc]; dsimp only [Bind.bind, Except.bind]; rw [hnc]; exact ⟨_, _, rfl⟩

/-! ## 3. Single-session supermartingale potential (`pFail`, `sessExtra`, `sessPot`) -/

/-- Conditional SPQR V1 ML-KEM failure probability for a fixed 64-byte keygen seed `s` over
uniform 32-byte encapsulation randomness `m`. -/
@[expose] noncomputable def pFail (K : MlKem) (s : Seed) : ℝ≥0∞ :=
  𝒟[do let m ← ($ᵗ EncRand : ProbComp EncRand); pure (K.honestExchangeFails s m)] {true}

/-- Pending failure potential of a `KemFailTrackState`: `1` once `cand` has latched, `pFail K s`
while an epoch holds a fresh unconsumed keygen seed `.seed s`, and `0` otherwise. -/
@[expose] noncomputable def sessExtra {F : ShaCompress} (K : MlKem)
    (tr : KemFailTrackState F) : ℝ≥0∞ :=
  match tr.cand with
  | some _ => 1
  | none =>
    match tr.c with
    | .seed s => pFail K s
    | _ => 0

/-- Remaining-budget single-session potential `sessExtra K tr + rem * δ`. -/
@[expose] noncomputable def sessPot {F : ShaCompress} (K : MlKem) (δ : ℝ≥0∞)
    (tr : KemFailTrackState F) (rem : ℕ) : ℝ≥0∞ :=
  sessExtra K tr + (rem : ℝ≥0∞) * δ

theorem sessExtra_init (F : ShaCompress) (K : MlKem) (k : BitVec 256) :
    sessExtra K (initKemFailTrack F k) = 0 := rfl

theorem sessExtra_of_cand_isSome {F : ShaCompress} (K : MlKem) {tr : KemFailTrackState F}
    (h : tr.cand.isSome = true) : sessExtra K tr = 1 := by
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp h; simp [sessExtra, hp]

theorem pFail_eq_prEvent (K : MlKem) (s : Seed) :
    pFail K s = Pr{let m ← ($ᵗ EncRand : ProbComp EncRand)}[K.honestExchangeFails s m = true] := by
  unfold pFail; rw [← prEvent_eq_evalDist_singleton, prEvent_bind_pure]

theorem expVal_pFail_coinEquiv_le {K : MlKem} {δ : ℝ≥0∞} (hSpqr : K.CorrectWith δ) :
    expVal ($ᵗ BitVec 512 : ProbComp (BitVec 512)) (fun coins => pFail K (coinEquiv coins)) ≤ δ := by
  let : MeasurableSpace (BitVec 512) := ⊤; let : MeasurableSpace Seed := ⊤
  change ∫⁻ coins, pFail K (coinEquiv coins) ∂𝒟[($ᵗ BitVec 512 : ProbComp (BitVec 512))] ≤ δ
  have hmap :
      ∫⁻ coins, pFail K (coinEquiv coins) ∂𝒟[($ᵗ BitVec 512 : ProbComp (BitVec 512))] =
        ∫⁻ s, pFail K s ∂𝒟[($ᵗ Seed : ProbComp Seed)] := by
    rw [← evalDistEq_map_coinEquiv.evalDist_eq, evalDist_map]
    · exact (MeasureTheory.lintegral_map Measurable.of_discrete Measurable.of_discrete).symm
    · exact Measurable.of_discrete
  rw [hmap]
  have hEq :
      (∫⁻ s, pFail K s ∂𝒟[($ᵗ Seed : ProbComp Seed)]) =
        𝒟[do let seed ← ($ᵗ Seed : ProbComp Seed); let m ← ($ᵗ EncRand : ProbComp EncRand)
             pure (K.honestExchangeFails seed m)] {true} := by
    rw [← prEvent_eq_evalDist_singleton, prEvent_bind_eq_lintegral_of_discrete]
    exact lintegral_congr fun s => by rw [pFail_eq_prEvent, prEvent_bind_pure]
  rw [hEq]; exact hSpqr

theorem expVal_indicator_encRandOf_eq_pFail (K : MlKem) (s : Seed) :
    expVal ($ᵗ BitVec 512 : ProbComp (BitVec 512))
        (fun coins => if K.honestExchangeFails s (encRandOf coins) = true then 1 else 0) =
      pFail K s := by
  let : MeasurableSpace (BitVec 512) := ⊤; let : MeasurableSpace EncRand := ⊤
  change ∫⁻ coins, (if K.honestExchangeFails s (encRandOf coins) = true then (1 : ℝ≥0∞) else 0)
      ∂𝒟[($ᵗ BitVec 512 : ProbComp (BitVec 512))] = pFail K s
  have hind : (fun coins : BitVec 512 =>
      if K.honestExchangeFails s (encRandOf coins) = true then (1 : ℝ≥0∞) else 0) =
      {coins : BitVec 512 | K.honestExchangeFails s (encRandOf coins) = true}.indicator
        (1 : BitVec 512 → ℝ≥0∞) := by
    funext coins; by_cases h : K.honestExchangeFails s (encRandOf coins) = true <;> simp [h]
  rw [hind, MeasureTheory.lintegral_indicator_one MeasurableSet.of_discrete,
    ← prEvent_eq_evalDist_of_discrete, pFail_eq_prEvent]
  simpa only [prEvent_map] using
    evalDistEq_map_encRandOf.prEvent_eq (fun m => K.honestExchangeFails s m = true)

/-- Key 1-step expectation bound: one uniformly-coined SPQR V1 send attempt increases `sessExtra`
by at most `δ` in expectation. -/
theorem expVal_sessExtra_nextTrack_le {F : ShaCompress} {K : MlKem} {δ : ℝ≥0∞}
    (hK : Encaps1Total K) (hSpqr : K.CorrectWith δ)
    (tr : KemFailTrackState F) (hB : TrackBOk tr) (Q : Party) :
    expVal ($ᵗ BitVec 512 : ProbComp (BitVec 512)) (fun coins => sessExtra K (nextTrack F K tr Q coins)) ≤
      sessExtra K tr + δ := by
  have hnext_none : ∀ coins, (stepKemFailSend F K tr Q coins).cand = none →
      sessExtra K (nextTrack F K tr Q coins) =
        match (stepKemFailSend F K tr Q coins).c with | .seed s => pFail K s | _ => 0 := by
    intro coins h0; simp [nextTrack, sessExtra, h0]; rfl
  cases hcand : tr.cand with
  | some p =>
    have hpt : ∀ coins, sessExtra K (nextTrack F K tr Q coins) = 1 := fun coins => by
      have hc : (stepKemFailSend F K tr Q coins).cand = some p := by
        unfold stepKemFailSend; cases (tr.st Q).send K (coinBytes coins) <;> simp [hcand]
      simp [nextTrack, hc, sessExtra]
    rw [expVal_congr _ hpt, expVal_const]; simp [sessExtra, hcand]
  | none =>
    cases hc : tr.c with
    | init =>
      have hle : ∀ coins, sessExtra K (nextTrack F K tr Q coins) ≤ pFail K (coinEquiv coins) := by
        intro coins
        rw [hnext_none coins (by unfold stepKemFailSend; cases (tr.st Q).send K (coinBytes coins) <;> simp [hcand, hc])]
        unfold stepKemFailSend
        cases (tr.st Q).send K (coinBytes coins) with
        | error _ => simp [hc]
        | ok _ =>
          simp only [hc]
          cases hstQ : tr.st Q with
          | keysUnsampled ku => rw [nextCoins_init_coin F coins (.keysUnsampled ku) ⟨ku, rfl⟩]
          | _ => simp [nextCoins]
      exact (expVal_mono _ hle).trans ((expVal_pFail_coinEquiv_le hSpqr).trans
        (le_of_eq (by simp [sessExtra, hcand, hc])))
    | both s r =>
      have hpt : ∀ coins, sessExtra K (nextTrack F K tr Q coins) = 0 := fun coins => by
        rw [hnext_none coins (by unfold stepKemFailSend; cases (tr.st Q).send K (coinBytes coins) <;> simp [hcand, hc])]
        unfold stepKemFailSend; cases (tr.st Q).send K (coinBytes coins) <;> simp [hc, nextCoins]
      rw [expVal_congr _ hpt, expVal_const]; exact bot_le
    | seed s =>
      by_cases hdraw : (ekSide tr.e != kemBraidParty Q) = true ∧ ∃ hr, tr.st Q = .headerReceived hr
      · rcases hdraw with ⟨hek, hr, hstQ⟩
        have hpt : ∀ coins, sessExtra K (nextTrack F K tr Q coins) =
            if K.honestExchangeFails s (encRandOf coins) = true then 1 else 0 := by
          intro coins
          obtain ⟨out, tape', hsend⟩ := headerReceived_send_ok hK hr (hstQ ▸ hB Q) (coinBytes coins)
            (by rw [coinBytes_length])
          rw [← hstQ] at hsend
          by_cases hf : K.honestExchangeFails s (encRandOf coins) = true
          · have hcand' : (stepKemFailSend F K tr Q coins).cand = some (s, encRandOf coins) := by
              unfold stepKemFailSend; rw [hsend]; simp [hcand, hek, hc, hstQ, hf]
            simp [nextTrack, hcand', sessExtra, hf]
          · rw [hnext_none coins (by unfold stepKemFailSend; rw [hsend]; simp [hcand, hek, hc, hstQ, hf])]
            unfold stepKemFailSend; rw [hsend]
            simp [hc, hstQ, hf, nextCoins_seed_coin F s coins (.headerReceived hr) ⟨hr, rfl⟩]
        rw [expVal_congr _ hpt, expVal_indicator_encRandOf_eq_pFail K s]; simp [sessExtra, hcand, hc]
      · have hle : ∀ coins, sessExtra K (nextTrack F K tr Q coins) ≤ pFail K s := by
          intro coins
          have hcand' : (stepKemFailSend F K tr Q coins).cand = none := by
            unfold stepKemFailSend
            cases (tr.st Q).send K (coinBytes coins) <;>
              · simp only [hcand, hc]
                by_cases hek : (ekSide tr.e != kemBraidParty Q) = true
                · simp only [hek, ↓reduceIte]
                  cases hstQ : tr.st Q with
                  | headerReceived hr => exact absurd ⟨hek, hr, hstQ⟩ hdraw
                  | _ => rfl
                · simp [hek]
          rw [hnext_none coins hcand']; unfold stepKemFailSend
          cases (tr.st Q).send K (coinBytes coins) with
          | error _ => simp [hc]
          | ok _ =>
            simp only [hc]
            cases hstQ : tr.st Q with
            | headerReceived hr =>
              rw [nextCoins_seed_coin F s coins (.headerReceived hr) ⟨hr, rfl⟩]; exact bot_le
            | _ => simp [nextCoins]
        exact (expVal_mono _ hle).trans ((le_of_eq (expVal_const _ _)).trans
          (by simp [sessExtra, hcand, hc]))

/-- `stepKemFailDeliver` never increases `sessExtra` (it preserves `cand` and only ever resets
`.both → .init`, both of which have `sessExtra = 0`). -/
theorem sessExtra_stepKemFailDeliver_le {F : ShaCompress} (K : MlKem)
    (tr : KemFailTrackState F) (Q : Party) (j : ℕ) :
    sessExtra K (stepKemFailDeliver F K tr Q j) ≤ sessExtra K tr := by
  unfold stepKemFailDeliver
  cases hget : tr.sentB[j]? with
  | none => exact le_rfl
  | some p =>
    rcases p with ⟨m, _⟩; dsimp only
    cases hrecv : (tr.st Q).recv K m with
    | error _ => exact le_rfl
    | ok out =>
      dsimp only; split_ifs
      · cases hc : tr.c with
        | init => simp [sessExtra, hc]
        | seed s => simp [sessExtra, hc]
        | both s r => cases hcand : tr.cand <;> simp [sessExtra, hc, hcand]
      · cases hcand : tr.cand <;> cases hc : tr.c <;> simp [sessExtra, hcand, hc]

/-! ## 4. Single-session supermartingale bound on `gameRTrackHalted` -/

private theorem sessPot_le_succ {F : ShaCompress} (K : MlKem) (δ : ℝ≥0∞)
    (tr : KemFailTrackState F) (rem : ℕ) :
    sessPot K δ tr rem ≤ sessPot K δ tr (rem + 1) := by
  unfold sessPot; push_cast; ring_nf; exact le_add_right le_rfl

private theorem constTrack_supermartingale {α β γ : Type} {F : ShaCompress} {K : MlKem} {δ : ℝ≥0∞}
    (c : ProbComp α) (f : α → β) (tr : KemFailTrackState F) (hw : γ) (hB : TrackBOk tr) (rem : ℕ) :
    (∀ z ∈ support (c >>= fun a => pure (f a, (tr, hw))), TrackBOk z.2.1) ∧
    expVal (c >>= fun a => pure (f a, (tr, hw))) (fun z => sessPot K δ z.2.1 rem) ≤
      sessPot K δ tr (rem + 1) := by
  refine ⟨fun z hz => by supp_solve, ?_⟩
  rw [expVal_bind]; simp_rw [expVal_pure]; rw [expVal_const]; exact sessPot_le_succ K δ tr rem

private theorem pureTrack_supermartingale {β γ : Type} {F : ShaCompress} {K : MlKem} {δ : ℝ≥0∞}
    (b : β) (tr : KemFailTrackState F) (hw : γ) (hB : TrackBOk tr) (rem : ℕ) :
    (∀ z ∈ support (pure (b, (tr, hw)) : ProbComp (β × KemFailTrackState F × γ)), TrackBOk z.2.1) ∧
    expVal (pure (b, (tr, hw)) : ProbComp (β × KemFailTrackState F × γ))
        (fun z => sessPot K δ z.2.1 rem) ≤
      sessPot K δ tr (rem + 1) :=
  ⟨fun _ _ => by supp_solve, by rw [expVal_pure]; exact sessPot_le_succ K δ tr rem⟩

private theorem sendBody_supermartingale {Key St Msg RCoins C : Type}
    {F : ShaCompress} {K : MlKem} {δ : ℝ≥0∞}
    (coinDist : ProbComp (BitVec 512))
    (sm : SMSchemeR Key St Msg (BitVec 512) RCoins C)
    (Δ : ℕ) (P : Party) (gs s₁ : GameState St Msg C) (m : Msg) (isChal : Bool)
    (tr : KemFailTrackState F) (hw : List (C × Party)) (hB : TrackBOk tr) (rem : ℕ)
    (hcoin : expVal coinDist (fun coins => sessExtra K (nextTrack F K tr P coins)) ≤
      sessExtra K tr + δ) :
    let step (coins : BitVec 512) :
        StateT (GameState St Msg C) (StateT (KemFailSessionTrack F C) ProbComp) (Option C) := do
      let (tr0, honestWires) ← StateT.lift get
      let tr' := stepKemFailSend F K tr0 P coins
      if tr'.cand.isSome then
        StateT.lift (set ({ tr0 with cand := tr'.cand }, honestWires)); return none
      else
        let out := sm.send (s₁.st P) m coins
        set (s₁.record Δ P out.1 ⟨⟨P, s₁.epoch P, s₁.idx P + 1⟩, m, out.2⟩ isChal)
        StateT.lift (set (tr', (out.2, P) :: honestWires)); return some out.2
    let comp := coinDist >>= fun coins => ((step coins).run gs).run (tr, hw)
    (∀ z ∈ support comp, TrackBOk z.2.1) ∧
    expVal comp (fun z => sessPot K δ z.2.1 rem) ≤ sessPot K δ tr (rem + 1) := by
  intro step comp
  have hEq : ∀ coins, ((step coins).run gs).run (tr, hw) =
      if (stepKemFailSend F K tr P coins).cand.isSome = true then
        pure ((none, gs), ({ tr with cand := (stepKemFailSend F K tr P coins).cand }, hw))
      else
        let out := sm.send (s₁.st P) m coins
        pure ((some out.2, s₁.record Δ P out.1 ⟨⟨P, s₁.epoch P, s₁.idx P + 1⟩, m, out.2⟩ isChal),
          (stepKemFailSend F K tr P coins, (out.2, P) :: hw)) := fun coins => by
    cases hc : (stepKemFailSend F K tr P coins).cand.isSome <;>
      simp [step, hc, StateT.run_bind, StateT.run_lift, StateT.run_get, StateT.run_set]
  dsimp only [comp]; simp_rw [hEq]
  refine ⟨fun z hz => ?_, ?_⟩
  · supp_norm; rename_i coins _ _
    have hstep := trackBOk_stepKemFailSend (K := K) hB P coins
    cases hc : (stepKemFailSend F K tr P coins).cand.isSome <;> supp_solve [hc]
  · rw [expVal_bind]
    have hpt : ∀ coins, expVal
        (if (stepKemFailSend F K tr P coins).cand.isSome = true then
          pure ((none, gs), ({ tr with cand := (stepKemFailSend F K tr P coins).cand }, hw))
        else
          let out := sm.send (s₁.st P) m coins
          pure ((some out.2, s₁.record Δ P out.1 ⟨⟨P, s₁.epoch P, s₁.idx P + 1⟩, m, out.2⟩ isChal),
            (stepKemFailSend F K tr P coins, (out.2, P) :: hw)))
        (fun z => sessPot K δ z.2.1 rem) =
        sessExtra K (nextTrack F K tr P coins) + (rem : ℝ≥0∞) * δ := fun coins => by
      cases hc : (stepKemFailSend F K tr P coins).cand.isSome <;>
        simp [hc, expVal_pure, sessPot, nextTrack]
    rw [expVal_congr _ hpt, expVal_add_const]
    calc expVal coinDist (fun coins => sessExtra K (nextTrack F K tr P coins)) + (rem : ℝ≥0∞) * δ
        ≤ (sessExtra K tr + δ) + (rem : ℝ≥0∞) * δ := add_le_add hcoin le_rfl
      _ = sessPot K δ tr (rem + 1) := by unfold sessPot; push_cast; ring

private def deliverNextTrack {Msg C : Type} [DecidableEq C]
    (F : ShaCompress) (K : MlKem) (Q : Party) (w : C)
    (tr : KemFailTrackState F) (hw : List (C × Party)) (res : Option (RecvResult Msg)) :
    KemFailSessionTrack F C :=
  match res, hw.reverse.findIdx? (fun wp => wp.1 == w && wp.2 == Q.other) with
  | some (.accepted _ _ _), some j => (stepKemFailDeliver F K tr Q j, hw)
  | _, _ => (tr, hw)

private theorem deliverRTrackHalted_run_eq {Key St Msg RCoins C : Type}
    [DecidableEq Msg] [DecidableEq C] [SampleableType RCoins]
    (F : ShaCompress) (K : MlKem) (sm : SMSchemeR Key St Msg (BitVec 512) RCoins C)
    (cfg : ConfigR St Msg C) (Q : Party) (w : C)
    (gs : GameState St Msg C) (tr : KemFailTrackState F) (hw : List (C × Party)) :
    (((deliverRTrackHalted F K sm cfg (Q, w)).run gs).run (tr, hw)) =
      ((deliverR sm cfg (Q, w)).run gs >>= fun a => pure (a, deliverNextTrack F K Q w tr hw a.1)) := by
  unfold deliverRTrackHalted deliverNextTrack
  simp only [StateT.run_bind, StateT.run_lift, StateT.run_get, liftStateT_run_state, pure_bind, bind_assoc]
  congr 1; funext ⟨res, gs'⟩
  cases res with
  | none => simp
  | some rr =>
    cases rr with
    | rejected => simp
    | accepted _ _ _ =>
      cases hw.reverse.findIdx? (fun wp => wp.1 == w && wp.2 == Q.other) <;> simp [StateT.run_lift]

private theorem step_deliverRTrackHalted_supermartingale
    {Key St Msg RCoins C : Type} [DecidableEq Msg] [DecidableEq C] [SampleableType RCoins]
    {F : ShaCompress} {K : MlKem} {δ : ℝ≥0∞}
    (sm : SMSchemeR Key St Msg (BitVec 512) RCoins C) (cfg : ConfigR St Msg C) (Q : Party) (w : C)
    (gs : GameState St Msg C) (tr : KemFailTrackState F) (hw : List (C × Party))
    (hB : TrackBOk tr) (rem : ℕ) :
    (∀ z ∈ support (((deliverRTrackHalted F K sm cfg (Q, w)).run gs).run (tr, hw)), TrackBOk z.2.1) ∧
    expVal (((deliverRTrackHalted F K sm cfg (Q, w)).run gs).run (tr, hw))
        (fun z => sessPot K δ z.2.1 rem) ≤
      sessPot K δ tr (rem + 1) := by
  have hPair : ∀ res : Option (RecvResult Msg),
      TrackBOk (deliverNextTrack F K Q w tr hw res).1 ∧
      sessPot K δ (deliverNextTrack F K Q w tr hw res).1 rem ≤ sessPot K δ tr (rem + 1) := by
    intro res; unfold deliverNextTrack
    cases res with
    | none => exact ⟨hB, sessPot_le_succ K δ tr rem⟩
    | some rr =>
      cases rr with
      | rejected => exact ⟨hB, sessPot_le_succ K δ tr rem⟩
      | accepted _ _ _ =>
        cases hw.reverse.findIdx? (fun wp => wp.1 == w && wp.2 == Q.other) with
        | none => exact ⟨hB, sessPot_le_succ K δ tr rem⟩
        | some j =>
          exact ⟨trackBOk_stepKemFailDeliver hB Q j,
            (add_le_add (sessExtra_stepKemFailDeliver_le K tr Q j) le_rfl).trans
              (sessPot_le_succ K δ tr rem)⟩
  rw [deliverRTrackHalted_run_eq]
  refine ⟨fun z hz => by supp_norm; exact (hPair _).1, ?_⟩
  rw [expVal_bind]; simp_rw [expVal_pure]
  exact (expVal_mono _ fun ⟨res, _⟩ => (hPair res).2).trans (le_of_eq (expVal_const _ _))

private theorem sendGuard_supermartingale {St Msg C : Type}
    {F : ShaCompress} {K : MlKem} {δ : ℝ≥0∞}
    (Δ qep : ℕ) (cfg : ConfigR St Msg C) (P : Party)
    (gs : GameState St Msg C) (tr : KemFailTrackState F) (hw : List (C × Party))
    (hB : TrackBOk tr) (rem : ℕ)
    (k : GameState St Msg C → GameState St Msg C → BitVec 512 × Bool →
      StateT (GameState St Msg C) (StateT (KemFailSessionTrack F C) ProbComp) (Option C))
    (hk : ∀ (coinDist : ProbComp (BitVec 512)) (s₁ : GameState St Msg C),
      (expVal coinDist (fun coins => sessExtra K (nextTrack F K tr P coins)) ≤ sessExtra K tr + δ) →
      (∀ z ∈ support (coinDist >>= fun coins => ((k gs s₁ (coins, false)).run gs).run (tr, hw)), TrackBOk z.2.1) ∧
      expVal (coinDist >>= fun coins => ((k gs s₁ (coins, false)).run gs).run (tr, hw))
          (fun z => sessPot K δ z.2.1 rem) ≤
        sessPot K δ tr (rem + 1))
    (hK : Encaps1Total K) (hSpqr : K.CorrectWith δ) :
    let comp : ProbComp ((Option C × GameState St Msg C) × KemFailSessionTrack F C) :=
      ((do
        let s ← get
        if !(cfg.sendOK s P) then return none
        if s.win then return none
        let cb ← StateT.lift (liftM (samIfNec (none : Option (BitVec 512))))
        match s.epMgmt Δ qep P cb.2 with
        | none => return none
        | some s₁ => k s s₁ cb :
          StateT (GameState St Msg C) (StateT (KemFailSessionTrack F C) ProbComp) (Option C)).run gs).run (tr, hw)
    (∀ z ∈ support comp, TrackBOk z.2.1) ∧
    expVal comp (fun z => sessPot K δ z.2.1 rem) ≤ sessPot K δ tr (rem + 1) := by
  dsimp only; simp only [StateT.run_bind, StateT.run_get, pure_bind]
  cases cfg.sendOK gs P <;>
    simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_pure]
  · exact pureTrack_supermartingale (none, gs) tr hw hB rem
  · cases gs.win <;> simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_pure]
    · simp only [samIfNec, StateT.run_bind, StateT.run_lift, liftM_state_run, bind_assoc, pure_bind]
      have hcoin := expVal_sessExtra_nextTrack_le (δ := δ) hK hSpqr tr hB P
      generalize ($ᵗ BitVec 512 : ProbComp (BitVec 512)) = coinDist at hcoin ⊢
      cases gs.epMgmt Δ qep P false with
      | none =>
        simp only [StateT.run_pure]
        exact constTrack_supermartingale coinDist (fun _ => (none, gs)) tr hw hB rem
      | some s₁ => exact hk coinDist s₁ hcoin
    · exact pureTrack_supermartingale (none, gs) tr hw hB rem

private theorem step_oracleImplRTrackHalted_supermartingale
    {Key St Msg RCoins C : Type} [DecidableEq Msg] [DecidableEq C] [SampleableType RCoins]
    {F : ShaCompress} {K : MlKem} {δ : ℝ≥0∞}
    (hK : Encaps1Total K) (hSpqr : K.CorrectWith δ)
    (sm : SMSchemeR Key St Msg (BitVec 512) RCoins C) (Δ qep : ℕ) (cfg : ConfigR St Msg C)
    (q : (spec St Msg (BitVec 512) C).Domain) (hq : smSpecChoosesCoins q = false)
    (gs : GameState St Msg C) (stTrack : KemFailSessionTrack F C) (hB : TrackBOk stTrack.1) (rem : ℕ) :
    (∀ z ∈ support (((oracleImplRTrackHalted F K sm Δ qep cfg q).run gs).run stTrack),
        TrackBOk z.2.1) ∧
    expVal (((oracleImplRTrackHalted F K sm Δ qep cfg q).run gs).run stTrack)
        (fun z => sessPot K δ z.2.1 rem) ≤
      sessPot K δ stTrack.1 (rem + 1) := by
  rcases stTrack with ⟨tr, hw⟩
  rcases q with (((⟨P, m, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨Q, w⟩) | ⟨Q, w⟩) | P
  · cases r with
    | some _ => simp [smSpecChoosesCoins] at hq
    | none =>
      change (∀ z ∈ support (((transmitRTrackHalted F K sm Δ qep cfg (P, m, none)).run gs).run (tr, hw)),
          TrackBOk z.2.1) ∧
        expVal (((transmitRTrackHalted F K sm Δ qep cfg (P, m, none)).run gs).run (tr, hw))
          (fun z => sessPot K δ z.2.1 rem) ≤ sessPot K δ tr (rem + 1)
      unfold transmitRTrackHalted; dsimp only
      exact sendGuard_supermartingale Δ qep cfg P gs tr hw hB rem _
        (fun coinDist s₁ hcoin => sendBody_supermartingale coinDist sm Δ P gs s₁ m false tr hw hB rem hcoin)
        hK hSpqr
  · cases r with
    | some _ => simp [smSpecChoosesCoins] at hq
    | none =>
      change (∀ z ∈ support (((challRTrackHalted F K sm Δ qep cfg (P, m₀, m₁, none)).run gs).run (tr, hw)),
          TrackBOk z.2.1) ∧
        expVal (((challRTrackHalted F K sm Δ qep cfg (P, m₀, m₁, none)).run gs).run (tr, hw))
          (fun z => sessPot K δ z.2.1 rem) ≤ sessPot K δ tr (rem + 1)
      unfold challRTrackHalted; dsimp only
      refine sendGuard_supermartingale Δ qep cfg P gs tr hw hB rem _ (fun coinDist s₁ hcoin => ?_) hK hSpqr
      cases (!(s₁.safeCh Δ P) || !(cfg.base.challAllowedIn (s₁.epoch P))) <;>
        simp only [Bool.false_eq_true, ↓reduceIte]
      · exact sendBody_supermartingale coinDist sm Δ P gs s₁
          ((cfg.base.challMsg (s₁.epoch P)).getD (if gs.b then m₁ else m₀)) true tr hw hB rem hcoin
      · simp only [StateT.run_pure]
        exact constTrack_supermartingale coinDist (fun _ => (none, gs)) tr hw hB rem
  · exact step_deliverRTrackHalted_supermartingale sm cfg Q w gs tr hw hB rem
  · exact constTrack_supermartingale ((injectR sm Δ qep cfg (Q, w)).run gs) id tr hw hB rem
  · exact constTrack_supermartingale ((corrR cfg P).run gs) id tr hw hB rem

private theorem expVal_sessExtra_simulateQ_le
    {Key St Msg RCoins C α : Type} [DecidableEq Msg] [DecidableEq C] [SampleableType RCoins]
    {F : ShaCompress} {K : MlKem} {δ : ℝ≥0∞}
    (hK : Encaps1Total K) (hSpqr : K.CorrectWith δ)
    (sm : SMSchemeR Key St Msg (BitVec 512) RCoins C) (Δ qep : ℕ) (cfg : ConfigR St Msg C)
    (oa : OracleComp (unifSpec + spec St Msg (BitVec 512) C) α) {q : ℕ}
    (hMQ : oa.IsQueryBoundP (· matches .inr _) q)
    (hHC : oa.IsQueryBoundP (fun t => smChoosesCoins (St := St) t = true) 0)
    (gs : GameState St Msg C) (stTrack : KemFailSessionTrack F C) (hB : TrackBOk stTrack.1) :
    let impl := (QueryImpl.ofLift unifSpec ProbComp).liftTarget
        (StateT (GameState St Msg C) (StateT (KemFailSessionTrack F C) ProbComp)) +
      oracleImplRTrackHalted F K sm Δ qep cfg
    expVal (((simulateQ impl oa).run gs).run stTrack) (fun z => sessExtra K z.2.1) ≤
      sessPot K δ stTrack.1 q := by
  intro impl
  induction oa using OracleComp.inductionOn generalizing q gs stTrack with
  | pure a =>
    simp only [simulateQ_pure, StateT.run_pure, expVal_pure]; unfold sessPot; exact le_add_right le_rfl
  | query_bind t cont ih =>
    rw [isQueryBoundP_query_bind_iff] at hMQ hHC
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, StateT.run_bind]
    have ht_no : smChoosesCoins (St := St) t = false :=
      hHC.1.elim Bool.eq_false_iff.mpr fun hpos => absurd hpos (by omega)
    have hHC_cont : ∀ u, (cont u).IsQueryBoundP (fun x => smChoosesCoins (St := St) x = true) 0 :=
      fun u => by simpa [ht_no] using hHC.2 u
    cases t with
    | inl u =>
      have hrun_u : ((impl (.inl u)).run gs).run stTrack =
          ((query (spec := unifSpec) u : ProbComp (Fin (u + 1))) >>= fun v => pure ((v, gs), stTrack)) := rfl
      rw [hrun_u, bind_assoc]; simp only [pure_bind]; rw [expVal_bind]
      exact (expVal_mono _ fun v => ih v (by simpa using hMQ.2 v) (hHC_cont v) gs stTrack hB).trans
        (le_of_eq (expVal_const _ _))
    | inr sq =>
      obtain ⟨rem, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (hMQ.1.resolve_left (by simp)))
      have hStep := step_oracleImplRTrackHalted_supermartingale hK hSpqr sm Δ qep cfg sq ht_no
        gs stTrack hB rem
      rw [expVal_bind]
      exact (expVal_mono_of_support _ fun z hz =>
        ih z.1.1 (by simpa using hMQ.2 z.1.1) (hHC_cont z.1.1) z.1.2 z.2 (hStep.1 z hz)).trans hStep.2

/-- Under `MakesAtMostQueries A q`, `SMHonestSendCoins A`, `Encaps1Total K`, and `K.CorrectWith δ`,
the SPQR V1 ML-KEM halt event in `gameRTrackHalted` has probability at most `q * δ`. -/
theorem prEvent_gameRTrackHalted_cand_le {Key St Msg RCoins C : Type}
    [DecidableEq Msg] [DecidableEq C] [SampleableType Key] [SampleableType RCoins]
    (pqrOf : Key → BitVec 256) (F : ShaCompress) (K : MlKem) {δ : ℝ≥0∞}
    (hK : Encaps1Total K) (hSpqr : K.CorrectWith δ)
    (sm : SMSchemeR Key St Msg (BitVec 512) RCoins C) (Δ qep : ℕ) (cfg : ConfigR St Msg C)
    (A : Adversary St Msg (BitVec 512) C) {q : ℕ}
    (hMQ : MakesAtMostQueries A q) (hHC : SMHonestSendCoins A) :
    Pr{let z ← gameRTrackHalted pqrOf F K sm Δ qep cfg A}[z.2.1.cand.isSome = true] ≤
      (q : ℝ≥0∞) * δ := by
  have hMQ' : A.IsQueryBoundP (· matches .inr _) q := by
    unfold MakesAtMostQueries at hMQ; convert hMQ using 2; rename_i x; cases x <;> rfl
  unfold gameRTrackHalted; rw [prEvent_bind_eq_expVal]
  refine (expVal_mono _ fun b => ?_).trans (le_of_eq (expVal_const _ _))
  rw [prEvent_bind_eq_expVal]
  refine (expVal_mono _ fun k => ?_).trans (le_of_eq (expVal_const _ _))
  rw [prEvent_bind_pure]
  refine (prEvent_le_expVal _ _ (fun z => sessExtra K z.2.1)
    fun z hc => by rw [sessExtra_of_cand_isSome K hc]).trans ?_
  exact (expVal_sessExtra_simulateQ_le hK hSpqr sm Δ qep cfg A hMQ' hHC
    (initState sm.sendPart k b) (initKemFailTrack F (pqrOf k), [])
    (trackBOk_init F (pqrOf k))).trans (le_of_eq (by simp [sessPot, sessExtra_init]))

/-! ## 5. Direct coupling `SM.gameR` ↔ `gameRTrackHalted` (no `KemFailBad`) -/

/-- Direct coupling: `boolDist (gameR ...) (Prod.fst <$> gameRTrackHalted ...) ≤ Pr[cand.isSome]`. -/
theorem boolDist_gameR_trackHalted_le {Key St Msg RCoins C : Type}
    [DecidableEq Msg] [DecidableEq C] [SampleableType Key] [SampleableType RCoins]
    (pqrOf : Key → BitVec 256) (F : ShaCompress) (K : MlKem)
    (sm : SMSchemeR Key St Msg (BitVec 512) RCoins C)
    (Δ qep : ℕ) (cfg : ConfigR St Msg C) (A : Adversary St Msg (BitVec 512) C) :
    (𝒟[gameR sm Δ qep cfg A]).boolDist (𝒟[Prod.fst <$> gameRTrackHalted pqrOf F K sm Δ qep cfg A]) ≤
      Pr{let z ← gameRTrackHalted pqrOf F K sm Δ qep cfg A}[z.2.1.cand.isSome = true] := by
  rw [Measure.boolDist_comm]
  exact boolDist_fst_le_prEvent_of_good_le
    (gameRTrackHalted pqrOf F K sm Δ qep cfg A) (gameR sm Δ qep cfg A)
    (fun z => z.2.1.cand.isSome = true) (trackHalted_good_le_gameR pqrOf F K sm Δ qep cfg A)

/-- **Single-session honest-send-coins ML-KEM failure bound (`SM.gameR` → `gameRTrackHalted`):**
eliminates `sessionKemFailProb` completely in favor of `2 * q * δ_spqr`. -/
theorem boolBias_gameR_le_trackHalted_add_two_mul_q_mul_delta
    {Key St Msg RCoins C : Type}
    [DecidableEq Msg] [DecidableEq C] [SampleableType Key] [SampleableType RCoins]
    (pqrOf : Key → BitVec 256) (F : ShaCompress) (K : MlKem) {δ : ℝ≥0∞}
    (hK : Encaps1Total K) (hSpqr : K.CorrectWith δ)
    (sm : SMSchemeR Key St Msg (BitVec 512) RCoins C)
    (Δ qep : ℕ) (cfg : ConfigR St Msg C)
    (A : Adversary St Msg (BitVec 512) C) {q : ℕ}
    (hMQ : MakesAtMostQueries A q) (hHC : SMHonestSendCoins A) :
    𝒟[gameR sm Δ qep cfg A].boolBias ≤
      𝒟[Prod.fst <$> gameRTrackHalted pqrOf F K sm Δ qep cfg A].boolBias +
        2 * ((q : ℝ≥0∞) * δ) :=
  boolBias_le_add_two_mul_of_boolDist_le _ _ _
    ((boolDist_gameR_trackHalted_le pqrOf F K sm Δ qep cfg A).trans
      (prEvent_gameRTrackHalted_cand_le pqrOf F K hK hSpqr sm Δ qep cfg A hMQ hHC))

/-- **Mixed-parameter single-session honest-send-coins ML-KEM failure bound:**
drops `sessionKemFailProb` on `oa`-mixed `SM.gameR` sessions in favor of `2 * (q * δ)`. -/
theorem boolBias_session_le_trackHalted_add_two_mul_q_mul_delta
    {Pt : Type} [DecidableEq Pt] (C : Crypto) (K : MlKem) {δ : ℝ≥0∞}
    (hK : Encaps1Total K) (hSpqr : K.CorrectWith δ)
    (ℓ : ℕ) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (qep q : ℕ)
    {α : Type} (oa : ProbComp α) (ida idb : α → IdentityKey) (s : α → BitVec 256)
    (A : α → Adversary (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
    (hMQ : ∀ o ∈ support oa, MakesAtMostQueries (A o) q)
    (hHC : ∀ o ∈ support oa, SMHonestSendCoins (A o)) :
    𝒟[oa >>= fun o =>
        gameR
          (sessionSchemeFixedSpk
            (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) (ida o) (idb o))
            ℓ (s o))
          3 qep (configRefuseEarlyBobCorr decT encT) (A o)].boolBias ≤
      𝒟[oa >>= fun o =>
          Prod.fst <$> gameRTrackHalted (fun k : SampledSessionKey => k.2.2) C.F K
            (sessionSchemeFixedSpk
              (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) (ida o) (idb o))
              ℓ (s o))
            3 qep (configRefuseEarlyBobCorr decT encT) (A o)].boolBias +
        2 * ((q : ℝ≥0∞) * δ) := by
  let sm o := sessionSchemeFixedSpk
    (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) (ida o) (idb o)) ℓ (s o)
  let cfg : ConfigR (GhostState Bytes) (Plain ℓ) Bytes := configRefuseEarlyBobCorr decT encT
  let expH := oa >>= fun o =>
    gameRTrackHalted (fun k : SampledSessionKey => k.2.2) C.F K (sm o) 3 qep cfg (A o)
  let expR := oa >>= fun o => gameR (sm o) 3 qep cfg (A o)
  have hfst : Prod.fst <$> expH =
      (oa >>= fun o => Prod.fst <$>
        gameRTrackHalted (fun k : SampledSessionKey => k.2.2) C.F K (sm o) 3 qep cfg (A o)) := by
    simp [expH, map_eq_bind_pure_comp, bind_assoc]
  have hbad : Pr{let z ← expH}[z.2.1.cand.isSome = true] ≤ (q : ℝ≥0∞) * δ := by
    dsimp only [expH]; rw [prEvent_bind_eq_expVal]
    exact (expVal_mono_of_support oa fun o ho =>
      prEvent_gameRTrackHalted_cand_le (fun k : SampledSessionKey => k.2.2) C.F K hK hSpqr _
        3 qep _ (A o) (hMQ o ho) (hHC o ho)).trans (le_of_eq (expVal_const _ _))
  have hdist : (𝒟[expR]).boolDist (𝒟[Prod.fst <$> expH]) ≤ (q : ℝ≥0∞) * δ := by
    rw [Measure.boolDist_comm]
    refine (boolDist_fst_le_prEvent_of_good_le expH expR (fun z => z.2.1.cand.isSome = true)
      fun b => ?_).trans hbad
    dsimp only [expH, expR]; rw [prEvent_bind_eq_expVal, prEvent_bind_eq_expVal]
    exact expVal_mono oa fun o => trackHalted_good_le_gameR _ C.F K _ 3 qep _ (A o) b
  change (𝒟[expR]).boolBias ≤
    (𝒟[oa >>= fun o => Prod.fst <$>
      gameRTrackHalted (fun k : SampledSessionKey => k.2.2) C.F K (sm o) 3 qep cfg (A o)]).boolBias + _
  rw [← hfst]
  exact boolBias_le_add_two_mul_of_boolDist_le _ _ _ hdist

end Computational.Proofs.SpecLemmas.Session.HonestCoinsKemFailBound
