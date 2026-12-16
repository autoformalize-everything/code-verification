/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Hndl.CompCli.Defs
public import Computational.Proofs.LibsignalCli.HeadlineSession -- proof-setup: allow-public-import
public import Computational.Proofs.CryptoGames.SM.Theorem12.Stage2Defs -- proof-setup: allow-public-import privAllGame, redFSPrivUni, redFSPrivUniCoin appear in public signature
import Computational.Proofs.CryptoGames.CKA.DHProof
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.ProstCodec.PrivRedQueries
import Computational.Proofs.CryptoGames.SM.BucketAuthBridge
import Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuth
import Computational.Proofs.CryptoGames.SM.Theorem8.Stage2Bucket
import Computational.Proofs.CryptoGames.SM.Theorem12
import Computational.Proofs.CryptoGames.SM.Theorem12.Lemma13
import Computational.Proofs.CryptoGames.SM.Theorem12.Lemma14
import Computational.Proofs.CryptoGames.SM.Theorem12.Lemma15
import Computational.Proofs.CryptoGames.SM.Theorem12.Stage2L13USend
import Computational.Proofs.CryptoGames.SM.Theorem12.Stage2L14U
import Computational.Proofs.CryptoGames.SM.Theorem12.Stage2L15Uni
import Computational.Proofs.CryptoGames.SM.Theorem6Libsignal
import Computational.Proofs.E2E.Fig8Stage2MixHelpers
import Computational.Proofs.E2E.HeadlineComposed
import Computational.Proofs.E2E.RefuseCorrB0Core
import Computational.Proofs.E2E.SignedFig8
import Computational.Proofs.Fig8SchemeBridge
import Computational.Proofs.Game.PromotedCostedReds.SimFig8HaltedEval
import Computational.Proofs.SessionCostedDF
import Computational.Proofs.SessionCostedDFStage2Auth
import Computational.Proofs.SessionCostedDFStage2Priv
import Computational.Proofs.SessionCostedHalt
import Computational.Proofs.SessionCostedFig8.BucketPRNGSwap
import Computational.Proofs.SessionCostedFig8.BundlesEval
import Computational.Proofs.SessionCostedFig8.QuerySubsumes
import Computational.Proofs.SessionCostedFig8.RedFSUniSafePost
import VCVio.EvalDist.Monad.Basic

/-!
# Zero-DDH Forward-Secrecy Single-Session Confidentiality

Proves that when session state corruption (`corr-P`) is permitted with Forward Secrecy
(`SmFsGuarded false A` — allowing arbitrary real `corr-P` queries returning party state `some st`,
and permanently locking out subsequent non-`corr` SM queries once `corr = true`, modeling FS-only
lockout while zero-DDH SPQR ML-KEM-768 epoch healing is proved standalone in
`Hndl/Spqr/AdapterSeam.lean`), the tracker-halted single-session Double Ratchet + SPQR V1 game satisfies a
**zero-DDH / zero-CKA** security bound (`boolBias_gameRTrackHalted_hndl_le` and
`sessionHndlAdvantageBound_le_scalar`):
1. `cka_advantage_zero_eq_zero`: `CKA.advantage cka Δ 0 B = 0` unconditionally, because at
   `tStar = 0` the CKA challenge oracle `challImpl` checks `s.epoch P + 1 != 0` (always `true`)
   and never depends on the challenge bit `s.b`.
2. `hiddenSaltGameTrackHalted_eq_zero_of_smFsGuarded`: under `SmFsGuarded false`,
   `corr = false → sC.base.mir.tL = none` (`safeInj 3 = true`) and `corr-P` (`simCorrC`) never
   calls `probeHook.probe`, so `gh.2 = false` is invariant and the entire `DeliverForge` /
   hidden-salt term vanishes identically (`= 0`).
3. `bucketAuthGame_some_eq_zero_of_smFsGuarded` & `theorem12_stage2_mix_fsGuarded`: under
   `SmFsGuarded false`, `corr-P` is refused once `s.win = true` (so any winning injection precedes
   corruption and has `leaks = []`, collapsing `bucketAuthGame` to `tL = none`), and in privacy
   at epoch `t`, any trace with `canon t s ≠ none` corrupted while `max (epoch .A) (epoch .B) < t`
   before the challenge bit `s.b` was ever read (collapsing `privAllGame` and `redCKAPrivUUniAll`
   to `tL = none` by `b ↦ !b` symmetry), eliminating every `CKA.advantage` term via
   `cka_advantage_zero_eq_zero`.
-/

public section

set_option autoImplicit false

open scoped ENNReal BigOperators
open MeasureTheory (Measure)
open OracleComp OracleSpec

open Computational.Proofs.Hndl.CompCli.Defs (FsAuthRedsInClasses FsMixRedsInClasses
  SessHndlAdvClasses SessHndlInSecValues SessHndlPrimitiveBounds SessHndlRedsInClasses
  SmFsGuarded SmNoCorr fig8AuthHndlScalarBound fig8MixHndlAuthV1 fig8MixHndlPrivV1
  fig8PrivHndlScalarBound fsPrivScalarBoundHndl fsSlotScalarBoundHndl guardPostCorrSm
  guardPostCorrSmStep isSmCorrQuery sessionHndlAdvantageBound sessionHndlScalarBound
  smDefaultResp stripSmCorr uniformStartHndlMixtureBound)
open Computational.Proofs.E2E.Fig8Stage2MixHelpers (fsMixBias_le_fsAeadMixtureBound_of_fsOk
  prng_boolDist_mix_eq_advantage)
open Computational.Proofs.E2E.HaltedSessionChain (boolBias_mixUTrackHaltedWithSpqr_le
  epoch0DistinguisherTrackHalted eps0EventTrackHalted evalDist_mixEps0TrackHalted_le_v1
  pqrOfSessionU uniformStartDistinguisherTrackHalted)
open Computational.Proofs.E2E.HaltedSpkDefs (hop2PrfRedKTrackHalted hop2PrgRedKTrackHalted
  spkLeakRedTrackHalted)
open Computational.Proofs.E2E.HaltedSpkSession (boolBias_mixSpkTrackHaltedWithSpqr_le_of_support)
open Computational.Proofs.Game.PromotedCostedReds.SanOracleCore (semCorrHookTGB semFwdAnswerHookS
  semFwdEvictHookS semFwdHookS semHandleHookDedupS semRecvHookS semResyncHookS)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8Halted (libsignalToModularSchemeSimHalted
  semSendHookHalted simCNoneWinEventHalted simFig8ClampSanHalted simFig8OracleSanHalted)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8HaltedEval (simFig8RedProgHalted_eval_san)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8LoopAndCost (fig8IdSemHook)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8SanOracle (simFig8OracleSan)
open Computational.Proofs.SpecLemmas.Session.KemFailTrackBridge (gameRTrackHalted
  libsignalSessionPqrOf sampledSessionPqrOf)
open Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuth (
  cka_branch_true_redCKAAuthBucket_mix_le_sum_two_mul_prng_add_par redCKAAuthBucket
  redPRNGAuthBucketHybrid)
open Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs (
  redPRNGAuthBucketHybridProg)
open Computational.Proofs.ReductionDsl.Fig8Atomic (atomicShortPubB)
open CryptoGames (CKAScheme FSAEADScheme PRFPRNG Party SMScheme)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun dhScheme dhScheme_correct)
open CryptoGames.FSAEAD (RatchetReceiverState RatchetSenderState)
open CryptoGames.LibsignalSM (Fig8Adv lBlank)
open CryptoGames.LibsignalSM.Proofs.Refinement (hiddenSaltGameTrackHalted simImplCTrackHalted
  simRunCTrackHaltedWith simSendCTrackHalted)
open CryptoGames.LibsignalSession (Crypto GhostState IdentityKey Params PublicKey)
open CryptoGames.Ratchet (expandPRG extractPRF rootPRNG)
open CryptoGames.Ratchet.LibsignalInst (LibsignalCiphertextWithSalt32 LibsignalMsgPublicPart
  X25519RealizesDh configR1OnCurve dummyKey lChainPRG lFS lFig8 lSaltPRF32 lWire
  libsignalSessionScheme macForgeryProb ratchetKeyAdmissible)
open CryptoGames.Ratchet.LibsignalSim (Fig8C Fig8Comp Fig8St fwd onAccept onAnswer rootKdfAsPrg)
open CryptoGames.Ratchet.LibsignalSimC (LibsignalToModularSchemeSimState fwdAnswerC fwdC fwdEvictC
  guardC initSimC probeHook runOnBaseState simCorrC simRecvC)
open CryptoGames.SM (Adversary AdversaryComp Config GameState MakesAtMostQueries
  admissibleLastLeakGuesses authLosingConditionsAvoided canon initState lastLeakGuessAdmissible
  privAllGame privGame)
open CryptoGames.SM.BucketAuthBridge (BucketState bucketAuthGame bucketInjectImpl bucketOracleImpl
  bucketRun lemma17_bucket_mix liftGameStep run_win_prob_le_bucketAuth)
open CryptoGames.SM.Construction (Header Mode SchemeAdversary boolBias_le_add_two_mul_boolDist
  boolDist_redCKAPrivUUniAll_redFSPrivUni_le branch_redCKAPrivU_true_dEq_redPRNGPriv_true
  healEpoch lemma9_bucket_at polUni12 privValidUni redCKAPriv redCKAPrivU redCKAPrivUUniAll
  redCKAPrivUUniAt redFSPriv redFSPrivCoin redFSPrivUni redFSPrivUniCoin redPRNGPriv runCKAUUni
  runFS runFSUni sampleT scheme)
open CryptoGames.SM.Construction.PrivL13 (privGame_dEq_redCKAPriv)
open CryptoGames.SM.Construction.PrivL13U (branch_redCKAPrivUUniAt_dEq_redCKAPrivU_false)
open CryptoGames.SM.Construction.PrivL14 (branch_redCKAPriv_dEq_redPRNGPriv)
open CryptoGames.SM.Construction.PrivL15 (advantage_bind_sampleT_bool advantage_redFSPrivCoin
  boolBias_coin_or_win boolDist_le_of_closeBy branch_true_eq_eager closeBy_bind
  closeBy_init_after_keys evalDist_coin_or_win evalDist_game_redFSPriv evalDist_swap_three
  fsFullImpl outerFull runHM_initFS_eq runHM_initPRNG_eq simulateQ_redPRNGPriv)
open CryptoGames.SM.Engine (EState Hooks Policy abortE challE commitE corrE deliverE engRun implE
  injectE liftH transmitE)
open CryptoVerification.E2E (Bytes DhKerUniform Encaps1Total SessionCostedReductions
  boolBias_mixRTrackHalted_le_v1 configRefuseEarlyBobCorr epoch0ChainForgeryTerm eps0IdealUnit
  evalDist_mixGameRTrackHalted_min_eq evalSpkLeakRed evalSpkLeakRedU evalSpkSwapPrfHybrid
  evalSpkSwapPrgHybrid fsAeadAuthMixtureCompBound fsAeadMixtureBound hop2CreateCollTerm idsOf
  paramsIdsWithSpqr paramsV1 prefixAdvAvg prefixPrfAvg prefixPrgAvg refineConst refuseCorrB0_eq
  sessionSchemeFixedSpk sessionSchemeU simFig8CostedEvalAgreesGen_v1SessionRedsHaltedRaw
  spkCostedEvalAgreesGen_v1SessionRedsHaltedRaw spkLeakRedU spkSwapCreationPointHitTerm
  spkSwapHiddenScalarGuessTerm spkSwapHybridCount spkSwapSpuriousStepTerm
  uniformEpoch0CostedEvalAgreesGen_v1SessionRedsHaltedRaw v1SessionReds v1SessionRedsHaltedRaw
  v1SessionRedsPaper_fig8 v1SessionRedsPaper_fs v1SessionReds_fig8 v1SessionReds_fs)
open CryptoVerification.E2E.Signed (advAvg prngBranch_avg)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalSession (fsCostedRedsInst fsSlotCount macForgeryTerm)
open CryptoVerification.LibsignalSpqrV1 (MlKem spqrV1SessionUniformCoins)

namespace Computational.Proofs.Hndl.CompCli.ZeroDdhSession

local instance instInhabitedOfZeroHndl {Pt : Type} [Zero Pt] : Inhabited Pt := ⟨0⟩

/-! ## 1. `CKA.advantage` at `tStar = 0` is identically zero -/

section CkaZero

variable {Key State Coins Msg CKey : Type}
  [SampleableType Key] [SampleableType Coins] [SampleableType CKey]

private def ckaWithB (b : Bool) (s : CryptoGames.CKA.GameState State Msg) :
    CryptoGames.CKA.GameState State Msg :=
  { s with b := b }

omit [SampleableType Key] in
private theorem ckaFullImpl_zero_step (cka : CKAScheme Key State Coins Msg CKey) (Δ : ℕ)
    (q : (unifSpec + CryptoGames.CKA.spec State Coins Msg CKey).Domain)
    (s : CryptoGames.CKA.GameState State Msg) (b : Bool) :
    let impl :=
      (QueryImpl.ofLift unifSpec ProbComp).liftTarget
        (StateT (CryptoGames.CKA.GameState State Msg) ProbComp) +
      CryptoGames.CKA.oracleImpl cka Δ 0
    (impl q).run (ckaWithB b s) =
      (fun z => (z.1, ckaWithB b z.2)) <$> (impl q).run s := by
  rcases q with u | ((((P | ⟨P, r⟩) | P) | P) | P)
  · simp [ckaWithB, map_eq_bind_pure_comp]
  · simp only [QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, CryptoGames.CKA.oracleImpl,
      CryptoGames.CKA.sendImpl, StateT.run_bind, StateT.run_get, pure_bind]
    have hcond : (!(ckaWithB b s).canSend P || (ckaWithB b s).epoch P + 1 == 0) =
        (!(s.canSend P) || s.epoch P + 1 == 0) := rfl
    rw [hcond]
    split_ifs
    · simp [StateT.run_pure]
    · simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set,
        StateT.run_pure, bind_assoc, pure_bind, map_bind, map_pure]
      rfl
  · simp only [QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, CryptoGames.CKA.oracleImpl,
      CryptoGames.CKA.sendWithAdversaryCoinsImpl, StateT.run_bind, StateT.run_get, pure_bind]
    have hcond : (!(ckaWithB b s).canSend P || !decide ((ckaWithB b s).epoch P + 1 + 2 ≤ 0)) =
        (!(s.canSend P) || !decide (s.epoch P + 1 + 2 ≤ 0)) := rfl
    rw [hcond]
    split_ifs
    · simp [StateT.run_pure]
    · simp [ckaWithB, CryptoGames.CKA.GameState.afterSend, StateT.run_set]
  · simp only [QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, CryptoGames.CKA.oracleImpl,
      CryptoGames.CKA.challImpl, StateT.run_bind, StateT.run_get, pure_bind]
    have hne : ∀ s0 : CryptoGames.CKA.GameState State Msg,
        (!(s0.canSend P) || s0.epoch P + 1 != 0) = true := fun s0 => by
      simp
    rw [hne (ckaWithB b s), hne s]
    simp [StateT.run_pure]
  · simp only [QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, CryptoGames.CKA.oracleImpl,
      CryptoGames.CKA.receiveImpl, StateT.run_bind, StateT.run_get, pure_bind]
    have hcond : (!(ckaWithB b s).canReceive P) = (!(s.canReceive P)) := rfl
    rw [hcond]
    split_ifs
    · simp [StateT.run_pure]
    · cases hm : s.lastMsg <;>
        simp [ckaWithB, hm, CryptoGames.CKA.GameState.afterReceive, StateT.run_set, StateT.run_pure]
  · simp only [QueryImpl.add_apply_inr, CryptoGames.CKA.oracleImpl,
      CryptoGames.CKA.corrImpl, StateT.run_bind, StateT.run_get, pure_bind]
    have hcond : ((ckaWithB b s).allowCorr 0 || (ckaWithB b s).finished Δ 0 P) =
        (s.allowCorr 0 || s.finished Δ 0 P) := rfl
    rw [hcond]
    split_ifs <;> simp [ckaWithB, StateT.run_pure]

omit [SampleableType Key] in
private theorem simulateQ_ckaFullImpl_zero {α : Type}
    (cka : CKAScheme Key State Coins Msg CKey) (Δ : ℕ)
    (oa : CryptoGames.CKA.AdversaryComp State Coins Msg CKey α)
    (s : CryptoGames.CKA.GameState State Msg) (b : Bool) :
    let impl :=
      (QueryImpl.ofLift unifSpec ProbComp).liftTarget
        (StateT (CryptoGames.CKA.GameState State Msg) ProbComp) +
      CryptoGames.CKA.oracleImpl cka Δ 0
    (simulateQ impl oa).run (ckaWithB b s) =
      (fun z => (z.1, ckaWithB b z.2)) <$> (simulateQ impl oa).run s := by
  intro impl
  induction oa using OracleComp.inductionOn generalizing s with
  | pure a => simp [StateT.run_pure]
  | query_bind q mx ih =>
    have hstep := ckaFullImpl_zero_step cka Δ q s b
    dsimp only at hstep
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map, StateT.run_bind]
    rw [hstep, bind_map_left, map_bind]
    refine bind_congr fun z => ?_
    exact ih z.1 z.2

/-- At `tStar = 0`, `CKA.branch cka Δ 0 true B = CKA.branch cka Δ 0 false B` identically. -/
theorem cka_branch_zero_eq (cka : CKAScheme Key State Coins Msg CKey) (Δ : ℕ)
    (B : CryptoGames.CKA.Adversary State Coins Msg CKey) :
    CryptoGames.CKA.branch cka Δ 0 true B = CryptoGames.CKA.branch cka Δ 0 false B := by
  unfold CryptoGames.CKA.branch
  refine bind_congr fun k => ?_
  have hinit : CryptoGames.CKA.initState cka k true =
      ckaWithB true (CryptoGames.CKA.initState cka k false) := rfl
  rw [StateT.run'_eq, StateT.run'_eq, hinit, simulateQ_ckaFullImpl_zero, Functor.map_map]

/-- At `tStar = 0` (`healEpoch none`), CKA advantage vanishes identically without any DDH assumption. -/
theorem cka_advantage_zero_eq_zero (cka : CKAScheme Key State Coins Msg CKey) (Δ : ℕ)
    (B : CryptoGames.CKA.Adversary State Coins Msg CKey) :
    CryptoGames.CKA.advantage cka Δ 0 B = 0 := by
  rw [CryptoGames.CKA.advantage_eq_boolDist, cka_branch_zero_eq, Measure.boolDist_self]

/-- Mixture version of `cka_advantage_zero_eq_zero`. -/
theorem cka_boolDist_zero_mix_eq_zero {α : Type} (cka : CKAScheme Key State Coins Msg CKey) (Δ : ℕ)
    (oa : ProbComp α) (D : α → CryptoGames.CKA.Adversary State Coins Msg CKey) :
    𝒟[oa >>= fun o => CryptoGames.CKA.branch cka Δ 0 true (D o)].boolDist
      𝒟[oa >>= fun o => CryptoGames.CKA.branch cka Δ 0 false (D o)] = 0 := by
  have heq : (oa >>= fun o => CryptoGames.CKA.branch cka Δ 0 true (D o)) =
      (oa >>= fun o => CryptoGames.CKA.branch cka Δ 0 false (D o)) :=
    bind_congr fun o => cka_branch_zero_eq cka Δ (D o)
  rw [heq, Measure.boolDist_self]

end CkaZero

/-! ## 2. `SmNoCorr` structural helpers and preservation -/

section NoCorrHelpers

theorem isQueryBoundP_zero_pure {ι : Type} {spec : OracleSpec ι} {α : Type}
    {p : ι → Prop} [DecidablePred p] (a : α) :
    (pure a : OracleComp spec α).IsQueryBoundP p 0 := trivial

theorem isQueryBoundP_zero_bind {ι : Type} {spec : OracleSpec ι} {α β : Type}
    {p : ι → Prop} [DecidablePred p] {mx : OracleComp spec α} {my : α → OracleComp spec β}
    (hx : mx.IsQueryBoundP p 0) (hy : ∀ a, (my a).IsQueryBoundP p 0) :
    (mx >>= my).IsQueryBoundP p 0 := by
  induction mx using OracleComp.inductionOn with
  | pure a => simpa using hy a
  | query_bind q cont ih =>
    rw [bind_assoc]
    rw [isQueryBoundP_query_bind_iff] at hx ⊢
    have hnq : ¬ p q := by
      rcases hx.1 with h | h
      · exact h
      · omega
    refine ⟨Or.inl hnq, fun u => ?_⟩
    simp only [hnq, ↓reduceIte]
    have hu := hx.2 u
    simp only [hnq, ↓reduceIte] at hu
    exact ih u hu

theorem isQueryBoundP_zero_map {ι : Type} {spec : OracleSpec ι} {α β : Type}
    {p : ι → Prop} [DecidablePred p] (f : α → β) {mx : OracleComp spec α}
    (hx : mx.IsQueryBoundP p 0) :
    (f <$> mx).IsQueryBoundP p 0 := by
  rw [map_eq_bind_pure_comp]
  exact isQueryBoundP_zero_bind hx fun _ => trivial

theorem isQueryBoundP_zero_query {ι : Type} {spec : OracleSpec ι}
    {p : ι → Prop} [DecidablePred p] (q : ι) (hq : ¬ p q) :
    (liftM (spec.query q) : OracleComp spec (spec.Range q)).IsQueryBoundP p 0 := by
  rw [← bind_pure (liftM (spec.query q) : OracleComp spec (spec.Range q)),
    isQueryBoundP_query_bind_iff]
  exact ⟨Or.inl hq, fun _ => by simp [hq]⟩

theorem isQueryBoundP_zero_liftComp_unif {ι : Type} {spec : OracleSpec ι} {α : Type}
    {p : (unifSpec + spec).Domain → Prop} [DecidablePred p]
    (hp : ∀ u : ℕ, ¬ p (.inl u)) (mx : ProbComp α) :
    (liftComp mx (unifSpec + spec)).IsQueryBoundP p 0 := by
  induction mx using OracleComp.inductionOn with
  | pure a => trivial
  | query_bind q cont ih =>
    rw [liftComp_bind, liftComp_liftM_query]
    exact isQueryBoundP_zero_bind (isQueryBoundP_zero_query (Sum.inl q) (hp q)) ih

theorem isQueryBoundP_zero_liftM_unif {ι : Type} {spec : OracleSpec ι} {α : Type}
    {p : (unifSpec + spec).Domain → Prop} [DecidablePred p]
    [MonadLiftT ProbComp (OracleComp (unifSpec + spec))]
    (hp : ∀ u : ℕ, ¬ p (.inl u)) (mx : ProbComp α)
    (heq : (liftM mx : OracleComp (unifSpec + spec) α) = liftComp mx (unifSpec + spec)) :
    (liftM mx : OracleComp (unifSpec + spec) α).IsQueryBoundP p 0 := by
  rw [heq]
  exact isQueryBoundP_zero_liftComp_unif hp mx

theorem smNoCorr_stripSmCorr {St Msg Coins C α : Type}
    (oa : AdversaryComp St Msg Coins C α) :
    SmNoCorr (stripSmCorr oa) := by
  induction oa using OracleComp.inductionOn with
  | pure a => trivial
  | query_bind q cont ih =>
    rw [stripSmCorr]
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map]
    rcases q with u | ((((q | q) | q) | q) | P)
    · exact isQueryBoundP_zero_bind (isQueryBoundP_zero_query _ (by simp [isSmCorrQuery])) ih
    · exact isQueryBoundP_zero_bind (isQueryBoundP_zero_query _ (by simp [isSmCorrQuery])) ih
    · exact isQueryBoundP_zero_bind (isQueryBoundP_zero_query _ (by simp [isSmCorrQuery])) ih
    · exact isQueryBoundP_zero_bind (isQueryBoundP_zero_query _ (by simp [isSmCorrQuery])) ih
    · exact isQueryBoundP_zero_bind (isQueryBoundP_zero_query _ (by simp [isSmCorrQuery])) ih
    · rw [pure_bind]
      exact ih none

theorem makesAtMostQueries_stripSmCorr {St Msg Coins C : Type}
    (A : Adversary St Msg Coins C) (q : ℕ)
    (hq : MakesAtMostQueries A q) :
    MakesAtMostQueries (stripSmCorr A) q := by
  have hgen : ∀ {α : Type} (oa : AdversaryComp St Msg Coins C α) (n : ℕ),
      oa.IsQueryBoundP (· matches .inr _) n →
      (stripSmCorr oa).IsQueryBoundP (· matches .inr _) n := by
    intro α oa
    induction oa using OracleComp.inductionOn with
    | pure a =>
      intro _ _
      trivial
    | query_bind t cont ih =>
      intro n hqn
      rw [isQueryBoundP_query_bind_iff] at hqn
      rw [stripSmCorr]
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map]
      rcases t with u | ((((t | t) | t) | t) | P) <;>
        try (change IsQueryBoundP (liftM (OracleSpec.query _) >>= _) _ _;
             rw [isQueryBoundP_query_bind_iff]; exact ⟨hqn.1, fun y => ih y _ (hqn.2 y)⟩)
      dsimp only
      rw [pure_bind]
      have hsub := hqn.2 none
      simp only [↓reduceIte] at hsub
      exact OracleComp.IsQueryBoundP.mono (ih none (n - 1) hsub) (Nat.sub_le n 1)
  exact hgen A q hq

theorem refuseCorrB0_eq_of_smNoCorr {PQ PQC : Type} {ℓ : ℕ}
    (A : Adversary (GhostState PQ) (Plain ℓ) PQC Bytes)
    (hnc : SmNoCorr A) :
    CryptoVerification.E2E.RefuseB0.refuseCorrB0 A = A := by
  rw [refuseCorrB0_eq]
  have hgen : ∀ {α : Type} (oa : AdversaryComp (GhostState PQ) (Plain ℓ) PQC Bytes α)
      (rs : CryptoVerification.E2E.RefuseCorrB0.RefuseState Bytes),
      SmNoCorr oa →
      (simulateQ (CryptoVerification.E2E.RefuseCorrB0.refuseCorrB0Impl
        (St := GhostState PQ) (Msg := Plain ℓ) (Coins := PQC) (C := Bytes)) oa).run' rs = oa := by
    intro α oa rs hoa
    induction oa using OracleComp.inductionOn generalizing rs with
    | pure a => simp [StateT.run'_eq, StateT.run_pure]
    | query_bind t cont ih =>
      rw [SmNoCorr, isQueryBoundP_query_bind_iff] at hoa
      have hnt : ¬ isSmCorrQuery (St := GhostState PQ) t = true :=
        hoa.1.elim id (fun h => by omega)
      have hcont : ∀ u, SmNoCorr (cont u) := fun u => by have h := hoa.2 u; simp only [hnt] at h; exact h
      rw [StateT.run'_eq]
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
        id_map, StateT.run_bind, map_bind]
      rcases t with u | ((((⟨P, m, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P)
      · simp only [CryptoVerification.E2E.RefuseCorrB0.refuseCorrB0Impl, QueryImpl.add_apply_inl,
          StateT.run_lift, bind_assoc, pure_bind]
        exact bind_congr fun u' => by simpa [StateT.run'_eq,
                                       CryptoVerification.E2E.RefuseCorrB0.refuseCorrB0Impl] using ih u' rs (hcont u')
      · simp only [CryptoVerification.E2E.RefuseCorrB0.refuseCorrB0Impl, QueryImpl.add_apply_inr,
          QueryImpl.add_apply_inl, CryptoVerification.E2E.RefuseCorrB0.refuseTransmit,
          CryptoGames.SM.transmitQuery, StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]
        exact bind_congr fun res => by cases res <;> simpa [StateT.run'_eq, StateT.run_pure, pure_bind,
                                        CryptoVerification.E2E.RefuseCorrB0.refuseCorrB0Impl] using ih _ _ (hcont _)
      · simp only [CryptoVerification.E2E.RefuseCorrB0.refuseCorrB0Impl, QueryImpl.add_apply_inr,
          QueryImpl.add_apply_inl, CryptoVerification.E2E.RefuseCorrB0.refuseChall,
          CryptoGames.SM.challQuery, StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]
        exact bind_congr fun res => by cases res <;> simpa [StateT.run'_eq, StateT.run_pure, pure_bind,
                                        CryptoVerification.E2E.RefuseCorrB0.refuseCorrB0Impl] using ih _ _ (hcont _)
      · simp only [CryptoVerification.E2E.RefuseCorrB0.refuseCorrB0Impl, QueryImpl.add_apply_inr,
          QueryImpl.add_apply_inl, CryptoVerification.E2E.RefuseCorrB0.refuseDeliver,
          CryptoGames.SM.deliverQuery, StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]
        refine bind_congr fun res => ?_
        rcases res with _ | (_ | ⟨t', i', m'⟩) <;>
          simpa [StateT.run'_eq, StateT.run_pure, pure_bind,
            CryptoVerification.E2E.RefuseCorrB0.refuseCorrB0Impl] using ih _ _ (hcont _)
      · simp only [CryptoVerification.E2E.RefuseCorrB0.refuseCorrB0Impl, QueryImpl.add_apply_inr,
          QueryImpl.add_apply_inl, CryptoVerification.E2E.RefuseCorrB0.refuseInject,
          CryptoGames.SM.injectQuery, StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]
        refine bind_congr fun res => ?_
        rcases res with _ | (_ | ⟨t', i', m'⟩) <;>
          simpa [StateT.run'_eq, StateT.run_pure, pure_bind,
            CryptoVerification.E2E.RefuseCorrB0.refuseCorrB0Impl] using ih _ _ (hcont _)
      · exact absurd rfl hnt
  exact hgen A {} hnc

theorem smNoCorr_simulateQ_stateT {St₁ Msg₁ Coins₁ C₁ St₂ Msg₂ Coins₂ C₂ σ α : Type}
    (impl : QueryImpl (unifSpec + CryptoGames.SM.spec St₁ Msg₁ Coins₁ C₁)
      (StateT σ (AdversaryComp St₂ Msg₂ Coins₂ C₂)))
    (hstep : ∀ q s, ¬ isSmCorrQuery (St := St₁) q = true →
      SmNoCorr ((impl q).run s))
    (oa : AdversaryComp St₁ Msg₁ Coins₁ C₁ α) (hnc : SmNoCorr oa) (s : σ) :
    SmNoCorr ((simulateQ impl oa).run s) := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure a => trivial
  | query_bind q cont ih =>
    rw [SmNoCorr, isQueryBoundP_query_bind_iff] at hnc
    have hnq : ¬ isSmCorrQuery (St := St₁) q = true := hnc.1.elim id (fun h => by omega)
    rw [simulateQ_query_bind, StateT.run_bind]
    refine isQueryBoundP_zero_bind (hstep q s hnq) fun z => ?_
    have hc := hnc.2 z.1
    simp only [hnq] at hc
    exact ih z.1 hc z.2

private theorem smNoCorr_query {St Msg Coins C : Type}
    (q : (unifSpec + CryptoGames.SM.spec St Msg Coins C).Domain)
    (hq : ¬ isSmCorrQuery (St := St) q = true) :
    SmNoCorr (liftM ((unifSpec + CryptoGames.SM.spec St Msg Coins C).query q) : AdversaryComp St Msg Coins C _) :=
  isQueryBoundP_zero_query q hq

private theorem smNoCorr_challSim_nonCorr {St Msg Coins C : Type} [DecidableEq Msg] [DecidableEq C]
    (Δ qep : ℕ) (challMsg : ℕ → Option Msg) (real : Option (ℕ × Msg)) (sq : _)
    (s : CryptoGames.SM.Thm1.Mirror Msg C) :
    SmNoCorr ((CryptoGames.SM.Thm1.simImpl (St := St) (Msg := Msg) (Coins := Coins) (C := C)
      Δ qep challMsg real (.inr (.inl sq))).run s) := by
  have hQ : ∀ q, ¬ isSmCorrQuery (St := St) q = true →
      SmNoCorr ((liftM ((unifSpec + CryptoGames.SM.spec St Msg Coins C).query q) : AdversaryComp St Msg Coins C _) >>=
        fun r => pure (r, s)) := fun q hq => isQueryBoundP_zero_bind (smNoCorr_query q hq) fun _ => trivial
  rcases sq with (((⟨P, m, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, c⟩) | ⟨P, c⟩)
  · simp only [CryptoGames.SM.Thm1.simImpl, CryptoGames.SM.Thm1.simOracles, CryptoGames.SM.Thm1.simTransmit,
      CryptoGames.SM.transmitQuery, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, StateT.run_bind,
        StateT.run_get, StateT.run_lift, pure_bind]
    exact isQueryBoundP_zero_bind
      (hQ _ (by simp [isSmCorrQuery])) fun res => by cases res.1 <;> cases s.epMgmt Δ qep P r.isSome <;> simp
  · simp only [CryptoGames.SM.Thm1.simImpl, CryptoGames.SM.Thm1.simOracles, CryptoGames.SM.Thm1.simChall,
      QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, StateT.run_bind, StateT.run_get, pure_bind]
    cases s.epMgmt Δ qep P r.isSome with
    | none => trivial
    | some _ =>
      dsimp only; split_ifs; · trivial
      all_goals
        refine isQueryBoundP_zero_bind ?_ fun res => by rcases res with ⟨_ | c, _⟩ <;> trivial
        unfold CryptoGames.SM.Thm1.simSend CryptoGames.SM.challQuery CryptoGames.SM.transmitQuery
        cases real with
        | none => exact isQueryBoundP_zero_bind (smNoCorr_query _ (by simp [isSmCorrQuery])) fun _ => trivial
        | some _ =>
          dsimp only
          split_ifs <;> exact isQueryBoundP_zero_bind (smNoCorr_query _ (by simp [isSmCorrQuery])) fun _ => trivial
  · simp only [CryptoGames.SM.Thm1.simImpl, CryptoGames.SM.Thm1.simOracles, CryptoGames.SM.Thm1.simDeliver,
      CryptoGames.SM.deliverQuery, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, StateT.run_bind,
        StateT.run_get, StateT.run_lift, pure_bind]
    exact isQueryBoundP_zero_bind (hQ _ (by simp [isSmCorrQuery])) fun res => by
      rcases res with ⟨_ | (_ | ⟨_, _, _⟩), _⟩ <;> cases s.inTransit P.other c <;> simp
  · simp only [CryptoGames.SM.Thm1.simImpl, CryptoGames.SM.Thm1.simOracles, CryptoGames.SM.Thm1.simInject,
      CryptoGames.SM.injectQuery, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, StateT.run_bind,
        StateT.run_get, StateT.run_lift, pure_bind]
    exact isQueryBoundP_zero_bind (hQ _ (by simp [isSmCorrQuery])) fun res => by
      rcases res with ⟨_ | (_ | ⟨_, _, _⟩), _⟩ <;> simp

theorem smNoCorr_challSim {St Msg Coins C : Type} [DecidableEq Msg] [DecidableEq C]
    (Δ qep : ℕ) (A : Adversary St Msg Coins C) (hnc : SmNoCorr A) :
    SmNoCorr (CryptoGames.SM.Thm1.challSim Δ qep A) := by
  unfold CryptoGames.SM.Thm1.challSim CryptoGames.SM.Thm1.simRun
  refine isQueryBoundP_zero_bind (isQueryBoundP_zero_bind (by
    rw [← liftComp_eq_liftM]; exact isQueryBoundP_zero_liftComp_unif (fun _ => by simp [isSmCorrQuery])
                                                                                   ($ᵗ Bool)) fun _ =>
    isQueryBoundP_zero_bind
      (isQueryBoundP_zero_map Prod.fst (smNoCorr_simulateQ_stateT _ ?_ A hnc _)) fun _ => trivial) fun _ => trivial
  intro q s hnq; rcases q with u | (sq | P)
  · exact isQueryBoundP_zero_bind (smNoCorr_query _ (by simp [isSmCorrQuery])) fun _ => trivial
  · exact smNoCorr_challSim_nonCorr Δ qep _ _ sq s
  · exact absurd rfl hnq

private theorem smNoCorr_privRedB_nonCorr {St Msg Coins C : Type} [DecidableEq Msg] [DecidableEq C]
    (Δ qep : ℕ) (challMsg : ℕ → Option (Msg → Msg)) (real : Option (ℕ × (Msg → Msg))) (sq : _)
    (s : CryptoGames.SM.Thm1.Mirror Msg C) :
    SmNoCorr ((CryptoGames.SM.ThmB.simImpl (St := St) (Msg := Msg) (Coins := Coins) (C := C)
      Δ qep challMsg real (.inr (.inl sq))).run s) := by
  have hQ : ∀ q, ¬ isSmCorrQuery (St := St) q = true →
      SmNoCorr ((liftM ((unifSpec + CryptoGames.SM.spec St Msg Coins C).query q) : AdversaryComp St Msg Coins C _) >>=
        fun r => pure (r, s)) := fun q hq => isQueryBoundP_zero_bind (smNoCorr_query q hq) fun _ => trivial
  rcases sq with (((⟨P, m, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, c⟩) | ⟨P, c⟩)
  · simp only [CryptoGames.SM.ThmB.simImpl, CryptoGames.SM.ThmB.simOracles, CryptoGames.SM.ThmB.simTransmit,
      CryptoGames.SM.transmitQuery, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, StateT.run_bind,
        StateT.run_get, StateT.run_lift, pure_bind]
    exact isQueryBoundP_zero_bind
      (hQ _ (by simp [isSmCorrQuery])) fun res => by cases res.1 <;> cases s.epMgmt Δ qep P r.isSome <;> simp
  · simp only [CryptoGames.SM.ThmB.simImpl, CryptoGames.SM.ThmB.simOracles, CryptoGames.SM.ThmB.simChall,
      QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, StateT.run_bind, StateT.run_get, pure_bind]
    cases s.epMgmt Δ qep P r.isSome with
    | none => trivial
    | some _ =>
      dsimp only; split_ifs; · trivial
      all_goals
        refine isQueryBoundP_zero_bind ?_ fun res => by rcases res with ⟨_ | c, _⟩ <;> trivial
        unfold CryptoGames.SM.ThmB.simSend CryptoGames.SM.challQuery CryptoGames.SM.transmitQuery
        cases real with
        | none => exact isQueryBoundP_zero_bind (smNoCorr_query _ (by simp [isSmCorrQuery])) fun _ => trivial
        | some _ =>
          dsimp only
          split_ifs <;> exact isQueryBoundP_zero_bind (smNoCorr_query _ (by simp [isSmCorrQuery])) fun _ => trivial
  · simp only [CryptoGames.SM.ThmB.simImpl, CryptoGames.SM.ThmB.simOracles, CryptoGames.SM.ThmB.simDeliver,
      CryptoGames.SM.deliverQuery, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, StateT.run_bind,
        StateT.run_get, StateT.run_lift, pure_bind]
    exact isQueryBoundP_zero_bind (hQ _ (by simp [isSmCorrQuery])) fun res => by
      rcases res with ⟨_ | (_ | ⟨_, _, _⟩), _⟩ <;> cases s.inTransit P.other c <;> simp
  · simp only [CryptoGames.SM.ThmB.simImpl, CryptoGames.SM.ThmB.simOracles, CryptoGames.SM.ThmB.simInject,
      CryptoGames.SM.injectQuery, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, StateT.run_bind,
        StateT.run_get, StateT.run_lift, pure_bind]
    exact isQueryBoundP_zero_bind (hQ _ (by simp [isSmCorrQuery])) fun res => by
      rcases res with ⟨_ | (_ | ⟨_, _, _⟩), _⟩ <;> simp

theorem smNoCorr_privRedB {St Msg Coins C : Type} [DecidableEq Msg] [DecidableEq C]
    (Δ qep i : ℕ) (blank : Msg → Msg) (A : Adversary St Msg Coins C) (hnc : SmNoCorr A) :
    SmNoCorr (CryptoGames.SM.ThmB.privRedB Δ qep i blank A) := by
  unfold CryptoGames.SM.ThmB.privRedB CryptoGames.SM.ThmB.simRun
  refine isQueryBoundP_zero_bind (isQueryBoundP_zero_bind (by
    rw [← liftComp_eq_liftM]; exact isQueryBoundP_zero_liftComp_unif (fun _ => by simp [isSmCorrQuery])
                                                                                   ($ᵗ Bool)) fun _ =>
    isQueryBoundP_zero_bind
      (isQueryBoundP_zero_map Prod.fst (smNoCorr_simulateQ_stateT _ ?_ A hnc _)) fun _ => trivial) fun _ => trivial
  intro q s hnq; rcases q with u | (sq | P)
  · exact isQueryBoundP_zero_bind (smNoCorr_query _ (by simp [isSmCorrQuery])) fun _ => trivial
  · exact smNoCorr_privRedB_nonCorr Δ qep _ _ sq s
  · exact absurd rfl hnq

private theorem smNoCorr_semFwdAnswerHookS {PQ Pt : Type} [DecidableEq Pt] [Zero Pt] {ℓ : ℕ}
    (P : Params PQ (BitVec 512)) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (lam : Pt) (T qep : ℕ)
    (sC : LibsignalToModularSchemeSimState PQ Pt ℓ) (Q : Party) (w : Bytes) (isDel : Bool)
    (ci? : Option ℕ) (Tpk : PublicKey) (pq' : PQ) (c' : Fig8C Pt) :
    SmNoCorr (semFwdAnswerHookS P Dh encPt encT lam T (fig8IdSemHook (PQC := BitVec 512) none)
      qep sC () Q w isDel ci? Tpk pq' c') := by
  unfold semFwdAnswerHookS
  simp only [fig8IdSemHook]
  refine isQueryBoundP_zero_bind ?_ fun _ => trivial
  split_ifs
  · exact isQueryBoundP_zero_bind
      (by unfold CryptoGames.SM.deliverQuery; exact isQueryBoundP_zero_query _ (by simp [isSmCorrQuery]))
      fun _ => trivial
  · exact isQueryBoundP_zero_bind
      (by unfold CryptoGames.SM.injectQuery; exact isQueryBoundP_zero_query _ (by simp [isSmCorrQuery]))
      fun _ => trivial

private theorem smNoCorr_semRecvHookS {PQ Pt : Type} [DecidableEq Pt] [Zero Pt] {ℓ : ℕ}
    (P : Params PQ (BitVec 512)) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (T K qep B : ℕ)
    (sC : LibsignalToModularSchemeSimState PQ Pt ℓ) (Q : Party) (w : Bytes) (isDel : Bool) :
    SmNoCorr (semRecvHookS P Dh encPt encT decT lam T K (fig8IdSemHook (PQC := BitVec 512) none)
      qep B sC () Q w isDel) := by
  have hFwd : ∀ (sC0 : LibsignalToModularSchemeSimState PQ Pt ℓ) ci? Tpk pq' hC c',
      SmNoCorr (semFwdHookS P Dh encPt encT lam T K (fig8IdSemHook (PQC := BitVec 512) none)
        qep B sC0 () Q w isDel ci? Tpk pq' hC c') := by
    intro sC0 ci? Tpk pq' hC c'
    unfold semFwdHookS
    cases hC with
    | none => exact smNoCorr_semFwdAnswerHookS P Dh encPt encT lam T qep sC0 Q w isDel ci? Tpk pq' c'
    | some c =>
      dsimp only
      split_ifs
      · cases Computational.Proofs.Game.PromotedCostedReds.SanOracleCore.evalCKS
            P Dh encPt encT lam T K B sC0 Q w c c' with
        | none =>
          simp [fig8IdSemHook]
          trivial
        | some r =>
          unfold semResyncHookS
          cases r with
          | none => trivial
          | some val =>
            simp only [fig8IdSemHook]
            refine isQueryBoundP_zero_bind
              (isQueryBoundP_zero_bind
                (by unfold CryptoGames.SM.deliverQuery; exact isQueryBoundP_zero_query _ (by simp [isSmCorrQuery]))
                fun _ => trivial)
              fun z => by cases z.1 <;> (try (rename_i rr; cases rr)) <;> simp
      · exact smNoCorr_semFwdAnswerHookS P Dh encPt encT lam T qep sC0 Q w isDel ci? Tpk pq' c'
  have hEvict : ∀ (sC0 : LibsignalToModularSchemeSimState PQ Pt ℓ) Tpk pq' c',
      SmNoCorr (semFwdEvictHookS P Dh encPt encT lam T (fig8IdSemHook (PQC := BitVec 512) none)
        qep sC0 () Q w isDel Tpk pq' c') := by
    intro sC0 Tpk pq' c'
    unfold semFwdEvictHookS
    split_ifs
    · simp [fig8IdSemHook]
      trivial
    · exact smNoCorr_semFwdAnswerHookS P Dh encPt encT lam T qep sC0 Q w isDel none Tpk pq' c'
  unfold semRecvHookS
  dsimp only
  split_ifs
  · trivial
  all_goals
    cases CryptoGames.Ratchet.LibsignalSim.simParseRecvC P decT (2 ^ 32)
        (CryptoGames.SM.partyEnc Q) (sC.base.pq Q) w with
    | none => trivial
    | some val =>
      rcases val with ⟨pq', i, pk, T?, lct⟩
      dsimp only
      cases (sC.base.chains Q).findIdx? (fun g => g.key == some pk) with
      | none =>
        dsimp only
        split_ifs
        · trivial
        · trivial
        · trivial
        · cases T? with
          | none => trivial
          | some T₀ =>
            dsimp only
            first | exact hEvict _ pk pq' _ | exact hFwd _ none pk pq' _ _
      | some ci =>
        dsimp only
        split_ifs
        · trivial
        · exact hFwd sC (some ci) pk pq' _ _

private theorem smNoCorr_simFig8OracleSanHalted_nonCorr {PQ Pt : Type} [DecidableEq Pt] [Zero Pt] {ℓ : ℕ}
    (P : Params PQ (BitVec 512)) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) (qep B T Kc Bsk : ℕ)
    (sq : _) (sC : LibsignalToModularSchemeSimState PQ Pt ℓ)
    (tr : CryptoGames.LibsignalSM.Proofs.Refinement.KemFailTrackState P.C.F) :
    SmNoCorr ((simFig8OracleSanHalted P K Dh encPt encT decT lam qep B T Kc Bsk
      (.inr (.inl sq))).run (sC, tr)) := by
  have hSend : ∀ Q m chal r,
      SmNoCorr (semSendHookHalted P K Dh encPt encT lam qep (sC, tr) Q m chal r) := by
    intro Q m chal r
    unfold semSendHookHalted Computational.Proofs.Game.PromotedCostedReds.SimFig8Halted.simSendCTrackHalted
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    split_ifs
    · trivial
    · cases sC.base.mir.epMgmt 3 qep Q r.isSome with
      | none => trivial
      | some s₁ =>
        dsimp only; split_ifs
        · trivial
        all_goals
          simp only [StateT.run_bind, StateT.run_lift, CryptoGames.Ratchet.LibsignalSimC.idHook]
          refine isQueryBoundP_zero_bind (isQueryBoundP_zero_bind ?_ fun _ => trivial) fun rq => ?_
          · cases r with
            | some _ => trivial
            | none =>
              generalize ($ᵗ BitVec 512 : ProbComp (BitVec 512)) = m
              rw [← liftComp_eq_liftM]
              exact isQueryBoundP_zero_liftComp_unif (fun _ => by simp [isSmCorrQuery]) m
          · split_ifs
            · trivial
            · simp only [StateT.run_bind, StateT.run_lift]
              refine isQueryBoundP_zero_bind (isQueryBoundP_zero_bind ?_ fun _ => trivial) fun rc => ?_
              · cases r with
                | none => trivial
                | some _ =>
                  generalize ($ᵗ BitVec 256 : ProbComp (BitVec 256)) = m
                  refine isQueryBoundP_zero_map some ?_
                  rw [← liftComp_eq_liftM]
                  exact isQueryBoundP_zero_liftComp_unif (fun _ => by simp [isSmCorrQuery]) m
              · cases CryptoGames.Ratchet.LibsignalSim.mkPub (P := P) sC.base Q rq.1 _ with
                | none => trivial
                | some val =>
                  dsimp only; simp only [StateT.run_bind, StateT.run_lift]
                  refine isQueryBoundP_zero_bind (isQueryBoundP_zero_bind ?_ fun _ => trivial) fun res =>
                    by cases res.1 <;> simp
                  cases chal with
                  | none =>
                    unfold CryptoGames.SM.transmitQuery
                    exact isQueryBoundP_zero_query _ (by simp [isSmCorrQuery])
                  | some _ =>
                    unfold CryptoGames.SM.challQuery
                    exact isQueryBoundP_zero_query _ (by simp [isSmCorrQuery])
  rcases sq with (((⟨Q, m, r⟩ | ⟨Q, m₀, m₁, r⟩) | ⟨Q, w⟩) | ⟨Q, w⟩)
  · exact hSend Q m none r
  · exact hSend Q m₀ (some m₁) r
  · simp only [simFig8OracleSanHalted, simFig8OracleSan, QueryImpl.add_apply_inr,
      QueryImpl.add_apply_inl, StateT.run_mk, semHandleHookDedupS]
    exact isQueryBoundP_zero_bind (isQueryBoundP_zero_map _ (isQueryBoundP_zero_bind
      (smNoCorr_semRecvHookS P Dh encPt encT decT lam T Kc qep B sC Q w true) fun _ => trivial)) fun _ => trivial
  · simp only [simFig8OracleSanHalted, simFig8OracleSan, QueryImpl.add_apply_inr,
      QueryImpl.add_apply_inl, StateT.run_mk, semHandleHookDedupS]
    exact isQueryBoundP_zero_map _ (isQueryBoundP_zero_map _
      (smNoCorr_semRecvHookS P Dh encPt encT decT lam T Kc qep B sC Q w false))

theorem smNoCorr_simFig8ClampSanHalted {PQ Pt : Type} [DecidableEq Pt] [Zero Pt]
    (P : Params PQ (BitVec 512)) (K : MlKem) (ℓ : ℕ)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep B T Kc Bsk : ℕ)
    (A : Adversary (GhostState PQ) (Plain ℓ) (BitVec 512) Bytes)
    (hnc : SmNoCorr A) :
    SmNoCorr (simFig8ClampSanHalted P K ℓ Dh encPt encT decT lam qep B T Kc Bsk A) := by
  unfold simFig8ClampSanHalted
  refine isQueryBoundP_zero_bind (by
    rw [← liftComp_eq_liftM]
    exact isQueryBoundP_zero_liftComp_unif (fun _ => by simp [isSmCorrQuery]) ($ᵗ BitVec 256)) fun pqrKey => ?_
  refine isQueryBoundP_zero_map Prod.fst (smNoCorr_simulateQ_stateT _ ?_ A hnc _)
  intro q ⟨sC, tr⟩ hnq
  rcases q with u | (sq | Q)
  · simp only [simFig8OracleSanHalted, simFig8OracleSan, QueryImpl.add_apply_inl,
      StateT.run_mk, StateT.run_lift, map_eq_bind_pure_comp, bind_assoc]
    exact isQueryBoundP_zero_bind (isQueryBoundP_zero_query _ (by simp [isSmCorrQuery])) fun _ => trivial
  · exact smNoCorr_simFig8OracleSanHalted_nonCorr P K Dh encPt encT decT lam qep B T Kc Bsk sq sC tr
  · exact absurd rfl hnq

theorem smNoCorr_simFig8RedProgHalted_eval {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ℓ : ℕ} (hℓ : ℓ < 10 ^ 6)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep q : ℕ)
    (A : Adversary (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
    (hq : MakesAtMostQueries A q) (hnc : SmNoCorr A) :
    SmNoCorr ((v1SessionRedsHaltedRaw ℓ C K idA idB Dh encPt encT decT lam qep q).simFig8.eval
      (fun _ => A) ()) := by
  rw [CryptoVerification.E2E.v1SessionRedsHaltedRaw_eq]
  dsimp only
  rw [simFig8RedProgHalted_eval_san hℓ C K idA idB Dh encPt encT decT lam qep q A hq]
  exact smNoCorr_simFig8ClampSanHalted (paramsV1 C K idA idB) K ℓ Dh encPt encT decT lam qep
    (2 ^ 32 + q + 2) (50000 * q) (25001 * q + 25000) (25000 * q) A hnc

end NoCorrHelpers

/-! ## 2b. `SmFsGuarded` structural helpers and preservation -/

section FsGuardedHelpers

/-- Postcondition-tracking refinement of `SmFsGuarded`: `SmFsGuardedWith P corr oa` holds iff `oa`
is `SmFsGuarded` starting from corruption bit `corr` and every terminating `(corr', a)` satisfies
`P corr' a`. -/
@[expose] def SmFsGuardedWith {St Msg Coins C α : Type}
    (P : Bool → α → Prop) : Bool → AdversaryComp St Msg Coins C α → Prop
  | corr, .pure a => P corr a
  | corr, .queryBind q k =>
    match q with
    | .inl _ => ∀ u, SmFsGuardedWith P corr (k u)
    | .inr (.inr _) =>
      SmFsGuardedWith P corr (k none) ∧ ∀ st, SmFsGuardedWith P true (k (some st))
    | .inr (.inl _) =>
      corr = false ∧ ∀ r, SmFsGuardedWith P false (k r)

theorem smFsGuarded_iff_with {St Msg Coins C α : Type}
    {corr : Bool} {oa : AdversaryComp St Msg Coins C α} :
    SmFsGuarded corr oa ↔ SmFsGuardedWith (fun _ _ => True) corr oa := by
  induction oa using OracleComp.inductionOn generalizing corr with
  | pure a => rfl
  | query_bind q cont ih =>
    rcases q with u | (sq | P)
    · exact forall_congr' fun r => ih r
    · exact and_congr_right fun h => by subst h; exact forall_congr' fun r => ih r
    · exact and_congr (ih none) (forall_congr' fun st => ih (some st))

theorem smFsGuardedWith_mono {St Msg Coins C α : Type}
    {P Q : Bool → α → Prop} (hPQ : ∀ c a, P c a → Q c a)
    {corr : Bool} {oa : AdversaryComp St Msg Coins C α}
    (h : SmFsGuardedWith P corr oa) : SmFsGuardedWith Q corr oa := by
  induction oa using OracleComp.inductionOn generalizing corr with
  | pure a => exact hPQ corr a h
  | query_bind q cont ih =>
    rcases q with u | (sq | P')
    · exact fun r => ih r (h r)
    · exact ⟨h.1, fun r => ih r (h.2 r)⟩
    · exact ⟨ih none h.1, fun st => ih (some st) (h.2 st)⟩

theorem smFsGuardedWith_bind {St Msg Coins C α β : Type}
    {P : Bool → α → Prop} {Q : Bool → β → Prop}
    {corr : Bool} {oa : AdversaryComp St Msg Coins C α}
    {f : α → AdversaryComp St Msg Coins C β}
    (hoa : SmFsGuardedWith P corr oa)
    (hf : ∀ c a, P c a → SmFsGuardedWith Q c (f a)) :
    SmFsGuardedWith Q corr (oa >>= f) := by
  induction oa using OracleComp.inductionOn generalizing corr with
  | pure a => exact hf corr a hoa
  | query_bind q cont ih =>
    rw [bind_assoc]
    rcases q with u | (sq | P')
    · exact fun r => ih r (hoa r)
    · exact ⟨hoa.1, fun r => ih r (hoa.2 r)⟩
    · exact ⟨ih none hoa.1, fun st => ih (some st) (hoa.2 st)⟩

theorem smFsGuardedWith_map {St Msg Coins C α β : Type}
    {P : Bool → α → Prop} {Q : Bool → β → Prop} (f : α → β)
    {corr : Bool} {oa : AdversaryComp St Msg Coins C α}
    (hoa : SmFsGuardedWith P corr oa) (hf : ∀ c a, P c a → Q c (f a)) :
    SmFsGuardedWith Q corr (f <$> oa) := by
  rw [map_eq_bind_pure_comp]
  exact smFsGuardedWith_bind hoa fun c a ha => hf c a ha

theorem smFsGuardedWith_of_noSm {St Msg Coins C α : Type}
    {oa : AdversaryComp St Msg Coins C α}
    (h : oa.IsQueryBoundP (· matches .inr _) 0) (corr : Bool) :
    SmFsGuardedWith (fun c' _ => c' = corr) corr oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind q cont ih =>
    rw [isQueryBoundP_query_bind_iff] at h
    rcases q with u | sq
    · intro r
      have hr := h.2 r
      simp only [reduceCtorEq, ↓reduceIte] at hr
      exact ih r hr
    · rcases h.1 with hnq | hlt
      · exact absurd rfl hnq
      · omega

theorem smFsGuardedWith_of_liftComp_unif {St Msg Coins C α : Type}
    (mx : ProbComp α) (corr : Bool) :
    SmFsGuardedWith (St := St) (Msg := Msg) (Coins := Coins) (C := C)
      (fun c' _ => c' = corr) corr
      (liftComp mx (unifSpec + CryptoGames.SM.spec St Msg Coins C)) :=
  smFsGuardedWith_of_noSm (isQueryBoundP_zero_liftComp_unif (fun _ => by simp) mx) corr

theorem smFsGuardedWith_of_smNoCorr {St Msg Coins C α : Type}
    {oa : AdversaryComp St Msg Coins C α} (hnc : SmNoCorr oa) :
    SmFsGuardedWith (fun c' _ => c' = false) false oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind q cont ih =>
    rw [SmNoCorr, isQueryBoundP_query_bind_iff] at hnc
    rcases q with u | (sq | P)
    · intro r
      have hr := hnc.2 r
      simp only [isSmCorrQuery, Bool.false_eq_true, ↓reduceIte] at hr
      exact ih r hr
    · refine ⟨rfl, fun r => ?_⟩
      have hr := hnc.2 r
      simp only [isSmCorrQuery, Bool.false_eq_true, ↓reduceIte] at hr
      exact ih r hr
    · rcases hnc.1 with hnq | hlt
      · exact absurd rfl hnq
      · omega

theorem smFsGuarded_of_smNoCorr {St Msg Coins C α : Type}
    {oa : AdversaryComp St Msg Coins C α} (hnc : SmNoCorr oa) :
    SmFsGuarded false oa :=
  smFsGuarded_iff_with.mpr (smFsGuardedWith_mono (fun _ _ _ => trivial) (smFsGuardedWith_of_smNoCorr hnc))

theorem smFsGuarded_mono_false {St Msg Coins C α : Type}
    {oa : AdversaryComp St Msg Coins C α} (h : SmFsGuarded true oa) :
    SmFsGuarded false oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => trivial
  | query_bind q cont ih =>
    rcases q with u | (sq | P)
    · exact fun r => ih r (h r)
    · exact nomatch h.1
    · exact ⟨ih none h.1, h.2⟩

private theorem smFsGuardedWith_corrQuery {St Msg Coins C : Type} (P : Party) (corr : Bool) :
    SmFsGuardedWith (St := St) (Msg := Msg) (Coins := Coins) (C := C)
      (fun c' r => (r = none → c' = corr) ∧ (r.isSome → c' = true)) corr
      (CryptoGames.SM.corrQuery (St := St) (Msg := Msg) (Coins := Coins) (C := C) P) := by
  change SmFsGuardedWith _ corr (OracleComp.queryBind (.inr (.inr P)) pure)
  refine ⟨⟨fun _ => rfl, fun h => by simp at h⟩, fun st => ⟨fun h => (nomatch h), fun _ => rfl⟩⟩

theorem smFsGuarded_guardPostCorrSm {St Msg Coins C α : Type}
    (oa : AdversaryComp St Msg Coins C α) :
    SmFsGuarded false (guardPostCorrSm oa) := by
  have hgen : ∀ (oa : AdversaryComp St Msg Coins C α) (c : Bool),
      SmFsGuardedWith (fun c' z => c' = z.2) c
        ((simulateQ (guardPostCorrSmStep (St := St) (Msg := Msg) (Coins := Coins) (C := C)) oa).run c) := by
    intro oa
    induction oa using OracleComp.inductionOn with
    | pure a =>
      intro c
      rfl
    | query_bind q cont ih =>
      intro c
      rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
      rcases q with u | (sq | P)
      · change SmFsGuardedWith _ c
          (OracleComp.queryBind (.inl u) fun r =>
            (pure (r, c) : AdversaryComp St Msg Coins C _) >>=
              fun z => (simulateQ guardPostCorrSmStep (cont z.1)).run z.2)
        intro r
        dsimp only
        rw [pure_bind]
        exact ih r c
      · simp only [guardPostCorrSmStep, StateT.run_bind, StateT.run_get, pure_bind]
        cases c with
        | true =>
          simp only [↓reduceIte, StateT.run_pure, pure_bind]
          exact ih (smDefaultResp (St := St) (.inl sq)) true
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_lift]
          change SmFsGuardedWith _ false
            (OracleComp.queryBind (.inr (.inl sq)) fun r =>
              (pure (r, false) : AdversaryComp St Msg Coins C _) >>=
                fun z => (simulateQ guardPostCorrSmStep (cont z.1)).run z.2)
          refine ⟨rfl, fun r => ?_⟩
          dsimp only
          rw [pure_bind]
          exact ih r false
      · simp only [guardPostCorrSmStep, StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]
        change SmFsGuardedWith _ c
          (OracleComp.queryBind (.inr (.inr P)) fun r =>
            (StateT.run ((if r.isSome then (set true : StateT Bool (AdversaryComp St Msg Coins C) Unit)
                else pure ()) >>= fun _ => pure r) c) >>=
              fun z => (simulateQ guardPostCorrSmStep (cont z.1)).run z.2)
        refine ⟨?_, fun st => ?_⟩
        · simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, pure_bind]
          exact ih none c
        · simp only [Option.isSome_some, ↓reduceIte, StateT.run_bind, StateT.run_set,
            StateT.run_pure, pure_bind]
          exact ih (some st) true
  unfold guardPostCorrSm
  rw [StateT.run'_eq]
  exact smFsGuarded_iff_with.mpr (smFsGuardedWith_map Prod.fst (hgen oa false) fun _ _ _ => trivial)

theorem makesAtMostQueries_guardPostCorrSm {St Msg Coins C : Type}
    (A : Adversary St Msg Coins C) (q : ℕ) (hq : MakesAtMostQueries A q) :
    MakesAtMostQueries (guardPostCorrSm A) q := by
  have hgen : ∀ {α : Type} (oa : AdversaryComp St Msg Coins C α) (n : ℕ) (c : Bool),
      oa.IsQueryBoundP (· matches .inr _) n →
      ((simulateQ (guardPostCorrSmStep (St := St) (Msg := Msg) (Coins := Coins) (C := C)) oa).run c).IsQueryBoundP
        (· matches .inr _) n := by
    intro α oa
    induction oa using OracleComp.inductionOn with
    | pure a =>
      intro _ _ _
      trivial
    | query_bind t cont ih =>
      intro n c hqn
      rw [isQueryBoundP_query_bind_iff] at hqn
      rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
      rcases t with u | (sq | P)
      · change IsQueryBoundP
          ((liftM ((unifSpec + CryptoGames.SM.spec St Msg Coins C).query (.inl u)) :
              AdversaryComp St Msg Coins C _) >>=
            fun r => (pure (r, c) : AdversaryComp St Msg Coins C _) >>=
              fun z => (simulateQ guardPostCorrSmStep (cont z.1)).run z.2) _ _
        rw [isQueryBoundP_query_bind_iff]
        refine ⟨hqn.1, fun r => ?_⟩
        rw [pure_bind]
        exact ih r _ c (hqn.2 r)
      · simp only [guardPostCorrSmStep, StateT.run_bind, StateT.run_get, pure_bind]
        cases c with
        | true =>
          simp only [↓reduceIte, StateT.run_pure, pure_bind]
          have hsub := hqn.2 (smDefaultResp (St := St) (.inl sq))
          simp only [↓reduceIte] at hsub
          exact OracleComp.IsQueryBoundP.mono (ih _ (n - 1) true hsub) (Nat.sub_le n 1)
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_lift]
          change IsQueryBoundP
            ((liftM ((unifSpec + CryptoGames.SM.spec St Msg Coins C).query (.inr (.inl sq))) :
                AdversaryComp St Msg Coins C _) >>=
              fun r => (pure (r, false) : AdversaryComp St Msg Coins C _) >>=
                fun z => (simulateQ guardPostCorrSmStep (cont z.1)).run z.2) _ _
          rw [isQueryBoundP_query_bind_iff]
          refine ⟨hqn.1, fun r => ?_⟩
          rw [pure_bind]
          exact ih r _ false (hqn.2 r)
      · simp only [guardPostCorrSmStep, StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]
        change IsQueryBoundP
          ((liftM ((unifSpec + CryptoGames.SM.spec St Msg Coins C).query (.inr (.inr P))) :
              AdversaryComp St Msg Coins C (Option St)) >>=
            fun (r : Option St) =>
              (StateT.run
                (if r.isSome then (set true : StateT Bool (AdversaryComp St Msg Coins C) Unit) >>= fun _ => pure r
                  else pure r) c) >>=
                fun z => (simulateQ guardPostCorrSmStep (cont z.1)).run z.2)
          (· matches .inr _) n
        rw [isQueryBoundP_query_bind_iff]
        refine ⟨hqn.1, fun r => ?_⟩
        cases r with
        | none =>
          simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, pure_bind]
          exact ih none _ c (hqn.2 none)
        | some st =>
          simp only [Option.isSome_some, ↓reduceIte, StateT.run_bind, StateT.run_set,
            StateT.run_pure, pure_bind]
          exact ih (some st) _ true (hqn.2 (some st))
  unfold MakesAtMostQueries guardPostCorrSm
  rw [StateT.run'_eq]
  exact (OracleComp.isQueryBoundP_map_iff _ _ _).mpr (hgen A q false hq)

theorem smFsGuarded_simulateQ_stateT {St₁ Msg₁ Coins₁ C₁ St₂ Msg₂ Coins₂ C₂ σ α : Type}
    (impl : QueryImpl (unifSpec + CryptoGames.SM.spec St₁ Msg₁ Coins₁ C₁)
      (StateT σ (AdversaryComp St₂ Msg₂ Coins₂ C₂)))
    (hUnif : ∀ u s c, SmFsGuardedWith (fun c' _ => c' = c) c ((impl (.inl u)).run s))
    (hNonCorr : ∀ sq s, SmNoCorr ((impl (.inr (.inl sq))).run s))
    (hCorr : ∀ P s c, SmFsGuardedWith
      (fun c' z => (z.1 = none → c' = c) ∧ (z.1.isSome → c' = true)) c
      ((impl (.inr (.inr P))).run s))
    {corr : Bool} (oa : AdversaryComp St₁ Msg₁ Coins₁ C₁ α) (hfs : SmFsGuarded corr oa) (s : σ) :
    SmFsGuarded corr ((simulateQ impl oa).run s) := by
  induction oa using OracleComp.inductionOn generalizing corr s with
  | pure a => trivial
  | query_bind q cont ih =>
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    rw [smFsGuarded_iff_with]
    rcases q with u | (sq | P)
    · refine smFsGuardedWith_bind (hUnif u s corr) fun c' z hc' => ?_
      subst hc'
      exact smFsGuarded_iff_with.mp (ih z.1 (hfs z.1) z.2)
    · rcases hfs with ⟨rfl, hcont⟩
      refine smFsGuardedWith_bind (smFsGuardedWith_of_smNoCorr (hNonCorr sq s)) fun c' z hc' => ?_
      subst hc'
      exact smFsGuarded_iff_with.mp (ih z.1 (hcont z.1) z.2)
    · refine smFsGuardedWith_bind (hCorr P s corr) fun c' z hz => ?_
      cases hr : z.1 with
      | none =>
        have hc' := hz.1 hr
        subst hc'
        exact smFsGuarded_iff_with.mp (ih none hfs.1 z.2)
      | some st =>
        have hc' := hz.2 (by simp [hr])
        subst hc'
        exact smFsGuarded_iff_with.mp (ih (some st) (hfs.2 st) z.2)

theorem smFsGuarded_refuseCorrB0 {St Msg Coins C : Type} [DecidableEq C]
    (A : Adversary St Msg Coins C) (hfs : SmFsGuarded false A) :
    SmFsGuarded false A.refuseCorrB0 := by
  unfold CryptoGames.SM.Adversary.refuseCorrB0
  rw [StateT.run'_eq, smFsGuarded_iff_with]
  refine smFsGuardedWith_map Prod.fst (smFsGuarded_iff_with.mp
    (smFsGuarded_simulateQ_stateT CryptoVerification.E2E.RefuseCorrB0.refuseCorrB0Impl
      (fun u rs c => by
        change SmFsGuardedWith _ c (OracleComp.queryBind (.inl u) fun r => pure (r, rs)); intro r; rfl)
      ?_ ?_ A hfs {})) fun _ _ _ => trivial
  · intro sq rs
    rcases sq with (((⟨P, m, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) <;>
      (simp only [CryptoVerification.E2E.RefuseCorrB0.refuseCorrB0Impl, QueryImpl.add_apply_inr,
         QueryImpl.add_apply_inl, CryptoVerification.E2E.RefuseCorrB0.refuseTransmit,
         CryptoVerification.E2E.RefuseCorrB0.refuseChall, CryptoVerification.E2E.RefuseCorrB0.refuseDeliver,
         CryptoVerification.E2E.RefuseCorrB0.refuseInject, CryptoGames.SM.transmitQuery,
         CryptoGames.SM.challQuery, CryptoGames.SM.deliverQuery, CryptoGames.SM.injectQuery,
         StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind];
       exact isQueryBoundP_zero_bind (smNoCorr_query _ (by simp [isSmCorrQuery])) fun res => by
         cases res with | none => simp | some rr => first | (cases rr <;> simp) | simp)
  · intro P rs c
    change SmFsGuardedWith _ c ((CryptoVerification.E2E.RefuseCorrB0.refuseCorr P).run rs)
    unfold CryptoVerification.E2E.RefuseCorrB0.refuseCorr
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    split_ifs
    · exact ⟨fun _ => rfl, fun h => by simp at h⟩
    · simp only [StateT.run_lift]
      exact smFsGuardedWith_bind (smFsGuardedWith_corrQuery P c) fun _ _ hr => hr

theorem smFsGuarded_challSim {St Msg Coins C : Type} [DecidableEq Msg] [DecidableEq C]
    (Δ qep : ℕ) (A : Adversary St Msg Coins C) (hfs : SmFsGuarded false A) :
    SmFsGuarded false (CryptoGames.SM.Thm1.challSim Δ qep A) := by
  unfold CryptoGames.SM.Thm1.challSim CryptoGames.SM.Thm1.simRun
  rw [smFsGuarded_iff_with]
  refine smFsGuardedWith_bind (P := fun _ _ => True)
    (smFsGuardedWith_bind (by rw [← liftComp_eq_liftM]; exact smFsGuardedWith_of_liftComp_unif ($ᵗ Bool) false)
      fun c₁ b hc₁ => by
        subst hc₁
        exact smFsGuardedWith_bind (P := fun _ _ => True)
          (smFsGuardedWith_map Prod.fst (smFsGuarded_iff_with.mp (smFsGuarded_simulateQ_stateT _
            (fun u s c =>
              by change SmFsGuardedWith _ c (OracleComp.queryBind (.inl u) fun r => pure (r, s)); intro r; rfl)
            (fun sq s => smNoCorr_challSim_nonCorr Δ qep _ _ sq s)
            (fun P s c => by
              simp only [CryptoGames.SM.Thm1.simImpl, CryptoGames.SM.Thm1.simOracles, CryptoGames.SM.Thm1.simCorr,
                QueryImpl.add_apply_inr, StateT.run_bind, StateT.run_get, StateT.run_lift, bind_assoc, pure_bind]
              exact smFsGuardedWith_bind (smFsGuardedWith_corrQuery P c) fun _ r hr => by
                cases r <;> simp only [Option.isSome_none, Option.isSome_some, Bool.false_eq_true, ↓reduceIte,
                  StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind] <;> exact hr) A hfs _))
            fun _ _ _ => trivial) fun _ _ _ => trivial) fun _ _ _ => trivial

theorem smFsGuarded_privRedB {St Msg Coins C : Type} [DecidableEq Msg] [DecidableEq C]
    (Δ qep i : ℕ) (blank : Msg → Msg) (A : Adversary St Msg Coins C) (hfs : SmFsGuarded false A) :
    SmFsGuarded false (CryptoGames.SM.ThmB.privRedB Δ qep i blank A) := by
  unfold CryptoGames.SM.ThmB.privRedB CryptoGames.SM.ThmB.simRun
  rw [smFsGuarded_iff_with]
  refine smFsGuardedWith_bind (P := fun _ _ => True)
    (smFsGuardedWith_bind (by rw [← liftComp_eq_liftM]; exact smFsGuardedWith_of_liftComp_unif ($ᵗ Bool) false)
      fun c₁ b hc₁ => by
        subst hc₁
        exact smFsGuardedWith_bind (P := fun _ _ => True)
          (smFsGuardedWith_map Prod.fst (smFsGuarded_iff_with.mp (smFsGuarded_simulateQ_stateT _
            (fun u s c =>
              by change SmFsGuardedWith _ c (OracleComp.queryBind (.inl u) fun r => pure (r, s)); intro r; rfl)
            (fun sq s => smNoCorr_privRedB_nonCorr Δ qep _ _ sq s)
            (fun P s c => by
              simp only [CryptoGames.SM.ThmB.simImpl, CryptoGames.SM.ThmB.simOracles, CryptoGames.SM.ThmB.simCorr,
                QueryImpl.add_apply_inr, StateT.run_bind, StateT.run_get, StateT.run_lift, bind_assoc, pure_bind]
              exact smFsGuardedWith_bind (smFsGuardedWith_corrQuery P c) fun _ r hr => by
                cases r <;> simp only [Option.isSome_none, Option.isSome_some, Bool.false_eq_true, ↓reduceIte,
                  StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind] <;> exact hr) A hfs _))
            fun _ _ _ => trivial) fun _ _ _ => trivial) fun _ _ _ => trivial

theorem smFsGuarded_simFig8ClampSanHalted {PQ Pt : Type} [DecidableEq Pt] [Zero Pt]
    (P : Params PQ (BitVec 512)) (K : MlKem) (ℓ : ℕ)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep B T Kc Bsk : ℕ)
    (A : Adversary (GhostState PQ) (Plain ℓ) (BitVec 512) Bytes)
    (hfs : SmFsGuarded false A) :
    SmFsGuarded false (simFig8ClampSanHalted P K ℓ Dh encPt encT decT lam qep B T Kc Bsk A) := by
  unfold simFig8ClampSanHalted
  rw [smFsGuarded_iff_with]
  refine smFsGuardedWith_bind (by
    rw [← liftComp_eq_liftM]
    exact smFsGuardedWith_of_liftComp_unif ($ᵗ BitVec 256) false) fun c₁ pqrKey hc₁ => ?_
  subst hc₁
  refine smFsGuardedWith_map Prod.fst (smFsGuarded_iff_with.mp
    (smFsGuarded_simulateQ_stateT _ ?_
      (fun sq ⟨sC, tr⟩ => smNoCorr_simFig8OracleSanHalted_nonCorr P K Dh encPt encT decT lam qep B T Kc Bsk sq sC tr)
      ?_ A hfs _)) fun _ _ _ => trivial
  · intro u ⟨sC, tr⟩ c
    simp only [simFig8OracleSanHalted, simFig8OracleSan, QueryImpl.add_apply_inl,
      StateT.run_mk, StateT.run_lift, map_eq_bind_pure_comp, bind_assoc]
    change SmFsGuardedWith _ c (OracleComp.queryBind (.inl u) fun r => pure (r, (sC, tr)))
    intro r
    rfl
  · intro Q ⟨sC, tr⟩ c
    simp only [simFig8OracleSanHalted, simFig8OracleSan, QueryImpl.add_apply_inr,
      StateT.run_mk, semHandleHookDedupS, semCorrHookTGB]
    by_cases href : (sC.base.stopped || sC.base.mir.win || !(sC.base.mir.corrAllowed Q) ||
        CryptoGames.Ratchet.LibsignalSim.inReceiveOnlyEpoch sC.base.mir Q ||
        !(CryptoGames.SM.noAliceCorrWhileAliceBelowEpoch10 sC.base.mir Q)) = true
    · simp only [href, ↓reduceIte, map_pure]
      exact ⟨fun _ => rfl, fun h => by simp at h⟩
    · simp only [Bool.eq_false_iff.mpr href, Bool.false_eq_true, ↓reduceIte, fig8IdSemHook,
        map_eq_bind_pure_comp, bind_assoc, pure_bind]
      refine smFsGuardedWith_bind (smFsGuardedWith_corrQuery Q c) fun c' r hr => ?_
      cases r with
      | none =>
        simp only [Option.map_none, pure_bind, Function.comp_apply, Prod.map_apply, id_eq]
        exact ⟨fun _ => hr.1 rfl, fun h => by simp at h⟩
      | some fig8st =>
        simp only [Option.map_some, pure_bind, Function.comp_apply, Prod.map_apply, id_eq]
        exact ⟨fun h => (nomatch h), fun _ => hr.2 (by simp)⟩

theorem smFsGuarded_simFig8RedProgHalted_eval {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ℓ : ℕ} (hℓ : ℓ < 10 ^ 6)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep q : ℕ)
    (A : Adversary (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
    (hq : MakesAtMostQueries A q) (hfs : SmFsGuarded false A) :
    SmFsGuarded false ((v1SessionRedsHaltedRaw ℓ C K idA idB Dh encPt encT decT lam qep q).simFig8.eval
      (fun _ => A) ()) := by
  rw [CryptoVerification.E2E.v1SessionRedsHaltedRaw_eq]
  dsimp only
  rw [simFig8RedProgHalted_eval_san hℓ C K idA idB Dh encPt encT decT lam qep q A hq]
  exact smFsGuarded_simFig8ClampSanHalted (paramsV1 C K idA idB) K ℓ Dh encPt encT decT lam qep
    (2 ^ 32 + q + 2) (50000 * q) (25001 * q + 25000) (25000 * q) A hfs

end FsGuardedHelpers

/-! ## 3. No-leak invariants: `hiddenSaltGameTrackHalted = 0` and `tL = some l` vanishes -/

section NoLeakInvariants

private theorem mem_support_simulateQ_stateT_fst {ι : Type} {spec : OracleSpec ι} {σ α : Type}
    (impl : QueryImpl spec (StateT σ ProbComp)) (oa : OracleComp spec α)
    (P : α → Prop) (hP : ∀ a ∈ support oa, P a) (s : σ)
    {z : α × σ} (hz : z ∈ support ((simulateQ impl oa).run s)) : P z.1 := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure a =>
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact hP a (by simp)
  | query_bind q cont ih =>
    simp only [simulateQ_query_bind, StateT.run_bind, mem_support_bind_iff] at hz
    rcases hz with ⟨⟨u, s'⟩, _, hz'⟩
    exact ih u (fun a ha => hP a (by rw [mem_support_bind_iff]; exact ⟨u, mem_support_query q u, ha⟩)) s' hz'

private theorem epMgmt_tL_none {St Msg C : Type} (s s₁ : GameState St Msg C) (Δ qep : ℕ)
    (P : Party) (bad : Bool) (htL : s.tL = none)
    (h : s.epMgmt Δ qep P bad = some s₁) : s₁.tL = none := by
  unfold GameState.epMgmt GameState.safeCh CryptoGames.SM.healedBy at h
  simp only [htL, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at h
  split_ifs at h <;> cases h <;> first | exact htL | rfl

private theorem epMgmt_tL_leaks_eq {St Msg C : Type} (s s₁ : GameState St Msg C) (Δ qep : ℕ)
    (P : Party) (bad : Bool) (htL : s.tL = none) (hleaks : s.leaks = [])
    (h : s.epMgmt Δ qep P bad = some s₁) :
    s₁.tL = none ∧ s₁.leaks = [] := by
  unfold GameState.epMgmt GameState.safeCh CryptoGames.SM.healedBy at h
  simp only [htL, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at h
  split_ifs at h <;> cases h <;> first | exact ⟨htL, hleaks⟩ | exact ⟨rfl, hleaks⟩

private theorem safeInj_eq_true_of_tL_none {St Msg C : Type} (s : GameState St Msg C) (Δ : ℕ)
    (htL : s.tL = none) : s.safeInj Δ = true := by
  unfold GameState.safeInj CryptoGames.SM.healedBy
  rw [htL]

private theorem canon_eq_none_of_leaks_nil {St Msg C : Type} (t : ℕ) (s : GameState St Msg C)
    (hleaks : s.leaks = []) : canon t s = none := by
  unfold canon
  rw [hleaks]
  rfl

private theorem evalDist_eq_zero_of_forall_mem_support_false (c : ProbComp Bool)
    (h : ∀ b ∈ support c, b = false) : 𝒟[c] {true} = 0 := by
  have heq : 𝒟[c] = 𝒟[(pure false : ProbComp Bool)] := by
    rw [← bind_pure c, evalDist_bind_congr_of_support c pure (fun _ => pure false)]
    · exact OracleComp.evalDist_bind_const c (pure false)
    · intro b hb
      rw [h b hb]
  rw [heq]
  simp

/-- Under `SmFsGuarded false`, `hiddenSaltGameTrackHalted` NEVER invokes `probeHook.probe`
(real `corr-P` calls `simCorrC` which only uses `H.lift`, and no non-`corr` query runs after a
successful `corr-P`), so its true probability is identically `0` (eliminating all `DeliverForge` /
DDH-based hidden-salt terms). -/
theorem hiddenSaltGameTrackHalted_eq_zero_of_smFsGuarded
    {PQ Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited PQ]
    (P : Params PQ (BitVec 512)) (K : MlKem) (ℓ : ℕ) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idOf : Party → IdentityKey) (lam : Pt) (qep : ℕ)
    (A : Adversary (GhostState PQ) (Plain ℓ) (BitVec 512) Bytes)
    (hfs : SmFsGuarded false A) :
    𝒟[hiddenSaltGameTrackHalted P K ℓ Dh encPt encT decT idOf lam qep A] {true} = 0 := by
  let fig := lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam
  let fs := lFS P.C P.codec ℓ encT idOf 25000
  let H := probeHook fig (qep + 1)
  have hlift : ∀ {α : Type} (x : Fig8Comp Pt ℓ α)
      (gh : GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt) × Bool),
      gh.2 = false → ∀ z ∈ support ((H.lift x).run gh), z.2.2 = false := by
    intro α x gh hgh z hz
    dsimp only [H, probeHook, StateT.run] at hz
    rw [mem_support_bind_iff] at hz
    rcases hz with ⟨⟨a, g'⟩, _, hz⟩
    rw [support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact hgh
  have hRunBase : ∀ {α : Type}
      (m : StateT (CryptoGames.Ratchet.LibsignalSim.SimState PQ Pt ℓ) (Fig8Comp Pt ℓ) α)
      (hm : ∀ (s0 : CryptoGames.Ratchet.LibsignalSim.SimState PQ Pt ℓ), s0.mir.tL = none →
        ∀ u ∈ support (m.run s0), u.2.mir.tL = none)
      (sC : LibsignalToModularSchemeSimState PQ Pt ℓ)
      (gh : GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt) × Bool),
      sC.base.mir.tL = none → gh.2 = false →
      ∀ z ∈ support (((runOnBaseState H m).run sC).run gh),
        z.1.2.base.mir.tL = none ∧ z.2.2 = false := by
    intro α m hm sC gh htL hgh z hz
    unfold runOnBaseState at hz
    change z ∈ support ((H.lift (m.run sC.base) >>= fun ab =>
        pure ((ab.1, { sC with base := ab.2 }))).run gh) at hz
    rw [StateT.run_bind, mem_support_bind_iff] at hz
    rcases hz with ⟨⟨⟨a, b'⟩, gh'⟩, h1, h2⟩
    simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at h2
    subst h2
    have hgh' := hlift (m.run sC.base) gh hgh ((a, b'), gh') h1
    dsimp only [H, probeHook, StateT.run] at h1
    rw [mem_support_bind_iff] at h1
    rcases h1 with ⟨⟨⟨a1, b1⟩, g1⟩, hsim, hpure⟩
    rw [support_pure, Set.mem_singleton_iff] at hpure
    injection hpure with h11 _; injection h11 with _ hb1; subst hb1
    exact ⟨mem_support_simulateQ_stateT_fst _ (m.run sC.base)
      (fun u => u.2.mir.tL = none) (hm sC.base htL) gh.1 hsim, hgh'⟩
  have hFwdBase : ∀ Q c (s0 : CryptoGames.Ratchet.LibsignalSim.SimState PQ Pt ℓ),
      s0.mir.tL = none → ∀ u ∈ support ((fwd (PQ := PQ) (Pt := Pt) (ℓ := ℓ) Q c).run s0),
        u.2.mir.tL = none := by
    intro Q c s0 htL u hu
    unfold fwd at hu
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at hu
    split_ifs at hu <;>
      (simp only [CryptoGames.Ratchet.LibsignalSim.liftQ, StateT.run_lift, mem_support_bind_iff,
        support_pure, Set.mem_singleton_iff] at hu; rcases hu with ⟨_, _, rfl⟩; exact htL)
  have hAnsBase : ∀ Q w isDel ci? T pq' res (s0 : CryptoGames.Ratchet.LibsignalSim.SimState PQ Pt ℓ),
      s0.mir.tL = none →
      ∀ u ∈ support ((onAnswer (PQ := PQ) (Pt := Pt) (ℓ := ℓ) (qep := qep) Q w isDel ci? T pq' res).run s0),
        u.2.mir.tL = none := by
    intro Q w isDel ci? T pq' res s0 htL u hu
    unfold onAnswer at hu
    rcases res with _ | (_ | ⟨t, i, pm⟩)
    · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hu
      subst hu
      exact htL
    · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hu
      subst hu
      exact htL
    · unfold onAccept at hu
      simp only [StateT.run_bind, StateT.run_get, pure_bind] at hu
      split_ifs at hu
      · cases htr : s0.mir.inTransit Q.other w <;>
          (simp only [htr, StateT.run_bind, StateT.run_pure, support_pure,
            Set.mem_singleton_iff] at hu; subst hu; exact htL)
      all_goals
        (simp only [StateT.run_bind, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hu; subst hu; exact htL)
  have hFwdAns : ∀ Q w isDel ci? T pq' c'
      (sC : LibsignalToModularSchemeSimState PQ Pt ℓ)
      (gh : GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt) × Bool),
      sC.base.mir.tL = none → gh.2 = false →
      ∀ z ∈ support (((fwdAnswerC (PQ := PQ) (Pt := Pt) (ℓ := ℓ) (qep := qep) (fig := fig)
          (fs := fs) (H := H) Q w isDel ci? T pq' c').run sC).run gh),
        z.1.2.base.mir.tL = none ∧ z.2.2 = false := by
    intro Q w isDel ci? T pq' c' sC gh htL hgh z hz
    unfold fwdAnswerC at hz
    simp only [StateT.run_bind, mem_support_bind_iff] at hz
    rcases hz with ⟨⟨⟨res, sC1⟩, gh1⟩, h1, h2⟩
    have ⟨htL1, hgh1⟩ := hRunBase (fwd Q c') (hFwdBase Q c') sC gh htL hgh _ h1
    rcases res with _ | (_ | ⟨t, i, pm⟩)
    · exact hRunBase _ (hAnsBase Q w isDel ci? T pq' none) sC1 gh1 htL1 hgh1 z h2
    · exact hRunBase _ (hAnsBase Q w isDel ci? T pq' (some .rejected)) sC1 gh1 htL1 hgh1 z h2
    · simp only [StateT.run_bind, StateT.run_modify, pure_bind] at h2
      exact hRunBase _ (hAnsBase Q w isDel ci? T pq' (some (.accepted t i pm)))
        { sC1 with kept := Function.update sC1.kept Q (CryptoGames.Ratchet.LibsignalSimC.Kept.recv fig fs c' (sC1.kept Q)) }
        gh1 htL1 hgh1 z h2
  have hRecv : ∀ Q w isDel
      (sC : LibsignalToModularSchemeSimState PQ Pt ℓ)
      (gh : GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt) × Bool),
      sC.base.mir.tL = none → gh.2 = false →
      ∀ z ∈ support (((guardC (simRecvC (P := P) (encT := encT) (decT := decT) (qep := qep)
          (fig := fig) (fs := fs) (H := H) Q w isDel)).run sC).run gh),
        z.1.2.base.mir.tL = none ∧ z.2.2 = false := by
    intro Q w isDel sC gh htL hgh z hz
    have hFwdC : ∀ ci? T pq' hC c' (sC0 : LibsignalToModularSchemeSimState PQ Pt ℓ),
        sC0.base.mir.tL = none →
        ∀ z ∈ support (((fwdC (P := P) (qep := qep) (fig := fig) (fs := fs) (H := H)
            Q w isDel ci? T pq' hC c').run sC0).run gh),
          z.1.2.base.mir.tL = none ∧ z.2.2 = false := by
      intro ci? T pq' hC c' sC0 htL0 z hz'
      unfold fwdC at hz'
      simp only [StateT.run_bind, StateT.run_get, pure_bind] at hz'
      cases hC with
      | none => exact hFwdAns Q w isDel ci? T pq' c' sC0 gh htL0 hgh z hz'
      | some c =>
        simp only [safeInj_eq_true_of_tL_none _ 3 htL0, Bool.not_true, Bool.and_false,
          Bool.false_eq_true, ↓reduceIte] at hz'
        exact hFwdAns Q w isDel ci? T pq' c' sC0 gh htL0 hgh z hz'
    have hFwdEvictC : ∀ T pq' c' (sC0 : LibsignalToModularSchemeSimState PQ Pt ℓ),
        sC0.base.mir.tL = none →
        ∀ z ∈ support (((fwdEvictC (PQ := PQ) (Pt := Pt) (ℓ := ℓ) (qep := qep) (fig := fig)
            (fs := fs) (H := H) Q w isDel T pq' c').run sC0).run gh),
          z.1.2.base.mir.tL = none ∧ z.2.2 = false := by
      intro T pq' c' sC0 htL0 z hz'
      unfold fwdEvictC at hz'
      simp only [StateT.run_bind, StateT.run_get, pure_bind] at hz'
      rw [safeInj_eq_true_of_tL_none _ 3 htL0] at hz'
      simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hz'
      exact hFwdAns Q w isDel none T pq' c' sC0 gh htL0 hgh z hz'
    unfold guardC at hz
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at hz
    split_ifs at hz
    · simp only [StateT.run_pure, mem_support_pure_iff] at hz
      subst hz
      exact ⟨htL, hgh⟩
    unfold simRecvC at hz
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at hz
    cases hw : sC.base.mir.win with
    | true =>
      simp only [hw, ↓reduceIte, StateT.run_pure, mem_support_pure_iff] at hz
      subst hz
      exact ⟨htL, hgh⟩
    | false =>
      simp only [hw, Bool.false_eq_true, ↓reduceIte] at hz
      cases hdel : (isDel && (sC.base.mir.inTransit Q.other w).isNone) with
      | true =>
        simp only [hdel, ↓reduceIte, StateT.run_pure, mem_support_pure_iff] at hz
        subst hz
        exact ⟨htL, hgh⟩
      | false =>
        simp only [hdel, Bool.false_eq_true, ↓reduceIte] at hz
        cases hinj :
          (!isDel &&
            ((sC.base.mir.inTransit Q.other w).isSome || !(sC.base.mir.safeInj 3) ||
              !(ratchetKeyAdmissible P.codec decT encT w))) with
        | true =>
          simp only [hinj, ↓reduceIte, StateT.run_pure, mem_support_pure_iff] at hz
          subst hz
          exact ⟨htL, hgh⟩
        | false =>
          simp only [hinj, Bool.false_eq_true, ↓reduceIte] at hz
          by_cases hlen : w.length < 9
          · simp only [hlen, ↓reduceIte, StateT.run_pure, mem_support_pure_iff] at hz
            subst hz
            exact ⟨htL, hgh⟩
          simp only [hlen, ↓reduceIte] at hz
          cases hpar : (CryptoGames.LibsignalSession.signalWireCodec P.codec).parse (w.take (w.length - 8)) with
          | none =>
            simp only [hpar, StateT.run_pure, mem_support_pure_iff] at hz
            subst hz
            exact ⟨htL, hgh⟩
          | some hm =>
            simp only [hpar] at hz
            cases haddr : (!(CryptoGames.LibsignalAead.addressCheckPasses hm.1.addresses (P.expectedAddrs Q))) with
            | true =>
              simp only [haddr, ↓reduceIte, StateT.run_pure, mem_support_pure_iff] at hz
              subst hz
              exact ⟨htL, hgh⟩
            | false =>
              simp only [haddr, Bool.false_eq_true, ↓reduceIte] at hz
              cases hpan : P.spqr.recvPanics (sC.base.pq Q) hm.1.pqRatchet with
              | true =>
                simp only [hpan, ↓reduceIte, StateT.run_pure, mem_support_pure_iff] at hz
                subst hz
                exact ⟨htL, hgh⟩
              | false =>
                simp only [hpan, Bool.false_eq_true, ↓reduceIte] at hz
                cases hspqr : P.spqr.recv (sC.base.pq Q) hm.1.pqRatchet with
                | error _ =>
                  simp only [hspqr, StateT.run_pure, mem_support_pure_iff] at hz
                  subst hz
                  exact ⟨htL, hgh⟩
                | ok val =>
                  simp only [hspqr] at hz
                  cases hci : (sC.base.chains Q).findIdx? (fun g => g.key == some hm.1.senderRatchetKey) with
                  | some ci =>
                    simp only [hci] at hz
                    cases hrej : ((sC.base.chains Q).getD ci ⟨none, 0, 0, []⟩).rejects (hm.1.counter.toNat + 1) with
                    | true =>
                      simp only [hrej, ↓reduceIte, StateT.run_pure, mem_support_pure_iff] at hz
                      subst hz
                      exact ⟨htL, hgh⟩
                    | false =>
                      simp only [hrej, Bool.false_eq_true, ↓reduceIte] at hz
                      exact hFwdC (some ci) hm.1.senderRatchetKey val.1 _ _ sC htL z hz
                  | none =>
                    simp only [hci] at hz
                    let honestC :=
                      (sC.base.honest.find? fun wc => wc.1 == w && Party.senderOf wc.2.1.1 == Q.other).map (·.2)
                    let evicted := (honestC.map fun c => decide (c.1.1 ≠ sC.base.mir.epoch Q + 1)) == some true
                    let spkAmb := Q == Party.A && (sC.base.chains Q).any (·.key.isNone)
                    cases hev1 :
                      (evicted &&
                        (honestC.map fun c =>
                          decide (c.2.2.2 = CryptoGames.effectiveHkdfSalt32 val.2)) == some true) with
                    | true =>
                      simp only [honestC, evicted] at hev1
                      simp only [hev1, ↓reduceIte, StateT.run_pure, mem_support_pure_iff] at hz
                      subst hz
                      exact ⟨htL, hgh⟩
                    | false =>
                      simp only [honestC, evicted] at hev1; simp only [hev1, Bool.false_eq_true, ↓reduceIte] at hz
                      cases hzero : (decT hm.1.senderRatchetKey == some 0) with
                      | true =>
                        simp only [hzero, ↓reduceIte, StateT.run_pure, mem_support_pure_iff] at hz
                        subst hz
                        exact ⟨htL, hgh⟩
                      | false =>
                        simp only [hzero, Bool.false_eq_true, ↓reduceIte] at hz
                        cases hamb : (CryptoGames.Ratchet.LibsignalSim.inReceiveOnlyEpoch sC.base.mir Q || spkAmb) <;>
                        · simp only [spkAmb] at hamb
                          simp only [hamb, ↓reduceIte, StateT.run_bind, StateT.run_modify, pure_bind] at hz
                          cases hlim :
                            (CryptoGames.Ratchet.LibsignalSim.inReceiveOnlyEpoch sC.base.mir Q || 25000 <
                              hm.1.counter.toNat + 1 - 1 || 2 ^ 32 ≤ hm.1.counter.toNat + 1) with
                          | true =>
                            simp only [hlim, ↓reduceIte, StateT.run_pure, mem_support_pure_iff] at hz
                            subst hz
                            exact ⟨htL, hgh⟩
                          | false =>
                            simp only [hlim, Bool.false_eq_true, ↓reduceIte] at hz
                            cases hT : decT hm.1.senderRatchetKey with
                            | none =>
                              simp only [hT, StateT.run_pure, mem_support_pure_iff] at hz
                              subst hz
                              exact ⟨htL, hgh⟩
                            | some T₀ =>
                              simp only [hT] at hz
                              cases hev : evicted with
                              | true =>
                                simp only [honestC, evicted] at hev
                                simp only [hev, ↓reduceIte] at hz
                                exact hFwdEvictC hm.1.senderRatchetKey val.1 _ _ (by exact htL) z hz
                              | false =>
                                simp only [honestC, evicted] at hev
                                simp only [hev, Bool.false_eq_true, ↓reduceIte] at hz
                                exact hFwdC none hm.1.senderRatchetKey val.1 _ _ _ (by exact htL) z hz
  have hLiftStep : ∀ {α σ : Type} (m : Fig8Comp Pt ℓ α) (s0 : σ)
      (gh0 : GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt) × Bool),
      gh0.2 = false →
      ∀ z ∈ support (((StateT.lift (H.lift m) : StateT σ _ α).run s0).run gh0),
        z.1.2 = s0 ∧ z.2.2 = false := by
    intro α σ m s0 gh0 hgh0 z hz
    simp only [StateT.run_lift, StateT.run_bind, mem_support_bind_iff, StateT.run_pure, mem_support_pure_iff] at hz
    rcases hz with ⟨⟨a, gh1⟩, h1, hEq⟩
    subst hEq
    exact ⟨rfl, hlift m gh0 hgh0 (a, gh1) h1⟩
  have hSend : ∀ Q m chal r sC tr gh,
      sC.base.mir.tL = none → gh.2 = false →
      ∀ z ∈ support (((simSendCTrackHalted P K qep fig H Q m chal r).run (sC, tr)).run gh),
        z.1.2.1.base.mir.tL = none ∧ z.2.2 = false := by
    intro Q m chal r sC tr gh htL hgh z hz
    unfold simSendCTrackHalted at hz
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at hz
    split_ifs at hz
    · simp only [StateT.run_pure, mem_support_pure_iff] at hz
      subst hz
      exact ⟨htL, hgh⟩
    cases hep : sC.base.mir.epMgmt 3 qep Q r.isSome with
    | none =>
      simp only [hep, StateT.run_pure, mem_support_pure_iff] at hz
      subst hz
      exact ⟨htL, hgh⟩
    | some s₁ =>
      have htL1 := epMgmt_tL_none sC.base.mir s₁ 3 qep Q r.isSome htL hep
      simp only [hep] at hz
      cases hcs : (chal.isSome && !(s₁.safeCh 3 Q)) with
      | true =>
        simp only [hcs, ↓reduceIte, StateT.run_pure, mem_support_pure_iff] at hz
        subst hz
        exact ⟨htL, hgh⟩
      | false =>
        simp only [hcs, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, mem_support_bind_iff] at hz
        rcases hz with ⟨⟨⟨rq, st1⟩, gh1⟩, h1, hz⟩
        have ⟨hSt1, hgh1⟩ := hLiftStep _ (sC, tr) gh hgh _ h1
        subst hSt1
        cases hcand : (CryptoGames.LibsignalSM.Proofs.Refinement.stepKemFailSend P.C.F K tr Q rq).cand.isSome with
        | true =>
          simp only [hcand, ↓reduceIte, StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
            mem_support_pure_iff] at hz; subst hz; exact ⟨htL, hgh1⟩
        | false =>
          simp only [hcand, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, mem_support_bind_iff] at hz
          rcases hz with ⟨⟨⟨rc, st2⟩, gh2⟩, h2, hz⟩
          have ⟨hSt2, hgh2⟩ := hLiftStep _ (sC, tr) gh1 hgh1 _ h2
          subst hSt2
          cases hmk : CryptoGames.Ratchet.LibsignalSim.mkPub (P := P) sC.base Q rq
              (if s₁.epoch Q ≠ sC.base.mir.epoch Q then BitVec.ofNat 32 (sC.base.mir.idx Q - 1) else sC.base.pn Q) with
          | none =>
            simp only [hmk, StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
              mem_support_pure_iff] at hz; subst hz; exact ⟨htL, hgh2⟩
          | some val =>
            simp only [hmk, StateT.run_bind, mem_support_bind_iff] at hz
            rcases hz with ⟨⟨⟨res, st3⟩, gh3⟩, h3, hz⟩
            have ⟨hSt3, hgh3⟩ := hLiftStep _ (sC, tr) gh2 hgh2 _ h3
            subst hSt3
            cases res <;>
              (simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
                mem_support_pure_iff] at hz; subst hz; first | exact ⟨htL, hgh3⟩ | exact ⟨htL1, hgh3⟩)
  have hStep : ∀ q sC tr gh, ¬ isSmCorrQuery (St := GhostState PQ) q = true →
      sC.base.mir.tL = none → gh.2 = false →
      ∀ z ∈ support (((simImplCTrackHalted P K encT decT qep fig fs H Dh q).run (sC, tr)).run gh),
        z.1.2.1.base.mir.tL = none ∧ z.2.2 = false := by
    intro q sC tr gh hnq htL hgh z hz
    rcases q with u | ((((⟨Q, m, r⟩ | ⟨Q, m₀, m₁, r⟩) | ⟨Q, w⟩) | ⟨Q, w⟩) | Q)
    · simp only [simImplCTrackHalted, QueryImpl.add_apply_inl, StateT.run_lift, StateT.run_bind,
        mem_support_bind_iff, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
      rcases hz with ⟨⟨u', gh'⟩, h1, ⟨rfl, rfl⟩, rfl⟩; exact ⟨htL, hlift _ gh hgh (u', gh') h1⟩
    · exact hSend Q m none r sC tr gh htL hgh z hz
    · exact hSend Q m₀ (some m₁) r sC tr gh htL hgh z hz
    · simp only [simImplCTrackHalted, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
        StateT.run_bind, StateT.run_get, StateT.run_lift, StateT.run_set, StateT.run_pure,
        pure_bind, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
      rcases hz with ⟨_, ⟨_, ⟨⟨⟨res, sC1⟩, gh0⟩, h1, rfl⟩, rfl⟩, h2⟩
      have ⟨htL', hgh'⟩ := hRecv Q w true sC gh htL hgh ((res, sC1), gh0) h1
      dsimp only at h2
      rcases res with _ | (_ | ⟨_, _, _⟩)
      · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at h2
        subst h2
        exact ⟨htL', hgh'⟩
      · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at h2
        subst h2
        exact ⟨htL', hgh'⟩
      · cases hj : sC.base.honest.reverse.findIdx?
            (fun wc => wc.1 == w && Party.senderOf wc.2.1.1 == Q.other) <;>
          (simp only [hj, StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
            support_pure, Set.mem_singleton_iff] at h2; subst h2; exact ⟨htL', hgh'⟩)
    · simp only [simImplCTrackHalted, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
        StateT.run_bind, StateT.run_get, StateT.run_lift, StateT.run_set, StateT.run_pure,
        pure_bind, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
      rcases hz with ⟨_, ⟨⟨a1, gh0⟩, h1, rfl⟩, rfl⟩
      exact hRecv Q w false sC gh htL hgh (a1, gh0) h1
    · exact absurd rfl hnq
  have hCorr : ∀ Q sC tr gh, gh.2 = false →
      ∀ z ∈ support (((simImplCTrackHalted P K encT decT qep fig fs H Dh (.inr (.inr Q))).run
          (sC, tr)).run gh),
        (z.1.1 = none → z.1.2.1.base.mir.tL = sC.base.mir.tL) ∧ z.2.2 = false := by
    intro Q sC tr gh hgh z hz
    simp only [simImplCTrackHalted, QueryImpl.add_apply_inr, StateT.run_bind, StateT.run_get,
      StateT.run_lift, StateT.run_set, StateT.run_pure, pure_bind, mem_support_bind_iff,
      support_pure, Set.mem_singleton_iff] at hz
    rcases hz with ⟨_, ⟨⟨⟨r, sC1⟩, gh1⟩, h1, rfl⟩, rfl⟩
    dsimp only
    unfold guardC at h1; simp only [StateT.run_bind, StateT.run_get, pure_bind] at h1
    split_ifs at h1
    · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at h1
      rcases h1 with ⟨⟨rfl, rfl⟩, rfl⟩; exact ⟨fun _ => rfl, hgh⟩
    · unfold simCorrC at h1
      simp only [StateT.run_bind, StateT.run_get, pure_bind] at h1
      by_cases href : (sC.base.mir.win || !(sC.base.mir.corrAllowed Q) ||
          CryptoGames.Ratchet.LibsignalSim.inReceiveOnlyEpoch sC.base.mir Q ||
          !(CryptoGames.SM.noAliceCorrWhileAliceBelowEpoch10 sC.base.mir Q)) = true
      · simp only [href, ↓reduceIte, StateT.run_pure, support_pure, Set.mem_singleton_iff] at h1
        rcases h1 with ⟨⟨rfl, rfl⟩, rfl⟩; exact ⟨fun _ => rfl, hgh⟩
      · simp only [Bool.eq_false_iff.mpr href, Bool.false_eq_true, ↓reduceIte,
          CryptoGames.Ratchet.LibsignalSimC.liftC, StateT.run_bind, StateT.run_lift,
          mem_support_bind_iff] at h1
        rcases h1 with ⟨⟨⟨res, sC0⟩, gh0⟩, hlift0, h2⟩
        simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hlift0
        rcases hlift0 with ⟨⟨res0, gh0'⟩, hlift', ⟨rfl, rfl⟩, rfl⟩
        have hgh0 := hlift _ gh hgh _ hlift'
        cases res <;>
          (simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
            support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at h2; rcases h2 with ⟨⟨hreq, rfl⟩, rfl⟩;
           first | exact ⟨fun _ => rfl, hgh0⟩ | exact ⟨fun h => (by rw [hreq] at h; cases h), hgh0⟩)
  have hSim : ∀ {α : Type} (oa : AdversaryComp (GhostState PQ) (Plain ℓ) (BitVec 512) Bytes α)
      (corr : Bool), SmFsGuarded corr oa →
      ∀ sC tr gh, (corr = false → sC.base.mir.tL = none) → gh.2 = false →
      ∀ z ∈ support (((simulateQ (simImplCTrackHalted P K encT decT qep fig fs H Dh) oa).run
          (sC, tr)).run gh),
        z.2.2 = false := by
    intro α oa
    induction oa using OracleComp.inductionOn with
    | pure a =>
      intro corr _ sC tr gh _ hgh z hz
      simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact hgh
    | query_bind q cont ih =>
      intro corr hoa sC tr gh htL hgh z hz
      rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, StateT.run_bind, mem_support_bind_iff] at hz
      rcases hz with ⟨⟨⟨u, sC', tr'⟩, gh'⟩, h1, h2⟩
      rcases q with n | (sq | Q)
      · simp only [simImplCTrackHalted, QueryImpl.add_apply_inl, StateT.run_lift, StateT.run_bind,
          mem_support_bind_iff, StateT.run_pure, support_pure, Set.mem_singleton_iff] at h1
        rcases h1 with ⟨⟨u', gh1⟩, hlift1, ⟨rfl, rfl⟩, rfl⟩
        exact ih u' corr (hoa u') sC tr gh1 htL (hlift _ gh hgh (u', gh1) hlift1) z h2
      · rcases hoa with ⟨rfl, hcont⟩
        have ⟨htL', hgh'⟩ := hStep (.inr (.inl sq)) sC tr gh (by simp [isSmCorrQuery]) (htL rfl) hgh _ h1
        exact ih u false (hcont u) sC' tr' gh' (fun _ => htL') hgh' z h2
      · have ⟨htL_none, hgh'⟩ := hCorr Q sC tr gh hgh _ h1
        cases u with
        | none => exact ih none corr hoa.1 sC' tr' gh' (fun hc => (htL_none rfl).trans (htL hc)) hgh' z h2
        | some st => exact ih (some st) true (hoa.2 st) sC' tr' gh' (fun h => nomatch h) hgh' z h2
  refine evalDist_eq_zero_of_forall_mem_support_false _ fun out hout => ?_
  unfold hiddenSaltGameTrackHalted simRunCTrackHaltedWith at hout
  simp only [StateT.run'_eq, StateT.run_bind, StateT.run_map, bind_assoc, mem_support_bind_iff] at hout
  rcases hout with ⟨b, _, k, _, ⟨pqrKey, gh0⟩, h0, ⟨a', gh1⟩, h1, h2⟩
  rw [map_eq_bind_pure_comp, mem_support_bind_iff] at h1
  rcases h1 with ⟨⟨⟨a0, sC', tr'⟩, gh1'⟩, h1, heq⟩
  simp only [Function.comp_apply, support_pure, Set.mem_singleton_iff] at heq
  injection heq with _ hgh1eq; subst hgh1eq
  simp only [support_pure, Set.mem_singleton_iff] at h2
  subst h2
  exact hSim A false hfs _ _ gh0 (fun _ => rfl) (hlift _ (initState fig k b, false) rfl _ h0) _ h1

/-- Legacy `SmNoCorr` specialization of `hiddenSaltGameTrackHalted_eq_zero_of_smFsGuarded`. -/
theorem hiddenSaltGameTrackHalted_eq_zero_of_smNoCorr
    {PQ Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited PQ]
    (P : Params PQ (BitVec 512)) (K : MlKem) (ℓ : ℕ) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idOf : Party → IdentityKey) (lam : Pt) (qep : ℕ)
    (A : Adversary (GhostState PQ) (Plain ℓ) (BitVec 512) Bytes)
    (hnc : SmNoCorr A) :
    𝒟[hiddenSaltGameTrackHalted P K ℓ Dh encPt encT decT idOf lam qep A] {true} = 0 :=
  hiddenSaltGameTrackHalted_eq_zero_of_smFsGuarded P K ℓ Dh encPt encT decT idOf lam qep A
    (smFsGuarded_of_smNoCorr hnc)

private theorem smOracle_step_support {Key St Msg Coins C : Type}
    [DecidableEq Msg] [DecidableEq C] [SampleableType Key] [SampleableType Coins]
    (sm : SMScheme Key St Msg Coins C) (Δ qep : ℕ) (cfg : Config Msg)
    (q : (unifSpec + CryptoGames.SM.spec St Msg Coins C).Domain) (s : GameState St Msg C)
    {z : (unifSpec + CryptoGames.SM.spec St Msg Coins C).Range q × GameState St Msg C}
    (hz : z ∈ support ((((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (GameState St Msg C) ProbComp) +
        CryptoGames.SM.oracleImpl sm Δ qep cfg) q).run s)) :
    (s.win = true → z.2.win = true) ∧
    ((z.2.epoch = s.epoch ∧ z.2.tL = s.tL ∧ z.2.leaks = s.leaks) ∨
     (∃ P bad s₁, ¬ isSmCorrQuery (St := St) q = true ∧ s.epMgmt Δ qep P bad = some s₁ ∧
        z.2.epoch = s₁.epoch ∧ z.2.tL = s₁.tL ∧ z.2.leaks = s₁.leaks) ∨
     (∃ P st' pos, ¬ isSmCorrQuery (St := St) q = true ∧
        z.2.epoch = (s.accept P st' pos).epoch ∧ z.2.tL = s.tL ∧ z.2.leaks = s.leaks) ∨
     (∃ P, q = .inr (.inr P) ∧ z.2 = s.afterCorr P)) := by
  rcases q with u | ((((⟨P, m, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P)
  · simp only [QueryImpl.add_apply_inl, QueryImpl.liftTarget_apply, QueryImpl.ofLift_apply,
      StateT.run_monadLift, monadLift_self, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
    rcases hz with ⟨_, _, rfl⟩; exact ⟨id, Or.inl ⟨rfl, rfl, rfl⟩⟩
  · simp only [QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, CryptoGames.SM.oracleImpl,
      CryptoGames.SM.transmitImpl, StateT.run_bind, StateT.run_get, pure_bind] at hz
    split_ifs at hz with hwin
    · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact ⟨id, Or.inl ⟨rfl, rfl, rfl⟩⟩
    · simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, mem_support_bind_iff] at hz
      rcases hz with ⟨⟨⟨coins, bad⟩, s0⟩, hlift, hz⟩
      simp only [support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hlift
      rcases hlift with ⟨_, _, _, rfl⟩
      cases hep : s0.epMgmt Δ qep P bad with
      | none =>
        simp only [hep, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
        subst hz
        exact ⟨id, Or.inl ⟨rfl, rfl, rfl⟩⟩
      | some s₁ =>
        simp only [hep, StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, support_pure,
          Set.mem_singleton_iff] at hz
        subst hz
        exact ⟨fun hw => absurd hw hwin, Or.inr (Or.inl ⟨P, bad, s₁, by simp [isSmCorrQuery], hep, rfl, rfl, rfl⟩)⟩
  · simp only [QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, CryptoGames.SM.oracleImpl,
      CryptoGames.SM.challImpl, StateT.run_bind, StateT.run_get, pure_bind] at hz
    by_cases hwin : s.win = true
    · simp only [hwin, ↓reduceIte, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact ⟨id, Or.inl ⟨rfl, rfl, rfl⟩⟩
    · simp only [Bool.eq_false_iff.mpr hwin, Bool.false_eq_true, ↓reduceIte,
        StateT.run_bind, StateT.run_monadLift, monadLift_self, mem_support_bind_iff] at hz
      rcases hz with ⟨⟨⟨coins, bad⟩, s0⟩, hlift, hz⟩
      simp only [support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hlift
      rcases hlift with ⟨_, _, _, rfl⟩
      cases hep : s0.epMgmt Δ qep P bad with
      | none =>
        simp only [hep, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
        subst hz
        exact ⟨id, Or.inl ⟨rfl, rfl, rfl⟩⟩
      | some s₁ =>
        simp only [hep] at hz
        by_cases hskip : (!(s₁.safeCh Δ P) || !(cfg.challAllowedIn (s₁.epoch P))) = true
        · simp only [hskip, ↓reduceIte, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
          subst hz
          exact ⟨id, Or.inl ⟨rfl, rfl, rfl⟩⟩
        · simp only [Bool.eq_false_iff.mpr hskip, Bool.false_eq_true, ↓reduceIte,
            StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, support_pure, Set.mem_singleton_iff] at hz
          subst hz
          exact ⟨fun hw => absurd hw hwin, Or.inr (Or.inl ⟨P, bad, s₁, by simp [isSmCorrQuery], hep, rfl, rfl, rfl⟩)⟩
  · simp only [QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, CryptoGames.SM.oracleImpl,
      CryptoGames.SM.deliverImpl, StateT.run_bind, StateT.run_get, pure_bind] at hz
    split_ifs at hz with hwin
    · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact ⟨id, Or.inl ⟨rfl, rfl, rfl⟩⟩
    · cases htr : s.inTransit P.other c with
      | none =>
        simp only [htr, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
        subst hz
        exact ⟨id, Or.inl ⟨rfl, rfl, rfl⟩⟩
      | some r =>
        simp only [htr] at hz
        cases hrec : sm.receive (s.st P) c with
        | none =>
          simp only [hrec] at hz
          split_ifs at hz <;>
            (simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, support_pure,
              Set.mem_singleton_iff] at hz;
             subst hz; exact ⟨fun hw => absurd hw hwin, Or.inl ⟨rfl, rfl, rfl⟩⟩)
        | some val =>
          simp only [hrec] at hz
          split_ifs at hz <;>
            (simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, support_pure,
              Set.mem_singleton_iff] at hz;
             subst hz
             exact
               ⟨fun hw =>
                 absurd hw hwin, Or.inr (Or.inr (Or.inl ⟨P, val.1, r.pos, by simp [isSmCorrQuery], rfl, rfl, rfl⟩))⟩)
  · simp only [QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, CryptoGames.SM.oracleImpl,
      CryptoGames.SM.injectImpl, StateT.run_bind, StateT.run_get, pure_bind] at hz
    split_ifs at hz with hwin
    · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact ⟨id, Or.inl ⟨rfl, rfl, rfl⟩⟩
    · cases hrec : sm.receive (s.st P) c with
      | none =>
        simp only [hrec, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
        subst hz
        exact ⟨id, Or.inl ⟨rfl, rfl, rfl⟩⟩
      | some val =>
        simp only [hrec] at hz
        split_ifs at hz <;>
          (simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, support_pure,
            Set.mem_singleton_iff] at hz;
           subst hz;
           first
           | exact ⟨fun hw => by simp [hw] at hwin, Or.inl ⟨rfl, rfl, rfl⟩⟩
           | exact ⟨fun hw =>
             by simp [hw] at hwin,
                 Or.inr (Or.inr
                   (Or.inl ⟨P, val.1, ⟨P.other, val.2.1, val.2.2.1⟩, by simp [isSmCorrQuery], rfl, rfl, rfl⟩))⟩)
  · simp only [QueryImpl.add_apply_inr, CryptoGames.SM.oracleImpl,
      CryptoGames.SM.corrImpl, StateT.run_bind, StateT.run_get, pure_bind] at hz
    split_ifs at hz with hwin
    · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact ⟨id, Or.inl ⟨rfl, rfl, rfl⟩⟩
    · simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact ⟨fun hw => by simp [hw] at hwin, Or.inr (Or.inr (Or.inr ⟨P, rfl, rfl⟩))⟩

/-- Under `SmFsGuarded false`, every `tL = some l` bucket authenticity game returns `false`
identically: any winning injection must happen before corruption (`s.leaks = []`), and once
`s.win = true` every subsequent `corr-P` is refused by `corrImpl`. -/
theorem bucketAuthGame_some_eq_zero_of_smFsGuarded {Key St Msg Coins C : Type}
    [DecidableEq Msg] [DecidableEq C] [SampleableType Key] [SampleableType Coins]
    (sm : SMScheme Key St Msg Coins C) (Δ qep l : ℕ)
    (A : Adversary St Msg Coins C) (hfs : SmFsGuarded false A) :
    𝒟[bucketAuthGame sm Δ qep (some l) A] {true} = 0 := by
  let impl :=
    (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (BucketState St Msg C) ProbComp) +
      bucketOracleImpl sm Δ qep (some l)
  have hStep : ∀ q (bs : BucketState St Msg C), ¬ isSmCorrQuery (St := St) q = true →
      bs.1.tL = none → bs.1.leaks = [] →
      (bs.2.isSome → bs.1.win = true) →
      ∀ z ∈ support ((impl q).run bs),
        z.2.1.tL = none ∧ z.2.1.leaks = [] ∧ (z.2.2.isSome → z.2.1.win = true) := by
    intro q ⟨s, winEp⟩ hnq htL hleaks hwinEp z hz
    have hLift : ∀ (q' : (unifSpec + CryptoGames.SM.spec St Msg Coins C).Domain),
        ¬ isSmCorrQuery (St := St) q' = true →
        ∀ u s', (u, s') ∈ support
          ((((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (GameState St Msg C) ProbComp) +
          CryptoGames.SM.oracleImpl sm Δ qep (CryptoGames.SM.BucketAuthBridge.bucketCfg Δ (some l))) q').run s) →
        s'.tL = none ∧ s'.leaks = [] ∧ (winEp.isSome → s'.win = true) := by
      intro q' hnq' u s' h1
      have ⟨hw, hdisj⟩ := smOracle_step_support sm Δ qep (CryptoGames.SM.BucketAuthBridge.bucketCfg Δ (some l)) q' s h1
      rcases hdisj with ⟨_, ht', hl'⟩ | ⟨P, bad, s₁, _, hep, _, ht', hl'⟩ | ⟨_, _, _, _, _, ht', hl'⟩ | ⟨_, hq, _⟩
      · exact ⟨ht'.trans htL, hl'.trans hleaks, fun h => hw (hwinEp h)⟩
      · have ⟨ht1, hl1⟩ := epMgmt_tL_leaks_eq s s₁ Δ qep P bad htL hleaks hep
        exact ⟨ht'.trans ht1, hl'.trans hl1, fun h => hw (hwinEp h)⟩
      · exact ⟨ht'.trans htL, hl'.trans hleaks, fun h => hw (hwinEp h)⟩
      · exact absurd (by simp [hq, isSmCorrQuery]) hnq'
    rcases q with u | ((((⟨P, m, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P)
    · simp only [impl, QueryImpl.add_apply_inl, QueryImpl.liftTarget_apply, QueryImpl.ofLift_apply,
        StateT.run_monadLift, monadLift_self, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
      rcases hz with ⟨_, _, rfl⟩; exact ⟨htL, hleaks, hwinEp⟩
    · simp only [impl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, bucketOracleImpl,
        liftGameStep, StateT.run_mk, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
      rcases hz with ⟨⟨u, s'⟩, h1, rfl⟩; exact hLift (.inr (.inl (.inl (.inl (.inl (P, m, r)))))) hnq u s' h1
    · simp only [impl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, bucketOracleImpl,
        liftGameStep, StateT.run_mk, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
      rcases hz with ⟨⟨u, s'⟩, h1, rfl⟩; exact hLift (.inr (.inl (.inl (.inl (.inr (P, m₀, m₁, r)))))) hnq u s' h1
    · simp only [impl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, bucketOracleImpl,
        liftGameStep, StateT.run_mk, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
      rcases hz with ⟨⟨u, s'⟩, h1, rfl⟩; exact hLift (.inr (.inl (.inl (.inr (P, c))))) hnq u s' h1
    · simp only [impl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, bucketOracleImpl,
        bucketInjectImpl, StateT.run_bind, StateT.run_get, pure_bind] at hz
      cases hsw : (s.win || (s.inTransit P.other c).isSome || !(s.safeInj Δ)) with
      | true =>
        simp only [hsw, ↓reduceIte, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
        subst hz
        exact ⟨htL, hleaks, hwinEp⟩
      | false =>
        have hneWin : winEp.isSome = false := by
          cases hwe : winEp.isSome
          · rfl
          · have h := hwinEp hwe
            dsimp only at h
            simp [h] at hsw
        simp only [hsw, Bool.false_eq_true, ↓reduceIte] at hz
        cases hrec : sm.receive (s.st P) c with
        | none =>
          simp only [hrec, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
          subst hz
          exact ⟨htL, hleaks, fun h => by simp [hneWin] at h⟩
        | some val =>
          simp only [hrec] at hz
          split_ifs at hz <;>
            (simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, support_pure,
              Set.mem_singleton_iff] at hz;
             subst hz; first | exact ⟨htL, hleaks, fun _ => rfl⟩ | exact ⟨htL, hleaks, fun h => by simp [hneWin] at h⟩)
    · exact absurd rfl hnq
  have hSim : ∀ {α : Type} (oa : AdversaryComp St Msg Coins C α) (corr : Bool),
      SmFsGuarded corr oa →
      ∀ bs : BucketState St Msg C,
        (corr = false → bs.1.tL = none ∧ bs.1.leaks = []) →
        (bs.2.isSome → bs.1.win = true ∧ bs.1.leaks = []) →
        ∀ z ∈ support ((simulateQ impl oa).run bs),
          z.2.2.isSome → z.2.1.leaks = [] := by
    intro α oa
    induction oa using OracleComp.inductionOn with
    | pure a =>
      intro corr _ bs _ hwin z hz hsome
      simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact (hwin hsome).2
    | query_bind q cont ih =>
      intro corr hoa bs hnc hwin z hz
      rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at hz
      rcases hz with ⟨⟨u, bs'⟩, h1, h2⟩
      rcases q with n | (sq | P)
      · simp only [impl, QueryImpl.add_apply_inl, QueryImpl.liftTarget_apply, QueryImpl.ofLift_apply,
          StateT.run_monadLift, monadLift_self, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at h1
        rcases h1 with ⟨_, _, heq⟩; injection heq with _ hbs; subst hbs
        exact ih u corr (hoa u) bs' hnc hwin z h2
      · rcases hoa with ⟨rfl, hcont⟩
        have ⟨htL, hleaks⟩ := hnc rfl
        have ⟨htL', hleaks', hwin'⟩ := hStep (.inr (.inl sq)) bs (by simp [isSmCorrQuery])
          htL hleaks (fun h => (hwin h).1) _ h1
        exact ih u false (hcont u) bs' (fun _ => ⟨htL', hleaks'⟩) (fun h => ⟨hwin' h, hleaks'⟩) z h2
      · simp only [impl, QueryImpl.add_apply_inr, bucketOracleImpl, liftGameStep,
          CryptoGames.SM.corrImpl, StateT.run_mk, StateT.run_bind, StateT.run_get, pure_bind] at h1
        cases href : (bs.1.win || !(bs.1.corrAllowed P)) with
        | true =>
          simp only [href, ↓reduceIte, StateT.run_pure, pure_bind, support_pure,
            Set.mem_singleton_iff, Prod.mk.injEq] at h1
          rcases h1 with ⟨rfl, rfl⟩; exact ih none corr hoa.1 bs hnc hwin z h2
        | false =>
          have hneWin : bs.2.isSome = false := by
            cases hwe : bs.2.isSome
            · rfl
            · have := (hwin hwe).1
              simp [this] at href
          simp only [href, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_set,
            StateT.run_pure, pure_bind, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at h1
          rcases h1 with ⟨rfl, rfl⟩
          exact ih (some (bs.1.st P)) true (hoa.2 (bs.1.st P)) (bs.1.afterCorr P, bs.2)
            (fun h => nomatch h) (fun h => by simp [hneWin] at h) z h2
  refine evalDist_eq_zero_of_forall_mem_support_false _ fun out hout => ?_
  unfold bucketAuthGame bucketRun at hout
  simp only [bind_assoc, mem_support_bind_iff] at hout
  rcases hout with ⟨k, _, ⟨_, s, winEp⟩, h1, h2⟩
  have hres := hSim A false hfs (initState sm k false, none) (fun _ => ⟨rfl, rfl⟩) (fun h => by simp at h) _ h1
  dsimp only at hres
  simp only [support_pure, Set.mem_singleton_iff] at h2
  subst h2
  cases winEp with
  | none => rfl
  | some tWin =>
    dsimp only
    unfold authLosingConditionsAvoided
    rw [canon_eq_none_of_leaks_nil tWin s (hres rfl)]
    simp

/-- Legacy `SmNoCorr` specialization of `bucketAuthGame_some_eq_zero_of_smFsGuarded`. -/
theorem bucketAuthGame_some_eq_zero_of_smNoCorr {Key St Msg Coins C : Type}
    [DecidableEq Msg] [DecidableEq C] [SampleableType Key] [SampleableType Coins]
    (sm : SMScheme Key St Msg Coins C) (Δ qep l : ℕ)
    (A : Adversary St Msg Coins C) (hnc : SmNoCorr A) :
    𝒟[bucketAuthGame sm Δ qep (some l) A] {true} = 0 :=
  bucketAuthGame_some_eq_zero_of_smFsGuarded sm Δ qep l A (smFsGuarded_of_smNoCorr hnc)

/-! ### Privacy `b`-flip symmetry under `SmFsGuarded false` -/

private def flipB {St Msg C : Type} (s : GameState St Msg C) : GameState St Msg C :=
  { s with b := !s.b }

private def flipBE {VPt M C HS : Type} (es : EState VPt M C HS) : EState VPt M C HS :=
  { es with g := flipB es.g }

private theorem canon_eq_none_of_leaks_ge {St Msg C : Type} (t : ℕ) (s : GameState St Msg C)
    (hle : ∀ l ∈ s.leaks, t ≤ l) : canon t s = none := by
  unfold canon
  have hnil : s.leaks.filter (· < t) = [] := by
    rw [List.filter_eq_nil_iff]
    intro l hl
    have := hle l hl
    simp [Nat.not_lt.mpr this]
  rw [hnil]
  rfl

private theorem epMgmt_epoch_mono_and_leaks_ge {St Msg C : Type} (s s₁ : GameState St Msg C)
    (Δ qep t : ℕ) (P : Party) (bad : Bool)
    (he : t ≤ max (s.epoch .A) (s.epoch .B))
    (htL : ∀ l, s.tL = some l → t ≤ l)
    (hleaks : ∀ l ∈ s.leaks, t ≤ l)
    (h : s.epMgmt Δ qep P bad = some s₁) :
    t ≤ max (s₁.epoch .A) (s₁.epoch .B) ∧
      (∀ l, s₁.tL = some l → t ≤ l) ∧
      (∀ l ∈ s₁.leaks, t ≤ l) := by
  unfold GameState.epMgmt at h
  cases hsends : P.sendsIn (s.epoch P + 1) with
  | false =>
    simp only [hsends, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hq : qep < s.epoch P
    · simp only [hq, ↓reduceIte] at h
      cases h
    · simp only [hq, ↓reduceIte] at h
      cases h
      exact ⟨he, htL, hleaks⟩
  | true =>
    simp only [hsends, ↓reduceIte] at h
    by_cases hq : qep < s.epoch P + 1
    · simp only [hq, ↓reduceIte] at h
      cases h
    · simp only [hq, ↓reduceIte] at h
      have hEpochLe : ∀ Q, s.epoch Q ≤ Function.update s.epoch P (s.epoch P + 1) Q := by
        intro Q
        by_cases hQP : Q = P
        · subst hQP
          simp
        · simp [Function.update_of_ne hQP]
      have hMax : t ≤ max (Function.update s.epoch P (s.epoch P + 1) .A)
          (Function.update s.epoch P (s.epoch P + 1) .B) :=
        he.trans (max_le_max (hEpochLe .A) (hEpochLe .B))
      cases hbad : (bad && !(s.safeCh Δ P)) with
      | true =>
        simp only [hbad, ↓reduceIte] at h
        cases h
        cases htLs : s.tL with
        | none =>
          exfalso
          unfold GameState.safeCh CryptoGames.SM.healedBy at hbad
          simp [htLs] at hbad
        | some l₀ =>
          have hl₀ : t ≤ l₀ := htL l₀ htLs
          have hmo : t ≤ CryptoGames.SM.maxOpt s.tL (s.epoch P + 1) := by
            simp only [CryptoGames.SM.maxOpt, htLs]
            exact le_max_of_le_left hl₀
          refine ⟨hMax, fun l hl => ?_, fun l hl => ?_⟩
          · simp only [GameState.leak, Option.some.injEq] at hl
            subst hl
            exact hmo
          · simp only [GameState.leak, List.mem_cons] at hl
            rcases hl with rfl | hl'
            · exact hmo
            · exact hleaks l hl'
      | false =>
        simp only [hbad, Bool.false_eq_true, ↓reduceIte] at h
        cases h
        exact ⟨hMax, htL, hleaks⟩

private theorem accept_epoch_mono {St Msg C : Type} (s : GameState St Msg C)
    (P : Party) (st' : St) (pos : CryptoGames.SM.Pos) (t : ℕ)
    (he : t ≤ max (s.epoch .A) (s.epoch .B)) :
    t ≤ max ((s.accept P st' pos).epoch .A) ((s.accept P st' pos).epoch .B) := by
  have hle : ∀ Q, s.epoch Q ≤ (s.accept P st' pos).epoch Q := by
    intro Q
    unfold GameState.accept GameState.delete
    by_cases hQP : Q = P
    · subst hQP
      simp
    · simp [Function.update_of_ne hQP]
  exact he.trans (max_le_max (hle .A) (hle .B))

private theorem afterCorr_leaks_ge {St Msg C : Type} (s : GameState St Msg C)
    (P : Party) (t : ℕ)
    (he : t ≤ max (s.epoch .A) (s.epoch .B))
    (hleaks : ∀ l ∈ s.leaks, t ≤ l) :
    t ≤ max ((s.afterCorr P).epoch .A) ((s.afterCorr P).epoch .B) ∧
      (∀ l, (s.afterCorr P).tL = some l → t ≤ l) ∧
      (∀ l ∈ (s.afterCorr P).leaks, t ≤ l) := by
  have hmo : t ≤ CryptoGames.SM.maxOpt s.tL (max (s.epoch .A) (s.epoch .B)) := by
    cases htLs : s.tL with
    | none =>
      simp only [CryptoGames.SM.maxOpt]
      exact he
    | some l₀ =>
      simp only [CryptoGames.SM.maxOpt]
      exact le_max_of_le_right he
  refine ⟨he, fun l hl => ?_, fun l hl => ?_⟩
  · simp only [GameState.afterCorr, GameState.leak, Option.some.injEq] at hl
    subst hl
    exact hmo
  · simp only [GameState.afterCorr, GameState.leak, List.mem_cons] at hl
    rcases hl with rfl | hl'
    · exact hmo
    · exact hleaks l hl'

private theorem epMgmt_flipB {St Msg C : Type} (s : GameState St Msg C) (Δ qep : ℕ)
    (P : Party) (bad : Bool) :
    (flipB s).epMgmt Δ qep P bad = (s.epMgmt Δ qep P bad).map flipB := by
  unfold GameState.epMgmt flipB GameState.safeCh GameState.leak
  split_ifs <;> rfl

private theorem evalDist_bool_eq_of_apply_true_eq {c₁ c₂ : ProbComp Bool}
    (h : 𝒟[c₁] {true} = 𝒟[c₂] {true}) : 𝒟[c₁] = 𝒟[c₂] := by
  classical
  have htf := CryptoGames.SM.Construction.PrivL15.measure_bool_true_add_false
  have hf : 𝒟[c₁] {false} = 𝒟[c₂] {false} := by
    have h1 := htf 𝒟[c₁]
    have h2 := htf 𝒟[c₂]
    rw [h] at h1
    exact (ENNReal.add_right_inj (MeasureTheory.measure_ne_top 𝒟[c₂] {true})).mp
      (h1.trans h2.symm)
  ext s _
  have hdec : s = (if true ∈ s then {true} else ∅) ∪ (if false ∈ s then {false} else ∅) := by
    ext b
    cases b <;> simp
  have hdisj : Disjoint (if true ∈ s then ({true} : Set Bool) else ∅)
      (if false ∈ s then ({false} : Set Bool) else ∅) := by
    split_ifs <;> simp
  rw [hdec, MeasureTheory.measure_union hdisj (by split_ifs <;> simp),
    MeasureTheory.measure_union hdisj (by split_ifs <;> simp)]
  split_ifs <;> simp [h, hf]

private theorem evalDist_uniformBool_bind_true (f : Bool → ProbComp Bool) :
    𝒟[($ᵗ Bool : ProbComp Bool) >>= f] {true} =
      𝒟[f true] {true} * ((2 : ℕ) : ℝ≥0∞)⁻¹ + 𝒟[f false] {true} * ((2 : ℕ) : ℝ≥0∞)⁻¹ := by
  let _ : MeasurableSpace Bool := ⊤
  rw [evalDist_bind_of_discrete,
    MeasureTheory.Measure.bind_apply (MeasurableSet.singleton true)
      (Measurable.of_discrete).aemeasurable,
    MeasureTheory.lintegral_fintype]
  simp_rw [SampleableType.evalDist_uniformSample_singleton, Fintype.card_bool]
  rw [Fintype.sum_bool]

private theorem evalDist_cond_eq_of_diff_inv {α : Type}
    (M : Bool → ProbComp α) (guess : α → Bool) (condAll condNone : α → Bool)
    (himp : ∀ a, condNone a = true → condAll a = true)
    (hinv :
      𝒟[M true >>= fun a => pure (if condAll a && !condNone a then some (guess a) else none)] =
      𝒟[M false >>= fun a => pure (if condAll a && !condNone a then some (guess a) else none)]) :
    𝒟[($ᵗ Bool : ProbComp Bool) >>= fun b => M b >>= fun a =>
        if condAll a then pure (b == guess a) else ($ᵗ Bool : ProbComp Bool)] =
    𝒟[($ᵗ Bool : ProbComp Bool) >>= fun b => M b >>= fun a =>
        if condNone a then pure (b == guess a) else ($ᵗ Bool : ProbComp Bool)] := by
  let _ : MeasurableSpace α := ⊤
  have _ : DiscreteMeasurableSpace α := ⟨fun _ => trivial⟩
  let diff : α → Bool := fun a => condAll a && !condNone a
  let common : Bool → α → ℝ≥0∞ := fun b a =>
    if condNone a then (if (b == guess a) then 1 else 0)
    else if diff a then 0 else ((2 : ℕ) : ℝ≥0∞)⁻¹
  have hUnifTrue : 𝒟[($ᵗ Bool : ProbComp Bool)] {true} = ((2 : ℕ) : ℝ≥0∞)⁻¹ := by
    rw [SampleableType.evalDist_uniformSample_singleton, Fintype.card_bool]
  have hDiffMeas : ∀ b r : Bool,
      ∫⁻ a, (if diff a && (guess a == r) then (1 : ℝ≥0∞) else 0) ∂𝒟[M b] =
        𝒟[M b >>= fun a => pure (if diff a then some (guess a) else none)] {some r} := by
    intro b r
    rw [evalDist_bind_of_discrete,
      MeasureTheory.Measure.bind_apply MeasurableSet.of_discrete Measurable.of_discrete.aemeasurable]
    refine MeasureTheory.lintegral_congr fun a => ?_
    cases hd : diff a <;> cases hg : guess a <;> cases r <;> simp
  have hDiffSum : ∀ b : Bool,
      ∫⁻ a, (if diff a then ((2 : ℕ) : ℝ≥0∞)⁻¹ else 0) ∂𝒟[M b] =
        (𝒟[M b >>= fun a => pure (if diff a then some (guess a) else none)] {some true} +
         𝒟[M b >>= fun a => pure (if diff a then some (guess a) else none)] {some false}) *
          ((2 : ℕ) : ℝ≥0∞)⁻¹ := by
    intro b
    rw [← hDiffMeas b true, ← hDiffMeas b false,
      ← MeasureTheory.lintegral_add_left Measurable.of_discrete,
      ← MeasureTheory.lintegral_mul_const _ Measurable.of_discrete]
    refine MeasureTheory.lintegral_congr fun a => ?_
    cases hd : diff a <;> cases hg : guess a <;> simp
  have hAllB : ∀ b : Bool,
      𝒟[M b >>= fun a => if condAll a then pure (b == guess a) else ($ᵗ Bool : ProbComp Bool)] {true} =
        (∫⁻ a, common b a ∂𝒟[M b]) +
        𝒟[M b >>= fun a => pure (if diff a then some (guess a) else none)] {some b} := by
    intro b
    rw [evalDist_bind_of_discrete,
      MeasureTheory.Measure.bind_apply MeasurableSet.of_discrete Measurable.of_discrete.aemeasurable,
      ← hDiffMeas b b, ← MeasureTheory.lintegral_add_left Measurable.of_discrete]
    refine MeasureTheory.lintegral_congr fun a => ?_
    cases hcn : condNone a with
    | true =>
      have hca := himp a hcn
      cases b <;> cases hg : guess a <;> simp [common, diff, hcn, hca, hg]
    | false =>
      cases hca : condAll a with
      | true =>
        cases b <;> cases guess a <;> simp [common, diff, hcn, hca]
      | false =>
        simp [common, diff, hcn, hca, hUnifTrue]
  have hNoneB : ∀ b : Bool,
      𝒟[M b >>= fun a => if condNone a then pure (b == guess a) else ($ᵗ Bool : ProbComp Bool)] {true} =
        (∫⁻ a, common b a ∂𝒟[M b]) +
        (𝒟[M b >>= fun a => pure (if diff a then some (guess a) else none)] {some true} +
         𝒟[M b >>= fun a => pure (if diff a then some (guess a) else none)] {some false}) *
          ((2 : ℕ) : ℝ≥0∞)⁻¹ := by
    intro b
    rw [evalDist_bind_of_discrete,
      MeasureTheory.Measure.bind_apply MeasurableSet.of_discrete Measurable.of_discrete.aemeasurable,
      ← hDiffSum b, ← MeasureTheory.lintegral_add_left Measurable.of_discrete]
    refine MeasureTheory.lintegral_congr fun a => ?_
    cases hcn : condNone a with
    | true =>
      have hca := himp a hcn
      cases b <;> cases hg : guess a <;> simp [common, diff, hcn, hca, hg]
    | false =>
      cases hca : condAll a <;> simp [common, diff, hcn, hca, hUnifTrue]
  refine evalDist_bool_eq_of_apply_true_eq ?_
  rw [evalDist_uniformBool_bind_true, evalDist_uniformBool_bind_true,
    hAllB true, hAllB false, hNoneB true, hNoneB false]
  set μT := 𝒟[M true >>= fun a => pure (if diff a then some (guess a) else none)]
  have hμF : 𝒟[M false >>= fun a => pure (if diff a then some (guess a) else none)] = μT := hinv.symm
  rw [hμF]
  have hhalf : ((2 : ℕ) : ℝ≥0∞)⁻¹ + ((2 : ℕ) : ℝ≥0∞)⁻¹ = 1 := by
    norm_num [ENNReal.inv_two_add_inv_two]
  calc ((∫⁻ a, common true a ∂𝒟[M true]) + μT {some true}) * ((2 : ℕ) : ℝ≥0∞)⁻¹ +
        ((∫⁻ a, common false a ∂𝒟[M false]) + μT {some false}) * ((2 : ℕ) : ℝ≥0∞)⁻¹
      = (∫⁻ a, common true a ∂𝒟[M true]) * ((2 : ℕ) : ℝ≥0∞)⁻¹ +
        (∫⁻ a, common false a ∂𝒟[M false]) * ((2 : ℕ) : ℝ≥0∞)⁻¹ +
        (μT {some true} + μT {some false}) * 1 * ((2 : ℕ) : ℝ≥0∞)⁻¹ := by ring
    _ = (∫⁻ a, common true a ∂𝒟[M true]) * ((2 : ℕ) : ℝ≥0∞)⁻¹ +
        (∫⁻ a, common false a ∂𝒟[M false]) * ((2 : ℕ) : ℝ≥0∞)⁻¹ +
        (μT {some true} + μT {some false}) * (((2 : ℕ) : ℝ≥0∞)⁻¹ + ((2 : ℕ) : ℝ≥0∞)⁻¹) *
          ((2 : ℕ) : ℝ≥0∞)⁻¹ := by rw [hhalf]
    _ = ((∫⁻ a, common true a ∂𝒟[M true]) +
          (μT {some true} + μT {some false}) * ((2 : ℕ) : ℝ≥0∞)⁻¹) * ((2 : ℕ) : ℝ≥0∞)⁻¹ +
        ((∫⁻ a, common false a ∂𝒟[M false]) +
          (μT {some true} + μT {some false}) * ((2 : ℕ) : ℝ≥0∞)⁻¹) * ((2 : ℕ) : ℝ≥0∞)⁻¹ := by ring

private theorem evalDist_smFsGuarded_flip_inv {St Msg Coins C σ α β : Type}
    [MeasurableSpace (Option β)] [DiscreteMeasurableSpace (Option β)]
    (impl : QueryImpl (unifSpec + CryptoGames.SM.spec St Msg Coins C) (StateT σ ProbComp))
    (flip : σ → σ) (isGe isPre : σ → Prop)
    (f : α → σ → Option β)
    (hfFlip : ∀ a s, f a (flip s) = f a s)
    (hfNone : ∀ a s, isGe s → f a s = none)
    (hGeStep : ∀ q s, isGe s → ∀ z ∈ support ((impl q).run s), isGe z.2)
    (hFlipGe : ∀ s, isGe s → isGe (flip s))
    (hUnif : ∀ u s, (impl (.inl u)).run (flip s) = Prod.map id flip <$> (impl (.inl u)).run s ∧
      ∀ z ∈ support ((impl (.inl u)).run s), isPre s → isPre z.2)
    (hNonChall : ∀ q s, ¬ isSmCorrQuery (St := St) q = true →
      (∀ P m₀ m₁ r, q ≠ .inr (.inl (.inl (.inl (.inr (P, m₀, m₁, r)))))) →
      (impl q).run (flip s) = Prod.map id flip <$> (impl q).run s ∧
      (isPre s → ∀ z ∈ support ((impl q).run s), isPre z.2 ∨ isGe z.2))
    (hChall : ∀ (P : Party) (m₀ m₁ : Msg) (r : Option Coins) (s : σ)
      (k : Option C → σ → ProbComp (Option β)),
      isPre s →
      (∀ res s', isGe s' → 𝒟[k res s'] = 𝒟[(pure none : ProbComp (Option β))]) →
      𝒟[k none s] = 𝒟[k none (flip s)] →
      𝒟[(impl (.inr (.inl (.inl (.inl (.inr (P, m₀, m₁, r))))))).run s >>= fun x => k x.1 x.2] =
      𝒟[(impl (.inr (.inl (.inl (.inl (.inr (P, m₀, m₁, r))))))).run (flip s) >>= fun x => k x.1 x.2])
    (hCorr : ∀ P s, (impl (.inr (.inr P))).run (flip s) = Prod.map id flip <$> (impl (.inr (.inr P))).run s ∧
      ∀ z ∈ support ((impl (.inr (.inr P))).run s), z.1 = none → isPre s → isPre z.2 ∨ isGe z.2)
    (oa : AdversaryComp St Msg Coins C α) (corr : Bool) (hoa : SmFsGuarded corr oa)
    (s : σ) (hpre : corr = false → isPre s) :
    𝒟[((simulateQ impl oa).run s) >>= fun z => pure (f z.1 z.2)] =
    𝒟[((simulateQ impl oa).run (flip s)) >>= fun z => pure (f z.1 z.2)] := by
  have hGeZero : ∀ (oa' : AdversaryComp St Msg Coins C α) s', isGe s' →
      𝒟[((simulateQ impl oa').run s') >>= fun z => pure (f z.1 z.2)] = 𝒟[(pure none : ProbComp (Option β))] := by
    intro oa' s' hge
    have hSimGe : ∀ (oa'' : AdversaryComp St Msg Coins C α) s'', isGe s'' →
        ∀ z ∈ support ((simulateQ impl oa'').run s''), isGe z.2 := by
      intro oa''; induction oa'' using OracleComp.inductionOn with
      | pure _ =>
        intro s'' hs'' z hz
        simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at hz
        subst hz
        exact hs''
      | query_bind q cont ih =>
        intro s'' hs'' z hz
        rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at hz
        rcases hz with ⟨⟨u, s1⟩, h1, h2⟩; exact ih u s1 (hGeStep q s'' hs'' _ h1) z h2
    exact (evalDist_bind_congr_of_support _ _ (fun _ => pure none) fun z hz => by
      rw [hfNone z.1 z.2 (hSimGe oa' s' hge z hz)]).trans (OracleComp.evalDist_bind_const _ _)
  induction oa using OracleComp.inductionOn generalizing corr s with
  | pure a => simp only [simulateQ_pure, StateT.run_pure, pure_bind, hfFlip]
  | query_bind q cont ih =>
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, StateT.run_bind, bind_assoc, bind_assoc]
    have hStep : ∀ (hComm : (impl q).run (flip s) = Prod.map id flip <$> (impl q).run s)
        (hBody : ∀ res s', (res, s') ∈ support ((impl q).run s) →
          𝒟[(simulateQ impl (cont res)).run s' >>= fun z => pure (f z.1 z.2)] =
          𝒟[(simulateQ impl (cont res)).run (flip s') >>= fun z => pure (f z.1 z.2)]),
        𝒟[(impl q).run s >>= fun x => (simulateQ impl (cont x.1)).run x.2 >>= fun z => pure (f z.1 z.2)] =
        𝒟[(impl q).run (flip s) >>= fun x => (simulateQ impl (cont x.1)).run x.2 >>= fun z => pure (f z.1 z.2)] := by
      intro hComm hBody
      rw [hComm, bind_map_left]
      exact evalDist_bind_congr_of_support _ _ _ fun ⟨res, s'⟩ h1 => hBody res s' h1
    rcases q with u | ((((⟨P, m, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P)
    · exact hStep (hUnif u s).1 fun res s' h1 => ih res corr (hoa res) s' fun hc => (hUnif u s).2 _ h1 (hpre hc)
    · rcases hoa with ⟨rfl, hcont⟩
      have hNC :=
        hNonChall (.inr (.inl (.inl (.inl (.inl (P, m, r)))))) s (by simp [isSmCorrQuery]) (by intro _ _ _ _ h; cases h)
      exact hStep hNC.1 fun res s' h1 => (hNC.2 (hpre rfl) _ h1).elim
        (fun hp => ih res false (hcont res) s' fun _ => hp)
        (fun hg => by rw [hGeZero _ _ hg, hGeZero _ _ (hFlipGe _ hg)])
    · rcases hoa with ⟨rfl, hcont⟩
      exact hChall P m₀ m₁ r s (fun res s' => (simulateQ impl (cont res)).run s' >>= fun z => pure (f z.1 z.2))
        (hpre rfl) (fun res s' hg => hGeZero (cont res) s' hg) (ih none false (hcont none) s hpre)
    · rcases hoa with ⟨rfl, hcont⟩
      have hNC := hNonChall (.inr (.inl (.inl (.inr (P, c))))) s (by simp [isSmCorrQuery]) (by intro _ _ _ _ h; cases h)
      exact hStep hNC.1 fun res s' h1 => (hNC.2 (hpre rfl) _ h1).elim
        (fun hp => ih res false (hcont res) s' fun _ => hp)
        (fun hg => by rw [hGeZero _ _ hg, hGeZero _ _ (hFlipGe _ hg)])
    · rcases hoa with ⟨rfl, hcont⟩
      have hNC := hNonChall (.inr (.inl (.inr (P, c)))) s (by simp [isSmCorrQuery]) (by intro _ _ _ _ h; cases h)
      exact hStep hNC.1 fun res s' h1 => (hNC.2 (hpre rfl) _ h1).elim
        (fun hp => ih res false (hcont res) s' fun _ => hp)
        (fun hg => by rw [hGeZero _ _ hg, hGeZero _ _ (hFlipGe _ hg)])
    · exact hStep (hCorr P s).1 fun res s' h1 => by
        cases res with
        | none =>
          by_cases hc : corr = false
          · subst hc
            exact ((hCorr P s).2 _ h1 rfl (hpre rfl)).elim
              (fun hp => ih none false hoa.1 s' fun _ => hp)
              (fun hg => by rw [hGeZero _ _ hg, hGeZero _ _ (hFlipGe _ hg)])
          · exact ih none corr hoa.1 s' fun h => absurd h hc
        | some st => exact ih (some st) true (hoa.2 st) s' fun h => by cases h

/-- Under `SmFsGuarded false`, `privAllGame` has the exact same distribution as `privGame ... none t`
for every challenge epoch `t`: any trace with `canon t s ≠ none` compromised while
`max (epoch .A) (epoch .B) < t` before `s.b` was ever read, so `b == b'` averages to `$ᵗ Bool`. -/
private theorem evalDist_privAllGame_eq_privGame_none_of_smFsGuarded {Key St Msg Coins C : Type}
    [DecidableEq Msg] [DecidableEq C] [SampleableType Key] [SampleableType Coins]
    (sm : SMScheme Key St Msg Coins C) (Δ qep t : ℕ)
    (A : Adversary St Msg Coins C) (hfs : SmFsGuarded false A) :
    𝒟[privAllGame sm Δ qep t A] = 𝒟[privGame sm Δ qep none t A] := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · unfold privAllGame privGame
    refine evalDist_bind_congr ($ᵗ Bool) _ _ fun b => evalDist_bind_congr _ _ _ fun ⟨b', s⟩ => ?_
    dsimp only; have hc0 : canon 0 s = none := by
      unfold canon
      simp
    rw [hc0]
    simp [lastLeakGuessAdmissible, CryptoGames.SM.healedBy]
  let impl : QueryImpl (unifSpec + CryptoGames.SM.spec St Msg Coins C) (StateT (GameState St Msg C) ProbComp) :=
    (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (GameState St Msg C) ProbComp) +
      CryptoGames.SM.oracleImpl sm Δ qep (Config.priv t)
  let isGe : GameState St Msg C → Prop := fun s =>
    t ≤ max (s.epoch .A) (s.epoch .B) ∧ (∀ l, s.tL = some l → t ≤ l) ∧ (∀ l ∈ s.leaks, t ≤ l)
  let isPre : GameState St Msg C → Prop := fun s =>
    s.tL = none ∧ s.leaks = [] ∧ max (s.epoch .A) (s.epoch .B) < t
  have hFlipComm : ∀ q (s : GameState St Msg C),
      (∀ P m₀ m₁ r, q ≠ .inr (.inl (.inl (.inl (.inr (P, m₀, m₁, r)))))) →
      (impl q).run (flipB s) = Prod.map id flipB <$> (impl q).run s := by
    intro q s hne
    rcases q with u | ((((⟨P, m, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P)
    · simp [impl, flipB, StateT.run_monadLift, map_eq_bind_pure_comp]
    · simp only [impl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, CryptoGames.SM.oracleImpl,
        CryptoGames.SM.transmitImpl, StateT.run_bind, StateT.run_get, pure_bind]
      have hwin : (flipB s).win = s.win := rfl
      rw [hwin]
      cases s.win
      swap
      · simp [flipB]
      simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_monadLift, monadLift_self,
        map_bind, bind_assoc]
      refine bind_congr fun ⟨_, bad⟩ => ?_
      rw [pure_bind, pure_bind, epMgmt_flipB s Δ qep P bad]
      cases s.epMgmt Δ qep P bad <;> (simp [flipB, GameState.record]; try rfl)
    · exact absurd rfl (hne P m₀ m₁ r)
    · simp only [impl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, CryptoGames.SM.oracleImpl,
        CryptoGames.SM.deliverImpl, StateT.run_bind, StateT.run_get, pure_bind]
      have hwin : (flipB s).win = s.win := rfl
      rw [hwin]
      cases s.win
      swap
      · simp [flipB]
      have htr : (flipB s).inTransit P.other c = s.inTransit P.other c := rfl
      simp only [Bool.false_eq_true, ↓reduceIte, htr]
      cases s.inTransit P.other c with
      | none => simp
      | some r =>
        have hst : (flipB s).st P = s.st P := rfl; dsimp only; rw [hst]
        cases sm.receive (s.st P) c with
        | none =>
          dsimp only; have hm : (flipB s).mustBeCorrect sm.maxSkip P r = s.mustBeCorrect sm.maxSkip P r := rfl
          rw [hm]
          split_ifs <;> simp [flipB]
        | some val =>
          rcases val with ⟨st', t', i', m'⟩
          have hm : (flipB s).mustBeCorrect sm.maxSkip P r = s.mustBeCorrect sm.maxSkip P r := rfl
          have hch : (flipB s).chall.contains r.pos = s.chall.contains r.pos := rfl
          dsimp only
          rw [hm, hch]
          cases s.chall.contains r.pos <;> (split_ifs <;> simp [flipB, GameState.accept, GameState.delete])
    · simp only [impl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, CryptoGames.SM.oracleImpl,
        CryptoGames.SM.injectImpl, StateT.run_bind, StateT.run_get, pure_bind]
      have hcond : ((flipB s).win || ((flipB s).inTransit P.other c).isSome || !((flipB s).safeInj Δ)) =
          (s.win || (s.inTransit P.other c).isSome || !(s.safeInj Δ)) := rfl
      rw [hcond]
      cases (s.win || (s.inTransit P.other c).isSome || !(s.safeInj Δ))
      swap
      · simp [flipB]
      have hst : (flipB s).st P = s.st P := rfl
      simp only [Bool.false_eq_true, ↓reduceIte, hst]
      cases sm.receive (s.st P) c with
      | none => simp
      | some val =>
        rcases val with ⟨st', t', i', m'⟩
        dsimp only
        have htriv : (flipB s).trivial Δ ⟨P.other, t', i'⟩ = s.trivial Δ ⟨P.other, t', i'⟩ := rfl
        rw [htriv]
        split_ifs <;> simp [flipB, GameState.accept, GameState.delete]
    · simp only [impl, QueryImpl.add_apply_inr, CryptoGames.SM.oracleImpl, CryptoGames.SM.corrImpl,
        StateT.run_bind, StateT.run_get, pure_bind]
      have hcond : ((flipB s).win || !((flipB s).corrAllowed P)) = (s.win || !(s.corrAllowed P)) := rfl
      rw [hcond]
      cases (s.win || !(s.corrAllowed P)) <;> simp [flipB, GameState.afterCorr, GameState.leak]
  unfold privAllGame privGame
  have hAdmNone : lastLeakGuessAdmissible Δ none t = true := by simp [lastLeakGuessAdmissible, CryptoGames.SM.healedBy]
  simp only [hAdmNone, Bool.true_and]
  refine evalDist_cond_eq_of_diff_inv
    (fun b => CryptoGames.SM.run sm Δ qep (Config.priv t) b A) Prod.fst
    (fun z => lastLeakGuessAdmissible Δ (canon t z.2) t) (fun z => canon t z.2 == none)
    (fun z hz => by rw [beq_iff_eq.mp hz]; exact hAdmNone) ?_
  unfold CryptoGames.SM.run
  rw [bind_assoc, bind_assoc]
  refine evalDist_bind_congr ($ᵗ Key) _ _ fun k => ?_
  have hInitFlip : flipB (initState sm k true) = initState sm k false := rfl
  rw [← hInitFlip]
  refine evalDist_smFsGuarded_flip_inv impl flipB isGe isPre
    (fun b' s => if lastLeakGuessAdmissible Δ (canon t s) t && !(canon t s == none) then some b' else none)
    (fun _ _ => rfl) (fun _ s hge => by simp [canon_eq_none_of_leaks_ge t s hge.2.2])
    (fun q s ⟨he, htL, hl⟩ z hz => by
      dsimp only [isGe]
      rcases (smOracle_step_support sm Δ qep (Config.priv t) q s hz).2 with
        ⟨he', ht', hl'⟩ | ⟨P, bad, s₁, _, hep, he', ht', hl'⟩ | ⟨P, st', pos, _, he', ht', hl'⟩ | ⟨P, _, hEq⟩
      · rw [he', ht', hl']
        exact ⟨he, htL, hl⟩
      · rw [he', ht', hl']
        exact epMgmt_epoch_mono_and_leaks_ge s s₁ Δ qep t P bad he htL hl hep
      · rw [he', ht', hl']
        exact ⟨accept_epoch_mono s P st' pos t he, htL, hl⟩
      · rw [hEq]; exact afterCorr_leaks_ge s P t he hl)
    (fun _ h => h)
    (fun u s => ⟨hFlipComm (.inl u) s (by intro _ _ _ _ h; cases h), fun z hz hp => by
      simp only [impl, QueryImpl.add_apply_inl, QueryImpl.liftTarget_apply, QueryImpl.ofLift_apply,
        StateT.run_monadLift, monadLift_self, mem_support_bind_iff, mem_support_pure_iff] at hz
      rcases hz with ⟨_, _, rfl⟩; exact hp⟩)
    (fun q s hnc hne => ⟨hFlipComm q s hne, fun ⟨htL, hleaks, _⟩ z hz => by
      have ⟨htL', hleaks'⟩ : z.2.tL = none ∧ z.2.leaks = [] := by
        rcases (smOracle_step_support sm Δ qep (Config.priv t) q s hz).2 with
          ⟨_, ht', hl'⟩ | ⟨P, bad, s₁, _, hep, _, ht', hl'⟩ | ⟨_, _, _, _, _, ht', hl'⟩ | ⟨_, hq, _⟩
        · exact ⟨ht'.trans htL, hl'.trans hleaks⟩
        · rw [ht', hl']
          exact epMgmt_tL_leaks_eq s s₁ Δ qep P bad htL hleaks hep
        · exact ⟨ht'.trans htL, hl'.trans hleaks⟩
        · exact absurd (by simp [hq, isSmCorrQuery]) hnc
      by_cases hlt : max (z.2.epoch .A) (z.2.epoch .B) < t
      · exact Or.inl ⟨htL', hleaks', hlt⟩
      · exact Or.inr ⟨Nat.le_of_not_lt hlt, fun l hl => by simp [htL'] at hl, fun l hl => by simp [hleaks'] at hl⟩⟩)
    (fun P m₀ m₁ r s k' ⟨htL, hleaks, _⟩ hkGe hkNone => by
      simp only [impl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, CryptoGames.SM.oracleImpl,
        CryptoGames.SM.challImpl, StateT.run_bind, StateT.run_get, pure_bind]
      have hwinEq : (flipB s).win = s.win := rfl
      rw [hwinEq]
      cases s.win
      swap
      · simpa only [↓reduceIte, StateT.run_pure, pure_bind] using hkNone
      simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_monadLift, monadLift_self,
        bind_assoc, pure_bind]
      refine evalDist_bind_congr (CryptoGames.SM.samIfNec r) _ _ fun ⟨_, bad⟩ => ?_
      rw [epMgmt_flipB s Δ qep P bad]
      cases hep : s.epMgmt Δ qep P bad with
      | none => simpa only [Option.map_none, StateT.run_pure, pure_bind] using hkNone
      | some s₁ =>
        simp only [Option.map_some]
        have ⟨htL1, hleaks1⟩ := epMgmt_tL_leaks_eq s s₁ Δ qep P bad htL hleaks hep
        have hcond : (!(s₁.safeCh Δ P) || !((Config.priv (Msg := Msg) t).challAllowedIn (s₁.epoch P))) =
            (!((flipB s₁).safeCh Δ P) || !((Config.priv (Msg := Msg) t).challAllowedIn ((flipB s₁).epoch P))) := rfl
        rw [← hcond]
        by_cases hskip : (!(s₁.safeCh Δ P) || !((Config.priv (Msg := Msg) t).challAllowedIn (s₁.epoch P))) = true
        · simpa only [hskip, ↓reduceIte, StateT.run_pure, pure_bind] using hkNone
        · have hepEq : s₁.epoch P = t := by
            have hall : (Config.priv (Msg := Msg) t).challAllowedIn (s₁.epoch P) = true := by
              cases hc : (Config.priv (Msg := Msg) t).challAllowedIn (s₁.epoch P) <;> simp_all
            simpa [Config.priv] using hall
          have hge : t ≤ max (s₁.epoch .A) (s₁.epoch .B) := by cases P <;> simp [hepEq]
          simp only [Bool.eq_false_iff.mpr hskip, Bool.false_eq_true, ↓reduceIte,
            StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind]
          rw [hkGe _ _ ⟨by simpa [GameState.record] using hge, fun l hl => by simp [GameState.record, htL1] at hl,
                fun l hl => by simp [GameState.record, hleaks1] at hl⟩,
              hkGe _ _
                ⟨by simpa [GameState.record, flipB] using hge, fun l hl =>
                     by simp [GameState.record, flipB, htL1] at hl,
                fun l hl => by simp [GameState.record, flipB, hleaks1] at hl⟩])
    (fun P s => ⟨hFlipComm _ s (by intro _ _ _ _ h; cases h), fun z hz hr hp => by
      simp only [impl, QueryImpl.add_apply_inr, CryptoGames.SM.oracleImpl, CryptoGames.SM.corrImpl,
        StateT.run_bind, StateT.run_get, pure_bind] at hz
      split_ifs at hz
      · simp only [StateT.run_pure, mem_support_pure_iff] at hz
        subst hz
        exact Or.inl hp
      · simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, mem_support_pure_iff] at hz
        subst hz; simp at hr⟩)
    A false hfs (initState sm k true) (fun _ => ⟨rfl, rfl, by simpa [initState] using ht⟩)

private theorem implE_step_support
    {ι : Type} {tspec : OracleSpec.{0, 0} ι} {HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv : Type}
    [DecidableEq M] [DecidableEq T] [DecidableEq E] [Inhabited E]
    (hk : Hooks tspec HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv)
    (Δ qep maxSkip : ℕ) (cfg : Config M) (π : Policy)
    (q : (unifSpec +
      CryptoGames.SM.spec (CryptoGames.SM.Construction.PartyState Γ T Sig SS RS) M CCoins (Header T × E)).Domain)
    (es : EState (CryptoGames.SM.Engine.VP Γv T Sv SSv RSv) M (Header T × E) HS)
    {u : (unifSpec +
      CryptoGames.SM.spec (CryptoGames.SM.Construction.PartyState Γ T Sig SS RS) M CCoins (Header T × E)).Range q ×
      EState (CryptoGames.SM.Engine.VP Γv T Sv SSv RSv) M (Header T × E) HS}
    (hu : u ∈ support ((implE hk Δ qep maxSkip cfg π q).run es)) :
    (es.abort = true → u.2.abort = true) ∧
    (u.2.abort = true ∧ u.2.g = es.g ∨
     (u.2.g.epoch = es.g.epoch ∧ u.2.g.tL = es.g.tL ∧ u.2.g.leaks = es.g.leaks) ∨
     (∃ P bad s₁, ¬ isSmCorrQuery (St := CryptoGames.SM.Construction.PartyState Γ T Sig SS RS) q = true ∧
        es.g.epMgmt Δ qep P bad = some s₁ ∧ u.2.g.epoch = s₁.epoch ∧ u.2.g.tL = s₁.tL ∧ u.2.g.leaks = s₁.leaks) ∨
     (∃ P st' pos, ¬ isSmCorrQuery (St := CryptoGames.SM.Construction.PartyState Γ T Sig SS RS) q = true ∧
        u.2.g.epoch = (es.g.accept P st' pos).epoch ∧ u.2.g.tL = es.g.tL ∧ u.2.g.leaks = es.g.leaks) ∨
     (∃ P, q = .inr (.inr P) ∧ u.2.g = es.g.afterCorr P)) := by
  have hLiftH : ∀ {α : Type} (m : CryptoGames.SM.Engine.HM tspec HS α)
      (es0 : EState (CryptoGames.SM.Engine.VP Γv T Sv SSv RSv) M (Header T × E) HS),
      ∀ w ∈ support ((liftH m).run es0), w.2.abort = es0.abort ∧ w.2.g = es0.g := fun _ _ _ hw => by
    unfold liftH StateT.run at hw
    rw [mem_support_bind_iff] at hw
    rcases hw with ⟨⟨_, _⟩, _, hw⟩; rw [mem_support_pure_iff] at hw; subst hw; exact ⟨rfl, rfl⟩
  have hCommit : ∀ (s0 : GameState (CryptoGames.SM.Engine.VP Γv T Sv SSv RSv) M (Header T × E)) P old new pos es1,
      es1.g = es.g → es.abort ≠ true →
      ∀ z ∈ support ((commitE hk s0 P old new pos).run es1),
        (z.1 = none ∧ z.2.abort = true ∧ z.2.g = es.g) ∨
        (∃ s1, z.1 = some s1 ∧ s1.epoch = (s0.accept P new pos).epoch ∧ s1.tL = s0.tL ∧ s1.leaks =
          s0.leaks) := fun s0 P old new pos es1 hg1 _ z hz => by
    simp only [commitE, StateT.run_bind, mem_support_bind_iff] at hz
    rcases hz with ⟨⟨r', es2⟩, h1', h2'⟩; have ⟨_, hg2⟩ := hLiftH _ es1 _ h1'
    cases r' with
    | none =>
      simp only [abortE, StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind, mem_support_pure_iff] at h2'
      subst h2'
      exact Or.inl ⟨rfl, rfl, hg2.trans hg1⟩
    | some _ =>
      simp only [StateT.run_pure, mem_support_pure_iff] at h2'
      subst h2'
      exact Or.inr ⟨_, rfl, rfl, rfl, rfl⟩
  rcases q with n | ((((⟨P, m, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P)
  · simp only [implE, CryptoGames.SM.Engine.coinsE, QueryImpl.add_apply_inl,
      StateT.run_lift, mem_support_bind_iff, mem_support_pure_iff] at hu
    rcases hu with ⟨_, _, rfl⟩; exact ⟨id, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩
  · simp only [implE, transmitE, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
      StateT.run_bind, StateT.run_get, pure_bind] at hu
    split_ifs at hu with hab; · simp only [StateT.run_pure, mem_support_pure_iff] at hu; subst hu; exact
                      ⟨id, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩
    have hna : es.abort ≠ true := fun h => hab (by simp [h])
    cases hep : es.g.epMgmt Δ qep P r.isSome with
    | none =>
      simp only [hep, StateT.run_pure, mem_support_pure_iff] at hu
      subst hu
      exact ⟨fun h => absurd h hna, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩
    | some s₁ =>
      simp only [hep] at hu
      split_ifs at hu
      · simp only [abortE, StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind, mem_support_pure_iff] at hu
        subst hu
        exact ⟨fun _ => rfl, Or.inl ⟨rfl, rfl⟩⟩
      · simp only [StateT.run_bind, mem_support_bind_iff] at hu
        rcases hu with ⟨⟨vr, es1⟩, h1, h2⟩; have ⟨_, hg1⟩ := hLiftH _ es _ h1
        cases vr with
        | none =>
          simp only [abortE, StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind, mem_support_pure_iff] at h2
          subst h2
          exact ⟨fun _ => rfl, Or.inl ⟨rfl, hg1⟩⟩
        | some _ =>
          simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind, mem_support_pure_iff] at h2
          subst h2
          exact ⟨fun h =>
            absurd h hna, Or.inr (Or.inr (Or.inl ⟨P, r.isSome, s₁, by simp [isSmCorrQuery], hep, rfl, rfl, rfl⟩))⟩
  · simp only [implE, challE, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
      StateT.run_bind, StateT.run_get, pure_bind] at hu
    by_cases hab : (es.abort || es.g.win) = true
    · simp only [hab, ↓reduceIte, StateT.run_pure, mem_support_pure_iff] at hu
      subst hu
      exact ⟨id, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩
    simp only [Bool.eq_false_iff.mpr hab, Bool.false_eq_true, ↓reduceIte] at hu
    have hna : es.abort ≠ true := fun h => hab (by simp [h])
    cases hep : es.g.epMgmt Δ qep P r.isSome with
    | none =>
      simp only [hep, StateT.run_pure, mem_support_pure_iff] at hu
      subst hu
      exact ⟨fun h => absurd h hna, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩
    | some s₁ =>
      simp only [hep] at hu
      by_cases hskip : (!(s₁.safeCh Δ P) || !(cfg.challAllowedIn (s₁.epoch P))) = true
      · simp only [hskip, ↓reduceIte, StateT.run_pure, mem_support_pure_iff] at hu
        subst hu
        exact ⟨fun h => absurd h hna, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩
      simp only [Bool.eq_false_iff.mpr hskip, Bool.false_eq_true, ↓reduceIte] at hu
      by_cases hdoom : π.leakDoom es.g s₁ = true
      · simp only [hdoom, ↓reduceIte, abortE, StateT.run_bind, StateT.run_modify, StateT.run_pure,
          pure_bind, mem_support_pure_iff] at hu
        subst hu
        exact ⟨fun _ => rfl, Or.inl ⟨rfl, rfl⟩⟩
      simp only [Bool.eq_false_iff.mpr hdoom, Bool.false_eq_true, ↓reduceIte, StateT.run_bind,
        mem_support_bind_iff] at hu
      rcases hu with ⟨⟨vr, es1⟩, h1, h2⟩; have ⟨_, hg1⟩ := hLiftH _ es _ h1
      cases vr with
      | none =>
        simp only [abortE, StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind, mem_support_pure_iff] at h2
        subst h2
        exact ⟨fun _ => rfl, Or.inl ⟨rfl, hg1⟩⟩
      | some _ =>
        simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind, mem_support_pure_iff] at h2
        subst h2
        exact ⟨fun h =>
          absurd h hna, Or.inr (Or.inr (Or.inl ⟨P, r.isSome, s₁, by simp [isSmCorrQuery], hep, rfl, rfl, rfl⟩))⟩
  · simp only [implE, deliverE, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
      StateT.run_bind, StateT.run_get, pure_bind] at hu
    split_ifs at hu with hab; · simp only [StateT.run_pure, mem_support_pure_iff] at hu; subst hu; exact
                      ⟨id, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩
    have hna : es.abort ≠ true := fun h => hab (by simp [h])
    cases htr : es.g.inTransit P.other c with
    | none =>
      simp only [htr, StateT.run_pure, mem_support_pure_iff] at hu
      subst hu
      exact ⟨fun h => absurd h hna, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩
    | some r =>
      simp only [htr, StateT.run_bind, mem_support_bind_iff] at hu
      rcases hu with ⟨⟨vr, es1⟩, h1, h2⟩; have ⟨_, hg1⟩ := hLiftH _ es _ h1
      rcases vr with _ | (_ | val)
      · simp only [abortE, StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind, mem_support_pure_iff] at h2
        subst h2
        exact ⟨fun _ => rfl, Or.inl ⟨rfl, hg1⟩⟩
      · split_ifs at h2 <;>
          (simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind, mem_support_pure_iff] at h2;
           subst h2; exact ⟨fun h => absurd h hna, Or.inr (Or.inl ⟨by rw [hg1], by rw [hg1], by rw [hg1]⟩)⟩)
      · simp only [StateT.run_bind, mem_support_bind_iff] at h2
        rcases h2 with ⟨⟨os1, es2⟩, hC, hc2⟩
        rcases hCommit es.g P (es.g.st P) val.1 r.pos es1 hg1 hna _ hC with ⟨rfl, hab2, hg2⟩ | ⟨s1, rfl, he1, ht1, hl1⟩
        · simp only [StateT.run_pure, mem_support_pure_iff] at hc2
          subst hc2
          exact ⟨fun _ => hab2, Or.inl ⟨hab2, hg2⟩⟩
        · simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind, mem_support_pure_iff] at hc2
          subst hc2
          split_ifs <;> exact
            ⟨fun h =>
              absurd h hna, Or.inr (Or.inr (Or.inr (Or.inl ⟨P, val.1, r.pos, by simp [isSmCorrQuery], he1, ht1, hl1⟩)))⟩
  · simp only [implE, injectE, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
      StateT.run_bind, StateT.run_get, pure_bind] at hu
    split_ifs at hu with hab; · simp only [StateT.run_pure, mem_support_pure_iff] at hu; subst hu; exact
                      ⟨id, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩
    have hna : es.abort ≠ true := fun h => hab (by simp [h])
    simp only [StateT.run_bind, mem_support_bind_iff] at hu
    rcases hu with ⟨⟨vr, es1⟩, h1, h2⟩; have ⟨_, hg1⟩ := hLiftH _ es _ h1
    rcases vr with _ | (_ | val)
    · simp only [abortE, StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind, mem_support_pure_iff] at h2
      subst h2
      exact ⟨fun _ => rfl, Or.inl ⟨rfl, hg1⟩⟩
    · simp only [StateT.run_pure, mem_support_pure_iff] at h2
      subst h2
      exact ⟨fun h => absurd h hna, Or.inr (Or.inl ⟨by rw [hg1], by rw [hg1], by rw [hg1]⟩)⟩
    · dsimp only at h2
      by_cases hqep : qep + 1 < val.2.1
      · simp only [hqep, ↓reduceIte, StateT.run_pure, mem_support_pure_iff] at h2
        subst h2
        exact ⟨fun h => absurd h hna, Or.inr (Or.inl ⟨by rw [hg1], by rw [hg1], by rw [hg1]⟩)⟩
      simp only [hqep, ↓reduceIte] at h2
      cases htriv : es.g.trivial Δ ⟨P.other, val.2.1, val.2.2.1⟩ with
      | false =>
        simp only [htriv, Bool.false_eq_true, ↓reduceIte] at h2
        split_ifs at h2 <;>
          (simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind, mem_support_pure_iff] at h2;
           subst h2; exact ⟨fun h => absurd h hna, Or.inr (Or.inl ⟨by rw [hg1], by rw [hg1], by rw [hg1]⟩)⟩)
      | true =>
        simp only [htriv, ↓reduceIte, StateT.run_bind, mem_support_bind_iff] at h2
        rcases h2 with ⟨⟨os1, es2⟩, hC, hc2⟩
        rcases hCommit es.g P (es.g.st P) val.1
          ⟨P.other, val.2.1, val.2.2.1⟩ es1 hg1 hna _ hC with ⟨rfl, hab2, hg2⟩ | ⟨s1, rfl, he1, ht1, hl1⟩
        · simp only [StateT.run_pure, mem_support_pure_iff] at hc2
          subst hc2
          exact ⟨fun _ => hab2, Or.inl ⟨hab2, hg2⟩⟩
        · simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind, mem_support_pure_iff] at hc2
          subst hc2
          exact ⟨fun h =>
            absurd h hna,
              Or.inr (Or.inr
                (Or.inr (Or.inl ⟨P, val.1, ⟨P.other, val.2.1, val.2.2.1⟩, by simp [isSmCorrQuery], he1, ht1, hl1⟩)))⟩
  · simp only [implE, corrE, QueryImpl.add_apply_inr, StateT.run_bind, StateT.run_get, pure_bind] at hu
    split_ifs at hu with hab
    · simp only [StateT.run_pure, mem_support_pure_iff] at hu
      subst hu
      exact ⟨id, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩
    · simp only [abortE, StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind, mem_support_pure_iff] at hu
      subst hu
      exact ⟨fun _ => rfl, Or.inl ⟨rfl, rfl⟩⟩
    · have hna : es.abort ≠ true := fun h => hab (by simp [h])
      simp only [StateT.run_bind, mem_support_bind_iff] at hu
      rcases hu with ⟨⟨vr, es1⟩, h1, h2⟩; have ⟨_, hg1⟩ := hLiftH _ es _ h1
      cases vr with
      | none =>
        simp only [abortE, StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind, mem_support_pure_iff] at h2
        subst h2
        exact ⟨fun _ => rfl, Or.inl ⟨rfl, hg1⟩⟩
      | some _ =>
        simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind, mem_support_pure_iff] at h2
        subst h2
        exact ⟨fun h => absurd h hna, Or.inr (Or.inr (Or.inr (Or.inr ⟨P, rfl, rfl⟩)))⟩

/-- Under `SmFsGuarded false`, `CKA.branch ... redCKAPrivUUniAll` has the exact same distribution
as `CKA.branch ... (redCKAPrivUUniAt ... none t)` for every `t > 0`, by the same `b ↦ !b`
symmetry on traces with `canon t es.g ≠ none`. -/
private theorem evalDist_redCKAPrivUUniAll_eq_redCKAPrivUUniAt_none_of_smFsGuarded
    {KC Γ CCoins T I KR Sig K SS RS M E : Type}
    [DecidableEq T] [DecidableEq M] [DecidableEq E] [DecidableEq I] [Inhabited E]
    [SampleableType KR] [SampleableType KC] [SampleableType CCoins] [SampleableType I]
    [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (Δcka qep t : ℕ) (ht : 0 < t)
    (A : SchemeAdversary Γ T Sig SS RS M CCoins E) (hfs : SmFsGuarded false A) :
    𝒟[CryptoGames.CKA.branch cka Δcka 0 false
        (redCKAPrivUUniAll cka prng fs lam Δcka qep t A)] =
    𝒟[CryptoGames.CKA.branch cka Δcka 0 false
        (redCKAPrivUUniAt cka prng fs lam Δcka qep none t A)] := by
  let hk := CryptoGames.SM.Construction.hooksCKAU cka prng fs Δcka ⟨false, none, t⟩
  let π := polUni12 Δcka t
  let cfg : Config M := Config.priv t
  let Δ := 2 + Δcka
  let innerImpl := implE hk Δ qep fs.maxSkip cfg π
  let ESt := EState (CryptoGames.SM.Engine.VP (Option Γ) T Sig SS RS) M (Header T × E)
    (CryptoGames.SM.Construction.CKAUState T I K)
  have hLiftHFlip : ∀ {α : Type} (m : CryptoGames.SM.Engine.HM (CryptoGames.CKA.spec Γ CCoins T I)
      (CryptoGames.SM.Construction.CKAUState T I K) α) (es : ESt),
      (liftH m).run (flipBE es) = Prod.map id flipBE <$> (liftH m).run es := fun _ _ => by simp [flipBE]
  have hCommitFlip : ∀ s P old new pos (es : ESt),
      (commitE hk (flipB s) P old new pos).run (flipBE es) =
        Prod.map (Option.map flipB) flipBE <$> (commitE hk s P old new pos).run es := by
    intro s P old new pos es
    simp only [commitE, StateT.run_bind, hLiftHFlip, bind_map_left, map_bind]
    have hhk : hk.commit ((flipB s).accept P new pos) P old new = hk.commit (s.accept P new pos) P old new := rfl
    rw [hhk]
    exact bind_congr fun ⟨r, _⟩ => by cases r <;> simp [abortE, flipB, flipBE, GameState.accept, GameState.delete]
  have hFlipComm : ∀ q (es : ESt),
      (∀ P m₀ m₁ r, q ≠ .inr (.inl (.inl (.inl (.inr (P, m₀, m₁, r)))))) →
      (innerImpl q).run (flipBE es) = Prod.map id flipBE <$> (innerImpl q).run es := by
    intro q es hne
    rcases q with n | ((((⟨P, m, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P)
    · simp [innerImpl, implE, CryptoGames.SM.Engine.coinsE, flipBE, StateT.run_lift, map_eq_bind_pure_comp]
    · simp only [innerImpl, implE, transmitE, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
        StateT.run_bind, StateT.run_get, pure_bind]
      have hcond : ((flipBE es).abort || (flipBE es).g.win) = (es.abort || es.g.win) := rfl
      rw [hcond]
      cases (es.abort || es.g.win)
      swap
      · simp [flipBE]
      simp only [Bool.false_eq_true, ↓reduceIte, flipBE, epMgmt_flipB]
      cases es.g.epMgmt Δ qep P r.isSome with
      | none => simp [flipBE]
      | some s₁ =>
        simp only [Option.map_some]
        have hdoom : π.leakDoom (flipB es.g) (flipB s₁) = π.leakDoom es.g s₁ := rfl
        simp only [hdoom]
        cases π.leakDoom es.g s₁
        swap
        · simp [abortE, flipBE]
        simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind]
        have hv : CryptoGames.SM.Engine.vSend hk (flipB s₁) P ((flipB s₁).st P) m none r =
            CryptoGames.SM.Engine.vSend hk s₁ P (s₁.st P) m none r := rfl
        have hL := hLiftHFlip (CryptoGames.SM.Engine.vSend hk s₁ P (s₁.st P) m none r) es
        simp only [flipBE] at hL
        rw [hv, hL, bind_map_left, map_bind]
        exact bind_congr fun ⟨vr, _⟩ => by cases vr <;> (simp [abortE, flipB, flipBE, GameState.record,
                                                          GameState.safeCh]; try rfl)
    · exact absurd rfl (hne P m₀ m₁ r)
    · simp only [innerImpl, implE, deliverE, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
        StateT.run_bind, StateT.run_get, pure_bind]
      have hcond : ((flipBE es).abort || (flipBE es).g.win) = (es.abort || es.g.win) := rfl
      rw [hcond]
      cases (es.abort || es.g.win)
      swap
      · simp [flipBE]
      have htr : (flipBE es).g.inTransit P.other c = es.g.inTransit P.other c := rfl
      simp only [Bool.false_eq_true, ↓reduceIte, htr]
      cases es.g.inTransit P.other c with
      | none => simp [flipBE]
      | some r =>
        simp only [StateT.run_bind]
        have hv : CryptoGames.SM.Engine.vRecv hk (flipBE es).g P ((flipBE es).g.st P) c (some r) =
            CryptoGames.SM.Engine.vRecv hk es.g P (es.g.st P) c (some r) := rfl
        rw [hv, hLiftHFlip, bind_map_left, map_bind]
        refine bind_congr fun ⟨vr, es1⟩ => ?_
        dsimp only [Function.comp_apply, Prod.map_apply, id_eq]
        rcases vr with _ | (_ | ⟨st', t', i', m'⟩)
        · simp [abortE, flipBE]
        · have hm : (flipBE es).g.mustBeCorrect fs.maxSkip P r = es.g.mustBeCorrect fs.maxSkip P r := rfl
          simp only [flipBE] at hm ⊢
          simp only [hm]
          split_ifs <;> simp [flipB, flipBE]
        · dsimp only
          simp only [StateT.run_bind, flipBE]
          have hst : (flipB es.g).st P = es.g.st P := rfl
          have hC := hCommitFlip es.g P (es.g.st P) st' r.pos es1
          simp only [flipBE] at hC
          rw [hst, hC, bind_map_left, map_bind]
          refine bind_congr fun ⟨os1, _⟩ => ?_
          dsimp only [Function.comp_apply, Prod.map_apply, id_eq]
          cases os1 with
          | none => simp [flipBE]
          | some _ =>
            have hm : (flipB es.g).mustBeCorrect fs.maxSkip P r = es.g.mustBeCorrect fs.maxSkip P r := rfl
            have hch : (flipB es.g).chall.contains r.pos = es.g.chall.contains r.pos := rfl
            simp only [hm, hch]
            split_ifs <;> simp [flipB, flipBE]
    · simp only [innerImpl, implE, injectE, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
        StateT.run_bind, StateT.run_get, pure_bind]
      have hcond :
        ((flipBE es).abort || (flipBE es).g.win ||
          ((flipBE es).g.inTransit P.other c).isSome || !((flipBE es).g.safeInj Δ)) =
          (es.abort || es.g.win || (es.g.inTransit P.other c).isSome || !(es.g.safeInj Δ)) := rfl
      rw [hcond]
      cases (es.abort || es.g.win || (es.g.inTransit P.other c).isSome || !(es.g.safeInj Δ))
      swap
      · simp [flipBE]
      simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind]
      have hv : CryptoGames.SM.Engine.vRecv hk (flipBE es).g P ((flipBE es).g.st P) c none =
          CryptoGames.SM.Engine.vRecv hk es.g P (es.g.st P) c none := rfl
      rw [hv, hLiftHFlip, bind_map_left, map_bind]
      refine bind_congr fun ⟨vr, es1⟩ => ?_
      dsimp only [Function.comp_apply, Prod.map_apply, id_eq]
      rcases vr with _ | (_ | ⟨st', t', i', m'⟩)
      · simp [abortE, flipBE]
      · simp [flipBE]
      · dsimp only
        have htriv : (flipBE es).g.trivial Δ ⟨P.other, t', i'⟩ = es.g.trivial Δ ⟨P.other, t', i'⟩ := rfl
        simp only [flipBE] at htriv ⊢
        by_cases hqep : qep + 1 < t'
        · simp [hqep, flipBE]
        simp only [hqep, ↓reduceIte, htriv]
        cases es.g.trivial Δ ⟨P.other, t', i'⟩ with
        | true =>
          simp only [↓reduceIte, StateT.run_bind]
          have hst : (flipB es.g).st P = es.g.st P := rfl
          have hC := hCommitFlip es.g P (es.g.st P) st' ⟨P.other, t', i'⟩ es1
          simp only [flipBE] at hC
          rw [hst, hC, bind_map_left, map_bind]
          exact bind_congr fun ⟨os1, _⟩ =>
            by dsimp only [Function.comp_apply, Prod.map_apply, id_eq]; cases os1 <;> simp [flipB, flipBE]
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          split_ifs <;> simp [flipB, flipBE]
    · simp only [innerImpl, implE, corrE, QueryImpl.add_apply_inr, StateT.run_bind, StateT.run_get, pure_bind]
      have hcond : ((flipBE es).abort || (flipBE es).g.win || !((flipBE es).g.corrAllowed P)) =
          (es.abort || es.g.win || !(es.g.corrAllowed P)) := rfl; rw [hcond]
      cases (es.abort || es.g.win || !(es.g.corrAllowed P))
      swap
      · simp [flipBE]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hdoom : (π.leakDoom (flipBE es).g ((flipBE es).g.afterCorr P) || π.corrDoom (flipBE es).g P) =
          (π.leakDoom es.g (es.g.afterCorr P) || π.corrDoom es.g P) := rfl
      simp only [hdoom]
      cases (π.leakDoom es.g (es.g.afterCorr P) || π.corrDoom es.g P)
      swap
      · simp [abortE, flipBE]
      simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind]
      have hv : hk.reveal (flipBE es).g P ((flipBE es).g.st P) = hk.reveal es.g P (es.g.st P) := rfl
      rw [hv, hLiftHFlip, bind_map_left, map_bind]
      exact bind_congr fun ⟨vr, _⟩ => by
        dsimp only [Function.comp_apply, Prod.map_apply, id_eq]
        cases vr <;> simp [abortE, flipB, flipBE, GameState.afterCorr, GameState.leak]
  unfold CryptoGames.CKA.branch redCKAPrivUUniAll redCKAPrivUUniAt
  refine evalDist_bind_congr ($ᵗ KC) _ _ fun kc => ?_
  set outerImpl :=
    (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (CryptoGames.CKA.GameState Γ T) ProbComp) +
      CryptoGames.CKA.oracleImpl cka Δcka 0
  set os₀ : CryptoGames.CKA.GameState Γ T := CryptoGames.CKA.initState cka kc false
  have hOfLiftId : QueryImpl.ofLift unifSpec ProbComp = QueryImpl.id' unifSpec := funext fun _ => rfl
  have hSampleT : ∀ (os : CryptoGames.CKA.GameState Γ T),
      (simulateQ outerImpl
        (sampleT Bool : CryptoGames.SM.Engine.TComp (CryptoGames.CKA.spec Γ CCoins T I) Bool)).run os =
        (·, os) <$> ($ᵗ Bool : ProbComp Bool) := fun os => by
    dsimp only [outerImpl]
    rw [hOfLiftId]
    simp [sampleT, QueryImpl.simulateQ_add_liftM_left, simulateQ_liftTarget]
  simp only [StateT.run'_eq, simulateQ_bind, StateT.run_bind, map_bind, hSampleT, bind_map_left]
  have hAdmNone : lastLeakGuessAdmissible (2 + Δcka) none t = true := by
    simp [lastLeakGuessAdmissible, CryptoGames.SM.healedBy]
  have hPostAllEq :
      (do let a ← ($ᵗ Bool : ProbComp Bool)
          let a_1 ← (simulateQ outerImpl (runCKAUUni cka prng fs lam Δcka qep t a A)).run os₀
          (fun x => x.1) <$> (simulateQ outerImpl
            (match a_1.1 with
             | none => sampleT Bool
             | some (b', es) => if privValidUni (2 + Δcka) t es then pure (a == b') else sampleT Bool)).run a_1.2) =
      (do let a ← ($ᵗ Bool : ProbComp Bool)
          let a_1 ← (simulateQ outerImpl (runCKAUUni cka prng fs lam Δcka qep t a A)).run os₀
          if (match a_1.1 with | none => false | some (_, es) => privValidUni (2 + Δcka) t es)
          then pure (a == (match a_1.1 with | none => false | some (b', _) => b')) else ($ᵗ Bool : ProbComp Bool)) :=
    bind_congr fun a => bind_congr fun ⟨r, os1⟩ => by
      rcases r with _ | ⟨b', es⟩
      · simp [hSampleT]
      · dsimp only
        split_ifs <;> simp [hSampleT]
  have hPostAtEq :
      (do let a ← ($ᵗ Bool : ProbComp Bool)
          let a_1 ← (simulateQ outerImpl (runCKAUUni cka prng fs lam Δcka qep t a A)).run os₀
          (fun x => x.1) <$> (simulateQ outerImpl
            (match a_1.1 with
             | none => sampleT Bool
             | some (b', es) => CryptoGames.SM.Engine.privOut (2 + Δcka) ⟨false, none, t⟩ a b' es)).run a_1.2) =
      (do let a ← ($ᵗ Bool : ProbComp Bool)
          let a_1 ← (simulateQ outerImpl (runCKAUUni cka prng fs lam Δcka qep t a A)).run os₀
          if (match a_1.1 with | none => false | some (_, es) => !es.abort && (canon t es.g == none))
          then pure (a == (match a_1.1 with | none => false | some (b', _) => b')) else ($ᵗ Bool : ProbComp Bool)) :=
    bind_congr fun a => bind_congr fun ⟨r, os1⟩ => by
      rcases r with _ | ⟨b', es⟩; · simp [hSampleT]
      · unfold CryptoGames.SM.Engine.privOut
        simp only [hAdmNone, Bool.and_true]
        split_ifs
        · simp
        · dsimp only [outerImpl]
          rw [hOfLiftId]
          simp [QueryImpl.simulateQ_add_liftM_left, simulateQ_liftTarget]
  refine Eq.trans (congrArg evalDist hPostAllEq) (Eq.trans ?_ (congrArg evalDist hPostAtEq).symm)
  refine evalDist_cond_eq_of_diff_inv
    (fun b => (simulateQ outerImpl (runCKAUUni cka prng fs lam Δcka qep t b A)).run os₀)
    (fun z => match z.1 with | none => false | some (b', _) => b')
    (fun z => match z.1 with | none => false | some (_, es) => privValidUni Δ t es)
    (fun z => match z.1 with | none => false | some (_, es) => !es.abort && (canon t es.g == none))
    (fun z hz => by
      rcases hr : z.1 with _ | ⟨b', es⟩
      · simp [hr] at hz
      · simp only [hr, Bool.and_eq_true, beq_iff_eq] at hz; simp [privValidUni, hz.1, hz.2, Δ, hAdmNone]) ?_
  unfold runCKAUUni engRun
  simp only [simulateQ_bind, StateT.run_bind, bind_assoc]
  refine evalDist_bind_congr _ _ _ fun ⟨⟨vs, h1⟩, os1⟩ => ?_
  cases vs with
  | none => simp only [simulateQ_pure, StateT.run_pure, pure_bind]
  | some p =>
    simp only [simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure, bind_assoc, pure_bind]
    let combImpl :
      QueryImpl
        (unifSpec + CryptoGames.SM.spec (CryptoGames.SM.Construction.PartyState Γ T Sig SS RS) M CCoins (Header T × E))
        (StateT (ESt × CryptoGames.CKA.GameState Γ T) ProbComp) := fun q =>
      StateT.mk fun ⟨es, os⟩ => (fun z => (z.1.1, (z.1.2, z.2))) <$> (simulateQ outerImpl ((innerImpl q).run es)).run os
    have hCombRun : ∀ {α : Type} (oa : AdversaryComp _ M CCoins (Header T × E) α) es os,
        (simulateQ outerImpl ((simulateQ innerImpl oa).run es)).run os =
          (fun z => ((z.1, z.2.1), z.2.2)) <$> (simulateQ combImpl oa).run (es, os) := by
      intro α oa; induction oa using OracleComp.inductionOn with
      | pure _ =>
        intro _ _
        simp
      | query_bind q cont ih =>
        intro es os
        simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, combImpl, StateT.run_mk,
          map_bind, bind_map_left]
        exact bind_congr fun ⟨⟨r, es'⟩, os'⟩ => ih r es' os'
    let esT : ESt := { g := { st := fun P => match P with | .A => p.1 | .B => p.2, b := true }, h := h1 }
    let flipC : ESt × CryptoGames.CKA.GameState Γ T → ESt × CryptoGames.CKA.GameState Γ T := fun x => (flipBE x.1, x.2)
    let isGeC : ESt × CryptoGames.CKA.GameState Γ T → Prop := fun x =>
      x.1.abort = true ∨ (t ≤ max (x.1.g.epoch .A) (x.1.g.epoch .B) ∧
        (∀ l, x.1.g.tL = some l → t ≤ l) ∧ (∀ l ∈ x.1.g.leaks, t ≤ l))
    let isPreC : ESt × CryptoGames.CKA.GameState Γ T → Prop := fun x =>
      x.1.g.tL = none ∧ x.1.g.leaks = [] ∧ max (x.1.g.epoch .A) (x.1.g.epoch .B) < t
    have hCombFlip : ∀ q x, (∀ P m₀ m₁ r, q ≠ .inr (.inl (.inl (.inl (.inr (P, m₀, m₁, r)))))) →
        (combImpl q).run (flipC x) = Prod.map id flipC <$> (combImpl q).run x := fun q ⟨es, os⟩ hne => by
      dsimp only [combImpl, flipC, StateT.run_mk]
      rw [hFlipComm q es hne, simulateQ_map, StateT.run_map, Functor.map_map, Functor.map_map]
      rfl
    have hCombSupp : ∀ q x (P' : _ → Prop), (∀ u ∈ support ((innerImpl q).run x.1), P' u) →
        ∀ z ∈ support ((combImpl q).run x), P' (z.1, z.2.1) := fun q ⟨es, os⟩ P' hP' z hz => by
      dsimp only [combImpl, StateT.run_mk] at hz
      rw [map_eq_bind_pure_comp, mem_support_bind_iff] at hz
      rcases hz with ⟨⟨⟨r, es'⟩, os'⟩, h1', h2'⟩; rw [Function.comp_apply, mem_support_pure_iff] at h2'; subst h2'
      exact mem_support_simulateQ_stateT_fst outerImpl ((innerImpl q).run es) P' hP' os h1'
    change 𝒟[(simulateQ outerImpl ((simulateQ innerImpl A).run esT)).run os1 >>= fun x =>
        pure (if privValidUni Δ t x.1.2 && !(!x.1.2.abort && (canon t x.1.2.g == none)) then some x.1.1 else none)] =
      𝒟[(simulateQ outerImpl ((simulateQ innerImpl A).run (flipBE esT))).run os1 >>= fun x =>
        pure (if privValidUni Δ t x.1.2 && !(!x.1.2.abort && (canon t x.1.2.g == none)) then some x.1.1 else none)]
    rw [hCombRun A esT os1, hCombRun A (flipBE esT) os1, bind_map_left, bind_map_left]
    change 𝒟[(simulateQ combImpl A).run (esT, os1) >>= _] = 𝒟[(simulateQ combImpl A).run (flipC (esT, os1)) >>= _]
    exact evalDist_smFsGuarded_flip_inv combImpl flipC isGeC isPreC
      (fun b' x => if privValidUni Δ t x.1 && !(!x.1.abort && (canon t x.1.g == none)) then some b' else none)
      (fun _ _ => rfl)
      (fun _ ⟨es, _⟩ h => by
        rcases h with hab | ⟨_, _, hle⟩
        · dsimp only at hab
          simp [privValidUni, hab]
        · cases hab : es.abort <;> simp [privValidUni, hab, canon_eq_none_of_leaks_ge t es.g hle, Δ, hAdmNone])
      (fun q x hpre z hz => hCombSupp q x (fun u => u.2.abort = true ∨ (t ≤ max (u.2.g.epoch .A) (u.2.g.epoch .B) ∧
          (∀ l, u.2.g.tL = some l → t ≤ l) ∧ (∀ l ∈ u.2.g.leaks, t ≤ l))) (fun u hu => by
        have ⟨habMono, hdisj⟩ := implE_step_support hk Δ qep fs.maxSkip cfg π q x.1 hu
        rcases hpre with hab | ⟨he, htL, hl⟩; · exact Or.inl (habMono hab)
        rcases hdisj with ⟨hab', _⟩ | ⟨he', ht', hl'⟩ | ⟨P, bad, s₁, _, hep, he', ht', hl'⟩ |
            ⟨P, st', pos, _, he', ht', hl'⟩ | ⟨P, _, hEq⟩
        · exact Or.inl hab'
        · rw [he', ht', hl']
          exact Or.inr ⟨he, htL, hl⟩
        · rw [he', ht', hl']
          exact Or.inr (epMgmt_epoch_mono_and_leaks_ge x.1.g s₁ Δ qep t P bad he htL hl hep)
        · rw [he', ht', hl']
          exact Or.inr ⟨accept_epoch_mono x.1.g P st' pos t he, htL, hl⟩
        · rw [hEq]; exact Or.inr (afterCorr_leaks_ge x.1.g P t he hl)) z hz)
      (fun _ h => h)
      (fun u x => ⟨hCombFlip (.inl u) x (by intro _ _ _ _ h; cases h), fun z hz hp => by
        have hEq : z.2.1 = x.1 := hCombSupp (.inl u) x (fun w => w.2 = x.1) (fun w hw => by
          simp only [innerImpl, implE, CryptoGames.SM.Engine.coinsE, QueryImpl.add_apply_inl,
            StateT.run_lift, mem_support_bind_iff, mem_support_pure_iff] at hw
          rcases hw with ⟨_, _, rfl⟩; rfl) z hz
        simpa [isPreC, hEq] using hp⟩)
      (fun q x hnc hne => ⟨hCombFlip q x hne, fun ⟨htL, hleaks, _⟩ z hz => by
        have ⟨htL', hleaks'⟩ : z.2.1.g.tL = none ∧ z.2.1.g.leaks = [] :=
          hCombSupp q x (fun w => w.2.g.tL = none ∧ w.2.g.leaks = []) (fun w hw => by
            rcases (implE_step_support hk Δ qep fs.maxSkip cfg π q x.1 hw).2 with
              ⟨_, hgEq⟩ | ⟨_, ht', hl'⟩ | ⟨P, bad, s₁, _, hep, _, ht', hl'⟩ | ⟨_, _, _, _, _, ht', hl'⟩ | ⟨_, hq, _⟩
            · rw [hgEq]
              exact ⟨htL, hleaks⟩
            · exact ⟨ht'.trans htL, hl'.trans hleaks⟩
            · rw [ht', hl']
              exact epMgmt_tL_leaks_eq x.1.g s₁ Δ qep P bad htL hleaks hep
            · exact ⟨ht'.trans htL, hl'.trans hleaks⟩
            · exact absurd (by simp [hq, isSmCorrQuery]) hnc) z hz
        by_cases hlt : max (z.2.1.g.epoch .A) (z.2.1.g.epoch .B) < t
        · exact Or.inl ⟨htL', hleaks', hlt⟩
        · dsimp only [isGeC] at htL' hleaks' ⊢
          refine Or.inr (Or.inr ⟨Nat.le_of_not_lt hlt, ?_, ?_⟩)
          · intro l hl
            rw [htL'] at hl
            cases hl
          · intro l hl; rw [hleaks'] at hl; cases hl⟩)
      (fun P m₀ m₁ r ⟨es, os⟩ k' ⟨htL, hleaks, _⟩ hkGe hkNone => by
        dsimp only [combImpl, flipC, StateT.run_mk, innerImpl, implE]
        simp only [QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, challE, StateT.run_bind,
          StateT.run_get, pure_bind, bind_map_left]
        have habEq : ((flipBE es).abort || (flipBE es).g.win) = (es.abort || es.g.win) := rfl
        rw [habEq]
        cases (es.abort || es.g.win)
        swap
        · simp only [↓reduceIte, StateT.run_pure, simulateQ_pure, pure_bind]
          exact hkNone
        simp only [Bool.false_eq_true, ↓reduceIte, flipBE, epMgmt_flipB]
        cases hep : es.g.epMgmt Δ qep P r.isSome with
        | none =>
          simp only [Option.map_none, StateT.run_pure, simulateQ_pure, pure_bind]
          exact hkNone
        | some s₁ =>
          simp only [Option.map_some]
          have ⟨htL1, hleaks1⟩ := epMgmt_tL_leaks_eq es.g s₁ Δ qep P r.isSome htL hleaks hep
          have hskipEq : (!(s₁.safeCh Δ P) || !(cfg.challAllowedIn (s₁.epoch P))) =
              (!((flipB s₁).safeCh Δ P) || !(cfg.challAllowedIn ((flipB s₁).epoch P))) := rfl; rw [← hskipEq]
          by_cases hskip : (!(s₁.safeCh Δ P) || !(cfg.challAllowedIn (s₁.epoch P))) = true
          · simp only [hskip, ↓reduceIte, StateT.run_pure, simulateQ_pure, pure_bind]
            exact hkNone
          have hepEq : s₁.epoch P = t := by
            have hall : cfg.challAllowedIn (s₁.epoch P) = true := by
              cases hc : cfg.challAllowedIn (s₁.epoch P)
              · simp [hc] at hskip
              · rfl
            simpa [cfg, Config.priv] using hall
          have hge : t ≤ max (s₁.epoch .A) (s₁.epoch .B) := by cases P <;> simp [hepEq]
          have hdoomEq : π.leakDoom (flipB es.g) (flipB s₁) = π.leakDoom es.g s₁ := rfl
          simp only [Bool.eq_false_iff.mpr hskip, Bool.false_eq_true, ↓reduceIte, hdoomEq]
          by_cases hdoom : π.leakDoom es.g s₁ = true
          · simp only [hdoom, ↓reduceIte, abortE, StateT.run_bind, StateT.run_modify, StateT.run_pure,
              pure_bind, simulateQ_pure]
            rw [hkGe _ _ (Or.inl rfl), hkGe _ _ (Or.inl rfl)]
          · simp only [Bool.eq_false_iff.mpr hdoom, Bool.false_eq_true, ↓reduceIte, StateT.run_bind,
              simulateQ_bind, bind_assoc]
            refine ((evalDist_bind_congr_of_support _ _ (fun _ => pure none) fun ⟨⟨vr, _⟩, _⟩ _ => ?_).trans
              (OracleComp.evalDist_bind_const _ _)).trans (((evalDist_bind_congr_of_support _ _ (fun _ => pure none)
                fun ⟨⟨vr, _⟩, _⟩ _ => ?_).trans (OracleComp.evalDist_bind_const _ _)).symm)
            all_goals cases vr with
              | none =>
                simp only [abortE, StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind, simulateQ_pure]
                exact hkGe _ _ (Or.inl rfl)
              | some _ =>
                simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind, simulateQ_pure]
                exact hkGe _ _ (Or.inr ⟨by simpa [GameState.record, flipB] using hge,
                  fun l hl =>
                    by simp [GameState.record, flipB, htL1] at hl, fun l hl =>
                        by simp [GameState.record, flipB, hleaks1] at hl⟩))
      (fun P x => ⟨hCombFlip (.inr (.inr P)) x (by intro _ _ _ _ h; cases h), fun z hz hr hp => by
        have hres : z.2.1.abort = true ∨ z.2.1 = x.1 :=
          hCombSupp (.inr (.inr P)) x (fun w => w.1 = none → w.2.abort = true ∨ w.2 = x.1) (fun w hw hrw => by
            simp only [innerImpl, implE, corrE, QueryImpl.add_apply_inr, StateT.run_bind, StateT.run_get,
              pure_bind] at hw
            split_ifs at hw
            · simp only [StateT.run_pure, mem_support_pure_iff] at hw
              subst hw
              exact Or.inr rfl
            · simp only [abortE, StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
                mem_support_pure_iff] at hw
              subst hw
              exact Or.inl rfl
            · simp only [StateT.run_bind, mem_support_bind_iff] at hw; rcases hw with ⟨⟨vr, _⟩, _, h2⟩
              cases vr with
              | none =>
                simp only [abortE, StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
                  mem_support_pure_iff] at h2
                subst h2
                exact Or.inl rfl
              | some _ =>
                simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
                  mem_support_pure_iff] at h2; subst h2; cases hrw) z hz hr
        exact hres.elim (fun hab => Or.inr (Or.inl hab)) (fun hEq => Or.inl (by simpa [isPreC, hEq] using hp))⟩)
      A false hfs (esT, os1) (fun _ => ⟨rfl, rfl, by simpa [esT] using ht⟩)

end NoLeakInvariants

/-! ## 4. Zero-DDH Figure 8 Authenticity & Privacy under `SmNoCorr` -/

section Fig8NoCorr

private lemma evalDist_bind_apply_local_hndl {α β : Type} [MeasurableSpace β] [DiscreteMeasurableSpace β]
    (oa : ProbComp α) (f : α → ProbComp β) (s : Set β) :
    letI : MeasurableSpace α := ⊤
    𝒟[oa >>= f] s = ∫⁻ a, 𝒟[f a] s ∂𝒟[oa] := by
  let _ : MeasurableSpace α := ⊤
  have _ : DiscreteMeasurableSpace α := ⟨fun _ => trivial⟩
  rw [evalDist_bind_of_discrete,
    Measure.bind_apply MeasurableSet.of_discrete Measurable.of_discrete.aemeasurable]

private lemma apply_le_add_boolDist_hndl (μ ν : Measure Bool) [MeasureTheory.IsProbabilityMeasure μ]
    [MeasureTheory.IsProbabilityMeasure ν] (v : Bool) : μ {v} ≤ ν {v} + μ.boolDist ν := by
  cases v
  · have h := Measure.apply_true_le_add_boolDist ν μ
    rw [Measure.boolDist_comm] at h
    have : μ {false} + μ {true} ≤ (ν {false} + μ.boolDist ν) + μ {true} :=
      calc μ {false} + μ {true} = 1 := by
            rw [add_comm]
            exact CryptoGames.SM.Construction.PrivL15.measure_bool_true_add_false μ
        _ = ν {true} + ν {false} :=
            (CryptoGames.SM.Construction.PrivL15.measure_bool_true_add_false ν).symm
        _ ≤ (μ {true} + μ.boolDist ν) + ν {false} := by gcongr
        _ = (ν {false} + μ.boolDist ν) + μ {true} := by ring
    exact (ENNReal.add_le_add_iff_right (MeasureTheory.measure_ne_top μ _)).1 this
  · exact Measure.apply_true_le_add_boolDist μ ν

private lemma boolDist_bind_le_lintegral_hndl {α : Type} (oa : ProbComp α)
    (f g : α → ProbComp Bool) :
    letI : MeasurableSpace α := ⊤
    𝒟[oa >>= f].boolDist 𝒟[oa >>= g] ≤ ∫⁻ a, 𝒟[f a].boolDist 𝒟[g a] ∂𝒟[oa] := by
  let _ : MeasurableSpace α := ⊤
  have _ : DiscreteMeasurableSpace α := ⟨fun _ => trivial⟩
  refine Measure.boolDist_le_of_apply_le _ _ fun v => ?_
  rw [evalDist_bind_apply_local_hndl, evalDist_bind_apply_local_hndl,
    ← MeasureTheory.lintegral_add_left Measurable.of_discrete]
  exact MeasureTheory.lintegral_mono fun a => apply_le_add_boolDist_hndl _ _ v

private lemma boolBias_mix_fsCoin_eq_lintegral_hndl
    {T K SS RS M E α β : Type} [DecidableEq T] [DecidableEq M] [DecidableEq E]
    [SampleableType K] (oa : ProbComp α)
    (fsFam : α → FSAEADScheme K SS RS (Header T) M E)
    (C : α → CryptoGames.FSAEAD.AdversaryComp SS RS (Header T) M E β) :
    letI : MeasurableSpace α := ⊤
    𝒟[oa >>= fun o => CryptoGames.FSAEAD.game (fsFam o)
        (show CryptoGames.FSAEAD.Adversary SS RS (Header T) M E from
          show CryptoGames.FSAEAD.AdversaryComp SS RS (Header T) M E Bool from
            C o >>= fun _ => sampleT Bool)].boolBias =
      ∫⁻ o, CryptoGames.FSAEAD.advantage (fsFam o)
        (show CryptoGames.FSAEAD.Adversary SS RS (Header T) M E from
          show CryptoGames.FSAEAD.AdversaryComp SS RS (Header T) M E Bool from
            C o >>= fun _ => sampleT Bool) ∂𝒟[oa] := by
  let _ : MeasurableSpace α := ⊤
  have _ : DiscreteMeasurableSpace α := ⟨fun _ => trivial⟩
  let W : α → ProbComp Bool := fun o => do
    let b ← $ᵗ Bool
    let k ← $ᵗ K
    let (_, st) ← (simulateQ (fsFullImpl (fsFam o)) (C o)).run (CryptoGames.FSAEAD.initState (fsFam o) k b)
    pure st.win
  have hgame : 𝒟[oa >>= fun o => CryptoGames.FSAEAD.game (fsFam o)
        (show CryptoGames.FSAEAD.Adversary SS RS (Header T) M E from
          show CryptoGames.FSAEAD.AdversaryComp SS RS (Header T) M E Bool from
            C o >>= fun _ => sampleT Bool)] =
      𝒟[(oa >>= W) >>= fun w => if w then pure true else ($ᵗ Bool : ProbComp Bool)] := by
    rw [bind_assoc]
    refine evalDist_bind_congr oa _ _ fun o => ?_
    refine CryptoGames.Lazy.DEq.evalDist_eq ?_
    unfold CryptoGames.FSAEAD.game W
    simp only [bind_assoc, pure_bind]
    refine CryptoGames.Lazy.DEq.bind_right _ fun b => CryptoGames.Lazy.DEq.bind_right _ fun k => ?_
    simp only [simulateQ_bind, StateT.run_bind, bind_assoc]
    refine CryptoGames.Lazy.DEq.bind_right _ fun z =>
      CryptoGames.SM.Construction.PrivL15.DEq.of_evalDist_eq ?_
    exact evalDist_coin_or_win (fsFam o) b z.2
  rw [hgame, boolBias_coin_or_win, evalDist_bind_apply_local_hndl]
  refine MeasureTheory.lintegral_congr fun o => ?_
  exact (advantage_bind_sampleT_bool (fs := fsFam o) (C o)).symm

/-- Zero-DDH Stage-2 mixture Theorem 12 under `SmFsGuarded false`: eliminates ALL `CKA.advantage`
terms and all `tL = some l` terms (permitting real `corr-P` Forward Secrecy), retaining only
`redPRNGPriv ... none t` and `redFSPrivUni` / `redFSPrivUniCoin`. -/
theorem theorem12_stage2_mix_fsGuarded
    {KC Γ CCoins T I KR Sig K SS RS M E α : Type}
    [DecidableEq T] [DecidableEq M] [DecidableEq E] [DecidableEq I] [Inhabited E]
    [SampleableType KR] [SampleableType KC] [SampleableType CCoins] [SampleableType I]
    [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (lam : I) (Δcka qep : ℕ) (hc : cka.Correct) (oa : ProbComp α)
    (fsFam : α → FSAEADScheme K SS RS (Header T) M E) (t : ℕ)
    (A : α → SchemeAdversary Γ T Sig SS RS M CCoins E)
    (hfs : ∀ o, SmFsGuarded false (A o)) :
    𝒟[oa >>= fun o => privAllGame (scheme cka prng (fsFam o) lam) (2 + Δcka) qep t (A o)].boolBias ≤
      2 * (𝒟[oa >>= fun o => PRFPRNG.branch prng true
              (redPRNGPriv cka prng (fsFam o) lam Δcka qep none t (A o))].boolDist
            𝒟[oa >>= fun o => PRFPRNG.branch prng false
              (redPRNGPriv cka prng (fsFam o) lam Δcka qep none t (A o))])
        + 𝒟[oa >>= fun o => CryptoGames.FSAEAD.game (fsFam o)
            (redFSPrivUni cka prng (fsFam o) lam Δcka qep t (A o))].boolBias
        + 2 * 𝒟[oa >>= fun o => CryptoGames.FSAEAD.game (fsFam o)
            (redFSPrivUniCoin cka prng (fsFam o) lam Δcka qep t (A o))].boolBias := by
  let _ : MeasurableSpace α := ⊤
  have hPrivEq : ∀ o,
      𝒟[privAllGame (scheme cka prng (fsFam o) lam) (2 + Δcka) qep t (A o)] =
      𝒟[privGame (scheme cka prng (fsFam o) lam) (2 + Δcka) qep none t (A o)] := fun o =>
    evalDist_privAllGame_eq_privGame_none_of_smFsGuarded _ (2 + Δcka) qep t (A o) (hfs o)
  set G0 := 𝒟[oa >>= fun o => privAllGame (scheme cka prng (fsFam o) lam) (2 + Δcka) qep t (A o)]
  set cT := 𝒟[oa >>= fun o => CryptoGames.CKA.branch cka Δcka 0 true
    (redCKAPriv cka prng (fsFam o) lam Δcka qep none t (A o))]
  set cF := 𝒟[oa >>= fun o => CryptoGames.CKA.branch cka Δcka 0 false
    (redCKAPriv cka prng (fsFam o) lam Δcka qep none t (A o))]
  set pT := 𝒟[oa >>= fun o => PRFPRNG.branch prng true
    (redPRNGPriv cka prng (fsFam o) lam Δcka qep none t (A o))]
  set pF := 𝒟[oa >>= fun o => PRFPRNG.branch prng false
    (redPRNGPriv cka prng (fsFam o) lam Δcka qep none t (A o))]
  set GFS := 𝒟[oa >>= fun o => CryptoGames.FSAEAD.game (fsFam o)
    (redFSPrivUni cka prng (fsFam o) lam Δcka qep t (A o))]
  set GFSC := 𝒟[oa >>= fun o => CryptoGames.FSAEAD.game (fsFam o)
    (redFSPrivUniCoin cka prng (fsFam o) lam Δcka qep t (A o))]
  have h13 : G0 = cF := by
    calc G0 = 𝒟[oa >>= fun o => privGame (scheme cka prng (fsFam o) lam) (2 + Δcka) qep none t (A o)] :=
          evalDist_bind_congr oa _ _ hPrivEq
      _ = cF := evalDist_bind_congr oa _ _ fun o =>
          (privGame_dEq_redCKAPriv cka prng (fsFam o) lam Δcka qep none t hc (A o)).evalDist_eq
  have hCKA0 : cT = cF := congrArg evalDist (bind_congr fun o => cka_branch_zero_eq cka Δcka _)
  have h14 : cT = pF :=
    evalDist_bind_congr oa _ _ fun o =>
      (branch_redCKAPriv_dEq_redPRNGPriv cka prng (fsFam o) lam Δcka qep none t (A o)).evalDist_eq
  have hG0_pF : G0 = pF := h13.trans (hCKA0.symm.trans h14)
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · have hpol0 : polUni12 Δcka 0 = (Mode.mk false none 0).policy := by
      unfold polUni12 Mode.policy
      simp
    have hfs0 : ∀ o, redFSPrivUni cka prng (fsFam o) lam Δcka qep 0 (A o) =
        redFSPriv cka prng (fsFam o) lam Δcka qep none 0 (A o) := fun o => by
      unfold redFSPrivUni redFSPriv runFSUni runFS
      rw [hpol0]
      refine bind_congr fun r => ?_
      cases r with
      | none => rfl
      | some bes =>
        rcases bes with ⟨b', es⟩
        have hc0 : canon 0 es.g = none := by
          unfold canon
          simp
        have hv : privValidUni (2 + Δcka) 0 es =
            CryptoGames.SM.Engine.privValid (2 + Δcka) ⟨false, none, 0⟩ es := by
          unfold privValidUni CryptoGames.SM.Engine.privValid
          rw [hc0]
          simp
        simp [hv]
    have hfsc0 : ∀ o, redFSPrivUniCoin cka prng (fsFam o) lam Δcka qep 0 (A o) =
        redFSPrivCoin cka prng (fsFam o) lam Δcka qep none 0 (A o) := fun o => by
      unfold redFSPrivUniCoin redFSPrivCoin runFSUni runFS
      rw [hpol0]
      rfl
    have hGC : GFSC.boolBias =
        ∫⁻ o, CryptoGames.FSAEAD.advantage (fsFam o)
          (redFSPrivCoin cka prng (fsFam o) lam Δcka qep none 0 (A o)) ∂𝒟[oa] := by
      have heq : GFSC = 𝒟[oa >>= fun o => CryptoGames.FSAEAD.game (fsFam o)
          (redFSPrivCoin cka prng (fsFam o) lam Δcka qep none 0 (A o))] :=
        congrArg evalDist (bind_congr fun o => by rw [hfsc0 o])
      rw [heq]
      exact boolBias_mix_fsCoin_eq_lintegral_hndl oa fsFam
        (fun o => runFS cka prng (fsFam o) lam Δcka qep ⟨false, none, 0⟩ 0 false (A o))
    have h15 : pT.boolDist GFS ≤ GFSC.boolBias := by
      have heq : GFS = 𝒟[oa >>= fun o => CryptoGames.FSAEAD.game (fsFam o)
          (redFSPriv cka prng (fsFam o) lam Δcka qep none 0 (A o))] :=
        congrArg evalDist (bind_congr fun o => by rw [hfs0 o])
      rw [hGC, heq]
      refine (boolDist_bind_le_lintegral_hndl oa _ _).trans (MeasureTheory.lintegral_mono fun o => ?_)
      rw [branch_true_eq_eager]
      simp only [simulateQ_redPRNGPriv]
      rw [evalDist_swap_three, evalDist_game_redFSPriv, advantage_redFSPrivCoin]
      refine boolDist_le_of_closeBy ?_
      refine closeBy_bind ($ᵗ Bool) fun b => closeBy_bind ($ᵗ K) fun k_fs => ?_
      simp only [runHM_initPRNG_eq, runHM_initFS_eq, bind_assoc]
      refine closeBy_bind ($ᵗ KR) fun kr => closeBy_bind ($ᵗ KC) fun kc => ?_
      exact closeBy_init_after_keys cka prng (fsFam o) lam Δcka qep none 0 (A o) rfl b k_fs kr kc
    rw [hG0_pF]
    have hp' : pF.boolBias ≤ pT.boolBias + 2 * pT.boolDist pF := by
      rw [Measure.boolDist_comm]
      exact boolBias_le_add_two_mul_boolDist pF pT
    have hg : pT.boolBias ≤ GFS.boolBias + 2 * pT.boolDist GFS :=
      boolBias_le_add_two_mul_boolDist pT GFS
    calc pF.boolBias
        ≤ pT.boolBias + 2 * pT.boolDist pF := hp'
      _ ≤ (GFS.boolBias + 2 * GFSC.boolBias) + 2 * pT.boolDist pF := by
          gcongr
          exact hg.trans (add_le_add le_rfl (mul_le_mul_right h15 2))
      _ = 2 * pT.boolDist pF + GFS.boolBias + 2 * GFSC.boolBias := by ring
  · set cUT := 𝒟[oa >>= fun o => CryptoGames.CKA.branch cka Δcka 0 true
      (redCKAPrivU cka prng (fsFam o) lam Δcka qep none t (A o))]
    set cUF := 𝒟[oa >>= fun o => CryptoGames.CKA.branch cka Δcka 0 false
      (redCKAPrivU cka prng (fsFam o) lam Δcka qep none t (A o))]
    set GU := 𝒟[oa >>= fun o => CryptoGames.CKA.branch cka Δcka 0 false
      (redCKAPrivUUniAll cka prng (fsFam o) lam Δcka qep t (A o))]
    have h14U : cUT = pT :=
      evalDist_bind_congr oa _ _ fun o =>
        (branch_redCKAPrivU_true_dEq_redPRNGPriv_true cka prng (fsFam o) lam Δcka qep
          none t ht rfl (A o)).evalDist_eq
    have hCKAU0 : cUT = cUF := congrArg evalDist (bind_congr fun o => cka_branch_zero_eq cka Δcka _)
    have h13U : 𝒟[oa >>= fun o => CryptoGames.CKA.branch cka Δcka 0 false
        (redCKAPrivUUniAt cka prng (fsFam o) lam Δcka qep none t (A o))] = cUF :=
      evalDist_bind_congr oa _ _ fun o =>
        (branch_redCKAPrivUUniAt_dEq_redCKAPrivU_false cka prng (fsFam o) lam Δcka qep
          hc none t ht rfl (A o)).evalDist_eq
    have hUniEq : GU = 𝒟[oa >>= fun o => CryptoGames.CKA.branch cka Δcka 0 false
        (redCKAPrivUUniAt cka prng (fsFam o) lam Δcka qep none t (A o))] :=
      evalDist_bind_congr oa _ _ fun o =>
        evalDist_redCKAPrivUUniAll_eq_redCKAPrivUUniAt_none_of_smFsGuarded cka prng (fsFam o) lam
          Δcka qep t ht (A o) (hfs o)
    have hpT_GU : pT = GU := h14U.symm.trans (hCKAU0.trans (h13U.symm.trans hUniEq.symm))
    have hGFSC : GFSC.boolBias =
        ∫⁻ o, CryptoGames.FSAEAD.advantage (fsFam o)
          (redFSPrivUniCoin cka prng (fsFam o) lam Δcka qep t (A o)) ∂𝒟[oa] :=
      boolBias_mix_fsCoin_eq_lintegral_hndl oa fsFam
        (fun o => runFSUni cka prng (fsFam o) lam Δcka qep t false (A o))
    have h15U : GU.boolDist GFS ≤ GFSC.boolBias := by
      rw [hGFSC]
      exact (boolDist_bind_le_lintegral_hndl oa _ _).trans (MeasureTheory.lintegral_mono fun o =>
        boolDist_redCKAPrivUUniAll_redFSPrivUni_le cka prng (fsFam o) lam Δcka qep t ht (A o))
    rw [hG0_pF]
    have hp' : pF.boolBias ≤ pT.boolBias + 2 * pT.boolDist pF := by
      rw [Measure.boolDist_comm]
      exact boolBias_le_add_two_mul_boolDist pF pT
    have hg : GU.boolBias ≤ GFS.boolBias + 2 * GU.boolDist GFS :=
      boolBias_le_add_two_mul_boolDist GU GFS
    calc pF.boolBias
        ≤ pT.boolBias + 2 * pT.boolDist pF := hp'
      _ = GU.boolBias + 2 * pT.boolDist pF := by rw [hpT_GU]
      _ ≤ (GFS.boolBias + 2 * GFSC.boolBias) + 2 * pT.boolDist pF := by
          gcongr
          exact hg.trans (add_le_add le_rfl (mul_le_mul_right h15U 2))
      _ = 2 * pT.boolDist pF + GFS.boolBias + 2 * GFSC.boolBias := by ring

/-- Zero-DDH Stage-2 authenticity mixture bound under `SmFsGuarded false`. -/
theorem fig8MixAuth_of_simFig8_le_fig8MixHndlAuthV1_of_smFsGuarded
    {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {α : Type}
    (Z : Crypto) (K : MlKem)
    (hD : ∀ k x, Z.D k (Z.E k x) = x) {ℓ : ℕ} (hℓ : ℓ < 10 ^ 6) (Dh : DHFun (BitVec 256) Pt)
    (hDh : Dh.Commutes) (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (hinj : Function.Injective encT) (hdum : ∀ T, encT T ≠ dummyKey) (lam : Pt)
    (qep q : ℕ) (hq32 : 2 * q + 25002 < 2 ^ 32) (oa : ProbComp α) (ida idb : α → IdentityKey)
    (R : ∀ o, SessionCostedReductions Pt ℓ Z K (ida o) (idb o) Dh encPt encT decT lam)
    (A : α → Adversary (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
    (hqSim : ∀ o, MakesAtMostQueries ((R o).simFig8.eval (fun _ => A o) ()) q)
    (hshSim : ∀ o, CryptoGames.LibsignalSM.Proofs.SessionShort.SendMsgsOk
      (fun m : LibsignalMsgPublicPart × Plain ℓ => atomicShortPubB m.1)
      ((R o).simFig8.eval (fun _ => A o) ()))
    (hgSim : ∀ o, CryptoGames.LibsignalSM.Proofs.SessionShort.GuardedSMShort
      ((R o).simFig8.eval (fun _ => A o) ()))
    (hfsSim : ∀ o, SmFsGuarded false ((R o).simFig8.eval (fun _ => A o) ()))
    (hfig8 : ∀ o, (R o).fig8 =
      (v1SessionReds ℓ Z K (ida o) (idb o) Dh encPt encT decT lam qep q).fig8)
    (hfs : ∀ o, (R o).fs =
      (v1SessionReds ℓ Z K (ida o) (idb o) Dh encPt encT decT lam qep q).fs) :
    let simAdv : α → Fig8Adv Pt ℓ := fun o => (R o).simFig8.eval (fun _ => A o) ()
    2 * ∑ tL ∈ admissibleLastLeakGuesses (2 + 1) ((qep + 1) + 1),
      𝒟[oa >>= fun o =>
        bucketAuthGame
          (lFig8 Dh encPt Z protoSignalCodec ℓ encT (idsOf (ida o) (idb o)) 25000 lam)
          (2 + 1) (qep + 1) tL
          (CryptoGames.SM.Thm1.challSim (2 + 1) (qep + 1) (simAdv o))] {true} ≤
      fig8MixHndlAuthV1 Z K ℓ Dh encPt encT decT lam qep q oa ida idb R A := by
  intro simAdv
  let _ : MeasurableSpace α := ⊤
  let idOf : α → Party → IdentityKey := fun o => idsOf (ida o) (idb o)
  let B0 : ℕ := (q + 1) * (CryptoGames.LibsignalSession.maxForwardJumps + 1)
  let B : α → Fig8Adv Pt ℓ := fun o => CryptoGames.SM.Thm1.challSim (2 + 1) (qep + 1) (simAdv o)
  have hfsB : ∀ o, SmFsGuarded false (B o) := fun o =>
    smFsGuarded_challSim (2 + 1) (qep + 1) (simAdv o) (hfsSim o)
  have hnone_mem : (none : Option ℕ) ∈ admissibleLastLeakGuesses (2 + 1) ((qep + 1) + 1) := by
    unfold admissibleLastLeakGuesses
    simp
  have hSumCollapse :
      ∑ tL ∈ admissibleLastLeakGuesses (2 + 1) ((qep + 1) + 1),
        𝒟[oa >>= fun o =>
          bucketAuthGame
            (lFig8 Dh encPt Z protoSignalCodec ℓ encT (idOf o) 25000 lam)
            (2 + 1) (qep + 1) tL (B o)] {true} =
      𝒟[oa >>= fun o =>
        bucketAuthGame
          (lFig8 Dh encPt Z protoSignalCodec ℓ encT (idOf o) 25000 lam)
          (2 + 1) (qep + 1) none (B o)] {true} := by
    rw [Finset.sum_eq_single_of_mem none hnone_mem]
    intro tL _ hne
    cases tL with
    | none => exact absurd rfl hne
    | some l =>
      rw [evalDist_bind_apply_local_hndl]
      have h0 : ∀ o, 𝒟[bucketAuthGame
          (lFig8 Dh encPt Z protoSignalCodec ℓ encT (idOf o) 25000 lam)
          (2 + 1) (qep + 1) (some l) (B o)] {true} = 0 := fun o =>
        bucketAuthGame_some_eq_zero_of_smFsGuarded _ (2 + 1) (qep + 1) l (B o) (hfsB o)
      simp [h0]
  rw [hSumCollapse]
  unfold fig8MixHndlAuthV1
  dsimp only
  refine mul_le_mul_of_nonneg_left ?_ zero_le
  have hChallField : ∀ o, (R o).fig8.challSim =
      (Computational.Proofs.SessionCostedFig8.Bundles.fig8RedsInst Dh encPt Z protoSignalCodec ℓ
        encT (idOf o) lam (qep + 1) q).challSim := fun o => by rw [hfig8 o]; rfl
  have hFsInst : ∀ o, (R o).fs =
      fsCostedRedsInst Z protoSignalCodec ℓ encT (idOf o) (min (2 * q) (q + 2)) := fun o => by
    rw [hfs o]
    rfl
  have hChallEq : ∀ o,
      (R o).fig8.challSim.eval (fun _ => simAdv o) () = B o := fun o => by
    rw [hChallField o]
    exact Computational.Proofs.SessionCostedFig8.BundlesEval.fig8RedsInst_challSim_eval
      Dh encPt Z protoSignalCodec ℓ hℓ encT (idOf o) lam (qep + 1) q (simAdv o) (hqSim o)
  have hqB : ∀ o, MakesAtMostQueries (B o) q := fun o =>
    CryptoGames.SM.Thm1.challSim_queries (2 + 1) (qep + 1) (simAdv o) q (hqSim o)
  have heqB : ∀ o, CryptoGames.SM.EqualPubChalls (fun m : LibsignalMsgPublicPart × Plain ℓ => m.1) (B o) :=
    fun o => CryptoGames.LibsignalSM.Proofs.RestrictedReds.challSim_equalPub (2 + 1) (qep + 1)
      (fun m : LibsignalMsgPublicPart × Plain ℓ => m.1) (simAdv o)
  have hshB0 : ∀ o, CryptoGames.LibsignalSM.Proofs.SessionShort.SendMsgsOk
      (fun m : LibsignalMsgPublicPart × Plain ℓ => atomicShortPubB m.1) (B o) := fun o =>
    CryptoGames.LibsignalSM.Proofs.SessionShort.challSim_sendOk (2 + 1) (qep + 1)
      (fun m : LibsignalMsgPublicPart × Plain ℓ => atomicShortPubB m.1) (simAdv o) (hshSim o)
  have hshB : ∀ o, CryptoGames.LibsignalSM.Proofs.SessionShort.FSAEADRed.SendMsgsOk
      (fun m : LibsignalMsgPublicPart × Plain ℓ => atomicShortPubB m.1) (B o) := fun o =>
    CryptoGames.LibsignalSM.Proofs.QueryBounds.isQueryBoundP_congr
      (by rintro (_ | ((((_ | _) | _) | _) | _)) <;> rfl) (hshB0 o)
  have hgB : ∀ o, CryptoGames.LibsignalSM.Proofs.SessionShort.GuardedSMShort (B o) := fun o =>
    CryptoGames.LibsignalSM.Proofs.SessionShort.challSim_guardedSMShort (2 + 1) (qep + 1)
      (simAdv o) (hgSim o)
  have hHop1 :
      𝒟[oa >>= fun o =>
          bucketAuthGame
            (lFig8 Dh encPt Z protoSignalCodec ℓ encT (idOf o) 25000 lam)
            (2 + 1) (qep + 1) none (B o)] {true} ≤
        𝒟[oa >>= fun o =>
          CryptoGames.CKA.branch (dhScheme Dh) 1 0 true
            (redCKAAuthBucket (dhScheme Dh) (rootPRNG Z.F encPt)
              (lFS Z protoSignalCodec ℓ encT (idOf o) 25000) lam 1 (qep + 1) none (B o))] {true} := by
    have hle1 :
        𝒟[oa >>= fun o =>
            bucketAuthGame
              (lFig8 Dh encPt Z protoSignalCodec ℓ encT (idOf o) 25000 lam)
              (2 + 1) (qep + 1) none (B o)] {true} ≤
          𝒟[oa >>= fun o =>
            CryptoGames.CKA.branch (dhScheme Dh) 1 0 false
              (redCKAAuthBucket (dhScheme Dh) (rootPRNG Z.F encPt)
                (lFS Z protoSignalCodec ℓ encT (idOf o) 25000) lam 1 (qep + 1) none (B o))] {true} :=
      CryptoGames.SM.Construction.AuthL11.evalDist_bind_mono oa _ _ fun o _ =>
        lemma9_bucket_at (dhScheme Dh) (rootPRNG Z.F encPt)
          (lFS Z protoSignalCodec ℓ encT (idOf o) 25000) lam 1 (qep + 1)
          (dhScheme_correct Dh hDh) none (B o)
    have hckaz :
        (oa >>= fun o => CryptoGames.CKA.branch (dhScheme Dh) 1 0 false
            (redCKAAuthBucket (dhScheme Dh) (rootPRNG Z.F encPt)
              (lFS Z protoSignalCodec ℓ encT (idOf o) 25000) lam 1 (qep + 1) none (B o))) =
        (oa >>= fun o => CryptoGames.CKA.branch (dhScheme Dh) 1 0 true
            (redCKAAuthBucket (dhScheme Dh) (rootPRNG Z.F encPt)
              (lFS Z protoSignalCodec ℓ encT (idOf o) 25000) lam 1 (qep + 1) none (B o))) :=
      bind_congr fun o => (cka_branch_zero_eq (dhScheme Dh) 1 _).symm
    rwa [hckaz] at hle1
  have hHop2 := cka_branch_true_redCKAAuthBucket_mix_le_sum_two_mul_prng_add_par
    (dhScheme Dh) (rootPRNG Z.F encPt) lam 1 (qep + 1) (dhScheme_correct Dh hDh) oa
    (fun o => lFS Z protoSignalCodec ℓ encT (idOf o) 25000) none hnone_mem B
  have hPRNGSum :
      (∑ t ∈ Finset.Ico (healEpoch none) ((qep + 1) + 2),
        2 * (𝒟[oa >>= fun o => PRFPRNG.branch (rootPRNG Z.F encPt) true
              (redPRNGAuthBucketHybrid (dhScheme Dh) (rootPRNG Z.F encPt)
                (lFS Z protoSignalCodec ℓ encT (idOf o) 25000) lam 1 (qep + 1) none t (B o))].boolDist
          𝒟[oa >>= fun o => PRFPRNG.branch (rootPRNG Z.F encPt) false
              (redPRNGAuthBucketHybrid (dhScheme Dh) (rootPRNG Z.F encPt)
                (lFS Z protoSignalCodec ℓ encT (idOf o) 25000) lam 1 (qep + 1) none t (B o))])) ≤
      ∑ t ∈ Finset.Ico (healEpoch none) ((qep + 1) + 2),
        2 * PRFPRNG.advantage (rootPRNG Z.F encPt)
          (prefixAdvAvg oa fun o =>
            ((R o).fig8.redPRNGAuth none t).eval
              (fun _ => (R o).fig8.challSim.eval (fun _ => simAdv o) ()) ()) := by
    refine Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left ?_ zero_le
    rw [prng_boolDist_mix_eq_advantage]
    simp only [hChallEq]
    refine le_of_eq ?_
    symm
    change PRFPRNG.advantage (rootPRNG Z.F encPt) (advAvg oa _) =
      PRFPRNG.advantage (rootPRNG Z.F encPt) (advAvg oa _)
    have hPRNGCoin : ∀ o,
        Computational.Proofs.ReductionDsl.PureAuxMacroLift.CoinSimEquiv _
          (((R o).fig8.redPRNGAuth none t).eval (fun _ => B o) ())
          ((redPRNGAuthBucketHybridProg
              (q + 1) B0 1 (qep + 1) CryptoGames.LibsignalSession.maxForwardJumps none t :
            ReductionDsl.CostedReduction
              (Computational.Proofs.SessionCostedFig8.Bundles.fig8CkaOpsShallow ℓ Pt Z Dh encPt encT
                (idOf o) lam B0)
              (PRFPRNG.prngIface (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
                (BitVec 256) (BitVec 256) (BitVec 256)
                (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
                (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
                ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256)))
              _ _ .unit .unit .bool .bool).eval (fun _ => B o) ()) := fun o => by
      rw [hfig8 o]
      exact Computational.Proofs.SessionCostedFig8.BundlesEval.compilePrngAtomic_coinSimEquiv
        ℓ Pt Z Dh encPt encT (idOf o) lam hℓ B0 _ (B o)
    rw [Computational.Proofs.SessionCostedFig8.QuerySubsumes.prngAdvantage_advAvg_congr
      (rootPRNG Z.F encPt) oa hPRNGCoin]
    rw [PRFPRNG.advantage_eq_boolDist, PRFPRNG.advantage_eq_boolDist,
      prngBranch_avg, prngBranch_avg, prngBranch_avg, prngBranch_avg]
    have hBr : ∀ b,
        (oa >>= fun o => PRFPRNG.branch (rootPRNG Z.F encPt) b
          ((redPRNGAuthBucketHybridProg
              (q + 1) B0 1 (qep + 1) CryptoGames.LibsignalSession.maxForwardJumps none t :
            ReductionDsl.CostedReduction
              (Computational.Proofs.SessionCostedFig8.Bundles.fig8CkaOpsShallow ℓ Pt Z Dh encPt encT
                (idOf o) lam B0)
              (PRFPRNG.prngIface (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
                (BitVec 256) (BitVec 256) (BitVec 256)
                (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
                (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
                ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256)))
              _ _ .unit .unit .bool .bool).eval (fun _ => B o) ())) =
        (oa >>= fun o => PRFPRNG.branch (rootPRNG Z.F encPt) b
          (redPRNGAuthBucketHybrid (dhScheme Dh) (rootPRNG Z.F encPt)
            (lFS Z protoSignalCodec ℓ encT (idOf o) CryptoGames.LibsignalSession.maxForwardJumps)
            lam 1 (qep + 1) none t (B o))) :=
      fun b => bind_congr fun o => by
        rw [Computational.Proofs.SessionCostedFig8.BucketPRNGSwap.redPRNGAuthBucketHybridProg_branch_eval_atomic
          Dh encPt Z ℓ encT (idOf o) lam (qep + 1) q none t (B o) (hqB o) b,
          Computational.Proofs.SessionCostedFig8.BucketPRNGSwap.redPRNGAuthBucketHybrid_atomic_eq
            Dh (rootPRNG Z.F encPt) Z ℓ encT (idOf o) lam B0 q 1 (qep + 1) none t
            (Nat.le_refl _) (B o) q (hqB o) (Nat.le_refl q) (hshB0 o)]
    rw [hBr true, hBr false]
    rfl
  have hFSAuth :=
    Computational.Proofs.SessionCostedDFStage2Auth.localAuthBucketMix_par_le_sum_fsAeadAuthMixtureCompBound
      Z hD hℓ Dh hDh encPt encT hinj hdum oa idOf lam (qep + 1) q hq32
      (fun o => (R o).fs) hFsInst none B hqB heqB hshB hgB
      (fun stage la j t o =>
        ((R o).fig8.redFSAuth stage la j none t).eval
          (fun _ => (R o).fig8.challSim.eval (fun _ => simAdv o) ()) ())
      (fun j t _ _ _ stage la o => by rw [hChallEq o, hfig8 o]; rfl)
  have hReassoc : ∀ s a b c d : ℝ≥0∞, s + a + b + c + d = s + (a + b + c + d) :=
    fun _ _ _ _ _ => by ac_rfl
  rw [hReassoc] at hHop2
  refine hHop1.trans (hHop2.trans ?_)
  refine (add_le_add hPRNGSum hFSAuth).trans_eq ?_
  rw [← add_assoc, ← Finset.sum_add_distrib]

/-- Zero-DDH Stage-2 privacy mixture bound under `SmFsGuarded false`. -/
theorem fig8MixPriv_of_simFig8_le_fig8MixHndlPrivV1_of_smFsGuarded
    {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {α : Type}
    (Z : Crypto) (K : MlKem)
    (hD : ∀ k x, Z.D k (Z.E k x) = x) {ℓ : ℕ} (hℓ : ℓ < 10 ^ 6) (Dh : DHFun (BitVec 256) Pt)
    (hDh : Dh.Commutes) (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (hinj : Function.Injective encT) (hdum : ∀ T, encT T ≠ dummyKey) (lam : Pt)
    (qep q : ℕ) (hq32 : 2 * q + 25002 < 2 ^ 32) (oa : ProbComp α) (ida idb : α → IdentityKey)
    (R : ∀ o, SessionCostedReductions Pt ℓ Z K (ida o) (idb o) Dh encPt encT decT lam)
    (A : α → Adversary (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
    (hqSim : ∀ o, MakesAtMostQueries ((R o).simFig8.eval (fun _ => A o) ()) q)
    (hshSim : ∀ o, CryptoGames.LibsignalSM.Proofs.SessionShort.SendMsgsOk
      (fun m : LibsignalMsgPublicPart × Plain ℓ => atomicShortPubB m.1)
      ((R o).simFig8.eval (fun _ => A o) ()))
    (hgSim : ∀ o, CryptoGames.LibsignalSM.Proofs.SessionShort.GuardedSMShort
      ((R o).simFig8.eval (fun _ => A o) ()))
    (hfsSim : ∀ o, SmFsGuarded false ((R o).simFig8.eval (fun _ => A o) ()))
    (hfig8 : ∀ o, (R o).fig8 =
      (v1SessionReds ℓ Z K (ida o) (idb o) Dh encPt encT decT lam qep q).fig8)
    (hfs : ∀ o, (R o).fs =
      (v1SessionReds ℓ Z K (ida o) (idb o) Dh encPt encT decT lam qep q).fs)
    (heqSim : ∀ o ∈ support oa,
      CryptoGames.SM.EqualPubChalls (fun m : LibsignalMsgPublicPart × Plain ℓ => m.1)
        ((R o).simFig8.eval (fun _ => A o) ())) :
    𝒟[oa >>= fun o => CryptoGames.SM.game (lFig8 Dh encPt Z protoSignalCodec ℓ encT
        (idsOf (ida o) (idb o)) 25000 lam) (2 + 1) (qep + 1) Config.h2
        ((R o).simFig8.eval (fun _ => A o) ())].boolBias ≤
      fig8MixHndlPrivV1 Z K ℓ Dh encPt encT decT lam qep q oa ida idb R A := by
  let _ : MeasurableSpace α := ⊤
  let idOf : α → Party → IdentityKey := fun o => idsOf (ida o) (idb o)
  let simAdv : α → Fig8Adv Pt ℓ := fun o => (R o).simFig8.eval (fun _ => A o) ()
  let Rfig8 : ∀ o, CryptoVerification.LibsignalSession.Fig8CostedReds Dh encPt Z protoSignalCodec ℓ encT (idOf o) lam :=
    fun o => Computational.Proofs.SessionCostedFig8.Bundles.fig8RedsInst Dh encPt Z
      protoSignalCodec ℓ encT (idOf o) lam (qep + 1) q
  have hPrivBField : ∀ o, (R o).fig8.privRedB = (Rfig8 o).privRedB := fun o => by rw [hfig8 o]; rfl
  have hPRNGPrivField : ∀ o, (R o).fig8.redPRNGPriv = (Rfig8 o).redPRNGPriv := fun o => by rw [hfig8 o]; rfl
  have hFSPrivField : ∀ o, (R o).fig8.redFSPriv = (Rfig8 o).redFSPriv := fun o => by rw [hfig8 o]; rfl
  have hFSPrivCoinField : ∀ o, (R o).fig8.redFSPrivCoin = (Rfig8 o).redFSPrivCoin := fun o => by rw [hfig8 o]; rfl
  have hFsInst : ∀ o, (R o).fs =
      fsCostedRedsInst Z protoSignalCodec ℓ encT (idOf o) (min (2 * q) (q + 2)) :=
    fun o => by rw [hfs o]; rfl
  let privAdv : ℕ → α → Fig8Adv Pt ℓ := fun i o =>
    CryptoGames.SM.ThmB.privRedB (2 + 1) (qep + 1) i (lBlank ℓ) (simAdv o)
  have hPrivEq : ∀ i o,
      ((R o).fig8.privRedB i).eval (fun _ => simAdv o) () = privAdv i o := fun i o => by
    rw [hPrivBField o]
    exact Computational.Proofs.SessionCostedFig8.BundlesEval.fig8RedsInst_privRedB_eval
      Dh encPt Z protoSignalCodec ℓ hℓ encT (idOf o) lam (qep + 1) q i (simAdv o) (hqSim o)
  have hqPriv : ∀ i o, MakesAtMostQueries (privAdv i o) q := fun i o =>
    CryptoGames.LibsignalSM.Proofs.PrivRedQueries.privRedB_queries
      (2 + 1) (qep + 1) i (lBlank ℓ) (simAdv o) q (hqSim o)
  have hshPriv : ∀ i o, CryptoGames.LibsignalSM.Proofs.SessionShort.SendMsgsOk
      (fun m : LibsignalMsgPublicPart × Plain ℓ => atomicShortPubB m.1) (privAdv i o) := fun i o =>
    CryptoGames.LibsignalSM.Proofs.SessionShort.privRedB_sendOk (2 + 1) (qep + 1) i
      (fun m : LibsignalMsgPublicPart × Plain ℓ => atomicShortPubB m.1)
      (lBlank ℓ) (fun _ => rfl) (simAdv o) (hshSim o)
  have hfsPriv : ∀ i o, SmFsGuarded false (privAdv i o) := fun i o =>
    smFsGuarded_privRedB (2 + 1) (qep + 1) i (lBlank ℓ) (simAdv o) (hfsSim o)
  have hqR32 : min (2 * q) (q + 2) + 25002 < 2 ^ 32 := by omega
  have h18 := CryptoGames.SM.lemma18_h2_blank_mix_stage2
    (fun o => lFig8 Dh encPt Z protoSignalCodec ℓ encT (idOf o) 25000 lam)
    (2 + 1) (qep + 1) (by omega) oa (fun m : LibsignalMsgPublicPart × Plain ℓ => m.1) (lBlank ℓ)
    (fun _ _ h => congrArg (·, default) h) simAdv heqSim
  refine h18.trans ?_
  unfold fig8MixHndlPrivV1
  dsimp only
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi => ?_) zero_le
  have h12 := theorem12_stage2_mix_fsGuarded
    (dhScheme Dh) (rootPRNG Z.F encPt) lam 1 (qep + 1) (dhScheme_correct Dh hDh) oa
    (fun o => lFS Z protoSignalCodec ℓ encT (idOf o) 25000) i (privAdv i) (hfsPriv i)
  refine h12.trans ?_
  refine add_le_add (add_le_add ?_ ?_) ?_
  · rw [prng_boolDist_mix_eq_advantage]
    refine le_of_eq (congrArg (2 * ·) ?_)
    symm
    have hPrivEq' : ∀ o, ((R o).fig8.privRedB i).eval
        (fun _ => (R o).simFig8.eval (fun _ => A o) ()) () = privAdv i o := hPrivEq i
    simp only [hPrivEq', hPRNGPrivField]
    change PRFPRNG.advantage (rootPRNG Z.F encPt) (advAvg oa _) =
      PRFPRNG.advantage (rootPRNG Z.F encPt) (advAvg oa _)
    exact _root_.CryptoVerification.LibsignalSession.fig8RedsInst_redPRNGPriv_advAvg_advantage
      Dh encPt Z protoSignalCodec rfl ℓ hℓ encT oa idOf lam (qep + 1) q none i
      (privAdv i) (hqPriv i) (hshPriv i)
  · refine fsMixBias_le_fsAeadMixtureBound_of_fsOk Z hD hℓ encT hinj hdum oa
      idOf (min (2 * q) (q + 2)) q hqR32 (fun o => (R o).fs) hFsInst _ _ ?_ ?_
    · refine EvalDistEq.rfl.bind fun o => ?_
      rw [hPrivEq i o, hFSPrivField o]
      exact Computational.Proofs.SessionCostedDFStage2Priv.fig8RedsInst_redFSPriv_semantic_game_evalDistEq
        Dh encPt Z protoSignalCodec rfl ℓ hℓ encT (idOf o) lam (qep + 1) q i
        (privAdv i o) (hqPriv i o) (hshPriv i o)
    · intro o
      rw [hFSPrivField o, hPrivBField o]
      exact (Computational.Proofs.SessionCostedFig8.RedFSUniSafePost.fig8RedsInst_priv_fsOk_min_and_encAtomicShort
        Dh encPt Z protoSignalCodec rfl ℓ hℓ encT (idOf o) lam (qep + 1) q i
        (simAdv o) (hqSim o) (hshSim o) (hgSim o)).1
  · refine mul_le_mul_of_nonneg_left
      (fsMixBias_le_fsAeadMixtureBound_of_fsOk Z hD hℓ encT hinj hdum oa
        idOf (min (2 * q) (q + 2)) q hqR32 (fun o => (R o).fs) hFsInst _ _ ?_ ?_) zero_le
    · refine EvalDistEq.rfl.bind fun o => ?_
      rw [hPrivEq i o, hFSPrivCoinField o]
      exact Computational.Proofs.SessionCostedDFStage2Priv.fig8RedsInst_redFSPrivCoin_semantic_game_evalDistEq
        Dh encPt Z protoSignalCodec rfl ℓ hℓ encT (idOf o) lam (qep + 1) q i
        (privAdv i o) (hqPriv i o) (hshPriv i o)
    · intro o
      rw [hFSPrivCoinField o, hPrivBField o]
      exact (Computational.Proofs.SessionCostedFig8.RedFSUniSafePost.fig8RedsInst_priv_fsOk_min_and_encAtomicShort
        Dh encPt Z protoSignalCodec rfl ℓ hℓ encT (idOf o) lam (qep + 1) q i
        (simAdv o) (hqSim o) (hshSim o) (hgSim o)).2

end Fig8NoCorr

/-! ## 5. Complete zero-DDH tracker-halted single-session bound & scalar specialization -/

section MainZeroDdhSession

private theorem evalDist_bind_apply_le_sum_hndl {α κ : Type} (oa : ProbComp α)
    (f : α → ProbComp Bool) (u : Finset κ) (g : κ → α → ProbComp Bool)
    (H : ∀ a, 𝒟[f a] {true} ≤ ∑ k ∈ u, 𝒟[g k a] {true}) :
    𝒟[oa >>= f] {true} ≤ ∑ k ∈ u, 𝒟[oa >>= g k] {true} :=
  Computational.Proofs.E2E.Fig8Stage2MixHelpers.evalDist_bind_apply_le_sum oa f u g H

private theorem prngAdvantage_prefixAdvAvg_congr_of_support
    {KR Sig I K α : Type} [SampleableType KR] [SampleableType I] [SampleableType K] [DecidableEq I]
    (prng : PRFPRNG KR Sig I K) (oa : ProbComp α)
    (D₁ D₂ : α → PRFPRNG.Adversary Sig I K) (hD : ∀ o ∈ support oa, D₁ o = D₂ o) :
    prng.advantage (prefixAdvAvg oa D₁) = prng.advantage (prefixAdvAvg oa D₂) := by
  have hb : ∀ b, 𝒟[oa >>= fun o => PRFPRNG.branch prng b (D₁ o)] =
      𝒟[oa >>= fun o => PRFPRNG.branch prng b (D₂ o)] := fun b =>
    evalDist_bind_congr_of_support oa _ _ fun o ho => by rw [hD o ho]
  rw [PRFPRNG.advantage_eq_boolDist, PRFPRNG.advantage_eq_boolDist]
  change (𝒟[PRFPRNG.branch prng true (advAvg oa D₁)].boolDist
      𝒟[PRFPRNG.branch prng false (advAvg oa D₁)]) =
    (𝒟[PRFPRNG.branch prng true (advAvg oa D₂)].boolDist
      𝒟[PRFPRNG.branch prng false (advAvg oa D₂)])
  rw [prngBranch_avg, prngBranch_avg, prngBranch_avg, prngBranch_avg, hb true, hb false]

private theorem uniformStartHndlMixtureBound_congr_of_support
    {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {α : Type}
    (Z : Crypto) (K : MlKem) (ℓ : ℕ) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep q : ℕ) (δ : ℝ≥0∞) (oa : ProbComp α) (ida idb : α → IdentityKey)
    (R : ∀ o, SessionCostedReductions Pt ℓ Z K (ida o) (idb o) Dh encPt encT decT lam)
    (A₁ A₂ : α → Adversary (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
    (hA : ∀ o ∈ support oa, A₁ o = A₂ o) :
    uniformStartHndlMixtureBound Z K ℓ Dh encPt encT decT lam qep q δ oa ida idb R A₁ =
      uniformStartHndlMixtureBound Z K ℓ Dh encPt encT decT lam qep q δ oa ida idb R A₂ := by
  have hRef : ∀ o ∈ support oa,
      CryptoVerification.E2E.RefuseB0.refuseCorrB0 (A₁ o) =
        CryptoVerification.E2E.RefuseB0.refuseCorrB0 (A₂ o) := fun o ho => by rw [hA o ho]
  have hFsAuth : ∀ {F₁ F₂ : Bool → Bool → α → CryptoVerification.LibsignalSession.FsAdv Pt ℓ},
      (∀ stage la, ∀ o ∈ support oa, F₁ stage la o = F₂ stage la o) →
      fsAeadAuthMixtureCompBound Z protoSignalCodec ℓ oa (min (2 * q) (q + 2)) (fun o => (R o).fs) F₁ =
      fsAeadAuthMixtureCompBound Z protoSignalCodec ℓ oa (min (2 * q) (q + 2)) (fun o => (R o).fs) F₂ := by
    intro F₁ F₂ hF
    unfold fsAeadAuthMixtureCompBound
    refine congrArg (2 * ·) (Finset.sum_congr rfl fun j _ => ?_)
    dsimp only
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
    · exact CryptoVerification.E2E.Signed.prgAdvantage_prgAvg_congr_of_support' _ oa _ _
        fun o ho => by rw [hF false _ o ho]
    · exact congrArg (2 * ·)
        (CryptoVerification.E2E.Signed.prfAdvantage_prfAvg_congr_of_support' _ oa _ _
          fun o ho => by rw [hF false _ o ho])
    · exact CryptoVerification.E2E.wireOtccaAdvantage_prefixWireAvg_congr_of_support _ oa _ _
        fun o ho => by rw [hF true _ o ho]
  have hFsMix : ∀ {F₁ F₂ : α → CryptoVerification.LibsignalSession.FsAdv Pt ℓ},
      (∀ o ∈ support oa, F₁ o = F₂ o) →
      fsAeadMixtureBound Z protoSignalCodec ℓ oa (min (2 * q) (q + 2)) q (fun o => (R o).fs) F₁ =
      fsAeadMixtureBound Z protoSignalCodec ℓ oa (min (2 * q) (q + 2)) q (fun o => (R o).fs) F₂ := by
    intro F₁ F₂ hF
    unfold fsAeadMixtureBound CryptoVerification.E2E.fsChainPrgMixtureTerm
      CryptoVerification.E2E.fsSaltWireMixtureTerm
    refine congrArg₂ (· + ·) (congrArg (2 * ·) (Finset.sum_congr rfl fun j _ => ?_)) rfl
    dsimp only
    refine congrArg₂ (· + ·) ?_ (congrArg₂ (· + ·) ?_ ?_)
    · exact CryptoVerification.E2E.Signed.prgAdvantage_prgAvg_congr_of_support' _ oa _ _
        fun o ho => by rw [hF o ho]
    · exact congrArg (2 * ·)
        (CryptoVerification.E2E.Signed.prfAdvantage_prfAvg_congr_of_support' _ oa _ _
          fun o ho => by rw [hF o ho])
    · exact CryptoVerification.E2E.wireOtccaAdvantage_prefixWireAvg_congr_of_support _ oa _ _
        fun o ho => by rw [hF o ho]
  unfold uniformStartHndlMixtureBound fig8MixHndlAuthV1 fig8MixHndlPrivV1
  dsimp only
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) rfl) ?_) ?_
  · refine congrArg (2 * ·) (congrArg (2 * ·) (congrArg (· + _) (Finset.sum_congr rfl fun t _ => ?_)))
    refine congrArg₂ (· + ·) ?_ ?_
    · exact congrArg (2 * ·) (prngAdvantage_prefixAdvAvg_congr_of_support _ oa _ _
        fun o ho => by rw [hRef o ho])
    · exact Finset.sum_congr rfl fun j _ => hFsAuth fun _ _ o ho => by rw [hRef o ho]
  · refine congrArg (2 * ·) (Finset.sum_congr rfl fun i _ => ?_)
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
    · exact congrArg (2 * ·) (prngAdvantage_prefixAdvAvg_congr_of_support _ oa _ _
        fun o ho => by rw [hRef o ho])
    · exact hFsMix fun o ho => by rw [hRef o ho]
    · exact congrArg (2 * ·) (hFsMix fun o ho => by rw [hRef o ho])
  · exact congrArg (2 * ·) (congrArg (· + _)
      (CryptoVerification.E2E.Signed.prgAdvantage_prgAvg_congr_of_support' _ oa _ _
        fun o ho => by rw [hRef o ho]))
  · exact congrArg (2 * ·) (CryptoVerification.E2E.Signed.prgAdvantage_prgAvg_congr_of_support' _ oa _ _
      fun o ho => by rw [hRef o ho])

/-- **Zero-DDH Forward-Secrecy tracker-halted single-session security theorem**:
for any mixture `oa` of session adversaries `A o` with `MakesAtMostQueries (A o) q` and
`SmFsGuarded false (A o)` (permitting real `corr-P` state compromises with full Forward Secrecy!),
the `gameRTrackHalted` bias is bounded by `sessionHndlAdvantageBound` at `min qep (q + 4)` —
using ONLY `rootPRNG`, `lChainPRG`, `lSaltPRF32`, `lWire`, `rootKdfAsPrg`, `extractPRF`,
`expandPRG` and statistical terms (ZERO `CKA.advantage` / DDH and ZERO `DeliverForge` /
hidden-salt terms). -/
theorem boolBias_gameRTrackHalted_hndl_le
    {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {α : Type}
    (ℓ : ℕ) (C : Crypto) (K : MlKem)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt)
    (hK : Encaps1Total K) (hD : ∀ k x, C.D k (C.E k x) = x)
    (hℓ : ℓ < 10 ^ 6) (hDh : Dh.Commutes) (hX : X25519RealizesDh C Dh encPt encT)
    (hdec : ∀ T, decT (encT T) = some T) (hdum : ∀ T, encT T ≠ dummyKey)
    (hz : ∀ x, Dh.dh x 0 = 0) (hker : DhKerUniform Dh)
    (qep q : ℕ) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (δ : ℝ≥0∞)
    (hδ : ∀ Q : Pt, 𝒟[($ᵗ BitVec 256 : ProbComp (BitVec 256))] {x | Dh.dh x Dh.base = Q} ≤ δ)
    (oa : ProbComp α) (ida idb : α → IdentityKey) (s : α → BitVec 256)
    (A : α → Adversary (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
    (hA : ∀ o ∈ support oa, MakesAtMostQueries (A o) q)
    (hfs : ∀ o ∈ support oa, SmFsGuarded false (A o)) :
    𝒟[oa >>= fun o =>
        Prod.fst <$>
          gameRTrackHalted sampledSessionPqrOf C.F K
            (sessionSchemeFixedSpk
              (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) (ida o) (idb o))
              ℓ (s o))
            3 qep (configRefuseEarlyBobCorr decT encT) (A o)].boolBias ≤
      sessionHndlAdvantageBound ℓ (v1SessionRedsHaltedRaw (Pt := Pt) ℓ)
        C K Dh encPt encT decT (min qep (q + 4)) q δ oa ida idb s A := by
  let spqr := spqrV1SessionUniformCoins C.F K
  let adm := ratchetKeyAdmissible protoSignalCodec decT encT
  have hinj : Function.Injective encT := fun x y h =>
    Option.some.inj (by rw [← hdec x, ← hdec y, h])
  have hℓ31 : ℓ < 2 ^ 31 := by omega
  have h_clamp :=
    evalDist_mixGameRTrackHalted_min_eq sampledSessionPqrOf C.F K
      (fun o => paramsIdsWithSpqr C spqr (ida o) (idb o)) (fun _ => rfl)
      ℓ 3 qep q s (configRefuseEarlyBobCorr decT encT) oa A hA
  rw [h_clamp]
  set qep_c := min qep (q + 4)
  obtain ⟨A', hsup, hq', hfs'⟩ :
      ∃ A' : α → Adversary (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes,
        (∀ o ∈ support oa, A' o = A o) ∧ (∀ o, MakesAtMostQueries (A' o) q) ∧
        (∀ o, SmFsGuarded false (A' o)) := by
    classical
    refine ⟨fun o => if o ∈ support oa then A o
        else (pure false : OracleComp
          (unifSpec + CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes) Bool),
      fun o ho => by simp [ho], fun o => ?_, fun o => ?_⟩
    · dsimp only; split_ifs with ho
      · exact hA o ho
      · exact trivial
    · dsimp only; split_ifs with ho
      · exact hfs o ho
      · trivial
  let A'' : α → Adversary (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes := fun o =>
    CryptoVerification.E2E.RefuseB0.refuseCorrB0 (A' o)
  have hA''Eq : ∀ o, (A' o).refuseCorrB0 = A'' o := fun o => (refuseCorrB0_eq (A' o)).symm
  have hq'' : ∀ o, MakesAtMostQueries (A'' o) q := fun o => by
    rw [← hA''Eq o]
    exact CryptoVerification.E2E.RefuseCorrB0.refuseCorrB0_queries (A' o) q (hq' o)
  have hfs'' : ∀ o, SmFsGuarded false (A'' o) := fun o => by
    rw [← hA''Eq o]
    exact smFsGuarded_refuseCorrB0 (A' o) (hfs' o)
  have hSpk := boolBias_mixSpkTrackHaltedWithSpqr_le_of_support
    C K hℓ31 Dh hDh encPt encT decT hX hdec hz qep_c q oa ida idb s A
    (fun o x P₁ P₂ => hker (s o) x P₁ P₂) hA
  set R := fun o => v1SessionRedsHaltedRaw (Pt := Pt) ℓ C K (ida o) (idb o) Dh encPt encT decT 0 qep_c q
  have hspkAg := fun o => spkCostedEvalAgreesGen_v1SessionRedsHaltedRaw (Pt := Pt)
    ℓ C K (ida o) (idb o) Dh encPt encT decT 0 qep_c q
  have hUE := fun o => uniformEpoch0CostedEvalAgreesGen_v1SessionRedsHaltedRaw (Pt := Pt)
    ℓ C K (ida o) (idb o) Dh encPt encT decT 0 qep_c q
  have hSim := fun o => simFig8CostedEvalAgreesGen_v1SessionRedsHaltedRaw (Pt := Pt)
    ℓ C K (ida o) (idb o) Dh encPt encT decT 0 qep_c q
  have hfig8 : ∀ o, (R o).fig8 =
      (v1SessionReds ℓ C K (ida o) (idb o) Dh encPt encT decT 0 qep_c q).fig8 := fun o =>
    (CryptoVerification.E2E.v1SessionRedsHaltedRaw_fig8 ℓ C K (ida o) (idb o) Dh encPt encT decT 0 qep_c q).trans
      (v1SessionReds_fig8 ℓ C K (ida o) (idb o) Dh encPt encT decT 0 qep_c q).symm
  have hfsR : ∀ o, (R o).fs =
      (v1SessionReds ℓ C K (ida o) (idb o) Dh encPt encT decT 0 qep_c q).fs := fun o =>
    (CryptoVerification.E2E.v1SessionRedsHaltedRaw_fs ℓ C K (ida o) (idb o) Dh encPt encT decT 0 qep_c q).trans
      (v1SessionReds_fs ℓ C K (ida o) (idb o) Dh encPt encT decT 0 qep_c q).symm
  have hU_congr :
      𝒟[oa >>= fun o => Prod.fst <$> gameRTrackHalted pqrOfSessionU C.F K
          (sessionSchemeU (paramsIdsWithSpqr C spqr (ida o) (idb o)) ℓ) 3 qep_c
          (configRefuseEarlyBobCorr decT encT) (A o)] =
      𝒟[oa >>= fun o => Prod.fst <$> gameRTrackHalted pqrOfSessionU C.F K
          (sessionSchemeU (paramsIdsWithSpqr C spqr (ida o) (idb o)) ℓ) 3 qep_c
          (configRefuseEarlyBobCorr decT encT) (A' o)] :=
    evalDist_bind_congr_of_support oa _ _ fun o ho => by rw [hsup o ho]
  have hU_step := boolBias_mixUTrackHaltedWithSpqr_le C K spqr encPt (0 : Pt) encT decT qep_c
    oa ida idb A'
  simp_rw [hA''Eq] at hU_step
  have hR_step := boolBias_mixRTrackHalted_le_v1 C K hK hℓ Dh hDh encPt encT decT
    hX hdec hD hinj hdum hz (0 : Pt) qep_c q hq32 δ hδ oa ida idb A'' hq''
  have hEps0_step := evalDist_mixEps0TrackHalted_le_v1 C K hℓ Dh encPt encT decT
    hX hdec hinj hdum (0 : Pt) qep_c q oa ida idb A'' hq''
  have hHid_zero :
      𝒟[oa >>= fun o => hiddenSaltGameTrackHalted (paramsV1 C K (ida o) (idb o)) K ℓ Dh
          encPt encT decT (idsOf (ida o) (idb o)) 0 qep_c (A'' o)] {true} = 0 := by
    let _ : MeasurableSpace α := ⊤
    rw [evalDist_bind_apply_local_hndl]
    have h0 : ∀ o, 𝒟[hiddenSaltGameTrackHalted (paramsV1 C K (ida o) (idb o)) K ℓ Dh
        encPt encT decT (idsOf (ida o) (idb o)) 0 qep_c (A'' o)] {true} = 0 := fun o =>
      hiddenSaltGameTrackHalted_eq_zero_of_smFsGuarded _ K ℓ Dh encPt encT decT _ 0 qep_c (A'' o) (hfs'' o)
    simp [h0]
  have hS := fun o => hSim o hℓ (A'' o) (hq'' o)
  have hfsSim : ∀ o, SmFsGuarded false ((R o).simFig8.eval (fun _ => A'' o) ()) := fun o =>
    smFsGuarded_simFig8RedProgHalted_eval hℓ C K (ida o) (idb o) Dh encPt encT decT 0 qep_c q
      (A'' o) (hq'' o) (hfs'' o)
  have hFig8_auth := fig8MixAuth_of_simFig8_le_fig8MixHndlAuthV1_of_smFsGuarded
    C K hD hℓ Dh hDh encPt encT decT hinj hdum 0 qep_c q (by omega) oa ida idb R A''
    (fun o => (hS o).1) (fun o => (hS o).2.2.1) (fun o => (hS o).2.2.2.1) hfsSim hfig8 hfsR
  have hFig8_priv := fig8MixPriv_of_simFig8_le_fig8MixHndlPrivV1_of_smFsGuarded
    C K hD hℓ Dh hDh encPt encT decT hinj hdum 0 qep_c q (by omega) oa ida idb R A''
    (fun o => (hS o).1) (fun o => (hS o).2.2.1) (fun o => (hS o).2.2.2.1) hfsSim hfig8 hfsR
    (fun o _ => (hS o).2.1)
  have hFig8_bias :
      𝒟[oa >>= fun o => CryptoGames.SM.game (lFig8 Dh encPt C protoSignalCodec ℓ encT
          (idsOf (ida o) (idb o)) 25000 0) 3 (qep_c + 1) Config.h1
          (libsignalToModularSchemeSimHalted (paramsV1 C K (ida o) (idb o)) K ℓ Dh encPt encT decT
            (idsOf (ida o) (idb o)) 0 qep_c (A'' o))].boolBias ≤
        fig8MixHndlAuthV1 C K ℓ Dh encPt encT decT 0 qep_c q oa ida idb R A'' +
        fig8MixHndlPrivV1 C K ℓ Dh encPt encT decT 0 qep_c q oa ida idb R A'' := by
    have hGame :
        (oa >>= fun o => CryptoGames.SM.game (lFig8 Dh encPt C protoSignalCodec ℓ encT
          (idsOf (ida o) (idb o)) 25000 0) 3 (qep_c + 1) Config.h1
          (libsignalToModularSchemeSimHalted (paramsV1 C K (ida o) (idb o)) K ℓ Dh encPt encT decT
            (idsOf (ida o) (idb o)) 0 qep_c (A'' o))) =
        (oa >>= fun o => CryptoGames.SM.game (lFig8 Dh encPt C protoSignalCodec ℓ encT
          (idsOf (ida o) (idb o)) 25000 0) 3 (qep_c + 1) Config.h1
          ((R o).simFig8.eval (fun _ => A'' o) ())) :=
      bind_congr fun o => (hS o).2.2.2.2.1.symm
    rw [hGame]
    have h17 := lemma17_bucket_mix
      (fun o => lFig8 Dh encPt C protoSignalCodec ℓ encT (idsOf (ida o) (idb o)) 25000 0)
      (2 + 1) (qep_c + 1) (by omega) oa (fun o => (R o).simFig8.eval (fun _ => A'' o) ())
    calc _ ≤ _ := h17
      _ ≤ fig8MixHndlPrivV1 C K ℓ Dh encPt encT decT 0 qep_c q oa ida idb R A'' +
          fig8MixHndlAuthV1 C K ℓ Dh encPt encT decT 0 qep_c q oa ida idb R A'' :=
        add_le_add hFig8_priv hFig8_auth
      _ = _ := add_comm _ _
  have hWin_bound :
      2 * 𝒟[oa >>= fun o => simCNoneWinEventHalted (paramsV1 C K (ida o) (idb o)) K ℓ Dh
          encPt encT decT (idsOf (ida o) (idb o)) 0 qep_c (A'' o)] {true} ≤
        fig8MixHndlAuthV1 C K ℓ Dh encPt encT decT 0 qep_c q oa ida idb R A'' := by
    have hWin :
        𝒟[oa >>= fun o => simCNoneWinEventHalted (paramsV1 C K (ida o) (idb o)) K ℓ Dh
            encPt encT decT (idsOf (ida o) (idb o)) 0 qep_c (A'' o)] {true} ≤
          ∑ tL ∈ admissibleLastLeakGuesses (2 + 1) ((qep_c + 1) + 1),
            𝒟[oa >>= fun o =>
              bucketAuthGame
                (lFig8 Dh encPt C protoSignalCodec ℓ encT (idsOf (ida o) (idb o)) 25000 0)
                (2 + 1) (qep_c + 1) tL
                (CryptoGames.SM.Thm1.challSim (2 + 1) (qep_c + 1)
                  ((R o).simFig8.eval (fun _ => A'' o) ()))] {true} :=
      evalDist_bind_apply_le_sum_hndl oa _ _ _ fun o => by
        have hwin := (hS o).2.2.2.2.2
        dsimp only at hwin
        rw [hwin]
        exact run_win_prob_le_bucketAuth
          (lFig8 Dh encPt C protoSignalCodec ℓ encT (idsOf (ida o) (idb o)) 25000 0)
          (2 + 1) (qep_c + 1) (by omega) ((R o).simFig8.eval (fun _ => A'' o) ())
    exact (mul_le_mul_right hWin 2).trans hFig8_auth
  have hUsEq :
      (CryptoVerification.E2E.Signed.prgAvg oa fun o =>
        uniformStartDistinguisherTrackHalted (paramsIdsWithSpqr C spqr (ida o) (idb o)) K ℓ
          (configR1OnCurve adm) qep_c (A'' o)) =
      (prefixPrgAvg oa fun o => (R o).uniformStartRed.eval (fun _ => A'' o)) := by
    funext rc
    unfold CryptoVerification.E2E.Signed.prgAvg prefixPrgAvg
    congr 1
    funext o
    exact ((hUE o hℓ (A'' o) (hq'' o) rc).1).symm
  have hEps0Eq :
      (CryptoVerification.E2E.Signed.prgAvg oa fun o =>
        epoch0DistinguisherTrackHalted (paramsV1 C K (ida o) (idb o)) K ℓ adm qep_c (A'' o)) =
      (prefixPrgAvg oa fun o => (R o).epoch0Red.eval (fun _ => A'' o)) := by
    funext rc
    unfold CryptoVerification.E2E.Signed.prgAvg prefixPrgAvg
    congr 1
    funext o
    exact ((hUE o hℓ (A'' o) (hq'' o) rc).2).symm
  have hU_bound :
      𝒟[oa >>= fun o => Prod.fst <$> gameRTrackHalted pqrOfSessionU C.F K
          (sessionSchemeU (paramsIdsWithSpqr C spqr (ida o) (idb o)) ℓ) 3 qep_c
          (configRefuseEarlyBobCorr decT encT) (A o)].boolBias ≤
        uniformStartHndlMixtureBound C K ℓ Dh encPt encT decT 0 qep_c q δ oa ida idb R A := by
    rw [hU_congr, ← uniformStartHndlMixtureBound_congr_of_support C K ℓ Dh encPt encT decT
      0 qep_c q δ oa ida idb R A' A hsup]
    rw [hUsEq] at hU_step
    rw [hEps0Eq] at hEps0_step
    simp only [hHid_zero, add_zero] at hR_step
    refine hU_step.trans ((add_le_add hR_step le_rfl).trans ?_)
    rw [mul_add, mul_add]
    refine (add_le_add (add_le_add hFig8_bias (add_le_add le_rfl (add_le_add hWin_bound
      (mul_le_mul_right hEps0_step 2)))) le_rfl).trans_eq ?_
    unfold uniformStartHndlMixtureBound
    have hEpsUnit : CryptoGames.LibsignalSM.Proofs.Refinement.eps0IdealUnit C.F =
        CryptoVerification.E2E.eps0IdealUnit C.F := rfl
    rw [hEpsUnit]
    ring
  have hl1 :
      (extractPRF C.F encPt).prfAdvantage
        (CryptoVerification.E2E.Signed.prfAvg oa fun o =>
          spkLeakRedTrackHalted K (paramsIdsWithSpqr C spqr (ida o) (idb o)) Dh encPt encT decT
            qep_c (s o) (A o)) =
      (extractPRF C.F encPt).prfAdvantage
        (prefixPrfAvg oa (fun o => evalSpkLeakRed (R o).spk.spkLeakRed (s o) (A o))) :=
    CryptoVerification.E2E.Signed.prfAdvantage_prfAvg_congr_of_support' (extractPRF C.F encPt) oa _ _
      fun o ho => ((hspkAg o hℓ hdec (A o) (hA o ho)).1 (s o)).symm
  have hl2 :
      (extractPRF C.F encPt).prfAdvantage
        (CryptoVerification.E2E.Signed.prfAvg oa fun o =>
          spkLeakRedU (spkLeakRedTrackHalted K) (paramsIdsWithSpqr C spqr (ida o) (idb o))
            Dh encPt encT decT qep_c (A o)) =
      (extractPRF C.F encPt).prfAdvantage
        (prefixPrfAvg oa (fun o => evalSpkLeakRedU (R o).spk.spkLeakRedU
          (fun x => evalSpkLeakRed (R o).spk.spkLeakRed x (A o)))) :=
    CryptoVerification.E2E.Signed.prfAdvantage_prfAvg_congr_of_support' (extractPRF C.F encPt) oa _ _
      fun o ho => ((hspkAg o hℓ hdec (A o) (hA o ho)).2.1).symm
  have hsum :
      (∑ j ∈ Finset.range spkSwapHybridCount,
        ((expandPRG C.F).prgAdvantage
            (CryptoVerification.E2E.Signed.prgAvg oa fun o =>
              hop2PrgRedKTrackHalted (paramsIdsWithSpqr C spqr (ida o) (idb o)) K ℓ
                Dh encPt encT decT qep_c (s o) j (A o))
          + (extractPRF C.F encPt).prfAdvantage
            (CryptoVerification.E2E.Signed.prfAvg oa fun o =>
              hop2PrfRedKTrackHalted (paramsIdsWithSpqr C spqr (ida o) (idb o)) K ℓ
                Dh encT decT qep_c (s o) j (A o)))) =
      (∑ j ∈ Finset.range spkSwapHybridCount,
        ((expandPRG C.F).prgAdvantage
            (prefixPrgAvg oa fun o => evalSpkSwapPrgHybrid ((R o).spk.hop2PrgRedK j) (s o) (A o))
          + (extractPRF C.F encPt).prfAdvantage
            (prefixPrfAvg oa fun o => evalSpkSwapPrfHybrid ((R o).spk.hop2PrfRedK j) (s o) (A o)))) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj_lt : j < spkSwapHybridCount := Finset.mem_range.mp hj
    rw [CryptoVerification.E2E.Signed.prgAdvantage_prgAvg_congr_of_support' (expandPRG C.F) oa _ _
          (fun o ho => ((hspkAg o hℓ hdec (A o) (hA o ho)).2.2.1 (s o) j hj_lt).symm),
        CryptoVerification.E2E.Signed.prfAdvantage_prfAvg_congr_of_support' (extractPRF C.F encPt) oa _ _
          (fun o ho => ((hspkAg o hℓ hdec (A o) (hA o ho)).2.2.2 (s o) j hj_lt).symm)]
    rfl
  refine hSpk.trans ?_
  unfold sessionHndlAdvantageBound
  dsimp only [R] at hU_bound hl1 hl2 hsum ⊢
  unfold Computational.Proofs.E2E.HaltedSpkDefs.hop2TermAvgTrackHaltedWithSpqr
    Computational.Proofs.E2E.HaltedSpkDefs.hop2PrgAvgTrackHaltedWithSpqr
    Computational.Proofs.E2E.HaltedSpkDefs.hop2PrfAvgTrackHaltedWithSpqr
  rw [hl1, hl2, hsum]
  exact add_le_add (add_le_add (add_le_add hU_bound le_rfl) le_rfl) le_rfl

/-- Bounds `sessionHndlAdvantageBound` by the closed-form 7-primitive zero-DDH scalar bound
`sessionHndlScalarBound` whenever `SessHndlPrimitiveBounds C encPt ℓ cls E` holds on the
adversary classes `cls` and all explicit reductions lie in `cls` (`SessHndlRedsInClasses`). -/
theorem sessionHndlAdvantageBound_le_scalar
    {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {α : Type}
    (ℓ : ℕ) (D : CryptoVerification.E2E.SessionCostedReductionFamily Pt ℓ)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (qep q : ℕ) (δ : ℝ≥0∞)
    (oa : ProbComp α) (ida idb : α → IdentityKey) (s : α → BitVec 256)
    (A : α → Adversary (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
    (cls : SessHndlAdvClasses Pt ℓ) (E : SessHndlInSecValues)
    (hE : SessHndlPrimitiveBounds C encPt ℓ cls E)
    (hCls : SessHndlRedsInClasses ℓ D C K Dh encPt encT decT qep q oa ida idb s A cls) :
    sessionHndlAdvantageBound ℓ D C K Dh encPt encT decT qep q δ oa ida idb s A ≤
      sessionHndlScalarBound C Dh encPt qep q δ E := by
  rcases hE with ⟨hPrng, hChain, hSalt, hWire, hRoot, hExtract, hExpand⟩
  rcases hCls with ⟨hAuthCls, hPrivCls, hEp0Cls, hUsCls, hLeakCls, hLeakUCls, hHop2Cls⟩
  let idOf : α → Party → IdentityKey := fun o => idsOf (ida o) (idb o)
  have hFsAuth : ∀ (qR : ℕ)
      (Rfs : ∀ o, CryptoVerification.LibsignalSession.FsCostedReds C protoSignalCodec ℓ encT (idOf o))
      (F : Bool → Bool → α → CryptoVerification.LibsignalSession.FsAdv Pt ℓ),
      FsAuthRedsInClasses C ℓ oa qR Rfs F cls →
      fsAeadAuthMixtureCompBound C protoSignalCodec ℓ oa qR Rfs F ≤ fsSlotScalarBoundHndl qR E := by
    intro qR Rfs F hF
    unfold fsAeadAuthMixtureCompBound fsSlotScalarBoundHndl
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj => ?_) zero_le
    obtain ⟨hC, hS, hW⟩ := hF j (Finset.mem_range.mp hj)
    dsimp only
    exact add_le_add (add_le_add (hChain _ _ hC) (mul_le_mul_of_nonneg_left (hSalt _ hS) zero_le))
      (hWire _ hW)
  have hFsMix : ∀ (qR qd : ℕ)
      (Rfs : ∀ o, CryptoVerification.LibsignalSession.FsCostedReds C protoSignalCodec ℓ encT (idOf o))
      (F : α → CryptoVerification.LibsignalSession.FsAdv Pt ℓ),
      FsMixRedsInClasses C ℓ oa qR Rfs F cls →
      fsAeadMixtureBound C protoSignalCodec ℓ oa qR qd Rfs F ≤ fsPrivScalarBoundHndl C qR qd E := by
    intro qR qd Rfs F hF
    unfold fsAeadMixtureBound fsPrivScalarBoundHndl fsSlotScalarBoundHndl
    refine add_le_add (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj => ?_) zero_le) le_rfl
    obtain ⟨hC, hS, hW⟩ := hF j (Finset.mem_range.mp hj)
    unfold CryptoVerification.E2E.fsChainPrgMixtureTerm CryptoVerification.E2E.fsSaltWireMixtureTerm
    refine (add_le_add (hChain _ _ hC)
      (add_le_add (mul_le_mul_of_nonneg_left (hSalt _ hS) zero_le) (hWire _ hW))).trans_eq ?_
    ring
  unfold sessionHndlAdvantageBound sessionHndlScalarBound uniformStartHndlMixtureBound
    fig8MixHndlAuthV1 fig8MixHndlPrivV1 fig8AuthHndlScalarBound fig8PrivHndlScalarBound
  dsimp only
  refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_
  · refine add_le_add (add_le_add (add_le_add (add_le_add ?_ ?_) le_rfl) ?_) ?_
    · refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add
        (Finset.sum_le_sum fun t ht =>
          let ⟨hP, hFs⟩ := hAuthCls t ht
          add_le_add
            (mul_le_mul_of_nonneg_left (hPrng _ hP) zero_le)
            (Finset.sum_le_sum fun j hj => hFsAuth _ _ _ (hFs j (Finset.mem_range.mp hj))))
        le_rfl) zero_le) zero_le
    · refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi =>
        let ⟨hP, hFs1, hFs2⟩ := hPrivCls i (Finset.mem_range.mp hi)
        add_le_add (add_le_add (mul_le_mul_of_nonneg_left (hPrng _ hP) zero_le)
          (hFsMix _ _ _ _ hFs1))
          (mul_le_mul_of_nonneg_left (hFsMix _ _ _ _ hFs2) zero_le)) zero_le
    · exact mul_le_mul_of_nonneg_left (add_le_add (hRoot _ hEp0Cls) le_rfl) zero_le
    · exact mul_le_mul_of_nonneg_left (hRoot _ hUsCls) zero_le
  · exact mul_le_mul_of_nonneg_left (hExtract _ hLeakCls) zero_le
  · exact mul_le_mul_of_nonneg_left (hExtract _ hLeakUCls) zero_le
  · refine mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add (add_le_add
      (add_le_add le_rfl (Finset.sum_le_sum fun j hj =>
        let ⟨hExp, hExt⟩ := hHop2Cls j (Finset.mem_range.mp hj)
        add_le_add (hExpand _ hExp) (hExtract _ hExt)))
      le_rfl) le_rfl) le_rfl) le_rfl) zero_le

/-- Monotonicity of `sessionHndlScalarBound` in the epoch cap `qep`. -/
theorem sessionHndlScalarBound_mono_qep
    {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    {qep₁ qep₂ : ℕ} (hle : qep₁ ≤ qep₂) (q : ℕ) (δ : ℝ≥0∞) (E : SessHndlInSecValues) :
    sessionHndlScalarBound C Dh encPt qep₁ q δ E ≤
      sessionHndlScalarBound C Dh encPt qep₂ q δ E := by
  unfold sessionHndlScalarBound fig8AuthHndlScalarBound fig8PrivHndlScalarBound refineConst
  dsimp only
  refine add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
    (add_le_add ?_ ?_) ?_) le_rfl) le_rfl) le_rfl) le_rfl) le_rfl
  · refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add
      (Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico_right (by omega))) le_rfl) zero_le) zero_le
  · refine mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))) zero_le
  · refine mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl
      (Computational.Proofs.SessionCostedHalt.spuriousStepTerm_mono_qep C.F encPt Dh q hle))
      (mul_le_mul_of_nonneg_right (mul_le_mul (add_le_add (Nat.cast_le.mpr hle) le_rfl)
        (add_le_add (add_le_add le_rfl (Nat.cast_le.mpr hle)) le_rfl) zero_le zero_le) zero_le))
      zero_le

end MainZeroDdhSession

end Computational.Proofs.Hndl.CompCli.ZeroDdhSession

