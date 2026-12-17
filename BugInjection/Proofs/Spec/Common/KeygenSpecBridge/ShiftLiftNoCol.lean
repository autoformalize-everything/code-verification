/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftMemo
import Symbolic.Proofs.Swarm.CREF.Sem
import Symbolic.Proofs.Swarm.CREF.TR.PQGamma
import Symbolic.Proofs.Tests.CliNonvacuity.SessionDag

/-!
# Universal `+Δ` Shift Non-Collision Refutations (`ShiftLiftNoCol`)

Lifts every legacy receive-path, session-start, reselection, Kyber-mismatch, MAC-forgery, and
read-collision refutation across the injective `+Δ` timestamp shift onto `cliCompShapeKeygen`.
-/

public section

set_option autoImplicit false

namespace BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftNoCol

open scoped DY.Libsignal.Composed

open CryptoProofLib.Refinement (ExternInterpretation)
open CryptoVerification.SignalSession (Inputs Outcome)
open DY (ExecTrace Participant)
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (CliEvent)
open DY.Libsignal.PQXDH (PQXDHState agree pqxdhIkm pqxdhKdf serializedIk)
open DY.Libsignal.PQXDH.Refinement
  (PreKeyFields kyberDecapsSymbol kyberEncapsSymbol parsePreKeyWire preKeySpqrIndex)
open DY.Libsignal.TripleRatchet
  (DRState RecvChain TRSignalMsg TRState computeMac consumeMessageKey createChain findRecvChain
   messageVersion parseTrSignalMsg recvHalfStep skippedSeeds trMsgKeys)
open DY.Libsignal.Composed.Refinement
  (BobSessionStartCollidesOrImplicitRejectsOn Explains Ghost GhostAndSemMatchSetup KyberMismatchOn
   MacTagForgeryOrCollision MemoCollisionOn OpaqueSymbolSemantics PreKeyRep ProtocolSetup
   RecvCollisionOn ReselectCollisionOn ReselectsTo Step TrialCtx VisEntry availableStates
   bobTrials gamma gamma' honestKeysOf honestSaltsOf kyberDecapsBytes kyberEncapsBytes ownKeys
   plaintextTerms randTerm recvRepresentationsOn runSteps runTrace setupPublic setupSecret
   setupTrace storedRatchetKeys storedStates trialTerms whisperTrials)
open DY.Libsignal.Composed.Refinement.Cli (DirectorySnapshot)
open DY.Libsignal.Composed.Refinement.Keygen
  (BobSessionStartCollidesOrImplicitRejectsOnKeygen CliEventKg ExternContractsHoldKeygen
   KeygenBoot KeygenPublicMatches KeygenSetup KyberMismatchOnKeygen MacTagForgeryOrCollisionKg
   MatchesEventsKeygen MemoCollisionOnKeygen PreKeyRepKg ReadCollisionKeygen RealPrimsMatchKg
   RecvCollisionOnKeygen ReselectCollisionOnKeygen ReselectsToKg StepReadsCollisionOnKeygen
   TrialCtxKg availableStatesKeygen bobOpkTerm? bobPqskTerm? bobTrialsKeygen honestSaltsOfKeygen
   keygenKyberSeed? keygenLrKyberSeed ownKeysKeygen realKemPk realOpaqueSem
   recvRepresentationsOnKg runTraceN setupTraceN storedRatchetKeysKeygen trialTermsKg
   whisperTrialsKeygen)
open Symbolic.BugInjection (PQXDHSpqrSetup fillFresh)
open Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf (compRecordsReal)
open Symbolic.Proofs.Tests.CliNonvacuity.SessionDag (trStateProxyRoots)
open Symbolic.Swarm.CREF.TR (setupPublic_eq setupSecret_eq)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SetupBridge
  (KeygenCompatLegacy baseLen bridgeSem extraDelta extractBobPub_of_partyPublicMatches
   gamma'_patchInterpForKeygen patchInterpForKeygen patchInterpForKeygen_of_ne realKemPk_length)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftCore
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftGamma (gamma_shiftTerm)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftTrace
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftStep
  (IsShiftableStep StepsShiftOk honestSaltsOfKeygen_shiftStep sim_step sim_steps)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftSafe
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftExplain
  (matchesEventsKeygen_vis_unique recvRep_mem_of_shift stepsShiftOk_of_matchesEventsAt)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftMemo
  (ExtraLeavesDisjoint ShiftMemoTermOk le_runSteps not_memoCollisionOnKeygen_of_shift)

/-! ## 1. Shifted Trial Contexts, PreKeyReps, & Constructor Injectivity -/

/-- Lift a legacy `TrialCtx` onto `TrialCtxKg` via `shiftTerm L₀ Δ`. -/
@[expose] def shiftTrialCtx (L₀ Δ : Nat) (ctx : TrialCtx) : TrialCtxKg :=
  { peerIk := shiftTerm L₀ Δ ctx.peerIk
    myIk := shiftTerm L₀ Δ ctx.myIk
    extra := ctx.extra.map (shiftTerm L₀ Δ)
    ownSalts := ctx.ownSalts.map (shiftTerm L₀ Δ)
    seed? := ctx.seed?.map (shiftTerm L₀ Δ) }

/-- Lift a legacy `PreKeyRep` onto `PreKeyRepKg` via `shiftTerm L₀ Δ`. -/
@[expose] def shiftPreKeyRep (L₀ Δ : Nat) (x : PreKeyRep) : PreKeyRepKg :=
  { ek := shiftTerm L₀ Δ x.ek
    ct := shiftTerm L₀ Δ x.ct
    msg := shiftTerm L₀ Δ x.msg }

private theorem shiftTerm_rand_lt {L₀ Δ ts sz : Nat} (h : ts < L₀) :
    shiftTerm L₀ Δ (randTerm ts sz) = randTerm ts sz := by
  unfold shiftTerm; rw [mapRandIdx_randTerm, shiftIdx_of_lt h]

private theorem shiftTerm_dhPk_rand_lt {L₀ Δ ts sz : Nat} (h : ts < L₀) :
    shiftTerm L₀ Δ (DY.DiffieHellman.dhPk (randTerm ts sz)) =
      DY.DiffieHellman.dhPk (randTerm ts sz) := by
  unfold shiftTerm; rw [mapRandIdx_dhPk, mapRandIdx_randTerm, shiftIdx_of_lt h]

private theorem kemEncap_fst_inj {p₁ e₁ p₂ e₂ : DY.Bytes}
    (h : (DY.PQKem.kemEncap p₁ e₁).1 = (DY.PQKem.kemEncap p₂ e₂).1) : p₁ = p₂ ∧ e₁ = e₂ := by
  have hv := congrArg (fun t => t.view? DY.PQKem.Encap.SubF) h
  simp only [DY.PQKem.kemEncap, DY.BytesView.view_pack, Option.some.injEq] at hv
  exact ⟨congrArg DY.PQKem.Encap.SubF.pk hv, congrArg DY.PQKem.Encap.SubF.entropy hv⟩

private theorem computeMac_wire_inj {m₁ p₁ q₁ w₁ m₂ p₂ q₂ w₂ : DY.Bytes}
    (h : computeMac m₁ p₁ q₁ w₁ = computeMac m₂ p₂ q₂ w₂) : w₁ = w₂ := by
  unfold computeMac DY.Libsignal.TripleRatchet.hmac at h
  have hv1 := congrArg (·.view? DY.Trunc.Trunc8.SubF) h
  simp only [DY.Trunc.trunc8, DY.BytesView.view_pack, Option.some.injEq] at hv1
  have hv2 := congrArg (·.view? DY.KdfExtract.KdfExtract.SubF) (congrArg DY.Trunc.Trunc8.SubF.input hv1)
  simp only [DY.KdfExtract.kdfExtract, DY.BytesView.view_pack, Option.some.injEq] at hv2
  have hv3 := congrArg (·.view? DY.Concat.Concat.SubF) (congrArg DY.KdfExtract.KdfExtract.SubF.ikm hv2)
  simp only [DY.Concat.concat, DY.BytesView.view_pack, Option.some.injEq] at hv3
  have hv4 := congrArg (·.view? DY.Concat.Concat.SubF) (congrArg DY.Concat.Concat.SubF.rhs hv3)
  simp only [DY.BytesView.view_pack, Option.some.injEq] at hv4
  exact congrArg DY.Concat.Concat.SubF.rhs hv4

private theorem dhNormalized_of_computeMac_wire {m p q w : DY.Bytes}
    (hd : DhNormalized (computeMac m p q w)) : DhNormalized w := by
  unfold computeMac DY.Libsignal.TripleRatchet.hmac at hd
  rw [dhNormalized_trunc, dhNormalized_kdf, dhNormalized_concat, dhNormalized_concat] at hd
  exact hd.2.2.2

private theorem strictShiftSafe_of_computeMac_wire {m p q w : DY.Bytes}
    (hs : StrictShiftSafe (computeMac m p q w)) : StrictShiftSafe w := by
  unfold computeMac DY.Libsignal.TripleRatchet.hmac at hs
  rw [strictShiftSafe_trunc, strictShiftSafe_kdf, strictShiftSafe_concat,
    strictShiftSafe_concat] at hs
  exact hs.2.2.2

private theorem dhNormalized_of_kemEncap_fst {pk e : DY.Bytes}
    (hd : DhNormalized (DY.PQKem.kemEncap pk e).1) : DhNormalized e :=
  (dhNormalized_kemEncap (x := { pk, entropy := e })).mp hd |>.2

private theorem strictShiftSafe_of_kemEncap_fst {pk e : DY.Bytes}
    (hs : StrictShiftSafe (DY.PQKem.kemEncap pk e).1) : StrictShiftSafe e :=
  fun i ks g => ((shiftSafe_kemEncap i ks g (x := { pk, entropy := e })).mp (hs i ks g)).2

private theorem setup_terms_eq {r0 : ProtocolSetup} (hNe : r0.alice ≠ r0.bob) :
    r0.ikAPubTerm = DY.DiffieHellman.dhPk (randTerm 0 32) ∧
    r0.ikBSecTerm = randTerm 5 32 ∧
    r0.ikBPubTerm = DY.DiffieHellman.dhPk (randTerm 5 32) ∧
    r0.spkSecTerm = randTerm 10 32 ∧
    r0.pqskSecTerm = randTerm 16 64 ∧
    (r0.withOpk = true → r0.opkSecTerm = randTerm 22 32) := by
  obtain ⟨hs0, hs1, hs2, hs4, hs6⟩ := setupSecret_eq r0 hNe
  obtain ⟨hp0, hp2, _⟩ := setupPublic_eq r0 hNe
  exact ⟨by unfold ProtocolSetup.ikAPubTerm; rw [hp0, hs0], hs1,
    by unfold ProtocolSetup.ikBPubTerm; rw [hp2, hs1], hs2, hs4, hs6⟩

private theorem g0_11_16_17_nc {interp : ExternInterpretation} {ks : KeygenSetup}
    {w : PQXDHSpqrSetup} {g0 : Ghost}
    (hgs0 : GhostAndSemMatchSetup
      (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
      (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w)
      (bridgeSem interp ks) g0) :
    g0.σ 11 64 = fillFresh 11 64 ∧ g0.σ 16 64 = fillFresh 16 64 ∧ g0.σ 17 64 = fillFresh 17 64 := by
  set r0 := compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w
  have hr0 := Symbolic.Swarm.CREF.b1_setupRandomsAt_eq r0 (by simp [r0, compRecordsReal])
  refine ⟨?_, ?_, ?_⟩
  · simpa [r0, compRecordsReal, PQXDHSpqrSetup.fresh] using
      hgs0.1 (11, 64) (by rw [hr0]; simp [r0, compRecordsReal])
  · simpa [r0, compRecordsReal, PQXDHSpqrSetup.fresh] using
      hgs0.1 (16, 64) (by rw [hr0]; simp [r0, compRecordsReal])
  · simpa [r0, compRecordsReal, PQXDHSpqrSetup.fresh] using
      hgs0.1 (17, 64) (by rw [hr0]; simp [r0, compRecordsReal])

private theorem gamma_shift_eq_nc {interp : ExternInterpretation} {ks : KeygenSetup}
    {w : PQXDHSpqrSetup} {g0 : Ghost}
    (hc : ExternContractsHoldKeygen interp)
    (hgs0 : GhostAndSemMatchSetup
      (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
      (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w)
      (bridgeSem interp ks) g0)
    {u : DY.Bytes} (hdu : DhNormalized u) (hsu : StrictShiftSafe u) :
    gamma interp (realOpaqueSem interp)
        (shiftGhost ks (baseLen w.withOpk) (extraDelta w.withOpk) g0)
        (shiftTerm (baseLen w.withOpk) (extraDelta w.withOpk) u) =
      gamma (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
        (bridgeSem interp ks) g0 u := by
  have hL0 : 18 ≤ baseLen w.withOpk := by unfold baseLen; cases w.withOpk <;> decide
  obtain ⟨h11, h16, h17⟩ := g0_11_16_17_nc hgs0
  have hpatch : gamma interp (bridgeSem interp ks) g0 u =
      gamma (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
        (bridgeSem interp ks) g0 u :=
    congrArg DY.Libsignal.Composed.Refinement.ConcretizedTerm.bytes
      (gamma'_patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)
        (bridgeSem interp ks) g0 u).symm
  rw [← hpatch]
  exact gamma_shiftTerm hc.1 hL0 h11 h16 h17 hdu (strictShiftSafe_to_shiftSafe hsu interp ks g0)

/-! ## 2. Automatic `ShiftTraceRel`, `TraceShiftSafe`, & `honestSaltsOf` Extraction -/

/-- Decidable check for `IsCleanShiftStep s`. Close `ss0.all isCleanShiftStepBool = true` by `rfl`. -/
@[expose] def isCleanShiftStepBool : Step → Bool
  | .registerIdentity .. | .registerCorruptIdentity ..
  | .genSignedPrekey .. | .genPQPrekey .. | .genOneTimePrekey ..
  | .messageEncryptAbort .. | .compromisePQSPK .. | .invertDH .. | .invertKEM .. => false
  | _ => true

theorem isCleanShiftStep_of_bool {s : Step} (h : isCleanShiftStepBool s = true) :
    IsCleanShiftStep s := by
  cases s <;> simp [isCleanShiftStepBool, IsCleanShiftStep, IsShiftableStep] at h ⊢

theorem stepsClean_of_bool {ss : List Step} (h : ss.all isCleanShiftStepBool = true) :
    ∀ s ∈ ss, IsCleanShiftStep s :=
  fun s hs => isCleanShiftStep_of_bool (List.all_eq_true.mp h s hs)

theorem traceShiftSafe_of_steps {L₀ : Nat} :
    ∀ (ss : List Step) {tr0 : ExecTrace},
      TraceShiftSafe L₀ tr0 → StepsShiftOk ss tr0 →
      (∀ s ∈ ss, IsCleanShiftStep s) → StepsNetSafe ss →
      TraceShiftSafe L₀ (runSteps ss tr0)
  | [], _, hts, _, _, _ => hts
  | s :: ss, _, hts, ⟨_, hok, hrest⟩, hcl, hns => by
    have ⟨hns_s, hns_ss⟩ := stepsNetSafe_cons.mp hns
    exact traceShiftSafe_of_steps ss
      (traceShiftSafe_step hts (hcl s List.mem_cons_self) hns_s hok) hrest
      (fun x hx => hcl x (List.mem_cons_of_mem _ hx)) hns_ss

private theorem honestKeysOf_dh_and_safe {L₀ Δ : Nat} :
    ∀ (ss : List Step) {tr0 trN : ExecTrace},
      ShiftTraceRel L₀ Δ tr0 trN → TraceShiftSafe L₀ tr0 →
      DY.Libsignal.Composed.Refinement.StepsWF ss tr0 → StepsShiftOk ss tr0 →
      (∀ s ∈ ss, IsCleanShiftStep s) → StepsNetSafe ss →
      ∀ k ∈ honestKeysOf tr0 ss, DhNormalized k ∧ StrictShiftSafe k
  | [], _, _, _, _, _, _, _, _, _, hk => by cases hk
  | s :: ss, tr0, _, hr, hts, ⟨hpre, hloc, hwf⟩, ⟨hsh, hok, hrest⟩, hcl, hns, k, hk => by
    have ⟨hns_s, hns_ss⟩ := stepsNetSafe_cons.mp hns
    have ⟨_, _, _, hr'⟩ := sim_step hr hsh hpre hloc hok
    have hts' := traceShiftSafe_step hts (hcl s List.mem_cons_self) hns_s hok
    rcases List.mem_append.mp hk with h1 | h2
    · have hpub : s.publishedSpqrKey? tr0 = some k := Option.mem_toList.mp h1
      cases s with
      | messageEncrypt me stateIdx coinsLen pqIdx =>
        dsimp only [Step.publishedSpqrKey?,
          DY.Libsignal.Composed.Refinement.encryptAbortAfterSpqrIdx,
          DY.Libsignal.Composed.Refinement.encryptOwnSpqrKeyIdx] at hpub
        by_cases hpq : pqIdx = DY.Trace.length tr0 + 3
        · simp [hpq] at hpub
        · simp only [hpq, ↓reduceIte] at hpub
          exact ⟨hr'.net_dh _ k hpub, hts'.net_safe _ k hpub⟩
      | _ => cases hpub
    · exact honestKeysOf_dh_and_safe ss hr' hts' hwf hrest
        (fun x hx => hcl x (List.mem_cons_of_mem _ hx)) hns_ss k h2

/-- Extracts `ShiftTraceRel`, `TraceShiftSafe`, `honestSaltsOfKeygen` commutation, and
`DhNormalized`/`StrictShiftSafe` of `honestSaltsOf r0 ss0` directly from a legacy `Explains`! -/
theorem shift_context_of_explains
    {interp : ExternInterpretation} {ks : KeygenSetup} {w : PQXDHSpqrSetup}
    {rawDirA rawDirB : DirectorySnapshot} {g0 : Ghost} {ss0 : List Step} {vis0 : List VisEntry}
    {evs0 : List CliEvent}
    (hcompat : KeygenCompatLegacy ks w rawDirA rawDirB)
    (hClean : ∀ s ∈ ss0, IsCleanShiftStep s)
    (hNetSafe : StepsNetSafe ss0)
    (hex0 : Explains (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
      (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w)
      (bridgeSem interp ks) g0 ss0 vis0 evs0) :
    let interp' := patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)
    let r0 := compRecordsReal interp' w
    let L₀ := baseLen w.withOpk
    let Δ := extraDelta w.withOpk
    let tr0 := runTrace r0 ss0
    let trN := runTraceN ks (ss0.map (shiftStep L₀ Δ))
    ShiftTraceRel L₀ Δ tr0 trN ∧
    TraceShiftSafe L₀ tr0 ∧
    honestSaltsOfKeygen ks (ss0.map (shiftStep L₀ Δ)) =
      (honestSaltsOf r0 ss0).map (shiftTerm L₀ Δ) ∧
    (∀ s ∈ honestSaltsOf r0 ss0, DhNormalized s ∧ StrictShiftSafe s) ∧
    setupTrace r0 ≤ tr0 ∧
    setupTraceN ks ≤ trN := by
  let r0 := compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w
  have hNe : r0.alice ≠ r0.bob := by simp [r0, compRecordsReal]
  have hsetup := shiftTraceRel_setup ks r0 hcompat.1 hcompat.2.1 hNe
    hcompat.2.2.2.2.1 hcompat.2.2.2.2.2.1
  have hts0 := traceShiftSafe_setup r0 hNe
  have hwf := hex0.2.2.1.2.2.1
  have hsh := stepsShiftOk_of_matchesEventsAt hex0.2.2.2
  refine ⟨(sim_steps ss0 hsetup hwf hsh).2,
    traceShiftSafe_of_steps ss0 hts0 hsh hClean hNetSafe,
    honestSaltsOfKeygen_shiftStep hcompat.1 hcompat.2.1 hNe
      hcompat.2.2.2.2.1 hcompat.2.2.2.2.2.1 hwf hsh,
    fun s hs => ?_, le_runSteps ss0 (setupTrace r0),
    le_runSteps (ss0.map (shiftStep (baseLen w.withOpk) (extraDelta w.withOpk))) (setupTraceN ks)⟩
  rcases List.mem_cons.mp hs with rfl | hk
  · exact ⟨dhNormalized_lit _, strictShiftSafe_lit _⟩
  · exact honestKeysOf_dh_and_safe ss0 hsetup hts0 hwf hsh hClean hNetSafe s hk

/-! ## 3. Exact Commutation of Trials, `trialTerms`, & `storedRatchetKeys` -/

theorem availableStatesKeygen_eq_map_shift {ks : KeygenSetup} {r0 : ProtocolSetup}
    {tr0 trN : ExecTrace}
    (hA : ks.alice = r0.alice) (hB : ks.bob = r0.bob) (hNe : r0.alice ≠ r0.bob)
    (hnA : ks.nA = 0) (hnB : ks.nB = if r0.withOpk then 1 else 0)
    (hr : ShiftTraceRel (baseLen r0.withOpk) (extraDelta r0.withOpk) tr0 trN) :
    availableStatesKeygen ks trN =
      (availableStates r0 tr0).map (shiftTRState (baseLen r0.withOpk) (extraDelta r0.withOpk)) := by
  unfold availableStatesKeygen availableStates
  rw [shiftTraceRel_storedStates ks r0 hA hB hNe hnA hnB hr, List.map_map, List.map_map]; rfl

theorem ownKeysKeygen_eq_map_shift {ks : KeygenSetup} {r0 : ProtocolSetup}
    {tr0 trN : ExecTrace} (st : TRState) (msg0 : TRSignalMsg)
    (hA : ks.alice = r0.alice) (hB : ks.bob = r0.bob) (hNe : r0.alice ≠ r0.bob)
    (hnA : ks.nA = 0) (hnB : ks.nB = if r0.withOpk then 1 else 0)
    (hr : ShiftTraceRel (baseLen r0.withOpk) (extraDelta r0.withOpk) tr0 trN) :
    ownKeysKeygen ks trN
        (shiftTRState (baseLen r0.withOpk) (extraDelta r0.withOpk) st)
        (shiftTRSignalMsg (baseLen r0.withOpk) (extraDelta r0.withOpk) msg0) =
      (ownKeys r0 tr0 st msg0).map (shiftTerm (baseLen r0.withOpk) (extraDelta r0.withOpk)) := by
  unfold ownKeysKeygen ownKeys
  rw [availableStatesKeygen_eq_map_shift hA hB hNe hnA hnB hr, List.filter_map, List.map_map,
    List.map_map]
  have hfilt : (availableStates r0 tr0).filter
      ((fun x : TRState => x.initiator == (shiftTRState (baseLen r0.withOpk) (extraDelta r0.withOpk) st).initiator) ∘
        shiftTRState (baseLen r0.withOpk) (extraDelta r0.withOpk)) =
      (availableStates r0 tr0).filter (·.initiator == st.initiator) :=
    List.filter_congr fun _ _ => rfl
  rw [hfilt]
  exact List.map_congr_left fun st' _ =>
    (mapRandIdx_spqrRecvKey (shiftIdx (baseLen r0.withOpk) (extraDelta r0.withOpk))
      { st := st'.spqr, msg := msg0.pqRatchet }).symm

theorem availableStates_dh_and_safe {L₀ Δ : Nat} {r0 : ProtocolSetup}
    {tr0 trN : ExecTrace}
    (hr : ShiftTraceRel L₀ Δ tr0 trN) (hts : TraceShiftSafe L₀ tr0)
    {st : TRState} (hst : st ∈ availableStates r0 tr0) :
    ShiftLiftTrace.TRStateDhNorm st ∧ ShiftLiftSafe.TRStateStrictSafe st := by
  unfold availableStates storedStates at hst
  obtain ⟨ls, hls_mem, rfl⟩ := List.mem_map.mp hst
  obtain ⟨i, _, hi⟩ := List.mem_filterMap.mp hls_mem
  cases hget : tr0.getLocalStateAt TRState i with
  | none => rw [hget] at hi; cases hi
  | some ls' =>
    rw [hget] at hi; injection hi with h; subst h
    exact ⟨hr.trSt_dh i ls' hget, hts.trSt_safe i ls' hget⟩

theorem whisperTrialsKeygen_eq_map_shift
    {interp : ExternInterpretation} {ks : KeygenSetup} {w : PQXDHSpqrSetup}
    {rawDirA rawDirB : DirectorySnapshot} {g0 : Ghost} {tr0 trN : ExecTrace}
    {msg0 : TRSignalMsg}
    (hc : ExternContractsHoldKeygen interp)
    (hcompat : KeygenCompatLegacy ks w rawDirA rawDirB)
    (hgs0 : GhostAndSemMatchSetup
      (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
      (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w)
      (bridgeSem interp ks) g0)
    (hr : ShiftTraceRel (baseLen w.withOpk) (extraDelta w.withOpk) tr0 trN)
    (hts : TraceShiftSafe (baseLen w.withOpk) tr0)
    (hdh_rk : DhNormalized msg0.ratchetKey) (hs_rk : StrictShiftSafe msg0.ratchetKey) :
    whisperTrialsKeygen interp ks (realOpaqueSem interp)
        (shiftGhost ks (baseLen w.withOpk) (extraDelta w.withOpk) g0) trN
        (shiftTRSignalMsg (baseLen w.withOpk) (extraDelta w.withOpk) msg0) =
      (whisperTrials (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
        (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w)
        (bridgeSem interp ks) g0 tr0 msg0).map
          (shiftTrialCtx (baseLen w.withOpk) (extraDelta w.withOpk)) := by
  set interp' := patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)
  let r0 := compRecordsReal interp' w
  set L₀ := baseLen w.withOpk; set Δ := extraDelta w.withOpk
  have hNe : r0.alice ≠ r0.bob := by simp [r0, compRecordsReal]
  unfold whisperTrialsKeygen whisperTrials
  by_cases hver : msg0.version = messageVersion
  · simp only [show (shiftTRSignalMsg L₀ Δ msg0).version = msg0.version from rfl, hver, ↓reduceIte]
    rw [show availableStatesKeygen ks trN = (availableStates r0 tr0).map (shiftTRState L₀ Δ) from
        availableStatesKeygen_eq_map_shift hcompat.1 hcompat.2.1 hNe
          hcompat.2.2.2.2.1 hcompat.2.2.2.2.2.1 hr,
      List.flatMap_map, List.map_flatMap]
    refine List.flatMap_congr fun st hst => ?_
    obtain ⟨hst_dh, hst_s⟩ := availableStates_dh_and_safe hr hts hst
    have hown : ownKeysKeygen ks trN (shiftTRState L₀ Δ st) (shiftTRSignalMsg L₀ Δ msg0) =
        (ownKeys r0 tr0 st msg0).map (shiftTerm L₀ Δ) :=
      ownKeysKeygen_eq_map_shift st msg0 hcompat.1 hcompat.2.1 hNe
        hcompat.2.2.2.2.1 hcompat.2.2.2.2.2.1 hr
    have hgam_rk : gamma interp (realOpaqueSem interp) (shiftGhost ks L₀ Δ g0)
        (shiftTRSignalMsg L₀ Δ msg0).ratchetKey =
        gamma interp' (bridgeSem interp ks) g0 msg0.ratchetKey :=
      gamma_shift_eq_nc hc hgs0 hdh_rk hs_rk
    rw [hown]
    have hstep_ctx : ∀ (c : RecvChain),
        (match consumeMessageKey (shiftRecvChain L₀ Δ c) (shiftTRSignalMsg L₀ Δ msg0).counter with
          | none => { peerIk := (shiftTRState L₀ Δ st).peerIk, myIk := (shiftTRState L₀ Δ st).myIk,
                      extra := [(shiftRecvChain L₀ Δ c).chainKey], ownSalts := [], seed? := none }
          | some (seed, c') =>
            { peerIk := (shiftTRState L₀ Δ st).peerIk, myIk := (shiftTRState L₀ Δ st).myIk,
              extra := [(shiftRecvChain L₀ Δ c).chainKey, c'.chainKey] ++
                skippedSeeds (shiftRecvChain L₀ Δ c) (shiftTRSignalMsg L₀ Δ msg0).counter,
              ownSalts := (ownKeys r0 tr0 st msg0).map (shiftTerm L₀ Δ), seed? := some seed }) =
        shiftTrialCtx L₀ Δ (match consumeMessageKey c msg0.counter with
          | none => { peerIk := st.peerIk, myIk := st.myIk, extra := [c.chainKey],
                      ownSalts := [], seed? := none }
          | some (seed, c') =>
            { peerIk := st.peerIk, myIk := st.myIk,
              extra := [c.chainKey, c'.chainKey] ++ skippedSeeds c msg0.counter,
              ownSalts := ownKeys r0 tr0 st msg0, seed? := some seed }) := by
      intro c
      rw [show (shiftTRSignalMsg L₀ Δ msg0).counter = msg0.counter from rfl,
        ← shiftTerm_consumeMessageKey L₀ Δ c msg0.counter]
      cases consumeMessageKey c msg0.counter <;>
        simp [shiftTrialCtx, shiftTRState, shiftDRState, shiftRecvChain,
          shiftTerm_skippedSeeds L₀ Δ c msg0.counter]
    rw [List.map_append (f := shiftTrialCtx L₀ Δ)]
    congr 1
    · rw [List.map_append, List.map_append, List.map_append]
      congr 1
      · have hfilt : ((shiftTRState L₀ Δ st).recv.filter fun c =>
            decide (gamma interp (realOpaqueSem interp) (shiftGhost ks L₀ Δ g0) c.ratchetKey =
              gamma interp (realOpaqueSem interp) (shiftGhost ks L₀ Δ g0)
                (shiftTRSignalMsg L₀ Δ msg0).ratchetKey)) =
            (st.recv.filter fun c =>
              decide (gamma interp' (bridgeSem interp ks) g0 c.ratchetKey =
                gamma interp' (bridgeSem interp ks) g0 msg0.ratchetKey)).map (shiftRecvChain L₀ Δ) := by
          change (st.recv.map (shiftRecvChain L₀ Δ)).filter _ = _
          rw [List.filter_map]; congr 1
          refine List.filter_congr fun c hc_mem => ?_
          have h1 : gamma interp (realOpaqueSem interp) (shiftGhost ks L₀ Δ g0)
              (shiftRecvChain L₀ Δ c).ratchetKey =
              gamma interp' (bridgeSem interp ks) g0 c.ratchetKey :=
            gamma_shift_eq_nc hc hgs0 (hst_dh.2.2.2.2.2.2.2 c hc_mem).1
              (hst_s.2.2.2.2.2.2.2 c hc_mem).1
          simp only [Function.comp_apply, h1, hgam_rk]
        rw [hfilt, List.map_map, List.map_map]
        exact List.map_congr_left fun c _ => hstep_ctx c
      · rw [show findRecvChain (shiftTRState L₀ Δ st).recv (shiftTRSignalMsg L₀ Δ msg0).ratchetKey =
            (findRecvChain st.recv msg0.ratchetKey).map (shiftRecvChain L₀ Δ) from
            (shiftTerm_findRecvChain L₀ Δ (fun c hc' => (hst_dh.2.2.2.2.2.2.2 c hc').1) hdh_rk).symm,
          show recvHalfStep (shiftTRState L₀ Δ st).toDRState (shiftTRSignalMsg L₀ Δ msg0).ratchetKey =
            (recvHalfStep st.toDRState msg0.ratchetKey).map
              (fun p => (shiftTerm L₀ Δ p.1, shiftRecvChain L₀ Δ p.2)) from
            (shiftTerm_recvHalfStep L₀ Δ st.toDRState msg0.ratchetKey).symm]
        cases findRecvChain st.recv msg0.ratchetKey with
        | some _ => rfl
        | none =>
          cases recvHalfStep st.toDRState msg0.ratchetKey with
          | none => rfl
          | some p =>
            simp only [Option.map_none, Option.map_some, List.map_cons, List.map_nil]
            exact congrArg (· :: []) (hstep_ctx p.2)
    · rw [hr.lenN_eq]
      refine range_filterMap_shift hr.len0_ge _ _ (shiftTrialCtx L₀ Δ)
        (fun j hj1 hj2 => by rw [hr.trEv_mid j hj1 hj2]) (fun i _ => ?_)
      rw [hr.trEv_eq i]
      cases hev : tr0.getEventAt DY.Libsignal.TripleRatchet.TREvent i with
      | none => rfl
      | some ev =>
        have hev_dh := hr.trEv_dh i ev hev; have hev_s := hts.trEv_safe i ev hev
        cases ev
        case SkippedKeyStored s pk n seed rIdx srcIdx =>
          have hfrc : findRecvChain (shiftTRState L₀ Δ st).toDRState.recv (shiftTerm L₀ Δ pk) =
              (findRecvChain st.toDRState.recv pk).map (shiftRecvChain L₀ Δ) :=
            (shiftTerm_findRecvChain L₀ Δ (fun c hc' => (hst_dh.2.2.2.2.2.2.2 c hc').1) hev_dh.2.1).symm
          have hpk_g : gamma interp (realOpaqueSem interp) (shiftGhost ks L₀ Δ g0) (shiftTerm L₀ Δ pk) =
              gamma interp' (bridgeSem interp ks) g0 pk :=
            gamma_shift_eq_nc hc hgs0 hev_dh.2.1 hev_s.2.1
          simp only [Option.map_some, shiftTREvent, hfrc, Option.isSome_map, hpk_g, hgam_rk,
            show (shiftTRSignalMsg L₀ Δ msg0).counter = msg0.counter from rfl]
          have hsinfo : ((shiftTRState L₀ Δ st).sessionInfo s.me = shiftSessionInfo L₀ Δ s) ↔
              (st.sessionInfo s.me = s) := by
            rw [shiftTRState_sessionInfo]
            exact ⟨shiftSessionInfo_inj L₀ Δ hst_dh.2.2.2.2.2.1 hev_dh.1,
              congrArg (shiftSessionInfo L₀ Δ)⟩
          by_cases hcond : (findRecvChain st.toDRState.recv pk).isSome = true ∧
              gamma interp' (bridgeSem interp ks) g0 pk =
                gamma interp' (bridgeSem interp ks) g0 msg0.ratchetKey ∧ n = msg0.counter
          · simp only [eq_true hcond, ↓reduceIte, Option.map_some, shiftTrialCtx, List.map_nil]
            by_cases hs : st.sessionInfo s.me = s
            · simp only [show (shiftSessionInfo L₀ Δ s).me = s.me from rfl, hs, hsinfo.mpr hs, ↓reduceIte]; rfl
            · simp only [show (shiftSessionInfo L₀ Δ s).me = s.me from rfl, hs, mt hsinfo.mp hs, ↓reduceIte]; rfl
          · simp only [hcond, ↓reduceIte, Option.map_none]
        all_goals simp only [Option.map_some, shiftTREvent, Option.map_none]
  · simp only [shiftTRSignalMsg, hver, ↓reduceIte, List.map_nil]

theorem bobTrialsKeygen_eq_map_shift
    {interp' : ExternInterpretation} {ks : KeygenSetup} {w : PQXDHSpqrSetup}
    {tr0 trN : ExecTrace} {pKg p0 : PreKeyFields} {x0 : PreKeyRep} {msg0 : TRSignalMsg}
    (_hA : ks.alice = "alice") (hB : ks.bob = "bob")
    (_hnA : ks.nA = 0) (hnB : ks.nB = if w.withOpk then 1 else 0)
    (hr : ShiftTraceRel (baseLen w.withOpk) (extraDelta w.withOpk) tr0 trN)
    (hkpk : pKg.kyberPreKeyId = some 1#32)
    (hopk : (pKg.preKeyId = none ∧ p0.preKeyId = none) ∨
      (w.withOpk = true ∧ pKg.preKeyId = some 1#32 ∧ p0.preKeyId = some w.opkId))
    (hbk : pKg.baseKey.take 33 = p0.baseKey.take 33)
    (hinner : pKg.inner = p0.inner)
    (hdh_ct : DhNormalized x0.ct) :
    bobTrialsKeygen ks trN pKg
        (shiftPreKeyRep (baseLen w.withOpk) (extraDelta w.withOpk) x0)
        (shiftTRSignalMsg (baseLen w.withOpk) (extraDelta w.withOpk) msg0) =
      (bobTrials (compRecordsReal interp' w) tr0 p0 x0 msg0).map
        (shiftTrialCtx (baseLen w.withOpk) (extraDelta w.withOpk)) := by
  let r0 := compRecordsReal interp' w
  let L₀ := baseLen w.withOpk; let Δ := extraDelta w.withOpk
  have hL0 : 18 ≤ L₀ := by dsimp only [L₀, baseLen]; cases w.withOpk <;> decide
  obtain ⟨hikA, hikB, hikBPub, hspk, hpqsk, hs6⟩ := setup_terms_eq (r0 := r0) (by simp [r0, compRecordsReal])
  have hsh5 : shiftTerm L₀ Δ (randTerm 5 32) = randTerm 5 32 := shiftTerm_rand_lt (by omega)
  have hsh10 : shiftTerm L₀ Δ (randTerm 10 32) = randTerm 10 32 := shiftTerm_rand_lt (by omega)
  have hsh16 : shiftTerm L₀ Δ (randTerm 16 64) = randTerm 16 64 := shiftTerm_rand_lt (by omega)
  have hsh_ikA : shiftTerm L₀ Δ (DY.DiffieHellman.dhPk (randTerm 0 32)) =
      DY.DiffieHellman.dhPk (randTerm 0 32) := shiftTerm_dhPk_rand_lt (by omega)
  have hsh_ikBPub : shiftTerm L₀ Δ (DY.DiffieHellman.dhPk (randTerm 5 32)) =
      DY.DiffieHellman.dhPk (randTerm 5 32) := shiftTerm_dhPk_rand_lt (by omega)
  have hspqrIdx : preKeySpqrIndex pKg = preKeySpqrIndex p0 := by unfold preKeySpqrIndex; rw [hinner]
  have hlo_ek : DY.X25519.x25519LowOrder (shiftTerm L₀ Δ x0.ek) =
      DY.X25519.x25519LowOrder x0.ek := mapRandIdx_x25519LowOrder _ _
  have hlo_rk : DY.X25519.x25519LowOrder (shiftTerm L₀ Δ msg0.ratchetKey) =
      DY.X25519.x25519LowOrder msg0.ratchetKey := mapRandIdx_x25519LowOrder _ _
  have hpqsk_eq : pKg.kyberPreKeyId.bind (bobPqskTerm? ks) = some (randTerm 16 64) := by
    rw [hkpk]; simp [bobPqskTerm?]
  have hss : (DY.Libsignal.PQXDH.errToOption
        (DY.PQKem.kemDecap (randTerm 16 64) (shiftTerm L₀ Δ x0.ct))).getD
        (DY.PQKem.kemRejKey (randTerm 16 64) (shiftTerm L₀ Δ x0.ct)) =
      shiftTerm L₀ Δ ((DY.Libsignal.PQXDH.errToOption
        (DY.PQKem.kemDecap (randTerm 16 64) x0.ct)).getD
        (DY.PQKem.kemRejKey (randTerm 16 64) x0.ct)) := by
    have hkd := shiftTerm_kemDecap L₀ Δ (dhNormalized_randTerm 16 64) hdh_ct
    rw [hsh16] at hkd; rw [← hkd]
    cases DY.PQKem.kemDecap (randTerm 16 64) x0.ct with
    | some _ => rfl
    | none =>
      simp only [Option.map_none, DY.Libsignal.PQXDH.errToOption, Option.getD_none]
      have hrj := mapRandIdx_kemRej (shiftIdx L₀ Δ) { sk := randTerm 16 64, cipher := x0.ct }
      change DY.PQKem.kemRejKey _ _ = mapRandIdx (shiftIdx L₀ Δ)
        ({ sk := randTerm 16 64, cipher := x0.ct } : DY.PQKem.RejKey.SubF DY.Bytes).pack
      rw [hrj]; exact congrArg (fun a => DY.PQKem.kemRejKey a (shiftTerm L₀ Δ x0.ct)) hsh16.symm
  have hpeerIk : serializedIk (DY.DiffieHellman.dhPk (randTerm 0 32)) =
      shiftTerm L₀ Δ (serializedIk (DY.DiffieHellman.dhPk (randTerm 0 32))) := by
    unfold shiftTerm; rw [mapRandIdx_serializedIk]; exact congrArg serializedIk hsh_ikA.symm
  have hmyIk : serializedIk (DY.DiffieHellman.dhPk (randTerm 5 32)) =
      shiftTerm L₀ Δ (serializedIk (DY.DiffieHellman.dhPk (randTerm 5 32))) := by
    unfold shiftTerm; rw [mapRandIdx_serializedIk]; exact congrArg serializedIk hsh_ikBPub.symm
  have hspqr_b2a : shiftTerm L₀ Δ DY.Libsignal.TripleRatchet.spqrB2A =
      DY.Libsignal.TripleRatchet.spqrB2A := mapRandIdx_lit _ _
  -- Normalize both `hopk` branches to a uniform `opk` + `hopk_props` proof!
  have hbranch : ∀ (opk : Option DY.Bytes),
      (∀ s, opk = some s → s = randTerm 22 32 ∧ 22 < L₀) →
      (opk.all fun s => !DY.Libsignal.PQXDH.opkUsedB trN ks.bob (DY.DiffieHellman.dhPk s)) =
      (opk.all fun s => !DY.Libsignal.PQXDH.opkUsedB tr0 r0.bob (DY.DiffieHellman.dhPk s)) ∧
      opk.map (agree (shiftTerm L₀ Δ x0.ek) ·) = (opk.map (agree x0.ek ·)).map (shiftTerm L₀ Δ) := by
    intro opk hopk_props
    cases hopk_c : opk with
    | none => exact ⟨rfl, rfl⟩
    | some s =>
      obtain ⟨rfl, h22lt⟩ := hopk_props s hopk_c
      have hused := shiftTraceRel_opkUsedB hr "bob" (dhNormalized_dhPk.mpr (dhNormalized_randTerm 22 32))
      rw [shiftTerm_dhPk_rand_lt h22lt] at hused
      refine ⟨by rw [hB]; simp [r0, compRecordsReal, hused], ?_⟩
      simp only [Option.map_some, Option.some.injEq]
      unfold shiftTerm; rw [mapRandIdx_agree, mapRandIdx_randTerm, shiftIdx_of_lt h22lt]
  unfold bobTrialsKeygen bobTrials
  rcases hopk with ⟨h1, h2⟩ | ⟨hw, h1, h2⟩
  on_goal 1 =>
    simp only [hpqsk_eq, h1, h2, Option.map_none, shiftPreKeyRep, shiftTRSignalMsg]
    have ⟨_, hopk_ag⟩ := hbranch none (fun _ h => by cases h)
    simp only [hbk, hinner, Option.all, Bool.and_true]
    rw [show DY.X25519.x25519LowOrder (shiftTerm (baseLen w.withOpk) (extraDelta w.withOpk) x0.ek) =
          DY.X25519.x25519LowOrder x0.ek from hlo_ek,
      show DY.X25519.x25519LowOrder (shiftTerm (baseLen w.withOpk) (extraDelta w.withOpk) msg0.ratchetKey) =
          DY.X25519.x25519LowOrder msg0.ratchetKey from hlo_rk]
    let opkVal : Option DY.Bytes := none
  on_goal 2 =>
    have hbob_opk : bobOpkTerm? ks 1#32 = some (randTerm 22 32) := by
      unfold bobOpkTerm?; simp [hnB, hw]
    have hr0_opk : r0.opkSecTerm = randTerm 22 32 := hs6 hw
    simp only [hpqsk_eq, h1, h2, hbob_opk, Option.map_some, shiftPreKeyRep, shiftTRSignalMsg]
    change _ = (match (if (r0.withOpk && w.opkId == w.opkId) = true then some (some r0.opkSecTerm) else none) with
      | none => [] | some opk => _).map (shiftTrialCtx L₀ Δ)
    simp only [show r0.withOpk = true from hw, Bool.true_and, beq_self_eq_true, ↓reduceIte, hr0_opk]
    have ⟨hopkUsed_eq, hopk_ag⟩ := hbranch (some (randTerm 22 32)) (fun s hs => by
      injection hs with hs; subst hs; exact ⟨rfl, by dsimp only [L₀, baseLen]; rw [hw]; decide⟩)
    dsimp only [r0] at hopkUsed_eq
    simp only [hbk, hinner]
    rw [hopkUsed_eq,
      show DY.X25519.x25519LowOrder (shiftTerm (baseLen w.withOpk) (extraDelta w.withOpk) x0.ek) =
          DY.X25519.x25519LowOrder x0.ek from hlo_ek,
      show DY.X25519.x25519LowOrder (shiftTerm (baseLen w.withOpk) (extraDelta w.withOpk) msg0.ratchetKey) =
          DY.X25519.x25519LowOrder msg0.ratchetKey from hlo_rk]
    let opkVal : Option DY.Bytes := some (randTerm 22 32)
  all_goals
    rw [apply_ite (List.map (shiftTrialCtx (baseLen w.withOpk) (extraDelta w.withOpk))), List.map_nil]
    refine ite_congr rfl (fun _ => rfl) (fun _ => ?_)
    dsimp only [r0] at hikA hikB hikBPub hspk hpqsk
    rw [hikA, hikB, hikBPub, hspk, hpqsk]
    have hikm :
        pqxdhIkm (agree (DY.DiffieHellman.dhPk (randTerm 0 32)) (randTerm 10 32))
          (agree (shiftTerm L₀ Δ x0.ek) (randTerm 5 32))
          (agree (shiftTerm L₀ Δ x0.ek) (randTerm 10 32))
          (opkVal.map (agree (shiftTerm L₀ Δ x0.ek) ·))
          ((DY.Libsignal.PQXDH.errToOption (DY.PQKem.kemDecap (randTerm 16 64) (shiftTerm L₀ Δ x0.ct))).getD
            (DY.PQKem.kemRejKey (randTerm 16 64) (shiftTerm L₀ Δ x0.ct))) =
        shiftTerm L₀ Δ (pqxdhIkm (agree (DY.DiffieHellman.dhPk (randTerm 0 32)) (randTerm 10 32))
          (agree x0.ek (randTerm 5 32)) (agree x0.ek (randTerm 10 32)) (opkVal.map (agree x0.ek ·))
          ((DY.Libsignal.PQXDH.errToOption (DY.PQKem.kemDecap (randTerm 16 64) x0.ct)).getD
            (DY.PQKem.kemRejKey (randTerm 16 64) x0.ct))) := by
      rw [hss, hopk_ag]; unfold shiftTerm
      rw [mapRandIdx_pqxdhIkm, mapRandIdx_agree, mapRandIdx_agree, mapRandIdx_agree]
      change pqxdhIkm _ _ _ _ _ = pqxdhIkm (agree (shiftTerm L₀ Δ _) (shiftTerm L₀ Δ _))
        (agree (shiftTerm L₀ Δ _) (shiftTerm L₀ Δ _)) (agree (shiftTerm L₀ Δ _) (shiftTerm L₀ Δ _)) _ _
      rw [hsh_ikA, hsh5, hsh10]; rfl
    let ikm0 := pqxdhIkm (agree (DY.DiffieHellman.dhPk (randTerm 0 32)) (randTerm 10 32))
      (agree x0.ek (randTerm 5 32)) (agree x0.ek (randTerm 10 32)) (opkVal.map (agree x0.ek ·))
      ((DY.Libsignal.PQXDH.errToOption (DY.PQKem.kemDecap (randTerm 16 64) x0.ct)).getD
        (DY.PQKem.kemRejKey (randTerm 16 64) x0.ct))
    let keys0 := pqxdhKdf ikm0
    let c0 : RecvChain :=
      { ratchetKey := msg0.ratchetKey,
        chainKey := (createChain keys0.rk msg0.ratchetKey (randTerm 10 32)).2,
        index := 0, rIdx := 2 }
    have hck_eq : (createChain (shiftTerm L₀ Δ keys0.rk) (shiftTerm L₀ Δ msg0.ratchetKey) (randTerm 10 32)).2 =
        shiftTerm L₀ Δ c0.chainKey := by
      have hcc := (congrArg Prod.snd (mapRandIdx_createChain (shiftIdx L₀ Δ) keys0.rk msg0.ratchetKey (randTerm 10 32))).symm
      change (createChain (shiftTerm L₀ Δ _) (shiftTerm L₀ Δ _) (shiftTerm L₀ Δ _)).2 =
        shiftTerm L₀ Δ _ at hcc
      rwa [hsh10] at hcc
    have hikm' : pqxdhIkm (agree (DY.DiffieHellman.dhPk (randTerm 0 32)) (randTerm 10 32))
          (agree (shiftTerm (baseLen w.withOpk) (extraDelta w.withOpk) x0.ek) (randTerm 5 32))
          (agree (shiftTerm (baseLen w.withOpk) (extraDelta w.withOpk) x0.ek) (randTerm 10 32))
          (opkVal.map (agree (shiftTerm (baseLen w.withOpk) (extraDelta w.withOpk) x0.ek) ·))
          ((DY.Libsignal.PQXDH.errToOption
            (DY.PQKem.kemDecap (randTerm 16 64) (shiftTerm (baseLen w.withOpk) (extraDelta w.withOpk) x0.ct))).getD
            (DY.PQKem.kemRejKey (randTerm 16 64) (shiftTerm (baseLen w.withOpk) (extraDelta w.withOpk) x0.ct))) =
        shiftTerm L₀ Δ ikm0 := hikm
    dsimp only [opkVal, Option.map_none, Option.map_some] at hikm' ⊢
    rw [hikm', (shiftTerm_pqxdhKdf L₀ Δ ikm0).symm]
    dsimp only [shiftHandshakeKeys]
    rw [show (createChain (shiftTerm L₀ Δ keys0.rk)
          (shiftTerm (baseLen w.withOpk) (extraDelta w.withOpk) msg0.ratchetKey) (randTerm 10 32)).2 =
          shiftTerm L₀ Δ c0.chainKey from hck_eq,
      show ({ ratchetKey := shiftTerm (baseLen w.withOpk) (extraDelta w.withOpk) msg0.ratchetKey,
              chainKey := shiftTerm L₀ Δ c0.chainKey,
              index := 0, rIdx := 2 } : RecvChain) = shiftRecvChain L₀ Δ c0 from rfl,
      ← shiftTerm_consumeMessageKey L₀ Δ c0 msg0.counter]
    change _ = (match consumeMessageKey c0 msg0.counter with
      | none => ([{ peerIk := serializedIk (DY.DiffieHellman.dhPk (randTerm 0 32)),
                    myIk := serializedIk (DY.DiffieHellman.dhPk (randTerm 5 32)),
                    extra := [keys0.rk, keys0.ck, keys0.pqr, c0.chainKey],
                    ownSalts := [], seed? := none }] : List TrialCtx)
      | some (seed, c') =>
        ([{ peerIk := serializedIk (DY.DiffieHellman.dhPk (randTerm 0 32)),
            myIk := serializedIk (DY.DiffieHellman.dhPk (randTerm 5 32)),
            extra := [keys0.rk, keys0.ck, keys0.pqr, c0.chainKey, c'.chainKey] ++
              skippedSeeds c0 msg0.counter,
            ownSalts := ((DY.Spqr.spqrRecv (DY.Spqr.spqrInit keys0.pqr DY.Libsignal.TripleRatchet.spqrB2A)
              msg0.pqRatchet (preKeySpqrIndex p0)).map Prod.snd).toList,
            seed? := some seed }] : List TrialCtx)).map (shiftTrialCtx L₀ Δ)
    cases consumeMessageKey c0 msg0.counter with
    | none =>
      simp only [Option.map_none, List.map_cons, List.map_nil, shiftTrialCtx, ← hpeerIk, ← hmyIk]; rfl
    | some sc =>
      obtain ⟨seed, c'⟩ := sc
      simp only [Option.map_some, List.map_cons, List.map_nil, shiftTrialCtx]
      have hspqr_init : DY.Spqr.spqrInit (shiftTerm L₀ Δ keys0.pqr) DY.Libsignal.TripleRatchet.spqrB2A =
          shiftTerm L₀ Δ (DY.Spqr.spqrInit keys0.pqr DY.Libsignal.TripleRatchet.spqrB2A) := by
        have h1 := (mapRandIdx_spqrInit (shiftIdx L₀ Δ)
          { authKey := keys0.pqr, params := DY.Libsignal.TripleRatchet.spqrB2A }).symm
        change DY.Spqr.spqrInit (shiftTerm L₀ Δ _) (shiftTerm L₀ Δ _) = shiftTerm L₀ Δ _ at h1
        rwa [hspqr_b2a] at h1
      have hspqr_own :
          ((DY.Spqr.spqrRecv (DY.Spqr.spqrInit (shiftTerm L₀ Δ keys0.pqr) DY.Libsignal.TripleRatchet.spqrB2A)
              (shiftTerm (baseLen w.withOpk) (extraDelta w.withOpk) msg0.pqRatchet)
              (preKeySpqrIndex pKg)).map (·.2)).toList =
          (((DY.Spqr.spqrRecv (DY.Spqr.spqrInit keys0.pqr DY.Libsignal.TripleRatchet.spqrB2A)
              msg0.pqRatchet (preKeySpqrIndex p0)).map (·.2)).toList).map (shiftTerm L₀ Δ) := by
        rw [hspqrIdx, hspqr_init]
        have hsr := (mapRandIdx_spqrRecv (shiftIdx L₀ Δ)
          (DY.Spqr.spqrInit keys0.pqr DY.Libsignal.TripleRatchet.spqrB2A) msg0.pqRatchet (preKeySpqrIndex p0)).symm
        change ((DY.Spqr.spqrRecv (mapRandIdx _ _) (mapRandIdx _ _) _).map (·.2)).toList = _
        rw [hsr]
        cases DY.Spqr.spqrRecv (DY.Spqr.spqrInit keys0.pqr DY.Libsignal.TripleRatchet.spqrB2A)
            msg0.pqRatchet (preKeySpqrIndex p0) <;> rfl
      dsimp only [keys0] at hspqr_own
      rw [← shiftTerm_skippedSeeds L₀ Δ c0 msg0.counter]
      simp only [← hpeerIk, ← hmyIk, hspqr_own, shiftRecvChain, List.map_append, List.map_cons,
        List.map_nil]; rfl

theorem trialTermsKg_eq_map_shift (L₀ Δ : Nat) {salts0 : List DY.Bytes} {msg0 : TRSignalMsg}
    {ctx0 : TrialCtx}
    (hsalts_dh : ∀ s ∈ salts0, DhNormalized s)
    (hseed_dh : ∀ sd, ctx0.seed? = some sd → DhNormalized sd)
    (hct_dh : DhNormalized msg0.ciphertext) :
    trialTermsKg (salts0.map (shiftTerm L₀ Δ)) (shiftTRSignalMsg L₀ Δ msg0)
        (shiftTrialCtx L₀ Δ ctx0) =
      (trialTerms salts0 msg0 ctx0).map (shiftTerm L₀ Δ) := by
  unfold trialTermsKg trialTerms
  dsimp only [shiftTrialCtx, shiftTRSignalMsg]
  rw [List.map_append]; congr 1
  cases hsd : ctx0.seed? with
  | none => rfl
  | some seed =>
    have hseed := hseed_dh seed hsd
    simp only [Option.map_some, List.flatMap_map, List.map_flatMap]
    refine List.flatMap_congr fun salt hsalt => ?_
    have hmk_dh := dhNormalized_trMsgKeys (hsalts_dh salt hsalt) hseed
    have hmk := mapRandIdx_trMsgKeys (shiftIdx L₀ Δ) salt seed
    have hck := (congrArg DY.Libsignal.TripleRatchet.MessageKeys.cipherKey hmk).symm
    have hmk_m := (congrArg DY.Libsignal.TripleRatchet.MessageKeys.macKey hmk).symm
    have hiv := (congrArg DY.Libsignal.TripleRatchet.MessageKeys.iv hmk).symm
    have hsym_list :
        (DY.SymEnc.symDec (shiftTerm L₀ Δ (trMsgKeys salt seed).cipherKey)
          (shiftTerm L₀ Δ (trMsgKeys salt seed).iv) (shiftTerm L₀ Δ msg0.ciphertext)).toList =
        (DY.SymEnc.symDec (trMsgKeys salt seed).cipherKey (trMsgKeys salt seed).iv
          msg0.ciphertext).toList.map (shiftTerm L₀ Δ) := by
      rw [(shiftTerm_symDec L₀ Δ hmk_dh.1 hmk_dh.2.2 hct_dh).symm]
      cases DY.SymEnc.symDec (trMsgKeys salt seed).cipherKey (trMsgKeys salt seed).iv
        msg0.ciphertext <;> rfl
    change _ = _
    rw [show (trMsgKeys (shiftTerm L₀ Δ salt) (shiftTerm L₀ Δ seed)).cipherKey =
          shiftTerm L₀ Δ (trMsgKeys salt seed).cipherKey from hck,
      show (trMsgKeys (shiftTerm L₀ Δ salt) (shiftTerm L₀ Δ seed)).macKey =
          shiftTerm L₀ Δ (trMsgKeys salt seed).macKey from hmk_m,
      show (trMsgKeys (shiftTerm L₀ Δ salt) (shiftTerm L₀ Δ seed)).iv =
          shiftTerm L₀ Δ (trMsgKeys salt seed).iv from hiv,
      hsym_list, List.map_append]
    simp only [List.map_cons, List.map_nil]
    congr 1; simp only [List.cons.injEq, true_and, and_true]
    exact (mapRandIdx_computeMac (shiftIdx L₀ Δ) (trMsgKeys salt seed).macKey ctx0.peerIk
      ctx0.myIk msg0.wire).symm

theorem storedRatchetKeysKeygen_eq_map_shift {ks : KeygenSetup} {r0 : ProtocolSetup}
    {tr0 trN : ExecTrace} (msg0 : TRSignalMsg)
    (hA : ks.alice = r0.alice) (hB : ks.bob = r0.bob) (hNe : r0.alice ≠ r0.bob)
    (hnA : ks.nA = 0) (hnB : ks.nB = if r0.withOpk then 1 else 0)
    (hr : ShiftTraceRel (baseLen r0.withOpk) (extraDelta r0.withOpk) tr0 trN) :
    storedRatchetKeysKeygen ks trN
        (shiftTRSignalMsg (baseLen r0.withOpk) (extraDelta r0.withOpk) msg0) =
      (storedRatchetKeys r0 tr0 msg0).map (shiftTerm (baseLen r0.withOpk) (extraDelta r0.withOpk)) := by
  let L₀ := baseLen r0.withOpk; let Δ := extraDelta r0.withOpk
  unfold storedRatchetKeysKeygen storedRatchetKeys
  rw [availableStatesKeygen_eq_map_shift hA hB hNe hnA hnB hr, List.map_append]
  congr 1
  · rw [List.flatMap_map, List.map_flatMap]
    refine List.flatMap_congr fun st _ => ?_
    dsimp only [Function.comp, shiftTRState, shiftDRState]; rw [List.map_map, List.map_map]; rfl
  · rw [hr.lenN_eq]
    refine range_filterMap_shift hr.len0_ge _ _ (shiftTerm L₀ Δ)
      (fun j hj1 hj2 => by rw [hr.trEv_mid j hj1 hj2]) (fun i _ => ?_)
    rw [hr.trEv_eq i]
    cases hev : tr0.getEventAt DY.Libsignal.TripleRatchet.TREvent i with
    | none => rfl
    | some ev =>
      have hev_dh := hr.trEv_dh i ev hev
      cases ev
      case SkippedKeyStored s pk n seed rIdx srcIdx =>
        simp only [Option.map_some, shiftTREvent, shiftTRSignalMsg]
        have hany :
            (((availableStates r0 tr0).map (shiftTRState L₀ Δ)).any fun st =>
              (findRecvChain st.toDRState.recv (shiftTerm L₀ Δ pk)).isSome) =
            ((availableStates r0 tr0).any fun st => (findRecvChain st.toDRState.recv pk).isSome) := by
          rw [List.any_map]
          have hst_dh : ∀ st ∈ availableStates r0 tr0, ∀ c ∈ st.toDRState.recv, DhNormalized c.ratchetKey := by
            intro st hst c hc
            unfold availableStates storedStates at hst
            obtain ⟨ls, hls, rfl⟩ := List.mem_map.mp hst
            obtain ⟨k, _, hk⟩ := List.mem_filterMap.mp hls
            cases hget : tr0.getLocalStateAt TRState k with
            | none => rw [hget] at hk; cases hk
            | some ls' =>
              rw [hget] at hk; injection hk with h; subst h
              exact ((hr.trSt_dh k ls' hget).2.2.2.2.2.2.2 c hc).1
          have hcongr : ∀ (l : List TRState),
              (∀ st ∈ l, ∀ c ∈ st.toDRState.recv, DhNormalized c.ratchetKey) →
              l.any ((fun st : TRState => (findRecvChain st.toDRState.recv (shiftTerm L₀ Δ pk)).isSome) ∘
                shiftTRState L₀ Δ) =
              l.any (fun st => (findRecvChain st.toDRState.recv pk).isSome) := by
            intro l hl; induction l with
            | nil => rfl
            | cons a as ih =>
              simp only [List.any_cons, Function.comp, shiftTRState, shiftDRState,
                (shiftTerm_findRecvChain L₀ Δ (hl a List.mem_cons_self) hev_dh.2.1).symm,
                Option.isSome_map, ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))]
          exact hcongr (availableStates r0 tr0) hst_dh
        rw [hany]
        by_cases hcond : ((availableStates r0 tr0).any fun st => (findRecvChain st.toDRState.recv pk).isSome) = true ∧ n = msg0.counter
        · simp only [eq_true hcond, ↓reduceIte, Option.map_some, L₀, Δ]
        · simp only [eq_false hcond, ↓reduceIte, Option.map_none]
      all_goals simp only [Option.map_some, shiftTREvent, Option.map_none]

/-! ## 4. Automatic `DhNormalized` & `StrictShiftSafe` of Trial Contexts -/

@[expose] def TrialCtxOk (ctx : TrialCtx) : Prop :=
  DhNormalized ctx.peerIk ∧ StrictShiftSafe ctx.peerIk ∧
  DhNormalized ctx.myIk ∧ StrictShiftSafe ctx.myIk ∧
  (∀ s ∈ ctx.ownSalts, DhNormalized s ∧ StrictShiftSafe s) ∧
  (∀ sd, ctx.seed? = some sd → DhNormalized sd ∧ StrictShiftSafe sd)

theorem dh_and_safe_consumeMessageKey {c c' : RecvChain} {counter : UInt32} {seed : DY.Bytes}
    (hcons : consumeMessageKey c counter = some (seed, c'))
    (hck_dh : DhNormalized c.chainKey) (hck_s : StrictShiftSafe c.chainKey) :
    DhNormalized seed ∧ StrictShiftSafe seed := by
  unfold consumeMessageKey at hcons
  split at hcons; · cases hcons
  split at hcons; · cases hcons
  split at hcons; · cases hcons
  injection hcons with hp; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
  exact ⟨(dhNormalized_kdfCk (dhNormalized_chainKeyAt hck_dh _)).2,
    (strictShiftSafe_kdfCk (strictShiftSafe_chainKeyAt hck_s _)).2⟩

theorem whisperTrials_ok
    {interp' : ExternInterpretation} {r0 : ProtocolSetup} {S0 : OpaqueSymbolSemantics} {g0 : Ghost}
    {L₀ Δ : Nat} {tr0 trN : ExecTrace} {msg0 : TRSignalMsg}
    (hr : ShiftTraceRel L₀ Δ tr0 trN) (hts : TraceShiftSafe L₀ tr0)
    (hrk_dh : DhNormalized msg0.ratchetKey) (hrk_s : StrictShiftSafe msg0.ratchetKey)
    (hpq_dh : DhNormalized msg0.pqRatchet) (hpq_s : StrictShiftSafe msg0.pqRatchet) :
    ∀ ctx ∈ whisperTrials interp' r0 S0 g0 tr0 msg0, TrialCtxOk ctx := by
  intro ctx hctx; unfold whisperTrials at hctx; split at hctx; swap; · cases hctx
  obtain ⟨st, hst, hmem⟩ := List.mem_flatMap.mp hctx
  obtain ⟨hst_dh, hst_s⟩ := availableStates_dh_and_safe hr hts hst
  have hown_ok : ∀ s ∈ ownKeys r0 tr0 st msg0, DhNormalized s ∧ StrictShiftSafe s := by
    intro s hs; unfold ownKeys at hs
    obtain ⟨st', hst'_f, rfl⟩ := List.mem_map.mp hs
    obtain ⟨hst'_dh, hst'_s⟩ := availableStates_dh_and_safe hr hts (List.mem_filter.mp hst'_f).1
    exact ⟨(dhNormalized_spqrRecvKey (x := { st := st'.spqr, msg := msg0.pqRatchet })).mpr
        ⟨hst'_dh.2.2.2.2.2.2.1, hpq_dh⟩,
      fun i ks g => (shiftSafe_spqrRecvKey i ks g (x := { st := st'.spqr, msg := msg0.pqRatchet })).mpr
        ⟨hst'_s.2.2.2.2.2.2.1 i ks g, hpq_s i ks g⟩⟩
  rcases List.mem_append.mp hmem with h1 | h2
  · obtain ⟨c, hc, hctx_eq⟩ := List.mem_map.mp h1
    have hc_ok : DhNormalized c.chainKey ∧ StrictShiftSafe c.chainKey := by
      rcases List.mem_append.mp hc with hcf | hch
      · have hi := (List.mem_filter.mp hcf).1
        exact ⟨(hst_dh.2.2.2.2.2.2.2 c hi).2, (hst_s.2.2.2.2.2.2.2 c hi).2⟩
      · cases hf : findRecvChain st.recv msg0.ratchetKey with
        | some _ => rw [hf] at hch; cases hch
        | none =>
          rw [hf] at hch
          cases hhs : recvHalfStep st.toDRState msg0.ratchetKey with
          | none => rw [hhs] at hch; cases hch
          | some rc =>
            rw [hhs, List.mem_singleton] at hch; subst hch
            unfold recvHalfStep at hhs; split at hhs; · cases hhs
            injection hhs with hrc; subst hrc
            exact ⟨(dhNormalized_createChain hst_dh.2.2.1 hrk_dh hst_dh.2.2.2.1).2,
              (strictShiftSafe_createChain hst_s.2.2.1 hrk_s hst_s.2.2.2.1).2⟩
    cases hcons : consumeMessageKey c msg0.counter with
    | none =>
      rw [hcons] at hctx_eq; dsimp only at hctx_eq; subst hctx_eq
      exact ⟨hst_dh.2.1, hst_s.2.1, hst_dh.1, hst_s.1, (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
    | some sc =>
      obtain ⟨seed, c'⟩ := sc
      rw [hcons] at hctx_eq; dsimp only at hctx_eq; subst hctx_eq
      exact ⟨hst_dh.2.1, hst_s.2.1, hst_dh.1, hst_s.1, hown_ok, fun sd hsd => by
        injection hsd with h; subst h; exact dh_and_safe_consumeMessageKey hcons hc_ok.1 hc_ok.2⟩
  · obtain ⟨i, _, hi⟩ := List.mem_filterMap.mp h2
    cases hev : tr0.getEventAt DY.Libsignal.TripleRatchet.TREvent i with
    | none => rw [hev] at hi; cases hi
    | some ev =>
      have hev_dh := hr.trEv_dh i ev hev; have hev_s := hts.trEv_safe i ev hev
      rw [hev] at hi
      cases ev
      case SkippedKeyStored s pk n seed rIdx srcIdx =>
        dsimp only at hi
        by_cases hcond : (findRecvChain st.recv pk).isSome = true ∧
            gamma interp' S0 g0 pk = gamma interp' S0 g0 msg0.ratchetKey ∧ n = msg0.counter
        · simp only [eq_true hcond, ↓reduceIte, Option.some.injEq] at hi; subst hi
          refine ⟨hst_dh.2.1, hst_s.2.1, hst_dh.1, hst_s.1, fun x hx => ?_, fun sd hsd => ?_⟩
          · by_cases hsi : st.sessionInfo s.me = s
            · simp only [eq_true hsi, ↓reduceIte] at hx; exact hown_ok x hx
            · simp only [eq_false hsi, ↓reduceIte] at hx; cases hx
          · injection hsd with h; subst h; exact ⟨hev_dh.2.2, hev_s.2.2⟩
        · simp only [eq_false hcond, ↓reduceIte] at hi; cases hi
      all_goals cases hi

theorem bobTrials_ok
    {r0 : ProtocolSetup} {tr0 : ExecTrace} {p0 : PreKeyFields} {x0 : PreKeyRep} {msg0 : TRSignalMsg}
    (hNe : r0.alice ≠ r0.bob)
    (hek_dh : DhNormalized x0.ek) (hek_s : StrictShiftSafe x0.ek)
    (hct_dh : DhNormalized x0.ct) (hct_s : StrictShiftSafe x0.ct)
    (hrk_dh : DhNormalized msg0.ratchetKey) (hrk_s : StrictShiftSafe msg0.ratchetKey)
    (hpq_dh : DhNormalized msg0.pqRatchet) (hpq_s : StrictShiftSafe msg0.pqRatchet) :
    ∀ ctx ∈ bobTrials r0 tr0 p0 x0 msg0, TrialCtxOk ctx := by
  obtain ⟨hikA, hikB, hikBPub, hspk, hpqsk, hs6⟩ := setup_terms_eq hNe
  have hs_0 : StrictShiftSafe (randTerm 0 32) := strictShiftSafe_randTerm (by decide)
  have hs_5 : StrictShiftSafe (randTerm 5 32) := strictShiftSafe_randTerm (by decide)
  have hs_10 : StrictShiftSafe (randTerm 10 32) := strictShiftSafe_randTerm (by decide)
  have hikA_dh : DhNormalized r0.ikAPubTerm := by rw [hikA]; exact dhNormalized_dhPk.mpr (dhNormalized_randTerm 0 32)
  have hikA_s : StrictShiftSafe r0.ikAPubTerm := by rw [hikA]; exact strictShiftSafe_dhPk.mpr hs_0
  have hikBPub_dh : DhNormalized r0.ikBPubTerm := by rw [hikBPub]; exact dhNormalized_dhPk.mpr (dhNormalized_randTerm 5 32)
  have hikBPub_s : StrictShiftSafe r0.ikBPubTerm := by rw [hikBPub]; exact strictShiftSafe_dhPk.mpr hs_5
  intro ctx hctx; unfold bobTrials at hctx
  split at hctx; · cases hctx
  next opk hopk =>
    dsimp only at hctx; split at hctx; · cases hctx
    have hopk_ok : ∀ s, opk = some s → DhNormalized s ∧ StrictShiftSafe s := by
      intro s hs; subst hs
      cases hpid : p0.preKeyId with
      | none => rw [hpid] at hopk; cases hopk
      | some id =>
        rw [hpid] at hopk; dsimp only at hopk
        by_cases hw_id : (r0.withOpk && id == r0.opkId) = true
        · simp only [eq_true hw_id, ↓reduceIte, Option.some.injEq] at hopk; subst hopk
          rw [hs6 ((Bool.and_eq_true _ _).mp hw_id).1]
          exact ⟨dhNormalized_randTerm 22 32, strictShiftSafe_randTerm (by decide)⟩
        · simp only [eq_false hw_id, ↓reduceIte] at hopk; cases hopk
    have hss_ok :
        let ss := (DY.Libsignal.PQXDH.errToOption (DY.PQKem.kemDecap r0.pqskSecTerm x0.ct)).getD
          (DY.PQKem.kemRejKey r0.pqskSecTerm x0.ct)
        DhNormalized ss ∧ StrictShiftSafe ss := by
      cases hkd : DY.PQKem.kemDecap r0.pqskSecTerm x0.ct with
      | none =>
        simp only [DY.Libsignal.PQXDH.errToOption, Option.getD_none, hpqsk]
        exact ⟨(dhNormalized_kemRej (x := { sk := randTerm 16 64, cipher := x0.ct })).mpr
            ⟨dhNormalized_randTerm 16 64, hct_dh⟩, strictShiftSafe_kemRej_16 hct_s⟩
      | some ss =>
        simp only [DY.Libsignal.PQXDH.errToOption, Option.getD_some]
        refine ⟨?_, strictShiftSafe_kemDecap hkd hct_s⟩
        dsimp only [DY.PQKem.kemDecap, DY.PQKem.instCanPQKemBytes] at hkd
        cases hv : x0.ct.view? DY.PQKem.Encap.SubF with
        | none => rw [hv] at hkd; cases hkd
        | some e =>
          rw [hv] at hkd; dsimp only at hkd
          have hpk := DY.Bytes.pack_view? DY.PQKem.Encap.SubF x0.ct
          rw [hv] at hpk; rw [← hpk, dhNormalized_kemEncap] at hct_dh
          cases hv2 : e.pk.view? DY.PQKem.Pk.SubF with
          | none => rw [hv2] at hkd; cases hkd
          | some p =>
            rw [hv2] at hkd; dsimp only at hkd; split at hkd
            · injection hkd with hss_eq; subst hss_eq
              exact (dhNormalized_kemSS (x := { pk := e.pk, entropy := e.entropy })).mpr hct_dh
            · cases hkd
    have hikm_dh := dhNormalized_pqxdhIkm
      (dhNormalized_agree hikA_dh (hspk ▸ dhNormalized_randTerm 10 32))
      (dhNormalized_agree hek_dh (hikB ▸ dhNormalized_randTerm 5 32))
      (dhNormalized_agree hek_dh (hspk ▸ dhNormalized_randTerm 10 32))
      (fun d hd => by
        obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.mp hd
        exact dhNormalized_agree hek_dh (hopk_ok s hs).1) hss_ok.1
    have hikm_s := strictShiftSafe_pqxdhIkm
      (strictShiftSafe_agree hikA_s (hspk ▸ hs_10))
      (strictShiftSafe_agree hek_s (hikB ▸ hs_5))
      (strictShiftSafe_agree hek_s (hspk ▸ hs_10))
      (fun d hd => by
        obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.mp hd
        exact strictShiftSafe_agree hek_s (hopk_ok s hs).2) hss_ok.2
    have hkeys_dh := dhNormalized_pqxdhKdf hikm_dh
    have hkeys_s := strictShiftSafe_pqxdhKdf hikm_s
    let keys := pqxdhKdf (pqxdhIkm (agree r0.ikAPubTerm r0.spkSecTerm)
      (agree x0.ek r0.ikBSecTerm) (agree x0.ek r0.spkSecTerm) (opk.map (agree x0.ek ·))
      ((DY.Libsignal.PQXDH.errToOption (DY.PQKem.kemDecap r0.pqskSecTerm x0.ct)).getD
        (DY.PQKem.kemRejKey r0.pqskSecTerm x0.ct)))
    let c : RecvChain :=
      { ratchetKey := msg0.ratchetKey, chainKey := (createChain keys.rk msg0.ratchetKey r0.spkSecTerm).2,
        index := 0, rIdx := 2 }
    have hck_dh := (dhNormalized_createChain hkeys_dh.1 hrk_dh (hspk ▸ dhNormalized_randTerm 10 32)).2
    have hck_s := (strictShiftSafe_createChain hkeys_s.1 hrk_s (hspk ▸ hs_10)).2
    cases hcons : consumeMessageKey c msg0.counter with
    | none =>
      rw [hcons, List.mem_singleton] at hctx; subst hctx
      exact ⟨dhNormalized_serializedIk hikA_dh, strictShiftSafe_serializedIk hikA_s,
        dhNormalized_serializedIk hikBPub_dh, strictShiftSafe_serializedIk hikBPub_s,
        (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
    | some sc =>
      obtain ⟨seed, c'⟩ := sc
      rw [hcons, List.mem_singleton] at hctx; subst hctx
      refine ⟨dhNormalized_serializedIk hikA_dh, strictShiftSafe_serializedIk hikA_s,
        dhNormalized_serializedIk hikBPub_dh, strictShiftSafe_serializedIk hikBPub_s, ?_, ?_⟩
      · intro k hk
        obtain ⟨r, hr_recv, rfl⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp hk)
        have hinit_dh := (dhNormalized_spqrInit
          (x := { authKey := keys.pqr, params := DY.Libsignal.TripleRatchet.spqrB2A })).mpr
          ⟨hkeys_dh.2.2, dhNormalized_lit _⟩
        have hinit_s := strictShiftSafe_spqrInit (p := DY.Libsignal.TripleRatchet.spqrB2A)
          hkeys_s.2.2 (strictShiftSafe_lit _)
        exact ⟨(dhNormalized_spqrRecv hinit_dh hpq_dh hr_recv).2,
          (strictShiftSafe_spqrRecv hinit_s hpq_s hr_recv).2⟩
      · intro sd hsd; injection hsd with h; subst h
        exact dh_and_safe_consumeMessageKey hcons hck_dh hck_s

/-! ## 5. Black-Box `KyberMismatchOnKeygen` & `MacTagForgeryOrCollisionKg` Lifts -/

/-- **Black-Box `KyberMismatchOnKeygen` Refutation:**
Lifts ANY legacy `¬ KyberMismatchOn interp' r0 (bridgeSem interp ks) g0 p0 x0` directly onto
`¬ KyberMismatchOnKeygen` for `pKg.kyberPreKeyId = some 1#32` and `shiftPreKeyRep L₀ Δ x0`. -/
theorem not_kyberMismatchOnKeygen_of_shift
    {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation} {ks : KeygenSetup} {w : PQXDHSpqrSetup}
    {kb : KeygenBoot Rel ks} {g0 : Ghost} {pKg p0 : PreKeyFields} {x0 : PreKeyRep}
    (hc : ExternContractsHoldKeygen interp)
    (hreal : RealPrimsMatchKg interp)
    (hPub : KeygenPublicMatches interp ks (realOpaqueSem interp) kb)
    (hcompat : KeygenCompatLegacy ks w kb.rawDirA kb.rawDirB)
    (hgs0 : GhostAndSemMatchSetup
      (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
      (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w)
      (bridgeSem interp ks) g0)
    (hkpk : pKg.kyberPreKeyId = some 1#32)
    (hct_eq : pKg.kyberCiphertext = p0.kyberCiphertext)
    (hdh_ct : DhNormalized x0.ct) (hs_ct : StrictShiftSafe x0.ct)
    (hNoKyber0 : ¬ KyberMismatchOn
      (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
      (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w)
      (bridgeSem interp ks) g0 p0 x0) :
    ¬ KyberMismatchOnKeygen interp CryptoGames.MLKEM.kyber1024KeyPair ks
        (realOpaqueSem interp)
        (shiftGhost ks (baseLen w.withOpk) (extraDelta w.withOpk) g0) pKg
        (shiftPreKeyRep (baseLen w.withOpk) (extraDelta w.withOpk) x0) := by
  set interp' := patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)
  let r0 := compRecordsReal interp' w
  let L₀ := baseLen w.withOpk; let Δ := extraDelta w.withOpk
  have hL0 : 18 ≤ L₀ := by dsimp only [L₀, baseLen]; cases w.withOpk <;> decide
  have hNe : r0.alice ≠ r0.bob := by simp [r0, compRecordsReal]
  obtain ⟨_, _, _, hs4, _⟩ := setupSecret_eq r0 hNe
  obtain ⟨_, _, hp6⟩ := setupPublic_eq r0 hNe
  have hpqpk : r0.pqpkPubTerm = DY.PQKem.kemPk (randTerm 16 64) := by
    unfold ProtocolSetup.pqpkPubTerm; rw [hp6, hs4]
  have hbp := extractBobPub_of_partyPublicMatches hc hcompat hPub.2
  have h16 : g0.σ 16 64 = fillFresh 16 64 := (g0_11_16_17_nc hgs0).2.1
  have hr0_pk : r0.opaqueBytes r0.pqpkPubTerm =
      (CryptoGames.MLKEM.kyber1024KeyPair (keygenLrKyberSeed ks.coinsB)).1 := by
    rw [← hgs0.2.1 r0.pqpkPubTerm (List.mem_cons_of_mem _ List.mem_cons_self), hpqpk]
    have hgam_pk : gamma interp' (bridgeSem interp ks) g0 (DY.PQKem.kemPk (randTerm 16 64)) =
        (bridgeSem interp ks).kemPk (g0.σ 16 64) := by
      unfold gamma gamma'
      change ((({ sk := randTerm 16 64 } : DY.PQKem.Pk.SubF DY.Bytes).pack).rec
        (DY.Libsignal.Composed.Refinement.concretizeAll interp' (bridgeSem interp ks) g0)).bytes = _
      rw [DY.Bytes.rec_eq (DY.Libsignal.Composed.Refinement.concretizeKemPk (bridgeSem interp ks))]
      dsimp only [DY.Libsignal.Composed.Refinement.concretizeKemPk,
        DY.Libsignal.Composed.Refinement.opaqueNode]
      congr 1
      change ((({ timestamp := 16, size := 64 } : DY.Random.Random DY.Bytes).pack).rec
        (DY.Libsignal.Composed.Refinement.concretizeAll interp' (bridgeSem interp ks) g0)).bytes = _
      rw [DY.Bytes.rec_eq (DY.Libsignal.Composed.Refinement.concretizeRandom g0)]; rfl
    rw [hgam_pk, h16]; simp [bridgeSem, realKemPk]
  rintro ⟨kid, pqskTerm, seed, eTerm, ct, ss, hkid, hpqsk, hseed, hxct, helen, hpkct, henc, hdec⟩
  rw [hkpk] at hkid; injection hkid with hkid; subst hkid
  simp only [bobPqskTerm?, ↓reduceIte, Option.some.injEq] at hpqsk; subst hpqsk
  simp only [keygenKyberSeed?, ↓reduceIte, Option.some.injEq] at hseed; subst hseed
  have hxct0 : x0.ct = (DY.PQKem.kemEncap (DY.PQKem.kemPk (randTerm 16 64)) (unshiftTerm L₀ Δ eTerm)).1 := by
    have hu := congrArg (unshiftTerm L₀ Δ) hxct
    dsimp only [shiftPreKeyRep] at hu
    rw [unshiftTerm_shiftTerm L₀ Δ hdh_ct] at hu
    have hu16 : unshiftIdx L₀ Δ 16 = 16 := by unfold unshiftIdx; simp [show (16 : Nat) < L₀ by omega]
    unfold unshiftTerm at hu; dsimp only [DY.PQKem.kemEncap] at hu ⊢
    rwa [mapRandIdx_kemEncap _ { pk := DY.PQKem.kemPk (randTerm 16 64), entropy := eTerm },
      mapRandIdx_kemPk, mapRandIdx_randTerm, hu16] at hu
  let e0 := unshiftTerm L₀ Δ eTerm
  have heTerm_eq : eTerm = shiftTerm L₀ Δ e0 := by
    have hs := congrArg (shiftTerm L₀ Δ) hxct0
    dsimp only [shiftPreKeyRep] at hxct; rw [hxct] at hs
    refine (kemEncap_fst_inj (p₁ := DY.PQKem.kemPk (randTerm 16 64))
      (p₂ := DY.PQKem.kemPk (randTerm 16 64)) ?_).2
    unfold shiftTerm at hs; dsimp only [DY.PQKem.kemEncap] at hs ⊢
    rwa [mapRandIdx_kemEncap _ { pk := DY.PQKem.kemPk (randTerm 16 64), entropy := e0 },
      mapRandIdx_kemPk, mapRandIdx_randTerm, shiftIdx_of_lt (by omega : 16 < L₀)] at hs
  have hgam_e : gamma interp (realOpaqueSem interp) (shiftGhost ks L₀ Δ g0) eTerm =
      gamma interp' (bridgeSem interp ks) g0 e0 :=
    heTerm_eq ▸ gamma_shift_eq_nc hc hgs0
      (dhNormalized_of_kemEncap_fst (hxct0 ▸ hdh_ct)) (strictShiftSafe_of_kemEncap_fst (hxct0 ▸ hs_ct))
  rw [hgam_e] at helen henc
  have henc' : kyberEncapsBytes interp' r0 (gamma interp' (bridgeSem interp ks) g0 e0) = some (ct, ss) := by
    unfold kyberEncapsBytes; rw [hr0_pk]; dsimp only [interp']
    rw [patchInterpForKeygen_of_ne (by decide : kyberEncapsSymbol ≠ kyberDecapsSymbol)]; exact henc
  have hct_len : ct.length = 1568 := by
    set pkVec : List.Vector (BitVec 8) 1568 :=
      ⟨(CryptoGames.MLKEM.kyber1024KeyPair (keygenLrKyberSeed ks.coinsB)).1, realKemPk_length _⟩
    set eVec : List.Vector (BitVec 8) 32 := ⟨gamma interp' (bridgeSem interp ks) g0 e0, helen⟩
    have hrealEnc := hreal.2.2.2.2.2.1 pkVec eVec
    dsimp only [DY.Libsignal.Composed.Refinement.Keygen.realCliHooksKg, pkVec, eVec,
      List.Vector.toList] at hrealEnc
    rw [hrealEnc, Option.map_some, Option.some.injEq] at henc
    obtain ⟨hct_val, _⟩ := Prod.mk.inj henc
    rw [← hct_val, List.length_take, List.length_append, List.Vector.length_val,
      List.Vector.length_val]; omega
  have hdec' : kyberDecapsBytes interp' r0 ct ≠ some ss := by
    unfold kyberDecapsBytes
    change patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB) kyberDecapsSymbol
      [w.kyberSec.drop 1, ct] ≠ some ss
    unfold patchInterpForKeygen
    simp only [↓reduceIte, hct_len, ne_eq, not_true_eq_false, and_false]
    rwa [← hbp.hkyberSk]
  exact hNoKyber0 ⟨e0, ct, ss, hpqpk ▸ hxct0, helen, hct_eq ▸ hpkct, henc', hdec'⟩

/-- **Black-Box `MacTagForgeryOrCollisionKg` Refutation:**
Lifts ANY legacy `¬ MacTagForgeryOrCollision` (both `UnknownSeedMacGuess` and
`TruncatedMacSeedCollision`, including Subcase 2b `computeMac` inversion via `unshiftTerm`)
directly onto `¬ MacTagForgeryOrCollisionKg`! -/
theorem not_macTagForgeryOrCollisionKg_of_shift
    {interp : ExternInterpretation} {ks : KeygenSetup} {w : PQXDHSpqrSetup}
    {g0 : Ghost} {tr0 trN : ExecTrace} {salts0 : List DY.Bytes} {msg0 : TRSignalMsg}
    {ctxs0 : List TrialCtx}
    (hc : ExternContractsHoldKeygen interp)
    (hgs0 : GhostAndSemMatchSetup
      (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
      (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w)
      (bridgeSem interp ks) g0)
    (hr : ShiftTraceRel (baseLen w.withOpk) (extraDelta w.withOpk) tr0 trN)
    (hw_dh : DhNormalized msg0.wire) (hw_s : StrictShiftSafe msg0.wire)
    (hm_dh : DhNormalized msg0.mac) (hm_s : StrictShiftSafe msg0.mac)
    (hsalts_ok : ∀ s ∈ salts0, DhNormalized s ∧ StrictShiftSafe s)
    (hctxs_ok : ∀ ctx ∈ ctxs0, TrialCtxOk ctx)
    (hNoMac0 : ¬ MacTagForgeryOrCollision
      (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
      (bridgeSem interp ks) g0 (fun u => u.AttackerKnows tr0) salts0 msg0 ctxs0) :
    ¬ MacTagForgeryOrCollisionKg interp (realOpaqueSem interp)
        (shiftGhost ks (baseLen w.withOpk) (extraDelta w.withOpk) g0)
        (fun u => u.AttackerKnows trN)
        (salts0.map (shiftTerm (baseLen w.withOpk) (extraDelta w.withOpk)))
        (shiftTRSignalMsg (baseLen w.withOpk) (extraDelta w.withOpk) msg0)
        (ctxs0.map (shiftTrialCtx (baseLen w.withOpk) (extraDelta w.withOpk))) := by
  let interp' := patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)
  let L₀ := baseLen w.withOpk; let Δ := extraDelta w.withOpk
  let gN := shiftGhost ks L₀ Δ g0
  have hgam_mac := gamma_shift_eq_nc hc hgs0 hm_dh hm_s
  have hgam_wire := gamma_shift_eq_nc hc hgs0 hw_dh hw_s
  have hgam_trmk : ∀ {s sd : DY.Bytes}, DhNormalized s → StrictShiftSafe s →
      DhNormalized sd → StrictShiftSafe sd →
      (gamma interp (realOpaqueSem interp) gN (trMsgKeys (shiftTerm L₀ Δ s) (shiftTerm L₀ Δ sd)).cipherKey =
         gamma interp' (bridgeSem interp ks) g0 (trMsgKeys s sd).cipherKey) ∧
      (gamma interp (realOpaqueSem interp) gN (trMsgKeys (shiftTerm L₀ Δ s) (shiftTerm L₀ Δ sd)).macKey =
         gamma interp' (bridgeSem interp ks) g0 (trMsgKeys s sd).macKey) ∧
      (gamma interp (realOpaqueSem interp) gN (trMsgKeys (shiftTerm L₀ Δ s) (shiftTerm L₀ Δ sd)).iv =
         gamma interp' (bridgeSem interp ks) g0 (trMsgKeys s sd).iv) := by
    intro s sd hsd_1 hss_1 hsd_2 hss_2
    have hmk := mapRandIdx_trMsgKeys (shiftIdx L₀ Δ) s sd
    have hdh := dhNormalized_trMsgKeys hsd_1 hsd_2
    have hss := strictShiftSafe_trMsgKeys hss_1 hss_2
    exact ⟨by rw [show (trMsgKeys (shiftTerm L₀ Δ s) (shiftTerm L₀ Δ sd)).cipherKey = _ from
                (congrArg DY.Libsignal.TripleRatchet.MessageKeys.cipherKey hmk).symm]
              exact gamma_shift_eq_nc hc hgs0 hdh.1 hss.1,
      by rw [show (trMsgKeys (shiftTerm L₀ Δ s) (shiftTerm L₀ Δ sd)).macKey = _ from
              (congrArg DY.Libsignal.TripleRatchet.MessageKeys.macKey hmk).symm]
         exact gamma_shift_eq_nc hc hgs0 hdh.2.1 hss.2.1,
      by rw [show (trMsgKeys (shiftTerm L₀ Δ s) (shiftTerm L₀ Δ sd)).iv = _ from
              (congrArg DY.Libsignal.TripleRatchet.MessageKeys.iv hmk).symm]
         exact gamma_shift_eq_nc hc hgs0 hdh.2.2 hss.2.2⟩
  have hgam_cmac : ∀ {s sd p q : DY.Bytes},
      DhNormalized s → StrictShiftSafe s → DhNormalized sd → StrictShiftSafe sd →
      DhNormalized p → StrictShiftSafe p → DhNormalized q → StrictShiftSafe q →
      gamma interp (realOpaqueSem interp) gN
          (computeMac (trMsgKeys (shiftTerm L₀ Δ s) (shiftTerm L₀ Δ sd)).macKey
            (shiftTerm L₀ Δ p) (shiftTerm L₀ Δ q) (shiftTerm L₀ Δ msg0.wire)) =
        gamma interp' (bridgeSem interp ks) g0
          (computeMac (trMsgKeys s sd).macKey p q msg0.wire) := by
    intro s sd p q hs_d hs_s hsd_d hsd_s hp_d hp_s hq_d hq_s
    have hmk := (congrArg DY.Libsignal.TripleRatchet.MessageKeys.macKey
      (mapRandIdx_trMsgKeys (shiftIdx L₀ Δ) s sd)).symm
    have hcm := (mapRandIdx_computeMac (shiftIdx L₀ Δ) (trMsgKeys s sd).macKey p q msg0.wire).symm
    rw [show (trMsgKeys (shiftTerm L₀ Δ s) (shiftTerm L₀ Δ sd)).macKey =
          shiftTerm L₀ Δ (trMsgKeys s sd).macKey from hmk,
      show computeMac (shiftTerm L₀ Δ (trMsgKeys s sd).macKey)
          (shiftTerm L₀ Δ p) (shiftTerm L₀ Δ q) (shiftTerm L₀ Δ msg0.wire) =
          shiftTerm L₀ Δ (computeMac (trMsgKeys s sd).macKey p q msg0.wire) from hcm]
    exact gamma_shift_eq_nc hc hgs0
      (dhNormalized_computeMac (dhNormalized_trMsgKeys hs_d hsd_d).2.1 hp_d hq_d hw_dh)
      (strictShiftSafe_computeMac (strictShiftSafe_trMsgKeys hs_s hsd_s).2.1 hp_s hq_s hw_s)
  rintro (hGuess | hTrunc)
  · obtain ⟨ctxN, hctxN, seedN, hsdN, kN, hkN, hmac_eq, hnk, hne_hon⟩ := hGuess
    obtain ⟨ctx0, hctx0, rfl⟩ := List.mem_map.mp hctxN
    obtain ⟨hpeer_d, hpeer_s, hmy_d, hmy_s, hown_ok, hsd_ok⟩ := hctxs_ok ctx0 hctx0
    dsimp only [shiftTrialCtx, shiftTRSignalMsg] at hsdN hkN hmac_eq
    obtain ⟨seed0, hsd0, rfl⟩ := Option.map_eq_some_iff.mp hsdN
    obtain ⟨k0, hk0, rfl⟩ := List.mem_map.mp hkN
    obtain ⟨hsd0_d, hsd0_s⟩ := hsd_ok seed0 hsd0; obtain ⟨hk0_d, hk0_s⟩ := hown_ok k0 hk0
    refine hNoMac0 (Or.inl ⟨ctx0, hctx0, seed0, hsd0, k0, hk0, ?_,
      fun hk => hnk (shiftTerm_attackerKnows hr hk), fun salt0 hsalt0 => ?_⟩)
    · rwa [hgam_cmac hk0_d hk0_s hsd0_d hsd0_s hpeer_d hpeer_s hmy_d hmy_s, hgam_mac] at hmac_eq
    · obtain ⟨hs0_d, hs0_s⟩ := hsalts_ok salt0 hsalt0
      have hne := hne_hon (shiftTerm L₀ Δ salt0) (List.mem_map_of_mem hsalt0)
      have ht1 := hgam_trmk hs0_d hs0_s hsd0_d hsd0_s
      have ht2 := hgam_trmk hk0_d hk0_s hsd0_d hsd0_s
      dsimp only at hne; rwa [ht1.1, ht1.2.1, ht1.2.2, ht2.1, ht2.2.1, ht2.2.2] at hne
  · obtain ⟨ctxN, hctxN, seedN, hsdN, kN, hkN, hmac_eq,
      ctx₀N, hctx₀N, seed₀N, hsd₀N, hne_sd, hsub⟩ := hTrunc
    obtain ⟨ctx0, hctx0, rfl⟩ := List.mem_map.mp hctxN
    obtain ⟨hpeer_d, hpeer_s, hmy_d, hmy_s, hown_ok, hsd_ok⟩ := hctxs_ok ctx0 hctx0
    dsimp only [shiftTrialCtx, shiftTRSignalMsg] at hsdN hkN hmac_eq
    obtain ⟨seed0, hsd0, rfl⟩ := Option.map_eq_some_iff.mp hsdN
    obtain ⟨k0, hk0, rfl⟩ := List.mem_map.mp hkN
    obtain ⟨hsd0_d, hsd0_s⟩ := hsd_ok seed0 hsd0; obtain ⟨hk0_d, hk0_s⟩ := hown_ok k0 hk0
    obtain ⟨ctx₀, hctx₀, rfl⟩ := List.mem_map.mp hctx₀N
    obtain ⟨hpeer0_d, hpeer0_s, hmy0_d, hmy0_s, hown0_ok, hsd0_ok⟩ := hctxs_ok ctx₀ hctx₀
    dsimp only [shiftTrialCtx] at hsd₀N
    obtain ⟨seed₀, hsd₀, rfl⟩ := Option.map_eq_some_iff.mp hsd₀N
    obtain ⟨hsd₀_d, hsd₀_s⟩ := hsd0_ok seed₀ hsd₀
    rw [hgam_cmac hk0_d hk0_s hsd0_d hsd0_s hpeer_d hpeer_s hmy_d hmy_s, hgam_mac] at hmac_eq
    rw [gamma_shift_eq_nc hc hgs0 hsd0_d hsd0_s, gamma_shift_eq_nc hc hgs0 hsd₀_d hsd₀_s] at hne_sd
    refine hNoMac0 (Or.inr ⟨ctx0, hctx0, seed0, hsd0, k0, hk0, hmac_eq,
      ctx₀, hctx₀, seed₀, hsd₀, hne_sd, ?_⟩)
    rcases hsub with ⟨salt₀N, hsalt₀N, hmac₀_eq⟩ | ⟨peerIk₀N, myIk₀N, salt₀N, wN, hmac_def, hwN_eq⟩
    · left
      dsimp only [shiftTrialCtx, shiftTRSignalMsg] at hsalt₀N hmac₀_eq
      rw [← List.map_append] at hsalt₀N
      obtain ⟨salt₀, hsalt₀, rfl⟩ := List.mem_map.mp hsalt₀N
      have ⟨hs0_d, hs0_s⟩ : DhNormalized salt₀ ∧ StrictShiftSafe salt₀ :=
        (List.mem_append.mp hsalt₀).elim (hown0_ok salt₀) (hsalts_ok salt₀)
      rw [hgam_cmac hs0_d hs0_s hsd₀_d hsd₀_s hpeer0_d hpeer0_s hmy0_d hmy0_s, hgam_mac] at hmac₀_eq
      exact ⟨salt₀, hsalt₀, hmac₀_eq⟩
    · right
      dsimp only [shiftTRSignalMsg] at hmac_def hwN_eq
      let peerIk₀ := unshiftTerm L₀ Δ peerIk₀N; let myIk₀ := unshiftTerm L₀ Δ myIk₀N
      let salt₀ := unshiftTerm L₀ Δ salt₀N; let w0 := unshiftTerm L₀ Δ wN
      have hmac0 : msg0.mac = computeMac (trMsgKeys salt₀ seed₀).macKey peerIk₀ myIk₀ w0 := by
        have hu := congrArg (unshiftTerm L₀ Δ) hmac_def
        rw [unshiftTerm_shiftTerm L₀ Δ hm_dh] at hu; unfold unshiftTerm at hu
        rw [mapRandIdx_computeMac] at hu
        have hmk_u := congrArg DY.Libsignal.TripleRatchet.MessageKeys.macKey
          (mapRandIdx_trMsgKeys (unshiftIdx L₀ Δ) salt₀N (shiftTerm L₀ Δ seed₀))
        dsimp only at hmk_u; rw [hmk_u] at hu
        change msg0.mac = computeMac (trMsgKeys salt₀ (unshiftTerm L₀ Δ (shiftTerm L₀ Δ seed₀))).macKey
          peerIk₀ myIk₀ w0 at hu
        rwa [unshiftTerm_shiftTerm L₀ Δ hsd₀_d] at hu
      have hwN_is_shift : wN = shiftTerm L₀ Δ w0 := by
        have hs := congrArg (shiftTerm L₀ Δ) hmac0
        rw [hmac_def] at hs; unfold shiftTerm at hs; rw [mapRandIdx_computeMac] at hs
        exact computeMac_wire_inj hs
      exact ⟨peerIk₀, myIk₀, salt₀, w0, hmac0, by
        rw [← gamma_shift_eq_nc hc hgs0 (dhNormalized_of_computeMac_wire (hmac0 ▸ hm_dh))
          (strictShiftSafe_of_computeMac_wire (hmac0 ▸ hm_s)), ← hwN_is_shift, hwN_eq, hgam_wire]⟩

/-! ## 6. Black-Box `RecvCollision`, `BobStart`, `ReselectCollision`, & `ReadCollision` Lifts -/

/-- Parameterized core of `not_recvCollisionOnKeygen_of_shift` taking any memo-collision lift. -/
theorem not_recvCollisionOnKeygen_of_shift_core
    {interp : ExternInterpretation} {ks : KeygenSetup} {w : PQXDHSpqrSetup}
    {rawDirA rawDirB : DirectorySnapshot} {g0 : Ghost} {tr0 trN : ExecTrace}
    {vis0 : List VisEntry} {salts0 : List DY.Bytes} {t0 : DY.Bytes} {msg0 : TRSignalMsg}
    (hc : ExternContractsHoldKeygen interp)
    (hcompat : KeygenCompatLegacy ks w rawDirA rawDirB)
    (hgs0 : GhostAndSemMatchSetup
      (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
      (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w)
      (bridgeSem interp ks) g0)
    (hr : ShiftTraceRel (baseLen w.withOpk) (extraDelta w.withOpk) tr0 trN)
    (hts : TraceShiftSafe (baseLen w.withOpk) tr0)
    (hsalts_ok : ∀ s ∈ salts0, DhNormalized s ∧ StrictShiftSafe s)
    (ht0_dh : DhNormalized t0) (ht0_s : StrictShiftSafe t0)
    (hp0 : parseTrSignalMsg t0 = some msg0)
    (hmac : MacLenOk msg0.mac)
    (hNoRecv0 : ¬ RecvCollisionOn
      (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
      (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w)
      (bridgeSem interp ks) g0 tr0 vis0 salts0 t0)
    (hNoMemoKg :
      (¬ MemoCollisionOn
        (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
        (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w)
        (bridgeSem interp ks) g0 (fun u => u.AttackerKnows tr0) tr0 vis0
        (t0 :: (whisperTrials (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
          (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w)
          (bridgeSem interp ks) g0 tr0 msg0).flatMap (trialTerms salts0 msg0)) []) →
      ¬ MemoCollisionOnKeygen interp ks (realOpaqueSem interp)
        (shiftGhost ks (baseLen w.withOpk) (extraDelta w.withOpk) g0)
        (fun u => u.AttackerKnows trN) trN
        (vis0.map (shiftVisEntry (baseLen w.withOpk) (extraDelta w.withOpk)))
        ((t0 :: (whisperTrials (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
          (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w)
          (bridgeSem interp ks) g0 tr0 msg0).flatMap (trialTerms salts0 msg0)).map
            (shiftTerm (baseLen w.withOpk) (extraDelta w.withOpk))) []) :
    ¬ RecvCollisionOnKeygen interp ks (realOpaqueSem interp)
        (shiftGhost ks (baseLen w.withOpk) (extraDelta w.withOpk) g0) trN
        (vis0.map (shiftVisEntry (baseLen w.withOpk) (extraDelta w.withOpk)))
        (salts0.map (shiftTerm (baseLen w.withOpk) (extraDelta w.withOpk)))
        (shiftTerm (baseLen w.withOpk) (extraDelta w.withOpk) t0) := by
  let L₀ := baseLen w.withOpk; let Δ := extraDelta w.withOpk
  have hpN := shiftTerm_parseTrSignalMsg_of_macLenOk L₀ Δ hp0 hmac
  have hmsg_dh := dhNormalized_parseTrSignalMsg ht0_dh hp0
  have hmsg_s := strictShiftSafe_parseTrSignalMsg hp0 ht0_s
  have htr := whisperTrialsKeygen_eq_map_shift hc hcompat hgs0 hr hts hmsg_dh.2.2.1 hmsg_s.2.2.1
  have hctxs_ok := whisperTrials_ok
    (interp' := patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
    (r0 := compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w)
    (S0 := bridgeSem interp ks) (g0 := g0) hr hts hmsg_dh.2.2.1 hmsg_s.2.2.1
    hmsg_dh.2.2.2.2 hmsg_s.2.2.2.2
  have hnew_eq :
      shiftTerm L₀ Δ t0 ::
        (whisperTrialsKeygen interp ks (realOpaqueSem interp) (shiftGhost ks L₀ Δ g0) trN
          (shiftTRSignalMsg L₀ Δ msg0)).flatMap
          (trialTermsKg (salts0.map (shiftTerm L₀ Δ)) (shiftTRSignalMsg L₀ Δ msg0)) =
      (t0 :: (whisperTrials (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
        (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w)
        (bridgeSem interp ks) g0 tr0 msg0).flatMap (trialTerms salts0 msg0)).map (shiftTerm L₀ Δ) := by
    rw [htr, List.flatMap_map, List.map_cons, List.map_flatMap]; congr 1
    exact List.flatMap_congr fun ctx0 hctx0 => trialTermsKg_eq_map_shift L₀ Δ
      (fun s hs => (hsalts_ok s hs).1)
      (fun sd hsd => ((hctxs_ok ctx0 hctx0).2.2.2.2.2 sd hsd).1) hmsg_dh.2.2.2.1
  unfold RecvCollisionOnKeygen; rw [hpN]
  unfold RecvCollisionOn at hNoRecv0; rw [hp0] at hNoRecv0
  rintro (hMemoKg | hMacKg)
  · rw [hnew_eq] at hMemoKg; exact hNoMemoKg (fun h => hNoRecv0 (Or.inl h)) hMemoKg
  · rw [htr] at hMacKg
    exact not_macTagForgeryOrCollisionKg_of_shift hc hgs0 hr hmsg_dh.1 hmsg_s.1 hmsg_dh.2.1
      hmsg_s.2.1 hsalts_ok hctxs_ok (fun h => hNoRecv0 (Or.inr h)) hMacKg

/-- **Black-Box `RecvCollisionOnKeygen` Refutation:**
Lifts ANY legacy `¬ RecvCollisionOn` directly onto `¬ RecvCollisionOnKeygen`. -/
theorem not_recvCollisionOnKeygen_of_shift
    {interp : ExternInterpretation} {ks : KeygenSetup} {w : PQXDHSpqrSetup}
    {rawDirA rawDirB : DirectorySnapshot} {g0 : Ghost} {tr0 trN : ExecTrace}
    {vis0 : List VisEntry} {salts0 : List DY.Bytes} {t0 : DY.Bytes} {msg0 : TRSignalMsg}
    (hc : ExternContractsHoldKeygen interp)
    (hcompat : KeygenCompatLegacy ks w rawDirA rawDirB)
    (hgs0 : GhostAndSemMatchSetup
      (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
      (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w)
      (bridgeSem interp ks) g0)
    (hpref0 : setupTrace (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w) ≤ tr0)
    (hprefN : setupTraceN ks ≤ trN)
    (hr : ShiftTraceRel (baseLen w.withOpk) (extraDelta w.withOpk) tr0 trN)
    (hts : TraceShiftSafe (baseLen w.withOpk) tr0)
    (hNoPost : ∀ i, baseLen w.withOpk ≤ i → tr0.getLocalStateAt PQXDHState i = none)
    (hsalts_ok : ∀ s ∈ salts0, DhNormalized s ∧ StrictShiftSafe s)
    (ht0_dh : DhNormalized t0) (ht0_s : StrictShiftSafe t0)
    (hp0 : parseTrSignalMsg t0 = some msg0)
    (hmac : MacLenOk msg0.mac)
    (hOkNew : ∀ u ∈ t0 :: (whisperTrials (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
        (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w)
        (bridgeSem interp ks) g0 tr0 msg0).flatMap (trialTerms salts0 msg0),
      ShiftMemoTermOk (baseLen w.withOpk) (extraDelta w.withOpk) u)
    (hOkSends : ∀ u ∈ (vis0.filter (·.kind == .send)).flatMap (·.terms),
      ShiftMemoTermOk (baseLen w.withOpk) (extraDelta w.withOpk) u)
    (hOkSts : ∀ ls ∈ storedStates
      (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w) tr0,
      ∀ r ∈ trStateProxyRoots ls, ShiftMemoTermOk (baseLen w.withOpk) (extraDelta w.withOpk) r)
    (hOkPts : ∀ u ∈ plaintextTerms vis0,
      ShiftMemoTermOk (baseLen w.withOpk) (extraDelta w.withOpk) u)
    (hNoRecv0 : ¬ RecvCollisionOn
      (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
      (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w)
      (bridgeSem interp ks) g0 tr0 vis0 salts0 t0)
    (hExDisj : ExtraLeavesDisjoint
      (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
      (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w)
      (bridgeSem interp ks) g0 tr0 vis0
      (t0 :: (whisperTrials (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
        (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w)
        (bridgeSem interp ks) g0 tr0 msg0).flatMap (trialTerms salts0 msg0))
      (ShiftLiftMemo.shiftExtraLeavesKg ks w.withOpk)) :
    ¬ RecvCollisionOnKeygen interp ks (realOpaqueSem interp)
        (shiftGhost ks (baseLen w.withOpk) (extraDelta w.withOpk) g0) trN
        (vis0.map (shiftVisEntry (baseLen w.withOpk) (extraDelta w.withOpk)))
        (salts0.map (shiftTerm (baseLen w.withOpk) (extraDelta w.withOpk)))
        (shiftTerm (baseLen w.withOpk) (extraDelta w.withOpk) t0) :=
  not_recvCollisionOnKeygen_of_shift_core hc hcompat hgs0 hr hts hsalts_ok ht0_dh ht0_s hp0 hmac
    hNoRecv0 (fun h0 => not_memoCollisionOnKeygen_of_shift (newPts0 := []) hc hcompat hgs0
      hpref0 hprefN hr hNoPost hOkNew hOkSends hOkSts hOkPts h0 hExDisj)

/-- Parameterized core of `not_bobStartCollidesOrImplicitRejectsOnKeygen_of_shift` taking any
memo-collision lift. -/
theorem not_bobStartCollidesOrImplicitRejectsOnKeygen_of_shift_core
    {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation} {ks : KeygenSetup} {w : PQXDHSpqrSetup}
    {kb : KeygenBoot Rel ks} {g0 : Ghost} {tr0 trN : ExecTrace}
    {vis0 : List VisEntry} {salts0 : List DY.Bytes} {pKg p0 : PreKeyFields}
    {x0 : PreKeyRep} {msg0 : TRSignalMsg}
    (hc : ExternContractsHoldKeygen interp)
    (hreal : RealPrimsMatchKg interp)
    (hPub : KeygenPublicMatches interp ks (realOpaqueSem interp) kb)
    (hcompat : KeygenCompatLegacy ks w kb.rawDirA kb.rawDirB)
    (hgs0 : GhostAndSemMatchSetup
      (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
      (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w)
      (bridgeSem interp ks) g0)
    (hr : ShiftTraceRel (baseLen w.withOpk) (extraDelta w.withOpk) tr0 trN)
    (hkpk : pKg.kyberPreKeyId = some 1#32)
    (hopk : (pKg.preKeyId = none ∧ p0.preKeyId = none) ∨
      (w.withOpk = true ∧ pKg.preKeyId = some 1#32 ∧ p0.preKeyId = some w.opkId))
    (hbk : pKg.baseKey.take 33 = p0.baseKey.take 33)
    (hct_eq : pKg.kyberCiphertext = p0.kyberCiphertext)
    (hinner : pKg.inner = p0.inner)
    (hsalts_ok : ∀ s ∈ salts0, DhNormalized s ∧ StrictShiftSafe s)
    (hek_dh : DhNormalized x0.ek) (hek_s : StrictShiftSafe x0.ek)
    (hct_dh : DhNormalized x0.ct) (hct_s : StrictShiftSafe x0.ct)
    (hmsg_dh : DhNormalized x0.msg) (hmsg_s : StrictShiftSafe x0.msg)
    (hp0 : parseTrSignalMsg x0.msg = some msg0)
    (hmac : MacLenOk msg0.mac)
    (hNoBob0 : ¬ BobSessionStartCollidesOrImplicitRejectsOn
      (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
      (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w)
      (bridgeSem interp ks) g0 tr0 vis0 salts0 p0 x0)
    (hNoMemoKg :
      (¬ MemoCollisionOn
        (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
        (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w)
        (bridgeSem interp ks) g0 (fun u => u.AttackerKnows tr0) tr0 vis0
        ([x0.ek, x0.ct, x0.msg] ++
          (bobTrials (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w)
            tr0 p0 x0 msg0).flatMap (trialTerms salts0 msg0)) []) →
      ¬ MemoCollisionOnKeygen interp ks (realOpaqueSem interp)
        (shiftGhost ks (baseLen w.withOpk) (extraDelta w.withOpk) g0)
        (fun u => u.AttackerKnows trN) trN
        (vis0.map (shiftVisEntry (baseLen w.withOpk) (extraDelta w.withOpk)))
        (([x0.ek, x0.ct, x0.msg] ++
          (bobTrials (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w)
            tr0 p0 x0 msg0).flatMap (trialTerms salts0 msg0)).map
              (shiftTerm (baseLen w.withOpk) (extraDelta w.withOpk))) []) :
    ¬ BobSessionStartCollidesOrImplicitRejectsOnKeygen interp CryptoGames.MLKEM.kyber1024KeyPair ks
        (realOpaqueSem interp)
        (shiftGhost ks (baseLen w.withOpk) (extraDelta w.withOpk) g0) trN
        (vis0.map (shiftVisEntry (baseLen w.withOpk) (extraDelta w.withOpk)))
        (salts0.map (shiftTerm (baseLen w.withOpk) (extraDelta w.withOpk))) pKg
        (shiftPreKeyRep (baseLen w.withOpk) (extraDelta w.withOpk) x0) := by
  let L₀ := baseLen w.withOpk; let Δ := extraDelta w.withOpk
  have hpN := shiftTerm_parseTrSignalMsg_of_macLenOk L₀ Δ hp0 hmac
  have hm_dh := dhNormalized_parseTrSignalMsg hmsg_dh hp0
  have hm_s := strictShiftSafe_parseTrSignalMsg hp0 hmsg_s
  have hbt := bobTrialsKeygen_eq_map_shift
    (interp' := patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) (msg0 := msg0)
    hcompat.1 hcompat.2.1 hcompat.2.2.2.2.1 hcompat.2.2.2.2.2.1 hr hkpk hopk hbk hinner hct_dh
  have hctxs_ok := bobTrials_ok
    (r0 := compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w)
    (tr0 := tr0) (p0 := p0) (x0 := x0) (msg0 := msg0) (by simp [compRecordsReal])
    hek_dh hek_s hct_dh hct_s hm_dh.2.2.1 hm_s.2.2.1 hm_dh.2.2.2.2 hm_s.2.2.2.2
  have hnew_eq :
      [(shiftPreKeyRep L₀ Δ x0).ek, (shiftPreKeyRep L₀ Δ x0).ct, (shiftPreKeyRep L₀ Δ x0).msg] ++
        (bobTrialsKeygen ks trN pKg (shiftPreKeyRep L₀ Δ x0) (shiftTRSignalMsg L₀ Δ msg0)).flatMap
          (trialTermsKg (salts0.map (shiftTerm L₀ Δ)) (shiftTRSignalMsg L₀ Δ msg0)) =
      ([x0.ek, x0.ct, x0.msg] ++
        (bobTrials (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w)
          tr0 p0 x0 msg0).flatMap (trialTerms salts0 msg0)).map (shiftTerm L₀ Δ) := by
    rw [hbt, List.map_append, List.flatMap_map, List.map_flatMap]; congr 1
    exact List.flatMap_congr fun ctx0 hctx0 => trialTermsKg_eq_map_shift L₀ Δ
      (fun s hs => (hsalts_ok s hs).1)
      (fun sd hsd => ((hctxs_ok ctx0 hctx0).2.2.2.2.2 sd hsd).1) hm_dh.2.2.2.1
  unfold BobSessionStartCollidesOrImplicitRejectsOnKeygen; dsimp only [shiftPreKeyRep]; rw [hpN]
  unfold BobSessionStartCollidesOrImplicitRejectsOn at hNoBob0; rw [hp0] at hNoBob0
  rintro (hKyberKg | hMemoKg | hMacKg)
  · exact not_kyberMismatchOnKeygen_of_shift hc hreal hPub hcompat hgs0 hkpk hct_eq hct_dh hct_s
      (fun h => hNoBob0 (Or.inl h)) hKyberKg
  · change MemoCollisionOnKeygen _ _ _ _ _ _ _
      ([(shiftPreKeyRep L₀ Δ x0).ek, (shiftPreKeyRep L₀ Δ x0).ct, (shiftPreKeyRep L₀ Δ x0).msg] ++
        (bobTrialsKeygen ks trN pKg (shiftPreKeyRep L₀ Δ x0) (shiftTRSignalMsg L₀ Δ msg0)).flatMap _) [] at hMemoKg
    rw [hnew_eq] at hMemoKg
    exact hNoMemoKg (fun h => hNoBob0 (Or.inr (Or.inl h))) hMemoKg
  · rw [show bobTrialsKeygen ks trN pKg ⟨shiftTerm L₀ Δ x0.ek, shiftTerm L₀ Δ x0.ct,
      shiftTerm L₀ Δ x0.msg⟩ _ = _ from hbt] at hMacKg
    exact not_macTagForgeryOrCollisionKg_of_shift hc hgs0 hr hm_dh.1 hm_s.1 hm_dh.2.1 hm_s.2.1
      hsalts_ok hctxs_ok (fun h => hNoBob0 (Or.inr (Or.inr h))) hMacKg

/-- **Black-Box `BobSessionStartCollidesOrImplicitRejectsOnKeygen` Refutation:**
Lifts ANY legacy `¬ BobSessionStartCollidesOrImplicitRejectsOn` directly onto `cliCompShapeKeygen`! -/
theorem not_bobStartCollidesOrImplicitRejectsOnKeygen_of_shift
    {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation} {ks : KeygenSetup} {w : PQXDHSpqrSetup}
    {kb : KeygenBoot Rel ks} {g0 : Ghost} {tr0 trN : ExecTrace}
    {vis0 : List VisEntry} {salts0 : List DY.Bytes} {pKg p0 : PreKeyFields}
    {x0 : PreKeyRep} {msg0 : TRSignalMsg}
    (hc : ExternContractsHoldKeygen interp)
    (hreal : RealPrimsMatchKg interp)
    (hPub : KeygenPublicMatches interp ks (realOpaqueSem interp) kb)
    (hcompat : KeygenCompatLegacy ks w kb.rawDirA kb.rawDirB)
    (hgs0 : GhostAndSemMatchSetup
      (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
      (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w)
      (bridgeSem interp ks) g0)
    (hpref0 : setupTrace (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w) ≤ tr0)
    (hprefN : setupTraceN ks ≤ trN)
    (hr : ShiftTraceRel (baseLen w.withOpk) (extraDelta w.withOpk) tr0 trN)
    (hNoPost : ∀ i, baseLen w.withOpk ≤ i → tr0.getLocalStateAt PQXDHState i = none)
    (hkpk : pKg.kyberPreKeyId = some 1#32)
    (hopk : (pKg.preKeyId = none ∧ p0.preKeyId = none) ∨
      (w.withOpk = true ∧ pKg.preKeyId = some 1#32 ∧ p0.preKeyId = some w.opkId))
    (hbk : pKg.baseKey.take 33 = p0.baseKey.take 33)
    (hct_eq : pKg.kyberCiphertext = p0.kyberCiphertext)
    (hinner : pKg.inner = p0.inner)
    (hsalts_ok : ∀ s ∈ salts0, DhNormalized s ∧ StrictShiftSafe s)
    (hek_dh : DhNormalized x0.ek) (hek_s : StrictShiftSafe x0.ek)
    (hct_dh : DhNormalized x0.ct) (hct_s : StrictShiftSafe x0.ct)
    (hmsg_dh : DhNormalized x0.msg) (hmsg_s : StrictShiftSafe x0.msg)
    (hp0 : parseTrSignalMsg x0.msg = some msg0)
    (hmac : MacLenOk msg0.mac)
    (hOkNew : ∀ u ∈ [x0.ek, x0.ct, x0.msg] ++
        (bobTrials (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w)
          tr0 p0 x0 msg0).flatMap (trialTerms salts0 msg0),
      ShiftMemoTermOk (baseLen w.withOpk) (extraDelta w.withOpk) u)
    (hOkSends : ∀ u ∈ (vis0.filter (·.kind == .send)).flatMap (·.terms),
      ShiftMemoTermOk (baseLen w.withOpk) (extraDelta w.withOpk) u)
    (hOkSts : ∀ ls ∈ storedStates
      (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w) tr0,
      ∀ r ∈ trStateProxyRoots ls, ShiftMemoTermOk (baseLen w.withOpk) (extraDelta w.withOpk) r)
    (hOkPts : ∀ u ∈ plaintextTerms vis0,
      ShiftMemoTermOk (baseLen w.withOpk) (extraDelta w.withOpk) u)
    (hNoBob0 : ¬ BobSessionStartCollidesOrImplicitRejectsOn
      (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
      (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w)
      (bridgeSem interp ks) g0 tr0 vis0 salts0 p0 x0)
    (hExDisj : ExtraLeavesDisjoint
      (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
      (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w)
      (bridgeSem interp ks) g0 tr0 vis0
      ([x0.ek, x0.ct, x0.msg] ++
        (bobTrials (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w)
          tr0 p0 x0 msg0).flatMap (trialTerms salts0 msg0))
      (ShiftLiftMemo.shiftExtraLeavesKg ks w.withOpk)) :
    ¬ BobSessionStartCollidesOrImplicitRejectsOnKeygen interp CryptoGames.MLKEM.kyber1024KeyPair ks
        (realOpaqueSem interp)
        (shiftGhost ks (baseLen w.withOpk) (extraDelta w.withOpk) g0) trN
        (vis0.map (shiftVisEntry (baseLen w.withOpk) (extraDelta w.withOpk)))
        (salts0.map (shiftTerm (baseLen w.withOpk) (extraDelta w.withOpk))) pKg
        (shiftPreKeyRep (baseLen w.withOpk) (extraDelta w.withOpk) x0) :=
  not_bobStartCollidesOrImplicitRejectsOnKeygen_of_shift_core hc hreal hPub hcompat hgs0 hr
    hkpk hopk hbk hct_eq hinner hsalts_ok hek_dh hek_s hct_dh hct_s hmsg_dh hmsg_s hp0 hmac
    hNoBob0 (fun h0 => not_memoCollisionOnKeygen_of_shift (newPts0 := []) hc hcompat hgs0
      hpref0 hprefN hr hNoPost hOkNew hOkSends hOkSts hOkPts h0 hExDisj)

private theorem storedRatchetKeys_dh_and_safe {L₀ Δ : Nat} {r0 : ProtocolSetup}
    {tr0 trN : ExecTrace} {msg0 : TRSignalMsg}
    (hr : ShiftTraceRel L₀ Δ tr0 trN) (hts : TraceShiftSafe L₀ tr0)
    {rk : DY.Bytes} (hrk : rk ∈ storedRatchetKeys r0 tr0 msg0) :
    DhNormalized rk ∧ StrictShiftSafe rk := by
  unfold storedRatchetKeys at hrk
  rcases List.mem_append.mp hrk with h1 | h2
  · obtain ⟨st, hst, hrk_st⟩ := List.mem_flatMap.mp h1
    obtain ⟨hst_dh, hst_s⟩ := availableStates_dh_and_safe hr hts hst
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hrk_st
    exact ⟨(hst_dh.2.2.2.2.2.2.2 c hc).1, (hst_s.2.2.2.2.2.2.2 c hc).1⟩
  · obtain ⟨i, _, hi⟩ := List.mem_filterMap.mp h2
    cases hev : tr0.getEventAt DY.Libsignal.TripleRatchet.TREvent i with
    | none => rw [hev] at hi; cases hi
    | some ev =>
      have hev_dh := hr.trEv_dh i ev hev; have hev_s := hts.trEv_safe i ev hev
      rw [hev] at hi; cases ev
      case SkippedKeyStored s pk n seed rIdx srcIdx =>
        dsimp only at hi
        by_cases hcond : ((availableStates r0 tr0).any fun st => (findRecvChain st.recv pk).isSome) = true ∧ n = msg0.counter
        · simp only [eq_true hcond, ↓reduceIte, Option.some.injEq] at hi; subst hi
          exact ⟨hev_dh.2.1, hev_s.2.1⟩
        · simp only [eq_false hcond, ↓reduceIte] at hi; cases hi
      all_goals cases hi

/-- **Turnkey `ReselectCollisionOnKeygen` Refutation (Ratchet-Key Injectivity):**
When no distinct `rk ∈ storedRatchetKeys r0 tr0 msg0` shares concrete bytes with `msg0.ratchetKey`,
`ReselectCollisionOnKeygen` is immediately refuted on `shiftTerm L₀ Δ t0`! -/
theorem not_reselectCollisionOnKeygen_of_shift_rk_inj
    {interp : ExternInterpretation} {ks : KeygenSetup} {w : PQXDHSpqrSetup}
    {rawDirA rawDirB : DirectorySnapshot} {g0 : Ghost} {tr0 trN : ExecTrace}
    {visN : List VisEntry} {saltsN : List DY.Bytes} {t0 : DY.Bytes} {msg0 : TRSignalMsg}
    (hc : ExternContractsHoldKeygen interp)
    (hcompat : KeygenCompatLegacy ks w rawDirA rawDirB)
    (hgs0 : GhostAndSemMatchSetup
      (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
      (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w)
      (bridgeSem interp ks) g0)
    (hr : ShiftTraceRel (baseLen w.withOpk) (extraDelta w.withOpk) tr0 trN)
    (hts : TraceShiftSafe (baseLen w.withOpk) tr0)
    (ht0_dh : DhNormalized t0) (ht0_s : StrictShiftSafe t0)
    (hp0 : parseTrSignalMsg t0 = some msg0)
    (hmac : MacLenOk msg0.mac)
    (hrk_inj : ∀ rk ∈ storedRatchetKeys
        (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w) tr0 msg0,
      gamma (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
          (bridgeSem interp ks) g0 rk =
        gamma (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
          (bridgeSem interp ks) g0 msg0.ratchetKey →
      rk = msg0.ratchetKey) :
    ¬ ReselectCollisionOnKeygen interp ks (realOpaqueSem interp)
        (shiftGhost ks (baseLen w.withOpk) (extraDelta w.withOpk) g0) trN visN saltsN
        (shiftTerm (baseLen w.withOpk) (extraDelta w.withOpk) t0) := by
  let r0 := compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w
  let L₀ := baseLen w.withOpk; let Δ := extraDelta w.withOpk
  have hNe : r0.alice ≠ r0.bob := by simp [r0, compRecordsReal]
  have hpN := shiftTerm_parseTrSignalMsg_of_macLenOk L₀ Δ hp0 hmac
  have hm_dh := dhNormalized_parseTrSignalMsg ht0_dh hp0
  have hm_s := strictShiftSafe_parseTrSignalMsg hp0 ht0_s
  rintro ⟨msgN, hparseN, rkN, hrkN, hgam_eq, hne_rk, _, _⟩
  rw [hpN] at hparseN; injection hparseN with hmeq; subst hmeq
  change rkN ∈ storedRatchetKeysKeygen ks trN
    (shiftTRSignalMsg (baseLen r0.withOpk) (extraDelta r0.withOpk) msg0) at hrkN
  rw [storedRatchetKeysKeygen_eq_map_shift msg0 hcompat.1 hcompat.2.1 hNe
    hcompat.2.2.2.2.1 hcompat.2.2.2.2.2.1 hr] at hrkN
  obtain ⟨rk0, hrk0, rfl⟩ := List.mem_map.mp hrkN
  obtain ⟨hrk0_d, hrk0_s⟩ := storedRatchetKeys_dh_and_safe hr hts hrk0
  dsimp only [shiftTRSignalMsg] at hgam_eq hne_rk
  change gamma interp (realOpaqueSem interp) (shiftGhost ks L₀ Δ g0) (shiftTerm L₀ Δ rk0) = _ at hgam_eq
  change shiftTerm L₀ Δ rk0 ≠ _ at hne_rk
  rw [gamma_shift_eq_nc hc hgs0 hrk0_d hrk0_s,
    gamma_shift_eq_nc hc hgs0 hm_dh.2.2.1 hm_s.2.2.1] at hgam_eq
  exact hne_rk (congrArg (shiftTerm L₀ Δ) (hrk_inj rk0 hrk0 hgam_eq))

/-! ## 7. `ReadCollisionKeygen` Refutation (`recvSplits` & No-Recv-Steps) -/

/-- Decidable classifier for `Step` constructors that can ever satisfy `StepReadsCollisionOnKeygen`. -/
@[expose] def isRecvReadStep : Step → Bool
  | .bobStart .. | .messageDecrypt .. | .messageDecryptSkipped .. => true
  | _ => false

/-- Enumerates every `(ss₁, m, ss₂)` split of `ss` where `isRecvReadStep m = true`. -/
@[expose] def recvSplitsAux : List Step → List Step → List (List Step × Step × List Step)
  | _, [] => []
  | acc, s :: rest =>
    (if isRecvReadStep s then [(acc, s, rest)] else []) ++ recvSplitsAux (acc ++ [s]) rest

/-- All `(ss₁, m, ss₂)` splits of `ss` targeting a `.bobStart`/`.messageDecrypt`/`.messageDecryptSkipped`. -/
@[expose] def recvSplits (ss : List Step) : List (List Step × Step × List Step) :=
  recvSplitsAux [] ss

private theorem mem_recvSplitsAux_of_eq :
    ∀ (ss acc ss₁ ss₂ : List Step) (m : Step),
      acc ++ ss = ss₁ ++ m :: ss₂ → acc.length ≤ ss₁.length → isRecvReadStep m = true →
      (ss₁, m, ss₂) ∈ recvSplitsAux acc ss
  | [], acc, ss₁, ss₂, m, heq, hle, _ => by
    have hlen := congrArg List.length heq
    simp only [List.append_nil, List.length_append, List.length_cons] at hlen; omega
  | s :: rest, acc, ss₁, ss₂, m, heq, hle, hrecv => by
    unfold recvSplitsAux; rw [List.mem_append]
    by_cases hlen_eq : acc.length = ss₁.length
    · left
      have hacc_eq : acc = ss₁ := by
        have ht := congrArg (List.take acc.length) heq
        rwa [List.take_left, hlen_eq, List.take_left] at ht
      subst hacc_eq
      injection List.append_cancel_left heq with hms hrest; subst hms; subst hrest
      simp [hrecv]
    · right
      exact mem_recvSplitsAux_of_eq rest (acc ++ [s]) ss₁ ss₂ m
        (by simpa [List.append_assoc] using heq) (by simp; omega) hrecv

theorem mem_recvSplits_of_eq {ss ss₁ ss₂ : List Step} {m : Step}
    (heq : ss = ss₁ ++ m :: ss₂) (hrecv : isRecvReadStep m = true) :
    (ss₁, m, ss₂) ∈ recvSplits ss :=
  mem_recvSplitsAux_of_eq ss [] ss₁ ss₂ m heq (Nat.zero_le _) hrecv

private theorem isRecvReadStep_of_stepReadsCollision {interp : ExternInterpretation}
    {kemKeyGen : HwBytes → HwBytes × HwBytes} {ks : KeygenSetup} {S : OpaqueSymbolSemantics}
    {g : Ghost} {tr : ExecTrace} {vis₁ : List VisEntry} {salts : List DY.Bytes}
    {input : HwBytes} {L₀ Δ : Nat} {m0 : Step}
    (h : StepReadsCollisionOnKeygen interp kemKeyGen ks S g tr vis₁ salts input
      (shiftStep L₀ Δ m0)) : isRecvReadStep m0 = true := by
  cases m0 <;> simp [shiftStep, StepReadsCollisionOnKeygen, isRecvReadStep] at h ⊢

private theorem list_map_eq_append_cons {α β : Type} {f : α → β} {l : List α}
    {bs₁ bs₂ : List β} {b : β} (h : l.map f = bs₁ ++ b :: bs₂) :
    ∃ as₁ a as₂, l = as₁ ++ a :: as₂ ∧ as₁.map f = bs₁ ∧ f a = b ∧ as₂.map f = bs₂ := by
  obtain ⟨as₁, tail, hl, h1, h2⟩ := List.map_eq_append_iff.mp h
  cases tail with
  | nil => simp at h2
  | cons a as₂ =>
    simp only [List.map_cons, List.cons.injEq] at h2; exact ⟨as₁, a, as₂, hl, h1, h2.1, h2.2⟩

/-- Decidable classifier for exit-0 `.run` events in a `CliEventKg` list. -/
@[expose] def isExitZeroRunKg : CliEventKg → Bool
  | .run ev => match ev.exit with | some (0, _) => true | _ => false
  | _ => false

private theorem filter_party_nil_of_inv {pre : List Step}
    (hpre : ∀ s ∈ pre, s.cls = .invisible) :
    List.filter (fun s : Step => s.cls == .party) pre = [] :=
  List.filter_eq_nil_iff.mpr fun x hx => by rw [hpre x hx]; decide

/-- `MatchesEventsAtKeygen` equates the number of `.party` steps in `ss` with the number of
exit-0 `.run` events in `evs`. -/
theorem matchesEventsAtKeygen_party_count {interp : ExternInterpretation}
    {kemKeyGen : HwBytes → HwBytes × HwBytes} {ks : KeygenSetup} {S : OpaqueSymbolSemantics}
    {g : Ghost} :
    ∀ {initIds : Option DY.Libsignal.Composed.Refinement.Keygen.BundlePreKeyIdsKg}
      {bobBk : Option HwBytes} {tr : ExecTrace} {ss : List Step}
      {evs : List CliEventKg} {vis : List VisEntry},
      DY.Libsignal.Composed.Refinement.Keygen.MatchesEventsAtKeygen interp kemKeyGen ks S g
        initIds bobBk tr ss evs vis →
      (ss.filter (fun s => s.cls == .party)).length = (evs.filter isExitZeroRunKg).length
  | _, _, _, _, _, _, .nil hinv => by rw [filter_party_nil_of_inv hinv]; rfl
  | _, _, _, _, _, _, .run1 hpre hrm hrest => by
    obtain ⟨out, hout⟩ := hrm.2.2.2.2.2.1
    simp only [List.filter_append, List.filter_cons, filter_party_nil_of_inv hpre, List.nil_append,
      hrm.1, beq_self_eq_true, ↓reduceIte, List.length_cons, isExitZeroRunKg, hout]
    exact congrArg Nat.succ (matchesEventsAtKeygen_party_count hrest)
  | _, _, _, _, .run ev :: _, _, .run0 hpre hrej hrest => by
    have hnot0 : isExitZeroRunKg (.run ev) = false := by
      unfold isExitZeroRunKg; dsimp only
      cases hx : ev.exit with
      | none => rfl
      | some p =>
        rcases p with ⟨code, out⟩
        cases code with | zero => exact False.elim (hrej out hx) | succ _ => rfl
    simp only [List.filter_append, filter_party_nil_of_inv hpre, List.nil_append, List.filter_cons,
      hnot0, Bool.false_eq_true, ↓reduceIte]
    exact matchesEventsAtKeygen_party_count hrest
  | _, _, _, _, _, _, @DY.Libsignal.Composed.Refinement.Keygen.MatchesEventsAtKeygen.env _ _ _ _ _ _ _ _ pre s _ ev _ _ _ hpre hem hrest => by
    have hnotp : (s.cls == .party) = false := by
      cases ev with
      | leak _ _ | breakDH | breakKEM =>
        simp only [DY.Libsignal.Composed.Refinement.Keygen.EnvMatchesKeygen] at hem
        rw [hem.1]; decide
      | invertDH _ _ | invertKEM _ _ =>
        simp only [DY.Libsignal.Composed.Refinement.Keygen.EnvMatchesKeygen] at hem
        obtain ⟨_, hs, _⟩ := hem; rw [hs]; simp [Step.cls]
      | registerCorrupt _ _ =>
        simp only [DY.Libsignal.Composed.Refinement.Keygen.EnvMatchesKeygen] at hem
    simp only [List.filter_append, filter_party_nil_of_inv hpre, List.nil_append, List.filter_cons,
      hnotp, Bool.false_eq_true, ↓reduceIte, isExitZeroRunKg]
    exact matchesEventsAtKeygen_party_count hrest
  | _, _, _, _, _, _, .clear hrest => by
    simp only [List.filter_cons, isExitZeroRunKg, Bool.false_eq_true, ↓reduceIte]
    exact matchesEventsAtKeygen_party_count hrest

/-- Immediate `¬ ReadCollisionKeygen` when `ss0` has zero `.bobStart`/`.messageDecrypt`/
`.messageDecryptSkipped` steps. -/
theorem not_readCollisionKeygen_of_no_recv_steps
    {interp : ExternInterpretation} {kemKeyGen : HwBytes → HwBytes × HwBytes}
    {ks : KeygenSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {L₀ Δ : Nat} {ss0 : List Step} {evsKg : List CliEventKg}
    (hno : ∀ s ∈ ss0, isRecvReadStep s = false) :
    ¬ ReadCollisionKeygen interp kemKeyGen ks S g (ss0.map (shiftStep L₀ Δ)) evsKg := by
  rintro ⟨_, _, _, ss₁N, ss₂N, mN, _, _, _, hss, _, _, _, hcol⟩
  obtain ⟨_, m0, _, hss0, _, rfl, _⟩ := list_map_eq_append_cons hss
  have h1 := isRecvReadStep_of_stepReadsCollision hcol
  rw [hno m0 (by rw [hss0]; simp)] at h1; cases h1

/-- **Universal `ReadCollisionKeygen` Refutation via `recvSplits`:**
Checks ONLY the concrete `(ss₁0, m0, ss₂0) ∈ recvSplits ss0` splits where `m0` is a receive-read
step, together with the party-count constraint. -/
theorem not_readCollisionKeygen_of_recvSplits
    {interp : ExternInterpretation} {kemKeyGen : HwBytes → HwBytes × HwBytes}
    {ks : KeygenSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {L₀ Δ : Nat} {ss0 : List Step} {evsKg : List CliEventKg}
    (hcheck : ∀ p ∈ recvSplits ss0,
      let (ss₁0, m0, _) := p
      ∀ evs₁ ev evs₂ vis₁N out,
        evsKg = evs₁ ++ .run ev :: evs₂ →
        (∃ peer, ev.cmd = .recv peer) →
        ev.exit = some (0, out) →
        (ss₁0.filter (fun s => s.cls == .party)).length = (evs₁.filter isExitZeroRunKg).length →
        MatchesEventsKeygen interp kemKeyGen ks S g (setupTraceN ks)
          (ss₁0.map (shiftStep L₀ Δ)) evs₁ vis₁N →
        ¬ StepReadsCollisionOnKeygen interp kemKeyGen ks S g
            (runTraceN ks (ss₁0.map (shiftStep L₀ Δ))) vis₁N
            (honestSaltsOfKeygen ks (ss₁0.map (shiftStep L₀ Δ))) ev.input (shiftStep L₀ Δ m0)) :
    ¬ ReadCollisionKeygen interp kemKeyGen ks S g (ss0.map (shiftStep L₀ Δ)) evsKg := by
  rintro ⟨evs₁, ev, evs₂, ss₁N, ss₂N, mN, vis₁N, out, hevs, hss, hcmd, hexit, hmatch, hcol⟩
  obtain ⟨ss₁0, m0, ss₂0, hss0, rfl, rfl, rfl⟩ := list_map_eq_append_cons hss
  have hcnt := matchesEventsAtKeygen_party_count hmatch
  rw [List.filter_map, List.length_map] at hcnt
  have hf_eq : List.filter ((fun s : Step => s.cls == .party) ∘ shiftStep L₀ Δ) ss₁0 =
      List.filter (fun s : Step => s.cls == .party) ss₁0 :=
    List.filter_congr fun s _ => by simp only [Function.comp_apply, shiftStep_cls]
  rw [hf_eq] at hcnt
  exact hcheck (ss₁0, m0, ss₂0) (mem_recvSplits_of_eq hss0 (isRecvReadStep_of_stepReadsCollision hcol))
    evs₁ ev evs₂ vis₁N out hevs hcmd hexit hcnt hmatch hcol

/-- Helper for closing a single `.bobStart` branch in `not_readCollisionKeygen_of_recvSplits`. -/
theorem not_stepReadsCollision_bobStart_of_shift
    {interp : ExternInterpretation} {kemKeyGen : HwBytes → HwBytes × HwBytes}
    {ks : KeygenSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {L₀ Δ : Nat} {tr0 trN : ExecTrace} {vis₁N : List VisEntry} {saltsN : List DY.Bytes}
    {input : HwBytes} {b a : Participant} {kh : DY.Libsignal.PQXDH.BobKeyHandles}
    {regA : Nat} {mh : DY.Libsignal.PQXDH.PreKeyMsgHandles} {pqIdx : Nat} {spqrIdx : UInt32}
    {pKg : PreKeyFields} {x0 : PreKeyRep}
    (hr : ShiftTraceRel L₀ Δ tr0 trN)
    (hpKg : parsePreKeyWire input = some pKg)
    (hek : tr0.getMessageSentAt mh.ek = some x0.ek)
    (hct : tr0.getMessageSentAt mh.ct = some x0.ct)
    (hmsg : tr0.getMessageSentAt mh.msg = some x0.msg)
    (hNoKyber : ¬ KyberMismatchOnKeygen interp kemKeyGen ks S g pKg (shiftPreKeyRep L₀ Δ x0)) :
    ¬ StepReadsCollisionOnKeygen interp kemKeyGen ks S g trN vis₁N saltsN input
        (shiftStep L₀ Δ (.bobStart b a kh regA mh pqIdx spqrIdx)) := by
  rintro ⟨p, ekN, ctN, msgN, hp, hekN, hctN, hmsgN, hkm⟩
  rw [hpKg] at hp; injection hp with hp; subst hp
  dsimp only [shiftStep, shiftPreKeyMsgHandles] at hekN hctN hmsgN
  rw [hr.net_eq mh.ek, hek, Option.map_some, Option.some.injEq] at hekN
  rw [hr.net_eq mh.ct, hct, Option.map_some, Option.some.injEq] at hctN
  rw [hr.net_eq mh.msg, hmsg, Option.map_some, Option.some.injEq] at hmsgN
  subst hekN; subst hctN; subst hmsgN; exact hNoKyber hkm

/-- Helper for closing a single `.messageDecrypt` branch in `not_readCollisionKeygen_of_recvSplits`. -/
theorem not_stepReadsCollision_decrypt_of_shift
    {interp : ExternInterpretation} {kemKeyGen : HwBytes → HwBytes × HwBytes}
    {ks : KeygenSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {L₀ Δ : Nat} {tr0 trN : ExecTrace} {vis₁N : List VisEntry} {saltsN : List DY.Bytes}
    {input : HwBytes} {me : Participant} {stateIdx msgIdx pqIdx : Nat} {spqrIdx : UInt32}
    {t0 : DY.Bytes}
    (hr : ShiftTraceRel L₀ Δ tr0 trN)
    (hmsg : tr0.getMessageSentAt msgIdx = some t0)
    (hNoRecv : ¬ RecvCollisionOnKeygen interp ks S g trN vis₁N saltsN (shiftTerm L₀ Δ t0)) :
    ¬ StepReadsCollisionOnKeygen interp kemKeyGen ks S g trN vis₁N saltsN input
        (shiftStep L₀ Δ (.messageDecrypt me stateIdx msgIdx pqIdx spqrIdx)) := by
  rintro ⟨_, tN, _, htN, hcol⟩
  rw [hr.net_eq msgIdx, hmsg, Option.map_some, Option.some.injEq] at htN
  subst htN; exact hNoRecv hcol

/-- Helper for closing a single `.messageDecryptSkipped` branch in
`not_readCollisionKeygen_of_recvSplits`. -/
theorem not_stepReadsCollision_decryptSkipped_of_shift
    {interp : ExternInterpretation} {kemKeyGen : HwBytes → HwBytes × HwBytes}
    {ks : KeygenSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {L₀ Δ : Nat} {tr0 trN : ExecTrace} {vis₁N : List VisEntry} {saltsN : List DY.Bytes}
    {input : HwBytes} {me : Participant} {stateIdx msgIdx skIdx pqIdx : Nat} {spqrIdx : UInt32}
    {t0 : DY.Bytes}
    (hr : ShiftTraceRel L₀ Δ tr0 trN)
    (hmsg : tr0.getMessageSentAt msgIdx = some t0)
    (hNoRecv : ¬ RecvCollisionOnKeygen interp ks S g trN vis₁N saltsN (shiftTerm L₀ Δ t0)) :
    ¬ StepReadsCollisionOnKeygen interp kemKeyGen ks S g trN vis₁N saltsN input
        (shiftStep L₀ Δ (.messageDecryptSkipped me stateIdx msgIdx skIdx pqIdx spqrIdx)) := by
  rintro ⟨_, tN, _, htN, hcol⟩
  rw [hr.net_eq msgIdx, hmsg, Option.map_some, Option.some.injEq] at htN
  subst htN; exact hNoRecv hcol

end BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftNoCol
