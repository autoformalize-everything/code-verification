/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftSafe
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.TraceRunKit
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ForwardProj
import BugInjection.Proofs.Spec.RealPrims.CryptoEval
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.StepSim
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.StepSimRuns
import Symbolic.Proofs.Swarm.COMPOSED.CompPresPQXDH
import Symbolic.Proofs.Tests.CliNonvacuity.PtNoCollisionBase
import DyLeanLemmas.DY.Trace.Monad

/-!
# Clean-Prefix `+Δ` Shift Lift for `ExplainsKeygen` and `ModelAccepts` (`ShiftLiftExplain`)

Lifts any legacy clean explanation `Explains interp' r0 (bridgeSem interp ks) g0 ss0 vis0 evs0`
onto directory-opaque `ExplainsKeygen` on `(realOpaqueSem interp, shiftGhost ks L₀ Δ g0,
ss0.map (shiftStep L₀ Δ), vis0.map (shiftVisEntry L₀ Δ))`:

1. Automatic `stepsShiftOk_of_matchesEventsAt`, computable `checkBobBaseKeyConsistent`,
   `ghostAndSemMatchKeygenSetup_shiftGhost`, `ghostWFKeygen_shiftGhost`, `recvRep_mem_of_shift`,
   and `preKeyRep_mem_of_shift`;
2. Main lifts `explainsKeygen_of_shift`, `matchesEventsAtKeygen_vis_unique`, and
   `modelAccepts_of_step_shift`.
-/

public section

set_option autoImplicit false
set_option maxRecDepth 400000

namespace BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftExplain

open scoped DY.Libsignal.Composed
open CryptoProofLib.Refinement (ExternInterpretation)
open CryptoVerification.SignalSession (Cmd Inputs Outcome)
open DY (ExecTrace ExecTraceTypes Participant ReachabilityConfig Trace Traceful)
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (CliEvent EnvEvent RunEvent)
open DY.Libsignal.PQXDH
  (BobKeyHandles BundleHandles HandshakeKeys KeyKind PQXDHEvent PQXDHState PreKeyMsgHandles)
open DY.Libsignal.PQXDH.Refinement (PreKeyFields parsePreKeyWire wirePrekeyTag)
open DY.Libsignal.TripleRatchet (KeyComponent TREvent TRSignalMsg TRState parseTrSignalMsg)
open DY.Libsignal.TripleRatchet.Refinement (wireWhisperTag)
open DY.Libsignal.Composed (ComposedEvent)
open DY.Libsignal.Composed.Refinement
  (BundlePreKeyIds BytesMatchEntry DrawsMatch EnvMatches Explains Ghost GhostAndSemMatchSetup
   GhostWF MatchesEventsAt ModelRunWF OpaqueSymbolSemantics OutputsMatch PathFaithfulAt
   PreKeyBundleLayoutMatches PreKeyRecvMatches PreKeyRep ProtocolSetup ReadsFaithfully RunMatches
   RunRejected SendMatches Step StepsWF VisByteLayout VisEntry VisEventKind aliceDraws aliceVis
   bobDoneBaseKeys bobOpkPk bobVis decVis ecKey encDraws encSendEntry exposures gamma gamma'
   inputKind lastSent newIndices newRandoms nextBundleIds pendingPreKey preKeyRepresentationsOn
   pubBytes randTerm received receivedPlaintext recvRepresentationsOn rngEntry runSteps runTrace
   runWrapped sessionBaseKeys setupRandomsAt setupTrace stepIn stepView)
open DY.Libsignal.Composed.Refinement.Cli
  (DirectorySnapshot aliceUuid bobUuid)
open DY.Libsignal.Composed.Refinement.Keygen
  (ActiveBobBaseKeyMatchesKg BundlePreKeyIdsKg BytesMatchEntryKeygen CliEventKg DrawsMatchKeygen
   EnvMatchesKeygen ExplainsKeygen ExternContractsHoldKeygen FreshKyberPreKeyOnKg
   GhostAndSemMatchKeygenSetup GhostWFKeygen KeygenBoot KeygenPublicMatches KeygenSetup
   KeygenSetupWF MatchesEventsAtKeygen MatchesEventsKeygen MatchesSetupPeerKg
   ModelAcceptsTermAfterAttackerSendsKg ModelRunWFN OutputsMatchKeygen PathFaithfulAtKg
   PreKeyBundleLayoutMatchesKg PreKeyRecvMatchesKeygen PreKeyRecvOpkMatchesKeygen PreKeyRepKg
   RealPrimsMatchKg ReadsFaithfullyKeygen RunMatchesKeygen RunRejectedKg SendMatchesKeygen
   bobDoneBaseKeysKg bobDoneLrBaseKeysKg bobOpkTerm? bobPqskTerm? inputKindKg keygenCoinsLen
   keygenIkSec keygenLrKyberNonce keygenLrKyberSeed keygenOpkSec keygenRegId keygenSpkNonce
   nextBobBaseKeyKg nextBundleIdsKg preKeyRepresentationsOnKeygen realKemDecap realOpaqueSem
   recvRepresentationsOnKg runTraceN runWrappedKg setupTraceN)
open Symbolic.BugInjection (PQXDHSpqrSetup fillFresh)
open Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf (compRecordsReal)
open Symbolic.Swarm.CREF.TR (EvE NetE)
open Symbolic.Proofs.Tests.CliNonvacuity.PtNoCollisionBase (runSteps_append)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SetupBridge
  (KeygenCompatLegacy baseLen bridgeSem checkEnvEventClean checkEventsCompat checkEventsCompatAt
   checkRunEventCompat cmdEq_eq_true_iff envEventEq_eq_true_iff extraDelta
   kyber1024KeyPair_snd_length patchInterpForKeygen patchInterpForKeygen_pubBytes
   preKeyWireReencodeIds_sound setupRandomsAtN_eq gamma'_patchInterpForKeygen)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftCore
  (DhNormalized dhNormalized_dhPk dhNormalized_randTerm mapRandIdx_dhPk mapRandIdx_randTerm
   mapRandIdx_view?_rand shiftGhost shiftGhost_addr_shiftTerm shiftGhost_sigma_shiftIdx shiftIdx
   shiftIdx_of_lt shiftTRSignalMsg shiftTerm)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftGamma (gamma_shiftTerm)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftTrace
  (ShiftTraceRel dhNormalized_of_attackerKnows dhNormalized_parseTrSignalMsg shiftBobKeyHandles
   shiftStep shiftStep_cls shiftStep_decryptMsgIdx? shiftStep_party? shiftTraceRel_bobDoneBaseKeys
   shiftTraceRel_setup shiftVisEntry shiftVisLayout shiftTerm_attackerKnows stepView_shiftStep)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftStep
  (IsShiftableStep StepsShiftOk modelRunWFN_of_shift sim_step sim_steps stepsShiftOk_append)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.TraceRunKit
  (bobStart_run_shape getKey_run_cases messageDecryptSkipped_run_shape messageDecrypt_run_shape
   run_bind_some run_getKey_some run_logEvent_eq run_pqGuardTrace_tr_eq run_sendMessage_eq
   stepIn_next_eq stepIn_ok_eq stepIn_ok_exists)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftSafe
  (IsCleanShiftStep MacLenOk StepsNetSafe StrictShiftSafe TraceShiftSafe
   bobDoneBaseKeys_eq_of_ne_bobStart bobDoneBaseKeys_setupTrace bobStart_ok_extract
   messageDecryptSkipped_ok_macLenOk messageDecrypt_ok_macLenOk messageEncrypt_lastSent_macLenOk
   shiftTerm_parseTrSignalMsg_of_macLenOk spqrHeadedKg_shiftTerm stepsNetSafe_append
   stepsNetSafe_cons strictShiftSafe_dhPk strictShiftSafe_parseTrSignalMsg
   strictShiftSafe_randTerm_of_ge18 traceShiftSafe_setup traceShiftSafe_step)

/-! ## 1. Automatic `StepsShiftOk`, `checkBobBaseKeyConsistent`, `Ghost`, and Rep Lifts -/

private theorem run_bind_none_tr {α β : Type} {x : Traceful α} {f : α → Traceful β} {tr : ExecTrace}
    (htr : (x.run tr).2.val = tr)
    (hf : ∀ a, (x.run tr).1 = some a → ((f a).run tr).1 = none → ((f a).run tr).2.val = tr)
    (hnone : ((x >>= f).run tr).1 = none) :
    ((x >>= f).run tr).2.val = tr := by
  rw [DY.Traceful.run_bind] at hnone ⊢
  cases h1 : x.run tr with
  | mk o tr1 =>
    rw [h1] at htr hnone; dsimp only at htr hnone
    cases o with
    | none => exact htr
    | some a =>
      dsimp only at hnone ⊢; rw [htr] at hnone ⊢
      exact hf a (by rw [h1]) hnone

private theorem logSend_pq_ne_none (ev : PQXDHEvent) (sk : DY.Bytes) (tr : ExecTrace) :
    ((do DY.ProtocolEvent.logEvent ev; DY.Network.sendMessage sk).run tr).1 ≠ none := by
  rw [(TraceRunKit.logEvent_sendMessage_run ev sk tr).1]; intro h; cases h

private theorem run_none_of_stepIn_false {c : ReachabilityConfig} [c.HasStep DY.Libsignal.Composed.reachability]
    (i : c.Input) {tr : ExecTrace}
    (h : ((DY.Libsignal.Composed.reachability.step (stepIn c i)).2.run tr).1.isSome = false) :
    ((c.step i).2.run tr).1 = none := by
  rw [stepIn_ok_eq c i tr] at h
  exact Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp h)

private theorem compromise_ok_of_stepView_cons {s : Step} {tr : ExecTrace} {v : VisEntry}
    (hs : (∃ p idx, s = .compromiseIK p idx) ∨ (∃ b idx, s = .compromiseSPK b idx) ∨
          (∃ b idx, s = .compromisePQSPK b idx) ∨ (∃ b idx, s = .compromiseOPK b idx))
    (hvis : stepView s tr false = [v]) :
    s.ok tr = true := by
  by_contra hnok
  have hfalse : s.ok tr = false := Bool.eq_false_iff.mpr hnok
  have hcomp : ∀ (p : Participant) (idx : Nat) (k : KeyKind) (mkEv : DY.Bytes → PQXDHEvent),
      ((DY.Libsignal.PQXDH.getKey p idx k >>= fun sk =>
          DY.ProtocolEvent.logEvent (mkEv sk) >>= fun _ => DY.Network.sendMessage sk).run tr).1 = none →
      ((DY.Libsignal.PQXDH.getKey p idx k >>= fun sk =>
          DY.ProtocolEvent.logEvent (mkEv sk) >>= fun _ => DY.Network.sendMessage sk).run tr).2.val = tr :=
    fun p idx k mkEv => run_bind_none_tr (getKey_run_cases p idx k tr).1
      (fun sk _ h => False.elim (logSend_pq_ne_none (mkEv sk) sk tr h))
  have hnext_eq : s.next tr = tr := by
    rcases hs with ⟨p, idx, rfl⟩ | ⟨b, idx, rfl⟩ | ⟨b, idx, rfl⟩ | ⟨b, idx, rfl⟩
    · unfold Step.next Step.toInput; rw [stepIn_next_eq DY.Libsignal.PQXDH.compromiseIK.reachability (p, idx) tr]
      exact hcomp p idx .identity (fun sk => .CompromisedIK p (DY.DiffieHellman.dhPk sk))
        (run_none_of_stepIn_false (c := DY.Libsignal.PQXDH.compromiseIK.reachability) (p, idx) hfalse)
    · unfold Step.next Step.toInput; rw [stepIn_next_eq DY.Libsignal.PQXDH.compromiseSPK.reachability (b, idx) tr]
      exact hcomp b idx .signedPrekey (fun sk => .CompromisedSPK b (DY.DiffieHellman.dhPk sk))
        (run_none_of_stepIn_false (c := DY.Libsignal.PQXDH.compromiseSPK.reachability) (b, idx) hfalse)
    · unfold Step.next Step.toInput; rw [stepIn_next_eq DY.Libsignal.PQXDH.compromisePQSPK.reachability (b, idx) tr]
      exact hcomp b idx .pqPrekey (fun sk => .CompromisedPQSPK b (DY.PQKem.kemPk sk))
        (run_none_of_stepIn_false (c := DY.Libsignal.PQXDH.compromisePQSPK.reachability) (b, idx) hfalse)
    · unfold Step.next Step.toInput; rw [stepIn_next_eq DY.Libsignal.PQXDH.compromiseOPK.reachability (b, idx) tr]
      have hnone := run_none_of_stepIn_false (c := DY.Libsignal.PQXDH.compromiseOPK.reachability) (b, idx) hfalse
      exact run_bind_none_tr (getKey_run_cases b idx .oneTimePrekey tr).1
        (fun sk _ h => run_bind_none_tr (run_pqGuardTrace_tr_eq _ tr)
          (fun _ _ h2 => False.elim (logSend_pq_ne_none _ sk tr h2)) h) hnone
  have hemp : stepView s tr false = [] := by
    rcases hs with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
      simp [stepView, hnext_eq, exposures, newIndices]
  rw [hemp] at hvis; cases hvis

private theorem step_cls_invisible_iff {s : Step} : s.cls = .invisible ↔ ∃ msg, s = .network msg := by
  cases s <;> simp [Step.cls]

private theorem stepsShiftOk_of_invisible :
    ∀ {pre : List Step} {tr : ExecTrace}, (∀ x ∈ pre, x.cls = .invisible) → StepsShiftOk pre tr
  | [], _, _ => trivial
  | s :: ss, tr, hinv => by
    obtain ⟨msg, rfl⟩ := step_cls_invisible_iff.mp (hinv s List.mem_cons_self)
    exact ⟨trivial, fun h => False.elim (h rfl),
      stepsShiftOk_of_invisible (fun x hx => hinv x (List.mem_cons_of_mem _ hx))⟩

/-- Every legacy `MatchesEventsAt` run automatically satisfies `StepsShiftOk`. -/
theorem stepsShiftOk_of_matchesEventsAt {interp : ExternInterpretation} {r0 : ProtocolSetup}
    {S0 : OpaqueSymbolSemantics} {g0 : Ghost} {initIds : Option BundlePreKeyIds}
    {tr : ExecTrace} {ss : List Step} {evs : List CliEvent} {vis : List VisEntry}
    (hm : MatchesEventsAt interp r0 S0 g0 initIds tr ss evs vis) :
    StepsShiftOk ss tr := by
  induction hm with
  | nil hinv => exact stepsShiftOk_of_invisible hinv
  | @run1 _ tr' pre s ss' ev evs' v vs hpre hRun _ ih =>
    rw [stepsShiftOk_append]
    refine ⟨stepsShiftOk_of_invisible hpre, ?_, (fun _ => hRun.2.2.2.2.1), ih⟩
    have hfits := hRun.2.2.1; have hok := hRun.2.2.2.2.1
    cases s with
    | aliceStart _ _ _ _ _ | bobStart _ _ _ _ _ _ _ | messageEncrypt _ _ _ _
    | messageDecrypt _ _ _ _ _ | messageDecryptSkipped _ _ _ _ _ _ => trivial
    | messageEncryptAbort me si =>
      have hf := StepSimRuns.messageEncryptAbort_ok_false me si (runSteps pre tr')
      rw [hf] at hok; cases hok
    | _ => cases ev.cmd <;> exact False.elim hfits
  | run0 hpre _ _ ih =>
    rw [stepsShiftOk_append]; exact ⟨stepsShiftOk_of_invisible hpre, ih⟩
  | @env _ _ pre s ss' ev evs' v vs hpre hEnv _ ih =>
    rw [stepsShiftOk_append]
    refine ⟨stepsShiftOk_of_invisible hpre, ?_, ?_, ih⟩
    · cases ev with
      | leak _ _ => have hl := hEnv.2.1; cases s <;> trivial
      | breakDH => rw [hEnv.1]; trivial
      | breakKEM => rw [hEnv.1]; trivial
      | invertDH _ _ => obtain ⟨_, rfl, _⟩ := hEnv; trivial
      | invertKEM _ _ => obtain ⟨_, rfl, _⟩ := hEnv; trivial
      | registerCorrupt _ _ => exact False.elim hEnv
    · intro _
      cases ev with
      | leak _ _ =>
        obtain ⟨_, hl, _, hvis, v, hv, _⟩ := hEnv; rw [hv] at hvis
        cases s with
        | exposeKey me idx kc => exact ForwardProj.expose_ok_of_stepView_cons (Or.inl ⟨me, idx, kc, rfl⟩) hvis.symm
        | exposeSpqr me idx => exact ForwardProj.expose_ok_of_stepView_cons (Or.inr (Or.inl ⟨me, idx, rfl⟩)) hvis.symm
        | exposeSkipped idx => exact ForwardProj.expose_ok_of_stepView_cons (Or.inr (Or.inr ⟨idx, rfl⟩)) hvis.symm
        | compromiseIK q idx => exact compromise_ok_of_stepView_cons (Or.inl ⟨q, idx, rfl⟩) hvis.symm
        | compromiseSPK q idx => exact compromise_ok_of_stepView_cons (Or.inr (Or.inl ⟨q, idx, rfl⟩)) hvis.symm
        | compromisePQSPK q idx => exact compromise_ok_of_stepView_cons (Or.inr (Or.inr (Or.inl ⟨q, idx, rfl⟩))) hvis.symm
        | compromiseOPK q idx => exact compromise_ok_of_stepView_cons (Or.inr (Or.inr (Or.inr ⟨q, idx, rfl⟩))) hvis.symm
        | _ => exact False.elim hl
      | breakDH =>
        rw [hEnv.1]; unfold Step.ok Step.toInput
        exact (stepIn_ok_eq DY.Libsignal.PQXDH.breakDH.reachability () _).trans
          (by dsimp only [DY.Libsignal.PQXDH.breakDH.reachability, DY.Libsignal.PQXDH.breakDH]
              rw [(run_logEvent_eq PQXDHEvent.BrokenDH _).1]; rfl)
      | breakKEM =>
        rw [hEnv.1]; unfold Step.ok Step.toInput
        exact (stepIn_ok_eq DY.Libsignal.PQXDH.breakKEM.reachability () _).trans
          (by dsimp only [DY.Libsignal.PQXDH.breakKEM.reachability, DY.Libsignal.PQXDH.breakKEM]
              rw [(run_logEvent_eq PQXDHEvent.BrokenKEM _).1]; rfl)
      | invertDH _ _ => obtain ⟨_, rfl, hok, _⟩ := hEnv; exact hok
      | invertKEM _ _ => obtain ⟨_, rfl, hok, _⟩ := hEnv; exact hok
      | registerCorrupt _ _ => exact False.elim hEnv

/-- Computable checker verifying that every Bob exit-0 pre-key `recv` whose base key appeared
earlier in `evs` still has that base key active on disk (`ActiveBobBaseKeyMatchesKg`). Closed in
`< 1 ms` by `decide +kernel` on every bug trace (including `.clear "alice"`, multiple
`bobStart`s, and promoted pre-key replays). -/
@[expose] def checkBobBaseKeyConsistentAt (ks : KeygenSetup)
    (bobBk : Option HwBytes) (seenBks : List HwBytes) : List CliEventKg → Bool
  | [] => true
  | .clear p :: rest =>
    checkBobBaseKeyConsistentAt ks (nextBobBaseKeyKg ks bobBk (.clear p)) seenBks rest
  | .env _ :: rest =>
    checkBobBaseKeyConsistentAt ks bobBk seenBks rest
  | .run ev :: rest =>
    let okCur :=
      match ev.exit, ev.cmd with
      | some (0, _), .recv _ =>
        if ev.party = ks.bob then
          match parsePreKeyWire ev.input with
          | some p =>
            if seenBks.contains (p.baseKey.take 33) then
              (bobBk == some (p.baseKey.take 33)) && (p.version == 4)
            else true
          | none => true
        else true
      | _, _ => true
    let seenBks' :=
      match ev.exit, ev.cmd with
      | some (0, _), .recv _ =>
        if ev.party = ks.bob then
          match parsePreKeyWire ev.input with
          | some p => p.baseKey.take 33 :: seenBks
          | none => seenBks
        else seenBks
      | _, _ => seenBks
    okCur && checkBobBaseKeyConsistentAt ks (nextBobBaseKeyKg ks bobBk (.run ev)) seenBks' rest

@[expose] def checkBobBaseKeyConsistent (ks : KeygenSetup) (evs : List CliEventKg) : Bool :=
  checkBobBaseKeyConsistentAt ks none [] evs

theorem checkBobBaseKeyConsistentAt_prefix (ks : KeygenSetup) :
    ∀ (evs₁ evs₂ : List CliEventKg) (bobBk : Option HwBytes) (seenBks : List HwBytes),
      checkBobBaseKeyConsistentAt ks bobBk seenBks (evs₁ ++ evs₂) = true →
      checkBobBaseKeyConsistentAt ks bobBk seenBks evs₁ = true
  | [], _, _, _, _ => rfl
  | .clear _ :: rest, evs₂, _, seenBks, h => checkBobBaseKeyConsistentAt_prefix ks rest evs₂ _ seenBks h
  | .env _ :: rest, evs₂, bobBk, seenBks, h => checkBobBaseKeyConsistentAt_prefix ks rest evs₂ bobBk seenBks h
  | .run _ :: rest, evs₂, _, _, h => by
    simp only [List.cons_append, checkBobBaseKeyConsistentAt, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, checkBobBaseKeyConsistentAt_prefix ks rest evs₂ _ _ h.2⟩

theorem checkBobBaseKeyConsistent_prefix {ks : KeygenSetup} {evs₁ evs₂ : List CliEventKg}
    (h : checkBobBaseKeyConsistent ks (evs₁ ++ evs₂) = true) :
    checkBobBaseKeyConsistent ks evs₁ = true :=
  checkBobBaseKeyConsistentAt_prefix ks evs₁ evs₂ none [] h

/-! ### Lifting `GhostAndSemMatchSetup` and `GhostWF` -/

theorem ghostAndSemMatchKeygenSetup_shiftGhost
    {interp : ExternInterpretation} {ks : KeygenSetup} {w : PQXDHSpqrSetup}
    {rawDirA rawDirB : DirectorySnapshot} {g0 : Ghost}
    (hreal : RealPrimsMatchKg interp)
    (hcompat : KeygenCompatLegacy ks w rawDirA rawDirB)
    (hgs0 : GhostAndSemMatchSetup (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
      (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w)
      (bridgeSem interp ks) g0) :
    GhostAndSemMatchKeygenSetup interp CryptoGames.MLKEM.kyber1024KeyPair ks
      (realOpaqueSem interp) (shiftGhost ks (baseLen w.withOpk) (extraDelta w.withOpk) g0) := by
  obtain ⟨hA, hB, _, _, hnA, hnB, _, _, hikA, _, hikB, _, hspk, hopk, _⟩ := hcompat
  have hNe : ks.alice ≠ ks.bob := by rw [hA, hB]; decide
  have hrN := setupRandomsAtN_eq ks hNe hnA hnB
  have hr0 : setupRandomsAt (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w) =
      [(0, 32), (5, 32), (10, 32), (11, 64), (16, 64), (17, 64)] ++
        if w.withOpk then [(22, 32)] else [] :=
    Symbolic.Swarm.CREF.b1_setupRandomsAt_eq _ (show ("alice" : Participant) ≠ "bob" by decide)
  have h32 : ∀ {L₀ Δ ts : Nat}, (ts, 32) ∈ setupRandomsAt
        (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w) →
      ts < L₀ → (shiftGhost ks L₀ Δ g0).σ ts 32 = w.fresh ts 32 := by
    intro L₀ Δ ts hmem hlt
    have h := hgs0.1 (ts, 32) hmem
    simp only [shiftGhost, hlt, ↓reduceIte, show ¬ ((ts = 11 ∨ ts = 16 ∨ ts = 17) ∧ 32 = 64) by omega]
    simpa [compRecordsReal] using h
  constructor
  · intro p hp; rw [hrN] at hp
    cases hw : w.withOpk
    · simp only [hw, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hp
      simp only [baseLen, extraDelta, Bool.false_eq_true, ↓reduceIte]
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first
        | (simp [shiftGhost]; done)
        | (rw [h32 (by rw [hr0]; simp) (by omega)]
           simp [PQXDHSpqrSetup.fresh, KeygenSetup.fresh, hikA, hikB, hspk])
    · simp only [hw, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hp
      simp only [baseLen, extraDelta, ↓reduceIte]
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first
        | (simp [shiftGhost]; done)
        | (rw [h32 (by rw [hr0, hw]; simp) (by omega)]
           simp [PQXDHSpqrSetup.fresh, KeygenSetup.fresh, hikA, hikB, hspk, hnB, hw, hopk hw])
  · intro seed _
    refine ⟨rfl, fun ct hct => ?_⟩
    have hskLen : (CryptoGames.MLKEM.kyber1024KeyPair seed).2.length = 3168 := kyber1024KeyPair_snd_length seed
    have hdec := hreal.2.2.2.2.2.2 ⟨(CryptoGames.MLKEM.kyber1024KeyPair seed).2, hskLen⟩ ⟨ct, hct⟩
    dsimp only [DY.Libsignal.Composed.Refinement.Keygen.realCliHooksKg] at hdec
    have hvec1 : List.Vector.toList (⟨(CryptoGames.MLKEM.kyber1024KeyPair seed).2, hskLen⟩ :
        List.Vector (BitVec 8) 3168) = (CryptoGames.MLKEM.kyber1024KeyPair seed).2 := rfl
    have hvec2 : List.Vector.toList (⟨ct, hct⟩ : List.Vector (BitVec 8) 1568) = ct := rfl
    rw [hvec1, hvec2] at hdec; rw [hdec, Option.getD_some]
    dsimp only [realOpaqueSem, realKemDecap]; simp only [hct, ↓reduceIte]
    have hv1 : CryptoGames.MLKEM.toByteVec 3168 (CryptoGames.MLKEM.kyber1024KeyPair seed).2 =
        ⟨(CryptoGames.MLKEM.kyber1024KeyPair seed).2, hskLen⟩ :=
      Subtype.ext (Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberDefs.toByteVec_toList_of_length hskLen)
    have hv2 : CryptoGames.MLKEM.toByteVec 1568 ct = ⟨ct, hct⟩ :=
      Subtype.ext (Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberDefs.toByteVec_toList_of_length hct)
    rw [hv1, hv2]

private theorem shiftGhost_fresh_64_len (ks : KeygenSetup) {w : PQXDHSpqrSetup}
    {rawDirA rawDirB : DirectorySnapshot} (hcompat : KeygenCompatLegacy ks w rawDirA rawDirB)
    {ts : Nat} (hts : ts = 11 ∨ ts = 16 ∨ ts = 17) : (ks.fresh ts 64).length = 64 := by
  have hcoinsB : ks.coinsB.length = keygenCoinsLen ks.nB := hcompat.2.2.2.2.2.2.2.1
  have hge : 452 ≤ ks.coinsB.length := by rw [hcoinsB]; unfold keygenCoinsLen; omega
  rcases hts with rfl | rfl | rfl
  · simp [KeygenSetup.fresh, keygenSpkNonce, DY.Libsignal.Refinement.slice]; omega
  · simp [KeygenSetup.fresh, keygenLrKyberSeed, DY.Libsignal.Composed.Refinement.Keygen.stride4Bytes]
  · simp [KeygenSetup.fresh, keygenLrKyberNonce, DY.Libsignal.Refinement.slice]; omega

theorem ghostWFKeygen_shiftGhost
    {ks : KeygenSetup} {w : PQXDHSpqrSetup} {rawDirA rawDirB : DirectorySnapshot}
    {g0 : Ghost} {vis0 : List VisEntry}
    (hcompat : KeygenCompatLegacy ks w rawDirA rawDirB)
    (hGwf0 : GhostWF g0 vis0)
    (hSendOk : ∀ v ∈ vis0, v.kind = .send →
      (v.layout = .preKeySend → ∀ ek ct msg, v.terms = [ek, ct, msg] →
        ∃ pm, parseTrSignalMsg msg = some pm ∧ MacLenOk pm.mac ∧ DhNormalized pm.wire) ∧
      (v.layout = .whisper → ∀ msg, v.terms = [msg] →
        ∃ pm, parseTrSignalMsg msg = some pm ∧ MacLenOk pm.mac ∧ DhNormalized pm.wire)) :
    GhostWFKeygen ks (shiftGhost ks (baseLen w.withOpk) (extraDelta w.withOpk) g0)
      (vis0.map (shiftVisEntry (baseLen w.withOpk) (extraDelta w.withOpk))) := by
  let L₀ := baseLen w.withOpk; let Δ := extraDelta w.withOpk
  have hL0 : 18 ≤ L₀ := by dsimp only [L₀, baseLen]; cases w.withOpk <;> decide
  have hAaddr : ks.aliceAddr = ⟨aliceUuid, 1⟩ := hcompat.2.2.1
  have hBaddr : ks.bobAddr = ⟨bobUuid, 1⟩ := hcompat.2.2.2.1
  refine ⟨?_, fun t => by rw [hAaddr, hBaddr]; exact hGwf0.2.1 (ShiftLiftCore.unshiftTerm L₀ Δ t), ?_⟩
  · intro v hv hkind tsN n hn hmem
    obtain ⟨v0, hv0, rfl⟩ := List.mem_map.mp hv
    dsimp only [shiftVisEntry] at hmem; obtain ⟨t0, ht0, hteq⟩ := List.mem_map.mp hmem
    have hvr := mapRandIdx_view?_rand (shiftIdx L₀ Δ) t0
    change (shiftTerm L₀ Δ t0).view? DY.Random.Random = _ at hvr; rw [hteq] at hvr
    have hvr_lhs : (randTerm tsN n).view? DY.Random.Random = some ⟨tsN, n⟩ := by
      unfold randTerm; exact @DY.BytesView.view_pack _ DY.Random.Random _ _ ⟨tsN, n⟩
    rw [hvr_lhs] at hvr
    obtain ⟨r0, hr0, heq_r⟩ := Option.map_eq_some_iff.mp hvr.symm
    have hpack := DY.Bytes.pack_view? DY.Random.Random t0; rw [hr0] at hpack
    have hts_eq : shiftIdx L₀ Δ r0.timestamp = tsN := congrArg DY.Random.Random.timestamp heq_r
    have hsz_eq : r0.size = n := congrArg DY.Random.Random.size heq_r
    subst hts_eq; subst hsz_eq; rw [show t0 = randTerm r0.timestamp r0.size from hpack.symm] at ht0
    by_cases h11 : (r0.timestamp = 11 ∨ r0.timestamp = 16 ∨ r0.timestamp = 17) ∧ r0.size = 64
    · rcases h11 with ⟨hts, h64⟩
      have hlt : r0.timestamp < L₀ := by omega
      rw [shiftIdx_of_lt hlt, h64]
      change ((shiftGhost ks L₀ Δ g0).σ r0.timestamp 64).length = 64
      simp only [shiftGhost, hlt, ↓reduceIte, hts, and_self]
      exact shiftGhost_fresh_64_len ks hcompat hts
    · rw [shiftGhost_sigma_shiftIdx ks g0 h11]
      exact hGwf0.1 v0 hv0 hkind r0.timestamp r0.size hn ht0
  · intro v hv hkind
    obtain ⟨v0, hv0, rfl⟩ := List.mem_map.mp hv
    have hsok := hSendOk v0 hv0 hkind; rw [hAaddr, hBaddr]
    constructor
    · intro hlay ek ct msg pm hterms hparse
      have hlay0 : v0.layout = .preKeySend := by cases hl : v0.layout <;> simp [shiftVisEntry, shiftVisLayout, hl] at hlay ⊢
      dsimp only [shiftVisEntry] at hterms
      rcases hv0t : v0.terms with _ | ⟨ek0, _ | ⟨ct0, _ | ⟨msg0, _ | ⟨_, _⟩⟩⟩⟩ <;> simp [hv0t] at hterms
      rcases hterms with ⟨rfl, rfl, rfl⟩
      obtain ⟨pm0, hpm0, hmac0, hwdh0⟩ := hsok.1 hlay0 ek0 ct0 msg0 hv0t
      rw [shiftTerm_parseTrSignalMsg_of_macLenOk L₀ Δ hpm0 hmac0] at hparse
      injection hparse with hpm_eq; subst hpm_eq
      dsimp only [shiftTRSignalMsg]; rw [shiftGhost_addr_shiftTerm ks L₀ Δ g0 hwdh0]
      exact (hGwf0.2.2 v0 hv0 hkind).1 hlay0 ek0 ct0 msg0 pm0 hv0t hpm0
    · intro hlay msg pm hterms hparse
      have hlay0 : v0.layout = .whisper := by cases hl : v0.layout <;> simp [shiftVisEntry, shiftVisLayout, hl] at hlay ⊢
      dsimp only [shiftVisEntry] at hterms
      rcases hv0t : v0.terms with _ | ⟨msg0, _ | ⟨_, _⟩⟩ <;> simp [hv0t] at hterms
      subst hterms
      obtain ⟨pm0, hpm0, hmac0, hwdh0⟩ := hsok.2 hlay0 msg0 hv0t
      rw [shiftTerm_parseTrSignalMsg_of_macLenOk L₀ Δ hpm0 hmac0] at hparse
      injection hparse with hpm_eq; subst hpm_eq
      dsimp only [shiftTRSignalMsg]; rw [shiftGhost_addr_shiftTerm ks L₀ Δ g0 hwdh0]
      exact (hGwf0.2.2 v0 hv0 hkind).2 hlay0 msg0 pm0 hv0t hpm0

/-! ### Lifting `recvRepresentationsOn` and `preKeyRepresentationsOn` -/

private theorem gamma_patch_eq {interp : ExternInterpretation} {w : PQXDHSpqrSetup}
    {seedB : HwBytes} {S : OpaqueSymbolSemantics} {g : Ghost} (t : DY.Bytes) :
    gamma (patchInterpForKeygen interp w seedB) S g t = gamma interp S g t := by
  unfold gamma; rw [gamma'_patchInterpForKeygen]

private theorem g0_sigma_11_16_17_of_match {interp : ExternInterpretation} {ks : KeygenSetup}
    {w : PQXDHSpqrSetup} {g0 : Ghost}
    (hgs0 : GhostAndSemMatchSetup (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
      (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w)
      (bridgeSem interp ks) g0) :
    g0.σ 11 64 = fillFresh 11 64 ∧ g0.σ 16 64 = fillFresh 16 64 ∧ g0.σ 17 64 = fillFresh 17 64 := by
  have hr0 := Symbolic.Swarm.CREF.b1_setupRandomsAt_eq
    (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w)
    (show ("alice" : Participant) ≠ "bob" by decide)
  exact ⟨by simpa [compRecordsReal, PQXDHSpqrSetup.fresh] using hgs0.1 (11, 64) (by rw [hr0]; simp),
         by simpa [compRecordsReal, PQXDHSpqrSetup.fresh] using hgs0.1 (16, 64) (by rw [hr0]; simp),
         by simpa [compRecordsReal, PQXDHSpqrSetup.fresh] using hgs0.1 (17, 64) (by rw [hr0]; simp)⟩

/-- Lifts `t0 ∈ recvRepresentationsOn` on `tr0` to `shiftTerm L₀ Δ t0 ∈ recvRepresentationsOnKg`
on `trN`. -/
theorem recvRep_mem_of_shift
    {interp : ExternInterpretation} {ks : KeygenSetup} {w : PQXDHSpqrSetup}
    {g0 : Ghost} {tr0 trN : ExecTrace} {body : HwBytes} {t0 : DY.Bytes}
    (hc : ExternContractsHoldKeygen interp)
    (hgs0 : GhostAndSemMatchSetup (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
      (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w)
      (bridgeSem interp ks) g0)
    (hr : ShiftTraceRel (baseLen w.withOpk) (extraDelta w.withOpk) tr0 trN)
    (hs0 : StrictShiftSafe t0)
    (hmac : ∀ msg, parseTrSignalMsg t0 = some msg → MacLenOk msg.mac)
    (ht0 : t0 ∈ recvRepresentationsOn (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
      (bridgeSem interp ks) g0 tr0 body) :
    shiftTerm (baseLen w.withOpk) (extraDelta w.withOpk) t0 ∈
      recvRepresentationsOnKg interp (realOpaqueSem interp)
        (shiftGhost ks (baseLen w.withOpk) (extraDelta w.withOpk) g0) trN body := by
  let L₀ := baseLen w.withOpk; let Δ := extraDelta w.withOpk
  have hL0 : 18 ≤ L₀ := by dsimp only [L₀, baseLen]; cases w.withOpk <;> decide
  obtain ⟨h11, h16, h17⟩ := g0_sigma_11_16_17_of_match hgs0
  obtain ⟨hK0, hgam0, hsome0, hfaith0⟩ := ht0
  have hdh0 := dhNormalized_of_attackerKnows (fun b hb => let ⟨i, hi⟩ := hr.base_knows b hb; hr.net_dh i b hi) hK0
  obtain ⟨msg0, hp0⟩ := Option.isSome_iff_exists.mp hsome0
  have hdh_msg := dhNormalized_parseTrSignalMsg hdh0 hp0
  have hs_msg := strictShiftSafe_parseTrSignalMsg hp0 hs0
  have hpN := shiftTerm_parseTrSignalMsg_of_macLenOk L₀ Δ hp0 (hmac msg0 hp0)
  have hgam_eq : ∀ {u}, DhNormalized u → StrictShiftSafe u →
      gamma interp (realOpaqueSem interp) (shiftGhost ks L₀ Δ g0) (shiftTerm L₀ Δ u) =
      gamma (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) (bridgeSem interp ks) g0 u :=
    fun hdu hsu => by rw [gamma_patch_eq]; exact gamma_shiftTerm hc.1 hL0 h11 h16 h17 hdu (hsu interp ks g0)
  refine ⟨shiftTerm_attackerKnows hr hK0, (hgam_eq hdh0 hs0).trans hgam0, by rw [hpN]; rfl, ?_⟩
  intro msgN hpN'; rw [hpN] at hpN'; injection hpN' with hm_eq; subst hm_eq
  obtain ⟨hw, hm, hns, hdec⟩ := hfaith0 msg0 hp0
  dsimp only [shiftTRSignalMsg]
  refine ⟨(hgam_eq hdh_msg.1 hs_msg.1).trans hw, (hgam_eq hdh_msg.2.1 hs_msg.2.1).trans hm,
    by rw [spqrHeadedKg_shiftTerm]; exact hns, fun m hmTry => ?_⟩
  obtain ⟨hct, hrk, hpq, hctr, hver⟩ := hdec m hmTry
  exact ⟨(hgam_eq hdh_msg.2.2.2.1 hs_msg.2.2.2.1).trans hct, (hgam_eq hdh_msg.2.2.1 hs_msg.2.2.1).trans hrk,
    (hgam_eq hdh_msg.2.2.2.2 hs_msg.2.2.2.2).trans hpq, hctr, hver⟩

/-- Lifts `x0 ∈ preKeyRepresentationsOn` on `(tr0, b0)` to `PreKeyRepKg` on `(trN, bKg)` under
aligned pre-key wire fields. -/
theorem preKeyRep_mem_of_shift
    {interp : ExternInterpretation} {ks : KeygenSetup} {w : PQXDHSpqrSetup}
    {rawDirA rawDirB : DirectorySnapshot}
    {g0 : Ghost} {tr0 trN : ExecTrace} {bKg b0 : HwBytes} {x0 : PreKeyRep}
    (hc : ExternContractsHoldKeygen interp)
    (hcompat : KeygenCompatLegacy ks w rawDirA rawDirB)
    (hgs0 : GhostAndSemMatchSetup (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
      (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w)
      (bridgeSem interp ks) g0)
    (hr : ShiftTraceRel (baseLen w.withOpk) (extraDelta w.withOpk) tr0 trN)
    (hek_s : StrictShiftSafe x0.ek) (hct_s : StrictShiftSafe x0.ct) (hmsg_s : StrictShiftSafe x0.msg)
    (hmac : ∀ msg, parseTrSignalMsg x0.msg = some msg → MacLenOk msg.mac)
    (hwire : ∀ p0, parsePreKeyWire b0 = some p0 → p0.version = 4 →
      ∃ pKg, parsePreKeyWire bKg = some pKg ∧
        pKg.baseKey = p0.baseKey ∧ pKg.kyberCiphertext = p0.kyberCiphertext ∧
        pKg.message = p0.message ∧ pKg.version = p0.version ∧
        pKg.identityKey = p0.identityKey ∧ pKg.inner = p0.inner ∧
        pKg.signedPreKeyId = 1#32 ∧ pKg.kyberPreKeyId = some 1#32 ∧
        ((pKg.preKeyId = none ∧ p0.preKeyId = none) ∨
         (w.withOpk = true ∧ pKg.preKeyId = some 1#32 ∧ p0.preKeyId = some w.opkId)))
    (hx0 : x0 ∈ preKeyRepresentationsOn (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
      (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w)
      (bridgeSem interp ks) g0 tr0 b0) :
    (⟨shiftTerm (baseLen w.withOpk) (extraDelta w.withOpk) x0.ek,
      shiftTerm (baseLen w.withOpk) (extraDelta w.withOpk) x0.ct,
      shiftTerm (baseLen w.withOpk) (extraDelta w.withOpk) x0.msg⟩ : PreKeyRepKg) ∈
      preKeyRepresentationsOnKeygen interp ks (realOpaqueSem interp)
        (shiftGhost ks (baseLen w.withOpk) (extraDelta w.withOpk) g0) trN bKg := by
  let L₀ := baseLen w.withOpk; let Δ := extraDelta w.withOpk
  have hL0 : 18 ≤ L₀ := by dsimp only [L₀, baseLen]; cases w.withOpk <;> decide
  obtain ⟨h11, h16, h17⟩ := g0_sigma_11_16_17_of_match hgs0
  obtain ⟨hKek, hKct, hKmsg, ⟨p0, hp0, hbk0, hct0, hmsg0, hver0, _, _, hik0, _⟩, p0', hp0', hinner0⟩ := hx0
  have hp_same : p0' = p0 := Option.some.inj (hp0'.symm.trans hp0); subst p0'
  obtain ⟨pKg, hpKg, hbk_eq, hct_eq, hmsg_eq, hver_eq, hik_eq, hinner_eq, hspk_eq, hkpk_eq, hopk_cases⟩ :=
    hwire p0 hp0 hver0
  have hbase_dh : ∀ b, tr0.BaseAttackerKnows b → DhNormalized b := fun b hb =>
    let ⟨i, hi⟩ := hr.base_knows b hb; hr.net_dh i b hi
  have hdh_ek := dhNormalized_of_attackerKnows hbase_dh hKek
  have hdh_ct := dhNormalized_of_attackerKnows hbase_dh hKct
  have hdh_msg := dhNormalized_of_attackerKnows hbase_dh hKmsg
  have hgam_eq : ∀ {u}, DhNormalized u → StrictShiftSafe u →
      gamma interp (realOpaqueSem interp) (shiftGhost ks L₀ Δ g0) (shiftTerm L₀ Δ u) =
      gamma (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) (bridgeSem interp ks) g0 u :=
    fun hdu hsu => by rw [gamma_patch_eq]; exact gamma_shiftTerm hc.1 hL0 h11 h16 h17 hdu (hsu interp ks g0)
  have hikA_eq : keygenIkSec ks.coinsA =
      (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w).ikASecBytes := by
    have hr0 := Symbolic.Swarm.CREF.b1_setupRandomsAt_eq
      (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w)
      (show ("alice" : Participant) ≠ "bob" by decide)
    unfold DY.Libsignal.Composed.Refinement.ProtocolSetup.ikASecBytes DY.Libsignal.Composed.Refinement.secretBytes
    rw [hr0]; simp [compRecordsReal, PQXDHSpqrSetup.fresh, hcompat.2.2.2.2.2.2.2.2.1]
  have hnB : ks.nB = if w.withOpk then 1 else 0 := hcompat.2.2.2.2.2.1
  refine ⟨shiftTerm_attackerKnows hr hKek, shiftTerm_attackerKnows hr hKct, shiftTerm_attackerKnows hr hKmsg,
    ⟨pKg, hpKg, by rw [hbk_eq, hgam_eq hdh_ek hek_s]; exact hbk0,
      by rw [hct_eq, hgam_eq hdh_ct hct_s]; exact hct0,
      by rw [hmsg_eq, hgam_eq hdh_msg hmsg_s]; exact hmsg0,
      hver_eq.trans hver0, hspk_eq, ⟨1#32, hkpk_eq, by decide, by simp [hnB]⟩,
      by rw [hik_eq, hikA_eq, ← patchInterpForKeygen_pubBytes]; exact hik0,
      by rcases hopk_cases with ⟨hn, _⟩ | ⟨hw, h1, _⟩
         · exact ⟨false, pKg, hpKg, hn⟩
         · exact ⟨true, pKg, hpKg, 1#32, h1, by decide, by simp [hnB, hw]⟩⟩, pKg, hpKg, ?_⟩
  obtain ⟨msg0, hp_m0, hw, hm, hns, hct, hrk, hpq, hctr, hver⟩ := hinner0
  have hdh_m0 := dhNormalized_parseTrSignalMsg hdh_msg hp_m0
  have hs_m0 := strictShiftSafe_parseTrSignalMsg hp_m0 hmsg_s
  refine ⟨shiftTRSignalMsg L₀ Δ msg0, shiftTerm_parseTrSignalMsg_of_macLenOk L₀ Δ hp_m0 (hmac msg0 hp_m0),
    by dsimp only [shiftTRSignalMsg]; rw [hmsg_eq, hgam_eq hdh_m0.1 hs_m0.1]; exact hw,
    by dsimp only [shiftTRSignalMsg]; rw [hmsg_eq, hgam_eq hdh_m0.2.1 hs_m0.2.1]; exact hm,
    by dsimp only [shiftTRSignalMsg]; rw [spqrHeadedKg_shiftTerm]; exact hns,
    by dsimp only [shiftTRSignalMsg]; rw [hinner_eq, hgam_eq hdh_m0.2.2.2.1 hs_m0.2.2.2.1]; exact hct,
    by dsimp only [shiftTRSignalMsg]; rw [hinner_eq, hgam_eq hdh_m0.2.2.1 hs_m0.2.2.1]; exact hrk,
    by dsimp only [shiftTRSignalMsg]; rw [hinner_eq, hgam_eq hdh_m0.2.2.2.2 hs_m0.2.2.2.2]; exact hpq,
    by rw [hinner_eq]; exact hctr, by rw [hinner_eq]; exact hver⟩

/-! ## 2. Unified Helpers for `matchesEventsAtKeygen_of_shift_aux` -/

private theorem checkRunEventCompat_recv_prekey {w : PQXDHSpqrSetup}
    {idsKg : Option BundlePreKeyIdsKg} {ids0 : Option BundlePreKeyIds}
    {evKg ev0 : RunEvent} {peer : CryptoVerification.SignalSession.Address}
    (hcmd : evKg.cmd = .recv peer) (hexit : ∃ out, evKg.exit = some (0, out))
    (hchk : checkRunEventCompat w idsKg ids0 evKg ev0 = true) :
    ∀ p0, parsePreKeyWire ev0.input = some p0 → p0.version = 4 →
      evKg.party = "bob" ∧ ∃ pKg, parsePreKeyWire evKg.input = some pKg ∧
        pKg.baseKey = p0.baseKey ∧ pKg.kyberCiphertext = p0.kyberCiphertext ∧
        pKg.message = p0.message ∧ pKg.version = p0.version ∧
        pKg.identityKey = p0.identityKey ∧ pKg.inner = p0.inner ∧
        pKg.signedPreKeyId = 1#32 ∧ pKg.kyberPreKeyId = some 1#32 ∧
        ((pKg.preKeyId = none ∧ p0.preKeyId = none) ∨
         (w.withOpk = true ∧ pKg.preKeyId = some 1#32 ∧ p0.preKeyId = some w.opkId)) := by
  unfold checkRunEventCompat at hchk; rw [hcmd] at hchk
  simp only [Bool.and_eq_true, beq_iff_eq] at hchk
  obtain ⟨_, ⟨_, hrec⟩⟩ := hchk; obtain ⟨out, hout⟩ := hexit
  intro p0 hp0 hv0
  by_cases hin : evKg.input = ev0.input
  · simp only [hin, ↓reduceIte, hp0, hout, Option.map_some, bne_self_eq_false, Bool.false_or, hv0,
      Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hrec
    obtain ⟨⟨⟨⟨⟨hpa, hspk1⟩, _⟩, hkpk1⟩, _⟩, hopk⟩ := hrec
    refine ⟨hpa, p0, by rw [hin]; exact hp0, rfl, rfl, rfl, rfl, rfl, rfl, hspk1, hkpk1, ?_⟩
    rcases hopk with hn | ⟨⟨hw, h1⟩, hw1⟩
    · exact Or.inl ⟨hn, hn⟩
    · exact Or.inr ⟨hw, h1, hw1⟩
  · simp only [hin, ↓reduceIte, hp0] at hrec
    cases hpkKg : parsePreKeyWire evKg.input with
    | none => rw [hpkKg] at hrec; cases hrec
    | some pKg =>
      rw [hpkKg] at hrec; simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hrec
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp, hbk⟩, hct⟩, hmsg⟩, hver⟩, hik⟩, hinner⟩, hspk1⟩, _⟩, hkpk1⟩, _⟩, hopk⟩ := hrec
      refine ⟨hp, pKg, rfl, hbk, hct, hmsg, hver, hik, hinner, hspk1, hkpk1, ?_⟩
      rcases hopk with ⟨h1, h2⟩ | ⟨⟨hw, h1⟩, h2⟩
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr ⟨hw, h1, h2⟩

private theorem exposures_props {L₀ Δ : Nat} {tr0 tr0' trN' : ExecTrace} {ve : VisEntry}
    (hr' : ShiftTraceRel L₀ Δ tr0' trN') (hts' : TraceShiftSafe L₀ tr0')
    (hmem : ve ∈ exposures tr0 tr0') :
    ve.kind = .leak ∧
    (∀ t ∈ ve.terms, DhNormalized t ∧ StrictShiftSafe t) ∧
    (∀ eks, ve.layout = .preKeyInner eks → ∀ ek ∈ eks, DhNormalized ek ∧ StrictShiftSafe ek) ∧
    (ve.layout = .leakPq false ∨ ve.layout = .leakPq true ∨ ve.layout = .leakRecord) := by
  unfold exposures at hmem
  rcases List.mem_append.mp hmem with hpq | htr
  · rw [List.mem_filterMap] at hpq; obtain ⟨j, _, hj⟩ := hpq
    unfold DY.Libsignal.Composed.Refinement.pqExposureAt at hj
    cases hev : tr0'.getEventAt PQXDHEvent j with
    | none => rw [hev] at hj; cases hj
    | some ev =>
      rw [hev] at hj
      cases hnet : tr0'.getMessageSentAt (j + 1) with
      | none => rw [hnet] at hj; cases ev <;> cases hj <;> exact ⟨rfl, (fun _ h => by simp at h), (fun _ h => by cases h), by simp⟩
      | some m =>
        rw [hnet] at hj; cases ev <;> cases hj <;>
          exact ⟨rfl, (fun t ht => by simp at ht; subst ht; exact ⟨hr'.net_dh _ _ hnet, hts'.net_safe _ _ hnet⟩),
            (fun _ h => by cases h), by simp⟩
  · rw [List.mem_filterMap] at htr; obtain ⟨j, _, hj⟩ := htr
    unfold DY.Libsignal.Composed.Refinement.trExposureAt at hj
    cases hev : tr0'.getEventAt TREvent j with
    | none => rw [hev] at hj; cases hj
    | some ev =>
      rw [hev] at hj
      cases hnet : tr0'.getMessageSentAt (j + 1) with
      | none => rw [hnet] at hj; cases ev <;> cases hj <;> exact ⟨rfl, (fun _ h => by simp at h), (fun _ h => by cases h), by simp⟩
      | some m =>
        rw [hnet] at hj; cases ev <;> cases hj <;>
          exact ⟨rfl, (fun t ht => by simp at ht; subst ht; exact ⟨hr'.net_dh _ _ hnet, hts'.net_safe _ _ hnet⟩),
            (fun _ h => by cases h), by simp⟩

private theorem mem_sessionHandshakeEvents_pqEv {tr : ExecTrace} {s : DY.Libsignal.TripleRatchet.SessionInfo}
    {pe : PQXDHEvent} (h : pe ∈ DY.Libsignal.Composed.Refinement.sessionHandshakeEvents tr s) :
    ∃ idx, tr.getEventAt PQXDHEvent idx = some pe := by
  unfold DY.Libsignal.Composed.Refinement.sessionHandshakeEvents at h
  obtain ⟨j, _, hj⟩ := List.mem_filterMap.mp h
  cases hce : tr.getEventAt ComposedEvent j with
  | none => rw [hce] at hj; cases hj
  | some ce =>
    rw [hce] at hj; cases ce with
    | HandshakeSession _ idx =>
      dsimp only at hj; split at hj
      · cases hpq : tr.getEventAt PQXDHEvent idx with
        | none => rw [hpq] at hj; cases hj
        | some pe' => rw [hpq] at hj; injection hj with he; subst he; exact ⟨idx, hpq⟩
      · cases hj

private theorem stepView_vis_props {L₀ Δ : Nat} {tr0' trN' : ExecTrace} {s : Step} {wrapped : Bool}
    (hr_pre : ShiftTraceRel L₀ Δ tr0' trN') (hts_pre : TraceShiftSafe L₀ tr0')
    (hr_s : ShiftTraceRel L₀ Δ (s.next tr0') ((shiftStep L₀ Δ s).next trN'))
    (hts_s : TraceShiftSafe L₀ (s.next tr0'))
    (hcls : s.cls = .party) (hok : s.ok tr0' = true)
    {ve : VisEntry} (hve : ve ∈ stepView s tr0' wrapped) :
    (∀ t ∈ ve.terms, DhNormalized t ∧ StrictShiftSafe t) ∧
    (∀ eks, ve.layout = .preKeyInner eks → ∀ ek ∈ eks, DhNormalized ek ∧ StrictShiftSafe ek) ∧
    (ve.kind = .send →
      (ve.layout = .preKeySend → ∀ ek ct msg, ve.terms = [ek, ct, msg] →
        ∃ pm, parseTrSignalMsg msg = some pm ∧ MacLenOk pm.mac ∧ DhNormalized pm.wire) ∧
      (ve.layout = .whisper → ∀ msg, ve.terms = [msg] →
        ∃ pm, parseTrSignalMsg msg = some pm ∧ MacLenOk pm.mac ∧ DhNormalized pm.wire)) ∧
    (ve.kind = .rng →
      ve.layout = .single ∨ (∃ n, ve.layout = .fresh n) ∨ (∃ j, ve.layout = .kyberCoin j)) ∧
    (ve.kind = .pt ∨ ve.kind = .accept → ve.layout = .single) ∧
    (ve.kind = .send → ve.layout = .whisper ∨ ve.layout = .preKeySend) := by
  have hNewRnd : ∀ x ∈ newRandoms tr0' (s.next tr0'), DhNormalized x.1 ∧ StrictShiftSafe x.1 := by
    intro x hx; unfold newRandoms at hx; obtain ⟨i, hi, hget⟩ := List.mem_filterMap.mp hx
    obtain ⟨e, _, rfl⟩ := Option.map_eq_some_iff.mp hget
    simp only [newIndices, List.mem_range'_1] at hi
    exact ⟨dhNormalized_randTerm i e.length,
      strictShiftSafe_randTerm_of_ge18 (Nat.le_trans hts_pre.hL0 (Nat.le_trans hts_pre.len_ge hi.1))⟩
  have hRecTerm : ∀ is t, t ∈ received tr0' is → DhNormalized t ∧ StrictShiftSafe t := fun is t ht => by
    unfold received at ht; obtain ⟨i, _, hi⟩ := List.mem_filterMap.mp ht
    exact ⟨hr_pre.net_dh i t hi, hts_pre.net_safe i t hi⟩
  have hRecPt : ∀ t, receivedPlaintext tr0' (s.next tr0') = some t → DhNormalized t ∧ StrictShiftSafe t := by
    intro t ht; unfold receivedPlaintext at ht
    obtain ⟨_, i, _, _, hi, _⟩ := List.findSome?_eq_some_iff.mp ht
    cases hev : (s.next tr0').getEventAt TREvent i with
    | none => rw [hev] at hi; cases hi
    | some ev =>
      rw [hev] at hi; cases ev with
      | Received _ _ _ _ pt => injection hi with h; subst h; exact ⟨(hr_s.trEv_dh i _ hev).2, (hts_s.trEv_safe i _ hev).2⟩
      | _ => cases hi
  let GoalOf (u : VisEntry) : Prop :=
    (∀ t ∈ u.terms, DhNormalized t ∧ StrictShiftSafe t) ∧
    (∀ eks, u.layout = .preKeyInner eks → ∀ ek ∈ eks, DhNormalized ek ∧ StrictShiftSafe ek) ∧
    (u.kind = .send →
      (u.layout = .preKeySend → ∀ ek ct msg, u.terms = [ek, ct, msg] →
        ∃ pm, parseTrSignalMsg msg = some pm ∧ MacLenOk pm.mac ∧ DhNormalized pm.wire) ∧
      (u.layout = .whisper → ∀ msg, u.terms = [msg] →
        ∃ pm, parseTrSignalMsg msg = some pm ∧ MacLenOk pm.mac ∧ DhNormalized pm.wire)) ∧
    (u.kind = .rng → u.layout = .single ∨ (∃ n, u.layout = .fresh n) ∨ (∃ j, u.layout = .kyberCoin j)) ∧
    (u.kind = .pt ∨ u.kind = .accept → u.layout = .single) ∧
    (u.kind = .send → u.layout = .whisper ∨ u.layout = .preKeySend)
  have mkRng : ∀ (t : DY.Bytes) (lay : VisByteLayout) (anc : Option Nat),
      (DhNormalized t ∧ StrictShiftSafe t) →
      (lay = .single ∨ (∃ n, lay = .fresh n) ∨ (∃ j, lay = .kyberCoin j)) →
      GoalOf ⟨.rng, [t], lay, anc⟩ := fun t lay anc ht hlay =>
    ⟨(fun u hu => by simp at hu; subst hu; exact ht),
     (fun _ h => by rcases hlay with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases h),
     (fun h => by cases h), (fun _ => hlay), (fun h => by rcases h with h | h <;> cases h), (fun h => by cases h)⟩
  have mkSingle : ∀ (k : VisEventKind) (t : DY.Bytes) (anc : Option Nat), k ≠ .send → k ≠ .rng →
      (DhNormalized t ∧ StrictShiftSafe t) → GoalOf ⟨k, [t], .single, anc⟩ := fun _ _ _ hns hnr ht =>
    ⟨(fun u hu => by simp at hu; subst hu; exact ht), (fun _ h => by cases h),
     (fun h => False.elim (hns h)), (fun h => False.elim (hnr h)), (fun _ => rfl), (fun h => False.elim (hns h))⟩
  change GoalOf ve
  unfold stepView at hve; simp only [hok, ↓reduceIte, List.mem_append] at hve
  rcases hve with hown | hexp
  · cases s with
    | aliceStart a b idI regB bh =>
      dsimp only [aliceVis] at hown
      rcases List.mem_cons.mp hown with rfl | hdr
      · exact ⟨(fun t ht => hRecTerm _ t ht), (fun _ h => by cases h),
          (fun h => by cases h), (fun h => by cases h), (fun h => by rcases h with h | h <;> cases h), (fun h => by cases h)⟩
      · unfold aliceDraws at hdr
        have hmem_nr : ∀ x ∈ (newRandoms tr0' _).map Prod.fst, DhNormalized x ∧ StrictShiftSafe x := fun x hx => by
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx; exact hNewRnd p hp
        rcases hnr : (newRandoms tr0' ((Step.aliceStart a b idI regB bh).next tr0')).map Prod.fst with
          _ | ⟨ek, _ | ⟨ent, rest⟩⟩
        · rw [hnr] at hdr; cases hdr
        · rw [hnr] at hdr; simp only [List.mem_singleton] at hdr; subst hdr
          exact mkRng ek .single none (hmem_nr ek (by rw [hnr]; simp)) (Or.inl rfl)
        · rw [hnr] at hdr; simp only [List.mem_cons, List.mem_append, or_assoc] at hdr
          rcases hdr with rfl | hkc | hrest
          · exact mkRng ek .single none (hmem_nr ek (by rw [hnr]; simp)) (Or.inl rfl)
          · unfold DY.Libsignal.Composed.Refinement.kyberCoinEntries at hkc
            obtain ⟨j, _, rfl⟩ := List.mem_map.mp hkc
            exact mkRng ent (.kyberCoin j) none (hmem_nr ent (by rw [hnr]; simp)) (Or.inr (Or.inr ⟨j, rfl⟩))
          · obtain ⟨t1, ht1, rfl⟩ := List.mem_map.mp hrest
            exact mkRng t1 .single none (hmem_nr t1 (by rw [hnr]; simp [List.mem_of_mem_take ht1])) (Or.inl rfl)
    | bobStart b a kh regA mh pqI sI =>
      dsimp only [bobVis] at hown; simp only [List.mem_cons, List.mem_append, or_assoc] at hown
      rcases hown with rfl | hdr | hpt
      · refine ⟨fun t ht => ?_, (fun _ h => by cases h), (fun h => by cases h),
          (fun h => by cases h), (fun h => by rcases h with h | h <;> cases h), (fun h => by cases h)⟩
        rcases List.mem_append.mp ht with hr1 | hr2
        · exact hRecTerm _ t hr1
        · simp only [Option.mem_toList] at hr2; unfold bobOpkPk at hr2
          cases hko : kh.opk with
          | none => rw [hko] at hr2; cases hr2
          | some i =>
            rw [hko] at hr2; simp only [Option.bind_some] at hr2
            obtain ⟨sk, hgk, rfl⟩ := Option.map_eq_some_iff.mp hr2
            obtain ⟨hSt, _⟩ := run_getKey_some hgk
            exact ⟨dhNormalized_dhPk.mpr (hr_pre.pqSt_dh i _ hSt),
              strictShiftSafe_dhPk.mpr ((hts_pre.pqSt_safe i _ hSt).2.2 (fun h => by cases h))⟩
      · obtain ⟨r, hr1, rfl⟩ := List.mem_map.mp hdr; exact mkRng r.1 .single none (hNewRnd r hr1) (Or.inl rfl)
      · cases hrp : receivedPlaintext tr0' ((Step.bobStart b a kh regA mh pqI sI).next tr0') with
        | none => rw [hrp] at hpt; cases hpt
        | some pt =>
          rw [hrp] at hpt; simp only [Option.map_some, Option.toList_some, List.mem_singleton] at hpt; subst hpt
          exact mkSingle .accept pt none (by decide) (by decide) (hRecPt pt hrp)
    | messageEncrypt me stateIdx coinsLen pqIdx =>
      dsimp only at hown
      rcases List.mem_append.mp hown with hdr | hsnd
      · unfold encDraws at hdr
        cases hnr : newRandoms tr0' ((Step.messageEncrypt me stateIdx coinsLen pqIdx).next tr0') with
        | nil => rw [hnr] at hdr; cases hdr
        | cons p0 rest =>
          rcases p0 with ⟨m, n⟩; rw [hnr] at hdr
          rcases List.mem_cons.mp hdr with rfl | hrest
          · exact mkSingle .pt m none (by decide) (by decide) (hNewRnd (m, n) (by rw [hnr]; simp))
          · obtain ⟨r, hr1, rfl⟩ := List.mem_map.mp hrest
            exact mkRng r.1 .single none (hNewRnd r (by rw [hnr]; simp [(List.mem_filter.mp hr1).1])) (Or.inl rfl)
      · unfold encSendEntry at hsnd
        cases hls : lastSent tr0' ((Step.messageEncrypt me stateIdx coinsLen pqIdx).next tr0') with
        | none => rw [hls] at hsnd; cases hsnd
        | some w0 =>
          rw [hls] at hsnd
          have hw0 : DhNormalized w0 ∧ StrictShiftSafe w0 := by
            unfold lastSent at hls; split at hls
            · exact ⟨hr_s.net_dh _ w0 hls, hts_s.net_safe _ w0 hls⟩
            · cases hls
          obtain ⟨pm0, hpm0, hmac0⟩ := messageEncrypt_lastSent_macLenOk hok hls
          have hwdh0 := (dhNormalized_parseTrSignalMsg hw0.1 hpm0).1
          cases hpp : pendingPreKey tr0' stateIdx with
          | none =>
            cases hwr : wrapped with
            | true => rw [hpp, hwr] at hsnd; cases hsnd
            | false =>
              rw [hpp, hwr] at hsnd; simp only [List.mem_singleton] at hsnd; subst hsnd
              exact ⟨(fun t ht => by simp at ht; subst ht; exact hw0), (fun _ h => by cases h),
                (fun _ => ⟨(fun h => by cases h), (fun _ msg hm => by injection hm with h; subst h; exact ⟨pm0, hpm0, hmac0, hwdh0⟩)⟩),
                (fun h => by cases h), (fun h => by rcases h with h | h <;> cases h), (fun _ => Or.inl rfl)⟩
          | some p =>
            cases hwr : wrapped with
            | false => rw [hpp, hwr] at hsnd; cases hsnd
            | true =>
              rw [hpp, hwr] at hsnd; simp only [List.mem_singleton] at hsnd; subst hsnd
              have hp_props : DhNormalized p.1 ∧ StrictShiftSafe p.1 ∧ DhNormalized p.2 ∧ StrictShiftSafe p.2 := by
                unfold pendingPreKey at hpp
                cases hst0 : tr0'.getLocalStateAt TRState stateIdx with
                | none => rw [hst0] at hpp; cases hpp
                | some ls =>
                  rw [hst0] at hpp; dsimp only at hpp; split at hpp
                  · cases hpp
                  · obtain ⟨_, pe, _, hsp, hpe_eq, _⟩ := List.findSome?_eq_some_iff.mp hpp
                    have he_mem : pe ∈ DY.Libsignal.Composed.Refinement.sessionHandshakeEvents tr0'
                        (ls.state.sessionInfo ls.participant) := by rw [hsp]; simp
                    obtain ⟨idx, hpq⟩ := mem_sessionHandshakeEvents_pqEv he_mem
                    cases pe with
                    | AliceDone _ _ _ _ _ _ _ ek ct _ =>
                      injection hpe_eq with hp_eq; subst hp_eq
                      have h1 := hr_pre.pqEv_dh idx _ hpq; have h2 := hts_pre.pqEv_safe idx _ hpq
                      exact ⟨h1.2.2.2.2.2.1, h2.2.2.2.2.2.1, h1.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.1⟩
                    | _ => cases hpe_eq
              exact ⟨(fun t ht => by
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
                  rcases ht with rfl | rfl | rfl
                  · exact ⟨hp_props.1, hp_props.2.1⟩
                  · exact ⟨hp_props.2.2.1, hp_props.2.2.2⟩
                  · exact hw0),
                (fun _ h => by cases h),
                (fun _ => ⟨(fun _ _ _ msg hm => by
                    injection hm with _ h2; injection h2 with _ h3; injection h3 with h4; subst h4
                    exact ⟨pm0, hpm0, hmac0, hwdh0⟩), (fun h => by cases h)⟩),
                (fun h => by cases h), (fun h => by rcases h with h | h <;> cases h), (fun _ => Or.inr rfl)⟩
    | messageDecrypt me stateIdx msgIdx pqI sI | messageDecryptSkipped me stateIdx msgIdx _ pqI sI =>
      dsimp only [decVis] at hown; simp only [List.mem_append] at hown
      rcases hown with (hmsg | hdr) | hpt
      · cases hnet : tr0'.getMessageSentAt msgIdx with
        | none => rw [hnet] at hmsg; cases hmsg
        | some m =>
          rw [hnet] at hmsg; simp only [Option.map_some, Option.toList_some, List.mem_singleton] at hmsg; subst hmsg
          refine ⟨(fun t ht => by simp at ht; subst ht; exact ⟨hr_pre.net_dh _ _ hnet, hts_pre.net_safe _ _ hnet⟩),
            fun eks hlay ek hek => ?_, (fun h => by cases h), (fun h => by cases h),
            (fun h => by rcases h with h | h <;> cases h), (fun h => by cases h)⟩
          cases hwr : wrapped
          · simp [hwr] at hlay
          · simp only [hwr, ↓reduceIte, VisByteLayout.preKeyInner.injEq] at hlay; subst hlay
            unfold sessionBaseKeys at hek
            cases hst0 : tr0'.getLocalStateAt TRState stateIdx with
            | none => rw [hst0] at hek; cases hek
            | some ls =>
              rw [hst0] at hek; obtain ⟨pe, hpe, hek_eq⟩ := List.mem_filterMap.mp hek
              obtain ⟨idx, hpq⟩ := mem_sessionHandshakeEvents_pqEv hpe
              cases pe with
              | BobDone _ _ _ _ _ _ _ ek0 _ _ =>
                injection hek_eq with h1; subst h1
                exact ⟨(hr_pre.pqEv_dh idx _ hpq).2.2.2.2.2.1, (hts_pre.pqEv_safe idx _ hpq).2.2.2.2.2.1⟩
              | _ => cases hek_eq
      · obtain ⟨r, hr1, rfl⟩ := List.mem_map.mp hdr; exact mkRng r.1 .single none (hNewRnd r hr1) (Or.inl rfl)
      · cases hrp : receivedPlaintext tr0' _ with
        | none => rw [hrp] at hpt; cases hpt
        | some pt =>
          rw [hrp] at hpt; simp only [Option.map_some, Option.toList_some, List.mem_singleton] at hpt; subst hpt
          exact mkSingle .accept pt none (by decide) (by decide) (hRecPt pt hrp)
    | messageEncryptAbort me si =>
      have hf := StepSimRuns.messageEncryptAbort_ok_false me si tr0'; rw [hf] at hok; cases hok
    | _ => exact False.elim (by cases hcls)
  · obtain ⟨hk, h1, h2, _⟩ := exposures_props hr_s hts_s hexp
    exact ⟨h1, h2, (fun h => by cases hk.symm.trans h), (fun h => by cases hk.symm.trans h),
      (fun h => by rcases h with h | h <;> cases hk.symm.trans h), (fun h => by cases hk.symm.trans h)⟩

private theorem list_append_singleton_eq4 {α : Type} {xs : List α} {o a b c d : α}
    (h : xs ++ [o] = [a, b, c, d]) : xs = [a, b, c] ∧ o = d := by
  rcases xs with _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨_, _⟩⟩⟩⟩ <;> simp at h
  exact ⟨by rw [h.1, h.2.1, h.2.2.1], h.2.2.2⟩

private theorem bobStart_received_len3 {b a : Participant} {kh : BobKeyHandles} {regA : Nat}
    {mh : PreKeyMsgHandles} {pqI : Nat} {sI : UInt32} {tr0' : ExecTrace} {ek_bd : DY.Bytes}
    (hok : (Step.bobStart b a kh regA mh pqI sI).ok tr0' = true)
    (hEk : tr0'.getMessageSentAt mh.ek = some ek_bd) :
    (received tr0' [mh.ek, mh.ct, mh.msg]).length = 3 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hct, hmsg, _, _, _, _, _, _⟩ :=
    bobStart_run_shape hok
  simp [received, hEk, hct, hmsg]

private theorem bytesMatch_single_lift
    {interp : ExternInterpretation} {ks : KeygenSetup} {w : PQXDHSpqrSetup} {g0 : Ghost}
    {L₀ Δ : Nat} {k : VisEventKind} {bs : HwBytes} {ve : VisEntry}
    (hgam : ∀ {u}, DhNormalized u → StrictShiftSafe u →
      gamma interp (realOpaqueSem interp) (shiftGhost ks L₀ Δ g0) (shiftTerm L₀ Δ u) =
      gamma (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) (bridgeSem interp ks) g0 u)
    (hsafe : ∀ t ∈ ve.terms, DhNormalized t ∧ StrictShiftSafe t) (hlay : ve.layout = .single)
    (hb : BytesMatchEntry (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
      (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w)
      (bridgeSem interp ks) g0 k bs ve) :
    BytesMatchEntryKeygen interp CryptoGames.MLKEM.kyber1024KeyPair ks (realOpaqueSem interp)
      (shiftGhost ks L₀ Δ g0) k bs (shiftVisEntry L₀ Δ ve) := by
  refine ⟨hb.1, ?_⟩
  have hb2 := hb.2; rw [hlay] at hb2; simp only [shiftVisEntry, shiftVisLayout, hlay]
  rcases ht : ve.terms with _ | ⟨t, _ | ⟨_, _⟩⟩ <;> simp [ht] at hb2 ⊢
  have ⟨hd, hs⟩ := hsafe t (by rw [ht]; exact List.mem_cons_self)
  exact (hgam hd hs).trans hb2

/-! ## 3. Core Lockstep Induction and Main `ExplainsKeygen` / `ModelAccepts` Lifts -/

/-- Core lockstep induction lifting `MatchesEventsAt` to `MatchesEventsAtKeygen`, simultaneously
collecting `SendMacOk` for `GhostWFKeygen`. -/
private theorem matchesEventsAtKeygen_of_shift_aux
    {interp : ExternInterpretation} {ks : KeygenSetup} {w : PQXDHSpqrSetup}
    {rawDirA rawDirB : DirectorySnapshot} {g0 : Ghost}
    (hc : ExternContractsHoldKeygen interp)
    (hcompat : KeygenCompatLegacy ks w rawDirA rawDirB)
    (hgs0 : GhostAndSemMatchSetup (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
      (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w)
      (bridgeSem interp ks) g0) :
    ∀ (evsKg : List CliEventKg) (evs0 : List CliEvent)
      (idsKg : Option BundlePreKeyIdsKg) (ids0 : Option BundlePreKeyIds)
      (bobBk : Option HwBytes) (seenBks : List HwBytes)
      (tr0 trN : ExecTrace) (ss0 : List Step) (vis0 : List VisEntry),
      checkEventsCompatAt ks w idsKg ids0 evsKg evs0 = true →
      checkBobBaseKeyConsistentAt ks bobBk seenBks evsKg = true →
      ShiftTraceRel (baseLen w.withOpk) (extraDelta w.withOpk) tr0 trN →
      TraceShiftSafe (baseLen w.withOpk) tr0 →
      StepsWF ss0 tr0 → StepsNetSafe ss0 →
      (∀ bk, bobBk = some bk →
        ∃ ek ∈ bobDoneBaseKeys tr0, ecKey (gamma interp (bridgeSem interp ks) g0 ek) = bk) →
      (∀ ek ∈ bobDoneBaseKeys tr0,
        ecKey (gamma interp (bridgeSem interp ks) g0 ek) ∈ seenBks) →
      MatchesEventsAt (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
        (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w)
        (bridgeSem interp ks) g0 ids0 tr0 ss0 evs0 vis0 →
      MatchesEventsAtKeygen interp CryptoGames.MLKEM.kyber1024KeyPair ks (realOpaqueSem interp)
        (shiftGhost ks (baseLen w.withOpk) (extraDelta w.withOpk) g0) idsKg bobBk trN
        (ss0.map (shiftStep (baseLen w.withOpk) (extraDelta w.withOpk))) evsKg
        (vis0.map (shiftVisEntry (baseLen w.withOpk) (extraDelta w.withOpk))) ∧
      (∀ v ∈ vis0, v.kind = .send →
        (v.layout = .preKeySend → ∀ ek ct msg, v.terms = [ek, ct, msg] →
          ∃ pm, parseTrSignalMsg msg = some pm ∧ MacLenOk pm.mac ∧ DhNormalized pm.wire) ∧
        (v.layout = .whisper → ∀ msg, v.terms = [msg] →
          ∃ pm, parseTrSignalMsg msg = some pm ∧ MacLenOk pm.mac ∧ DhNormalized pm.wire)) := by
  let interp' := patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)
  let r0 := compRecordsReal interp' w
  let S0 := bridgeSem interp ks; let SN := realOpaqueSem interp
  let L₀ := baseLen w.withOpk; let Δ := extraDelta w.withOpk
  let gN := shiftGhost ks L₀ Δ g0
  have hL0 : 18 ≤ L₀ := by dsimp only [L₀, baseLen]; cases w.withOpk <;> decide
  obtain ⟨h11, h16, h17⟩ := g0_sigma_11_16_17_of_match hgs0
  have hA : ks.alice = "alice" := hcompat.1; have hB : ks.bob = "bob" := hcompat.2.1
  have hnB : ks.nB = if w.withOpk then 1 else 0 := hcompat.2.2.2.2.2.1
  have hikA_eq : keygenIkSec ks.coinsA = w.aliceId := hcompat.2.2.2.2.2.2.2.2.1
  have hregA_eq : keygenRegId ks.coinsA = w.regIdA := hcompat.2.2.2.2.2.2.2.2.2.1
  have hgam_eq : ∀ {u}, DhNormalized u → StrictShiftSafe u →
      gamma interp SN gN (shiftTerm L₀ Δ u) = gamma interp' S0 g0 u :=
    fun hdu hsu => by rw [gamma_patch_eq]; exact gamma_shiftTerm hc.1 hL0 h11 h16 h17 hdu (hsu interp ks g0)
  have hgam_eq0 : ∀ {u}, DhNormalized u → StrictShiftSafe u →
      gamma interp SN gN (shiftTerm L₀ Δ u) = gamma interp S0 g0 u :=
    fun hdu hsu => gamma_shiftTerm hc.1 hL0 h11 h16 h17 hdu (hsu interp ks g0)
  have hRunPre : ∀ {pre : List Step} {tr0 trN : ExecTrace},
      (∀ x ∈ pre, x.cls = .invisible) → ShiftTraceRel L₀ Δ tr0 trN → TraceShiftSafe L₀ tr0 →
      StepsWF pre tr0 → StepsNetSafe pre →
      ShiftTraceRel L₀ Δ (runSteps pre tr0) (runSteps (pre.map (shiftStep L₀ Δ)) trN) ∧
      TraceShiftSafe L₀ (runSteps pre tr0) ∧
      bobDoneBaseKeys (runSteps pre tr0) = bobDoneBaseKeys tr0 := by
    intro pre; induction pre with
    | nil => intro _ _ _ hr hts _ _; exact ⟨hr, hts, rfl⟩
    | cons x xs ih =>
      intro tr0 trN hinv hr hts ⟨hpre, hloc, hwf⟩ hns
      obtain ⟨msg, rfl⟩ := step_cls_invisible_iff.mp (hinv x List.mem_cons_self)
      have ⟨hns_x, hns_xs⟩ := stepsNetSafe_cons.mp hns
      have hcl : IsCleanShiftStep (.network msg) :=
        ⟨trivial, (fun _ _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h)⟩
      have ⟨_, _, _, hr'⟩ := sim_step (s := .network msg) hr trivial hpre hloc (fun h => False.elim (h rfl))
      have hts' := traceShiftSafe_step (s := .network msg) hts hcl hns_x (fun h => False.elim (h rfl))
      have hbd' := bobDoneBaseKeys_eq_of_ne_bobStart (tr0 := tr0) (s := .network msg) hcl
        (fun _ _ _ _ _ _ _ h => by cases h) (fun h => False.elim (h rfl))
      have ⟨hrf, htsf, hbdf⟩ := ih (fun y hy => hinv y (List.mem_cons_of_mem _ hy)) hr' hts' hwf hns_xs
      exact ⟨hrf, htsf, hbdf.trans hbd'⟩
  have hBdTermProps : ∀ {tr0 trN : ExecTrace} {ek : DY.Bytes},
      ShiftTraceRel L₀ Δ tr0 trN → TraceShiftSafe L₀ tr0 →
      ek ∈ bobDoneBaseKeys tr0 → DhNormalized ek ∧ StrictShiftSafe ek := by
    intro tr0 trN ek hr hts hek
    unfold bobDoneBaseKeys at hek; obtain ⟨i, _, hi⟩ := List.mem_filterMap.mp hek
    cases hev : tr0.getEventAt PQXDHEvent i with
    | none => rw [hev] at hi; cases hi
    | some ev =>
      rw [hev] at hi; cases ev with
      | BobDone _ _ _ _ _ _ _ ek0 _ _ =>
        injection hi with he; subst he
        exact ⟨(hr.pqEv_dh i _ hev).2.2.2.2.2.1, (hts.pqEv_safe i _ hev).2.2.2.2.2.1⟩
      | _ => cases hi
  have hpre_map_inv : ∀ {pre : List Step}, (∀ x ∈ pre, x.cls = .invisible) →
      ∀ x ∈ pre.map (shiftStep L₀ Δ), x.cls = .invisible := fun hpre x hx => by
    obtain ⟨x0, hx0, rfl⟩ := List.mem_map.mp hx; rw [shiftStep_cls]; exact hpre x0 hx0
  intro evsKg
  induction evsKg with
  | nil =>
    intro evs0 _ _ _ _ _ _ _ _ hEvC _ _ _ _ _ _ _ hm
    cases evs0 with
    | cons _ _ => simp [checkEventsCompatAt] at hEvC
    | nil =>
      cases hm with
      | nil hinv => exact ⟨MatchesEventsAtKeygen.nil (hpre_map_inv hinv), fun _ h => nomatch h⟩
  | cons evKg restKg ih =>
    intro evs0 idsKg ids0 bobBk seenBks tr0 trN ss0 vis0 hEvC hBkC hr hts hwf hns hBkInv hSeen hm
    cases evKg with
    | clear p =>
      simp only [checkEventsCompatAt] at hEvC; simp only [checkBobBaseKeyConsistentAt] at hBkC
      have hBkInv' : ∀ bk, nextBobBaseKeyKg ks bobBk (.clear p) = some bk →
          ∃ ek ∈ bobDoneBaseKeys tr0, ecKey (gamma interp S0 g0 ek) = bk := fun bk hbk => by
        dsimp only [nextBobBaseKeyKg] at hbk; split at hbk
        · cases hbk
        · exact hBkInv bk hbk
      have ⟨hmN, hSend⟩ := ih evs0 idsKg ids0 (nextBobBaseKeyKg ks bobBk (.clear p)) seenBks
        tr0 trN ss0 vis0 hEvC hBkC hr hts hwf hns hBkInv' hSeen hm
      exact ⟨MatchesEventsAtKeygen.clear hmN, hSend⟩
    | env eKg =>
      cases evs0 with
      | nil => simp [checkEventsCompatAt] at hEvC
      | cons e0' rest0 =>
        cases e0' with
        | run _ => simp [checkEventsCompatAt] at hEvC
        | env e0 =>
          simp only [checkEventsCompatAt, Bool.and_eq_true] at hEvC
          obtain ⟨⟨heq_e, hclean⟩, hEvRest⟩ := hEvC
          have he_eq : eKg = e0 := envEventEq_eq_true_iff.mp heq_e; subst he_eq
          simp only [checkBobBaseKeyConsistentAt] at hBkC
          cases hm with
          | env hpre hEnv hRest =>
            rename_i pre s ss' v vs
            obtain ⟨hwf_pre, hpre_s, hloc_s, hwf_ss⟩ := TraceRunKit.stepsWF_append.mp hwf
            obtain ⟨hns_pre, hns_s_ss⟩ := stepsNetSafe_append.mp hns
            obtain ⟨hns_s, hns_ss⟩ := stepsNetSafe_cons.mp hns_s_ss
            obtain ⟨hr_pre, hts_pre, hbd_pre⟩ := hRunPre hpre hr hts hwf_pre hns_pre
            cases eKg with
            | breakDH | breakKEM | invertDH _ _ | invertKEM _ _ | registerCorrupt _ _ =>
              simp [checkEnvEventClean] at hclean
            | leak p k =>
              have hcl_k : k.length ≠ 3169 := by
                unfold checkEnvEventClean at hclean; simp only [Bool.and_eq_true, bne_iff_ne] at hclean; exact hclean.1
              have hsh_all := stepsShiftOk_of_matchesEventsAt (MatchesEventsAt.env hpre hEnv hRest)
              obtain ⟨hcls_s, hleak_s, hparty_s, hvis_s, v0, hv0_eq, hbme0⟩ := hEnv
              obtain ⟨_, hsh_s, hok_s, _⟩ := stepsShiftOk_append.mp hsh_all
              have hok_s_t : s.ok (runSteps pre tr0) = true := hok_s (by rw [hcls_s]; decide)
              have hne_pq : ∀ b idx, s ≠ .compromisePQSPK b idx := by
                intro b idx hseq; subst hseq
                obtain ⟨_, hrun⟩ := TraceRunKit.stepIn_ok_exists DY.Libsignal.PQXDH.compromisePQSPK.reachability hok_s_t
                dsimp only [DY.Libsignal.PQXDH.compromisePQSPK.reachability] at hrun
                unfold DY.Libsignal.PQXDH.compromisePQSPK at hrun
                obtain ⟨sk, h1, h2, ht1⟩ := run_bind_some hrun
                obtain ⟨_, htrk⟩ := run_getKey_some h1; rw [htrk] at h2 ht1
                obtain ⟨_, _, _, ht2⟩ := run_bind_some h2
                set tr0' := runSteps pre tr0
                set tr1 := tr0'.append (EvE (.CompromisedPQSPK b (DY.PQKem.kemPk sk)))
                set tr2 := tr1.append (NetE sk)
                have hnext : (Step.compromisePQSPK b idx).next tr0' = tr2 := by
                  unfold Step.next Step.toInput
                  rw [stepIn_next_eq DY.Libsignal.PQXDH.compromisePQSPK.reachability (b, idx) tr0']
                  dsimp only [DY.Libsignal.PQXDH.compromisePQSPK.reachability]; unfold DY.Libsignal.PQXDH.compromisePQSPK
                  rw [ht1, ht2, (run_logEvent_eq _ _).2, (run_sendMessage_eq sk _).2]
                have hlen1 : tr1.length = tr0'.length + 1 := TraceRunKit.append_length _ _
                have hni : newIndices tr0' tr2 = [tr0'.length, tr0'.length + 1] := by
                  unfold newIndices; rw [TraceRunKit.append_length, hlen1]
                  rw [show tr0'.length + 1 + 1 - tr0'.length = 2 by omega]; rfl
                have hpq1 : DY.Libsignal.Composed.Refinement.pqExposureAt tr2 tr0'.length =
                    some ⟨.leak, [sk], .leakPq true, some tr0'.length⟩ := by
                  unfold DY.Libsignal.Composed.Refinement.pqExposureAt; dsimp only [tr2]
                  rw [TraceRunKit.getEventAt_append_of_lt (tr := tr1) (e := NetE sk) (Ev := PQXDHEvent) (by rw [hlen1]; omega),
                      ← hlen1, TraceRunKit.getMessageSentAt_append_self]
                  dsimp only [tr1]; rw [TraceRunKit.getEventAt_append_self]; rfl
                have hpq2 : DY.Libsignal.Composed.Refinement.pqExposureAt tr2 (tr0'.length + 1) = none := by
                  unfold DY.Libsignal.Composed.Refinement.pqExposureAt; dsimp only [tr2]
                  rw [← hlen1, TraceRunKit.getEventAt_append_other (tr := tr1) (e := NetE sk) (Ev := PQXDHEvent) rfl,
                      TraceRunKit.getEventAt_eq_map, TraceRunKit.at?_of_ge (Nat.le_refl _)]; rfl
                have htr1 : DY.Libsignal.Composed.Refinement.trExposureAt tr2 tr0'.length = none := by
                  unfold DY.Libsignal.Composed.Refinement.trExposureAt; dsimp only [tr2]
                  rw [TraceRunKit.getEventAt_append_of_lt (tr := tr1) (e := NetE sk) (Ev := TREvent) (by rw [hlen1]; omega)]
                  dsimp only [tr1]
                  rw [TraceRunKit.getEventAt_append_other (tr := tr0') (e := EvE (.CompromisedPQSPK b (DY.PQKem.kemPk sk))) (Ev := TREvent) rfl,
                      TraceRunKit.getEventAt_eq_map, TraceRunKit.at?_of_ge (Nat.le_refl _)]; rfl
                have htr2 : DY.Libsignal.Composed.Refinement.trExposureAt tr2 (tr0'.length + 1) = none := by
                  unfold DY.Libsignal.Composed.Refinement.trExposureAt; dsimp only [tr2]
                  rw [← hlen1, TraceRunKit.getEventAt_append_other (tr := tr1) (e := NetE sk) (Ev := TREvent) rfl,
                      TraceRunKit.getEventAt_eq_map, TraceRunKit.at?_of_ge (Nat.le_refl _)]; rfl
                have hvis_eq : stepView (Step.compromisePQSPK b idx) tr0' false =
                    [⟨.leak, [sk], .leakPq true, some tr0'.length⟩] := by
                  unfold stepView; rw [hnext]; dsimp only [List.nil_append]; unfold exposures
                  rw [hni]; simp [hpq1, hpq2, htr1, htr2]
                rw [hv0_eq] at hvis_s; have hv0_is := (List.cons.inj (hvis_s.trans hvis_eq)).1; subst hv0_is
                exact hcl_k (by rw [hbme0.2]; exact hcompat.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.1)
              have hcl_s : IsCleanShiftStep s :=
                ⟨hsh_s, hne_pq, (fun _ h => by subst h; cases hleak_s), (fun _ h => by subst h; cases hleak_s)⟩
              have ⟨_, _, hokN, hr_s⟩ := sim_step hr_pre hsh_s hpre_s hloc_s (fun _ => hok_s_t)
              have hts_s := traceShiftSafe_step hts_pre hcl_s hns_s (fun _ => hok_s_t)
              have hbd_s := bobDoneBaseKeys_eq_of_ne_bobStart hcl_s (fun _ _ _ _ _ _ _ h => by subst h; cases hleak_s) (fun _ => hok_s_t)
              have hmem_exp : v0 ∈ exposures (runSteps pre tr0) (s.next (runSteps pre tr0)) := by
                have h1 : v0 ∈ stepView s (runSteps pre tr0) false := by rw [← hvis_s, hv0_eq]; exact List.mem_cons_self
                cases s <;> first | exact False.elim hleak_s | (simp only [stepView, hok_s_t, ↓reduceIte, List.nil_append] at h1; exact h1)
              obtain ⟨_, hv0_props, _, hv0_lay3⟩ := exposures_props hr_s hts_s hmem_exp
              have hEnvN : EnvMatchesKeygen interp CryptoGames.MLKEM.kyber1024KeyPair ks SN gN
                  (runSteps (pre.map (shiftStep L₀ Δ)) trN) (shiftStep L₀ Δ s) (.leak p k)
                  (v.map (shiftVisEntry L₀ Δ)) := by
                refine ⟨by rw [shiftStep_cls]; exact hcls_s, by cases s <;> trivial,
                  fun q hq => hparty_s q (by rwa [shiftStep_party?] at hq),
                  by rw [hvis_s, stepView_shiftStep false hr_pre hr_s hokN],
                  shiftVisEntry L₀ Δ v0, by rw [hv0_eq]; rfl, hbme0.1, ?_⟩
                rcases hv0_lay3 with hlp | hlpT | hlr
                · unfold BytesMatchEntry at hbme0
                  simp only [shiftVisEntry, hlp, shiftVisLayout, Bool.false_eq_true, ↓reduceIte]
                  simp only [hlp, Bool.false_eq_true, ↓reduceIte] at hbme0
                  rcases hts0 : v0.terms with _ | ⟨t0, _ | ⟨_, _⟩⟩ <;> simp [hts0] at hbme0
                  have ⟨hd0, hs0⟩ := hv0_props t0 (by rw [hts0]; exact List.mem_cons_self)
                  exact ⟨shiftTerm L₀ Δ t0, rfl, Or.inl (by rw [hgam_eq hd0 hs0, hbme0.2])⟩
                · unfold BytesMatchEntry at hbme0; simp only [hlpT, ↓reduceIte] at hbme0
                  exact False.elim (hcl_k (by rw [hbme0.2]; exact hcompat.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.1))
                · unfold BytesMatchEntry at hbme0; simp only [shiftVisEntry, hlr, shiftVisLayout]; simp only [hlr] at hbme0
                  obtain ⟨t0, ht0_eq, hk_or⟩ := hbme0.2
                  have ⟨hd0, hs0⟩ := hv0_props t0 (by rw [ht0_eq]; exact List.mem_cons_self)
                  exact ⟨shiftTerm L₀ Δ t0, by rw [ht0_eq]; rfl, by rw [hgam_eq hd0 hs0]; exact hk_or⟩
              have ⟨hmRest, hSendRest⟩ := ih rest0 idsKg ids0 bobBk seenBks
                (s.next (runSteps pre tr0)) ((shiftStep L₀ Δ s).next (runSteps (pre.map (shiftStep L₀ Δ)) trN))
                ss' vs hEvRest hBkC hr_s hts_s hwf_ss hns_ss
                (by rw [hbd_s, hbd_pre]; exact hBkInv) (by rw [hbd_s, hbd_pre]; exact hSeen) hRest
              refine ⟨by rw [List.map_append, List.map_cons, List.map_append]
                         exact MatchesEventsAtKeygen.env (hpre_map_inv hpre) hEnvN hmRest,
                fun v' hv' hk' => by
                  rcases List.mem_append.mp hv' with h1 | h2
                  · rw [hv0_eq, List.mem_singleton] at h1; subst h1
                    have := hbme0.1; rw [hk'] at this; cases this
                  · exact hSendRest v' h2 hk'⟩
    | run evKg =>
      cases evs0 with
      | nil => simp [checkEventsCompatAt] at hEvC
      | cons e0' rest0 =>
        cases e0' with
        | env _ => simp [checkEventsCompatAt] at hEvC
        | run ev0 =>
          simp only [checkEventsCompatAt, Bool.and_eq_true] at hEvC
          obtain ⟨hRunC, hEvRest⟩ := hEvC
          simp only [checkBobBaseKeyConsistentAt, Bool.and_eq_true] at hBkC
          obtain ⟨hBkCur, hBkRest⟩ := hBkC
          have hRunBasic : evKg.party = ev0.party ∧ evKg.cmd = ev0.cmd ∧ evKg.coins = ev0.coins := by
            unfold checkRunEventCompat at hRunC
            simp only [Bool.and_eq_true, beq_iff_eq, cmdEq_eq_true_iff] at hRunC
            exact ⟨hRunC.1.1.1, hRunC.1.1.2, hRunC.1.2⟩
          have hExitSame := ForwardProj.checkRunEventCompat_exit0_iff hRunC
          cases hm with
          | run0 hpre hRej hRest =>
            rename_i pre ss'
            obtain ⟨hwf_pre, hwf_ss⟩ := TraceRunKit.stepsWF_append.mp hwf
            obtain ⟨hns_pre, hns_ss⟩ := stepsNetSafe_append.mp hns
            obtain ⟨hr_pre, hts_pre, hbd_pre⟩ := hRunPre hpre hr hts hwf_pre hns_pre
            have hRejKg : RunRejectedKg evKg := fun out hout => let ⟨o0, ho0⟩ := hExitSame.mp ⟨out, hout⟩; hRej o0 ho0
            have hEvRest' : checkEventsCompatAt ks w idsKg ids0 restKg rest0 = true := by
              rcases he1 : evKg.exit with _ | ⟨c1, o1⟩ <;> rcases he2 : ev0.exit with _ | ⟨c2, o2⟩
              · simpa [he1, he2] using hEvRest
              · cases c2 with | zero => exact False.elim (hRej o2 he2) | succ _ => simpa [he1, he2] using hEvRest
              · cases c1 with | zero => exact False.elim (hRejKg o1 he1) | succ _ => simpa [he1, he2] using hEvRest
              · cases c1 with
                | zero => exact False.elim (hRejKg o1 he1)
                | succ _ => cases c2 with | zero => exact False.elim (hRej o2 he2) | succ _ => simpa [he1, he2] using hEvRest
            have hBkRest' : checkBobBaseKeyConsistentAt ks bobBk seenBks restKg = true := by
              rcases he : evKg.exit with _ | ⟨c, o⟩
              · simpa [nextBobBaseKeyKg, he] using hBkRest
              · cases c with | zero => exact False.elim (hRejKg o he) | succ _ => simpa [nextBobBaseKeyKg, he] using hBkRest
            have ⟨hmRest, hSendRest⟩ := ih rest0 idsKg ids0 bobBk seenBks
              (runSteps pre tr0) (runSteps (pre.map (shiftStep L₀ Δ)) trN) ss' vis0
              hEvRest' hBkRest' hr_pre hts_pre hwf_ss hns_ss
              (by rw [hbd_pre]; exact hBkInv) (by rw [hbd_pre]; exact hSeen) hRest
            rw [List.map_append]
            exact ⟨MatchesEventsAtKeygen.run0 (hpre_map_inv hpre) hRejKg hmRest, hSendRest⟩
          | run1 hpre hRun hRest =>
            rename_i pre s ss' v vs
            obtain ⟨hwf_pre, hpre_s, hloc_s, hwf_ss⟩ := TraceRunKit.stepsWF_append.mp hwf
            obtain ⟨hns_pre, hns_s_ss⟩ := stepsNetSafe_append.mp hns
            obtain ⟨hns_s, hns_ss⟩ := stepsNetSafe_cons.mp hns_s_ss
            obtain ⟨hr_pre, hts_pre, hbd_pre⟩ := hRunPre hpre hr hts hwf_pre hns_pre
            obtain ⟨hcls_s, hparty_s, hfits_s, hpeer_s, hok_s, hexit0, hvis_s,
              inp0, drs0, outs0, hv_split, hbme_inp0, hdraws0, houts0, hreads0, hpath0⟩ := hRun
            have hexitKg : ∃ out, evKg.exit = some (0, out) := hExitSame.mpr hexit0
            have hsh_all := stepsShiftOk_of_matchesEventsAt
              (MatchesEventsAt.run1 hpre ⟨hcls_s, hparty_s, hfits_s, hpeer_s, hok_s, hexit0, hvis_s,
                inp0, drs0, outs0, hv_split, hbme_inp0, hdraws0, houts0, hreads0, hpath0⟩ hRest)
            obtain ⟨_, hsh_s, _, _⟩ := stepsShiftOk_append.mp hsh_all
            have hcl_s : IsCleanShiftStep s :=
              ⟨hsh_s, (fun _ _ h => by subst h; cases hcls_s), (fun _ h => by subst h; cases hcls_s), (fun _ h => by subst h; cases hcls_s)⟩
            have ⟨_, _, hokN, hr_s⟩ := sim_step hr_pre hsh_s hpre_s hloc_s (fun _ => hok_s)
            have hts_s := traceShiftSafe_step hts_pre hcl_s hns_s (fun _ => hok_s)
            set tr0' := runSteps pre tr0; set trN' := runSteps (pre.map (shiftStep L₀ Δ)) trN
            have hEvRest : checkEventsCompatAt ks w (nextBundleIdsKg idsKg evKg) (nextBundleIds ids0 ev0) restKg rest0 = true := by
              obtain ⟨outKg, houtKg⟩ := hexitKg; obtain ⟨out0, hout0⟩ := hexit0
              unfold nextBundleIdsKg nextBundleIds; rw [houtKg, hout0] at hEvRest
              cases h1 : evKg.cmd <;> cases h2 : ev0.cmd <;> simp only [h1, h2] at hEvRest ⊢ <;> exact hEvRest
            have hWrapView : stepView (shiftStep L₀ Δ s) trN' (runWrappedKg evKg) =
                (stepView s tr0' (runWrapped ev0)).map (shiftVisEntry L₀ Δ) := by
              cases hcmd : evKg.cmd with
              | keygen _ _ => unfold checkRunEventCompat at hRunC; rw [hcmd] at hRunC; simp at hRunC
              | init _ _ =>
                rw [hRunBasic.2.1.symm, hcmd] at hfits_s
                cases s with
                | aliceStart _ _ _ _ _ => exact stepView_shiftStep (runWrappedKg evKg) hr_pre hr_s hokN
                | _ => exact False.elim hfits_s
              | send _ =>
                have hwrap_eq : runWrappedKg evKg = runWrapped ev0 := by
                  unfold checkRunEventCompat at hRunC; rw [hcmd] at hRunC
                  simp only [Bool.and_eq_true, beq_iff_eq] at hRunC
                  obtain ⟨outKg, houtKg⟩ := hexitKg; obtain ⟨out0, hout0⟩ := hexit0
                  have hs := hRunC.2.2; rw [houtKg, hout0] at hs
                  unfold runWrappedKg runWrapped; rw [hcmd, ← hRunBasic.2.1, hcmd, houtKg, hout0]; dsimp only
                  by_cases hhd : outKg.head? = some wirePrekeyTag
                  · simp only [hhd, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hs ⊢; simp [hs.1]
                  · have hbeq : (outKg.head? == some wirePrekeyTag) = false := beq_false_of_ne hhd
                    simp only [hhd, ↓reduceIte, beq_iff_eq] at hs; simp only [hbeq]; rw [← hs]; exact hbeq.symm
                rw [hwrap_eq]; exact stepView_shiftStep (runWrapped ev0) hr_pre hr_s hokN
              | recv _ =>
                have hwrap_eq : runWrappedKg evKg = runWrapped ev0 := by
                  unfold checkRunEventCompat at hRunC; rw [hcmd] at hRunC
                  simp only [Bool.and_eq_true, beq_iff_eq] at hRunC; exact hRunC.2.1.2
                rw [hwrap_eq]; exact stepView_shiftStep (runWrapped ev0) hr_pre hr_s hokN
            -- Single unified pass over `stepView` gives all safety, layout, and MAC facts on `v`
            have hv_all := fun ve (hve : ve ∈ v) =>
              stepView_vis_props hr_pre hts_pre hr_s hts_s hcls_s hok_s (hvis_s ▸ hve)
            -- Lift `DrawsMatch` on `drs0`
            have hDrawsN : DrawsMatchKeygen interp CryptoGames.MLKEM.kyber1024KeyPair ks SN gN
                (drs0.map (shiftVisEntry L₀ Δ)) evKg.coins := by
              rw [hRunBasic.2.2]; obtain ⟨pieces, hne, hpref, hfa⟩ := hdraws0
              refine ⟨pieces, hne, hpref, ?_⟩
              have hLiftF : ∀ {ps ds}, (∀ d ∈ ds, d ∈ v) →
                  List.Forall₂ (fun p ve => BytesMatchEntry interp' r0 S0 g0 .rng p ve) ps ds →
                  List.Forall₂ (fun p ve => BytesMatchEntryKeygen interp CryptoGames.MLKEM.kyber1024KeyPair ks SN gN .rng p ve)
                    ps (ds.map (shiftVisEntry L₀ Δ)) := by
                intro ps ds hmem hfl; induction hfl with
                | nil => exact List.Forall₂.nil
                | cons hhd htl ih_f =>
                  rename_i p1 d1 ps' ds'
                  refine List.Forall₂.cons ?_ (ih_f (fun d hd => hmem d (List.mem_cons_of_mem _ hd)))
                  have hall := hv_all d1 (hmem d1 List.mem_cons_self)
                  rcases hall.2.2.2.1 hhd.1.symm with hlay | ⟨n, hlay⟩ | ⟨j, hlay⟩
                  · exact bytesMatch_single_lift hgam_eq hall.1 hlay hhd
                  · refine ⟨hhd.1, ?_⟩; have hb := hhd.2; rw [hlay] at hb; simp only [shiftVisEntry, shiftVisLayout, hlay]; exact hb
                  · refine ⟨hhd.1, ?_⟩; have hb := hhd.2; rw [hlay] at hb; simp only [shiftVisEntry, shiftVisLayout, hlay]
                    obtain ⟨hlen, t1, ht1, ht1_len, hhead⟩ := hb
                    have ⟨hd, hs⟩ := hall.1 t1 (by rw [ht1]; exact List.mem_cons_self)
                    exact ⟨hlen, shiftTerm L₀ Δ t1, by rw [ht1]; rfl, by rw [hgam_eq hd hs]; exact ht1_len, by rw [hgam_eq hd hs]; exact hhead⟩
              exact hLiftF (fun d hd => by rw [hv_split]; exact List.mem_cons_of_mem _ (List.mem_append_left _ hd)) hfa
            have hik_r0 : DY.Libsignal.Composed.Refinement.secretBytes r0 0 = keygenIkSec ks.coinsA := by
              have hr0 := Symbolic.Swarm.CREF.b1_setupRandomsAt_eq r0 (by simp [r0, compRecordsReal])
              unfold DY.Libsignal.Composed.Refinement.secretBytes; rw [hr0]; simp [r0, compRecordsReal, PQXDHSpqrSetup.fresh, hikA_eq]
            -- Lift `OutputsMatch` on `outs0`
            have hOutsN : OutputsMatchKeygen interp CryptoGames.MLKEM.kyber1024KeyPair ks SN gN
                evKg (outs0.map (shiftVisEntry L₀ Δ)) idsKg := by
              have hsub : ∀ d ∈ outs0, d ∈ v := fun d hd => by rw [hv_split]; exact List.mem_cons_of_mem _ (List.mem_append_right _ hd)
              unfold OutputsMatch at houts0; unfold OutputsMatchKeygen
              obtain ⟨outKg, houtKg⟩ := hexitKg; obtain ⟨out0, hout0⟩ := hexit0
              rw [houtKg]; rw [hout0] at houts0
              cases hcmd : evKg.cmd with
              | keygen _ _ => unfold checkRunEventCompat at hRunC; rw [hcmd] at hRunC; simp at hRunC
              | init _ _ => rw [hRunBasic.2.1.symm, hcmd] at houts0; rw [houts0]; rfl
              | recv _ =>
                rw [hRunBasic.2.1.symm, hcmd] at houts0
                obtain ⟨vout, hvout_eq, hk_out, hb_out⟩ := houts0
                have hExitEq : outKg = out0 := by
                  unfold checkRunEventCompat at hRunC; rw [hcmd] at hRunC
                  simp only [Bool.and_eq_true, beq_iff_eq] at hRunC
                  have := hRunC.2.1.1; rw [houtKg, hout0] at this; injection this with hp; exact (Prod.mk.inj hp).2
                subst hExitEq
                have hvout_mem := hsub vout (by rw [hvout_eq]; exact List.mem_cons_self)
                have hall := hv_all vout hvout_mem
                exact ⟨shiftVisEntry L₀ Δ vout, by rw [hvout_eq]; rfl,
                  bytesMatch_single_lift hgam_eq hall.1 (hall.2.2.2.2.1 (Or.inr hk_out.symm)) ⟨hk_out, hb_out⟩⟩
              | send _ =>
                rw [hRunBasic.2.1.symm, hcmd] at houts0
                obtain ⟨vout, hvout_eq, hk_out, hb_out⟩ := houts0
                have hvout_mem := hsub vout (by rw [hvout_eq]; exact List.mem_cons_self)
                have hall := hv_all vout hvout_mem
                refine ⟨shiftVisEntry L₀ Δ vout, by rw [hvout_eq]; rfl, hk_out, ?_⟩
                unfold checkRunEventCompat at hRunC; rw [hcmd] at hRunC
                simp only [Bool.and_eq_true, beq_iff_eq] at hRunC
                have hsendC := hRunC.2.2; rw [houtKg, hout0] at hsendC
                rcases hall.2.2.2.2.2 hk_out.symm with hlay | hlay
                · rw [hlay] at hb_out; simp only [shiftVisEntry, shiftVisLayout, hlay]
                  obtain ⟨t1, ht1, hout0_eq⟩ := hb_out
                  have hne_pk : out0.head? ≠ some wirePrekeyTag := by
                    rw [hout0_eq]; intro h; injection h with h2; exact (by decide : wireWhisperTag ≠ wirePrekeyTag) h2
                  have hout_eq : outKg = out0 := by
                    by_cases hhd : outKg.head? = some wirePrekeyTag
                    · simp only [hhd, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hsendC; exact False.elim (hne_pk hsendC.1)
                    · simp only [hhd, ↓reduceIte, beq_iff_eq] at hsendC; exact hsendC
                  have ⟨hd, hs⟩ := hall.1 t1 (by rw [ht1]; exact List.mem_cons_self)
                  exact ⟨shiftTerm L₀ Δ t1, by rw [ht1]; rfl, by rw [hout_eq, hout0_eq, hgam_eq hd hs]⟩
                · rw [hlay] at hb_out; simp only [shiftVisEntry, shiftVisLayout, hlay]
                  rcases ht1 : vout.terms with _ | ⟨ek0, _ | ⟨ct0, _ | ⟨msg0, _ | ⟨_, _⟩⟩⟩⟩ <;>
                    try (rw [ht1] at hb_out; exact False.elim hb_out)
                  rw [ht1] at hb_out
                  obtain ⟨pre0, spk0, kpk0, hids0_eq, hout0_eq⟩ := hb_out
                  have hhd0 : out0.head? = some wirePrekeyTag := by rw [hout0_eq]; rfl
                  have hhdKg : outKg.head? = some wirePrekeyTag := by
                    by_contra hne; simp only [hne, ↓reduceIte, beq_iff_eq] at hsendC; exact hne (hsendC ▸ hhd0)
                  simp only [hhdKg, ↓reduceIte, hhd0, beq_self_eq_true, Bool.true_and] at hsendC
                  cases hidsKg : idsKg with
                  | none => rw [hidsKg] at hsendC; cases hsendC
                  | some pKg =>
                    rcases pKg with ⟨preKg, spkKg, kpkKg⟩
                    rw [hidsKg, hids0_eq] at hsendC; simp only [Bool.and_eq_true] at hsendC
                    have houtKg_eq := preKeyWireReencodeIds_sound hout0_eq hsendC.2
                    have ⟨hdek, hsek⟩ := hall.1 ek0 (by rw [ht1]; simp)
                    have ⟨hdct, hsct⟩ := hall.1 ct0 (by rw [ht1]; simp)
                    have ⟨hdmsg, hsmsg⟩ := hall.1 msg0 (by rw [ht1]; simp)
                    simp only [List.map_cons, List.map_nil, SendMatchesKeygen]
                    exact ⟨preKg, spkKg, kpkKg, rfl, by
                      rw [houtKg_eq, show r0.regIdA = keygenRegId ks.coinsA by simp [r0, compRecordsReal, hregA_eq],
                        show r0.ikASecBytes = keygenIkSec ks.coinsA from hik_r0, patchInterpForKeygen_pubBytes,
                        hgam_eq hdek hsek, hgam_eq hdct hsct, hgam_eq hdmsg hsmsg]⟩
            -- Lift `BytesMatchEntry`, `ReadsFaithfully`, `PathFaithfulAt`, and update `(bobBk, seenBks)`
            have hinp_mem : inp0 ∈ v := by rw [hv_split]; exact List.mem_cons_self
            have hinp_all := hv_all inp0 hinp_mem
            have hInKindEq : inputKindKg evKg = inputKind ev0 := by
              unfold inputKindKg inputKind; rw [hRunBasic.2.1]; cases ev0.cmd <;> rfl
            have hCoreStep :
                BytesMatchEntryKeygen interp CryptoGames.MLKEM.kyber1024KeyPair ks SN gN
                  (inputKindKg evKg) evKg.input (shiftVisEntry L₀ Δ inp0) ∧
                ReadsFaithfullyKeygen interp ks SN gN trN' (shiftVisEntry L₀ Δ inp0) evKg.input ∧
                PathFaithfulAtKg interp ks SN gN trN' bobBk (shiftStep L₀ Δ s) evKg.input ∧
                (∀ bk, nextBobBaseKeyKg ks bobBk (.run evKg) = some bk →
                  ∃ ek ∈ bobDoneBaseKeys (s.next tr0'), ecKey (gamma interp S0 g0 ek) = bk) ∧
                (∀ ek ∈ bobDoneBaseKeys (s.next tr0'),
                  ecKey (gamma interp S0 g0 ek) ∈
                    (match evKg.exit, evKg.cmd with
                     | some (0, _), .recv _ =>
                       if evKg.party = ks.bob then
                         match parsePreKeyWire evKg.input with
                         | some p => p.baseKey.take 33 :: seenBks | none => seenBks
                       else seenBks
                     | _, _ => seenBks)) := by
              cases hcmd : evKg.cmd with
              | keygen _ _ => unfold checkRunEventCompat at hRunC; rw [hcmd] at hRunC; simp at hRunC
              | init _ _ =>
                rw [hRunBasic.2.1.symm, hcmd] at hfits_s
                cases s with
                | aliceStart a b idI regB bh =>
                  have hinp_eq : inp0 = ⟨.recv, received tr0' ([bh.spk, bh.spkSig, bh.pqpk, bh.pqpkSig] ++ bh.opk.toList), .bundle, none⟩ := by
                    have h1 : inp0 :: (drs0 ++ outs0) = stepView (Step.aliceStart a b idI regB bh) tr0' (runWrapped ev0) := by rw [← hv_split, hvis_s]
                    unfold stepView at h1; simp only [hok_s, ↓reduceIte] at h1; exact (List.cons.inj h1).1
                  unfold checkRunEventCompat at hRunC; rw [hcmd] at hRunC
                  simp only [Bool.and_eq_true, beq_iff_eq] at hRunC
                  obtain ⟨⟨⟨⟨⟨⟨⟨⟨_, hlen_eq⟩, hspk_eq⟩, hssig_eq⟩, hkpk_eq⟩, hksig_eq⟩, hhas_eq⟩, hopk_eq⟩, _⟩ := hRunC.2
                  have hbme_inpN : BytesMatchEntryKeygen interp CryptoGames.MLKEM.kyber1024KeyPair ks SN gN
                      (inputKindKg evKg) evKg.input (shiftVisEntry L₀ Δ inp0) := by
                    refine ⟨hInKindEq.trans hbme_inp0.1, ?_⟩
                    have hb0 := hbme_inp0.2; have hlay : inp0.layout = .bundle := by rw [hinp_eq]
                    rw [hlay] at hb0; simp only [shiftVisEntry, shiftVisLayout, hlay]
                    rcases ht0 : inp0.terms with _ | ⟨t1, _ | ⟨t2, _ | ⟨t3, _ | ⟨t4, rest⟩⟩⟩⟩ <;>
                      try (rw [ht0] at hb0; exact False.elim hb0)
                    rw [ht0] at hb0
                    have ⟨hd1, hst1⟩ := hinp_all.1 t1 (by rw [ht0]; simp)
                    have ⟨hd2, hst2⟩ := hinp_all.1 t2 (by rw [ht0]; simp)
                    have ⟨hd3, hst3⟩ := hinp_all.1 t3 (by rw [ht0]; simp)
                    have ⟨hd4, hst4⟩ := hinp_all.1 t4 (by rw [ht0]; simp)
                    rcases rest with _ | ⟨t5, _ | ⟨_, _⟩⟩
                    · obtain ⟨⟨hl, hs1, hs2, hs3, hs4⟩, hhas⟩ := hb0
                      simp only [List.map_cons, List.map_nil, PreKeyBundleLayoutMatchesKg,
                        DY.Libsignal.Composed.Refinement.Keygen.BundleSignedKeysMatchKg]
                      exact ⟨⟨hlen_eq.trans hl, hspk_eq.trans (by rw [hgam_eq hd1 hst1]; exact hs1),
                        hssig_eq.trans (by rw [hgam_eq hd2 hst2]; exact hs2),
                        hkpk_eq.trans (by rw [hgam_eq hd3 hst3]; exact hs3),
                        hksig_eq.trans (by rw [hgam_eq hd4 hst4]; exact hs4)⟩, hhas_eq.trans hhas⟩
                    · obtain ⟨⟨hl, hs1, hs2, hs3, hs4⟩, hhas, hop⟩ := hb0
                      have ⟨hd5, hst5⟩ := hinp_all.1 t5 (by rw [ht0]; simp)
                      simp only [List.map_cons, List.map_nil, PreKeyBundleLayoutMatchesKg,
                        DY.Libsignal.Composed.Refinement.Keygen.BundleSignedKeysMatchKg]
                      exact ⟨⟨hlen_eq.trans hl, hspk_eq.trans (by rw [hgam_eq hd1 hst1]; exact hs1),
                        hssig_eq.trans (by rw [hgam_eq hd2 hst2]; exact hs2),
                        hkpk_eq.trans (by rw [hgam_eq hd3 hst3]; exact hs3),
                        hksig_eq.trans (by rw [hgam_eq hd4 hst4]; exact hs4)⟩,
                        hhas_eq.trans hhas, hopk_eq.trans (by rw [hgam_eq hd5 hst5]; exact hop)⟩
                    · exact False.elim hb0
                  have hbd_eq := bobDoneBaseKeys_eq_of_ne_bobStart hcl_s (fun _ _ _ _ _ _ _ h => by cases h) (fun _ => hok_s)
                  obtain ⟨outKg, houtKg⟩ := hexitKg
                  exact ⟨hbme_inpN, by simp [ReadsFaithfullyKeygen, shiftVisEntry, shiftVisLayout, hinp_eq],
                    fun _ _ => trivial,
                    fun bk hbk => by simp only [nextBobBaseKeyKg, houtKg, hcmd] at hbk; rw [hbd_eq, hbd_pre]; exact hBkInv bk hbk,
                    fun ek hek => by simp only [houtKg]; rw [hbd_eq, hbd_pre] at hek; exact hSeen ek hek⟩
                | _ => exact False.elim hfits_s
              | send _ =>
                rw [hRunBasic.2.1.symm, hcmd] at hfits_s
                cases s with
                | messageEncrypt me stateIdx coinsLen pqIdx =>
                  have hinp_eq : inp0.layout = .single :=
                    hinp_all.2.2.2.2.1 (Or.inl (hbme_inp0.1.symm.trans (by unfold inputKind; rw [← hRunBasic.2.1, hcmd])))
                  have hin_eq : evKg.input = ev0.input := by
                    unfold checkRunEventCompat at hRunC; rw [hcmd] at hRunC
                    simp only [Bool.and_eq_true, beq_iff_eq] at hRunC; exact hRunC.2.1
                  have hbme_inpN : BytesMatchEntryKeygen interp CryptoGames.MLKEM.kyber1024KeyPair ks SN gN
                      (inputKindKg evKg) evKg.input (shiftVisEntry L₀ Δ inp0) := by
                    rw [hInKindEq, hin_eq]; exact bytesMatch_single_lift hgam_eq hinp_all.1 hinp_eq hbme_inp0
                  have hbd_eq := bobDoneBaseKeys_eq_of_ne_bobStart hcl_s (fun _ _ _ _ _ _ _ h => by cases h) (fun _ => hok_s)
                  obtain ⟨outKg, houtKg⟩ := hexitKg
                  exact ⟨hbme_inpN, by simp [ReadsFaithfullyKeygen, shiftVisEntry, shiftVisLayout, hinp_eq],
                    fun _ _ => trivial,
                    fun bk hbk => by simp only [nextBobBaseKeyKg, houtKg, hcmd] at hbk; rw [hbd_eq, hbd_pre]; exact hBkInv bk hbk,
                    fun ek hek => by simp only [houtKg]; rw [hbd_eq, hbd_pre] at hek; exact hSeen ek hek⟩
                | messageEncryptAbort me si =>
                  have hf := StepSimRuns.messageEncryptAbort_ok_false me si tr0'; rw [hf] at hok_s; cases hok_s
                | _ => exact False.elim hfits_s
              | recv peer =>
                rw [hRunBasic.2.1.symm, hcmd] at hfits_s
                have hpk_compat := checkRunEventCompat_recv_prekey hcmd hexitKg hRunC
                have hdec_common : ∀ (stateIdx msgIdx : Nat)
                    (hMsgMac : ∀ raw, tr0'.getMessageSentAt msgIdx = some raw → ∃ pm, parseTrSignalMsg raw = some pm ∧ MacLenOk pm.mac)
                    (hbd_eq : bobDoneBaseKeys (s.next tr0') = bobDoneBaseKeys tr0')
                    (hmsg_at : ∃ raw, tr0'.getMessageSentAt msgIdx = some raw ∧
                      inp0 = ⟨.recv, [raw], if runWrapped ev0 then .preKeyInner (sessionBaseKeys tr0' stateIdx) else .whisper, none⟩)
                    (hpath0' : ∀ p, parsePreKeyWire ev0.input = some p → ∃ ek ∈ bobDoneBaseKeys tr0', ecKey (gamma interp' S0 g0 ek) = p.baseKey.take 33)
                    (hpath_mk : (∀ p, parsePreKeyWire evKg.input = some p → ActiveBobBaseKeyMatchesKg bobBk p ∧
                      ∃ ek ∈ bobDoneBaseKeysKg trN', ecKey (gamma interp SN gN ek) = p.baseKey.take 33) →
                      PathFaithfulAtKg interp ks SN gN trN' bobBk (shiftStep L₀ Δ s) evKg.input),
                    BytesMatchEntryKeygen interp CryptoGames.MLKEM.kyber1024KeyPair ks SN gN
                      (inputKindKg evKg) evKg.input (shiftVisEntry L₀ Δ inp0) ∧
                    ReadsFaithfullyKeygen interp ks SN gN trN' (shiftVisEntry L₀ Δ inp0) evKg.input ∧
                    PathFaithfulAtKg interp ks SN gN trN' bobBk (shiftStep L₀ Δ s) evKg.input ∧
                    (∀ bk, nextBobBaseKeyKg ks bobBk (.run evKg) = some bk →
                      ∃ ek ∈ bobDoneBaseKeys (s.next tr0'), ecKey (gamma interp S0 g0 ek) = bk) ∧
                    (∀ ek ∈ bobDoneBaseKeys (s.next tr0'),
                      ecKey (gamma interp S0 g0 ek) ∈
                        match evKg.exit, Cmd.recv peer with
                        | some (0, _), .recv _ =>
                          if evKg.party = ks.bob then
                            match parsePreKeyWire evKg.input with
                            | some p => p.baseKey.take 33 :: seenBks | none => seenBks
                          else seenBks
                        | _, _ => seenBks) := by
                  intro stateIdx msgIdx hMsgMac hbd_eq ⟨raw, hraw, hinp_eq⟩ hpath0' hpath_mk
                  have hRawMac : ∀ pm, parseTrSignalMsg raw = some pm → MacLenOk pm.mac := fun pm hpm => by
                    obtain ⟨pm', hpm', hmac'⟩ := hMsgMac raw hraw; rw [hpm] at hpm'; injection hpm' with he; subst he; exact hmac'
                  have ⟨hdraw, hsraw⟩ := hinp_all.1 raw (by rw [hinp_eq]; exact List.mem_cons_self)
                  obtain ⟨outKg, houtKg⟩ := hexitKg
                  cases hwr : runWrapped ev0
                  · rw [hwr] at hinp_eq; simp only [Bool.false_eq_true, ↓reduceIte] at hinp_eq
                    have hb0 := hbme_inp0.2; rw [hinp_eq] at hb0; dsimp only at hb0
                    obtain ⟨t0, ht0, hev0_w⟩ := hb0; injection ht0 with ht0_eq; subst ht0_eq
                    have hparse0_none : parsePreKeyWire ev0.input = none := by
                      rw [hev0_w]; unfold parsePreKeyWire; simp [show wireWhisperTag ≠ wirePrekeyTag by decide]
                    have hin_eq : evKg.input = ev0.input := by
                      by_contra hne; unfold checkRunEventCompat at hRunC; rw [hcmd] at hRunC
                      simp only [Bool.and_eq_true, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte, hparse0_none] at hRunC
                      cases hp : parsePreKeyWire evKg.input <;> simp [hp] at hRunC
                    have hparseKg_none : parsePreKeyWire evKg.input = none := hin_eq ▸ hparse0_none
                    refine ⟨⟨hInKindEq.trans hbme_inp0.1, by
                        simp only [shiftVisEntry, shiftVisLayout, hinp_eq]
                        exact ⟨shiftTerm L₀ Δ raw, rfl, by rw [hin_eq, hev0_w, hgam_eq hdraw hsraw]⟩⟩,
                      by unfold ReadsFaithfullyKeygen; simp only [shiftVisEntry, shiftVisLayout, hinp_eq, List.map_cons, List.map_nil]
                         rw [hin_eq, hev0_w]; unfold ReadsFaithfully at hreads0; rw [hinp_eq, hev0_w] at hreads0
                         exact recvRep_mem_of_shift hc hgs0 hr_pre hsraw hRawMac hreads0,
                      hpath_mk (fun p hp => by rw [hparseKg_none] at hp; cases hp),
                      fun bk hbk => by
                        unfold nextBobBaseKeyKg at hbk; simp only [houtKg, hcmd, hparseKg_none] at hbk
                        have hbk' : bobBk = some bk := by split at hbk <;> exact hbk
                        rw [hbd_eq, hbd_pre]; exact hBkInv bk hbk',
                      fun ek hek => by simp only [houtKg, hparseKg_none]; rw [hbd_eq, hbd_pre] at hek; split <;> exact hSeen ek hek⟩
                  · rw [hwr] at hinp_eq; simp only [↓reduceIte] at hinp_eq
                    have hb0 := hbme_inp0.2; rw [hinp_eq] at hb0; dsimp only at hb0
                    obtain ⟨t0, p0, ht0, hp0, hver0, hik0, ⟨ek0, hek0_mem, hbk0⟩, hmsg0⟩ := hb0
                    injection ht0 with ht0_eq; subst ht0_eq
                    obtain ⟨hparty_bob, pKg, hpKg, hbk_eq, _, hmsg_eq, hver_eq, hik_eq, _, _, _, _⟩ := hpk_compat p0 hp0 hver0
                    have ⟨hdek0, hsek0⟩ := hinp_all.2.1 (sessionBaseKeys tr0' stateIdx) (by rw [hinp_eq]) ek0 hek0_mem
                    have hPartyKgBob : evKg.party = ks.bob := by rw [hparty_bob, hB]
                    obtain ⟨ek_kn, hek_kn, hek_kn_eq⟩ := hpath0' p0 hp0
                    have hInSeen : pKg.baseKey.take 33 ∈ seenBks := by
                      have hs' := hSeen ek_kn (hbd_pre ▸ hek_kn)
                      rwa [← gamma_patch_eq (interp := interp) (w := w) (seedB := keygenLrKyberSeed ks.coinsB), hek_kn_eq, ← hbk_eq] at hs'
                    have hActiveN : ActiveBobBaseKeyMatchesKg bobBk pKg := by
                      simp only [houtKg, hcmd, hPartyKgBob, ↓reduceIte, hpKg] at hBkCur
                      have hcont : seenBks.contains (pKg.baseKey.take 33) = true := by simpa using hInSeen
                      simp only [hcont, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hBkCur; exact hBkCur
                    have ⟨hdek_kn, hsek_kn⟩ := hBdTermProps hr_pre hts_pre hek_kn
                    refine ⟨⟨hInKindEq.trans hbme_inp0.1, by
                        simp only [shiftVisEntry, shiftVisLayout, hinp_eq, List.map_cons, List.map_nil]
                        exact ⟨shiftTerm L₀ Δ raw, pKg, rfl, hpKg, hver_eq.trans hver0,
                          by rw [hik_eq, ← hik_r0, ← patchInterpForKeygen_pubBytes]; exact hik0,
                          ⟨shiftTerm L₀ Δ ek0, List.mem_map_of_mem hek0_mem, by rw [hbk_eq, hgam_eq hdek0 hsek0]; exact hbk0⟩,
                          by rw [hmsg_eq, hgam_eq hdraw hsraw]; exact hmsg0⟩⟩,
                      by unfold ReadsFaithfullyKeygen; simp only [shiftVisEntry, shiftVisLayout, hinp_eq, List.map_cons, List.map_nil]
                         intro pKg' hpKg'; rw [hpKg] at hpKg'; injection hpKg' with he; subst he
                         unfold ReadsFaithfully at hreads0; rw [hinp_eq] at hreads0; rw [hmsg_eq]
                         exact recvRep_mem_of_shift hc hgs0 hr_pre hsraw hRawMac (hreads0 p0 hp0),
                      hpath_mk fun pKg' hpKg' => by
                        rw [hpKg] at hpKg'; injection hpKg' with he; subst he
                        exact ⟨hActiveN, shiftTerm L₀ Δ ek_kn,
                          by rw [shiftTraceRel_bobDoneBaseKeys hr_pre]; exact List.mem_map_of_mem hek_kn,
                          by rw [hgam_eq hdek_kn hsek_kn, hbk_eq]; exact hek_kn_eq⟩,
                      fun bk hbk => by
                        unfold nextBobBaseKeyKg at hbk; simp only [houtKg, hcmd, hPartyKgBob, ↓reduceIte, hpKg] at hbk
                        injection hbk with he; subst he
                        exact ⟨ek_kn, hbd_eq ▸ hek_kn, by rw [← gamma_patch_eq, hbk_eq]; exact hek_kn_eq⟩,
                      fun ek hek => by
                        simp only [houtKg, hPartyKgBob, ↓reduceIte, hpKg]
                        rw [hbd_eq, hbd_pre] at hek; exact List.mem_cons_of_mem _ (hSeen ek hek)⟩
                cases s with
                | bobStart b a kh regA mh pqI sI =>
                  have hinp_eq : inp0 = ⟨.recv, received tr0' [mh.ek, mh.ct, mh.msg] ++ (bobOpkPk b kh tr0').toList, .preKeyRecv, none⟩ := by
                    have h1 : inp0 :: (drs0 ++ outs0) = stepView (Step.bobStart b a kh regA mh pqI sI) tr0' (runWrapped ev0) := by rw [← hv_split, hvis_s]
                    unfold stepView at h1; simp only [hok_s, ↓reduceIte] at h1; exact (List.cons.inj h1).1
                  have hlay : inp0.layout = .preKeyRecv := by rw [hinp_eq]
                  obtain ⟨hPqKey0, hOpkKey0, hMsgMac0, ek_bd, hEkNet0, hEkBdMem, hEkBdAll⟩ := bobStart_ok_extract hts_pre hok_s
                  have hb0 := hbme_inp0.2; rw [hlay] at hb0
                  have hRecv0 : ∃ ek0 ct0 msg0,
                      (inp0.terms = [ek0, ct0, msg0] ∨ ∃ opk0, inp0.terms = [ek0, ct0, msg0, opk0]) ∧
                      PreKeyRecvMatches interp' r0 S0 g0 ev0.input [ek0, ct0, msg0] := by
                    rcases ht0 : inp0.terms with _ | ⟨ek0, _ | ⟨ct0, _ | ⟨msg0, rest⟩⟩⟩ <;>
                      try (rw [ht0] at hb0; exact False.elim hb0)
                    rw [ht0] at hb0
                    rcases rest with _ | ⟨opk0, _ | ⟨_, _⟩⟩
                    · exact ⟨ek0, ct0, msg0, Or.inl rfl, hb0.1⟩
                    · exact ⟨ek0, ct0, msg0, Or.inr ⟨opk0, rfl⟩, hb0.1⟩
                    · exact False.elim hb0
                  obtain ⟨ek0, ct0, msg0, hterms_or, p0, hp0, hbk0, hct0, hmsg0, hver0, _, _, hik0, _⟩ := hRecv0
                  obtain ⟨hparty_bob, pKg, hpKg, hbk_eq, hct_eq, hmsg_eq, hver_eq, hik_eq, hinner_eq, hspk1, hkpk1, hopk_cases⟩ :=
                    hpk_compat p0 hp0 hver0
                  have hb_eq : b = ks.bob := by
                    have h1 : some b = some ev0.party := hparty_s
                    injection h1 with h2; rw [h2, ← hRunBasic.1, hparty_bob, hB]
                  have hlen3 := bobStart_received_len3 hok_s hEkNet0
                  have hrec_eq : received tr0' [mh.ek, mh.ct, mh.msg] = [ek0, ct0, msg0] ∧
                      (∀ opk0, inp0.terms = [ek0, ct0, msg0, opk0] → bobOpkPk b kh tr0' = some opk0) := by
                    have h4_case : ∀ opk0, inp0.terms = [ek0, ct0, msg0, opk0] →
                        received tr0' [mh.ek, mh.ct, mh.msg] = [ek0, ct0, msg0] ∧ bobOpkPk b kh tr0' = some opk0 := by
                      intro opk0 h4; rw [hinp_eq] at h4; dsimp only at h4
                      cases hopk_v : bobOpkPk b kh tr0' with
                      | none => rw [hopk_v] at h4; simp only [Option.toList_none, List.append_nil] at h4
                                have := congrArg List.length h4; rw [hlen3] at this; simp at this
                      | some o => rw [hopk_v] at h4; simp only [Option.toList_some] at h4
                                  have ⟨hl, hr⟩ := list_append_singleton_eq4 h4; exact ⟨hl, hr ▸ rfl⟩
                    rcases hterms_or with h3 | ⟨opk0, h4⟩
                    · refine ⟨?_, fun _ h4 => by rw [h3] at h4; cases h4⟩
                      rw [hinp_eq] at h3; dsimp only at h3
                      cases hopk_v : bobOpkPk b kh tr0' with
                      | none => rw [hopk_v] at h3; simpa using h3
                      | some o => rw [hopk_v] at h3; simp only [Option.toList_some] at h3
                                  have := congrArg List.length h3; simp [hlen3] at this
                    · exact ⟨(h4_case opk0 h4).1, fun opk0' h4' => (h4_case opk0' h4').2⟩
                  have hEk0_eq : ek0 = ek_bd ∧ tr0'.getMessageSentAt mh.msg = some msg0 := by
                    have hr1 := hrec_eq.1; unfold received at hr1; simp only [List.filterMap_cons, hEkNet0] at hr1
                    cases hct_get : tr0'.getMessageSentAt mh.ct with
                    | none => rw [hct_get] at hr1; cases hmsg_get : tr0'.getMessageSentAt mh.msg <;> simp [hmsg_get] at hr1
                    | some ct' =>
                      rw [hct_get] at hr1
                      cases hmsg_get : tr0'.getMessageSentAt mh.msg with
                      | none => simp [hmsg_get] at hr1
                      | some msg' => simp only [hmsg_get, List.filterMap_nil, List.cons.injEq, and_true] at hr1
                                     exact ⟨hr1.1.symm, congrArg some hr1.2.2⟩
                  have ⟨hdek, hsek⟩ := hinp_all.1 ek0 (by rcases hterms_or with h | ⟨_, h⟩ <;> simp [h])
                  have ⟨hdct, hsct⟩ := hinp_all.1 ct0 (by rcases hterms_or with h | ⟨_, h⟩ <;> simp [h])
                  have ⟨hdmsg, hsmsg⟩ := hinp_all.1 msg0 (by rcases hterms_or with h | ⟨_, h⟩ <;> simp [h])
                  have hMsgMac : ∀ pm, parseTrSignalMsg msg0 = some pm → MacLenOk pm.mac := fun pm hpm => by
                    obtain ⟨pm', hpm', hmac'⟩ := hMsgMac0 msg0 hEk0_eq.2
                    rw [hpm] at hpm'; injection hpm' with he; subst he; exact hmac'
                  have hPreKeyMatchN : PreKeyRecvMatchesKeygen interp ks SN gN evKg.input
                      [shiftTerm L₀ Δ ek0, shiftTerm L₀ Δ ct0, shiftTerm L₀ Δ msg0] :=
                    ⟨pKg, hpKg, by rw [hbk_eq, hgam_eq hdek hsek]; exact hbk0,
                      by rw [hct_eq, hgam_eq hdct hsct]; exact hct0,
                      by rw [hmsg_eq, hgam_eq hdmsg hsmsg]; exact hmsg0,
                      hver_eq.trans hver0, hspk1,
                      ⟨1#32, hkpk1, by decide, by rw [hnB]; cases w.withOpk <;> decide⟩,
                      by rw [hik_eq, ← show r0.ikASecBytes = keygenIkSec ks.coinsA from hik_r0, ← patchInterpForKeygen_pubBytes]; exact hik0,
                      by rcases hopk_cases with ⟨hn, _⟩ | ⟨hw, h1, _⟩
                         · exact ⟨false, pKg, hpKg, hn⟩
                         · exact ⟨true, pKg, hpKg, 1#32, h1, by decide, by simp [hnB, hw]⟩⟩
                  have hbme_inpN : BytesMatchEntryKeygen interp CryptoGames.MLKEM.kyber1024KeyPair ks SN gN
                      (inputKindKg evKg) evKg.input (shiftVisEntry L₀ Δ inp0) := by
                    refine ⟨hInKindEq.trans hbme_inp0.1, ?_⟩
                    simp only [shiftVisEntry, shiftVisLayout, hlay]
                    rcases hterms_or with h3 | ⟨opk0, h4⟩
                    · rw [h3] at hb0 ⊢; simp only [List.map_cons, List.map_nil, PreKeyRecvOpkMatchesKeygen]
                      obtain ⟨p0', hp0', hnone0⟩ := hb0.2
                      have hp_s : p0' = p0 := Option.some.inj (hp0'.symm.trans hp0); subst hp_s
                      rcases hopk_cases with ⟨hn, _⟩ | ⟨_, _, hsome0⟩
                      · exact ⟨hPreKeyMatchN, pKg, hpKg, hn⟩
                      · rw [hnone0] at hsome0; cases hsome0
                    · rw [h4] at hb0 ⊢; simp only [List.map_cons, List.map_nil, PreKeyRecvOpkMatchesKeygen]
                      obtain ⟨p0', hp0', hsome0, hw_true⟩ := hb0.2
                      have hw_true' : w.withOpk = true := by simpa [r0, compRecordsReal] using hw_true
                      have hp_s : p0' = p0 := Option.some.inj (hp0'.symm.trans hp0); subst hp_s
                      rcases hopk_cases with ⟨_, hnone0⟩ | ⟨_, h1Kg, _⟩
                      · rw [hnone0] at hsome0; cases hsome0
                      · have hopk0_eq : opk0 = DY.DiffieHellman.dhPk (randTerm 22 32) := by
                          have hopk_v := hrec_eq.2 opk0 h4; unfold bobOpkPk at hopk_v
                          cases hko : kh.opk with
                          | none => rw [hko] at hopk_v; cases hopk_v
                          | some h_idx =>
                            rw [hko] at hopk_v; simp only [Option.bind_some] at hopk_v
                            rw [hOpkKey0 h_idx hko] at hopk_v; injection hopk_v with h; exact h.symm
                        have hopk_gam : gamma interp SN gN (shiftTerm L₀ Δ opk0) = pubBytes interp (keygenOpkSec ks.coinsB 0) := by
                          have hL26 : L₀ = 26 := by simp [L₀, baseLen, hw_true']
                          have hsh22 : shiftTerm L₀ Δ (DY.DiffieHellman.dhPk (randTerm 22 32)) = DY.DiffieHellman.dhPk (randTerm 22 32) := by
                            unfold shiftTerm; rw [mapRandIdx_dhPk, mapRandIdx_randTerm, shiftIdx_of_lt (by omega : 22 < L₀)]
                          rw [hopk0_eq, hgam_eq0 (dhNormalized_dhPk.mpr (dhNormalized_randTerm 22 32))
                            (strictShiftSafe_dhPk.mpr (strictShiftSafe_randTerm_of_ge18 (by decide)))]
                          have hr0 := Symbolic.Swarm.CREF.b1_setupRandomsAt_eq r0 (by simp [r0, compRecordsReal])
                          have h22_g0 : g0.σ 22 32 = w.opk := by
                            simpa [r0, compRecordsReal, PQXDHSpqrSetup.fresh] using
                              hgs0.1 (22, 32) (by rw [hr0]; simp [r0, compRecordsReal, hw_true'])
                          have h22_gam : gamma interp S0 g0 (DY.DiffieHellman.dhPk (randTerm 22 32)) = pubBytes interp (g0.σ 22 32) := by
                            unfold gamma gamma'
                            change ((({ sk := randTerm 22 32 } : DY.DiffieHellman.DhPk.SubF DY.Bytes).pack).rec
                              (DY.Libsignal.Composed.Refinement.concretizeAll interp S0 g0)).bytes = _
                            rw [DY.Bytes.rec_eq (DY.Libsignal.Composed.Refinement.concretizeDhPk interp)]
                            dsimp only [DY.Libsignal.Composed.Refinement.concretizeDhPk, DY.Libsignal.Composed.Refinement.node]
                            change pubBytes interp ((({ timestamp := 22, size := 32 } : DY.Random.Random DY.Bytes).pack).rec
                              (DY.Libsignal.Composed.Refinement.concretizeAll interp S0 g0)).bytes = _
                            rw [DY.Bytes.rec_eq (DY.Libsignal.Composed.Refinement.concretizeRandom g0)]
                            simp [DY.Libsignal.Composed.Refinement.concretizeRandom, DY.Libsignal.Composed.Refinement.node]
                          rw [h22_gam, h22_g0, hcompat.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hw_true']
                        exact ⟨hPreKeyMatchN, pKg, 1#32, hpKg, h1Kg, by decide, by simp [hnB, hw_true'], hopk_gam⟩
                  have hreadsN : ReadsFaithfullyKeygen interp ks SN gN trN' (shiftVisEntry L₀ Δ inp0) evKg.input := by
                    unfold ReadsFaithfullyKeygen; simp only [shiftVisEntry, shiftVisLayout, hlay]
                    have hx0_mem : (⟨ek0, ct0, msg0⟩ : PreKeyRep) ∈ preKeyRepresentationsOn interp' r0 S0 g0 tr0' ev0.input := by
                      unfold ReadsFaithfully at hreads0; rw [hlay] at hreads0
                      rcases hterms_or with h3 | ⟨_, h4⟩
                      · rw [h3] at hreads0; exact hreads0
                      · rw [h4] at hreads0; exact hreads0
                    have hxN := preKeyRep_mem_of_shift hc hcompat hgs0 hr_pre hsek hsct hsmsg hMsgMac
                      (fun p0' hp0' hv0' => (hpk_compat p0' hp0' hv0').2) hx0_mem
                    rcases hterms_or with h3 | ⟨_, h4⟩
                    · simp only [h3, List.map_cons, List.map_nil]; exact hxN
                    · simp only [h4, List.map_cons, List.map_nil]; exact hxN
                  have hpathN : PathFaithfulAtKg interp ks SN gN trN' bobBk
                      (shiftStep L₀ Δ (Step.bobStart b a kh regA mh pqI sI)) evKg.input := by
                    intro pKg' hpKg'; rw [hpKg] at hpKg'; injection hpKg' with he; subst he
                    have hnotK0 : ¬ ∃ ek ∈ bobDoneBaseKeys tr0', ecKey (gamma interp' S0 g0 ek) = p0.baseKey.take 33 := hpath0 p0 hp0
                    refine ⟨fun ⟨hbk_eq', _⟩ => by
                        obtain ⟨ek, hek, hek_eq⟩ := hBkInv (pKg.baseKey.take 33) hbk_eq'
                        exact hnotK0 ⟨ek, hbd_pre ▸ hek, by rw [gamma_patch_eq, ← hbk_eq]; exact hek_eq⟩,
                      ?_, ?_, ?_⟩
                    · unfold FreshKyberPreKeyOnKg; rw [hkpk1]; simp only [↓reduceIte]
                      intro ekN hekN
                      have hekN_all : ekN ∈ bobDoneBaseKeysKg trN' := by
                        unfold bobDoneBaseKeysKg; unfold bobDoneLrBaseKeysKg at hekN
                        obtain ⟨i, hi, hget⟩ := List.mem_filterMap.mp hekN
                        refine List.mem_filterMap.mpr ⟨i, hi, ?_⟩
                        cases hev : trN'.getEventAt PQXDHEvent i with
                        | none => rw [hev] at hget; cases hget
                        | some ev =>
                          rw [hev] at hget; cases ev with
                          | BobDone _ _ _ _ _ _ _ _ _ _ => dsimp only at hget; split at hget <;> first | exact hget | cases hget
                          | _ => cases hget
                      rw [shiftTraceRel_bobDoneBaseKeys hr_pre, List.mem_map] at hekN_all
                      obtain ⟨ek, hek_bd, rfl⟩ := hekN_all; have ⟨hdek', hsek'⟩ := hBdTermProps hr_pre hts_pre hek_bd
                      exact fun heq => hnotK0 ⟨ek, hek_bd, by rw [← hgam_eq hdek' hsek', ← heq, hbk_eq]⟩
                    · intro kid pqskTerm hkid hpqsk
                      rw [hkpk1] at hkid; injection hkid with hk1; subst hk1
                      unfold bobPqskTerm? at hpqsk; simp only [↓reduceIte, Option.some.injEq] at hpqsk; subst hpqsk
                      obtain ⟨hStPq, _⟩ := run_getKey_some hPqKey0
                      have hStPqN : trN'.getLocalStateAt PQXDHState (shiftIdx L₀ Δ kh.pqspk) =
                          some ⟨ks.bob, { kind := .pqPrekey, sk := randTerm 16 64 }⟩ := by
                        rw [hr_pre.pqSt_eq kh.pqspk, hStPq, hb_eq]; simp only [Option.map_some, ShiftLiftTrace.shiftLocalPQXDH]
                        rw [show shiftTerm L₀ Δ (randTerm 16 64) = randTerm 16 64 by
                          unfold shiftTerm; rw [mapRandIdx_randTerm, shiftIdx_of_lt (by omega : 16 < L₀)]]
                      exact (TraceRunKit.run_getKey_of hStPqN).1
                    · intro id opkTerm hid hopkT
                      rcases hopk_cases with ⟨hn, _⟩ | ⟨hw, h1Kg, hsome0⟩
                      · rw [hn] at hid; cases hid
                      · rw [h1Kg] at hid; injection hid with hid1; subst hid1
                        unfold bobOpkTerm? at hopkT
                        have h1le : (1 : Nat) ≤ (1#32 : BitVec 32).toNat ∧ (1#32 : BitVec 32).toNat ≤ ks.nB := by simp [hnB, hw]
                        simp only [h1le] at hopkT; injection hopkT with hopk_eq
                        have hopk_eq' : opkTerm = randTerm 22 32 := by simpa using hopk_eq.symm
                        subst hopk_eq'
                        have hkh_some : ∃ h0, kh.opk = some h0 := by
                          rcases hterms_or with h3 | ⟨opk0, h4⟩
                          · rw [h3] at hb0; obtain ⟨p0', hp0', hn0⟩ := hb0.2
                            have hp_s : p0' = p0 := Option.some.inj (hp0'.symm.trans hp0); subst hp_s
                            rw [hn0] at hsome0; cases hsome0
                          · have hopk_v := hrec_eq.2 opk0 h4; unfold bobOpkPk at hopk_v
                            cases hko : kh.opk with | some h0 => exact ⟨h0, rfl⟩ | none => simp [hko] at hopk_v
                        obtain ⟨h0, hkh0⟩ := hkh_some; obtain ⟨hStOpk, _⟩ := run_getKey_some (hOpkKey0 h0 hkh0)
                        refine ⟨shiftIdx L₀ Δ h0, by dsimp only [shiftBobKeyHandles]; rw [hkh0]; rfl, ?_⟩
                        have hL26 : L₀ = 26 := by simp [L₀, baseLen, hw]
                        have hStOpkN : trN'.getLocalStateAt PQXDHState (shiftIdx L₀ Δ h0) =
                            some ⟨ks.bob, { kind := .oneTimePrekey, sk := randTerm 22 32 }⟩ := by
                          rw [hr_pre.pqSt_eq h0, hStOpk, hb_eq]; simp only [Option.map_some, ShiftLiftTrace.shiftLocalPQXDH]
                          rw [show shiftTerm L₀ Δ (randTerm 22 32) = randTerm 22 32 by
                            unfold shiftTerm; rw [mapRandIdx_randTerm, shiftIdx_of_lt (by omega : 22 < L₀)]]
                        exact (TraceRunKit.run_getKey_of hStOpkN).1
                  obtain ⟨outKg, houtKg⟩ := hexitKg
                  have hPartyKgBob : evKg.party = ks.bob := by rw [hparty_bob, hB]
                  have hek_gam : ecKey (gamma interp S0 g0 ek_bd) = pKg.baseKey.take 33 := by
                    rw [← hEk0_eq.1, hbk_eq, ← gamma_patch_eq]; exact hbk0.symm
                  refine ⟨hbme_inpN, hreadsN, hpathN,
                    fun bk hbk => by
                      unfold nextBobBaseKeyKg at hbk; simp only [houtKg, hcmd, hPartyKgBob, ↓reduceIte, hpKg] at hbk
                      injection hbk with h; subst h; exact ⟨ek_bd, hEkBdMem, hek_gam⟩,
                    fun ek' hek' => by
                      simp only [houtKg, hPartyKgBob, ↓reduceIte, hpKg]
                      rcases hEkBdAll ek' hek' with hprev | rfl
                      · rw [hbd_pre] at hprev; exact List.mem_cons_of_mem _ (hSeen ek' hprev)
                      · rw [hek_gam]; exact List.mem_cons_self⟩
                | messageDecrypt me stateIdx msgIdx pqI sI =>
                  refine hdec_common stateIdx msgIdx (fun raw hraw => messageDecrypt_ok_macLenOk hok_s hraw)
                    (bobDoneBaseKeys_eq_of_ne_bobStart hcl_s (fun _ _ _ _ _ _ _ h => by cases h) (fun _ => hok_s)) ?_ hpath0 id
                  obtain ⟨_, raw, _, _, _, hraw, _, _, _⟩ := messageDecrypt_run_shape hok_s
                  have h1' : inp0 :: (drs0 ++ outs0) = stepView (Step.messageDecrypt me stateIdx msgIdx pqI sI) tr0' (runWrapped ev0) := by rw [← hv_split, hvis_s]
                  unfold stepView at h1'; simp only [hok_s, ↓reduceIte, decVis, hraw, Option.map_some, Option.toList_some, List.cons_append, List.nil_append] at h1'
                  exact ⟨raw, hraw, (List.cons.inj h1').1⟩
                | messageDecryptSkipped me stateIdx msgIdx skIdx pqI sI =>
                  refine hdec_common stateIdx msgIdx (fun raw hraw => messageDecryptSkipped_ok_macLenOk hok_s hraw)
                    (bobDoneBaseKeys_eq_of_ne_bobStart hcl_s (fun _ _ _ _ _ _ _ h => by cases h) (fun _ => hok_s)) ?_ hpath0 id
                  obtain ⟨_, raw, _, _, _, _, _, _, _, _, _, _, _, _, hraw, _, _, _, _, _, _, _⟩ := messageDecryptSkipped_run_shape hok_s
                  have h1' : inp0 :: (drs0 ++ outs0) = stepView (Step.messageDecryptSkipped me stateIdx msgIdx skIdx pqI sI) tr0' (runWrapped ev0) := by rw [← hv_split, hvis_s]
                  unfold stepView at h1'; simp only [hok_s, ↓reduceIte, decVis, hraw, Option.map_some, Option.toList_some, List.cons_append, List.nil_append] at h1'
                  exact ⟨raw, hraw, (List.cons.inj h1').1⟩
                | _ => exact False.elim hfits_s
            have hRunN : RunMatchesKeygen interp CryptoGames.MLKEM.kyber1024KeyPair ks SN gN
                trN' (shiftStep L₀ Δ s) evKg (v.map (shiftVisEntry L₀ Δ)) idsKg bobBk :=
              ⟨by rw [shiftStep_cls]; exact hcls_s,
               by rw [shiftStep_party?, hRunBasic.1]; exact hparty_s,
               by rw [hRunBasic.2.1]; cases hce : ev0.cmd <;> (rw [hce] at hfits_s; cases s <;> exact hfits_s),
               by cases s with
                  | aliceStart _ _ _ _ _ => dsimp only [MatchesSetupPeerKg, shiftStep]; rw [hB]; exact hpeer_s
                  | bobStart _ _ _ _ _ _ _ => dsimp only [MatchesSetupPeerKg, shiftStep]; rw [hA]; exact hpeer_s
                  | _ => trivial,
               by rw [hokN]; exact hok_s, hexitKg, by rw [hvis_s, hWrapView],
               shiftVisEntry L₀ Δ inp0, drs0.map (shiftVisEntry L₀ Δ), outs0.map (shiftVisEntry L₀ Δ),
               by rw [hv_split]; simp [List.map_cons, List.map_append],
               hCoreStep.1, hDrawsN, hOutsN, hCoreStep.2.1, hCoreStep.2.2.1⟩
            have ⟨hmRest, hSendRest⟩ := ih rest0 (nextBundleIdsKg idsKg evKg) (nextBundleIds ids0 ev0)
              (nextBobBaseKeyKg ks bobBk (.run evKg))
              (match evKg.exit, evKg.cmd with
               | some (0, _), .recv _ =>
                 if evKg.party = ks.bob then
                   match parsePreKeyWire evKg.input with
                   | some p => p.baseKey.take 33 :: seenBks | none => seenBks
                 else seenBks
               | _, _ => seenBks)
              (s.next tr0') ((shiftStep L₀ Δ s).next trN') ss' vs
              hEvRest hBkRest hr_s hts_s hwf_ss hns_ss hCoreStep.2.2.2.1 hCoreStep.2.2.2.2 hRest
            refine ⟨by rw [List.map_append, List.map_cons, List.map_append]
                       exact MatchesEventsAtKeygen.run1 (hpre_map_inv hpre) hRunN hmRest,
              fun v' hv' hk' => by
                rcases List.mem_append.mp hv' with h1 | h2
                · exact (hv_all v' h1).2.2.1 hk'
                · exact hSendRest v' h2 hk'⟩

/-- **Main Explanation Shift Lift:**
Lifts ANY legacy clean explanation
`Explains (patchInterpForKeygen interp w seedB) (compRecordsReal interp' w) (bridgeSem interp ks) g0 ss0 vis0 evs0`
onto `ExplainsKeygen` on `(realOpaqueSem interp, shiftGhost ks L₀ Δ g0, ss0.map (shiftStep L₀ Δ), vis0.map (shiftVisEntry L₀ Δ))`.
Handles `withOpk ∈ {false, true}`, `.clear "alice"`, `.env (.leak ...)`, and arbitrary `seed`. -/
theorem explainsKeygen_of_shift
    {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation} {ks : KeygenSetup} {w : PQXDHSpqrSetup}
    {kb : KeygenBoot Rel ks}
    {g0 : Ghost} {ss0 : List Step} {vis0 : List VisEntry}
    {evsKg : List CliEventKg} {evs0 : List CliEvent}
    (hc : ExternContractsHoldKeygen interp)
    (hreal : RealPrimsMatchKg interp)
    (hKwf : KeygenSetupWF ks)
    (hPub : KeygenPublicMatches interp ks (realOpaqueSem interp) kb)
    (hcompat : KeygenCompatLegacy ks w kb.rawDirA kb.rawDirB)
    (hevCompat : checkEventsCompat ks w evsKg evs0 = true)
    (hBobBk : checkBobBaseKeyConsistent ks evsKg = true)
    (hNetSafe : StepsNetSafe ss0)
    (hex0 : Explains (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
      (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w)
      (bridgeSem interp ks) g0 ss0 vis0 evs0) :
    ExplainsKeygen interp CryptoGames.MLKEM.kyber1024KeyPair ks kb
      (realOpaqueSem interp)
      (shiftGhost ks (baseLen w.withOpk) (extraDelta w.withOpk) g0)
      (ss0.map (shiftStep (baseLen w.withOpk) (extraDelta w.withOpk)))
      (vis0.map (shiftVisEntry (baseLen w.withOpk) (extraDelta w.withOpk)))
      evsKg := by
  obtain ⟨hgs0, hGwf0, hRun0, hMatch0⟩ := hex0
  have hA : ks.alice = "alice" := hcompat.1; have hB : ks.bob = "bob" := hcompat.2.1
  have hNe : ("alice" : Participant) ≠ "bob" := by decide
  have hnA : ks.nA = 0 := hcompat.2.2.2.2.1
  have hnB : ks.nB = if w.withOpk then 1 else 0 := hcompat.2.2.2.2.2.1
  let r0 := compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w
  have hsetup := shiftTraceRel_setup ks r0 hA hB hNe hnA hnB
  have hts0 := traceShiftSafe_setup r0 hNe
  have hbd0 := bobDoneBaseKeys_setupTrace r0 hNe
  have hsh0 := stepsShiftOk_of_matchesEventsAt hMatch0
  have ⟨hMatchN, hSendOk⟩ := matchesEventsAtKeygen_of_shift_aux hc hcompat hgs0
    evsKg evs0 none none none [] (setupTrace r0) (setupTraceN ks) ss0 vis0
    hevCompat hBobBk hsetup hts0 hRun0.2.2.1 hNetSafe
    (fun _ h => by cases h) (fun _ h => by rw [hbd0] at h; cases h) hMatch0
  exact ⟨hPub, ghostAndSemMatchKeygenSetup_shiftGhost hreal hcompat hgs0,
    ghostWFKeygen_shiftGhost hcompat hGwf0 hSendOk,
    modelRunWFN_of_shift hKwf hA hB hNe hnA hnB hRun0 hsh0, hMatchN⟩

/-! ### Determinism of `vis` in `MatchesEventsAtKeygen` (for `¬ ReadCollisionKeygen`) -/

private theorem split_invisible_unique {pre1 pre2 ss1 ss2 : List Step} {s1 s2 : Step}
    (h1 : ∀ x ∈ pre1, x.cls = .invisible) (h2 : ∀ x ∈ pre2, x.cls = .invisible)
    (hs1 : s1.cls ≠ .invisible) (hs2 : s2.cls ≠ .invisible)
    (heq : pre1 ++ s1 :: ss1 = pre2 ++ s2 :: ss2) :
    pre1 = pre2 ∧ s1 = s2 ∧ ss1 = ss2 := by
  induction pre1 generalizing pre2 with
  | nil =>
    cases pre2 with
    | nil => simp only [List.nil_append, List.cons.injEq] at heq; exact ⟨rfl, heq.1, heq.2⟩
    | cons x _ => simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
                  exact False.elim (hs1 (heq.1 ▸ h2 x List.mem_cons_self))
  | cons y ys ih =>
    cases pre2 with
    | nil => simp only [List.cons_append, List.nil_append, List.cons.injEq] at heq
             exact False.elim (hs2 (heq.1.symm ▸ h1 y List.mem_cons_self))
    | cons x xs =>
      simp only [List.cons_append, List.cons.injEq] at heq; rcases heq with ⟨rfl, htail⟩
      obtain ⟨rfl, rfl, rfl⟩ := ih (fun z hz => h1 z (List.mem_cons_of_mem _ hz))
        (fun z hz => h2 z (List.mem_cons_of_mem _ hz)) htail
      exact ⟨rfl, rfl, rfl⟩

theorem matchesEventsAtKeygen_prepend_invisible
    {interp : ExternInterpretation} {kemKeyGen : HwBytes → HwBytes × HwBytes}
    {ks : KeygenSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {initIds : Option BundlePreKeyIdsKg} {bobBk : Option HwBytes}
    {tr : ExecTrace} {pre ss : List Step} {evs : List CliEventKg} {vis : List VisEntry}
    (hpre : ∀ x ∈ pre, x.cls = .invisible)
    (hm : MatchesEventsAtKeygen interp kemKeyGen ks S g initIds bobBk (runSteps pre tr) ss evs vis) :
    MatchesEventsAtKeygen interp kemKeyGen ks S g initIds bobBk tr (pre ++ ss) evs vis := by
  generalize htr : runSteps pre tr = tr' at hm
  have hmem : ∀ {p1 p2 : List Step}, (∀ x ∈ p1, x.cls = .invisible) → (∀ x ∈ p2, x.cls = .invisible) →
      ∀ x ∈ p1 ++ p2, x.cls = .invisible := fun ha hb x hx =>
    (List.mem_append.mp hx).elim (ha x) (hb x)
  induction hm generalizing pre tr with
  | nil hinv => exact MatchesEventsAtKeygen.nil (hmem hpre hinv)
  | run1 hpre' hRun hRest =>
    subst htr; rw [← List.append_assoc]
    exact MatchesEventsAtKeygen.run1 (hmem hpre hpre') (by rwa [runSteps_append]) (by rwa [runSteps_append])
  | run0 hpre' hRej hRest =>
    subst htr; rw [← List.append_assoc]
    exact MatchesEventsAtKeygen.run0 (hmem hpre hpre') hRej (by rwa [runSteps_append])
  | env hpre' hEnv hRest =>
    subst htr; rw [← List.append_assoc]
    exact MatchesEventsAtKeygen.env (hmem hpre hpre') (by rwa [runSteps_append]) (by rwa [runSteps_append])
  | clear _ ih => exact MatchesEventsAtKeygen.clear (ih hpre htr)

private theorem envMatchesKeygen_cls_ne_inv
    {interp : ExternInterpretation} {kemKeyGen : HwBytes → HwBytes × HwBytes}
    {ks : KeygenSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {tr : ExecTrace} {s : Step} {ev : EnvEvent} {v : List VisEntry}
    (hEnv : EnvMatchesKeygen interp kemKeyGen ks S g tr s ev v) : s.cls ≠ .invisible := by
  cases ev with
  | leak _ _ | breakDH | breakKEM => rw [hEnv.1]; decide
  | invertDH _ _ | invertKEM _ _ => obtain ⟨_, rfl, _⟩ := hEnv; intro h; cases h
  | registerCorrupt _ _ => exact False.elim hEnv

private theorem envMatchesKeygen_vis_eq
    {interp : ExternInterpretation} {kemKeyGen : HwBytes → HwBytes × HwBytes}
    {ks : KeygenSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {tr : ExecTrace} {s : Step} {ev : EnvEvent} {v1 v2 : List VisEntry}
    (h1 : EnvMatchesKeygen interp kemKeyGen ks S g tr s ev v1)
    (h2 : EnvMatchesKeygen interp kemKeyGen ks S g tr s ev v2) : v1 = v2 := by
  cases ev with
  | leak _ _ => rw [h1.2.2.2.1, h2.2.2.2.1]
  | breakDH | breakKEM => rw [h1.2, h2.2]
  | invertDH _ _ | invertKEM _ _ =>
    obtain ⟨_, rfl, _, _, hv1, _⟩ := h1; obtain ⟨_, _, _, _, hv2, _⟩ := h2; rw [hv1, hv2]
  | registerCorrupt _ _ => exact False.elim h1

/-- `MatchesEventsAtKeygen` uniquely determines `vis` from `(tr, ss, evs)`. -/
theorem matchesEventsAtKeygen_vis_unique
    {interp : ExternInterpretation} {kemKeyGen : HwBytes → HwBytes × HwBytes}
    {ks : KeygenSetup} {S : OpaqueSymbolSemantics} {g : Ghost} :
    ∀ {evs : List CliEventKg} {ids1 ids2 : Option BundlePreKeyIdsKg}
      {bk1 bk2 : Option HwBytes} {tr : ExecTrace} {ss : List Step} {vis1 vis2 : List VisEntry},
      MatchesEventsAtKeygen interp kemKeyGen ks S g ids1 bk1 tr ss evs vis1 →
      MatchesEventsAtKeygen interp kemKeyGen ks S g ids2 bk2 tr ss evs vis2 →
      vis1 = vis2
  | [], _, _, _, _, _, _, _, _, h1, h2 => by cases h1; cases h2; rfl
  | .clear _ :: _, _, _, _, _, _, _, _, _, .clear h1', .clear h2' =>
    matchesEventsAtKeygen_vis_unique h1' h2'
  | .env _ :: _, _, _, _, _, _, _, _, _, h1, h2 => by
    cases h1 with
    | env hpre1 hEnv1 hRest1 =>
      rename_i pre1 s1 ss1 v1 vs1
      generalize hss : pre1 ++ s1 :: ss1 = ssAll at h2
      cases h2 with
      | env hpre2 hEnv2 hRest2 =>
        obtain ⟨rfl, rfl, rfl⟩ := split_invisible_unique hpre1 hpre2
          (envMatchesKeygen_cls_ne_inv hEnv1) (envMatchesKeygen_cls_ne_inv hEnv2) hss
        rw [envMatchesKeygen_vis_eq hEnv1 hEnv2, matchesEventsAtKeygen_vis_unique hRest1 hRest2]
  | .run _ :: _, _, _, _, _, _, _, _, _, h1, h2 => by
    cases h1 with
    | run1 hpre1 hRun1 hRest1 =>
      rename_i pre1 s1 ss1 v1 vs1
      generalize hss : pre1 ++ s1 :: ss1 = ssAll at h2
      cases h2 with
      | run0 _ hRej2 _ => obtain ⟨out, hout⟩ := hRun1.2.2.2.2.2.1; exact False.elim (hRej2 out hout)
      | run1 hpre2 hRun2 hRest2 =>
        obtain ⟨rfl, rfl, rfl⟩ := split_invisible_unique hpre1 hpre2
          (by rw [hRun1.1]; decide) (by rw [hRun2.1]; decide) hss
        rw [hRun1.2.2.2.2.2.2.1.trans hRun2.2.2.2.2.2.2.1.symm, matchesEventsAtKeygen_vis_unique hRest1 hRest2]
    | run0 hpre1 hRej1 hRest1 =>
      rename_i pre1 ss1
      generalize hss : pre1 ++ ss1 = ssAll at h2
      cases h2 with
      | run1 _ hRun2 _ => obtain ⟨out, hout⟩ := hRun2.2.2.2.2.2.1; exact False.elim (hRej1 out hout)
      | run0 hpre2 _ hRest2 =>
        have hm1 := matchesEventsAtKeygen_prepend_invisible hpre1 hRest1
        have hm2 := matchesEventsAtKeygen_prepend_invisible hpre2 hRest2
        rw [← hss] at hm2; exact matchesEventsAtKeygen_vis_unique hm1 hm2

theorem matchesEventsKeygen_vis_unique
    {interp : ExternInterpretation} {kemKeyGen : HwBytes → HwBytes × HwBytes}
    {ks : KeygenSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {tr : ExecTrace} {ss : List Step} {evs : List CliEventKg} {vis1 vis2 : List VisEntry}
    (h1 : MatchesEventsKeygen interp kemKeyGen ks S g tr ss evs vis1)
    (h2 : MatchesEventsKeygen interp kemKeyGen ks S g tr ss evs vis2) :
    vis1 = vis2 :=
  matchesEventsAtKeygen_vis_unique h1 h2

/-! ### Lifting `ModelAcceptsTermAfterAttackerSends` (`ext = []`) -/

/-- Direct `ext = []` lift for `ModelAcceptsTermAfterAttackerSendsKg` when `ss0 ++ [m]` explains
`evs₁0 ++ [.run ev0]` (covers `EvictedChainSkippedKey`, `RecvChainPrivRetained`, etc.). -/
theorem modelAccepts_of_step_shift
    {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation} {ks : KeygenSetup} {w : PQXDHSpqrSetup}
    {kb : KeygenBoot Rel ks}
    {g0 g₁ : Ghost} {ss0 : List Step} {m : Step} {msgIdx : Nat} {vis₁ : List VisEntry}
    {evs₁Kg : List CliEventKg} {evs₁0 : List CliEvent} {evKg ev0 : RunEvent} {t0 : DY.Bytes}
    (hc : ExternContractsHoldKeygen interp)
    (hreal : RealPrimsMatchKg interp)
    (hKwf : KeygenSetupWF ks)
    (hPub : KeygenPublicMatches interp ks (realOpaqueSem interp) kb)
    (hcompat : KeygenCompatLegacy ks w kb.rawDirA kb.rawDirB)
    (hevCompat : checkEventsCompat ks w (evs₁Kg ++ [.run evKg]) (evs₁0 ++ [.run ev0]) = true)
    (hBobBk : checkBobBaseKeyConsistent ks (evs₁Kg ++ [.run evKg]) = true)
    (hNetSafe : StepsNetSafe (ss0 ++ [m]))
    (hdec : m.decryptMsgIdx? = some msgIdx)
    (haddr : g₁.addr = g0.addr)
    (hsigma : ∀ i < (runTrace (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w) ss0).length,
      g₁.σ i = g0.σ i)
    (hsent : (runTrace (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w) ss0).getMessageSentAt msgIdx = some t0)
    (hexNext : Explains (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
      (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w)
      (bridgeSem interp ks) g₁ (ss0 ++ [m]) vis₁ (evs₁0 ++ [.run ev0])) :
    ModelAcceptsTermAfterAttackerSendsKg interp CryptoGames.MLKEM.kyber1024KeyPair ks kb
      (realOpaqueSem interp)
      (shiftGhost ks (baseLen w.withOpk) (extraDelta w.withOpk) g0)
      (ss0.map (shiftStep (baseLen w.withOpk) (extraDelta w.withOpk)))
      evs₁Kg evKg (shiftTerm (baseLen w.withOpk) (extraDelta w.withOpk) t0) := by
  let L₀ := baseLen w.withOpk; let Δ := extraDelta w.withOpk
  let r0 := compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w
  have hsetup := shiftTraceRel_setup ks r0 hcompat.1 hcompat.2.1 (show ("alice" : Participant) ≠ "bob" by decide)
    hcompat.2.2.2.2.1 hcompat.2.2.2.2.2.1
  have hsh0 := (stepsShiftOk_append.mp (stepsShiftOk_of_matchesEventsAt hexNext.2.2.2)).1
  have hwf0 := (TraceRunKit.stepsWF_append.mp hexNext.2.2.1.2.2.1).1
  have hr_ss0 := (sim_steps ss0 hsetup hwf0 hsh0).2
  have hexKg := explainsKeygen_of_shift hc hreal hKwf hPub hcompat hevCompat hBobBk hNetSafe hexNext
  refine ⟨[], shiftStep L₀ Δ m, shiftIdx L₀ Δ msgIdx, shiftGhost ks L₀ Δ g₁,
    vis₁.map (shiftVisEntry L₀ Δ), by simp,
    by rw [shiftStep_decryptMsgIdx?, hdec]; rfl,
    by funext t; dsimp only [shiftGhost]; rw [haddr], ?_, ?_, ?_⟩
  · intro i hi; funext sz; unfold shiftGhost; dsimp only [L₀, Δ]
    have hlenN : (runTraceN ks (ss0.map (shiftStep (baseLen w.withOpk) (extraDelta w.withOpk)))).length =
        (runTrace (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w) ss0).length +
          extraDelta w.withOpk := hr_ss0.lenN_eq
    have hlen0_ge : baseLen w.withOpk ≤
        (runTrace (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w) ss0).length :=
      hr_ss0.len0_ge
    rw [hlenN] at hi
    by_cases hlt : i < baseLen w.withOpk
    · simp only [hlt, ↓reduceIte]; split
      · rfl
      · exact congrFun (hsigma i (by omega)) sz
    · by_cases hlt2 : i < baseLen w.withOpk + extraDelta w.withOpk
      · simp only [hlt, hlt2, ↓reduceIte]
      · simp only [hlt, hlt2, ↓reduceIte]; exact congrFun (hsigma (i - extraDelta w.withOpk) (by omega)) sz
  · simp only [List.map_nil, List.append_nil]
    have hnet := hr_ss0.net_eq msgIdx
    change (runTraceN ks (ss0.map (shiftStep L₀ Δ))).getMessageSentAt (shiftIdx L₀ Δ msgIdx) =
      ((runTrace r0 ss0).getMessageSentAt msgIdx).map (shiftTerm L₀ Δ) at hnet
    rw [hnet, hsent]; rfl
  · simp only [List.map_nil, List.append_nil]
    simpa [List.map_append, List.map_cons, List.map_nil] using hexKg

end BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftExplain
