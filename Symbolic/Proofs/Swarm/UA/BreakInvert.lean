/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Refinement.Composed.Cli.Model -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Cli.HooksBridge -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Sem -- proof-setup: allow-public-import
import DyLeanLemmas.DY.ALaCarte.Basic
import DyLeanLemmas.DY.Actions.ProtocolEvent
import DyLeanLemmas.DY.Bytes.Basic
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Manipulation
import DyLeanLemmas.DY.Trace.Monad
import Symbolic.Proofs.SpecLemmas.Refinement.Composed.Steps
import Symbolic.Proofs.Swarm.CREF.Cli.World.TurnPure
import Symbolic.Proofs.Swarm.CREF.Initiate.InitOk35Pure
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.Swarm.CREF.TR.FreshSigma
import Symbolic.Proofs.Swarm.CREF.TR.PQGamma
import Symbolic.Proofs.Swarm.CREF.TR.PQLeak
import Symbolic.Proofs.Swarm.CREF.TR.RecvRep
import Symbolic.Proofs.Swarm.CREF.TRView
import Symbolic.Proofs.Swarm.CREF.Xpl.StepsMix
import Symbolic.Proofs.Swarm.Coinsplit.Lift.Defs
import Symbolic.Proofs.Swarm.SharedLowHelpers
import Symbolic.Proofs.Swarm.UA.Assembly
import Symbolic.Proofs.Swarm.UA.BI.Step
import Symbolic.Proofs.Swarm.UA.Base
import Symbolic.Proofs.Swarm.UA.Core.VariantDefs
import Symbolic.Proofs.Swarm.UA.PendingPreKey
import Symbolic.Proofs.Swarm.UA.SendCore
import Symbolic.Proofs.Swarm.UA.SlotInit
import Symbolic.Proofs.Swarm.UA.SlotInitTransfer
import Symbolic.Proofs.Swarm.UA.SlotRecvW
import Symbolic.Proofs.Swarm.UA.SlotRpkNO
import Symbolic.Proofs.Swarm.UA.SlotRpkProm
import Symbolic.Proofs.Swarm.UA.XlateExcW
import Symbolic.Proofs.Swarm.UA.XlateInv
import Symbolic.Proofs.Swarm.UA.XlateMovesToCli

/-!
# CLI Refinement with Break, Invert, and Leak Events

Proves `interpOfParams` transport, guarded break/invert/leak environment preservation
(`uab_env`, `uab_leak`), and retired break moves (`brkMovesExist`), assembling
`comp_refines_cli_model_ua_b`.
-/

public section

set_option autoImplicit false

namespace Symbolic.Proofs.Swarm.UA.BreakInvert

open scoped _root_.DY.Libsignal.Composed _root_.DY.Libsignal.Composed.Refinement
cref_hide_foreign_instances

open CryptoProofLib.Refinement (ExternInterpretation)
open _root_.DY (Participant ExecTrace Trace Traceful ExecTraceTypes)
open _root_.DY.DiffieHellman (dhPk)
open _root_.DY.Libsignal (HwBytes)
open _root_.DY.Libsignal.Rust (SessionRec ChainRec)
open _root_.DY.Libsignal.HwEvents (EnvEvent CliEvent)
open _root_.DY.Libsignal.PQXDH (PQXDHEvent)
open _root_.DY.Libsignal.TripleRatchet (TRState anyEventOnTrace anyEventOnTrace_eq_at?)
open _root_.DY.Libsignal.Composed.Refinement
open _root_.DY.Libsignal.Composed.Refinement.Cli
open _root_.DY.Libsignal.Composed.Refinement.Cli.ParD3
  (PqTurnSim1A pqTurnSim1A_init pqTurnSim1A_opkUsed_eq keyInDirs_iff_keyInDirsV1_clean)
open CryptoVerification.E2E (PEParams)
open Symbolic.Swarm.CREF (SemReady compSemOf compSemOf_ready Runs ini_NetE at?_append_self
  at?_ge_length getMessageSentAt_of_at? setupPublic_6 setupTrace_at?_20)
open Symbolic.Swarm.CREF.TR
  (PureTRSlots exposeKey_next_eq exposeSpqr_next_eq exposeSkipped_next_eq
   setupTrace_state_entries setupPublic_8_eq compromise_vis gamma_setupSecret
   keyInRecord_of_recordBytes_eq eraseSkipped eraseUnmodelled sessionOf serializedKey
   visOf_exposeKey_rk visOf_exposeKey_dhs visOf_exposeKey_cks visOf_exposeKey_ckr
   visOf_exposeSkipped visOf_exposeSpqr)
open Symbolic.Swarm.CREF.TR.FreshSigma (at?_eq_some_of_getLocalState_some)
open Symbolic.Swarm.CREF.Cli (interpOfParams initDirs_interpOfParams gamma_interpOfParams
  gamma'_interpOfParams pubBytes_interpOfParams kyberDecapsBytes_interpOfParams
  kyberEncapsBytes_interpOfParams)
open Symbolic.Swarm.CREF.CliPure
  (pureStripPrev pureStripBytes_recordBytes keyInRecord_pureStripPrev trRecordStateInv_pureStripPrev)
open Symbolic.Swarm.Coinsplit.Lift (CliLiveAtCli explainsCli_toClean)
open Symbolic.Swarm.Coinsplit.Lift.L02 (init_clear_leak)
open Symbolic.Proofs.Swarm.UA.Defs
  (flatEvent flatEvents callsOf SchedFits UAEnvSpecB UALeakSpecB XlateInvSpecM)
open Symbolic.Proofs.Swarm.UA.Base (callsOf_append flatEvents_nil flatEvents_append)
open Symbolic.Proofs.Swarm.UA.PendingPreKey
  (aliceRecordPendingInSession_of_explainsM_append stepsWF_le)
open Symbolic.Proofs.Swarm.UA.Core.VariantDefs (collisionAtCliM_append BrkMovesExist)
open Symbolic.Proofs.Swarm.UA.BI.Step
  (stepIn_preCond_of stepIn_next preCond_breakDH preCond_breakKEM next_breakDH next_breakKEM
   next_network ok_invertDH_eq next_invertDH_eq ok_invertKEM_eq next_invertKEM_eq
   explains_snoc_env_with_pre explains_snoc_env explains_snoc_env_silent)
open Symbolic.Proofs.Swarm.UA.SlotInitTransfer (runSteps_le)
open Symbolic.Proofs.Swarm.UA.Assembly (init_wM alicePending_init uaTracesB_refines)

/-! ## `interpOfParams` Transport -/

private theorem matchesEventsAt_imp {i₁ i₂ : ExternInterpretation}
    (hrm : @RunMatches i₁ = @RunMatches i₂) (hem : @EnvMatches i₁ = @EnvMatches i₂)
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost} {initIds : Option BundlePreKeyIds}
    {tr : ExecTrace} {ss : List Step} {evs : List CliEvent} {vis : List VisEntry}
    (hm : MatchesEventsAt i₁ r S g initIds tr ss evs vis) :
    MatchesEventsAt i₂ r S g initIds tr ss evs vis := by
  induction hm with
  | nil hpre => exact .nil hpre
  | run1 hpre hrun _ ih => exact .run1 hpre (hrm ▸ hrun) ih
  | run0 hpre hrej _ ih => exact .run0 hpre hrej ih
  | env hpre henv _ ih => exact .env hpre (hem ▸ henv) ih

private theorem interpOfParams_xport (interp : ExternInterpretation) (P : PEParams) :
    Explains (interpOfParams interp P) = Explains interp ∧
    CollisionAfterExplainedPrefix (interpOfParams interp P) =
      CollisionAfterExplainedPrefix interp := by
  have hbme : @BytesMatchEntry (interpOfParams interp P) = @BytesMatchEntry interp := by
    funext r S g k b v initIds
    simp only [BytesMatchEntry, PreKeyBundleLayoutMatches, BundleSignedKeysMatch, SendMatches,
      PreKeyRecvOpkMatches, PreKeyRecvMatches, gamma_interpOfParams, pubBytes_interpOfParams]
  have hrm : @RunMatches (interpOfParams interp P) = @RunMatches interp := by
    funext r S g tr s ev vis initIds
    simp only [RunMatches, DrawsMatch, OutputsMatch, ReadsFaithfully, PathFaithfulAt,
      recvRepresentationsOn, preKeyRepresentationsOn, PreKeyRecvMatches, FaithfulInner,
      hbme, gamma_interpOfParams, pubBytes_interpOfParams]
  have hem : @EnvMatches (interpOfParams interp P) = @EnvMatches interp := by
    funext r S g tr s ev vis; cases ev <;> simp only [EnvMatches, gamma_interpOfParams, hbme]
  have hme : @MatchesEventsAt (interpOfParams interp P) = @MatchesEventsAt interp := by
    funext r S g initIds tr ss evs vis
    exact propext ⟨matchesEventsAt_imp hrm hem, matchesEventsAt_imp hrm.symm hem.symm⟩
  have hex : Explains (interpOfParams interp P) = Explains interp := by
    funext r S g ss vis evs
    exact propext (by simp only [Explains, MatchesEvents, GhostAndSemMatchSetup,
      gamma_interpOfParams, kyberDecapsBytes_interpOfParams, hme])
  have hrc : RecvCollisionOn (interpOfParams interp P) = RecvCollisionOn interp := by
    funext r S g tr vis salts t
    simp only [RecvCollisionOn, MemoCollisionOn, whisperTrials, MacTagForgeryOrCollision,
      UnknownSeedMacGuess, TruncatedMacSeedCollision, gamma_interpOfParams, gamma'_interpOfParams]
  have hkmo : KyberMismatchOn (interpOfParams interp P) = KyberMismatchOn interp := by
    funext r S g p x
    simp only [KyberMismatchOn, gamma_interpOfParams,
      kyberEncapsBytes_interpOfParams, kyberDecapsBytes_interpOfParams]
  have hsrc : StepReadsCollisionOn (interpOfParams interp P) = StepReadsCollisionOn interp := by
    funext r S g tr vis₁ salts input ms; cases ms <;> simp only [StepReadsCollisionOn, hrc, hkmo]
  refine ⟨hex, ?_⟩
  funext r S evs
  exact propext (by simp only [CollisionAfterExplainedPrefix, NextEventCollides, KnownBaseKeyOn,
    SignalMsgAcceptedOnlyViaCollision, RepresentationsCollideOrAcceptedCollide,
    ModelAcceptsTermAfterAttackerSends, PreKeyStartCollidesOrRejects, PrefixExplainingGhosts,
    ReadCollisionCli, MatchesEvents, ReselectCollisionOn,
    BobSessionStartCollidesOrImplicitRejectsOn, MemoCollisionOn, MacTagForgeryOrCollision,
    UnknownSeedMacGuess, TruncatedMacSeedCollision, recvRepresentationsOn, preKeyRepresentationsOn,
    PreKeyRecvMatches, FaithfulInner, gamma_interpOfParams, gamma'_interpOfParams,
    pubBytes_interpOfParams, hbme, hme, hex, hrc, hkmo, hsrc])

/-! ## Shared Trace & Prefix Helpers -/

private theorem at?_some_of_le {E : Type} [ExecTraceTypes.Has E] {t T : ExecTrace} (hle : t ≤ T)
    {j : Nat} {x : E} (h : (t.at? j : Option E) = some x) :
    j < T.length ∧ (T.at? j : Option E) = some x := by
  have hT : (T.at? j : Option E) = some x := by
    have h' := Trace.at?_le (EntryT := E) t T j hle; rwa [h] at h'
  exact ⟨by by_contra hge; simp [Trace.at?, hge] at hT, hT⟩

private theorem eq_append_cons_of_snoc {α : Type} {xs ys zs ext : List α} {a : α}
    (h : xs ++ ext = ys ++ a :: zs) (ha : a ∉ ext) : ∃ zs', xs = ys ++ a :: zs' := by
  rcases List.append_eq_append_iff.mp h with ⟨_, _, h2⟩ | ⟨_ | ⟨_, cs⟩, h1, h2⟩
  · exact absurd (by rw [h2]; simp) ha
  · simp only [List.nil_append] at h2; exact absurd (by rw [← h2]; simp) ha
  · simp only [List.cons_append] at h2; injection h2 with hc _; subst hc; exact ⟨cs, h1⟩

private theorem not_readCollision_snoc_env {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ss ext : List Step} {evs : List CliEvent} {e : EnvEvent}
    (hext_np : ∀ x ∈ ext, x.cls ≠ .party)
    (hnrc₀ : ¬ ReadCollisionCli interp r S g ss evs) :
    ¬ ReadCollisionCli interp r S g (ss ++ ext) (evs ++ [.env e]) := by
  rintro ⟨evs₁, ev, evs₂, ss₁, ss₂, m, vis₁, out, hevs, hss, hcmd, hexit, hm₁, hcol⟩
  obtain ⟨evs₂', hevs'⟩ := eq_append_cons_of_snoc hevs (by simp)
  obtain ⟨ss₂', hss'⟩ := eq_append_cons_of_snoc hss (fun hm =>
    hext_np m hm (Symbolic.Proofs.Swarm.UA.Base.stepReadsCollisionOn_cls_party hcol))
  exact hnrc₀ ⟨evs₁, ev, evs₂', ss₁, ss₂', m, vis₁, out, hevs', hss', hcmd, hexit, hm₁, hcol⟩

/-! ## Break and Invert Environment Steps (`uab_env`) -/

private theorem someEventB_mono {t T : ExecTrace} {p : PQXDHEvent → Bool} (hle : t ≤ T)
    (h : anyEventOnTrace PQXDHEvent t p = true) : anyEventOnTrace PQXDHEvent T p = true := by
  simp only [anyEventOnTrace_eq_at?] at h ⊢
  obtain ⟨i, _, hi⟩ := List.any_eq_true.mp h
  rcases hat : (t.at? i : Option (_root_.DY.ProtocolEvent.ExecEntryT PQXDHEvent)) with _ | e
  · simp [hat] at hi
  · simp only [hat] at hi; obtain ⟨hiT, hatT⟩ := at?_some_of_le hle hat
    exact List.any_eq_true.mpr ⟨i, List.mem_range.mpr hiT, by simp [hatT, hi]⟩

private theorem matchesEvents_pqBreakB {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {initIds : Option BundlePreKeyIds} {tr : ExecTrace}
    {ss : List Step} {evs : List CliEvent} {vis : List VisEntry}
    (eBreak : EnvEvent) (sBreak : Step) (evPQ : PQXDHEvent) (p : PQXDHEvent → Bool)
    (hs : ∀ tr' s' v', EnvMatches interp r S g tr' s' eBreak v' → s' = sBreak)
    (hnext : ∀ tr', sBreak.next tr' =
      tr'.append (⟨evPQ⟩ : _root_.DY.ProtocolEvent.ExecEntryT PQXDHEvent))
    (hp : p evPQ = true)
    (hme : MatchesEventsAt interp r S g initIds tr ss evs vis) (hmem : .env eBreak ∈ evs) :
    anyEventOnTrace PQXDHEvent (runSteps ss tr) p = true := by
  induction hme with
  | nil _ => cases hmem
  | @run1 _ _ _ _ _ _ _ _ _ _ _ _ ih =>
    rcases List.mem_cons.mp hmem with h | h; · cases h
    simpa only [runSteps_append, runSteps] using ih h
  | @run0 _ _ _ _ _ _ _ _ _ _ ih =>
    rcases List.mem_cons.mp hmem with h | h; · cases h
    simpa only [runSteps_append] using ih h
  | @env _ tr pre s ss' _ _ _ _ _ hem _ ih =>
    rcases List.mem_cons.mp hmem with h | h
    · injection h with hev; subst hev; have hseq := hs _ _ _ hem; subst s
      have hbr : anyEventOnTrace PQXDHEvent (sBreak.next (runSteps pre tr)) p = true := by
        rw [hnext, anyEventOnTrace_eq_at?, List.any_eq_true]
        exact ⟨(runSteps pre tr).length,
          List.mem_range.mpr (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]),
          by rw [Trace.at?_append]; exact hp⟩
      simpa only [runSteps_append, runSteps] using
        someEventB_mono (stepsWF_le ss' (sBreak.next (runSteps pre tr))) hbr
    · simpa only [runSteps_append, runSteps] using ih h

private theorem lastSent_append_net (tr : ExecTrace) (sk : _root_.DY.Bytes) :
    lastSent tr (tr.append (ini_NetE sk)) = some sk := by
  unfold lastSent
  have hlen : (tr.append (ini_NetE sk)).length = tr.length + 1 := by
    simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]
  simp only [show tr.length < (tr.append (ini_NetE sk)).length by omega, ↓reduceIte,
    show (tr.append (ini_NetE sk)).length - 1 = tr.length by omega]
  exact getMessageSentAt_of_at? (at?_append_self tr (ini_NetE sk))

private theorem uab_env : UAEnvSpecB := by
  intro interp P r _ _ hr _ _ _ evs e _ _ _ hbi hg _ hinv
  rcases hinv with hcol | ⟨hlive, hap, g₀, ss₀, vis₀, hex₀, hnrc₀⟩
  · exact Or.inl (collisionAtCliM_append (m := .full) _ hcol)
  · let i' := interpOfParams interp P; let S' := compSemOf i' r
    have hflat : flatEvent (.env e) = [] := by
      cases e with | leak _ _ | registerCorrupt _ _ => exact (hbi : False).elim | _ => rfl
    have hg' : InvertsGuarded i' r (evs ++ [.env e]) := by
      intro pre post e' heq; have h' := hg pre post e' heq
      cases e' with
      | invertDH _ _ => exact ⟨h'.1, h'.2.1, by rw [pubBytes_interpOfParams]; exact h'.2.2⟩
      | invertKEM _ _ => exact h' | _ => trivial
    have hstep : ∃ (ext : List Step) (v : List VisEntry), (∀ x ∈ ext, x.cls ≠ .party) ∧
        Explains i' r S' g₀ (ss₀ ++ ext) (vis₀ ++ v) (evs ++ [.env e]) := by
      let tr := runTrace r ss₀
      cases e with
      | leak _ _ | registerCorrupt _ _ => exact (hbi : False).elim
      | breakDH | breakKEM =>
        first
        | exact ⟨[.breakDH], [], fun x hx => by rw [List.mem_singleton.mp hx]; decide, by
            rw [List.append_nil]
            exact explains_snoc_env_silent hex₀ (preCond_breakDH _) trivial rfl ⟨rfl, rfl⟩⟩
        | exact ⟨[.breakKEM], [], fun x hx => by rw [List.mem_singleton.mp hx]; decide, by
            rw [List.append_nil]
            exact explains_snoc_env_silent hex₀ (preCond_breakKEM _) trivial rfl ⟨rfl, rfl⟩⟩
      | invertDH pk sk =>
        obtain ⟨hbr_mem, _, hpk⟩ :
            .env .breakDH ∈ evs ∧ HonestDHSecret r evs sk ∧ pk = pubBytes i' sk :=
          hg' evs [] (.invertDH pk sk) rfl
        let pkTerm : _root_.DY.Bytes := dhPk (litOf sk)
        let s_net : Step := .network pkTerm; let tr₁ : ExecTrace := s_net.next tr
        let s_inv : Step := .invertDH tr.length
        let v_inv : VisEntry := ⟨.leak, [litOf sk], .leakRecord, none⟩
        have htr₁_eq : tr₁ = tr.append (ini_NetE pkTerm) := next_network pkTerm tr
        have hbr_tr₁ : _root_.DY.Libsignal.PQXDH.brokenDHB tr₁ = true :=
          someEventB_mono (stepsWF_le [s_net] tr) (matchesEvents_pqBreakB .breakDH .breakDH
            .BrokenDH _ (fun _ _ _ hm => hm.1) next_breakDH rfl hex₀.2.2.2 hbr_mem)
        have hat_pk : (tr₁.at? tr.length : Option _root_.DY.Network.ExecEntryT) = some ⟨pkTerm⟩ := by
          rw [htr₁_eq, Trace.at?_append]
        have hrun : Runs (_root_.DY.Libsignal.PQXDH.invertDH tr.length) tr₁ tr₁.length
            (tr₁.append (ini_NetE (litOf sk))) := by
          unfold _root_.DY.Libsignal.PQXDH.invertDH
          refine Runs.bind (Runs.requireTracePredicate hbr_tr₁)
            (Runs.bind (Runs.ini_receiveMessage hat_pk) ?_)
          have hnorm : _root_.DY.X25519.normalizeX25519Key pkTerm = pkTerm := by
            unfold _root_.DY.X25519.normalizeX25519Key
            dsimp only [pkTerm, dhPk, _root_.DY.DiffieHellman.CanDH.dhPk]
            rw [DY.BytesView.view?_pack_eq_none _root_.DY.X25519.Variant.SubF]
          rw [hnorm]
          simp only [_root_.DY.Libsignal.PQXDH.extractDhSecretKey, pkTerm, dhPk,
            _root_.DY.BytesView.view_pack]
          exact Runs.sendMessage tr₁ (litOf sk)
        have hmsg_pk : (tr₁.getMessageSentAt tr.length).map (gamma i' S' g₀) = some pk := by
          rw [getMessageSentAt_of_at? hat_pk, Option.map_some]
          exact congrArg some (by
            dsimp only [pkTerm]
            rw [Symbolic.Swarm.CREF.TR.gamma_dhPk, Symbolic.Swarm.CREF.TR.RecvRep.gamma_litOf, hpk]
            rfl)
        have hem : EnvMatches i' r S' g₀ (runSteps [s_net] tr) s_inv (.invertDH pk sk) [v_inv] :=
          (⟨tr.length, rfl, by rw [ok_invertDH_eq, hrun.1]; rfl, hmsg_pk,
            by unfold invertEntry; rw [next_invertDH_eq, hrun.2, lastSent_append_net]; rfl,
            v_inv, rfl, ⟨rfl, litOf sk, rfl,
              Or.inl (Symbolic.Swarm.CREF.TR.RecvRep.gamma_litOf i' S' g₀ sk).symm⟩⟩ :
            EnvMatches i' r S' g₀ tr₁ s_inv (.invertDH pk sk) [v_inv])
        refine ⟨[s_net] ++ [s_inv], [v_inv],
          by intro x hx; simp at hx; rcases hx with rfl | rfl <;> nofun,
          explains_snoc_env_with_pre hex₀ (fun x hx => by rw [List.mem_singleton.mp hx]; rfl)
            ⟨stepIn_preCond_of _root_.DY.Network.reachability pkTerm tr
              (_root_.DY.DiffieHellman.attacker_knows_dhPk (litOf sk) tr
                (_root_.DY.Literal.attacker_knows_literalToBytes _ _)), trivial, trivial⟩
            (stepIn_preCond_of _root_.DY.Libsignal.PQXDH.invertDH.reachability tr.length tr₁ trivial)
            trivial rfl (fun ve hve => by rw [List.mem_singleton.mp hve]; exact ⟨nofun, nofun⟩) hem⟩
      | invertKEM pk sk =>
        obtain ⟨hbk_mem, rfl, rfl⟩ := hg' evs [] (.invertKEM pk sk) rfl
        have hbr : _root_.DY.Libsignal.PQXDH.brokenKEMB tr = true :=
          matchesEvents_pqBreakB .breakKEM .breakKEM .BrokenKEM _
            (fun _ _ _ hm => hm.1) next_breakKEM rfl hex₀.2.2.2 hbk_mem
        have hat20_pub : (tr.at? 20 : Option _root_.DY.Network.ExecEntryT) =
            some (ini_NetE (setupPublic r 6)) :=
          (at?_some_of_le (stepsWF_le ss₀ (setupTrace r)) (setupTrace_at?_20 r hr.1)).2
        have hat20 : (tr.at? 20 : Option _root_.DY.Network.ExecEntryT) =
            some (ini_NetE (_root_.DY.PQKem.CanPQKem.kemPk (randTerm 16 64))) := by
          rwa [setupPublic_6 r hr.1] at hat20_pub
        have hrun : Runs (_root_.DY.Libsignal.PQXDH.invertKEM 20) tr tr.length
            (tr.append (ini_NetE (randTerm 16 64))) := by
          unfold _root_.DY.Libsignal.PQXDH.invertKEM
          refine Runs.bind (Runs.requireTracePredicate hbr)
            (Runs.bind (Runs.ini_receiveMessage hat20) ?_)
          simp only [_root_.DY.PQKem.invertKemPublicKey, _root_.DY.PQKem.CanPQKem.kemPk,
            _root_.DY.BytesView.view_pack]
          exact Runs.bind ⟨by erw [_root_.DY.Traceful.run_mk]; rfl,
            by erw [_root_.DY.Traceful.run_mk]⟩ (Runs.sendMessage tr (randTerm 16 64))
        let v : VisEntry := ⟨.leak, [randTerm 16 64], .leakPq true, none⟩
        have hem : EnvMatches i' r S' g₀ tr (.invertKEM 20)
            (.invertKEM (r.opaqueBytes (setupPublic r 6)) r.kyberSecB) [v] :=
          ⟨20, rfl, by rw [ok_invertKEM_eq, hrun.1]; rfl,
            by rw [getMessageSentAt_of_at? hat20_pub, Option.map_some,
                 hex₀.1.2.1 (setupPublic r 6) (by simp [ProtocolSetup.pqpkPubTerm])],
            by unfold invertEntry; rw [next_invertKEM_eq, hrun.2, lastSent_append_net]; rfl,
            v, rfl, rfl, rfl⟩
        exact ⟨[.invertKEM 20], [v], fun x hx => by rw [List.mem_singleton.mp hx]; decide,
          explains_snoc_env hex₀
            (stepIn_preCond_of _root_.DY.Libsignal.PQXDH.invertKEM.reachability (20 : Nat) tr trivial)
            trivial rfl (fun ve hve => by rw [List.mem_singleton.mp hve]; exact ⟨by decide, by decide⟩)
            hem⟩
    obtain ⟨ext, v, hext_np, hex⟩ := hstep
    refine Or.inr ⟨?_, fun g ss vis hex' hnrc' =>
      aliceRecordPendingInSession_of_explainsM_append (m := .full) hr hex' hnrc'
        (fun _ hmem => by simp at hmem) rfl (fun ss₁ vis₁ => hap g ss₁ vis₁),
      g₀, ss₀ ++ ext, vis₀ ++ v, hex, not_readCollision_snoc_env hext_np hnrc₀⟩
    rw [flatEvents_append]
    simpa only [flatEvents, List.flatMap_cons, List.flatMap_nil, hflat, List.append_nil] using hlive

/-! ## Environment Leak Events (`uab_leak`) -/

private theorem leak_live {interp' : ExternInterpretation} {P : PEParams} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {who : List Participant} {ok : Nat → Bool}
    {t t_clean : CliTurn} {accepted : List HwBytes} {evs leaks : List CliEvent}
    (hr : ProtocolSetupWF r) (hsim : PqTurnSim1A interp' P r t t_clean accepted)
    (hleaks : LeaksFrom r t leaks)
    (hlive : CliLiveAtCli interp' r S who ok t_clean accepted (flatEvents evs)) :
    CliLiveAtCli interp' r S who ok t_clean accepted (flatEvents (evs ++ leaks)) := by
  rw [flatEvents_append]
  refine init_clear_leak.2.2 hr (fun m hm => ?_) hlive
  obtain ⟨e, he, hm_e⟩ := List.mem_flatMap.mp hm
  obtain ⟨p, k, hk, rfl⟩ := hleaks e he
  simp only [flatEvent, List.mem_singleton] at hm_e
  exact ⟨k, (keyInDirs_iff_keyInDirsV1_clean hsim).mp
    ((keyInDirs_iff_exists_keyInDir r hr.1 t k).mpr ⟨p, hk⟩), hm_e⟩

private theorem run_discard_snd {α : Type} (x : Traceful α) (tr : ExecTrace) :
    ((do let _ ← x; pure ()).run tr).2.val = (x.run tr).2.val := by
  rw [Traceful.run_bind]
  rcases x.run tr with ⟨_ | _, _⟩ <;> (simp -failIfUnchanged only [DY.Traceful.run_eq_1]; try rfl)

private theorem stepView_leak_eq_move_vis (s : Step) (mv : Move) {tr : ExecTrace}
    (hs : match s with
      | .compromiseIK _ _ | .compromiseSPK _ _ | .compromisePQSPK _ _ | .compromiseOPK _ _
      | .exposeKey _ _ _ | .exposeSpqr _ _ | .exposeSkipped _ => True
      | _ => False)
    (hm : match mv with
      | .compromiseIK _ _ | .compromiseSPK _ _ | .compromisePQSPK _ _ | .compromiseOPK _ _
      | .exposeKey _ _ _ | .exposeSpqr _ _ | .exposeSkipped _ => True
      | _ => False)
    (hnext : s.next tr = mv.next tr) : stepView s tr false = mv.vis tr := by
  cases s <;> (try cases hs) <;> cases mv <;> (try cases hm) <;>
    (unfold stepView Move.vis; dsimp only [List.filter_nil, List.nil_append]; rw [hnext]; split <;> rfl)

local macro "comp_case" fin:ident "," tr:ident "," cfg:term "," step:term "," arg:term ","
    term_e:term "," isPq:term "," vis_e:term "," bme_e:term : tactic =>
  `(tactic| exact $fin $step ⟨.leak, [$term_e], .leakPq $isPq, some ($tr).length⟩
      rfl trivial (fun _ h => (Option.some.inj h).symm)
      (stepIn_preCond_of $cfg $arg $tr trivial) trivial rfl
      ((stepView_leak_eq_move_vis $step $step trivial trivial
        ((stepIn_next $cfg $arg $tr).trans (run_discard_snd _ _).symm)).trans $vis_e)
      rfl $bme_e)

local macro "expose_case" fin:ident "," tr:ident "," cfg:term "," step:term "," arg:term ","
    hparty:term "," hlok:term "," hnxt:term "," term_e:term "," vis_e:term "," hmatch:term : tactic =>
  `(tactic| exact $fin $step ⟨.leak, [$term_e], .leakRecord, some ($tr).length⟩
      rfl trivial $hparty (stepIn_preCond_of $cfg $arg $tr trivial) $hlok rfl
      ((stepView_leak_eq_move_vis $step $step trivial trivial
        ((stepIn_next $cfg $arg $tr).trans ($hnxt).symm)).trans $vis_e)
      rfl ⟨rfl, $term_e, rfl, $hmatch⟩)

private theorem single_leak_explains_snoc {interp' : ExternInterpretation} {P : PEParams}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {who : List Participant} {ok : Nat → Bool}
    {t t_clean : CliTurn} {accepted : List HwBytes} {evs : List CliEvent}
    {g₀ : Ghost} {ss₀ : List Step} {vis₀ : List VisEntry} {p : Participant} {k : HwBytes}
    (hr : ProtocolSetupWF r) (hS : SemReady interp' r S)
    (hsim : PqTurnSim1A interp' P r t t_clean accepted) (hfit : SchedFits (callsOf evs) who ok)
    (hlive : CliLiveAtCli interp' r S who ok t_clean accepted (flatEvents evs))
    (hXlate : XlateInvSpecM .full) (hk : KeyInDir r t p k)
    (hex₀ : Explains interp' r S g₀ ss₀ vis₀ evs)
    (hnrc₀ : ¬ ReadCollisionCli interp' r S g₀ ss₀ evs) :
    ∃ s v, Explains interp' r S g₀ (ss₀ ++ [s]) (vis₀ ++ [v]) (evs ++ [.env (.leak p k)]) ∧
      ¬ ReadCollisionCli interp' r S g₀ (ss₀ ++ [s]) (evs ++ [.env (.leak p k)]) := by
  let tr := runTrace r ss₀
  have finish : ∀ (s : Step) (v : VisEntry), s.cls = .env → s.IsLeak →
      (∀ q, s.party? = some q → q = p) → s.PreCond tr → s.LocalOk tr → s.stateLoad? = none →
      stepView s tr false = [v] → v.kind = .leak → BytesMatchEntry interp' r S g₀ .leak k v →
      ∃ s' v', Explains interp' r S g₀ (ss₀ ++ [s']) (vis₀ ++ [v']) (evs ++ [.env (.leak p k)]) ∧
        ¬ ReadCollisionCli interp' r S g₀ (ss₀ ++ [s']) (evs ++ [.env (.leak p k)]) :=
    fun s v hcls hleak hparty hpre hlok hnload hview hvk hbme =>
    ⟨s, v, explains_snoc_env hex₀ hpre hlok hnload
        (fun w hw => by rw [List.mem_singleton.mp hw, hvk]; decide)
        ⟨hcls, hleak, hparty, hview.symm, v, rfl, hbme⟩,
      not_readCollision_snoc_env (fun x hx => by rw [List.mem_singleton.mp hx, hcls]; decide) hnrc₀⟩
  have hle : setupTrace r ≤ tr := runSteps_le ss₀ (setupTrace r)
  obtain ⟨h4, h9, h13, h19, h24⟩ := setupTrace_state_entries r hr.1
  obtain ⟨hg0, hg1, hg2, _, hg6⟩ := gamma_setupSecret interp' r S g₀ hex₀.1 hr.1
  rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl | rfl | ⟨hopk, hused, rfl⟩⟩ | ⟨rec_env, hp, hk_rec⟩
  · comp_case finish, tr, _root_.DY.Libsignal.PQXDH.compromiseIK.reachability, (.compromiseIK r.alice 4),
      (r.alice, 4), (setupSecret r 0), false,
      (compromise_vis (m := .compromiseIK r.alice 4) rfl (at?_some_of_le hle h4).2 rfl),
      ⟨rfl, congrArg (· :: []) hg0⟩
  · comp_case finish, tr, _root_.DY.Libsignal.PQXDH.compromisePQSPK.reachability, (.compromisePQSPK r.bob 19),
      (r.bob, 19), (setupSecret r 4), true,
      (compromise_vis (m := .compromisePQSPK r.bob 19) rfl (at?_some_of_le hle h19).2 rfl),
      ⟨rfl, rfl⟩
  · comp_case finish, tr, _root_.DY.Libsignal.PQXDH.compromiseIK.reachability, (.compromiseIK r.bob 9),
      (r.bob, 9), (setupSecret r 1), false,
      (compromise_vis (m := .compromiseIK r.bob 9) rfl (at?_some_of_le hle h9).2 rfl),
      ⟨rfl, congrArg (· :: []) hg1⟩
  · comp_case finish, tr, _root_.DY.Libsignal.PQXDH.compromiseSPK.reachability, (.compromiseSPK r.bob 13),
      (r.bob, 13), (setupSecret r 2), false,
      (compromise_vis (m := .compromiseSPK r.bob 13) rfl (at?_some_of_le hle h13).2 rfl),
      ⟨rfl, congrArg (· :: []) hg2⟩
  · obtain ⟨τ₀, ms₀, hex_cli, hnrc_cli, htr_eq, _, _, _⟩ := hXlate hr hS hfit hex₀ hnrc₀
    obtain ⟨_, _, hopk₀⟩ := hlive.cliLiveAt_of_cut ⟨g₀, ms₀, hex_cli, hnrc_cli⟩
    have hopk_guard : _root_.DY.Libsignal.PQXDH.opkUsedB tr r.bob
        (dhPk (setupSecret r 6)) = false := by
      dsimp only [tr]; rw [← htr_eq, ← setupPublic_8_eq r hr.1 hopk]
      exact hopk₀.apply hopk ((pqTurnSim1A_opkUsed_eq hsim).symm.trans hused)
        (explainsCli_toClean hex_cli hnrc_cli)
    comp_case finish, tr, _root_.DY.Libsignal.PQXDH.compromiseOPK.reachability, (.compromiseOPK r.bob 24),
      (r.bob, 24), (setupSecret r 6), false,
      (compromise_vis (m := .compromiseOPK r.bob 24) rfl (at?_some_of_le hle (h24 hopk)).2 rfl
        (fun _ => hopk_guard)),
      ⟨rfl, congrArg (· :: []) (hg6 hopk)⟩
  · obtain ⟨τ₀, ms₀, hex_cli, hnrc_cli, htr_eq, _, _, _⟩ := hXlate hr hS hfit hex₀ hnrc₀
    obtain ⟨_, hrel₀, _⟩ := hlive.cliLiveAt_of_cut ⟨g₀, ms₀, hex_cli, hnrc_cli⟩
    let zAny : PureTRSlots := ⟨fun _ _ => True, fun _ _ => True, fun _ => True⟩
    have hrecInv := trRecordStateInv_pureStripPrev (Z := zAny) (fun _ _ => trivial)
      (hrel₀.recs (explainsCli_toClean hex_cli hnrc_cli))
    have hpb : pureStripPrev (t_clean.leakRecords r) p =
        some (recordBytes { rec_env with previous := [] }) := by
      rw [← hsim.strip_eq]; simp only [pureStripPrev, hp, Option.map_some, pureStripBytes_recordBytes]
    obtain ⟨_, rec, st, stateIdx, heq_bytes, hget, hcurr, hsr, hkeys, _, _, hnd⟩ :=
      hrecInv p (recordBytes { rec_env with previous := [] }) hpb
    rw [htr_eq] at hget hcurr hkeys
    have hkey := keyInRecord_of_recordBytes_eq heq_bytes
      ((keyInRecord_pureStripPrev rec_env k).mpr hk_rec)
    have hrk_eq : rec.current.rootKey = gamma interp' S g₀ st.rk := by
      simpa [eraseSkipped, eraseUnmodelled, sessionOf] using congrArg SessionRec.rootKey hsr.2
    have hsc_eq : rec.current.senderChain =
        (sessionOf interp' (gamma interp' S g₀) st).senderChain := by
      simpa [eraseSkipped, eraseUnmodelled] using congrArg SessionRec.senderChain hsr.2
    have hrc_eq : rec.current.receiverChains.map (fun c => { c with messageKeys := [] }) =
        (sessionOf interp' (gamma interp' S g₀) st).receiverChains := by
      simpa [eraseSkipped, eraseUnmodelled] using congrArg SessionRec.receiverChains hsr.2
    have hpq_eq : rec.current.pqRatchetState = gamma interp' S g₀ st.spqr := by
      simpa [eraseSkipped, eraseUnmodelled, sessionOf] using
        congrArg SessionRec.pqRatchetState hsr.2
    have mkKey : ∀ (kc : _root_.DY.Libsignal.TripleRatchet.KeyComponent) (term : _root_.DY.Bytes),
        (Move.exposeKey p stateIdx kc).vis tr = [⟨.leak, [term], .leakRecord, some tr.length⟩] →
        (k = gamma interp' S g₀ term ∨ k = clamp (gamma interp' S g₀ term)) →
        ∃ s v, Explains interp' r S g₀ (ss₀ ++ [s]) (vis₀ ++ [v]) (evs ++ [.env (.leak p k)]) ∧
          ¬ ReadCollisionCli interp' r S g₀ (ss₀ ++ [s]) (evs ++ [.env (.leak p k)]) :=
      fun kc term hvis hmatch => by
      expose_case finish, tr, _root_.DY.Libsignal.TripleRatchet.exposeKey.reachability,
        (.exposeKey p stateIdx kc), (p, stateIdx, kc), (fun _ h => (Option.some.inj h).symm),
        hcurr, (exposeKey_next_eq p stateIdx kc tr), term, hvis, hmatch
    rcases hkey with rfl | ⟨sc, hsc, rfl | ⟨ck, hck, rfl⟩⟩ |
        ⟨rc, hrc, ⟨hne, _⟩ | ⟨ck, hck, rfl⟩ | ⟨mk, hmk, rfl⟩⟩ | rfl
    · exact mkKey .rk st.rk (visOf_exposeKey_rk hget) (.inl hrk_eq)
    · rw [hsc_eq] at hsc; dsimp only [sessionOf] at hsc; injection hsc with hsc'; subst hsc'
      exact mkKey .dhs st.dhs (visOf_exposeKey_dhs hget) (.inr rfl)
    · rw [hsc_eq] at hsc; dsimp only [sessionOf] at hsc; injection hsc with hsc'; subst hsc'
      dsimp only at hck; injection hck with hck'; subst hck'
      exact mkKey .cks st.cks (visOf_exposeKey_cks hget) (.inl rfl)
    · obtain ⟨_, _, hc₀_eq⟩ := List.mem_map.mp (hrc_eq ▸ List.mem_map.mpr ⟨rc, hrc, rfl⟩)
      exact absurd (congrArg ChainRec.senderRatchetKeyPrivate hc₀_eq).symm hne
    · obtain ⟨c₀, hc₀_mem, hc₀_eq⟩ := List.mem_map.mp (hrc_eq ▸ List.mem_map.mpr ⟨rc, hrc, rfl⟩)
      have hck_eq : rc.chainKey = some (c₀.index.toBitVec, gamma interp' S g₀ c₀.chainKey) :=
        (congrArg ChainRec.chainKey hc₀_eq).symm
      rw [hck_eq] at hck; injection hck with hck'; subst hck'
      have hmap_srk : st.recv.map (fun c => serializedKey (gamma interp' S g₀ c.ratchetKey)) =
          rec.current.receiverChains.map ChainRec.senderRatchetKey := by
        have h1 := congrArg (List.map ChainRec.senderRatchetKey) hrc_eq.symm
        rw [List.map_map] at h1; dsimp only [sessionOf] at h1; rw [List.map_map] at h1; exact h1
      have hfind : _root_.DY.Libsignal.TripleRatchet.findRecvChain st.recv c₀.ratchetKey = some c₀ :=
        SharedLowHelpers.find?_eq_some_of_mem_nodup
          (fun c => serializedKey (gamma interp' S g₀ c.ratchetKey))
          (hmap_srk ▸ hnd.1) hc₀_mem (·.ratchetKey == c₀.ratchetKey) (beq_self_eq_true _)
          (fun _ hy => by rw [beq_iff_eq.mp hy])
      exact mkKey (.ckr c₀.ratchetKey) c₀.chainKey (visOf_exposeKey_ckr hget hfind) (.inl rfl)
    · obtain ⟨pk, rIdx, srcIdx, skIdx, seed, hlog, _, hru, hgam, _, hfind_pk⟩ := hkeys rc hrc mk hmk
      rw [DY.Trace.EventLoggedAt_eq_1] at hlog
      have hat_st := at?_eq_some_of_getLocalState_some hget
      have hlt_st : stateIdx < tr.length := by
        by_contra hge; exact nomatch hat_st.symm.trans (at?_ge_length tr (Nat.le_of_not_lt hge))
      have hlok_sk : (Step.exposeSkipped skIdx).LocalOk tr := by
        show _root_.DY.Libsignal.TripleRatchet.isSkippedChainCurrent tr skIdx = true
        unfold _root_.DY.Libsignal.TripleRatchet.isSkippedChainCurrent
        rw [DY.Trace.getEventAt_eq_1, hlog]; dsimp only
        refine List.any_eq_true.mpr ⟨stateIdx, List.mem_range.mpr hlt_st, ?_⟩
        rw [hcurr, hat_st]; simp [hfind_pk, _root_.DY.Libsignal.TripleRatchet.DRState.sessionInfo]
      expose_case finish, tr, _root_.DY.Libsignal.TripleRatchet.exposeSkipped.reachability,
        (.exposeSkipped skIdx), skIdx, (fun _ h => by cases h), hlok_sk,
        (exposeSkipped_next_eq skIdx tr), seed, (visOf_exposeSkipped hlog hru), (.inl hgam.symm)
    · expose_case finish, tr, _root_.DY.Libsignal.TripleRatchet.exposeSpqr.reachability,
        (.exposeSpqr p stateIdx), (p, stateIdx), (fun _ h => (Option.some.inj h).symm), hcurr,
        (exposeSpqr_next_eq p stateIdx tr), st.spqr, (visOf_exposeSpqr hget), (.inl hpq_eq)

private theorem leaks_explains {interp' : ExternInterpretation} {P : PEParams}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {who : List Participant} {ok : Nat → Bool}
    {t t_clean : CliTurn} {accepted : List HwBytes} {g₀ : Ghost}
    (hr : ProtocolSetupWF r) (hS : SemReady interp' r S)
    (hsim : PqTurnSim1A interp' P r t t_clean accepted) (hXlate : XlateInvSpecM .full) :
    ∀ {leaks evs : List CliEvent} {ss₀ : List Step} {vis₀ : List VisEntry},
      LeaksFrom r t leaks → SchedFits (callsOf evs) who ok →
      CliLiveAtCli interp' r S who ok t_clean accepted (flatEvents evs) →
      Explains interp' r S g₀ ss₀ vis₀ evs → ¬ ReadCollisionCli interp' r S g₀ ss₀ evs →
      ∃ ss vis, Explains interp' r S g₀ ss vis (evs ++ leaks) ∧
        ¬ ReadCollisionCli interp' r S g₀ ss (evs ++ leaks)
  | [], _, ss₀, vis₀, _, _, _, hex₀, hnrc₀ => by rw [List.append_nil]; exact ⟨ss₀, vis₀, hex₀, hnrc₀⟩
  | e :: ls, evs, ss₀, vis₀, hleaks, hfit, hlive, hex₀, hnrc₀ => by
    obtain ⟨p, k, hk, rfl⟩ := hleaks e (List.mem_cons_self ..)
    obtain ⟨s, v, hex₁, hnrc₁⟩ :=
      single_leak_explains_snoc hr hS hsim hfit hlive hXlate hk hex₀ hnrc₀
    have hfit₁ : SchedFits (callsOf (evs ++ [.env (.leak p k)])) who ok := by
      simpa only [callsOf_append, callsOf, List.append_nil] using hfit
    have hlive₁ := leak_live hr hsim
      (fun x hx => by rw [List.mem_singleton.mp hx]; exact ⟨p, k, hk, rfl⟩) hlive
    obtain ⟨ss, vis, hex₂, hnrc₂⟩ :=
      leaks_explains hr hS hsim hXlate (fun x hx => hleaks x (List.mem_cons_of_mem _ hx))
        hfit₁ hlive₁ hex₁ hnrc₁
    exact ⟨ss, vis, by simpa only [List.append_assoc, List.singleton_append] using hex₂,
      by simpa only [List.append_assoc, List.singleton_append] using hnrc₂⟩

private theorem uab_leak (hXlate : XlateInvSpecM .full) : UALeakSpecB := by
  intro interp P r _ _ hr t t_clean accepted evs leaks who ok hsim hleaks hfit hinv
  rcases hinv with hcol | ⟨hlive, hap, ⟨g₀, ss₀, vis₀, hex₀, hnrc₀⟩⟩
  · exact Or.inl (collisionAtCliM_append (m := .full) leaks hcol)
  · refine Or.inr ⟨leak_live hr hsim hleaks hlive, fun g ss vis hex hnrc =>
      aliceRecordPendingInSession_of_explainsM_append (m := .full) hr hex hnrc
        (fun _ hev => by obtain ⟨_, _, _, h⟩ := hleaks _ hev; cases h) rfl
        (fun ss₁ vis₁ => hap g ss₁ vis₁), ?_⟩
    obtain ⟨ss, vis, hex, hnrc⟩ :=
      leaks_explains hr (compSemOf_ready _ r hr) hsim hXlate hleaks hfit hlive hex₀ hnrc₀
    exact ⟨g₀, ss, vis, hex, hnrc⟩

/-! ## Retired Break Moves and Main Refinement Theorem -/

private theorem brkMovesExist : BrkMovesExist := by
  refine ⟨⟨.brkDH, ⟨fun tr => ?_,
      fun _ => Symbolic.Swarm.CREF.exposures_nil_of_not_leakKind rfl nofun,
      fun _ _ => ⟨rfl, trivial, trivial, trivial, trivial⟩,
      rfl, rfl, rfl, nofun, nofun, fun _ => rfl⟩⟩,
    ⟨.brkKEM, ⟨fun tr => ?_,
      fun _ => Symbolic.Swarm.CREF.exposures_nil_of_not_leakKind rfl nofun,
      fun _ _ => ⟨rfl, trivial, trivial, trivial, trivial⟩,
      rfl, rfl, rfl, nofun, nofun, fun _ => rfl⟩⟩⟩ <;>
  · unfold Move.next Move.act _root_.DY.Libsignal.PQXDH.breakDH _root_.DY.Libsignal.PQXDH.breakKEM
    simp only [DY.ProtocolEvent.logEvent_eq_1, DY.appendEntry_eq_1,
      DY.Traceful.run_bind, DY.Traceful.run_pure, DY.Traceful.run_mk]
    first | exact (next_breakDH tr).symm | exact (next_breakKEM tr).symm

/-- Composed protocol refinement over guarded CLI traces with break and invert events
at the concrete `compSemOf (interpOfParams interp P) r` witness. -/
theorem comp_refines_cli_model_ua_b_at (interp : ExternInterpretation)
    (hext : ExternContractsHoldCli interp) (P : PEParams) (hagree : ModelAgree interp P)
    (r : ProtocolSetup) (hr : ProtocolSetupWF r) (evs : List CliEvent)
    (htr : CliTraces (PqModelRel interp P) interp r (CliTurn.init (initDirs interp r)) evs)
    (hg : InvertsGuarded interp r evs) :
    (∃ g ss vis, Explains interp r (compSemOf (interpOfParams interp P) r) g ss vis evs) ∨
      CollisionAfterExplainedPrefix interp r (compSemOf (interpOfParams interp P) r) evs := by
  have hXI : XlateInvSpecM .full := XlateInv.xlate_inv_m (m := .full) (fun _ => brkMovesExist)
  have hXW : Defs.XlateExcWSpecM .full := XlateExcW.xlate_exc_w_m (mode := .full) hXI
    (XlateMovesToCli.acceptsViaCliMoves_to_acceptsViaCliM (mode := .full))
  have hXP : Defs.XlateExcPSpecM .full := XlateInv.xlate_exc_p_m (m := .full) hXI
  have ⟨hxE, hxC⟩ := interpOfParams_xport interp P
  have hICL := Symbolic.Swarm.Coinsplit.Lift.L02.init_clear_leak
  have hS := compSemOf_ready (interpOfParams interp P) r hr
  rw [congrFun (initDirs_interpOfParams interp P).symm r] at htr
  obtain ⟨g₀, ss₀, vis₀, hex₀, hnrc₀⟩ := init_wM .full hr hS
  have href := uaTracesB_refines hICL (uab_leak hXI) uab_env
    (SlotInit.slot_init_uaM (mode := .full)) (SendCore.slot_send_of_xlateM (mode := .full) hXI)
    (SlotRecvW.slot_recvw_ua_ofM (mode := .full) hXI hXW)
    (SlotRpkNO.slot_rpk_no_ua_of_xlateM (mode := .full) hXI hXP)
    (SlotRpkProm.slot_rpk_prom_ua_of_xlateM (mode := .full) hXI hXW)
    interp P r hext hagree hr htr _ [] [] (by rw [List.nil_append]; exact hg)
    (pqTurnSim1A_init hr hagree)
    (fun who ok _ => Or.inr ⟨by rw [flatEvents_nil]; exact hICL.1 hr hS who ok,
      fun _ _ _ _ _ => alicePending_init, g₀, ss₀, vis₀, hex₀, hnrc₀⟩)
  rw [List.nil_append] at href
  rcases href with ⟨g, ss, vis, hex⟩ | hcol
  · exact Or.inl ⟨g, ss, vis, by rwa [hxE] at hex⟩
  · exact Or.inr (by rwa [hxC] at hcol)

/-- Composed protocol refinement over guarded CLI traces with break and invert events. -/
theorem comp_refines_cli_model_ua_b : CompRefinesCliModel :=
  fun interp hext P hagree r hr =>
    ⟨compSemOf (interpOfParams interp P) r, fun evs htr hg =>
      comp_refines_cli_model_ua_b_at interp hext P hagree r hr evs htr hg⟩

end Symbolic.Proofs.Swarm.UA.BreakInvert
