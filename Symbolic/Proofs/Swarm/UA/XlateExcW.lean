/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.UA.Core.VariantDefs
public import Symbolic.Proofs.Swarm.UA.Defs
import Symbolic.Proofs.Swarm.CREF.SendWire.WhisperPure
import Symbolic.Proofs.Swarm.CREF.StateFaithfulMoves
import Symbolic.Proofs.Swarm.CREF.BobRecBaseKeyTR
import Symbolic.Proofs.Swarm.UA.Base
import Symbolic.Proofs.Swarm.UA.SlotInitTransfer
import Symbolic.Proofs.Swarm.UA.XlateInv
import Symbolic.Proofs.Swarm.UA.XlateSteps
public import Symbolic.Proofs.Swarm.CREF.Cli.RetiredClassical -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Cli.RetiredStatement -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Sem -- proof-setup: allow-public-import
import Symbolic.Proofs.Swarm.CREF.CBadReadableBridge

/-!
# Whisper-Path Excuse Reduction

Lowers `ModelAcceptsTermAfterAttackerSendsClassical` extensions on accepted 32-byte-coins `recv`
runs to `ModelAcceptsTermAfterAttackerSendsMoves` extensions, and proves
`xlate_exc_w_of_movesToCli : AcceptsViaMovesToCliSpec → XlateExcWSpec` by combining that converse
bridge with `XlateInv.xlate_inv` and the forward acceptance bridge hypothesis.
-/

public section

set_option autoImplicit false

namespace Symbolic.Proofs.Swarm.UA.XlateExcW

open CryptoProofLib.Refinement (ExternInterpretation)
open _root_.DY (Participant ExecTrace)
open _root_.DY.Libsignal (HwBytes)
open _root_.DY.Libsignal.HwEvents (MachineEvent RunEvent CliEvent)
open _root_.DY.Libsignal.TripleRatchet (isCurrentSnapshot)
open _root_.DY.Libsignal.Composed
open _root_.DY.Libsignal.Composed.Refinement
open _root_.DY.Libsignal.Composed.Refinement.Cli
open CryptoVerification.SignalSession (Address)
open Symbolic.Swarm.CREF (SemReady CBadSigmaFrame stateFaithful_snoc_of_isCurrentSnapshot)
open Symbolic.Swarm.CREF.CliPure (cbadG2_explains_transfer)
open Symbolic.Swarm.CREF.TR (isCurrentSnapshot_of_decrypt_accept
  isCurrentSnapshot_of_decryptSkipped_accept)
open Symbolic.Proofs.Swarm.UA.Core.VariantDefs (explainsM_iff modelAcceptsM_iff
  repsCollideM_iff signalMsgExcM_iff nextEventCollidesM_iff collisionAfterM_iff)
open Symbolic.Proofs.Swarm.UA.Defs (XlateExcWSpec runOk failedSend callsOf flatEvents SchedFits
  UAMode ExplainsM ModelAcceptsTermAfterAttackerSendsM SignalMsgAcceptedOnlyViaCollisionM
  XlateInvSpecM XlateExcWSpecM)
open Symbolic.Proofs.Swarm.UA.SlotInitTransfer (matchesEventsM_snoc_run_inv stepsWF_append_iff)
open Symbolic.Proofs.Swarm.UA.XlateSteps (recvRepresentations_eq recvCollision_iff
  reselectCollision_iff stepIn_next step_reachable network_preCond attackerSend_next_eq_network
  eventMatchesEntry_of_bytesMatchEntry run_bind_pure_snd callStarts_eq_of_coinSplit
  snoc_getElem?_cases)
open Symbolic.Proofs.Swarm.UA.XlateInv (xlate_inv schedFits_prefix
  forall₂_rng_of_bytesMatchEntry forall₂_append_join)

/-! ## Converse Acceptance Bridge and Excuse Transfer -/

private theorem post_nil_of_snoc_party {xs ys post : List Step} {s₀ s : Step}
    (hs₀ : s₀.cls = .party) (hpost : ∀ x ∈ post, x.cls = .invisible)
    (heq : xs ++ [s₀] = ys ++ [s] ++ post) :
    post = [] ∧ s = s₀ ∧ ys = xs := by
  cases post with
  | nil =>
    simp only [List.append_nil] at heq
    exact ⟨rfl, (List.singleton_inj.mp (List.append_inj_right' heq rfl)).symm,
      (List.append_inj_left' heq rfl).symm⟩
  | cons p₀ ps =>
    have hne : p₀ :: ps ≠ [] := List.cons_ne_nil p₀ ps
    have hlast := congrArg List.getLast? heq
    rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil s₀ []), List.getLast?_singleton,
      List.getLast?_append_of_ne_nil _ hne, List.getLast?_eq_some_getLast hne,
      Option.some.injEq] at hlast
    have hinv := hpost _ (List.getLast_mem hne)
    rw [← hlast, hs₀] at hinv; cases hinv

private theorem explains_attackerSend_list {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {who : List Participant} {ok : Nat → Bool} {g : Ghost}
    {τ : List MachineEvent} :
    ∀ (ext : List _root_.DY.Bytes) {ms : List Move}
      (_hkn : ∀ x ∈ ext, x.AttackerKnows (runTraceMoves r ms))
      (_hex : ExplainsMoves interp r S who ok g ms τ),
      ExplainsMoves interp r S who ok g (ms ++ ext.map .attackerSend) τ ∧
        runTraceMoves r (ms ++ ext.map .attackerSend) =
          runSteps (ext.map .network) (runTraceMoves r ms) ∧
        runVis r (ms ++ ext.map .attackerSend) = runVis r ms
  | [], _, _, hex => ⟨by simpa using hex, by simp [runSteps], by simp⟩
  | x :: ext, ms, hkn, hex => by
    have htr1 : runTraceMoves r (ms ++ [.attackerSend x]) =
        (Step.network x).next (runTraceMoves r ms) := by
      rw [runTrace_snoc, attackerSend_next_eq_network]
    have hreach1 : (runTraceMoves r (ms ++ [.attackerSend x])).Reachable reachability := by
      rw [htr1]
      exact step_reachable hex.1.2.1.2.2.1.1 ((network_preCond _ _).mpr (hkn x (List.mem_cons_self ..)))
    have hex1 := explains_attackerSend hex hreach1
    have hvis1 : runVis r (ms ++ [.attackerSend x]) = runVis r ms := by
      have hlen2 := hex1.1.2.2.2.2.2.length_eq
      rw [runVis_snoc, List.length_append] at hlen2
      have hlen1 := hex.1.2.2.2.2.2.length_eq
      have hvis0 : (Move.attackerSend x).vis (runTraceMoves r ms) = [] :=
        List.eq_nil_of_length_eq_zero (by omega)
      rw [runVis_snoc, hvis0, List.append_nil]
    have hkn' : ∀ y ∈ ext, y.AttackerKnows (runTraceMoves r (ms ++ [.attackerSend x])) :=
      fun y hy => attackerKnows_append [.attackerSend x] (hkn y (List.mem_cons_of_mem _ hy))
    obtain ⟨hex_all, htr_all, hvis_all⟩ := explains_attackerSend_list ext hkn' hex1
    refine ⟨by simpa [List.append_assoc] using hex_all, ?_, by rw [← hvis1, ← hvis_all]; simp [List.append_assoc]⟩
    change runTraceMoves r (ms ++ (.attackerSend x :: ext.map .attackerSend)) =
      runSteps (ext.map .network) ((Step.network x).next (runTraceMoves r ms))
    rw [← htr1, ← htr_all]; simp [List.append_assoc]

private theorem readOKWith_of_readsFaithfully {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ms : List Move} {tr : ExecTrace} (htr : runTraceMoves r ms = tr)
    {e : MachineEvent} {v : VisEntry} {b : HwBytes} (heb : eventBytes e = b)
    (h : ReadsFaithfully interp r S g tr v b) :
    ReadOKWith (recvRepresentations interp r S g ms) (preKeyRepresentations interp r S g ms) e v := by
  subst htr; subst heb; revert h; unfold ReadOKWith ReadsFaithfully; cases v.layout <;> exact id

private theorem all_rng_map :
    ∀ (ps : List HwBytes), (ps.map MachineEvent.rng).all (fun ev => eventKind ev == .rng) = true
  | [] => rfl
  | _ :: ps => all_rng_map ps

private theorem callStarts_rng_map :
    ∀ (ps : List HwBytes) (τ : List MachineEvent),
      callStarts (ps.map MachineEvent.rng ++ τ) = callStarts τ
  | [], _ => rfl
  | _ :: ps, τ => callStarts_rng_map ps τ

private theorem decrypt_step_to_move {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {tr : ExecTrace} {s : Step} {ev : RunEvent}
    {v : List VisEntry} {msgIdx : Nat} {vo : VisEntry}
    (hs_dec : s.decryptMsgIdx? = some msgIdx) (hs_party : s.party? = some ev.party)
    (hs_ok : s.ok tr = true) (hv_eq : v = stepView s tr (runWrapped ev))
    (hreach_next : (s.next tr).Reachable reachability)
    (hvo_mem_v : vo ∈ v) (hvo_kind : vo.kind = .accept)
    (hpath_at : PathFaithfulAt interp S g tr s ev.input) :
    ∃ m : Move,
      m.decryptMsgIdx? = some msgIdx ∧ m.next tr = s.next tr ∧ m.vis tr = v ∧
      MoveOK r m tr ∧ m.party? = some ev.party ∧ (∀ ds, m ≠ .reject ds) ∧
      (∀ p k b, m.stateLoad? = some (p, k, b) → isCurrentSnapshot tr k = true) ∧
      (∀ p, parsePreKeyWire ev.input = some p →
        ∃ ek ∈ bobDoneBaseKeys tr, ecKey (gamma interp S g ek) = p.baseKey.take 33) ∧
      (∀ promote, m.prekeyPath? = some promote → promote = true) := by
  cases s with
  | messageDecrypt me stateIdx msgIdx' pqIdx spqrMsgIdx =>
    simp only [Step.decryptMsgIdx?, Option.some.injEq] at hs_dec; subst msgIdx'
    let m : Move := .decrypt me stateIdx msgIdx pqIdx spqrMsgIdx (runWrapped ev)
    have hnxt : m.next tr = (Step.messageDecrypt me stateIdx msgIdx pqIdx spqrMsgIdx).next tr := by
      dsimp only [m, Move.next, Move.act, Step.next, Step.toInput]
      erw [stepIn_next]; exact run_bind_pure_snd _ tr
    have hvis : m.vis tr = v := by
      rw [hv_eq]; change decVis tr (m.next tr) stateIdx msgIdx (runWrapped ev) ++
        exposures tr (m.next tr) = stepView _ tr (runWrapped ev)
      rw [hnxt]; dsimp only [stepView]; simp only [hs_ok, ↓reduceIte]
    have hcur := isCurrentSnapshot_of_decrypt_accept (hnxt ▸ hreach_next)
      ⟨vo, hvis ▸ hvo_mem_v, hvo_kind⟩
    exact ⟨m, rfl, hnxt, hvis, ⟨rfl, trivial, trivial, trivial, trivial⟩, hs_party,
      (fun _ h => nomatch h),
      (fun _ _ _ hld => (Prod.mk.inj (Prod.mk.inj (Option.some.inj hld)).2).1 ▸ hcur),
      hpath_at, fun _ hp => by cases hw : runWrapped ev <;> simp [m, Move.prekeyPath?, hw] at hp; exact hp⟩
  | messageDecryptSkipped me stateIdx msgIdx' skIdx pqIdx spqrMsgIdx =>
    simp only [Step.decryptMsgIdx?, Option.some.injEq] at hs_dec; subst msgIdx'
    let m : Move := .decryptSkipped me stateIdx msgIdx skIdx pqIdx spqrMsgIdx (runWrapped ev)
    have hnxt : m.next tr =
        (Step.messageDecryptSkipped me stateIdx msgIdx skIdx pqIdx spqrMsgIdx).next tr := by
      dsimp only [m, Move.next, Move.act, Step.next, Step.toInput]
      erw [stepIn_next]; exact run_bind_pure_snd _ tr
    have hvis : m.vis tr = v := by
      rw [hv_eq]; change decVis tr (m.next tr) stateIdx msgIdx (runWrapped ev) ++
        exposures tr (m.next tr) = stepView _ tr (runWrapped ev)
      rw [hnxt]; dsimp only [stepView]; simp only [hs_ok, ↓reduceIte]
    have hcur := isCurrentSnapshot_of_decryptSkipped_accept (hnxt ▸ hreach_next)
      ⟨vo, hvis ▸ hvo_mem_v, hvo_kind⟩
    exact ⟨m, rfl, hnxt, hvis, ⟨rfl, trivial, trivial, trivial, trivial⟩, hs_party,
      (fun _ h => nomatch h),
      (fun _ _ _ hld => (Prod.mk.inj (Prod.mk.inj (Option.some.inj hld)).2).1 ▸ hcur),
      hpath_at, fun _ hp => by cases hw : runWrapped ev <;> simp [m, Move.prekeyPath?, hw] at hp; exact hp⟩
  | _ => cases hs_dec

private theorem movesAnchored_append_right :
    ∀ (l₁ l₂ : List Move) (tr : ExecTrace),
      MovesAnchored (l₁ ++ l₂) tr → MovesAnchored l₂ (runMoves l₁ tr).1
  | [], _, _, h => h
  | m :: l₁, l₂, tr, ⟨_, h⟩ => movesAnchored_append_right l₁ l₂ (m.next tr) h

/-- Parametric forward acceptance bridge for mode `m`. -/
abbrev AcceptsViaMovesToCliSpecM (m : UAMode) : Prop :=
  ∀ {interp' : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    {who : List Participant} {ok : Nat → Bool} {evs : List CliEvent} {ev : RunEvent}
    {g' : Ghost} {ss' : List Step} {vis' : List VisEntry} {τ₁' : List MachineEvent}
    {ms' : List Move} {peer : Address} {out : HwBytes} {σ_rest : List MachineEvent}
    {t : _root_.DY.Bytes},
    ProtocolSetupWF r → SemReady interp' r S →
    SchedFits (callsOf (evs ++ [.run ev])) who ok →
    ExplainsM m interp' r S g' ss' vis' evs →
    ExplainsCli interp' r S who ok (flatEvents evs) τ₁' g' ms' →
    runTraceMoves r ms' = runTrace r ss' →
    ev.cmd = .recv peer → ev.exit = some (0, out) → ev.coins.length = 32 →
    (∀ p, parsePreKeyWire ev.input = some p →
      p.version = 4 ∧ p.identityKey.take 33 = ecKey (pubBytes interp' (secretBytes r 0))) →
    ModelAcceptsTermAfterAttackerSendsMoves interp' r S who ok g' ms' τ₁' (.recv ev.input)
      (.rng ev.coins :: .accept out :: σ_rest) t →
    ModelAcceptsTermAfterAttackerSendsM m interp' r S g' ss' evs ev t

/-- Forward acceptance bridge: on an accepted 32-byte-coins `recv` run `ev`, any
`ModelAcceptsTermAfterAttackerSendsMoves` extension of `(τ₁', g', ms')` lifts to a `Step`-level
`ModelAcceptsTermAfterAttackerSendsClassical` extension of `(g', ss')`. -/
abbrev AcceptsViaMovesToCliSpec : Prop := AcceptsViaMovesToCliSpecM .classical

private theorem acceptsViaCliM_to_acceptsViaCliMoves {mode : UAMode}
    {interp' : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    {who : List Participant} {ok : Nat → Bool} {evs : List CliEvent} {ev : RunEvent}
    {g' : Ghost} {ss' : List Step} {τ₁' : List MachineEvent} {ms' : List Move}
    {peer : Address} {out : HwBytes} {t : _root_.DY.Bytes}
    (hsched : SchedFits (callsOf (evs ++ [.run ev])) who ok)
    (hexp_c' : ExplainsCli interp' r S who ok (flatEvents evs) τ₁' g' ms')
    (htr' : runTraceMoves r ms' = runTrace r ss')
    (hcmd : ev.cmd = .recv peer) (hexit : ev.exit = some (0, out))
    (hacc_u : ModelAcceptsTermAfterAttackerSendsM mode interp' r S g' ss' evs ev t) :
    ModelAcceptsTermAfterAttackerSendsMoves interp' r S who ok g' ms' τ₁' (.recv ev.input)
      [.rng ev.coins, .accept out] t := by
  obtain ⟨ext, s_dec, msgIdx, g₁, vis₁, hkn, hs_dec, hg₁_addr, hg₁_σ, hmsg, hexp₁⟩ :=
    (modelAcceptsM_iff (m := mode)).mp hacc_u
  have hexp₁' := (explainsM_iff (m := mode)).mp hexp₁
  have hs_dec_cls : s_dec.cls = .party := by
    cases s_dec <;> simp [Step.decryptMsgIdx?, Step.cls] at hs_dec ⊢
  obtain ⟨ss₁, pre, s, post, _, v, hss_eq, _, _, _, hrm_raw, hpost_inv⟩ :=
    matchesEventsM_snoc_run_inv (fun hrej => hrej out hexit) evs hexp₁'.2.2.2
  obtain ⟨rfl, hs_eq, hpre_eq⟩ := post_nil_of_snoc_party hs_dec_cls hpost_inv hss_eq
  subst s
  let tr_net := runTrace r (ss' ++ ext.map .network)
  have hrm : RunMatches interp' r S g₁ tr_net s_dec ev v (activeBundleIds evs) := by
    have htr_eq : runSteps pre (runSteps ss₁ (setupTrace r)) = tr_net := by
      change runSteps pre (runTrace r ss₁) = tr_net
      rw [← Symbolic.Proofs.Swarm.UA.Base.runTrace_append, hpre_eq]
    rwa [htr_eq] at hrm_raw
  have hfr : CBadSigmaFrame g' g₁ (runTrace r ss').length :=
    ⟨fun ts hts len => congrFun (hg₁_σ ts hts) len, hg₁_addr⟩
  have hex_ms' := cbadG2_explains_transfer hfr (by rw [htr']) ⟨hexp_c'.2.1, hexp_c'.2.2.1.1⟩
  have hkn_m : ∀ x ∈ ext, x.AttackerKnows (runTraceMoves r ms') := by rwa [htr']
  obtain ⟨hex_net, htr_net_raw, _⟩ := explains_attackerSend_list ext hkn_m hex_ms'
  let ms_net := ms' ++ ext.map .attackerSend
  have htr_net : runTraceMoves r ms_net = tr_net := by
    dsimp only [ms_net, tr_net]
    rw [htr_net_raw, htr', ← Symbolic.Proofs.Swarm.UA.Base.runTrace_append]
  have hswf_s := ((stepsWF_append_iff (ss' ++ ext.map .network) [s_dec] (setupTrace r)).mp
    hexp₁'.2.2.1.2.2.1).2
  have hreach_next : (s_dec.next tr_net).Reachable reachability :=
    step_reachable (htr_net ▸ hex_net.1.2.1.2.2.1.1) hswf_s.1
  obtain ⟨_, hs_party, _, _, hs_ok, _, hv_eq, inp, drs, outs, hv_split,
    hinp_bme, ⟨pieces, hpieces_ne, hpieces_pref, hdrs_f2⟩, houts_om, hread_inp, hpath_at⟩ := hrm
  unfold OutputsMatch at houts_om; simp only [hexit, hcmd] at houts_om
  obtain ⟨vo, rfl, hvo_bme⟩ := houts_om
  obtain ⟨m_dec, hm_dec, hnxt, hvis_m, hmok, hparty, hnot_rej, hcur, hpath_ek, hprom_true⟩ :=
    decrypt_step_to_move hs_dec hs_party hs_ok hv_eq hreach_next (by rw [hv_split]; simp)
      hvo_bme.1.symm hpath_at
  have hsf' := stateFaithful_snoc_of_isCurrentSnapshot hex_net.1.2.1.2.2.2.2.2.2 (htr_net ▸ hcur)
  have hreach_all : (runTraceMoves r (ms_net ++ [m_dec])).Reachable reachability := by
    rw [runTrace_snoc, htr_net, hnxt]; exact hreach_next
  have hrun' : ModelRun r (ms_net ++ [m_dec]) :=
    modelRun_snoc hex_net.1.2.1 (htr_net ▸ hmok) hreach_all fun j mj p k b hmj hld hact hml => by
      have hlt_j : j < ms_net.length := (List.getElem?_eq_some_iff.mp hmj).1
      exact hsf' j ms_net.length mj m_dec p k b hlt_j (by rw [List.getElem?_append_left hlt_j]; exact hmj)
        (by change (ms_net ++ [m_dec])[ms_net.length]? = some m_dec; simp) hld
        (by rw [List.take_append_of_le_length (Nat.le_of_lt hlt_j)]; exact hact) hml
  let τ₂ : List MachineEvent := pieces.map .rng ++ [.accept out]
  let k : Nat := pieces.length
  have hτ₂_k : τ₂[k]? = some (.accept out) := by
    have hlm : (pieces.map MachineEvent.rng).length = k := List.length_map _
    simp only [τ₂, ← hlm, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]
  have hτ₂_all : (τ₂.take k).all (fun e => eventKind e == .rng) = true := by
    have hlm : (pieces.map MachineEvent.rng).length = k := List.length_map _
    rw [show τ₂.take k = pieces.map .rng by simp only [τ₂, ← hlm, List.take_left]]
    exact all_rng_map pieces
  let blk : List MachineEvent := .recv ev.input :: τ₂
  have hcs_blk_starts : callStarts blk = [.recv ev.input] := by
    change callStarts ([.recv ev.input] ++ (pieces.map .rng ++ [.accept out])) = _
    rw [callStarts_append, callStarts_rng_map]; rfl
  have hcalls_at : (callsOf (evs ++ [.run ev]))[(callsOf evs).length]? = some (ev.party, true) := by
    rw [Symbolic.Proofs.Swarm.UA.Base.callsOf_append]
    simp [callsOf, failedSend, runOk, hcmd, hexit]
  have hcc_net := matchedPrefix_callCount_eq hex_net.1
  have hcs_len : (callStarts τ₁').length = (callsOf evs).length := by
    rw [callStarts_eq_of_coinSplit hexp_c'.1,
      Symbolic.Proofs.Swarm.UA.Base.callStarts_flatEvents_length]
  have hwho_k : who[callCount (runVis r ms_net)]? = some ev.party := by
    rw [hcc_net, hcs_len]; obtain ⟨_, hw_eq⟩ := hsched.1
    have hmap_at : ((callsOf (evs ++ [.run ev])).map Prod.fst)[(callsOf evs).length]? =
        some ev.party := by simp [hcalls_at]
    rw [← hw_eq, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hmap_at).1]
    exact hmap_at
  have hok_k : ok (callCount (runVis r ms_net)) = true := by
    rw [hcc_net, hcs_len]; exact hsched.2 _ _ _ hcalls_at
  have hinp_eme : EventMatchesEntry interp' r S g₁ (.recv ev.input) inp := by
    refine eventMatchesEntry_of_bytesMatchEntry (e := .recv ev.input) (initIds := none) ?_
    have hik : inputKind ev = .recv := by unfold inputKind; rw [hcmd]
    rwa [hik] at hinp_bme
  obtain ⟨hdrs_eme, hdrs_kind⟩ := forall₂_rng_of_bytesMatchEntry hdrs_f2
  have hvo_eme : EventMatchesEntry interp' r S g₁ (.accept out) vo :=
    eventMatchesEntry_of_bytesMatchEntry (e := .accept out) hvo_bme
  have hvis_m_net : m_dec.vis (runTraceMoves r ms_net) = v := by rw [htr_net, hvis_m]
  have hF_blk : List.Forall₂ (EventMatchesEntry interp' r S g₁) blk
      (runMoves [m_dec] (runTraceMoves r ms_net)).2 := by
    simp only [runMoves, List.append_nil, hvis_m_net, hv_split, blk, τ₂]
    exact .cons hinp_eme (forall₂_append_join hdrs_eme (.cons hvo_eme .nil))
  have hpath' : PathFaithful interp' r S g₁ (ms_net ++ [m_dec]) (τ₁' ++ blk) := by
    intro i mi promote b p hmi hp hcs_i hpw
    rcases snoc_getElem?_cases hmi with ⟨hlt, hmi', _⟩ | ⟨rfl, rfl, _⟩
    · rw [List.take_append_of_le_length (Nat.le_of_lt hlt)] at hcs_i ⊢
      have hsplit_net : ms_net = ms_net.take i ++ ms_net.drop i := (List.take_append_drop i ms_net).symm
      have hvis_split : runVis r ms_net =
          runVis r (ms_net.take i) ++ (runMoves (ms_net.drop i) (runTraceMoves r (ms_net.take i))).2 := by
        conv_lhs => rw [hsplit_net]
        exact runVis_append r (ms_net.take i) (ms_net.drop i)
      have hcc_le : callCount (runVis r (ms_net.take i)) ≤ (callStarts τ₁').length := by
        rw [← hcc_net, hvis_split, callCount_append]; omega
      rcases Nat.lt_or_eq_of_le hcc_le with hk_lt | hk_eq
      · rw [callStarts_append, List.getElem?_append_left hk_lt] at hcs_i
        exact hex_net.1.2.2.2.1 i mi promote b p hmi' hp hcs_i hpw
      · rw [callStarts_append, hk_eq, hcs_blk_starts, List.getElem?_append_right (Nat.le_refl _),
          Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq, MachineEvent.recv.injEq] at hcs_i
        subst hcs_i
        have hcc_drop : callCount (runMoves (ms_net.drop i) (runTraceMoves r (ms_net.take i))).2 = 0 := by
          have h1 := congrArg callCount hvis_split; rw [callCount_append, hcc_net, hk_eq] at h1; omega
        have hanc_all : MovesAnchored ms_net (setupTrace r) := hex_net.1.2.1.2.2.1.2.1
        rw [hsplit_net] at hanc_all
        obtain ⟨hbd_eq, hpr_true⟩ := _root_.Symbolic.Swarm.CREF.bobDoneBaseKeys_eq_of_callCount_zero
          (ms_net.drop i) (runTraceMoves r (ms_net.take i))
          (fun m'' hm'' => hex_net.1.2.1.2.1 m'' (List.mem_of_mem_drop hm''))
          (movesAnchored_append_right _ _ (setupTrace r) hanc_all) hcc_drop
        have htr_drop : (runMoves (ms_net.drop i) (runTraceMoves r (ms_net.take i))).1 =
            runTraceMoves r ms_net := by rw [← runTrace_append, ← hsplit_net]
        rw [htr_drop, htr_net] at hbd_eq
        have hmi_mem : mi ∈ ms_net.drop i := List.mem_of_getElem?
          (show (ms_net.drop i)[0]? = some mi by rw [List.getElem?_drop, Nat.add_zero]; exact hmi')
        rw [← hbd_eq]
        exact ⟨fun _ => hpath_ek p hpw, fun _ => hpr_true mi hmi_mem promote hp⟩
    · simp only [List.take_left'] at hcs_i ⊢
      rw [hcc_net, callStarts_append, hcs_blk_starts, List.getElem?_append_right (Nat.le_refl _),
        Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq, MachineEvent.recv.injEq] at hcs_i
      subst hcs_i; rw [htr_net]; exact ⟨fun _ => hpath_ek p hpw, fun _ => hprom_true promote hp⟩
  have hread_blk : ∀ evz ∈ blk.zip (runMoves [m_dec] (runTraceMoves r ms_net)).2,
      evz.2.kind = .recv →
      ReadOKWith (recvRepresentations interp' r S g₁ (ms_net ++ [m_dec]))
        (preKeyRepresentations interp' r S g₁ (ms_net ++ [m_dec])) evz.1 evz.2 := by
    simp only [runMoves, List.append_nil, hvis_m_net, hv_split, blk, τ₂, List.zip_cons_cons]
    intro evz hevz hk
    rcases List.mem_cons.mp hevz with rfl | htail
    · exact ReadOKWith.mono (recvRepresentations_append_subset interp' r S g₁ ms_net [m_dec])
        (preKeyRepresentations_append_subset interp' r S g₁ ms_net [m_dec])
        (readOKWith_of_readsFaithfully htr_net rfl hread_inp)
    · rcases List.mem_append.mp (List.of_mem_zip htail).2 with hd | ho
      · rw [hdrs_kind _ hd] at hk; cases hk
      · rcases List.mem_singleton.mp ho with rfl; rw [← hvo_bme.1] at hk; cases hk
  have hout' : OutcomeFaithful r ok (ms_net ++ [m_dec]) :=
    outcomeFaithful_append hex_net.2 fun j mj hj => by
      rcases j with _ | j
      · simp only [List.getElem?_cons_zero, Option.some.injEq] at hj; subst hj
        simp only [List.take_zero, List.append_nil]
        exact ⟨fun ds hr => absurd hr (hnot_rej ds), fun _ => hok_k⟩
      · simp at hj
  refine ⟨τ₂, .split hpieces_ne hpieces_pref (.keep (fun _ h => nomatch h) .nil),
    ext, m_dec, msgIdx, k, out, g₁, hkn_m, hm_dec, hg₁_addr,
    fun i hi => hg₁_σ i (htr' ▸ hi), htr_net.symm ▸ hmsg, hτ₂_k, hτ₂_all, ?_⟩
  rw [List.take_of_length_le (by simp [τ₂, k])]
  exact ⟨matchedPrefix_append hex_net.1 hrun'
    (roleFaithful_snoc_party hex_net.1.2.2.1 hparty hwho_k) hpath' hread_blk hF_blk, hout'⟩

/-- Parametric whisper-path collision excuse transfer for mode `mode`. -/
theorem xlate_exc_w_m {mode : UAMode} (hXI : XlateInvSpecM mode)
    (h_m2c : AcceptsViaMovesToCliSpecM mode) : XlateExcWSpecM mode := by
  intro interp' r S who ok evs ev g₀ ss₀ vis₀ peer out b t_clean accepted
    hwf hS hsched _ hexp₀ _ hcmd hexit hcoins hrep₀ hpath hncol τ₁ g ms _ _ hexc_m
  have hsched₀ : SchedFits (callsOf evs) who ok := by
    rw [Symbolic.Proofs.Swarm.UA.Base.callsOf_append] at hsched; exact schedFits_prefix hsched
  have hpath_hdr : ∀ p, parsePreKeyWire ev.input = some p →
      p.version = 4 ∧ p.identityKey.take 33 = ecKey (pubBytes interp' (secretBytes r 0)) := by
    intro q hq
    rcases hpath with ⟨_, hinp, _⟩ | ⟨p, hpw, _, hver, hik, _⟩
    · rw [hinp] at hq
      simp [parsePreKeyWire, _root_.DY.Libsignal.TripleRatchet.Refinement.wireWhisperTag,
        _root_.DY.Libsignal.PQXDH.Refinement.wirePrekeyTag] at hq
    · injection (hpw.symm.trans hq) with hqp; subst hqp; exact ⟨hver, hik⟩
  have hexc_u : SignalMsgAcceptedOnlyViaCollisionM mode interp' r S g₀ ss₀ evs ev b := by
    rw [signalMsgExcM_iff]
    refine ⟨hrep₀, fun g' ss' vis' hexp' hnrc' => ?_⟩
    obtain ⟨τ₁', ms', hexp_c', hnrc_c', htr', hsalts', hpre', hpt'⟩ :=
      hXI hwf hS hsched₀ hexp' hnrc'
    rw [repsCollideM_iff]
    rcases hexc_m.2 τ₁' g' ms' hexp_c' hnrc_c' with hall_col | ⟨⟨t₀, ht₀_m, hacc_m⟩, hall_acc⟩
    · exact Or.inl fun t ht => (hall_col t (recvRepresentations_eq htr' b ▸ ht)).elim
        (fun h => Or.inl ((recvCollision_iff htr' hsalts' hpre' hpt').mp h))
        (fun h => Or.inr ((reselectCollision_iff htr' hsalts' hpre' hpt').mp h))
    · refine Or.inr ⟨⟨t₀, (recvRepresentations_eq htr' b).symm ▸ ht₀_m,
        h_m2c hwf hS hsched hexp' hexp_c' htr' hcmd hexit hcoins hpath_hdr hacc_m⟩,
        fun t ht hacc_u => (recvCollision_iff htr' hsalts' hpre' hpt').mp (hall_acc t
          (recvRepresentations_eq htr' b ▸ ht)
          (acceptsViaCliM_to_acceptsViaCliMoves hsched hexp_c' htr' hcmd hexit hacc_u))⟩
  apply hncol; rw [collisionAfterM_iff]
  refine ⟨evs, ev, [], g₀, ss₀, vis₀, rfl, hexp₀, ?_⟩
  rw [nextEventCollidesM_iff]; simp only [hcmd]; refine ⟨⟨out, hexit⟩, ?_⟩
  rcases hpath with ⟨body, hinp, rfl⟩ | ⟨p, hpw, rfl, hver, hik, hkb⟩
  · rw [hinp]; exact Or.inl ⟨rfl, hexc_u⟩
  · cases hinp : ev.input with
    | nil => rw [hinp] at hpw; cases hpw
    | cons tag body => exact Or.inr ⟨p, hinp ▸ hpw, Or.inl ⟨hkb, hver, hik, hexc_u⟩⟩

/-- Transfers whisper-path collision excuses from move-level explanations to `Step`-level
explanations given `AcceptsViaMovesToCliSpec`. -/
theorem xlate_exc_w_of_movesToCli (h_m2c : AcceptsViaMovesToCliSpec) : XlateExcWSpec :=
  xlate_exc_w_m (mode := .classical) xlate_inv h_m2c

end Symbolic.Proofs.Swarm.UA.XlateExcW
