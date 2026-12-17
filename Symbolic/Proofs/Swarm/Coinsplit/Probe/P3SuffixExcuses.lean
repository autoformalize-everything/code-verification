/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.SpecLemmas.Refinement.Composed.MatchedPrefix -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.CBad -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Cli.RetiredStatement -- proof-setup: allow-public-import
import Symbolic.Specifications.Model.EquationalTheory.SymEnc
import Symbolic.Proofs.SpecLemmas.Model.EquationalTheory.SymEnc
import Symbolic.Proofs.Swarm.CREF.Initiate.InitRej
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.Swarm.CREF.RecvPrekeyNew.AcceptRecRelT1Pure
import Symbolic.Proofs.Swarm.CREF.RecvPrekeyNew.AcceptTie
import Symbolic.Proofs.Swarm.CREF.TR.FreshSigmaHead
import Symbolic.Proofs.Swarm.CREF.TR.FreshSigmaReach
import Symbolic.Proofs.Swarm.CREF.TR.RecvDec
import Symbolic.Proofs.Swarm.CREF.Xpl.InvCommon
import Symbolic.Proofs.Swarm.Coinsplit.Slots.S1CoinSplitAlgebra

/-!
# Accepted `recv` Coin-Cut Dichotomy and Suffix Two-Cut Reduction

Proves:
1. `accepted_recv_blk_dichotomy_of_rngLengths`: on a 32-byte `.rng` call block
   `[.recv w, .rng coins, .accept pt]` under 32-byte `.single` `.rng` length faithfulness,
   an accepted `recv` cut equals `[.recv w, .accept pt]` or `[.recv w, .rng coins, .accept pt]`
   (and strictly the latter for `Move.bobStart`).
2. `acceptsViaCli_iff_two_mids`: two-cut characterization of
   `ModelAcceptsTermAfterAttackerSendsMoves` on accepted 32-byte `.recv` suffixes.
-/

public section

cref_hide_foreign_instances

set_option autoImplicit false

namespace Symbolic.Swarm.Coinsplit.P3

cref_open
open CryptoProofLib.Refinement (ExternInterpretation)
open _root_.DY (Participant ExecTrace Trace)
open _root_.DY.Libsignal (HwBytes)
open _root_.DY.Libsignal.HwEvents (MachineEvent)
open _root_.DY.Libsignal.TripleRatchet (parseTrSignalMsg)
open _root_.DY.Libsignal.Composed
open _root_.DY.Libsignal.Composed.Refinement
open _root_.DY.Libsignal.Composed.Refinement.Cli
open Symbolic.Swarm.CREF
open Symbolic.Swarm.CREF.CliPure (rpkT1_newRandoms_bobStartTr)
open Symbolic.Swarm.CREF.TR.FreshSigma
open Symbolic.Swarm.CREF.TR.RecvDec (decryptSkipped_next_eq newRandoms_decSkippedTr)
open Symbolic.Swarm.Coinsplit.S1

private theorem sticky_acceptsVia_append_iff {interpretation : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {who : List Participant}
    {ok : Nat → Bool} {g : Ghost} {ms : List Move} {τ₁ : List MachineEvent}
    {e : MachineEvent} {τ₂ τ' : List MachineEvent} {t : DY.Bytes}
    (hacc : ∃ pt, (τ₂.filter fun e => eventKind e != .rng).head? = some (.accept pt)) :
    ModelAcceptsTermAfterCoinSplit interpretation r S who ok g ms τ₁ e (τ₂ ++ τ') t ↔
      ModelAcceptsTermAfterCoinSplit interpretation r S who ok g ms τ₁ e τ₂ t := by
  constructor
  · rintro ⟨ext, m, msgIdx, k, pt, g₁, hkn, hd, ha, hσ, hm, hk, hpin, hok⟩
    have hlt : k < τ₂.length := by
      by_contra hge
      rw [List.take_append, List.take_of_length_le (by omega), List.all_append,
        Bool.and_eq_true] at hpin
      obtain ⟨pt₀, hpt₀⟩ := hacc
      have hnil : τ₂.filter (fun e => eventKind e != .rng) = [] :=
        List.filter_eq_nil_iff.mpr fun a ha => by
          simpa using List.all_eq_true.1 hpin.1 a ha
      rw [hnil] at hpt₀; simp at hpt₀
    rw [List.take_append_of_le_length (by omega)] at hpin hok
    rw [List.getElem?_append_left hlt] at hk
    exact ⟨ext, m, msgIdx, k, pt, g₁, hkn, hd, ha, hσ, hm, hk, hpin, hok⟩
  · rintro ⟨ext, m, msgIdx, k, pt, g₁, hkn, hd, ha, hσ, hm, hk, hpin, hok⟩
    have hlt : k < τ₂.length := (List.getElem?_eq_some_iff.mp hk).1
    exact ⟨ext, m, msgIdx, k, pt, g₁, hkn, hd, ha, hσ, hm,
      (List.getElem?_append_left hlt).trans hk,
      (List.take_append_of_le_length (Nat.le_of_lt hlt)).symm ▸ hpin,
      (List.take_append_of_le_length hlt).symm ▸ hok⟩

/-! ## Accepted `recv` Coin-Cut Dichotomy -/

private theorem match_2_elem_no_rng {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {w pt : HwBytes} {pieces : List HwBytes}
    {v0 v2 : VisEntry}
    (hmatch : List.Forall₂ (EventMatchesEntry interp r S g)
      (.recv w :: (pieces.map MachineEvent.rng ++ [.accept pt])) [v0, v2]) :
    pieces = [] := by
  have hlen := hmatch.length_eq
  simp at hlen
  exact hlen

private theorem match_3_elem_rng32 {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {w coins pt : HwBytes} {pieces : List HwBytes}
    {ts : Nat} {v0 v2 : VisEntry} (hcoins : coins.length = 32) (hσ : (g.σ ts 32).length = 32)
    (hpref : pieces.flatten <+: coins)
    (hmatch : List.Forall₂ (EventMatchesEntry interp r S g)
      (.recv w :: (pieces.map MachineEvent.rng ++ [.accept pt]))
      [v0, rngEntry (randTerm ts 32), v2]) :
    pieces = [coins] := by
  cases pieces with
  | nil => have hlen := hmatch.length_eq; simp at hlen
  | cons p qs =>
    cases qs with
    | cons _ _ => have hlen := hmatch.length_eq; simp at hlen
    | nil =>
      cases hmatch with
      | cons _ htail =>
        cases htail with
        | cons hm1 _ =>
          have hp_eq : p = g.σ ts 32 := by
            have hs : gamma interp S g (randTerm ts 32) = p := by
              simpa [rngEntry, eventBytes] using hm1.2
            simpa [gamma_randTerm] using hs.symm
          obtain ⟨rest, hrest⟩ := hpref
          simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at hrest
          have hrest_nil : rest = [] := List.eq_nil_of_length_eq_zero (by
            have hl := congrArg List.length hrest
            rw [List.length_append, hp_eq, hσ, hcoins] at hl; omega)
          subst hrest_nil; rw [List.append_nil] at hrest; subst hrest; rfl

private theorem newRandoms_decryptSkipped_of_accept {me : Participant}
    {sIdx mIdx skIdx pqIdx : Nat} {spIdx : UInt32} {wr : Bool} {tr : ExecTrace}
    (hacc : ∃ v ∈ (Move.decryptSkipped me sIdx mIdx skIdx pqIdx spIdx wr).vis tr, v.kind = .accept) :
    newRandoms tr ((Move.decryptSkipped me sIdx mIdx skIdx pqIdx spIdx wr).next tr) = [] := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hst, hmsg, hparse, hver, hsk, hunused,
      hspqr, hpq, hmac, hdec, _, hfind⟩ := skippedHit_of_decryptSkipped hacc
  rw [decryptSkipped_next_eq hst hmsg hparse hver hsk hunused hspqr hpq hmac hdec hfind]
  exact newRandoms_decSkippedTr ..

/-- Accepted-`recv` cut dichotomy under move-level `.single` `.rng` length faithfulness. -/
theorem accepted_recv_blk_dichotomy_of_rngLengths {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost} {tr : ExecTrace} {m : Move}
    {w coins pt : HwBytes} {blk_hw : List MachineEvent} (hcoins : coins.length = 32)
    (hrng : ∀ (v : VisEntry) (t : _root_.DY.Bytes), v ∈ m.vis tr →
      v.kind = .rng → v.layout = .single → v.terms = [t] → (gamma interp S g t).length = 32)
    (hread : isReadMove m = true) (_hanc : m.LogsSessionCompletion tr)
    (hexp : exposures tr (m.next tr) = [])
    (hcs : CoinSplit [.recv w, .rng coins, .accept pt] blk_hw)
    (hmatch : List.Forall₂ (EventMatchesEntry interp r S g) blk_hw (m.vis tr)) :
    (blk_hw = [.recv w, .accept pt] ∨ blk_hw = [.recv w, .rng coins, .accept pt]) ∧
      ((∃ b a kh regA mh pq sp sh, m = .bobStart b a kh regA mh pq sp sh) →
        blk_hw = [.recv w, .rng coins, .accept pt]) := by
  obtain ⟨pieces, _, hpref, rfl⟩ :=
    coinSplit_triple_rng_inv (by simp [eventKind]) (by simp [eventKind]) hcs
  have hacc_mem : ∃ v ∈ m.vis tr, v.kind = .accept := by
    obtain ⟨v, hv, hrv⟩ := xpl_forall₂_mem_left hmatch (.accept pt) (by simp)
    exact ⟨v, hv, hrv.1.symm⟩
  have hσ32_of : rngEntry (randTerm tr.length 32) ∈ m.vis tr → (g.σ tr.length 32).length = 32 := by
    intro hmem
    have h := hrng (rngEntry (randTerm tr.length 32)) (randTerm tr.length 32) hmem rfl rfl rfl
    simpa [gamma_randTerm] using h
  cases m <;> simp only [isReadMove, Bool.false_eq_true] at hread
  case bobStart b a kh regA mh pq sp sh =>
    let mb : Move := .bobStart b a kh regA mh pq sp sh
    have hvis_eq : mb.vis tr = (bobVis tr (mb.next tr) mh (bobOpkPk b kh tr)).take sh := by
      unfold Move.vis; dsimp only [mb]; rw [hexp, List.append_nil]
    have hpt_some : ∃ ptTerm, receivedPlaintext tr (mb.next tr) = some ptTerm := by
      rcases hpt : receivedPlaintext tr (mb.next tr) with _ | ptTerm
      · obtain ⟨v, hv, hvk⟩ := hacc_mem
        rw [hvis_eq] at hv; have hv' := List.mem_of_mem_take hv
        unfold bobVis at hv'; rw [hpt] at hv'
        simp only [Option.map_none, Option.toList_none, List.append_nil, List.mem_cons, List.mem_map] at hv'
        rcases hv' with rfl | ⟨_, _, rfl⟩ <;> cases hvk
      · exact ⟨ptTerm, rfl⟩
    obtain ⟨ptTerm, hpt⟩ := hpt_some
    obtain ⟨w_ok⟩ := rpkT_bobStart_inv hpt
    have hnr : newRandoms tr (mb.next tr) = [(randTerm tr.length 32, 32)] := by
      rw [w_ok.next_eq]; exact rpkT1_newRandoms_bobStartTr ..
    have hbvis : bobVis tr (mb.next tr) mh (bobOpkPk b kh tr) =
        [⟨.recv, received tr [mh.ek, mh.ct, mh.msg] ++ (bobOpkPk b kh tr).toList, .preKeyRecv, none⟩,
         rngEntry (randTerm tr.length 32),
         ⟨.accept, [ptTerm], .single, eventIdx isBobDone tr (mb.next tr)⟩] := by
      unfold bobVis; rw [hnr, hpt]; rfl
    have hsh3 : 3 ≤ sh := by
      obtain ⟨v, hv, hvk⟩ := hacc_mem; rw [hvis_eq, hbvis] at hv
      rcases sh with _ | _ | _ | _
      · simp at hv
      · simp at hv; subst hv; cases hvk
      · simp at hv; rcases hv with rfl | rfl <;> cases hvk
      · omega
    have hvis_full : mb.vis tr =
        [⟨.recv, received tr [mh.ek, mh.ct, mh.msg] ++ (bobOpkPk b kh tr).toList, .preKeyRecv, none⟩,
         rngEntry (randTerm tr.length 32),
         ⟨.accept, [ptTerm], .single, eventIdx isBobDone tr (mb.next tr)⟩] := by
      rw [hvis_eq, hbvis, List.take_of_length_le hsh3]
    have hσ32 := hσ32_of (by rw [hvis_full]; simp)
    rw [hvis_full] at hmatch
    rw [match_3_elem_rng32 hcoins hσ32 hpref hmatch]
    exact ⟨Or.inr rfl, fun _ => rfl⟩
  case decrypt me sIdx mIdx pqIdx spIdx wr =>
    let md : Move := .decrypt me sIdx mIdx pqIdx spIdx wr
    have hvis_eq : md.vis tr = decVis tr (md.next tr) sIdx mIdx wr := by
      unfold Move.vis; dsimp only [md]; rw [hexp, List.append_nil]
    by_cases hnr0 : newRandoms tr (md.next tr) = []
    · obtain ⟨v, hv, hvk⟩ := hacc_mem; rw [hvis_eq] at hv
      obtain ⟨ptTerm, hpt⟩ : ∃ ptTerm, receivedPlaintext tr (md.next tr) = some ptTerm := by
        rcases hpt : receivedPlaintext tr (md.next tr) with _ | ptTerm
        · unfold decVis at hv; rw [hpt, hnr0] at hv
          simp only [Option.map_none, Option.toList_none, List.map_nil, List.append_nil] at hv
          rcases hm : tr.getMessageSentAt mIdx with _ | _
          · simp [hm] at hv
          · simp [hm] at hv; subst hv; cases hvk
        · exact ⟨ptTerm, rfl⟩
      obtain ⟨msgTerm, hmsg⟩ : ∃ msgTerm, tr.getMessageSentAt mIdx = some msgTerm := by
        cases hm : tr.getMessageSentAt mIdx with
        | some msgTerm => exact ⟨msgTerm, rfl⟩
        | none =>
          rw [hvis_eq] at hmatch; unfold decVis at hmatch; rw [hm, hnr0, hpt] at hmatch
          cases hmatch with | cons hhd _ => cases hhd.1
      have hdvis : md.vis tr =
          [⟨.recv, [msgTerm], if wr then .preKeyInner (sessionBaseKeys tr sIdx) else .whisper, none⟩,
           ⟨.accept, [ptTerm], .single, none⟩] := by
        rw [hvis_eq]; unfold decVis; rw [hmsg, hnr0, hpt]; rfl
      rw [hdvis] at hmatch; rw [match_2_elem_no_rng hmatch]
      exact ⟨Or.inl rfl, by rintro ⟨_, _, _, _, _, _, _, _, h⟩; cases h⟩
    · have hrng_vis : ∃ v ∈ md.vis tr, v.kind = .rng := by
        by_contra hno
        exact hnr0 ((newRandoms_eq_nil_iff_no_rng_vis_decrypt ..).mp fun v hv hk => hno ⟨v, hv, hk⟩)
      obtain ⟨_, msgTerm, _, _, _, _, _, _, ptTerm, _, hmsg, _, _, _, _, _, _, _, _, _, hpt, hnr⟩ :=
        ratchet_of_rng hrng_vis hacc_mem
      have hdvis : md.vis tr =
          [⟨.recv, [msgTerm], if wr then .preKeyInner (sessionBaseKeys tr sIdx) else .whisper, none⟩,
           rngEntry (randTerm tr.length 32), ⟨.accept, [ptTerm], .single, none⟩] := by
        rw [hvis_eq]; unfold decVis; rw [hmsg, hnr, hpt]; rfl
      have hσ32 := hσ32_of (by rw [hdvis]; simp)
      rw [hdvis] at hmatch; rw [match_3_elem_rng32 hcoins hσ32 hpref hmatch]
      exact ⟨Or.inr rfl, by rintro ⟨_, _, _, _, _, _, _, _, h⟩; cases h⟩
  case decryptSkipped me sIdx mIdx skIdx pqIdx spIdx wr =>
    let ms : Move := .decryptSkipped me sIdx mIdx skIdx pqIdx spIdx wr
    have hvis_eq : ms.vis tr = decVis tr (ms.next tr) sIdx mIdx wr := by
      unfold Move.vis; dsimp only [ms]; rw [hexp, List.append_nil]
    have hnr0 := newRandoms_decryptSkipped_of_accept hacc_mem
    obtain ⟨_, msgTerm, _, _, _, _, _, _, _, ptTerm, _, hmsg, _, _, _, _, _, _, _, _, hpt, _⟩ :=
      skippedHit_of_decryptSkipped hacc_mem
    have hdvis : ms.vis tr =
        [⟨.recv, [msgTerm], if wr then .preKeyInner (sessionBaseKeys tr sIdx) else .whisper, none⟩,
         ⟨.accept, [ptTerm], .single, none⟩] := by
      rw [hvis_eq]; unfold decVis; rw [hmsg, hnr0, hpt]; rfl
    rw [hdvis] at hmatch; rw [match_2_elem_no_rng hmatch]
    exact ⟨Or.inl rfl, by rintro ⟨_, _, _, _, _, _, _, _, h⟩; cases h⟩

/-! ## Suffix Two-Cut Reduction (`acceptsViaCli_iff_two_mids`) -/

private theorem getElem?_map_rng_accept_eq_accept {pieces : List HwBytes} {pt pt' : HwBytes} {k : Nat}
    (hk : (pieces.map MachineEvent.rng ++ [MachineEvent.accept pt])[k]? = some (.accept pt')) :
    k = pieces.length ∧ pt' = pt := by
  rcases Nat.lt_trichotomy k pieces.length with hlt | rfl | hgt
  · rw [List.getElem?_append_left (by simp [hlt]), List.getElem?_map] at hk
    rcases pieces[k]? with _ | _ <;> simp at hk
  · rw [List.getElem?_append_right (by simp)] at hk; simp at hk; exact ⟨rfl, hk.symm⟩
  · rw [List.getElem?_eq_none (by simp; omega)] at hk; cases hk

private theorem decrypt_vis_eq {m : Move} {msgIdx : Nat} (hm : m.decryptMsgIdx? = some msgIdx)
    (tr : ExecTrace) :
    ∃ stateIdx wrapped,
      m.vis tr = decVis tr (m.next tr) stateIdx msgIdx wrapped ++ exposures tr (m.next tr) := by
  cases m <;> simp [Move.decryptMsgIdx?] at hm
  all_goals (subst hm; exact ⟨_, _, rfl⟩)

private theorem recvRepresentations_updateFreshAt_of_stampsLt
    {interp : ExternInterpretation} {r₀ : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {ms : List Move} {b : HwBytes} {t : _root_.DY.Bytes}
    (ht : t ∈ recvRepresentations interp r₀ S g ms b) {ts : Nat}
    (ht_lt : StampsLt interp S g ts t) (n : Nat) (coins : HwBytes) :
    t ∈ recvRepresentations interp r₀ S { g with σ := updateFreshAt g.σ ts n coins } ms b := by
  refine ⟨ht.1, by rw [gamma_updateFreshAt_of_stampsLt interp S g ts n coins t ht_lt]; exact ht.2.1,
    ht.2.2.1, fun msg hparse => ?_⟩
  obtain ⟨hw_lt, hm_lt, hrk_lt, hct_lt, hpq_lt⟩ := stampsLt_parseTrSignalMsg ht_lt hparse
  have hmsg := ht.2.2.2 msg hparse
  refine ⟨by rw [gamma_updateFreshAt_of_stampsLt interp S g ts n coins msg.wire hw_lt]; exact hmsg.1,
    by rw [gamma_updateFreshAt_of_stampsLt interp S g ts n coins msg.mac hm_lt]; exact hmsg.2.1,
    hmsg.2.2.1, fun sm hsm => ?_⟩
  have hsm' := hmsg.2.2.2 sm hsm
  exact ⟨by rw [gamma_updateFreshAt_of_stampsLt interp S g ts n coins msg.ciphertext hct_lt]; exact hsm'.1,
    by rw [gamma_updateFreshAt_of_stampsLt interp S g ts n coins msg.ratchetKey hrk_lt]; exact hsm'.2.1,
    by rw [gamma_updateFreshAt_of_stampsLt interp S g ts n coins msg.pqRatchet hpq_lt]; exact hsm'.2.2.1,
    hsm'.2.2.2⟩

private theorem acceptsVia_pieces_to_two_mids {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {who : List Participant} {ok : Nat → Bool} {g' : Ghost}
    {ms' : List Move} {τ₁' : List MachineEvent} {e : MachineEvent} {pieces : List HwBytes}
    {coins pt : HwBytes} {t : _root_.DY.Bytes}
    (hacc : ModelAcceptsTermAfterCoinSplit interp r S who ok g' ms' τ₁' e
      (pieces.map MachineEvent.rng ++ [.accept pt]) t) :
    ModelAcceptsTermAfterCoinSplit interp r S who ok g' ms' τ₁' e [.accept pt] t ∨
      ModelAcceptsTermAfterCoinSplit interp r S who ok g' ms' τ₁' e [.rng coins, .accept pt] t := by
  cases pieces with
  | nil => exact Or.inl hacc
  | cons p qs =>
    right
    obtain ⟨ext, m, msgIdx, k, pt', g₁, hext, hm_dec, haddr, hσ_eq, hmsg, hk, _, hex⟩ := hacc
    obtain ⟨rfl, hpt_eq⟩ := getElem?_map_rng_accept_eq_accept hk
    subst pt'
    rw [List.take_of_length_le (by simp)] at hex
    let ms_pre := ms' ++ ext.map .attackerSend
    let tr_pre := runTraceMoves r ms_pre
    let tr_next := m.next tr_pre
    let nr := newRandoms tr_pre tr_next
    let idx := tr_pre.length
    change tr_pre.getMessageSentAt msgIdx = some t at hmsg
    have hfor : List.Forall₂ (EventMatchesEntry interp r S g₁)
        (τ₁' ++ e :: ((p :: qs).map MachineEvent.rng ++ [.accept pt]))
        (runVis r ms_pre ++ m.vis tr_pre) := by
      have hf := hex.1.2.2.2.2.2; rwa [runVis_snoc] at hf
    obtain ⟨stateIdx, wrapped, hvis_m⟩ := decrypt_vis_eq hm_dec tr_pre
    let v_recv : VisEntry :=
      ⟨.recv, [t], if wrapped then .preKeyInner (sessionBaseKeys tr_pre stateIdx) else .whisper, none⟩
    have hexp_nil : exposures tr_pre tr_next = [] := by
      by_contra hne
      obtain ⟨exp_init, v_last, hexp_eq, hmem_last⟩ := snoc_of_ne_nil _ hne
      have hfor' := hfor
      rw [hvis_m, hexp_eq, show τ₁' ++ e :: ((p :: qs).map MachineEvent.rng ++ [.accept pt]) =
        (τ₁' ++ (e :: (p :: qs).map MachineEvent.rng)) ++ [.accept pt] by simp,
        show runVis r ms_pre ++ (decVis tr_pre tr_next stateIdx msgIdx wrapped ++ (exp_init ++ [v_last])) =
        (runVis r ms_pre ++ decVis tr_pre tr_next stateIdx msgIdx wrapped ++ exp_init) ++ [v_last] by
          simp [List.append_assoc]] at hfor'
      have hkind := (forall2_snoc_inv hfor').2.1
      rw [exposures_kind_eq_leak hmem_last] at hkind; cases hkind
    have hpt_some : ∃ ptTerm, receivedPlaintext tr_pre tr_next = some ptTerm := by
      rcases hpt_opt : receivedPlaintext tr_pre tr_next with _ | ptTerm
      · exfalso
        have hdec_eq : decVis tr_pre tr_next stateIdx msgIdx wrapped =
            v_recv :: nr.map (fun r => rngEntry r.1) := by
          unfold decVis; simp [hmsg, hpt_opt, v_recv, nr]
        obtain ⟨_, v_last, hvis_eq, hmem_last⟩ :=
          snoc_of_ne_nil (v_recv :: nr.map (fun r => rngEntry r.1)) (by simp)
        have hfor' := hfor
        rw [hvis_m, hexp_nil, List.append_nil, hdec_eq, hvis_eq,
          show τ₁' ++ e :: ((p :: qs).map MachineEvent.rng ++ [.accept pt]) =
            (τ₁' ++ (e :: (p :: qs).map MachineEvent.rng)) ++ [.accept pt] by simp,
          ← List.append_assoc] at hfor'
        have hkind := (forall2_snoc_inv hfor').2.1
        rcases List.mem_cons.mp hmem_last with rfl | hmem_rng
        · cases hkind
        · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hmem_rng; cases hkind
      · exact ⟨ptTerm, rfl⟩
    obtain ⟨ptTerm, hpt_term⟩ := hpt_some
    let v_acc : VisEntry := ⟨.accept, [ptTerm], .single, none⟩
    have hvis_m' : m.vis tr_pre = (v_recv :: nr.map (fun r => rngEntry r.1)) ++ [v_acc] := by
      rw [hvis_m, hexp_nil, List.append_nil]; unfold decVis
      change _ = (v_recv :: (newRandoms tr_pre tr_next).map (fun r => rngEntry r.1)) ++ [v_acc]
      simp [hmsg, hpt_term, v_recv, v_acc, tr_next]
    obtain ⟨hfor₁, hm_acc⟩ : List.Forall₂ (EventMatchesEntry interp r S g₁)
        (τ₁' ++ (e :: (p :: qs).map MachineEvent.rng))
        (runVis r ms_pre ++ (v_recv :: nr.map (fun r => rngEntry r.1))) ∧
        EventMatchesEntry interp r S g₁ (.accept pt) v_acc := by
      have hfor' := hfor
      rw [hvis_m', show τ₁' ++ e :: ((p :: qs).map MachineEvent.rng ++ [.accept pt]) =
        (τ₁' ++ (e :: (p :: qs).map MachineEvent.rng)) ++ [.accept pt] by simp,
        ← List.append_assoc (runVis r ms_pre)] at hfor'
      exact forall2_snoc_inv hfor'
    have hnr_ne : nr ≠ [] := by
      intro hnr_nil; rw [hnr_nil, List.map_nil] at hfor₁
      obtain ⟨rng_init, rng_last, hrng_eq, hmem_rng⟩ := snoc_of_ne_nil ((p :: qs).map MachineEvent.rng) (by simp)
      rw [hrng_eq, show τ₁' ++ (e :: (rng_init ++ [rng_last])) =
        (τ₁' ++ (e :: rng_init)) ++ [rng_last] by simp] at hfor₁
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hmem_rng
      cases (forall2_snoc_inv hfor₁).2.1
    have hacc_vis : ∃ v ∈ m.vis tr_pre, v.kind = .accept := ⟨v_acc, by rw [hvis_m']; simp, rfl⟩
    have ⟨hnr_eq, msg, k_cip, iv_cip, hparse, hdec⟩ :
        nr = [(randTerm idx 32, 32)] ∧
        ∃ msg k iv, parseTrSignalMsg t = some msg ∧ _root_.DY.SymEnc.CanSymEnc.symDec k iv msg.ciphertext = some ptTerm := by
      cases m with
      | decryptSkipped _ _ _ _ _ _ _ => exact absurd (newRandoms_decryptSkipped_of_accept hacc_vis) hnr_ne
      | decrypt me si mi pq sp wr =>
        simp only [Move.decryptMsgIdx?, Option.some.injEq] at hm_dec; subst mi
        have hrng_vis : ∃ v ∈ (Move.decrypt me si msgIdx pq sp wr).vis tr_pre, v.kind = .rng := by
          by_contra hno
          exact hnr_ne ((newRandoms_eq_nil_iff_no_rng_vis_decrypt ..).mp fun v hv hk => hno ⟨v, hv, hk⟩)
        obtain ⟨_, t', msg, _, _, _, _, _, ptTerm', _, hmsg', hparse, _, _, _, _, _, _, _, hdec, hpt', hnr⟩ :=
          ratchet_of_rng hrng_vis hacc_vis
        have ht_eq := Option.some.inj (hmsg'.symm.trans hmsg); subst t'
        have hpt_eq := Option.some.inj (hpt'.symm.trans hpt_term); subst ptTerm'
        exact ⟨hnr, msg, _, _, hparse, hdec⟩
      | _ => cases hm_dec
    rw [hnr_eq, List.map_singleton] at hfor₁
    have hqs_nil : qs = [] := by
      cases qs with
      | nil => rfl
      | cons q qs' =>
        exfalso
        obtain ⟨rng_init, rng_last, hrng_eq, _⟩ := snoc_of_ne_nil ((q :: qs').map MachineEvent.rng) (by simp)
        have hmap_eq : (p :: q :: qs').map MachineEvent.rng = (.rng p :: rng_init) ++ [rng_last] := by simp [hrng_eq]
        rw [hmap_eq, show τ₁' ++ (e :: ((.rng p :: rng_init) ++ [rng_last])) =
          (τ₁' ++ (e :: .rng p :: rng_init)) ++ [rng_last] by simp,
          show runVis r ms_pre ++ [v_recv, rngEntry (randTerm idx 32)] =
          (runVis r ms_pre ++ [v_recv]) ++ [rngEntry (randTerm idx 32)] by simp] at hfor₁
        obtain ⟨hfor₂, _⟩ := forall2_snoc_inv hfor₁
        obtain ⟨rng_init₂, rng_prev, hrng_eq₂, _⟩ := snoc_of_ne_nil (.rng p :: rng_init) (by simp)
        have hmem_all : rng_prev ∈ (p :: q :: qs').map MachineEvent.rng := by rw [hmap_eq, hrng_eq₂]; simp
        rw [hrng_eq₂, show τ₁' ++ (e :: (rng_init₂ ++ [rng_prev])) =
          (τ₁' ++ (e :: rng_init₂)) ++ [rng_prev] by simp] at hfor₂
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hmem_all
        cases (forall2_snoc_inv hfor₂).2.1
    subst hqs_nil
    simp only [List.map_cons, List.map_nil] at hfor₁ hex
    have hfor_peel₁ : List.Forall₂ (EventMatchesEntry interp r S g₁) (τ₁' ++ [e]) (runVis r ms_pre ++ [v_recv]) := by
      rw [show τ₁' ++ [e, .rng p] = (τ₁' ++ [e]) ++ [.rng p] by simp,
        show runVis r ms_pre ++ [v_recv, rngEntry (randTerm idx 32)] =
          (runVis r ms_pre ++ [v_recv]) ++ [rngEntry (randTerm idx 32)] by simp] at hfor₁
      exact (forall2_snoc_inv hfor₁).1
    obtain ⟨hfor_pre, hm_recv⟩ := forall2_snoc_inv hfor_peel₁
    have hvis_m_3 : m.vis tr_pre = [v_recv, rngEntry (randTerm idx 32), v_acc] := by rw [hvis_m', hnr_eq]; rfl
    let g₂ : Ghost := { g₁ with σ := updateFreshAt g₁.σ idx 32 coins }
    have hlen_pre : τ₁'.length = (runVis r ms_pre).length := hfor_pre.length_eq
    have hmp_pre₁ := (matchedPrefix_prefix hlen_pre hex.1).1
    have htr_pre := traceEntriesLt_of_reachable interp S g₁ idx hmp_pre₁.2.1.2.2.1.1 (Nat.le_refl idx)
    have hmp_pre₂ := matchedPrefix_updateFreshAt hmp_pre₁ (Nat.le_refl idx) 32 coins
    have ht_lt : StampsLt interp S g₁ idx t :=
      traceEntriesLt_knows htr_pre
        (Trace.MessageSentAt_implies_AttackerKnows tr_pre t msgIdx
          ((Trace.MessageSentAt_eq_getMessageSentAt t msgIdx tr_pre).mpr hmsg))
    have hpt_lt : StampsLt interp S g₁ idx ptTerm :=
      stampsLt_symDec hdec (stampsLt_parseTrSignalMsg ht_lt hparse).2.2.2.1
    have hv_recv_lt : VisStampsLt interp S g₁ idx v_recv := by
      refine ⟨fun u hu => List.mem_singleton.mp hu ▸ ht_lt, fun ek hek => ?_⟩
      dsimp only [v_recv, layoutKeys] at hek
      cases wrapped
      · simp at hek
      · simp only [↓reduceIte] at hek
        exact stampsLt_of_mem_sessionBaseKeys (_root_.DY.Trace.le_refl tr_pre) htr_pre hek
    have hv_acc_lt : VisStampsLt interp S g₁ idx v_acc :=
      visStampsLt_of_terms rfl fun u hu => List.mem_singleton.mp hu ▸ hpt_lt
    have hF_blk : List.Forall₂ (EventMatchesEntry interp r S g₂)
        [e, .rng coins, .accept pt] (runMoves [m] tr_pre).2 := by
      simp only [runMoves, List.append_nil, hvis_m_3]
      exact .cons ((eventMatchesEntry_updateFreshAt_of_visStampsLt interp r S g₁ idx 32 coins e v_recv hv_recv_lt).mpr hm_recv)
        (.cons ⟨rfl, by simp [rngEntry, eventBytes, g₂, gamma_randTerm, updateFreshAt]⟩
          (.cons ((eventMatchesEntry_updateFreshAt_of_visStampsLt interp r S g₁ idx 32 coins (.accept pt) v_acc hv_acc_lt).mpr hm_acc) .nil))
    have hpath₂ : PathFaithful interp r S g₂ (ms_pre ++ [m]) (τ₁' ++ [e, .rng coins, .accept pt]) := by
      intro i mv promote b q hmi hpp hcs hpw
      have hcs_eq : callStarts (τ₁' ++ [e, .rng coins, .accept pt]) =
          callStarts (τ₁' ++ [e, .rng p, .accept pt]) := by
        unfold callStarts; rw [List.filter_append, List.filter_append]; congr 1
      rw [hcs_eq] at hcs
      rw [hex.1.2.2.2.1 i mv promote b q hmi hpp hcs hpw]
      refine exists_congr fun ek => and_congr_right fun hek => ?_
      have hi_le : i ≤ ms_pre.length := by
        have := (List.getElem?_eq_some_iff.mp hmi).1; simp at this; omega
      rw [List.take_append_of_le_length hi_le] at hek
      have htake_le : runTraceMoves r (ms_pre.take i) ≤ tr_pre := by
        dsimp only [tr_pre]; conv => rhs; rw [← List.take_append_drop i ms_pre]
        exact runTrace_le_append r (ms_pre.take i) (ms_pre.drop i)
      rw [gamma_updateFreshAt_of_stampsLt interp S g₁ idx 32 coins ek
        (stampsLt_of_mem_bobDoneBaseKeys htake_le htr_pre hek)]
    have hread_blk : ∀ ev ∈ [e, .rng coins, .accept pt].zip (runMoves [m] tr_pre).2, ev.2.kind = .recv →
        ReadOKWith (recvRepresentations interp r S g₂ (ms_pre ++ [m]))
          (preKeyRepresentations interp r S g₂ (ms_pre ++ [m])) ev.1 ev.2 := by
      simp only [runMoves, List.append_nil, hvis_m_3]
      intro ev hev hkind
      simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl
      · have hmem₁ : (e, v_recv) ∈ (τ₁' ++ [e, .rng p, .accept pt]).zip (runVis r (ms_pre ++ [m])) := by
          rw [runVis_snoc, hvis_m_3, List.zip_append hlen_pre]
          exact List.mem_append_right _ (List.mem_cons_self ..)
        have hrd₁ := hex.1.2.2.2.2.1 (e, v_recv) hmem₁ rfl
        dsimp only [ReadOKWith, v_recv] at hrd₁ ⊢
        cases wrapped
        · simp only [Bool.false_eq_true, ↓reduceIte] at hrd₁ ⊢
          rcases heb : eventBytes e with _ | ⟨_, _⟩
          · trivial
          · rw [heb] at hrd₁; exact recvRepresentations_updateFreshAt_of_stampsLt hrd₁ ht_lt 32 coins
        · simp only [↓reduceIte] at hrd₁ ⊢
          intro q hpw; exact recvRepresentations_updateFreshAt_of_stampsLt (hrd₁ q hpw) ht_lt 32 coins
      · cases hkind
      · cases hkind
    have hmp₂ := matchedPrefix_append hmp_pre₂ hex.1.2.1 hex.1.2.2.1 hpath₂ hread_blk hF_blk
    have hσ₂ : ∀ i, i < (runTraceMoves r ms').length → g₂.σ i = g'.σ i := fun i hi => by
      have hle_ext := _root_.DY.Trace.length_le _ _ (runTrace_le_append r ms' (ext.map .attackerSend))
      have hne_i : i ≠ idx := by dsimp only [idx, tr_pre, ms_pre]; omega
      funext sz; simp [g₂, updateFreshAt, hne_i, hσ_eq i hi]
    exact ⟨ext, m, msgIdx, 1, pt, g₂, hext, hm_dec, haddr, hσ₂, hmsg, rfl, rfl, ⟨hmp₂, hex.2⟩⟩

/-- Two-cut characterization of `ModelAcceptsTermAfterAttackerSendsMoves` on
`σ₂ = .rng coins :: .accept pt :: σ_rest` when `coins.length = 32`: an accepting decrypt step
consumes either `0` bytes (`[.accept pt]`) or all `32` bytes (`[.rng coins, .accept pt]`). -/
theorem acceptsViaCli_iff_two_mids {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {who : List Participant} {ok : Nat → Bool} {g' : Ghost}
    {ms' : List Move} {τ₁' : List MachineEvent} {e : MachineEvent} {coins pt : HwBytes}
    {σ_rest : List MachineEvent} {t : _root_.DY.Bytes} (hcoins : coins.length = 32) :
    ModelAcceptsTermAfterAttackerSendsMoves interp r S who ok g' ms' τ₁' e
        (.rng coins :: .accept pt :: σ_rest) t ↔
      ModelAcceptsTermAfterCoinSplit interp r S who ok g' ms' τ₁' e [.accept pt] t ∨
        ModelAcceptsTermAfterCoinSplit interp r S who ok g' ms' τ₁' e [.rng coins, .accept pt] t := by
  constructor
  · rintro ⟨τ₂, hcs₂, hacc⟩
    obtain ⟨pieces, τ_after, _, _, rfl, hcs_after⟩ := coinSplit_cons_rng_iff.mp hcs₂
    obtain ⟨τ_rest, rfl, _⟩ := (coinSplit_cons_nonRng_iff (by simp [eventKind])).mp hcs_after
    have hf_rng : ((pieces.map MachineEvent.rng).filter fun ev => eventKind ev != .rng) = [] := by
      simp [List.filter_eq_nil_iff, eventKind]
    have hhead : (((pieces.map MachineEvent.rng ++ [MachineEvent.accept pt]).filter
        fun ev => eventKind ev != .rng)).head? = some (.accept pt) := by
      rw [List.filter_append, hf_rng]; rfl
    have hacc' : ModelAcceptsTermAfterCoinSplit interp r S who ok g' ms' τ₁' e
        ((pieces.map MachineEvent.rng ++ [.accept pt]) ++ τ_rest) t := by
      simpa [List.append_assoc] using hacc
    exact acceptsVia_pieces_to_two_mids ((sticky_acceptsVia_append_iff ⟨pt, hhead⟩).mp hacc')
  · obtain ⟨τ_rest, hcs_rest⟩ := coinSplit_exists σ_rest
    have hkeep_pt : CoinSplit (.accept pt :: σ_rest) (.accept pt :: τ_rest) :=
      .keep (fun _ h => by cases h) hcs_rest
    rintro (hacc0 | hacc1)
    · refine ⟨.accept pt :: τ_rest, .split (pieces := []) (by simp) List.nil_prefix hkeep_pt,
        (sticky_acceptsVia_append_iff (τ₂ := [.accept pt]) ⟨pt, rfl⟩).mpr hacc0⟩
    · have hcoins_ne : coins ≠ [] := by intro h; simp [h] at hcoins
      refine ⟨.rng coins :: .accept pt :: τ_rest,
        .split (pieces := [coins]) (by simp [hcoins_ne]) (by simp) hkeep_pt,
        (sticky_acceptsVia_append_iff (τ₂ := [.rng coins, .accept pt]) ⟨pt, rfl⟩).mpr hacc1⟩

end Symbolic.Swarm.Coinsplit.P3
