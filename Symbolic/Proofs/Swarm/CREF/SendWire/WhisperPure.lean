/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.CREF.CBad -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.CBadG2.Frame -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.CBadReadableBridge -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.AcceptRecRelPure -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.RoleSnapshots -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.SendWire.Ghosts -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.FreshSigma -- proof-setup: allow-public-import
import DY.Actions.Network
import DY.Trace.Basic
import DyLeanLemmas.DY.Actions.Network
import DyLeanLemmas.DY.Actions.ProtocolEvent
import DyLeanLemmas.DY.Trace.Basic
import Symbolic.Proofs.Swarm.CREF.BobRecBaseKeyTR
import Symbolic.Proofs.Swarm.CREF.CBadG2.MacGuess
import Symbolic.Proofs.Swarm.CREF.CBadG2.Stamps
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.RecordsBridgePure
import Symbolic.Proofs.Swarm.CREF.ModelBridge
import Symbolic.Proofs.Swarm.CREF.ModelMono
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.Swarm.CREF.SendWire.GhostInvariance
import Symbolic.Proofs.Swarm.CREF.SendWire.StateInv
import Symbolic.Proofs.Swarm.CREF.SendWire.WhisperPureA
import Symbolic.Proofs.Swarm.CREF.TR.GhostsPure
import Symbolic.Proofs.Swarm.CREF.TR.RecvDec
import Symbolic.Proofs.Swarm.CREF.TR.SendRetCoinsCliPureB
import Symbolic.Proofs.Swarm.CREF.Xpl.InvCommon
import Symbolic.Proofs.Swarm.CREF.ModelSplit
import Symbolic.Proofs.Swarm.SharedTactics

/-!
# Whisper `SendWire` Ghost Transport, Frame, and `Clean` Step Lemmas

Proves `StateRel` transport across `sendGhost`, snapshot uniqueness under `RoleSnapshots`,
cross-party `PureCRecRel` framing (`snd_frame_other`), and `Clean` step lemmas
(`clean_sendGhost`, `clean_sendPendingGhost`, `snd_clean_snoc`).
-/

public section

set_option autoImplicit false
cref_hide_foreign_instances

namespace Symbolic.Swarm.CREF.CliPure

section

cref_open
open CryptoProofLib.Refinement (ExternInterpretation)
open DY.Libsignal.TripleRatchet (parseTrSignalMsg)
open Symbolic.Swarm.CREF.TR.FreshSigma (StampsLt VisStampsLt TraceEntriesLt
  stampsLt_kemEncap_pack stampsLt_parseTrSignalMsg traceEntriesLt_of_reachable)

section Frame

variable {interpretation : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
  {g g₁ : Ghost} {ms : List Move} {n : Nat}

private theorem cbadG2_recvCollision_transfer (hga : CBadGammaAgree interpretation S g g₁ n)
    (hst : CBadStamps interpretation r S g ms n) {t : DY.Bytes}
    (ht : StampsLt interpretation S g n t) (h : RecvCollision interpretation r S g₁ ms t) :
    RecvCollision interpretation r S g ms t := by
  unfold RecvCollision at h ⊢
  cases hp : parseTrSignalMsg t with
  | none =>
    rw [hp] at h
    exact (cbadG2_memoCollisionOn_iff hga hst.pre (fun _ hu => List.mem_singleton.mp hu ▸ ht)).mp h
  | some msg =>
    rw [hp] at h; dsimp only at h ⊢
    refine (or_congr ?_ (cbadG2_ownSaltMacCollision_iff hga hst ht hp)).mp h
    rw [cbadG2_whisperTrials_eq hga hst ht hp]
    exact cbadG2_memoCollisionOn_iff hga hst.pre (hst.recvTerms t msg ht hp)

private theorem cbadG2_recvRep_transfer (hga : CBadGammaAgree interpretation S g g₁ n)
    (hst : CBadStamps interpretation r S g ms n) {b : HwBytes} {t : DY.Bytes}
    (ht : t ∈ recvRepresentations interpretation r S g ms b) :
    t ∈ recvRepresentations interpretation r S g₁ ms b := by
  obtain ⟨hk, hb, hp, hf⟩ := ht
  have hts := hst.knows hk
  refine ⟨hk, (cbadG2_gamma_eq hga hts).trans hb, hp, fun msg hmsg => ?_⟩
  obtain ⟨hw, hm, hrk, hct, hpq⟩ := stampsLt_parseTrSignalMsg hts hmsg
  obtain ⟨h1, h2, h3, h4⟩ := hf msg hmsg
  refine ⟨(cbadG2_gamma_eq hga hw).trans h1, (cbadG2_gamma_eq hga hm).trans h2, h3, fun m hm' => ?_⟩
  obtain ⟨e1, e2, e3, e4, e5⟩ := h4 m hm'
  exact ⟨(cbadG2_gamma_eq hga hct).trans e1, (cbadG2_gamma_eq hga hrk).trans e2,
    (cbadG2_gamma_eq hga hpq).trans e3, e4, e5⟩

theorem cbadG2_bundleMatches_transfer {b : HwBytes} {terms : List DY.Bytes}
    (hγ : ∀ t ∈ terms, gamma interpretation S g₁ t = gamma interpretation S g t) :
    PreKeyBundleLayoutMatches interpretation S g₁ b terms ↔
      PreKeyBundleLayoutMatches interpretation S g b terms := by
  match terms with
  | [spk, spkSig, pqpk, pqpkSig] =>
    simp only [PreKeyBundleLayoutMatches, BundleSignedKeysMatch, hγ spk (by simp),
      hγ spkSig (by simp), hγ pqpk (by simp), hγ pqpkSig (by simp)]
  | [spk, spkSig, pqpk, pqpkSig, opk] =>
    simp only [PreKeyBundleLayoutMatches, BundleSignedKeysMatch, hγ spk (by simp),
      hγ spkSig (by simp), hγ pqpk (by simp), hγ pqpkSig (by simp), hγ opk (by simp)]
  | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ => rfl

theorem cbadG2_sendMatches_transfer {initIds : Option BundlePreKeyIds}
    {b : HwBytes} {terms : List DY.Bytes}
    (hγ : ∀ t ∈ terms, gamma interpretation S g₁ t = gamma interpretation S g t) :
    SendMatches interpretation r S g₁ initIds b terms ↔
      SendMatches interpretation r S g initIds b terms := by
  match terms with
  | [ek, ct, msg] =>
    simp only [SendMatches, hγ ek (by simp), hγ ct (by simp), hγ msg (by simp)]
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => rfl

theorem cbadG2_preKeyRecvMatches_transfer {b : HwBytes} {terms : List DY.Bytes}
    (hγ : ∀ t ∈ terms, gamma interpretation S g₁ t = gamma interpretation S g t) :
    PreKeyRecvMatches interpretation r S g₁ b terms ↔
      PreKeyRecvMatches interpretation r S g b terms := by
  match terms with
  | [ek, ct, msg] =>
    simp only [PreKeyRecvMatches, hγ ek (by simp), hγ ct (by simp), hγ msg (by simp)]
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => rfl

theorem cbadG2_preKeyRecvOpkMatches_transfer {b : HwBytes} {terms : List DY.Bytes}
    (hγ : ∀ t ∈ terms, gamma interpretation S g₁ t = gamma interpretation S g t) :
    PreKeyRecvOpkMatches interpretation r S g₁ b terms ↔
      PreKeyRecvOpkMatches interpretation r S g b terms := by
  match terms with
  | [ek, ct, msg] =>
    exact and_congr_left fun _ => cbadG2_preKeyRecvMatches_transfer (b := b) hγ
  | [ek, ct, msg, _opk] =>
    exact and_congr_left fun _ => cbadG2_preKeyRecvMatches_transfer (b := b) (terms := [ek, ct, msg])
      (fun t ht => hγ t (by simp at ht; rcases ht with rfl | rfl | rfl <;> simp))
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ :: _ => rfl

private theorem cbadG2_eventMatchesEntry_transfer (hga : CBadGammaAgree interpretation S g g₁ n)
    {e : MachineEvent} {v : VisEntry} (hv : VisStampsLt interpretation S g n v) :
    EventMatchesEntry interpretation r S g₁ e v ↔ EventMatchesEntry interpretation r S g e v := by
  have hγ : ∀ t ∈ v.terms, gamma interpretation S g₁ t = gamma interpretation S g t :=
    fun t ht => cbadG2_gamma_eq hga (hv.1 t ht)
  have hmap : v.terms.map (gamma interpretation S g₁) = v.terms.map (gamma interpretation S g) :=
    List.map_congr_left hγ
  unfold EventMatchesEntry; apply and_congr_right; intro _; dsimp only
  cases hl : v.layout with
  | single => rw [hmap]
  | whisper | leakRecord =>
    exact exists_congr fun t => and_congr_right fun ht => by rw [hγ t (by simp [ht])]
  | bundle => exact cbadG2_bundleMatches_transfer hγ
  | preKeySend => exact exists_congr fun _ => cbadG2_sendMatches_transfer hγ
  | preKeyRecv => exact cbadG2_preKeyRecvOpkMatches_transfer hγ
  | preKeyInner eks =>
    have hkeys := hl ▸ hv.2
    refine exists_congr fun t => exists_congr fun p => and_congr_right fun ht =>
      and_congr_right fun _ => ?_
    rw [hγ t (by simp [ht])]
    exact and_congr_left fun _ => exists_congr fun ek => and_congr_right fun hek =>
      by rw [cbadG2_gamma_eq hga (hkeys ek hek)]
  | fresh _ | unconstrained => rfl
  | kyberCoin _ =>
    exact and_congr_right fun _ => exists_congr fun t => and_congr_right fun ht =>
      by rw [hγ t (by simp [ht])]
  | leakPq pq => cases pq <;> simp [hmap]

theorem cbadG2_explains_transfer {who : List Participant} {ok : Nat → Bool}
    {τ : List MachineEvent} (hfr : CBadSigmaFrame g g₁ n)
    (hn : (runTraceMoves r ms).length ≤ n)
    (hf : ExplainsMoves interpretation r S who ok g ms τ) :
    ExplainsMoves interpretation r S who ok g₁ ms τ := by
  have hmp := hf.1; have hrun := hmp.2.1
  have htr := traceEntriesLt_of_reachable interpretation S g n hrun.2.2.1.1 hn
  have hga := cbadG2_gammaAgree_of_sigmaFrame interpretation S hfr
  have hst := cbadG2_stamps_of_matched hmp hn
  have hNe : r.alice ≠ r.bob := fun hEq => by
    have hlen : (setupRandoms r).length = if r.withOpk then 7 else 6 := hrun.1
    have h1 : (setupRandoms r).length = 1 := by
      unfold setupRandoms; rw [Symbolic.Swarm.CREF.CliPure.setupTrace_eq_self r hEq]
      simp [newRandoms, newIndices, setupTr1, List.range', DY.Trace.at?, DY.Trace.append_eq_1,
        DY.Trace.length_eq_1, DY.Trace.length_eq_2, DY.Trace.at_eq_2, RndE, EvE, NetE, StE]; rfl
    rw [h1] at hlen; cases hOpk : r.withOpk <;> rw [hOpk] at hlen <;> exact absurd hlen (by decide)
  have hsetup_le := Nat.le_trans (DY.Trace.length_le _ _ (Refinement.setupTrace_le_runTrace r ms)) hn
  refine ⟨⟨⟨fun p hp => ?_, fun t ht => ?_, hmp.1.2.2⟩, hrun, hmp.2.2.1, ?_, ?_, ?_⟩, hf.2⟩
  · rw [hfr.1 p.1 (Nat.lt_of_lt_of_le (cbadG2_fst_lt_of_mem_setupRandomsAt hNe hp) hsetup_le) p.2]
    exact hmp.1.1 p hp
  · rcases by simpa using ht with rfl | rfl | rfl
    · unfold ProtocolSetup.spkSigTerm
      rw [cbadG2_gamma_eq hga (cbadG2_stampsLt_setupPublic hn htr 5)]
      exact hmp.1.2.1 r.spkSigTerm (by simp)
    · unfold ProtocolSetup.pqpkPubTerm
      rw [cbadG2_gamma_eq hga (cbadG2_stampsLt_setupPublic hn htr 6)]
      exact hmp.1.2.1 r.pqpkPubTerm (by simp)
    · unfold ProtocolSetup.pqpkSigTerm
      rw [cbadG2_gamma_eq hga (cbadG2_stampsLt_setupPublic hn htr 7)]
      exact hmp.1.2.1 r.pqpkSigTerm (by simp)
  · intro i m promote b p hm hpp hcs hpw
    rw [hmp.2.2.2.1 i m promote b p hm hpp hcs hpw]
    exact exists_congr fun ek => and_congr_right fun hek =>
      by rw [cbadG2_gamma_eq hga (cbadG2_stampsLt_bobDoneBaseKeys_take hmp hn i hek)]
  · refine readFaithful_iff.mpr fun ev hev hk => ReadOKWith.mono
      (fun _ _ ht => cbadG2_recvRep_transfer hga hst ht)
      (fun _ _ hx => by
        obtain ⟨hek, hct, hmsg, hm, p, hp, msg, hpm, e1, e2, e8, e3, e4, e7, e5, e6⟩ := hx
        obtain ⟨hw, hmac, hrk, hct', hpq⟩ := stampsLt_parseTrSignalMsg (hst.knows hmsg) hpm
        refine ⟨hek, hct, hmsg, (cbadG2_preKeyRecvMatches_transfer fun t ht => ?_).mpr hm, p, hp,
          msg, hpm, (cbadG2_gamma_eq hga hw).trans e1, (cbadG2_gamma_eq hga hmac).trans e2, e8,
          (cbadG2_gamma_eq hga hct').trans e3, (cbadG2_gamma_eq hga hrk).trans e4,
          (cbadG2_gamma_eq hga hpq).trans e7, e5, e6⟩
        rcases by simpa using ht with rfl | rfl | rfl <;>
          exact cbadG2_gamma_eq hga (hst.knows (by assumption)))
      (readFaithful_iff.mp hmp.2.2.2.2.1 ev hev hk)
  · have hfor := List.forall₂_iff_zip.mp hmp.2.2.2.2.2
    exact List.forall₂_iff_zip.mpr ⟨hfor.1, fun {e v} hx =>
      (cbadG2_eventMatchesEntry_transfer hga
        (cbadG2_runVis_visStampsLt hrun hn (List.of_mem_zip hx).2)).mpr (hfor.2 hx)⟩

theorem cbadG2_readCollision_transfer_back {τ : List MachineEvent}
    (hga : CBadGammaAgree interpretation S g g₁ n)
    (hst : ∀ i, CBadStamps interpretation r S g (ms.take i) n)
    (h : ReadCollision interpretation r S g₁ ms τ) :
    ReadCollision interpretation r S g ms τ := by
  obtain ⟨i, τ₁, e, τ₂, m, hτ, hm, hF, hacc, hRd⟩ := h
  have hst' := hst i; have hFz := List.forall₂_iff_zip.mp hF
  refine ⟨i, τ₁, e, τ₂, m, hτ, hm,
    List.forall₂_iff_zip.mpr ⟨hFz.1, fun {e' v} hx =>
      (cbadG2_eventMatchesEntry_transfer hga (hst'.vis v (List.of_mem_zip hx).2)).mp (hFz.2 hx)⟩,
    hacc, ?_⟩
  cases m <;> simp only [MoveReadsCollidingMsg] at hRd ⊢
  case decrypt | decryptSkipped =>
    obtain ⟨b, t, hb, ht, hc⟩ := hRd
    exact ⟨b, t, hb, ht,
      cbadG2_recvCollision_transfer hga hst' (cbadG2_stampsLt_getMessageSentAt hst' ht) hc⟩
  case bobStart =>
    obtain ⟨hsh, b, p, ek, ct, msg, he, hp, hek, hct, hmsg, eTerm, ct_b, ss_b,
      hct_eq, he_len, hct_p, henc, hdec⟩ := hRd
    have hct_st := cbadG2_stampsLt_getMessageSentAt hst' hct
    dsimp only at hct_eq
    rw [hct_eq, Symbolic.Swarm.CREF.Stage1Kyber.kemEncap_fst_eq_pack] at hct_st
    have hγe := cbadG2_gamma_eq hga
      ((stampsLt_kemEncap_pack interpretation S g n ⟨r.pqpkPubTerm, eTerm⟩).mp hct_st).2
    rw [hγe] at he_len henc
    exact ⟨hsh, b, p, ek, ct, msg, he, hp, hek, hct, hmsg, eTerm, ct_b, ss_b,
      hct_eq, he_len, hct_p, henc, hdec⟩

theorem cbadG2_getMessageSentAt_of_at? {tr : ExecTrace} {i : Nat} {b : DY.Bytes}
    (h : (tr.at? i : Option DY.Network.ExecEntryT) = some ⟨b⟩) : tr.getMessageSentAt i = some b := by
  simp only [DY.Trace.getMessageSentAt_eq_1, h]

theorem cbadG2_not_kyberMismatchOn_transfer {who : List Participant} {τ : List MachineEvent}
    {p : PreKeyFields} {x : PreKeyRep} (hfr : CBadSigmaFrame g g₁ (runTraceMoves r ms).length)
    (hmp : MatchedPrefix interpretation r S who g ms τ)
    (hct_ak : x.ct.AttackerKnows (runTraceMoves r ms))
    (hnkm : ¬ KyberMismatchOn interpretation r S g p x) :
    ¬ KyberMismatchOn interpretation r S g₁ p x := by
  rintro ⟨eTerm, ct_b, ss_b, hct_eq, he_len, hct_p, henc, hdec⟩
  have hct_st := (cbadG2_stamps_of_matched hmp (Nat.le_refl _)).knows hct_ak
  rw [hct_eq, Symbolic.Swarm.CREF.Stage1Kyber.kemEncap_fst_eq_pack] at hct_st
  have hγe := cbadG2_gamma_eq (cbadG2_gammaAgree_of_sigmaFrame interpretation S hfr)
    ((stampsLt_kemEncap_pack interpretation S g _ ⟨r.pqpkPubTerm, eTerm⟩).mp hct_st).2
  rw [hγe] at he_len henc
  exact hnkm ⟨eTerm, ct_b, ss_b, hct_eq, he_len, hct_p, henc, hdec⟩

/-- Transfers `CleanBy` from `g` to `g₁` across a `CBadSigmaFrame` at `(runTraceMoves r ms).length`. -/
theorem cbadG2_cleanBy_transfer {who : List Participant} {ok : Nat → Bool}
    {τ : List MachineEvent} (hfr : CBadSigmaFrame g g₁ (runTraceMoves r ms).length)
    (hc : CleanBy interpretation r S who ok g ms τ) :
    CleanBy interpretation r S who ok g₁ ms τ :=
  ⟨cbadG2_explains_transfer hfr (Nat.le_refl _) hc.explains, fun hd =>
    hc.not_readCollision (cbadG2_readCollision_transfer_back
      (cbadG2_gammaAgree_of_sigmaFrame interpretation S hfr)
      (cbadG2_stamps_of_matched_take hc.matched (Nat.le_refl _)) hd)⟩

/-- Transfers `recvRepresentations` membership from `g` to `g₁` across a `CBadSigmaFrame` at
`(runTraceMoves r ms).length`. -/
theorem cbadG2_recvRep_of_sigmaFrame {who : List Participant} {τ : List MachineEvent}
    (hfr : CBadSigmaFrame g g₁ (runTraceMoves r ms).length)
    (hmp : MatchedPrefix interpretation r S who g ms τ) {b : HwBytes} {t : DY.Bytes}
    (ht : t ∈ recvRepresentations interpretation r S g ms b) :
    t ∈ recvRepresentations interpretation r S g₁ ms b :=
  cbadG2_recvRep_transfer (cbadG2_gammaAgree_of_sigmaFrame interpretation S hfr)
    (cbadG2_stamps_of_matched hmp (Nat.le_refl _)) ht

/-- Transfers `¬ RecvCollision` for an attacker-known term `t` from `g` to `g₁` across a
`CBadSigmaFrame` at `(runTraceMoves r ms).length`. -/
theorem cbadG2_notRecvCollision_of_sigmaFrame {who : List Participant} {τ : List MachineEvent}
    (hfr : CBadSigmaFrame g g₁ (runTraceMoves r ms).length)
    (hmp : MatchedPrefix interpretation r S who g ms τ)
    {t : DY.Bytes} (hk : t.AttackerKnows (runTraceMoves r ms))
    (hnc : ¬ RecvCollision interpretation r S g ms t) :
    ¬ RecvCollision interpretation r S g₁ ms t := fun hc =>
  have hst := cbadG2_stamps_of_matched hmp (Nat.le_refl _)
  hnc (cbadG2_recvCollision_transfer (cbadG2_gammaAgree_of_sigmaFrame interpretation S hfr)
    hst (hst.knows hk) hc)

end Frame

end

section

cref_open
open CryptoProofLib.Refinement (ExternInterpretation)
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (MachineEvent)
open DY.Libsignal.TripleRatchet.Refinement (wireWhisperTag)
open DY.Libsignal.Composed.Refinement

theorem not_recvCollision_append_map_attackerSend
    {interpretation : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    {g₁ : Ghost} {ms : List Move} {t : DY.Bytes} (ext : List DY.Bytes)
    (hext : ∀ u ∈ ext, u.AttackerKnows (runTraceMoves r ms))
    (hnc : ¬ RecvCollision interpretation r S g₁ ms t) :
    ¬ RecvCollision interpretation r S g₁ (ms ++ ext.map .attackerSend) t := by
  induction ext generalizing ms with
  | nil => simpa using hnc
  | cons u rest ih =>
    rw [show ms ++ (u :: rest).map Move.attackerSend =
      (ms ++ [.attackerSend u]) ++ rest.map Move.attackerSend by simp [List.append_assoc]]
    have hnc₁ := not_recvCollision_append_one_attackerSend_of_known (hext u List.mem_cons_self) hnc
    refine ih (fun v hv => DY.Bytes.AttackerKnows_le v _ _
      (runTrace_le_append r ms [.attackerSend u]) (hext v (List.mem_cons_of_mem u hv))) hnc₁

theorem rcvMoveTerm_of_decryptMsgIdx_some {tr : ExecTrace} {m : Move} {msgIdx : Nat} {t : DY.Bytes}
    (hm : m.decryptMsgIdx? = some msgIdx) (hget : tr.getMessageSentAt msgIdx = some t) :
    rcvMoveTerm tr m = some t := by
  unfold rcvMoveTerm; rw [hm]; exact hget

theorem acceptsVia_of_rawWitness
    {interpretation : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    {who : List Participant} {ok : Nat → Bool} {g g₁ : Ghost}
    {ms : List Move} {acc mid : List MachineEvent}
    {p : Participant} {stateIdx : Nat} {spqrMsgIdx : UInt32}
    {pqSalt t_m : DY.Bytes} {tag : BitVec 8} {body b pt : HwBytes} {m : Move}
    (hc : CleanBy interpretation r S who ok g ms acc)
    (hfr : CBadSigmaFrame g g₁ (runTraceMoves r ms).length)
    (ht_m : t_m ∈ recvRepresentations interpretation r S g ms b)
    (hpq_kn : pqSalt.AttackerKnows (runTraceMoves r ms))
    (hwho : who[(callStarts acc).length]? = some p) (hok : ok (callStarts acc).length = true)
    (hm : m = Move.decrypt p stateIdx ((runTraceMoves r ms).length + 1) (runTraceMoves r ms).length
            spqrMsgIdx (decide (tag ≠ wireWhisperTag)) ∨
          ∃ skIdx, m = Move.decryptSkipped p stateIdx ((runTraceMoves r ms).length + 1) skIdx
            (runTraceMoves r ms).length spqrMsgIdx (decide (tag ≠ wireWhisperTag)))
    (hmid : mid = [] ∨ ∃ d, mid = [.rng d])
    (hrb : (tag = wireWhisperTag ∧ b = body ∧
        parsePreKeyWire (wireWhisperTag :: body) = none) ∨
      (tag ≠ wireWhisperTag ∧ ∃ pf, parsePreKeyWire (tag :: body) = some pf ∧ b = pf.message ∧
        (∃ ek ∈ bobDoneBaseKeys (runTraceMoves r ms),
          ecKey (gamma interpretation S g₁ ek) = pf.baseKey.take 33)))
    (hraw : RawDecryptMatched interpretation r S g₁
      (ms ++ ([.attackerSend pqSalt, .attackerSend t_m] ++ [m]))
      (acc ++ .recv (tag :: body) :: (mid ++ [.accept pt]))) :
    ModelAcceptsTermAfterCoinSplit interpretation r S who ok g ms acc (.recv (tag :: body))
      (mid ++ [.accept pt]) t_m := by
  have hc₁ := cbadG2_cleanBy_transfer hfr hc
  have ht₁ := cbadG2_recvRep_of_sigmaFrame hfr hc.matched ht_m
  have hExpl := explains_append_decrypt_step hc₁.explains ht₁ hwho hok hm hmid hrb hraw
  have hmap : [pqSalt, t_m].map Move.attackerSend = [.attackerSend pqSalt, .attackerSend t_m] := rfl
  refine ⟨[pqSalt, t_m], m, (runTraceMoves r ms).length + 1, mid.length, pt, g₁, ?_,
    by rcases hm with rfl | ⟨_, rfl⟩ <;> rfl, hfr.2, fun i hi => funext (hfr.1 i hi), ?_,
    by simp, by rcases hmid with rfl | ⟨_, rfl⟩ <;> rfl, ?_⟩
  · intro x hx
    rcases by simpa using hx with rfl | rfl
    · exact hpq_kn
    · exact ht_m.1
  · rw [hmap, runTrace_append_two_attackerSend]
    have hlen : (runTraceMoves r ms).length + 1 =
        ((runTraceMoves r ms).append (⟨pqSalt⟩ : DY.Network.ExecEntryT)).length := by
      simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2]
    rw [hlen, DY.Trace.getMessageSentAt_eq_1, DY.Trace.at?_append]
  · rw [show (mid ++ [MachineEvent.accept pt]).take (mid.length + 1) =
      mid ++ [MachineEvent.accept pt] by simp, hmap, List.append_assoc]
    exact hExpl

/-- Combines `acceptsVia_of_rawWitness` with `¬ AcceptCollisionBy` to construct `CBadBridgeHyp`. -/
theorem cBadG2_of_rawWitness
    {interpretation : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    {who : List Participant} {ok : Nat → Bool} {g g₁ : Ghost}
    {ms : List Move} {acc mid : List MachineEvent}
    {p : Participant} {stateIdx : Nat} {spqrMsgIdx : UInt32}
    {pqSalt t_m : DY.Bytes} {tag : BitVec 8} {body b pt : HwBytes} {m : Move}
    (hc : CleanBy interpretation r S who ok g ms acc)
    (hnoAC : ¬ AcceptCollisionBy interpretation r S who ok g ms acc
      (.recv (tag :: body)) (mid ++ [.accept pt]) b)
    (hfr : CBadSigmaFrame g g₁ (runTraceMoves r ms).length)
    (ht_m : t_m ∈ recvRepresentations interpretation r S g ms b)
    (hpq_kn : pqSalt.AttackerKnows (runTraceMoves r ms))
    (hwho : who[(callStarts acc).length]? = some p) (hok : ok (callStarts acc).length = true)
    (hm : m = Move.decrypt p stateIdx ((runTraceMoves r ms).length + 1) (runTraceMoves r ms).length
            spqrMsgIdx (decide (tag ≠ wireWhisperTag)) ∨
          ∃ skIdx, m = Move.decryptSkipped p stateIdx ((runTraceMoves r ms).length + 1) skIdx
            (runTraceMoves r ms).length spqrMsgIdx (decide (tag ≠ wireWhisperTag)))
    (hmid : mid = [] ∨ ∃ d, mid = [.rng d])
    (hrb : (tag = wireWhisperTag ∧ b = body ∧
        parsePreKeyWire (wireWhisperTag :: body) = none) ∨
      (tag ≠ wireWhisperTag ∧ ∃ pf, parsePreKeyWire (tag :: body) = some pf ∧ b = pf.message ∧
        (∃ ek ∈ bobDoneBaseKeys (runTraceMoves r ms),
          ecKey (gamma interpretation S g₁ ek) = pf.baseKey.take 33)))
    (hraw : RawDecryptMatched interpretation r S g₁
      (ms ++ ([.attackerSend pqSalt, .attackerSend t_m] ++ [m]))
      (acc ++ .recv (tag :: body) :: (mid ++ [.accept pt]))) :
    ∃ g₁', CBadSigmaFrame g g₁' (runTraceMoves r ms).length ∧
      CleanBy interpretation r S who ok g₁' ms acc ∧
      CBadBridgeHyp interpretation r S who ok g₁' ms acc (tag :: body) b (mid ++ [.accept pt]) := by
  have hacc_m := acceptsVia_of_rawWitness hc hfr ht_m hpq_kn hwho hok hm hmid hrb hraw
  have hpick : ∃ t_star ∈ recvRepresentations interpretation r S g ms b,
      ModelAcceptsTermAfterCoinSplit interpretation r S who ok g ms acc
        (.recv (tag :: body)) (mid ++ [.accept pt]) t_star ∧
      ¬ RecvCollision interpretation r S g ms t_star :=
    Classical.byContradiction fun hno => hnoAC ⟨⟨t_m, ht_m, hacc_m⟩, fun t' ht' hacc' =>
      Classical.byContradiction fun hnc => hno ⟨t', ht', hacc', hnc⟩⟩
  obtain ⟨t_star, ht_star,
    ⟨ext, m', msgIdx, k, _, g₁', hext_kn, hm_idx, haddr, hσ, hget, hk, _, hExpl⟩, hnc_star⟩ := hpick
  have hfr' : CBadSigmaFrame g g₁' (runTraceMoves r ms).length :=
    ⟨fun ts hts len => congrFun (hσ ts hts) len, haddr⟩
  have ht_star₁ := cbadG2_recvRep_of_sigmaFrame hfr' hc.matched ht_star
  have htake : (mid ++ [MachineEvent.accept pt]).take (k + 1) = mid ++ [MachineEvent.accept pt] := by
    rcases hmid with rfl | ⟨_, rfl⟩
    · cases k with | zero => rfl | succ _ => simp at hk
    · rcases k with _ | _ | _ <;> simp at hk ⊢
  rw [htake, List.append_assoc] at hExpl
  have hsnd : ∀ (l : List DY.Bytes) (tr : ExecTrace), (runMoves (l.map .attackerSend) tr).2 = [] := by
    intro l; induction l with
    | nil => intro _; rfl
    | cons _ _ ih => intro tr; simp [runMoves, vis_attackerSend_nil, ih]
  refine ⟨g₁', hfr', cbadG2_cleanBy_transfer hfr' hc, ext.map .attackerSend, [], m', t_star, hExpl,
    hsnd ext _, (fun _ hm' => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hm'; rfl),
    (fun _ hm' => nomatch hm'), rcvMoveTerm_of_decryptMsgIdx_some hm_idx hget,
    hrb.elim (fun h => Or.inl ⟨h.1, h.2.1⟩) (fun ⟨_, pf, h2, h3, _⟩ => Or.inr ⟨pf, h2, h3⟩),
    ⟨DY.Bytes.AttackerKnows_le t_star _ _ (runTrace_le_append r ms _) ht_star₁.1, ht_star₁.2⟩,
    not_recvCollision_append_map_attackerSend ext hext_kn
      (cbadG2_notRecvCollision_of_sigmaFrame hfr' hc.matched ht_star.1 hnc_star)⟩

end

end Symbolic.Swarm.CREF.CliPure

namespace Symbolic.Swarm.CREF.CliPure.SndPure

open Symbolic.Swarm.CREF Symbolic.Swarm.CREF.CliPure
open Symbolic.Swarm.CREF.CliPure.IniSndPure Symbolic.Swarm.CREF.SendWire
open Symbolic.Swarm.COMPOSED.CompTrace (at?_le_some TRStEntry)
cref_open
open CryptoProofLib.Refinement (ExternInterpretation)
open DY.Libsignal.HwEvents (MachineEvent)
open Symbolic.Swarm.COMPOSED

private theorem gamma'_setSendAddr_updateFreshAt₂_of_stampsLt
    {interpretation : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {ts : Nat} {pt coins addr : HwBytes} {b : DY.Bytes}
    (h : TR.FreshSigma.StampsLt interpretation S g ts b) :
    let g₁ : Ghost := { g with σ := TR.FreshSigma.updateFreshAt g.σ ts 32 pt }
    let g₂ : Ghost := { g₁ with σ := TR.FreshSigma.updateFreshAt g₁.σ (ts + 1) coins.length coins }
    gamma' interpretation S (setSendAddr g₂ ts addr) b = gamma' interpretation S g b := by
  intro g₁ g₂
  have h1 := TR.FreshSigma.stampsLt_updateFreshAt_iff (n := 32) (m := pt) h
  have h1' := TR.FreshSigma.stampsLt_mono (Nat.le_succ ts) h1
  have hg2 := TR.FreshSigma.gamma'_updateFreshAt_of_stampsLt interpretation S g₁
    (ts + 1) coins.length coins b h1'
  rw [gamma'_setSendAddr_of_stampsLt interpretation S g₂ ts addr b (by unfold TR.FreshSigma.StampsLt; rwa [hg2]),
      hg2, TR.FreshSigma.gamma'_updateFreshAt_of_stampsLt interpretation S g ts 32 pt b h]

private theorem gamma_sendGhost_of_stampsLt {interpretation : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ts : Nat} {pt coins : HwBytes} {b : DY.Bytes}
    (h : TR.FreshSigma.StampsLt interpretation S g ts b) :
    gamma interpretation S (sendGhost g ts pt coins) b = gamma interpretation S g b :=
  congrArg ConcretizedTerm.bytes (gamma'_setSendAddr_updateFreshAt₂_of_stampsLt (addr := []) h)

theorem gamma_sendPendingGhost_of_stampsLt {interpretation : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ts : Nat} {pt coins : HwBytes} {b : DY.Bytes}
    (h : TR.FreshSigma.StampsLt interpretation S g ts b) :
    gamma interpretation S (sendPendingGhost g ts pt coins) b = gamma interpretation S g b :=
  congrArg ConcretizedTerm.bytes
    (gamma'_setSendAddr_updateFreshAt₂_of_stampsLt (addr := pqHarnessAddrBytes) h)

theorem gamma_sendGhost_coins_all (interpretation : ExternInterpretation)
    (S : OpaqueSymbolSemantics) (g : Ghost) (ts : Nat) (pt coins : HwBytes) :
    gamma interpretation S (sendGhost g ts pt coins) (randTerm (ts + 1) coins.length) = coins :=
  TR.SendRetCoinsCliPure.gamma_sendGhost_coins_all interpretation S g ts pt coins

private theorem sessionOf_sendGhost_eq {interpretation : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ts : Nat} {pt coins : HwBytes}
    {st₁ st₂ : TripleRatchet.TRState}
    (hs_my : TR.FreshSigma.StampsLt interpretation S g ts st₂.myIk)
    (hs_peer : TR.FreshSigma.StampsLt interpretation S g ts st₂.peerIk)
    (hs_rk : TR.FreshSigma.StampsLt interpretation S g ts st₂.rk)
    (hs_dhs : TR.FreshSigma.StampsLt interpretation S g ts st₂.dhs)
    (hs_recv : ∀ c ∈ st₂.recv, TR.FreshSigma.StampsLt interpretation S g ts c.ratchetKey ∧
      TR.FreshSigma.StampsLt interpretation S g ts c.chainKey)
    (hdhs : st₁.dhs = st₂.dhs) (hmy : st₁.myIk = st₂.myIk) (hpeer : st₁.peerIk = st₂.peerIk)
    (hrk : st₁.rk = st₂.rk) (hpn : st₁.pn = st₂.pn) (hns : st₁.ns = st₂.ns)
    (hrecv : st₁.recv = st₂.recv)
    (hcks : gamma interpretation S (sendGhost g ts pt coins) st₁.cks = gamma interpretation S g st₂.cks)
    (hspqr : gamma interpretation S (sendGhost g ts pt coins) st₁.spqr =
      gamma interpretation S g st₂.spqr) :
    TR.sessionOf interpretation (gamma interpretation S (sendGhost g ts pt coins)) st₁ =
      TR.sessionOf interpretation (gamma interpretation S g) st₂ := by
  unfold TR.sessionOf; dsimp only
  rw [hdhs, hmy, hpeer, hrk, hpn, hns, hrecv, hcks, hspqr,
      gamma_sendGhost_of_stampsLt hs_dhs, gamma_sendGhost_of_stampsLt hs_my,
      gamma_sendGhost_of_stampsLt hs_peer, gamma_sendGhost_of_stampsLt hs_rk]
  congr 1; apply List.map_congr_left; intro c hc
  rw [gamma_sendGhost_of_stampsLt (hs_recv c hc).1, gamma_sendGhost_of_stampsLt (hs_recv c hc).2]

theorem snd_stateRel_keyShape_sendGhost {interpretation : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ts : Nat} {st : TripleRatchet.TRState}
    {pt coins : HwBytes} {rec : RecordRec}
    (hst_lt : TR.FreshSigma.StateStampsLt interpretation S g ts st)
    (hrel : TR.StateRel interpretation S g st rec) (hks : TR.TRKeyShape interpretation S g st) :
    TR.StateRel interpretation S (sendGhost g ts pt coins) st rec ∧
      TR.TRKeyShape interpretation S (sendGhost g ts pt coins) st :=
  ⟨⟨hrel.1, hrel.2.trans (sessionOf_sendGhost_eq hst_lt.1 hst_lt.2.1 hst_lt.2.2.1 hst_lt.2.2.2.1
      hst_lt.2.2.2.2.2.2 rfl rfl rfl rfl rfl rfl rfl
      (gamma_sendGhost_of_stampsLt hst_lt.2.2.2.2.1)
      (gamma_sendGhost_of_stampsLt hst_lt.2.2.2.2.2.1)).symm⟩,
   ⟨by rw [gamma_sendGhost_of_stampsLt hst_lt.2.2.2.1]; exact hks.dhs_len,
    by rw [gamma_sendGhost_of_stampsLt hst_lt.2.2.2.2.1]; exact hks.cks_len,
    by rw [gamma_sendGhost_of_stampsLt hst_lt.1]; exact hks.myIk_ser,
    by rw [gamma_sendGhost_of_stampsLt hst_lt.2.1]; exact hks.peerIk_ser⟩⟩

theorem snd_stateRel_encSt_of_sendGhost {interpretation : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ts cLen : Nat} {st : TripleRatchet.TRState}
    {pt coins : HwBytes} {rec' : RecordRec}
    (hst_lt : TR.FreshSigma.StateStampsLt interpretation S g ts st)
    (hcoins : gamma interpretation S g (randTerm (ts + 1) cLen) = coins)
    (hrel' : TR.StateRel interpretation S (sendGhost g ts pt coins) (encSt st coins.length ts) rec') :
    TR.StateRel interpretation S g (encSt st cLen ts) rec' :=
  ⟨hrel'.1, hrel'.2.trans (sessionOf_sendGhost_eq
    (st₁ := encSt st coins.length ts) (st₂ := encSt st cLen ts)
    hst_lt.1 hst_lt.2.1 hst_lt.2.2.1 hst_lt.2.2.2.1 hst_lt.2.2.2.2.2.2
    rfl rfl rfl rfl rfl rfl rfl
    (gamma_sendGhost_of_stampsLt (TR.FreshSigma.stampsLt_kdfCk hst_lt.2.2.2.2.1).1)
    (by unfold encSt DY.Spqr.spqrSend; dsimp only
        rw [TR.SendRetCoinsCliPure.gamma_spqrSendState, TR.SendRetCoinsCliPure.gamma_spqrSendState,
            gamma_sendGhost_of_stampsLt hst_lt.2.2.2.2.2.1, gamma_sendGhost_coins_all, hcoins]))⟩

theorem lt_of_at?_some {E : Type} [ExecTraceTypes.Has E] {tr : ExecTrace} {i : Nat} {e : E}
    (h : (tr.at? i : Option E) = some e) : i < tr.length := by
  have hlt := DY.Trace.at?_eq_some_implies_length_le (EntryT := E) tr i; rw [h] at hlt; exact hlt

private theorem isCurrentSnapshot_lt_false {tr : ExecTrace} {p : Participant}
    {st₁ st₂ : TripleRatchet.TRState} {i₁ i₂ : Nat} (hlt : i₁ < i₂)
    (ht₁ : (tr.at? i₁ : Option TRStEntry) = some ⟨⟨p, st₁⟩⟩)
    (ht₂ : (tr.at? i₂ : Option TRStEntry) = some ⟨⟨p, st₂⟩⟩)
    (hcur₁ : TripleRatchet.isCurrentSnapshot tr i₁ = true) (hinit : st₁.initiator = st₂.initiator) :
    False := by
  have hi₂_lt := lt_of_at?_some ht₂
  sym_zeta_simp [DY.Libsignal.TripleRatchet.isCurrentSnapshot_eq_at?] at hcur₁
  rw [ht₁] at hcur₁; dsimp only at hcur₁
  have hall := List.all_eq_true.mp hcur₁ i₂ (by rw [List.mem_range'_1]; omega)
  rw [ht₂] at hall; simp [hinit] at hall

theorem isCurrentSnapshot_unique_of_role {r : ProtocolSetup} {tr : ExecTrace} {p : Participant}
    {st₁ st₂ : TripleRatchet.TRState} {i₁ i₂ : Nat} (hrole : RoleSnapshots r tr)
    (hst₁ : ((PersistentLocalState.getLocalState p i₁ :
      Traceful TripleRatchet.TRState).run tr).1 = some st₁)
    (hst₂ : ((PersistentLocalState.getLocalState p i₂ :
      Traceful TripleRatchet.TRState).run tr).1 = some st₂)
    (hcur₁ : TripleRatchet.isCurrentSnapshot tr i₁ = true)
    (hcur₂ : TripleRatchet.isCurrentSnapshot tr i₂ = true) : i₁ = i₂ ∧ st₁ = st₂ := by
  have ht₁ := TR.FreshSigma.at?_eq_some_of_getLocalState_some hst₁
  have ht₂ := TR.FreshSigma.at?_eq_some_of_getLocalState_some hst₂
  have hinit := (hrole p st₁ i₁ ht₁).trans (hrole p st₂ i₂ ht₂).symm
  have hi : i₁ = i₂ := by
    rcases Nat.lt_trichotomy i₁ i₂ with hlt | heq | hgt
    · exact False.elim (isCurrentSnapshot_lt_false hlt ht₁ ht₂ hcur₁ hinit)
    · exact heq
    · exact False.elim (isCurrentSnapshot_lt_false hgt ht₂ ht₁ hcur₂ hinit.symm)
  subst hi; rw [hst₁, Option.some.injEq] at hst₂; exact ⟨rfl, hst₂⟩

theorem snd_isCurrentSnapshot_of_encrypt {r : ProtocolSetup} {ms₀ pre post : List Move}
    {p : Participant} {stateIdx cLen : Nat} {wrap : Option (Nat × Nat)}
    {st : TripleRatchet.TRState}
    (hreach : (runTraceMoves r
      (ms₀ ++ (pre ++ .encrypt p stateIdx cLen ((runTraceMoves r (ms₀ ++ pre)).length + 2) wrap ::
        post))).Reachable reachability)
    (hst : ((PersistentLocalState.getLocalState p stateIdx :
      Traceful TripleRatchet.TRState).run (runTraceMoves r (ms₀ ++ pre))).1 = some st)
    (hns : st.ns ≠ TripleRatchet.u32Max) :
    TripleRatchet.isCurrentSnapshot (runTraceMoves r (ms₀ ++ pre)) stateIdx = true := by
  set tr₁ := runTraceMoves r (ms₀ ++ pre)
  set mv := Move.encrypt p stateIdx cLen (tr₁.length + 2) wrap
  let tr₂ := encTr tr₁ p stateIdx cLen st
  let tr₃ := runTraceMoves r (ms₀ ++ (pre ++ mv :: post))
  have hle₁₃ : tr₁ ≤ tr₃ := by
    rw [show tr₃ = (runMoves (mv :: post) tr₁).1 by
      dsimp only [tr₃, tr₁]
      rw [show ms₀ ++ (pre ++ mv :: post) = (ms₀ ++ pre) ++ (mv :: post) by simp, runTrace_append]]
    exact runMoves_le (mv :: post) tr₁
  have hle₂₃ : tr₂ ≤ tr₃ := by
    rw [show tr₃ = (runMoves post tr₂).1 by
      dsimp only [tr₃]; rw [show ms₀ ++ (pre ++ mv :: post) = ((ms₀ ++ pre) ++ [mv]) ++ post by simp,
        runTrace_append, TR.runTrace_snoc, encrypt_wrap_next_of_some (wrap := wrap) hst hns]]
    exact runMoves_le post tr₂
  have hlt₁ := lt_of_at?_some (TR.FreshSigma.at?_eq_some_of_getLocalState_some hst)
  have hev₂ : (tr₂.at? (tr₁.length + 4) : Option CompTrace.TREntry) =
      some ⟨TripleRatchet.TREvent.MessageKey (st.sessionInfo p) .sender (TripleRatchet.kdfCk st.cks).2
        (DY.Spqr.spqrSend st.spqr (randTerm (tr₁.length + 1) cLen)).2.1 st.ns st.rIdx stateIdx⟩ := by
    dsimp only [tr₂, encTr]
    rw [TR.RecvDec.at?_append_of_lt _ _ (by simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2]; omega),
        TR.RecvDec.at?_append_of_lt _ _ (by simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2]; omega),
        at?_append_eq_some _ _ (by simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2])]
  have hlog₃ : tr₃.EventLoggedAt (TripleRatchet.TREvent.MessageKey (st.sessionInfo p) .sender
      (TripleRatchet.kdfCk st.cks).2
      (DY.Spqr.spqrSend st.spqr (randTerm (tr₁.length + 1) cLen)).2.1 st.ns st.rIdx stateIdx)
      (tr₁.length + 4) := by
    rw [DY.Trace.EventLoggedAt_eq_1]; exact at?_le_some hle₂₃ hev₂
  exact TR.isCurrentSnapshot_of_isCurrentSnapshotBefore hle₁₃ (by omega) hlt₁
    (TR.messageKeyCurrentInv_reachable hreach _ _ _ _ _ _ _ _ hlog₃ (by omega))

theorem snd_invisible_runMoves {tr : ExecTrace} {ms : List Move}
    (h : MovesFrom InvisibleNoEffect tr ms) : (runMoves ms tr).2 = [] ∧ visActorsFrom ms tr = [] := by
  induction ms generalizing tr with
  | nil => exact ⟨rfl, rfl⟩
  | cons _ _ ih =>
    obtain ⟨⟨hvis, _⟩, hms⟩ := h; obtain ⟨hrun, hact⟩ := ih hms
    exact ⟨by simp [runMoves, hvis, hrun], by simp [visActorsFrom, hvis, hact]⟩

theorem snd_deltaFaithful_of_roleFaithful {interpretation : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {who : List Participant} {g : Ghost}
    {ms₀ δ : List Move} {acc tail : List MachineEvent} {p : Participant} {pt : HwBytes}
    (hB : XplBlock interpretation r S who g ms₀ δ acc (.pt pt :: tail))
    (htail : ∀ e ∈ tail, eventKind e ≠ .recv ∧ eventKind e ≠ .pt ∧ eventKind e ≠ .leak)
    (hrf : RoleFaithful r who (ms₀ ++ δ)) (hwho : who[(callStarts acc).length]? = some p) :
    DeltaFaithful p (runTraceMoves r ms₀) δ := by
  obtain ⟨pre, m, post, rfl, hpre, ⟨_, _, hm_rel⟩, hpost⟩ :=
    xpl_oneMove hB (snd_fail_blockHead pt tail) (List.cons_ne_nil _ _) htail
  obtain ⟨hpre_vis, hpre_act⟩ := snd_invisible_runMoves hpre
  obtain ⟨_, hpost_act⟩ := snd_invisible_runMoves hpost
  obtain ⟨v, hv, hvk, _⟩ := xpl_head_entry hm_rel (List.head?_cons ..)
  have hsk : SendKind m := by
    rcases xpl_vis_kind m _ hv with h | ⟨h, _⟩ | ⟨_, h | h | h⟩
    · rw [hvk] at h; cases h
    · exact h
    all_goals rw [hvk] at h; cases h
  unfold DeltaFaithful; rw [visActorsFrom_append, hpre_act, List.nil_append]
  simp only [visActorsFrom, hpost_act, List.append_nil]
  intro a ha; obtain ⟨_, rfl⟩ := List.mem_replicate.mp ha
  cases hact : moveActor m with
  | none => exact Or.inl rfl
  | some q =>
    have hparty : m.party? = some q :=
      (show moveActor m = m.party? by cases m <;> first | rfl | cases hsk) ▸ hact
    have hrf_m := hrf (ms₀.length + pre.length) m q
      (by rw [← List.append_assoc, ← List.length_append, List.getElem?_append_right (Nat.le_refl _)]; simp)
      hparty
    rw [show (ms₀ ++ (pre ++ m :: post)).take (ms₀.length + pre.length) = ms₀ ++ pre by
          rw [← List.append_assoc, ← List.length_append, List.take_left],
        runVis_append, hpre_vis, List.append_nil,
        Stage1Wire.callCount_of_forall₂_eventMatchesEntry hB.pre.2.2.2.2.2, hwho] at hrf_m
    exact Or.inr (Or.inr (congrArg some (Option.some.inj hrf_m).symm))

theorem snd_recordBytes_ne_nil (rec : RecordRec) : recordBytes rec ≠ [] := by
  unfold recordBytes msgField DY.Libsignal.Refinement.encodeField
  rw [show DY.Libsignal.Refinement.paddedVarint (1 * 8 + 2) 0 = [BitVec.ofNat 8 (1 * 8 + 2)] by
    rw [DY.Libsignal.Refinement.paddedVarint]; simp]; simp

private theorem snd_quietPre {r : ProtocolSetup} {ms₀ pre : List Move}
    (hpre : MovesFrom InvisibleNoEffect (runTraceMoves r ms₀) pre) :
    XplQuiet.QuietExt (runTraceMoves r ms₀) (runTraceMoves r (ms₀ ++ pre)) := by
  rw [TR.runTrace_append]
  exact XplQuiet.quietExt_of_movesFrom _ pre (movesFrom_mono (fun _ _ h => h.2) _ _ hpre)

private theorem snd_quietPost {r : ProtocolSetup} {ms₀ pre post : List Move} {m : Move}
    (hpost : MovesFrom InvisibleNoEffect (m.next (runTraceMoves r (ms₀ ++ pre))) post) :
    XplQuiet.QuietExt (runTraceMoves r ((ms₀ ++ pre) ++ [m]))
      (runTraceMoves r (((ms₀ ++ pre) ++ [m]) ++ post)) := by
  have hpost' : MovesFrom InvisibleNoEffect (runTraceMoves r ((ms₀ ++ pre) ++ [m])) post := by
    rwa [TR.runTrace_snoc]
  rw [TR.runTrace_append r _ post]
  exact XplQuiet.quietExt_of_movesFrom _ post (movesFrom_mono (fun _ _ h => h.2) _ _ hpost')

theorem snd_frame_bobDoneBaseKeys {r : ProtocolSetup} {ms₀ pre post : List Move}
    {p : Participant} {stateIdx cLen : Nat} {wrap : Option (Nat × Nat)}
    {st : TripleRatchet.TRState} (hpre : MovesFrom InvisibleNoEffect (runTraceMoves r ms₀) pre)
    (hst : ((PersistentLocalState.getLocalState p stateIdx :
      Traceful TripleRatchet.TRState).run (runTraceMoves r (ms₀ ++ pre))).1 = some st)
    (hns : st.ns ≠ TripleRatchet.u32Max)
    (hpost : MovesFrom InvisibleNoEffect
      ((Move.encrypt p stateIdx cLen ((runTraceMoves r (ms₀ ++ pre)).length + 2) wrap).next
        (runTraceMoves r (ms₀ ++ pre))) post) :
    bobDoneBaseKeys (runTraceMoves r (ms₀ ++ (pre ++ .encrypt p stateIdx cLen
        ((runTraceMoves r (ms₀ ++ pre)).length + 2) wrap :: post))) =
      bobDoneBaseKeys (runTraceMoves r ms₀) := by
  set mv := Move.encrypt p stateIdx cLen ((runTraceMoves r (ms₀ ++ pre)).length + 2) wrap
  rw [show ms₀ ++ (pre ++ mv :: post) = ((ms₀ ++ pre) ++ [mv]) ++ post by simp,
    XplQuiet.quiet_bobDoneBaseKeys (snd_quietPost hpost),
    bobDoneBaseKeys_snoc_encrypt_wrap hst hns, XplQuiet.quiet_bobDoneBaseKeys (snd_quietPre hpre)]

theorem ns_ne_u32Max_of_trNsBound {r₀ : ProtocolSetup} {ms₀ : List Move} {sent : List HwBytes}
    {p : Participant} {stateIdx₀ : Nat} {st₀ : TripleRatchet.TRState}
    (hnsBound : TR.TRNsBound r₀ ms₀ sent) (hsent_lt : sent.length < 2 ^ 32 - 1)
    (hst₀ : ((PersistentLocalState.getLocalState p stateIdx₀ :
      Traceful TripleRatchet.TRState).run (runTraceMoves r₀ ms₀)).1 = some st₀) :
    st₀.ns ≠ TripleRatchet.u32Max := by
  have hb := hnsBound p stateIdx₀ st₀ hst₀
  intro heq; rw [heq] at hb; simp [TripleRatchet.u32Max] at hb; omega

theorem snd_frame_other {interpretation : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ms₀ pre post : List Move}
    {p q : Participant} {stateIdx cLen : Nat} {wrap : Option (Nat × Nat)}
    {st : TripleRatchet.TRState} {b : HwBytes}
    (hpre : MovesFrom InvisibleNoEffect (runTraceMoves r ms₀) pre)
    (hst : ((PersistentLocalState.getLocalState p stateIdx :
      Traceful TripleRatchet.TRState).run (runTraceMoves r (ms₀ ++ pre))).1 = some st)
    (hns : st.ns ≠ TripleRatchet.u32Max)
    (hpost : MovesFrom InvisibleNoEffect
      ((Move.encrypt p stateIdx cLen ((runTraceMoves r (ms₀ ++ pre)).length + 2) wrap).next
        (runTraceMoves r (ms₀ ++ pre))) post)
    (hqp : q ≠ p) (hc₀ : PureCRecRel interpretation r S g ms₀ q b) :
    PureCRecRel interpretation r S g
      (ms₀ ++ (pre ++ .encrypt p stateIdx cLen
        ((runTraceMoves r (ms₀ ++ pre)).length + 2) wrap :: post)) q b := by
  set tr₁ := runTraceMoves r (ms₀ ++ pre)
  set mv := Move.encrypt p stateIdx cLen (tr₁.length + 2) wrap
  have htr_enc : runTraceMoves r ((ms₀ ++ pre) ++ [mv]) = encTr tr₁ p stateIdx cLen st := by
    rw [TR.runTrace_snoc, encrypt_wrap_next_of_some (wrap := wrap) hst hns]
  have hst_cur : ∀ {x : Participant} {st_q idx}, x ≠ p →
      ((PersistentLocalState.getLocalState x idx : Traceful TripleRatchet.TRState).run tr₁).1 = some st_q →
      TripleRatchet.isCurrentSnapshot tr₁ idx = true →
      ((PersistentLocalState.getLocalState x idx : Traceful TripleRatchet.TRState).run
          (runTraceMoves r ((ms₀ ++ pre) ++ [mv]))).1 = some st_q ∧
      TripleRatchet.isCurrentSnapshot (runTraceMoves r ((ms₀ ++ pre) ++ [mv])) idx = true :=
    fun hxp hget hcur =>
      have ht := TR.FreshSigma.at?_eq_some_of_getLocalState_some hget
      ⟨by rw [htr_enc, getLocalState_fst_encTr_of_lt _ _ _ _ _ _ (lt_of_at?_some ht)]; exact hget,
       by rw [htr_enc]; exact isCurrentSnapshot_encTr_of_ne _ p _ stateIdx cLen st _ _ hxp ht hcur⟩
  have hc₂ : PureCRecRel interpretation r S g ((ms₀ ++ pre) ++ [mv]) q b := by
    rcases XplQuiet.quiet_pureCRecRel (snd_quietPre hpre) hc₀ with hinv₁ | ⟨rfl, hpend₁⟩
    · refine Or.inl fun x bx hxb => ?_
      by_cases hxq : x = q
      · subst x; simp only [↓reduceIte, Option.some.injEq] at hxb; subst hxb
        obtain ⟨hq_mem, rec_q, st_q, stateIdx_q, hb, hst_q, hcur_q, hrel_q, hsk_q,
          hcanon_q, hks_q, hnd_q⟩ := hinv₁ q b (by simp)
        obtain ⟨hst_q', hcur_q'⟩ := hst_cur hqp hst_q hcur_q
        refine ⟨hq_mem, rec_q, st_q, stateIdx_q, hb, hst_q', hcur_q', hrel_q, fun c hc k hk => ?_,
          hcanon_q, hks_q, hnd_q⟩
        obtain ⟨pk, rIdx, srcIdx, skIdx, seed, hlog, hsu, hru, hgam⟩ := hsk_q c hc k hk
        have hlog' := hlog; rw [DY.Trace.EventLoggedAt_eq_1] at hlog'
        exact ⟨pk, rIdx, srcIdx, skIdx, seed,
          by rw [htr_enc, eventLoggedAt_encTr_of_lt _ _ _ _ _ (lt_of_at?_some hlog')]; exact hlog,
          by rw [htr_enc, skippedKeyUsedB_encTr]; exact hsu,
          by rw [htr_enc, receiverKeyUsedB_encTr]; exact hru, hgam⟩
      · simp [hxq] at hxb
    · refine Or.inr ⟨rfl, ?_⟩
      obtain ⟨sess, sc, remote, items, kpk, st_q, stateIdx_q, ekIdx, ctIdx, ek, ct,
        hrc, hs1, hs2, hget_q, hcur_q, hinit_q, hpeer_q, hek, hct, hrest⟩ := hpend₁
      obtain ⟨hget_q', hcur_q'⟩ := hst_cur hqp hget_q hcur_q
      exact ⟨sess, sc, remote, items, kpk, st_q, stateIdx_q, ekIdx, ctIdx, ek, ct, hrc, hs1, hs2,
        hget_q', hcur_q', hinit_q, hpeer_q, htr_enc ▸ getMessageSentAt_encTr_of_some hek,
        htr_enc ▸ getMessageSentAt_encTr_of_some hct, hrest⟩
  have hc₃ := XplQuiet.quiet_pureCRecRel (snd_quietPost hpost) hc₂
  rwa [show ms₀ ++ (pre ++ mv :: post) = ((ms₀ ++ pre) ++ [mv]) ++ post by simp]

private theorem clean_sendGhost_aux {interpretation : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {who : List Participant} {ok : Nat → Bool} {g g' : Ghost}
    {ms : List Move} {τ : List MachineEvent} (hc : Clean interpretation r S who ok g ms τ)
    (hmp' : MatchedPrefix interpretation r S who g' ms τ)
    (hga : CBadGammaAgree interpretation S g g' (runTraceMoves r ms).length) :
    Clean interpretation r S who ok g' ms τ :=
  ⟨⟨hmp', hc.1.2⟩, fun hd => hc.not_readCollision (cbadG2_readCollision_transfer_back hga
    (cbadG2_stamps_of_matched_take hc.matched (Nat.le_refl _)) hd)⟩

theorem clean_sendGhost {interpretation : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {who : List Participant} {ok : Nat → Bool} {g : Ghost}
    {ms : List Move} {τ : List MachineEvent} (pt coins : HwBytes)
    (hc : Clean interpretation r S who ok g ms τ) :
    Clean interpretation r S who ok (sendGhost g (runTraceMoves r ms).length pt coins) ms τ :=
  clean_sendGhost_aux hc (matchedPrefix_sendGhost hc.matched pt coins)
    (fun _ hb => gamma'_setSendAddr_updateFreshAt₂_of_stampsLt (addr := []) hb)

theorem clean_sendPendingGhost {interpretation : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {who : List Participant} {ok : Nat → Bool} {g : Ghost}
    {ms : List Move} {τ : List MachineEvent} (pt coins : HwBytes)
    (hc : Clean interpretation r S who ok g ms τ) :
    Clean interpretation r S who ok
      (sendPendingGhost g (runTraceMoves r ms).length pt coins) ms τ :=
  clean_sendGhost_aux hc (matchedPrefix_sendPendingGhost hc.matched pt coins)
    (fun _ hb => gamma'_setSendAddr_updateFreshAt₂_of_stampsLt (addr := pqHarnessAddrBytes) hb)

theorem snd_not_readColMove_encrypt {interpretation : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {p : Participant} {stateIdx cLen pqIdx : Nat}
    {wrap : Option (Nat × Nat)} (pre : List Move) (e : MachineEvent) :
    ¬ MoveReadsCollidingMsg interpretation r S g pre e (.encrypt p stateIdx cLen pqIdx wrap) :=
  fun h => nomatch h

end Symbolic.Swarm.CREF.CliPure.SndPure
