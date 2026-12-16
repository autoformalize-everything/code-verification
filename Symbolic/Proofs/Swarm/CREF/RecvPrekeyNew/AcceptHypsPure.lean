/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.LegacyFromInit.TraceExplanation
public import Symbolic.Proofs.SpecLemmas.Refinement.Composed.MatchedPrefix -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.AcceptRecRelPure -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.PQGamma -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.BobRecBaseKeyMono -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.SHARED.SpqrBytesDefs
import Symbolic.Proofs.Swarm.CREF.ModelBridge
import Symbolic.Proofs.Swarm.CREF.ModelSplit
import Symbolic.Proofs.Swarm.CREF.Opk
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.Swarm.CREF.Xpl.InvCommon
import Symbolic.Proofs.Swarm.CREF.Xpl.StepsMix

/-!
# Pure Pre-Key Accept Hypotheses

Defines `RecvAcceptContractPure`, `CReadyPure`, and `RpkAcceptHypsPure` over `PureCRel` and
`COpkRelC`, shared across new-session and session-overwrite pre-key proofs.
-/

public section

set_option autoImplicit false
cref_hide_foreign_instances

namespace Symbolic.Swarm.CREF

cref_open
open DY DY.Libsignal DY.Libsignal.TripleRatchet DY.Libsignal.PQXDH
open DY.Libsignal.Composed DY.Libsignal.Composed.Refinement DY.Libsignal.HwEvents
open CryptoProofLib.Refinement (ExternInterpretation)

/-- One-time pre-key relation over `Clean` explanations: if `r.withOpk = true` and `used = false`,
no `Clean` explanation `(g, ms)` of `acc` logs Bob's `OPKUsed` for `setupPublic r 8`. -/
@[expose] def COpkRelC (interpretation : ExternInterpretation) (r : ProtocolSetup)
    (S : OpaqueSymbolSemantics) (who : List Participant) (ok : Nat → Bool)
    (used : Bool) (acc : List MachineEvent) : Prop :=
  r.withOpk = true → used = false → ∀ g ms, Clean interpretation r S who ok g ms acc →
    opkUsedB (runTraceMoves r ms) r.bob (setupPublic r 8) = false

section Clean
variable {interpretation : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
  {who : List Participant} {ok : Nat → Bool} {used used' : Bool}
  {acc blk : List MachineEvent}

theorem cOpkRelC_nil : COpkRelC interpretation r S who ok used [] := by
  intro _ _ g ms hc
  obtain ⟨_, ⟨_, hs, ⟨_, hanc, _⟩, _⟩, _, _, _, hF⟩ := hc.1.1
  have hvis_nil : runVis r ms = [] := by
    cases h : runVis r ms with | nil => rfl | cons _ _ => rw [h] at hF; cases hF
  have hrm_nil : (runMoves ms (setupTrace r)).2 = [] := by
    have hsplit := runVis_append r [] ms; rw [List.nil_append, hvis_nil] at hsplit
    exact (List.append_eq_nil_iff.mp hsplit.symm).2
  have hF_ms : List.Forall₂ (EventMatchesEntry interpretation r S g) []
      (runMoves ms (setupTrace r)).2 := by rw [hrm_nil]; exact .nil
  have htr : runTraceMoves r ms = (runMoves ms (setupTrace r)).1 := by
    simpa [runTrace_nil] using runTrace_append r [] ms
  rw [htr, opkUsedB_runMoves_eq_of_forall₂ r.bob (setupPublic r 8) ms (setupTrace r) []
    (xpl_movesFrom_of ms (setupTrace r) hs hanc) hF_ms (Or.inl fun _ he => nomatch he)]
  exact opkUsedB_setupTrace r r.bob (setupPublic r 8)

theorem COpkRelC.apply (h : COpkRelC interpretation r S who ok used acc)
    (hw : r.withOpk = true) (hu : used = false) {g : Ghost} {ms : List Move}
    (hc : Clean interpretation r S who ok g ms acc) :
    opkUsedB (runTraceMoves r ms) r.bob (setupPublic r 8) = false :=
  h hw hu g ms hc

private theorem cOpkRelC_transfer (hopk : COpkRelC interpretation r S who ok used acc)
    (hused : used' = false → used = false)
    (hhead : ∀ e ∈ blk.head?, eventKind e = .recv ∨ eventKind e = .pt)
    (hcond : (∀ e ∈ blk, eventKind e ≠ .accept) ∨
      (∀ b, MachineEvent.recv b ∈ blk → ¬ OpkNamed r b true)) :
    COpkRelC interpretation r S who ok used' (acc ++ blk) := by
  intro hw hu' g ms hc
  obtain ⟨ms₀, δ, rfl, hpre, hmatch⟩ := matchedPrefix_split hc.1.1 hhead
  rw [opkUsedB_xplBlock_eq r.bob (setupPublic r 8) ⟨hpre, hc.1.1.2.1, hmatch⟩ hcond]
  exact hopk hw (hused hu') g ms₀ (clean_prefix (matchedPrefix_length_eq hpre) hc)

theorem cOpkRelC_of_no_accept' (hopk : COpkRelC interpretation r S who ok used acc)
    (hused : used' = false → used = false)
    (hhead : ∀ e ∈ blk.head?, eventKind e = .recv ∨ eventKind e = .pt)
    (hnoacc : ∀ e ∈ blk, eventKind e ≠ .accept) :
    COpkRelC interpretation r S who ok used' (acc ++ blk) :=
  cOpkRelC_transfer hopk hused hhead (Or.inl hnoacc)

theorem cOpkRelC_of_no_accept (hopk : COpkRelC interpretation r S who ok used acc)
    (hused : used' = false → used = false)
    (hhead : ∀ e ∈ blk.head?, eventKind e = .recv ∨ eventKind e = .pt)
    (_hreach : ∀ g ms, MatchedPrefix interpretation r S who g ms (acc ++ blk) →
      ∀ ms₀ δ, ms = ms₀ ++ δ → (runTraceMoves r ms₀).Reachable Composed.reachability)
    (hnoacc : ∀ e ∈ blk, eventKind e ≠ .accept) :
    COpkRelC interpretation r S who ok used' (acc ++ blk) :=
  cOpkRelC_transfer hopk hused hhead (Or.inl hnoacc)

theorem cOpkRelC_of_no_opkNamed_recv (hopk : COpkRelC interpretation r S who ok used acc)
    (hused : used' = false → used = false)
    (hhead : ∀ e ∈ blk.head?, eventKind e = .recv ∨ eventKind e = .pt)
    (_hreach : ∀ g ms, MatchedPrefix interpretation r S who g ms (acc ++ blk) →
      ∀ ms₀ δ, ms = ms₀ ++ δ → (runTraceMoves r ms₀).Reachable Composed.reachability)
    (hnoopk : ∀ b, MachineEvent.recv b ∈ blk → ¬ OpkNamed r b true) :
    COpkRelC interpretation r S who ok used' (acc ++ blk) :=
  cOpkRelC_transfer hopk hused hhead (Or.inr hnoopk)

theorem cOpkRelC_of_exists {b d pt : HwBytes} (hopk : COpkRelC interpretation r S who ok used acc)
    (hused : used' = false → used = false)
    (_hreach : ∀ g ms,
      MatchedPrefix interpretation r S who g ms (acc ++ [.recv b, .rng d, .accept pt]) →
      ∀ ms₀ δ, ms = ms₀ ++ δ → (runTraceMoves r ms₀).Reachable Composed.reachability)
    (hex : ¬ OpkNamed r b true ∨ ∃ g₀ ms₀ b' a kh regIdxA mh pqIdx spqrMsgIdx n, kh.opk = none ∧
        List.Forall₂ (EventMatchesEntry interpretation r S g₀) [.recv b, .rng d, .accept pt]
          ((Move.bobStart b' a kh regIdxA mh pqIdx spqrMsgIdx (n + 1)).vis (runTraceMoves r ms₀))) :
    COpkRelC interpretation r S who ok used' (acc ++ [.recv b, .rng d, .accept pt]) := by
  have hnot : ¬ OpkNamed r b true := by
    rcases hex with h | ⟨g₀, ms₀, b', a, kh, regIdxA, mh, pqIdx, spqrMsgIdx, n, hnone, hm⟩
    · exact h
    · rw [xpl_vis_eq, exposures_nil_of_not_leakKind rfl (by rintro ⟨⟩), List.append_nil] at hm
      dsimp only [xpl_ownVis, bobVis] at hm
      rw [show bobOpkPk b' kh (runTraceMoves r ms₀) = none by unfold bobOpkPk; rw [hnone]; rfl,
        Option.toList_none, List.append_nil] at hm
      cases hm with
      | cons he₀ _ =>
        obtain ⟨_, hlay⟩ := he₀; dsimp only [eventBytes] at hlay
        rcases hrec : received (runTraceMoves r ms₀) [mh.ek, mh.ct, mh.msg] with
          _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩
        · rw [hrec] at hlay; exact False.elim hlay
        · rw [hrec] at hlay; exact False.elim hlay
        · rw [hrec] at hlay; exact False.elim hlay
        · rw [hrec] at hlay; exact not_opkNamed_true_of_opkNamed_false hlay.2
        · have hlen := List.length_filterMap_le (runTraceMoves r ms₀).getMessageSentAt
            [mh.ek, mh.ct, mh.msg]
          change (received (runTraceMoves r ms₀) [mh.ek, mh.ct, mh.msg]).length ≤ 3 at hlen
          rw [hrec] at hlen; contradiction
        · rw [hrec] at hlay; exact False.elim hlay
  refine cOpkRelC_transfer hopk hused (fun e he => ?_) (Or.inr fun b' hb' => ?_)
  · simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at he; subst he; exact Or.inl rfl
  · simp only [List.mem_cons, MachineEvent.recv.injEq, reduceCtorEq, List.not_mem_nil,
      or_false] at hb'
    exact hb' ▸ hnot

end Clean

end Symbolic.Swarm.CREF

namespace DY.Libsignal.HwEvents

/-- Decoded `[len_state: u64 LE][len_msg: u64 LE][state][msg]` result buffer of session entry
points. -/
structure StateAndMessage where
  state : HwBytes
  message : HwBytes

end DY.Libsignal.HwEvents

namespace DY.Libsignal.Composed.Refinement

open DY DY.Comparse
open CryptoProofLib.Refinement (ExternInterpretation)

/-- Every parsed pre-key wire message carries Alice's identity key (`DEV-PQS-IDENTITY`). -/
@[expose] def HonestIdentity (interpretation : ExternInterpretation) (r : ProtocolSetup) (b : HwBytes) : Prop :=
  ∀ p, parsePreKeyWire b = some p → p.identityKey.take 33 = ecKey (pubBytes interpretation (secretBytes r 0))

/-- Event-block index of `opk_removed` in `session_recv_prekey`. -/
abbrev opkRemovedIdx : Nat := 42

/-- Event-block index of `kyber_used` in `session_recv_prekey`. -/
abbrev kyberUsedIdx : Nat := 0

/-- Serialized session record with `previous = []` (`DEV-C-PREV`). -/
@[expose] def SingleSession (rec : HwBytes) : Prop := ∃ rr, rec = recordBytes rr ∧ rr.previous = []

end DY.Libsignal.Composed.Refinement

namespace Symbolic.Swarm.CREF.CliPure

cref_open
open CryptoProofLib.Refinement (ExternInterpretation)
open DY.Libsignal.HwEvents (MachineEvent StateAndMessage)
open DY.Libsignal.Composed.Refinement (opkRemovedIdx)
open DY.Libsignal.PQXDH.Refinement (X25519TorsionFree)
open DY.Libsignal.Refinement (sha256CompressFunction aesCbcDecryptSymbol)

/-- Contract facts of an accepting `session_recv_prekey` call on wire `b` returning `sm`, with
parsed wire `p`, 32-byte random draw `d`, Kyber ciphertext `ct_wire`, and plaintext `pt`. -/
structure RecvAcceptContractPure (interpretation : ExternInterpretation) (r : ProtocolSetup)
    (used : Bool) (b : HwBytes) (sm : StateAndMessage) (p : PreKeyFields) (d ct_wire pt : HwBytes) : Prop where
  parse : parsePreKeyWire b = some p
  outer_ver : p.version = 4
  spkId_eq : p.signedPreKeyId = r.spkId
  kpkId_eq : p.kyberPreKeyId = some r.kpkId
  kyber_ct : p.kyberCiphertext = some (kyberKey ct_wire)
  ct_len : ct_wire.length = 1568
  d_len : d.length = 32
  opk_ok : p.preKeyId = none ∨ (r.withOpk = true ∧ used = false ∧ p.preKeyId = some r.opkId)
  opk_removed : p.preKeyId.isSome = true → (used || (sm.message[opkRemovedIdx]?).any (· != 0#8)) = true
  counter_le : p.inner.counter.toNat ≤ DY.Libsignal.TripleRatchet.maxForwardJumps
  pqRatchet_ne_nil : p.inner.pqRatchet ≠ []
  version : p.inner.messageVersion = BitVec.ofNat 8 DY.Libsignal.PQXDH.messageVersion.toNat
  baseKey_ok : ((p.baseKey.take 33).drop 1).length = 32 ∧
    DY.X25519.leValue (((p.baseKey.take 33).drop 1).map BitVec.toNat) < DY.X25519.p25519 ∧
    DY.X25519.isLowOrderKey (((p.baseKey.take 33).drop 1).map BitVec.toNat) = false ∧
    X25519TorsionFree ((p.baseKey.take 33).drop 1)
  ratchetKey_ok : DY.X25519.isLowOrderKey (p.inner.senderRatchetKey.bytes.toList.map BitVec.toNat) = false
  mac_eq : ∀ S : OpaqueSymbolSemantics, S.chainKey = Symbolic.Swarm.SHARED.SpqrBytes.spqrChainKeyOf interpretation →
    TR.bobExpectedMacBytes interpretation r S p ct_wire = p.message.drop (p.message.length - 8)
  dec_eq : ∀ S : OpaqueSymbolSemantics, S.chainKey = Symbolic.Swarm.SHARED.SpqrBytes.spqrChainKeyOf interpretation →
    interpretation aesCbcDecryptSymbol [p.inner.ciphertext,
       TR.trCipherKeyBytes (sha256CompressFunction interpretation)
         (TR.bobSaltSeedBytes interpretation r S p ct_wire).1
         (TR.bobSaltSeedBytes interpretation r S p ct_wire).2,
       (TR.trIvBytes (sha256CompressFunction interpretation) (TR.bobSaltSeedBytes interpretation r S p ct_wire).1
         (TR.bobSaltSeedBytes interpretation r S p ct_wire).2).take 16] = some pt

/-- Bundled pre-state invariants `(Clean, PureCRel, COpkRelC)` before a pre-key receive step. -/
@[expose] def CReadyPure (interpretation : ExternInterpretation) (r : ProtocolSetup) (S : OpaqueSymbolSemantics)
    (who : List Participant) (ok : Nat → Bool) (records : Participant → Option HwBytes) (sent accepted : List HwBytes)
    (opkUsed : Bool) (acc : List MachineEvent) : Prop :=
  (∃ g ms, Clean interpretation r S who ok g ms acc) ∧
  PureCRel interpretation r S who ok records sent accepted acc ∧
  COpkRelC interpretation r S who ok opkUsed acc

/-- Pre-state and contract hypotheses for an accepting `session_recv_prekey` call. -/
structure RpkAcceptHypsPure (interpretation : ExternInterpretation) (r : ProtocolSetup)
    (S : OpaqueSymbolSemantics) (who : List Participant) (ok : Nat → Bool)
    (records : Participant → Option HwBytes) (sent accepted : List HwBytes) (opkUsed : Bool)
    (acc : List MachineEvent) (b : HwBytes) (sm : StateAndMessage) (pf : PreKeyFields)
    (d ct_wire pt : HwBytes) : Prop where
  ready : CReadyPure interpretation r S who ok records sent accepted opkUsed acc
  who_cs : who[(callStarts acc).length]? = some r.bob
  hon : HonestIdentity interpretation r b
  pqh : ∀ q, parsePreKeyWire b = some q → PqFromHonest sent q.message
  fresh : ∀ q, parsePreKeyWire b = some q → q.baseKey.take 33 ∉ accepted
  state_lt : sm.state.length < 2 ^ 64
  contract : RecvAcceptContractPure interpretation r opkUsed b sm pf d ct_wire pt

theorem rpk_accept_sendsFit (b d pt : HwBytes) : TR.SendsFit [.recv b, .rng d, .accept pt] := by
  intro m hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with h | h | h <;> cases h

theorem rpk_pureCRecRelH_mono {interpretation : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    {g₁ g₂ : Ghost} {ms₁ ms₂ : List Move} {p : Participant} {b : HwBytes}
    (hf : ∀ x, PureCRecRel interpretation r S g₁ ms₁ p x → PureCRecRel interpretation r S g₂ ms₂ p x)
    (h : PureCRecRelH interpretation r S g₁ ms₁ p b) :
    PureCRecRelH interpretation r S g₂ ms₂ p b := by
  rcases h with h | ⟨rr, hrb, hne, hcur⟩
  · exact Or.inl (hf b h)
  · exact Or.inr ⟨rr, hrb, hne, hf _ hcur⟩

end Symbolic.Swarm.CREF.CliPure
