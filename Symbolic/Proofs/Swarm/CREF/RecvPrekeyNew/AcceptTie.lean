/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.CREF.RecvPrekeyNew.BobStartRun -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.PQModelRunNil -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.G1.MacKdfSafeTRStrong -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.BobRecBaseKeyMono -- proof-setup: allow-public-import
public import Symbolic.Proofs.SpecLemmas.Refinement.Composed.ModelTraces -- proof-setup: allow-public-import
public import DyLeanLemmas.DY.Trace.Manipulation
public import DyLeanLemmas.DY.Actions.ProtocolEvent
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Forall2
import Symbolic.Proofs.Swarm.COMPOSED.CompPresTRExp
import Symbolic.Proofs.Swarm.COMPOSED.CompTrace
import Symbolic.Proofs.Swarm.CREF.ModelBridge
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.Swarm.CREF.TR.RecvDec
import Symbolic.Proofs.Swarm.CREF.TRView
import Symbolic.Proofs.Swarm.CREF.Xpl.InvCommon
import Symbolic.Proofs.Swarm.CREF.Xpl.Steps
import Symbolic.Proofs.Swarm.SharedLowHelpers
import Symbolic.Proofs.Swarm.SharedTactics
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Monad
import DyLeanLemmas.DY.Actions.Network
import DyLeanLemmas.DY.Actions.PersistentLocalState
import DyLeanLemmas.DY.Actions.PersistentGlobalState
import DyLeanLemmas.DY.Actions.Random

/-!
# `bobStart` Inversion, Base-Key Tie, and Stored Snapshot

Defines `BobStartOk` for the witnesses of a successful `bobStart` step, inverts a `bobStart` step
that yields a received plaintext (`rpkT_bobStart_inv` and `rpkT_bobStart_block`), ties the appended
`BobDone` base key to the wire base key (`rpkT_tie_baseKey`), and characterizes the `TRState`
entries stored along `bobStartTr` (`rpkR_finalSt` and `rpkBH_trStateStoredAt_bobStartTr`).
-/

public section

set_option autoImplicit false

cref_hide_foreign_instances

namespace Symbolic.Swarm.CREF

open DY.Libsignal.TripleRatchet (TRSignalMsg computeMac messageVersion parseTrSignalMsg trMsgKeys
  verifyMacAndDecrypt)
open DY.ProtocolEvent (logEvent_eq_1)
open Symbolic.Swarm.COMPOSED.CompTrace (run_bind_fst run_bind_snd)

cref_open
open CryptoProofLib.Refinement (ExternInterpretation)
open Symbolic.Swarm.CREF.TR (StE EvE NetE RndE runTrace_append runTrace_snoc)
open Symbolic.Swarm.CREF.TR.G1 (TRStateStoredAt)
open DY.Libsignal.TripleRatchet (TRState TREvent SessionInfo logSkippedKeys)

/-- The witnesses of a successful `bobStart b a kh regA mh pqIdx spqrMsgIdx` on `tr`: exactly the
hypotheses of `Runs.bobStart`. -/
structure BobStartOk (tr : ExecTrace) (b a : Participant) (kh : PQXDH.BobKeyHandles)
    (regA : Nat) (mh : PQXDH.PreKeyMsgHandles) (pqIdx : Nat) (spqrMsgIdx : UInt32) where
  ikB : DY.Bytes
  spk : DY.Bytes
  pqsk : DY.Bytes
  ikAPk : DY.Bytes
  vkA : DY.Bytes
  ek : DY.Bytes
  ct : DY.Bytes
  raw : DY.Bytes
  spqr' : DY.Bytes
  key : DY.Bytes
  seed : DY.Bytes
  pqSalt : DY.Bytes
  m : DY.Bytes
  opk : Option DY.Bytes
  honest : Bool
  keys : PQXDH.HandshakeKeys
  msg : TRSignalMsg
  c' : DY.Libsignal.TripleRatchet.RecvChain
  hik : tr.at? kh.ik = some (StE b { kind := .identity, sk := ikB })
  hspk : tr.at? kh.spk = some (StE b { kind := .signedPrekey, sk := spk })
  hpq : tr.at? kh.pqspk = some (StE b { kind := .pqPrekey, sk := pqsk })
  hopk : StOpt tr b kh.opk opk
  hreg : tr.at? regA = some (EvE (.IdentityRegistered a ikAPk vkA honest))
  hek : tr.at? mh.ek = some (NetE ek)
  hct : tr.at? mh.ct = some (NetE ct)
  hcan : PQXDH.isCanonicalKey ek = true
  hagree : PQXDH.bobAgreement ikB spk pqsk opk ikAPk ek ct = some keys
  hmsg : tr.at? mh.msg = some (NetE raw)
  hparse : parseTrSignalMsg raw = some msg
  hver : msg.version = messageVersion
  hlow : DY.Libsignal.TripleRatchet.x25519LowOrder msg.ratchetKey = false
  hcons : DY.Libsignal.TripleRatchet.consumeMessageKey
    (bobRatchetedChain keys msg.ratchetKey spk) msg.counter = some (seed, c')
  hspqr : DY.Spqr.spqrRecv (bobRatchetedSt a (DY.DiffieHellman.dhPk ikB) ikAPk keys spk
      msg.ratchetKey (randTerm tr.length 32)).spqr msg.pqRatchet spqrMsgIdx = some (spqr', key)
  hpqSalt : ((tr.append (RndE 32)).append (NetE key)).at? pqIdx = some (NetE pqSalt)
  hmac : msg.mac = computeMac (trMsgKeys pqSalt seed).macKey
    (bobRatchetedSt a (DY.DiffieHellman.dhPk ikB) ikAPk keys spk msg.ratchetKey
      (randTerm tr.length 32)).peerIk
    (bobRatchetedSt a (DY.DiffieHellman.dhPk ikB) ikAPk keys spk msg.ratchetKey
      (randTerm tr.length 32)).myIk msg.wire
  hdec : PQXDH.errToOption (DY.SymEnc.symDec (trMsgKeys pqSalt seed).cipherKey
    (trMsgKeys pqSalt seed).iv msg.ciphertext) = some m
  hused : ∀ o, opk = some o →
    PQXDH.opkUsedB ((tr.append (RndE 32)).append (NetE key)) b (DY.DiffieHellman.dhPk o) = false

abbrev BobStartOk.out {tr : ExecTrace} {b a : Participant} {kh : PQXDH.BobKeyHandles}
    {regA : Nat} {mh : PQXDH.PreKeyMsgHandles} {pqIdx : Nat} {spqrMsgIdx : UInt32}
    (w : BobStartOk tr b a kh regA mh pqIdx spqrMsgIdx) : PQXDH.BobHandshakeOut :=
  bobOut w.ikB w.spk w.pqsk w.opk w.ikAPk w.ek w.ct w.keys

theorem BobStartOk.next_eq {tr : ExecTrace} {b a : Participant} {kh : PQXDH.BobKeyHandles}
    {regA : Nat} {mh : PQXDH.PreKeyMsgHandles} {pqIdx : Nat} {spqrMsgIdx : UInt32}
    (w : BobStartOk tr b a kh regA mh pqIdx spqrMsgIdx) (shown : Nat) :
    (Move.bobStart b a kh regA mh pqIdx spqrMsgIdx shown).next tr =
      bobStartTr tr b a w.out w.msg w.c' w.spqr' w.key w.seed w.pqSalt w.m := by
  have h := Runs.bobStart w.hik w.hspk w.hpq w.hopk w.hreg w.hek w.hct w.hcan w.hagree w.hmsg
    w.hparse w.hver w.hlow w.hcons w.hspqr w.hpqSalt w.hmac w.hdec w.hused
  unfold Move.next Move.act; rw [run_bind_snd, h.1, h.2]; dsimp only; rw [DY.Traceful.run_pure]

theorem rpkT_at?_of_getMessageSentAt {tr : ExecTrace} {i : Nat} {b : DY.Bytes}
    (h : tr.getMessageSentAt i = some b) : tr.at? i = some (NetE b) := by
  simp only [DY.Trace.getMessageSentAt_eq_1] at h
  rcases hat : (tr.at? i : Option DY.Network.ExecEntryT) with _ | ⟨m⟩
  · rw [hat] at h; cases h
  · rw [hat] at h; cases Option.some.inj h; rfl

theorem rpkT_receiveMessage_fst (idx : Nat) (tr : ExecTrace) :
    ((DY.Network.receiveMessage idx).run tr).1 = tr.getMessageSentAt idx := by
  simp only [DY.Network.receiveMessage_eq_1, DY.getEntry_eq_1, DY.Trace.getMessageSentAt_eq_1]
  rw [run_bind_fst, Traceful.run_mk]
  rcases (tr.at? idx : Option DY.Network.ExecEntryT) with _ | ⟨t⟩ <;>
    (simp -failIfUnchanged only [DY.Traceful.run_eq_1]; try rfl)

theorem rpkT_receiveSignalMsg_some {msgIdx : Nat} {tr : ExecTrace} {msg : TRSignalMsg}
    (h : ((DY.Libsignal.TripleRatchet.receiveSignalMsg msgIdx).run tr).1 = some msg) :
    ∃ t, tr.at? msgIdx = some (NetE t) ∧ parseTrSignalMsg t = some msg ∧
      msg.version = messageVersion := by
  unfold DY.Libsignal.TripleRatchet.receiveSignalMsg at h
  rw [run_bind_fst, rpkT_receiveMessage_fst, Symbolic.Swarm.COMPOSED.CompTrace.receiveMessage_snd] at h
  rcases hmsg : tr.getMessageSentAt msgIdx with _ | t
  · rw [hmsg] at h; cases h
  · rw [hmsg] at h; dsimp only at h
    rcases hp : parseTrSignalMsg t with _ | m
    · rw [hp, DY.Traceful.run_failure] at h; cases h
    · rw [hp] at h; dsimp only at h
      by_cases hv : m.version = messageVersion
      · simp only [_root_.guard, hv, ↓reduceIte, run_bind_fst, DY.Traceful.run_pure] at h
        cases Option.some.inj h; exact ⟨t, rpkT_at?_of_getMessageSentAt hmsg, hp, hv⟩
      · simp only [_root_.guard, hv, ↓reduceIte, run_bind_fst, DY.Traceful.run_failure] at h
        cases h

theorem rpkT_verifyMacAndDecrypt_some {st : TRState} {msg : TRSignalMsg}
    {pqSalt seed ptTerm : DY.Bytes} {tr : ExecTrace}
    (h : ((verifyMacAndDecrypt st msg pqSalt seed).run tr).1 = some ptTerm) :
    msg.mac = computeMac (trMsgKeys pqSalt seed).macKey st.peerIk st.myIk msg.wire ∧
      PQXDH.errToOption (DY.SymEnc.symDec (trMsgKeys pqSalt seed).cipherKey
        (trMsgKeys pqSalt seed).iv msg.ciphertext) = some ptTerm := by
  unfold verifyMacAndDecrypt at h
  by_cases hm : msg.mac = computeMac (trMsgKeys pqSalt seed).macKey st.peerIk st.myIk msg.wire
  · simp only [_root_.guard, hm, ↓reduceIte, run_bind_fst, Traceful.run_pure] at h
    refine ⟨hm, ?_⟩
    dsimp only [liftM, monadLift, MonadLift.monadLift] at h; rw [DY.Traceful.run_mk] at h
    rcases hdec : DY.SymEnc.symDec (trMsgKeys pqSalt seed).cipherKey
        (trMsgKeys pqSalt seed).iv msg.ciphertext with _ | pt <;> rw [hdec] at h
    · cases h
    · cases Option.some.inj h; rfl
  · simp only [_root_.guard, hm, ↓reduceIte, run_bind_fst, DY.Traceful.run_failure] at h; cases h

/-- A `bobStart` step with a received plaintext ran successfully. -/
theorem rpkT_bobStart_inv {tr : ExecTrace} {b a : Participant} {kh : PQXDH.BobKeyHandles}
    {regA : Nat} {mh : PQXDH.PreKeyMsgHandles} {pqIdx : Nat} {spqrMsgIdx : UInt32}
    {shown : Nat} {pt : DY.Bytes}
    (hpt : receivedPlaintext tr
      ((Move.bobStart b a kh regA mh pqIdx spqrMsgIdx shown).next tr) = some pt) :
    Nonempty (BobStartOk tr b a kh regA mh pqIdx spqrMsgIdx) := by
  suffices H : ∀ pt', receivedPlaintext tr
      ((DY.Libsignal.Composed.bobStart b a kh regA mh pqIdx spqrMsgIdx).run tr).2.val =
        some pt' → Nonempty (BobStartOk tr b a kh regA mh pqIdx spqrMsgIdx) by
    refine H pt ?_
    unfold Move.next Move.act at hpt; rw [run_bind_snd] at hpt
    rcases hr : ((DY.Libsignal.Composed.bobStart b a kh regA mh pqIdx spqrMsgIdx).run tr).1 with _ | n
    · rwa [hr] at hpt
    · rw [hr] at hpt; dsimp only at hpt; rwa [DY.Traceful.run_pure] at hpt
  sym_zeta_simp [DY.Libsignal.Composed.bobStart_eq_inline]
  refine Symbolic.Swarm.COMPOSED.CompTrace.bind_bobHandshake_at
    (Inv := fun t => ∀ pt', receivedPlaintext tr t = some pt' →
      Nonempty (BobStartOk tr b a kh regA mh pqIdx spqrMsgIdx))
    b a kh regA mh.ek mh.ct tr (fun _ h => by rw [receivedPlaintext_self] at h; cases h)
    fun ikB spkSk pqsk opkSk ikA vkA ek ct honest keys hik hspk hpq hopk hreg hek hct hcan hagree => ?_
  intro pt' hpt'
  rw [run_bind_snd, Symbolic.Swarm.COMPOSED.CompTrace.Preserves.receiveSignalMsg
      (Inv := fun t => t = tr) mh.msg tr rfl] at hpt'
  rcases hmsg0 : ((DY.Libsignal.TripleRatchet.receiveSignalMsg mh.msg).run tr).1 with _ | msg
  · rw [hmsg0, receivedPlaintext_self] at hpt'; cases hpt'
  rw [hmsg0] at hpt'; dsimp only at hpt'
  obtain ⟨raw, hmsg, hparse, hver⟩ := rpkT_receiveSignalMsg_some hmsg0
  rcases hlow : DY.Libsignal.TripleRatchet.x25519LowOrder msg.ratchetKey with _ | _
  swap
  · have hens0 : ((DY.Libsignal.TripleRatchet.ensureReceiverChain
        (bobInitSt a (DY.DiffieHellman.dhPk ikB) ikA keys spkSk msg.ratchetKey)
        msg.ratchetKey).run tr).1 = none ∧
        ((DY.Libsignal.TripleRatchet.ensureReceiverChain
        (bobInitSt a (DY.DiffieHellman.dhPk ikB) ikA keys spkSk msg.ratchetKey)
        msg.ratchetKey).run tr).2.val = tr := by
      sym_zeta_simp [DY.Libsignal.TripleRatchet.ensureReceiverChain_eq_recvChainFor]
      unfold DY.Libsignal.TripleRatchet.recvChainFor DY.Libsignal.TripleRatchet.findRecvChain
      dsimp only [bobInitSt, List.find?_nil]
      simp only [hlow, ↓reduceIte, DY.Traceful.run_failure]; exact ⟨trivial, trivial⟩
    rw [run_bind_snd] at hpt'; erw [hens0.1, hens0.2] at hpt'
    rw [receivedPlaintext_self] at hpt'; cases hpt'
  have hens := Runs.ensureReceiverChain_bobInitSt (tr := tr) (a := a) (ikB := DY.DiffieHellman.dhPk ikB)
    (ikA := ikA) (keys := keys) (sS := spkSk) hlow
  rw [run_bind_snd] at hpt'; erw [hens.1, hens.2] at hpt'; dsimp only at hpt'
  have hr0 : receivedPlaintext tr (tr.append (RndE 32)) = none := by
    rw [receivedPlaintext_append_of_proj (Nat.le_refl _) _ rfl, receivedPlaintext_self]
  rcases hcons : DY.Libsignal.TripleRatchet.consumeMessageKey
      (bobRatchetedChain keys msg.ratchetKey spkSk) msg.counter with _ | ⟨seed, c'⟩
  · rw [hcons, DY.Traceful.run_failure, hr0] at hpt'; cases hpt'
  rw [hcons] at hpt'; dsimp only at hpt'
  rcases hsp : DY.Spqr.spqrRecv (bobRatchetedSt a (DY.DiffieHellman.dhPk ikB) ikA keys spkSk
      msg.ratchetKey (randTerm tr.length 32)).spqr msg.pqRatchet spqrMsgIdx with _ | ⟨spqr', key⟩
  · rw [hsp, DY.Traceful.run_failure, hr0] at hpt'; cases hpt'
  rw [hsp] at hpt'; dsimp only at hpt'
  have hk0 : receivedPlaintext tr ((tr.append (RndE 32)).append (NetE key)) = none := by
    rw [receivedPlaintext_append_of_proj (by simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2]; omega)
      _ rfl, hr0]
  rw [run_bind_snd, DY.Network.sendMessage_eq_1, DY.appendEntry_eq_1, DY.Traceful.run_mk,
    run_bind_snd, Symbolic.Swarm.COMPOSED.CompTrace.receiveMessage_snd] at hpt'
  rcases hpq0 : ((DY.Network.receiveMessage pqIdx).run ((tr.append (RndE 32)).append (NetE key))).1 with _ | pqSalt
  · rw [hpq0, hk0] at hpt'; cases hpt'
  rw [hpq0] at hpt'; dsimp only at hpt'; rw [rpkT_receiveMessage_fst] at hpq0
  have hpqSalt := rpkT_at?_of_getMessageSentAt hpq0
  rw [run_bind_snd, Symbolic.Swarm.COMPOSED.CompTrace.verifyMacAndDecrypt_trace] at hpt'
  rcases hv0 : ((verifyMacAndDecrypt (bobRatchetedSt a (DY.DiffieHellman.dhPk ikB) ikA keys spkSk
      msg.ratchetKey (randTerm tr.length 32)) msg pqSalt seed).run
      ((tr.append (RndE 32)).append (NetE key))).1 with _ | m
  · rw [hv0, hk0] at hpt'; cases hpt'
  rw [hv0] at hpt'; dsimp only at hpt'
  obtain ⟨hmac, hdec⟩ := rpkT_verifyMacAndDecrypt_some hv0
  have hreg' : tr.at? regA = some (EvE (.IdentityRegistered a ikA vkA honest)) := by
    rwa [DY.Trace.EventLoggedAt_eq_1] at hreg
  rcases opkSk with _ | o
  · refine ⟨BobStartOk.mk ikB spkSk pqsk ikA vkA ek ct raw spqr' key seed pqSalt m none honest
      keys msg c' hik hspk hpq ?_ hreg' hek hct hcan hagree hmsg hparse hver hlow hcons hsp hpqSalt
      hmac hdec (fun _ h => by cases h)⟩
    rcases hopk with ⟨h1, _⟩ | ⟨_, _, _, h2, _⟩
    · rw [h1]; trivial
    · cases h2
  · rcases hu : PQXDH.opkUsedB ((tr.append (RndE 32)).append (NetE key)) b (DY.DiffieHellman.dhPk o) with _ | _
    · refine ⟨BobStartOk.mk ikB spkSk pqsk ikA vkA ek ct raw spqr' key seed pqSalt m (some o)
        honest keys msg c' hik hspk hpq ?_ hreg' hek hct hcan hagree hmsg hparse hver hlow hcons hsp
        hpqSalt hmac hdec (fun _ h => by cases h; exact hu)⟩
      rcases hopk with ⟨_, h2⟩ | ⟨_, _, h1, h2, h3⟩
      · cases h2
      · cases h2; rw [h1]; exact h3
    · exfalso; dsimp only [Option.map] at hpt'
      have hg1 : ((PQXDH.guardTrace fun t => !PQXDH.opkUsedB t b (DY.DiffieHellman.dhPk o)).run
          ((tr.append (RndE 32)).append (NetE key))).1 = none := by
        unfold PQXDH.guardTrace; simp [Traceful.run_mk, hu]
      have hg2 : ((PQXDH.guardTrace fun t => !PQXDH.opkUsedB t b (DY.DiffieHellman.dhPk o)).run
          ((tr.append (RndE 32)).append (NetE key))).2.val = (tr.append (RndE 32)).append (NetE key) := by
        unfold PQXDH.guardTrace; rw [Traceful.run_mk]
      rw [run_bind_snd, hg1, hg2] at hpt'; dsimp only at hpt'; rw [hk0] at hpt'; cases hpt'

/-! ## Block visibility inversion -/

private theorem rpkT_invisible_vis_nil :
    ∀ (δ : List Move) (tr : ExecTrace), MovesFrom InvisibleNoEffect tr δ → (runMoves δ tr).2 = []
  | [], _, _ => rfl
  | m :: δ, tr, ⟨⟨hv, _⟩, hδ⟩ => by
    rw [runMoves_cons_snd, hv, rpkT_invisible_vis_nil δ (m.next tr) hδ, List.nil_append]

private theorem rpkT_bobStart_noAccept {tr : ExecTrace} {b a : Participant}
    {kh : PQXDH.BobKeyHandles} {regA : Nat} {mh : PQXDH.PreKeyMsgHandles} {pqIdx : Nat}
    {spqrMsgIdx : UInt32} {shown : Nat}
    (hnone : receivedPlaintext tr ((Move.bobStart b a kh regA mh pqIdx spqrMsgIdx shown).next tr) = none)
    {v : VisEntry} (hv : v ∈ (Move.bobStart b a kh regA mh pqIdx spqrMsgIdx shown).vis tr) :
    v.kind ≠ .accept := by
  rw [xpl_vis_eq, List.mem_append] at hv
  rcases hv with hv | hv
  · have hv' := List.mem_of_mem_take hv
    simp only [bobVis, hnone, Option.map_none, Option.toList_none, List.append_nil,
      List.mem_cons, List.mem_map] at hv'
    rcases hv' with rfl | ⟨_, _, rfl⟩ <;> simp [rngEntry]
  · rw [xpl_exposures_kind hv]; simp

theorem rpkT_bobStart_shown_pos {interpretation : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {who : List Participant} {g : Ghost} {ms₀ pre post : List Move}
    {acc blk : List MachineEvent} {p a : Participant} {kh : PQXDH.BobKeyHandles} {regA : Nat}
    {mh : PQXDH.PreKeyMsgHandles} {pqIdx : Nat} {spqrMsgIdx : UInt32} {shown : Nat}
    (hB : XplBlock interpretation r S who g ms₀
      (pre ++ Move.bobStart p a kh regA mh pqIdx spqrMsgIdx shown :: post) acc blk) :
    1 ≤ shown := by
  obtain ⟨_, _, ⟨_, hanc0⟩, _, _⟩ := hB.run
  exact (xpl_movesAnchored_append_right (ms₀ ++ pre)
    (Move.bobStart p a kh regA mh pqIdx spqrMsgIdx shown :: post) (setupTrace r)
    (by simpa only [List.append_assoc] using hanc0.1)).1.1

/-- If `Move.bobStart` follows an `InvisibleNoEffect` prefix in an explanation of
`[.recv b, .rng d, .accept pt]`, it ran successfully (`BobStartOk`) and its visible entries match
the whole block. -/
theorem rpkT_bobStart_block {interpretation : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {who : List Participant} {g : Ghost} {ms₀ pre post : List Move}
    {acc : List MachineEvent} {b d pt : HwBytes} {p a : Participant} {kh : PQXDH.BobKeyHandles}
    {regA : Nat} {mh : PQXDH.PreKeyMsgHandles} {pqIdx : Nat} {spqrMsgIdx : UInt32} {shown : Nat}
    (hB : XplBlock interpretation r S who g ms₀
      (pre ++ Move.bobStart p a kh regA mh pqIdx spqrMsgIdx shown :: post) acc
      [.recv b, .rng d, .accept pt])
    (hpre : MovesFrom InvisibleNoEffect (runTraceMoves r ms₀) pre) :
    List.Forall₂ (EventMatchesEntry interpretation r S g) [.recv b, .rng d, .accept pt]
        ((Move.bobStart p a kh regA mh pqIdx spqrMsgIdx shown).vis (runTraceMoves r (ms₀ ++ pre))) ∧
      Nonempty (BobStartOk (runTraceMoves r (ms₀ ++ pre)) p a kh regA mh pqIdx spqrMsgIdx) := by
  let m := Move.bobStart p a kh regA mh pqIdx spqrMsgIdx shown
  have hne : m.vis (runTraceMoves r (ms₀ ++ pre)) ≠ [] := by
    obtain ⟨k, hk⟩ : ∃ k, shown = k + 1 := ⟨shown - 1, by have := rpkT_bobStart_shown_pos hB; omega⟩
    dsimp only [m]; rw [hk, xpl_vis_eq]; simp [xpl_ownVis, bobVis]
  have hF : List.Forall₂ (EventMatchesEntry interpretation r S g) [.recv b, .rng d, .accept pt]
      (m.vis (runTraceMoves r (ms₀ ++ pre))) := by
    obtain ⟨_, hs, ⟨_, hanc0⟩, _, _⟩ := hB.run
    have hanc' := xpl_movesAnchored_append_right (ms₀ ++ pre) (m :: post) (setupTrace r)
      (by simpa only [List.append_assoc] using hanc0.1)
    rw [← xpl_runTrace_eq] at hanc'
    have hm := hB.matched
    rw [b5_runMoves_append_snd, rpkT_invisible_vis_nil pre _ hpre, List.nil_append,
      ← runTrace_append r ms₀ pre] at hm
    have htail : ∀ e ∈ ([.recv b, .rng d, .accept pt] : List MachineEvent).tail,
        eventKind e ≠ .recv ∧ eventKind e ≠ .pt ∧ eventKind e ≠ .leak := by
      intro e he; simp only [List.tail_cons, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> intro h <;> cases h
    obtain ⟨pre', m', post', heq, hpre', ⟨_, _, hQ⟩, _⟩ := xpl_oneMove_aux (m :: post)
      (runTraceMoves r (ms₀ ++ pre)) _
      (xpl_movesFrom_of _ _ (fun x hx => hs x (by dsimp only [m] at hx; simp [hx])) hanc')
      hm (List.cons_ne_nil _ _) htail
    cases pre' with
    | nil => cases heq; simpa [runMoves] using hQ
    | cons _ _ => cases heq; exact absurd hpre'.1.1 hne
  refine ⟨hF, ?_⟩
  rcases hpt : receivedPlaintext (runTraceMoves r (ms₀ ++ pre)) (m.next (runTraceMoves r (ms₀ ++ pre)))
    with _ | pt'
  · exfalso
    rcases List.forall₂_cons_left_iff.mp hF with ⟨_, _, _, h2, heq1⟩
    rcases List.forall₂_cons_left_iff.mp h2 with ⟨_, _, _, h3, heq2⟩
    rcases List.forall₂_cons_left_iff.mp h3 with ⟨v, _, hev, _, heq3⟩
    exact rpkT_bobStart_noAccept hpt (by rw [heq1, heq2, heq3]; simp) (xpl_kind_of_matches hev)
  · exact rpkT_bobStart_inv hpt

/-! ## `BobDone` base-key tie -/

@[expose] def rpkT_bdKey (tr : ExecTrace) (i : Nat) : Option DY.Bytes :=
  match tr.getEventAt PQXDH.PQXDHEvent i with
  | some (.BobDone _ _ _ _ _ _ _ ek _ _) => some ek
  | _ => none

theorem rpkT_bobDoneBaseKeys_eq (tr : ExecTrace) :
    bobDoneBaseKeys tr = (List.range tr.length).filterMap (rpkT_bdKey tr) := rfl

theorem rpkT_bobDoneBaseKeys_append {E : Type} [DY.ExecTraceTypes.Has E] (tr : ExecTrace) (x : E) :
    bobDoneBaseKeys (tr.append x) =
      bobDoneBaseKeys tr ++ (rpkT_bdKey (tr.append x) tr.length).toList := by
  rw [rpkT_bobDoneBaseKeys_eq, rpkT_bobDoneBaseKeys_eq, length_append', List.range_succ,
    List.filterMap_append]
  congr 1
  exact List.filterMap_congr fun i hi => by
    unfold rpkT_bdKey; rw [getEventAt_append_lt _ tr x (List.mem_range.mp hi)]

theorem rpkT_bdKey_append_other {E : Type} [DY.ExecTraceTypes.Has E] (tr : ExecTrace) (x : E)
    (hx : (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj x : ExecTrace.Entry) :
      Option (DY.ProtocolEvent.ExecEntryT PQXDH.PQXDHEvent)) = none) :
    rpkT_bdKey (tr.append x) tr.length = none := by
  unfold rpkT_bdKey; simp only [DY.Trace.getEventAt_eq_1]; rw [at?_append_length, hx]

theorem rpkT_bobDoneBaseKeys_append_other {E : Type} [DY.ExecTraceTypes.Has E] (tr : ExecTrace) (x : E)
    (hx : (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj x : ExecTrace.Entry) :
      Option (DY.ProtocolEvent.ExecEntryT PQXDH.PQXDHEvent)) = none) :
    bobDoneBaseKeys (tr.append x) = bobDoneBaseKeys tr := by
  rw [rpkT_bobDoneBaseKeys_append, rpkT_bdKey_append_other tr x hx, Option.toList_none, List.append_nil]

theorem rpkT_bobDoneBaseKeys_append_pq (tr : ExecTrace) (ev : PQXDH.PQXDHEvent) :
    bobDoneBaseKeys (tr.append (EvE ev)) = bobDoneBaseKeys tr ++
      (match ev with | .BobDone _ _ _ _ _ _ _ ek _ _ => [ek] | _ => []) := by
  rw [rpkT_bobDoneBaseKeys_append]; congr 1
  unfold rpkT_bdKey; simp only [DY.Trace.getEventAt_eq_1]; rw [at?_append_self']
  cases ev <;> rfl

private theorem rpkT_logSkippedKeys_bobDoneBaseKeys (L : List DY.Bytes)
    (s : SessionInfo) (pk : DY.Bytes) (rIdx src : Nat) :
    ∀ (ck : DY.Bytes) (idx : UInt32) (k : Nat),
      Symbolic.Swarm.COMPOSED.CompTrace.Preserves (fun t => bobDoneBaseKeys t = L)
        (logSkippedKeys s pk rIdx src ck idx k)
  | _, _, 0 => Symbolic.Swarm.COMPOSED.CompTrace.Preserves.pure ()
  | ck, idx, k + 1 => by
    unfold logSkippedKeys
    refine Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind ?_ fun _ =>
      rpkT_logSkippedKeys_bobDoneBaseKeys L s pk rIdx src _ _ k
    intro t ht
    simp only [logEvent_eq_1, DY.appendEntry_eq_1, DY.Traceful.run_bind, DY.Traceful.run_mk,
      DY.Traceful.run_pure]
    rw [rpkT_bobDoneBaseKeys_append_other t _ rfl, ht]

theorem rpkT_bobDoneBaseKeys_bobStartTr (tr : ExecTrace) (b a : Participant)
    (o : PQXDH.BobHandshakeOut) (msg : TRSignalMsg)
    (c' : DY.Libsignal.TripleRatchet.RecvChain) (spqr' key seed pqSalt m : DY.Bytes) :
    bobDoneBaseKeys (bobStartTr tr b a o msg c' spqr' key seed pqSalt m) =
      bobDoneBaseKeys tr ++ [o.ek] := by
  have hpre : bobDoneBaseKeys (bobStartPreSkipTr tr b a o msg key) = bobDoneBaseKeys tr ++ [o.ek] := by
    unfold bobStartPreSkipTr; dsimp only
    repeat rw [rpkT_bobDoneBaseKeys_append_other _ _ rfl]
    rw [rpkT_bobDoneBaseKeys_append_pq]
    cases o.opk with
    | none => repeat rw [rpkT_bobDoneBaseKeys_append_other _ _ rfl]
    | some _ => rw [rpkT_bobDoneBaseKeys_append_pq]; (repeat rw [rpkT_bobDoneBaseKeys_append_other _ _ rfl]); rw [List.append_nil]
  unfold bobStartTr; dsimp only
  repeat rw [rpkT_bobDoneBaseKeys_append_other _ _ rfl]
  exact rpkT_logSkippedKeys_bobDoneBaseKeys _ _ _ _ _ _ _ _ _ hpre

theorem rpkT_getMessageSentAt_of_at? {tr : ExecTrace} {i : Nat} {x : DY.Bytes}
    (h : tr.at? i = some (NetE x)) : tr.getMessageSentAt i = some x := by
  simp only [DY.Trace.getMessageSentAt_eq_1]; rw [h]

theorem rpkT_bobStart_gamma {interpretation : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {tr : ExecTrace} {p a : Participant}
    {kh : PQXDH.BobKeyHandles} {regA : Nat} {mh : PQXDH.PreKeyMsgHandles} {pqIdx : Nat}
    {spqrMsgIdx : UInt32} {k : Nat} {b d pt : HwBytes}
    (w : BobStartOk tr p a kh regA mh pqIdx spqrMsgIdx)
    (hF : List.Forall₂ (EventMatchesEntry interpretation r S g) [.recv b, .rng d, .accept pt]
      ((Move.bobStart p a kh regA mh pqIdx spqrMsgIdx (k + 1)).vis tr))
    {q : Composed.Refinement.PreKeyFields} (hq : parsePreKeyWire b = some q) :
    ecKey (gamma interpretation S g w.ek) = q.baseKey.take 33 := by
  rw [xpl_vis_eq] at hF
  simp only [xpl_ownVis, bobVis, List.take_succ_cons, List.cons_append] at hF
  obtain ⟨⟨_, hrecv⟩, -⟩ := List.forall₂_cons.1 hF
  have hrec : received tr [mh.ek, mh.ct, mh.msg] = [w.ek, w.ct, w.raw] := by
    simp only [received, List.filterMap_cons, List.filterMap_nil,
      rpkT_getMessageSentAt_of_at? w.hek, rpkT_getMessageSentAt_of_at? w.hct,
      rpkT_getMessageSentAt_of_at? w.hmsg]
  change PreKeyRecvOpkMatches interpretation r S g b
    (received tr [mh.ek, mh.ct, mh.msg] ++ (bobOpkPk p kh tr).toList) at hrecv
  rw [hrec] at hrecv
  have hm : PreKeyRecvMatches interpretation r S g b [w.ek, w.ct, w.raw] := by
    rcases ho : bobOpkPk p kh tr with _ | o <;> rw [ho] at hrecv <;> exact hrecv.1
  obtain ⟨q', hq', hbk, -⟩ := hm; rw [hq] at hq'; cases hq'; exact hbk.symm

/-- Bob's `bobStart` move explaining the accepting block appends one `BobDone` base key `ek` whose
concretized compressed key matches `q.baseKey.take 33`. -/
theorem rpkT_tie_baseKey {interpretation : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {who : List Participant} {g : Ghost} {ms₀ pre post : List Move}
    {m : Move} {acc : List MachineEvent} {b d pt : HwBytes} {q : Composed.Refinement.PreKeyFields}
    (hq : parsePreKeyWire b = some q) (hB : XplBlock interpretation r S who g ms₀ (pre ++ m :: post) acc
      [.recv b, .rng d, .accept pt])
    (hpre : MovesFrom InvisibleNoEffect (runTraceMoves r ms₀) pre) (hbs : BobStartBy r.bob m) :
    ∃ ek, bobDoneBaseKeys (runTraceMoves r (ms₀ ++ pre ++ [m])) =
        bobDoneBaseKeys (runTraceMoves r (ms₀ ++ pre)) ++ [ek] ∧
      ecKey (gamma interpretation S g ek) = q.baseKey.take 33 := by
  cases m with
  | bobStart p a kh regA mh pqIdx spqrMsgIdx shown =>
    obtain ⟨hF, ⟨w⟩⟩ := rpkT_bobStart_block hB hpre
    obtain ⟨k, rfl⟩ : ∃ k, shown = k + 1 := ⟨shown - 1, by have := rpkT_bobStart_shown_pos hB; omega⟩
    exact ⟨w.ek, by rw [runTrace_snoc, w.next_eq]; exact rpkT_bobDoneBaseKeys_bobStartTr ..,
      rpkT_bobStart_gamma w hF hq⟩
  | _ => exact False.elim hbs

/-! ## Stored `TRState` snapshot at the end of `bobStartTr` -/

/-- Bob's stored `TRState` snapshot at the end of `bobStartTr`. -/
abbrev rpkR_finalSt {tr : ExecTrace} {b a : Participant} {kh : PQXDH.BobKeyHandles}
    {regA : Nat} {mh : PQXDH.PreKeyMsgHandles} {pqIdx : Nat} {spqrMsgIdx : UInt32}
    (w : BobStartOk tr b a kh regA mh pqIdx spqrMsgIdx) : TRState :=
  let st := bobRatchetedSt a w.out.ikB w.out.ikA w.out.keys w.out.spkSk w.msg.ratchetKey
    (randTerm tr.length 32)
  { st with recv := DY.Libsignal.TripleRatchet.setRecvChain st.recv w.c', spqr := w.spqr' }

theorem rpkR_bobStartTr_last {tr : ExecTrace} {b a : Participant} {kh : PQXDH.BobKeyHandles}
    {regA : Nat} {mh : PQXDH.PreKeyMsgHandles} {pqIdx : Nat} {spqrMsgIdx : UInt32}
    (w : BobStartOk tr b a kh regA mh pqIdx spqrMsgIdx) :
    ∃ tr₀ : ExecTrace, bobStartTr tr b a w.out w.msg w.c' w.spqr' w.key w.seed w.pqSalt w.m =
        tr₀.append (Symbolic.Swarm.COMPOSED.CompTrace.TRStE b (rpkR_finalSt w)) :=
  ⟨_, rfl⟩

private theorem rpkBH_at?_stEntry_preSkip (tr : ExecTrace) (b a : Participant)
    (o : PQXDH.BobHandshakeOut) (msg : TRSignalMsg) (key : DY.Bytes) (i : Nat) :
    ((bobStartPreSkipTr tr b a o msg key).at? i :
      Option Symbolic.Swarm.COMPOSED.CompTrace.TRStEntry) =
      (tr.at? i : Option Symbolic.Swarm.COMPOSED.CompTrace.TRStEntry) := by
  unfold bobStartPreSkipTr; dsimp only
  cases o.opk <;> dsimp only <;> repeat rw [TR.RecvDec.at?_append_non_entry _ _ rfl]

/-- Every `TRStateStoredAt` in `bobStartTr` either comes from `tr` at index `< tr.length` or is the
final snapshot `rpkR_finalSt w`. -/
theorem rpkBH_trStateStoredAt_bobStartTr {tr : ExecTrace} {b a : Participant}
    {kh : PQXDH.BobKeyHandles} {regA : Nat} {mh : PQXDH.PreKeyMsgHandles}
    {pqIdx : Nat} {spqrMsgIdx : UInt32} (w : BobStartOk tr b a kh regA mh pqIdx spqrMsgIdx)
    {p : Participant} {st : TRState} {i : Nat} (hst : TRStateStoredAt p st i
      (bobStartTr tr b a w.out w.msg w.c' w.spqr' w.key w.seed w.pqSalt w.m)) :
    (i < tr.length ∧ TRStateStoredAt p st i tr) ∨
      (i = (bobStartPreSkipTr tr b a w.out w.msg w.key).length +
          (w.msg.counter.toNat - (bobRatchetedChain w.out.keys w.msg.ratchetKey w.out.spkSk).index.toNat) + 2 ∧
        p = b ∧ st = rpkR_finalSt w) := by
  let c := bobRatchetedChain w.out.keys w.msg.ratchetKey w.out.spkSk
  let st_r := bobRatchetedSt a w.out.ikB w.out.ikA w.out.keys w.out.spkSk w.msg.ratchetKey
    (randTerm tr.length 32)
  let tr_hs := bobStartPreSkipTr tr b a w.out w.msg w.key
  let skipped := w.msg.counter.toNat - c.index.toNat
  let childIdx := tr_hs.length + skipped + 2
  let tr_skip := TR.RecvDec.logSkippedKeysTr (st_r.sessionInfo b) w.msg.ratchetKey
    c.rIdx childIdx c.chainKey c.index skipped tr_hs
  let tr_recv := tr_skip.append (Symbolic.Swarm.COMPOSED.CompTrace.TREvE
    (.Received b st_r.peer w.msg.ratchetKey w.msg.counter w.m))
  let tr_mk := tr_recv.append (Symbolic.Swarm.COMPOSED.CompTrace.TREvE
    (.MessageKey (st_r.sessionInfo b) .receiver w.seed w.pqSalt w.msg.counter c.rIdx childIdx))
  have hskip_eq := (TR.RecvDec.logSkippedKeys_run (st_r.sessionInfo b) w.msg.ratchetKey
    c.rIdx childIdx c.chainKey c.index skipped tr_hs).2
  have hlen_mk : tr_mk.length = childIdx := by
    have := TR.RecvDec.logSkippedKeysTr_length (st_r.sessionInfo b) w.msg.ratchetKey
      c.rIdx childIdx c.chainKey c.index skipped tr_hs
    dsimp only [tr_mk, tr_recv, tr_skip]
    simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2]; omega
  unfold bobStartTr at hst; dsimp only at hst; rw [hskip_eq] at hst
  change ((tr_mk.append (Symbolic.Swarm.COMPOSED.CompTrace.TRStE b (rpkR_finalSt w))).at? i :
    Option Symbolic.Swarm.COMPOSED.CompTrace.TRStEntry) = some ⟨⟨p, st⟩⟩ at hst
  by_cases hlt : i < tr_mk.length
  · left
    rw [_root_.Symbolic.Proofs.Swarm.SharedLowHelpers.at?_append_of_lt tr_mk _ hlt] at hst
    dsimp only [tr_mk, tr_recv] at hst
    rw [TR.RecvDec.at?_append_non_entry _ _ rfl, TR.RecvDec.at?_append_non_entry _ _ rfl,
      TR.RecvDec.at?_stEntry_logSkippedKeysTr, rpkBH_at?_stEntry_preSkip] at hst
    have hi_tr : i < tr.length := by
      have := DY.Trace.at?_eq_some_implies_length_le
        (EntryT := Symbolic.Swarm.COMPOSED.CompTrace.TRStEntry) tr i
      rwa [hst] at this
    exact ⟨hi_tr, hst⟩
  · by_cases heq : i = tr_mk.length
    · right
      rw [heq, DY.Trace.at?_append] at hst
      injection hst with h1; injection h1 with h2; injection h2 with hp hst_eq
      exact ⟨heq.trans hlen_mk, hp.symm, hst_eq.symm⟩
    · rw [TR.RecvDec.at?_eq_none_of_le _
        (by simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2]; omega)] at hst
      cases hst

end Symbolic.Swarm.CREF
