/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.CREF.TR.RecvDecStepSkippedG1LeavesPure -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.G1.HonestSpineRkCore -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.RelPure -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Xpl.StepsMix -- proof-setup: allow-public-import
import DY.Trace.Basic
import DY.Trace.Monad
import DY.Trace.Manipulation
import DY.Actions.Network
import DY.Actions.PersistentLocalState
import DY.Actions.PersistentGlobalState
import DY.Actions.ProtocolEvent
import Symbolic.Proofs.Swarm.COMPOSED.CompInv
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.AcceptNewRecTieSeedEqPure
import Symbolic.Proofs.Swarm.CREF.ModelBridge
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.Swarm.CREF.TR.G1.CanonLocal
import Symbolic.Proofs.Swarm.CREF.TR.G1.HonestSkelLocal
import Symbolic.Proofs.Swarm.CREF.TR.G1.HonestSpineRk
import Symbolic.Proofs.Swarm.CREF.TR.Leaks -- shake: keep
import Symbolic.Proofs.Swarm.CREF.TR.PQGamma -- shake: keep
import Symbolic.Proofs.Swarm.CREF.TR.PQModelRunNil -- shake: keep
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Monad
import DyLeanLemmas.DY.Trace.Manipulation
import DyLeanLemmas.DY.Actions.Network
import DyLeanLemmas.DY.Actions.PersistentLocalState
import DyLeanLemmas.DY.Actions.PersistentGlobalState
import DyLeanLemmas.DY.Actions.ProtocolEvent

/-!
# DH-Ratchet Single-Explanation Receive Step Helpers

Proves pure helper lemmas for the DH-ratchet whisper receive branch at a fixed explanation.
-/

public section

cref_hide_foreign_instances
set_option autoImplicit false

namespace Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure
open Symbolic.Swarm.CREF.TR hiding at?_append_of_lt gamma_concat gamma_dhPk getLocalState_fst
  leValue_leBytes length_leBytes newRandoms_append_rnd p25519_lt p25519_pos runMoves_append
  runTrace_append runTrace_snoc runVis_append runVis_snoc run_bind_fst run_bind_snd uOf_leBytes uOf_lt
open Symbolic.Swarm.CREF.CliPure.TR.RecvDecStep hiding SpqrSem StEntry TREntry
open DY.Libsignal.Composed (ComposedEvent)
open DY.Libsignal.Composed.Refinement (isAliceDone)
open DY.Libsignal.PQXDH (PQXDHEvent PQXDHState)
open DY.PersistentLocalState (LocalState)
open DY.ProtocolEvent (logEvent_eq_1)
open Symbolic.Swarm.COMPOSED.CompInv (AliceSlot)
open Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepPure (purePinCoins)
open Symbolic.Swarm.CREF.TR.G1.SpineIkm (DhHole)
open Symbolic.Swarm.TRREF.GrowthRecordPure (pureSpqr)

cref_open
cref_open_tr
open DY DY.Comparse DY.Literal DY.Libsignal
open DY.Libsignal.TripleRatchet (RecvChain findRecvChain consumeMessageKey kdfCk maxForwardJumps
  computeMac messageVersion x25519LowOrder)
open DY.Libsignal.TripleRatchet
open DY.Libsignal.TripleRatchet.Refinement (wireWhisperTag)
open DY.Libsignal.HwEvents DY.Libsignal.Rust
open CryptoGames CryptoGames.HMAC CryptoGames.HKDF
open CryptoGames.LibsignalSession CryptoGames.LibsignalSessionApi
open CryptoVerification
open CryptoVerification.LibsignalTripleRatchet CryptoVerification.LibsignalProtoCodec
open CryptoVerification.E2E CryptoVerification.E2E.InMem CryptoVerification.E2E.Record
open CryptoVerification.E2E.Bin (Role evalOpen inMemAnswers)
open CryptoVerification.E2E.Pqxdh.WireEntries.SymP3 (RecvWireGhost)
open CryptoProofLib.Refinement (ExternInterpretation)
open Proofs.libsignal.RngG
open Proofs.libsignal.Hooks2 (cryptoOf')
open Proofs.libsignal.SR (messageDecryptSignalW)
open Proofs.libsignal.RngG.R3 Proofs.libsignal.RngG.CliPure.R3 Symbolic.Swarm.CREF
  Symbolic.Swarm.CREF.CliPure Symbolic.Swarm.CREF.CliPureRcv Symbolic.Swarm.CREF.CliPure.TR
  Symbolic.Swarm.CREF.CliPureRcv.TR
open Symbolic.Swarm.CREF.TR.RecvDec (trDhRatchetState at?_append_of_lt getMessageSentAt_attackerSend
  getLocalState_attackerSend matchedPrefix_attackerSend matchedPrefix_step_decrypt_ratchet)
open Symbolic.Swarm.CREF.TR.FreshSigma hiding TREntry StEntry
open Symbolic.Swarm.TRREF.SpqrSemOf (spqrModelOf)

theorem matchedPrefix_decrypt_ratchet_two_attackerSend_at
    {interpretation : ExternInterpretation} {r₀ : ProtocolSetup} {S : SpqrSem}
    {who : List Participant} {g' : Ghost} {ms₁ : List Move} {evs acc : List MachineEvent}
    {p : Participant} {stateIdx : Nat} {spqrMsgIdx : UInt32} {st : TRState} {c' : RecvChain}
    {t seed key pqSalt ptTerm spqr' : DY.Bytes} {msg : TRSignalMsg} {body rngBytes outPt : HwBytes}
    (hmp : MatchedPrefix interpretation r₀ S who g' ms₁ (acc ++ evs))
    (hpqSalt_kn : pqSalt.AttackerKnows (runTraceMoves r₀ ms₁))
    (ht_kn : t.AttackerKnows (runTraceMoves r₀ ms₁))
    (hcur : isCurrentSnapshot (runTraceMoves r₀ ms₁) stateIdx = true)
    (hst : ((PersistentLocalState.getLocalState p stateIdx : Traceful TRState).run
      (runTraceMoves r₀ ms₁)).1 = some st)
    (hparse : parseTrSignalMsg t = some msg) (hver : msg.version = messageVersion)
    (hfind : findRecvChain st.recv msg.ratchetKey = none)
    (hlow : x25519LowOrder msg.ratchetKey = false)
    (hcons : consumeMessageKey
      (trDhRatchetState st msg.ratchetKey ((runTraceMoves r₀ ms₁).length + 2)).2 msg.counter =
        some (seed, c'))
    (hspqr : Spqr.spqrRecv
      (trDhRatchetState st msg.ratchetKey ((runTraceMoves r₀ ms₁).length + 2)).1.spqr
      msg.pqRatchet spqrMsgIdx = some (spqr', key))
    (hmac_eq : msg.mac = computeMac (trMsgKeys pqSalt seed).macKey
      (trDhRatchetState st msg.ratchetKey ((runTraceMoves r₀ ms₁).length + 2)).1.peerIk
      (trDhRatchetState st msg.ratchetKey ((runTraceMoves r₀ ms₁).length + 2)).1.myIk msg.wire)
    (hdec : DY.SymEnc.symDec (trMsgKeys pqSalt seed).cipherKey (trMsgKeys pqSalt seed).iv
      msg.ciphertext = some ptTerm)
    (ht_gam : gamma interpretation S g' t = body)
    (hrng_gam : gamma interpretation S g' (randTerm ((runTraceMoves r₀ ms₁).length + 2) 32) = rngBytes)
    (hpt_gam : gamma interpretation S g' ptTerm = outPt)
    (hwho : who[callCount (runVis r₀ ms₁)]? = some p)
    (ht_rep : t ∈ recvRepresentations interpretation r₀ S g' ms₁ body) :
    MatchedPrefix interpretation r₀ S who g' (ms₁ ++ [.attackerSend pqSalt, .attackerSend t,
        .decrypt p stateIdx ((runTraceMoves r₀ ms₁).length + 1) (runTraceMoves r₀ ms₁).length spqrMsgIdx false])
      (acc ++ (evs ++ [.recv (wireWhisperTag :: body)] ++ [.rng rngBytes] ++ [.accept outPt])) := by
  let tr₀ := runTraceMoves r₀ ms₁
  let ms_a1 := ms₁ ++ [Move.attackerSend pqSalt]
  let ms_a2 := ms_a1 ++ [Move.attackerSend t]
  have htr_a1 : runTraceMoves r₀ ms_a1 = tr₀.append (⟨pqSalt⟩ : Network.ExecEntryT) := by
    rw [runTrace_snoc]
    simp only [Move.next, Move.act, DY.Network.sendMessage_eq_1, DY.appendEntry_eq_1,
      DY.Traceful.mk_eq_1, DY.Traceful.run_eq_1]; rfl
  have htr_a2 : runTraceMoves r₀ ms_a2 =
      (tr₀.append (⟨pqSalt⟩ : Network.ExecEntryT)).append (⟨t⟩ : Network.ExecEntryT) := by
    rw [runTrace_snoc, htr_a1]
    simp only [Move.next, Move.act, DY.Network.sendMessage_eq_1, DY.appendEntry_eq_1,
      DY.Traceful.mk_eq_1, DY.Traceful.run_eq_1]; rfl
  have hlen_a2 : (runTraceMoves r₀ ms_a2).length = tr₀.length + 2 := by
    rw [htr_a2]; simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2, Nat.add_assoc]
  have ht_kn1 : t.AttackerKnows (runTraceMoves r₀ ms_a1) := by
    rw [htr_a1]; exact DY.Bytes.AttackerKnows_le _ _ _ (Trace.append_le tr₀ _) ht_kn
  have hmp2 := matchedPrefix_attackerSend (matchedPrefix_attackerSend hmp hpqSalt_kn) ht_kn1
  have hwho2 : who[callCount (runVis r₀ ms_a2)]? = some p := by
    have hv : runVis r₀ ms_a2 = runVis r₀ ms₁ := by
      change runVis r₀ ((ms₁ ++ [Move.attackerSend pqSalt]) ++ [Move.attackerSend t]) = runVis r₀ ms₁
      rw [runVis_snoc, vis_attackerSend_nil, List.append_nil,
          runVis_snoc, vis_attackerSend_nil, List.append_nil]
    rwa [hv]
  have ht_kn2 : t.AttackerKnows (runTraceMoves r₀ ms_a2) := by
    rw [htr_a2]; exact DY.Bytes.AttackerKnows_le _ _ _ (Trace.append_le _ _) (by rwa [← htr_a1])
  have ht_rep2 : t ∈ recvRepresentations interpretation r₀ S g' ms_a2 body :=
    ⟨ht_kn2, ht_rep.2⟩
  have hcur2 : isCurrentSnapshot (runTraceMoves r₀ ms_a2) stateIdx = true := by
    rw [htr_a2, isCurrentSnapshot_append_non_st _ _ rfl, isCurrentSnapshot_append_non_st _ _ rfl]
    exact hcur
  have hst2 : ((PersistentLocalState.getLocalState p stateIdx : Traceful TRState).run
      (runTraceMoves r₀ ms_a2)).1 = some st := by
    rw [runTrace_snoc, getLocalState_attackerSend, runTrace_snoc, getLocalState_attackerSend]
    exact hst
  have hmsg2 : (runTraceMoves r₀ ms_a2).getMessageSentAt (tr₀.length + 1) = some t := by
    have hl1 : tr₀.length + 1 = (tr₀.append (⟨pqSalt⟩ : Network.ExecEntryT)).length := by
      simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2]
    rw [runTrace_snoc, htr_a1, hl1]; exact getMessageSentAt_attackerSend _ t
  have hpqSalt2 : ((((runTraceMoves r₀ ms_a2).append (⟨32⟩ : DY.Random.ExecEntryT)).append
      (⟨key⟩ : Network.ExecEntryT)).at? tr₀.length : Option Network.ExecEntryT) = some ⟨pqSalt⟩ := by
    rw [htr_a2]
    repeat rw [RecvDec.at?_append_of_lt _ _
      (by simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2]; omega)]
    exact Trace.at?_append tr₀ (⟨pqSalt⟩ : Network.ExecEntryT)
  have hstep := matchedPrefix_step_decrypt_ratchet hmp2 hcur2 hst2 hmsg2 hparse hver hfind hlow
    (hlen_a2.symm ▸ hcons) (hlen_a2.symm ▸ hspqr) hpqSalt2 (hlen_a2.symm ▸ hmac_eq) hdec ht_gam
    (hlen_a2.symm ▸ hrng_gam) hpt_gam hwho2 ht_rep2
  simpa only [ms_a2, ms_a1, List.append_assoc, List.cons_append, List.nil_append] using hstep

theorem evalRecvWireWithCoinsW_ratchetDH_inv_at
    (interpretation : ExternInterpretation) (body rngBytes : HwBytes) (r : StateAndMessage)
    (g_rw : RecvWireGhost) (m : SignalMessage) (newPqrState : HwBytes) (pqrKey : HKDF.Salt)
    (hwire : g_rw.wireBytes = wireWhisperTag :: body)
    (htry : SignalMessage.tryFrom protoSignalCodec body = .ok m)
    (hrc_none : ∀ rc ∈ g_rw.sess.state.receiverChains, rc.senderRatchetKey ≠ m.senderRatchetKey)
    (hrecv_spqr : (spqrModelOf interpretation).recv
      g_rw.sess.state.pqRatchetState m.pqRatchet = .ok (newPqrState, pqrKey))
    (heval : PureRecvEval.pureEvalRecvWireWithCoinsW (cryptoOf' interpretation)
      (Proofs.libsignal.SR.interpW interpretation) (spqrModelOf interpretation) g_rw
      (purePinCoins (some rngBytes)) = some (r.state, r.message)) :
    ∃ (role : Role) (remIk : IdentityKey) (ck ck_adv ck_next : ChainKey)
      (r1 r_adv r2 : RatchetState) (mkGen : MessageKeyGenerator) (st' : SessionState HwBytes),
      Role.ofWho g_rw.who = some role ∧ g_rw.sess.state.version.toNat = m.messageVersion.toNat ∧
      g_rw.sess.state.remoteIdentity = some remIk ∧
      (ratchetStateOf g_rw.sess.state).findReceiverChainKey m.senderRatchetKey = .ok none ∧
      Mut.exec (RatchetState.dhRatchetStep (cryptoOf' interpretation) m.senderRatchetKey
        (purePinCoins (some rngBytes))) (ratchetStateOf g_rw.sess.state) = (.ok ck, r1) ∧
      ¬ (m.counter < ck.index) ∧ (m.counter - ck.index).toNat ≤ r1.maxForwardJumps ∧
      Mut.exec (RatchetState.advanceChain (cryptoOf' interpretation).F m.senderRatchetKey m.counter
        (m.counter - ck.index).toNat ck) r1 = (.ok ck_adv, r_adv) ∧
      ck_adv.nextChainKey (cryptoOf' interpretation).F = .ok ck_next ∧
      Mut.exec (RatchetState.setReceiverChainKey m.senderRatchetKey ck_next) r_adv = (.ok (), r2) ∧
      mkGen = ck_adv.messageKeys (cryptoOf' interpretation).F ∧
      m.verifyMacWithAddresses (cryptoOf' interpretation).F
        (PureRecvEval.pureSerializeRole role.peer role) remIk g_rw.sess.state.localIdentity
        (mkGen.generateKeys (cryptoOf' interpretation).F pqrKey).macKey = true ∧
      (Proofs.libsignal.SR.interpW interpretation).dec
        (mkGen.generateKeys (cryptoOf' interpretation).F pqrKey).cipherKey
        (mkGen.generateKeys (cryptoOf' interpretation).F pqrKey).iv m.ciphertext = some r.message ∧
      st' = { g_rw.sess.state with
        rootKey := r2.rootKey, previousCounter := r2.previousCounter, senderChain := r2.senderChain,
        receiverChains := r2.receiverChains, pqRatchetState := newPqrState, pendingPreKey := false } ∧
      r.state = encodeRecord
        ⟨some { g_rw.sess with state := st', pendingPreKey := none, pendingKyberPreKey := none }⟩ := by
  unfold PureRecvEval.pureEvalRecvWireWithCoinsW at heval
  rw [hwire] at heval; simp only [wireWhisperTag] at heval; rw [htry] at heval; dsimp only at heval
  rcases hrole : Role.ofWho g_rw.who with _ | role; · simp [evalOpen, hrole] at heval
  rw [show evalOpen g_rw.who g_rw.sess = some (role, g_rw.sess) by simp [evalOpen, hrole]] at heval
  dsimp only at heval
  rcases hres : messageDecryptSignalW (cryptoOf' interpretation)
      (Proofs.libsignal.SR.interpW interpretation) (pureSpqr (spqrModelOf interpretation))
      PureRecvEval.pureSerializeRole (inMemAnswers g_rw.sess) m role.peer role
      (purePinCoins (some rngBytes)) with ⟨res, calls⟩
  rw [hres] at heval; dsimp only at heval; rcases res with _ | ptB; · simp at heval
  simp only [Option.some.injEq, Prod.mk.injEq] at heval; obtain ⟨hst_enc, rfl⟩ := heval
  obtain ⟨st', hdec, _, hstore⟩ := PureRecvEval.storedSession_of_decryptOk
    (cryptoOf' interpretation) (Proofs.libsignal.SR.interpW interpretation)
    (pureSpqr (spqrModelOf interpretation)) PureRecvEval.pureSerializeRole m
    role.peer role (purePinCoins (some rngBytes)) g_rw.sess r.message (by rw [hres])
  have hcalls2 : (messageDecryptSignalW (cryptoOf' interpretation)
      (Proofs.libsignal.SR.interpW interpretation) (pureSpqr (spqrModelOf interpretation))
      PureRecvEval.pureSerializeRole (inMemAnswers g_rw.sess) m role.peer role
      (purePinCoins (some rngBytes))).2 = calls := by rw [hres]
  rw [hcalls2] at hstore
  obtain ⟨remIk, r2, mkGen, _, _, hVer, hRem, hSpqr', hDec, hSt', hBr⟩ := decryptW_ok_branch hdec
  have hspqr_eq : (pureSpqr (spqrModelOf interpretation)).recv
      g_rw.sess.state.pqRatchetState m.pqRatchet =
      (spqrModelOf interpretation).recv g_rw.sess.state.pqRatchetState m.pqRatchet := rfl
  rw [hspqr_eq, hrecv_spqr] at hSpqr'
  simp only [Except.ok.injEq, Prod.mk.injEq] at hSpqr'; obtain ⟨rfl, rfl⟩ := hSpqr'
  cases hBr with
  | skipped _ hFind | existing _ _ _ _ hFind =>
    obtain ⟨_, rc', _, hrc', hsrk', _⟩ := findReceiverChainKey_ok_some _ _ _ hFind
    exact absurd hsrk' (hrc_none rc' (List.mem_of_getElem? hrc'))
  | ratchet ck ck_adv ck_next r1 r_adv hFind hDh hNotLt hJump hAdv hNext hSet hMkGen hMac =>
    exact ⟨role, remIk, ck, ck_adv, ck_next, r1, r_adv, r2, mkGen, st',
      rfl, hVer, hRem, hFind, hDh, hNotLt, hJump, hAdv, hNext, hSet, hMkGen, hMac, hDec, hSt',
      by rw [← hst_enc, hstore]⟩

theorem gamma_randTerm32_at (interpretation : ExternInterpretation)
    (S : OpaqueSymbolSemantics) (g : Ghost) (idx : Nat) :
    gamma interpretation S g (randTerm idx 32) = g.σ idx 32 :=
  Symbolic.Swarm.CREF.TR.gamma_rand interpretation S g idx 32

theorem honestSkelUniq_of_reachable_compat
    (interpretation : ExternInterpretation) (r : ProtocolSetup) (S : OpaqueSymbolSemantics)
    (g : Ghost) (ms : List Move) (hreach : (runTraceMoves r ms).Reachable reachability)
    (hσ32 : ∀ t, AliceSlot (runTraceMoves r ms) t → (g.σ (t + 1) 32).length = 32)
    {st_s st₀ : TRState} (hst_s : st_s ∈ availableStates r (runTraceMoves r ms))
    (hst₀ : st₀ ∈ availableStates r (runTraceMoves r ms))
    {msg₀ : TRSignalMsg} {mkSeed : DY.Bytes} (hseed : recvSeed st₀ msg₀ = some mkSeed)
    (hshape : (gamma' interpretation S g (kdfCk st_s.cks).2).shape =
      (gamma' interpretation S g mkSeed).shape) :
    (kdfCk st_s.cks).2 = mkSeed := by
  have hKem32 : Symbolic.Swarm.CREF.TR.G1.Spine.AliceKemLen32 interpretation S g
      (runTraceMoves r ms) := by
    intro t a b ikA ikB spk pqpk opk ek ct keys hev
    have hinv := Symbolic.Swarm.COMPOSED.CompInv.spqrInv_of_reachable _ hreach
    obtain ⟨t', _, htEq, hSlot, _⟩ := hinv.aliceDone a b ikA ikB spk pqpk opk ek ct keys (t + 5) hev
    have ht : t' = t := by omega
    rw [ht] at hSlot; rw [gamma_randTerm32_at]; exact hσ32 t hSlot
  exact Symbolic.Swarm.CREF.TR.G1.SkelLocal.seed_eq_of_holes interpretation r S g ms
    hst_s hst₀ hseed
    (fun d₁ d₂ hP hd₁ _ _ =>
      Symbolic.Swarm.CREF.TR.G1.Spine.hdh_of_spineRk interpretation S g
        (Symbolic.Swarm.CREF.TR.G1.Spine.ikAt_spkAt_false _)
        (Symbolic.Swarm.CREF.TR.G1.Spine.ekAt_ikAt_false _)
        (Symbolic.Swarm.CREF.TR.G1.Spine.ekAt_spkAt_false _)
        (Symbolic.Swarm.CREF.TR.G1.Spine.ekAt_opkAt_false _)
        (fun _ _ h => Symbolic.Swarm.CREF.TR.G1.Spine.loggedIkmRk_roleHoles h)
        rfl (Symbolic.Swarm.CREF.TR.G1.Spine.spineRk_send_runTrace hst_s)
        (Symbolic.Swarm.CREF.TR.G1.Spine.spineRk_recvSeed_runTrace hst₀ hseed)
        hshape d₁ d₂ hP hd₁)
    (Symbolic.Swarm.CREF.TR.G1.Spine.kemCanonPeel_of_aliceKemLen32 interpretation S g
      hreach hKem32 _ _)
    hshape

section AliceCoinsLen32
open Symbolic.Swarm.CREF.XplSteps

@[expose] def NoAliceDoneFrom (n : Nat) (t : ExecTrace) : Prop :=
  ∀ i ev, n ≤ i → t.getEventAt PQXDHEvent i = some ev → isAliceDone ev = false

@[expose] def NoAliceDone {α : Type} (x : Traceful α) : Prop :=
  ∀ tr, NoAliceDoneFrom tr.length (x.run tr).2.val

theorem noAliceDone_of_quiet {α : Type} {x : Traceful α} (hx : XQuiet x) : NoAliceDone x := by
  intro tr i ev hi hev
  have hnone := (hx tr i hi).2.1
  simp only [DY.Trace.getEventAt_eq_1] at hev; rw [hnone] at hev; cases hev

theorem noAliceDone_bind {α β : Type} {x : Traceful α} {f : α → Traceful β}
    (hx : NoAliceDone x) (hf : ∀ a, NoAliceDone (f a)) : NoAliceDone (x >>= f) := by
  intro tr; rw [xrun_bind_snd]; split
  · intro i ev hi hev
    by_cases hlt : i < (x.run tr).2.val.length
    · refine hx tr i ev hi ?_
      simp only [DY.Trace.getEventAt_eq_1] at hev ⊢
      rwa [← xat?_le_eq (xrun_le _ _) hlt]
    · exact hf _ _ i ev (by omega) hev
  · exact hx tr

theorem noAliceDone_append {E : Type} [ExecTraceTypes.Has E] (tr : ExecTrace) (e : E)
    (h : ∀ x : DY.ProtocolEvent.ExecEntryT PQXDHEvent,
      ((tr.append e).at? tr.length : Option (DY.ProtocolEvent.ExecEntryT PQXDHEvent)) = some x →
      isAliceDone x.ev = false) :
    NoAliceDoneFrom tr.length (tr.append e) := by
  intro i ev hi hev
  rcases Nat.lt_or_ge tr.length i with hgt | hle
  · have hn := (xnone_of_ge (t := tr.append e) (i := i)
      (by simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2]; omega)).2.1
    simp only [DY.Trace.getEventAt_eq_1] at hev; rw [hn] at hev; cases hev
  · obtain rfl : i = tr.length := by omega
    simp only [DY.Trace.getEventAt_eq_1] at hev
    rcases hx : ((tr.append e).at? tr.length : Option (DY.ProtocolEvent.ExecEntryT PQXDHEvent)) with _ | x
    · rw [hx] at hev; cases hev
    · rw [hx] at hev; injection hev with hev_eq; subst hev_eq; exact h x hx

theorem NoAliceDoneFrom.elim {n : Nat} {t : ExecTrace} (h : NoAliceDoneFrom n t)
    {i : Nat} {ev : PQXDHEvent} (hi : n ≤ i) (hev : t.getEventAt PQXDHEvent i = some ev) :
    isAliceDone ev = false :=
  h i ev hi hev

attribute [irreducible] NoAliceDoneFrom

theorem noAliceDone_logEvent_pq (ev : PQXDHEvent) (h : isAliceDone ev = false) :
    NoAliceDone (DY.ProtocolEvent.logEvent ev : Traceful Unit) := fun tr => by
  simp only [logEvent_eq_1, DY.appendEntry_eq_1, DY.Traceful.mk_eq_1, DY.Traceful.run_eq_1]
  refine noAliceDone_append tr (⟨ev⟩ : DY.ProtocolEvent.ExecEntryT PQXDHEvent) fun x hx => ?_
  rw [DY.Trace.at?_append] at hx; injection hx with hx'; cases hx'; exact h

private theorem noAliceDone_append_nonPQ {E : Type} [ExecTraceTypes.Has E] (tr : ExecTrace) (e : E)
    (hnone : (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) :
      Option (DY.ProtocolEvent.ExecEntryT PQXDHEvent)) = none := by rfl) :
    NoAliceDoneFrom tr.length (tr.append e) :=
  noAliceDone_append tr e fun _ hx => by
    have hlt : tr.length < (tr.append e).length := by
      simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2]; omega
    simp only [DY.Trace.at?, hlt, ↓reduceDIte, xtrace_append_at_length, hnone] at hx; cases hx

theorem noAliceDone_logEvent_tr (ev : TREvent) :
    NoAliceDone (DY.ProtocolEvent.logEvent ev : Traceful Unit) := fun tr => by
  simp only [logEvent_eq_1, DY.appendEntry_eq_1, DY.Traceful.mk_eq_1, DY.Traceful.run_eq_1]
  exact noAliceDone_append_nonPQ tr (⟨ev⟩ : DY.ProtocolEvent.ExecEntryT TREvent)

theorem noAliceDone_logEvent_c (ev : ComposedEvent) :
    NoAliceDone (DY.ProtocolEvent.logEvent ev : Traceful Unit) := fun tr => by
  simp only [logEvent_eq_1, DY.appendEntry_eq_1, DY.Traceful.mk_eq_1, DY.Traceful.run_eq_1]
  exact noAliceDone_append_nonPQ tr (⟨ev⟩ : DY.ProtocolEvent.ExecEntryT ComposedEvent)

theorem noAliceDone_storeTR (p : Participant) (st : TRState) :
    NoAliceDone (DY.PersistentLocalState.storeLocalState p st) := fun tr => by
  simp only [DY.PersistentLocalState.storeLocalState_eq_1,
    DY.PersistentGlobalState.storeGlobalState_eq_1, DY.appendEntry_eq_1, DY.Traceful.run_mk]
  exact noAliceDone_append_nonPQ tr
    (⟨⟨p, st⟩⟩ : DY.PersistentGlobalState.State.ExecEntryT (LocalState TRState))

theorem noAliceDone_storePQ (p : Participant) (st : PQXDHState) :
    NoAliceDone (DY.PersistentLocalState.storeLocalState p st) := fun tr => by
  simp only [DY.PersistentLocalState.storeLocalState_eq_1,
    DY.PersistentGlobalState.storeGlobalState_eq_1, DY.appendEntry_eq_1, DY.Traceful.run_mk]
  exact noAliceDone_append_nonPQ tr
    (⟨⟨p, st⟩⟩ : DY.PersistentGlobalState.State.ExecEntryT (LocalState PQXDHState))

end AliceCoinsLen32
end Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure
