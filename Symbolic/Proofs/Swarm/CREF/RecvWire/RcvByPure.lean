/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.CryptoGames.Ratchet.LibsignalSession
public import LibsignalBinary.Specifications.CryptoGames.Ratchet.LibsignalSessionApi
public import Symbolic.Proofs.Refinement.RecordBytesBridge -- proof-setup: allow-public-import
public import Symbolic.Proofs.RngG.R3Canon -- proof-setup: allow-public-import
public import Symbolic.Proofs.RngG.R3ModelInv -- proof-setup: allow-public-import
public import Symbolic.Proofs.SR.RecvSpecWPure -- proof-setup: allow-public-import
public import Symbolic.Proofs.SpecLemmas.CliPureBytes -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.COMPOSED.CompTrace -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.CBad -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.AcceptRecRelPure -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.RecvPrekeyNew.AcceptHypsPure
public import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.CHistStepPure -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.SendWire.WhisperPureA -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.PureCanon -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.RecvDecStepSkippedG1LeavesPure -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Xpl.InvCommon -- proof-setup: allow-public-import
public import Symbolic.Specifications.Concrete.ImageSymbols
import DY.Actions.Network
import DY.Actions.PersistentGlobalState
import DY.Actions.PersistentLocalState
import DY.Actions.ProtocolEvent
import DY.Actions.Random
import DY.Trace.Basic
import DY.Trace.Manipulation
import DY.Trace.Monad
import DyLeanLemmas.DY.Actions.Network
import DyLeanLemmas.DY.Actions.PersistentGlobalState
import DyLeanLemmas.DY.Actions.PersistentLocalState
import DyLeanLemmas.DY.Actions.ProtocolEvent
import DyLeanLemmas.DY.Actions.Random
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Manipulation
import DyLeanLemmas.DY.Trace.Monad
import Symbolic.Proofs.SR.MsgX.TopPureX
import Symbolic.Proofs.SpecLemmas.Refinement.Composed.ModelTraces
import Symbolic.Proofs.SpecLemmas.Refinement.Composed.OpkSent
import Symbolic.Proofs.Swarm.COMPOSED.CompPresTRExp
import Symbolic.Proofs.Swarm.CREF.BobRecBaseKeyTR
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.R3StepExistingPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.RecRecvRkOkRatchetDHPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.RecvDecStepSpqrPureA
import Symbolic.Proofs.Swarm.CREF.Cli.World.TurnPure
import Symbolic.Proofs.Swarm.CREF.ModelBridge
import Symbolic.Proofs.Swarm.CREF.ModelSplit
import Symbolic.Proofs.Swarm.CREF.Opk
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.Swarm.CREF.TR.FreshSigma
import Symbolic.Proofs.Swarm.CREF.TR.GhostsPure
import Symbolic.Proofs.Swarm.CREF.TR.BobSessionSidInv
import Symbolic.Proofs.Swarm.CREF.TR.PureRecvStepBridge
import Symbolic.Proofs.Swarm.SharedHelpers
import Symbolic.Proofs.Swarm.SharedTactics
import Symbolic.Proofs.Swarm.TRREF.EncodeRecordPqInj

/-!
# Accepting Whisper Receive Frame, Receiver-Chain History, and `PureCRel` Assembly

Consolidates:
1. Trace-extension frame `rcvFrame`, other-participant `PureCRecRel` preservation
   (`rcv_frame_other`), and `CBook` preservation (`rcv_book`).
2. Session- and record-level receiver-chain inclusion across `tryDecryptFromRecordW`,
   `messageDecryptSignalW`, and `pureEvalRecvWireWithCoinsW`, `RecRecvRkOk` preservation,
   and `CHist` step reduction across `DecryptBy` moves.
3. Accepting whisper receive call bundle (`PureRcvAcceptCall`), block shape (`rcvAccBlk`),
   clean-read extraction, reject `Clean` preservation, and combined `PureCRel ∧ COpkRelC`
   assembly (`rcv_accept_pureCRel_of_parts`).
-/

public section

set_option autoImplicit false

cref_hide_foreign_instances

namespace Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepPure

open CryptoGames.LibsignalSession (Crypto ChainKey ReceiverChain SignalMessage SessionState
  macLength preKyberVersion currentVersion PublicKey)
open CryptoVerification.LibsignalTripleRatchet (SpqrModel)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.E2E.Bin (Role evalOpen inMemAnswers)
open CryptoVerification.E2E.Pqxdh.WireEntries.SymP3 (RecvWireGhost)
open CryptoProofLib.Refinement (ExternInterpretation)
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (MachineEvent StateAndMessage)
open DY.Libsignal.TripleRatchet.Refinement (wireWhisperTag)
open Proofs.libsignal.Hooks2 (cryptoOf')
open Proofs.libsignal.SR (AesW messageDecryptSignalW)
open Symbolic.Swarm.TRREF.SpqrSemOf (spqrModelOf)
open Symbolic.Swarm.TRREF.GrowthRecordPure (pureSpqr)
open Symbolic.Swarm.CREF.CliPure.TR.PureRecvEval (pureDrawsCoins pureDrawsCoins_false_of_found
  pureDrawsCoins_true_of_ratchet pureSerializeRole pureEvalRecvWireWithCoinsW)

private theorem tryFrom_preKyber_le_pure {b : List (BitVec 8)} {m : SignalMessage}
    (h : SignalMessage.tryFrom protoSignalCodec b = .ok m) :
    preKyberVersion ≤ m.messageVersion := by
  unfold SignalMessage.tryFrom at h; dsimp only at h
  generalize b.headD 0 >>> 4 = ver at h
  generalize protoSignalCodec.decode ((b.take (b.length - macLength)).drop 1) = od at h
  by_cases h1 : b.length < macLength + 1; · simp only [h1, ↓reduceIte] at h; cases h
  by_cases h2 : ver < preKyberVersion; · simp only [h1, h2, ↓reduceIte] at h; cases h
  by_cases h3 : currentVersion < ver; · simp only [h1, h2, h3, ↓reduceIte] at h; cases h
  simp only [h1, h2, h3, ↓reduceIte] at h
  rcases od with _ | p; · simp at h
  rcases hrk : p.ratchetKey with _ | rk; · simp [hrk] at h
  rcases hk : PublicKey.deserialize rk with _ | k; · simp [hrk, hk, bind, Except.bind] at h
  rcases hc : p.counter with _ | c; · simp [hrk, hk, hc, bind, Except.bind] at h
  rcases hct : p.ciphertext with _ | ct; · simp [hrk, hk, hc, hct, bind, Except.bind] at h
  simp only [hrk, hk, hc, hct, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
  subst h; exact BitVec.not_lt.mp h2

abbrev recvWireMissFact (C : Crypto) (W : AesW) (S : SpqrModel) (g : RecvWireGhost) : Prop :=
  ∀ r, pureEvalRecvWireWithCoinsW C W S g 0#256 = some r → ∀ body msg, g.wireBytes = 2#8 :: body →
      SignalMessage.tryFrom protoSignalCodec body = .ok msg →
      msg.messageVersion.toNat = g.sess.state.sessionVersion.toNat →
      pureDrawsCoins C g.sess.state msg.senderRatchetKey = false

/-- Splits a successful whisper evaluation `pureEvalRecvWireWithCoinsW` into its three mutually
exclusive branches (`Skipped`, `NoRatchet`, and `RatchetDH`), pairing the randomness draw
witness with the `RatchetDH` case. -/
theorem evalRecvWireWithCoinsW_branch_cases (interpretation : ExternInterpretation)
    (body : HwBytes) (mid : List MachineEvent) (r : StateAndMessage) (g_rw : RecvWireGhost)
    (coins : BitVec 256) (hwire : g_rw.wireBytes = wireWhisperTag :: body)
    (hmid_cases : (coins = 0#256 ∧ mid = [] ∧
          recvWireMissFact (cryptoOf' interpretation) (Proofs.libsignal.SR.interpW interpretation)
            (spqrModelOf interpretation) g_rw) ∨
        (∃ rngBytes : HwBytes, mid = [.rng rngBytes] ∧ rngBytes.length = 32 ∧
          coins = purePinCoins (some rngBytes) ∧
          (∀ msg, SignalMessage.tryFrom protoSignalCodec body = .ok msg →
            pureDrawsCoins (cryptoOf' interpretation) g_rw.sess.state msg.senderRatchetKey = true)))
    (heval : pureEvalRecvWireWithCoinsW (cryptoOf' interpretation)
        (Proofs.libsignal.SR.interpW interpretation) (spqrModelOf interpretation) g_rw coins =
        some (r.state, r.message)) :
    ∃ (m : SignalMessage) (newPqrState : HwBytes) (pqrKey : CryptoGames.HKDF.Salt),
      SignalMessage.tryFrom protoSignalCodec body = .ok m ∧
      (spqrModelOf interpretation).recv
        g_rw.sess.state.pqRatchetState m.pqRatchet = .ok (newPqrState, pqrKey) ∧
      ((∃ (ci : Nat) (rc : ReceiverChain) (ck : ChainKey), mid = [] ∧ coins = 0#256 ∧
          g_rw.sess.state.receiverChains[ci]? = some rc ∧ rc.senderRatchetKey = m.senderRatchetKey ∧
          rc.chainKey = some ck ∧ m.counter < ck.index) ∨
       (∃ (ci : Nat) (rc : ReceiverChain) (ck : ChainKey), mid = [] ∧ coins = 0#256 ∧
          g_rw.sess.state.receiverChains[ci]? = some rc ∧ rc.senderRatchetKey = m.senderRatchetKey ∧
          rc.chainKey = some ck ∧ ck.index ≤ m.counter) ∨
       (∃ rngBytes : HwBytes, mid = [.rng rngBytes] ∧ rngBytes.length = 32 ∧
          coins = purePinCoins (some rngBytes) ∧
          ∀ rc ∈ g_rw.sess.state.receiverChains, rc.senderRatchetKey ≠ m.senderRatchetKey)) := by
  have heval0 := heval
  unfold pureEvalRecvWireWithCoinsW at heval
  rw [hwire] at heval; simp only [wireWhisperTag] at heval
  rcases htry : SignalMessage.tryFrom protoSignalCodec body with _ | m; · simp [htry] at heval
  rw [htry] at heval; dsimp only at heval
  rcases hrole : Role.ofWho g_rw.who with _ | role; · simp [evalOpen, hrole] at heval
  rw [show evalOpen g_rw.who g_rw.sess = some (role, g_rw.sess) by simp [evalOpen, hrole]] at heval
  dsimp only at heval
  rcases hres : messageDecryptSignalW (cryptoOf' interpretation)
      (Proofs.libsignal.SR.interpW interpretation) (pureSpqr (spqrModelOf interpretation))
      pureSerializeRole (inMemAnswers g_rw.sess) m role.peer role coins with ⟨res, calls⟩
  rw [hres] at heval; dsimp only at heval; rcases res with _ | ptB; · simp at heval
  simp only [Option.some.injEq, Prod.mk.injEq] at heval; obtain ⟨_, rfl⟩ := heval
  obtain ⟨_, hdec, _, _⟩ := Symbolic.Swarm.CREF.CliPure.TR.PureRecvEval.storedSession_of_decryptOk
    (cryptoOf' interpretation) (Proofs.libsignal.SR.interpW interpretation)
    (pureSpqr (spqrModelOf interpretation)) pureSerializeRole m role.peer role coins g_rw.sess
    r.message (by rw [hres])
  obtain ⟨_, _, _, newPqrState, pqrKey, hVer, hRem, hSpqr, _, _, hBr⟩ :=
    Proofs.libsignal.RngG.R3.decryptW_ok_branch hdec
  refine ⟨m, newPqrState, pqrKey, rfl, hSpqr, ?_⟩
  cases hBr with
  | skipped ck hFind hLt | existing ck _ _ _ hFind hNotLt =>
    have hno : pureDrawsCoins (cryptoOf' interpretation) g_rw.sess.state m.senderRatchetKey = false :=
      pureDrawsCoins_false_of_found hFind
    rcases hmid_cases with ⟨hcoins0, hmid0, _⟩ | ⟨_, _, _, _, hdraw⟩
    · obtain ⟨ci, rc, _, hrc, hsrk, hck⟩ :=
        Proofs.libsignal.RngG.CliPure.R3.findReceiverChainKey_ok_some _ _ _ hFind
      first
      | exact Or.inl ⟨ci, rc, ck, hmid0, hcoins0, hrc, hsrk, hck, hLt⟩
      | exact Or.inr (Or.inl ⟨ci, rc, ck, hmid0, hcoins0, hrc, hsrk, hck, BitVec.not_lt.mp hNotLt⟩)
    · have hyes := hdraw m htry; rw [hno] at hyes; exact Bool.noConfusion hyes
  | ratchet _ _ _ _ _ hFind hDh =>
    obtain ⟨_, _, _, _, hsc, hrc1, _, _⟩ := Proofs.libsignal.RngG.R3.dhRatchetStep_ok_inv hDh
    have hyes := pureDrawsCoins_true_of_ratchet hRem hFind hsc hrc1
    rcases hmid_cases with ⟨hcoins0, _, hmiss⟩ | ⟨rngBytes, hmid_rng, hrng_len, hcoins_rng, _⟩
    · have hver_eq : m.messageVersion.toNat = g_rw.sess.state.sessionVersion.toNat := by
        have hge := BitVec.le_def.mp (tryFrom_preKyber_le_pure htry)
        have hv := hVer.symm; unfold SessionState.version at hv
        split at hv
        · exfalso; have h3 : preKyberVersion.toNat = 3 := rfl
          have h2 : (2 : BitVec 32).toNat = 2 := rfl; rw [h2] at hv; omega
        · exact hv
      have hno := hmiss (r.state, r.message) (hcoins0 ▸ heval0) body m hwire htry hver_eq
      rw [hyes] at hno; exact Bool.noConfusion hno
    · have hci := Proofs.libsignal.RngG.CliPure.R3.findReceiverChainKey_ok_none _ _ hFind
      refine Or.inr (Or.inr ⟨rngBytes, hmid_rng, hrng_len, hcoins_rng, fun rc hMem hEq => ?_⟩)
      unfold CryptoGames.LibsignalSession.RatchetState.findReceiverChainIndex at hci
      rw [List.findIdx?_eq_none_iff] at hci; simpa [hEq] using hci rc hMem

end Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepPure

namespace Symbolic.Swarm.CREF.CliPureRcv.RecvWirePure

open Symbolic.Swarm.CREF Symbolic.Swarm.CREF.CliPure Symbolic.Swarm.CREF.CliPureRcv

/-! ## Accepting `session_recv_wire` Trace Frame and Bookkeeping -/

section Frame

open DY.PersistentLocalState (getLocalState)
open DY.TraceEntryHas (proj)
cref_open
open CryptoProofLib.Refinement (ExternInterpretation)
open DY.Libsignal.HwEvents (MachineEvent)
open DY.Libsignal.TripleRatchet.Refinement (wireWhisperTag)
open Symbolic.Swarm.COMPOSED
open DY.Libsignal.TripleRatchet (TREvent TRState SessionInfo KeyDir
  dhRatchetStep ensureReceiverChain logSkippedKeys logMessageKeyAndStore
  receiveSignalMsg verifyMacAndDecrypt)

/-- Protocol events a `session_recv_wire` move of `p` from `tr₀` can log. -/
def rcvEv (p : Participant) (tr₀ : ExecTrace) : TREvent → Prop
  | .SkippedKeyUsed s k =>
    s.me = p ∧ ∃ pk n seed rIdx srcIdx,
      (tr₀.at? k : Option CompTrace.TREntry) = some ⟨.SkippedKeyStored s pk n seed rIdx srcIdx⟩
  | .MessageKey s _ _ _ _ _ _ => s.me = p
  | .SkippedKeyStored s _ _ _ _ _ => s.me = p
  | _ => True

/-- `tr` extends `tr₀` by entries whose TR states are `p`'s, whose TR events satisfy `rcvEv p tr₀`,
and with no new session PQXDH events. -/
def rcvFrame (p : Participant) (tr₀ tr : ExecTrace) : Prop :=
  tr₀ ≤ tr ∧ ∀ i, tr₀.length ≤ i →
    (∀ e : CompTrace.TRStEntry,
      (tr.at? i : Option CompTrace.TRStEntry) = some e → e.st.participant = p) ∧
    (∀ e : CompTrace.TREntry,
      (tr.at? i : Option CompTrace.TREntry) = some e → rcvEv p tr₀ e.ev) ∧
    Symbolic.Proofs.Swarm.CREF.Cli.MoveBrkLemmas.NonSessionPQAt tr i

private theorem rcvFrame_at_ge_len {p : Participant} {tr₀ tr : ExecTrace} {i : Nat}
    (hge : tr.length ≤ i) :
    (∀ e : CompTrace.TRStEntry,
      (tr.at? i : Option CompTrace.TRStEntry) = some e → e.st.participant = p) ∧
    (∀ e : CompTrace.TREntry,
      (tr.at? i : Option CompTrace.TREntry) = some e → rcvEv p tr₀ e.ev) ∧
    Symbolic.Proofs.Swarm.CREF.Cli.MoveBrkLemmas.NonSessionPQAt tr i :=
  ⟨fun _ he => (by rw [PureXplQuiet.at?_none_of_ge hge] at he; cases he),
   fun _ he => (by rw [PureXplQuiet.at?_none_of_ge hge] at he; cases he),
   Symbolic.Proofs.Swarm.CREF.Cli.MoveBrkLemmas.nonSessionPQAt_of_eq_none
     (PureXplQuiet.at?_none_of_ge hge)⟩

theorem rcvFrame_refl (p : Participant) (tr : ExecTrace) : rcvFrame p tr tr :=
  ⟨Trace.le_refl tr, fun _ hi => rcvFrame_at_ge_len hi⟩

theorem rcvFrame_of_quietExt (p : Participant) {tr₀ tr : ExecTrace}
    (hq : PureXplQuiet.QuietExt tr₀ tr) : rcvFrame p tr₀ tr := by
  refine ⟨hq.1, fun i hi => ?_⟩
  by_cases hlt : i < tr.length
  · obtain ⟨hst, hpq, htr, _⟩ := hq.2 i hi hlt
    exact ⟨fun _ he => (by rw [hst] at he; cases he),
      fun _ he => (by rw [htr] at he; cases he), hpq⟩
  · exact rcvFrame_at_ge_len (by omega)

theorem rcvFrame_append {E : Type} [DY.ExecTraceTypes.Has E] {p : Participant}
    {tr₀ tr : ExecTrace} {x : E}
    (hst : ∀ e : CompTrace.TRStEntry,
      (proj (DY.TraceEntryHas.inj x : ExecTrace.Entry) : Option CompTrace.TRStEntry) = some e →
      e.st.participant = p)
    (hev : ∀ e : CompTrace.TREntry,
      (proj (DY.TraceEntryHas.inj x : ExecTrace.Entry) : Option CompTrace.TREntry) = some e →
      rcvEv p tr₀ e.ev)
    (hpq : (proj (DY.TraceEntryHas.inj x : ExecTrace.Entry) : Option PureXplQuiet.QPqE) = none)
    (h : rcvFrame p tr₀ tr) : rcvFrame p tr₀ (tr.append x) :=
  ⟨Trace.le_trans _ _ _ h.1 (Trace.append_le tr x), fun i hi =>
    ⟨fun e he => (CompTrace.at?_append_cases he).elim (fun ⟨_, h'⟩ => (h.2 i hi).1 e h')
        (fun ⟨_, hp⟩ => hst e hp),
     fun e he => (CompTrace.at?_append_cases he).elim (fun ⟨_, h'⟩ => (h.2 i hi).2.1 e h')
        (fun ⟨_, hp⟩ => hev e hp),
     fun e he => (CompTrace.at?_append_cases he).elim (fun ⟨_, h'⟩ => (h.2 i hi).2.2 e h')
        (fun ⟨_, hp⟩ => by rw [hpq] at hp; cases hp)⟩⟩

theorem rcvFrame_append_other {E : Type} [DY.ExecTraceTypes.Has E] {p : Participant}
    {tr₀ tr : ExecTrace} {x : E}
    (h1 : (proj (DY.TraceEntryHas.inj x : ExecTrace.Entry) : Option CompTrace.TRStEntry) = none)
    (h2 : (proj (DY.TraceEntryHas.inj x : ExecTrace.Entry) : Option CompTrace.TREntry) = none)
    (h3 : (proj (DY.TraceEntryHas.inj x : ExecTrace.Entry) : Option PureXplQuiet.QPqE) = none)
    (h : rcvFrame p tr₀ tr) : rcvFrame p tr₀ (tr.append x) :=
  rcvFrame_append (fun _ hp => by simp [h1] at hp) (fun _ hp => by simp [h2] at hp) h3 h

private theorem rcvFrame_append_tr {p : Participant} {tr₀ tr : ExecTrace} {ev : TREvent}
    (hev : rcvEv p tr₀ ev) (h : rcvFrame p tr₀ tr) :
    rcvFrame p tr₀ (tr.append (CompTrace.TREvE ev)) :=
  rcvFrame_append (fun _ hp => by cases hp)
    (fun _ hp => by rw [CompTrace.proj_inj_eq] at hp; cases hp; exact hev) rfl h

private theorem rcvFrame_append_st {p : Participant} {tr₀ tr : ExecTrace} {st : TRState}
    (h : rcvFrame p tr₀ tr) : rcvFrame p tr₀ (tr.append (CompTrace.TRStE p st)) :=
  rcvFrame_append (fun _ hp => by rw [CompTrace.proj_inj_eq] at hp; cases hp; rfl)
    (fun _ hp => by cases hp) rfl h

private theorem rcv_messageDecrypt {p : Participant} (stateIdx msgIdx pqIdx : Nat)
    (spqrMsgIdx : UInt32) (tr₀ : ExecTrace) :
    rcvFrame p tr₀
      ((DY.Libsignal.TripleRatchet.messageDecrypt p stateIdx msgIdx pqIdx spqrMsgIdx).run tr₀).2.val :=
  have h0 := rcvFrame_refl p tr₀
  have hTail : ∀ {tr} {st : TRState} {msg c c' seed pqSalt m spqr'},
      DY.Libsignal.TripleRatchet.consumeMessageKey c msg.counter = some (seed, c') →
      rcvFrame p tr₀ tr →
      rcvFrame p tr₀ ((Symbolic.Proofs.Swarm.COMPOSED.CompStep.decryptTailAct p stateIdx st msg c c'
        seed pqSalt m spqr').run tr).2.val := fun hcons h =>
    Symbolic.Proofs.Swarm.COMPOSED.CompStep.step_decryptTail (P := rcvFrame p tr₀) p stateIdx
      _ _ _ _ _ _ _ _ hcons h (fun _ _ _ _ _ _ ht => rcvFrame_append_tr rfl ht)
      (fun _ _ _ hs => rcvFrame_append_st (rcvFrame_append_tr rfl (rcvFrame_append_tr trivial hs)))
  Symbolic.Proofs.Swarm.COMPOSED.CompStep.step_messageDecrypt p stateIdx msgIdx pqIdx spqrMsgIdx h0
    (rcvFrame_append_other rfl rfl rfl h0)
    (fun _ _ _ _ _ ht _ => by
      rcases ht with rfl | rfl
      · exact rcvFrame_append_other rfl rfl rfl h0
      · exact rcvFrame_append_other rfl rfl rfl (rcvFrame_append_other rfl rfl rfl h0))
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hcons _ _ _ _ =>
      hTail hcons (rcvFrame_append_other rfl rfl rfl h0))
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hcons _ _ _ _ => hTail hcons
      (rcvFrame_append_tr trivial (rcvFrame_append_tr trivial
        (rcvFrame_append_other rfl rfl rfl (rcvFrame_append_other rfl rfl rfl h0)))))

private theorem rcv_messageDecryptSkipped {p : Participant} (stateIdx msgIdx skIdx pqIdx : Nat)
    (spqrMsgIdx : UInt32) (tr₀ : ExecTrace) :
    rcvFrame p tr₀
      ((DY.Libsignal.TripleRatchet.messageDecryptSkipped p stateIdx msgIdx skIdx pqIdx
        spqrMsgIdx).run tr₀).2.val :=
  have h0 := rcvFrame_refl p tr₀
  Symbolic.Proofs.Swarm.COMPOSED.CompStep.step_messageDecryptSkipped p stateIdx msgIdx skIdx pqIdx
    spqrMsgIdx h0 (fun _ _ _ _ _ => rcvFrame_append_other rfl rfl rfl h0)
    fun _ _ _ _ pk n seed rIdx src _ _ _ _ _ _ _ _ hev hs _ _ _ _ _ _ _ =>
      rcvFrame_append_st (rcvFrame_append_tr (by rw [hs]; rfl) (rcvFrame_append_tr trivial
        (rcvFrame_append_tr
          ⟨by rw [hs]; rfl, pk, n, seed, rIdx, src, (DY.Trace.EventLoggedAt_eq_1 _ _ _).mp hev⟩
          (rcvFrame_append_other rfl rfl rfl h0))))

theorem rcv_next_move {p : Participant} {tr₀ : ExecTrace} {m : Move}
    (hact : ActorIn p m) (hrk : RecvKind m ∨ NoSessionEffect tr₀ m) :
    rcvFrame p tr₀ (m.next tr₀) := by
  have hme_of : ∀ {me}, moveActor m = some me → me = p := fun hm => by
    rcases hact with h | h <;> rw [hm] at h
    · cases h
    · exact Option.some.inj h
  rcases hrk with hrk | hno
  · cases m with
    | decrypt me stateIdx msgIdx pqIdx spqrMsgIdx _ =>
      cases hme_of rfl
      dsimp only [Move.next, Move.act]; rw [b5_run_bind_pure_val]
      exact rcv_messageDecrypt stateIdx msgIdx pqIdx spqrMsgIdx tr₀
    | decryptSkipped me stateIdx msgIdx skIdx pqIdx spqrMsgIdx _ =>
      cases hme_of rfl
      dsimp only [Move.next, Move.act]; rw [b5_run_bind_pure_val]
      exact rcv_messageDecryptSkipped stateIdx msgIdx skIdx pqIdx spqrMsgIdx tr₀
    | reject _ => rw [b5_reject_next]; exact rcvFrame_refl p tr₀
    | _ => cases hrk
  · exact rcvFrame_of_quietExt p (PureXplQuiet.quietExt_of_noSessionEffect hno)

private theorem rcv_at?_lt {EntryT : Type} [DY.TraceEntryHas EntryT ExecTrace.Entry]
    {tr₀ tr : ExecTrace} (hle : tr₀ ≤ tr) {j : Nat} (hj : j < tr₀.length) :
    (tr.at? j : Option EntryT) = tr₀.at? j := by
  have hj' := Nat.lt_of_lt_of_le hj (Trace.length_le tr₀ tr hle)
  simp only [Trace.at?, hj, hj', dite_true, Trace.at_le tr₀ tr j hj hle]

private theorem rcvFrame_getLocalState {p : Participant} {tr₀ tr : ExecTrace}
    (h : rcvFrame p tr₀ tr) {q : Participant} {i : Nat} {st : TRState}
    (hget : ((getLocalState q i : Traceful TRState).run tr₀).1 = some st) :
    ((getLocalState q i : Traceful TRState).run tr).1 = some st := by
  rw [CompTrace.getLocalState_tr_fst] at hget ⊢
  rcases he : (tr₀.at? i : Option CompTrace.TRStEntry) with _ | e
  · rw [he] at hget; cases hget
  · rw [he] at hget; rw [CompTrace.at?_le_some h.1 he]; exact hget

private theorem rcvFrame_isCurrentSnapshot {p : Participant} {tr₀ tr : ExecTrace}
    (h : rcvFrame p tr₀ tr) {q : Participant} (hq : q ≠ p) {i : Nat} {st : TRState}
    (hget : ((getLocalState q i : Traceful TRState).run tr₀).1 = some st)
    (hcur : TripleRatchet.isCurrentSnapshot tr₀ i = true) :
    TripleRatchet.isCurrentSnapshot tr i = true := by
  rw [CompTrace.getLocalState_tr_fst] at hget
  rcases he : (tr₀.at? i : Option CompTrace.TRStEntry) with _ | ⟨⟨r, _⟩⟩
  · rw [he] at hget; cases hget
  rw [he] at hget
  have hr : r = q := by dsimp only at hget; split_ifs at hget with hr; exact hr
  have hlt : i < tr₀.length := by
    have := Trace.at?_eq_some_implies_length_le (EntryT := CompTrace.TRStEntry) tr₀ i
    rwa [he] at this
  have hlen := Trace.length_le tr₀ tr h.1
  sym_zeta_simp [DY.Libsignal.TripleRatchet.isCurrentSnapshot_eq_at?] at hcur ⊢
  rw [CompTrace.at?_le_some h.1 he]; rw [he] at hcur; dsimp only at hcur ⊢
  rw [show tr.length - (i + 1) = (tr₀.length - (i + 1)) + (tr.length - tr₀.length) by omega,
    ← List.range'_append_1, List.all_append, Bool.and_eq_true]
  simp only [show i + 1 + (tr₀.length - (i + 1)) = tr₀.length by omega]
  refine ⟨Eq.trans (PureXplQuiet.q_all_congr_mem fun j hj => by
      rw [List.mem_range'_1] at hj; rw [rcv_at?_lt h.1 (by omega : j < tr₀.length)]) hcur,
    List.all_eq_true.mpr fun j hj => ?_⟩
  rw [List.mem_range'_1] at hj; try dsimp only
  rcases hj' : (tr.at? j : Option CompTrace.TRStEntry) with _ | e'
  · rfl
  · simp only [(h.2 j (by omega)).1 e' hj', Bool.or_eq_true, bne_iff_ne, ne_eq]
    exact Or.inl fun h' => hq (h'.trans hr).symm

private theorem rcvFrame_someEventOnTraceB {p : Participant} {tr₀ tr : ExecTrace}
    (h : rcvFrame p tr₀ tr) (P : TREvent → Bool) (hP : ∀ ev, rcvEv p tr₀ ev → P ev = false)
    (h0 : (TripleRatchet.anyEventOnTrace TripleRatchet.TREvent) tr₀ P = false) :
    (TripleRatchet.anyEventOnTrace TripleRatchet.TREvent) tr P = false := by
  simp only [DY.Libsignal.TripleRatchet.anyEventOnTrace_eq_at?] at h0 ⊢
  rw [List.any_eq_false] at h0 ⊢
  intro j hj hfj; rw [List.mem_range] at hj; try dsimp only at hfj
  by_cases hlt : j < tr₀.length
  · rw [rcv_at?_lt h.1 hlt] at hfj; exact h0 j (List.mem_range.mpr hlt) hfj
  · rcases he : (tr.at? j : Option CompTrace.TREntry) with _ | e
    · rw [he] at hfj; cases hfj
    · rw [he] at hfj; dsimp only at hfj
      rw [hP e.ev ((h.2 j (by omega)).2.1 e he)] at hfj; cases hfj

private theorem rcvFrame_pureCRecRel {interpretation : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ms ms' : List Move} {p q : Participant} {bs : HwBytes}
    (h : rcvFrame p (runTraceMoves r ms) (runTraceMoves r ms')) (hpq : q ≠ p)
    (hc : PureCRecRel interpretation r S g ms q bs) :
    PureCRecRel interpretation r S g ms' q bs := by
  rcases hc with hc | ⟨hqa, hc⟩
  · refine Or.inl fun q' bs' hqb => ?_
    have hqq' : q' = q := by by_cases h' : q' = q; exact h'; simp [h'] at hqb
    subst hqq'
    obtain ⟨hq_mem, rec, st, stateIdx, hb, hget, hcur, hrel, hsk, hcanon, hks, hnd⟩ :=
      hc q' bs' hqb
    refine ⟨hq_mem, rec, st, stateIdx, hb, rcvFrame_getLocalState h hget,
      rcvFrame_isCurrentSnapshot h hpq hget hcur, hrel, fun c hc' k hk => ?_, hcanon, hks, hnd⟩
    obtain ⟨pk, rIdx, srcIdx, skIdx, seed, hlog, hsu, hru, hgam, hsrk, hfind⟩ := hsk c hc' k hk
    refine ⟨pk, rIdx, srcIdx, skIdx, seed,
      (DY.Trace.EventLoggedAt_eq_1 ..).mpr (CompTrace.at?_le_some h.1
        ((DY.Trace.EventLoggedAt_eq_1 ..).mp hlog)),
      ?_, ?_, hgam, hsrk, hfind⟩
    · suffices TripleRatchet.skippedKeyUsedB (runTraceMoves r ms') skIdx = false by simp [this]
      refine rcvFrame_someEventOnTraceB h _ (fun ev hev => ?_)
        (by simpa [TripleRatchet.skippedKeyUsedB] using hsu)
      cases ev with
      | SkippedKeyUsed s k' =>
        obtain ⟨hsme, _, _, _, _, _, hk'⟩ := hev
        refine beq_false_of_ne fun heq => ?_; subst heq
        have hlog' := (DY.Trace.EventLoggedAt_eq_1 ..).mp hlog
        rw [hk'] at hlog'; cases hlog'
        exact hpq hsme
      | _ => rfl
    · suffices TripleRatchet.receiverKeyUsedB (runTraceMoves r ms')
          (st.sessionInfo q') seed (UInt32.ofBitVec k.1) rIdx = false by simp [this]
      refine rcvFrame_someEventOnTraceB h _ (fun ev hev => ?_)
        (by simpa [TripleRatchet.receiverKeyUsedB] using hru)
      cases ev with
      | MessageKey _ dir _ _ _ _ _ =>
        cases dir
        · rfl
        · exact decide_eq_false fun hc => hpq ((congrArg SessionInfo.me hc.1).symm.trans hev)
      | _ => rfl
  · obtain ⟨sess, sc, remote, items, kpk, st, stateIdx, ekIdx, ctIdx, ek, ct,
      h1, h2, h3, hget, hcur, h6, h7, hek, hct, rest⟩ := hc
    have hmsg : ∀ {i x}, (runTraceMoves r ms).getMessageSentAt i = some x →
        (runTraceMoves r ms').getMessageSentAt i = some x := fun {i _} hi => by
      simp only [DY.Trace.getMessageSentAt_eq_1] at hi ⊢
      rcases he : ((runTraceMoves r ms).at? i : Option DY.Network.ExecEntryT) with _ | e
      · rw [he] at hi; cases hi
      · rw [he] at hi; rw [CompTrace.at?_le_some h.1 he]; exact hi
    exact Or.inr ⟨hqa, sess, sc, remote, items, kpk, st, stateIdx, ekIdx, ctIdx, ek, ct,
      h1, h2, h3, rcvFrame_getLocalState h hget,
      rcvFrame_isCurrentSnapshot h (fun h' => hpq (hqa.trans h')) hget hcur, h6, h7,
      hmsg hek, hmsg hct, rest⟩

theorem rcvFrame_bobDoneBaseKeys {p : Participant} {tr₀ tr : ExecTrace} (h : rcvFrame p tr₀ tr) :
    bobDoneBaseKeys tr = bobDoneBaseKeys tr₀ :=
  Symbolic.Proofs.Swarm.CREF.Cli.MoveBrkLemmas.bobDoneBaseKeys_eq_of_nonSessionPQExt h.1
    fun i h1 _ => (h.2 i h1).2.2

private theorem rcvStep_decompose {r : ProtocolSetup} {blk : List MachineEvent}
    {ms₀ δ : List Move} {p : Participant}
    (hδ : OneMove (RecvStep p blk) (runTraceMoves r ms₀) δ) :
    ∃ pre m post, δ = pre ++ m :: post ∧
      PureXplQuiet.QuietExt (runTraceMoves r ms₀) (runTraceMoves r (ms₀ ++ pre)) ∧
      rcvFrame p (runTraceMoves r (ms₀ ++ pre)) (runTraceMoves r (ms₀ ++ pre ++ [m])) ∧
      PureXplQuiet.QuietExt (runTraceMoves r (ms₀ ++ pre ++ [m]))
        (runTraceMoves r (ms₀ ++ pre ++ [m] ++ post)) := by
  obtain ⟨pre, m, post, rfl, hpre, ⟨hact, hrk, _⟩, hpost⟩ := hδ
  refine ⟨pre, m, post, rfl, ?_, ?_, ?_⟩
  · rw [TR.runTrace_append]
    exact PureXplQuiet.quietExt_of_movesFrom _ pre (movesFrom_mono (fun _ _ h => h.2) _ _ hpre)
  · rw [TR.runTrace_snoc]; rw [← TR.runTrace_append] at hrk; exact rcv_next_move hact hrk
  · rw [TR.runTrace_append (ms₁ := ms₀ ++ pre ++ [m]), TR.runTrace_snoc, TR.runTrace_append]
    exact PureXplQuiet.quietExt_of_movesFrom _ post (movesFrom_mono (fun _ _ h => h.2) _ _ hpost)

/-- For `q ≠ p`, `PureCRecRel` for `q` is preserved across any `OneMove (RecvStep p blk)`. -/
theorem rcv_frame_other {interpretation : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {blk : List MachineEvent} {g : Ghost} {ms₀ δ : List Move}
    {p q : Participant} {bs : HwBytes} (hδ : OneMove (RecvStep p blk) (runTraceMoves r ms₀) δ)
    (hpq : q ≠ p) (hc : PureCRecRel interpretation r S g ms₀ q bs) :
    PureCRecRel interpretation r S g (ms₀ ++ δ) q bs := by
  obtain ⟨pre, m, post, rfl, hq1, hf, hq2⟩ := rcvStep_decompose hδ
  have c3 := PureXplQuiet.quiet_pureCRecRel hq2
    (rcvFrame_pureCRecRel hf hpq (PureXplQuiet.quiet_pureCRecRel hq1 hc))
  rwa [show ms₀ ++ pre ++ [m] ++ post = ms₀ ++ (pre ++ m :: post) by simp] at c3

private theorem rcv_sentBodies_eq_nil {evs : List MachineEvent}
    (h : ∀ e ∈ evs, ∀ m, e ≠ .send m) : TR.sentBodies evs = [] := by
  induction evs with
  | nil => rfl
  | cons e es ih =>
    cases e with
    | send m => exact (h _ (List.mem_cons_self ..) m rfl).elim
    | _ => exact ih fun e' he' => h e' (List.mem_cons_of_mem _ he')

/-- `CBook` is preserved across any `OneMove (RecvStep p blk)` when the block emits no
`.send` events and `TRNsBound` holds on the extended move list. -/
theorem rcv_book {interpretation : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {acc mid : List MachineEvent} {body : HwBytes}
    {g : Ghost} {ms₀ δ : List Move} {p : Participant} {sent accepted : List HwBytes}
    (hδ : OneMove (RecvStep p (.recv (wireWhisperTag :: body) :: mid)) (runTraceMoves r ms₀) δ)
    (hmid : ∀ e ∈ mid, eventKind e = .rng ∨ eventKind e = .accept)
    (hb : CBook interpretation r S g ms₀ sent accepted acc) (hns' : TR.TRNsBound r (ms₀ ++ δ) sent) :
    CBook interpretation r S g (ms₀ ++ δ) sent accepted
      (acc ++ .recv (wireWhisperTag :: body) :: mid) := by
  obtain ⟨pre, m, post, rfl, hq1, hf, hq2⟩ := rcvStep_decompose hδ
  have hbd : bobDoneBaseKeys (runTraceMoves r (ms₀ ++ (pre ++ m :: post))) =
      bobDoneBaseKeys (runTraceMoves r ms₀) := by
    rw [show ms₀ ++ (pre ++ m :: post) = ms₀ ++ pre ++ [m] ++ post by simp,
      PureXplQuiet.quiet_bobDoneBaseKeys hq2, rcvFrame_bobDoneBaseKeys hf,
      PureXplQuiet.quiet_bobDoneBaseKeys hq1]
  have hsent_blk : TR.sentBodies (.recv (wireWhisperTag :: body) :: mid) = [] :=
    rcv_sentBodies_eq_nil fun e he _ hsend => by
      subst hsend
      rcases List.mem_cons.mp he with h | h
      · cases h
      · rcases hmid _ h with hk | hk <;> cases hk
  obtain ⟨hsent, _, hacc1, hacc2⟩ := hb
  exact ⟨by rw [TR.sentBodies_append, hsent_blk, List.append_nil]; exact hsent,
    hns', hbd.symm ▸ hacc1, hbd.symm ▸ hacc2⟩

end Frame

/-! ## Session- and Record-Level Receiver-Chain Inclusion and `RecRecvRkOk` -/

section RatchetAndEval

cref_open
open CryptoProofLib.Refinement (ExternInterpretation)
open DY.Libsignal.Refinement (ExternCryptoLawsHold)
open CryptoGames CryptoGames.LibsignalSession CryptoGames.LibsignalSessionApi
open CryptoVerification.LibsignalTripleRatchet
open CryptoVerification.E2E CryptoVerification.E2E.InMem CryptoVerification.E2E.Record
open CryptoVerification.E2E.Bin hiding RecordCanonical recordDeserializeOpenSpec
open CryptoVerification.E2E.Pqxdh.WireEntries.SymP3 (RecvWireGhost)
open Proofs.libsignal.Hooks2 (cryptoOf')
open Proofs.libsignal.RngG.R3 Proofs.libsignal.RngG.CliPure.R3
open Proofs.libsignal.SR
open Swarm.Phase0WholeFunctionBridge
  (sessionToRecordRec sessionToSessionRec receiverChainToChainRec)
open Symbolic.Swarm.TRREF
open Symbolic.Swarm.TRREF.GrowthRecordPure (pureSpqr)
open Symbolic.Swarm.CREF.TR (normPending)
open Symbolic.Swarm.CREF.CliPure.TR.CHistStep (RecRecvRkOk)
open Symbolic.Swarm.CREF.CliPure.TR.RecvDecStep (sessionToRecordRecPending)
open Symbolic.Proofs.SpecLemmas.CliPureBytes
  (exec_pure exec_get exec_set exec_liftE exec_bind)

attribute [local simp] exec_pure exec_get exec_set exec_liftE exec_bind

private theorem mem_set_srk_preserved {xs : List ReceiverChain} {i : Nat}
    {c c' rc' : ReceiverChain} (h : rc' ∈ xs.set i c') (hi : xs[i]? = some c)
    (hsrk : c'.senderRatchetKey = c.senderRatchetKey) :
    ∃ rc₀ ∈ xs, rc'.senderRatchetKey = rc₀.senderRatchetKey := by
  rcases List.mem_or_eq_of_mem_set h with hmem | rfl
  · exact ⟨rc', hmem, rfl⟩
  · exact ⟨c, List.mem_of_getElem? hi, hsrk⟩

theorem takeSkippedKey_senderRatchetKey_mem (their : PublicKey) (counter : BitVec 32)
    (r : RatchetState) {rc' : ReceiverChain}
    (hrc' : rc' ∈ (Mut.exec (RatchetState.takeSkippedKey their counter) r).2.receiverChains) :
    ∃ rc₀ ∈ r.receiverChains, rc'.senderRatchetKey = rc₀.senderRatchetKey := by
  unfold RatchetState.takeSkippedKey at hrc'
  rcases h1 : r.findReceiverChainIndex their with _ | idx
  · simp only [h1, exec_bind, exec_get, exec_pure] at hrc'; exact ⟨rc', hrc', rfl⟩
  · rcases h2 : r.receiverChains[idx]? with _ | c
    · simp only [h1, h2, exec_bind, exec_get] at hrc'; exact ⟨rc', hrc', rfl⟩
    · rcases h3 : c.messageKeys.findIdx? (fun mk => mk.counter == counter) with _ | pos
      · simp only [h1, h2, h3, exec_bind, exec_get, exec_pure] at hrc'; exact ⟨rc', hrc', rfl⟩
      · rcases h4 : c.messageKeys[pos]? with _ | key
        · simp only [h1, h2, h3, h4, exec_bind, exec_get] at hrc'; exact ⟨rc', hrc', rfl⟩
        · simp only [h1, h2, h3, h4, exec_bind, exec_get, exec_set, exec_pure] at hrc'
          exact mem_set_srk_preserved hrc' h2 rfl

local macro "solve_srk_mem" fn:ident r:ident their:ident rc':ident hrc':ident : tactic =>
  `(tactic| (
    unfold $fn at $hrc':ident
    rcases h1 : ($r).findReceiverChainIndex $their with _ | idx
    · simp only [h1, exec_bind, exec_get] at $hrc':ident; exact ⟨$rc', $hrc', rfl⟩
    · rcases h2 : ($r).receiverChains[idx]? with _ | c
      · simp only [h1, h2, exec_bind, exec_get] at $hrc':ident; exact ⟨$rc', $hrc', rfl⟩
      · simp only [h1, h2, exec_bind, exec_get, exec_set] at $hrc':ident
        exact mem_set_srk_preserved $hrc' h2 rfl))

private theorem storeSkippedKey_senderRatchetKey_mem (their : PublicKey) (key : MessageKeyGenerator)
    (r : RatchetState) {rc' : ReceiverChain}
    (hrc' : rc' ∈ (Mut.exec (RatchetState.storeSkippedKey their key) r).2.receiverChains) :
    ∃ rc₀ ∈ r.receiverChains, rc'.senderRatchetKey = rc₀.senderRatchetKey := by
  solve_srk_mem RatchetState.storeSkippedKey r their rc' hrc'

theorem setReceiverChainKey_senderRatchetKey_mem (their : PublicKey) (ck : ChainKey)
    (r : RatchetState) {rc' : ReceiverChain}
    (hrc' : rc' ∈ (Mut.exec (RatchetState.setReceiverChainKey their ck) r).2.receiverChains) :
    ∃ rc₀ ∈ r.receiverChains, rc'.senderRatchetKey = rc₀.senderRatchetKey := by
  solve_srk_mem RatchetState.setReceiverChainKey r their rc' hrc'

theorem advanceChain_senderRatchetKey_mem (F : ShaCompress) (their : PublicKey)
    (counter : BitVec 32) (fuel : Nat) (ck : ChainKey) (r : RatchetState) {rc' : ReceiverChain}
    (hrc' : rc' ∈ (Mut.exec (RatchetState.advanceChain F their counter fuel ck) r).2.receiverChains) :
    ∃ rc₀ ∈ r.receiverChains, rc'.senderRatchetKey = rc₀.senderRatchetKey := by
  induction fuel generalizing ck r with
  | zero => exact ⟨rc', hrc', rfl⟩
  | succ fuel ih =>
    unfold RatchetState.advanceChain at hrc'
    split at hrc'
    · rw [exec_bind] at hrc'
      rcases hs : Mut.exec (RatchetState.storeSkippedKey their (ck.messageKeys F)) r with
        ⟨_ | _, r1⟩
      · rw [hs] at hrc'
        exact storeSkippedKey_senderRatchetKey_mem their _ r (by rw [hs]; exact hrc')
      · rw [hs] at hrc'; simp only [exec_bind, exec_liftE] at hrc'
        have h_r1 : ∀ rc1 ∈ r1.receiverChains,
            ∃ rc₀ ∈ r.receiverChains, rc1.senderRatchetKey = rc₀.senderRatchetKey :=
          fun rc1 hrc1 => storeSkippedKey_senderRatchetKey_mem their (ck.messageKeys F) r
            (by rw [hs]; exact hrc1)
        rcases hn : ck.nextChainKey F with _ | ck'
        · rw [hn] at hrc'; exact h_r1 rc' hrc'
        · rw [hn] at hrc'
          obtain ⟨rc1, hrc1, heq1⟩ := ih ck' r1 hrc'
          obtain ⟨rc₀, hrc₀, heq0⟩ := h_r1 rc1 hrc1
          exact ⟨rc₀, hrc₀, heq1.trans heq0⟩
    · exact ⟨rc', hrc', rfl⟩

theorem dhRatchetStep_senderRatchetKey_mem {C : Crypto} {their : PublicKey} {coins : BitVec 256}
    {r0 r1 : RatchetState} {ck : ChainKey}
    (hDh : Mut.exec (RatchetState.dhRatchetStep C their coins) r0 = (.ok ck, r1))
    {rc' : ReceiverChain} (hrc' : rc' ∈ r1.receiverChains) :
    (∃ rc₀ ∈ r0.receiverChains, rc'.senderRatchetKey = rc₀.senderRatchetKey) ∨
      rc'.senderRatchetKey = their := by
  obtain ⟨_, _, _, _, _, _, _, hr1⟩ := dhRatchetStep_ok_inv hDh
  rw [hr1] at hrc'; dsimp only [RatchetState.evictReceiverChains] at hrc'
  rcases List.mem_append.mp (List.mem_of_mem_drop hrc') with hold | hnew
  · exact Or.inl ⟨rc', hold, rfl⟩
  · simp only [List.mem_singleton] at hnew; subst hnew; exact Or.inr rfl

/-- If `sess` satisfies `slots_RecordCanonical_Q` and the encoded stored session after
`messageDecryptSignalW` satisfies `WireRecCanon`, then `recordBytes (sessionToRecordRecPending sess')`
equals `outState`. -/
private theorem recordBytes_storedSession_decryptW_eq_encodeRecord
    {Addr : Type} {Q : List (BitVec 8) → Prop} {C : Crypto} {W : AesW} {S : SpqrModel}
    {ser : Addr → Addr → Option (List (BitVec 8))}
    {recBytes outState : HwBytes} {sess : Session (List (BitVec 8))}
    {msg : SignalMessage} {rem loc : Addr} {coins : BitVec 256}
    (hcanon_q : TR.Pure.slots_RecordCanonical_Q Q recBytes sess)
    (hwc : TR.Pure.WireRecCanon outState)
    (henc : outState = encodeRecord ⟨some (storedSession sess
      (messageDecryptSignalW C W (pureSpqr S) ser (inMemAnswers sess) msg rem loc coins).2)⟩) :
    recordBytes (sessionToRecordRecPending (storedSession sess
      (messageDecryptSignalW C W (pureSpqr S) ser (inMemAnswers sess) msg rem loc coins).2)) =
      outState := by
  set sess' := storedSession sess
    (messageDecryptSignalW C W (pureSpqr S) ser (inMemAnswers sess) msg rem loc coins).2
  obtain ⟨_, _, ⟨_, _, hchains_sc, halice_lt, _, _, _⟩⟩ := hcanon_q
  have hSeeds0 : SeedsLen32 sess.state := fun rc hrc mk hmk => (hchains_sc rc hrc).2 mk hmk
  have halice_and_seeds : sess'.aliceBaseKey = sess.aliceBaseKey ∧ SeedsLen32 sess'.state := by
    dsimp only [sess']
    rcases GrowthRecordPure.storedSession_decryptW_post_pure C W (pureSpqr S) ser msg rem loc coins sess with
      heq | ⟨_, _, heq, _, _, hSeeds, _⟩
    · rw [heq]; exact ⟨rfl, hSeeds0⟩
    · rw [heq]; exact ⟨rfl, hSeeds hSeeds0⟩
  obtain ⟨sess₁, hrc₁, -, -, -, h62, -⟩ := hwc
  have hpq_eq := EncodeRecordPqInj.encodeRecord_pq_inj_of_eq hrc₁.1 henc h62
  obtain ⟨_, _, ⟨_, _, _, _, _, hpq₁_lt, _⟩⟩ := hrc₁
  have hsess_len : (encSession sess').length < 2 ^ 64 := by
    have hle := _root_.Symbolic.Proofs.Swarm.SharedHelpers.encSession_le_encodeRecord sess'
    rw [← henc] at hle; omega
  rw [henc]
  exact TR.RecvDecStep.recordBytes_sessionToRecordRecPending_eq_encodeRecord sess'
    (by rw [halice_and_seeds.1]; omega) (by rw [← hpq_eq]; omega)
    (fun rc hrc mk hmk => by have := halice_and_seeds.2 rc hrc mk hmk; omega)
    (fun rc hrc => Nat.lt_of_le_of_lt
      (_root_.Symbolic.Proofs.Swarm.SharedHelpers.encReceiverChain_le_encSession sess' rc hrc)
      hsess_len)
    hsess_len

/-- Preserves `RecRecvRkOk` across `pureEvalRecvWireWithCoinsW`. -/
private theorem recRecvRkOk_of_evalRecvWireWithCoinsW (interpretation : ExternInterpretation)
    (hEq : ExternCryptoLawsHold interpretation)
    (E D : CryptoGames.CBC.AesKey → CryptoGames.CBC.Block → CryptoGames.CBC.Block := fun _ b => b)
    (W : AesW) (S : SpqrModel)
    {recBytes : HwBytes} {g : RecvWireGhost} {coins : BitVec 256}
    {out : HwBytes × HwBytes} {rec : RecordRec} (hrec : recBytes = recordBytes rec)
    (hok : RecRecvRkOk rec)
    (hcanon_q : TR.Pure.slots_RecordCanonical_Q TR.Pure.slots_NonEmptyV1Q recBytes g.sess)
    (hwc : TR.Pure.WireRecCanon out.1)
    (hev : TR.PureRecvEval.pureEvalRecvWireWithCoinsW (cryptoOf' interpretation E D) W S g coins =
      some out) :
    ∀ rec' : RecordRec, out.1 = recordBytes rec' → RecRecvRkOk rec' := by
  intro rec' hrec'
  obtain ⟨_, msg, role, _, _, _, henc⟩ := TR.PureRecvEval.pureEvalRecvWireWithCoinsW_some_inv hev
  set C := cryptoOf' interpretation E D
  set sess' := storedSession g.sess
    (messageDecryptSignalW C W (pureSpqr S) TR.PureRecvEval.pureSerializeRole
      (inMemAnswers g.sess) msg role.peer role coins).2
  have hrc_in : rec.current.receiverChains = (sessionToRecordRec g.sess).current.receiverChains := by
    change (normPending rec).current.receiverChains =
      (normPending (sessionToRecordRecPending g.sess)).current.receiverChains
    exact congrArg (fun r : RecordRec => r.current.receiverChains)
      (TR.PureRecvEval.rec_eq_sessionToRecordRec_of_pureCanonical_Q hrec hcanon_q)
  have hrc_out : rec'.current.receiverChains =
      (sessionToRecordRec sess').current.receiverChains := by
    change (normPending rec').current.receiverChains =
      (normPending (sessionToRecordRecPending sess')).current.receiverChains
    exact congrArg (fun r : RecordRec => r.current.receiverChains)
      (TR.recordBytes_injective
        (hrec'.symm.trans (recordBytes_storedSession_decryptW_eq_encodeRecord hcanon_q hwc henc).symm))
  have hsrk_cases :
      (∀ rc' ∈ sess'.state.receiverChains,
        ∃ rc₀ ∈ g.sess.state.receiverChains, rc'.senderRatchetKey = rc₀.senderRatchetKey) ∨
      (∃ (ck : ChainKey) (r1 : RatchetState),
        Mut.exec (RatchetState.dhRatchetStep C msg.senderRatchetKey coins)
          (ratchetStateOf g.sess.state) = (.ok ck, r1) ∧
        ∀ rc' ∈ sess'.state.receiverChains,
          (∃ rc₀ ∈ g.sess.state.receiverChains, rc'.senderRatchetKey = rc₀.senderRatchetKey) ∨
            rc'.senderRatchetKey = msg.senderRatchetKey) := by
    rcases Proofs.libsignal.SR.MsgX.TopPure.storedSession_decryptW_cases C W (pureSpqr S)
        TR.PureRecvEval.pureSerializeRole msg role.peer role coins g.sess with
      heq | ⟨_, st', htr, heq⟩
    · left; rw [show sess' = g.sess from heq]; exact fun rc' hrc' => ⟨rc', hrc', rfl⟩
    · obtain ⟨_, r2, _, _, _, _, _, _, _, hst', hBr⟩ := decryptW_ok_branch htr
      have hrc_st' : sess'.state.receiverChains = r2.receiverChains := by
        rw [show sess' = _ from heq]; dsimp only; rw [hst']
      rcases hBr with
        ⟨_, _, _, hTake, _⟩ |
        ⟨ck, _, ck_next, r_adv, _, _, _, hAdv, _, hSet, _, _⟩ |
        ⟨ck, _, ck_next, r1, r_adv, _, hDh, _, _, hAdv, _, hSet, _, _⟩
      · left; intro rc' hrc'; rw [hrc_st'] at hrc'
        exact takeSkippedKey_senderRatchetKey_mem msg.senderRatchetKey msg.counter
          (ratchetStateOf g.sess.state) (by rw [hTake]; exact hrc')
      · left; intro rc' hrc'; rw [hrc_st'] at hrc'
        obtain ⟨rc₁, hrc₁, heq₁⟩ := setReceiverChainKey_senderRatchetKey_mem
          msg.senderRatchetKey ck_next r_adv (by rw [hSet]; exact hrc')
        obtain ⟨rc₀, hrc₀, heq₀⟩ := advanceChain_senderRatchetKey_mem C.F msg.senderRatchetKey
          msg.counter (msg.counter - ck.index).toNat ck (ratchetStateOf g.sess.state)
          (by rw [hAdv]; exact hrc₁)
        exact ⟨rc₀, hrc₀, heq₁.trans heq₀⟩
      · right; refine ⟨ck, r1, hDh, fun rc' hrc' => ?_⟩; rw [hrc_st'] at hrc'
        obtain ⟨rc₂, hrc₂, heq₂⟩ := setReceiverChainKey_senderRatchetKey_mem
          msg.senderRatchetKey ck_next r_adv (by rw [hSet]; exact hrc')
        obtain ⟨rc₁, hrc₁, heq₁⟩ := advanceChain_senderRatchetKey_mem C.F msg.senderRatchetKey
          msg.counter (msg.counter - ck.index).toNat ck r1 (by rw [hAdv]; exact hrc₂)
        exact (dhRatchetStep_senderRatchetKey_mem hDh hrc₁).elim
          (fun ⟨rc₀, hrc₀, heq₀⟩ => Or.inl ⟨rc₀, hrc₀, (heq₂.trans heq₁).trans heq₀⟩)
          (fun hnew => Or.inr ((heq₂.trans heq₁).trans hnew))
  rcases hsrk_cases with hsub | ⟨_, _, hDh, hchains⟩
  · intro rc hrc
    have hmem : rc.senderRatchetKey ∈ rec.current.receiverChains.map ChainRec.senderRatchetKey := by
      have hk : rc.senderRatchetKey ∈ rec'.current.receiverChains.map ChainRec.senderRatchetKey :=
        List.mem_map_of_mem hrc
      rw [hrc_out] at hk; rw [hrc_in]
      simp only [sessionToRecordRec, sessionToSessionRec, List.map_map, List.mem_map] at hk ⊢
      obtain ⟨rc', hrc', heq⟩ := hk; obtain ⟨rc₀, hrc₀, heq₀⟩ := hsub rc' hrc'
      exact ⟨rc₀, hrc₀, by simpa [receiverChainToChainRec, heq₀] using heq⟩
    obtain ⟨rc₀, hrc₀, hk⟩ := List.mem_map.mp hmem
    exact hk ▸ hok rc₀ hrc₀
  · refine TR.CHistStep.recRecvRkOk_of_subset_or_dhRatchetStep interpretation hEq E D hok hDh
      fun k hk => ?_
    rw [hrc_out] at hk; rw [hrc_in]
    simp only [sessionToRecordRec, sessionToSessionRec, List.map_map, List.mem_map] at hk ⊢
    obtain ⟨rc', hrc', rfl⟩ := hk
    exact (hchains rc' hrc').elim
      (fun ⟨rc₀, hrc₀, heq⟩ => Or.inl ⟨rc₀, hrc₀, by simp [receiverChainToChainRec, heq]⟩)
      (fun hnew => Or.inr (by simp [receiverChainToChainRec, hnew]))

/-- On either branch of `PureCRecRel`, `CHist` implies that `rec` decodes to a version-4
`RecordRec` satisfying `RecRecvRkOk`. -/
theorem rcv_recRecvRkOk_entry_of_cRecRel
    {interpretation : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    {g : Ghost} {ms : List Move} {p : Participant} {rec : HwBytes}
    (hch : CHist interpretation r S g ms)
    (hcr : PureCRecRel interpretation r S g ms p rec) :
    ∃ rr : RecordRec, rec = recordBytes rr ∧ rr.current.sessionVersion = 4#32 ∧
      RecRecvRkOk rr := by
  have hof : ∀ {q st idx rr},
      ((DY.PersistentLocalState.getLocalState q idx : DY.Traceful DY.Libsignal.TripleRatchet.TRState).run
        (runTraceMoves r ms)).1 = some st →
      rec = recordBytes rr → TR.StateRel interpretation S g st rr →
      ∃ rr : RecordRec, rec = recordBytes rr ∧ rr.current.sessionVersion = 4#32 ∧
        RecRecvRkOk rr := fun hget hb hrel =>
    ⟨_, hb, congrArg SessionRec.sessionVersion hrel.2,
      TR.CHistStep.recRecvRkOk_of_cHist_frame hch
        (TR.mem_availableStates_of_trStateStoredAt r ms
          (TR.FreshSigma.at?_eq_some_of_getLocalState_some hget))
        hrel (fun _ hk => hk)⟩
  rcases hcr with htr | ⟨rfl, hp⟩
  · obtain ⟨_, _, _, _, hb, hget, _, hrel, _, _, _, _⟩ := htr p rec (by simp)
    exact hof hget hb hrel
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hget, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, hb, hrel, _⟩ := hp
    exact hof hget hb hrel

end RatchetAndEval

/-! ## `CHist` Step Reduction Across `DecryptBy` Moves -/

section HistStep

cref_open
open DY DY.Libsignal DY.Libsignal.TripleRatchet
open CryptoProofLib.Refinement (ExternInterpretation)
open Symbolic.Swarm.CREF.TR (StateRel)

abbrev HStE := PersistentGlobalState.State.ExecEntryT (PersistentLocalState.LocalState TRState)

theorem rcvHist_quietPre {r : ProtocolSetup} {ms₀ pre : List Move}
    (hpre : MovesFrom InvisibleNoEffect (runTraceMoves r ms₀) pre) :
    PureXplQuiet.QuietExt (runTraceMoves r ms₀) (runTraceMoves r (ms₀ ++ pre)) := by
  rw [TR.runTrace_append]
  exact PureXplQuiet.quietExt_of_movesFrom _ pre (movesFrom_mono (fun _ _ h => h.2) _ _ hpre)

theorem rcvHist_quietPost {r : ProtocolSetup} {ms₀ pre post : List Move} {m : Move}
    (hpost : MovesFrom InvisibleNoEffect (m.next (runTraceMoves r (ms₀ ++ pre))) post) :
    PureXplQuiet.QuietExt (runTraceMoves r (ms₀ ++ pre ++ [m]))
      (runTraceMoves r (ms₀ ++ (pre ++ m :: post))) := by
  rw [show ms₀ ++ (pre ++ m :: post) = ms₀ ++ pre ++ [m] ++ post by simp,
    TR.runTrace_append (ms₁ := ms₀ ++ pre ++ [m]), TR.runTrace_snoc]
  exact PureXplQuiet.quietExt_of_movesFrom _ post (movesFrom_mono (fun _ _ h => h.2) _ _ hpost)

private theorem mem_availableStates_iff_rcv {r₀ : ProtocolSetup} {tr : ExecTrace}
    {st : TRState} :
    st ∈ DY.Libsignal.Composed.Refinement.availableStates r₀ tr ↔
      ∃ i q, (setupTrace r₀).length ≤ i ∧
        Symbolic.Swarm.COMPOSED.CompTrace.TRStateStoredAt q st i tr := by
  unfold DY.Libsignal.Composed.Refinement.availableStates
    DY.Libsignal.Composed.Refinement.storedStates
    DY.Libsignal.Composed.Refinement.newIndices DY.ExecTrace.getLocalStateAt
  rw [List.mem_map]; constructor
  · rintro ⟨⟨q, st'⟩, hls, rfl⟩
    obtain ⟨i, hi, hsome⟩ := List.mem_filterMap.mp hls
    rw [List.mem_range'_1] at hi
    rcases hat : (tr.at? i : Option HStE) with _ | ⟨⟨q0, st0⟩⟩ <;> rw [hat] at hsome
    · cases hsome
    · injection hsome with h1; injection h1 with hq hst
      subst hq hst; exact ⟨i, q0, hi.1, hat⟩
  · rintro ⟨i, q, hlo, hat⟩
    have hlt : i < tr.length := by
      have := DY.Trace.at?_eq_some_implies_length_le (EntryT := HStE) tr i
      rwa [hat] at this
    refine ⟨⟨q, st⟩, List.mem_filterMap.mpr
      ⟨i, List.mem_range'_1.mpr ⟨hlo, by omega⟩, ?_⟩, rfl⟩
    rw [hat]; rfl

private theorem rcvHist_avail_cases {r : ProtocolSetup} {ms : List Move}
    {p : Participant} {m : Move} (hm : DecryptBy p m) :
    ∀ st ∈ DY.Libsignal.Composed.Refinement.availableStates r (runTraceMoves r (ms ++ [m])),
      st ∈ DY.Libsignal.Composed.Refinement.availableStates r (runTraceMoves r ms) ∨
        ((runTraceMoves r (ms ++ [m])).at? ((runTraceMoves r (ms ++ [m])).length - 1) :
          Option HStE) = some ⟨⟨p, st⟩⟩ := by
  let tr₀ := runTraceMoves r ms
  let AOL : ExecTrace → Prop := fun t =>
    ∀ st ∈ DY.Libsignal.Composed.Refinement.availableStates r t,
      st ∈ DY.Libsignal.Composed.Refinement.availableStates r tr₀ ∨
        (t.at? (t.length - 1) : Option HStE) = some ⟨⟨p, st⟩⟩
  have hNNS : ∀ {t}, Symbolic.Proofs.Swarm.CREF.TR.G1.StepWP.NoNewTRStore tr₀ t → AOL t :=
    fun hn st hst => by
      obtain ⟨i, q, hlo, hat⟩ := mem_availableStates_iff_rcv.mp hst
      exact .inl (mem_availableStates_iff_rcv.mpr ⟨i, q, hlo, hn q st i hat⟩)
  have hAppSt : ∀ {t st'},
      Symbolic.Proofs.Swarm.CREF.TR.G1.StepWP.NoNewTRStore tr₀ t →
      AOL (t.append (Symbolic.Swarm.COMPOSED.CompTrace.TRStE p st')) :=
    fun {t st'} hn st hst => by
      obtain ⟨i, q, hlo, hat⟩ := mem_availableStates_iff_rcv.mp hst
      rcases Symbolic.Swarm.COMPOSED.CompTrace.trStateStoredAt_append_same hat with
        ⟨_, hat0⟩ | ⟨_, rfl, rfl⟩
      · exact .inl (mem_availableStates_iff_rcv.mpr ⟨i, q, hlo, hn q st i hat0⟩)
      · right
        have hsub : (t.append
            (Symbolic.Swarm.COMPOSED.CompTrace.TRStE p st')).length - 1 = t.length := by
          simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2, Nat.add_sub_cancel]
        rw [hsub]; exact Trace.at?_append t _
  have hStep : ∀ {t} {E : Type} [DY.ExecTraceTypes.Has E] {e : E},
      Symbolic.Proofs.Swarm.CREF.TR.G1.StepWP.NoNewTRStore tr₀ t →
      (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) : Option HStE) = none →
      Symbolic.Proofs.Swarm.CREF.TR.G1.StepWP.NoNewTRStore tr₀ (t.append e) :=
    fun hn hnone =>
      Symbolic.Proofs.Swarm.CREF.TR.G1.StepWP.NoNewTRStore.trans hn
        (Symbolic.Proofs.Swarm.CREF.TR.G1.StepWP.NoNewTRStore.append_other hnone)
  have hTail : ∀ {t : ExecTrace} {stH : Nat} {st : TRState} {msg : TRSignalMsg}
      {c c' : DY.Libsignal.TripleRatchet.RecvChain} {seed pqSalt pt spqr' : DY.Bytes},
      DY.Libsignal.TripleRatchet.consumeMessageKey c msg.counter = some (seed, c') →
      Symbolic.Proofs.Swarm.CREF.TR.G1.StepWP.NoNewTRStore tr₀ t →
      AOL ((Symbolic.Proofs.Swarm.COMPOSED.CompStep.decryptTailAct p stH st msg c c'
        seed pqSalt pt spqr').run t).2.val :=
    fun hcons hn => Symbolic.Proofs.Swarm.COMPOSED.CompStep.step_decryptTail p _ _ _ _ _ _ _ _ _
      hcons hn (fun _ _ _ _ _ _ hn' => hStep hn' rfl)
      (fun _ _ _ hnS => hAppSt (hStep (hStep hnS rfl) rfl))
  have h0 : Symbolic.Proofs.Swarm.CREF.TR.G1.StepWP.NoNewTRStore tr₀ tr₀ :=
    Symbolic.Proofs.Swarm.CREF.TR.G1.StepWP.NoNewTRStore.refl tr₀
  match m, hm with
  | .decrypt _ stH msgH pqIdx spqrMsgIdx wrapped, rfl =>
    have htr₁ : runTraceMoves r (ms ++ [.decrypt p stH msgH pqIdx spqrMsgIdx wrapped]) =
        ((DY.Libsignal.TripleRatchet.messageDecrypt p stH msgH pqIdx spqrMsgIdx).run tr₀).2.val := by
      rw [TR.runTrace_snoc]; exact TR.RecvDec.run_bind_pure_val _ tr₀
    rw [htr₁]; change AOL _
    exact Symbolic.Proofs.Swarm.COMPOSED.CompStep.step_messageDecrypt p stH msgH pqIdx spqrMsgIdx
      (hNNS h0) (hNNS (hStep h0 rfl))
      (fun _ _ _ _ _ ht _ => ht.elim (fun h => h ▸ hNNS (hStep h0 rfl))
        (fun h => h ▸ hNNS (hStep (hStep h0 rfl) rfl)))
      (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hcons _ _ _ _ => hTail hcons (hStep h0 rfl))
      (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hcons _ _ _ _ =>
        hTail hcons (hStep (hStep (hStep (hStep h0 rfl) rfl) rfl) rfl))
  | .decryptSkipped _ stH msgH evH pqIdx spqrMsgIdx wrapped, rfl =>
    have htr₁ : runTraceMoves r
          (ms ++ [.decryptSkipped p stH msgH evH pqIdx spqrMsgIdx wrapped]) =
        ((DY.Libsignal.TripleRatchet.messageDecryptSkipped p stH msgH evH pqIdx
          spqrMsgIdx).run tr₀).2.val := by
      rw [TR.runTrace_snoc]; exact TR.RecvDec.run_bind_pure_val _ tr₀
    rw [htr₁]; change AOL _
    exact Symbolic.Proofs.Swarm.COMPOSED.CompStep.step_messageDecryptSkipped p stH msgH evH
      pqIdx spqrMsgIdx (hNNS h0) (fun _ _ _ _ _ => hNNS (hStep h0 rfl))
      (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
        hAppSt (hStep (hStep (hStep (hStep h0 rfl) rfl) rfl) rfl))

/-- Preserves `CHist` across a `DecryptBy p` move given `SkippedInstallByteFresh` preservation
and a `StateRel` / `Nodup` / `RecRecvRkOk` witness whenever the move appends a new state. -/
theorem rcvHist_snoc_of_parts {interpretation : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ms : List Move} {p : Participant} {m : Move}
    (hm : DecryptBy p m) (hch : CHist interpretation r S g ms)
    (hbf : TR.SkippedInstallByteFresh interpretation S g r ms →
      TR.SkippedInstallByteFresh interpretation S g r (ms ++ [m]))
    (hstore : ∀ newSt : TRState,
      ((runTraceMoves r (ms ++ [m])).at? ((runTraceMoves r (ms ++ [m])).length - 1) :
        Option HStE) = some ⟨⟨p, newSt⟩⟩ →
      ∃ rec' : RecordRec, StateRel interpretation S g newSt rec' ∧
        (rec'.current.receiverChains.map ChainRec.senderRatchetKey).Nodup ∧
        TR.CHistStep.RecRecvRkOk rec') :
    CHist interpretation r S g (ms ++ [m]) := by
  by_cases hs : ∃ newSt : TRState,
      ((runTraceMoves r (ms ++ [m])).at? ((runTraceMoves r (ms ++ [m])).length - 1) :
        Option HStE) = some ⟨⟨p, newSt⟩⟩
  · obtain ⟨newSt, hlast⟩ := hs
    obtain ⟨rec', hrel', hnd', hok'⟩ := hstore newSt hlast
    refine TR.CHistStep.cHist_step hch (fun st hst => ?_) hrel' hnd' hok' hbf
    exact (rcvHist_avail_cases hm st hst).elim Or.inl
      (fun h => by rw [hlast] at h; cases h; exact Or.inr rfl)
  · exact TR.CHistStep.cHist_of_noStore hch
      (fun st hst => (rcvHist_avail_cases hm st hst).elim id (fun h => absurd ⟨st, h⟩ hs)) hbf

/-- Discharges the stored-state hypothesis of `rcvHist_snoc_of_parts`. -/
theorem rcvHist_store_of_inv {interpretation : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ms : List Move} {p : Participant} {b : HwBytes}
    (hinv : TR.PureTRRecordStateInv interpretation r S (pureTrSlots r) g ms
      (fun q => if q = p then some b else none))
    (hrole : ∀ (st₁ st₂ : TRState) (i j : Nat),
      ((runTraceMoves r ms).at? i : Option HStE) = some ⟨⟨p, st₁⟩⟩ →
      ((runTraceMoves r ms).at? j : Option HStE) = some ⟨⟨p, st₂⟩⟩ →
      st₁.initiator = st₂.initiator)
    (hok : ∀ rec' : RecordRec, b = recordBytes rec' → TR.CHistStep.RecRecvRkOk rec') :
    ∀ newSt : TRState,
      ((runTraceMoves r ms).at? ((runTraceMoves r ms).length - 1) : Option HStE) =
        some ⟨⟨p, newSt⟩⟩ →
      ∃ rec' : RecordRec, StateRel interpretation S g newSt rec' ∧
        (rec'.current.receiverChains.map ChainRec.senderRatchetKey).Nodup ∧
        TR.CHistStep.RecRecvRkOk rec' := by
  intro newSt hlast
  obtain ⟨_, rec', st, stateIdx, hb, hget, hcur, hrel, _, _, _, hnd⟩ := hinv p b (by simp)
  have hat : ((runTraceMoves r ms).at? stateIdx : Option HStE) = some ⟨⟨p, st⟩⟩ :=
    TR.FreshSigma.at?_eq_some_of_getLocalState_some hget
  have hidx_eq : stateIdx = (runTraceMoves r ms).length - 1 := by
    have hlt : stateIdx < (runTraceMoves r ms).length := by
      have := Trace.at?_eq_some_implies_length_le (EntryT := HStE) (runTraceMoves r ms) stateIdx
      rwa [hat] at this
    by_contra hne
    sym_zeta_simp [isCurrentSnapshot_eq_at?] at hcur; rw [hat] at hcur
    simp only [List.all_eq_true] at hcur
    have hj := hcur ((runTraceMoves r ms).length - 1)
      (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
    rw [hlast] at hj; simp [hrole _ _ _ _ hlast hat] at hj
  rw [hidx_eq, hlast] at hat; cases hat
  exact ⟨rec', hrel, hnd.1, hok rec' hb⟩

end HistStep

/-! ## Accepting Block Shape, `PureRcvAcceptCall`, and `PureCRel` Assembly -/

section AcceptAssembly

open Symbolic.Swarm.TRREF.SpqrSemOf (spqrModelOf)

cref_open
open CryptoProofLib.Refinement (ExternInterpretation)
open DY.Libsignal.Refinement (ExternCryptoLawsHold)
open DY.Libsignal.TripleRatchet.Refinement (wireWhisperTag)
open DY.Libsignal.HwEvents DY.Libsignal.Rust
open CryptoGames CryptoGames.LibsignalSession CryptoGames.LibsignalSessionApi
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.E2E.Pqxdh.WireEntries.SymP3 (RecvWireGhost)
open Proofs.libsignal.Hooks2 (cryptoOf')
open Symbolic.Swarm.TRREF.EncodeRecordPqInj (encodeRecord_pq_inj_of_eq)

/-- Machine events emitted by an accepting whisper receive call. -/
abbrev rcvAccBlk (body : HwBytes) (mid : List MachineEvent) (sm : StateAndMessage) :
    List MachineEvent :=
  .recv (wireWhisperTag :: body) :: (mid ++ [.accept sm.message])

private theorem rcv_accMid_kinds {mid : List MachineEvent} {m : HwBytes}
    (hmid : mid = [] ∨ ∃ rb : HwBytes, rb.length = 32 ∧ mid = [.rng rb]) :
    ∀ e ∈ mid ++ [.accept m], eventKind e = .rng ∨ eventKind e = .accept := by
  rcases hmid with rfl | ⟨rb, -, rfl⟩ <;> simp [eventKind]

/-- `TRRecordCanon` without the `pendingPreKey = none` conjunct. -/
def TRRecordCanonPend (recBytes : HwBytes) : Prop :=
  ∃ sess : Session (List (BitVec 8)),
    TR.Pure.slots_RecordCanonical_Q TR.Pure.slots_NonEmptyV1Q recBytes sess ∧
    TR.Pure.slots_RecordInScopeP ⟨some sess⟩ ∧
    TR.Pure.slots_RecordScopeP TR.Pure.slots_NonEmptyV1Q ⟨some sess⟩ ∧
    sess.state.remoteIdentity.isSome ∧
    recBytes.length < 2 ^ 62 ∧
    recBytes.length < 2 ^ 32 - 2 ^ 20 ∧
    SpqrOooBounded sess.state.pqRatchetState

theorem ooo_of_trRecordCanonPend {recBytes : List (BitVec 8)}
    {gs : Session (List (BitVec 8))} (hcanonP : TRRecordCanonPend recBytes)
    (hrc : TR.Pure.slots_RecordCanonical_Q TR.Pure.slots_NonEmptyV1Q recBytes gs) :
    SpqrOooBounded gs.state.pqRatchetState ∧ gs.state.pqRatchetState.length < 2 ^ 32 := by
  obtain ⟨_, hrc₀, -, -, -, h62, -, hooo₀⟩ := hcanonP
  have hpq := encodeRecord_pq_inj_of_eq hrc₀.1 hrc.1 h62
  obtain ⟨-, -, _, _, _, _, _, hpqlen, _⟩ := hrc
  exact ⟨hpq ▸ hooo₀, hpqlen⟩

/-- Evaluation witness carried by `PureRcvAcceptCall`. -/
abbrev PureRcvEvalWitness (interpretation : ExternInterpretation) (r : ProtocolSetup)
    (p : Participant) (mid : List MachineEvent) (rec body : HwBytes)
    (sm : StateAndMessage) : Prop :=
  ∃ (g_rw : RecvWireGhost) (coins : BitVec 256),
    g_rw.who = (if p = r.alice then 0 else 1) ∧
    g_rw.wireBytes = wireWhisperTag :: body ∧
    TR.Pure.slots_RecordCanonical_Q TR.Pure.slots_NonEmptyV1Q rec g_rw.sess ∧
    ((coins = 0#256 ∧ mid = [] ∧
        Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepPure.recvWireMissFact
          (cryptoOf' interpretation) (Proofs.libsignal.SR.interpW interpretation)
          (spqrModelOf interpretation) g_rw) ∨
      (∃ rngBytes : List (BitVec 8), mid = [.rng rngBytes] ∧ rngBytes.length = 32 ∧
        coins = Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepPure.purePinCoins (some rngBytes) ∧
        (∀ msg, SignalMessage.tryFrom protoSignalCodec body = .ok msg →
          TR.PureRecvEval.pureDrawsCoins (cryptoOf' interpretation) g_rw.sess.state
            msg.senderRatchetKey = true))) ∧
    (∀ msg, SignalMessage.tryFrom protoSignalCodec body = .ok msg →
      TR.PureRecvEval.PureDecryptCoinsOk (cryptoOf' interpretation) g_rw.sess.state
        msg.senderRatchetKey coins) ∧
    TR.PureRecvEval.pureEvalRecvWireWithCoinsW (cryptoOf' interpretation)
      (Proofs.libsignal.SR.interpW interpretation) (spqrModelOf interpretation)
      g_rw coins = some (sm.state, sm.message)

/-- Hypothesis bundle for an accepting whisper receive call. -/
structure PureRcvAcceptCall (interpretation : ExternInterpretation) (r : ProtocolSetup)
    (S : OpaqueSymbolSemantics) (who : List Participant) (ok : Nat → Bool)
    (j : Nat) (p : Participant) (records : Participant → Option HwBytes)
    (sent accepted : List HwBytes) (opkUsed : Bool) (acc mid : List MachineEvent)
    (rec body : HwBytes) (sm : StateAndMessage) : Prop where
  hclean₀    : ∃ g ms, CleanBy interpretation r S who ok g ms acc
  hrel       : PureCRel interpretation r S who ok records sent accepted acc
  hopk       : COpkRelC interpretation r S who ok opkUsed acc
  hwho       : who[j]? = some p
  hj         : (callStarts acc).length = j
  hp         : p = r.alice ∨ p = r.bob
  hrec       : records p = some rec
  hne        : rec ≠ []
  hss        : SingleSession rec
  hlen       : rec.length < 2 ^ 32 - 2 ^ 20
  hpq        : PqFromHonest sent body
  hcanonP    : TRRecordCanonPend rec
  hrec4      : ∃ rr : RecordRec, rec = recordBytes rr ∧ rr.current.sessionVersion = 4#32
  hmid       : mid = [] ∨ ∃ rb : HwBytes, rb.length = 32 ∧ mid = [.rng rb]
  hstate_lt  : sm.state.length < 2 ^ 64
  hwc        : TR.Pure.WireRecCanon sm.state
  hcanon_out : sm.state.length < 2 ^ 32 - 2 ^ 20 → TR.Pure.TRRecordCanon r p sm.state
  heval      : PureRcvEvalWitness interpretation r p mid rec body sm

private theorem rcv_bks_rec_of_same_baseKey {r : ProtocolSetup} {records : Participant → Option HwBytes}
    {p : Participant} {rec st' : HwBytes} {rr₀ rr₁ : RecordRec} (hrec : records p = some rec)
    (hrr₀ : rec = recordBytes rr₀) (hrr₁ : st' = recordBytes rr₁)
    (hbase : rr₁.current.aliceBaseKey = rr₀.current.aliceBaseKey) :
    ∀ rr, (fun q => if q = p then some st' else records q) r.bob = some (recordBytes rr) →
      ∃ rr_old, records r.bob = some (recordBytes rr_old) ∧
        rr.current.aliceBaseKey = rr_old.current.aliceBaseKey := by
  intro rr hrr
  by_cases hp : r.bob = p
  · simp only [hp, ↓reduceIte, Option.some.injEq] at hrr
    have hab : rr.current.aliceBaseKey = rr₁.current.aliceBaseKey := by
      simpa [Symbolic.Swarm.CREF.TR.normPending, Symbolic.Swarm.CREF.TR.normPendingS] using
        congrArg (fun r : RecordRec => r.current.aliceBaseKey)
          (Symbolic.Swarm.CREF.TR.recordBytes_injective (hrr.symm.trans hrr₁))
    exact ⟨rr₀, by rw [hp, hrec, hrr₀], hab.trans hbase⟩
  · simp only [hp, ↓reduceIte] at hrr; exact ⟨rr, hrr, rfl⟩

private theorem rcv_invisible_runMoves {tr : ExecTrace} {ms : List Move}
    (h : MovesFrom InvisibleNoEffect tr ms) :
    (runMoves ms tr).2 = [] ∧ visActorsFrom ms tr = [] := by
  induction ms generalizing tr with
  | nil => exact ⟨rfl, rfl⟩
  | cons m ms ih =>
    obtain ⟨⟨hvis, _⟩, hms⟩ := h; obtain ⟨hrun, hact⟩ := ih hms
    exact ⟨by simp [runMoves, hvis, hrun], by simp [visActorsFrom, hvis, hact]⟩

theorem rcv_recordBytes_ne_nil₂ (rr : RecordRec) : recordBytes rr ≠ [] := by
  intro h
  dsimp only [recordBytes, msgField, DY.Libsignal.Refinement.encodeField] at h
  rw [Swarm.Phase0WholeFunctionBridge.paddedVarint_zero_of_lt_128 (by omega : 1 * 8 + 2 < 128)] at h
  nomatch h

variable (interpretation : ExternInterpretation)

/-- Across `pureEvalRecvWireWithCoinsW`, `rec_out` decodes to a `RecordRec` preserving
`current.aliceBaseKey`. -/
theorem rcv_evalRecvWireWithCoinsW_out_recordBytes
    {recBytes rec_out pt_out : HwBytes} {g : RecvWireGhost}
    {coins : BitVec 256} {rr₀ : RecordRec} (hrec : recBytes = recordBytes rr₀)
    (hcanon_q : TR.Pure.slots_RecordCanonical_Q TR.Pure.slots_NonEmptyV1Q recBytes g.sess)
    (hwc : TR.Pure.WireRecCanon rec_out)
    (hev : TR.PureRecvEval.pureEvalRecvWireWithCoinsW (cryptoOf' interpretation)
      (Proofs.libsignal.SR.interpW interpretation) (spqrModelOf interpretation) g coins =
      some (rec_out, pt_out)) :
    ∃ rr' : RecordRec, rec_out = recordBytes rr' ∧
      rr'.current.aliceBaseKey = rr₀.current.aliceBaseKey := by
  obtain ⟨_, msg, role, _, _, _, henc⟩ := TR.PureRecvEval.pureEvalRecvWireWithCoinsW_some_inv hev
  have hbytes_out := recordBytes_storedSession_decryptW_eq_encodeRecord
    (C := cryptoOf' interpretation) (W := Proofs.libsignal.SR.interpW interpretation)
    (S := spqrModelOf interpretation) hcanon_q hwc henc
  have hbk_in : rr₀.current.aliceBaseKey = g.sess.aliceBaseKey :=
    congrArg (fun r : RecordRec => r.current.aliceBaseKey)
      (TR.PureRecvEval.rec_eq_sessionToRecordRec_of_pureCanonical_Q hrec hcanon_q)
  refine ⟨_, hbytes_out.symm, ?_⟩
  rcases Symbolic.Swarm.TRREF.GrowthRecordPure.storedSession_decryptW_post_pure
      (cryptoOf' interpretation) (Proofs.libsignal.SR.interpW interpretation)
      (Symbolic.Swarm.TRREF.GrowthRecordPure.pureSpqr (spqrModelOf interpretation))
      TR.PureRecvEval.pureSerializeRole msg role.peer role coins g.sess with
    heq | ⟨_, _, heq, _⟩ <;>
    exact (congrArg (fun s => s.aliceBaseKey) heq).trans hbk_in.symm

/-- Under `XplBlock` for a receive block, `RoleFaithful` implies `DeltaFaithful`. -/
theorem rcv_deltaFaithful_of_roleFaithful
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {who : List Participant}
    {g : Ghost} {ms₀ δ : List Move} {acc blk : List MachineEvent} {p : Participant}
    (hB : XplBlock interpretation r S who g ms₀ δ acc blk) (hshape : RecvBlockShape blk)
    (hrf : RoleFaithful r who (ms₀ ++ δ)) (hwho : who[(callStarts acc).length]? = some p) :
    DeltaFaithful p (runTraceMoves r ms₀) δ := by
  obtain ⟨body, hhd⟩ := hshape.head
  have hne : blk ≠ [] := by rintro rfl; simp at hhd
  have hhead_ok : ∀ e ∈ blk.head?, eventKind e = .recv ∨ eventKind e = .pt := fun e he => by
    rw [hhd, Option.mem_def, Option.some.injEq] at he; subst he; exact Or.inl rfl
  have htail_ok : ∀ e ∈ blk.tail,
      eventKind e ≠ .recv ∧ eventKind e ≠ .pt ∧ eventKind e ≠ .leak := fun e he => by
    rcases hshape.tail e he with h | h <;> rw [h] <;> exact ⟨by rintro ⟨⟩, by rintro ⟨⟩, by rintro ⟨⟩⟩
  obtain ⟨pre, m, post, rfl, hpre, ⟨_, _, hm_rel⟩, hpost⟩ := xpl_oneMove hB hhead_ok hne htail_ok
  obtain ⟨hpre_vis, hpre_act⟩ := rcv_invisible_runMoves hpre
  obtain ⟨_, hpost_act⟩ := rcv_invisible_runMoves hpost
  obtain ⟨t_blk, rfl⟩ : ∃ t_blk, blk = .recv (wireWhisperTag :: body) :: t_blk := by
    cases blk with
    | nil => simp at hhd
    | cons e t_blk => simp only [List.head?_cons, Option.some.injEq] at hhd; exact ⟨t_blk, by rw [hhd]⟩
  obtain ⟨v, hv, hvk, _⟩ := xpl_head_entry hm_rel rfl
  have hnot_leak : ¬ LeakKind m := by
    have hrk := xpl_recvHeadKind m (runMoves pre (runTraceMoves r ms₀)).1 hv hvk
    cases m <;> first | exact not_false | exact False.elim hrk
  have hidx : (ms₀ ++ (pre ++ m :: post))[ms₀.length + pre.length]? = some m := by
    rw [← List.append_assoc, ← List.length_append (as := ms₀) (bs := pre),
      List.getElem?_append_right (Nat.le_refl _)]; simp
  have htake : (ms₀ ++ (pre ++ m :: post)).take (ms₀.length + pre.length) = ms₀ ++ pre := by
    rw [← List.append_assoc, ← List.length_append (as := ms₀) (bs := pre), List.take_left]
  have hcc : callCount (runVis r (ms₀ ++ pre)) = (callStarts acc).length := by
    rw [runVis_append, hpre_vis, List.append_nil]; exact matchedPrefix_callCount_eq hB.pre
  unfold DeltaFaithful
  rw [visActorsFrom_append, hpre_act, List.nil_append]
  simp only [visActorsFrom, hpost_act, List.append_nil]
  intro a ha; cases (List.mem_replicate.mp ha).2
  cases hact : moveActor m with
  | none => exact Or.inl rfl
  | some q =>
    have hparty : m.party? = some q := by
      have : moveActor m = m.party? := by cases m <;> first | rfl | exact False.elim (hnot_leak trivial)
      rwa [← this]
    have hrf_m := hrf (ms₀.length + pre.length) m q hidx hparty
    rw [htake, hcc, hwho] at hrf_m
    exact Or.inr (Or.inr (congrArg some (Option.some.inj hrf_m).symm))

/-- Derives `TRRecordCanonPend rec` and a version-4 `RecordRec` witness from `PureCRel`. -/
theorem rcv_canonPend_of_pureCRel {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    {who : List Participant} {ok : Nat → Bool}
    {records : Participant → Option HwBytes} {sent accepted : List HwBytes}
    {acc : List MachineEvent} {p : Participant} {rec : HwBytes}
    (hclean₀ : ∃ g ms, CleanBy interpretation r S who ok g ms acc)
    (hrel : PureCRel interpretation r S who ok records sent accepted acc)
    (hrec : records p = some rec) (hss : SingleSession rec)
    (hlen : rec.length < 2 ^ 32 - 2 ^ 20) :
    TRRecordCanonPend rec ∧
      ∃ rr : RecordRec, rec = recordBytes rr ∧ rr.current.sessionVersion = 4#32 := by
  obtain ⟨_, _, hc₀⟩ := hclean₀
  have hooo := hrel.oooAll p rec hrec
  rcases pureCRecRelH_single (hrel.recs hc₀ p rec hrec).2.2 hss with htr | ⟨_, hp⟩
  · obtain ⟨_, rr, _, _, hb, _, _, hst_rel, _, hcanon, _, _⟩ := htr p rec (by simp)
    obtain ⟨sess, hq, hs, hsq, hrem, h62, _, h32, hooo'⟩ := hcanon hlen
    exact ⟨⟨sess, hq, hs, hsq, hrem, h62, h32, hooo'⟩, rr, hb,
      congrArg SessionRec.sessionVersion hst_rel.2⟩
  · obtain ⟨sess, _, _, _, _, _, _, _, _, _, _, hcanon, hscope, hscopeP, _, _, _, _, _, _,
      _, _, _, _, hrem, _, _, _, _, _, _, _, _, _, _, _, rr, hb, hst_rel, _⟩ := hp
    exact ⟨⟨sess, hcanon, hscope, hscopeP, by rw [hrem]; rfl, by omega, hlen,
        by rw [← TR.PureRecvEval.pqStateOf_of_pureCanonical_Q hcanon]; exact hooo⟩,
      rr, hb, congrArg SessionRec.sessionVersion hst_rel.2⟩

theorem rcv_cleanBy_reject {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    {who : List Participant} {ok : Nat → Bool} {g : Ghost} {ms : List Move}
    {acc : List MachineEvent} {body : HwBytes} {ds : List HwBytes}
    (hc : Clean interpretation r S who ok g ms acc)
    (hok : ok (callStarts acc).length = false) :
    Clean interpretation r S who ok g (ms ++ [Move.reject (ds.map List.length)])
      (acc ++ (.recv (wireWhisperTag :: body) :: ds.map MachineEvent.rng)) := by
  have hcc_ms := matchedPrefix_callCount_eq hc.1.1
  have hds_cs : callStarts (ds.map MachineEvent.rng) = [] := by
    induction ds with
    | nil => rfl
    | cons _ _ ih => exact ih
  have hpath_ext : PathFaithful interpretation r S g ms
      (acc ++ (.recv (wireWhisperTag :: body) :: ds.map MachineEvent.rng)) := by
    intro i m promote b p hi hpath hcs hparse
    have hcs_app : callStarts (acc ++ (.recv (wireWhisperTag :: body) :: ds.map MachineEvent.rng)) =
        callStarts acc ++ [.recv (wireWhisperTag :: body)] := by
      unfold callStarts; rw [List.filter_append]
      exact congrArg (callStarts acc ++ ·)
        (show MachineEvent.recv (wireWhisperTag :: body) ::
            callStarts (ds.map MachineEvent.rng) = _ by rw [hds_cs])
    rw [hcs_app] at hcs
    by_cases hk : callCount (runVis r (ms.take i)) < (callStarts acc).length
    · rw [List.getElem?_append_left hk] at hcs
      exact hc.1.1.2.2.2.1 i m promote b p hi hpath hcs hparse
    · have hk_lt := (List.getElem?_eq_some_iff.mp hcs).1
      simp only [List.length_append, List.length_singleton] at hk_lt
      have hk_eq : callCount (runVis r (ms.take i)) = (callStarts acc).length := by omega
      rw [hk_eq, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
        List.getElem?_cons_zero, Option.some.injEq, MachineEvent.recv.injEq] at hcs
      subst hcs; rw [xpl_parsePreKeyWire_whisper] at hparse; cases hparse
  refine ⟨⟨Symbolic.Swarm.Leaves.IC12Stage1MP.matchedPrefix_snoc_reject (wireWhisperTag :: body)
      ds hc.1.1 hpath_ext,
    outcomeFaithful_snoc_reject (ds.map List.length) hc.1.2 (by rwa [hcc_ms])⟩,
    not_readCollision_append_noAccept hc.2 (fun e he _ heq => by
      subst heq; simp only [List.mem_cons, List.mem_map] at he
      rcases he with h | ⟨_, _, h⟩ <;> cases h)
      (fun _ hm _ _ hc_m => by simp only [List.mem_singleton] at hm; subst hm; exact hc_m)⟩

theorem rcv_rep_of_clean {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    {who : List Participant} {ok : Nat → Bool} {g : Ghost} {ms₀ pre post : List Move}
    {m : Move} {acc mid : List MachineEvent} {body : HwBytes} {sm : StateAndMessage}
    {t : DY.Bytes}
    (hc : Clean interpretation r S who ok g (ms₀ ++ (pre ++ m :: post))
      (acc ++ rcvAccBlk body mid sm))
    (hB : XplBlock interpretation r S who g ms₀ (pre ++ m :: post) acc (rcvAccBlk body mid sm))
    (hpre : MovesFrom InvisibleNoEffect (runTraceMoves r ms₀) pre)
    (hpost : MovesFrom InvisibleNoEffect (m.next (runMoves pre (runTraceMoves r ms₀)).1) post)
    (ht : rcvMoveTerm (runTraceMoves r (ms₀ ++ pre)) m = some t) :
    t ∈ recvRepresentations interpretation r S g (ms₀ ++ pre) body := by
  have hpre_vis := (rcv_invisible_runMoves hpre).1
  have hpost_vis := (rcv_invisible_runMoves hpost).1
  have hvis_all : runVis r (ms₀ ++ (pre ++ m :: post)) =
      runVis r ms₀ ++ m.vis (runTraceMoves r (ms₀ ++ pre)) := by
    rw [runVis_append, b5_runMoves_append_snd, hpre_vis, List.nil_append,
      runMoves_cons_snd, hpost_vis, List.append_nil, TR.runTrace_append]
  have hlen_acc := hB.pre.2.2.2.2.2.length_eq
  have hbv : List.Forall₂ (EventMatchesEntry interpretation r S g)
      (rcvAccBlk body mid sm) (m.vis (runTraceMoves r (ms₀ ++ pre))) := by
    have hm := hB.matched
    rw [b5_runMoves_append_snd, hpre_vis, List.nil_append,
      runMoves_cons_snd, hpost_vis, List.append_nil] at hm
    rwa [TR.runTrace_append]
  have hrf_all := hc.matched.2.2.2.2.1
  clear hc hB hpre hpost hpre_vis hpost_vis
  have hwrap : ∀ stateIdx msgIdx wrapped,
      (runTraceMoves r (ms₀ ++ pre)).getMessageSentAt msgIdx = some t →
      m.vis (runTraceMoves r (ms₀ ++ pre)) =
        decVis (runTraceMoves r (ms₀ ++ pre)) (m.next (runTraceMoves r (ms₀ ++ pre)))
          stateIdx msgIdx wrapped ++
          exposures (runTraceMoves r (ms₀ ++ pre)) (m.next (runTraceMoves r (ms₀ ++ pre))) →
      t ∈ recvRepresentations interpretation r S g (ms₀ ++ pre) body := by
    intro stateIdx msgIdx wrapped hget hmvis
    cases wrapped with
    | false =>
      let v₀ : VisEntry := ⟨.recv, [t], .whisper, none⟩
      obtain ⟨_, hmvis_cons⟩ : ∃ vs, m.vis (runTraceMoves r (ms₀ ++ pre)) = v₀ :: vs := by
        rw [hmvis]; unfold decVis; rw [hget]; exact ⟨_, rfl⟩
      have hmem_zip : (MachineEvent.recv (wireWhisperTag :: body), v₀) ∈
          (acc ++ rcvAccBlk body mid sm).zip (runVis r (ms₀ ++ (pre ++ m :: post))) := by
        rw [hvis_all, hmvis_cons, List.zip_append hlen_acc]
        exact List.mem_append_right _ List.mem_cons_self
      exact ⟨Trace.MessageSentAt_implies_AttackerKnows _ t msgIdx
          ((Trace.MessageSentAt_eq_getMessageSentAt t msgIdx _).mpr hget),
        (hrf_all _ hmem_zip rfl).2⟩
    | true =>
      obtain ⟨_, hmvis_cons⟩ : ∃ vs, m.vis (runTraceMoves r (ms₀ ++ pre)) =
          ⟨.recv, [t], .preKeyInner (sessionBaseKeys (runTraceMoves r (ms₀ ++ pre)) stateIdx),
            none⟩ :: vs := by rw [hmvis]; unfold decVis; rw [hget]; exact ⟨_, rfl⟩
      rw [hmvis_cons] at hbv
      match hbv with
      | .cons hhead _ =>
        obtain ⟨_, _, _, _, hpf, _⟩ := hhead
        change parsePreKeyWire (wireWhisperTag :: body) = some _ at hpf
        rw [parsePreKeyWire_whisperTag_none] at hpf; cases hpf
  cases m with
  | decrypt _ stateIdx msgIdx _ _ wrapped => exact hwrap stateIdx msgIdx wrapped ht rfl
  | decryptSkipped _ stateIdx msgIdx _ _ _ wrapped => exact hwrap stateIdx msgIdx wrapped ht rfl
  | _ => simp [rcvMoveTerm, Move.decryptMsgIdx?] at ht

theorem rcv_not_recvCollision_of_clean {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    {who : List Participant} {ok : Nat → Bool} {g : Ghost} {ms₀ pre post : List Move}
    {m : Move} {acc mid : List MachineEvent} {body : HwBytes} {sm : StateAndMessage}
    {t : DY.Bytes}
    (hc : Clean interpretation r S who ok g (ms₀ ++ (pre ++ m :: post))
      (acc ++ rcvAccBlk body mid sm))
    (hB : XplBlock interpretation r S who g ms₀ (pre ++ m :: post) acc (rcvAccBlk body mid sm))
    (hpre : MovesFrom InvisibleNoEffect (runTraceMoves r ms₀) pre)
    (hmid : mid = [] ∨ ∃ rb : HwBytes, rb.length = 32 ∧ mid = [.rng rb])
    (ht : rcvMoveTerm (runTraceMoves r (ms₀ ++ pre)) m = some t) :
    ¬ RecvCollision interpretation r S g (ms₀ ++ pre) t :=
  not_recvCollision_of_not_readCollision hc.not_readCollision hB.pre.2.2.2.2.2
    (rcv_invisible_runMoves hpre).1
    (by rcases hmid with rfl | ⟨rb, -, rfl⟩ <;> rfl) (Or.inl ⟨rfl, rfl⟩) ht

theorem rcv_oooOK_of_pureAccept {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    {who : List Participant} {ok : Nat → Bool} {j : Nat} {p : Participant}
    {records : Participant → Option HwBytes} {sent accepted : List HwBytes} {opkUsed : Bool}
    {acc mid : List MachineEvent} {rec body : HwBytes} {sm : StateAndMessage}
    (hC : PureRcvAcceptCall interpretation r S who ok j p records sent accepted opkUsed acc mid
      rec body sm) :
    SpqrOooBounded (pqStateOf sm.state) := by
  obtain ⟨g, coins, _, _, hrcq, _, _, hev⟩ := hC.heval
  obtain ⟨hooo, hpqlen⟩ := ooo_of_trRecordCanonPend hC.hcanonP hrcq
  obtain ⟨_, msg, role, _, _, _, henc⟩ := TR.PureRecvEval.pureEvalRecvWireWithCoinsW_some_inv hev
  rw [TR.PureRecvEval.pqStateOf_eq_of_pureWireRecCanon hC.hwc henc]
  exact Symbolic.Swarm.TRREF.GrowthRecordPure.spqrOooBounded_recvWire_storedSession
    (cryptoOf' interpretation) (Proofs.libsignal.SR.interpW interpretation) interpretation
    TR.PureRecvEval.pureSerializeRole msg role.peer role coins g.sess hooo hpqlen

theorem rcv_bkaOK_of_pureAccept {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    {who : List Participant} {ok : Nat → Bool} {j : Nat} {p : Participant}
    {records : Participant → Option HwBytes} {sent accepted : List HwBytes} {opkUsed : Bool}
    {acc mid : List MachineEvent} {rec body : HwBytes} {sm : StateAndMessage}
    (hC : PureRcvAcceptCall interpretation r S who ok j p records sent accepted opkUsed acc mid
      rec body sm) :
    BobRecordBaseKeyInAccepted r (fun q => if q = p then some sm.state else records q) accepted ∧
    PureBobKyberNone r (fun q => if q = p then some sm.state else records q) ∧
    (∀ rr' : RecordRec,
      (fun q => if q = p then some sm.state else records q) r.bob = some (recordBytes rr') →
      ∃ rr : RecordRec, records r.bob = some (recordBytes rr) ∧
        rr'.current.aliceBaseKey = rr.current.aliceBaseKey) := by
  obtain ⟨g_rw, coins, _, _, hrcq, _, _, hev⟩ := hC.heval
  obtain ⟨rr₀, hrec_rr₀, _⟩ := hC.hrec4
  obtain ⟨rr', hsm_rr', hbk_eq⟩ :=
    rcv_evalRecvWireWithCoinsW_out_recordBytes interpretation hrec_rr₀ hrcq hC.hwc hev
  have hbks := rcv_bks_rec_of_same_baseKey (r := r) hC.hrec hrec_rr₀ hsm_rr' hbk_eq
  refine ⟨fun rr hrr => let ⟨rr_old, hro, hbk⟩ := hbks rr hrr; hbk ▸ hC.hrel.bka rr_old hro,
    fun rr hrr => ?_, hbks⟩
  by_cases hbp : r.bob = p
  · subst hbp; simp only [↓reduceIte, Option.some.injEq] at hrr
    obtain ⟨_, msg, role, _, _, _, henc⟩ := TR.PureRecvEval.pureEvalRecvWireWithCoinsW_some_inv hev
    dsimp only at henc
    have ⟨_, hbs_in⟩ := TR.PureRecvEval.recordBytes_sessionToRecordRecPending_of_pureCanonical_Q hrcq
    have hkyb0 : g_rw.sess.pendingKyberPreKey = none :=
      (sessionToRecordRecPending_pendingKyberPreKey_eq_none_iff g_rw.sess).mp
        (hC.hrel.bkn (TR.RecvDecStep.sessionToRecordRecPending g_rw.sess) (hbs_in ▸ hC.hrec))
    obtain ⟨_, _, _, _, _, h62, _⟩ := hC.hwc
    rcases Symbolic.Swarm.TRREF.GrowthRecordPure.storedSession_decryptW_post_pure
        (cryptoOf' interpretation) (Proofs.libsignal.SR.interpW interpretation)
        (Symbolic.Swarm.TRREF.GrowthRecordPure.pureSpqr (spqrModelOf interpretation))
        TR.PureRecvEval.pureSerializeRole msg role.peer role coins g_rw.sess with
      heq | ⟨_, _, heq, _, _⟩
    · exact pendingKyberPreKey_eq_none_of_encodeRecord_lt henc (by omega)
        ((congrArg (fun s => s.pendingKyberPreKey) heq).trans hkyb0) hrr
    · exact pendingKyberPreKey_eq_none_of_encodeRecord_lt henc (by omega)
        (congrArg (fun s => s.pendingKyberPreKey) heq) hrr
  · simp only [hbp, ↓reduceIte] at hrr; exact hC.hrel.bkn rr hrr

theorem rcv_state_ne_nil_of_pureAccept {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    {who : List Participant} {ok : Nat → Bool} {j : Nat} {p : Participant}
    {records : Participant → Option HwBytes} {sent accepted : List HwBytes} {opkUsed : Bool}
    {acc mid : List MachineEvent} {rec body : HwBytes} {sm : StateAndMessage}
    (hC : PureRcvAcceptCall interpretation r S who ok j p records sent accepted opkUsed acc mid
      rec body sm) :
    sm.state ≠ [] := by
  obtain ⟨_, hrec_rr₀, _⟩ := hC.hrec4
  obtain ⟨_, _, _, _, hrcq, _, _, hev⟩ := hC.heval
  obtain ⟨rr', hsm_rr', _⟩ :=
    rcv_evalRecvWireWithCoinsW_out_recordBytes interpretation hrec_rr₀ hrcq hC.hwc hev
  exact hsm_rr' ▸ rcv_recordBytes_ne_nil₂ rr'

/-- From `PureRcvAcceptCall`, `CHist`, and `PureCRecRel`, any `RecordRec` decoding `sm.state`
satisfies `RecRecvRkOk`. -/
theorem rcv_recRecvRkOk_of_pureAccept (hEq : ExternCryptoLawsHold interpretation)
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {who : List Participant} {ok : Nat → Bool}
    {j : Nat} {p : Participant} {records : Participant → Option HwBytes}
    {sent accepted : List HwBytes} {opkUsed : Bool} {acc mid : List MachineEvent}
    {rec body : HwBytes} {sm : StateAndMessage} {g₀ : Ghost} {ms₀ : List Move}
    (hC : PureRcvAcceptCall interpretation r S who ok j p records sent accepted opkUsed acc mid
      rec body sm)
    (hch₀ : CHist interpretation r S g₀ ms₀) (hcr₀ : PureCRecRel interpretation r S g₀ ms₀ p rec) :
    ∀ rec' : RecordRec, sm.state = recordBytes rec' → TR.CHistStep.RecRecvRkOk rec' := by
  obtain ⟨_, hrec_rr₀, _, hok₀⟩ := rcv_recRecvRkOk_entry_of_cRecRel hch₀ hcr₀
  obtain ⟨_, _, _, _, hrcq, _, _, hev⟩ := hC.heval
  exact recRecvRkOk_of_evalRecvWireWithCoinsW interpretation hEq (fun _ b => b) (fun _ b => b)
    (Proofs.libsignal.SR.interpW interpretation) (spqrModelOf interpretation)
    hrec_rr₀ hok₀ hrcq hC.hwc hev

/-- Assembles `PureCRel` and `COpkRelC` across an accepting whisper block `rcvAccBlk body mid sm`. -/
theorem rcv_accept_pureCRel_of_parts {r : ProtocolSetup} (_hwf : ProtocolSetupWF r)
    {S : OpaqueSymbolSemantics} {who : List Participant} {ok : Nat → Bool}
    {j : Nat} {p : Participant} {records : Participant → Option HwBytes}
    {sent accepted : List HwBytes} {opkUsed : Bool} {acc mid : List MachineEvent}
    {rec body : HwBytes} {sm : StateAndMessage}
    (hrel : PureCRel interpretation r S who ok records sent accepted acc)
    (hopk : COpkRelC interpretation r S who ok opkUsed acc)
    (hwho : who[j]? = some p) (hj : (callStarts acc).length = j)
    (hp : p = r.alice ∨ p = r.bob) (hrec : records p = some rec) (hss : SingleSession rec)
    (hmid : mid = [] ∨ ∃ rb : HwBytes, rb.length = 32 ∧ mid = [.rng rb])
    (hooo' : SpqrOooBounded (pqStateOf sm.state))
    (hbka' : BobRecordBaseKeyInAccepted r (fun q => if q = p then some sm.state else records q) accepted ∧
      PureBobKyberNone r (fun q => if q = p then some sm.state else records q) ∧
      ∀ rr' : RecordRec,
        (fun q => if q = p then some sm.state else records q) r.bob = some (recordBytes rr') →
        ∃ rr : RecordRec, records r.bob = some (recordBytes rr) ∧
          rr'.current.aliceBaseKey = rr.current.aliceBaseKey)
    (hnew : ∀ g ms₀ δ,
      CleanBy interpretation r S who ok g (ms₀ ++ δ) (acc ++ rcvAccBlk body mid sm) →
      XplBlock interpretation r S who g ms₀ δ acc (rcvAccBlk body mid sm) →
      OneMove (RecvStep p (rcvAccBlk body mid sm)) (runTraceMoves r ms₀) δ →
      CHistBy interpretation r S g ms₀ → PureCRecRel interpretation r S g ms₀ p rec →
      TR.TRNsBound r ms₀ sent →
      sm.state ≠ [] ∧ PureCRecRel interpretation r S g (ms₀ ++ δ) p sm.state ∧
        TR.TRNsBound r (ms₀ ++ δ) sent)
    (hhist : ∀ g ms₀ δ,
      CleanBy interpretation r S who ok g (ms₀ ++ δ) (acc ++ rcvAccBlk body mid sm) →
      XplBlock interpretation r S who g ms₀ δ acc (rcvAccBlk body mid sm) →
      OneMove (RecvStep p (rcvAccBlk body mid sm)) (runTraceMoves r ms₀) δ →
      CHistBy interpretation r S g ms₀ → PureCRecRel interpretation r S g ms₀ p rec →
      TR.TRNsBound r ms₀ sent → PureCRecRel interpretation r S g (ms₀ ++ δ) p sm.state →
      CHist interpretation r S g (ms₀ ++ δ)) :
    PureCRel interpretation r S who ok
        (fun q => if q = p then some sm.state else records q) sent accepted
        (acc ++ rcvAccBlk body mid sm) ∧
      COpkRelC interpretation r S who ok opkUsed (acc ++ rcvAccBlk body mid sm) := by
  have hwho_cs : who[(callStarts acc).length]? = some p := by rw [hj, hwho]
  have hhead : ∀ e ∈ (rcvAccBlk body mid sm).head?, eventKind e = .recv ∨ eventKind e = .pt :=
    fun e he => by
      simp only [rcvAccBlk, List.head?_cons, Option.mem_def, Option.some.injEq] at he
      subst he; exact Or.inl rfl
  have hmid_kinds := rcv_accMid_kinds (m := sm.message) hmid
  have hshape : RecvBlockShape (rcvAccBlk body mid sm) :=
    ⟨⟨body, rfl⟩, fun e he => hmid_kinds e (by simpa using he),
      by rcases hmid with rfl | ⟨rb, -, rfl⟩ <;> simp⟩
  refine ⟨{
    oooAll := cOOO_step_update hrel.oooAll hooo'
    sendsFit := TR.sendsFit_append hrel.sendsFit fun b hb => by
      rcases List.mem_cons.mp hb with h | h
      · cases h
      · rcases hmid_kinds (.send b) h with h1 | h1 <;> cases h1
    bka := hbka'.1
    bkn := hbka'.2.1
    clean := fun g ms hc_ext => ?_
  }, ?_⟩
  · have hmp := hc_ext.matched
    obtain ⟨ms₀, δ, rfl, hpre, hmatch⟩ :=
      matchedPrefix_split hmp hhead (matchedPrefix_prefix_reachable hmp)
    have hc₀ : Clean interpretation r S who ok g ms₀ acc :=
      clean_prefix hpre.2.2.2.2.2.length_eq hc_ext
    obtain ⟨⟨hrecs₀, hbook₀, hch₀, hrole₀⟩, hbks₀⟩ := hrel.clean g ms₀ hc₀
    have hB : XplBlock interpretation r S who g ms₀ δ acc (rcvAccBlk body mid sm) :=
      ⟨hpre, hmp.2.1, hmatch⟩
    have hdf := rcv_deltaFaithful_of_roleFaithful interpretation hB hshape hc_ext.matched.2.2.1 hwho_cs
    have h1 := xplInv_recv hB hdf hshape
    have hrr₀ := pureCRecRelH_single (hrecs₀ p rec hrec).2.2 hss
    obtain ⟨hst, hrel', hns'⟩ := hnew g ms₀ δ hc_ext hB h1 ⟨hch₀, hrole₀⟩ hrr₀ hbook₀.2.1
    refine ⟨⟨fun q b hb => ?_, rcv_book h1 hmid_kinds hbook₀ hns',
      hhist g ms₀ δ hc_ext hB h1 ⟨hch₀, hrole₀⟩ hrr₀ hbook₀.2.1 hrel',
      by rw [TR.runTrace_append]
         exact roleSnapshots_of_oneMove (fun _ _ hm h0 => roleSnapshots_of_recvMove hm.2.1 h0)
           h1 hrole₀⟩,
      bks_xplBlock_recv hB hdf hshape hbka'.2.2 hbks₀⟩
    by_cases hq : q = p
    · subst hq; simp only [↓reduceIte, Option.some.injEq] at hb; subst hb
      exact ⟨hp, hst, Or.inl hrel'⟩
    · simp only [hq, ↓reduceIte] at hb
      obtain ⟨hq', hb', hrq⟩ := hrecs₀ q b hb
      exact ⟨hq', hb', pureCRecRelH_mono (fun _ => rcv_frame_other h1 hq) hrq⟩
  · refine cOpkRelC_of_no_opkNamed_recv hopk id (fun e he => .inl (by cases he; rfl))
      (fun _ _ hmp => matchedPrefix_prefix_reachable hmp) fun b hb => ?_
    have hb_eq : b = wireWhisperTag :: body := by
      rcases hmid with rfl | ⟨rb, _, rfl⟩ <;> simp [rcvAccBlk, List.mem_cons] at hb <;> exact hb
    subst hb_eq; exact not_opkNamed_true_of_parsePreKeyWire_none rfl

end AcceptAssembly

end Symbolic.Swarm.CREF.CliPureRcv.RecvWirePure
