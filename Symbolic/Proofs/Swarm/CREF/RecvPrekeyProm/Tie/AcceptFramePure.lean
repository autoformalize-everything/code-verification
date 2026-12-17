/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.CREF.RecvWire.RcvByPure -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.SendWire.WhisperPureA -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.RoleSnapshots -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.PureCanon -- proof-setup: allow-public-import
public import Symbolic.Proofs.SR.SendSpecWPure -- proof-setup: allow-public-import
public import Symbolic.Proofs.Hooks2.BridgeXPure -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.SessionPrimsPure -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Cli.RetiredModelTraces -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.RecvPrekeyNew.AcceptHypsPure
public import Symbolic.Proofs.Swarm.CREF.CBad -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Cli.RetiredTraceExplanation -- proof-setup: allow-public-import
import Symbolic.Proofs.Refinement.RecordBytesBridge
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.Swarm.CREF.TR.RecvRep

/-!
# Promoted Prekey Receive Bookkeeping State and Basic Helpers

Defines `PromTurn`, `PromBinAcceptOut`, role-snapshot preservation, and tag,
`recvRepresentations`, and `callCount` lemmas for promoted prekey receive steps.
-/

public section

set_option autoImplicit false

cref_hide_foreign_instances

namespace Symbolic.Swarm.CREF.CliPure.RecvPrekeyProm

cref_open
open Symbolic.Swarm.CREF

theorem prom_roleSnapshots_of_oneMove_recv {r : ProtocolSetup} {p : Participant}
    {blk : List MachineEvent} {tr : ExecTrace} {δ : List Move}
    (hone : OneMove (RecvStep p blk) tr δ) (h0 : RoleSnapshots r tr) :
    RoleSnapshots r (runMoves δ tr).1 :=
  roleSnapshots_of_oneMove (fun _ _ hm h => roleSnapshots_of_recvMove hm.2.1 h) hone h0

end Symbolic.Swarm.CREF.CliPure.RecvPrekeyProm

namespace Symbolic.Swarm.CREF.CliPure

cref_open
open CryptoGames CryptoGames.LibsignalSession CryptoGames.LibsignalSessionApi
open CryptoVerification
open CryptoProofLib.Refinement (ExternInterpretation)
open DY.Libsignal.HwEvents (MachineEvent StateAndMessage)
open DY.Libsignal.TripleRatchet.Refinement (wireWhisperTag)

/-- Per-turn bookkeeping state for promote calls. -/
structure PromTurn where
  records : Participant → Option HwBytes
  sent : List HwBytes
  accepted : List HwBytes
  opkUsed : Bool

/-- Structured witness of an accepting promote-call output. -/
structure PromBinAcceptOut (interpretation : ExternInterpretation) (r : ProtocolSetup)
    (rec b : HwBytes) (mid : List MachineEvent) (sm : StateAndMessage)
    (pf : PreKeyFields) (sess sess' : Session (List (BitVec 8)))
    (coins : BitVec 256) (expected : Option (List (BitVec 8))) (pt : List (BitVec 8)) : Prop where
  hpf : parsePreKeyWire b = some pf
  hcan_in : TR.Pure.slots_RecordCanonical_Q TR.Pure.slots_NonEmptyV1Q rec sess
  hcoins : (coins = 0#256 ∧ mid = []) ∨
    (∃ rb : List (BitVec 8), mid = [.rng rb] ∧ rb.length = 32 ∧
      coins = Symbolic.Swarm.CREF.CliPure.RpkCli.pinCoins (some rb) ∧
      pureDrawsCoins (Proofs.libsignal.Hooks2.cryptoOf' interpretation)
        sess.state pf.inner.senderRatchetKey = true)
  hdecOk : PureDecryptCoinsOk (Proofs.libsignal.Hooks2.cryptoOf' interpretation)
    sess.state pf.inner.senderRatchetKey coins
  hexec : Mut.exec (Proofs.libsignal.SR.SessionState.tryDecryptWithStateW
      (Proofs.libsignal.Hooks2.cryptoOf' interpretation) (Proofs.libsignal.SR.interpW interpretation)
      (pureSpqrOf interpretation) expected pf.inner .preKey coins) sess.state = (Except.ok pt, sess'.state)
  halice : sess'.aliceBaseKey = sess.aliceBaseKey
  hpend : sess'.pendingPreKey = none
  hkyb : sess'.pendingKyberPreKey = sess.pendingKyberPreKey
  hstate : sm.state = CryptoVerification.E2E.Record.encodeRecord ⟨some sess'⟩
  hmsg : sm.message = List.replicate 47 0#8 ++ pt
  hwrc : TR.Pure.WireRecCanon sm.state
  hcanon_out : sm.state.length < 2 ^ 32 - 2 ^ 20 → TR.PureTRRecordCanon r r.bob sm.state

theorem prom_recordBytes_ne_nil (rr : RecordRec) : recordBytes rr ≠ [] := by
  intro h
  dsimp only [recordBytes, msgField, DY.Libsignal.Refinement.encodeField] at h
  rw [Swarm.Phase0WholeFunctionBridge.paddedVarint_zero_of_lt_128 (by decide)] at h
  nomatch h

theorem prom_hmid_filter_head {mid : List MachineEvent} {pt : HwBytes}
    (hmid : mid = [] ∨ ∃ rb : HwBytes, mid = [.rng rb] ∧ rb.length = 32) :
    ((mid ++ [MachineEvent.accept pt]).filter fun e => eventKind e != .rng).head? = some (.accept pt) := by
  rcases hmid with rfl | ⟨rb, rfl, -⟩ <;> rfl

theorem promXpl_tag_ne_wireWhisperTag_of_parsePreKeyWire
    {tag : BitVec 8} {body : HwBytes} {pf : PreKeyFields}
    (hpf : parsePreKeyWire (tag :: body) = some pf) : tag ≠ wireWhisperTag := by
  rintro rfl; simp [parsePreKeyWire, wireWhisperTag, DY.Libsignal.PQXDH.Refinement.wirePrekeyTag] at hpf

theorem prom_recvBody_of_parsePreKeyWire {b : HwBytes} {pf : PreKeyFields}
    (hpf : parsePreKeyWire b = some pf) : RecvBody (.recv b) pf.message := by
  cases b with
  | nil => cases hpf
  | cons _ _ => exact Or.inr ⟨pf, hpf, rfl⟩

end Symbolic.Swarm.CREF.CliPure

namespace Symbolic.Swarm.CREF

cref_open
open CryptoGames.LibsignalSession (SignalMessage)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoProofLib.Refinement (ExternInterpretation)

theorem parsePreKeyWire_inner_tryFrom {b : HwBytes} {pf : PreKeyFields}
    (hpf : parsePreKeyWire b = some pf) :
    SignalMessage.tryFrom protoSignalCodec pf.message = Except.ok pf.inner := by
  unfold parsePreKeyWire at hpf
  rcases b with _ | ⟨_, _ | ⟨_, rest⟩⟩
  · cases hpf
  · dsimp only at hpf; split_ifs at hpf; cases hpf
  · dsimp only at hpf; split_ifs at hpf
    unfold parsePreKey at hpf; dsimp only at hpf; split_ifs at hpf
    rcases hdec : decodePreKey rest with _ | m
    · simp [hdec] at hpf
    · simp only [hdec] at hpf
      rcases hbk : m.baseKey with _ | bk <;> rcases hik : m.identityKey with _ | ik <;>
        rcases hmsg : m.message with _ | msg <;> rcases hsid : m.signedPreKeyId with _ | sid
      all_goals simp only [hbk, hik, hmsg, hsid] at hpf; try cases hpf
      split_ifs at hpf
      rcases htry : SignalMessage.tryFrom protoSignalCodec msg with _ | inner <;>
        simp [htry] at hpf
      subst hpf; exact htry

/-- Non-emptiness of `recvRepresentations` on `pf.message` for `parsePreKeyWire b = some pf`. -/
theorem prom_recvRepresentations_nonempty_of_parsePreKeyWire
    (interpretation : ExternInterpretation)
    (r₀ : ProtocolSetup) (S : OpaqueSymbolSemantics) (g : Ghost) (ms : List Move)
    {b : HwBytes} {pf : PreKeyFields} (hpf : parsePreKeyWire b = some pf) :
    ∃ t : DY.Bytes, t ∈ recvRepresentations interpretation r₀ S g ms pf.message :=
  TR.RecvRep.recvRepresentations_nonempty_of_tryFrom
    interpretation r₀ S g ms pf.message pf.inner (parsePreKeyWire_inner_tryFrom hpf)

/-- Matched machine events and visible entries start the same number of calls. -/
theorem prom_callCount_of_forall₂ {interpretation : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost} :
    ∀ {acc : List MachineEvent} {vs : List VisEntry},
      List.Forall₂ (EventMatchesEntry interpretation r S g) acc vs →
        callCount vs = (callStarts acc).length
  | [], [], .nil => rfl
  | e :: _, v :: _, .cons hev h => by
    have ih := prom_callCount_of_forall₂ h
    unfold callCount callStarts at *
    simp only [List.filter_cons, hev.1.symm]
    split <;> simp [ih]

end Symbolic.Swarm.CREF
