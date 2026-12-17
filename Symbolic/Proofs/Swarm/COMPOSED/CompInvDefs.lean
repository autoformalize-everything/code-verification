/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Specifications.Security.Model
public import Symbolic.Proofs.SpecLemmas.ModelProofDefs
import DY.Actions.ProtocolEvent
import DY.Trace.Basic
import DY.Trace.BaseAttackerKnowledge
import DyLeanLemmas.DY.Actions.ProtocolEvent
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.BaseAttackerKnowledge
import Symbolic.Proofs.Swarm.COMPOSED.CompTrace

/-!
# Composed Key-Schedule Inversion and Secrecy/Authentication Invariant Definitions

Provides generic `pqxdhIkm` inversion (`CompKeyInversion`), together with trace-entry
abbreviations, positional secret classes, `CompExposure`, the attacker-knowledge
over-approximation `Pub`, monotonicity lemmas, stored-state and handshake predicates, the composed
invariant `SpqrInv`, and its empty-trace base case (`CompInv`).
-/

public section

set_option autoImplicit false

namespace Symbolic.Swarm.COMPOSED.CompKeyInversion

open DY DY.Comparse DY.Concat
open DY.Libsignal.PQXDH hiding x25519LowOrder

theorem pqxdhIkm_inv_generic {C : Bytes → Prop}
    (hcat : ∀ {l r : Bytes}, C (concat l r) → C l ∧ C r)
    {dh1 dh2 dh3 : Bytes} {dh4 : Option Bytes} {ss : Bytes}
    (h : C (pqxdhIkm dh1 dh2 dh3 dh4 ss)) :
    C dh1 ∧ C dh2 ∧ C dh3 ∧ (∀ d, dh4 = some d → C d) ∧ C ss := by
  unfold pqxdhIkm at h
  obtain ⟨_, h1⟩ := hcat h
  obtain ⟨hdh1, h2⟩ := hcat h1
  obtain ⟨hdh2, h3⟩ := hcat h2
  obtain ⟨hdh3, htail⟩ := hcat h3
  refine ⟨hdh1, hdh2, hdh3, ?_⟩
  cases dh4 with
  | none => exact ⟨fun _ hd => (by cases hd), htail⟩
  | some d₀ =>
    obtain ⟨hd₀, hss⟩ := hcat htail
    exact ⟨fun _ hd => Option.some.inj hd ▸ hd₀, hss⟩

abbrev rnd (t n : Nat) : Bytes :=
  ({ timestamp := t, size := n } : Random.Random Bytes).pack

end Symbolic.Swarm.COMPOSED.CompKeyInversion

namespace Symbolic.Swarm.COMPOSED.CompInv

open DY DY.Comparse
open DY.Literal DY.Concat DY.DiffieHellman DY.PQKem DY.Signature DY.X25519
open DY.Libsignal.TripleRatchet
open DY.Libsignal.PQXDH hiding x25519LowOrder
open DY.Libsignal.Composed
open Symbolic.Swarm.COMPOSED.CompKeyInversion

/-! ## Trace Entry Abbreviations and Positions -/

abbrev NetEntry : Type := Network.ExecEntryT
abbrev RndEntry : Type := Random.ExecEntryT
abbrev TREvEntry : Type := ProtocolEvent.ExecEntryT TREvent
abbrev EvEntry : Type := ProtocolEvent.ExecEntryT PQXDHEvent
abbrev CEvEntry : Type := ProtocolEvent.ExecEntryT ComposedEvent
abbrev TRStEntry : Type :=
  PersistentGlobalState.State.ExecEntryT (PersistentLocalState.LocalState TRState)
abbrev StEntry : Type :=
  PersistentGlobalState.State.ExecEntryT (PersistentLocalState.LocalState PQXDHState)

abbrev NetE (msg : Bytes) : NetEntry := ⟨msg⟩
abbrev RndE (n : Nat) : RndEntry := ⟨n⟩
abbrev TREvE (ev : TREvent) : TREvEntry := ⟨ev⟩
abbrev EvE (ev : PQXDHEvent) : EvEntry := ⟨ev⟩
abbrev CEvE (ev : ComposedEvent) : CEvEntry := ⟨ev⟩
abbrev TRStE (me : Participant) (st : TRState) : TRStEntry :=
  ⟨({ participant := me, state := st } : PersistentLocalState.LocalState TRState)⟩
abbrev StE (me : Participant) (st : PQXDHState) : StEntry :=
  ⟨({ participant := me, state := st } : PersistentLocalState.LocalState PQXDHState)⟩

/-- A `genRand n` entry is at trace index `t`. -/
@[expose] def RandAt (tr : ExecTrace) (t n : Nat) : Prop :=
  (tr.at? t : Option RndEntry) = some (RndE n)

/-- `st : PQXDHState` is stored by `me` at trace index `idx`. -/
@[expose] def StoredAt (tr : ExecTrace) (me : Participant) (st : PQXDHState) (idx : Nat) : Prop :=
  (tr.at? idx : Option StEntry) = some (StE me st)

/-- `st : TRState` is stored by `me` at trace index `idx`. -/
@[expose] def TRStoredAt (tr : ExecTrace) (me : Participant) (st : TRState) (idx : Nat) : Prop :=
  (tr.at? idx : Option TRStEntry) = some (TRStE me st)

/-- `msg : Bytes` is sent on the network at trace index `idx`. -/
@[expose] def NetAt (tr : ExecTrace) (msg : Bytes) (idx : Nat) : Prop :=
  (tr.at? idx : Option NetEntry) = some (NetE msg)

theorem rnd_inj {t t' n n' : Nat} (h : rnd t n = rnd t' n') : t = t' ∧ n = n' :=
  CompTrace.mkRand_inj h

private theorem at?_mono_of_le {E : Type} [ExecTraceTypes.Has E]
    {tr tr' : ExecTrace} (hle : tr ≤ tr') {i : Nat} {e : E}
    (h : (tr.at? i : Option E) = some e) : (tr'.at? i : Option E) = some e :=
  CompTrace.at?_le_some hle h

theorem RandAt.mono {tr tr' : ExecTrace} (hle : tr ≤ tr') {t n : Nat} (h : RandAt tr t n) :
    RandAt tr' t n := at?_mono_of_le hle h

theorem StoredAt.mono {tr tr' : ExecTrace} (hle : tr ≤ tr') {me : Participant}
    {st : PQXDHState} {idx : Nat} (h : StoredAt tr me st idx) : StoredAt tr' me st idx :=
  at?_mono_of_le hle h

theorem TRStoredAt.mono {tr tr' : ExecTrace} (hle : tr ≤ tr') {me : Participant}
    {st : TRState} {idx : Nat} (h : TRStoredAt tr me st idx) : TRStoredAt tr' me st idx :=
  at?_mono_of_le hle h

theorem NetAt.mono {tr tr' : ExecTrace} (hle : tr ≤ tr') {msg : Bytes} {idx : Nat}
    (h : NetAt tr msg idx) : NetAt tr' msg idx := at?_mono_of_le hle h

theorem evAt_mono {Ev : Type} [ExecTraceTypes.Has (ProtocolEvent.ExecEntryT Ev)]
    {tr tr' : ExecTrace} (hle : tr ≤ tr') {ev : Ev} {i : Nat}
    (h : tr.EventLoggedAt ev i) : tr'.EventLoggedAt ev i := CompTrace.eventLoggedAt_mono hle h

theorem ev_mono {Ev : Type} [ExecTraceTypes.Has (ProtocolEvent.ExecEntryT Ev)]
    {tr tr' : ExecTrace} (hle : tr ≤ tr') {ev : Ev} (h : tr.EventLogged ev) :
    tr'.EventLogged ev := CompTrace.eventLogged_mono hle h

theorem loggedBefore_mono {tr tr' : ExecTrace} (hle : tr ≤ tr') {ev : PQXDHEvent} {i : Nat}
    (h : LoggedBefore ev i tr) : LoggedBefore ev i tr' :=
  let ⟨j, hj, hlt⟩ := h; ⟨j, evAt_mono hle hj, hlt⟩

theorem handshakeKeysAt_mono {tr tr' : ExecTrace} (hle : tr ≤ tr') {j : Nat}
    {keys : HandshakeKeys} (h : HandshakeKeysAt tr j keys) : HandshakeKeysAt tr' j keys :=
  let ⟨a, b, ikA, ikB, spk, pqpk, opk, hAB⟩ := h
  ⟨a, b, ikA, ikB, spk, pqpk, opk,
    hAB.imp (fun ⟨ek, ct, hA⟩ => ⟨ek, ct, evAt_mono hle hA⟩)
      (fun ⟨ek, ct, hB⟩ => ⟨ek, ct, evAt_mono hle hB⟩)⟩

theorem sessionStateExposed_mono {tr tr' : ExecTrace} (hle : tr ≤ tr')
    {keys : HandshakeKeys} {k : Bytes} (h : SessionStateExposed tr keys k) :
    SessionStateExposed tr' keys k :=
  let ⟨s, j, hhs, hkeys, hc⟩ := h
  ⟨s, j, ev_mono hle hhs, handshakeKeysAt_mono hle hkeys,
    hc.imp (fun ⟨h1, sp, r, hev⟩ => ⟨h1, sp, r, ev_mono hle hev⟩)
      (Or.imp (fun ⟨h1, n, r, hev⟩ => ⟨h1, n, r, ev_mono hle hev⟩)
        (Or.imp (fun ⟨h1, n, r, hev⟩ => ⟨h1, n, r, ev_mono hle hev⟩)
          (fun ⟨h1, r, hev⟩ => ⟨h1, r, ev_mono hle hev⟩)))⟩

/-! ## Positional Secret Classes -/

/-- `r` is `p`'s honest identity secret: `genRand 32 @t`, then `IdentityRegistered p ... true @t+1`. -/
@[expose] def IKAt (tr : ExecTrace) (p : Participant) (r : Bytes) : Prop :=
  ∃ t, r = rnd t 32 ∧ RandAt tr t 32 ∧ tr.EventLoggedAt
    (PQXDHEvent.IdentityRegistered p (dhPk r) (Signature.vk r) true) (t + 1)

/-- `r` is a signed prekey secret of `b`: `genRand 32 @t`, nonce `genRand 64 @t+1`,
`SignedPrekeyPublished b (dhPk r) @t+2`. -/
@[expose] def SPKAt (tr : ExecTrace) (b : Participant) (r : Bytes) : Prop :=
  ∃ t, r = rnd t 32 ∧ RandAt tr t 32 ∧ RandAt tr (t + 1) 64 ∧
    tr.EventLoggedAt (PQXDHEvent.SignedPrekeyPublished b (dhPk r)) (t + 2)

/-- `r` is a Kyber prekey secret of `b`: `genRand 64 @t`, nonce `genRand 64 @t+1`,
`PQPrekeyPublished b (kemPk r) @t+2`. -/
@[expose] def PQAt (tr : ExecTrace) (b : Participant) (r : Bytes) : Prop :=
  ∃ t, r = rnd t 64 ∧ RandAt tr t 64 ∧ RandAt tr (t + 1) 64 ∧
    tr.EventLoggedAt (PQXDHEvent.PQPrekeyPublished b (kemPk r)) (t + 2)

/-- `r` is a one-time prekey secret of `b`: `genRand 32 @t`,
`OneTimePrekeyPublished b (dhPk r) @t+1`. -/
@[expose] def OPKAt (tr : ExecTrace) (b : Participant) (r : Bytes) : Prop :=
  ∃ t, r = rnd t 32 ∧ RandAt tr t 32 ∧
    tr.EventLoggedAt (PQXDHEvent.OneTimePrekeyPublished b (dhPk r)) (t + 1)

/-- `t` starts an `aliceStart` execution: base key `32 @t`, KEM coins `32 @t+1`, ratchet secret
`32 @t+2`, `NetE ek @t+3`, `NetE ct @t+4`, `AliceDone @t+5`. -/
@[expose] def AliceSlot (tr : ExecTrace) (t : Nat) : Prop :=
  RandAt tr t 32 ∧ RandAt tr (t + 1) 32 ∧ RandAt tr (t + 2) 32 ∧
    ∃ a b ikA ikB spk pqpk opk ek ct keys, NetAt tr ek (t + 3) ∧ NetAt tr ct (t + 4) ∧
      tr.EventLoggedAt (PQXDHEvent.AliceDone a b ikA ikB spk pqpk opk ek ct keys) (t + 5)

/-- `r` is an `aliceStart` base-key secret (`ek`). -/
@[expose] def EKAt (tr : ExecTrace) (r : Bytes) : Prop := ∃ t, r = rnd t 32 ∧ AliceSlot tr t
/-- `r` is an `aliceStart` sending-ratchet secret (`dhsA`). -/
@[expose] def RatchetAt (tr : ExecTrace) (r : Bytes) : Prop :=
  ∃ t, r = rnd (t + 2) 32 ∧ AliceSlot tr t

/-- `r` is a `TripleRatchet` ratchet DH secret (`dhs'` in `bobStart` / `messageDecrypt`):
`genRand 32 @t` followed by `sendMessage key` (`NetAt tr msg (t + 1)`). -/
@[expose] def TRRatchetAt (tr : ExecTrace) (r : Bytes) : Prop :=
  ∃ t msg, r = rnd t 32 ∧ RandAt tr t 32 ∧ NetAt tr msg (t + 1)

/-- `r` is a `messageEncrypt` plaintext (`rnd t 32`) or SPQR coins (`rnd (t + 1) n`). -/
@[expose] def MsgEncRandAt (tr : ExecTrace) (r : Bytes) : Prop :=
  (∃ t n msg, r = rnd t 32 ∧ RandAt tr t 32 ∧ RandAt tr (t + 1) n ∧ NetAt tr msg (t + 2) ∧
    ∃ ev : TREvent, tr.EventLoggedAt ev (t + 3)) ∨
  (∃ t n msg, r = rnd (t + 1) n ∧ RandAt tr t 32 ∧ RandAt tr (t + 1) n ∧ NetAt tr msg (t + 2) ∧
    ∃ ev : TREvent, tr.EventLoggedAt ev (t + 3))

/-- DH secrets whose public key `dhPk r` may be sent and recovered by `invertDH` after `BrokenDH`. -/
@[expose] def DhClass (tr : ExecTrace) (r : Bytes) : Prop :=
  (∃ p, IKAt tr p r) ∨ (∃ b, SPKAt tr b r) ∨ (∃ b, OPKAt tr b r) ∨
  EKAt tr r ∨ RatchetAt tr r ∨ TRRatchetAt tr r

/-- KEM secrets whose public key `kemPk r` may be sent and recovered by `invertKEM`. -/
@[expose] def PQClass (tr : ExecTrace) (r : Bytes) : Prop := ∃ b, PQAt tr b r

/-- Random terms the attacker may know. -/
@[expose] def RandExposed (tr : ExecTrace) (r : Bytes) : Prop :=
  (∃ p, IKAt tr p r ∧ tr.EventLogged (PQXDHEvent.CompromisedIK p (dhPk r))) ∨
  (∃ b, SPKAt tr b r ∧ tr.EventLogged (PQXDHEvent.CompromisedSPK b (dhPk r))) ∨
  (∃ b, PQAt tr b r ∧ tr.EventLogged (PQXDHEvent.CompromisedPQSPK b (kemPk r))) ∨
  (∃ b, OPKAt tr b r ∧ tr.EventLogged (PQXDHEvent.CompromisedOPK b (dhPk r))) ∨
  (DhClass tr r ∧ tr.EventLogged PQXDHEvent.BrokenDH) ∨
  (PQClass tr r ∧ tr.EventLogged PQXDHEvent.BrokenKEM) ∨
  ((RatchetAt tr r ∨ TRRatchetAt tr r) ∧ ∃ s rIdx, tr.EventLogged (TREvent.ExposedDHs s r rIdx)) ∨
  MsgEncRandAt tr r

/-- `x` is the HMAC input of a `messageEncrypt` MAC on a session rooted at an honest handshake. -/
@[expose] def HonestMac (tr : ExecTrace) (x : Bytes) : Prop :=
  ∃ j keys rkChain pk sk counter pqSalt ikA ikB wire, j < tr.length ∧ HandshakeKeysAt tr j keys ∧
    (rkChain = keys.rk ∨ ∃ r₀ p₀ s₀, rkChain = (createChain r₀ p₀ s₀).1) ∧
    let seed := (kdfCk (chainKeyAt (createChain rkChain pk sk).2 counter)).2
    let mk := DY.Libsignal.TripleRatchet.trMsgKeys pqSalt seed
    x = hmac mk.macKey (Concat.concat ikA (Concat.concat ikB wire))

/-- `(sk, msg)` is an honest prekey signature of `b`. -/
@[expose] def HonestSig (tr : ExecTrace) (sk msg : Bytes) : Prop :=
  ∃ b, IKAt tr b sk ∧ ((∃ s, SPKAt tr b s ∧ msg = encodeEC (dhPk s)) ∨
    (∃ q, PQAt tr b q ∧ msg = encodeKEM (kemPk q)))

/-- Session-state KDF terms exposed via `exposeSpqr`, `exposeKey`, or `exposeSkipped`. -/
inductive CompExposure (tr : ExecTrace) : Bytes → Prop where
  | pqr {keys : HandshakeKeys} (hexp : SessionStateExposed tr keys keys.pqr) :
      CompExposure tr keys.pqr
  | ck0 {keys : HandshakeKeys} (hexp : SessionStateExposed tr keys keys.ck) :
      CompExposure tr keys.ck
  | ckStep {keys : HandshakeKeys} {j n : Nat} (hj : j < tr.length)
      (hkeys : HandshakeKeysAt tr j keys) : CompExposure tr (chainKeyAt keys.ck (n + 1))
  | rkRatchet (rk pk sk : Bytes) : CompExposure tr (createChain rk pk sk).1
  | chainRatchet {keys : HandshakeKeys} {j n : Nat} {rkChain pk sk : Bytes}
      (hj : j < tr.length) (hkeys : HandshakeKeysAt tr j keys)
      (hrk : rkChain = keys.rk ∨ ∃ r₀ p₀ s₀, rkChain = (createChain r₀ p₀ s₀).1) :
      CompExposure tr (chainKeyAt (createChain rkChain pk sk).2 n)
  | seedCk {keys : HandshakeKeys} {j n : Nat} (hj : j < tr.length)
      (hkeys : HandshakeKeysAt tr j keys) : CompExposure tr (kdfCk (chainKeyAt keys.ck n)).2
  | seedRatchet {keys : HandshakeKeys} {j n : Nat} {rkChain pk sk : Bytes}
      (hj : j < tr.length) (hkeys : HandshakeKeysAt tr j keys)
      (hrk : rkChain = keys.rk ∨ ∃ r₀ p₀ s₀, rkChain = (createChain r₀ p₀ s₀).1) :
      CompExposure tr (kdfCk (chainKeyAt (createChain rkChain pk sk).2 n)).2

/-! ## Over-Approximation of Composed Attacker Knowledge -/

inductive Pub (tr : ExecTrace) : Bytes → Prop where
  | rand {t n : Nat} (h : RandExposed tr (rnd t n)) : Pub tr (rnd t n)
  | exp {b : Bytes} (h : CompExposure tr b) : Pub tr b
  | literal (bs : ByteArray) : Pub tr (Literal.literalToBytes bs)
  | cat {l r : Bytes} (hl : Pub tr l) (hr : Pub tr r) : Pub tr (Concat.concat l r)
  | kdf {s m : Bytes} (hs : Pub tr s) (hm : Pub tr m) : Pub tr (KdfExtract.kdfExtract s m)
  | trunc {m : Bytes} (hm : Pub tr m) : Pub tr (Trunc.trunc8 m)
  | truncHonest {m : Bytes} (hm : HonestMac tr m) : Pub tr (Trunc.trunc8 m)
  | trWire {v : UInt8} {rk : Bytes} {c pc : UInt32} {ct pq : Bytes}
      {ev : TrWire.EncodingVariation} (hrk : Pub tr rk) (hct : Pub tr ct) (hpq : Pub tr pq) :
      Pub tr (TrWire.trWireMsg v rk c pc ct pq ev)
  | enc {k iv m : Bytes} (hm : Pub tr m) : Pub tr (SymEnc.symEnc k iv m)
  | var {key : Bytes} (v : Fin 4) {t : Fin 8} (hkey : Pub tr key) :
      Pub tr ((({ key := key, variation := v, torsion := t } : X25519.Variant.SubF Bytes)).pack)
  | dhPub {sk : Bytes} (h : DhClass tr sk) : Pub tr (dhPk sk)
  | dhPubK {sk : Bytes} (h : Pub tr sk) : Pub tr (dhPk sk)
  | dhSk (sk pk : Bytes) (h : Pub tr sk) :
      Pub tr ((({ sk := sk, pk := pk } : DiffieHellman.Dh.SubF Bytes)).pack)
  | dhPeer (sk s : Bytes) (h : Pub tr s) :
      Pub tr ((({ sk := sk, pk := dhPk s } : DiffieHellman.Dh.SubF Bytes)).pack)
  | kemPub {sk : Bytes} (h : PQClass tr sk) : Pub tr (kemPk sk)
  | kemPubK {sk : Bytes} (h : Pub tr sk) : Pub tr (kemPk sk)
  | encap (pk e : Bytes) : Pub tr (PQKem.kemEncap pk e).1
  | ss {pk e : Bytes} (hpk : Pub tr pk) (he : Pub tr e) : Pub tr (PQKem.kemEncap pk e).2
  | ssKey {sk : Bytes} (e : Bytes) (h : Pub tr sk) :
      Pub tr (PQKem.kemEncap (kemPk sk) e).2
  | rejKey {sk ct : Bytes} (hsk : Pub tr sk) (hct : Pub tr ct) :
      Pub tr ((({ sk := sk, cipher := ct } : PQKem.RejKey.SubF Bytes)).pack)
  | vkPub {p : Participant} {sk : Bytes} (h : IKAt tr p sk) : Pub tr (Signature.vk sk)
  | vkPubK {sk : Bytes} (h : Pub tr sk) : Pub tr (Signature.vk sk)
  | sig {sk : Bytes} (nonce msg : Bytes) (h : Pub tr sk) : Pub tr (Signature.sign sk nonce msg)
  | sigHonest {sk : Bytes} (nonce msg : Bytes) (h : HonestSig tr sk msg) :
      Pub tr (Signature.sign sk nonce msg)
  | spqrInit {authKey params : Bytes} (hk : Pub tr authKey) (hp : Pub tr params) :
      Pub tr (Spqr.spqrInit authKey params)
  | spqrChainKey (authKey params idx : Bytes) : Pub tr (Spqr.spqrChainKey authKey params idx)
  | spqrSendState {st coins : Bytes} (hst : Pub tr st) (hc : Pub tr coins) :
      Pub tr ((({ st := st, coins := coins } : Spqr.SendState.SubF Bytes)).pack)
  | spqrSendKey (st coins : Bytes) :
      Pub tr ((({ st := st, coins := coins } : Spqr.SendKey.SubF Bytes)).pack)
  | spqrSendMsg (st coins : Bytes) :
      Pub tr ((({ st := st, coins := coins } : Spqr.SendMsg.SubF Bytes)).pack)
  | spqrRecvState {st msg : Bytes} (hst : Pub tr st) (hm : Pub tr msg) :
      Pub tr ((({ st := st, msg := msg } : Spqr.RecvState.SubF Bytes)).pack)
  | spqrRecvKey (st msg : Bytes) :
      Pub tr ((({ st := st, msg := msg } : Spqr.RecvKey.SubF Bytes)).pack)

/-! ## Monotonicity -/

theorem IKAt.mono {tr tr' : ExecTrace} (hle : tr ≤ tr') {p : Participant} {r : Bytes}
    (h : IKAt tr p r) : IKAt tr' p r :=
  let ⟨t, hr, h1, h2⟩ := h; ⟨t, hr, h1.mono hle, evAt_mono hle h2⟩

theorem SPKAt.mono {tr tr' : ExecTrace} (hle : tr ≤ tr') {b : Participant} {r : Bytes}
    (h : SPKAt tr b r) : SPKAt tr' b r :=
  let ⟨t, hr, h1, h2, h3⟩ := h; ⟨t, hr, h1.mono hle, h2.mono hle, evAt_mono hle h3⟩

theorem PQAt.mono {tr tr' : ExecTrace} (hle : tr ≤ tr') {b : Participant} {r : Bytes}
    (h : PQAt tr b r) : PQAt tr' b r :=
  let ⟨t, hr, h1, h2, h3⟩ := h; ⟨t, hr, h1.mono hle, h2.mono hle, evAt_mono hle h3⟩

theorem OPKAt.mono {tr tr' : ExecTrace} (hle : tr ≤ tr') {b : Participant} {r : Bytes}
    (h : OPKAt tr b r) : OPKAt tr' b r :=
  let ⟨t, hr, h1, h2⟩ := h; ⟨t, hr, h1.mono hle, evAt_mono hle h2⟩

theorem AliceSlot.mono {tr tr' : ExecTrace} (hle : tr ≤ tr') {t : Nat} (h : AliceSlot tr t) :
    AliceSlot tr' t :=
  let ⟨h0, h1, h2, a, b, ikA, ikB, spk, pqpk, opk, ek, ct, keys, h3, h4, h5⟩ := h
  ⟨h0.mono hle, h1.mono hle, h2.mono hle,
    a, b, ikA, ikB, spk, pqpk, opk, ek, ct, keys, h3.mono hle, h4.mono hle, evAt_mono hle h5⟩

theorem EKAt.mono {tr tr' : ExecTrace} (hle : tr ≤ tr') {r : Bytes} (h : EKAt tr r) :
    EKAt tr' r := let ⟨t, hr, hs⟩ := h; ⟨t, hr, hs.mono hle⟩

theorem RatchetAt.mono {tr tr' : ExecTrace} (hle : tr ≤ tr') {r : Bytes} (h : RatchetAt tr r) :
    RatchetAt tr' r := let ⟨t, hr, hs⟩ := h; ⟨t, hr, hs.mono hle⟩

theorem TRRatchetAt.mono {tr tr' : ExecTrace} (hle : tr ≤ tr') {r : Bytes}
    (h : TRRatchetAt tr r) : TRRatchetAt tr' r :=
  let ⟨t, msg, hr, h1, h2⟩ := h; ⟨t, msg, hr, h1.mono hle, h2.mono hle⟩

theorem MsgEncRandAt.mono {tr tr' : ExecTrace} (hle : tr ≤ tr') {r : Bytes}
    (h : MsgEncRandAt tr r) : MsgEncRandAt tr' r :=
  h.imp (fun ⟨t, n, m, hr, h1, h2, h3, ev, h4⟩ =>
      ⟨t, n, m, hr, h1.mono hle, h2.mono hle, h3.mono hle, ev, evAt_mono hle h4⟩)
    (fun ⟨t, n, m, hr, h1, h2, h3, ev, h4⟩ =>
      ⟨t, n, m, hr, h1.mono hle, h2.mono hle, h3.mono hle, ev, evAt_mono hle h4⟩)

theorem DhClass.mono {tr tr' : ExecTrace} (hle : tr ≤ tr') {r : Bytes} (h : DhClass tr r) :
    DhClass tr' r :=
  h.imp (fun ⟨p, h⟩ => ⟨p, h.mono hle⟩)
    (Or.imp (fun ⟨b, h⟩ => ⟨b, h.mono hle⟩)
      (Or.imp (fun ⟨b, h⟩ => ⟨b, h.mono hle⟩)
        (Or.imp (EKAt.mono hle) (Or.imp (RatchetAt.mono hle) (TRRatchetAt.mono hle)))))

theorem PQClass.mono {tr tr' : ExecTrace} (hle : tr ≤ tr') {r : Bytes} (h : PQClass tr r) :
    PQClass tr' r := let ⟨b, hb⟩ := h; ⟨b, hb.mono hle⟩

theorem RandExposed.mono {tr tr' : ExecTrace} (hle : tr ≤ tr') {r : Bytes}
    (h : RandExposed tr r) : RandExposed tr' r :=
  h.imp (fun ⟨p, h, he⟩ => ⟨p, h.mono hle, ev_mono hle he⟩)
    (Or.imp (fun ⟨b, h, he⟩ => ⟨b, h.mono hle, ev_mono hle he⟩)
      (Or.imp (fun ⟨b, h, he⟩ => ⟨b, h.mono hle, ev_mono hle he⟩)
        (Or.imp (fun ⟨b, h, he⟩ => ⟨b, h.mono hle, ev_mono hle he⟩)
          (Or.imp (fun ⟨h, he⟩ => ⟨DhClass.mono hle h, ev_mono hle he⟩)
            (Or.imp (fun ⟨h, he⟩ => ⟨PQClass.mono hle h, ev_mono hle he⟩)
              (Or.imp (fun ⟨hr, s, rI, he⟩ =>
                ⟨hr.imp (RatchetAt.mono hle) (TRRatchetAt.mono hle), s, rI, ev_mono hle he⟩)
                (MsgEncRandAt.mono hle)))))))

theorem HonestMac.mono {tr tr' : ExecTrace} (hle : tr ≤ tr') {x : Bytes} (h : HonestMac tr x) :
    HonestMac tr' x :=
  let ⟨j, k, rc, pk, sk, c, pq, a, b, w, hj, hk, hr, hx⟩ := h
  ⟨j, k, rc, pk, sk, c, pq, a, b, w, Nat.lt_of_lt_of_le hj (Trace.length_le _ _ hle),
    handshakeKeysAt_mono hle hk, hr, hx⟩

theorem HonestSig.mono {tr tr' : ExecTrace} (hle : tr ≤ tr') {sk msg : Bytes}
    (h : HonestSig tr sk msg) : HonestSig tr' sk msg :=
  let ⟨b, hik, hsp⟩ := h
  ⟨b, hik.mono hle,
    hsp.imp (fun ⟨s, hs, hm⟩ => ⟨s, hs.mono hle, hm⟩) (fun ⟨q, hq, hm⟩ => ⟨q, hq.mono hle, hm⟩)⟩

theorem CompExposure.mono {tr tr' : ExecTrace} (hle : tr ≤ tr') {b : Bytes}
    (h : CompExposure tr b) : CompExposure tr' b := by
  have hl := Trace.length_le tr tr' hle
  cases h with
  | pqr h => exact .pqr (sessionStateExposed_mono hle h)
  | ck0 h => exact .ck0 (sessionStateExposed_mono hle h)
  | ckStep hj hk => exact .ckStep (Nat.lt_of_lt_of_le hj hl) (handshakeKeysAt_mono hle hk)
  | rkRatchet rk pk sk => exact .rkRatchet rk pk sk
  | chainRatchet hj hk hr => exact .chainRatchet (Nat.lt_of_lt_of_le hj hl) (handshakeKeysAt_mono hle hk) hr
  | seedCk hj hk => exact .seedCk (Nat.lt_of_lt_of_le hj hl) (handshakeKeysAt_mono hle hk)
  | seedRatchet hj hk hr => exact .seedRatchet (Nat.lt_of_lt_of_le hj hl) (handshakeKeysAt_mono hle hk) hr

theorem Pub.mono {tr tr' : ExecTrace} (hle : tr ≤ tr') {x : Bytes} (h : Pub tr x) : Pub tr' x := by
  induction h with
  | rand h => exact .rand (RandExposed.mono hle h)
  | exp h => exact .exp (CompExposure.mono hle h)
  | truncHonest h => exact .truncHonest (HonestMac.mono hle h)
  | dhPub h => exact .dhPub (DhClass.mono hle h)
  | kemPub h => exact .kemPub (PQClass.mono hle h)
  | vkPub h => exact .vkPub (IKAt.mono hle h)
  | sigHonest n m h => exact .sigHonest n m (HonestSig.mono hle h)
  | _ => first
    | exact .literal _ | exact .cat ‹_› ‹_› | exact .kdf ‹_› ‹_› | exact .trunc ‹_›
    | exact .trWire ‹_› ‹_› ‹_› | exact .enc ‹_› | exact .var _ ‹_› | exact .dhPubK ‹_›
    | exact .dhSk _ _ ‹_› | exact .dhPeer _ _ ‹_› | exact .kemPubK ‹_› | exact .encap _ _
    | exact .ss ‹_› ‹_› | exact .ssKey _ ‹_› | exact .rejKey ‹_› ‹_› | exact .vkPubK ‹_›
    | exact .sig _ _ ‹_› | exact .spqrInit ‹_› ‹_› | exact .spqrChainKey _ _ _
    | exact .spqrSendState ‹_› ‹_› | exact .spqrSendKey _ _ | exact .spqrSendMsg _ _
    | exact .spqrRecvState ‹_› ‹_› | exact .spqrRecvKey _ _

/-! ## Stored State and Handshake Predicates -/

/-- A stored `PQXDHState` has the role its kind says, for its owner. -/
@[expose] def KindOK (tr : ExecTrace) (me : Participant) (st : PQXDHState) : Prop :=
  match st.kind with
  | .identity => IKAt tr me st.sk
  | .signedPrekey => SPKAt tr me st.sk
  | .pqPrekey => PQAt tr me st.sk
  | .oneTimePrekey => OPKAt tr me st.sk

/-- Bob's bundle as Alice used it: honest, or `ikB` compromised before, or DH broken before. -/
@[expose] def BundleOK (tr : ExecTrace) (b : Participant) (ikB spk pqpk : Bytes) (i : Nat) : Prop :=
  (∃ sB sS sQ, IKAt tr b sB ∧ ikB = dhPk sB ∧
    SPKAt tr b sS ∧ spk = dhPk sS ∧ PQAt tr b sQ ∧ pqpk = kemPk sQ) ∨
  LoggedBefore (PQXDHEvent.CompromisedIK b ikB) i tr ∨
  LoggedBefore PQXDHEvent.BrokenDH i tr

/-- What an `AliceDone` at `i` records. -/
@[expose] def AliceDoneFacts (tr : ExecTrace) (a b : Participant) (ikA ikB spk pqpk : Bytes)
    (opk : Option Bytes) (ek ct : Bytes) (keys : HandshakeKeys) (i : Nat) : Prop :=
  ∃ t sA, i = t + 5 ∧ AliceSlot tr t ∧ IKAt tr a sA ∧ ikA = dhPk sA ∧
    ek = dhPk (rnd t 32) ∧
    (ct, keys) = aliceAgreement sA (rnd t 32) ikB spk pqpk opk (rnd (t + 1) 32) ∧
    BundleOK tr b ikB spk pqpk i

/-- An honest Alice completed, before `i`, the exchange Bob completed. -/
@[expose] def AliceMatch (tr : ExecTrace) (ikA ikB pqpk ek ct : Bytes)
    (keys : HandshakeKeys) (i : Nat) : Prop :=
  ∃ j a' b' spk' opk', j < i ∧
    tr.EventLoggedAt (PQXDHEvent.AliceDone a' b' ikA ikB spk' pqpk opk' ek ct keys) j

/-- What a `BobDone` at `i` records. -/
@[expose] def BobDoneFacts (tr : ExecTrace) (b a : Participant) (ikB ikA spk pqpk : Bytes)
    (opk : Option Bytes) (ek ct : Bytes) (keys : HandshakeKeys) (i : Nat) : Prop :=
  ∃ (sB sS sQ : Bytes) (o : Option Bytes) (e : Bytes), IKAt tr b sB ∧ ikB = dhPk sB ∧
    SPKAt tr b sS ∧ spk = dhPk sS ∧
    PQAt tr b sQ ∧ pqpk = kemPk sQ ∧
    (∀ x, o = some x → OPKAt tr b x) ∧ opk = o.map dhPk ∧
    isCanonicalKey ek = true ∧
    e = (DY.Libsignal.PQXDH.errToOption (PQKem.kemDecap sQ ct)).getD (PQKem.kemRejKey sQ ct) ∧
    keys = pqxdhKdf (pqxdhIkm (agree ikA sS) (agree ek sB) (agree ek sS) (o.map (agree ek ·)) e) ∧
    (∃ r vkA hon, r < i ∧ tr.EventLoggedAt (PQXDHEvent.IdentityRegistered a ikA vkA hon) r) ∧
    (AliceMatch tr ikA ikB pqpk ek ct keys i ∨ LoggedBefore (PQXDHEvent.CompromisedIK a ikA) i tr ∨
      LoggedBefore (PQXDHEvent.CompromisedSPK b spk) i tr ∨
      LoggedBefore PQXDHEvent.BrokenDH i tr)

/-- SPQR state `spqr` is rooted at `pqr` with `Pub tr`-closed parameters, coins, and messages. -/
inductive SpqrStateFrom (tr : ExecTrace) (pqr : Bytes) : Bytes → Prop where
  | init {params : Bytes} (hp : Pub tr params) : SpqrStateFrom tr pqr (Spqr.spqrInit pqr params)
  | send {st coins : Bytes} (hst : SpqrStateFrom tr pqr st) (hc : Pub tr coins) :
      SpqrStateFrom tr pqr ((({ st := st, coins := coins } : Spqr.SendState.SubF Bytes)).pack)
  | recv {st msg : Bytes} (hst : SpqrStateFrom tr pqr st) (hm : Pub tr msg) :
      SpqrStateFrom tr pqr ((({ st := st, msg := msg } : Spqr.RecvState.SubF Bytes)).pack)

theorem SpqrStateFrom.mono {tr tr' : ExecTrace} (hle : tr ≤ tr') {pqr spqr : Bytes}
    (h : SpqrStateFrom tr pqr spqr) : SpqrStateFrom tr' pqr spqr := by
  induction h with
  | init hp => exact .init (Pub.mono hle hp)
  | send _ hc ih => exact .send ih (Pub.mono hle hc)
  | recv _ hm ih => exact .recv ih (Pub.mono hle hm)

/-- Structural invariant for every stored `st : TRState` of participant `me`. -/
@[expose] def TRStateOK (tr : ExecTrace) (me : Participant) (st : TRState) : Prop :=
  ∃ j keys, j < tr.length ∧ HandshakeKeysAt tr j keys ∧
    tr.EventLogged (ComposedEvent.HandshakeSession (st.sessionInfo me) j) ∧
    (RatchetAt tr st.dhs ∨ TRRatchetAt tr st.dhs) ∧
    SpqrStateFrom tr keys.pqr st.spqr ∧
    (∃ r p s, st.rk = (createChain r p s).1) ∧
    (∃ rkChain pk sk n, (rkChain = keys.rk ∨ ∃ r₀ p₀ s₀, rkChain = (createChain r₀ p₀ s₀).1) ∧
      st.cks = chainKeyAt (createChain rkChain pk sk).2 n) ∧
    (∀ c ∈ st.recv, (c.index = 0 ∧ c.rIdx = 1 ∧ c.chainKey = keys.ck) ∨
      (∃ n, c.index.toNat = n + 1 ∧ c.rIdx = 1 ∧ c.chainKey = chainKeyAt keys.ck (n + 1)) ∨
      (∃ rkChain pk sk n, (rkChain = keys.rk ∨ ∃ r₀ p₀ s₀, rkChain = (createChain r₀ p₀ s₀).1) ∧
        c.chainKey = chainKeyAt (createChain rkChain pk sk).2 n))

theorem TRStateOK.mono {tr tr' : ExecTrace} (hle : tr ≤ tr') {me : Participant} {st : TRState}
    (h : TRStateOK tr me st) : TRStateOK tr' me st :=
  let ⟨j, keys, hj, hk, hhs, hdhs, hspqr, hrk, hcks, hrecv⟩ := h
  ⟨j, keys, Nat.lt_of_lt_of_le hj (Trace.length_le _ _ hle), handshakeKeysAt_mono hle hk,
    ev_mono hle hhs, hdhs.imp (RatchetAt.mono hle) (TRRatchetAt.mono hle),
    hspqr.mono hle, hrk, hcks, hrecv⟩

/-- Structural invariant for every `TREvent.SkippedKeyStored` seed on `tr`. -/
@[expose] def SkippedKeyOK (tr : ExecTrace) (seed : Bytes) : Prop :=
  ∃ j keys, j < tr.length ∧ HandshakeKeysAt tr j keys ∧
    ((∃ n, seed = (kdfCk (chainKeyAt keys.ck n)).2) ∨
     (∃ rkChain pk sk n, (rkChain = keys.rk ∨ ∃ r₀ p₀ s₀, rkChain = (createChain r₀ p₀ s₀).1) ∧
       seed = (kdfCk (chainKeyAt (createChain rkChain pk sk).2 n)).2))

theorem SkippedKeyOK.mono {tr tr' : ExecTrace} (hle : tr ≤ tr') {seed : Bytes}
    (h : SkippedKeyOK tr seed) : SkippedKeyOK tr' seed :=
  let ⟨j, keys, hj, hk, hseed⟩ := h
  ⟨j, keys, Nat.lt_of_lt_of_le hj (Trace.length_le _ _ hle), handshakeKeysAt_mono hle hk, hseed⟩

/-- Ordering and `!opkUsedB` guard for one-time prekeys. -/
def BobDoneOpkInv (tr : ExecTrace) : Prop :=
  (∀ b a ikB ikA spk pqpk o ek ct keys i,
    tr.EventLoggedAt (PQXDHEvent.BobDone b a ikB ikA spk pqpk (some o) ek ct keys) i →
    LoggedBefore (PQXDHEvent.OPKUsed b o) i tr) ∧
  (∀ b o k, tr.EventLoggedAt (PQXDHEvent.CompromisedOPK b o) k →
    ¬ LoggedBefore (PQXDHEvent.OPKUsed b o) k tr)

/-- Composed secrecy and authentication invariant on an execution trace. -/
structure SpqrInv (tr : ExecTrace) : Prop where
  netPub : ∀ x, Trace.BaseAttackerKnows tr x → Pub tr x
  stOK : ∀ me st idx, StoredAt tr me st idx → KindOK tr me st
  trStOK : ∀ me st idx, TRStoredAt tr me st idx → TRStateOK tr me st
  skipOK : ∀ s rPk ctr seed rIdx src idx,
    tr.EventLoggedAt (TREvent.SkippedKeyStored s rPk ctr seed rIdx src) idx → SkippedKeyOK tr seed
  irHonest : ∀ p ik vkp r, tr.EventLoggedAt (PQXDHEvent.IdentityRegistered p ik vkp true) r →
    ∃ s, IKAt tr p s ∧ ik = dhPk s ∧ vkp = Signature.vk s
  irCorrupt : ∀ p ik vkp r, tr.EventLoggedAt (PQXDHEvent.IdentityRegistered p ik vkp false) r →
    tr.EventLoggedAt (PQXDHEvent.CompromisedIK p ik) (r + 1)
  aliceDone : ∀ a b ikA ikB spk pqpk opk ek ct keys i,
    tr.EventLoggedAt (PQXDHEvent.AliceDone a b ikA ikB spk pqpk opk ek ct keys) i →
    AliceDoneFacts tr a b ikA ikB spk pqpk opk ek ct keys i
  bobDone : ∀ b a ikB ikA spk pqpk opk ek ct keys i,
    tr.EventLoggedAt (PQXDHEvent.BobDone b a ikB ikA spk pqpk opk ek ct keys) i →
    BobDoneFacts tr b a ikB ikA spk pqpk opk ek ct keys i
  opkOrder : BobDoneOpkInv tr

theorem KindOK.mono {tr tr' : ExecTrace} (hle : tr ≤ tr') {me : Participant} {st : PQXDHState}
    (h : KindOK tr me st) : KindOK tr' me st := by
  rcases st with ⟨k, sk⟩; cases k
  · exact IKAt.mono hle h
  · exact SPKAt.mono hle h
  · exact PQAt.mono hle h
  · exact OPKAt.mono hle h

theorem BundleOK.mono {tr tr' : ExecTrace} (hle : tr ≤ tr') {b : Participant}
    {ikB spk pqpk : Bytes} {i : Nat} (h : BundleOK tr b ikB spk pqpk i) :
    BundleOK tr' b ikB spk pqpk i :=
  h.imp (fun ⟨sB, sS, sQ, h1, h2, h3, h4, h5, h6⟩ =>
      ⟨sB, sS, sQ, h1.mono hle, h2, h3.mono hle, h4, h5.mono hle, h6⟩)
    (Or.imp (loggedBefore_mono hle) (loggedBefore_mono hle))

theorem AliceDoneFacts.mono {tr tr' : ExecTrace} (hle : tr ≤ tr') {a b : Participant}
    {ikA ikB spk pqpk : Bytes} {opk : Option Bytes} {ek ct : Bytes} {keys : HandshakeKeys}
    {i : Nat} (h : AliceDoneFacts tr a b ikA ikB spk pqpk opk ek ct keys i) :
    AliceDoneFacts tr' a b ikA ikB spk pqpk opk ek ct keys i :=
  let ⟨t, sA, hi, hs, hik, h1, h2, h3, hb⟩ := h
  ⟨t, sA, hi, hs.mono hle, hik.mono hle, h1, h2, h3, hb.mono hle⟩

theorem AliceMatch.mono {tr tr' : ExecTrace} (hle : tr ≤ tr') {ikA ikB pqpk ek ct : Bytes}
    {keys : HandshakeKeys} {i : Nat} (h : AliceMatch tr ikA ikB pqpk ek ct keys i) :
    AliceMatch tr' ikA ikB pqpk ek ct keys i :=
  let ⟨j, a', b', spk', opk', hj, hev⟩ := h; ⟨j, a', b', spk', opk', hj, evAt_mono hle hev⟩

theorem BobDoneFacts.mono {tr tr' : ExecTrace} (hle : tr ≤ tr') {b a : Participant}
    {ikB ikA spk pqpk : Bytes} {opk : Option Bytes} {ek ct : Bytes} {keys : HandshakeKeys}
    {i : Nat} (h : BobDoneFacts tr b a ikB ikA spk pqpk opk ek ct keys i) :
    BobDoneFacts tr' b a ikB ikA spk pqpk opk ek ct keys i :=
  let ⟨sB, sS, sQ, o, e, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, ⟨r, vkA, hon, hr, hir⟩, hm⟩ := h
  ⟨sB, sS, sQ, o, e, h1.mono hle, h2, h3.mono hle, h4, h5.mono hle, h6,
    fun x hx => (h7 x hx).mono hle, h8, h9, h10, h11, ⟨r, vkA, hon, hr, evAt_mono hle hir⟩,
    hm.imp (AliceMatch.mono hle)
      (Or.imp (loggedBefore_mono hle) (Or.imp (loggedBefore_mono hle) (loggedBefore_mono hle)))⟩

/-! ## Base Case and Owner Uniqueness -/

private theorem at?_nil_none {E : Type} [ExecTraceTypes.Has E] {i : Nat} {e : E}
    (h : ((Trace.nil : ExecTrace).at? i : Option E) = some e) : False := by
  unfold Trace.at? at h; simp [DY.Trace.length_eq_1] at h

theorem eventLoggedAt_nil {Ev : Type} [ExecTraceTypes.Has (ProtocolEvent.ExecEntryT Ev)]
    {ev : Ev} {i : Nat} : ¬ (Trace.nil : ExecTrace).EventLoggedAt ev i := fun h => by
  rw [DY.Trace.EventLoggedAt_eq_1] at h; exact at?_nil_none h

theorem storedAt_nil {me : Participant} {st : PQXDHState} {idx : Nat} :
    ¬ StoredAt (Trace.nil : ExecTrace) me st idx := at?_nil_none

theorem trStoredAt_nil {me : Participant} {st : TRState} {idx : Nat} :
    ¬ TRStoredAt (Trace.nil : ExecTrace) me st idx := at?_nil_none

theorem BobDoneOpkInv.nil : BobDoneOpkInv (Trace.nil : ExecTrace) :=
  ⟨fun _ _ _ _ _ _ _ _ _ _ _ h => (eventLoggedAt_nil h).elim,
   fun _ _ _ h => (eventLoggedAt_nil h).elim⟩

theorem BobDoneOpkInv.append_other {E : Type} [ExecTraceTypes.Has E] {tr : ExecTrace} {e : E}
    (hnone : (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) : Option EvEntry) = none)
    (h : BobDoneOpkInv tr) : BobDoneOpkInv (tr.append e) :=
  ⟨fun b a ikB ikA spk pqpk o ek ct keys i hi =>
      loggedBefore_mono (Trace.append_le tr e)
        (h.1 b a ikB ikA spk pqpk o ek ct keys i (CompTrace.eventLoggedAt_append_other hnone hi)),
   fun b o k hk ⟨j, hj, hjk⟩ =>
      h.2 b o k (CompTrace.eventLoggedAt_append_other hnone hk)
        ⟨j, CompTrace.eventLoggedAt_append_other hnone hj, hjk⟩⟩

theorem BobDoneOpkInv.append_ev {tr : ExecTrace} {ev : PQXDHEvent} (h : BobDoneOpkInv tr)
    (hbd : ∀ b a ikB ikA spk pqpk o ek ct keys,
      ev = PQXDHEvent.BobDone b a ikB ikA spk pqpk (some o) ek ct keys →
      LoggedBefore (PQXDHEvent.OPKUsed b o) tr.length tr)
    (hco : ∀ b o, ev = PQXDHEvent.CompromisedOPK b o →
      ¬ LoggedBefore (PQXDHEvent.OPKUsed b o) tr.length tr) :
    BobDoneOpkInv (tr.append (EvE ev)) := by
  have hle := Trace.append_le tr (EvE ev)
  refine ⟨fun b a ikB ikA spk pqpk o ek ct keys i hi =>
      (CompTrace.eventLoggedAt_append_same hi).elim
        (fun ⟨_, hi'⟩ => loggedBefore_mono hle (h.1 b a ikB ikA spk pqpk o ek ct keys i hi'))
        (fun ⟨hi_eq, heq⟩ => hi_eq ▸ loggedBefore_mono hle (hbd _ _ _ _ _ _ _ _ _ _ heq)),
    fun b o k hk ⟨j, hj, hjk⟩ => ?_⟩
  rcases CompTrace.eventLoggedAt_append_same hk with ⟨_, hk'⟩ | ⟨rfl, heq⟩
  · rcases CompTrace.eventLoggedAt_append_same hj with ⟨_, hj'⟩ | ⟨rfl, _⟩
    · exact h.2 b o k hk' ⟨j, hj', hjk⟩
    · have := Trace.EventLoggedAt_implies_i_le_length _ k tr hk'; omega
  · rcases CompTrace.eventLoggedAt_append_same hj with ⟨_, hj'⟩ | ⟨rfl, _⟩
    · exact hco b o heq ⟨j, hj', hjk⟩
    · omega

theorem not_loggedBefore_opkUsed_of_opkUsedB_eq_false {tr : ExecTrace} {b : Participant}
    {o : Bytes} (h : opkUsedB tr b o = false) {k : Nat} :
    ¬ LoggedBefore (PQXDHEvent.OPKUsed b o) k tr := by
  rintro ⟨j, hj, _⟩
  have hlt := Trace.EventLoggedAt_implies_i_le_length _ j tr hj
  rw [DY.Trace.EventLoggedAt_eq_1] at hj
  have ht : opkUsedB tr b o = true := by
    unfold opkUsedB; rw [DY.Libsignal.TripleRatchet.anyEventOnTrace_eq_at?, List.any_eq_true]
    exact ⟨j, List.mem_range.mpr hlt, by rw [hj]; simp⟩
  rw [h] at ht; cases ht

theorem SpqrInv.compOpk_loggedBefore {tr : ExecTrace} (hinv : SpqrInv tr)
    {b a : Participant} {ikB ikA spk pqpk o ek ct : Bytes} {keys : HandshakeKeys} {i : Nat}
    (hDone : tr.EventLoggedAt (PQXDHEvent.BobDone b a ikB ikA spk pqpk (some o) ek ct keys) i)
    (hEv : tr.EventLogged (PQXDHEvent.CompromisedOPK b o)) :
    LoggedBefore (PQXDHEvent.CompromisedOPK b o) i tr := by
  obtain ⟨k, hk⟩ := hEv
  obtain ⟨u, hu, hui⟩ := hinv.opkOrder.1 _ _ _ _ _ _ _ _ _ _ _ hDone
  exact ⟨k, hk, Nat.lt_of_not_ge fun hge => hinv.opkOrder.2 b o k hk ⟨u, hu, by omega⟩⟩

/-- `SpqrInv` holds on the empty execution trace. -/
theorem spqrInv_nil : SpqrInv (Trace.nil : ExecTrace) where
  netPub b h := (DY.Trace.BaseAttackerKnows_eq_1 b ▸ h).elim
  stOK _ _ _ h := (storedAt_nil h).elim
  trStOK _ _ _ h := (trStoredAt_nil h).elim
  skipOK _ _ _ _ _ _ _ h := (eventLoggedAt_nil h).elim
  irHonest _ _ _ _ h := (eventLoggedAt_nil h).elim
  irCorrupt _ _ _ _ h := (eventLoggedAt_nil h).elim
  aliceDone _ _ _ _ _ _ _ _ _ _ _ h := (eventLoggedAt_nil h).elim
  bobDone _ _ _ _ _ _ _ _ _ _ _ h := (eventLoggedAt_nil h).elim
  opkOrder := BobDoneOpkInv.nil

/-- `Inv` is preserved by running `x` on any trace. -/
@[expose] def Preserves (Inv : ExecTrace → Prop) {α : Type} (x : Traceful α) : Prop :=
  ∀ tr, Inv tr → Inv (x.run tr).2.val

theorem ikAt_owner_unique {tr : ExecTrace} {p₁ p₂ : Participant} {r : Bytes}
    (h₁ : IKAt tr p₁ r) (h₂ : IKAt tr p₂ r) : p₁ = p₂ := by
  obtain ⟨t₁, hr₁, _, hev₁⟩ := h₁; obtain ⟨t₂, hr₂, _, hev₂⟩ := h₂
  obtain rfl := (rnd_inj (hr₁.symm.trans hr₂)).1
  rw [DY.Trace.EventLoggedAt_eq_1] at hev₁ hev₂
  cases hev₁.symm.trans hev₂; rfl

/-! ## Generic `SpqrInv` Monotonicity and Single-Append Combinators -/

/-- Lift `SpqrInv tr` to any extension `tr ≤ tr'` by discharging each component either from `tr`
or directly on `tr'`. -/
theorem SpqrInv.of_le {tr tr' : ExecTrace} (hinv : SpqrInv tr) (hle : tr ≤ tr')
    (hNet : ∀ x, tr'.BaseAttackerKnows x → tr.BaseAttackerKnows x ∨ Pub tr' x)
    (hSt : ∀ me st idx, StoredAt tr' me st idx → StoredAt tr me st idx ∨ KindOK tr' me st)
    (hTRSt : ∀ me st idx, TRStoredAt tr' me st idx → TRStoredAt tr me st idx ∨ TRStateOK tr' me st)
    (hSkip : ∀ s rPk ctr seed rIdx src idx,
      tr'.EventLoggedAt (TREvent.SkippedKeyStored s rPk ctr seed rIdx src) idx →
      tr.EventLoggedAt (TREvent.SkippedKeyStored s rPk ctr seed rIdx src) idx ∨ SkippedKeyOK tr' seed)
    (hIrH : ∀ p ik vkp r, tr'.EventLoggedAt (PQXDHEvent.IdentityRegistered p ik vkp true) r →
      tr.EventLoggedAt (PQXDHEvent.IdentityRegistered p ik vkp true) r ∨
      ∃ s, IKAt tr' p s ∧ ik = dhPk s ∧ vkp = Signature.vk s)
    (hIrC : ∀ p ik vkp r, tr'.EventLoggedAt (PQXDHEvent.IdentityRegistered p ik vkp false) r →
      tr.EventLoggedAt (PQXDHEvent.IdentityRegistered p ik vkp false) r ∨
      tr'.EventLoggedAt (PQXDHEvent.CompromisedIK p ik) (r + 1))
    (hAD : ∀ a b ikA ikB spk pqpk opk ek ct keys i,
      tr'.EventLoggedAt (PQXDHEvent.AliceDone a b ikA ikB spk pqpk opk ek ct keys) i →
      tr.EventLoggedAt (PQXDHEvent.AliceDone a b ikA ikB spk pqpk opk ek ct keys) i ∨
      AliceDoneFacts tr' a b ikA ikB spk pqpk opk ek ct keys i)
    (hBD : ∀ b a ikB ikA spk pqpk opk ek ct keys i,
      tr'.EventLoggedAt (PQXDHEvent.BobDone b a ikB ikA spk pqpk opk ek ct keys) i →
      tr.EventLoggedAt (PQXDHEvent.BobDone b a ikB ikA spk pqpk opk ek ct keys) i ∨
      BobDoneFacts tr' b a ikB ikA spk pqpk opk ek ct keys i)
    (hOpk : BobDoneOpkInv tr') : SpqrInv tr' where
  netPub x hx := (hNet x hx).elim (fun h => (hinv.netPub x h).mono hle) id
  stOK me st idx h := (hSt me st idx h).elim (fun h => (hinv.stOK me st idx h).mono hle) id
  trStOK me st idx h := (hTRSt me st idx h).elim (fun h => (hinv.trStOK me st idx h).mono hle) id
  skipOK s rPk ctr seed rIdx src idx h :=
    (hSkip s rPk ctr seed rIdx src idx h).elim
      (fun h => (hinv.skipOK s rPk ctr seed rIdx src idx h).mono hle) id
  irHonest p ik vkp r h := (hIrH p ik vkp r h).elim (fun h =>
    let ⟨s, hs, h1, h2⟩ := hinv.irHonest p ik vkp r h; ⟨s, hs.mono hle, h1, h2⟩) id
  irCorrupt p ik vkp r h :=
    (hIrC p ik vkp r h).elim (fun h => evAt_mono hle (hinv.irCorrupt p ik vkp r h)) id
  aliceDone a b ikA ikB spk pqpk opk ek ct keys i h :=
    (hAD a b ikA ikB spk pqpk opk ek ct keys i h).elim
      (fun h => (hinv.aliceDone a b ikA ikB spk pqpk opk ek ct keys i h).mono hle) id
  bobDone b a ikB ikA spk pqpk opk ek ct keys i h :=
    (hBD b a ikB ikA spk pqpk opk ek ct keys i h).elim
      (fun h => (hinv.bobDone b a ikB ikA spk pqpk opk ek ct keys i h).mono hle) id
  opkOrder := hOpk

private theorem SpqrInv.append_nonPQEv {E : Type} [ExecTraceTypes.Has E] {tr : ExecTrace}
    (hinv : SpqrInv tr) (e : E)
    (hNet : ∀ x, (tr.append e).BaseAttackerKnows x → tr.BaseAttackerKnows x ∨ Pub (tr.append e) x)
    (hnone_ev : (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) : Option EvEntry) = none := by rfl)
    (hSt : ∀ me st idx, StoredAt (tr.append e) me st idx →
      StoredAt tr me st idx ∨ KindOK (tr.append e) me st := by
      exact fun _ _ _ h => .inl (CompTrace.pqxdhStoredAt_append_other rfl h))
    (hTRSt : ∀ me st idx, TRStoredAt (tr.append e) me st idx →
      TRStoredAt tr me st idx ∨ TRStateOK (tr.append e) me st := by
      exact fun _ _ _ h => .inl (CompTrace.trStateStoredAt_append_other rfl h))
    (hSkip : ∀ s rPk ctr seed rIdx src idx,
      (tr.append e).EventLoggedAt (TREvent.SkippedKeyStored s rPk ctr seed rIdx src) idx →
      tr.EventLoggedAt (TREvent.SkippedKeyStored s rPk ctr seed rIdx src) idx ∨
        SkippedKeyOK (tr.append e) seed := by
      exact fun _ _ _ _ _ _ _ h => .inl (CompTrace.eventLoggedAt_append_other rfl h)) :
    SpqrInv (tr.append e) :=
  hinv.of_le (Trace.append_le tr e) hNet hSt hTRSt hSkip
    (fun _ _ _ _ h => .inl (CompTrace.eventLoggedAt_append_other hnone_ev h))
    (fun _ _ _ _ h => .inl (CompTrace.eventLoggedAt_append_other hnone_ev h))
    (fun _ _ _ _ _ _ _ _ _ _ _ h => .inl (CompTrace.eventLoggedAt_append_other hnone_ev h))
    (fun _ _ _ _ _ _ _ _ _ _ _ h => .inl (CompTrace.eventLoggedAt_append_other hnone_ev h))
    (hinv.opkOrder.append_other hnone_ev)

theorem SpqrInv.append_net {tr : ExecTrace} (hinv : SpqrInv tr) {msg : Bytes}
    (hmsg : Pub (tr.append (NetE msg)) msg) : SpqrInv (tr.append (NetE msg)) :=
  hinv.append_nonPQEv (NetE msg) fun x hx =>
    ((CompTrace.baseAttackerKnows_append_net tr msg x).mp hx).elim (fun h => .inr (h ▸ hmsg)) .inl

theorem SpqrInv.append_rnd {tr : ExecTrace} (hinv : SpqrInv tr) (n : Nat) :
    SpqrInv (tr.append (RndE n)) :=
  hinv.append_nonPQEv (RndE n) fun x hx => .inl ((CompTrace.baseAttackerKnows_append_rnd tr n x).mp hx)

theorem SpqrInv.append_cEv {tr : ExecTrace} (hinv : SpqrInv tr) (ev : ComposedEvent) :
    SpqrInv (tr.append (CEvE ev)) :=
  hinv.append_nonPQEv (CEvE ev) fun x hx => .inl ((CompTrace.baseAttackerKnows_append_cEv tr ev x).mp hx)

theorem SpqrInv.append_st {tr : ExecTrace} (hinv : SpqrInv tr) {me : Participant}
    {st : PQXDHState} (hok : KindOK tr me st) : SpqrInv (tr.append (StE me st)) :=
  hinv.append_nonPQEv (StE me st)
    (fun x hx => .inl ((CompTrace.baseAttackerKnows_append_pqSt tr me st x).mp hx))
    (hSt := fun _ _ _ h => (CompTrace.pqxdhStoredAt_append_same h).elim
      (fun ⟨_, h'⟩ => .inl h') (fun ⟨_, h1, h2⟩ => h1 ▸ h2 ▸ .inr (hok.mono (Trace.append_le tr _))))

theorem SpqrInv.append_trSt {tr : ExecTrace} (hinv : SpqrInv tr) {me : Participant}
    {st : TRState} (hok : TRStateOK tr me st) : SpqrInv (tr.append (TRStE me st)) :=
  hinv.append_nonPQEv (TRStE me st)
    (fun x hx => .inl ((CompTrace.baseAttackerKnows_append_trSt tr me st x).mp hx))
    (hTRSt := fun _ _ _ h => (CompTrace.trStateStoredAt_append_same h).elim
      (fun ⟨_, h'⟩ => .inl h') (fun ⟨_, h1, h2⟩ => h1 ▸ h2 ▸ .inr (hok.mono (Trace.append_le tr _))))

theorem SpqrInv.append_trEv {tr : ExecTrace} {ev : TREvent} (hinv : SpqrInv tr)
    (hskip : ∀ s rPk ctr seed rIdx src,
      ev = TREvent.SkippedKeyStored s rPk ctr seed rIdx src → SkippedKeyOK tr seed) :
    SpqrInv (tr.append (TREvE ev)) :=
  hinv.append_nonPQEv (TREvE ev)
    (fun x hx => .inl ((CompTrace.baseAttackerKnows_append_trEv tr ev x).mp hx))
    (hSkip := fun s rPk ctr seed rIdx src _ h => (CompTrace.eventLoggedAt_append_same h).elim
      (fun ⟨_, h'⟩ => .inl h')
      (fun ⟨_, heq⟩ => .inr ((hskip s rPk ctr seed rIdx src heq).mono (Trace.append_le tr _))))

theorem SpqrInv.append_ev {tr : ExecTrace} {ev : PQXDHEvent} (hinv : SpqrInv tr)
    (hIrH : ∀ p ik vkp, ev = PQXDHEvent.IdentityRegistered p ik vkp true →
      ∃ s, IKAt (tr.append (EvE ev)) p s ∧ ik = dhPk s ∧ vkp = Signature.vk s)
    (hIrC : ∀ p ik vkp, ev = PQXDHEvent.IdentityRegistered p ik vkp false → False)
    (hAD : ∀ a b ikA ikB spk pqpk opk ek ct keys,
      ev = PQXDHEvent.AliceDone a b ikA ikB spk pqpk opk ek ct keys →
      AliceDoneFacts (tr.append (EvE ev)) a b ikA ikB spk pqpk opk ek ct keys tr.length)
    (hBD : ∀ b a ikB ikA spk pqpk opk ek ct keys,
      ev = PQXDHEvent.BobDone b a ikB ikA spk pqpk opk ek ct keys →
      BobDoneFacts (tr.append (EvE ev)) b a ikB ikA spk pqpk opk ek ct keys tr.length)
    (hOpk : BobDoneOpkInv (tr.append (EvE ev))) :
    SpqrInv (tr.append (EvE ev)) :=
  hinv.of_le (Trace.append_le tr _)
    (fun x hx => .inl ((CompTrace.baseAttackerKnows_append_pqEv tr ev x).mp hx))
    (fun _ _ _ h => .inl (CompTrace.pqxdhStoredAt_append_other rfl h))
    (fun _ _ _ h => .inl (CompTrace.trStateStoredAt_append_other rfl h))
    (fun _ _ _ _ _ _ _ h => .inl (CompTrace.eventLoggedAt_append_other rfl h))
    (fun p ik vkp _ h => (CompTrace.eventLoggedAt_append_same h).elim
      (fun ⟨_, h'⟩ => .inl h') (fun ⟨_, heq⟩ => .inr (hIrH p ik vkp heq)))
    (fun p ik vkp _ h => (CompTrace.eventLoggedAt_append_same h).elim
      (fun ⟨_, h'⟩ => .inl h') (fun ⟨_, heq⟩ => (hIrC p ik vkp heq).elim))
    (fun _ _ _ _ _ _ _ _ _ _ _ h => (CompTrace.eventLoggedAt_append_same h).elim
      (fun ⟨_, h'⟩ => .inl h') (fun ⟨hi, heq⟩ => hi ▸ .inr (hAD _ _ _ _ _ _ _ _ _ _ heq)))
    (fun _ _ _ _ _ _ _ _ _ _ _ h => (CompTrace.eventLoggedAt_append_same h).elim
      (fun ⟨_, h'⟩ => .inl h') (fun ⟨hi, heq⟩ => hi ▸ .inr (hBD _ _ _ _ _ _ _ _ _ _ heq)))
    hOpk

end Symbolic.Swarm.COMPOSED.CompInv
