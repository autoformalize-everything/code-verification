/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.LibsignalE2E.SchemeModel
public import Symbolic.Proofs.Hooks2.BridgeXPure -- proof-setup: allow-public-import
public import Symbolic.Proofs.Refinement.RecordBytesBridge -- proof-setup: allow-public-import
public import Symbolic.Proofs.RngG.R3ModelInv -- proof-setup: allow-public-import
public import Symbolic.Proofs.SR.RecvSpecWPure -- proof-setup: allow-public-import
public import Symbolic.Proofs.SR.SendSpecWPure -- proof-setup: allow-public-import
public import Symbolic.Proofs.SpecLemmas.CliPureBytes -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Cli.RecordBridge -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Grow.Defs
public import Symbolic.Proofs.Swarm.CREF.OooPure -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.RecvPrekeyNew.AcceptHypsPure
public import Symbolic.Proofs.Swarm.CREF.RelPure -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.FreshSigma -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.PureCanon -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.RecvDec -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.SrHonestVer -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.TRREF.GrowthRecord.DRBound -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.TRREF.SpqrSemOf -- proof-setup: allow-public-import
import Batteries.Data.UInt
import DyLeanLemmas.DY.Actions.Network
import DyLeanLemmas.DY.Actions.ProtocolEvent
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Manipulation
import DyLeanLemmas.DY.Trace.Monad
import LibsignalBinary.UntrustedSpecs.Wire.ConsumeMessageKey
import Symbolic.Proofs.RngG.R3Canon
import Symbolic.Proofs.SR.MsgX.TopPureX
import Symbolic.Proofs.SpecLemmas.Model.EquationalTheory.TrWireMsg
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.RecvDecStepCommonPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.RecvDecStepSpqrHonestPure
import Symbolic.Proofs.Swarm.CREF.Initiate.InitRej
import Symbolic.Proofs.Swarm.CREF.ModelBridge
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.Swarm.CREF.TR.G1.WireShapeInj
import Symbolic.Proofs.Swarm.CREF.TR.Leaks
import Symbolic.Proofs.Swarm.CREF.TR.PQModelRunNil
import Symbolic.Proofs.Swarm.CREF.TR.RecvRep
import Symbolic.Proofs.Swarm.SharedHelpers
import Symbolic.Proofs.Swarm.TRREF.EncodeRecordPqInj
import Symbolic.Proofs.Swarm.TRREF.GrowthRecvPure.BranchesBPure

/-!
# Cached Skipped-Key Decrypt Helpers

Proves skipped-key extraction, `decSkippedTr` trace preservation, shared `pureEvalRecvWireWithCoinsW`
branch inversion, and forged decrypt representation lemmas for whisper receive branches.
-/

public section

set_option autoImplicit false
cref_hide_foreign_instances

namespace CryptoVerification.E2E.Pqxdh.WireEntries.SymP3

open CryptoGames CryptoGames.LibsignalSession CryptoGames.LibsignalSessionApi
open CryptoVerification.LibsignalTripleRatchet
open CryptoVerification.LibsignalProtoCodec
open CryptoVerification.E2E.Bin

abbrev encodeRecord := CryptoVerification.E2E.Record.encodeRecord

structure RecvWireGhost where
  who        : BitVec 32
  aPtr       : BitVec 64
  meBytes    : List (BitVec 8)
  stateBytes : List (BitVec 8)
  sess       : Session (List (BitVec 8))
  wirePtr    : BitVec 64
  wireBytes  : List (BitVec 8)
  cur        : BitVec 64
  rest       : List (BitVec 8)
  tlsInit    : Option (BitVec 64 × BitVec 64)

end CryptoVerification.E2E.Pqxdh.WireEntries.SymP3

namespace Symbolic.Swarm.TRREF.B3Defs.SymP3

open CryptoGames CryptoGames.LibsignalSession CryptoGames.LibsignalSessionApi
open CryptoVerification
open CryptoVerification.LibsignalTripleRatchet
open CryptoVerification.LibsignalPublicApi CryptoVerification.LibsignalProtoCodec
open CryptoVerification.E2E
open CryptoVerification.E2E.Bin
open CryptoVerification.E2E.Record
open CryptoVerification.E2E.RecordX
open CryptoVerification.E2E.Pqxdh.WireEntries CryptoVerification.E2E.Pqxdh.WireEntries.SymP3

end Symbolic.Swarm.TRREF.B3Defs.SymP3

namespace Symbolic.Swarm.TRREF.GrowthRecordPure

open CryptoGames CryptoGames.LibsignalSession CryptoGames.LibsignalSessionApi
open CryptoVerification.LibsignalTripleRatchet CryptoVerification.LibsignalProtoCodec
open CryptoVerification.E2E.Bin (storedSession inMemAnswers)
open CryptoVerification.E2E.Record
open Proofs.libsignal.SR (AesW messageDecryptSignalW)
open Symbolic.Swarm.CREF (SpqrOooBounded)
open CryptoProofLib.Refinement (ExternInterpretation)
open Symbolic.Swarm.TRREF.GrowthRecord (DRCaps extLen_add_pq_le_encodeRecord extLen_decrypt_le
  encodeRecord_lt_of_growth)
open DY.Libsignal.Refinement (sha256CompressFunction)
open Symbolic.Swarm.TRREF.SpqrSemOf (spqrModelOf)

/-- Projection of an `SpqrModel` to `CryptoGames.LibsignalSession.Spqr`. -/
@[expose] def pureSpqr (M : SpqrModel) : Spqr (List (BitVec 8)) (List (BitVec 8)) :=
  ⟨fun _ _ => [], M.send, M.recv, M.sendPanics, M.recvPanics⟩

theorem drCaps_of_pureBinCanonSession {s : Session (List (BitVec 8))}
    (h : Symbolic.Swarm.CREF.TR.Pure.PureBinCanonSession s) : DRCaps s :=
  ⟨h.2.1, h.2.2.1⟩

theorem pq_length_le_encodeRecord_pure (s : Session (List (BitVec 8))) :
    s.state.pqRatchetState.length ≤ (encodeRecord ⟨some s⟩).length := by
  have := extLen_add_pq_le_encodeRecord s; omega

theorem pq_length_lt_of_hrec_pure (sess : Session (List (BitVec 8)))
    (hrec : (encodeRecord ⟨some sess⟩).length < 2 ^ 32 - 2 ^ 20) :
    sess.state.pqRatchetState.length < 2 ^ 32 :=
  Nat.lt_of_le_of_lt (pq_length_le_encodeRecord_pure sess) (Nat.lt_of_lt_of_le hrec (Nat.sub_le _ _))

/-- One successful `recv` step at `spqrModelOf i` preserves `SpqrOooBounded` and grows the PQ
state by at most `2^17` bytes. -/
theorem spqrModelOf_recv_growth_pure (i : ExternInterpretation) (pq m pq' : List (BitVec 8))
    (salt : CryptoGames.HKDF.Salt) (hb : SpqrOooBounded pq) (hlen : pq.length < 2 ^ 32)
    (h : (pureSpqr (spqrModelOf i)).recv pq m = .ok (pq', salt)) :
    SpqrOooBounded pq' ∧ pq'.length ≤ pq.length + 2 ^ 17 := by
  change (spqrModelOf i).recv pq m = .ok (pq', salt) at h
  unfold spqrModelOf SpqrSemOf.spqrV1WithMac CryptoVerification.LibsignalSpqrV1.toSpqrModel at h
  dsimp only at h
  cases hr : CryptoVerification.LibsignalSpqrV1.recv (SpqrSemOf.spqrDepsWithMac
      (sha256CompressFunction i) (SpqrSemOf.mlkemOf i) (SpqrSemOf.hmacFnOf i))
      (CryptoVerification.LibsignalSpqrV1.spqrHkdfWith (sha256CompressFunction i)) pq m with
  | error e => rw [hr] at h; rcases e with e | e <;> cases h
  | ok r =>
    rw [hr] at h; dsimp only at h
    cases hs : CryptoVerification.LibsignalSpqrV1.recvKeyToSalt? r.key with
    | none => rw [hs] at h; cases h
    | some s =>
      rw [hs] at h; cases h
      exact GrowthRecvPure.spqr_recv_growth _ _ _ pq m r.state r.key hb hlen
        (by unfold SpqrSemOf.spqrRecvB SpqrSemOf.spqrV1RecvWithMac
              CryptoVerification.LibsignalSpqrV1.toSpqrRecvModel
            dsimp only; rw [hr])

/-- Polymorphic post-state characterization of `storedSession` after `messageDecryptSignalW`. -/
theorem storedSession_decryptW_post_pure {Addr Key : Type} (C : Crypto) (W : AesW)
    (spqr : Spqr (List (BitVec 8)) Key) (ser : Addr → Addr → Option (List (BitVec 8)))
    (msg : SignalMessage) (rem loc : Addr) (coins : BitVec 256) (sess : Session (List (BitVec 8))) :
    storedSession sess (messageDecryptSignalW C W spqr ser (inMemAnswers sess) msg rem loc coins).2 =
        sess ∨
      ∃ (st' : SessionState (List (BitVec 8))) (salt : CryptoGames.HKDF.Salt),
        storedSession sess
            (messageDecryptSignalW C W spqr ser (inMemAnswers sess) msg rem loc coins).2 =
          { sess with state := st', pendingPreKey := none, pendingKyberPreKey := none } ∧
        spqr.recv sess.state.pqRatchetState msg.pqRatchet = .ok (st'.pqRatchetState, salt) ∧
        ((∀ c ∈ sess.state.receiverChains, c.messageKeys.length ≤ maxMessageKeys) →
          ∀ c ∈ st'.receiverChains, c.messageKeys.length ≤ maxMessageKeys) ∧
        (SeedsLen32 sess.state → SeedsLen32 st') ∧
        (sess.state.receiverChains.length ≤ maxReceiverChains →
          st'.receiverChains.length ≤ maxReceiverChains) := by
  rcases Proofs.libsignal.SR.MsgX.TopPure.storedSession_decryptW_cases C W spqr ser
      msg rem loc coins sess with h | ⟨pt, st', htr, h⟩
  · exact Or.inl h
  · right
    obtain ⟨_, _, _, newPq, salt, -, -, hspqr, -, hst', -⟩ := Proofs.libsignal.RngG.R3.decryptW_ok_branch htr
    obtain ⟨-, -, -, hSeeds, -, hLe, -, -⟩ :=
      Proofs.libsignal.RngG.R3.tryDecryptFromRecordW_ok_state_props htr
    exact ⟨st', salt, h, hst' ▸ hspqr,
      fun hMk => Proofs.libsignal.SR.MsgX.TopPure.msgKeysLe_of_tryDecryptFromRecordW hMk htr,
      hSeeds, hLe⟩

/-- Address-polymorphic record-length `< 2^32` bound after `messageDecryptSignalW` at
`pureSpqr (spqrModelOf i)`. -/
theorem encodeRecord_storedSession_decryptW_lt_pure {Addr : Type} (C : Crypto) (W : AesW)
    (i : ExternInterpretation) (ser : Addr → Addr → Option (List (BitVec 8)))
    (msg : SignalMessage) (rem loc : Addr) (coins : BitVec 256) (sess : Session (List (BitVec 8)))
    (hcaps : DRCaps sess) (hooo : SpqrOooBounded sess.state.pqRatchetState)
    (hrec : (encodeRecord ⟨some sess⟩).length < 2 ^ 32 - 2 ^ 20) :
    (encodeRecord ⟨some (storedSession sess (messageDecryptSignalW C W (pureSpqr (spqrModelOf i))
        ser (inMemAnswers sess) msg rem loc coins).2)⟩).length < 2 ^ 32 := by
  rcases storedSession_decryptW_post_pure C W (pureSpqr (spqrModelOf i)) ser msg rem loc coins sess with
    h | ⟨st', salt, h, hrecv, hMk, hSeeds, hLe⟩
  · rw [h]; exact Nat.lt_of_lt_of_le hrec (Nat.sub_le _ _)
  · rw [h]
    have hgrow :=
      (spqrModelOf_recv_growth_pure i _ _ _ salt hooo (pq_length_lt_of_hrec_pure sess hrec) hrecv).2
    exact encodeRecord_lt_of_growth sess _
      ⟨hLe hcaps.1, fun c hc => ⟨hMk (fun c hc => (hcaps.2 c hc).1) c hc,
        hSeeds (fun c hc mk hmk => (hcaps.2 c hc).2 mk hmk) c hc⟩⟩
      (extLen_decrypt_le sess st') hgrow hrec

/-- Address-polymorphic `SpqrOooBounded` preservation after `messageDecryptSignalW` at
`pureSpqr (spqrModelOf i)`. -/
theorem spqrOooBounded_storedSession_decryptW_pure {Addr : Type} (C : Crypto) (W : AesW)
    (i : ExternInterpretation) (ser : Addr → Addr → Option (List (BitVec 8)))
    (msg : SignalMessage) (rem loc : Addr) (coins : BitVec 256) (sess : Session (List (BitVec 8)))
    (hooo : SpqrOooBounded sess.state.pqRatchetState)
    (hlen : sess.state.pqRatchetState.length < 2 ^ 32) :
    SpqrOooBounded (storedSession sess (messageDecryptSignalW C W (pureSpqr (spqrModelOf i)) ser
        (inMemAnswers sess) msg rem loc coins).2).state.pqRatchetState := by
  rcases storedSession_decryptW_post_pure C W (pureSpqr (spqrModelOf i)) ser msg rem loc coins sess with
    h | ⟨st', salt, h, hrecv, -, -, -⟩
  · rw [h]; exact hooo
  · rw [h]; exact (spqrModelOf_recv_growth_pure i _ _ _ salt hooo hlen hrecv).1

abbrev spqrOooBounded_recvWire_storedSession := @spqrOooBounded_storedSession_decryptW_pure

end Symbolic.Swarm.TRREF.GrowthRecordPure

namespace Symbolic.Swarm.CREF.CliPure.TR.PureRecvEval
open Symbolic.Swarm.CREF.TR hiding runMoves_append runTrace_append runTrace_snoc runVis_append runVis_snoc

cref_open
cref_open_tr

open DY DY.Comparse DY.Literal DY.Libsignal
open DY.Libsignal.HwEvents
open CryptoGames CryptoGames.HMAC CryptoGames.HKDF
open CryptoGames.LibsignalSession CryptoGames.LibsignalSessionApi
open CryptoVerification.LibsignalTripleRatchet (SpqrModel)
open CryptoVerification.LibsignalProtoCodec
open CryptoVerification.E2E.Bin (Role evalOpen storedSession inMemAnswers)
open CryptoVerification.E2E.Record (encodeRecord)
open CryptoVerification.E2E.Pqxdh.WireEntries.SymP3 (RecvWireGhost)
open Proofs.libsignal.SR
open Symbolic.Swarm.CREF Symbolic.Swarm.CREF.CliPure
open Symbolic.Swarm.CREF.CliPure.TR
open Symbolic.Swarm.TRREF.GrowthRecordPure (pureSpqr)

/-! ## Pure Address Serialization, Coins, and `pureEvalRecvWireWithCoinsW` -/

@[expose] def pureRoleParty : Role → CryptoGames.Party
  | .alice => .A
  | .bob => .B

@[expose] def pureSerializeRole (sender recipient : Role) : Option (List (BitVec 8)) :=
  CryptoVerification.E2E.serializedPartyAddresses CryptoVerification.LibsignalTripleRatchetRepr.uuidTryParse
    (pureRoleParty sender) (pureRoleParty recipient)

abbrev pureCoinsOf (rest : List (BitVec 8)) : BitVec 256 :=
  Symbolic.Swarm.CREF.CliPure.RpkCli.pureCoinsOf rest

/-- Pure predicate testing whether `try_decrypt_with_state` reaches `KeyPair.generate`. -/
abbrev pureDrawsCoins {PQ : Type} (C : Crypto) (st : SessionState PQ) (their : PublicKey) : Bool :=
  Symbolic.Swarm.CREF.CliPure.pureDrawsCoins C st their

theorem pureDrawsCoins_false_of_found {PQ : Type} {C : Crypto} {st : SessionState PQ}
    {their : PublicKey} {ck : ChainKey} (hfind : RatchetState.findReceiverChainKey
        ⟨st.rootKey, st.senderChain, st.receiverChains, st.previousCounter, maxForwardJumps⟩
        their = .ok (some ck)) :
    pureDrawsCoins C st their = false := by
  unfold pureDrawsCoins Symbolic.Swarm.CREF.CliPure.pureDrawsCoins
  simp [hfind]

theorem pureDrawsCoins_true_of_ratchet {PQ : Type} {C : Crypto} {st : SessionState PQ}
    {their : PublicKey} {remIk : IdentityKey} {sc : SenderChain} {rk1 : BitVec 256} {ck : ChainKey}
    (hrem : st.remoteIdentity = some remIk) (hfind : RatchetState.findReceiverChainKey
        ⟨st.rootKey, st.senderChain, st.receiverChains, st.previousCounter, maxForwardJumps⟩
        their = .ok none)
    (hsc : st.senderChain = some sc)
    (hcc : rootCreateChain C st.rootKey their sc.ratchetKey.privateKey = .ok (rk1, ck)) :
    pureDrawsCoins C st their = true := by
  unfold pureDrawsCoins Symbolic.Swarm.CREF.CliPure.pureDrawsCoins
  rw [hfind]
  simp [hrem, hsc, hcc]

theorem pureDrawsCoins_cases {PQ : Type} (C : Crypto) (st : SessionState PQ) (their : PublicKey)
    (h : pureDrawsCoins C st their = true) :
    RatchetState.findReceiverChainKey
        ⟨st.rootKey, st.senderChain, st.receiverChains, st.previousCounter, maxForwardJumps⟩
        their = .ok none ∧
      ∃ sc r, st.senderChain = some sc ∧ rootCreateChain C st.rootKey their sc.ratchetKey.privateKey = .ok r := by
  unfold pureDrawsCoins Symbolic.Swarm.CREF.CliPure.pureDrawsCoins at h
  rw [Bool.and_eq_true] at h; obtain ⟨_, h⟩ := h
  split at h
  · rename_i hf; refine ⟨hf, ?_⟩
    split at h
    · rename_i sc hsc
      split at h
      · rename_i r hr; exact ⟨sc, r, hsc, hr⟩
      · cases h
    · cases h
  · cases h

/-- Pure coin well-formedness predicate for `pureEvalRecvWireWithCoinsW`. -/
def PureDecryptCoinsOk {PQ : Type} (C : Crypto) (st : SessionState PQ) (their : PublicKey)
    (coins : BitVec 256) : Prop :=
  (pureDrawsCoins C st their = false → coins = 0#256) ∧
  (pureDrawsCoins C st their = true → ∃ bs : List (BitVec 8), bs.length = 32 ∧ coins = pureCoinsOf bs)

theorem pureDecryptCoinsOk_of_draws_false {PQ : Type} {C : Crypto} {st : SessionState PQ}
    {their : PublicKey} (h : pureDrawsCoins C st their = false) :
    PureDecryptCoinsOk C st their 0#256 :=
  ⟨fun _ => rfl, fun ht => by rw [h] at ht; cases ht⟩

theorem pureDecryptCoinsOk_of_draws_true {PQ : Type} {C : Crypto} {st : SessionState PQ}
    {their : PublicKey} {bs : List (BitVec 8)} (h : pureDrawsCoins C st their = true) (hlen : bs.length = 32) :
    PureDecryptCoinsOk C st their (pureCoinsOf bs) :=
  ⟨(by intro hf; rw [h] at hf; cases hf), fun _ => ⟨bs, hlen, rfl⟩⟩

theorem tryDecryptFromRecordW_coins_irrel_of_pureDrawsCoins_false {PQ PQC : Type} [Inhabited PQ]
    (C : Crypto) (W_aes : AesW) (spqr : Spqr PQ PQC)
    (expected : Option (List (BitVec 8))) (msg : SignalMessage) (msgType : MessageType)
    (c₁ c₂ : BitVec 256) (st : SessionState PQ) (hrem : st.remoteIdentity.isSome = true)
    (hno : pureDrawsCoins C st msg.senderRatchetKey = false) :
    Proofs.libsignal.SR.SessionState.tryDecryptFromRecordW C W_aes spqr expected msg msgType c₁ st =
      Proofs.libsignal.SR.SessionState.tryDecryptFromRecordW C W_aes spqr expected msg msgType c₂ st :=
  Symbolic.Swarm.CREF.Cli.tryDecryptFromRecordW_coins_irrel_of_drawsCoins_false
    C W_aes spqr expected msg msgType c₁ c₂ st hrem hno

/-- Pure `evalRecvWireWithCoinsW` over `pureSpqr S` and `pureSerializeRole`. -/
@[expose] def pureEvalRecvWireWithCoinsW (C : Crypto) (W : AesW) (S : SpqrModel)
    (g : RecvWireGhost) (coins : BitVec 256) :
    Option (List (BitVec 8) × List (BitVec 8)) :=
  match g.wireBytes with
  | 2#8 :: body =>
    match SignalMessage.tryFrom protoSignalCodec body with
    | .error _ => none
    | .ok msg =>
      match evalOpen g.who g.sess with
      | none => none
      | some (role, sess) =>
        let (res, calls) := messageDecryptSignalW C W (pureSpqr S) pureSerializeRole
          (inMemAnswers sess) msg role.peer role coins
        match res with
        | .ok ptBytes =>
          some (encodeRecord ⟨some (storedSession sess calls)⟩, ptBytes)
        | .error _ => none
  | _ => none

/-! ## Pure `WireRecCanon` and `TRRecordCanon` Inversion and Gate -/

theorem pureEvalRecvWireWithCoinsW_some_inv {C : Crypto} {W : AesW} {S : SpqrModel}
    {g : RecvWireGhost} {coins : BitVec 256} {out : List (BitVec 8) × List (BitVec 8)}
    (h : pureEvalRecvWireWithCoinsW C W S g coins = some out) :
    ∃ (body : List (BitVec 8)) (msg : SignalMessage) (role : Role), g.wireBytes = 2#8 :: body ∧
      SignalMessage.tryFrom protoSignalCodec body = .ok msg ∧
      evalOpen g.who g.sess = some (role, g.sess) ∧
      out.1 = encodeRecord ⟨some (storedSession g.sess
        (messageDecryptSignalW C W (pureSpqr S) pureSerializeRole (inMemAnswers g.sess) msg
          role.peer role coins).2)⟩ := by
  unfold pureEvalRecvWireWithCoinsW at h
  split at h
  · rename_i body hw
    rcases hm : SignalMessage.tryFrom protoSignalCodec body with _ | msg
    · rw [hm] at h; cases h
    · rw [hm] at h; dsimp only at h
      rcases ho : evalOpen g.who g.sess with _ | ⟨role, sess⟩
      · rw [ho] at h; cases h
      · have hsess : sess = g.sess := by
          have ho' := ho; unfold evalOpen at ho'
          cases hwho : Role.ofWho g.who with
          | none => simp [hwho] at ho'
          | some r => simp [hwho] at ho'; exact ho'.2.symm
        subst hsess
        rw [ho] at h; dsimp only at h
        rcases hdc : messageDecryptSignalW C W (pureSpqr S) pureSerializeRole
            (inMemAnswers g.sess) msg role.peer role coins with ⟨err | ptBytes, calls⟩
        · rw [hdc] at h; cases h
        · rw [hdc] at h; simp only [Option.some.injEq] at h; subst h
          exact ⟨body, msg, role, hw, hm, rfl, by rw [hdc]⟩
  · cases h

private theorem encReceiverChain_length_le_encSession_pure (s : Session HwBytes)
    (rc : ReceiverChain) (hrc : rc ∈ s.state.receiverChains) :
    (CryptoVerification.E2E.Record.encReceiverChain rc).length ≤
      (CryptoVerification.E2E.Record.encSession s).length :=
  _root_.Symbolic.Proofs.Swarm.SharedHelpers.encReceiverChain_le_encSession s rc hrc

theorem recordBytes_sessionToRecordRecPending_of_pureCanonical_Q
    {Q : HwBytes → Prop} {bs : HwBytes} {s : Session HwBytes} (hc : TR.Pure.slots_RecordCanonical_Q Q bs s) :
    recordBytes (sessionToRecordRecPending s) = encodeRecord ⟨some s⟩ ∧
      bs = recordBytes (sessionToRecordRecPending s) := by
  obtain ⟨henc_eq, _, ⟨_, _, hchains_sc, halice_lt, _, hpq_lt, hsess_lt⟩⟩ := hc
  have hsess_len : (CryptoVerification.E2E.Record.encSession s).length < 2 ^ 64 := by omega
  have hseeds : ∀ rc ∈ s.state.receiverChains, ∀ mk ∈ rc.messageKeys, mk.seed.length < 2 ^ 63 := by
    intro rc hrc mk hmk; have h32 := (hchains_sc rc hrc).2 mk hmk; omega
  have hrec := recordBytes_sessionToRecordRecPending_eq_encodeRecord s
    (by omega) (by omega) hseeds
    (fun rc hrc' => Nat.lt_of_le_of_lt (encReceiverChain_length_le_encSession_pure s rc hrc') hsess_len)
    hsess_len
  exact ⟨hrec, henc_eq.trans hrec.symm⟩

theorem pqStateOf_of_pureCanonical_Q
    {Q : HwBytes → Prop} {bs : HwBytes} {s : Session HwBytes} (hc : TR.Pure.slots_RecordCanonical_Q Q bs s) :
    pqStateOf bs = s.state.pqRatchetState := by
  have ⟨_, hbs⟩ := recordBytes_sessionToRecordRecPending_of_pureCanonical_Q hc
  rw [hbs, pqStateOf_recordBytes, sessionToRecordRecPending_pqRatchetState]

theorem pqStateOf_eq_of_pureWireRecCanon {bs : List (BitVec 8)} {s : Session (List (BitVec 8))}
    (hwc : TR.Pure.WireRecCanon bs) (henc : bs = encodeRecord ⟨some s⟩) :
    pqStateOf bs = s.state.pqRatchetState := by
  obtain ⟨w, hrc_w, -, -, -, h62, -⟩ := hwc
  have hpq_eq : w.state.pqRatchetState = s.state.pqRatchetState :=
    Symbolic.Swarm.TRREF.EncodeRecordPqInj.encodeRecord_pq_inj_of_eq hrc_w.1 henc h62
  rw [pqStateOf_of_pureCanonical_Q hrc_w, hpq_eq]

theorem trRecordCanon_of_pureWireRecCanon_pqInj
    (r₀ : ProtocolSetup) (p : Participant) {bs : List (BitVec 8)} {s : Session (List (BitVec 8))}
    (hwc : TR.Pure.WireRecCanon bs) (henc : bs = encodeRecord ⟨some s⟩) (hooo : SpqrOooBounded s.state.pqRatchetState)
    (hreclen : bs.length < 2 ^ 32 - 2 ^ 20) :
    TR.Pure.TRRecordCanon r₀ p bs := by
  obtain ⟨sess, hrc, hrin, hrq, hrem, hlen62, hnp⟩ := hwc
  have hpq : sess.state.pqRatchetState = s.state.pqRatchetState :=
    Symbolic.Swarm.TRREF.EncodeRecordPqInj.encodeRecord_pq_inj_of_eq hrc.1 henc hlen62
  refine ⟨sess, hrc, hrin, hrq, hrem, hlen62, hnp, hreclen, ?_⟩
  rw [hpq]; exact hooo

local macro "api_simp" " [" xs:Lean.Parser.Tactic.simpLemma,* "]"
    loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp [Api.run, CryptoGames.LibsignalSessionApi.storeCall, liftProtocol, modify, modifyGet,
      MonadStateOf.modifyGet, ExceptT.run, StateT.run, bind, ExceptT.bind, ExceptT.mk,
      ExceptT.lift, ExceptT.bindCont, StateT.bind, Pure.pure, ExceptT.pure, StateT.pure,
      StateT.modifyGet, throw, throwThe, MonadExceptOf.throw, Id.run, liftM, monadLift,
      MonadLift.monadLift, MonadLiftT.monadLift, StateT.lift, StateT.map, Functor.map, get, getThe,
      MonadStateOf.get, StateT.get, set, MonadStateOf.set, StateT.set, $xs,*] $(loc)?)

/-- A successful in-memory `messageDecryptSignalW` decrypted at the session level and stored the
updated session (pending pre-keys cleared). -/
theorem storedSession_of_decryptOk {Addr Key : Type} (C : Crypto) (W : AesW) (spqr : Spqr (List (BitVec 8)) Key)
    (ser : Addr → Addr → Option (List (BitVec 8))) (msg : SignalMessage) (remote loc : Addr) (coins : BitVec 256)
    (sess : Session (List (BitVec 8))) (ptBytes : List (BitVec 8))
    (hres : (messageDecryptSignalW C W spqr ser (inMemAnswers sess) msg remote loc coins).1 = .ok ptBytes) :
    ∃ st', SessionState.tryDecryptFromRecordW C W spqr (ser remote loc) msg .whisper coins
        sess.state = (.ok ptBytes, st') ∧
      st'.remoteIdentity.isSome ∧
      storedSession sess (messageDecryptSignalW C W spqr ser (inMemAnswers sess) msg remote loc coins).2 =
        { sess with state := st', pendingPreKey := none, pendingKyberPreKey := none } := by
  unfold messageDecryptSignalW inMemAnswers at hres ⊢
  unfold SessionRecord.tryDecryptFromRecordW at hres ⊢
  dsimp only at hres ⊢
  rcases hdec : SessionState.tryDecryptFromRecordW C W spqr (ser remote loc) msg .whisper coins
      sess.state with ⟨ed | pt, st'⟩
  · api_simp [hdec] at hres
  · api_simp [hdec] at hres ⊢
    rcases hr : st'.remoteIdentity with _ | remKey
    · api_simp [hr] at hres
    · api_simp [hr] at hres ⊢
      subst hres
      exact ⟨rfl, rfl⟩

end Symbolic.Swarm.CREF.CliPure.TR.PureRecvEval

namespace Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepPure
open Symbolic.Swarm.CREF.TR hiding SpqrSem at?_append_of_lt compromisesCurrentFrom_append
  forall₂_append getLocalState_fst getLocalState_snd newRandoms_append_rnd ownSaltsFrom_append
  runMoves_append runTrace_append runTrace_snoc runVis_append runVis_snoc run_bind_fst run_bind_snd
open Symbolic.Swarm.CREF.CliPure.TR.RecvDecStep hiding SpqrSem StEntry TREntry
open Symbolic.Swarm.TRREF.SpqrSemOf
cref_open
open DY DY.Comparse DY.Literal DY.Libsignal DY.Libsignal.TripleRatchet
open DY.Libsignal.Refinement (ExternCryptoLawsHold aesCbcDecryptSymbol)
open DY.Libsignal.TripleRatchet.Refinement (wireWhisperTag)
open DY.Libsignal.HwEvents DY.Libsignal.Rust
open CryptoGames CryptoGames.LibsignalSession CryptoGames.LibsignalSessionApi
open CryptoVerification.LibsignalTripleRatchet CryptoVerification.LibsignalProtoCodec
open CryptoVerification.E2E CryptoVerification.E2E.InMem CryptoVerification.E2E.Record
open CryptoVerification.E2E.Bin (Role evalOpen inMemAnswers)
open CryptoVerification.E2E.Pqxdh.WireEntries.SymP3 (RecvWireGhost)
open LibsignalBinary.UntrustedSpecs.Wire.ConsumeMessageKey (mem_set_or mem_of_mem_eraseIdx)
open CryptoProofLib.Refinement (ExternInterpretation)
open Proofs.libsignal.RngG.R3 Proofs.libsignal.RngG.CliPure.R3
open Proofs.libsignal.Hooks2 (cryptoOf')
open Proofs.libsignal.SR (messageDecryptSignalW)
open Swarm.Phase0WholeFunctionBridge (sessionToRecordRec sessionToSessionRec receiverChainToChainRec)
open Symbolic.Swarm.CREF Symbolic.Swarm.CREF.CliPureRcv Symbolic.Swarm.CREF.CliPure.TR
open Symbolic.Swarm.CREF.CliPureRcv.TR Symbolic.Swarm.CREF.TR.FreshSigma
open Symbolic.Swarm.CREF.TR.RecvRep hiding gamma_trWireMsg gamma_litOf
open Symbolic.Swarm.TRREF.GrowthRecordPure (pureSpqr)
open Symbolic.Swarm.CREF.CliPure.TR.PureRecvEval (pureCoinsOf pureSerializeRole pureEvalRecvWireWithCoinsW)
open Symbolic.Swarm.CREF.TR.RecvDec hiding StEntry TREntry
  at?_append_of_lt at?_eq_none_of_le trace_snoc_at_length trace_append_at_length
  at?_append_non_entry isCurrentSnapshot_append_non_st logSkippedKeysTr logSkippedKeysTr_length
  at?_trEntry_logSkippedKeysTr_lt decTailTr decTailTr_length at?_trEntry_decTailTr_lt
  run_bind_fst run_bind_snd getLocalState_fst

abbrev purePinCoins : Option (List (BitVec 8)) → BitVec 256
  | none => 0#256 | some bs => pureCoinsOf bs

private theorem map_eraseRecvChain_eq {α : Type} {l₁ l₂ : List ReceiverChain}
    (h : l₁.map eraseRecvChain = l₂.map eraseRecvChain) (f : ChainRec → α) :
    l₁.map ((f ∘ recChainOfErased) ∘ eraseRecvChain) =
      l₂.map ((f ∘ recChainOfErased) ∘ eraseRecvChain) := by
  simpa only [List.map_map] using congrArg (List.map (f ∘ recChainOfErased)) h

theorem stateRel_of_takeSkippedKey_tr_g1 (interpretation : ExternInterpretation)
    (S : SpqrSem) (g : Ghost) {st : TRState} {s : Session (List (BitVec 8))}
    {their : PublicKey} {counter : BitVec 32} {mkGen : MessageKeyGenerator}
    {r2 : RatchetState} {spqr' : DY.Bytes} {newPqrState : HwBytes}
    (hrel : StateRel interpretation S g st (sessionToRecordRec s))
    (hTake : Mut.exec (RatchetState.takeSkippedKey their counter) (ratchetStateOf s.state) =
      (.ok (some mkGen), r2))
    (hspqr' : gamma interpretation S g spqr' = newPqrState) :
    r2 = { ratchetStateOf s.state with receiverChains := r2.receiverChains } ∧
    StateRel interpretation S g { st with spqr := spqr' } (sessionToRecordRec { s with
        state := { s.state with
          rootKey := r2.rootKey, previousCounter := r2.previousCounter, senderChain := r2.senderChain,
          receiverChains := r2.receiverChains, pqRatchetState := newPqrState, pendingPreKey := false }
        pendingPreKey := none, pendingKyberPreKey := none }) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hr2, hMapErase⟩ := takeSkippedKey_ok_some_inv hTake
  refine ⟨by rw [hr2], ?_⟩
  have hRecChainEq :
      r2.receiverChains.map ((fun c : ChainRec => { c with messageKeys := [] }) ∘ receiverChainToChainRec) =
      s.state.receiverChains.map ((fun c : ChainRec => { c with messageKeys := [] }) ∘ receiverChainToChainRec) :=
    map_eraseRecvChain_eq hMapErase id
  have heq := (stateRel_sessionToRecordRec_iff_tr interpretation S g st s).mp hrel
  rw [stateRel_sessionToRecordRec_iff_tr]
  simp only [eraseSkipped, eraseUnmodelled, sessionToSessionRec, List.map_map] at heq ⊢
  unfold sessionOf at heq ⊢; dsimp only at heq ⊢
  injection heq with h_ver h_loc h_rem h_rk h_pn h_sc h_rc _ _ _ _ _ _
  rw [show r2.rootKey = s.state.rootKey by rw [hr2]; rfl,
    show r2.previousCounter = s.state.previousCounter by rw [hr2]; rfl,
    show r2.senderChain = s.state.senderChain by rw [hr2]; rfl,
    hRecChainEq, h_ver, h_loc, h_rem, h_rk, h_pn, h_sc, h_rc, hspqr']

theorem extract_skippedKeyStored_of_takeSkippedKey_g1
    (interpretation : ExternInterpretation) (r₀ : ProtocolSetup) (S : SpqrSem) (g : Ghost)
    (ms₁ : List Move) {p : Participant} {rec : RecordRec} {st : TRState}
    {s : Session (List (BitVec 8))} {their : PublicKey} {counter : BitVec 32}
    {mkGen : MessageKeyGenerator} {r2 : RatchetState} (hrec_eq : rec = sessionToRecordRec s)
    (hsk_inv : ∀ c ∈ rec.current.receiverChains, ∀ k ∈ c.messageKeys, ∃ pk rIdx srcIdx skIdx seed,
      (runTraceMoves r₀ ms₁).EventLoggedAt
        (TREvent.SkippedKeyStored (st.sessionInfo p) pk (UInt32.ofBitVec k.1) seed rIdx srcIdx) skIdx ∧
      (!skippedKeyUsedB (runTraceMoves r₀ ms₁) skIdx) = true ∧
      (!receiverKeyUsedB (runTraceMoves r₀ ms₁) (st.sessionInfo p) seed (UInt32.ofBitVec k.1) rIdx) = true ∧
      gamma interpretation S g seed = k.2 ∧
      c.senderRatchetKey = Symbolic.Swarm.CREF.TR.serializedKey (gamma interpretation S g pk) ∧
      (findRecvChain st.toDRState.recv pk).isSome = true)
    (hTake : Mut.exec (RatchetState.takeSkippedKey their counter) (ratchetStateOf s.state) =
      (.ok (some mkGen), r2)) :
    ∃ (pk : DY.Bytes) (rIdx srcIdx skIdx : Nat) (seed : DY.Bytes),
      (runTraceMoves r₀ ms₁).EventLoggedAt
        (TREvent.SkippedKeyStored (st.sessionInfo p) pk (UInt32.ofBitVec counter) seed rIdx srcIdx) skIdx ∧
      ((runTraceMoves r₀ ms₁).at? skIdx : Option TREntry) =
        some ⟨TREvent.SkippedKeyStored (st.sessionInfo p) pk (UInt32.ofBitVec counter) seed rIdx srcIdx⟩ ∧
      skippedKeyUsedB (runTraceMoves r₀ ms₁) skIdx = false ∧
      receiverKeyUsedB (runTraceMoves r₀ ms₁) (st.sessionInfo p) seed (UInt32.ofBitVec counter) rIdx = false ∧
      gamma interpretation S g seed = mkGen.seed ∧
      Symbolic.Swarm.CREF.TR.serializedKey (gamma interpretation S g pk) = their.serialize ∧
      (findRecvChain st.toDRState.recv pk).isSome = true := by
  obtain ⟨_, ch, _, _, hch, hsrk, _, _, hmk_ctr, hmk_mem, _, _⟩ := takeSkippedKey_ok_some_inv hTake
  have hmk_pair : (counter, mkGen.seed) ∈ (receiverChainToChainRec ch).messageKeys :=
    hmk_ctr ▸ List.mem_map_of_mem (f := fun mk : MessageKeyGenerator => (mk.counter, mk.seed)) hmk_mem
  obtain ⟨pk, rIdx, srcIdx, skIdx, seed, hlog, hsu_b, hru_b, hseed, hpk_ser, hfind_pk⟩ :=
    hsk_inv (receiverChainToChainRec ch) (hrec_eq ▸ List.mem_map_of_mem (List.mem_of_getElem? hch))
      (counter, mkGen.seed) hmk_pair
  exact ⟨pk, rIdx, srcIdx, skIdx, seed, hlog, by simpa only [DY.Trace.EventLoggedAt_eq_1] using hlog,
    by simpa using hsu_b, by simpa using hru_b, hseed,
    hpk_ser.symm.trans (congrArg PublicKey.serialize hsrk), hfind_pk⟩

private theorem runTrace_snoc_attackerSend (r₀ : ProtocolSetup) (ms : List Move) (b : DY.Bytes) :
    runTraceMoves r₀ (ms ++ [.attackerSend b]) = (runTraceMoves r₀ ms).append (⟨b⟩ : Network.ExecEntryT) := by
  rw [runTrace_snoc]; simp only [Move.next, Move.act, DY.Traceful.run_eq_1,
    DY.Network.sendMessage_eq_1, DY.appendEntry_eq_1, DY.Traceful.mk_eq_1]; rfl

theorem matchedPrefix_decryptSkipped_two_attackerSend_g1
    {interpretation : ExternInterpretation} {r₀ : ProtocolSetup} {S : SpqrSem} {who : List Participant}
    {g' : Ghost} {ms₁ : List Move} {evs acc : List MachineEvent}
    {p : Participant} {stateIdx skIdx rIdx srcIdx : Nat} {spqrMsgIdx : UInt32} {st : TRState}
    {t seed key pqSalt ptTerm spqr' : DY.Bytes} {msg : TRSignalMsg} {body outPt : HwBytes}
    (hmp : MatchedPrefix interpretation r₀ S who g' ms₁ (acc ++ evs))
    (hpqSalt_kn : pqSalt.AttackerKnows (runTraceMoves r₀ ms₁))
    (ht_kn : t.AttackerKnows (runTraceMoves r₀ ms₁))
    (hcur : isCurrentSnapshot (runTraceMoves r₀ ms₁) stateIdx = true)
    (hst : ((PersistentLocalState.getLocalState p stateIdx : Traceful TRState).run
      (runTraceMoves r₀ ms₁)).1 = some st)
    (hparse : parseTrSignalMsg t = some msg) (hver : msg.version = messageVersion)
    (hsk : ((runTraceMoves r₀ ms₁).at? skIdx : Option TREntry) =
      some ⟨TREvent.SkippedKeyStored (st.sessionInfo p) msg.ratchetKey msg.counter seed rIdx srcIdx⟩)
    (hunused : skippedKeyUsedB (runTraceMoves r₀ ms₁) skIdx = false)
    (hspqr : Spqr.spqrRecv st.spqr msg.pqRatchet spqrMsgIdx = some (spqr', key))
    (hmac_eq : msg.mac = computeMac (trMsgKeys pqSalt seed).macKey st.peerIk st.myIk msg.wire)
    (hdec : DY.SymEnc.symDec (trMsgKeys pqSalt seed).cipherKey (trMsgKeys pqSalt seed).iv
      msg.ciphertext = some ptTerm)
    (ht_gam : gamma interpretation S g' t = body) (hpt_gam : gamma interpretation S g' ptTerm = outPt)
    (hwho : who[callCount (runVis r₀ ms₁)]? = some p)
    (ht_rep : t ∈ recvRepresentations interpretation r₀ S g' ms₁ body)
    (hfind : (findRecvChain st.toDRState.recv msg.ratchetKey).isSome = true) :
    MatchedPrefix interpretation r₀ S who g' (ms₁ ++ [.attackerSend pqSalt, .attackerSend t,
        .decryptSkipped p stateIdx ((runTraceMoves r₀ ms₁).length + 1) skIdx (runTraceMoves r₀ ms₁).length spqrMsgIdx false])
      (acc ++ (evs ++ [.recv (wireWhisperTag :: body)] ++ [] ++ [.accept outPt])) := by
  let tr₀ := runTraceMoves r₀ ms₁; let ms₁' := ms₁ ++ [.attackerSend pqSalt]; let ms₂ := ms₁' ++ [.attackerSend t]
  have htr₁ : runTraceMoves r₀ ms₁' = tr₀.append (⟨pqSalt⟩ : Network.ExecEntryT) := runTrace_snoc_attackerSend ..
  have htr₂ : runTraceMoves r₀ ms₂ = (tr₀.append (⟨pqSalt⟩ : Network.ExecEntryT)).append (⟨t⟩ : Network.ExecEntryT) := by
    rw [runTrace_snoc_attackerSend, htr₁]
  have ht_kn1 : t.AttackerKnows (runTraceMoves r₀ ms₁') :=
    htr₁ ▸ DY.Bytes.AttackerKnows_le t _ _ (Trace.append_le _ _) ht_kn
  have hstep := matchedPrefix_step_decryptSkipped (msgIdx := tr₀.length + 1) (pqIdx := tr₀.length)
    (matchedPrefix_attackerSend (matchedPrefix_attackerSend hmp hpqSalt_kn) ht_kn1)
    (by rw [htr₂, isCurrentSnapshot_append_non_st _ _ rfl, isCurrentSnapshot_append_non_st _ _ rfl]; exact hcur)
    (by rw [runTrace_snoc, getLocalState_attackerSend, runTrace_snoc, getLocalState_attackerSend]; exact hst)
    (by rw [runTrace_snoc, htr₁, ← show (tr₀.append (⟨pqSalt⟩ : Network.ExecEntryT)).length = tr₀.length + 1 by
          simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2]]; exact getMessageSentAt_attackerSend _ t)
    hparse hver (by rw [htr₂, at?_append_non_entry _ _ rfl, at?_append_non_entry _ _ rfl]; exact hsk)
    (by rw [htr₂, skippedKeyUsedB_append_non_tr_a2 _ _ rfl, skippedKeyUsedB_append_non_tr_a2 _ _ rfl]; exact hunused)
    hspqr
    (by rw [htr₂, at?_append_of_lt _ _ (by simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2]; omega),
          at?_append_of_lt _ _ (by simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2]; omega)]
        exact Trace.at?_append tr₀ (⟨pqSalt⟩ : Network.ExecEntryT))
    hmac_eq hdec ht_gam hpt_gam
    (by simpa only [ms₂, ms₁', runVis_snoc, vis_attackerSend_nil, List.append_nil] using hwho)
    ⟨by rw [htr₂, ← htr₁]; exact DY.Bytes.AttackerKnows_le t _ _ (Trace.append_le _ _) ht_kn1, ht_rep.2⟩ hfind
  simpa only [ms₂, ms₁', List.append_assoc, List.nil_append, List.cons_append] using hstep

/-! ## Skipped-Key Trace Preservation -/

theorem getLocalState_decSkippedTr_last_g1 (tr : ExecTrace) (me : Participant)
    (stateIdx skIdx rIdx srcIdx : Nat) (st : TRState) (pk seed key pqSalt ptTerm spqr' : DY.Bytes)
    (n : UInt32) :
    ((PersistentLocalState.getLocalState me (tr.length + 4) : Traceful TRState).run
      (decSkippedTr tr me stateIdx skIdx rIdx srcIdx st pk seed key pqSalt ptTerm spqr' n)).1 =
      some { st with spqr := spqr' } := by
  unfold decSkippedTr; dsimp only
  convert getLocalState_append_stEntry_at_length _ me { st with spqr := spqr' } using 4
  simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2]

theorem isCurrentSnapshot_decSkippedTr_last_g1 (tr : ExecTrace) (me : Participant)
    (stateIdx skIdx rIdx srcIdx : Nat) (st : TRState) (pk seed key pqSalt ptTerm spqr' : DY.Bytes)
    (n : UInt32) :
    isCurrentSnapshot (decSkippedTr tr me stateIdx skIdx rIdx srcIdx st pk seed key pqSalt ptTerm spqr' n)
      (tr.length + 4) = true := by
  unfold decSkippedTr; dsimp only
  convert isCurrentSnapshot_append_stEntry_at_length _ me { st with spqr := spqr' } using 2
  simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2]

private theorem eventLoggedAt_append_of_lt_g1 {E : Type} [ExecTraceTypes.Has E]
    (tr : ExecTrace) (e : E) (ev : TREvent) {i : Nat} (hlog : tr.EventLoggedAt ev i) :
    (tr.append e).EventLoggedAt ev i := by
  rw [DY.Trace.EventLoggedAt_eq_1] at hlog ⊢
  have hlt := Trace.at?_eq_some_implies_length_le (EntryT := TREntry) tr i
  rw [hlog] at hlt; rwa [at?_append_of_lt tr e hlt]

theorem eventLoggedAt_decSkippedTr_of_old_g1 (tr : ExecTrace) (me : Participant)
    (stateIdx skIdx rIdx srcIdx : Nat) (st : TRState) (pk seed key pqSalt ptTerm spqr' : DY.Bytes)
    (n : UInt32) (ev : TREvent) {i : Nat} (hlog : tr.EventLoggedAt ev i) :
    (decSkippedTr tr me stateIdx skIdx rIdx srcIdx st pk seed key pqSalt ptTerm spqr' n).EventLoggedAt ev i := by
  unfold decSkippedTr; dsimp only
  repeat refine eventLoggedAt_append_of_lt_g1 _ _ ev ?_
  exact hlog

local macro "prove_usedB_decSkippedTr" : tactic =>
  `(tactic| (
    unfold decSkippedTr; dsimp only;
    rw [someEventOnTraceB_append_non_tr_a2 _ _ rfl, someEventOnTraceB_append_trEntry_a2,
      someEventOnTraceB_append_trEntry_a2, someEventOnTraceB_append_trEntry_a2,
      someEventOnTraceB_append_non_tr_a2 _ _ rfl]; simp only [Bool.or_false]))

theorem skippedKeyUsedB_decSkippedTr_g1 (tr : ExecTrace) (me : Participant)
    (stateIdx skIdx rIdx srcIdx : Nat) (st : TRState) (pk seed key pqSalt ptTerm spqr' : DY.Bytes)
    (n : UInt32) (idx : Nat) :
    skippedKeyUsedB (decSkippedTr tr me stateIdx skIdx rIdx srcIdx st pk seed key pqSalt ptTerm spqr' n) idx =
      (skippedKeyUsedB tr idx || (skIdx == idx)) := by
  unfold skippedKeyUsedB; prove_usedB_decSkippedTr

theorem receiverKeyUsedB_decSkippedTr_g1 (tr : ExecTrace) (me : Participant)
    (stateIdx skIdx rIdx srcIdx : Nat) (st : TRState) (pk seed key pqSalt ptTerm spqr' : DY.Bytes)
    (n : UInt32) (s : SessionInfo) (seed' : DY.Bytes) (cnt' : UInt32) (rIdx' : Nat) :
    receiverKeyUsedB (decSkippedTr tr me stateIdx skIdx rIdx srcIdx st pk seed key pqSalt ptTerm spqr' n)
      s seed' cnt' rIdx' =
      (receiverKeyUsedB tr s seed' cnt' rIdx' ||
        decide (st.sessionInfo me = s ∧ seed = seed' ∧ n = cnt' ∧ rIdx = rIdx')) := by
  unfold receiverKeyUsedB; prove_usedB_decSkippedTr

theorem nodup_and_lt_of_takeSkippedKey_tr_g1
    {s : Session (List (BitVec 8))} {their : PublicKey} {counter : BitVec 32}
    {mkGen : MessageKeyGenerator} {r2 : RatchetState} {newPqrState : HwBytes}
    (hTake : Mut.exec (RatchetState.takeSkippedKey their counter) (ratchetStateOf s.state) =
      (.ok (some mkGen), r2))
    (hnd : ((sessionToRecordRec s).current.receiverChains.map ChainRec.senderRatchetKey).Nodup ∧
      (∀ c ∈ (sessionToRecordRec s).current.receiverChains, (c.messageKeys.map Prod.fst).Nodup) ∧
      ∀ c ∈ (sessionToRecordRec s).current.receiverChains, ∀ k ∈ c.messageKeys,
        ∃ ck, c.chainKey = some ck ∧ k.1 < ck.1) :
    let rec' := sessionToRecordRec { s with
      state := { s.state with
        rootKey := r2.rootKey, previousCounter := r2.previousCounter, senderChain := r2.senderChain,
        receiverChains := r2.receiverChains, pqRatchetState := newPqrState, pendingPreKey := false }
      pendingPreKey := none, pendingKyberPreKey := none }
    (rec'.current.receiverChains.map ChainRec.senderRatchetKey).Nodup ∧
    (∀ c_k ∈ rec'.current.receiverChains, (c_k.messageKeys.map Prod.fst).Nodup) ∧
    (∀ c_k ∈ rec'.current.receiverChains, ∀ k ∈ c_k.messageKeys,
      ∃ ck, c_k.chainKey = some ck ∧ k.1 < ck.1) := by
  intro rec'; obtain ⟨hSrkNodup, hMksNodup, hLt⟩ := hnd
  obtain ⟨ci, ch, idx, _, hch, _, _, _, _, _, hr2, hMapErase⟩ := takeSkippedKey_ok_some_inv hTake
  have hSrkEq : rec'.current.receiverChains.map ChainRec.senderRatchetKey =
      (sessionToRecordRec s).current.receiverChains.map ChainRec.senderRatchetKey := by
    dsimp only [rec', sessionToRecordRec, sessionToSessionRec]; rw [List.map_map, List.map_map]
    exact map_eraseRecvChain_eq hMapErase ChainRec.senderRatchetKey
  have hrc_cases : ∀ c_k ∈ rec'.current.receiverChains,
      c_k = receiverChainToChainRec { ch with messageKeys := ch.messageKeys.eraseIdx idx } ∨
      c_k ∈ (sessionToRecordRec s).current.receiverChains := by
    intro c_k hc_k; dsimp only [rec', sessionToRecordRec, sessionToSessionRec] at hc_k
    rw [hr2] at hc_k; dsimp only [ratchetStateOf] at hc_k
    obtain ⟨rc, hrc_mem, rfl⟩ := List.mem_map.mp hc_k
    exact (mem_set_or s.state.receiverChains ci _ rc hrc_mem).imp (congrArg receiverChainToChainRec)
      List.mem_map_of_mem
  have hch_old : receiverChainToChainRec ch ∈ (sessionToRecordRec s).current.receiverChains :=
    List.mem_map_of_mem (List.mem_of_getElem? hch)
  refine ⟨hSrkEq ▸ hSrkNodup, fun c_k hc_k => ?_, fun c_k hc_k k hk => ?_⟩
  · rcases hrc_cases c_k hc_k with rfl | h_old
    · have hnd0 := hMksNodup _ hch_old
      simp only [receiverChainToChainRec, List.map_map] at hnd0 ⊢
      rw [← List.eraseIdx_map]; exact hnd0.eraseIdx idx
    · exact hMksNodup c_k h_old
  · rcases hrc_cases c_k hc_k with rfl | h_old
    · obtain ⟨mk0, hmk0, rfl⟩ := List.mem_map.mp hk
      exact hLt _ hch_old _ (List.mem_map.mpr ⟨mk0, mem_of_mem_eraseIdx ch.messageKeys idx mk0 hmk0, rfl⟩)
    · exact hLt c_k h_old k hk

theorem trKeyShape_with_spqr_g1 (interpretation : ExternInterpretation) (S : SpqrSem) (g : Ghost)
    (st : TRState) (spqr' : DY.Bytes) :
    TRKeyShape interpretation S g { st with spqr := spqr' } ↔ TRKeyShape interpretation S g st := by
  constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;> exact ⟨h1, h2, h3, h4⟩

/-- Shared branch inversion for `pureEvalRecvWireWithCoinsW` at coins `0#256`. -/
theorem evalRecvWireWithCoinsW_ok_branch_g1 (interpretation : ExternInterpretation)
    (body : HwBytes) (r : StateAndMessage) (g_rw : RecvWireGhost) (m : SignalMessage)
    (newPqrState : HwBytes) (pqrKey : HKDF.Salt)
    (hwire : g_rw.wireBytes = wireWhisperTag :: body)
    (htry : SignalMessage.tryFrom protoSignalCodec body = .ok m)
    (hrecv_spqr : (spqrModelOf interpretation).recv
      g_rw.sess.state.pqRatchetState m.pqRatchet = .ok (newPqrState, pqrKey))
    (heval : pureEvalRecvWireWithCoinsW (cryptoOf' interpretation) (Proofs.libsignal.SR.interpW interpretation)
      (spqrModelOf interpretation) g_rw 0#256 = some (r.state, r.message)) :
    ∃ (role : Role) (remIk : IdentityKey) (r2 : RatchetState) (mkGen : MessageKeyGenerator)
      (st' : SessionState (List (BitVec 8))),
      Role.ofWho g_rw.who = some role ∧ g_rw.sess.state.version.toNat = m.messageVersion.toNat ∧
      g_rw.sess.state.remoteIdentity = some remIk ∧
      (Proofs.libsignal.SR.interpW interpretation).dec
        (mkGen.generateKeys (cryptoOf' interpretation).F pqrKey).cipherKey
        (mkGen.generateKeys (cryptoOf' interpretation).F pqrKey).iv m.ciphertext = some r.message ∧
      st' = { g_rw.sess.state with
        rootKey := r2.rootKey, previousCounter := r2.previousCounter, senderChain := r2.senderChain,
        receiverChains := r2.receiverChains, pqRatchetState := newPqrState, pendingPreKey := false } ∧
      r.state = CryptoVerification.E2E.Record.encodeRecord
        ⟨some { g_rw.sess with state := st', pendingPreKey := none, pendingKyberPreKey := none }⟩ ∧
      DecryptOkBranch (cryptoOf' interpretation) (ratchetStateOf g_rw.sess.state) remIk
        g_rw.sess.state.localIdentity (pureSerializeRole role.peer role) m .whisper 0#256 pqrKey r2 mkGen := by
  unfold pureEvalRecvWireWithCoinsW at heval
  rw [hwire] at heval; simp only [wireWhisperTag] at heval; rw [htry] at heval; dsimp only at heval
  rcases hrole : Role.ofWho g_rw.who with _ | role
  · simp [evalOpen, hrole] at heval
  rw [show evalOpen g_rw.who g_rw.sess = some (role, g_rw.sess) by simp [evalOpen, hrole]] at heval; dsimp only at heval
  rcases hres : messageDecryptSignalW (cryptoOf' interpretation) (Proofs.libsignal.SR.interpW interpretation)
      (pureSpqr (spqrModelOf interpretation)) pureSerializeRole (inMemAnswers g_rw.sess) m role.peer role 0#256
      with ⟨_ | ptB, calls⟩
  · rw [hres] at heval; simp at heval
  rw [hres] at heval; simp only [Option.some.injEq, Prod.mk.injEq] at heval; obtain ⟨hst_enc, rfl⟩ := heval
  obtain ⟨st', hdec, _, hstore⟩ := PureRecvEval.storedSession_of_decryptOk (cryptoOf' interpretation)
    (Proofs.libsignal.SR.interpW interpretation) (pureSpqr (spqrModelOf interpretation))
    pureSerializeRole m role.peer role 0#256 g_rw.sess r.message (by rw [hres])
  rw [show (messageDecryptSignalW _ _ _ _ _ _ _ _ _).2 = calls by rw [hres]] at hstore
  obtain ⟨remIk, r2, mkGen, _, _, hVer, hRem, hSpqr', hDec, hSt', hBr⟩ :=
    Proofs.libsignal.RngG.R3.decryptW_ok_branch hdec
  change (spqrModelOf interpretation).recv g_rw.sess.state.pqRatchetState m.pqRatchet = _ at hSpqr'
  rw [hrecv_spqr] at hSpqr'; cases hSpqr'
  exact ⟨role, remIk, r2, mkGen, st', rfl, hVer, hRem, hDec, hSt', by rw [← hst_enc, hstore], hBr⟩

/-- Inverts `pureEvalRecvWireWithCoinsW` at coins `0#256` when the sender ratchet key matches a
receiver chain at counter `m.counter < ck.index`. -/
theorem evalRecvWireWithCoinsW_skipped_inv_g1
    (interpretation : ExternInterpretation) (body : HwBytes) (r : StateAndMessage) (g_rw : RecvWireGhost)
    (m : SignalMessage) (ci : Nat) (rc : ReceiverChain) (ck : ChainKey)
    (newPqrState : HwBytes) (pqrKey : HKDF.Salt)
    (hwire : g_rw.wireBytes = wireWhisperTag :: body)
    (htry : SignalMessage.tryFrom protoSignalCodec body = .ok m)
    (hrc : g_rw.sess.state.receiverChains[ci]? = some rc)
    (hrc_key : rc.senderRatchetKey = m.senderRatchetKey) (hck : rc.chainKey = some ck)
    (hskip_idx : m.counter < ck.index)
    (hnodup : (g_rw.sess.state.receiverChains.map ReceiverChain.senderRatchetKey).Nodup)
    (hrecv_spqr : (spqrModelOf interpretation).recv
      g_rw.sess.state.pqRatchetState m.pqRatchet = .ok (newPqrState, pqrKey))
    (heval : pureEvalRecvWireWithCoinsW (cryptoOf' interpretation) (Proofs.libsignal.SR.interpW interpretation)
      (spqrModelOf interpretation) g_rw 0#256 = some (r.state, r.message)) :
    ∃ (role : Role) (remIk : IdentityKey) (r2 : RatchetState) (mkGen : MessageKeyGenerator)
      (st' : SessionState (List (BitVec 8))),
      Role.ofWho g_rw.who = some role ∧ g_rw.sess.state.version.toNat = m.messageVersion.toNat ∧
      g_rw.sess.state.remoteIdentity = some remIk ∧
      Mut.exec (RatchetState.takeSkippedKey m.senderRatchetKey m.counter)
        (Proofs.libsignal.RngG.R3.ratchetStateOf g_rw.sess.state) = (.ok (some mkGen), r2) ∧
      m.verifyMacWithAddresses (cryptoOf' interpretation).F
        (pureSerializeRole role.peer role) remIk g_rw.sess.state.localIdentity
        (mkGen.generateKeys (cryptoOf' interpretation).F pqrKey).macKey = true ∧
      (Proofs.libsignal.SR.interpW interpretation).dec
        (mkGen.generateKeys (cryptoOf' interpretation).F pqrKey).cipherKey
        (mkGen.generateKeys (cryptoOf' interpretation).F pqrKey).iv m.ciphertext = some r.message ∧
      st' = { g_rw.sess.state with
        rootKey := r2.rootKey, previousCounter := r2.previousCounter, senderChain := r2.senderChain,
        receiverChains := r2.receiverChains, pqRatchetState := newPqrState, pendingPreKey := false } ∧
      r.state = CryptoVerification.E2E.Record.encodeRecord
        ⟨some { g_rw.sess with state := st', pendingPreKey := none, pendingKyberPreKey := none }⟩ := by
  obtain ⟨role, remIk, r2, mkGen, st', hRole, hVer, hRem, hDec, hSt', hRec, hBr⟩ :=
    evalRecvWireWithCoinsW_ok_branch_g1 interpretation body r g_rw m newPqrState pqrKey
      hwire htry hrecv_spqr heval
  cases hBr with
  | skipped _ _ _ hTake hMac => exact ⟨role, remIk, r2, mkGen, st', hRole, hVer, hRem, hTake, hMac, hDec, hSt', hRec⟩
  | existing ck' _ _ _ hFind hNotLt _ _ _ _ _ _ =>
    obtain ⟨ci', rc', _, hrc', hsrk', hck'⟩ := findReceiverChainKey_ok_some _ _ _ hFind
    change g_rw.sess.state.receiverChains[ci']? = some rc' at hrc'
    have ⟨h1, h2⟩ := List.getElem?_eq_some_iff.mp hrc
    have ⟨h1', h2'⟩ := List.getElem?_eq_some_iff.mp hrc'
    have h1m : ci < (g_rw.sess.state.receiverChains.map ReceiverChain.senderRatchetKey).length := by
      simpa using h1
    have h1m' : ci' < (g_rw.sess.state.receiverChains.map ReceiverChain.senderRatchetKey).length := by
      simpa using h1'
    have hci_eq : ci = ci' := (List.Nodup.getElem_inj_iff hnodup).mp
      (show (g_rw.sess.state.receiverChains.map ReceiverChain.senderRatchetKey)[ci]'h1m =
        (g_rw.sess.state.receiverChains.map ReceiverChain.senderRatchetKey)[ci']'h1m' by
        rw [List.getElem_map, List.getElem_map, h2, h2', hrc_key, hsrk'])
    subst hci_eq; rw [hrc] at hrc'; cases hrc'; rw [hck] at hck'; cases hck'
    exact absurd hskip_idx hNotLt
  | ratchet _ _ _ _ _ hFind _ _ _ _ _ _ _ _ =>
    have hci := findReceiverChainKey_ok_none _ _ hFind
    unfold RatchetState.findReceiverChainIndex at hci
    have hF := (List.findIdx?_eq_none_iff.mp hci) rc (List.mem_of_getElem? hrc); simp [hrc_key] at hF

/-! ## Forged Decrypt Representations -/

theorem forged_decrypt_rep_of_seedKnown_with_sendMsg_tr
    (interpretation : ExternInterpretation) (hEq : ExternCryptoLawsHold interpretation)
    (r₀ : ProtocolSetup) (S : SpqrSem) (g : Ghost) (ms : List Move) (acc : List MachineEvent)
    (b ptext : HwBytes) (parsed : SignalMessage) {who : List Participant}
    (hmp : MatchedPrefix interpretation r₀ S who g ms acc) (hfit : SrHonestVer.SendsFit acc)
    (hHon : PqFromHonest (sentBodies acc) b)
    (hTryFrom : SignalMessage.tryFrom protoSignalCodec b = .ok parsed)
    (t₀ : DY.Bytes) (msg₀ : TRSignalMsg)
    (ht₀ : t₀ ∈ recvRepresentations interpretation r₀ S g ms b)
    (hparse₀ : parseTrSignalMsg t₀ = some msg₀)
    (st₀ : TRState) (mkSeed k_own : DY.Bytes)
    (hMacBytes : b.drop (b.length - 8) =
      gamma interpretation S g (computeMac (trMsgKeys k_own mkSeed).macKey st₀.peerIk st₀.myIk msg₀.wire))
    (hPeerK : st₀.peerIk.AttackerKnows (runTraceMoves r₀ ms))
    (hMyK : st₀.myIk.AttackerKnows (runTraceMoves r₀ ms))
    (hDecOk : interpretation aesCbcDecryptSymbol
      [parsed.ciphertext, gamma interpretation S g (trMsgKeys k_own mkSeed).cipherKey,
       (gamma interpretation S g (trMsgKeys k_own mkSeed).iv).take 16] = some ptext)
    (hSeedK : mkSeed.AttackerKnows (runTraceMoves r₀ ms)) :
    ∃ (t' : DY.Bytes) (msg' : TRSignalMsg) (ptTerm pqSalt : DY.Bytes),
      t' ∈ recvRepresentations interpretation r₀ S g ms b ∧ t'.AttackerKnows (runTraceMoves r₀ ms) ∧
      pqSalt.AttackerKnows (runTraceMoves r₀ ms) ∧
      gamma interpretation S g pqSalt = gamma interpretation S g k_own ∧
      gamma interpretation S g t' = b ∧ parseTrSignalMsg t' = some msg' ∧
      msg'.version = msg₀.version ∧ msg'.ratchetKey = msg₀.ratchetKey ∧ msg'.counter = msg₀.counter ∧
      gamma interpretation S g msg'.pqRatchet = gamma interpretation S g msg₀.pqRatchet ∧
      DY.Spqr.spqrEmptyMsg msg'.pqRatchet = false ∧
      msg'.mac = computeMac (trMsgKeys pqSalt mkSeed).macKey st₀.peerIk st₀.myIk msg'.wire ∧
      DY.SymEnc.symDec (trMsgKeys pqSalt mkSeed).cipherKey (trMsgKeys pqSalt mkSeed).iv msg'.ciphertext = some ptTerm ∧
      gamma interpretation S g ptTerm = ptext := by
  let tr := runTraceMoves r₀ ms
  let pqSalt := litOf (gamma interpretation S g k_own)
  have hpqSalt_kn : pqSalt.AttackerKnows tr := knows_litOf _ _
  have hpqSalt_gam : gamma interpretation S g pqSalt = gamma interpretation S g k_own :=
    gamma_litOf interpretation S g _
  have hprk := KdfExtract.attacker_knows_kdfExtract _ _ tr hpqSalt_kn hSeedK
  have hinfo : (DY.Libsignal.TripleRatchet.lit "WhisperMessageKeys").AttackerKnows tr :=
    Literal.attacker_knows_literalToBytes _ _
  have hck_kn : (trMsgKeys pqSalt mkSeed).cipherKey.AttackerKnows tr :=
    KdfExtract.attacker_knows_kdfExtract _ _ tr hprk
      (Concat.attacker_knows_concat _ _ tr hinfo (Literal.attacker_knows_literalToBytes _ _))
  have hstep : ∀ {prev : DY.Bytes} {tag : ByteArray}, prev.AttackerKnows tr →
      (DY.KdfExtract.kdfExtract (DY.KdfExtract.kdfExtract pqSalt mkSeed)
        (DY.Concat.concat prev (DY.Concat.concat (DY.Libsignal.TripleRatchet.lit "WhisperMessageKeys")
          (DY.Literal.literalToBytes tag)))).AttackerKnows tr := fun hp =>
    KdfExtract.attacker_knows_kdfExtract _ _ tr hprk
      (Concat.attacker_knows_concat _ _ tr hp
        (Concat.attacker_knows_concat _ _ tr hinfo (Literal.attacker_knows_literalToBytes _ _)))
  have hmk_kn : (trMsgKeys pqSalt mkSeed).macKey.AttackerKnows tr := hstep hck_kn
  have hiv_kn : (trMsgKeys pqSalt mkSeed).iv.AttackerKnows tr := hstep hmk_kn
  obtain ⟨hck_gam, hmk_gam, hiv_gam⟩ :=
    Symbolic.Swarm.CREF.TR.G1.gamma_trMsgKeys_eq_of_gamma_eq interpretation S g hpqSalt_gam
      (rfl : gamma interpretation S g mkSeed = _)
  have hwire₀_kn : msg₀.wire.AttackerKnows tr := by
    have hsp := Concat.attacker_knows_split t₀ (t₀.length - Trunc.trunc8Length) tr ht₀.1
    unfold parseTrSignalMsg at hparse₀
    rcases hsplit : Concat.split t₀ (t₀.length - Trunc.trunc8Length) with _ | p
    · rw [hsplit] at hparse₀; cases hparse₀
    rw [hsplit] at hsp hparse₀; dsimp only [Bind.bind, Option.bind] at hparse₀
    rcases hwf : DY.TrWire.trWireMsgFields? p.1 with _ | x
    · rw [hwf] at hparse₀; cases hparse₀
    rw [hwf] at hparse₀; cases hparse₀; exact hsp.1
  obtain ⟨v₀, pc₀, ev₀, hwire₀_eq, _⟩ :=
    Symbolic.Swarm.CREF.TR.G1.parseTrSignalMsg_eq_some_inv hparse₀
  have hargs₀ := DY.TrWire.attacker_knows_trWireMsg_args v₀ msg₀.ratchetKey msg₀.counter pc₀
    msg₀.ciphertext msg₀.pqRatchet ev₀ tr (hwire₀_eq ▸ hwire₀_kn)
  obtain ⟨hwire₀_take, _, _, htry₀⟩ := ht₀.2.2.2 msg₀ hparse₀
  obtain ⟨_, hrk₀_gam, hpq₀_gam, hctr₀_nat, hver₀_nat⟩ := htry₀ parsed hTryFrom
  have hct_gam : gamma interpretation S g
      (DY.SymEnc.symEnc (trMsgKeys pqSalt mkSeed).cipherKey (trMsgKeys pqSalt mkSeed).iv
        (litOf ptext)) = parsed.ciphertext := by
    have hck_len : (gamma interpretation S g (trMsgKeys k_own mkSeed).cipherKey).length = 32 :=
      length_gamma_hmac_tr interpretation S g _ _
    have hiv_len32 : (gamma interpretation S g (trMsgKeys k_own mkSeed).iv).length = 32 :=
      length_gamma_hmac_tr interpretation S g _ _
    have hiv_len : ((gamma interpretation S g (trMsgKeys k_own mkSeed).iv).take 16).length = 16 := by
      rw [List.length_take, hiv_len32]; omega
    rw [Symbolic.Swarm.CREF.TR.G1.gamma_symEnc_tr, gamma_litOf, hck_gam, hiv_gam,
      hEq.aes_cbc_encrypt_of_decrypt _ _ _ _ hck_len hiv_len hDecOk, Option.getD_some]
  have hmac_gam : ∀ wire' : DY.Bytes, gamma interpretation S g wire' = b.take (b.length - 8) →
      gamma interpretation S g
        (computeMac (trMsgKeys pqSalt mkSeed).macKey st₀.peerIk st₀.myIk wire') =
        b.drop (b.length - 8) := fun wire' hwire'_take => by
    rw [hMacBytes, gamma_computeMac_congr_wire interpretation S g _ _ _ wire' msg₀.wire
      (hwire'_take.trans hwire₀_take.symm)]
    unfold DY.Libsignal.TripleRatchet.computeMac DY.Libsignal.TripleRatchet.hmac
    rw [gamma_trunc8_tr, gamma_trunc8_tr, Symbolic.Swarm.CREF.TR.G1.gamma_kdfExtract_tr,
      Symbolic.Swarm.CREF.TR.G1.gamma_kdfExtract_tr, hmk_gam]
  obtain ⟨st_s, coins_s, hpq_knows, hpq_gamma⟩ :=
    exists_honest_sendMsg_of_pqFromHonest interpretation r₀ S g ms acc b parsed hmp hfit hHon hTryFrom
  obtain ⟨t', msg', ptTerm, ht'_rep, ht'_kn, ht'_gam, hparse', hver', hrk', hctr',
    hpq', hnot_empty, hmac', hdec', hpt_gam⟩ :=
    exists_forged_decrypt_rep_with_sendMsg interpretation r₀ S g ms b ptext parsed hTryFrom
      msg₀.ratchetKey pqSalt mkSeed st₀.peerIk st₀.myIk st_s coins_s
      hargs₀.1 hrk₀_gam hck_kn hiv_kn hmk_kn hPeerK hMyK hpq_knows hpq_gamma hct_gam hmac_gam
  exact ⟨t', msg', ptTerm, pqSalt, ht'_rep, ht'_kn, hpqSalt_kn, hpqSalt_gam, ht'_gam, hparse',
    UInt8.ext (hver'.trans hver₀_nat.symm), hrk', UInt32.ext (hctr'.trans hctr₀_nat.symm),
    by rw [hpq', hpq_gamma, hpq₀_gam], hnot_empty, hmac', hdec', hpt_gam⟩

end Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepPure
