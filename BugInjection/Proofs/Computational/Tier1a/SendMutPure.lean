/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.LibsignalSpqrV1.Model
public import LibsignalBinary.Proofs.Cli.SpqrSendExtSpqrSpecs
public import BugInjection.Proofs.Computational.Tier1a.OtrEncryptMutant
public import BugInjection.Proofs.Computational.Tier1a.Bug18ChainKey
public import BugInjection.Proofs.Computational.Tier1a.SignalMsgNewWiring
public import BugInjection.Proofs.Computational.Tier1a.SingleCallExec
public import BugInjection.Proofs.Computational.Tier1a.Witnesses
import BugInjection.Proofs.Computational.Tier1a.FastPEParams

/-!
# Certified `send` Divergence & Domain Lemmas (`SendMutPure`)

Image-free (`0` `Symbolic.*`) `OtrMutOps` definitions and certified
`decide +kernel` wire-divergence lemmas against `cleanAliceSend0Pair.2` for
`WrongReceiverUks`, `WrongSenderUks`, and `Bug18`.
-/

@[expose] public section

set_option autoImplicit false

namespace BugInjection.Proofs.Computational.Tier1a.SendMutPure

open CryptoGames.LibsignalSession (OutgoingTripleRatchet ShaCompress SignalMessage)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalSpqrV1 (spqrV1)
open CryptoVerification.E2E (firstMessageBody wirePrekey)
open CryptoVerification.SignalSession (realCrypto realPqxdhPrims)
open LibsignalBinary.Proofs.Cli.SpqrSendExtSpqrSpecs (coinsTapePad)
open BugInjection.Proofs.Computational.Tier1a.OtrEncryptMutant (OtrMutOps otrEncryptPureOf)
open BugInjection.Proofs.Computational.Tier1a.Bug18ChainKey (bug18MessageKeys bug18NextChainKey)
open BugInjection.Proofs.Computational.Tier1a.SignalMsgNewWiring (
  aliceOtr0Fast aliceOtr0Fast_eq aliceSendAddrs0_eq_partyAddrsAB
)
open BugInjection.Proofs.Computational.Tier1a.SingleCallExec (aliceOtr0 aliceSendAddrs0)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealMlkem (mlkem768Hybrid mlkem768Hybrid_eq)
open BugInjection.Proofs.Computational.Tier1a.Witnesses (
  aliceInit0Pair cleanAliceSend0Pair helloBobBytes sendCoins0
)

def wrongReceiverOtrOps (F : ShaCompress) : OtrMutOps F where
  smNew := fun ver macKey _addrs srk ctr pctr ct lik rik pq =>
    (SignalMessage.new F protoSignalCodec ver macKey none srk ctr pctr ct lik rik pq, none)
  smDom := fun _ _ _ _ _ _ ct _ _ pq => ct.length ≠ 0 ∧ pq.length ≠ 0

def wrongSenderOtrOps (F : ShaCompress) : OtrMutOps F where
  smNew := fun ver macKey addrs srk ctr pctr ct lik rik pq =>
    let r := addrs.map (·.drop 18)
    (SignalMessage.new F protoSignalCodec ver macKey r srk ctr pctr ct lik rik pq, r)
  smDom := fun _ _ addrs _ _ _ ct _ _ pq =>
    ct.length ≠ 0 ∧ pq.length ≠ 0 ∧ addrs.isSome = true

def bug18OtrOps (F : ShaCompress) : OtrMutOps F where
  ckMessageKeys := bug18MessageKeys F
  ckNextChainKey := bug18NextChainKey F

noncomputable def aliceSt0SendWireFastOf
    (mkOps : ∀ F : ShaCompress, OtrMutOps F) : Option (List (BitVec 8)) :=
  match aliceOtr0Fast with
  | none => none
  | some otr =>
    match otrEncryptPureOf (mkOps FastPEParams.sha256CompressFast)
        mlkem768Hybrid otr helloBobBytes FastPEParams.partyAddrsAB
        (coinsTapePad sendCoins0.toList) with
    | .error _ => none
    | .ok ((sm, _), _) =>
      some (wirePrekey :: firstMessageBody aliceInit0Pair.1 aliceInit0Pair.2.session sm)

private theorem aliceSt0_send_ops_ne_clean (mkOps : ∀ F : ShaCompress, OtrMutOps F)
    {smMut : SignalMessage} {outAddrs : Option (List (BitVec 8))}
    {otrMut : OutgoingTripleRatchet (List (BitVec 8))}
    (heval : otrEncryptPureOf (mkOps realCrypto.F) realPqxdhPrims.K aliceOtr0 helloBobBytes
      aliceSendAddrs0 (coinsTapePad sendCoins0.toList) = .ok ((smMut, outAddrs), otrMut))
    (hne : (aliceSt0SendWireFastOf mkOps == some cleanAliceSend0Pair.2) = false) :
    wirePrekey :: firstMessageBody aliceInit0Pair.1 aliceInit0Pair.2.session
      smMut ≠ cleanAliceSend0Pair.2 := by
  have hf : aliceSt0SendWireFastOf mkOps =
      some (wirePrekey :: firstMessageBody aliceInit0Pair.1 aliceInit0Pair.2.session smMut) := by
    unfold aliceSt0SendWireFastOf
    rw [aliceOtr0Fast_eq, ← aliceSendAddrs0_eq_partyAddrsAB,
      FastPEParams.sha256CompressFast_eq, mlkem768Hybrid_eq]
    dsimp only
    change (match otrEncryptPureOf (mkOps realCrypto.F) realPqxdhPrims.K
        aliceOtr0 helloBobBytes aliceSendAddrs0 (coinsTapePad sendCoins0.toList) with
      | .error _ => none
      | .ok ((sm, _), _) =>
        some (wirePrekey :: firstMessageBody aliceInit0Pair.1 aliceInit0Pair.2.session sm)) = _
    rw [heval]
  intro hEq; rw [hf, hEq, beq_self_eq_true] at hne; exact Bool.noConfusion hne

private theorem wrongReceiver_fast_ne :
    (aliceSt0SendWireFastOf wrongReceiverOtrOps == some cleanAliceSend0Pair.2) = false := by
  decide +kernel

private theorem wrongSender_fast_ne :
    (aliceSt0SendWireFastOf wrongSenderOtrOps == some cleanAliceSend0Pair.2) = false := by
  decide +kernel

private theorem bug18_fast_ne :
    (aliceSt0SendWireFastOf bug18OtrOps == some cleanAliceSend0Pair.2) = false := by
  decide +kernel

theorem wrongReceiver_aliceSt0_send_ne_clean
    {smMut : SignalMessage} {outAddrs : Option (List (BitVec 8))}
    {otrMut : OutgoingTripleRatchet (List (BitVec 8))}
    (heval : otrEncryptPureOf (wrongReceiverOtrOps realCrypto.F) realPqxdhPrims.K aliceOtr0
      helloBobBytes aliceSendAddrs0 (coinsTapePad sendCoins0.toList) =
      .ok ((smMut, outAddrs), otrMut)) :
    wirePrekey :: firstMessageBody aliceInit0Pair.1 aliceInit0Pair.2.session
      smMut ≠ cleanAliceSend0Pair.2 :=
  aliceSt0_send_ops_ne_clean wrongReceiverOtrOps heval wrongReceiver_fast_ne

theorem wrongSender_aliceSt0_send_ne_clean
    {smMut : SignalMessage} {outAddrs : Option (List (BitVec 8))}
    {otrMut : OutgoingTripleRatchet (List (BitVec 8))}
    (heval : otrEncryptPureOf (wrongSenderOtrOps realCrypto.F) realPqxdhPrims.K aliceOtr0
      helloBobBytes aliceSendAddrs0 (coinsTapePad sendCoins0.toList) =
      .ok ((smMut, outAddrs), otrMut)) :
    wirePrekey :: firstMessageBody aliceInit0Pair.1 aliceInit0Pair.2.session
      smMut ≠ cleanAliceSend0Pair.2 :=
  aliceSt0_send_ops_ne_clean wrongSenderOtrOps heval wrongSender_fast_ne

theorem bug18_aliceSt0_send_ne_clean
    {smMut : SignalMessage} {outAddrs : Option (List (BitVec 8))}
    {otrMut : OutgoingTripleRatchet (List (BitVec 8))}
    (heval : otrEncryptPureOf (bug18OtrOps realCrypto.F) realPqxdhPrims.K aliceOtr0
      helloBobBytes aliceSendAddrs0 (coinsTapePad sendCoins0.toList) =
      .ok ((smMut, outAddrs), otrMut)) :
    wirePrekey :: firstMessageBody aliceInit0Pair.1 aliceInit0Pair.2.session
      smMut ≠ cleanAliceSend0Pair.2 :=
  aliceSt0_send_ops_ne_clean bug18OtrOps heval bug18_fast_ne

noncomputable def aliceOtr0SpqrMsgNonEmptyFast : Bool :=
  match aliceOtr0Fast with
  | none => false
  | some otr =>
    match (spqrV1 FastPEParams.sha256CompressFast mlkem768Hybrid).send
        otr.pqrState (coinsTapePad sendCoins0.toList) with
    | none => false
    | some (_, _, msg) => !msg.isEmpty

private theorem aliceOtr0SpqrMsgNonEmptyFast_true :
    aliceOtr0SpqrMsgNonEmptyFast = true := by decide +kernel

theorem aliceOtr0_spqr_msg_ne_nil {sState : List (BitVec 8)}
    {pqrKey : CryptoGames.HKDF.Salt} {msg : List (BitVec 8)}
    (hs : (spqrV1 realCrypto.F realPqxdhPrims.K).send aliceOtr0.pqrState
      (coinsTapePad sendCoins0.toList) = some (sState, pqrKey, msg)) :
    msg.length ≠ 0 := by
  have h := aliceOtr0SpqrMsgNonEmptyFast_true
  unfold aliceOtr0SpqrMsgNonEmptyFast at h
  rw [aliceOtr0Fast_eq, FastPEParams.sha256CompressFast_eq, mlkem768Hybrid_eq] at h
  dsimp only at h
  change (match (spqrV1 realCrypto.F realPqxdhPrims.K).send aliceOtr0.pqrState
      (coinsTapePad sendCoins0.toList) with
    | none => false
    | some (_, _, msg) => !msg.isEmpty) = true at h
  rw [hs] at h; intro h0; cases msg <;> simp_all

theorem aliceSendAddrs0_isSome : aliceSendAddrs0.isSome = true := by
  rw [aliceSendAddrs0_eq_partyAddrsAB]; decide

end BugInjection.Proofs.Computational.Tier1a.SendMutPure
