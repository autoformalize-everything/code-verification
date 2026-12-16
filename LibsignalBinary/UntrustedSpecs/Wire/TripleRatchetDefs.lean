/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.CryptoGames.Ratchet.LibsignalSession
public import LibsignalBinary.Specifications.LibsignalTripleRatchet
public import LibsignalBinary.Specifications.LibsignalTripleRatchetRepr
public import LibsignalBinary.UntrustedSpecs.Wire.ProstVarintDefs

set_option autoImplicit false

/-!
# Untrusted Spec Definitions for Triple Ratchet, Prost Varints, and Ghost Layouts

**Checked by Lean.** Pure reference definitions shared by `Symbolic/` and `Computational/`
without proof-internal imports:
* `prost` 0.14.4 `decode_varint_slow` (`CryptoVerification.LibsignalTripleRatchet.varintSlowAux`,
  `varintSlow`);
* 32-byte skipped-key seed invariant (`CryptoVerification.LibsignalTripleRatchet.SeedsLen32`);
* Ghost heap-layout records, niche tags, and session byte helpers
  (`CryptoVerification.LibsignalSessionRepr.*` and `CryptoVerification.LibsignalTripleRatchetRepr.*`).
-/

public section

namespace CryptoVerification.LibsignalTripleRatchet

open CryptoGames.LibsignalSession

/-! ## Skipped-Key Seed Invariant -/

/-- Stored skipped-key seeds are 32 bytes (see `DEV-LS9` in `Seeds/Model.lean`). -/
@[expose] def SeedsLen32 {PQ : Type} (st : SessionState PQ) : Prop :=
  ∀ c ∈ st.receiverChains, ∀ k ∈ c.messageKeys, k.seed.length = 32

/-- Ratchet-level 32-byte skipped-key seed invariant. -/
@[expose] def Seeds.RatchetSeedsLen32 (r : RatchetState) : Prop :=
  ∀ c ∈ r.receiverChains, ∀ k ∈ c.messageKeys, k.seed.length = 32

end CryptoVerification.LibsignalTripleRatchet

namespace CryptoVerification.LibsignalSessionRepr

open CryptoGames CryptoGames.HMAC CryptoGames.HKDF CryptoGames.LibsignalSession

/-- Little-endian bytes of the low `n` bytes of a natural number. -/
@[expose] def leBytes (n v : Nat) : List (BitVec 8) :=
  (List.range n).map fun i => BitVec.ofNat 8 (v / 256 ^ i)

/-- The 36 bytes of a `ChainKey { key: [u8; 32], index: u32 }` (`ratchet/keys.rs:142–145`). -/
@[expose] def chainKeyBytes (ck : ChainKey) : List (BitVec 8) :=
  keyToBytes32 ck.key ++ leBytes 4 ck.index.toNat

/-- The 100 bytes of a `SenderChain { ratchet_key: KeyPair, chain_key: ChainKey }`. -/
@[expose] def senderChainBytes (sc : SenderChain) : List (BitVec 8) :=
  sc.ratchetKey.publicKey.bytes.toList ++ sc.ratchetKey.privateKey.bytes.toList ++
    chainKeyBytes sc.chainKey

/-- The 104 bytes of `Option<SenderChain>` at `RatchetState + 24`: `u32` tag, then the payload. -/
@[expose] def optSenderChainBytes (o : Option SenderChain) (pad : List (BitVec 8)) : List (BitVec 8) :=
  match o with
  | none => leBytes 4 0 ++ pad
  | some sc => leBytes 4 1 ++ senderChainBytes sc

/-- `CiphertextMessageType`'s `repr(u8)` discriminant (`rust/protocol/src/protocol.rs:32–40`). -/
@[expose] def msgTypeByte : MessageType → BitVec 8
  | .whisper => 2
  | .preKey => 3

/-- The `Option<chain::ChainKey>` niche: `None` is the capacity word `usize::MAX` (all ones). -/
@[expose] def optChainKeyNone : BitVec 64 := 0xFFFFFFFFFFFFFFFF#64

/-- `SignalProtocolError::DuplicatedMessage`'s variant word. -/
@[expose] def errDuplicatedMessage : BitVec 64 := 0x8000000000000017#64

/-- `SignalProtocolError::InvalidMessage`'s variant word. -/
@[expose] def errInvalidMessage : BitVec 64 := 0x8000000000000018#64

/-- ASCII bytes of an ASCII string literal (`s.toList`, kernel-reducible without `import all`). -/
@[expose] def asciiBytes (s : String) : List (BitVec 8) :=
  s.toList.map fun c => BitVec.ofNat 8 c.toNat

/-- `"message from too far into the future"` (`double_ratchet.rs:232–235`), 36 bytes. -/
@[expose] def tooFarInFutureStr : List (BitVec 8) :=
  asciiBytes "message from too far into the future"

/-- The exact `(cap, ptr)` of a `Vec` whose contents the model determines. -/
structure VecPin where
  cap : BitVec 64
  ptr : BitVec 64

/-- The exact `Vec<u8>` `{cap, ptr, bytes}` of a preserved field. -/
structure VecGhost where
  cap : BitVec 64
  ptr : BitVec 64
  bytes : List (BitVec 8)

/-- The pins of one stored `chain::MessageKey`: its four `Vec<u8>` headers. -/
structure MessageKeyGhost where
  cipher : VecPin
  mac : VecPin
  iv : VecPin
  seed : VecPin

/-- The ghost of one receiver chain: every `Vec` it owns, exactly. -/
structure ChainGhost where
  srk : VecGhost
  priv : VecGhost
  mkCap : BitVec 64
  mkPtr : BitVec 64
  keys : List MessageKeyGhost
  ck : VecPin

/-- The ghost layout of a `RatchetState`. -/
structure RatchetGhost where
  chainsCap : BitVec 64
  chainsPtr : BitVec 64
  chains : List ChainGhost
  senderPad : List (BitVec 8)

/-- `G'` is `G` except possibly at chain `i`. -/
@[expose] def RatchetGhost.AgreeExcept (G G' : RatchetGhost) (i : Option Nat) : Prop :=
  G'.chainsCap = G.chainsCap ∧ G'.chainsPtr = G.chainsPtr ∧ G'.senderPad = G.senderPad ∧
    G'.chains.length = G.chains.length ∧
    ∀ j (h : j < G.chains.length) (h' : j < G'.chains.length),
      if i = some j then G'.chains[j].srk = G.chains[j].srk ∧ G'.chains[j].priv = G.chains[j].priv
      else G'.chains[j] = G.chains[j]

end CryptoVerification.LibsignalSessionRepr

namespace CryptoVerification.LibsignalTripleRatchetRepr

open CryptoGames CryptoGames.HMAC CryptoGames.HKDF CryptoGames.LibsignalSession
open CryptoVerification.LibsignalSessionRepr

/-- `None` of an `Option<Vec-like>`: the capacity word `usize::MAX`. -/
@[expose] def noneCap : BitVec 64 := 0xFFFFFFFFFFFFFFFF#64

/-- The `Err` tag word of `Result<T, SPE>` for the 120 / 200-byte payloads (`-1`). -/
@[expose] def errTag : BitVec 64 := 0xFFFFFFFFFFFFFFFF#64

/-- The `Ok` tag word of `Result<Vec<u8>, SPE>` (`-2`). -/
@[expose] def okTagVec : BitVec 64 := 0xFFFFFFFFFFFFFFFE#64

/-- SPE word 0 of the variant with index `i` (declaration order in `rust/protocol/src/error.rs`). -/
@[expose] def speWord (i : Nat) : BitVec 64 := 0x8000000000000000#64 + BitVec.ofNat 64 i

/-- The `&'static str` of each `InvalidSessionStructure` reason the session model keeps. -/
@[expose] def invalidSessionStructureStr : InvalidSessionReason → List (BitVec 8)
  | .missingSenderChain => asciiBytes "missing sender chain"
  | .missingReceiverChainKey => asciiBytes "missing receiver chain key"
  | .missingRemoteIdentity => asciiBytes "missing remote identity key"
  | .versionTooLarge => asciiBytes "version does not fit in u8"

/-- `"MAC verification failed"` (`triple_ratchet.rs:264–269`). -/
@[expose] def macFailedStr : List (BitVec 8) := asciiBytes "MAC verification failed"

/-- The ghost of a `SignalMessage` in memory: the `Vec` / `Box` pointers the model does not
determine. -/
structure SignalMessageGhost where
  pqCap : BitVec 64
  pqPtr : BitVec 64
  ctPtr : BitVec 64
  serPtr : BitVec 64
  addrPtr : BitVec 64

/-- The ghost of a `ProtocolAddress { name: String, device_id: DeviceId }`: the name's `Vec`,
exactly, and the device byte. -/
structure AddrGhost where
  name : VecGhost
  device : BitVec 8

/-- `serialize_addresses(sender, recipient)` (`protocol.rs:237–252`):
the 36 bytes of the sender then the recipient, or `none` if either name does not parse. -/
@[expose] def serializeAddresses (parse : ServiceIdParser) (sender recipient : AddrGhost) :
    Option (List (BitVec 8)) := do
  let s ← parse sender.name.bytes
  let r ← parse recipient.name.bytes
  return addrBytes s sender.device ++ addrBytes r recipient.device

/-- The decrypt coins: the first 32 tape bytes, zero-padded, as the `BitVec 256` of their LE bytes. -/
@[expose] def coinsOf (rest : List (BitVec 8)) : BitVec 256 :=
  bytesToKey32 ((rest ++ List.replicate 32 0#8).take 32)

/-- Whether `try_decrypt_with_state` reaches `KeyPair::generate`: the TR builds, no receiver chain
for `their`, a sender chain exists, and the receiving half-step `create_chain` succeeds. -/
@[expose] def drawsCoins {PQ : Type} (C : Crypto) (st : SessionState PQ) (their : PublicKey) : Bool :=
  st.remoteIdentity.isSome &&
    match RatchetState.findReceiverChainKey
        ⟨st.rootKey, st.senderChain, st.receiverChains, st.previousCounter, maxForwardJumps⟩
        their with
    | .ok none =>
      match st.senderChain with
      | some sc =>
        match rootCreateChain C st.rootKey their sc.ratchetKey.privateKey with
        | .ok _ => true
        | .error _ => false
      | none => false
    | _ => false

/-- The number of tape bytes a decrypt draws: `min 32 rest.length` if `drawsCoins`, else 0. -/
@[expose] def decryptDraws {PQ : Type} (C : Crypto) (st : SessionState PQ) (their : PublicKey)
    (rest : List (BitVec 8)) : Nat :=
  if drawsCoins C st their then min 32 rest.length else 0

/-- The ghost of the `Some` sender chain at SS + 0x90. -/
structure SenderChainGhost where
  srk : VecGhost
  priv : VecGhost
  mkCap : BitVec 64
  mkPtr : BitVec 64
  ck : VecPin

/-- An unmodelled `Option<{ Vec<u8>, tail }>`. -/
structure TailVecGhost where
  vec : VecGhost
  tail : List (BitVec 8)

/-- The ghost layout of a `SessionStructure`. -/
structure SessionGhost where
  localIk : VecGhost
  remoteIk : VecGhost
  root : VecPin
  chainsCap : BitVec 64
  chainsPtr : BitVec 64
  chains : List ChainGhost
  alice : VecGhost
  pq : VecPin
  sender : Option SenderChainGhost
  pending : Option TailVecGhost
  kyber : Option TailVecGhost
  regIds : List (BitVec 8)

/-- The fields no session-program entry point writes: both identity keys, `alice_base_key`, the
registration ids. -/
@[expose] def SessionGhost.Keeps (G G' : SessionGhost) : Prop :=
  G'.localIk = G.localIk ∧ G'.remoteIk = G.remoteIk ∧ G'.alice = G.alice ∧ G'.regIds = G.regIds

/-- The ghost after `try_decrypt_with_state`. -/
@[expose] def SessionGhost.AfterTryDecrypt (ok : Bool) (G G' : SessionGhost) : Prop :=
  G.Keeps G' ∧
    if ok then G'.pending = none ∧ G'.kyber = none
    else G'.pending = G.pending ∧ G'.kyber = G.kyber ∧ G'.root = G.root ∧ G'.sender = G.sender

end CryptoVerification.LibsignalTripleRatchetRepr
