/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.CryptoGames.Ratchet.LibsignalSessionApi
public import LibsignalBinary.Specifications.CryptoGames.Ratchet.LibsignalSessionSM

/-!
# Session record encoding, scope invariants, and ratchet preservation

Defines protobuf session-record encoders (`encodeRecord`), record scope predicates (`InScopeP`,
`DeserializeScopeP`), 32-byte skipped-key seed preservation (`SeedsLen32`, `RatchetSeedsLen32`),
`SessRepr` and `RatchetRepr` preservation across encrypt and decrypt steps, and two-party `Role`
and in-memory `StoreAnswers` helpers.
-/

public section
set_option autoImplicit false
namespace Symbolic.Proofs.SpecLemmas.CliPureBytes
open CryptoGames CryptoGames.HMAC CryptoGames.HKDF CryptoGames.CBC
open CryptoGames.LibsignalSession CryptoGames.LibsignalSessionApi
open CryptoVerification.LibsignalProtoCodec

/-! ## `Mut.exec` and list helpers -/

@[simp] theorem exec_pure {σ α : Type} (a : α) (s : σ) : Mut.exec (pure a : Mut σ α) s = (.ok a, s) := rfl
@[simp] theorem exec_throw {σ α : Type} (e : SignalProtocolError) (s : σ) :
    Mut.exec (throw e : Mut σ α) s = (.error e, s) := rfl
@[simp] theorem exec_get {σ : Type} (s : σ) : Mut.exec (get : Mut σ σ) s = (.ok s, s) := rfl
@[simp] theorem exec_set {σ : Type} (s' s : σ) : Mut.exec (set s' : Mut σ PUnit) s = (.ok (), s') := rfl
@[simp] theorem exec_modify {σ : Type} (f : σ → σ) (s : σ) :
    Mut.exec (modify f : Mut σ PUnit) s = (.ok (), f s) := rfl
@[simp] theorem exec_modifyGet {σ α : Type} (f : σ → α × σ) (s : σ) :
    Mut.exec (modifyGet f : Mut σ α) s = (.ok (f s).1, (f s).2) := rfl
@[simp] theorem exec_liftE {σ α : Type} (r : Except SignalProtocolError α) (s : σ) :
    Mut.exec (liftE r : Mut σ α) s = (r, s) := by cases r <;> rfl
@[simp] theorem exec_bind {σ α β : Type} (m : Mut σ α) (f : α → Mut σ β) (s : σ) : Mut.exec (m >>= f) s =
      match Mut.exec m s with | (.ok a, s') => Mut.exec (f a) s' | (.error e, s') => (.error e, s') := by
  unfold Mut.exec; change (ExceptT.run (m >>= f)).run s = _
  rw [ExceptT.run_bind]; simp only [StateT.run_bind]
  rcases (m.run).run s with ⟨r, s'⟩; cases r <;> rfl
@[simp] theorem exec_map {σ α β : Type} (f : α → β) (m : Mut σ α) (s : σ) : Mut.exec (f <$> m) s =
      match Mut.exec m s with | (.ok a, s') => (.ok (f a), s') | (.error e, s') => (.error e, s') := by
  rw [map_eq_bind_pure_comp]; simp only [exec_bind, Function.comp_apply, exec_pure]
@[simp] theorem exec_onRatchet {PQ α : Type} (m : Mut RatchetState α) (t : TripleRatchet PQ) :
    Mut.exec (TripleRatchet.onRatchet m) t =
      ((Mut.exec m t.ratchet).1, { t with ratchet := (Mut.exec m t.ratchet).2 }) := by
  unfold TripleRatchet.onRatchet zoom; simp

private theorem mem_set_cases {α : Type} {l : List α} {i : ℕ} {x y : α} (h : y ∈ l.set i x) :
    y = x ∨ y ∈ l := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem h
  by_cases hji : j = i
  · exact .inl (by simp [hji])
  · exact .inr (by simp only [List.getElem_set_ne (Ne.symm hji)]; exact List.getElem_mem _)

/-! ## Generic `RatchetState` Invariant Preservation Combinators -/

private theorem rc_update_preserves (Q : ReceiverChain → Prop) {r : RatchetState} {i : ℕ}
    {c' : ReceiverChain} (h : ∀ x ∈ r.receiverChains, Q x)
    (hc' : Q c') : ∀ x ∈ r.receiverChains.set i c', Q x := fun x hx =>
  (mem_set_cases hx).elim (· ▸ hc') (h x)

private theorem advanceChain_preserves_of (P : RatchetState → Prop) (F : ShaCompress)
    (their : PublicKey) (counter : BitVec 32)
    (hstore : ∀ (ck : ChainKey) r, P r → P (Mut.exec (RatchetState.storeSkippedKey their (ck.messageKeys F)) r).2) :
    ∀ (fuel : ℕ) (ck : ChainKey) (r : RatchetState), P r →
      P (Mut.exec (RatchetState.advanceChain F their counter fuel ck) r).2
  | 0, _, _, h => h
  | fuel + 1, ck, r, h => by
    unfold RatchetState.advanceChain; split
    · rw [exec_bind]; have h1 := hstore ck r h
      rcases hs : Mut.exec (RatchetState.storeSkippedKey their (ck.messageKeys F)) r with ⟨_ | _, r1⟩
      · rw [hs] at h1; exact h1
      · rw [hs] at h1; simp only [exec_bind, exec_liftE]
        rcases ck.nextChainKey F with _ | ck'
        · exact h1
        · exact advanceChain_preserves_of P F their counter hstore fuel ck' r1 h1
    · exact h

private theorem consumeMessageKey_preserves_of (P : RatchetState → Prop) (F : ShaCompress)
    (their : PublicKey) (ck : ChainKey) (counter : BitVec 32) (msgType : MessageType)
    (htake : ∀ r idx (c : ReceiverChain) pos key, P r → r.receiverChains[idx]? = some c →
      c.messageKeys[pos]? = some key →
      let c' : ReceiverChain := { c with messageKeys := c.messageKeys.eraseIdx pos }
      P { r with receiverChains := r.receiverChains.set idx c' })
    (hstore : ∀ (ck : ChainKey) r idx (c : ReceiverChain), P r → r.receiverChains[idx]? = some c →
      let keys := ck.messageKeys F :: c.messageKeys
      let c' : ReceiverChain := { c with messageKeys := if maxMessageKeys < keys.length then keys.dropLast else keys }
      P { r with receiverChains := r.receiverChains.set idx c' })
    (hset : ∀ (ck : ChainKey) r idx (c : ReceiverChain), P r → r.receiverChains[idx]? = some c →
      let c' : ReceiverChain := { c with chainKey := some ck }
      P { r with receiverChains := r.receiverChains.set idx c' })
    (r : RatchetState) (h : P r) :
    P (Mut.exec (RatchetState.consumeMessageKey F their ck counter msgType) r).2 := by
  have htake' : ∀ r, P r → P (Mut.exec (RatchetState.takeSkippedKey their counter) r).2 := fun r hr => by
    unfold RatchetState.takeSkippedKey
    rcases h1 : r.findReceiverChainIndex their with _ | idx; · simpa [h1] using hr
    rcases h2 : r.receiverChains[idx]? with _ | c; · simpa [h1, h2] using hr
    rcases h3 : c.messageKeys.findIdx? (fun mk => mk.counter == counter) with _ | pos
    · simpa [h1, h2, h3] using hr
    rcases h4 : c.messageKeys[pos]? with _ | key; · simpa [h1, h2, h3, h4] using hr
    simp only [h1, h2, h3, h4, exec_bind, exec_get, exec_set, exec_pure]
    exact htake r idx c pos key hr h2 h4
  have hstore' : ∀ (ck : ChainKey) r, P r →
      P (Mut.exec (RatchetState.storeSkippedKey their (ck.messageKeys F)) r).2 := fun ck r hr => by
    unfold RatchetState.storeSkippedKey
    rcases h1 : r.findReceiverChainIndex their with _ | idx; · simpa [h1] using hr
    rcases h2 : r.receiverChains[idx]? with _ | c; · simpa [h1, h2] using hr
    simp only [h1, h2, exec_bind, exec_get, exec_set]
    exact hstore ck r idx c hr h2
  have hset' : ∀ (ck : ChainKey) r, P r →
      P (Mut.exec (RatchetState.setReceiverChainKey their ck) r).2 := fun ck r hr => by
    unfold RatchetState.setReceiverChainKey
    rcases h1 : r.findReceiverChainIndex their with _ | idx; · simpa [h1] using hr
    rcases h2 : r.receiverChains[idx]? with _ | c; · simpa [h1, h2] using hr
    simp only [h1, h2, exec_bind, exec_get, exec_set]
    exact hset ck r idx c hr h2
  unfold RatchetState.consumeMessageKey
  by_cases hlt : counter < ck.index
  · simp only [hlt, ↓reduceIte, exec_bind]; have h1 := htake' r h
    rcases ht : Mut.exec (RatchetState.takeSkippedKey their counter) r with ⟨_ | opt, r1⟩
    · rw [ht] at h1; exact h1
    · rw [ht] at h1; cases opt <;> simpa using h1
  · simp only [hlt, ↓reduceIte, exec_bind, exec_get]; split
    · simpa using h
    · rw [exec_bind]
      have h1 := advanceChain_preserves_of P F their counter hstore' (counter - ck.index).toNat ck r h
      rcases ha : Mut.exec (RatchetState.advanceChain F their counter (counter - ck.index).toNat ck) r
        with ⟨_ | ck1, r1⟩
      · rw [ha] at h1; exact h1
      · rw [ha] at h1; simp only [exec_bind, exec_liftE]
        rcases ck1.nextChainKey F with _ | ck2
        · exact h1
        · simp only [exec_pure]; have h2 := hset' ck2 r1 h1
          rcases hs : Mut.exec (RatchetState.setReceiverChainKey their ck2) r1 with ⟨_ | _, r2⟩ <;>
            (rw [hs] at h2; exact h2)

private theorem ensureReceiverChain_preserves_of (P : RatchetState → Prop) (C : Crypto)
    (their : PublicKey) (coins : BitVec 256)
    (hzero : ∀ r, P r → P { r with rootKey := 0 })
    (hstep : ∀ (r : RatchetState) (sc : SenderChain) (finalRk : BitVec 256)
        (recvCk sendCk : ChainKey),
      P r → r.senderChain = some sc →
      P { r with
          previousCounter := if sc.chainKey.index = 0 then 0 else sc.chainKey.index - 1
          rootKey := finalRk
          receiverChains := RatchetState.evictReceiverChains (r.receiverChains ++ [⟨their, some recvCk, []⟩])
          senderChain := some ⟨KeyPair.generate C coins, sendCk⟩ })
    (r : RatchetState) (h : P r) :
    P (Mut.exec (RatchetState.ensureReceiverChain C their coins) r).2 := by
  unfold RatchetState.ensureReceiverChain; simp only [exec_bind, exec_get, exec_liftE]
  rcases r.findReceiverChainKey their with _ | (_ | _)
  · exact h
  · unfold RatchetState.dhRatchetStep RatchetState.takeRootKey; simp only [exec_bind, exec_get]
    rcases hsc : r.senderChain with _ | sc
    · simpa using h
    · simp only [exec_bind, exec_modifyGet, exec_liftE]
      rcases rootCreateChain C r.rootKey their sc.ratchetKey.privateKey with _ | ⟨newRk, recvCk⟩
      · simpa using hzero r h
      · simp only [exec_modify, exec_pure]
        rcases rootCreateChain C newRk their (KeyPair.generate C coins).privateKey with _ | ⟨finRk, sendCk⟩
        · simpa using hzero r h
        · exact hstep r sc finRk recvCk sendCk h hsc
  · simpa using h

/-! ## 32-byte skipped-key seed preservation -/

abbrev Bytes := List (BitVec 8)

/-- Every stored skipped-key seed in `s.receiverChains` has length 32 bytes. -/
@[expose] def SeedsLen32 {PQ : Type} (s : SessionState PQ) : Prop :=
  ∀ c ∈ s.receiverChains, ∀ k ∈ c.messageKeys, k.seed.length = 32

/-- `SeedsLen32` for a bare `RatchetState`. -/
@[expose] def RatchetSeedsLen32 (r : RatchetState) : Prop :=
  ∀ c ∈ r.receiverChains, ∀ k ∈ c.messageKeys, k.seed.length = 32

private theorem messageKeys_seed_length (F : ShaCompress) (ck : ChainKey) :
    (ck.messageKeys F).seed.length = 32 := by
  unfold ChainKey.messageKeys Ratchet.chainHmac HMAC.hmacWith HMAC.sha256With
  generalize (HMAC.chunks64 (HMAC.sha256Pad _)).foldl F HMAC.sha256IV = st
  rcases st with ⟨_, _⟩; simp [HMAC.toBEBytes, List.length_flatMap]

theorem consumeMessageKey_preserves (F : ShaCompress) (their : PublicKey) (ck : ChainKey)
    (counter : BitVec 32) (msgType : MessageType) (r : RatchetState) (h : RatchetSeedsLen32 r) :
    RatchetSeedsLen32 (Mut.exec (RatchetState.consumeMessageKey F their ck counter msgType) r).2 :=
  consumeMessageKey_preserves_of RatchetSeedsLen32 F their ck counter msgType
    (fun _ _ c _ _ hr hc _ => rc_update_preserves (fun x => ∀ k ∈ x.messageKeys, k.seed.length = 32) hr
      (fun k hk => hr c (List.mem_of_getElem? hc) k (List.mem_of_mem_eraseIdx hk)))
    (fun ck _ _ c hr hc => rc_update_preserves (fun x => ∀ k ∈ x.messageKeys, k.seed.length = 32) hr
      fun k hk => by
        have hk' : k ∈ ck.messageKeys F :: c.messageKeys := by
          dsimp only at hk; split at hk; exact List.mem_of_mem_dropLast hk; exact hk
        exact (List.mem_cons.mp hk').elim (· ▸ messageKeys_seed_length F ck)
          (hr c (List.mem_of_getElem? hc) k))
    (fun _ _ _ c hr hc => rc_update_preserves (fun x => ∀ k ∈ x.messageKeys, k.seed.length = 32) hr
      (hr c (List.mem_of_getElem? hc))) r h

theorem ensureReceiverChain_preserves (C : Crypto) (their : PublicKey) (coins : BitVec 256)
    (r : RatchetState) (h : RatchetSeedsLen32 r) :
    RatchetSeedsLen32 (Mut.exec (RatchetState.ensureReceiverChain C their coins) r).2 :=
  ensureReceiverChain_preserves_of RatchetSeedsLen32 C their coins (fun _ hr => hr)
    (fun _ _ _ _ _ hr _ c0 hc0 k0 hk0 =>
      (List.mem_append.mp (List.mem_of_mem_drop hc0)).elim (hr c0 · k0 hk0)
        (fun hm => by simp at hm; subst hm; simp at hk0)) r h

/-! ## Protobuf `SessionRecord` encoding and scope predicates -/

/-- Session-model `send` ghost update (`Params.send`, success branch). -/
@[expose] def ghostAfterSend {PQ : Type} (g : GhostState PQ) (s : SessionState PQ) : GhostState PQ :=
  { g with session := s, epoch := if g.party.sendsIn g.epoch then g.epoch else g.epoch + 1 }

/-- Session-model `receive` ghost update (`Params.receive`, success branch). -/
@[expose] def ghostAfterRecv {PQ : Type} (g : GhostState PQ) (rk : PublicKey) (counter : BitVec 32)
    (s : SessionState PQ) (m : Bytes) : GhostState PQ × ℕ × ℕ × Bytes :=
  let idx := g.session.receiverChains.findIdx? (·.senderRatchetKey == rk)
  let (t, epochs, cur) := match idx with
    | some i => (g.chainEpochs.getD i 0, g.chainEpochs, g.epoch)
    | none => (g.epoch + 1, g.chainEpochs ++ [g.epoch + 1], g.epoch + 1)
  let epochs := epochs.drop (epochs.length - s.receiverChains.length)
  ({ g with session := s, epoch := cur, chainEpochs := epochs }, t, counter.toNat + 1, m)

theorem send_eq_afterSend {PQ PQC : Type} [Inhabited PQ] (P : Params PQ PQC) (g : GhostState PQ)
    (m : Bytes) (r : PQC) :
    P.send g m r =
      match SessionState.messageEncrypt P.C P.codec P.spqr (P.sendAddrs g.party) m r g.session with
      | (.ok msg, s) => (ghostAfterSend g s, msg.serialized)
      | (.error _, _) => (g, []) := rfl

theorem receive_eq_afterRecv {PQ PQC : Type} [Inhabited PQ] (P : Params PQ PQC)
    (g : GhostState PQ) (c : Bytes) (rc : BitVec 256) :
    P.receive g c rc =
      match SignalMessage.tryFrom P.codec c with
      | .error _ => none
      | .ok msg =>
        match SessionState.tryDecryptFromRecord P.C P.spqr (P.expectedAddrs g.party) msg .whisper rc g.session with
        | (.error _, _) => none
        | (.ok m, s) => some (ghostAfterRecv g msg.senderRatchetKey msg.counter s m) := rfl

@[expose] def lenField (tag : ℕ) (payload : List (BitVec 8)) : List (BitVec 8) :=
  encodeKey tag .lengthDelimited ++ encodeVarint (BitVec.ofNat 64 payload.length) ++ payload
@[expose] def bytesField (tag : ℕ) (v : List (BitVec 8)) : List (BitVec 8) :=
  if v = [] then [] else lenField tag v
@[expose] def uint32Field (tag : ℕ) (v : BitVec 32) : List (BitVec 8) :=
  if v = 0 then [] else encodeKey tag .varint ++ encodeVarint (v.setWidth 64)
@[expose] def uint64Field (tag : ℕ) (v : BitVec 64) : List (BitVec 8) :=
  if v = 0 then [] else encodeKey tag .varint ++ encodeVarint v
@[expose] def int32Field (tag : ℕ) (v : BitVec 32) : List (BitVec 8) :=
  if v = 0 then [] else encodeKey tag .varint ++ encodeVarint (v.signExtend 64)
@[expose] def optUint32Field (tag : ℕ) : Option (BitVec 32) → List (BitVec 8)
  | none => [] | some v => encodeKey tag .varint ++ encodeVarint (v.setWidth 64)
@[expose] def msgField (tag : ℕ) : Option (List (BitVec 8)) → List (BitVec 8)
  | none => [] | some body => lenField tag body
@[expose] def encChainKey (ck : ChainKey) : List (BitVec 8) :=
  uint32Field 1 ck.index ++ bytesField 2 (HMAC.keyToBytes32 ck.key)
@[expose] def encMessageKey (mk : MessageKeyGenerator) : List (BitVec 8) :=
  uint32Field 1 mk.counter ++ bytesField 5 mk.seed
@[expose] def encSenderChain (c : SenderChain) : List (BitVec 8) :=
  bytesField 1 c.ratchetKey.publicKey.serialize ++ bytesField 2 c.ratchetKey.privateKey.bytes.toList ++
    msgField 3 (some (encChainKey c.chainKey))
@[expose] def encReceiverChain (c : ReceiverChain) : List (BitVec 8) :=
  bytesField 1 c.senderRatchetKey.serialize ++ msgField 3 (c.chainKey.map encChainKey) ++
    (c.messageKeys.map fun mk => lenField 4 (encMessageKey mk)).flatten
@[expose] def encPendingPreKey (p : PendingPreKey) : List (BitVec 8) :=
  optUint32Field 1 p.preKeyId ++ bytesField 2 p.baseKey.serialize ++ int32Field 3 p.signedPreKeyId ++
    uint64Field 4 p.timestamp
@[expose] def encPendingKyber (p : PendingKyberPreKey) : List (BitVec 8) :=
  uint32Field 1 p.preKeyId ++ bytesField 2 p.ciphertext
@[expose] def encSession (s : Session (List (BitVec 8))) : List (BitVec 8) :=
  let st := s.state
  uint32Field 1 st.sessionVersion ++ bytesField 2 st.localIdentity.serialize ++
  bytesField 3 ((st.remoteIdentity.map IdentityKey.serialize).getD []) ++
  bytesField 4 (HMAC.keyToBytes32 st.rootKey) ++ uint32Field 5 st.previousCounter ++
  msgField 6 (st.senderChain.map encSenderChain) ++
  (st.receiverChains.map fun c => lenField 7 (encReceiverChain c)).flatten ++
  msgField 9 (s.pendingPreKey.map encPendingPreKey) ++
  uint32Field 10 s.remoteRegistrationId ++ uint32Field 11 s.localRegistrationId ++
  bytesField 13 s.aliceBaseKey ++ msgField 14 (s.pendingKyberPreKey.map encPendingKyber) ++
  bytesField 15 st.pqRatchetState
@[expose] def encodeRecord (r : SessionRecord (List (BitVec 8))) : List (BitVec 8) :=
  msgField 1 (r.currentSession.map encSession)
def RecordPqEmpty (r : SessionRecord (List (BitVec 8))) : Prop :=
  ∀ s, r.currentSession = some s → s.state.pqRatchetState = []
def RecordRepr (r : SessionRecord Bytes) : Prop :=
  ∀ s, r.currentSession = some s → (∀ c ∈ s.state.receiverChains, c.messageKeys.length ≤ maxMessageKeys) ∧
      (∀ sc, s.state.senderChain = some sc →
        Ratchet.clampScalar sc.ratchetKey.privateKey.bytes = sc.ratchetKey.privateKey.bytes) ∧
      s.Wf ∧ s.aliceBaseKey.length < 2 ^ 32
def SessionScopeP (s : Session Bytes) : Prop :=
  s.state.receiverChains.length ≤ maxReceiverChains ∧ (∀ p, s.pendingPreKey = some p → p.timestamp = 0) ∧
    (∀ k, s.pendingKyberPreKey = some k → k.ciphertext.length = 1569) ∧
    (s.aliceBaseKey = [] ∨ s.aliceBaseKey.length = 33)
def RecordInScopeP (r : SessionRecord Bytes) : Prop :=
  ∀ s, r.currentSession = some s → SeedsLen32 s.state ∧ s.state.receiverChains.length < 2 ^ 32 ∧
      ∀ k, s.pendingKyberPreKey = some k → k.ciphertext.length < 2 ^ 32
def InScopeP (r : SessionRecord Bytes) : Prop := RecordInScopeP r ∧ RecordPqEmpty r ∧ RecordRepr r
@[expose] def DeserializeScopeP (r : SessionRecord Bytes) : Prop :=
  InScopeP r ∧ ∃ s, r.currentSession = some s ∧ SessionScopeP s

/-! ## `SessRepr`, `RatchetRepr`, and Receiver-Chain Length Preservation -/

@[expose] def SessRepr (st : SessionState Bytes) : Prop :=
  (∀ c ∈ st.receiverChains, c.messageKeys.length ≤ maxMessageKeys) ∧ (∀ sc, st.senderChain = some sc →
      Ratchet.clampScalar sc.ratchetKey.privateKey.bytes = sc.ratchetKey.privateKey.bytes)

@[expose] def RatchetRepr (r : RatchetState) : Prop :=
  (∀ c ∈ r.receiverChains, c.messageKeys.length ≤ maxMessageKeys) ∧ (∀ sc, r.senderChain = some sc →
      Ratchet.clampScalar sc.ratchetKey.privateKey.bytes = sc.ratchetKey.privateKey.bytes)

theorem clampScalar_idem (v : List.Vector (BitVec 8) 32) :
    Ratchet.clampScalar (Ratchet.clampScalar v) = Ratchet.clampScalar v := by
  apply List.Vector.ext; intro j
  by_cases h31 : j = 31
  · subst h31; simp only [Ratchet.clampScalar, List.Vector.get_set_same]
    rw [BitVec.and_or_distrib_right, BitVec.and_assoc, BitVec.and_self, BitVec.or_assoc]; rfl
  · by_cases h0 : j = 0
    · subst h0; simp only [Ratchet.clampScalar, List.Vector.get_set_of_ne (Ne.symm h31), List.Vector.get_set_same]
      rw [BitVec.and_assoc, BitVec.and_self]
    · simp only [Ratchet.clampScalar, List.Vector.get_set_of_ne (Ne.symm h31), List.Vector.get_set_of_ne (Ne.symm h0)]

theorem clampScalar_keyPair_generate (C : Crypto) (coins : BitVec 256) :
    Ratchet.clampScalar (KeyPair.generate C coins).privateKey.bytes = (KeyPair.generate C coins).privateKey.bytes :=
  clampScalar_idem (Ratchet.keyToBytesVec32 coins)

theorem new_sessRepr (version : BitVec 8) (ourIdentity theirIdentity : IdentityKey) (rootKey : RootKey) (pq : Bytes) :
    SessRepr (SessionState.new version ourIdentity theirIdentity rootKey pq) := by
  simp [SessRepr, SessionState.new]

theorem addReceiverChain_sessRepr (s : SessionState Bytes) (sender : PublicKey) (ck : ChainKey)
    (h : SessRepr s) : SessRepr (s.addReceiverChain sender ck) := by
  refine ⟨fun c hc => ?_, h.2⟩
  unfold SessionState.addReceiverChain at hc; simp only at hc
  have hcs : c ∈ s.receiverChains ++ [⟨sender, some ck, []⟩] := by split at hc; exact List.mem_of_mem_drop hc; exact hc
  exact (List.mem_append.mp hcs).elim (h.1 c) (fun hm => by simp at hm; subst hm; simp)

theorem setSenderChain_sessRepr (s : SessionState Bytes) (sender : KeyPair) (ck : ChainKey)
    (hcl : Ratchet.clampScalar sender.privateKey.bytes = sender.privateKey.bytes)
    (h : SessRepr s) : SessRepr (s.setSenderChain sender ck) :=
  ⟨h.1, fun _ hsc => by simp only [SessionState.setSenderChain, Option.some.injEq] at hsc; exact hsc ▸ hcl⟩

theorem setUnacknowledgedPreKeyMessage_sessRepr (s : SessionState Bytes) (h : SessRepr s) :
    SessRepr s.setUnacknowledgedPreKeyMessage := h

theorem consumeMessageKey_ratchetRepr (F : ShaCompress) (their : PublicKey) (ck : ChainKey)
    (counter : BitVec 32) (msgType : MessageType) (r : RatchetState) (h : RatchetRepr r) :
    RatchetRepr (Mut.exec (RatchetState.consumeMessageKey F their ck counter msgType) r).2 :=
  consumeMessageKey_preserves_of RatchetRepr F their ck counter msgType
    (fun _ _ c _ _ hr hc _ => ⟨rc_update_preserves (fun x => x.messageKeys.length ≤ maxMessageKeys) hr.1
      (Nat.le_trans (by rw [List.length_eraseIdx]; split_ifs <;> omega) (hr.1 c (List.mem_of_getElem? hc))), hr.2⟩)
    (fun _ _ _ c hr hc => ⟨rc_update_preserves (fun x => x.messageKeys.length ≤ maxMessageKeys) hr.1 (by
      have := hr.1 c (List.mem_of_getElem? hc)
      dsimp only; split_ifs with hlt <;> simp only [List.length_dropLast, List.length_cons] at hlt ⊢ <;> omega), hr.2⟩)
    (fun _ _ _ c hr hc => ⟨rc_update_preserves (fun x => x.messageKeys.length ≤ maxMessageKeys) hr.1
      (hr.1 c (List.mem_of_getElem? hc)), hr.2⟩) r h

theorem ensureReceiverChain_ratchetRepr (C : Crypto) (their : PublicKey) (coins : BitVec 256)
    (r : RatchetState) (h : RatchetRepr r) :
    RatchetRepr (Mut.exec (RatchetState.ensureReceiverChain C their coins) r).2 :=
  ensureReceiverChain_preserves_of RatchetRepr C their coins (fun _ hr => hr)
    (fun _ _ _ _ _ hr _ => ⟨fun c hc => (List.mem_append.mp (List.mem_of_mem_drop hc)).elim
      (hr.1 c) (fun hm => by simp at hm; subst hm; simp),
      fun _ hsc => by simp only [Option.some.injEq] at hsc; exact hsc ▸ clampScalar_keyPair_generate C coins⟩) r h

theorem length_evictReceiverChains_le (cs : List ReceiverChain) :
    (RatchetState.evictReceiverChains cs).length ≤ maxReceiverChains := by
  unfold RatchetState.evictReceiverChains maxReceiverChains; rw [List.length_drop]; omega

theorem consumeMessageKey_receiverChains_length (F : ShaCompress) (their : PublicKey)
    (ck : ChainKey) (counter : BitVec 32) (msgType : MessageType) (r : RatchetState) :
    (Mut.exec (RatchetState.consumeMessageKey F their ck counter msgType) r).2.receiverChains.length =
      r.receiverChains.length :=
  consumeMessageKey_preserves_of (fun r' => r'.receiverChains.length = r.receiverChains.length)
    F their ck counter msgType
    (fun _ _ _ _ _ hr _ _ => by simp [hr]) (fun _ _ _ _ hr _ => by simp [hr])
    (fun _ _ _ _ hr _ => by simp [hr]) r rfl

theorem ensureReceiverChain_receiverChains_le (C : Crypto) (their : PublicKey) (coins : BitVec 256)
    (r : RatchetState) (h : r.receiverChains.length ≤ maxReceiverChains) :
    (Mut.exec (RatchetState.ensureReceiverChain C their coins) r).2.receiverChains.length ≤ maxReceiverChains :=
  ensureReceiverChain_preserves_of (fun r' => r'.receiverChains.length ≤ maxReceiverChains) C their coins
    (fun _ hr => hr) (fun _ _ _ _ _ _ _ => length_evictReceiverChains_le _) r h

/-! ## `messageEncrypt` & `tryDecryptFromRecord` Inversions -/

section EncryptInv

variable {PQC : Type} (C : Crypto) (codec : SignalMessageProtoCodec) (S : Spqr Bytes PQC)
  (addresses : Option Bytes) (ptext : Bytes) (coins : PQC)
  (st st' : SessionState Bytes) (msg : SignalMessage)

private theorem messageEncrypt_ok_inv
    (h : SessionState.messageEncrypt C codec S addresses ptext coins st = (.ok msg, st')) :
    ∃ sc pq' key pm next,
      st.senderChain = some sc ∧ S.send st.pqRatchetState coins = some (pq', key, pm) ∧
      msg.pqRatchet = pm ∧
      st' = { st with senderChain := some { sc with chainKey := next }, pqRatchetState := pq' } := by
  unfold SessionState.messageEncrypt OutgoingTripleRatchet.fromSessionState SessionState.takePqRatchetState at h
  rcases hsc : st.senderChain with _ | sc; · simp [hsc] at h
  simp only [hsc, exec_bind, exec_get, exec_modifyGet] at h
  split_ifs at h; · simp at h
  rcases hrem : st.remoteIdentity with _ | remote; · simp [hrem] at h
  simp only [hrem, exec_pure] at h; unfold OutgoingTripleRatchet.encrypt at h
  simp only [exec_bind, exec_get] at h
  cases hpan : S.sendPanics st.pqRatchetState coins; case true => simp [hpan] at h
  simp only [hpan, Bool.false_eq_true, ↓reduceIte] at h
  rcases hs : S.send st.pqRatchetState coins with _ | ⟨pq', key, pm⟩; · simp [hs] at h
  simp only [hs] at h
  rcases hn : sc.chainKey.nextChainKey C.F with _ | next; · simp [hn] at h
  simp only [hn, exec_bind, exec_liftE, exec_set, exec_pure, Prod.mk.injEq, Except.ok.injEq] at h
  rcases h with ⟨rfl, rfl⟩
  exact ⟨sc, pq', key, pm, next, rfl, rfl, rfl, rfl⟩

theorem sessRepr_messageEncrypt_gen (hrep : SessRepr st)
    (h : SessionState.messageEncrypt C codec S addresses ptext coins st = (.ok msg, st')) :
    SessRepr st' := by
  obtain ⟨sc, _, _, _, _, hsc, _, _, rfl⟩ := messageEncrypt_ok_inv C codec S addresses ptext coins st st' msg h
  exact ⟨hrep.1, fun _ hsc' => by cases hsc'; exact hrep.2 sc hsc⟩

theorem messageEncrypt_ok_props_gen (hseeds : SeedsLen32 st)
    (hlen : st.receiverChains.length ≤ maxReceiverChains)
    (h : SessionState.messageEncrypt C codec S addresses ptext coins st = (.ok msg, st')) :
    SeedsLen32 st' ∧ st'.receiverChains.length ≤ maxReceiverChains ∧
      st'.localIdentity = st.localIdentity ∧ st'.remoteIdentity = st.remoteIdentity ∧
      ∃ key pm, S.send st.pqRatchetState coins = some (st'.pqRatchetState, key, pm) ∧ msg.pqRatchet = pm := by
  obtain ⟨_, _, key, pm, _, _, hs, hpm, rfl⟩ := messageEncrypt_ok_inv C codec S addresses ptext coins st st' msg h
  exact ⟨hseeds, hlen, rfl, rfl, key, pm, hs, hpm⟩

end EncryptInv

section DecryptInv

variable {PQC : Type} (C : Crypto) (S : Spqr Bytes PQC) (expected : Option Bytes)
  (m : SignalMessage) (msgType : MessageType) (coins : BitVec 256)
  (st st' : SessionState Bytes) (pt : Bytes)

private theorem tryDecryptFromRecord_ok_inv
    (h : SessionState.tryDecryptFromRecord C S expected m msgType coins st = (.ok pt, st')) :
    ∃ ck r1 mkg r2 pq' key,
      Mut.exec (RatchetState.ensureReceiverChain C m.senderRatchetKey coins)
        ⟨st.rootKey, st.senderChain, st.receiverChains, st.previousCounter, maxForwardJumps⟩ = (.ok ck, r1) ∧
      Mut.exec (RatchetState.consumeMessageKey C.F m.senderRatchetKey ck m.counter msgType) r1 = (.ok mkg, r2) ∧
      S.recv st.pqRatchetState m.pqRatchet = .ok (pq', key) ∧
      st' = { st with
        rootKey := r2.rootKey
        previousCounter := r2.previousCounter
        senderChain := r2.senderChain
        receiverChains := r2.receiverChains
        pqRatchetState := pq'
        pendingPreKey := false } := by
  unfold SessionState.tryDecryptFromRecord at h; split_ifs at h; · simp at h
  rcases hd : Mut.exec (SessionState.tryDecryptWithState C S expected m msgType coins) st with ⟨_ | _, _⟩
  · simp [hd] at h
  · rw [hd] at h; simp only [Prod.mk.injEq, Except.ok.injEq] at h; rcases h with ⟨rfl, rfl⟩
    unfold SessionState.tryDecryptWithState TripleRatchet.fromSessionState
      SessionState.takeRatchetState SessionState.takePqRatchetState at hd
    rcases hrem : st.remoteIdentity with _ | remote; · simp [hrem] at hd
    simp only [hrem, exec_bind, exec_modifyGet, exec_get, exec_pure] at hd
    unfold TripleRatchet.decrypt at hd; rw [exec_bind, exec_onRatchet] at hd
    rcases he : Mut.exec (RatchetState.ensureReceiverChain C m.senderRatchetKey coins)
        ⟨st.rootKey, st.senderChain, st.receiverChains, st.previousCounter, maxForwardJumps⟩ with ⟨_ | ck, r1⟩
    · simp [he] at hd
    · rw [he] at hd; simp only [exec_bind, exec_onRatchet] at hd
      rcases hc : Mut.exec (RatchetState.consumeMessageKey C.F m.senderRatchetKey ck m.counter msgType) r1
        with ⟨_ | mkg, r2⟩
      · simp [hc] at hd
      · rw [hc] at hd; simp only [exec_get] at hd
        cases hpan : S.recvPanics st.pqRatchetState m.pqRatchet; case true => simp [hpan] at hd
        simp only [hpan, Bool.false_eq_true, ↓reduceIte] at hd
        rcases hspqr : S.recv st.pqRatchetState m.pqRatchet with (_ | _) | ⟨pq', key⟩
        · simp [hspqr] at hd
        · simp [hspqr] at hd
        · simp only [hspqr, exec_bind, exec_pure] at hd
          cases hmac : SignalMessage.verifyMacWithAddresses C.F m expected remote st.localIdentity
              (mkg.generateKeys C.F key).macKey
          · simp [hmac] at hd
          · simp only [hmac, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hd
            rcases haes : aesCbcDecrypt C.D (mkg.generateKeys C.F key).cipherKey
                (mkg.generateKeys C.F key).iv m.ciphertext with _ | _
            · simp [haes] at hd
            · simp only [haes, exec_bind, exec_modify, exec_pure, exec_liftE,
                TripleRatchet.applyToSessionState, SessionState.clearUnacknowledgedPreKeyMessage,
                Prod.mk.injEq, Except.ok.injEq] at hd
              rcases hd with ⟨_, rfl⟩
              exact ⟨ck, r1, mkg, r2, pq', key, rfl, hc, rfl, by simp [← hrem]⟩

theorem sessRepr_tryDecryptFromRecord_gen (hrep : SessRepr st)
    (h : SessionState.tryDecryptFromRecord C S expected m msgType coins st = (.ok pt, st')) :
    SessRepr st' := by
  obtain ⟨ck, r1, _, r2, _, _, he, hc, _, rfl⟩ := tryDecryptFromRecord_ok_inv C S expected m msgType coins st st' pt h
  have hr1 : RatchetRepr r1 := by
    simpa [he] using ensureReceiverChain_ratchetRepr C m.senderRatchetKey coins
      ⟨st.rootKey, st.senderChain, st.receiverChains, st.previousCounter, maxForwardJumps⟩ hrep
  simpa [SessRepr, RatchetRepr, hc] using consumeMessageKey_ratchetRepr C.F m.senderRatchetKey ck m.counter msgType r1 hr1

theorem tryDecryptFromRecord_ok_props_gen (hseeds : SeedsLen32 st)
    (hlen : st.receiverChains.length ≤ maxReceiverChains)
    (h : SessionState.tryDecryptFromRecord C S expected m msgType coins st = (.ok pt, st')) :
    SeedsLen32 st' ∧ st'.receiverChains.length ≤ maxReceiverChains ∧
      st'.localIdentity = st.localIdentity ∧ st'.remoteIdentity = st.remoteIdentity ∧
      ∃ key, S.recv st.pqRatchetState m.pqRatchet = .ok (st'.pqRatchetState, key) := by
  obtain ⟨ck, r1, _, r2, _, key, he, hc, hspqr, rfl⟩ :=
    tryDecryptFromRecord_ok_inv C S expected m msgType coins st st' pt h
  have hs1 : RatchetSeedsLen32 r1 := by
    simpa [he] using ensureReceiverChain_preserves C m.senderRatchetKey coins
      ⟨st.rootKey, st.senderChain, st.receiverChains, st.previousCounter, maxForwardJumps⟩ hseeds
  have hs2 : RatchetSeedsLen32 r2 := by
    simpa [hc] using consumeMessageKey_preserves C.F m.senderRatchetKey ck m.counter msgType r1 hs1
  have hl1 : r1.receiverChains.length ≤ maxReceiverChains := by
    simpa [he] using ensureReceiverChain_receiverChains_le C m.senderRatchetKey coins
      ⟨st.rootKey, st.senderChain, st.receiverChains, st.previousCounter, maxForwardJumps⟩ hlen
  have hl2 : r2.receiverChains.length = r1.receiverChains.length := by
    simpa [hc] using consumeMessageKey_receiverChains_length C.F m.senderRatchetKey ck m.counter msgType r1
  exact ⟨hs2, hl2.trans_le hl1, rfl, rfl, key, hspqr⟩

end DecryptInv

/-! ## Two-party `Role` and store helpers -/

inductive Role where | alice | bob deriving DecidableEq, Repr
@[expose] def Role.ofWho (who : BitVec 32) : Option Role :=
  if who = 0#32 then some .alice else if who = 1#32 then some .bob else none
@[expose] def Role.peer : Role → Role | .alice => .bob | .bob => .alice
@[expose] def Role.ofParty : Party → Role | .A => .alice | .B => .bob
@[expose] def evalOpen (who : BitVec 32) (sess : Session (List (BitVec 8))) :
    Option (Role × Session (List (BitVec 8))) :=
  match Role.ofWho who with | some r => some (r, sess) | none => none
@[expose] def storedSession {Addr PQ : Type} (s0 : Session PQ) (calls : List (StoreCall Addr PQ)) : Session PQ :=
  calls.foldl (fun cur c => match c with | .storeSession _ ⟨some s'⟩ => s' | _ => cur) s0
@[expose] def inMemAnswers (s : Session (List (BitVec 8))) : StoreAnswers (List (BitVec 8)) Unit where
  loadSession := .ok (some ⟨some s⟩)
  isTrustedIdentity := .ok true
  saveIdentity := .ok .newOrUnchanged
  storeSession := .ok ()

@[expose] def RecordCanonical (stateBytes : List (BitVec 8)) (s : Session (List (BitVec 8))) : Prop :=
  stateBytes = encodeRecord ⟨some s⟩ ∧ DeserializeScopeP ⟨some s⟩
@[expose] def recordDeserializeOpenSpec : Unit := ()

end Symbolic.Proofs.SpecLemmas.CliPureBytes

namespace CryptoVerification.E2E
export Symbolic.Proofs.SpecLemmas.CliPureBytes (ghostAfterSend
  ghostAfterRecv send_eq_afterSend receive_eq_afterRecv)
end CryptoVerification.E2E
namespace CryptoVerification.E2E.Record
export Symbolic.Proofs.SpecLemmas.CliPureBytes (ghostAfterSend
  ghostAfterRecv send_eq_afterSend receive_eq_afterRecv lenField bytesField uint32Field uint64Field
  int32Field optUint32Field msgField encChainKey encMessageKey encSenderChain encReceiverChain
  encPendingPreKey encPendingKyber encSession encodeRecord RecordPqEmpty RecordRepr)
end CryptoVerification.E2E.Record
namespace CryptoVerification.E2E.RecordX
export Symbolic.Proofs.SpecLemmas.CliPureBytes (SessionScopeP RecordInScopeP InScopeP DeserializeScopeP)
end CryptoVerification.E2E.RecordX
namespace CryptoVerification.E2E.Reach
export Symbolic.Proofs.SpecLemmas.CliPureBytes (SessRepr RatchetRepr clampScalar_idem
  clampScalar_keyPair_generate new_sessRepr addReceiverChain_sessRepr setSenderChain_sessRepr
  setUnacknowledgedPreKeyMessage_sessRepr consumeMessageKey_ratchetRepr
  ensureReceiverChain_ratchetRepr length_evictReceiverChains_le
  consumeMessageKey_receiverChains_length ensureReceiverChain_receiverChains_le)
end CryptoVerification.E2E.Reach
namespace CryptoVerification.E2E.V1
export Symbolic.Proofs.SpecLemmas.CliPureBytes (sessRepr_messageEncrypt_gen
  sessRepr_tryDecryptFromRecord_gen messageEncrypt_ok_props_gen tryDecryptFromRecord_ok_props_gen)
end CryptoVerification.E2E.V1
namespace CryptoVerification.E2E.Bin
export Symbolic.Proofs.SpecLemmas.CliPureBytes (Role evalOpen storedSession inMemAnswers
  encodeRecord RecordCanonical recordDeserializeOpenSpec)
namespace Role
export Symbolic.Proofs.SpecLemmas.CliPureBytes.Role (alice bob ofWho peer ofParty)
end Role
end CryptoVerification.E2E.Bin
namespace CryptoVerification.TripleRatchet.Seeds
export Symbolic.Proofs.SpecLemmas.CliPureBytes (RatchetSeedsLen32
  consumeMessageKey_preserves ensureReceiverChain_preserves)
end CryptoVerification.TripleRatchet.Seeds
namespace CryptoVerification.LibsignalTripleRatchet.Seeds
export Symbolic.Proofs.SpecLemmas.CliPureBytes (RatchetSeedsLen32
  consumeMessageKey_preserves ensureReceiverChain_preserves)
end CryptoVerification.LibsignalTripleRatchet.Seeds
namespace CryptoVerification.LibsignalPublicApi end CryptoVerification.LibsignalPublicApi
namespace CryptoVerification.E2E.Pqxdh.WireEntries end CryptoVerification.E2E.Pqxdh.WireEntries
