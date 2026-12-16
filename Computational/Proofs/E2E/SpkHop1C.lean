/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.E2E.SpkHop1B -- proof-setup: allow-public-import
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.Refinement.RecvCoins
import Computational.Proofs.SpecLemmas.Session.ACD19.SM.CostedTables

/-!
# Hop 2 Receiver-Chain Helpers and Lazy Pre-Sampling

Proves receive-coin irrelevance on `steppedSessBase`, receiver-chain freshness helpers
(`NoKeyInChains`, `hop2OffChainOut`), and lazy-table helpers for `runHop2`.
-/

public section

open OracleComp OracleSpec ENNReal

namespace CryptoVerification.E2E.SpkHop1

open CryptoGames CryptoGames.SM CryptoGames.Ratchet CryptoGames.Ratchet.LibsignalInst
  CryptoGames.LibsignalSession CBC
  CryptoVerification.LibsignalProtoCodec CryptoVerification.LibsignalSession
  CryptoVerification.E2E CryptoVerification.E2E.Relabel CryptoVerification.E2E.Relabel.GameEq

set_option linter.unusedSectionVars false

section Hop2Coupling

open CryptoGames.CKA CryptoGames.LibsignalSM.Proofs.Refinement
open HMAC HKDF MACScheme

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
variable {PQ PQC : Type} [Inhabited PQ] [SampleableType PQC] {ℓ : ℕ}

/-! ## Stepped-session receive-coin irrelevance -/

theorem tryDecryptFromRecord_steppedSessBase_rc_irrel (P : Params PQ PQC)
    (g : GhostState PQ) (msg : SignalMessage) (rc : BitVec 256)
    (prev : BitVec 32) (ckR : BitVec 256)
    (hnone : g.session.receiverChains.findIdx? (·.senderRatchetKey == msg.senderRatchetKey) =
        none) :
    SessionState.tryDecryptFromRecord P.C P.spqr (P.expectedAddrs g.party)
      msg .whisper rc (steppedSessBase g msg prev ckR) =
    SessionState.tryDecryptFromRecord P.C P.spqr (P.expectedAddrs g.party)
      msg .whisper 0 (steppedSessBase g msg prev ckR) := by
  set base := steppedSessBase g msg prev ckR
  rw [tryDecryptFromRecord_eq, tryDecryptFromRecord_eq]
  split_ifs with hv
  · rfl
  · cases base.remoteIdentity with
    | none => rfl
    | some rem =>
      dsimp only []
      set r0 : RatchetState :=
        ⟨base.rootKey, base.senderChain, base.receiverChains, base.previousCounter, maxForwardJumps⟩
      have hens : ∀ x, Mut.exec (RatchetState.ensureReceiverChain P.C msg.senderRatchetKey x) r0 =
          (.ok ⟨ckR, 0⟩, r0) := fun x =>
        exec_ensureReceiverChain_evict_append P.C
          ⟨0, none, g.session.receiverChains, prev, maxForwardJumps⟩
          msg.senderRatchetKey ⟨ckR, 0⟩ x hnone
      have hrat :
          Mut.exec (ratchetDecryptStep P.C msg.senderRatchetKey msg.counter .whisper rc) r0 =
          Mut.exec (ratchetDecryptStep P.C msg.senderRatchetKey msg.counter .whisper 0) r0 := by
        unfold ratchetDecryptStep
        rw [Mut_exec_bind, Mut_exec_bind, hens rc, hens 0]
      rw [hrat]

theorem hop2BadAt_eq_false_of_senderRatchetKey_ne (P : Params Bytes PQC) (s : BitVec 256)
    (g : GhostState Bytes) (c : Bytes) (msg : SignalMessage)
    (htry : SignalMessage.tryFrom P.codec c = .ok msg)
    (hne : msg.senderRatchetKey ≠ (KeyPair.generate P.C s).publicKey) :
    hop2BadAt P s g c = false := by
  simp [hop2BadAt, htry, beq_eq_false_iff_ne.mpr hne]

theorem hop2BadAt_eq_false_of_party_B (P : Params Bytes PQC) (s : BitVec 256)
    (g : GhostState Bytes) (c : Bytes) (hp : g.party = .B) :
    hop2BadAt P s g c = false := by
  simp [hop2BadAt, hp]

theorem hop2BadAt_eq_false_of_pos_epochs (P : Params Bytes PQC) (s : BitVec 256)
    (g : GhostState Bytes) (c : Bytes) (hpos : ∀ e ∈ g.chainEpochs, 0 < e) :
    hop2BadAt P s g c = false := by
  have hno0 : 0 ∉ g.chainEpochs := fun h0 => Nat.not_lt_zero 0 (hpos 0 h0)
  simp [hop2BadAt, hno0]

/-! ## Session and receiver-chain helpers -/

/-- No receiver chain in `cs` has `senderRatchetKey = k`. -/
@[expose] def NoKeyInChains (k : PublicKey) (cs : List ReceiverChain) : Prop :=
  ∀ c ∈ cs, c.senderRatchetKey ≠ k

theorem findIdx?_eq_none_of_noKeyInChains (k : PublicKey) (cs : List ReceiverChain)
    (h : NoKeyInChains k cs) :
    cs.findIdx? (·.senderRatchetKey == k) = none :=
  List.findIdx?_eq_none_iff.mpr fun c hc => beq_eq_false_iff_ne.mpr (h c hc)

theorem noKeyInChains_set (k : PublicKey) (cs : List ReceiverChain) (idx : ℕ)
    (c c' : ReceiverChain) (h : NoKeyInChains k cs)
    (hget : cs[idx]? = some c) (hk : c'.senderRatchetKey = c.senderRatchetKey) :
    NoKeyInChains k (cs.set idx c') := by
  intro x hx
  rcases List.mem_or_eq_of_mem_set hx with hmem | rfl
  · exact h x hmem
  · exact hk ▸ h c (List.mem_of_getElem? hget)

theorem takeSkippedKey_noKeyInChains (k their : PublicKey) (counter : BitVec 32)
    (r : RatchetState) (h : NoKeyInChains k r.receiverChains) :
    NoKeyInChains k (Mut.exec (RatchetState.takeSkippedKey their counter) r).2.receiverChains := by
  unfold RatchetState.takeSkippedKey
  rw [Mut_exec_bind, Mut_exec_get]; dsimp only []
  cases hidx : r.findReceiverChainIndex their with
  | none => exact h
  | some idx =>
    dsimp only []; cases hget : r.receiverChains[idx]? with
    | none => exact h
    | some c =>
      dsimp only []; cases c.messageKeys.findIdx? (fun mk => mk.counter == counter) with
      | none => exact h
      | some pos =>
        dsimp only []; cases c.messageKeys[pos]? with
        | none => exact h
        | some _ => rw [Mut_exec_bind, Mut_exec_set]; exact noKeyInChains_set k _ idx c _ h hget rfl

theorem storeSkippedKey_noKeyInChains (k their : PublicKey) (key : MessageKeyGenerator)
    (r : RatchetState) (h : NoKeyInChains k r.receiverChains) :
    NoKeyInChains k (Mut.exec (RatchetState.storeSkippedKey their key) r).2.receiverChains := by
  unfold RatchetState.storeSkippedKey
  rw [Mut_exec_bind, Mut_exec_get]; dsimp only []
  cases r.findReceiverChainIndex their with
  | none => exact h
  | some idx =>
    dsimp only []; cases hget : r.receiverChains[idx]? with
    | none => exact h
    | some c => rw [Mut_exec_set]; exact noKeyInChains_set k _ idx c _ h hget rfl

theorem setReceiverChainKey_noKeyInChains (k their : PublicKey) (ck : LibsignalSession.ChainKey)
    (r : RatchetState) (h : NoKeyInChains k r.receiverChains) :
    NoKeyInChains k (Mut.exec (RatchetState.setReceiverChainKey their ck) r).2.receiverChains := by
  unfold RatchetState.setReceiverChainKey
  rw [Mut_exec_bind, Mut_exec_get]; dsimp only []
  cases r.findReceiverChainIndex their with
  | none => exact h
  | some idx =>
    dsimp only []; cases hget : r.receiverChains[idx]? with
    | none => exact h
    | some c => rw [Mut_exec_set]; exact noKeyInChains_set k _ idx c _ h hget rfl

theorem advanceChain_noKeyInChains (F : ShaState → List (BitVec 8) → ShaState)
    (k their : PublicKey) (counter : BitVec 32) :
    ∀ (fuel : ℕ) (ck : LibsignalSession.ChainKey) (r : RatchetState),
      NoKeyInChains k r.receiverChains →
      NoKeyInChains k (Mut.exec (RatchetState.advanceChain F their counter fuel ck)
          r).2.receiverChains
  | 0, _, _, h => h
  | fuel + 1, ck, r, h => by
    unfold RatchetState.advanceChain
    by_cases hlt : ck.index < counter
    · simp only [hlt, ↓reduceIte, Mut_exec_bind]
      have hst := storeSkippedKey_noKeyInChains k their (ck.messageKeys F) r h
      rcases h_st : Mut.exec (RatchetState.storeSkippedKey their (ck.messageKeys F)) r with ⟨r_st, s_st⟩
      rw [h_st] at hst
      cases r_st with
      | error _ => exact hst
      | ok _ =>
        cases ck.nextChainKey F with
        | error _ => simpa only [Mut_exec_liftE] using hst
        | ok ck' => simp only [Mut_exec_liftE]; exact advanceChain_noKeyInChains F k their counter fuel ck' s_st hst
    · simp [hlt, Mut_exec_pure, h]

theorem consumeMessageKey_noKeyInChains (F : ShaState → List (BitVec 8) → ShaState)
    (k their : PublicKey) (ck : LibsignalSession.ChainKey) (counter : BitVec 32)
    (msgType : MessageType) (r : RatchetState) (h : NoKeyInChains k r.receiverChains) :
    NoKeyInChains k
      (Mut.exec (RatchetState.consumeMessageKey F their ck counter msgType) r).2.receiverChains := by
  unfold RatchetState.consumeMessageKey
  by_cases hlt : counter < ck.index
  · simp only [hlt, ↓reduceIte, Mut_exec_bind]
    have htk := takeSkippedKey_noKeyInChains k their counter r h
    rcases h_tk : Mut.exec (RatchetState.takeSkippedKey their counter) r with ⟨r_tk, s_tk⟩
    rw [h_tk] at htk
    cases r_tk with
    | error _ => exact htk
    | ok optK => cases optK <;> exact htk
  · simp only [hlt, ↓reduceIte, Mut_exec_bind, Mut_exec_get]
    by_cases hj : r.maxForwardJumps < (counter - ck.index).toNat
    · simp only [hj, ↓reduceIte, Mut_exec_throw, Mut_exec_bind]; exact h
    · simp only [hj, ↓reduceIte, Mut_exec_pure, Mut_exec_bind]
      have hadv := advanceChain_noKeyInChains F k their counter (counter - ck.index).toNat ck r h
      rcases h_adv : Mut.exec (RatchetState.advanceChain F their counter (counter - ck.index).toNat ck) r
        with ⟨r_adv, s_adv⟩
      rw [h_adv] at hadv
      cases r_adv with
      | error _ => exact hadv
      | ok ckOut =>
        dsimp only []
        cases ckOut.nextChainKey F with
        | error _ => simpa only [Mut_exec_liftE] using hadv
        | ok ckNext =>
          simp only [Mut_exec_liftE]
          have hset := setReceiverChainKey_noKeyInChains k their ckNext s_adv hadv
          rcases h_set : Mut.exec (RatchetState.setReceiverChainKey their ckNext) s_adv with ⟨r_set, s_set⟩
          rw [h_set] at hset; cases r_set <;> exact hset

theorem noKeyInChains_evict_append (k their : PublicKey) (cs : List ReceiverChain)
    (ck : Option LibsignalSession.ChainKey) (mks : List MessageKeyGenerator)
    (h : NoKeyInChains k cs) (hne : their ≠ k) :
    NoKeyInChains k (RatchetState.evictReceiverChains (cs ++ [⟨their, ck, mks⟩])) := by
  intro x hx
  rcases List.mem_append.mp (mem_of_mem_drop _ _ _ hx) with hmem | hmem
  · exact h x hmem
  · exact (List.mem_singleton.mp hmem) ▸ hne

@[expose] def hop2OffChainOut (P : Params Bytes PQC) (ℓ : ℕ) (g : GhostState Bytes)
    (msg : SignalMessage) (sc : SenderChain) (rc u : BitVec 256) : Hop2Out Pt ℓ :=
  let (rk', ckR) := Ratchet.rootExpand P.C.F (keyToBytes32 u)
  let newKey := KeyPair.generate P.C rc
  match rootCreateChain P.C rk' msg.senderRatchetKey newKey.privateKey with
  | .error _ => none
  | .ok (rk2, ck2) =>
    let cur := sc.chainKey.index
    let sess' : SessionState Bytes :=
      { g.session with
        previousCounter := if cur = 0 then 0 else cur - 1
        rootKey := rk2
        receiverChains := RatchetState.evictReceiverChains
          (g.session.receiverChains ++ [⟨msg.senderRatchetKey, some ⟨ckR, 0⟩, []⟩])
        senderChain := some ⟨newKey, ⟨ck2.key, 0⟩⟩ }
    match SessionState.tryDecryptFromRecord P.C P.spqr (P.expectedAddrs g.party) msg .whisper
        rc sess' with
    | (.error _, _) => none
    | (.ok m, s_out) =>
      let epochs := (g.chainEpochs ++ [g.epoch + 1]).drop
        ((g.chainEpochs.length + 1) - s_out.receiverChains.length)
      some (({ g with session := s_out, epoch := g.epoch + 1, chainEpochs := epochs },
        g.epoch + 1, msg.counter.toNat + 1, padOrTruncatePlain ℓ m), some ⟨none, rc, none⟩)

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem hop2OffChainOut_eq_none_of_testSpk_false (P : Params Bytes PQC) (ℓ : ℕ)
    (g : GhostState Bytes) (c : Bytes) (msg : SignalMessage) (sc : SenderChain)
    (rc u : BitVec 256)
    (hparty : g.party = .A)
    (hrem : g.session.remoteIdentity = some P.idB)
    (hloc : g.session.localIdentity = P.idA)
    (htry : SignalMessage.tryFrom P.codec c = .ok msg)
    (hnone : g.session.receiverChains.findIdx? (·.senderRatchetKey == msg.senderRatchetKey) = none)
    (htest : testSpk P g.session.pqRatchetState c ((Ratchet.expandPRG P.C.F).gen u).2 = false) :
    hop2OffChainOut (Pt := Pt) P ℓ g msg sc rc u = none := by
  unfold hop2OffChainOut; dsimp only []
  cases rootCreateChain P.C (Ratchet.rootExpand P.C.F (keyToBytes32 u)).1
      msg.senderRatchetKey (KeyPair.generate P.C rc).privateKey with
  | error _ => rfl
  | ok p2 =>
    rcases p2 with ⟨rk2, ck2⟩; dsimp only []
    obtain ⟨_, _, hdec⟩ := tryDecryptFromRecord_stepped_error_of_testSpk_false P g c msg rc
      (if sc.chainKey.index = 0 then 0 else sc.chainKey.index - 1)
      rk2 (Ratchet.rootExpand P.C.F (keyToBytes32 u)).2
      (some ⟨KeyPair.generate P.C rc, ⟨ck2.key, 0⟩⟩)
      hparty hrem hloc htry hnone htest
    rw [hdec]

/-- Common elimination for a successful `SessionState.tryDecryptFromRecord` call. -/
theorem tryDecryptFromRecord_ok_elim (P : Params Bytes PQC)
    (sess : SessionState Bytes) (party : Party) (msg : SignalMessage) (rc : BitVec 256)
    (m : Bytes) (s_out : SessionState Bytes)
    (hok : SessionState.tryDecryptFromRecord P.C P.spqr (P.expectedAddrs party)
      msg .whisper rc sess = (.ok m, s_out)) :
    ∃ rem gen r',
      sess.remoteIdentity = some rem ∧
      Mut.exec (ratchetDecryptStep P.C msg.senderRatchetKey msg.counter .whisper rc)
        ⟨sess.rootKey, sess.senderChain, sess.receiverChains, sess.previousCounter,
          maxForwardJumps⟩ = (.ok gen, r') ∧
      s_out.remoteIdentity = sess.remoteIdentity ∧
      s_out.localIdentity = sess.localIdentity ∧
      s_out.receiverChains = r'.receiverChains ∧
      s_out.senderChain = r'.senderChain := by
  rw [tryDecryptFromRecord_eq] at hok
  split_ifs at hok with hv
  · cases hok
  · cases hrem : sess.remoteIdentity with
    | none => rw [hrem] at hok; cases hok
    | some rem =>
      rw [hrem] at hok; dsimp only [] at hok
      rcases hrat : Mut.exec (ratchetDecryptStep P.C msg.senderRatchetKey msg.counter .whisper rc)
        ⟨sess.rootKey, sess.senderChain, sess.receiverChains, sess.previousCounter,
          maxForwardJumps⟩ with ⟨r_rat, r'⟩
      rw [hrat] at hok
      cases r_rat with
      | error _ => cases hok
      | ok gen =>
        dsimp only [] at hok
        have hpost := ((postRatchetDecrypt_receiverChains P.C P.spqr (P.expectedAddrs party)
          msg .whisper sess rem gen r' sess.receiverChains r'.receiverChains).2 m s_out hok).2
        have hsc : s_out.senderChain = r'.senderChain := by
          dsimp only [postRatchetDecrypt] at hok
          split_ifs at hok
          · cases hok
          cases hspqr : P.spqr.recv sess.pqRatchetState msg.pqRatchet with
          | error b => rw [hspqr] at hok; cases b <;> cases hok
          | ok ps =>
            rw [hspqr] at hok; dsimp only [] at hok
            split_ifs at hok
            · cases hok
            · cases haes : aesCbcDecrypt P.C.D ((gen.generateKeys P.C.F ps.2).cipherKey)
                  ((gen.generateKeys P.C.F ps.2).iv) msg.ciphertext with
              | none => rw [haes] at hok; cases hok
              | some _ => rw [haes] at hok; injection hok with _ hs; subst hs; rfl
        exact ⟨rem, gen, r', rfl, rfl, hpost.1.trans hrem, hpost.2.1, hpost.2.2, hsc⟩

theorem tryDecryptFromRecord_existing_props (P : Params Bytes PQC)
    (g : GhostState Bytes) (msg : SignalMessage) (rc : BitVec 256)
    (idx : ℕ) (m : Bytes) (s_out : SessionState Bytes)
    (hfind : g.session.receiverChains.findIdx? (·.senderRatchetKey == msg.senderRatchetKey) =
        some idx)
    (hok : SessionState.tryDecryptFromRecord P.C P.spqr (P.expectedAddrs g.party)
      msg .whisper rc g.session = (.ok m, s_out)) :
    s_out.remoteIdentity = g.session.remoteIdentity ∧
    s_out.localIdentity = g.session.localIdentity ∧
    s_out.receiverChains.length = g.session.receiverChains.length ∧
    (∀ pk, NoKeyInChains pk g.session.receiverChains → NoKeyInChains pk s_out.receiverChains) := by
  obtain ⟨_, gen, r', _, hrat, hrem, hloc, hrc, _⟩ :=
    tryDecryptFromRecord_ok_elim P g.session g.party msg rc m s_out hok
  have hlen := (ratchetDecryptStep_length P.C msg.senderRatchetKey msg.counter .whisper rc
    _ r' gen hrat).1 idx hfind
  refine ⟨hrem, hloc, (congrArg List.length hrc).trans hlen.1, fun pk hno => ?_⟩
  rw [hrc]
  unfold ratchetDecryptStep RatchetState.ensureReceiverChain RatchetState.findReceiverChainKey at hrat
  simp only [Mut_exec_bind, Mut_exec_get, Mut_exec_liftE] at hrat
  rw [show (RatchetState.findReceiverChainIndex
    ⟨g.session.rootKey, g.session.senderChain, g.session.receiverChains,
     g.session.previousCounter, maxForwardJumps⟩ msg.senderRatchetKey) = some idx from hfind] at hrat
  dsimp only [] at hrat
  cases hget : g.session.receiverChains[idx]? with
  | none => simp [hget] at hrat
  | some ch =>
    rw [hget] at hrat; dsimp only [] at hrat
    cases hck : ch.chainKey with
    | none => simp [hck] at hrat
    | some ck0 =>
      simp only [hck, Mut_exec_pure] at hrat
      have hcmk := consumeMessageKey_noKeyInChains P.C.F pk msg.senderRatchetKey ck0
        msg.counter .whisper ⟨g.session.rootKey, g.session.senderChain, g.session.receiverChains,
          g.session.previousCounter, maxForwardJumps⟩ hno
      rw [hrat] at hcmk; exact hcmk

theorem tryDecryptFromRecord_stepped_props (P : Params Bytes PQC)
    (g : GhostState Bytes) (msg : SignalMessage) (rc : BitVec 256)
    (prev : BitVec 32) (rk2 : Ratchet.RootKey) (ckR : BitVec 256) (sc' : Option SenderChain)
    (m : Bytes) (s_out : SessionState Bytes)
    (hnone : g.session.receiverChains.findIdx? (·.senderRatchetKey == msg.senderRatchetKey) = none)
    (hok : SessionState.tryDecryptFromRecord P.C P.spqr (P.expectedAddrs g.party) msg .whisper rc
      { g.session with
        previousCounter := prev
        rootKey := rk2
        receiverChains := RatchetState.evictReceiverChains
          (g.session.receiverChains ++ [⟨msg.senderRatchetKey, some ⟨ckR, 0⟩, []⟩])
        senderChain := sc' } = (.ok m, s_out)) :
    s_out.remoteIdentity = g.session.remoteIdentity ∧
    s_out.localIdentity = g.session.localIdentity ∧
    s_out.receiverChains.length =
      (RatchetState.evictReceiverChains
        (g.session.receiverChains ++ [⟨msg.senderRatchetKey, some ⟨ckR, 0⟩, []⟩])).length ∧
    (∀ pk, NoKeyInChains pk g.session.receiverChains → msg.senderRatchetKey ≠ pk →
      NoKeyInChains pk s_out.receiverChains) := by
  set sess' : SessionState Bytes :=
    { g.session with
      previousCounter := prev, rootKey := rk2
      receiverChains := RatchetState.evictReceiverChains
        (g.session.receiverChains ++ [⟨msg.senderRatchetKey, some ⟨ckR, 0⟩, []⟩])
      senderChain := sc' }
  obtain ⟨_, _, r', _, hrat, hrem, hloc, hrc, _⟩ :=
    tryDecryptFromRecord_ok_elim P sess' g.party msg rc m s_out hok
  set r_stepped : RatchetState :=
    ⟨rk2, sc', sess'.receiverChains, prev, maxForwardJumps⟩
  have hens : Mut.exec (RatchetState.ensureReceiverChain P.C msg.senderRatchetKey rc)
      r_stepped = (.ok ⟨ckR, 0⟩, r_stepped) :=
    exec_ensureReceiverChain_evict_append P.C
      ⟨rk2, sc', g.session.receiverChains, prev, maxForwardJumps⟩
      msg.senderRatchetKey ⟨ckR, 0⟩ rc hnone
  unfold ratchetDecryptStep at hrat
  rw [Mut_exec_bind, hens] at hrat; dsimp only [] at hrat
  have hcmk_len := consumeMessageKey_length P.C.F msg.senderRatchetKey ⟨ckR, 0⟩
    msg.counter .whisper r_stepped
  rw [hrat] at hcmk_len
  refine ⟨hrem, hloc, (congrArg List.length hrc).trans hcmk_len, fun pk hno hne => ?_⟩
  rw [hrc]
  have hcmk_no := consumeMessageKey_noKeyInChains P.C.F pk msg.senderRatchetKey ⟨ckR, 0⟩
    msg.counter .whisper r_stepped
    (noKeyInChains_evict_append pk msg.senderRatchetKey g.session.receiverChains
      (some ⟨ckR, 0⟩) [] hno hne)
  rw [hrat] at hcmk_no; exact hcmk_no

/-! ## Lazy-table pre-sampling for `runHop2` -/

abbrev Hop2State (Pt : Type) (ℓ : ℕ) : Type :=
  SM.GameState (GhostState Bytes) (CBC.Plain ℓ) Bytes × Hop2Aux Pt

@[expose] def withLazy {ℓ : ℕ} (l : List ((ℕ × Pt) × BitVec 256)) (st : Hop2State Pt ℓ) : Hop2State Pt ℓ :=
  (st.1, { st.2 with lazy := l })

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
@[simp]
theorem withLazy_withLazy {ℓ : ℕ} (l₁ l₂ : List ((ℕ × Pt) × BitVec 256)) (st : Hop2State Pt ℓ) :
    withLazy l₁ (withLazy l₂ st) = withLazy l₁ st := rfl

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
@[simp]
theorem withLazy_self {ℓ : ℕ} (st : Hop2State Pt ℓ) :
    withLazy st.2.lazy st = st := rfl

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
@[simp] theorem stateT_lift_run_hop2 {ℓ : ℕ} {α : Type}
    (m : Hop2Comp Pt α) (st : Hop2State Pt ℓ) :
    (StateT.lift m : Hop2M Pt ℓ α).run st = (do let a ← m; return (a, st)) := rfl

@[expose] def hop2LazyKey {ℓ : ℕ} (P : Params Bytes PQC) (Dh : DHFun (BitVec 256) Pt)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (h : Hop2Hyb Pt)
    (g : GhostState Bytes) (c : Bytes) (st : Hop2State Pt ℓ) :
    Option ((ℕ × Pt) × SignalMessage × SenderChain) :=
  match SignalMessage.tryFrom P.codec c with
  | .error _ => none
  | .ok msg =>
    match st.2.idx g.party with
    | none => none
    | some t =>
      if (g.session.receiverChains.findIdx? (·.senderRatchetKey == msg.senderRatchetKey)).isNone
          then
        match decT msg.senderRatchetKey with
        | none => none
        | some T =>
          if T = 0 ∨ encT T ≠ msg.senderRatchetKey then none
          else
            match g.session.senderChain with
            | none => none
            | some sc =>
              let Q := Dh.dh (st.2.coins g.party) T
              if Q = 0 then none
              else if t ≤ h.k then
                match st.2.made.lookup (t, Q) with
                | some _ => none
                | none => some ((t, Q), msg, sc)
              else none
      else none

omit [SampleableType Pt] in
@[simp]
theorem hop2LazyKey_withLazy {ℓ : ℕ} (P : Params Bytes PQC) (Dh : DHFun (BitVec 256) Pt)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (h : Hop2Hyb Pt)
    (g : GhostState Bytes) (c : Bytes) (l : List ((ℕ × Pt) × BitVec 256)) (st : Hop2State Pt ℓ) :
    hop2LazyKey P Dh encT decT h g c (withLazy l st) = hop2LazyKey P Dh encT decT h g c st := rfl

omit [SampleableType Pt] in
theorem hop2Recv_run_of_hop2LazyKey_some {ℓ : ℕ} (P : Params Bytes PQC)
    (Dh : DHFun (BitVec 256) Pt) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (h : Hop2Hyb Pt) (g : GhostState Bytes) (c : Bytes) (rc : BitVec 256)
    (l : List ((ℕ × Pt) × BitVec 256)) (st : Hop2State Pt ℓ)
    (tq : ℕ × Pt) (msg : SignalMessage) (sc : SenderChain)
    (hkey : hop2LazyKey P Dh encT decT h g c st = some (tq, msg, sc)) :
    (hop2Recv (ℓ := ℓ) P Dh encT decT h g c rc).run (withLazy l st) =
      (fun r => (hop2OffChainOut P ℓ g msg sc rc r.1, r.2)) <$>
        (hop2Lazy tq.1 tq.2).run (withLazy l st) := by
  unfold hop2LazyKey at hkey
  cases htry : SignalMessage.tryFrom P.codec c with
  | error _ => simp [htry] at hkey
  | ok msg' =>
    rw [htry] at hkey; dsimp only [] at hkey
    cases hidx : st.2.idx g.party with
    | none => simp [hidx] at hkey
    | some t =>
      rw [hidx] at hkey; dsimp only [] at hkey
      by_cases hfind :
          (g.session.receiverChains.findIdx? (·.senderRatchetKey == msg'.senderRatchetKey)).isNone = true
      · simp only [hfind, ↓reduceIte] at hkey
        cases hdec : decT msg'.senderRatchetKey with
        | none => simp [hdec] at hkey
        | some T =>
          rw [hdec] at hkey; dsimp only [] at hkey
          by_cases hT : T = 0 ∨ encT T ≠ msg'.senderRatchetKey
          · simp [hT] at hkey
          · simp only [hT, ↓reduceIte] at hkey
            cases hsc : g.session.senderChain with
            | none => simp [hsc] at hkey
            | some sc' =>
              rw [hsc] at hkey; dsimp only [] at hkey
              by_cases hQ0 : Dh.dh (st.2.coins g.party) T = 0
              · simp [hQ0] at hkey
              · simp only [hQ0, ↓reduceIte] at hkey
                by_cases htle : t ≤ h.k
                · simp only [htle, ↓reduceIte] at hkey
                  cases hmade : st.2.made.lookup (t, Dh.dh (st.2.coins g.party) T) with
                  | some _ => simp [hmade] at hkey
                  | none =>
                    rw [hmade] at hkey; injection hkey with ht
                    rcases Prod.mk.inj ht with ⟨rfl, hr⟩; rcases Prod.mk.inj hr with ⟨rfl, rfl⟩
                    have hi' : (withLazy l st).2.idx g.party = some t := hidx
                    have hc' : (withLazy l st).2.coins g.party = st.2.coins g.party := rfl
                    have hm' : (withLazy l st).2.made.lookup (t, Dh.dh (st.2.coins g.party) T) = none := hmade
                    unfold hop2Recv hop2DH hop2RecvHalf hop2SendHalf hop2OffChainOut
                    simp only [htry, StateT.run_bind, StateT.run_get, StateT.run_pure,
                      stateT_lift_run_hop2, hi', hfind, ↓reduceIte, hdec, hT, hsc, hc', hQ0,
                      htle, hm', map_eq_bind_pure_comp, bind_assoc, pure_bind]
                    refine bind_congr fun r => ?_
                    dsimp only [Function.comp_apply]
                    cases rootCreateChain P.C (Ratchet.rootExpand P.C.F (keyToBytes32 r.1)).1
                        msg'.senderRatchetKey (KeyPair.generate P.C rc).privateKey with
                    | error _ => simp [StateT.run_pure]
                    | ok p2 =>
                      rcases p2 with ⟨rk2, ck2⟩; simp only [pure_bind]
                      rcases SessionState.tryDecryptFromRecord P.C P.spqr (P.expectedAddrs g.party)
                        msg' .whisper rc _ with ⟨r_tr, _⟩
                      cases r_tr <;> simp [StateT.run_pure]
                · simp [htle] at hkey
      · simp [hfind] at hkey

omit [SampleableType Pt] in
theorem hop2Recv_run_of_hop2LazyKey_none {ℓ : ℕ} (P : Params Bytes PQC)
    (Dh : DHFun (BitVec 256) Pt) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (h : Hop2Hyb Pt) (g : GhostState Bytes) (c : Bytes) (rc : BitVec 256)
    (l : List ((ℕ × Pt) × BitVec 256)) (st : Hop2State Pt ℓ)
    (hkey : hop2LazyKey P Dh encT decT h g c st = none) :
    (hop2Recv (ℓ := ℓ) P Dh encT decT h g c rc).run (withLazy l st) =
      (fun r => (r.1, withLazy l st)) <$>
        (hop2Recv (ℓ := ℓ) P Dh encT decT h g c rc).run (withLazy [] st) := by
  unfold hop2LazyKey at hkey; unfold hop2Recv hop2DH hop2RecvHalf
  cases htry : SignalMessage.tryFrom P.codec c with
  | error _ => simp [StateT.run_pure]
  | ok msg =>
    rw [htry] at hkey; dsimp only [] at hkey ⊢
    simp only [StateT.run_bind, StateT.run_get, pure_bind, withLazy]
    cases hidx : st.2.idx g.party with
    | none => simp [StateT.run_pure]
    | some t =>
      rw [hidx] at hkey; dsimp only [] at hkey ⊢
      by_cases hfind :
          (g.session.receiverChains.findIdx? (·.senderRatchetKey == msg.senderRatchetKey)).isNone = true
      · simp only [hfind, ↓reduceIte] at hkey ⊢
        cases hdec : decT msg.senderRatchetKey with
        | none => simp [StateT.run_pure]
        | some T =>
          rw [hdec] at hkey; dsimp only [] at hkey ⊢
          by_cases hT : T = 0 ∨ encT T ≠ msg.senderRatchetKey
          · simp [hT, StateT.run_pure]
          · simp only [hT, ↓reduceIte] at hkey ⊢
            cases hsc : g.session.senderChain with
            | none => simp [StateT.run_pure]
            | some sc =>
              rw [hsc] at hkey; dsimp only [] at hkey ⊢
              by_cases hQ0 : Dh.dh (st.2.coins g.party) T = 0
              · simp [hQ0, StateT.run_pure]
              · simp only [hQ0, ↓reduceIte] at hkey ⊢
                by_cases htle : t ≤ h.k
                · simp only [htle, ↓reduceIte, StateT.run_bind, StateT.run_get, pure_bind] at hkey ⊢
                  cases hmade : st.2.made.lookup (t, Dh.dh (st.2.coins g.party) T) with
                  | none => simp [hmade] at hkey
                  | some ck =>
                    simp only [StateT.run_bind, StateT.run_pure, stateT_lift_run_hop2,
                      map_eq_bind_pure_comp, bind_assoc, pure_bind]
                    exact bind_congr fun r2 => by
                      rcases r2 with _ | ⟨_, _, _, _⟩
                      · simp [StateT.run_pure]
                      · dsimp only []
                        rcases SessionState.tryDecryptFromRecord P.C P.spqr (P.expectedAddrs g.party)
                          msg .whisper rc _ with ⟨_ | _, _⟩ <;> simp [StateT.run_pure]
                · simp only [htle, ↓reduceIte, StateT.run_bind,
                    stateT_lift_run_hop2, map_eq_bind_pure_comp, bind_assoc, pure_bind]
                  exact bind_congr fun _ => bind_congr fun r2 => by
                    rcases r2 with _ | ⟨_, _, _, _⟩
                    · simp [StateT.run_pure]
                    · dsimp only []
                      rcases SessionState.tryDecryptFromRecord P.C P.spqr (P.expectedAddrs g.party)
                        msg .whisper rc _ with ⟨_ | _, _⟩ <;> simp [StateT.run_pure]
      · simp [hfind, StateT.run_pure]

@[expose] def hop2DeliverPost {ℓ : ℕ} (P : Params Bytes PQC) (s : BitVec 256)
    (Q : Party) (c : Bytes) (g₀ : GhostState Bytes) (r : SM.Record (CBC.Plain ℓ) Bytes)
    (o : Hop2Out Pt ℓ) (st2 : Hop2State Pt ℓ) :
    Option (SM.RecvResult (CBC.Plain ℓ)) × Hop2State Pt ℓ :=
  match o with
  | none => (some .rejected, st2)
  | some ((st', t', i', m'), u) =>
    (some (.accepted t' i' (if st2.1.chall.contains r.pos then none else some m')),
      (st2.1.accept Q st' r.pos,
        { hop2Commit st2.2 Q u with bad := st2.2.bad || hop2BadAt P s g₀ c }))

@[expose] def hop2InjectPost {ℓ : ℕ} (P : Params Bytes PQC) (qep : ℕ) (s : BitVec 256)
    (Q : Party) (c : Bytes) (g₀ : GhostState Bytes)
    (o : Hop2Out Pt ℓ) (st2 : Hop2State Pt ℓ) :
    Option (SM.RecvResult (CBC.Plain ℓ)) × Hop2State Pt ℓ :=
  match o with
  | none => (some .rejected, st2)
  | some ((st', t', i', m'), u) =>
    let aux := { st2.2 with bad := st2.2.bad || hop2BadAt P s g₀ c }
    if qep + 1 < t' then
      (some .rejected, (st2.1, aux))
    else
      let pos : SM.Pos := ⟨Q.other, t', i'⟩
      if st2.1.trivial 3 pos then
        (some (.accepted t' i' (some m')), (st2.1.accept Q st' pos, hop2Commit aux Q u))
      else
        (some .rejected, ({ st2.1 with win := true }, aux))

structure IsHop2Post {ℓ : ℕ} (P : Params Bytes PQC) (s : BitVec 256)
    (Q : Party) (c : Bytes) (g₀ : GhostState Bytes)
    (post : Hop2Out Pt ℓ → Hop2State Pt ℓ →
        Option (SM.RecvResult (CBC.Plain ℓ)) × Hop2State Pt ℓ) : Prop where
  on_none : ∀ st2, post none st2 = (some .rejected, st2)
  withLazy_comm : ∀ l o st2, post o (withLazy l st2) = ((post o st2).1, withLazy l (post o st2).2)
  on_some : ∀ st' t' i' m' u st2,
    let st_next := (post (some ((st', t', i', m'), u)) st2).2
    st_next.2.bad = (st2.2.bad || hop2BadAt P s g₀ c) ∧
    st_next.2.lazy = st2.2.lazy ∧
    ((st_next.1.st = st2.1.st ∧ st_next.2.idx = st2.2.idx ∧
      st_next.2.coins = st2.2.coins ∧ st_next.2.made = st2.2.made) ∨
     (st_next.1.st = Function.update st2.1.st Q st' ∧
      st_next.2.idx = (hop2Commit st2.2 Q u).idx ∧
      st_next.2.coins = (hop2Commit st2.2 Q u).coins ∧
      st_next.2.made = (hop2Commit st2.2 Q u).made))

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem hop2DeliverPost_isHop2Post {ℓ : ℕ} (P : Params Bytes PQC) (s : BitVec 256)
    (Q : Party) (c : Bytes) (g₀ : GhostState Bytes) (r : SM.Record (CBC.Plain ℓ) Bytes) :
    IsHop2Post (Pt := Pt) P s Q c g₀ (hop2DeliverPost P s Q c g₀ r) where
  on_none _ := rfl
  withLazy_comm _ o _ := by rcases o with _ | ⟨⟨_, _, _, _⟩, u⟩; rfl; cases u <;> rfl
  on_some _ _ _ _ u _ := ⟨rfl, by cases u <;> rfl, Or.inr ⟨rfl, rfl, rfl, rfl⟩⟩

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem hop2InjectPost_isHop2Post {ℓ : ℕ} (P : Params Bytes PQC) (qep : ℕ) (s : BitVec 256)
    (Q : Party) (c : Bytes) (g₀ : GhostState Bytes) :
    IsHop2Post (Pt := Pt) P s Q c g₀ (hop2InjectPost (Pt := Pt) (ℓ := ℓ) P qep s Q c g₀) where
  on_none _ := rfl
  withLazy_comm _ o _ := by
    rcases o with _ | ⟨⟨_, _, _, _⟩, u⟩
    · rfl
    · dsimp only [hop2InjectPost, withLazy]; split_ifs <;> first | rfl | (cases u <;> rfl)
  on_some _ _ _ _ u _ := by
    dsimp only [hop2InjectPost]
    split_ifs
    · exact ⟨rfl, rfl, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩
    · refine ⟨?_, ?_, Or.inr ⟨rfl, ?_, ?_, ?_⟩⟩ <;> (cases u <;> rfl)
    · exact ⟨rfl, rfl, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
@[simp] theorem hop2Lift_run {ℓ : ℕ} {α : Type}
    (m : StateT (SM.GameState (GhostState Bytes) (CBC.Plain ℓ) Bytes) ProbComp α)
    (st : Hop2State Pt ℓ) :
    (hop2Lift m).run st =
      (do
        let r ← (liftM (m.run st.1) :
          Hop2Comp Pt (α × SM.GameState (GhostState Bytes) (CBC.Plain ℓ) Bytes))
        return (r.1, (r.2, st.2))) := rfl

omit [SampleableType Pt] in
theorem hop2Deliver_run_eq_post {ℓ : ℕ} (P : Params Bytes PQC) (Dh : DHFun (BitVec 256) Pt)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (s : BitVec 256) (h : Hop2Hyb Pt)
    (Q : Party) (c : Bytes) (st : Hop2State Pt ℓ) (r : SM.Record (CBC.Plain ℓ) Bytes)
    (hwin : st.1.win = false) (hin : st.1.inTransit Q.other c = some r) :
    (hop2Deliver P Dh encT decT s h (Q, c)).run st =
      (do
        let rc ← hop2Unif (Pt := Pt)
        let res ← (hop2Recv P Dh encT decT h (st.1.st Q) c rc).run st
        return hop2DeliverPost P s Q c (st.1.st Q) r res.1 res.2) := by
  unfold hop2Deliver hop2DeliverPost
  simp only [StateT.run_bind, StateT.run_get, pure_bind, hwin, Bool.false_eq_true, ↓reduceIte,
    hin, stateT_lift_run_hop2, bind_assoc]
  refine bind_congr fun _ => bind_congr fun ⟨o, _⟩ => ?_
  rcases o with _ | ⟨⟨_, _, _, _⟩, _⟩ <;> rfl

omit [SampleableType Pt] in
theorem hop2Inject_run_eq_post {ℓ : ℕ} (P : Params Bytes PQC) (Dh : DHFun (BitVec 256) Pt)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (qep : ℕ) (s : BitVec 256)
    (h : Hop2Hyb Pt) (Q : Party) (c : Bytes) (st : Hop2State Pt ℓ)
    (hguard : (st.1.win || (st.1.inTransit Q.other c).isSome || !(st.1.safeInj 3) ||
      !(ratchetKeyAdmissible protoSignalCodec decT encT c)) = false) :
    (hop2Inject P Dh encT decT qep s h (Q, c)).run st =
      (do
        let rc ← hop2Unif (Pt := Pt)
        let res ← (hop2Recv P Dh encT decT h (st.1.st Q) c rc).run st
        return hop2InjectPost P qep s Q c (st.1.st Q) res.1 res.2) := by
  unfold hop2Inject hop2InjectPost
  simp only [StateT.run_bind, StateT.run_get, pure_bind, hguard, Bool.false_eq_true, ↓reduceIte,
    stateT_lift_run_hop2, bind_assoc]
  refine bind_congr fun _ => bind_congr fun ⟨o, _⟩ => ?_
  rcases o with _ | ⟨⟨_, _, _, _⟩, _⟩
  · rfl
  · simp only [StateT.run_bind, StateT.run_get, pure_bind]
    split_ifs <;> simp [StateT.run_set]

omit [SampleableType Pt] in
theorem hop2RecvWithPost_withLazy {ℓ : ℕ} (P : Params Bytes PQC) (Dh : DHFun (BitVec 256) Pt)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (s : BitVec 256)
    (h : Hop2Hyb Pt) (Q : Party) (c : Bytes) (g₀ : GhostState Bytes)
    (post : Hop2Out Pt ℓ → Hop2State Pt ℓ → Option (SM.RecvResult (CBC.Plain ℓ)) × Hop2State Pt ℓ)
    (hpost : IsHop2Post P s Q c g₀ post)
    (rc : BitVec 256) (l : List ((ℕ × Pt) × BitVec 256)) (st : Hop2State Pt ℓ) :
    (do
      let res ← (hop2Recv P Dh encT decT h g₀ c rc).run (withLazy l st)
      return post res.1 res.2) =
    match hop2LazyKey P Dh encT decT h g₀ c st with
    | none =>
      (fun r => ( (post r.1 st).1, withLazy l (post r.1 st).2 )) <$>
        (hop2Recv P Dh encT decT h g₀ c rc).run (withLazy [] st)
    | some (tq, msg, sc) =>
      match l.lookup tq with
      | some u =>
        pure ((post (hop2OffChainOut P ℓ g₀ msg sc rc u) st).1,
          withLazy l (post (hop2OffChainOut P ℓ g₀ msg sc rc u) st).2)
      | none =>
        (fun u => ((post (hop2OffChainOut P ℓ g₀ msg sc rc u) st).1,
          withLazy ((tq, u) :: l) (post (hop2OffChainOut P ℓ g₀ msg sc rc u) st).2)) <$>
          hop2Unif (Pt := Pt) := by
  cases hkey : hop2LazyKey P Dh encT decT h g₀ c st with
  | none =>
    rw [hop2Recv_run_of_hop2LazyKey_none P Dh encT decT h g₀ c rc l st hkey]
    simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply,
      hpost.withLazy_comm l]
    rfl
  | some val =>
    rcases val with ⟨tq, msg, sc⟩
    rw [hop2Recv_run_of_hop2LazyKey_some P Dh encT decT h g₀ c rc l st tq msg sc hkey]
    unfold hop2Lazy
    have hl : (withLazy l st).2.lazy = l := rfl
    simp only [hl, Prod.mk.eta, map_eq_bind_pure_comp, StateT.run_bind, StateT.run_get, pure_bind]
    cases l.lookup tq with
    | some u =>
      simp only [StateT.run_pure, Function.comp_apply, pure_bind, hpost.withLazy_comm l]
    | none =>
      simp only [stateT_lift_run_hop2, StateT.run_bind, StateT.run_set, StateT.run_pure,
        Function.comp_apply, bind_assoc, pure_bind]
      refine bind_congr fun u => ?_
      simpa only [withLazy, Function.comp_apply] using
        congrArg pure (hpost.withLazy_comm ((tq, u) :: l) (hop2OffChainOut P ℓ g₀ msg sc rc u) st)

omit [SampleableType Pt] in
theorem hop2Deliver_run_withLazy {ℓ : ℕ} (P : Params Bytes PQC) (Dh : DHFun (BitVec 256) Pt)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (s : BitVec 256) (h : Hop2Hyb Pt)
    (Q : Party) (c : Bytes) (l : List ((ℕ × Pt) × BitVec 256)) (st : Hop2State Pt ℓ)
    (r : SM.Record (CBC.Plain ℓ) Bytes)
    (hwin : st.1.win = false) (hin : st.1.inTransit Q.other c = some r) :
    (hop2Deliver P Dh encT decT s h (Q, c)).run (withLazy l st) =
      (do
        let rc ← hop2Unif (Pt := Pt)
        match hop2LazyKey P Dh encT decT h (st.1.st Q) c st with
        | none =>
          (fun res => ((hop2DeliverPost P s Q c (st.1.st Q) r res.1 st).1,
            withLazy l (hop2DeliverPost P s Q c (st.1.st Q) r res.1 st).2)) <$>
            (hop2Recv P Dh encT decT h (st.1.st Q) c rc).run (withLazy [] st)
        | some (tq, msg, sc) =>
          match l.lookup tq with
          | some u =>
            pure ((hop2DeliverPost P s Q c (st.1.st Q) r (hop2OffChainOut P ℓ (st.1.st Q) msg sc rc
                u) st).1,
              withLazy l (hop2DeliverPost P s Q c (st.1.st Q) r (hop2OffChainOut P ℓ (st.1.st Q) msg
                  sc rc u) st).2)
          | none =>
            (fun u => ((hop2DeliverPost P s Q c (st.1.st Q) r (hop2OffChainOut P ℓ (st.1.st Q) msg
                sc rc u) st).1,
              withLazy ((tq, u) :: l)
                (hop2DeliverPost P s Q c (st.1.st Q) r (hop2OffChainOut P ℓ (st.1.st Q) msg sc rc u)
                    st).2)) <$>
              hop2Unif (Pt := Pt)) := by
  rw [hop2Deliver_run_eq_post P Dh encT decT s h Q c (withLazy l st) r hwin hin]
  exact bind_congr fun rc => hop2RecvWithPost_withLazy P Dh encT decT s h Q c (st.1.st Q) _
    (hop2DeliverPost_isHop2Post P s Q c (st.1.st Q) r) rc l st

omit [SampleableType Pt] in
theorem hop2Inject_run_withLazy {ℓ : ℕ} (P : Params Bytes PQC) (Dh : DHFun (BitVec 256) Pt)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (qep : ℕ) (s : BitVec 256)
    (h : Hop2Hyb Pt) (Q : Party) (c : Bytes)
    (l : List ((ℕ × Pt) × BitVec 256)) (st : Hop2State Pt ℓ)
    (hguard : (st.1.win || (st.1.inTransit Q.other c).isSome || !(st.1.safeInj 3) ||
      !(ratchetKeyAdmissible protoSignalCodec decT encT c)) = false) :
    (hop2Inject P Dh encT decT qep s h (Q, c)).run (withLazy l st) =
      (do
        let rc ← hop2Unif (Pt := Pt)
        match hop2LazyKey P Dh encT decT h (st.1.st Q) c st with
        | none =>
          (fun res => ((hop2InjectPost P qep s Q c (st.1.st Q) res.1 st).1,
            withLazy l (hop2InjectPost P qep s Q c (st.1.st Q) res.1 st).2)) <$>
            (hop2Recv P Dh encT decT h (st.1.st Q) c rc).run (withLazy [] st)
        | some (tq, msg, sc) =>
          match l.lookup tq with
          | some u =>
            pure ((hop2InjectPost P qep s Q c (st.1.st Q) (hop2OffChainOut P ℓ (st.1.st Q) msg sc rc
                u) st).1,
              withLazy l (hop2InjectPost P qep s Q c (st.1.st Q) (hop2OffChainOut P ℓ (st.1.st Q)
                  msg sc rc u) st).2)
          | none =>
            (fun u => ((hop2InjectPost P qep s Q c (st.1.st Q) (hop2OffChainOut P ℓ (st.1.st Q) msg
                sc rc u) st).1,
              withLazy ((tq, u) :: l)
                (hop2InjectPost P qep s Q c (st.1.st Q) (hop2OffChainOut P ℓ (st.1.st Q) msg sc rc
                    u) st).2)) <$>
              hop2Unif (Pt := Pt)) := by
  rw [hop2Inject_run_eq_post P Dh encT decT qep s h Q c (withLazy l st) hguard]
  exact bind_congr fun rc => hop2RecvWithPost_withLazy P Dh encT decT s h Q c (st.1.st Q) _
    (hop2InjectPost_isHop2Post (Pt := Pt) (ℓ := ℓ) P qep s Q c (st.1.st Q)) rc l st

omit [Zero Pt] [SampleableType Pt] in
@[simp] theorem simulateQ_lazyImpl_liftM {α : Type} (oa : ProbComp α) :
    simulateQ (lazyImpl (Pt := Pt))
      (liftM oa : OracleComp (unifSpec + prfSpec Pt (BitVec 256)) α) =
      (StateT.lift oa : StateT (List (Pt × BitVec 256)) ProbComp α) := by
  simp [lazyImpl, QueryImpl.simulateQ_add_liftM_left]
  rfl

@[simp] theorem stateT_lift_probComp_run {S α : Type} (oa : ProbComp α) (s : S) :
    (StateT.lift oa : StateT S ProbComp α).run s = (do let a ← oa; return (a, s)) := rfl

/-- Runs `oa` in `hop2Impl` under `lazyImpl` from `(st, tbl)`, returning `st'.2.bad`. -/
@[expose] def runHop2 {ℓ : ℕ} {β : Type}
    (P : Params Bytes PQC) (Dh : DHFun (BitVec 256) Pt)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (qep : ℕ) (s : BitVec 256)
    (h : Hop2Hyb Pt)
    (oa : OracleComp (unifSpec + SM.spec (GhostState Bytes) (CBC.Plain ℓ) PQC Bytes) β)
    (st : Hop2State Pt ℓ) (tbl : List (Pt × BitVec 256)) : ProbComp Bool :=
  (simulateQ (lazyImpl (Pt := Pt)) (do
    let (_, st') ← (simulateQ (hop2Impl P Dh encT decT qep s h) oa).run st
    return st'.2.bad)).run' tbl

omit [SampleableType Pt] in
@[simp] theorem runHop2_pure {ℓ : ℕ} {β : Type}
    (P : Params Bytes PQC) (Dh : DHFun (BitVec 256) Pt)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (qep : ℕ) (s : BitVec 256)
    (h : Hop2Hyb Pt) (a : β) (st : Hop2State Pt ℓ) (tbl : List (Pt × BitVec 256)) :
    runHop2 P Dh encT decT qep s h (pure a) st tbl = pure st.2.bad := rfl

omit [SampleableType Pt] in
theorem runHop2_bind_query {ℓ : ℕ} {β : Type}
    (P : Params Bytes PQC) (Dh : DHFun (BitVec 256) Pt)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (qep : ℕ) (s : BitVec 256)
    (h : Hop2Hyb Pt)
    (t : (unifSpec + SM.spec (GhostState Bytes) (CBC.Plain ℓ) PQC Bytes).Domain)
    (k : (unifSpec + SM.spec (GhostState Bytes) (CBC.Plain ℓ) PQC Bytes).Range t →
      OracleComp (unifSpec + SM.spec (GhostState Bytes) (CBC.Plain ℓ) PQC Bytes) β)
    (st : Hop2State Pt ℓ) (tbl : List (Pt × BitVec 256)) :
    runHop2 P Dh encT decT qep s h
      (liftM (OracleSpec.query (spec := unifSpec +
          SM.spec (GhostState Bytes) (CBC.Plain ℓ) PQC Bytes) t) >>= k)
      st tbl =
      (do
        let z ← (simulateQ (lazyImpl (Pt :=
            Pt)) ((hop2Impl P Dh encT decT qep s h t).run st)).run tbl
        runHop2 P Dh encT decT qep s h (k z.1.1) z.1.2 z.2) := by
  unfold runHop2
  simp only [StateT.run'_eq, simulateQ_bind, simulateQ_pure, simulateQ_query,
    OracleQuery.input_query, OracleQuery.cont_query, StateT.run_bind, StateT.run_pure,
    map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
  rfl

end Hop2Coupling
end CryptoVerification.E2E.SpkHop1
