/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.SR.ModelW -- proof-setup: allow-public-import

/-!
# Inversion of `SessionState.tryDecryptFromRecordW` into three ratchet branches

Inverts a successful whole-message AES session decryption (`tryDecryptFromRecordW`) into version,
remote-identity, SPQR, MAC, and AES-decrypt conditions together with the exclusive ratchet branch
(`DecryptOkBranch`) via `decryptW_ok_branch`.
-/

public section

set_option autoImplicit false

namespace Proofs.libsignal.RngG.R3

open CryptoGames CryptoGames.LibsignalSession CryptoGames.LibsignalSessionApi
open Proofs.libsignal.SR
open CryptoGames.HKDF (Salt)
open CryptoGames.LibsignalSession (maxForwardJumps)

/-! ## `Mut.exec` lemmas -/

@[local simp] private theorem exec_bind {σ α β : Type} (m : Mut σ α) (k : α → Mut σ β) (s : σ) :
    Mut.exec (m >>= k) s =
      match Mut.exec m s with
      | (.error e, s') => (.error e, s')
      | (.ok a, s') => Mut.exec (k a) s' := by
  unfold Mut.exec
  simp only [ExceptT.run, StateT.run, bind, ExceptT.bind, ExceptT.mk, StateT.bind, ExceptT.bindCont]
  rcases m s with ⟨_ | _, _⟩ <;> rfl

@[local simp] private theorem exec_pure {σ α : Type} (a : α) (s : σ) :
    Mut.exec (pure a : Mut σ α) s = (.ok a, s) := rfl
@[local simp] private theorem exec_get {σ : Type} (s : σ) :
    Mut.exec (get : Mut σ σ) s = (.ok s, s) := rfl
@[local simp] private theorem exec_set {σ : Type} (s' s : σ) :
    Mut.exec (set s' : Mut σ PUnit) s = (.ok (), s') := rfl
@[local simp] private theorem exec_modify {σ : Type} (f : σ → σ) (s : σ) :
    Mut.exec (modify f : Mut σ PUnit) s = (.ok ⟨⟩, f s) := rfl
@[local simp] private theorem exec_modifyGet {σ α : Type} (f : σ → α × σ) (s : σ) :
    Mut.exec (modifyGet f : Mut σ α) s = (.ok (f s).1, (f s).2) := rfl
@[local simp] private theorem exec_throw {σ α : Type} (e : SignalProtocolError) (s : σ) :
    Mut.exec (throw e : Mut σ α) s = (.error e, s) := rfl
@[local simp] private theorem exec_liftE {σ α : Type} (r : Except SignalProtocolError α) (s : σ) :
    Mut.exec (liftE r : Mut σ α) s = (r, s) := by cases r <;> rfl

@[local simp] private theorem exec_onRatchet {PQ α : Type} (m : Mut RatchetState α)
    (tr : TripleRatchet PQ) :
    Mut.exec (TripleRatchet.onRatchet m) tr =
      ((Mut.exec m tr.ratchet).1, { tr with ratchet := (Mut.exec m tr.ratchet).2 }) := by
  unfold TripleRatchet.onRatchet zoom; simp

private theorem exec_bind_ok_inv {σ α β : Type} {m : Mut σ α} {k : α → Mut σ β}
    {s s2 : σ} {b : β} (h : Mut.exec (m >>= k) s = (.ok b, s2)) :
    ∃ a s1, Mut.exec m s = (.ok a, s1) ∧ Mut.exec (k a) s1 = (.ok b, s2) := by
  rw [exec_bind] at h
  rcases hm : Mut.exec m s with ⟨_ | a, s1⟩ <;> rw [hm] at h
  · cases h
  · exact ⟨a, s1, rfl, h⟩

/-! ## Session-level inversions -/

section SessionInv

variable {PQ PQC : Type} [Inhabited PQ] {C : Crypto} {W : AesW} {spqr : Spqr PQ PQC}
  {expected : Option (List (BitVec 8))} {msg : SignalMessage} {msgType : MessageType}
  {coins : BitVec 256} {st st' : SessionState PQ} {ptext : List (BitVec 8)}

theorem tryDecryptFromRecordW_ok_inv
    (hok : SessionState.tryDecryptFromRecordW C W spqr expected msg msgType coins st = (.ok ptext, st')) :
    st.version.toNat = msg.messageVersion.toNat ∧
    Mut.exec (SessionState.tryDecryptWithStateW C W spqr expected msg msgType coins) st = (.ok ptext, st') := by
  unfold SessionState.tryDecryptFromRecordW at hok
  split at hok; · cases hok
  rename_i hver
  refine ⟨Classical.not_not.mp hver, ?_⟩
  rcases hexec : Mut.exec (SessionState.tryDecryptWithStateW C W spqr expected msg msgType coins) st
    with ⟨_ | pt, u⟩ <;> rw [hexec] at hok <;> cases hok; rfl

theorem tryDecryptWithStateW_ok_inv
    (hok : Mut.exec (SessionState.tryDecryptWithStateW C W spqr expected msg msgType coins) st = (.ok ptext, st')) :
    ∃ (remIk : IdentityKey) (tr_out : TripleRatchet PQ), st.remoteIdentity = some remIk ∧
      Mut.exec (TripleRatchet.decryptW C W spqr expected msg msgType coins)
        ⟨⟨st.rootKey, st.senderChain, st.receiverChains, st.previousCounter, maxForwardJumps⟩,
         st.pqRatchetState, st.localIdentity, remIk⟩ = (.ok ptext, tr_out) ∧
      st' = { st with
        rootKey := tr_out.ratchet.rootKey
        previousCounter := tr_out.ratchet.previousCounter
        senderChain := tr_out.ratchet.senderChain
        receiverChains := tr_out.ratchet.receiverChains
        pqRatchetState := tr_out.pqrState
        pendingPreKey := false } := by
  unfold SessionState.tryDecryptWithStateW TripleRatchet.fromSessionState
    SessionState.takeRatchetState SessionState.takePqRatchetState
    TripleRatchet.applyToSessionState SessionState.clearUnacknowledgedPreKeyMessage at hok
  simp only [exec_bind, exec_modifyGet, exec_get] at hok
  rcases hrem : st.remoteIdentity with _ | remIk; · simp [hrem] at hok
  simp only [hrem, exec_pure] at hok
  rcases hdec : Mut.exec (TripleRatchet.decryptW C W spqr expected msg msgType coins)
      ⟨⟨st.rootKey, st.senderChain, st.receiverChains, st.previousCounter, maxForwardJumps⟩,
       st.pqRatchetState, st.localIdentity, remIk⟩ with ⟨_ | pt, tr_out⟩
  · simp [hdec] at hok
  · simp only [hdec, exec_liftE, exec_modify, Prod.mk.injEq, Except.ok.injEq] at hok
    rcases hok with ⟨rfl, rfl⟩; exact ⟨remIk, tr_out, rfl, hdec, rfl⟩

omit [Inhabited PQ] in
theorem tripleRatchet_decryptW_ok_inv {tr0 tr_out : TripleRatchet PQ}
    (hok : Mut.exec (TripleRatchet.decryptW C W spqr expected msg msgType coins) tr0 = (.ok ptext, tr_out)) :
    ∃ (ck : ChainKey) (r1 r2 : RatchetState) (mkGen : MessageKeyGenerator) (newPqrState : PQ) (pqrKey : Salt),
      Mut.exec (RatchetState.ensureReceiverChain C msg.senderRatchetKey coins) tr0.ratchet = (.ok ck, r1) ∧
      Mut.exec (RatchetState.consumeMessageKey C.F msg.senderRatchetKey ck msg.counter msgType) r1 = (.ok mkGen, r2) ∧
      spqr.recv tr0.pqrState msg.pqRatchet = .ok (newPqrState, pqrKey) ∧
      msg.verifyMacWithAddresses C.F expected tr0.remoteIdentityKey tr0.localIdentityKey
        (mkGen.generateKeys C.F pqrKey).macKey = true ∧
      W.dec (mkGen.generateKeys C.F pqrKey).cipherKey (mkGen.generateKeys C.F pqrKey).iv msg.ciphertext = some ptext ∧
      tr_out = { tr0 with ratchet := r2, pqrState := newPqrState } := by
  unfold TripleRatchet.decryptW at hok
  obtain ⟨ck, _, hens, hok⟩ := exec_bind_ok_inv hok; rw [exec_onRatchet] at hens
  rcases h1 : Mut.exec (RatchetState.ensureReceiverChain C msg.senderRatchetKey coins) tr0.ratchet
    with ⟨_ | ck0, r1⟩ <;> rw [h1] at hens <;> cases hens
  obtain ⟨mkGen, _, hcmk, hok⟩ := exec_bind_ok_inv hok; rw [exec_onRatchet] at hcmk
  rcases h2 : Mut.exec (RatchetState.consumeMessageKey C.F msg.senderRatchetKey ck msg.counter msgType) r1
    with ⟨_ | mkg, r2⟩ <;> rw [h2] at hcmk <;> cases hcmk
  simp only [exec_bind, exec_get] at hok
  cases hpan : spqr.recvPanics tr0.pqrState msg.pqRatchet
  case true => simp [hpan] at hok
  simp only [hpan, Bool.false_eq_true, ↓reduceIte] at hok
  rcases hspqr : spqr.recv tr0.pqrState msg.pqRatchet with (_ | _) | ⟨newPqrState, pqrKey⟩
  · simp [hspqr] at hok
  · simp [hspqr] at hok
  · simp only [hspqr, exec_bind, exec_pure] at hok
    cases hmac : msg.verifyMacWithAddresses C.F expected tr0.remoteIdentityKey tr0.localIdentityKey
        (mkGen.generateKeys C.F pqrKey).macKey
    case false => simp [hmac] at hok
    simp only [hmac, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
    rcases hdec : W.dec (mkGen.generateKeys C.F pqrKey).cipherKey
        (mkGen.generateKeys C.F pqrKey).iv msg.ciphertext with _ | pt
    · simp [hdec] at hok
    · simp only [hdec, exec_bind, exec_modify, exec_pure, Prod.mk.injEq, Except.ok.injEq] at hok
      rcases hok with ⟨rfl, rfl⟩
      exact ⟨ck, r1, r2, mkGen, newPqrState, pqrKey, rfl, h2, rfl, hmac, hdec, rfl⟩

end SessionInv

/-! ## Ratchet-level inversions -/

section RatchetInv

variable {C : Crypto} {their : PublicKey} {coins : BitVec 256} {r0 r1 : RatchetState} {ck : ChainKey}

theorem ensureReceiverChain_ok_inv
    (hok : Mut.exec (RatchetState.ensureReceiverChain C their coins) r0 = (.ok ck, r1)) :
    (r0.findReceiverChainKey their = .ok (some ck) ∧ r1 = r0) ∨
    (r0.findReceiverChainKey their = .ok none ∧
      Mut.exec (RatchetState.dhRatchetStep C their coins) r0 = (.ok ck, r1)) := by
  unfold RatchetState.ensureReceiverChain at hok
  simp only [exec_bind, exec_get, exec_liftE] at hok
  rcases hfind : r0.findReceiverChainKey their with _ | (_ | ck0)
  · simp [hfind] at hok
  · exact .inr ⟨rfl, by simpa [hfind] using hok⟩
  · simp only [hfind, exec_pure, Prod.mk.injEq, Except.ok.injEq] at hok
    rcases hok with ⟨rfl, rfl⟩; exact .inl ⟨rfl, rfl⟩

theorem dhRatchetStep_ok_inv
    (hok : Mut.exec (RatchetState.dhRatchetStep C their coins) r0 = (.ok ck, r1)) :
    ∃ (sc : SenderChain) (newRootKey finalRootKey : BitVec 256) (senderChainKey : ChainKey),
      r0.senderChain = some sc ∧
      rootCreateChain C r0.rootKey their sc.ratchetKey.privateKey = .ok (newRootKey, ck) ∧
      rootCreateChain C newRootKey their (KeyPair.generate C coins).privateKey = .ok (finalRootKey, senderChainKey) ∧
      r1 = { r0 with
        previousCounter := if sc.chainKey.index = 0 then 0 else sc.chainKey.index - 1
        rootKey := finalRootKey
        receiverChains := RatchetState.evictReceiverChains (r0.receiverChains ++ [⟨their, some ck, []⟩])
        senderChain := some ⟨KeyPair.generate C coins, senderChainKey⟩ } := by
  unfold RatchetState.dhRatchetStep RatchetState.takeRootKey at hok
  simp only [exec_bind, exec_get] at hok
  rcases hsc : r0.senderChain with _ | sc; · simp [hsc] at hok
  simp only [hsc, exec_bind, exec_modifyGet, exec_liftE] at hok
  rcases hrc1 : rootCreateChain C r0.rootKey their sc.ratchetKey.privateKey with _ | ⟨newRk, recvCk⟩
  · simp [hrc1] at hok
  simp only [hrc1] at hok
  rcases hrc2 : rootCreateChain C newRk their (KeyPair.generate C coins).privateKey with _ | ⟨finRk, sendCk⟩
  · simp [hrc2] at hok
  simp only [hrc2, exec_modify, exec_pure, Prod.mk.injEq, Except.ok.injEq] at hok
  rcases hok with ⟨rfl, rfl⟩; exact ⟨sc, newRk, finRk, sendCk, rfl, hrc1, hrc2, rfl⟩

theorem rootCreateChain_ok_index_eq_zero {rk newRk : BitVec 256} {our : PrivateKey}
    (h : rootCreateChain C rk their our = .ok (newRk, ck)) : ck.index = 0 := by
  unfold rootCreateChain CryptoGames.Ratchet.createChain at h
  split at h <;> cases h; rfl

theorem dhRatchetStep_ok_index_eq_zero
    (hok : Mut.exec (RatchetState.dhRatchetStep C their coins) r0 = (.ok ck, r1)) :
    ck.index = 0 :=
  let ⟨_, _, _, _, _, hrc1, _, _⟩ := dhRatchetStep_ok_inv hok
  rootCreateChain_ok_index_eq_zero hrc1

end RatchetInv

theorem consumeMessageKey_ok_inv {F : CryptoGames.LibsignalSession.ShaCompress} {their : PublicKey}
    {ck : ChainKey} {counter : BitVec 32} {msgType : MessageType}
    {r1 r2 : RatchetState} {mkGen : MessageKeyGenerator}
    (hok : Mut.exec (RatchetState.consumeMessageKey F their ck counter msgType) r1 = (.ok mkGen, r2)) :
    (counter < ck.index ∧ Mut.exec (RatchetState.takeSkippedKey their counter) r1 = (.ok (some mkGen), r2)) ∨
    (¬ (counter < ck.index) ∧ (counter - ck.index).toNat ≤ r1.maxForwardJumps ∧
      ∃ (ck_adv ck_next : ChainKey) (r_adv : RatchetState),
        Mut.exec (RatchetState.advanceChain F their counter (counter - ck.index).toNat ck) r1 = (.ok ck_adv, r_adv) ∧
        ck_adv.nextChainKey F = .ok ck_next ∧
        Mut.exec (RatchetState.setReceiverChainKey their ck_next) r_adv = (.ok (), r2) ∧
        mkGen = ck_adv.messageKeys F) := by
  unfold RatchetState.consumeMessageKey at hok
  by_cases hlt : counter < ck.index
  · simp only [hlt, ↓reduceIte] at hok
    obtain ⟨_ | k, r', htake, hok⟩ := exec_bind_ok_inv hok; · simp at hok
    simp only [exec_pure, Prod.mk.injEq, Except.ok.injEq] at hok
    rcases hok with ⟨rfl, rfl⟩; exact .inl ⟨hlt, htake⟩
  · simp only [hlt, ↓reduceIte, exec_bind, exec_get] at hok
    by_cases hjump : r1.maxForwardJumps < (counter - ck.index).toNat
    · simp only [hjump, ↓reduceIte] at hok; cases hok
    simp only [hjump, ↓reduceIte] at hok
    obtain ⟨ck_adv, r_adv, hadv, hok⟩ := exec_bind_ok_inv hok
    simp only [exec_bind, exec_liftE] at hok
    rcases hnext : ck_adv.nextChainKey F with _ | ck_next; · simp [hnext] at hok
    simp only [hnext] at hok
    rcases hset : Mut.exec (RatchetState.setReceiverChainKey their ck_next) r_adv with ⟨_ | _, r_set⟩
    · simp [hset] at hok
    simp only [hset, exec_pure, Prod.mk.injEq, Except.ok.injEq] at hok
    rcases hok with ⟨hmk, rfl⟩
    exact .inr ⟨hlt, Nat.not_lt.mp hjump, ck_adv, ck_next, r_adv, hadv, hnext, hset, hmk.symm⟩

/-! ## Three-branch decomposition -/

@[expose] def ratchetStateOf {PQ : Type} (st : SessionState PQ) : RatchetState :=
  ⟨st.rootKey, st.senderChain, st.receiverChains, st.previousCounter, maxForwardJumps⟩

/-- Exclusive ratchet branches of `ensureReceiverChain` followed by `consumeMessageKey` on a
successful decrypt: cached skipped key, existing receiver chain, or DH ratchet step. -/
inductive DecryptOkBranch (C : Crypto) (r0 : RatchetState) (remIk locIk : IdentityKey)
    (expected : Option (List (BitVec 8))) (msg : SignalMessage) (msgType : MessageType)
    (coins : BitVec 256) (pqrKey : Salt) (r2 : RatchetState) (mkGen : MessageKeyGenerator) : Prop where
  | skipped (ck : ChainKey) : r0.findReceiverChainKey msg.senderRatchetKey = .ok (some ck) → msg.counter < ck.index →
      Mut.exec (RatchetState.takeSkippedKey msg.senderRatchetKey msg.counter) r0 = (.ok (some mkGen), r2) →
      msg.verifyMacWithAddresses C.F expected remIk locIk (mkGen.generateKeys C.F pqrKey).macKey = true →
      DecryptOkBranch C r0 remIk locIk expected msg msgType coins pqrKey r2 mkGen
  | existing (ck ck_adv ck_next : ChainKey) (r_adv : RatchetState) :
      r0.findReceiverChainKey msg.senderRatchetKey = .ok (some ck) →
      ¬ (msg.counter < ck.index) →
      (msg.counter - ck.index).toNat ≤ r0.maxForwardJumps →
      Mut.exec (RatchetState.advanceChain C.F msg.senderRatchetKey msg.counter
        (msg.counter - ck.index).toNat ck) r0 = (.ok ck_adv, r_adv) →
      ck_adv.nextChainKey C.F = .ok ck_next →
      Mut.exec (RatchetState.setReceiverChainKey msg.senderRatchetKey ck_next) r_adv = (.ok (), r2) →
      mkGen = ck_adv.messageKeys C.F →
      msg.verifyMacWithAddresses C.F expected remIk locIk (mkGen.generateKeys C.F pqrKey).macKey = true →
      DecryptOkBranch C r0 remIk locIk expected msg msgType coins pqrKey r2 mkGen
  | ratchet (ck ck_adv ck_next : ChainKey) (r1 r_adv : RatchetState) :
      r0.findReceiverChainKey msg.senderRatchetKey = .ok none →
      Mut.exec (RatchetState.dhRatchetStep C msg.senderRatchetKey coins) r0 = (.ok ck, r1) →
      ¬ (msg.counter < ck.index) →
      (msg.counter - ck.index).toNat ≤ r1.maxForwardJumps →
      Mut.exec (RatchetState.advanceChain C.F msg.senderRatchetKey msg.counter
        (msg.counter - ck.index).toNat ck) r1 = (.ok ck_adv, r_adv) →
      ck_adv.nextChainKey C.F = .ok ck_next →
      Mut.exec (RatchetState.setReceiverChainKey msg.senderRatchetKey ck_next) r_adv = (.ok (), r2) →
      mkGen = ck_adv.messageKeys C.F →
      msg.verifyMacWithAddresses C.F expected remIk locIk (mkGen.generateKeys C.F pqrKey).macKey = true →
      DecryptOkBranch C r0 remIk locIk expected msg msgType coins pqrKey r2 mkGen

theorem decryptOkBranch_of_ensure_consume {C : Crypto} {r0 r1 r2 : RatchetState} {remIk locIk : IdentityKey}
    {expected : Option (List (BitVec 8))} {msg : SignalMessage} {msgType : MessageType}
    {coins : BitVec 256} {pqrKey : Salt} {ck : ChainKey} {mkGen : MessageKeyGenerator}
    (hEnsure : Mut.exec (RatchetState.ensureReceiverChain C msg.senderRatchetKey coins) r0 = (.ok ck, r1))
    (hConsume : Mut.exec (RatchetState.consumeMessageKey C.F msg.senderRatchetKey ck msg.counter
      msgType) r1 = (.ok mkGen, r2))
    (hMac : msg.verifyMacWithAddresses C.F expected remIk locIk (mkGen.generateKeys C.F pqrKey).macKey = true) :
    DecryptOkBranch C r0 remIk locIk expected msg msgType coins pqrKey r2 mkGen := by
  rcases ensureReceiverChain_ok_inv hEnsure with ⟨hFind, rfl⟩ | ⟨hFind, hDh⟩
  · rcases consumeMessageKey_ok_inv hConsume with
      ⟨hLt, hTake⟩ | ⟨hNotLt, hJump, ck_adv, ck_next, r_adv, hAdv, hNext, hSet, hMkGen⟩
    · exact .skipped ck hFind hLt hTake hMac
    · exact .existing ck ck_adv ck_next r_adv hFind hNotLt hJump hAdv hNext hSet hMkGen hMac
  · rcases consumeMessageKey_ok_inv hConsume with
      ⟨hLt, _⟩ | ⟨hNotLt, hJump, ck_adv, ck_next, r_adv, hAdv, hNext, hSet, hMkGen⟩
    · exact False.elim (BitVec.not_lt_zero (dhRatchetStep_ok_index_eq_zero hDh ▸ hLt))
    · exact .ratchet ck ck_adv ck_next r1 r_adv hFind hDh hNotLt hJump hAdv hNext hSet hMkGen hMac

/-- Decomposes a successful `SessionState.tryDecryptFromRecordW` into version, remote-identity,
SPQR, and `W.dec` conditions together with `DecryptOkBranch`. -/
theorem decryptW_ok_branch {PQ PQC : Type} [Inhabited PQ] {C : Crypto} {W : AesW} {spqr : Spqr PQ PQC}
    {expected : Option (List (BitVec 8))} {msg : SignalMessage} {msgType : MessageType}
    {coins : BitVec 256} {st st' : SessionState PQ} {ptext : List (BitVec 8)}
    (hok : SessionState.tryDecryptFromRecordW C W spqr expected msg msgType coins st = (.ok ptext, st')) :
    ∃ (remIk : IdentityKey) (r2 : RatchetState) (mkGen : MessageKeyGenerator) (newPqrState : PQ) (pqrKey : Salt),
      st.version.toNat = msg.messageVersion.toNat ∧
      st.remoteIdentity = some remIk ∧
      spqr.recv st.pqRatchetState msg.pqRatchet = .ok (newPqrState, pqrKey) ∧
      W.dec (mkGen.generateKeys C.F pqrKey).cipherKey (mkGen.generateKeys C.F pqrKey).iv msg.ciphertext = some ptext ∧
      st' = { st with
        rootKey := r2.rootKey
        previousCounter := r2.previousCounter
        senderChain := r2.senderChain
        receiverChains := r2.receiverChains
        pqRatchetState := newPqrState
        pendingPreKey := false } ∧
      DecryptOkBranch C (ratchetStateOf st) remIk st.localIdentity expected msg msgType coins pqrKey r2 mkGen := by
  obtain ⟨hVer, hWithState⟩ := tryDecryptFromRecordW_ok_inv hok
  obtain ⟨remIk, tr_out, hRem, hTr, hSt2⟩ := tryDecryptWithStateW_ok_inv hWithState
  obtain ⟨_, _, r2, mkGen, newPqrState, pqrKey, hEnsure, hConsume, hSpqr, hMac, hDec, hTrOut⟩ :=
    tripleRatchet_decryptW_ok_inv hTr
  exact ⟨remIk, r2, mkGen, newPqrState, pqrKey, hVer, hRem, hSpqr, hDec, hSt2.trans (by rw [hTrOut]),
    decryptOkBranch_of_ensure_consume hEnsure hConsume hMac⟩

end Proofs.libsignal.RngG.R3
