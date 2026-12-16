/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.UntrustedSpecs.Wire.ConsumeMessageKeyDefs
import LibsignalBinary.Proofs.ConsumeMessageKey.ModelProofs.AdvanceAndFrame

set_option autoImplicit false

/-!
# Public Untrusted-Spec Theorems for `consume_message_key`

**Checked by Lean.** Public theorem interface for `Mut.exec`, list-frame, chain-step, and
receiver-chain update lemmas, backed privately by
`LibsignalBinary.Proofs.ConsumeMessageKey.ModelProofs.AdvanceAndFrame`.
-/

public section

namespace LibsignalBinary.UntrustedSpecs.Wire.ConsumeMessageKey

open CryptoGames CryptoGames.HMAC CryptoGames.HKDF CryptoGames.LibsignalSession
open CryptoVerification.SessionModel
open CryptoVerification.SessionModel.AdvanceAndFrame

/-! ## `Mut.exec` Simplification Lemmas -/

theorem exec_pure {σ α : Type} (a : α) (s : σ) :
    Mut.exec (pure a) s = (.ok a, s) :=
  CryptoVerification.SessionModel.AdvanceAndFrame.exec_pure a s

theorem exec_liftE {σ α : Type} (r : Except SignalProtocolError α) (s : σ) :
    Mut.exec (liftE r) s = (r, s) :=
  CryptoVerification.SessionModel.AdvanceAndFrame.exec_liftE r s

theorem exec_bind {σ α β : Type} (m : Mut σ α) (f : α → Mut σ β) (s : σ) :
    Mut.exec (m >>= f) s =
      match Mut.exec m s with
      | (.ok a, s') => Mut.exec (f a) s'
      | (.error e, s') => (.error e, s') :=
  CryptoVerification.SessionModel.AdvanceAndFrame.exec_bind m f s

/-! ## List-Frame and `findIdx?` Lemmas -/

theorem findIdx?_go_set_of_eq {α : Type} (p : α → Bool) (xs : List α) (i k : ℕ) (x : α)
    (h : ∃ x₀ ∈ xs[i]?, p x₀ = p x) :
    List.findIdx?.go p (xs.set i x) k = List.findIdx?.go p xs k :=
  CryptoVerification.SessionModel.AdvanceAndFrame.findIdx?_go_set_of_eq p xs i k x h

theorem findReceiverChainIndex_set_thm (st : RatchetState) (their : PublicKey) (i : ℕ)
    (ch : ReceiverChain) (h : ∃ ch₀ ∈ st.receiverChains[i]?, ch₀.senderRatchetKey = ch.senderRatchetKey) :
    RatchetState.findReceiverChainIndex { st with receiverChains := st.receiverChains.set i ch } their =
      st.findReceiverChainIndex their :=
  CryptoVerification.SessionModel.AdvanceAndFrame.findReceiverChainIndex_set_thm st their i ch h

theorem getElem?_of_findIdx? {α : Type} (p : α → Bool) (xs : List α) (i : ℕ)
    (h : xs.findIdx? p = some i) :
    ∃ x, xs[i]? = some x ∧ p x = true :=
  CryptoVerification.SessionModel.AdvanceAndFrame.getElem?_of_findIdx? p xs i h

theorem getElem?_of_findReceiverChainIndex (st : RatchetState) (their : PublicKey) (ci : ℕ)
    (h : st.findReceiverChainIndex their = some ci) :
    ∃ ch, st.receiverChains[ci]? = some ch ∧ (ch.senderRatchetKey == their) = true :=
  CryptoVerification.SessionModel.AdvanceAndFrame.getElem?_of_findReceiverChainIndex st their ci h

theorem getElem?_set_eq_of_some {α : Type} (xs : List α) (i : ℕ) (x₀ x : α)
    (h : xs[i]? = some x₀) :
    (xs.set i x)[i]? = some x :=
  CryptoVerification.SessionModel.AdvanceAndFrame.getElem?_set_eq_of_some xs i x₀ x h

theorem set_set_eq {α : Type} (xs : List α) (i : ℕ) (x₁ x₂ : α) :
    (xs.set i x₁).set i x₂ = xs.set i x₂ :=
  CryptoVerification.SessionModel.AdvanceAndFrame.set_set_eq xs i x₁ x₂

theorem set_eq_self_of_getElem?_eq_some {α : Type} (xs : List α) (i : ℕ) (x : α)
    (h : xs[i]? = some x) :
    xs.set i x = xs :=
  CryptoVerification.SessionModel.AdvanceAndFrame.set_eq_self_of_getElem?_eq_some xs i x h

theorem map_set_of_eq {α β : Type} (f : α → β) (xs : List α) (i : ℕ) (x : α)
    (h : ∃ x₀ ∈ xs[i]?, f x₀ = f x) :
    (xs.set i x).map f = xs.map f :=
  CryptoVerification.SessionModel.AdvanceAndFrame.map_set_of_eq f xs i x h

theorem mem_of_getElem?_some {α : Type} (xs : List α) (i : ℕ) (x : α)
    (h : xs[i]? = some x) : x ∈ xs :=
  CryptoVerification.SessionModel.AdvanceAndFrame.mem_of_getElem?_some xs i x h

theorem mem_set_or {α : Type} (xs : List α) (i : ℕ) (x y : α)
    (h : y ∈ xs.set i x) : y = x ∨ y ∈ xs :=
  CryptoVerification.SessionModel.AdvanceAndFrame.mem_set_or xs i x y h

theorem mem_of_mem_eraseIdx {α : Type} (xs : List α) (i : ℕ) (y : α)
    (h : y ∈ xs.eraseIdx i) : y ∈ xs :=
  CryptoVerification.SessionModel.AdvanceAndFrame.mem_of_mem_eraseIdx xs i y h

/-! ## Chain-Step and Receiver-Chain Lemmas -/

theorem nextChainKey_eq_of_ne (F : ShaCompress) (ck : ChainKey)
    (h : ck.index ≠ BitVec.allOnes 32) :
    ck.nextChainKey F = .ok (step1 F ck) :=
  CryptoVerification.SessionModel.AdvanceAndFrame.nextChainKey_eq_of_ne F ck h

theorem index_lt_of_add_succ_eq (ck : ChainKey) (c : BitVec 32) (m : ℕ)
    (h : ck.index.toNat + (m + 1) = c.toNat) :
    ck.index < c :=
  CryptoVerification.SessionModel.AdvanceAndFrame.index_lt_of_add_succ_eq ck c m h

theorem index_ne_allOnes_of_add_succ_eq (ck : ChainKey) (c : BitVec 32) (m : ℕ)
    (h : ck.index.toNat + (m + 1) = c.toNat) :
    ck.index ≠ BitVec.allOnes 32 :=
  CryptoVerification.SessionModel.AdvanceAndFrame.index_ne_allOnes_of_add_succ_eq ck c m h

theorem step1_index_toNat_add (F : ShaCompress) (ck : ChainKey) (c : BitVec 32) (m : ℕ)
    (h : ck.index.toNat + (m + 1) = c.toNat) :
    (step1 F ck).index.toNat + m = c.toNat :=
  CryptoVerification.SessionModel.AdvanceAndFrame.step1_index_toNat_add F ck c m h

theorem chainStepN_index_eq (F : ShaCompress) (n : ℕ) (ck : ChainKey) (c : BitVec 32)
    (h : ck.index.toNat + n = c.toNat) :
    (chainStepN F n ck).index = c :=
  CryptoVerification.SessionModel.AdvanceAndFrame.chainStepN_index_eq F n ck c h

theorem index_toNat_add_sub_eq (ck : ChainKey) (c : BitVec 32) (h : ck.index ≤ c) :
    ck.index.toNat + (c - ck.index).toNat = c.toNat :=
  CryptoVerification.SessionModel.AdvanceAndFrame.index_toNat_add_sub_eq ck c h

theorem storeSkippedKey_exec_some (their : PublicKey) (k : MessageKeyGenerator)
    (st : RatchetState) (ci : ℕ) (ch : ReceiverChain)
    (hci : st.findReceiverChainIndex their = some ci)
    (hch : st.receiverChains[ci]? = some ch) :
    (RatchetState.storeSkippedKey their k).exec st =
      let keys := if maxMessageKeys < (k :: ch.messageKeys).length then (k :: ch.messageKeys).dropLast else (k :: ch.messageKeys)
      (.ok (), { st with receiverChains := st.receiverChains.set ci { ch with messageKeys := keys } }) :=
  CryptoVerification.SessionModel.AdvanceAndFrame.storeSkippedKey_exec_some their k st ci ch hci hch

theorem storeSkippedKey_exec_none (their : PublicKey) (k : MessageKeyGenerator)
    (st : RatchetState) (hci : st.findReceiverChainIndex their = none) :
    (RatchetState.storeSkippedKey their k).exec st = (.error .panic, st) :=
  CryptoVerification.SessionModel.AdvanceAndFrame.storeSkippedKey_exec_none their k st hci

theorem setReceiverChainKey_exec_some (their : PublicKey) (ck : ChainKey)
    (st : RatchetState) (ci : ℕ) (ch : ReceiverChain)
    (hci : st.findReceiverChainIndex their = some ci)
    (hch : st.receiverChains[ci]? = some ch) :
    (RatchetState.setReceiverChainKey their ck).exec st =
      (.ok (), { st with receiverChains := st.receiverChains.set ci { ch with chainKey := some ck } }) :=
  CryptoVerification.SessionModel.AdvanceAndFrame.setReceiverChainKey_exec_some their ck st ci ch hci hch

theorem setReceiverChainKey_exec_none (their : PublicKey) (ck : ChainKey)
    (st : RatchetState) (hci : st.findReceiverChainIndex their = none) :
    (RatchetState.setReceiverChainKey their ck).exec st = (.error .panic, st) :=
  CryptoVerification.SessionModel.AdvanceAndFrame.setReceiverChainKey_exec_none their ck st hci

theorem takeSkippedKey_exec (their : PublicKey) (c : BitVec 32) (st : RatchetState) :
    (∃ st', (RatchetState.takeSkippedKey their c).exec st = (.ok none, st') ∧ st' = st) ∨
    (∃ k ci ch pos,
      st.findReceiverChainIndex their = some ci ∧
      st.receiverChains[ci]? = some ch ∧
      ch.messageKeys.findIdx? (fun mk => mk.counter == c) = some pos ∧
      ch.messageKeys[pos]? = some k ∧
      (RatchetState.takeSkippedKey their c).exec st =
        (.ok (some k),
          { st with receiverChains := st.receiverChains.set ci { ch with messageKeys := ch.messageKeys.eraseIdx pos } })) :=
  CryptoVerification.SessionModel.AdvanceAndFrame.takeSkippedKey_exec their c st

end LibsignalBinary.UntrustedSpecs.Wire.ConsumeMessageKey
