/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.SR.RecvSpecWPure -- proof-setup: allow-public-import
public import Symbolic.Proofs.SpecLemmas.CliPureBytes -- proof-setup: allow-public-import
import Symbolic.Proofs.RngG.R3ModelInv
import Symbolic.Proofs.Refinement.RngFree.SendSpecPure -- shake: keep
import Symbolic.Proofs.RngG.R3Canon -- shake: keep
public import LibsignalBinary.UntrustedSpecs.Wire.TripleRatchetDefs

public section

set_option autoImplicit false

/-!
# W-model `messageDecryptSignalW` skipped-key bound and stored-session cases

Proves skipped-message-key count preservation (`msgKeysLe_of_tryDecryptFromRecordW`) and the
two-case characterization of the resulting in-memory session (`storedSession_decryptW_cases`).
-/

namespace Proofs.libsignal.SR.MsgX.TopPure

open CryptoGames CryptoGames.LibsignalSession CryptoGames.LibsignalSessionApi
open CryptoVerification.LibsignalPublicApi
open CryptoVerification.E2E.Bin
open Symbolic.Proofs.SpecLemmas.CliPureBytes (exec_pure exec_get exec_set exec_liftE exec_bind)
open Proofs.libsignal.SR (AesW messageDecryptSignalW)

private theorem set_msgKeysLe {cs : List ReceiverChain} {i : ℕ} {c' : ReceiverChain}
    (h : ∀ c ∈ cs, c.messageKeys.length ≤ maxMessageKeys)
    (hc' : c'.messageKeys.length ≤ maxMessageKeys) :
    ∀ c ∈ cs.set i c', c.messageKeys.length ≤ maxMessageKeys := by
  intro c hc
  induction cs generalizing i with
  | nil => simp at hc
  | cons a cs ih =>
    cases i with
    | zero => exact (List.mem_cons.mp hc).elim (· ▸ hc') (fun hm => h c (List.mem_cons_of_mem a hm))
    | succ i =>
      exact (List.mem_cons.mp hc).elim (· ▸ h a List.mem_cons_self)
        (ih (fun x hx => h x (List.mem_cons_of_mem a hx)))

private theorem advanceChain_msgKeysLe (F : ShaCompress) (their : PublicKey)
    (counter : BitVec 32) (fuel : ℕ) (ck : ChainKey) (r : RatchetState)
    (h : ∀ c ∈ r.receiverChains, c.messageKeys.length ≤ maxMessageKeys) :
    ∀ c ∈ (Mut.exec (RatchetState.advanceChain F their counter fuel ck) r).2.receiverChains,
      c.messageKeys.length ≤ maxMessageKeys := by
  induction fuel generalizing ck r with
  | zero => exact h
  | succ fuel ih =>
    unfold RatchetState.advanceChain; split; swap; · exact h
    rw [exec_bind]
    have h1 : ∀ c ∈ (Mut.exec (RatchetState.storeSkippedKey their (ck.messageKeys F)) r).2.receiverChains,
        c.messageKeys.length ≤ maxMessageKeys := by
      unfold RatchetState.storeSkippedKey
      rcases h1 : r.findReceiverChainIndex their with _ | idx; · simpa [h1] using h
      rcases h2 : r.receiverChains[idx]? with _ | c; · simpa [h1, h2] using h
      simp only [h1, h2, exec_bind, exec_get, exec_set]
      refine set_msgKeysLe h ?_
      have := h c (List.mem_of_getElem? h2); dsimp only
      split_ifs with hlt
      · simp only [List.length_dropLast, List.length_cons]; omega
      · simp only [List.length_cons] at hlt ⊢; omega
    rcases hs : Mut.exec (RatchetState.storeSkippedKey their (ck.messageKeys F)) r with ⟨_ | _, r1⟩
    · rw [hs] at h1; exact h1
    · rw [hs] at h1; simp only [exec_bind, exec_liftE]
      rcases ck.nextChainKey F with _ | ck'; · exact h1
      · exact ih ck' r1 h1

/-- A successful W record decrypt keeps every receiver chain's skipped keys within
`maxMessageKeys`. -/
theorem msgKeysLe_of_tryDecryptFromRecordW {PQC : Type} {C : Crypto} {W : AesW}
    {spqr : Spqr (List (BitVec 8)) PQC} {expected : Option (List (BitVec 8))}
    {msg : SignalMessage} {msgType : MessageType} {coins : BitVec 256}
    {st st' : SessionState (List (BitVec 8))} {pt : List (BitVec 8)}
    (hMk : ∀ c ∈ st.receiverChains, c.messageKeys.length ≤ maxMessageKeys)
    (hok : SessionState.tryDecryptFromRecordW C W spqr expected msg msgType coins st =
      (.ok pt, st')) :
    ∀ c ∈ st'.receiverChains, c.messageKeys.length ≤ maxMessageKeys := by
  obtain ⟨-, hd⟩ := Proofs.libsignal.RngG.R3.tryDecryptFromRecordW_ok_inv hok
  obtain ⟨_, tr_out, -, hTr, hSt'⟩ := Proofs.libsignal.RngG.R3.tryDecryptWithStateW_ok_inv hd
  obtain ⟨ck, r1, r2, _, _, _, hens, hcmk, -, -, -, hTrOut⟩ :=
    Proofs.libsignal.RngG.R3.tripleRatchet_decryptW_ok_inv hTr
  subst hSt' hTrOut
  have h1 : ∀ c ∈ r1.receiverChains, c.messageKeys.length ≤ maxMessageKeys := by
    rcases Proofs.libsignal.RngG.R3.ensureReceiverChain_ok_inv hens with ⟨_, rfl⟩ | ⟨_, hdh⟩
    · exact hMk
    · obtain ⟨_, _, _, _, _, _, _, rfl⟩ := Proofs.libsignal.RngG.R3.dhRatchetStep_ok_inv hdh
      intro c hc
      rcases List.mem_append.mp (List.mem_of_mem_drop hc) with hc0 | hc0
      · exact hMk c hc0
      · simp only [List.mem_singleton] at hc0; subst hc0; simp
  rcases Proofs.libsignal.RngG.R3.consumeMessageKey_ok_inv hcmk with
      ⟨_, htake⟩ | ⟨_, _, ck_adv, ck_next, r_adv, hadv, _, hset, _⟩
  · have h2 : ∀ c ∈ (Mut.exec (RatchetState.takeSkippedKey msg.senderRatchetKey msg.counter) r1).2.receiverChains,
        c.messageKeys.length ≤ maxMessageKeys := by
      unfold RatchetState.takeSkippedKey
      rcases hi : r1.findReceiverChainIndex msg.senderRatchetKey with _ | idx; · simpa [hi] using h1
      rcases hc : r1.receiverChains[idx]? with _ | c; · simpa [hi, hc] using h1
      rcases hp : c.messageKeys.findIdx? (fun mk => mk.counter == msg.counter) with _ | pos
      · simpa [hi, hc, hp] using h1
      rcases hk : c.messageKeys[pos]? with _ | key; · simpa [hi, hc, hp, hk] using h1
      simp only [hi, hc, hp, hk, exec_bind, exec_get, exec_set, exec_pure]
      exact set_msgKeysLe h1 ((List.length_eraseIdx_le _ _).trans (h1 c (List.mem_of_getElem? hc)))
    rw [htake] at h2; exact h2
  · have hadv' := advanceChain_msgKeysLe C.F msg.senderRatchetKey msg.counter
      (msg.counter - ck.index).toNat ck r1 h1
    rw [hadv] at hadv'
    have hset' : ∀ c ∈ (Mut.exec (RatchetState.setReceiverChainKey msg.senderRatchetKey ck_next)
        r_adv).2.receiverChains, c.messageKeys.length ≤ maxMessageKeys := by
      unfold RatchetState.setReceiverChainKey
      rcases hi : r_adv.findReceiverChainIndex msg.senderRatchetKey with _ | idx
      · simpa [hi] using hadv'
      rcases hc : r_adv.receiverChains[idx]? with _ | c; · simpa [hi, hc] using hadv'
      simp only [hi, hc, exec_bind, exec_get, exec_set]
      exact set_msgKeysLe hadv' (hadv' c (List.mem_of_getElem? hc))
    rw [hset] at hset'; exact hset'

local macro "api_eval" " [" xs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp only [messageDecryptSignalW, inMemAnswers,
      Proofs.libsignal.SR.SessionRecord.tryDecryptFromRecordW, Api.run, storeCall, liftProtocol,
      modify, modifyGet, MonadStateOf.modifyGet, ExceptT.run, StateT.run, bind, ExceptT.bind,
      ExceptT.mk, ExceptT.lift, ExceptT.bindCont, StateT.bind, pure, ExceptT.pure, StateT.pure,
      StateT.modifyGet, monadLift, MonadLift.monadLift, MonadLiftT.monadLift, StateT.map,
      Functor.map, storedSession, $xs,*])

/-- The session stored by `messageDecryptSignalW` on `inMemAnswers sess` is either unchanged or
updated with the decrypted `SessionState` and cleared pending pre-key fields. -/
theorem storedSession_decryptW_cases {Addr Key : Type} (C : Crypto) (W : AesW)
    (spqr : Spqr (List (BitVec 8)) Key) (ser : Addr → Addr → Option (List (BitVec 8)))
    (msg : SignalMessage) (remote loc : Addr) (coins : BitVec 256)
    (sess : Session (List (BitVec 8))) :
    storedSession sess
        (messageDecryptSignalW C W spqr ser (inMemAnswers sess) msg remote loc coins).2 = sess ∨
      ∃ pt st', SessionState.tryDecryptFromRecordW C W spqr (ser remote loc) msg .whisper coins
          sess.state = (.ok pt, st') ∧
        storedSession sess
            (messageDecryptSignalW C W spqr ser (inMemAnswers sess) msg remote loc coins).2 =
          { sess with state := st', pendingPreKey := none, pendingKyberPreKey := none } := by
  rcases htr : SessionState.tryDecryptFromRecordW C W spqr (ser remote loc) msg .whisper coins
      sess.state with ⟨_ | pt', st'⟩
  · left; api_eval [htr, throw, throwThe, MonadExceptOf.throw]; rfl
  · cases hk : st'.remoteIdentity
    · left; api_eval [htr, hk, throw, throwThe, MonadExceptOf.throw, Option.bind_some]; rfl
    · right; refine ⟨pt', st', rfl, ?_⟩; api_eval [htr, hk, Option.bind_some]; rfl

end Proofs.libsignal.SR.MsgX.TopPure
