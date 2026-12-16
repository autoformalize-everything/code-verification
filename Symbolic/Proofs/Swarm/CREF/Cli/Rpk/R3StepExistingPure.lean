/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.UntrustedSpecs.Wire.ConsumeMessageKeyDefs
import LibsignalBinary.UntrustedSpecs.Wire.ConsumeMessageKey
public import Symbolic.Proofs.Refinement.Composed.Cli.Model -- proof-setup: allow-public-import

/-!
# Receiver-Chain Erasure and Execution Inversion Lemmas

Defines erased receiver chains (`eraseRecvChain`, `recChainOfErased`) and proves execution
inversion lemmas for `findReceiverChainKey`, `takeSkippedKey`, and `advanceChain` followed by
`setReceiverChainKey`.
-/

public section

set_option autoImplicit false

namespace Proofs.libsignal.RngG.CliPure.R3

open DY DY.Libsignal DY.Libsignal.Rust DY.Libsignal.TripleRatchet
  DY.Libsignal.TripleRatchet.Refinement
open DY.Libsignal.Composed.Refinement (vec32)
open CryptoGames.LibsignalSession (ChainKey MessageKeyGenerator ReceiverChain PublicKey RatchetState
  TripleRatchet Mut maxMessageKeys ShaCompress)
open CryptoVerification.SessionModel (chainStepN skippedKeys)
open CryptoVerification.SessionModel.AdvanceAndFrame
open LibsignalBinary.UntrustedSpecs.Wire.ConsumeMessageKey
open CryptoGames.HKDF (bytesToKey32)
open CryptoGames.HMAC (keyToBytes32)

theorem vec32_toList_of_length_eq {b : HwBytes} (hLen : b.length = 32) : (vec32 b).toList = b := by
  change (b ++ List.replicate 32 0).take 32 = b
  rw [List.take_append_of_le_length (Nat.le_of_eq hLen.symm),
      List.take_of_length_le (Nat.le_of_eq hLen)]

theorem publicKey_ext_bytes_toList {pk1 pk2 : PublicKey}
    (h : pk1.bytes.toList = pk2.bytes.toList) : pk1 = pk2 := by
  rcases pk1 with ⟨⟨l1, hl1⟩⟩; rcases pk2 with ⟨⟨l2, hl2⟩⟩; cases h; rfl

theorem publicKey_eq_vec32_of_toList_eq {pk : PublicKey} {b : HwBytes}
    (h : pk.bytes.toList = b) : pk = ⟨vec32 b⟩ ∧ b.length = 32 := by
  have hLen : b.length = 32 := h ▸ pk.bytes.toList_length
  exact ⟨publicKey_ext_bytes_toList (by rw [h, vec32_toList_of_length_eq hLen]), hLen⟩

/-- Clears cached `messageKeys` from a `ReceiverChain`. -/
@[expose] def eraseRecvChain (rc : ReceiverChain) : ReceiverChain :=
  { rc with messageKeys := [] }

@[simp] theorem eraseRecvChain_idem (rc : ReceiverChain) :
    eraseRecvChain (eraseRecvChain rc) = eraseRecvChain rc := rfl

@[simp] theorem eraseRecvChain_senderRatchetKey (rc : ReceiverChain) :
    (eraseRecvChain rc).senderRatchetKey = rc.senderRatchetKey := rfl

@[simp] theorem eraseRecvChain_chainKey (rc : ReceiverChain) :
    (eraseRecvChain rc).chainKey = rc.chainKey := rfl

theorem findReceiverChainKey_ok_some (r : RatchetState) (their : PublicKey) (ck : ChainKey)
    (hFind : r.findReceiverChainKey their = .ok (some ck)) :
    ∃ ci : Nat, ∃ rc : ReceiverChain,
      r.findReceiverChainIndex their = some ci ∧ r.receiverChains[ci]? = some rc ∧
      rc.senderRatchetKey = their ∧ rc.chainKey = some ck := by
  unfold RatchetState.findReceiverChainKey at hFind
  rcases hci : r.findReceiverChainIndex their with _ | ci
  · simp [hci] at hFind
  · obtain ⟨rc, hrc, hsrk_b⟩ := getElem?_of_findReceiverChainIndex r their ci hci
    rw [hci] at hFind; dsimp only at hFind; rw [hrc] at hFind; dsimp only at hFind
    rcases hck : rc.chainKey with _ | ck'
    · simp [hck] at hFind
    · simp only [hck, Except.ok.injEq, Option.some.injEq] at hFind
      subst hFind
      exact ⟨ci, rc, rfl, hrc, beq_iff_eq.mp hsrk_b, hck⟩

theorem findReceiverChainKey_ok_none (r : RatchetState) (their : PublicKey)
    (hFind : r.findReceiverChainKey their = .ok none) :
    r.findReceiverChainIndex their = none := by
  unfold RatchetState.findReceiverChainKey at hFind
  rcases hci : r.findReceiverChainIndex their with _ | ci
  · rfl
  · rw [hci] at hFind; dsimp only at hFind
    rcases hrc : r.receiverChains[ci]? with _ | rc
    · simp [hrc] at hFind
    · rw [hrc] at hFind; dsimp only at hFind
      rcases hck : rc.chainKey with _ | ck' <;> simp [hck] at hFind

private theorem extractLsb'_bytesToKey32' (bs : List (BitVec 8)) (j : ℕ)
    (hj : j < bs.length) (h32 : j < 32) :
    (bytesToKey32 bs).extractLsb' (8 * j) 8 = bs[j] := by
  induction bs generalizing j with
  | nil => simp at hj
  | cons b rest ih =>
    change ((bytesToKey32 rest <<< 8) ||| b.zeroExtend 256).extractLsb' (8 * j) 8 = (b :: rest)[j]
    cases j with
    | zero =>
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      have h256 : i < 256 := by omega
      simp [hi, h256]
    | succ j =>
      have hstep : ((bytesToKey32 rest <<< 8) ||| b.zeroExtend 256).extractLsb' (8 * (j + 1)) 8 =
          (bytesToKey32 rest).extractLsb' (8 * j) 8 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
          BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
        have h1 : ¬ (8 * (j + 1) + i < 8) := by omega
        have h2 : 8 * (j + 1) + i < 256 := by omega
        have h3 : 8 * (j + 1) + i - 8 = 8 * j + i := by omega
        have hb : b.getLsbD (8 * (j + 1) + i) = false :=
          Nat.testBit_lt_two_pow
            (lt_of_lt_of_le b.isLt (Nat.pow_le_pow_right (by decide) (by omega)))
        simp [h1, h2, h3, hb]
      rw [hstep, List.getElem_cons_succ]
      exact ih j (by simpa using hj) (by omega)

theorem keyToBytes32_inj' {a b : BitVec 256} (h : keyToBytes32 a = keyToBytes32 b) : a = b := by
  have hrt : ∀ k : BitVec 256, bytesToKey32 (keyToBytes32 k) = k := fun k => by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hj : i / 8 < 32 := by omega
    have hr : i % 8 < 8 := by omega
    have hbyte := congrArg (fun x : BitVec 8 => x.getLsbD (i % 8))
      (extractLsb'_bytesToKey32' (keyToBytes32 k) (i / 8) (by simp [keyToBytes32, hj]) hj)
    simp only [keyToBytes32, List.getElem_ofFn, BitVec.getLsbD_extractLsb', hr,
      decide_true, Bool.true_and, Nat.div_add_mod] at hbyte
    exact hbyte
  rw [← hrt a, h, hrt b]

/-- Record representation of an erased receiver chain. -/
@[expose] def recChainOfErased (rc : ReceiverChain) : ChainRec :=
  { senderRatchetKey := rc.senderRatchetKey.serialize
    senderRatchetKeyPrivate := []
    chainKey := rc.chainKey.map fun ck => (ck.index, keyToBytes32 ck.key)
    messageKeys := [] }

theorem map_erase_eq_of_map_recChainOfErased {l1 l2 : List ReceiverChain}
    (h : (l1.map eraseRecvChain).map recChainOfErased =
      (l2.map eraseRecvChain).map recChainOfErased) :
    l1.map eraseRecvChain = l2.map eraseRecvChain := by
  have hinj : ∀ {a b : ReceiverChain}, recChainOfErased a = recChainOfErased b →
      eraseRecvChain a = eraseRecvChain b := by
    rintro ⟨pa, ca, _⟩ ⟨pb, cb, _⟩ hab
    unfold recChainOfErased at hab; dsimp only at hab
    injection hab with hp _ hc _
    have hpk : pa = pb := publicKey_ext_bytes_toList (by simpa [PublicKey.serialize] using hp)
    have hck : ca = cb := by
      cases ca with
      | none =>
        cases cb with
        | none => rfl
        | some _ => simp at hc
      | some ka =>
        cases cb with
        | none => simp at hc
        | some kb =>
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hc
          rcases ka with ⟨ka1, ka2⟩; rcases kb with ⟨kb1, kb2⟩
          dsimp only at hc; rw [hc.1, keyToBytes32_inj' hc.2]
    subst hpk; subst hck; rfl
  induction l1 generalizing l2 with
  | nil => cases l2 <;> simp at h ⊢
  | cons a t ih =>
    cases l2 with
    | nil => simp at h
    | cons b u =>
      simp only [List.map_cons, List.cons.injEq] at h ⊢
      exact ⟨by simpa using hinj h.1, ih h.2⟩

theorem takeSkippedKey_ok_some_inv
    {their : PublicKey} {counter : BitVec 32} {r1 r2 : RatchetState} {mkGen : MessageKeyGenerator}
    (hTake : Mut.exec (RatchetState.takeSkippedKey their counter) r1 = (.ok (some mkGen), r2)) :
    ∃ ci : Nat, ∃ ch : ReceiverChain, ∃ pos : Nat, r1.findReceiverChainIndex their = some ci ∧
      r1.receiverChains[ci]? = some ch ∧
      ch.senderRatchetKey = their ∧
      ch.messageKeys.findIdx? (fun mk => mk.counter == counter) = some pos ∧
      ch.messageKeys[pos]? = some mkGen ∧
      mkGen.counter = counter ∧
      mkGen ∈ ch.messageKeys ∧
      r2 = { r1 with
        receiverChains := r1.receiverChains.set ci
          { ch with messageKeys := ch.messageKeys.eraseIdx pos } } ∧
      r2.receiverChains.map eraseRecvChain = r1.receiverChains.map eraseRecvChain := by
  rcases takeSkippedKey_exec their counter r1 with ⟨_, hNone, _⟩ |
      ⟨k, ci, ch, pos, hci, hch, hpos, hk, hSome⟩
  · rw [hTake] at hNone; cases hNone
  · rw [hTake] at hSome
    simp only [Prod.mk.injEq, Except.ok.injEq, Option.some.injEq] at hSome
    obtain ⟨rfl, hR2⟩ := hSome
    obtain ⟨ch', hch', hsrk_b⟩ := getElem?_of_findReceiverChainIndex r1 their ci hci
    cases Option.some.inj (hch.symm.trans hch')
    obtain ⟨k', hk', hCnt⟩ :=
      getElem?_of_findIdx? (fun mk => mk.counter == counter) ch.messageKeys pos hpos
    cases Option.some.inj (hk.symm.trans hk')
    refine ⟨ci, ch, pos, hci, hch, beq_iff_eq.mp hsrk_b, hpos, hk, beq_iff_eq.mp hCnt,
      mem_of_getElem?_some ch.messageKeys pos mkGen hk, hR2, ?_⟩
    rw [hR2]
    exact map_set_of_eq eraseRecvChain r1.receiverChains ci
      { ch with messageKeys := ch.messageKeys.eraseIdx pos } ⟨ch, hch, rfl⟩

private theorem advanceChain_exec_some_full (F : ShaCompress) (their : PublicKey)
    (c : BitVec 32) (n : Nat) (ck : ChainKey) (st : RatchetState) (ci : Nat) (ch : ReceiverChain)
    (hn : ck.index.toNat + n = c.toNat) (hci : st.findReceiverChainIndex their = some ci)
    (hch : st.receiverChains[ci]? = some ch) :
    ∃ mks' : List MessageKeyGenerator,
      (RatchetState.advanceChain F their c n ck).exec st = (.ok (chainStepN F n ck),
          { st with receiverChains := st.receiverChains.set ci { ch with messageKeys := mks' } }) ∧
      (∀ k ∈ mks', k ∈ skippedKeys F n ck ∨ k ∈ ch.messageKeys) := by
  induction n generalizing ck st ch with
  | zero =>
    refine ⟨ch.messageKeys, ?_, fun _ hk => Or.inr hk⟩
    simp only [RatchetState.advanceChain, exec_pure, chainStepN]
    rw [show { ch with messageKeys := ch.messageKeys } = ch from rfl,
        set_eq_self_of_getElem?_eq_some st.receiverChains ci ch hch]
  | succ m ih =>
    have hlt := index_lt_of_add_succ_eq ck c m hn
    have hnext := nextChainKey_eq_of_ne F ck (index_ne_allOnes_of_add_succ_eq ck c m hn)
    let keys := if maxMessageKeys < (ck.messageKeys F :: ch.messageKeys).length then
      (ck.messageKeys F :: ch.messageKeys).dropLast else (ck.messageKeys F :: ch.messageKeys)
    let ch₁ : ReceiverChain := { ch with messageKeys := keys }
    let st₁ : RatchetState := { st with receiverChains := st.receiverChains.set ci ch₁ }
    have hstore := storeSkippedKey_exec_some their (ck.messageKeys F) st ci ch hci hch
    have hci₁ : st₁.findReceiverChainIndex their = some ci := by
      rw [findReceiverChainIndex_set_thm st their ci ch₁ ⟨ch, hch, rfl⟩, hci]
    obtain ⟨mks', hExec, hMem⟩ := ih (step1 F ck) st₁ ch₁ (step1_index_toNat_add F ck c m hn)
      hci₁ (getElem?_set_eq_of_some st.receiverChains ci ch ch₁ hch)
    refine ⟨mks', ?_, fun k hk => ?_⟩
    · simp only [RatchetState.advanceChain, hlt, ↓reduceIte, exec_bind, hstore, exec_liftE, hnext]
      rw [hExec]; simp only [chainStepN, st₁, ch₁, set_set_eq]; rfl
    · rcases hMem k hk with hSkip | hKeys
      · exact Or.inl (by simp only [skippedKeys, List.mem_append]; exact Or.inl hSkip)
      · have hsub : keys.Sublist (ck.messageKeys F :: ch.messageKeys) := by
          dsimp only [keys]; split
          · exact List.dropLast_sublist _
          · exact List.Sublist.refl _
        rcases List.mem_cons.mp (hsub.subset hKeys) with rfl | hOld
        · exact Or.inl (by simp [skippedKeys])
        · exact Or.inr hOld

/-- Inversion for `advanceChain` followed by `nextChainKey` and `setReceiverChainKey` when
`¬ (counter < ck.index)`. -/
theorem advanceChain_setReceiverChainKey_ok_inv
    {F : ShaCompress} {their : PublicKey} {counter : BitVec 32}
    {ck ck_adv ck_next : ChainKey} {r1 r_adv r2 : RatchetState} (hNotLt : ¬ (counter < ck.index))
    (hAdv : Mut.exec (RatchetState.advanceChain F their counter (counter - ck.index).toNat ck) r1 =
      (.ok ck_adv, r_adv))
    (hNext : ck_adv.nextChainKey F = .ok ck_next)
    (hSet : Mut.exec (RatchetState.setReceiverChainKey their ck_next) r_adv = (.ok (), r2)) :
    let n := (counter - ck.index).toNat
    ck.index ≤ counter ∧
    counter ≠ BitVec.allOnes 32 ∧
    ck_adv = chainStepN F n ck ∧
    ck_adv.index = counter ∧
    ck_next = step1 F ck_adv ∧
    ck_next.index = counter + 1 ∧
    ∃ ci : Nat, ∃ ch : ReceiverChain, ∃ mks' : List MessageKeyGenerator,
      r1.findReceiverChainIndex their = some ci ∧
      r1.receiverChains[ci]? = some ch ∧
      ch.senderRatchetKey = their ∧
      r2 = { r1 with
        receiverChains := r1.receiverChains.set ci
          { ch with chainKey := some ck_next, messageKeys := mks' } } ∧
      (∀ k ∈ mks', k ∈ skippedKeys F n ck ∨ k ∈ ch.messageKeys) := by
  intro n
  have hLe : ck.index ≤ counter := BitVec.not_lt.mp hNotLt
  have hn : ck.index.toNat + n = counter.toNat := index_toNat_add_sub_eq ck counter hLe
  rcases hci : r1.findReceiverChainIndex their with _ | ci
  · exfalso
    rcases hn_eq : n with _ | m
    · rw [show (counter - ck.index).toNat = 0 from hn_eq] at hAdv
      change (Except.ok ck, r1) = (Except.ok ck_adv, r_adv) at hAdv
      injection hAdv with _ hRadv; subst hRadv
      rw [setReceiverChainKey_exec_none their ck_next r1 hci] at hSet; cases hSet
    · have hlt' := index_lt_of_add_succ_eq ck counter m (by omega)
      rw [show (counter - ck.index).toNat = m + 1 from hn_eq] at hAdv
      simp only [RatchetState.advanceChain, hlt', ↓reduceIte, exec_bind,
        storeSkippedKey_exec_none their _ r1 hci] at hAdv
      cases hAdv
  · obtain ⟨ch, hch, hsrk_b⟩ := getElem?_of_findReceiverChainIndex r1 their ci hci
    obtain ⟨mks', hAdvFull, hMksSub⟩ :=
      advanceChain_exec_some_full F their counter n ck r1 ci ch hn hci hch
    rw [hAdvFull] at hAdv
    simp only [Prod.mk.injEq, Except.ok.injEq] at hAdv
    obtain ⟨hCkAdvEq, hRadv⟩ := hAdv
    have hCkAdvSymm : ck_adv = chainStepN F n ck := hCkAdvEq.symm
    have hIdx : ck_adv.index = counter := hCkAdvSymm ▸ chainStepN_index_eq F n ck counter hn
    have hNeAllOnes : counter ≠ BitVec.allOnes 32 := fun hAll => by
      simp only [ChainKey.nextChainKey, hIdx, hAll, ↓reduceIte] at hNext; cases hNext
    have hNextEq : ck_next = step1 F ck_adv := by
      rw [nextChainKey_eq_of_ne F ck_adv (by rw [hIdx]; exact hNeAllOnes)] at hNext
      exact (Except.ok.inj hNext).symm
    let ch_mid : ReceiverChain := { ch with messageKeys := mks' }
    have hci_adv : r_adv.findReceiverChainIndex their = some ci := by
      rw [← hRadv, findReceiverChainIndex_set_thm r1 their ci ch_mid ⟨ch, hch, rfl⟩, hci]
    have hch_adv : r_adv.receiverChains[ci]? = some ch_mid :=
      hRadv ▸ getElem?_set_eq_of_some r1.receiverChains ci ch ch_mid hch
    rw [setReceiverChainKey_exec_some their ck_next r_adv ci ch_mid hci_adv hch_adv] at hSet
    injection hSet with _ hR2
    exact ⟨hLe, hNeAllOnes, hCkAdvSymm, hIdx, hNextEq, by rw [hNextEq, step1, hIdx],
      ci, ch, mks', rfl, hch, beq_iff_eq.mp hsrk_b,
      by rw [← hR2, ← hRadv]; simp only [ch_mid, set_set_eq], hMksSub⟩

end Proofs.libsignal.RngG.CliPure.R3
