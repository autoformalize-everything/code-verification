/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.SpecLemmas.CliPureBytes -- proof-setup: allow-public-import
import Symbolic.Proofs.Refinement.EncodeWithCovered
import Symbolic.Proofs.Refinement.LemmasPure
import Symbolic.Proofs.Refinement.RecordBytesBridge
import Symbolic.Proofs.Swarm.SharedLowHelpers

public section

set_option autoImplicit false

/-!
# Top-Level Protobuf Field Injectivity for `encodeRecord` and `encSession`

Proves that `encodeRecord ⟨some s⟩` and `encSession s` uniquely determine `s.state.pqRatchetState`
(as well as `encSession s` from `encodeRecord ⟨some s⟩`) whenever the encoded byte length is
`< 2 ^ 64`, without requiring `pendingPreKey = none` or `pendingKyberPreKey = none`.
-/

namespace Symbolic.Swarm.TRREF.EncodeRecordPqInj

open CryptoGames.LibsignalSessionApi CryptoGames.LibsignalSession
open CryptoVerification.E2E.Record
open DY.Libsignal (HwBytes)
open DY.Libsignal.Refinement (PbValue)
open DY.Libsignal.Composed.Refinement (pbFields PbOk u32Field)
open Swarm.Phase0WholeFunctionBridge
  (u32Field_eq_uint32Field msgField_eq_lenField)

private def optField (tag : Nat) : Option PbValue → List (Nat × PbValue)
  | none => []
  | some v => [(tag, v)]

private abbrev bytesFieldList (tag : Nat) (b : HwBytes) : List (Nat × PbValue) :=
  optField tag (if b = [] then none else some (.bytes b))

private abbrev u32FieldList (tag : Nat) (v : BitVec 32) : List (Nat × PbValue) :=
  optField tag (if v = 0 then none else some (.varint v.toNat))

private abbrev optMsgFieldList (tag : Nat) (o : Option HwBytes) : List (Nat × PbValue) :=
  optField tag (o.map .bytes)

private theorem pbOk_optField (tag : Nat) (o : Option PbValue)
    (hv : ∀ v, o = some v → PbOk (tag, v)) : ∀ x ∈ optField tag o, PbOk x := by
  cases o with
  | none => intro _ hx; exact nomatch hx
  | some v => intro x hx; rw [List.mem_singleton.mp hx]; exact hv v rfl

private theorem tag_optField (tag : Nat) : ∀ (o : Option PbValue), ∀ x ∈ optField tag o, x.1 = tag
  | none, _, hx => nomatch hx
  | some _, _, hx => by cases List.mem_singleton.mp hx; rfl

private theorem filter_tag_eq_self {tag : Nat} {l : List (Nat × PbValue)}
    (h : ∀ x ∈ l, x.1 = tag) : l.filter (fun p => p.1 == tag) = l :=
  List.filter_eq_self.mpr (fun x hx => beq_iff_eq.mpr (h x hx))

private theorem filter_tag_eq_nil {tag t : Nat} (hne : tag ≠ t) {l : List (Nat × PbValue)}
    (h : ∀ x ∈ l, x.1 = tag) : l.filter (fun p => p.1 == t) = [] :=
  List.filter_eq_nil_iff.mpr (fun x hx => by simp [h x hx, hne])

private theorem lenField_payload_length_le (tag : Nat) (b : HwBytes) :
    b.length ≤ (lenField tag b).length := by
  unfold lenField; simp only [List.length_append]; omega

private theorem pbFields_u32 (tag : Nat) (v : BitVec 32) (htag : tag * 8 < 2 ^ 64 := by decide) :
    pbFields (u32FieldList tag v) = CryptoVerification.E2E.Record.uint32Field tag v := by
  rw [← u32Field_eq_uint32Field tag v htag]
  by_cases hv : v = 0#32 <;> simp [hv, u32FieldList, optField, u32Field, pbFields]

private theorem pbFields_bytes (tag : Nat) (b : HwBytes)
    (hlen : (CryptoVerification.E2E.Record.bytesField tag b).length < 2 ^ 64)
    (htag : tag * 8 + 2 < 2 ^ 64 := by decide) :
    pbFields (bytesFieldList tag b) = CryptoVerification.E2E.Record.bytesField tag b := by
  unfold bytesFieldList optField
  unfold CryptoVerification.E2E.Record.bytesField at hlen ⊢
  split_ifs with hb
  · rfl
  · simp only [hb, ↓reduceIte] at hlen
    have hblen : b.length < 2 ^ 64 := Nat.lt_of_le_of_lt (lenField_payload_length_le tag b) hlen
    rw [← msgField_eq_lenField tag b hblen htag]
    simp [pbFields, DY.Libsignal.Composed.Refinement.msgField]

private theorem pbFields_optMsg (tag : Nat) (opt : Option HwBytes)
    (hlen : (CryptoVerification.E2E.Record.msgField tag opt).length < 2 ^ 64)
    (htag : tag * 8 + 2 < 2 ^ 64 := by decide) :
    pbFields (optMsgFieldList tag opt) = CryptoVerification.E2E.Record.msgField tag opt := by
  cases opt with
  | none => rfl
  | some b =>
    dsimp only [optMsgFieldList, optField, Option.map_some,
      CryptoVerification.E2E.Record.msgField] at hlen ⊢
    have hblen : b.length < 2 ^ 64 := Nat.lt_of_le_of_lt (lenField_payload_length_le tag b) hlen
    rw [← msgField_eq_lenField tag b hblen htag]
    simp [pbFields, DY.Libsignal.Composed.Refinement.msgField]

private theorem pbFields_receiverChains (cs : List ReceiverChain)
    (hlen : ((cs.map fun c => lenField 7 (encReceiverChain c)).flatten).length < 2 ^ 64) :
    pbFields (cs.map fun c => (7, PbValue.bytes (encReceiverChain c))) =
      (cs.map fun c => lenField 7 (encReceiverChain c)).flatten := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
    simp only [List.map_cons, List.flatten_cons, List.length_append] at hlen ⊢
    have hc : (encReceiverChain c).length < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (lenField_payload_length_le 7 (encReceiverChain c)) (by omega)
    change DY.Libsignal.Composed.Refinement.msgField 7 (encReceiverChain c) ++
      pbFields (rest.map fun c => (7, PbValue.bytes (encReceiverChain c))) = _
    rw [msgField_eq_lenField 7 (encReceiverChain c) hc, ih (by omega)]

private def topSessionFields (s : Session HwBytes) : List (Nat × PbValue) :=
  let st := s.state
  u32FieldList 1 st.sessionVersion ++
  bytesFieldList 2 st.localIdentity.serialize ++
  bytesFieldList 3 ((st.remoteIdentity.map IdentityKey.serialize).getD []) ++
  bytesFieldList 4 (CryptoGames.HMAC.keyToBytes32 st.rootKey) ++
  u32FieldList 5 st.previousCounter ++
  optMsgFieldList 6 (st.senderChain.map encSenderChain) ++
  (st.receiverChains.map fun c => (7, PbValue.bytes (encReceiverChain c))) ++
  optMsgFieldList 9 (s.pendingPreKey.map encPendingPreKey) ++
  u32FieldList 10 s.remoteRegistrationId ++
  u32FieldList 11 s.localRegistrationId ++
  bytesFieldList 13 s.aliceBaseKey ++
  optMsgFieldList 14 (s.pendingKyberPreKey.map encPendingKyber) ++
  bytesFieldList 15 st.pqRatchetState

private theorem pbOk_topSessionFields (s : Session HwBytes) :
    ∀ x ∈ topSessionFields s, PbOk x := by
  intro x hx; unfold topSessionFields at hx
  simp only [List.mem_append, List.mem_map] at hx
  rcases hx with ((((((((((((h | h) | h) | h) | h) | h) | ⟨_, _, rfl⟩) | h) | h) | h) | h) | h) | h)
  all_goals first
    | exact trivial
    | exact pbOk_optField _ _ (fun _ hv => by split_ifs at hv <;> cases hv; exact trivial) x h
    | exact pbOk_optField _ _ (fun _ hv => by
        rcases Option.map_eq_some_iff.mp hv with ⟨_, _, rfl⟩; exact trivial) x h

private theorem pbFields_topSessionFields_eq_encSession (s : Session HwBytes)
    (hlen : (encSession s).length < 2 ^ 64) :
    pbFields (topSessionFields s) = encSession s := by
  unfold topSessionFields encSession; unfold encSession at hlen
  simp only [List.length_append] at hlen
  simp only [pbFields, List.flatMap_append]
  change pbFields _ ++ pbFields _ ++ pbFields _ ++ pbFields _ ++ pbFields _ ++ pbFields _ ++
    pbFields _ ++ pbFields _ ++ pbFields _ ++ pbFields _ ++ pbFields _ ++ pbFields _ ++ pbFields _ = _
  rw [pbFields_u32 1, pbFields_bytes 2 _ (by omega), pbFields_bytes 3 _ (by omega),
    pbFields_bytes 4 _ (by omega), pbFields_u32 5, pbFields_optMsg 6 _ (by omega),
    pbFields_receiverChains _ (by omega), pbFields_optMsg 9 _ (by omega), pbFields_u32 10,
    pbFields_u32 11, pbFields_bytes 13 _ (by omega), pbFields_optMsg 14 _ (by omega),
    pbFields_bytes 15 _ (by omega)]

private theorem filter_15_topSessionFields (s : Session HwBytes) :
    (topSessionFields s).filter (fun p => p.1 == 15) =
      bytesFieldList 15 s.state.pqRatchetState := by
  have hrc : ∀ x ∈ (s.state.receiverChains.map fun c => (7, PbValue.bytes (encReceiverChain c))),
      x.1 = 7 := fun _ hx => by rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; rfl
  unfold topSessionFields
  simp only [List.filter_append, filter_tag_eq_nil (by decide : 1 ≠ 15) (tag_optField 1 _),
    filter_tag_eq_nil (by decide : 2 ≠ 15) (tag_optField 2 _),
    filter_tag_eq_nil (by decide : 3 ≠ 15) (tag_optField 3 _),
    filter_tag_eq_nil (by decide : 4 ≠ 15) (tag_optField 4 _),
    filter_tag_eq_nil (by decide : 5 ≠ 15) (tag_optField 5 _),
    filter_tag_eq_nil (by decide : 6 ≠ 15) (tag_optField 6 _),
    filter_tag_eq_nil (by decide : 7 ≠ 15) hrc,
    filter_tag_eq_nil (by decide : 9 ≠ 15) (tag_optField 9 _),
    filter_tag_eq_nil (by decide : 10 ≠ 15) (tag_optField 10 _),
    filter_tag_eq_nil (by decide : 11 ≠ 15) (tag_optField 11 _),
    filter_tag_eq_nil (by decide : 13 ≠ 15) (tag_optField 13 _),
    filter_tag_eq_nil (by decide : 14 ≠ 15) (tag_optField 14 _),
    filter_tag_eq_self (tag_optField 15 _), List.nil_append]

/-- `encSession` is injective on `state.pqRatchetState` whenever the encoded byte length is
`< 2 ^ 64` (even when `pendingPreKey` or `pendingKyberPreKey` are `some`). -/
theorem encSession_pqRatchetState_inj
    {s₁ s₂ : Session (List (BitVec 8))} (hlen : (encSession s₁).length < 2 ^ 64)
    (heq : encSession s₁ = encSession s₂) :
    s₁.state.pqRatchetState = s₂.state.pqRatchetState := by
  have hpb : pbFields (topSessionFields s₁) = pbFields (topSessionFields s₂) := by
    rw [pbFields_topSessionFields_eq_encSession s₁ hlen,
      pbFields_topSessionFields_eq_encSession s₂ (heq ▸ hlen), heq]
  have hfilt := congrArg (List.filter (fun p => p.1 == 15))
    (_root_.Symbolic.Proofs.Swarm.SharedLowHelpers.pbFields_inj
      (pbOk_topSessionFields s₁) (pbOk_topSessionFields s₂) hpb)
  rw [filter_15_topSessionFields s₁, filter_15_topSessionFields s₂] at hfilt
  unfold bytesFieldList optField at hfilt
  by_cases h₁ : s₁.state.pqRatchetState = [] <;> by_cases h₂ : s₂.state.pqRatchetState = []
  · rw [h₁, h₂]
  · simp [h₁, h₂] at hfilt
  · simp [h₁, h₂] at hfilt
  · simp only [h₁, h₂, ↓reduceIte] at hfilt
    exact PbValue.bytes.inj (Prod.mk.inj (List.cons.inj hfilt).1).2

/-- `encodeRecord ⟨some s⟩` is injective on `encSession s` whenever
`(encodeRecord ⟨some s₁⟩).length < 2 ^ 64`. -/
theorem encodeRecord_encSession_inj
    {s₁ s₂ : Session (List (BitVec 8))} (hlen : (encodeRecord ⟨some s₁⟩).length < 2 ^ 64)
    (heq : encodeRecord ⟨some s₁⟩ = encodeRecord ⟨some s₂⟩) :
    encSession s₁ = encSession s₂ := by
  have hlen₂ : (encodeRecord ⟨some s₂⟩).length < 2 ^ 64 := heq ▸ hlen
  have hpb : pbFields (optMsgFieldList 1 (some (encSession s₁))) =
      pbFields (optMsgFieldList 1 (some (encSession s₂))) := by
    rw [pbFields_optMsg 1 (some (encSession s₁)) hlen,
      pbFields_optMsg 1 (some (encSession s₂)) hlen₂]
    exact heq
  have hf := _root_.Symbolic.Proofs.Swarm.SharedLowHelpers.pbFields_inj
    (pbOk_optField 1 _ (fun _ hv => by cases hv; exact trivial))
    (pbOk_optField 1 _ (fun _ hv => by cases hv; exact trivial)) hpb
  exact PbValue.bytes.inj (Prod.mk.inj (List.cons.inj hf).1).2

/-- `encodeRecord ⟨some s⟩` uniquely determines `s.state.pqRatchetState` whenever
`(encodeRecord ⟨some s₁⟩).length < 2 ^ 64`. -/
theorem encodeRecord_pq_inj
    {s₁ s₂ : Session (List (BitVec 8))} (hlen : (encodeRecord ⟨some s₁⟩).length < 2 ^ 64)
    (heq : encodeRecord ⟨some s₁⟩ = encodeRecord ⟨some s₂⟩) :
    s₁.state.pqRatchetState = s₂.state.pqRatchetState :=
  encSession_pqRatchetState_inj
    (Nat.lt_of_le_of_lt (lenField_payload_length_le 1 (encSession s₁)) hlen)
    (encodeRecord_encSession_inj hlen heq)

/-- `< 2 ^ 62` specialization of `encodeRecord_pq_inj`, matching `WireRecCanon`'s record byte-length
bound. -/
theorem encodeRecord_pq_inj_of_lt_2_62
    {s₁ s₂ : Session (List (BitVec 8))} (hlen : (encodeRecord ⟨some s₁⟩).length < 2 ^ 62)
    (heq : encodeRecord ⟨some s₁⟩ = encodeRecord ⟨some s₂⟩) :
    s₁.state.pqRatchetState = s₂.state.pqRatchetState :=
  encodeRecord_pq_inj (by omega) heq

/-- Equality of two `< 2 ^ 62`-byte `encodeRecord ⟨some ·⟩` encodings implies equal
`pqRatchetState`. -/
theorem encodeRecord_pq_inj_of_eq {bs : List (BitVec 8)}
    {s₁ s₂ : Session (List (BitVec 8))} (h₁ : bs = encodeRecord ⟨some s₁⟩)
    (h₂ : bs = encodeRecord ⟨some s₂⟩) (hlen : bs.length < 2 ^ 62) :
    s₁.state.pqRatchetState = s₂.state.pqRatchetState :=
  encodeRecord_pq_inj_of_lt_2_62 (h₁ ▸ hlen) (h₁.symm.trans h₂)

end Symbolic.Swarm.TRREF.EncodeRecordPqInj
