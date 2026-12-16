/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.CREF.Cli.RecordBridge -- proof-setup: allow-public-import
public import Symbolic.Proofs.Refinement.LemmasPure -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.RecordBytesInj -- proof-setup: allow-public-import
import Symbolic.Proofs.Refinement.EncodeWithCovered
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.R3StepExistingPure
import Symbolic.Proofs.Swarm.CREF.TR.SendRetCoinsCliPureA
import Symbolic.Proofs.Swarm.SharedLowHelpers

/-!
# Canonical Session Record Injectivity

Proves that `slots_RecordCanonical_Q slots_NonEmptyV1Q` uniquely determines the decoded
`Session (List (BitVec 8))` from its serialized record bytes across acknowledged and pending
PQXDH sessions (`recordCanonical_Q_inj`).
-/

public section

set_option autoImplicit false

namespace Symbolic.Swarm.CREF.Cli.Slots
open Symbolic.Swarm.CREF.CliPure

open CryptoGames CryptoGames.LibsignalSession CryptoGames.LibsignalSessionApi
open CryptoVerification.LibsignalProtoCodec
open CryptoVerification.E2E CryptoVerification.E2E.Record CryptoVerification.E2E.RecordX
open DY.Libsignal (HwBytes)
open DY.Libsignal.Refinement (PbValue encodeField paddedVarint)
open DY.Libsignal.TripleRatchet.Refinement
open Swarm.Phase0WholeFunctionBridge
  (paddedVarint_zero_eq_encodeVarint u32Field_eq_uint32Field
    bytesField_eq_record_bytesField senderChainToChainRec receiverChainToChainRec)
open Symbolic.Swarm.CREF Symbolic.Swarm.CREF.CliPure
open Symbolic.Swarm.CREF.TR.Pure (slots_RecordCanonical_Q slots_NonEmptyV1Q)
open Symbolic.Swarm.CREF.CliPure.TR.SendRetCoinsCliPure (sessionToRecordRecPending)

/-! ## Generic optional protobuf-field injectivity -/

private def optPbField (tag : Nat) : Option PbValue → List (Nat × PbValue)
  | none => []
  | some v => [(tag, v)]

private theorem pbOk_optPbField (tag : Nat) (ov : Option PbValue)
    (hok : ∀ v, ov = some v → PbOk (tag, v)) :
    ∀ x ∈ optPbField tag ov, PbOk x := by
  cases ov with
  | none => simp [optPbField]
  | some v => simp [optPbField, hok v rfl]

private theorem filter_optPbField (tag t : Nat) (ov : Option PbValue) :
    (optPbField tag ov).filter (fun x => decide (x.1 = t)) =
      if tag = t then optPbField tag ov else [] := by
  cases ov <;> by_cases h : tag = t <;> simp [optPbField, h]

private theorem optPbField_inj {tag : Nat} {a b : Option PbValue}
    (h : optPbField tag a = optPbField tag b) : a = b := by
  cases a <;> cases b <;> simp [optPbField] at h ⊢; exact h

private theorem pbFields_optU32 (tag : Nat) (ov : Option (BitVec 32))
    (htag : tag * 8 < 2 ^ 64 := by decide) :
    pbFields (optPbField tag (ov.map (.varint ·.toNat))) = optUint32Field tag ov := by
  cases ov with
  | none => rfl
  | some v =>
    unfold optPbField optUint32Field pbFields
    simp only [Option.map_some, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    unfold encodeField encodeKey; dsimp [WireType.toNat]
    rw [paddedVarint_zero_eq_encodeVarint (tag * 8) htag,
        paddedVarint_zero_eq_encodeVarint v.toNat (by have := v.isLt; omega)]
    rw [show BitVec.ofNat 64 v.toNat = v.setWidth 64 from
      BitVec.eq_of_toNat_eq (by have := v.isLt; simp [BitVec.toNat_setWidth])]

private theorem pbFields_u32 (tag : Nat) (v : BitVec 32) (htag : tag * 8 < 2 ^ 64 := by decide) :
    pbFields (optPbField tag (if v = 0#32 then none else some (.varint v.toNat))) =
      CryptoVerification.E2E.Record.uint32Field tag v := by
  rw [← u32Field_eq_uint32Field tag v htag]
  unfold DY.Libsignal.Composed.Refinement.u32Field
  by_cases hv : v = 0#32 <;> simp [hv, optPbField, pbFields]

private theorem pbFields_int32 (tag : Nat) (v : BitVec 32) (htag : tag * 8 < 2 ^ 64 := by decide) :
    pbFields (optPbField tag (if v = 0#32 then none else some (.varint (v.signExtend 64).toNat))) =
      CryptoVerification.E2E.Record.int32Field tag v := by
  unfold CryptoVerification.E2E.Record.int32Field
  by_cases hv : v = 0#32
  · subst hv; rfl
  · have hv0 : v ≠ 0 := hv
    simp only [hv, hv0, ↓reduceIte, optPbField, pbFields, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
    unfold encodeField encodeKey; dsimp [WireType.toNat]
    rw [paddedVarint_zero_eq_encodeVarint (tag * 8) htag,
        paddedVarint_zero_eq_encodeVarint (v.signExtend 64).toNat (v.signExtend 64).isLt]; simp

private theorem pbFields_bytes (tag : Nat) (b : HwBytes)
    (hlen : b.length < 2 ^ 64) (htag : tag * 8 + 2 < 2 ^ 64 := by decide) :
    pbFields (optPbField tag (if b = [] then none else some (.bytes b))) =
      CryptoVerification.E2E.Record.bytesField tag b := by
  rw [← bytesField_eq_record_bytesField tag b hlen htag]
  unfold DY.Libsignal.Composed.Refinement.bytesField
  by_cases hb : b = [] <;> simp [hb, optPbField, pbFields]

private theorem signExtend64_toNat_inj {v₁ v₂ : BitVec 32}
    (h : (v₁.signExtend 64).toNat = (v₂.signExtend 64).toNat) : v₁ = v₂ := by
  have hval : ∀ v : BitVec 32, (v.signExtend 64).toNat =
      if 2 * v.toNat < 2 ^ 32 then v.toNat else v.toNat + (2 ^ 64 - 2 ^ 32) := fun v => by
    change ((if 2 * v.toNat < 2 ^ 32 then (v.toNat : Int) else (v.toNat : Int) - (2 ^ 32 : Nat)) %
      (2 ^ 64 : Int)).toNat = _
    have hlt := v.isLt; split_ifs with hc
    · rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
    · rw [show (v.toNat : Int) - (2 ^ 32 : Nat) =
          ((v.toNat + (2 ^ 64 - 2 ^ 32) : Nat) : Int) - (2 ^ 64 : Int) by omega,
        Int.sub_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]; omega
  rw [hval v₁, hval v₂] at h; have := v₁.isLt; have := v₂.isLt
  apply BitVec.eq_of_toNat_eq; split_ifs at h <;> omega

/-! ## Key, chain, and pending pre-key injectivity -/

private theorem pk_ser_inj {pk₁ pk₂ : PublicKey} (h : pk₁.serialize = pk₂.serialize) : pk₁ = pk₂ := by
  cases pk₁; cases pk₂; simp [PublicKey.serialize] at h; exact congrArg PublicKey.mk (Subtype.ext h)

private theorem ik_ser_inj {ik₁ ik₂ : IdentityKey} (h : ik₁.serialize = ik₂.serialize) : ik₁ = ik₂ := by
  cases ik₁; cases ik₂; exact congrArg IdentityKey.mk (pk_ser_inj h)

private theorem encPendingPreKey_inj {p₁ p₂ : PendingPreKey}
    (hts₁ : p₁.timestamp = 0#64) (hts₂ : p₂.timestamp = 0#64)
    (h : encPendingPreKey p₁ = encPendingPreKey p₂) : p₁ = p₂ := by
  let f (p : PendingPreKey) := optPbField 1 (p.preKeyId.map (.varint ·.toNat)) ++
    optPbField 2 (if p.baseKey.serialize = [] then none else some (.bytes p.baseKey.serialize)) ++
    optPbField 3 (if p.signedPreKeyId = 0#32 then none else some (.varint (p.signedPreKeyId.signExtend 64).toNat))
  have henc : ∀ p : PendingPreKey, p.timestamp = 0#64 → encPendingPreKey p = pbFields (f p) := fun p hts => by
    unfold encPendingPreKey f
    rw [hts, show CryptoVerification.E2E.Record.uint64Field 4 0#64 = [] from rfl, List.append_nil]
    simp only [pbFields, List.flatMap_append]
    exact congrArg₂ (· ++ ·)
      (congrArg₂ (· ++ ·) (pbFields_optU32 1 _).symm (pbFields_bytes 2 _ (by simp [PublicKey.serialize])).symm)
      (pbFields_int32 3 _).symm
  have hok : ∀ p, ∀ x ∈ f p, PbOk x := fun p x hx => by
    simp only [f, List.mem_append] at hx
    rcases hx with (hx | hx) | hx
    · exact pbOk_optPbField _ _ (fun v hv => by
        rcases Option.map_eq_some_iff.mp hv with ⟨_, _, rfl⟩; exact trivial) x hx
    · exact pbOk_optPbField _ _ (fun v hv => by
        split_ifs at hv; cases hv; exact trivial) x hx
    · exact pbOk_optPbField _ _ (fun v hv => by
        split_ifs at hv; cases hv; exact trivial) x hx
  have hl := _root_.Symbolic.Proofs.Swarm.SharedLowHelpers.pbFields_inj (hok p₁) (hok p₂)
    ((henc p₁ hts₁).symm.trans (h.trans (henc p₂ hts₂)))
  have h1 := optPbField_inj (by
    simpa only [f, List.filter_append, filter_optPbField, ↓reduceIte, Nat.reduceEqDiff, List.append_nil]
      using congrArg (List.filter (fun x => decide (x.1 = 1))) hl)
  have h2 := optPbField_inj (by
    simpa only [f, List.filter_append, filter_optPbField, ↓reduceIte, Nat.reduceEqDiff,
      List.append_nil, List.nil_append] using congrArg (List.filter (fun x => decide (x.1 = 2))) hl)
  have h3 := optPbField_inj (by
    simpa only [f, List.filter_append, filter_optPbField, ↓reduceIte, Nat.reduceEqDiff,
      List.append_nil, List.nil_append] using congrArg (List.filter (fun x => decide (x.1 = 3))) hl)
  have hpk : p₁.preKeyId = p₂.preKeyId := by
    rcases hp₁ : p₁.preKeyId with _ | a <;> rcases hp₂ : p₂.preKeyId with _ | b <;>
      simp [hp₁, hp₂] at h1 ⊢
    exact BitVec.eq_of_toNat_eq h1
  have hbk : p₁.baseKey = p₂.baseKey := by
    have hb₁ : p₁.baseKey.serialize ≠ [] := by simp [PublicKey.serialize]
    have hb₂ : p₂.baseKey.serialize ≠ [] := by simp [PublicKey.serialize]
    simp only [hb₁, hb₂, ↓reduceIte, Option.some.injEq, PbValue.bytes.injEq] at h2
    exact pk_ser_inj h2
  have hspk : p₁.signedPreKeyId = p₂.signedPreKeyId := by
    by_cases hs₁ : p₁.signedPreKeyId = 0#32 <;> by_cases hs₂ : p₂.signedPreKeyId = 0#32 <;>
      simp [hs₁, hs₂] at h3 ⊢; exact signExtend64_toNat_inj h3
  cases p₁; cases p₂; dsimp at hpk hspk hbk hts₁ hts₂
  subst hpk hspk hbk; rw [hts₁, hts₂]

private theorem encPendingKyber_inj {k₁ k₂ : PendingKyberPreKey}
    (hlen₁ : k₁.ciphertext.length < 2 ^ 64) (hlen₂ : k₂.ciphertext.length < 2 ^ 64)
    (h : encPendingKyber k₁ = encPendingKyber k₂) : k₁ = k₂ := by
  let f (k : PendingKyberPreKey) :=
    optPbField 1 (if k.preKeyId = 0#32 then none else some (.varint k.preKeyId.toNat)) ++
    optPbField 2 (if k.ciphertext = [] then none else some (.bytes k.ciphertext))
  have henc : ∀ k : PendingKyberPreKey, k.ciphertext.length < 2 ^ 64 →
      encPendingKyber k = pbFields (f k) := fun k hl => by
    unfold encPendingKyber f; simp only [pbFields, List.flatMap_append]
    exact congrArg₂ (· ++ ·) (pbFields_u32 1 _).symm (pbFields_bytes 2 _ hl).symm
  have hok : ∀ k, ∀ x ∈ f k, PbOk x := fun k x hx => by
    rcases List.mem_append.mp hx with hx | hx
    · exact pbOk_optPbField _ _ (fun v hv => by
        split_ifs at hv; cases hv; exact trivial) x hx
    · exact pbOk_optPbField _ _ (fun v hv => by
        split_ifs at hv; cases hv; exact trivial) x hx
  have hl := _root_.Symbolic.Proofs.Swarm.SharedLowHelpers.pbFields_inj (hok k₁) (hok k₂)
    ((henc k₁ hlen₁).symm.trans (h.trans (henc k₂ hlen₂)))
  have h1 := optPbField_inj (by
    simpa only [f, List.filter_append, filter_optPbField, ↓reduceIte, Nat.reduceEqDiff, List.append_nil]
      using congrArg (List.filter (fun x => decide (x.1 = 1))) hl)
  have h2 := optPbField_inj (by
    simpa only [f, List.filter_append, filter_optPbField, ↓reduceIte, Nat.reduceEqDiff, List.nil_append]
      using congrArg (List.filter (fun x => decide (x.1 = 2))) hl)
  have hpk : k₁.preKeyId = k₂.preKeyId := by
    by_cases hp₁ : k₁.preKeyId = 0#32 <;> by_cases hp₂ : k₂.preKeyId = 0#32 <;>
      simp [hp₁, hp₂] at h1 ⊢; exact BitVec.eq_of_toNat_eq h1
  have hct : k₁.ciphertext = k₂.ciphertext := by
    by_cases hc₁ : k₁.ciphertext = [] <;> by_cases hc₂ : k₂.ciphertext = [] <;> simp_all
  cases k₁; cases k₂; dsimp at hpk hct; subst hpk hct; rfl

/-! ## Session uniqueness -/

theorem normPending_sessionToRecordRecPending (s : Session (List (BitVec 8))) :
    TR.normPending (sessionToRecordRecPending s) = sessionToRecordRecPending s := by
  unfold TR.normPending sessionToRecordRecPending
  cases hp : s.pendingPreKey <;> cases hk : s.pendingKyberPreKey <;> simp [TR.normPendingS]

/-- Any two sessions satisfying `slots_RecordCanonical_Q slots_NonEmptyV1Q` on the same serialized
record bytes `bs` are equal. -/
theorem recordCanonical_Q_inj {bs : List (BitVec 8)}
    {s₁ s₂ : Session (List (BitVec 8))} (h₁ : slots_RecordCanonical_Q slots_NonEmptyV1Q bs s₁)
    (h₂ : slots_RecordCanonical_Q slots_NonEmptyV1Q bs s₂) : s₁ = s₂ := by
  have hb₁ : bs = DY.Libsignal.Composed.Refinement.recordBytes (sessionToRecordRecPending s₁) :=
    h₁.1.trans (TR.SendRetCoinsCliPure.recordBytes_sessionToRecordRecPending_of_canonical_Q h₁).symm
  have hb₂ : bs = DY.Libsignal.Composed.Refinement.recordBytes (sessionToRecordRecPending s₂) :=
    h₂.1.trans (TR.SendRetCoinsCliPure.recordBytes_sessionToRecordRecPending_of_canonical_Q h₂).symm
  have hnorm : TR.normPending (sessionToRecordRecPending s₁) =
      TR.normPending (sessionToRecordRecPending s₂) :=
    TR.recordBytes_injective (hb₁.symm.trans hb₂)
  rw [normPending_sessionToRecordRecPending, normPending_sessionToRecordRecPending] at hnorm
  have hcur := congrArg (·.current) hnorm
  obtain ⟨_, ⟨⟨_, _, hrepr₁⟩, _, hsx₁, hsp₁⟩, _⟩ := h₁; cases Option.some.inj hsx₁
  obtain ⟨_, ⟨⟨_, _, hrepr₂⟩, _, hsx₂, hsp₂⟩, _⟩ := h₂; cases Option.some.inj hsx₂
  have hppk : s₁.pendingPreKey = s₂.pendingPreKey := by
    have hp := congrArg (·.pendingPreKey) hcur; dsimp [sessionToRecordRecPending] at hp
    rcases hp₁ : s₁.pendingPreKey with _ | p₁ <;> rcases hp₂ : s₂.pendingPreKey with _ | p₂ <;>
      simp [hp₁, hp₂] at hp ⊢
    exact encPendingPreKey_inj (hsp₁.2.1 p₁ hp₁) (hsp₂.2.1 p₂ hp₂) hp
  have hpkp : s₁.pendingKyberPreKey = s₂.pendingKyberPreKey := by
    have hk := congrArg (·.pendingKyberPreKey) hcur; dsimp [sessionToRecordRecPending] at hk
    rcases hk₁ : s₁.pendingKyberPreKey with _ | k₁ <;> rcases hk₂ : s₂.pendingKyberPreKey with _ | k₂ <;>
      simp [hk₁, hk₂] at hk ⊢
    exact encPendingKyber_inj (by have := hsp₁.2.2.1 k₁ hk₁; omega)
      (by have := hsp₂.2.2.1 k₂ hk₂; omega) hk
  have hsc : s₁.state.senderChain = s₂.state.senderChain := by
    have hs := congrArg (·.senderChain) hcur
    dsimp [sessionToRecordRecPending, Swarm.Phase0WholeFunctionBridge.sessionToSessionRec] at hs
    rcases hsc₁ : s₁.state.senderChain with _ | ⟨⟨pub₁, ⟨priv₁⟩⟩, ⟨ck₁, idx₁⟩⟩ <;>
      rcases hsc₂ : s₂.state.senderChain with _ | ⟨⟨pub₂, ⟨priv₂⟩⟩, ⟨ck₂, idx₂⟩⟩ <;>
      simp [hsc₁, hsc₂, senderChainToChainRec] at hs ⊢
    rcases hs with ⟨hpub, hpriv, ⟨rfl, hck⟩⟩
    exact ⟨⟨pk_ser_inj hpub, Subtype.ext hpriv⟩,
      _root_.Proofs.libsignal.RngG.CliPure.R3.keyToBytes32_inj' hck, rfl⟩
  have hrc : s₁.state.receiverChains = s₂.state.receiverChains := by
    have hr := congrArg (·.receiverChains) hcur
    dsimp [sessionToRecordRecPending, Swarm.Phase0WholeFunctionBridge.sessionToSessionRec] at hr
    refine (List.map_injective_iff.mpr fun rc₁ rc₂ h => ?_) hr
    rcases rc₁ with ⟨rk₁, ck₁, mks₁⟩; rcases rc₂ with ⟨rk₂, ck₂, mks₂⟩
    have hrk := pk_ser_inj (congrArg (·.senderRatchetKey) h)
    have hck : ck₁ = ck₂ := by
      have h' := congrArg (·.chainKey) h; dsimp [receiverChainToChainRec] at h'
      rcases ck₁ with _ | ⟨k₁, i₁⟩ <;> rcases ck₂ with _ | ⟨k₂, i₂⟩ <;> simp at h' ⊢
      exact ⟨_root_.Proofs.libsignal.RngG.CliPure.R3.keyToBytes32_inj' h'.2, h'.1⟩
    have hmks : mks₁ = mks₂ := (List.map_injective_iff.mpr fun a b hab => by
      cases a; cases b; simp only [Prod.mk.injEq] at hab; rcases hab with ⟨rfl, rfl⟩; rfl)
      (congrArg (·.messageKeys) h)
    subst hrk hck hmks; rfl
  have hrem : s₁.state.remoteIdentity = s₂.state.remoteIdentity := by
    have hr := congrArg (·.remoteIdentityPublic) hcur
    dsimp [sessionToRecordRecPending, Swarm.Phase0WholeFunctionBridge.sessionToSessionRec] at hr
    rcases hr₁ : s₁.state.remoteIdentity with _ | k₁ <;> rcases hr₂ : s₂.state.remoteIdentity with _ | k₂
    · rfl
    · simp [hr₁, hr₂, IdentityKey.serialize, PublicKey.serialize] at hr
    · simp [hr₁, hr₂, IdentityKey.serialize, PublicKey.serialize] at hr
    · simp only [hr₁, hr₂, Option.map_some, Option.getD_some] at hr
      exact congrArg some (ik_ser_inj hr)
  have hflag : s₁.state.pendingPreKey = s₂.state.pendingPreKey := by
    change s₁.state.pendingPreKey = s₂.state.pendingPreKey
    rw [(hrepr₁ s₁ rfl).2.2.1, (hrepr₂ s₂ rfl).2.2.1, hppk]
  have hver := congrArg (·.sessionVersion) hcur
  have hloc := ik_ser_inj (congrArg (·.localIdentityPublic) hcur)
  have hrk := _root_.Proofs.libsignal.RngG.CliPure.R3.keyToBytes32_inj' (congrArg (·.rootKey) hcur)
  have hpct := congrArg (·.previousCounter) hcur
  have hpq := congrArg (·.pqRatchetState) hcur
  have hrreg := congrArg (·.remoteRegistrationId) hcur
  have hlreg := congrArg (·.localRegistrationId) hcur
  have habk := congrArg (·.aliceBaseKey) hcur
  rcases s₁ with ⟨⟨_, _, _, _, _, _, _, _, _⟩, _, _, _, _, _⟩
  rcases s₂ with ⟨⟨_, _, _, _, _, _, _, _, _⟩, _, _, _, _, _⟩
  dsimp at hver hloc hrem hrk hpct hsc hrc hflag hpq hppk hpkp hlreg hrreg habk
  subst hver hloc hrem hrk hpct hsc hrc hflag hpq hppk hpkp hlreg hrreg habk; rfl

end Symbolic.Swarm.CREF.Cli.Slots
