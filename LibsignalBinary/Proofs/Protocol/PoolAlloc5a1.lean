/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Protocol.PoolAlloc5a -- proof-setup: allow-public-import

/-!
# `SessionStructure` & `RecordStructure` Round-Trip and `128 MiB` Budget Bridge (`Protocol.PoolAlloc5a1`)

Completes the pure protobuf round-trip (`sessDec_encodeRecordStructure`) and proves
`poolDeserializeBounded_encodeRecordStructure` (`[EXTDEPS-CONTRACT-SYNC-10]`) for pooled `P055`
`SessionRecord::deserialize` ([LibsignalBinary](../../../README.md)).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.PoolAlloc5a1

open CryptoVerification.LibsignalProtoCodec (WireType)
open LibsignalBinary.Proofs.Protocol.DefsLayout (ProtoMessageKeyData ProtoChainData
  ProtoPendingPreKeyData ProtoPendingKyberData ProtoSessionData)
open LibsignalBinary.Proofs.Protocol.SessionEncode1 (encodeProto3U32 encodeProto3I32
  encodeProto3U64 encodeProto3Bytes encodeOptU32 encodeDelimited encodeMessageKey encodeChainKey
  encodeOptChainKey encodeMessageKeyList encodeChainRaw encodeOptChain encodeChainList
  encodePendingPreKey encodeOptPendingPreKey encodePendingKyber encodeOptPendingKyber
  encodeSessionStructure encodePrevSessions encodeRecordStructure)
open LibsignalBinary.Proofs.Protocol.SessionMerge1a (emptyChain emptyPendingPreKey
  emptyPendingKyber emptySessionData mergeChainField mergeChain mergePendingPreKeyField
  mergePendingKyberField mergeSessionStructureField)
open LibsignalBinary.Proofs.Protocol.SessionRecord1 (FILE_CAP mergeRecordField sessDec)
open LibsignalBinary.Proofs.Protocol.PoolAlloc3 (CODEC_POOL_PHYS CODEC_POOL_SLOTS)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5a (DESER_WARMUP_PHYS DESER_WARMUP_SLOTS64
  freshVecCap poolAllocPhys poolAllocSlots64 bytesValPoolPhys bytesValPoolSlots64
  grow104FreshPoolPhys grow104FreshPoolSlots64 grow104AnyPoolPhys grow104AnyPoolSlots64
  grow24AnyPoolPhys grow24AnyPoolSlots64 chainFreshFieldPhys chainFreshFieldSlots64
  ppkPoolFieldPhys ppkPoolFieldSlots64 pkbPoolFieldPhys pkbPoolFieldSlots64
  ssPoolFieldPhys ssPoolFieldSlots64 recordPoolFieldPhys recordPoolFieldSlots64
  recordPoolDecodePhys recordPoolDecodeSlots64 PoolDeserializeBounded
  spqrEncodeVarint_len_le_11 spqrEncodeVarint_pos mergeBytes_spqr_encode
  bytesMergePool_spqr_encode LoopStepBound loopStepBound_nil loopStepBound_cons_key
  delimited_of_loopStepBound peel_u32 peel_i32 peel_u64 peel_optU32 peel_bytes
  bytesValPool_le_of_le64 loopStepBound_mono grow104FreshRangePhys grow104FreshRangeSlots64
  encodeChainRaw_step)

/-! ## 1. Logarithmic Power-of-2 Doubling Bounds for `grow104FreshRange` (Zero Quadratic Eval) -/

private theorem grow104FreshRange_mono_len (start : Nat) :
    ∀ {a b : Nat}, a ≤ b →
      grow104FreshRangePhys start a ≤ grow104FreshRangePhys start b ∧
      grow104FreshRangeSlots64 start a ≤ grow104FreshRangeSlots64 start b
  | 0, _, _ => ⟨Nat.zero_le _, Nat.zero_le _⟩
  | a + 1, 0, h => absurd h (Nat.not_succ_le_zero a)
  | _ + 1, _ + 1, h => by
    obtain ⟨hp, hs⟩ := grow104FreshRange_mono_len (start + 1) (Nat.le_of_succ_le_succ h)
    exact ⟨Nat.add_le_add_left hp _, Nat.add_le_add_left hs _⟩

private theorem grow104FreshRange_add (start a b ab sa : Nat)
    (hab : ab = a + b) (hsa : sa = start + a) :
    grow104FreshRangePhys start ab =
      grow104FreshRangePhys start a + grow104FreshRangePhys sa b ∧
    grow104FreshRangeSlots64 start ab =
      grow104FreshRangeSlots64 start a + grow104FreshRangeSlots64 sa b := by
  subst hab; subst hsa
  induction a generalizing start with
  | zero => simp [grow104FreshRangePhys, grow104FreshRangeSlots64]
  | succ k ih =>
    obtain ⟨hp, hs⟩ := ih (start + 1)
    simp only [Nat.succ_add, grow104FreshRangePhys, grow104FreshRangeSlots64]
    rw [show start + (k + 1) = start + 1 + k by omega]
    exact ⟨by omega, by omega⟩

private theorem freshVecCap_stay_zero_cost (c : Nat) :
    ∀ (d start : Nat), freshVecCap start = c → start + d ≤ c →
      freshVecCap (start + d) = c ∧
      grow104FreshRangePhys start d = 0 ∧
      grow104FreshRangeSlots64 start d = 0
  | 0, start, hc, _ => ⟨by simpa using hc, rfl, rfl⟩
  | d + 1, start, hc, hle => by
    have hnec : start ≠ c := by omega
    have hne : start ≠ freshVecCap start := by omega
    have hc1 : freshVecCap (start + 1) = c := by rw [freshVecCap]; simp only [hc, hnec, ↓reduceIte]
    obtain ⟨hcf, hp, hs⟩ := freshVecCap_stay_zero_cost c d (start + 1) hc1 (by omega)
    rw [show start + (d + 1) = (start + 1) + d by omega]
    exact ⟨hcf,
      by unfold grow104FreshRangePhys grow104FreshPoolPhys; simp only [hne, ↓reduceIte, hp, Nat.zero_add],
      by unfold grow104FreshRangeSlots64 grow104FreshPoolSlots64; simp only [hne, ↓reduceIte, hs, Nat.zero_add]⟩

private theorem freshVecCap_double_block {c c2 : Nat} (hc4 : 4 ≤ c) (hc2 : c2 = 2 * c)
    (hcap : freshVecCap c = c) :
    freshVecCap c2 = c2 ∧
    grow104FreshRangePhys c c = poolAllocPhys (104 * c2) ∧
    grow104FreshRangeSlots64 c c = poolAllocSlots64 (104 * c2) := by
  subst hc2
  have hc0 : c ≠ 0 := by omega
  have hc1 : freshVecCap (c + 1) = 2 * c := by rw [freshVecCap]; simp only [hcap, hc0, ↓reduceIte]
  obtain ⟨hcf, hp0, hs0⟩ := freshVecCap_stay_zero_cost (2 * c) (c - 1) (c + 1) hc1 (by omega)
  rw [show (c + 1) + (c - 1) = 2 * c by omega] at hcf
  have hlen : c = (c - 1) + 1 := by omega
  have hmax : Nat.max 4 (2 * c) = 2 * c := Nat.max_eq_right (by omega)
  refine ⟨hcf, ?_, ?_⟩
  · conv_lhs => arg 2; rw [hlen]
    unfold grow104FreshRangePhys grow104FreshPoolPhys
    simp only [hcap, ↓reduceIte, hmax, hp0, Nat.add_zero]
  · conv_lhs => arg 2; rw [hlen]
    unfold grow104FreshRangeSlots64 grow104FreshPoolSlots64
    simp only [hcap, ↓reduceIte, hmax, hs0, Nat.add_zero]

theorem grow104FreshRange_le_of_le2000 {n : Nat} (hn : n ≤ 2000) :
    grow104FreshRangePhys 0 n ≤ 1096896 ∧
    grow104FreshRangeSlots64 0 n ≤ 2560 := by
  have h0_4 : freshVecCap 4 = 4 ∧ grow104FreshRangePhys 0 4 = poolAllocPhys (104 * 4) ∧
      grow104FreshRangeSlots64 0 4 = poolAllocSlots64 (104 * 4) := by decide
  obtain ⟨hc8, hp4, hs4⟩ := freshVecCap_double_block (c := 4) (c2 := 8) (by decide) rfl h0_4.1
  obtain ⟨hc16, hp8, hs8⟩ := freshVecCap_double_block (c := 8) (c2 := 16) (by decide) rfl hc8
  obtain ⟨hc32, hp16, hs16⟩ := freshVecCap_double_block (c := 16) (c2 := 32) (by decide) rfl hc16
  obtain ⟨hc64, hp32, hs32⟩ := freshVecCap_double_block (c := 32) (c2 := 64) (by decide) rfl hc32
  obtain ⟨hc128, hp64, hs64⟩ := freshVecCap_double_block (c := 64) (c2 := 128) (by decide) rfl hc64
  obtain ⟨hc256, hp128, hs128⟩ := freshVecCap_double_block (c := 128) (c2 := 256) (by decide) rfl hc128
  obtain ⟨hc512, hp256, hs256⟩ := freshVecCap_double_block (c := 256) (c2 := 512) (by decide) rfl hc256
  obtain ⟨hc1024, hp512, hs512⟩ := freshVecCap_double_block (c := 512) (c2 := 1024) (by decide) rfl hc512
  obtain ⟨_, hp1024, hs1024⟩ := freshVecCap_double_block (c := 1024) (c2 := 2048) (by decide) rfl hc1024
  obtain ⟨hm_p, hm_s⟩ := grow104FreshRange_mono_len 0 (a := n) (b := 2048) (by omega)
  obtain ⟨e1, f1⟩ := grow104FreshRange_add 0 4 2044 2048 4 rfl rfl
  obtain ⟨e2, f2⟩ := grow104FreshRange_add 4 4 2040 2044 8 rfl rfl
  obtain ⟨e3, f3⟩ := grow104FreshRange_add 8 8 2032 2040 16 rfl rfl
  obtain ⟨e4, f4⟩ := grow104FreshRange_add 16 16 2016 2032 32 rfl rfl
  obtain ⟨e5, f5⟩ := grow104FreshRange_add 32 32 1984 2016 64 rfl rfl
  obtain ⟨e6, f6⟩ := grow104FreshRange_add 64 64 1920 1984 128 rfl rfl
  obtain ⟨e7, f7⟩ := grow104FreshRange_add 128 128 1792 1920 256 rfl rfl
  obtain ⟨e8, f8⟩ := grow104FreshRange_add 256 256 1536 1792 512 rfl rfl
  obtain ⟨e9, f9⟩ := grow104FreshRange_add 512 512 1024 1536 1024 rfl rfl
  have hv : poolAllocPhys (104 * 4) + poolAllocPhys (104 * 8) + poolAllocPhys (104 * 16) +
      poolAllocPhys (104 * 32) + poolAllocPhys (104 * 64) + poolAllocPhys (104 * 128) +
      poolAllocPhys (104 * 256) + poolAllocPhys (104 * 512) + poolAllocPhys (104 * 1024) +
      poolAllocPhys (104 * 2048) = 1096896 ∧
      poolAllocSlots64 (104 * 4) + poolAllocSlots64 (104 * 8) + poolAllocSlots64 (104 * 16) +
      poolAllocSlots64 (104 * 32) + poolAllocSlots64 (104 * 64) + poolAllocSlots64 (104 * 128) +
      poolAllocSlots64 (104 * 256) + poolAllocSlots64 (104 * 512) +
      poolAllocSlots64 (104 * 1024) + poolAllocSlots64 (104 * 2048) = 2560 := by decide
  have hp_eq : grow104FreshRangePhys 0 2048 = 1096896 := by
    rw [e1, e2, e3, e4, e5, e6, e7, e8, e9, h0_4.2.1, hp4, hp8, hp16, hp32, hp64, hp128, hp256,
      hp512, hp1024]
    simp only [← Nat.add_assoc]
    exact hv.1
  have hs_eq : grow104FreshRangeSlots64 0 2048 = 2560 := by
    rw [f1, f2, f3, f4, f5, f6, f7, f8, f9, h0_4.2.2, hs4, hs8, hs16, hs32, hs64, hs128, hs256,
      hs512, hs1024]
    simp only [← Nat.add_assoc]
    exact hv.2
  exact ⟨hp_eq ▸ hm_p, hs_eq ▸ hm_s⟩

/-! ## 2. `Pending*`, `Chain`, `SessionStructure`, & `RecordStructure` Round-Trip -/

theorem encodePendingPreKey_step (depth : Nat) (p : ProtoPendingPreKeyData) (hb : p.baseKey.length ≤ 64) :
    LoopStepBound (mergePendingPreKeyField depth) ppkPoolFieldPhys ppkPoolFieldSlots64
      emptyPendingPreKey (encodePendingPreKey p) p 768 10 := by
  have hnil : encodePendingPreKey p = encodeOptU32 0x08#8 p.preKeyId ++
      (encodeProto3Bytes 0x12#8 p.baseKey ++ (encodeProto3I32 0x18#8 p.signedPreKeyId ++
        (encodeProto3U64 0x20#8 p.timestamp ++ []))) := by simp [encodePendingPreKey, List.append_assoc]
  rw [hnil]
  have h4 := peel_u64 0x20#8 4 (by decide) (by decide) rfl
    (fun (s : ProtoPendingPreKeyData) v => { s with timestamp := v }) p.timestamp
    (st := { p with timestamp := 0#64 }) (fun _ => rfl) (fun _ => rfl) (fun _ => ⟨rfl, rfl⟩)
    (by
      have heq : ({ { p with timestamp := 0#64 } with timestamp := p.timestamp } :
          ProtoPendingPreKeyData) = p := by cases p; rfl
      rw [heq]; exact loopStepBound_nil (mergePendingPreKeyField depth) ppkPoolFieldPhys ppkPoolFieldSlots64 p)
  have h3 := peel_i32 0x18#8 3 (by decide) (by decide) rfl
    (fun (s : ProtoPendingPreKeyData) v => { s with signedPreKeyId := v }) p.signedPreKeyId
    (st := { p with signedPreKeyId := 0#32, timestamp := 0#64 }) (fun _ => rfl)
    (fun _ => rfl) (fun _ => ⟨rfl, rfl⟩) h4
  have h2 := peel_bytes 0x12#8 2 (by decide) (by decide) rfl
    (fun (s : ProtoPendingPreKeyData) v => { s with baseKey := v }) p.baseKey (by omega)
    (st := { p with baseKey := [], signedPreKeyId := 0#32, timestamp := 0#64 }) rfl
    (fun _ => rfl) (fun _ => ⟨rfl, rfl⟩) h3
  have h1 := peel_optU32 0x08#8 1 (by decide) (by decide) rfl
    (fun (s : ProtoPendingPreKeyData) v => { s with preKeyId := v }) p.preKeyId
    (st := emptyPendingPreKey) rfl (fun _ => rfl) (fun _ => ⟨rfl, rfl⟩) h2
  obtain ⟨pb, sb⟩ := bytesValPool_le_of_le64 hb
  exact loopStepBound_mono h1 (by omega) (by omega)

private theorem bytesValPool_general_le (n : Nat) :
    bytesValPoolPhys n ≤ 6 * n + 49152 ∧ bytesValPoolSlots64 n ≤ 512 := by
  by_cases h0 : n = 0
  · simp [bytesValPoolPhys, bytesValPoolSlots64, h0]
  · by_cases h64 : n ≤ 64
    · simp [bytesValPoolPhys, bytesValPoolSlots64, h0, h64]
    · simp only [bytesValPoolPhys, bytesValPoolSlots64, h0, h64, ↓reduceIte]; omega

theorem encodePendingKyber_step (depth : Nat) (p : ProtoPendingKyberData) (hc : p.ciphertext.length ≤ 2048) :
    LoopStepBound (mergePendingKyberField depth) pkbPoolFieldPhys pkbPoolFieldSlots64
      emptyPendingKyber (encodePendingKyber p) p 61440 512 := by
  have hnil : encodePendingKyber p =
      encodeProto3U32 0x08#8 p.preKeyId ++ (encodeProto3Bytes 0x12#8 p.ciphertext ++ []) := by
    simp [encodePendingKyber]
  rw [hnil]
  have h2 := peel_bytes 0x12#8 2 (by decide) (by decide) rfl
    (fun (s : ProtoPendingKyberData) v => { s with ciphertext := v }) p.ciphertext (by omega)
    (st := { p with ciphertext := [] }) rfl (fun _ => rfl) (fun _ => ⟨rfl, rfl⟩)
    (by
      have heq : ({ { p with ciphertext := [] } with ciphertext := p.ciphertext } :
          ProtoPendingKyberData) = p := by cases p; rfl
      rw [heq]; exact loopStepBound_nil (mergePendingKyberField depth) pkbPoolFieldPhys pkbPoolFieldSlots64 p)
  have h1 := peel_u32 0x08#8 1 (by decide) (by decide) rfl
    (fun (s : ProtoPendingKyberData) v => { s with preKeyId := v }) p.preKeyId
    (st := emptyPendingKyber) (fun _ => rfl) (fun _ => rfl) (fun _ => ⟨rfl, rfl⟩) h2
  obtain ⟨hp, hs⟩ := bytesValPool_general_le p.ciphertext.length
  exact loopStepBound_mono h1 (by omega) (by omega)

/-- Boundedness predicate on `ch : ProtoChainData` matching `[EXTDEPS-CONTRACT-SYNC-10]`. -/
@[expose] def ChainDeserBounded (ch : ProtoChainData) : Prop :=
  ch.senderRatchetKey.length ≤ 64 ∧
  ch.senderRatchetKeyPrivate.length ≤ 64 ∧
  (∀ ck, ch.chainKey = some ck → ck.key.length ≤ 64) ∧
  ch.messageKeys.length ≤ 2000 ∧
  (∀ mk ∈ ch.messageKeys, mk.cipherKey.length ≤ 64 ∧ mk.macKey.length ≤ 64 ∧
    mk.iv.length ≤ 64 ∧ mk.seed.length ≤ 64)

/-- Boundedness predicate on `sd : ProtoSessionData` matching `[EXTDEPS-CONTRACT-SYNC-10]`. -/
@[expose] def SessionDataDeserBounded (sd : ProtoSessionData) : Prop :=
  sd.localIdentityPublic.length ≤ 64 ∧
  sd.remoteIdentityPublic.length ≤ 64 ∧
  sd.rootKey.length ≤ 64 ∧
  sd.aliceBaseKey.length ≤ 64 ∧
  sd.pqRatchetState.length ≤ 300000 ∧
  (∀ ppk, sd.pendingPreKey = some ppk → ppk.baseKey.length ≤ 64) ∧
  (∀ pkb, sd.pendingKyberPreKey = some pkb → pkb.ciphertext.length ≤ 2048) ∧
  sd.receiverChains.length ≤ 8 ∧
  (∀ ch, ch ∈ sd.receiverChains ∨ sd.senderChain = some ch → ChainDeserBounded ch)

private theorem p3b_len {t : BitVec 8} {bs : List (BitVec 8)} :
    (encodeProto3Bytes t bs).length ≤ bs.length + 12 := by
  unfold encodeProto3Bytes; split
  · simp
  · have := spqrEncodeVarint_len_le_11 (BitVec.ofNat 64 bs.length)
    simp only [List.length_append, List.length_singleton]; omega

private theorem p3u_len {t : BitVec 8} {v : BitVec 32} : (encodeProto3U32 t v).length ≤ 12 := by
  unfold encodeProto3U32; split
  · simp
  · have := spqrEncodeVarint_len_le_11 (v.zeroExtend 64)
    simp only [List.length_append, List.length_singleton]; omega

private theorem encodeMessageKeyList_len_le :
    ∀ (mks : List ProtoMessageKeyData),
      (∀ mk ∈ mks, mk.cipherKey.length ≤ 64 ∧ mk.macKey.length ≤ 64 ∧
        mk.iv.length ≤ 64 ∧ mk.seed.length ≤ 64) →
      (encodeMessageKeyList mks).length ≤ 330 * mks.length
  | [], _ => by simp [encodeMessageKeyList]
  | mk :: mks, hmks => by
    obtain ⟨hc, hm, hi, hs⟩ := hmks mk (List.mem_cons_self ..)
    have ih := encodeMessageKeyList_len_le mks (fun x hx => hmks x (List.mem_cons_of_mem _ hx))
    have hmk : (encodeMessageKey mk).length ≤ 316 := by
      unfold encodeMessageKey; simp only [List.length_append]
      have b1 := p3u_len (t := 0x08#8) (v := mk.index)
      have b2 := p3b_len (t := 0x12#8) (bs := mk.cipherKey)
      have b3 := p3b_len (t := 0x1a#8) (bs := mk.macKey)
      have b4 := p3b_len (t := 0x22#8) (bs := mk.iv)
      have b5 := p3b_len (t := 0x2a#8) (bs := mk.seed)
      omega
    have hv := spqrEncodeVarint_len_le_11 (BitVec.ofNat 64 (encodeMessageKey mk).length)
    simp only [encodeMessageKeyList, encodeDelimited, List.length_append, List.length_cons,
      List.length_nil]
    omega

private theorem encodeChainRaw_len_le {ch : ProtoChainData} (hch : ChainDeserBounded ch) :
    (encodeChainRaw ch).length ≤ 661000 := by
  obtain ⟨hsrk, hsrkp, hck, hmk_len, hmks⟩ := hch
  have hml := encodeMessageKeyList_len_le ch.messageKeys hmks
  have h1 := p3b_len (t := 0x0a#8) (bs := ch.senderRatchetKey)
  have h2 := p3b_len (t := 0x12#8) (bs := ch.senderRatchetKeyPrivate)
  have h3 : (encodeOptChainKey ch.chainKey).length ≤ 104 := by
    cases ho : ch.chainKey with
    | none => simp [encodeOptChainKey]
    | some ck =>
      have hk := hck ck ho
      have c1 := p3u_len (t := 0x08#8) (v := ck.index)
      have c2 := p3b_len (t := 0x12#8) (bs := ck.key)
      have hv := spqrEncodeVarint_len_le_11 (BitVec.ofNat 64 (encodeChainKey ck).length)
      simp only [encodeOptChainKey, encodeDelimited, encodeChainKey, List.length_append,
        List.length_singleton] at hv ⊢
      omega
  simp only [encodeChainRaw, List.length_append]; omega

private theorem encodeChainRaw_step_bounded (depth : Nat) {ch : ProtoChainData}
    (hch : ChainDeserBounded ch) :
    LoopStepBound (mergeChainField depth) (chainFreshFieldPhys depth) (chainFreshFieldSlots64 depth)
      emptyChain (encodeChainRaw ch) ch 7243200 82590 := by
  obtain ⟨hsrk, hsrkp, hck, hmk_len, hmks⟩ := hch
  have hstep := encodeChainRaw_step depth ch hsrk hsrkp hck hmks
  obtain ⟨hgp, hgs⟩ := grow104FreshRange_le_of_le2000 hmk_len
  exact loopStepBound_mono hstep (by omega) (by omega)

private theorem grow104Any_le_of_lt8 {i : Nat} (hi : i < 8) :
    grow104AnyPoolPhys i ≤ 27504 ∧ grow104AnyPoolSlots64 i ≤ 256 := by
  have hfin : ∀ j : Fin 8, grow104AnyPoolPhys j.val ≤ 27504 ∧
      grow104AnyPoolSlots64 j.val ≤ 256 := by decide
  exact hfin ⟨i, hi⟩

private theorem encodeChainList_step :
    ∀ (chs : List ProtoChainData) (acc : ProtoSessionData) (tail : List (BitVec 8))
      {st2 : ProtoSessionData} {p2 s2 : Nat},
      acc.receiverChains.length + chs.length ≤ 8 →
      (∀ ch ∈ chs, ChainDeserBounded ch) →
      LoopStepBound (mergeSessionStructureField 99) (ssPoolFieldPhys 99) (ssPoolFieldSlots64 99)
        { acc with receiverChains := acc.receiverChains ++ chs } tail st2 p2 s2 →
      LoopStepBound (mergeSessionStructureField 99) (ssPoolFieldPhys 99) (ssPoolFieldSlots64 99)
        acc (encodeChainList chs ++ tail) st2
        (7270704 * chs.length + p2) (82846 * chs.length + s2)
  | [], acc, tail, _, _, _, _, _, htl => by
    have heq : ({ acc with receiverChains := acc.receiverChains ++ [] } : ProtoSessionData) = acc := by
      cases acc; simp
    rw [heq] at htl; simpa [encodeChainList] using htl
  | ch :: chs, acc, tail, _, _, _, hlen8, hchs, htl => by
    have hch := hchs ch (List.mem_cons_self ..)
    have hraw_lt : (encodeChainRaw ch).length < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (encodeChainRaw_len_le hch) (by decide)
    have htl' := encodeChainList_step chs { acc with receiverChains := acc.receiverChains ++ [ch] } tail
      (by simp at hlen8 ⊢; omega) (fun x hx => hchs x (List.mem_cons_of_mem _ hx))
      (by simpa [List.append_assoc] using htl)
    obtain ⟨hgp, hgs⟩ := grow104Any_le_of_lt8 (i := acc.receiverChains.length)
      (by simp at hlen8; omega)
    have henc : encodeChainList (ch :: chs) ++ tail =
        ([0x3a#8] ++ (CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint
          (BitVec.ofNat 64 (encodeChainRaw ch).length) ++ encodeChainRaw ch)) ++
        (encodeChainList chs ++ tail) := by
      simp [encodeChainList, encodeDelimited, List.append_assoc]
    rw [henc]
    have hstep := loopStepBound_cons_key 0x3a#8 7 .lengthDelimited (by decide) (by decide) rfl
      (payload := CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint
        (BitVec.ofNat 64 (encodeChainRaw ch).length) ++ encodeChainRaw ch)
      (p1 := 7270704) (s1 := 82846)
      (fun rest => by
        obtain ⟨hd, hp, hs64⟩ := delimited_of_loopStepBound hraw_lt
          (encodeChainRaw_step_bounded 99 hch) ((encodeChainList chs ++ tail) ++ rest)
        have hassoc : (CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint
              (BitVec.ofNat 64 (encodeChainRaw ch).length) ++ encodeChainRaw ch) ++
            ((encodeChainList chs ++ tail) ++ rest) =
          CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint
              (BitVec.ofNat 64 (encodeChainRaw ch).length) ++ encodeChainRaw ch ++
            ((encodeChainList chs ++ tail) ++ rest) := rfl
        exact ⟨by simp only [mergeSessionStructureField, mergeChain]; rw [hassoc, hd]; rfl,
          by simp only [ssPoolFieldPhys]; rw [hassoc]; omega,
          by simp only [ssPoolFieldSlots64]; rw [hassoc]; omega⟩)
      htl'
    exact loopStepBound_mono hstep (by simp [Nat.mul_succ]; omega) (by simp [Nat.mul_succ]; omega)

theorem encodeSessionStructure_step {sd : ProtoSessionData} (hsd : SessionDataDeserBounded sd) :
    LoopStepBound (mergeSessionStructureField 99) (ssPoolFieldPhys 99) (ssPoolFieldSlots64 99)
      emptySessionData (encodeSessionStructure sd) sd 67366336 746452 := by
  obtain ⟨hlip, hrip, hrk, habk, hpqr, hppk, hpkb, hrc_len, hchs⟩ := hsd
  have hnil_end : encodeProto3Bytes 0x7a#8 sd.pqRatchetState =
      encodeProto3Bytes 0x7a#8 sd.pqRatchetState ++ [] := by simp
  have h15 := peel_bytes 0x7a#8 15 (by decide) (by decide) rfl
    (fun (s : ProtoSessionData) v => { s with pqRatchetState := v }) sd.pqRatchetState (by omega)
    (st := { sd with pqRatchetState := [] }) rfl (fun _ => rfl) (fun _ => ⟨rfl, rfl⟩)
    (by
      have heq : ({ { sd with pqRatchetState := [] } with pqRatchetState := sd.pqRatchetState } :
          ProtoSessionData) = sd := by cases sd; rfl
      rw [heq]; exact loopStepBound_nil (mergeSessionStructureField 99) (ssPoolFieldPhys 99)
        (ssPoolFieldSlots64 99) sd)
  rw [← hnil_end] at h15
  obtain ⟨hpqr_p0, hpqr_s⟩ := bytesValPool_general_le sd.pqRatchetState.length
  have h15' := loopStepBound_mono h15 (by omega : _ ≤ 1849152) (by omega : _ ≤ 512)
  let s14 : ProtoSessionData := { sd with pendingKyberPreKey := none, pqRatchetState := [] }
  let s13 : ProtoSessionData := { s14 with aliceBaseKey := [] }
  let s11 : ProtoSessionData := { s13 with localRegistrationId := 0#32 }
  let s10 : ProtoSessionData := { s11 with remoteRegistrationId := 0#32 }
  let s9 : ProtoSessionData := { s10 with pendingPreKey := none }
  let s7 : ProtoSessionData := { s9 with receiverChains := [] }
  let s6 : ProtoSessionData :=
    { emptySessionData with
        sessionVersion := sd.sessionVersion, localIdentityPublic := sd.localIdentityPublic,
        remoteIdentityPublic := sd.remoteIdentityPublic, rootKey := sd.rootKey,
        previousCounter := sd.previousCounter }
  let s5 : ProtoSessionData := { s6 with previousCounter := 0#32 }
  let s4 : ProtoSessionData := { s5 with rootKey := [] }
  let s3 : ProtoSessionData := { s4 with remoteIdentityPublic := [] }
  let s2 : ProtoSessionData := { emptySessionData with sessionVersion := sd.sessionVersion }
  have h14 : LoopStepBound (mergeSessionStructureField 99) (ssPoolFieldPhys 99)
      (ssPoolFieldSlots64 99) s14
      (encodeOptPendingKyber sd.pendingKyberPreKey ++ encodeProto3Bytes 0x7a#8 sd.pqRatchetState)
      sd (61440 + 1849152) (512 + 512) := by
    cases ho : sd.pendingKyberPreKey with
    | none =>
      simp only [encodeOptPendingKyber, List.nil_append]
      have heq : s14 = { sd with pqRatchetState := [] } := by dsimp [s14]; cases sd; simp at ho; subst ho; rfl
      rw [heq]; exact loopStepBound_mono h15' (by omega) (by omega)
    | some p =>
      have hp_lt : (encodePendingKyber p).length < 2 ^ 64 := by
        have hc := hpkb p ho
        have b1 := p3u_len (t := 0x08#8) (v := p.preKeyId)
        have b2 := p3b_len (t := 0x12#8) (bs := p.ciphertext)
        unfold encodePendingKyber; simp only [List.length_append]; omega
      have henc : encodeOptPendingKyber (some p) ++ encodeProto3Bytes 0x7a#8 sd.pqRatchetState =
          ([0x72#8] ++ (CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint
            (BitVec.ofNat 64 (encodePendingKyber p).length) ++ encodePendingKyber p)) ++
          encodeProto3Bytes 0x7a#8 sd.pqRatchetState := by
        simp [encodeOptPendingKyber, encodeDelimited, List.append_assoc]
      rw [henc]
      refine loopStepBound_cons_key 0x72#8 14 .lengthDelimited (by decide) (by decide) rfl
        (payload := CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint
          (BitVec.ofNat 64 (encodePendingKyber p).length) ++ encodePendingKyber p)
        (st := s14) (st1 := { sd with pqRatchetState := [] }) (fun rest => ?_) h15'
      obtain ⟨hd, hp, hs64⟩ := delimited_of_loopStepBound hp_lt
        (encodePendingKyber_step 98 p (hpkb p ho)) (encodeProto3Bytes 0x7a#8 sd.pqRatchetState ++ rest)
      have hassoc : (CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint
            (BitVec.ofNat 64 (encodePendingKyber p).length) ++ encodePendingKyber p) ++
          (encodeProto3Bytes 0x7a#8 sd.pqRatchetState ++ rest) =
        CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint
            (BitVec.ofNat 64 (encodePendingKyber p).length) ++ encodePendingKyber p ++
          (encodeProto3Bytes 0x7a#8 sd.pqRatchetState ++ rest) := rfl
      have hupd : { s14 with pendingKyberPreKey := some p } = { sd with pqRatchetState := [] } := by
        dsimp [s14]; cases sd; simp at ho; subst ho; rfl
      refine ⟨?_,
        by simp only [ssPoolFieldPhys, s14, Option.getD_none]; rw [hassoc]; exact hp,
        by simp only [ssPoolFieldSlots64, s14, Option.getD_none]; rw [hassoc]; exact hs64⟩
      simp only [mergeSessionStructureField, s14, Option.getD_none]
      rw [hassoc, hd]
      dsimp only [Option.map, s14] at hupd ⊢
      exact congrArg (fun x => some (x, _)) hupd
  have h13 := peel_bytes 0x6a#8 13 (by decide) (by decide) rfl
    (fun (s : ProtoSessionData) v => { s with aliceBaseKey := v }) sd.aliceBaseKey (by omega)
    (st := s13) rfl (fun _ => rfl) (fun _ => ⟨rfl, rfl⟩) h14
  have h11 := peel_u32 0x58#8 11 (by decide) (by decide) rfl
    (fun (s : ProtoSessionData) v => { s with localRegistrationId := v }) sd.localRegistrationId
    (st := s11) (fun _ => rfl) (fun _ => rfl) (fun _ => ⟨rfl, rfl⟩) h13
  have h10 := peel_u32 0x50#8 10 (by decide) (by decide) rfl
    (fun (s : ProtoSessionData) v => { s with remoteRegistrationId := v }) sd.remoteRegistrationId
    (st := s10) (fun _ => rfl) (fun _ => rfl) (fun _ => ⟨rfl, rfl⟩) h11
  let tail9 := encodeProto3U32 0x50#8 sd.remoteRegistrationId ++
    (encodeProto3U32 0x58#8 sd.localRegistrationId ++
      (encodeProto3Bytes 0x6a#8 sd.aliceBaseKey ++
        (encodeOptPendingKyber sd.pendingKyberPreKey ++
          encodeProto3Bytes 0x7a#8 sd.pqRatchetState)))
  have h9 : LoopStepBound (mergeSessionStructureField 99) (ssPoolFieldPhys 99)
      (ssPoolFieldSlots64 99) s9 (encodeOptPendingPreKey sd.pendingPreKey ++ tail9) sd
      (768 + (bytesValPoolPhys sd.aliceBaseKey.length + (61440 + 1849152)))
      (10 + (bytesValPoolSlots64 sd.aliceBaseKey.length + (512 + 512))) := by
    cases ho : sd.pendingPreKey with
    | none =>
      simp only [encodeOptPendingPreKey, List.nil_append]
      have heq : s9 = s10 := by dsimp [s9, s10, s11, s13, s14]; cases sd; simp at ho; subst ho; rfl
      rw [heq]; exact loopStepBound_mono h10 (by omega) (by omega)
    | some p =>
      have hp_lt : (encodePendingPreKey p).length < 2 ^ 64 := by
        have hb := hppk p ho
        have b2 := p3b_len (t := 0x12#8) (bs := p.baseKey)
        have b1 : (encodeOptU32 0x08#8 p.preKeyId).length ≤ 12 := by
          cases p.preKeyId with
          | none => simp [encodeOptU32]
          | some u =>
            have := spqrEncodeVarint_len_le_11 (u.zeroExtend 64)
            simp only [encodeOptU32, List.length_append, List.length_singleton]; omega
        have b3 : (encodeProto3I32 0x18#8 p.signedPreKeyId).length ≤ 12 := by
          unfold encodeProto3I32; split
          · simp
          · have := spqrEncodeVarint_len_le_11 (p.signedPreKeyId.signExtend 64)
            simp only [List.length_append, List.length_singleton]; omega
        have b4 : (encodeProto3U64 0x20#8 p.timestamp).length ≤ 12 := by
          unfold encodeProto3U64; split
          · simp
          · have := spqrEncodeVarint_len_le_11 p.timestamp
            simp only [List.length_append, List.length_singleton]; omega
        unfold encodePendingPreKey; simp only [List.length_append]; omega
      have henc : encodeOptPendingPreKey (some p) ++ tail9 =
          ([0x4a#8] ++ (CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint
            (BitVec.ofNat 64 (encodePendingPreKey p).length) ++ encodePendingPreKey p)) ++
          tail9 := by simp [encodeOptPendingPreKey, encodeDelimited, List.append_assoc]
      rw [henc]
      refine loopStepBound_cons_key 0x4a#8 9 .lengthDelimited (by decide) (by decide) rfl
        (payload := CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint
          (BitVec.ofNat 64 (encodePendingPreKey p).length) ++ encodePendingPreKey p)
        (st := s9) (st1 := s10) (fun rest => ?_) h10
      obtain ⟨hd, hp, hs64⟩ := delimited_of_loopStepBound hp_lt
        (encodePendingPreKey_step 98 p (hppk p ho)) (tail9 ++ rest)
      have hassoc : (CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint
            (BitVec.ofNat 64 (encodePendingPreKey p).length) ++ encodePendingPreKey p) ++
          (tail9 ++ rest) =
        CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint
            (BitVec.ofNat 64 (encodePendingPreKey p).length) ++ encodePendingPreKey p ++
          (tail9 ++ rest) := rfl
      have hupd : { s9 with pendingPreKey := some p } = s10 := by
        dsimp [s9, s10, s11, s13, s14]; cases sd; simp at ho; subst ho; rfl
      refine ⟨?_,
        by simp only [ssPoolFieldPhys, s9, Option.getD_none]; rw [hassoc]; exact hp,
        by simp only [ssPoolFieldSlots64, s9, Option.getD_none]; rw [hassoc]; exact hs64⟩
      simp only [mergeSessionStructureField, s9, Option.getD_none]
      rw [hassoc, hd]
      dsimp only [Option.map, s9] at hupd ⊢
      exact congrArg (fun x => some (x, _)) hupd
  have h7 := encodeChainList_step sd.receiverChains s7
    (encodeOptPendingPreKey sd.pendingPreKey ++ tail9)
    (by simp [s7, hrc_len]) (fun ch hmem => hchs ch (Or.inl hmem))
    (by
      have heq : { s7 with receiverChains := [] ++ sd.receiverChains } = s9 := by
        dsimp [s7, s9, s10, s11, s13, s14]
      rwa [heq])
  let tail6 := encodeChainList sd.receiverChains ++
    (encodeOptPendingPreKey sd.pendingPreKey ++ tail9)
  have h6 : LoopStepBound (mergeSessionStructureField 99) (ssPoolFieldPhys 99)
      (ssPoolFieldSlots64 99) s6 (encodeOptChain sd.senderChain ++ tail6) sd
      (7243200 + (7270704 * sd.receiverChains.length +
        (768 + (bytesValPoolPhys sd.aliceBaseKey.length + (61440 + 1849152)))))
      (82590 + (82846 * sd.receiverChains.length +
        (10 + (bytesValPoolSlots64 sd.aliceBaseKey.length + (512 + 512))))) := by
    cases ho : sd.senderChain with
    | none =>
      simp only [encodeOptChain, List.nil_append]
      have heq : s6 = s7 := by
        dsimp [s6, s7, s9, s10, s11, s13, s14]; cases sd; simp [emptySessionData] at ho ⊢; exact ho.symm
      rw [heq]; exact loopStepBound_mono h7 (by omega) (by omega)
    | some ch =>
      have hch := hchs ch (Or.inr ho)
      have hraw_lt : (encodeChainRaw ch).length < 2 ^ 64 :=
        Nat.lt_of_le_of_lt (encodeChainRaw_len_le hch) (by decide)
      have henc : encodeOptChain (some ch) ++ tail6 =
          ([0x32#8] ++ (CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint
            (BitVec.ofNat 64 (encodeChainRaw ch).length) ++ encodeChainRaw ch)) ++ tail6 := by
        simp [encodeOptChain, encodeDelimited, List.append_assoc]
      rw [henc]
      refine loopStepBound_cons_key 0x32#8 6 .lengthDelimited (by decide) (by decide) rfl
        (payload := CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint
          (BitVec.ofNat 64 (encodeChainRaw ch).length) ++ encodeChainRaw ch)
        (st := s6) (st1 := s7) (fun rest => ?_) h7
      obtain ⟨hd, hp, hs64⟩ := delimited_of_loopStepBound hraw_lt
        (encodeChainRaw_step_bounded 99 hch) (tail6 ++ rest)
      have hassoc : (CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint
            (BitVec.ofNat 64 (encodeChainRaw ch).length) ++ encodeChainRaw ch) ++
          (tail6 ++ rest) =
        CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint
            (BitVec.ofNat 64 (encodeChainRaw ch).length) ++ encodeChainRaw ch ++
          (tail6 ++ rest) := rfl
      have hupd : { s6 with senderChain := some ch } = s7 := by
        dsimp [s6, s7, s9, s10, s11, s13, s14]; cases sd; simp [emptySessionData] at ho ⊢; exact ho.symm
      refine ⟨?_,
        by simp only [ssPoolFieldPhys, s6, emptySessionData]; rw [hassoc]; exact hp,
        by simp only [ssPoolFieldSlots64, s6, emptySessionData]; rw [hassoc]; exact hs64⟩
      simp only [mergeSessionStructureField, mergeChain, s6, emptySessionData, Option.getD_none]
      rw [hassoc, hd]
      dsimp only [Option.map, s6, emptySessionData] at hupd ⊢
      exact congrArg (fun x => some (x, _)) hupd
  have h5 := peel_u32 0x28#8 5 (by decide) (by decide) rfl
    (fun (s : ProtoSessionData) v => { s with previousCounter := v }) sd.previousCounter
    (st := s5) (fun _ => rfl) (fun _ => rfl) (fun _ => ⟨rfl, rfl⟩) h6
  have h4 := peel_bytes 0x22#8 4 (by decide) (by decide) rfl
    (fun (s : ProtoSessionData) v => { s with rootKey := v }) sd.rootKey (by omega)
    (st := s4) rfl (fun _ => rfl) (fun _ => ⟨rfl, rfl⟩) h5
  have h3 := peel_bytes 0x1a#8 3 (by decide) (by decide) rfl
    (fun (s : ProtoSessionData) v => { s with remoteIdentityPublic := v }) sd.remoteIdentityPublic
    (by omega) (st := s3) rfl (fun _ => rfl) (fun _ => ⟨rfl, rfl⟩) h4
  have h2 := peel_bytes 0x12#8 2 (by decide) (by decide) rfl
    (fun (s : ProtoSessionData) v => { s with localIdentityPublic := v }) sd.localIdentityPublic
    (by omega) (st := s2) rfl (fun _ => rfl) (fun _ => ⟨rfl, rfl⟩) h3
  have h1 := peel_u32 0x08#8 1 (by decide) (by decide) rfl
    (fun (s : ProtoSessionData) v => { s with sessionVersion := v }) sd.sessionVersion
    (st := emptySessionData) (fun _ => rfl) (fun _ => rfl) (fun _ => ⟨rfl, rfl⟩) h2
  have henc_ss : encodeSessionStructure sd =
      encodeProto3U32 0x08#8 sd.sessionVersion ++
      (encodeProto3Bytes 0x12#8 sd.localIdentityPublic ++
      (encodeProto3Bytes 0x1a#8 sd.remoteIdentityPublic ++
      (encodeProto3Bytes 0x22#8 sd.rootKey ++
      (encodeProto3U32 0x28#8 sd.previousCounter ++
      (encodeOptChain sd.senderChain ++ tail6))))) := by
    simp [encodeSessionStructure, tail6, tail9, List.append_assoc]
  rw [← henc_ss] at h1
  obtain ⟨pl1, sl1⟩ := bytesValPool_le_of_le64 hlip
  obtain ⟨pr1, sr1⟩ := bytesValPool_le_of_le64 hrip
  obtain ⟨pk1, sk1⟩ := bytesValPool_le_of_le64 hrk
  obtain ⟨pa1, sa1⟩ := bytesValPool_le_of_le64 habk
  exact loopStepBound_mono h1 (by omega) (by omega)

/-! ## 3. `prev` Archive Loop, `sessDec_encodeRecordStructure`, & `PoolDeserializeBounded` -/

@[expose] def prevPayloadSum : List (List (BitVec 8)) → Nat
  | [] => 0
  | v :: vs => v.length + prevPayloadSum vs

private theorem prevPayloadSum_le_encoded :
    ∀ prev : List (List (BitVec 8)), prevPayloadSum prev ≤ (encodePrevSessions prev).length
  | [] => Nat.zero_le _
  | v :: vs => by
    have ih := prevPayloadSum_le_encoded vs
    have hv := spqrEncodeVarint_pos (BitVec.ofNat 64 v.length)
    simp only [prevPayloadSum, encodePrevSessions, encodeDelimited, List.length_append,
      List.length_singleton]
    omega

private theorem grow24Any_le_of_lt64 {i : Nat} (hi : i < 64) :
    grow24AnyPoolPhys i ≤ 30720 ∧ grow24AnyPoolSlots64 i ≤ 256 := by
  have hfin : ∀ j : Fin 64, grow24AnyPoolPhys j.val ≤ 30720 ∧
      grow24AnyPoolSlots64 j.val ≤ 256 := by decide
  exact hfin ⟨i, hi⟩

private theorem encodePrevSessions_step :
    ∀ (vs : List (List (BitVec 8))) (acc : List (List (BitVec 8))) (curr : Option ProtoSessionData),
      acc.length + vs.length ≤ 64 →
      (∀ v ∈ vs, v.length < 2 ^ 64) →
      LoopStepBound mergeRecordField recordPoolFieldPhys recordPoolFieldSlots64
        (acc, curr) (encodePrevSessions vs) (acc ++ vs, curr)
        (6 * prevPayloadSum vs + 79872 * vs.length) (768 * vs.length)
  | [], acc, curr, _, _ => by
    simpa [encodePrevSessions, prevPayloadSum] using
      loopStepBound_nil mergeRecordField recordPoolFieldPhys recordPoolFieldSlots64 (acc, curr)
  | v :: vs, acc, curr, hlen64, hvs => by
    have hv64 := hvs v (List.mem_cons_self ..)
    have hih := encodePrevSessions_step vs (acc ++ [v]) curr
      (by simp at hlen64 ⊢; omega) (fun x hx => hvs x (List.mem_cons_of_mem _ hx))
    simp only [List.append_assoc, List.singleton_append] at hih
    obtain ⟨hgp, hgs⟩ := grow24Any_le_of_lt64 (i := acc.length) (by simp at hlen64; omega)
    obtain ⟨hbp, hbs⟩ := bytesValPool_general_le v.length
    have henc : encodePrevSessions (v :: vs) =
        ([0x12#8] ++ (CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint
          (BitVec.ofNat 64 v.length) ++ v)) ++ encodePrevSessions vs := by
      simp [encodePrevSessions, encodeDelimited, List.append_assoc]
    rw [henc]
    have hstep := loopStepBound_cons_key 0x12#8 2 .lengthDelimited (by decide) (by decide) rfl
      (payload := CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint
        (BitVec.ofNat 64 v.length) ++ v)
      (st := (acc, curr)) (st1 := (acc ++ [v], curr))
      (p1 := 6 * v.length + 79872) (s1 := 768)
      (fun rest => by
        have hcat : (CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint
            (BitVec.ofNat 64 v.length) ++ v) ++ (encodePrevSessions vs ++ rest) =
          CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint (BitVec.ofNat 64 v.length) ++
            (v ++ (encodePrevSessions vs ++ rest)) := List.append_assoc _ _ _
        obtain ⟨hp_eq, hs_eq⟩ := bytesMergePool_spqr_encode v (encodePrevSessions vs ++ rest) hv64
        exact ⟨by simp only [mergeRecordField]; rw [hcat, mergeBytes_spqr_encode v _ hv64]; rfl,
          by simp only [recordPoolFieldPhys]; rw [hcat, hp_eq]; omega,
          by simp only [recordPoolFieldSlots64]; rw [hcat, hs_eq]; omega⟩)
      hih
    exact loopStepBound_mono hstep
      (by rw [prevPayloadSum, List.length_cons, Nat.mul_add, Nat.mul_succ]; omega)
      (by rw [List.length_cons, Nat.mul_succ]; omega)

theorem encodeRecordStructure_step_and_bound
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (hprev_len : prev.length ≤ 64)
    (hprev_cap : ∀ v ∈ prev, v.length ≤ FILE_CAP)
    (henc_cap : (encodeRecordStructure prev curr).length ≤ FILE_CAP)
    (hcurr : ∀ sd, curr = some sd → SessionDataDeserBounded sd) :
    sessDec (encodeRecordStructure prev curr) = some (prev, curr) ∧
    PoolDeserializeBounded (encodeRecordStructure prev curr) := by
  have hfc64 : FILE_CAP < 2 ^ 64 := by decide
  have hprev64 : ∀ v ∈ prev, v.length < 2 ^ 64 := fun v hv => Nat.lt_of_le_of_lt (hprev_cap v hv) hfc64
  have hprev_sum : prevPayloadSum prev ≤ FILE_CAP := by
    have h1 := prevPayloadSum_le_encoded prev
    have h2 : (encodePrevSessions prev).length ≤ (encodeRecordStructure prev curr).length := by
      unfold encodeRecordStructure; simp
    omega
  have hfull : LoopStepBound mergeRecordField recordPoolFieldPhys recordPoolFieldSlots64
      ([], none) (encodeRecordStructure prev curr) (prev, curr)
      (67366336 + (6 * prevPayloadSum prev + 79872 * prev.length))
      (746452 + 768 * prev.length) := by
    cases hco : curr with
    | none =>
      unfold encodeRecordStructure; simp only [List.nil_append]
      have hp := encodePrevSessions_step prev [] none (by simpa using hprev_len) hprev64
      simp only [List.nil_append] at hp; exact loopStepBound_mono hp (by omega) (by omega)
    | some sd =>
      have hsd := hcurr sd hco
      have hss_lt : (encodeSessionStructure sd).length < 2 ^ 64 := by
        have hle : (encodeSessionStructure sd).length ≤
            (encodeRecordStructure prev (some sd)).length := by
          unfold encodeRecordStructure encodeDelimited; simp; omega
        rw [← hco] at hle; exact Nat.lt_of_le_of_lt (Nat.le_trans hle henc_cap) hfc64
      have hp := encodePrevSessions_step prev [] (some sd) (by simpa using hprev_len) hprev64
      simp only [List.nil_append] at hp
      have henc : encodeRecordStructure prev (some sd) =
          ([0x0a#8] ++ (CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint
            (BitVec.ofNat 64 (encodeSessionStructure sd).length) ++ encodeSessionStructure sd)) ++
          encodePrevSessions prev := by
        simp [encodeRecordStructure, encodeDelimited, List.append_assoc]
      rw [henc]
      exact loopStepBound_cons_key 0x0a#8 1 .lengthDelimited (by decide) (by decide) rfl
        (payload := CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint
          (BitVec.ofNat 64 (encodeSessionStructure sd).length) ++ encodeSessionStructure sd)
        (st := ([], none)) (st1 := ([], some sd))
        (p1 := 67366336) (s1 := 746452)
        (fun rest => by
          obtain ⟨hd, hp1, hs1⟩ := delimited_of_loopStepBound hss_lt
            (encodeSessionStructure_step hsd) (encodePrevSessions prev ++ rest)
          have hassoc : (CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint
                (BitVec.ofNat 64 (encodeSessionStructure sd).length) ++
                encodeSessionStructure sd) ++ (encodePrevSessions prev ++ rest) =
            CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint
                (BitVec.ofNat 64 (encodeSessionStructure sd).length) ++
                encodeSessionStructure sd ++ (encodePrevSessions prev ++ rest) := rfl
          exact ⟨by simp only [mergeRecordField, Option.getD_none]; rw [hassoc, hd]; rfl,
            by simp only [recordPoolFieldPhys, Option.getD_none]; rw [hassoc]; exact hp1,
            by simp only [recordPoolFieldSlots64, Option.getD_none]; rw [hassoc]; exact hs1⟩)
        hp
  obtain ⟨hd, hp, hs⟩ := hfull [] ((encodeRecordStructure prev curr).length + 1) (Nat.lt_succ_self _)
  simp only [List.append_nil, List.length_nil] at hd hp hs
  have hfc_val : FILE_CAP = 2097152 := rfl
  have hwp_val : DESER_WARMUP_PHYS = 25165824 := rfl
  have hws_val : DESER_WARMUP_SLOTS64 = 32768 := rfl
  have hcp_val : CODEC_POOL_PHYS = 114294784 := rfl
  have hcs_val : CODEC_POOL_SLOTS = 12960 := rfl
  refine ⟨by unfold sessDec; rw [hd]; rfl, ⟨henc_cap, ?_, ?_⟩⟩
  · unfold recordPoolDecodePhys; omega
  · unfold recordPoolDecodeSlots64; omega

/-- Pure round-trip corollary: `sessDec (encodeRecordStructure prev curr) = some (prev, curr)`. -/
theorem sessDec_encodeRecordStructure
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (hprev_len : prev.length ≤ 64) (hprev_cap : ∀ v ∈ prev, v.length ≤ FILE_CAP)
    (henc_cap : (encodeRecordStructure prev curr).length ≤ FILE_CAP)
    (hcurr : ∀ sd, curr = some sd → SessionDataDeserBounded sd) :
    sessDec (encodeRecordStructure prev curr) = some (prev, curr) :=
  (encodeRecordStructure_step_and_bound prev curr hprev_len hprev_cap henc_cap hcurr).1

/-- `[EXTDEPS-CONTRACT-SYNC-10]` bridge theorem discharging
`PoolDeserializeBounded (encodeRecordStructure prev curr)` in 1 line for `Cli`. -/
theorem poolDeserializeBounded_encodeRecordStructure
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (hprev_len : prev.length ≤ 64)
    (hprev_cap : ∀ v ∈ prev, v.length ≤ FILE_CAP)
    (henc_cap : (encodeRecordStructure prev curr).length ≤ FILE_CAP)
    (hcurr : ∀ sd, curr = some sd →
      sd.localIdentityPublic.length ≤ 64 ∧
      sd.remoteIdentityPublic.length ≤ 64 ∧
      sd.rootKey.length ≤ 64 ∧
      sd.aliceBaseKey.length ≤ 64 ∧
      sd.pqRatchetState.length ≤ 300000 ∧
      (∀ ppk, sd.pendingPreKey = some ppk → ppk.baseKey.length ≤ 64) ∧
      (∀ pkb, sd.pendingKyberPreKey = some pkb → pkb.ciphertext.length ≤ 2048) ∧
      sd.receiverChains.length ≤ 8 ∧
      (∀ ch, ch ∈ sd.receiverChains ∨ sd.senderChain = some ch →
        ch.senderRatchetKey.length ≤ 64 ∧
        ch.senderRatchetKeyPrivate.length ≤ 64 ∧
        (∀ ck, ch.chainKey = some ck → ck.key.length ≤ 64) ∧
        ch.messageKeys.length ≤ 2000 ∧
        (∀ mk ∈ ch.messageKeys, mk.cipherKey.length ≤ 64 ∧ mk.macKey.length ≤ 64 ∧
          mk.iv.length ≤ 64 ∧ mk.seed.length ≤ 64))) :
    PoolDeserializeBounded (encodeRecordStructure prev curr) :=
  (encodeRecordStructure_step_and_bound prev curr hprev_len hprev_cap henc_cap hcurr).2

end LibsignalBinary.Proofs.Protocol.PoolAlloc5a1
