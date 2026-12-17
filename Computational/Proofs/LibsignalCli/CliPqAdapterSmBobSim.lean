/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.LibsignalCli.CliPqAdapterRemoteIdInv -- proof-setup: allow-public-import
import all Init.Data.String.Defs
import all Init.Data.Repr
public import Computational.Proofs.LibsignalCli.CliPqBadKemBound -- proof-setup: allow-public-import
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.Refinement.Simulation
import Computational.Proofs.E2E.BhAdapterIjHelpersV1Core
import Computational.Proofs.E2E.ComposedBinaryLinkV1
import Computational.Proofs.LibsignalCli.Entry.CliPqEntryBridges
import Computational.Proofs.LibsignalCli.Entry.CliPqReachSize
import Computational.Proofs.LibsignalCli.Entry.CliPqSessionCap
import Computational.Proofs.ReductionDsl.SM.GameCosted
import LibsignalBinary.UntrustedSpecs.SignalSession.PqClosure
import LibsignalBinary.UntrustedSpecs.SpqrV1.StateSize
import VCVio.EvalDist.Monad.Basic

/-!
# Bob SM step coupling

**Checked by Lean.** Proves Bob's SM deliver and inject step couplings (`cliDrvSM_bob_dl_coupled`,
`cliDrvSM_bob_ij_coupled`) outside `cliClause2BadKemBool`.
-/

public section

set_option autoImplicit false
set_option linter.constructorNameAsVariable false
set_option linter.unusedSimpArgs false

open scoped ENNReal BigOperators
open ReductionDsl OracleComp OracleSpec MeasureTheory

namespace CryptoVerification.E2E

open CryptoGames CryptoGames.LibsignalSM Ratchet LibsignalInst LibsignalSession
  CryptoGames.LibsignalSessionApi HMAC HKDF CBC LibsignalAead SM SM.Construction CKA AEADScheme
  MACScheme WireAEAD FSAEAD CryptoGames.Ratchet.LibsignalSim CryptoGames.FSAEAD.Thm5
  CryptoVerification.LibsignalProtoCodec CryptoVerification.LibsignalSession
  CryptoVerification.LibsignalSpqrV1 CryptoVerification.SignalSession
  CryptoVerification.LibsignalCli.Entry

/-! ## Canonical tag-3 wire helpers and Bob `cliPqReceive` specs -/

private theorem params_receive_party_and_remoteId {PQ PQC : Type} [Inhabited PQ]
    (P : Params PQ PQC) (g g' : GhostState PQ) (c : Bytes) (rc : BitVec 256)
    {t i : ℕ} {pt : Bytes} (h : P.receive g c rc = some (g', t, i, pt)) :
    g'.party = g.party ∧ g'.session.remoteIdentity = g.session.remoteIdentity := by
  unfold Params.receive at h
  rcases htf : SignalMessage.tryFrom P.codec c with _ | msg
  · simp [htf] at h
  rw [htf] at h
  dsimp only at h
  rcases hd : SessionState.tryDecryptFromRecord P.C P.spqr (P.expectedAddrs g.party)
      msg .whisper rc g.session with ⟨_ | pt', s'⟩
  · simp [hd] at h
  rw [hd] at h
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  have hrem := (LibsignalBinary.UntrustedSpecs.SignalSession.tryDecryptFromRecord_sessionVersion_remoteIdentity
    P.C P.spqr (P.expectedAddrs g.party) msg .whisper rc g.session).2
  rw [hd] at hrem
  rw [← h.1]
  exact ⟨rfl, hrem⟩

private theorem bhReadProstVarint_prostVarint (n : ℕ) (rest : List (BitVec 8)) :
    bhReadProstVarint (Prost.varint n ++ rest) = some (n, rest) := by
  induction n using Nat.strongRecOn generalizing rest with
  | ind n ih =>
    rw [Prost.varint.eq_1]
    split_ifs with hlt
    · have h8 : (BitVec.ofNat 8 n).toNat = n := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      simp [bhReadProstVarint, h8, hlt]
    · have h8 : (BitVec.ofNat 8 (n % 128 + 128)).toNat = n % 128 + 128 := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      simp only [List.cons_append, bhReadProstVarint, h8, show ¬ (n % 128 + 128 < 128) by omega,
        ↓reduceIte, ih (n / 128) (Nat.div_lt_self (by omega) (by omega)) rest, Option.map_some]
      congr 1
      congr 1
      omega

private theorem take_drop_append {α : Type} (l rest : List α) :
    l.length ≤ (l ++ rest).length ∧ (l ++ rest).take l.length = l ∧ (l ++ rest).drop l.length = rest := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    obtain ⟨_, h2, h3⟩ := ih
    exact ⟨by simp, by simp [h2], by simp [h3]⟩

private theorem prost_varint_step (n : ℕ) :
    Prost.varint n = if n < 128 then [BitVec.ofNat 8 n]
      else BitVec.ofNat 8 (n % 128 + 128) :: Prost.varint (n / 128) := Prost.varint.eq_1 n

private theorem prost_key_lt128 (tag wt : ℕ) (h : 8 * tag + wt < 128) :
    Prost.key tag wt = [BitVec.ofNat 8 (8 * tag + wt)] := by
  unfold Prost.key
  rw [prost_varint_step]
  simp [h]

private theorem bhDecodePreKeyMsgE_wirePrekey (m : PreKeyMessageFields) :
    bhDecodePreKeyMsgE (wirePrekey :: m.bytes) = some m := by
  have hraw : bhDecodePreKeyMsgERaw (wirePrekey :: m.bytes) = some m := by
    rcases m with ⟨regId, opkId, spkId, kpkId, ⟨kyberCtL, hct⟩, ⟨baseKeyL, hbk⟩, ⟨idPubL, hid⟩, inner⟩
    have hv33 : Prost.varint 33 = [0x21#8] := by
      rw [prost_varint_step]
      simp
    have hf2 : Prost.bytesField 2 (some (djbKey ⟨baseKeyL, hbk⟩)) = [0x12#8, 0x21#8, 0x05#8] ++ baseKeyL := by
      unfold Prost.bytesField djbKey
      simp only [List.Vector.toList_mk, List.length_cons, hbk, show 32 + 1 = 33 from rfl,
        prost_key_lt128 2 2 (by omega), hv33, List.cons_append, List.nil_append]
    have hf3 : Prost.bytesField 3 (some (djbKey ⟨idPubL, hid⟩)) = [0x1a#8, 0x21#8, 0x05#8] ++ idPubL := by
      unfold Prost.bytesField djbKey
      simp only [List.Vector.toList_mk, List.length_cons, hid, show 32 + 1 = 33 from rfl,
        prost_key_lt128 3 2 (by omega), hv33, List.cons_append, List.nil_append]
    have hf4 : Prost.bytesField 4 (some inner) = [0x22#8] ++ Prost.varint inner.length ++ inner := by
      unfold Prost.bytesField
      rw [prost_key_lt128 4 2 (by omega)]
    have hf5 : Prost.uint32Field 5 (some regId) = [0x28#8] ++ Prost.varint regId.toNat := by
      unfold Prost.uint32Field
      rw [prost_key_lt128 5 0 (by omega)]
    have hf6 : Prost.uint32Field 6 (some spkId) = [0x30#8] ++ Prost.varint spkId.toNat := by
      unfold Prost.uint32Field
      rw [prost_key_lt128 6 0 (by omega)]
    have hf7 : Prost.uint32Field 7 (some kpkId) = [0x38#8] ++ Prost.varint kpkId.toNat := by
      unfold Prost.uint32Field
      rw [prost_key_lt128 7 0 (by omega)]
    have hf8 : Prost.bytesField 8 (some (kyberKey ⟨kyberCtL, hct⟩)) = [0x42#8, 0xa1#8, 0x0c#8, 0x08#8] ++ kyberCtL := by
      unfold Prost.bytesField kyberKey
      have hv1569 : Prost.varint 1569 = [0xa1#8, 0x0c#8] := by
        rw [prost_varint_step]
        simp only [show ¬(1569 < 128) by omega, ↓reduceIte]
        rw [prost_varint_step]
        simp only [show 1569 / 128 < 128 by omega, ↓reduceIte]
      simp only [List.Vector.toList_mk, List.length_cons, hct, show 1568 + 1 = 1569 from rfl,
        prost_key_lt128 8 2 (by omega), hv1569, List.cons_append, List.nil_append]
    let tail8 : List (BitVec 8) := 0x42#8 :: 0xa1#8 :: 0x0c#8 :: 0x08#8 :: kyberCtL
    let tail7 : List (BitVec 8) := 0x38#8 :: (Prost.varint kpkId.toNat ++ tail8)
    let tail6 : List (BitVec 8) := 0x30#8 :: (Prost.varint spkId.toNat ++ tail7)
    let tail5 : List (BitVec 8) := 0x28#8 :: (Prost.varint regId.toNat ++ tail6)
    let tail4 : List (BitVec 8) := 0x22#8 :: (Prost.varint inner.length ++ (inner ++ tail5))
    let tail3 : List (BitVec 8) := 0x1a#8 :: 0x21#8 :: 0x05#8 :: (idPubL ++ tail4)
    let tail2 : List (BitVec 8) := 0x12#8 :: 0x21#8 :: 0x05#8 :: (baseKeyL ++ tail3)
    have hbytes : (PreKeyMessageFields.mk regId opkId spkId kpkId ⟨kyberCtL, hct⟩ ⟨baseKeyL, hbk⟩ ⟨idPubL,
      hid⟩ inner).bytes =
        versionByte currentVersion :: (Prost.uint32Field 1 opkId ++ tail2) := by
      unfold PreKeyMessageFields.bytes ProtoPreKeySignalMessage.encode
      rw [hf2, hf3, hf4, hf5, hf6, hf7, hf8]
      simp [tail2, tail3, tail4, tail5, tail6, tail7, tail8, List.append_assoc]
    have hopk_parse : bhParseOptPreKeyId (Prost.uint32Field 1 opkId ++ tail2) =
        some (opkId.map (fun v => UInt32.ofNat v.toNat), tail2) := by
      cases opkId with
      | none => simp [Prost.uint32Field, tail2, bhParseOptPreKeyId, show (0x12#8 == 0x08#8) = false by decide]
      | some v =>
        have hf1 : Prost.uint32Field 1 (some v) = 0x08#8 :: Prost.varint v.toNat := by
          unfold Prost.uint32Field
          rw [prost_key_lt128 1 0 (by omega)]
          rfl
        rw [hf1, List.cons_append]
        simp [bhParseOptPreKeyId, bhReadProstVarint_prostVarint]
    rw [hbytes]
    unfold bhDecodePreKeyMsgERaw
    simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte, hopk_parse, Option.bind]
    obtain ⟨_, ht1, hd1⟩ := take_drop_append baseKeyL tail3
    rw [hbk] at ht1 hd1
    obtain ⟨_, ht2, hd2⟩ := take_drop_append idPubL tail4
    rw [hid] at ht2 hd2
    obtain ⟨_, ht3, hd3⟩ := take_drop_append inner tail5
    have ht4 : kyberCtL.take 1568 = kyberCtL := by simp [hct]
    cases opkId <;> simp [tail2, tail3, tail4, tail5, tail6, tail7, tail8,
      bhParseDjbKeyField, bhParseInnerMsgFieldWithRest, bhReadProstVarint_prostVarint,
      bhParseUint32Field, bhParseKyberCtField, Option.bind, ht1, hd1, ht2, hd2, ht3, hd3, ht4, hbk, hid, hct]
  unfold bhDecodePreKeyMsgE
  rw [hraw]
  simp

private theorem bhDecodePreKeyMsgE_eq_some_imp {c : Bytes} {m : PreKeyMessageFields}
    (h : bhDecodePreKeyMsgE c = some m) : c = wirePrekey :: m.bytes ∧ c.head? = some wirePrekey := by
  unfold bhDecodePreKeyMsgE at h
  rcases hraw : bhDecodePreKeyMsgERaw c with _ | m' <;> rw [hraw] at h
  · cases h
  dsimp only at h
  by_cases heq : (c == wirePrekey :: m'.bytes) = true
  · simp only [heq, ↓reduceIte, Option.some.injEq] at h
    subst h
    have hc : c = wirePrekey :: m'.bytes := beq_iff_eq.mp heq
    exact ⟨hc, by rw [hc]; rfl⟩
  · simp [heq] at h

private theorem bhDecodePreKeyMsgE_head_ne_cli (t : BitVec 8) (xs : Bytes) (ht : t ≠ wirePrekey) :
    bhDecodePreKeyMsgE (t :: xs) = none := by
  unfold bhDecodePreKeyMsgE bhDecodePreKeyMsgERaw
  rcases xs with _ | ⟨_, _⟩ <;> simp [ht]

@[local simp]
private theorem bhDecodePreKeyMsgE_wireWhisper_cons (body : Bytes) :
    bhDecodePreKeyMsgE (wireWhisper :: body) = none :=
  bhDecodePreKeyMsgE_head_ne_cli _ _ (by decide)

private theorem bhWireInnerBytes_of_decode_some {c : Bytes} {m : PreKeyMessageFields}
    (h : bhDecodePreKeyMsgE c = some m) : bhWireInnerBytes c = some m.inner := by
      simp [bhWireInnerBytes, h]

@[local simp]
private theorem bhWireInnerBytes_wireWhisper_cons (body : Bytes) :
    bhWireInnerBytes (wireWhisper :: body) = some body := by simp [bhWireInnerBytes]

private theorem prost_varint_len_le (k : ℕ) : ∀ n : ℕ, n < 128 ^ (k + 1) → (Prost.varint n).length ≤ k + 1 := by
  induction k with
  | zero =>
    intro n hn
    rw [Prost.varint.eq_1]
    simp [show n < 128 by omega]
  | succ k ih =>
    intro n hn
    rw [Prost.varint.eq_1]
    split_ifs with hlt
    · simp
    simp only [List.length_cons]
    have hpow : 128 ^ (k + 1 + 1) = 128 * 128 ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
    have := ih (n / 128) (by omega)
    omega

private theorem prost_uint32Field_len_le {tag : ℕ} (ht : tag ≤ 8) (v? : Option (BitVec 32)) :
    (Prost.uint32Field tag v?).length ≤ 10 := by
  cases v? with
  | none => simp [Prost.uint32Field]
  | some v =>
    simp only [Prost.uint32Field, Prost.key, List.length_append]
    have h1 := prost_varint_len_le 0 (8 * tag + 0) (by omega)
    have h2 := prost_varint_len_le 4 v.toNat (by have := v.isLt; omega)
    omega

private theorem prost_bytesField_len_le {tag : ℕ} (ht : tag ≤ 8) (bs : List (BitVec 8))
    (hbs : bs.length < 2 ^ 32) : (Prost.bytesField tag (some bs)).length ≤ 10 + bs.length := by
  simp only [Prost.bytesField, Prost.key, List.length_append]
  have h1 := prost_varint_len_le 0 (8 * tag + 2) (by omega)
  have h2 := prost_varint_len_le 4 bs.length (by omega)
  omega

private theorem encodeVarintAux_len_le (k : ℕ) : ∀ w : BitVec 64, (LibsignalProtoCodec.encodeVarintAux k w).length ≤
    k := by
  induction k with
  | zero =>
    intro _
    simp [LibsignalProtoCodec.encodeVarintAux]
  | succ k ih =>
    intro w
    simp only [LibsignalProtoCodec.encodeVarintAux]
    split_ifs
    · simp
    · simp only [List.length_cons]
      have := ih (w >>> 7)
      omega

private theorem encodeKey_len_le (tag : ℕ) (wt : LibsignalProtoCodec.WireType) :
    (LibsignalProtoCodec.encodeKey tag wt).length ≤ 10 := encodeVarintAux_len_le 10 _

private theorem encodeBytes3_len_le (tag : ℕ) (bs : List (BitVec 8)) :
    (RecordCodecs.encodeProto3BytesField tag bs).length ≤ 20 + bs.length := by
  unfold RecordCodecs.encodeProto3BytesField
  split_ifs
  · simp
  simp only [LibsignalProtoCodec.encodeBytesField, List.length_append]
  have h1 := encodeKey_len_le tag .lengthDelimited
  have h2 : (LibsignalProtoCodec.encodeVarint (BitVec.ofNat 64 bs.length)).length ≤ 10 := encodeVarintAux_len_le 10 _
  omega

private theorem encodeUint32_3_len_le (tag : ℕ) (v : BitVec 32) :
    (RecordCodecs.encodeProto3Uint32Field tag v).length ≤ 20 := by
  unfold RecordCodecs.encodeProto3Uint32Field
  split_ifs
  · simp
  simp only [LibsignalProtoCodec.encodeUint32Field, List.length_append]
  have h1 := encodeKey_len_le tag .varint
  have h2 : (LibsignalProtoCodec.encodeVarint (v.zeroExtend 64)).length ≤ 10 := encodeVarintAux_len_le 10 _
  omega

private theorem wirePrekey_bytes_len_le {m : PreKeyMessageFields} (hlen : m.inner.length < 2 ^ 32) :
    (wirePrekey :: m.bytes).length ≤ m.inner.length + 1720 := by
  unfold PreKeyMessageFields.bytes ProtoPreKeySignalMessage.encode
  have hopk := prost_uint32Field_len_le (tag := 1) (by omega) m.opkId
  have hdl_bk : (djbKey m.baseKey).length = 33 := by simp [djbKey]
  have hbk := prost_bytesField_len_le (tag := 2) (by omega) (djbKey m.baseKey) (by omega)
  have hdl_id : (djbKey m.idPub).length = 33 := by simp [djbKey]
  have hid := prost_bytesField_len_le (tag := 3) (by omega) (djbKey m.idPub) (by omega)
  have hin := prost_bytesField_len_le (tag := 4) (by omega) m.inner hlen
  have hreg := prost_uint32Field_len_le (tag := 5) (by omega) (some m.regId)
  have hspk := prost_uint32Field_len_le (tag := 6) (by omega) (some m.spkId)
  have hkpk := prost_uint32Field_len_le (tag := 7) (by omega) (some m.kpkId)
  have hkl_ct : (kyberKey m.kyberCt).length = 1569 := by simp [kyberKey]
  have hct := prost_bytesField_len_le (tag := 8) (by omega) (kyberKey m.kyberCt) (by omega)
  simp only [List.length_cons, List.length_append]
  omega

private theorem wirePrekey_len_le_stdinCap_of_inner_le {m : PreKeyMessageFields}
    (hle : m.inner.length ≤ 1_000_300) : (wirePrekey :: m.bytes).length ≤ stdinCapBytes := by
  have := wirePrekey_bytes_len_le (m := m) (by omega)
  unfold stdinCapBytes
  omega

private theorem cliPqLenOk_of_decode_some {c : Bytes} {m : PreKeyMessageFields}
    (hdec : bhDecodePreKeyMsgE c = some m) (hlen : m.inner.length + 2048 < 2 ^ 32) :
    cliPqLenOk c = true := by
  obtain ⟨hc, _⟩ := bhDecodePreKeyMsgE_eq_some_imp hdec
  have hlen' := wirePrekey_bytes_len_le (m := m) (by omega)
  simp only [List.length_cons] at hlen'
  unfold cliPqLenOk shortCiphertext
  rw [hdec, hc]
  simp
  omega

private theorem cliPqLenOk_wireWhisper {body : Bytes} (hlen : (wireWhisper :: body).length < 2 ^ 32) :
    cliPqLenOk (wireWhisper :: body) = true := by
      unfold cliPqLenOk shortCiphertext
      simp
      omega

private theorem wfPq_cliPqDirB0 {S : SignalPqxdh.Setup} {ℓ : ℕ}
    (W : PEParams) (bi : ModelDriverInstance S ℓ)
    (sigs : List.Vector (BitVec 8) 64 × List.Vector (BitVec 8) 64) :
    PqxdhPartyInSpecDomain W (cliPqxdhDirBobBeforeAccept bi sigs) := by
  refine ⟨fun _ _ h => by simp [cliPqxdhDirBobBeforeAccept] at h, ?_,
    by simp [cliPqxdhDirBobBeforeAccept], by unfold cliPqxdhDirBobBeforeAccept; dsimp only; cases bi.keysB.opk <;> simp,
    by simp [cliPqxdhDirBobBeforeAccept], by simp [cliPqxdhDirBobBeforeAccept]⟩
  intro f hf
  suffices h : f.2.length ≤ fileCapBytes by exact ⟨by unfold fileCapBytes at h; omega, fun _ => h⟩
  unfold cliPqxdhDirBobBeforeAccept encodeDir at hf
  simp only [List.map_nil, List.append_nil, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_map] at hf
  rcases hf with ((((rfl | rfl | rfl) | rfl) | ⟨⟨i, k⟩, hm, rfl⟩) | ⟨⟨i, ok⟩, hm, rfl⟩) | hf_lr
  · decide +kernel
  · dsimp [RecordCodecs.IdentityKeyPairStructure.encode]
    simp only [List.length_append]
    have := encodeBytes3_len_le 1 (djbKey (keyPairOf W.C bi.meB.idPriv).publicKey.bytes)
    have := encodeBytes3_len_le 2 bi.meB.idPriv.toList
    have : (djbKey (keyPairOf W.C bi.meB.idPriv).publicKey.bytes).length = 33 := by simp [djbKey]
    have : bi.meB.idPriv.toList.length = 32 := bi.meB.idPriv.2
    unfold fileCapBytes
    omega
  · simp [le32, fileCapBytes]
  · simp [IdentityKey.serialize, PublicKey.serialize, fileCapBytes]
  · rcases Prod.mk.inj hm with ⟨rfl, rfl⟩
    dsimp [signedRecordBytes, RecordCodecs.SignedPreKeyRecordStructure.encode]
    simp only [List.length_append]
    have := encodeUint32_3_len_le 1 bi.keysB.spkId
    have := encodeBytes3_len_le 2 (djbKey (keyPairOf W.C bi.keysB.spkPriv).publicKey.bytes)
    have := encodeBytes3_len_le 3 bi.keysB.spkPriv.toList
    have := encodeBytes3_len_le 4 sigs.1.toList
    have : (RecordCodecs.encodeProto3Fixed64Field 5 0#64).length = 0 := rfl
    have : (djbKey (keyPairOf W.C bi.keysB.spkPriv).publicKey.bytes).length = 33 := by simp [djbKey]
    have : bi.keysB.spkPriv.toList.length = 32 := bi.keysB.spkPriv.2
    have : sigs.1.toList.length = 64 := sigs.1.2
    unfold fileCapBytes
    omega
  · rcases h_opk : bi.keysB.opk with _ | ⟨oid, osk⟩ <;> rw [h_opk] at hm
    · simp at hm
    simp only [List.mem_singleton, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩
    dsimp [oneTimeRecordBytes, RecordCodecs.PreKeyRecordStructure.encode]
    simp only [List.length_append]
    have := encodeUint32_3_len_le 1 i
    have := encodeBytes3_len_le 2 (djbKey (keyPairOf W.C osk).publicKey.bytes)
    have := encodeBytes3_len_le 3 osk.toList
    have : (djbKey (keyPairOf W.C osk).publicKey.bytes).length = 33 := by simp [djbKey]
    have : osk.toList.length = 32 := osk.2
    unfold fileCapBytes
    omega
  · simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
      List.mem_cons, List.not_mem_nil, or_false] at hf_lr
    rcases hf_lr with rfl | rfl
    · dsimp [kyberRecordBytes, RecordCodecs.SignedPreKeyRecordStructure.encode]
      simp only [List.length_append]
      have := encodeUint32_3_len_le 1 bi.keysB.kpkId
      have := encodeBytes3_len_le 2 (kyberKey bi.keysB.kpkPub)
      have := encodeBytes3_len_le 3 (0x08#8 :: bi.keysB.kpkSec.toList)
      have := encodeBytes3_len_le 4 sigs.2.toList
      have : (RecordCodecs.encodeProto3Fixed64Field 5 0#64).length = 0 := rfl
      have : (kyberKey bi.keysB.kpkPub).length = 1569 := by simp [kyberKey]
      have : (0x08#8 :: bi.keysB.kpkSec.toList).length = 3169 := by simp
      have : sigs.2.toList.length = 64 := sigs.2.2
      unfold fileCapBytes
      omega
    · simp [baseKeysBytes, fileCapBytes]

private theorem cliPqDirB1_props {S : SignalPqxdh.Setup} {ℓ : ℕ}
    (bi : ModelDriverInstance S ℓ) (sigs : List.Vector (BitVec 8) 64 × List.Vector (BitVec 8) 64) :
    (cliPqxdhDirBobAfterAccept bi sigs).party = .B ∧
    (cliPqxdhDirBobAfterAccept bi sigs).me = bi.meB ∧
    (cliPqxdhDirBobAfterAccept bi sigs).peerId = some (bhIdKeyOf bi.hdr.ikAPk) ∧
    (cliPqxdhDirBobAfterAccept bi sigs).session = none ∧
    (cliPqxdhDirBobAfterAccept bi sigs).trusts (bhIdKeyOf bi.hdr.ikAPk) = true ∧
    lastResortUses (cliPqxdhDirBobAfterAccept bi sigs) ≤ 1 := by
  have hrm : ∀ (st : PqParty) (m : PreKeyMessageFields), (removeOpk st m).party = st.party ∧
      (removeOpk st m).me = st.me ∧ (removeOpk st m).peerId = st.peerId ∧
      (removeOpk st m).session = st.session ∧ lastResortUses (removeOpk st m) = lastResortUses st :=
    fun st m => by
      unfold removeOpk
      cases m.opkId <;> simp [lastResortUses]
  unfold cliPqxdhDirBobAfterAccept
  set m0 := bhExpectedPreKeyMsg bi.meA.regId bi.hdr []; set d0 := cliPqxdhDirBobBeforeAccept bi sigs
  obtain ⟨hp, hme, hpeer, hsess, hlr⟩ := hrm ((markKyberUsed d0 m0).getD d0) m0
  have hd0 : ((markKyberUsed d0 m0).getD d0).party = .B ∧ ((markKyberUsed d0 m0).getD d0).me = bi.meB ∧
      ((markKyberUsed d0 m0).getD d0).peerId = some (bhIdKeyOf bi.hdr.ikAPk) ∧
      ((markKyberUsed d0 m0).getD d0).session = none ∧ lastResortUses ((markKyberUsed d0 m0).getD d0) ≤ 1 := by
    unfold markKyberUsed
    rw [show List.lookup m0.kpkId d0.kyberOneTime = none by simp [d0, cliPqxdhDirBobBeforeAccept]]
    by_cases hk : (m0.kpkId == bi.keysB.kpkId) = true
    · rw [show List.lookup m0.kpkId d0.kyberLastResort =
        some ({ pub := bi.keysB.kpkPub, sec := bi.keysB.kpkSec, sig := sigs.2, timestamp := 0#64 },
        []) by simp [d0, cliPqxdhDirBobBeforeAccept, List.lookup, hk]]
      simp [d0, cliPqxdhDirBobBeforeAccept, beq_iff_eq.mp hk, lastResortUses, fileCapBytes]
    · rw [show List.lookup m0.kpkId d0.kyberLastResort =
        none by simp [d0, cliPqxdhDirBobBeforeAccept, List.lookup, Bool.eq_false_iff.mpr hk]]
      simp [d0, cliPqxdhDirBobBeforeAccept, lastResortUses]
  exact ⟨hp.trans hd0.1, hme.trans hd0.2.1, hpeer.trans hd0.2.2.1, hsess.trans hd0.2.2.2.1,
    by unfold PqParty.trusts; rw [hpeer.trans hd0.2.2.1]; simp, hlr ▸ hd0.2.2.2.2⟩

private theorem markKyberUsed_cliPqDirB0_expected {S : SignalPqxdh.Setup} {ℓ : ℕ}
    (bi : ModelDriverInstance S ℓ) (sigs : List.Vector (BitVec 8) 64 × List.Vector (BitVec 8) 64)
    (inner : Bytes) (hkpk : (bhExpectedPreKeyMsg bi.meA.regId bi.hdr inner).kpkId = bi.keysB.kpkId) :
    ∃ st1, markKyberUsed (cliPqxdhDirBobBeforeAccept bi sigs) (bhExpectedPreKeyMsg bi.meA.regId bi.hdr inner) =
      some st1 ∧
      ∀ x g, { removeOpk st1 (bhExpectedPreKeyMsg bi.meA.regId bi.hdr inner) with
          peerId := some ⟨⟨(bhExpectedPreKeyMsg bi.meA.regId bi.hdr inner).idPub⟩⟩, session := some (x, g) } =
        { cliPqxdhDirBobAfterAccept bi sigs with session := some (x, g) } := by
  set m0 := bhExpectedPreKeyMsg bi.meA.regId bi.hdr []; set d0 := cliPqxdhDirBobBeforeAccept bi sigs
  have hmk0 : ∃ st1, markKyberUsed d0 m0 = some st1 := by
    unfold markKyberUsed
    rw [show List.lookup m0.kpkId d0.kyberOneTime = none by simp [d0, cliPqxdhDirBobBeforeAccept],
      show List.lookup m0.kpkId d0.kyberLastResort = some ({ pub := bi.keysB.kpkPub, sec := bi.keysB.kpkSec, sig := sigs.2, timestamp := 0#64 }, []) by simp [d0, cliPqxdhDirBobBeforeAccept, show m0.kpkId = bi.keysB.kpkId from hkpk]]
    simp only [List.length_nil, Nat.mul_zero, fileCapBytes, Nat.not_lt_zero, List.not_mem_nil, or_self, ↓reduceIte]
    exact ⟨_, rfl⟩
  obtain ⟨st1, hst1⟩ := hmk0
  refine ⟨st1, hst1, fun x g => ?_⟩
  have hb1 : cliPqxdhDirBobAfterAccept bi sigs = removeOpk st1 m0 := by
    change removeOpk ((markKyberUsed d0 m0).getD d0) m0 = removeOpk st1 m0
    rw [hst1]
    rfl
  have hpeer := (cliPqDirB1_props bi sigs).2.2.1
  change { removeOpk st1 m0 with peerId := some (bhIdKeyOf bi.hdr.ikAPk), session := some (x, g) } = _
  rw [← hb1, ← hpeer]

private theorem keysFor_cliPqDirB0_of_acceptKeys {S : SignalPqxdh.Setup} {ℓ : ℕ}
    (P : SignalPqxdh.Primitives) (W : PEParams) (bi : ModelDriverInstance S ℓ)
    (sigs : List.Vector (BitVec 8) 64 × List.Vector (BitVec 8) 64)
    (m : PreKeyMessageFields) (dk : SignalPqxdh.DRKey)
    (hids : m.spkId = bi.keysB.spkId ∧ m.kpkId = bi.keysB.kpkId)
    (hacc : SignalPqxdh.Model.acceptKeys P (acceptInput W bi.meB bi.keysB m) = some dk) :
    ∃ k, preKeysNamedBy (cliPqxdhDirBobBeforeAccept bi sigs) m = some k ∧
      k.spkId = bi.keysB.spkId ∧ k.spkPriv = bi.keysB.spkPriv ∧ k.kpkId = bi.keysB.kpkId ∧
      acceptInput W bi.meB k m = acceptInput W bi.meB bi.keysB m := by
  unfold preKeysNamedBy
  set d0 := cliPqxdhDirBobBeforeAccept bi sigs
  rw [show List.lookup m.spkId d0.signed =
    some { priv := bi.keysB.spkPriv, sig := sigs.1, timestamp := 0#64 } by simp [d0, cliPqxdhDirBobBeforeAccept, hids.1],
    show List.lookup m.kpkId d0.kyberOneTime = none by simp [d0, cliPqxdhDirBobBeforeAccept],
    show List.lookup m.kpkId d0.kyberLastResort = some ({ pub := bi.keysB.kpkPub, sec := bi.keysB.kpkSec, sig := sigs.2, timestamp := 0#64 }, []) by simp [d0, cliPqxdhDirBobBeforeAccept, hids.2]]
  dsimp only [Option.map]
  rcases hopk : m.opkId with _ | j
  · exact ⟨{ spkId := m.spkId, spkPriv := bi.keysB.spkPriv, kpkId := m.kpkId,
              kpkPub := bi.keysB.kpkPub, kpkSec := bi.keysB.kpkSec, opk := none },
      rfl, hids.1, rfl, hids.2, by simp [acceptInput, hopk]⟩
  · unfold SignalPqxdh.Model.acceptKeys at hacc
    have hinp_hdr : (acceptInput W bi.meB bi.keysB m).hdr.opkId? = some (u32 j) := by
      simp [acceptInput, hopk]
    rcases hkb : bi.keysB.opk with _ | ⟨j', sk⟩
    · rw [hinp_hdr, show (acceptInput W bi.meB bi.keysB m).opkBSk? = none by simp [acceptInput, hopk, hkb]] at hacc
      simp at hacc
    · by_cases hj : j = j'
      · subst hj
        dsimp only
        rw [show List.lookup j d0.oneTime = some (some sk) by simp [d0, cliPqxdhDirBobBeforeAccept, hkb]]
        refine ⟨bi.keysB, ?_, rfl, rfl, rfl, rfl⟩
        cases hkeys : bi.keysB
        rw [hkeys] at hkb hids
        dsimp only at hkb hids ⊢
        rw [hids.1, hids.2, hkb]
      · rw [hinp_hdr,
          show (acceptInput W bi.meB bi.keysB m).opkBSk? = none by simp [acceptInput, hopk, hkb, Ne.symm hj]] at hacc
        simp at hacc

private theorem lookup_readBackDir_some {paths : List String} {fs : String → Option Bytes} {p : String} {v : Bytes}
    (h : List.lookup p (readBackDir paths fs) = some v) : fs p = some v := by
  unfold readBackDir at h
  induction paths with
  | nil => simp at h
  | cons q qs ih =>
    rcases hfq : fs q with _ | bs
    · simp [hfq] at h
      exact ih h
    simp only [List.filterMap_cons, hfq, Option.map_some, List.lookup] at h
    by_cases hpq : (p == q) = true
    · simp only [hpq, Option.some.injEq] at h
      have := beq_iff_eq.mp hpq
      subst this h
      exact hfq
    · rw [Bool.eq_false_iff.mpr hpq] at h
      exact ih h

private theorem cliPqInputs_recv_eq_cliPqRecvInputsFromFiles (W : PEParams)
    (d st : PqParty) (rec c : Bytes) (rc : BitVec 256)
    (hp : d.party = st.party) (hraw : cliPqDirRaw W d rec = encodeDir W st) :
    cliPqInputs W d rec (.recv (partyAddress d.party.other)) [] (HMAC.keyToBytes32 rc) c =
      cliPqRecvInputsFromFiles st.party (encodeDir W st) c rc := by
  unfold cliPqInputs cliPqRecvInputsFromFiles cliPqRawInputs
  rw [hp, hraw]

private theorem paramsIdsWithSpqr_eq_paramsPqBIds (W : PEParams) (idA idB : IdentityKey) :
    paramsIdsWithSpqr W.C (spqrV1SessionUniformCoins W.C.F W.Q.K) idA idB = paramsPqBIds W idA idB := rfl

private theorem lookup_sessionFile_encodeDir_B (W : PEParams) (st : PqParty)
    (k : IdentityKey) (x : RecordExtras) (g : GhostState Bytes)
    (hp : st.party = .B) (hpeer : st.peerId = some k) (hsess : st.session = some (x, g)) :
    List.lookup (sessionFile (partyAddress .A)) (encodeDir W st) = some (encodeRecordUnderExtras (fun _ => x) g) := by
  unfold encodeDir
  rw [hp, show Party.B.other = .A from rfl, hpeer, hsess]
  simp [List.lookup, show (sessionFile (partyAddress .A) == addressFile) = false by decide,
    show (sessionFile (partyAddress .A) == identityKeyPairFile) = false by decide,
    show (sessionFile (partyAddress .A) == registrationIdFile) = false by decide,
    show (sessionFile (partyAddress .A) == identityFile (partyAddressName .A)) = false by decide]

private theorem cliPqRecv_prekey_first_spec {S : SignalPqxdh.Setup} {ℓ : ℕ}
    {run : CliRun} {X : UnreachedPqxdhPrimitives} {W : PEParams}
    (hspec : CliSpecPqxdh run X W) (bi : ModelDriverInstance S ℓ) (sigs : List.Vector (BitVec 8) 64 ×
      List.Vector (BitVec 8) 64)
    (idA idB : IdentityKey) (spkCoins aliceCoins : BitVec 256) (dk : SignalPqxdh.DRKey) (q_rem : ℕ)
    (inner : Bytes) (rc : BitVec 256)
    (hidA : idA = bhIdKeyOf bi.hdr.ikAPk) (hidB : idB = ⟨(keyPairOf W.C bi.meB.idPriv).publicKey⟩)
    (hspk : keyPairOf W.C bi.keysB.spkPriv = KeyPair.generate W.C spkCoins)
    (hlen : inner.length + 2048 < 2 ^ 32)
    (hcap : (wirePrekey :: (bhExpectedPreKeyMsg bi.meA.regId bi.hdr inner).bytes).length ≤ stdinCapBytes)
    (hids : (bhExpectedPreKeyMsg bi.meA.regId bi.hdr inner).spkId = bi.keysB.spkId ∧
            (bhExpectedPreKeyMsg bi.meA.regId bi.hdr inner).kpkId = bi.keysB.kpkId)
    (hacc : SignalPqxdh.Model.acceptKeys (modelPrims X W)
      (acceptInput W bi.meB bi.keysB (bhExpectedPreKeyMsg bi.meA.regId bi.hdr inner)) = some dk) :
    let m := bhExpectedPreKeyMsg bi.meA.regId bi.hdr inner
    let c := wirePrekey :: m.bytes
    let sB0 : BinState := { party := .B, bytes := [], epochs := { epoch := 0, chains := [] } }
    let P_v1 := paramsIdsWithSpqr W.C (spqrV1SessionUniformCoins W.C.F W.Q.K) idA idB
    let gB0 := (sessionSchemeFixedSpk P_v1 ℓ spkCoins).initB (bhKeySOf dk aliceCoins)
    let xB := bhRecvExtrasOfHdr bi.meA bi.meB bi.hdr
    (cliPqScheme run W ℓ bi sigs bi.stA0 sB0).receive sB0 c rc =
      ((sessionSchemeFixedSpk P_v1 ℓ spkCoins).receive gB0 inner rc).map
        (fun (gB', t, idx, pt) => (binStateOfUnderExtras (fun _ => xB) gB', t, idx, pt)) ∧
    (∀ gB' t idx pt, (sessionSchemeFixedSpk P_v1 ℓ spkCoins).receive gB0 inner rc = some (gB', t, idx, pt) →
      0 < q_rem → gB'.party = .B ∧ gB'.epoch = 1 ∧ gB'.session.pendingPreKey = false ∧
      gB'.session.remoteIdentity = some idA ∧
        CliPartyActiveInv W (cliPqxdhDirBobAfterAccept bi sigs) xB gB' (q_rem - 1)) := by
  intro m c sB0 P_v1 gB0 xB
  set d0 := cliPqxdhDirBobBeforeAccept bi sigs
  have hwf0 := wfPq_cliPqDirB0 W bi sigs
  have hdec_c : bhDecodePreKeyMsgE c = some m := bhDecodePreKeyMsgE_wirePrekey m
  obtain ⟨k, hk_for, hk_spkId, hk_spkPriv, hk_kpkId,
    hk_inp⟩ := keysFor_cliPqDirB0_of_acceptKeys (modelPrims X W) W bi sigs m dk hids hacc
  obtain ⟨st1, hmk_st1, hst1_b1⟩ := markKyberUsed_cliPqDirB0_expected bi sigs inner hids.2
  have hjoin := recvPrekeyState_join_eq_initB_receive X W bi.meB k m rc aliceCoins dk
    ⟨hids.1.trans hk_spkId.symm, hids.2.trans hk_kpkId.symm⟩ (hk_inp ▸ hacc)
  have hP_eq : paramsPqBIds W ⟨⟨m.idPub⟩⟩ ⟨(keyPairOf W.C bi.meB.idPriv).publicKey⟩ = P_v1 := by
    dsimp only [P_v1]
    rw [show (⟨⟨m.idPub⟩⟩ : IdentityKey) = idA from hidA.symm, ← hidB]
    rfl
  have hgB0_eq : P_v1.initB (initKeysOfSampled (HKDF.bytesToKey32 k.spkPriv.toList)
      ((HKDF.bytesToKey32 (ofU8 dk.rootKey), HKDF.bytesToKey32 (ofU8 dk.chainKey)), aliceCoins,
        HKDF.bytesToKey32 (ofU8 dk.pqrKey))) = gB0 := by
    dsimp only [gB0, sessionSchemeFixedSpk, Params.initB, initKeysOfSampled, bhKeySOf, bhBytesWord, P_v1,
      paramsIdsWithSpqr]
    rw [← keyPairOf_eq_keyPair_generate W.C k.spkPriv, hk_spkPriv, hspk]
  dsimp only at hjoin
  rw [hP_eq, hgB0_eq, show m.inner = inner from rfl] at hjoin
  have hmod_join : (pqRecvPrekeyModel X W d0 m rc).join =
      (P_v1.receive gB0 inner rc).map (fun (gB', _, _,
        pt) => ({ cliPqxdhDirBobAfterAccept bi sigs with session := some (xB, gB') }, pt)) := by
    unfold pqRecvPrekeyModel
    rcases htf : SignalMessage.tryFrom protoSignalCodec m.inner with err | msg
    · rw [show P_v1.receive gB0 inner rc = none by unfold Params.receive; rw [show SignalMessage.tryFrom P_v1.codec inner = .error err from htf]]
      rfl
    · dsimp only
      have htrust0 : (!d0.trusts ⟨⟨m.idPub⟩⟩) = false := by
        simp [d0, cliPqxdhDirBobBeforeAccept, PqParty.trusts, m, bhExpectedPreKeyMsg, bhIdKeyOf]
      change preKeysNamedBy d0 m = some k at hk_for
      change markKyberUsed d0 m = some st1 at hmk_st1
      simp only [htrust0, Bool.false_eq_true, ↓reduceIte, show d0.session = none from rfl, hk_for,
        show d0.party = .B from rfl, show d0.me = bi.meB from rfl]
      rcases hrps : recvPrekeyState X W .B bi.meB k m rc with _ | (_ | ⟨x', g', pt'⟩) <;>
        (rw [hrps] at hjoin; simp only [Option.join_none, Option.join_some] at hjoin ⊢)
      · rcases hrec : P_v1.receive gB0 inner rc with _ | _
        · rfl
        · rw [hrec] at hjoin
          simp at hjoin
      · rcases hrec : P_v1.receive gB0 inner rc with _ | _
        · rfl
        · rw [hrec] at hjoin
          simp at hjoin
      · rw [hmk_st1]
        rcases hrec : P_v1.receive gB0 inner rc with _ | ⟨gB', _, _, _⟩ <;> rw [hrec] at hjoin
        · simp at hjoin
        · simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hjoin
          rcases hjoin with ⟨hx', rfl, rfl⟩
          have : x' = xB := hx'
          subst this
          simp only [Option.map_some, Option.join_some]
          rw [hst1_b1 xB g']
  have hcomm := cliPqRecvPrekeyInitDir_eq_pqRecvPrekeyModel hspec d0 hwf0 rfl m rc hlen hcap
  rw [hmod_join] at hcomm
  have hinp_eq : cliPqInputs W (cliPqDirOf bi sigs sB0) sB0.bytes (.recv (partyAddress Party.B.other)) []
    (HMAC.keyToBytes32 rc) c =
      cliPqRecvInputsFromFiles d0.party (encodeDir W d0) c rc := by
    rw [show cliPqDirOf bi sigs sB0 = d0 from rfl]
    exact cliPqInputs_recv_eq_cliPqRecvInputsFromFiles W d0 d0 sB0.bytes c rc rfl (cliPqDirRawSpec_nil_eq_encodeDir
      W d0)
  have hpart1 : (cliPqScheme run W ℓ bi sigs bi.stA0 sB0).receive sB0 c rc =
      ((sessionSchemeFixedSpk P_v1 ℓ spkCoins).receive gB0 inner rc).map (fun (gB', t, idx,
        pt) => (binStateOfUnderExtras (fun _ => xB) gB', t, idx, pt)) := by
    change cliPqReceive run W ℓ bi sigs sB0 c rc = _
    unfold cliPqReceive
    dsimp only
    have hlen_ok : cliPqLenOk c = true := cliPqLenOk_of_decode_some hdec_c hlen
    have hwire_in : bhWireInnerBytes c = some inner := bhWireInnerBytes_of_decode_some hdec_c
    simp only [hlen_ok, show sB0.party = .B from rfl, hdec_c,
      show (sB0.bytes.isEmpty || sB0.epochs.epoch == 0) = true from rfl,
      show (c == wirePrekey :: (bhExpectedPreKeyMsg bi.meA.regId bi.hdr m.inner).bytes) = true from beq_self_eq_true c,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte, cliPqRecv, hwire_in]
    rw [hinp_eq]
    dsimp only [sessionSchemeFixedSpk]
    rcases hrec : P_v1.receive gB0 inner rc with _ | ⟨gB', t, idx, pt⟩ <;>
      (rw [hrec] at hcomm; simp only [Option.map_none, Option.map_some] at hcomm ⊢; unfold cliPqRecvPrekeyInitDir cliDirStateOf at hcomm)
    · rcases hrun : run (cliPqRecvInputsFromFiles d0.party (encodeDir W d0) c rc) with _ | out
      · rfl
      · cases out with
        | aborted => rfl
        | exited code _ _ =>
          cases code with
          | succ _ => rfl
          | zero =>
            rw [hrun] at hcomm
            rcases htf0 : SignalMessage.tryFrom protoSignalCodec m.inner with _ | _ <;> simp [htf0] at hcomm
    · have hrec' := hrec
      unfold Params.receive at hrec'
      rcases htf : SignalMessage.tryFrom P_v1.codec inner with _ | msg
      · rw [htf] at hrec'
        simp at hrec'
      rw [htf, show gB0.party = .B from rfl] at hrec'
      dsimp only at hrec'
      rcases hdec : SessionState.tryDecryptFromRecord P_v1.C P_v1.spqr
        (P_v1.expectedAddrs .B) msg .whisper rc gB0.session with ⟨_ | _, _⟩
      · rw [hdec] at hrec'
        simp at hrec'
      · rw [hdec, show gB0.session.receiverChains.findIdx? (fun rc_1 => rc_1.senderRatchetKey ==
          msg.senderRatchetKey) = none by rfl] at hrec'
        simp only [Option.some.injEq, Prod.mk.injEq] at hrec'
        rcases hrec' with ⟨_, rfl, rfl, rfl⟩
        rcases hrun : run (cliPqRecvInputsFromFiles d0.party (encodeDir W d0) c rc) with _ | out
        · rw [hrun] at hcomm
          simp at hcomm
        · cases out with
          | aborted =>
            rw [hrun] at hcomm
            simp at hcomm
          | exited code _ fs =>
            cases code with
            | succ _ =>
              rw [hrun] at hcomm
              simp at hcomm
            | zero =>
              rw [hrun, show SignalMessage.tryFrom protoSignalCodec m.inner = .ok msg from htf] at hcomm
              simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hcomm
              rcases hcomm with ⟨hds_eq, rfl⟩
              have hb1_p := cliPqDirB1_props bi sigs
              have hrb : readBackDir (pqPartyCandidatePathsOf d0) fs =
                  encodeDir W { cliPqxdhDirBobAfterAccept bi sigs with session := some (xB, gB') } :=
                congrArg CliDirState.dirFiles hds_eq
              have hfs := lookup_readBackDir_some (hrb.symm ▸
                lookup_sessionFile_encodeDir_B W { cliPqxdhDirBobAfterAccept bi sigs with session := some (xB, gB') }
                  (bhIdKeyOf bi.hdr.ikAPk) xB gB' hb1_p.1 hb1_p.2.2.1 rfl)
              have hep_recv : sB0.epochs.recv msg.senderRatchetKey = (1, ⟨1, [(msg.senderRatchetKey, 1)]⟩) := by
                simp [sB0, EpochGhost.recv, maxReceiverChains]
              have hep_gB' : EpochGhost.mk 1 [(msg.senderRatchetKey,
                1)] = EpochGhost.ofGhost gB' := congrArg CliDirState.epochs hds_eq
              have hbin_eq : BinState.mk .B (encodeRecordUnderExtras (fun _ => xB) gB') (EpochGhost.ofGhost gB') =
                binStateOfUnderExtras (fun _ => xB) gB' := by
                unfold binStateOfUnderExtras
                rw [(params_receive_party_and_remoteId P_v1 gB0 gB' inner rc hrec).1]
                rfl
              simp only [cliPqAfter, Party.other, hfs, Option.getD_some, Option.map_some,
                show SignalMessage.tryFrom protoSignalCodec inner = .ok msg from htf,
                hep_recv, hep_gB', hbin_eq, show gB0.epoch + 1 = 1 from rfl]
  refine ⟨hpart1, fun gB' t idx pt hrec_s _ => ?_⟩
  dsimp only [sessionSchemeFixedSpk] at hrec_s
  rcases hpm_ex : P_v1.receive gB0 inner rc with _ | ⟨g1, t1, idx1, pt1⟩
  · rw [hpm_ex] at hrec_s
    simp at hrec_s
  rw [hpm_ex] at hrec_s
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hrec_s
  rcases hrec_s with ⟨rfl, rfl, rfl, rfl⟩
  have hmod_some : pqRecvPrekeyModel X W d0 m rc =
    some (some ({ cliPqxdhDirBobAfterAccept bi sigs with session := some (xB, g1) }, pt1)) := by
    rw [hpm_ex] at hmod_join
    rcases hpm : pqRecvPrekeyModel X W d0 m rc with _ | (_ | v) <;> rw [hpm] at hmod_join <;> simp at hmod_join
    rw [hmod_join]
  have hb1_lr : lastResortUses { cliPqxdhDirBobAfterAccept bi sigs with session := some (xB, g1) } ≤ 1 :=
    (cliPqDirB1_props bi sigs).2.2.2.2.2
  have hwf_b1 := (wfPq_step_r3 hwf0 (PqStep.recvPrekey m rc _ pt1 hlen (fun _ _ hs =>
    nomatch hs) hmod_some) (Nat.lt_of_le_of_lt hb1_lr (by decide))).1
  have hp_props := BhAdapterIjHelpersV1.paramsV1_receive_whisper_props W W.Q.K idA idB gB0 inner rc hpm_ex
    (fun _ h => nomatch h)
      (Nat.zero_le _) rfl (LibsignalBinary.UntrustedSpecs.SpqrV1.StateSize.validState_spqrV1Init W.C.F W.Q.K .b2a _)
    (by have : gB0.session.pqRatchetState.length ≤ 640 := spqrV1Init_length_le W.C.F W.Q.K .b2a _; omega)
  exact ⟨hp_props.1, by have hg0_ep : gB0.epoch = 0 := rfl; have hep1 := hp_props.2.2.2.2.1 rfl; rw [hg0_ep] at hep1; exact hep1, hp_props.2.1,
    (params_receive_party_and_remoteId P_v1 gB0 g1 inner rc hpm_ex).2, hwf_b1,
    Nat.lt_of_le_of_lt hb1_lr (by decide), hp_props.2.2.2.2.2.1, pqLength_le_286196_of_wfPq hwf_b1⟩

/-- Shared post-`hcomm` core for Bob's already-active `cliPqReceive` (whisper & matched prekey). -/
private theorem cliPqRecv_active_core {S : SignalPqxdh.Setup} {ℓ : ℕ}
    {run : CliRun} {X : UnreachedPqxdhPrimitives} {W : PEParams}
    (bi : ModelDriverInstance S ℓ) (sigs : List.Vector (BitVec 8) 64 × List.Vector (BitVec 8) 64)
    (idA idB : IdentityKey) (spkCoins : BitVec 256)
    (x : RecordExtras) (g : GhostState Bytes) (q_rem : ℕ)
    (c body : Bytes) (rc : BitVec 256)
    (hact : CliPartyActiveInv W (cliPqxdhDirBobAfterAccept bi sigs) x g q_rem)
    (hp : g.party = .B) (hep : 0 < g.epoch)
    (hidA : idA = bhIdKeyOf bi.hdr.ikAPk) (hrem : g.session.remoteIdentity = some idA)
    (hlen_body : body.length < 2 ^ 32)
    (hrecv_eq : (cliPqScheme run W ℓ bi sigs bi.stA0 bi.stB0).receive (binStateOfUnderExtras (fun _ => x) g) c rc =
      (cliPqRecv run W (cliPqDirOf bi sigs (binStateOfUnderExtras (fun _ => x) g))
        (binStateOfUnderExtras (fun _ => x) g) c rc).map (fun (s', t, idx, pt) => (s', t, idx,
          padOrTruncatePlain ℓ pt)))
    (hwire_in : bhWireInnerBytes c = some body)
    (hcomm :
      let st := { cliPqxdhDirBobAfterAccept bi sigs with session := some (x, g) }
      let s := cliDirStateOf W st
      let P_v1 := paramsIdsWithSpqr W.C (spqrV1SessionUniformCoins W.C.F W.Q.K) idA idB
      (match run (cliPqRecvInputsFromFiles s.party s.dirFiles c rc),
          SignalMessage.tryFrom protoSignalCodec body with
      | some (.exited 0 pt fs), .ok msg =>
        let (t, e) := s.epochs.recv msg.senderRatchetKey
        some ({ s with dirFiles := readBackDir s.candidatePaths fs, epochs := e }, t, msg.counter.toNat + 1, pt)
      | some (.exited 0 pt fs), .error _ =>
        some ({ s with dirFiles := readBackDir s.candidatePaths fs }, s.epochs.epoch, 0, pt)
      | _, _ => none) =
      (P_v1.receive g body rc).map fun (g', t, idx, pt) =>
        (cliDirStateOf W { st with peerId := some idA, session := some (x, g') }, t, idx, pt)) :
    let sB := binStateOfUnderExtras (fun _ => x) g
    let P_v1 := paramsIdsWithSpqr W.C (spqrV1SessionUniformCoins W.C.F W.Q.K) idA idB
    (cliPqScheme run W ℓ bi sigs bi.stA0 bi.stB0).receive sB c rc =
      ((sessionSchemeFixedSpk P_v1 ℓ spkCoins).receive g body rc).map
        (fun (g', t, idx, pt) => (binStateOfUnderExtras (fun _ => x) g', t, idx, pt)) ∧
    (∀ g' t idx pt, (sessionSchemeFixedSpk P_v1 ℓ spkCoins).receive g body rc = some (g', t, idx, pt) →
      g'.party = .B ∧ 0 < g'.epoch ∧ g'.session.pendingPreKey = false ∧
      g'.session.remoteIdentity = some idA ∧
        CliPartyActiveInv W (cliPqxdhDirBobAfterAccept bi sigs) x g' (q_rem - 1)) := by
  intro sB P_v1
  set d1 := cliPqxdhDirBobAfterAccept bi sigs; set st := { d1 with session := some (x, g) }
  have hb1_p := cliPqDirB1_props bi sigs
  have hst_peer : st.peerId = some idA := by
    change d1.peerId = some idA
    rw [hidA]
    exact hb1_p.2.2.1
  have hst_trust : st.trusts idA = true := by
    unfold PqParty.trusts
    rw [hst_peer]
    simp
  obtain ⟨⟨g₀, hR₀, _, hsess₀⟩, _, _⟩ := hact.1.1 x g rfl
  have hrc_len : g.session.receiverChains.length ≤ maxReceiverChains := by
    rw [← hsess₀]
    exact (reachPq_invCli hR₀).receiverChains_len
  have hsB_empty : sB.bytes.isEmpty = false := encodeRecordX_isEmpty_eq_false (fun _ => x) g
  have hinp_eq : cliPqInputs W (cliPqDirOf bi sigs sB) sB.bytes (.recv (partyAddress Party.B.other)) []
    (HMAC.keyToBytes32 rc) c =
      cliPqRecvInputsFromFiles st.party (encodeDir W st) c rc := by
    have hd_of : cliPqDirOf bi sigs sB = d1 := by
      simp [cliPqDirOf, show sB.party = .B from hp, hsB_empty, d1]
    rw [hd_of, ← hb1_p.1]
    exact cliPqInputs_recv_eq_cliPqRecvInputsFromFiles W d1 st sB.bytes c rc
      rfl (cliPqDirRawSpec_encodeRecordX_eq_encodeDir W d1 x g)
  have hpart1 : (cliPqScheme run W ℓ bi sigs bi.stA0 bi.stB0).receive sB c rc =
      ((sessionSchemeFixedSpk P_v1 ℓ spkCoins).receive g body rc).map (fun (g', t, idx,
        pt) => (binStateOfUnderExtras (fun _ => x) g', t, idx, pt)) := by
    rw [hrecv_eq]
    unfold cliPqRecv
    rw [show sB.party = .B from hp, hwire_in, hinp_eq]
    dsimp only [sessionSchemeFixedSpk]
    dsimp only at hcomm
    rcases hrec : P_v1.receive g body rc with _ | ⟨g', t, idx, pt⟩ <;>
      (rw [hrec] at hcomm; simp only [Option.map_none, Option.map_some, cliDirStateOf] at hcomm ⊢)
    · rcases hrun : run (cliPqRecvInputsFromFiles st.party (encodeDir W st) c rc) with _ | out
      · rfl
      · cases out with
        | aborted => rfl
        | exited code _ _ =>
          cases code with
          | succ _ => rfl
          | zero =>
            rw [hrun] at hcomm
            rcases htf0 : SignalMessage.tryFrom protoSignalCodec body with _ | _ <;> simp [htf0] at hcomm
    · have hrec' := hrec
      unfold Params.receive at hrec'
      rcases htf : SignalMessage.tryFrom P_v1.codec body with _ | msg
      · rw [htf] at hrec'
        simp at hrec'
      rcases hrun : run (cliPqRecvInputsFromFiles st.party (encodeDir W st) c rc) with _ | out
      · rw [hrun] at hcomm
        simp at hcomm
      · cases out with
        | aborted =>
          rw [hrun] at hcomm
          simp at hcomm
        | exited code _ fs =>
          cases code with
          | succ _ =>
            rw [hrun] at hcomm
            simp at hcomm
          | zero =>
            rw [hrun, show SignalMessage.tryFrom protoSignalCodec body = .ok msg from htf] at hcomm
            simp only [Option.some.injEq, Prod.mk.injEq] at hcomm
            rcases hcomm with ⟨hds_eq, ht_eq, hidx_eq, rfl⟩
            have hep_eq : (EpochGhost.ofGhost g).recv msg.senderRatchetKey = (t, EpochGhost.ofGhost g') :=
              Prod.ext ht_eq (by simpa using congrArg CliDirState.epochs hds_eq)
            have hrb : readBackDir (pqPartyCandidatePathsOf st) fs =
                encodeDir W { st with peerId := some idA, session := some (x, g') } :=
                  congrArg CliDirState.dirFiles hds_eq
            have hfs := lookup_readBackDir_some (hrb.symm ▸
              lookup_sessionFile_encodeDir_B W
                { st with peerId := some idA, session := some (x, g') } idA x g' hb1_p.1 rfl rfl)
            have hbin_eq : BinState.mk .B (encodeRecordUnderExtras (fun _ => x) g') (EpochGhost.ofGhost g') =
              binStateOfUnderExtras (fun _ => x) g' := by
              unfold binStateOfUnderExtras
              rw [(params_receive_party_and_remoteId P_v1 g g' body rc hrec).1.trans hp]
            simp only [cliPqAfter, Party.other, hfs, Option.getD_some, Option.map_some,
              show SignalMessage.tryFrom protoSignalCodec body = .ok msg from htf,
              show (binStateOfUnderExtras (fun _ => x) g).epochs =
                EpochGhost.ofGhost g from rfl, hep_eq, hidx_eq, hbin_eq]
  refine ⟨hpart1, fun g' t idx pt hrec_s => ?_⟩
  dsimp only [sessionSchemeFixedSpk] at hrec_s
  rcases hrec : P_v1.receive g body rc with _ | ⟨g1, t1, idx1, pt1⟩
  · rw [hrec] at hrec_s
    simp at hrec_s
  rw [hrec] at hrec_s
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hrec_s
  rcases hrec_s with ⟨rfl, rfl, rfl, rfl⟩
  have hp_props := BhAdapterIjHelpersV1.paramsV1_receive_whisper_props W W.Q.K idA idB g body rc hrec
    (by rw [← hsess₀]; intro rc_c hrc_c mk hmk; exact ((reachPq_invCli hR₀).receiverChains_inv rc_c hrc_c).2.2.2 mk hmk)
    hrc_len hact.2.2.1 (by rw [← hsess₀]; exact reachPq_validState_cli hR₀) (by have := hact.2.2.2; omega)
  have hrec_raw := hrec
  unfold Params.receive at hrec_raw
  rcases htf : SignalMessage.tryFrom P_v1.codec body with _ | msg
  · rw [htf] at hrec_raw
    simp at hrec_raw
  rw [htf, hp] at hrec_raw
  dsimp only at hrec_raw
  rcases hdec : SessionState.tryDecryptFromRecord W.C (pqxdhSpqrSession W)
      ((pqxdhSessionParams W).expectedAddrs .B) msg .whisper rc g.session with ⟨err | pt_d, s_dec⟩
  · rw [show SessionState.tryDecryptFromRecord P_v1.C P_v1.spqr (P_v1.expectedAddrs .B) msg .whisper rc g.session =
      (.error err, s_dec) from hdec] at hrec_raw
    simp at hrec_raw
  · rw [show SessionState.tryDecryptFromRecord P_v1.C P_v1.spqr (P_v1.expectedAddrs .B) msg .whisper rc g.session =
      (.ok pt_d, s_dec) from hdec] at hrec_raw
    simp only [Option.some.injEq, Prod.mk.injEq] at hrec_raw
    have hg1_sess : g1.session = s_dec := by rw [← hrec_raw.1]
    have hs_rem : s_dec.remoteIdentity = some idA := by
      have hvr := (LibsignalBinary.UntrustedSpecs.SignalSession.tryDecryptFromRecord_sessionVersion_remoteIdentity W.C (pqxdhSpqrSession W)
        ((pqxdhSessionParams W).expectedAddrs .B) msg .whisper rc g.session).2; rw [hdec, hrem] at hvr; exact hvr
    let st_raw : PqParty := { st with peerId := some idA, session := some (x, { g with session := s_dec }) }
    have hmod : pqRecvWhisperModel W st body rc = some (some (st_raw, pt_d)) := by
      simp [pqRecvWhisperModel, pqxdhSessionDecryptModel, st,
        show SignalMessage.tryFrom protoSignalCodec body = .ok msg from htf, hp, hdec, hs_rem, hst_trust, st_raw]
    have hwf_raw := (wfPq_step_r3 (X := X) hact.1 (PqStep.recvWhisper (X :=
      X) body rc st_raw pt_d hlen_body hmod) (by simpa [st_raw, st, lastResortUses] using hact.2.1)).1
    have hst_eq : st_raw = { d1 with session := some (x, { g with session := s_dec }) } := by
      dsimp only [st_raw, st]
      rw [show d1.peerId = some idA from hst_peer]
    rw [hst_eq] at hwf_raw
    have hwf_g1 : PqxdhPartyInSpecDomain W { d1 with session := some (x, g1) } :=
      ⟨fun x' g' hs' => by
        simp only [Option.some.injEq, Prod.mk.injEq] at hs'
        rcases hs' with ⟨rfl, rfl⟩
        obtain ⟨⟨g₀', hR₀', hp₀', hs₀'⟩, _, hrec_len⟩ := hwf_raw.1 x { g with session := s_dec } rfl
        exact ⟨⟨g₀', hR₀', hp₀'.trans hp_props.1.symm, hs₀'.trans hg1_sess.symm⟩, (hp_props.1.trans hp).trans hb1_p.1.symm,
          by simpa [encodeRecordUnderExtras, hg1_sess] using hrec_len⟩,
       fun f hf => hwf_raw.2.1 f (by rwa [show encodeDir W { d1 with session := some (x, g1) } = encodeDir W { d1 with session := some (x, { g with session := s_dec }) } by unfold encodeDir encodeRecordUnderExtras; simp [hg1_sess]] at hf),
       hwf_raw.2.2⟩
    exact ⟨hp_props.1.trans hp, by rcases hp_props.2.2.2.1 with h | h <;> omega, hp_props.2.1, hg1_sess ▸ hs_rem,
      hwf_g1, by simpa [lastResortUses] using hact.2.1, hp_props.2.2.2.2.2.1, pqLength_le_286196_of_wfPq hwf_g1⟩

private theorem cliPqRecv_whisper_spec {S : SignalPqxdh.Setup} {ℓ : ℕ}
    {run : CliRun} {X : UnreachedPqxdhPrimitives} {W : PEParams}
    (hspec : CliSpecPqxdh run X W) (bi : ModelDriverInstance S ℓ) (sigs : List.Vector (BitVec 8) 64 ×
      List.Vector (BitVec 8) 64)
    (idA idB : IdentityKey) (spkCoins : BitVec 256) (x : RecordExtras) (g : GhostState Bytes) (q_rem : ℕ)
    (body : Bytes) (rc : BitVec 256)
    (hact : CliPartyActiveInv W (cliPqxdhDirBobAfterAccept bi sigs) x g q_rem)
    (_hq : 0 < q_rem) (hp : g.party = .B) (hep : 0 < g.epoch)
    (hidA : idA = bhIdKeyOf bi.hdr.ikAPk) (hrem : g.session.remoteIdentity = some idA)
    (hlen : (wireWhisper :: body).length < 2 ^ 32) (hcap : (wireWhisper :: body).length ≤ stdinCapBytes) :
    let c := wireWhisper :: body
    let sB := binStateOfUnderExtras (fun _ => x) g
    let P_v1 := paramsIdsWithSpqr W.C (spqrV1SessionUniformCoins W.C.F W.Q.K) idA idB
    (cliPqScheme run W ℓ bi sigs bi.stA0 bi.stB0).receive sB c rc =
      ((sessionSchemeFixedSpk P_v1 ℓ spkCoins).receive g body rc).map
        (fun (g', t, idx, pt) => (binStateOfUnderExtras (fun _ => x) g', t, idx, pt)) ∧
    (∀ g' t idx pt, (sessionSchemeFixedSpk P_v1 ℓ spkCoins).receive g body rc = some (g', t, idx, pt) →
      g'.party = .B ∧ 0 < g'.epoch ∧ g'.session.pendingPreKey = false ∧
      g'.session.remoteIdentity = some idA ∧
        CliPartyActiveInv W (cliPqxdhDirBobAfterAccept bi sigs) x g' (q_rem - 1)) := by
  set d1 := cliPqxdhDirBobAfterAccept bi sigs; set st := { d1 with session := some (x, g) }
  have hb1_p := cliPqDirB1_props bi sigs
  obtain ⟨⟨g₀, hR₀, _, hsess₀⟩, _, _⟩ := hact.1.1 x g rfl
  have hst_peer : st.peerId = some idA := by
    change d1.peerId = some idA
    rw [hidA]
    exact hb1_p.2.2.1
  have hst_trust : st.trusts idA = true := by
    unfold PqParty.trusts
    rw [hst_peer]
    simp
  have hcomm := cliPqRecvWhisperDir_eq_paramsPqBIds_receive (X := X) hspec st hact.1 idA idB x g idA rfl
    hact.2.2.1 (hsess₀ ▸ (reachPq_invCli hR₀).receiverChains_len)
      (hp.trans hb1_p.1.symm) hrem hst_trust body rc hlen hcap
  rw [← paramsIdsWithSpqr_eq_paramsPqBIds W idA idB] at hcomm
  unfold cliPqRecvWhisperDir at hcomm
  exact cliPqRecv_active_core (X :=
    X) bi sigs idA idB spkCoins x g q_rem (wireWhisper :: body) body rc hact hp hep hidA hrem
    (by simp at hlen; omega)
    (by change cliPqReceive run W ℓ bi sigs _ _ _ = _; unfold cliPqReceive; dsimp only
        have hsB_empty : (binStateOfUnderExtras (fun _ =>
          x) g).bytes.isEmpty = false := encodeRecordX_isEmpty_eq_false (fun _ => x) g
        have hsB_ep : ((binStateOfUnderExtras (fun _ => x) g).bytes.isEmpty || (binStateOfUnderExtras (fun _ =>
          x) g).epochs.epoch == 0) = false := by
          simp [hsB_empty, show (binStateOfUnderExtras (fun _ => x) g).epochs.epoch = g.epoch from rfl,
            Nat.ne_of_gt hep]
        have hmal_f : bhMalformedPreKeyForBob (!(binStateOfUnderExtras (fun _ => x) g).bytes.isEmpty)
            bi.hdr (wireWhisper :: body) = false := by
          unfold bhMalformedPreKeyForBob
          rw [bhDecodePreKeyMsgE_wireWhisper_cons]
          simp [wireWhisper, wirePrekey]
        simp only [cliPqLenOk_wireWhisper hlen, show (binStateOfUnderExtras (fun _ => x) g).party = .B from hp,
          bhDecodePreKeyMsgE_wireWhisper_cons, hmal_f, hsB_ep, show ((wireWhisper :: body).head? ==
            some wireWhisper) = true from rfl,
          Bool.not_true, Bool.false_eq_true, ↓reduceIte])
    (bhWireInnerBytes_wireWhisper_cons body) hcomm

private theorem cliPqRecv_prekey_matched_spec {S : SignalPqxdh.Setup} {ℓ : ℕ}
    {run : CliRun} {X : UnreachedPqxdhPrimitives} {W : PEParams}
    (hspec : CliSpecPqxdh run X W) (bi : ModelDriverInstance S ℓ) (sigs : List.Vector (BitVec 8) 64 ×
      List.Vector (BitVec 8) 64)
    (idA idB : IdentityKey) (spkCoins : BitVec 256) (x : RecordExtras) (g : GhostState Bytes) (q_rem : ℕ)
    (c : Bytes) (m : PreKeyMessageFields) (rc : BitVec 256)
    (hact : CliPartyActiveInv W (cliPqxdhDirBobAfterAccept bi sigs) x g q_rem)
    (_hq : 0 < q_rem) (hp : g.party = .B) (hep : 0 < g.epoch)
    (hx : x.aliceBaseKey = djbKey (u8Vec 32 bi.hdr.ekAPk))
    (hidA : idA = bhIdKeyOf bi.hdr.ikAPk) (hrem : g.session.remoteIdentity = some idA)
    (hdec_c : bhDecodePreKeyMsgE c = some m) (hhdr : (bhHdrOfPreKeyMsg m == bi.hdr) = true)
    (hlen : m.inner.length + 2048 < 2 ^ 32) (hcap : c.length ≤ stdinCapBytes) :
    let sB := binStateOfUnderExtras (fun _ => x) g
    let P_v1 := paramsIdsWithSpqr W.C (spqrV1SessionUniformCoins W.C.F W.Q.K) idA idB
    (cliPqScheme run W ℓ bi sigs bi.stA0 bi.stB0).receive sB c rc =
      ((sessionSchemeFixedSpk P_v1 ℓ spkCoins).receive g m.inner rc).map
        (fun (g', t, idx, pt) => (binStateOfUnderExtras (fun _ => x) g', t, idx, pt)) ∧
    (∀ g' t idx pt, (sessionSchemeFixedSpk P_v1 ℓ spkCoins).receive g m.inner rc = some (g', t, idx, pt) →
      g'.party = .B ∧ 0 < g'.epoch ∧ g'.session.pendingPreKey = false ∧
      g'.session.remoteIdentity = some idA ∧
        CliPartyActiveInv W (cliPqxdhDirBobAfterAccept bi sigs) x g' (q_rem - 1)) := by
  set d1 := cliPqxdhDirBobAfterAccept bi sigs; set st := { d1 with session := some (x, g) }
  have hb1_p := cliPqDirB1_props bi sigs
  have hhdr_eq : bhHdrOfPreKeyMsg m = bi.hdr := beq_iff_eq.mp hhdr
  have hm_idA : (⟨⟨m.idPub⟩⟩ : IdentityKey) = idA := by
    rw [hidA, ← hhdr_eq]
    simp [bhHdrOfPreKeyMsg, bhIdKeyOf, u8Vec_vecU8]
  obtain ⟨⟨g₀, hR₀, _, hsess₀⟩, _, _⟩ := hact.1.1 x g rfl
  have hmatch : PqSessionMatches x g m :=
    ⟨hx.trans (congrArg djbKey (hhdr_eq ▸ u8Vec_vecU8 m.baseKey)), hsess₀ ▸ (reachPq_invCli hR₀).sessionVersion_eq⟩
  have hst_peer : st.peerId = some ⟨⟨m.idPub⟩⟩ := by
    change d1.peerId = some _
    rw [hm_idA, hidA]
    exact hb1_p.2.2.1
  have hst_trust : st.trusts ⟨⟨m.idPub⟩⟩ = true := by
    unfold PqParty.trusts
    rw [hst_peer]
    simp
  obtain ⟨hc_wire, _⟩ := bhDecodePreKeyMsgE_eq_some_imp hdec_c
  have hcomm := cliPqRecvPrekeyMatchingDir_eq_paramsPqBIds_receive (X := X) hspec st hact.1 idA idB x g m rfl
    hact.2.2.1 (hsess₀ ▸ (reachPq_invCli hR₀).receiverChains_len) (hp.trans hb1_p.1.symm) hmatch
      (hm_idA ▸ hrem) hst_trust rc hlen (hc_wire ▸ hcap)
  rw [← paramsIdsWithSpqr_eq_paramsPqBIds W idA idB] at hcomm
  unfold cliPqRecvPrekeyMatchingDir at hcomm
  rw [← hc_wire, hm_idA] at hcomm
  exact cliPqRecv_active_core (X := X) bi sigs idA idB spkCoins x g q_rem c m.inner rc hact hp hep hidA hrem (by omega)
    (by change cliPqReceive run W ℓ bi sigs _ _ _ = _; unfold cliPqReceive; dsimp only
        have hsB_empty : (binStateOfUnderExtras (fun _ =>
          x) g).bytes.isEmpty = false := encodeRecordX_isEmpty_eq_false (fun _ => x) g
        have hsB_ep : ((binStateOfUnderExtras (fun _ => x) g).bytes.isEmpty || (binStateOfUnderExtras (fun _ =>
          x) g).epochs.epoch == 0) = false := by
          simp [hsB_empty, show (binStateOfUnderExtras (fun _ => x) g).epochs.epoch = g.epoch from rfl,
            Nat.ne_of_gt hep]
        simp only [cliPqLenOk_of_decode_some hdec_c hlen, show (binStateOfUnderExtras (fun _ => x) g).party = .B from hp,
          hdec_c, hsB_ep, hhdr, Bool.not_true, Bool.false_eq_true, ↓reduceIte])
    (bhWireInnerBytes_of_decode_some hdec_c) hcomm

/-! ## `L_bh` Bob SM query unfolding -/

private theorem simulateQ_cliE2EDrvImplWith_sm_query {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    (P : SignalPqxdh.Primitives)
      (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
    (C : Crypto) (K : LibsignalSpqrV1.MlKem) (qep : ℕ) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (i : ℕ) (sq : (SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Domain)
    (σ_e2e : BHE2EDrvState S ℓ) :
    (simulateQ (cliE2EDrvImplWith P ki C K qep decT encT)
      (liftM ((unifSpec + bhTargetGameSpec S ℓ (BitVec 512)).query (.inr (.inr ⟨i, sq⟩))) :
        OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) _)).run σ_e2e =
    (bhE2EStepLocalSm C K qep decT encT σ_e2e i sq >>= fun (sr, σ_e2e') =>
      pure (bhUnpackSmResp sq sr, σ_e2e')) := by
  simp only [simulateQ_query, OracleSpec.query_def]
  dsimp [OracleQuery.cont, OracleQuery.input, cliE2EDrvImplWith]
  simp only [id_map, StateT.run_bind, StateT.run_get, StateT.run_pure, StateT.run_set, StateT.run_monadLift,
    monadLift_self, bind_assoc, pure_bind]

private def cliBobAdapterUpdate {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    (_decT : PublicKey → Option Pt) (_encT : Pt → PublicKey)
    (inst : BHAdapterInstMeta S) (c : Bytes) (σ_ad : CliAdapterState S) (i : ℕ)
    (optRr : Option (SM.RecvResult (Plain ℓ))) : CliAdapterState S :=
  match optRr with
  | some (.accepted _ _ _) =>
    ((fun j => if j = i then some (bhShallowUpdateInstMeta inst false true c).2 else σ_ad.1 j), σ_ad.2)
  | _ => σ_ad

local macro "close_bob_sm_bind" : tactic => `(tactic| (
  simp (config := { failIfUnchanged := false }) only [
    StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_pure, StateT.run_monadLift,
    monadLift_self, simulateQ_bind, simulateQ_pure,
    Option.map_none, Option.map_some, List.isEmpty_nil, List.isEmpty_cons,
    Bool.not_false, Bool.not_true, Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false,
    Bool.false_eq_true, beq_self_eq_true, ↓reduceIte,
    map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
  rw [simulateQ_cliE2EDrvImplWith_sm_query]
  simp (config := { failIfUnchanged := false }) only [
    bhUnpackSmResp, simulateQ_pure, StateT.run_pure, Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind]
  try (congr 1; funext ⟨_, _⟩; rfl)))

private theorem cliComposedAdapterImplWith_dl_B_run {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    (P : SignalPqxdh.Primitives)
      (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
    (C : Crypto) (K : LibsignalSpqrV1.MlKem) (qep : ℕ) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (i : ℕ) (c : Bytes) (σ_ad : CliAdapterState S) (σ_e2e : BHE2EDrvState S ℓ) :
    (((cliComposedAdapterImplWith P ki C K qep decT encT (.inr ⟨i, .inl (.inl (.inr (.B, c)))⟩)).run σ_ad).run σ_e2e) =
      match σ_ad.1 i with
      | none => pure ((none, σ_ad), σ_e2e)
      | some inst =>
        match bhDecodePreKeyMsgE c with
        | some m =>
          match m.inner with
          | [] =>
            bhE2EStepLocalSm C K qep decT encT σ_e2e i (.inl (.inr (.B, []))) >>= fun (_, σ_e2e') => pure ((none,
              σ_ad), σ_e2e')
          | _ :: _ => bhE2EStepLocalSm C K qep decT encT σ_e2e i (.inl (.inl (.inr (.B, c)))) >>= fun (sr, σ_e2e') =>
              pure ((sr.2.1, cliBobAdapterUpdate decT encT inst c σ_ad i sr.2.1), σ_e2e')
        | none =>
          match c with
          | [] =>
            bhE2EStepLocalSm C K qep decT encT σ_e2e i (.inl (.inr (.B, []))) >>= fun (_, σ_e2e') => pure ((none,
              σ_ad), σ_e2e')
          | t :: body =>
            if t == wireWhisper then
              match bhDecodePreKeyMsgE body with
              | some _ =>
                bhE2EStepLocalSm C K qep decT encT σ_e2e i (.inl (.inr (.B, t :: body))) >>= fun (_,
                  σ_e2e') => pure ((none, σ_ad), σ_e2e')
              | none =>
                match body with
                | [] =>
                  bhE2EStepLocalSm C K qep decT encT σ_e2e i (.inl (.inr (.B, []))) >>= fun (_,
                    σ_e2e') => pure ((none, σ_ad), σ_e2e')
                | b :: bs =>
                  bhE2EStepLocalSm C K qep decT encT σ_e2e i (.inl (.inl (.inr (.B, b :: bs)))) >>= fun (sr,
                    σ_e2e') => pure ((sr.2.1, σ_ad), σ_e2e')
            else bhE2EStepLocalSm C K qep decT encT σ_e2e i (.inl (.inr (.B, wireWhisper :: t :: body))) >>= fun (_,
              σ_e2e') => pure ((none, σ_ad), σ_e2e') := by
  change (simulateQ (cliE2EDrvImplWith P ki C K qep decT encT)
    ((bhShallowAdapterImpl S ℓ (BitVec 512) (.inr (.inr ⟨i, .inl (.inl (.inr (.B, c)))⟩))).run σ_ad)).run σ_e2e = _
  dsimp [bhShallowAdapterImpl, bhShallowAdapterGameStep, bhShallowQueryTarget, bhShallowWrapWhisper,
    bhShallowSplitWhisper, bhShallowParsePreKey, bhShallowBobUpdate, cliBobAdapterUpdate]
  rcases σ_ad.1 i with _ | inst
  · simp [simulateQ_pure, StateT.run_pure]
  rcases Option.eq_none_or_eq_some (bhDecodePreKeyMsgE c) with hdec | ⟨m, hdec⟩
  · simp only [hdec, Option.map_none]
    rcases c with _ | ⟨t, body⟩
    · close_bob_sm_bind
    · dsimp only
      cases (t == wireWhisper)
      · close_bob_sm_bind
      · simp only [↓reduceIte]
        rcases Option.eq_none_or_eq_some (bhDecodePreKeyMsgE body) with hdb | ⟨_, hdb⟩
        · simp only [hdb, Option.map_none]
          rcases body with _ | ⟨_, _⟩ <;> close_bob_sm_bind
        · simp only [hdb, Option.map_some]
          close_bob_sm_bind
  · simp only [hdec, Option.map_some]
    rcases hin : m.inner with _ | ⟨_, _⟩
    · simp only [hin]
      close_bob_sm_bind
    · simp only [hin]
      close_bob_sm_bind
      rfl

private theorem cliComposedAdapterImplWith_ij_B_run {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    (P : SignalPqxdh.Primitives)
      (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
    (C : Crypto) (K : LibsignalSpqrV1.MlKem) (qep : ℕ) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (i : ℕ) (c : Bytes) (σ_ad : CliAdapterState S) (σ_e2e : BHE2EDrvState S ℓ) :
    (((cliComposedAdapterImplWith P ki C K qep decT encT (.inr ⟨i, .inl (.inr (.B, c))⟩)).run σ_ad).run σ_e2e) =
      match (match c with | t :: body => if t == wireWhisper then some body else none | [] => none) with
      | none =>
        match bhDecodePreKeyMsgE c with
        | none =>
          bhE2EStepLocalSm C K qep decT encT σ_e2e i (.inl (.inr (.B,
            if c.isEmpty then [] else wireWhisper :: c))) >>= fun (_, σ_e2e') => pure ((none, σ_ad), σ_e2e')
        | some m =>
          if decide (c.length ≤ stdinCapBytes) && shortCiphertext c && decide (m.inner.length + 2048 < 2 ^ 32) then
            let cq : Bytes := match σ_ad.1 i with
              | none => c
              | some inst =>
                if m.inner.isEmpty && (bhShallowUpdateInstMeta inst false false c).1 then
                  (if c.isEmpty then [] else wireWhisper :: c) else c
            bhE2EStepLocalSm C K qep decT encT σ_e2e i (.inl (.inr (.B, cq))) >>= fun (sr, σ_e2e') => pure ((sr.2.1,
              σ_ad), σ_e2e')
          else bhE2EStepLocalSm C K qep decT encT σ_e2e i (.inl (.inr (.B,
            if c.isEmpty then [] else wireWhisper :: c))) >>= fun (_, σ_e2e') => pure ((none, σ_ad), σ_e2e')
      | some body =>
        if decide (c.length ≤ stdinCapBytes) && shortCiphertext c then
          match bhDecodePreKeyMsgE body with
          | some _ =>
            bhE2EStepLocalSm C K qep decT encT σ_e2e i (.inl (.inr (.B,
              if body.isEmpty then [] else wireWhisper :: body))) >>= fun (sr, σ_e2e') => pure ((sr.2.1, σ_ad), σ_e2e')
          | none =>
            if body.isEmpty then bhE2EStepLocalSm C K qep decT encT σ_e2e i (.inl (.inr (.B,
              if c.isEmpty then [] else wireWhisper :: c))) >>= fun (sr, σ_e2e') => pure ((sr.2.1, σ_ad), σ_e2e')
            else bhE2EStepLocalSm C K qep decT encT σ_e2e i (.inl (.inr (.B, body))) >>= fun (sr,
              σ_e2e') => pure ((sr.2.1, σ_ad), σ_e2e')
        else bhE2EStepLocalSm C K qep decT encT σ_e2e i (.inl (.inr (.B,
          if c.isEmpty then [] else wireWhisper :: c))) >>= fun (_, σ_e2e') => pure ((none, σ_ad), σ_e2e') := by
  change (simulateQ (cliE2EDrvImplWith P ki C K qep decT encT)
    ((bhShallowAdapterImpl S ℓ (BitVec 512) (.inr (.inr ⟨i, .inl (.inr (.B, c))⟩))).run σ_ad)).run σ_e2e = _
  dsimp [bhShallowAdapterImpl, bhShallowAdapterGameStep, bhShallowQueryTarget, bhShallowWrapWhisper,
    bhShallowSplitWhisper, bhShallowParsePreKey, bhShallowUpdateInstMeta]
  rcases c with _ | ⟨t, body⟩
  · have hdec : bhDecodePreKeyMsgE ([] : Bytes) = none := by unfold bhDecodePreKeyMsgE; rfl
    simp only [hdec]
    close_bob_sm_bind
  · dsimp only
    cases ht : (t == wireWhisper)
    · simp only [ht, Bool.false_eq_true, ↓reduceIte, List.isEmpty_cons]
      rcases Option.eq_none_or_eq_some (bhDecodePreKeyMsgE (t :: body)) with hdec | ⟨m, hdec⟩
      · simp only [hdec]
        close_bob_sm_bind
      · simp only [hdec, Option.map_some]
        cases (decide ((t :: body).length ≤ stdinCapBytes) && shortCiphertext (t :: body) && decide (m.inner.length +
          2048 < 2 ^ 32))
        · close_bob_sm_bind
        · simp only [↓reduceIte]
          rcases hσ : σ_ad.1 i with _ | inst
          · simp only [hσ]
            close_bob_sm_bind
          · simp only [hσ]
            rcases hin : m.inner with _ | ⟨_, _⟩ <;> rcases Bool.eq_false_or_eq_true inst.bobAccepted with hb | hb
            all_goals (simp (config := { failIfUnchanged := false }) only [hin, hb, Bool.not_false, Bool.not_true, Bool.true_and, Bool.false_and, Bool.and_true, List.isEmpty_nil, List.isEmpty_cons, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]; try split_ifs)
            all_goals close_bob_sm_bind
    · simp only [ht, ↓reduceIte, List.isEmpty_cons]
      cases (decide ((t :: body).length ≤ stdinCapBytes) && shortCiphertext (t :: body))
      · close_bob_sm_bind
      · simp only [↓reduceIte]
        rcases Option.eq_none_or_eq_some (bhDecodePreKeyMsgE body) with hdb | ⟨_, hdb⟩
        · simp only [hdb]
          rcases body with _ | ⟨_, _⟩ <;> close_bob_sm_bind
        · simp only [hdb]
          close_bob_sm_bind

private theorem cliComposedAdapterImplWith_bob_of_stepLocalSm_none {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    (P : SignalPqxdh.Primitives)
      (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
    (C : Crypto) (K : LibsignalSpqrV1.MlKem) (qep : ℕ) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (i : ℕ) (isInj : Bool) (c : Bytes) (σ_ad : CliAdapterState S) (σ_e2e σ_e2e' : BHE2EDrvState S ℓ)
    (hStep : ∀ sq : (SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Domain,
      (if isInj then ∃ c', sq = .inl (.inr (.B, c')) else bhIsBobRecvSMQuery sq = true) →
      bhE2EStepLocalSm C K qep decT encT σ_e2e i sq = pure ((none, none, none), σ_e2e'))
    (hCond : σ_e2e = σ_e2e' ∨ (σ_ad.1 i).isSome = true) :
    let q : (cliGameSmSpec ℓ (BitVec 512)).Domain := if isInj then .inl (.inr (.B, c)) else .inl (.inl (.inr (.B, c)))
    (((cliComposedAdapterImplWith P ki C K qep decT encT (.inr ⟨i, q⟩)).run σ_ad).run σ_e2e) =
      pure ((bhSmDefaultWithSpqr q, σ_ad), σ_e2e') := by
  intro q
  cases isInj
  · change (((cliComposedAdapterImplWith P ki C K qep decT encT (.inr ⟨i, .inl (.inl (.inr (.B,
      c)))⟩)).run σ_ad).run σ_e2e) = pure ((none, σ_ad), σ_e2e')
    have hSdl : ∀ c', bhE2EStepLocalSm C K qep decT encT σ_e2e i (.inl (.inl (.inr (.B, c')))) = pure ((none,
      none, none), σ_e2e') := fun _ => hStep _ rfl
    have hSij : ∀ c', bhE2EStepLocalSm C K qep decT encT σ_e2e i (.inl (.inr (.B, c'))) = pure ((none, none,
      none), σ_e2e') := fun _ => hStep _ rfl
    rw [cliComposedAdapterImplWith_dl_B_run]
    rcases hinst : σ_ad.1 i with _ | inst
    · rcases hCond with rfl | his
      · rfl
      · rw [hinst] at his
        cases his
    · dsimp only
      rcases bhDecodePreKeyMsgE c with _ | m
      · rcases c with _ | ⟨t, body⟩
        · dsimp only
          rw [hSij, pure_bind]
        dsimp only
        split_ifs
        · rcases bhDecodePreKeyMsgE body with _ | _
          · rcases body with _ | ⟨_, _⟩ <;> (dsimp only; first | rw [hSij, pure_bind] | rw [hSdl, pure_bind])
          · dsimp only
            rw [hSij, pure_bind]
        · rw [hSij, pure_bind]
      · dsimp only
        rcases m.inner with _
          | ⟨_, _⟩ <;>
          (dsimp only; first | rw [hSij, pure_bind] | (rw [hSdl, pure_bind]; dsimp only [cliBobAdapterUpdate]))
  · change (((cliComposedAdapterImplWith P ki C K qep decT encT (.inr ⟨i, .inl (.inr (.B,
      c))⟩)).run σ_ad).run σ_e2e) = pure ((none, σ_ad), σ_e2e')
    have hSij : ∀ c', bhE2EStepLocalSm C K qep decT encT σ_e2e i (.inl (.inr (.B, c'))) = pure ((none, none,
      none), σ_e2e') := fun c' => hStep _ ⟨c', rfl⟩
    rw [cliComposedAdapterImplWith_ij_B_run]
    rcases c with _ | ⟨t, body⟩
    · rcases Option.eq_none_or_eq_some (bhDecodePreKeyMsgE []) with hdec | ⟨_, hdec⟩ <;>
        (simp only [hdec, List.isEmpty_nil, ↓reduceIte]; (try split_ifs) <;> rw [hSij, pure_bind])
    · dsimp only
      cases ht : (t == wireWhisper)
      · simp only [Bool.false_eq_true, ↓reduceIte, List.isEmpty_cons]
        rcases Option.eq_none_or_eq_some (bhDecodePreKeyMsgE (t :: body)) with hdec | ⟨_, hdec⟩ <;>
          (simp only [hdec]; (try split_ifs) <;> rw [hSij, pure_bind])
      · simp only [↓reduceIte, List.isEmpty_cons]
        cases (decide ((t :: body).length ≤ stdinCapBytes) && shortCiphertext (t :: body))
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [hSij, pure_bind]
        · simp only [↓reduceIte]
          rcases Option.eq_none_or_eq_some (bhDecodePreKeyMsgE body) with hdec | ⟨_, hdec⟩ <;>
            (simp only [hdec]; (try split_ifs) <;> rw [hSij, pure_bind])

/-! ## Early-exit coupling & invariant helpers -/

open CryptoGames.LibsignalSM.Proofs.Refinement

@[simp]
private theorem stateT_lift_run_cli {m : Type → Type} [Monad m] {σ α : Type} (x : m α) (s : σ) :
    (StateT.lift x : StateT σ m α).run s = (x >>= fun a => pure (a, s)) := rfl

private theorem cliAdapterInstRel_mono_q_rem {S : SignalPqxdh.Setup} {ℓ : ℕ}
    {X : UnreachedPqxdhPrimitives} {W : PEParams} {q₁ q₂ : ℕ} (_hq : q₁ ≤ q₂)
    {st_cli : SignalPqxdh.KeyIndState S} {ds_cli : ModelDriverState S ℓ}
    {bi : ModelDriverInstance S ℓ} {d : BHModelInst S ℓ} {im im_e2e : ModelDriverInstanceMeta S}
    {inst : BHAdapterInstMeta S} {ack : Bool}
    (h : CliAdapterInstRel X W q₂ st_cli ds_cli bi d im im_e2e inst ack) :
    CliAdapterInstRel X W q₁ st_cli ds_cli bi d im im_e2e inst ack :=
  ⟨h.im_eq, h.sid_eq, h.hdr_eq, h.idB_eq, h.respSlot_eq, h.respMeta_eq, h.regIdA_eq, h.regIdB_eq,
   h.aliceAcked_false, h.idA_pub_eq, h.idB_pub_eq, h.extrasB_eq, h.stB0_empty, h.resp_bundle_rel, h.handshake_rel, by
    have hgs := h.gs_rel
    cases h1 : bi.gs with
    | none =>
      rw [h1] at hgs
      exact hgs
    | some _ => cases h2 : d.gs with
      | none =>
        rw [h1, h2] at hgs
        exact hgs
      | some _ =>
        rw [h1, h2] at hgs
        rcases hgs with ⟨hb, hrest⟩
        refine ⟨hb, ?_⟩
        split_ifs at hrest ⊢
        · exact hrest
        rcases hrest with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
          h19, h20, h21, h22, h23, h24, h25, h26, h27, h28⟩
        exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28⟩⟩

private theorem cliAdapterInstRel_with_insts {S : SignalPqxdh.Setup} {ℓ : ℕ}
    {X : UnreachedPqxdhPrimitives} {W : PEParams} {q_rem : ℕ}
    {st_cli : SignalPqxdh.KeyIndState S} {ds_cli : ModelDriverState S ℓ}
    {bi : ModelDriverInstance S ℓ} {d : BHModelInst S ℓ} {im im_e2e : ModelDriverInstanceMeta S}
    {inst : BHAdapterInstMeta S} {ack : Bool}
    (h : CliAdapterInstRel X W q_rem st_cli ds_cli bi d im im_e2e inst ack)
    (bhInsts' : List (ModelDriverInstance S ℓ)) (instMeta' : List (ModelDriverInstanceMeta S)) :
    CliAdapterInstRel X W q_rem st_cli
      { ds_cli with bhInsts := bhInsts', instMeta := instMeta' } bi d im im_e2e inst ack :=
  ⟨h.im_eq, h.sid_eq, h.hdr_eq, h.idB_eq, h.respSlot_eq, h.respMeta_eq, h.regIdA_eq, h.regIdB_eq,
   h.aliceAcked_false, h.idA_pub_eq, h.idB_pub_eq, h.extrasB_eq, h.stB0_empty, h.resp_bundle_rel, h.handshake_rel,
     h.gs_rel⟩

private theorem cliAdapterKeyIndInv_with_insts {S : SignalPqxdh.Setup} {ℓ : ℕ}
    {P : SignalPqxdh.Primitives} {W : PEParams} {st : SignalPqxdh.KeyIndState S} {ds : ModelDriverState S ℓ}
    (hInv : CliAdapterKeyIndInv S P W st ds)
    (bhInsts' : List (ModelDriverInstance S ℓ)) (instMeta' : List (ModelDriverInstanceMeta S))
    (hMeta : ∀ im ∈ ds.instMeta, ∃ im₁ ∈ instMeta',
      im₁.respPrin = im.respPrin ∧ im₁.respSpkIdx = im.respSpkIdx ∧ im₁.instOpkId? = im.instOpkId?) :
    CliAdapterKeyIndInv S P W st { ds with bhInsts := bhInsts', instMeta := instMeta' } :=
  ⟨hInv.prins_wf, hInv.prins_uniq, hInv.spk_wf, hInv.spk_uniq, hInv.opk_wf, hInv.opk_uniq,
   fun idx oe hmem hcons => (hInv.opk_consumed_tracked idx oe hmem hcons).elim Or.inl fun ⟨im, him, u, j, opkId,
     h1, h2, h3, hidx⟩ =>
     let ⟨im₁, him₁, r1, r2, r3⟩ := hMeta im him
     Or.inr ⟨im₁, him₁, u, j, opkId, r1.trans h1, r2.trans h2, r3.trans h3, hidx⟩,
   hInv.ds_prins, hInv.prins_ds, hInv.ds_bundles, hInv.ds_opks, hInv.sessions_wf, hInv.sessions_uniq,
   hInv.roCache_nil, hInv.respSessions_wf, hInv.initTapes_wf, hInv.initTapes_uniq, hInv.sends_wf⟩

private theorem cliAdapterDrvRel_mono_qs_rem {S : SignalPqxdh.Setup} {ℓ : ℕ}
    {X : UnreachedPqxdhPrimitives} {W : PEParams} {b : Bool} {qStart : ℕ} {qs₁ qs₂ : ℕ → ℕ}
    (hqs : ∀ k, qs₁ k ≤ qs₂ k) {st_cli : SignalPqxdh.KeyIndState S} {ds_cli : ModelDriverState S ℓ}
    {σ_ad : CliAdapterState S} {σ_e2e : BHE2EDrvState S ℓ}
    (hRel : CliAdapterDrvRel S ℓ X W b qStart qs₂ st_cli ds_cli σ_ad σ_e2e) :
    CliAdapterDrvRel S ℓ X W b qStart qs₁ st_cli ds_cli σ_ad σ_e2e :=
  ⟨hRel.b_eq, hRel.st_rel, hRel.ki_inv, hRel.base_e2e_eq, hRel.base_ad_eq, hRel.corrPrins_eq,
   hRel.revealedSpks_eq, hRel.consumedOpks_eq, hRel.opk_consumed_agree, hRel.insts_len_le,
   hRel.insts_len_eq, hRel.meta_cli_len_eq, hRel.meta_e2e_len_eq, hRel.ad_none_of_ge,
   fun k h1 h2 h3 h4 =>
     let ⟨inst, hi, hr⟩ := hRel.insts_rel k h1 h2 h3 h4; ⟨inst, hi, cliAdapterInstRel_mono_q_rem (hqs k) hr⟩⟩

private theorem bhDrvInstClean_eq_bhE2EDrvInstClean_of_cliRel {S : SignalPqxdh.Setup} {ℓ : ℕ}
    {X : UnreachedPqxdhPrimitives} {W : PEParams} {b : Bool} {qStart : ℕ} {qs_rem : ℕ → ℕ}
    {st_cli : SignalPqxdh.KeyIndState S} {ds_cli : ModelDriverState S ℓ}
    {σ_ad : CliAdapterState S} {σ_e2e : BHE2EDrvState S ℓ}
    (hRel : CliAdapterDrvRel S ℓ X W b qStart qs_rem st_cli ds_cli σ_ad σ_e2e) (i : ℕ) :
    bhDrvInstClean ds_cli i = bhE2EDrvInstClean σ_e2e i := by
  unfold bhDrvInstClean bhE2EDrvInstClean
  by_cases hi_cli : i < ds_cli.bhInsts.length
  · have hi_e2e : i < σ_e2e.insts.length := hRel.insts_len_eq ▸ hi_cli
    have hi_mb : i < ds_cli.instMeta.length := hRel.meta_cli_len_eq.symm ▸ hi_cli
    have hi_me : i < σ_e2e.instMeta.length := hRel.meta_e2e_len_eq.symm ▸ hi_e2e
    obtain ⟨_, _, hI⟩ := hRel.insts_rel i hi_cli hi_e2e hi_mb hi_me
    rw [List.getElem?_eq_getElem hi_cli, List.getElem?_eq_getElem hi_e2e, List.getElem?_eq_getElem hi_mb,
      List.getElem?_eq_getElem hi_me]
    dsimp only
    rw [← hI.im_eq, hI.respMeta_eq.1, hI.respMeta_eq.2, hI.sid_eq.1, hRel.revealedSpks_eq]
  · have hi_e2e : ¬ i < σ_e2e.insts.length := hRel.insts_len_eq ▸ hi_cli
    rw [List.getElem?_eq_none (Nat.le_of_not_lt hi_cli), List.getElem?_eq_none (Nat.le_of_not_lt hi_e2e)]

private theorem bhDrvInstClean_imp_ikACorrAtAccept_false {S : SignalPqxdh.Setup} {ℓ : ℕ}
    {ds_cli : ModelDriverState S ℓ} {i : ℕ} (hclean : bhDrvInstClean ds_cli i = true)
    (hi_cli : i < ds_cli.bhInsts.length) (hi : i < ds_cli.instMeta.length) :
    ds_cli.instMeta[i].ikACorrAtAccept = false := by
  unfold bhDrvInstClean at hclean
  rw [List.getElem?_eq_getElem hi_cli, List.getElem?_eq_getElem hi] at hclean
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hclean
  exact hclean.1.2

private theorem bhInstIkACorrupted_eq_bhE2EInstIkACorr_of_cliRel {S : SignalPqxdh.Setup} {ℓ : ℕ}
    {X : UnreachedPqxdhPrimitives} {W : PEParams} {q_rem : ℕ} {b : Bool} {qStart : ℕ} {qs_rem : ℕ → ℕ}
    {st_cli : SignalPqxdh.KeyIndState S} {ds_cli : ModelDriverState S ℓ} {σ_ad : CliAdapterState S}
      {σ_e2e : BHE2EDrvState S ℓ}
    {bi : ModelDriverInstance S ℓ} {d : BHModelInst S ℓ} {im im_e2e : ModelDriverInstanceMeta S}
      {inst : BHAdapterInstMeta S} {ack : Bool}
    (hRel : CliAdapterDrvRel S ℓ X W b qStart qs_rem st_cli ds_cli σ_ad σ_e2e)
    (hInstRel : CliAdapterInstRel X W q_rem st_cli ds_cli bi d im im_e2e inst ack) :
    bhInstIkACorrupted ds_cli bi = bhE2EInstIkACorr σ_e2e d := by
  unfold bhInstIkACorrupted bhE2EInstIkACorr
  rw [hInstRel.sid_eq.1, hInstRel.hdr_eq.1, hRel.base_e2e_eq, hRel.corrPrins_eq]
  rfl

private theorem cliAdapterDrvRel_update_inst {S : SignalPqxdh.Setup} {ℓ : ℕ}
    {X : UnreachedPqxdhPrimitives} {W : PEParams} {b : Bool} {qStart : ℕ} {qs_rem : ℕ → ℕ}
    {st_cli : SignalPqxdh.KeyIndState S} {ds_cli : ModelDriverState S ℓ} {σ_ad : CliAdapterState S}
      {σ_e2e : BHE2EDrvState S ℓ}
    (hRel : CliAdapterDrvRel S ℓ X W b qStart qs_rem st_cli ds_cli σ_ad σ_e2e)
    {i : ℕ} (hi_cli : i < ds_cli.bhInsts.length)
    (bi' : ModelDriverInstance S ℓ) (d' : BHModelInst S ℓ) (im' im_e2e' : ModelDriverInstanceMeta S)
    {σ_ad' : CliAdapterState S} (inst' : BHAdapterInstMeta S) (ack' : Bool)
    (had_base : σ_ad'.2.2 = σ_ad.2.2) (had1_eq : σ_ad'.1 i = some inst') (had2_eq : σ_ad'.2.1 i = ack')
    (had1_ne : ∀ k, k ≠ i → σ_ad'.1 k = σ_ad.1 k) (had2_ne : ∀ k, k ≠ i → σ_ad'.2.1 k = σ_ad.2.1 k)
    (hInstRel' : CliAdapterInstRel X W (qs_rem i - 1) st_cli
      { ds_cli with
        bhInsts := ds_cli.bhInsts.set i bi',
        instMeta := ds_cli.instMeta.set i im' } bi' d' im' im_e2e' inst' ack')
    (hImSame : im'.respPrin = (ds_cli.instMeta[i]'(hRel.meta_cli_len_eq.symm ▸ hi_cli)).respPrin ∧
      im'.respSpkIdx = (ds_cli.instMeta[i]'(hRel.meta_cli_len_eq.symm ▸ hi_cli)).respSpkIdx ∧
      im'.instOpkId? =
        (ds_cli.instMeta[i]'(hRel.meta_cli_len_eq.symm ▸ hi_cli)).instOpkId? := by exact ⟨rfl, rfl, rfl⟩) :
    CliAdapterDrvRel S ℓ X W b qStart (fun k => if k = i then qs_rem k - 1 else qs_rem k) st_cli
      { ds_cli with bhInsts := ds_cli.bhInsts.set i bi', instMeta := ds_cli.instMeta.set i im' } σ_ad'
      { σ_e2e with insts := σ_e2e.insts.set i d', instMeta := σ_e2e.instMeta.set i im_e2e' } := by
  have hMeta : ∀ im₀ ∈ ds_cli.instMeta, ∃ im₁ ∈ ds_cli.instMeta.set i im',
      im₁.respPrin = im₀.respPrin ∧ im₁.respSpkIdx = im₀.respSpkIdx ∧ im₁.instOpkId? = im₀.instOpkId? :=
        fun im₀ him => by
    rcases List.mem_iff_getElem.mp him with ⟨k, hk, rfl⟩
    by_cases hki : k = i
    · subst hki
      exact ⟨im', List.mem_iff_getElem.mpr ⟨k, by simpa using hk, by simp⟩, hImSame⟩
    · exact ⟨ds_cli.instMeta[k],
        List.mem_iff_getElem.mpr ⟨k, by simpa using hk, by simp [List.getElem_set_ne (Ne.symm hki)]⟩, rfl, rfl, rfl⟩
  refine ⟨hRel.b_eq, hRel.st_rel, cliAdapterKeyIndInv_with_insts hRel.ki_inv _ _ hMeta, hRel.base_e2e_eq,
    had_base.trans hRel.base_ad_eq, hRel.corrPrins_eq, hRel.revealedSpks_eq, hRel.consumedOpks_eq,
    hRel.opk_consumed_agree.imp fun _ _ h hne => let ⟨im, him, u, j, opkId, h1, h2, h3, hidx⟩ := h hne
      let ⟨im₁, him₁, r1, r2, r3⟩ := hMeta im him
      ⟨im₁, him₁, u, j, opkId, r1.trans h1, r2.trans h2, r3.trans h3, hidx⟩,
    by simp [hRel.insts_len_le], by simp [hRel.insts_len_eq], by simp [hRel.meta_cli_len_eq], by simp [hRel.meta_e2e_len_eq],
    fun k hk => by
      simp only [List.length_set] at hk
      have hne : k ≠ i := by
        have : i < σ_e2e.insts.length := hRel.insts_len_eq ▸ hi_cli
        omega
      rw [had1_ne k hne, had2_ne k hne]
      exact hRel.ad_none_of_ge k hk,
    fun k h_cli h_e2e h_mb h_me => by
      simp only [List.length_set] at h_cli h_e2e h_mb h_me
      by_cases hk : k = i
      · subst hk
        exact ⟨inst', had1_eq, by simp only [↓reduceIte, had2_eq, List.getElem_set_self]; exact hInstRel'⟩
      · obtain ⟨inst_k, hinst_k, hRel_k⟩ := hRel.insts_rel k h_cli h_e2e h_mb h_me
        exact ⟨inst_k, (had1_ne k hk).trans hinst_k, by simp only [hk, ↓reduceIte, had2_ne k hk, List.getElem_set_ne (Ne.symm hk)]; exact cliAdapterInstRel_with_insts hRel_k _ _⟩⟩

private theorem list_set_getElem_self_cli {α : Type*} (l : List α) (i : ℕ) (hi : i < l.length) : l.set i l[i] = l :=
  List.ext_getElem (by simp) fun k _ _ => by
    rw [List.getElem_set]
    split_ifs with h <;> [subst h; skip] <;> rfl

private theorem bhDrvState_set_same_gs_cli {S : SignalPqxdh.Setup} {ℓ : ℕ} (ds_cli : ModelDriverState S ℓ) (i : ℕ)
    (hi_cli : i < ds_cli.bhInsts.length) (hi_mb : i < ds_cli.instMeta.length)
    (gs_cli : SM.GameState BinState (Plain ℓ) Bytes) (hgs_cli : ds_cli.bhInsts[i].gs = some gs_cli) :
    { ds_cli with
      bhInsts := ds_cli.bhInsts.set i { ds_cli.bhInsts[i] with gs := some gs_cli },
      instMeta := ds_cli.instMeta.set i ds_cli.instMeta[i] } = ds_cli := by
  have hbi : { ds_cli.bhInsts[i] with gs := some gs_cli } = ds_cli.bhInsts[i] := by
    generalize ds_cli.bhInsts[i] = bi at hgs_cli ⊢
    cases bi
    dsimp only at hgs_cli
    subst hgs_cli
    rfl
  rw [hbi, list_set_getElem_self_cli ds_cli.bhInsts i hi_cli, list_set_getElem_self_cli ds_cli.instMeta i hi_mb]

private theorem bhE2EDrvState_set_same_gs_cli {S : SignalPqxdh.Setup} {ℓ : ℕ} (σ_e2e : BHE2EDrvState S ℓ) (i : ℕ)
    (hi_e2e : i < σ_e2e.insts.length) (hi_me : i < σ_e2e.instMeta.length)
    (gs_m : SM.GameState (GhostState Bytes) (Plain ℓ) Bytes) (hgs_m : σ_e2e.insts[i].gs = some gs_m) :
    { σ_e2e with
      insts := σ_e2e.insts.set i { σ_e2e.insts[i] with gs := some gs_m },
      instMeta := σ_e2e.instMeta.set i σ_e2e.instMeta[i] } = σ_e2e := by
  have hd : { σ_e2e.insts[i] with gs := some gs_m } = σ_e2e.insts[i] := by
    generalize σ_e2e.insts[i] = d at hgs_m ⊢
    cases d
    dsimp only at hgs_m
    subst hgs_m
    rfl
  rw [hd, list_set_getElem_self_cli σ_e2e.insts i hi_e2e, list_set_getElem_self_cli σ_e2e.instMeta i hi_me]

private theorem cliAdapterInstRel_set_win {S : SignalPqxdh.Setup} {ℓ : ℕ}
    {X : UnreachedPqxdhPrimitives} {W : PEParams} {q_rem : ℕ}
    {st_cli : SignalPqxdh.KeyIndState S} {ds_cli : ModelDriverState S ℓ}
    {bi : ModelDriverInstance S ℓ} {d : BHModelInst S ℓ} {im im_e2e : ModelDriverInstanceMeta S}
    {inst : BHAdapterInstMeta S} {ack : Bool}
    (hInstRel : CliAdapterInstRel X W q_rem st_cli ds_cli bi d im im_e2e inst ack)
    {gs_cli : SM.GameState BinState (Plain ℓ) Bytes} {gs_m : SM.GameState (GhostState Bytes) (Plain ℓ) Bytes}
    (hgs_cli : bi.gs = some gs_cli) (hgs_m : d.gs = some gs_m) :
    CliAdapterInstRel X W q_rem st_cli ds_cli { bi with gs := some { gs_cli with win := true } }
      { d with gs := some { gs_m with win := true } } im im_e2e inst ack :=
  ⟨hInstRel.im_eq, hInstRel.sid_eq, hInstRel.hdr_eq, hInstRel.idB_eq, hInstRel.respSlot_eq, hInstRel.respMeta_eq,
   hInstRel.regIdA_eq, hInstRel.regIdB_eq, hInstRel.aliceAcked_false, hInstRel.idA_pub_eq, hInstRel.idB_pub_eq,
   hInstRel.extrasB_eq, hInstRel.stB0_empty, hInstRel.resp_bundle_rel,
   by obtain ⟨bE, dk, aC, uI, bnd, tI, ss, h1, h2, h3, h4⟩ := hInstRel.handshake_rel
      exact ⟨bE, dk, aC, uI, bnd, tI, ss, h1, h2, h3,
        fun _ _ h5 h6 h7 h8 => by cases h5; cases h6; exact h4 gs_cli gs_m hgs_cli hgs_m h7 h8⟩,
   by have hgs := hInstRel.gs_rel; rw [hgs_cli, hgs_m] at hgs; rcases hgs with ⟨hb, hrest⟩
      refine ⟨hb, ?_⟩
      split_ifs at hrest ⊢
      · rfl
      · exact ⟨hrest.1, rfl, hrest.2.2⟩⟩

private theorem cliAdapterTrans_filter_pos {S : SignalPqxdh.Setup} {ℓ : ℕ} {bobAccepted : Bool}
    {sid : SignalPqxdh.SessionId S} {hdr : SignalPqxdh.HandshakeHdr}
    {trans_cli trans_m : List (SM.Record (Plain ℓ) Bytes)}
    (h : List.Forall₂ (CliAdapterTransEntryRel bobAccepted sid hdr) trans_cli trans_m) (pos : SM.Pos) :
    List.Forall₂ (CliAdapterTransEntryRel bobAccepted sid hdr)
      (trans_cli.filter (fun rec => rec.pos != pos)) (trans_m.filter (fun rec => rec.pos != pos)) := by
  induction h with
  | nil => exact .nil
  | @cons r_cli r_m _ _ hrel _ ih =>
    simp only [List.filter_cons, hrel.1]
    cases r_m.pos != pos <;> [exact ih; exact .cons hrel ih]

/-- Unified Bob-accept `CliAdapterInstRel` preservation for both deliver (with aligned `trans`) and inject. -/
private theorem cliAdapterInstRel_of_bob_accept_step {S : SignalPqxdh.Setup} {ℓ : ℕ}
    {X : UnreachedPqxdhPrimitives} {W : PEParams} {q_rem q' : ℕ} (_hq' : q' ≤ q_rem)
    {st_cli : SignalPqxdh.KeyIndState S} {ds_cli : ModelDriverState S ℓ}
    {bi : ModelDriverInstance S ℓ} {d : BHModelInst S ℓ} {im im_e2e im' : ModelDriverInstanceMeta S}
    {inst : BHAdapterInstMeta S} {ack : Bool}
    (hInstRel : CliAdapterInstRel X W q_rem st_cli ds_cli bi d im im_e2e inst ack)
    {gs_cli : SM.GameState BinState (Plain ℓ) Bytes} {gs_m : SM.GameState (GhostState Bytes) (Plain ℓ) Bytes}
    (hgs_cli : bi.gs = some gs_cli) (hgs_m : d.gs = some gs_m) (hCorr : im.ikACorrAtAccept = false)
    (g' : GhostState Bytes) (pos : SM.Pos) (transIn : List (SM.Record (Plain ℓ) Bytes))
    (him'_acc : im'.bobAccepted = true) (him'_corr : im'.ikACorrAtAccept = false)
    (him'_resp : im'.respPrin = im.respPrin ∧ im'.respSpkIdx = im.respSpkIdx)
    (hg'_party : g'.party = .B) (hg'_ppk : g'.session.pendingPreKey = false) (hg'_epB : 0 < g'.epoch)
    (hg'_actB : CliPartyActiveInv W (cliPqxdhDirBobAfterAccept bi (cliPqSigsOf st_cli bi)) (bhInstExtrasB inst) g' q') :
    CliAdapterInstRel X W q' st_cli ds_cli
      { bi with
        gs := some { ({ gs_cli with trans := transIn }.accept .B
          (binStateOfUnderExtras (fun _ => bhInstExtrasB inst) g') pos) with
          trans := gs_cli.trans.filter (fun rec => rec.pos != pos) } }
      { d with gs := some (gs_m.accept .B g' pos) } im' im' { inst with bobAccepted := true } ack := by
  have hgs := hInstRel.gs_rel
  rw [hgs_cli, hgs_m] at hgs
  rcases hgs with ⟨hb_eq, hrest⟩
  simp only [hCorr, Bool.false_eq_true, ↓reduceIte] at hrest
  rcases hrest with ⟨_, h_win, h_ep, h_idx, h_max, h_ch, h_comp, h_tL, h_lk, h_cr, h_tr, h_ppkA, _, h_idA,
    _, _, _, _, _, _, _, h_stA, _, _, h_pA, _, h_actA, _⟩
  have hneAB : Party.A ≠ Party.B := by decide
  refine ⟨rfl, hInstRel.sid_eq, hInstRel.hdr_eq, hInstRel.idB_eq, hInstRel.respSlot_eq,
    ⟨him'_resp.1.trans hInstRel.respMeta_eq.1, him'_resp.2.trans hInstRel.respMeta_eq.2⟩,
    hInstRel.regIdA_eq, hInstRel.regIdB_eq, hInstRel.aliceAcked_false, hInstRel.idA_pub_eq,
    hInstRel.idB_pub_eq, hInstRel.extrasB_eq, hInstRel.stB0_empty, hInstRel.resp_bundle_rel,
    by obtain ⟨bE, dk, aC, uI, bnd, tI, ss, h1, h2, h3, _⟩ := hInstRel.handshake_rel
       exact ⟨bE, dk, aC, uI, bnd, tI, ss, h1, h2, h3, fun _ _ _ _ _ hacc₁ => by rw [him'_acc] at hacc₁; cases hacc₁⟩, ?_⟩
  dsimp only
  refine ⟨hb_eq, ?_⟩
  simp only [him'_corr, him'_acc, Bool.false_eq_true, ↓reduceIte, Bool.not_true, SM.GameState.accept,
    SM.GameState.delete]
  refine ⟨trivial, h_win, by rw [h_ep], h_idx, by rw [h_max], by rw [h_ch], by rw [h_comp], h_tL, h_lk, h_cr,
    (cliAdapterTrans_filter_pos h_tr pos).imp fun _ _ h => cliAdapterTransEntryRel_of_bobAccepted_true h,
    by simp [Function.update, hneAB, h_ppkA], by simp [Function.update, hg'_ppk], by simp [Function.update, hneAB, h_idA],
    (fun h => by cases h), (fun h => by cases h), (fun h => by cases h), (fun h => by cases h), (fun h => by cases h), (fun h => by cases h),
    fun _ => by
      simp [Function.update, hg'_epB], by simp [Function.update, hneAB, bhBinStateOfParty, bhInstExtrasA, bhInstExtrasB, h_stA],
    (fun h => by cases h), fun _ => by
      simp [Function.update, bhBinStateOfParty, bhInstExtrasB, hg'_party],
    by simp [Function.update, hneAB, h_pA], by simp [Function.update, hg'_party],
    by simp only [Function.update, hneAB, ↓reduceDIte]; exact h_actA,
    fun _ => by simp only [Function.update, ↓reduceDIte]; exact hg'_actB⟩

private theorem bhAdapterUpdateInstMeta_bob_eq_cli {S : SignalPqxdh.Setup} {Pt : Type}
    (_decT : PublicKey → Option Pt) (_encT : Pt → PublicKey) (inst : BHAdapterInstMeta S) (c : Bytes)
    (hreg : ∀ m, bhDecodePreKeyMsgE c = some m → inst.bobAccepted = false → m.regId = inst.bobRemoteRegId) :
    (bhShallowUpdateInstMeta inst false true c).2 = { inst with bobAccepted := true } := by
  cases inst
  dsimp [bhShallowUpdateInstMeta] at hreg ⊢
  rename_i _ _ _ _ _ bobAccepted _
  cases bobAccepted <;> cases hm : bhDecodePreKeyMsgE c <;> simp [hm] at hreg ⊢
  rw [hreg]

private theorem bhAdapterInstMeta_with_bobAccepted_self_cli {S : SignalPqxdh.Setup} (inst : BHAdapterInstMeta S)
    (h : inst.bobAccepted = true) :
    { inst with bobAccepted := true } = inst := by
      cases inst
      dsimp only at h
      subst h
      rfl

private theorem cliAdapterStepCoupled_bind_pure {S : SignalPqxdh.Setup} {ℓ : ℕ} {α β : Type}
    {X : UnreachedPqxdhPrimitives} {W : PEParams} {b : Bool} {qStart' : ℕ} {qs_rem' : ℕ → ℕ}
    (m : ProbComp β) (f_cli : β → (α × ModelDriverState S ℓ) × SignalPqxdh.KeyIndState S)
    (f_ad : β → (α × CliAdapterState S) × BHE2EDrvState S ℓ)
    (h : ∀ x ∈ support m, (f_cli x).1.1 = (f_ad x).1.1 ∧
      CliAdapterDrvRel S ℓ X W b qStart' qs_rem' (f_cli x).2 (f_cli x).1.2 (f_ad x).1.2 (f_ad x).2) :
    cliAdapterStepCoupled X W b qStart' qs_rem' (m >>= fun x => pure (f_cli x)) (m >>= fun x => pure (f_ad x)) :=
  ⟨(fun x => (f_cli x, f_ad x)) <$> m, fun _ => by simp [map_eq_bind_pure_comp, bind_assoc],
   fun _ => by simp [map_eq_bind_pure_comp, bind_assoc],
   fun _ _ huv => by simp only [support_map, Set.mem_image, Prod.mk.injEq] at huv; rcases huv with ⟨x, hx, rfl, rfl⟩; exact h x hx⟩

private theorem cliAdapterStepCoupled_deliver {S : SignalPqxdh.Setup} {ℓ : ℕ} {GB GM : Type}
    {X : UnreachedPqxdhPrimitives} {W : PEParams} {b : Bool} {qStart' : ℕ} {qs_rem' : ℕ → ℕ}
    (m_cli : ProbComp (Option (SM.RecvResult (Plain ℓ)) × GB)) (m_m : ProbComp (Option (SM.RecvResult (Plain ℓ)) × GM))
    (c_cli c_m : Bool) (s_cli : GB) (s_m : GM)
    (D_cli : BitVec 256 → Option (SM.RecvResult (Plain ℓ)) × GB) (D_m : BitVec 256 → Option (SM.RecvResult (Plain ℓ)) ×
      GM)
    (hm_cli : m_cli = if c_cli then pure (none,
      s_cli) else ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun rc => pure (D_cli rc))
    (hm_m : m_m = if c_m then pure (none, s_m) else ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun rc => pure (D_m rc))
    (hc : c_cli = c_m)
    (F_cli : Option (SM.RecvResult (Plain ℓ)) × GB → (Option (SM.RecvResult (Plain ℓ)) × ModelDriverState S ℓ) ×
      SignalPqxdh.KeyIndState S)
    (F_m : Option (SM.RecvResult (Plain ℓ)) × GM → (Option (SM.RecvResult (Plain ℓ)) × CliAdapterState S) ×
      BHE2EDrvState S ℓ)
    (h0 : c_m = true → (F_cli (none, s_cli)).1.1 = (F_m (none, s_m)).1.1 ∧
      CliAdapterDrvRel S ℓ X W b qStart' qs_rem' (F_cli (none, s_cli)).2 (F_cli (none, s_cli)).1.2 (F_m (none,
        s_m)).1.2 (F_m (none, s_m)).2)
    (h1 : c_m = false → ∀ rc, (F_cli (D_cli rc)).1.1 = (F_m (D_m rc)).1.1 ∧
      CliAdapterDrvRel S ℓ X W b qStart' qs_rem' (F_cli (D_cli rc)).2 (F_cli (D_cli rc)).1.2 (F_m (D_m rc)).1.2
        (F_m (D_m rc)).2) :
    cliAdapterStepCoupled X W b qStart' qs_rem' (m_cli >>= fun x => pure (F_cli x)) (m_m >>= fun x =>
      pure (F_m x)) := by
  subst hm_cli hm_m hc
  cases hcm : c_cli
  · simp only [Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind]
    exact cliAdapterStepCoupled_bind_pure _ (fun rc => F_cli (D_cli rc)) (fun rc => F_m (D_m rc)) (fun rc _ =>
      h1 hcm rc)
  · simp only [↓reduceIte, pure_bind]
    have h := h0 hcm
    rcases hF : F_cli (none, s_cli) with ⟨⟨r1, ds1⟩, st1⟩
    rcases hG : F_m (none, s_m) with ⟨⟨r2, sa2⟩, se2⟩
    rw [hF, hG] at h
    obtain ⟨h_eq, h_rel⟩ := h
    dsimp only at h_eq h_rel
    subst h_eq
    exact cliAdapterStepCoupled_ret _ _ _ _ _ h_rel

private theorem cliAdapterStepCoupled_discard {S : SignalPqxdh.Setup} {ℓ : ℕ} {α β : Type}
    {X : UnreachedPqxdhPrimitives} {W : PEParams} {b : Bool} {qStart' : ℕ} {qs_rem' : ℕ → ℕ}
    (r : α) (st_cli' : SignalPqxdh.KeyIndState S) (ds_cli' : ModelDriverState S ℓ) (σ_ad' : CliAdapterState S)
      (σ_e2e' : BHE2EDrvState S ℓ)
    (m : ProbComp β) (g : β → BHE2EDrvState S ℓ) (hm : ∀ x ∈ support m, g x = σ_e2e')
    (hRel' : CliAdapterDrvRel S ℓ X W b qStart' qs_rem' st_cli' ds_cli' σ_ad' σ_e2e') :
    cliAdapterStepCoupled X W b qStart' qs_rem' (pure ((r, ds_cli'), st_cli')) (m >>= fun x => pure ((r, σ_ad'),
      g x)) := by
  rw [OracleComp.bind_congr_of_forall_mem_support m (fun x hx => by rw [hm x hx])]
  exact cliAdapterStepCoupled_of_deq (cliAdapterStepCoupled_ret r st_cli' ds_cli' σ_ad' σ_e2e' hRel')
    (CryptoGames.Lazy.DEq.refl _) (CryptoGames.Lazy.DEq.bind_const _ _)

private theorem cliOracleImplR_deliver_run {Key St Msg Coins RCoins C : Type}
    [DecidableEq Msg] [DecidableEq C] [SampleableType Coins] [SampleableType RCoins]
    (sm : SMSchemeR Key St Msg Coins RCoins C) (Δ qep : ℕ) (cfg : SM.ConfigR St Msg C)
    (P : Party) (c : C) (s : SM.GameState St Msg C) :
    (SM.oracleImplR sm Δ qep cfg (.inl (.inl (.inr (P, c))))).run s =
      if s.win || (s.inTransit P.other c).isNone then pure (none, s)
      else ($ᵗ RCoins : ProbComp RCoins) >>= fun rc => pure (deliverRPure sm cfg P c rc s) :=
  stepR_deliver_eq sm Δ qep cfg P c s

private theorem cliOracleImplR_inject_run_pure {Key St Msg Coins RCoins C : Type}
    [DecidableEq Msg] [DecidableEq C] [SampleableType Coins] [SampleableType RCoins]
    (sm : SMSchemeR Key St Msg Coins RCoins C) (Δ qep : ℕ) (cfg : SM.ConfigR St Msg C)
    (P : Party) (c : C) (s : SM.GameState St Msg C) :
    (SM.oracleImplR sm Δ qep cfg (.inl (.inr (P, c)))).run s =
      if s.win || (s.inTransit P.other c).isSome || !(s.safeInj Δ) || !(cfg.injOK c) then
        pure (none, s)
      else ($ᵗ RCoins : ProbComp RCoins) >>= fun rc =>
        pure (injectRPure sm Δ qep cfg P c rc s) :=
  stepR_inject_eq sm Δ qep cfg P c s

open CryptoVerification.E2E.BhAdapterIjHelpersV1 in
private theorem cliOracleImplR_inject_run {Key St Msg Coins RCoins C : Type}
    [DecidableEq Msg] [DecidableEq C] [SampleableType Coins] [SampleableType RCoins]
    (sm : SMSchemeR Key St Msg Coins RCoins C) (Δ qep : ℕ) (cfg : SM.ConfigR St Msg C)
    (P : Party) (c : C) (s : SM.GameState St Msg C) :
    (SM.oracleImplR sm Δ qep cfg (.inl (.inr (P, c)))).run s =
      if s.win || (s.inTransit P.other c).isSome || !(s.safeInj Δ) || !(cfg.injOK c) then
        pure (none, s)
      else ($ᵗ RCoins : ProbComp RCoins) >>= fun rc => pure (injectPost sm Δ qep cfg s P c rc) :=
  injectR_run sm Δ qep cfg s P c

private theorem cliDeliverRPure_reject {Key St Msg Coins RCoins C : Type} [DecidableEq Msg] [DecidableEq C]
    (sm : SMSchemeR Key St Msg Coins RCoins C) (cfg : SM.ConfigR St Msg C) (P : Party) (c : C) (rc : RCoins)
      (s : SM.GameState St Msg C) (r : SM.Record Msg C)
    (hwin : s.win = false) (htr : s.inTransit P.other c = some r) (hmust : cfg.must s P r =
      false) (hrcv : sm.receive (s.st P) c rc = none) :
    deliverRPure sm cfg P c rc s = (some .rejected, s) := by
      unfold deliverRPure
      simp [hwin, htr, hmust, hrcv]

private theorem cliDeliverRPure_accept {Key St Msg Coins RCoins C : Type} [DecidableEq Msg] [DecidableEq C]
    (sm : SMSchemeR Key St Msg Coins RCoins C) (cfg : SM.ConfigR St Msg C) (P : Party) (c : C) (rc : RCoins)
      (s : SM.GameState St Msg C) (r : SM.Record Msg C)
    (st' : St) (t' i' : ℕ) (m' : Msg)
    (hwin : s.win = false) (htr : s.inTransit P.other c = some r) (hmust : cfg.must s P r =
      false) (hrcv : sm.receive (s.st P) c rc = some (st', t', i', m')) :
    deliverRPure sm cfg P c rc s = (some (.accepted t' i' (if s.chall.contains r.pos then none else some m')),
      s.accept P st' r.pos) := by
  unfold deliverRPure
  simp [hwin, htr, hmust, hrcv]

private theorem bhE2EStepLocalSm_inject_B_noop_cli {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    (C : Crypto) (K : LibsignalSpqrV1.MlKem) (qep : ℕ) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (σ : BHE2EDrvState S ℓ) (i : ℕ) (hi_e2e : i < σ.insts.length) (hi_me : i < σ.instMeta.length)
    (gs_m : SM.GameState (GhostState Bytes) (Plain ℓ) Bytes) (hgs_m : σ.insts[i].gs = some gs_m)
    (hNC : (!σ.instMeta[i].bobAccepted && bhE2EInstIkACorr σ σ.insts[i]) = false)
    (c : Bytes) (hc : c = [] ∨ ∃ body, c = wireWhisper :: body) :
    ∀ x ∈ support (bhE2EStepLocalSm C K qep decT encT σ i (.inl (.inr (.B, c)))), x.2 = σ := by
  have he2e_same := bhE2EDrvState_set_same_gs_cli σ i hi_e2e hi_me gs_m hgs_m
  have hdec : bhDecodePreKeyMsgE c = none := hc.elim (fun h => h ▸ by unfold bhDecodePreKeyMsgE; rfl) (fun ⟨_,
    h⟩ => h ▸ bhDecodePreKeyMsgE_wireWhisper_cons _)
  intro x hx
  unfold bhE2EStepLocalSm at hx
  by_cases hClean : bhE2EDrvInstClean σ i = true
  · simp only [hClean, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.getElem?_eq_getElem hi_e2e,
      List.getElem?_eq_getElem hi_me, bhIsBobRecvSMQuery, Bool.and_true, hNC, hgs_m] at hx
    cases hacc : σ.instMeta[i].bobAccepted
    · simp only [hacc, Bool.not_false, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hx
      rw [hx]
    · simp only [hacc, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hdec] at hx
      have hrcv : ∀ rc,
        (sessionSchemeFixedSpk (paramsIdsWithSpqr C
        (spqrV1SessionUniformCoins C.F K) σ.insts[i].idA σ.insts[i].idB) ℓ σ.insts[i].spkCoins).receive
        (gs_m.st .B) c rc = none :=
        fun _ => hc.elim (fun h => h ▸ by simp [sessionSchemeFixedSpk, BhAdapterIjHelpersV1.params_receive_nil])
          (fun ⟨_, h⟩ => h ▸ by simp [sessionSchemeFixedSpk, BhAdapterIjHelpersV1.params_receive_wireWhisper_cons])
      rw [cliOracleImplR_inject_run_pure] at hx
      split_ifs at hx with hcond
      · simp only [pure_bind, support_pure, Set.mem_singleton_iff] at hx
        rw [hx]
        simpa using he2e_same
      · simp only [bind_assoc, pure_bind, support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff,
          exists_prop] at hx
        obtain ⟨rc, -, rfl⟩ := hx
        have hinj : injectRPure
          (sessionSchemeFixedSpk (paramsIdsWithSpqr C
          (spqrV1SessionUniformCoins C.F K) σ.insts[i].idA σ.insts[i].idB) ℓ σ.insts[i].spkCoins) (2 +
          1) qep (configRefuseEarlyBobCorr decT encT) .B c rc gs_m = (some .rejected, gs_m) := by
          unfold injectRPure
          simp only [hcond, hrcv rc, Bool.false_eq_true, ↓reduceIte]
        rw [hinj]
        simpa using he2e_same
  · simp only [Bool.not_eq_true] at hClean
    simp only [hClean, Bool.not_false, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hx
    rw [hx]

section
variable {S : SignalPqxdh.Setup} {ℓ : ℕ} {bobAccepted : Bool} {sid : SignalPqxdh.SessionId S}
  {hdr : SignalPqxdh.HandshakeHdr}

private theorem cliAdapterTrans_any_pos {trans_cli trans_m : List (SM.Record (Plain ℓ) Bytes)}
    (h : List.Forall₂ (CliAdapterTransEntryRel bobAccepted sid hdr) trans_cli trans_m) (f : SM.Pos → Bool) :
    trans_cli.any (fun r => f r.pos) = trans_m.any (fun r => f r.pos) := by
  induction h with | nil => rfl | cons hrel _ ih => simp [List.any_cons, hrel.1, ih]

private theorem cliAdapterTrans_find?_m_ww_none {trans_cli trans_m : List (SM.Record (Plain ℓ) Bytes)}
    (h : List.Forall₂ (CliAdapterTransEntryRel bobAccepted sid hdr) trans_cli trans_m) (p : Party) (rest : Bytes) :
    trans_m.find? (fun r => r.pos.sender == p && decide (r.ct = wireWhisper :: rest)) = none := by
  induction h with
  | nil => rfl
  | @cons _ r_m _ _ hrel _ ih =>
    have hp : (r_m.pos.sender == p && decide (r_m.ct = wireWhisper :: rest)) = false :=
      hrel.2.2.elim (fun ⟨_, h2⟩ => by simp [h2]) (fun ⟨_, _, hww, _⟩ => by simp [hww rest])
    simp only [List.find?_cons, hp]
    exact ih

private theorem cliAdapterAlignTransList_find?_A {trans_cli trans_m : List (SM.Record (Plain ℓ) Bytes)}
    (h : List.Forall₂ (CliAdapterTransEntryRel bobAccepted sid hdr) trans_cli trans_m)
    {c inner : Bytes} (hc : bhWireInnerBytes c = some inner) (hinner : inner ≠ []) :
    ((bhAlignTransList inner c trans_cli).find? (fun r => r.pos.sender == .A && decide (r.ct = c))).map (fun r =>
      (r.pos, r.msg)) =
      (trans_m.find? (fun r => r.pos.sender == .A && decide (r.ct = inner))).map (fun r => (r.pos, r.msg)) := by
  induction h with
  | nil => rfl
  | @cons r_cli r_m _ _ hrel _ ih =>
    rcases hrel with ⟨hpos, hmsg, hct⟩
    have hA_iff : r_cli.pos.sender = .A → (bhWireInnerBytes r_cli.ct = some inner ↔ r_m.ct = inner) := fun hs =>
      hct.elim (fun ⟨h1, h2⟩ => by rw [h1, h2, show bhWireInnerBytes [] = none from rfl]; exact ⟨(fun h => by cases h), fun h => absurd h.symm hinner⟩)
        (fun ⟨_, _, _, _, hA, _⟩ => by rw [(hA hs).1]; exact ⟨Option.some.inj, fun h => h ▸ rfl⟩)
    unfold bhAlignTransList
    by_cases hm : (r_m.pos.sender == .A && decide (r_m.ct = inner)) = true
    · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
      simp [(hA_iff (hpos ▸ hm.1)).2 hm.2, hm.1, hm.2, hpos, hmsg]
    · have hna : (r_cli.pos.sender == .A && bhWireInnerBytes r_cli.ct == some inner) = false :=
        Bool.eq_false_iff.mpr fun hal => by
          simp only [Bool.and_eq_true, beq_iff_eq] at hal
          exact hm (by simp [hpos ▸ hal.1, (hA_iff hal.1).1 hal.2])
      have hnc : (r_cli.pos.sender == .A && decide (r_cli.ct = c)) = false :=
        Bool.eq_false_iff.mpr fun hce => by
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hce
          exact hm (by simp [hpos ▸ hce.1, (hA_iff hce.1).1 (hce.2 ▸ hc)])
      simp only [hna, Bool.false_eq_true, ↓reduceIte, List.find?_cons, hnc, Bool.eq_false_iff.mpr hm]
      exact ih

private theorem cliAdapterTrans_find?_A_prekey {trans_cli trans_m : List (SM.Record (Plain ℓ) Bytes)}
    (h : List.Forall₂ (CliAdapterTransEntryRel false sid hdr) trans_cli trans_m) (inner : Bytes) (hinner : inner ≠ []) :
    (trans_cli.find? (fun r => r.pos.sender == .A && decide (r.ct =
      wirePrekey :: (bhExpectedPreKeyMsg (bhInitRegId sid) hdr inner).bytes))).map (fun r => (r.pos, r.msg)) =
      (trans_m.find? (fun r => r.pos.sender == .A && decide (r.ct = inner))).map (fun r => (r.pos, r.msg)) := by
  induction h with
  | nil => rfl
  | @cons r_cli r_m _ _ hrel _ ih =>
    rcases hrel with ⟨hpos, hmsg, hct⟩
    have hpred : (r_cli.pos.sender == .A && decide (r_cli.ct =
      wirePrekey :: (bhExpectedPreKeyMsg (bhInitRegId sid) hdr inner).bytes)) =
        (r_m.pos.sender == .A && decide (r_m.ct = inner)) := by
      rw [hpos]
      cases hs : r_m.pos.sender
      swap
      · rfl
      simp only [show (Party.A == Party.A) = true from rfl, Bool.true_and, decide_eq_decide]
      rcases hct with ⟨h1, h2⟩ | ⟨_, _, _, _, hA, _⟩
      · rw [h1, h2]
        exact ⟨(fun h => by cases h), fun h => absurd h.symm hinner⟩
      · obtain ⟨hw, hpk⟩ := hA (by rw [hpos, hs])
        rw [hpk rfl]
        exact ⟨fun heq => by have := congrArg bhWireInnerBytes heq; rw [← hpk rfl, hw] at this; unfold bhWireInnerBytes at this; rw [bhDecodePreKeyMsgE_wirePrekey] at this; simpa [bhExpectedPreKeyMsg] using this, fun h => h ▸ rfl⟩
    simp only [List.find?_cons, hpred]
    cases r_m.pos.sender == .A && decide (r_m.ct = inner) <;> [exact ih; simp [hpos, hmsg]]

private theorem cliAdapterTrans_A_bad_common {trans_cli trans_m : List (SM.Record (Plain ℓ) Bytes)}
    (h : List.Forall₂ (CliAdapterTransEntryRel bobAccepted sid hdr) trans_cli trans_m)
    {inner : Bytes} (hbad : inner = [] ∨ (bhDecodePreKeyMsgE inner).isSome) :
    trans_cli.any (fun r => r.pos.sender == .A && bhWireInnerBytes r.ct == some inner) = false ∧
    ∀ c, bhWireInnerBytes c = some inner → bhAlignTransList inner c trans_cli = trans_cli ∧
      trans_cli.find? (fun r => r.pos.sender == .A && decide (r.ct = c)) = none := by
  induction h with
  | nil => exact ⟨rfl, fun _ _ => ⟨rfl, rfl⟩⟩
  | @cons r_cli r_m _ _ hrel _ ih =>
    have hno : r_cli.pos.sender = .A → bhWireInnerBytes r_cli.ct ≠ some inner := fun hs hw => by
      rcases hrel.2.2 with ⟨h1, _⟩ | ⟨hne, hdec, _, _, hA, _⟩
      · rw [h1, show bhWireInnerBytes [] = none from rfl] at hw
        cases hw
      · obtain rfl := Option.some.inj (hw ▸ (hA hs).1)
        rcases hbad with h0 | h0
        · exact hne h0
        · rw [hdec] at h0
          cases h0
    have hal : (r_cli.pos.sender == .A && bhWireInnerBytes r_cli.ct == some inner) = false :=
      Bool.eq_false_iff.mpr fun hm => by
        simp only [Bool.and_eq_true, beq_iff_eq] at hm
        exact hno hm.1 hm.2
    refine ⟨by simp only [List.any_cons, hal, ih.1, Bool.false_or], fun c hc => ?_⟩
    have hfc : (r_cli.pos.sender == .A && decide (r_cli.ct = c)) = false :=
      Bool.eq_false_iff.mpr fun hm => by
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
        exact hno hm.1 (hm.2 ▸ hc)
    exact ⟨by unfold bhAlignTransList; simp only [hal, Bool.false_eq_true, ↓reduceIte, (ih.2 c hc).1], by simp only [List.find?_cons, hfc, (ih.2 c hc).2]⟩

private theorem cliAdapterTrans_m_ct_len {trans_cli trans_m : List (SM.Record (Plain ℓ) Bytes)}
    (h : List.Forall₂ (CliAdapterTransEntryRel bobAccepted sid hdr) trans_cli trans_m)
    (r : SM.Record (Plain ℓ) Bytes) (hr : r ∈ trans_m) (hne : r.ct ≠ []) :
    r.ct.length ≤ 1_000_300 ∧ r.ct.length + 2048 < 2 ^ 32 := by
  induction h with
  | nil => simp at hr
  | @cons _ _ _ _ hrel _ ih =>
    rcases List.mem_cons.mp hr with rfl | hr'
    · exact hrel.2.2.elim (fun ⟨_, h2⟩ => absurd h2 hne) (fun ⟨_, _, _, hlen, _, _⟩ => hlen)
    · exact ih hr'

private theorem cliAdapterTrans_any_A_inner_eq {trans_cli trans_m : List (SM.Record (Plain ℓ) Bytes)}
    (h : List.Forall₂ (CliAdapterTransEntryRel bobAccepted sid hdr) trans_cli trans_m) (inner : Bytes)
      (hinner : inner ≠ []) :
    trans_cli.any (fun r => r.pos.sender == .A && bhWireInnerBytes r.ct == some inner) =
      trans_m.any (fun r => r.pos.sender == .A && decide (r.ct = inner)) := by
  induction h with
  | nil => rfl
  | @cons r_cli r_m _ _ hrel _ ih =>
    have hp : (r_cli.pos.sender == .A && bhWireInnerBytes r_cli.ct == some inner) =
      (r_m.pos.sender == .A && decide (r_m.ct = inner)) := by
      rw [hrel.1]
      cases hs : r_m.pos.sender
      swap
      · rfl
      rcases hrel.2.2 with ⟨h1, h2⟩ | ⟨_, _, _, _, hA, _⟩
      · rw [h1, h2, show bhWireInnerBytes [] = none from rfl]
        simp [Ne.symm hinner]
      · rw [(hA (by rw [hrel.1, hs])).1]
        by_cases hq : r_m.ct = inner <;> simp [hq]
    simp only [List.any_cons, hp, ih]

end

private theorem list_find?_none_of_any_false_cli {α : Type} (l : List α) (p q : α → Bool)
    (hpq : ∀ a, p a = true → q a = true) (hq : l.any q = false) : l.find? p = none := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.any_cons, Bool.or_eq_false_iff] at hq
    simp only [List.find?_cons, Bool.eq_false_iff.mpr fun h => by have := hpq a h; rw [hq.1] at this; cases this]
    exact ih hq.2

private theorem bhPartneredInnerBytes_wire_cli (acc : Bool) (regIdA : BitVec 32)
    (sessionHdr : SignalPqxdh.HandshakeHdr) (c inner : Bytes) (h : bhPartneredInnerBytes acc regIdA sessionHdr c =
      some inner) :
    bhWireInnerBytes c = some inner := by
  unfold bhPartneredInnerBytes at h
  unfold bhWireInnerBytes
  cases hd : bhDecodePreKeyMsgE c with
  | some m =>
    rw [hd] at h
    dsimp only
    cases acc <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte] at h <;> split_ifs at h <;> exact h
  | none =>
    rw [hd] at h
    dsimp only
    cases acc
    · simp at h
    · simpa only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] using h

private theorem cliStepLocalSM_dlB_noop {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    (run : CliRun) (W : PEParams) (qep : ℕ) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (ds : ModelDriverState S ℓ) (st : SignalPqxdh.KeyIndState S) (i : ℕ)
    (hi : i < ds.bhInsts.length) (hm : i <
      ds.instMeta.length) (gs : SM.GameState BinState (Plain ℓ) Bytes) (hgs : ds.bhInsts[i].gs = some gs)
    {sid : SignalPqxdh.SessionId S} {hdr' : SignalPqxdh.HandshakeHdr} {trans_m : List (SM.Record (Plain ℓ) Bytes)}
    (htr : List.Forall₂ (CliAdapterTransEntryRel ds.instMeta[i].bobAccepted sid hdr') gs.trans trans_m) (c : Bytes)
    (hbad : ∀ inner,
      bhPartneredInnerBytes ds.instMeta[i].bobAccepted ds.bhInsts[i].meA.regId ds.bhInsts[i].hdr c = some inner →
      inner = [] ∨ (bhDecodePreKeyMsgE inner).isSome) :
    ((StateT.run (if (bhPartneredInnerBytes ds.instMeta[i].bobAccepted ds.bhInsts[i].meA.regId ds.bhInsts[i].hdr
      c).isNone = true then pure none
        else cliRunStdSM S ℓ run W qep decT encT ds i ds.bhInsts[i] ds.instMeta[i] gs (.inl (.inl (.inr (.B,
          c))))) ds).run st) = pure ((none, ds), st) := by
  cases hp : bhPartneredInnerBytes ds.instMeta[i].bobAccepted ds.bhInsts[i].meA.regId ds.bhInsts[i].hdr c with
  | none => simp only [Option.isNone_none, ↓reduceIte, StateT.run_pure]
  | some inner =>
    obtain ⟨hal, hfind⟩ :=
      (cliAdapterTrans_A_bad_common htr (hbad inner hp)).2 c (bhPartneredInnerBytes_wire_cli _ _ _ _ _ hp)
    have hgsIn : bhAlignTransForBob ds.instMeta[i].bobAccepted ds.bhInsts[i].meA.regId ds.bhInsts[i].hdr c gs = gs := by
      unfold bhAlignTransForBob
      cases hacc : ds.instMeta[i].bobAccepted
      · rfl
      · rw [hacc] at hp
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hp, hal]
    simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
    dsimp [cliRunStdSM]
    simp only [hgsIn, StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_pure, StateT.run_monadLift,
      monadLift_self, stateT_lift_run_cli, pure_bind, bind_assoc, map_eq_bind_pure_comp, Function.comp_def]
    rw [cliOracleImplR_deliver_run, show gs.inTransit Party.B.other c = none from hfind]
    simp only [pure_bind, Option.isNone_none, Bool.or_true, ↓reduceIte, bhMetaAfterSM, bhIsBobAcceptSMResp,
      Bool.and_false, Bool.false_eq_true]
    exact congrArg (fun z => (pure ((none, z), st) : ProbComp _)) (bhDrvState_set_same_gs_cli ds i hi hm gs hgs)

private theorem cliDrvSM_bob_early_exit_coupled {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    (run : CliRun) (X : UnreachedPqxdhPrimitives) (W : PEParams)
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
    (qep : ℕ) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (ext : QueryImpl (cliGameSmSpec ℓ (BitVec 512)) (BHDrvM S ℓ))
    {b : Bool} {qStart : ℕ} {qs_rem : ℕ → ℕ}
    {st_cli : SignalPqxdh.KeyIndState S} {ds_cli : ModelDriverState S ℓ} {σ_ad : CliAdapterState S}
      {σ_e2e : BHE2EDrvState S ℓ}
    (hRel : CliAdapterDrvRel S ℓ X W b qStart qs_rem st_cli ds_cli σ_ad σ_e2e)
    (i : ℕ) (isInj : Bool) (c : Bytes)
    (hExit : bhDrvInstClean ds_cli i = false ∨ ds_cli.bhInsts.length ≤ i ∨
      ∃ (hi_cli : i < ds_cli.bhInsts.length) (hi_mb : i < ds_cli.instMeta.length),
        (!(ds_cli.instMeta[i]'hi_mb).bobAccepted && bhInstIkACorrupted ds_cli (ds_cli.bhInsts[i]'hi_cli)) = true) :
    let q : (cliGameSmSpec ℓ (BitVec 512)).Domain := if isInj then .inl (.inr (.B, c)) else .inl (.inl (.inr (.B, c)))
    cliAdapterStepCoupled X W b qStart (fun k => if k = i then qs_rem k - 1 else qs_rem k)
      (((cliDrvSM S ℓ run W qep decT encT ext ⟨i, q⟩).run ds_cli).run st_cli)
      (((cliComposedAdapterImplWith (modelPrims X W) ki W.C W.Q.K qep decT encT (.inr ⟨i,
        q⟩)).run σ_ad).run σ_e2e) := by
  intro q
  have hRel_mono := cliAdapterDrvRel_mono_qs_rem (qs₁ := fun k => if k =
    i then qs_rem k - 1 else qs_rem k) (fun k => by split_ifs <;> omega) hRel
  have hqb : bhIsBobRecvSMQuery q = true := by cases isInj <;> rfl
  by_cases hClean : bhDrvInstClean ds_cli i = true
  · have hClean_e2e : bhE2EDrvInstClean σ_e2e i = true :=
      (bhDrvInstClean_eq_bhE2EDrvInstClean_of_cliRel hRel i).symm.trans hClean
    rcases hExit with hC | hge_cli | ⟨hi_cli, hi_mb, hIk⟩
    · rw [hClean] at hC
      cases hC
    · have h_cli : (((cliDrvSM S ℓ run W qep decT encT ext ⟨i,
        q⟩).run ds_cli).run st_cli) = pure ((bhSmDefaultWithSpqr q, ds_cli), st_cli) := by
        unfold cliDrvSM
        simp [StateT.run_bind, StateT.run_get, StateT.run_pure, pure_bind, hClean, List.getElem?_eq_none hge_cli]
      have h_ad := cliComposedAdapterImplWith_bob_of_stepLocalSm_none
        (modelPrims X W) ki W.C W.Q.K qep decT encT i isInj c σ_ad σ_e2e σ_e2e
        (fun sq _ => by unfold bhE2EStepLocalSm; simp [hClean_e2e, List.getElem?_eq_none (hRel.insts_len_eq ▸ hge_cli)])
          (Or.inl rfl)
      rw [h_cli, h_ad]
      exact cliAdapterStepCoupled_ret (bhSmDefaultWithSpqr q) st_cli ds_cli σ_ad σ_e2e hRel_mono
    · have hi_e2e : i < σ_e2e.insts.length := hRel.insts_len_eq ▸ hi_cli
      have hi_me : i < σ_e2e.instMeta.length := hRel.meta_e2e_len_eq.symm ▸ hi_e2e
      have hCorr := bhDrvInstClean_imp_ikACorrAtAccept_false hClean hi_cli hi_mb
      obtain ⟨inst, hinst_ad, hInstRel⟩ := hRel_mono.insts_rel i hi_cli hi_e2e hi_mb hi_me
      have hikA_eq := bhInstIkACorrupted_eq_bhE2EInstIkACorr_of_cliRel hRel_mono hInstRel
      have hIkQ : (!ds_cli.instMeta[i].bobAccepted && bhIsBobRecvSMQuery q && bhInstIkACorrupted ds_cli
        ds_cli.bhInsts[i]) = true := by
        simpa [hqb] using hIk
      have h_cli : (((cliDrvSM S ℓ run W qep decT encT ext ⟨i, q⟩).run ds_cli).run st_cli) =
          pure ((bhSmDefaultWithSpqr q,
            { ds_cli with instMeta := ds_cli.instMeta.set i { ds_cli.instMeta[i] with bobAccepted := true, ikACorrAtAccept := true } }), st_cli) := by
        unfold cliDrvSM; simp only [StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_pure, pure_bind, hClean,
          List.getElem?_eq_getElem hi_cli, List.getElem?_eq_getElem hi_mb, hIkQ, Bool.not_true, Bool.false_eq_true,
            ↓reduceIte]
      have h_ad := cliComposedAdapterImplWith_bob_of_stepLocalSm_none
        (modelPrims X W) ki W.C W.Q.K qep decT encT i isInj c σ_ad σ_e2e
        { σ_e2e with instMeta :=
          σ_e2e.instMeta.set i { σ_e2e.instMeta[i] with bobAccepted := true, ikACorrAtAccept := true } }
        (fun sq hsq => by
          have hsq' : bhIsBobRecvSMQuery sq = true := by
            cases isInj <;> [exact hsq; (obtain ⟨_, rfl⟩ := hsq; rfl)]
          have hIkE : (!σ_e2e.instMeta[i].bobAccepted && bhIsBobRecvSMQuery sq && bhE2EInstIkACorr σ_e2e
            σ_e2e.insts[i]) = true := by
            rw [← hInstRel.im_eq, hsq', ← hikA_eq]
            simpa using hIk
          unfold bhE2EStepLocalSm; simp only [hClean_e2e, List.getElem?_eq_getElem hi_e2e, List.getElem?_eq_getElem hi_me, hIkE, Bool.not_true, Bool.false_eq_true, ↓reduceIte])
        (Or.inr (by rw [hinst_ad]; rfl))
      rw [h_cli, h_ad]
      refine cliAdapterStepCoupled_ret (bhSmDefaultWithSpqr q) st_cli _ σ_ad _ ?_
      have hU := cliAdapterDrvRel_update_inst hRel hi_cli ds_cli.bhInsts[i] σ_e2e.insts[i]
        { ds_cli.instMeta[i] with bobAccepted := true, ikACorrAtAccept := true }
        { σ_e2e.instMeta[i] with
          bobAccepted := true, ikACorrAtAccept := true }
          inst (σ_ad.2.1 i) rfl hinst_ad rfl (fun _ _ => rfl) (fun _ _ => rfl)
        (⟨by rw [hInstRel.im_eq], hInstRel.sid_eq, hInstRel.hdr_eq, hInstRel.idB_eq, hInstRel.respSlot_eq, hInstRel.respMeta_eq,
          hInstRel.regIdA_eq, hInstRel.regIdB_eq, hInstRel.aliceAcked_false, hInstRel.idA_pub_eq, hInstRel.idB_pub_eq,
          hInstRel.extrasB_eq, hInstRel.stB0_empty, hInstRel.resp_bundle_rel,
          by obtain ⟨bE, dk, aC, uI, bnd, tI, ss, h1, h2, h3, _⟩ := hInstRel.handshake_rel
             exact ⟨bE, dk, aC, uI, bnd, tI, ss, h1, h2, h3, (fun _ _ _ _ hc _ => by cases hc)⟩,
          by have hgs := hInstRel.gs_rel
             cases h1 : ds_cli.bhInsts[i].gs with
             | none =>
               rw [h1] at hgs
               exact hgs
             | some _ =>
             cases h2 : σ_e2e.insts[i].gs with
             | none =>
               rw [h1, h2] at hgs
               exact hgs
             | some _ =>
             rw [h1, h2] at hgs; rcases hgs with ⟨hb, hr⟩; simp only [hCorr, Bool.false_eq_true, ↓reduceIte] at hr; exact ⟨hb, hr.2.1⟩⟩)
      simpa only [list_set_getElem_self_cli ds_cli.bhInsts i hi_cli,
        list_set_getElem_self_cli σ_e2e.insts i hi_e2e] using hU
  · simp only [Bool.not_eq_true] at hClean
    have h_cli : (((cliDrvSM S ℓ run W qep decT encT ext ⟨i, q⟩).run ds_cli).run st_cli) = pure ((bhSmDefaultWithSpqr q,
      ds_cli), st_cli) := by
      unfold cliDrvSM
      simp [StateT.run_bind, StateT.run_get, StateT.run_pure, pure_bind, hClean]
    have h_ad := cliComposedAdapterImplWith_bob_of_stepLocalSm_none
      (modelPrims X W) ki W.C W.Q.K qep decT encT i isInj c σ_ad σ_e2e σ_e2e
      (fun _ _ => by unfold bhE2EStepLocalSm; simp [(bhDrvInstClean_eq_bhE2EDrvInstClean_of_cliRel hRel i).symm.trans hClean]) (Or.inl rfl)
    rw [h_cli, h_ad]
    exact cliAdapterStepCoupled_ret (bhSmDefaultWithSpqr q) st_cli ds_cli σ_ad σ_e2e hRel_mono

/-! ## Bob deliver and inject step coupling -/

private theorem cliRunStdSM_dlB_run {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    (run : CliRun) (W : PEParams) (qep : ℕ) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (st_cli : SignalPqxdh.KeyIndState S) (ds_cli : ModelDriverState S ℓ) (i : ℕ)
    (bi : ModelDriverInstance S ℓ) (im : ModelDriverInstanceMeta S) (gs_cli : SM.GameState BinState (Plain ℓ) Bytes)
      (c : Bytes) :
    (((cliRunStdSM S ℓ run W qep decT encT ds_cli i bi im gs_cli (.inl (.inl (.inr (.B, c))))).run ds_cli).run st_cli) =
      let gsIn := bhAlignTransForBob im.bobAccepted bi.meA.regId bi.hdr c gs_cli
      ((SM.oracleImplR (cliPqScheme run W ℓ bi (cliPqSigsOf st_cli bi) bi.stA0 bi.stB0)
          (2 + 1) qep (bhConfigSpkS decT encT) (.inl (.inl (.inr (.B, c))))).run gsIn >>= fun x =>
        let gs' : SM.GameState BinState (Plain ℓ) Bytes := match x.1 with
          | some (.accepted _ _ _) =>
            match gsIn.inTransit .A c with | some rM => { x.2 with trans := gs_cli.trans.filter (·.pos != rM.pos) } | none => { x.2 with trans := gs_cli.trans }
          | _ => { x.2 with trans := gs_cli.trans }
        pure ((x.1, { ds_cli with bhInsts := ds_cli.bhInsts.set i { bi with gs := some gs' },
                                  instMeta := ds_cli.instMeta.set i (bhMetaAfterSM ds_cli bi im (.inl (.inl (.inr (.B, c)))) x.1) }), st_cli)) := by
  dsimp [cliRunStdSM]
  simp only [StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_pure, StateT.run_monadLift, monadLift_self,
    stateT_lift_run_cli, pure_bind, bind_assoc, map_eq_bind_pure_comp, Function.comp_def, liftM, monadLift,
      MonadLift.monadLift]
  congr 1
  funext x
  cases x.1 with | none => rfl | some r => cases r <;> rfl

/-- Shared Bob deliver coupling for all three active cases (first prekey, matched prekey, whisper). -/
private theorem bob_dl_active_deliver_step {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    (run : CliRun) (X : UnreachedPqxdhPrimitives) (W : PEParams)
    (qep : ℕ) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    {b : Bool} {qStart : ℕ} {qs_rem : ℕ → ℕ}
    {st_cli : SignalPqxdh.KeyIndState S} {ds_cli : ModelDriverState S ℓ} {σ_ad : CliAdapterState S}
      {σ_e2e : BHE2EDrvState S ℓ}
    (hRel : CliAdapterDrvRel S ℓ X W b qStart qs_rem st_cli ds_cli σ_ad σ_e2e)
    {i : ℕ} (hi_cli : i < ds_cli.bhInsts.length) (hi_e2e : i < σ_e2e.insts.length)
    (hi_mb : i < ds_cli.instMeta.length) (hi_me : i < σ_e2e.instMeta.length)
    {inst : BHAdapterInstMeta S} (_hinst_ad : σ_ad.1 i = some inst)
    (hInstRel : CliAdapterInstRel X W
      (qs_rem i) st_cli ds_cli ds_cli.bhInsts[i] σ_e2e.insts[i] ds_cli.instMeta[i] σ_e2e.instMeta[i] inst (σ_ad.2.1 i))
    {gs_cli : SM.GameState BinState (Plain ℓ) Bytes} {gs_m : SM.GameState (GhostState Bytes) (Plain ℓ) Bytes}
    (hgs_cli : ds_cli.bhInsts[i].gs = some gs_cli) (hgs_m : σ_e2e.insts[i].gs = some gs_m)
    (hCorr : ds_cli.instMeta[i].ikACorrAtAccept =
      false) (hNC : (!ds_cli.instMeta[i].bobAccepted && bhInstIkACorrupted ds_cli ds_cli.bhInsts[i]) = false)
    (c_cli c_m : Bytes) (transIn : List (SM.Record (Plain ℓ) Bytes))
    (gsIn : SM.GameState BinState (Plain ℓ) Bytes) (hgsIn_eq : gsIn = { gs_cli with trans := transIn })
    (updAd : Option (SM.RecvResult (Plain ℓ)) → CliAdapterState S)
    (imE_fn : Option (SM.RecvResult (Plain ℓ)) → ModelDriverInstanceMeta S)
    (himE_fn : ∀ r, imE_fn r = if !σ_e2e.instMeta[i].bobAccepted && bhIsBobAcceptSMResp (St :=
      GhostState Bytes) (PQC := BitVec 512) (.inl (.inl (.inr (.B, c_m)))) r then
      { σ_e2e.instMeta[i] with
        bobAccepted := true,
        ikACorrAtAccept := bhE2EInstIkACorr σ_e2e σ_e2e.insts[i] } else σ_e2e.instMeta[i])
    (hfind : (transIn.find? (fun r => r.pos.sender == .A && decide (r.ct = c_cli))).map (fun r => (r.pos, r.msg)) =
      (gs_m.trans.find? (fun r => r.pos.sender == .A && decide (r.ct = c_m))).map (fun r => (r.pos, r.msg)))
    (hUpdNone : updAd none = σ_ad) (hUpdRej : updAd (some .rejected) = σ_ad)
    (hUpdAcc : ∀ t' i' mo, (updAd (some (.accepted t' i' mo))).2.2 = σ_ad.2.2 ∧
      (updAd (some (.accepted t' i' mo))).1 i = some { inst with bobAccepted := true } ∧
      (updAd (some (.accepted t' i' mo))).2.1 i = σ_ad.2.1 i ∧
      (∀ k, k ≠ i → (updAd (some (.accepted t' i' mo))).1 k = σ_ad.1 k) ∧
      (∀ k, k ≠ i → (updAd (some (.accepted t' i' mo))).2.1 k = σ_ad.2.1 k))
    (hrcv : ∀ r_m, r_m ∈ gs_m.trans → r_m.ct = c_m → ∀ rc,
      (cliPqScheme run W ℓ ds_cli.bhInsts[i]
        (cliPqSigsOf st_cli ds_cli.bhInsts[i]) ds_cli.bhInsts[i].stA0 ds_cli.bhInsts[i].stB0).receive
        (gs_cli.st .B) c_cli rc =
        ((sessionSchemeFixedSpk (paramsIdsWithSpqr W.C
          (spqrV1SessionUniformCoins W.C.F
          W.Q.K) σ_e2e.insts[i].idA σ_e2e.insts[i].idB) ℓ σ_e2e.insts[i].spkCoins).receive (gs_m.st .B) c_m rc).map
          (fun (g', t, idx, pt) => (binStateOfUnderExtras (fun _ => bhInstExtrasB inst) g', t, idx, pt)) ∧
      (∀ g' t idx pt,
        (sessionSchemeFixedSpk (paramsIdsWithSpqr W.C
        (spqrV1SessionUniformCoins W.C.F
        W.Q.K) σ_e2e.insts[i].idA σ_e2e.insts[i].idB) ℓ σ_e2e.insts[i].spkCoins).receive (gs_m.st .B) c_m rc = some (g',
        t, idx, pt) →
        g'.party = .B ∧ 0 < g'.epoch ∧ g'.session.pendingPreKey = false ∧
        CliPartyActiveInv W (cliPqxdhDirBobAfterAccept ds_cli.bhInsts[i] (cliPqSigsOf st_cli ds_cli.bhInsts[i]))
          (bhInstExtrasB inst) g' (qs_rem i - 1))) :
    let bi := ds_cli.bhInsts[i]
    let d := σ_e2e.insts[i]
    let im := ds_cli.instMeta[i]
    cliAdapterStepCoupled X W b qStart (fun k => if k = i then qs_rem k - 1 else qs_rem k)
      ((SM.oracleImplR (cliPqScheme run W ℓ bi (cliPqSigsOf st_cli bi) bi.stA0 bi.stB0) (2 +
        1) qep (bhConfigSpkS decT encT) (.inl (.inl (.inr (.B, c_cli))))).run gsIn >>= fun x =>
        let gs' : SM.GameState BinState (Plain ℓ) Bytes := match x.1 with
          | some (.accepted _ _ _) =>
            match gsIn.inTransit .A c_cli with | some rM => { x.2 with trans := gs_cli.trans.filter (·.pos != rM.pos) } | none => { x.2 with trans := gs_cli.trans }
          | _ => { x.2 with trans := gs_cli.trans }
        pure ((x.1, { ds_cli with bhInsts := ds_cli.bhInsts.set i { bi with gs := some gs' }, instMeta := ds_cli.instMeta.set i (bhMetaAfterSM (PQC := BitVec 512) ds_cli bi im (.inl (.inl (.inr (.B, c_cli)))) x.1) }), st_cli))
      ((SM.oracleImplR (sessionSchemeFixedSpk (paramsIdsWithSpqr W.C
        (spqrV1SessionUniformCoins W.C.F W.Q.K) d.idA d.idB) ℓ d.spkCoins) (2 +
        1) qep (configRefuseEarlyBobCorr decT encT) (.inl (.inl (.inr (.B, c_m))))).run gs_m >>= fun x =>
        pure ((x.1, updAd x.1),
          { σ_e2e with insts := σ_e2e.insts.set i { d with gs := some x.2 }, instMeta := σ_e2e.instMeta.set i (imE_fn x.1) })) := by
  subst hgsIn_eq
  set bi := ds_cli.bhInsts[i]; set d := σ_e2e.insts[i]; set im := ds_cli.instMeta[i]; set im_e2e := σ_e2e.instMeta[i]
  set gsIn : SM.GameState BinState (Plain ℓ) Bytes := { gs_cli with trans := transIn }
  have hgs := hInstRel.gs_rel
  rw [hgs_cli, hgs_m] at hgs
  rcases hgs with ⟨_, hrest⟩
  simp only [hCorr, Bool.false_eq_true, ↓reduceIte] at hrest
  obtain ⟨_, h_win, _, _, _, h_ch, _⟩ := hrest
  have hds_same : { ds_cli with bhInsts := ds_cli.bhInsts.set i { bi with gs := some gs_cli }, instMeta := ds_cli.instMeta.set i im } = ds_cli :=
    bhDrvState_set_same_gs_cli ds_cli i hi_cli hi_mb gs_cli hgs_cli
  have he2e_same : { σ_e2e with insts := σ_e2e.insts.set i { d with gs := some gs_m }, instMeta := σ_e2e.instMeta.set i im_e2e } = σ_e2e :=
    bhE2EDrvState_set_same_gs_cli σ_e2e i hi_e2e hi_me gs_m hgs_m
  have hR := cliAdapterDrvRel_mono_qs_rem (qs₁ := fun k => if k =
    i then qs_rem k - 1 else qs_rem k) (fun k => by split_ifs <;> omega) hRel
  have hcond : (gsIn.win || (gsIn.inTransit Party.B.other c_cli).isNone) =
    (gs_m.win || (gs_m.inTransit Party.B.other c_m).isNone) := by
    have h1 := congrArg Option.isNone hfind
    simp only [Option.isNone_map] at h1
    simp only [SM.GameState.inTransit, Party.other, gsIn]
    rw [h1, h_win]
  refine cliAdapterStepCoupled_deliver _ _ _ _ gsIn gs_m
    (fun rc => deliverRPure (cliPqScheme run W ℓ bi (cliPqSigsOf st_cli bi) bi.stA0 bi.stB0)
      (bhConfigSpkS decT encT) .B c_cli rc gsIn)
    (fun rc => deliverRPure (sessionSchemeFixedSpk (paramsIdsWithSpqr W.C
      (spqrV1SessionUniformCoins W.C.F W.Q.K) d.idA d.idB) ℓ d.spkCoins)
      (configRefuseEarlyBobCorr decT encT) .B c_m rc gs_m)
    (cliOracleImplR_deliver_run _ _ _ _ _ _ _) (cliOracleImplR_deliver_run _ _ _ _ _ _ _) hcond _ _ ?_ ?_
  · intro _
    refine ⟨rfl, ?_⟩
    simp only [bhMetaAfterSM, bhIsBobAcceptSMResp, Bool.and_false, Bool.false_eq_true, ↓reduceIte, hUpdNone,
      himE_fn, gsIn]
    rw [hds_same, he2e_same]
    exact hR
  · intro hf rc
    have hf_cli := hcond.trans hf
    rcases hr_m : gs_m.inTransit Party.B.other c_m with _ | r_m
    · rw [hr_m] at hf
      simp at hf
    rcases hr_cli : gsIn.inTransit Party.B.other c_cli with _ | r_cli
    · rw [hr_cli] at hf_cli
      simp at hf_cli
    have hw_m : gs_m.win = false := (Bool.or_eq_false_iff.mp hf).1
    have hw_cli : gsIn.win = false := (Bool.or_eq_false_iff.mp hf_cli).1
    have hr_m' : gs_m.trans.find? (fun r => r.pos.sender == .A && decide (r.ct = c_m)) = some r_m := hr_m
    have hr_cli' : transIn.find? (fun r => r.pos.sender == .A && decide (r.ct = c_cli)) = some r_cli := hr_cli
    have hpos : r_cli.pos = r_m.pos := by
      have := hfind
      rw [hr_m', hr_cli'] at this
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at this
      exact this.1
    have hsat := List.find?_some hr_m'
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hsat
    obtain ⟨hrcv_eq, hpost⟩ := hrcv r_m (List.mem_of_find?_eq_some hr_m') hsat.2 rc
    rcases hrm : (sessionSchemeFixedSpk (paramsIdsWithSpqr W.C
      (spqrV1SessionUniformCoins W.C.F W.Q.K) d.idA d.idB) ℓ d.spkCoins).receive
      (gs_m.st .B) c_m rc with _ | ⟨g', t', i', m'⟩
    · have hrb : (cliPqScheme run W ℓ bi (cliPqSigsOf st_cli bi) bi.stA0 bi.stB0).receive (gsIn.st .B) c_cli rc =
        none := by change _ = none; rw [hrcv_eq, hrm]; rfl
      rw [cliDeliverRPure_reject _ _ _ _ _ _ r_cli hw_cli hr_cli rfl hrb,
        cliDeliverRPure_reject _ _ _ _ _ _ r_m hw_m hr_m rfl hrm]
      refine ⟨rfl, ?_⟩
      simp only [bhMetaAfterSM, bhIsBobAcceptSMResp, Bool.and_false, Bool.false_eq_true, ↓reduceIte, hUpdRej,
        himE_fn, gsIn]
      rw [hds_same, he2e_same]
      exact hR
    · have hrb : (cliPqScheme run W ℓ bi (cliPqSigsOf st_cli bi) bi.stA0 bi.stB0).receive (gsIn.st .B) c_cli rc =
          some (binStateOfUnderExtras (fun _ => bhInstExtrasB inst) g', t', i', m') := by
            change _ = _
            rw [hrcv_eq, hrm]
            rfl
      obtain ⟨hg'_p, hg'_ep, hg'_ppk, hg'_act⟩ := hpost g' t' i' m' hrm
      rw [cliDeliverRPure_accept _ _ _ _ _ _ r_cli _ _ _ _ hw_cli hr_cli rfl hrb,
        cliDeliverRPure_accept _ _ _ _ _ _ r_m _ _ _ _ hw_m hr_m rfl hrm]
      refine ⟨by simp only [gsIn, hpos, h_ch], ?_⟩
      obtain ⟨hu1, hu2, hu3, hu4, hu5⟩ := hUpdAcc t' i' (if gs_m.chall.contains r_m.pos then none else some m')
      have hpos_cli : gsIn.inTransit .A c_cli = some r_cli := hr_cli
      have him_eq : im_e2e = im := hInstRel.im_eq.symm
      have hik_eq : bhInstIkACorrupted ds_cli bi = bhE2EInstIkACorr σ_e2e d :=
        bhInstIkACorrupted_eq_bhE2EInstIkACorr_of_cliRel hRel hInstRel
      set im' : ModelDriverInstanceMeta S :=
        if !im.bobAccepted then { im with bobAccepted := true, ikACorrAtAccept := bhInstIkACorrupted ds_cli bi } else im
      have him'_acc : im'.bobAccepted = true := by
        dsimp only [im']
        cases hacc : im.bobAccepted <;> simp [hacc]
      have him'_corr : im'.ikACorrAtAccept = false := by
        dsimp only [im']
        cases hacc : im.bobAccepted
        · simpa [hacc] using hNC
        · simpa using hCorr
      have him'_resp : im'.respPrin = im.respPrin ∧ im'.respSpkIdx = im.respSpkIdx ∧ im'.instOpkId? =
        im.instOpkId? := by
        dsimp only [im']
        split_ifs <;> exact ⟨rfl, rfl, rfl⟩
      have hupd_cli : bhMetaAfterSM (PQC := BitVec 512) ds_cli bi im (.inl (.inl (.inr (.B,
        c_cli)))) (some (.accepted t' i' (if gsIn.chall.contains r_m.pos then none else some m'))) = im' := by
        simp only [bhMetaAfterSM, bhIsBobAcceptSMResp, Bool.and_true, im']
      have hupd_e2e : imE_fn (some (.accepted t' i' (if gs_m.chall.contains r_m.pos then none else some m'))) =
        im' := by
        rw [himE_fn]
        simp only [bhIsBobAcceptSMResp, Bool.and_true, im_e2e, him_eq, hik_eq, im']
      simp only [hpos_cli, hpos, hupd_cli, hupd_e2e]
      refine cliAdapterDrvRel_update_inst hRel hi_cli _ _ im' im' { inst with bobAccepted := true }
        (σ_ad.2.1 i) hu1 hu2 hu3 hu4 hu5 ?_ him'_resp
      exact cliAdapterInstRel_with_insts
        (cliAdapterInstRel_of_bob_accept_step
        (Nat.sub_le _ _) hInstRel hgs_cli hgs_m hCorr g' r_m.pos transIn him'_acc him'_corr ⟨him'_resp.1,
        him'_resp.2.1⟩ hg'_p hg'_ppk hg'_ep hg'_act) _ _

set_option maxHeartbeats 400000 in
private theorem cliDrvSM_bob_dl_active {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    (run : CliRun) (X : UnreachedPqxdhPrimitives) (W : PEParams) (hSpec : CliSpecPqxdh run X W)
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
    (qep : ℕ) (decT : PublicKey → Option Pt) (encT : Pt →
      PublicKey) (ext : QueryImpl (cliGameSmSpec ℓ (BitVec 512)) (BHDrvM S ℓ))
    {b : Bool} {qStart : ℕ} {qs_rem : ℕ → ℕ}
    {st_cli : SignalPqxdh.KeyIndState S} {ds_cli : ModelDriverState S ℓ} {σ_ad : CliAdapterState S}
      {σ_e2e : BHE2EDrvState S ℓ}
    (hRel : CliAdapterDrvRel S ℓ X W b qStart qs_rem st_cli ds_cli σ_ad σ_e2e)
    (hRem : CliE2ERemoteIdInv σ_e2e) (hGood : cliClause2BadKemBool S (modelPrims X W) st_cli ds_cli = false)
    (i : ℕ) (c : Bytes) (hClean : bhDrvInstClean ds_cli i = true) (hi_cli : i < ds_cli.bhInsts.length)
    (hNC : (!(ds_cli.instMeta[i]'(hRel.meta_cli_len_eq.symm ▸ hi_cli)).bobAccepted && bhInstIkACorrupted ds_cli
      ds_cli.bhInsts[i]) = false)
    (hq_pos : 0 < qs_rem i) :
    cliAdapterStepCoupled X W b qStart (fun k => if k = i then qs_rem k - 1 else qs_rem k)
      (((cliDrvSM S ℓ run W qep decT encT ext ⟨i, .inl (.inl (.inr (.B, c)))⟩).run ds_cli).run st_cli)
      (((cliComposedAdapterImplWith (modelPrims X W) ki W.C W.Q.K qep decT encT (.inr ⟨i, .inl (.inl (.inr (.B,
        c)))⟩)).run σ_ad).run σ_e2e) := by
  have hi_e2e : i < σ_e2e.insts.length := hRel.insts_len_eq ▸ hi_cli
  have hi_mb : i < ds_cli.instMeta.length := hRel.meta_cli_len_eq.symm ▸ hi_cli
  have hi_me : i < σ_e2e.instMeta.length := hRel.meta_e2e_len_eq.symm ▸ hi_e2e
  have hCorr := bhDrvInstClean_imp_ikACorrAtAccept_false hClean hi_cli hi_mb
  obtain ⟨inst, hinst_ad, hInstRel⟩ := hRel.insts_rel i hi_cli hi_e2e hi_mb hi_me
  have hNC_e2e : (!σ_e2e.instMeta[i].bobAccepted && bhE2EInstIkACorr σ_e2e σ_e2e.insts[i]) = false := by
    rw [← hInstRel.im_eq, ← bhInstIkACorrupted_eq_bhE2EInstIkACorr_of_cliRel hRel hInstRel]
    exact hNC
  set bi := ds_cli.bhInsts[i]; set d := σ_e2e.insts[i]; set im := ds_cli.instMeta[i]; set im_e2e := σ_e2e.instMeta[i]
  have hbi_opt : ds_cli.bhInsts[i]? = some bi := List.getElem?_eq_getElem hi_cli
  have hd_opt : σ_e2e.insts[i]? = some d := List.getElem?_eq_getElem hi_e2e
  have him_opt : ds_cli.instMeta[i]? = some im := List.getElem?_eq_getElem hi_mb
  have hime_opt : σ_e2e.instMeta[i]? = some im_e2e := List.getElem?_eq_getElem hi_me
  have hClean_e2e : bhE2EDrvInstClean σ_e2e i = true :=
    (bhDrvInstClean_eq_bhE2EDrvInstClean_of_cliRel hRel i).symm.trans hClean
  have hgs := hInstRel.gs_rel
  cases hgs_cli : bi.gs with
  | none =>
    rw [hgs_cli] at hgs
    exact False.elim hgs
  | some gs_cli =>
  cases hgs_m : d.gs with
  | none =>
    rw [hgs_cli, hgs_m] at hgs
    exact False.elim hgs
  | some gs_m =>
  have hremB := (hRem d (List.getElem_mem hi_e2e) gs_m hgs_m).2
  rw [hgs_cli, hgs_m] at hgs
  rcases hgs with ⟨_, hrest⟩
  simp only [hCorr, Bool.false_eq_true, ↓reduceIte] at hrest
  rcases hrest with ⟨h_acc, _, _, _, _, _, _, _, _, _, h_tr, _, _, _, _, _, _, _, _, _, h_epB1, _, h_stB0,
    h_stB1, _, h_pB, _, h_actB⟩
  have hR := cliAdapterDrvRel_mono_qs_rem (qs₁ := fun k => if k =
    i then qs_rem k - 1 else qs_rem k) (fun k => by split_ifs <;> omega) hRel
  have hcli_act : (((cliDrvSM S ℓ run W qep decT encT ext ⟨i, .inl (.inl (.inr (.B, c)))⟩).run ds_cli).run st_cli) =
      (((cliStepLocalSM S ℓ run W qep decT encT ds_cli i bi im gs_cli (.inl (.inl (.inr (.B,
        c))))).run ds_cli).run st_cli) := by
    unfold cliDrvSM
    simp only [StateT.run_bind, StateT.run_get, pure_bind, hClean, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      hbi_opt, him_opt, show (!im.bobAccepted && bhIsBobRecvSMQuery (.inl (.inl (.inr (.B,
      c)))) && bhInstIkACorrupted ds_cli bi) = false by simpa [bhIsBobRecvSMQuery] using hNC, hgs_cli]
  rw [hcli_act, cliComposedAdapterImplWith_dl_B_run, hinst_ad]
  dsimp only [cliStepLocalSM]
  have hreg := hInstRel.regIdA_eq.1
  have hhdr := hInstRel.hdr_eq.1
  have hacc_e : im_e2e.bobAccepted = im.bobAccepted := by rw [hInstRel.im_eq]
  have hidA_bi : d.idA = bhIdKeyOf bi.hdr.ikAPk := by rw [hInstRel.idB_eq.2.1, hhdr]
  have hdummy : ∀ c', (c' = [] ∨ ∃ body, c' = wireWhisper :: body) →
      cliAdapterStepCoupled X W b qStart (fun k => if k =
        i then qs_rem k - 1 else qs_rem k) (pure (((none : Option (SM.RecvResult (Plain ℓ))), ds_cli), st_cli))
        (bhE2EStepLocalSm W.C W.Q.K qep decT encT σ_e2e i (.inl (.inr (.B,
          c'))) >>= fun (x : BHE2ESmResp ℓ × BHE2EDrvState S ℓ) => pure (((none : Option (SM.RecvResult (Plain ℓ))),
          σ_ad), x.2)) :=
    fun c' hc' => cliAdapterStepCoupled_discard none st_cli ds_cli σ_ad σ_e2e _ (fun (x : BHE2ESmResp ℓ ×
      BHE2EDrvState S ℓ) =>
      x.2) (bhE2EStepLocalSm_inject_B_noop_cli W.C W.Q.K qep decT encT σ_e2e i hi_e2e hi_me gs_m hgs_m hNC_e2e
      c' hc') hR
  have hnoop := cliStepLocalSM_dlB_noop run W qep decT encT ds_cli st_cli i hi_cli hi_mb gs_cli hgs_cli h_tr c
  cases hd : bhDecodePreKeyMsgE c with
  | some m =>
    dsimp only
    cases hinner : m.inner with
    | nil =>
      dsimp only
      rw [hnoop fun inner hp =>
        Or.inl (by have h1 := bhPartneredInnerBytes_wire_cli _ _ _ _ _ hp; unfold bhWireInnerBytes at h1; simp only [hd, hinner, Option.some.injEq] at h1; exact h1.symm)]
      exact hdummy [] (Or.inl rfl)
    | cons x xs =>
      dsimp only
      have hne : m.inner ≠ [] := by
        rw [hinner]
        exact List.cons_ne_nil _ _
      obtain ⟨hc_eq, _⟩ := bhDecodePreKeyMsgE_eq_some_imp hd
      subst hc_eq
      cases hacc : im.bobAccepted
      · have hacc_m : im_e2e.bobAccepted = false := hacc_e.trans hacc
        have hik : bhE2EInstIkACorr σ_e2e d = false := by simpa [hacc_m] using hNC_e2e
        unfold bhE2EStepLocalSm
        simp only [hClean_e2e, hd_opt, hime_opt, hgs_m, hacc_m, hd, hik, bhIsBobRecvSMQuery, Bool.not_false,
          Bool.not_true, Bool.true_and, Bool.and_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, pure_bind]
        by_cases hexp : (wirePrekey :: m.bytes) =
          wirePrekey :: (bhExpectedPreKeyMsg (bhInitRegId d.sid) d.hdr m.inner).bytes
        · have hexpb := beq_iff_eq.mpr hexp
          have hp : bhPartneredInnerBytes false bi.meA.regId bi.hdr (wirePrekey :: m.bytes) = some m.inner := by
            unfold bhPartneredInnerBytes
            simp only [Bool.not_false, ↓reduceIte, hd, hreg, hhdr, hexpb]
          simp only [hexpb, hacc, hp, Option.isNone_some, Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind]
          rw [cliRunStdSM_dlB_run]
          simp only [hacc,
            show bhAlignTransForBob false bi.meA.regId bi.hdr (wirePrekey :: m.bytes) gs_cli = gs_cli from rfl]
          have htr0 := h_tr
          rw [hacc] at htr0
          have hfind := cliAdapterTrans_find?_A_prekey htr0 m.inner hne
          rw [← hexp] at hfind
          have hm_exp_bi : m = bhExpectedPreKeyMsg bi.meA.regId bi.hdr m.inner := by
            have h1 :=
              congrArg bhDecodePreKeyMsgE
              (show wirePrekey :: m.bytes = wirePrekey :: (bhExpectedPreKeyMsg bi.meA.regId bi.hdr m.inner).bytes by rw [hreg, hhdr]; exact hexp)
            rw [bhDecodePreKeyMsgE_wirePrekey, bhDecodePreKeyMsgE_wirePrekey] at h1
            exact Option.some.inj h1
          have hregm : m.regId = inst.bobRemoteRegId := by
            rw [hInstRel.regIdA_eq.2, hm_exp_bi, hreg]
            rfl
          have hinst' :=
            bhAdapterUpdateInstMeta_bob_eq_cli decT encT inst (wirePrekey :: m.bytes)
            (fun m0 hm0 _ => by rw [hd] at hm0; cases hm0; exact hregm)
          have hik_e : bhE2EInstIkACorr σ_e2e d = false := by simpa [hacc_m] using hNC_e2e
          refine bob_dl_active_deliver_step run X W qep decT encT hRel hi_cli hi_e2e hi_mb hi_me hinst_ad
            hInstRel hgs_cli hgs_m hCorr hNC
            (wirePrekey :: m.bytes) m.inner gs_cli.trans gs_cli rfl (cliBobAdapterUpdate decT encT inst
              (wirePrekey :: m.bytes) σ_ad i)
            (fun r => if bhIsBobAcceptSMResp (.inl (.inl (.inr (.B,
              m.inner)))) r then { im_e2e with bobAccepted := true, ikACorrAtAccept := false } else im_e2e)
            (fun _ => by simp only [show σ_e2e.instMeta[i].bobAccepted = false from hacc_m, show bhE2EInstIkACorr σ_e2e σ_e2e.insts[i] = false from hik_e, Bool.not_false, Bool.true_and]; rfl) hfind rfl rfl
            (fun _ _ _ =>
              ⟨rfl, by simp only [cliBobAdapterUpdate, ↓reduceIte]; exact congrArg some hinst', rfl, fun k hk => by simp only [cliBobAdapterUpdate, hk, ↓reduceIte], fun _ _ => rfl⟩)
            (fun r_m hmem hct rc => ?_)
          have hlenm := cliAdapterTrans_m_ct_len h_tr r_m hmem (by rw [hct]; exact hne)
          rw [hct] at hlenm
          obtain ⟨bEntry, hb_mem, hd_spkCoins, hspk_gen, _, _⟩ := hInstRel.resp_bundle_rel
          obtain ⟨_, dk, aliceCoins, _, _, _, ss, _, hTape, hSpkRel, hInitB⟩ := hInstRel.handshake_rel
          obtain ⟨hPk_eq, hEnc_eq, hDecImp⟩ := hSpkRel bEntry hb_mem
          obtain ⟨hspkId, hkpkId,
            hacc_dk⟩ :=
            hDecImp (not_cliClause2BadKemBool_decaps_eq hGood hTape hb_mem hPk_eq.symm (hPk_eq ▸ hEnc_eq)) m.inner
          have hfirst :=
            cliPqRecv_prekey_first_spec hSpec bi (cliPqSigsOf st_cli bi) d.idA d.idB d.spkCoins aliceCoins dk
            (qs_rem i) m.inner rc
            hidA_bi (hInstRel.idB_eq.2.2.trans hInstRel.idB_pub_eq) (hd_spkCoins ▸ hspk_gen) hlenm.2
            (wirePrekey_len_le_stdinCap_of_inner_le (m :=
              bhExpectedPreKeyMsg bi.meA.regId bi.hdr m.inner) hlenm.1) ⟨hspkId, hkpkId⟩ hacc_dk
          have hgB0_m := (hInitB gs_cli gs_m hgs_cli hgs_m (by simp [hCorr]) (by simp [hacc])).symm
          have hxB_inst : bhRecvExtrasOfHdr bi.meA bi.meB bi.hdr = bhInstExtrasB inst := by
            rw [hInstRel.extrasB_eq, hhdr]
          dsimp only at hfirst
          rw [← hm_exp_bi, ← hInstRel.stB0_empty, hgB0_m, hxB_inst, ← h_stB0 (by simp [hacc])] at hfirst
          exact ⟨hfirst.1,
            fun g' t idx pt h => let ⟨a, b, c, _, e⟩ := hfirst.2 g' t idx pt h hq_pos; ⟨a, by omega, c, e⟩⟩
        · have hexpb : ((wirePrekey :: m.bytes) ==
            wirePrekey :: (bhExpectedPreKeyMsg (bhInitRegId d.sid) d.hdr m.inner).bytes) = false := by simpa using hexp
          have hp : bhPartneredInnerBytes false bi.meA.regId bi.hdr (wirePrekey :: m.bytes) = none := by
            unfold bhPartneredInnerBytes
            simp only [Bool.not_false, ↓reduceIte, hd, hreg, hhdr, hexpb, Bool.false_eq_true]
          simp only [hexpb, hacc, hp, Option.isNone_none, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, pure_bind]
          exact cliAdapterStepCoupled_ret _ _ _ _ _ hR
      · have hacc_m : im_e2e.bobAccepted = true := hacc_e.trans hacc
        unfold bhE2EStepLocalSm
        simp only [hClean_e2e, hd_opt, hime_opt, hgs_m, hacc_m, hd, bhIsBobRecvSMQuery, Bool.not_false,
          Bool.not_true, Bool.true_and, Bool.and_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, pure_bind]
        by_cases hh : bhHdrOfPreKeyMsg m = d.hdr
        · have hhb := beq_iff_eq.mpr hh
          have hhb_bi := beq_iff_eq.mpr (hh.trans hhdr.symm)
          have hp : bhPartneredInnerBytes true bi.meA.regId bi.hdr (wirePrekey :: m.bytes) = some m.inner := by
            unfold bhPartneredInnerBytes
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hd, hhb_bi]
          simp only [hhb, hacc, hp, Option.isNone_some, Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind]
          rw [cliRunStdSM_dlB_run]
          simp only [hacc, show bhAlignTransForBob true bi.meA.regId bi.hdr (wirePrekey :: m.bytes) gs_cli = { gs_cli with trans := bhAlignTransList m.inner (wirePrekey :: m.bytes) gs_cli.trans } by unfold bhAlignTransForBob; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hp]]
          have hib : inst.bobAccepted = true := h_acc ▸ hacc
          have hinst' :=
            (bhAdapterUpdateInstMeta_bob_eq_cli decT encT inst (wirePrekey :: m.bytes)
            (fun _ _ h => by rw [hib] at h; cases h)).trans (bhAdapterInstMeta_with_bobAccepted_self_cli inst hib)
          refine bob_dl_active_deliver_step run X W qep decT encT hRel hi_cli hi_e2e hi_mb hi_me hinst_ad
            hInstRel hgs_cli hgs_m hCorr hNC
            (wirePrekey :: m.bytes) m.inner (bhAlignTransList m.inner (wirePrekey :: m.bytes) gs_cli.trans)
              { gs_cli with trans := bhAlignTransList m.inner (wirePrekey :: m.bytes) gs_cli.trans } rfl
            (cliBobAdapterUpdate decT encT inst (wirePrekey :: m.bytes) σ_ad i) (fun _ =>
              im_e2e) (fun _ => by simp only [show σ_e2e.instMeta[i].bobAccepted = true from hacc_m, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]; rfl) (cliAdapterAlignTransList_find?_A h_tr (bhPartneredInnerBytes_wire_cli _ _ _ _ _ hp) hne) rfl rfl
            (fun _ _ _ =>
              ⟨rfl, by simp only [cliBobAdapterUpdate, ↓reduceIte, bhAdapterInstMeta_with_bobAccepted_self_cli inst hib]; exact congrArg some hinst', rfl, fun k hk => by simp only [cliBobAdapterUpdate, hk, ↓reduceIte], fun _ _ => rfl⟩)
            (fun r_m hmem hct rc => ?_)
          have hlenm := cliAdapterTrans_m_ct_len h_tr r_m hmem (by rw [hct]; exact hne)
          rw [hct] at hlenm
          have hm :=
            cliPqRecv_prekey_matched_spec hSpec bi (cliPqSigsOf st_cli bi) d.idA d.idB d.spkCoins
            (bhInstExtrasB inst) (gs_m.st .B) (qs_rem i) (wirePrekey :: m.bytes) m rc (h_actB hacc) hq_pos h_pB
            (h_epB1 hacc) (by rw [hInstRel.extrasB_eq, ← hhdr]; rfl) hidA_bi hremB hd hhb_bi hlenm.2
            (wirePrekey_len_le_stdinCap_of_inner_le hlenm.1)
          rw [h_stB1 hacc,
            show bhBinStateOfParty inst (gs_m.st .B) =
            binStateOfUnderExtras (fun _ => bhInstExtrasB inst) (gs_m.st .B) by simp [bhBinStateOfParty, h_pB]]
          exact ⟨hm.1, fun g' t idx pt h => let ⟨a, b, c, _, e⟩ := hm.2 g' t idx pt h; ⟨a, b, c, e⟩⟩
        · have hhb : (bhHdrOfPreKeyMsg m == d.hdr) = false := by simpa using hh
          have hp : bhPartneredInnerBytes true bi.meA.regId bi.hdr (wirePrekey :: m.bytes) = none := by
            unfold bhPartneredInnerBytes
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hd, hhdr ▸ hhb]
          simp only [hhb, hacc, hp, Option.isNone_none, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, pure_bind]
          exact cliAdapterStepCoupled_ret _ _ _ _ _ hR
  | none =>
    dsimp only
    rcases c with _ | ⟨t, body⟩
    · rw [hnoop fun inner hp => by have h1 := bhPartneredInnerBytes_wire_cli _ _ _ _ _ hp; rw [show bhWireInnerBytes [] = none from rfl] at h1; cases h1]
      exact hdummy [] (Or.inl rfl)
    · by_cases ht : t = wireWhisper
      · subst ht
        simp only [beq_self_eq_true, ↓reduceIte]
        have hw : bhWireInnerBytes (wireWhisper :: body) = some body := bhWireInnerBytes_wireWhisper_cons body
        cases hdb : bhDecodePreKeyMsgE body with
        | some mb =>
          dsimp only
          rw [hnoop fun inner hp =>
            Or.inr (by have h1 := bhPartneredInnerBytes_wire_cli _ _ _ _ _ hp; rw [hw] at h1; obtain rfl := Option.some.inj h1; rw [hdb]; rfl)]
          exact hdummy _ (Or.inr ⟨body, rfl⟩)
        | none =>
          dsimp only
          rcases body with _ | ⟨b0, bs⟩
          · rw [hnoop fun inner hp =>
              Or.inl (by have h1 := bhPartneredInnerBytes_wire_cli _ _ _ _ _ hp; rw [hw] at h1; exact (Option.some.inj h1).symm)]
            exact hdummy [] (Or.inl rfl)
          · dsimp only
            cases hacc : im.bobAccepted
            · have hp : bhPartneredInnerBytes false bi.meA.regId bi.hdr (wireWhisper :: b0 :: bs) =
                none := by unfold bhPartneredInnerBytes; rw [hd]; rfl
              have hacc_m : im_e2e.bobAccepted = false := hacc_e.trans hacc
              simp only [hp, Option.isNone_none, ↓reduceIte, StateT.run_pure]
              unfold bhE2EStepLocalSm
              simp only [hClean_e2e, hd_opt, hime_opt, hgs_m, hacc_m, hdb, bhIsBobRecvSMQuery, Bool.not_false,
                Bool.not_true, Bool.true_and, Bool.and_true, Bool.false_eq_true, ↓reduceIte, pure_bind,
                show bhE2EInstIkACorr σ_e2e d = false by simpa [hacc_m] using hNC_e2e]
              exact cliAdapterStepCoupled_ret _ _ _ _ _ hR
            · have hp : bhPartneredInnerBytes true bi.meA.regId bi.hdr (wireWhisper :: b0 :: bs) =
                some (b0 :: bs) := by unfold bhPartneredInnerBytes; rw [hd]; simp
              have hacc_m : im_e2e.bobAccepted = true := hacc_e.trans hacc
              simp only [hp, Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
              rw [cliRunStdSM_dlB_run]
              simp only [hacc, show bhAlignTransForBob true bi.meA.regId bi.hdr (wireWhisper :: b0 :: bs) gs_cli = { gs_cli with trans := bhAlignTransList (b0 :: bs) (wireWhisper :: b0 :: bs) gs_cli.trans } by unfold bhAlignTransForBob; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hp]]
              unfold bhE2EStepLocalSm
              simp only [hClean_e2e, hd_opt, hime_opt, hgs_m, hacc_m, hdb, bhIsBobRecvSMQuery, Bool.not_false,
                Bool.not_true, Bool.true_and, Bool.and_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
                pure_bind, bind_assoc]
              have hib : inst.bobAccepted = true := h_acc ▸ hacc
              refine bob_dl_active_deliver_step run X W qep decT encT hRel hi_cli hi_e2e hi_mb hi_me hinst_ad
                hInstRel hgs_cli hgs_m hCorr hNC
                (wireWhisper :: b0 :: bs) (b0 :: bs)
                  (bhAlignTransList (b0 :: bs) (wireWhisper :: b0 :: bs) gs_cli.trans)
                  { gs_cli with trans := bhAlignTransList (b0 :: bs) (wireWhisper :: b0 :: bs) gs_cli.trans }
                  rfl (fun _ => σ_ad)
                (fun _ =>
                  im_e2e) (fun _ => by simp only [show σ_e2e.instMeta[i].bobAccepted = true from hacc_m, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]; rfl)
                (cliAdapterAlignTransList_find?_A h_tr hw (List.cons_ne_nil _ _)) rfl rfl
                (fun _ _ _ =>
                  ⟨rfl, by rw [bhAdapterInstMeta_with_bobAccepted_self_cli inst hib]; exact hinst_ad, rfl, fun _ _ => rfl, fun _ _ => rfl⟩)
                (fun r_m hmem hct rc => ?_)
              have hlenm := cliAdapterTrans_m_ct_len h_tr r_m hmem (by rw [hct]; exact List.cons_ne_nil _ _)
              rw [hct] at hlenm
              have hwsp :=
                cliPqRecv_whisper_spec hSpec bi (cliPqSigsOf st_cli bi) d.idA d.idB d.spkCoins (bhInstExtrasB inst)
                (gs_m.st .B) (qs_rem i) (b0 :: bs) rc
                (h_actB hacc) hq_pos h_pB (h_epB1 hacc) hidA_bi hremB
                  (by simp only [List.length_cons] at hlenm ⊢; omega)
                  (by unfold stdinCapBytes; simp only [List.length_cons] at hlenm ⊢; omega)
              rw [h_stB1 hacc,
                show bhBinStateOfParty inst (gs_m.st .B) =
                binStateOfUnderExtras (fun _ => bhInstExtrasB inst) (gs_m.st .B) by simp [bhBinStateOfParty, h_pB]]
              exact ⟨hwsp.1, fun g' t idx pt h => let ⟨a, b, c, _, e⟩ := hwsp.2 g' t idx pt h; ⟨a, b, c, e⟩⟩
      · have htb : (t == wireWhisper) = false := by simpa using ht
        simp only [htb, Bool.false_eq_true, ↓reduceIte]
        rw [hnoop fun inner hp => by have h1 := bhPartneredInnerBytes_wire_cli _ _ _ _ _ hp; unfold bhWireInnerBytes at h1; simp [hd, htb] at h1]
        exact hdummy _ (Or.inr ⟨t :: body, rfl⟩)

/-- Bob's deliver (`dl_B`) SM step coupling outside `cliClause2BadKemBool`. -/
theorem cliDrvSM_bob_dl_coupled {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    (run : CliRun) (X : UnreachedPqxdhPrimitives) (W : PEParams)
    (hSpec : CliSpecPqxdh run X W)
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
    (qep : ℕ) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (ext : QueryImpl (cliGameSmSpec ℓ (BitVec 512)) (BHDrvM S ℓ))
    {b : Bool} {qStart : ℕ} {qs_rem : ℕ → ℕ}
    {st_cli : SignalPqxdh.KeyIndState S} {ds_cli : ModelDriverState S ℓ}
    {σ_ad : CliAdapterState S} {σ_e2e : BHE2EDrvState S ℓ}
    (hRel : CliAdapterDrvRel S ℓ X W b qStart qs_rem st_cli ds_cli σ_ad σ_e2e)
    (hRem : CliE2ERemoteIdInv σ_e2e)
    (hGood : cliClause2BadKemBool S (modelPrims X W) st_cli ds_cli = false)
    (i : ℕ) (c : Bytes)
    (hq_pos : i < ds_cli.bhInsts.length → 0 < qs_rem i) :
    cliAdapterStepCoupled X W b qStart (fun k => if k = i then qs_rem k - 1 else qs_rem k)
      (((cliDrvSM S ℓ run W qep decT encT ext
          ⟨i, .inl (.inl (.inr (.B, c)))⟩).run ds_cli).run st_cli)
      (((cliComposedAdapterImplWith (modelPrims X W) ki W.C W.Q.K qep decT encT
          (.inr ⟨i, .inl (.inl (.inr (.B, c)))⟩)).run σ_ad).run σ_e2e) := by
  cases hClean : bhDrvInstClean ds_cli i
  · exact cliDrvSM_bob_early_exit_coupled run X W ki qep decT encT ext hRel i false c (Or.inl hClean)
  · by_cases hi_cli : i < ds_cli.bhInsts.length
    · have hi_mb : i < ds_cli.instMeta.length := hRel.meta_cli_len_eq.symm ▸ hi_cli
      cases hNC : (!(ds_cli.instMeta[i]'hi_mb).bobAccepted && bhInstIkACorrupted ds_cli (ds_cli.bhInsts[i]'hi_cli))
      · exact cliDrvSM_bob_dl_active run X W hSpec ki qep decT encT ext hRel hRem hGood i c hClean hi_cli hNC
          (hq_pos hi_cli)
      · exact cliDrvSM_bob_early_exit_coupled run X W ki qep decT encT ext hRel i false c (Or.inr (Or.inr ⟨hi_cli,
          hi_mb, hNC⟩))
    · exact cliDrvSM_bob_early_exit_coupled run X W ki qep decT encT ext hRel i false c
        (Or.inr (Or.inl (Nat.le_of_not_lt hi_cli)))

private theorem cli_ijB_malformed_deq {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    (run : CliRun) (W : PEParams) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (ext : QueryImpl (cliGameSmSpec ℓ (BitVec 512)) (BHDrvM S ℓ))
    (st_cli : SignalPqxdh.KeyIndState S) (ds_cli : ModelDriverState S ℓ) (i : ℕ)
    (bi : ModelDriverInstance S ℓ) (im : ModelDriverInstanceMeta S)
    (gs_cli : SM.GameState BinState (Plain ℓ) Bytes) (c : Bytes)
    (hClean : bhDrvInstClean ds_cli i = true) (hbi_opt : ds_cli.bhInsts[i]? = some bi)
    (him_opt : ds_cli.instMeta[i]? = some im) (hgs_cli : bi.gs = some gs_cli)
    (hNC : (!im.bobAccepted && bhInstIkACorrupted ds_cli bi) = false)
    (hds_same : { ds_cli with bhInsts := ds_cli.bhInsts.set i { bi with gs := some gs_cli },
                              instMeta := ds_cli.instMeta.set i im } = ds_cli)
    (hmal : bhMalformedPreKeyForBob im.bobAccepted bi.hdr c = true)
    (hrcv : ∀ rc, (cliPqScheme run W ℓ bi (cliPqSigsOf st_cli bi) bi.stA0 bi.stB0).receive
        (gs_cli.st .B) c rc = none) :
    CryptoGames.Lazy.DEq
      (((cliDrvSM S ℓ run W qep decT encT ext ⟨i, .inl (.inr (.B, c))⟩).run ds_cli).run st_cli)
      (pure ((none, ds_cli), st_cli)) := by
  have hnc_full : (!im.bobAccepted && bhIsBobRecvSMQuery (.inl (.inr (.B, c)) :
      (cliGameSmSpec ℓ (BitVec 512)).Domain) && bhInstIkACorrupted ds_cli bi) = false := by
    simpa [bhIsBobRecvSMQuery] using hNC
  dsimp only [cliDrvSM, cliStepLocalSM, cliRunStdSM]
  simp only [StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_pure,
    stateT_lift_run_cli, pure_bind, bind_assoc,
    hClean, hbi_opt, him_opt, hgs_cli, hnc_full, hmal, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte, liftM, monadLift, MonadLift.monadLift]
  rw [cliOracleImplR_inject_run]
  split_ifs
  · simp only [pure_bind, bhMetaAfterSM, bhIsBobAcceptSMResp, Bool.and_false,
      Bool.false_eq_true, ↓reduceIte, hds_same]
    exact CryptoGames.Lazy.DEq.refl _
  · simp only [bind_assoc, pure_bind]
    have hconst : ∀ (f : BitVec 256 → ProbComp ((Option (SM.RecvResult (Plain ℓ)) × ModelDriverState S ℓ) ×
          SignalPqxdh.KeyIndState S)),
        (∀ rc, f rc = (pure ((none, ds_cli), st_cli) : ProbComp _)) →
        CryptoGames.Lazy.DEq (($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= f)
          (pure ((none, ds_cli), st_cli) : ProbComp _) := by
      intro f hf
      rw [show f = fun _ => (pure ((none, ds_cli), st_cli) : ProbComp _) from funext hf]
      exact CryptoGames.Lazy.DEq.bind_const _ _
    refine hconst _ fun rc => ?_
    simp only [BhAdapterIjHelpersV1.injectPost, hrcv rc, bhMetaAfterSM, bhIsBobAcceptSMResp,
      Bool.and_false, Bool.false_eq_true, ↓reduceIte, hds_same]

private theorem cliPqReceive_B_malformed_pre {S : SignalPqxdh.Setup} {ℓ : ℕ}
    {run : CliRun} {X : UnreachedPqxdhPrimitives} {W : PEParams}
    (hSpec : CliSpecPqxdh run X W)
    (bi : ModelDriverInstance S ℓ)
    (sigs : List.Vector (BitVec 8) 64 × List.Vector (BitVec 8) 64)
    (sB : BinState) (c : Bytes) (rc : BitVec 256)
    (hsB : sB = { party := .B, bytes := [], epochs := { epoch := 0, chains := [] } })
    (hmal : bhMalformedPreKeyForBob false bi.hdr c = true) :
    cliPqReceive run W ℓ bi sigs sB c rc = none := by
  subst hsB
  unfold cliPqReceive
  by_cases hlen : cliPqLenOk c = true
  · simp only [hlen, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hc32 : c.length < 2 ^ 32 := by
      unfold cliPqLenOk shortCiphertext at hlen
      exact of_decide_eq_true (Bool.and_eq_true_iff.mp hlen).1
    have hdec := bhMalformedPreKeyForBob_imp_decode_none hmal
    rw [hdec]
    simp only [List.isEmpty_nil, Bool.not_true, hmal, ↓reduceIte]
    set d0 := cliPqxdhDirBobBeforeAccept bi sigs
    have hwf0 : PqxdhPartyInSpecDomain W d0 := wfPq_cliPqDirB0 W bi sigs
    obtain ⟨body, hc_eq, hrej⟩ := pksmRejectedAt_of_bhMalformedPreKeyForBob (st := d0) hmal
      (fun _ => rfl) (fun h => by cases h)
    have hbody : body.length < 2 ^ 32 := by rw [hc_eq] at hc32; simp at hc32; omega
    have hrun := (hSpec d0 hwf0).2.2.2.2.2 body rc hbody hrej
    have hinp : cliPqInputs W (cliPqDirOf bi sigs
        { party := .B, bytes := [], epochs := { epoch := 0, chains := [] } }) []
        (.recv (partyAddress Party.B.other)) [] (HMAC.keyToBytes32 rc) c =
        pqRecvInputs W d0 (wirePrekey :: body) rc := by
      have h1 := cliPqInputs_recv_eq_cliPqRecvInputsFromFiles W d0 d0 [] c rc rfl
        (cliPqDirRawSpec_nil_eq_encodeDir W d0)
      simpa [cliPqDirOf, cliPqRecvInputsFromFiles, cliPqRawInputs, pqRecvInputs, pqInputs, d0,
        cliPqxdhDirBobBeforeAccept, hc_eq] using h1
    unfold cliPqRecv
    dsimp only
    rw [hinp, hrun]
    split_ifs <;> rfl
  · simp [hlen]

private theorem cliPqReceive_B_malformed_post {S : SignalPqxdh.Setup} {ℓ : ℕ}
    {run : CliRun} {X : UnreachedPqxdhPrimitives} {W : PEParams}
    (hSpec : CliSpecPqxdh run X W)
    (bi : ModelDriverInstance S ℓ)
    (sigs : List.Vector (BitVec 8) 64 × List.Vector (BitVec 8) 64)
    (x : RecordExtras) (g : GhostState Bytes) (q_rem : ℕ) (c : Bytes) (rc : BitVec 256)
    (hact : CliPartyActiveInv W (cliPqxdhDirBobAfterAccept bi sigs) x g q_rem)
    (hp : g.party = .B)
    (hx : x.aliceBaseKey = djbKey (u8Vec 32 bi.hdr.ekAPk))
    (hmal : bhMalformedPreKeyForBob true bi.hdr c = true) :
    cliPqReceive run W ℓ bi sigs (binStateOfUnderExtras (fun _ => x) g) c rc = none := by
  set sB := binStateOfUnderExtras (fun _ => x) g
  unfold cliPqReceive
  by_cases hlen : cliPqLenOk c = true
  · simp only [hlen, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hc32 : c.length < 2 ^ 32 := by
      unfold cliPqLenOk shortCiphertext at hlen
      exact of_decide_eq_true (Bool.and_eq_true_iff.mp hlen).1
    have hdec := bhMalformedPreKeyForBob_imp_decode_none hmal
    have hsB_party : sB.party = .B := hp
    have hsB_empty : sB.bytes.isEmpty = false := encodeRecordX_isEmpty_eq_false (fun _ => x) g
    rw [hsB_party]
    dsimp only
    rw [hdec]
    simp only [hsB_empty, Bool.not_false, hmal, ↓reduceIte]
    set d1 := cliPqxdhDirBobAfterAccept bi sigs
    set st : PqParty := { d1 with session := some (x, g) }
    have hb1_p := cliPqDirB1_props bi sigs
    obtain ⟨body, hc_eq, hrej⟩ := pksmRejectedAt_of_bhMalformedPreKeyForBob (st := st) hmal
      (fun h => by cases h) (fun _ x0 g0 hsess => by
        rcases Option.some.inj hsess with ⟨rfl, rfl⟩
        obtain ⟨⟨g₀, hR₀, _, hsess₀⟩, _, _⟩ := hact.1.1 x g rfl
        exact ⟨hx, by rw [← hsess₀]; exact (reachPq_invCli hR₀).sessionVersion_eq⟩)
    have hbody : body.length < 2 ^ 32 := by rw [hc_eq] at hc32; simp at hc32; omega
    have hrun := (hSpec st hact.1).2.2.2.2.2 body rc hbody hrej
    have hinp : cliPqInputs W (cliPqDirOf bi sigs sB) sB.bytes
        (.recv (partyAddress sB.party.other)) [] (HMAC.keyToBytes32 rc) c =
        pqRecvInputs W st (wirePrekey :: body) rc := by
      have hd_of : cliPqDirOf bi sigs sB = d1 := by simp [cliPqDirOf, hsB_party, hsB_empty, d1]
      have h1 := cliPqInputs_recv_eq_cliPqRecvInputsFromFiles W d1 st sB.bytes c rc rfl
        (cliPqDirRawSpec_encodeRecordX_eq_encodeDir W d1 x g)
      rw [hd_of, hsB_party]
      have hpB : d1.party = .B := hb1_p.1
      rw [← hpB, h1]
      simp [cliPqRecvInputsFromFiles, cliPqRawInputs, pqRecvInputs, pqInputs, st, hc_eq]
    unfold cliPqRecv
    dsimp only
    rw [hinp, hrun]
    split_ifs <;> rfl
  · simp [hlen]

private theorem cli_ijB_run_eq {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    (run : CliRun) (W : PEParams) (qep : ℕ) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (ext : QueryImpl (cliGameSmSpec ℓ (BitVec 512)) (BHDrvM S ℓ))
    (st_cli : SignalPqxdh.KeyIndState S) (ds_cli : ModelDriverState S ℓ) (i : ℕ)
    (bi : ModelDriverInstance S ℓ) (im : ModelDriverInstanceMeta S) (gs_cli : SM.GameState BinState (Plain ℓ) Bytes)
    (hClean : bhDrvInstClean ds_cli i = true) (hbi_opt : ds_cli.bhInsts[i]? = some bi)
    (him_opt : ds_cli.instMeta[i]? = some im) (hgs_cli : bi.gs = some gs_cli)
    (hacc : im.bobAccepted = true) (c : Bytes)
    (hmal : bhMalformedPreKeyForBob true bi.hdr c = false) :
    (((cliDrvSM S ℓ run W qep decT encT ext ⟨i, .inl (.inr (.B, c))⟩).run ds_cli).run st_cli) =
      if (bhPartneredInnerBytes true bi.meA.regId bi.hdr
        c).isNone || bhPartneredInTransitA true bi.meA.regId bi.hdr c gs_cli then pure ((none, ds_cli), st_cli)
      else (SM.oracleImplR (cliPqScheme run W ℓ bi (cliPqSigsOf st_cli bi) bi.stA0 bi.stB0) (2 +
        1) qep (bhConfigSpkS decT encT) (.inl (.inr (.B, c)))).run gs_cli >>= fun x =>
          pure ((x.1,
            { ds_cli with bhInsts := ds_cli.bhInsts.set i { bi with gs := some x.2 }, instMeta := ds_cli.instMeta.set i im }), st_cli) := by
  dsimp [cliDrvSM, cliStepLocalSM, cliRunStdSM]
  simp only [StateT.run_bind, StateT.run_get, pure_bind, hClean, hbi_opt, him_opt, hgs_cli, hacc,
    hmal, bhIsBobRecvSMQuery, Bool.not_true, Bool.false_eq_true, Bool.and_false, Bool.false_and,
    ↓reduceIte]
  split_ifs
  · simp only [StateT.run_pure]
  · simp only [StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_pure, StateT.run_monadLift,
      monadLift_self, stateT_lift_run_cli, pure_bind, bind_assoc, map_eq_bind_pure_comp, Function.comp_def,
      bhIsBobAcceptSMResp, bhMetaAfterSM, hacc, Bool.not_true, Bool.false_and, Bool.and_false, Bool.false_eq_true,
      ↓reduceIte, liftM, monadLift, MonadLift.monadLift]

set_option maxHeartbeats 400000 in
open CryptoVerification.E2E.BhAdapterIjHelpersV1 in
private theorem cliDrvSM_bob_ij_active {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    (run : CliRun) (X : UnreachedPqxdhPrimitives) (W : PEParams) (hSpec : CliSpecPqxdh run X W)
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
    (qep : ℕ) (decT : PublicKey → Option Pt) (encT : Pt →
      PublicKey) (ext : QueryImpl (cliGameSmSpec ℓ (BitVec 512)) (BHDrvM S ℓ))
    {b : Bool} {qStart : ℕ} {qs_rem : ℕ → ℕ}
    {st_cli : SignalPqxdh.KeyIndState S} {ds_cli : ModelDriverState S ℓ} {σ_ad : CliAdapterState S}
      {σ_e2e : BHE2EDrvState S ℓ}
    (hRel : CliAdapterDrvRel S ℓ X W b qStart qs_rem st_cli ds_cli σ_ad σ_e2e)
    (hRem : CliE2ERemoteIdInv σ_e2e) (i : ℕ) (c : Bytes) (hClean : bhDrvInstClean ds_cli i = true) (hi_cli : i <
      ds_cli.bhInsts.length)
    (hNC : (!(ds_cli.instMeta[i]'(hRel.meta_cli_len_eq.symm ▸ hi_cli)).bobAccepted && bhInstIkACorrupted ds_cli
      ds_cli.bhInsts[i]) = false)
    (hq_pos : 0 < qs_rem i) :
    cliAdapterStepCoupled X W b qStart (fun k => if k = i then qs_rem k - 1 else qs_rem k)
      (((cliDrvSM S ℓ run W qep decT encT ext ⟨i, .inl (.inr (.B, c))⟩).run ds_cli).run st_cli)
      (((cliComposedAdapterImplWith (modelPrims X W) ki W.C W.Q.K qep decT encT (.inr ⟨i, .inl (.inr (.B,
        c))⟩)).run σ_ad).run σ_e2e) := by
  have hi_e2e : i < σ_e2e.insts.length := hRel.insts_len_eq ▸ hi_cli
  have hi_mb : i < ds_cli.instMeta.length := hRel.meta_cli_len_eq.symm ▸ hi_cli
  have hi_me : i < σ_e2e.instMeta.length := hRel.meta_e2e_len_eq.symm ▸ hi_e2e
  have hCorr := bhDrvInstClean_imp_ikACorrAtAccept_false hClean hi_cli hi_mb
  obtain ⟨inst, hinst_ad, hInstRel⟩ := hRel.insts_rel i hi_cli hi_e2e hi_mb hi_me
  have hNC_e2e : (!σ_e2e.instMeta[i].bobAccepted && bhE2EInstIkACorr σ_e2e σ_e2e.insts[i]) = false := by
    rw [← hInstRel.im_eq, ← bhInstIkACorrupted_eq_bhE2EInstIkACorr_of_cliRel hRel hInstRel]
    exact hNC
  set bi := ds_cli.bhInsts[i]; set d := σ_e2e.insts[i]; set im := ds_cli.instMeta[i]; set im_e2e := σ_e2e.instMeta[i]
  have hbi_opt : ds_cli.bhInsts[i]? = some bi := List.getElem?_eq_getElem hi_cli
  have hd_opt : σ_e2e.insts[i]? = some d := List.getElem?_eq_getElem hi_e2e
  have him_opt : ds_cli.instMeta[i]? = some im := List.getElem?_eq_getElem hi_mb
  have hime_opt : σ_e2e.instMeta[i]? = some im_e2e := List.getElem?_eq_getElem hi_me
  have hClean_e2e : bhE2EDrvInstClean σ_e2e i = true :=
    (bhDrvInstClean_eq_bhE2EDrvInstClean_of_cliRel hRel i).symm.trans hClean
  have hacc_e : im_e2e.bobAccepted = im.bobAccepted := by rw [hInstRel.im_eq]
  have hgs := hInstRel.gs_rel
  cases hgs_cli : bi.gs with
  | none =>
    rw [hgs_cli] at hgs
    exact False.elim hgs
  | some gs_cli =>
  cases hgs_m : d.gs with
  | none =>
    rw [hgs_cli, hgs_m] at hgs
    exact False.elim hgs
  | some gs_m =>
  have hremB := (hRem d (List.getElem_mem hi_e2e) gs_m hgs_m).2
  rw [hgs_cli, hgs_m] at hgs
  rcases hgs with ⟨_, hrest⟩
  simp only [hCorr, Bool.false_eq_true, ↓reduceIte] at hrest
  rcases hrest with ⟨h_acc, h_win, h_ep, _, _, _, h_comp, h_tL, _, _, h_tr, _, _, _, _, _, _, _, _, _, h_epB1,
    _, h_stB0, h_stB1, _, h_pB, _, h_actB⟩
  have hR := cliAdapterDrvRel_mono_qs_rem (qs₁ := fun k => if k =
    i then qs_rem k - 1 else qs_rem k) (fun k => by split_ifs <;> omega) hRel
  have hds_same : { ds_cli with bhInsts := ds_cli.bhInsts.set i { bi with gs := some gs_cli }, instMeta := ds_cli.instMeta.set i im } = ds_cli :=
    bhDrvState_set_same_gs_cli ds_cli i hi_cli hi_mb gs_cli hgs_cli
  have he2e_same : { σ_e2e with insts := σ_e2e.insts.set i { d with gs := some gs_m }, instMeta := σ_e2e.instMeta.set i im_e2e } = σ_e2e :=
    bhE2EDrvState_set_same_gs_cli σ_e2e i hi_e2e hi_me gs_m hgs_m
  cases hacc : im.bobAccepted
  · have hacc_m : im_e2e.bobAccepted = false := hacc_e.trans hacc
    have hikcli : bhInstIkACorrupted ds_cli bi = false := by simpa [hacc] using hNC
    have hik : bhE2EInstIkACorr σ_e2e d = false := by simpa [hacc_m] using hNC_e2e
    have h_ad : (((cliComposedAdapterImplWith (modelPrims X W) ki W.C W.Q.K qep decT encT (.inr ⟨i, .inl (.inr (.B,
      c))⟩)).run σ_ad).run σ_e2e) = pure ((none, σ_ad), σ_e2e) :=
      cliComposedAdapterImplWith_bob_of_stepLocalSm_none
        (modelPrims X W) ki W.C W.Q.K qep decT encT i true c σ_ad σ_e2e σ_e2e
        (fun sq hsq => by
          obtain ⟨c', rfl⟩ := hsq
          unfold bhE2EStepLocalSm; simp only [hClean_e2e, hd_opt, hime_opt, hgs_m, hacc_m, hik, bhIsBobRecvSMQuery, Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.and_false, Bool.false_and, Bool.and_true, ↓reduceIte])
        (Or.inl rfl)
    rw [h_ad]
    by_cases hmal : bhMalformedPreKeyForBob false bi.hdr c = true
    · have hrcv : ∀ rc, (cliPqScheme run W ℓ bi (cliPqSigsOf st_cli bi) bi.stA0 bi.stB0).receive
          (gs_cli.st .B) c rc = none := fun rc =>
        cliPqReceive_B_malformed_pre hSpec bi (cliPqSigsOf st_cli bi) (gs_cli.st .B) c rc
          ((h_stB0 (by simp [hacc])).trans hInstRel.stB0_empty) hmal
      exact cliAdapterStepCoupled_of_deq (cliAdapterStepCoupled_ret _ _ _ _ _ hR)
        (cli_ijB_malformed_deq run W qep decT encT ext st_cli ds_cli i bi im gs_cli c
          hClean hbi_opt him_opt hgs_cli hNC hds_same (hacc.symm ▸ hmal) hrcv)
        (CryptoGames.Lazy.DEq.refl _)
    · have hmal_f : bhMalformedPreKeyForBob false bi.hdr c = false := Bool.eq_false_iff.mpr hmal
      have h_cli : (((cliDrvSM S ℓ run W qep decT encT ext ⟨i, .inl (.inr (.B,
        c))⟩).run ds_cli).run st_cli) = pure ((none, ds_cli), st_cli) := by
        dsimp [cliDrvSM, cliStepLocalSM]
        simp only [StateT.run_bind, StateT.run_get, pure_bind, hClean, hbi_opt, him_opt, hgs_cli, hacc, hikcli,
          hmal_f, bhIsBobRecvSMQuery, Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.and_false, Bool.and_true,
          Bool.false_and, ↓reduceIte, StateT.run_pure]
      rw [h_cli]
      exact cliAdapterStepCoupled_ret _ _ _ _ _ hR
  · have hacc_m : im_e2e.bobAccepted = true := hacc_e.trans hacc
    have hib : inst.bobAccepted = true := h_acc ▸ hacc
    have hhdr := hInstRel.hdr_eq.1
    have hihdr := hInstRel.hdr_eq.2
    have hidA_bi : d.idA = bhIdKeyOf bi.hdr.ikAPk := by rw [hInstRel.idB_eq.2.1, hhdr]
    have hbinB : gs_cli.st .B = binStateOfUnderExtras (fun _ => bhInstExtrasB inst) (gs_m.st .B) := by
      rw [h_stB1 hacc]
      simp only [bhBinStateOfParty, h_pB]
    have hsafe : gs_cli.safeInj (2 + 1) = gs_m.safeInj (2 + 1) := by
      simp only [SM.GameState.safeInj, h_tL, h_ep]
    have hspecW := fun (body' : Bytes) (rc : BitVec 256) (hc32 : (wireWhisper :: body').length <
      2 ^ 32) (hcap : (wireWhisper :: body').length ≤ stdinCapBytes) =>
      hbinB.symm ▸ cliPqRecv_whisper_spec hSpec bi (cliPqSigsOf st_cli bi) d.idA d.idB d.spkCoins
        (bhInstExtrasB inst) (gs_m.st .B) (qs_rem i) body' rc (h_actB hacc) hq_pos h_pB
        (h_epB1 hacc) hidA_bi hremB hc32 hcap
    have hspecP := fun (c' : Bytes) (m : PreKeyMessageFields) (rc : BitVec 256) (hdc : bhDecodePreKeyMsgE c' =
      some m) (hh : bhHdrOfPreKeyMsg m = d.hdr) (hlen : m.inner.length + 2048 < 2 ^ 32) (hcap : c'.length ≤
      stdinCapBytes) =>
      hbinB.symm ▸ cliPqRecv_prekey_matched_spec hSpec bi (cliPqSigsOf st_cli bi) d.idA d.idB d.spkCoins
        (bhInstExtrasB inst) (gs_m.st .B) (qs_rem i) c' m rc (h_actB hacc) hq_pos h_pB (h_epB1 hacc)
        (by rw [hInstRel.extrasB_eq, ← hhdr]; rfl) hidA_bi hremB hdc (beq_iff_eq.mpr (hh.trans hhdr.symm)) hlen hcap
    have hcli_noop : ∀ c_cli : Bytes, (bhConfigSpkS (Msg := Plain ℓ) decT encT).injOK c_cli = false →
        ((SM.oracleImplR (cliPqScheme run W ℓ bi (cliPqSigsOf st_cli bi) bi.stA0 bi.stB0) (2 +
          1) qep (bhConfigSpkS decT encT) (.inl (.inr (.B, c_cli)))).run gs_cli >>= fun x =>
          pure ((x.1,
            { ds_cli with bhInsts := ds_cli.bhInsts.set i { bi with gs := some x.2 }, instMeta := ds_cli.instMeta.set i im }), st_cli)) = pure ((none, ds_cli), st_cli) :=
      fun _ hinj => by
        rw [cliOracleImplR_inject_run]
        simp only [hinj, Bool.not_false, Bool.or_true, ↓reduceIte, pure_bind, hds_same]
    have hdummy : ∀ c', (c' = [] ∨ ∃ body, c' = wireWhisper :: body) →
        cliAdapterStepCoupled X W b qStart (fun k => if k =
          i then qs_rem k - 1 else qs_rem k) (pure (((none : Option (SM.RecvResult (Plain ℓ))), ds_cli), st_cli))
          (bhE2EStepLocalSm W.C W.Q.K qep decT encT σ_e2e i (.inl (.inr (.B,
            c'))) >>= fun (x : BHE2ESmResp ℓ × BHE2EDrvState S ℓ) => pure (((none : Option (SM.RecvResult (Plain ℓ))),
            σ_ad), x.2)) :=
      fun c' hc' => cliAdapterStepCoupled_discard none st_cli ds_cli σ_ad σ_e2e _ (fun (x : BHE2ESmResp ℓ ×
        BHE2EDrvState S ℓ) =>
        x.2) (bhE2EStepLocalSm_inject_B_noop_cli W.C W.Q.K qep decT encT σ_e2e i hi_e2e hi_me gs_m hgs_m hNC_e2e
        c' hc') hR
    have hmodel_dead : ∀ c_m : Bytes, (gs_m.inTransit Party.B.other c_m).isSome = true →
        cliAdapterStepCoupled X W b qStart (fun k => if k =
          i then qs_rem k - 1 else qs_rem k) (pure (((none : Option (SM.RecvResult (Plain ℓ))), ds_cli), st_cli))
          ((SM.oracleImplR (sessionSchemeFixedSpk (paramsIdsWithSpqr W.C
            (spqrV1SessionUniformCoins W.C.F W.Q.K) d.idA d.idB) ℓ d.spkCoins) (2 +
            1) qep (configRefuseEarlyBobCorr decT encT) (.inl (.inr (.B, c_m)))).run gs_m >>= fun x =>
            pure ((x.1, σ_ad),
              { σ_e2e with insts := σ_e2e.insts.set i { d with gs := some x.2 }, instMeta := σ_e2e.instMeta.set i im_e2e })) :=
      fun _ hin => by
        rw [cliOracleImplR_inject_run]
        simp only [hin, Bool.or_true, Bool.true_or, ↓reduceIte, pure_bind, he2e_same]
        exact cliAdapterStepCoupled_ret _ _ _ _ _ hR
    have hreal : ∀ (c_cli c_m : Bytes),
        ((gs_cli.win || (gs_cli.inTransit Party.B.other c_cli).isSome || !(gs_cli.safeInj (2 +
          1)) || !((bhConfigSpkS (Msg := Plain ℓ) decT encT).injOK c_cli)) =
          (gs_m.win || (gs_m.inTransit Party.B.other c_m).isSome || !(gs_m.safeInj (2 +
            1)) || !((configRefuseEarlyBobCorr (St := GhostState Bytes) (Msg := Plain ℓ) decT encT).injOK c_m))) →
        (∀ rc, (cliPqScheme run W ℓ bi (cliPqSigsOf st_cli bi) bi.stA0 bi.stB0).receive (gs_cli.st .B) c_cli rc =
            ((sessionSchemeFixedSpk (paramsIdsWithSpqr W.C
              (spqrV1SessionUniformCoins W.C.F W.Q.K) d.idA d.idB) ℓ d.spkCoins).receive (gs_m.st .B) c_m rc).map
              (fun (g', t, idx, pt) => (binStateOfUnderExtras (fun _ => bhInstExtrasB inst) g', t, idx, pt)) ∧
          (∀ g' t idx pt,
            (sessionSchemeFixedSpk (paramsIdsWithSpqr W.C
            (spqrV1SessionUniformCoins W.C.F W.Q.K) d.idA d.idB) ℓ d.spkCoins).receive (gs_m.st .B) c_m rc = some (g',
            t, idx, pt) →
            g'.party = .B ∧ 0 < g'.epoch ∧ g'.session.pendingPreKey = false ∧ g'.session.remoteIdentity = some d.idA ∧
            CliPartyActiveInv W (cliPqxdhDirBobAfterAccept bi (cliPqSigsOf st_cli bi)) (bhInstExtrasB inst) g'
              (qs_rem i - 1))) →
        cliAdapterStepCoupled X W b qStart (fun k => if k = i then qs_rem k - 1 else qs_rem k)
          ((SM.oracleImplR (cliPqScheme run W ℓ bi (cliPqSigsOf st_cli bi) bi.stA0 bi.stB0) (2 +
            1) qep (bhConfigSpkS decT encT) (.inl (.inr (.B, c_cli)))).run gs_cli >>= fun x =>
            pure ((x.1,
              { ds_cli with bhInsts := ds_cli.bhInsts.set i { bi with gs := some x.2 }, instMeta := ds_cli.instMeta.set i im }), st_cli))
          ((SM.oracleImplR (sessionSchemeFixedSpk (paramsIdsWithSpqr W.C
            (spqrV1SessionUniformCoins W.C.F W.Q.K) d.idA d.idB) ℓ d.spkCoins) (2 +
            1) qep (configRefuseEarlyBobCorr decT encT) (.inl (.inr (.B, c_m)))).run gs_m >>= fun x =>
            pure ((x.1, σ_ad),
              { σ_e2e with insts := σ_e2e.insts.set i { d with gs := some x.2 }, instMeta := σ_e2e.instMeta.set i im_e2e })) := fun c_cli c_m hcond hrcv => by
      refine cliAdapterStepCoupled_deliver _ _ _ _ gs_cli gs_m
        (fun rc => injectPost (cliPqScheme run W ℓ bi (cliPqSigsOf st_cli bi) bi.stA0 bi.stB0) (2 +
          1) qep (bhConfigSpkS decT encT) gs_cli .B c_cli rc)
        (fun rc => injectPost (sessionSchemeFixedSpk (paramsIdsWithSpqr W.C
          (spqrV1SessionUniformCoins W.C.F W.Q.K) d.idA d.idB) ℓ d.spkCoins) (2 +
          1) qep (configRefuseEarlyBobCorr decT encT) gs_m .B c_m rc)
        (cliOracleImplR_inject_run _ _ _ _ _ _ _) (cliOracleImplR_inject_run _ _ _ _ _ _ _) hcond _ _
        (fun _ => ⟨rfl, by dsimp only; rw [hds_same, he2e_same]; exact hR⟩) (fun _ rc => ?_)
      obtain ⟨hrcv_eq, hpost⟩ := hrcv rc
      rcases hrm : (sessionSchemeFixedSpk (paramsIdsWithSpqr W.C
        (spqrV1SessionUniformCoins W.C.F W.Q.K) d.idA d.idB) ℓ d.spkCoins).receive
        (gs_m.st .B) c_m rc with _ | ⟨g', t', i', m'⟩
      · dsimp only [injectPost]
        rw [show (cliPqScheme run W ℓ bi (cliPqSigsOf st_cli bi) bi.stA0 bi.stB0).receive (gs_cli.st .B) c_cli rc = none by rw [hrcv_eq, hrm]; rfl, hrm]
        exact ⟨rfl, by dsimp only; rw [hds_same, he2e_same]; exact hR⟩
      · have hrb : (cliPqScheme run W ℓ bi (cliPqSigsOf st_cli bi) bi.stA0 bi.stB0).receive (gs_cli.st .B) c_cli rc =
          some (binStateOfUnderExtras (fun _ => bhInstExtrasB inst) g', t', i', m') := by rw [hrcv_eq, hrm]; rfl
        have htriv : gs_cli.trivial (2 + 1) ⟨Party.B.other, t', i'⟩ = gs_m.trivial (2 + 1) ⟨Party.B.other, t', i'⟩ := by
          simp only [SM.GameState.trivial, h_comp, h_tL, cliAdapterTrans_any_pos h_tr (fun p => p == ⟨Party.B.other,
            t', i'⟩)]
        have hbase : (bhConfigSpkS (Msg := Plain ℓ) decT encT).base.injectFull t' =
            (configRefuseEarlyBobCorr (St := GhostState Bytes) (Msg := Plain ℓ) decT encT).base.injectFull t' := rfl
        dsimp only [injectPost]
        rw [hrb, hrm]
        dsimp only
        rw [htriv, hbase]
        by_cases hq : qep + 1 < t'
        · exact ⟨by simp only [hq, ↓reduceIte], by simp only [hq, ↓reduceIte]; rw [hds_same, he2e_same]; exact hR⟩
        · by_cases htr : gs_m.trivial (2 + 1) ⟨Party.B.other, t', i'⟩ = true
          · obtain ⟨hg'_p, hg'_ep, hg'_ppk, _, hg'_actB⟩ := hpost g' t' i' m' hrm
            refine ⟨by simp only [hq, htr, ↓reduceIte], by
              simp only [hq, htr, ↓reduceIte]
              refine cliAdapterDrvRel_update_inst hRel hi_cli _ _ im im_e2e inst (σ_ad.2.1 i) rfl hinst_ad rfl (fun _ _ => rfl) (fun _ _ => rfl) ?_
              rw [← hInstRel.im_eq, ← bhAdapterInstMeta_with_bobAccepted_self_cli inst hib]
              exact cliAdapterInstRel_with_insts (cliAdapterInstRel_of_bob_accept_step (Nat.sub_le _ _) hInstRel hgs_cli hgs_m hCorr g' ⟨Party.B.other, t', i'⟩ gs_cli.trans hacc hCorr ⟨rfl, rfl⟩ hg'_p hg'_ppk hg'_ep hg'_actB) _ _⟩
          · by_cases hfull : (configRefuseEarlyBobCorr (St := GhostState Bytes) (Msg :=
              Plain ℓ) decT encT).base.injectFull t' = true
            · exact ⟨by simp only [hq, htr, hfull, Bool.false_eq_true, ↓reduceIte], by
                simp only [hq, htr, hfull, Bool.false_eq_true, ↓reduceIte]
                refine cliAdapterDrvRel_update_inst hRel hi_cli _ _ im im_e2e inst (σ_ad.2.1 i) rfl hinst_ad rfl (fun _ _ => rfl) (fun _ _ => rfl) ?_
                exact cliAdapterInstRel_with_insts (cliAdapterInstRel_set_win (cliAdapterInstRel_mono_q_rem (Nat.sub_le _ _) hInstRel) hgs_cli hgs_m) _ _⟩
            · exact ⟨by simp only [hq, htr, hfull, Bool.false_eq_true, ↓reduceIte], by simp only [hq, htr, hfull, Bool.false_eq_true, ↓reduceIte]; rw [hds_same, he2e_same]; exact hR⟩
    have hboth_rej := fun (c_cli c_m : Bytes) hg
        (hrb : ∀ rc,
          (cliPqScheme run W ℓ bi (cliPqSigsOf st_cli bi) bi.stA0 bi.stB0).receive (gs_cli.st .B) c_cli rc = none)
        (hrm : ∀ rc,
          (sessionSchemeFixedSpk (paramsIdsWithSpqr W.C
          (spqrV1SessionUniformCoins W.C.F W.Q.K) d.idA d.idB) ℓ d.spkCoins).receive (gs_m.st .B) c_m rc = none) =>
      hreal c_cli c_m hg fun rc => ⟨by rw [hrb rc, hrm rc]; rfl, fun _ _ _ _ h => by rw [hrm rc] at h; cases h⟩
    have hfindCLI : ∀ cb inner, bhWireInnerBytes cb = some inner →
      gs_cli.trans.any (fun r => r.pos.sender == .A && bhWireInnerBytes r.ct == some inner) = false →
      gs_cli.inTransit Party.B.other cb = none :=
      fun cb inner hw hany =>
        list_find?_none_of_any_false_cli _ _ _
        (fun r hr => by simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hr ⊢; exact ⟨hr.1, hr.2 ▸ hw⟩)
        hany
    have hfindM : ∀ cm, gs_m.trans.any (fun r => r.pos.sender == .A && decide (r.ct = cm)) = false →
      gs_m.inTransit Party.B.other cm = none :=
      fun _ hany => list_find?_none_of_any_false_cli _ _ _ (fun _ hr => hr) hany
    have hsomeM : ∀ cm, gs_m.trans.any (fun r => r.pos.sender == .A && decide (r.ct = cm)) = true →
      (gs_m.inTransit Party.B.other cm).isSome = true :=
      fun _ hany => by
        simp only [SM.GameState.inTransit, Party.other, List.find?_isSome]
        simpa [List.any_eq_true] using hany
    have hmww : ∀ rest, gs_m.inTransit Party.B.other (wireWhisper :: rest) = none := fun _ =>
      cliAdapterTrans_find?_m_ww_none h_tr _ _
    have he2e_none : ∀ c', bhDecodePreKeyMsgE c' = none →
      bhE2EStepLocalSm W.C W.Q.K qep decT encT σ_e2e i (.inl (.inr (.B, c'))) =
        (SM.oracleImplR (sessionSchemeFixedSpk (paramsIdsWithSpqr W.C
          (spqrV1SessionUniformCoins W.C.F W.Q.K) d.idA d.idB) ℓ d.spkCoins) (2 +
          1) qep (configRefuseEarlyBobCorr decT encT) (.inl (.inr (.B, c')))).run gs_m >>= fun x =>
          pure ((none, x.1, none),
            { σ_e2e with insts := σ_e2e.insts.set i { d with gs := some x.2 }, instMeta := σ_e2e.instMeta.set i im_e2e }) :=
      fun _ hdc => by
        unfold bhE2EStepLocalSm
        simp only [hClean_e2e, hd_opt, hime_opt, hgs_m, hdc, hacc_m, bhIsBobRecvSMQuery, Bool.not_true,
          Bool.false_eq_true, Bool.and_false, Bool.false_and, Bool.and_true, ↓reduceIte, bhIsBobAcceptSMResp,
          bhPackSmResp, pure_bind]
    have he2e_some : ∀ c' m, bhDecodePreKeyMsgE c' = some m →
      bhE2EStepLocalSm W.C W.Q.K qep decT encT σ_e2e i (.inl (.inr (.B, c'))) =
        if bhHdrOfPreKeyMsg m == d.hdr && shortCiphertext c' && decide (m.inner.length + 2048 < 2 ^ 32) then
          (SM.oracleImplR (sessionSchemeFixedSpk (paramsIdsWithSpqr W.C
            (spqrV1SessionUniformCoins W.C.F W.Q.K) d.idA d.idB) ℓ d.spkCoins) (2 +
            1) qep (configRefuseEarlyBobCorr decT encT) (.inl (.inr (.B, m.inner)))).run gs_m >>= fun x =>
            pure ((none, x.1, none),
              { σ_e2e with insts := σ_e2e.insts.set i { d with gs := some x.2 }, instMeta := σ_e2e.instMeta.set i im_e2e })
        else pure ((none, none, none), σ_e2e) :=
      fun _ _ hdc => by
        unfold bhE2EStepLocalSm
        simp only [hClean_e2e, hd_opt, hime_opt, hgs_m, hdc, hacc_m, bhIsBobRecvSMQuery, Bool.not_true,
          Bool.false_eq_true, Bool.and_false, Bool.false_and, Bool.and_true, ↓reduceIte, bhIsBobAcceptSMResp,
          bhPackSmResp, pure_bind]
    by_cases hmal : bhMalformedPreKeyForBob true bi.hdr c = true
    · have hrcv : ∀ rc, (cliPqScheme run W ℓ bi (cliPqSigsOf st_cli bi) bi.stA0 bi.stB0).receive
          (gs_cli.st .B) c rc = none := fun rc => by
        rw [hbinB]
        exact cliPqReceive_B_malformed_post hSpec bi (cliPqSigsOf st_cli bi)
          (bhInstExtrasB inst) (gs_m.st .B) (qs_rem i) c rc (h_actB hacc) h_pB
          (by rw [hInstRel.extrasB_eq, ← hhdr]; rfl) hmal
      have hdec_mal := bhMalformedPreKeyForBob_imp_decode_none hmal
      have hc_pk : ∃ body, c = wirePrekey :: body := by
        unfold bhMalformedPreKeyForBob at hmal
        rw [hdec_mal] at hmal
        rcases c with _ | ⟨t, body⟩
        · cases hmal
        · simp only [Bool.and_eq_true, beq_iff_eq] at hmal
          exact ⟨body, by rw [hmal.1]⟩
      rcases hc_pk with ⟨body, rfl⟩
      rw [cliComposedAdapterImplWith_ij_B_run]
      have hne_wh : (wirePrekey == wireWhisper) = false := by decide
      simp only [hne_wh, Bool.false_eq_true, ↓reduceIte, hdec_mal]
      exact cliAdapterStepCoupled_of_deq (hdummy _ (Or.inr ⟨_, rfl⟩))
        (cli_ijB_malformed_deq run W qep decT encT ext st_cli ds_cli i bi im gs_cli
          (wirePrekey :: body) hClean hbi_opt him_opt hgs_cli hNC hds_same
          (hacc.symm ▸ hmal) hrcv)
        (CryptoGames.Lazy.DEq.refl _)
    rw [cli_ijB_run_eq run W qep decT encT ext st_cli ds_cli i bi im gs_cli hClean hbi_opt him_opt hgs_cli hacc
        c (Bool.eq_false_iff.mpr hmal),
      cliComposedAdapterImplWith_ij_B_run]
    rcases c with _ | ⟨t, body⟩
    · have hdec : bhDecodePreKeyMsgE ([] : Bytes) = none := by unfold bhDecodePreKeyMsgE; rfl
      simp only [show bhPartneredInnerBytes true bi.meA.regId bi.hdr [] = none by unfold bhPartneredInnerBytes; rw [hdec]; rfl, hdec, Option.isNone_none, Bool.true_or, List.isEmpty_nil, ↓reduceIte]
      exact hdummy [] (Or.inl rfl)
    · by_cases ht : t = wireWhisper
      · subst ht
        have hdc := bhDecodePreKeyMsgE_wireWhisper_cons body
        have hw := bhWireInnerBytes_wireWhisper_cons body
        have hp : bhPartneredInnerBytes true bi.meA.regId bi.hdr (wireWhisper :: body) = some body := by
          unfold bhPartneredInnerBytes
          rw [hdc]
          simp
        have hpit : bhPartneredInTransitA true bi.meA.regId bi.hdr (wireWhisper :: body) gs_cli =
          gs_cli.trans.any (fun r => r.pos.sender == .A && bhWireInnerBytes r.ct == some body) := by
          unfold bhPartneredInTransitA
          rw [hp]
        simp only [hp, hpit, Option.isNone_some, Bool.false_or, beq_self_eq_true, ↓reduceIte]
        by_cases hcs : (decide ((wireWhisper :: body).length ≤
          stdinCapBytes) && shortCiphertext (wireWhisper :: body)) = true
        · have hcap := of_decide_eq_true (Bool.and_eq_true_iff.mp hcs).1
          have hshort := (Bool.and_eq_true_iff.mp hcs).2
          have hc32 := of_decide_eq_true hshort
          simp only [hcs, ↓reduceIte]
          rcases hdb : bhDecodePreKeyMsgE body with _ | mb
          · rcases body with _ | ⟨b0, bs⟩
            · have hany0 := (cliAdapterTrans_A_bad_common h_tr (inner := []) (Or.inl rfl)).1
              simp only [hany0, Bool.false_eq_true, ↓reduceIte, List.isEmpty_nil, List.isEmpty_cons]
              rw [he2e_none _ (bhDecodePreKeyMsgE_wireWhisper_cons _)]
              simp only [bind_assoc, pure_bind]
              refine hboth_rej _ _ ?_
                (fun rc => by rw [(hspecW [] rc hc32 hcap).1]; simp [sessionSchemeFixedSpk, params_receive_nil])
                (fun _ => by simp only [sessionSchemeFixedSpk, params_receive_wireWhisper_cons, Option.map_none])
              rw [hfindCLI _ _ hw hany0, hmww, hsafe, h_win,
                show (bhConfigSpkS (Msg := Plain ℓ) decT encT).injOK [wireWhisper] =
                  true by simp [bhConfigSpkS, bhInjOK, stdinCapBytes, hdc, shortCiphertext, ratchetKeyAdmissible],
                show (configRefuseEarlyBobCorr (St := GhostState Bytes) (Msg := Plain ℓ) decT encT).injOK [wireWhisper, wireWhisper] = true by simp [configRefuseEarlyBobCorr, configR1OnCurve, ratchetKeyAdmissible]]
            · have hanyeq := cliAdapterTrans_any_A_inner_eq h_tr (b0 :: bs) (List.cons_ne_nil _ _)
              simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
              rw [he2e_none _ hdb]
              simp only [bind_assoc, pure_bind]
              by_cases hpitv : gs_cli.trans.any (fun r => r.pos.sender == .A && bhWireInnerBytes r.ct ==
                some (b0 :: bs)) = true
              · simp only [hpitv, ↓reduceIte]
                exact hmodel_dead _ (hsomeM _ (hanyeq ▸ hpitv))
              · have hpitf := Bool.eq_false_iff.mpr hpitv
                simp only [hpitf, Bool.false_eq_true, ↓reduceIte]
                refine hreal _ _ ?_ (fun rc => hspecW _ rc hc32 hcap)
                rw [hfindCLI _ _ hw hpitf, hfindM _ (hanyeq ▸ hpitf), hsafe, h_win,
                  show (bhConfigSpkS (Msg := Plain ℓ) decT encT).injOK (wireWhisper :: b0 :: bs) =
                    (configRefuseEarlyBobCorr (St := GhostState Bytes) (Msg := Plain ℓ) decT encT).injOK (b0 :: bs) by
                    simp only [bhConfigSpkS, bhInjOK, decide_eq_true hcap, hdc, hshort, Bool.true_and, beq_self_eq_true, ↓reduceIte, configRefuseEarlyBobCorr, configR1OnCurve]]
          · rcases body with _ | ⟨b0, bs⟩
            · rw [show bhDecodePreKeyMsgE ([] : Bytes) = none by unfold bhDecodePreKeyMsgE; rfl] at hdb
              cases hdb
            by_cases hb0 : b0 = wirePrekey
            swap
            · rw [bhDecodePreKeyMsgE_head_ne_cli _ _ hb0] at hdb
              cases hdb
            subst hb0
            have hany0 := (cliAdapterTrans_A_bad_common h_tr (Or.inr (by rw [hdb]; rfl))).1
            simp only [hany0, Bool.false_eq_true, ↓reduceIte, List.isEmpty_cons]
            rw [he2e_none _ (bhDecodePreKeyMsgE_wireWhisper_cons _)]
            simp only [bind_assoc, pure_bind]
            refine hboth_rej _ _ ?_
              (fun rc => by rw [(hspecW _ rc hc32 hcap).1]; simp [sessionSchemeFixedSpk, params_receive_wirePrekey_cons]) (fun _ => by simp only [sessionSchemeFixedSpk, params_receive_wireWhisper_cons, Option.map_none])
            rw [hfindCLI _ _ hw hany0, hmww, hsafe, h_win,
              show (bhConfigSpkS (Msg := Plain ℓ) decT encT).injOK (wireWhisper :: wirePrekey :: bs) =
                true by simp only [bhConfigSpkS, bhInjOK, decide_eq_true hcap, hdc, hshort, Bool.true_and, beq_self_eq_true, ↓reduceIte, ratchetKeyOnCurve_wirePrekey_cons],
              show (configRefuseEarlyBobCorr (St := GhostState Bytes) (Msg := Plain ℓ) decT encT).injOK (wireWhisper :: wirePrekey :: bs) = true by simp only [configRefuseEarlyBobCorr, configR1OnCurve, ratchetKeyOnCurve_wireWhisper_cons]]
        · have hinj : (bhConfigSpkS (Msg := Plain ℓ) decT encT).injOK (wireWhisper :: body) = false :=
            Bool.eq_false_iff.mpr fun h =>
              hcs (by unfold bhConfigSpkS bhInjOK at h; dsimp only at h; simp only [Bool.and_eq_true] at h ⊢; exact h.1)
          simp only [Bool.eq_false_iff.mpr hcs, Bool.false_eq_true, ↓reduceIte, List.isEmpty_cons]
          split_ifs <;> [exact hdummy _ (Or.inr ⟨_, rfl⟩); (rw [hcli_noop _ hinj]; exact hdummy _ (Or.inr ⟨_, rfl⟩))]
      · have htb : (t == wireWhisper) = false := by simpa using ht
        simp only [htb, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
        rcases Option.eq_none_or_eq_some (bhDecodePreKeyMsgE (t :: body)) with hd | ⟨m, hd⟩
        · simp only [hd, show bhPartneredInnerBytes true bi.meA.regId bi.hdr (t :: body) = none by unfold bhPartneredInnerBytes; rw [hd]; simp [htb], Option.isNone_none, Bool.true_or, ↓reduceIte]
          exact hdummy _ (Or.inr ⟨_, rfl⟩)
        · simp only [hd]
          by_cases hcs : (decide ((t :: body).length ≤
            stdinCapBytes) && shortCiphertext (t :: body) && decide (m.inner.length + 2048 < 2 ^ 32)) = true
          · simp only [hcs, ↓reduceIte]
            have hcs12 := (Bool.and_eq_true _ _).mp hcs
            have hcs1 := (Bool.and_eq_true _ _).mp hcs12.1
            have hcap := of_decide_eq_true hcs1.1
            have hshort := hcs1.2
            have hlen := of_decide_eq_true hcs12.2
            have hw : bhWireInnerBytes (t :: body) = some m.inner := bhWireInnerBytes_of_decode_some hd
            simp only [hinst_ad, bhShallowUpdateInstMeta, hd, hib, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hihdr]
            by_cases hh : bhHdrOfPreKeyMsg m = d.hdr
            · have hhb := beq_iff_eq.mpr hh
              have hhb' : (bhHdrOfPreKeyMsg m == bi.hdr) = true := hhdr ▸ hhb
              have hp : bhPartneredInnerBytes true bi.meA.regId bi.hdr (t :: body) = some m.inner := by
                unfold bhPartneredInnerBytes
                simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hd, hhb']
              have hpit : bhPartneredInTransitA true bi.meA.regId bi.hdr (t :: body) gs_cli =
                gs_cli.trans.any (fun r => r.pos.sender == .A && bhWireInnerBytes r.ct == some m.inner) := by
                unfold bhPartneredInTransitA
                rw [hp]
              simp only [hp, hpit, Option.isNone_some, Bool.false_or, hhb, Bool.and_true]
              by_cases hin : m.inner = []
              · have hany0 := (cliAdapterTrans_A_bad_common h_tr (inner := []) (Or.inl rfl)).1
                simp only [hany0, Bool.false_eq_true, ↓reduceIte, hin, List.isEmpty_nil, List.isEmpty_cons]
                rw [he2e_none _ (bhDecodePreKeyMsgE_wireWhisper_cons _)]
                simp only [bind_assoc, pure_bind]
                refine hboth_rej _ _ ?_
                  (fun rc => by rw [(hspecP (t :: body) m rc hd hh hlen hcap).1]; simp [sessionSchemeFixedSpk, hin, params_receive_nil]) (fun _ => by simp only [sessionSchemeFixedSpk, params_receive_wireWhisper_cons, Option.map_none])
                rw [hfindCLI _ _ (hin ▸ hw) hany0, hmww, hsafe, h_win,
                  show (bhConfigSpkS (Msg := Plain ℓ) decT encT).injOK (t :: body) =
                    true by simpa [bhConfigSpkS, bhInjOK, hd, hshort, hin, ratchetKeyAdmissible] using hcap,
                  show (configRefuseEarlyBobCorr (St := GhostState Bytes) (Msg := Plain ℓ) decT encT).injOK (wireWhisper :: t :: body) = true by simp only [configRefuseEarlyBobCorr, configR1OnCurve, ratchetKeyOnCurve_wireWhisper_cons]]
              · have hanyeq := cliAdapterTrans_any_A_inner_eq h_tr m.inner hin
                simp only [List.isEmpty_eq_false_iff.mpr hin, Bool.false_eq_true, ↓reduceIte]
                rw [he2e_some _ m hd]
                simp only [hhb, Bool.true_and, Bool.and_eq_true_iff.mpr ⟨hshort, decide_eq_true hlen⟩,
                  ↓reduceIte, bind_assoc, pure_bind]
                by_cases hpitv : gs_cli.trans.any (fun r => r.pos.sender == .A && bhWireInnerBytes r.ct ==
                  some m.inner) = true
                · simp only [hpitv, ↓reduceIte]
                  exact hmodel_dead _ (hsomeM _ (hanyeq ▸ hpitv))
                · have hpitf := Bool.eq_false_iff.mpr hpitv
                  simp only [hpitf, Bool.false_eq_true, ↓reduceIte]
                  refine hreal _ _ ?_ (fun rc => hspecP (t :: body) m rc hd hh hlen hcap)
                  rw [hfindCLI _ _ hw hpitf, hfindM _ (hanyeq ▸ hpitf), hsafe, h_win,
                    show (bhConfigSpkS (Msg := Plain ℓ) decT encT).injOK (t :: body) =
                      (configRefuseEarlyBobCorr (St := GhostState Bytes) (Msg := Plain ℓ) decT encT).injOK m.inner by
                      have hlen' : m.inner.length + 2048 < 4294967296 := hlen
                      simp only [bhConfigSpkS, bhInjOK, hd, decide_eq_true hcap, hshort, decide_eq_true hlen, decide_eq_true hlen', Bool.true_and, configRefuseEarlyBobCorr, configR1OnCurve]]
            · have hhb : (bhHdrOfPreKeyMsg m == d.hdr) = false := by simpa using hh
              have hp : bhPartneredInnerBytes true bi.meA.regId bi.hdr (t :: body) = none := by
                unfold bhPartneredInnerBytes
                simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hd, hhdr ▸ hhb]
              simp only [hp, Option.isNone_none, Bool.true_or, ↓reduceIte, hhb, Bool.and_false, Bool.false_eq_true]
              rw [he2e_some _ m hd]
              simp only [hhb, Bool.false_and, Bool.false_eq_true, ↓reduceIte, pure_bind]
              exact cliAdapterStepCoupled_ret _ _ _ _ _ hR
          · have hinj : (bhConfigSpkS (Msg := Plain ℓ) decT encT).injOK (t :: body) = false :=
              Bool.eq_false_iff.mpr fun h => by
                unfold bhConfigSpkS bhInjOK at h
                dsimp only at h
                rw [hd] at h
                have h12 := (Bool.and_eq_true _ _).mp h
                have h3 := (Bool.and_eq_true _ _).mp h12.2
                exact hcs (Bool.and_eq_true_iff.mpr ⟨h12.1, h3.1⟩)
            simp only [Bool.eq_false_iff.mpr hcs, Bool.false_eq_true, ↓reduceIte]
            split_ifs <;> [exact hdummy _ (Or.inr ⟨_, rfl⟩); (rw [hcli_noop _ hinj]; exact hdummy _ (Or.inr ⟨_, rfl⟩))]

/-- Bob's inject (`ij_B`) SM step coupling. -/
theorem cliDrvSM_bob_ij_coupled {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    (run : CliRun) (X : UnreachedPqxdhPrimitives) (W : PEParams)
    (hSpec : CliSpecPqxdh run X W)
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
    (qep : ℕ) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (ext : QueryImpl (cliGameSmSpec ℓ (BitVec 512)) (BHDrvM S ℓ))
    {b : Bool} {qStart : ℕ} {qs_rem : ℕ → ℕ}
    {st_cli : SignalPqxdh.KeyIndState S} {ds_cli : ModelDriverState S ℓ}
    {σ_ad : CliAdapterState S} {σ_e2e : BHE2EDrvState S ℓ}
    (hRel : CliAdapterDrvRel S ℓ X W b qStart qs_rem st_cli ds_cli σ_ad σ_e2e)
    (hRem : CliE2ERemoteIdInv σ_e2e)
    (i : ℕ) (c : Bytes)
    (hq_pos : i < ds_cli.bhInsts.length → 0 < qs_rem i) :
    cliAdapterStepCoupled X W b qStart (fun k => if k = i then qs_rem k - 1 else qs_rem k)
      (((cliDrvSM S ℓ run W qep decT encT ext
          ⟨i, .inl (.inr (.B, c))⟩).run ds_cli).run st_cli)
      (((cliComposedAdapterImplWith (modelPrims X W) ki W.C W.Q.K qep decT encT
          (.inr ⟨i, .inl (.inr (.B, c))⟩)).run σ_ad).run σ_e2e) := by
  cases hClean : bhDrvInstClean ds_cli i
  · exact cliDrvSM_bob_early_exit_coupled run X W ki qep decT encT ext hRel i true c (Or.inl hClean)
  · by_cases hi_cli : i < ds_cli.bhInsts.length
    · have hi_mb : i < ds_cli.instMeta.length := hRel.meta_cli_len_eq.symm ▸ hi_cli
      cases hNC : (!(ds_cli.instMeta[i]'hi_mb).bobAccepted && bhInstIkACorrupted ds_cli (ds_cli.bhInsts[i]'hi_cli))
      · exact cliDrvSM_bob_ij_active run X W hSpec ki qep decT encT ext hRel hRem i c hClean hi_cli hNC (hq_pos hi_cli)
      · exact cliDrvSM_bob_early_exit_coupled run X W ki qep decT encT ext hRel i true c (Or.inr (Or.inr ⟨hi_cli,
          hi_mb, hNC⟩))
    · exact cliDrvSM_bob_early_exit_coupled run X W ki qep decT encT ext hRel i true c
        (Or.inr (Or.inl (Nat.le_of_not_lt hi_cli)))

end CryptoVerification.E2E
