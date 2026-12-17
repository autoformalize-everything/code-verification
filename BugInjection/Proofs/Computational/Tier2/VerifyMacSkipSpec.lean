/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Framework.ComputationalDisproof
public import LibsignalBinary.Specifications.SignalSession.CliBinaryPq
import Computational.Proofs.LibsignalCli.ConcreteX25519Group
import Computational.Proofs.LibsignalCli.ConcreteX25519Pow8
import LibsignalBinary.Proofs.HookDischarge.CryptoX25519.MontgomeryLadder

/-!
# Tier 2 Forgery Wire Construction and `Synthetic/Bug05` Mutant Specification

Defines the 88-byte forged Whisper wire message `forgedWhisper b` targeting `Synthetic/Bug05`
(`synthetic-verify-mac-skip`: `SignalMessage::verify_mac` ignores the MAC tag and unconditionally
returns `Ok(true)`), proves its wire-parsing and admissibility properties (`bhInjOK`,
`cliKeygenLenOk`, `SignalMessage.tryFrom`), proves unconditional existence of a PKCS#7-valid
CBC padding byte `winningPaddingByte k` for every AES-256 key `k`, and defines the abstract-ELF
and total-runner specifications `MutantVerifyMacSkipSpec` / `MutantVerifyMacSkipTotalSpec`.
-/

public section

set_option autoImplicit false

namespace BugInjection.Proofs.Computational.Tier2.VerifyMacSkipSpec

open Arm64.Process (ElfImage initFsState)
open CryptoGames (Party)
open CryptoGames.CBC (AesKey Block blockToBytesLE bytesToBlock cbcDecRaw cbcDecryptBlocks chunks16
  pkcs7Unpad)
open CryptoGames.LibsignalSession (ChainKey GhostState MessageKeyGenerator ProtoSignalMessage
  PublicKey SessionState SignalMessage aesCbcDecrypt currentVersion djbType macLength
  rootCreateChain serializeContent versionByte)
open CryptoGames.RFC7748 (X25519Pt isX25519SubgroupKey x25519BaseKey x25519BasePt x25519DecT
  x25519EncT)
open CryptoVerification.E2E (Bytes PreKeyBundleFields RecordExtras UnreachedPqxdhPrimitives
  bhDecodePreKeyMsgE bhInjOK bhWireInnerBytes cliKeygenLenOk initiateTapeLen pqxdhSpqrSession
  wireWhisper)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.SignalSession (CliReachesSampleNttStuckKeygen CliRun FsReadEquiv Inputs
  InputsFsValid OutcomeDirReadEquiv OutcomeOrExcusedAbort PqParty PqxdhPartyInSpecDomain
  cliProcessInputs cliRun filesOf keygenTapeLen pqInitInputs pqInitModel pqKeygenExpectedOutcome
  pqKeygenInputs pqRecvInputs pqxdhExpectedOutcome realPEParams stdinCapBytes)
open Computational.Proofs.LibsignalCli.ConcreteX25519Group (x25519BasePt_val)

/-! ## 1. Concrete 88-byte Forged Whisper Message -/

/-- Curve25519 Montgomery basepoint `u = 9` (`[9, 0, ..., 0]`) used as the forged sender
ratchet key. -/
@[expose] def forgedRatchetKey : PublicKey :=
  ⟨⟨9#8 :: List.replicate 31 0#8, rfl⟩⟩

theorem forgedRatchetKey_eq_x25519BaseKey : forgedRatchetKey = x25519BaseKey := by
  have hbytes : (9#8 :: List.replicate 31 0#8) = CryptoGames.RFC7748.x25519Basepoint := by
    unfold CryptoGames.RFC7748.x25519Basepoint VerifiedLibraries.Common.natToLeBytes
    refine List.ext_getElem (by simp) fun i hi1 _ => ?_
    simp only [List.getElem_map, List.getElem_range]
    cases i with
    | zero => rfl
    | succ k =>
        have hpow : 9 < 256 ^ (k + 1) :=
          lt_of_lt_of_le (by decide : 9 < 256 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
        rw [Nat.div_eq_of_lt hpow]
        simp only [List.getElem_cons_succ, List.getElem_replicate, Nat.zero_mod]
  cases h : x25519BaseKey with | mk v => cases v with | mk bs hbs =>
    have hEq : bs = CryptoGames.RFC7748.x25519Basepoint := by
      simpa [x25519BaseKey] using (congrArg (fun k : PublicKey => k.bytes.toList) h).symm
    subst hEq; exact congrArg PublicKey.mk (Subtype.ext hbytes)

/-- 3-byte SPQR preamble `[version=2, epoch=1, index=0]` hitting the `msg.version > currentVersion`
branch of `spqr::recv` without touching ML-KEM-768 and returning empty key (`salt = none`). -/
@[expose] def forgedPqRatchet : List (BitVec 8) := [2#8, 1#8, 0#8]

/-- 32-byte AES-CBC ciphertext `C₀ ‖ C₁` with `C₀ = 0^15 ‖ b` and `C₁ = 0^16`. -/
@[expose] def forgedCiphertext (b : BitVec 8) : List (BitVec 8) :=
  List.replicate 15 0#8 ++ [b] ++ List.replicate 16 0#8

/-- 57-byte constant prefix of `forgedWhisperBody b` (`versionByte 4 ‖ fields 1..3 ‖ field 4 tag/len
‖ 15 zero bytes`). -/
@[expose] def forgedWhisperPrefix : Bytes :=
  [0x44#8, 0x0a#8, 0x21#8, 0x05#8, 9#8] ++ List.replicate 31 0#8 ++
  [0x10#8, 0x00#8, 0x18#8, 0x00#8, 0x22#8, 0x20#8] ++ List.replicate 15 0#8

/-- 29-byte constant suffix of `forgedWhisperBody b` (`16 zero bytes ‖ field 5 pqRatchet ‖ 8 zero
MAC bytes`). -/
@[expose] def forgedWhisperSuffix : Bytes :=
  List.replicate 16 0#8 ++ [0x2a#8, 0x03#8, 0x02#8, 0x01#8, 0x00#8] ++ List.replicate 8 0#8

/-- Untrimmed 87-byte `SignalMessage` body (`versionByte 4 ‖ protobuf ‖ 0^8`) with `addresses =
none`, `counter = previousCounter = 0`, `ratchetKey = basepoint`, `ciphertext = forgedCiphertext b`,
and `pqRatchet = [2, 1, 0]`. -/
@[expose] def forgedWhisperBody (b : BitVec 8) : Bytes :=
  forgedWhisperPrefix ++ [b] ++ forgedWhisperSuffix

/-- Full 88-byte Whisper wire message (`0x02 ‖ forgedWhisperBody b`). -/
@[expose] def forgedWhisper (b : BitVec 8) : Bytes :=
  wireWhisper :: forgedWhisperBody b

/-- Parsed `SignalMessage` corresponding to `forgedWhisperBody b`. -/
@[expose] def forgedSignalMessage (b : BitVec 8) : SignalMessage where
  messageVersion := currentVersion
  senderRatchetKey := forgedRatchetKey
  counter := 0#32
  previousCounter := 0#32
  ciphertext := forgedCiphertext b
  pqRatchet := forgedPqRatchet
  addresses := none
  serialized := forgedWhisperBody b

theorem forgedCiphertext_length (b : BitVec 8) : (forgedCiphertext b).length = 32 := by
  simp [forgedCiphertext]

theorem forgedWhisperPrefix_length : forgedWhisperPrefix.length = 57 := by
  simp [forgedWhisperPrefix]

theorem forgedWhisperSuffix_length : forgedWhisperSuffix.length = 29 := by
  simp [forgedWhisperSuffix]

theorem forgedWhisperBody_length (b : BitVec 8) : (forgedWhisperBody b).length = 87 := by
  simp [forgedWhisperBody, forgedWhisperPrefix_length, forgedWhisperSuffix_length]

theorem forgedWhisper_length (b : BitVec 8) : (forgedWhisper b).length = 88 := by
  simp [forgedWhisper, forgedWhisperBody_length]

/-- Exact byte-vector expansion of `forgedWhisper b`: byte `58` is `b`, all other 87 bytes are
constant. -/
theorem forgedWhisper_split (b : BitVec 8) :
    forgedWhisper b =
      (forgedWhisper 0#8).take 58 ++ [b] ++ (forgedWhisper 0#8).drop 59 := by
  unfold forgedWhisper forgedWhisperBody
  have htake : (wireWhisper :: (forgedWhisperPrefix ++ [0#8] ++ forgedWhisperSuffix)).take 58 =
      wireWhisper :: forgedWhisperPrefix := by
    simp only [List.take_succ_cons, List.append_assoc]
    rw [List.take_append_of_le_length (by rw [forgedWhisperPrefix_length])]
    rw [List.take_of_length_le (by rw [forgedWhisperPrefix_length])]
  have hdrop : (wireWhisper :: (forgedWhisperPrefix ++ [0#8] ++ forgedWhisperSuffix)).drop 59 =
      forgedWhisperSuffix := by
    rw [List.drop_succ_cons]
    have hlen58 : (forgedWhisperPrefix ++ [0#8]).length = 58 := by
      simp [forgedWhisperPrefix_length]
    rw [List.drop_append, hlen58]
    simp [List.drop_eq_nil_of_le (le_of_eq hlen58)]
  rw [htake, hdrop]
  simp [List.append_assoc]

private theorem decodeVarint_small {b : BitVec 8} (hb : b.toNat ≤ 0x7F) (rest : Bytes) :
    CryptoVerification.LibsignalProtoCodec.decodeVarint (b :: rest) =
      some ((b &&& 0x7F#8).zeroExtend 64, rest) := by
  unfold CryptoVerification.LibsignalProtoCodec.decodeVarint
    CryptoVerification.LibsignalProtoCodec.decodeVarintAux
  simp [hb]

private theorem decodeKey_small {b : BitVec 8} (hb : b.toNat ≤ 0x7F)
    (tag : ℕ) (wt : CryptoVerification.LibsignalProtoCodec.WireType)
    (hval : ((b &&& 0x7F#8).zeroExtend 64).toNat = tag * 8 + wt.toNat)
    (htag : 1 ≤ tag) (hwt : CryptoVerification.LibsignalProtoCodec.WireType.ofNat? ((tag * 8 + wt.toNat) % 8) = some wt)
    (hdiv : (tag * 8 + wt.toNat) / 8 = tag) (hlt : tag * 8 + wt.toNat < 2 ^ 32) (rest : Bytes) :
    CryptoVerification.LibsignalProtoCodec.decodeKey (b :: rest) = some ((tag, wt), rest) := by
  unfold CryptoVerification.LibsignalProtoCodec.decodeKey
  rw [decodeVarint_small hb rest]; dsimp only; rw [hval]
  simp only [Nat.not_le.mpr hlt, ↓reduceIte, hwt, hdiv, Nat.not_lt.mpr htag]

private theorem decodeLoop_step {fuel : ℕ} (kb : BitVec 8)
    (tag : ℕ) (wt : CryptoVerification.LibsignalProtoCodec.WireType)
    {rest : Bytes} {acc : ProtoSignalMessage}
    (hkb : kb.toNat ≤ 0x7F)
    (hkv : ((kb &&& 0x7F#8).zeroExtend 64).toNat = tag * 8 + wt.toNat)
    (htag : 1 ≤ tag)
    (hwt : CryptoVerification.LibsignalProtoCodec.WireType.ofNat? ((tag * 8 + wt.toNat) % 8) = some wt)
    (hdiv : (tag * 8 + wt.toNat) / 8 = tag) (hlt : tag * 8 + wt.toNat < 2 ^ 32) :
    CryptoVerification.LibsignalProtoCodec.decodeLoop (fuel + 1) acc (kb :: rest) =
      (CryptoVerification.LibsignalProtoCodec.mergeField acc tag wt rest).bind
        fun (acc', rem) => CryptoVerification.LibsignalProtoCodec.decodeLoop fuel acc' rem := by
  conv_lhs => unfold CryptoVerification.LibsignalProtoCodec.decodeLoop
  rw [decodeKey_small hkb tag wt hkv htag hwt hdiv hlt]
  dsimp only
  cases CryptoVerification.LibsignalProtoCodec.mergeField acc tag wt rest <;> rfl

private theorem mergeBytes_exact (lb : BitVec 8) (payload : Bytes) {rest : Bytes}
    (hlb : lb.toNat ≤ 0x7F) (hlv : ((lb &&& 0x7F#8).zeroExtend 64).toNat = payload.length) :
    CryptoVerification.LibsignalProtoCodec.mergeBytes .lengthDelimited (lb :: (payload ++ rest)) =
      some (payload, rest) := by
  unfold CryptoVerification.LibsignalProtoCodec.mergeBytes
  simp only [ne_eq, not_true_eq_false, ↓reduceIte, decodeVarint_small hlb, hlv,
    show ¬ (payload ++ rest).length < payload.length by simp]
  simp

private theorem mergeUint32_zero (rest : Bytes) :
    CryptoVerification.LibsignalProtoCodec.mergeUint32 .varint (0x00#8 :: rest) = some (0#32, rest) := by
  unfold CryptoVerification.LibsignalProtoCodec.mergeUint32
  simp only [ne_eq, not_true_eq_false, ↓reduceIte, decodeVarint_small (b := 0x00#8) (by decide)]; rfl

theorem forgedWhisperBody_tryFrom (b : BitVec 8) :
    SignalMessage.tryFrom protoSignalCodec (forgedWhisperBody b) =
      .ok (forgedSignalMessage b) := by
  have hlen := forgedWhisperBody_length b
  let rkBytes : Bytes := 0x05#8 :: 9#8 :: List.replicate 31 0#8
  let body78 : Bytes :=
    0x0a#8 :: 0x21#8 :: (rkBytes ++
      (0x10#8 :: 0x00#8 :: 0x18#8 :: 0x00#8 :: 0x22#8 :: 0x20#8 ::
        (forgedCiphertext b ++ (0x2a#8 :: 0x03#8 :: (forgedPqRatchet ++ [])))))
  have hbody : ((forgedWhisperBody b).take ((forgedWhisperBody b).length - macLength)).drop 1 = body78 := by
    rw [hlen]; unfold forgedWhisperBody forgedWhisperPrefix forgedWhisperSuffix macLength
    have hsplit : [0x44#8, 0x0a#8, 0x21#8, 0x05#8, 9#8] ++ List.replicate 31 0#8 ++
        [0x10#8, 0x00#8, 0x18#8, 0x00#8, 0x22#8, 0x20#8] ++ List.replicate 15 0#8 ++ [b] ++
        (List.replicate 16 0#8 ++ [0x2a#8, 0x03#8, 0x02#8, 0x01#8, 0x00#8] ++ List.replicate 8 0#8) =
        (0x44#8 :: body78) ++ List.replicate 8 0#8 := by
      simp [body78, rkBytes, forgedCiphertext, forgedPqRatchet]
    have h79 : (0x44#8 :: body78).length = 79 := by simp [body78, rkBytes, forgedCiphertext, forgedPqRatchet]
    rw [hsplit, show 87 - 8 = 79 from rfl, List.take_append_of_le_length (by omega),
      List.take_of_length_le (by omega)]; rfl
  have hdec : protoSignalCodec.decode
      (((forgedWhisperBody b).take ((forgedWhisperBody b).length - macLength)).drop 1) =
      some { ratchetKey := some forgedRatchetKey.serialize, counter := some 0#32,
             previousCounter := some 0#32, ciphertext := some (forgedCiphertext b),
             pqRatchet := some forgedPqRatchet, addresses := none } := by
    rw [hbody]; unfold protoSignalCodec CryptoVerification.LibsignalProtoCodec.decode; dsimp only
    rw [show body78.length = 78 by simp [body78, rkBytes, forgedCiphertext, forgedPqRatchet]]
    dsimp only [body78]
    rw [decodeLoop_step 0x0a#8 1 .lengthDelimited (by decide) (by decide) (by omega) rfl rfl (by decide)]
    simp only [CryptoVerification.LibsignalProtoCodec.mergeField,
      mergeBytes_exact 0x21#8 rkBytes (by decide) (by simp [rkBytes]), Option.map_some, Option.bind_some]
    rw [decodeLoop_step 0x10#8 2 .varint (by decide) (by decide) (by omega) rfl rfl (by decide)]
    simp only [CryptoVerification.LibsignalProtoCodec.mergeField, mergeUint32_zero, Option.map_some, Option.bind_some]
    rw [decodeLoop_step 0x18#8 3 .varint (by decide) (by decide) (by omega) rfl rfl (by decide)]
    simp only [CryptoVerification.LibsignalProtoCodec.mergeField, mergeUint32_zero, Option.map_some, Option.bind_some]
    rw [decodeLoop_step 0x22#8 4 .lengthDelimited (by decide) (by decide) (by omega) rfl rfl (by decide)]
    simp only [CryptoVerification.LibsignalProtoCodec.mergeField,
      mergeBytes_exact 0x20#8 (forgedCiphertext b) (by decide) (by simp [forgedCiphertext_length]),
      Option.map_some, Option.bind_some]
    rw [decodeLoop_step 0x2a#8 5 .lengthDelimited (by decide) (by decide) (by omega) rfl rfl (by decide)]
    simp only [CryptoVerification.LibsignalProtoCodec.mergeField,
      mergeBytes_exact 0x03#8 forgedPqRatchet (by decide) (by decide), Option.map_some, Option.bind_some]
    unfold CryptoVerification.LibsignalProtoCodec.decodeLoop; rfl
  unfold SignalMessage.tryFrom; rw [hlen]
  simp only [↓reduceIte,
    show (forgedWhisperBody b).headD 0 = 0x44#8 from rfl,
    show (0x44#8 >>> 4 : BitVec 8) = currentVersion from rfl,
    show ¬ (currentVersion < CryptoGames.LibsignalSession.preKyberVersion) by decide,
    show ¬ (currentVersion < currentVersion) by decide, ← hlen, hdec]
  have hdeser : PublicKey.deserialize forgedRatchetKey.serialize = .ok forgedRatchetKey := by
    unfold PublicKey.deserialize PublicKey.serialize forgedRatchetKey; simp [djbType]
  simp only [hdeser, Bind.bind, Except.bind, Pure.pure, Except.pure, Option.getD_some]; rfl

theorem bhDecodePreKeyMsgE_forgedWhisper (b : BitVec 8) :
    bhDecodePreKeyMsgE (forgedWhisper b) = none := by
  unfold bhDecodePreKeyMsgE CryptoVerification.E2E.bhDecodePreKeyMsgERaw
    forgedWhisper forgedWhisperBody forgedWhisperPrefix
  have hne : (wireWhisper == CryptoVerification.E2E.wirePrekey) = false := rfl
  simp only [List.append_assoc, List.cons_append, hne, Bool.false_and, Bool.false_eq_true,
    ↓reduceIte]

theorem bhWireInnerBytes_forgedWhisper (b : BitVec 8) :
    bhWireInnerBytes (forgedWhisper b) = some (forgedWhisperBody b) := by
  unfold bhWireInnerBytes
  rw [bhDecodePreKeyMsgE_forgedWhisper]
  rfl

theorem cliKeygenLenOk_forgedWhisper (b : BitVec 8) :
    cliKeygenLenOk (forgedWhisper b) = true := by
  unfold cliKeygenLenOk CryptoVerification.E2E.shortCiphertext
  rw [bhDecodePreKeyMsgE_forgedWhisper, forgedWhisper_length]
  have h2 : decide (88 < 2 ^ 32) = true := by
    rw [decide_eq_true_eq]; omega
  simp only [h2, Bool.and_self]

theorem isX25519SubgroupKey_forgedRatchetKey :
    isX25519SubgroupKey forgedRatchetKey = true := by
  rw [forgedRatchetKey_eq_x25519BaseKey]
  have hval : x25519BasePt.val = x25519BaseKey := x25519BasePt_val
  rw [← hval]
  exact x25519BasePt.property

theorem x25519DecT_forgedRatchetKey :
    x25519DecT forgedRatchetKey = some ⟨forgedRatchetKey, isX25519SubgroupKey_forgedRatchetKey⟩ := by
  unfold x25519DecT
  rw [dite_eq_left_of_eq_true (eq_true isX25519SubgroupKey_forgedRatchetKey)]

private theorem signalWireCodec_parse_forged (b : BitVec 8) :
    (CryptoGames.LibsignalSession.signalWireCodec protoSignalCodec).parse
      ((forgedWhisperBody b).take (87 - 8)) =
      some ((forgedSignalMessage b).header, forgedCiphertext b) := by
  have htake : (forgedWhisperBody b).take (87 - 8) ++ List.replicate macLength 0 =
      forgedWhisperBody b := by
    unfold forgedWhisperBody forgedWhisperSuffix macLength
    simp only [show 87 - 8 = 79 from rfl]
    have h79 : (forgedWhisperPrefix ++ [b] ++
        (List.replicate 16 0#8 ++ [0x2a#8, 0x03#8, 0x02#8, 0x01#8, 0x00#8])).length = 79 := by
      simp [forgedWhisperPrefix_length]
    have hsp : forgedWhisperPrefix ++ [b] ++
        (List.replicate 16 0#8 ++ [0x2a#8, 0x03#8, 0x02#8, 0x01#8, 0x00#8] ++
        List.replicate 8 0#8) =
        (forgedWhisperPrefix ++ [b] ++
          (List.replicate 16 0#8 ++ [0x2a#8, 0x03#8, 0x02#8, 0x01#8, 0x00#8])) ++
        List.replicate 8 0#8 := by
      simp
    rw [hsp, List.take_append_of_le_length (by rw [h79]), List.take_of_length_le (by rw [h79])]
    exact hsp.symm
  unfold CryptoGames.LibsignalSession.signalWireCodec
  dsimp only
  rw [htake, forgedWhisperBody_tryFrom]
  rfl

private theorem ratchetKeyAdmissible_of_parse {Pt : Type}
    (codec : CryptoGames.LibsignalSession.SignalMessageProtoCodec)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (w : Bytes)
    (hlen : 9 ≤ w.length) (h : CryptoGames.LibsignalSession.SignalHeader) (ct : Bytes)
    (hparse : (CryptoGames.LibsignalSession.signalWireCodec codec).parse
      (w.take (w.length - 8)) = some (h, ct))
    (h32 : w.length < 2 ^ 32) (T : Pt) (hdec : decT h.senderRatchetKey = some T)
    (henc : encT T = h.senderRatchetKey) :
    CryptoGames.Ratchet.LibsignalInst.ratchetKeyAdmissible codec decT encT w = true := by
  unfold CryptoGames.Ratchet.LibsignalInst.ratchetKeyAdmissible
  rw [ite_eq_right (by omega), hparse]
  dsimp only
  rw [decide_eq_true h32, hdec]
  simp [henc]

theorem bhInjOK_forgedWhisper (b : BitVec 8) :
    bhInjOK x25519DecT x25519EncT (forgedWhisper b) = true := by
  unfold bhInjOK CryptoVerification.E2E.shortCiphertext
  rw [bhDecodePreKeyMsgE_forgedWhisper, forgedWhisper_length]
  have h1 : decide (88 ≤ stdinCapBytes) = true := by
    rw [decide_eq_true_eq]; show 88 ≤ 1 <<< 20; omega
  have h2 : decide (88 < 2 ^ 32) = true := by
    rw [decide_eq_true_eq]; omega
  simp only [h1, h2, Bool.true_and, forgedWhisper, beq_self_eq_true, ↓reduceIte]
  exact ratchetKeyAdmissible_of_parse protoSignalCodec x25519DecT x25519EncT
    (forgedWhisperBody b) (by rw [forgedWhisperBody_length]; omega)
    (forgedSignalMessage b).header (forgedCiphertext b)
    (by rw [forgedWhisperBody_length]; exact signalWireCodec_parse_forged b)
    (by rw [forgedWhisperBody_length]; omega)
    ⟨forgedRatchetKey, isX25519SubgroupKey_forgedRatchetKey⟩
    x25519DecT_forgedRatchetKey rfl

/-! ## 2. Unconditional PKCS#7-Valid CBC Padding Byte -/

/-- Exact byte `b = (D k 0^128)[15] ⊕ 0x01` forcing the final plaintext byte of
`aesCbcDecrypt D k iv (forgedCiphertext b)` to `0x01` (valid 1-byte PKCS#7 padding). -/
@[expose] def winningPaddingByte (D : AesKey → Block → Block) (k : AesKey) : BitVec 8 :=
  (D k 0#128).extractLsb' 120 8 ^^^ 1#8

private theorem xor_xor_cancel_bv8 (x y : BitVec 8) : x ^^^ (x ^^^ y) = y := by
  rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

private theorem bytesToBlock_replicate_zero : ∀ k : ℕ,
    bytesToBlock (List.replicate k 0#8) = 0#128
  | 0 => rfl
  | k + 1 => by
      rw [List.replicate_succ]
      change (bytesToBlock (List.replicate k 0#8) <<< 8) ||| (0#8).zeroExtend 128 = 0#128
      rw [bytesToBlock_replicate_zero k]
      simp

private theorem chunks16_forgedCiphertext (b : BitVec 8) :
    chunks16 (forgedCiphertext b) =
      [bytesToBlock (List.replicate 15 0#8 ++ [b]), 0#128] := by
  unfold chunks16
  rw [forgedCiphertext_length]
  change [bytesToBlock (((forgedCiphertext b).drop 0).take 16),
          bytesToBlock (((forgedCiphertext b).drop 16).take 16)] = _
  have h1 : ((forgedCiphertext b).drop 0).take 16 = List.replicate 15 0#8 ++ [b] := by
    unfold forgedCiphertext
    rw [List.drop_zero, List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
  have h2 : ((forgedCiphertext b).drop 16).take 16 = List.replicate 16 0#8 := by
    unfold forgedCiphertext
    rw [List.drop_append_of_le_length (by simp)]
    simp
  rw [h1, h2, bytesToBlock_replicate_zero]

private theorem bytesToBlock_last_eq (b : BitVec 8) :
    bytesToBlock (List.replicate 15 0#8 ++ [b]) = b.zeroExtend 128 <<< 120 := by
  have hsh : ∀ (x : BitVec 128) (m n : ℕ), (x <<< m) <<< n = x <<< (m + n) := fun x m n => by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
    by_cases h1 : i < m + n
    · by_cases h2 : i < n
      · simp [h1, h2]
      · simp [h1, h2, show i - n < m by omega]
    · simp [h1, show ¬ i < n by omega, show ¬ i - n < m by omega, show i - n < 128 by omega, Nat.sub_sub, Nat.add_comm]
  have hstep : ∀ k : ℕ, bytesToBlock (List.replicate k 0#8 ++ [b]) = b.zeroExtend 128 <<< (8 * k) := fun k => by
    induction k with
    | zero => simp [bytesToBlock]
    | succ k ih =>
        rw [List.replicate_succ, List.cons_append]
        change (bytesToBlock (List.replicate k 0#8 ++ [b]) <<< 8) ||| (0#8).zeroExtend 128 = _
        rw [ih, show ∀ x : BitVec 128, (x <<< 8) ||| (0#8).zeroExtend 128 = x <<< 8 from fun _ => by simp, hsh, Nat.mul_succ]
  exact hstep 15

private theorem extractLsb'_120_bytesToBlock_last (b : BitVec 8) :
    (bytesToBlock (List.replicate 15 0#8 ++ [b])).extractLsb' 120 8 = b := by
  rw [bytesToBlock_last_eq]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [hi, show 120 + i < 128 by omega, show ¬ 120 + i < 120 by omega,
    show 120 + i - 120 = i by omega]

private theorem getLast?_blockToBytesLE_two (p0 p1 : Block) :
    (blockToBytesLE p0 ++ blockToBytesLE p1).getLast? = some (p1.extractLsb' 120 8) := by
  have hlen2 : (blockToBytesLE p1).length = 16 := by simp [blockToBytesLE]
  rw [List.getLast?_append_of_ne_nil _ (fun h => by simp [h] at hlen2), List.getLast?_eq_getElem?, hlen2]
  simp [blockToBytesLE]

private theorem drop_31_blockToBytesLE_two (p0 p1 : Block) :
    (blockToBytesLE p0 ++ blockToBytesLE p1).drop 31 = [p1.extractLsb' 120 8] := by
  have hlen1 : (blockToBytesLE p0).length = 16 := by simp [blockToBytesLE]
  have hlen2 : (blockToBytesLE p1).length = 16 := by simp [blockToBytesLE]
  rw [List.drop_append, hlen1, List.drop_eq_nil_of_le (by omega), List.nil_append]
  refine List.ext_getElem (by simp [hlen2]) fun i _ hi2 => ?_
  have : i = 0 := by simp at hi2; omega
  subst this; simp [blockToBytesLE]

/-- For EVERY block-cipher inverse `D`, key `k`, and IV `iv`, `forgedCiphertext
(winningPaddingByte D k)` passes CBC decryption with strict PKCS#7 unpadding. -/
theorem aesCbcDecrypt_forgedCiphertext_winning (D : AesKey → Block → Block)
    (k : AesKey) (iv : Block) :
    (aesCbcDecrypt D k iv (forgedCiphertext (winningPaddingByte D k))).isSome = true := by
  unfold aesCbcDecrypt cbcDecRaw
  have hne : forgedCiphertext (winningPaddingByte D k) ≠ [] := fun h => by
    have := congrArg List.length h; rw [forgedCiphertext_length] at this; cases this
  simp only [hne, forgedCiphertext_length, ne_eq, not_true_eq_false, or_self, ↓reduceIte,
    chunks16_forgedCiphertext, cbcDecryptBlocks, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  unfold pkcs7Unpad; rw [getLast?_blockToBytesLE_two]; dsimp only
  have hlast : ((D k 0#128 ^^^ bytesToBlock (List.replicate 15 0#8 ++ [winningPaddingByte D k])).extractLsb' 120 8) = 1#8 := by
    rw [BitVec.extractLsb'_xor, extractLsb'_120_bytesToBlock_last]; exact xor_xor_cancel_bv8 _ 1#8
  rw [hlast]
  have hlen : (blockToBytesLE (D k (bytesToBlock (List.replicate 15 0#8 ++ [winningPaddingByte D k])) ^^^ iv) ++
      blockToBytesLE (D k 0#128 ^^^ bytesToBlock (List.replicate 15 0#8 ++ [winningPaddingByte D k]))).length = 32 := by
    simp [blockToBytesLE]
  rw [hlen, show (1#8 : BitVec 8).toNat = 1 from rfl]
  simp only [show ¬ (1 = 0 ∨ 16 < 1 ∨ 32 < 1) by omega, ↓reduceIte,
    show 32 - 1 = 31 from rfl, drop_31_blockToBytesLE_two, hlast]; rfl

/-! ## 3. Deterministic Winning Byte for an Initiator `SessionState` -/

/-- Receiving chain key derived by Alice when decrypting `forgedWhisper b`: uses an existing
receiver chain for `forgedRatchetKey` if present, otherwise runs the receiving half-step of
`dh_ratchet_step` (completely independent of receive coins `rc`). -/
@[expose] noncomputable def forgedWhisperChainKey (s : SessionState Bytes) : ChainKey :=
  let rs : CryptoGames.LibsignalSession.RatchetState :=
    { rootKey := s.rootKey
      previousCounter := s.previousCounter
      senderChain := s.senderChain
      receiverChains := s.receiverChains
      maxForwardJumps := 2000 }
  match rs.findReceiverChainKey forgedRatchetKey with
  | .ok (some ck) => ck
  | _ =>
      match s.senderChain with
      | some sc =>
          match rootCreateChain realPEParams.C s.rootKey forgedRatchetKey
              sc.ratchetKey.privateKey with
          | .ok (_, ck) => ck
          | .error _ => ⟨0#256, 0#32⟩
      | none => ⟨0#256, 0#32⟩

/-- AES-256 cipher key derived by Alice when decrypting `forgedWhisper b` with SPQR salt `none`. -/
@[expose] noncomputable def forgedWhisperCipherKey (s : SessionState Bytes) : AesKey :=
  (((forgedWhisperChainKey s).messageKeys realPEParams.C.F).generateKeys
    realPEParams.C.F none).cipherKey

/-- Deterministic byte `v* : BitVec 8` (independent of receive coins `rc` and SPQR key `pqrKey`)
that forces `forgedWhisper v*` to pass AES-256-CBC PKCS#7 unpadding under `s`. -/
@[expose] noncomputable def forgedWhisperWinByte (s : SessionState Bytes) : BitVec 8 :=
  winningPaddingByte realPEParams.C.D (forgedWhisperCipherKey s)

/-! ## 4. Abstract Specifications for `Synthetic/Bug05` (`verify-mac-skip`) -/

/-- Total CLI runner specification capturing the 3 behaviors of `Synthetic/Bug05` exercised by the
Tier 2 attack:
1. `keygen <B> 8` matches `pqKeygenExpectedOutcome`;
2. `init <B> bundle` with `FsReadEquiv` framing matches `pqInitModel`;
3. Whisper `recv <B>` on `forgedWhisper (forgedWhisperWinByte g.session)` from an
   `pqInitModel`-produced Alice session (with `FsReadEquiv` framing) exits `0` for all receive
   coins `rc : BitVec 256`. -/
@[expose] def MutantVerifyMacSkipTotalSpec (run : CliRun) : Prop :=
  (∀ t : List.Vector (BitVec 8) (keygenTapeLen 8),
    run (pqKeygenInputs .B 8 t) = some (pqKeygenExpectedOutcome realPEParams .B 8 t)) ∧
  (∀ (X : UnreachedPqxdhPrimitives) (st : PqParty),
    PqxdhPartyInSpecDomain realPEParams st → st.party = .A → st.session = none →
    ∀ (b : PreKeyBundleFields) (t : List.Vector (BitVec 8) initiateTapeLen) (i₂ : Inputs),
      let i₁ := pqInitInputs realPEParams st b t
      InputsFsValid i₂ → i₁.argv = i₂.argv → i₁.stdin = i₂.stdin →
      FsReadEquiv (initFsState (cliProcessInputs i₁)) (initFsState (cliProcessInputs i₂)) →
      ∃ o₂, run i₂ = some o₂ ∧
        OutcomeDirReadEquiv (filesOf i₁.files) (filesOf i₂.files)
          (pqxdhExpectedOutcome realPEParams i₁ (pqInitModel X realPEParams st b t)) o₂) ∧
  (∀ (X : UnreachedPqxdhPrimitives) (st0 st : PqParty) (x : RecordExtras) (g : GhostState Bytes)
      (b : PreKeyBundleFields) (t : List.Vector (BitVec 8) initiateTapeLen),
    PqxdhPartyInSpecDomain realPEParams st0 → st0.party = .A → st0.session = none →
    pqInitModel X realPEParams st0 b t = some (some (st, [])) →
    st.session = some (x, g) →
    ∀ (rc : BitVec 256) (i₂ : Inputs),
      let c := forgedWhisper (forgedWhisperWinByte g.session)
      let i₁ := pqRecvInputs realPEParams st c rc
      InputsFsValid i₂ → i₁.argv = i₂.argv → i₁.stdin = i₂.stdin →
      FsReadEquiv (initFsState (cliProcessInputs i₁)) (initFsState (cliProcessInputs i₂)) →
      ∃ pt fs', run i₂ = some (.exited 0 pt fs'))

/-- Real-ELF specification for `Synthetic/Bug05` (`verify-mac-skip`) up to `SampleNTT` seed
divergence (`CliReachesSampleNttStuckKeygen elf`, `DEV-CLI22`): identical to
`MutantVerifyMacSkipTotalSpec` with `OutcomeOrExcusedAbort` on `keygen` and `init` (and `recv`
either exiting `0` or excused). -/
@[expose] def MutantVerifyMacSkipSpec (elf : ElfImage) : Prop :=
  (∀ t : List.Vector (BitVec 8) (keygenTapeLen 8),
    OutcomeOrExcusedAbort (CliReachesSampleNttStuckKeygen elf) (cliRun elf)
      (pqKeygenInputs .B 8 t) (· = pqKeygenExpectedOutcome realPEParams .B 8 t)) ∧
  (∀ (X : UnreachedPqxdhPrimitives) (st : PqParty),
    PqxdhPartyInSpecDomain realPEParams st → st.party = .A → st.session = none →
    ∀ (b : PreKeyBundleFields) (t : List.Vector (BitVec 8) initiateTapeLen) (i₂ : Inputs),
      let i₁ := pqInitInputs realPEParams st b t
      InputsFsValid i₂ → i₁.argv = i₂.argv → i₁.stdin = i₂.stdin →
      FsReadEquiv (initFsState (cliProcessInputs i₁)) (initFsState (cliProcessInputs i₂)) →
      OutcomeOrExcusedAbort (CliReachesSampleNttStuckKeygen elf) (cliRun elf) i₂
        (OutcomeDirReadEquiv (filesOf i₁.files) (filesOf i₂.files)
          (pqxdhExpectedOutcome realPEParams i₁ (pqInitModel X realPEParams st b t)))) ∧
  (∀ (X : UnreachedPqxdhPrimitives) (st0 st : PqParty) (x : RecordExtras) (g : GhostState Bytes)
      (b : PreKeyBundleFields) (t : List.Vector (BitVec 8) initiateTapeLen),
    PqxdhPartyInSpecDomain realPEParams st0 → st0.party = .A → st0.session = none →
    pqInitModel X realPEParams st0 b t = some (some (st, [])) →
    st.session = some (x, g) →
    ∀ (rc : BitVec 256) (i₂ : Inputs),
      let c := forgedWhisper (forgedWhisperWinByte g.session)
      let i₁ := pqRecvInputs realPEParams st c rc
      InputsFsValid i₂ → i₁.argv = i₂.argv → i₁.stdin = i₂.stdin →
      FsReadEquiv (initFsState (cliProcessInputs i₁)) (initFsState (cliProcessInputs i₂)) →
      OutcomeOrExcusedAbort (CliReachesSampleNttStuckKeygen elf) (cliRun elf) i₂
        (fun o => ∃ pt fs', o = .exited 0 pt fs'))

end BugInjection.Proofs.Computational.Tier2.VerifyMacSkipSpec
