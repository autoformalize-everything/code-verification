/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.CryptoGames.AEAD.HMACDefs
public import LibsignalBinary.Specifications.CryptoGames.Hash.Sha512
public import LibsignalBinary.Specifications.CryptoGames.Ratchet.LibsignalSession
public import LibsignalBinary.Specifications.Curve25519
public import LibsignalBinary.Specifications.LibsignalE2E.PqxdhModelLink
public import LibsignalBinary.Specifications.SignalSession.CliBinaryPq
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.CryptoHmacInit
import LibsignalBinary.Proofs.Crypto.Sha2.Sha512RoundDefs
import LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.PointCodec
import LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Phase4RefBridge
import LibsignalBinary.Proofs.SpecLemmas.LibsignalE2E.PqxdhModelLink

/-!
# Pure SHA-512, XEdDSA `sigVerify`, & `modelPrims` Soundness Bridges (`Protocol.CoreVerify2a`)

Defines the closed pure SHA-512 / XEdDSA model `publicKeyVerifySigPure`, the `AbiSpec`
`publicKeyVerifySigSpec` (`100%` `rfl`-identical to `Cli.ExtDepsProtocol1.publicKeyVerifySigSpec`),
streaming SHA-512 block-reduction and bitwise lemmas, and `publicKeyVerifySigPure_eq_modelPrims`
in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.CoreVerify2a

open Arm64
open AtomSep (SepProp Dfrac AbiSpec ptsTo)
open VerifiedLibraries.Common (
  edOrderL leBytesToNat natToLeBytes
  edBasepoint edAdd edNeg edSmul encodeEd fpInv recoverXEven
)
open CryptoGames.HMAC (toBEBytes)
open CryptoGames.SHA512 (beU64OfBytes sha512CompressBlock sha512CompressState)
open CryptoGames.LibsignalSession (PublicKey)
open CryptoVerification.E2E (
  UnreachedPqxdhPrimitives PEParams ofU8 toU8 u8Vec vecU8
  beWord sha512StateOf sha512StateBytesBE blockLevelPrims modelPrims
  modelPrims_sigVerify_eq_ref
)
open CryptoVerification.SignalSession (realPEParams)
open LibsignalBinary.Generated.Protocol (
  rNvMs3_NtCsam87zzszM7h_14libsignal_core5curveNtB5_9PublicKey16verify_signatureAtom
  rNvMs3_NtCsam87zzszM7h_14libsignal_core5curveNtB5_9PublicKey38verify_signature_for_multipart_messageAtom
  lanon_d16be24398b619b3a5fb8fd0d4ba14ff_2Atom
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (PublicKeyAt)
open LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto (
  montLiftEd sha512StateBytes chunks128
)
open LibsignalBinary.Proofs.Protocol.CryptoHmacInit (
  toBEBytes_8_length leBytes64_rev64_eq_toBEBytes_8
)
open LibsignalBinary.Proofs.Crypto.Sha2.Sha512RoundDefs (rev64_eq_beU64_leBytes64)
open LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.PointCodec (
  leBytesToNat_natToLeBytes_of_lt
)
open LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Phase4RefBridge (
  ofU8_toU8 toU8_length u8Vec_vecU8 u8Vec_toList_of_length
)

attribute [local irreducible] fpInv recoverXEven edSmul sha512CompressBlock

/-! ## 1. Symbols, Atoms, & Closed Pure SHA-512 / XEdDSA Model -/

/-- Mangled symbol for `<libsignal_core::curve::PublicKey>::verify_signature`. -/
@[expose] def publicKeyVerifySigSym : String :=
  "_RNvMs3_NtCsam87zzszM7h_14libsignal_core5curveNtB5_9PublicKey16verify_signature"

/-- Mangled symbol for `<libsignal_core::curve::PublicKey>::verify_signature_for_multipart_message`. -/
@[expose] def publicKeyVerifySigMultipartSym : String :=
  "_RNvMs3_NtCsam87zzszM7h_14libsignal_core5curveNtB5_9PublicKey38verify_signature_for_multipart_message"

abbrev publicKeyVerifySigAtom :=
  rNvMs3_NtCsam87zzszM7h_14libsignal_core5curveNtB5_9PublicKey16verify_signatureAtom

abbrev publicKeyVerifySigMultipartAtom :=
  rNvMs3_NtCsam87zzszM7h_14libsignal_core5curveNtB5_9PublicKey38verify_signature_for_multipart_messageAtom

abbrev sha512IvRoAtom :=
  lanon_d16be24398b619b3a5fb8fd0d4ba14ff_2Atom

/-- FIPS 180-4 §5.3.5 initial 8-word SHA-512 chaining state. -/
@[expose] def sha512IV : List.Vector (BitVec 64) 8 :=
  ⟨[0x6a09e667f3bcc908#64, 0xbb67ae8584caa73b#64,
    0x3c6ef372fe94f82b#64, 0xa54ff53a5f1d36f1#64,
    0x510e527fade682d1#64, 0x9b05688c2b3e6c1f#64,
    0x1f83d9abfb41bd6b#64, 0x5be0cd19137e2179#64], rfl⟩

/-- Big-endian 128-bit bit-length encoding (`8 * byteLen`) for SHA-512. -/
@[expose] def sha512BitLen128BE (byteLen : Nat) : List (BitVec 8) :=
  toBEBytes 8 (BitVec.ofNat 64 ((8 * byteLen) / 2 ^ 64)) ++
    toBEBytes 8 (BitVec.ofNat 64 (8 * byteLen))

/-- FIPS 180-4 §5.1.2 SHA-512 message padding to a multiple of 128 bytes. -/
@[expose] def sha512PadBytes (msg : List (BitVec 8)) : List (BitVec 8) :=
  let rem := (msg.length + 17) % 128
  let zeroPadLen := if rem == 0 then 0 else 128 - rem
  msg ++ [0x80#8] ++ List.replicate zeroPadLen 0#8 ++ sha512BitLen128BE msg.length

/-- Closed FIPS 180-4 SHA-512 64-byte digest over `List (BitVec 8)`. -/
@[expose] def sha512DigestBytes (msg : List (BitVec 8)) : List (BitVec 8) :=
  let pad := sha512PadBytes msg
  ((chunks128 (pad.length / 128) pad).foldl sha512CompressState sha512IV).toList.flatMap
    (toBEBytes 8)

/-- Final SHA-512 chaining state produced by `BlockBuffer` finalization from chaining state `st`,
trailing `< 128`-byte buffer `rem`, and total streamed byte count `totalBytes`. -/
@[expose] def sha512FinalizeState (st : List.Vector (BitVec 64) 8)
    (rem : List (BitVec 8)) (totalBytes : Nat) : List.Vector (BitVec 64) 8 :=
  if rem.length < 112 then
    sha512CompressState st
      (rem ++ [0x80#8] ++ List.replicate (111 - rem.length) 0#8 ++ sha512BitLen128BE totalBytes)
  else
    let st1 := sha512CompressState st
      (rem ++ [0x80#8] ++ List.replicate (127 - rem.length) 0#8)
    sha512CompressState st1 (List.replicate 112 0#8 ++ sha512BitLen128BE totalBytes)

/-- Closed pure XEdDSA `PublicKey::verify_signature` specification (`libsignal-core::curve`). -/
@[expose] def publicKeyVerifySigPure
    (pk : PublicKey) (msgBs sigBs : List (BitVec 8)) : Bool :=
  if sigBs.length == 64 && ((sigBs.getD 63 0#8 &&& 0x60#8) == 0#8) then
    match montLiftEd pk.bytes ((sigBs.getD 63 0#8) >>> 7) with
    | none => false
    | some Apt =>
      let capA := encodeEd Apt
      let capR := sigBs.take 32
      let sClamped := (sigBs.drop 32).take 31 ++ [sigBs.getD 63 0#8 &&& 0x7f#8]
      let hNat := leBytesToNat (sha512DigestBytes (capR ++ capA ++ msgBs)) % edOrderL
      let sNat := leBytesToNat sClamped % edOrderL
      encodeEd (edAdd (edSmul hNat (edNeg Apt)) (edSmul sNat edBasepoint)) == capR
  else false

/-! ## 2. Caller-Matched `AbiSpec`s (`rfl`-identical to `Cli.ExtDepsProtocol1`) -/

/-- `PublicKey::verify_signature(pk @ x0, msg @ x1/x2, sig @ x3/x4) -> bool`
(`100%` `rfl`-identical to `Cli.ExtDepsProtocol1.publicKeyVerifySigSpec`). -/
@[expose] def publicKeyVerifySigSpec
    (sigVerify : PublicKey → List (BitVec 8) → List (BitVec 8) → Bool)
    (heap : Nat → Nat → SepProp)
    (pkPtr msgPtr sigPtr : BitVec 64) (dqPk dqMsg dqSig : Dfrac)
    (pk : PublicKey) (msgBs sigBs : List (BitVec 8)) (pa sa stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = pkPtr ∧
      rb.x1 = msgPtr ∧ rb.x2 = BitVec.ofNat 64 msgBs.length ∧
      rb.x3 = sigPtr ∧ rb.x4 = BitVec.ofNat 64 sigBs.length ∧
      msgBs.length < 2 ^ 61 ∧ sigBs.length < 2 ^ 61 ∧
      msgPtr.toNat + msgBs.length ≤ 2 ^ 64 ∧ sigPtr.toNat + sigBs.length ≤ 2 ^ 64⌝ ∗
    PublicKeyAt pkPtr dqPk pk ∗ ptsTo msgPtr dqMsg msgBs ∗ ptsTo sigPtr dqSig sigBs ∗
    heap pa sa
  post := fun _ rb' =>
    ⌜rb'.x0 = if sigVerify pk msgBs sigBs then 1#64 else 0#64⌝ ∗
    PublicKeyAt pkPtr dqPk pk ∗ ptsTo msgPtr dqMsg msgBs ∗ ptsTo sigPtr dqSig sigBs ∗
    heap pa sa

#derive_abi_frames publicKeyVerifySigSpec

/-- `PublicKey::verify_signature_for_multipart_message` on a 1-element `&[msg]` slice array at
`partsPtr` (`x2 = 1#64`, `stackNeed := 1248 + 8192`). -/
@[expose] def publicKeyVerifySigMultipart1Spec (sha512Inv : SepProp)
    (pkPtr partsPtr msgPtr sigPtr : BitVec 64) (dqPk dqParts dqMsg dqSig : Dfrac)
    (pk : PublicKey) (msgBs sigBs : List (BitVec 8)) : AbiSpec where
  stackNeed := 1248 + 8192
  pre := fun rb =>
    ⌜rb.x0 = pkPtr ∧
      rb.x1 = partsPtr ∧ rb.x2 = 1#64 ∧
      rb.x3 = sigPtr ∧ rb.x4 = BitVec.ofNat 64 sigBs.length ∧
      partsPtr.toNat + 16 ≤ 2 ^ 64 ∧
      msgBs.length < 2 ^ 61 ∧ sigBs.length < 2 ^ 61 ∧
      msgPtr.toNat + msgBs.length ≤ 2 ^ 64 ∧ sigPtr.toNat + sigBs.length ≤ 2 ^ 64⌝ ∗
    PublicKeyAt pkPtr dqPk pk ∗
    ptsTo partsPtr dqParts
      (Arm64.leBytes64 msgPtr ++ Arm64.leBytes64 (BitVec.ofNat 64 msgBs.length)) ∗
    ptsTo msgPtr dqMsg msgBs ∗ ptsTo sigPtr dqSig sigBs ∗ sha512Inv
  post := fun _ rb' =>
    ⌜rb'.x0 = if publicKeyVerifySigPure pk msgBs sigBs then 1#64 else 0#64⌝ ∗
    PublicKeyAt pkPtr dqPk pk ∗
    ptsTo partsPtr dqParts
      (Arm64.leBytes64 msgPtr ++ Arm64.leBytes64 (BitVec.ofNat 64 msgBs.length)) ∗
    ptsTo msgPtr dqMsg msgBs ∗ ptsTo sigPtr dqSig sigBs ∗ sha512Inv

#derive_abi_frames publicKeyVerifySigMultipart1Spec

/-! ## 3. Pure SHA-512 Streaming, Padding, & Bitwise Lemmas -/

theorem sha512IvRo_bytes_eq : sha512IvRoAtom.bytes = sha512StateBytes sha512IV := rfl

theorem sha512BitLen128BE_length (n : Nat) : (sha512BitLen128BE n).length = 16 := by
  simp [sha512BitLen128BE, toBEBytes_8_length]

theorem sha512StateBytes_length (st : List.Vector (BitVec 64) 8) :
    (sha512StateBytes st).length = 64 := by
  rcases st with ⟨l, hl⟩
  rcases l with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | ⟨w5, _ | ⟨w6, _ | ⟨w7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try (exfalso; simp at hl; done)
  rfl

theorem sha512DigestBytes_length (msg : List (BitVec 8)) :
    (sha512DigestBytes msg).length = 64 := by
  unfold sha512DigestBytes
  set st := (chunks128 ((sha512PadBytes msg).length / 128) (sha512PadBytes msg)).foldl
    sha512CompressState sha512IV
  rcases st with ⟨l, hl⟩
  rcases l with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | ⟨w5, _ | ⟨w6, _ | ⟨w7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try (exfalso; simp at hl; done)
  simp [toBEBytes_8_length]

theorem chunks128_zero (bs : List (BitVec 8)) : chunks128 0 bs = [] := rfl

theorem chunks128_one {bs : List (BitVec 8)} (h : bs.length = 128) :
    chunks128 1 bs = [bs] := by
  unfold chunks128
  simp [List.range_succ, List.take_of_length_le (by omega : bs.length ≤ 128)]

theorem chunks128_append {bs1 bs2 : List (BitVec 8)} (n1 n2 : Nat)
    (h1 : bs1.length = 128 * n1) (_h2 : bs2.length = 128 * n2) :
    chunks128 (n1 + n2) (bs1 ++ bs2) = chunks128 n1 bs1 ++ chunks128 n2 bs2 := by
  unfold chunks128
  rw [List.range_add, List.map_append, List.map_map]
  congr 1
  · refine List.map_congr_left fun i hi => ?_
    rw [List.mem_range] at hi
    rw [List.drop_append_of_le_length (by omega),
        List.take_append_of_le_length (by simp [h1]; omega)]
  · refine List.map_congr_left fun i _hi => ?_
    dsimp only [Function.comp]
    rw [Nat.mul_add, ← h1, List.drop_append,
        List.drop_eq_nil_of_le (by omega), List.nil_append, Nat.add_sub_cancel_left]

theorem sha512Streaming_eq_sha512DigestBytes (data : List (BitVec 8)) :
    let nblk := data.length / 128
    let stMid := (chunks128 nblk (data.take (128 * nblk))).foldl sha512CompressState sha512IV
    (sha512FinalizeState stMid (data.drop (128 * nblk)) data.length).toList.flatMap (toBEBytes 8) =
      sha512DigestBytes data := by
  dsimp only
  set nblk := data.length / 128
  set pos := data.length % 128 with hpos_def
  set pref := data.take (128 * nblk)
  set rem := data.drop (128 * nblk)
  have hdata_eq : data = pref ++ rem := (List.take_append_drop (128 * nblk) data).symm
  have hpref_len : pref.length = 128 * nblk := by simp [pref]; omega
  have hrem_len : rem.length = pos := by simp [rem, nblk, pos]; omega
  unfold sha512DigestBytes sha512PadBytes sha512FinalizeState
  dsimp only
  have hmod128 : (data.length + 17) % 128 = (pos + 17) % 128 := by omega
  rw [hmod128]
  by_cases h112 : rem.length < 112
  · simp only [h112, ↓reduceIte]
    have hpos112 : pos < 112 := by omega
    have hzpad1 : (if (pos + 17) % 128 == 0 then 0 else 128 - (pos + 17) % 128) =
        111 - rem.length := by
      by_cases hp111 : pos = 111
      · rw [hp111]; simp [hrem_len, hp111]
      · have hr_mod : (pos + 17) % 128 = pos + 17 := Nat.mod_eq_of_lt (by omega)
        have hne0 : ((pos + 17 == 0) = false) := beq_eq_false_iff_ne.mpr (by omega)
        rw [hr_mod]; simp only [hne0, Bool.false_eq_true, ↓reduceIte]; omega
    rw [hzpad1]
    set blk := rem ++ [0x80#8] ++ List.replicate (111 - rem.length) 0#8 ++ sha512BitLen128BE data.length
    have hblk_len : blk.length = 128 := by simp [blk, sha512BitLen128BE_length]; omega
    have hpad_eq : data ++ [0x80#8] ++ List.replicate (111 - rem.length) 0#8 ++
        sha512BitLen128BE data.length = pref ++ blk := by
      rw [show data ++ [0x80#8] = (pref ++ rem) ++ [0x80#8] by rw [hdata_eq]]
      simp [blk, List.append_assoc]
    rw [hpad_eq]
    have hpad_div : (pref ++ blk).length / 128 = nblk + 1 := by
      rw [List.length_append, hpref_len, hblk_len]; omega
    rw [hpad_div, chunks128_append nblk 1 hpref_len hblk_len, chunks128_one hblk_len,
        List.foldl_append, List.foldl_cons, List.foldl_nil]
  · simp only [h112, ↓reduceIte]
    have hpos_ge : 112 ≤ pos := by omega
    have hpos_lt : pos < 128 := Nat.mod_lt _ (by decide)
    have hzpad : (if (pos + 17) % 128 == 0 then 0 else 128 - (pos + 17) % 128) =
        (127 - rem.length) + 112 := by
      have hr : (pos + 17) % 128 = pos - 111 := by
        have hd : pos + 17 = (pos - 111) + 128 * 1 := by omega
        rw [hd, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      rw [hr]
      have hnz : ((pos - 111 == 0) = false) := beq_eq_false_iff_ne.mpr (by omega)
      simp only [hnz, Bool.false_eq_true, ↓reduceIte]; omega
    rw [hzpad]
    set blk1 := rem ++ [0x80#8] ++ List.replicate (127 - rem.length) 0#8
    set blk2 := List.replicate 112 0#8 ++ sha512BitLen128BE data.length
    have hblk1_len : blk1.length = 128 := by simp [blk1]; omega
    have hblk2_len : blk2.length = 128 := by simp [blk2, sha512BitLen128BE_length]
    have hpad_eq : data ++ [0x80#8] ++ List.replicate ((127 - rem.length) + 112) 0#8 ++
        sha512BitLen128BE data.length = pref ++ (blk1 ++ blk2) := by
      rw [show data ++ [0x80#8] = (pref ++ rem) ++ [0x80#8] by rw [hdata_eq], List.replicate_add]
      simp [blk1, blk2, List.append_assoc]
    rw [hpad_eq]
    have hpad_div : (pref ++ (blk1 ++ blk2)).length / 128 = nblk + (1 + 1) := by
      rw [List.length_append, List.length_append, hpref_len, hblk1_len, hblk2_len]; omega
    rw [hpad_div,
        chunks128_append nblk (1 + 1) hpref_len (by rw [List.length_append, hblk1_len, hblk2_len]),
        chunks128_append 1 1 hblk1_len hblk2_len,
        chunks128_one hblk1_len, chunks128_one hblk2_len,
        List.foldl_append, List.foldl_append, List.foldl_cons, List.foldl_nil,
        List.foldl_cons, List.foldl_nil]

theorem sha512Stream0_ge64_eq {capR capA msgBs : List (BitVec 8)}
    (hR : capR.length = 32) (hA : capA.length = 32) (hmsg : 64 ≤ msgBs.length)
    (st0 : List.Vector (BitVec 64) 8) :
    let data := capR ++ capA ++ msgBs
    let nb := (msgBs.length - 64) / 128
    let nblk := data.length / 128
    nblk = 1 + nb ∧
      (chunks128 nb ((msgBs.drop 64).take (128 * nb))).foldl sha512CompressState
          (sha512CompressState st0 (capR ++ capA ++ msgBs.take 64)) =
        (chunks128 nblk (data.take (128 * nblk))).foldl sha512CompressState st0 ∧
      (msgBs.drop 64).drop (128 * nb) = data.drop (128 * nblk) := by
  dsimp only
  set data := capR ++ capA ++ msgBs
  set nb := (msgBs.length - 64) / 128
  have hd_len : data.length = 128 + (msgBs.length - 64) := by simp [data, hR, hA]; omega
  have hnblk : data.length / 128 = 1 + nb := by
    rw [hd_len]
    have h1 : 128 + (msgBs.length - 64) = (msgBs.length - 64) + 128 * 1 := by omega
    rw [h1, Nat.add_mul_div_left _ _ (by decide : 0 < 128)]; omega
  have hblk0_len : (capR ++ capA ++ msgBs.take 64).length = 128 := by simp [hR, hA]; omega
  have hmid_len : ((msgBs.drop 64).take (128 * nb)).length = 128 * nb := by simp; omega
  have hdata_split : data = (capR ++ capA ++ msgBs.take 64) ++ msgBs.drop 64 := by
    dsimp only [data]
    rw [List.append_assoc (capR ++ capA) (msgBs.take 64) (msgBs.drop 64), List.take_append_drop]
  have htake_eq : data.take (128 * (1 + nb)) =
      (capR ++ capA ++ msgBs.take 64) ++ (msgBs.drop 64).take (128 * nb) := by
    rw [hdata_split, show 128 * (1 + nb) = 128 + 128 * nb by omega, List.take_append,
        hblk0_len, List.take_of_length_le (by omega), Nat.add_sub_cancel_left]
  have hdrop_eq : data.drop (128 * (1 + nb)) = (msgBs.drop 64).drop (128 * nb) := by
    rw [hdata_split, show 128 * (1 + nb) = 128 + 128 * nb by omega,
        List.drop_append, List.drop_eq_nil_of_le (by omega), hblk0_len,
        List.nil_append, Nat.add_sub_cancel_left]
  refine ⟨hnblk, ?_, by rw [hnblk, hdrop_eq]⟩
  rw [hnblk, htake_eq, chunks128_append 1 nb (by simpa using hblk0_len) hmid_len,
      chunks128_one hblk0_len, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem eor127_of_lt128 {pos : Nat} (hpos : pos < 128) :
    (BitVec.ofNat 8 pos).zeroExtend 64 ^^^ 127#64 = BitVec.ofNat 64 (127 - pos) := by
  interval_cases pos <;> decide

theorem bv_lsr7_eq {n : Nat} (hn : n < 2 ^ 61) :
    BitVec.ofNat 64 n >>> 7 = BitVec.ofNat 64 (n / 128) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]; omega

theorem bv_and_mod128_eq {n : Nat} (_hn : n < 2 ^ 61) :
    BitVec.ofNat 64 n &&& 0x7f#64 = BitVec.ofNat 64 (n % 128) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  change (n % 2 ^ 64) &&& (2 ^ 7 - 1) = (n % 128) % 2 ^ 64
  rw [Nat.and_two_pow_sub_one_eq_mod]
  have h1 : (n % 2 ^ 64) % 128 = n % 128 := Nat.mod_mod_of_dvd n (by decide)
  rw [h1, Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))]

theorem bv_and_align128_eq {n : Nat} (hn : n < 2 ^ 61) :
    BitVec.ofNat 64 n &&& 0x7fffffffffffff80#64 = BitVec.ofNat 64 (128 * (n / 128)) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hm : ∀ k < 64, (0x7fffffffffffff80#64 : BitVec 64).getLsbD k = decide (7 ≤ k ∧ k < 63) :=
    fun k hk => by interval_cases k <;> decide
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_ofNat, hm i hi, hi, decide_true, Bool.true_and]
  by_cases h7 : i < 7
  · simp only [show ¬(7 ≤ i ∧ i < 63) by omega, decide_false, Bool.and_false]
    rw [Nat.testBit_eq_decide_div_mod_eq]; interval_cases i <;> (simp; omega)
  · by_cases h63 : i < 63
    · rw [show decide (7 ≤ i ∧ i < 63) = true by simp [show 7 ≤ i by omega, h63], Bool.and_true]
      conv_lhs => rw [show n = n % 128 + (n / 128) * 2 ^ 7 by omega, Nat.testBit_eq_decide_div_mod_eq]
      conv_rhs => rw [show 128 * (n / 128) = 0 + (n / 128) * 2 ^ 7 by omega,
                      Nat.testBit_eq_decide_div_mod_eq]
      rw [show 2 ^ i = 2 ^ 7 * 2 ^ (i - 7) by rw [← Nat.pow_add]; congr 1; omega,
          ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
          Nat.add_mul_div_right _ _ (by decide : 0 < 2 ^ 7),
          Nat.add_mul_div_right _ _ (by decide : 0 < 2 ^ 7),
          Nat.div_eq_of_lt (by omega : n % 128 < 2 ^ 7),
          Nat.div_eq_of_lt (by decide : 0 < 2 ^ 7), Nat.zero_add]
    · have hi63 : i = 63 := by omega
      subst hi63; simp only [show ¬(7 ≤ 63 ∧ 63 < 63) by omega, decide_false, Bool.and_false]
      exact (Nat.testBit_lt_two_pow (by omega : 128 * (n / 128) < 2 ^ 63)).symm

theorem bitlen512_orr_eq {nblk pos : Nat} (hpos : pos < 128) :
    (BitVec.ofNat 64 nblk <<< 10) |||
      (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 8 pos))) <<< 3) =
      BitVec.ofNat 64 (8 * (128 * nblk + pos)) := by
  have hp_eq : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 8 pos))) =
      BitVec.ofNat 64 pos := by interval_cases pos <;> decide
  rw [hp_eq]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat, hi, decide_true,
    Bool.true_and]
  by_cases h10 : i < 10
  · simp only [h10, decide_true, Bool.not_true, Bool.false_and, Bool.false_or]
    rw [show 8 * (128 * nblk + pos) = 8 * pos + nblk * 1024 by omega,
        Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    interval_cases i <;> (simp; omega)
  · simp only [h10, show ¬(i < 3) by omega, decide_false, Bool.not_false, Bool.true_and]
    have hpos_z : pos.testBit (i - 3) = false := Nat.testBit_lt_two_pow
      (lt_of_lt_of_le (by omega : pos < 2 ^ 7) (Nat.pow_le_pow_right (by decide) (by omega)))
    simp only [hpos_z, Bool.and_false, Bool.or_false, show i - 10 < 64 by omega, decide_true,
      Bool.true_and]
    rw [show 8 * (128 * nblk + pos) = 8 * pos + nblk * 2 ^ 10 by omega,
        Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
        show 2 ^ i = 2 ^ 10 * 2 ^ (i - 10) by rw [← Nat.pow_add]; congr 1; omega,
        ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (by decide : 0 < 2 ^ 10),
        Nat.div_eq_of_lt (by omega : 8 * pos < 2 ^ 10), Nat.zero_add]

theorem bitlen512_extr_eq {nblk pos : Nat} (hnblk : nblk < 2 ^ 64) (hpos : pos < 128) :
    BitVec.extractLsb' 54 64 (0#64 ++ BitVec.ofNat 64 nblk) =
      BitVec.ofNat 64 ((8 * (128 * nblk + pos)) / 2 ^ 64) := by
  have hex : BitVec.extractLsb' 54 64 (0#64 ++ BitVec.ofNat 64 nblk) = BitVec.ofNat 64 nblk >>> 54 := by
    generalize BitVec.ofNat 64 nblk = w
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append, Nat.add_comm 54 i]
    by_cases h10 : i + 54 < 64
    · simp [hi, h10]
    · simp [hi, h10, BitVec.getLsbD_of_ge w (i + 54) (by omega)]
  rw [hex]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnblk, Nat.shiftRight_eq_div_pow]
  have hdiv : (8 * (128 * nblk + pos)) / 2 ^ 64 = nblk / 2 ^ 54 := by
    rw [show 8 * (128 * nblk + pos) = 8 * pos + nblk * 2 ^ 10 by omega,
        show (2 ^ 64 : Nat) = 2 ^ 10 * 2 ^ 54 by decide,
        ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (by decide : 0 < 2 ^ 10),
        Nat.div_eq_of_lt (by omega : 8 * pos < 2 ^ 10), Nat.zero_add]
  rw [hdiv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-! ## 4. XEdDSA Scalar Bounds & `modelPrims` Soundness Bridge -/

private theorem bv8_7f_lt_32_aux : ∀ hi lo : Fin 16,
    let b := BitVec.ofNat 8 (16 * hi.val + lo.val)
    decide (BitVec.zeroExtend 32 b &&& 0x7f#32 < 0x20#32) = ((b &&& 0x60#8) == 0#8) := by decide

theorem bv8_7f_lt_32_eq_mask60 (b : BitVec 8) :
    decide (BitVec.zeroExtend 32 b &&& BitVec.truncate 32 127#64 < BitVec.truncate 32 32#64) =
      ((b &&& 0x60#8) == 0#8) := by
  have hlt := b.isLt
  have hb : BitVec.ofNat 8 b.toNat = b :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt])
  have h1 := bv8_7f_lt_32_aux ⟨b.toNat / 16, by omega⟩ ⟨b.toNat % 16, by omega⟩
  dsimp only at h1; rw [Nat.div_add_mod, hb] at h1; exact h1

theorem leBytesToNat_natToLeBytes_mod_edOrderL (x : Nat) :
    leBytesToNat (natToLeBytes 32 (x % edOrderL)) = x % edOrderL ∧
      leBytesToNat (natToLeBytes 32 (x % edOrderL)) < 2 ^ 255 := by
  have hl_pos : 0 < edOrderL := by unfold edOrderL; decide
  have hl_255 : edOrderL < 2 ^ 255 := by unfold edOrderL; decide
  have hl_256 : edOrderL < 256 ^ 32 := by unfold edOrderL; decide
  have hmod : x % edOrderL < edOrderL := Nat.mod_lt x hl_pos
  have heq := leBytesToNat_natToLeBytes_of_lt (len := 32) (Nat.lt_trans hmod hl_256)
  exact ⟨heq, heq.symm ▸ Nat.lt_trans hmod hl_255⟩

private theorem rev64_involutive (w : BitVec 64) : rev64 (rev64 w) = w := by
  have hlo {n : Nat} (hi : BitVec n) (lo : BitVec 8) : (hi ++ lo).extractLsb' 0 8 = lo := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi8; simp [BitVec.getLsbD_append, hi8]
  have hhi {n : Nat} (hi : BitVec n) (lo : BitVec 8) (s : Nat) (hs : 8 ≤ s) :
      (hi ++ lo).extractLsb' s 8 = hi.extractLsb' (s - 8) 8 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi8
    simp [BitVec.getLsbD_append, hi8, show ¬(s + i < 8) by omega, show s + i - 8 = s - 8 + i by omega]
  have hself (b : BitVec 8) : b.extractLsb' 0 8 = b := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi8; simp [hi8]
  conv_lhs =>
    unfold rev64; dsimp only
    repeat first | rw [hlo] | rw [hhi _ _ _ (by omega)] | rw [hself]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  repeat rw [BitVec.getLsbD_append]
  interval_cases i <;> simp

private theorem beWord64_toBEBytes8 (w : BitVec 64) :
    beWord 64 (toBEBytes 8 w) 0 = w := by
  rw [← leBytes64_rev64_eq_toBEBytes_8]
  have hlen : (Arm64.leBytes64 (rev64 w)).length = 8 := rfl
  unfold beWord
  simp only [Nat.zero_mul, List.drop_zero, show 64 / 8 = 8 from rfl,
    List.take_of_length_le (by omega : (Arm64.leBytes64 (rev64 w)).length ≤ 8)]
  change beU64OfBytes (Arm64.leBytes64 (rev64 w)) = w
  rw [← rev64_eq_beU64_leBytes64, rev64_involutive]

private theorem beWord64_flatMap_toBEBytes8 :
    ∀ (ws : List (BitVec 64)) (k : Nat) (hk : k < ws.length),
      beWord 64 (ws.flatMap (toBEBytes 8)) k = ws[k]
  | [], _, hk => absurd hk (Nat.not_lt_zero _)
  | w :: rest, 0, _ => by
    have hl8 : (toBEBytes 8 w).length = 8 := toBEBytes_8_length w
    have hbw := beWord64_toBEBytes8 w
    unfold beWord at hbw ⊢
    simp only [List.flatMap_cons, Nat.zero_mul, List.drop_zero, show 64 / 8 = 8 from rfl] at hbw ⊢
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    rw [List.take_of_length_le (by omega)] at hbw
    exact hbw
  | w :: rest, k + 1, hk => by
    have hl8 : (toBEBytes 8 w).length = 8 := toBEBytes_8_length w
    have ih := beWord64_flatMap_toBEBytes8 rest k (Nat.lt_of_succ_lt_succ hk)
    unfold beWord at ih ⊢
    simp only [List.flatMap_cons, show 64 / 8 = 8 from rfl] at ih ⊢
    rw [show (k + 1) * 8 = (toBEBytes 8 w).length + k * 8 by omega,
      List.drop_append, List.drop_eq_nil_of_le (Nat.le_add_right _ _), List.nil_append,
      Nat.add_sub_cancel_left]
    exact ih

private theorem sha512StateOf_sha512StateBytesBE (st : List.Vector (BitVec 64) 8) :
    sha512StateOf (sha512StateBytesBE st) = st := by
  rcases st with ⟨l, hl⟩
  rcases l with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | ⟨w5, _ | ⟨w6, _ | ⟨w7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try (exfalso; simp at hl; done)
  apply Subtype.ext
  unfold sha512StateOf sha512StateBytesBE
  rw [ofU8_toU8]
  dsimp only [List.Vector.ofFn, List.ofFn, Fin.val_zero, Fin.val_succ, List.Vector.cons_val,
    List.Vector.nil, List.Vector.toList, Nat.reduceAdd]
  let ws : List (BitVec 64) := [w0, w1, w2, w3, w4, w5, w6, w7]
  have hws : ws.length = 8 := hl
  have h := beWord64_flatMap_toBEBytes8 ws
  exact congrArg₂ List.cons (h 0 (by omega))
    (congrArg₂ List.cons (h 1 (by omega))
      (congrArg₂ List.cons (h 2 (by omega))
        (congrArg₂ List.cons (h 3 (by omega))
          (congrArg₂ List.cons (h 4 (by omega))
            (congrArg₂ List.cons (h 5 (by omega))
              (congrArg₂ List.cons (h 6 (by omega))
                (congrArg₂ List.cons (h 7 (by omega)) rfl)))))))

private theorem sha512InitState_eq :
    SignalPqxdh.sha512InitState = sha512StateBytesBE sha512IV := by decide

private theorem sha512StateBytesBE_length (st : List.Vector (BitVec 64) 8) :
    (sha512StateBytesBE st).length = 64 := by
  rcases st with ⟨l, hl⟩
  rcases l with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | ⟨w5, _ | ⟨w6, _ | ⟨w7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try (exfalso; simp at hl; done)
  simp [sha512StateBytesBE, toU8_length, toBEBytes_8_length]

private theorem fitBytesRef_of_len64 {bs : List UInt8} (h : bs.length = 64) :
    SignalPqxdh.fitBytesRef 64 bs = bs := by
  unfold SignalPqxdh.fitBytesRef; simp [h]

private theorem sha512Pad_toU8_eq {data : List (BitVec 8)} (hbit : 8 * data.length < 2 ^ 64) :
    SignalPqxdh.sha512Pad (toU8 data) = toU8 (sha512PadBytes data) := by
  unfold SignalPqxdh.sha512Pad sha512PadBytes
  rw [toU8_length]
  have hrep : ∀ n, List.replicate n (0 : UInt8) = toU8 (List.replicate n 0#8) := fun n => by
    simp [toU8]
  have hlen128 : SignalPqxdh.encodeBitLen128BE data.length =
      toU8 (sha512BitLen128BE data.length) := by
    unfold SignalPqxdh.encodeBitLen128BE sha512BitLen128BE
    rw [Nat.div_eq_of_lt hbit]
    have hz8 : toU8 (toBEBytes 8 0#64) = List.replicate 8 (0 : UInt8) := rfl
    have hlo : SignalPqxdh.encodeBitLen64BE data.length =
        toU8 (toBEBytes 8 (BitVec.ofNat 64 (8 * data.length))) := by
      unfold SignalPqxdh.encodeBitLen64BE
      rcases h : (data.length.toUInt64 * 8) with ⟨w⟩
      have hw : w = BitVec.ofNat 64 (8 * data.length) := by
        have hu := (congrArg UInt64.toBitVec h).symm
        rw [UInt64.toBitVec_mul] at hu
        change w = BitVec.ofNat 64 data.length * BitVec.ofNat 64 8 at hu
        rwa [← BitVec.ofNat_mul, Nat.mul_comm] at hu
      subst hw
      have hsh (v : BitVec 64) (sv : BitVec 64) (s : Nat) (hsv : sv.toNat = s) (hs : s + 8 ≤ 64) :
          UInt8.ofBitVec ((v >>> sv &&& 0xFF#64).setWidth 8) =
            UInt8.ofBitVec (v.extractLsb' s 8) := by
        apply congrArg UInt8.ofBitVec
        ext i hi
        have hff : (255#8)[i] = true := by revert i hi; decide
        simp [hsv, show s + i < 64 by omega, hff]
      change [UInt8.ofBitVec ((_ >>> 56#64 &&& 0xFF#64).setWidth 8),
              UInt8.ofBitVec ((_ >>> 48#64 &&& 0xFF#64).setWidth 8),
              UInt8.ofBitVec ((_ >>> 40#64 &&& 0xFF#64).setWidth 8),
              UInt8.ofBitVec ((_ >>> 32#64 &&& 0xFF#64).setWidth 8),
              UInt8.ofBitVec ((_ >>> 24#64 &&& 0xFF#64).setWidth 8),
              UInt8.ofBitVec ((_ >>> 16#64 &&& 0xFF#64).setWidth 8),
              UInt8.ofBitVec ((_ >>>  8#64 &&& 0xFF#64).setWidth 8),
              UInt8.ofBitVec ((_           &&& 0xFF#64).setWidth 8)] =
        [_, _, _, _, _, _, _, _]
      rw [hsh _ 56#64 56 rfl (by decide), hsh _ 48#64 48 rfl (by decide),
          hsh _ 40#64 40 rfl (by decide), hsh _ 32#64 32 rfl (by decide),
          hsh _ 24#64 24 rfl (by decide), hsh _ 16#64 16 rfl (by decide),
          hsh _  8#64  8 rfl (by decide),
          show (BitVec.ofNat 64 (8 * data.length) &&& 0xFF#64).setWidth 8 =
            (BitVec.ofNat 64 (8 * data.length) >>> 0#64 &&& 0xFF#64).setWidth 8 by simp,
          hsh _  0#64  0 rfl (by decide)]
      rfl
    simp only [toU8, List.map_append] at hz8 hlo ⊢
    exact congrArg₂ List.append hz8.symm hlo
  simp only [toU8, List.map_append, List.map_cons, List.map_nil] at hrep hlen128 ⊢
  rw [hrep, hlen128]; rfl

private theorem sha512Ref_toU8_eq (X : UnreachedPqxdhPrimitives) (W : PEParams)
    (hF512 : W.Q.F512 = sha512CompressState)
    {data : List (BitVec 8)} (hbit : 8 * data.length < 2 ^ 64) :
    SignalPqxdh.sha512Ref (blockLevelPrims X W) (toU8 data) = toU8 (sha512DigestBytes data) := by
  unfold SignalPqxdh.sha512Ref sha512DigestBytes
  rw [sha512Pad_toU8_eq hbit, sha512InitState_eq]
  set pad := sha512PadBytes data
  have hchunks : SignalPqxdh.chunkBlocks 128 (toU8 pad) =
      (chunks128 (pad.length / 128) pad).map toU8 := by
    unfold SignalPqxdh.chunkBlocks chunks128
    rw [toU8_length, List.map_map]
    refine List.map_congr_left fun i _ => ?_
    simp [toU8, List.map_drop, List.map_take, Nat.mul_comm]
  dsimp only
  rw [hchunks]
  have hfold : ∀ (blks : List (List (BitVec 8))) (st : List.Vector (BitVec 64) 8),
      (blks.map toU8).foldl (SignalPqxdh.sha512Step (blockLevelPrims X W)) (sha512StateBytesBE st) =
        sha512StateBytesBE (blks.foldl sha512CompressState st) := by
    intro blks
    induction blks with
    | nil => intro st; rfl
    | cons b bs ih =>
      intro st
      simp only [List.map_cons, List.foldl_cons]
      have hstep : SignalPqxdh.sha512Step (blockLevelPrims X W) (sha512StateBytesBE st) (toU8 b) =
          sha512StateBytesBE (sha512CompressState st b) := by
        unfold SignalPqxdh.sha512Step
        rw [fitBytesRef_of_len64 (sha512StateBytesBE_length st)]
        change SignalPqxdh.fitBytesRef 64
          (sha512StateBytesBE (W.Q.F512 (sha512StateOf (sha512StateBytesBE st)) (ofU8 (toU8 b)))) = _
        rw [hF512, sha512StateOf_sha512StateBytesBE, ofU8_toU8,
            fitBytesRef_of_len64 (sha512StateBytesBE_length _)]
      rw [hstep, ih]
  rw [hfold, fitBytesRef_of_len64 (sha512StateBytesBE_length _)]
  rfl

private theorem toU8_beq_eq (a b : List (BitVec 8)) :
    (toU8 a == toU8 b) = (a == b) := by
  cases h : (a == b)
  · have hne : a ≠ b := beq_eq_false_iff_ne.mp h
    refine beq_eq_false_iff_ne.mpr fun hc => hne ?_
    have h1 := congrArg ofU8 hc
    rwa [ofU8_toU8, ofU8_toU8] at h1
  · rw [beq_iff_eq.mp h, beq_self_eq_true]

/-- Exact equivalence between `publicKeyVerifySigPure` and `(modelPrims X W).sigVerify` for any
`W : PEParams` with `W.Q.F512 = sha512CompressState` and `64 + msgBs.length < 2 ^ 61`. -/
theorem publicKeyVerifySigPure_eq_modelPrims
    (X : UnreachedPqxdhPrimitives) (W : PEParams)
    (hF512 : W.Q.F512 = sha512CompressState)
    (pk : PublicKey) (msgBs sigBs : List (BitVec 8))
    (hlen : 64 + msgBs.length < 2 ^ 61) :
    publicKeyVerifySigPure pk msgBs sigBs =
      (modelPrims X W).sigVerify (vecU8 pk.bytes) (toU8 msgBs) (toU8 sigBs) := by
  rw [modelPrims_sigVerify_eq_ref]
  unfold SignalPqxdh.xeddsaVerifyRef publicKeyVerifySigPure
  have hpk_len : ((vecU8 pk.bytes).length == 32) = true := by simp [vecU8, toU8_length]
  have hsig_len : ((toU8 sigBs).length == 64) = (sigBs.length == 64) := by rw [toU8_length]
  rw [hpk_len, Bool.true_and, hsig_len]
  by_cases hs64 : sigBs.length = 64
  · have hs64b : (sigBs.length == 64) = true := by simp [hs64]
    have hget63 : (toU8 sigBs).getD 63 0 = ⟨sigBs.getD 63 0#8⟩ := by
      simp [toU8, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by simp [hs64] : 63 < (List.map UInt8.ofBitVec sigBs).length),
            List.getElem?_eq_getElem (by omega : 63 < sigBs.length)]
    have hmask : (((toU8 sigBs).getD 63 0 &&& 0x60) == 0) =
        ((sigBs.getD 63 0#8 &&& 0x60#8) == 0#8) := by
      rw [hget63]
      cases h : (sigBs.getD 63 0#8 &&& 0x60#8 == 0#8)
      · simp only [beq_eq_false_iff_ne] at h ⊢
        intro hc; exact h (congrArg UInt8.toBitVec hc)
      · simp only [beq_iff_eq] at h ⊢
        exact congrArg UInt8.ofBitVec h
    rw [hs64b, Bool.true_and, hmask]
    cases hm60 : (sigBs.getD 63 0#8 &&& 0x60#8 == 0#8)
    · simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    · simp only [Bool.and_true, ↓reduceIte]
      have hsign : (((toU8 sigBs).getD 63 0 &&& 0x80) >>> 7).toBitVec =
          (sigBs.getD 63 0#8) >>> 7 := by
        rw [hget63]
        change ((sigBs.getD 63 0#8 &&& 0x80#8) >>> 7) = (sigBs.getD 63 0#8) >>> 7
        have haux : ∀ hi lo : Fin 16,
            let b := BitVec.ofNat 8 (16 * hi.val + lo.val)
            ((b &&& 0x80#8) >>> 7) = (b >>> 7) := by decide
        have hb : BitVec.ofNat 8 (sigBs.getD 63 0#8).toNat = sigBs.getD 63 0#8 :=
          BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (sigBs.getD 63 0#8).isLt])
        have h1 := haux ⟨(sigBs.getD 63 0#8).toNat / 16, by have := (sigBs.getD 63 0#8).isLt; omega⟩
                        ⟨(sigBs.getD 63 0#8).toNat % 16, by omega⟩
        dsimp only at h1; rw [Nat.div_add_mod, hb] at h1; exact h1
      have hmont_eq : (modelPrims X W).montToEd (vecU8 pk.bytes)
          (((toU8 sigBs).getD 63 0 &&& 0x80) >>> 7) =
          montLiftEd pk.bytes ((sigBs.getD 63 0#8) >>> 7) := by
        change SignalPqxdh.montLiftEd (u8Vec 32 (vecU8 pk.bytes)).toList
            (((toU8 sigBs).getD 63 0 &&& 0x80) >>> 7).toBitVec = _
        rw [u8Vec_vecU8, hsign]
        unfold SignalPqxdh.montLiftEd montLiftEd
        have htake : pk.bytes.toList.take 32 = pk.bytes.toList :=
          List.take_of_length_le (by simp [pk.bytes.toList_length])
        rw [htake]
      rw [hmont_eq]
      cases hlift : montLiftEd pk.bytes ((sigBs.getD 63 0#8) >>> 7) with
      | none => rfl
      | some Apt =>
        dsimp only
        have hcapA_len : (encodeEd Apt).length = 32 := by
          unfold encodeEd; simp [VerifiedLibraries.Common.natToLeBytes]
        have hcapR_eq : (toU8 sigBs).take 32 = toU8 (sigBs.take 32) := by
          simp [toU8, List.map_take]
        have hcat_eq : (toU8 sigBs).take 32 ++ (modelPrims X W).compress Apt ++ toU8 msgBs =
            toU8 (sigBs.take 32 ++ encodeEd Apt ++ msgBs) := by
          change (toU8 sigBs).take 32 ++ toU8 (encodeEd Apt) ++ toU8 msgBs = _
          rw [hcapR_eq]; simp [toU8, List.map_append]
        have hsha_eq : (modelPrims X W).sha512
            ((toU8 sigBs).take 32 ++ (modelPrims X W).compress Apt ++ toU8 msgBs) =
            toU8 (sha512DigestBytes (sigBs.take 32 ++ encodeEd Apt ++ msgBs)) := by
          change SignalPqxdh.sha512Ref (blockLevelPrims X W) _ = _
          rw [hcat_eq]
          refine sha512Ref_toU8_eq X W hF512 ?_
          simp only [List.length_append, List.length_take, hs64, hcapA_len]
          omega
        rw [hsha_eq]
        have hdig_vec : (u8Vec 64 (toU8 (sha512DigestBytes (sigBs.take 32 ++ encodeEd Apt ++ msgBs)))).toList =
            sha512DigestBytes (sigBs.take 32 ++ encodeEd Apt ++ msgBs) := by
          rw [u8Vec_toList_of_length (by rw [toU8_length, sha512DigestBytes_length]), ofU8_toU8]
        set sClamped := (sigBs.drop 32).take 31 ++ [sigBs.getD 63 0#8 &&& 0x7f#8]
        have hscl_len : sClamped.length = 32 := by simp [sClamped, hs64]
        have hscl_u8 : ((toU8 sigBs).drop 32).take 31 ++ [((toU8 sigBs).drop 32).getD 31 0 &&& 0x7F] =
            toU8 sClamped := by
          have hd31 : ((toU8 sigBs).drop 32).getD 31 0 = ⟨sigBs.getD 63 0#8⟩ := by
            simp [toU8, List.getD_eq_getElem?_getD,
                  List.getElem?_eq_getElem (by simp [hs64] : 31 < ((List.map UInt8.ofBitVec sigBs).drop 32).length),
                  List.getElem?_eq_getElem (by omega : 63 < sigBs.length)]
          rw [hd31]
          simp [sClamped, toU8, List.map_drop, List.map_take, List.map_append]
        rw [hscl_u8]
        have hscl_vec : (u8Vec 32 (toU8 sClamped)).toList = sClamped := by
          rw [u8Vec_toList_of_length (by rw [toU8_length, hscl_len]), ofU8_toU8]
        set hNat := leBytesToNat (sha512DigestBytes (sigBs.take 32 ++ encodeEd Apt ++ msgBs)) % edOrderL
        set sNat := leBytesToNat sClamped % edOrderL
        have hh_mod := (leBytesToNat_natToLeBytes_mod_edOrderL
          (leBytesToNat (sha512DigestBytes (sigBs.take 32 ++ encodeEd Apt ++ msgBs)))).1
        have hs_mod := (leBytesToNat_natToLeBytes_mod_edOrderL (leBytesToNat sClamped)).1
        have hh_sc : (u8Vec 32 ((modelPrims X W).scalarFromWide
            (toU8 (sha512DigestBytes (sigBs.take 32 ++ encodeEd Apt ++ msgBs))))).toList =
            natToLeBytes 32 hNat := by
          change (u8Vec 32 (toU8 (natToLeBytes 32 _))).toList = _
          rw [hdig_vec, u8Vec_toList_of_length
            (by rw [toU8_length]; simp [natToLeBytes]), ofU8_toU8]
        have hs_sc : (u8Vec 32 ((modelPrims X W).scalarFromBytesModOrder (toU8 sClamped))).toList =
            natToLeBytes 32 sNat := by
          change (u8Vec 32 (toU8 (natToLeBytes 32 _))).toList = _
          rw [hscl_vec, u8Vec_toList_of_length
            (by rw [toU8_length]; simp [natToLeBytes]), ofU8_toU8]
        have hdsmb_eq : (modelPrims X W).compress ((modelPrims X W).doubleScalarMulBasepoint
            ((modelPrims X W).scalarFromWide
              (toU8 (sha512DigestBytes (sigBs.take 32 ++ encodeEd Apt ++ msgBs))))
            ((modelPrims X W).edNeg Apt)
            ((modelPrims X W).scalarFromBytesModOrder (toU8 sClamped))) =
            toU8 (encodeEd (edAdd (edSmul hNat (edNeg Apt)) (edSmul sNat edBasepoint))) := by
          change toU8 (encodeEd (edAdd (edSmul _ (edNeg Apt)) (edSmul _ edBasepoint))) = _
          rw [hh_sc, hs_sc, hh_mod, hs_mod]
        rw [hdsmb_eq, hcapR_eq, toU8_beq_eq]
  · have hs64f : (sigBs.length == 64) = false := by simp [hs64]
    simp [hs64f]

/-- Instantiation of `publicKeyVerifySigPure_eq_modelPrims` at `realPEParams`. -/
theorem publicKeyVerifySigPure_eq_realModelPrims
    (X : UnreachedPqxdhPrimitives) (pk : PublicKey) (msgBs sigBs : List (BitVec 8))
    (hlen : 64 + msgBs.length < 2 ^ 61) :
    publicKeyVerifySigPure pk msgBs sigBs =
      (modelPrims X realPEParams).sigVerify (vecU8 pk.bytes) (toU8 msgBs) (toU8 sigBs) :=
  publicKeyVerifySigPure_eq_modelPrims X realPEParams rfl pk msgBs sigBs hlen

end LibsignalBinary.Proofs.Protocol.CoreVerify2a
