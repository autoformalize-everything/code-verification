/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import DY.ALaCarte.Basic
import DyLeanLemmas.DY.Bytes.Basic
public import LibsignalBinary.Specifications.CryptoGames.Ratchet.LibsignalSession
public import Symbolic.Specifications.Refinement.Concretization
import Symbolic.Proofs.Refinement.RecordBytesBridge

/-!
# HKDF Expansion and Canonical Wire Serialization Bridges for `session_send`
-/

public section

set_option autoImplicit false

namespace Proofs.libsignal.Refinement.ExecBridgeSendCtOS

open CryptoVerification
open CryptoGames.HMAC CryptoGames.HKDF CryptoGames.CBC CryptoGames.LibsignalSession
open CryptoVerification.LibsignalProtoCodec
open DY DY.Comparse DY.Libsignal.Refinement DY.Libsignal.TripleRatchet DY.Libsignal.Composed.Refinement
open CryptoProofLib.Refinement (ExternInterpretation)
open Swarm.Phase0WholeFunctionBridge (paddedVarint_zero_eq_encodeVarint)
open DY.Bytes.PartialFunction (combine_eq)

section FoldInstances
variable (interpretation : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
unseal DY.Bytes in
local instance : DY.Bytes.SubFunction concretizeLit (concretizeAll interpretation S g) :=
  @DY.Bytes.SubFunction.mk _ _ _ _ _ _ _ ⟨fun _ _ => by simp only [concretizeAll, allFuns, litFuns, combine_eq]; rfl⟩
unseal DY.Bytes in
local instance : DY.Bytes.SubFunction concretizeConcat (concretizeAll interpretation S g) :=
  @DY.Bytes.SubFunction.mk _ _ _ _ _ _ _ ⟨fun _ _ => by simp only [concretizeAll, allFuns, concatFuns, combine_eq]; rfl⟩
unseal DY.Bytes in
local instance : DY.Bytes.SubFunction (concretizeKdf interpretation) (concretizeAll interpretation S g) :=
  @DY.Bytes.SubFunction.mk _ _ _ _ _ _ _ ⟨fun _ _ => by simp only [concretizeAll, allFuns, kdfFuns, combine_eq]; rfl⟩
unseal DY.Bytes in
local instance : DY.Bytes.SubFunction concretizeTrunc (concretizeAll interpretation S g) :=
  @DY.Bytes.SubFunction.mk _ _ _ _ _ _ _ ⟨fun _ _ => by simp only [concretizeAll, allFuns, truncFuns, combine_eq]; rfl⟩
end FoldInstances

private theorem hmacWith_length_32 (F : ShaState → List (BitVec 8) → ShaState) (k m : List (BitVec 8)) :
    (hmacWith F k m).length = 32 := by
  unfold hmacWith sha256With
  generalize (chunks64 (sha256Pad _)).foldl F sha256IV = s
  rcases s with ⟨l, hl⟩; simp [toBEBytes, List.length_flatMap]

theorem hkdfExpand_80_eq_blocks (F : ShaState → List (BitVec 8) → ShaState) (prk info : List (BitVec 8)) :
    hkdfExpand F prk info 80 = ByteSpecs.hmacWith F prk (info ++ [1#8]) ++ ByteSpecs.hmacWith F prk
        (ByteSpecs.hmacWith F prk (info ++ [1#8]) ++ info ++ [2#8]) ++
      (ByteSpecs.hmacWith F prk (ByteSpecs.hmacWith F prk
          (ByteSpecs.hmacWith F prk (info ++ [1#8]) ++ info ++ [2#8]) ++
          info ++ [3#8])).take 16 := by
  dsimp only [hkdfExpand]
  let b1 := hmacWith F prk (info ++ [1#8])
  let b2 := hmacWith F prk (b1 ++ info ++ [2#8])
  let b3 := hmacWith F prk (b2 ++ info ++ [3#8])
  have hblocks : (hkdfBlocks F prk info 3).flatten = (b1 ++ b2) ++ b3 := by
    simp [hkdfBlocks, b1, b2, b3, List.append_assoc]
  have hlen12 : (b1 ++ b2).length = 64 := by simp [b1, b2, hmacWith_length_32]
  rw [show (80 + 31) / 32 = 3 from rfl, hblocks, List.take_append,
    List.take_of_length_le (by omega), hlen12]

theorem serializeContent_eq_encodeWith_canonicalVariation (rk : PublicKey)
    (counter previousCounter : BitVec 32) (ctext : List (BitVec 8)) (hct : ctext.length < 2 ^ 64) :
    serializeContent protoSignalCodec 4#8 rk counter previousCounter ctext [] none =
    encodeWith canonicalVariation
      { version := 4, ratchetKey := rk.bytes.toList, counter := counter.toNat,
        previousCounter := previousCounter.toNat, ciphertext := ctext } := by
  have hkey : ∀ (t : Nat) (wt : WireType), t < 16 →
      encodeKey t wt = paddedVarint (t * 8 + wt.toNat) 0 := fun t wt ht => by
    have hw : wt.toNat < 8 := by cases wt <;> decide
    unfold encodeKey; rw [← paddedVarint_zero_eq_encodeVarint _ (by omega)]
  have hu32 : ∀ v : BitVec 32, encodeVarint (v.zeroExtend 64) = paddedVarint v.toNat 0 := fun v => by
    rw [show v.zeroExtend 64 = BitVec.ofNat 64 v.toNat from BitVec.eq_of_toNat_eq (by simp),
      ← paddedVarint_zero_eq_encodeVarint v.toNat (by have := v.isLt; omega)]
  have hrk_len : rk.serialize.length < 2 ^ 64 := by simp [PublicKey.serialize, rk.bytes.toList_length]
  change versionByte 4#8 :: ((encodeKey 1 .lengthDelimited ++
      encodeVarint (BitVec.ofNat 64 rk.serialize.length) ++ rk.serialize) ++
     (encodeKey 2 .varint ++ encodeVarint (counter.zeroExtend 64)) ++
     (encodeKey 3 .varint ++ encodeVarint (previousCounter.zeroExtend 64)) ++
     (encodeKey 4 .lengthDelimited ++ encodeVarint (BitVec.ofNat 64 ctext.length) ++ ctext) ++ [] ++ []) =
    BitVec.ofNat 8 (4 * 16 + 4 % 16) :: ((paddedVarint (1 * 8 + 2) 0 ++
        paddedVarint (0x05#8 :: rk.bytes.toList ++ []).length 0 ++ (0x05#8 :: rk.bytes.toList ++ [])) ++
       ((paddedVarint (2 * 8) 0 ++ paddedVarint (counter.toNat + 2 ^ 32 * 0) 0) ++
        ((paddedVarint (3 * 8) 0 ++ paddedVarint (previousCounter.toNat + 2 ^ 32 * 0) 0) ++
         ((paddedVarint (4 * 8 + 2) 0 ++ paddedVarint ctext.length 0 ++ ctext) ++ []))))
  simp only [List.append_nil, Nat.mul_zero, Nat.add_zero, show 0x05#8 :: rk.bytes.toList = rk.serialize from rfl]
  rw [show versionByte 4#8 = BitVec.ofNat 8 (4 * 16 + 4 % 16) by decide,
    hkey 1 .lengthDelimited (by decide), hkey 2 .varint (by decide),
    hkey 3 .varint (by decide), hkey 4 .lengthDelimited (by decide),
    ← paddedVarint_zero_eq_encodeVarint rk.serialize.length hrk_len,
    ← paddedVarint_zero_eq_encodeVarint ctext.length hct, hu32 counter, hu32 previousCounter]
  simp only [WireType.toNat, Nat.add_zero, List.append_assoc]

end Proofs.libsignal.Refinement.ExecBridgeSendCtOS
