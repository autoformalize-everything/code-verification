/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.UntrustedSpecs.E2E.SipHashDefs
import LibsignalBinary.Proofs.E2E.InMem.SipHashModel.Lemmas

/-!
# Untrusted Spec Theorems for `SipHasher13` and `hashbrown` Control Tags

**Checked by Lean.** Streaming invariants, UUID party length facts, and `hashbrown` `h1` / `h2`
tag lemmas delegated to `LibsignalBinary.Proofs.E2E.InMem.SipHashModel.Lemmas`.
-/

public section

set_option autoImplicit false

namespace LibsignalBinary.UntrustedSpecs.E2E.SipHash

open CryptoVerification.E2E.InMem.SipHashModel

@[simp]
theorem u8to64Le_zero (buf : List UInt8) (start : Nat) :
    u8to64Le buf start 0 = 0 :=
  CryptoVerification.E2E.InMem.SipHashModel.u8to64Le_zero buf start

@[simp]
theorem u8to64Le_one (buf : List UInt8) (start : Nat) :
    u8to64Le buf start 1 = byteAt64 buf start :=
  CryptoVerification.E2E.InMem.SipHashModel.u8to64Le_one buf start

namespace SipHasher13
open CryptoVerification.E2E.InMem.SipHashModel.SipHasher13

@[simp] theorem newWithKeys_k0 (k0 k1 : UInt64) : (newWithKeys k0 k1).k0 = k0 :=
  CryptoVerification.E2E.InMem.SipHashModel.SipHasher13.newWithKeys_k0 k0 k1

@[simp] theorem newWithKeys_k1 (k0 k1 : UInt64) : (newWithKeys k0 k1).k1 = k1 :=
  CryptoVerification.E2E.InMem.SipHashModel.SipHasher13.newWithKeys_k1 k0 k1

@[simp] theorem newWithKeys_length (k0 k1 : UInt64) : (newWithKeys k0 k1).length = 0 :=
  CryptoVerification.E2E.InMem.SipHashModel.SipHasher13.newWithKeys_length k0 k1

@[simp] theorem newWithKeys_state (k0 k1 : UInt64) : (newWithKeys k0 k1).state = initState k0 k1 :=
  CryptoVerification.E2E.InMem.SipHashModel.SipHasher13.newWithKeys_state k0 k1

@[simp] theorem newWithKeys_tail (k0 k1 : UInt64) : (newWithKeys k0 k1).tail = 0 :=
  CryptoVerification.E2E.InMem.SipHashModel.SipHasher13.newWithKeys_tail k0 k1

@[simp] theorem newWithKeys_ntail (k0 k1 : UInt64) : (newWithKeys k0 k1).ntail = 0 :=
  CryptoVerification.E2E.InMem.SipHashModel.SipHasher13.newWithKeys_ntail k0 k1

@[simp]
theorem writeBlocks_zero (s : State) (msg : List UInt8) (i : Nat) :
    writeBlocks s msg i 0 = s :=
  CryptoVerification.E2E.InMem.SipHashModel.SipHasher13.writeBlocks_zero s msg i

@[simp]
theorem writeBlocks_succ (s : State) (msg : List UInt8) (i count : Nat) :
    writeBlocks s msg i (count + 1) =
      writeBlocks (compressBlock s (loadU64Le msg i)) msg (i + 8) count :=
  CryptoVerification.E2E.InMem.SipHashModel.SipHasher13.writeBlocks_succ s msg i count

@[simp]
theorem write_length (h : SipHasher13) (msg : List UInt8) :
    (h.write msg).length = h.length + msg.length :=
  CryptoVerification.E2E.InMem.SipHashModel.SipHasher13.write_length h msg

@[simp]
theorem writeU8_length (h : SipHasher13) (b : UInt8) :
    (h.writeU8 b).length = h.length + 1 :=
  CryptoVerification.E2E.InMem.SipHashModel.SipHasher13.writeU8_length h b

@[simp]
theorem writeStr_length (h : SipHasher13) (s : List UInt8) :
    (h.writeStr s).length = h.length + s.length + 1 :=
  CryptoVerification.E2E.InMem.SipHashModel.SipHasher13.writeStr_length h s

theorem write_of_ntail_zero (h : SipHasher13) (msg : List UInt8) (h0 : h.ntail = 0) :
    h.write msg =
      let len := msg.length
      let left := len % 8
      let nblocks := (len - left) / 8
      { h with
        length := h.length + len
        state := writeBlocks h.state msg 0 nblocks
        tail := u8to64Le msg (nblocks * 8) left
        ntail := left } :=
  CryptoVerification.E2E.InMem.SipHashModel.SipHasher13.write_of_ntail_zero h msg h0

theorem writeU8_of_ntail_between (h : SipHasher13) (b : UInt8)
    (hpos : 0 < h.ntail) (h7 : h.ntail < 7) :
    h.writeU8 b =
      { h with
        length := h.length + 1
        tail := h.tail ||| (b.toUInt64 <<< (UInt64.ofNat (8 * h.ntail)))
        ntail := h.ntail + 1 } :=
  CryptoVerification.E2E.InMem.SipHashModel.SipHasher13.writeU8_of_ntail_between h b hpos h7

end SipHasher13

theorem aliceName_length : aliceName.length = 36 :=
  CryptoVerification.E2E.InMem.SipHashModel.aliceName_length

theorem bobName_length : bobName.length = 36 :=
  CryptoVerification.E2E.InMem.SipHashModel.bobName_length

@[simp] theorem h1_eq (hash : UInt64) : h1 hash = hash :=
  CryptoVerification.E2E.InMem.SipHashModel.h1_eq hash

@[simp] theorem h1Bv_eq (hash : BitVec 64) : h1Bv hash = hash :=
  CryptoVerification.E2E.InMem.SipHashModel.h1Bv_eq hash

/-- `h2` clears bit 7 (`< 128`), matching `hashbrown` `Tag::is_full`. -/
theorem h2_lt_128 (hash : UInt64) : (h2 hash).toNat < 128 :=
  CryptoVerification.E2E.InMem.SipHashModel.h2_lt_128 hash

@[simp]
theorem h2Bv_msb (hash : BitVec 64) : (h2Bv hash).msb = false :=
  CryptoVerification.E2E.InMem.SipHashModel.h2Bv_msb hash

end LibsignalBinary.UntrustedSpecs.E2E.SipHash
