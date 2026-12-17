/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

/-!
# Chunked / Unchunked Protobuf Merge Call-Site Offset Tables (`AutoProtoChunkedEngine`)

No-veneer `bl` call-site offset tables for all 13 `V1State.{Unchunked,Chunked}.*` protobuf merge
atoms in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.AutoProtoChunkedEngine

/-- Call-site offsets inside `mergeUnchunkedEkSentCt1ReceivedAtom`. -/
@[expose] def unchunkedEkSentCt1ReceivedCallOffs : List Nat :=
  [0x30, 0x70, 0xa8, 0x104, 0x12c, 0x144, 0x15c, 0x17c, 0x220, 0x290]

/-- Call-site offsets inside `mergeUnchunkedCt1SentAtom`. -/
@[expose] def unchunkedCt1SentCallOffs : List Nat :=
  [0x30, 0x70, 0xa8, 0xf4, 0x134, 0x14c, 0x164, 0x17c, 0x19c, 0x21c, 0x2c8]

/-- Call-site offsets inside `mergeChunkedKeysUnsampledAtom`. -/
@[expose] def chunkedKeysUnsampledCallOffs : List Nat :=
  [0x34, 0x7c, 0xb4, 0xcc, 0x120, 0x14c, 0x168, 0x1bc, 0x1d0, 0x260, 0x288, 0x2e8, 0x334]

/-- Call-site offsets inside `mergeChunkedKeysSampledAtom`. -/
@[expose] def chunkedKeysSampledCallOffs : List Nat :=
  [0x34, 0x7c, 0xc0, 0x124, 0x164, 0x184, 0x1a8, 0x1c8,
   0x224, 0x248, 0x25c, 0x270, 0x30c, 0x334, 0x410, 0x438]

/-- Call-site offsets inside `mergeChunkedHeaderSentAtom`. -/
@[expose] def chunkedHeaderSentCallOffs : List Nat :=
  [0x34, 0x74, 0xc0, 0x11c, 0x150, 0x188, 0x1a4, 0x1cc,
   0x1ec, 0x230, 0x25c, 0x270, 0x31c, 0x344, 0x414, 0x43c]

/-- Call-site offsets inside `mergeChunkedCt1ReceivedAtom`. -/
@[expose] def chunkedCt1ReceivedCallOffs : List Nat :=
  [0x30, 0x70, 0xb4, 0xd0, 0x128, 0x164, 0x200]

/-- Call-site offsets inside `mergeChunkedEkSentCt1ReceivedAtom`. -/
@[expose] def chunkedEkSentCt1ReceivedCallOffs : List Nat :=
  [0x30, 0x70, 0xb4, 0xd0, 0x124, 0x160, 0x1fc]

/-- Call-site offsets inside `mergeChunkedNoHeaderReceivedAtom`. -/
@[expose] def chunkedNoHeaderReceivedCallOffs : List Nat :=
  [0x34, 0x7c, 0xb8, 0x118, 0x148, 0x168, 0x18c, 0x1a8,
   0x1fc, 0x210, 0x2b0, 0x2d8, 0x34c, 0x398]

/-- Call-site offsets inside `mergeChunkedHeaderReceivedAtom`. -/
@[expose] def chunkedHeaderReceivedCallOffs : List Nat :=
  [0x34, 0x7c, 0xc0, 0x120, 0x158, 0x178, 0x19c, 0x1bc,
   0x200, 0x22c, 0x240, 0x2dc, 0x304, 0x3c0, 0x3e8]

/-- Call-site offsets inside `mergeChunkedCt1SampledAtom`. -/
@[expose] def chunkedCt1SampledCallOffs : List Nat :=
  [0x30, 0x70, 0xb4, 0xd0, 0x12c, 0x160, 0x1a0, 0x260]

/-- Call-site offsets inside `mergeChunkedEkRecvCt1SampledAtom`. -/
@[expose] def chunkedEkRecvCt1SampledCallOffs : List Nat :=
  [0x34, 0x7c, 0xc0, 0x124, 0x168, 0x188, 0x1b0, 0x1fc,
   0x238, 0x24c, 0x260, 0x274, 0x298, 0x32c, 0x354, 0x430, 0x47c]

/-- Call-site offsets inside `mergeChunkedCt1AcknowledgedAtom`. -/
@[expose] def chunkedCt1AcknowledgedCallOffs : List Nat :=
  [0x30, 0x70, 0xb4, 0xd0, 0x124, 0x164, 0x200]

/-- Call-site offsets inside `mergeChunkedCt2SampledAtom`. -/
@[expose] def chunkedCt2SampledCallOffs : List Nat :=
  [0x34, 0x7c, 0xb8, 0x11c, 0x14c, 0x16c, 0x190, 0x1ac,
   0x200, 0x214, 0x2b4, 0x2dc, 0x350, 0x39c]

end LibsignalBinary.Proofs.Spqr.AutoProtoChunkedEngine
