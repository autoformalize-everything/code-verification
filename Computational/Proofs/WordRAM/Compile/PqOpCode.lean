/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.IntermediateSpecs.ReductionDsl.TargetCodecs
public import Mathlib.Logic.Equiv.List

/-! # Natural-number ids for `pqAtomicOps.Op ⊕ pqAtomicSamplers.Samp` (`PqOpCode`) -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.PqOpCode

open _root_.ReductionDsl (AtomicPureOp AtomicBaseUnif UniformSamplerTag pqAtomicOps pqAtomicSamplers)

@[expose] def pureOpCode : AtomicPureOp → List Nat
  | .pbytesLit w v => 0 :: w.natPred :: v.map UInt8.toNat
  | .pbytesCat m n => [1, m.natPred, n.natPred] | .pbytesCons b w => [2, b.toNat, w.natPred]
  | .pbytesWiden w d => [3, w.natPred, d.natPred] | .pbytesTakeK w k => [4, w.natPred, k.natPred]
  | .pbytesTake w => [5, w.natPred] | .pbytesDrop w => [6, w.natPred]
  | .pbytesLen w => [7, w.natPred] | .pbytesEq m n => [8, m.natPred, n.natPred]
  | .pbVarint => [9] | .bytesLit w v => 10 :: w.natPred :: v.map BitVec.toNat
  | .bytesCat m n => [11, m.natPred, n.natPred] | .bytesAppend8 => [12] | .bytesAppend16 => [13]
  | .bytesCons b w => [14, b.toNat, w.natPred] | .bytesWiden w d => [15, w.natPred, d.natPred]
  | .bytesTakeK w k => [16, w.natPred, k.natPred] | .bytesTake w => [17, w.natPred]
  | .bytesDrop w => [18, w.natPred] | .bytesLen w => [19, w.natPred]
  | .bytesEq m n => [20, m.natPred, n.natPred] | .bytesLtOp m n => [21, m.natPred, n.natPred]
  | .pbytesToBytes w => [22, w.natPred] | .bytesToPbytes w => [23, w.natPred]
  | .pu32Lit k => [24, k.toNat] | .pu32OfNat => [25] | .pu32ToNat => [26] | .pu32Eq => [27]
  | .pu32ToU32 => [28] | .u32ToPu32 => [29] | .u8Lit v => [30, v.toNat] | .u8OfNat => [31]
  | .u8ToNat => [32] | .u8Eq => [33] | .u8Lt => [34] | .u32Lit v => [35, v.toNat]
  | .u32OfNat => [36] | .u32ToNat => [37] | .u32Eq => [38] | .u32Lt => [39]
  | .u32Add => [40] | .u32Sub => [41] | .u32BeBytes => [42] | .u64Lit v => [43, v.toNat]
  | .u64OfNat => [44] | .u64ToNat => [45] | .u64Eq => [46] | .u64Lt => [47]
  | .u64Add => [48] | .u64Sub => [49] | .u64Trunc8 => [50] | .u64LeBytes => [51]
  | .bytesToU64Le => [52] | .finVal n => [53, n] | .finEq n => [54, n]
  | .bv128Lit v => [55, v.toNat] | .bv128Eq => [56] | .bv128Xor => [57]
  | .bv128ToBytes16 => [58] | .bytesToBv128 => [59] | .bv256Lit v => [60, v.toNat]
  | .bv256Eq => [61] | .bv256ToPbytes32 => [62] | .pbytesToBv256 => [63]
  | .bv256ToBytes32 => [64] | .bytesToBv256 => [65] | .bv512Lit v => [66, v.toNat]
  | .bv512ToBytes64 => [67] | .bv512ToPbytes64 => [68] | .idKeyOfPbytes => [69]
  | .idKeySerialize => [70] | .idKeyEq => [71] | .pkOfPbytes => [72] | .pkDeserialize => [73]
  | .pkSerialize => [74] | .pkEq => [75] | .plainDefault => [76] | .plainToBytes => [77]
  | .bytesToPlain => [78] | .fitPlain => [79] | .plainEq => [80]
  | .checkShortCiphertext => [81] | .parsePreKeyWire => [82] | .partneredInnerBytes => [83]
  | .wireInnerBytes => [84] | .splitWhisperWire => [85] | .isValidSignalWire => [86]
  | .signalMsgParse => [87] | .wrapWhisperWire => [88] | .wrapPreKeyWire => [89]
  | .spqrParsePreamble => [90] | .spqrAssembleMsg => [91] | .spqrStateSplit => [92]
  | .spqrStateJoin => [93] | .ghostStateSplit => [94] | .ghostStateJoin => [95]
  | .encodeSessionRecord => [96]

@[expose] def d0 (o : AtomicPureOp) : List Nat → Option AtomicPureOp | [] => some o | _ => none
@[expose] def d1 (f : Nat → AtomicPureOp) : List Nat → Option AtomicPureOp | [a] => some (f a) | _ => none
@[expose] def d1p (f : ℕ+ → AtomicPureOp) : List Nat → Option AtomicPureOp | [w] => some (f w.succPNat) | _ => none
@[expose] def d2p (f : ℕ+ → ℕ+ → AtomicPureOp) : List Nat → Option AtomicPureOp
  | [a, b] => some (f a.succPNat b.succPNat) | _ => none

@[expose] def pureOpDecoders : List (List Nat → Option AtomicPureOp) := [
  fun | w :: v => some (.pbytesLit w.succPNat (v.map UInt8.ofNat)) | _ => none,
  d2p .pbytesCat, fun | [b, w] => some (.pbytesCons (UInt8.ofNat b) w.succPNat) | _ => none,
  d2p .pbytesWiden, d2p .pbytesTakeK, d1p .pbytesTake, d1p .pbytesDrop, d1p .pbytesLen,
  d2p .pbytesEq, d0 .pbVarint,
  fun | w :: v => some (.bytesLit w.succPNat (v.map (BitVec.ofNat 8))) | _ => none,
  d2p .bytesCat, d0 .bytesAppend8, d0 .bytesAppend16,
  fun | [b, w] => some (.bytesCons (BitVec.ofNat 8 b) w.succPNat) | _ => none,
  d2p .bytesWiden, d2p .bytesTakeK, d1p .bytesTake, d1p .bytesDrop, d1p .bytesLen,
  d2p .bytesEq, d2p .bytesLtOp, d1p .pbytesToBytes, d1p .bytesToPbytes,
  d1 (.pu32Lit ∘ UInt32.ofNat), d0 .pu32OfNat, d0 .pu32ToNat, d0 .pu32Eq, d0 .pu32ToU32,
  d0 .u32ToPu32, d1 (.u8Lit ∘ BitVec.ofNat 8), d0 .u8OfNat, d0 .u8ToNat, d0 .u8Eq, d0 .u8Lt,
  d1 (.u32Lit ∘ BitVec.ofNat 32), d0 .u32OfNat, d0 .u32ToNat, d0 .u32Eq, d0 .u32Lt,
  d0 .u32Add, d0 .u32Sub, d0 .u32BeBytes, d1 (.u64Lit ∘ BitVec.ofNat 64), d0 .u64OfNat,
  d0 .u64ToNat, d0 .u64Eq, d0 .u64Lt, d0 .u64Add, d0 .u64Sub, d0 .u64Trunc8, d0 .u64LeBytes,
  d0 .bytesToU64Le, d1 .finVal, d1 .finEq, d1 (.bv128Lit ∘ BitVec.ofNat 128), d0 .bv128Eq,
  d0 .bv128Xor, d0 .bv128ToBytes16, d0 .bytesToBv128, d1 (.bv256Lit ∘ BitVec.ofNat 256),
  d0 .bv256Eq, d0 .bv256ToPbytes32, d0 .pbytesToBv256, d0 .bv256ToBytes32, d0 .bytesToBv256,
  d1 (.bv512Lit ∘ BitVec.ofNat 512), d0 .bv512ToBytes64, d0 .bv512ToPbytes64,
  d0 .idKeyOfPbytes, d0 .idKeySerialize, d0 .idKeyEq, d0 .pkOfPbytes, d0 .pkDeserialize,
  d0 .pkSerialize, d0 .pkEq, d0 .plainDefault, d0 .plainToBytes, d0 .bytesToPlain,
  d0 .fitPlain, d0 .plainEq, d0 .checkShortCiphertext, d0 .parsePreKeyWire,
  d0 .partneredInnerBytes, d0 .wireInnerBytes, d0 .splitWhisperWire, d0 .isValidSignalWire,
  d0 .signalMsgParse, d0 .wrapWhisperWire, d0 .wrapPreKeyWire, d0 .spqrParsePreamble,
  d0 .spqrAssembleMsg, d0 .spqrStateSplit, d0 .spqrStateJoin, d0 .ghostStateSplit,
  d0 .ghostStateJoin, d0 .encodeSessionRecord]

@[expose] def pureOpDecode : List Nat → Option AtomicPureOp
  | [] => none | i :: r => (pureOpDecoders[i]?).bind (· r)

private theorem pureOpDecode_cons (i : Nat) (r : List Nat) (d : List Nat → Option AtomicPureOp)
    (h : pureOpDecoders[i]? = some d) : pureOpDecode (i :: r) = d r := by simp [pureOpDecode, h]

private theorem pureOpDecode_code (o : AtomicPureOp) : pureOpDecode (pureOpCode o) = some o := by
  cases o <;> (rw [pureOpCode, pureOpDecode_cons _ _ _ rfl]; try simp [d0, d1, d1p, d2p, Function.comp_def])

@[expose] def sampCode : UniformSamplerTag AtomicBaseUnif → List Nat
  | .bool => [0] | .index N => [1, N] | .base .bv128 => [2] | .base .bv256 => [3] | .base .bv512 => [4]

@[expose] def sampDecode : List Nat → Option (UniformSamplerTag AtomicBaseUnif)
  | [0] => some .bool | [1, N] => some (.index N)
  | [2] => some (.base .bv128) | [3] => some (.base .bv256) | [4] => some (.base .bv512) | _ => none

@[expose] def pqOpEnc : AtomicPureOp ⊕ UniformSamplerTag AtomicBaseUnif → Nat
  | .inl o => Encodable.encode (0 :: pureOpCode o) | .inr s => Encodable.encode (1 :: sampCode s)

@[expose] def pqOpDec (n : Nat) : Option (AtomicPureOp ⊕ UniformSamplerTag AtomicBaseUnif) :=
  match (Encodable.decode n : Option (List Nat)) with
  | some (0 :: l) => (pureOpDecode l).map Sum.inl | some (1 :: l) => (sampDecode l).map Sum.inr | _ => none

theorem pqOpDec_enc : ∀ i : AtomicPureOp ⊕ UniformSamplerTag AtomicBaseUnif, pqOpDec (pqOpEnc i) = some i
  | .inl o => by simp [pqOpEnc, pqOpDec, pureOpDecode_code]
  | .inr s => by rcases s with _ | _ | b <;> [simp [pqOpEnc, pqOpDec, sampCode, sampDecode];
      simp [pqOpEnc, pqOpDec, sampCode, sampDecode]; cases b <;> simp [pqOpEnc, pqOpDec, sampCode, sampDecode]]

theorem pqOpDec_enc' (i : pqAtomicOps.Op ⊕ pqAtomicSamplers.Samp) : pqOpDec (pqOpEnc i) = some i :=
  pqOpDec_enc i

@[expose] def pqSampId (b : AtomicBaseUnif) : Nat := pqOpEnc (.inr (.base b))

theorem pqOpDec_sampId (b : AtomicBaseUnif) : pqOpDec (pqSampId b) = some (.inr (.base b)) := pqOpDec_enc _

end Computational.Proofs.WordRAM.Compile.PqOpCode
