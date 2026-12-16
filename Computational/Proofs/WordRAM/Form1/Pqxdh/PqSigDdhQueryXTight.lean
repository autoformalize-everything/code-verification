/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonGsuppTransfer  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.PqMFTable  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.Templates.BlobEqW
import Computational.Proofs.WordRAM.Compile.Templates.BytesLt
import Computational.Proofs.WordRAM.Form1.ByteRange
import Computational.Proofs.WordRAM.Native.PqAnsBridge

/-!
# Exact Wire-Length & `(pqEMF w).opX` Bounds (`PqSigDdhQueryXTight`)
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.PqSigDdhQueryXTight

open _root_.MainSecurity (BitCodec ramWireMax)
open _root_.ReductionDsl (AtomicPureOp bits bits_mono pqAtomicOps)
open _root_.SignalPqxdh (Bytes PreKeyBundleInput PrimQuery Setup SigQuery)
open _root_.SignalPqxdh.NativeCodecs (instBitCodecKeyIndQuery instBitCodecPrimQuery
  instBitCodecSigQuery)
open _root_.SignalPqxdh.Security.RAM (keyIndGame)
open Compile.PqDynSites (pqSz)
open Compile.PqMFTable (pqEMF pqEMF_opTableOKSize pqMFOpB pqMFOpB_covers)
open Compile.Templates.BlobEqW (blobEqExtra blobEqExtra_nine_len_le)
open Compile.Templates.BytesLt (ltIters ltIters_le_left ltIters_le_right)
open Form1.ByteRange (sEnc_bytes_length sEnc_pbytes_length)
open Native.PqAnsBridge (pqAuthSigDdhToQ)

theorem bytes_encode_length (bs : Bytes) : (BitCodec.encode bs).length = 9 * bs.length + 1 :=
  sEnc_pbytes_length ⟨1, by decide⟩ bs

theorem toQ_ddh_encode_len (u v z : Bytes) :
    (BitCodec.encode (pqAuthSigDdhToQ (.inr (.inr ())) (u, (v, z)))).length =
      5 + 9 * (u.length + v.length + z.length) := by
  change (true :: true :: (BitCodec.encode u ++ (BitCodec.encode v ++ BitCodec.encode z))).length = _
  simp only [List.length_cons, List.length_append, bytes_encode_length]
  omega

theorem toQ_sign_encode_len (m : ℕ+) (msg : Bytes) :
    (BitCodec.encode (pqAuthSigDdhToQ (.inr (.inl m)) msg)).length = 3 + 9 * msg.length := by
  change (true :: false :: BitCodec.encode msg).length = _
  simp only [List.length_cons, bytes_encode_length]
  omega

theorem keyIndGame_encQ_roQuery_len_ge (S : Setup) (sec : Bytes) :
    9 * sec.length + 1 ≤ ((keyIndGame S).encQ (.roQuery sec)).length := by
  change 9 * sec.length + 1 ≤ (BitCodec.encode (9 : ℕ) ++ BitCodec.encode sec).length
  rw [List.length_append, bytes_encode_length sec]
  omega

theorem keyIndGame_roQuery_len_le {S : Setup} {n : ℕ} {sec : Bytes}
    (h : ((keyIndGame S).encQ (.roQuery sec)).length ≤ n) : sec.length ≤ n / 9 := by
  have := keyIndGame_encQ_roQuery_len_ge S sec
  omega

theorem keyIndGame_roQuery_len_le_wireMax {S : Setup} {n : ℕ} {sec : Bytes}
    (hn : n ≤ ramWireMax) (h : ((keyIndGame S).encQ (.roQuery sec)).length ≤ n) :
    sec.length ≤ 116508 := by
  have := keyIndGame_encQ_roQuery_len_ge S sec
  change n ≤ 2 ^ 20 at hn
  omega

theorem keyIndGame_registerKey_len_le {S : Setup} {n : ℕ} {sk : Bytes}
    (h : ((keyIndGame S).encQ (.registerKey sk)).length ≤ n) : sk.length ≤ n / 9 := by
  change (BitCodec.encode (12 : ℕ) ++ BitCodec.encode sk).length ≤ n at h
  rw [List.length_append, bytes_encode_length sk] at h
  omega

theorem preKeyBundle_bytes_encode_len_ge (x : PreKeyBundleInput) :
    9 * (x.ikB.length + x.spkB.length + x.spkSig.length + x.pqspkB.length + x.pqspkSig.length) + 5 ≤
      (BitCodec.encode x).length := by
  change _ ≤ (BitCodec.encode x.ikB ++ BitCodec.encode x.spkId ++ BitCodec.encode x.spkB ++
    BitCodec.encode x.spkSig ++ BitCodec.encode x.opkB? ++ BitCodec.encode x.pqspkId ++
    BitCodec.encode x.pqspkB ++ BitCodec.encode x.pqspkSig).length
  simp only [List.length_append, bytes_encode_length]
  omega

section OpX

variable (w : ℕ)

theorem pqEMF_opX_pbytesWiden (m n : ℕ+) (bs : Bytes) : (pqEMF w).opX (.pbytesWiden m n) bs = 6 := rfl
theorem pqEMF_opX_pbytesToBytes (m : ℕ+) (bs : Bytes) : (pqEMF w).opX (.pbytesToBytes m) bs = 6 := rfl
theorem pqEMF_opX_pbytesLen (m : ℕ+) (bs : Bytes) : (pqEMF w).opX (.pbytesLen m) bs = 13 := rfl
theorem pqEMF_opX_pu32OfNat (x : ℕ) : (pqEMF w).opX .pu32OfNat x = 16 := rfl
theorem pqEMF_opX_bv256ToPbytes32 (x : BitVec 256) : (pqEMF w).opX .bv256ToPbytes32 x = 1436 := rfl

private theorem map_len_38_66 (bs : Bytes) :
    38 * (bs.map UInt8.toBitVec).length + 66 = 38 * bs.length + 66 := by
  simp only [List.length_map]

theorem pqEMF_opX_pbytesTakeK (n k : ℕ+) (bs : Bytes) :
    (pqEMF w).opX (.pbytesTakeK n k) bs = 38 * bs.length + 66 := map_len_38_66 bs

theorem pqEMF_opX_pbytesDrop (n : ℕ+) (k : ℕ) (bs : Bytes) :
    (pqEMF w).opX (.pbytesDrop n) (k, bs) = 38 * bs.length + 66 := map_len_38_66 bs

theorem pqEMF_opX_pbytesCons (b : UInt8) (n : ℕ+) (bs : Bytes) :
    (pqEMF w).opX (.pbytesCons b n) bs = 38 * bs.length + 66 := map_len_38_66 bs

theorem pqEMF_opX_pbytesCat (m n : ℕ+) (a b : Bytes) :
    (pqEMF w).opX (.pbytesCat m n) (a, b) = 38 * (a.length + b.length) + 66 := by
  show 38 * ((a.map UInt8.toBitVec).length + (b.map UInt8.toBitVec).length) + 66 = _
  simp only [List.length_map]

theorem pqEMF_opX_bytesLtOp_le (m n : ℕ+) (a b : List (BitVec 8)) :
    (pqEMF w).opX (.bytesLtOp m n) (a, b) ≤ 63 * min a.length b.length + 86 := by
  have := ltIters_le_left a b
  have := ltIters_le_right a b
  change 63 * ltIters a b + 23 ≤ 63 * min a.length b.length + 86
  omega

theorem pqEMF_opX_pbytesEq_le (m n : ℕ+) (a b : Bytes) :
    (pqEMF w).opX (.pbytesEq m n) (a, b) ≤ 139 * (min a.length b.length / w + 1) := by
  show blobEqExtra w (BitCodec.encode a).length (BitCodec.encode b).length ≤ _
  rw [bytes_encode_length a, bytes_encode_length b]
  exact blobEqExtra_nine_len_le w a.length b.length

theorem pqEMF_opX_bytesEq_le (m n : ℕ+) (a b : List (BitVec 8)) :
    (pqEMF w).opX (.bytesEq m n) (a, b) ≤ 139 * (min a.length b.length / w + 1) := by
  show blobEqExtra w (BitCodec.encode a).length (BitCodec.encode b).length ≤ _
  have ha : (BitCodec.encode a).length = 9 * a.length + 1 := sEnc_bytes_length m a
  have hb : (BitCodec.encode b).length = 9 * b.length + 1 := sEnc_bytes_length n b
  rw [ha, hb]
  exact blobEqExtra_nine_len_le w a.length b.length

end OpX

section OpXGe64

variable {w : ℕ} (hw : 64 ≤ w)
include hw

theorem pqEMF_opX_of_pqMFOpB (o : AtomicPureOp) (ho : pqMFOpB o = true)
    (x : (pqAtomicOps.dom o).denote) :
    (pqEMF w).opX o x ≤ 1377 * pqAtomicOps.cost o + 1377 * pqSz w o x :=
  pqEMF_opTableOKSize w hw o (pqMFOpB_covers w hw o ho) x

theorem pqEMF_opX_pu32Eq_le (a b : UInt32) : (pqEMF w).opX .pu32Eq (a, b) ≤ 10000 :=
  (pqEMF_opX_of_pqMFOpB hw .pu32Eq rfl (a, b)).trans (show 1377 * 1 + 1377 * 4 ≤ 10000 by decide)

theorem pqEMF_opX_finVal_le_10k {n : ℕ} (hn : n ≤ 2 ^ 32) (x : Fin n) :
    (pqEMF w).opX (.finVal n) x ≤ 10000 := by
  have h := pqEMF_opX_of_pqMFOpB hw (.finVal n) rfl x
  have hb : bits x.val ≤ 33 := (bits_mono (Nat.le_trans (Nat.le_of_lt x.isLt) hn)).trans (by decide)
  change (pqEMF w).opX (.finVal n) x ≤
    1377 * 1 + 1377 * ((bits x.val / 256 + 1) + (bits x.val / 256 + 1)) at h
  exact h.trans (by omega)

theorem pqEMF_opX_pbytesLit_le (m : ℕ+) (v : Bytes) (hv : v.length ≤ 36) :
    (pqEMF w).opX (.pbytesLit m v) () ≤
      1377 * (m.val + v.length) + 1377 * (1 + ((v.length + 31) / 32 + 1)) :=
  pqEMF_opX_of_pqMFOpB hw (.pbytesLit m v) (decide_eq_true hv) ()

end OpXGe64

end Computational.Proofs.WordRAM.Form1.Pqxdh.PqSigDdhQueryXTight
