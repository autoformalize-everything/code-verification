/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import ProofLib.VDec
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CoreCurve -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DropGlue -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionBuild1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.TripleRatchet4 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.SessionClone0

/-!
# Shared VDec `LowIR` Helpers for `TripleRatchet` / `OutgoingTripleRatchet` (`Protocol.TripleRatchetV1Common`)

Consolidates pure BitVec/byte-slicing lemmas, `RustVecU8Own` and `CurvePubKeyResultOwn` framing
helpers, generic `VDec.IR.wpOps` call wrappers, and `AbiCallOk` combinators shared across
`Protocol.TripleRatchet3`, `Protocol.TripleRatchet9`, and `Protocol.TripleRatchet11` in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

namespace LibsignalBinary.Proofs.Protocol.TripleRatchetV1Common

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk Dfrac SepProp SepPersistent Entails Reaches
  emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit
  ptsTo_nil ptsTo_append ptsTo_uninit_of_full ptsToUninit_add
  sepExists_intro sepConj_assoc emp_sepConj sepConj_emp
  sepConj_mono_left sepConj_mono_right bupd_frame_r bupd_mono
  pers_dup
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Common (clampScalarBytes)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.LibsignalSession (PublicKey SignalProtocolError)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord speTagBaseWord isSpeCopyTag RustVecU8Own ProtoChainData ProtoChainKeyData
  ProtoSessionData SessionStructureOwn VecProtoChainOwn VecProtoMessageKeyOwn
  OptProtoChainKeyOwn ProtoChainOwn OptProtoChainOwn
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf (
  decodeIdentityKey RemoteIkResultOwn sessionStateRemoteIkSpec
)
open LibsignalBinary.Proofs.Protocol.CoreCurve (
  CurvePubKeyResultOwn publicKeyDeserializeSpec
)
open LibsignalBinary.Proofs.Protocol.DropGlue (
  freeBlockNoRefundSpec dropGlueVecChainSpec
)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (pure_eq_emp)
open LibsignalBinary.Proofs.Protocol.SessionBuild1 (
  le16_w16 le32_w32 le64_w64 dropGlueSpeCopySpec
)
open LibsignalBinary.Proofs.Protocol.TripleRatchet4 (
  protoRemoteIkDecode RemoteIkExactResultOwn sessionStateRemoteIkExactSpec
  keyToBytes32_bytesToKey32
)
open VDec.IR (AllocaId CalleeEnv)
open VDec.Lift (abiCallSpec abiCallSpecSret)

/-! ## 1. Pure BitVec & Byte-Slice Helpers -/

public abbrev b7 (f : Fin 32 → BitVec 8) : List (BitVec 8) :=
  [f 0, f 1, f 2, f 3, f 4, f 5, f 6]

public abbrev w16 (f : Fin 32 → BitVec 8) (i : Nat) : BitVec 16 :=
  word16OfBytesLE [f ⟨i % 32, Nat.mod_lt _ (by decide)⟩, f ⟨(i + 1) % 32, Nat.mod_lt _ (by decide)⟩] 0

public abbrev w32 (f : Fin 32 → BitVec 8) (i : Nat) : BitVec 32 :=
  word32OfBytesLE [f ⟨i % 32, Nat.mod_lt _ (by decide)⟩, f ⟨(i + 1) % 32, Nat.mod_lt _ (by decide)⟩,
    f ⟨(i + 2) % 32, Nat.mod_lt _ (by decide)⟩, f ⟨(i + 3) % 32, Nat.mod_lt _ (by decide)⟩] 0

public abbrev w64 (f : Fin 32 → BitVec 8) (i : Nat) : BitVec 64 :=
  word64OfBytesLE [f ⟨i % 32, Nat.mod_lt _ (by decide)⟩, f ⟨(i + 1) % 32, Nat.mod_lt _ (by decide)⟩,
    f ⟨(i + 2) % 32, Nat.mod_lt _ (by decide)⟩, f ⟨(i + 3) % 32, Nat.mod_lt _ (by decide)⟩,
    f ⟨(i + 4) % 32, Nat.mod_lt _ (by decide)⟩, f ⟨(i + 5) % 32, Nat.mod_lt _ (by decide)⟩,
    f ⟨(i + 6) % 32, Nat.mod_lt _ (by decide)⟩, f ⟨(i + 7) % 32, Nat.mod_lt _ (by decide)⟩] 0

public theorem len_le16 (w : BitVec 16) : (leBytes16 w).length = 2 := by simp [leBytes16]
public theorem len_le32 (w : BitVec 32) : (leBytes32 w).length = 4 := by simp [leBytes32]
public theorem len_le64 (w : BitVec 64) : (leBytes64 w).length = 8 := by simp [leBytes64]

public theorem le32_eq (b0 b1 b2 b3 : BitVec 8) :
    leBytes32 (word32OfBytesLE [b0, b1, b2, b3] 0) = [b0, b1, b2, b3] := le32_w32 b0 b1 b2 b3 []

public theorem ab0_off_bound_of {base : BitVec 64} {total off len : Nat}
    (htot : base.toNat + total ≤ 2 ^ 64) (hle : off + len ≤ total) :
    (base + BitVec.ofNat 64 off).toNat + len ≤ 2 ^ 64 := by
  by_cases h0 : len = 0
  · subst h0; simp only [Nat.add_zero]; exact Nat.le_of_lt (base + BitVec.ofNat 64 off).isLt
  · have hoff : (BitVec.ofNat 64 off).toNat = off := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.toNat_add, hoff, Nat.mod_eq_of_lt (by omega)]; omega

public theorem uninit_join_eq {p q : BitVec 64} {m n : Nat}
    (hq : q = p + BitVec.ofNat 64 m) (h : m + n ≤ 2 ^ 64) :
    (ptsToUninit p m ∗ ptsToUninit q n) = ptsToUninit p (m + n) := by
  subst hq; exact (ptsToUninit_add (addr := p) (m := m) (n := n) h).symm

macro "close_uninit_split" : tactic => `(tactic| (
  simp only [← AtomSep.sepConj_assoc]
  repeat' (rw [uninit_join_eq (by bv_omega) (by omega)]; try simp only [Nat.reduceAdd])))

macro "bv8_eq" : tactic => `(tactic| (
  (try dsimp only [Arm64.word64OfBytesLE, Arm64.word32OfBytesLE, Arm64.word16OfBytesLE,
    List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some])
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 by omega) with
    h | h | h | h | h | h | h | h <;> (
      subst h; clear hi
      repeat (first
        | rw [BitVec.getLsbD_append]
        | simp [-BitVec.getLsbD_eq_getElem,
            BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_and,
            BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
            BitVec.zeroExtend_eq_setWidth, BitVec.truncate_eq_setWidth,
            BitVec.getLsbD_setWidth]))))

private theorem bv16_eq_of_le (a b : BitVec 16) (h : leBytes16 a = leBytes16 b) : a = b := by
  simpa [AtomSep.Pure.word16OfBytesLE_leBytes16] using congrArg (fun xs => word16OfBytesLE xs 0) h

private theorem bv32_eq_of_le (a b : BitVec 32) (h : leBytes32 a = leBytes32 b) : a = b := by
  simpa [AtomSep.Pure.word32OfBytesLE_leBytes32] using congrArg (fun xs => word32OfBytesLE xs 0) h

public theorem bv64_eq_of_le (a b : BitVec 64) (h : leBytes64 a = leBytes64 b) : a = b := by
  simpa [AtomSep.Pure.word64OfBytesLE_leBytes64] using congrArg (fun xs => word64OfBytesLE xs 0) h

macro "close_le_eq" : tactic => `(tactic| (
  (try dsimp only [Arm64.leBytes64, Arm64.leBytes32, Arm64.leBytes16])
  repeat (refine congrArg₂ List.cons (by bv8_eq) ?_)
  rfl))

public theorem extractLsb_lo64 (hi lo : BitVec 64) : BitVec.extractLsb' 0 64 (hi ++ lo) = lo := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp [-BitVec.getLsbD_eq_getElem, hi']; rw [BitVec.getLsbD_append]; simp [hi']

public theorem extractLsb_hi64 (hi lo : BitVec 64) : BitVec.extractLsb' 64 64 (hi ++ lo) = hi := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp [-BitVec.getLsbD_eq_getElem, hi']; rw [BitVec.getLsbD_append]
  simp [show ¬(64 + i < 64) by omega]

public theorem clamp_lo_b (b : BitVec 8) :
    BitVec.truncate 8 (BitVec.zeroExtend 64
      (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b)) &&& 4294967288#32)) =
    b &&& 248#8 := by revert b; decide

public theorem clamp_hi_b (b : BitVec 8) :
    BitVec.truncate 8 (evalBitfield RegWidth.W32 BitfieldOp.BFM (BitVec.zeroExtend 64 64#32)
      (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b)))) 0 5) =
    (b &&& 127#8) ||| 64#8 := by revert b; decide

public theorem clamp_hi_b_direct (b : BitVec 8) :
    BitVec.truncate 8 (evalBitfield RegWidth.W32 BitfieldOp.BFM (BitVec.zeroExtend 64 64#32)
      (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b)) 0 5) = (b &&& 127#8) ||| 64#8 := by revert b; decide

public theorem clamp_hi_bfm_ze (b : BitVec 8) :
    BitVec.zeroExtend 64 (BitVec.truncate 32 (evalBitfield RegWidth.W32 BitfieldOp.BFM
      (BitVec.zeroExtend 64 64#32) (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b)) 0 5)) =
    evalBitfield RegWidth.W32 BitfieldOp.BFM
      (BitVec.zeroExtend 64 64#32) (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b)) 0 5 := by
  revert b; decide

public theorem pack_loc7_14 (b7 b8 b9 b10 b11 b12 b13 b14 : BitVec 8) :
    (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b7) ||| BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b8) <<< 8 |||
     (BitVec.zeroExtend 64 (word32OfBytesLE [b9, b10, b11, b12] 0) <<< 16 |||
      BitVec.zeroExtend 64 (BitVec.zeroExtend 32 (word16OfBytesLE [b13, b14] 0)) <<< 48)) =
    word64OfBytesLE [b7, b8, b9, b10, b11, b12, b13, b14] 0 := by
  apply bv64_eq_of_le; rw [le64_w64]; close_le_eq

public theorem le16_pack_loc45 (b4 b5 b6 : BitVec 8) :
    BitVec.truncate 16 (BitVec.truncate 32
        (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 (word16OfBytesLE [b4, b5] 0))) |||
      BitVec.zeroExtend 32 b6 <<< 16) = word16OfBytesLE [b4, b5] 0 := by
  apply bv16_eq_of_le; rw [le16_w16]; close_le_eq

public theorem le16_pack_loc45_direct (b4 b5 b6 : BitVec 8) :
    BitVec.truncate 16 (BitVec.zeroExtend 32 (word16OfBytesLE [b4, b5] 0) |||
      BitVec.zeroExtend 32 b6 <<< 16) = word16OfBytesLE [b4, b5] 0 := by
  apply bv16_eq_of_le; rw [le16_w16]; close_le_eq

public theorem trunc8_lsr48_loc6 (b0 b1 b2 b3 b4 b5 b6 : BitVec 8) :
    BitVec.truncate 8 ((BitVec.zeroExtend 64 (word32OfBytesLE [b0, b1, b2, b3] 0) |||
      BitVec.zeroExtend 64 (BitVec.truncate 32
          (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 (word16OfBytesLE [b4, b5] 0))) |||
        BitVec.zeroExtend 32 b6 <<< 16) <<< 32) >>> 48) = b6 := by bv8_eq

public theorem trunc8_lsr48_loc6_direct (b0 b1 b2 b3 b4 b5 b6 : BitVec 8) :
    BitVec.truncate 8 ((BitVec.zeroExtend 64 (word32OfBytesLE [b0, b1, b2, b3] 0) |||
      BitVec.zeroExtend 64 (BitVec.zeroExtend 32 (word16OfBytesLE [b4, b5] 0) |||
        BitVec.zeroExtend 32 b6 <<< 16) <<< 32) >>> 48) = b6 := by bv8_eq

public theorem trunc16_lsr40_w64 (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    BitVec.truncate 16 (word64OfBytesLE [b0, b1, b2, b3, b4, b5, b6, b7] 0 >>> (40 % 64)) =
      word16OfBytesLE [b5, b6] 0 := by
  apply bv16_eq_of_le; rw [le16_w16]; close_le_eq

public theorem trunc8_lsr16_lsr40_w64 (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    BitVec.truncate 8 (BitVec.truncate 32
      (word64OfBytesLE [b0, b1, b2, b3, b4, b5, b6, b7] 0 >>> (40 % 64)) >>> 16) = b7 := by bv8_eq

public theorem trunc32_w64_eq (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    BitVec.truncate 32 (word64OfBytesLE [b0, b1, b2, b3, b4, b5, b6, b7] 0) =
      word32OfBytesLE [b0, b1, b2, b3] 0 := by
  apply bv32_eq_of_le; rw [le32_w32]; close_le_eq

public theorem trunc8_lsr32_w64 (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    BitVec.truncate 8 (word64OfBytesLE [b0, b1, b2, b3, b4, b5, b6, b7] 0 >>> 32) = b4 := by bv8_eq

public theorem trunc32_pack_lo (a b : BitVec 32) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 a ||| BitVec.zeroExtend 64 b <<< 32) = a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.truncate_eq_setWidth, hi]

public theorem trunc32_pack_hi (a b : BitVec 32) :
    BitVec.truncate 32 ((BitVec.zeroExtend 64 a ||| BitVec.zeroExtend 64 b <<< 32) >>> 32) = b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.truncate_eq_setWidth, hi]

public theorem trunc32_or1_shl32 (w : BitVec 32) :
    BitVec.truncate 32 (1#64 ||| BitVec.zeroExtend 64 w <<< 32) = 1#32 := by simp

public theorem trunc32_or1_shl32_hi (w : BitVec 32) :
    BitVec.truncate 32 ((1#64 ||| BitVec.zeroExtend 64 w <<< 32) >>> 32) = w := by
  simpa using trunc32_pack_hi 1#32 w

public theorem trunc8_zext32 (b : BitVec 8) : BitVec.truncate 8 (BitVec.zeroExtend 32 b) = b := by bv_omega
public theorem trunc16_zext32 (w : BitVec 16) : BitVec.truncate 16 (BitVec.zeroExtend 32 w) = w := by bv_omega

public theorem trunc8_zext64_ver (v : BitVec 32) :
    BitVec.truncate 8 (BitVec.zeroExtend 64 v) = BitVec.ofNat 8 v.toNat := by bv_omega

public theorem list_eq_ofFn_32 {bs : List (BitVec 8)} (h : bs.length = 32) :
    ∃ f : Fin 32 → BitVec 8, bs = List.ofFn f :=
  ⟨fun i => bs[i.val]'(by omega), List.ext_getElem (by simp [h]) (fun _ _ _ => by rw [List.getElem_ofFn])⟩

public theorem list_ofFn_32 (f : Fin 32 → BitVec 8) :
    List.ofFn f =
      [f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7, f 8, f 9, f 10, f 11, f 12, f 13, f 14, f 15,
       f 16, f 17, f 18, f 19, f 20, f 21, f 22, f 23, f 24, f 25, f 26, f 27, f 28, f 29, f 30, f 31] := rfl

public theorem clampScalarBytes_ofFn (f : Fin 32 → BitVec 8) :
    clampScalarBytes (List.ofFn f) =
      List.ofFn (fun i : Fin 32 =>
        if i.val = 0 then f 0 &&& 248#8
        else if i.val = 31 then (f 31 &&& 127#8) ||| 64#8
        else f i) := by
  dsimp only [clampScalarBytes, List.ofFn, list_ofFn_32]; simp

macro "ir_join_key" spl:term "," addr:term "," f:term "," heq:term : tactic => `(tactic| (
  have _hjk := ($spl:term $addr:term .full $f:term).symm
  simp only [BitVec.add_assoc, BitVec.reduceAdd, AtomSep.ptsToU128, ← $heq:term] at _hjk
  ir_sep_rw [_hjk]; clear _hjk))

macro "ir_join_clamped" spl:term "," addr:term "," f:term "," heq:term : tactic => `(tactic| (
  have _hjk := ($spl:term $addr:term .full (fun i : Fin 32 =>
    if i.val = 0 then $f 0 &&& 248#8
    else if i.val = 31 then ($f 31 &&& 127#8) ||| 64#8
    else $f i)).symm
  rw [← clampScalarBytes_ofFn, ← $heq:term] at _hjk
  simp only [BitVec.add_assoc, BitVec.reduceAdd, AtomSep.ptsToU128, Fin.val_zero,
    Fin.val_one, Fin.val_ofNat, Nat.reduceEqDiff, ↓reduceIte] at _hjk
  ir_sep_rw [_hjk]; clear _hjk))

macro "ir_join_hkdf_key" spl:term "," addr:term "," f:term "," h32:term "," heq:term : tactic => `(tactic| (
  have _hjk := ($spl:term $addr:term .full $f:term).symm
  rw [← $heq:term, ← keyToBytes32_bytesToKey32 $h32:term] at _hjk
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at _hjk
  ir_sep_rw [_hjk]; clear _hjk))

public theorem list_eq_len7 {bs : List (BitVec 8)} (h : bs.length = 7) :
    ∃ b0 b1 b2 b3 b4 b5 b6, bs = [b0, b1, b2, b3, b4, b5, b6] := by
  rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | _⟩⟩⟩⟩⟩⟩⟩ <;>
    try (simp at h; done)
  exact ⟨b0, b1, b2, b3, b4, b5, b6, rfl⟩

/-! ## 2. Memory Splitting, Re-slicing & Packing Helpers -/

public theorem ptsTo_cons_eq (p : BitVec 64) (dq : Dfrac) (b : BitVec 8) (rest : List (BitVec 8))
    (hlen : rest.length + 1 ≤ 2 ^ 64) :
    ptsTo p dq (b :: rest) = (ptsToU8 p dq b ∗ ptsTo (p + 1#64) dq rest) := by
  simpa [ptsToU8] using ptsTo_append (addr := p) (dq := dq) (bs1 := [b]) (bs2 := rest) (by simp; omega)

public theorem ptsTo_split_n (p : BitVec 64) (dq : Dfrac) (n : Nat) (bs : List (BitVec 8))
    (hn : n ≤ bs.length) (hbnd : bs.length ≤ 2 ^ 64) :
    ptsTo p dq bs = (ptsTo p dq (bs.take n) ∗ ptsTo (p + BitVec.ofNat 64 n) dq (bs.drop n)) := by
  have h2 := ptsTo_append (addr := p) (dq := dq) (bs1 := bs.take n) (bs2 := bs.drop n) (by simp; omega)
  rw [List.length_take, Nat.min_eq_left hn] at h2
  conv_lhs => rw [← List.take_append_drop n bs]
  exact h2

public theorem ptsTo_join_step {p : BitVec 64} {dq : Dfrac} {a b : List (BitVec 8)} {n : Nat}
    (ha : a.length = n) (hb : a.length + b.length ≤ 2 ^ 64) :
    (ptsTo p dq a ∗ ptsTo (p + BitVec.ofNat 64 n) dq b) = ptsTo p dq (a ++ b) := by
  subst ha; exact (ptsTo_append (addr := p) (dq := dq) (bs1 := a) (bs2 := b) hb).symm

public theorem ptsTo_join_off {p o1 o2 : BitVec 64} {dq : Dfrac} {a b : List (BitVec 8)}
    (ho : o1 + BitVec.ofNat 64 a.length = o2) (hb : a.length + b.length ≤ 2 ^ 64) :
    (ptsTo (p + o1) dq a ∗ ptsTo (p + o2) dq b) = ptsTo (p + o1) dq (a ++ b) := by
  rw [show p + o2 = (p + o1) + BitVec.ofNat 64 a.length by rw [← ho, BitVec.add_assoc]]
  exact (ptsTo_append (addr := p + o1) (dq := dq) (bs1 := a) (bs2 := b) hb).symm

macro "close_pts_join" h:ident : tactic => `(tactic| (
  dsimp only [AtomSep.ptsToU64, AtomSep.ptsToU32, AtomSep.ptsToU16, AtomSep.ptsToU8]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, ← AtomSep.sepConj_assoc]
  repeat' (rw [ptsTo_join_off (by simp [$h:ident]) (by simp [$h:ident])]; try simp only [List.append_assoc])))

public theorem ptsTo_eq_u16 (p : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (h2 : bs.length = 2) :
    ptsTo p dq bs = AtomSep.ptsToU16 p dq (word16OfBytesLE bs 0) := by
  rcases bs with _ | ⟨a0, _ | ⟨a1, _ | _⟩⟩ <;> try (simp at h2; done)
  dsimp only [AtomSep.ptsToU16]; rw [le16_w16]

public theorem ptsTo_eq_u32 (p : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (h4 : bs.length = 4) :
    ptsTo p dq bs = ptsToU32 p dq (word32OfBytesLE bs 0) := by
  rcases bs with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | _⟩⟩⟩⟩ <;> try (simp at h4; done)
  dsimp only [ptsToU32]; rw [le32_w32]

public theorem ptsTo_eq_u64 (p : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (h8 : bs.length = 8) :
    ptsTo p dq bs = ptsToU64 p dq (word64OfBytesLE bs 0) := by
  rcases bs with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try (simp at h8; done)
  dsimp only [ptsToU64]; rw [le64_w64]

private theorem ptsTo_eq_u128 (p : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (h16 : bs.length = 16) :
    ptsTo p dq bs = AtomSep.ptsToU128 p dq (word128OfBytesLE bs 0) := by
  dsimp only [AtomSep.ptsToU128]
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega), List.drop_zero, List.take_of_length_le (by omega)]

public theorem ptsToU64_split_u32 (p : BitVec 64) (dq : Dfrac) (w : BitVec 64) :
    ptsToU64 p dq w =
      (ptsToU32 p dq (BitVec.truncate 32 w) ∗ ptsToU32 (p + 4#64) dq (BitVec.truncate 32 (w >>> 32))) := by
  have hle : leBytes64 w = leBytes32 (BitVec.truncate 32 w) ++ leBytes32 (BitVec.truncate 32 (w >>> 32)) := by
    dsimp only [leBytes64, leBytes32, List.cons_append, List.nil_append]; close_le_eq
  dsimp only [ptsToU64, ptsToU32]; rw [hle, ptsTo_append (by simp [leBytes32]), len_le32]

public theorem ptsToU128_eq_pair64 (p : BitVec 64) (dq : Dfrac) (v : BitVec 128) :
    AtomSep.ptsToU128 p dq v =
      (ptsToU64 p dq (BitVec.extractLsb' 0 64 v) ∗ ptsToU64 (p + 8#64) dq (BitVec.extractLsb' 64 64 v)) := by
  dsimp only [AtomSep.ptsToU128, leBytes128, ptsToU64]; rw [ptsTo_append (by simp [leBytes64]), len_le64]

public theorem ptsTo_split_u64_b8 (p : BitVec 64) (w : BitVec 64) :
    ptsToU64 p .full w =
      ptsToU8 p .full (BitVec.truncate 8 w) ∗ ptsToU8 (p + 1#64) .full (BitVec.truncate 8 (w >>> 8)) ∗
      ptsTo (p + 2#64) .full ((leBytes64 w).drop 2) := by
  dsimp only [ptsToU64, ptsToU8]
  have h : leBytes64 w = [BitVec.truncate 8 w] ++ ([BitVec.truncate 8 (w >>> 8)] ++ (leBytes64 w).drop 2) := by
    dsimp only [leBytes64, List.drop, List.cons_append, List.nil_append]
    exact congrArg₂ List.cons (by bv8_eq) (congrArg₂ List.cons (by bv8_eq) rfl)
  rw [h, ptsTo_append (by simp), ptsTo_append (by simp)]
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, BitVec.add_assoc]; rfl

public theorem ptsTo_split_7b_lo (p : BitVec 64) (dq : Dfrac) (b0 b1 b2 b3 b4 b5 b6 : BitVec 8) :
    ptsTo p dq [b0, b1, b2, b3, b4, b5, b6] =
      (ptsToU32 p dq (word32OfBytesLE [b0, b1, b2, b3] 0) ∗ ptsTo (p + 4#64) dq [b4, b5, b6]) := by
  simpa [ptsToU32, le32_w32] using
    ptsTo_append (addr := p) (dq := dq) (bs1 := [b0, b1, b2, b3]) (bs2 := [b4, b5, b6]) (by simp)

public theorem ptsTo_split_7b_hi (p : BitVec 64) (dq : Dfrac) (b0 b1 b2 b3 b4 b5 b6 : BitVec 8) :
    ptsTo p dq [b0, b1, b2, b3, b4, b5, b6] =
      (ptsTo p dq [b0, b1, b2] ∗ ptsToU32 (p + 3#64) dq (word32OfBytesLE [b3, b4, b5, b6] 0)) := by
  simpa [ptsToU32, le32_w32] using
    ptsTo_append (addr := p) (dq := dq) (bs1 := [b0, b1, b2]) (bs2 := [b3, b4, b5, b6]) (by simp)

public theorem ptsTo_split_7b_uninit_lo (p : BitVec 64) :
    ptsToUninit p 7 = (ptsToUninit p 4 ∗ ptsToUninit (p + 4#64) 3) := by
  rw [← ptsToUninit_add (by decide)]

macro "ir_copy_7b_uninit" src:term "," dst:term "," f:term : tactic => `(tactic| (
  ir_sep_rw [ptsTo_split_7b_lo $src .full ($f 0) ($f 1) ($f 2) ($f 3) ($f 4) ($f 5) ($f 6)]
  ir_steps
  ir_sep_rw [← ptsTo_split_7b_lo $src .full ($f 0) ($f 1) ($f 2) ($f 3) ($f 4) ($f 5) ($f 6)]
  ir_sep_rw [ptsTo_split_7b_hi $src .full ($f 0) ($f 1) ($f 2) ($f 3) ($f 4) ($f 5) ($f 6)]
  ir_sep_rw [ptsTo_split_7b_uninit_lo $dst]
  ir_steps))

macro "ir_copy_7b_mat" src:term "," dst:term "," f:term : tactic => `(tactic| (
  ir_materialize_uninit $dst, _u7, _hu7
  rcases list_eq_len7 _hu7 with ⟨_u0, _u1, _u2, _u3, _u4, _u5, _u6, _heq⟩
  rw [_heq]
  ir_sep_rw [ptsTo_split_7b_lo $src .full ($f 0) ($f 1) ($f 2) ($f 3) ($f 4) ($f 5) ($f 6)]
  ir_steps
  ir_sep_rw [← ptsTo_split_7b_lo $src .full ($f 0) ($f 1) ($f 2) ($f 3) ($f 4) ($f 5) ($f 6)]
  ir_sep_rw [ptsTo_split_7b_hi $src .full ($f 0) ($f 1) ($f 2) ($f 3) ($f 4) ($f 5) ($f 6)]
  ir_sep_rw [ptsTo_split_7b_lo $dst .full _u0 _u1 _u2 _u3 _u4 _u5 _u6]
  ir_steps))

public theorem ptsTo_split_11q (p : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (h176 : bs.length = 176) :
    ptsTo p dq bs =
      (AtomSep.ptsToU128 p dq (word128OfBytesLE (bs.take 16) 0) ∗
       AtomSep.ptsToU128 (p + 16#64) dq (word128OfBytesLE ((bs.drop 16).take 16) 0) ∗
       AtomSep.ptsToU128 (p + 32#64) dq (word128OfBytesLE ((bs.drop 32).take 16) 0) ∗
       AtomSep.ptsToU128 (p + 48#64) dq (word128OfBytesLE ((bs.drop 48).take 16) 0) ∗
       AtomSep.ptsToU128 (p + 64#64) dq (word128OfBytesLE ((bs.drop 64).take 16) 0) ∗
       AtomSep.ptsToU128 (p + 80#64) dq (word128OfBytesLE ((bs.drop 80).take 16) 0) ∗
       AtomSep.ptsToU128 (p + 96#64) dq (word128OfBytesLE ((bs.drop 96).take 16) 0) ∗
       AtomSep.ptsToU128 (p + 112#64) dq (word128OfBytesLE ((bs.drop 112).take 16) 0) ∗
       AtomSep.ptsToU128 (p + 128#64) dq (word128OfBytesLE ((bs.drop 128).take 16) 0) ∗
       AtomSep.ptsToU128 (p + 144#64) dq (word128OfBytesLE ((bs.drop 144).take 16) 0) ∗
       AtomSep.ptsToU128 (p + 160#64) dq (word128OfBytesLE (bs.drop 160) 0)) := by
  have step : ∀ (k : Nat), k ≤ 144 →
      ptsTo (p + BitVec.ofNat 64 k) dq (bs.drop k) =
        (AtomSep.ptsToU128 (p + BitVec.ofNat 64 k) dq (word128OfBytesLE ((bs.drop k).take 16) 0) ∗
         ptsTo (p + BitVec.ofNat 64 (k + 16)) dq (bs.drop (k + 16))) := fun k hk => by
    rw [ptsTo_split_n _ dq 16 (bs.drop k) (by simp [h176]; omega) (by simp [h176]; omega),
        ptsTo_eq_u128 _ dq _ (by simp [h176]; omega), List.drop_drop, BitVec.add_assoc, BitVec.ofNat_add]
  have h0 := step 0 (by omega); simp only [BitVec.add_zero, List.drop_zero] at h0
  rw [h0, step 16 (by omega), step 32 (by omega), step 48 (by omega), step 64 (by omega), step 80 (by omega),
      step 96 (by omega), step 112 (by omega), step 128 (by omega), step 144 (by omega),
      ptsTo_eq_u128 _ dq _ (by simp [h176])]

local macro "close_pts_split" : tactic => `(tactic| (
  rw [list_ofFn_32]
  dsimp only [b7, w16, w32, w64, AtomSep.ptsToU32, AtomSep.ptsToU16, AtomSep.ptsToU8, AtomSep.ptsToU64]
  try simp only [le32_w32, le16_w16, le64_w64]
  simp only [← AtomSep.sepConj_assoc]
  repeat' (rw [ptsTo_join_step (by simp) (by simp)]
           simp only [List.cons_append, List.nil_append, BitVec.add_assoc, BitVec.reduceAdd])
  try rfl))

public theorem ptsTo_split_rk (p : BitVec 64) (dq : Dfrac) (f : Fin 32 → BitVec 8) :
    ptsTo p dq (List.ofFn f) =
      (ptsTo p dq (b7 f) ∗ ptsToU64 (p + 7#64) dq (w64 f 7) ∗ ptsToU64 (p + 15#64) dq (w64 f 15) ∗
       ptsToU64 (p + 23#64) dq (w64 f 23) ∗ ptsToU8 (p + 31#64) dq (f 31)) := by close_pts_split

public theorem ptsTo_split_sk_otr (p : BitVec 64) (dq : Dfrac) (f : Fin 32 → BitVec 8) :
    ptsTo p dq (List.ofFn f) =
      (ptsToU8 p dq (f 0) ∗ ptsToU32 (p + 1#64) dq (w32 f 1) ∗ AtomSep.ptsToU16 (p + 5#64) dq (w16 f 5) ∗
       ptsToU64 (p + 7#64) dq (w64 f 7) ∗ ptsToU64 (p + 15#64) dq (w64 f 15) ∗
       ptsToU64 (p + 23#64) dq (w64 f 23) ∗ ptsToU8 (p + 31#64) dq (f 31)) := by close_pts_split

public theorem ptsTo_split_loc_in (p : BitVec 64) (dq : Dfrac) (f : Fin 32 → BitVec 8) :
    ptsTo p dq (List.ofFn f) =
      (ptsToU32 p dq (w32 f 0) ∗ AtomSep.ptsToU16 (p + 4#64) dq (w16 f 4) ∗
       ptsToU8 (p + 6#64) dq (f 6) ∗ ptsToU8 (p + 7#64) dq (f 7) ∗ ptsToU8 (p + 8#64) dq (f 8) ∗
       ptsToU32 (p + 9#64) dq (w32 f 9) ∗ AtomSep.ptsToU16 (p + 13#64) dq (w16 f 13) ∗
       ptsToU64 (p + 15#64) dq (w64 f 15) ∗ ptsToU64 (p + 23#64) dq (w64 f 23) ∗
       ptsToU8 (p + 31#64) dq (f 31)) := by close_pts_split

public theorem ptsTo_split_loc_out (p : BitVec 64) (dq : Dfrac) (f : Fin 32 → BitVec 8) :
    ptsTo p dq (List.ofFn f) =
      (ptsToU32 p dq (w32 f 0) ∗ AtomSep.ptsToU16 (p + 4#64) dq (w16 f 4) ∗ ptsToU8 (p + 6#64) dq (f 6) ∗
       ptsToU64 (p + 7#64) dq (w64 f 7) ∗ ptsToU64 (p + 15#64) dq (w64 f 15) ∗
       ptsToU64 (p + 23#64) dq (w64 f 23) ∗ ptsToU8 (p + 31#64) dq (f 31)) := by close_pts_split

public theorem ptsTo_split_rem (p : BitVec 64) (dq : Dfrac) (f : Fin 32 → BitVec 8) :
    ptsTo p dq (List.ofFn f) =
      (ptsToU32 p dq (w32 f 0) ∗ AtomSep.ptsToU16 (p + 4#64) dq (w16 f 4) ∗
       ptsToU64 (p + 6#64) dq (w64 f 6) ∗ ptsToU64 (p + 14#64) dq (w64 f 14) ∗
       ptsToU64 (p + 22#64) dq (w64 f 22) ∗ AtomSep.ptsToU16 (p + 30#64) dq (w16 f 30)) := by close_pts_split

public theorem ptsTo_split_sr_in (p : BitVec 64) (dq : Dfrac) (f : Fin 32 → BitVec 8) :
    ptsTo p dq (List.ofFn f) =
      (ptsToU32 p dq (w32 f 0) ∗ AtomSep.ptsToU16 (p + 4#64) dq (w16 f 4) ∗ ptsToU8 (p + 6#64) dq (f 6) ∗
       ptsToU64 (p + 7#64) dq (w64 f 7) ∗ ptsToU64 (p + 15#64) dq (w64 f 15) ∗
       ptsToU32 (p + 23#64) dq (w32 f 23) ∗ ptsToU8 (p + 27#64) dq (f 27) ∗
       ptsToU32 (p + 28#64) dq (w32 f 28)) := by close_pts_split

public theorem ptsTo_split_sr_out (p : BitVec 64) (dq : Dfrac) (f : Fin 32 → BitVec 8) :
    ptsTo p dq (List.ofFn f) =
      (ptsToU32 p dq (w32 f 0) ∗ ptsToU64 (p + 4#64) dq (w64 f 4) ∗ ptsToU64 (p + 12#64) dq (w64 f 12) ∗
       ptsToU64 (p + 20#64) dq (w64 f 20) ∗ ptsToU32 (p + 28#64) dq (w32 f 28)) := by close_pts_split

public theorem ptsTo_split_sk_io (p : BitVec 64) (dq : Dfrac) (f : Fin 32 → BitVec 8) :
    ptsTo p dq (List.ofFn f) =
      (ptsToU8 p dq (f 0) ∗ ptsToU32 (p + 1#64) dq (w32 f 1) ∗ AtomSep.ptsToU16 (p + 5#64) dq (w16 f 5) ∗
       ptsToU64 (p + 7#64) dq (w64 f 7) ∗
       AtomSep.ptsToU128 (p + 15#64) dq
         (word128OfBytesLE [f 15, f 16, f 17, f 18, f 19, f 20, f 21, f 22,
                            f 23, f 24, f 25, f 26, f 27, f 28, f 29, f 30] 0) ∗
       ptsToU8 (p + 31#64) dq (f 31)) := by
  rw [(ptsTo_eq_u128 (p + 15#64) dq _ rfl).symm]; close_pts_split

public theorem ptsTo_split_ck_out (p : BitVec 64) (dq : Dfrac) (f : Fin 32 → BitVec 8) :
    ptsTo p dq (List.ofFn f) =
      (ptsToU32 p dq (w32 f 0) ∗ ptsToU64 (p + 4#64) dq (w64 f 4) ∗
       AtomSep.ptsToU16 (p + 12#64) dq (w16 f 12) ∗ ptsToU8 (p + 14#64) dq (f 14) ∗
       ptsToU32 (p + 15#64) dq (w32 f 15) ∗ ptsToU8 (p + 19#64) dq (f 19) ∗
       AtomSep.ptsToU16 (p + 20#64) dq (w16 f 20) ∗ ptsToU8 (p + 22#64) dq (f 22) ∗
       ptsToU64 (p + 23#64) dq (w64 f 23) ∗ ptsToU8 (p + 31#64) dq (f 31)) := by close_pts_split

public theorem ptsTo_reslice_ck11 (p : BitVec 64)
    (b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 : BitVec 8) :
    (AtomSep.ptsToU16 p .full (word16OfBytesLE [b4, b5] 0) ∗ ptsToU8 (p + 2#64) .full b6 ∗
      ptsToU64 (p + 3#64) .full (word64OfBytesLE [b7, b8, b9, b10, b11, b12, b13, b14] 0)) =
    (ptsToU64 p .full (word64OfBytesLE [b4, b5, b6, b7, b8, b9, b10, b11] 0) ∗
      ptsTo (p + 8#64) .full [b12, b13, b14]) := by
  dsimp only [ptsToU64, AtomSep.ptsToU16, ptsToU8]; rw [le16_w16, le64_w64, le64_w64]
  simp only [← sepConj_assoc]; repeat' rw [ptsTo_join_step (by simp) (by simp)]
  rfl

public theorem ptsTo_reslice_b24 (p : BitVec 64) (bs : List (BitVec 8)) (h24 : bs.length = 24) :
    ptsTo p .full bs =
      (ptsToU32 p .full (word32OfBytesLE (bs.take 4) 0) ∗
       AtomSep.ptsToU16 (p + 4#64) .full (word16OfBytesLE ((bs.drop 4).take 2) 0) ∗
       ptsToU64 (p + 6#64) .full (word64OfBytesLE ((bs.drop 6).take 8) 0) ∗
       ptsToU64 (p + 14#64) .full (word64OfBytesLE ((bs.drop 14).take 8) 0) ∗
       ptsTo (p + 22#64) .full (bs.drop 22)) := by
  rw [ptsTo_split_n p .full 4 bs (by omega) (by omega),
      ptsTo_split_n _ .full 2 (bs.drop 4) (by simp [h24]) (by simp [h24]), List.drop_drop,
      ptsTo_split_n _ .full 8 (bs.drop 6) (by simp [h24]) (by simp [h24]), List.drop_drop,
      ptsTo_split_n _ .full 8 (bs.drop 14) (by simp [h24]) (by simp [h24]), List.drop_drop,
      ptsTo_eq_u32 _ .full _ (by simp [h24]), ptsTo_eq_u16 _ .full _ (by simp [h24]),
      ptsTo_eq_u64 _ .full _ (by simp [h24]), ptsTo_eq_u64 _ .full _ (by simp [h24])]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

public theorem ptsTo_join_u64_tail (p w : BitVec 64) (tail : List (BitVec 8)) (hlen : tail.length ≤ 2 ^ 64 - 8) :
    (ptsToU64 p .full w ∗ ptsTo (p + 8#64) .full tail) = ptsTo p .full (leBytes64 w ++ tail) := by
  dsimp only [ptsToU64]; exact ptsTo_join_step (len_le64 w) (by simp; omega)

public theorem ptsTo_join_u64_3 (p w0 w1 w2 : BitVec 64) :
    (ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1 ∗ ptsToU64 (p + 16#64) .full w2) =
      ptsTo p .full (leBytes64 w0 ++ leBytes64 w1 ++ leBytes64 w2) := by
  dsimp only [ptsToU64]; simp only [← sepConj_assoc]
  rw [ptsTo_join_step (len_le64 _) (by simp), ptsTo_join_step (by simp) (by simp)]

public theorem ptsTo_join_pair64_pad24 (p w1 w2 : BitVec 64) (pad24 : List (BitVec 8)) (h24 : pad24.length = 24) :
    (ptsToU64 p .full w1 ∗ ptsToU64 (p + 8#64) .full w2 ∗ ptsTo (p + 16#64) .full pad24) =
      ptsTo p .full (leBytes64 w1 ++ leBytes64 w2 ++ pad24) := by
  dsimp only [ptsToU64]; simp only [← sepConj_assoc]
  rw [ptsTo_join_step (len_le64 _) (by simp), ptsTo_join_step (by simp) (by simp [h24])]

public theorem ptsTo_join_b36_pl40 (p : BitVec 64) (u0 : BitVec 32) (u1 : BitVec 16)
    (u2 u3 : BitVec 64) (pad18 : List (BitVec 8)) (h18 : pad18.length = 18) :
    (ptsToU32 p .full u0 ∗ AtomSep.ptsToU16 (p + 4#64) .full u1 ∗ ptsToU64 (p + 6#64) .full u2 ∗
      ptsToU64 (p + 14#64) .full u3 ∗ ptsTo (p + 22#64) .full pad18) =
      ptsTo p .full (leBytes32 u0 ++ leBytes16 u1 ++ leBytes64 u2 ++ leBytes64 u3 ++ pad18) := by
  dsimp only [ptsToU32, AtomSep.ptsToU16, ptsToU64]; simp only [← sepConj_assoc]
  repeat' (rw [ptsTo_join_step (by simp) (by simp [h18])]; try simp only [List.append_assoc])

public theorem ptsTo_join_spe40 (p w0 w1 w2 : BitVec 64) (w3 : BitVec 16)
    (tail14 : List (BitVec 8)) (h14 : tail14.length = 14) :
    (ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1 ∗ ptsToU64 (p + 16#64) .full w2 ∗
      AtomSep.ptsToU16 (p + 24#64) .full w3 ∗ ptsTo (p + 26#64) .full tail14) =
      ptsTo p .full (leBytes64 w0 ++ leBytes64 w1 ++ leBytes64 w2 ++ leBytes16 w3 ++ tail14) := by
  dsimp only [ptsToU64, AtomSep.ptsToU16]; simp only [← sepConj_assoc]
  repeat' (rw [ptsTo_join_step (by simp) (by simp [h14])]; try simp only [List.append_assoc])

/-! ## 3. `RustVecU8Own`, `CurvePubKeyResultOwn`, & `SessionStructureOwn` Helpers -/

public abbrev PqVecOk (pqCap : Nat) (pqBuf : BitVec 64) (bs : List (BitVec 8)) : Prop :=
  bs.length ≤ pqCap ∧ pqCap < 2 ^ 63 ∧ pqBuf ≠ 0#64 ∧ pqBuf.toNat + pqCap ≤ 2 ^ 64

public abbrev PqTail (block : BitVec 64 → Nat → SepProp) (pqCap : Nat) (pqBuf : BitVec 64)
    (bs : List (BitVec 8)) : SepProp :=
  if pqCap = 0 then emp
  else ptsTo pqBuf .full bs ∗ ptsToUninit (pqBuf + BitVec.ofNat 64 bs.length) (pqCap - bs.length) ∗
    block pqBuf pqCap

public theorem open_vec_at {block : BitVec 64 → Nat → SepProp} (p : BitVec 64) (bs : List (BitVec 8)) :
    RustVecU8Own block p .full bs ⊢
      ∃ₛ cap : Nat, ∃ₛ buf : BitVec 64,
        ⌜p.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ cap ∧ cap < 2 ^ 63 ∧ buf ≠ 0#64 ∧ buf.toNat + cap ≤ 2 ^ 64⌝ ∗
        ptsToU64 p .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (p + 8#64) .full buf ∗
        ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
        (if cap = 0 then emp else ptsTo buf .full bs ∗
          ptsToUninit (buf + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block buf cap) := by
  dsimp only [RustVecU8Own]; simp only [↓reduceIte]; exact Entails.rfl

public theorem vec_slice_open {block : BitVec 64 → Nat → SepProp}
    (cap : Nat) (buf : BitVec 64) (bs : List (BitVec 8)) (hle : bs.length ≤ cap) :
    PqTail block cap buf bs ⊢
      ptsTo buf .full bs ∗
      (if cap = 0 then emp else ptsToUninit (buf + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block buf cap) := by
  dsimp only [PqTail]; split
  · rename_i hc0; rw [List.eq_nil_of_length_eq_zero (show bs.length = 0 by omega), ptsTo_nil, emp_sepConj]; exact Entails.rfl
  · sep_perm

public theorem vec_open_close {block : BitVec 64 → Nat → SepProp}
    (hdr : BitVec 64) (cap : Nat) (buf : BitVec 64) (bs : List (BitVec 8))
    (hp : hdr.toNat + 24 ≤ 2 ^ 64 ∧ PqVecOk cap buf bs) :
    (ptsToU64 hdr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (hdr + 8#64) .full buf ∗
      ptsToU64 (hdr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗ PqTail block cap buf bs) ⊢
    RustVecU8Own block hdr .full bs := by
  dsimp only [RustVecU8Own, PqTail]; simp only [↓reduceIte]
  refine Entails.trans ?_ (sepExists_intro _ cap); refine Entails.trans ?_ (sepExists_intro _ buf)
  rw [pure_eq_emp hp, emp_sepConj]; sep_perm

public theorem pack_empty_vec_u8 {block : BitVec 64 → Nat → SepProp} (hdr : BitVec 64)
    (hhdr24 : hdr.toNat + 24 ≤ 2 ^ 64) :
    (ptsToU64 hdr .full 0#64 ∗ ptsToU64 (hdr + 8#64) .full 1#64 ∗ ptsToU64 (hdr + 16#64) .full 0#64) ⊢
      RustVecU8Own block hdr .full [] := by
  refine Entails.trans ?_ (vec_open_close hdr 0 1#64 [] ⟨hhdr24, Nat.zero_le _, by decide, by decide, by decide⟩)
  dsimp only [PqTail]; simp only [List.length_nil, ↓reduceIte, sepConj_emp]; sep_perm

public theorem vec_slice_close {block : BitVec 64 → Nat → SepProp}
    (hdr : BitVec 64) (cap : Nat) (buf : BitVec 64) (bs : List (BitVec 8))
    (hp : hdr.toNat + 24 ≤ 2 ^ 64 ∧ PqVecOk cap buf bs) :
    (ptsToU64 hdr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (hdr + 8#64) .full buf ∗
      ptsToU64 (hdr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗ ptsTo buf .full bs ∗
      (if cap = 0 then emp else ptsToUninit (buf + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block buf cap)) ⊢
    RustVecU8Own block hdr .full bs := by
  refine Entails.trans ?_ (vec_open_close hdr cap buf bs hp); dsimp only [PqTail]; split
  · rename_i hc0; rw [List.eq_nil_of_length_eq_zero (show bs.length = 0 by omega), ptsTo_nil, emp_sepConj]; sep_perm
  · sep_perm

public theorem pack_opt_sc_none {block : BitVec 64 → Nat → SepProp}
    (p : BitVec 64) (tail96 : List (BitVec 8)) (hp : p.toNat + 104 ≤ 2 ^ 64 ∧ tail96.length = 96) :
    (ptsToU64 p .full vecNoneNicheWord ∗ ptsTo (p + 8#64) .full tail96) ⊢
      OptProtoChainOwn block p .full none := by
  dsimp only [OptProtoChainOwn]; refine Entails.trans ?_ (sepExists_intro _ tail96)
  rw [pure_eq_emp hp, emp_sepConj]; sep_perm

public theorem pack_opt_sc_some {block : BitVec 64 → Nat → SepProp}
    (p : BitVec 64) (ch : ProtoChainData) (hp : p.toNat + 104 ≤ 2 ^ 64) :
    (RustVecU8Own block p .full ch.senderRatchetKey ∗
      RustVecU8Own block (p + 24#64) .full ch.senderRatchetKeyPrivate ∗
      VecProtoMessageKeyOwn block (p + 48#64) .full ch.messageKeys ∗
      OptProtoChainKeyOwn block (p + 72#64) .full ch.chainKey) ⊢ OptProtoChainOwn block p .full (some ch) := by
  dsimp only [OptProtoChainOwn, ProtoChainOwn]; exact AtomSep.pure_sepConj_intro_left hp (by sep_perm)

public theorem pack_opt_ck_none {block : BitVec 64 → Nat → SepProp}
    (p : BitVec 64) (tail24 : List (BitVec 8)) (hp : p.toNat + 32 ≤ 2 ^ 64 ∧ tail24.length = 24) :
    (ptsToU64 p .full vecNoneNicheWord ∗ ptsTo (p + 8#64) .full tail24) ⊢ OptProtoChainKeyOwn block p .full none := by
  dsimp only [OptProtoChainKeyOwn]; refine Entails.trans ?_ (sepExists_intro _ tail24)
  rw [pure_eq_emp hp, emp_sepConj]; sep_perm

public theorem pack_opt_ck_some {block : BitVec 64 → Nat → SepProp}
    (p : BitVec 64) (cap : Nat) (buf : BitVec 64) (ckData : ProtoChainKeyData) (pad4 : List (BitVec 8))
    (hpad : p.toNat + 32 ≤ 2 ^ 64 ∧ pad4.length = 4) (hvec : p.toNat + 24 ≤ 2 ^ 64 ∧ PqVecOk cap buf ckData.key) :
    (ptsToU64 p .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (p + 8#64) .full buf ∗
      ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 ckData.key.length) ∗ PqTail block cap buf ckData.key ∗
      ptsToU32 (p + 24#64) .full ckData.index ∗ ptsTo (p + 28#64) .full pad4) ⊢
    OptProtoChainKeyOwn block p .full (some ckData) := by
  dsimp only [OptProtoChainKeyOwn]; refine Entails.trans ?_ (sepExists_intro _ pad4)
  rw [pure_eq_emp hpad, emp_sepConj]
  refine Entails.trans ?_ (sepConj_mono_left _ (vec_open_close p cap buf ckData.key hvec)); sep_perm

public theorem rustVecU8Own_len_lt (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    RustVecU8Own block ptr dq bs ⊢ ⌜bs.length < 2 ^ 63⌝ ∗ RustVecU8Own block ptr dq bs := by
  unfold RustVecU8Own
  refine AtomSep.sepExists_elim fun cap => AtomSep.sepExists_elim fun buf =>
    AtomSep.pure_sepConj_elim_left fun h => AtomSep.pure_sepConj_intro_left (by omega) ?_
  refine Entails.trans ?_ (sepExists_intro _ cap); refine Entails.trans ?_ (sepExists_intro _ buf)
  exact AtomSep.pure_sepConj_intro_left h Entails.rfl

public theorem sessionStructureOwn_remIk_len_lt {block : BitVec 64 → Nat → SepProp}
    {statePtr : BitVec 64} {sd : ProtoSessionData} :
    SessionStructureOwn block statePtr .full sd ⊢
      ⌜sd.remoteIdentityPublic.length < 2 ^ 63⌝ ∗ SessionStructureOwn block statePtr .full sd := by
  dsimp only [SessionStructureOwn]; refine AtomSep.pure_sepConj_elim_left fun h344 => ?_
  refine Entails.trans
    (sepConj_mono_right _ (sepConj_mono_left _
      (rustVecU8Own_len_lt block (statePtr + 0x18#64) .full sd.remoteIdentityPublic))) ?_
  refine Entails.trans (by sep_perm)
    (AtomSep.pure_sepConj_elim_left (φ := sd.remoteIdentityPublic.length < 2 ^ 63) fun hlt => ?_)
  rw [pure_eq_emp hlt, pure_eq_emp h344, emp_sepConj, emp_sepConj]; sep_perm

public theorem pq_vec_forget_bupd {block : BitVec 64 → Nat → SepProp}
    (pqCap : Nat) (pqBuf : BitVec 64) (bs : List (BitVec 8))
    (hle : bs.length ≤ pqCap) (hbnd : pqBuf.toNat + pqCap ≤ 2 ^ 64) :
    PqTail block pqCap pqBuf bs ⊢ |==> (if pqCap = 0 then emp else ptsToUninit pqBuf pqCap ∗ block pqBuf pqCap) := by
  dsimp only [PqTail]; split
  · exact AtomSep.bupd_intro emp
  · refine Entails.trans (sepConj_mono_left _ (ptsTo_uninit_of_full pqBuf bs)) ?_
    refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
    rw [← sepConj_assoc, ← ptsToUninit_add (by omega), Nat.add_sub_of_le hle]; exact Entails.rfl

public theorem curvePubKeyResultOwn_forget_err (p : BitVec 64) (e : SignalProtocolError) :
    CurvePubKeyResultOwn p .full (.error e) ⊢ ptsToU8 p .full 1#8 ∗ (|==> ptsToUninit (p + 1#64) 39) := by
  have bu_cat : ∀ (q : BitVec 64) (a : List (BitVec 8)) (m n : Nat) (Q : SepProp),
      a.length = m → m + n ≤ 2 ^ 64 → (Q ⊢ |==> ptsToUninit (q + BitVec.ofNat 64 m) n) →
      (ptsTo q .full a ∗ Q) ⊢ |==> ptsToUninit q (m + n) := fun q a m n _ ha hmn hQ =>
    Entails.trans (Entails.trans (AtomSep.sepConj_mono (ha ▸ ptsTo_uninit_of_full q a) hQ)
      (AtomSep.bupd_sepConj _ _)) (bupd_mono (Entails.of_eq (uninit_join_eq rfl hmn)))
  have fin : ∀ (p7 : List (BitVec 8)) (Q : SepProp), p7.length = 7 →
      (Q ⊢ |==> ptsToUninit (p + 8#64) 32) →
      (ptsToU8 p .full 1#8 ∗ ptsTo (p + 1#64) .full p7 ∗ Q) ⊢
        ptsToU8 p .full 1#8 ∗ (|==> ptsToUninit (p + 1#64) 39) := fun p7 _ hp7 hQ =>
    sepConj_mono_right _ (bu_cat (p + 1#64) p7 7 32 _ hp7 (by decide)
      (by simpa [BitVec.add_assoc, BitVec.reduceAdd] using hQ))
  have bu_q : ∀ (q : BitVec 64) (a b : List (BitVec 8)) (m n : Nat),
      a.length = m → b.length = n → m + n ≤ 2 ^ 64 →
      (ptsTo q .full a ∗ ptsTo (q + BitVec.ofNat 64 m) .full b) ⊢ |==> ptsToUninit q (m + n) :=
    fun q a b m n ha hb hmn => bu_cat q a m n _ ha hmn (hb ▸ ptsTo_uninit_of_full _ b)
  dsimp only [CurvePubKeyResultOwn]
  cases e with
  | noKeyTypeIdentifier =>
    refine AtomSep.sepExists_elim fun p7 => AtomSep.sepExists_elim fun t24 =>
      AtomSep.pure_sepConj_elim_left fun ⟨_, hp7, ht24⟩ => ?_
    refine Entails.trans ?_ (fin p7 _ hp7 (by simpa [BitVec.add_assoc, BitVec.reduceAdd] using bu_q (p + 8#64) (leBytes64 0#64) t24 8 24 (len_le64 _) ht24 (by decide)))
    dsimp only [ptsToU64]; sep_perm
  | badKeyType bt =>
    refine AtomSep.sepExists_elim fun p7 => AtomSep.sepExists_elim fun t30 =>
      AtomSep.pure_sepConj_elim_left fun ⟨_, hp7, ht30⟩ => ?_
    refine Entails.trans ?_ (fin p7 _ hp7 (by simpa [BitVec.add_assoc, BitVec.reduceAdd] using bu_q (p + 8#64) [1#8, bt] t30 2 30 rfl ht30 (by decide)))
    sep_perm
  | badKeyLength bl =>
    refine AtomSep.sepExists_elim fun p7 => AtomSep.sepExists_elim fun t16 =>
      AtomSep.pure_sepConj_elim_left fun ⟨_, hp7, ht16⟩ => ?_
    refine Entails.trans ?_ (fin p7 _ hp7 (bu_cat (p + 8#64) (leBytes64 2#64) 8 24 _ (len_le64 _) (by decide)
      (by simpa [BitVec.add_assoc, BitVec.reduceAdd] using
            bu_q (p + 16#64) (leBytes64 (BitVec.ofNat 64 bl)) t16 8 16 (len_le64 _) ht16 (by decide))))
    dsimp only [ptsToU64]; sep_perm
  | _ => exact Entails.trans (Entails.of_eq (sepConj_emp _).symm) (AtomSep.pure_sepConj_elim_left False.elim)

/-! ## 4. Generic `wpOps` Call Wrappers & `AbiCallOk` Combinators -/

section WpOpsCalls
variable {callees : CalleeEnv} {ab : AllocaId → BitVec 64} {rest : List VDec.IR.Op}
  {env : List VDec.IR.Val} {P R : SepProp} {k : List VDec.IR.Val → SepProp → Prop}

local macro "wp_call0" hcall:ident "," abi:term "," preL:term "," postL:term "," sp:term ","
    has:term "," hp:term "," hpull:ident "," hnext:ident : tactic => `(tactic| (
  have _hargs := $has
  refine VDec.IR.wpOps_call0 $hcall
    (by dsimp only [$abi:term]; rw [_hargs, $preL:term]; dsimp only [$sp:term]
        refine Entails.trans $hpull ?_; rw [pure_eq_emp $hp, emp_sepConj]; sep_perm)
    (by dsimp only [$abi:term]; rw [_hargs, $postL:term]; dsimp only [$sp:term]
        exact VDec.IR.wpOps.conseq (by sep_perm) $hnext)))

public theorem wpOps_forget_vec_data (buf : BitVec 64) (cap : Nat) (bs : List (BitVec 8))
    (hle : bs.length ≤ cap) (hbnd : buf.toNat + cap ≤ 2 ^ 64)
    (hpull : P ⊢ ptsTo buf .full bs ∗ ptsToUninit (buf + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ R)
    (hnext : VDec.IR.wpOps callees ab rest env (ptsToUninit buf cap ∗ R) k) :
    VDec.IR.wpOps callees ab rest env P k := by
  have hf : (ptsTo buf .full bs ∗ ptsToUninit (buf + BitVec.ofNat 64 bs.length) (cap - bs.length)) ⊢
      |==> ptsToUninit buf cap :=
    Entails.trans (sepConj_mono_left _ (ptsTo_uninit_of_full buf bs))
      (Entails.trans (bupd_frame_r _ _) (bupd_mono (by
        rw [← ptsToUninit_add (addr := buf) (m := bs.length) (n := cap - bs.length) (by omega),
            Nat.add_sub_of_le hle]; exact Entails.rfl)))
  exact VDec.IR.wpOps.conseq
    (Entails.trans (Entails.trans hpull (Entails.of_eq (sepConj_assoc _ _ _).symm))
      (Entails.trans (sepConj_mono_left R hf) (bupd_frame_r _ _)))
    (VDec.IR.wpOps.bupd hnext)

public theorem wpOps_call_dealloc_gen {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} (symId a0 a1 a2 : Nat) (ptr : BitVec 64) (req pa sa : Nat)
    (hcall : callees.hasCall symId
      (abiCallSpec 3 0 (freeBlockNoRefundSpec m.Heap m.Block ptr req pa sa m.freeStackNeed)))
    (ha0 : VDec.IR.envGet env a0 = .i64 ptr) (ha1 : VDec.IR.envGet env a1 = .i64 (BitVec.ofNat 64 req))
    (ha2 : VDec.IR.envGet env a2 = .i64 1#64) (hptr : ptr ≠ 0#64)
    (hpull : P ⊢ ptsToUninit ptr req ∗ m.Block ptr req ∗ m.Heap pa sa ∗ R)
    (hnext : VDec.IR.wpOps callees ab rest env (m.Heap pa sa ∗ R) k) :
    VDec.IR.wpOps callees ab (.call symId [a0, a1, a2] 0 :: rest) env P k := by
  wp_call0 hcall, abiCallSpec, VDec.Lift.abiCallPre_3, VDec.Lift.abiCallPost_0, freeBlockNoRefundSpec,
    (show VDec.IR.envGetList env [a0, a1, a2] = [.i64 ptr, .i64 (BitVec.ofNat 64 req), .i64 1#64] by
      simp [VDec.IR.envGetList, ha0, ha1, ha2]), ⟨rfl, hptr⟩, hpull, hnext

public theorem wpOps_call_deser_gen (symId aSret aPtr aLen : Nat) (sretPtr slicePtr : BitVec 64)
    (dqSlice : Dfrac) (bs : List (BitVec 8))
    (hcall : callees.hasCall symId (abiCallSpecSret 2 0 (publicKeyDeserializeSpec sretPtr slicePtr dqSlice bs)))
    (ha0 : VDec.IR.envGet env aSret = .i64 sretPtr) (ha1 : VDec.IR.envGet env aPtr = .i64 slicePtr)
    (ha2 : VDec.IR.envGet env aLen = .i64 (BitVec.ofNat 64 bs.length))
    (hpure : bs.length < 2 ^ 63 ∧ sretPtr.toNat + 40 ≤ 2 ^ 64 ∧ slicePtr.toNat + bs.length ≤ 2 ^ 64)
    (hpull : P ⊢ ptsToUninit sretPtr 40 ∗ ptsTo slicePtr dqSlice bs ∗ R)
    (hnext : VDec.IR.wpOps callees ab rest env
      (CurvePubKeyResultOwn sretPtr .full (PublicKey.deserialize bs) ∗ ptsTo slicePtr dqSlice bs ∗ R) k) :
    VDec.IR.wpOps callees ab (.call symId [aSret, aPtr, aLen] 0 :: rest) env P k := by
  wp_call0 hcall, abiCallSpecSret, VDec.Lift.abiCallPreSret_2, VDec.Lift.abiCallPostSret_0, publicKeyDeserializeSpec,
    (show VDec.IR.envGetList env [aSret, aPtr, aLen] = [.i64 sretPtr, .i64 slicePtr, .i64 (BitVec.ofNat 64 bs.length)] by
      simp [VDec.IR.envGetList, ha0, ha1, ha2]), ⟨rfl, rfl, rfl, hpure⟩, hpull, hnext

public theorem wpOps_call_remik_gen {pl : LinkPlacement} {block : BitVec 64 → Nat → SepProp}
    (symId aSret aSelf : Nat) (remSret statePtr : BitVec 64) (sdAfter : ProtoSessionData)
    (hcall : callees.hasCall symId
      (abiCallSpecSret 1 0 (sessionStateRemoteIkExactSpec pl block remSret statePtr .full sdAfter 176)))
    (ha0 : VDec.IR.envGet env aSret = .i64 remSret) (ha1 : VDec.IR.envGet env aSelf = .i64 statePtr)
    (hpure : remSret.toNat % 8 = 0 ∧ remSret.toNat + 56 ≤ 2 ^ 64 ∧ sdAfter.remoteIdentityPublic.length < 2 ^ 63)
    (hpull : P ⊢ ptsToUninit remSret 56 ∗ SessionStructureOwn block statePtr .full sdAfter ∗ R)
    (hnext : VDec.IR.wpOps callees ab rest env
      (RemoteIkExactResultOwn pl remSret .full (protoRemoteIkDecode sdAfter.remoteIdentityPublic) ∗
        SessionStructureOwn block statePtr .full sdAfter ∗ R) k) :
    VDec.IR.wpOps callees ab (.call symId [aSret, aSelf] 0 :: rest) env P k := by
  wp_call0 hcall, abiCallSpecSret, VDec.Lift.abiCallPreSret_1, VDec.Lift.abiCallPostSret_0, sessionStateRemoteIkExactSpec,
    (show VDec.IR.envGetList env [aSret, aSelf] = [.i64 remSret, .i64 statePtr] by
      simp [VDec.IR.envGetList, ha0, ha1]), ⟨rfl, rfl, hpure⟩, hpull, hnext

public theorem wpOps_call_drop_spe_gen (symId a0 : Nat) (selfPtr : BitVec 64) (tag : Nat) (payload40 : List (BitVec 8))
    (hcall : callees.hasCall symId (abiCallSpec 1 1 (dropGlueSpeCopySpec selfPtr tag payload40)))
    (ha0 : VDec.IR.envGet env a0 = .i64 selfPtr)
    (hpure : selfPtr.toNat + 48 ≤ 2 ^ 64 ∧ tag ≤ 27 ∧ isSpeCopyTag tag = true ∧ payload40.length = 40)
    (hpull : P ⊢ ptsToU64 selfPtr .full (speTagBaseWord + BitVec.ofNat 64 tag) ∗ ptsTo (selfPtr + 8#64) .full payload40 ∗ R)
    (hnext : ∀ r0 : BitVec 64, VDec.IR.wpOps callees ab rest (.i64 r0 :: env) (ptsToUninit selfPtr 48 ∗ R) k) :
    VDec.IR.wpOps callees ab (.call symId [a0] 1 :: rest) env P k := by
  have hargs : VDec.IR.envGetList env [a0] = [.i64 selfPtr] := by simp [VDec.IR.envGetList, ha0]
  refine VDec.IR.wpOps_call1 hcall
    (by dsimp only [abiCallSpec]; rw [hargs, VDec.Lift.abiCallPre_1]; dsimp only [dropGlueSpeCopySpec]
        refine Entails.trans hpull ?_; rw [pure_eq_emp ⟨rfl, hpure⟩, emp_sepConj]; sep_perm)
    fun r0 => by
      dsimp only [abiCallSpec]; rw [hargs, VDec.Lift.abiCallPost_1]; dsimp only [dropGlueSpeCopySpec]
      exact VDec.IR.wpOps.conseq (by sep_perm) (hnext r0)

public theorem wpOps_call_drop_vc_gen {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} (symId a0 : Nat) (hdrPtr : BitVec 64) (chs : List ProtoChainData) (pa sa : Nat)
    (hcall : callees.hasCall symId
      (abiCallSpec 1 0 (dropGlueVecChainSpec m.Heap m.Block hdrPtr chs pa sa m.freeStackNeed)))
    (ha0 : VDec.IR.envGet env a0 = .i64 hdrPtr)
    (hpull : P ⊢ VecProtoChainOwn m.Block hdrPtr .full chs ∗ m.Heap pa sa ∗ R)
    (hnext : VDec.IR.wpOps callees ab rest env (ptsToUninit hdrPtr 24 ∗ m.Heap pa sa ∗ R) k) :
    VDec.IR.wpOps callees ab (.call symId [a0] 0 :: rest) env P k := by
  wp_call0 hcall, abiCallSpec, VDec.Lift.abiCallPre_1, VDec.Lift.abiCallPost_0, dropGlueVecChainSpec,
    (show VDec.IR.envGetList env [a0] = [.i64 hdrPtr] by simp [VDec.IR.envGetList, ha0]), rfl, hpull, hnext

end WpOpsCalls

public theorem abiCallOk_absorb_pers {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx F : SepProp} [SepPersistent ctx] [SepPersistent F] {spec : AbiSpec}
    (hF : ctx ⊢ F) (h : AbiCallOk onExit pc ctx (spec.frame F)) : AbiCallOk onExit pc ctx spec := by
  intro rb req hsp hreq
  refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ (h rb req hsp hreq))
  · dsimp only [AbiSpec.frame]
    have hdup : ctx ⊢ ctx ∗ F := Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono_right ctx hF)
    sep_rw [hdup]; sep_perm
  · intro pc'; dsimp only [AbiSpec.frame]
    refine sepConj_mono_right _ (AtomSep.sepExists_mono fun rb' =>
      sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (AtomSep.sepConj_elim_left _ _))))

public theorem remote_ik_spec_lift_exact {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {block : BitVec 64 → Nat → SepProp}
    {remSret statePtr : BitVec 64} {sd sdAfter : ProtoSessionData}
    (hrem_eq : sdAfter.remoteIdentityPublic = sd.remoteIdentityPublic)
    (hok : sd.remoteIdentityPublic.isEmpty = true ∨ ∃ ik, decodeIdentityKey sd.remoteIdentityPublic = .ok ik)
    (hSpec : AbiCallOk onExit (pl.symAddr SessionBuild1.sessionStateRemoteIkSym) ctx
      (sessionStateRemoteIkSpec block remSret statePtr .full sdAfter 176)) :
    AbiCallOk onExit (pl.symAddr SessionBuild1.sessionStateRemoteIkSym) ctx
      (sessionStateRemoteIkExactSpec pl block remSret statePtr .full sdAfter 176) := by
  intro rb cap hsp hcap
  refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ (hSpec rb cap hsp hcap))
  · dsimp only [sessionStateRemoteIkSpec, sessionStateRemoteIkExactSpec]
    sep_cancel; rcases ‹_ ∧ _› with ⟨h1, h2, _, h4, h5⟩; exact ⟨h1, h2, h4, h5⟩
  · intro pc'; dsimp only [sessionStateRemoteIkSpec, sessionStateRemoteIkExactSpec]; rw [hrem_eq]
    rcases hok with hemp | ⟨ik, hik⟩
    · simp only [hemp, ↓reduceIte]; exact Entails.rfl
    · cases hemp : sd.remoteIdentityPublic.isEmpty <;>
        simp only [Bool.false_eq_true, ↓reduceIte, hik, Except.map] <;> exact Entails.rfl

private theorem packArgsAux_cons_i64 {r out : AtomSep.MachineRegs} {i n : Nat}
    {xs : List VDec.IR.Val} (h : VDec.Lift.packArgsAux r i (n + 1) xs = some out) :
    ∃ (a : BitVec 64) (ys : List VDec.IR.Val) (r' : AtomSep.MachineRegs),
      xs = .i64 a :: ys ∧ VDec.Lift.packArgsAux r' (i + 1) n ys = some out := by
  rcases xs with _ | ⟨v, ys⟩; · simp [VDec.Lift.packArgsAux] at h
  cases v with | i64 a => exact ⟨a, ys, _, rfl, h⟩ | _ => simp [VDec.Lift.packArgsAux] at h

private theorem packArgsAux_zero_nil {r out : AtomSep.MachineRegs} {i : Nat}
    {xs : List VDec.IR.Val} (h : VDec.Lift.packArgsAux r i 0 xs = some out) : xs = [] := by
  cases xs with | nil => rfl | cons _ _ => simp [VDec.Lift.packArgsAux] at h

public theorem packArgsSret_1_some {args : List VDec.IR.Val} {regs : AtomSep.MachineRegs}
    (h : VDec.Lift.packArgsSret 1 args = some regs) : ∃ a0 a1 : BitVec 64, args = [.i64 a0, .i64 a1] := by
  rcases args with _ | ⟨v0, _⟩; · simp [VDec.Lift.packArgsSret] at h
  cases v0 with
  | i64 a0 => obtain ⟨a1, _, _, rfl, h1⟩ := packArgsAux_cons_i64 h; rw [packArgsAux_zero_nil h1]; exact ⟨a0, a1, rfl⟩
  | _ => simp [VDec.Lift.packArgsSret] at h

public theorem packArgsSret_5_some {args : List VDec.IR.Val} {regs : AtomSep.MachineRegs}
    (h : VDec.Lift.packArgsSret 5 args = some regs) :
    ∃ a0 a1 a2 a3 a4 a5 : BitVec 64, args = [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5] := by
  rcases args with _ | ⟨v0, _⟩; · simp [VDec.Lift.packArgsSret] at h
  cases v0 with
  | i64 a0 =>
    obtain ⟨a1, _, _, rfl, h1⟩ := packArgsAux_cons_i64 h; obtain ⟨a2, _, _, rfl, h2⟩ := packArgsAux_cons_i64 h1
    obtain ⟨a3, _, _, rfl, h3⟩ := packArgsAux_cons_i64 h2; obtain ⟨a4, _, _, rfl, h4⟩ := packArgsAux_cons_i64 h3
    obtain ⟨a5, _, _, rfl, h5⟩ := packArgsAux_cons_i64 h4; rw [packArgsAux_zero_nil h5]
    exact ⟨a0, a1, a2, a3, a4, a5, rfl⟩
  | _ => simp [VDec.Lift.packArgsSret] at h

end LibsignalBinary.Proofs.Protocol.TripleRatchetV1Common
