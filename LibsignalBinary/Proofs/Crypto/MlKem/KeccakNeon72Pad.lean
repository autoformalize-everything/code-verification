/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import ProofLib.ABI.V2
public import ProofLib.VDec.V2
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonPermuteBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonPermute -- proof-setup: allow-public-import
import ProofLib.IPM
import LibsignalBinary.Proofs.Crypto.MlKem.SimdEval
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonLoadSqueeze

/-!
# Shared V2 Stack-Padding, Rate-XOR, Squeeze, & Callee Bridges (`KeccakNeon72Pad`)

Pure and `AtomSep.*` separation-logic helpers shared across the ProofLib V2 NEON sponge
proofs (`KeccakNeonBlockSim`, `KeccakNeon72`, and `KeccakNeon136`) (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon72Pad

open Arm64 (leBytes64 leBytes128 word64OfBytesLE word128OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  Dfrac AbiCallOk SepProp Entails Reaches emp ptsTo ptsToUninit
  ptsTo_append sepConj_mono_right sepExists_mono
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open AtomSep.ABI.V2 (AbiVal RegLoc CallSig CallSpec FnSpecAt fnSpecAt_of_abiCallOk_conseq readGpr8)
open VDec.IR (AllocaId Val)
open VDec.V2 (CallCfg wpOps wpOps_storePairQ_uninit)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak (
  KeccakState keccakZeroState keccakF1600 packLane64 unpackLane64 keccakExtractRate keccakAbsorb
  sha3_256List sha3_512List shake256List
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (
  lane64 pack2x64 lane64_pack2x64
)
open LibsignalBinary.Proofs.Crypto.MlKem.SimdEval (ext_lane64 lane64_xor)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (
  KeccakNeonLoadedCtx loadBlock136Atom squeeze2_136Atom
  keccak2_136_06Atom keccak2_136_1fAtom keccak2_72_06Atom
  keccakXorBlock dualLane lane64_dualLane dualLane_zero packDualState
  word64OfBytesLE_eq_packLane64 leBytes128_pack2x64
  zip1_2d_pack zip2_2d_pack ld1_d1_pack ld2_2d_s0 ld2_2d_s1
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec (
  keccakSlicePairBytes
  keccak2_136_06Spec keccak2_136_06SingleSpec
  keccak2_136_1fSpec keccak2_136_1fSingleSpec
  keccak2_72_06Spec keccak2_72_06SingleSpec
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonPermuteBase (
  ptsTo_dfracHalve umulh_lsr7_eq_div136 keccakLastBlock stackPadBlock_eq_keccakLastBlock
  keccakAbsorbPrefix_zero keccakAbsorb_eq_final
  sha3_256List_eq_extract4 sha3_512List_eq_extract8 shake256List_32_eq_extract4 shake256List_128_eq_extract16
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonPermute (scratchSlot128)

open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonLoadSqueeze (
  lane64_word128 unpackLane64_length keccakExtractPrefix keccakExtractPrefix_eq_spongeOut
  Squeeze2_136Ctx squeeze2_136_32Spec squeeze2_136_128Spec
  squeeze2_136_32_atom_ok squeeze2_136_128_atom_ok
  LoadBlock136Ctx loadBlock136Spec load_block_136_atom_ok
)

/-! ## 1. Descriptor Splitting, Zero Chunks, & Stack Pad Assembly -/

theorem ptsTo_keccakSlicePairBytes (desc : BitVec 64) (dq : Dfrac)
    (p0 : BitVec 64) (len0 : Nat) (p1 : BitVec 64) (len1 : Nat) :
    ptsTo desc dq (keccakSlicePairBytes p0 len0 p1 len1) =
      (ptsTo desc dq (leBytes64 p0) ∗
        ptsTo (desc + 8#64) dq (leBytes64 (BitVec.ofNat 64 len0)) ∗
        ptsTo (desc + 16#64) dq (leBytes64 p1) ∗
        ptsTo (desc + 24#64) dq (leBytes64 (BitVec.ofNat 64 len1))) := by
  unfold keccakSlicePairBytes
  rw [List.append_assoc, List.append_assoc,
    ptsTo_append (by simp), AtomSep.Pure.leBytes64_length,
    ptsTo_append (by simp), AtomSep.Pure.leBytes64_length,
    ptsTo_append (by simp), AtomSep.Pure.leBytes64_length]
  simp only [AtomSep.atomAddr_add_off_add]

theorem leBytes128_zero_eq : leBytes128 0#128 = List.replicate 16 0#8 := by decide
theorem leBytes64_zero_eq : leBytes64 0#64 = List.replicate 8 0#8 := by decide

private theorem flatten_replicate_replicate {α : Type*} (m : Nat) (x : α) :
    ∀ n : Nat, (List.replicate n (List.replicate m x)).flatten = List.replicate (n * m) x
  | 0 => by simp
  | n + 1 => by
    rw [List.replicate_succ, List.flatten_cons, flatten_replicate_replicate m x n,
      Nat.succ_mul, Nat.add_comm, List.replicate_add]

theorem packDualState_zero :
    packDualState keccakZeroState keccakZeroState = List.replicate 400 0#8 := by
  unfold packDualState; simp only [dualLane_zero, leBytes128_zero_eq]
  rw [List.map_const', List.length_range, flatten_replicate_replicate]

/-- Contiguous list of zero-byte `ptsTo` chunks starting at `base + off`. -/
@[expose] def zeroChunks (base : BitVec 64) (off : Nat) : List Nat → SepProp
  | [] => emp
  | [n] => ptsTo (base + BitVec.ofNat 64 off) .full (List.replicate n 0#8)
  | n :: m :: rest =>
    ptsTo (base + BitVec.ofNat 64 off) .full (List.replicate n 0#8) ∗
    zeroChunks base (off + n) (m :: rest)

theorem ptsTo_zeroChunks_eq (base : BitVec 64) (off : Nat) :
    ∀ (sizes : List Nat), sizes ≠ [] → sizes.sum ≤ 2 ^ 64 →
      ptsTo (base + BitVec.ofNat 64 off) .full (List.replicate sizes.sum 0#8) =
      zeroChunks base off sizes
  | [], hne, _ => absurd rfl hne
  | [_], _, _ => by simp [zeroChunks]
  | n :: m :: rest, _, hsum => by
    have h1 : n + (m :: rest).sum ≤ 2 ^ 64 := by simpa [List.sum_cons] using hsum
    rw [show (n :: m :: rest).sum = n + (m :: rest).sum from rfl, List.replicate_add,
      ptsTo_append (by simp only [List.length_replicate]; exact h1), List.length_replicate,
      AtomSep.atomAddr_add_off_add,
      ptsTo_zeroChunks_eq base (off + n) (m :: rest) (List.cons_ne_nil _ _) (by omega)]
    rfl

/-- Pre-`0x80` stack pad buffer (`rem ++ [ds] ++ 0^(rateBytes - 1 - rem.length)`). -/
@[expose] def padPreLast (rateBytes : Nat) (ds : BitVec 8) (rem : List (BitVec 8)) : List (BitVec 8) :=
  rem ++ [ds] ++ List.replicate (rateBytes - 1 - rem.length) 0#8

theorem padPreLast_length {rateBytes : Nat} (ds : BitVec 8) (rem : List (BitVec 8))
    (hlt : rem.length < rateBytes) : (padPreLast rateBytes ds rem).length = rateBytes := by
  unfold padPreLast; simp; omega

private theorem rem_drop_length_lt {rateBytes : Nat} (hrate : 0 < rateBytes) (msg : List (BitVec 8)) :
    (msg.drop ((msg.length / rateBytes) * rateBytes)).length = msg.length % rateBytes ∧
    (msg.drop ((msg.length / rateBytes) * rateBytes)).length < rateBytes := by
  have hdiv : (msg.length / rateBytes) * rateBytes + msg.length % rateBytes = msg.length := by
    have := Nat.div_add_mod msg.length rateBytes; rw [Nat.mul_comm] at this; exact this
  have hlen : (msg.drop ((msg.length / rateBytes) * rateBytes)).length = msg.length % rateBytes := by
    simp; omega
  exact ⟨hlen, hlen ▸ Nat.mod_lt _ hrate⟩

theorem replicate_split_at (pad : BitVec 64) {rateBytes remLen : Nat}
    (hle : remLen ≤ rateBytes) (hbnd : rateBytes ≤ 2 ^ 64) :
    ptsTo pad .full (List.replicate rateBytes 0#8) =
      (ptsTo pad .full (List.replicate remLen 0#8) ∗
        ptsTo (pad + BitVec.ofNat 64 remLen) .full (List.replicate (rateBytes - remLen) 0#8)) := by
  conv => lhs; rw [show rateBytes = remLen + (rateBytes - remLen) by omega, List.replicate_add]
  rw [ptsTo_append (by simp; omega), List.length_replicate]

theorem pad_pre_strb (pad : BitVec 64) {rateBytes remLen : Nat}
    (hlt : remLen < rateBytes) (hbnd : rateBytes ≤ 2 ^ 64) :
    ptsTo (pad + BitVec.ofNat 64 remLen) .full (List.replicate (rateBytes - remLen) 0#8) =
      (ptsTo (pad + BitVec.ofNat 64 remLen) .full [0#8] ∗
        ptsTo (pad + BitVec.ofNat 64 (remLen + 1)) .full
          (List.replicate (rateBytes - 1 - remLen) 0#8)) := by
  rw [show rateBytes - remLen = 1 + (rateBytes - 1 - remLen) by omega, List.replicate_add,
    show List.replicate 1 (0#8 : BitVec 8) = [0#8] from rfl, ptsTo_append (by simp; omega)]
  simp only [List.length_singleton, AtomSep.atomAddr_add_off_add]

theorem pad_after_strb_merge (pad : BitVec 64) {rateBytes : Nat} (ds : BitVec 8)
    (rem : List (BitVec 8)) (hlt : rem.length < rateBytes) (hbnd : rateBytes ≤ 2 ^ 64) :
    (ptsTo pad .full rem ∗
      ptsTo (pad + BitVec.ofNat 64 rem.length) .full [ds] ∗
      ptsTo (pad + BitVec.ofNat 64 (rem.length + 1)) .full
        (List.replicate (rateBytes - 1 - rem.length) 0#8)) =
    ptsTo pad .full (padPreLast rateBytes ds rem) := by
  have ha : pad + BitVec.ofNat 64 (rem.length + 1) =
      (pad + BitVec.ofNat 64 rem.length) + BitVec.ofNat 64 ([ds] : List (BitVec 8)).length := by
    simp only [List.length_singleton, AtomSep.atomAddr_add_off_add]
  rw [ha, ← ptsTo_append (by simp; omega), ← ptsTo_append (by simp; omega)]
  unfold padPreLast; rw [List.append_assoc]

theorem pad0_split_last (pad : BitVec 64) {rateBytes : Nat} (hrate : 0 < rateBytes)
    (ds : BitVec 8) (rem : List (BitVec 8)) (hlt : rem.length < rateBytes)
    (hbnd : rateBytes ≤ 2 ^ 64) :
    ptsTo pad .full (padPreLast rateBytes ds rem) =
      (ptsTo pad .full ((padPreLast rateBytes ds rem).take (rateBytes - 1)) ∗
        ptsTo (pad + BitVec.ofNat 64 (rateBytes - 1)) .full
          [(padPreLast rateBytes ds rem).getD (rateBytes - 1) 0#8]) := by
  have hlen := padPreLast_length ds rem hlt
  have hsplit : padPreLast rateBytes ds rem =
      (padPreLast rateBytes ds rem).take (rateBytes - 1) ++
      [(padPreLast rateBytes ds rem).getD (rateBytes - 1) 0#8] := by
    apply List.ext_getElem (by simp [hlen]; omega)
    intro i hi1 hi2
    by_cases hi : i < rateBytes - 1
    · rw [List.getElem_append_left (by simp [hlen]; omega), List.getElem_take]
    · have heq : i = rateBytes - 1 := by omega
      subst heq; rw [List.getElem_append_right (by simp [hlen])]
      simp [hlen, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (show rateBytes - 1 < (padPreLast rateBytes ds rem).length by omega)]
  conv => lhs; rw [hsplit]
  rw [ptsTo_append (by simp [hlen]; omega),
    show ((padPreLast rateBytes ds rem).take (rateBytes - 1)).length = rateBytes - 1 by simp [hlen]]

theorem padPreLast_or_eq_keccakLastBlock {rateBytes : Nat} (hrate : 0 < rateBytes)
    {ds : BitVec 8} (hds : ds &&& 0x80#8 = 0#8) (msg : List (BitVec 8)) :
    (padPreLast rateBytes ds (msg.drop ((msg.length / rateBytes) * rateBytes))).take (rateBytes - 1) ++
      [(padPreLast rateBytes ds (msg.drop ((msg.length / rateBytes) * rateBytes))).getD (rateBytes - 1) 0#8 ||| 0x80#8] =
    keccakLastBlock rateBytes ds msg := by
  set rem := msg.drop ((msg.length / rateBytes) * rateBytes)
  have ⟨hrem_len, hrem_lt⟩ := rem_drop_length_lt hrate msg
  have hpre_eq : padPreLast rateBytes ds rem =
      rem ++ [ds] ++ List.replicate (rateBytes - 1 - msg.length % rateBytes) 0#8 := by
    unfold padPreLast; rw [hrem_len]
  rw [← stackPadBlock_eq_keccakLastBlock hrate hds msg]
  change (padPreLast rateBytes ds rem).take (rateBytes - 1) ++
      [(padPreLast rateBytes ds rem).getD (rateBytes - 1) 0#8 ||| 0x80#8] =
    (rem ++ [ds] ++ List.replicate (rateBytes - 1 - msg.length % rateBytes) 0#8).set (rateBytes - 1)
      ((rem ++ [ds] ++ List.replicate (rateBytes - 1 - msg.length % rateBytes) 0#8).getD (rateBytes - 1) 0#8 ||| 0x80#8)
  rw [← hpre_eq]
  have hlen := padPreLast_length ds rem hrem_lt
  apply List.ext_getElem (by simp [hlen]; omega)
  intro i hi1 hi2
  by_cases hi : i < rateBytes - 1
  · rw [List.getElem_append_left (by simp [hlen]; omega), List.getElem_take, List.getElem_set_ne (by omega)]
  · have heq : i = rateBytes - 1 := by simp [hlen] at hi2; omega
    subst heq; rw [List.getElem_append_right (by simp [hlen]), List.getElem_set_self (by omega)]; simp [hlen]

theorem pad0_merge_last (pad : BitVec 64) {rateBytes : Nat} (hrate : 0 < rateBytes)
    {ds : BitVec 8} (hds : ds &&& 0x80#8 = 0#8) (msg : List (BitVec 8))
    (hbnd : rateBytes ≤ 2 ^ 64) :
    (ptsTo pad .full ((padPreLast rateBytes ds (msg.drop ((msg.length / rateBytes) * rateBytes))).take (rateBytes - 1)) ∗
      ptsTo (pad + BitVec.ofNat 64 (rateBytes - 1)) .full
        [(padPreLast rateBytes ds (msg.drop ((msg.length / rateBytes) * rateBytes))).getD (rateBytes - 1) 0#8 ||| 0x80#8]) =
    ptsTo pad .full (keccakLastBlock rateBytes ds msg) := by
  have htake : ((padPreLast rateBytes ds (msg.drop ((msg.length / rateBytes) * rateBytes))).take (rateBytes - 1)).length =
      rateBytes - 1 := by simp [padPreLast_length ds _ (rem_drop_length_lt hrate msg).2]
  rw [show pad + BitVec.ofNat 64 (rateBytes - 1) =
        pad + BitVec.ofNat 64 ((padPreLast rateBytes ds _).take (rateBytes - 1)).length by rw [htake],
    ← ptsTo_append (by simp [htake]; omega)]
  exact congrArg (ptsTo pad .full) (padPreLast_or_eq_keccakLastBlock hrate hds msg)

theorem truncate8_or32_0x80 (b : BitVec 8) :
    ((b.zeroExtend 32 ||| 0x80#32).truncate 8) = (b ||| 0x80#8) := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk; simp [hk]

theorem word128OfBytesLE_padPreLast_take {rateBytes : Nat} (hrate : 0 < rateBytes)
    {ds : BitVec 8} (hds : ds &&& 0x80#8 = 0#8) (msg : List (BitVec 8))
    {off : Nat} (hoff : off + 16 ≤ rateBytes - 1) :
    word128OfBytesLE ((padPreLast rateBytes ds (msg.drop ((msg.length / rateBytes) * rateBytes))).take (rateBytes - 1)) off =
      word128OfBytesLE (keccakLastBlock rateBytes ds msg) off := by
  have htake : ((padPreLast rateBytes ds (msg.drop ((msg.length / rateBytes) * rateBytes))).take (rateBytes - 1)).length =
      rateBytes - 1 := by simp [padPreLast_length ds _ (rem_drop_length_lt hrate msg).2]
  have hgd : ∀ k, k < rateBytes - 1 →
      ((padPreLast rateBytes ds (msg.drop ((msg.length / rateBytes) * rateBytes))).take (rateBytes - 1)).getD k 0#8 =
      (keccakLastBlock rateBytes ds msg).getD k 0#8 := fun k hk => by
    rw [← padPreLast_or_eq_keccakLastBlock hrate hds msg, List.getD_eq_getElem?_getD,
      List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]
  have h32 : ∀ j, j + 4 ≤ rateBytes - 1 →
      Arm64.word32OfBytesLE ((padPreLast rateBytes ds (msg.drop ((msg.length / rateBytes) * rateBytes))).take (rateBytes - 1)) j =
      Arm64.word32OfBytesLE (keccakLastBlock rateBytes ds msg) j := fun j hj => by
    unfold Arm64.word32OfBytesLE
    rw [hgd j (by omega), hgd (j + 1) (by omega), hgd (j + 2) (by omega), hgd (j + 3) (by omega)]
  unfold word128OfBytesLE word64OfBytesLE
  rw [h32 off (by omega), h32 (off + 4) (by omega), h32 (off + 8) (by omega), h32 (off + 12) (by omega)]

theorem ptsTo_split_drop (p : BitVec 64) (dq : Dfrac) (msg : List (BitVec 8)) (k : Nat)
    (hk : k ≤ msg.length) (hbnd : msg.length ≤ 2 ^ 64) :
    ptsTo p dq msg =
      (ptsTo p dq (msg.take k) ∗ ptsTo (p + BitVec.ofNat 64 k) dq (msg.drop k)) := by
  have htake : (msg.take k).length = k := by simp; omega
  conv => lhs; rw [← List.take_append_drop k msg]
  rw [ptsTo_append (by rw [htake, List.length_drop]; omega), htake]

theorem ptsTo_split_block136 (p : BitVec 64) (dq : Dfrac) (msg : List (BitVec 8)) (k : Nat)
    (hk : (k + 1) * 136 ≤ msg.length) (hbnd : msg.length ≤ 2 ^ 64) :
    ptsTo p dq msg =
      (ptsTo p dq (msg.take (k * 136)) ∗
       ptsTo (p + BitVec.ofNat 64 (136 * k)) dq ((msg.drop (k * 136)).take 136) ∗
       ptsTo (p + BitVec.ofNat 64 ((k + 1) * 136)) dq (msg.drop ((k + 1) * 136))) := by
  rw [ptsTo_split_drop p dq msg (k * 136) (by omega) hbnd,
    ptsTo_split_drop (p + BitVec.ofNat 64 (k * 136)) dq (msg.drop (k * 136)) 136
      (by simp; omega) (by simp; omega),
    List.drop_drop, AtomSep.atomAddr_add_off_add, Nat.mul_comm k 136,
    show 136 * k + 136 = (k + 1) * 136 by omega]

/-! ## 2. Rate-XOR & Deinterleave/Squeeze Bridges -/

private theorem getD_keccakXorBlock_lt {rateLanes : Nat} (hrate : rateLanes ≤ 25)
    (s : KeccakState) (blk : List (BitVec 8)) {idx : Nat} (hidx : idx < rateLanes) :
    (keccakXorBlock rateLanes s blk).getD idx 0#64 =
      s.getD idx 0#64 ^^^ packLane64 blk (8 * idx) := by
  unfold keccakXorBlock Array.getD; simp [show idx < 25 by omega, hidx]

theorem dualLane_keccakXorBlock_ge {rateLanes : Nat}
    (s0 s1 : KeccakState) (blk0 blk1 : List (BitVec 8)) {idx : Nat}
    (hge : rateLanes ≤ idx) (h25 : idx < 25) :
    dualLane s0 s1 idx =
      dualLane (keccakXorBlock rateLanes s0 blk0) (keccakXorBlock rateLanes s1 blk1) idx := by
  have hge' : ∀ s blk, (keccakXorBlock rateLanes s blk).getD idx 0#64 = s.getD idx 0#64 := fun _ _ => by
    unfold keccakXorBlock Array.getD; simp [h25, show ¬ (idx < rateLanes) by omega]
  apply ext_lane64 <;> simp [lane64_dualLane, hge']

theorem xor_zip1_dualLane_comm {rateLanes : Nat} (hrate : rateLanes ≤ 25)
    (s0 s1 : KeccakState) (blk0 blk1 : List (BitVec 8)) (off idx : Nat)
    (hoff : 8 * idx = off) (hidx : idx < rateLanes) :
    VDec.IR.evalSimdThreeSameVal true true 0#2 3#5 (dualLane s0 s1 idx)
      (VDec.IR.evalSimdPermuteVal true 3#2 3#3 (word128OfBytesLE blk0 off) (word128OfBytesLE blk1 off))
      0#128 =
    dualLane (keccakXorBlock rateLanes s0 blk0) (keccakXorBlock rateLanes s1 blk1) idx := by
  change dualLane s0 s1 idx ^^^ AtomSep.evalSimdPermuteVal true 3#2 3#3 _ _ = _
  apply ext_lane64 <;>
    (rw [lane64_xor, zip1_2d_pack, lane64_pack2x64, lane64_dualLane, lane64_dualLane]
     simp [lane64_word128, getD_keccakXorBlock_lt hrate _ _ hidx, hoff])

theorem xor_zip2_dualLane {rateLanes : Nat} (hrate : rateLanes ≤ 25)
    (s0 s1 : KeccakState) (blk0 blk1 : List (BitVec 8)) (off idx : Nat)
    (hoff : 8 * idx = off + 8) (hidx : idx < rateLanes) :
    VDec.IR.evalSimdThreeSameVal true true 0#2 3#5 (dualLane s0 s1 idx)
      (VDec.IR.evalSimdPermuteVal true 3#2 7#3 (word128OfBytesLE blk0 off) (word128OfBytesLE blk1 off))
      0#128 =
    dualLane (keccakXorBlock rateLanes s0 blk0) (keccakXorBlock rateLanes s1 blk1) idx := by
  change dualLane s0 s1 idx ^^^ AtomSep.evalSimdPermuteVal true 3#2 7#3 _ _ = _
  apply ext_lane64 <;>
    (rw [lane64_xor, zip2_2d_pack, lane64_pack2x64, lane64_dualLane, lane64_dualLane]
     simp [lane64_word128, getD_keccakXorBlock_lt hrate _ _ hidx, hoff])

theorem xor_ld1_dualLane_comm {rateLanes : Nat} (hrate : rateLanes ≤ 25)
    (s0 s1 : KeccakState) (blk0 blk1 : List (BitVec 8)) (off idx : Nat)
    (hoff : 8 * idx = off) (hidx : idx < rateLanes) :
    VDec.IR.evalSimdThreeSameVal true true 0#2 3#5 (dualLane s0 s1 idx)
      (Arm64.setSimdLane ((word64OfBytesLE blk0 off).zeroExtend 128) 64 1
        ((word64OfBytesLE blk1 off).zeroExtend 128)) 0#128 =
    dualLane (keccakXorBlock rateLanes s0 blk0) (keccakXorBlock rateLanes s1 blk1) idx := by
  change dualLane s0 s1 idx ^^^ Arm64.setSimdLane _ 64 1 _ = _
  apply ext_lane64 <;>
    (rw [lane64_xor, ld1_d1_pack, lane64_pack2x64, lane64_dualLane, lane64_dualLane]
     simp [word64OfBytesLE_eq_packLane64, getD_keccakXorBlock_lt hrate _ _ hidx, hoff])

theorem ld2_2d_s0_eq_zip1 (a b : BitVec 128) :
    Arm64.simdDeinterleaveReg true 3#2 2 0 a b 0#128 0#128 =
      VDec.IR.evalSimdPermuteVal true 3#2 3#3 a b := by
  change _ = AtomSep.evalSimdPermuteVal true 3#2 3#3 a b; rw [ld2_2d_s0, ← zip1_2d_pack]

theorem ld2_2d_s1_eq_zip2 (a b : BitVec 128) :
    Arm64.simdDeinterleaveReg true 3#2 2 1 a b 0#128 0#128 =
      VDec.IR.evalSimdPermuteVal true 3#2 7#3 a b := by
  change _ = AtomSep.evalSimdPermuteVal true 3#2 7#3 a b; rw [ld2_2d_s1, ← zip2_2d_pack]

theorem zip_dualLanes_eq (is1 : Bool) (s0 s1 : KeccakState) (i j : Nat) :
    leBytes128 (VDec.IR.evalSimdPermuteVal true 3#2 (if is1 then 7#3 else 3#3)
        (dualLane s0 s1 i) (dualLane s0 s1 j)) =
      unpackLane64 ((if is1 then s1 else s0).getD i 0#64) ++
      unpackLane64 ((if is1 then s1 else s0).getD j 0#64) := by
  cases is1
  · change leBytes128 (AtomSep.evalSimdPermuteVal true 3#2 3#3 _ _) = _
    rw [zip1_2d_pack, lane64_dualLane, lane64_dualLane]; exact leBytes128_pack2x64 _ _
  · change leBytes128 (AtomSep.evalSimdPermuteVal true 3#2 7#3 _ _) = _
    rw [zip2_2d_pack, lane64_dualLane, lane64_dualLane]; exact leBytes128_pack2x64 _ _

/-! ## 3. Single-Buffer Corollaries, Arithmetic, & Callee `FnSpecAt` Bridges -/

private theorem single_of_dual_abi {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} {s2 s1 : AtomSep.AbiSpec} (h2 : AbiCallOk onExit entry ctx s2)
    (hst : s1.stackNeed = s2.stackNeed)
    (hpre : ∀ rb, s1.pre rb ⊢ s2.pre rb) (hpost : ∀ rb rf, s2.post rb rf ⊢ s1.post rb rf) :
    AbiCallOk onExit entry ctx s1 :=
  AbiCallOk.conseq (Nat.le_of_eq hst.symm) hpre hpost h2

local macro "prove_single_of_dual" h2:ident s2:ident s1:ident p:ident dq:ident msg:ident : tactic =>
  `(tactic| (
    refine single_of_dual_abi $h2 rfl
      (fun _ => by
        dsimp only [$s2:ident, $s1:ident]
        rw [ptsTo_dfracHalve $p $dq $msg]; iStart as [%hp h]
        first
        | (rcases hp with ⟨h1, h2⟩; iSplitL []; · iPureIntro; exact ⟨rfl, h1, h2, h2⟩)
        | (rcases hp with ⟨h0, h1, h2, h3, h4⟩; iSplitL []; · iPureIntro; exact ⟨h0, h1, h2, rfl, h3, h4, h4⟩)
        iFrame)
      (fun _ _ => by dsimp only [$s2:ident, $s1:ident]; rw [ptsTo_dfracHalve $p $dq $msg]; sep_frame)))

theorem single_of_dual_72_06 {pl : LinkPlacement} {onExit : ProcessOutcome → Prop}
    {dqDesc dq : Dfrac} {p : BitVec 64} {msg : List (BitVec 8)}
    (h2 : AbiCallOk onExit (pl.atomAddr keccak2_72_06Atom.id) (KeccakNeonLoadedCtx pl)
      (keccak2_72_06Spec dqDesc (KeccakNeonPermuteBase.dfracHalve dq)
        (KeccakNeonPermuteBase.dfracHalve dq) p p msg msg)) :
    AbiCallOk onExit (pl.atomAddr keccak2_72_06Atom.id) (KeccakNeonLoadedCtx pl)
      (keccak2_72_06SingleSpec dqDesc dq p msg) := by
  prove_single_of_dual h2 keccak2_72_06Spec keccak2_72_06SingleSpec p dq msg

theorem single_of_dual_136_06 {pl : LinkPlacement} {onExit : ProcessOutcome → Prop}
    {dqDesc dq : Dfrac} {p : BitVec 64} {msg : List (BitVec 8)}
    (h2 : AbiCallOk onExit (pl.atomAddr keccak2_136_06Atom.id) (KeccakNeonLoadedCtx pl)
      (keccak2_136_06Spec dqDesc (KeccakNeonPermuteBase.dfracHalve dq)
        (KeccakNeonPermuteBase.dfracHalve dq) p p msg msg)) :
    AbiCallOk onExit (pl.atomAddr keccak2_136_06Atom.id) (KeccakNeonLoadedCtx pl)
      (keccak2_136_06SingleSpec dqDesc dq p msg) := by
  prove_single_of_dual h2 keccak2_136_06Spec keccak2_136_06SingleSpec p dq msg

theorem single_of_dual_136_1f {pl : LinkPlacement} {onExit : ProcessOutcome → Prop}
    {outLen : Nat} {dqDesc dq : Dfrac} {p : BitVec 64} {msg : List (BitVec 8)}
    (h2 : AbiCallOk onExit (pl.atomAddr keccak2_136_1fAtom.id) (KeccakNeonLoadedCtx pl)
      (keccak2_136_1fSpec outLen dqDesc (KeccakNeonPermuteBase.dfracHalve dq)
        (KeccakNeonPermuteBase.dfracHalve dq) p p msg msg)) :
    AbiCallOk onExit (pl.atomAddr keccak2_136_1fAtom.id) (KeccakNeonLoadedCtx pl)
      (keccak2_136_1fSingleSpec outLen dqDesc dq p msg) := by
  prove_single_of_dual h2 keccak2_136_1fSpec keccak2_136_1fSingleSpec p dq msg

theorem umulh_lsr7_magic_eq_div136 {n : Nat} (hlt : n < 2 ^ 32) :
    (((((BitVec.ofNat 64 n).zeroExtend 128 *
        (((0xf0f0f0f0f0f0f0f0#64 &&& 0xffffffffffff0000#64) ||| 0xf0f1#64) : BitVec 64).zeroExtend 128) >>> 64).truncate 64) >>> 7) =
    BitVec.ofNat 64 (n / 136) := by
  rw [show ((0xf0f0f0f0f0f0f0f0#64 : BitVec 64) &&& 0xffffffffffff0000#64) ||| 0xf0f1#64 =
      0xf0f0f0f0f0f0f0f1#64 by decide]
  exact umulh_lsr7_eq_div136 hlt

theorem condHolds_CC_lt136_iff {n : Nat} (hlt : n < 2 ^ 32) :
    Arm64.ConditionHolds .CC (AtomSep.subPState (BitVec.ofNat 64 n) 0x88#64) = decide (n < 136) := by
  simp only [Arm64.ConditionHolds, AtomSep.subPState_c, BitVec.le_def, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega), show (0x88#64 : BitVec 64).toNat = 136 from rfl]
  by_cases h : n < 136 <;> simp [h]; omega

theorem condHolds_HI_self_false (x : BitVec 64) :
    Arm64.ConditionHolds .HI (AtomSep.subPState x x) = false := by
  simp [Arm64.ConditionHolds, AtomSep.subPState_z]

theorem condHolds_NE_sub_eq_decide {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    Arm64.ConditionHolds .NE (AtomSep.subPState (BitVec.ofNat 64 a) (BitVec.ofNat 64 b)) =
      decide (a ≠ b) := by
  simp only [Arm64.ConditionHolds, AtomSep.subPState_z]
  by_cases h : a = b
  · subst h; simp
  · have hne : BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := fun heq => h <| by
      have htn := congrArg BitVec.toNat heq; simp only [BitVec.toNat_ofNat] at htn; omega
    simp [h, hne]

theorem bv64_sub_of_le_nat {a b : Nat} (hle : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le (by
      simp only [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha,
        Nat.mod_eq_of_lt (show b < 2 ^ 64 by omega)]; exact hle),
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

theorem rem136_src_bound {p : BitVec 64} {len q : Nat}
    (hle : q * 136 ≤ len) (hp_bnd : p.toNat + len ≤ 2 ^ 64) :
    (p + BitVec.ofNat 64 (136 * q)).toNat + (len - q * 136) ≤ 2 ^ 64 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  rcases Nat.lt_or_eq_of_le (show 136 * q ≤ 2 ^ 64 by omega) with hq_lt | hq_eq
  · rw [Nat.mod_eq_of_lt hq_lt]
    rcases Nat.lt_or_eq_of_le (show p.toNat + 136 * q ≤ 2 ^ 64 by omega) with hlt | heq
    · rw [Nat.mod_eq_of_lt hlt]; omega
    · rw [heq, Nat.mod_self]; omega
  · rw [hq_eq, Nat.mod_self]; omega

/-- Direct V2 `CallSpec` (`3` GPR args, `0` ret regs, `stackNeed = 16`) for `load_block<136>`. -/
@[expose] def loadBlock136CallSpec (dqDesc dq0 dq1 : Dfrac) (p0 : BitVec 64) (len0 : Nat)
    (p1 : BitVec 64) (len1 off : Nat) (s0 s1 : KeccakState)
    (blk0 blk1 : List (BitVec 8)) : CallSpec where
  sig := CallSig.c 3 0 16
  pre := fun args =>
    let st := (args.getD 0 (.gpr 0#64)).as64
    let desc := (args.getD 1 (.gpr 0#64)).as64
    let offv := (args.getD 2 (.gpr 0#64)).as64
    ⌜offv = BitVec.ofNat 64 off ∧ blk0.length = 136 ∧ blk1.length = 136 ∧
      off + 136 ≤ len0 ∧ off + 136 ≤ len1 ∧ len0 < 2 ^ 32 ∧ len1 < 2 ^ 32 ∧
      p0.toNat + off + 136 ≤ 2 ^ 64 ∧ p1.toNat + off + 136 ≤ 2 ^ 64⌝ ∗
    ptsTo st .full (packDualState s0 s1) ∗
    ptsTo desc dqDesc (keccakSlicePairBytes p0 len0 p1 len1) ∗
    ptsTo (p0 + BitVec.ofNat 64 off) dq0 blk0 ∗ ptsTo (p1 + BitVec.ofNat 64 off) dq1 blk1
  post := fun args _ =>
    let st := (args.getD 0 (.gpr 0#64)).as64
    let desc := (args.getD 1 (.gpr 0#64)).as64
    ptsTo st .full (packDualState (keccakXorBlock 17 s0 blk0) (keccakXorBlock 17 s1 blk1)) ∗
    ptsTo desc dqDesc (keccakSlicePairBytes p0 len0 p1 len1) ∗
    ptsTo (p0 + BitVec.ofNat 64 off) dq0 blk0 ∗ ptsTo (p1 + BitVec.ofNat 64 off) dq1 blk1

private theorem gprs3_eq_pad : RegLoc.gprs 3 = [.x 0, .x 1, .x 2] := by
  simp [RegLoc.gprs, List.finRange]

private theorem gprs6_eq_pad : RegLoc.gprs 6 = [.x 0, .x 1, .x 2, .x 3, .x 4, .x 5] := by
  simp [RegLoc.gprs, List.finRange]

theorem fnSpecAt_loadBlock136 {pl : LinkPlacement} {onExit : ProcessOutcome → Prop}
    {dqDesc dq0 dq1 : Dfrac} {p0 : BitVec 64} {len0 : Nat} {p1 : BitVec 64} {len1 off : Nat}
    {s0 s1 : KeccakState} {blk0 blk1 : List (BitVec 8)} :
    CodeAtomLoaded loadBlock136Atom pl ⊢
      FnSpecAt onExit (pl.atomAddr loadBlock136Atom.id)
        (loadBlock136CallSpec dqDesc dq0 dq1 p0 len0 p1 len1 off s0 s1 blk0 blk1) := by
  have hok := KeccakNeonLoadSqueeze.load_block_136_atom_ok onExit pl dqDesc dq0 dq1
    p0 len0 p1 len1 off s0 s1 blk0 blk1
  unfold KeccakNeonLoadSqueeze.LoadBlock136Ctx at hok
  refine fnSpecAt_of_abiCallOk_conseq (by dsimp [KeccakNeonLoadSqueeze.loadBlock136Spec, loadBlock136CallSpec, CallSig.c]; omega) ?_ ?_ hok <;>
    (intros; dsimp only [loadBlock136CallSpec, KeccakNeonLoadSqueeze.loadBlock136Spec, CallSig.readArgs, CallSig.c]
     rw [gprs3_eq_pad]
     dsimp only [List.map, RegLoc.read, readGpr8, List.getD_eq_getElem?_getD,
       List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, AbiVal.as64]
     exact Entails.rfl)

/-- Direct V2 `CallSpec` (`6` GPR args, `1` ret reg, `stackNeed = 96`) for `squeeze2<136>`. -/
@[expose] def squeeze2_136_CallSpec (outLen : Nat) (dqS : Dfrac) (s0 s1 : KeccakState) : CallSpec where
  sig := CallSig.c 6 1 96
  pre := fun args =>
    let st := (args.getD 0 (.gpr 0#64)).as64
    let out0 := (args.getD 1 (.gpr 0#64)).as64
    let len0 := (args.getD 2 (.gpr 0#64)).as64
    let out1 := (args.getD 3 (.gpr 0#64)).as64
    let len1 := (args.getD 4 (.gpr 0#64)).as64
    let len2 := (args.getD 5 (.gpr 0#64)).as64
    ⌜len0 = BitVec.ofNat 64 outLen ∧ len1 = BitVec.ofNat 64 outLen ∧ len2 = BitVec.ofNat 64 outLen⌝ ∗
    ptsTo st dqS (packDualState s0 s1) ∗ ptsToUninit out0 outLen ∗ ptsToUninit out1 outLen
  post := fun args _ =>
    let st := (args.getD 0 (.gpr 0#64)).as64
    let out0 := (args.getD 1 (.gpr 0#64)).as64
    let out1 := (args.getD 3 (.gpr 0#64)).as64
    ptsTo st dqS (packDualState s0 s1) ∗
    ptsTo out0 .full ((keccakExtractRate 17 s0).take outLen) ∗
    ptsTo out1 .full ((keccakExtractRate 17 s1).take outLen)

private theorem keccakExtractPrefix_eq_take_rate {nLanes rateLanes : Nat} (hle : nLanes ≤ rateLanes)
    (s : KeccakState) :
    keccakExtractPrefix nLanes s = (keccakExtractRate rateLanes s).take (8 * nLanes) := by
  have hrate_len : (keccakExtractRate rateLanes s).length = 8 * rateLanes := by
    unfold keccakExtractRate
    simp [List.length_flatten, List.map_map, Function.comp_def, unpackLane64_length]; omega
  rw [keccakExtractPrefix_eq_spongeOut hle s]; apply List.ext_getElem (by simp [hrate_len]; omega)
  intro i hi1 _
  simp only [List.getElem_map, List.getElem_range, List.getElem_take, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (show i < (keccakExtractRate rateLanes s).length by simp at hi1; omega),
    Option.getD_some]

theorem fnSpecAt_squeeze2_136 {pl : LinkPlacement} {onExit : ProcessOutcome → Prop}
    {outLen : Nat} {dqS : Dfrac} {s0 s1 : KeccakState}
    (hout : outLen = 32 ∨ outLen = 128) :
    CodeAtomLoaded squeeze2_136Atom pl ⊢
      FnSpecAt onExit (pl.atomAddr squeeze2_136Atom.id)
        (squeeze2_136_CallSpec outLen dqS s0 s1) := by
  have h1 : ∀ {nLanes : Nat} {spec : AtomSep.AbiSpec}
      (_hs : spec = if nLanes = 4 then squeeze2_136_32Spec dqS s0 s1 else squeeze2_136_128Spec dqS s0 s1)
      (_hn : nLanes = 4 ∨ nLanes = 16),
      AbiCallOk onExit (pl.atomAddr squeeze2_136Atom.id) (CodeAtomLoaded squeeze2_136Atom pl) spec →
      CodeAtomLoaded squeeze2_136Atom pl ⊢
        FnSpecAt onExit (pl.atomAddr squeeze2_136Atom.id) (squeeze2_136_CallSpec (8 * nLanes) dqS s0 s1) := by
    intro nLanes spec hs hn hok; subst hs
    rcases hn with rfl | rfl <;> (
      refine fnSpecAt_of_abiCallOk_conseq (by dsimp [squeeze2_136_32Spec, squeeze2_136_128Spec, squeeze2_136_CallSpec, CallSig.c]; omega) ?_ ?_ hok <;> (
        intros
        dsimp only [squeeze2_136_CallSpec, squeeze2_136_32Spec, squeeze2_136_128Spec, CallSig.readArgs, CallSig.c]
        rw [gprs6_eq_pad]
        simp only [List.map, RegLoc.read, readGpr8, List.getD_eq_getElem?_getD,
          List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, AbiVal.as64]
        try rw [keccakExtractPrefix_eq_take_rate (nLanes := 4) (rateLanes := 17) (by decide) s0,
          keccakExtractPrefix_eq_take_rate (nLanes := 4) (rateLanes := 17) (by decide) s1]
        try rw [keccakExtractPrefix_eq_take_rate (nLanes := 16) (rateLanes := 17) (by decide) s0,
          keccakExtractPrefix_eq_take_rate (nLanes := 16) (rateLanes := 17) (by decide) s1]
        exact Entails.rfl))
  rcases hout with rfl | rfl
  · exact h1 (nLanes := 4) rfl (Or.inl rfl) (squeeze2_136_32_atom_ok onExit pl dqS s0 s1)
  · exact h1 (nLanes := 16) rfl (Or.inr rfl) (squeeze2_136_128_atom_ok onExit pl dqS s0 s1)

theorem extract_sha3_256_eq (msg : List (BitVec 8)) :
    (keccakExtractRate 17 (keccakAbsorb 17 0x06#8 msg)).take 32 = sha3_256List msg := by
  rw [sha3_256List_eq_extract4, ← keccakExtractPrefix_eq_take_rate (nLanes := 4) (by decide)]; rfl

theorem extract_sha3_512_eq {msg : List (BitVec 8)} (hlt : msg.length < 72) :
    (keccakExtractRate 9 (keccakF1600 (keccakXorBlock 9 keccakZeroState (keccakLastBlock 72 0x06#8 msg)))).take 64 =
      sha3_512List msg := by
  rw [show keccakF1600 (keccakXorBlock 9 keccakZeroState (keccakLastBlock 72 0x06#8 msg)) =
      keccakAbsorb 9 0x06#8 msg by
    rw [keccakAbsorb_eq_final (rateLanes := 9) (by decide) 0x06#8 msg,
      show 8 * 9 = 72 from rfl, Nat.div_eq_of_lt hlt, keccakAbsorbPrefix_zero],
    sha3_512List_eq_extract8, ← keccakExtractPrefix_eq_take_rate (nLanes := 8) (by decide)]; rfl

theorem extract_shake256_eq {outLen : Nat} (hout : outLen = 32 ∨ outLen = 128) (msg : List (BitVec 8)) :
    (keccakExtractRate 17 (keccakAbsorb 17 0x1f#8 msg)).take outLen = shake256List outLen msg := by
  rcases hout with rfl | rfl
  · rw [shake256List_32_eq_extract4, ← keccakExtractPrefix_eq_take_rate (nLanes := 4) (by decide)]; rfl
  · rw [shake256List_128_eq_extract16, ← keccakExtractPrefix_eq_take_rate (nLanes := 16) (by decide)]; rfl

theorem uninit16_elim_scratch {Q : SepProp} [AtomSep.IPM.ElimUninit Q] (addr : BitVec 64) :
    (ptsToUninit addr 16 ∗ (scratchSlot128 addr -∗ Q)) ⊢ Q := by
  refine AtomSep.IPM.ElimUninit.elim_uninit addr 16 (scratchSlot128 addr -∗ Q) fun bs hbs => ?_
  have heq : bs = leBytes128 (word128OfBytesLE bs 0) := by
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega), List.drop_zero,
      List.take_of_length_le (by omega)]
  rw [heq]; iStart as [hp hk]; iApply hk; unfold scratchSlot128
  iExists (word128OfBytesLE bs 0); iExact hp

private theorem matchesVal_x {i : Fin 8} {v : VDec.IR.Val}
    (h : (RegLoc.x i).matchesVal v) : ∃ x : BitVec 64, v = .i64 x := by
  cases v <;> first | exact ⟨_, rfl⟩ | exact h.elim

theorem argsMatch_c3 {sn : Nat} {args : List VDec.IR.Val}
    (h : VDec.V2.ArgsMatchSig (CallSig.c 3 1 sn) args) :
    ∃ a0 a1 a2 : BitVec 64, args = [.i64 a0, .i64 a1, .i64 a2] := by
  have hg : RegLoc.gprs 3 = [.x 0, .x 1, .x 2] := by simp [RegLoc.gprs, List.finRange]
  simp only [VDec.V2.ArgsMatchSig, CallSig.c, hg] at h
  rcases args with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | _⟩⟩⟩ <;>
    simp only [VDec.V2.ArgsMatchLocs] at h <;> try tauto
  obtain ⟨x0, rfl⟩ := matchesVal_x h.1; obtain ⟨x1, rfl⟩ := matchesVal_x h.2.1
  obtain ⟨x2, rfl⟩ := matchesVal_x h.2.2.1; exact ⟨x0, x1, x2, rfl⟩

theorem argsMatch_c5 {sn : Nat} {args : List VDec.IR.Val}
    (h : VDec.V2.ArgsMatchSig (CallSig.c 5 1 sn) args) :
    ∃ a0 a1 a2 a3 a4 : BitVec 64, args = [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4] := by
  have hg : RegLoc.gprs 5 = [.x 0, .x 1, .x 2, .x 3, .x 4] := by simp [RegLoc.gprs, List.finRange]
  simp only [VDec.V2.ArgsMatchSig, CallSig.c, hg] at h
  rcases args with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | _⟩⟩⟩⟩⟩ <;>
    simp only [VDec.V2.ArgsMatchLocs] at h <;> try tauto
  obtain ⟨x0, rfl⟩ := matchesVal_x h.1; obtain ⟨x1, rfl⟩ := matchesVal_x h.2.1
  obtain ⟨x2, rfl⟩ := matchesVal_x h.2.2.1; obtain ⟨x3, rfl⟩ := matchesVal_x h.2.2.2.1
  obtain ⟨x4, rfl⟩ := matchesVal_x h.2.2.2.2.1; exact ⟨x0, x1, x2, x3, x4, rfl⟩

end LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon72Pad
