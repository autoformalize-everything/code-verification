/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoAes.Fixslice64.Packing
public import LibsignalBinary.Specifications.CryptoGames.AEAD.HKDFDefs
import LibsignalBinary.Proofs.HookDischarge.CryptoAes.Aes256Roundtrip
import LibsignalBinary.Proofs.CryptoGames.AEAD.CBCProof.CBCDec

/-!
# End-to-End 64-Bit Fixslice AES-256 Equivalence (`Fixslice64.Equiv`)

Proves `bv_decide`-free equivalence between `Fixslice64.Model` (`aes256KeyScheduleFs`,
`aes256EncryptFs`, `aes256DecryptFs`) and FIPS 197 `Spec.Aes256` across all four 128-bit lanes
without unrolling the 14 rounds.
-/

public section

namespace LibsignalBinary.Proofs.HookDischarge.CryptoAes.Fixslice64.Equiv

open LibsignalBinary.Proofs.HookDischarge.CryptoAes.Spec.Aes256
  (State Word sbox invSbox subBytes invSubBytes shiftRows invShiftRows gfMul
   mixColumn mixColumns invMixColumn invMixColumns addRoundKey rotWord subWord xorWord rcon
   expandKey256 roundKey aes256Cipher aes256InvCipher aes256Enc aes256Dec)
open LibsignalBinary.Proofs.HookDischarge.CryptoAes.Aes256Roundtrip
  (length_subBytes length_invSubBytes length_shiftRows length_invShiftRows
   length_mixColumns length_invMixColumns length_addRoundKey length_roundKey
   length_aes256Cipher length_aes256InvCipher)
open LibsignalBinary.Proofs.HookDischarge.CryptoAes.Fixslice64.Model
  (FsState Blocks4 FsKeys256 ror64 rorDistance bitslice invBitslice notsMask subBytesNots
   SubBytesW1 SubBytesW2 SubBytesW3 SubBytesW4
   subBytesFsStage1 subBytesFsStage2 subBytesFsStage3 subBytesFsStage4 subBytesFsStage5 subBytesFs
   InvSubBytesW1 InvSubBytesW2 InvSubBytesW3 InvSubBytesW4 InvSubBytesW5
   invSubBytesFsStage1 invSubBytesFsStage2 invSubBytesFsStage3 invSubBytesFsStage4
   invSubBytesFsStage5 invSubBytesFsStage6 invSubBytesFs
   shiftRows2 invShiftRows1 invShiftRows2 invShiftRows3
   rotateRows1 rotateRows2 rotateRowsAndColumns11 rotateRowsAndColumns12
   rotateRowsAndColumns13 rotateRowsAndColumns22
   mixColumnsGen mixColumns0 mixColumns1 mixColumns2 mixColumns3 mixColumnsQ
   invMixColumnsGen invMixColumns0 invMixColumns1 invMixColumns2 invMixColumns3 invMixColumnsQ
   addRoundKeyFs addRoundConstantBit xorColumnWord xorColumnsFs ksEvenStep ksOddStep
   aes256KeyScheduleFs encRoundFs aes256EncryptFs decRoundFs aes256DecryptFs)
open LibsignalBinary.Proofs.HookDischarge.CryptoAes.Fixslice64.Packing
  (Blocks4.Wf Blocks4.wf_map Blocks4.wf_replicate state_eq_of_getD
   getLsbD_bitslice invBitslice_bitslice eq_bitslice_of_getLsbD
   shiftRowsPow invShiftRowsPow length_shiftRowsPow length_invShiftRowsPow
   getD_shiftRowsPow shiftRowsPow_zero shiftRowsPow_one invShiftRowsPow_one
   shiftRowsPow_shiftRowsPow shiftRowsPow_subBytes shiftRowsPow_invSubBytes
   shiftRowsPow_addRoundKey shiftRows2_bitslice invShiftRows1_bitslice
   invShiftRows2_bitslice invShiftRows3_bitslice)
open CryptoGames.CBC
  (AesKey Block blockToBytesLE bytesToBlock bytesToBlock_blockToBytesLE blockToBytesLE_bytesToBlock)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.HKDF (bytesToKey32)

/-! ## Shared Bit-Projection & State-Indexing Helpers -/

private theorem getLsbD_ror64 (x : BitVec 64) (d : Nat) (hd : d < 64) (k : Nat) (hk : k < 64) :
    (ror64 x d).getLsbD k = x.getLsbD ((k + d) % 64) := by
  simp only [ror64, BitVec.getLsbD_rotateRight, hk, decide_true, Bool.true_and,
    Nat.mod_eq_of_lt hd]
  split <;> (congr 1; omega)

private theorem getLane_map (f : State → State) (bs : Blocks4) (lane : Nat) (hl : lane < 4) :
    (bs.map f).getLane lane = f (bs.getLane lane) := by
  match lane, hl with | 0, _ | 1, _ | 2, _ | 3, _ => rfl | _ + 4, hl => omega

private theorem getLane_replicate (s : State) (lane : Nat) (hl : lane < 4) :
    (Blocks4.replicate s).getLane lane = s := by
  match lane, hl with | 0, _ | 1, _ | 2, _ | 3, _ => rfl | _ + 4, hl => omega

private theorem getSlice_zipWith (f : BitVec 64 → BitVec 64 → BitVec 64)
    (a b : FsState) (p : Nat) (hp : p < 8) :
    (a.zipWith f b).getSlice p = f (a.getSlice p) (b.getSlice p) := by
  match p, hp with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl | _ + 8, hp => omega

private theorem getD_map_eq (f : BitVec 8 → BitVec 8) {s : List (BitVec 8)} {j : Nat}
    (hj : j < s.length) : (s.map f).getD j 0#8 = f (s.getD j 0#8) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega),
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  simp

private theorem getD_addRoundKey (a b : State) (j : Nat) (hj : j < 16) :
    (addRoundKey a b).getD j 0#8 = a.getD j 0#8 ^^^ b.getD j 0#8 := by
  rw [List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (show j < (addRoundKey a b).length by simp [addRoundKey]; omega)]
  simp only [addRoundKey, List.getElem_ofFn, Option.getD_some]

private theorem addRoundKeyFs_bitslice (x y : Blocks4) :
    addRoundKeyFs (bitslice x) (bitslice y) = bitslice (x.zipWith addRoundKey y) := by
  refine eq_bitslice_of_getLsbD _ _ fun p r c lane hp hr hc hl => ?_
  have hlane : (x.zipWith addRoundKey y).getLane lane =
      addRoundKey (x.getLane lane) (y.getLane lane) := by
    match lane, hl with | 0, _ | 1, _ | 2, _ | 3, _ => rfl | _ + 4, hl => omega
  rw [addRoundKeyFs, getSlice_zipWith _ _ _ p hp, BitVec.getLsbD_xor,
    getLsbD_bitslice x p r c lane hp hr hc hl, getLsbD_bitslice y p r c lane hp hr hc hl,
    hlane, getD_addRoundKey _ _ (r + 4 * c) (by omega), BitVec.getLsbD_xor]

private theorem xor_swap_r {w : Nat} (a b c : BitVec w) : a ^^^ (b ^^^ c) = (a ^^^ c) ^^^ b := by
  rw [← BitVec.xor_assoc, BitVec.xor_comm a b, BitVec.xor_assoc, BitVec.xor_comm b]

private theorem addRoundKeyFs_subBytesNots_right (a b : FsState) :
    addRoundKeyFs a (subBytesNots b) = subBytesNots (addRoundKeyFs a b) := by
  ext1 <;> simp [addRoundKeyFs, subBytesNots, FsState.zipWith, BitVec.xor_assoc]

private theorem addRoundKeyFs_subBytesNots_swap (a b : FsState) :
    addRoundKeyFs a (subBytesNots b) = addRoundKeyFs (subBytesNots a) b := by
  ext1 <;> exact xor_swap_r _ _ _

/-! ## Bitsliced S-Box and Inverse S-Box Equivalence -/

private def bit64 (b : Bool) : BitVec 64 := if b then 1#64 else 0#64
private def pb (k : Nat) (x : BitVec 64) : BitVec 64 := bit64 (x.getLsbD k)

private theorem pb_xor (k : Nat) (x y : BitVec 64) : pb k (x ^^^ y) = pb k x ^^^ pb k y := by
  simp only [pb, bit64, BitVec.getLsbD_xor]; cases x.getLsbD k <;> cases y.getLsbD k <;> decide

private theorem pb_and (k : Nat) (x y : BitVec 64) : pb k (x &&& y) = pb k x &&& pb k y := by
  simp only [pb, bit64, BitVec.getLsbD_and]; cases x.getLsbD k <;> cases y.getLsbD k <;> decide

private theorem bit64_getLsbD0 (b : Bool) : (bit64 b).getLsbD 0 = b := by cases b <;> decide

private def pbFs (k : Nat) (st : FsState) : FsState :=
  ⟨pb k st.s0, pb k st.s1, pb k st.s2, pb k st.s3,
   pb k st.s4, pb k st.s5, pb k st.s6, pb k st.s7⟩

private def byteToFs (b : BitVec 8) : FsState :=
  ⟨bit64 (b.getLsbD 0), bit64 (b.getLsbD 1), bit64 (b.getLsbD 2), bit64 (b.getLsbD 3),
   bit64 (b.getLsbD 4), bit64 (b.getLsbD 5), bit64 (b.getLsbD 6), bit64 (b.getLsbD 7)⟩

private theorem pbFs_subBytesNots (st : FsState) (k : Nat) (hk : k < 64) :
    pbFs k (subBytesNots st) = pbFs 0 (subBytesNots (pbFs k st)) := by
  have h1 : (0xffffffffffffffff#64).getLsbD k = true := by
    change (BitVec.allOnes 64).getLsbD k = true
    rw [BitVec.getLsbD_allOnes]; simp [hk]
  have h0 : (0xffffffffffffffff#64).getLsbD 0 = true := by decide
  ext1 <;>
    simp only [pbFs, subBytesNots, FsState.zipWith, notsMask, pb,
      BitVec.getLsbD_xor, BitVec.getLsbD_zero, bit64_getLsbD0, h1, h0]

private def pbW1 (k : Nat) (w : SubBytesW1) : SubBytesW1 :=
  ⟨pb k w.t0, pb k w.t14, pb k w.t16, pb k w.t2, pb k w.t7, pb k w.u0, pb k w.u3, pb k w.u6,
   pb k w.u7, pb k w.y10, pb k w.y11, pb k w.y12, pb k w.y13, pb k w.y14, pb k w.y15, pb k w.y16,
   pb k w.y17, pb k w.y18, pb k w.y19, pb k w.y20, pb k w.y21, pb k w.y6, pb k w.y7, pb k w.y8,
   pb k w.y9⟩

private def pbW2 (k : Nat) (w : SubBytesW2) : SubBytesW2 :=
  ⟨pb k w.t22, pb k w.t23, pb k w.t24, pb k w.t25, pb k w.t27, pb k w.t31, pb k w.u7, pb k w.y1,
   pb k w.y10, pb k w.y11, pb k w.y12, pb k w.y13, pb k w.y14, pb k w.y15, pb k w.y16, pb k w.y17,
   pb k w.y2, pb k w.y3, pb k w.y4, pb k w.y5, pb k w.y6, pb k w.y7, pb k w.y8, pb k w.y9⟩

private def pbW3 (k : Nat) (w : SubBytesW3) : SubBytesW3 :=
  ⟨pb k w.t29, pb k w.t33, pb k w.t37, pb k w.t41, pb k w.t44, pb k w.tc12, pb k w.tc6,
   pb k w.u7, pb k w.y11, pb k w.y12, pb k w.y14, pb k w.y15, pb k w.y17, pb k w.y3, pb k w.y4,
   pb k w.y6, pb k w.y9, pb k w.z12, pb k w.z13, pb k w.z14, pb k w.z17, pb k w.z8⟩

private def pbW4 (k : Nat) (w : SubBytesW4) : SubBytesW4 :=
  ⟨pb k w.s0, pb k w.s1, pb k w.s3, pb k w.tc12, pb k w.tc13, pb k w.tc20, pb k w.tc21,
   pb k w.tc8, pb k w.z0, pb k w.z12, pb k w.z14, pb k w.z17, pb k w.z2, pb k w.z8⟩

private theorem pbFs_subBytesFs (st : FsState) (k : Nat) :
    pbFs k (subBytesFs st) = subBytesFs (pbFs k st) := by
  have h1 : ∀ x, pbW1 k (subBytesFsStage1 x) = subBytesFsStage1 (pbFs k x) := fun x => by
    ext1 <;> simp only [pbW1, subBytesFsStage1, pbFs, pb_xor, pb_and]
  have h2 : ∀ x, pbW2 k (subBytesFsStage2 x) = subBytesFsStage2 (pbW1 k x) := fun x => by
    ext1 <;> simp only [pbW2, subBytesFsStage2, pbW1, pb_xor, pb_and]
  have h3 : ∀ x, pbW3 k (subBytesFsStage3 x) = subBytesFsStage3 (pbW2 k x) := fun x => by
    ext1 <;> simp only [pbW3, subBytesFsStage3, pbW2, pb_xor, pb_and]
  have h4 : ∀ x, pbW4 k (subBytesFsStage4 x) = subBytesFsStage4 (pbW3 k x) := fun x => by
    ext1 <;> simp only [pbW4, subBytesFsStage4, pbW3, pb_xor, pb_and]
  have h5 : ∀ x, pbFs k (subBytesFsStage5 x) = subBytesFsStage5 (pbW4 k x) := fun x => by
    ext1 <;> simp only [pbFs, subBytesFsStage5, pbW4, pb_xor]
  unfold subBytesFs; rw [h5, h4, h3, h2, h1]

private def pbIW1 (k : Nat) (w : InvSubBytesW1) : InvSubBytesW1 :=
  ⟨pb k w.m1, pb k w.m14, pb k w.m2, pb k w.m7, pb k w.m9, pb k w.r13, pb k w.t1, pb k w.t10,
   pb k w.t13, pb k w.t17, pb k w.t19, pb k w.t2, pb k w.t20, pb k w.t22, pb k w.t23, pb k w.t24,
   pb k w.t25, pb k w.t3, pb k w.t4, pb k w.t6, pb k w.t8, pb k w.t9, pb k w.u2, pb k w.u4,
   pb k w.u5, pb k w.u6, pb k w.y5⟩

private def pbIW2 (k : Nat) (w : InvSubBytesW2) : InvSubBytesW2 :=
  ⟨pb k w.m10, pb k w.m15, pb k w.m20, pb k w.m21, pb k w.m22, pb k w.m25, pb k w.m26, pb k w.t1,
   pb k w.t10, pb k w.t13, pb k w.t15, pb k w.t16, pb k w.t17, pb k w.t19, pb k w.t2, pb k w.t20,
   pb k w.t22, pb k w.t23, pb k w.t25, pb k w.t27, pb k w.t3, pb k w.t4, pb k w.t6, pb k w.t8,
   pb k w.t9, pb k w.y5⟩

private def pbIW3 (k : Nat) (w : InvSubBytesW3) : InvSubBytesW3 :=
  ⟨pb k w.m21, pb k w.m22, pb k w.m24, pb k w.m36, pb k w.m38, pb k w.m39, pb k w.m42, pb k w.m43,
   pb k w.m48, pb k w.m49, pb k w.m51, pb k w.m57, pb k w.m60, pb k w.p0, pb k w.p16, pb k w.t10,
   pb k w.t13, pb k w.t2, pb k w.t22, pb k w.t23, pb k w.t27, pb k w.t3, pb k w.t4, pb k w.t6,
   pb k w.t8, pb k w.t9⟩

private def pbIW4 (k : Nat) (w : InvSubBytesW4) : InvSubBytesW4 :=
  ⟨pb k w.m39, pb k w.m40, pb k w.m48, pb k w.m50, pb k w.m51, pb k w.m57, pb k w.m63, pb k w.p0,
   pb k w.p15, pb k w.p16, pb k w.p17, pb k w.p2, pb k w.p22, pb k w.p23, pb k w.p6, pb k w.p7,
   pb k w.s0, pb k w.s6, pb k w.t13, pb k w.t23, pb k w.t6, pb k w.t8⟩

private def pbIW5 (k : Nat) (w : InvSubBytesW5) : InvSubBytesW5 :=
  ⟨pb k w.p11, pb k w.p17, pb k w.p25, pb k w.s0, pb k w.s1, pb k w.s3, pb k w.s4, pb k w.s5,
   pb k w.s6, pb k w.s7⟩

private theorem pbFs_invSubBytesFs (st : FsState) (k : Nat) :
    pbFs k (invSubBytesFs st) = invSubBytesFs (pbFs k st) := by
  have h1 : ∀ x, pbIW1 k (invSubBytesFsStage1 x) = invSubBytesFsStage1 (pbFs k x) := fun x => by
    ext1 <;> simp only [pbIW1, invSubBytesFsStage1, pbFs, pb_xor, pb_and]
  have h2 : ∀ x, pbIW2 k (invSubBytesFsStage2 x) = invSubBytesFsStage2 (pbIW1 k x) := fun x => by
    ext1 <;> simp only [pbIW2, invSubBytesFsStage2, pbIW1, pb_xor, pb_and]
  have h3 : ∀ x, pbIW3 k (invSubBytesFsStage3 x) = invSubBytesFsStage3 (pbIW2 k x) := fun x => by
    ext1 <;> simp only [pbIW3, invSubBytesFsStage3, pbIW2, pb_xor, pb_and]
  have h4 : ∀ x, pbIW4 k (invSubBytesFsStage4 x) = invSubBytesFsStage4 (pbIW3 k x) := fun x => by
    ext1 <;> simp only [pbIW4, invSubBytesFsStage4, pbIW3, pb_xor, pb_and]
  have h5 : ∀ x, pbIW5 k (invSubBytesFsStage5 x) = invSubBytesFsStage5 (pbIW4 k x) := fun x => by
    ext1 <;> simp only [pbIW5, invSubBytesFsStage5, pbIW4, pb_xor, pb_and]
  have h6 : ∀ x, pbFs k (invSubBytesFsStage6 x) = invSubBytesFsStage6 (pbIW5 k x) := fun x => by
    ext1 <;> simp only [pbFs, invSubBytesFsStage6, pbIW5, pb_xor]
  unfold invSubBytesFs; rw [h6, h5, h4, h3, h2, h1]

private def fsTup (st : FsState) :=
  (st.s0, st.s1, st.s2, st.s3, st.s4, st.s5, st.s6, st.s7)

private theorem fs_eq_of_tup {a b : FsState} (h : fsTup a = fsTup b) : a = b := by
  cases a; cases b; simp only [fsTup, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩; rfl

private theorem subBytesFs_eq_sbox_tup :
    ∀ b : BitVec 8, fsTup (pbFs 0 (subBytesNots (subBytesFs (byteToFs b)))) = fsTup (byteToFs (sbox b)) := by
  decide

private theorem invSubBytesFs_eq_invSbox_tup :
    ∀ b : BitVec 8, fsTup (invSubBytesFs (pbFs 0 (subBytesNots (byteToFs b)))) = fsTup (byteToFs (invSbox b)) := by
  decide

private theorem lift_sbox_4lane {fFs : FsState → FsState} {fByte : BitVec 8 → BitVec 8}
    (hstep : ∀ st k, k < 64 → ∀ b, pbFs k st = byteToFs b → pbFs k (fFs st) = byteToFs (fByte b))
    {bs : Blocks4} (hwf : Blocks4.Wf bs) :
    fFs (bitslice bs) = bitslice (bs.map (·.map fByte)) := by
  refine eq_bitslice_of_getLsbD _ _ fun p r c lane hp hr hc hl => ?_
  have hlen : (bs.getLane lane).length = 16 := by
    match lane, hl with
    | 0, _ => exact hwf.1 | 1, _ => exact hwf.2.1
    | 2, _ => exact hwf.2.2.1 | 3, _ => exact hwf.2.2.2 | _ + 4, hl => omega
  have hpb : pbFs (16 * r + 4 * c + lane) (bitslice bs) =
      byteToFs ((bs.getLane lane).getD (r + 4 * c) 0#8) := by
    have hg : ∀ k (hk : k < 8), ((bitslice bs).getSlice k).getLsbD (16 * r + 4 * c + lane) =
        ((bs.getLane lane).getD (r + 4 * c) 0#8).getLsbD k :=
      fun k hk => getLsbD_bitslice bs k r c lane hk hr hc hl
    exact FsState.ext (congrArg bit64 (hg 0 (by omega))) (congrArg bit64 (hg 1 (by omega)))
      (congrArg bit64 (hg 2 (by omega))) (congrArg bit64 (hg 3 (by omega)))
      (congrArg bit64 (hg 4 (by omega))) (congrArg bit64 (hg 5 (by omega)))
      (congrArg bit64 (hg 6 (by omega))) (congrArg bit64 (hg 7 (by omega)))
  have hget0 : ∀ (st : FsState), ((pbFs (16 * r + 4 * c + lane) st).getSlice p).getLsbD 0 =
      (st.getSlice p).getLsbD (16 * r + 4 * c + lane) := fun st => by
    match p, hp with | 0,_|1,_|2,_|3,_|4,_|5,_|6,_|7,_ => exact bit64_getLsbD0 _ | _+8, hp => omega
  have hbyte0 : ∀ b : BitVec 8, ((byteToFs b).getSlice p).getLsbD 0 = b.getLsbD p := fun b => by
    match p, hp with | 0,_|1,_|2,_|3,_|4,_|5,_|6,_|7,_ => exact bit64_getLsbD0 _ | _+8, hp => omega
  rw [← hget0, hstep _ _ (by omega) _ hpb, hbyte0, getLane_map _ bs lane hl,
    getD_map_eq fByte (by omega)]

private theorem subBytesNots_subBytesFs_bitslice {bs : Blocks4} (hwf : Blocks4.Wf bs) :
    subBytesNots (subBytesFs (bitslice bs)) = bitslice (bs.map subBytes) :=
  lift_sbox_4lane (fun _ k hk _ hb => by
    rw [pbFs_subBytesNots _ k hk, pbFs_subBytesFs, hb]
    exact fs_eq_of_tup (subBytesFs_eq_sbox_tup _)) hwf

private theorem invSubBytesFs_subBytesNots_bitslice {bs : Blocks4} (hwf : Blocks4.Wf bs) :
    invSubBytesFs (subBytesNots (bitslice bs)) = bitslice (bs.map invSubBytes) :=
  lift_sbox_4lane (fun _ k hk _ hb => by
    rw [pbFs_invSubBytesFs, pbFs_subBytesNots _ k hk, hb]
    exact fs_eq_of_tup (invSubBytesFs_eq_invSbox_tup _)) hwf

/-! ## Fixsliced `MixColumns` & `InvMixColumns` Equivalence -/

private theorem ror64_xor (x y : BitVec 64) (d : Nat) :
    ror64 (x ^^^ y) d = ror64 x d ^^^ ror64 y d := by
  ext k hk; simp only [ror64, BitVec.getElem_xor, BitVec.getElem_rotateRight]; split <;> rfl

private theorem mask_ror_xor (d1 d2 : Nat) (m1 m2 : BitVec 64)
    (hdisj : m1 &&& m2 = 0#64) (x y : BitVec 64) :
    ((ror64 (x ^^^ y) d1 &&& m1) ||| (ror64 (x ^^^ y) d2 &&& m2)) =
      ((ror64 x d1 &&& m1) ||| (ror64 x d2 &&& m2)) ^^^
      ((ror64 y d1 &&& m1) ||| (ror64 y d2 &&& m2)) := by
  rw [ror64_xor, ror64_xor]
  refine BitVec.eq_of_getLsbD_eq fun k _ => ?_
  have hd : (m1.getLsbD k && m2.getLsbD k) = false := by
    simpa [BitVec.getLsbD_and] using congrArg (·.getLsbD k) hdisj
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_or, BitVec.getLsbD_and]
  cases hm1 : m1.getLsbD k <;> cases hm2 : m2.getLsbD k <;> simp_all

private def px (a b : BitVec 64) : BitVec 64 := a ^^^ b

private theorem px_xor (a1 b1 a2 b2 : BitVec 64) :
    px a1 b1 ^^^ px a2 b2 = px (a1 ^^^ a2) (b1 ^^^ b2) := by
  dsimp only [px]
  rw [BitVec.xor_assoc, ← BitVec.xor_assoc b1 a2 b2, BitVec.xor_comm b1 a2,
    BitVec.xor_assoc a2 b1 b2, ← BitVec.xor_assoc]

private def rot1Fn : Fin 4 → BitVec 64 → BitVec 64
  | ⟨0, _⟩ => rotateRows1 | ⟨1, _⟩ => rotateRowsAndColumns11
  | ⟨2, _⟩ => rotateRowsAndColumns12 | ⟨3, _⟩ => rotateRowsAndColumns13
  | ⟨_ + 4, h⟩ => absurd h (by omega)

private def rot2Fn : Fin 4 → BitVec 64 → BitVec 64
  | ⟨0, _⟩ | ⟨2, _⟩ => rotateRows2 | ⟨1, _⟩ | ⟨3, _⟩ => rotateRowsAndColumns22
  | ⟨_ + 4, h⟩ => absurd h (by omega)

private theorem rot1Fn_xor (q : Fin 4) (x y : BitVec 64) :
    rot1Fn q (x ^^^ y) = rot1Fn q x ^^^ rot1Fn q y := by
  rcases q with ⟨qv, hq⟩
  match qv, hq with
  | 0, _ => exact ror64_xor x y _
  | 1, _ | 2, _ | 3, _ => exact mask_ror_xor _ _ _ _ (by decide) x y
  | _ + 4, hq => omega

private theorem rot2Fn_xor (q : Fin 4) (x y : BitVec 64) :
    rot2Fn q (x ^^^ y) = rot2Fn q x ^^^ rot2Fn q y := by
  rcases q with ⟨qv, hq⟩
  match qv, hq with
  | 0, _ | 2, _ => exact ror64_xor x y _
  | 1, _ | 3, _ => exact mask_ror_xor _ _ _ _ (by decide) x y
  | _ + 4, hq => omega

private theorem mixColumnsQ_eq_gen (q : Nat) (hq : q < 4) (st : FsState) :
    mixColumnsQ q st = mixColumnsGen (rot1Fn ⟨q, hq⟩) (rot2Fn ⟨q, hq⟩) st := by
  match q, hq with | 0, _ | 1, _ | 2, _ | 3, _ => rfl | _ + 4, hq => omega

private theorem invMixColumnsQ_eq_gen (q : Nat) (hq : q < 4) (st : FsState) :
    invMixColumnsQ q st = invMixColumnsGen (rot1Fn ⟨q, hq⟩) (rot2Fn ⟨q, hq⟩) st := by
  match q, hq with | 0, _ | 1, _ | 2, _ | 3, _ => rfl | _ + 4, hq => omega

private theorem mixColumnsQ_subBytesNots (q : Nat) (hq : q < 4) (st : FsState) :
    mixColumnsQ q (subBytesNots st) = subBytesNots (mixColumnsQ q st) := by
  have h1 : ∀ x y, rot1Fn ⟨q, hq⟩ (px x y) = px (rot1Fn ⟨q, hq⟩ x) (rot1Fn ⟨q, hq⟩ y) :=
    rot1Fn_xor ⟨q, hq⟩
  have h2 : ∀ x y, rot2Fn ⟨q, hq⟩ (px x y) = px (rot2Fn ⟨q, hq⟩ x) (rot2Fn ⟨q, hq⟩ y) :=
    rot2Fn_xor ⟨q, hq⟩
  have hlin : mixColumnsQ q (addRoundKeyFs st notsMask) =
      addRoundKeyFs (mixColumnsQ q st) (mixColumnsQ q notsMask) := by
    rw [mixColumnsQ_eq_gen q hq, mixColumnsQ_eq_gen q hq, mixColumnsQ_eq_gen q hq]
    change mixColumnsGen _ _ ⟨px st.s0 notsMask.s0, px st.s1 notsMask.s1, px st.s2 notsMask.s2,
      px st.s3 notsMask.s3, px st.s4 notsMask.s4, px st.s5 notsMask.s5, px st.s6 notsMask.s6,
      px st.s7 notsMask.s7⟩ = _
    ext1 <;> simp only [mixColumnsGen, addRoundKeyFs, FsState.zipWith, h1, h2, px_xor] <;> rfl
  have hfix : mixColumnsQ q notsMask = notsMask := by
    match q, hq with
    | 0, _ => change mixColumns0 notsMask = notsMask; ext1 <;> decide
    | 1, _ => change mixColumns1 notsMask = notsMask; ext1 <;> decide
    | 2, _ => change mixColumns2 notsMask = notsMask; ext1 <;> decide
    | 3, _ => change mixColumns3 notsMask = notsMask; ext1 <;> decide
    | _ + 4, hq => omega
  exact hlin.trans (by rw [hfix]; rfl)

private theorem invMixColumnsQ_subBytesNots (q : Nat) (hq : q < 4) (st : FsState) :
    invMixColumnsQ q (subBytesNots st) = subBytesNots (invMixColumnsQ q st) := by
  have h1 : ∀ x y, rot1Fn ⟨q, hq⟩ (px x y) = px (rot1Fn ⟨q, hq⟩ x) (rot1Fn ⟨q, hq⟩ y) :=
    rot1Fn_xor ⟨q, hq⟩
  have h2 : ∀ x y, rot2Fn ⟨q, hq⟩ (px x y) = px (rot2Fn ⟨q, hq⟩ x) (rot2Fn ⟨q, hq⟩ y) :=
    rot2Fn_xor ⟨q, hq⟩
  have hlin : invMixColumnsQ q (addRoundKeyFs st notsMask) =
      addRoundKeyFs (invMixColumnsQ q st) (invMixColumnsQ q notsMask) := by
    rw [invMixColumnsQ_eq_gen q hq, invMixColumnsQ_eq_gen q hq, invMixColumnsQ_eq_gen q hq]
    change invMixColumnsGen _ _ ⟨px st.s0 notsMask.s0, px st.s1 notsMask.s1, px st.s2 notsMask.s2,
      px st.s3 notsMask.s3, px st.s4 notsMask.s4, px st.s5 notsMask.s5, px st.s6 notsMask.s6,
      px st.s7 notsMask.s7⟩ = _
    ext1 <;> simp only [invMixColumnsGen, addRoundKeyFs, FsState.zipWith, h1, h2, px_xor] <;> rfl
  have hfix : invMixColumnsQ q notsMask = notsMask := by
    match q, hq with
    | 0, _ => change invMixColumns0 notsMask = notsMask; ext1 <;> decide
    | 1, _ => change invMixColumns1 notsMask = notsMask; ext1 <;> decide
    | 2, _ => change invMixColumns2 notsMask = notsMask; ext1 <;> decide
    | 3, _ => change invMixColumns3 notsMask = notsMask; ext1 <;> decide
    | _ + 4, hq => omega
  exact hlin.trans (by rw [hfix]; rfl)

private def rot1Route (q : Fin 4) (k : Fin 64) : Fin 64 :=
  match q with
  | ⟨0, _⟩ => ⟨(k.val + 16) % 64, by omega⟩
  | ⟨1, _⟩ => ⟨(k.val + if (0x0fff0fff0fff0fff#64).getLsbD k.val then 20 else 4) % 64, by omega⟩
  | ⟨2, _⟩ => ⟨(k.val + if (0x00ff00ff00ff00ff#64).getLsbD k.val then 24 else 8) % 64, by omega⟩
  | ⟨3, _⟩ => ⟨(k.val + if (0x000f000f000f000f#64).getLsbD k.val then 28 else 12) % 64, by omega⟩
  | ⟨_ + 4, h⟩ => absurd h (by omega)

private def rot2Route (q : Fin 4) (k : Fin 64) : Fin 64 :=
  match q with
  | ⟨0, _⟩ | ⟨2, _⟩ => ⟨(k.val + 32) % 64, by omega⟩
  | ⟨1, _⟩ | ⟨3, _⟩ =>
    ⟨(k.val + if (0x00ff00ff00ff00ff#64).getLsbD k.val then 40 else 24) % 64, by omega⟩
  | ⟨_ + 4, h⟩ => absurd h (by omega)

private theorem getLsbD_mask_ror_pair (x m1 m2 : BitVec 64) (d1 d2 : Nat)
    (hd1 : d1 < 64) (hd2 : d2 < 64) (k : Fin 64)
    (hcompl : ∀ i : Fin 64, m2.getLsbD i.val = !m1.getLsbD i.val) :
    ((ror64 x d1 &&& m1) ||| (ror64 x d2 &&& m2)).getLsbD k.val =
      x.getLsbD ((k.val + if m1.getLsbD k.val then d1 else d2) % 64) := by
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, getLsbD_ror64 x d1 hd1 k.val k.isLt,
    getLsbD_ror64 x d2 hd2 k.val k.isLt, hcompl k]
  cases m1.getLsbD k.val <;> simp

private theorem getLsbD_rot1Fn (q : Fin 4) (x : BitVec 64) (k : Fin 64) :
    (rot1Fn q x).getLsbD k.val = x.getLsbD (rot1Route q k).val := by
  rcases q with ⟨qv, hq⟩
  match qv, hq with
  | 0, _ => exact getLsbD_ror64 x 16 (by omega) k.val k.isLt
  | 1, _ =>
    exact getLsbD_mask_ror_pair x _ _ _ _ (by decide) (by decide) k (by decide)
  | 2, _ =>
    exact getLsbD_mask_ror_pair x _ _ _ _ (by decide) (by decide) k (by decide)
  | 3, _ =>
    exact getLsbD_mask_ror_pair x _ _ _ _ (by decide) (by decide) k (by decide)
  | _ + 4, hq => omega

private theorem getLsbD_rot2Fn (q : Fin 4) (x : BitVec 64) (k : Fin 64) :
    (rot2Fn q x).getLsbD k.val = x.getLsbD (rot2Route q k).val := by
  rcases q with ⟨qv, hq⟩
  match qv, hq with
  | 0, _ | 2, _ => exact getLsbD_ror64 x 32 (by omega) k.val k.isLt
  | 1, _ | 3, _ =>
    exact getLsbD_mask_ror_pair x _ _ _ _ (by decide) (by decide) k (by decide)
  | _ + 4, hq => omega

private theorem rot1Route_invShiftIdx :
    ∀ (q r c lane : Fin 4),
      let col := (c.val + (4 - q.val) * r.val) % 4
      let r1 := (r.val + 1) % 4
      (rot1Route q ⟨16 * r.val + 4 * c.val + lane.val, by omega⟩).val =
        16 * r1 + 4 * ((col + q.val * r1) % 4) + lane.val := by decide

private theorem rot2Route_invShiftIdx :
    ∀ (q r c lane : Fin 4),
      let col := (c.val + (4 - q.val) * r.val) % 4
      let r2 := (r.val + 2) % 4
      (rot2Route q ⟨16 * r.val + 4 * c.val + lane.val, by omega⟩).val =
        16 * r2 + 4 * ((col + q.val * r2) % 4) + lane.val := by decide

private theorem invShiftCol_eq :
    ∀ (q r c : Fin 4),
      (c.val + ((4 - q.val % 4) % 4) * r.val) % 4 = (c.val + (4 - q.val) * r.val) % 4 := by
  decide

private theorem col_cancel_eq :
    ∀ (q col r' : Fin 4),
      (((col.val + q.val * r'.val) % 4) + (4 - q.val) * r'.val) % 4 = col.val := by decide

private theorem getD_invShiftRowsPow (q r c : Nat) (hq : q < 4) (hr : r < 4) (hc : c < 4) (s : State) :
    (invShiftRowsPow q s).getD (r + 4 * c) 0#8 = s.getD (r + 4 * ((c + (4 - q) * r) % 4)) 0#8 := by
  rw [invShiftRowsPow, getD_shiftRowsPow _ s r c hr hc, invShiftCol_eq ⟨q, hq⟩ ⟨r, hr⟩ ⟨c, hc⟩]

private def packByteBits (f : Nat → Bool) : BitVec 8 :=
  (if f 0 then 0x01#8 else 0#8) ^^^ (if f 1 then 0x02#8 else 0#8) ^^^
  (if f 2 then 0x04#8 else 0#8) ^^^ (if f 3 then 0x08#8 else 0#8) ^^^
  (if f 4 then 0x10#8 else 0#8) ^^^ (if f 5 then 0x20#8 else 0#8) ^^^
  (if f 6 then 0x40#8 else 0#8) ^^^ (if f 7 then 0x80#8 else 0#8)

private theorem getLsbD_packByteBits (f : Nat → Bool) (p : Nat) (hp : p < 8) :
    (packByteBits f).getLsbD p = f p := by
  have hite : ∀ (c : Bool) (v : BitVec 8), (if c then v else 0#8).getLsbD p = (c && v.getLsbD p) :=
    fun c v => by cases c <;> simp
  simp only [packByteBits, BitVec.getLsbD_xor, hite]
  match p, hp with | 0,_|1,_|2,_|3,_|4,_|5,_|6,_|7,_ => simp | _+8, hp => omega

private def xtimeBits (c : BitVec 8) : BitVec 8 :=
  packByteBits fun
    | 0 => c.getLsbD 7 | 1 => c.getLsbD 0 ^^ c.getLsbD 7 | 2 => c.getLsbD 1
    | 3 => c.getLsbD 2 ^^ c.getLsbD 7 | 4 => c.getLsbD 3 ^^ c.getLsbD 7
    | 5 => c.getLsbD 4 | 6 => c.getLsbD 5 | _ => c.getLsbD 6

private def mul4Bits (d : BitVec 8) : BitVec 8 :=
  packByteBits fun
    | 0 => d.getLsbD 6 | 1 => d.getLsbD 6 ^^ d.getLsbD 7 | 2 => d.getLsbD 0 ^^ d.getLsbD 7
    | 3 => d.getLsbD 1 ^^ d.getLsbD 6 | 4 => d.getLsbD 2 ^^ d.getLsbD 6 ^^ d.getLsbD 7
    | 5 => d.getLsbD 3 ^^ d.getLsbD 7 | 6 => d.getLsbD 4 | _ => d.getLsbD 5

private theorem bool_xor_lc (a b c : Bool) : (a ^^ (b ^^ c)) = (b ^^ (a ^^ c)) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem xtimeBits_xor (u v : BitVec 8) : xtimeBits (u ^^^ v) = xtimeBits u ^^^ xtimeBits v := by
  refine BitVec.eq_of_getLsbD_eq fun p hp => ?_
  simp only [BitVec.getLsbD_xor, xtimeBits, getLsbD_packByteBits _ p hp]
  match p, hp with | 0,_|1,_|2,_|3,_|4,_|5,_|6,_|7,_ => simp only [Bool.xor_assoc, bool_xor_lc] | _+8, hp => omega

private theorem mul4Bits_xor (u v : BitVec 8) : mul4Bits (u ^^^ v) = mul4Bits u ^^^ mul4Bits v := by
  refine BitVec.eq_of_getLsbD_eq fun p hp => ?_
  simp only [BitVec.getLsbD_xor, mul4Bits, getLsbD_packByteBits _ p hp]
  match p, hp with | 0,_|1,_|2,_|3,_|4,_|5,_|6,_|7,_ => simp only [Bool.xor_assoc, bool_xor_lc] | _+8, hp => omega

private theorem coeff_02 : ∀ x : BitVec 8, xtimeBits x = gfMul 0x02#8 x := by decide
private theorem coeff_03 : ∀ x : BitVec 8, x ^^^ xtimeBits x = gfMul 0x03#8 x := by decide
private theorem coeff_0e :
    ∀ x : BitVec 8, (x ^^^ xtimeBits x) ^^^ (x ^^^ mul4Bits (x ^^^ xtimeBits x)) = gfMul 0x0e#8 x := by decide
private theorem coeff_0b :
    ∀ x : BitVec 8, xtimeBits x ^^^ (x ^^^ mul4Bits (xtimeBits x)) = gfMul 0x0b#8 x := by decide
private theorem coeff_0d :
    ∀ x : BitVec 8, x ^^^ mul4Bits (x ^^^ xtimeBits x) = gfMul 0x0d#8 x := by decide
private theorem coeff_09 :
    ∀ x : BitVec 8, x ^^^ mul4Bits (xtimeBits x) = gfMul 0x09#8 x := by decide

private def mixFsByte (a0 a1 a2 a3 : BitVec 8) : BitVec 8 :=
  a1 ^^^ xtimeBits (a0 ^^^ a1) ^^^ (a2 ^^^ a3)

private def dPair (a0 a1 : BitVec 8) : BitVec 8 := a0 ^^^ xtimeBits (a0 ^^^ a1)
private def ePair (a0 a1 : BitVec 8) : BitVec 8 := (a0 ^^^ a1) ^^^ mul4Bits (dPair a0 a1)
private def invMixFsByte (a0 a1 a2 a3 : BitVec 8) : BitVec 8 :=
  dPair a0 a1 ^^^ ePair a0 a1 ^^^ ePair a2 a3

private theorem col_circ4_eq (colFn : BitVec 8 → BitVec 8 → BitVec 8 → BitVec 8 → List (BitVec 8))
    (c0 c1 c2 c3 : BitVec 8 → BitVec 8)
    (hcol : ∀ b0 b1 b2 b3, colFn b0 b1 b2 b3 =
      [c0 b0 ^^^ c1 b1 ^^^ c2 b2 ^^^ c3 b3, c3 b0 ^^^ c0 b1 ^^^ c1 b2 ^^^ c2 b3,
       c2 b0 ^^^ c3 b1 ^^^ c0 b2 ^^^ c1 b3, c1 b0 ^^^ c2 b1 ^^^ c3 b2 ^^^ c0 b3])
    (s : State) (r col : Fin 4) :
    ((List.ofFn fun c : Fin 4 =>
        colFn (s.getD (4 * c.val) 0#8) (s.getD (4 * c.val + 1) 0#8)
          (s.getD (4 * c.val + 2) 0#8) (s.getD (4 * c.val + 3) 0#8)).flatten).getD
        (r.val + 4 * col.val) 0#8 =
      c0 (s.getD (r.val + 4 * col.val) 0#8) ^^^
      c1 (s.getD (((r.val + 1) % 4) + 4 * col.val) 0#8) ^^^
      c2 (s.getD (((r.val + 2) % 4) + 4 * col.val) 0#8) ^^^
      c3 (s.getD (((r.val + 3) % 4) + 4 * col.val) 0#8) := by
  have hrot : ∀ x0 x1 x2 x3 : BitVec 8,
      (x3 ^^^ x0 ^^^ x1 ^^^ x2 = x0 ^^^ x1 ^^^ x2 ^^^ x3) ∧
      (x2 ^^^ x3 ^^^ x0 ^^^ x1 = x0 ^^^ x1 ^^^ x2 ^^^ x3) ∧
      (x1 ^^^ x2 ^^^ x3 ^^^ x0 = x0 ^^^ x1 ^^^ x2 ^^^ x3) := fun x0 x1 x2 x3 => by
    refine ⟨?_, ?_, ?_⟩ <;>
      (refine BitVec.eq_of_getLsbD_eq fun i _ => ?_; simp only [BitVec.getLsbD_xor]
       cases x0.getLsbD i <;> cases x1.getLsbD i <;> cases x2.getLsbD i <;> cases x3.getLsbD i <;> rfl)
  simp only [hcol, List.ofFn_succ, List.ofFn_zero, Fin.val_zero, Fin.val_succ,
    List.flatten_cons, List.flatten_nil, List.cons_append, List.nil_append]
  rcases col with ⟨col, hcol'⟩; rcases r with ⟨r, hr⟩
  match col, hcol', r, hr with
  | 0, _, 0, _ | 1, _, 0, _ | 2, _, 0, _ | 3, _, 0, _ => rfl
  | 0, _, 1, _ | 1, _, 1, _ | 2, _, 1, _ | 3, _, 1, _ =>
    simp only [Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.mul_one,
      Nat.reduceAdd, Nat.reduceMul, Nat.reduceMod, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some]
    exact (hrot _ _ _ _).1
  | 0, _, 2, _ | 1, _, 2, _ | 2, _, 2, _ | 3, _, 2, _ =>
    simp only [Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.mul_one,
      Nat.reduceAdd, Nat.reduceMul, Nat.reduceMod, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some]
    exact (hrot _ _ _ _).2.1
  | 0, _, 3, _ | 1, _, 3, _ | 2, _, 3, _ | 3, _, 3, _ =>
    simp only [Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.mul_one,
      Nat.reduceAdd, Nat.reduceMul, Nat.reduceMod, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some]
    exact (hrot _ _ _ _).2.2
  | _ + 4, hcol', _, _ => omega | _, _, _ + 4, hr => omega

private theorem bv_xor_lc {w : Nat} (a b c : BitVec w) : a ^^^ (b ^^^ c) = b ^^^ (a ^^^ c) := by
  rw [← BitVec.xor_assoc, BitVec.xor_comm a b, BitVec.xor_assoc]

private theorem mixFsByte_eq (a0 a1 a2 a3 : BitVec 8) :
    mixFsByte a0 a1 a2 a3 = gfMul 0x02#8 a0 ^^^ gfMul 0x03#8 a1 ^^^ a2 ^^^ a3 := by
  simp only [mixFsByte, xtimeBits_xor, ← coeff_02 a0, ← coeff_03 a1,
    BitVec.xor_assoc, BitVec.xor_comm, bv_xor_lc]

private theorem invMixFsByte_eq (a0 a1 a2 a3 : BitVec 8) :
    invMixFsByte a0 a1 a2 a3 =
      gfMul 0x0e#8 a0 ^^^ gfMul 0x0b#8 a1 ^^^ gfMul 0x0d#8 a2 ^^^ gfMul 0x09#8 a3 := by
  simp only [invMixFsByte, dPair, ePair, xtimeBits_xor, mul4Bits_xor,
    ← coeff_0e a0, ← coeff_0b a1, ← coeff_0d a2, ← coeff_09 a3, BitVec.xor_assoc, bv_xor_lc]

private theorem mixFsByte_eq_mixColumns (s : State) (r col : Fin 4) :
    mixFsByte (s.getD (r.val + 4 * col.val) 0#8)
      (s.getD (((r.val + 1) % 4) + 4 * col.val) 0#8)
      (s.getD (((r.val + 2) % 4) + 4 * col.val) 0#8)
      (s.getD (((r.val + 3) % 4) + 4 * col.val) 0#8) =
      (mixColumns s).getD (r.val + 4 * col.val) 0#8 := by
  rw [mixColumns, col_circ4_eq mixColumn (gfMul 0x02#8) (gfMul 0x03#8) id id (fun _ _ _ _ => rfl)]
  exact mixFsByte_eq _ _ _ _

private theorem invMixFsByte_eq_invMixColumns (s : State) (r col : Fin 4) :
    invMixFsByte (s.getD (r.val + 4 * col.val) 0#8)
      (s.getD (((r.val + 1) % 4) + 4 * col.val) 0#8)
      (s.getD (((r.val + 2) % 4) + 4 * col.val) 0#8)
      (s.getD (((r.val + 3) % 4) + 4 * col.val) 0#8) =
      (invMixColumns s).getD (r.val + 4 * col.val) 0#8 := by
  rw [invMixColumns,
    col_circ4_eq invMixColumn (gfMul 0x0e#8) (gfMul 0x0b#8) (gfMul 0x0d#8) (gfMul 0x09#8)
      (fun _ _ _ _ => rfl)]
  exact invMixFsByte_eq _ _ _ _

private abbrev laneAt (q : Nat) (s : State) (r c : Fin 4) (off : Nat) : BitVec 8 :=
  s.getD (((r.val + off) % 4) + 4 * ((c.val + (4 - q) * r.val) % 4)) 0#8

private theorem rot_eval (step : Nat) (rotFn : Fin 4 → BitVec 64 → BitVec 64)
    (route : Fin 4 → Fin 64 → Fin 64)
    (hget : ∀ q x k, (rotFn q x).getLsbD k.val = x.getLsbD (route q k).val)
    (hidx : ∀ q r c lane : Fin 4,
      (route q ⟨16 * r.val + 4 * c.val + lane.val, by omega⟩).val =
        16 * ((r.val + step) % 4) +
        4 * ((((c.val + (4 - q.val) * r.val) % 4) + q.val * ((r.val + step) % 4)) % 4) + lane.val)
    (q lane : Fin 4) (w : BitVec 64) (g : Nat → Nat → Bool)
    (hw : ∀ r c : Fin 4, w.getLsbD (16 * r.val + 4 * c.val + lane.val) =
      g r.val ((c.val + (4 - q.val) * r.val) % 4)) (r c : Fin 4) :
    (rotFn q w).getLsbD (16 * r.val + 4 * c.val + lane.val) =
      g ((r.val + step) % 4) ((c.val + (4 - q.val) * r.val) % 4) := by
  let col : Fin 4 := ⟨(c.val + (4 - q.val) * r.val) % 4, by omega⟩
  let r' : Fin 4 := ⟨(r.val + step) % 4, by omega⟩
  rw [hget q w ⟨16 * r.val + 4 * c.val + lane.val, by omega⟩, hidx q r c lane,
    hw r' ⟨(col.val + q.val * r'.val) % 4, by omega⟩, col_cancel_eq q col r']

private def xtimeFs (w : Fin 8 → BitVec 64) : Fin 8 → BitVec 64
  | ⟨0, _⟩ => w 7 | ⟨1, _⟩ => w 0 ^^^ w 7 | ⟨2, _⟩ => w 1 | ⟨3, _⟩ => w 2 ^^^ w 7
  | ⟨4, _⟩ => w 3 ^^^ w 7 | ⟨5, _⟩ => w 4 | ⟨6, _⟩ => w 5 | ⟨7, _⟩ => w 6
  | ⟨_ + 8, h⟩ => absurd h (by omega)

private def mul4Fs (w : Fin 8 → BitVec 64) : Fin 8 → BitVec 64
  | ⟨0, _⟩ => w 6 | ⟨1, _⟩ => w 6 ^^^ w 7 | ⟨2, _⟩ => w 0 ^^^ w 7 | ⟨3, _⟩ => w 1 ^^^ w 6
  | ⟨4, _⟩ => w 2 ^^^ w 6 ^^^ w 7 | ⟨5, _⟩ => w 3 ^^^ w 7 | ⟨6, _⟩ => w 4 | ⟨7, _⟩ => w 5
  | ⟨_ + 8, h⟩ => absurd h (by omega)

private theorem xtimeFs_bit (w : Fin 8 → BitVec 64) (k : Nat) (b : BitVec 8)
    (hw : ∀ p : Fin 8, (w p).getLsbD k = b.getLsbD p.val) (p : Fin 8) :
    (xtimeFs w p).getLsbD k = (xtimeBits b).getLsbD p.val := by
  rcases p with ⟨p, hp⟩
  rw [xtimeBits, getLsbD_packByteBits _ p hp]
  match p, hp with
  | 0,_|1,_|2,_|3,_|4,_|5,_|6,_|7,_ => dsimp only [xtimeFs]; simp only [BitVec.getLsbD_xor, hw]; rfl
  | _+8, hp => omega

private theorem mul4Fs_bit (w : Fin 8 → BitVec 64) (k : Nat) (b : BitVec 8)
    (hw : ∀ p : Fin 8, (w p).getLsbD k = b.getLsbD p.val) (p : Fin 8) :
    (mul4Fs w p).getLsbD k = (mul4Bits b).getLsbD p.val := by
  rcases p with ⟨p, hp⟩
  rw [mul4Bits, getLsbD_packByteBits _ p hp]
  match p, hp with
  | 0,_|1,_|2,_|3,_|4,_|5,_|6,_|7,_ => dsimp only [mul4Fs]; simp only [BitVec.getLsbD_xor, hw]; rfl
  | _+8, hp => omega

private theorem rot2_pair_eval (q lane : Fin 4) (w : BitVec 64) (s : State) (f : BitVec 8 → BitVec 8 → BitVec 8)
    (p : Fin 8)
    (hw : ∀ r c : Fin 4, w.getLsbD (16 * r.val + 4 * c.val + lane.val) =
      (f (laneAt q.val s r c 0) (laneAt q.val s r c 1)).getLsbD p.val) (r c : Fin 4) :
    (rot2Fn q w).getLsbD (16 * r.val + 4 * c.val + lane.val) =
      (f (laneAt q.val s r c 2) (laneAt q.val s r c 3)).getLsbD p.val := by
  have h := rot_eval 2 rot2Fn rot2Route getLsbD_rot2Fn rot2Route_invShiftIdx q lane w
    (fun rr cc => (f (s.getD (rr + 4 * cc) 0#8) (s.getD (((rr + 1) % 4) + 4 * cc) 0#8)).getLsbD p.val)
    (fun r' c' => by simpa [laneAt, Nat.mod_eq_of_lt r'.isLt] using hw r' c') r c
  simpa only [laneAt, show ((r.val + 2) % 4 + 1) % 4 = (r.val + 3) % 4 from by omega] using h

private theorem lane_cWord_setup (q lane : Nat) (hq : q < 4) (hl : lane < 4) (bs : Blocks4) :
    let st := bitslice (bs.map (invShiftRowsPow q))
    let s := bs.getLane lane
    (∀ (p : Fin 8) (r c : Fin 4),
      (st.getSlice p.val).getLsbD (16 * r.val + 4 * c.val + lane) =
        (laneAt q s r c 0).getLsbD p.val) ∧
    (∀ (p : Fin 8) (r c : Fin 4),
      (rot1Fn ⟨q, hq⟩ (st.getSlice p.val)).getLsbD (16 * r.val + 4 * c.val + lane) =
        (laneAt q s r c 1).getLsbD p.val) ∧
    (∀ (p : Fin 8) (r c : Fin 4),
      (st.getSlice p.val ^^^ rot1Fn ⟨q, hq⟩ (st.getSlice p.val)).getLsbD (16 * r.val + 4 * c.val + lane) =
        (laneAt q s r c 0 ^^^ laneAt q s r c 1).getLsbD p.val) := by
  dsimp only
  have h0 : ∀ (p : Fin 8) (r c : Fin 4),
      ((bitslice (bs.map (invShiftRowsPow q))).getSlice p.val).getLsbD
        (16 * r.val + 4 * c.val + lane) = (laneAt q (bs.getLane lane) r c 0).getLsbD p.val :=
    fun p r c => by
      rw [getLsbD_bitslice _ p.val r.val c.val lane p.isLt r.isLt c.isLt hl,
        getLane_map _ bs lane hl, getD_invShiftRowsPow q r.val c.val hq r.isLt c.isLt]
      simp [laneAt, Nat.mod_eq_of_lt r.isLt]
  have h1 : ∀ (p : Fin 8) (r c : Fin 4),
      (rot1Fn ⟨q, hq⟩ ((bitslice (bs.map (invShiftRowsPow q))).getSlice p.val)).getLsbD
        (16 * r.val + 4 * c.val + lane) = (laneAt q (bs.getLane lane) r c 1).getLsbD p.val :=
    fun p r c => rot_eval 1 rot1Fn rot1Route getLsbD_rot1Fn rot1Route_invShiftIdx ⟨q, hq⟩ ⟨lane, hl⟩ _
      (fun rr cc => ((bs.getLane lane).getD (rr + 4 * cc) 0#8).getLsbD p.val)
      (fun r' c' => by simpa [laneAt, Nat.mod_eq_of_lt r'.isLt] using h0 p r' c') r c
  exact ⟨h0, h1, fun p r c => by simp only [BitVec.getLsbD_xor, h0 p r c, h1 p r c]⟩

private theorem mixColumnsQ_bitslice (q : Nat) (hq : q < 4) (bs : Blocks4) :
    mixColumnsQ q (bitslice (bs.map (invShiftRowsPow q))) =
      bitslice (bs.map (fun s => invShiftRowsPow q (mixColumns s))) := by
  rw [mixColumnsQ_eq_gen q hq]
  refine eq_bitslice_of_getLsbD _ _ fun p r c lane hp hr hc hl => ?_
  let st := bitslice (bs.map (invShiftRowsPow q)); let s := bs.getLane lane
  let cW : Fin 8 → BitVec 64 := fun p' => st.getSlice p'.val ^^^ rot1Fn ⟨q, hq⟩ (st.getSlice p'.val)
  obtain ⟨_, h1, hcW⟩ := lane_cWord_setup q lane hq hl bs
  have hout : (mixColumnsGen (rot1Fn ⟨q, hq⟩) (rot2Fn ⟨q, hq⟩) st).getSlice p =
      rot1Fn ⟨q, hq⟩ (st.getSlice p) ^^^ xtimeFs cW ⟨p, hp⟩ ^^^ rot2Fn ⟨q, hq⟩ (cW ⟨p, hp⟩) := by
    match p, hp with
    | 0, _ | 2, _ | 5, _ | 6, _ | 7, _ => rfl
    | 1, _ | 3, _ | 4, _ => exact congrArg (· ^^^ _) (BitVec.xor_assoc _ _ _)
    | _ + 8, hp => omega
  rw [getLane_map _ bs lane hl, getD_invShiftRowsPow q r c hq hr hc (mixColumns s),
    ← mixFsByte_eq_mixColumns s ⟨r, hr⟩ ⟨(c + (4 - q) * r) % 4, by omega⟩, hout]
  have h1p := h1 ⟨p, hp⟩ ⟨r, hr⟩ ⟨c, hc⟩
  have hxp := xtimeFs_bit cW _ _ (fun p' => hcW p' ⟨r, hr⟩ ⟨c, hc⟩) ⟨p, hp⟩
  have hr2p := rot2_pair_eval ⟨q, hq⟩ ⟨lane, hl⟩ (cW ⟨p, hp⟩) s (· ^^^ ·) ⟨p, hp⟩ (hcW ⟨p, hp⟩) ⟨r, hr⟩ ⟨c, hc⟩
  dsimp only [mixFsByte]
  rw [BitVec.getLsbD_xor, BitVec.getLsbD_xor, BitVec.getLsbD_xor, BitVec.getLsbD_xor, h1p, hxp, hr2p]
  simp [s, laneAt, Nat.mod_eq_of_lt hr]

private theorem invMixColumnsQ_bitslice (q : Nat) (hq : q < 4) (bs : Blocks4) :
    invMixColumnsQ q (bitslice (bs.map (invShiftRowsPow q))) =
      bitslice (bs.map (fun s => invShiftRowsPow q (invMixColumns s))) := by
  rw [invMixColumnsQ_eq_gen q hq]
  refine eq_bitslice_of_getLsbD _ _ fun p r c lane hp hr hc hl => ?_
  let st := bitslice (bs.map (invShiftRowsPow q)); let s := bs.getLane lane
  let cW : Fin 8 → BitVec 64 := fun p' => st.getSlice p'.val ^^^ rot1Fn ⟨q, hq⟩ (st.getSlice p'.val)
  let dW : Fin 8 → BitVec 64 := fun p' => st.getSlice p'.val ^^^ xtimeFs cW p'
  let eW : Fin 8 → BitVec 64 := fun p' => cW p' ^^^ mul4Fs dW p'
  obtain ⟨h0, _, hcW⟩ := lane_cWord_setup q lane hq hl bs
  have hdW : ∀ (p' : Fin 8) (r' c' : Fin 4),
      (dW p').getLsbD (16 * r'.val + 4 * c'.val + lane) =
        (dPair (laneAt q s r' c' 0) (laneAt q s r' c' 1)).getLsbD p'.val := fun p' r' c' => by
    dsimp only [dW, dPair]
    rw [BitVec.getLsbD_xor, h0 p' r' c', xtimeFs_bit cW _ _ (fun j => hcW j r' c') p',
      BitVec.getLsbD_xor]
  have heW : ∀ (p' : Fin 8) (r' c' : Fin 4),
      (eW p').getLsbD (16 * r'.val + 4 * c'.val + lane) =
        (ePair (laneAt q s r' c' 0) (laneAt q s r' c' 1)).getLsbD p'.val := fun p' r' c' => by
    dsimp only [eW, ePair]
    rw [BitVec.getLsbD_xor, hcW p' r' c', mul4Fs_bit dW _ _ (fun j => hdW j r' c') p']
    simp only [BitVec.getLsbD_xor]; rfl
  have hout : (invMixColumnsGen (rot1Fn ⟨q, hq⟩) (rot2Fn ⟨q, hq⟩) st).getSlice p =
      dW ⟨p, hp⟩ ^^^ eW ⟨p, hp⟩ ^^^ rot2Fn ⟨q, hq⟩ (eW ⟨p, hp⟩) := by
    have hr2 : ∀ x y, rot2Fn ⟨q, hq⟩ (x ^^^ y) = rot2Fn ⟨q, hq⟩ x ^^^ rot2Fn ⟨q, hq⟩ y :=
      rot2Fn_xor ⟨q, hq⟩
    match p, hp with
    | 0,_|1,_|2,_|3,_|4,_|5,_|6,_|7,_ =>
      simp only [invMixColumnsGen, FsState.getSlice, dW, eW, xtimeFs, mul4Fs, cW, hr2, BitVec.xor_assoc]
      rfl
    | _ + 8, hp => omega
  rw [getLane_map _ bs lane hl, getD_invShiftRowsPow q r c hq hr hc (invMixColumns s),
    ← invMixFsByte_eq_invMixColumns s ⟨r, hr⟩ ⟨(c + (4 - q) * r) % 4, by omega⟩, hout]
  have hdp := hdW ⟨p, hp⟩ ⟨r, hr⟩ ⟨c, hc⟩
  have hep := heW ⟨p, hp⟩ ⟨r, hr⟩ ⟨c, hc⟩
  have hr2p := rot2_pair_eval ⟨q, hq⟩ ⟨lane, hl⟩ (eW ⟨p, hp⟩) s ePair ⟨p, hp⟩ (heW ⟨p, hp⟩) ⟨r, hr⟩ ⟨c, hc⟩
  dsimp only [invMixFsByte]
  rw [BitVec.getLsbD_xor, BitVec.getLsbD_xor, hdp, hep, hr2p, BitVec.getLsbD_xor, BitVec.getLsbD_xor]
  simp [s, laneAt, Nat.mod_eq_of_lt hr]

/-! ## Prefix-Stability of `expandKey256` & Key-Schedule Equivalence -/

private def ksStepWord (w : List Word) (i : Nat) : Word :=
  let temp := w.getD (i - 1) []
  let temp :=
    if i % 8 = 0 then xorWord (subWord (rotWord temp)) [rcon.getD (i / 8 - 1) 0#8, 0#8, 0#8, 0#8]
    else if i % 8 = 4 then subWord temp
    else temp
  xorWord (w.getD (i - 8) []) temp

private def ksInitWords (key : List (BitVec 8)) : List Word :=
  List.ofFn fun i : Fin 8 =>
    [key.getD (4 * i.val) 0#8, key.getD (4 * i.val + 1) 0#8,
     key.getD (4 * i.val + 2) 0#8, key.getD (4 * i.val + 3) 0#8]

private def ksFold (w0 : List Word) (n : Nat) : List Word :=
  Fin.foldl n (fun w (k : Fin n) => w ++ [ksStepWord w (8 + k.val)]) w0

private theorem ksFold_succ (w0 : List Word) (n : Nat) :
    ksFold w0 (n + 1) = ksFold w0 n ++ [ksStepWord (ksFold w0 n) (8 + n)] := by
  unfold ksFold; rw [Fin.foldl_succ_last]; rfl

private theorem length_ksFold {w0 : List Word} (hw0 : w0.length = 8) (n : Nat) :
    (ksFold w0 n).length = 8 + n := by
  induction n with
  | zero => simpa [ksFold] using hw0
  | succ n ih => rw [ksFold_succ, List.length_append, ih]; simp; omega

private theorem ksFold_getD_le {w0 : List Word} (hw0 : w0.length = 8) {n m j : Nat}
    (hnm : n ≤ m) (hj : j < 8 + n) : (ksFold w0 m).getD j [] = (ksFold w0 n).getD j [] := by
  induction m with
  | zero =>
    have hn0 : n = 0 := by omega
    subst hn0; rfl
  | succ m ih =>
    by_cases h : n = m + 1
    · subst h; rfl
    · have hlen : j < (ksFold w0 m).length := by rw [length_ksFold hw0]; omega
      rw [ksFold_succ, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by simp; omega), List.getElem_append_left hlen,
        ← Option.getD_some (a := (ksFold w0 m)[j]) (b := []), ← List.getElem?_eq_getElem hlen,
        ← List.getD_eq_getElem?_getD]
      exact ih (by omega)

private theorem expandKey256_getD_init (key : List (BitVec 8)) {i : Nat} (hi : i < 8) :
    (expandKey256 key).getD i [] =
      [key.getD (4 * i) 0#8, key.getD (4 * i + 1) 0#8,
       key.getD (4 * i + 2) 0#8, key.getD (4 * i + 3) 0#8] := by
  change (ksFold (ksInitWords key) 52).getD i [] = _
  rw [ksFold_getD_le (by simp [ksInitWords]) (Nat.zero_le 52) (by omega)]
  simp only [ksFold, Fin.foldl_zero, ksInitWords]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega)]
  simp only [List.getElem_ofFn, Option.getD_some]

private theorem expandKey256_getD_step (key : List (BitVec 8)) {i : Nat}
    (hi8 : 8 ≤ i) (hi60 : i < 60) :
    (expandKey256 key).getD i [] = ksStepWord (expandKey256 key) i := by
  let k := i - 8
  have hinit : (ksInitWords key).length = 8 := by simp [ksInitWords]
  change (ksFold (ksInitWords key) 52).getD i [] = ksStepWord (ksFold (ksInitWords key) 52) i
  rw [show i = 8 + k by omega, ksFold_getD_le hinit (by omega : k + 1 ≤ 52) (by omega), ksFold_succ]
  have hlen : (ksFold (ksInitWords key) k).length = 8 + k := length_ksFold hinit k
  have hlast : (ksFold (ksInitWords key) k ++ [ksStepWord (ksFold (ksInitWords key) k) (8 + k)]).getD
      (8 + k) [] = ksStepWord (ksFold (ksInitWords key) k) (8 + k) := by
    rw [← hlen, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp)]; simp
  rw [hlast]; unfold ksStepWord
  rw [(ksFold_getD_le hinit (by omega : k ≤ 52) (by omega)).symm,
    (ksFold_getD_le hinit (by omega : k ≤ 52) (by omega)).symm]

private theorem length_word_expandKey256 (key : List (BitVec 8)) {i : Nat} (hi : i < 60) :
    ((expandKey256 key).getD i []).length = 4 := by
  by_cases hi8 : i < 8
  · rw [expandKey256_getD_init key hi8]; rfl
  · rw [expandKey256_getD_step key (by omega) hi]; simp [ksStepWord, xorWord]

private theorem xcol_masks_eq :
    (∀ r c lane : Fin 4, (0x000f000f000f000f#64).getLsbD (16 * r.val + 4 * c.val + lane.val) = decide (c.val = 0)) ∧
    (∀ r c lane : Fin 4, (0xfff0fff0fff0fff0#64).getLsbD (16 * r.val + 4 * c.val + lane.val) = decide (1 ≤ c.val)) ∧
    (∀ r c lane : Fin 4, (0xff00ff00ff00ff00#64).getLsbD (16 * r.val + 4 * c.val + lane.val) = decide (2 ≤ c.val)) ∧
    (∀ r c lane : Fin 4, (0xf000f000f000f000#64).getLsbD (16 * r.val + 4 * c.val + lane.val) = decide (3 ≤ c.val)) := by
  decide

private theorem getLsbD_xorColumnWord (prev cur : BitVec 64) (idxRor r c lane : Nat)
    (hr : r < 4) (hc : c < 4) (hl : lane < 4) :
    (xorColumnWord prev cur idxRor).getLsbD (16 * r + 4 * c + lane) =
      let t0 := (ror64 cur idxRor).getLsbD (16 * r + lane)
      let p (j : Nat) := prev.getLsbD (16 * r + 4 * j + lane)
      match c with
      | 0 => p 0 ^^ t0
      | 1 => p 1 ^^ (p 0 ^^ t0)
      | 2 => p 2 ^^ p 1 ^^ (p 0 ^^ t0)
      | _ => p 3 ^^ p 2 ^^ p 1 ^^ (p 0 ^^ t0) := by
  obtain ⟨hm0, hm1, hm2, hm3⟩ := xcol_masks_eq
  let rk := prev ^^^ (0x000f000f000f000f#64 &&& ror64 cur idxRor)
  have hrk : ∀ (c' : Nat) (hc' : c' < 4),
      rk.getLsbD (16 * r + 4 * c' + lane) =
        if c' = 0 then prev.getLsbD (16 * r + lane) ^^ (ror64 cur idxRor).getLsbD (16 * r + lane)
        else prev.getLsbD (16 * r + 4 * c' + lane) := fun c' hc' => by
    simp only [rk, BitVec.getLsbD_xor, BitVec.getLsbD_and, hm0 ⟨r, hr⟩ ⟨c', hc'⟩ ⟨lane, hl⟩]
    match c', hc' with | 0,_|1,_|2,_|3,_ => simp | _+4, hc' => omega
  have hsh : ∀ k : Nat, k ≤ c →
      (rk <<< (4 * k)).getLsbD (16 * r + 4 * c + lane) = rk.getLsbD (16 * r + 4 * (c - k) + lane) := by
    intro k hk
    simp only [BitVec.getLsbD_shiftLeft, show 16 * r + 4 * c + lane < 64 by omega,
      show ¬ (16 * r + 4 * c + lane < 4 * k) by omega, decide_true, decide_false,
      Bool.not_false, Bool.true_and,
      show 16 * r + 4 * c + lane - 4 * k = 16 * r + 4 * (c - k) + lane by omega]
  change (rk ^^^ (0xfff0fff0fff0fff0#64 &&& (rk <<< 4))
            ^^^ (0xff00ff00ff00ff00#64 &&& (rk <<< 8))
            ^^^ (0xf000f000f000f000#64 &&& (rk <<< 12))).getLsbD (16 * r + 4 * c + lane) = _
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and,
    hm1 ⟨r, hr⟩ ⟨c, hc⟩ ⟨lane, hl⟩, hm2 ⟨r, hr⟩ ⟨c, hc⟩ ⟨lane, hl⟩, hm3 ⟨r, hr⟩ ⟨c, hc⟩ ⟨lane, hl⟩]
  match c, hc with
  | 0, _ => simpa using hrk 0 (by omega)
  | 1, _ =>
    simp only [Nat.le_refl, decide_true, show ¬ (2 ≤ 1) by decide, show ¬ (3 ≤ 1) by decide,
      decide_false, Bool.true_and, Bool.false_and, Bool.xor_false]
    rw [hsh 1 (by omega), hrk 1 (by omega), hrk 0 (by omega)]; simp
  | 2, _ =>
    simp only [show 1 ≤ 2 by decide, Nat.le_refl, show ¬ (3 ≤ 2) by decide, decide_true,
      decide_false, Bool.true_and, Bool.false_and, Bool.xor_false]
    rw [hsh 1 (by omega), hsh 2 (by omega), hrk 2 (by omega), hrk 1 (by omega), hrk 0 (by omega)]
    simp
  | 3, _ =>
    simp only [show 1 ≤ 3 by decide, show 2 ≤ 3 by decide, Nat.le_refl, decide_true, Bool.true_and]
    rw [hsh 1 (by omega), hsh 2 (by omega), hsh 3 (by omega),
      hrk 3 (by omega), hrk 2 (by omega), hrk 1 (by omega), hrk 0 (by omega)]
    simp
  | _ + 4, hc => omega

private theorem getD_roundKey (w : List Word) (m r c : Nat) (hr : r < 4) (hc : c < 4) :
    (roundKey w m).getD (r + 4 * c) 0#8 = (w.getD (4 * m + c) []).getD r 0#8 := by
  rw [List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (show r + 4 * c < (roundKey w m).length by simp; omega)]
  simp only [roundKey, List.getElem_ofFn, Option.getD_some,
    show (r + 4 * c) / 4 = c from by omega, show (r + 4 * c) % 4 = r from by omega]

private theorem getD_xorWord (u v : Word) (r : Nat) (hr : r < 4) :
    (xorWord u v).getD r 0#8 = u.getD r 0#8 ^^^ v.getD r 0#8 := by
  rw [List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (show r < (xorWord u v).length by simp [xorWord]; omega)]
  simp only [xorWord, List.getElem_ofFn, Option.getD_some]

private theorem getD_rotWord (u : Word) (r : Nat) (hr : r < 4) :
    (rotWord u).getD r 0#8 = u.getD ((r + 1) % 4) 0#8 := by
  match r, hr with | 0, _ | 1, _ | 2, _ | 3, _ => rfl | _ + 4, hr => omega

private theorem xorColumnsFs_replicate (key : List (BitVec 8)) (cur : FsState)
    (m idxRor : Nat) (temp0 : Word) (hm2 : 2 ≤ m) (hm14 : m ≤ 14)
    (hcur : ∀ p r lane, p < 8 → r < 4 → lane < 4 →
      (ror64 (cur.getSlice p) idxRor).getLsbD (16 * r + lane) = (temp0.getD r 0#8).getLsbD p)
    (hw0 : (expandKey256 key).getD (4 * m) [] =
      xorWord ((expandKey256 key).getD (4 * (m - 2)) []) temp0) :
    xorColumnsFs (bitslice (Blocks4.replicate (roundKey (expandKey256 key) (m - 2)))) cur idxRor =
      bitslice (Blocks4.replicate (roundKey (expandKey256 key) m)) := by
  let w := expandKey256 key
  have hwc : ∀ c, 1 ≤ c → c < 4 →
      w.getD (4 * m + c) [] = xorWord (w.getD (4 * (m - 2) + c) []) (w.getD (4 * m + c - 1) []) := by
    intro c hc1 hc4
    change (expandKey256 key).getD (4 * m + c) [] = _
    rw [expandKey256_getD_step key (by omega) (by omega)]
    unfold ksStepWord; dsimp only
    rw [ite_eq_right (by omega), ite_eq_right (by omega),
      show 4 * m + c - 8 = 4 * (m - 2) + c from by omega]
  refine eq_bitslice_of_getLsbD _ _ fun p r c lane hp hr hc hl => ?_
  rw [xorColumnsFs, getSlice_zipWith _ _ _ p hp,
    getLsbD_xorColumnWord _ _ idxRor r c lane hr hc hl,
    getLane_replicate _ lane hl, getD_roundKey w m r c hr hc]
  have hp_col : ∀ c', c' < 4 →
      ((bitslice (Blocks4.replicate (roundKey w (m - 2)))).getSlice p).getLsbD
        (16 * r + 4 * c' + lane) = ((w.getD (4 * (m - 2) + c') []).getD r 0#8).getLsbD p :=
    fun c' hc' => by
      rw [getLsbD_bitslice _ p r c' lane hp hr hc' hl, getLane_replicate _ lane hl,
        getD_roundKey w (m - 2) r c' hr hc']
  have hstep : ∀ c', 1 ≤ c' → c' < 4 →
      ((w.getD (4 * m + c') []).getD r 0#8).getLsbD p =
        (((w.getD (4 * (m - 2) + c') []).getD r 0#8).getLsbD p ^^
         ((w.getD (4 * m + (c' - 1)) []).getD r 0#8).getLsbD p) := fun c' hc1 hc4 => by
    rw [hwc c' hc1 hc4, getD_xorWord _ _ r hr, BitVec.getLsbD_xor,
      show 4 * m + c' - 1 = 4 * m + (c' - 1) from by omega]
  have h0 : ((w.getD (4 * m + 0) []).getD r 0#8).getLsbD p =
      (((w.getD (4 * (m - 2) + 0) []).getD r 0#8).getLsbD p ^^ (temp0.getD r 0#8).getLsbD p) := by
    rw [Nat.add_zero, Nat.add_zero]
    change (((expandKey256 key).getD (4 * m) []).getD r 0#8).getLsbD p = _
    rw [hw0, getD_xorWord _ _ r hr, BitVec.getLsbD_xor]
  dsimp only
  match c, hc with
  | 0, _ => rw [hcur p r lane hp hr hl, hp_col 0 (by omega), h0]; rfl
  | 1, _ => rw [hcur p r lane hp hr hl, hp_col 1 (by omega), hp_col 0 (by omega), hstep 1 (by omega) (by omega), h0]; rfl
  | 2, _ =>
    rw [hcur p r lane hp hr hl, hp_col 2 (by omega), hp_col 1 (by omega), hp_col 0 (by omega),
      hstep 2 (by omega) (by omega), hstep 1 (by omega) (by omega), h0, Bool.xor_assoc]; rfl
  | 3, _ =>
    rw [hcur p r lane hp hr hl, hp_col 3 (by omega), hp_col 2 (by omega), hp_col 1 (by omega),
      hp_col 0 (by omega), hstep 3 (by omega) (by omega), hstep 2 (by omega) (by omega),
      hstep 1 (by omega) (by omega), h0]
    simp only [Bool.xor_assoc]
  | _ + 4, hc => omega

private theorem rconMask_rot28 : ∀ (r lane : Fin 4),
    (0x00000000f0000000#64).getLsbD ((16 * r.val + lane.val + 28) % 64) = decide (r.val = 0) := by
  decide

private theorem rcon_bit_eq : ∀ (b : Fin 7) (p : Fin 8),
    (rcon.getD b.val 0#8).getLsbD p.val = decide (p.val = b.val) := by decide

private theorem getSlice_addRoundConstantBit (st : FsState) (b p : Nat) (hp : p < 8) :
    (addRoundConstantBit st b).getSlice p =
      if p = b then st.getSlice p ^^^ 0x00000000f0000000#64 else st.getSlice p := by
  match b with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
    match p, hp with | 0,_|1,_|2,_|3,_|4,_|5,_|6,_|7,_ => rfl | _+8, hp => omega
  | n + 8 => simp [addRoundConstantBit, show p ≠ n + 8 from by omega]

private theorem ksEvenStep_replicate (key : List (BitVec 8)) (b : Nat) (hb : b < 7) :
    ksEvenStep (bitslice (Blocks4.replicate (roundKey (expandKey256 key) (2 * b))))
      (bitslice (Blocks4.replicate (roundKey (expandKey256 key) (2 * b + 1)))) b =
      bitslice (Blocks4.replicate (roundKey (expandKey256 key) (2 * b + 2))) := by
  let w := expandKey256 key
  let prevLast := w.getD (8 * b + 7) []
  let rconWord : Word := [rcon.getD b 0#8, 0#8, 0#8, 0#8]
  unfold ksEvenStep; dsimp only
  rw [subBytesNots_subBytesFs_bitslice (Blocks4.wf_replicate (length_roundKey w (2 * b + 1))),
    show (Blocks4.replicate (roundKey w (2 * b + 1))).map subBytes =
      Blocks4.replicate (subBytes (roundKey w (2 * b + 1))) from rfl]
  refine xorColumnsFs_replicate key _ (2 * b + 2) (rorDistance 1 3)
    (xorWord (subWord (rotWord prevLast)) rconWord) (by omega) (by omega) ?_ ?_
  · intro p r lane hp hr hl
    rw [show rorDistance 1 3 = 28 from rfl, getLsbD_ror64 _ 28 (by omega) (16 * r + lane) (by omega),
      getSlice_addRoundConstantBit _ b p hp]
    have hsub : ((bitslice (Blocks4.replicate (subBytes (roundKey w (2 * b + 1))))).getSlice p).getLsbD
          ((16 * r + lane + 28) % 64) = (sbox (prevLast.getD ((r + 1) % 4) 0#8)).getLsbD p := by
      rw [show (16 * r + lane + 28) % 64 = 16 * ((r + 1) % 4) + 4 * 3 + lane from by omega,
        getLsbD_bitslice _ p ((r + 1) % 4) 3 lane hp (by omega) (by omega) hl,
        getLane_replicate _ lane hl, subBytes, getD_map_eq sbox (by rw [length_roundKey]; omega),
        getD_roundKey w (2 * b + 1) ((r + 1) % 4) 3 (by omega) (by omega),
        show 4 * (2 * b + 1) + 3 = 8 * b + 7 from by omega]
    rw [getD_xorWord _ _ r hr, subWord, getD_map_eq sbox (show r < (rotWord prevLast).length by simp [rotWord]; omega),
      getD_rotWord prevLast r hr, BitVec.getLsbD_xor]
    have hrw : (rconWord.getD r 0#8).getLsbD p = (decide (r = 0) && decide (p = b)) := by
      have hrc := rcon_bit_eq ⟨b, hb⟩ ⟨p, hp⟩
      match r, hr with
      | 0, _ => change (rcon.getD b 0#8).getLsbD p = _; simpa using hrc
      | 1, _ | 2, _ | 3, _ => change (0#8).getLsbD p = _; simp
      | _ + 4, hr => omega
    by_cases hpb : p = b
    · rw [ite_eq_left hpb, BitVec.getLsbD_xor, hsub, rconMask_rot28 ⟨r, hr⟩ ⟨lane, hl⟩, hrw]; simp [hpb]
    · rw [ite_eq_right hpb, hsub, hrw]; simp [hpb]
  · rw [expandKey256_getD_step key (by omega) (by omega)]
    unfold ksStepWord; dsimp only
    rw [ite_eq_left (by omega), show (4 * (2 * b + 2)) / 8 - 1 = b from by omega,
      show 4 * (2 * b + 2) - 1 = 8 * b + 7 from by omega,
      show 4 * (2 * b + 2) - 8 = 4 * (2 * b + 2 - 2) from by omega]

private theorem ksOddStep_replicate (key : List (BitVec 8)) (b : Nat) (hb : b < 6) :
    ksOddStep (bitslice (Blocks4.replicate (roundKey (expandKey256 key) (2 * b + 1))))
      (bitslice (Blocks4.replicate (roundKey (expandKey256 key) (2 * b + 2)))) =
      bitslice (Blocks4.replicate (roundKey (expandKey256 key) (2 * b + 3))) := by
  let w := expandKey256 key
  unfold ksOddStep; dsimp only
  rw [subBytesNots_subBytesFs_bitslice (Blocks4.wf_replicate (length_roundKey w (2 * b + 2))),
    show (Blocks4.replicate (roundKey w (2 * b + 2))).map subBytes =
      Blocks4.replicate (subBytes (roundKey w (2 * b + 2))) from rfl]
  refine xorColumnsFs_replicate key _ (2 * b + 3) (rorDistance 0 3) (subWord (w.getD (8 * b + 11) []))
    (by omega) (by omega) ?_ ?_
  · intro p r lane hp hr hl
    rw [show rorDistance 0 3 = 12 from rfl, getLsbD_ror64 _ 12 (by omega) (16 * r + lane) (by omega),
      show (16 * r + lane + 12) % 64 = 16 * r + 4 * 3 + lane from by omega,
      getLsbD_bitslice _ p r 3 lane hp hr (by omega) hl, getLane_replicate _ lane hl,
      subBytes, getD_map_eq sbox (by rw [length_roundKey]; omega), getD_roundKey w (2 * b + 2) r 3 hr (by omega),
      show 4 * (2 * b + 2) + 3 = 8 * b + 11 from by omega,
      subWord, getD_map_eq sbox (by rw [length_word_expandKey256 key (by omega)]; omega)]
  · rw [expandKey256_getD_step key (by omega) (by omega)]
    unfold ksStepWord; dsimp only
    rw [ite_eq_right (by omega), ite_eq_left (by omega),
      show 4 * (2 * b + 3) - 1 = 8 * b + 11 from by omega,
      show 4 * (2 * b + 3) - 8 = 4 * (2 * b + 3 - 2) from by omega]

private theorem roundKey_init_eq (key : List (BitVec 8))
    (m : Nat) (hm : m < 2) (t : State) (htlen : t.length = 16)
    (ht : ∀ j < 16, t.getD j 0#8 = key.getD (16 * m + j) 0#8) :
    roundKey (expandKey256 key) m = t := by
  refine state_eq_of_getD (length_roundKey _ m) htlen fun j hj => ?_
  rw [show j = (j % 4) + 4 * (j / 4) from by omega,
    getD_roundKey _ m (j % 4) (j / 4) (by omega) (by omega),
    expandKey256_getD_init key (by omega), show (j % 4) + 4 * (j / 4) = j from by omega, ht j hj]
  match h : j % 4 with
  | 0 => simp [show 4 * (4 * m + j / 4) = 16 * m + j by omega]
  | 1 => simp [show 4 * (4 * m + j / 4) + 1 = 16 * m + j by omega]
  | 2 => simp [show 4 * (4 * m + j / 4) + 2 = 16 * m + j by omega]
  | 3 => simp [show 4 * (4 * m + j / 4) + 3 = 16 * m + j by omega]
  | _ + 4 => omega

private theorem aes256KeyScheduleFs_eq {key : List (BitVec 8)} (hkey : key.length = 32) :
    let rk (m : Nat) := bitslice (Blocks4.replicate (roundKey (expandKey256 key) m))
    aes256KeyScheduleFs key =
      ⟨rk 0,
       subBytesNots (invShiftRows1 (rk 1)), subBytesNots (invShiftRows2 (rk 2)),
       subBytesNots (invShiftRows3 (rk 3)), subBytesNots (rk 4),
       subBytesNots (invShiftRows1 (rk 5)), subBytesNots (invShiftRows2 (rk 6)),
       subBytesNots (invShiftRows3 (rk 7)), subBytesNots (rk 8),
       subBytesNots (invShiftRows1 (rk 9)), subBytesNots (invShiftRows2 (rk 10)),
       subBytesNots (invShiftRows3 (rk 11)), subBytesNots (rk 12),
       subBytesNots (invShiftRows1 (rk 13)), subBytesNots (rk 14)⟩ := by
  have hrk0 : roundKey (expandKey256 key) 0 = key.take 16 :=
    roundKey_init_eq key 0 (by omega) (key.take 16) (by simp [hkey]) fun j hj => by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hkey]; omega),
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), List.getElem_take]; simp
  have hrk1 : roundKey (expandKey256 key) 1 = key.drop 16 :=
    roundKey_init_eq key 1 (by omega) (key.drop 16) (by simp [hkey]) fun j hj => by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hkey]; omega),
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), List.getElem_drop]
  unfold aes256KeyScheduleFs; dsimp only
  rw [← hrk0, ← hrk1,
    ksEvenStep_replicate key 0 (by omega), ksOddStep_replicate key 0 (by omega),
    ksEvenStep_replicate key 1 (by omega), ksOddStep_replicate key 1 (by omega),
    ksEvenStep_replicate key 2 (by omega), ksOddStep_replicate key 2 (by omega),
    ksEvenStep_replicate key 3 (by omega), ksOddStep_replicate key 3 (by omega),
    ksEvenStep_replicate key 4 (by omega), ksOddStep_replicate key 4 (by omega),
    ksEvenStep_replicate key 5 (by omega), ksOddStep_replicate key 5 (by omega),
    ksEvenStep_replicate key 6 (by omega)]

/-- Round-key 0 of `aes256KeyScheduleFs` is the un-negated, un-shifted `roundKey w 0`. -/
theorem aes256KeyScheduleFs_rk0 {key : List (BitVec 8)} (hkey : key.length = 32) :
    (aes256KeyScheduleFs key).rk0 =
      bitslice (Blocks4.replicate (roundKey (expandKey256 key) 0)) := by
  rw [aes256KeyScheduleFs_eq hkey]

/-- Round-keys `1..13` of `aes256KeyScheduleFs` carry `subBytesNots` and `invShiftRowsPow (r % 4)`. -/
theorem aes256KeyScheduleFs_getRound {key : List (BitVec 8)} (hkey : key.length = 32)
    {r : Nat} (hr1 : 1 ≤ r) (hr13 : r ≤ 13) :
    (aes256KeyScheduleFs key).getRound r =
      subBytesNots (bitslice (Blocks4.replicate
        (invShiftRowsPow (r % 4) (roundKey (expandKey256 key) r)))) := by
  rw [aes256KeyScheduleFs_eq hkey]
  match r, hr1, hr13 with
  | 1, _, _ | 5, _, _ | 9, _, _ | 13, _, _ => simp only [FsKeys256.getRound]; rw [invShiftRows1_bitslice]; rfl
  | 2, _, _ | 6, _, _ | 10, _, _ => simp only [FsKeys256.getRound]; rw [invShiftRows2_bitslice]; rfl
  | 3, _, _ | 7, _, _ | 11, _, _ => simp only [FsKeys256.getRound]; rw [invShiftRows3_bitslice]; rfl
  | 4, _, _ | 8, _, _ | 12, _, _ =>
    simp only [FsKeys256.getRound, Nat.reduceMod, invShiftRowsPow]
    rw [shiftRowsPow_zero (length_roundKey (expandKey256 key) _)]
  | 0, hr1, _ => omega | _ + 14, _, hr13 => omega

/-- Round-key 14 of `aes256KeyScheduleFs` carries `subBytesNots` at un-shifted parity 0. -/
theorem aes256KeyScheduleFs_rk14 {key : List (BitVec 8)} (hkey : key.length = 32) :
    (aes256KeyScheduleFs key).rk14 =
      subBytesNots (bitslice (Blocks4.replicate (roundKey (expandKey256 key) 14))) := by
  rw [aes256KeyScheduleFs_eq hkey]

/-! ## Per-Round-Parity Equivalence for `aes256EncryptFs` and `aes256DecryptFs` -/

private theorem blocks4_map_ext (bs : Blocks4) {f g : State → State}
    (h : ∀ s, f s = g s) : bs.map f = bs.map g := by
  dsimp only [Blocks4.map]; rw [h, h, h, h]

private theorem zipWith_replicate_right (f : State → State → State) (bs : Blocks4) (rk : State) :
    bs.zipWith f (Blocks4.replicate rk) = bs.map (fun b => f b rk) := rfl

private theorem blocks4_map_map (f g : State → State) (bs : Blocks4) :
    (bs.map g).map f = bs.map (fun b => f (g b)) := rfl

private def encLoop (w : List Word) (n : Nat) (s0 : State) : State :=
  Fin.foldl n (fun s (r : Fin n) =>
    addRoundKey (mixColumns (shiftRows (subBytes s))) (roundKey w (r.val + 1))) s0

private theorem encLoop_succ (w : List Word) (n : Nat) (s0 : State) :
    encLoop w (n + 1) s0 =
      addRoundKey (mixColumns (shiftRows (subBytes (encLoop w n s0)))) (roundKey w (n + 1)) := by
  unfold encLoop; rw [Fin.foldl_succ_last]; rfl

private theorem length_encLoop (w : List Word) (n : Nat) {s0 : State} (hs0 : s0.length = 16) :
    (encLoop w n s0).length = 16 := by
  cases n with | zero => simpa [encLoop] using hs0 | succ n => rw [encLoop_succ]; exact length_addRoundKey _ _

private theorem enc_parity_step (n : Nat) {s : State} (hs : s.length = 16) :
    subBytes (invShiftRowsPow (n % 4) s) = invShiftRowsPow ((n + 1) % 4) (shiftRows (subBytes s)) := by
  simp only [← shiftRowsPow_one (subBytes s), invShiftRowsPow]
  rw [shiftRowsPow_shiftRowsPow,
    show (((4 - ((n + 1) % 4) % 4) % 4) + 1) % 4 = (4 - (n % 4) % 4) % 4 from by omega,
    ← shiftRowsPow_subBytes _ hs]

/-- 4-lane equivalence of `aes256EncryptFs` with FIPS 197 `aes256Cipher` (zero round unrolling). -/
theorem aes256EncryptFs_eq {key : List (BitVec 8)} (hkey : key.length = 32)
    {blocks : Blocks4} (hblocks : Blocks4.Wf blocks) :
    aes256EncryptFs (aes256KeyScheduleFs key) blocks = blocks.map (aes256Cipher key) := by
  let w := expandKey256 key; let rkeys := aes256KeyScheduleFs key
  let st0 := addRoundKeyFs (bitslice blocks) rkeys.rk0
  have hloop : ∀ (n : Nat), n ≤ 13 →
      (List.range n).foldl (fun st i => encRoundFs rkeys (i + 1) st) st0 =
        bitslice (blocks.map (fun b =>
          invShiftRowsPow (n % 4) (encLoop w n (addRoundKey b (roundKey w 0))))) := by
    intro n hn
    induction n with
    | zero =>
      simp only [List.range_zero, List.foldl_nil, st0, rkeys, aes256KeyScheduleFs_rk0 hkey,
        addRoundKeyFs_bitslice, zipWith_replicate_right]; rfl
    | succ n ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega)]
      dsimp only [encRoundFs]
      rw [show rkeys.getRound (n + 1) = subBytesNots (bitslice (Blocks4.replicate
            (invShiftRowsPow ((n + 1) % 4) (roundKey w (n + 1))))) from
            aes256KeyScheduleFs_getRound hkey (by omega) hn,
        addRoundKeyFs_subBytesNots_swap, ← mixColumnsQ_subBytesNots _ (by omega),
        subBytesNots_subBytesFs_bitslice (Blocks4.wf_map (fun _ _ => length_invShiftRowsPow _ _) hblocks),
        blocks4_map_map,
        show blocks.map (fun b => subBytes (invShiftRowsPow (n % 4)
              (encLoop w n (addRoundKey b (roundKey w 0))))) =
            (blocks.map (fun b => shiftRows (subBytes (encLoop w n (addRoundKey b (roundKey w 0)))))).map
              (invShiftRowsPow ((n + 1) % 4)) from by
          rw [blocks4_map_map]
          exact blocks4_map_ext blocks fun b =>
            enc_parity_step n (length_encLoop w n (length_addRoundKey _ _)),
        mixColumnsQ_bitslice ((n + 1) % 4) (by omega), addRoundKeyFs_bitslice,
        zipWith_replicate_right, blocks4_map_map, blocks4_map_map]
      congr 1; exact blocks4_map_ext blocks fun b => by
        dsimp only [invShiftRowsPow]; rw [← shiftRowsPow_addRoundKey, ← encLoop_succ]
  unfold aes256EncryptFs; dsimp only
  change invBitslice (addRoundKeyFs (subBytesFs (shiftRows2
      ((List.range 13).foldl (fun st i => encRoundFs rkeys (i + 1) st) st0))) rkeys.rk14) = _
  rw [hloop 13 (by omega), shiftRows2_bitslice, blocks4_map_map,
    show rkeys.rk14 = subBytesNots (bitslice (Blocks4.replicate (roundKey w 14))) from
      aes256KeyScheduleFs_rk14 hkey,
    addRoundKeyFs_subBytesNots_swap,
    subBytesNots_subBytesFs_bitslice (Blocks4.wf_map (fun _ _ => length_shiftRowsPow _ _) hblocks),
    blocks4_map_map, addRoundKeyFs_bitslice, zipWith_replicate_right, blocks4_map_map,
    show blocks.map (fun b => addRoundKey (subBytes (shiftRowsPow 2 (invShiftRowsPow (13 % 4)
        (encLoop w 13 (addRoundKey b (roundKey w 0)))))) (roundKey w 14)) =
        blocks.map (aes256Cipher key) from blocks4_map_ext blocks fun b => by
      have hs := length_encLoop w 13 (length_addRoundKey b (roundKey w 0))
      rw [show invShiftRowsPow (13 % 4) _ = shiftRowsPow 3 _ from rfl, shiftRowsPow_shiftRowsPow,
        show (2 + 3) % 4 = 1 from rfl, ← shiftRowsPow_subBytes 1 hs, shiftRowsPow_one]; rfl,
    invBitslice_bitslice (Blocks4.wf_map (fun _ _ => length_aes256Cipher key _) hblocks)]

private def decLoop (w : List Word) (n : Nat) (s0 : State) : State :=
  Fin.foldl n (fun s (j : Fin n) =>
    invMixColumns (addRoundKey (invSubBytes (invShiftRows s)) (roundKey w (13 - j.val)))) s0

private def decState (w : List Word) (n : Nat) (b : State) : State :=
  invSubBytes (invShiftRows (decLoop w n (addRoundKey b (roundKey w 14))))

private theorem decState_succ (w : List Word) (n : Nat) (b : State) :
    decState w (n + 1) b =
      invSubBytes (invShiftRows (invMixColumns (addRoundKey (decState w n b)
        (roundKey w (13 - n))))) := by
  unfold decState decLoop; rw [Fin.foldl_succ_last]; rfl

private theorem dec_parity_step {r : Nat} (hr : 1 ≤ r) {s : State} (hs : s.length = 16) :
    invSubBytes (invShiftRowsPow (r % 4) s) =
      invShiftRowsPow ((r - 1) % 4) (invSubBytes (invShiftRows s)) := by
  simp only [← invShiftRowsPow_one s, invShiftRowsPow]
  rw [← shiftRowsPow_invSubBytes _ hs, ← shiftRowsPow_invSubBytes _ hs, shiftRowsPow_shiftRowsPow]
  change shiftRowsPow _ (invSubBytes s) = shiftRowsPow ((((4 - ((r - 1) % 4) % 4) % 4) + 3) % 4) _
  rw [show (((4 - ((r - 1) % 4) % 4) % 4) + 3) % 4 = (4 - (r % 4) % 4) % 4 from by omega]

/-- 4-lane equivalence of `aes256DecryptFs` with FIPS 197 `aes256InvCipher` (zero round unrolling). -/
theorem aes256DecryptFs_eq {key : List (BitVec 8)} (hkey : key.length = 32)
    {blocks : Blocks4} (hblocks : Blocks4.Wf blocks) :
    aes256DecryptFs (aes256KeyScheduleFs key) blocks = blocks.map (aes256InvCipher key) := by
  let w := expandKey256 key; let rkeys := aes256KeyScheduleFs key
  let st0 := invShiftRows2 (invSubBytesFs (addRoundKeyFs (bitslice blocks) rkeys.rk14))
  have hloop : ∀ (n : Nat), n ≤ 13 →
      (List.range n).foldl (fun st i => decRoundFs rkeys (13 - i) st) st0 =
        bitslice (blocks.map (fun b => invShiftRowsPow ((13 - n) % 4) (decState w n b))) := by
    intro n hn
    induction n with
    | zero =>
      simp only [List.range_zero, List.foldl_nil, st0, rkeys, aes256KeyScheduleFs_rk14 hkey,
        addRoundKeyFs_subBytesNots_right, addRoundKeyFs_bitslice, zipWith_replicate_right,
        invSubBytesFs_subBytesNots_bitslice (Blocks4.wf_map (fun _ _ => length_addRoundKey _ _) hblocks),
        invShiftRows2_bitslice, blocks4_map_map]; rfl
    | succ n ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega)]
      dsimp only [decRoundFs]
      rw [show rkeys.getRound (13 - n) = subBytesNots (bitslice (Blocks4.replicate
            (invShiftRowsPow ((13 - n) % 4) (roundKey w (13 - n))))) from
            aes256KeyScheduleFs_getRound hkey (by omega) (by omega),
        addRoundKeyFs_subBytesNots_right, addRoundKeyFs_bitslice, zipWith_replicate_right,
        blocks4_map_map,
        show blocks.map (fun b => addRoundKey (invShiftRowsPow ((13 - n) % 4) (decState w n b))
              (invShiftRowsPow ((13 - n) % 4) (roundKey w (13 - n)))) =
            (blocks.map (fun b => addRoundKey (decState w n b) (roundKey w (13 - n)))).map
              (invShiftRowsPow ((13 - n) % 4)) from by
          rw [blocks4_map_map]
          exact blocks4_map_ext blocks fun b => (shiftRowsPow_addRoundKey _ _ _).symm,
        invMixColumnsQ_subBytesNots _ (by omega), invMixColumnsQ_bitslice ((13 - n) % 4) (by omega),
        blocks4_map_map,
        invSubBytesFs_subBytesNots_bitslice (Blocks4.wf_map (fun _ _ => length_invShiftRowsPow _ _) hblocks),
        blocks4_map_map]
      congr 1; exact blocks4_map_ext blocks fun b => by
        rw [dec_parity_step (r := 13 - n) (by omega) (length_invMixColumns _),
          show 13 - n - 1 = 13 - (n + 1) from by omega, ← decState_succ]
  unfold aes256DecryptFs; dsimp only
  change invBitslice (addRoundKeyFs
      ((List.range 13).foldl (fun st i => decRoundFs rkeys (13 - i) st) st0) rkeys.rk0) = _
  rw [hloop 13 (by omega),
    show rkeys.rk0 = bitslice (Blocks4.replicate (roundKey w 0)) from aes256KeyScheduleFs_rk0 hkey,
    addRoundKeyFs_bitslice, zipWith_replicate_right, blocks4_map_map,
    show blocks.map (fun b => addRoundKey (invShiftRowsPow ((13 - 13) % 4) (decState w 13 b))
        (roundKey w 0)) = blocks.map (aes256InvCipher key) from blocks4_map_ext blocks fun b => by
      dsimp only [Nat.sub_self, Nat.zero_mod, invShiftRowsPow]
      rw [shiftRowsPow_zero (by simp [decState])]; rfl,
    invBitslice_bitslice (Blocks4.wf_map (fun _ _ => length_aes256InvCipher key _) hblocks)]

/-! ## Little-Endian `CBC.AesKey` / `CBC.Block` Corollaries -/

private theorem extractLsb'_bytesToKey32 (bs : List (BitVec 8)) (j : Nat)
    (hj : j < bs.length) (h32 : j < 32) :
    (bytesToKey32 bs).extractLsb' (8 * j) 8 = bs[j] := by
  induction bs generalizing j with
  | nil => simp at hj
  | cons b rest ih =>
    cases j with
    | zero =>
      refine BitVec.eq_of_getLsbD_eq fun i hi => ?_
      simp [bytesToKey32, hi, show i < 256 from by omega]
    | succ j =>
      have hstep : ((bytesToKey32 rest <<< 8) ||| b.zeroExtend 256).extractLsb' (8 * (j + 1)) 8 =
          (bytesToKey32 rest).extractLsb' (8 * j) 8 := by
        refine BitVec.eq_of_getLsbD_eq fun i hi => ?_
        simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
          BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.zeroExtend, BitVec.getLsbD_setWidth,
          BitVec.getLsbD_of_ge b _ (by omega : 8 ≤ 8 * (j + 1) + i),
          show ¬ (8 * (j + 1) + i < 8) from by omega, show 8 * (j + 1) + i < 256 from by omega,
          show 8 * (j + 1) + i - 8 = 8 * j + i from by omega, decide_false, Bool.not_false,
          Bool.and_false, Bool.or_false]
      exact hstep.trans (ih j (by simpa using hj) (by omega))

/-- `keyToBytes32` inverts `bytesToKey32` on every 32-byte key buffer. -/
theorem keyToBytes32_bytesToKey32 {bs : List (BitVec 8)} (h : bs.length = 32) :
    keyToBytes32 (bytesToKey32 bs) = bs := by
  refine List.ext_getElem (by simp [keyToBytes32, h]) fun j _ h2 => ?_
  simp only [keyToBytes32, List.getElem_ofFn]
  exact extractLsb'_bytesToKey32 bs j h2 (by omega)

@[simp] theorem length_keyToBytes32 (k : AesKey) : (keyToBytes32 k).length = 32 := by
  simp [keyToBytes32]

@[simp] theorem length_blockToBytesLE (b : Block) : (blockToBytesLE b).length = 16 := by
  simp [blockToBytesLE]

/-- 4-block LE corollary for `aes256EncryptFs`. -/
theorem aes256EncryptFs_le {keyBytes : List (BitVec 8)} (hkey : keyBytes.length = 32)
    (b0 b1 b2 b3 : Block) :
    aes256EncryptFs (aes256KeyScheduleFs keyBytes)
      ⟨blockToBytesLE b0, blockToBytesLE b1, blockToBytesLE b2, blockToBytesLE b3⟩ =
      ⟨blockToBytesLE (aes256Enc (bytesToKey32 keyBytes) b0),
       blockToBytesLE (aes256Enc (bytesToKey32 keyBytes) b1),
       blockToBytesLE (aes256Enc (bytesToKey32 keyBytes) b2),
       blockToBytesLE (aes256Enc (bytesToKey32 keyBytes) b3)⟩ := by
  rw [aes256EncryptFs_eq hkey (by simp [Blocks4.Wf])]
  simp [Blocks4.map, aes256Enc, keyToBytes32_bytesToKey32 hkey,
    blockToBytesLE_bytesToBlock _ (length_aes256Cipher keyBytes _)]

/-- Single-block LE corollary for `aes256EncryptFs`. -/
theorem bytesToBlock_b0_aes256EncryptFs {keyBytes : List (BitVec 8)} (hkey : keyBytes.length = 32)
    (b : Block) {s1 s2 s3 : State} (hs1 : s1.length = 16) (hs2 : s2.length = 16)
    (hs3 : s3.length = 16) :
    bytesToBlock ((aes256EncryptFs (aes256KeyScheduleFs keyBytes)
      ⟨blockToBytesLE b, s1, s2, s3⟩).b0) = aes256Enc (bytesToKey32 keyBytes) b := by
  rw [aes256EncryptFs_eq hkey ⟨length_blockToBytesLE b, hs1, hs2, hs3⟩]
  simp [Blocks4.map, aes256Enc, keyToBytes32_bytesToKey32 hkey]

/-- 4-block LE corollary for `aes256DecryptFs`. -/
theorem aes256DecryptFs_le {keyBytes : List (BitVec 8)} (hkey : keyBytes.length = 32)
    (b0 b1 b2 b3 : Block) :
    aes256DecryptFs (aes256KeyScheduleFs keyBytes)
      ⟨blockToBytesLE b0, blockToBytesLE b1, blockToBytesLE b2, blockToBytesLE b3⟩ =
      ⟨blockToBytesLE (aes256Dec (bytesToKey32 keyBytes) b0),
       blockToBytesLE (aes256Dec (bytesToKey32 keyBytes) b1),
       blockToBytesLE (aes256Dec (bytesToKey32 keyBytes) b2),
       blockToBytesLE (aes256Dec (bytesToKey32 keyBytes) b3)⟩ := by
  rw [aes256DecryptFs_eq hkey (by simp [Blocks4.Wf])]
  simp [Blocks4.map, aes256Dec, keyToBytes32_bytesToKey32 hkey,
    blockToBytesLE_bytesToBlock _ (length_aes256InvCipher keyBytes _)]

/-- Single-block LE corollary for `aes256DecryptFs`. -/
theorem bytesToBlock_b0_aes256DecryptFs {keyBytes : List (BitVec 8)} (hkey : keyBytes.length = 32)
    (b : Block) {s1 s2 s3 : State} (hs1 : s1.length = 16) (hs2 : s2.length = 16)
    (hs3 : s3.length = 16) :
    bytesToBlock ((aes256DecryptFs (aes256KeyScheduleFs keyBytes)
      ⟨blockToBytesLE b, s1, s2, s3⟩).b0) = aes256Dec (bytesToKey32 keyBytes) b := by
  rw [aes256DecryptFs_eq hkey ⟨length_blockToBytesLE b, hs1, hs2, hs3⟩]
  simp [Blocks4.map, aes256Dec, keyToBytes32_bytesToKey32 hkey]

end LibsignalBinary.Proofs.HookDischarge.CryptoAes.Fixslice64.Equiv
