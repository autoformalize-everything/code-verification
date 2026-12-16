/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Crypto.Aes.CbcDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
import ProofLib.ABI.V2
import ProofLib.IPM
import ProofLib.VDec.IR.BV
import ProofLib.VDec.V2
import GeneratedLean.VDec.Aes256CbcDecryptDecomp
import LibsignalBinary.Proofs.Crypto.V2Helpers
import LibsignalBinary.Proofs.Crypto.Aes.CbcV2Helpers

/-! # Hardware ARMv8 AES-256-CBC Decryption (`LibsignalBinary.Proofs.Crypto.Aes.CbcDec`) -/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Aes.CbcDec

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp SepPersistent Dfrac AbiSpec AbiCallOk Entails emp ptsTo ptsToUninit
  ptsToU8 ptsToU64 ptsToU128 sepConj_assoc ptsTo_append ptsTo_nil ptsToUninit_zero)
open AtomSep.ObjLink (LinkPlacement)
open AtomSep.ABI.V2 (CallSig FnSpecAt)
open AtomSep.IPM (ptsTo_reclaim_len)
open AtomSep.IPM.EnvsEntails (ptsToUninit_merge_entails)
open VDec.IR (AllocaId AllocaBaseBoundsMod16Ok Val evalSimdThreeSameVal)
open VDec.Lift (FrameLayout)
open VDec.V2 (CallCfg wpBlock)
open VerifiedLibraries.Mallocng (MallocngIface freeBlockBudgetSpec)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost freePhysRefund)
open VerifiedLibraries.MuslRust (ErrnoOwn MuslRustLeavesPlacement MuslRustLeavesCtx memcpyUninitSpec)
open VerifiedLibraries.RustStd (rustAllocZeroedSym rustDeallocSym rustNoAllocShimSym
  rustNoAllocShimSpec rdlAllocZeroedSpec rdlAllocSpec callocNonOomSpec)
open CryptoGames.AES256 (aes256Dec)
open CryptoGames.CBC (blockToBytesLE bytesToBlock pkcs7Unpad)
open CryptoGames.HKDF (bytesToKey32)
open CryptoGames.LibsignalSession (aesCbcDecrypt)
open CryptoVerification.LibsignalAesCbc (bytesToKey)
open LibsignalBinary.Generated.Protocol (
  lanon_b2e906ae7460179022d5dd0225b3d3a2_77AtomId
  lanon_b2e906ae7460179022d5dd0225b3d3a2_78AtomId
  rINvNtNtCsb7bNH8B6C8Z_3aes5armv86encdec11decrypt_parKjf_INtNtCsiLq4j3OfiVB_7typenum4uint4UIntIBT_IBT_IBT_IBT_NtBV_5UTermNtNtBX_3bit2B1ENtB1W_2B0EB29_EB29_EB1U_EECs9gJywVhUl3q_13signal_cryptoAtomId
  rINvNtNtCsb7bNH8B6C8Z_3aes5armv86encdec7decryptKjf_ECs9gJywVhUl3q_13signal_cryptoAtomId)
open GeneratedLean.VDec.Aes256CbcDecryptDecomp (aes256CbcDecryptMachCFG aes256CbcDecryptHints
  aes256CbcDecryptIR aes256CbcDecrypt_decompiled aes256CbcDecrypt_all64
  aes256CbcDecrypt_ir_0 aes256CbcDecrypt_ir_1 aes256CbcDecrypt_ir_2 aes256CbcDecrypt_ir_3
  aes256CbcDecrypt_ir_4 aes256CbcDecrypt_ir_6 aes256CbcDecrypt_ir_7 aes256CbcDecrypt_ir_8
  aes256CbcDecrypt_ir_9 aes256CbcDecrypt_ir_10 aes256CbcDecrypt_ir_11 aes256CbcDecrypt_ir_12
  aes256CbcDecrypt_ir_13 aes256CbcDecrypt_ir_14 aes256CbcDecrypt_ir_15 aes256CbcDecrypt_ir_16
  aes256CbcDecrypt_ir_17 aes256CbcDecrypt_ir_18 aes256CbcDecrypt_ir_19 aes256CbcDecrypt_ir_20
  aes256CbcDecrypt_ir_21 aes256CbcDecrypt_ir_22 aes256CbcDecrypt_ir_30 aes256CbcDecrypt_ir_39
  aes256CbcDecrypt_ir_40 aes256CbcDecrypt_ir_41 aes256CbcDecrypt_ir_42 aes256CbcDecrypt_ir_43
  aes256CbcDecrypt_ir_44 aes256CbcDecrypt_ir_45)
open LibsignalBinary.Proofs.HookDischarge.CryptoAes.Armv8.Defs (armv8ExpandKey armv8InvExpandedKeys
  roundKeys15At roundKeys15Bytes blocks17At bytesToU128LE u128ToBytesLE)
open LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures (featuresAesStorageSym featuresAesInitInnerSym
  AesHwStorageInv featuresAesInitInnerHwSpec)
open LibsignalBinary.Proofs.Crypto.Aes.Armv8ExpandBase (leBytes128_eq_u128ToBytesLE
  u128ToBytesLE_length u128ToBytesLE_bytesToU128LE roundKeys15Bytes_length roundKeys15At_eq_ptsTo
  armv8InvExpandedKeys15UninitSpec dropDecryptorHwUninitSpec)
open LibsignalBinary.Proofs.Crypto.Aes.Armv8Block (armv8_decrypt15_aes256Dec_inplace_ok
  armv8_decrypt_par17_aes256Dec_inplace_ok)
open LibsignalBinary.Proofs.Crypto.Aes.CbcDefs (aes256CbcDecryptSym aes256CbcDecryptAtom
  AesCbcPlacement AesCbcHwCtx bytesToKey_eq_bytesToKey32 u128ToBytesLE_eq_blockToBytesLE
  bytesToU128LE_eq_bytesToBlock length_blockToBytesLE aesCbcDecrypt_of_badLen
  aesCbcDecrypt_of_aligned cbcChainAt cbcChainAt_zero cbcChainAt_succ cbcChainAt_length
  cbcPrefixBytes cbcPrefixBytes_zero cbcPrefixBytes_full cbcPrefixBytes_length cbcPrefixBytes_step1
  pkcs7Unpad_of_bad_last pkcs7Unpad_of_mismatch pkcs7Unpad_of_all_eq AesCbcDecResultOwn
  aes256CbcDecryptHw1Spec aes256CbcDecryptSpec)
open LibsignalBinary.Proofs.Crypto.V2Helpers (gprLocs_0 gprLocs_1 gprLocs_2 gprLocs_3
  cCallSpec fnSpec_c fnSpec_atom_c shim_fnSpec vdec_simdEor16b wpOpsG_append wpOpsG_framed
  wpOpsG_split ptsToUninit_split2_add ptsTo_take_drop_eq alloca_off_le_of_va alloca_add_mod16
  uninitChunks ptsToUninit_eq_chunks ptsToUninit_zero_eq_chunks bv_sub_one_ofNat bv_add_one_ofNat
  bv_ofNat_eq_zero chk_c_of)
open LibsignalBinary.Proofs.Crypto.Aes.CbcV2Helpers (rdlAllocUninitSpec
  abiCallOk_rdlAllocUninit_of_zeroed expandKeyVoidSpec musl_memcpy_uninit_ok spec_memcpy_v2
  spec_expandKey_v2 spec_invKeys_v2 spec_dropDec_v2 spec_initInner_v2 spec_alloc_v2
  aes960Bytes keys480_length aes960Bytes_length keys480_merge aes960_merge iv_append_merge
  ptsTo_eq_ptsToU128 and_mod16_eq lsr4_eq lsl4_eq aligned16_or_eq_add not_sub_hi_of_le
  not_sub_cc_of_le bv_ofNat_ne_of_ne not_sub_ne_false_of_ne qPts u16Pts roundKeys15At_add blocks17At_add
  liftFn_abiCallOk_v2_sret6_mod16)
open scoped LibsignalBinary.Proofs.Crypto.Aes.CbcV2Helpers
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx RuntimeSatisfiesModule)

attribute [local irreducible] aes256Dec armv8ExpandKey armv8InvExpandedKeys

/-! ## 1. Pure BitVec & 17-Block Helpers -/

private theorem div17_magic_bv {n : Nat} (hmod : n % 16 = 0) (hlt : n < 2 ^ 63) :
    BitVec.truncate 64
      ((BitVec.zeroExtend 128 (BitVec.ofNat 64 n) *
        BitVec.zeroExtend 128 (0xf0f0f0f0f0f0f0f1#64 : BitVec 64)) >>> 64) >>> 8 =
      BitVec.ofNat 64 (n / 16 / 17) := by
  have h1 : 0xf0f0f0f0f0f0f0f1 < 2 ^ 64 := by decide
  have hmul : n * 0xf0f0f0f0f0f0f0f1 < 2 ^ 128 :=
    Nat.lt_trans (Nat.mul_lt_mul'' hlt h1) (by decide : 2 ^ 63 * 2 ^ 64 < 2 ^ 128)
  have hdiv : n * 0xf0f0f0f0f0f0f0f1 / 2 ^ 64 < 2 ^ 64 :=
    Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq hmul (by decide))
  have hnat : ((16 * (n / 16)) * 0xf0f0f0f0f0f0f0f1 / 2 ^ 64) / 256 = n / 16 / 17 := by
    rw [Nat.div_div_eq_div_mul]; omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_mul,
    BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : n < 2 ^ 128), Nat.mod_eq_of_lt h1,
    Nat.mod_eq_of_lt (by decide : 0xf0f0f0f0f0f0f0f1 < 2 ^ 128), Nat.mod_eq_of_lt hmul,
    Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt hdiv,
    Nat.mod_eq_of_lt (by omega : n / 16 / 17 < 2 ^ 64), show (2 : Nat) ^ 8 = 256 from rfl,
    ← hnat, show 16 * (n / 16) = n by omega]

private def bytesToBlocks17 (bs : List (BitVec 8)) : Vector (BitVec 128) 17 :=
  Vector.ofFn fun i : Fin 17 => bytesToU128LE ((bs.drop (16 * i.val)).take 16)

private def blocks17Bytes (v : Vector (BitVec 128) 17) : List (BitVec 8) :=
  (v.toList.map u128ToBytesLE).flatten

private theorem blocks17_toList_eq (v : Vector (BitVec 128) 17) :
    v.toList = [v[0], v[1], v[2], v[3], v[4], v[5], v[6], v[7], v[8], v[9],
      v[10], v[11], v[12], v[13], v[14], v[15], v[16]] :=
  List.ext_getElem (by simp) fun i hi1 _ => by
    have hi : i < 17 := by simpa using hi1
    simp only [Vector.getElem_toList]; interval_cases i <;> rfl

private theorem blocks17Bytes_length (v : Vector (BitVec 128) 17) : (blocks17Bytes v).length = 272 := by
  simp [blocks17Bytes, blocks17_toList_eq, u128ToBytesLE_length]

private theorem blocks17At_eq_ptsTo (ptr : BitVec 64) (dq : Dfrac) (v : Vector (BitVec 128) 17) :
    blocks17At ptr dq v = ptsTo ptr dq (blocks17Bytes v) := by
  dsimp only [blocks17Bytes, blocks17At, ptsToU128]; rw [blocks17_toList_eq]
  simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
    leBytes128_eq_u128ToBytesLE]
  iterate 16 rw [ptsTo_append (by simp [u128ToBytesLE_length]), u128ToBytesLE_length]
  simp only [BitVec.add_assoc]; rfl

private theorem blocks17Bytes_bytesToBlocks17 {bs : List (BitVec 8)} (h : bs.length = 272) :
    blocks17Bytes (bytesToBlocks17 bs) = bs := by
  simp only [blocks17Bytes, bytesToBlocks17, blocks17_toList_eq, Vector.getElem_ofFn,
    Nat.reduceMul, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
  repeat rw [u128ToBytesLE_bytesToU128LE (by simp [h])]
  have hsplit (n : Nat) : (bs.drop n).take 16 ++ bs.drop (n + 16) = bs.drop n := by
    rw [← List.drop_drop, List.take_append_drop]
  rw [← List.append_nil ((bs.drop 256).take 16), ← List.drop_eq_nil_of_le (by omega : bs.length ≤ 272)]
  simp only [hsplit]; rfl

private theorem ptsTo_272_eq_blocks17At {ptr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    (h : bs.length = 272) : ptsTo ptr dq bs = blocks17At ptr dq (bytesToBlocks17 bs) := by
  rw [blocks17At_eq_ptsTo, blocks17Bytes_bytesToBlocks17 h]

private theorem ptsTo_split_chunk {ctPtr : BitVec 64} {dqCt : Dfrac} {ct : List (BitVec 8)} {w k : Nat}
    (hk : w * (k + 1) ≤ ct.length) (hbnd : ct.length < 2 ^ 63) :
    ptsTo ctPtr dqCt ct = (ptsTo ctPtr dqCt (ct.take (w * k)) ∗
      ptsTo (ctPtr + BitVec.ofNat 64 (w * k)) dqCt ((ct.drop (w * k)).take w) ∗
      ptsTo (ctPtr + BitVec.ofNat 64 (w * (k + 1))) dqCt (ct.drop (w * (k + 1)))) := by
  have hmul : w * (k + 1) = w * k + w := Nat.mul_succ w k
  rw [ptsTo_take_drop_eq ctPtr dqCt ct (k := w * k) (by omega) (by omega),
    ptsTo_take_drop_eq (ctPtr + BitVec.ofNat 64 (w * k)) dqCt (ct.drop (w * k))
      (k := w) (by simp; omega) (by simp; omega),
    List.drop_drop, BitVec.add_assoc, ← BitVec.ofNat_add, ← hmul]

private theorem ptsTo_split_block16 {ctPtr : BitVec 64} {dqCt : Dfrac} {ct : List (BitVec 8)} {m : Nat}
    (hm : 16 * (m + 1) ≤ ct.length) (hbnd : ct.length < 2 ^ 63) :
    ptsTo ctPtr dqCt ct = (ptsTo ctPtr dqCt (ct.take (16 * m)) ∗
      ptsTo (ctPtr + BitVec.ofNat 64 (16 * m)) dqCt (leBytes128 (bytesToU128LE ((ct.drop (16 * m)).take 16))) ∗
      ptsTo (ctPtr + BitVec.ofNat 64 (16 * (m + 1))) dqCt (ct.drop (16 * (m + 1)))) := by
  rw [ptsTo_split_chunk (w := 16) hm hbnd, leBytes128_eq_u128ToBytesLE,
    u128ToBytesLE_bytesToU128LE (by simp; omega)]

private def cbcPar17PlainVec (keyBytes : List (BitVec 8)) (prev0 : BitVec 128)
    (cVec : Vector (BitVec 128) 17) : Vector (BitVec 128) 17 :=
  Vector.ofFn fun j : Fin 17 =>
    aes256Dec (bytesToKey32 keyBytes) cVec[j.val] ^^^ (if j.val = 0 then prev0 else cVec[j.val - 1])

private theorem cbcPrefixBytes_step17 (keyBytes ivBytes ct : List (BitVec 8)) {k : Nat}
    (hiv : ivBytes.length = 16) (hk : 17 * (k + 1) ≤ ct.length / 16) :
    let cVec := bytesToBlocks17 ((ct.drop (272 * k)).take 272)
    let prev0 := bytesToU128LE (cbcChainAt ivBytes ct (17 * k))
    cbcPrefixBytes keyBytes ivBytes ct (17 * k) ++ blocks17Bytes (cbcPar17PlainVec keyBytes prev0 cVec) =
      cbcPrefixBytes keyBytes ivBytes ct (17 * (k + 1)) := by
  dsimp only
  set cVec := bytesToBlocks17 ((ct.drop (272 * k)).take 272)
  set prev0 := bytesToU128LE (cbcChainAt ivBytes ct (17 * k))
  have hcElem (j : Nat) (hj : j < 17) :
      cVec[j] = bytesToBlock ((ct.drop (16 * (17 * k + j))).take 16) := by
    simp only [cVec, bytesToBlocks17, Vector.getElem_ofFn, List.drop_take, List.drop_drop, List.take_take,
      show min 16 (272 - 16 * j) = 16 by omega, show 272 * k + 16 * j = 16 * (17 * k + j) by omega]
    exact bytesToU128LE_eq_bytesToBlock (by simp; omega)
  have hrec : ∀ (m : Nat), m ≤ 17 →
      cbcPrefixBytes keyBytes ivBytes ct (17 * k) ++
        ((List.range m).map fun j => blockToBytesLE (cbcPar17PlainVec keyBytes prev0 cVec)[j]!).flatten =
        cbcPrefixBytes keyBytes ivBytes ct (17 * k + m) := by
    intro m; induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      rw [List.range_succ, List.map_append, List.map_singleton, List.flatten_append,
        List.flatten_singleton, ← List.append_assoc, ih (by omega), getElem!_pos _ m (by omega)]
      simp only [cbcPar17PlainVec, Vector.getElem_ofFn, hcElem m (by omega)]
      rw [show (if m = 0 then prev0 else cVec[m - 1]) = bytesToBlock (cbcChainAt ivBytes ct (17 * k + m)) by
        cases m with
        | zero => simp only [↓reduceIte, Nat.add_zero]; exact bytesToU128LE_eq_bytesToBlock (cbcChainAt_length hiv (by omega))
        | succ m' =>
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_one_sub_one, hcElem m' (by omega),
            show 17 * k + (m' + 1) = (17 * k + m') + 1 by omega, cbcChainAt_succ]]
      rw [cbcPrefixBytes_step1 keyBytes ivBytes ct (m := 17 * k + m) (by omega), Nat.add_assoc]
  have h17 := hrec 17 (le_refl 17)
  rw [show 17 * k + 17 = 17 * (k + 1) by omega] at h17
  rw [show blocks17Bytes (cbcPar17PlainVec keyBytes prev0 cVec) =
      ((List.range 17).map fun j => blockToBytesLE (cbcPar17PlainVec keyBytes prev0 cVec)[j]!).flatten by
    simp only [blocks17Bytes, blocks17_toList_eq, u128ToBytesLE_eq_blockToBytesLE,
      List.range, List.range.loop, List.map_cons, List.map_nil, getElem!_pos, Nat.reduceLT]]
  exact h17

private theorem cbcPar17_last_eq_chainAt (ivBytes ct : List (BitVec 8)) (k : Nat) :
    (bytesToBlocks17 ((ct.drop (272 * k)).take 272))[16] =
      bytesToU128LE (cbcChainAt ivBytes ct (17 * (k + 1))) := by
  simp only [bytesToBlocks17, Vector.getElem_ofFn, List.drop_take, List.drop_drop, List.take_take]
  rw [show min 16 (272 - 16 * 16) = 16 by decide, show 272 * k + 16 * 16 = 16 * (17 * k + 16) by omega,
    show 17 * (k + 1) = (17 * k + 16) + 1 by omega, cbcChainAt_succ]

private theorem bad_last_cc_iff (last : BitVec 8) :
    (!(AtomSep.addPState (BitVec.zeroExtend 32 last - 17#32) 16#32).c) =
      decide (¬ (1 ≤ last.toNat ∧ last.toNat ≤ 16)) := by revert last; decide

private theorem sub16_zext_eq :
    ∀ (b : BitVec 8), b.toNat ≤ 16 → 16#64 - BitVec.zeroExtend 64 b = BitVec.ofNat 64 (16 - b.toNat) := by
  decide

private theorem zext32_inj {a b : BitVec 8} (h : (a.zeroExtend 64).truncate 32 = b.zeroExtend 32) :
    a = b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simpa [hi, show i < 32 by omega, show i < 64 by omega] using congrArg (·.getLsbD i) h

private theorem ptsTo_split_byte_at {ptr : BitVec 64} {bs : List (BitVec 8)} {j : Nat}
    (hj : j < bs.length) (hbnd : ptr.toNat + bs.length ≤ 2 ^ 64) :
    ptsTo ptr .full bs = (ptsTo ptr .full (bs.take j) ∗
      ptsTo (ptr + BitVec.ofNat 64 j) .full [bs.getD j 0#8] ∗
      ptsTo (ptr + BitVec.ofNat 64 (j + 1)) .full (bs.drop (j + 1))) := by
  rw [ptsTo_take_drop_eq ptr .full bs (k := j) (by omega) (by omega),
    List.drop_eq_getElem_cons hj, ← List.singleton_append,
    ptsTo_append (by simp; omega), List.length_singleton, BitVec.add_assoc, ← BitVec.ofNat_add,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]

private theorem dec_sym12_eq :
    aes256CbcDecryptMachCFG.symSigs[12]? = some (.sym featuresAesStorageSym false, 0, 0) := rfl
private theorem dec_sym13_eq :
    aes256CbcDecryptMachCFG.symSigs[13]? = some (.atom lanon_b2e906ae7460179022d5dd0225b3d3a2_78AtomId 0, 0, 0) := rfl
private theorem dec_sym14_eq :
    aes256CbcDecryptMachCFG.symSigs[14]? = some (.atom lanon_b2e906ae7460179022d5dd0225b3d3a2_77AtomId 0, 0, 0) := rfl

/-! ## 2. Shared Context & Reflective Q-Word Block Proofs -/

private structure DecCtx (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] where
  heap : Nat → Nat → SepProp
  block : BitVec 64 → Nat → SepProp
  (sretPtr ctPtr keyPtr ivPtr : BitVec 64)
  (dqSt dqCt dqKey dqIv : Dfrac)
  (ct keyBytes ivBytes : List (BitVec 8))
  (maxReq physAvail slotsAvail allocStack deallocStack mcs : Nat)
  hc : ctx ⊢ AesCbcHwCtx pl
  hmemcpy : ∀ dq srcBs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs)
  hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec
  halloc : AbiCallOk onExit (pl.symAddr rustAllocZeroedSym) ctx
    (rdlAllocUninitSpec heap block maxReq physAvail slotsAvail allocStack)
  hdealloc : ∀ ptr p s, AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
    (freeBlockBudgetSpec heap block ptr ct.length p s deallocStack)
  (hkey : keyBytes.length = 32) (hiv : ivBytes.length = 16)
  (hct_pos : 0 < ct.length) (hct_mod : ct.length % 16 = 0) (hct_lt : ct.length < 2 ^ 63)
  (hct_max : ct.length ≤ maxReq) (hct_bnd : ctPtr.toNat + ct.length < 2 ^ 64)
  (hslots : mallocSlotsCost ct.length ≤ slotsAvail) (hphys : mallocPhysCost ct.length ≤ physAvail)
  (hmcs256 : 256 ≤ mcs) (hmcsAlloc : allocStack ≤ mcs) (hmcsDealloc : deallocStack ≤ mcs)

namespace DecCtx

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]

private abbrev cfg (D : DecCtx onExit pl ctx) : CallCfg :=
  CallCfg.ofFn pl aes256CbcDecryptMachCFG aes256CbcDecryptHints D.mcs .sysv

private abbrev ek (D : DecCtx onExit pl ctx) : Vector (BitVec 128) 15 := armv8ExpandKey D.keyBytes
private abbrev dk (D : DecCtx onExit pl ctx) : Vector (BitVec 128) 15 := armv8InvExpandedKeys D.ek
private abbrev numBlocks (D : DecCtx onExit pl ctx) : Nat := D.ct.length / 16
private abbrev q17 (D : DecCtx onExit pl ctx) : Nat := D.numBlocks / 17
private abbrev rem (D : DecCtx onExit pl ctx) : Nat := D.numBlocks - 17 * D.q17
private abbrev aes960 (D : DecCtx onExit pl ctx) (p : List (BitVec 8)) : List (BitVec 8) :=
  aes960Bytes D.keyBytes p

private abbrev SharedBase (D : DecCtx onExit pl ctx) (ab : AllocaId → BitVec 64)
    (rvAlloc : BitVec 64) (pad480 : List (BitVec 8)) : SepProp :=
  ptsTo (ab 0 + 2912#64) .full (roundKeys15Bytes D.ek) ∗ ptsTo (ab 0 + 3392#64) .full pad480 ∗
  ptsToUninit (ab 0 + 256#64) 976 ∗ ptsToUninit (ab 0 + 1504#64) 1168 ∗
  ptsToUninit (ab 0 + 2688#64) 224 ∗ ptsToUninit (ab 0 + 3888#64) 16 ∗
  D.block rvAlloc D.ct.length ∗
  D.heap (D.physAvail - mallocPhysCost D.ct.length) (D.slotsAvail - mallocSlotsCost D.ct.length) ∗
  ptsToU8 (pl.symAddr featuresAesStorageSym) D.dqSt 1#8 ∗ ptsToUninit D.sretPtr 24 ∗
  ptsTo D.keyPtr D.dqKey D.keyBytes ∗ ptsTo D.ivPtr D.dqIv D.ivBytes

private abbrev UnpadState (D : DecCtx onExit pl ctx) (ab : AllocaId → BitVec 64)
    (outPtr : BitVec 64) (decBs : List (BitVec 8)) : SepProp :=
  ctx ∗ ptsToUninit (ab 0) 2912 ∗ ptsToUninit (ab 0 + 2912#64) 976 ∗
  ptsToUninit (ab 0 + 3888#64) 16 ∗ ptsTo outPtr .full decBs ∗ D.block outPtr D.ct.length ∗
  D.heap (D.physAvail - mallocPhysCost D.ct.length) (D.slotsAvail - mallocSlotsCost D.ct.length) ∗
  ptsToU8 (pl.symAddr featuresAesStorageSym) D.dqSt 1#8 ∗ ptsToUninit D.sretPtr 24 ∗
  ptsTo D.ctPtr D.dqCt D.ct ∗ ptsTo D.keyPtr D.dqKey D.keyBytes ∗ ptsTo D.ivPtr D.dqIv D.ivBytes

private abbrev PostVal (D : DecCtx onExit pl ctx) (ab : AllocaId → BitVec 64) : SepProp :=
  (∃ₛ (pa' sa' : Nat),
      ⌜D.physAvail - mallocPhysCost D.ct.length ≤ pa' ∧
        D.slotsAvail - mallocSlotsCost D.ct.length ≤ sa'⌝ ∗
      (AesCbcDecResultOwn pl D.block D.sretPtr D.keyBytes D.ivBytes D.ct ∗
        ptsTo D.ctPtr D.dqCt D.ct ∗ ptsTo D.keyPtr D.dqKey D.keyBytes ∗
        ptsTo D.ivPtr D.dqIv D.ivBytes ∗
        ptsToU8 (pl.symAddr featuresAesStorageSym) D.dqSt 1#8 ∗ D.heap pa' sa')) ∗
    ptsToUninit (ab 0) 3904 ∗ emp

private abbrev PostOk (D : DecCtx onExit pl ctx) (ab : AllocaId → BitVec 64)
    (post : List Val → SepProp) : Prop := D.PostVal ab ⊢ post []

private abbrev chk_c (D : DecCtx onExit pl ctx) (idx nArgs nRets sn : Nat) (hsn : sn ≤ D.mcs)
    (hfit : _ := by decide) :=
  chk_c_of pl aes256CbcDecryptMachCFG aes256CbcDecryptHints D.mcs idx nArgs nRets sn hsn hfit

private def dec15Spec (dkPtr blkPtr : BitVec 64) (keyBytes : List (BitVec 8))
    (blk : BitVec 128) : AbiSpec where
  stackNeed := 0
  pre := fun rb => ⌜rb.x0 = dkPtr ∧ rb.x1 = blkPtr ∧ rb.x2 = blkPtr⌝ ∗
    (roundKeys15At dkPtr .full (armv8InvExpandedKeys (armv8ExpandKey keyBytes)) ∗ ptsToU128 blkPtr .full blk)
  post := fun _ _ => roundKeys15At dkPtr .full (armv8InvExpandedKeys (armv8ExpandKey keyBytes)) ∗
    ptsToU128 blkPtr .full (aes256Dec (bytesToKey32 keyBytes) blk)

private def decPar17Spec (dkPtr bufPtr : BitVec 64) (keyBytes : List (BitVec 8))
    (blks : Vector (BitVec 128) 17) : AbiSpec where
  stackNeed := 0
  pre := fun rb => ⌜rb.x0 = dkPtr ∧ rb.x1 = bufPtr ∧ rb.x2 = bufPtr⌝ ∗
    (roundKeys15At dkPtr .full (armv8InvExpandedKeys (armv8ExpandKey keyBytes)) ∗ blocks17At bufPtr .full blks)
  post := fun _ _ => roundKeys15At dkPtr .full (armv8InvExpandedKeys (armv8ExpandKey keyBytes)) ∗
    blocks17At bufPtr .full (blks.map (aes256Dec (bytesToKey32 keyBytes)))

private theorem spec_dec15 (D : DecCtx onExit pl ctx) (dkPtr blkPtr : BitVec 64) (blk : BitVec 128) :
    ctx ⊢ FnSpecAt onExit
      (pl.atomAddr rINvNtNtCsb7bNH8B6C8Z_3aes5armv86encdec7decryptKjf_ECs9gJywVhUl3q_13signal_cryptoAtomId + BitVec.ofNat 64 0)
      (cCallSpec 3 0 0 (dec15Spec dkPtr blkPtr D.keyBytes blk)) :=
  fnSpec_atom_c _ 3 0 0 (AbiCallOk.mono_ctx (Entails.trans D.hc (by unfold AesCbcHwCtx; sep_cancel))
    (armv8_decrypt15_aes256Dec_inplace_ok onExit pl dkPtr blkPtr .full D.keyBytes D.hkey blk))

private theorem spec_decPar17 (D : DecCtx onExit pl ctx) (dkPtr bufPtr : BitVec 64)
    (blks : Vector (BitVec 128) 17) :
    ctx ⊢ FnSpecAt onExit
      (pl.atomAddr rINvNtNtCsb7bNH8B6C8Z_3aes5armv86encdec11decrypt_parKjf_INtNtCsiLq4j3OfiVB_7typenum4uint4UIntIBT_IBT_IBT_IBT_NtBV_5UTermNtNtBX_3bit2B1ENtB1W_2B0EB29_EB29_EB1U_EECs9gJywVhUl3q_13signal_cryptoAtomId + BitVec.ofNat 64 0)
      (cCallSpec 3 0 0 (decPar17Spec dkPtr bufPtr D.keyBytes blks)) :=
  fnSpec_atom_c _ 3 0 0 (AbiCallOk.mono_ctx (Entails.trans D.hc (by unfold AesCbcHwCtx; sep_cancel))
    (armv8_decrypt_par17_aes256Dec_inplace_ok onExit pl dkPtr bufPtr .full D.keyBytes D.hkey blks))

end DecCtx

local macro "step_pairQ_base " base:term " ; " imm:term "," a:term "," b:term : tactic =>
  `(tactic| (
    rw [show BitVec.ofNat 64 (128 + $imm) = BitVec.ofNat 64 $a from rfl]
    rw [show $base + BitVec.ofNat 64 $b = $base + BitVec.ofNat 64 $a + 16#64 by rw [BitVec.add_assoc]; rfl]
    wp_step
    try rw [show BitVec.ofNat 64 ($a + 16) = BitVec.ofNat 64 $b from rfl]
    wp_steps))

local macro "step_pairQ " ab:ident a:term "," b:term : tactic =>
  `(tactic| (
    rw [show $ab 0 + BitVec.ofNat 64 $b = $ab 0 + BitVec.ofNat 64 $a + 16#64 by rw [BitVec.add_assoc]; rfl]
    wp_step
    try rw [show BitVec.ofNat 64 ($a + 16) = BitVec.ofNat 64 $b from rfl]
    wp_steps))

private abbrev saved16At (base : BitVec 64) (cVec : Vector (BitVec 128) 17) : SepProp :=
  ptsTo base .full (leBytes128 cVec[0]) ∗
  qPts base 0 .full cVec [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]

private theorem saved16At_reclaim (base : BitVec 64) (cVec : Vector (BitVec 128) 17) :
    saved16At base cVec ⊢ AtomSep.bupd (ptsToUninit base 256) := by
  dsimp only [saved16At]
  simp only [qPts, Nat.reduceMul, Nat.reduceAdd, getElem!_pos, Nat.reduceLT]
  iStart as [h0 [h1 [h2 [h3 [h4 [h5 [h6 [h7 [h8 [h9 [h10 [h11 [h12 [h13 [h14 h15]]]]]]]]]]]]]]]
  reclaim16 [h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15]
  iDestruct (Entails.of_eq (by
    simpa only [uninitChunks, List.sum_cons, List.sum_nil, Nat.reduceAdd] using
      (ptsToUninit_zero_eq_chunks base 16 16
        [16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16] (by decide)).symm))
    with [h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15] as h
  iModIntro; iExact h

/-- Phase 1 of `B16` (`ops.take 50`): save `cVec[0..15]` from `ctCur` into `ab 0 + 0..240`. -/
private theorem dec_par17_copy16 {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {ab : AllocaId → BitVec 64} (ctCur : BitVec 64) (dqCt : Dfrac) (chunk : List (BitVec 8))
    (hchunk_len : chunk.length = 272) (e0 e1 e2 e3 e4 e5 e6 e7 e8 : Val)
    (Q : List Val → SepProp) (frame : SepProp)
    (hQ : ∀ (env1 : List Val),
      VDec.IR.envGet env1 0 = .i64 272#64 → VDec.IR.envGet env1 1 = .i64 (ab 0 + 1232#64) →
      VDec.IR.envGet env1 38 = .i64 ctCur →
      (∀ j, VDec.IR.envGet env1 (j + 48) =
        VDec.IR.envGet [e0, e1, e2, e3, e4, e5, e6, e7, e8, .i64 (ctCur + 0x80#64)] j) →
      (ptsTo ctCur dqCt chunk ∗ saved16At (ab 0) (bytesToBlocks17 chunk) ∗ frame) ⊢ Q env1) :
    (ptsTo ctCur dqCt chunk ∗ ptsToUninit (ab 0) 256 ∗ frame) ⊢
    VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg ab (aes256CbcDecrypt_ir_16.ops.take 50)
      [e0, e1, e2, e3, e4, e5, e6, e7, e8, .i64 (ctCur + 0x80#64)] Q := by
  set cVec := bytesToBlocks17 chunk
  have hblks : ptsTo ctCur dqCt chunk = blocks17At ctCur dqCt cVec := ptsTo_272_eq_blocks17At hchunk_len
  rw [hblks]; dsimp only [blocks17At, ptsToU128]
  iStart as [[hc0 [hc1 [hc2 [hc3 [hc4 [hc5 [hc6 [hc7 [hc8 [hc9 [hc10 [hc11 [hc12 [hc13 [hc14 [hc15 hc16]]]]]]]]]]]]]]]]
    [hs256 hfr]]
  iDestruct (Entails.of_eq (by
    simpa only [uninitChunks, List.sum_cons, List.sum_nil, Nat.reduceAdd] using
      ptsToUninit_zero_eq_chunks (ab 0) 16 32 [32, 32, 32, 32, 32, 32, 16] (by decide)))
    with [hs256] as [hs0 [hs12 [hs34 [hs56 [hs78 [hs9a [hsbc [hsde hs15]]]]]]]]
  dsimp only [aes256CbcDecrypt_ir_16, List.take]; wp_steps
  step_pairQ_base ctCur ; 18446744073709551504, 16, 32
  rw [show BitVec.ofNat 64 (128 + 18446744073709551488) = 0#64 from rfl, BitVec.add_zero]; wp_steps
  step_pairQ_base ctCur ; 18446744073709551536, 48, 64
  step_pairQ_base ctCur ; 18446744073709551568, 80, 96
  step_pairQ_base ctCur ; 18446744073709551600, 112, 128
  step_pairQ_base ctCur ; 16, 144, 160
  step_pairQ_base ctCur ; 48, 176, 192
  step_pairQ_base ctCur ; 80, 208, 224
  refine AtomSep.IPM.EnvsEntails.conseq_goal (hQ _ rfl rfl rfl (fun _ => rfl)) ?_
  rw [hblks]; dsimp only [blocks17At, ptsToU128, saved16At]
  simp only [qPts, Nat.reduceMul, Nat.reduceAdd, getElem!_pos, Nat.reduceLT,
    AtomSep.Pure.word128OfBytesLE_leBytes128]; iFrame

/-- High half of Phase 2 (`ops[112..164]`, 53 ops): XOR blocks 8..16. -/
private theorem dec_par17_xor_hi {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {ab : AllocaId → BitVec 64} (keyBytes : List (BitVec 8)) (prev0 : BitVec 128)
    (cVec : Vector (BitVec 128) 17) (env12 : List Val)
    (h3 : VDec.IR.envGet env12 3 = .v128 cVec[8]) (h4 : VDec.IR.envGet env12 4 = .v128 cVec[7])
    (h9 : VDec.IR.envGet env12 9 = .v128 (aes256Dec (bytesToKey32 keyBytes) cVec[9]))
    (h10 : VDec.IR.envGet env12 10 = .v128 (aes256Dec (bytesToKey32 keyBytes) cVec[8])) :
    let dVec := cVec.map (aes256Dec (bytesToKey32 keyBytes))
    let pVec := cbcPar17PlainVec keyBytes prev0 cVec
    (qPts (ab 0) 0 .full cVec [9, 10, 11, 12, 13, 14, 15] ∗
     qPts (ab 0) 1232 .full dVec [8, 9, 10, 11, 12, 13, 14, 15, 16]) ⊢
    VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg ab ((aes256CbcDecrypt_ir_16.ops.drop 112).take 53) env12
      (fun env2 => ⌜∀ j, VDec.IR.envGet env2 (j + 54) = VDec.IR.envGet env12 j⌝ ∗
        qPts (ab 0) 0 .full cVec [9, 10, 11, 12, 13, 14, 15] ∗
        qPts (ab 0) 1232 .full pVec [8, 9, 10, 11, 12, 13, 14, 15, 16]) := by
  dsimp only
  simp only [qPts, Nat.reduceMul, Nat.reduceAdd, getElem!_pos, Nat.reduceLT, Vector.getElem_map]
  iStart as [[hs9 [hs10 [hs11 [hs12 [hs13 [hs14 hs15]]]]]] [hd8 [hd9 [hd10 [hd11 [hd12 [hd13 [hd14 [hd15 hd16]]]]]]]]]
  dsimp only [aes256CbcDecrypt_ir_16, List.drop, List.take]; wp_steps
  step_pairQ ab 144, 160; step_pairQ ab 1392, 1408; step_pairQ ab 1360, 1376
  step_pairQ ab 176, 192; step_pairQ ab 1424, 1440; step_pairQ ab 1392, 1408
  step_pairQ ab 208, 224; step_pairQ ab 1456, 1472; step_pairQ ab 1424, 1440; step_pairQ ab 1456, 1472
  iSplitL []; · iPureIntro; intro _; trivial
  · rw [h3, h4, h9, h10]
    simp only [vdec_simdEor16b, AtomSep.Pure.word128OfBytesLE_leBytes128, Nat.reduceAdd,
      cbcPar17PlainVec, Vector.getElem_ofFn, ↓reduceIte, Nat.add_one_sub_one, Nat.succ_ne_zero]
    iFrame

/-- Phase 2 of `B16` (`ops[55..164]`): XOR 17 decrypted blocks with `prev0` & `cVec[0..15]`. -/
private theorem dec_par17_xor {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {ab : AllocaId → BitVec 64} (keyBytes : List (BitVec 8)) (prev0 : BitVec 128)
    (cVec : Vector (BitVec 128) 17) (outCur : BitVec 64) (env1 : List Val)
    (Q : List Val → SepProp) (frame : SepProp) (h60 : VDec.IR.envGet env1 60 = .i64 outCur)
    (hQ : ∀ (env2 : List Val),
      VDec.IR.envGet env2 100 = .i32 0x110#32 → VDec.IR.envGet env2 108 = .i64 outCur →
      (∀ j, VDec.IR.envGet env2 (j + 116) = VDec.IR.envGet env1 j) →
      (ptsTo (ab 0 + 3872#64) .full (leBytes128 prev0) ∗ saved16At (ab 0) cVec ∗
        ptsTo (ab 0 + 1232#64) .full (blocks17Bytes (cbcPar17PlainVec keyBytes prev0 cVec)) ∗
        frame) ⊢ Q env2) :
    (ptsTo (ab 0 + 3872#64) .full (leBytes128 prev0) ∗ saved16At (ab 0) cVec ∗
      blocks17At (ab 0 + 1232#64) .full (cVec.map (aes256Dec (bytesToKey32 keyBytes))) ∗ frame) ⊢
    VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg ab
      ((aes256CbcDecrypt_ir_16.ops.drop 55).take 110) env1 Q := by
  set dVec := cVec.map (aes256Dec (bytesToKey32 keyBytes))
  set pVec := cbcPar17PlainVec keyBytes prev0 cVec
  let sA1 := ptsTo (ab 0) .full (leBytes128 cVec[0]) ∗ qPts (ab 0) 0 .full cVec [1, 2, 3, 4]
  let sA2 := qPts (ab 0) 0 .full cVec [5, 6, 7, 8]
  let sHi := qPts (ab 0) 0 .full cVec [9, 10, 11, 12, 13, 14, 15]
  let b03 (v : Vector (BitVec 128) 17) := qPts (ab 0) 1232 .full v [0, 1, 2, 3]
  let b45 (v : Vector (BitVec 128) 17) := qPts (ab 0) 1232 .full v [4, 5]
  let b67 (v : Vector (BitVec 128) 17) := qPts (ab 0) 1232 .full v [6, 7]
  let b89 (v : Vector (BitVec 128) 17) := qPts (ab 0) 1232 .full v [8, 9]
  let b10 (v : Vector (BitVec 128) 17) := qPts (ab 0) 1232 .full v [10, 11, 12, 13, 14, 15, 16]
  rw [blocks17At_add (ab 0) 1232,
    show (aes256CbcDecrypt_ir_16.ops.drop 55).take 110 =
      (aes256CbcDecrypt_ir_16.ops.drop 55).take 33 ++
      ((aes256CbcDecrypt_ir_16.ops.drop 88).take 24 ++ (aes256CbcDecrypt_ir_16.ops.drop 112).take 53)
      from by decide]
  dsimp only [saved16At]
  simp only [qPts, Nat.reduceMul, Nat.reduceAdd, getElem!_pos, Nat.reduceLT]
  iStart as [hch [[hs0 [hs1 [hs2 [hs3 [hs4 [hs5 [hs6 [hs7 [hs8 [hs9 [hs10 [hs11 [hs12 [hs13 [hs14 hs15]]]]]]]]]]]]]]]
    [[hd0 [hd1 [hd2 [hd3 [hd4 [hd5 [hd6 [hd7 [hd8 [hd9 [hd10 [hd11 [hd12 [hd13 [hd14 [hd15 hd16]]]]]]]]]]]]]]]] hfr]]]
  refine AtomSep.IPM.EnvsEntails.conseq_goal (wpOpsG_split
    (P1 := ptsTo (ab 0 + 3872#64) .full (leBytes128 prev0) ∗ sA1 ∗ b03 dVec ∗ b45 dVec)
    (R := sA2 ∗ sHi ∗ b67 dVec ∗ b89 dVec ∗ b10 dVec ∗ frame)
    (K1 := fun env88 =>
      ⌜VDec.IR.envGet env88 3 = .v128 dVec[5] ∧ VDec.IR.envGet env88 4 = .v128 dVec[4] ∧
        VDec.IR.envGet env88 8 = .v128 cVec[4] ∧ VDec.IR.envGet env88 20 = .i32 0x110#32 ∧
        VDec.IR.envGet env88 21 = .v128 cVec[3] ∧ VDec.IR.envGet env88 28 = .i64 outCur ∧
        (∀ j, VDec.IR.envGet env88 (j + 36) = VDec.IR.envGet env1 j)⌝ ∗
      ptsTo (ab 0 + 3872#64) .full (leBytes128 prev0) ∗ sA1 ∗ b03 pVec ∗ b45 dVec) ?_ ?_) ?_
  · dsimp only [sA1, b03, b45, dVec]
    simp only [qPts, Nat.reduceMul, Nat.reduceAdd, getElem!_pos, Nat.reduceLT, Vector.getElem_map]
    iStart as [hch [[hs0 [hs1 [hs2 [hs3 hs4]]]] [[hd0 [hd1 [hd2 hd3]]] [hd4 hd5]]]]
    dsimp only [aes256CbcDecrypt_ir_16, List.drop, List.take]; wp_steps
    step_pairQ ab 1232, 1248; step_pairQ ab 32, 48; step_pairQ ab 1264, 1280
    step_pairQ ab 1232, 1248; step_pairQ ab 1296, 1312; step_pairQ ab 1264, 1280
    iSplitL []; · iPureIntro; simp only [AtomSep.Pure.word128OfBytesLE_leBytes128, h60, and_true, forall_const]
    · dsimp only [sA1, b03, b45, pVec]
      simp only [Nat.reduceAdd, vdec_simdEor16b, AtomSep.Pure.word128OfBytesLE_leBytes128,
        cbcPar17PlainVec, Vector.getElem_ofFn, ↓reduceIte, Nat.add_one_sub_one, Nat.succ_ne_zero]; iFrame
  · intro env88
    iStart as [[%he88 [hch [hsA1 [hb03 hb45]]]] [hsA2 [hsHi [hb67 [hb89 [hb10 hfr]]]]]]
    rcases he88 with ⟨h3, h4, h8, h20, h21, h28, hsh1⟩
    refine AtomSep.IPM.EnvsEntails.conseq_goal (wpOpsG_split
      (P1 := sA2 ∗ b45 dVec ∗ b67 dVec ∗ b89 dVec)
      (R := ptsTo (ab 0 + 3872#64) .full (leBytes128 prev0) ∗ sA1 ∗ b03 pVec ∗ sHi ∗ b10 dVec ∗ frame)
      (K1 := fun env12 =>
        ⌜VDec.IR.envGet env12 3 = .v128 cVec[8] ∧ VDec.IR.envGet env12 4 = .v128 cVec[7] ∧
          VDec.IR.envGet env12 9 = .v128 dVec[9] ∧ VDec.IR.envGet env12 10 = .v128 dVec[8] ∧
          (∀ j, VDec.IR.envGet env12 (j + 26) = VDec.IR.envGet env88 j)⌝ ∗
        sA2 ∗ b45 pVec ∗ b67 pVec ∗ b89 dVec) ?_ ?_) ?_
    · dsimp only [sA2, b45, b67, b89, dVec]
      simp only [qPts, Nat.reduceMul, Nat.reduceAdd, getElem!_pos, Nat.reduceLT, Vector.getElem_map]
      iStart as [[hs5 [hs6 [hs7 hs8]]] [[hd4 hd5] [[hd6 hd7] [hd8 hd9]]]]
      dsimp only [aes256CbcDecrypt_ir_16, List.drop, List.take]; wp_steps
      step_pairQ ab 80, 96; step_pairQ ab 1328, 1344; step_pairQ ab 1360, 1376
      step_pairQ ab 1296, 1312; step_pairQ ab 112, 128; step_pairQ ab 1328, 1344
      iSplitL []; · iPureIntro; simp only [AtomSep.Pure.word128OfBytesLE_leBytes128, and_true, forall_const]
      · rw [h3, h4, h8, h21]; dsimp only [sA2, b45, b67, b89, dVec, pVec]
        simp only [Nat.reduceAdd, vdec_simdEor16b, AtomSep.Pure.word128OfBytesLE_leBytes128, Vector.getElem_map,
          cbcPar17PlainVec, Vector.getElem_ofFn, ↓reduceIte, Nat.add_one_sub_one, Nat.succ_ne_zero]; iFrame
    · intro env12
      iStart as [[%he12 [hsA2 [hb45 [hb67 hb89]]]] [hch [hsA1 [hb03 [hsHi [hb10 hfr]]]]]]
      rcases he12 with ⟨h3', h4', h9', h10', hsh2⟩
      simp only [dVec, Vector.getElem_map] at h9' h10'
      refine AtomSep.IPM.EnvsEntails.conseq_goal (wpOpsG_framed
        (R := ptsTo (ab 0 + 3872#64) .full (leBytes128 prev0) ∗ sA1 ∗ sA2 ∗ b03 pVec ∗ b45 pVec ∗ b67 pVec ∗ frame)
        (dec_par17_xor_hi keyBytes prev0 cVec env12 h3' h4' h9' h10') ?_) ?_
      · intro env2
        iStart as [[%hsh3 [hsHi hbHi]] [hch [hsA1 [hsA2 [hb03 [hb45 [hb67 hfr]]]]]]]
        refine AtomSep.IPM.EnvsEntails.conseq_goal
          (hQ env2 (((hsh3 46).trans (hsh2 20)).trans h20) (((hsh3 54).trans (hsh2 28)).trans h28)
            fun j => by rw [show j + 116 = (j + 62) + 54 by omega, hsh3,
              show j + 62 = (j + 36) + 26 by omega, hsh2, hsh1]) ?_
        rw [← blocks17At_eq_ptsTo, blocks17At_add (ab 0) 1232]
        dsimp only [saved16At, sA1, sA2, b03, b45, b67, pVec]
        simp only [qPts, Nat.reduceMul, Nat.reduceAdd, getElem!_pos, Nat.reduceLT]
        iDestruct hsA1 as [s0 [s1 [s2 [s3 s4]]]]; iDestruct hsA2 as [s5 [s6 [s7 s8]]]
        iDestruct hsHi as [s9 [s10 [s11 [s12 [s13 [s14 s15]]]]]]
        iDestruct hb03 as [d0 [d1 [d2 d3]]]; iDestruct hb45 as [d4 d5]; iDestruct hb67 as [d6 d7]
        iDestruct hbHi as [d8 [d9 [d10 [d11 [d12 [d13 [d14 [d15 d16]]]]]]]]; iFrame
      · dsimp only [sHi, b89, b10, dVec]; simp only [qPts, Nat.reduceMul, Nat.reduceAdd]
        iDestruct hb89 as [d8 d9]; iDestruct hb10 as [d10 [d11 [d12 [d13 [d14 [d15 d16]]]]]]; iFrame
    · iFrame
  · dsimp only [sA1, sA2, sHi, b03, b45, b67, b89, b10]
    simp only [qPts, Nat.reduceMul, Nat.reduceAdd, getElem!_pos, Nat.reduceLT]; iFrame

/-- First half of `B8` 14× Q-word copy (`ops[7..59]`, 53 ops). -/
private theorem dec_blk8_copy14_a {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {ab : AllocaId → BitVec 64} (ek : Vector (BitVec 128) 15) (env0 : List Val) :
    (qPts (ab 0) 2672 .full ek [4, 7, 8, 9, 11, 12, 13, 14] ∗
     u16Pts (ab 0) 2192 [7, 8, 11, 12, 14]) ⊢
    VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg ab
      ((aes256CbcDecrypt_ir_8.ops.drop 7).take 53) env0
      (fun env1 =>
        ⌜VDec.IR.envGet env1 3 = .v128 ek[9] ∧ VDec.IR.envGet env1 24 = .i32 0x1e0#32 ∧
          VDec.IR.envGet env1 32 = .v128 ek[4] ∧ VDec.IR.envGet env1 36 = .v128 ek[13] ∧
          (∀ j, VDec.IR.envGet env1 (j + 48) = VDec.IR.envGet env0 j)⌝ ∗
        qPts (ab 0) 2672 .full ek [4, 7, 8, 9, 11, 12, 13, 14] ∗
        qPts (ab 0) 2192 .full ek [7, 8, 11, 12, 14]) := by
  simp only [qPts, u16Pts, Nat.reduceMul, Nat.reduceAdd, getElem!_pos, Nat.reduceLT]
  iStart as [[hs4 [hs7 [hs8 [hs9 [hs11 [hs12 [hs13 hs14]]]]]]] [hd7 [hd8 [hd11 [hd12 hd14]]]]]
  dsimp only [aes256CbcDecrypt_ir_8, List.drop, List.take]; wp_steps
  iSplitL []; · iPureIntro; simp only [AtomSep.Pure.word128OfBytesLE_leBytes128, and_true, forall_const]
  · simp only [AtomSep.Pure.word128OfBytesLE_leBytes128]; iFrame

/-- Second half of `B8` 14× Q-word copy (`ops[60..116]`, 57 ops). -/
private theorem dec_blk8_copy14_b {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {ab : AllocaId → BitVec 64} (ek : Vector (BitVec 128) 15) (env1 : List Val)
    (h3 : VDec.IR.envGet env1 3 = .v128 ek[9]) (h24 : VDec.IR.envGet env1 24 = .i32 0x1e0#32)
    (h32 : VDec.IR.envGet env1 32 = .v128 ek[4]) (h36 : VDec.IR.envGet env1 36 = .v128 ek[13]) :
    (qPts (ab 0) 2672 .full ek [0, 1, 2, 3, 5, 6, 10] ∗
     (ptsToUninit (ab 0 + 2192#64) 32 ∗ ptsToUninit (ab 0 + 2240#64) 32 ∗
      u16Pts (ab 0) 2192 [5, 6, 9, 10, 13])) ⊢
    VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg ab (aes256CbcDecrypt_ir_8.ops.drop 60) env1
      (fun env2 =>
        ⌜VDec.IR.envGet env2 0 = .i64 (BitVec.zeroExtend 64 0x1e0#32) ∧
          VDec.IR.envGet env2 4 = .v128 ek[2] ∧
          (∀ j, VDec.IR.envGet env2 (j + 50) = VDec.IR.envGet env1 j)⌝ ∗
        qPts (ab 0) 2672 .full ek [0, 1, 2, 3, 5, 6, 10] ∗
        qPts (ab 0) 2192 .full ek [0, 1, 3, 4, 5, 6, 9, 10, 13]) := by
  simp only [qPts, u16Pts, Nat.reduceMul, Nat.reduceAdd, getElem!_pos, Nat.reduceLT]
  iStart as [[hs0 [hs1 [hs2 [hs3 [hs5 [hs6 hs10]]]]]] [hd01 [hd34 [hd5 [hd6 [hd9 [hd10 hd13]]]]]]]
  dsimp only [aes256CbcDecrypt_ir_8, List.drop]; wp_steps
  iSplitL []; · iPureIntro; simp only [h24, AtomSep.Pure.word128OfBytesLE_leBytes128, and_true, forall_const]
  · rw [h3, h32, h36]; simp only [AtomSep.Pure.word128OfBytesLE_leBytes128, Nat.reduceAdd]; iFrame

/-- 14× Q-word copy (`ops[7..116]` of `B8`), leaving a wand hole at slot 2 (`+2224`). -/
private theorem dec_blk8_copy14 {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {ab : AllocaId → BitVec 64} (ek : Vector (BitVec 128) 15) (env0 : List Val)
    (Q : List Val → SepProp) (frame : SepProp)
    (hQ : ∀ (env' : List Val),
      VDec.IR.envGet env' 0 = .i64 (BitVec.zeroExtend 64 0x1e0#32) →
      VDec.IR.envGet env' 4 = .v128 ek[2] →
      VDec.IR.envGet env' 107 = VDec.IR.envGet env0 9 → VDec.IR.envGet env' 106 = VDec.IR.envGet env0 8 →
      VDec.IR.envGet env' 105 = VDec.IR.envGet env0 7 → VDec.IR.envGet env' 104 = VDec.IR.envGet env0 6 →
      VDec.IR.envGet env' 103 = VDec.IR.envGet env0 5 →
      (roundKeys15At (ab 0 + 2672#64) .full ek ∗ ptsToUninit (ab 0 + 2224#64) 16 ∗
        (ptsTo (ab 0 + 2224#64) .full (leBytes128 ek[2]) -∗
          roundKeys15At (ab 0 + 2192#64) .full ek) ∗ frame) ⊢ Q env') :
    (roundKeys15At (ab 0 + 2672#64) .full ek ∗ ptsToUninit (ab 0 + 2192#64) 240 ∗ frame) ⊢
    VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg ab (aes256CbcDecrypt_ir_8.ops.drop 7) env0 Q := by
  let halfB := qPts (ab 0) 2672 .full ek [0, 1, 2, 3, 5, 6, 10] ∗
    (ptsToUninit (ab 0 + 2192#64) 32 ∗ ptsToUninit (ab 0 + 2240#64) 32 ∗
     u16Pts (ab 0) 2192 [5, 6, 9, 10, 13])
  rw [roundKeys15At_add (ab 0) 2672,
    show aes256CbcDecrypt_ir_8.ops.drop 7 =
      (aes256CbcDecrypt_ir_8.ops.drop 7).take 53 ++ aes256CbcDecrypt_ir_8.ops.drop 60 from rfl]
  simp only [qPts, Nat.reduceMul, Nat.reduceAdd, getElem!_pos, Nat.reduceLT]
  iStart as [[hs0 [hs1 [hs2 [hs3 [hs4 [hs5 [hs6 [hs7 [hs8 [hs9 [hs10 [hs11 [hs12 [hs13 hs14]]]]]]]]]]]]]]
    [h2192 hfr]]
  iDestruct (Entails.of_eq (by
    simpa only [uninitChunks, List.sum_cons, List.sum_nil, Nat.reduceAdd] using
      ptsToUninit_eq_chunks (ab 0) 2192 [32, 16, 32, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16]
        (by decide) (by decide)))
    with [h2192] as [hd01 [hd2 [hd34 [hd5 [hd6 [hd7 [hd8 [hd9 [hd10 [hd11 [hd12 [hd13 hd14]]]]]]]]]]]]
  refine AtomSep.IPM.EnvsEntails.conseq_goal (wpOpsG_split
    (R := halfB ∗ ptsToUninit (ab 0 + 2224#64) 16 ∗ frame)
    (dec_blk8_copy14_a ek env0) ?_) ?_
  · intro env1
    iStart as [[%he1 [hsrcA hdstA]] [hhalfB [hd2 hfr]]]
    rcases he1 with ⟨h3, h24, h32, h36, hsh1⟩
    refine AtomSep.IPM.EnvsEntails.conseq_goal (wpOpsG_framed
      (R := qPts (ab 0) 2672 .full ek [4, 7, 8, 9, 11, 12, 13, 14] ∗
        qPts (ab 0) 2192 .full ek [7, 8, 11, 12, 14] ∗ ptsToUninit (ab 0 + 2224#64) 16 ∗ frame)
      (dec_blk8_copy14_b ek env1 h3 h24 h32 h36) ?_) ?_
    · intro env2
      iStart as [[%he2 [hsrcB hdstB]] [hsrcA [hdstA [hd2 hfr]]]]
      rcases he2 with ⟨h0, h4, hsh2⟩
      refine AtomSep.IPM.EnvsEntails.conseq_goal
        (hQ env2 h0 h4 ((hsh2 57).trans (hsh1 9)) ((hsh2 56).trans (hsh1 8))
          ((hsh2 55).trans (hsh1 7)) ((hsh2 54).trans (hsh1 6)) ((hsh2 53).trans (hsh1 5))) ?_
      rw [roundKeys15At_add (ab 0) 2672]
      iSplitL [hsrcA hsrcB]
      · simp only [qPts, Nat.reduceMul, Nat.reduceAdd]
        iDestruct hsrcA as [s4 [s7 [s8 [s9 [s11 [s12 [s13 s14]]]]]]]
        iDestruct hsrcB as [s0 [s1 [s2 [s3 [s5 [s6 s10]]]]]]; iFrame
      iSplitL [hd2]; · iExact hd2
      iSplitR [hfr]
      · iIntros hd2; rw [roundKeys15At_add (ab 0) 2192]
        simp only [qPts, Nat.reduceMul, Nat.reduceAdd, getElem!_pos, Nat.reduceLT]
        iDestruct hdstA as [d7 [d8 [d11 [d12 d14]]]]
        iDestruct hdstB as [d0 [d1 [d3 [d4 [d5 [d6 [d9 [d10 d13]]]]]]]]; iFrame
      · iExact hfr
    · iFrame
  · dsimp only [halfB]
    simp only [qPts, u16Pts, Nat.reduceMul, Nat.reduceAdd, getElem!_pos, Nat.reduceLT]; iFrame

/-! ## 3. Modular V2 Loops & PKCS#7 Unpadding -/

section DecProofs
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]

local macro "dec_memcpy_rw " D:ident "," hctx:ident "," dq:term "," bs:term
    " using " rws:tacticSeq " with " "[" dst:ident src:ident "]" " as " "[" dOut:ident sOut:ident "]" " by " p:tacticSeq : tactic =>
  `(tactic| (
    iDestruct (spec_memcpy_v2 $dq $bs (($D:ident).hmemcpy $dq $bs)) with [#$hctx:ident] as hc
    wp_call; ($rws:tacticSeq)
    dsimp only [memcpyUninitSpec, cCallSpec, gprLocs_0, gprLocs_1, gprLocs_2, gprLocs_3,
      CallSig.regsOfVals, AtomSep.ABI.V2.RegLoc.write, AtomSep.ABI.V2.AbiVal.as64]
    iSplitL [$dst:ident $src:ident]
    · iSplitL []
      · iPureIntro; ($p:tacticSeq)
      · iFrame
    iIntros _ [$dOut:ident [$sOut:ident _]]))

private theorem dec_par17_loop (D : DecCtx onExit pl ctx)
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    (hab_va : (ab 0).toNat + 3904 ≤ Arm64.USER_VA_LIMIT)
    (outPtr : BitVec 64) (hout_bnd : outPtr.toNat + D.ct.length < 2 ^ 64) (frame : SepProp)
    (hcont :
      (ctx ∗ roundKeys15At (ab 0 + 3152#64) .full D.dk ∗
        ptsTo (ab 0 + 3872#64) .full (leBytes128 (bytesToU128LE (cbcChainAt D.ivBytes D.ct (17 * D.q17)))) ∗
        ptsToUninit (ab 0) 256 ∗ ptsToUninit (ab 0 + 1232#64) 272 ∗ ptsTo D.ctPtr D.dqCt D.ct ∗
        ptsTo outPtr .full (cbcPrefixBytes D.keyBytes D.ivBytes D.ct (17 * D.q17)) ∗
        ptsToUninit (outPtr + BitVec.ofNat 64 (272 * D.q17)) (D.ct.length - 272 * D.q17) ∗ frame) ⊢
      wpBlock onExit D.cfg aes256CbcDecryptIR ab post 17
        [.i64 (BitVec.ofNat 64 D.rem), .i64 (BitVec.ofNat 64 D.numBlocks),
         .i64 (BitVec.ofNat 64 (17 * D.q17)), .i64 outPtr, .i64 D.ctPtr,
         .i64 (BitVec.ofNat 64 D.ct.length), .i64 D.sretPtr] tailPost) :
    ∀ (r : Nat) (_hr : r ≤ D.q17) (_hpos : 0 < r), let k := D.q17 - r
      (ctx ∗ roundKeys15At (ab 0 + 3152#64) .full D.dk ∗
        ptsTo (ab 0 + 3872#64) .full (leBytes128 (bytesToU128LE (cbcChainAt D.ivBytes D.ct (17 * k)))) ∗
        ptsToUninit (ab 0) 256 ∗ ptsToUninit (ab 0 + 1232#64) 272 ∗ ptsTo D.ctPtr D.dqCt D.ct ∗
        ptsTo outPtr .full (cbcPrefixBytes D.keyBytes D.ivBytes D.ct (17 * k)) ∗
        ptsToUninit (outPtr + BitVec.ofNat 64 (272 * k)) (D.ct.length - 272 * k) ∗ frame) ⊢
      wpBlock onExit D.cfg aes256CbcDecryptIR ab post 16
        [.i64 (D.ctPtr + BitVec.ofNat 64 (272 * k) + 0x80#64),
         .i64 (outPtr + BitVec.ofNat 64 (272 * k)), .i64 (BitVec.ofNat 64 r),
         .i64 (BitVec.ofNat 64 D.rem), .i64 (BitVec.ofNat 64 D.numBlocks),
         .i64 (BitVec.ofNat 64 (17 * D.q17)), .i64 outPtr, .i64 D.ctPtr,
         .i64 (BitVec.ofNat 64 D.ct.length), .i64 D.sretPtr] tailPost := by
  have _hchk_mc := D.chk_c 6 3 1 0 (Nat.zero_le _)
  have _hchk_p17 := D.chk_c 8 3 0 0 (Nat.zero_le _)
  have hnb_def : D.numBlocks = D.ct.length / 16 := rfl
  have hq17_def : D.q17 = D.numBlocks / 17 := rfl
  have hct_mod := D.hct_mod; have hct_lt := D.hct_lt; have hct_bnd := D.hct_bnd
  intro r; induction r with
  | zero => intro _ hpos; omega
  | succ r' ih =>
    intro hr _; set k := D.q17 - (r' + 1)
    set chunk := (D.ct.drop (272 * k)).take 272
    have hchunk_len : chunk.length = 272 := by simp [chunk]; omega
    set cVec := bytesToBlocks17 chunk; set prev0 := bytesToU128LE (cbcChainAt D.ivBytes D.ct (17 * k))
    obtain ⟨ctCur, hctCur⟩ : ∃ x : BitVec 64, x = D.ctPtr + BitVec.ofNat 64 (272 * k) := ⟨_, rfl⟩
    have hct_sp : ptsTo D.ctPtr D.dqCt D.ct =
        (ptsTo D.ctPtr D.dqCt (D.ct.take (272 * k)) ∗ ptsTo ctCur D.dqCt chunk ∗
         ptsTo (D.ctPtr + BitVec.ofNat 64 (272 * (k + 1))) D.dqCt (D.ct.drop (272 * (k + 1)))) := by
      rw [hctCur]; exact ptsTo_split_chunk (w := 272) (by omega) hct_lt
    have hout_sp : ptsToUninit (outPtr + BitVec.ofNat 64 (272 * k)) (D.ct.length - 272 * k) =
        (ptsToUninit (outPtr + BitVec.ofNat 64 (272 * k)) 272 ∗
         ptsToUninit (outPtr + BitVec.ofNat 64 (272 * (k + 1))) (D.ct.length - 272 * (k + 1))) := by
      rw [show D.ct.length - 272 * k = 272 + (D.ct.length - 272 * (k + 1)) by omega,
        ptsToUninit_split2_add outPtr (272 * k) 272 _ (by omega), show 272 * k + 272 = 272 * (k + 1) by omega]
    let frBase := ctx ∗ roundKeys15At (ab 0 + 3152#64) .full D.dk ∗
      ptsTo D.ctPtr D.dqCt (D.ct.take (272 * k)) ∗
      ptsTo (D.ctPtr + BitVec.ofNat 64 (272 * (k + 1))) D.dqCt (D.ct.drop (272 * (k + 1))) ∗
      ptsTo outPtr .full (cbcPrefixBytes D.keyBytes D.ivBytes D.ct (17 * k)) ∗
      ptsToUninit (outPtr + BitVec.ofNat 64 (272 * k)) 272 ∗
      ptsToUninit (outPtr + BitVec.ofNat 64 (272 * (k + 1))) (D.ct.length - 272 * (k + 1)) ∗ frame
    dsimp only; rw [← hctCur]
    iStart as [#hctx [hrk [hch [hs256 [hb272 [hct [hout [houtU hfr]]]]]]]]
    dsimp only [DecCtx.cfg]
    iDestruct (Entails.of_eq hct_sp) with [hct] as [hctPre [hctMid hctPost]]
    iDestruct (Entails.of_eq hout_sp) with [houtU] as [houtCur houtRest]
    wp_block
    rw [show aes256CbcDecrypt_ir_16.ops =
      aes256CbcDecrypt_ir_16.ops.take 50 ++ aes256CbcDecrypt_ir_16.ops.drop 50 from by decide]
    refine AtomSep.IPM.EnvsEntails.conseq_goal (wpOpsG_append _ _ _ _) ?_
    refine AtomSep.IPM.EnvsEntails.conseq_goal (dec_par17_copy16 ctCur D.dqCt chunk hchunk_len
      _ _ _ _ _ _ _ _ _ _
      (ptsTo (ab 0 + 3872#64) .full (leBytes128 prev0) ∗ ptsToUninit (ab 0 + 1232#64) 272 ∗ frBase) ?_) ?_
    · intro env1 h0 h1 h38 hdrop0
      iStart as [hctMid [hs16 [hch [hb272 hfrB]]]]; dsimp only [frBase]
      iDestruct hfrB as [#hctx [hrk [hctPre [hctPost [hout [houtCur [houtRest hfr]]]]]]]
      set tailOps := aes256CbcDecrypt_ir_16.ops.drop 55
      rw [show aes256CbcDecrypt_ir_16.ops.drop 50 =
          (aes256CbcDecrypt_ir_16.ops.drop 50).take 5 ++ tailOps from by decide]
      refine AtomSep.IPM.EnvsEntails.conseq_goal (wpOpsG_append _ _ _ _) ?_
      dsimp only [aes256CbcDecrypt_ir_16, List.drop, List.take]
      dec_memcpy_rw D, hctx, D.dqCt, chunk using (rw [h0, h1, h38]) with [hb272 hctMid] as [hb272 hctMid] by
        refine ⟨hchunk_len, alloca_off_le_of_va hab_va (by decide), ?_⟩
        rw [hctCur, show (272#64 : BitVec 64).toNat = 272 from rfl, BitVec.toNat_add,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 272 * k < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega)]; omega
      iDestruct (Entails.of_eq (ptsTo_272_eq_blocks17At (ptr := ab 0 + 1232#64) hchunk_len)) with [hb272] as hb272
      wp_steps
      iDestruct (D.spec_decPar17 (ab 0 + 3152#64) (ab 0 + 1232#64) cVec) with [#hctx] as hc
      cbc_call DecCtx.decPar17Spec with [hrk hb272] by exact ⟨rfl, rfl, rfl⟩
      iIntros [hrk hb272]; wp_step
      set pVec := cbcPar17PlainVec D.keyBytes prev0 cVec
      rw [show tailOps =
        (aes256CbcDecrypt_ir_16.ops.drop 55).take 110 ++ aes256CbcDecrypt_ir_16.ops.drop 165 from by decide]
      refine AtomSep.IPM.EnvsEntails.conseq_goal (wpOpsG_append _ _ _ _) ?_
      refine AtomSep.IPM.EnvsEntails.conseq_goal
        (dec_par17_xor D.keyBytes prev0 cVec (outPtr + BitVec.ofNat 64 (272 * k)) _ _
          (ptsTo ctCur D.dqCt chunk ∗ frBase) (hdrop0 8) ?_) ?_
      · intro env2 h100 h108 hdrop
        iStart as [hch [hs16 [hb272 [hctMid hfrB]]]]; dsimp only [frBase]
        iDestruct hfrB as [#hctx [hrk [hctPre [hctPost [hout [houtCur [houtRest hfr]]]]]]]
        dsimp only [aes256CbcDecrypt_ir_16, List.drop]
        iMod (saved16At_reclaim (ab 0) cVec) with [hs16] as hs256
        wp_steps; rw [h100]; dsimp only [VDec.IR.Val.as32]
        dec_memcpy_rw D, hctx, .full, (blocks17Bytes pVec) using (rw [h108]) with [houtCur hb272] as [houtCur hb272] by
          refine ⟨blocks17Bytes_length pVec, ?_, alloca_off_le_of_va hab_va (by decide)⟩
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 272 * k < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega), show (BitVec.zeroExtend 64 0x110#32).toNat = 272 from rfl]; omega
        iMod (ptsTo_reclaim_len 272 (blocks17Bytes_length pVec)) with [hb272] as hb272
        have hchunk_last : ptsTo ctCur D.dqCt chunk =
            (ptsTo ctCur D.dqCt (chunk.take 256) ∗ ptsTo (ctCur + 256#64) D.dqCt (leBytes128 cVec[16])) := by
          have hdrop16 : (chunk.drop 256).length = 16 := by simp [hchunk_len]
          have hlast16 : bytesToBlock (chunk.drop 256) = cVec[16] := by
            simp only [cVec, bytesToBlocks17, Vector.getElem_ofFn, show (16 : Nat) * 16 = 256 by decide,
              List.take_of_length_le (Nat.le_of_eq hdrop16), bytesToU128LE_eq_bytesToBlock hdrop16]
          rw [ptsTo_take_drop_eq ctCur D.dqCt chunk (k := 256) (by omega) (by omega),
            ptsTo_eq_ptsToU128 hdrop16, hlast16]; rfl
        have hsh (j : Nat) : VDec.IR.envGet env2 (j + 168) =
            VDec.IR.envGet [.i64 D.sretPtr, .i64 (BitVec.ofNat 64 D.ct.length), .i64 D.ctPtr,
              .i64 outPtr, .i64 (BitVec.ofNat 64 (17 * D.q17)), .i64 (BitVec.ofNat 64 D.numBlocks),
              .i64 (BitVec.ofNat 64 D.rem), .i64 (BitVec.ofNat 64 (r' + 1)),
              .i64 (outPtr + BitVec.ofNat 64 (272 * k)), .i64 (ctCur + 0x80#64)] j :=
          (hdrop (j + 52)).trans (hdrop0 j)
        iDestruct (Entails.of_eq hchunk_last) with [hctMid] as [hctMidPre hctMidLast]
        wp_steps; rw [hsh 9]; dsimp only [VDec.IR.Val.as64]
        rw [show ctCur + 0x80#64 + 0x80#64 = ctCur + 256#64 by rw [BitVec.add_assoc]; rfl]
        wp_steps; rw [hsh 7, hsh 8, hsh 9]; dsimp only [VDec.IR.Val.as64]
        iDestruct (Entails.of_eq (by rw [show BitVec.ofNat 64 (2912 + 960) = 3872#64 from rfl,
          AtomSep.Pure.word128OfBytesLE_leBytes128, cbcPar17_last_eq_chainAt D.ivBytes D.ct k])) with [hch] as hch
        iDestruct (Entails.of_eq hchunk_last.symm) with [hctMidPre hctMidLast] as hctMid
        iDestruct (Entails.of_eq hct_sp.symm) with [hctPre hctMid hctPost] as hct
        have hout_merge : (ptsTo outPtr .full (cbcPrefixBytes D.keyBytes D.ivBytes D.ct (17 * k)) ∗
            ptsTo (outPtr + BitVec.ofNat 64 (272 * k)) .full (blocks17Bytes pVec)) =
            ptsTo outPtr .full (cbcPrefixBytes D.keyBytes D.ivBytes D.ct (17 * (k + 1))) := by
          rw [← cbcPrefixBytes_step17 D.keyBytes D.ivBytes D.ct D.hiv (by omega),
            ptsTo_append (by rw [cbcPrefixBytes_length (by omega), blocks17Bytes_length]; omega),
            cbcPrefixBytes_length (by omega), show 16 * (17 * k) = 272 * k by omega]
        iDestruct (Entails.of_eq hout_merge) with [hout houtCur] as hout
        cases r' with
        | zero =>
          have hk1 : k + 1 = D.q17 := by omega
          wp_branch hne; · exfalso; revert hne; decide
          rw [hsh 6, hsh 5, hsh 4, hsh 3, hsh 2, hsh 1, hsh 0]
          iDestruct (Entails.of_eq (by rw [hk1])) with [hch hout houtRest] as [hch [hout houtRest]]
          refine AtomSep.IPM.EnvsEntails.conseq_goal hcont ?_; iFrame
        | succ r'' =>
          have hk1 : D.q17 - (r'' + 1) = k + 1 := by omega
          wp_branch hne
          · rw [hsh 6, hsh 5, hsh 4, hsh 3, hsh 2, hsh 1, hsh 0, hctCur,
              bv_sub_one_ofNat (by omega) (by omega), show 272 * k + 272 = 272 * (k + 1) by omega,
              show D.ctPtr + BitVec.ofNat 64 (272 * k) + BitVec.ofNat 64 (128 + 272) =
                D.ctPtr + BitVec.ofNat 64 (272 * (k + 1)) + 0x80#64 by
                  rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]; congr 2]
            have hih := ih (by omega) (by omega); dsimp only at hih; rw [hk1] at hih
            refine AtomSep.IPM.EnvsEntails.conseq_goal hih ?_; iFrame
          · exact False.elim (not_sub_ne_false_of_ne (by omega) (by decide) (by omega) hne)
      · dsimp only [frBase]; iFrame
    · dsimp only [frBase]; iFrame

private theorem dec_rem1_loop (D : DecCtx onExit pl ctx)
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    (outPtr : BitVec 64) (frame : SepProp)
    (hcont :
      (ctx ∗ roundKeys15At (ab 0 + 3152#64) .full D.dk ∗
        ptsTo (ab 0 + 3872#64) .full (leBytes128 (bytesToU128LE (cbcChainAt D.ivBytes D.ct D.numBlocks))) ∗
        ptsToUninit (ab 0 + 2672#64) 16 ∗ ptsTo D.ctPtr D.dqCt D.ct ∗
        ptsTo outPtr .full (cbcPrefixBytes D.keyBytes D.ivBytes D.ct D.numBlocks) ∗ frame) ⊢
      wpBlock onExit D.cfg aes256CbcDecryptIR ab post 39
        [.i64 (BitVec.ofNat 64 D.numBlocks), .i64 outPtr,
         .i64 (BitVec.ofNat 64 D.ct.length), .i64 D.sretPtr] tailPost) :
    ∀ (r g : Nat) (_hr : r ≤ D.numBlocks) (_hpos : 0 < r) (_hg : r ≤ g) (_hg_lt : g < 2 ^ 64),
      let m := D.numBlocks - r
      (ctx ∗ roundKeys15At (ab 0 + 3152#64) .full D.dk ∗
        ptsTo (ab 0 + 3872#64) .full (leBytes128 (bytesToU128LE (cbcChainAt D.ivBytes D.ct m))) ∗
        ptsToUninit (ab 0 + 2672#64) 16 ∗ ptsTo D.ctPtr D.dqCt D.ct ∗
        ptsTo outPtr .full (cbcPrefixBytes D.keyBytes D.ivBytes D.ct m) ∗
        ptsToUninit (outPtr + BitVec.ofNat 64 (16 * m)) (16 * r) ∗ frame) ⊢
      wpBlock onExit D.cfg aes256CbcDecryptIR ab post 20
        [.i64 (BitVec.ofNat 64 g), .i64 (D.ctPtr + BitVec.ofNat 64 (16 * m)),
         .i64 (BitVec.ofNat 64 r), .i64 (outPtr + BitVec.ofNat 64 (16 * m)),
         .i64 (BitVec.ofNat 64 D.numBlocks), .i64 outPtr,
         .i64 (BitVec.ofNat 64 D.ct.length), .i64 D.sretPtr] tailPost := by
  have _hchk_d15 := D.chk_c 9 3 0 0 (Nat.zero_le _)
  have hnb_def : D.numBlocks = D.ct.length / 16 := rfl
  have hct_mod := D.hct_mod; have hct_lt := D.hct_lt
  intro r; induction r with
  | zero => intro _ _ hpos; omega
  | succ r' ih =>
    intro g hr _ hg hg_lt; set m := D.numBlocks - (r' + 1)
    set cBlk := bytesToU128LE ((D.ct.drop (16 * m)).take 16)
    have hct_sp := ptsTo_split_block16 (ctPtr := D.ctPtr) (dqCt := D.dqCt)
      (by omega : 16 * (m + 1) ≤ D.ct.length) hct_lt
    have hout_sp : ptsToUninit (outPtr + BitVec.ofNat 64 (16 * m)) (16 * (r' + 1)) =
        (ptsToUninit (outPtr + BitVec.ofNat 64 (16 * m)) 16 ∗
         ptsToUninit (outPtr + BitVec.ofNat 64 (16 * (m + 1))) (16 * r')) := by
      rw [show 16 * (r' + 1) = 16 + 16 * r' by omega,
        ptsToUninit_split2_add outPtr (16 * m) 16 _ (by omega), show 16 * m + 16 = 16 * (m + 1) by omega]
    iStart as [#hctx [hrk [hch [h2672 [hct [hout [houtU hfr]]]]]]]
    dsimp only [DecCtx.cfg]
    wp_block; dsimp only [aes256CbcDecrypt_ir_20]; wp_steps; wp_branch hg0
    · exfalso; have := bv_ofNat_eq_zero hg_lt (by simpa using hg0); omega
    iDestruct (Entails.of_eq hct_sp) with [hct] as [hctPre [hctCur hctPost]]
    iDestruct (Entails.of_eq hout_sp) with [houtU] as [houtCur houtRest]
    wp_block; dsimp only [aes256CbcDecrypt_ir_21]; wp_steps
    iDestruct (Entails.of_eq (show ptsTo _ _ (leBytes128 (word128OfBytesLE (leBytes128 cBlk) 0)) =
        ptsToU128 _ _ cBlk by rw [AtomSep.Pure.word128OfBytesLE_leBytes128]; rfl)) with [h2672] as h2672
    iDestruct (D.spec_dec15 (ab 0 + 3152#64) (ab 0 + 2672#64) cBlk) with [#hctx] as hc
    cbc_call DecCtx.dec15Spec with [hrk h2672] by exact ⟨rfl, rfl, rfl⟩
    iIntros [hrk h2672]
    iDestruct (Entails.of_eq (show ptsToU128 _ _ (aes256Dec (bytesToKey32 D.keyBytes) cBlk) =
        ptsTo _ _ (leBytes128 (aes256Dec (bytesToKey32 D.keyBytes) cBlk)) from rfl)) with [h2672] as h2672
    wp_steps
    iDestruct (Entails.of_eq (show ptsTo (ab 0 + BitVec.ofNat 64 (2912 + 960)) .full
        (leBytes128 (word128OfBytesLE (leBytes128 (bytesToU128LE ((D.ct.drop (16 * m)).take 16))) 0)) =
        ptsTo (ab 0 + 3872#64) .full (leBytes128 (bytesToU128LE (cbcChainAt D.ivBytes D.ct (m + 1)))) by
      rw [AtomSep.Pure.word128OfBytesLE_leBytes128, show BitVec.ofNat 64 (2912 + 960) = 3872#64 from rfl,
        ← cbcChainAt_succ])) with [hch] as hch
    have hplain_eq : ptsTo (outPtr + BitVec.ofNat 64 (16 * m)) .full
        (leBytes128 (word128OfBytesLE (leBytes128 (evalSimdThreeSameVal true true 0#2 3#5
          (word128OfBytesLE (leBytes128 (aes256Dec (bytesToKey32 D.keyBytes) cBlk)) 0)
          (word128OfBytesLE (leBytes128 (bytesToU128LE (cbcChainAt D.ivBytes D.ct m))) 0) 0#128)) 0)) =
        ptsTo (outPtr + BitVec.ofNat 64 (16 * m)) .full
          (blockToBytesLE (aes256Dec (bytesToKey32 D.keyBytes)
            (bytesToBlock ((D.ct.drop (16 * m)).take 16)) ^^^ bytesToBlock (cbcChainAt D.ivBytes D.ct m))) := by
      simp only [vdec_simdEor16b, AtomSep.Pure.word128OfBytesLE_leBytes128]; dsimp only [cBlk]
      rw [leBytes128_eq_u128ToBytesLE, u128ToBytesLE_eq_blockToBytesLE,
        bytesToU128LE_eq_bytesToBlock (by simp; omega),
        bytesToU128LE_eq_bytesToBlock (cbcChainAt_length D.hiv (by omega))]
    have hout_merge : (ptsTo outPtr .full (cbcPrefixBytes D.keyBytes D.ivBytes D.ct m) ∗
        ptsTo (outPtr + BitVec.ofNat 64 (16 * m)) .full
          (blockToBytesLE (aes256Dec (bytesToKey32 D.keyBytes)
            (bytesToBlock ((D.ct.drop (16 * m)).take 16)) ^^^ bytesToBlock (cbcChainAt D.ivBytes D.ct m)))) =
        ptsTo outPtr .full (cbcPrefixBytes D.keyBytes D.ivBytes D.ct (m + 1)) := by
      rw [← cbcPrefixBytes_step1 D.keyBytes D.ivBytes D.ct (m := m) (by omega),
        ptsTo_append (by rw [cbcPrefixBytes_length (by omega), length_blockToBytesLE]; omega),
        cbcPrefixBytes_length (by omega)]
    iDestruct (Entails.of_eq hplain_eq) with [houtCur] as houtCur
    iDestruct (Entails.of_eq hout_merge) with [hout houtCur] as hout
    iDestruct (Entails.of_eq hct_sp.symm) with [hctPre hctCur hctPost] as hct
    reclaim16 [h2672]
    cases r' with
    | zero =>
      have hm1 : m + 1 = D.numBlocks := by omega
      wp_branch hne; · exfalso; revert hne; decide
      wp_block; dsimp only [aes256CbcDecrypt_ir_22]; wp_steps; wp_jump
      iDestruct (Entails.of_eq (by rw [hm1])) with [hch] as hch
      iDestruct (Entails.of_eq (by rw [hm1])) with [hout] as hout
      iDestruct (Entails.of_eq (by rw [Nat.mul_zero, ptsToUninit_zero])) with [houtRest] as _
      refine AtomSep.IPM.EnvsEntails.conseq_goal hcont ?_; iFrame
    | succ r'' =>
      have hm1 : D.numBlocks - (r'' + 1) = m + 1 := by omega
      have hr_sub := bv_sub_one_ofNat (n := r'' + 2) (by omega) (by omega)
      wp_branch hne
      · rw [bv_sub_one_ofNat (by omega) hg_lt, hr_sub, show 16 * m + 16 = 16 * (m + 1) by omega]
        have hih := ih (g - 1) (by omega) (by omega) (by omega) (by omega)
        dsimp only at hih; rw [hm1] at hih
        refine AtomSep.IPM.EnvsEntails.conseq_goal hih ?_; iFrame
      · exfalso; have := bv_ofNat_eq_zero (by omega : r'' + 1 < 2 ^ 64) (by simpa [hr_sub] using hne); omega

private theorem dec_unpad_from_blk39 (D : DecCtx onExit pl ctx)
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    (outPtr : BitVec 64) (hout_ne : outPtr ≠ 0#64) (hout_bnd : outPtr.toNat + D.ct.length < 2 ^ 64)
    (hpost : D.PostOk ab post) :
    D.UnpadState ab outPtr (cbcPrefixBytes D.keyBytes D.ivBytes D.ct D.numBlocks) ⊢
    wpBlock onExit D.cfg aes256CbcDecryptIR ab post 39
      [.i64 (BitVec.ofNat 64 D.numBlocks), .i64 outPtr,
       .i64 (BitVec.ofNat 64 D.ct.length), .i64 D.sretPtr] tailPost := by
  have _hchk_drop := D.chk_c 7 1 1 16 (by have := D.hmcs256; omega)
  have _hchk_dealloc := D.chk_c 0 3 0 D.deallocStack D.hmcsDealloc
  have hnb_def : D.numBlocks = D.ct.length / 16 := rfl
  have hct_pos := D.hct_pos; have hct_mod := D.hct_mod; have hct_lt := D.hct_lt
  set decBs := cbcPrefixBytes D.keyBytes D.ivBytes D.ct D.numBlocks
  have hnb_pos : 0 < D.numBlocks := by omega
  have hdec_len : decBs.length = 16 * D.numBlocks := cbcPrefixBytes_length (le_refl _)
  have hdec_len_ct : decBs.length = D.ct.length := by omega
  have hblk_off : BitVec.ofNat 64 (D.numBlocks - 1) <<< 4 = BitVec.ofNat 64 (16 * (D.numBlocks - 1)) :=
    lsl4_eq (by omega)
  have hret30 : ∀ (pa' sa' : Nat),
      D.physAvail - mallocPhysCost D.ct.length ≤ pa' → D.slotsAvail - mallocSlotsCost D.ct.length ≤ sa' →
      (ptsToUninit (ab 0) 2912 ∗ ptsToUninit (ab 0 + 2912#64) 976 ∗ ptsToUninit (ab 0 + 3888#64) 16 ∗
        AesCbcDecResultOwn pl D.block D.sretPtr D.keyBytes D.ivBytes D.ct ∗
        ptsTo D.ctPtr D.dqCt D.ct ∗ ptsTo D.keyPtr D.dqKey D.keyBytes ∗
        ptsTo D.ivPtr D.dqIv D.ivBytes ∗ ptsToU8 (pl.symAddr featuresAesStorageSym) D.dqSt 1#8 ∗
        D.heap pa' sa') ⊢
      wpBlock onExit D.cfg aes256CbcDecryptIR ab post 30 [] tailPost := by
    intro pa' sa' hpa hsa
    iStart as [ha0 [ha2912 [ha3888 [hres [hct [hkey [hiv [hst hhp]]]]]]]]
    wp_block; dsimp only [aes256CbcDecrypt_ir_30]; wp_steps
    iDestruct (Entails.of_eq (by
      simpa only [uninitChunks, List.sum_cons, List.sum_nil, Nat.reduceAdd] using
        (ptsToUninit_zero_eq_chunks (ab 0) 2912 976 [16] (by decide)).symm))
      with [ha0 ha2912 ha3888] as hframe
    wp_ret_raw; refine AtomSep.IPM.EnvsEntails.conseq_goal hpost ?_
    dsimp only [DecCtx.PostVal]; iSplitR [hframe]
    · iExists pa', sa'; iSplitL []; · iPureIntro; exact ⟨hpa, hsa⟩
      iFrame
    · iFrame
  have hfail43 : pkcs7Unpad decBs = none → D.UnpadState ab outPtr decBs ⊢
      wpBlock onExit D.cfg aes256CbcDecryptIR ab post 43
        [.i64 outPtr, .i64 (BitVec.ofNat 64 D.ct.length), .i64 D.sretPtr] tailPost := by
    intro hnone; dsimp only [DecCtx.UnpadState]
    iStart as [#hctx [ha0 [ha2912 [ha3888 [hout [hblk [hhp [hst [hsret [hct [hkey hiv]]]]]]]]]]]
    dsimp only [DecCtx.cfg]; wp_block; dsimp only [aes256CbcDecrypt_ir_43]; wp_steps
    iDestruct (spec_dropDec_v2 onExit D.hc (ab 0 + 2912#64) D.dqSt) with [#hctx] as hc
    cbc_call dropDecryptorHwUninitSpec with [ha2912 hst] by exact rfl
    iIntros _ [ha2912 hst]; wp_steps
    iMod (ptsTo_reclaim_len D.ct.length hdec_len_ct) with [hout] as houtU
    iDestruct (fnSpec_c "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" 3 0 D.deallocStack
      (D.hdealloc outPtr (D.physAvail - mallocPhysCost D.ct.length) (D.slotsAvail - mallocSlotsCost D.ct.length)))
      with [#hctx] as hc
    cbc_call freeBlockBudgetSpec with [houtU hblk hhp] by exact ⟨rfl, hout_ne⟩
    iIntros hhp; wp_steps; rw [dec_sym14_eq]; simp only [BitVec.add_zero]; wp_jump
    iApply (hret30 (D.physAvail - mallocPhysCost D.ct.length + freePhysRefund D.ct.length)
      (D.slotsAvail - mallocSlotsCost D.ct.length) (by omega) (le_refl _))
    dsimp only [AesCbcDecResultOwn]
    rw [aesCbcDecrypt_of_aligned aes256Dec (bytesToKey D.keyBytes) (bytesToBlock D.ivBytes) (by omega),
      bytesToKey_eq_bytesToKey32, ← cbcPrefixBytes_full, hnone]
    simp only [show ¬ (D.ct.length = 0 ∨ D.ct.length % 16 ≠ 0) by omega, ↓reduceIte]; iFrame
  set lastIdx := 16 * (D.numBlocks - 1) + 15; set lastB := decBs.getD lastIdx 0#8
  have hsp_last := ptsTo_split_byte_at (ptr := outPtr) (bs := decBs) (j := lastIdx) (by omega) (by omega)
  dsimp only [DecCtx.UnpadState]
  iStart as [#hctx [ha0 [ha2912 [ha3888 [hout [hblk [hhp [hst [hsret [hct [hkey hiv]]]]]]]]]]]
  dsimp only [DecCtx.cfg]
  iDestruct (Entails.of_eq hsp_last) with [hout] as [houtPre [houtLast houtPost]]
  wp_block; dsimp only [aes256CbcDecrypt_ir_39]; wp_steps
  rw [bv_sub_one_ofNat hnb_pos (by omega), hblk_off,
    show outPtr + BitVec.ofNat 64 (16 * (D.numBlocks - 1)) + 15#64 = outPtr + BitVec.ofNat 64 lastIdx by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]]
  wp_steps; wp_branch hbad
  · iDestruct (Entails.of_eq hsp_last.symm) with [houtPre houtLast houtPost] as hout
    dsimp only [Arm64.ConditionHolds] at hbad; rw [bad_last_cc_iff, decide_eq_true_iff] at hbad
    iApply (hfail43 (pkcs7Unpad_of_bad_last hdec_len hnb_pos hbad)); dsimp only [DecCtx.UnpadState]; iFrame
  · iDestruct (Entails.of_eq hsp_last.symm) with [houtPre houtLast houtPost] as hout
    dsimp only [Arm64.ConditionHolds] at hbad
    rw [bad_last_cc_iff, decide_eq_false_iff_not, not_not] at hbad
    have hgood1 : 1 ≤ lastB.toNat := hbad.1; have hgood2 : lastB.toNat ≤ 16 := hbad.2
    wp_block; dsimp only [aes256CbcDecrypt_ir_40]; wp_steps; wp_jump
    rw [← List.getD_eq_getElem?_getD,
      show BitVec.zeroExtend 64 (BitVec.zeroExtend 32 lastB) = BitVec.zeroExtend 64 lastB by
        apply BitVec.eq_of_toNat_eq; simp,
      show BitVec.zeroExtend 64 16#32 = 16#64 from rfl, sub16_zext_eq lastB hgood2]
    set startIdx := 16 - lastB.toNat
    have hscan : ∀ (rem : Nat) (_hrem : rem ≤ 15 - startIdx),
        (∀ i, startIdx ≤ i → i < 15 - rem → decBs.getD (16 * (D.numBlocks - 1) + i) 0#8 = lastB) →
        D.UnpadState ab outPtr decBs ⊢
        wpBlock onExit D.cfg aes256CbcDecryptIR ab post 41
          [.i64 (BitVec.ofNat 64 (15 - rem)), .i64 (BitVec.ofNat 64 startIdx),
           .i64 (BitVec.ofNat 64 (D.numBlocks - 1)), .i64 (BitVec.ofNat 64 D.ct.length),
           .i64 (outPtr + BitVec.ofNat 64 (16 * (D.numBlocks - 1))),
           .i64 (BitVec.zeroExtend 64 lastB), .i64 D.sretPtr, .i64 outPtr] tailPost := by
      intro rem; induction rem with
      | zero =>
        intro _ hall; dsimp only [DecCtx.UnpadState]
        iStart as [#hc [ha0 [ha2912 [ha3888 [hout [hblk [hhp [hst [hsret [hct [hkey hiv]]]]]]]]]]]
        dsimp only [DecCtx.cfg]
        wp_block; dsimp only [aes256CbcDecrypt_ir_41]; wp_steps; wp_branch heq15; swap; · exfalso; revert heq15; decide
        wp_block; dsimp only [aes256CbcDecrypt_ir_44]; wp_steps
        rw [hblk_off, ← BitVec.ofNat_add, show startIdx + 16 * (D.numBlocks - 1) = D.ct.length - lastB.toNat by omega]
        wp_branch hhi
        · exact False.elim (not_sub_hi_of_le (by omega) (by omega) (by omega) hhi)
        wp_block; dsimp only [aes256CbcDecrypt_ir_45]; wp_steps
        iDestruct (spec_dropDec_v2 onExit D.hc (ab 0 + 2912#64) D.dqSt) with [#hc] as hcDrop
        cbc_call dropDecryptorHwUninitSpec with [ha2912 hst] by exact rfl
        iIntros _ [ha2912 hst]; wp_steps; wp_jump
        set pt := decBs.take (D.ct.length - lastB.toNat)
        have hpt_len : pt.length = D.ct.length - lastB.toNat := by simp [pt]; omega
        iDestruct (Entails.of_eq (by
          simpa [pt, hpt_len] using ptsTo_take_drop_eq outPtr .full decBs (k := pt.length) (by omega) (by omega)))
          with [hout] as [hptOut hpadTail]
        iMod (ptsTo_reclaim_len (bs := decBs.drop (D.ct.length - lastB.toNat)) (D.ct.length - pt.length)
          (by rw [List.length_drop, hdec_len_ct, hpt_len])) with [hpadTail] as hpadTailU
        iApply (hret30 (D.physAvail - mallocPhysCost D.ct.length)
          (D.slotsAvail - mallocSlotsCost D.ct.length) (le_refl _) (le_refl _))
        dsimp only [AesCbcDecResultOwn]
        rw [aesCbcDecrypt_of_aligned aes256Dec (bytesToKey D.keyBytes) (bytesToBlock D.ivBytes) (by omega),
          bytesToKey_eq_bytesToKey32, ← cbcPrefixBytes_full,
          pkcs7Unpad_of_all_eq hdec_len hnb_pos hgood1 hgood2 hall,
          show 16 * D.numBlocks = D.ct.length by omega]
        dsimp only
        iSplitL [ha0]; · iExact ha0
        iSplitL [ha2912]; · iExact ha2912
        iSplitL [ha3888]; · iExact ha3888
        iSplitR [hct hkey hiv hst hhp]
        · iExists outPtr; iSplitL []
          · iPureIntro; exact ⟨hout_ne, by dsimp only [pt, lastB, lastIdx] at *; omega⟩
          · rw [hpt_len]; unfold ptsToU64; iFrame
        · iFrame
      | succ rem' ih =>
        intro hrem hall; set j := 15 - (rem' + 1); have hj_lt : j < 15 := by omega
        dsimp only [DecCtx.UnpadState]
        iStart as [#hc [ha0 [ha2912 [ha3888 [hout [hblk [hhp [hst [hsret [hct [hkey hiv]]]]]]]]]]]
        dsimp only [DecCtx.cfg]
        wp_block; dsimp only [aes256CbcDecrypt_ir_41]; wp_steps; wp_branch heq15
        · have heq : BitVec.ofNat 64 j = BitVec.ofNat 64 15 := by
            simpa [AtomSep.conditionHolds_EQ_subPState, beq_iff_eq] using heq15
          exact False.elim (bv_ofNat_ne_of_ne (by omega) (by decide) (by omega) heq)
        set byteIdx := 16 * (D.numBlocks - 1) + j
        have hsp_j := ptsTo_split_byte_at (ptr := outPtr) (bs := decBs) (j := byteIdx) (by omega) (by omega)
        wp_block; dsimp only [aes256CbcDecrypt_ir_42]
        iDestruct (Entails.of_eq hsp_j) with [hout] as [houtPre [houtJ houtPost]]
        wp_steps; wp_branch hbeq
        · iDestruct (Entails.of_eq hsp_j.symm) with [houtPre houtJ houtPost] as hout
          simp only [AtomSep.conditionHolds_EQ_subPState, beq_iff_eq] at hbeq
          have hb_eq : decBs.getD byteIdx 0#8 = lastB := by
            rw [List.getD_eq_getElem?_getD]; exact (zext32_inj hbeq.symm).symm
          rw [bv_add_one_ofNat, show j + 1 = 15 - rem' by omega]
          iApply (ih (by omega) fun i hi1 hi2 =>
            if hij : i = j then by subst hij; exact hb_eq else hall i hi1 (by omega))
          dsimp only [DecCtx.UnpadState]; iFrame
        · iDestruct (Entails.of_eq hsp_j.symm) with [houtPre houtJ houtPost] as hout
          simp only [AtomSep.conditionHolds_EQ_subPState, beq_eq_false_iff_ne] at hbeq
          have hb_ne : decBs.getD byteIdx 0#8 ≠ lastB := fun heq => by
            rw [List.getD_eq_getElem?_getD] at heq
            exact hbeq (by rw [heq]; apply BitVec.eq_of_getLsbD_eq; intro k hk; simp [hk])
          iApply (hfail43 (pkcs7Unpad_of_mismatch hdec_len hnb_pos hgood1 hgood2
            (by dsimp only [j, startIdx, lastB, lastIdx] at *; omega) hj_lt hb_ne))
          dsimp only [DecCtx.UnpadState]; iFrame
    have h0 := hscan (15 - startIdx) (le_refl _) (by intro i h1 h2; omega)
    rw [show 15 - (15 - startIdx) = startIdx by omega] at h0
    refine AtomSep.IPM.EnvsEntails.conseq_goal h0 ?_; dsimp only [DecCtx.UnpadState]; iFrame

/-! ## 4. Main Body (`B8 → B11 → B12 → B13..B19 → B39`) -/

private theorem dec_blk17_ok (D : DecCtx onExit pl ctx)
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    (rvAlloc : BitVec 64) (pad480 : List (BitVec 8))
    (hpad480 : pad480.length = 480) (hrvAlloc_ne : rvAlloc ≠ 0#64)
    (hrvAlloc_bnd : rvAlloc.toNat + D.ct.length < 2 ^ 64) (hpost : D.PostOk ab post) :
    (ctx ∗ roundKeys15At (ab 0 + 3152#64) .full D.dk ∗
      ptsTo (ab 0 + 3872#64) .full (leBytes128 (bytesToU128LE (cbcChainAt D.ivBytes D.ct (17 * D.q17)))) ∗
      ptsToUninit (ab 0) 256 ∗ ptsToUninit (ab 0 + 1232#64) 272 ∗ ptsToUninit (ab 0 + 2672#64) 16 ∗
      ptsTo D.ctPtr D.dqCt D.ct ∗ ptsTo rvAlloc .full (cbcPrefixBytes D.keyBytes D.ivBytes D.ct (17 * D.q17)) ∗
      ptsToUninit (rvAlloc + BitVec.ofNat 64 (272 * D.q17)) (D.ct.length - 272 * D.q17) ∗
      D.SharedBase ab rvAlloc pad480) ⊢
    wpBlock onExit D.cfg aes256CbcDecryptIR ab post 17
      [.i64 (BitVec.ofNat 64 D.rem), .i64 (BitVec.ofNat 64 D.numBlocks),
       .i64 (BitVec.ofNat 64 (17 * D.q17)), .i64 rvAlloc, .i64 D.ctPtr,
       .i64 (BitVec.ofNat 64 D.ct.length), .i64 D.sretPtr] tailPost := by
  have hnb_def : D.numBlocks = D.ct.length / 16 := rfl
  have hq17_def : D.q17 = D.numBlocks / 17 := rfl
  have hrem_def : D.rem = D.numBlocks % 17 := by dsimp only [DecCtx.rem, DecCtx.q17]; omega
  have hct_pos := D.hct_pos; have hct_mod := D.hct_mod; have hct_lt := D.hct_lt
  have hblk39 :
      (ctx ∗ roundKeys15At (ab 0 + 3152#64) .full D.dk ∗
        ptsTo (ab 0 + 3872#64) .full (leBytes128 (bytesToU128LE (cbcChainAt D.ivBytes D.ct D.numBlocks))) ∗
        ptsToUninit (ab 0) 256 ∗ ptsToUninit (ab 0 + 1232#64) 272 ∗ ptsToUninit (ab 0 + 2672#64) 16 ∗
        ptsTo D.ctPtr D.dqCt D.ct ∗ ptsTo rvAlloc .full (cbcPrefixBytes D.keyBytes D.ivBytes D.ct D.numBlocks) ∗
        D.SharedBase ab rvAlloc pad480) ⊢
      wpBlock onExit D.cfg aes256CbcDecryptIR ab post 39
        [.i64 (BitVec.ofNat 64 D.numBlocks), .i64 rvAlloc,
         .i64 (BitVec.ofNat 64 D.ct.length), .i64 D.sretPtr] tailPost := by
    iStart as [#hc [hrk [hch [ha0 [ha1232 [ha2672 [hct [hout hsh]]]]]]]]
    dsimp only [DecCtx.SharedBase]
    iDestruct hsh as [h2912ek [h3392 [ha256 [ha1504 [ha2688 [ha3888 [hblk [hhp [hst [hsret [hkey hiv]]]]]]]]]]]
    iDestruct (Entails.of_eq (roundKeys15At_eq_ptsTo (ab 0 + 3152#64) .full D.dk)) with [hrk] as hrk
    iMod (ptsTo_reclaim_len 240 (roundKeys15Bytes_length D.ek)) with [h2912ek] as h2912ek
    iMod (ptsTo_reclaim_len 240 (roundKeys15Bytes_length D.dk)) with [hrk] as hrk
    iMod (ptsTo_reclaim_len 480 hpad480) with [h3392] as h3392
    reclaim16 [hch]
    iDestruct (Entails.of_eq (ptsToUninit_eq_chunks (ab 0) 2912 [240, 240, 480, 16] (by decide) (by decide)).symm)
      with [h2912ek hrk h3392 hch] as ha2912
    iDestruct (Entails.of_eq (ptsToUninit_zero_eq_chunks (ab 0) 256 976 [272, 1168, 16, 224] (by decide)).symm)
      with [ha0 ha256 ha1232 ha1504 ha2672 ha2688] as ha0
    iApply (dec_unpad_from_blk39 D rvAlloc hrvAlloc_ne hrvAlloc_bnd hpost)
    dsimp only [DecCtx.UnpadState]; iFrame
  iStart as [#hc [hrk [hch [ha0 [ha1232 [ha2672 [hct [hout [houtU hsh]]]]]]]]]
  dsimp only [DecCtx.cfg]
  wp_block; dsimp only [aes256CbcDecrypt_ir_17]; wp_steps; wp_branch hhi17
  · exact False.elim (not_sub_hi_of_le (by omega) (by decide) (by omega) hhi17)
  wp_block; dsimp only [aes256CbcDecrypt_ir_18]; wp_steps
  by_cases hrem0 : D.rem = 0
  · have h17q_all : 17 * D.q17 = D.numBlocks := by omega
    wp_branch heq18
    · iDestruct (Entails.of_eq (by rw [h17q_all])) with [hch] as hch
      iDestruct (Entails.of_eq (by rw [h17q_all])) with [hout] as hout
      iDestruct (Entails.of_eq (by rw [show D.ct.length - 272 * D.q17 = 0 by omega, ptsToUninit_zero]))
        with [houtU] as _
      refine AtomSep.IPM.EnvsEntails.conseq_goal hblk39 ?_; iFrame
    · exfalso; rw [h17q_all] at heq18; simp [AtomSep.conditionHolds_EQ_subPState] at heq18
  · wp_branch heq18
    · have heq : BitVec.ofNat 64 D.numBlocks = BitVec.ofNat 64 (17 * D.q17) := by
        simpa [AtomSep.conditionHolds_EQ_subPState, beq_iff_eq] using heq18
      exact False.elim (bv_ofNat_ne_of_ne (by omega) (by omega) (by omega) heq)
    wp_block; dsimp only [aes256CbcDecrypt_ir_19]; wp_steps; wp_jump; rw [lsl4_eq (by omega)]
    have hloop1 := dec_rem1_loop D (ab := ab) (post := post) (tailPost := tailPost) rvAlloc
      (ptsToUninit (ab 0) 256 ∗ ptsToUninit (ab 0 + 1232#64) 272 ∗ D.SharedBase ab rvAlloc pad480)
      (by iStart as [#hc1 [hrk1 [hch1 [ha2672_1 [hct1 [hout1 [ha0_1 [ha1232_1 hsh1]]]]]]]]
          refine AtomSep.IPM.EnvsEntails.conseq_goal hblk39 ?_; iFrame)
      D.rem (2 ^ 64 - 1) (by omega) (by omega) (by omega) (by omega)
    dsimp only at hloop1
    rw [show (BitVec.ofNat 64 (2 ^ 64 - 1) : BitVec 64) = 18446744073709551615#64 from rfl,
      show D.numBlocks - D.rem = 17 * D.q17 by omega] at hloop1
    iDestruct (Entails.of_eq (by rw [show 272 * D.q17 = 16 * (17 * D.q17) by omega,
      show D.ct.length - 16 * (17 * D.q17) = 16 * D.rem by omega])) with [houtU] as houtU
    refine AtomSep.IPM.EnvsEntails.conseq_goal hloop1 ?_; iFrame

private theorem dec_blk13_ok (D : DecCtx onExit pl ctx)
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    (hab_va : (ab 0).toNat + 3904 ≤ Arm64.USER_VA_LIMIT)
    (rvAlloc : BitVec 64) (pad480 : List (BitVec 8))
    (hpad480 : pad480.length = 480) (hrvAlloc_ne : rvAlloc ≠ 0#64)
    (hrvAlloc_bnd : rvAlloc.toNat + D.ct.length < 2 ^ 64) (hpost : D.PostOk ab post) :
    (ctx ∗ roundKeys15At (ab 0 + 3152#64) .full D.dk ∗
      ptsTo (ab 0 + 3872#64) .full (leBytes128 (bytesToU128LE (cbcChainAt D.ivBytes D.ct 0))) ∗
      ptsToUninit (ab 0) 256 ∗ ptsToUninit (ab 0 + 1232#64) 272 ∗ ptsToUninit (ab 0 + 2672#64) 16 ∗
      ptsTo D.ctPtr D.dqCt D.ct ∗ ptsToUninit rvAlloc D.ct.length ∗
      D.SharedBase ab rvAlloc pad480) ⊢
    wpBlock onExit D.cfg aes256CbcDecryptIR ab post 13
      [.i64 (BitVec.ofNat 64 D.ct.length), .i64 (BitVec.ofNat 64 D.numBlocks), .i64 D.ctPtr,
       .i64 rvAlloc, .i64 (BitVec.ofNat 64 D.numBlocks), .i64 D.sretPtr] tailPost := by
  have hnb_def : D.numBlocks = D.ct.length / 16 := rfl
  have hq17_def : D.q17 = D.numBlocks / 17 := rfl
  have hrem_def : D.rem = D.numBlocks % 17 := by dsimp only [DecCtx.rem, DecCtx.q17]; omega
  have hct_pos := D.hct_pos; have hct_mod := D.hct_mod; have hct_lt := D.hct_lt
  have hct_toNat : (BitVec.ofNat 64 D.ct.length).toNat = D.ct.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hblk17 := dec_blk17_ok D (ab := ab) (post := post) (tailPost := tailPost)
    rvAlloc pad480 hpad480 hrvAlloc_ne hrvAlloc_bnd hpost
  iStart as [#hctx [hrk [hch [hlow0 [hlow1232 [hlow2672 [hct [hrvU hsh]]]]]]]]
  dsimp only [DecCtx.cfg]
  wp_block; dsimp only [aes256CbcDecrypt_ir_13]; wp_steps
  rw [show (17361641481138401520#64 &&& 18446744073709486080#64 ||| 61681#64 : BitVec 64) =
      0xf0f0f0f0f0f0f0f1#64 from rfl, div17_magic_bv hct_mod hct_lt,
    show BitVec.ofNat 64 D.q17 + (BitVec.ofNat 64 D.q17 <<< 4) = BitVec.ofNat 64 (17 * D.q17) by
      rw [lsl4_eq (by omega), ← BitVec.ofNat_add]; congr 1; omega,
    show BitVec.ofNat 64 D.numBlocks - BitVec.ofNat 64 (17 * D.q17) = BitVec.ofNat 64 D.rem by
      apply BitVec.eq_of_toNat_eq; simp [DecCtx.rem, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega]
  wp_branch hcc13
  · exact False.elim (not_sub_cc_of_le (by omega) (by omega) (by omega) hcc13)
  wp_block; dsimp only [aes256CbcDecrypt_ir_14]; wp_steps
  by_cases hlt272 : D.ct.length < 272
  · have hq0 : D.q17 = 0 := by omega
    wp_branch hcc14
    · rw [hq0] at hblk17 ⊢; simp only [Nat.mul_zero]
      simp only [Nat.mul_zero, Nat.sub_zero, BitVec.add_zero, cbcPrefixBytes_zero, ptsTo_nil] at hblk17
      refine AtomSep.IPM.EnvsEntails.conseq_goal hblk17 ?_; iFrame
    · exfalso; dsimp only [Arm64.ConditionHolds] at hcc14
      rw [VDec.IR.subPState_c_eq_decide, Bool.not_eq_false', decide_eq_true_iff, hct_toNat,
        show (272#64 : BitVec 64).toNat = 272 from rfl] at hcc14; omega
  · wp_branch hcc14
    · exact False.elim (not_sub_cc_of_le (by omega) (by decide) (by omega) hcc14)
    wp_block; dsimp only [aes256CbcDecrypt_ir_15]; wp_steps; wp_jump
    have hloop17 := dec_par17_loop D (ab := ab) (post := post) (tailPost := tailPost)
      hab_va rvAlloc hrvAlloc_bnd (ptsToUninit (ab 0 + 2672#64) 16 ∗ D.SharedBase ab rvAlloc pad480)
      (by iStart as [#hc1 [hrk1 [hch1 [ha0_1 [ha1232_1 [hct1 [hout1 [houtU1 [ha2672_1 hsh1]]]]]]]]]
          refine AtomSep.IPM.EnvsEntails.conseq_goal hblk17 ?_; iFrame)
      D.q17 (le_refl _) (by omega)
    dsimp only at hloop17
    simp only [Nat.sub_self, Nat.mul_zero, Nat.sub_zero, BitVec.add_zero, cbcPrefixBytes_zero, ptsTo_nil] at hloop17
    refine AtomSep.IPM.EnvsEntails.conseq_goal hloop17 ?_; iFrame

private theorem dec_blk11_ok (D : DecCtx onExit pl ctx)
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    (hab : AllocaBaseBoundsMod16Ok [3904] aes256CbcDecryptHints.layout.allocaOffs ab)
    (pad480 : List (BitVec 8)) (hpad480 : pad480.length = 480) (hpost : D.PostOk ab post) :
    (ctx ∗ ptsToUninit (ab 0) 264 ∗ ptsToUninit (ab 0 + 264#64) 968 ∗
      ptsTo (ab 0 + 1232#64) .full (D.aes960 pad480) ∗
      ptsTo (ab 0 + 2192#64) .full (roundKeys15Bytes D.ek ++ roundKeys15Bytes D.dk) ∗
      roundKeys15At (ab 0 + 2672#64) .full D.ek ∗
      ptsTo (ab 0 + 2912#64) .full (D.aes960 pad480) ∗ ptsToUninit (ab 0 + 3872#64) 32 ∗
      ptsToUninit D.sretPtr 24 ∗ ptsTo D.ctPtr D.dqCt D.ct ∗ ptsTo D.keyPtr D.dqKey D.keyBytes ∗
      ptsTo D.ivPtr D.dqIv D.ivBytes ∗ ptsToU8 (pl.symAddr featuresAesStorageSym) D.dqSt 1#8 ∗
      D.heap D.physAvail D.slotsAvail) ⊢
    wpBlock onExit D.cfg aes256CbcDecryptIR ab post 11
      [.i64 D.ivPtr, .i64 (BitVec.ofNat 64 D.ct.length), .i64 D.ctPtr, .i64 D.sretPtr] tailPost := by
  have _hchk_mc := D.chk_c 6 3 1 0 (Nat.zero_le _)
  have _hchk_shim := D.chk_c 2 0 0 0 (Nat.zero_le _)
  have _hchk_alloc := D.chk_c 1 2 1 D.allocStack D.hmcsAlloc
  have ⟨_, hab_va⟩ := hab.1 0 3904 rfl
  have hab_m16 : (ab 0).toNat % 16 = 0 := by simpa using hab.2 0 16 rfl
  have hct_pos := D.hct_pos; have hct_lt := D.hct_lt; have hct_max := D.hct_max
  have hslots := D.hslots; have hphys := D.hphys
  have haes960_len := aes960Bytes_length D.keyBytes hpad480
  set w0 : BitVec 64 := D.ek[0].truncate 64
  set w0Bytes : List (BitVec 8) := Arm64.leBytes64 w0
  set tail952 := (D.aes960 pad480).drop 8
  have hw0_len : w0Bytes.length = 8 := rfl
  have htail952_len : tail952.length = 952 := by dsimp only [tail952]; rw [List.length_drop, haes960_len]
  have hw0_take : (D.aes960 pad480).take 8 = w0Bytes := by
    dsimp only [DecCtx.aes960, aes960Bytes]
    rw [List.append_assoc, List.take_append_of_le_length (by rw [roundKeys15Bytes_length]; decide),
      roundKeys15Bytes, LibsignalBinary.Proofs.Crypto.Aes.Armv8ExpandBase.roundKeys15_toList_eq]
    simp only [List.map_cons, List.flatten_cons, ← leBytes128_eq_u128ToBytesLE, Arm64.leBytes128,
      List.append_assoc, List.take_left' (by rfl : (Arm64.leBytes64 _).length = 8)]
    rfl
  set dec968 := tail952 ++ blockToBytesLE (bytesToBlock D.ivBytes)
  have hdec968_len : dec968.length = 968 := by simp [dec968, htail952_len, length_blockToBytesLE]
  iStart as [#hctx [h0 [h264 [h1232 [h2192 [h2672 [h2912 [h3872 [hsret [hct [hkey [hiv [hst hhp]]]]]]]]]]]]]
  dsimp only [DecCtx.cfg]; wp_block; dsimp only [aes256CbcDecrypt_ir_11]
  iDestruct (Entails.of_eq (show ptsTo (ab 0 + 1232#64) .full (D.aes960 pad480) =
      (ptsTo (ab 0 + 1232#64) .full w0Bytes ∗ ptsTo (ab 0 + 1240#64) .full tail952) by
    rw [ptsTo_take_drop_eq (ab 0 + 1232#64) .full (D.aes960 pad480) (k := 8)
        (by rw [haes960_len]; decide) (by rw [haes960_len]; decide),
      hw0_take, BitVec.add_assoc]; rfl)) with [h1232] as [h1232w0 h1240]
  iMod (ptsTo_reclaim_len 960 haes960_len) with [h2912] as h2912
  iDestruct (Entails.of_eq (ptsToUninit_split2_add (ab 0) 2912 952 8 (by decide))) with [h2912] as [h2912a h3864a]
  iDestruct (Entails.of_eq (ptsToUninit_split2_add (ab 0) 3872 8 24 (by decide))) with [h3872] as [h3872a h3880]
  iDestruct (ptsToUninit_merge_entails (by rw [BitVec.add_assoc]; rfl) rfl) with [h3864a h3872a] as h3864U
  wp_steps
  rw [show (ab 0 + 1232#64) ||| 8#64 = ab 0 + 1240#64 by
    rw [aligned16_or_eq_add (alloca_add_mod16 hab_va hab_m16 (by decide) (by decide)) (by decide : 8 < 16),
      BitVec.add_assoc]; rfl]
  cbc_memcpy_stack D, hctx, hab_va, tail952, htail952_len with [h2912a h1240] as [h2912a h1240]
  iDestruct (Entails.of_eq (show ptsTo D.ivPtr D.dqIv D.ivBytes =
      ptsTo D.ivPtr D.dqIv (leBytes128 (bytesToBlock D.ivBytes)) from ptsTo_eq_ptsToU128 D.hiv))
    with [hiv] as hiv
  wp_steps
  iDestruct (Entails.of_eq (by
    simpa only [htail952_len, Nat.reduceAdd] using
      iv_append_merge (ab 0) 2912 tail952 D.ivBytes (by rw [htail952_len]; decide)))
    with [h2912a h3864U] as h2912
  cbc_memcpy_stack D, hctx, hab_va, dec968, hdec968_len with [h264 h2912] as [h264 h2912]
  iDestruct (shim_fnSpec D.hshim) with [#hctx] as hc; wp_call; wp_steps
  iDestruct (spec_alloc_v2 D.halloc) with [#hctx] as hc
  cbc_call rdlAllocUninitSpec with [hhp] by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals try simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : D.ct.length < 2 ^ 64),
      show (BitVec.zeroExtend 64 1#32).toNat = 1 from rfl]
    all_goals omega
  iIntros rvAlloc [%hallocPost [hrvU [hblk hhp]]]
  rcases hallocPost with ⟨hrvAlloc_ne, _, hrvAlloc_va, _⟩
  have hct_toNat : (BitVec.ofNat 64 D.ct.length).toNat = D.ct.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hrvAlloc_bnd : rvAlloc.toNat + D.ct.length < 2 ^ 64 := by
    have : Arm64.USER_VA_LIMIT < 2 ^ 64 := by decide
    rw [hct_toNat] at hrvAlloc_va; omega
  iDestruct (Entails.of_eq (by rw [hct_toNat])) with [hrvU hblk hhp] as [hrvU [hblk hhp]]
  wp_steps; wp_branch hnull; · exfalso; exact hrvAlloc_ne (by simpa using hnull)
  wp_block; dsimp only [aes256CbcDecrypt_ir_12]
  iDestruct (Entails.of_eq (ptsToUninit_split2_add (ab 0) 3880 8 16 (by decide))) with [h3880] as [h3880a h3888]
  iMod (ptsTo_reclaim_len 968 hdec968_len) with [h2912] as h2912
  iDestruct (ptsToUninit_merge_entails (by rw [BitVec.add_assoc]; rfl) rfl) with [h2912 h3880a] as h2912
  iDestruct (Entails.of_eq (ptsToUninit_split2_add (ab 0) 2912 8 968 (by decide))) with [h2912] as [h2912w0 h2920U]
  wp_steps
  rw [show (ab 0 + 2912#64) ||| 8#64 = ab 0 + 2920#64 by
    rw [aligned16_or_eq_add (alloca_add_mod16 hab_va hab_m16 (by decide) (by decide)) (by decide : 8 < 16),
      BitVec.add_assoc]; rfl]
  cbc_memcpy_stack D, hctx, hab_va, dec968, hdec968_len with [h2920U h264] as [h2920 h264]
  wp_steps; cbc_load_st dec_sym12_eq, hst, 1#8
  wp_branch hst12; · exfalso; revert hst12; decide
  have hdec_split : (ptsTo (ab 0 + 2912#64) .full (leBytes64 (word64OfBytesLE w0Bytes 0)) ∗
      ptsTo (ab 0 + 2920#64) .full dec968) =
      (ptsTo (ab 0 + 2912#64) .full (roundKeys15Bytes D.ek) ∗
       roundKeys15At (ab 0 + 3152#64) .full D.dk ∗ ptsTo (ab 0 + 3392#64) .full pad480 ∗
       ptsTo (ab 0 + 3872#64) .full (leBytes128 (bytesToU128LE (cbcChainAt D.ivBytes D.ct 0)))) := by
    rw [show word64OfBytesLE w0Bytes 0 = w0 from AtomSep.Pure.word64OfBytesLE_leBytes64 w0,
      show dec968 = tail952 ++ blockToBytesLE (bytesToBlock D.ivBytes) from rfl,
      ptsTo_append (by rw [htail952_len, length_blockToBytesLE]; decide), htail952_len, ← sepConj_assoc,
      show (ptsTo (ab 0 + 2912#64) .full w0Bytes ∗ ptsTo (ab 0 + 2920#64) .full tail952) =
          ptsTo (ab 0 + 2912#64) .full (D.aes960 pad480) by
        conv_rhs => rw [← List.take_append_drop 8 (D.aes960 pad480), hw0_take,
          ptsTo_append (by rw [hw0_len, List.length_drop, haes960_len]; decide), hw0_len,
          BitVec.add_assoc, show (2912#64 : BitVec 64) + 8#64 = 2920#64 from rfl]]
    dsimp only [DecCtx.aes960, aes960Bytes]
    rw [List.append_assoc, ptsTo_append (by simp [roundKeys15Bytes_length, hpad480]),
      roundKeys15Bytes_length, BitVec.add_assoc, show (2912#64 : BitVec 64) + 240#64 = 3152#64 from rfl,
      ptsTo_append (by simp [roundKeys15Bytes_length, hpad480]), roundKeys15Bytes_length,
      ← roundKeys15At_eq_ptsTo (ab 0 + 3152#64) .full D.dk, BitVec.add_assoc,
      show (3152#64 : BitVec 64) + 240#64 = 3392#64 from rfl, BitVec.add_assoc,
      show (2920#64 : BitVec 64) + 952#64 = 3872#64 from rfl,
      cbcChainAt_zero, bytesToU128LE_eq_bytesToBlock D.hiv, leBytes128_eq_u128ToBytesLE,
      u128ToBytesLE_eq_blockToBytesLE]; simp only [sepConj_assoc]
  iDestruct (Entails.of_eq hdec_split) with [h2912w0 h2920] as [h2912ek [hrk [h3392 hch]]]
  iDestruct (Entails.of_eq (show ptsTo D.ivPtr D.dqIv (leBytes128 (bytesToBlock D.ivBytes)) =
      ptsTo D.ivPtr D.dqIv D.ivBytes from (ptsTo_eq_ptsToU128 D.hiv).symm)) with [hiv] as hiv
  iMod (ptsTo_reclaim_len 968 hdec968_len) with [h264] as h264
  iMod (ptsTo_reclaim_len 8 hw0_len) with [h1232w0] as h1232w0
  iMod (ptsTo_reclaim_len 952 htail952_len) with [h1240] as h1240
  iMod (ptsTo_reclaim_len 480 (keys480_length D.ek D.dk)) with [h2192] as h2192
  iDestruct (Entails.of_eq (roundKeys15At_eq_ptsTo (ab 0 + 2672#64) .full D.ek)) with [h2672] as h2672
  iMod (ptsTo_reclaim_len 240 (roundKeys15Bytes_length D.ek)) with [h2672] as h2672
  iDestruct (Entails.of_eq (ptsToUninit_zero_eq_chunks (ab 0) 264 968 [8, 952, 480, 240] (by decide)).symm)
    with [h0 h264 h1232w0 h1240 h2192 h2672] as hlow2912
  iDestruct (Entails.of_eq (by
    simpa only [uninitChunks, List.sum_cons, List.sum_nil, Nat.reduceAdd] using
      ptsToUninit_zero_eq_chunks (ab 0) 256 976 [272, 1168, 16, 224] (by decide)))
    with [hlow2912] as [hlow0 [hlow256 [hlow1232 [hlow1504 [hlow2672 hlow2688]]]]]
  rw [lsr4_eq (by omega)]
  iApply (dec_blk13_ok D hab_va rvAlloc pad480 hpad480 hrvAlloc_ne hrvAlloc_bnd hpost)
  dsimp only [DecCtx.SharedBase]; iFrame

private theorem dec_from_blk8_ok (D : DecCtx onExit pl ctx)
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    (hab : AllocaBaseBoundsMod16Ok [3904] aes256CbcDecryptHints.layout.allocaOffs ab)
    (hpost : D.PostOk ab post) :
    (ctx ∗ ptsToUninit D.sretPtr 24 ∗ ptsTo D.ctPtr D.dqCt D.ct ∗ ptsTo D.keyPtr D.dqKey D.keyBytes ∗
      ptsTo D.ivPtr D.dqIv D.ivBytes ∗ ptsToU8 (pl.symAddr featuresAesStorageSym) D.dqSt 1#8 ∗
      D.heap D.physAvail D.slotsAvail ∗ ptsToUninit (ab 0) 3904) ⊢
    wpBlock onExit D.cfg aes256CbcDecryptIR ab post 8
      [.i64 D.keyPtr, .i64 16#64, .i64 D.ivPtr, .i64 (BitVec.ofNat 64 D.ct.length),
       .i64 D.sretPtr, .i64 D.ctPtr] tailPost := by
  have _hchk_exp := D.chk_c 10 2 0 256 D.hmcs256
  have _hchk_inv := D.chk_c 11 2 0 0 (Nat.zero_le _)
  have _hchk_mc := D.chk_c 6 3 1 0 (Nat.zero_le _)
  have ⟨_, hab_va⟩ := hab.1 0 3904 rfl
  iStart as [#hctx [hsret [hct [hkey [hiv [hst [hhp hframe]]]]]]]
  dsimp only [DecCtx.cfg]
  iDestruct (Entails.of_eq (by
    simpa only [uninitChunks, List.sum_cons, List.sum_nil, Nat.reduceAdd] using
      ptsToUninit_zero_eq_chunks (ab 0) 2192 240 [240, 240, 992] (by decide)))
    with [hframe] as [h0_2192 [h2192 [h2432 [h2672 h2912_3904]]]]
  wp_block; dsimp only [aes256CbcDecrypt_ir_8]; wp_steps
  iDestruct (spec_expandKey_v2 onExit D.hc (ab 0 + 2672#64) D.keyPtr D.dqKey D.keyBytes) with [#hctx] as hc
  cbc_call expandKeyVoidSpec with [h2672 hkey] by exact ⟨rfl, rfl, D.hkey⟩
  iIntros [h2672 hkey]; wp_steps
  iDestruct (spec_invKeys_v2 onExit D.hc (ab 0 + 2432#64) (ab 0 + 2672#64) D.ek) with [#hctx] as hc
  cbc_call armv8InvExpandedKeys15UninitSpec with [h2432 h2672] by exact ⟨rfl, rfl⟩
  iIntros [h2432 h2672]
  change AtomSep.IPM.EnvsEntails _ _
    (VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit _ ab (aes256CbcDecrypt_ir_8.ops.drop 7) _ _)
  set frCopy : SepProp :=
    ctx ∗ ptsToUninit (ab 0) 2192 ∗ roundKeys15At (ab 0 + 2432#64) .full D.dk ∗
    ptsToUninit (ab 0 + 2912#64) 992 ∗ ptsToUninit D.sretPtr 24 ∗ ptsTo D.ctPtr D.dqCt D.ct ∗
    ptsTo D.keyPtr D.dqKey D.keyBytes ∗ ptsTo D.ivPtr D.dqIv D.ivBytes ∗
    ptsToU8 (pl.symAddr featuresAesStorageSym) D.dqSt 1#8 ∗ D.heap D.physAvail D.slotsAvail
  refine AtomSep.IPM.EnvsEntails.conseq_goal
    (dec_blk8_copy14 D.ek _ _ frCopy fun env' h0 h4 h107 h106 h105 h104 h103 => ?_) ?_
  · dsimp only [VDec.IR.envGet] at h107 h106 h105 h104 h103
    iStart as [h2672 [hd2 [hk2192 hfr]]]; dsimp only [frCopy]
    iDestruct hfr as [#hctx [h0_2192 [h2432 [h2912_3904 [hsret [hct [hkey [hiv [hst hhp]]]]]]]]]
    wp_jump; rw [h4, h0, h107, h106, h105, h104, h103]
    wp_block; dsimp only [aes256CbcDecrypt_ir_9]; wp_steps
    iSpecialize hk2192 with hd2
    iDestruct (Entails.of_eq (keys480_merge (ab 0) 2192 D.ek D.dk)) with [hk2192 h2432] as h2192
    iDestruct (Entails.of_eq (by
      simpa only [uninitChunks, List.sum_cons, List.sum_nil, Nat.reduceAdd] using
        ptsToUninit_zero_eq_chunks (ab 0) 264 968 [960] (by decide))) with [h0_2192] as [h0 [h264 h1232]]
    iDestruct (Entails.of_eq (by
      simpa only [uninitChunks, List.sum_cons, List.sum_nil, Nat.reduceAdd] using
        ptsToUninit_eq_chunks (ab 0) 2912 [480, 480, 32] (by decide) (by decide)))
      with [h2912_3904] as [h2912 [h3392 h3872]]
    cbc_memcpy_stack D, hctx, hab_va, (roundKeys15Bytes D.ek ++ roundKeys15Bytes D.dk),
      (keys480_length D.ek D.dk) with [h2912 h2192] as [h2912 h2192]
    wp_steps; wp_jump; wp_block; dsimp only [aes256CbcDecrypt_ir_10]
    iMaterialize h3392 as ⟨%pad480, %hpad480, h3392⟩
    iDestruct (Entails.of_eq (aes960_merge (ab 0) 2912 D.keyBytes pad480 hpad480)) with [h2912 h3392] as h2912
    wp_steps
    cbc_memcpy_stack D, hctx, hab_va, (D.aes960 pad480), (aes960Bytes_length D.keyBytes hpad480)
      with [h1232 h2912] as [h1232 h2912]
    wp_steps; wp_branch hbr10; · exfalso; revert hbr10; decide
    iApply (dec_blk11_ok D hab pad480 hpad480 hpost); iFrame
  · iSplitL [h2672]; · iExact h2672
    iSplitL [h2192]; · iExact h2192
    dsimp only [frCopy]; iFrame

/-! ## 5. Unified Entry Dispatch (`B0..B7`) & Public `AbiCallOk` Contracts -/

private abbrev DecPost (pl : LinkPlacement) (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (stProp : SepProp) (sretPtr ctPtr keyPtr ivPtr : BitVec 64)
    (dqCt dqKey dqIv : Dfrac) (ct keyBytes ivBytes : List (BitVec 8))
    (physAvail slotsAvail : Nat) : SepProp :=
  ∃ₛ (pa' sa' : Nat),
    ⌜physAvail - mallocPhysCost ct.length ≤ pa' ∧ slotsAvail - mallocSlotsCost ct.length ≤ sa'⌝ ∗
    (AesCbcDecResultOwn pl block sretPtr keyBytes ivBytes ct ∗ ptsTo ctPtr dqCt ct ∗
      ptsTo keyPtr dqKey keyBytes ∗ ptsTo ivPtr dqIv ivBytes ∗ stProp ∗ heap pa' sa')

private theorem dec_entry_core_ok (hpl : AesCbcPlacement pl) (hc : ctx ⊢ AesCbcHwCtx pl)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (stProp : SepProp)
    (sretPtr ctPtr keyPtr ivPtr : BitVec 64) (dqCt dqKey dqIv : Dfrac)
    (ct keyBytes ivBytes : List (BitVec 8)) (maxReq physAvail slotsAvail mcs : Nat)
    (hmcs256 : 256 ≤ mcs)
    (hblk3 : ∀ (ab : AllocaId → BitVec 64) (tailPost : List Val → SepProp),
      AllocaBaseBoundsMod16Ok [3904] aes256CbcDecryptHints.layout.allocaOffs ab →
      keyBytes.length = 32 → ivBytes.length = 16 → 0 < ct.length → ct.length % 16 = 0 →
      ct.length < 2 ^ 63 → ct.length ≤ maxReq → ctPtr.toNat + ct.length < 2 ^ 64 →
      mallocSlotsCost ct.length ≤ slotsAvail → mallocPhysCost ct.length ≤ physAvail →
      (ctx ∗ ptsToUninit sretPtr 24 ∗ ptsTo ctPtr dqCt ct ∗ ptsTo keyPtr dqKey keyBytes ∗
        ptsTo ivPtr dqIv ivBytes ∗ stProp ∗ heap physAvail slotsAvail ∗ ptsToUninit (ab 0) 3904) ⊢
      wpBlock onExit (CallCfg.ofFn pl aes256CbcDecryptMachCFG aes256CbcDecryptHints mcs .sysv)
        aes256CbcDecryptIR ab
        (fun _ => DecPost pl heap block stProp sretPtr ctPtr keyPtr ivPtr dqCt dqKey dqIv
          ct keyBytes ivBytes physAvail slotsAvail ∗ ptsToUninit (ab 0) 3904 ∗ emp)
        3 [.i64 sretPtr, .i64 16#64, .i64 ivPtr, .i64 ctPtr, .i64 keyPtr,
           .i64 (BitVec.ofNat 64 ct.length)] tailPost) :
    AbiCallOk onExit (pl.atomAddr aes256CbcDecryptAtom.id) ctx
      { stackNeed := 4016 + mcs
        pre := fun rb =>
          ⌜rb.x8 = sretPtr ∧ rb.x0 = ctPtr ∧ rb.x1 = BitVec.ofNat 64 ct.length ∧
           rb.x2 = keyPtr ∧ rb.x3 = 32#64 ∧ rb.x4 = ivPtr ∧ rb.x5 = 16#64 ∧
           keyBytes.length = 32 ∧ ivBytes.length = 16 ∧
           ct.length < 2 ^ 63 ∧ ct.length ≤ maxReq ∧ ctPtr.toNat + ct.length < 2 ^ 64 ∧
           mallocSlotsCost ct.length ≤ slotsAvail ∧ mallocPhysCost ct.length ≤ physAvail⌝ ∗
          ptsToUninit sretPtr 24 ∗ ptsTo ctPtr dqCt ct ∗ ptsTo keyPtr dqKey keyBytes ∗
          ptsTo ivPtr dqIv ivBytes ∗ stProp ∗ heap physAvail slotsAvail
        post := fun _ _ => DecPost pl heap block stProp sretPtr ctPtr keyPtr ivPtr dqCt dqKey dqIv
          ct keyBytes ivBytes physAvail slotsAvail } := by
  refine liftFn_abiCallOk_v2_sret6_mod16 aes256CbcDecryptAtom aes256CbcDecryptMachCFG
    aes256CbcDecryptHints aes256CbcDecryptIR _ mcs
    (Entails.trans hc (by unfold AesCbcHwCtx; sep_cancel)) hpl.no_veneer_dec
    aes256CbcDecrypt_decompiled aes256CbcDecrypt_all64
    (FrameLayout.allAllocasNonNull_withMaxCalleeStack _ (Nat.lt_of_lt_of_le (by decide) hmcs256))
    rfl (hok := fun ab sret a0 a1 a2 a3 a4 a5 hab => ?_)
  dsimp only [aes256CbcDecryptIR, VDec.IR.allocasUninit]
  iStart as [#hctx [[%hp [hsret [hct [hkey [hiv [hst hhp]]]]]] [hframe _]]]
  rcases hp with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hkey, hiv, hct_lt, hct_max, hct_bnd, hslots, hphys⟩
  have hbadLen : ∀ (tailPost : List Val → SepProp), (ct.length = 0 ∨ ct.length % 16 ≠ 0) →
      (ctx ∗ ptsToUninit sret 24 ∗ ptsTo a0 dqCt ct ∗ ptsTo a2 dqKey keyBytes ∗
        ptsTo a4 dqIv ivBytes ∗ stProp ∗ heap physAvail slotsAvail ∗ ptsToUninit (ab 0) 3904) ⊢
      wpBlock onExit (CallCfg.ofFn pl aes256CbcDecryptMachCFG aes256CbcDecryptHints mcs .sysv)
        aes256CbcDecryptIR ab
        (fun _ => DecPost pl heap block stProp sret a0 a2 a4 dqCt dqKey dqIv
          ct keyBytes ivBytes physAvail slotsAvail ∗ ptsToUninit (ab 0) 3904 ∗ emp)
        6 [.i64 sret] tailPost := by
    intro tailPost hbad
    iStart as [#hctx [hsret [hct [hkey [hiv [hst [hhp hframe]]]]]]]
    wp_block; dsimp only [aes256CbcDecrypt_ir_6]; wp_steps
    rw [dec_sym13_eq]; simp only [BitVec.add_zero]
    wp_jump; wp_block; dsimp only [aes256CbcDecrypt_ir_30]; wp_steps; wp_ret_raw
    iSplitR [hframe]
    · dsimp only [DecPost]; iExists physAvail, slotsAvail
      iSplitL []; · iPureIntro; exact ⟨Nat.sub_le _ _, Nat.sub_le _ _⟩
      dsimp only [AesCbcDecResultOwn]
      rw [aesCbcDecrypt_of_badLen aes256Dec (bytesToKey keyBytes) (bytesToBlock ivBytes) hbad]
      simp only [hbad, ↓reduceIte]; iFrame
    · iFrame
  dsimp only [CallCfg.ofFn] at hbadLen hblk3
  wp_block; dsimp only [aes256CbcDecrypt_ir_0]; wp_steps; wp_branch hct0
  · iApply (hbadLen _ (Or.inl (bv_ofNat_eq_zero (by omega) (by simpa using hct0)))); iFrame
  have hct_pos : 0 < ct.length := by
    by_contra h0; have : ct.length = 0 := by omega
    rw [this] at hct0; simp at hct0
  wp_block; dsimp only [aes256CbcDecrypt_ir_1]; wp_steps; rw [and_mod16_eq (by omega)]; wp_branch hmod
  · iApply (hbadLen _ (Or.inr fun hz => by rw [hz] at hmod; simp at hmod)); iFrame
  have hct_mod : ct.length % 16 = 0 := bv_ofNat_eq_zero (by omega) (by simpa using hmod)
  wp_block; dsimp only [aes256CbcDecrypt_ir_2]; wp_steps; wp_branch hbr2; · exfalso; revert hbr2; decide
  iApply (hblk3 ab _ hab hkey hiv hct_pos hct_mod hct_lt hct_max hct_bnd hslots hphys); iFrame

private theorem aes_256_cbc_decrypt_core_ok (hpl : AesCbcPlacement pl) (hc : ctx ⊢ AesCbcHwCtx pl)
    (heap heapCore : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (hheap_errno : ∀ p s, heap p s = (ErrnoOwn ∗ heapCore p s))
    (sretPtr ctPtr keyPtr ivPtr : BitVec 64) (dqCt dqKey dqIv : Dfrac)
    (ct keyBytes ivBytes : List (BitVec 8)) (maxReq physAvail slotsAvail allocStack deallocStack : Nat)
    (hmemcpy : ∀ dq srcBs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit (pl.symAddr rustAllocZeroedSym) ctx
      (rdlAllocUninitSpec heap block maxReq physAvail slotsAvail allocStack))
    (hdealloc : ∀ ptr p s, AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (freeBlockBudgetSpec heap block ptr ct.length p s deallocStack))
    (hinit : AbiCallOk onExit (pl.symAddr featuresAesInitInnerSym) ctx
      (featuresAesInitInnerHwSpec pl 0xff#8)) :
    AbiCallOk onExit (pl.atomAddr aes256CbcDecryptAtom.id) ctx
      (aes256CbcDecryptSpec pl heap block sretPtr ctPtr keyPtr ivPtr dqCt dqKey dqIv
        ct keyBytes ivBytes maxReq physAvail slotsAvail allocStack deallocStack 48) := by
  let mcs := Nat.max 256 (Nat.max allocStack (Nat.max deallocStack 48))
  refine dec_entry_core_ok hpl hc heap block (AesHwStorageInv pl) sretPtr ctPtr keyPtr ivPtr
    dqCt dqKey dqIv ct keyBytes ivBytes maxReq physAvail slotsAvail mcs (Nat.le_max_left _ _)
    fun ab _ hab hkey hiv hct_pos hct_mod hct_lt hct_max hct_bnd hslots hphys => ?_
  let D : DecCtx onExit pl ctx :=
    { heap, block, sretPtr, ctPtr, keyPtr, ivPtr, dqSt := .full, dqCt, dqKey, dqIv, ct, keyBytes,
      ivBytes, maxReq, physAvail, slotsAvail, allocStack, deallocStack, mcs, hc, hmemcpy, hshim,
      halloc, hdealloc, hkey, hiv, hct_pos, hct_mod, hct_lt, hct_max, hct_bnd, hslots, hphys,
      hmcs256 := Nat.le_max_left _ _,
      hmcsAlloc := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _),
      hmcsDealloc := Nat.le_trans (Nat.le_max_left _ _)
        (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) }
  have _hchk_init := D.chk_c 5 0 1 48
    (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
  have hpost_inv : D.PostOk ab (fun _ =>
      DecPost pl heap block (AesHwStorageInv pl) sretPtr ctPtr keyPtr ivPtr dqCt dqKey dqIv
        ct keyBytes ivBytes physAvail slotsAvail ∗ ptsToUninit (ab 0) 3904 ∗ emp) := by
    dsimp only [DecCtx.PostOk, DecCtx.PostVal, DecPost, D]
    iStart as [[⟨%pa', %sa', [%hpa [hres [hct [hkey [hiv [hst hhp]]]]]]⟩] [hfr _]]
    iSplitR [hfr]
    · iExists pa', sa'; iSplitL []; · iPureIntro; exact hpa
      unfold AesHwStorageInv; iFrame; iExists 1#8; iFrame
    · iFrame
  iStart as [#hc1 [hsret [hct [hkey [hiv [hinv [hhp hframe]]]]]]]
  unfold AesHwStorageInv; iDestruct hinv as ⟨%b, [hst %hb]⟩
  wp_block; dsimp only [aes256CbcDecrypt_ir_3]; wp_steps
  rcases hb with rfl | rfl
  · cbc_load_st dec_sym12_eq, hst, 0xff#8
    wp_branch hbr3; · exfalso; revert hbr3; decide
    wp_block; dsimp only [aes256CbcDecrypt_ir_4]; wp_steps; wp_branch hbr4; swap; · exfalso; revert hbr4; decide
    wp_block; dsimp only [aes256CbcDecrypt_ir_7]; wp_steps
    iDestruct (Entails.of_eq (hheap_errno physAvail slotsAvail)) with [hhp] as [herrno hhpCore]
    iDestruct (spec_initInner_v2 hinit) with [#hc1] as hcInit; wp_call
    dsimp only [featuresAesInitInnerHwSpec, cCallSpec, gprLocs_0, gprLocs_1,
      CallSig.regsOfVals, AtomSep.ABI.V2.RegLoc.write, AtomSep.ABI.V2.AbiVal.as64]
    iSplitL [hst herrno]; · iFrame
    iIntros rvInit [%hrvInit [hst herrno]]; subst hrvInit
    iDestruct (Entails.of_eq (hheap_errno physAvail slotsAvail).symm) with [herrno hhpCore] as hhp
    wp_steps; wp_branch hbr7; · exfalso; revert hbr7; decide
    iApply (dec_from_blk8_ok D hab hpost_inv); iFrame
  · cbc_load_st dec_sym12_eq, hst, 1#8
    wp_branch hbr3; swap; · exfalso; revert hbr3; decide
    iApply (dec_from_blk8_ok D hab hpost_inv); iFrame

theorem aes_256_cbc_decrypt_hw1_sym_ok (hpl : AesCbcPlacement pl) (hc : ctx ⊢ AesCbcHwCtx pl)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (sretPtr ctPtr keyPtr ivPtr : BitVec 64) (dqSt dqCt dqKey dqIv : Dfrac)
    (ct keyBytes ivBytes : List (BitVec 8)) (maxReq physAvail slotsAvail allocStack deallocStack : Nat)
    (hmemcpy : ∀ (dq : Dfrac) (srcBs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit (pl.symAddr rustAllocZeroedSym) ctx
      (rdlAllocZeroedSpec heap block maxReq physAvail slotsAvail allocStack))
    (hdealloc : ∀ ptr p s, AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (freeBlockBudgetSpec heap block ptr ct.length p s deallocStack)) :
    AbiCallOk onExit (pl.symAddr aes256CbcDecryptSym) ctx
      (aes256CbcDecryptHw1Spec pl heap block (pl.symAddr featuresAesStorageSym) sretPtr ctPtr keyPtr
        ivPtr dqSt dqCt dqKey dqIv ct keyBytes ivBytes maxReq physAvail slotsAvail allocStack deallocStack) := by
  rw [hpl.sym_aes_cbc_decrypt]
  let mcs := Nat.max 256 (Nat.max allocStack deallocStack)
  refine dec_entry_core_ok hpl hc heap block (ptsToU8 (pl.symAddr featuresAesStorageSym) dqSt 1#8)
    sretPtr ctPtr keyPtr ivPtr dqCt dqKey dqIv ct keyBytes ivBytes maxReq physAvail slotsAvail mcs
    (Nat.le_max_left _ _) fun ab _ hab hkey hiv hct_pos hct_mod hct_lt hct_max hct_bnd hslots hphys => ?_
  iStart as [#hc1 [hsret [hct [hkey [hiv [hst [hhp hframe]]]]]]]
  wp_block; dsimp only [aes256CbcDecrypt_ir_3]; wp_steps; cbc_load_st dec_sym12_eq, hst, 1#8
  wp_branch hbr3; swap; · exfalso; revert hbr3; decide
  let D : DecCtx onExit pl ctx :=
    { heap, block, sretPtr, ctPtr, keyPtr, ivPtr, dqSt, dqCt, dqKey, dqIv, ct, keyBytes, ivBytes,
      maxReq, physAvail, slotsAvail, allocStack, deallocStack, mcs, hc, hmemcpy, hshim,
      halloc := abiCallOk_rdlAllocUninit_of_zeroed halloc, hdealloc, hkey, hiv, hct_pos, hct_mod,
      hct_lt, hct_max, hct_bnd, hslots, hphys, hmcs256 := Nat.le_max_left _ _,
      hmcsAlloc := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _),
      hmcsDealloc := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _) }
  iApply (dec_from_blk8_ok D hab (post := fun _ => D.PostVal ab) Entails.rfl); iFrame

theorem aes_256_cbc_decrypt_uninit_atom_ok (hpl : AesCbcPlacement pl) (hc : ctx ⊢ AesCbcHwCtx pl)
    (heap heapCore : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (hheap_errno : ∀ p s, heap p s = (ErrnoOwn ∗ heapCore p s))
    (sretPtr ctPtr keyPtr ivPtr : BitVec 64) (dqCt dqKey dqIv : Dfrac)
    (ct keyBytes ivBytes : List (BitVec 8)) (physAvail slotsAvail allocStack deallocStack : Nat)
    (hmemcpy : ∀ (dq : Dfrac) (srcBs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit (pl.symAddr rustAllocZeroedSym) ctx
      (rdlAllocSpec heap block physAvail slotsAvail allocStack))
    (hdealloc : ∀ ptr p s, AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (freeBlockBudgetSpec heap block ptr ct.length p s deallocStack))
    (hinit : AbiCallOk onExit (pl.symAddr featuresAesInitInnerSym) ctx
      (featuresAesInitInnerHwSpec pl 0xff#8)) :
    AbiCallOk onExit (pl.atomAddr aes256CbcDecryptAtom.id) ctx
      (aes256CbcDecryptSpec pl heap block sretPtr ctPtr keyPtr ivPtr dqCt dqKey dqIv
        ct keyBytes ivBytes MAX_MALLOC_REQ physAvail slotsAvail allocStack deallocStack 48) :=
  aes_256_cbc_decrypt_core_ok hpl hc heap heapCore block hheap_errno sretPtr ctPtr keyPtr ivPtr
    dqCt dqKey dqIv ct keyBytes ivBytes MAX_MALLOC_REQ physAvail slotsAvail allocStack deallocStack
    hmemcpy hshim halloc hdealloc hinit

@[fn_spec "_RNvNtCs9gJywVhUl3q_13signal_crypto7aes_cbc19aes_256_cbc_decrypt"]
theorem aes_256_cbc_decrypt_sym_ok (hpl : AesCbcPlacement pl)
    (hmusl : MuslRustLeavesPlacement pl) (hc : ctx ⊢ AesCbcHwCtx pl)
    (hleaves : ctx ⊢ MuslRustLeavesCtx pl) (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl)
    (hrt : RuntimeSatisfiesModule pl) (m : MallocngIface onExit pl) (hm_ctx : ctx ⊢ m.Ctx)
    (sretPtr ctPtr keyPtr ivPtr : BitVec 64) (dqCt dqKey dqIv : Dfrac)
    (ct keyBytes ivBytes : List (BitVec 8)) (maxReq physAvail slotsAvail callocStack : Nat)
    (hcalloc : AbiCallOk onExit (pl.symAddr "calloc") ctx
      (callocNonOomSpec m.Heap m.Block maxReq physAvail slotsAvail callocStack))
    (hinit : AbiCallOk onExit (pl.symAddr featuresAesInitInnerSym) ctx
      (featuresAesInitInnerHwSpec pl 0xff#8)) :
    AbiCallOk onExit (pl.symAddr aes256CbcDecryptSym) ctx
      (aes256CbcDecryptSpec pl m.Heap m.Block sretPtr ctPtr keyPtr ivPtr dqCt dqKey dqIv
        ct keyBytes ivBytes maxReq physAvail slotsAvail (Nat.max 48 callocStack) m.freeStackNeed 48) := by
  rw [hpl.sym_aes_cbc_decrypt]
  exact aes_256_cbc_decrypt_core_ok hpl hc m.Heap m.HeapCore m.Block m.heap_eq_errno_sep
    sretPtr ctPtr keyPtr ivPtr dqCt dqKey dqIv ct keyBytes ivBytes
    maxReq physAvail slotsAvail (Nat.max 48 callocStack) m.freeStackNeed
    (musl_memcpy_uninit_ok hmusl hleaves)
    (hrt.rust_no_alloc_shim_ok (onExit := onExit) hrt_ctx)
    (abiCallOk_rdlAllocUninit_of_zeroed
      (hrt.rust_alloc_zeroed_ok m.Heap m.Block maxReq physAvail slotsAvail callocStack hrt_ctx hcalloc))
    (fun ptr p s => hrt.rust_dealloc_block_ok m ptr ct.length p s hrt_ctx hm_ctx) hinit

end DecProofs

end LibsignalBinary.Proofs.Crypto.Aes.CbcDec
