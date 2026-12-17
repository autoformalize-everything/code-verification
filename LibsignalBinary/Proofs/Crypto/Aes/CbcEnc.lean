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
import GeneratedLean.VDec.Aes256CbcEncryptDecomp
import LibsignalBinary.Proofs.Crypto.V2Helpers
import LibsignalBinary.Proofs.Crypto.Aes.CbcV2Helpers

/-! # Hardware ARMv8 AES-256-CBC Encryption (`LibsignalBinary.Proofs.Crypto.Aes.CbcEnc`) -/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Aes.CbcEnc

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp SepPersistent Dfrac AbiSpec AbiCallOk Entails emp ptsTo ptsToUninit
  ptsToU8 ptsToU64 ptsToU128 ptsTo_nil ptsTo_append)
open AtomSep.ObjLink (LinkPlacement)
open AtomSep.ABI.V2 (CallSig FnSpecAt)
open AtomSep.IPM (ptsTo_reclaim_len)
open AtomSep.IPM.EnvsEntails (ptsToUninit_merge_entails)
open VDec.IR (AllocaId AllocaBaseBoundsMod16Ok Val evalSimdThreeSameVal)
open VDec.Lift (FrameLayout)
open VDec.V2 (CallCfg wpBlock)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (ErrnoOwn memcpyUninitSpec memsetUninitSpec
  MuslRustLeavesPlacement MuslRustLeavesCtx muslRust_memset_uninit_ok)
open VerifiedLibraries.RustStd (rustAllocZeroedSym rustNoAllocShimSym rustNoAllocShimSpec
  rdlAllocSpec rdlAllocZeroedSpec callocNonOomSpec)
open CryptoGames.AES256 (aes256Enc)
open CryptoGames.CBC (blockToBytesLE bytesToBlock padLen)
open CryptoGames.HKDF (bytesToKey32)
open CryptoGames.LibsignalSession (aesCbcEncrypt)
open CryptoVerification.LibsignalAesCbc (bytesToKey)
open LibsignalBinary.Generated.Protocol (
  rINvNtNtCsb7bNH8B6C8Z_3aes5armv86encdec7encryptKjf_ECs9gJywVhUl3q_13signal_cryptoAtomId)
open GeneratedLean.VDec.Aes256CbcEncryptDecomp (aes256CbcEncryptMachCFG aes256CbcEncryptHints
  aes256CbcEncryptIR aes256CbcEncrypt_decompiled aes256CbcEncrypt_all64
  aes256CbcEncrypt_ir_0 aes256CbcEncrypt_ir_1 aes256CbcEncrypt_ir_2 aes256CbcEncrypt_ir_4
  aes256CbcEncrypt_ir_5 aes256CbcEncrypt_ir_6 aes256CbcEncrypt_ir_7 aes256CbcEncrypt_ir_8
  aes256CbcEncrypt_ir_9 aes256CbcEncrypt_ir_10 aes256CbcEncrypt_ir_11 aes256CbcEncrypt_ir_15
  aes256CbcEncrypt_ir_16 aes256CbcEncrypt_ir_20 aes256CbcEncrypt_ir_21 aes256CbcEncrypt_ir_22
  aes256CbcEncrypt_ir_30)
open LibsignalBinary.Proofs.HookDischarge.CryptoAes.Armv8.Defs (roundKeys15At roundKeys15Bytes
  armv8ExpandKey armv8InvExpandedKeys)
open LibsignalBinary.Proofs.Crypto.Aes.Armv8Block (armv8_encrypt15_aes256Enc_inplace_ok)
open LibsignalBinary.Proofs.Crypto.Aes.Armv8ExpandBase (leBytes128_eq_u128ToBytesLE
  roundKeys15At_eq_ptsTo roundKeys15Bytes_length armv8InvExpandedKeys15UninitSpec
  dropDecryptorHwUninitSpec)
open LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures (featuresAesStorageSym
  featuresAesInitInnerSym AesHwStorageInv featuresAesInitInnerHwSpec)
open LibsignalBinary.Proofs.Crypto.Aes.CbcDefs (aes256CbcEncryptSym aes256CbcEncryptAtom
  AesCbcPlacement AesCbcHwCtx AesCbcEncResultOwn aes256CbcEncryptHw1Spec aes256CbcEncryptSpec
  bytesToKey_eq_bytesToKey32 u128ToBytesLE_eq_blockToBytesLE
  cbcEncBlocks cbcChain length_blockToBytesLE length_cbcEncBlocks_flatMap ptFullBlocks
  length_ptFullBlocks ptFullBlocks_take_zero ptFullBlocks_take_all
  cbcEncBlocks_take_succ_flatMap cbcChain_take_succ pkcs7TailBytes pkcs7TailBytes_length
  aesCbcEncrypt_split_tail)
open LibsignalBinary.Proofs.Crypto.V2Helpers (gprLocs_0 gprLocs_1 gprLocs_2 gprLocs_3
  cCallSpec fnSpec_c fnSpec_atom_c shim_fnSpec vdec_simdEor16b wpOpsG_append wpOpsG_framed
  wpOpsG_split ptsToUninit_split2 ptsToUninit_split2_add ptsTo_take_drop_eq alloca_off_le_of_va
  alloca_add_mod16 uninitChunks ptsToUninit_zero_eq_chunks bv_sub_one_ofNat bv_ofNat_eq_zero chk_c_of)
open LibsignalBinary.Proofs.Crypto.Aes.CbcV2Helpers (rdlAllocUninitSpec
  abiCallOk_rdlAllocUninit_of_zeroed expandKeyVoidSpec musl_memcpy_uninit_ok spec_memcpy_v2
  spec_expandKey_v2 spec_invKeys_v2 spec_dropDec_v2 spec_initInner_v2 spec_alloc_v2
  aes960Bytes keys480_length aes960Bytes_length keys480_merge aes960_merge iv_append_merge
  ptsTo_eq_ptsToU128 and_mod16_eq lsr4_eq bfm64_0_3_aligned not_sub_hi_of_le not_sub_ne_false_of_ne
  qPts u16Pts roundKeys15At_add ptsToUninit_240_split15_add liftFn_abiCallOk_v2_sret6_mod16)
open scoped LibsignalBinary.Proofs.Crypto.Aes.CbcV2Helpers
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx RuntimeSatisfiesModule)

attribute [local irreducible] aes256Enc armv8ExpandKey armv8InvExpandedKeys

/-! ## 1. Pure BitVec Helpers -/

private theorem and_mask_high63_eq {n : Nat} (hlt : n < 2 ^ 63) :
    (BitVec.ofNat 64 n &&& 0x7ffffffffffffff0#64) = BitVec.ofNat 64 (16 * (n / 16)) := by
  have hm : ∀ i < 64, (0x7ffffffffffffff0#64 : BitVec 64).getLsbD i = decide (4 ≤ i ∧ i < 63) := by decide
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_and, hm i hi,
    show 16 * (n / 16) = (n >>> 4) <<< 4 by rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]; omega]
  simp only [BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
  by_cases h4 : 4 ≤ i <;> by_cases h63 : i < 63
  · simp [h4, h63, show 4 + (i - 4) = i by omega]
  · simp [h4, h63, show 4 + (i - 4) = i by omega,
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega : 63 ≤ i)))]
  · simp [h4]
  · omega

private theorem outLen_bv_eq {n : Nat} (hlt : (n / 16 + 1) * 16 < 2 ^ 63) :
    (BitVec.ofNat 64 n &&& 0x7ffffffffffffff0#64) + 16#64 =
      BitVec.ofNat 64 ((n / 16 + 1) * 16) := by
  rw [and_mask_high63_eq (by omega), ← BitVec.ofNat_add]; congr 1; omega

private theorem addPState_n_eq (a b : BitVec 64) : (AtomSep.addPState a b).n = (a + b).msb := by
  simp only [AtomSep.addPState, AtomSep.AddWithCarry]; congr 1
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_setWidth, Nat.add_comm]

private theorem enc_sym11_eq :
    aes256CbcEncryptMachCFG.symSigs[11]? = some (.sym featuresAesStorageSym false, 0, 0) := rfl

/-! ## 2. Shared Context & Modular V2 Block Lemmas -/

private structure EncCtx (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] where
  heap : Nat → Nat → SepProp
  block : BitVec 64 → Nat → SepProp
  (sretPtr ptPtr keyPtr ivPtr : BitVec 64)
  (dqSt dqPt dqKey dqIv : Dfrac)
  (pt keyBytes ivBytes : List (BitVec 8))
  (maxReq physAvail slotsAvail allocStack mcs : Nat)
  hc : ctx ⊢ AesCbcHwCtx pl
  hmemcpy : ∀ dq srcBs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs)
  hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec
  hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec
  halloc : AbiCallOk onExit (pl.symAddr rustAllocZeroedSym) ctx
    (rdlAllocUninitSpec heap block maxReq physAvail slotsAvail allocStack)
  (hkey : keyBytes.length = 32) (hiv : ivBytes.length = 16)
  (hlt_out : (pt.length / 16 + 1) * 16 < 2 ^ 63) (hmax : (pt.length / 16 + 1) * 16 ≤ maxReq)
  (hpt_bnd : ptPtr.toNat + pt.length < 2 ^ 64)
  (hslots : mallocSlotsCost ((pt.length / 16 + 1) * 16) ≤ slotsAvail)
  (hphys : mallocPhysCost ((pt.length / 16 + 1) * 16) ≤ physAvail)
  (hmcs256 : 256 ≤ mcs) (hmcsAlloc : allocStack ≤ mcs)

namespace EncCtx

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]

private abbrev cfg (E : EncCtx onExit pl ctx) : CallCfg :=
  CallCfg.ofFn pl aes256CbcEncryptMachCFG aes256CbcEncryptHints E.mcs .sysv

private abbrev ek (E : EncCtx onExit pl ctx) : Vector (BitVec 128) 15 := armv8ExpandKey E.keyBytes
private abbrev dk (E : EncCtx onExit pl ctx) : Vector (BitVec 128) 15 := armv8InvExpandedKeys E.ek
private abbrev fullN (E : EncCtx onExit pl ctx) : Nat := E.pt.length / 16
private abbrev remLen (E : EncCtx onExit pl ctx) : Nat := E.pt.length % 16
private abbrev outLen (E : EncCtx onExit pl ctx) : Nat := (E.pt.length / 16 + 1) * 16
private abbrev aes960 (E : EncCtx onExit pl ctx) (p : List (BitVec 8)) : List (BitVec 8) :=
  aes960Bytes E.keyBytes p
private abbrev enc976 (E : EncCtx onExit pl ctx) (p : List (BitVec 8)) : List (BitVec 8) :=
  E.aes960 p ++ blockToBytesLE (bytesToBlock E.ivBytes)

private theorem enc976_len (E : EncCtx onExit pl ctx) {p : List (BitVec 8)}
    (h : p.length = 480) : (E.enc976 p).length = 976 := by
  rw [enc976, List.length_append, aes960Bytes_length E.keyBytes h, length_blockToBytesLE]

private abbrev TailFrame (E : EncCtx onExit pl ctx) (ab : AllocaId → BitVec 64)
    (rvAlloc : BitVec 64) (pad480 : List (BitVec 8)) : SepProp :=
  ptsTo (ab 0) .full (leBytes128 (bytesToBlock (pkcs7TailBytes E.pt))) ∗
  ptsTo (ab 0 + 16#64) .full (E.enc976 pad480) ∗ ptsTo (ab 0 + 992#64) .full (E.aes960 pad480) ∗
  ptsToUninit (ab 0 + 1968#64) 224 ∗ ptsTo (ab 0 + 2192#64) .full (E.enc976 pad480) ∗
  ptsTo (ab 0 + 3408#64) .full (roundKeys15Bytes E.dk ++ pad480) ∗
  ptsToUninit (ab 0 + 4144#64) 96 ∗ ptsToU8 (pl.symAddr featuresAesStorageSym) E.dqSt 1#8 ∗
  ptsToUninit E.sretPtr 24 ∗ ptsTo E.keyPtr E.dqKey E.keyBytes ∗
  ptsTo E.ivPtr E.dqIv E.ivBytes ∗ E.block rvAlloc E.outLen ∗
  E.heap (E.physAvail - mallocPhysCost E.outLen) (E.slotsAvail - mallocSlotsCost E.outLen)

private abbrev PostVal (E : EncCtx onExit pl ctx) (ab : AllocaId → BitVec 64) : SepProp :=
  (AesCbcEncResultOwn E.block E.sretPtr E.keyBytes E.ivBytes E.pt ∗ ptsTo E.ptPtr E.dqPt E.pt ∗
    ptsTo E.keyPtr E.dqKey E.keyBytes ∗ ptsTo E.ivPtr E.dqIv E.ivBytes ∗
    ptsToU8 (pl.symAddr featuresAesStorageSym) E.dqSt 1#8 ∗
    E.heap (E.physAvail - mallocPhysCost E.outLen) (E.slotsAvail - mallocSlotsCost E.outLen)) ∗
    ptsToUninit (ab 0) 4240 ∗ emp

private abbrev PostOk (E : EncCtx onExit pl ctx) (ab : AllocaId → BitVec 64)
    (post : List Val → SepProp) : Prop := E.PostVal ab ⊢ post []

private abbrev chk_c (E : EncCtx onExit pl ctx) (idx nArgs nRets sn : Nat) (hsn : sn ≤ E.mcs)
    (hfit : _ := by decide) :=
  chk_c_of pl aes256CbcEncryptMachCFG aes256CbcEncryptHints E.mcs idx nArgs nRets sn hsn hfit

private def encBlkSpec (ekPtr blkPtr : BitVec 64) (keyBytes : List (BitVec 8))
    (blk : BitVec 128) : AbiSpec where
  stackNeed := 0
  pre := fun rb => ⌜rb.x0 = ekPtr ∧ rb.x1 = blkPtr ∧ rb.x2 = blkPtr⌝ ∗
    (roundKeys15At ekPtr .full (armv8ExpandKey keyBytes) ∗ ptsToU128 blkPtr .full blk)
  post := fun _ _ => roundKeys15At ekPtr .full (armv8ExpandKey keyBytes) ∗
    ptsToU128 blkPtr .full (aes256Enc (bytesToKey32 keyBytes) blk)

private theorem spec_encBlk (E : EncCtx onExit pl ctx) (ekPtr blkPtr : BitVec 64) (blk : BitVec 128) :
    ctx ⊢ FnSpecAt onExit
      (pl.atomAddr rINvNtNtCsb7bNH8B6C8Z_3aes5armv86encdec7encryptKjf_ECs9gJywVhUl3q_13signal_cryptoAtomId + BitVec.ofNat 64 0)
      (cCallSpec 3 0 0 (encBlkSpec ekPtr blkPtr E.keyBytes blk)) :=
  fnSpec_atom_c _ 3 0 0 (AbiCallOk.mono_ctx (Entails.trans E.hc (by unfold AesCbcHwCtx; sep_cancel))
    (armv8_encrypt15_aes256Enc_inplace_ok onExit pl ekPtr blkPtr .full E.keyBytes E.hkey blk))

end EncCtx

section EncProofs
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]

private theorem eor16b_ptsTo_eq {addr : BitVec 64} {a b r : BitVec 128} (hr : a ^^^ b = r) :
    ptsTo addr .full (leBytes128 (evalSimdThreeSameVal true true 0#2 3#5 a b 0#128)) =
    ptsToU128 addr .full r := by rw [vdec_simdEor16b, hr]; rfl

local macro "enc_blk_step " E:ident "," ab:ident "," hctx:ident "," hrk:ident "," h1952:ident "," blk:ident "," f:ident : tactic =>
  `(tactic| (
    iDestruct (Entails.of_eq (eor16b_ptsTo_eq (r := $blk)
      (by simp only [AtomSep.Pure.word128OfBytesLE_leBytes128]; rfl))) with [$h1952:ident] as $h1952:ident
    iDestruct (($E).spec_encBlk ($ab 0 + 3168#64) ($ab 0 + 1952#64) $blk) with [#$hctx:ident] as hc
    cbc_call EncCtx.encBlkSpec with [$hrk:ident $h1952:ident] by exact ⟨rfl, rfl, rfl⟩
    iIntros [$hrk:ident $h1952:ident]
    iDestruct (Entails.of_eq (show ptsToU128 ($ab 0 + 1952#64) .full ($f $blk) =
      ptsTo ($ab 0 + 1952#64) .full (leBytes128 ($f $blk)) from rfl)) with [$h1952:ident] as $h1952:ident))

private theorem enc_blk20_ok (E : EncCtx onExit pl ctx)
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    (rvAlloc : BitVec 64) (pad480 : List (BitVec 8)) (chVal scratch1952 : BitVec 128)
    (hpad480 : pad480.length = 480) (hrvAlloc_ne : rvAlloc ≠ 0#64) (hpost : E.PostOk ab post) :
    (ctx ∗ roundKeys15At (ab 0 + 3168#64) .full E.ek ∗
      ptsTo (ab 0 + 0x1020#64) .full (leBytes128 chVal) ∗
      ptsTo (ab 0 + 1952#64) .full (leBytes128 scratch1952) ∗
      ptsTo rvAlloc .full (aesCbcEncrypt aes256Enc (bytesToKey E.keyBytes) (bytesToBlock E.ivBytes) E.pt) ∗
      ptsTo E.ptPtr E.dqPt E.pt ∗ E.TailFrame ab rvAlloc pad480) ⊢
    wpBlock onExit E.cfg aes256CbcEncryptIR ab post 20
      [.i64 E.sretPtr, .i64 (BitVec.ofNat 64 E.outLen), .i64 rvAlloc] tailPost := by
  have _hchk_drop := E.chk_c 7 1 1 16 (by have := E.hmcs256; omega)
  iStart as [#hctx [hrk [hch [h1952 [hctFull [hpt htf]]]]]]
  dsimp only [EncCtx.cfg, EncCtx.TailFrame]
  iDestruct htf as [h0 [h16 [h992 [h1968 [h2192 [h3408 [h4144 [hst [hsret [hkey [hiv [hblk hhp]]]]]]]]]]]]
  wp_block; dsimp only [aes256CbcEncrypt_ir_20]
  iDestruct (Entails.of_eq (roundKeys15At_eq_ptsTo (ab 0 + 3168#64) .full E.ek)) with [hrk] as hrk
  iMod (ptsTo_reclaim_len 240 (roundKeys15Bytes_length E.ek)) with [hrk] as hrk
  iMod (ptsTo_reclaim_len (bs := roundKeys15Bytes E.dk ++ pad480) 720
    (by simp [roundKeys15Bytes_length, hpad480])) with [h3408] as h3408
  reclaim16 [hch]
  iDestruct (ptsToUninit_merge_entails (by rw [BitVec.add_assoc]; rfl) rfl) with [h3408 hch] as h3408
  iDestruct (ptsToUninit_merge_entails (by rw [BitVec.add_assoc]; rfl) rfl) with [hrk h3408] as hdecU
  wp_steps
  iDestruct (spec_dropDec_v2 onExit E.hc (ab 0 + 3168#64) E.dqSt) with [#hctx] as hc
  cbc_call dropDecryptorHwUninitSpec with [hdecU hst] by exact rfl
  iIntros _ [hdecU hst]
  wp_steps; wp_jump; wp_block; dsimp only [aes256CbcEncrypt_ir_30]; wp_steps
  reclaim16 [h0 h1952]
  iMod (ptsTo_reclaim_len 976 (E.enc976_len hpad480)) with [h16] as h16
  iMod (ptsTo_reclaim_len 960 (aes960Bytes_length E.keyBytes hpad480)) with [h992] as h992
  iMod (ptsTo_reclaim_len 976 (E.enc976_len hpad480)) with [h2192] as h2192
  iDestruct (Entails.of_eq (by
    simpa only [uninitChunks, List.sum_cons, List.sum_nil, Nat.reduceAdd] using
      (ptsToUninit_zero_eq_chunks (ab 0) 16 976 [960, 16, 224, 976, 976, 96] (by decide)).symm))
    with [h0 h16 h992 h1952 h1968 h2192 hdecU h4144] as hframe
  wp_ret_raw; refine AtomSep.IPM.EnvsEntails.conseq_goal hpost ?_
  dsimp only [EncCtx.PostVal, AesCbcEncResultOwn]
  iSplitR [hframe]
  · iSplitR [hpt hkey hiv hst hhp]
    · iExists rvAlloc; iSplitL []; · iPureIntro; exact hrvAlloc_ne
      unfold ptsToU64; iFrame
    · iFrame
  · iFrame

private theorem enc_blk15_ok (E : EncCtx onExit pl ctx)
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    (rvAlloc : BitVec 64) (pad480 : List (BitVec 8)) (scratch1952 : BitVec 128)
    (hpad480 : pad480.length = 480) (hrvAlloc_ne : rvAlloc ≠ 0#64) (hpost : E.PostOk ab post) :
    let f := aes256Enc (bytesToKey32 E.keyBytes)
    (ctx ∗ roundKeys15At (ab 0 + 3168#64) .full E.ek ∗
      ptsTo (ab 0 + 0x1020#64) .full (leBytes128 (cbcChain f (bytesToBlock E.ivBytes) (ptFullBlocks E.pt))) ∗
      ptsTo (ab 0 + 1952#64) .full (leBytes128 scratch1952) ∗
      ptsTo rvAlloc .full ((cbcEncBlocks f (bytesToBlock E.ivBytes) (ptFullBlocks E.pt)).flatMap blockToBytesLE) ∗
      ptsToUninit (rvAlloc + BitVec.ofNat 64 (16 * E.fullN)) 16 ∗ ptsTo E.ptPtr E.dqPt E.pt ∗
      E.TailFrame ab rvAlloc pad480) ⊢
    wpBlock onExit E.cfg aes256CbcEncryptIR ab post 15
      [.i64 (rvAlloc + BitVec.ofNat 64 (16 * E.fullN)), .i64 E.sretPtr,
       .i64 (BitVec.ofNat 64 E.outLen), .i64 rvAlloc] tailPost := by
  have _hchk_enc := E.chk_c 8 3 0 0 (Nat.zero_le _)
  set f := aes256Enc (bytesToKey32 E.keyBytes)
  have hct_len : ((cbcEncBlocks f (bytesToBlock E.ivBytes) (ptFullBlocks E.pt)).flatMap
      blockToBytesLE).length = 16 * E.fullN := by
    rw [length_cbcEncBlocks_flatMap, length_ptFullBlocks]
  iStart as [#hctx [hrk [hch [h1952 [hct [htailU [hpt htf]]]]]]]
  dsimp only [EncCtx.cfg, EncCtx.TailFrame]
  iDestruct htf as [h0 [h16 [h992 [h1968 [h2192 [h3408 [h4144 [hst hrest]]]]]]]]
  wp_block; dsimp only [aes256CbcEncrypt_ir_15]; wp_steps; cbc_load_st enc_sym11_eq, hst, 1#8
  wp_branch hst15; · exfalso; revert hst15; decide
  wp_block; dsimp only [aes256CbcEncrypt_ir_16]; wp_steps
  set tailXor := cbcChain f (bytesToBlock E.ivBytes) (ptFullBlocks E.pt) ^^^
    bytesToBlock (pkcs7TailBytes E.pt)
  enc_blk_step E, ab, hctx, hrk, h1952, tailXor, f
  wp_steps; wp_jump
  have hct_eq :
      (ptsTo rvAlloc .full ((cbcEncBlocks f (bytesToBlock E.ivBytes) (ptFullBlocks E.pt)).flatMap blockToBytesLE) ∗
       ptsTo (rvAlloc + BitVec.ofNat 64 (16 * E.fullN)) .full
         (leBytes128 (word128OfBytesLE (leBytes128 (f tailXor)) 0))) =
      ptsTo rvAlloc .full (aesCbcEncrypt aes256Enc (bytesToKey E.keyBytes) (bytesToBlock E.ivBytes) E.pt) := by
    rw [AtomSep.Pure.word128OfBytesLE_leBytes128,
      show tailXor = bytesToBlock (pkcs7TailBytes E.pt) ^^^
        cbcChain f (bytesToBlock E.ivBytes) (ptFullBlocks E.pt) from BitVec.xor_comm _ _,
      bytesToKey_eq_bytesToKey32, aesCbcEncrypt_split_tail, leBytes128_eq_u128ToBytesLE,
      u128ToBytesLE_eq_blockToBytesLE,
      ptsTo_append (by rw [hct_len, length_blockToBytesLE]; dsimp only [EncCtx.fullN]; have := E.hlt_out; omega),
      hct_len]
  iDestruct (Entails.of_eq hct_eq) with [hct htailU] as hctFull
  iDestruct (Entails.of_eq (by
    rw [show BitVec.ofNat 64 (3168 + 960) = 0x1020#64 from rfl,
      AtomSep.Pure.word128OfBytesLE_leBytes128])) with [hch] as hch
  iApply (enc_blk20_ok E rvAlloc pad480 (f tailXor) (f tailXor) hpad480 hrvAlloc_ne hpost)
  dsimp only [EncCtx.TailFrame]; iFrame

private theorem enc_blk10_loop (E : EncCtx onExit pl ctx)
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    (outPtr : BitVec 64) (pad480 : List (BitVec 8))
    (hpad480 : pad480.length = 480) (hout_ne : outPtr ≠ 0#64) (hpost : E.PostOk ab post) :
    ∀ (rem : Nat) (_hrem : rem ≤ E.fullN) (_hpos : 0 < rem) (scratch : BitVec 128),
      let i := E.fullN - rem; let f := aes256Enc (bytesToKey32 E.keyBytes)
      (ctx ∗ roundKeys15At (ab 0 + 3168#64) .full E.ek ∗
        ptsTo (ab 0 + 0x1020#64) .full (leBytes128 (cbcChain f (bytesToBlock E.ivBytes) ((ptFullBlocks E.pt).take i))) ∗
        ptsTo (ab 0 + 1952#64) .full (leBytes128 scratch) ∗
        ptsTo outPtr .full ((cbcEncBlocks f (bytesToBlock E.ivBytes) ((ptFullBlocks E.pt).take i)).flatMap blockToBytesLE) ∗
        ptsToUninit (outPtr + BitVec.ofNat 64 (16 * i)) (16 * rem + 16) ∗
        ptsTo E.ptPtr E.dqPt E.pt ∗ E.TailFrame ab outPtr pad480) ⊢
      wpBlock onExit E.cfg aes256CbcEncryptIR ab post 10
        [.i64 (E.ptPtr + BitVec.ofNat 64 (16 * i)), .i64 (BitVec.ofNat 64 rem),
         .i64 (outPtr + BitVec.ofNat 64 (16 * i)), .i64 (outPtr + BitVec.ofNat 64 (16 * E.fullN)),
         .i64 E.sretPtr, .i64 (BitVec.ofNat 64 E.outLen), .i64 outPtr] tailPost := by
  have _hchk_enc := E.chk_c 8 3 0 0 (Nat.zero_le _)
  set f := aes256Enc (bytesToKey32 E.keyBytes)
  intro rem; induction rem with
  | zero => intro _ hpos; omega
  | succ r ih =>
    intro hrem _ scratch; set i := E.fullN - (r + 1)
    have hfullN_def : E.fullN = E.pt.length / 16 := rfl
    have hi : i < E.fullN := by omega
    have hlt_out := E.hlt_out
    have hpt_split : ptsTo E.ptPtr E.dqPt E.pt =
        (ptsTo E.ptPtr E.dqPt (E.pt.take (16 * i)) ∗
          ptsTo (E.ptPtr + BitVec.ofNat 64 (16 * i)) E.dqPt
            (leBytes128 (bytesToBlock ((E.pt.drop (16 * i)).take 16))) ∗
          ptsTo (E.ptPtr + BitVec.ofNat 64 (16 * i + 16)) E.dqPt (E.pt.drop (16 * i + 16))) := by
      rw [ptsTo_take_drop_eq E.ptPtr E.dqPt E.pt (k := 16 * i) (by omega) (by omega),
        ptsTo_take_drop_eq (E.ptPtr + BitVec.ofNat 64 (16 * i)) E.dqPt (E.pt.drop (16 * i))
          (k := 16) (by simp; omega) (by simp; omega),
        List.drop_drop, BitVec.add_assoc, ← BitVec.ofNat_add,
        ptsTo_eq_ptsToU128 (addr := E.ptPtr + BitVec.ofNat 64 (16 * i)) (by simp [List.length_take]; omega)]; rfl
    have hout_split : ptsToUninit (outPtr + BitVec.ofNat 64 (16 * i)) (16 * (r + 1) + 16) =
        (ptsToUninit (outPtr + BitVec.ofNat 64 (16 * i)) 16 ∗
         ptsToUninit (outPtr + BitVec.ofNat 64 (16 * (i + 1))) (16 * r + 16)) := by
      rw [show 16 * (r + 1) + 16 = 16 + (16 * r + 16) by omega,
        ptsToUninit_split2_add outPtr (16 * i) 16 (16 * r + 16) (by omega),
        show 16 * i + 16 = 16 * (i + 1) by omega]
    iStart as [#hctx [hrk [hch [h1952 [hct [hout [hpt hfr]]]]]]]
    dsimp only [EncCtx.cfg]
    iDestruct (Entails.of_eq hpt_split) with [hpt] as [hptPre [hptCur hptPost]]
    iDestruct (Entails.of_eq hout_split) with [hout] as [houtCur houtRest]
    wp_block; dsimp only [aes256CbcEncrypt_ir_10]; wp_steps
    set blkIn := bytesToBlock ((E.pt.drop (16 * i)).take 16) ^^^
      cbcChain f (bytesToBlock E.ivBytes) ((ptFullBlocks E.pt).take i)
    enc_blk_step E, ab, hctx, hrk, h1952, blkIn, f
    wp_steps; set encBlk := f blkIn
    iDestruct (Entails.of_eq (by rw [AtomSep.Pure.word128OfBytesLE_leBytes128])) with [hch] as hch
    iDestruct (Entails.of_eq (by rw [AtomSep.Pure.word128OfBytesLE_leBytes128])) with [houtCur] as houtCur
    have hchain_succ : encBlk = cbcChain f (bytesToBlock E.ivBytes) ((ptFullBlocks E.pt).take (i + 1)) := by
      rw [cbcChain_take_succ _ _ _ hi]
    have hpref_len : ((cbcEncBlocks f (bytesToBlock E.ivBytes) ((ptFullBlocks E.pt).take i)).flatMap
        blockToBytesLE).length = 16 * i := by
      rw [length_cbcEncBlocks_flatMap, List.length_take, length_ptFullBlocks, Nat.min_eq_left (by omega)]
    have hout_merge :
        (ptsTo outPtr .full ((cbcEncBlocks f (bytesToBlock E.ivBytes) ((ptFullBlocks E.pt).take i)).flatMap blockToBytesLE) ∗
         ptsTo (outPtr + BitVec.ofNat 64 (16 * i)) .full (leBytes128 encBlk)) =
        ptsTo outPtr .full ((cbcEncBlocks f (bytesToBlock E.ivBytes) ((ptFullBlocks E.pt).take (i + 1))).flatMap blockToBytesLE) := by
      rw [leBytes128_eq_u128ToBytesLE, u128ToBytesLE_eq_blockToBytesLE, cbcEncBlocks_take_succ_flatMap _ _ _ hi,
        ptsTo_append (by rw [hpref_len, length_blockToBytesLE]; omega), hpref_len]
    iDestruct (Entails.of_eq hpt_split.symm) with [hptPre hptCur hptPost] as hpt
    iDestruct (Entails.of_eq hout_merge) with [hct houtCur] as hct
    cases r with
    | zero =>
      have hi_all : i + 1 = E.fullN := by omega
      wp_branch hne; · exfalso; revert hne; decide
      wp_block; dsimp only [aes256CbcEncrypt_ir_11]; wp_steps; wp_jump
      iDestruct (Entails.of_eq (by rw [hchain_succ, hi_all, ptFullBlocks_take_all])) with [hch] as hch
      iDestruct (Entails.of_eq (by rw [hi_all, ptFullBlocks_take_all])) with [hct] as hct
      iDestruct (Entails.of_eq (by rw [hi_all, Nat.mul_zero, Nat.zero_add])) with [houtRest] as houtRest
      iApply (enc_blk15_ok E outPtr pad480 encBlk hpad480 hout_ne hpost); iFrame
    | succ r' =>
      have hi_eq : E.fullN - (r' + 1) = i + 1 := by omega
      wp_branch hne
      · rw [show 16 * i + 16 = 16 * (i + 1) by omega, bv_sub_one_ofNat (by omega) (by omega)]
        have hih := ih (by omega) (by omega) encBlk; dsimp only at hih; rw [hi_eq] at hih
        iDestruct (Entails.of_eq (by rw [hchain_succ])) with [hch] as hch
        refine AtomSep.IPM.EnvsEntails.conseq_goal hih ?_; iFrame
      · exact False.elim (not_sub_ne_false_of_ne (by omega) (by decide) (by omega) hne)

private theorem enc_blk7_ok (E : EncCtx onExit pl ctx)
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    (hab : AllocaBaseBoundsMod16Ok [4240] aes256CbcEncryptHints.layout.allocaOffs ab)
    (rvAlloc : BitVec 64) (pad480 : List (BitVec 8))
    (hpad480 : pad480.length = 480) (hrvAlloc_ne : rvAlloc ≠ 0#64) (hpost : E.PostOk ab post) :
    (ctx ∗ ptsToUninit (ab 0) 16 ∗ ptsTo (ab 0 + 16#64) .full (E.enc976 pad480) ∗
      ptsTo (ab 0 + 992#64) .full (E.aes960 pad480) ∗ roundKeys15At (ab 0 + 1952#64) .full E.ek ∗
      ptsTo (ab 0 + 2192#64) .full (E.enc976 pad480) ∗
      ptsTo (ab 0 + 3168#64) .full (E.aes960 pad480) ∗ ptsToUninit (ab 0 + 4128#64) 112 ∗
      ptsToUninit rvAlloc E.outLen ∗ E.block rvAlloc E.outLen ∗
      E.heap (E.physAvail - mallocPhysCost E.outLen) (E.slotsAvail - mallocSlotsCost E.outLen) ∗
      ptsToU8 (pl.symAddr featuresAesStorageSym) E.dqSt 1#8 ∗ ptsToUninit E.sretPtr 24 ∗
      ptsTo E.ptPtr E.dqPt E.pt ∗ ptsTo E.keyPtr E.dqKey E.keyBytes ∗
      ptsTo E.ivPtr E.dqIv E.ivBytes) ⊢
    wpBlock onExit E.cfg aes256CbcEncryptIR ab post 7
      [.i64 rvAlloc, .i64 E.ptPtr, .i64 (BitVec.ofNat 64 E.pt.length &&& 0x7ffffffffffffff0#64),
       .i64 (BitVec.ofNat 64 E.pt.length), .i64 E.sretPtr, .i64 (BitVec.ofNat 64 E.outLen)]
      tailPost := by
  have _hchk_mc := E.chk_c 5 3 1 0 (Nat.zero_le _)
  have _hchk_ms := E.chk_c 6 3 1 0 (Nat.zero_le _)
  have ⟨_, hab_va⟩ := hab.1 0 4240 rfl
  have hab_m16 : (ab 0).toNat % 16 = 0 := by simpa using hab.2 0 0 rfl
  have hfullN_def : E.fullN = E.pt.length / 16 := rfl
  have hremLen_def : E.remLen = E.pt.length % 16 := rfl
  have hrem_lt : E.remLen < 16 := Nat.mod_lt _ (by decide)
  have hlt_out := E.hlt_out; have hpt_bnd := E.hpt_bnd
  iStart as [#hctx [h0 [h16 [h992 [h1952 [h2192 [h3168 [h4128 [hrvU [hblk [hhp
    [hst [hsret [hpt [hkey hiv]]]]]]]]]]]]]]]
  dsimp only [EncCtx.cfg]; wp_block; dsimp only [aes256CbcEncrypt_ir_7]
  iDestruct (Entails.of_eq (ptsToUninit_split2_add (ab 0) 4128 16 96 (by decide)))
    with [h4128] as [h4128a h4144]
  iMod (ptsTo_reclaim_len 960 (aes960Bytes_length E.keyBytes hpad480)) with [h3168] as h3168
  iDestruct (ptsToUninit_merge_entails (by rw [BitVec.add_assoc]; rfl) rfl) with [h3168 h4128a] as h3168U
  wp_steps
  cbc_memcpy_stack E, hctx, hab_va, (E.enc976 pad480), (E.enc976_len hpad480) with [h3168U h2192] as [h3168 h2192]
  iDestruct (Entails.of_eq (roundKeys15At_eq_ptsTo (ab 0 + 1952#64) .full E.ek)) with [h1952] as h1952
  iMod (ptsTo_reclaim_len 240 (roundKeys15Bytes_length E.ek)) with [h1952] as h1952
  iDestruct (Entails.of_eq (ptsToUninit_split2_add (ab 0) 1952 16 224 (by decide)))
    with [h1952] as [h1952U h1968]
  iDestruct (Entails.of_eq (ptsToUninit_split2_add (ab 0) 1952 8 8 (by decide)))
    with [h1952U] as [h7a0 h7a8]
  wp_steps
  iMod (ptsTo_reclaim_len 8 (AtomSep.Pure.leBytes64_length _)) with [h7a0] as h7a0
  iMod (ptsTo_reclaim_len 8 (AtomSep.Pure.leBytes64_length _)) with [h7a8] as h7a8
  iDestruct (ptsToUninit_merge_entails (by rw [BitVec.add_assoc]; rfl) rfl) with [h7a0 h7a8] as h1952U
  have hpt_tail_split := ptsTo_take_drop_eq E.ptPtr E.dqPt E.pt (by omega : 16 * E.fullN ≤ E.pt.length) (by omega)
  have htail_len : (E.pt.drop (16 * E.fullN)).length = E.remLen := by
    simp [EncCtx.remLen, EncCtx.fullN]; omega
  have hrem_toNat : (BitVec.ofNat 64 E.remLen).toNat = E.remLen := by simp [BitVec.toNat_ofNat]; omega
  have hpad_toNat : (BitVec.ofNat 64 (padLen E.pt.length)).toNat = 16 - E.remLen := by
    simp [padLen, EncCtx.remLen, BitVec.toNat_ofNat]; omega
  iDestruct (Entails.of_eq hpt_tail_split) with [hpt] as [hptPre hptTail]
  iDestruct (Entails.of_eq (show ptsToUninit (ab 0 + 1952#64) 16 =
      (ptsToUninit (ab 0 + 1952#64) (BitVec.ofNat 64 E.remLen).toNat ∗
       ptsToUninit (ab 0 + 1952#64 + BitVec.ofNat 64 E.remLen)
         (BitVec.ofNat 64 (padLen E.pt.length)).toNat) by
      rw [hrem_toNat, hpad_toNat, ← ptsToUninit_split2 _ E.remLen (16 - E.remLen) (by omega),
        Nat.add_sub_cancel' (by omega)])) with [h1952U] as [h1952Rem h1952Pad]
  rw [and_mask_high63_eq (by omega), and_mod16_eq (by omega)]
  cbc_memcpy E, hctx, E.dqPt, (E.pt.drop (16 * E.fullN)) with [h1952Rem hptTail] as [h1952Rem hptTail] by
    refine ⟨by rw [htail_len, hrem_toNat], ?_, ?_⟩
    · rw [hrem_toNat]; have := alloca_off_le_of_va hab_va (off := 1952) (len := 16) (by decide); omega
    · rw [hrem_toNat]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega : 16 * E.fullN < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]; omega
  wp_steps
  rw [bfm64_0_3_aligned (alloca_add_mod16 hab_va hab_m16 (by decide) (by decide)) (by omega),
    show BitVec.zeroExtend 64 16#32 - BitVec.ofNat 64 (E.pt.length % 16) =
        BitVec.ofNat 64 (padLen E.pt.length) by
      apply BitVec.eq_of_toNat_eq; simp [padLen, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega,
    show ab 0 + 1952#64 + BitVec.ofNat 64 (E.pt.length % 16) = ab 0 + BitVec.ofNat 64 (1952 + E.remLen) by
      rw [BitVec.add_assoc, hremLen_def, ← BitVec.ofNat_add]]
  iDestruct (fnSpec_c "memset" 3 1 0 E.hmemset) with [#hctx] as hc
  cbc_call memsetUninitSpec with [h1952Pad] by
    rw [hpad_toNat]; exact alloca_off_le_of_va hab_va (by omega)
  iIntros _ [h1952Pad _]
  have htail_eq :
      (ptsTo (ab 0 + 1952#64) .full (E.pt.drop (16 * E.fullN)) ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (1952 + E.remLen)) .full
         (List.replicate (BitVec.ofNat 64 (padLen E.pt.length)).toNat
           (BitVec.truncate 8 (BitVec.ofNat 64 (padLen E.pt.length))))) =
      ptsTo (ab 0 + 1952#64) .full (leBytes128 (bytesToBlock (pkcs7TailBytes E.pt))) := by
    rw [show ab 0 + BitVec.ofNat 64 (1952 + E.remLen) = ab 0 + 1952#64 + BitVec.ofNat 64 E.remLen by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add], hpad_toNat,
      show 16 - E.remLen = padLen E.pt.length from rfl,
      show BitVec.truncate 8 (BitVec.ofNat 64 (padLen E.pt.length)) =
        BitVec.ofNat 8 (padLen E.pt.length) by apply BitVec.eq_of_toNat_eq; simp [padLen],
      ← htail_len, ← ptsTo_append (by simp [htail_len, padLen]; omega)]
    exact ptsTo_eq_ptsToU128 (pkcs7TailBytes_length E.pt)
  iDestruct (Entails.of_eq htail_eq) with [h1952Rem h1952Pad] as h1952
  iDestruct (Entails.of_eq hpt_tail_split.symm) with [hptPre hptTail] as hpt
  wp_steps; cbc_load_st enc_sym11_eq, hst, 1#8
  iDestruct (Entails.of_eq (by rw [AtomSep.Pure.word128OfBytesLE_leBytes128])) with [h0] as h0
  wp_branch hst7; · exfalso; revert hst7; decide
  rw [lsr4_eq (by omega)]
  iDestruct (Entails.of_eq (show ptsTo (ab 0 + 3168#64) .full (E.enc976 pad480) =
      (roundKeys15At (ab 0 + 3168#64) .full E.ek ∗
       ptsTo (ab 0 + 3408#64) .full (roundKeys15Bytes E.dk ++ pad480) ∗
       ptsTo (ab 0 + 0x1020#64) .full (leBytes128 (bytesToBlock E.ivBytes))) by
    dsimp only [EncCtx.enc976, EncCtx.aes960, aes960Bytes]
    rw [show ((roundKeys15Bytes E.ek ++ roundKeys15Bytes E.dk) ++ pad480) ++
          blockToBytesLE (bytesToBlock E.ivBytes) =
        roundKeys15Bytes E.ek ++ ((roundKeys15Bytes E.dk ++ pad480) ++
          blockToBytesLE (bytesToBlock E.ivBytes)) by simp [List.append_assoc],
      ptsTo_append (by simp [roundKeys15Bytes_length, hpad480, length_blockToBytesLE]),
      roundKeys15Bytes_length, ← roundKeys15At_eq_ptsTo, BitVec.add_assoc,
      show (3168#64 : BitVec 64) + 240#64 = 3408#64 from rfl,
      ptsTo_append (by simp [roundKeys15Bytes_length, hpad480, length_blockToBytesLE]),
      show (roundKeys15Bytes E.dk ++ pad480).length = 720 by simp [roundKeys15Bytes_length, hpad480],
      BitVec.add_assoc, show (3408#64 : BitVec 64) + 720#64 = 0x1020#64 from rfl,
      leBytes128_eq_u128ToBytesLE, u128ToBytesLE_eq_blockToBytesLE])) with [h3168] as [hrk [h3408 hch]]
  wp_block; dsimp only [aes256CbcEncrypt_ir_8]; wp_steps; wp_branch hfull0
  · have hfull_zero : E.fullN = 0 := bv_ofNat_eq_zero (by omega) (beq_iff_eq.mp hfull0)
    have hfull_blks_nil : ptFullBlocks E.pt = [] := by
      rw [← List.length_eq_zero_iff, length_ptFullBlocks]; exact hfull_zero
    iDestruct (Entails.of_eq (by rw [show E.outLen = 16 by dsimp only [EncCtx.outLen]; omega]))
      with [hrvU] as hrvU
    have hcont0 := enc_blk15_ok (tailPost := tailPost) E rvAlloc pad480
      (bytesToBlock (pkcs7TailBytes E.pt)) hpad480 hrvAlloc_ne hpost
    rw [hfull_zero, hfull_blks_nil] at hcont0
    simp only [Nat.mul_zero, BitVec.add_zero, cbcChain, cbcEncBlocks, List.flatMap_nil, ptsTo_nil] at hcont0
    rw [show 16 * (E.pt.length / 16) = 0 by rw [← hfullN_def, hfull_zero],
      show rvAlloc + BitVec.ofNat 64 0 = rvAlloc from BitVec.add_zero _]
    refine AtomSep.IPM.EnvsEntails.conseq_goal hcont0 ?_; dsimp only [EncCtx.TailFrame]; iFrame
  · have hfull_pos : 0 < E.fullN := by
      by_contra h0; have hz : E.fullN = 0 := by omega
      rw [← hfullN_def, hz] at hfull0; exact absurd hfull0 (by decide)
    wp_block; dsimp only [aes256CbcEncrypt_ir_9]; wp_steps; wp_jump
    have hloop := enc_blk10_loop (ab := ab) (post := post) (tailPost := tailPost) E rvAlloc
      pad480 hpad480 hrvAlloc_ne hpost E.fullN (le_refl _) hfull_pos (bytesToBlock (pkcs7TailBytes E.pt))
    simp only [Nat.sub_self, Nat.mul_zero, BitVec.add_zero, ptFullBlocks_take_zero, cbcChain,
      cbcEncBlocks, List.flatMap_nil, ptsTo_nil,
      show 16 * E.fullN + 16 = E.outLen by dsimp only [EncCtx.outLen, EncCtx.fullN]; omega] at hloop
    refine AtomSep.IPM.EnvsEntails.conseq_goal hloop ?_; dsimp only [EncCtx.TailFrame]; iFrame

/-- Isolated 15× Q-word copy (`ops[7..127]` of `B22`), split at op 64. -/
private theorem enc_blk22_copy15 {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {ab : AllocaId → BitVec 64} (ek : Vector (BitVec 128) 15) (env0 : List Val)
    (Q : List Val → SepProp) (frame : SepProp)
    (hQ : ∀ (env' : List Val),
      VDec.IR.envGet env' 93 = .i32 0x1e0#32 →
      VDec.IR.envGet env' 115 = VDec.IR.envGet env0 9 → VDec.IR.envGet env' 114 = VDec.IR.envGet env0 8 →
      VDec.IR.envGet env' 113 = VDec.IR.envGet env0 7 → VDec.IR.envGet env' 112 = VDec.IR.envGet env0 6 →
      VDec.IR.envGet env' 111 = VDec.IR.envGet env0 5 →
      (roundKeys15At (ab 0 + 1952#64) .full ek ∗ roundKeys15At (ab 0 + 3168#64) .full ek ∗ frame) ⊢
        Q env') :
    (roundKeys15At (ab 0 + 1952#64) .full ek ∗ ptsToUninit (ab 0 + 3168#64) 240 ∗ frame) ⊢
    VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg ab
      ((aes256CbcEncrypt_ir_22.ops.drop 7).take 121) env0 Q := by
  let srcA := qPts (ab 0) 1952 .full ek [5, 8, 9, 10, 11, 12, 13, 14]
  let dstAU := u16Pts (ab 0) 3168 [8, 9, 10, 12, 13, 14]
  let dstA := qPts (ab 0) 3168 .full ek [8, 9, 10, 12, 13, 14]
  let srcB := qPts (ab 0) 1952 .full ek [0, 1, 2, 3, 4, 6, 7]
  let dstBU := u16Pts (ab 0) 3168 [0, 1, 2, 3, 4, 5, 6, 7, 11]
  let dstB := qPts (ab 0) 3168 .full ek [0, 1, 2, 3, 4, 5, 6, 7, 11]
  rw [roundKeys15At_add (ab 0) 1952, ptsToUninit_240_split15_add (ab 0) 3168,
    show (aes256CbcEncrypt_ir_22.ops.drop 7).take 121 =
      (aes256CbcEncrypt_ir_22.ops.drop 7).take 57 ++ (aes256CbcEncrypt_ir_22.ops.drop 64).take 64 from rfl]
  simp only [qPts, u16Pts, Nat.reduceMul, Nat.reduceAdd, getElem!_pos, Nat.reduceLT]
  iStart as [[hs0 [hs1 [hs2 [hs3 [hs4 [hs5 [hs6 [hs7 [hs8 [hs9 [hs10 [hs11 [hs12 [hs13 hs14]]]]]]]]]]]]]]
    [[hd0 [hd1 [hd2 [hd3 [hd4 [hd5 [hd6 [hd7 [hd8 [hd9 [hd10 [hd11 [hd12 [hd13 hd14]]]]]]]]]]]]]] hfr]]
  refine AtomSep.IPM.EnvsEntails.conseq_goal (wpOpsG_split
    (P1 := srcA ∗ dstAU) (R := srcB ∗ dstBU ∗ frame)
    (K1 := fun env1 =>
      ⌜VDec.IR.envGet env1 3 = .v128 ek[5] ∧ VDec.IR.envGet env1 10 = .v128 ek[11] ∧
        VDec.IR.envGet env1 38 = .i32 0x1e0#32 ∧
        (∀ j, VDec.IR.envGet env1 (j + 51) = VDec.IR.envGet env0 j)⌝ ∗ srcA ∗ dstA) ?_ ?_) ?_
  · dsimp only [srcA, dstAU]
    simp only [qPts, u16Pts, Nat.reduceMul, Nat.reduceAdd, getElem!_pos, Nat.reduceLT]
    iStart as [[hs5 [hs8 [hs9 [hs10 [hs11 [hs12 [hs13 hs14]]]]]]] [hd8 [hd9 [hd10 [hd12 [hd13 hd14]]]]]]
    dsimp only [aes256CbcEncrypt_ir_22, List.drop, List.take]; wp_steps
    simp only [AtomSep.Pure.word128OfBytesLE_leBytes128]
    iSplitL []; · iPureIntro; exact ⟨trivial, trivial, trivial, fun _ => trivial⟩
    · dsimp only [srcA, dstA]
      simp only [qPts, Nat.reduceMul, Nat.reduceAdd, getElem!_pos, Nat.reduceLT]; iFrame
  · intro env1
    iStart as [[%he1 [hsrcA hdstA]] [hsrcB [hdstBU hfr]]]
    rcases he1 with ⟨h3, h10, h38, hsh1⟩
    have hB : (srcB ∗ dstBU) ⊢
        VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg ab ((aes256CbcEncrypt_ir_22.ops.drop 64).take 64) env1
          (fun env2 => ⌜∀ j, VDec.IR.envGet env2 (j + 55) = VDec.IR.envGet env1 j⌝ ∗ srcB ∗ dstB) := by
      dsimp only [srcB, dstBU]
      simp only [qPts, u16Pts, Nat.reduceMul, Nat.reduceAdd, getElem!_pos, Nat.reduceLT]
      iStart as [[hs0 [hs1 [hs2 [hs3 [hs4 [hs6 hs7]]]]]] [hd0 [hd1 [hd2 [hd3 [hd4 [hd5 [hd6 [hd7 hd11]]]]]]]]]
      dsimp only [aes256CbcEncrypt_ir_22, List.drop, List.take]; wp_steps
      rw [h3, h10]; simp only [AtomSep.Pure.word128OfBytesLE_leBytes128]
      iSplitL []; · iPureIntro; intro _; trivial
      · dsimp only [srcB, dstB]
        simp only [qPts, Nat.reduceMul, Nat.reduceAdd, getElem!_pos, Nat.reduceLT]; iFrame
    refine AtomSep.IPM.EnvsEntails.conseq_goal (wpOpsG_framed (R := srcA ∗ dstA ∗ frame) hB ?_) ?_
    · intro env2
      iStart as [[%hsh2 [hsrcB hdstB]] [hsrcA [hdstA hfr]]]
      refine AtomSep.IPM.EnvsEntails.conseq_goal
        (hQ env2 ((hsh2 38).trans h38) ((hsh2 60).trans (hsh1 9)) ((hsh2 59).trans (hsh1 8))
          ((hsh2 58).trans (hsh1 7)) ((hsh2 57).trans (hsh1 6)) ((hsh2 56).trans (hsh1 5))) ?_
      rw [roundKeys15At_add (ab 0) 1952, roundKeys15At_add (ab 0) 3168]
      dsimp only [srcA, srcB, dstA, dstB]; simp only [qPts, Nat.reduceMul, Nat.reduceAdd]
      iDestruct hsrcA as [s5 [s8 [s9 [s10 [s11 [s12 [s13 s14]]]]]]]
      iDestruct hsrcB as [s0 [s1 [s2 [s3 [s4 [s6 s7]]]]]]
      iDestruct hdstA as [d8 [d9 [d10 [d12 [d13 d14]]]]]
      iDestruct hdstB as [d0 [d1 [d2 [d3 [d4 [d5 [d6 [d7 d11]]]]]]]]; iFrame
    · iFrame
  · dsimp only [srcA, dstAU, srcB, dstBU]
    simp only [qPts, u16Pts, Nat.reduceMul, Nat.reduceAdd, getElem!_pos, Nat.reduceLT]; iFrame

private theorem enc_from_blk22_ok (E : EncCtx onExit pl ctx)
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    (hab : AllocaBaseBoundsMod16Ok [4240] aes256CbcEncryptHints.layout.allocaOffs ab)
    (hpost : E.PostOk ab post) :
    (ctx ∗ ptsToUninit E.sretPtr 24 ∗ ptsTo E.ptPtr E.dqPt E.pt ∗ ptsTo E.keyPtr E.dqKey E.keyBytes ∗
      ptsTo E.ivPtr E.dqIv E.ivBytes ∗ ptsToU8 (pl.symAddr featuresAesStorageSym) E.dqSt 1#8 ∗
      E.heap E.physAvail E.slotsAvail ∗
      ptsToUninit (ab 0) 144 ∗ ptsTo (ab 0 + 144#64) .full (leBytes64 0#64) ∗
      ptsToUninit (ab 0 + 152#64) 4088) ⊢
    wpBlock onExit E.cfg aes256CbcEncryptIR ab post 22
      [.i64 E.keyPtr, .i64 16#64, .i64 E.ivPtr, .i64 (BitVec.ofNat 64 E.pt.length),
       .i64 E.ptPtr, .i64 E.sretPtr] tailPost := by
  have _hchk_exp := E.chk_c 9 2 0 256 E.hmcs256
  have _hchk_inv := E.chk_c 10 2 0 0 (Nat.zero_le _)
  have _hchk_mc := E.chk_c 5 3 1 0 (Nat.zero_le _)
  have _hchk_shim := E.chk_c 1 0 0 0 (Nat.zero_le _)
  have _hchk_alloc := E.chk_c 0 2 1 E.allocStack E.hmcsAlloc
  have ⟨_, hab_va⟩ := hab.1 0 4240 rfl
  have hlt_out := E.hlt_out; have hmax := E.hmax; have hslots := E.hslots; have hphys := E.hphys
  iStart as [#hctx [hsret [hpt [hkey [hiv [hst [hhp [ha0 [ha144 ha152]]]]]]]]]
  dsimp only [EncCtx.cfg]
  iMod (ptsTo_reclaim_len 8 (AtomSep.Pure.leBytes64_length _)) with [ha144] as ha144
  iDestruct (ptsToUninit_merge_entails (by rw [BitVec.add_assoc]; rfl) rfl) with [ha144 ha152] as ha144
  iDestruct (ptsToUninit_merge_entails rfl rfl) with [ha0 ha144] as hframe
  iDestruct (Entails.of_eq (by
    simpa only [uninitChunks, List.sum_cons, List.sum_nil, Nat.reduceAdd] using
      ptsToUninit_zero_eq_chunks (ab 0) 992 480 [480, 240, 976, 240, 240, 480, 112] (by decide)))
    with [hframe] as [h0 [h992 [h1472 [h1952 [h2192 [h3168 [h3408 [h3648 h4128]]]]]]]]
  wp_block; dsimp only [aes256CbcEncrypt_ir_22]; wp_steps
  iDestruct (spec_expandKey_v2 onExit E.hc (ab 0 + 1952#64) E.keyPtr E.dqKey E.keyBytes) with [#hctx] as hc
  cbc_call expandKeyVoidSpec with [h1952 hkey] by exact ⟨rfl, rfl, E.hkey⟩
  iIntros [h1952 hkey]; wp_steps
  iDestruct (spec_invKeys_v2 onExit E.hc (ab 0 + 3408#64) (ab 0 + 1952#64) E.ek) with [#hctx] as hc
  cbc_call armv8InvExpandedKeys15UninitSpec with [h3408 h1952] by exact ⟨rfl, rfl⟩
  iIntros [h3408 h1952]
  have hops_split : aes256CbcEncrypt_ir_22.ops.drop 7 =
      (aes256CbcEncrypt_ir_22.ops.drop 7).take 121 ++ aes256CbcEncrypt_ir_22.ops.drop 128 := rfl
  change AtomSep.IPM.EnvsEntails _ _
    (VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit _ ab (aes256CbcEncrypt_ir_22.ops.drop 7) _ _)
  rw [hops_split]
  refine AtomSep.IPM.EnvsEntails.conseq_goal (wpOpsG_append _ _ _ _) ?_
  set frCopy : SepProp :=
    ctx ∗ ptsToUninit E.sretPtr 24 ∗ ptsTo E.ptPtr E.dqPt E.pt ∗ ptsTo E.keyPtr E.dqKey E.keyBytes ∗
    ptsTo E.ivPtr E.dqIv E.ivBytes ∗ ptsToU8 (pl.symAddr featuresAesStorageSym) E.dqSt 1#8 ∗
    E.heap E.physAvail E.slotsAvail ∗ ptsToUninit (ab 0) 992 ∗ ptsToUninit (ab 0 + 992#64) 480 ∗
    ptsToUninit (ab 0 + 1472#64) 480 ∗ ptsToUninit (ab 0 + 2192#64) 976 ∗
    roundKeys15At (ab 0 + 3408#64) .full E.dk ∗ ptsToUninit (ab 0 + 3648#64) 480 ∗
    ptsToUninit (ab 0 + 4128#64) 112
  refine AtomSep.IPM.EnvsEntails.conseq_goal
    (enc_blk22_copy15 E.ek _ _ frCopy fun env' h93 h115 h114 h113 h112 h111 => ?_) ?_
  · dsimp only [VDec.IR.envGet] at h115 h114 h113 h112 h111
    dsimp only [aes256CbcEncrypt_ir_22, List.drop]
    iStart as [h1952 [h3168ek hfr]]; dsimp only [frCopy]
    iDestruct hfr as [#hctx [hsret [hpt [hkey [hiv [hst [hhp [h0 [h992 [h1472 [h2192 [h3408 [h3648 h4128]]]]]]]]]]]]]
    iDestruct (Entails.of_eq (keys480_merge (ab 0) 3168 E.ek E.dk)) with [h3168ek h3408] as h3168
    wp_steps
    rw [show VDec.IR.envGet (Val.i64 (ab 0 + 3168#64) :: Val.i64 (ab 0 + 992#64) :: env') 95 =
      .i32 0x1e0#32 from h93]
    cbc_memcpy_stack E, hctx, hab_va, (roundKeys15Bytes E.ek ++ roundKeys15Bytes E.dk),
      (keys480_length E.ek E.dk) with [h992 h3168] as [h992 h3168]
    wp_steps
    iMaterialize h1472 as ⟨%pad480, %hpad480, h1472⟩
    iDestruct (Entails.of_eq (aes960_merge (ab 0) 992 E.keyBytes pad480 hpad480)) with [h992 h1472] as h992
    iMod (ptsTo_reclaim_len 480 (keys480_length E.ek E.dk)) with [h3168] as h3168
    iDestruct (ptsToUninit_merge_entails (by rw [BitVec.add_assoc]; rfl) rfl) with [h3168 h3648] as h3168U
    cbc_memcpy_stack E, hctx, hab_va, (E.aes960 pad480), (aes960Bytes_length E.keyBytes hpad480)
      with [h3168U h992] as [h3168 h992]
    wp_steps; rw [h115]
    wp_branch hbr22; swap; · exfalso; revert hbr22; decide
    rw [h114, h113, h112, h111]
    wp_block; dsimp only [aes256CbcEncrypt_ir_4]
    iDestruct (Entails.of_eq (ptsToUninit_split2_add (ab 0) 2192 960 16 (by decide)))
      with [h2192] as [h2192a h2192iv]
    wp_steps
    cbc_memcpy_stack E, hctx, hab_va, (E.aes960 pad480), (aes960Bytes_length E.keyBytes hpad480)
      with [h2192a h992] as [h2192a h992]
    iDestruct (Entails.of_eq (show ptsTo E.ivPtr E.dqIv E.ivBytes =
        ptsTo E.ivPtr E.dqIv (leBytes128 (bytesToBlock E.ivBytes)) from ptsTo_eq_ptsToU128 E.hiv))
      with [hiv] as hiv
    wp_steps
    iDestruct (Entails.of_eq (by
      simpa only [aes960Bytes_length E.keyBytes hpad480, Nat.reduceAdd] using
        iv_append_merge (ab 0) 2192 (E.aes960 pad480) E.ivBytes
          (by rw [aes960Bytes_length E.keyBytes hpad480]; decide))) with [h2192a h2192iv] as h2192
    iDestruct (Entails.of_eq (ptsToUninit_split2 (ab 0) 16 976 (by decide))) with [h0] as [h0a h16U]
    cbc_memcpy_stack E, hctx, hab_va, (E.enc976 pad480), (E.enc976_len hpad480)
      with [h16U h2192] as [h16 h2192]
    have houtLen_def : E.outLen = (E.pt.length / 16 + 1) * 16 := rfl
    have houtLen_eq := outLen_bv_eq E.hlt_out
    wp_steps; wp_branch hmi
    · exfalso; dsimp only [Arm64.ConditionHolds] at hmi
      rw [addPState_n_eq, houtLen_eq, BitVec.msb_eq_decide, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : (E.pt.length / 16 + 1) * 16 < 2 ^ 64)] at hmi
      simp only [decide_eq_true_eq] at hmi; omega
    rw [houtLen_eq]
    wp_block; dsimp only [aes256CbcEncrypt_ir_5]
    iDestruct (shim_fnSpec E.hshim) with [#hctx] as hc; wp_call; wp_steps
    iDestruct (spec_alloc_v2 E.halloc) with [#hctx] as hc
    cbc_call rdlAllocUninitSpec with [hhp] by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals try simp only [BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : (E.pt.length / 16 + 1) * 16 < 2 ^ 64),
        show (BitVec.zeroExtend 64 1#32).toNat = 1 from rfl]
      all_goals omega
    iIntros rvAlloc [%hallocPost [hrvU [hblk hhp]]]
    rcases hallocPost with ⟨hrvAlloc_ne, _, _, _⟩
    wp_steps; wp_branch hnull; · exfalso; exact hrvAlloc_ne (by simpa using hnull)
    wp_block; dsimp only [aes256CbcEncrypt_ir_6]; wp_steps; wp_branch hhi
    · exact False.elim (not_sub_hi_of_le (by omega) (by omega) (by omega) hhi)
    have hout_toNat : (BitVec.ofNat 64 ((E.pt.length / 16 + 1) * 16)).toNat = E.outLen := by
      rw [houtLen_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    iDestruct (Entails.of_eq (by rw [hout_toNat])) with [hrvU hblk hhp] as [hrvU [hblk hhp]]
    iDestruct (Entails.of_eq (show ptsTo E.ivPtr E.dqIv (leBytes128 (bytesToBlock E.ivBytes)) =
        ptsTo E.ivPtr E.dqIv E.ivBytes from (ptsTo_eq_ptsToU128 E.hiv).symm)) with [hiv] as hiv
    iApply (enc_blk7_ok E hab rvAlloc pad480 hpad480 hrvAlloc_ne hpost); iFrame
  · iSplitL [h1952]; · iExact h1952
    iSplitL [h3168]; · iExact h3168
    dsimp only [frCopy]; iFrame

/-! ## 3. Core Entry Proofs & Public `AbiCallOk` Contracts -/

private abbrev EncPost (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (stPost : SepProp) (sretPtr ptPtr keyPtr ivPtr : BitVec 64) (dqPt dqKey dqIv : Dfrac)
    (pt keyBytes ivBytes : List (BitVec 8)) (physAvail slotsAvail : Nat) : SepProp :=
  AesCbcEncResultOwn block sretPtr keyBytes ivBytes pt ∗ ptsTo ptPtr dqPt pt ∗
  ptsTo keyPtr dqKey keyBytes ∗ ptsTo ivPtr dqIv ivBytes ∗ stPost ∗
  heap (physAvail - mallocPhysCost ((pt.length / 16 + 1) * 16))
       (slotsAvail - mallocSlotsCost ((pt.length / 16 + 1) * 16))

private theorem enc_entry_core_ok (hpl : AesCbcPlacement pl) (hc : ctx ⊢ AesCbcHwCtx pl)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (stPre stPost : SepProp) (sretPtr ptPtr keyPtr ivPtr : BitVec 64)
    (dqPt dqKey dqIv : Dfrac) (pt keyBytes ivBytes : List (BitVec 8))
    (maxReq physAvail slotsAvail mcs : Nat) (hmcs256 : 256 ≤ mcs)
    (hblk1 : ∀ (ab : AllocaId → BitVec 64) (tailPost : List Val → SepProp),
      AllocaBaseBoundsMod16Ok [4240] aes256CbcEncryptHints.layout.allocaOffs ab →
      keyBytes.length = 32 → ivBytes.length = 16 →
      (pt.length / 16 + 1) * 16 < 2 ^ 63 → (pt.length / 16 + 1) * 16 ≤ maxReq →
      ptPtr.toNat + pt.length < 2 ^ 64 →
      mallocSlotsCost ((pt.length / 16 + 1) * 16) ≤ slotsAvail →
      mallocPhysCost ((pt.length / 16 + 1) * 16) ≤ physAvail →
      (ctx ∗ ptsToUninit sretPtr 24 ∗ ptsTo ptPtr dqPt pt ∗ ptsTo keyPtr dqKey keyBytes ∗
        ptsTo ivPtr dqIv ivBytes ∗ stPre ∗ heap physAvail slotsAvail ∗
        ptsToUninit (ab 0) 144 ∗ ptsTo (ab 0 + 144#64) .full (leBytes64 0#64) ∗
        ptsToUninit (ab 0 + 152#64) 4088) ⊢
      wpBlock onExit (CallCfg.ofFn pl aes256CbcEncryptMachCFG aes256CbcEncryptHints mcs .sysv)
        aes256CbcEncryptIR ab
        (fun _ => EncPost heap block stPost sretPtr ptPtr keyPtr ivPtr dqPt dqKey dqIv
          pt keyBytes ivBytes physAvail slotsAvail ∗ ptsToUninit (ab 0) 4240 ∗ emp)
        1 [.i64 16#64, .i64 ivPtr, .i64 (BitVec.ofNat 64 pt.length),
           .i64 ptPtr, .i64 keyPtr, .i64 sretPtr] tailPost) :
    AbiCallOk onExit (pl.atomAddr aes256CbcEncryptAtom.id) ctx
      { stackNeed := 4336 + mcs
        pre := fun rb =>
          ⌜rb.x8 = sretPtr ∧ rb.x0 = ptPtr ∧ rb.x1 = BitVec.ofNat 64 pt.length ∧
           rb.x2 = keyPtr ∧ rb.x3 = 32#64 ∧ rb.x4 = ivPtr ∧ rb.x5 = 16#64 ∧
           keyBytes.length = 32 ∧ ivBytes.length = 16 ∧
           (pt.length / 16 + 1) * 16 < 2 ^ 63 ∧ (pt.length / 16 + 1) * 16 ≤ maxReq ∧
           ptPtr.toNat + pt.length < 2 ^ 64 ∧
           mallocSlotsCost ((pt.length / 16 + 1) * 16) ≤ slotsAvail ∧
           mallocPhysCost ((pt.length / 16 + 1) * 16) ≤ physAvail⌝ ∗
          ptsToUninit sretPtr 24 ∗ ptsTo ptPtr dqPt pt ∗ ptsTo keyPtr dqKey keyBytes ∗
          ptsTo ivPtr dqIv ivBytes ∗ stPre ∗ heap physAvail slotsAvail
        post := fun _ _ => EncPost heap block stPost sretPtr ptPtr keyPtr ivPtr dqPt dqKey dqIv
          pt keyBytes ivBytes physAvail slotsAvail } := by
  refine liftFn_abiCallOk_v2_sret6_mod16 aes256CbcEncryptAtom aes256CbcEncryptMachCFG
    aes256CbcEncryptHints aes256CbcEncryptIR _ mcs
    (Entails.trans hc (by unfold AesCbcHwCtx; sep_cancel)) hpl.no_veneer_enc
    aes256CbcEncrypt_decompiled aes256CbcEncrypt_all64
    (FrameLayout.allAllocasNonNull_withMaxCalleeStack _ (Nat.lt_of_lt_of_le (by decide) hmcs256))
    rfl (hok := fun ab sret a0 a1 a2 a3 a4 a5 hab => ?_)
  rw [show aes256CbcEncryptIR.allocas = [4240] from rfl]
  dsimp only [VDec.IR.allocasUninit]
  iStart as [#hctx [[%hp [hsret [hpt [hkey [hiv [hst hhp]]]]]] [hframe _]]]
  rcases hp with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hkey, hiv, hlt_out, hmax, hpt_bnd, hslots, hphys⟩
  iDestruct (Entails.of_eq (by
    simpa only [uninitChunks, List.sum_cons, List.sum_nil, Nat.reduceAdd] using
      ptsToUninit_zero_eq_chunks (ab 0) 144 8 [4088] (by decide)))
    with [hframe] as [ha0 [ha144 ha152]]
  wp_block; dsimp only [aes256CbcEncrypt_ir_0]; wp_steps; wp_branch hbr0; · exfalso; revert hbr0; decide
  dsimp only [CallCfg.ofFn] at hblk1
  iApply (hblk1 ab _ hab hkey hiv hlt_out hmax hpt_bnd hslots hphys); iFrame

private theorem aes_256_cbc_encrypt_core_ok (hpl : AesCbcPlacement pl) (hc : ctx ⊢ AesCbcHwCtx pl)
    (heap heapCore : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (hheap_errno : ∀ p s, heap p s = (ErrnoOwn ∗ heapCore p s))
    (sretPtr ptPtr keyPtr ivPtr : BitVec 64) (dqPt dqKey dqIv : Dfrac)
    (pt keyBytes ivBytes : List (BitVec 8)) (maxReq physAvail slotsAvail allocStack : Nat)
    (hmemcpy : ∀ dq srcBs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit (pl.symAddr rustAllocZeroedSym) ctx
      (rdlAllocUninitSpec heap block maxReq physAvail slotsAvail allocStack))
    (hinit : AbiCallOk onExit (pl.symAddr featuresAesInitInnerSym) ctx
      (featuresAesInitInnerHwSpec pl 0xff#8)) :
    AbiCallOk onExit (pl.atomAddr aes256CbcEncryptAtom.id) ctx
      (aes256CbcEncryptSpec pl heap block sretPtr ptPtr keyPtr ivPtr dqPt dqKey dqIv
        pt keyBytes ivBytes maxReq physAvail slotsAvail allocStack 48) := by
  let mcs := Nat.max 256 (Nat.max allocStack 48)
  refine enc_entry_core_ok hpl hc heap block (AesHwStorageInv pl)
    (ptsToU8 (pl.symAddr featuresAesStorageSym) .full 1#8) sretPtr ptPtr keyPtr ivPtr dqPt dqKey dqIv
    pt keyBytes ivBytes maxReq physAvail slotsAvail mcs (Nat.le_max_left _ _)
    fun ab _ hab hkey hiv hlt_out hmax hpt_bnd hslots hphys => ?_
  let E : EncCtx onExit pl ctx :=
    { heap, block, sretPtr, ptPtr, keyPtr, ivPtr, dqSt := .full, dqPt, dqKey, dqIv, pt, keyBytes,
      ivBytes, maxReq, physAvail, slotsAvail, allocStack, mcs, hc, hmemcpy, hmemset, hshim, halloc,
      hkey, hiv, hlt_out, hmax, hpt_bnd, hslots, hphys, hmcs256 := Nat.le_max_left _ _,
      hmcsAlloc := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _) }
  have _hchk_init := E.chk_c 4 0 1 48 (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
  iStart as [#hctx [hsret [hpt [hkey [hiv [hinv [hhp [ha0 [ha144 ha152]]]]]]]]]
  unfold AesHwStorageInv; iDestruct hinv as ⟨%b, [hst %hb]⟩
  wp_block; dsimp only [aes256CbcEncrypt_ir_1]; wp_steps
  rcases hb with rfl | rfl
  · cbc_load_st enc_sym11_eq, hst, 0xff#8
    wp_branch hbr1; · exfalso; revert hbr1; decide
    wp_block; dsimp only [aes256CbcEncrypt_ir_2]; wp_steps; wp_branch hbr2; swap; · exfalso; revert hbr2; decide
    wp_block; dsimp only [aes256CbcEncrypt_ir_21]; wp_steps
    iDestruct (Entails.of_eq (hheap_errno physAvail slotsAvail)) with [hhp] as [herrno hhpCore]
    iDestruct (spec_initInner_v2 hinit) with [#hctx] as hc; wp_call
    dsimp only [featuresAesInitInnerHwSpec, cCallSpec, gprLocs_0, gprLocs_1,
      CallSig.regsOfVals, AtomSep.ABI.V2.RegLoc.write, AtomSep.ABI.V2.AbiVal.as64]
    iSplitL [hst herrno]; · iFrame
    iIntros rvInit [%hrvInit [hst herrno]]; subst hrvInit
    iDestruct (Entails.of_eq (hheap_errno physAvail slotsAvail).symm) with [herrno hhpCore] as hhp
    wp_steps; wp_branch hbr21; · exfalso; revert hbr21; decide
    iApply (enc_from_blk22_ok E hab (post := fun _ => E.PostVal ab) Entails.rfl); iFrame
  · cbc_load_st enc_sym11_eq, hst, 1#8
    wp_branch hbr1; swap; · exfalso; revert hbr1; decide
    iApply (enc_from_blk22_ok E hab (post := fun _ => E.PostVal ab) Entails.rfl); iFrame

theorem aes_256_cbc_encrypt_hw1_atom_ok (hpl : AesCbcPlacement pl) (hc : ctx ⊢ AesCbcHwCtx pl)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (sretPtr ptPtr keyPtr ivPtr : BitVec 64) (dqSt dqPt dqKey dqIv : Dfrac)
    (pt keyBytes ivBytes : List (BitVec 8)) (maxReq physAvail slotsAvail allocStack : Nat)
    (hmemcpy : ∀ (dq : Dfrac) (srcBs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit (pl.symAddr rustAllocZeroedSym) ctx
      (rdlAllocZeroedSpec heap block maxReq physAvail slotsAvail allocStack)) :
    AbiCallOk onExit (pl.atomAddr aes256CbcEncryptAtom.id) ctx
      (aes256CbcEncryptHw1Spec heap block (pl.symAddr featuresAesStorageSym)
        sretPtr ptPtr keyPtr ivPtr dqSt dqPt dqKey dqIv pt keyBytes ivBytes
        maxReq physAvail slotsAvail allocStack) := by
  let mcs := Nat.max 256 allocStack
  refine enc_entry_core_ok hpl hc heap block (ptsToU8 (pl.symAddr featuresAesStorageSym) dqSt 1#8)
    (ptsToU8 (pl.symAddr featuresAesStorageSym) dqSt 1#8) sretPtr ptPtr keyPtr ivPtr dqPt dqKey dqIv
    pt keyBytes ivBytes maxReq physAvail slotsAvail mcs (Nat.le_max_left _ _)
    fun ab _ hab hkey hiv hlt_out hmax hpt_bnd hslots hphys => ?_
  iStart as [#hctx [hsret [hpt [hkey [hiv [hst [hhp [ha0 [ha144 ha152]]]]]]]]]
  wp_block; dsimp only [aes256CbcEncrypt_ir_1]; wp_steps; cbc_load_st enc_sym11_eq, hst, 1#8
  wp_branch hbr1; swap; · exfalso; revert hbr1; decide
  let E : EncCtx onExit pl ctx :=
    { heap, block, sretPtr, ptPtr, keyPtr, ivPtr, dqSt, dqPt, dqKey, dqIv, pt, keyBytes, ivBytes,
      maxReq, physAvail, slotsAvail, allocStack, mcs, hc, hmemcpy, hmemset, hshim,
      halloc := abiCallOk_rdlAllocUninit_of_zeroed halloc, hkey, hiv, hlt_out, hmax, hpt_bnd,
      hslots, hphys, hmcs256 := Nat.le_max_left _ _, hmcsAlloc := Nat.le_max_right _ _ }
  iApply (enc_from_blk22_ok E hab (post := fun _ => E.PostVal ab) Entails.rfl); iFrame

theorem aes_256_cbc_encrypt_uninit_atom_ok (hpl : AesCbcPlacement pl) (hc : ctx ⊢ AesCbcHwCtx pl)
    (heap heapCore : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (hheap_errno : ∀ p s, heap p s = (ErrnoOwn ∗ heapCore p s))
    (sretPtr ptPtr keyPtr ivPtr : BitVec 64) (dqPt dqKey dqIv : Dfrac)
    (pt keyBytes ivBytes : List (BitVec 8)) (physAvail slotsAvail allocStack : Nat)
    (hmemcpy : ∀ (dq : Dfrac) (srcBs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit (pl.symAddr rustAllocZeroedSym) ctx
      (rdlAllocSpec heap block physAvail slotsAvail allocStack))
    (hinit : AbiCallOk onExit (pl.symAddr featuresAesInitInnerSym) ctx
      (featuresAesInitInnerHwSpec pl 0xff#8)) :
    AbiCallOk onExit (pl.atomAddr aes256CbcEncryptAtom.id) ctx
      (aes256CbcEncryptSpec pl heap block sretPtr ptPtr keyPtr ivPtr dqPt dqKey dqIv
        pt keyBytes ivBytes MAX_MALLOC_REQ physAvail slotsAvail allocStack 48) :=
  aes_256_cbc_encrypt_core_ok hpl hc heap heapCore block hheap_errno sretPtr ptPtr keyPtr ivPtr
    dqPt dqKey dqIv pt keyBytes ivBytes MAX_MALLOC_REQ physAvail slotsAvail allocStack
    hmemcpy hmemset hshim halloc hinit

@[fn_spec "_RNvNtCs9gJywVhUl3q_13signal_crypto7aes_cbc19aes_256_cbc_encrypt"]
theorem aes_256_cbc_encrypt_sym_ok (hpl : AesCbcPlacement pl)
    (hmusl : MuslRustLeavesPlacement pl) (hc : ctx ⊢ AesCbcHwCtx pl)
    (hleaves : ctx ⊢ MuslRustLeavesCtx pl) (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl)
    (hrt : RuntimeSatisfiesModule pl) (m : MallocngIface onExit pl)
    (sretPtr ptPtr keyPtr ivPtr : BitVec 64) (dqPt dqKey dqIv : Dfrac)
    (pt keyBytes ivBytes : List (BitVec 8)) (maxReq physAvail slotsAvail callocStack : Nat)
    (hcalloc : AbiCallOk onExit (pl.symAddr "calloc") ctx
      (callocNonOomSpec m.Heap m.Block maxReq physAvail slotsAvail callocStack))
    (hinit : AbiCallOk onExit (pl.symAddr featuresAesInitInnerSym) ctx
      (featuresAesInitInnerHwSpec pl 0xff#8)) :
    AbiCallOk onExit (pl.symAddr aes256CbcEncryptSym) ctx
      (aes256CbcEncryptSpec pl m.Heap m.Block sretPtr ptPtr keyPtr ivPtr dqPt dqKey dqIv
        pt keyBytes ivBytes maxReq physAvail slotsAvail (Nat.max 48 callocStack) 48) := by
  rw [hpl.sym_aes_cbc_encrypt]
  exact aes_256_cbc_encrypt_core_ok hpl hc m.Heap m.HeapCore m.Block m.heap_eq_errno_sep
    sretPtr ptPtr keyPtr ivPtr dqPt dqKey dqIv pt keyBytes ivBytes
    maxReq physAvail slotsAvail (Nat.max 48 callocStack) (musl_memcpy_uninit_ok hmusl hleaves)
    (muslRust_memset_uninit_ok hmusl hleaves)
    (hrt.rust_no_alloc_shim_ok (onExit := onExit) hrt_ctx)
    (abiCallOk_rdlAllocUninit_of_zeroed
      (hrt.rust_alloc_zeroed_ok m.Heap m.Block maxReq physAvail slotsAvail callocStack hrt_ctx hcalloc))
    hinit

end EncProofs

end LibsignalBinary.Proofs.Crypto.Aes.CbcEnc
