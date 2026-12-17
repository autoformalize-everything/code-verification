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
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Crypto.Aes.CbcDefs
public import LibsignalBinary.Proofs.Crypto.V2Helpers -- proof-setup: allow-public-import
import ProofLib.IPM
import ProofLib.VDec.IR.BV

/-!
# Shared ProofLib V2 Lifting, Callee, & Pure Helpers (`Crypto.Aes.CbcV2Helpers`)

Internal V2 helpers shared between `Crypto.Aes.CbcEnc` and `Crypto.Aes.CbcDec`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Aes.CbcV2Helpers

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp SepPersistent Dfrac AbiSpec AbiCallOk Reaches Entails emp ptsTo ptsToUninit
  ptsToU128 sepConj_assoc sepConj_left_comm sepConj_mono_left sepConj_mono_right sepExists_intro
  pure_sepConj_intro_left pers_dup bupd_frame_l bupd_frame_r ptsTo_append ptsTo_uninit_of_full)
open AtomSep.ObjLink (CodeAtom LinkPlacement CodeAtomLoaded)
open AtomSep.ABI.V2 (FnSpecAt AtomVeneersLoaded atomVeneersLoaded_of_noVeneers)
open VDec.IR (AllocaBaseBoundsMod16Ok IRFn IRCallSpec Val)
open VDec.Lift (FnMachCFG FnHints FrameLayout FnAbiBridgeSp checkFnDecompiled
  checkFnDecompiled_withMaxCalleeStack allocaBaseOf allocaBaseOf_nonNull allocaBaseOf_mod16
  liftFnAtom_sound_tail_gotAt_sp_on)
open VDec.V2 (CallCfg wpBlock)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (MuslRustLeavesPlacement MuslRustLeavesCtx MuslAllocDepsCtx
  MuslRustLeavesCtx_allocDeps memcpyUninitSpec memcpy_uninit_sym_ok)
open VerifiedLibraries.RustStd (rustAllocZeroedSym rdlAllocZeroedSpec)
open CryptoGames.CBC (blockToBytesLE bytesToBlock)
open LibsignalBinary.Generated.Protocol (
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueINtNtCsjxYjlTL81BW_3cbc7decrypt9DecryptorNtNtCsb7bNH8B6C8Z_3aes10autodetect6Aes256EECs9gJywVhUl3q_13signal_cryptoAtomId
  rINvNtNtCsb7bNH8B6C8Z_3aes5armv86expand10expand_keyKj20_Kjf_ECs9gJywVhUl3q_13signal_cryptoAtomId
  rINvNtNtCsb7bNH8B6C8Z_3aes5armv86expand17inv_expanded_keysKjf_ECs9gJywVhUl3q_13signal_cryptoAtomId)
open LibsignalBinary.Proofs.HookDischarge.CryptoAes.Armv8.Defs (
  armv8ExpandKey armv8InvExpandedKeys roundKeys15At roundKeys15Bytes blocks17At)
open LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures (featuresAesStorageSym featuresAesInitInnerSym
  featuresAesInitInnerHwSpec)
open LibsignalBinary.Proofs.Crypto.Aes.Armv8ExpandBase (leBytes128_eq_u128ToBytesLE
  roundKeys15At_eq_ptsTo roundKeys15Bytes_length armv8InvExpandedKeys15UninitSpec
  armv8_inv_expanded_keys15_uninit_atom_ok dropDecryptorHwUninitSpec
  drop_decryptor_aes256_uninit_atom_ok)
open LibsignalBinary.Proofs.Crypto.Aes.Armv8Expand (armv8ExpandKeyAtom armv8ExpandKey15UninitSpec
  armv8_expand_key15_uninit_atom_ok)
open LibsignalBinary.Proofs.Crypto.Aes.CbcDefs (AesCbcHwCtx u128ToBytesLE_eq_blockToBytesLE
  blockToBytesLE_bytesToBlock length_blockToBytesLE)
open LibsignalBinary.Proofs.Crypto.V2Helpers (gprLocs_0 gprLocs_1 gprLocs_2 gprLocs_3
  cCallSpec fnSpec_c fnSpec_atom_c uninitChunks ptsToUninit_eq_chunks)

/-! ## 1. Callee Wrappers & Shared `FnSpecAt` Builders -/

/-- Uninitialized-output variant of `rdlAllocZeroedSpec` (via `bupd` weakening on the zeroed buffer). -/
@[expose] def rdlAllocUninitSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (maxReq physAvail slotsAvail : Nat) (stackNeed : Nat := 0) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜1 ≤ rb.x0.toNat ∧ rb.x0.toNat ≤ maxReq ∧ rb.x1.toNat ≤ 16 ∧ rb.x1.toNat ≤ rb.x0.toNat ∧
      mallocPhysCost rb.x0.toNat ≤ physAvail ∧ mallocSlotsCost rb.x0.toNat ≤ slotsAvail⌝ ∗
    heap physAvail slotsAvail
  post := fun rb rb' =>
    ⌜rb'.x0 ≠ 0#64 ∧ rb'.x0.toNat % 16 = 0 ∧ rb'.x0.toNat + rb.x0.toNat ≤ USER_VA_LIMIT ∧
      rb'.x0.toNat + rb.x0.toNat ≤ 2 ^ 64⌝ ∗
    ptsToUninit rb'.x0 rb.x0.toNat ∗ block rb'.x0 rb.x0.toNat ∗
    heap (physAvail - mallocPhysCost rb.x0.toNat) (slotsAvail - mallocSlotsCost rb.x0.toNat)

/-- Weaken `rdlAllocZeroedSpec` to `rdlAllocUninitSpec` by forgetting the zero bytes via `bupd`. -/
theorem abiCallOk_rdlAllocUninit_of_zeroed {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {maxReq physAvail slotsAvail stackNeed : Nat}
    (hok : AbiCallOk onExit entry ctx
      (rdlAllocZeroedSpec heap block maxReq physAvail slotsAvail stackNeed)) :
    AbiCallOk onExit entry ctx
      (rdlAllocUninitSpec heap block maxReq physAvail slotsAvail stackNeed) := by
  let sp := rdlAllocUninitSpec heap block maxReq physAvail slotsAvail stackNeed
  refine AbiCallOk.elim_post_bupd (AbiCallOk.conseq
    (spec := rdlAllocZeroedSpec heap block maxReq physAvail slotsAvail stackNeed)
    (spec' := { sp with post := fun rb rb' => AtomSep.bupd (sp.post rb rb') })
    (le_refl _) (fun _ => Entails.rfl) (fun rb rb' => ?_) hok)
  dsimp only [rdlAllocZeroedSpec, rdlAllocUninitSpec, sp]
  have hu : ptsTo rb'.x0 .full (List.replicate rb.x0.toNat 0#8) ⊢
      AtomSep.bupd (ptsToUninit rb'.x0 rb.x0.toNat) := by
    simpa [List.length_replicate] using ptsTo_uninit_of_full rb'.x0 (List.replicate rb.x0.toNat 0#8)
  exact Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ hu))
    (Entails.trans (sepConj_mono_right _ (bupd_frame_r _ _)) (bupd_frame_l _ _))

/-- Void-return `AbiSpec` for ARMv8 key expansion into an uninitialized 240B round-key buffer. -/
@[expose] def expandKeyVoidSpec (outPtr keyPtr : BitVec 64) (dqKey : Dfrac)
    (keyBytes : List (BitVec 8)) : AbiSpec where
  stackNeed := 256
  pre := fun rb =>
    ⌜rb.x0 = outPtr ∧ rb.x1 = keyPtr ∧ keyBytes.length = 32⌝ ∗
    (ptsToUninit outPtr 240 ∗ ptsTo keyPtr dqKey keyBytes)
  post := fun _ _ =>
    roundKeys15At outPtr .full (armv8ExpandKey keyBytes) ∗ ptsTo keyPtr dqKey keyBytes

section CalleeSpecs
variable {pl : LinkPlacement} {ctx : SepProp}

/-- `armv8ExpandKeyAtom` satisfies `expandKeyVoidSpec` under any context entailing `AesCbcHwCtx pl`. -/
theorem armv8_expand_key_void_ok (onExit : ProcessOutcome → Prop) (hc : ctx ⊢ AesCbcHwCtx pl)
    (outPtr keyPtr : BitVec 64) (dqKey : Dfrac) (keyBytes : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr armv8ExpandKeyAtom.id) ctx
      (expandKeyVoidSpec outPtr keyPtr dqKey keyBytes) :=
  AbiCallOk.conseq (spec := armv8ExpandKey15UninitSpec outPtr keyPtr dqKey keyBytes)
    (le_refl _) (fun _ => Entails.rfl)
    (fun _ _ => by dsimp only [armv8ExpandKey15UninitSpec, expandKeyVoidSpec]; sep_cancel)
    (AbiCallOk.mono_ctx (Entails.trans hc (by unfold AesCbcHwCtx; sep_cancel))
      (armv8_expand_key15_uninit_atom_ok onExit pl outPtr keyPtr dqKey keyBytes))

theorem musl_memcpy_uninit_ok {onExit : ProcessOutcome → Prop} (hmusl : MuslRustLeavesPlacement pl)
    (hleaves : ctx ⊢ MuslRustLeavesCtx pl) (dq : Dfrac) (srcBs : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs) :=
  AbiCallOk.mono_ctx (Entails.trans hleaves
    (Entails.trans (MuslRustLeavesCtx_allocDeps pl) (by unfold MuslAllocDepsCtx; sep_cancel)))
    (memcpy_uninit_sym_ok dq srcBs hmusl.sym_memcpy)

variable [SepPersistent ctx]

theorem spec_memcpy_v2 {onExit : ProcessOutcome → Prop} (dq : Dfrac) (srcBs : List (BitVec 8))
    (h : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs)) :
    ctx ⊢ FnSpecAt onExit (pl.symAddr "memcpy") (cCallSpec 3 1 0 (memcpyUninitSpec dq srcBs)) :=
  fnSpec_c "memcpy" 3 1 0 h

theorem spec_expandKey_v2 (onExit : ProcessOutcome → Prop) (hc : ctx ⊢ AesCbcHwCtx pl)
    (outPtr keyPtr : BitVec 64) (dqKey : Dfrac) (keyBytes : List (BitVec 8)) :
    ctx ⊢ FnSpecAt onExit
      (pl.atomAddr rINvNtNtCsb7bNH8B6C8Z_3aes5armv86expand10expand_keyKj20_Kjf_ECs9gJywVhUl3q_13signal_cryptoAtomId + BitVec.ofNat 64 0)
      (cCallSpec 2 0 256 (expandKeyVoidSpec outPtr keyPtr dqKey keyBytes)) :=
  fnSpec_atom_c _ 2 0 256 (armv8_expand_key_void_ok onExit hc outPtr keyPtr dqKey keyBytes)

theorem spec_invKeys_v2 (onExit : ProcessOutcome → Prop) (hc : ctx ⊢ AesCbcHwCtx pl)
    (outPtr inPtr : BitVec 64) (ek : Vector (BitVec 128) 15) :
    ctx ⊢ FnSpecAt onExit
      (pl.atomAddr rINvNtNtCsb7bNH8B6C8Z_3aes5armv86expand17inv_expanded_keysKjf_ECs9gJywVhUl3q_13signal_cryptoAtomId + BitVec.ofNat 64 0)
      (cCallSpec 2 0 0 (armv8InvExpandedKeys15UninitSpec outPtr inPtr .full ek)) :=
  fnSpec_atom_c _ 2 0 0 (AbiCallOk.mono_ctx (Entails.trans hc (by unfold AesCbcHwCtx; sep_cancel))
    (armv8_inv_expanded_keys15_uninit_atom_ok onExit pl outPtr inPtr .full ek))

theorem spec_dropDec_v2 (onExit : ProcessOutcome → Prop) (hc : ctx ⊢ AesCbcHwCtx pl)
    (ptr : BitVec 64) (dqSt : Dfrac) :
    ctx ⊢ FnSpecAt onExit
      (pl.atomAddr rINvNtCs2kXltWtc1W_4core3ptr9drop_glueINtNtCsjxYjlTL81BW_3cbc7decrypt9DecryptorNtNtCsb7bNH8B6C8Z_3aes10autodetect6Aes256EECs9gJywVhUl3q_13signal_cryptoAtomId + BitVec.ofNat 64 0)
      (cCallSpec 1 1 16 (dropDecryptorHwUninitSpec (pl.symAddr featuresAesStorageSym) ptr dqSt)) :=
  fnSpec_atom_c _ 1 1 16 (AbiCallOk.mono_ctx (Entails.trans hc (by unfold AesCbcHwCtx; sep_cancel))
    (drop_decryptor_aes256_uninit_atom_ok onExit pl ptr dqSt))

theorem spec_initInner_v2 {onExit : ProcessOutcome → Prop}
    (h : AbiCallOk onExit (pl.symAddr featuresAesInitInnerSym) ctx (featuresAesInitInnerHwSpec pl 0xff#8)) :
    ctx ⊢ FnSpecAt onExit
      (pl.symAddr "_RNvNvNtNtNtCsb7bNH8B6C8Z_3aes5armv88features12features_aes8init_get10init_inner")
      (cCallSpec 0 1 48 (featuresAesInitInnerHwSpec pl 0xff#8)) :=
  fnSpec_c _ 0 1 48 h

theorem spec_alloc_v2 {onExit : ProcessOutcome → Prop}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {maxReq physAvail slotsAvail allocStack : Nat}
    (h : AbiCallOk onExit (pl.symAddr rustAllocZeroedSym) ctx
      (rdlAllocUninitSpec heap block maxReq physAvail slotsAvail allocStack)) :
    ctx ⊢ FnSpecAt onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc19___rust_alloc_zeroed")
      (cCallSpec 2 1 allocStack (rdlAllocUninitSpec heap block maxReq physAvail slotsAvail allocStack)) :=
  fnSpec_c _ 2 1 allocStack h

end CalleeSpecs

/-! ## 2. Pure BitVec, Round-Key Packing, & Q-Word Layout Helpers -/

abbrev aes960Bytes (keyBytes pad480 : List (BitVec 8)) : List (BitVec 8) :=
  (roundKeys15Bytes (armv8ExpandKey keyBytes) ++
    roundKeys15Bytes (armv8InvExpandedKeys (armv8ExpandKey keyBytes))) ++ pad480

theorem keys480_length (ek dk : Vector (BitVec 128) 15) :
    (roundKeys15Bytes ek ++ roundKeys15Bytes dk).length = 480 := by
  simp [roundKeys15Bytes_length]

theorem aes960Bytes_length (keyBytes : List (BitVec 8)) {pad480 : List (BitVec 8)}
    (h : pad480.length = 480) : (aes960Bytes keyBytes pad480).length = 960 := by
  simp [aes960Bytes, h, roundKeys15Bytes_length]

theorem keys480_merge (base : BitVec 64) (off : Nat) (ek dk : Vector (BitVec 128) 15) :
    (roundKeys15At (base + BitVec.ofNat 64 off) .full ek ∗
     roundKeys15At (base + BitVec.ofNat 64 (off + 240)) .full dk) =
    ptsTo (base + BitVec.ofNat 64 off) .full (roundKeys15Bytes ek ++ roundKeys15Bytes dk) := by
  rw [roundKeys15At_eq_ptsTo, roundKeys15At_eq_ptsTo,
    ptsTo_append (by simp [roundKeys15Bytes_length]), roundKeys15Bytes_length,
    BitVec.add_assoc, ← BitVec.ofNat_add]

theorem aes960_merge (base : BitVec 64) (off : Nat) (keyBytes pad480 : List (BitVec 8))
    (hpad : pad480.length = 480) :
    (ptsTo (base + BitVec.ofNat 64 off) .full
        (roundKeys15Bytes (armv8ExpandKey keyBytes) ++
          roundKeys15Bytes (armv8InvExpandedKeys (armv8ExpandKey keyBytes))) ∗
     ptsTo (base + BitVec.ofNat 64 (off + 480)) .full pad480) =
    ptsTo (base + BitVec.ofNat 64 off) .full (aes960Bytes keyBytes pad480) := by
  dsimp only [aes960Bytes]
  conv_rhs =>
    rw [ptsTo_append (by rw [keys480_length, hpad]; decide), keys480_length,
      BitVec.add_assoc, ← BitVec.ofNat_add]

theorem iv_append_merge (base : BitVec 64) (off : Nat) (pref ivBytes : List (BitVec 8))
    (hlen : pref.length + 16 ≤ 2 ^ 64) :
    (ptsTo (base + BitVec.ofNat 64 off) .full pref ∗
     ptsTo (base + BitVec.ofNat 64 (off + pref.length)) .full
       (leBytes128 (word128OfBytesLE (leBytes128 (bytesToBlock ivBytes)) 0))) =
    ptsTo (base + BitVec.ofNat 64 off) .full (pref ++ blockToBytesLE (bytesToBlock ivBytes)) := by
  rw [AtomSep.Pure.word128OfBytesLE_leBytes128, leBytes128_eq_u128ToBytesLE,
    u128ToBytesLE_eq_blockToBytesLE,
    ptsTo_append (by rw [length_blockToBytesLE]; exact hlen),
    BitVec.add_assoc, ← BitVec.ofNat_add]

/-- Reinterpret a 16-byte `ptsTo` slice as `ptsToU128` at `bytesToBlock bs`. -/
theorem ptsTo_eq_ptsToU128 {addr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    (h : bs.length = 16) :
    ptsTo addr dq bs = ptsToU128 addr dq (bytesToBlock bs) := by
  unfold ptsToU128
  rw [leBytes128_eq_u128ToBytesLE, u128ToBytesLE_eq_blockToBytesLE, blockToBytesLE_bytesToBlock h]

theorem and_mod16_eq {n : Nat} (hlt : n < 2 ^ 64) :
    BitVec.ofNat 64 n &&& 0xf#64 = BitVec.ofNat 64 (n % 16) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt,
    show (0xf#64 : BitVec 64).toNat = 2 ^ 4 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : n % 16 < 2 ^ 64)]

theorem lsr4_eq {n : Nat} (hlt : n < 2 ^ 64) :
    BitVec.ofNat 64 n >>> 4 = BitVec.ofNat 64 (n / 16) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega : n / 16 < 2 ^ 64), Nat.shiftRight_eq_div_pow]

theorem lsl4_eq {n : Nat} (hlt : 16 * n < 2 ^ 64) :
    BitVec.ofNat 64 n <<< 4 = BitVec.ofNat 64 (16 * n) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : n < 2 ^ 64), Nat.mod_eq_of_lt hlt,
    Nat.shiftLeft_eq, show n * 2 ^ 4 = 16 * n by omega, Nat.mod_eq_of_lt hlt]

private theorem testBit_lt4_of_mod16 {x i : Nat} (hmod : x % 16 = 0) (hi : i < 4) :
    x.testBit i = false := by
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not]; interval_cases i <;> omega

/-- Bitwise OR of a 16-byte-aligned address with `r < 16` equals addition by `r`. -/
theorem aligned16_or_eq_add {base : BitVec 64} {r : Nat}
    (hmod : base.toNat % 16 = 0) (hr : r < 16) :
    (base ||| BitVec.ofNat 64 r) = base + BitVec.ofNat 64 r := by
  have hsum : base.toNat + r < 2 ^ 64 := by have := base.isLt; omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : r < 2 ^ 64), Nat.mod_eq_of_lt hsum]
  apply Nat.eq_of_testBit_eq; intro i; rw [Nat.testBit_or]
  by_cases h4 : i < 4
  · rw [testBit_lt4_of_mod16 hmod h4, Bool.false_or, Nat.testBit_eq_decide_div_mod_eq,
      Nat.testBit_eq_decide_div_mod_eq, decide_eq_decide]; interval_cases i <;> omega
  · have hpow : 16 ≤ 2 ^ i := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 4 ≤ i)
    rw [Nat.testBit_lt_two_pow (by omega : r < 2 ^ i), Bool.or_false,
      Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
      show 2 ^ i = 16 * 2 ^ (i - 4) by rw [show (16 : Nat) = 2 ^ 4 from rfl, ← Nat.pow_add]; congr 1; omega,
      ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, show (base.toNat + r) / 16 = base.toNat / 16 by omega]

/-- `bfi base, n, #0, #4` on a 16-byte-aligned `base` adds `n % 16`. -/
theorem bfm64_0_3_aligned {base : BitVec 64} {n : Nat}
    (hmod : base.toNat % 16 = 0) (hn : n < 2 ^ 64) :
    Arm64.evalBitfield .W64 .BFM base (BitVec.ofNat 64 n) 0 3 =
      base + BitVec.ofNat 64 (n % 16) := by
  have hmask : base &&& 0xfffffffffffffff0#64 = base := by
    have hhi : ∀ i < 64, ¬(i < 4) → (0xfffffffffffffff0#64 : BitVec 64).getLsbD i = true := by decide
    apply BitVec.eq_of_getLsbD_eq; intro i hi; rw [BitVec.getLsbD_and]
    by_cases h4 : i < 4
    · rw [BitVec.getLsbD_eq_getElem hi, BitVec.getElem_eq_testBit_toNat, testBit_lt4_of_mod16 hmod h4,
        Bool.false_and]
    · rw [hhi i hi h4, Bool.and_true]
  rw [show Arm64.evalBitfield .W64 .BFM base (BitVec.ofNat 64 n) 0 3 =
    (base &&& 0xfffffffffffffff0#64) ||| (BitVec.ofNat 64 n &&& 0xf#64) by simp [Arm64.evalBitfield],
    hmask, and_mod16_eq hn]
  exact aligned16_or_eq_add hmod (Nat.mod_lt _ (by decide))

theorem not_sub_hi_of_le {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (hle : a ≤ b)
    (h : ConditionHolds .HI (AtomSep.subPState (BitVec.ofNat 64 a) (BitVec.ofNat 64 b)) = true) :
    False := by
  dsimp only [ConditionHolds] at h; rw [VDec.IR.subPState_c_eq_decide] at h
  obtain ⟨hc1, hne⟩ := Bool.and_eq_true _ _ |>.mp h
  simp only [decide_eq_true_iff, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hc1
  have : a ≠ b := fun he => by subst he; simp at hne
  omega

theorem not_sub_cc_of_le {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (hle : b ≤ a)
    (h : ConditionHolds .CC (AtomSep.subPState (BitVec.ofNat 64 a) (BitVec.ofNat 64 b)) = true) :
    False := by
  dsimp only [ConditionHolds] at h; rw [VDec.IR.subPState_c_eq_decide] at h
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h; omega

theorem bv_ofNat_ne_of_ne {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (hne : a ≠ b)
    (h : BitVec.ofNat 64 a = BitVec.ofNat 64 b) : False := by
  have htn := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at htn; exact hne htn

theorem not_sub_ne_false_of_ne {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (hne : a ≠ b)
    (h : ConditionHolds .NE (AtomSep.subPState (BitVec.ofNat 64 a) (BitVec.ofNat 64 b)) = false) :
    False := by
  have hq : ConditionHolds .EQ (AtomSep.subPState (BitVec.ofNat 64 a) (BitVec.ofNat 64 b)) = true := by
    simpa [ConditionHolds] using h
  exact bv_ofNat_ne_of_ne ha hb hne (by simpa [AtomSep.conditionHolds_EQ_subPState, beq_iff_eq] using hq)

scoped macro "cbc_call " s:term " with " "[" hs:ident* "]" " by " p:tacticSeq : tactic =>
  `(tactic| (
    wp_call
    dsimp only [$s:term, cCallSpec, gprLocs_0, gprLocs_1, gprLocs_2, gprLocs_3,
      AtomSep.ABI.V2.CallSig.regsOfVals, AtomSep.ABI.V2.RegLoc.write, AtomSep.ABI.V2.AbiVal.as64]
    iSplitL [$hs*]
    · iSplitL []
      · iPureIntro; ($p:tacticSeq)
      · iFrame))

scoped macro "cbc_memcpy " c:ident "," hctx:ident "," dq:term "," bs:term
    " with " "[" dst:ident src:ident "]" " as " "[" dstOut:ident srcOut:ident "]" " by " p:tacticSeq : tactic =>
  `(tactic| (
    iDestruct (spec_memcpy_v2 $dq $bs (($c:ident).hmemcpy $dq $bs)) with [#$hctx:ident] as hc
    cbc_call memcpyUninitSpec with [$dst:ident $src:ident] by ($p:tacticSeq)
    iIntros _ [$dstOut:ident [$srcOut:ident _]]))

scoped macro "cbc_memcpy_stack " c:ident "," hctx:ident "," hab:ident "," bs:term "," hlen:term
    " with " "[" dst:ident src:ident "]" " as " "[" dstOut:ident srcOut:ident "]" : tactic =>
  `(tactic| cbc_memcpy $c, $hctx, .full, $bs with [$dst $src] as [$dstOut $srcOut] by
    exact ⟨$hlen,
      LibsignalBinary.Proofs.Crypto.V2Helpers.alloca_off_le_of_va $hab (by decide),
      LibsignalBinary.Proofs.Crypto.V2Helpers.alloca_off_le_of_va $hab (by decide)⟩)

scoped macro "cbc_load_st " symEq:ident "," h:ident "," b:term : tactic =>
  `(tactic| (
    rw [$symEq:ident]
    simp only [AtomSep.ObjLink.LinkPlacement.targetBase, BitVec.add_zero]
    iDestruct (Entails.of_eq (show AtomSep.ptsToU8 _ _ $b = ptsTo _ _ [$b] from rfl)) with [$h:ident] as $h:ident
    wp_steps
    iDestruct (Entails.of_eq (show ptsTo _ _ [$b] = AtomSep.ptsToU8 _ _ $b from rfl)) with [$h:ident] as $h:ident))

scoped syntax "reclaim16 " "[" ident+ "]" : tactic
scoped macro_rules
  | `(tactic| reclaim16 [$h:ident]) =>
    `(tactic| iMod (AtomSep.IPM.ptsTo_reclaim_len 16 (AtomSep.Pure.leBytes128_length _)) with [$h:ident] as $h:ident)
  | `(tactic| reclaim16 [$h:ident $hs:ident*]) =>
    `(tactic| (reclaim16 [$h]; reclaim16 [$hs*]))

/-- Selected 16-byte little-endian `BitVec 128` vector lanes at `base + (off + 16 * i)`. -/
abbrev qPts {n : Nat} (base : BitVec 64) (off : Nat) (dq : Dfrac)
    (v : Vector (BitVec 128) n) : List Nat → SepProp
  | [] => emp
  | [i] => ptsTo (base + BitVec.ofNat 64 (off + 16 * i)) dq (leBytes128 v[i]!)
  | i :: j :: is =>
    ptsTo (base + BitVec.ofNat 64 (off + 16 * i)) dq (leBytes128 v[i]!) ∗
    qPts base off dq v (j :: is)

/-- Selected 16-byte uninitialized slots at `base + (off + 16 * i)`. -/
abbrev u16Pts (base : BitVec 64) (off : Nat) : List Nat → SepProp
  | [] => emp
  | [i] => ptsToUninit (base + BitVec.ofNat 64 (off + 16 * i)) 16
  | i :: j :: is =>
    ptsToUninit (base + BitVec.ofNat 64 (off + 16 * i)) 16 ∗ u16Pts base off (j :: is)

/-- Unfold `roundKeys15At (base + off)` as a `qPts` bundle. -/
theorem roundKeys15At_add (base : BitVec 64) (off : Nat) (dq : Dfrac) (rks : Vector (BitVec 128) 15) :
    roundKeys15At (base + BitVec.ofNat 64 off) dq rks =
      qPts base off dq rks [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] := by
  dsimp only [roundKeys15At, ptsToU128, qPts]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, getElem!_pos, Nat.reduceLT, Nat.reduceMul,
    Nat.add_zero]

/-- Unfold `blocks17At (base + off)` as a `qPts` bundle. -/
theorem blocks17At_add (base : BitVec 64) (off : Nat) (dq : Dfrac) (v : Vector (BitVec 128) 17) :
    blocks17At (base + BitVec.ofNat 64 off) dq v =
      qPts base off dq v [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16] := by
  dsimp only [blocks17At, ptsToU128, qPts]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, getElem!_pos, Nat.reduceLT, Nat.reduceMul,
    Nat.add_zero]

/-- Split `ptsToUninit (base + off) 240` into 15 contiguous 16-byte uninitialized slots. -/
theorem ptsToUninit_240_split15_add (base : BitVec 64) (off : Nat) :
    ptsToUninit (base + BitVec.ofNat 64 off) 240 =
      u16Pts base off [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] := by
  simpa only [uninitChunks, u16Pts, List.sum_cons, List.sum_nil, Nat.add_assoc,
      Nat.reduceMul, Nat.reduceAdd, Nat.add_zero] using
    ptsToUninit_eq_chunks base off [16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16]
      (by decide) (by decide)

/-! ## 3. Sret + 6-Arg V2 Lifting Bridge (`liftFn_abiCallOk_v2_sret6_mod16`) -/

private def unpackArgs7 :
    List Val → Option (BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64)
  | [.i64 sret, .i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5] =>
    some (sret, a0, a1, a2, a3, a4, a5)
  | _ => none

private theorem valsMatchEntryLocs_gprs {rb0 : AtomSep.MachineRegs} :
    ∀ {rs : List (BitVec 5)} {args : List Val},
      VDec.Lift.valsMatchEntryLocs rb0 (rs.map fun r => (.gpr r, .i64)) args →
      args = rs.map fun r => .i64 (rb0.readReg64 (.gpr r))
  | [], [], _ => rfl
  | [], _ :: _, h => False.elim h
  | _ :: _, [], h => False.elim h
  | _ :: _, v :: _, h => by
      cases v with
      | i64 _ => rcases h with ⟨rfl, h⟩; exact congrArg _ (valsMatchEntryLocs_gprs h)
      | _ => exact False.elim h

/-- VDec V2 lifting bridge preserving `AllocaBaseBoundsMod16Ok` for `sret + 6`-arg void functions. -/
theorem liftFn_abiCallOk_v2_sret6_mod16 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn) (abi : AbiSpec) (mcs : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl) (hnoVen : ∀ off, pl.veneerAt atom.id off = none)
    (hdec : checkFnDecompiled atom m hints fn = true) (hall64 : hints.allBlockIn64 = true)
    (hnonnull : ({ hints.layout with maxCalleeStack := mcs } : FrameLayout).allAllocasNonNull = true)
    (hstack : abi.stackNeed = hints.layout.frameSize + mcs)
    (hstrong : VDec.V2.allSigsStrong m.symSigs = true := by decide)
    (hentry0 : m.entryOff = 0 := by rfl) (hnoGot : m.gotTargets = [] := by rfl)
    (hentry : hints.blockIns[m.entry]? = some (hints.blockIns[0]!) := by rfl)
    (hsret : (hints.blockIns[0]!).ssaLocs =
      [(.gpr 8#5, .i64), (.gpr 0#5, .i64), (.gpr 1#5, .i64), (.gpr 2#5, .i64),
       (.gpr 3#5, .i64), (.gpr 4#5, .i64), (.gpr 5#5, .i64)] := by rfl)
    (hret : hints.retRegs = [] := by rfl) (hvret : hints.retVRegs = [] := by rfl)
    (halloc : fn.allocas = hints.layout.allocaSizes := by rfl)
    (halloc_ne : fn.allocas.isEmpty = false := by rfl)
    (hpre_only : ∀ rb, abi.pre rb = abi.pre
      { x8 := rb.x8, x0 := rb.x0, x1 := rb.x1, x2 := rb.x2, x3 := rb.x3, x4 := rb.x4, x5 := rb.x5 } := by
      intro _; rfl)
    (hpost_only : ∀ rb rb', abi.post
      { x8 := rb.x8, x0 := rb.x0, x1 := rb.x1, x2 := rb.x2, x3 := rb.x3, x4 := rb.x4, x5 := rb.x5 } {} =
      abi.post rb rb' := by intro _ _; rfl)
    (hok : ∀ ab sret a0 a1 a2 a3 a4 a5,
      AllocaBaseBoundsMod16Ok fn.allocas hints.layout.allocaOffs ab →
      (ctx ∗ abi.pre { x8 := sret, x0 := a0, x1 := a1, x2 := a2, x3 := a3, x4 := a4, x5 := a5 } ∗
        VDec.IR.allocasUninit ab fn.allocas 0) ⊢
      wpBlock onExit (CallCfg.ofFn pl m hints mcs .sysv) fn ab
        (fun _ => abi.post { x8 := sret, x0 := a0, x1 := a1, x2 := a2, x3 := a3, x4 := a4, x5 := a5 } {} ∗
          VDec.IR.allocasUninit ab fn.allocas 0)
        fn.entry [.i64 sret, .i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5]
        (fun _ => abi.post { x8 := sret, x0 := a0, x1 := a1, x2 := a2, x3 := a3, x4 := a4, x5 := a5 } {})) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx abi := by
  let hints' : FnHints := { hints with layout := { hints.layout with maxCalleeStack := mcs } }
  let cfg := CallCfg.ofFn pl m hints mcs .sysv
  let callees := VDec.V2.v2CalleeEnv onExit cfg
  let bridgeAbi : AbiSpec := { stackNeed := abi.stackNeed, pre := fun rb => ctx ∗ abi.pre rb, post := abi.post }
  let mkRb (sret a0 a1 a2 a3 a4 a5 : BitVec 64) : AtomSep.MachineRegs :=
    { x8 := sret, x0 := a0, x1 := a1, x2 := a2, x3 := a3, x4 := a4, x5 := a5 }
  let irSpec : BitVec 64 → IRCallSpec := fun _ =>
    { pre := fun args => match unpackArgs7 args with
        | some (s, a0, a1, a2, a3, a4, a5) => ctx ∗ abi.pre (mkRb s a0 a1 a2 a3 a4 a5)
        | none => ⌜False⌝
      post := fun args rv =>
        if cfg.validRets rv then
          match unpackArgs7 args with
          | some (s, a0, a1, a2, a3, a4, a5) => abi.post (mkRb s a0 a1 a2 a3 a4 a5) {}
          | none => ⌜False⌝
        else ∃ₛ R : SepProp, R }
  have hbridge : FnAbiBridgeSp hints' (hints.blockIns[0]!) irSpec bridgeAbi .sysv :=
    { stackEq := by simp [hints', bridgeAbi, hstack]
      pre_ok := fun rb0 =>
        Entails.trans
          (pure_sepConj_intro_left (by rw [hsret]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩)
            (by dsimp only [bridgeAbi, irSpec, unpackArgs7, mkRb]; rw [← hpre_only rb0]; exact Entails.rfl))
          (sepExists_intro
            (fun a => ⌜VDec.Lift.valsMatchEntryLocs rb0 (hints.blockIns[0]!).ssaLocs a⌝ ∗ (irSpec rb0.sp).pre a)
            [.i64 rb0.x8, .i64 rb0.x0, .i64 rb0.x1, .i64 rb0.x2, .i64 rb0.x3, .i64 rb0.x4, .i64 rb0.x5])
      post_ok := fun rb0 rb' args retVals _ hvm hrv => by
        rw [hsret] at hvm
        obtain rfl : args = [.i64 rb0.x8, .i64 rb0.x0, .i64 rb0.x1, .i64 rb0.x2,
            .i64 rb0.x3, .i64 rb0.x4, .i64 rb0.x5] :=
          valsMatchEntryLocs_gprs (rs := [8#5, 0#5, 1#5, 2#5, 3#5, 4#5, 5#5]) hvm
        cases retVals with
        | cons _ _ => simp only [hints', hret, hvret, VDec.Lift.valsMatchRetLocs] at hrv; exact False.elim hrv
        | nil =>
          have hv : cfg.validRets [] = true := by
            simp [cfg, CallCfg.ofFn, hret, hvret, VDec.V2.CallCfg.validRets,
              VDec.V2.validRetsG, VDec.V2.validRetValsBoolG]
          dsimp only [irSpec, bridgeAbi, unpackArgs7, mkRb]; simp only [hv, ↓reduceIte]
          rw [hpost_only]; exact Entails.rfl }
  have habi := liftFnAtom_sound_tail_gotAt_sp_on
    (fun _ => AllocaBaseBoundsMod16Ok fn.allocas hints.layout.allocaOffs)
    atom m hints' fn (fun _ => callees) irSpec bridgeAbi (hints.blockIns[0]!)
    hcode (fun _ ht => by rw [hnoGot] at ht; cases ht)
    (VDec.V2.checkFnDecompiledGotAt_of_checkFnDecompiled (checkFnDecompiled_withMaxCalleeStack mcs hdec) hentry0)
    hall64 hentry
    (VDec.V2.v2CalleeEnv_calleeAbiEnvTailSpOn
      (Entails.trans (by iStart as _; iPureIntro) (atomVeneersLoaded_of_noVeneers hnoVen))
      (VDec.V2.allSigsStrong_ok hstrong))
    hbridge
    (fun sp0 hvalid hcap hsp16 hva =>
      ⟨fun i sz hi => by rw [halloc] at hi; exact ⟨(allocaBaseOf_nonNull hvalid hnonnull hcap hi).2, hva i sz hi⟩,
       fun i off hi => allocaBaseOf_mod16 hvalid (Nat.le_trans (Nat.le_add_right _ _) hcap) hsp16 i off hi⟩)
    (fun _ ab args hab => by
      cases hfa : fn.allocas with
      | nil => rw [hfa] at halloc_ne; exact absurd halloc_ne (by decide)
      | cons _ _ =>
        cases hup : unpackArgs7 args with
        | none => dsimp only [irSpec]; rw [hup]; exact VDec.IR.IRReaches.pure_left False.elim
        | some v =>
          rcases v with ⟨sret, a0, a1, a2, a3, a4, a5⟩
          have hargs : args = [.i64 sret, .i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5] := by
            unfold unpackArgs7 at hup; split at hup <;> cases hup; rfl
          subst hargs
          have hir := VDec.V2.wpBlock_sound (hok ab sret a0 a1 a2 a3 a4 a5 hab)
          rw [halloc_ne, hfa] at hir
          refine VDec.IR.IRReaches.mono_posts (fun rv => ?_) (fun rv => ?_)
            (VDec.IR.IRReaches.conseq (by dsimp only [irSpec, unpackArgs7, mkRb]; rw [sepConj_assoc]; exact Entails.rfl) hir)
          · dsimp only [irSpec, unpackArgs7, mkRb, Bool.false_eq_true, ↓reduceIte, cfg]
            cases (CallCfg.ofFn pl m hints mcs .sysv).validRets rv
            · exact sepConj_mono_left _ (sepExists_intro (fun R : SepProp => R) _)
            · exact Entails.rfl
          · dsimp only [irSpec, unpackArgs7, mkRb, cfg]
            cases (CallCfg.ofFn pl m hints mcs .sysv).validRets rv <;> exact Entails.rfl)
    (fun _ => VDec.V2.v2CalleeEnv_calleeAddrOk)
  rw [hentry0, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, AbiCallOk.def_iff] at habi
  rw [AbiCallOk.def_iff]; intro rb cap hsp hcap
  refine Reaches.mono_pre ?_ (habi rb cap hsp hcap)
  refine Entails.trans (sepConj_mono_left _ (Entails.of_eq (pers_dup ctx))) ?_
  simp only [bridgeAbi, sepConj_assoc]
  rw [sepConj_left_comm ctx (AtomSep.regsOwn rb), sepConj_left_comm ctx (AtomSep.StackBelow rb.sp cap)]
  exact Entails.rfl

end LibsignalBinary.Proofs.Crypto.Aes.CbcV2Helpers
