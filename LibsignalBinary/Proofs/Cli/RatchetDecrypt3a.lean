/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64 -- proof-setup: allow-public-import
public import ProofLib -- proof-setup: allow-public-import
public import VerifiedLibraries.Mallocng -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsTypes -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetEncrypt1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetDecrypt1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom -- proof-setup: allow-public-import
public import GeneratedLean.CliAtoms -- proof-setup: allow-public-import
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Common.AtomSepHoareBase
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Protocol.Placement
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol3
import LibsignalBinary.Proofs.Cli.RatchetClone0
import LibsignalBinary.Proofs.Cli.RatchetDrop1
import LibsignalBinary.Proofs.Cli.RatchetDrop3
import LibsignalBinary.Proofs.Cli.RatchetEncrypt2
import LibsignalBinary.Proofs.Cli.RatchetEncrypt3

/-!
# `libsignal_cli_ratchet::decrypt_signal` Epilogues, `Vec<SPE>` Drop, & Error Paths (`Cli.RatchetDecrypt3a`)

Consolidated `.rodata`/vtable projections, `Words36At`/`bfi` helpers, shared return epilogues
(`+0x2288..+0x254c`), `Vec<SignalProtocolError>` jump-table drop (`+0x1ec4..+0x1f88`), `"decryption failed"`
allocation tail (`+0x0858`), `session_version` mismatch (`+0x07e0`), and `try_decrypt` error dispatch
(`+0x1774`) for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048

public section

namespace LibsignalBinary.Proofs.Cli.RatchetDecrypt3a

open Arm64
open Arm64.Obj (pageOf)
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiCallOk Dfrac CalleeSavedPreserved MachineRegs SepProp SepPersistent StackBelow
  stackBelow_free_uninit Entails Reaches emp emp_sepConj sepConj_emp sepConj_comm sepConj_assoc
  sepConj_mono sepConj_mono_left sepConj_mono_right sepConj_elim_left pure_sepConj_elim_left
  pure_sepConj_intro_left sepExists_intro sepExists_elim sepExists_mono sepExists_sepConj_left
  sepExists_sepConj_right sepImp_intro sepImp_mp regsOwn ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToU128
  ptsToUninit ptsToUninit_zero ptsToUninit_add ptsTo_append roDataAtomLoaded_extract_slice
  conditionHolds_CS_addPState)
open AtomSep.ObjLink (CodeAtom LinkPlacement roDataAtomLoaded_noRelocs roDataAtomLoaded_bounds)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.RustStd (rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open LibsignalBinary.Proofs.Common.AtomSepHoareBase (UninitSegments listNatSum ptsToUninit_eq_segments)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeSatisfiesModule RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_no_alloc_shim_in_runtime_ctx rust_alloc_in_runtime_ctx)
open LibsignalBinary.Proofs.Protocol.Placement (maxLogLevelFilterSym)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord resultOkNeg2Word speTagBaseWord
  isSpeCopyTag isSpeStringTag SpeRuntimeVal SignalProtocolErrorValOwn SignalProtocolErrorAnyOwn
  RustVecU8Own RustVecVecU8Own RustVecU8SliceOwn ProtoSessionData SessionStructureOwn OptSessionStructureOwn)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (MaxLogOffCtx)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmPlacement CliRatchetDecryptLoadedCtx
  cliRatchetDecryptLoadedCtx_to_mainCore roDataAtomLoaded_shf_bytes)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (CliAddressRef PollReadyVecResultOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps CliExtProtocol)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol3 (rawVecGrowOneSpec_frameX16 rawVecGrowOneSpec_frameX30)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (sessionStoreVtAtom loadSessionSym
  StoresTraitVtablesLoaded stores_trait_vtables_of_mainCore_ctx noopRetSpec noopRetSpec_frameX16 noopRetSpec_frameX30)
open LibsignalBinary.Proofs.Cli.RatchetDefs (decryptSignalAtom decryptSignalJtAtom
  rd_ctx_decrypt_signal_jt rd_ctx_lanon_43 rd_ctx_cst16_off40)
open LibsignalBinary.Proofs.Cli.RatchetClone0 (pure_eq_emp ptsToU64_pair_eq ofNat64_toNat
  ofNat64_eq_zero_iff reloc_pair reloc_vecU8 reaches_contradict_false reaches_strip_alloc_pure alloc_u8_pure)
open LibsignalBinary.Proofs.Cli.RatchetDrop1 (freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  dealloc_no_refund_in_hrm_ctx reaches_forget_vecHdr24 reaches_forget_vec_data reaches_merge_uninit
  ofNat64_sub_one closure0Spec_frameX16 closure0Spec_frameX30 closure0_atom_rd_ok)
open LibsignalBinary.Proofs.Cli.RatchetDrop3 (dropGlueSessionStructureSpec_frameX16
  dropGlueSessionStructureSpec_frameX30 drop_glue_session_structure_rd_ok)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (split_ptsTo_word64 split_ptsTo_word128
  reaches_materialize_uninit IsNonReadyPollWord relocAt_of_relocHead reloc_ptsTo_len
  relocHead_vecU8 relocHead_speAny reaches_blr_call)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt2 (spe_copy_tag_own spe_withString_own
  stringCloneVecSpec_frameX16 stringCloneVecSpec_frameX30 string_clone_vec_ok
  reaches_forget_ptsTo_len reaches_forget_u64 reaches_forget_u8)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt3 (readSlice_zero_leBytes128_pair
  word128OfBytesLE_leBytes128_pair_0 word128OfBytesLE_leBytes128_pair_16 ptsToU128_pair_eq
  reaches_apply_sub ss_cap_ne_neg1 sessionStructure_peek_cap)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (checkSubCodeAtom shiftAtomPl
  shiftAtomPl_atomAddr_self shiftAtomPl_atomAddr_ne shiftAtomPl_symAddr_apply)
open LibsignalBinary.Proofs.Cli.RatchetDecrypt1 (DecSavedRegs SimdV10To15Eq simdV10To15Eq_upd
  simdV10To15Eq_step DecArgSlots DecWakerCtx DecClosureEnv reaches_pers_extract sepImp_mp_swap
  split_ptsTo_word32 readSlice16_leBytes64_pair word64_leBytes64_pair_0 word64_leBytes64_pair_8
  liftDecSymOk liftDecAtomOk reaches_with_decSub reaches_exit_decSub)
open LibsignalBinary.Generated.Cli (lanon_0e93aae8a0e82aa84a1b3de7af9ca450_40AtomId
  lanon_0e93aae8a0e82aa84a1b3de7af9ca450_43Atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_43AtomId
  libsignal_cli_handshake_cst16_off40Atom libsignal_cli_ratchet_cst16_offb0Atom
  libsignal_cli_ratchet_cst16_offb0AtomId
  libsignal_cli_ratchet_rNvCsc0EQJte0mPO_21libsignal_cli_ratchet14decrypt_signalAtomId
  rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management23try_decrypt_from_recordNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsE0B1pAtomId
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage16SessionStructureECsc0EQJte0mPO_21libsignal_cli_ratchetAtomId)

attribute [local simp] readSlice_zero_leBytes128_pair word128OfBytesLE_leBytes128_pair_0
  word128OfBytesLE_leBytes128_pair_16 stringCloneVecSpec_frameX16 stringCloneVecSpec_frameX30
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30 rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
  closure0Spec_frameX16 closure0Spec_frameX30 dropGlueSessionStructureSpec_frameX16
  dropGlueSessionStructureSpec_frameX30 rawVecGrowOneSpec_frameX16 rawVecGrowOneSpec_frameX30
  noopRetSpec_frameX16 noopRetSpec_frameX30

/-! ## 1. `.rodata` Projections, `Words36At`, `bfi` Lemmas, & Sub-Atom Windows -/

theorem vt_slot_load_session {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (hctx : ctx ⊢ CliRatchetDecryptLoadedCtx pl) :
    ctx ⊢ ⌜(pl.atomAddr sessionStoreVtAtom.id).toNat % 8 = 0 ∧ (pl.atomAddr sessionStoreVtAtom.id).toNat + 40 ≤ 2 ^ 48⌝ ∗
      ptsToU64 (pl.atomAddr sessionStoreVtAtom.id + 0x18#64) .discarded (pl.symAddr loadSessionSym) :=
  Entails.trans (stores_trait_vtables_of_mainCore_ctx (cliRatchetDecryptLoadedCtx_to_mainCore hctx))
    (by dsimp only [StoresTraitVtablesLoaded]; exact pure_sepConj_elim_left fun ⟨h1, h2, _⟩ => pure_sepConj_intro_left ⟨h1, h2⟩ (by sep_cancel))

theorem ctx_ro_lanon_43 {pl : LinkPlacement} {ctx : SepProp} (hctx : ctx ⊢ CliRatchetDecryptLoadedCtx pl) :
    ctx ⊢ ptsTo (pl.atomAddr lanon_0e93aae8a0e82aa84a1b3de7af9ca450_43Atom.id) .discarded
      lanon_0e93aae8a0e82aa84a1b3de7af9ca450_43Atom.bytes :=
  Entails.trans (rd_ctx_lanon_43 hctx)
    (roDataAtomLoaded_noRelocs rfl (by decide))

theorem ctx_ro_cst16_offb0 {pl : LinkPlacement} {ctx : SepProp}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliRatchetDecryptLoadedCtx pl) :
    ctx ⊢ ptsTo (pl.atomAddr libsignal_cli_ratchet_cst16_offb0Atom.id) .discarded
      libsignal_cli_ratchet_cst16_offb0Atom.bytes :=
  Entails.trans (rd_ctx_cst16_off40 hctx)
    (roDataAtomLoaded_shf_bytes (prim := libsignal_cli_handshake_cst16_off40Atom)
      (sec := libsignal_cli_ratchet_cst16_offb0Atom) hpl.shf_libsignal_cli_ratchet_cst16_offb0)

theorem decSub_ret_eq (pl : LinkPlacement) (subAtom : CodeAtom) (startOff nextLocal nextFull : Nat)
    (h : startOff + nextLocal = nextFull := by decide) :
    (shiftAtomPl pl decryptSignalAtom.id subAtom.id startOff).atomAddr subAtom.id + BitVec.ofNat 64 nextLocal =
      pl.atomAddr decryptSignalAtom.id + BitVec.ofNat 64 nextFull := by
  subst h; rw [shiftAtomPl_atomAddr_self, BitVec.add_assoc, ← BitVec.ofNat_add]

@[expose] def Words36At (p : BitVec 64) (bs : List (BitVec 8)) : SepProp :=
  ptsToU128 p .full (word128OfBytesLE bs 0) ∗
  ptsToU128 (p + 16#64) .full (word128OfBytesLE (bs.drop 16) 0) ∗
  ptsToU32 (p + 32#64) .full (word32OfBytesLE (bs.drop 32) 0)

theorem ptsTo_eq_words36 (p : BitVec 64) {bs : List (BitVec 8)} (hl : bs.length = 36) :
    ptsTo p .full bs = Words36At p bs := by
  dsimp only [Words36At]
  rw [split_ptsTo_word128 p (n := 20) hl, split_ptsTo_word128 (p + 16#64) (n := 4) (by simp [hl]),
      split_ptsTo_word32 ((p + 16#64) + 16#64) (n := 0) (by simp [hl]),
      show List.drop 4 (List.drop 16 (List.drop 16 bs)) = [] by simp [hl], AtomSep.ptsTo_nil, sepConj_emp]
  simp only [List.drop_drop, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]

theorem words36_of_16_4_16 (p : BitVec 64) {bs : List (BitVec 8)} (hl : bs.length = 36) :
    (ptsToU128 p .full (word128OfBytesLE bs 0) ∗
      ptsToU32 (p + 16#64) .full (word32OfBytesLE (bs.drop 16) 0) ∗
      ptsToU128 (p + 20#64) .full (word128OfBytesLE (bs.drop 20) 0)) = Words36At p bs := by
  rw [← ptsTo_eq_words36 p hl, split_ptsTo_word128 p (n := 20) hl,
      split_ptsTo_word32 (p + 16#64) (n := 16) (by simp [hl]),
      split_ptsTo_word128 ((p + 16#64) + 4#64) (n := 0) (by simp [hl]),
      show List.drop 16 (List.drop 4 (List.drop 16 bs)) = [] by simp [hl], AtomSep.ptsTo_nil, sepConj_emp]
  simp only [List.drop_drop, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]

theorem ptsTo_40_eq_u32_words36 (p : BitVec 64) {bs : List (BitVec 8)} (hl : bs.length = 40) :
    ptsTo p .full bs = (ptsToU32 p .full (word32OfBytesLE bs 0) ∗ Words36At (p + 4#64) (bs.drop 4)) := by
  rw [split_ptsTo_word32 p (n := 36) hl, ptsTo_eq_words36 (p + 4#64) (by simp [hl])]

theorem reaches_forget_words36 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (p : BitVec 64) {bs : List (BitVec 8)} (hl : bs.length = 36) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ Words36At p bs ∗ R)
    (hk : Reaches onExit pc (ptsToUninit p 36 ∗ R) post) : Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_; rw [← ptsTo_eq_words36 p hl]
  exact reaches_forget_ptsTo_len p (bs := bs) 36 hl Entails.rfl hk

@[expose] def evalBfiW32 (x21 x20 : BitVec 64) : BitVec 32 := (x21.truncate 32 &&& 255#32) ||| (x20.truncate 32 <<< 8)

theorem bfi_step_eq (x21 x20 : BitVec 64) :
    BitVec.truncate 32
      (if (BitfieldOp.BFM == BitfieldOp.UBFM && decide True) = true then
         BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 x20) <<< 8))
       else BitVec.zeroExtend 64 (BitVec.truncate 32
         (BitVec.zeroExtend 64 (BitVec.truncate 32 x21) &&& ~~~(BitVec.ofNat 64 (Nat.shiftLeft 1 24 - 1) <<< 8) |||
           (BitVec.zeroExtend 64 (BitVec.truncate 32 x20) &&& BitVec.ofNat 64 (Nat.shiftLeft 1 24 - 1)) <<< 8))) =
      evalBfiW32 x21 x20 := by
  rw [show (BitfieldOp.BFM == BitfieldOp.UBFM && decide True) = false by decide,
      show BitVec.ofNat 64 (Nat.shiftLeft 1 24 - 1) = (BitVec.allOnes 24).zeroExtend 64 by decide]
  simp only [Bool.false_eq_true, ↓reduceIte]; unfold evalBfiW32
  rw [show (255#32 : BitVec 32) = (BitVec.allOnes 8).zeroExtend 32 by decide]
  apply BitVec.eq_of_getLsbD_eq; intro i hi; by_cases h8 : i < 8
  · simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes, hi, h8, show i < 64 by omega, decide_true]; simp
  · simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes, hi, h8, show i < 64 by omega,
      show i - 8 < 24 by omega, show i - 8 < 32 by omega, show i - 8 < 64 by omega, decide_true, decide_false]; simp

theorem evalBitfield_bfi8_lsr8 (w : BitVec 32) :
    evalBfiW32 (w.zeroExtend 64) ((w >>> 8).zeroExtend 64) = w := by
  unfold evalBfiW32; rw [show (255#32 : BitVec 32) = (BitVec.allOnes 8).zeroExtend 32 by decide]
  apply BitVec.eq_of_getLsbD_eq; intro i hi; by_cases h8 : i < 8
  · simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes, hi, h8, show i < 64 by omega, decide_true]; simp
  · simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes, hi, h8, show i < 64 by omega,
      show i - 8 < 32 by omega, show i - 8 < 64 by omega, show 8 + (i - 8) = i by omega, decide_true, decide_false]; simp

theorem evalBfiW32_ubfm_lsr8 (w : BitVec 32) {x21 x20 : BitVec 64}
    (hx21 : x21 = w.zeroExtend 64) (hr20 : x20.truncate 32 = (w >>> 8)) :
    evalBfiW32 x21 x20 = w := by
  have hx : evalBfiW32 x21 x20 = evalBfiW32 (w.zeroExtend 64) ((w >>> 8).zeroExtend 64) := by
    unfold evalBfiW32; rw [hx21, hr20]
    have htr : (((w >>> 8).zeroExtend 64).truncate 32) = (w >>> 8) := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi; simp only [BitVec.getLsbD_setWidth, hi, show i < 64 by omega, decide_true, Bool.true_and]
    rw [htr]
  rw [hx, evalBitfield_bfi8_lsr8]

theorem dec_ubfm_lsr8_word32 (w : BitVec 32) :
    BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 (w.zeroExtend 64 >>> 8))))) =
      w >>> 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  by_cases h24 : 8 + i < 32
  · simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, hi,
      show i < 64 by omega, show 8 + i < 64 by omega, decide_true, Bool.true_and]
  · simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, hi,
      show i < 64 by omega, show 8 + i < 64 by omega,
      BitVec.getLsbD_of_ge w (8 + i) (by omega), decide_true, Bool.true_and]

theorem evalBitfield_bfi8_bytes (b0 : BitVec 8) (h16 : BitVec 16) (b3 : BitVec 8) :
    evalBfiW32 (b0.zeroExtend 64) ((h16.zeroExtend 64) ||| ((b3.zeroExtend 64) <<< 16)) =
    word32OfBytesLE [b0, h16.truncate 8, (h16 >>> 8).truncate 8, b3] 0 := by
  have hle : leBytes32 (evalBfiW32 (b0.zeroExtend 64) ((h16.zeroExtend 64) ||| ((b3.zeroExtend 64) <<< 16))) =
      [b0, h16.truncate 8, (h16 >>> 8).truncate 8, b3] := by
    unfold leBytes32 evalBfiW32; rw [show (255#32 : BitVec 32) = (BitVec.allOnes 8).zeroExtend 32 by decide]
    simp only [List.cons.injEq, and_true]; refine ⟨?_, ?_, ?_, ?_⟩
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
        BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes, Nat.zero_add, hi, show i < 32 by omega, show i < 64 by omega, decide_true]; simp
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
        BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes, hi, show 8 + i < 32 by omega, show ¬ (8 + i < 8) by omega,
        show i < 16 by omega, show i < 32 by omega, show i < 64 by omega, show 8 + i - 8 = i by omega, decide_true, decide_false]; simp
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
        BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes, hi, show 16 + i < 32 by omega,
        show ¬ (16 + i < 8) by omega, show 16 + i - 8 = 8 + i by omega, show 8 + i < 16 by omega, show 8 + i < 32 by omega,
        show 8 + i < 64 by omega, decide_true, decide_false]; simp
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
        BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes, hi, show 24 + i < 32 by omega, show ¬ (24 + i < 8) by omega,
        show 24 + i - 8 = 16 + i by omega, show 16 + i < 32 by omega, show 16 + i < 64 by omega, show ¬ (16 + i < 16) by omega,
        show 16 + i - 16 = i by omega, show i < 64 by omega, BitVec.getLsbD_of_ge h16 (16 + i) (by omega), decide_true, decide_false]; simp
  simpa only [AtomSep.Pure.word32OfBytesLE_leBytes32] using congrArg (fun l => word32OfBytesLE l 0) hle

@[expose] def decWin2288Atom : CodeAtom :=
  { id := { unit := "__ratchet_dec_sub", idx := 0x2288 }, align := 4,
    bytes := [
      0xf94087f3#32, 0x911843e8#32, 0xaa1303e0#32, 0x94000000#32, 0x39406268#32, 0xb94613f5#32, 0x3918a3e8#32, 0x911843e8#32, 0x53087eb4#32, 0x3cc04100#32, 0x3dc18be1#32, 0x911343e8#32,
      0x3d816be0#32, 0x3c8dc101#32, 0xd28000c8#32, 0xf2f00008#32, 0x91001919#32, 0xf9415be1#32, 0xb4000081#32, 0xf9415fe0#32, 0x52800022#32, 0x94000000#32, 0xf940afe8#32, 0xb100051f#32,
      0x54000060#32, 0x91026380#32, 0x94000000#32, 0xa954dbf3#32, 0xb4000196#32, 0x91002277#32, 0x14000004#32, 0xf10006d6#32, 0x910062f7#32, 0x540000e0#32, 0xf85f82e1#32, 0xb4ffff81#32,
      0xf94002e0#32, 0x52800022#32, 0x94000000#32, 0x17fffff8#32, 0xf940a3e8#32, 0xb40000c8#32, 0x8b080508#32, 0xaa1303e0#32, 0x52800102#32, 0xd37df101#32, 0x94000000#32, 0x3dc16be0#32,
      0x3dc16fe1#32, 0xb1000f3f#32, 0xb945c3e8#32, 0xad1907e0#32, 0xb90343e8#32, 0x54000d81#32, 0x92800048#32, 0xf9000368#32, 0x14000071#32, 0xf9417ff4#32, 0x911843e8#32, 0xb9463fe9#32,
      0x3cc0c100#32, 0x3cc1c101#32, 0xb9461bf5#32, 0xf9400288#32, 0xf9417bf3#32, 0xb90563e9#32, 0x3d8153e0#32, 0x3d8157e1#32, 0xb4000068#32, 0xaa1303e0#32, 0xd63f0100#32, 0xf9400681#32,
      0xb4000081#32, 0xf9400a82#32, 0xaa1303e0#32, 0x94000000#32, 0xb1000b3f#32, 0x54000221#32, 0xa951a3e0#32, 0x91020382#32, 0xf94087e1#32, 0xf9401108#32, 0xd63f0100#32, 0xf9017be0#32,
      0x911843e8#32, 0xf9017fe1#32, 0xf9400c29#32, 0x910c03e1#32, 0xd63f0120#32, 0xf9430bf9#32, 0xb1000f3f#32, 0x54000101#32, 0x528000c8#32, 0x17ffff17#32, 0x3dc153e0#32, 0x3dc157e1#32,
      0xb94563e8#32, 0x53087eb4#32, 0x17ffff72#32, 0xf9417ff4#32, 0x911843e8#32, 0xb9463fe9#32, 0x3cc0c100#32, 0x3cc1c101#32, 0xb9461bf5#32, 0xf9400288#32, 0xf9417bf3#32, 0xb90593e9#32,
      0x3d815fe0#32, 0x3d8163e1#32, 0xb4000068#32, 0xaa1303e0#32, 0xd63f0100#32, 0xf9400681#32, 0xb4000081#32, 0xf9400a82#32, 0xaa1303e0#32, 0x94000000#32, 0xb1000b3f#32, 0x54000301#32,
      0xf940afe8#32, 0x3dc002c0#32, 0xb94012c9#32, 0xb942b3f5#32, 0xb100051f#32, 0x3d816be0#32, 0xb905b3e9#32, 0x54000060#32, 0x91026380#32, 0x94000000#32, 0xa954d3f3#32, 0xb4000214#32,
      0x91002276#32, 0x14000004#32, 0xf1000694#32, 0x910062d6#32, 0x54000160#32, 0xf85f82c1#32, 0xb4ffff81#32, 0xf94002c0#32, 0x52800022#32, 0x94000000#32, 0x17fffff8#32, 0x3dc15fe0#32,
      0x3dc163e1#32, 0xb94593e8#32, 0x17ffffcf#32, 0xf940a3e8#32, 0xb40000c8#32, 0x8b080508#32, 0xaa1303e0#32, 0x52800102#32, 0xd37df101#32, 0x94000000#32, 0x3dc16be0#32, 0x3dc16fe1#32,
      0x53087eb4#32, 0xb945c3e8#32, 0x92800039#32, 0xad1907e0#32, 0xb90343e8#32, 0xad5907e0#32, 0x33185e95#32, 0xb94343e8#32, 0xf9000379#32, 0xb9000b75#32, 0x3c80c360#32, 0x3c81c361#32,
      0xb9002f68#32, 0x913a83ff#32, 0xa9464ff4#32, 0xa94557f6#32, 0xa9445ff8#32, 0xa94367fa#32, 0xa9426ffc#32, 0xa9417bfd#32, 0x6cc723e9#32, 0xd65f03c0#32
    ].flatMap leBytes32,
    relocs := [
      { offset := 0xc, kind := .call26, target := .sym "_RNvXs4_NtCshlmZ2E5RoO1_5alloc6stringNtB5_6StringNtNtCs2kXltWtc1W_4core5clone5Clone5clone" false, addend := 0 },
      { offset := 0x54, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0x68, kind := .call26, target := .atom rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage16SessionStructureECsc0EQJte0mPO_21libsignal_cli_ratchetAtomId 0, addend := 0 },
      { offset := 0x98, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0xb8, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0x12c, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0x1d4, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0x204, kind := .call26, target := .atom rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage16SessionStructureECsc0EQJte0mPO_21libsignal_cli_ratchetAtomId 0, addend := 0 },
      { offset := 0x234, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0x264, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 } ] }
#derive_code_word_tree decWin2288Atom

@[expose] def decWin1e08Atom : CodeAtom :=
  { id := { unit := "__ratchet_dec_sub", idx := 0x1e08 }, align := 4,
    bytes := [
      0x94000000#32, 0x52800220#32, 0x52800021#32, 0x94000000#32, 0xb4004320#32, 0x90000008#32, 0x91000108#32, 0x52800c89#32, 0x3dc00100#32, 0x90000008#32, 0x39004009#32, 0x52800229#32,
      0x3dc00101#32, 0x395773e8#32, 0xf90277e9#32, 0xd28000c9#32, 0xf2f00009#32, 0x3d800000#32, 0x3d8137e1#32, 0x91004939#32, 0xf90273e0#32, 0x3913c3e8#32, 0x14000019#32, 0x3dc33be0#32,
      0x3dc2dbe1#32, 0x911343e9#32, 0xf945bbe8#32, 0xf9026bf9#32, 0x3d813fe0#32, 0x3c808121#32, 0xf90277e8#32, 0x14000010#32, 0xd28000c8#32, 0xf9402ffb#32, 0x910303fc#32, 0xf2f00008#32,
      0x91004519#32, 0x1400000a#32, 0x3dc18fe0#32, 0x3dc287e1#32, 0xf94513e8#32, 0xf9026bf9#32, 0x3d813fe0#32, 0x3c808261#32, 0xf90277e8#32, 0x913303e0#32, 0x94000000#32, 0xf94307f5#32,
      0xf94303f4#32, 0xb4000515#32, 0x91004296#32, 0x52800277#32, 0x90000018#32, 0x91000318#32, 0x14000006#32, 0x52800022#32, 0x94000000#32, 0xf10006b5#32, 0x9100c2d6#32, 0x540003c0#32,
      0xf85f02c1#32, 0xd2410028#32, 0xf1008d1f#32, 0x9a973108#32, 0xf1006d1f#32, 0x54ffff08#32, 0x10fffee9#32, 0x38686b0a#32, 0x8b0a0929#32, 0xd61f0120#32, 0xf85f82c1#32, 0xb4fffe41#32,
      0xf94002c0#32, 0x17ffffee#32, 0xd1000428#32, 0xb1000d1f#32, 0x54fffda8#32, 0xf85f82c0#32, 0x17ffffe9#32, 0xa940ead3#32, 0xf9400348#32, 0xb4000068#32, 0xaa1303e0#32, 0xd63f0100#32,
      0xf9400741#32, 0xb4fffc81#32, 0xf9400b42#32, 0xaa1303e0#32, 0x17ffffe0#32, 0xf942ffe8#32, 0xb40000c8#32, 0x8b080508#32, 0xaa1403e0#32, 0x52800102#32, 0xd37ced01#32, 0x94000000#32,
      0x911343e9#32, 0xb944efe8#32, 0xb944dbf5#32, 0x3cc0c120#32, 0xb1000b3f#32, 0xb904c3e8#32, 0x3d812fe0#32, 0x54000a41#32
    ].flatMap leBytes32,
    relocs := [
      { offset := 0x0, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false, addend := 0 },
      { offset := 0xc, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, addend := 0 },
      { offset := 0x14, kind := .adrpHi21, target := .atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_43AtomId 0, addend := 0 },
      { offset := 0x18, kind := .addLo12, target := .atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_43AtomId 0, addend := 0 },
      { offset := 0x24, kind := .adrpHi21, target := .atom libsignal_cli_ratchet_cst16_offb0AtomId 0, addend := 0 },
      { offset := 0x30, kind := .ldst128Lo12, target := .atom libsignal_cli_ratchet_cst16_offb0AtomId 0, addend := 0 },
      { offset := 0xb8, kind := .call26, target := .atom rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage16SessionStructureECsc0EQJte0mPO_21libsignal_cli_ratchetAtomId 0, addend := 0 },
      { offset := 0xd0, kind := .adrpHi21, target := .atom libsignal_cli_ratchet_rNvCsc0EQJte0mPO_21libsignal_cli_ratchet14decrypt_signalAtomId 0, addend := 15 },
      { offset := 0xd4, kind := .addLo12, target := .atom libsignal_cli_ratchet_rNvCsc0EQJte0mPO_21libsignal_cli_ratchet14decrypt_signalAtomId 0, addend := 15 },
      { offset := 0xe0, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0x17c, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 } ] }
#derive_code_word_tree decWin1e08Atom

@[expose] def decWin20ecAtom : CodeAtom :=
  { id := { unit := "__ratchet_dec_sub", idx := 0x20ec }, align := 4,
    bytes := [0x3dc12fe0#32, 0xb944c3e8#32, 0x53087eb4#32, 0x3dc13fe1#32, 0x3d816be0#32, 0xb905b3e8#32, 0x3c8e4121#32, 0x14000076#32].flatMap leBytes32,
    relocs := [] }

@[expose] def decWin07e0Atom : CodeAtom :=
  { id := { unit := "__ratchet_dec_sub", idx := 0x07e0 }, align := 4,
    bytes := [0xd28000c8#32, 0x90000001#32, 0x91000021#32, 0xf2f00008#32, 0x911783e0#32, 0x913303e3#32, 0x911843e4#32, 0x528000e2#32, 0xb9061be9#32, 0xf9030be8#32, 0x94000000#32, 0xf94307f3#32, 0xf942ffe8#32, 0xeb08027f#32, 0x54000061#32, 0x9117e3e0#32, 0x94000000#32, 0x52800608#32, 0xf94303e9#32, 0x3dc187e0#32, 0x9b082668#32, 0x3dc18be1#32, 0x3dc18fe2#32, 0x91000669#32, 0xad000500#32, 0x3d800902#32, 0xf90307e9#32, 0x913303e0#32, 0x94000000#32, 0xf940a7f9#32, 0xf940abe8#32, 0x92800013#32, 0xf9030bf3#32, 0xb40075c8#32].flatMap leBytes32,
    relocs := [
      { offset := 0x4, kind := .adrpHi21, target := .atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_40AtomId 0, addend := 0 }, { offset := 0x8, kind := .addLo12, target := .atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_40AtomId 0, addend := 0 },
      { offset := 0x28, kind := .call26, target := .atom rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management23try_decrypt_from_recordNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsE0B1pAtomId 0, addend := 0 },
      { offset := 0x40, kind := .call26, target := .sym "_RNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorE8grow_oneBQ_" false, addend := 0 },
      { offset := 0x70, kind := .call26, target := .atom rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage16SessionStructureECsc0EQJte0mPO_21libsignal_cli_ratchetAtomId 0, addend := 0 } ] }

@[expose] def decWin171cAtom : CodeAtom :=
  { id := { unit := "__ratchet_dec_sub", idx := 0x171c }, align := 4,
    bytes := [0x910303fc#32, 0xf9430be8#32, 0xb100051f#32, 0x54001de0#32, 0xf94313e8#32, 0x3dc187e0#32, 0x911343e9#32, 0x913303e0#32, 0x52802b02#32, 0xf90277e8#32, 0x911843e8#32, 0x91008101#32, 0x3c808120#32, 0x94000000#32, 0x91020380#32, 0x913303e2#32, 0xaa1303e1#32, 0x94000000#32, 0x92800039#32, 0xf9402ffb#32, 0xf9026bf9#32, 0x140001d5#32, 0xd28000c9#32, 0xf9402ffb#32, 0x910303fc#32, 0xf2f00009#32, 0x91004539#32, 0xeb19011f#32, 0x54003980#32, 0x3dc137e0#32, 0x3dc13be1#32, 0x90000001#32, 0x91000021#32, 0x3dc13fe2#32, 0x911783e0#32, 0x913303e3#32, 0x912d83e4#32, 0x528000e2#32, 0x3d82dbe0#32, 0x3d82dfe1#32, 0x3d82e3e2#32, 0x94000000#32, 0xf94307f3#32, 0xf942ffe8#32, 0xeb08027f#32, 0x54000061#32, 0x9117e3e0#32, 0x94000000#32, 0x52800608#32, 0xf94303e1#32, 0x3dc137e0#32, 0x9b080669#32, 0x395773e8#32, 0x3dc13be1#32, 0x3dc13fe2#32, 0x91000662#32, 0x7100091f#32, 0xad000520#32, 0x3d800922#32, 0xf90307e2#32, 0x54ff8200#32].flatMap leBytes32,
    relocs := [
      { offset := 0x34, kind := .call26, target := .sym "memcpy" false, addend := 0 },
      { offset := 0x44, kind := .call26, target := .sym "_RNvMs5_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_13SessionRecord19promote_old_session" false, addend := 0 },
      { offset := 0x7c, kind := .adrpHi21, target := .atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_40AtomId 0, addend := 0 }, { offset := 0x80, kind := .addLo12, target := .atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_40AtomId 0, addend := 0 },
      { offset := 0xa4, kind := .call26, target := .atom rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management23try_decrypt_from_recordNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsE0B1pAtomId 0, addend := 0 },
      { offset := 0xbc, kind := .call26, target := .sym "_RNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorE8grow_oneBQ_" false, addend := 0 } ] }

@[expose] def decWin1ae4Atom : CodeAtom :=
  { id := { unit := "__ratchet_dec_sub", idx := 0x1ae4 }, align := 4,
    bytes := [0xf940afe9#32, 0x90000013#32, 0xf9400268#32, 0xb100053f#32, 0x540001c0#32, 0xf9402ffb#32, 0xb4001128#32, 0x913303e8#32, 0x91026380#32, 0x94000000#32, 0xf94663e8#32, 0xb100051f#32, 0x54000860#32, 0x3dc333e0#32, 0xf9466be8#32, 0x3d8287e0#32, 0xf90513e8#32, 0x1400004c#32, 0xf9402ffb#32, 0xb4000f88#32].flatMap leBytes32,
    relocs := [
      { offset := 0x4, kind := .adrpHi21, target := .sym "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER" false, addend := 0 }, { offset := 0x8, kind := .ldst64Lo12, target := .sym "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER" false, addend := 0 },
      { offset := 0x24, kind := .call26, target := .sym "_RNvMs1_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_12SessionState30sender_ratchet_key_for_logging" false, addend := 0 } ] }

@[expose] def decWin1d20Atom : CodeAtom :=
  { id := { unit := "__ratchet_dec_sub", idx := 0x1d20 }, align := 4, bytes := [0xf9400268#32, 0xb4000728#32].flatMap leBytes32,
    relocs := [{ offset := 0x0, kind := .ldst64Lo12, target := .sym "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER" false, addend := 0 }] }

set_option maxRecDepth 200000 in
theorem decWin2288Atom_ok : checkSubCodeAtom decryptSignalAtom decWin2288Atom 0x2288 = true := by decide
set_option maxRecDepth 200000 in
theorem decWin1e08Atom_ok : checkSubCodeAtom decryptSignalAtom decWin1e08Atom 0x1e08 = true := by decide
set_option maxRecDepth 200000 in
theorem decWin20ecAtom_ok : checkSubCodeAtom decryptSignalAtom decWin20ecAtom 0x20ec = true := by decide
set_option maxRecDepth 200000 in
theorem decWin07e0Atom_ok : checkSubCodeAtom decryptSignalAtom decWin07e0Atom 0x07e0 = true := by decide
set_option maxRecDepth 200000 in
theorem decWin171cAtom_ok : checkSubCodeAtom decryptSignalAtom decWin171cAtom 0x171c = true := by decide
set_option maxRecDepth 200000 in
theorem decWin1ae4Atom_ok : checkSubCodeAtom decryptSignalAtom decWin1ae4Atom 0x1ae4 = true := by decide
set_option maxRecDepth 200000 in
theorem decWin1d20Atom_ok : checkSubCodeAtom decryptSignalAtom decWin1d20Atom 0x1d20 = true := by decide

/-! ## 2. Shared Return Epilogues & Error Cleanups (`0x2288..0x254c`) -/

@[expose] def DecExitPost (rb0 : MachineRegs) (rem : Nat) (Out : SepProp) (pc' : BitVec 64) : SepProp :=
  ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 3856) ∗ Out

@[expose] def DecSpillSlots (spF sretPtr localPtr smPtr : BitVec 64) (msgVer32 : BitVec 32) : SepProp :=
  ptsToUninit spF 0x58 ∗ ptsToU64 (spF + 0x58#64) .full sretPtr ∗
  ptsToUninit (spF + 0x60#64) 0x18 ∗ ptsToU64 (spF + 0x78#64) .full localPtr ∗
  ptsToUninit (spF + 0x80#64) 0x18 ∗ ptsToU64 (spF + 0x98#64) .full smPtr ∗
  ptsToUninit (spF + 0xa0#64) 4 ∗ ptsToU32 (spF + 0xa4#64) .full msgVer32 ∗
  ptsToUninit (spF + 0xa8#64) 0x18

@[expose] def DecSpeVecOwn (block : BitVec 64 → Nat → SepProp) (spF : BitVec 64) : Bool → SepProp
  | false =>
    ptsToU64 (spF + 0x5f8#64) .full 0#64 ∗ ptsToU64 (spF + 0x600#64) .full 8#64 ∗ ptsToU64 (spF + 0x608#64) .full 0#64
  | true =>
    ∃ₛ (cap : Nat) (bufPtr : BitVec 64),
      ⌜1 ≤ cap ∧ cap < 2 ^ 63 ∧ 48 * cap < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat % 8 = 0 ∧ bufPtr.toNat + 48 * cap ≤ 2 ^ 64⌝ ∗
      ptsToU64 (spF + 0x5f8#64) .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (spF + 0x600#64) .full bufPtr ∗
      ptsToU64 (spF + 0x608#64) .full 1#64 ∗ SignalProtocolErrorAnyOwn block bufPtr .full ∗
      ptsToUninit (bufPtr + 48#64) (48 * cap - 48) ∗ block bufPtr (48 * cap)

theorem reaches_forget_decArgWaker {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {pl : LinkPlacement} {P R : SepProp} (spF smPtr remotePtr localPtr sessPtr idPtr : BitVec 64)
    {post : BitVec 64 → SepProp}
    (hperm : P ⊢ (ptsToUninit spF 0xc0 ∗ DecArgSlots spF pl smPtr remotePtr localPtr sessPtr idPtr ∗
      ptsToUninit (spF + 0x140#64) 0x1c0 ∗ DecWakerCtx spF pl ∗ ptsToUninit (spF + 0x318#64) 8) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit spF 0x320 ∗ R) post) : Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_; dsimp only [DecArgSlots, DecWakerCtx]; simp only [sepConj_assoc]
  refine reaches_forget_ptsTo_len (spF + 0xc0#64) 16 rfl (by sep_frame; exact Entails.rfl) (reaches_forget_ptsTo_len (spF + 0xd0#64) 16 rfl (by sep_frame; exact Entails.rfl) ?_)
  refine reaches_forget_ptsTo_len (spF + 0xe0#64) 16 rfl (by sep_frame; exact Entails.rfl) (reaches_forget_ptsTo_len (spF + 0xf0#64) 16 rfl (by sep_frame; exact Entails.rfl) ?_)
  refine reaches_forget_ptsTo_len (spF + 0x100#64) 16 rfl (by sep_frame; exact Entails.rfl) (reaches_forget_ptsTo_len (spF + 0x110#64) 16 rfl (by sep_frame; exact Entails.rfl) ?_)
  refine reaches_forget_ptsTo_len (spF + 0x120#64) 16 rfl (by sep_frame; exact Entails.rfl) (reaches_forget_ptsTo_len (spF + 0x130#64) 16 rfl (by sep_frame; exact Entails.rfl) ?_)
  refine reaches_forget_u64 (spF + 0x300#64) _ (by sep_frame; exact Entails.rfl) (reaches_forget_u64 (spF + 0x308#64) _ (by sep_frame; exact Entails.rfl) ?_)
  refine reaches_forget_u64 (spF + 0x310#64) 0#64 (by sep_frame; exact Entails.rfl) ?_
  have hseg := ptsToUninit_eq_segments (base := spF) [0xc0, 16, 16, 16, 16, 16, 16, 16, 16, 0x1c0, 8, 8, 8, 8] (by decide)
  dsimp only [UninitSegments, listNatSum] at hseg; simp only [Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd] at hseg
  exact Reaches.mono_pre (by sep_rw [Entails.of_eq hseg.symm]; sep_perm) hk

theorem reaches_forget_decSpillSlots {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (spF sretPtr localPtr smPtr : BitVec 64) (msgVer32 : BitVec 32)
    {post : BitVec 64 → SepProp}
    (hperm : P ⊢ DecSpillSlots spF sretPtr localPtr smPtr msgVer32 ∗ R)
    (hk : Reaches onExit pc (ptsToUninit spF 0xc0 ∗ R) post) : Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_; dsimp only [DecSpillSlots]; simp only [sepConj_assoc]
  refine reaches_forget_u64 (spF + 0x58#64) sretPtr (by sep_frame; exact Entails.rfl)
    (reaches_forget_u64 (spF + 0x78#64) localPtr (by sep_frame; exact Entails.rfl)
      (reaches_forget_u64 (spF + 0x98#64) smPtr (by sep_frame; exact Entails.rfl)
        (reaches_forget_ptsTo_len (spF + 0xa4#64) (bs := leBytes32 msgVer32) 4 rfl (by dsimp only [ptsToU32]; sep_frame; exact Entails.rfl) ?_)))
  have hseg := ptsToUninit_eq_segments (base := spF) [0x58, 8, 0x18, 8, 0x18, 8, 4, 4, 0x18] (by decide)
  dsimp only [UninitSegments, listNatSum] at hseg; simp only [Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd] at hseg
  exact Reaches.mono_pre (by sep_rw [Entails.of_eq hseg.symm]; sep_perm) hk

theorem reaches_forget_decClosureEnv {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (spF smPtr remotePtr : BitVec 64) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ DecClosureEnv spF smPtr remotePtr ∗ R)
    (hk : Reaches onExit pc (ptsToUninit (spF + 0x5d0#64) 0x28 ∗ R) post) : Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_; dsimp only [DecClosureEnv]; simp only [sepConj_assoc]
  refine reaches_forget_u64 (spF + 0x5d0#64) remotePtr (by sep_frame; exact Entails.rfl)
    (reaches_forget_u8 (spF + 0x5dc#64) 2#8 (by sep_frame; exact Entails.rfl)
      (reaches_forget_u64 (spF + 0x5e0#64) (spF + 0x5dc#64) (by sep_frame; exact Entails.rfl)
        (reaches_forget_u64 (spF + 0x5e8#64) smPtr (by sep_frame; exact Entails.rfl)
          (reaches_forget_u64 (spF + 0x5f0#64) (spF + 0x5d0#64) (by sep_frame; exact Entails.rfl) ?_))))
  have hseg := ptsToUninit_eq_segments (base := spF + 0x5d0#64) [8, 4, 1, 3, 8, 8, 8] (by decide)
  dsimp only [UninitSegments, listNatSum] at hseg; simp only [Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd] at hseg
  exact Reaches.mono_pre (by sep_rw [Entails.of_eq hseg.symm]; sep_perm) hk

theorem dec_exit_at_252c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {rb0 rb : MachineRegs} {rem : Nat} {Out : SepProp}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliRatchetDecryptLoadedCtx pl)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3856 ≤ rb0.sp.toNat)
    (hsp : rb.sp = rb0.sp - 3856#64) (hsimd : SimdV10To15Eq rb0 rb) :
    Reaches onExit (pl.atomAddr decryptSignalAtom.id + 0x252c#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 3856#64) rem ∗
        ptsToUninit (rb0.sp - 3856#64) 0xea0 ∗ DecSavedRegs ((rb0.sp - 3856#64) + 0xea0#64) rb0 ∗ Out)
      (DecExitPost rb0 rem Out) := by
  let spF := rb0.sp - 3856#64
  have hsave_eq : spF + 0xea0#64 = rb0.sp - 0x70#64 := by dsimp only [spF]; bv_omega
  have hsp_al : (rb0.sp - 0x70#64).toNat % 16 = 0 := by bv_omega
  have _ := hsp0; have _ := hsp_al
  refine reaches_with_decSub decWin2288Atom 0x2288 0x2a4 hpl hctx decWin2288Atom_ok rfl fun hsub _ => ?_
  have _ := hsub
  have hr : rb = { rb with sp := spF } := by cases rb; dsimp only at hsp ⊢; rw [hsp]
  rw [hr, hsave_eq]; dsimp only [DecSavedRegs, spF]; sym_steps 9; sym_bind_regs rbFin
  rw [show rb0.sp - 0x70#64 = (rb0.sp - 3856#64) + 0xea0#64 by bv_omega]
  refine reaches_forget_ptsTo_len ((rb0.sp - 3856#64) + 0xea0#64) 16 rfl (by sep_frame; exact Entails.rfl)
    (reaches_forget_ptsTo_len (((rb0.sp - 3856#64) + 0xea0#64) + 0x10#64) 16 rfl (by sep_frame; exact Entails.rfl)
      (reaches_forget_ptsTo_len (((rb0.sp - 3856#64) + 0xea0#64) + 0x20#64) 16 rfl (by sep_frame; exact Entails.rfl)
        (reaches_forget_ptsTo_len (((rb0.sp - 3856#64) + 0xea0#64) + 0x30#64) 16 rfl (by sep_frame; exact Entails.rfl)
          (reaches_forget_ptsTo_len (((rb0.sp - 3856#64) + 0xea0#64) + 0x40#64) 16 rfl (by sep_frame; exact Entails.rfl)
            (reaches_forget_ptsTo_len (((rb0.sp - 3856#64) + 0xea0#64) + 0x50#64) 16 rfl (by sep_frame; exact Entails.rfl)
              (reaches_forget_ptsTo_len (((rb0.sp - 3856#64) + 0xea0#64) + 0x60#64) 16 rfl (by sep_frame; exact Entails.rfl) ?_))))))
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hseg := ptsToUninit_eq_segments (base := rb0.sp - 3856#64) [0xea0, 16, 16, 16, 16, 16, 16, 16] (by decide)
  dsimp only [UninitSegments, listNatSum] at hseg; simp only [Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd] at hseg
  refine reaches_apply_sub (Entails.of_eq hseg.symm) (by sep_frame; exact Entails.rfl) ?_
  have hfree := stackBelow_free_uninit (sp := rb0.sp) (rem := rem) (frame := 3856) hf_le
  have hcs : CalleeSavedPreserved rb0 rbFin := by
    rcases hsimd with ⟨e10, e11, e12, e13, e14, e15⟩
    exact { x19_eq := by dsimp only [rbFin]; simp, x20_eq := by dsimp only [rbFin]; simp,
            x21_eq := by dsimp only [rbFin]; simp, x22_eq := by dsimp only [rbFin]; simp,
            x23_eq := by dsimp only [rbFin]; simp, x24_eq := by dsimp only [rbFin]; simp,
            x25_eq := by dsimp only [rbFin]; simp, x26_eq := by dsimp only [rbFin]; simp,
            x27_eq := by dsimp only [rbFin]; simp, x28_eq := by dsimp only [rbFin]; simp,
            x29_eq := by dsimp only [rbFin]; simp, sp_eq := by dsimp only [rbFin],
            d8_eq := by dsimp only [rbFin]; simp, d9_eq := by dsimp only [rbFin]; simp,
            d10_eq := e10, d11_eq := e11, d12_eq := e12, d13_eq := e13, d14_eq := e14, d15_eq := e15 }
  clear_value rbFin; simp only [readSlice16_leBytes64_pair, word64_leBytes64_pair_8]
  refine Reaches.mono_pre (Entails.trans (by sep_frame : _ ⊢ (StackBelow (rb0.sp - 3856#64) rem ∗ ptsToUninit (rb0.sp - 3856#64) 3856) ∗ (regsOwn rbFin ∗ Out))
    (sepConj_mono_left _ (Entails.of_eq hfree))) ?_
  refine Reaches.mono_post (fun _ => sepConj_mono_right _ ?_) (Reaches.refl onExit rb0.x30 _)
  exact Entails.trans (by sep_perm : _ ⊢ regsOwn rbFin ∗ StackBelow rb0.sp (rem + 3856) ∗ Out)
    (Entails.trans (pure_sepConj_intro_left hcs Entails.rfl)
      (sepExists_intro (fun r => ⌜CalleeSavedPreserved rb0 r⌝ ∗ regsOwn r ∗ StackBelow rb0.sp (rem + 3856) ∗ Out) rbFin))

set_option maxHeartbeats 400000 in
theorem dec_exit_at_250c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {rb0 rb : MachineRegs} {rem : Nat}
    {sretPtr smPtr remotePtr localPtr sessPtr idPtr : BitVec 64}
    {bs40 : List (BitVec 8)} {Frame Out : SepProp}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliRatchetDecryptLoadedCtx pl)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3856 ≤ rb0.sp.toNat)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_48 : sretPtr.toNat + 48 ≤ 2 ^ 64) (hl40 : bs40.length = 40)
    (hsp : rb.sp = rb0.sp - 3856#64) (hx27 : rb.x27 = sretPtr)
    (hbfi : evalBfiW32 rb.x21 rb.x20 = word32OfBytesLE bs40 0)
    (hsimd : SimdV10To15Eq rb0 rb)
    (hwand : (ptsToU64 sretPtr .full rb.x25 ∗ ptsTo (sretPtr + 8#64) .full bs40) ∗ Frame ⊢ Out) :
    let spF := rb0.sp - 3856#64
    Reaches onExit (pl.atomAddr decryptSignalAtom.id + 0x250c#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 48 ∗
        ptsToUninit spF 0xc0 ∗ DecArgSlots spF pl smPtr remotePtr localPtr sessPtr idPtr ∗
        ptsToUninit (spF + 0x140#64) 0x1c0 ∗ DecWakerCtx spF pl ∗ ptsToUninit (spF + 0x318#64) 8 ∗
        Words36At (spF + 0x320#64) (bs40.drop 4) ∗ ptsToUninit (spF + 0x344#64) 0xb5c ∗
        DecSavedRegs (spF + 0xea0#64) rb0 ∗ Frame)
      (DecExitPost rb0 rem Out) := by
  intro spF; have _ := hsret_al; have _ := hsret_48
  refine reaches_forget_decArgWaker spF smPtr remotePtr localPtr sessPtr idPtr (by sep_frame; exact Entails.rfl) ?_
  have hsret_sp := ptsToUninit_eq_segments (base := sretPtr) [8, 4, 16, 16, 4] (by decide)
  dsimp only [UninitSegments, listNatSum] at hsret_sp; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hsret_sp
  rw [hsret_sp]
  refine reaches_with_decSub decWin2288Atom 0x2288 0x284 hpl hctx decWin2288Atom_ok rfl fun hsub _ => ?_
  have _ := hsub
  have hr : rb = { rb with sp := spF, x27 := sretPtr } := by cases rb; dsimp only at hsp hx27 ⊢; rw [hsp, hx27]
  rw [hr]; dsimp only [Words36At, spF]
  sep_rw [Entails.of_eq (ptsToU128_pair_eq ((rb0.sp - 3856#64) + 0x320#64) (word128OfBytesLE (bs40.drop 4) 0) (word128OfBytesLE ((bs40.drop 4).drop 16) 0))]
  sym_steps 8; exit_dec_sub pl ctx 0x252c#64; sym_bind_regs rb1
  have hsp1 : rb1.sp = rb0.sp - 3856#64 := rfl
  have hs1 : SimdV10To15Eq rb0 rb1 := simdV10To15Eq_upd hsimd
  clear_value rb1
  rw [← ptsToU128_pair_eq ((rb0.sp - 3856#64) + 0x320#64), bfi_step_eq rb.x21 rb.x20, hbfi]
  refine reaches_forget_words36 ((rb0.sp - 3856#64) + 0x320#64) (bs := bs40.drop 4) (by simp [hl40])
    (by dsimp only [Words36At, ptsToU32, ptsToU128]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  have hseg := ptsToUninit_eq_segments (base := rb0.sp - 3856#64) [0x320, 36, 0xb5c] (by decide)
  dsimp only [UninitSegments, listNatSum] at hseg; simp only [Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd] at hseg
  refine reaches_apply_sub (Entails.of_eq hseg.symm) (by sep_frame; exact Entails.rfl) ?_
  have hsret_pack : (ptsToU64 sretPtr .full rb.x25 ∗ ptsToU32 (sretPtr + 8#64) .full (word32OfBytesLE bs40 0) ∗
      Words36At (sretPtr + 12#64) (bs40.drop 4)) ⊢ ptsToU64 sretPtr .full rb.x25 ∗ ptsTo (sretPtr + 8#64) .full bs40 := by
    have h40 := (ptsTo_40_eq_u32_words36 (sretPtr + 8#64) hl40).symm
    rw [show (sretPtr + 8#64) + 4#64 = sretPtr + 12#64 by bv_omega] at h40
    rw [h40]; exact Entails.rfl
  dsimp only [Words36At] at hsret_pack
  refine reaches_apply_sub (Entails.trans (sepConj_mono_left Frame hsret_pack) hwand)
    (by dsimp only [ptsToU64, ptsToU32, ptsToU128]; simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]; sep_frame; exact Entails.rfl) ?_
  exact Reaches.mono_pre (by sep_perm) (dec_exit_at_252c (rb := rb1) hpl hctx hsp0 hf_le hsp1 hs1)

theorem dec_exit_at_2344 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {rb0 rb : MachineRegs} {rem : Nat}
    {sretPtr smPtr remotePtr localPtr sessPtr idPtr : BitVec 64}
    {bs40 : List (BitVec 8)} {Frame Out : SepProp}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliRatchetDecryptLoadedCtx pl)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3856 ≤ rb0.sp.toNat)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_48 : sretPtr.toNat + 48 ≤ 2 ^ 64) (hl40 : bs40.length = 40)
    (hsp : rb.sp = rb0.sp - 3856#64) (hx27 : rb.x27 = sretPtr) (hne3 : rb.x25 ≠ (-3#64 : BitVec 64))
    (hbfi : evalBfiW32 rb.x21 rb.x20 = word32OfBytesLE bs40 0)
    (hsimd : SimdV10To15Eq rb0 rb)
    (hwand : (ptsToU64 sretPtr .full rb.x25 ∗ ptsTo (sretPtr + 8#64) .full bs40) ∗ Frame ⊢ Out) :
    let spF := rb0.sp - 3856#64
    Reaches onExit (pl.atomAddr decryptSignalAtom.id + 0x2344#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 48 ∗
        ptsToUninit spF 0xc0 ∗ DecArgSlots spF pl smPtr remotePtr localPtr sessPtr idPtr ∗
        ptsToUninit (spF + 0x140#64) 0x1c0 ∗ DecWakerCtx spF pl ∗ ptsToUninit (spF + 0x318#64) 8 ∗
        ptsToUninit (spF + 0x320#64) 0x280 ∗ Words36At (spF + 0x5a0#64) (bs40.drop 4) ∗
        ptsToUninit (spF + 0x5c4#64) 0x8dc ∗ DecSavedRegs (spF + 0xea0#64) rb0 ∗ Frame)
      (DecExitPost rb0 rem Out) := by
  intro spF
  have h320_sp := ptsToUninit_eq_segments (base := spF + 0x320#64) [32, 4, 0x25c] (by decide)
  dsimp only [UninitSegments, listNatSum] at h320_sp; simp only [BitVec.add_assoc, BitVec.reduceAdd] at h320_sp
  rw [h320_sp]
  refine reaches_with_decSub decWin2288Atom 0x2288 0x0bc hpl hctx decWin2288Atom_ok rfl fun hsub _ => ?_
  have _ := hsub
  have hr : rb = { rb with sp := spF, x27 := sretPtr } := by cases rb; dsimp only at hsp hx27 ⊢; rw [hsp, hx27]
  rw [hr]; dsimp only [Words36At, spF]; sym_steps 6; sym_branch hbr3
  · exit_dec_sub pl ctx 0x250c#64; sym_bind_regs rb1
    rw [← ptsToU128_pair_eq ((rb0.sp - 3856#64) + 0x320#64)]
    refine reaches_forget_words36 ((rb0.sp - 3856#64) + 0x5a0#64) (bs := bs40.drop 4) (by simp [hl40])
      (by dsimp only [Words36At, ptsToU32, ptsToU128]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    have hseg := ptsToUninit_eq_segments (base := (rb0.sp - 3856#64) + 0x344#64) [0x25c, 36, 0x8dc] (by decide)
    dsimp only [UninitSegments, listNatSum] at hseg; simp only [Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd] at hseg
    refine reaches_apply_sub (Entails.of_eq hseg.symm) (by sep_frame; exact Entails.rfl) ?_
    exact Reaches.mono_pre (by dsimp only [Words36At, ptsToU32, ptsToU128]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm)
      (dec_exit_at_250c (rb := rb1) (smPtr := smPtr) (remotePtr := remotePtr) (localPtr := localPtr) (sessPtr := sessPtr) (idPtr := idPtr)
        hpl hctx hsp0 hf_le hsret_al hsret_48 hl40 rfl rfl hbfi (simdV10To15Eq_upd hsimd) hwand)
  · exfalso; apply hne3; have heq : rb.x25 + 3#64 = 0#64 := by simpa using hbr3
    bv_omega

set_option maxHeartbeats 400000 in
theorem dec_drop_record_err_at_22e0 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {rb0 rb : MachineRegs} {rem pa sa : Nat}
    {sretPtr smPtr remotePtr localPtr sessPtr idPtr : BitVec 64}
    {curr : Option ProtoSessionData} {bs40 : List (BitVec 8)} {Frame Out : SepProp}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliRatchetDecryptLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3856 ≤ rb0.sp.toNat) (hrem : 96 + m.freeStackNeed ≤ rem)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_48 : sretPtr.toNat + 48 ≤ 2 ^ 64) (hl40 : bs40.length = 40)
    (hsp : rb.sp = rb0.sp - 3856#64) (hx27 : rb.x27 = sretPtr) (hx28 : rb.x28 = (rb0.sp - 3856#64) + 0xc0#64)
    (hne3 : rb.x25 ≠ (-3#64 : BitVec 64))
    (hbfi : evalBfiW32 rb.x21 rb.x20 = word32OfBytesLE bs40 0)
    (hsimd : SimdV10To15Eq rb0 rb)
    (hwand : (ptsToU64 sretPtr .full rb.x25 ∗ ptsTo (sretPtr + 8#64) .full bs40) ∗ m.Heap pa sa ∗ Frame ⊢ Out) :
    let spF := rb0.sp - 3856#64
    Reaches onExit (pl.atomAddr decryptSignalAtom.id + 0x22e0#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 48 ∗
        ptsToUninit spF 0xc0 ∗ DecArgSlots spF pl smPtr remotePtr localPtr sessPtr idPtr ∗
        RustVecVecU8Own m.Block (spF + 0x140#64) .full [] ∗
        OptSessionStructureOwn m.Block (spF + 0x158#64) .full curr ∗
        ptsToUninit (spF + 0x2b0#64) 0x50 ∗ DecWakerCtx spF pl ∗ ptsToUninit (spF + 0x318#64) 8 ∗
        ptsToUninit (spF + 0x320#64) 0x280 ∗ Words36At (spF + 0x5a0#64) (bs40.drop 4) ∗
        ptsToUninit (spF + 0x5c4#64) 0x8dc ∗ DecSavedRegs (spF + 0xea0#64) rb0 ∗ m.Heap pa sa ∗ Frame)
      (DecExitPost rb0 rem Out) := by
  intro spF; have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have _ := hspF_al; have _ := hrem
  have hstep_prev : ∀ r1 : MachineRegs, r1.sp = spF → r1.x27 = sretPtr → r1.x25 = rb.x25 →
      r1.x21 = rb.x21 → r1.x20 = rb.x20 → SimdV10To15Eq rb0 r1 →
      Reaches onExit (pl.atomAddr decryptSignalAtom.id + 0x22f4#64)
        (ctx ∗ regsOwn r1 ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 48 ∗
          ptsToUninit spF 0xc0 ∗ DecArgSlots spF pl smPtr remotePtr localPtr sessPtr idPtr ∗
          RustVecVecU8Own m.Block (spF + 0x140#64) .full [] ∗
          ptsToUninit (spF + 0x158#64) 344 ∗ ptsToUninit (spF + 0x2b0#64) 0x50 ∗
          DecWakerCtx spF pl ∗ ptsToUninit (spF + 0x318#64) 8 ∗
          ptsToUninit (spF + 0x320#64) 0x280 ∗ Words36At (spF + 0x5a0#64) (bs40.drop 4) ∗
          ptsToUninit (spF + 0x5c4#64) 0x8dc ∗ DecSavedRegs (spF + 0xea0#64) rb0 ∗ m.Heap pa sa ∗ Frame)
        (DecExitPost rb0 rem Out) := by
    intro r1 s_sp s_27 s_25 s_21 s_20 hs1
    dsimp only [RustVecVecU8Own, RustVecU8SliceOwn]; sym_open_inv as ⟨prevCap, prevBuf, _, _, hpv63, hpv24, hpvNe, _, _⟩
    simp only [List.length_nil, Nat.sub_zero, Nat.mul_zero, BitVec.add_zero]
    rw [show (spF + 0x140#64) + 16#64 = (spF + 0x140#64) + 8#64 + 8#64 by bv_omega]
    sep_rw [Entails.of_eq (ptsToU64_pair_eq ((spF + 0x140#64) + 8#64) prevBuf 0#64)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    refine reaches_with_decSub decWin2288Atom 0x2288 0x06c hpl hctx decWin2288Atom_ok rfl fun hsub hven => ?_
    have _ := hsub; have _ := hven decWin2288Atom.id 0xb8
    have hr1 : r1 = { r1 with sp := spF, x27 := sretPtr, x25 := rb.x25, x21 := rb.x21, x20 := rb.x20 } := by
      cases r1; dsimp only at s_sp s_27 s_25 s_21 s_20 ⊢; rw [s_sp, s_27, s_25, s_21, s_20]
    rw [hr1]; sym_steps 3; sym_branch hpv0
    · exit_dec_sub pl ctx 0x2344#64; sym_bind_regs r2
      have hc0 : prevCap = 0 := (ofNat64_eq_zero_iff (n := prevCap) (by omega)).mp hpv0
      subst hc0; simp only [↓reduceIte]
      rw [← ptsToU64_pair_eq (spF + 0x148#64)]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
      refine reaches_forget_vecHdr24 (spF + 0x140#64) _ _ _ (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      have hseg := ptsToUninit_eq_segments (base := spF + 0x140#64) [24, 344, 0x50] (by decide)
      dsimp only [UninitSegments, listNatSum] at hseg; simp only [Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd] at hseg
      refine reaches_apply_sub (Entails.of_eq hseg.symm) (by sep_frame; exact Entails.rfl) ?_
      exact Reaches.mono_pre (by dsimp only [spF]; sep_perm)
        (dec_exit_at_2344 (rb := r2) (smPtr := smPtr) (remotePtr := remotePtr) (localPtr := localPtr) (sessPtr := sessPtr) (idPtr := idPtr) (Frame := m.Heap pa sa ∗ Frame)
          hpl hctx hsp0 hf_le hsret_al hsret_48 hl40 rfl rfl hne3 hbfi (simdV10To15Eq_upd hs1) (by simpa only [sepConj_assoc] using hwand))
    · have hc_ne : prevCap ≠ 0 := fun h0 => by subst h0; simp at hpv0
      simp only [hc_ne, ↓reduceIte, emp_sepConj]; have _ := hpvNe
      have hmul24 : ((BitVec.ofNat 64 prevCap + (BitVec.ofNat 64 prevCap <<< 1)) <<< 3) = BitVec.ofNat 64 (24 * prevCap) := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_shiftLeft, ofNat64_toNat (n := prevCap) (by omega), ofNat64_toNat (n := 24 * prevCap) (by omega)]; omega
      sym_steps 4; rw [hmul24]
      sym_call (liftDecSymOk decWin2288Atom 0x2288 (dealloc_no_refund_in_hrm_ctx m prevBuf (24 * prevCap) pa sa hpl hrt hm))
      have hs2 := simdV10To15Eq_step hs1 ‹CalleeSavedPreserved _ _›; exit_dec_sub pl ctx 0x2344#64; sym_bind_regs r2
      rw [← ptsToU64_pair_eq (spF + 0x148#64)]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
      refine reaches_forget_vecHdr24 (spF + 0x140#64) _ _ _ (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      have hseg := ptsToUninit_eq_segments (base := spF + 0x140#64) [24, 344, 0x50] (by decide)
      dsimp only [UninitSegments, listNatSum] at hseg; simp only [Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd] at hseg
      refine reaches_apply_sub (Entails.of_eq hseg.symm) (by sep_frame; exact Entails.rfl) ?_
      exact Reaches.mono_pre (by dsimp only [spF]; sep_perm)
        (dec_exit_at_2344 (rb := r2) (smPtr := smPtr) (remotePtr := remotePtr) (localPtr := localPtr) (sessPtr := sessPtr) (idPtr := idPtr) (Frame := m.Heap pa sa ∗ Frame)
          hpl hctx hsp0 hf_le hsret_al hsret_48 hl40 rfl rfl hne3 hbfi (simdV10To15Eq_upd hs2) (by simpa only [sepConj_assoc] using hwand))
  have hr0 : rb = { rb with sp := spF, x27 := sretPtr, x28 := spF + 0xc0#64 } := by
    cases rb; dsimp only at hsp hx27 hx28 ⊢; rw [hsp, hx27, hx28]
  cases curr with
  | none =>
    dsimp only [OptSessionStructureOwn]; sym_open_inv as ⟨tail336, _, htail336⟩
    refine reaches_with_decSub decWin2288Atom 0x2288 0x058 hpl hctx decWin2288Atom_ok rfl fun hsub _ => ?_
    have _ := hsub; rw [hr0]; sym_steps 2; sym_branch hcmn
    exit_dec_sub pl ctx 0x22f4#64; sym_bind_regs r1
    refine reaches_forget_u64 (spF + 0x158#64) vecNoneNicheWord (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo_len ((spF + 0x158#64) + 8#64) (bs := tail336) 336 htail336 (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x158#64) 8 336 (by decide) (by sep_frame; exact Entails.rfl) ?_
    exact Reaches.mono_pre (by simp only [Nat.reduceAdd]; sep_perm) (hstep_prev r1 rfl rfl rfl rfl rfl (simdV10To15Eq_upd hsimd))
  | some sdCur =>
    dsimp only [OptSessionStructureOwn]
    sep_rw [sessionStructure_peek_cap (block := m.Block) (spF + 0x158#64) sdCur]; sym_open_inv as ⟨ssCap, ssRest, hss63⟩
    refine reaches_with_decSub decWin2288Atom 0x2288 0x058 hpl hctx decWin2288Atom_ok rfl fun hsub hven => ?_
    have _ := hsub; have _ := hven decWin2288Atom.id 0x68; rw [hr0]; sym_steps 2; sym_branch hcmn
    · exact False.elim (ss_cap_ne_neg1 hss63 (beq_iff_eq.mp hcmn))
    · sep_rw [sepImp_mp_swap (ptsToU64 (spF + 0x158#64) .full (BitVec.ofNat 64 ssCap) ∗ ssRest) (SessionStructureOwn m.Block (spF + 0x158#64) .full sdCur)]
      sym_steps 1; rw [show spF + BitVec.ofNat 64 (192 + 152) = spF + 0x158#64 by bv_omega]
      sym_call (liftDecAtomOk decWin2288Atom 0x2288 (drop_glue_session_structure_rd_ok m (spF + 0x158#64) sdCur pa sa hpl hctx hrt hm))
      have hs1 := simdV10To15Eq_step hsimd ‹CalleeSavedPreserved _ _›
      exit_dec_sub pl ctx 0x22f4#64; sym_bind_regs r1
      exact Reaches.mono_pre (by sep_perm) (hstep_prev r1 rfl rfl rfl rfl rfl (simdV10To15Eq_upd hs1))

theorem dec_drop_pt_and_record_err_at_22cc {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {rb0 rb : MachineRegs} {rem pa sa : Nat}
    {sretPtr smPtr remotePtr localPtr sessPtr idPtr : BitVec 64}
    {pt : List (BitVec 8)} {curr : Option ProtoSessionData} {bs40 : List (BitVec 8)} {Frame Out : SepProp}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliRatchetDecryptLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3856 ≤ rb0.sp.toNat) (hrem : 96 + m.freeStackNeed ≤ rem)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_48 : sretPtr.toNat + 48 ≤ 2 ^ 64) (hl40 : bs40.length = 40)
    (hsp : rb.sp = rb0.sp - 3856#64) (hx27 : rb.x27 = sretPtr) (hx28 : rb.x28 = (rb0.sp - 3856#64) + 0xc0#64)
    (hne3 : rb.x25 ≠ (-3#64 : BitVec 64))
    (hbfi : evalBfiW32 rb.x21 rb.x20 = word32OfBytesLE bs40 0)
    (hsimd : SimdV10To15Eq rb0 rb)
    (hwand : (ptsToU64 sretPtr .full rb.x25 ∗ ptsTo (sretPtr + 8#64) .full bs40) ∗ m.Heap pa sa ∗ Frame ⊢ Out) :
    let spF := rb0.sp - 3856#64
    Reaches onExit (pl.atomAddr decryptSignalAtom.id + 0x22cc#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 48 ∗
        ptsToUninit spF 0xc0 ∗ DecArgSlots spF pl smPtr remotePtr localPtr sessPtr idPtr ∗
        RustVecVecU8Own m.Block (spF + 0x140#64) .full [] ∗
        OptSessionStructureOwn m.Block (spF + 0x158#64) .full curr ∗
        RustVecU8Own m.Block (spF + 0x2b0#64) .full pt ∗
        ptsToUninit (spF + 0x2c8#64) 0x38 ∗ DecWakerCtx spF pl ∗ ptsToUninit (spF + 0x318#64) 8 ∗
        ptsToUninit (spF + 0x320#64) 0x280 ∗ Words36At (spF + 0x5a0#64) (bs40.drop 4) ∗
        ptsToUninit (spF + 0x5c4#64) 0x8dc ∗ DecSavedRegs (spF + 0xea0#64) rb0 ∗ m.Heap pa sa ∗ Frame)
      (DecExitPost rb0 rem Out) := by
  intro spF; have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have _ := hspF_al; have _ := hrem
  dsimp only [RustVecU8Own]; sym_open_inv as ⟨ptCap, ptBuf, _, hptLe, hpt63, hptNe, _⟩
  refine reaches_with_decSub decWin2288Atom 0x2288 0x044 hpl hctx decWin2288Atom_ok rfl fun hsub hven => ?_
  have _ := hsub; have _ := hven decWin2288Atom.id 0x54
  have hr : rb = { rb with sp := spF, x27 := sretPtr, x28 := spF + 0xc0#64 } := by
    cases rb; dsimp only at hsp hx27 hx28 ⊢; rw [hsp, hx27, hx28]
  rw [hr]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sym_steps 2; sym_branch hpt0
  · exit_dec_sub pl ctx 0x22e0#64; sym_bind_regs r1
    have hc0 : ptCap = 0 := (ofNat64_eq_zero_iff (n := ptCap) (by omega)).mp hpt0
    subst hc0; simp only [↓reduceIte]
    refine reaches_forget_vecHdr24 (spF + 0x2b0#64) _ _ _ (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x2b0#64) 24 0x38 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    exact Reaches.mono_pre (by simp only [Nat.reduceAdd]; sep_perm)
      (dec_drop_record_err_at_22e0 (rb := r1) (smPtr := smPtr) (remotePtr := remotePtr) (localPtr := localPtr) (sessPtr := sessPtr) (idPtr := idPtr) (curr := curr)
        hpl hctx hrt hm hsp0 hf_le hrem hsret_al hsret_48 hl40 rfl rfl rfl hne3 hbfi (simdV10To15Eq_upd hsimd) hwand)
  · have hc_ne : ptCap ≠ 0 := fun h0 => by subst h0; simp at hpt0
    simp only [hc_ne, ↓reduceIte]; have _ := hptNe
    refine reaches_forget_vec_data ptBuf ptCap pt hptLe (by omega) (by sep_frame; exact Entails.rfl) ?_
    sym_steps 2
    sym_call (liftDecSymOk decWin2288Atom 0x2288 (dealloc_no_refund_in_hrm_ctx m ptBuf ptCap pa sa hpl hrt hm))
    have hs1 := simdV10To15Eq_step hsimd ‹CalleeSavedPreserved _ _›
    exit_dec_sub pl ctx 0x22e0#64; sym_bind_regs r1
    refine reaches_forget_vecHdr24 (spF + 0x2b0#64) _ _ _ (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x2b0#64) 24 0x38 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    exact Reaches.mono_pre (by simp only [Nat.reduceAdd]; sep_perm)
      (dec_drop_record_err_at_22e0 (rb := r1) (smPtr := smPtr) (remotePtr := remotePtr) (localPtr := localPtr) (sessPtr := sessPtr) (idPtr := idPtr) (curr := curr)
        hpl hctx hrt hm hsp0 hf_le hrem hsret_al hsret_48 hl40 rfl rfl rfl hne3 hbfi (simdV10To15Eq_upd hs1) hwand)

set_option maxHeartbeats 400000 in
theorem dec_untrusted_err_at_2288 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {rb0 rb : MachineRegs} {rem pa sa : Nat}
    {sretPtr smPtr remotePtr localPtr sessPtr idPtr : BitVec 64} {dqR : Dfrac}
    {rName : List (BitVec 8)} {rDev : BitVec 8}
    {pt : List (BitVec 8)} {curr : Option ProtoSessionData} {Frame Out : SepProp}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliRatchetDecryptLoadedCtx pl)
    (hrt_mod : RuntimeSatisfiesModule pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3856 ≤ rb0.sp.toNat)
    (hrem : 96 + m.mallocStackNeed + m.freeStackNeed ≤ rem)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hrem_ne : remotePtr ≠ 0#64) (hrem_al : remotePtr.toNat % 8 = 0) (hrName_le : rName.length ≤ 8180)
    (hpa : mallocPhysCost rName.length ≤ pa) (hsa : mallocSlotsCost rName.length ≤ sa)
    (hsp : rb.sp = rb0.sp - 3856#64) (hx27 : rb.x27 = sretPtr) (hx28 : rb.x28 = (rb0.sp - 3856#64) + 0xc0#64)
    (hsimd : SimdV10To15Eq rb0 rb)
    (hwand : ∀ pa' sa', pa - mallocPhysCost rName.length ≤ pa' → sa - mallocSlotsCost rName.length ≤ sa' →
      PollReadyVecResultOwn m.Block sretPtr none ∗ CliAddressRef m.Block remotePtr dqR rName rDev ∗ m.Heap pa' sa' ∗ Frame ⊢ Out) :
    let spF := rb0.sp - 3856#64
    Reaches onExit (pl.atomAddr decryptSignalAtom.id + 0x2288#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 48 ∗
        ptsToUninit spF 0xc0 ∗ DecArgSlots spF pl smPtr remotePtr localPtr sessPtr idPtr ∗
        RustVecVecU8Own m.Block (spF + 0x140#64) .full [] ∗ OptSessionStructureOwn m.Block (spF + 0x158#64) .full curr ∗
        RustVecU8Own m.Block (spF + 0x2b0#64) .full pt ∗ ptsToUninit (spF + 0x2c8#64) 0x38 ∗
        DecWakerCtx spF pl ∗ ptsToUninit (spF + 0x318#64) 8 ∗ ptsToUninit (spF + 0x320#64) 0xb80 ∗
        DecSavedRegs (spF + 0xea0#64) rb0 ∗ CliAddressRef m.Block remotePtr dqR rName rDev ∗ m.Heap pa sa ∗ Frame)
      (DecExitPost rb0 rem Out) := by
  intro spF; have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have hs610_ne : spF + 0x610#64 ≠ 0#64 := by dsimp only [spF]; bv_omega
  have hs610_al : (spF + 0x610#64).toNat % 8 = 0 := by dsimp only [spF]; bv_omega
  have hs610_24 : (spF + 0x610#64).toNat + 24 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hsret8_24 : (sretPtr + 8#64).toNat + (8 + 16) ≤ 2 ^ 64 := by bv_omega
  have hrName_max : rName.length ≤ MAX_MALLOC_REQ := by dsimp only [MAX_MALLOC_REQ]; omega
  have _ := hspF_al; have _ := hrem
  have h320_sp := ptsToUninit_eq_segments (base := spF + 0x320#64) [0x280, 16, 12, 8, 0x4c, 24, 1, 7, 0x870] (by decide)
  dsimp only [UninitSegments, listNatSum] at h320_sp; simp only [BitVec.add_assoc, BitVec.reduceAdd] at h320_sp
  rw [h320_sp]; dsimp only [CliAddressRef]; sym_open_inv as ⟨hrem_32⟩
  refine reaches_materialize_uninit (spF + 0x629#64) 7 (by sep_frame; exact Entails.rfl) fun pad7 hpad7 =>
    reaches_materialize_uninit (spF + 0x5bc#64) 8 (by sep_frame; exact Entails.rfl) fun pad8 hpad8 => ?_
  refine reaches_with_decSub decWin2288Atom 0x2288 0x000 hpl hctx decWin2288Atom_ok rfl fun hsub hven => ?_
  have _ := hsub; have _ := hven decWin2288Atom.id 0x0c
  have hr : rb = { rb with sp := spF, x27 := sretPtr, x28 := spF + 0xc0#64 } := by cases rb; dsimp only at hsp hx27 hx28 ⊢; rw [hsp, hx27, hx28]
  rw [hr]; dsimp only [DecArgSlots]
  rw [← ptsToU64_pair_eq (spF + 0x100#64)]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sym_steps 3
  sym_call (liftDecSymOk decWin2288Atom 0x2288 (string_clone_vec_ok m remotePtr (spF + 0x610#64) dqR rName pa sa hrt_mod hrt hm))
  have hs1 := simdV10To15Eq_step hsimd ‹CalleeSavedPreserved _ _›; sym_open_inv as ⟨pa1, sa1, hpa1, hsa1⟩
  sep_rw [relocAt_of_relocHead (relocHead_vecU8 m.Block rName) (by decide) (spF + 0x610#64) (sretPtr + 8#64) hsret8_24]; sym_open_inv as ⟨bsVec24, hlVec24⟩
  have hv1 : ptsTo (spF + 0x610#64) .full bsVec24 = (ptsToU32 (spF + 0x610#64) .full (word32OfBytesLE bsVec24 0) ∗
      ptsToU128 (spF + 0x614#64) .full (word128OfBytesLE (bsVec24.drop 4) 0) ∗ ptsTo (spF + 0x624#64) .full (bsVec24.drop 20)) := by
    rw [split_ptsTo_word32 (spF + 0x610#64) (n := 20) hlVec24, split_ptsTo_word128 ((spF + 0x610#64) + 4#64) (n := 4) (by simp [hlVec24])]
    simp only [List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd]
  rw [hv1]; sym_steps 6; have htr_dev : (BitVec.zeroExtend 64 rDev).truncate 8 = rDev := by bv_omega
  have hv2 : (ptsToU128 (spF + 0x614#64) .full (word128OfBytesLE (bsVec24.drop 4) 0) ∗ ptsTo (spF + 0x624#64) .full (bsVec24.drop 20) ∗
      ptsToU8 (spF + 0x628#64) .full ((BitVec.zeroExtend 64 rDev).truncate 8) ∗ ptsTo (spF + 0x629#64) .full pad7) =
      (ptsTo (spF + 0x614#64) .full ((bsVec24.drop 4).take 12) ∗ ptsToU128 (spF + 0x620#64) .full (word128OfBytesLE (bsVec24.drop 16 ++ (rDev :: pad7)) 0)) := by
    dsimp only [ptsToU8]; rw [htr_dev]
    have hp1 : (ptsTo (spF + 0x628#64) .full [rDev] ∗ ptsTo (spF + 0x629#64) .full pad7) = ptsTo (spF + 0x628#64) .full (rDev :: pad7) := by
      have ha := (ptsTo_append (addr := spF + 0x628#64) (dq := .full) (bs1 := [rDev]) (bs2 := pad7) (by simp [hpad7])).symm
      simpa only [List.singleton_append, List.length_singleton, BitVec.add_assoc, BitVec.reduceAdd] using ha
    have hp2 : (ptsToU128 (spF + 0x614#64) .full (word128OfBytesLE (bsVec24.drop 4) 0) ∗ ptsTo (spF + 0x624#64) .full (bsVec24.drop 20)) =
        ptsTo (spF + 0x614#64) .full (bsVec24.drop 4) := by
      have hs := split_ptsTo_word128 (spF + 0x614#64) (bs := bsVec24.drop 4) (n := 4) (by simp [hlVec24])
      simpa only [List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd] using hs.symm
    have hp3 : (ptsTo (spF + 0x614#64) .full (bsVec24.drop 4) ∗ ptsTo (spF + 0x628#64) .full (rDev :: pad7)) =
        ptsTo (spF + 0x614#64) .full (bsVec24.drop 4 ++ (rDev :: pad7)) := by
      have ha := (ptsTo_append (addr := spF + 0x614#64) (dq := .full) (bs1 := bsVec24.drop 4) (bs2 := rDev :: pad7) (by simp [hlVec24, hpad7])).symm
      rw [show BitVec.ofNat 64 (bsVec24.drop 4).length = 20#64 by simp [hlVec24]] at ha
      simpa only [BitVec.add_assoc, BitVec.reduceAdd] using ha
    rw [hp1, ← sepConj_assoc, hp2, hp3]
    have hsplit28 : bsVec24.drop 4 ++ (rDev :: pad7) = (bsVec24.drop 4).take 12 ++ (bsVec24.drop 16 ++ (rDev :: pad7)) := by
      conv_lhs => rw [← List.take_append_drop 12 (bsVec24.drop 4)]
      simp only [List.append_assoc, List.drop_drop, Nat.reduceAdd]
    rw [hsplit28, ptsTo_append (by simp [hlVec24, hpad7]), show BitVec.ofNat 64 ((bsVec24.drop 4).take 12).length = 12#64 by simp [hlVec24]]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    rw [split_ptsTo_word128 (spF + 0x620#64) (n := 0) (by simp [hlVec24, hpad7]),
        show (bsVec24.drop 16 ++ (rDev :: pad7)).drop 16 = [] by simp [hlVec24, hpad7], AtomSep.ptsTo_nil, sepConj_emp]
  refine reaches_apply_sub (Entails.of_eq hv2) (by dsimp only [ptsToU8, ptsToU128]; sep_frame; exact Entails.rfl) ?_
  sym_steps 3
  have h5a0_split : ptsTo (spF + 0x5a0#64) .full (leBytes128 (word128OfBytesLE (bsVec24.drop 4) 0)) =
      (ptsTo (spF + 0x5a0#64) .full ((bsVec24.drop 4).take 12) ∗ ptsTo (spF + 0x5ac#64) .full (((bsVec24.drop 4).take 16).drop 12)) := by
    have h16 : leBytes128 (word128OfBytesLE (bsVec24.drop 4) 0) = (bsVec24.drop 4).take 16 := by
      rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by simp [hlVec24]), List.drop_zero]
    have h16_sp : (bsVec24.drop 4).take 16 = (bsVec24.drop 4).take 12 ++ (((bsVec24.drop 4).take 16).drop 12) := by
      conv_lhs => rw [← List.take_append_drop 12 ((bsVec24.drop 4).take 16), List.take_take]
      rfl
    conv_lhs => rw [h16, h16_sp, ptsTo_append (by simp [hlVec24])]
    rw [show (spF + 0x5a0#64) + BitVec.ofNat 64 ((bsVec24.drop 4).take 12).length = spF + 0x5ac#64 by
          rw [show ((bsVec24.drop 4).take 12).length = 12 by simp [hlVec24]]; bv_omega]
  rw [h5a0_split]
  refine reaches_forget_ptsTo_len (spF + 0x5ac#64) (bs := ((bsVec24.drop 4).take 16).drop 12) 4 (by simp [hlVec24]) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x5ac#64) 4 12 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  sym_steps 4; exit_dec_sub pl ctx 0x22cc#64; sym_bind_regs r1
  rw [show spF + 264#64 = (spF + 0x100#64) + 8#64 by bv_omega]
  sep_rw [Entails.of_eq (ptsToU64_pair_eq (spF + 0x100#64) smPtr remotePtr)]
  let bs40 := bsVec24 ++ (rDev :: pad7 ++ pad8)
  have hl40 : bs40.length = 40 := by simp [bs40, hlVec24, hpad7, hpad8]
  have hw0_32 : word32OfBytesLE bs40 0 = word32OfBytesLE bsVec24 0 := by
    have hle : leBytes32 (word32OfBytesLE bs40 0) = leBytes32 (word32OfBytesLE bsVec24 0) := by
      rw [AtomSep.Pure.leBytes32_word32OfBytesLE (by simp [hl40]), AtomSep.Pure.leBytes32_word32OfBytesLE (by simp [hlVec24])]
      simp [bs40, List.take_append_of_le_length (by simp [hlVec24] : 4 ≤ bsVec24.length)]
    simpa [AtomSep.Pure.word32OfBytesLE_leBytes32] using congrArg (fun l => word32OfBytesLE l 0) hle
  have h5a0_pack : (ptsTo (spF + 0x5a0#64) .full ((bsVec24.drop 4).take 12) ∗
      ptsToU128 (spF + 0x5ac#64) .full (word128OfBytesLE (bsVec24.drop 16 ++ (rDev :: pad7)) 0) ∗
      ptsTo (spF + 0x5bc#64) .full pad8) = Words36At (spF + 0x5a0#64) (bs40.drop 4) := by
    have hq1 : ptsToU128 (spF + 0x5ac#64) .full (word128OfBytesLE (bsVec24.drop 16 ++ (rDev :: pad7)) 0) =
        ptsTo (spF + 0x5ac#64) .full (bsVec24.drop 16 ++ (rDev :: pad7)) := by
      dsimp only [ptsToU128]; rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by simp [hlVec24, hpad7]),
        List.drop_zero, List.take_of_length_le (by simp [hlVec24, hpad7])]
    rw [hq1, ← ptsTo_eq_words36 (spF + 0x5a0#64) (by simp [hl40])]
    have hd4 : bs40.drop 4 = (bsVec24.drop 4).take 12 ++ ((bsVec24.drop 16 ++ (rDev :: pad7)) ++ pad8) := by
      dsimp only [bs40]; rw [List.drop_append_of_le_length (by simp [hlVec24])]
      conv_lhs => rw [← List.take_append_drop 12 (bsVec24.drop 4)]
      simp [List.append_assoc, List.drop_drop]
    conv_rhs =>
      rw [hd4, ptsTo_append (bs1 := (bsVec24.drop 4).take 12) (bs2 := (bsVec24.drop 16 ++ (rDev :: pad7)) ++ pad8) (by simp [hlVec24, hpad7, hpad8]),
          show BitVec.ofNat 64 ((bsVec24.drop 4).take 12).length = 12#64 by simp [hlVec24],
          ptsTo_append (bs1 := bsVec24.drop 16 ++ (rDev :: pad7)) (bs2 := pad8) (by simp [hlVec24, hpad7, hpad8]),
          show BitVec.ofNat 64 (bsVec24.drop 16 ++ (rDev :: pad7)).length = 16#64 by simp [hlVec24, hpad7]]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_apply_sub (Entails.of_eq h5a0_pack) (by dsimp only [ptsToU128]; simp only [sepConj_assoc]; sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0x610#64) (bs := leBytes32 _) 4 rfl (by dsimp only [ptsToU32]; sep_frame; exact Entails.rfl)
    (reaches_forget_ptsTo_len (spF + 0x614#64) (bs := (bsVec24.drop 4).take 12) 12 (by simp [hlVec24]) (by sep_frame; exact Entails.rfl)
      (reaches_forget_ptsTo_len (spF + 0x620#64) (bs := leBytes128 _) 16 rfl (by sep_frame; exact Entails.rfl) ?_))
  have hseg := ptsToUninit_eq_segments (base := spF + 0x5c4#64) [0x4c, 4, 12, 16, 0x870] (by decide)
  dsimp only [UninitSegments, listNatSum] at hseg; simp only [Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd] at hseg
  refine reaches_apply_sub (Entails.of_eq hseg.symm) (by sep_frame; exact Entails.rfl) ?_
  have hrem_repack : (RustVecU8Own m.Block remotePtr dqR rName ∗ ptsToU8 (remotePtr + 24#64) dqR rDev) ⊢ CliAddressRef m.Block remotePtr dqR rName rDev := by
    dsimp only [CliAddressRef]; rw [pure_eq_emp hrem_32, emp_sepConj]; exact Entails.rfl
  refine reaches_apply_sub hrem_repack (by dsimp only [ptsToU8]; sep_frame; exact Entails.rfl) ?_
  have hbfi : evalBfiW32 r1.x21 r1.x20 = word32OfBytesLE bs40 0 := by
    rw [hw0_32]; refine evalBfiW32_ubfm_lsr8 (word32OfBytesLE bsVec24 0) rfl ?_
    dsimp only [r1]; rw [show (BitfieldOp.UBFM == BitfieldOp.UBFM) = true from rfl, ite_eq_left rfl]
    exact dec_ubfm_lsr8_word32 (word32OfBytesLE bsVec24 0)
  have hx25_tag : r1.x25 = speTagBaseWord + BitVec.ofNat 64 12 := by dsimp only [r1]; decide
  have hx25_ne3 : r1.x25 ≠ (-3#64 : BitVec 64) := by dsimp only [r1]; decide
  have hs_r1 : SimdV10To15Eq rb0 r1 := simdV10To15Eq_upd hs1
  have hsp_r1 : r1.sp = spF := rfl; have hx27_r1 : r1.x27 = sretPtr := rfl; have hx28_r1 : r1.x28 = spF + 0xc0#64 := rfl
  clear_value r1
  have hspe : ptsToU64 sretPtr .full r1.x25 ∗ ptsTo (sretPtr + 8#64) .full bs40 ∗
      (ptsTo (sretPtr + 8#64) .full bsVec24 -∗ RustVecU8Own m.Block (sretPtr + 8#64) .full rName) ⊢
      PollReadyVecResultOwn m.Block sretPtr none := by
    dsimp only [PollReadyVecResultOwn]
    have hs40 : ptsTo (sretPtr + 8#64) .full bs40 =
        (ptsTo (sretPtr + 8#64) .full bsVec24 ∗ ptsTo (sretPtr + 32#64) .full (rDev :: pad7 ++ pad8)) := by
      dsimp only [bs40]; rw [ptsTo_append (by simp [hlVec24, hpad7, hpad8]), show BitVec.ofNat 64 bsVec24.length = 24#64 by simp [hlVec24]]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
    rw [hx25_tag, hs40]; simp only [sepConj_assoc]
    refine Entails.trans (by sep_perm : _ ⊢ ptsToU64 sretPtr .full (speTagBaseWord + BitVec.ofNat 64 12) ∗
      (ptsTo (sretPtr + 8#64) .full bsVec24 ∗ (ptsTo (sretPtr + 8#64) .full bsVec24 -∗ RustVecU8Own m.Block (sretPtr + 8#64) .full rName)) ∗
      ptsTo (sretPtr + 32#64) .full (rDev :: pad7 ++ pad8)) ?_
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ (sepImp_mp_swap _ _))) ?_
    exact spe_withString_own m.Block sretPtr 12 rName (rDev :: pad7 ++ pad8) hsret_48 (by decide) (by simp [hpad7, hpad8])
  exact Reaches.mono_pre (by dsimp only [DecArgSlots, spF]; sep_perm)
    (dec_drop_pt_and_record_err_at_22cc (rb := r1) (pa := pa1) (sa := sa1)
      (smPtr := smPtr) (remotePtr := remotePtr) (localPtr := localPtr) (sessPtr := sessPtr) (idPtr := idPtr) (pt := pt) (curr := curr)
      (Frame := (ptsTo (sretPtr + 8#64) .full bsVec24 -∗ RustVecU8Own m.Block (sretPtr + 8#64) .full rName) ∗ CliAddressRef m.Block remotePtr dqR rName rDev ∗ Frame)
      hpl hctx hrt hm hsp0 hf_le (by omega) hsret_al hsret_48 hl40 hsp_r1 hx27_r1 hx28_r1 hx25_ne3 hbfi hs_r1
      (by simp only [sepConj_assoc]
          refine Entails.trans (by sep_perm : _ ⊢ (ptsToU64 sretPtr .full r1.x25 ∗ ptsTo (sretPtr + 8#64) .full bs40 ∗
            (ptsTo (sretPtr + 8#64) .full bsVec24 -∗ RustVecU8Own m.Block (sretPtr + 8#64) .full rName)) ∗
            (CliAddressRef m.Block remotePtr dqR rName rDev ∗ m.Heap pa1 sa1 ∗ Frame)) ?_
          exact Entails.trans (sepConj_mono_left _ hspe) (by simpa only [sepConj_assoc] using hwand pa1 sa1 hpa1 hsa1)))

/-! ## 3. Inline `Vec<SignalProtocolError>` Jump-Table Drop (`+0x1ec4..+0x1f88`) & Error Tail -/

private theorem spe_tag_facts {tag : Nat} (hle : tag ≤ 34) :
    (speTagBaseWord + BitVec.ofNat 64 tag) ^^^ 0x8000000000000000#64 = BitVec.ofNat 64 tag ∧
    decide (BitVec.ofNat 64 tag < 35#64) = true ∧
    decide (27#64 < BitVec.ofNat 64 tag) = decide (27 < tag) := by
  match tag with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17
  | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31 | 32 | 33 | 34 => decide
  | n + 35 => omega

private theorem dec_spe_jt_copy_byte {tag : Nat} (hle : tag ≤ 27) (hcopy : isSpeCopyTag tag = true) :
    decryptSignalJtAtom.bytes.getD (15 + tag) 0#8 = 0#8 := by
  match tag with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17
  | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 => revert hcopy; decide
  | n + 28 => omega

private theorem dec_spe_jt_string_byte {tag : Nat} (hstr : isSpeStringTag tag = true) :
    tag ≤ 27 ∧ decryptSignalJtAtom.bytes.getD (15 + tag) 0#8 = 13#8 := by
  have hle : tag ≤ 27 := by simp only [isSpeStringTag, Bool.or_eq_true, beq_iff_eq] at hstr; omega
  match tag with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17
  | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 => revert hstr; decide

private theorem dec_spe_jt_slice_eq {idx : Nat} (hle : idx ≤ 27) :
    (15 + idx) + 1 ≤ decryptSignalJtAtom.size ∧
    (decryptSignalJtAtom.bytes.drop (15 + idx)).take 1 = [decryptSignalJtAtom.bytes.getD (15 + idx) 0#8] := by
  match idx with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17
  | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 => decide
  | n + 28 => omega

private theorem spe_snf_some_flags {cap : Nat} (h1 : 1 ≤ cap) (h63 : cap < 2 ^ 63) :
    ¬ ((BitVec.ofNat 64 cap ^^^ 0x8000000000000000#64) < 35#64) ∧
    ConditionHolds .HI (AtomSep.addPState (BitVec.ofNat 64 cap - 1#64) 3#64) = false := by
  have htn := ofNat64_toNat (n := cap) (by omega)
  have hmsb : (BitVec.ofNat 64 cap ^^^ 0x8000000000000000#64).msb = true := by
    rw [BitVec.msb_xor, BitVec.msb_eq_toNat, htn, decide_eq_false (by omega)]; rfl
  have hx9_ge : 2 ^ 63 ≤ (BitVec.ofNat 64 cap ^^^ 0x8000000000000000#64).toNat := by
    rw [BitVec.msb_eq_toNat, decide_eq_true_eq] at hmsb; exact hmsb
  have hlt35 : ¬ ((BitVec.ofNat 64 cap ^^^ 0x8000000000000000#64) < 35#64) := by
    rw [BitVec.lt_def, show (35#64 : BitVec 64).toNat = 35 from rfl]; omega
  have hsub_tn : (BitVec.ofNat 64 cap - 1#64).toNat = cap - 1 := by
    rw [ofNat64_sub_one h1 h63, ofNat64_toNat (by omega)]
  have hcs : (AtomSep.addPState (BitVec.ofNat 64 cap - 1#64) 3#64).c = false := by
    change ConditionHolds .CS (AtomSep.addPState (BitVec.ofNat 64 cap - 1#64) 3#64) = false
    rw [conditionHolds_CS_addPState, hsub_tn, show (3#64 : BitVec 64).toNat = 3 from rfl]
    exact decide_eq_false (by omega)
  exact ⟨hlt35, by simp [ConditionHolds, hcs]⟩

private theorem dec_jt_byte_ctx {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ CliRatchetDecryptLoadedCtx pl) (idx : Nat) (hle : idx ≤ 27) :
    ctx ⊢ ptsTo (pl.atomAddr decryptSignalJtAtom.id + BitVec.ofNat 64 (15 + idx)) .discarded
      [decryptSignalJtAtom.bytes.getD (15 + idx) 0#8] := by
  obtain ⟨hsub, htake⟩ := dec_spe_jt_slice_eq hle
  rw [← htake]; exact Entails.trans (rd_ctx_decrypt_signal_jt hctx) (roDataAtomLoaded_extract_slice hsub)

set_option maxHeartbeats 400000 in
private theorem dec_spe_elem_drop_at_1ef8 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    {rb0 rb : MachineRegs} {spF bufPtr : BitVec 64} {rem pa sa : Nat}
    {rv : SpeRuntimeVal} {Frame : SepProp} {post : BitVec 64 → SepProp}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliRatchetDecryptLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp_al : spF.toNat % 16 = 0) (hrem : m.freeStackNeed ≤ rem)
    (hsp : rb.sp = spF) (hx20 : rb.x20 = bufPtr) (hx21 : rb.x21 = 1#64)
    (hx22 : rb.x22 = bufPtr + 16#64) (hx23 : rb.x23 = 19#64)
    (hx24 : rb.x24 = pl.atomAddr decryptSignalJtAtom.id + 15#64) (hsimd : SimdV10To15Eq rb0 rb)
    (hk : ∀ r1 : MachineRegs, r1.sp = spF → r1.x20 = bufPtr → r1.x21 = 1#64 → r1.x22 = bufPtr + 16#64 →
      r1.x25 = rb.x25 → r1.x27 = rb.x27 → r1.x28 = rb.x28 → SimdV10To15Eq rb0 r1 →
      Reaches onExit (pl.atomAddr decryptSignalAtom.id + 0x1eec#64)
        (ctx ∗ regsOwn r1 ∗ StackBelow spF rem ∗ ptsToUninit bufPtr 48 ∗ m.Heap pa sa ∗ Frame) post) :
    Reaches onExit (pl.atomAddr decryptSignalAtom.id + 0x1ef8#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ SignalProtocolErrorValOwn m.Block bufPtr .full rv ∗ m.Heap pa sa ∗ Frame) post := by
  have _ := hsp_al; have _ := hrem
  have hr : rb = { rb with
      sp := spF, x20 := bufPtr, x21 := 1#64, x22 := bufPtr + 16#64,
      x23 := 19#64, x24 := pl.atomAddr decryptSignalJtAtom.id + 15#64 } := by
    cases rb; dsimp only at hsp hx20 hx21 hx22 hx23 hx24 ⊢; rw [hsp, hx20, hx21, hx22, hx23, hx24]
  cases rv with
  | copy tag payload40 =>
    dsimp only [SignalProtocolErrorValOwn]; sym_open_inv as ⟨_, hcopy, hpl40⟩
    have htag34 : tag ≤ 34 := by simp only [isSpeCopyTag, Bool.and_eq_true, decide_eq_true_eq] at hcopy; exact hcopy.1.1.1
    obtain ⟨hxor, hlt35, hgt27⟩ := spe_tag_facts htag34
    by_cases hle27 : tag ≤ 27
    · have hbyte := dec_spe_jt_copy_byte hle27 hcopy; have hgt_f : decide (27 < tag) = false := decide_eq_false (by omega)
      refine reaches_pers_extract (dec_jt_byte_ctx hctx tag hle27) ?_; rw [hbyte]
      refine reaches_with_decSub decWin1e08Atom 0x1e08 0x0f0 hpl hctx decWin1e08Atom_ok rfl fun hsub _ => ?_
      have _ := hsub; rw [hr]; sym_steps 6; sym_branch hbhi
      · simp only [hxor, hlt35, ↓reduceIte, hgt27, hgt_f] at hbhi; cases hbhi
      · simp only [hxor, hlt35, ↓reduceIte]; sym_steps 3; sym_step
        rw [show ∀ j : BitVec 64, (j + 228#64) + BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) <<< 2 = j + 0xe4#64 from fun _ => by bv_omega]
        exit_dec_sub pl ctx 0x1eec#64; sym_bind_regs r1
        refine reaches_forget_u64 bufPtr _ (by sep_frame; exact Entails.rfl)
          (reaches_forget_ptsTo_len (bufPtr + 8#64) 40 hpl40 (by sep_frame; exact Entails.rfl)
            (reaches_merge_uninit bufPtr 8 40 (by decide) (by sep_frame; exact Entails.rfl) ?_))
        exact Reaches.mono_pre (by sep_cancel) (hk r1 rfl rfl rfl rfl rfl rfl rfl (simdV10To15Eq_upd hsimd))
    · have hgt_t : decide (27 < tag) = true := decide_eq_true (by omega)
      refine reaches_with_decSub decWin1e08Atom 0x1e08 0x0f0 hpl hctx decWin1e08Atom_ok rfl fun hsub _ => ?_
      have _ := hsub; rw [hr]; sym_steps 6; sym_branch hbhi
      · exit_dec_sub pl ctx 0x1eec#64; sym_bind_regs r1
        refine reaches_forget_u64 bufPtr _ (by sep_frame; exact Entails.rfl)
          (reaches_forget_ptsTo_len (bufPtr + 8#64) 40 hpl40 (by sep_frame; exact Entails.rfl)
            (reaches_merge_uninit bufPtr 8 40 (by decide) (by sep_frame; exact Entails.rfl) ?_))
        exact Reaches.mono_pre (by sep_cancel) (hk r1 rfl rfl rfl rfl rfl rfl rfl (simdV10To15Eq_upd hsimd))
      · simp only [hxor, hlt35, ↓reduceIte, hgt27, hgt_t] at hbhi; cases hbhi
  | withString tag strBytes tail16 =>
    dsimp only [SignalProtocolErrorValOwn, RustVecU8Own]
    sym_open_inv as ⟨strCap, strBuf, _, hstr, htail16, _, hstrLe, hstr63, hstrNe, _⟩
    obtain ⟨hle27, hbyte⟩ := dec_spe_jt_string_byte hstr
    obtain ⟨hxor, hlt35, hgt27⟩ := spe_tag_facts (tag := tag) (by omega)
    have hgt_f : decide (27 < tag) = false := decide_eq_false (by omega)
    refine reaches_pers_extract (dec_jt_byte_ctx hctx tag hle27) ?_; rw [hbyte]
    refine reaches_with_decSub decWin1e08Atom 0x1e08 0x0f0 hpl hctx decWin1e08Atom_ok rfl fun hsub hven => ?_
    have _ := hsub; have _ := hven decWin1e08Atom.id 0xe0
    rw [hr]; sym_steps 6; sym_branch hbhi
    · simp only [hxor, hlt35, ↓reduceIte, hgt27, hgt_f] at hbhi; cases hbhi
    · simp only [hxor, hlt35, ↓reduceIte]; sym_steps 3; sym_step
      rw [show ∀ j : BitVec 64, (j + 228#64) + BitVec.zeroExtend 64 (BitVec.truncate 32 13#64) <<< 2 = j + 0x118#64 from fun _ => by bv_omega]
      sym_steps 1; sym_branch hcap0
      · exit_dec_sub pl ctx 0x1eec#64; sym_bind_regs r1
        have hc0 : strCap = 0 := (ofNat64_eq_zero_iff (n := strCap) (by omega)).mp hcap0
        subst hc0; simp only [↓reduceIte]
        refine reaches_forget_vecHdr24 (bufPtr + 8#64) _ _ _ (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl)
          (reaches_forget_u64 bufPtr _ (by sep_frame; exact Entails.rfl)
            (reaches_forget_ptsTo_len (bufPtr + 32#64) 16 htail16 (by sep_frame; exact Entails.rfl)
              (reaches_merge_uninit bufPtr 8 24 (by decide) (by sep_frame; exact Entails.rfl)
                (reaches_merge_uninit bufPtr 32 16 (by decide) (by sep_frame; exact Entails.rfl) ?_))))
        exact Reaches.mono_pre (by sep_cancel) (hk r1 rfl rfl rfl rfl rfl rfl rfl (simdV10To15Eq_upd hsimd))
      · have hc_ne : strCap ≠ 0 := fun h0 => by subst h0; simp at hcap0
        simp only [hc_ne, ↓reduceIte]; have _ := hstrNe
        refine reaches_forget_vec_data strBuf strCap strBytes hstrLe (by omega) (by sep_frame; exact Entails.rfl) ?_
        sym_steps 3
        sym_call (liftDecSymOk decWin1e08Atom 0x1e08 (dealloc_no_refund_in_hrm_ctx m strBuf strCap pa sa hpl hrt hm))
        have hs1 := simdV10To15Eq_step hsimd ‹CalleeSavedPreserved _ _›
        exit_dec_sub pl ctx 0x1eec#64; sym_bind_regs r1
        refine reaches_forget_vecHdr24 (bufPtr + 8#64) _ _ _ (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl)
          (reaches_forget_u64 bufPtr _ (by sep_frame; exact Entails.rfl)
            (reaches_forget_ptsTo_len (bufPtr + 32#64) 16 htail16 (by sep_frame; exact Entails.rfl)
              (reaches_merge_uninit bufPtr 8 24 (by decide) (by sep_frame; exact Entails.rfl)
                (reaches_merge_uninit bufPtr 32 16 (by decide) (by sep_frame; exact Entails.rfl) ?_))))
        exact Reaches.mono_pre (by sep_cancel) (hk r1 rfl rfl rfl rfl rfl rfl rfl (simdV10To15Eq_upd hs1))
  | sessionNotFound optName tail =>
    refine reaches_pers_extract (dec_jt_byte_ctx hctx 19 (by decide)) ?_
    rw [show decryptSignalJtAtom.bytes.getD (15 + 19) 0#8 = 17#8 by decide]
    cases optName with
    | none =>
      dsimp only [SignalProtocolErrorValOwn]; sym_open_inv as ⟨_, htail40⟩
      refine reaches_with_decSub decWin1e08Atom 0x1e08 0x0f0 hpl hctx decWin1e08Atom_ok rfl fun hsub _ => ?_
      have _ := hsub; rw [hr]; sym_steps 4
      simp only [show ¬ ((vecNoneNicheWord ^^^ 0x8000000000000000#64) < 35#64) by decide, decide_false, Bool.false_eq_true, ↓reduceIte]
      sym_steps 5; sym_step
      rw [show ∀ j : BitVec 64, (j + 228#64) + BitVec.zeroExtend 64 (BitVec.truncate 32 17#64) <<< 2 = j + 0x128#64 from fun _ => by bv_omega]
      sym_steps 2; sym_branch _hbhi2
      exit_dec_sub pl ctx 0x1eec#64; sym_bind_regs r1
      refine reaches_forget_u64 bufPtr _ (by sep_frame; exact Entails.rfl)
        (reaches_forget_ptsTo_len (bufPtr + 8#64) 40 htail40 (by sep_frame; exact Entails.rfl)
          (reaches_merge_uninit bufPtr 8 40 (by decide) (by sep_frame; exact Entails.rfl) ?_))
      exact Reaches.mono_pre (by sep_cancel) (hk r1 rfl rfl rfl rfl rfl rfl rfl (simdV10To15Eq_upd hsimd))
    | some nameBytes =>
      dsimp only [SignalProtocolErrorValOwn, RustVecU8Own]
      sym_open_inv as ⟨snfCap, snfBuf, _, htail24, _, hsnfLe, hsnf63, hsnfNe, _⟩
      refine reaches_with_decSub decWin1e08Atom 0x1e08 0x0f0 hpl hctx decWin1e08Atom_ok rfl fun hsub hven => ?_
      have _ := hsub; have _ := hven decWin1e08Atom.id 0xe0
      by_cases hc0 : snfCap = 0
      · subst hc0; simp only [↓reduceIte]; rw [hr]; sym_steps 9; sym_step
        rw [show ∀ j : BitVec 64, (j + 228#64) + BitVec.zeroExtend 64 (BitVec.truncate 32 17#64) <<< 2 = j + 0x128#64 from fun _ => by bv_omega]
        sym_steps 2; sym_branch _hbhi2; exit_dec_sub pl ctx 0x1eec#64; sym_bind_regs r1
        refine reaches_forget_vecHdr24 bufPtr _ _ _ (by sep_frame; exact Entails.rfl)
          (reaches_forget_ptsTo_len (bufPtr + 24#64) 24 htail24 (by sep_frame; exact Entails.rfl)
            (reaches_merge_uninit bufPtr 24 24 (by decide) (by sep_frame; exact Entails.rfl) ?_))
        exact Reaches.mono_pre (by sep_cancel) (hk r1 rfl rfl rfl rfl rfl rfl rfl (simdV10To15Eq_upd hsimd))
      · simp only [hc0, ↓reduceIte]; have _ := hsnfNe
        obtain ⟨hlt35_f, hhi_f⟩ := spe_snf_some_flags (by omega) hsnf63; have _ := hhi_f
        rw [hr]; sym_steps 4; simp only [hlt35_f, decide_false, Bool.false_eq_true, ↓reduceIte]; sym_steps 5; sym_step
        rw [show ∀ j : BitVec 64, (j + 228#64) + BitVec.zeroExtend 64 (BitVec.truncate 32 17#64) <<< 2 = j + 0x128#64 from fun _ => by bv_omega]
        sym_steps 2; sym_branch _hbhi2
        refine reaches_forget_vec_data snfBuf snfCap nameBytes hsnfLe (by omega) (by sep_frame; exact Entails.rfl) ?_
        sym_steps 3
        sym_call (liftDecSymOk decWin1e08Atom 0x1e08 (dealloc_no_refund_in_hrm_ctx m snfBuf snfCap pa sa hpl hrt hm))
        have hs1 := simdV10To15Eq_step hsimd ‹CalleeSavedPreserved _ _›
        exit_dec_sub pl ctx 0x1eec#64; sym_bind_regs r1
        refine reaches_forget_vecHdr24 bufPtr _ _ _ (by sep_frame; exact Entails.rfl)
          (reaches_forget_ptsTo_len (bufPtr + 24#64) 24 htail24 (by sep_frame; exact Entails.rfl)
            (reaches_merge_uninit bufPtr 24 24 (by decide) (by sep_frame; exact Entails.rfl) ?_))
        exact Reaches.mono_pre (by sep_cancel) (hk r1 rfl rfl rfl rfl rfl rfl rfl (simdV10To15Eq_upd hs1))

section
attribute [local irreducible] RustVecU8Own RustVecVecU8Own SessionStructureOwn OptSessionStructureOwn SignalProtocolErrorAnyOwn

set_option maxHeartbeats 400000 in
theorem dec_vec_spe_drop_at_1ec4 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    {rb0 rb : MachineRegs} {spF : BitVec 64} {rem pa sa : Nat} {hasErr : Bool}
    {Frame : SepProp} {post : BitVec 64 → SepProp}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliRatchetDecryptLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp_al : spF.toNat % 16 = 0) (hrem : m.freeStackNeed ≤ rem)
    (hsp : rb.sp = spF) (hsimd : SimdV10To15Eq rb0 rb)
    (hk : ∀ rOut : MachineRegs, rOut.sp = spF → rOut.x25 = rb.x25 → rOut.x27 = rb.x27 → rOut.x28 = rb.x28 →
      SimdV10To15Eq rb0 rOut →
      Reaches onExit (pl.atomAddr decryptSignalAtom.id + 0x1f88#64)
        (ctx ∗ regsOwn rOut ∗ StackBelow spF rem ∗ ptsToUninit (spF + 0x5f8#64) 24 ∗ m.Heap pa sa ∗ Frame) post) :
    Reaches onExit (pl.atomAddr decryptSignalAtom.id + 0x1ec4#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ DecSpeVecOwn m.Block spF hasErr ∗ m.Heap pa sa ∗ Frame) post := by
  have _ := hsp_al; have _ := hrem
  have hr : rb = { rb with sp := spF } := by cases rb; dsimp only at hsp ⊢; rw [hsp]
  cases hasErr with
  | false =>
    dsimp only [DecSpeVecOwn]
    refine reaches_with_decSub decWin1e08Atom 0x1e08 0x0bc hpl hctx decWin1e08Atom_ok rfl fun hsub _ => ?_
    have _ := hsub; rw [hr]; sym_steps 2; sym_branch _hlen0; sym_steps 1; sym_branch _hcap0
    exit_dec_sub pl ctx 0x1f88#64; sym_bind_regs rOut
    refine reaches_forget_vecHdr24 (spF + 0x5f8#64) _ _ _ (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    exact Reaches.mono_pre (by sep_cancel) (hk rOut rfl rfl rfl rfl (simdV10To15Eq_upd hsimd))
  | true =>
    dsimp only [DecSpeVecOwn]; sym_open_inv as ⟨cap, bufPtr, h1, h63, h48_63, hbufNe, _, _⟩
    unfold SignalProtocolErrorAnyOwn; sym_open_inv as ⟨rv⟩
    refine reaches_with_decSub decWin1e08Atom 0x1e08 0x0bc hpl hctx decWin1e08Atom_ok rfl fun hsub _ => ?_
    have _ := hsub; rw [hr]; sym_steps 2; sym_branch _hlen0; sym_steps 5; exit_dec_sub pl ctx 0x1ef8#64; sym_bind_regs rElem
    have hx24_el : rElem.x24 = pl.atomAddr decryptSignalJtAtom.id + 15#64 := by
      dsimp only [rElem, LinkPlacement.resolveTarget, LinkPlacement.targetBase, decryptSignalJtAtom]
      rw [shiftAtomPl_atomAddr_ne _ _ _ _ _ (by decide)]
      have hid : libsignal_cli_ratchet_rNvCsc0EQJte0mPO_21libsignal_cli_ratchet14decrypt_signalAtomId =
          LibsignalBinary.Generated.Cli.libsignal_cli_ratchet_rNvCsc0EQJte0mPO_21libsignal_cli_ratchet14decrypt_signalAtom.id := rfl
      rw [hid]; bv_omega
    refine Reaches.mono_pre (by sep_frame; exact Entails.rfl)
      (dec_spe_elem_drop_at_1ef8 m hpl hctx hrt hm hsp_al hrem rfl rfl rfl rfl rfl hx24_el (simdV10To15Eq_upd hsimd)
        fun r1 s_sp s_20 s_21 s_22 s_25 s_27 s_28 hs1 => ?_)
    refine reaches_merge_uninit bufPtr 48 (48 * cap - 48) (by omega) (by sep_frame; exact Entails.rfl) ?_
    rw [show 48 + (48 * cap - 48) = 48 * cap by omega]
    refine reaches_with_decSub decWin1e08Atom 0x1e08 0x0e4 hpl hctx decWin1e08Atom_ok rfl fun hsub2 hven2 => ?_
    have _ := hsub2; have _ := hven2 decWin1e08Atom.id 0x17c; have _ := hbufNe
    have hr1 : r1 = { r1 with sp := spF, x20 := bufPtr, x21 := 1#64, x22 := bufPtr + 16#64, x25 := rb.x25, x27 := rb.x27, x28 := rb.x28 } := by
      cases r1; dsimp only at s_sp s_20 s_21 s_22 s_25 s_27 s_28 ⊢; rw [s_sp, s_20, s_21, s_22, s_25, s_27, s_28]
    rw [hr1]; sym_steps 2; sym_branch _heq0; sym_steps 1; sym_branch hcap0
    · exfalso; have hc0 := (ofNat64_eq_zero_iff (n := cap) (by omega)).mp hcap0; omega
    · have hmul48 : ((BitVec.ofNat 64 cap + (BitVec.ofNat 64 cap <<< 1)) <<< 4) = BitVec.ofNat 64 (48 * cap) := by
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_add, BitVec.toNat_shiftLeft, ofNat64_toNat (n := cap) (by omega), ofNat64_toNat (n := 48 * cap) (by omega)]; omega
      sym_steps 4; rw [hmul48]
      sym_call (liftDecSymOk decWin1e08Atom 0x1e08 (dealloc_no_refund_in_hrm_ctx m bufPtr (48 * cap) pa sa hpl hrt hm))
      have hs2 := simdV10To15Eq_step hs1 ‹CalleeSavedPreserved _ _›
      exit_dec_sub pl ctx 0x1f88#64; sym_bind_regs rOut
      refine reaches_forget_vecHdr24 (spF + 0x5f8#64) _ _ _ (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      exact Reaches.mono_pre (by sep_cancel) (hk rOut rfl rfl rfl rfl (simdV10To15Eq_upd hs2))

set_option maxHeartbeats 400000 in
theorem dec_err_tail_from_1ec4 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    {rb0 rb : MachineRegs} {rem pa sa : Nat} {hasErr : Bool}
    {sretPtr smPtr remotePtr localPtr sessPtr idPtr w0 : BitVec 64}
    {curr : Option ProtoSessionData} {bs40 : List (BitVec 8)} {Frame Out : SepProp}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliRatchetDecryptLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3856 ≤ rb0.sp.toNat) (hrem : 96 + m.freeStackNeed ≤ rem)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_48 : sretPtr.toNat + 48 ≤ 2 ^ 64) (hl40 : bs40.length = 40)
    (hne2 : w0 ≠ resultOkNeg2Word) (hne3 : w0 ≠ (-3#64 : BitVec 64))
    (hsp : rb.sp = rb0.sp - 3856#64) (hx25 : rb.x25 = w0) (hx27 : rb.x27 = sretPtr)
    (hx28 : rb.x28 = (rb0.sp - 3856#64) + 0xc0#64) (hsimd : SimdV10To15Eq rb0 rb)
    (hwand : (ptsToU64 sretPtr .full w0 ∗ ptsTo (sretPtr + 8#64) .full bs40) ∗ m.Heap pa sa ∗ Frame ⊢ Out) :
    let spF := rb0.sp - 3856#64
    Reaches onExit (pl.atomAddr decryptSignalAtom.id + 0x1ec4#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 48 ∗
        ptsToUninit spF 0xc0 ∗ DecArgSlots spF pl smPtr remotePtr localPtr sessPtr idPtr ∗
        RustVecVecU8Own m.Block (spF + 0x140#64) .full [] ∗ OptSessionStructureOwn m.Block (spF + 0x158#64) .full curr ∗
        ptsToUninit (spF + 0x2b0#64) 0x50 ∗ DecWakerCtx spF pl ∗ ptsToUninit (spF + 0x318#64) 8 ∗
        ptsToUninit (spF + 0x320#64) 0x1b0 ∗ ptsToU64 (spF + 0x4d0#64) .full w0 ∗
        ptsTo (spF + 0x4d8#64) .full bs40 ∗ ptsToUninit (spF + 0x500#64) 0xf8 ∗
        DecSpeVecOwn m.Block spF hasErr ∗ ptsToUninit (spF + 0x610#64) 0x890 ∗
        DecSavedRegs (spF + 0xea0#64) rb0 ∗ m.Heap pa sa ∗ Frame)
      (DecExitPost rb0 rem Out) := by
  intro spF; have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  refine Reaches.mono_pre (by sep_frame; exact Entails.rfl)
    (dec_vec_spe_drop_at_1ec4 m hpl hctx hrt hm hspF_al (by omega) hsp hsimd fun r1 s_sp s_25 s_27 s_28 hs1 => ?_)
  rw [hx25] at s_25; rw [hx27] at s_27; rw [hx28] at s_28
  have h320_sp := ptsToUninit_eq_segments (base := spF + 0x320#64) [0x190, 16, 4, 12] (by decide)
  have h500_sp := ptsToUninit_eq_segments (base := spF + 0x500#64) [0xa0, 16, 4, 16, 0x34] (by decide)
  dsimp only [UninitSegments, listNatSum] at h320_sp h500_sp; simp only [BitVec.add_assoc, BitVec.reduceAdd] at h320_sp h500_sp
  have hbs40_sp : ptsTo (spF + 0x4d8#64) .full bs40 =
      (ptsToU32 (spF + 0x4d8#64) .full (word32OfBytesLE bs40 0) ∗
        ptsToU128 (spF + 0x4dc#64) .full (word128OfBytesLE (bs40.drop 4) 0) ∗
        ptsToU32 (spF + 0x4ec#64) .full (word32OfBytesLE (bs40.drop 20) 0) ∗
        ptsToU128 (spF + 0x4f0#64) .full (word128OfBytesLE (bs40.drop 24) 0)) := by
    rw [split_ptsTo_word32 (spF + 0x4d8#64) (n := 36) hl40,
        split_ptsTo_word128 ((spF + 0x4d8#64) + 4#64) (n := 20) (by simp [hl40]),
        split_ptsTo_word32 (((spF + 0x4d8#64) + 4#64) + 16#64) (n := 16) (by simp [hl40]),
        split_ptsTo_word128 ((((spF + 0x4d8#64) + 4#64) + 16#64) + 4#64) (n := 0) (by simp [hl40]),
        show List.drop 16 (List.drop 4 (List.drop 16 (List.drop 4 bs40))) = [] by simp [hl40], AtomSep.ptsTo_nil, sepConj_emp]
    simp only [List.drop_drop, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]
  rw [h320_sp, h500_sp, hbs40_sp]
  refine reaches_with_decSub decWin1e08Atom 0x1e08 0x180 hpl hctx decWin1e08Atom_ok rfl fun hsub _ => ?_
  have _ := hsub
  have hr1 : r1 = { r1 with sp := spF, x25 := w0, x27 := sretPtr, x28 := spF + 0xc0#64 } := by
    cases r1; dsimp only at s_sp s_25 s_27 s_28 ⊢; rw [s_sp, s_25, s_27, s_28]
  rw [hr1]; sym_steps 7; sym_branch hne_neg2
  · exit_dec_sub pl ctx 0x20ec#64
    refine reaches_with_decSub decWin20ecAtom 0x20ec 0x000 hpl hctx decWin20ecAtom_ok rfl fun hsub2 _ => ?_
    have _ := hsub2; sym_steps 8; exit_dec_sub pl ctx 0x22e0#64; sym_bind_regs r2
    have hw36 : (ptsToU128 (spF + 0x5a0#64) .full (word128OfBytesLE (bs40.drop 4) 0) ∗
        ptsToU32 (spF + 0x5b0#64) .full (word32OfBytesLE ((bs40.drop 4).drop 16) 0) ∗
        ptsToU128 (spF + 0x5b4#64) .full (word128OfBytesLE ((bs40.drop 4).drop 20) 0)) =
        Words36At (spF + 0x5a0#64) (bs40.drop 4) := by
      simpa only [BitVec.add_assoc, BitVec.reduceAdd] using words36_of_16_4_16 (spF + 0x5a0#64) (bs := bs40.drop 4) (by simp [hl40])
    simp only [List.drop_drop, Nat.reduceAdd] at hw36
    refine reaches_apply_sub (Entails.of_eq hw36) (by dsimp only [ptsToU32, ptsToU128]; simp only [sepConj_assoc]; sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo_len (spF + 0x4b0#64) 16 rfl (by sep_frame; exact Entails.rfl)
      (reaches_forget_ptsTo_len (spF + 0x4c0#64) 4 rfl (by sep_frame; exact Entails.rfl)
        (reaches_forget_u64 (spF + 0x4d0#64) w0 (by sep_frame; exact Entails.rfl)
          (reaches_forget_ptsTo_len (spF + 0x4d8#64) 4 rfl (by sep_frame; exact Entails.rfl)
            (reaches_forget_ptsTo_len (spF + 0x4dc#64) 16 rfl (by sep_frame; exact Entails.rfl)
              (reaches_forget_ptsTo_len (spF + 0x4ec#64) 4 rfl (by sep_frame; exact Entails.rfl)
                (reaches_forget_ptsTo_len (spF + 0x4f0#64) 16 rfl (by sep_frame; exact Entails.rfl) ?_))))))
    have hseg1 := ptsToUninit_eq_segments (base := spF + 0x320#64) [0x190, 16, 4, 12, 8, 4, 16, 4, 16, 0xa0] (by decide)
    have hseg2 := ptsToUninit_eq_segments (base := spF + 0x5c4#64) [0x34, 24, 0x890] (by decide)
    dsimp only [UninitSegments, listNatSum] at hseg1 hseg2; simp only [Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd] at hseg1 hseg2
    refine reaches_apply_sub (Entails.of_eq hseg1.symm) (by sep_frame; exact Entails.rfl)
      (reaches_apply_sub (Entails.of_eq hseg2.symm) (by sep_frame; exact Entails.rfl) ?_)
    have hbfi : evalBfiW32 r2.x21 r2.x20 = word32OfBytesLE bs40 0 := by
      refine evalBfiW32_ubfm_lsr8 (word32OfBytesLE bs40 0) rfl ?_
      dsimp only [r2]; rw [show (BitfieldOp.UBFM == BitfieldOp.UBFM) = true from rfl, ite_eq_left rfl]
      exact dec_ubfm_lsr8_word32 (word32OfBytesLE bs40 0)
    exact Reaches.mono_pre (by dsimp only [spF]; sep_perm)
      (dec_drop_record_err_at_22e0 (rb := r2) (pa := pa) (sa := sa)
        (smPtr := smPtr) (remotePtr := remotePtr) (localPtr := localPtr) (sessPtr := sessPtr) (idPtr := idPtr) (curr := curr)
        hpl hctx hrt hm hsp0 hf_le hrem hsret_al hsret_48 hl40 rfl rfl rfl hne3 hbfi (simdV10To15Eq_upd hs1) hwand)
  · exfalso; apply hne2; have heq : w0 + 2#64 = 0#64 := bne_eq_false_iff_eq.mp hne_neg2
    dsimp only [resultOkNeg2Word]; bv_omega

end

/-! ## 4. `"decryption failed"` Allocation Tail (`+0x0858`), `session_version` Mismatch (`+0x07e0`), & `try_decrypt` `.err` (`+0x1774`) -/

private theorem split_ptsTo_48_u128 (p : BitVec 64) {bs : List (BitVec 8)} (hl : bs.length = 48) :
    ptsTo p .full bs =
      (ptsToU128 p .full (word128OfBytesLE bs 0) ∗
        ptsToU128 (p + 16#64) .full (word128OfBytesLE (bs.drop 16) 0) ∗
        ptsToU128 (p + 32#64) .full (word128OfBytesLE (bs.drop 32) 0)) := by
  rw [split_ptsTo_word128 p (n := 32) hl, split_ptsTo_word128 (p + 16#64) (n := 16) (by simp [hl]),
      split_ptsTo_word128 ((p + 16#64) + 16#64) (n := 0) (by simp [hl]),
      show List.drop 16 (List.drop 16 (List.drop 16 bs)) = [] by simp [hl], AtomSep.ptsTo_nil, sepConj_emp]
  simp only [List.drop_drop, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]

private theorem peek_empty_vecVec (block : BitVec 64 → Nat → SepProp) (spF : BitVec 64) :
    RustVecVecU8Own block (spF + 0x140#64) .full [] ⊢
      ∃ₛ pb : BitVec 64,
        (ptsToU64 (spF + 0x148#64) .full pb ∗ ptsToU64 (spF + 0x150#64) .full 0#64) ∗
          ((ptsToU64 (spF + 0x148#64) .full pb ∗ ptsToU64 (spF + 0x150#64) .full 0#64) -∗
            RustVecVecU8Own block (spF + 0x140#64) .full []) := by
  dsimp only [RustVecVecU8Own, RustVecU8SliceOwn]
  refine sepExists_elim fun pc => sepExists_elim fun pb => pure_sepConj_elim_left fun hp => ?_
  simp only [List.length_nil, BitVec.add_assoc, BitVec.reduceAdd]
  refine Entails.trans ?_ (sepExists_intro _ pb)
  let Rest := if pc = 0 then emp else emp ∗ (ptsToUninit (pb + BitVec.ofNat 64 (24 * 0)) (24 * (pc - 0)) ∗ block pb (24 * pc))
  have hperm : (ptsToU64 (spF + 320#64) .full (BitVec.ofNat 64 pc) ∗ ptsToU64 (spF + 328#64) .full pb ∗
      ptsToU64 (spF + 336#64) .full (BitVec.ofNat 64 0) ∗ Rest) =
      ((ptsToU64 (spF + 328#64) .full pb ∗ ptsToU64 (spF + 336#64) .full 0#64) ∗
        (ptsToU64 (spF + 320#64) .full (BitVec.ofNat 64 pc) ∗ Rest)) := by sep_perm
  change (ptsToU64 (spF + 320#64) .full (BitVec.ofNat 64 pc) ∗ ptsToU64 (spF + 328#64) .full pb ∗
      ptsToU64 (spF + 336#64) .full (BitVec.ofNat 64 0) ∗ Rest) ⊢ _
  rw [hperm]; refine sepConj_mono_right _ (sepImp_intro ?_)
  refine Entails.trans ?_ (sepExists_intro _ pc); refine Entails.trans ?_ (sepExists_intro _ pb)
  simp only [List.length_nil] at hp; rw [pure_eq_emp hp, emp_sepConj]
  change _ ⊢ ptsToU64 (spF + 320#64) .full (BitVec.ofNat 64 pc) ∗ ptsToU64 (spF + 328#64) .full pb ∗
    ptsToU64 (spF + 336#64) .full 0#64 ∗ Rest; sep_perm

private theorem peek_optSession_word0 (block : BitVec 64 → Nat → SepProp) (spF : BitVec 64)
    (curr : Option ProtoSessionData) :
    OptSessionStructureOwn block (spF + 0x158#64) .full curr ⊢
      ∃ₛ cw0 : BitVec 64, ptsToU64 (spF + 0x158#64) .full cw0 ∗
        (ptsToU64 (spF + 0x158#64) .full cw0 -∗ OptSessionStructureOwn block (spF + 0x158#64) .full curr) := by
  cases curr with
  | none =>
    dsimp only [OptSessionStructureOwn]; refine sepExists_elim fun t => pure_sepConj_elim_left fun hp => ?_
    refine Entails.trans ?_ (sepExists_intro _ vecNoneNicheWord)
    refine sepConj_mono_right _ (sepImp_intro ?_)
    refine Entails.trans ?_ (sepExists_intro _ t); rw [pure_eq_emp hp, emp_sepConj]; sep_perm
  | some sdC =>
    dsimp only [OptSessionStructureOwn]; refine Entails.trans (sessionStructure_peek_cap (spF + 0x158#64) sdC) ?_
    refine sepExists_elim fun c => sepExists_elim fun rest => pure_sepConj_elim_left fun _ => ?_
    refine Entails.trans ?_ (sepExists_intro _ (BitVec.ofNat 64 c)); refine sepConj_mono_right _ (sepImp_intro ?_)
    exact Entails.trans (by sep_perm : _ ⊢ (ptsToU64 (spF + 0x158#64) .full (BitVec.ofNat 64 c) ∗ rest) ∗ _)
      (sepImp_mp_swap (ptsToU64 (spF + 0x158#64) .full (BitVec.ofNat 64 c) ∗ rest) (SessionStructureOwn block (spF + 0x158#64) .full sdC))

private theorem speTag_nr {tag : Nat} (hle : tag ≤ 34) : IsNonReadyPollWord (speTagBaseWord + BitVec.ofNat 64 tag) := by
  match tag with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31 | 32 | 33 | 34 => exact ⟨by decide, by decide⟩
  | n + 35 => omega

theorem peek_speAny_word0 (block : BitVec 64 → Nat → SepProp) (p : BitVec 64) (hp48 : p.toNat + 48 ≤ 2 ^ 64) :
    SignalProtocolErrorAnyOwn block p .full ⊢
      ∃ₛ (w0 : BitVec 64) (bs40 : List (BitVec 8)),
        ⌜IsNonReadyPollWord w0 ∧ bs40.length = 40⌝ ∗
        ptsToU64 p .full w0 ∗ ptsTo (p + 8#64) .full bs40 ∗
        (if w0 == 0x8000000000000017#64 then emp
         else (ptsToU64 p .full w0 ∗ ptsTo (p + 8#64) .full bs40) -∗ SignalProtocolErrorAnyOwn block p .full) := by
  conv_lhs => dsimp only [SignalProtocolErrorAnyOwn]
  refine sepExists_elim fun rv => ?_
  cases rv with
  | copy tag pl40 =>
    dsimp only [SignalProtocolErrorValOwn]; refine pure_sepConj_elim_left fun ⟨_, htag, hl40⟩ => ?_
    have hle : tag ≤ 34 := by dsimp only [isSpeCopyTag] at htag; simp only [Bool.and_eq_true, decide_eq_true_eq] at htag; exact htag.1.1.1
    refine Entails.trans ?_ (sepExists_intro _ (speTagBaseWord + BitVec.ofNat 64 tag))
    refine Entails.trans ?_ (sepExists_intro _ pl40); rw [pure_eq_emp ⟨speTag_nr hle, hl40⟩, emp_sepConj]
    by_cases hd : (speTagBaseWord + BitVec.ofNat 64 tag == 0x8000000000000017#64) = true
    · rw [hd]; simp only [↓reduceIte, sepConj_emp]; exact Entails.rfl
    · rw [Bool.eq_false_iff.mpr hd]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hw : emp ⊢ ((ptsToU64 p .full (speTagBaseWord + BitVec.ofNat 64 tag) ∗ ptsTo (p + 8#64) .full pl40) -∗
          SignalProtocolErrorAnyOwn block p .full) :=
        sepImp_intro (by rw [emp_sepConj]; exact spe_copy_tag_own block p tag hp48 htag hl40)
      exact sepConj_mono_right _ (Entails.trans (Entails.of_eq (sepConj_emp _).symm) (sepConj_mono_right _ hw))
  | withString tag strBytes tail16 =>
    dsimp only [SignalProtocolErrorValOwn]; refine pure_sepConj_elim_left fun ⟨_, htag, hl16⟩ => ?_
    have hne23 : (speTagBaseWord + BitVec.ofNat 64 tag == 0x8000000000000017#64) = false ∧ tag ≤ 34 := by
      dsimp only [isSpeStringTag] at htag; simp only [Bool.or_eq_true, beq_iff_eq] at htag
      rcases htag with (((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl <;> exact ⟨rfl, by decide⟩
    have hr := reloc_pair (reloc_vecU8 block .full strBytes) (reloc_ptsTo_len .full tail16 16 hl16) (p + 8#64) (p + 8#64) (by bv_omega)
    dsimp only at hr; rw [show (p + 8#64) + BitVec.ofNat 64 24 = p + 32#64 by bv_omega] at hr
    refine Entails.trans (sepConj_mono_right (ptsToU64 p .full (speTagBaseWord + BitVec.ofNat 64 tag)) hr) ?_
    rw [sepExists_sepConj_right]; refine sepExists_elim fun bs40 => ?_
    have hp : (ptsToU64 p .full (speTagBaseWord + BitVec.ofNat 64 tag) ∗ (⌜bs40.length = 24 + 16⌝ ∗ ptsTo (p + 8#64) .full bs40 ∗
          (ptsTo (p + 8#64) .full bs40 -∗ RustVecU8Own block (p + 8#64) .full strBytes ∗ ptsTo (p + 32#64) .full tail16))) =
        (⌜bs40.length = 40⌝ ∗ ptsToU64 p .full (speTagBaseWord + BitVec.ofNat 64 tag) ∗ ptsTo (p + 8#64) .full bs40 ∗
          (ptsTo (p + 8#64) .full bs40 -∗ RustVecU8Own block (p + 8#64) .full strBytes ∗ ptsTo (p + 32#64) .full tail16)) := by sep_perm
    rw [hp]; refine pure_sepConj_elim_left fun hl40 => ?_
    refine Entails.trans ?_ (sepExists_intro _ (speTagBaseWord + BitVec.ofNat 64 tag)); refine Entails.trans ?_ (sepExists_intro _ bs40)
    rw [pure_eq_emp ⟨speTag_nr hne23.2, hl40⟩, emp_sepConj, hne23.1]; simp only [Bool.false_eq_true, ↓reduceIte]
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_))
    have hp2 : ((ptsTo (p + 8#64) .full bs40 -∗ RustVecU8Own block (p + 8#64) .full strBytes ∗ ptsTo (p + 32#64) .full tail16) ∗
        (ptsToU64 p .full (speTagBaseWord + BitVec.ofNat 64 tag) ∗ ptsTo (p + 8#64) .full bs40)) =
        (ptsToU64 p .full (speTagBaseWord + BitVec.ofNat 64 tag) ∗
          ((ptsTo (p + 8#64) .full bs40 -∗ RustVecU8Own block (p + 8#64) .full strBytes ∗ ptsTo (p + 32#64) .full tail16) ∗ ptsTo (p + 8#64) .full bs40)) := by sep_perm
    rw [hp2]; refine Entails.trans (sepConj_mono_right _ (sepImp_mp _ _)) ?_
    exact Entails.trans (by sep_perm) (spe_withString_own block p tag strBytes tail16 hp48 (by dsimp only [isSpeStringTag] at *; omega) hl16)
  | sessionNotFound optName tail =>
    cases optName with
    | none =>
      dsimp only [SignalProtocolErrorValOwn]; refine pure_sepConj_elim_left fun ⟨_, hl40⟩ => ?_
      refine Entails.trans ?_ (sepExists_intro _ vecNoneNicheWord); refine Entails.trans ?_ (sepExists_intro _ tail)
      rw [pure_eq_emp ⟨⟨by decide, by decide⟩, hl40⟩, emp_sepConj, show (vecNoneNicheWord == 0x8000000000000017#64) = false by decide]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hw : emp ⊢ ((ptsToU64 p .full vecNoneNicheWord ∗ ptsTo (p + 8#64) .full tail) -∗
          SignalProtocolErrorAnyOwn block p .full) := sepImp_intro (by
        rw [emp_sepConj]; conv_rhs => dsimp only [SignalProtocolErrorAnyOwn]
        refine Entails.trans ?_ (sepExists_intro _ (.sessionNotFound none tail))
        dsimp only [SignalProtocolErrorValOwn]; rw [pure_eq_emp ⟨hp48, hl40⟩, emp_sepConj]; exact Entails.rfl)
      exact sepConj_mono_right _ (Entails.trans (Entails.of_eq (sepConj_emp _).symm) (sepConj_mono_right _ hw))
    | some nameBytes =>
      dsimp only [SignalProtocolErrorValOwn, RustVecU8Own]; refine pure_sepConj_elim_left fun ⟨_, hl24⟩ => ?_
      rw [sepExists_sepConj_left]; refine sepExists_elim fun cap => ?_
      rw [sepExists_sepConj_left]; refine sepExists_elim fun bufPtr => ?_
      simp only [↓reduceIte, sepConj_assoc]; refine pure_sepConj_elim_left fun hvp => ?_
      have hc63 := hvp.2.2.1; have htn := ofNat64_toNat (n := cap) (by omega)
      have hnr : IsNonReadyPollWord (BitVec.ofNat 64 cap) := by
        refine ⟨fun h => ?_, fun h => ?_⟩ <;> have ht := congrArg BitVec.toNat h <;> rw [htn] at ht
        · rw [show resultOkNeg2Word.toNat = 2 ^ 64 - 2 by decide] at ht; omega
        · rw [show (-3#64 : BitVec 64).toNat = 2 ^ 64 - 3 by decide] at ht; omega
      have hne23 : (BitVec.ofNat 64 cap == 0x8000000000000017#64) = false := by
        apply Bool.eq_false_iff.mpr; intro h; have ht := congrArg BitVec.toNat (beq_iff_eq.mp h); rw [htn] at ht
        rw [show (0x8000000000000017#64 : BitVec 64).toNat = 2 ^ 63 + 23 by decide] at ht; omega
      let bs40 := leBytes64 bufPtr ++ leBytes64 (BitVec.ofNat 64 nameBytes.length) ++ tail
      have hp40 : (ptsToU64 (p + 8#64) .full bufPtr ∗ ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 nameBytes.length) ∗ ptsTo (p + 24#64) .full tail) =
          ptsTo (p + 8#64) .full bs40 := by
        dsimp only [bs40, ptsToU64]; rw [List.append_assoc, ptsTo_append (addr := p + 8#64) (dq := .full) (by simp [hl24]),
            ptsTo_append (addr := (p + 8#64) + BitVec.ofNat 64 (leBytes64 bufPtr).length) (dq := .full) (by simp [hl24])]
        simp only [show (leBytes64 bufPtr).length = 8 by simp, show (leBytes64 (BitVec.ofNat 64 nameBytes.length)).length = 8 by simp, BitVec.add_assoc, BitVec.reduceAdd]
      refine Entails.trans (by rw [← hp40]; sep_perm : _ ⊢
        ptsToU64 p .full (BitVec.ofNat 64 cap) ∗ ptsTo (p + 8#64) .full bs40 ∗
          (if cap = 0 then emp else ptsTo bufPtr .full nameBytes ∗
            ptsToUninit (bufPtr + BitVec.ofNat 64 nameBytes.length) (cap - nameBytes.length) ∗ block bufPtr cap)) ?_
      refine Entails.trans ?_ (sepExists_intro _ (BitVec.ofNat 64 cap)); refine Entails.trans ?_ (sepExists_intro _ bs40)
      rw [pure_eq_emp ⟨hnr, by dsimp only [bs40]; simp [hl24]⟩, emp_sepConj, hne23]; simp only [Bool.false_eq_true, ↓reduceIte]
      refine sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_))
      conv_rhs => dsimp only [SignalProtocolErrorAnyOwn]
      refine Entails.trans ?_ (sepExists_intro _ (.sessionNotFound (some nameBytes) tail)); dsimp only [SignalProtocolErrorValOwn, RustVecU8Own]
      simp only [↓reduceIte]; rw [pure_eq_emp ⟨hp48, hl24⟩, emp_sepConj, ← hp40]
      refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ cap))
      refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ bufPtr))
      rw [pure_eq_emp hvp, emp_sepConj]; sep_perm

section
attribute [local irreducible] RustVecVecU8Own SessionStructureOwn OptSessionStructureOwn SignalProtocolErrorAnyOwn DecSpeVecOwn

set_option maxHeartbeats 400000 in
theorem dec_fail_from_0858 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    {rb0 rb : MachineRegs} {rem pa sa : Nat} {hasErr : Bool}
    {sretPtr smPtr remotePtr localPtr sessPtr idPtr : BitVec 64} {msgVer32 : BitVec 32}
    {curr : Option ProtoSessionData} {Frame Out : SepProp}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliRatchetDecryptLoadedCtx pl) (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3856 ≤ rb0.sp.toNat)
    (hrem : 96 + m.mallocStackNeed + m.freeStackNeed ≤ rem)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hpa : mallocPhysCost 17 ≤ pa) (hsa : mallocSlotsCost 17 ≤ sa)
    (hsp : rb.sp = rb0.sp - 3856#64) (hsimd : SimdV10To15Eq rb0 rb)
    (hwand : ∀ pa' sa', pa - mallocPhysCost 17 ≤ pa' → sa - mallocSlotsCost 17 ≤ sa' →
      PollReadyVecResultOwn m.Block sretPtr none ∗ m.Heap pa' sa' ∗ Frame ⊢ Out) :
    let spF := rb0.sp - 3856#64
    Reaches onExit (pl.atomAddr decryptSignalAtom.id + 0x0858#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 48 ∗
        DecSpillSlots spF sretPtr localPtr smPtr msgVer32 ∗
        DecArgSlots spF pl smPtr remotePtr localPtr sessPtr idPtr ∗
        RustVecVecU8Own m.Block (spF + 0x140#64) .full [] ∗ OptSessionStructureOwn m.Block (spF + 0x158#64) .full curr ∗
        ptsToUninit (spF + 0x2b0#64) 0x50 ∗ DecWakerCtx spF pl ∗ ptsToUninit (spF + 0x318#64) 8 ∗
        ptsToUninit (spF + 0x320#64) 0x2b0 ∗ DecClosureEnv spF smPtr remotePtr ∗
        DecSpeVecOwn m.Block spF hasErr ∗ ptsToUninit (spF + 0x610#64) 0x890 ∗
        DecSavedRegs (spF + 0xea0#64) rb0 ∗ m.Heap pa sa ∗ Frame)
      (DecExitPost rb0 rem Out) := by
  intro spF; have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have _ := hspF_al; refine reaches_pers_extract hlog ?_
  have h610_sp : ptsToUninit (spF + 0x610#64) 0x890 = (ptsToUninit (spF + 0x610#64) 8 ∗ ptsToUninit (spF + 0x618#64) 0x888) := by
    rw [ptsToUninit_add (m := 8) (n := 0x888) (by decide)]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sep_rw [peek_empty_vecVec m.Block spF]; sym_open_inv as ⟨pb⟩; rw [h610_sp]
  refine reaches_with_decSub decWin07e0Atom 0x07e0 0x078 hpl hctx decWin07e0Atom_ok rfl fun hsub _ => ?_
  have _ := hsub
  have hr : rb = { rb with sp := spF } := by cases rb; dsimp only at hsp ⊢; rw [hsp]
  rw [hr]; sym_steps 3; sym_branch _hprev0; exit_dec_sub pl ctx 0x171c#64
  sep_rw [sepImp_mp_swap (ptsToU64 (spF + 0x148#64) .full pb ∗ ptsToU64 (spF + 0x150#64) .full 0#64)
    (RustVecVecU8Own m.Block (spF + 0x140#64) .full [])]
  refine reaches_with_decSub decWin171cAtom 0x171c 0x000 hpl hctx decWin171cAtom_ok rfl fun hsub2 _ => ?_
  have _ := hsub2; sym_steps 3; sym_branch _h610; exit_dec_sub pl ctx 0x1ae4#64; sym_bind_regs r1ae4
  refine reaches_forget_u64 (spF + 0x610#64) (-1#64) (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x610#64) 8 0x888 (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  have hd20 : ∀ rD : MachineRegs, rD.sp = spF → rD.x19 = pageOf (pl.symAddr maxLogLevelFilterSym) →
      rD.x27 = sretPtr → rD.x28 = spF + 0xc0#64 → SimdV10To15Eq rb0 rD →
      Reaches onExit (pl.atomAddr decryptSignalAtom.id + 0x1d20#64)
        (ctx ∗ MaxLogOffCtx pl ∗ regsOwn rD ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 48 ∗
          DecSpillSlots spF sretPtr localPtr smPtr msgVer32 ∗
          DecArgSlots spF pl smPtr remotePtr localPtr sessPtr idPtr ∗
          RustVecVecU8Own m.Block (spF + 0x140#64) .full [] ∗ OptSessionStructureOwn m.Block (spF + 0x158#64) .full curr ∗
          ptsToUninit (spF + 0x2b0#64) 0x50 ∗ DecWakerCtx spF pl ∗ ptsToUninit (spF + 0x318#64) 8 ∗
          ptsToUninit (spF + 0x320#64) 0x2b0 ∗ DecClosureEnv spF smPtr remotePtr ∗
          DecSpeVecOwn m.Block spF hasErr ∗ ptsToUninit (spF + 0x610#64) 0x890 ∗
          DecSavedRegs (spF + 0xea0#64) rb0 ∗ m.Heap pa sa ∗ Frame)
        (DecExitPost rb0 rem Out) := by
    intro rD d_sp d_19 d_27 d_28 hsD; dsimp only [MaxLogOffCtx]
    refine reaches_with_decSub decWin1d20Atom 0x1d20 0x000 hpl hctx decWin1d20Atom_ok rfl fun hsub3 _ => ?_
    have _ := hsub3
    have hrD : rD = { rD with sp := spF, x19 := pageOf (pl.symAddr maxLogLevelFilterSym), x27 := sretPtr, x28 := spF + 0xc0#64 } := by
      cases rD; dsimp only at d_sp d_19 d_27 d_28 ⊢; rw [d_sp, d_19, d_27, d_28]
    rw [hrD]; rw [← shiftAtomPl_symAddr_apply (pl := pl) (parentId := decryptSignalAtom.id) (subId := decWin1d20Atom.id) (startOff := 0x1d20) (sym := maxLogLevelFilterSym)]
    dsimp only [maxLogLevelFilterSym]; sym_steps 1; sym_branch _hlog0; exit_dec_sub pl ctx 0x1e08#64; sym_bind_regs rE
    have h320_sp := ptsToUninit_eq_segments (base := spF + 0x320#64) [0x1b0, 16, 8, 8, 1, 15, 0xd0] (by decide)
    dsimp only [UninitSegments, listNatSum] at h320_sp; simp only [BitVec.add_assoc, BitVec.reduceAdd] at h320_sp
    have h43_bnd : ctx ⊢ ⌜(pl.atomAddr lanon_0e93aae8a0e82aa84a1b3de7af9ca450_43Atom.id).toNat + 17 ≤ 2 ^ 48⌝ :=
      Entails.trans (rd_ctx_lanon_43 hctx)
        (Entails.trans (roDataAtomLoaded_bounds _ pl) (AtomSep.pure_elim fun ⟨_, hb⟩ => AtomSep.pure_intro hb))
    have hb0_bnd : ctx ⊢ ⌜(pl.atomAddr libsignal_cli_ratchet_cst16_offb0Atom.id).toNat % 16 = 0 ∧ (pl.atomAddr libsignal_cli_ratchet_cst16_offb0Atom.id).toNat + 16 ≤ 2 ^ 48⌝ := by
      rw [hpl.shf_libsignal_cli_ratchet_cst16_offb0]
      exact Entails.trans (rd_ctx_cst16_off40 hctx) (roDataAtomLoaded_bounds libsignal_cli_handshake_cst16_off40Atom pl)
    rw [h320_sp]; refine reaches_pers_extract h43_bnd ?_; sym_open_inv as ⟨h43_48⟩
    refine reaches_pers_extract hb0_bnd ?_; sym_open_inv as ⟨hb0_al, hb0_48⟩; refine reaches_pers_extract (ctx_ro_lanon_43 hctx) ?_; refine reaches_pers_extract (ctx_ro_cst16_offb0 hpl hctx) ?_
    have h43_sp : ptsTo (pl.atomAddr lanon_0e93aae8a0e82aa84a1b3de7af9ca450_43Atom.id) .discarded lanon_0e93aae8a0e82aa84a1b3de7af9ca450_43Atom.bytes =
        (ptsToU128 (pl.atomAddr lanon_0e93aae8a0e82aa84a1b3de7af9ca450_43Atom.id) .discarded (word128OfBytesLE lanon_0e93aae8a0e82aa84a1b3de7af9ca450_43Atom.bytes 0) ∗
          ptsTo (pl.atomAddr lanon_0e93aae8a0e82aa84a1b3de7af9ca450_43Atom.id + 16#64) .discarded (lanon_0e93aae8a0e82aa84a1b3de7af9ca450_43Atom.bytes.drop 16)) := by
      conv_lhs => rw [show lanon_0e93aae8a0e82aa84a1b3de7af9ca450_43Atom.bytes =
        leBytes128 (word128OfBytesLE lanon_0e93aae8a0e82aa84a1b3de7af9ca450_43Atom.bytes 0) ++ lanon_0e93aae8a0e82aa84a1b3de7af9ca450_43Atom.bytes.drop 16 by decide]
      exact ptsTo_append (dq := .discarded) (by decide)
    have hb0_sp : ptsTo (pl.atomAddr libsignal_cli_ratchet_cst16_offb0Atom.id) .discarded libsignal_cli_ratchet_cst16_offb0Atom.bytes =
        ptsToU128 (pl.atomAddr libsignal_cli_ratchet_cst16_offb0Atom.id) .discarded (word128OfBytesLE libsignal_cli_ratchet_cst16_offb0Atom.bytes 0) :=
      congrArg (ptsTo _ .discarded) (by decide)
    rw [h43_sp, hb0_sp]; dsimp only [DecClosureEnv]
    refine reaches_with_decSub decWin1e08Atom 0x1e08 0x000 hpl hctx decWin1e08Atom_ok rfl fun hsub4 hven4 => ?_
    have _ := hsub4; have _ := hven4 decWin1e08Atom.id 0x0; have _ := hven4 decWin1e08Atom.id 0xc
    have _ : m.mallocStackNeed ≤ rem := by omega
    sym_call (liftDecSymOk decWin1e08Atom 0x1e08 (rust_no_alloc_shim_in_runtime_ctx hpl.runtime hrt))
    have hsA := simdV10To15Eq_step (simdV10To15Eq_upd hsD) ‹CalleeSavedPreserved _ _›; sym_steps 2
    obtain ⟨_, _, _, _, _, _⟩ := alloc_u8_pure (n := 17) (pa := pa) (sa := sa) (by decide) (by decide) hpa hsa
    sym_call (liftDecSymOk decWin1e08Atom 0x1e08 (rust_alloc_in_runtime_ctx m pa sa hpl.runtime hrt hm))
    have hsB := simdV10To15Eq_step hsA ‹CalleeSavedPreserved _ _›; sym_branch hoom
    · simp only [beq_iff_eq] at hoom; simp only [hoom, ne_eq, not_true_eq_false, false_and]; exact reaches_contradict_false (by sep_cancel)
    · let aPtr := rb_ret.x0
      refine reaches_strip_alloc_pure (o := aPtr) (n := 17) (by sep_frame; exact Entails.rfl) fun haNe _ haBnd => ?_
      have ha_sp : ptsToUninit aPtr 17 = (ptsToUninit aPtr 16 ∗ ptsToUninit (aPtr + 16#64) 1) := ptsToUninit_add (m := 16) (n := 1) (by decide)
      refine reaches_apply_sub (Entails.of_eq ha_sp) (by sep_frame; exact Entails.rfl) ?_
      have heq43 : pl.atomAddr lanon_0e93aae8a0e82aa84a1b3de7af9ca450_43Atom.id =
          (shiftAtomPl pl decryptSignalAtom.id decWin1e08Atom.id 0x1e08).atomAddr lanon_0e93aae8a0e82aa84a1b3de7af9ca450_43AtomId :=
        (shiftAtomPl_atomAddr_ne pl decryptSignalAtom.id decWin1e08Atom.id lanon_0e93aae8a0e82aa84a1b3de7af9ca450_43AtomId 0x1e08 (by decide)).symm
      have heqb0 : pl.atomAddr libsignal_cli_ratchet_cst16_offb0Atom.id =
          (shiftAtomPl pl decryptSignalAtom.id decWin1e08Atom.id 0x1e08).atomAddr libsignal_cli_ratchet_cst16_offb0AtomId :=
        (shiftAtomPl_atomAddr_ne pl decryptSignalAtom.id decWin1e08Atom.id libsignal_cli_ratchet_cst16_offb0AtomId 0x1e08 (by decide)).symm
      rw [heq43] at h43_48 ⊢; rw [heqb0] at hb0_al hb0_48 ⊢
      have _ := hb0_al; have _ : ((shiftAtomPl pl decryptSignalAtom.id decWin1e08Atom.id 0x1e08).atomAddr lanon_0e93aae8a0e82aa84a1b3de7af9ca450_43AtomId).toNat + 16 ≤ 2 ^ 64 := by omega
      have _ : ((shiftAtomPl pl decryptSignalAtom.id decWin1e08Atom.id 0x1e08).atomAddr libsignal_cli_ratchet_cst16_offb0AtomId).toNat + 16 ≤ 2 ^ 64 := by omega
      sym_steps 18; exit_dec_sub pl ctx 0x1ec4#64; sym_bind_regs rC
      refine reaches_materialize_uninit (spF + 0x4f1#64) 15 (by sep_frame; exact Entails.rfl) fun pad15 hpad15 => ?_
      let str17 := leBytes128 (word128OfBytesLE lanon_0e93aae8a0e82aa84a1b3de7af9ca450_43Atom.bytes 0) ++ [0x64#8]
      have ha_full : (ptsTo (aPtr + 16#64) .full [0x64#8] ∗
          ptsTo aPtr .full (leBytes128 (word128OfBytesLE lanon_0e93aae8a0e82aa84a1b3de7af9ca450_43Atom.bytes 0))) = ptsTo aPtr .full str17 := by
        rw [AtomSep.sepConj_comm]; dsimp only [str17]
        exact (ptsTo_append (addr := aPtr) (bs1 := leBytes128 (word128OfBytesLE lanon_0e93aae8a0e82aa84a1b3de7af9ca450_43Atom.bytes 0)) (bs2 := [0x64#8]) (by simp)).symm
      let bs40 := leBytes64 17#64 ++ leBytes64 aPtr ++ leBytes64 17#64 ++ (2#8 :: pad15)
      have hpack40 : ∀ p : BitVec 64, (ptsToU64 (p + 8#64) .full 17#64 ∗ ptsToU64 (p + 16#64) .full aPtr ∗
            ptsToU64 (p + 24#64) .full 17#64 ∗ ptsTo (p + 32#64) .full (2#8 :: pad15)) = ptsTo (p + 8#64) .full bs40 := by
        intro p; dsimp only [bs40, ptsToU64]
        rw [List.append_assoc, List.append_assoc, ptsTo_append (addr := p + 8#64) (by simp [hpad15]),
            ptsTo_append (addr := (p + 8#64) + BitVec.ofNat 64 (leBytes64 17#64).length) (by simp [hpad15]),
            ptsTo_append (addr := ((p + 8#64) + BitVec.ofNat 64 (leBytes64 17#64).length) + BitVec.ofNat 64 (leBytes64 aPtr).length) (by simp [hpad15])]
        simp only [show (leBytes64 17#64).length = 8 by simp, show (leBytes64 aPtr).length = 8 by simp, BitVec.add_assoc, BitVec.reduceAdd]
      have h4d0_bs : (ptsTo (spF + 0x4d0#64) .full (leBytes128 (word128OfBytesLE libsignal_cli_ratchet_cst16_offb0Atom.bytes 0)) ∗
          ptsTo (spF + 0x4e0#64) .full (leBytes64 aPtr) ∗ ptsTo (spF + 0x4e8#64) .full (leBytes64 17#64) ∗
          ptsTo (spF + 0x4f0#64) .full [2#8] ∗ ptsTo (spF + 0x4f1#64) .full pad15) =
          (ptsToU64 (spF + 0x4d0#64) .full (speTagBaseWord + 24#64) ∗ ptsTo (spF + 0x4d8#64) .full bs40) := by
        have h16 : ptsTo (spF + 0x4d0#64) .full (leBytes128 (word128OfBytesLE libsignal_cli_ratchet_cst16_offb0Atom.bytes 0)) =
            (ptsToU64 (spF + 0x4d0#64) .full (speTagBaseWord + 24#64) ∗ ptsToU64 (spF + 0x4d8#64) .full 17#64) := by
          dsimp only [ptsToU64]
          rw [show leBytes128 (word128OfBytesLE libsignal_cli_ratchet_cst16_offb0Atom.bytes 0) = leBytes64 (speTagBaseWord + 24#64) ++ leBytes64 17#64 by decide,
              ptsTo_append (addr := spF + 0x4d0#64) (by simp), show (leBytes64 (speTagBaseWord + 24#64)).length = 8 by simp]
          simp only [BitVec.add_assoc, BitVec.reduceAdd]
        have h4f0 : (ptsTo (spF + 0x4f0#64) .full [2#8] ∗ ptsTo (spF + 0x4f1#64) .full pad15) = ptsTo (spF + 0x4f0#64) .full (2#8 :: pad15) := by
          simpa only [List.singleton_append, List.length_singleton, BitVec.add_assoc, BitVec.reduceAdd] using
            (ptsTo_append (addr := spF + 0x4f0#64) (bs1 := [2#8]) (bs2 := pad15) (by simp [hpad15])).symm
        have hp := hpack40 (spF + 0x4d0#64); simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp
        rw [h16, h4f0]; dsimp only [ptsToU64] at hp ⊢; rw [← hp]; sep_perm
      refine reaches_apply_sub (Entails.of_eq ha_full) (by sep_frame; exact Entails.rfl)
        (reaches_apply_sub (Entails.of_eq h4d0_bs) (by simp only [sepConj_assoc]; sep_frame; exact Entails.rfl) ?_)
      refine reaches_forget_decSpillSlots spF sretPtr localPtr smPtr msgVer32 (by sep_frame; exact Entails.rfl)
        (reaches_forget_decClosureEnv spF smPtr remotePtr
          (by dsimp (config := { failIfUnchanged := false }) only [DecClosureEnv, ptsToU8, ptsToU64]; simp only [sepConj_assoc]; sep_frame; exact Entails.rfl)
          (reaches_merge_uninit (spF + 0x500#64) 0xd0 0x28 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_))
      have hx25C : rC.x25 = speTagBaseWord + 24#64 := by dsimp only [rC]; decide
      have hx27C : rC.x27 = sretPtr := rfl; have hx28C : rC.x28 = spF + 0xc0#64 := rfl
      have hspC : rC.sp = spF := rfl; have hsC : SimdV10To15Eq rb0 rC := simdV10To15Eq_upd hsB; clear_value rC
      refine Reaches.mono_pre (by dsimp only [spF]; simp only [Nat.reduceAdd]; sep_cancel)
        (dec_err_tail_from_1ec4 m (pa := pa - mallocPhysCost 17) (sa := sa - mallocSlotsCost 17)
          (smPtr := smPtr) (remotePtr := remotePtr) (localPtr := localPtr)
          (sessPtr := sessPtr) (idPtr := idPtr) (curr := curr) (hasErr := hasErr)
          (Frame := ptsTo aPtr .full str17 ∗ m.Block aPtr 17 ∗ Frame)
          hpl hctx hrt hm hsp0 hf_le (by omega) hsret_al hsret_48 (by dsimp only [bs40]; simp [hpad15]) (by decide) (by decide) hspC hx25C hx27C hx28C hsC ?_)
      refine Entails.trans ?_ (hwand _ _ (Nat.le_refl _) (Nat.le_refl _))
      dsimp only [PollReadyVecResultOwn]; rw [← hpack40 sretPtr]
      have hvec17 : (ptsToU64 (sretPtr + 8#64) .full 17#64 ∗ ptsToU64 ((sretPtr + 8#64) + 8#64) .full aPtr ∗
          ptsToU64 ((sretPtr + 8#64) + 16#64) .full 17#64 ∗ ptsTo aPtr .full str17 ∗ m.Block aPtr 17) ⊢
          RustVecU8Own m.Block (sretPtr + 8#64) .full str17 := by
        dsimp only [RustVecU8Own]; refine Entails.trans ?_ (sepExists_intro _ 17); refine Entails.trans ?_ (sepExists_intro _ aPtr)
        have hd24 : (sretPtr + 8#64).toNat + 24 ≤ 2 ^ 64 := by bv_omega
        have hsl17 : str17.length = 17 := by dsimp only [str17]; simp
        have h17_ne : (17 : Nat) ≠ 0 := by decide
        rw [pure_eq_emp ⟨hd24, by simp [hsl17], by decide, haNe, haBnd⟩, emp_sepConj]
        simp only [h17_ne, ↓reduceIte, hsl17, Nat.sub_self, ptsToUninit_zero, emp_sepConj, BitVec.ofNat]; dsimp only [ptsToU64]; sep_perm
      have hspe : (ptsToU64 sretPtr .full (speTagBaseWord + 24#64) ∗ RustVecU8Own m.Block (sretPtr + 8#64) .full str17 ∗ ptsTo (sretPtr + 32#64) .full (2#8 :: pad15)) ⊢
          SignalProtocolErrorAnyOwn m.Block sretPtr .full :=
        spe_withString_own m.Block sretPtr 24 str17 (2#8 :: pad15) hsret_48 (by decide) (by simp [hpad15])
      refine Entails.trans (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm : _ ⊢
        (ptsToU64 sretPtr .full (speTagBaseWord + 24#64) ∗
          (ptsToU64 (sretPtr + 8#64) .full 17#64 ∗ ptsToU64 ((sretPtr + 8#64) + 8#64) .full aPtr ∗ ptsToU64 ((sretPtr + 8#64) + 16#64) .full 17#64 ∗ ptsTo aPtr .full str17 ∗ m.Block aPtr 17) ∗
          ptsTo (sretPtr + 32#64) .full (2#8 :: pad15)) ∗ m.Heap (pa - mallocPhysCost 17) (sa - mallocSlotsCost 17) ∗ Frame) ?_
      exact AtomSep.sepConj_mono_left _ (Entails.trans (sepConj_mono_right _ (AtomSep.sepConj_mono_left _ hvec17)) hspe)
  dsimp only [MaxLogOffCtx, DecSpillSlots]; sep_rw [peek_optSession_word0 m.Block spF curr]; sym_open_inv as ⟨cw0⟩
  refine reaches_with_decSub decWin1ae4Atom 0x1ae4 0x000 hpl hctx decWin1ae4Atom_ok rfl fun hsubA _ => ?_
  have _ := hsubA
  rw [← shiftAtomPl_symAddr_apply (pl := pl) (parentId := decryptSignalAtom.id) (subId := decWin1ae4Atom.id) (startOff := 0x1ae4) (sym := maxLogLevelFilterSym)]
  dsimp only [maxLogLevelFilterSym]; sym_steps 4; sym_branch hcw_neg1
  · sym_steps 1; sym_branch _hlogA; exit_dec_sub pl ctx 0x1d20#64; sym_bind_regs rD
    rw [shiftAtomPl_symAddr_apply]; sep_rw [sepImp_mp_swap (ptsToU64 (spF + 0x158#64) .full cw0) (OptSessionStructureOwn m.Block (spF + 0x158#64) .full curr)]
    have hx19D : rD.x19 = pageOf (pl.symAddr maxLogLevelFilterSym) := by dsimp only [rD, maxLogLevelFilterSym]; rw [shiftAtomPl_symAddr_apply]
    exact Reaches.mono_pre (by dsimp only [MaxLogOffCtx, maxLogLevelFilterSym, DecSpillSlots]; sep_perm) (hd20 rD rfl hx19D rfl rfl (simdV10To15Eq_upd (simdV10To15Eq_upd hsimd)))
  · sym_steps 1; sym_branch _hlogB; exit_dec_sub pl ctx 0x1d20#64; sym_bind_regs rD
    rw [shiftAtomPl_symAddr_apply]; sep_rw [sepImp_mp_swap (ptsToU64 (spF + 0x158#64) .full cw0) (OptSessionStructureOwn m.Block (spF + 0x158#64) .full curr)]
    have hx19D : rD.x19 = pageOf (pl.symAddr maxLogLevelFilterSym) := by dsimp only [rD, maxLogLevelFilterSym]; rw [shiftAtomPl_symAddr_apply]
    exact Reaches.mono_pre (by dsimp only [MaxLogOffCtx, maxLogLevelFilterSym, DecSpillSlots]; sep_perm) (hd20 rD rfl hx19D rfl rfl (simdV10To15Eq_upd (simdV10To15Eq_upd hsimd)))

end

section
attribute [local irreducible] RustVecVecU8Own SessionStructureOwn OptSessionStructureOwn SignalProtocolErrorAnyOwn

set_option maxHeartbeats 400000 in
theorem dec_ver_mismatch_at_07e0 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {abortPre : SepProp}
    (hproto : CliExtProtocol onExit pl ctx m F K pops abortPre)
    {rb0 rb : MachineRegs} {rem pa sa : Nat}
    {sretPtr smPtr remotePtr localPtr sessPtr idPtr : BitVec 64} {msgVer32 : BitVec 32}
    {curr : Option ProtoSessionData} {sd' : ProtoSessionData} {Frame Out : SepProp}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliRatchetDecryptLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3856 ≤ rb0.sp.toNat)
    (hrem : max 384 (max pops.callStack (96 + m.mallocStackNeed + m.freeStackNeed)) ≤ rem)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hpa : pops.callPhys + mallocPhysCost 17 ≤ pa) (hsa : pops.callSlots + mallocSlotsCost 17 ≤ sa)
    (hsp : rb.sp = rb0.sp - 3856#64) (hsimd : SimdV10To15Eq rb0 rb)
    (hwand : ∀ pa' sa', pa - (pops.callPhys + mallocPhysCost 17) ≤ pa' →
      sa - (pops.callSlots + mallocSlotsCost 17) ≤ sa' →
      PollReadyVecResultOwn m.Block sretPtr none ∗ m.Heap pa' sa' ∗ Frame ⊢ Out) :
    let spF := rb0.sp - 3856#64
    Reaches onExit (pl.atomAddr decryptSignalAtom.id + 0x07e0#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 48 ∗
        DecSpillSlots spF sretPtr localPtr smPtr msgVer32 ∗
        DecArgSlots spF pl smPtr remotePtr localPtr sessPtr idPtr ∗
        RustVecVecU8Own m.Block (spF + 0x140#64) .full [] ∗ OptSessionStructureOwn m.Block (spF + 0x158#64) .full curr ∗
        ptsToUninit (spF + 0x2b0#64) 0x50 ∗ DecWakerCtx spF pl ∗ ptsToUninit (spF + 0x318#64) 8 ∗
        ptsToUninit (spF + 0x320#64) 0x2b0 ∗ DecClosureEnv spF smPtr remotePtr ∗
        DecSpeVecOwn m.Block spF false ∗ ptsToUninit (spF + 0x610#64) 0x6b0 ∗
        SessionStructureOwn m.Block (spF + 0xcc0#64) .full sd' ∗ ptsToUninit (spF + 0xe18#64) 0x88 ∗
        DecSavedRegs (spF + 0xea0#64) rb0 ∗ m.Heap pa sa ∗ Frame)
      (DecExitPost rb0 rem Out) := by
  intro spF; have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have _ := hspF_al
  have h5f8_al : (spF + 0x5f8#64).toNat % 8 = 0 := by dsimp only [spF]; bv_omega
  have h5f8_16 : (spF + 0x5f8#64).toNat + 16 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have _ : 384 ≤ rem := by omega
  have _ : pops.callStack ≤ rem := by omega
  have _ : 96 + m.freeStackNeed ≤ rem := by omega
  have h610_sp := ptsToUninit_eq_segments (base := spF + 0x610#64) [8, 4, 36, 0x680] (by decide)
  dsimp only [UninitSegments, listNatSum] at h610_sp; simp only [BitVec.add_assoc, BitVec.reduceAdd] at h610_sp
  rw [h610_sp]; dsimp only [DecSpeVecOwn]
  refine reaches_with_decSub decWin07e0Atom 0x07e0 0x000 hpl hctx decWin07e0Atom_ok rfl fun hsub hven => ?_
  have _ := hsub; have _ := hven decWin07e0Atom.id 0x28; have _ := hven decWin07e0Atom.id 0x40; have _ := hven decWin07e0Atom.id 0x70
  have hr : rb = { rb with sp := spF } := by cases rb; dsimp only at hsp ⊢; rw [hsp]
  rw [hr]; sym_steps 10
  sym_call (liftDecAtomOk decWin07e0Atom 0x07e0 (closure0_atom_rd_ok hctx hproto.maxLogOff))
  have hs1 := simdV10To15Eq_step (simdV10To15Eq_upd hsimd) ‹CalleeSavedPreserved _ _›
  sym_steps 3; sym_branch _hne0; sym_steps 1
  have _ := h5f8_al; have _ := h5f8_16
  have _ : pops.callPhys ≤ pa := by omega
  have _ : pops.callSlots ≤ sa := by omega
  sym_call (liftDecSymOk decWin07e0Atom 0x07e0 (hproto.grow_one_spe_ok (spF + 0x5f8#64) 8#64 0 [] pa sa (by decide)))
  have hs2 := simdV10To15Eq_step hs1 ‹CalleeSavedPreserved _ _›
  sym_open_inv as ⟨newCap, newBufPtr, pa1, sa1, h0lt, hc63, h48_63, hbufNe, hbufAl, hbufBnd, hpa1, hsa1⟩
  have _ : newBufPtr.toNat + 48 ≤ 2 ^ 64 := by omega
  simp only [AtomSep.ptsTo_nil, emp_sepConj, Nat.sub_zero]; rw [show BitVec.ofNat 64 0 = 0#64 from rfl]
  refine reaches_forget_ptsTo_len (spF + 0x618#64) 4 rfl (by sep_frame; exact Entails.rfl)
    (reaches_merge_uninit (spF + 0x618#64) 4 36 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_)
  refine reaches_materialize_uninit (spF + 0x618#64) 40 (by sep_frame; exact Entails.rfl) fun pl40 hpl40 => ?_
  let bs48 := leBytes64 (speTagBaseWord + 6#64) ++ pl40
  have hbs48_len : bs48.length = 48 := by dsimp only [bs48]; simp [hpl40]
  have h610_48 : (ptsTo (spF + 0x610#64) .full (leBytes64 (speTagBaseWord + 6#64)) ∗ ptsTo (spF + 0x618#64) .full pl40) =
      (ptsToU128 (spF + 0x610#64) .full (word128OfBytesLE bs48 0) ∗
        ptsToU128 (spF + 0x620#64) .full (word128OfBytesLE (bs48.drop 16) 0) ∗
        ptsToU128 (spF + 0x630#64) .full (word128OfBytesLE (bs48.drop 32) 0)) := by
    have ha := (ptsTo_append (addr := spF + 0x610#64) (dq := .full) (bs1 := leBytes64 (speTagBaseWord + 6#64)) (bs2 := pl40) (by simp [hpl40])).symm
    rw [show (leBytes64 (speTagBaseWord + 6#64)).length = 8 by simp] at ha; simp only [BitVec.add_assoc, BitVec.reduceAdd] at ha
    rw [ha]; simpa only [BitVec.add_assoc, BitVec.reduceAdd] using split_ptsTo_48_u128 (spF + 0x610#64) hbs48_len
  have hbuf_sp : ptsToUninit newBufPtr (48 * newCap) =
      (ptsToUninit newBufPtr 32 ∗ ptsToUninit (newBufPtr + 32#64) 16 ∗ ptsToUninit (newBufPtr + 48#64) (48 * newCap - 48)) := by
    conv_lhs => rw [show 48 * newCap = 32 + (16 + (48 * newCap - 48)) by omega]
    rw [ptsToUninit_add (m := 32) (n := 16 + (48 * newCap - 48)) (by omega),
        ptsToUninit_add (addr := newBufPtr + 32#64) (m := 16) (n := 48 * newCap - 48) (by omega)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_apply_sub (Entails.of_eq h610_48) (by simp only [sepConj_assoc]; sep_frame; exact Entails.rfl) ?_
  rw [hbuf_sp]; sym_steps 7; rw [show (0#64 : BitVec 64) * BitVec.zeroExtend 64 (BitVec.truncate 32 48#64) = 0#64 by decide, BitVec.add_zero]; sym_steps 4
  sym_call (liftDecAtomOk decWin07e0Atom 0x07e0 (drop_glue_session_structure_rd_ok m (spF + 0xcc0#64) sd' pa1 sa1 hpl hctx hrt hm))
  have hs3 := simdV10To15Eq_step hs2 ‹CalleeSavedPreserved _ _›
  sep_rw [peek_empty_vecVec m.Block spF]; sym_open_inv as ⟨pb⟩; sym_steps 1
  exit_dec_sub pl ctx 0x0858#64; sym_bind_regs rOut; rw [← ptsToU128_pair_eq newBufPtr]
  sep_rw [sepImp_mp_swap (ptsToU64 (spF + 0x148#64) .full pb ∗ ptsToU64 (spF + 0x150#64) .full 0#64) (RustVecVecU8Own m.Block (spF + 0x140#64) .full [])]
  have hbuf_spe : (ptsToU128 newBufPtr .full (word128OfBytesLE bs48 0) ∗
      ptsToU128 (newBufPtr + 16#64) .full (word128OfBytesLE (bs48.drop 16) 0) ∗
      ptsToU128 (newBufPtr + 32#64) .full (word128OfBytesLE (bs48.drop 32) 0)) ⊢
      SignalProtocolErrorAnyOwn m.Block newBufPtr .full := by
    rw [← split_ptsTo_48_u128 newBufPtr hbs48_len]; dsimp only [bs48]
    rw [ptsTo_append (addr := newBufPtr) (dq := .full) (by simp [hpl40]), show (leBytes64 (speTagBaseWord + 6#64)).length = 8 by simp]
    exact spe_copy_tag_own m.Block newBufPtr 6 (by omega) (by decide) hpl40
  refine reaches_apply_sub hbuf_spe (by dsimp only [ptsToU128]; simp only [sepConj_assoc]; sep_frame; exact Entails.rfl) ?_
  have hspeVec : (ptsToU64 (spF + 0x5f8#64) .full (BitVec.ofNat 64 newCap) ∗
      ptsToU64 ((spF + 0x5f8#64) + 8#64) .full newBufPtr ∗ ptsToU64 (spF + 0x608#64) .full 1#64 ∗
      SignalProtocolErrorAnyOwn m.Block newBufPtr .full ∗
      ptsToUninit (newBufPtr + 48#64) (48 * newCap - 48) ∗ m.Block newBufPtr (48 * newCap)) ⊢
      DecSpeVecOwn m.Block spF true := by
    dsimp only [DecSpeVecOwn]; refine Entails.trans ?_ (sepExists_intro _ newCap); refine Entails.trans ?_ (sepExists_intro _ newBufPtr)
    rw [pure_eq_emp ⟨by omega, hc63, h48_63, hbufNe, hbufAl, hbufBnd⟩, emp_sepConj]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; dsimp only [ptsToU64]; sep_perm
  refine reaches_apply_sub hspeVec (by dsimp only [ptsToU64]; simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]; sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0x610#64) 16 rfl (by sep_frame; exact Entails.rfl)
    (reaches_forget_ptsTo_len (spF + 0x620#64) 16 rfl (by sep_frame; exact Entails.rfl)
      (reaches_forget_ptsTo_len (spF + 0x630#64) 16 rfl (by sep_frame; exact Entails.rfl) ?_))
  have hseg := ptsToUninit_eq_segments (base := spF + 0x610#64) [16, 16, 16, 0x680, 344, 0x88] (by decide)
  dsimp only [UninitSegments, listNatSum] at hseg; simp only [Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd] at hseg
  refine reaches_apply_sub (Entails.of_eq hseg.symm) (by sep_frame; exact Entails.rfl) ?_
  exact Reaches.mono_pre (by dsimp only [spF]; sep_perm)
    (dec_fail_from_0858 m (rb := rOut) (pa := pa1) (sa := sa1) (hasErr := true) (smPtr := smPtr) (remotePtr := remotePtr) (localPtr := localPtr)
      (sessPtr := sessPtr) (idPtr := idPtr) (msgVer32 := msgVer32) (curr := curr) (Frame := Frame)
      hpl hctx hproto.maxLogOff hrt hm hsp0 hf_le (by omega) hsret_al hsret_48
      (by omega) (by omega) rfl (simdV10To15Eq_upd hs3) fun pa2 sa2 hpa2 hsa2 => hwand pa2 sa2 (by omega) (by omega))

set_option maxHeartbeats 400000 in
theorem dec_try_err_at_1774 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {abortPre : SepProp} (hproto : CliExtProtocol onExit pl ctx m F K pops abortPre)
    {rb0 rb : MachineRegs} {rem pa sa : Nat} {sretPtr smPtr remotePtr localPtr sessPtr idPtr w0 : BitVec 64}
    {msgVer32 : BitVec 32} {curr : Option ProtoSessionData} {sdErr : ProtoSessionData} {bs40 : List (BitVec 8)} {Frame Out : SepProp}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliRatchetDecryptLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3856 ≤ rb0.sp.toNat)
    (hrem : max 384 (max pops.callStack (96 + m.mallocStackNeed + m.freeStackNeed)) ≤ rem)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hpa : pops.callPhys + mallocPhysCost 17 ≤ pa) (hsa : pops.callSlots + mallocSlotsCost 17 ≤ sa)
    (hw0 : IsNonReadyPollWord w0) (hl40 : bs40.length = 40)
    (hsp : rb.sp = rb0.sp - 3856#64) (hx8 : rb.x8 = w0) (hsimd : SimdV10To15Eq rb0 rb)
    (hwand : ∀ pa' sa', pa - (pops.callPhys + mallocPhysCost 17) ≤ pa' →
      sa - (pops.callSlots + mallocSlotsCost 17) ≤ sa' →
      PollReadyVecResultOwn m.Block sretPtr none ∗ m.Heap pa' sa' ∗ Frame ⊢ Out) :
    let spF := rb0.sp - 3856#64
    Reaches onExit (pl.atomAddr decryptSignalAtom.id + 0x1774#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 48 ∗
        DecSpillSlots spF sretPtr localPtr smPtr msgVer32 ∗
        DecArgSlots spF pl smPtr remotePtr localPtr sessPtr idPtr ∗
        RustVecVecU8Own m.Block (spF + 0x140#64) .full [] ∗ OptSessionStructureOwn m.Block (spF + 0x158#64) .full curr ∗
        ptsToUninit (spF + 0x2b0#64) 0x50 ∗ DecWakerCtx spF pl ∗ ptsToUninit (spF + 0x318#64) 8 ∗
        ptsToUninit (spF + 0x320#64) 0x1b0 ∗ ptsToU64 (spF + 0x4d0#64) .full w0 ∗
        ptsTo (spF + 0x4d8#64) .full bs40 ∗
        (if w0 == 0x8000000000000017#64 then emp
         else (ptsToU64 (spF + 0x4d0#64) .full w0 ∗ ptsTo (spF + 0x4d8#64) .full bs40) -∗
           SignalProtocolErrorAnyOwn m.Block (spF + 0x4d0#64) .full) ∗
        ptsToUninit (spF + 0x500#64) 0xd0 ∗ DecClosureEnv spF smPtr remotePtr ∗
        DecSpeVecOwn m.Block spF false ∗ ptsToUninit (spF + 0x610#64) 0x6b0 ∗
        SessionStructureOwn m.Block (spF + 0xcc0#64) .full sdErr ∗ ptsToUninit (spF + 0xe18#64) 0x88 ∗
        DecSavedRegs (spF + 0xea0#64) rb0 ∗ m.Heap pa sa ∗ Frame)
      (DecExitPost rb0 rem Out) := by
  intro spF; have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have _ := hspF_al; have _ : 384 ≤ rem := by omega
  have _ : pops.callStack ≤ rem := by omega
  have _ : 96 + m.freeStackNeed ≤ rem := by omega
  dsimp only [DecSpillSlots]
  refine reaches_with_decSub decWin171cAtom 0x171c 0x058 hpl hctx decWin171cAtom_ok rfl fun hsub hven => ?_
  have _ := hsub; have _ := hven decWin171cAtom.id 0xa4; have _ := hven decWin171cAtom.id 0xbc
  have hr : rb = { rb with sp := spF, x8 := w0 } := by cases rb; dsimp only at hsp hx8 ⊢; rw [hsp, hx8]
  rw [hr]; sym_steps 6; sym_branch hdup23
  · exit_dec_sub pl ctx 0x1ebc#64; rw [hdup23]; simp only [↓reduceIte, emp_sepConj]
    have hw23 : w0 = speTagBaseWord + BitVec.ofNat 64 23 := beq_iff_eq.mp hdup23
    refine reaches_with_decSub decWin1e08Atom 0x1e08 0x0b4 hpl hctx decWin1e08Atom_ok rfl fun hsubE hvenE => ?_
    have _ := hsubE; have _ := hvenE decWin1e08Atom.id 0xb8; sym_steps 1
    sym_call (liftDecAtomOk decWin1e08Atom 0x1e08 (drop_glue_session_structure_rd_ok m (spF + 0xcc0#64) sdErr pa sa hpl hctx hrt hm))
    have hs1 := simdV10To15Eq_step (simdV10To15Eq_upd hsimd) ‹CalleeSavedPreserved _ _›
    exit_dec_sub pl ctx 0x1ec4#64; sym_bind_regs rC
    refine reaches_forget_decSpillSlots spF sretPtr localPtr smPtr msgVer32
      (by dsimp only [DecSpillSlots]; simp only [sepConj_assoc]; sep_frame; exact Entails.rfl)
      (reaches_forget_decClosureEnv spF smPtr remotePtr (by sep_frame; exact Entails.rfl) ?_)
    have hseg1 := ptsToUninit_eq_segments (base := spF + 0x500#64) [0xd0, 0x28] (by decide)
    have hseg2 := ptsToUninit_eq_segments (base := spF + 0x610#64) [0x6b0, 344, 0x88] (by decide)
    dsimp only [UninitSegments, listNatSum] at hseg1 hseg2; simp only [Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd] at hseg1 hseg2
    refine reaches_apply_sub (Entails.of_eq hseg1.symm) (by sep_frame; exact Entails.rfl)
      (reaches_apply_sub (Entails.of_eq hseg2.symm) (by sep_frame; exact Entails.rfl) ?_)
    have hspC : rC.sp = spF := rfl; have hx25C : rC.x25 = w0 := by dsimp only [rC]; rw [hw23]; decide
    have hx27C : rC.x27 = sretPtr := rfl; have hx28C : rC.x28 = spF + 0xc0#64 := rfl
    have hsC : SimdV10To15Eq rb0 rC := simdV10To15Eq_upd hs1; clear_value rC
    refine Reaches.mono_pre (by dsimp only [spF]; sep_cancel)
      (dec_err_tail_from_1ec4 m (smPtr := smPtr) (remotePtr := remotePtr) (localPtr := localPtr)
        (sessPtr := sessPtr) (idPtr := idPtr) (curr := curr) (hasErr := false) (Frame := Frame)
        hpl hctx hrt hm hsp0 hf_le (by omega) hsret_al hsret_48 hl40 hw0.1 hw0.2 hspC hx25C hx27C hx28C hsC ?_)
    refine Entails.trans ?_ (hwand pa sa (by omega) (by omega))
    dsimp only [PollReadyVecResultOwn]; rw [hw23]
    exact AtomSep.sepConj_mono_left _ (spe_copy_tag_own m.Block sretPtr 23 hsret_48 (by decide) hl40)
  · rw [hdup23]; simp only [Bool.false_eq_true, ↓reduceIte]
    have h5f8_al : (spF + 0x5f8#64).toNat % 8 = 0 := by dsimp only [spF]; bv_omega
    have h5f8_16 : (spF + 0x5f8#64).toNat + 16 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
    let bs48_0 := leBytes64 w0 ++ bs40
    have hbs48_0 : bs48_0.length = 48 := by dsimp only [bs48_0]; simp [hl40]
    have h4d0_sp : (ptsToU64 (spF + 0x4d0#64) .full w0 ∗ ptsTo (spF + 0x4d8#64) .full bs40) =
        (ptsToU128 (spF + 0x4d0#64) .full (word128OfBytesLE bs48_0 0) ∗
          ptsToU128 (spF + 0x4e0#64) .full (word128OfBytesLE (bs48_0.drop 16) 0) ∗
          ptsToU128 (spF + 0x4f0#64) .full (word128OfBytesLE (bs48_0.drop 32) 0)) := by
      dsimp only [ptsToU64, bs48_0]
      have ha := (ptsTo_append (addr := spF + 0x4d0#64) (dq := .full) (bs1 := leBytes64 w0) (bs2 := bs40) (by simp [hl40])).symm
      rw [show (leBytes64 w0).length = 8 by simp] at ha; simp only [BitVec.add_assoc, BitVec.reduceAdd] at ha
      rw [ha]; simpa only [bs48_0, BitVec.add_assoc, BitVec.reduceAdd] using split_ptsTo_48_u128 (spF + 0x4d0#64) hbs48_0
    have h610_sp := ptsToUninit_eq_segments (base := spF + 0x610#64) [0x550, 16, 16, 16, 0x130] (by decide)
    dsimp only [UninitSegments, listNatSum] at h610_sp; simp only [BitVec.add_assoc, BitVec.reduceAdd] at h610_sp
    refine reaches_apply_sub (Entails.of_eq h4d0_sp) (by simp only [sepConj_assoc]; sep_frame; exact Entails.rfl) ?_
    rw [h610_sp]; dsimp only [DecSpeVecOwn, DecClosureEnv]; sym_steps 12
    sym_call (liftDecAtomOk decWin171cAtom 0x171c (closure0_atom_rd_ok hctx hproto.maxLogOff))
    have hs1 := simdV10To15Eq_step (simdV10To15Eq_upd hsimd) ‹CalleeSavedPreserved _ _›
    sym_steps 3; sym_branch _hne0; sym_steps 1
    have _ := h5f8_al; have _ := h5f8_16
    have _ : pops.callPhys ≤ pa := by omega
    have _ : pops.callSlots ≤ sa := by omega
    sym_call (liftDecSymOk decWin171cAtom 0x171c (hproto.grow_one_spe_ok (spF + 0x5f8#64) 8#64 0 [] pa sa (by decide)))
    have hs2 := simdV10To15Eq_step hs1 ‹CalleeSavedPreserved _ _›
    sym_open_inv as ⟨newCap, newBufPtr, pa1, sa1, h0lt, hc63, h48_63, hbufNe, hbufAl, hbufBnd, hpa1, hsa1⟩
    have _ : newBufPtr.toNat + 48 ≤ 2 ^ 64 := by omega
    simp only [AtomSep.ptsTo_nil, emp_sepConj, Nat.sub_zero]; rw [show BitVec.ofNat 64 0 = 0#64 from rfl]
    have hrepack4d0 : (ptsToU128 (spF + 0x4d0#64) .full (word128OfBytesLE bs48_0 0) ∗
        ptsToU128 (spF + 0x4e0#64) .full (word128OfBytesLE (bs48_0.drop 16) 0) ∗
        ptsToU128 (spF + 0x4f0#64) .full (word128OfBytesLE (bs48_0.drop 32) 0) ∗
        ((ptsToU64 (spF + 0x4d0#64) .full w0 ∗ ptsTo (spF + 0x4d8#64) .full bs40) -∗
          SignalProtocolErrorAnyOwn m.Block (spF + 0x4d0#64) .full)) ⊢
        SignalProtocolErrorAnyOwn m.Block (spF + 0x4d0#64) .full := by
      rw [← sepConj_assoc, ← sepConj_assoc, sepConj_assoc (ptsToU128 _ _ _), h4d0_sp.symm]; exact sepImp_mp_swap _ _
    refine reaches_apply_sub hrepack4d0 (by dsimp only [ptsToU128]; simp only [sepConj_assoc]; sep_frame; exact Entails.rfl) ?_
    sep_rw [relocAt_of_relocHead (relocHead_speAny m.Block) (by decide) (spF + 0x4d0#64) newBufPtr (by omega)]
    sym_open_inv as ⟨bs48, hbs48⟩
    have h4d0_u128 : ptsTo (spF + 0x4d0#64) .full bs48 =
        (ptsToU128 (spF + 0x4d0#64) .full (word128OfBytesLE bs48 0) ∗
          ptsToU128 (spF + 0x4e0#64) .full (word128OfBytesLE (bs48.drop 16) 0) ∗
          ptsToU128 (spF + 0x4f0#64) .full (word128OfBytesLE (bs48.drop 32) 0)) := by
      simpa only [BitVec.add_assoc, BitVec.reduceAdd] using split_ptsTo_48_u128 (spF + 0x4d0#64) hbs48
    have hbuf_sp : ptsToUninit newBufPtr (48 * newCap) =
        (ptsToUninit newBufPtr 32 ∗ ptsToUninit (newBufPtr + 32#64) 16 ∗ ptsToUninit (newBufPtr + 48#64) (48 * newCap - 48)) := by
      conv_lhs => rw [show 48 * newCap = 32 + (16 + (48 * newCap - 48)) by omega]
      rw [ptsToUninit_add (m := 32) (n := 16 + (48 * newCap - 48)) (by omega),
          ptsToUninit_add (addr := newBufPtr + 32#64) (m := 16) (n := 48 * newCap - 48) (by omega)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
    rw [h4d0_u128, hbuf_sp]; sym_steps 9; rw [show (0#64 : BitVec 64) * BitVec.zeroExtend 64 (BitVec.truncate 32 48#64) = 0#64 by decide, BitVec.add_zero]; sym_steps 3; sym_branch _heq2; exit_dec_sub pl ctx 0x084c#64
    refine reaches_with_decSub decWin07e0Atom 0x07e0 0x06c hpl hctx decWin07e0Atom_ok rfl fun hsubD hvenD => ?_
    have _ := hsubD; have _ := hvenD decWin07e0Atom.id 0x70; sym_steps 1
    sym_call (liftDecAtomOk decWin07e0Atom 0x07e0 (drop_glue_session_structure_rd_ok m (spF + 0xcc0#64) sdErr pa1 sa1 hpl hctx hrt hm))
    have hs3 := simdV10To15Eq_step (simdV10To15Eq_upd hs2) ‹CalleeSavedPreserved _ _›
    sep_rw [peek_empty_vecVec m.Block spF]; sym_open_inv as ⟨pb⟩; sym_steps 1
    exit_dec_sub pl ctx 0x0858#64; sym_bind_regs rOut; rw [← ptsToU128_pair_eq newBufPtr]
    sep_rw [sepImp_mp_swap (ptsToU64 (spF + 0x148#64) .full pb ∗ ptsToU64 (spF + 0x150#64) .full 0#64) (RustVecVecU8Own m.Block (spF + 0x140#64) .full [])]
    have hnew_spe : (ptsTo newBufPtr .full (leBytes128 (word128OfBytesLE bs48 0)) ∗
        ptsTo (newBufPtr + 16#64) .full (leBytes128 (word128OfBytesLE (bs48.drop 16) 0)) ∗
        ptsTo (newBufPtr + 32#64) .full (leBytes128 (word128OfBytesLE (bs48.drop 32) 0)) ∗
        (ptsTo newBufPtr .full bs48 -∗ SignalProtocolErrorAnyOwn m.Block newBufPtr .full)) ⊢
        SignalProtocolErrorAnyOwn m.Block newBufPtr .full := by
      have hp := (split_ptsTo_48_u128 newBufPtr hbs48).symm; dsimp only [ptsToU128] at hp
      rw [← sepConj_assoc, ← sepConj_assoc, sepConj_assoc (ptsTo newBufPtr _ _), hp]; exact sepImp_mp_swap _ _
    refine reaches_apply_sub hnew_spe (by dsimp only [ptsToU128]; simp only [sepConj_assoc]; sep_frame; exact Entails.rfl) ?_
    have hspeVec : (ptsToU64 (spF + 0x5f8#64) .full (BitVec.ofNat 64 newCap) ∗
        ptsToU64 ((spF + 0x5f8#64) + 8#64) .full newBufPtr ∗ ptsToU64 (spF + 0x608#64) .full 1#64 ∗
        SignalProtocolErrorAnyOwn m.Block newBufPtr .full ∗
        ptsToUninit (newBufPtr + 48#64) (48 * newCap - 48) ∗ m.Block newBufPtr (48 * newCap)) ⊢
        DecSpeVecOwn m.Block spF true := by
      dsimp only [DecSpeVecOwn]; refine Entails.trans ?_ (sepExists_intro _ newCap); refine Entails.trans ?_ (sepExists_intro _ newBufPtr)
      rw [pure_eq_emp ⟨by omega, hc63, h48_63, hbufNe, hbufAl, hbufBnd⟩, emp_sepConj]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]; dsimp only [ptsToU64]; sep_perm
    refine reaches_apply_sub hspeVec (by dsimp only [ptsToU64]; simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]; sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo_len (spF + 0x4d0#64) 16 rfl (by sep_frame; exact Entails.rfl)
      (reaches_forget_ptsTo_len (spF + 0x4e0#64) 16 rfl (by sep_frame; exact Entails.rfl)
        (reaches_forget_ptsTo_len (spF + 0x4f0#64) 16 rfl (by sep_frame; exact Entails.rfl)
          (reaches_forget_ptsTo_len (spF + 0xb60#64) 16 rfl (by sep_frame; exact Entails.rfl)
            (reaches_forget_ptsTo_len (spF + 0xb70#64) 16 rfl (by sep_frame; exact Entails.rfl)
              (reaches_forget_ptsTo_len (spF + 0xb80#64) 16 rfl (by sep_frame; exact Entails.rfl) ?_)))))
    have hseg1 := ptsToUninit_eq_segments (base := spF + 0x320#64) [0x1b0, 16, 16, 16, 0xd0] (by decide)
    have hseg2 := ptsToUninit_eq_segments (base := spF + 0x610#64) [0x550, 16, 16, 16, 0x130, 344, 0x88] (by decide)
    dsimp only [UninitSegments, listNatSum] at hseg1 hseg2; simp only [Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd] at hseg1 hseg2
    refine reaches_apply_sub (Entails.of_eq hseg1.symm) (by sep_frame; exact Entails.rfl)
      (reaches_apply_sub (Entails.of_eq hseg2.symm) (by sep_frame; exact Entails.rfl) ?_)
    exact Reaches.mono_pre (by dsimp only [spF, DecSpillSlots, DecClosureEnv, ptsToU64, ptsToU32, ptsToU8]; sep_perm)
      (dec_fail_from_0858 m (rb := rOut) (pa := pa1) (sa := sa1) (hasErr := true) (smPtr := smPtr) (remotePtr := remotePtr) (localPtr := localPtr)
        (sessPtr := sessPtr) (idPtr := idPtr) (msgVer32 := msgVer32) (curr := curr) (Frame := Frame)
        hpl hctx hproto.maxLogOff hrt hm hsp0 hf_le (by omega) hsret_al hsret_48
        (by omega) (by omega) rfl (simdV10To15Eq_upd hs3) fun pa2 sa2 hpa2 hsa2 => hwand pa2 sa2 (by omega) (by omega))

end

end LibsignalBinary.Proofs.Cli.RatchetDecrypt3a
