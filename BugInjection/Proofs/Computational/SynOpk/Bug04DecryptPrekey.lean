/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Computational.PrekeyReject.MdpKit -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0 -- proof-setup: allow-public-import
public import BugInjection.Proofs.Computational.SynOpk.Bug04DecryptPrekey1
import BugInjection.Proofs.Computational.SynOpk.Bug04DecryptPrekey2
public import LibsignalBinary.Proofs.Runtime.Defs
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Cli.ExtDepsPlacement
import LibsignalBinary.Proofs.Cli.ExtDepsTypes
import LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol1
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol2
import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs
import LibsignalBinary.Proofs.Cli.LinkBudgets
import LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom
import LibsignalBinary.Proofs.Cli.RatchetDefs
import LibsignalBinary.Proofs.Cli.RatchetClone0
import LibsignalBinary.Proofs.Cli.RatchetDrop1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt3
import LibsignalBinary.Proofs.Cli.SmallClonePool1
import LibsignalBinary.Proofs.Cli.SmallClonePool3
import LibsignalBinary.Proofs.Cli.HandshakeBase
import LibsignalBinary.Proofs.Cli.HandshakeClone0
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3a1
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3b1
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront1
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2a
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyOuter
import LibsignalBinary.Proofs.Cli.MainBridge8

/-!
# Mutated `decrypt_prekey` Stages 3–4 & Top-Level Contract for `Synthetic/Bug04`

Completes the VDec proof for `Synthetic/Bug04` (`synthetic-keep-opk`), composing Stages 1–2
(`Bug04DecryptPrekey1`/`2`) with Stages 3–4 (including the **skipped `remove_pre_key`**
mutation) and wrapping `b04_outer_decrypt_prekey_536_ok`.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 20000

public section

namespace BugInjection.Proofs.Computational.SynOpk.Bug04DecryptPrekey

open LibsignalBinary.Proofs.Runtime.Defs (openatCap)
open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved AbiCallOk
  CodeAtomLoaded RODataAtomLoaded StackBelow Reaches emp regsOwn
  ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToU128 ptsToUninit fdCredit fsEntries
  emp_sepConj sepConj_emp sepConj_mono_left sepConj_mono_right sepConj_elim_right
  sepExists_intro sepExists_mono pure_sepConj_intro_left ptsTo_append
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (
  memcpyAtom memcpyUninitSpec memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
)
open VerifiedLibraries.RustStd (
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
)
open CryptoGames.LibsignalSession (PrivateKey KeyPair IdentityKey)
open CryptoGames.LibsignalSessionApi (KyberPayload PreKeySignalMessage)
open CryptoVerification.RecordCodecs (SignedPreKeyRecordStructure PreKeyRecord)
open CryptoVerification.SignalSession (realCrypto realPqxdhPrims)
open LibsignalBinary.Generated.Cli (
  cst8Atom
  lanon_003f00a79e91920624d59726495b7b90_46Atom
  lanon_003f00a79e91920624d59726495b7b90_47Atom
  lanon_003f00a79e91920624d59726495b7b90_48Atom
  lanon_003f00a79e91920624d59726495b7b90_49Atom
  lanon_003f00a79e91920624d59726495b7b90_51Atom
)
open LibsignalBinary.Proofs.Runtime.Spec (
  RuntimePlacement RuntimeLoadedCtx RuntimeSatisfiesModule
)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_no_alloc_shim_in_runtime_ctx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord resultOkNeg2Word RustVecU8Own RustVecU8SliceOwn RustVecVecU8Own
  ProtoChainData ProtoChainOwn VecProtoChainOwn OptProtoChainOwn OptPendingPreKeyOwn
  OptPendingKyberOwn ProtoSessionData SessionStructureOwn OptSessionStructureOwn
  SessionRecordRawOwn
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (MaxLogOffCtx)
open LibsignalBinary.Proofs.Protocol.DropGlue (
  dropGlueSessionStructureSpec dropGlueSessionStructureSpec_frameX16
  dropGlueSessionStructureSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.Coins (CoinsState)
open LibsignalBinary.Proofs.Cli.HrmSpecs (DirChanges handshakeDecryptPrekeySpec)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (handshakeDecryptPrekeySym)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (
  addressTextBytes decimalBytes CliAddressOwn PreKeySignalMessageOwn
  PollReadyUnitResultOwn PollReadyVecResultOwn DirOwn CliHwStorageInv
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (curveKeyPairDecode)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 (
  kemKeyPairOpt isSameAccountBool cliAddressOwn_to_protocolAddressOwn
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol2 (
  setSessionStateRawSpec_frameX16 setSessionStateRawSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliExtProtocol)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (
  sessionStoreVtAtom identityStoreVtAtom kyberPreKeyStoreVtAtom
  saveIdentityFutVtAtom markKyberPreKeyUsedFutVtAtom storeSessionFutVtAtom
  StoresTraitVtablesLoaded noopRetSpec_frameX16 noopRetSpec_frameX30
  dirUpsert DirValidRead identitiesDirBytes oneTimeKyberDirBytes lastResortKyberDirBytes
  baseKeysSuffixBytes evalPeerIdentity evalGetSignedPreKey evalGetKyberPreKey evalGetPreKey
  evalGetIdentityKeyPair evalGetLocalRegId evalMarkKyberUsed PollReadyBoolResultOwn
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs (
  saveIdentitySpec markKyberPreKeyUsedSpec storeSessionSpec boxed32Ptr3TraitSpec
  saveIdentityPollSpec markKyberPreKeyUsedPollSpec storeSessionPollSpec
  boxed32Ptr3TraitSpec_frameX16 boxed32Ptr3TraitSpec_frameX30
  markKyberPreKeyUsedSpec_frameX16 markKyberPreKeyUsedSpec_frameX30
  saveIdentityPollSpec_frameX16 saveIdentityPollSpec_frameX30
  markKyberPreKeyUsedPollSpec_frameX16 markKyberPreKeyUsedPollSpec_frameX30
  storeSessionPollSpec_frameX16 storeSessionPollSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliExtStoresSpqr)
open LibsignalBinary.Proofs.Cli.LinkBudgets (cliStoresSpqrOps)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (shiftAtomPl)
open LibsignalBinary.Proofs.Cli.RatchetDefs (
  amortizedProtoChainClonePhys amortizedProtoChainCloneSlots
  amortizedSessionClonePhysCost amortizedSessionCloneSlotsCost
  ProtoChainCloneBounded mallocPhysCost_le_linear mallocSlotsCost_le_const
)
open LibsignalBinary.Proofs.Cli.RatchetClone0 (pure_eq_emp ptsToU64_pair_eq)
open LibsignalBinary.Proofs.Cli.RatchetDrop1 (
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  dealloc_no_refund_in_rt_ctx reaches_forget_vecHdr24
)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (
  relocAt_of_relocHead relocHead_sessionStructure leBytes128_word128_exact reaches_blr_call
)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt3 (
  readSlice_zero_leBytes128_pair word128OfBytesLE_leBytes128_pair_0
  word128OfBytesLE_leBytes128_pair_16 ptsToU128_pair_eq reaches_apply_sub
  sessionStructure_peek_cap
)
open LibsignalBinary.Proofs.Cli.SmallClonePool1 (SMALL_POOL_ENTRY_PHYS SMALL_POOL_ENTRY_SLOTS)
open LibsignalBinary.Proofs.Cli.SmallClonePool3 (
  amortizedProtoChainCloneSpec_frameX16 amortizedProtoChainCloneSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.HandshakeBase (reaches_pure_4th)
open LibsignalBinary.Proofs.Cli.HandshakeClone0 (
  reaches_mat_uninit ofNat64_toNat ofNat64_eq_zero_iff ofNat64_add_one_ne_zero
  reaches_strip_alloc_pure reloc_vecU8 reloc_protoChain
  ClonedVecParts max_malloc_req_lt_pow63 alloc_u8_pure memcpy_u8_pure
)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0 (
  TryDecryptWithStateBounded tryDecryptWithStateSpec tryDecryptWithStateSpec_frameX16
  tryDecryptWithStateSpec_frameX30 tryDecryptPhysCost tryDecryptSlotsCost tryDecryptStackNeed
  evalTryDecryptWithState
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0 (
  MdpSavedRegs SimdV10To15Eq simdV10To15Eq_step BoxedFutRawOwn
  boxedFut32Ptr3_to_raw boxedFut32MarkKyber_to_raw evalTryDecryptWithState_dev32_eq
  handshakeDecPrekeyPhys handshakeDecPrekeySlots handshakeDecPrekeyStack
  tryDecryptPhysCost_le_linear tryDecryptSlotsCost_le_const handshakeProcessPrekeyEval
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1 (
  MdpArgs simdV10To15Eq_upd split_tail40_for_exit
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a (
  MdpArgsBlock regIdWord ptsToU32_regIds_eq Words96At
  readSlice8_leBytes32_pair word32_leBytes32_pair_0 word32_leBytes32_pair_4
  reaches_forget_at unpack_rustVecU8_nonempty repack_vec_nonempty
  protoChain_peek_cap pksm_peek_msgVer ClonedOptPpkParts ClonedOptPkpParts
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3a1 (
  reaches_forget_argsBlock repack_tail36_3558
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3b1 (split_vec24_4_16_4)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront1 (
  regs_eq_of_fields readSlice16_leBytes64_pair word64_leBytes64_pair_0
  word64_leBytes64_pair_8 reaches_pers_extract reaches_bupd_sub
  reaches_with_fut_vt sepImp_mp_swap
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2a (MdpPko20Match)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyOuter (
  MdpWakerCtxOwn MdpEnvOwn messageDecryptPrekeyClosureStack
)
open BugInjection.Proofs.Computational.PrekeyReject.MdpKit (
  mdp_small_malloc_phys mdp_vt_save_id mdp_vt_mark_kpk mdp_vt_store_session
  mdp_with_maxLog mdp_free_stack mdp_simd_after_call
  cliAddressOwn_split_ref cliAddressOwn_of_ref repack_pksm_own repack_pksm_addrs
  split_pko20_16_4 split_pko20_words5 join_bool_tail40 tail40_words
  unpack_rustVecU8_cap_nonempty repack_vec_cap_nonempty reloc_sc_split_104
  repack_empty_rc_vec mul24_shift_eq restore_ss_cap_wand
  pack_optPendingPreKey_none pack_optPendingKyber_none empty_rc_vec_wand
  repack_freshBob_sessionRecordRaw freshBob_clone_costs
  mat_u64_eq mat_u32_eq mat_u32_pair_eq
  reaches_forget_poll48_split reaches_forget_vec24_split reaches_forget_pair128_u32
  mdp_deser_bounded_of_load_none
  mdp_nat_le_of_add mdp_nat_sub_step mdp_nat_sub_trans mdp_nat_sub_le_of_le
  mdp_clone_split_budgets mdp_v3_closure_stacks
)
open BugInjection.Proofs.Computational.SynOpk.Ops (synOpkProtocolOps)
open BugInjection.Proofs.Computational.SynOpk.MdpCommon (
  SynOpkPool SynOpkPoolFor memcpy_uninit_of_code
  reaches_with_sub liftSubSymOk liftSubAtomOk pack_cloned_ss
)
open BugInjection.Proofs.Computational.SynOpk.Bug04Witness (
  bug04DecPrekeyDom bug04DecPrekeyEval bug04Hops
)
open BugInjection.Proofs.Computational.SynOpk.Bug04Atoms (
  bug04OuterAtom bug04MdpAtom bug04WakerVtId bug04TryDecryptId bug04ChainCloneId bug04DropSsId
  bug04DropSpeAtom bug04DropSpeJtAtom bug04DropPpiAtom
  bug04Cst16Off20Atom bug04Cst16Off30Atom bug04Lanon89Atom
  b04Win0000Atom b04Win0000Atom_ok b04Win01e0Atom b04Win01e0Atom_ok
  b04Win0398Atom b04Win0398Atom_ok b04Win0680Atom b04Win0680Atom_ok
  b04Win1488Atom b04Win1488Atom_ok b04Win1720Atom b04Win1720Atom_ok
  b04Win1898Atom b04Win1898Atom_ok b04Win19a0Atom b04Win19a0Atom_ok
  b04Win1c0cAtom b04Win1c0cAtom_ok b04Win3354Atom b04Win3354Atom_ok
  b04Win3460Atom b04Win3460Atom_ok
)
open BugInjection.Proofs.Computational.SynOpk.Bug04DecryptPrekey1 (
  B04MdpArgsValid b04MdpClosureSpecFor
  b04_outer_decrypt_prekey_536_ok b04_stage1_load_trust_promote_ok
)
open BugInjection.Proofs.Computational.SynOpk.Bug04DecryptPrekey2 (
  b04_stage2a_spk_ok b04_stage2b_kpk_ok b04_stage2c_opk_ok
  b04_stage2d_id_ok b04_stage2e_bob_ok b04_stage2f_reg_promote_ok
)

attribute [local irreducible]
  CliHwStorageInv mallocPhysCost mallocSlotsCost RuntimeLoadedCtx
  handshakeDecPrekeyPhys handshakeDecPrekeySlots

attribute [local simp]
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
  amortizedProtoChainCloneSpec_frameX16 amortizedProtoChainCloneSpec_frameX30
  tryDecryptWithStateSpec_frameX16 tryDecryptWithStateSpec_frameX30
  setSessionStateRawSpec_frameX16 setSessionStateRawSpec_frameX30
  dropGlueSessionStructureSpec_frameX16 dropGlueSessionStructureSpec_frameX30
  noopRetSpec_frameX16 noopRetSpec_frameX30
  boxed32Ptr3TraitSpec_frameX16 boxed32Ptr3TraitSpec_frameX30
  markKyberPreKeyUsedSpec_frameX16 markKyberPreKeyUsedSpec_frameX30
  saveIdentityPollSpec_frameX16 saveIdentityPollSpec_frameX30
  markKyberPreKeyUsedPollSpec_frameX16 markKyberPreKeyUsedPollSpec_frameX30
  storeSessionPollSpec_frameX16 storeSessionPollSpec_frameX30
  readSlice_zero_leBytes128_pair word128OfBytesLE_leBytes128_pair_0
  word128OfBytesLE_leBytes128_pair_16
  readSlice8_leBytes32_pair word32_leBytes32_pair_0 word32_leBytes32_pair_4
  readSlice16_leBytes64_pair word64_leBytes64_pair_0 word64_leBytes64_pair_8

/-! ## 1. `b04_ret_3460` Epilogue -/

private theorem b04_ret_3460 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (a : MdpArgs)
    {rb0 rb : MachineRegs} {rem : Nat} {pt vecBs24 tail16 : List (BitVec 8)}
    {Frame Out : SepProp}
    (hmdp : ctx ⊢ CodeAtomLoaded bug04MdpAtom pl)
    (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (ha : B04MdpArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3280 ≤ rb0.sp.toNat)
    (hvec24 : vecBs24.length = 24) (ht16 : tail16.length = 16)
    (hsp : rb.sp = rb0.sp - 0xcd0#64) (hx19 : rb.x19 = a.futPtr)
    (hw22 : rb.x22.truncate 32 = word32OfBytesLE vecBs24 0)
    (hx23 : rb.x23 = resultOkNeg2Word) (hx25 : rb.x25 = a.pollSretPtr)
    (hx26 : rb.x26 = (rb0.sp - 0xcd0#64) + 0x230#64) (hsimd : SimdV10To15Eq rb0 rb)
    (hwand : (PollReadyVecResultOwn m.Block a.pollSretPtr (some pt) ∗
      ptsToUninit a.futPtr 0x2ac ∗ ptsToU8 (a.futPtr + 0x2ac#64) .full 1#8 ∗
      ptsToUninit (a.futPtr + 0x2ad#64) 0x513) ∗ Frame ⊢ Out) :
    let spF := rb0.sp - 0xcd0#64
    Reaches onExit (pl.atomAddr bug04MdpAtom.id + 0x3460#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit a.pollSretPtr 48 ∗
        ptsToUninit a.futPtr 0x2ac ∗ ptsToU8 (a.futPtr + 0x2ac#64) .full 0#8 ∗
        ptsToUninit (a.futPtr + 0x2ad#64) 0x513 ∗ ptsToUninit spF 0x360 ∗
        ptsToU128 (spF + 0x360#64) .full (word128OfBytesLE (vecBs24.drop 4) 0) ∗
        ptsToU32 (spF + 0x370#64) .full (word32OfBytesLE (vecBs24.drop 20) 0) ∗
        ptsTo (spF + 0x374#64) .full tail16 ∗ ptsToUninit (spF + 0x384#64) 0x8dc ∗
        MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗
        (ptsTo (a.pollSretPtr + 8#64) .full vecBs24 -∗
          RustVecU8Own m.Block (a.pollSretPtr + 8#64) .full pt) ∗ Frame)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 3280) ∗ Out) := by
  dsimp only; set spF := rb0.sp - 0xcd0#64
  rcases ha with ⟨_, hsret_al, hsret_48, _, _, hfut_bnd, _⟩
  have hsp_bnd : spF.toNat + 0xc60 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  let tail40 := vecBs24 ++ tail16
  have ht40 : tail40.length = 40 := by simp [tail40, hvec24, ht16]
  have ⟨hw0_eq, hw4_eq, hw20_eq⟩ := tail40_words hvec24 ht16
  have ht16_u128 : ptsTo (spF + 0x374#64) .full tail16 =
      ptsToU128 (spF + 0x374#64) .full (word128OfBytesLE (tail40.drop 24) 0) := by
    have hd24 : tail40.drop 24 = tail16 := by simp [tail40, hvec24]
    dsimp only [ptsToU128]; rw [hd24, leBytes128_word128_exact ht16]
  have hrepack36 := repack_tail36_3558 (spF + 0x360#64) ht40
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hrepack36
  rw [hw4_eq, hw20_eq]; sep_rw [Entails.of_eq ht16_u128, Entails.of_eq hrepack36]
  refine reaches_with_sub bug04MdpAtom b04Win3460Atom 0x3460 0 hmdp hno_ven b04Win3460Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hsub _ => ?_
  have _ := hsub; have _ := hsret_al; have _ := hsp0
  rw [regs_eq_of_fields rb
    { rb with sp := spF, x19 := a.futPtr, x23 := resultOkNeg2Word,
              x25 := a.pollSretPtr, x26 := spF + 0x230#64 }
    (hsp := hsp) (h19 := hx19) (h23 := hx23) (h25 := hx25) (h26 := hx26)]
  dsimp only [spF, MdpSavedRegs]
  rw [← ptsToU128_pair_eq,
      show ((rb0.sp - 0xcd0#64) + 0x360#64) + 16#64 = (rb0.sp - 0xcd0#64) + 0x370#64 by bv_omega]
  sym_steps 17
  mdp_forget [((rb0.sp - 0xcd0#64) + 0x360#64, 16), ((rb0.sp - 0xcd0#64) + 0x370#64, 16),
    ((rb0.sp - 0xcd0#64) + 0x380#64, 4)]
  mdp_merge_uninit (rb0.sp - 0xcd0#64) [0x360, 16, 16, 4, 0x8dc]
  refine mdp_free_stack 3280 0xc60 rfl (by decide) hf_le
    (by dsimp only [MdpSavedRegs]; sep_frame; exact Entails.rfl) ?_
  sym_steps 1; sym_bind_regs rbFin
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
  have hx30_fin : word64OfBytesLE
      (AtomSep.Pure.readSlice (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) 0 16) 8 = rb0.x30 := by
    rw [readSlice16_leBytes64_pair, word64_leBytes64_pair_8]
  try rw [hx30_fin]
  have ht40_reasm :
      (ptsToU32 (a.pollSretPtr + 8#64) .full (rb.x22.truncate 32) ∗
        ptsToU128 (a.pollSretPtr + 0xc#64) .full (word128OfBytesLE (tail40.drop 4) 0) ∗
        ptsToU128 (a.pollSretPtr + 0x1c#64) .full (word128OfBytesLE (tail40.drop 20) 0) ∗
        ptsToU32 (a.pollSretPtr + 0x2c#64) .full (word32OfBytesLE (tail40.drop 36) 0)) =
      ptsTo (a.pollSretPtr + 8#64) .full tail40 := by
    rw [hw22, hw0_eq, split_tail40_for_exit (a.pollSretPtr + 8#64) ht40]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; rfl
  have hsp_t40 : ptsTo (a.pollSretPtr + 8#64) .full tail40 =
      (ptsTo (a.pollSretPtr + 8#64) .full vecBs24 ∗ ptsTo (a.pollSretPtr + 32#64) .full tail16) := by
    dsimp only [tail40]
    rw [ptsTo_append (addr := a.pollSretPtr + 8#64) (by simp [hvec24, ht16]), hvec24,
        show (a.pollSretPtr + 8#64) + BitVec.ofNat 64 24 = a.pollSretPtr + 32#64 by bv_omega]
  have hres_ok :
      (ptsToU64 a.pollSretPtr .full resultOkNeg2Word ∗
        ptsTo (a.pollSretPtr + 8#64) .full vecBs24 ∗ ptsTo (a.pollSretPtr + 32#64) .full tail16 ∗
        (ptsTo (a.pollSretPtr + 8#64) .full vecBs24 -∗
          RustVecU8Own m.Block (a.pollSretPtr + 8#64) .full pt)) ⊢
      PollReadyVecResultOwn m.Block a.pollSretPtr (some pt) := by
    dsimp only [PollReadyVecResultOwn]; refine Entails.trans ?_ (sepExists_intro _ tail16)
    refine pure_sepConj_intro_left ⟨hsret_48, ht16⟩ ?_
    refine Entails.trans (by sep_perm)
      (Entails.trans (sepConj_mono_left _
        (sepImp_mp_swap (ptsTo (a.pollSretPtr + 8#64) .full vecBs24)
          (RustVecU8Own m.Block (a.pollSretPtr + 8#64) .full pt))) (by sep_perm))
  have hpack_out :
      (ptsToU64 a.pollSretPtr .full resultOkNeg2Word ∗
        ptsToU32 (a.pollSretPtr + 8#64) .full (rb.x22.truncate 32) ∗
        ptsToU128 (a.pollSretPtr + 0xc#64) .full (word128OfBytesLE (tail40.drop 4) 0) ∗
        ptsToU128 (a.pollSretPtr + 0x1c#64) .full (word128OfBytesLE (tail40.drop 20) 0) ∗
        ptsToU32 (a.pollSretPtr + 0x2c#64) .full (word32OfBytesLE (tail40.drop 36) 0) ∗
        (ptsTo (a.pollSretPtr + 8#64) .full vecBs24 -∗
          RustVecU8Own m.Block (a.pollSretPtr + 8#64) .full pt) ∗
        ptsToUninit a.futPtr 0x2ac ∗ ptsToU8 (a.futPtr + 0x2ac#64) .full 1#8 ∗
        ptsToUninit (a.futPtr + 0x2ad#64) 0x513 ∗ Frame) ⊢ Out :=
    Entails.trans (by sep_perm)
      (Entails.trans (sepConj_mono_left _ (Entails.of_eq (ht40_reasm.trans hsp_t40)))
        (Entails.trans (by sep_perm)
          (Entails.trans (sepConj_mono_left _ hres_ok) (Entails.trans (by sep_perm) hwand))))
  dsimp only [ptsToU64, ptsToU32, ptsToU128, ptsToU8] at hpack_out
  refine Reaches.mono_post (fun _ => sepConj_mono_right _ ?_) (Reaches.refl onExit rb0.x30 _)
  refine Entails.trans (sepConj_elim_right _ _)
    (Entails.trans ?_ (sepExists_intro
      (fun r => ⌜CalleeSavedPreserved rb0 r⌝ ∗ regsOwn r ∗ StackBelow rb0.sp (rem + 3280) ∗ Out)
      rbFin))
  refine pure_sepConj_intro_left hcs ?_
  try rw [show BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)) = 1#8 from rfl]
  exact Entails.trans (by sep_perm) (sepConj_mono_right _ (sepConj_mono_right _ hpack_out))

/-! ## 2. Stage 3a: `FreshBobCloneShape` Clone & `SessionStructureOwn` Assembly (`+0x152c -> +0x1adc`) -/

private theorem b04_stage3a_clone_head_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (a : MdpArgs)
    (PoolHeap : Nat → Nat → SepProp) {Frame : SepProp} {post : BitVec 64 → SepProp}
    {rb0 r152c : MachineRegs} {rem pa sa : Nat} {dqCt : Dfrac}
    {pm : PreKeySignalMessage} {innerAddrs : Option (List (BitVec 8))}
    {pko20 : List (BitVec 8)} {sd : ProtoSessionData} {sc : ProtoChainData}
    (hplR : RuntimePlacement pl) (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hmc_sym : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hmc_code : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
    (hmdp : ctx ⊢ CodeAtomLoaded bug04MdpAtom pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hpool : SynOpkPoolFor PoolHeap onExit pl ctx m bug04ChainCloneId)
    (ha : B04MdpArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3280 ≤ rb0.sp.toNat)
    (hrem : 256 + m.mallocStackNeed ≤ rem) (hpko20 : pko20.length = 20)
    (hsc_eq : sd.senderChain = some sc) (hrc_eq : sd.receiverChains = [])
    (h10 : sd.localIdentityPublic.length ≠ 0) (h20 : sd.remoteIdentityPublic.length ≠ 0)
    (h30 : sd.rootKey.length ≠ 0)
    (h1m : sd.localIdentityPublic.length ≤ MAX_MALLOC_REQ)
    (h2m : sd.remoteIdentityPublic.length ≤ MAX_MALLOC_REQ)
    (h3m : sd.rootKey.length ≤ MAX_MALLOC_REQ)
    (hsc_b : ProtoChainCloneBounded sc)
    (hpa : SMALL_POOL_ENTRY_PHYS + mallocPhysCost sd.localIdentityPublic.length +
      mallocPhysCost sd.remoteIdentityPublic.length + mallocPhysCost sd.rootKey.length +
      amortizedProtoChainClonePhys sc ≤ pa)
    (hsa : SMALL_POOL_ENTRY_SLOTS + mallocSlotsCost sd.localIdentityPublic.length +
      mallocSlotsCost sd.remoteIdentityPublic.length + mallocSlotsCost sd.rootKey.length +
      amortizedProtoChainCloneSlots sc ≤ sa)
    (hr_sp : r152c.sp = rb0.sp - 0xcd0#64) (hr_19 : r152c.x19 = a.futPtr)
    (hr_24 : r152c.x24 = a.remoteAddrPtr) (hr_25 : r152c.x25 = a.ctPtr + 0xc8#64)
    (hr_29 : r152c.x29 = rb0.sp - 0x60#64) (hsimd : SimdV10To15Eq rb0 r152c)
    (hcont : ∀ (r1898 : MachineRegs) (o1 o2 o3 : BitVec 64) (scBs : List (BitVec 8)),
      r1898.sp = rb0.sp - 0xcd0#64 → r1898.x19 = a.futPtr → r1898.x20 = 0#64 →
      r1898.x23 = BitVec.ofNat 64 sd.remoteIdentityPublic.length →
      SimdV10To15Eq rb0 r1898 → scBs.length = 104 →
      let spF := rb0.sp - 0xcd0#64
      let paP4 := pa - SMALL_POOL_ENTRY_PHYS - mallocPhysCost sd.localIdentityPublic.length -
        mallocPhysCost sd.remoteIdentityPublic.length - mallocPhysCost sd.rootKey.length -
        amortizedProtoChainClonePhys sc
      let saP4 := sa - SMALL_POOL_ENTRY_SLOTS - mallocSlotsCost sd.localIdentityPublic.length -
        mallocSlotsCost sd.remoteIdentityPublic.length - mallocSlotsCost sd.rootKey.length -
        amortizedProtoChainCloneSlots sc
      Reaches onExit (pl.atomAddr bug04MdpAtom.id + 0x1898#64)
        (ctx ∗ regsOwn r1898 ∗ StackBelow spF rem ∗
          MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
          RustVecVecU8Own m.Block (a.futPtr + 0xe0#64) .full [] ∗
          RustVecU8Own m.Block (a.futPtr + 0xf8#64) .full sd.localIdentityPublic ∗
          RustVecU8Own m.Block (a.futPtr + 0x110#64) .full sd.remoteIdentityPublic ∗
          RustVecU8Own m.Block (a.futPtr + 0x128#64) .full sd.rootKey ∗
          VecProtoChainOwn m.Block (a.futPtr + 0x140#64) .full [] ∗
          RustVecU8Own m.Block (a.futPtr + 0x158#64) .full sd.aliceBaseKey ∗
          RustVecU8Own m.Block (a.futPtr + 0x170#64) .full sd.pqRatchetState ∗
          ProtoChainOwn m.Block (a.futPtr + 0x188#64) .full sc ∗
          OptPendingPreKeyOwn m.Block (a.futPtr + 0x1f0#64) .full sd.pendingPreKey ∗
          OptPendingKyberOwn m.Block (a.futPtr + 0x220#64) .full sd.pendingKyberPreKey ∗
          ptsToU32 (a.futPtr + 0x240#64) .full sd.sessionVersion ∗
          ptsToU32 (a.futPtr + 0x244#64) .full sd.previousCounter ∗
          ptsToU32 (a.futPtr + 0x248#64) .full sd.remoteRegistrationId ∗
          ptsToU32 (a.futPtr + 0x24c#64) .full sd.localRegistrationId ∗
          ptsTo (a.futPtr + 0x258#64) .full pko20 ∗
          ptsToUninit (a.futPtr + 0x26c#64) 0x2c ∗
          ptsTo (a.futPtr + 0x298#64) .full pko20 ∗
          PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
          ClonedVecParts m.Block o1 sd.localIdentityPublic ∗
          ClonedVecParts m.Block o2 sd.remoteIdentityPublic ∗
          ClonedVecParts m.Block o3 sd.rootKey ∗
          ((ptsToU64 (spF + 0xb10#64) .full (word64OfBytesLE scBs 0) ∗
            Words96At (spF + 0xb18#64) (scBs.drop 8)) -∗
            ProtoChainOwn m.Block (spF + 0xb10#64) .full sc) ∗
          ptsToUninit spF 0x40 ∗
          ptsToU64 (spF + 0x40#64) .full (word64OfBytesLE scBs 0) ∗
          ptsToU64 (spF + 0x48#64) .full o3 ∗ ptsToUninit (spF + 0x50#64) 4 ∗
          ptsToU32 (spF + 0x54#64) .full sd.previousCounter ∗
          ptsToU64 (spF + 0x58#64) .full (BitVec.ofNat 64 sd.rootKey.length) ∗
          ptsToU64 (spF + 0x60#64) .full (a.futPtr + 0xf8#64) ∗
          ptsToU64 (spF + 0x68#64) .full (a.ctPtr + 0xc8#64) ∗
          ptsToU64 (spF + 0x70#64) .full a.remoteAddrPtr ∗
          ptsToU64 (spF + 0x78#64) .full (a.futPtr + 0xe0#64) ∗
          ptsToU64 (spF + 0x80#64) .full o2 ∗ ptsToUninit (spF + 0x88#64) 0x10 ∗
          ptsToU64 (spF + 0x98#64) .full a.localAddrPtr ∗
          ptsToU64 (spF + 0xa0#64) .full (BitVec.ofNat 64 sd.localIdentityPublic.length) ∗
          ptsToUninit (spF + 0xa8#64) 0x10 ∗ ptsToU64 (spF + 0xb8#64) .full a.ctPtr ∗
          ptsToU64 (spF + 0xc0#64) .full a.cxPtr ∗
          ptsToU32 (spF + 0xc8#64) .full (pm.message.messageVersion.zeroExtend 32) ∗
          ptsToUninit (spF + 0xcc#64) 4 ∗ ptsToU64 (spF + 0xd0#64) .full a.pollSretPtr ∗
          ptsToU32 (spF + 0xd8#64) .full sd.sessionVersion ∗
          ptsToUninit (spF + 0xdc#64) 4 ∗ ptsToU64 (spF + 0xe0#64) .full o1 ∗
          ptsToUninit (spF + 0xe8#64) 0x2a8 ∗ ptsToU64 (spF + 0x390#64) .full a.remoteAddrPtr ∗
          ptsToUninit (spF + 0x398#64) 4 ∗ ptsToU8 (spF + 0x39c#64) .full 3#8 ∗
          ptsToUninit (spF + 0x39d#64) 3 ∗ ptsToU64 (spF + 0x3a0#64) .full (spF + 0x39c#64) ∗
          ptsToU64 (spF + 0x3a8#64) .full a.ctPtr ∗
          ptsToU64 (spF + 0x3b0#64) .full (spF + 0x390#64) ∗
          ptsToU64 (spF + 0x3b8#64) .full 0#64 ∗ ptsToU64 (spF + 0x3c0#64) .full 8#64 ∗
          ptsToU64 (spF + 0x3c8#64) .full 0#64 ∗ ptsToUninit (spF + 0x3d0#64) 0x550 ∗
          ptsTo (spF + 0x920#64) .full
            (leBytes128 (word128OfBytesLE (scBs.drop 8) 0) ++
              leBytes128 (word128OfBytesLE ((scBs.drop 8).drop 16) 0)) ∗
          ptsTo (spF + 0x940#64) .full
            (leBytes128 (word128OfBytesLE ((scBs.drop 8).drop 32) 0) ++
              leBytes128 (word128OfBytesLE ((scBs.drop 8).drop 48) 0)) ∗
          ptsTo (spF + 0x960#64) .full
            (leBytes128 (word128OfBytesLE ((scBs.drop 8).drop 64) 0) ++
              leBytes128 (word128OfBytesLE ((scBs.drop 8).drop 80) 0)) ∗
          ptsToUninit (spF + 0x980#64) 0x2e0 ∗ PoolHeap paP4 saP4 ∗ Frame) post) :
    let spF := rb0.sp - 0xcd0#64
    Reaches onExit (pl.atomAddr bug04MdpAtom.id + 0x152c#64)
      (ctx ∗ regsOwn r152c ∗ StackBelow spF rem ∗
        MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
        SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] (some sd) ∗
        ptsTo (a.futPtr + 0x258#64) .full pko20 ∗ ptsToUninit (a.futPtr + 0x26c#64) 0x40 ∗
        PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
        ptsToUninit spF 0xc0 ∗ ptsToU64 (spF + 0xc0#64) .full a.cxPtr ∗
        ptsToUninit (spF + 0xc8#64) 8 ∗ ptsToU64 (spF + 0xd0#64) .full a.pollSretPtr ∗
        ptsToUninit (spF + 0xd8#64) 0xb88 ∗ m.Heap pa sa ∗ Frame) post := by
  dsimp only; set spF := rb0.sp - 0xcd0#64
  have hlt63 := max_malloc_req_lt_pow63
  have h1_63 : sd.localIdentityPublic.length < 2 ^ 63 := lt_of_le_of_lt h1m hlt63
  have h2_63 : sd.remoteIdentityPublic.length < 2 ^ 63 := lt_of_le_of_lt h2m hlt63
  have h3_63 : sd.rootKey.length < 2 ^ 63 := lt_of_le_of_lt h3m hlt63
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have hsp_lt : spF.toNat + 0xc60 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hfut_bnd : a.futPtr.toNat + 0x7c0 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
  have hmem_ok : ∀ dq bs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq bs) :=
    fun dq bs => memcpy_uninit_of_code dq bs hmc_sym hmc_code
  have hpa_en : pa = (pa - SMALL_POOL_ENTRY_PHYS) + SMALL_POOL_ENTRY_PHYS := by omega
  have hsa_en : sa = (sa - SMALL_POOL_ENTRY_SLOTS) + SMALL_POOL_ENTRY_SLOTS := by omega
  refine reaches_apply_sub (hpool.enter (pa - SMALL_POOL_ENTRY_PHYS) (sa - SMALL_POOL_ENTRY_SLOTS))
    (by rw [← hpa_en, ← hsa_en]; sep_frame; exact Entails.rfl) ?_
  dsimp only [SessionRecordRawOwn, OptSessionStructureOwn, SessionStructureOwn]
  sym_open_inv as ⟨_, _⟩
  rw [hsc_eq, hrc_eq]; dsimp only [OptProtoChainOwn]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sep_rw [unpack_rustVecU8_cap_nonempty m.Block (a.futPtr + 0xf8#64) sd.localIdentityPublic h10]
  sym_open_inv as ⟨c1, b1, hc1_63, hbnd1⟩
  sep_rw [unpack_rustVecU8_nonempty m.Block (a.futPtr + 0x110#64) sd.remoteIdentityPublic h20]
  sym_open_inv as ⟨b2, hbnd2⟩
  sep_rw [unpack_rustVecU8_nonempty m.Block (a.futPtr + 0x128#64) sd.rootKey h30]
  sym_open_inv as ⟨b3, hbnd3⟩
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  dsimp only [VecProtoChainOwn, List.length_nil]
  sym_open_inv as ⟨rcCap, rcBuf, _, _, hrcCap63, hrcMul, hrcNe, hrcAl, hrcBnd⟩
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_apply_sub (pksm_peek_msgVer m.Block a.ctPtr dqCt pm innerAddrs)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub (protoChain_peek_cap m.Block (a.futPtr + 0x188#64) sc)
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨scCap, hscCap63⟩
  have hpko_sp := split_pko20_16_4 (a.futPtr + 0x258#64) hpko20
  have hp70 := ptsToU64_pair_eq (a.futPtr + 0x70#64) a.ctPtr a.remoteAddrPtr
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpko_sp hp70
  dsimp only [MdpArgsBlock]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sep_rw [Entails.of_eq hpko_sp, Entails.of_eq hp70]
  mdp_split_uninit (a.futPtr + 0x26c#64) [0x2c, 16, 4]
  mdp_split_uninit spF [0x40, 8, 8, 4, 4, 8, 8, 8, 16, 8, 0x10, 8, 8, 0x10, 8]
  mdp_split_uninit (spF + 0xc8#64) [4, 4]
  mdp_split_uninit (spF + 0xd8#64)
    [4, 4, 8, 0x2a8, 8, 4, 1, 3, 8, 8, 8, 8, 8, 8, 104, 0x4e8, 32, 32, 32, 0x2e0]
  -- 1. `b04Win1488Atom@0xa4` (`+0x152c -> +0x1720`)
  refine reaches_with_sub bug04MdpAtom b04Win1488Atom 0x1488 0xa4 hmdp hno_ven b04Win1488Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hsub1488 hven1488 => ?_
  have _ := hsub1488; have _ := hven1488 b04Win1488Atom.id 0x140
  have _ := hven1488 b04Win1488Atom.id 0x14c; have _ := hven1488 b04Win1488Atom.id 0x160
  rw [regs_eq_of_fields r152c
    { r152c with sp := spF, x19 := a.futPtr, x24 := a.remoteAddrPtr,
                 x25 := a.ctPtr + 0xc8#64, x29 := rb0.sp - 0x60#64 }
    (hsp := hr_sp) (h19 := hr_19) (h24 := hr_24) (h25 := hr_25) (h29 := hr_29)]
  sym_steps 34; sym_branch hcmn1
  · exact False.elim (Bool.eq_false_iff.mp (ofNat64_add_one_ne_zero hc1_63) hcmn1)
  let paP0 := pa - SMALL_POOL_ENTRY_PHYS; let saP0 := sa - SMALL_POOL_ENTRY_SLOTS
  mdp_clone_nonempty_vec bug04MdpAtom.id b04Win1488Atom 0x1488 2 4 hplR hrt hpool hmem_ok
    sd.localIdentityPublic b1 h10 h1m hbnd1 paP0 saP0 o1 ho1_ne ho1_bnd hcs_s1 hcs_a1 hcs_m1
  sym_steps 1; sym_bind_regs r1720
  have hsimd_1720 : SimdV10To15Eq rb0 r1720 :=
    mdp_simd_after_call (mdp_simd_after_call (mdp_simd_after_call hsimd hcs_s1) hcs_a1) hcs_m1
  mdp_exit_to bug04MdpAtom.id ctx 0x1720#64
  -- 2. `b04Win1720Atom` (`+0x1720 -> +0x1898`)
  let paP1 := paP0 - mallocPhysCost sd.localIdentityPublic.length
  let saP1 := saP0 - mallocSlotsCost sd.localIdentityPublic.length
  let paP2 := paP1 - mallocPhysCost sd.remoteIdentityPublic.length
  let saP2 := saP1 - mallocSlotsCost sd.remoteIdentityPublic.length
  let paP3 := paP2 - mallocPhysCost sd.rootKey.length
  let saP3 := saP2 - mallocSlotsCost sd.rootKey.length
  refine reaches_with_sub bug04MdpAtom b04Win1720Atom 0x1720 0 hmdp hno_ven b04Win1720Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hsub1720 hven1720 => ?_
  have _ := hsub1720; have _ := hven1720 b04Win1720Atom.id 0xc
  have _ := hven1720 b04Win1720Atom.id 0x18; have _ := hven1720 b04Win1720Atom.id 0x2c
  have _ := hven1720 b04Win1720Atom.id 0x44; have _ := hven1720 b04Win1720Atom.id 0x50
  have _ := hven1720 b04Win1720Atom.id 0x64; have _ := hven1720 b04Win1720Atom.id 0x94
  mdp_clone_nonempty_vec bug04MdpAtom.id b04Win1720Atom 0x1720 1 4 hplR hrt hpool hmem_ok
    sd.remoteIdentityPublic b2 h20 h2m hbnd2 paP1 saP1 o2 ho2_ne ho2_bnd hcs_s2 hcs_a2 hcs_m2
  mdp_clone_nonempty_vec bug04MdpAtom.id b04Win1720Atom 0x1720 2 4 hplR hrt hpool hmem_ok
    sd.rootKey b3 h30 h3m hbnd3 paP2 saP2 o3 ho3_ne ho3_bnd hcs_s3 hcs_a3 hcs_m3
  sym_steps 6; sym_branch hcmn_sc
  · exact False.elim (Bool.eq_false_iff.mp (ofNat64_add_one_ne_zero hscCap63) hcmn_sc)
  refine reaches_apply_sub
    (sepImp_mp_swap (ptsToU64 (a.futPtr + 0x188#64) .full (BitVec.ofNat 64 scCap))
      (ProtoChainOwn m.Block (a.futPtr + 0x188#64) .full sc))
    (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
  sym_steps 2
  have hsc_al : (spF + 0x3d0#64).toNat % 8 = 0 := by dsimp only [spF]; bv_omega
  have hsc_104 : (spF + 0x3d0#64).toNat + 104 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hsc_st : 208 + m.mallocStackNeed ≤ rem := by omega
  have hsc_p : amortizedProtoChainClonePhys sc ≤ paP3 := by omega
  have hsc_s : amortizedProtoChainCloneSlots sc ≤ saP3 := by omega
  sym_call (liftSubAtomOk bug04MdpAtom.id b04Win1720Atom 0x1720
    (hpool.chain_clone_ok m.Block (spF + 0x3d0#64) (a.futPtr + 0x188#64) .full sc paP3 saP3))
  have hcs_sc := ‹CalleeSavedPreserved _ _›
  refine reaches_apply_sub (reloc_protoChain m.Block .full sc (spF + 0x3d0#64) (spF + 0xb10#64)
    (by dsimp only [spF]; bv_omega)) (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨scBs, hscBs⟩
  have hsc_sp := reloc_sc_split_104 (spF + 0x3d0#64) hscBs
  have hsc_dst := reloc_sc_split_104 (spF + 0xb10#64) hscBs
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hsc_sp hsc_dst
  sep_rw [Entails.of_eq hsc_sp]; rw [hsc_dst]
  dsimp only [Words96At]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_steps 18; sym_bind_regs r1898
  have hsimd_1898 : SimdV10To15Eq rb0 r1898 :=
    mdp_simd_after_call (mdp_simd_after_call (mdp_simd_after_call (mdp_simd_after_call
      (mdp_simd_after_call (mdp_simd_after_call (mdp_simd_after_call hsimd_1720 hcs_s2) hcs_a2)
        hcs_m2) hcs_s3) hcs_a3) hcs_m3) hcs_sc
  mdp_exit_to bug04MdpAtom.id ctx 0x1898#64
  have hpko_dst := (split_pko20_16_4 (a.futPtr + 0x298#64) hpko20).symm
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpko_dst
  sep_rw [Entails.of_eq hpko_sp.symm, Entails.of_eq hpko_dst, Entails.of_eq hp70.symm]
  refine reaches_apply_sub
    (sepImp_mp_swap (ptsToU8 (a.ctPtr + 0x70#64) dqCt pm.message.messageVersion)
      (PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs))
    (by dsimp only [ptsToU8]; sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub
    (repack_vec_cap_nonempty m.Block (a.futPtr + 0xf8#64) c1 b1 o1 h10 h1_63 ho1_ne ho1_bnd)
    (by dsimp only [ptsToU64]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub
    (repack_vec_nonempty m.Block (a.futPtr + 0x110#64) b2 o2 h20 h2_63 ho2_ne ho2_bnd)
    (by dsimp only [ptsToU64]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub
    (repack_vec_nonempty m.Block (a.futPtr + 0x128#64) b3 o3 h30 h3_63 ho3_ne ho3_bnd)
    (by dsimp only [ptsToU64]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub (repack_empty_rc_vec m.Block (a.futPtr + 0x140#64) rcBuf rcCap
      (by bv_omega) hrcCap63 hrcMul hrcNe hrcAl hrcBnd)
    (by dsimp only [ptsToU64]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  mdp_forget [(spF + 0x3d0#64, 8), (spF + 0x3d8#64, 16), (spF + 0x3e8#64, 16),
    (spF + 0x3f8#64, 16), (spF + 0x408#64, 16), (spF + 0x418#64, 16), (spF + 0x428#64, 16)]
  have hp_70 := (ptsToU64_pair_eq (spF + 0x70#64) a.remoteAddrPtr (a.futPtr + 0xe0#64)).symm
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp_70
  rw [show a.futPtr + 248#64 - 24#64 = a.futPtr + 0xe0#64 by bv_omega]
  sep_rw [Entails.of_eq hp_70]
  mdp_merge_uninit (spF + 0x3d0#64) [8, 16, 16, 16, 16, 16, 16, 0x4e8]
  have h8z : BitVec.zeroExtend 64 (BitVec.truncate 32 8#64) = 8#64 := rfl
  have h3t : BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 3#64)) = 3#8 := rfl
  exact Reaches.mono_pre
    (by dsimp only [MdpArgsBlock, Words96At, spF, paP3, saP3, paP2, saP2, paP1, saP1, paP0, saP0,
          ptsToU128, ptsToU64, ptsToU32, ptsToU8]
        try rw [h8z]
        try rw [h3t]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm)
    (hcont r1898 o1 o2 o3 scBs rfl rfl rfl rfl hsimd_1898 hscBs)

private theorem b04_stage3a_clone_tail_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (a : MdpArgs)
    (PoolHeap : Nat → Nat → SepProp) {Frame : SepProp} {post : BitVec 64 → SepProp}
    {rb0 r1898 : MachineRegs} {rem paP4 saP4 : Nat} {o1 o2 o3 : BitVec 64}
    {scBs : List (BitVec 8)} {pm : PreKeySignalMessage} {sd : ProtoSessionData}
    {sc : ProtoChainData}
    (hplR : RuntimePlacement pl) (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hmc_sym : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hmc_code : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
    (hmdp : ctx ⊢ CodeAtomLoaded bug04MdpAtom pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hpool : SynOpkPoolFor PoolHeap onExit pl ctx m bug04ChainCloneId)
    (_ha : B04MdpArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3280 ≤ rb0.sp.toNat)
    (hrem : 256 + m.mallocStackNeed ≤ rem)
    (hsc_eq : sd.senderChain = some sc) (hrc_eq : sd.receiverChains = [])
    (hppk_eq : sd.pendingPreKey = none) (hpkp_eq : sd.pendingKyberPreKey = none)
    (h50 : sd.aliceBaseKey.length ≠ 0) (h60 : sd.pqRatchetState.length ≠ 0)
    (h5m : sd.aliceBaseKey.length ≤ MAX_MALLOC_REQ)
    (h6m : sd.pqRatchetState.length ≤ MAX_MALLOC_REQ)
    (hver_eq : (if sd.sessionVersion == 0#32 then 2#32 else sd.sessionVersion) =
      pm.message.messageVersion.zeroExtend 32)
    (hpa4 : mallocPhysCost sd.aliceBaseKey.length + mallocPhysCost sd.pqRatchetState.length ≤ paP4)
    (hsa4 : mallocSlotsCost sd.aliceBaseKey.length + mallocSlotsCost sd.pqRatchetState.length ≤ saP4)
    (hr_sp : r1898.sp = rb0.sp - 0xcd0#64) (hr_19 : r1898.x19 = a.futPtr)
    (hr_20 : r1898.x20 = 0#64) (hr_23 : r1898.x23 = BitVec.ofNat 64 sd.remoteIdentityPublic.length)
    (hsimd : SimdV10To15Eq rb0 r1898)
    (hcont : ∀ r1adc : MachineRegs,
      r1adc.sp = rb0.sp - 0xcd0#64 → r1adc.x19 = a.futPtr → SimdV10To15Eq rb0 r1adc →
      let spF := rb0.sp - 0xcd0#64
      let pa6 := paP4 - mallocPhysCost sd.aliceBaseKey.length - mallocPhysCost sd.pqRatchetState.length
      let sa6 := saP4 - mallocSlotsCost sd.aliceBaseKey.length - mallocSlotsCost sd.pqRatchetState.length
      Reaches onExit (pl.atomAddr bug04MdpAtom.id + 0x1adc#64)
        (ctx ∗ regsOwn r1adc ∗ StackBelow spF rem ∗
          RustVecU8Own m.Block (a.futPtr + 0x158#64) .full sd.aliceBaseKey ∗
          RustVecU8Own m.Block (a.futPtr + 0x170#64) .full sd.pqRatchetState ∗
          OptPendingPreKeyOwn m.Block (a.futPtr + 0x1f0#64) .full none ∗
          OptPendingKyberOwn m.Block (a.futPtr + 0x220#64) .full none ∗
          ptsToU32 (a.futPtr + 0x248#64) .full sd.remoteRegistrationId ∗
          ptsToU32 (a.futPtr + 0x24c#64) .full sd.localRegistrationId ∗
          ptsToUninit spF 0x68 ∗ ptsToU64 (spF + 0x68#64) .full (a.ctPtr + 0xc8#64) ∗
          ptsToU64 (spF + 0x70#64) .full a.remoteAddrPtr ∗
          ptsToU64 (spF + 0x78#64) .full (a.futPtr + 0xe0#64) ∗
          ptsToUninit (spF + 0x80#64) 0x18 ∗ ptsToU64 (spF + 0x98#64) .full a.localAddrPtr ∗
          ptsToUninit (spF + 0xa0#64) 0x18 ∗ ptsToU64 (spF + 0xb8#64) .full a.ctPtr ∗
          ptsToU64 (spF + 0xc0#64) .full a.cxPtr ∗ ptsToUninit (spF + 0xc8#64) 8 ∗
          ptsToU64 (spF + 0xd0#64) .full a.pollSretPtr ∗ ptsToUninit (spF + 0xd8#64) 0x2b8 ∗
          ptsToU64 (spF + 0x390#64) .full a.remoteAddrPtr ∗ ptsToUninit (spF + 0x398#64) 4 ∗
          ptsToU8 (spF + 0x39c#64) .full 3#8 ∗ ptsToUninit (spF + 0x39d#64) 3 ∗
          ptsToU64 (spF + 0x3a0#64) .full (spF + 0x39c#64) ∗
          ptsToU64 (spF + 0x3a8#64) .full a.ctPtr ∗
          ptsToU64 (spF + 0x3b0#64) .full (spF + 0x390#64) ∗
          ptsToU64 (spF + 0x3b8#64) .full 0#64 ∗ ptsToU64 (spF + 0x3c0#64) .full 8#64 ∗
          ptsToU64 (spF + 0x3c8#64) .full 0#64 ∗ ptsToUninit (spF + 0x3d0#64) 0x6b0 ∗
          SessionStructureOwn m.Block (spF + 0xa80#64) .full sd ∗
          ptsToUninit (spF + 0xbd8#64) 0x88 ∗ m.Heap pa6 sa6 ∗ Frame) post) :
    let spF := rb0.sp - 0xcd0#64
    Reaches onExit (pl.atomAddr bug04MdpAtom.id + 0x1898#64)
      (ctx ∗ regsOwn r1898 ∗ StackBelow spF rem ∗
        RustVecU8Own m.Block (a.futPtr + 0x158#64) .full sd.aliceBaseKey ∗
        RustVecU8Own m.Block (a.futPtr + 0x170#64) .full sd.pqRatchetState ∗
        OptPendingPreKeyOwn m.Block (a.futPtr + 0x1f0#64) .full none ∗
        OptPendingKyberOwn m.Block (a.futPtr + 0x220#64) .full none ∗
        ptsToU32 (a.futPtr + 0x248#64) .full sd.remoteRegistrationId ∗
        ptsToU32 (a.futPtr + 0x24c#64) .full sd.localRegistrationId ∗
        ClonedVecParts m.Block o1 sd.localIdentityPublic ∗
        ClonedVecParts m.Block o2 sd.remoteIdentityPublic ∗
        ClonedVecParts m.Block o3 sd.rootKey ∗
        ((ptsToU64 (spF + 0xb10#64) .full (word64OfBytesLE scBs 0) ∗
          Words96At (spF + 0xb18#64) (scBs.drop 8)) -∗
          ProtoChainOwn m.Block (spF + 0xb10#64) .full sc) ∗
        ptsToUninit spF 0x40 ∗ ptsToU64 (spF + 0x40#64) .full (word64OfBytesLE scBs 0) ∗
        ptsToU64 (spF + 0x48#64) .full o3 ∗ ptsToUninit (spF + 0x50#64) 4 ∗
        ptsToU32 (spF + 0x54#64) .full sd.previousCounter ∗
        ptsToU64 (spF + 0x58#64) .full (BitVec.ofNat 64 sd.rootKey.length) ∗
        ptsToU64 (spF + 0x60#64) .full (a.futPtr + 0xf8#64) ∗
        ptsToU64 (spF + 0x68#64) .full (a.ctPtr + 0xc8#64) ∗
        ptsToU64 (spF + 0x70#64) .full a.remoteAddrPtr ∗
        ptsToU64 (spF + 0x78#64) .full (a.futPtr + 0xe0#64) ∗
        ptsToU64 (spF + 0x80#64) .full o2 ∗ ptsToUninit (spF + 0x88#64) 0x10 ∗
        ptsToU64 (spF + 0x98#64) .full a.localAddrPtr ∗
        ptsToU64 (spF + 0xa0#64) .full (BitVec.ofNat 64 sd.localIdentityPublic.length) ∗
        ptsToUninit (spF + 0xa8#64) 0x10 ∗ ptsToU64 (spF + 0xb8#64) .full a.ctPtr ∗
        ptsToU64 (spF + 0xc0#64) .full a.cxPtr ∗
        ptsToU32 (spF + 0xc8#64) .full (pm.message.messageVersion.zeroExtend 32) ∗
        ptsToUninit (spF + 0xcc#64) 4 ∗ ptsToU64 (spF + 0xd0#64) .full a.pollSretPtr ∗
        ptsToU32 (spF + 0xd8#64) .full sd.sessionVersion ∗
        ptsToUninit (spF + 0xdc#64) 4 ∗ ptsToU64 (spF + 0xe0#64) .full o1 ∗
        ptsToUninit (spF + 0xe8#64) 0x2a8 ∗ ptsToU64 (spF + 0x390#64) .full a.remoteAddrPtr ∗
        ptsToUninit (spF + 0x398#64) 4 ∗ ptsToU8 (spF + 0x39c#64) .full 3#8 ∗
        ptsToUninit (spF + 0x39d#64) 3 ∗ ptsToU64 (spF + 0x3a0#64) .full (spF + 0x39c#64) ∗
        ptsToU64 (spF + 0x3a8#64) .full a.ctPtr ∗
        ptsToU64 (spF + 0x3b0#64) .full (spF + 0x390#64) ∗
        ptsToU64 (spF + 0x3b8#64) .full 0#64 ∗ ptsToU64 (spF + 0x3c0#64) .full 8#64 ∗
        ptsToU64 (spF + 0x3c8#64) .full 0#64 ∗ ptsToUninit (spF + 0x3d0#64) 0x550 ∗
        ptsTo (spF + 0x920#64) .full
          (leBytes128 (word128OfBytesLE (scBs.drop 8) 0) ++
            leBytes128 (word128OfBytesLE ((scBs.drop 8).drop 16) 0)) ∗
        ptsTo (spF + 0x940#64) .full
          (leBytes128 (word128OfBytesLE ((scBs.drop 8).drop 32) 0) ++
            leBytes128 (word128OfBytesLE ((scBs.drop 8).drop 48) 0)) ∗
        ptsTo (spF + 0x960#64) .full
          (leBytes128 (word128OfBytesLE ((scBs.drop 8).drop 64) 0) ++
            leBytes128 (word128OfBytesLE ((scBs.drop 8).drop 80) 0)) ∗
        ptsToUninit (spF + 0x980#64) 0x2e0 ∗ PoolHeap paP4 saP4 ∗ Frame) post := by
  dsimp only; set spF := rb0.sp - 0xcd0#64
  have hlt63 := max_malloc_req_lt_pow63
  have h5_63 : sd.aliceBaseKey.length < 2 ^ 63 := lt_of_le_of_lt h5m hlt63
  have h6_63 : sd.pqRatchetState.length < 2 ^ 63 := lt_of_le_of_lt h6m hlt63
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have hsp_lt : spF.toNat + 0xc60 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hmem_ok : ∀ dq bs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq bs) :=
    fun dq bs => memcpy_uninit_of_code dq bs hmc_sym hmc_code
  sep_rw [unpack_rustVecU8_nonempty m.Block (a.futPtr + 0x158#64) sd.aliceBaseKey h50]
  sym_open_inv as ⟨b5, hbnd5⟩
  sep_rw [unpack_rustVecU8_nonempty m.Block (a.futPtr + 0x170#64) sd.pqRatchetState h60]
  sym_open_inv as ⟨b6, hbnd6⟩
  dsimp only [OptPendingPreKeyOwn, OptPendingKyberOwn]
  sym_open_inv as ⟨tPpk40, tPkp24, hppk48, htPpk40, hpkp32, htPkp24⟩
  have hreg_eq := ptsToU32_regIds_eq (a.futPtr + 0x248#64) sd
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hreg_eq ⊢
  sep_rw [hreg_eq]
  mdp_split_uninit spF [0x38, 8]
  -- 1. `b04Win1898Atom` (`+0x1898 -> +0x19a0`)
  refine reaches_with_sub bug04MdpAtom b04Win1898Atom 0x1898 0 hmdp hno_ven b04Win1898Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hsub1898 hven1898 => ?_
  have _ := hsub1898; have _ := hven1898 b04Win1898Atom.id 0xdc
  have _ := hven1898 b04Win1898Atom.id 0xe8; have _ := hven1898 b04Win1898Atom.id 0xfc
  rw [regs_eq_of_fields r1898
    { r1898 with sp := spF, x19 := a.futPtr, x20 := 0#64,
                 x23 := BitVec.ofNat 64 sd.remoteIdentityPublic.length }
    (hsp := hr_sp) (h19 := hr_19) (h20 := hr_20) (h23 := hr_23)]
  mdp_clone_nonempty_vec bug04MdpAtom.id b04Win1898Atom 0x1898 14 4 hplR hrt hpool hmem_ok
    sd.aliceBaseKey b5 h50 h5m hbnd5 paP4 saP4 o5 ho5_ne ho5_bnd hcs_s5 hcs_a5 hcs_m5
  sym_steps 1; sym_bind_regs r19a0
  have hsimd_19a0 : SimdV10To15Eq rb0 r19a0 :=
    mdp_simd_after_call (mdp_simd_after_call (mdp_simd_after_call hsimd hcs_s5) hcs_a5) hcs_m5
  have hd8_19a0 : r19a0.simd.v8.truncate 64 = regIdWord sd := by
    dsimp only [r19a0]; rw [hcs_m5.d8_eq, hcs_a5.d8_eq, hcs_s5.d8_eq]; simp
  mdp_exit_to bug04MdpAtom.id ctx 0x19a0#64
  -- 2. `b04Win19a0Atom@0..0x13c` (`+0x19a0 -> +0x1adc`)
  let paP5 := paP4 - mallocPhysCost sd.aliceBaseKey.length
  let saP5 := saP4 - mallocSlotsCost sd.aliceBaseKey.length
  mdp_split_uninit spF [8, 8, 8, 4, 4, 8, 4, 4, 8]
  mdp_split_uninit (spF + 0x980#64) [0x100, 344, 0x88]
  mdp_split_uninit (spF + 0xa80#64)
    [8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8,
     8, 16, 16, 16, 16, 16, 16,
     8, 8, 8, 4, 4, 8, 4, 4, 8, 8, 8, 4, 4, 4, 4, 8]
  refine reaches_mat_uninit (spF + 0x08#64) 8 (by sep_frame; exact Entails.rfl) fun bPkpBuf hbPkpBuf => ?_
  refine reaches_mat_uninit (spF + 0x10#64) 8 (by sep_frame; exact Entails.rfl) fun bPpkBuf hbPpkBuf => ?_
  refine reaches_mat_uninit (spF + 0x1c#64) 4 (by sep_frame; exact Entails.rfl) fun bPkpId hbPkpId => ?_
  refine reaches_mat_uninit (spF + 0x20#64) 8 (by sep_frame; exact Entails.rfl) fun bPpkTs hbPpkTs => ?_
  refine reaches_mat_uninit (spF + 0x2c#64) 4 (by sep_frame; exact Entails.rfl) fun bPpkSpk hbPpkSpk => ?_
  refine reaches_mat_uninit (spF + 0x30#64) 8 (by sep_frame; exact Entails.rfl) fun bPpkOpt hbPpkOpt => ?_
  sep_rw [mat_u64_eq (spF + 0x08#64) hbPkpBuf, mat_u64_eq (spF + 0x10#64) hbPpkBuf,
    mat_u32_eq (spF + 0x1c#64) hbPkpId, mat_u64_eq (spF + 0x20#64) hbPpkTs,
    mat_u32_eq (spF + 0x2c#64) hbPpkSpk, mat_u32_pair_eq (spF + 0x30#64) hbPpkOpt]
  refine reaches_with_sub bug04MdpAtom b04Win19a0Atom 0x19a0 0 hmdp hno_ven b04Win19a0Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hsub19a0 hven19a0 => ?_
  have _ := hsub19a0; have _ := hven19a0 b04Win19a0Atom.id 0xc
  have _ := hven19a0 b04Win19a0Atom.id 0x18; have _ := hven19a0 b04Win19a0Atom.id 0x2c
  mdp_clone_nonempty_vec bug04MdpAtom.id b04Win19a0Atom 0x19a0 1 4 hplR hrt hpool hmem_ok
    sd.pqRatchetState b6 h60 h6m hbnd6 paP5 saP5 o6 ho6_ne ho6_bnd hcs_s6 hcs_a6 hcs_m6
  sym_steps 65; sym_branch hne_ver
  · exfalso; simp only [bne_iff_ne, ne_eq] at hne_ver; apply hne_ver
    by_cases hv0 : sd.sessionVersion = 0#32 <;> simp [hv0] at hver_eq ⊢ <;> exact hver_eq
  sym_bind_regs r1adc
  have hsimd_1adc : SimdV10To15Eq rb0 r1adc :=
    mdp_simd_after_call (mdp_simd_after_call (mdp_simd_after_call hsimd_19a0 hcs_s6) hcs_a6) hcs_m6
  have hd8_19a0' : r19a0.simd.v8.truncate 64 = regIdWord sd := hd8_19a0
  mdp_exit_to bug04MdpAtom.id ctx 0x1adc#64
  let pa6 := paP5 - mallocPhysCost sd.pqRatchetState.length
  let sa6 := saP5 - mallocSlotsCost sd.pqRatchetState.length
  refine reaches_apply_sub (hpool.exit pa6 sa6) (by sep_frame; exact Entails.rfl) ?_
  sep_rw [← hreg_eq]
  refine reaches_apply_sub
    (repack_vec_nonempty m.Block (a.futPtr + 0x158#64) b5 o5 h50 h5_63 ho5_ne ho5_bnd)
    (by dsimp only [ptsToU64]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub
    (repack_vec_nonempty m.Block (a.futPtr + 0x170#64) b6 o6 h60 h6_63 ho6_ne ho6_bnd)
    (by dsimp only [ptsToU64]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub (pack_optPendingPreKey_none m.Block (a.futPtr + 0x1f0#64) hppk48 htPpk40)
    (by dsimp only [ptsToU64]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub (pack_optPendingKyber_none m.Block (a.futPtr + 0x220#64) hpkp32 htPkp24)
    (by dsimp only [ptsToU64]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_mat_uninit (spF + 0xba4#64) 4 (by sep_frame; exact Entails.rfl) fun padPpkDst hpPpkDst => ?_
  refine reaches_mat_uninit (spF + 0xbc4#64) 4 (by sep_frame; exact Entails.rfl) fun padPkpDst hpPkpDst => ?_
  have hpack_ss := pack_cloned_ss (block := m.Block) (base := spF + 0xa80#64)
    (o1 := o1) (o2 := o2) (o3 := o3) (oAlice := o5) (oPq := o6)
    (scW0 := word64OfBytesLE scBs 0) (rcOut := 8#64)
    (ppkWCap := vecNoneNicheWord) (ppkWBuf := word64OfBytesLE bPpkBuf 0)
    (ppkWTs := word64OfBytesLE bPpkTs 0) (pkpWCap := vecNoneNicheWord)
    (pkpWBuf := word64OfBytesLE bPkpBuf 0)
    (ppkWOpt0 := word32OfBytesLE bPpkOpt 0) (ppkWOpt1 := word32OfBytesLE (bPpkOpt.drop 4) 0)
    (ppkWSpk := word32OfBytesLE bPpkSpk 0) (pkpWId := word32OfBytesLE bPkpId 0)
    (scTail96 := scBs.drop 8) (padPpkDst := padPpkDst) (padPkpDst := padPkpDst)
    (sd := sd) (by dsimp only [spF]; bv_omega) hpPpkDst hpPkpDst
  rw [hsc_eq, hrc_eq, hppk_eq, hpkp_eq] at hpack_ss
  dsimp only [OptProtoChainOwn, ClonedOptPpkParts, ClonedOptPkpParts, Words96At] at hpack_ss
  simp only [pure_eq_emp trivial, sepConj_emp,
    List.length_nil, List.drop_drop, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd] at hpack_ss
  refine reaches_apply_sub (empty_rc_vec_wand m.Block ((spF + 0xa80#64) + 0x48#64)
      (by dsimp only [spF]; bv_omega))
    (Entails.of_eq (emp_sepConj _).symm) ?_
  refine reaches_apply_sub hpack_ss
    (by rw [hcs_m6.d8_eq, hcs_a6.d8_eq, hcs_s6.d8_eq, hd8_19a0']
        dsimp only [Words96At, ptsToU64, ptsToU32, ptsToU128, vecNoneNicheWord]
        simp only [List.drop_drop, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]
        sep_frame; exact Entails.rfl) ?_
  mdp_forget_u64s (spF + 0x08#64) [_, _]
  mdp_forget_u64s (spF + 0x38#64) [_, _, _]
  mdp_forget_u64s (spF + 0x58#64) [_, _]
  mdp_forget [(spF + 0x1c#64, 4), (spF + 0x20#64, 8), (spF + 0x2c#64, 4), (spF + 0x30#64, 8),
    (spF + 0x54#64, 4), (spF + 0x80#64, 8), (spF + 0xa0#64, 8), (spF + 0xc8#64, 4),
    (spF + 0xd8#64, 4), (spF + 0xe0#64, 8), (spF + 0x920#64, 32), (spF + 0x940#64, 32),
    (spF + 0x960#64, 32)]
  mdp_merge_uninit spF [8, 16, 4, 4, 8, 4, 4, 8, 24, 4, 4, 16]
  mdp_merge_uninit (spF + 0x80#64) [8, 0x10]
  mdp_merge_uninit (spF + 0xa0#64) [8, 0x10]
  mdp_merge_uninit (spF + 0xc8#64) [4, 4]
  mdp_merge_uninit (spF + 0xd8#64) [4, 4, 8, 0x2a8]
  mdp_merge_uninit (spF + 0x3d0#64) [0x550, 32, 32, 32, 0x100]
  exact Reaches.mono_pre (by dsimp only [spF, pa6, sa6, ptsToU64, ptsToU32, ptsToU8]; sep_perm)
    (hcont r1adc rfl rfl hsimd_1adc)

/-! ## 3. Stage 3b: `try_decrypt_with_state` & `SessionRecord::set_session_state` (`+0x1adc -> +0x3354`) -/

private theorem b04_stage3b_try_and_set_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (a : MdpArgs)
    {abortPre Frame : SepProp} {post : BitVec 64 → SepProp}
    (pext : CliExtProtocol onExit pl ctx m realCrypto.F realPqxdhPrims.K synOpkProtocolOps abortPre)
    (hmdp : ctx ⊢ CodeAtomLoaded bug04MdpAtom pl)
    (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hmc_sym : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hmc_code : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
    (htry_dec : ∀ sretPtr statePtr senderPtr receiverPtr smPtr nextPtr dqS dqR dqSm dqTape
      sd sm smAddrs msgType sessType sN sD rN rD tape pa sa,
      AbiCallOk onExit (pl.atomAddr bug04TryDecryptId) ctx
        (tryDecryptWithStateSpec m realCrypto.F realPqxdhPrims.K synOpkProtocolOps abortPre
          sretPtr statePtr senderPtr receiverPtr smPtr nextPtr dqS dqR dqSm dqTape
          sd sm smAddrs msgType sessType sN sD rN rD tape pa sa))
    {rb0 r1adc : MachineRegs} {rem pa sa : Nat} {nextPtr : BitVec 64}
    {dqCt dqR dqL dqTape : Dfrac} {pm : PreKeySignalMessage}
    {innerAddrs : Option (List (BitVec 8))} {rName lName : List (BitVec 8)}
    {rDev lDev : BitVec 8} {tape : List (BitVec 8)} {sd sd'' : ProtoSessionData}
    {pt : List (BitVec 8)}
    (ha : B04MdpArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3280 ≤ rb0.sp.toNat)
    (hrem : 256 + tryDecryptStackNeed m synOpkProtocolOps + synOpkProtocolOps.callStack +
      m.freeStackNeed ≤ rem)
    (hsm_addrs : innerAddrs = pm.message.addresses)
    (htry_bnd : TryDecryptWithStateBounded realCrypto.F realPqxdhPrims.K
      synOpkProtocolOps sd pm.message rName lName tape)
    (htry_ok : evalTryDecryptWithState realCrypto.F realPqxdhPrims.K synOpkProtocolOps
      sd pm.message .preKey rName (rDev.zeroExtend 32) lName (lDev.zeroExtend 32) tape = .ok (pt, sd''))
    (hpa : tryDecryptPhysCost synOpkProtocolOps pm.message.ciphertext.length +
      synOpkProtocolOps.callPhys ≤ pa)
    (hsa : tryDecryptSlotsCost synOpkProtocolOps pm.message.ciphertext.length +
      synOpkProtocolOps.callSlots ≤ sa)
    (hr_sp : r1adc.sp = rb0.sp - 0xcd0#64) (hr_19 : r1adc.x19 = a.futPtr)
    (hsimd : SimdV10To15Eq rb0 r1adc)
    (hcont : ∀ (r3354 : MachineRegs) (pa' sa' : Nat) (np' : BitVec 64) (tp' : List (BitVec 8)),
      r3354.sp = rb0.sp - 0xcd0#64 → r3354.x19 = a.futPtr → r3354.x23 = resultOkNeg2Word →
      r3354.x24 = (rb0.sp - 0xcd0#64) + 0x360#64 → r3354.x25 = a.pollSretPtr →
      r3354.x26 = (rb0.sp - 0xcd0#64) + 0x230#64 → r3354.x28 = a.cxPtr →
      SimdV10To15Eq rb0 r3354 →
      pa - tryDecryptPhysCost synOpkProtocolOps pm.message.ciphertext.length -
        synOpkProtocolOps.callPhys ≤ pa' →
      sa - tryDecryptSlotsCost synOpkProtocolOps pm.message.ciphertext.length -
        synOpkProtocolOps.callSlots ≤ sa' →
      let spF := rb0.sp - 0xcd0#64
      Reaches onExit (pl.atomAddr bug04MdpAtom.id + 0x3354#64)
        (ctx ∗ regsOwn r3354 ∗ StackBelow spF rem ∗
          SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] (some sd'') ∗
          ptsToUninit spF 0x68 ∗ ptsToU64 (spF + 0x68#64) .full (a.ctPtr + 0xc8#64) ∗
          ptsToU64 (spF + 0x70#64) .full a.remoteAddrPtr ∗ ptsToUninit (spF + 0x78#64) 0x218 ∗
          ptsToU64 (spF + 0x290#64) .full resultOkNeg2Word ∗
          RustVecU8Own m.Block (spF + 0x298#64) .full pt ∗ ptsToUninit (spF + 0x2b0#64) 0x108 ∗
          ptsToU64 (spF + 0x3b8#64) .full 0#64 ∗ ptsToU64 (spF + 0x3c0#64) .full 8#64 ∗
          ptsToU64 (spF + 0x3c8#64) .full 0#64 ∗ ptsToUninit (spF + 0x3d0#64) 0x890 ∗
          PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
          CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
          CliAddressOwn m.Block a.localAddrPtr dqL lName lDev ∗
          CoinsState pl dqTape np' tp' ∗ CliHwStorageInv pl ∗ m.Heap pa' sa' ∗ Frame) post) :
    let spF := rb0.sp - 0xcd0#64
    Reaches onExit (pl.atomAddr bug04MdpAtom.id + 0x1adc#64)
      (ctx ∗ regsOwn r1adc ∗ StackBelow spF rem ∗
        SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] (some sd) ∗
        ptsToUninit spF 0x68 ∗ ptsToU64 (spF + 0x68#64) .full (a.ctPtr + 0xc8#64) ∗
        ptsToU64 (spF + 0x70#64) .full a.remoteAddrPtr ∗
        ptsToU64 (spF + 0x78#64) .full (a.futPtr + 0xe0#64) ∗
        ptsToUninit (spF + 0x80#64) 0x18 ∗ ptsToU64 (spF + 0x98#64) .full a.localAddrPtr ∗
        ptsToUninit (spF + 0xa0#64) 0x18 ∗ ptsToU64 (spF + 0xb8#64) .full a.ctPtr ∗
        ptsToU64 (spF + 0xc0#64) .full a.cxPtr ∗ ptsToUninit (spF + 0xc8#64) 8 ∗
        ptsToU64 (spF + 0xd0#64) .full a.pollSretPtr ∗ ptsToUninit (spF + 0xd8#64) 0x2b8 ∗
        ptsToU64 (spF + 0x390#64) .full a.remoteAddrPtr ∗ ptsToUninit (spF + 0x398#64) 4 ∗
        ptsToU8 (spF + 0x39c#64) .full 3#8 ∗ ptsToUninit (spF + 0x39d#64) 3 ∗
        ptsToU64 (spF + 0x3a0#64) .full (spF + 0x39c#64) ∗
        ptsToU64 (spF + 0x3a8#64) .full a.ctPtr ∗
        ptsToU64 (spF + 0x3b0#64) .full (spF + 0x390#64) ∗
        ptsToU64 (spF + 0x3b8#64) .full 0#64 ∗ ptsToU64 (spF + 0x3c0#64) .full 8#64 ∗
        ptsToU64 (spF + 0x3c8#64) .full 0#64 ∗ ptsToUninit (spF + 0x3d0#64) 0x6b0 ∗
        SessionStructureOwn m.Block (spF + 0xa80#64) .full sd ∗
        ptsToUninit (spF + 0xbd8#64) 0x88 ∗
        PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
        CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
        CliAddressOwn m.Block a.localAddrPtr dqL lName lDev ∗
        CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗ m.Heap pa sa ∗ Frame) post := by
  dsimp only; set spF := rb0.sp - 0xcd0#64
  rcases ha with ⟨_, _, _, hfut_nz, hfut_al, hfut_bnd, _, _, _, hct_nz, hct_al, hct_248,
    hrm_nz, hrm_al, hlc_nz, hlc_al, _⟩
  have hsp_lt : spF.toNat + 0xc60 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have h290_nz : spF + 0x290#64 ≠ 0#64 := by dsimp only [spF]; bv_omega
  have h290_al : (spF + 0x290#64).toNat % 8 = 0 := by dsimp only [spF]; bv_omega
  have h290_48 : (spF + 0x290#64).toNat + 48 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have ha80_nz : spF + 0xa80#64 ≠ 0#64 := by dsimp only [spF]; bv_omega
  have ha80_al : (spF + 0xa80#64).toNat % 8 = 0 := by dsimp only [spF]; bv_omega
  have hmem_ok : ∀ dq bs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq bs) :=
    fun dq bs => memcpy_uninit_of_code dq bs hmc_sym hmc_code
  sep_rw [cliAddressOwn_to_protocolAddressOwn m.Block a.remoteAddrPtr dqR rName rDev]
  sym_open_inv as ⟨rDev32, hr32⟩
  sep_rw [cliAddressOwn_to_protocolAddressOwn m.Block a.localAddrPtr dqL lName lDev]
  sym_open_inv as ⟨lDev32, hl32⟩
  dsimp only [PreKeySignalMessageOwn]; sym_open_inv as ⟨pad7Pm, _, hpad7Pm⟩
  mdp_split_uninit (spF + 0xd8#64) [0x1b8, 48, 0xd0]
  have heval_eq := evalTryDecryptWithState_dev32_eq realCrypto.F realPqxdhPrims.K synOpkProtocolOps
    sd pm.message .preKey rName rDev32 rDev lName lDev32 lDev tape hr32 hl32
  -- 1. `b04Win19a0Atom@0x13c` (`+0x1adc -> +0x1c0c`)
  refine mdp_with_maxLog bug04MdpAtom.id b04Win19a0Atom 0x19a0 hlog (by sep_frame; exact Entails.rfl) ?_
  refine reaches_with_sub bug04MdpAtom b04Win19a0Atom 0x19a0 0x13c hmdp hno_ven b04Win19a0Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hsub1adc hven1adc => ?_
  have _ := hsub1adc; have _ := hven1adc b04Win19a0Atom.id 0x158
  rw [regs_eq_of_fields r1adc { r1adc with sp := spF, x19 := a.futPtr } (hsp := hr_sp) (h19 := hr_19)]
  sym_steps 7
  have hcall_try := htry_dec (spF + 0x290#64) (spF + 0xa80#64) a.remoteAddrPtr a.localAddrPtr
    a.ctPtr nextPtr dqR dqL dqCt dqTape sd pm.message innerAddrs .preKey 0#64
    rName rDev32 lName lDev32 tape pa sa
  dsimp only [tryDecryptWithStateSpec] at hcall_try
  rw [heval_eq, htry_ok] at hcall_try
  simp only [LibsignalBinary.Proofs.Cli.HrmSpecs.HrmEval.isPanic, Bool.false_eq_true, ↓reduceIte] at hcall_try
  have htry_st : tryDecryptStackNeed m synOpkProtocolOps ≤ rem := by omega
  have htry_p : tryDecryptPhysCost synOpkProtocolOps pm.message.ciphertext.length ≤ pa := by omega
  have htry_s : tryDecryptSlotsCost synOpkProtocolOps pm.message.ciphertext.length ≤ sa := by omega
  sym_call (liftSubAtomOk bug04MdpAtom.id b04Win19a0Atom 0x19a0 hcall_try)
  have hcsTry := ‹CalleeSavedPreserved _ _›
  sym_open_inv as ⟨pa1, sa1, np', tp', hpa1, hsa1⟩
  refine reaches_apply_sub (repack_pksm_addrs hct_248 hpad7Pm hr32 hl32)
    (by sep_frame; exact Entails.rfl) ?_
  dsimp only [PollReadyVecResultOwn, resultOkNeg2Word]
  rw [show (spF + 0x290#64) + 8#64 = spF + 0x298#64 by bv_omega,
      show (spF + 0x290#64) + 32#64 = spF + 0x2b0#64 by bv_omega]
  sym_open_inv as ⟨tail16Ok, _, htail16Ok⟩
  sym_steps 11; sym_bind_regs r1c0c
  have hsimd_1c0c : SimdV10To15Eq rb0 r1c0c := mdp_simd_after_call hsimd hcsTry
  mdp_exit_to bug04MdpAtom.id ctx 0x1c0c#64
  -- 2. `b04Win1c0cAtom` (`+0x1c0c -> +0x3354`)
  mdp_split_uninit (spF + 0x3d0#64) [344, 0x558]
  sep_rw [(relocAt_of_relocHead (relocHead_sessionStructure m.Block sd''))
    (spF + 0xa80#64) (spF + 0x3d0#64) (by dsimp only [spF]; bv_omega)]
  sym_open_inv as ⟨ssBs344, hss344⟩
  refine reaches_with_sub bug04MdpAtom b04Win1c0cAtom 0x1c0c 0 hmdp hno_ven b04Win1c0cAtom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hsub1c0c hven1c0c => ?_
  have _ := hsub1c0c; have _ := hven1c0c b04Win1c0cAtom.id 0xc; have _ := hven1c0c b04Win1c0cAtom.id 0x18
  sym_steps 3
  have hmc344_len : ssBs344.length = (BitVec.zeroExtend 64 (BitVec.truncate 32 344#64)).toNat := hss344
  have h344n : (BitVec.zeroExtend 64 (BitVec.truncate 32 344#64)).toNat = 344 := rfl
  have hmc344_dst : (spF + 0x3d0#64).toNat + (BitVec.zeroExtend 64 (BitVec.truncate 32 344#64)).toNat ≤ 2 ^ 64 := by
    rw [h344n]; clear * - hsp_lt; bv_omega
  have hmc344_src : (spF + 0xa80#64).toNat + (BitVec.zeroExtend 64 (BitVec.truncate 32 344#64)).toNat ≤ 2 ^ 64 := by
    rw [h344n]; clear * - hsp_lt; bv_omega
  sym_call (liftSubSymOk bug04MdpAtom.id b04Win1c0cAtom 0x1c0c (hmem_ok .full ssBs344))
  have hcsMc := ‹CalleeSavedPreserved _ _›
  refine reaches_apply_sub
    (sepImp_mp_swap (ptsTo (spF + 0x3d0#64) .full ssBs344)
      (SessionStructureOwn m.Block (spF + 0x3d0#64) .full sd''))
    (by sep_frame; exact Entails.rfl) ?_
  sym_steps 2
  have hset_st : synOpkProtocolOps.callStack ≤ rem := by omega
  have hset_p : synOpkProtocolOps.callPhys ≤ pa1 := by omega
  have hset_s : synOpkProtocolOps.callSlots ≤ sa1 := by omega
  have hf_e0_al : (a.futPtr + 0xe0#64).toNat % 8 = 0 := by bv_omega
  have hf_e0_nz : a.futPtr + 0xe0#64 ≠ 0#64 := by bv_omega
  sym_call (liftSubSymOk bug04MdpAtom.id b04Win1c0cAtom 0x1c0c
    (pext.session_record_set_state_ok trivial (a.futPtr + 0xe0#64) (spF + 0x3d0#64)
      [] (some sd) sd'' pa1 sa1))
  have hcsSet := ‹CalleeSavedPreserved _ _›
  sym_steps 2; sym_bind_regs r3354
  have hsimd_3354 : SimdV10To15Eq rb0 r3354 :=
    mdp_simd_after_call (mdp_simd_after_call hsimd_1c0c hcsMc) hcsSet
  mdp_exit_to bug04MdpAtom.id ctx 0x3354#64
  mdp_forget_u64s (spF + 0x3a0#64) [_, _, _]
  mdp_forget [(spF + 0x78#64, 8), (spF + 0x98#64, 8), (spF + 0xb8#64, 8), (spF + 0xc0#64, 8),
    (spF + 0xd0#64, 8), (spF + 0x390#64, 8), (spF + 0x39c#64, 1)]
  refine reaches_forget_at (spF + 0x2b0#64) 16 ?_ (hlen := htail16Ok)
  refine reaches_forget_at (spF + 0xa80#64) 344 ?_ (hlen := hss344)
  mdp_merge_uninit (spF + 0x78#64) [8, 0x18, 8, 0x18, 8, 8, 8, 8, 0x1b8]
  mdp_merge_uninit (spF + 0x2b0#64) [16, 0xd0, 8, 4, 1, 3, 24]
  mdp_merge_uninit (spF + 0x3d0#64) [344, 0x558, 344, 0x88]
  exact Reaches.mono_pre (by dsimp only [spF, resultOkNeg2Word, ptsToU64]; sep_perm)
    (hcont r3354 pa1 sa1 np' tp' rfl rfl rfl rfl rfl rfl rfl hsimd_3354 (by omega) (by omega))

/-! ## 4. Stages 4a & 4b: `save_identity`, `mark_kyber_pre_key_used`, Skipped `remove_pre_key`, `store_session`, & Return -/

private theorem b04_stage4a_save_id_mark_kpk_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (a : MdpArgs) {abortEnv Frame : SepProp}
    (sdeps : CliExtStoresSpqr onExit pl ctx m realCrypto.F realPqxdhPrims.K synOpkProtocolOps cliStoresSpqrOps abortEnv)
    {rb0 r3354 : MachineRegs} {rem pa sa : Nat} {dqCt dqR dqFs : Dfrac}
    {entries : FsPath → Option FsEntry} {pm : PreKeySignalMessage} {kp : KyberPayload}
    {opkId : BitVec 32} {innerAddrs : Option (List (BitVec 8))}
    {rName : List (BitVec 8)} {rDev : BitVec 8}
    {chIdPeers chKpkOt chKpkLr chKpkOt' chKpkLr' : DirChanges}
    {pko20 pt : List (BitVec 8)} {post : BitVec 64 → SepProp}
    (hplR : RuntimePlacement pl) (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hmdp : ctx ⊢ CodeAtomLoaded bug04MdpAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hvt : ctx ⊢ StoresTraitVtablesLoaded pl)
    (ha : B04MdpArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3280 ≤ rb0.sp.toNat)
    (hrem : 128 + m.mallocStackNeed + m.freeStackNeed + cliStoresSpqrOps.pollStack ≤ rem)
    (hrn : rName.length ≤ 8180) (hch_peers : chIdPeers.length ≤ 64)
    (hch_ot : chKpkOt.length ≤ 64) (hch_lr : chKpkLr.length ≤ 64)
    (hv_peers : DirValidRead entries identitiesDirBytes chIdPeers rName)
    (hpeer : evalPeerIdentity entries chIdPeers rName = some none)
    (hv_ot : DirValidRead entries oneTimeKyberDirBytes chKpkOt (decimalBytes kp.preKeyId.toNat))
    (hv_lr_bk : DirValidRead entries lastResortKyberDirBytes chKpkLr
      (decimalBytes kp.preKeyId.toNat ++ baseKeysSuffixBytes))
    (hmark_ok : evalMarkKyberUsed entries chKpkOt chKpkLr kp.preKeyId pm.signedPreKeyId pm.baseKey =
      (true, chKpkOt', chKpkLr'))
    (hpko_match : MdpPko20Match (some (kp.preKeyId, pm.signedPreKeyId)) (some opkId) pko20)
    (hpa : mallocPhysCost 32 + cliStoresSpqrOps.pollPhys +
      mallocPhysCost 32 + cliStoresSpqrOps.keyPollPhys ≤ pa)
    (hsa : mallocSlotsCost 32 + cliStoresSpqrOps.pollSlots +
      mallocSlotsCost 32 + cliStoresSpqrOps.keyPollSlots ≤ sa)
    (hr_sp : r3354.sp = rb0.sp - 0xcd0#64) (hr_19 : r3354.x19 = a.futPtr)
    (hr_23 : r3354.x23 = resultOkNeg2Word)
    (hr_24 : r3354.x24 = (rb0.sp - 0xcd0#64) + 0x360#64)
    (hr_25 : r3354.x25 = a.pollSretPtr)
    (hr_26 : r3354.x26 = (rb0.sp - 0xcd0#64) + 0x230#64)
    (hr_28 : r3354.x28 = a.cxPtr) (hsimd : SimdV10To15Eq rb0 r3354)
    (hcont : ∀ (r02b8 : MachineRegs) (futK : BitVec 64) (vecBs24 tail40K : List (BitVec 8))
      (paK saK : Nat),
      r02b8.sp = rb0.sp - 0xcd0#64 → r02b8.x19 = a.futPtr → r02b8.x23 = resultOkNeg2Word →
      r02b8.x24 = (rb0.sp - 0xcd0#64) + 0x360#64 → r02b8.x25 = a.pollSretPtr →
      r02b8.x26 = (rb0.sp - 0xcd0#64) + 0x230#64 → r02b8.x28 = a.cxPtr →
      SimdV10To15Eq rb0 r02b8 → futK ≠ 0#64 → futK.toNat + 32 ≤ 2 ^ 64 →
      vecBs24.length = 24 → tail40K.length = 40 →
      pa - (mallocPhysCost 32 + cliStoresSpqrOps.pollPhys +
        mallocPhysCost 32 + cliStoresSpqrOps.keyPollPhys) ≤ paK →
      sa - (mallocSlotsCost 32 + cliStoresSpqrOps.pollSlots +
        mallocSlotsCost 32 + cliStoresSpqrOps.keyPollSlots) ≤ saK →
      let spF := rb0.sp - 0xcd0#64
      Reaches onExit (pl.atomAddr bug04MdpAtom.id + 0x02b8#64)
        (ctx ∗ regsOwn r02b8 ∗ StackBelow spF rem ∗
          MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗ ptsToUninit (a.futPtr + 0x250#64) 0x30 ∗
          ptsToU32 (a.futPtr + 0x280#64) .full (word32OfBytesLE vecBs24 0) ∗
          ptsToU128 (a.futPtr + 0x284#64) .full (word128OfBytesLE (vecBs24.drop 4) 0) ∗
          ptsToU32 (a.futPtr + 0x294#64) .full (word32OfBytesLE (vecBs24.drop 20) 0) ∗
          ptsToUninit (a.futPtr + 0x298#64) 0x14 ∗ ptsToU8 (a.futPtr + 0x2ac#64) .full 0#8 ∗
          ptsToUninit (a.futPtr + 0x2ad#64) 0x1b ∗ ptsToU64 (a.futPtr + 0x2c8#64) .full futK ∗
          ptsToU64 (a.futPtr + 0x2d0#64) .full (pl.atomAddr markKyberPreKeyUsedFutVtAtom.id) ∗
          ptsToUninit (a.futPtr + 0x2d8#64) 0x4e8 ∗ ptsToUninit futK 32 ∗ m.Block futK 32 ∗
          ptsToUninit spF 0x3d0 ∗ ptsToU64 (spF + 0x3d0#64) .full resultOkNeg2Word ∗
          ptsTo (spF + 0x3d8#64) .full tail40K ∗ ptsToUninit (spF + 0x400#64) 0x860 ∗
          (ptsTo (a.pollSretPtr + 8#64) .full vecBs24 -∗
            RustVecU8Own m.Block (a.pollSretPtr + 8#64) .full pt) ∗
          PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
          CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
          DirOwn m.Block (a.identityStorePtr + 40#64)
            (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full
            (dirUpsert chIdPeers rName pm.identityKey.publicKey.serialize) ∗
          DirOwn m.Block a.kyberPreKeyStorePtr
            (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 .full chKpkOt' ∗
          DirOwn m.Block (a.kyberPreKeyStorePtr + 40#64)
            (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 .full chKpkLr' ∗
          openatCap ∗ fsEntries dqFs entries ∗ m.Heap paK saK ∗ Frame) post) :
    let spF := rb0.sp - 0xcd0#64
    Reaches onExit (pl.atomAddr bug04MdpAtom.id + 0x3354#64)
      (ctx ∗ regsOwn r3354 ∗ StackBelow spF rem ∗
        MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗ ptsToUninit (a.futPtr + 0x250#64) 8 ∗
        ptsTo (a.futPtr + 0x258#64) .full pko20 ∗ ptsToUninit (a.futPtr + 0x26c#64) 0x2c ∗
        ptsTo (a.futPtr + 0x298#64) .full pko20 ∗ ptsToU8 (a.futPtr + 0x2ac#64) .full 0#8 ∗
        ptsToUninit (a.futPtr + 0x2ad#64) 0x513 ∗ ptsToUninit spF 0x68 ∗
        ptsToU64 (spF + 0x68#64) .full (a.ctPtr + 0xc8#64) ∗
        ptsToU64 (spF + 0x70#64) .full a.remoteAddrPtr ∗ ptsToUninit (spF + 0x78#64) 0x218 ∗
        ptsToU64 (spF + 0x290#64) .full resultOkNeg2Word ∗
        RustVecU8Own m.Block (spF + 0x298#64) .full pt ∗ ptsToUninit (spF + 0x2b0#64) 0x108 ∗
        ptsToU64 (spF + 0x3b8#64) .full 0#64 ∗ ptsToU64 (spF + 0x3c0#64) .full 8#64 ∗
        ptsToU64 (spF + 0x3c8#64) .full 0#64 ∗ ptsToUninit (spF + 0x3d0#64) 0x890 ∗
        PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
        CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
        DirOwn m.Block (a.identityStorePtr + 40#64)
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
        DirOwn m.Block a.kyberPreKeyStorePtr
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 .full chKpkOt ∗
        DirOwn m.Block (a.kyberPreKeyStorePtr + 40#64)
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 .full chKpkLr ∗
        openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa sa ∗ Frame) post := by
  dsimp only; set spF := rb0.sp - 0xcd0#64
  have hsret_48 : a.pollSretPtr.toNat + 48 ≤ 2 ^ 64 := ha.2.2.1
  have hfut_bnd : a.futPtr.toNat + 0x7c0 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
  have hid80 : a.identityStorePtr.toNat + 80 ≤ 2 ^ 64 :=
    ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hkpk80 : a.kyberPreKeyStorePtr.toNat + 80 ≤ 2 ^ 64 :=
    ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have hsp_lt : spF.toNat + 0xc60 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have h3d0_al : (spF + 0x3d0#64).toNat % 8 = 0 := by dsimp only [spF]; bv_omega
  have h3d0_48 : (spF + 0x3d0#64).toNat + 48 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hdealloc_ok := fun ptr req pa' sa' =>
    dealloc_no_refund_in_rt_ctx m ptr req pa' sa' hplR hrt hm
  rcases hpko_match with ⟨hpko20, ⟨hpko_w0, _⟩, hpko_w8, hpko_w12, hpko_w16⟩
  refine reaches_apply_sub (reloc_vecU8 m.Block .full pt (spF + 0x298#64) (a.pollSretPtr + 8#64)
    (by bv_omega)) (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨vecBs24, hvec24⟩
  have hvec_sp := split_vec24_4_16_4 (spF + 0x298#64) hvec24
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hvec_sp; sep_rw [Entails.of_eq hvec_sp]
  mdp_split_uninit (a.futPtr + 0x26c#64) [0x14, 4, 16, 4]
  mdp_split_uninit (a.futPtr + 0x2ad#64) [3, 8, 8, 4, 4, 8, 8, 0x4e8]
  mdp_split_uninit (spF + 0x78#64) [0x1f8, 16, 4, 12]
  mdp_split_uninit (spF + 0x2b0#64) [0x20, 32, 4, 0xc4]
  mdp_split_uninit (spF + 0x3d0#64) [48, 0x860]
  -- 1. `b04Win3354Atom` (`+0x3354 -> +0x01e0`)
  have hp98 := ptsToU64_pair_eq (a.futPtr + 0x98#64) a.identityStorePtr (pl.atomAddr identityStoreVtAtom.id)
  have hp68 := ptsToU64_pair_eq (spF + 0x68#64) (a.ctPtr + 0xc8#64) a.remoteAddrPtr
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp98 hp68
  dsimp only [MdpArgsBlock]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sep_rw [Entails.of_eq hp98, Entails.of_eq hp68]
  refine reaches_pers_extract (mdp_vt_save_id hvt) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_with_sub bug04MdpAtom b04Win3354Atom 0x3354 0 hmdp hno_ven b04Win3354Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hsub3354 _ => ?_
  have _ := hsub3354
  rw [regs_eq_of_fields r3354
    { r3354 with sp := spF, x19 := a.futPtr, x23 := resultOkNeg2Word,
                 x24 := spF + 0x360#64, x25 := a.pollSretPtr,
                 x26 := spF + 0x230#64, x28 := a.cxPtr }
    (hsp := hr_sp) (h19 := hr_19) (h23 := hr_23) (h24 := hr_24)
    (h25 := hr_25) (h26 := hr_26) (h28 := hr_28)]
  sym_steps to 0x80; sym_step; sym_bind_regs rCallS
  have hsimdCS : SimdV10To15Eq rb0 rCallS := simdV10To15Eq_upd hsimd
  refine reaches_blr_call (rb := rCallS) (cap := rem)
    (nextPc := (shiftAtomPl pl bug04MdpAtom.id b04Win3354Atom.id 0x3354).atomAddr b04Win3354Atom.id + 0x84#64)
    (AbiCallOk.mono_ctx (sepConj_elim_right _ _)
      (sdeps.save_identity_ok a.identityStorePtr a.remoteAddrPtr (a.ctPtr + 0xc8#64) pa sa))
    hspF_al rfl (by dsimp [saveIdentitySpec, boxed32Ptr3TraitSpec]; omega)
    (by dsimp only [rCallS, saveIdentitySpec, boxed32Ptr3TraitSpec]
        rw [pure_eq_emp ⟨rfl, rfl, rfl, by omega, by omega⟩, emp_sepConj]; sep_frame; exact Entails.rfl)
    fun rS1 hcsS1 => ?_
  dsimp only [saveIdentitySpec, boxed32Ptr3TraitSpec]; sym_open_inv as ⟨hvtS1⟩
  have hsimdS1 : SimdV10To15Eq rb0 rS1 := simdV10To15Eq_step hsimdCS hcsS1
  let futS := rS1.x0
  rw [regs_eq_of_fields rS1
    { rS1 with sp := spF, x1 := pl.atomAddr saveIdentityFutVtAtom.id, x19 := a.futPtr,
               x24 := spF + 0x360#64, x25 := a.pollSretPtr, x26 := spF + 0x230#64,
               x28 := a.cxPtr }
    (hsp := hcsS1.sp_eq) (h1 := hvtS1) (h19 := hcsS1.x19_eq) (h24 := hcsS1.x24_eq)
    (h25 := hcsS1.x25_eq) (h26 := hcsS1.x26_eq) (h28 := hcsS1.x28_eq)]
  sym_steps; sym_bind_regs r01e0
  have hsimd01e0 : SimdV10To15Eq rb0 r01e0 := simdV10To15Eq_upd hsimdS1
  mdp_exit_to bug04MdpAtom.id ctx 0x01e0#64
  -- 2. `b04Win01e0Atom@0` (`+0x01e0 -> +0x0080`)
  dsimp only [PreKeySignalMessageOwn]; sym_open_inv as ⟨pad7Pm, hct248_p, hpad7Pm⟩
  sep_rw [cliAddressOwn_split_ref m.Block a.remoteAddrPtr dqR rName rDev]
  sym_open_inv as ⟨pad7R, hpad7R⟩
  refine reaches_with_fut_vt sdeps.vt_save_identity (by sep_frame; exact Entails.rfl) ?_; dsimp only
  refine reaches_pers_extract (mdp_vt_mark_kpk hvt) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_with_sub bug04MdpAtom b04Win01e0Atom 0x01e0 0 hmdp hno_ven b04Win01e0Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hsub01e0 hven01e0 => ?_
  have _ := hsub01e0; have _ := hven01e0 b04Win01e0Atom.id 0x78
  sym_steps 3; sym_step; sym_bind_regs rPollS
  have hsimdPS : SimdV10To15Eq rb0 rPollS := simdV10To15Eq_upd hsimd01e0
  refine reaches_blr_call (rb := rPollS) (cap := rem)
    (nextPc := (shiftAtomPl pl bug04MdpAtom.id b04Win01e0Atom.id 0x01e0).atomAddr b04Win01e0Atom.id + 0x10#64)
    (AbiCallOk.mono_ctx (sepConj_elim_right _ _)
      (sdeps.poll_save_identity_ok (spF + 0x3d0#64) futS a.identityStorePtr a.remoteAddrPtr
        (a.ctPtr + 0xc8#64) dqR dqCt dqFs entries chIdPeers rName rDev pm.identityKey
        (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32)))
    hspF_al rfl (by dsimp [saveIdentityPollSpec]; omega)
    (by dsimp only [rPollS, saveIdentityPollSpec]
        rw [pure_eq_emp ⟨rfl, rfl, h3d0_al, h3d0_48, hid80, hrn, hch_peers, hv_peers, by omega, by omega⟩,
          emp_sepConj]; sep_frame; exact Entails.rfl) fun rS2 hcsS2 => ?_
  dsimp only [saveIdentityPollSpec]; sym_open_inv as ⟨paS, saS, hpaS, hsaS⟩
  have hsimdS2 : SimdV10To15Eq rb0 rS2 := simdV10To15Eq_step hsimdPS hcsS2
  rw [hpeer]; dsimp only [PollReadyBoolResultOwn]; sym_open_inv as ⟨tail39S, _, hl39S⟩
  rw [show (spF + 0x3d0#64) + 8#64 = spF + 0x3d8#64 by bv_omega,
      show (spF + 0x3d0#64) + 9#64 = (spF + 0x3d8#64) + 1#64 by bv_omega]
  sep_rw [Entails.of_eq (join_bool_tail40 (spF + 0x3d8#64) 0#8 hl39S)]
  have hbs40S_len : ((0#8 : BitVec 8) :: tail39S).length = 40 := by simp [hl39S]
  have hsp40S := split_tail40_for_exit (spF + 0x3d8#64) hbs40S_len
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hsp40S; sep_rw [Entails.of_eq hsp40S]
  sep_rw [cliAddressOwn_of_ref m.Block a.remoteAddrPtr dqR rName rDev hpad7R]
  refine reaches_bupd_sub
    (boxedFut32Ptr3_to_raw m.Block futS a.identityStorePtr a.remoteAddrPtr (a.ctPtr + 0xc8#64) 1#8)
    (by sep_frame; exact Entails.rfl) ?_
  dsimp only [BoxedFutRawOwn]; sym_open_inv as ⟨hfutS_nz, _, hfutS_32⟩
  rw [regs_eq_of_fields rS2
    { rS2 with sp := spF, x19 := a.futPtr, x24 := spF + 0x360#64, x25 := a.pollSretPtr,
               x26 := spF + 0x230#64, x28 := a.cxPtr }
    (hsp := hcsS2.sp_eq) (h19 := hcsS2.x19_eq) (h24 := hcsS2.x24_eq)
    (h25 := hcsS2.x25_eq) (h26 := hcsS2.x26_eq) (h28 := hcsS2.x28_eq)]
  sym_steps to 0x5c; sym_bind_regs rPreDS
  have hsimdPreDS : SimdV10To15Eq rb0 rPreDS := simdV10To15Eq_upd hsimdS2
  mdp_drop_noop pl bug04MdpAtom.id ctx b04Win01e0Atom 0x01e0 rPreDS spF rem 0x68#64
    hspF_al sdeps.fut_drop_noop_ok rDS hcsDS
  have hsimdDS : SimdV10To15Eq rb0 rDS := simdV10To15Eq_step hsimdPreDS hcsDS
  rw [regs_eq_of_fields rDS
    { rDS with sp := spF, x19 := a.futPtr, x20 := pl.atomAddr saveIdentityFutVtAtom.id,
               x21 := futS, x23 := resultOkNeg2Word, x24 := spF + 0x360#64,
               x25 := a.pollSretPtr, x26 := spF + 0x230#64, x28 := a.cxPtr }
    (hsp := hcsDS.sp_eq) (h19 := hcsDS.x19_eq) (h20 := hcsDS.x20_eq) (h21 := hcsDS.x21_eq)
    (h23 := hcsDS.x23_eq) (h24 := hcsDS.x24_eq) (h25 := hcsDS.x25_eq) (h26 := hcsDS.x26_eq)
    (h28 := hcsDS.x28_eq)]
  have hfree_rem : m.freeStackNeed ≤ rem := by omega
  sym_steps to 0x78
  sym_call (liftSubSymOk bug04MdpAtom.id b04Win01e0Atom 0x01e0 (hdealloc_ok futS 32 paS saS))
  have hcsDeS := ‹CalleeSavedPreserved _ _›
  mdp_forget_u64s (a.futPtr + 0x2b0#64) [_, _]
  have hpko_w5 := split_pko20_words5 (a.futPtr + 0x298#64) hpko20
  have hpko_16 := split_pko20_16_4 (a.futPtr + 0x298#64) hpko20
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpko_w5 hpko_16
  sep_rw [Entails.of_eq hpko_w5]; rw [hpko_w0]; sym_steps to 0x98
  rw [← hpko_w0]; sep_rw [Entails.of_eq hpko_w5.symm, Entails.of_eq hpko_16]; sym_steps 4
  have hpko_dst_16 := split_pko20_16_4 (a.futPtr + 0x2b0#64) hpko20
  have hpko_dst_w5 := split_pko20_words5 (a.futPtr + 0x2b0#64) hpko20
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpko_dst_16 hpko_dst_w5
  sep_rw [Entails.of_eq hpko_dst_16.symm, Entails.of_eq hpko_dst_w5]
  rw [hpko_w8, hpko_w12, hpko_w16]
  have hpc8 := ptsToU64_pair_eq (a.futPtr + 0xc8#64) a.kyberPreKeyStorePtr (pl.atomAddr kyberPreKeyStoreVtAtom.id)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpc8; sep_rw [Entails.of_eq hpc8]
  sym_steps to 0xc8; sym_step; sym_bind_regs rCallK
  have hsimdCK : SimdV10To15Eq rb0 rCallK := mdp_simd_after_call hsimdDS hcsDeS
  refine reaches_blr_call (rb := rCallK) (cap := rem)
    (nextPc := (shiftAtomPl pl bug04MdpAtom.id b04Win01e0Atom.id 0x01e0).atomAddr b04Win01e0Atom.id + 0xcc#64)
    (AbiCallOk.mono_ctx (sepConj_elim_right _ _)
      (sdeps.mark_kpk_ok a.kyberPreKeyStorePtr (a.ctPtr + 0xa8#64) kp.preKeyId pm.signedPreKeyId paS saS))
    hspF_al rfl (by dsimp [markKyberPreKeyUsedSpec]; omega)
    (by dsimp only [rCallK, markKyberPreKeyUsedSpec]
        have ht1 : (BitVec.zeroExtend 64 kp.preKeyId).truncate 32 = kp.preKeyId := by bv_omega
        have ht2 : (BitVec.zeroExtend 64 pm.signedPreKeyId).truncate 32 = pm.signedPreKeyId := by bv_omega
        rw [pure_eq_emp ⟨rfl, ht1, ht2, rfl, by omega, by omega⟩, emp_sepConj]
        sep_frame; exact Entails.rfl) fun rK1 hcsK1 => ?_
  dsimp only [markKyberPreKeyUsedSpec]; sym_open_inv as ⟨hvtK1⟩
  have hsimdK1 : SimdV10To15Eq rb0 rK1 := simdV10To15Eq_step hsimdCK hcsK1
  let futK := rK1.x0
  rw [regs_eq_of_fields rK1
    { rK1 with sp := spF, x1 := pl.atomAddr markKyberPreKeyUsedFutVtAtom.id, x19 := a.futPtr,
               x24 := spF + 0x360#64, x25 := a.pollSretPtr, x26 := spF + 0x230#64,
               x28 := a.cxPtr }
    (hsp := hcsK1.sp_eq) (h1 := hvtK1) (h19 := hcsK1.x19_eq) (h24 := hcsK1.x24_eq)
    (h25 := hcsK1.x25_eq) (h26 := hcsK1.x26_eq) (h28 := hcsK1.x28_eq)]
  sym_steps; sym_bind_regs r0080
  have hsimd0080 : SimdV10To15Eq rb0 r0080 := simdV10To15Eq_upd hsimdK1
  mdp_exit_to bug04MdpAtom.id ctx 0x0080#64
  -- 3. `b04Win0000Atom@0x80` (`+0x0080 -> +0x02b8`)
  rw [← hpko_w8, ← hpko_w12, ← hpko_w16]
  sep_rw [Entails.of_eq hpko_dst_w5.symm, Entails.of_eq hpko_16.symm,
    Entails.of_eq hp98.symm, Entails.of_eq hpc8.symm]
  refine reaches_forget_at (a.futPtr + 0x258#64) 20 ?_ (hlen := hpko20)
  refine reaches_forget_at (a.futPtr + 0x298#64) 20 ?_ (hlen := hpko20)
  refine reaches_forget_at (a.futPtr + 0x2b0#64) 20 ?_ (hlen := hpko20)
  rw [hpko_w12, hpko_w16]
  refine reaches_forget_vec24_split (spF + 0x298#64)
    (by dsimp only [ptsToU32, ptsToU128]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
        sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_pair128_u32 (spF + 0x2d0#64)
    (by dsimp only [ptsToU32]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
        sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_poll48_split (spF + 0x3d0#64)
    (by dsimp only [ptsToU64, ptsToU32, ptsToU128]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
        sep_frame; exact Entails.rfl) ?_
  mdp_forget_u64s (spF + 0x3b8#64) [_, _, _]
  mdp_forget [(spF + 0x68#64, 16), (spF + 0x270#64, 16), (spF + 0x280#64, 4), (spF + 0x290#64, 8)]
  mdp_merge_uninit (a.futPtr + 0x250#64) [8, 20, 0x14]
  mdp_merge_uninit (a.futPtr + 0x2ad#64) [3, 20, 4]
  mdp_merge_uninit spF [0x68, 16, 0x1f8, 16, 4, 12, 8, 24, 0x20, 36, 0xc4, 24]
  refine reaches_with_fut_vt sdeps.vt_mark_kpk (by sep_frame; exact Entails.rfl) ?_; dsimp only
  refine reaches_with_sub bug04MdpAtom b04Win0000Atom 0x0000 0x80 hmdp hno_ven b04Win0000Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hsub80 _ => ?_
  have _ := hsub80; sym_steps 3; sym_step; sym_bind_regs rPollK
  have hsimdPK : SimdV10To15Eq rb0 rPollK := simdV10To15Eq_upd hsimd0080
  refine reaches_blr_call (rb := rPollK) (cap := rem)
    (nextPc := (shiftAtomPl pl bug04MdpAtom.id b04Win0000Atom.id 0x0000).atomAddr b04Win0000Atom.id + 0x90#64)
    (AbiCallOk.mono_ctx (sepConj_elim_right _ _)
      (sdeps.poll_mark_kpk_ok (spF + 0x3d0#64) futK a.kyberPreKeyStorePtr (a.ctPtr + 0xa8#64)
        kp.preKeyId pm.signedPreKeyId dqCt dqFs entries chKpkOt chKpkLr pm.baseKey
        (paS - mallocPhysCost 32) (saS - mallocSlotsCost 32)))
    hspF_al rfl (by dsimp [markKyberPreKeyUsedPollSpec]; omega)
    (by dsimp only [rPollK, markKyberPreKeyUsedPollSpec]
        rw [pure_eq_emp ⟨rfl, rfl, h3d0_al, h3d0_48, hkpk80, hch_ot, hch_lr, hv_ot, hv_lr_bk,
          by omega, by omega⟩, emp_sepConj]; sep_frame; exact Entails.rfl) fun rK2 hcsK2 => ?_
  dsimp only [markKyberPreKeyUsedPollSpec]; sym_open_inv as ⟨paK, saK, hpaK, hsaK⟩
  rw [hmark_ok]; dsimp only [PollReadyUnitResultOwn]; simp only [↓reduceIte]
  sym_open_inv as ⟨tail40K, _, ht40K⟩
  have hsimdK2 : SimdV10To15Eq rb0 rK2 := simdV10To15Eq_step hsimdPK hcsK2
  refine reaches_bupd_sub
    (boxedFut32MarkKyber_to_raw m.Block futK a.kyberPreKeyStorePtr (a.ctPtr + 0xa8#64)
      kp.preKeyId pm.signedPreKeyId 1#8) (by sep_frame; exact Entails.rfl) ?_
  dsimp only [BoxedFutRawOwn]; sym_open_inv as ⟨hfutK_nz, _, hfutK_32⟩
  refine reaches_apply_sub (repack_pksm_own hct248_p hpad7Pm) (by sep_frame; exact Entails.rfl) ?_
  rw [show (spF + 0x3d0#64) + 8#64 = spF + 0x3d8#64 by bv_omega]
  rw [regs_eq_of_fields rK2
    { rK2 with sp := spF, x19 := a.futPtr, x24 := spF + 0x360#64, x25 := a.pollSretPtr,
               x26 := spF + 0x230#64, x28 := a.cxPtr }
    (hsp := hcsK2.sp_eq) (h19 := hcsK2.x19_eq) (h24 := hcsK2.x24_eq)
    (h25 := hcsK2.x25_eq) (h26 := hcsK2.x26_eq) (h28 := hcsK2.x28_eq)]
  sym_steps; sym_bind_regs r02b8
  have hsimd02b8 : SimdV10To15Eq rb0 r02b8 := simdV10To15Eq_upd hsimdK2
  mdp_exit_to bug04MdpAtom.id ctx 0x02b8#64
  exact Reaches.mono_pre
    (by dsimp only [MdpArgsBlock, spF, resultOkNeg2Word, ptsToU64, ptsToU32, ptsToU128, ptsToU8]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_cancel)
    (hcont r02b8 futK vecBs24 tail40K paK saK rfl rfl rfl rfl rfl rfl rfl
      hsimd02b8 hfutK_nz hfutK_32 hvec24 ht40K (by omega) (by omega))

private theorem b04_stage4b_store_and_ret_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (a : MdpArgs) {abortEnv Frame Out : SepProp}
    (sdeps : CliExtStoresSpqr onExit pl ctx m realCrypto.F realPqxdhPrims.K synOpkProtocolOps cliStoresSpqrOps abortEnv)
    {rb0 r02b8 : MachineRegs} {rem pa sa : Nat} {futK : BitVec 64}
    {dqR : Dfrac} {rName : List (BitVec 8)} {rDev : BitVec 8}
    {chSess : DirChanges} {sd'' : ProtoSessionData}
    {pt vecBs24 tail40K serBs : List (BitVec 8)}
    (hplR : RuntimePlacement pl) (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hmdp : ctx ⊢ CodeAtomLoaded bug04MdpAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hvt : ctx ⊢ StoresTraitVtablesLoaded pl)
    (hdrop_ss : ∀ ptr sd pa' sa',
      AbiCallOk onExit (pl.atomAddr bug04DropSsId) ctx
        (dropGlueSessionStructureSpec m.Heap m.Block ptr sd pa' sa' m.freeStackNeed))
    (ha : B04MdpArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3280 ≤ rb0.sp.toNat)
    (hrem : 128 + m.mallocStackNeed + m.freeStackNeed + cliStoresSpqrOps.pollStack ≤ rem)
    (hrn : rName.length ≤ 8180) (hch_sess : chSess.length ≤ 64)
    (hser_bnd : cliStoresSpqrOps.sessSerBounded [] (some sd''))
    (hser_ok : cliStoresSpqrOps.sessEnc [] (some sd'') = some serBs)
    (hfutK_nz : futK ≠ 0#64) (_hfutK_32 : futK.toNat + 32 ≤ 2 ^ 64)
    (hvec24 : vecBs24.length = 24) (ht40K : tail40K.length = 40)
    (hpa : mallocPhysCost 32 + cliStoresSpqrOps.sessPollPhys ≤ pa)
    (hsa : mallocSlotsCost 32 + cliStoresSpqrOps.sessPollSlots ≤ sa)
    (hr_sp : r02b8.sp = rb0.sp - 0xcd0#64) (hr_19 : r02b8.x19 = a.futPtr)
    (hr_23 : r02b8.x23 = resultOkNeg2Word)
    (hr_24 : r02b8.x24 = (rb0.sp - 0xcd0#64) + 0x360#64)
    (hr_25 : r02b8.x25 = a.pollSretPtr)
    (hr_26 : r02b8.x26 = (rb0.sp - 0xcd0#64) + 0x230#64)
    (hr_28 : r02b8.x28 = a.cxPtr) (hsimd : SimdV10To15Eq rb0 r02b8)
    (hout : ∀ paT saT,
      pa - (mallocPhysCost 32 + cliStoresSpqrOps.sessPollPhys) ≤ paT →
      sa - (mallocSlotsCost 32 + cliStoresSpqrOps.sessPollSlots) ≤ saT →
      (PollReadyVecResultOwn m.Block a.pollSretPtr (some pt) ∗
        ptsToUninit a.futPtr 0x2ac ∗ ptsToU8 (a.futPtr + 0x2ac#64) .full 1#8 ∗
        ptsToUninit (a.futPtr + 0x2ad#64) 0x513 ∗
        CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
        DirOwn m.Block a.sessionStorePtr (pl.atomAddr cst8Atom.id) 8 .full
          (dirUpsert chSess (addressTextBytes rName rDev) serBs) ∗
        m.Heap paT saT ∗ Frame) ⊢ Out) :
    let spF := rb0.sp - 0xcd0#64
    Reaches onExit (pl.atomAddr bug04MdpAtom.id + 0x02b8#64)
      (ctx ∗ regsOwn r02b8 ∗ StackBelow spF rem ∗ ptsToUninit a.pollSretPtr 48 ∗
        ptsToUninit a.futPtr 0x70 ∗ MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
        SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] (some sd'') ∗
        ptsToUninit (a.futPtr + 0x250#64) 0x30 ∗
        ptsToU32 (a.futPtr + 0x280#64) .full (word32OfBytesLE vecBs24 0) ∗
        ptsToU128 (a.futPtr + 0x284#64) .full (word128OfBytesLE (vecBs24.drop 4) 0) ∗
        ptsToU32 (a.futPtr + 0x294#64) .full (word32OfBytesLE (vecBs24.drop 20) 0) ∗
        ptsToUninit (a.futPtr + 0x298#64) 0x14 ∗ ptsToU8 (a.futPtr + 0x2ac#64) .full 0#8 ∗
        ptsToUninit (a.futPtr + 0x2ad#64) 0x1b ∗ ptsToU64 (a.futPtr + 0x2c8#64) .full futK ∗
        ptsToU64 (a.futPtr + 0x2d0#64) .full (pl.atomAddr markKyberPreKeyUsedFutVtAtom.id) ∗
        ptsToUninit (a.futPtr + 0x2d8#64) 0x4e8 ∗ ptsToUninit futK 32 ∗ m.Block futK 32 ∗
        ptsToUninit spF 0x3d0 ∗ ptsToU64 (spF + 0x3d0#64) .full resultOkNeg2Word ∗
        ptsTo (spF + 0x3d8#64) .full tail40K ∗ ptsToUninit (spF + 0x400#64) 0x860 ∗
        MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗
        (ptsTo (a.pollSretPtr + 8#64) .full vecBs24 -∗
          RustVecU8Own m.Block (a.pollSretPtr + 8#64) .full pt) ∗
        CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
        DirOwn m.Block a.sessionStorePtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
        m.Heap pa sa ∗ Frame)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 3280) ∗ Out) := by
  dsimp only; set spF := rb0.sp - 0xcd0#64
  have hfut_bnd : a.futPtr.toNat + 0x7c0 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have hsp_lt : spF.toNat + 0xc60 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have h3d0_al : (spF + 0x3d0#64).toNat % 8 = 0 := by dsimp only [spF]; bv_omega
  have h3d0_48 : (spF + 0x3d0#64).toNat + 48 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hfree_rem : m.freeStackNeed ≤ rem := by omega
  have hdealloc_ok := fun ptr req pa' sa' =>
    dealloc_no_refund_in_rt_ctx m ptr req pa' sa' hplR hrt hm
  mdp_split_uninit spF [0x300, 32, 4, 12, 32, 4, 0xc, 16, 4, 16, 0x4c]
  mdp_split_uninit (a.futPtr + 0x2ad#64) [3, 8, 8, 8]
  have h40K_sp := split_tail40_for_exit (spF + 0x3d8#64) ht40K
  have hp88 := ptsToU64_pair_eq (a.futPtr + 0x88#64) a.sessionStorePtr (pl.atomAddr sessionStoreVtAtom.id)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h40K_sp hp88
  dsimp only [MdpArgsBlock]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sep_rw [Entails.of_eq h40K_sp, Entails.of_eq hp88]
  -- 1. `b04Win01e0Atom@0xd8` (`+0x02b8 -> +0x0398`): drop `futK`, skip `remove_pre_key`, `store_session`
  refine reaches_with_fut_vt sdeps.vt_mark_kpk (by sep_frame; exact Entails.rfl) ?_; dsimp only
  refine reaches_pers_extract (mdp_vt_store_session hvt) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_with_fut_vt sdeps.vt_store_session (by sep_frame; exact Entails.rfl) ?_; dsimp only
  refine reaches_with_sub bug04MdpAtom b04Win01e0Atom 0x01e0 0xd8 hmdp hno_ven b04Win01e0Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hsub2b8 hven2b8 => ?_
  have _ := hsub2b8; have _ := hven2b8 b04Win01e0Atom.id 0x118; have _ := hven2b8 b04Win01e0Atom.id 0x1ac
  rw [regs_eq_of_fields r02b8
    { r02b8 with sp := spF, x19 := a.futPtr, x23 := resultOkNeg2Word,
                 x24 := spF + 0x360#64, x25 := a.pollSretPtr,
                 x26 := spF + 0x230#64, x28 := a.cxPtr }
    (hsp := hr_sp) (h19 := hr_19) (h23 := hr_23) (h24 := hr_24)
    (h25 := hr_25) (h26 := hr_26) (h28 := hr_28)]
  sym_steps to 0xfc; sym_bind_regs rPreDK
  have hsimdPreDK : SimdV10To15Eq rb0 rPreDK := simdV10To15Eq_upd hsimd
  mdp_drop_noop pl bug04MdpAtom.id ctx b04Win01e0Atom 0x01e0 rPreDK spF rem 0x108#64
    hspF_al sdeps.fut_drop_noop_ok rDK hcsDK
  have hsimdDK : SimdV10To15Eq rb0 rDK := simdV10To15Eq_step hsimdPreDK hcsDK
  rw [regs_eq_of_fields rDK
    { rDK with sp := spF, x19 := a.futPtr, x20 := pl.atomAddr markKyberPreKeyUsedFutVtAtom.id,
               x21 := futK, x23 := resultOkNeg2Word, x24 := spF + 0x360#64,
               x25 := a.pollSretPtr, x26 := spF + 0x230#64, x28 := a.cxPtr }
    (hsp := hcsDK.sp_eq) (h19 := hcsDK.x19_eq) (h20 := hcsDK.x20_eq) (h21 := hcsDK.x21_eq)
    (h23 := hcsDK.x23_eq) (h24 := hcsDK.x24_eq) (h25 := hcsDK.x25_eq) (h26 := hcsDK.x26_eq)
    (h28 := hcsDK.x28_eq)]
  sym_steps to 0x118
  sym_call (liftSubSymOk bug04MdpAtom.id b04Win01e0Atom 0x01e0 (hdealloc_ok futK 32 pa sa))
  have hcsDeK := ‹CalleeSavedPreserved _ _›
  sym_steps to 0x134; sym_step; sym_bind_regs rCallT
  have hsimdCT : SimdV10To15Eq rb0 rCallT := mdp_simd_after_call hsimdDK hcsDeK
  refine reaches_blr_call (rb := rCallT) (cap := rem)
    (nextPc := (shiftAtomPl pl bug04MdpAtom.id b04Win01e0Atom.id 0x01e0).atomAddr b04Win01e0Atom.id + 0x138#64)
    (AbiCallOk.mono_ctx (sepConj_elim_right _ _)
      (sdeps.store_session_ok a.sessionStorePtr a.remoteAddrPtr (a.futPtr + 0xe0#64) pa sa))
    hspF_al rfl (by dsimp [storeSessionSpec, boxed32Ptr3TraitSpec]; omega)
    (by dsimp only [rCallT, storeSessionSpec, boxed32Ptr3TraitSpec]
        rw [pure_eq_emp ⟨rfl, rfl, rfl, by omega, by omega⟩, emp_sepConj]; sep_frame; exact Entails.rfl)
    fun rT1 hcsT1 => ?_
  dsimp only [storeSessionSpec, boxed32Ptr3TraitSpec]; sym_open_inv as ⟨hvtT1⟩
  have hsimdT1 : SimdV10To15Eq rb0 rT1 := simdV10To15Eq_step hsimdCT hcsT1
  let futT := rT1.x0
  refine reaches_forget_poll48_split (spF + 0x3d0#64)
    (by dsimp only [ptsToU64, ptsToU32, ptsToU128]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
        sep_frame; exact Entails.rfl) ?_
  sep_rw [cliAddressOwn_split_ref m.Block a.remoteAddrPtr dqR rName rDev]
  sym_open_inv as ⟨pad7R, hpad7R⟩
  rw [regs_eq_of_fields rT1
    { rT1 with sp := spF, x1 := pl.atomAddr storeSessionFutVtAtom.id, x19 := a.futPtr,
               x24 := spF + 0x360#64, x25 := a.pollSretPtr, x26 := spF + 0x230#64,
               x28 := a.cxPtr }
    (hsp := hcsT1.sp_eq) (h1 := hvtT1) (h19 := hcsT1.x19_eq) (h24 := hcsT1.x24_eq)
    (h25 := hcsT1.x25_eq) (h26 := hcsT1.x26_eq) (h28 := hcsT1.x28_eq)]
  sym_steps to 0x14c; sym_step; sym_bind_regs rPollT
  have hsimdPT : SimdV10To15Eq rb0 rPollT := simdV10To15Eq_upd hsimdT1
  refine reaches_blr_call (rb := rPollT) (cap := rem)
    (nextPc := (shiftAtomPl pl bug04MdpAtom.id b04Win01e0Atom.id 0x01e0).atomAddr b04Win01e0Atom.id + 0x150#64)
    (AbiCallOk.mono_ctx (sepConj_elim_right _ _)
      (sdeps.poll_store_session_ok (spF + 0x3d0#64) futT a.sessionStorePtr a.remoteAddrPtr
        (a.futPtr + 0xe0#64) dqR .full chSess rName rDev [] (some sd'')
        (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32)))
    hspF_al rfl (by dsimp [storeSessionPollSpec]; omega)
    (by dsimp only [rPollT, storeSessionPollSpec]
        rw [pure_eq_emp ⟨rfl, rfl, h3d0_al, h3d0_48, hrn, hch_sess, hser_bnd, by omega, by omega⟩,
          emp_sepConj]; sep_frame; exact Entails.rfl) fun rT2 hcsT2 => ?_
  dsimp only [storeSessionPollSpec]; sym_open_inv as ⟨paT, saT, hpaT, hsaT⟩
  rw [hser_ok]; dsimp only [PollReadyUnitResultOwn]; simp only [↓reduceIte]
  sym_open_inv as ⟨tail40T, _, ht40T⟩
  have hsimdT2 : SimdV10To15Eq rb0 rT2 := simdV10To15Eq_step hsimdPT hcsT2
  sep_rw [cliAddressOwn_of_ref m.Block a.remoteAddrPtr dqR rName rDev hpad7R]
  refine reaches_bupd_sub
    (boxedFut32Ptr3_to_raw m.Block futT a.sessionStorePtr a.remoteAddrPtr (a.futPtr + 0xe0#64) 1#8)
    (by sep_frame; exact Entails.rfl) ?_
  dsimp only [BoxedFutRawOwn]; sym_open_inv as ⟨hfutT_nz, _, hfutT_32⟩
  rw [show (spF + 0x3d0#64) + 8#64 = spF + 0x3d8#64 by bv_omega]
  have h40T_sp := split_tail40_for_exit (spF + 0x3d8#64) ht40T
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h40T_sp; sep_rw [Entails.of_eq h40T_sp]
  rw [regs_eq_of_fields rT2
    { rT2 with sp := spF, x19 := a.futPtr, x24 := spF + 0x360#64, x25 := a.pollSretPtr,
               x26 := spF + 0x230#64, x28 := a.cxPtr }
    (hsp := hcsT2.sp_eq) (h19 := hcsT2.x19_eq) (h24 := hcsT2.x24_eq)
    (h25 := hcsT2.x25_eq) (h26 := hcsT2.x26_eq) (h28 := hcsT2.x28_eq)]
  sym_steps to 0x190; sym_bind_regs rPreDT
  have hsimdPreDT : SimdV10To15Eq rb0 rPreDT := simdV10To15Eq_upd hsimdT2
  mdp_drop_noop pl bug04MdpAtom.id ctx b04Win01e0Atom 0x01e0 rPreDT spF rem 0x19c#64
    hspF_al sdeps.fut_drop_noop_ok rDT hcsDT
  have hsimdDT : SimdV10To15Eq rb0 rDT := simdV10To15Eq_step hsimdPreDT hcsDT
  rw [regs_eq_of_fields rDT
    { rDT with sp := spF, x19 := a.futPtr, x20 := pl.atomAddr storeSessionFutVtAtom.id,
               x21 := futT, x23 := resultOkNeg2Word, x24 := spF + 0x360#64,
               x25 := a.pollSretPtr, x26 := spF + 0x230#64, x28 := a.cxPtr }
    (hsp := hcsDT.sp_eq) (h19 := hcsDT.x19_eq) (h20 := hcsDT.x20_eq) (h21 := hcsDT.x21_eq)
    (h23 := hcsDT.x23_eq) (h24 := hcsDT.x24_eq) (h25 := hcsDT.x25_eq) (h26 := hcsDT.x26_eq)
    (h28 := hcsDT.x28_eq)]
  sym_steps to 0x1ac
  sym_call (liftSubSymOk bug04MdpAtom.id b04Win01e0Atom 0x01e0 (hdealloc_ok futT 32 paT saT))
  have hcsDeT := ‹CalleeSavedPreserved _ _›
  sym_steps; sym_bind_regs r0398
  have hsimd0398 : SimdV10To15Eq rb0 r0398 := mdp_simd_after_call hsimdDT hcsDeT
  mdp_exit_to bug04MdpAtom.id ctx 0x0398#64
  -- 2. Clean scratch and run `b04Win0398Atom` (`+0x0398 -> +0x3460`)
  sep_rw [Entails.of_eq hp88.symm]
  refine reaches_forget_argsBlock (a.futPtr + 0x70#64) a (by bv_omega)
    (by dsimp only [MdpArgsBlock, ptsToU64]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
        sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_pair128_u32 (spF + 0x300#64)
    (by dsimp only [ptsToU32]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
        sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_pair128_u32 (spF + 0x330#64)
    (by dsimp only [ptsToU32]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
        sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_poll48_split (spF + 0x3d0#64)
    (by dsimp only [ptsToU64, ptsToU32, ptsToU128]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
        sep_frame; exact Entails.rfl) ?_
  mdp_forget_u64s (a.futPtr + 0x2b0#64) [_, _]
  mdp_forget_u64s (a.futPtr + 0x2c8#64) [_, _]
  mdp_merge_uninit a.futPtr [0x70, 0x70]
  mdp_merge_uninit (a.futPtr + 0x2ad#64) [3, 16, 8, 16, 0x4e8]
  mdp_merge_uninit spF [0x300, 36, 12, 36, 0xc]
  mdp_merge_uninit (spF + 0x384#64) [0x4c, 48, 0x860]
  dsimp only [SessionRecordRawOwn, OptSessionStructureOwn]; sym_open_inv as ⟨_⟩
  rw [show (a.futPtr + 0xe0#64) + 0x18#64 = a.futPtr + 0xf8#64 by bv_omega]
  refine reaches_apply_sub (sessionStructure_peek_cap (a.futPtr + 0xf8#64) sd'')
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨cap0, RestSS0, hcap0_63⟩
  refine reaches_with_sub bug04MdpAtom b04Win0398Atom 0x0398 0 hmdp hno_ven b04Win0398Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hsub398 hven398 => ?_
  have _ := hsub398; have _ := hven398 b04Win0398Atom.id 0x28; have _ := hven398 b04Win0398Atom.id 0xbc
  sym_steps 10; sym_branch hcmn0
  · exact False.elim (Bool.eq_false_iff.mp (ofNat64_add_one_ne_zero hcap0_63) hcmn0)
  refine reaches_apply_sub (restore_ss_cap_wand m.Block (a.futPtr + 0xf8#64) cap0 sd'' RestSS0)
    (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
  sym_call (liftSubAtomOk bug04MdpAtom.id b04Win0398Atom 0x0398
    (hdrop_ss (a.futPtr + 0xf8#64) sd'' paT saT))
  have hcsDss := ‹CalleeSavedPreserved _ _›
  dsimp only [RustVecVecU8Own]
  sym_open_inv as ⟨prevCap, prevBuf, _, _, hprevCap63, hprevCapMul, hprevBufNe, _, hprevBufBnd⟩
  have hp_e8 := ptsToU64_pair_eq (a.futPtr + 0xe8#64) prevBuf 0#64
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp_e8; sep_rw [Entails.of_eq hp_e8]
  -- Shared `+0x3460` epilogue join for both `prevCap = 0` and `prevCap ≠ 0` branches
  have hret3460 : ∀ r3460 : MachineRegs,
      r3460.sp = spF → r3460.x19 = a.futPtr →
      r3460.x22.truncate 32 = word32OfBytesLE vecBs24 0 →
      r3460.x23 = resultOkNeg2Word → r3460.x25 = a.pollSretPtr →
      r3460.x26 = spF + 0x230#64 → SimdV10To15Eq rb0 r3460 →
      Reaches onExit (pl.atomAddr bug04MdpAtom.id + 0x3460#64)
        (ctx ∗ regsOwn r3460 ∗ StackBelow spF rem ∗ ptsToUninit a.pollSretPtr 48 ∗
          ptsToUninit a.futPtr 0xe0 ∗ ptsToU64 (a.futPtr + 0xe0#64) .full (BitVec.ofNat 64 prevCap) ∗
          ptsTo (a.futPtr + 0xe8#64) .full (leBytes64 prevBuf ++ leBytes64 0#64) ∗
          ptsToUninit (a.futPtr + 0xf8#64) 344 ∗ ptsToUninit (a.futPtr + 0x250#64) 0x30 ∗
          ptsToU32 (a.futPtr + 0x280#64) .full (word32OfBytesLE vecBs24 0) ∗
          ptsToU128 (a.futPtr + 0x284#64) .full (word128OfBytesLE (vecBs24.drop 4) 0) ∗
          ptsToU32 (a.futPtr + 0x294#64) .full (word32OfBytesLE (vecBs24.drop 20) 0) ∗
          ptsToUninit (a.futPtr + 0x298#64) 0x14 ∗ ptsToU8 (a.futPtr + 0x2ac#64) .full 0#8 ∗
          ptsToUninit (a.futPtr + 0x2ad#64) 0x513 ∗ ptsToUninit spF 0x360 ∗
          ptsToU128 (spF + 0x360#64) .full (word128OfBytesLE (vecBs24.drop 4) 0) ∗
          ptsToU32 (spF + 0x370#64) .full (word32OfBytesLE (vecBs24.drop 20) 0) ∗
          ptsToUninit (spF + 0x374#64) 16 ∗ ptsToUninit (spF + 0x384#64) 0x8dc ∗
          MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗
          (ptsTo (a.pollSretPtr + 8#64) .full vecBs24 -∗
            RustVecU8Own m.Block (a.pollSretPtr + 8#64) .full pt) ∗
          CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
          DirOwn m.Block a.sessionStorePtr (pl.atomAddr cst8Atom.id) 8 .full
            (dirUpsert chSess (addressTextBytes rName rDev) serBs) ∗
          m.Heap paT saT ∗ Frame)
        (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
          ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 3280) ∗ Out) := by
    intro r3460 hsp' h19' hw22' h23' h25' h26' hsimd'
    sep_rw [Entails.of_eq hp_e8.symm]
    refine reaches_forget_vecHdr24 (a.futPtr + 0xe0#64) _ _ _
      (by dsimp only [ptsToU64]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
          sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_vec24_split (a.futPtr + 0x280#64)
      (by dsimp only [ptsToU32, ptsToU128]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
          sep_frame; exact Entails.rfl) ?_
    mdp_merge_uninit a.futPtr [0xe0, 24, 344, 0x30, 24, 0x14]
    refine reaches_mat_uninit (spF + 0x374#64) 16 (by sep_frame; exact Entails.rfl) fun tail16 ht16 => ?_
    exact Reaches.mono_pre (by dsimp only [spF, ptsToU128, ptsToU32, ptsToU8]; sep_cancel)
      (b04_ret_3460 m a (rb0 := rb0) (rb := r3460) (rem := rem) (pt := pt) (vecBs24 := vecBs24)
        (tail16 := tail16)
        (Frame := CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
          DirOwn m.Block a.sessionStorePtr (pl.atomAddr cst8Atom.id) 8 .full
            (dirUpsert chSess (addressTextBytes rName rDev) serBs) ∗ m.Heap paT saT ∗ Frame)
        (Out := Out) hmdp hno_ven ha hsp0 hf_le hvec24 ht16 hsp' h19' hw22' h23' h25' h26' hsimd'
        (Entails.trans (by sep_perm) (hout paT saT (by omega) (by omega))))
  sym_steps 4; sym_branch hcbz_prev
  · have hpc0 : prevCap = 0 := (ofNat64_eq_zero_iff (by omega)).mp hcbz_prev
    simp only [hpc0, ↓reduceIte, emp_sepConj]
    sym_bind_regs r06e8; mdp_exit_to bug04MdpAtom.id ctx 0x06e8#64
    refine reaches_with_sub bug04MdpAtom b04Win0680Atom 0x0680 0x68 hmdp hno_ven b04Win0680Atom_ok rfl
      (by sep_frame; exact Entails.rfl) fun hsub6e8 _ => ?_
    have _ := hsub6e8; sym_steps; sym_bind_regs r3460; mdp_exit_to bug04MdpAtom.id ctx 0x3460#64
    exact Reaches.mono_pre (by rw [hpc0]; dsimp only [ptsToU64, ptsToU32, ptsToU128, ptsToU8]; sep_cancel)
      (hret3460 r3460 rfl rfl (by dsimp only [r3460]; bv_omega) rfl rfl rfl
        (simdV10To15Eq_upd (mdp_simd_after_call hsimd0398 hcsDss)))
  · have hpc_ne : prevCap ≠ 0 := fun h0 => by subst h0; simp at hcbz_prev
    simp only [hpc_ne, ↓reduceIte, RustVecU8SliceOwn, List.length_nil, Nat.mul_zero,
      Nat.sub_zero, emp_sepConj]
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    sym_steps 4; rw [mul24_shift_eq (by omega)]
    have _ := hprevBufNe; have _ := hprevBufBnd
    sym_call (liftSubSymOk bug04MdpAtom.id b04Win0398Atom 0x0398
      (hdealloc_ok prevBuf (24 * prevCap) paT saT))
    have hcsPrev := ‹CalleeSavedPreserved _ _›
    sym_steps; sym_bind_regs r3460; mdp_exit_to bug04MdpAtom.id ctx 0x3460#64
    exact Reaches.mono_pre (by dsimp only [ptsToU64, ptsToU32, ptsToU128, ptsToU8]; sep_cancel)
      (hret3460 r3460 rfl rfl (by dsimp only [r3460]; bv_omega) rfl rfl rfl
        (mdp_simd_after_call (mdp_simd_after_call hsimd0398 hcsDss) hcsPrev))

/-! ## 5. Top-Level `bug04_mdp_closure_ok` & `bug04_decrypt_prekey_ok` -/

private theorem b04_eval_eq {entries : FsPath → Option FsEntry} {pm : PreKeySignalMessage}
    {rName lName : List (BitVec 8)} {rDev lDev : BitVec 8}
    {chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess chKpkOt' chKpkLr' : DirChanges}
    {tape : List (BitVec 8)} {spkRec : SignedPreKeyRecordStructure} {ourSpkKp : KeyPair}
    {kp : KyberPayload} {kpkRec : SignedPreKeyRecordStructure} {kpkPub kpkSec : List (BitVec 8)}
    {opkId : BitVec 32} {opkRec : PreKeyRecord} {ourOpkKp : KeyPair}
    {ourIk : IdentityKey} {ourIdSk : PrivateKey} {bobSd0 sd'' : ProtoSessionData}
    {localRegId : BitVec 32} {pt serBs : List (BitVec 8)}
    (hver4 : pm.messageVersion = 4#8)
    (hpeer : evalPeerIdentity entries chIdPeers rName = some none)
    (hprom : synOpkProtocolOps.promoteMatch [] none pm.messageVersion.toNat pm.baseKey.serialize =
      some (false, [], none))
    (hspk : evalGetSignedPreKey entries chSpk pm.signedPreKeyId = some spkRec)
    (hspk_kp : curveKeyPairDecode spkRec.publicKey spkRec.privateKey = .ok ourSpkKp)
    (hkp : pm.kyberPayload = some kp)
    (hkpk : evalGetKyberPreKey entries chKpkOt chKpkLr kp.preKeyId = some kpkRec)
    (hkpk_kp : kemKeyPairOpt kpkRec.publicKey kpkRec.privateKey = some (kpkPub, kpkSec))
    (hopk_id : pm.preKeyId = some opkId)
    (hopk : evalGetPreKey entries chOpk opkId = some opkRec)
    (hopk_kp : (curveKeyPairDecode opkRec.preKey.publicKey opkRec.preKey.privateKey).toOption =
      some ourOpkKp)
    (hid_kp : evalGetIdentityKeyPair entries chIdOwn = some (ourIk, ourIdSk))
    (hbob : synOpkProtocolOps.bobEval ourIk ourIdSk ourSpkKp pm.identityKey pm.baseKey kpkPub kpkSec
      kp.ciphertext (some ourOpkKp) (isSameAccountBool ourIk lName pm.identityKey rName) ourSpkKp =
      .ok bobSd0)
    (hreg : evalGetLocalRegId entries chIdOwn = some localRegId)
    (htry : evalTryDecryptWithState realCrypto.F realPqxdhPrims.K synOpkProtocolOps
      { bobSd0 with remoteRegistrationId := pm.registrationId, localRegistrationId := localRegId }
      pm.message .preKey rName (rDev.zeroExtend 32) lName (lDev.zeroExtend 32) tape = .ok (pt, sd''))
    (hmark : evalMarkKyberUsed entries chKpkOt chKpkLr kp.preKeyId pm.signedPreKeyId pm.baseKey =
      (true, chKpkOt', chKpkLr'))
    (hser : cliStoresSpqrOps.sessEnc [] (some sd'') = some serBs) :
    bug04DecPrekeyEval entries pm rName rDev lName lDev
      chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape =
    .ok (pt, chIdOwn, dirUpsert chIdPeers rName pm.identityKey.publicKey.serialize,
      chKpkOt', chKpkLr', chOpk, dirUpsert chSess (addressTextBytes rName rDev) serBs) := by
  have hpp : handshakeProcessPrekeyEval synOpkProtocolOps entries pm rName lName
      chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk none =
      some ([], { bobSd0 with remoteRegistrationId := pm.registrationId, localRegistrationId := localRegId },
        some (kp.preKeyId, pm.signedPreKeyId), some opkId) := by
    unfold handshakeProcessPrekeyEval
    rw [hpeer]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [hprom]; dsimp only
    rw [hver4]; simp only [show ((4#8 : BitVec 8) == 3#8) = false by decide, Bool.false_eq_true, ↓reduceIte]
    rw [hspk]; dsimp only; rw [hspk_kp]; dsimp only; rw [hkp]; dsimp only
    rw [hkpk]; dsimp only; rw [hkpk_kp]; dsimp only; rw [hopk_id]; dsimp only
    rw [hopk]; dsimp only; rw [hopk_kp]; dsimp only [Option.map]
    rw [hid_kp]; dsimp only; rw [hbob]; dsimp only; rw [hreg]; rfl
  unfold bug04DecPrekeyEval
  rw [hpp]; dsimp only; rw [htry]; dsimp only; rw [hmark]; simp only [↓reduceIte]; rw [hser]

/-- Every input in `bug04DecPrekeyDom` evaluates to `.ok`, so `bug04Hops.decPrekeyEval` never
panics on domain inputs. -/
theorem bug04Hops_decPrekeyEval_not_panic_of_dom
    {entries : FsPath → Option FsEntry} {pm : PreKeySignalMessage}
    {rName : List (BitVec 8)} {rDev : BitVec 8} {lName : List (BitVec 8)} {lDev : BitVec 8}
    {chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess : DirChanges}
    {tape : List (BitVec 8)}
    (hdom : bug04Hops.decPrekeyDom entries pm rName rDev lName lDev
      chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape) :
    (bug04Hops.decPrekeyEval entries pm rName rDev lName lDev
      chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape).isPanic = false := by
  rcases hdom with ⟨_, _, _, _, _, _, _, _, _, _, _, hver4,
    _, _, _, _, _, _, _, _, _, _, _, _, hpeer_none, _, hprom_false,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hspk, hspk_kp, hkp, _, _, _, _, _, _, _, hkpk, hkpk_kp, _, hopk_id, _, hopk, hopk_kp_opt,
    hid_kp, hbob, hreg, _, _, _, htry_ok, hmark_ok, _, hser_ok⟩
  dsimp only [bug04Hops, BugInjection.Proofs.Computational.SynOpk.Ops.mkSynOpkHops]
  rw [b04_eval_eq hver4 hpeer_none hprom_false hspk hspk_kp hkp hkpk hkpk_kp
    hopk_id hopk hopk_kp_opt hid_kp hbob hreg htry_ok hmark_ok hser_ok]
  rfl

private theorem b04_budgets_ok {bobSd : ProtoSessionData} {ctLen serLen : Nat}
    (hct_le : ctLen ≤ serLen + 4096)
    (hclone_p : amortizedSessionClonePhysCost bobSd ≤ 33554432)
    (hclone_s : amortizedSessionCloneSlotsCost bobSd ≤ 16384) :
    (mallocPhysCost 24 + cliStoresSpqrOps.sessPollPhys + mallocPhysCost 32 +
        cliStoresSpqrOps.pollPhys + mallocPhysCost 33 + synOpkProtocolOps.callPhys) +
      ((mallocPhysCost 16 + cliStoresSpqrOps.spkPollPhys + mallocPhysCost 16) +
      ((cliStoresSpqrOps.kpkPollPhys + mallocPhysCost 1568 + mallocPhysCost 3168 +
          mallocPhysCost 21 + mallocPhysCost 16) +
      ((cliStoresSpqrOps.keyPollPhys + mallocPhysCost 16) +
      (cliStoresSpqrOps.keyPollPhys +
      ((synOpkProtocolOps.callPhys + mallocPhysCost 16) +
      ((cliStoresSpqrOps.pollPhys + synOpkProtocolOps.callPhys) +
      ((SMALL_POOL_ENTRY_PHYS + amortizedSessionClonePhysCost bobSd) +
      ((tryDecryptPhysCost synOpkProtocolOps ctLen + synOpkProtocolOps.callPhys) +
      ((mallocPhysCost 32 + cliStoresSpqrOps.pollPhys +
          mallocPhysCost 32 + cliStoresSpqrOps.keyPollPhys) +
       (mallocPhysCost 32 + cliStoresSpqrOps.sessPollPhys)))))))))) ≤
      handshakeDecPrekeyPhys synOpkProtocolOps cliStoresSpqrOps serLen ∧
    (mallocSlotsCost 24 + cliStoresSpqrOps.sessPollSlots + mallocSlotsCost 32 +
        cliStoresSpqrOps.pollSlots + mallocSlotsCost 33 + synOpkProtocolOps.callSlots) +
      ((mallocSlotsCost 16 + cliStoresSpqrOps.spkPollSlots + mallocSlotsCost 16) +
      ((cliStoresSpqrOps.kpkPollSlots + mallocSlotsCost 1568 + mallocSlotsCost 3168 +
          mallocSlotsCost 21 + mallocSlotsCost 16) +
      ((cliStoresSpqrOps.keyPollSlots + mallocSlotsCost 16) +
      (cliStoresSpqrOps.keyPollSlots +
      ((synOpkProtocolOps.callSlots + mallocSlotsCost 16) +
      ((cliStoresSpqrOps.pollSlots + synOpkProtocolOps.callSlots) +
      ((SMALL_POOL_ENTRY_SLOTS + amortizedSessionCloneSlotsCost bobSd) +
      ((tryDecryptSlotsCost synOpkProtocolOps ctLen + synOpkProtocolOps.callSlots) +
      ((mallocSlotsCost 32 + cliStoresSpqrOps.pollSlots +
          mallocSlotsCost 32 + cliStoresSpqrOps.keyPollSlots) +
       (mallocSlotsCost 32 + cliStoresSpqrOps.sessPollSlots)))))))))) ≤
      handshakeDecPrekeySlots synOpkProtocolOps cliStoresSpqrOps serLen := by
  constructor
  · unfold handshakeDecPrekeyPhys
    obtain ⟨hm16, hm21, hm24, hm32, hm33⟩ := mdp_small_malloc_phys
    have hm1568 := mallocPhysCost_le_linear 1568
    have hm3168 := mallocPhysCost_le_linear 3168
    have htry_p := tryDecryptPhysCost_le_linear synOpkProtocolOps ctLen
    have hsmall_p : SMALL_POOL_ENTRY_PHYS = 295168 := rfl
    omega
  · unfold handshakeDecPrekeySlots
    have hm16 := mallocSlotsCost_le_const 16; have hm21 := mallocSlotsCost_le_const 21
    have hm24 := mallocSlotsCost_le_const 24; have hm32 := mallocSlotsCost_le_const 32
    have hm33 := mallocSlotsCost_le_const 33; have hm1568 := mallocSlotsCost_le_const 1568
    have hm3168 := mallocSlotsCost_le_const 3168
    have htry_s := tryDecryptSlotsCost_le_const synOpkProtocolOps ctLen
    have hsmall_s : SMALL_POOL_ENTRY_SLOTS = 112 := rfl
    omega

/-- Full closure contract for `bug04MdpAtom` (`Synthetic/Bug04`), composing Stages 1–4. -/
theorem bug04_mdp_closure_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (abortEnv : SepProp)
    (hplR : RuntimePlacement pl) (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hmc_sym : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hmc_code : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
    (hmdp : ctx ⊢ CodeAtomLoaded bug04MdpAtom pl)
    (hdppi : ctx ⊢ CodeAtomLoaded bug04DropPpiAtom pl)
    (hdropSpe : ctx ⊢ CodeAtomLoaded bug04DropSpeAtom pl)
    (hdropSpeJt : ctx ⊢ RODataAtomLoaded bug04DropSpeJtAtom pl)
    (hcst20 : ctx ⊢ RODataAtomLoaded bug04Cst16Off20Atom pl)
    (hcst30 : ctx ⊢ RODataAtomLoaded bug04Cst16Off30Atom pl)
    (hlan89 : ctx ⊢ RODataAtomLoaded bug04Lanon89Atom pl)
    (hrtMod : RuntimeSatisfiesModule pl)
    (hvt : ctx ⊢ StoresTraitVtablesLoaded pl) (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hm : ctx ⊢ m.Ctx)
    (pext : CliExtProtocol onExit pl ctx m realCrypto.F realPqxdhPrims.K synOpkProtocolOps abortEnv)
    (sdeps : CliExtStoresSpqr onExit pl ctx m realCrypto.F realPqxdhPrims.K synOpkProtocolOps cliStoresSpqrOps abortEnv)
    (hpool : SynOpkPool onExit pl ctx m bug04ChainCloneId)
    (htry_dec : ∀ sretPtr statePtr senderPtr receiverPtr smPtr nextPtr dqS dqR dqSm dqTape
      sd sm smAddrs msgType sessType sN sD rN rD tape pa sa,
      AbiCallOk onExit (pl.atomAddr bug04TryDecryptId) ctx
        (tryDecryptWithStateSpec m realCrypto.F realPqxdhPrims.K synOpkProtocolOps abortEnv
          sretPtr statePtr senderPtr receiverPtr smPtr nextPtr dqS dqR dqSm dqTape
          sd sm smAddrs msgType sessType sN sD rN rD tape pa sa))
    (hdrop_ss : ∀ ptr sd pa sa,
      AbiCallOk onExit (pl.atomAddr bug04DropSsId) ctx
        (dropGlueSessionStructureSpec m.Heap m.Block ptr sd pa sa m.freeStackNeed))
    (pollSretPtr futPtr cxPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr
      csprngPtr wakerVt nextPtr : BitVec 64)
    (dqCt dqR dqL dqSpk dqFs dqTape : Dfrac) (entries : FsPath → Option FsEntry)
    (pm : PreKeySignalMessage) (innerAddrs : Option (List (BitVec 8)))
    (rName : List (BitVec 8)) (rDev : BitVec 8) (lName : List (BitVec 8)) (lDev : BitVec 8)
    (chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess : DirChanges)
    (tape : List (BitVec 8)) (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.atomAddr bug04MdpAtom.id) ctx
      (b04MdpClosureSpecFor m synOpkProtocolOps cliStoresSpqrOps bug04Hops abortEnv
        pollSretPtr futPtr cxPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr
        csprngPtr wakerVt nextPtr dqCt dqR dqL dqSpk dqFs dqTape entries pm innerAddrs
        rName rDev lName lDev chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape
        physAvail slotsAvail) := by
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0; dsimp only [b04MdpClosureSpecFor]
  refine reaches_pure_4th fun ⟨hrx0, hrx1, hrx2, ha, hinner_addrs, _, hdom, hpa_avail, hsa_avail⟩ => ?_
  let a : MdpArgs :=
    { pollSretPtr, futPtr, cxPtr, ctPtr, remoteAddrPtr := remotePtr, localAddrPtr := localPtr,
      sessionStorePtr := sessPtr, identityStorePtr := idPtr, preKeyStorePtr := opkPtr,
      signedPreKeyStorePtr := spkPtr, kyberPreKeyStorePtr := kpkPtr, csprngPtr, wakerVt }
  change B04MdpArgsValid a at ha
  change bug04DecPrekeyDom entries pm rName rDev lName lDev
    chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape at hdom
  rcases hdom with ⟨hrn, _, _, _, _, _, _, _, _, _, hct_le_ser, hver4,
    hdvr_s, hdvr_p, hdvr_id, hdvr_reg, hdvr_spk, hb_spk,
    hch_peers, hch_ot, hch_lr, _, hch_sess,
    hload_none, hpeer_none, hprom_bnd, hprom_false,
    spkRec, ourSpkKp, kp, kpkRec, kpkPub, kpkSec, opkId, opkRec, ourOpkKp,
    ourIk, ourIdSk, bobSd0, localRegId, pt, sd'', chKpkOt', chKpkLr', serBs,
    hspk, hspk_kp, hkp, _, _, hv_ot, hb_ot, hv_lr, hb_lr, hv_lr_bk,
    hkpk, hkpk_kp, hterm, hopk_id, hv_opk, hopk, hopk_kp_opt, hid_kp,
    hbob, hreg, hver_eq, hready, hshape, htry_ok, hmark_ok, hser_bnd, hser_ok⟩
  have hopk_kp : curveKeyPairDecode opkRec.preKey.publicKey opkRec.preKey.privateKey = .ok ourOpkKp := by
    cases h : curveKeyPairDecode opkRec.preKey.publicKey opkRec.preKey.privateKey with
    | error e => rw [h] at hopk_kp_opt; simp [Except.toOption] at hopk_kp_opt
    | ok v => rw [h] at hopk_kp_opt; simp [Except.toOption] at hopk_kp_opt; rw [hopk_kp_opt]
  have hver_ne3 : pm.messageVersion ≠ 3#8 := by rw [hver4]; decide
  have hev_ok : bug04Hops.decPrekeyEval entries pm rName rDev lName lDev
      chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape =
      .ok (pt, chIdOwn, dirUpsert chIdPeers rName pm.identityKey.publicKey.serialize,
        chKpkOt', chKpkLr', chOpk, dirUpsert chSess (addressTextBytes rName rDev) serBs) :=
    b04_eval_eq hver4 hpeer_none hprom_false hspk hspk_kp hkp hkpk hkpk_kp
      hopk_id hopk hopk_kp_opt hid_kp hbob hreg htry_ok hmark_ok hser_ok
  rw [hev_ok]
  simp only [LibsignalBinary.Proofs.Cli.HrmSpecs.HrmEval.isPanic, Bool.false_eq_true, ↓reduceIte,
    sepConj_emp]
  have hrt : ctx ⊢ RuntimeLoadedCtx pl := sdeps.runtimeCtx
  have hdeser_b := mdp_deser_bounded_of_load_none hload_none
  let bobSd : ProtoSessionData :=
    { bobSd0 with remoteRegistrationId := pm.registrationId, localRegistrationId := localRegId }
  obtain ⟨hphys_tot, hslots_tot⟩ :=
    b04_budgets_ok (bobSd := bobSd) hct_le_ser hready.2.2.1 hready.2.2.2.1
  have hremP0 := le_trans hphys_tot hpa_avail
  have hremS0 := le_trans hslots_tot hsa_avail
  let stTot := messageDecryptPrekeyClosureStack m synOpkProtocolOps cliStoresSpqrOps
  obtain ⟨hst1, hst2a, hst2b, hst2c, hst2d, hst3a, hst3b, hst4, hst_eq⟩ :=
    mdp_v3_closure_stacks m 3280 (by decide)
  obtain ⟨PoolHeap, hpoolF⟩ := hpool
  rcases hshape with ⟨hne1, hne2, hne3, hne5, hne6, ⟨sc, hsc_eq⟩, hrc_eq, hppk_eq, hpkp_eq⟩
  have h10 : bobSd.localIdentityPublic.length ≠ 0 := by simpa [List.length_eq_zero_iff] using hne1
  have h20 : bobSd.remoteIdentityPublic.length ≠ 0 := by simpa [List.length_eq_zero_iff] using hne2
  have h30 : bobSd.rootKey.length ≠ 0 := by simpa [List.length_eq_zero_iff] using hne3
  have h50 : bobSd.aliceBaseKey.length ≠ 0 := by simpa [List.length_eq_zero_iff] using hne5
  have h60 : bobSd.pqRatchetState.length ≠ 0 := by simpa [List.length_eq_zero_iff] using hne6
  rcases hready.1 with ⟨h1m, h2m, h3m, hsc_b, _, _, _, _, h5m, h6m⟩
  rw [hsc_eq] at hsc_b
  obtain ⟨hcost_p, hcost_s⟩ := freshBob_clone_costs h10 h20 h30 h50 h60 hsc_eq hrc_eq hppk_eq hpkp_eq
  have hfut_bnd : a.futPtr.toNat + 0x7c0 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
  dsimp only [MdpEnvOwn]
  -- Stage 1 (`+0x0000 -> +0x0d9c`)
  refine Reaches.mono_pre (by dsimp only [a]; sep_frame; exact Entails.rfl)
    (b04_stage1_load_trust_promote_ok m a pext sdeps
      (rb0 := rb0) (rem := stTot) (pa0 := physAvail) (sa0 := slotsAvail)
      hplR hno_ven hmc_sym hmc_code hmdp hcst20 hrt hm hvt
      ha hsp0 hrx0 hrx1 hrx2 hst1 hrn hdvr_s hdvr_p hdeser_b
      hload_none hpeer_none hver_ne3 hprom_bnd hprom_false
      (mdp_nat_le_of_add hremP0) (mdp_nat_le_of_add hremS0)
      fun hf_le rD9c pa1 sa1 hsp1 hx8_1 hx19_1 hx20_1 hx22_1 hx27_1 hx29_1 hsimd1 hpa1 hsa1 => ?_)
  dsimp only
  have hremP1 := mdp_nat_sub_step hremP0 hpa1; have hremS1 := mdp_nat_sub_step hremS0 hsa1
  -- Stage 2a (`+0x0d9c -> +0x0840`)
  refine Reaches.mono_pre (by sep_frame; exact Entails.rfl)
    (b04_stage2a_spk_ok m a pext sdeps
      (rb0 := rb0) (rD9c := rD9c) (rem := stTot - 3280) (pa := pa1) (sa := sa1)
      hplR hno_ven hmdp hrt hm hvt ha hsp0 hf_le hst2a
      (mdp_nat_le_of_add hremP1) (mdp_nat_le_of_add hremS1)
      hdvr_spk hb_spk hspk hspk_kp hkp
      hsp1 hx8_1 hx19_1 hx20_1 hx22_1 hx27_1 hx29_1 hsimd1
      fun kpkFut r840 pa2 sa2 hsp2 hx0_2 hx1_2 hx19_2 hx20_2 hx23_2 hx25_2 hx26_2 hx28_2 hx29_2
        hsimd2 hpa2 hsa2 => ?_)
  have hremP2 := mdp_nat_sub_step hremP1 hpa2; have hremS2 := mdp_nat_sub_step hremS1 hsa2
  -- Stage 2b (`+0x0840 -> +0x0870`)
  refine Reaches.mono_pre (by sep_frame; exact Entails.rfl)
    (b04_stage2b_kpk_ok m a pext sdeps
      (rb0 := rb0) (r840 := r840) (rem := stTot - 3280) (pa := pa2) (sa := sa2) (kpkFut := kpkFut)
      hplR hno_ven hmdp hrt hm hrtMod hlog hvt hdropSpe hdropSpeJt hcst30 hlan89
      ha hsp0 hf_le hst2b (mdp_nat_le_of_add hremP2) (mdp_nat_le_of_add hremS2)
      hv_ot hv_lr hb_ot hb_lr hkpk hkpk_kp hkp hopk_id
      hsp2 hx0_2 hx1_2 hx19_2 hx20_2 hx23_2 hx25_2 hx26_2 hx28_2 hx29_2 hsimd2
      fun opkFut r870 pa3 sa3 hsp3 hx0_3 hx1_3 hx19_3 hx20_3 hx23_3 hx24_3 hx25_3 hx26_3 hx28_3
        hx29_3 hsimd3 hpa3 hsa3 => ?_)
  have hremP3 := mdp_nat_sub_step hremP2 hpa3; have hremS3 := mdp_nat_sub_step hremS2 hsa3
  -- Stage 2c (`+0x0870 -> +0x0680`)
  refine Reaches.mono_pre (by sep_frame; exact Entails.rfl)
    (b04_stage2c_opk_ok m a pext sdeps
      (rb0 := rb0) (r870 := r870) (rem := stTot - 3280) (pa := pa3) (sa := sa3) (opkFut := opkFut)
      hplR hno_ven hmdp hrt hm hvt ha hsp0 hf_le (by clear * - hst2c; omega)
      (mdp_nat_le_of_add hremP3) (mdp_nat_le_of_add hremS3) hv_opk hopk hopk_kp
      hsp3 hx0_3 hx1_3 hx19_3 hx20_3 hx23_3 hx24_3 hx25_3 hx26_3 hx28_3 hx29_3 hsimd3
      fun idKpFut r680 pa4 sa4 hsp4 hx0_4 hx1_4 hx19_4 hx23_4 hx24_4 hx25_4 hx26_4 hx28_4 hx29_4
        hsimd4 hpa4 hsa4 => ?_)
  have hremP4 := mdp_nat_sub_step hremP3 hpa4; have hremS4 := mdp_nat_sub_step hremS3 hsa4
  -- Stage 2d (`+0x0680 -> +0x0f6c`)
  refine Reaches.mono_pre (by sep_frame; exact Entails.rfl)
    (b04_stage2d_id_ok m a sdeps
      (rb0 := rb0) (r680 := r680) (rem := stTot - 3280) (pa := pa4) (sa := sa4) (idKpFut := idKpFut)
      hplR hno_ven hmdp hrt hm ha hsp0 hf_le (by clear * - hst2d; omega)
      (mdp_nat_le_of_add hremP4) (mdp_nat_le_of_add hremS4) hdvr_id hid_kp
      hsp4 hx0_4 hx1_4 hx19_4 hx23_4 hx24_4 hx25_4 hx26_4 hx28_4 hx29_4 hsimd4
      fun a0 a1 a2 a3 a4 a5 a6 a63 skHead7 wMid0 wMid1 wMid2 wMid3 wMid4 wMid5 w55
        rF6c pa5 sa5 hfold_ik hfold_sk hsp5 hx19_5 hx23_5 hx24_5 hx25_5 hx26_5 hx27_5 hx28_5
        hx29_5 hsimd5 hpa5 hsa5 => ?_)
  have hremP5 := mdp_nat_sub_step hremP4 hpa5; have hremS5 := mdp_nat_sub_step hremS4 hsa5
  -- Stage 2e (`+0x0f6c -> +0x089c`)
  refine Reaches.mono_pre (by sep_frame; exact Entails.rfl)
    (b04_stage2e_bob_ok m a pext sdeps
      (rb0 := rb0) (rF6c := rF6c) (rem := stTot - 3280) (pa := pa5) (sa := sa5)
      hno_ven hmc_sym hmc_code hmdp hvt ha hsp0 hf_le (by clear * - hst2c; omega)
      (mdp_nat_le_of_add hremP5) (mdp_nat_le_of_add hremS5) hkp hterm hbob hfold_ik hfold_sk
      hsp5 hx19_5 hx23_5 hx24_5 hx25_5 hx26_5 hx27_5 hx28_5 hx29_5 hsimd5
      fun localRegFut r89c pa6 sa6 hsp6 hx0_6 hx1_6 hx19_6 hx20_6 hx23_6 hx25_6 hx26_6 hx28_6
        hx29_6 hsimd6 hpa6 hsa6 => ?_)
  have hremP6 := mdp_nat_sub_step hremP5 hpa6; have hremS6 := mdp_nat_sub_step hremS5 hsa6
  -- Stage 2f (`+0x089c -> +0x152c`)
  have hacb : synOpkProtocolOps.archiveCurrBounded none := trivial
  refine Reaches.mono_pre (by sep_frame; exact Entails.rfl)
    (b04_stage2f_reg_promote_ok m a pext sdeps
      (rb0 := rb0) (r89c := r89c) (rem := stTot - 3280) (pa := pa6) (sa := sa6)
      (localRegFut := localRegFut)
      hplR hno_ven hmc_sym hmc_code hmdp hrt hm hdppi
      ha hsp0 hf_le hst2d (mdp_nat_le_of_add hremP6) (mdp_nat_le_of_add hremS6)
      hdvr_reg hreg hkp hopk_id hacb
      hsp6 hx0_6 hx1_6 hx19_6 hx20_6 hx23_6 hx25_6 hx26_6 hx28_6 hx29_6 hsimd6
      fun pko20 r152c pa7 sa7 hpko_match hsp7 hx19_7 hx24_7 hx25_7 _ hx29_7 hsimd7 hpa7 hsa7 => ?_)
  have hremP7 := mdp_nat_sub_step hremP6 hpa7; have hremS7 := mdp_nat_sub_step hremS6 hsa7
  mdp_forget [(rb0.sp - 0xcd0#64, 8)]
  mdp_merge_uninit (rb0.sp - 0xcd0#64) [8, 0x98, 0x20]
  obtain ⟨h3a_p1, h3a_s1, h3a_p2, h3a_s2, hpa8, hsa8⟩ :=
    mdp_clone_split_budgets (mdp_nat_le_of_add hremP7) (mdp_nat_le_of_add hremS7) hcost_p hcost_s
  -- Stage 3a head (`+0x152c -> +0x1898`)
  refine Reaches.mono_pre (by sep_frame; exact Entails.rfl)
    (b04_stage3a_clone_head_ok m a PoolHeap (rb0 := rb0) (r152c := r152c) (pa := pa7) (sa := sa7)
      (sd := bobSd) (sc := sc) hplR hno_ven hmc_sym hmc_code hmdp hrt hpoolF ha hsp0 hf_le
      hst3a hpko_match.1 hsc_eq hrc_eq h10 h20 h30 h1m h2m h3m hsc_b h3a_p1 h3a_s1
      hsp7 hx19_7 hx24_7 hx25_7 hx29_7 hsimd7
      fun r1898 o1 o2 o3 scBs hsp8a hx19_8a hx20_8a hx23_8a hsimd8a _ => ?_)
  -- Stage 3a tail (`+0x1898 -> +0x1adc`)
  rw [hppk_eq, hpkp_eq]
  refine Reaches.mono_pre (by sep_frame; exact Entails.rfl)
    (b04_stage3a_clone_tail_ok m a PoolHeap (rb0 := rb0) (r1898 := r1898)
      (o1 := o1) (o2 := o2) (o3 := o3) (scBs := scBs) (pm := pm) (sd := bobSd) (sc := sc)
      hplR hno_ven hmc_sym hmc_code hmdp hrt hpoolF ha hsp0 hf_le hst3a
      hsc_eq hrc_eq hppk_eq hpkp_eq h50 h60 h5m h6m hver_eq h3a_p2 h3a_s2
      hsp8a hx19_8a hx20_8a hx23_8a hsimd8a fun r1adc hsp8 hx19_8 hsimd8 => ?_)
  have hremP8 := mdp_nat_sub_step hremP7 hpa8; have hremS8 := mdp_nat_sub_step hremS7 hsa8
  refine reaches_apply_sub (repack_freshBob_sessionRecordRaw m.Block (a.futPtr + 0xe0#64) bobSd sc
      (by clear * - hfut_bnd; bv_omega) (by clear * - hfut_bnd; bv_omega)
      hsc_eq hrc_eq hppk_eq hpkp_eq)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  -- Stage 3b (`+0x1adc -> +0x3354`)
  refine Reaches.mono_pre (by sep_frame; exact Entails.rfl)
    (b04_stage3b_try_and_set_ok m a pext hmdp hno_ven hlog hmc_sym hmc_code htry_dec
      (rb0 := rb0) (r1adc := r1adc) (sd := bobSd) (sd'' := sd'') (pt := pt)
      ha hsp0 hf_le hst3b hinner_addrs hready.2.2.2.2.1 htry_ok
      (mdp_nat_le_of_add hremP8) (mdp_nat_le_of_add hremS8) hsp8 hx19_8 hsimd8
      fun r3354 pa9 sa9 np' tp' hsp9 hx19_9 hx23_9 hx24_9 hx25_9 hx26_9 hx28_9 hsimd9 hpa9 hsa9 => ?_)
  rw [Nat.sub_sub] at hpa9 hsa9
  have hremP9 := mdp_nat_sub_step hremP8 hpa9; have hremS9 := mdp_nat_sub_step hremS8 hsa9
  -- Stage 4a (`+0x3354 -> +0x02b8`)
  refine Reaches.mono_pre (by sep_frame; exact Entails.rfl)
    (b04_stage4a_save_id_mark_kpk_ok m a sdeps (rb0 := rb0) (r3354 := r3354)
      (pa := pa9) (sa := sa9) (kp := kp) (opkId := opkId) (pko20 := pko20) (pt := pt)
      hplR hno_ven hmdp hrt hm hvt ha hsp0 hf_le hst4 hrn hch_peers hch_ot hch_lr
      hdvr_p hpeer_none hv_ot hv_lr_bk hmark_ok hpko_match
      (mdp_nat_le_of_add hremP9) (mdp_nat_le_of_add hremS9)
      hsp9 hx19_9 hx23_9 hx24_9 hx25_9 hx26_9 hx28_9 hsimd9
      fun r02b8 futK vecBs24 tail40K paK saK hspK hx19_K hx23_K hx24_K hx25_K hx26_K hx28_K
        hsimdK hfutK_nz hfutK_32 hvec24 ht40K hpaK hsaK => ?_)
  have hremPK := mdp_nat_sub_step hremP9 hpaK; have hremSK := mdp_nat_sub_step hremS9 hsaK
  -- Stage 4b (`+0x02b8 -> ret`)
  refine Reaches.mono_post (fun pc' => sepConj_mono_right _ (sepExists_mono fun rb' =>
      sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono_left _ (Entails.of_eq (congrArg (StackBelow rb0.sp) hst_eq))))))
    (Reaches.mono_pre (by sep_frame; exact Entails.rfl)
      (b04_stage4b_store_and_ret_ok m a sdeps hplR hno_ven hmdp hrt hm hvt hdrop_ss
        (rb0 := rb0) (r02b8 := r02b8) (pa := paK) (sa := saK) (futK := futK)
        (dqR := dqR) (rName := rName) (rDev := rDev) (chSess := chSess)
        (sd'' := sd'') (pt := pt) (vecBs24 := vecBs24) (tail40K := tail40K) (serBs := serBs)
        ha hsp0 hf_le hst4 hrn hch_sess hser_bnd hser_ok
        hfutK_nz hfutK_32 hvec24 ht40K hremPK hremSK
        hspK hx19_K hx23_K hx24_K hx25_K hx26_K hx28_K hsimdK
        fun paFin saFin hpaFin hsaFin => ?_))
  refine Entails.trans ?_ (sepExists_intro _ paFin)
  refine Entails.trans ?_ (sepExists_intro _ saFin)
  refine Entails.trans ?_ (sepExists_intro _ np')
  refine Entails.trans ?_ (sepExists_intro _ tp')
  have hpa_fin : physAvail - handshakeDecPrekeyPhys synOpkProtocolOps cliStoresSpqrOps
      pm.serialized.length ≤ paFin :=
    mdp_nat_sub_le_of_le hphys_tot
      (mdp_nat_sub_trans hpa1 (mdp_nat_sub_trans hpa2 (mdp_nat_sub_trans hpa3
        (mdp_nat_sub_trans hpa4 (mdp_nat_sub_trans hpa5 (mdp_nat_sub_trans hpa6
          (mdp_nat_sub_trans hpa7 (mdp_nat_sub_trans hpa8 (mdp_nat_sub_trans hpa9
            (mdp_nat_sub_trans hpaK hpaFin))))))))))
  have hsa_fin : slotsAvail - handshakeDecPrekeySlots synOpkProtocolOps cliStoresSpqrOps
      pm.serialized.length ≤ saFin :=
    mdp_nat_sub_le_of_le hslots_tot
      (mdp_nat_sub_trans hsa1 (mdp_nat_sub_trans hsa2 (mdp_nat_sub_trans hsa3
        (mdp_nat_sub_trans hsa4 (mdp_nat_sub_trans hsa5 (mdp_nat_sub_trans hsa6
          (mdp_nat_sub_trans hsa7 (mdp_nat_sub_trans hsa8 (mdp_nat_sub_trans hsa9
            (mdp_nat_sub_trans hsaK hsaFin))))))))))
  rw [pure_eq_emp ⟨hpa_fin, hsa_fin⟩, emp_sepConj]
  dsimp only [MdpEnvOwn, a]; sep_perm

/-- Outer `libsignal_cli_handshake::decrypt_prekey` contract (`bug04OuterAtom`, 536 B) for
`Synthetic/Bug04`, matching `handshakeDecryptPrekeySpec m bug04Hops ...`. -/
theorem bug04_decrypt_prekey_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (abortEnv : SepProp)
    (hplR : RuntimePlacement pl) (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hdec_sym : pl.symAddr handshakeDecryptPrekeySym = pl.atomAddr bug04OuterAtom.id)
    (hmc_sym : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hmc_code : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
    (houter : ctx ⊢ CodeAtomLoaded bug04OuterAtom pl)
    (hmdp : ctx ⊢ CodeAtomLoaded bug04MdpAtom pl)
    (hdppi : ctx ⊢ CodeAtomLoaded bug04DropPpiAtom pl)
    (hdropSpe : ctx ⊢ CodeAtomLoaded bug04DropSpeAtom pl)
    (hdropSpeJt : ctx ⊢ RODataAtomLoaded bug04DropSpeJtAtom pl)
    (hcst20 : ctx ⊢ RODataAtomLoaded bug04Cst16Off20Atom pl)
    (hcst30 : ctx ⊢ RODataAtomLoaded bug04Cst16Off30Atom pl)
    (hlan89 : ctx ⊢ RODataAtomLoaded bug04Lanon89Atom pl)
    (hrtMod : RuntimeSatisfiesModule pl)
    (hvt : ctx ⊢ StoresTraitVtablesLoaded pl) (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hm : ctx ⊢ m.Ctx)
    (pext : CliExtProtocol onExit pl ctx m realCrypto.F realPqxdhPrims.K synOpkProtocolOps abortEnv)
    (sdeps : CliExtStoresSpqr onExit pl ctx m realCrypto.F realPqxdhPrims.K synOpkProtocolOps cliStoresSpqrOps abortEnv)
    (hpool : SynOpkPool onExit pl ctx m bug04ChainCloneId)
    (htry_dec : ∀ sretPtr statePtr senderPtr receiverPtr smPtr nextPtr dqS dqR dqSm dqTape
      sd sm smAddrs msgType sessType sN sD rN rD tape pa sa,
      AbiCallOk onExit (pl.atomAddr bug04TryDecryptId) ctx
        (tryDecryptWithStateSpec m realCrypto.F realPqxdhPrims.K synOpkProtocolOps abortEnv
          sretPtr statePtr senderPtr receiverPtr smPtr nextPtr dqS dqR dqSm dqTape
          sd sm smAddrs msgType sessType sN sD rN rD tape pa sa))
    (hdrop_ss : ∀ ptr sd pa sa,
      AbiCallOk onExit (pl.atomAddr bug04DropSsId) ctx
        (dropGlueSessionStructureSpec m.Heap m.Block ptr sd pa sa m.freeStackNeed))
    (hstack : handshakeDecPrekeyStack m synOpkProtocolOps cliStoresSpqrOps ≤ bug04Hops.hrmStack)
    (sretPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr nextPtr : BitVec 64)
    (dqCt dqR dqL dqSpk dqFs dqTape dqSp : Dfrac)
    (entries : FsPath → Option FsEntry) (pm : PreKeySignalMessage)
    (innerAddrs : Option (List (BitVec 8)))
    (rName : List (BitVec 8)) (rDev : BitVec 8) (lName : List (BitVec 8)) (lDev : BitVec 8)
    (chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess : DirChanges)
    (tape : List (BitVec 8)) (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.symAddr handshakeDecryptPrekeySym) ctx
      (handshakeDecryptPrekeySpec m bug04Hops abortEnv
        sretPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr nextPtr
        dqCt dqR dqL dqSpk dqFs dqTape dqSp entries pm innerAddrs rName rDev lName lDev
        chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape physAvail slotsAvail) :=
  b04_outer_decrypt_prekey_536_ok m synOpkProtocolOps cliStoresSpqrOps bug04Hops abortEnv
    sretPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr nextPtr
    dqCt dqR dqL dqSpk dqFs dqTape dqSp entries pm innerAddrs rName rDev lName lDev
    chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape physAvail slotsAvail
    hdec_sym houter hno_ven
    (fun pollSretPtr futPtr cxPtr csprngPtr =>
      bug04_mdp_closure_ok m abortEnv hplR hno_ven hmc_sym hmc_code hmdp hdppi
        hdropSpe hdropSpeJt hcst20 hcst30 hlan89 hrtMod hvt hlog hm pext sdeps hpool
        htry_dec hdrop_ss pollSretPtr futPtr cxPtr ctPtr remotePtr localPtr sessPtr idPtr
        opkPtr spkPtr kpkPtr csprngPtr (pl.atomAddr bug04WakerVtId) nextPtr
        dqCt dqR dqL dqSpk dqFs dqTape entries pm innerAddrs rName rDev lName lDev
        chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape physAvail slotsAvail)
    (by dsimp only [bug04Hops, BugInjection.Proofs.Computational.SynOpk.Ops.mkSynOpkHops,
          LibsignalBinary.Proofs.Cli.MainBridge8.defaultHrmModelOps,
          LibsignalBinary.Proofs.Cli.MainBridge8.concreteHrmModelOps]
        exact Nat.le_max_left _ _)
    (by dsimp only [bug04Hops, BugInjection.Proofs.Computational.SynOpk.Ops.mkSynOpkHops,
          LibsignalBinary.Proofs.Cli.MainBridge8.defaultHrmModelOps,
          LibsignalBinary.Proofs.Cli.MainBridge8.concreteHrmModelOps]
        exact Nat.le_max_left _ _)
    hstack

end BugInjection.Proofs.Computational.SynOpk.Bug04DecryptPrekey
