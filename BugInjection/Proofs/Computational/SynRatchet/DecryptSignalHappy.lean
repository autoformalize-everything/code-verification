/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64 -- proof-setup: allow-public-import
public import ProofLib -- proof-setup: allow-public-import
public import VerifiedLibraries.MuslRust -- proof-setup: allow-public-import
public import VerifiedLibraries.Mallocng -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.Coins -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsTypes -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HrmSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetTryDecrypt0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetDecrypt1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetDecrypt3a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetDecrypt3 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetDecrypt4a -- proof-setup: allow-public-import
public import GeneratedLean.CliAtoms -- proof-setup: allow-public-import
public import BugInjection.Proofs.Computational.SynRatchet.WhisperRefute -- proof-setup: allow-public-import
public import BugInjection.Proofs.Computational.SynRatchet.SubAtomKit -- proof-setup: allow-public-import
import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Runtime.Defs
import LibsignalBinary.Proofs.Common.AtomSepHoareBase
import LibsignalBinary.Proofs.Common.RflKernel
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Protocol.Placement
import LibsignalBinary.Proofs.Protocol.DefsSpecsWire
import LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol2
import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs
import LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom
import LibsignalBinary.Proofs.Cli.SmallClonePool1
import LibsignalBinary.Proofs.Cli.SmallClonePool2
import LibsignalBinary.Proofs.Cli.SmallClonePool
import LibsignalBinary.Proofs.Cli.RatchetClone0
import LibsignalBinary.Proofs.Cli.RatchetDrop1
import LibsignalBinary.Proofs.Cli.RatchetDrop3
import LibsignalBinary.Proofs.Cli.RatchetEncrypt1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt2
import LibsignalBinary.Proofs.Cli.RatchetEncrypt3
import LibsignalBinary.Proofs.Cli.RatchetEncrypt4

/-!
# Narrow Single-Path `libsignal_cli_ratchet::decrypt_signal` Contract (`SynRatchet.DecryptSignalHappy`)

Proves `decrypt_signal_happy_ok` establishing `HrmSpecs.ratchetDecryptSignalSpec` on the clean
`decryptSignalAtom` over `synDecSignalDom` / `synDecSignalEval` (`persistMut := fun _ sd' => sd'`)
for any mutant `evalTry` satisfying `synTryDecryptHappySpec` (reused by both `Synthetic/Bug11`
and `Synthetic/Bug03`), requiring only narrow code/vtable hypotheses (zero `CliHrmPlacement` or
`CliHrmLoadedCtx` dependency).
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048

public section

namespace BugInjection.Proofs.Computational.SynRatchet.DecryptSignalHappy

open LibsignalBinary.Proofs.Runtime.Defs (openatCap)
open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk CalleeSavedPreserved Dfrac Entails GName MachineRegs Reaches
  SepPersistent SepProp StackBelow emp emp_sepConj fdCredit fsEntries pers_dup
  ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToU128 ptsToUninit ptsToUninit_zero ptsTo_append
  pure_sepConj_elim_left pure_sepConj_intro_left regsOwn sepConj_assoc sepConj_comm
  sepConj_elim_left sepConj_mono_left sepConj_mono_right sepExists_elim sepExists_intro
  sepExists_sepConj_left sepImp_intro sepImp_mp stackBelow_free_uninit
)
open AtomSep.ObjLink (AtomId CodeAtom LinkPlacement CodeAtomLoaded)
open CryptoGames.LibsignalSession (IdentityKey ShaCompress SignalMessage)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.LibsignalTripleRatchetRepr (serviceIdParse uuidTryParse)
open VerifiedLibraries.MuslRust (MuslAllocVmaDepsIfaceAt memcpyUninitSpec)
open VerifiedLibraries.Mallocng (MallocngIface MallocngPlacement MallocngBlock mkMallocngIfaceGib2)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open LibsignalBinary.Proofs.Common.AtomSepHoareBase (
  UninitSegments listNatSum ptsToUninit_eq_segments
)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimePlacement RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_no_alloc_shim_in_runtime_ctx)
open LibsignalBinary.Proofs.Protocol.Placement (maxLogLevelFilterSym)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  IdentityKeyAt OptPendingKyberOwn OptPendingPreKeyOwn OptProtoChainOwn
  OptSessionStructureOwn ProtoChainData ProtoChainOwn ProtoChainSliceOwn
  ProtoPendingKyberData ProtoPendingPreKeyData ProtoSessionData ProtocolAddressOwn
  PublicKeyAt RustBoxSliceOwn RustVecU8Own RustVecU8SliceOwn RustVecVecU8Own
  SessionRecordRawOwn SessionStructureOwn SignalMessageOwn VecProtoChainOwn
  OptBoxSliceOwn messageTypeByte resultOkNeg2Word vecNoneNicheWord
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (MaxLogOffCtx)
open LibsignalBinary.Proofs.Cli.Coins (CoinsState)
open LibsignalBinary.Proofs.Cli.HrmSpecs (
  CliHrmModelOps DirChanges HrmEval ratchetDecryptSignalSpec
)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (ratchetDecryptSignalSym)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (
  CliAddressOwn CliAddressRef CliHwStorageInv DirOwn PollReadyVecResultOwn addressTextBytes
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (decodeIdentityKey)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol2 (
  sessionStateRemoteIkSpec_frameX16 sessionStateRemoteIkSpec_frameX30
  setSessionStateRawSpec_frameX16 setSessionStateRawSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliExtProtocol CliProtocolModelOps)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (
  BoxedFuture24AddrOwn BoxedFuture32Ptr3Own BoxedFuture32TrustOwn DirValidRead
  DynFutureVtableLoaded LoadSessionPollResultOwn StoresTraitVtablesLoaded
  dirGetOpt dirUpsert evalLoadSession evalPeerIdentity identitiesDirBytes identityStoreVtAtom
  isTrustedIdentityFutVtAtom isTrustedIdentitySym loadSessionFutVtAtom loadSessionSym
  noopRetSpec noopRetSpec_frameX16 noopRetSpec_frameX30 saveIdentityFutVtAtom
  saveIdentitySym sessionStoreVtAtom sessionsDirBytes storeSessionFutVtAtom
  storeSessionSym
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs (
  boxed24AddrTraitSpec boxed24AddrTraitSpec_frameX16 boxed24AddrTraitSpec_frameX30
  boxed32Ptr3TraitSpec isTrustedIdentityPollSpec isTrustedIdentitySpec
  loadSessionPollSpec loadSessionSpec saveIdentityPollSpec saveIdentitySpec
  storeSessionPollSpec storeSessionSpec
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliExtStoresSpqr CliStoresSpqrOps)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (
  carveSubAtom checkSubCodeAtom codeAtomLoaded_subAtom shiftAtomPl shiftAtomPl_atomAddr_ne
  shiftAtomPl_atomAddr_self shiftAtomPl_no_veneers shiftAtomPl_symAddr_apply
)
open BugInjection.Proofs.Computational.SynRatchet.SubAtomKit (
  codeAtomLoaded_subAtom_place liftPlaceAtomOk liftPlaceSymOk placeAtomAt placeAtomAt_ne
  placeAtomAt_no_veneers placeAtomAt_self placeAtomAt_symAddr
)
open scoped LibsignalBinary.Proofs.Common.RflKernel
open LibsignalBinary.Proofs.Cli.SmallClonePool1 (
  POOL_PHYS_POT_MAX POOL_PHYS_RESERVE POOL_SLOTS_RESERVE POOL_SLOTS_WARMUP
  SMALL_POOL_ENTRY_PHYS SMALL_POOL_ENTRY_SLOTS
)
open LibsignalBinary.Proofs.Cli.SmallClonePool2 (amortized_chain_clone_raw_ok)
open LibsignalBinary.Proofs.Cli.SmallClonePool (
  SmallClonePoolHeap enter_smallClonePool exit_smallClonePool smallClonePoolHeap_mono
  rust_alloc_amortized_in_runtime_ctx rust_alloc_std_small_pool_in_runtime_ctx
)
open LibsignalBinary.Proofs.Cli.RatchetDefs (
  SessionStructureCloneBounded amortizedOptChainClonePhys amortizedOptChainCloneSlots
  amortizedProtoChainClonePhys amortizedProtoChainCloneSlots amortizedSessionClonePhysCost
  amortizedSessionCloneSlotsCost amortizedVecChainClonePhys amortizedVecChainCloneSlots
  chainCloneAtom decryptSignalAtom dropChainAtom dropSessionStructureAtom
  mallocPhysCost_le_linear mallocSlotsCost_le_const optPendingKyberClonePhysCost
  optPendingKyberCloneSlotsCost optPendingPreKeyClonePhysCost
  optPendingPreKeyCloneSlotsCost ratchetPhys ratchetSlots ratchetStack
  tryDecryptWithStateAtom vecU8ClonePhysCost vecU8CloneSlotsCost
)
open LibsignalBinary.Proofs.Cli.RatchetClone0 (
  ClonedVecParts alloc_u8_pure clonedVecParts_nonempty max_malloc_req_lt_pow63
  memcpy_u8_pure ofNat64_eq_zero_iff ofNat64_toNat pack_clonedVecParts ptsToU64_pair_eq
  pure_eq_emp reaches_contradict_false reaches_forget_ptsTo reaches_pure_4th
  reaches_strip_alloc_pure reloc_protoChain reloc_sessionStructure reloc_vecU8
)
open LibsignalBinary.Proofs.Cli.RatchetDrop1 (
  dealloc_no_refund_in_rt_ctx freeBlockNoRefundSpec_frameX16
  freeBlockNoRefundSpec_frameX30 reaches_forget_vecHdr24
)
open LibsignalBinary.Proofs.Cli.RatchetDrop3 (
  DropDeps dropGlueSessionStructureSpec_frameX16 dropGlueSessionStructureSpec_frameX30
  drop_glue_session_structure_code_ok
)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (
  IsVecCapWord reaches_blr_call reaches_materialize_uninit relocHead_sessionStructure
  split_ptsTo_word64
)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt2 (
  reaches_forget_boxed24 reaches_forget_boxed32Ptr3 reaches_forget_boxed32Trust
  reaches_forget_ptsTo_len reaches_forget_u64 reaches_forget_u8
)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt3 (
  ptsToU128_pair_eq reaches_apply_sub readSlice_zero_leBytes128_pair
  sessionStructure_peek_cap ss_cap_ne_neg1 word128OfBytesLE_leBytes128_pair_0
  word128OfBytesLE_leBytes128_pair_16
)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt4 (
  cliAddressOwn_as_ref pollReadyBool_some pollReadyUnit_true reaches_clean_ctx
)
open LibsignalBinary.Proofs.Cli.RatchetTryDecrypt0 (
  cliAddressOwn_as_protocolAddr tryDecryptPhysCost tryDecryptSlotsCost tryDecryptStackNeed
)
open LibsignalBinary.Proofs.Cli.RatchetDecrypt1 (
  DecArgSlots DecClosureEnv DecSavedRegs DecWakerCtx DupCtxFrom RatchetSmallPool
  RatchetSmallPoolFor SimdV10To15Eq StripDecCtx Words96At Words104At decWin0200Atom
  decWin0200Atom_ok leBytes32_word32_exact liftDecAtomOk liftDecSymOk peek_rustVecU8_len
  peek_vecProtoChain_len ppkIdField_pack ppkIdTag ppkIdVal protoChain_peek_cap
  ptsToU32_pair_u64 ptsTo_eq_words96 ptsTo_eq_words104 reaches_exit_decSub
  reaches_pers_extract readSlice16_leBytes64_pair sepImp_mp_swap simdV10To15Eq_refl
  simdV10To15Eq_step simdV10To15Eq_upd split_ptsTo_word32 stage1aPhys stage1aSlots
  unpack_rustVecU8_full unpack_rustVecU8_nonempty word64_leBytes64_pair_0
  word64_leBytes64_pair_8 zext128_trunc64 zext32_or_shift32_hi zext32_or_shift32_lo
)
open LibsignalBinary.Proofs.Cli.RatchetDecrypt3a (
  DecExitPost DecSpeVecOwn DecSpillSlots Words36At bfi_step_eq decSub_ret_eq
  decWin1e08Atom decWin1e08Atom_ok decWin2288Atom decWin2288Atom_ok
  dec_ubfm_lsr8_word32 evalBfiW32 evalBfiW32_ubfm_lsr8 ptsTo_40_eq_u32_words36
  ptsTo_eq_words36 reaches_forget_decArgWaker reaches_forget_decClosureEnv
  reaches_forget_decSpillSlots reaches_forget_words36 words36_of_16_4_16
)
open LibsignalBinary.Proofs.Cli.RatchetDecrypt3 (
  decArgSlots_u64 decWin07bcAtom decWin07bcAtom_ok decWin1fa8Atom decWin1fa8Atom_ok
  decWin2128Atom decWin2128Atom_ok
)
open LibsignalBinary.Proofs.Cli.RatchetDecrypt4a (
  DecSignalPost decWin0000Atom decWin0000Atom_ok decWin0690Atom decWin0690Atom_ok
  split_u64_zero_u32_pair
)
open LibsignalBinary.Proofs.Cli.LinkBudgets (cliStoresSpqrOps)
open LibsignalBinary.Generated.Cli (
  cst8Atom lanon_003f00a79e91920624d59726495b7b90_51Atom
  lanon_0e93aae8a0e82aa84a1b3de7af9ca450_8Atom
  lanon_0e93aae8a0e82aa84a1b3de7af9ca450_8AtomId
)
open BugInjection.Proofs.Computational.SynRatchet.WhisperRefute (
  mkSynHops synDecSignalDom synDecSignalEval synHrmStack synProtocolOps synTryHappyDom
)

attribute [local simp]
  readSlice_zero_leBytes128_pair word128OfBytesLE_leBytes128_pair_0
  word128OfBytesLE_leBytes128_pair_16 readSlice16_leBytes64_pair
  word64_leBytes64_pair_0 word64_leBytes64_pair_8
  boxed24AddrTraitSpec_frameX16 boxed24AddrTraitSpec_frameX30
  sessionStateRemoteIkSpec_frameX16 sessionStateRemoteIkSpec_frameX30
  setSessionStateRawSpec_frameX16 setSessionStateRawSpec_frameX30
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  dropGlueSessionStructureSpec_frameX16 dropGlueSessionStructureSpec_frameX30
  noopRetSpec_frameX16 noopRetSpec_frameX30

local macro "split_seg" base:term:max ns:term:max : tactic =>
  `(tactic| (have hseg := ptsToUninit_eq_segments (base := $base) $ns (by decide)
             dsimp only [UninitSegments, listNatSum] at hseg
             simp only [Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd] at hseg
             rw [hseg]))

local macro "merge_seg" base:term:max ns:term:max : tactic =>
  `(tactic| (have hseg := ptsToUninit_eq_segments (base := $base) $ns (by decide)
             dsimp only [UninitSegments, listNatSum] at hseg
             simp only [Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd] at hseg
             refine reaches_apply_sub (Entails.of_eq hseg.symm)
               (by sep_frame; exact Entails.rfl) ?_))

local macro "exit_dec_sub" pl:term:max c:term:max tgt:term:max : tactic =>
  `(tactic| refine reaches_exit_decSub $pl $c $tgt
      (by (try rw [shiftAtomPl_atomAddr_self]); bv_omega) ?_)

/-! ## 1. Carved Shared Sub-Atoms, Narrow Dependencies, & Pool Builder -/

/-- Shared prologue block (`+0x0000..+0x00a0`) identical in clean and Bug12 `decrypt_signal`. -/
@[expose] def decBlk0000Atom : CodeAtom := carveSubAtom decWin0000Atom "__dec_blk" 0x00 0xa0
/-- Shared load-copy-drop block (`+0x00dc..+0x0140`) identical in clean and Bug12 `decrypt_signal`. -/
@[expose] def decBlk00dcAtom : CodeAtom := carveSubAtom decWin0000Atom "__dec_blk" 0xdc 0x64
/-- Shared trust-check prefix (`+0x201c..+0x2054` / `+0x1fe4..+0x201c`). -/
@[expose] def decBlk201cAtom : CodeAtom := carveSubAtom decWin1fa8Atom "__dec_blk" 0x74 0x38
/-- Shared save-identity/store-session block (`+0x236c..+0x23f4` / `+0x2334..+0x23bc`). -/
@[expose] def decBlk236cAtom : CodeAtom := carveSubAtom decWin2288Atom "__dec_blk" 0xe4 0x88
/-- Shared post-store drop/dealloc/drop-ss block (`+0x2414..+0x2498` / `+0x23fc..+0x2480`). -/
@[expose] def decBlk2414Atom : CodeAtom := carveSubAtom decWin2288Atom "__dec_blk" 0x18c 0x84
/-- Shared prev-vec-dealloc and epilogue block (`+0x24d4..+0x2550` / `+0x24bc..+0x2538`). -/
@[expose] def decBlk24d4Atom : CodeAtom := carveSubAtom decWin2288Atom "__dec_blk" 0x24c 0x7c

private theorem decBlk0000Atom_ok : checkSubCodeAtom decryptSignalAtom decBlk0000Atom 0x0000 = true := by rfl_kernel
private theorem decBlk00dcAtom_ok : checkSubCodeAtom decryptSignalAtom decBlk00dcAtom 0x00dc = true := by rfl_kernel
private theorem decBlk201cAtom_ok : checkSubCodeAtom decryptSignalAtom decBlk201cAtom 0x201c = true := by rfl_kernel
private theorem decBlk236cAtom_ok : checkSubCodeAtom decryptSignalAtom decBlk236cAtom 0x236c = true := by rfl_kernel
private theorem decBlk2414Atom_ok : checkSubCodeAtom decryptSignalAtom decBlk2414Atom 0x2414 = true := by rfl_kernel
private theorem decBlk24d4Atom_ok : checkSubCodeAtom decryptSignalAtom decBlk24d4Atom 0x24d4 = true := by rfl_kernel

/-- Shared narrow prologue/tail code & dependency bundle for clean and mutant `decrypt_signal`
(`offT` = trust-save-store entry offset, `offS` = post-store `b.ne` target offset). -/
structure DecHappyCoreDeps (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) (m : MallocngIface onExit pl) (baseAddr : BitVec 64)
    (offT offS : Nat) : Prop where
  no_veneers : ∀ id off, pl.veneerAt id off = none
  sym_decrypt_signal : pl.symAddr ratchetDecryptSignalSym = baseAddr
  runtime : RuntimePlacement pl
  blk0000 : ctx ⊢ CodeAtomLoaded decBlk0000Atom (placeAtomAt pl decBlk0000Atom.id (baseAddr + 0x0000#64))
  blk00dc : ctx ⊢ CodeAtomLoaded decBlk00dcAtom (placeAtomAt pl decBlk00dcAtom.id (baseAddr + 0x00dc#64))
  blk201c : ctx ⊢ CodeAtomLoaded decBlk201cAtom (placeAtomAt pl decBlk201cAtom.id (baseAddr + BitVec.ofNat 64 offT))
  blk2128 : ctx ⊢ CodeAtomLoaded decWin2128Atom (placeAtomAt pl decWin2128Atom.id (baseAddr + BitVec.ofNat 64 (offT + 0x10c)))
  blk236c : ctx ⊢ CodeAtomLoaded decBlk236cAtom (placeAtomAt pl decBlk236cAtom.id (baseAddr + BitVec.ofNat 64 (offT + 0x350)))
  blk2414 : ctx ⊢ CodeAtomLoaded decBlk2414Atom (placeAtomAt pl decBlk2414Atom.id (baseAddr + BitVec.ofNat 64 offS))
  blk24d4 : ctx ⊢ CodeAtomLoaded decBlk24d4Atom (placeAtomAt pl decBlk24d4Atom.id (baseAddr + BitVec.ofNat 64 (offS + 0xc0)))
  jump_ne : ∀ (rb : MachineRegs) (Frame : SepProp) (post : BitVec 64 → SepProp),
    rb.pstate.z = false →
    Reaches onExit (baseAddr + BitVec.ofNat 64 offS) (ctx ∗ regsOwn rb ∗ Frame) post →
    Reaches onExit (baseAddr + BitVec.ofNat 64 (offT + 0x3d8)) (ctx ∗ regsOwn rb ∗ Frame) post
  code_drop_ss : ctx ⊢ CodeAtomLoaded dropSessionStructureAtom pl
  code_drop_ch : ctx ⊢ CodeAtomLoaded dropChainAtom pl
  memcpy : ∀ dq bs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq bs)
  vt_stores : ctx ⊢ StoresTraitVtablesLoaded pl
  rt : ctx ⊢ RuntimeLoadedCtx pl
  m_ctx : ctx ⊢ m.Ctx

/-- Minimal narrow dependencies for the single-path happy execution of clean `decryptSignalAtom`
(zero `CliHrmPlacement` or `CliHrmLoadedCtx` dependency). -/
structure DecryptHappyDeps (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) (m : MallocngIface onExit pl) : Prop where
  no_veneers : ∀ id off, pl.veneerAt id off = none
  sym_decrypt_signal : pl.symAddr ratchetDecryptSignalSym = pl.atomAddr decryptSignalAtom.id
  runtime : RuntimePlacement pl
  code_dec : ctx ⊢ CodeAtomLoaded decryptSignalAtom pl
  code_drop_ss : ctx ⊢ CodeAtomLoaded dropSessionStructureAtom pl
  code_drop_ch : ctx ⊢ CodeAtomLoaded dropChainAtom pl
  memcpy : ∀ dq bs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq bs)
  vt_stores : ctx ⊢ StoresTraitVtablesLoaded pl
  rt : ctx ⊢ RuntimeLoadedCtx pl
  m_ctx : ctx ⊢ m.Ctx

/-- Builds `RatchetSmallPool` from narrow code/runtime/memcpy dependencies alone
(zero `CliHrmPlacement` or `CliHrmLoadedCtx` dependency). -/
theorem ratchetSmallPool_of_code {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hplR : RuntimePlacement pl)
    (hcode_cc : ctx ⊢ CodeAtomLoaded chainCloneAtom pl)
    (hmemcpy : ∀ dq bs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq bs))
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx) :
    RatchetSmallPool onExit pl ctx
      (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ) :=
  ⟨SmallClonePoolHeap γ pl,
   { mono := smallClonePoolHeap_mono
     enter := enter_smallClonePool γ pl
     exit := exit_smallClonePool γ pl
     alloc_std_ok := fun pa sa =>
       rust_alloc_std_small_pool_in_runtime_ctx hplM muslDeps auxvPtr pairs randPtr rand16
         secureByte γ hplR hrt hm pa sa
     chain_clone_ok := fun srcBlock sretPtr srcPtr dq ch pa sa =>
       amortized_chain_clone_raw_ok (SmallClonePoolHeap γ pl) (MallocngBlock γ) 4880
         srcBlock sretPtr srcPtr dq ch pa sa hcode_cc (hno_ven chainCloneAtom.id)
         (rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hplR hrt)
         (hmemcpy dq) smallClonePoolHeap_mono
         (fun pa' sa' => rust_alloc_amortized_in_runtime_ctx hplM muslDeps auxvPtr pairs
           randPtr rand16 secureByte γ hplR hrt hm pa' sa') }⟩

/-- Happy-path whisper `try_decrypt_with_state<Coins>` contract shared by Bug12, Bug11, and Bug03. -/
@[expose] def synTryDecryptHappySpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (pops : CliProtocolModelOps)
    (sretPtr statePtr senderPtr receiverPtr smPtr nextPtr : BitVec 64)
    (dqS dqR dqSm dqTape : Dfrac)
    (sd sdAfter : ProtoSessionData) (sm : SignalMessage) (smAddrs : Option (List (BitVec 8)))
    (senderName : List (BitVec 8)) (senderDev32 : BitVec 32)
    (recipientName : List (BitVec 8)) (recipientDev32 : BitVec 32)
    (tape pt : List (BitVec 8)) (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := tryDecryptStackNeed m pops
  pre := fun rb =>
    ⌜rb.x0 = sretPtr ∧ rb.x1 = statePtr ∧ rb.x2 = senderPtr ∧ rb.x3 = receiverPtr ∧
      rb.x4 = smPtr ∧ rb.x5.truncate 8 = messageTypeByte .whisper ∧ rb.x6 = 0#64 ∧
      sretPtr ≠ 0#64 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 48 ≤ 2 ^ 64 ∧
      statePtr ≠ 0#64 ∧ statePtr.toNat % 8 = 0 ∧
      senderPtr ≠ 0#64 ∧ senderPtr.toNat % 8 = 0 ∧
      receiverPtr ≠ 0#64 ∧ receiverPtr.toNat % 8 = 0 ∧
      smPtr ≠ 0#64 ∧ smPtr.toNat % 8 = 0 ∧
      smAddrs = sm.addresses ∧
      sd.localIdentityPublic.length < 2 ^ 63 ∧
      sd.remoteIdentityPublic.length < 2 ^ 63 ∧
      senderName.length < 2 ^ 30 ∧
      (serviceIdParse uuidTryParse senderName).isSome ∧
      (serviceIdParse uuidTryParse recipientName).isSome ∧
      8 ≤ sm.serialized.length ∧ sm.serialized.length < 2 ^ 58 ∧
      sm.pqRatchet.length ≤ 2097152 ∧ sm.ciphertext.length ≤ MAX_MALLOC_REQ ∧
      synTryHappyDom sd sm senderName recipientName tape ∧
      tryDecryptPhysCost pops sm.ciphertext.length ≤ physAvail ∧
      tryDecryptSlotsCost pops sm.ciphertext.length ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 48 ∗
    SessionStructureOwn m.Block statePtr .full sd ∗
    ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
    ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32 ∗
    SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗
    CoinsState pl dqTape nextPtr tape ∗
    CliHwStorageInv pl ∗
    m.Heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ (pa sa : Nat) (np' : BitVec 64) (tp' : List (BitVec 8)),
      ⌜physAvail - tryDecryptPhysCost pops sm.ciphertext.length ≤ pa ∧
        slotsAvail - tryDecryptSlotsCost pops sm.ciphertext.length ≤ sa⌝ ∗
      PollReadyVecResultOwn m.Block sretPtr (some pt) ∗
      SessionStructureOwn m.Block statePtr .full sdAfter ∗
      ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
      ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32 ∗
      SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗
      CoinsState pl dqTape np' tp' ∗
      CliHwStorageInv pl ∗
      m.Heap pa sa

#derive_abi_frames synTryDecryptHappySpec

attribute [local simp] synTryDecryptHappySpec_frameX16 synTryDecryptHappySpec_frameX30

private theorem reaches_with_decSub_n {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx P rest : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    (subAtom : CodeAtom) (startOff localOff : Nat) {offBv : BitVec 64}
    (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hcode : ctx ⊢ CodeAtomLoaded decryptSignalAtom pl)
    (hok : checkSubCodeAtom decryptSignalAtom subAtom startOff = true)
    (hoff : offBv = BitVec.ofNat 64 (startOff + localOff) := by decide)
    [hd : DupCtxFrom ctx P] [hs : StripDecCtx ctx P rest]
    (hk :
      ∀ [SepPersistent (CodeAtomLoaded subAtom (shiftAtomPl pl decryptSignalAtom.id subAtom.id startOff) ∗ ctx)],
        (CodeAtomLoaded subAtom (shiftAtomPl pl decryptSignalAtom.id subAtom.id startOff) ∗ ctx ⊢
          CodeAtomLoaded subAtom (shiftAtomPl pl decryptSignalAtom.id subAtom.id startOff)) →
        (∀ id off, (shiftAtomPl pl decryptSignalAtom.id subAtom.id startOff).veneerAt id off = none) →
        Reaches onExit ((shiftAtomPl pl decryptSignalAtom.id subAtom.id startOff).atomAddr subAtom.id + BitVec.ofNat 64 localOff)
          ((CodeAtomLoaded subAtom (shiftAtomPl pl decryptSignalAtom.id subAtom.id startOff) ∗ ctx) ∗ rest) post) :
    Reaches onExit (pl.atomAddr decryptSignalAtom.id + offBv) P post := by
  subst hoff
  refine Reaches.mono_pre (Entails.trans hd.dup (sepConj_mono_right ctx hs.entails)) ?_
  let plSub := shiftAtomPl pl decryptSignalAtom.id subAtom.id startOff
  have hsub : ctx ⊢ CodeAtomLoaded subAtom plSub :=
    Entails.trans hcode (codeAtomLoaded_subAtom hok)
  have hdup : ctx ⊢ (CodeAtomLoaded subAtom plSub ∗ ctx) :=
    Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono_left ctx hsub)
  have hpc : pl.atomAddr decryptSignalAtom.id + BitVec.ofNat 64 (startOff + localOff) =
      plSub.atomAddr subAtom.id + BitVec.ofNat 64 localOff := by
    dsimp only [plSub]; rw [shiftAtomPl_atomAddr_self, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hven : ∀ id off, plSub.veneerAt id off = none :=
    shiftAtomPl_no_veneers (parentId := decryptSignalAtom.id) (subId := subAtom.id)
      (startOff := startOff) hno_ven
  rw [hpc]
  exact Reaches.mono_pre (sepConj_mono_left rest hdup) (@hk inferInstance (sepConj_elim_left _ _) hven)

private theorem reaches_with_place_n {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx P rest : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    (subAtom : CodeAtom) (baseAddr : BitVec 64) (startOff localOff : Nat) {offBv : BitVec 64}
    (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hsub : ctx ⊢ CodeAtomLoaded subAtom (placeAtomAt pl subAtom.id (baseAddr + BitVec.ofNat 64 startOff)))
    (hoff : offBv = BitVec.ofNat 64 (startOff + localOff) := by decide)
    [hd : DupCtxFrom ctx P] [hs : StripDecCtx ctx P rest]
    (hk :
      let plSub := placeAtomAt pl subAtom.id (baseAddr + BitVec.ofNat 64 startOff)
      ∀ [SepPersistent (CodeAtomLoaded subAtom plSub ∗ ctx)],
        (CodeAtomLoaded subAtom plSub ∗ ctx ⊢ CodeAtomLoaded subAtom plSub) →
        (∀ id off, plSub.veneerAt id off = none) →
        Reaches onExit (plSub.atomAddr subAtom.id + BitVec.ofNat 64 localOff)
          ((CodeAtomLoaded subAtom plSub ∗ ctx) ∗ rest) post) :
    Reaches onExit (baseAddr + offBv) P post := by
  subst hoff
  refine Reaches.mono_pre (Entails.trans hd.dup (sepConj_mono_right ctx hs.entails)) ?_
  let plSub := placeAtomAt pl subAtom.id (baseAddr + BitVec.ofNat 64 startOff)
  have hdup : ctx ⊢ (CodeAtomLoaded subAtom plSub ∗ ctx) :=
    Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono_left ctx hsub)
  have hpc : baseAddr + BitVec.ofNat 64 (startOff + localOff) =
      plSub.atomAddr subAtom.id + BitVec.ofNat 64 localOff := by
    dsimp only [plSub]; rw [placeAtomAt_self, BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [hpc]
  exact Reaches.mono_pre (sepConj_mono_left rest hdup)
    (@hk inferInstance (sepConj_elim_left _ _) (placeAtomAt_no_veneers hno_ven))

private theorem reaches_exit_place {onExit : ProcessOutcome → Prop} (baseAddr : BitVec 64)
    {P rest : SepProp} {post : BitVec 64 → SepProp}
    (ctx : SepProp) [SepPersistent ctx] {pcSub : BitVec 64} (targetOff : BitVec 64)
    [hd : DupCtxFrom ctx P] [hs : StripDecCtx ctx P rest]
    (hpc : pcSub = baseAddr + targetOff)
    (hk : Reaches onExit (baseAddr + targetOff) (ctx ∗ rest) post) :
    Reaches onExit pcSub P post := by
  rw [hpc]; exact Reaches.mono_pre (Entails.trans hd.dup (sepConj_mono_right ctx hs.entails)) hk

local macro "exit_place" base:term:max c:term:max tgt:term:max : tactic =>
  `(tactic| refine reaches_exit_place $base $c $tgt
      (by (try rw [placeAtomAt_self]); bv_omega) ?_)

private theorem place_exit_1 (pl : LinkPlacement) (a : CodeAtom) (base : BitVec 64)
    (s k t : Nat) (h : s + k = t := by omega) :
    (placeAtomAt pl a.id (base + BitVec.ofNat 64 s)).atomAddr a.id + BitVec.ofNat 64 k =
      base + BitVec.ofNat 64 t := by
  subst h; rw [placeAtomAt_self, BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem place_exit_2 (pl : LinkPlacement) (a : CodeAtom) (base : BitVec 64)
    (s k1 k2 t : Nat) (h : s + k1 + k2 = t := by omega) :
    (placeAtomAt pl a.id (base + BitVec.ofNat 64 s)).atomAddr a.id +
        BitVec.ofNat 64 k1 + BitVec.ofNat 64 k2 =
      base + BitVec.ofNat 64 t := by
  subst h; rw [placeAtomAt_self, BitVec.add_assoc, BitVec.add_assoc,
    ← BitVec.ofNat_add, ← BitVec.ofNat_add, Nat.add_assoc]

local macro "exit_place_off" base:term:max c:term:max tgt:term:max : tactic =>
  `(tactic| refine reaches_exit_place $base $c (BitVec.ofNat 64 $tgt)
      (by first | exact place_exit_1 _ _ $base _ _ $tgt (by omega)
                | exact place_exit_2 _ _ $base _ _ _ $tgt (by omega)) ?_)

private theorem place_ret_eq (pl : LinkPlacement) (subAtom : CodeAtom) (baseAddr : BitVec 64)
    (startOff nextLocal nextFull : Nat) (h : startOff + nextLocal = nextFull := by omega) :
    (placeAtomAt pl subAtom.id (baseAddr + BitVec.ofNat 64 startOff)).atomAddr subAtom.id +
        BitVec.ofNat 64 nextLocal =
      baseAddr + BitVec.ofNat 64 nextFull := by
  subst h; rw [placeAtomAt_self, BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem DecryptHappyDeps.toCore {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (h : DecryptHappyDeps onExit pl ctx m) :
    DecHappyCoreDeps onExit pl ctx m (pl.atomAddr decryptSignalAtom.id) 0x201c 0x2414 where
  no_veneers := h.no_veneers
  sym_decrypt_signal := h.sym_decrypt_signal
  runtime := h.runtime
  blk0000 := Entails.trans h.code_dec (codeAtomLoaded_subAtom_place h.no_veneers decBlk0000Atom_ok (by rfl_kernel))
  blk00dc := Entails.trans h.code_dec (codeAtomLoaded_subAtom_place h.no_veneers decBlk00dcAtom_ok (by rfl_kernel))
  blk201c := Entails.trans h.code_dec (codeAtomLoaded_subAtom_place h.no_veneers decBlk201cAtom_ok (by rfl_kernel))
  blk2128 := Entails.trans h.code_dec (codeAtomLoaded_subAtom_place h.no_veneers decWin2128Atom_ok (by rfl_kernel))
  blk236c := Entails.trans h.code_dec (codeAtomLoaded_subAtom_place h.no_veneers decBlk236cAtom_ok (by rfl_kernel))
  blk2414 := Entails.trans h.code_dec (codeAtomLoaded_subAtom_place h.no_veneers decBlk2414Atom_ok (by rfl_kernel))
  blk24d4 := Entails.trans h.code_dec (codeAtomLoaded_subAtom_place h.no_veneers decBlk24d4Atom_ok (by rfl_kernel))
  jump_ne := fun rb Frame post hz hcont => by
    refine reaches_with_decSub_n decWin2288Atom 0x2288 0x16c h.no_veneers h.code_dec
      decWin2288Atom_ok rfl fun hsub _ => ?_
    have _ := hsub
    have hrz : rb = { rb with pstate := { rb.pstate with z := false } } := by
      cases rb; rename_i ps _ _; cases ps; dsimp only at hz ⊢; rw [hz]
    rw [hrz]; sym_branch _hne; exit_dec_sub pl ctx 0x2414#64
    exact Reaches.mono_pre (by rw [← hrz]; exact Entails.rfl) hcont
  code_drop_ss := h.code_drop_ss
  code_drop_ch := h.code_drop_ch
  memcpy := h.memcpy
  vt_stores := h.vt_stores
  rt := h.rt
  m_ctx := h.m_ctx

private theorem vt_slot_load_session_n {pl : LinkPlacement} {ctx : SepProp}
    (hvt : ctx ⊢ StoresTraitVtablesLoaded pl) :
    ctx ⊢ ⌜(pl.atomAddr sessionStoreVtAtom.id).toNat % 8 = 0 ∧
      (pl.atomAddr sessionStoreVtAtom.id).toNat + 40 ≤ 2 ^ 48⌝ ∗
      ptsToU64 (pl.atomAddr sessionStoreVtAtom.id + 0x18#64) .discarded (pl.symAddr loadSessionSym) :=
  Entails.trans hvt (by
    dsimp only [StoresTraitVtablesLoaded]
    exact pure_sepConj_elim_left fun ⟨h1, h2, _⟩ => pure_sepConj_intro_left ⟨h1, h2⟩ (by sep_cancel))

private theorem vt_slot_store_session_n {pl : LinkPlacement} {ctx : SepProp}
    (hvt : ctx ⊢ StoresTraitVtablesLoaded pl) :
    ctx ⊢ ⌜(pl.atomAddr sessionStoreVtAtom.id).toNat % 8 = 0 ∧
      (pl.atomAddr sessionStoreVtAtom.id).toNat + 40 ≤ 2 ^ 48⌝ ∗
      ptsToU64 (pl.atomAddr sessionStoreVtAtom.id + 0x20#64) .discarded (pl.symAddr storeSessionSym) :=
  Entails.trans hvt (by
    dsimp only [StoresTraitVtablesLoaded]
    exact pure_sepConj_elim_left fun ⟨h1, h2, _⟩ => pure_sepConj_intro_left ⟨h1, h2⟩ (by sep_cancel))

private theorem vt_slot_save_identity_n {pl : LinkPlacement} {ctx : SepProp}
    (hvt : ctx ⊢ StoresTraitVtablesLoaded pl) :
    ctx ⊢ ⌜(pl.atomAddr identityStoreVtAtom.id).toNat % 8 = 0 ∧
      (pl.atomAddr identityStoreVtAtom.id).toNat + 64 ≤ 2 ^ 48⌝ ∗
      ptsToU64 (pl.atomAddr identityStoreVtAtom.id + 0x28#64) .discarded (pl.symAddr saveIdentitySym) :=
  Entails.trans hvt (by
    dsimp only [StoresTraitVtablesLoaded]
    exact pure_sepConj_elim_left fun ⟨_, _, h1, h2, _⟩ => pure_sepConj_intro_left ⟨h1, h2⟩ (by sep_cancel))

private theorem vt_slot_is_trusted_id_n {pl : LinkPlacement} {ctx : SepProp}
    (hvt : ctx ⊢ StoresTraitVtablesLoaded pl) :
    ctx ⊢ ⌜(pl.atomAddr identityStoreVtAtom.id).toNat % 8 = 0 ∧
      (pl.atomAddr identityStoreVtAtom.id).toNat + 64 ≤ 2 ^ 48⌝ ∗
      ptsToU64 (pl.atomAddr identityStoreVtAtom.id + 0x30#64) .discarded (pl.symAddr isTrustedIdentitySym) :=
  Entails.trans hvt (by
    dsimp only [StoresTraitVtablesLoaded]
    exact pure_sepConj_elim_left fun ⟨_, _, h1, h2, _⟩ => pure_sepConj_intro_left ⟨h1, h2⟩ (by sep_cancel))

/-- Shared 3-instruction optional future-drop snippets (`mov x0, x19` / `mov x0, x20`). -/
private def optDrop3Atom : CodeAtom := carveSubAtom decWin0000Atom "__dec_opt_drop" 0x11c 0x0c
private def optDrop3X20Atom : CodeAtom := carveSubAtom decWin2128Atom "__dec_opt_drop20" 0x34 0x0c

local macro "def_opt_drop_place" name:ident dropAtom:term:max : command =>
  `(private theorem $name {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
      {ctx P Frame : SepProp} [SepPersistent ctx] {baseAddr : BitVec 64}
      (subAtom : CodeAtom) (startOff locOff fullOff nextFull : Nat)
      (rb : MachineRegs) {dropFn : BitVec 64} (rem : Nat) {post : BitVec 64 → SepProp}
      (hno_ven : ∀ id off, pl.veneerAt id off = none)
      (hsub : ctx ⊢ CodeAtomLoaded subAtom (placeAtomAt pl subAtom.id (baseAddr + BitVec.ofNat 64 startOff)))
      (hok3 : checkSubCodeAtom subAtom $dropAtom locOff = true := by rfl_kernel)
      (hfull : startOff + locOff = fullOff := by omega)
      (hnext : fullOff + 0x0c = nextFull := by omega)
      (hdrop : AbiCallOk onExit dropFn ctx noopRetSpec)
      (hsp : rb.sp.toNat % 16 = 0) (hx8 : rb.x8 = dropFn)
      (hpre : P ⊢ ctx ∗ regsOwn rb ∗ StackBelow rb.sp rem ∗ Frame)
      (hcont : ∀ rb', CalleeSavedPreserved rb rb' →
        Reaches onExit (baseAddr + BitVec.ofNat 64 nextFull)
          (ctx ∗ regsOwn rb' ∗ StackBelow rb.sp rem ∗ Frame) post) :
      Reaches onExit (baseAddr + BitVec.ofNat 64 fullOff) P post := by
    subst hfull; subst hnext
    refine Reaches.mono_pre hpre ?_
    have h3 : ctx ⊢ CodeAtomLoaded $dropAtom
        (placeAtomAt pl ($dropAtom).id (baseAddr + BitVec.ofNat 64 (startOff + locOff))) := by
      refine Entails.trans hsub (Entails.trans (codeAtomLoaded_subAtom hok3)
        (BugInjection.Proofs.Computational.SynRatchet.SubAtomKit.codeAtomLoaded_congr_pl ?_ ?_ ?_ ?_ ?_))
      · rw [shiftAtomPl_atomAddr_self, placeAtomAt_self, placeAtomAt_self,
            BitVec.add_assoc, ← BitVec.ofNat_add]
      · intro off; rw [shiftAtomPl_no_veneers (placeAtomAt_no_veneers hno_ven), placeAtomAt_no_veneers hno_ven]
      · intro r hr; cases hr
      · intro r hr; cases hr
      · intro r hr; cases hr
    refine reaches_with_place_n $dropAtom baseAddr (startOff + locOff) 0 hno_ven h3 (by simp)
      fun hsub3 _ => ?_
    have _ := hsub3
    have hr : rb = { rb with x8 := dropFn } := by cases rb; dsimp only at hx8 ⊢; rw [hx8]
    rw [hr]; sym_branch _hdz
    · exit_place baseAddr ctx (BitVec.ofNat 64 (startOff + locOff + 0x0c)); sym_bind_regs r0
      exact hcont r0 (by constructor <;> rfl)
    · sym_steps 1; sym_step; sym_bind_regs rC
      refine reaches_blr_call (Frame := Frame) (rb := rC) (cap := rem)
        (nextPc := baseAddr + BitVec.ofNat 64 (startOff + locOff + 0x0c)) hdrop hsp
        (by dsimp only [rC]; exact place_ret_eq pl $dropAtom baseAddr (startOff + locOff) 0x0c _ rfl)
        (Nat.zero_le rem)
        (by dsimp only [noopRetSpec]; rw [show rC.sp = rb.sp from rfl, emp_sepConj]; sep_cancel)
        fun rb' hcs => Reaches.mono_pre
          (by dsimp only [noopRetSpec]; rw [show rC.sp = rb.sp from rfl, emp_sepConj]; exact Entails.rfl)
          (hcont rb' (CalleeSavedPreserved.trans (by constructor <;> rfl) hcs)))

def_opt_drop_place opt_drop_at_n optDrop3Atom
def_opt_drop_place opt_drop_x20_at_n optDrop3X20Atom

/-! ## 2. Local Layout & Stack-Split Helpers -/

@[expose] def DecHighUninit (spF : BitVec 64) : SepProp :=
  ptsToUninit (spF + 0x780#64) 0x720

theorem decHighUninit_eq (spF : BitVec 64) :
    DecHighUninit spF = ptsToUninit (spF + 0x780#64) 0x720 := rfl

theorem dec_stack_init_split (rb0 : MachineRegs) (spF : BitVec 64)
    (hspF : spF = rb0.sp - 3856#64) :
    ptsToUninit spF 3856 =
      (ptsToUninit spF 8 ∗ ptsToUninit (spF + 0x08#64) 0xb8 ∗
        ptsToUninit (spF + 0xc0#64) 16 ∗ ptsToUninit (spF + 0xd0#64) 16 ∗
        ptsToUninit (spF + 0xe0#64) 16 ∗ ptsToUninit (spF + 0xf0#64) 16 ∗
        ptsToUninit (spF + 0x100#64) 16 ∗ ptsToUninit (spF + 0x110#64) 16 ∗
        ptsToUninit (spF + 0x120#64) 16 ∗ ptsToUninit (spF + 0x130#64) 16 ∗
        ptsToUninit (spF + 0x140#64) 0x1a8 ∗ ptsToUninit (spF + 0x2e8#64) 1 ∗
        ptsToUninit (spF + 0x2e9#64) 7 ∗ ptsToUninit (spF + 0x2f0#64) 8 ∗
        ptsToUninit (spF + 0x2f8#64) 8 ∗ ptsToUninit (spF + 0x300#64) 8 ∗
        ptsToUninit (spF + 0x308#64) 8 ∗ ptsToUninit (spF + 0x310#64) 8 ∗
        ptsToUninit (spF + 0x318#64) 8 ∗ ptsToUninit (spF + 0x320#64) 0x2f0 ∗
        ptsToUninit (spF + 0x610#64) 368 ∗ DecHighUninit spF ∗
        ptsToUninit (rb0.sp - 0x70#64) 16 ∗ ptsToUninit ((rb0.sp - 0x70#64) + 0x10#64) 16 ∗
        ptsToUninit ((rb0.sp - 0x70#64) + 0x20#64) 16 ∗ ptsToUninit ((rb0.sp - 0x70#64) + 0x30#64) 16 ∗
        ptsToUninit ((rb0.sp - 0x70#64) + 0x40#64) 16 ∗ ptsToUninit ((rb0.sp - 0x70#64) + 0x50#64) 16 ∗
        ptsToUninit ((rb0.sp - 0x70#64) + 0x60#64) 16) := by
  rw [decHighUninit_eq]
  have heq70 : spF + 0xea0#64 = rb0.sp - 0x70#64 := by subst hspF; bv_omega
  have h1 := ptsToUninit_eq_segments (base := spF)
    [8, 0xb8, 16, 16, 16, 16, 16, 16, 16, 16, 0x1a8, 1, 7, 8, 8, 8, 8, 8, 8, 0x2f0, 368, 0x720, 0x70]
    (by decide)
  have h2 := ptsToUninit_eq_segments (base := rb0.sp - 0x70#64) [16, 16, 16, 16, 16, 16, 16] (by decide)
  dsimp only [UninitSegments, listNatSum] at h1 h2
  simp only [Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd] at h1 h2
  rw [h1, heq70, h2]

@[expose] def regIdsWord (sd : ProtoSessionData) : BitVec 64 :=
  (sd.remoteRegistrationId.zeroExtend 64) ||| ((sd.localRegistrationId.zeroExtend 64) <<< 32)

theorem ptsToU32_regIds_eq (p : BitVec 64) (sd : ProtoSessionData) :
    (ptsToU32 p .full sd.remoteRegistrationId ∗ ptsToU32 (p + 4#64) .full sd.localRegistrationId) =
      ptsToU64 p .full (regIdsWord sd) := by
  simpa only [regIdsWord, zext32_or_shift32_lo, zext32_or_shift32_hi] using
    ptsToU32_pair_u64 p (regIdsWord sd)

theorem signalMessage_peek_ver (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (sm : SignalMessage) (addrs : Option (List (BitVec 8))) :
    SignalMessageOwn block ptr dq sm addrs ⊢
      ⌜ptr.toNat + 120 ≤ 2 ^ 64⌝ ∗ ptsToU8 (ptr + 0x70#64) dq sm.messageVersion ∗
      (ptsToU8 (ptr + 0x70#64) dq sm.messageVersion -∗ SignalMessageOwn block ptr dq sm addrs) := by
  unfold SignalMessageOwn
  refine sepExists_elim fun pad => pure_sepConj_elim_left fun ⟨hbnd, hpad⟩ => ?_
  rw [pure_eq_emp hbnd, emp_sepConj]
  let Rest := RustVecU8Own block ptr dq sm.pqRatchet ∗
    RustBoxSliceOwn block (ptr + 0x18#64) dq sm.ciphertext ∗
    RustBoxSliceOwn block (ptr + 0x28#64) dq sm.serialized ∗
    PublicKeyAt (ptr + 0x38#64) dq sm.senderRatchetKey ∗
    OptBoxSliceOwn block (ptr + 0x58#64) dq addrs ∗
    ptsToU32 (ptr + 0x68#64) dq sm.counter ∗ ptsToU32 (ptr + 0x6c#64) dq sm.previousCounter ∗
    ptsTo (ptr + 0x71#64) dq pad
  refine Entails.trans (by dsimp only [Rest]; sep_perm :
      _ ⊢ ptsToU8 (ptr + 0x70#64) dq sm.messageVersion ∗ Rest)
    (sepConj_mono_right _ (sepImp_intro ?_))
  dsimp only [Rest]; refine Entails.trans ?_ (sepExists_intro _ pad)
  rw [pure_eq_emp ⟨hbnd, hpad⟩, emp_sepConj]; sep_perm

theorem peek_pollReadyVec_some (block : BitVec 64 → Nat → SepProp)
    (p : BitVec 64) (pt : List (BitVec 8)) :
    PollReadyVecResultOwn block p (some pt) ⊢
      ptsToU64 p .full resultOkNeg2Word ∗
      (ptsToU64 p .full resultOkNeg2Word -∗ PollReadyVecResultOwn block p (some pt)) := by
  unfold PollReadyVecResultOwn
  refine sepExists_elim fun tail16 => pure_sepConj_elim_left fun ⟨hbnd, htl⟩ => ?_
  refine Entails.trans (by sep_perm : _ ⊢ ptsToU64 p .full resultOkNeg2Word ∗
      (RustVecU8Own block (p + 8#64) .full pt ∗ ptsTo (p + 32#64) .full tail16))
    (sepConj_mono_right _ (sepImp_intro ?_))
  refine Entails.trans ?_ (sepExists_intro _ tail16)
  rw [pure_eq_emp ⟨hbnd, htl⟩, emp_sepConj]; sep_perm

theorem isVecCapWord_ne_neg123 {w : BitVec 64} (hw : IsVecCapWord w) :
    w ≠ (-3#64 : BitVec 64) ∧ w ≠ resultOkNeg2Word ∧ w + 1#64 ≠ 0#64 := by
  rcases hw with ⟨hne1, hne2, hne3⟩; refine ⟨hne3, hne2, fun h1 => hne1 ?_⟩
  dsimp only [vecNoneNicheWord]; bv_omega

theorem pack_empty_vecVec_from_parts (block : BitVec 64 → Nat → SepProp)
    (p prevBuf : BitVec 64) (prevCap : Nat)
    (hp24 : p.toNat + 24 ≤ 2 ^ 64) (hpv_lt : prevCap < 2 ^ 63) (hpv_24 : 24 * prevCap < 2 ^ 63)
    (hpv_ne : prevBuf ≠ 0#64) (hpv_al : prevBuf.toNat % 8 = 0)
    (hpv_bnd : prevBuf.toNat + 24 * prevCap ≤ 2 ^ 64) :
    (ptsTo p .full (leBytes64 (BitVec.ofNat 64 prevCap) ++ leBytes64 prevBuf) ∗
      ptsToU32 (p + 0x10#64) .full 0#32 ∗ ptsToU32 (p + 0x14#64) .full 0#32 ∗
      (if prevCap = 0 then emp else ptsToUninit prevBuf (24 * prevCap) ∗ block prevBuf (24 * prevCap))) ⊢
      RustVecVecU8Own block p .full [] := by
  rw [← ptsToU64_pair_eq p, show p + 0x14#64 = (p + 0x10#64) + 4#64 by bv_omega,
      ← sepConj_assoc (ptsToU32 (p + 0x10#64) _ _), ← split_u64_zero_u32_pair (p + 0x10#64)]
  dsimp only [RustVecVecU8Own, RustVecU8SliceOwn]
  refine Entails.trans ?_ (sepExists_intro _ prevCap); refine Entails.trans ?_ (sepExists_intro _ prevBuf)
  rw [pure_eq_emp ⟨hp24, Nat.zero_le _, hpv_lt, hpv_24, hpv_ne, hpv_al, hpv_bnd⟩, emp_sepConj]
  simp only [List.length_nil, Nat.sub_zero, Nat.mul_zero, BitVec.add_zero]
  by_cases hc0 : prevCap = 0 <;> simp only [hc0, ↓reduceIte, emp_sepConj] <;> dsimp only [ptsToU64] <;> sep_perm

theorem split_ptsTo_24_u32_u128_u32 (p : BitVec 64) {bs : List (BitVec 8)}
    (hl : bs.length = 24) :
    ptsTo p .full bs =
      (ptsToU32 p .full (word32OfBytesLE bs 0) ∗
        ptsToU128 (p + 4#64) .full (word128OfBytesLE (bs.drop 4) 0) ∗
        ptsToU32 (p + 20#64) .full (word32OfBytesLE (bs.drop 20) 0)) := by
  rw [split_ptsTo_word32 p (n := 20) hl,
      LibsignalBinary.Proofs.Cli.RatchetEncrypt1.split_ptsTo_word128 (p + 4#64) (n := 4) (by simp [hl]),
      split_ptsTo_word32 ((p + 4#64) + 16#64) (n := 0) (by simp [hl]),
      show List.drop 4 (List.drop 16 (List.drop 4 bs)) = [] by simp [hl],
      AtomSep.ptsTo_nil, AtomSep.sepConj_emp]
  simp only [List.drop_drop, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]

theorem cap_add_one_ne_zero {c : Nat} (hc : c < 2 ^ 63) :
    BitVec.ofNat 64 c + 1#64 ≠ 0#64 := by
  intro hz
  have htn : (BitVec.ofNat 64 c + 1#64).toNat = c + 1 := by
    rw [BitVec.toNat_add, ofNat64_toNat (by omega), show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega)]
  have h0 := congrArg BitVec.toNat hz; rw [htn] at h0; simp at h0

theorem optPpk_some_peek (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (ppk : ProtoPendingPreKeyData) :
    OptPendingPreKeyOwn block ptr .full (some ppk) ⊢
      ∃ₛ w0 : BitVec 64, ⌜w0 + 1#64 ≠ 0#64⌝ ∗ ptsToU64 ptr .full w0 ∗
        (ptsToU64 ptr .full w0 -∗ OptPendingPreKeyOwn block ptr .full (some ppk)) := by
  dsimp only [OptPendingPreKeyOwn, RustVecU8Own]
  refine sepExists_elim fun p1 => pure_sepConj_elim_left fun hp => ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun c => ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun b => ?_
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hv => ?_
  refine Entails.trans ?_ (sepExists_intro _ (BitVec.ofNat 64 c))
  rw [pure_eq_emp (cap_add_one_ne_zero hv.2.2.1), emp_sepConj]
  refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ ptsToU64 ptr .full _ ∗ _)
    (sepConj_mono_right _ (sepImp_intro ?_))
  refine Entails.trans ?_ (sepExists_intro _ p1); rw [pure_eq_emp hp, emp_sepConj, sepExists_sepConj_left]
  refine Entails.trans ?_ (sepExists_intro _ c); rw [sepExists_sepConj_left]
  refine Entails.trans ?_ (sepExists_intro _ b); rw [sepConj_assoc, pure_eq_emp hv, emp_sepConj]; sep_perm

theorem optKyber_some_peek (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (pk : ProtoPendingKyberData) :
    OptPendingKyberOwn block ptr .full (some pk) ⊢
      ∃ₛ w0 : BitVec 64, ⌜w0 + 1#64 ≠ 0#64⌝ ∗ ptsToU64 ptr .full w0 ∗
        (ptsToU64 ptr .full w0 -∗ OptPendingKyberOwn block ptr .full (some pk)) := by
  dsimp only [OptPendingKyberOwn, RustVecU8Own]
  refine sepExists_elim fun p1 => pure_sepConj_elim_left fun hp => ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun c => ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun b => ?_
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hv => ?_
  refine Entails.trans ?_ (sepExists_intro _ (BitVec.ofNat 64 c))
  rw [pure_eq_emp (cap_add_one_ne_zero hv.2.2.1), emp_sepConj]
  refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ ptsToU64 ptr .full _ ∗ _)
    (sepConj_mono_right _ (sepImp_intro ?_))
  refine Entails.trans ?_ (sepExists_intro _ p1); rw [pure_eq_emp hp, emp_sepConj, sepExists_sepConj_left]
  refine Entails.trans ?_ (sepExists_intro _ c); rw [sepExists_sepConj_left]
  refine Entails.trans ?_ (sepExists_intro _ b); rw [sepConj_assoc, pure_eq_emp hv, emp_sepConj]; sep_perm

theorem optPpk_some_unpack (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (ppk : ProtoPendingPreKeyData) :
    OptPendingPreKeyOwn block ptr .full (some ppk) ⊢
      ∃ₛ padOpt padEnd : List (BitVec 8), ⌜ptr.toNat + 48 ≤ 2 ^ 64 ∧ padEnd.length = 4 ∧ padOpt.length = 4⌝ ∗
        RustVecU8Own block ptr .full ppk.baseKey ∗
        ptsToU32 (ptr + 24#64) .full (ppkIdTag ppk.preKeyId) ∗
        ptsToU32 (ptr + 28#64) .full (ppkIdVal ppk.preKeyId padOpt) ∗
        ptsToU64 (ptr + 32#64) .full ppk.timestamp ∗
        ptsToU32 (ptr + 40#64) .full ppk.signedPreKeyId ∗ ptsTo (ptr + 44#64) .full padEnd := by
  dsimp only [OptPendingPreKeyOwn]
  refine sepExists_elim fun padEnd => pure_sepConj_elim_left fun ⟨hp48, hpEnd⟩ => ?_
  cases ppk.preKeyId with
  | none =>
    rw [← sepConj_assoc, sepConj_comm (RustVecU8Own _ _ _ _), sepConj_assoc, sepExists_sepConj_left]
    refine sepExists_elim fun padOpt => ?_; rw [sepConj_assoc]
    refine pure_sepConj_elim_left fun hpOpt => ?_
    refine Entails.trans ?_ (sepExists_intro _ padOpt); refine Entails.trans ?_ (sepExists_intro _ padEnd)
    rw [pure_eq_emp ⟨hp48, hpEnd, hpOpt⟩, emp_sepConj]
    dsimp only [ppkIdTag, ppkIdVal, ptsToU32]; rw [leBytes32_word32_exact hpOpt]; sep_perm
  | some id =>
    refine Entails.trans ?_ (sepExists_intro _ [0#8, 0#8, 0#8, 0#8])
    refine Entails.trans ?_ (sepExists_intro _ padEnd)
    rw [pure_eq_emp ⟨hp48, hpEnd, (rfl : ([0#8, 0#8, 0#8, 0#8] : List (BitVec 8)).length = 4)⟩, emp_sepConj]
    dsimp only [ppkIdTag, ppkIdVal]; sep_perm

theorem optPpk_some_pack (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (ppk : ProtoPendingPreKeyData)
    {padOpt padEnd : List (BitVec 8)} (hp48 : ptr.toNat + 48 ≤ 2 ^ 64)
    (hpEnd : padEnd.length = 4) (hpOpt : padOpt.length = 4) :
    (RustVecU8Own block ptr .full ppk.baseKey ∗
      ptsToU32 (ptr + 24#64) .full (ppkIdTag ppk.preKeyId) ∗
      ptsToU32 (ptr + 28#64) .full (ppkIdVal ppk.preKeyId padOpt) ∗
      ptsToU64 (ptr + 32#64) .full ppk.timestamp ∗
      ptsToU32 (ptr + 40#64) .full ppk.signedPreKeyId ∗ ptsTo (ptr + 44#64) .full padEnd) ⊢
      OptPendingPreKeyOwn block ptr .full (some ppk) := by
  dsimp only [OptPendingPreKeyOwn]; refine Entails.trans ?_ (sepExists_intro _ padEnd)
  rw [pure_eq_emp ⟨hp48, hpEnd⟩, emp_sepConj]
  have hid := ppkIdField_pack (ptr + 24#64) ppk.preKeyId padOpt hpOpt
  rw [show (ptr + 24#64) + 4#64 = ptr + 28#64 by bv_omega] at hid
  sep_rw [hid]; cases ppk.preKeyId <;> dsimp only <;> sep_perm

theorem optKyber_some_unpack (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (pk : ProtoPendingKyberData) :
    OptPendingKyberOwn block ptr .full (some pk) ⊢
      ∃ₛ padKyb : List (BitVec 8), ⌜ptr.toNat + 32 ≤ 2 ^ 64 ∧ padKyb.length = 4⌝ ∗
        RustVecU8Own block ptr .full pk.ciphertext ∗
        ptsToU32 (ptr + 24#64) .full pk.preKeyId ∗ ptsTo (ptr + 28#64) .full padKyb := by
  dsimp only [OptPendingKyberOwn]
  refine sepExists_elim fun padKyb => Entails.trans ?_ (sepExists_intro _ padKyb)
  refine pure_sepConj_elim_left fun h => ?_; rw [pure_eq_emp h, emp_sepConj]; sep_perm

theorem optKyber_some_pack (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (pk : ProtoPendingKyberData)
    {padKyb : List (BitVec 8)} (hp32 : ptr.toNat + 32 ≤ 2 ^ 64) (hpKyb : padKyb.length = 4) :
    (RustVecU8Own block ptr .full pk.ciphertext ∗
      ptsToU32 (ptr + 24#64) .full pk.preKeyId ∗ ptsTo (ptr + 28#64) .full padKyb) ⊢
      OptPendingKyberOwn block ptr .full (some pk) := by
  dsimp only [OptPendingKyberOwn]; refine Entails.trans ?_ (sepExists_intro _ padKyb)
  rw [pure_eq_emp ⟨hp32, hpKyb⟩, emp_sepConj]; sep_perm

theorem decSignalPost_ok_n {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl}
    {sretPtr smPtr remotePtr localPtr sessPtr idPtr np' : BitVec 64}
    {dqSm dqR dqL dqFs dqTape : Dfrac} {entries : FsPath → Option FsEntry}
    {sm : SignalMessage} {smAddrs : Option (List (BitVec 8))}
    {rName : List (BitVec 8)} {rDev : BitVec 8} {lName : List (BitVec 8)} {lDev : BitVec 8}
    {pt : List (BitVec 8)} {c1 c2 c3 : DirChanges} {tp' : List (BitVec 8)} {paOrig saOrig pa sa : Nat}
    {res : HrmEval (List (BitVec 8) × DirChanges × DirChanges × DirChanges)}
    (hok : res = .ok (pt, c1, c2, c3)) (hpa : paOrig ≤ pa) (hsa : saOrig ≤ sa) :
    PollReadyVecResultOwn m.Block sretPtr (some pt) ∗ SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗
      CliAddressOwn m.Block remotePtr dqR rName rDev ∗ CliAddressOwn m.Block localPtr dqL lName lDev ∗
      DirOwn m.Block idPtr 1#64 0 .full c1 ∗
      DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full c2 ∗
      DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full c3 ∗
      CoinsState pl dqTape np' tp' ∗ CliHwStorageInv pl ∗ openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa sa ⊢
      DecSignalPost m sretPtr smPtr remotePtr localPtr sessPtr idPtr
        dqSm dqR dqL dqFs dqTape entries sm smAddrs rName rDev lName lDev paOrig saOrig res := by
  dsimp only [DecSignalPost]; rw [hok]; dsimp only
  refine Entails.trans ?_ (sepExists_intro _ pa); refine Entails.trans ?_ (sepExists_intro _ sa)
  refine Entails.trans ?_ (sepExists_intro _ np'); refine Entails.trans ?_ (sepExists_intro _ tp')
  rw [pure_eq_emp ⟨hpa, hsa⟩, emp_sepConj]; sep_perm

theorem isVecCapWord_of_lt63 {n : Nat} (hn : n < 2 ^ 63) : IsVecCapWord (BitVec.ofNat 64 n) := by
  have htn : (BitVec.ofNat 64 n).toNat = n := Nat.mod_eq_of_lt (by omega)
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
    have ht := congrArg BitVec.toNat h <;> rw [htn] at ht
  · rw [show vecNoneNicheWord.toNat = 2 ^ 64 - 1 by decide] at ht; omega
  · rw [show resultOkNeg2Word.toNat = 2 ^ 64 - 2 by decide] at ht; omega
  · rw [show (-3#64 : BitVec 64).toNat = 2 ^ 64 - 3 by decide] at ht; omega

theorem dec_loaded_pack_154 (spF wOpt0 : BitVec 64) {bs336 : List (BitVec 8)}
    (hl336 : bs336.length = 336) :
    let bs348 := leBytes32 0#32 ++ leBytes64 wOpt0 ++ bs336
    (ptsToU128 (spF + 0x154#64) .full (word128OfBytesLE (bs348.take 36) 0) ∗
      ptsToU128 (spF + 0x164#64) .full (word128OfBytesLE ((bs348.take 36).drop 16) 0) ∗
      ptsToU32 (spF + 0x174#64) .full (word32OfBytesLE ((bs348.take 36).drop 32) 0) ∗
      ptsTo (spF + 0x178#64) .full (bs348.drop 36)) =
    (ptsToU32 (spF + 0x154#64) .full 0#32 ∗ ptsToU64 (spF + 0x158#64) .full wOpt0 ∗
      ptsTo (spF + 0x160#64) .full bs336) := by
  intro bs348
  have hl348 : bs348.length = 348 := by dsimp only [bs348]; simp [hl336]
  have hw36 := (ptsTo_eq_words36 (spF + 0x154#64) (bs := bs348.take 36) (by simp [hl348])).symm
  dsimp only [Words36At] at hw36; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hw36
  rw [← sepConj_assoc, ← sepConj_assoc,
      show ((ptsToU128 (spF + 0x154#64) .full (word128OfBytesLE (bs348.take 36) 0) ∗
        ptsToU128 (spF + 0x164#64) .full (word128OfBytesLE ((bs348.take 36).drop 16) 0)) ∗
        ptsToU32 (spF + 0x174#64) .full (word32OfBytesLE ((bs348.take 36).drop 32) 0)) =
        (ptsToU128 (spF + 0x154#64) .full (word128OfBytesLE (bs348.take 36) 0) ∗
          ptsToU128 (spF + 0x164#64) .full (word128OfBytesLE ((bs348.take 36).drop 16) 0) ∗
          ptsToU32 (spF + 0x174#64) .full (word32OfBytesLE ((bs348.take 36).drop 32) 0)) by sep_perm,
      hw36]
  have happ := (ptsTo_append (addr := spF + 0x154#64) (dq := .full) (bs1 := bs348.take 36)
    (bs2 := bs348.drop 36) (by simp [hl348])).symm
  rw [show (bs348.take 36).length = 36 by simp [hl348], List.take_append_drop] at happ
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at happ; rw [happ]; dsimp only [bs348]
  rw [List.append_assoc, ptsTo_append (addr := spF + 0x154#64) (dq := .full) (by simp [hl336]),
      ptsTo_append (addr := (spF + 0x154#64) + BitVec.ofNat 64 (leBytes32 0#32).length)
        (dq := .full) (by simp [hl336])]
  simp only [show (leBytes32 0#32).length = 4 by simp, show (leBytes64 wOpt0).length = 8 by simp,
    BitVec.add_assoc, BitVec.reduceAdd]; rfl

theorem dec_pack_cloned_ss (block : BitVec 64 → Nat → SepProp) (dstPtr : BitVec 64)
    (sd : ProtoSessionData) (ppk : ProtoPendingPreKeyData) (pkk : ProtoPendingKyberData)
    (o1 o2 o3 oAlice oPq oPpk oKyb scW0 rcOut : BitVec 64)
    (scTail96 padOpt padPpkDst padKybDst : List (BitVec 8))
    (hbnd : dstPtr.toNat + 344 ≤ 2 ^ 64)
    (hppk_eq : sd.pendingPreKey = some ppk) (hpkk_eq : sd.pendingKyberPreKey = some pkk)
    (hpPpkDst : padPpkDst.length = 4) (hpadOpt : padOpt.length = 4) (hpKybDst : padKybDst.length = 4) :
    (ptsToU64 dstPtr .full (BitVec.ofNat 64 sd.localIdentityPublic.length) ∗
      ptsToU64 (dstPtr + 0x08#64) .full o1 ∗
      ptsToU64 (dstPtr + 0x10#64) .full (BitVec.ofNat 64 sd.localIdentityPublic.length) ∗
      ptsToU64 (dstPtr + 0x18#64) .full (BitVec.ofNat 64 sd.remoteIdentityPublic.length) ∗
      ptsToU64 (dstPtr + 0x20#64) .full o2 ∗
      ptsToU64 (dstPtr + 0x28#64) .full (BitVec.ofNat 64 sd.remoteIdentityPublic.length) ∗
      ptsToU64 (dstPtr + 0x30#64) .full (BitVec.ofNat 64 sd.rootKey.length) ∗
      ptsToU64 (dstPtr + 0x38#64) .full o3 ∗
      ptsToU64 (dstPtr + 0x40#64) .full (BitVec.ofNat 64 sd.rootKey.length) ∗
      ptsToU64 (dstPtr + 0x48#64) .full 1#64 ∗ ptsToU64 (dstPtr + 0x50#64) .full rcOut ∗
      ptsToU64 (dstPtr + 0x58#64) .full 1#64 ∗
      ptsToU64 (dstPtr + 0x60#64) .full (BitVec.ofNat 64 sd.aliceBaseKey.length) ∗
      ptsToU64 (dstPtr + 0x68#64) .full oAlice ∗
      ptsToU64 (dstPtr + 0x70#64) .full (BitVec.ofNat 64 sd.aliceBaseKey.length) ∗
      ptsToU64 (dstPtr + 0x78#64) .full (BitVec.ofNat 64 sd.pqRatchetState.length) ∗
      ptsToU64 (dstPtr + 0x80#64) .full oPq ∗
      ptsToU64 (dstPtr + 0x88#64) .full (BitVec.ofNat 64 sd.pqRatchetState.length) ∗
      ptsToU64 (dstPtr + 0x90#64) .full scW0 ∗ Words96At (dstPtr + 0x98#64) scTail96 ∗
      ptsToU64 (dstPtr + 0xf8#64) .full (BitVec.ofNat 64 ppk.baseKey.length) ∗
      ptsToU64 (dstPtr + 0x100#64) .full oPpk ∗
      ptsToU64 (dstPtr + 0x108#64) .full (BitVec.ofNat 64 ppk.baseKey.length) ∗
      ptsToU32 (dstPtr + 0x110#64) .full (ppkIdTag ppk.preKeyId) ∗
      ptsToU32 (dstPtr + 0x114#64) .full (ppkIdVal ppk.preKeyId padOpt) ∗
      ptsToU64 (dstPtr + 0x118#64) .full ppk.timestamp ∗
      ptsToU32 (dstPtr + 0x120#64) .full ppk.signedPreKeyId ∗
      ptsTo (dstPtr + 0x124#64) .full padPpkDst ∗
      ptsToU64 (dstPtr + 0x128#64) .full (BitVec.ofNat 64 pkk.ciphertext.length) ∗
      ptsToU64 (dstPtr + 0x130#64) .full oKyb ∗
      ptsToU64 (dstPtr + 0x138#64) .full (BitVec.ofNat 64 pkk.ciphertext.length) ∗
      ptsToU32 (dstPtr + 0x140#64) .full pkk.preKeyId ∗
      ptsTo (dstPtr + 0x144#64) .full padKybDst ∗
      ptsToU32 (dstPtr + 0x148#64) .full sd.sessionVersion ∗
      ptsToU32 (dstPtr + 0x14c#64) .full sd.previousCounter ∗
      ptsToU64 (dstPtr + 0x150#64) .full (regIdsWord sd) ∗
      ClonedVecParts block o1 sd.localIdentityPublic ∗
      ClonedVecParts block o2 sd.remoteIdentityPublic ∗
      ClonedVecParts block o3 sd.rootKey ∗
      ClonedVecParts block oAlice sd.aliceBaseKey ∗
      ClonedVecParts block oPq sd.pqRatchetState ∗
      ClonedVecParts block oPpk ppk.baseKey ∗
      ClonedVecParts block oKyb pkk.ciphertext ∗
      ((ptsToU64 (dstPtr + 0x90#64) .full scW0 ∗ Words96At (dstPtr + 0x98#64) scTail96) -∗
        OptProtoChainOwn block (dstPtr + 0x90#64) .full sd.senderChain) ∗
      ((ptsToU64 (dstPtr + 0x48#64) .full 1#64 ∗ ptsToU64 (dstPtr + 0x50#64) .full rcOut ∗
        ptsToU64 (dstPtr + 0x58#64) .full 1#64) -∗
        VecProtoChainOwn block (dstPtr + 0x48#64) .full sd.receiverChains)) ⊢
    SessionStructureOwn block dstPtr .full sd := by
  unfold SessionStructureOwn
  rw [pure_eq_emp hbnd, emp_sepConj, ← ptsToU32_regIds_eq (dstPtr + 0x150#64) sd, hppk_eq, hpkk_eq]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hv1 := pack_clonedVecParts (block := block) (hdrPtr := dstPtr) (outBuf := o1) (bs := sd.localIdentityPublic) (by bv_omega)
  have hv2 := pack_clonedVecParts (block := block) (hdrPtr := dstPtr + 0x18#64) (outBuf := o2) (bs := sd.remoteIdentityPublic) (by bv_omega)
  have hv3 := pack_clonedVecParts (block := block) (hdrPtr := dstPtr + 0x30#64) (outBuf := o3) (bs := sd.rootKey) (by bv_omega)
  have hv4 := pack_clonedVecParts (block := block) (hdrPtr := dstPtr + 0x60#64) (outBuf := oAlice) (bs := sd.aliceBaseKey) (by bv_omega)
  have hv5 := pack_clonedVecParts (block := block) (hdrPtr := dstPtr + 0x78#64) (outBuf := oPq) (bs := sd.pqRatchetState) (by bv_omega)
  have hvP := pack_clonedVecParts (block := block) (hdrPtr := dstPtr + 0xf8#64) (outBuf := oPpk) (bs := ppk.baseKey) (by bv_omega)
  have hvK := pack_clonedVecParts (block := block) (hdrPtr := dstPtr + 0x128#64) (outBuf := oKyb) (bs := pkk.ciphertext) (by bv_omega)
  have hpkP := optPpk_some_pack block (dstPtr + 0xf8#64) ppk (by bv_omega) hpPpkDst hpadOpt
  have hpkK := optKyber_some_pack block (dstPtr + 0x128#64) pkk (by bv_omega) hpKybDst
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hv1 hv2 hv3 hv4 hv5 hvP hvK hpkP hpkK
  sep_rw [hv1]; sep_rw [hv2]; sep_rw [hv3]; sep_rw [hv4]; sep_rw [hv5]
  sep_rw [hvP]; sep_rw [hvK]; sep_rw [hpkP]; sep_rw [hpkK]
  sep_rw [sepImp_mp_swap (ptsToU64 (dstPtr + 144#64) .full scW0 ∗ Words96At (dstPtr + 152#64) scTail96)
    (OptProtoChainOwn block (dstPtr + 144#64) .full sd.senderChain)]
  sep_rw [sepImp_mp_swap (ptsToU64 (dstPtr + 72#64) .full 1#64 ∗
      ptsToU64 (dstPtr + 80#64) .full rcOut ∗ ptsToU64 (dstPtr + 88#64) .full 1#64)
    (VecProtoChainOwn block (dstPtr + 72#64) .full sd.receiverChains)]
  sep_perm

theorem dec_repack_ss (block : BitVec 64 → Nat → SepProp) (spF : BitVec 64)
    (sd : ProtoSessionData) (hss_bnd : (spF + 0x158#64).toNat + 344 ≤ 2 ^ 64) :
    (RustVecU8Own block (spF + 344#64) .full sd.localIdentityPublic ∗
      RustVecU8Own block (spF + 368#64) .full sd.remoteIdentityPublic ∗
      RustVecU8Own block (spF + 392#64) .full sd.rootKey ∗
      VecProtoChainOwn block (spF + 416#64) .full sd.receiverChains ∗
      RustVecU8Own block (spF + 440#64) .full sd.aliceBaseKey ∗
      RustVecU8Own block (spF + 464#64) .full sd.pqRatchetState ∗
      OptProtoChainOwn block (spF + 488#64) .full sd.senderChain ∗
      OptPendingPreKeyOwn block (spF + 592#64) .full sd.pendingPreKey ∗
      OptPendingKyberOwn block (spF + 640#64) .full sd.pendingKyberPreKey ∗
      ptsToU32 (spF + 672#64) .full sd.sessionVersion ∗
      ptsToU32 (spF + 676#64) .full sd.previousCounter ∗
      ptsToU32 (spF + 680#64) .full sd.remoteRegistrationId ∗
      ptsToU32 (spF + 684#64) .full sd.localRegistrationId) ⊢
    SessionStructureOwn block (spF + 0x158#64) .full sd := by
  unfold SessionStructureOwn; rw [pure_eq_emp hss_bnd, emp_sepConj]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm

theorem dec_rik_split_128 (p : BitVec 64) (remoteIk : IdentityKey) :
    ptsTo p .full remoteIk.publicKey.bytes.val =
      (ptsToU128 p .full (word128OfBytesLE remoteIk.publicKey.bytes.val 0) ∗
        ptsToU128 (p + 16#64) .full (word128OfBytesLE (remoteIk.publicKey.bytes.val.drop 16) 0)) := by
  rw [LibsignalBinary.Proofs.Cli.RatchetEncrypt1.split_ptsTo_word128 p (n := 16) remoteIk.publicKey.bytes.property,
      LibsignalBinary.Proofs.Cli.RatchetEncrypt1.split_ptsTo_word128 (p + 16#64) (n := 0)
        (by simp [remoteIk.publicKey.bytes.property]),
      show List.drop 16 (List.drop 16 remoteIk.publicKey.bytes.val) = [] by
        simp [remoteIk.publicKey.bytes.property],
      AtomSep.ptsTo_nil, AtomSep.sepConj_emp]

theorem dec_rik_pack_128 (p : BitVec 64) (remoteIk : IdentityKey) (hp32 : p.toNat + 32 ≤ 2 ^ 64) :
    (ptsToU128 p .full (word128OfBytesLE remoteIk.publicKey.bytes.val 0) ∗
      ptsToU128 (p + 16#64) .full (word128OfBytesLE (remoteIk.publicKey.bytes.val.drop 16) 0)) ⊢
    IdentityKeyAt p .full remoteIk := by
  dsimp only [IdentityKeyAt, PublicKeyAt, List.Vector.toList]
  rw [pure_eq_emp hp32, emp_sepConj, dec_rik_split_128 p remoteIk]; exact Entails.rfl

theorem dec_pt24_pack (p : BitVec 64) {bsPt24 : List (BitVec 8)} (hbsPt24 : bsPt24.length = 24) :
    (ptsToU32 p .full (word32OfBytesLE bsPt24 0) ∗
      ptsToU128 (p + 4#64) .full (word128OfBytesLE (bsPt24.drop 4) 0) ∗
      ptsToU32 (p + 20#64) .full (word32OfBytesLE (bsPt24.drop 20) 0)) ⊢
    ptsTo p .full bsPt24 := by
  rw [(split_ptsTo_24_u32_u128_u32 p hbsPt24).symm]; exact Entails.rfl

theorem dec_forget_stage2_spills {onExit : ProcessOutcome → Prop} {pc spF : BitVec 64}
    {P Frame : SepProp} {post : BitVec 64 → SepProp}
    {w08 w10 w20 w30 w38 w40 w48 w60 w80 wa8 wb0 : BitVec 64}
    {bs1c : List (BitVec 8)} {bs28 : List (BitVec 8)} {bs54 : List (BitVec 8)} {scTail96 : List (BitVec 8)}
    (h1c : bs1c.length = 4) (h28 : bs28.length = 8) (h54 : bs54.length = 4) (hsc96 : scTail96.length = 96)
    (hpre : P ⊢
      ptsToU64 (spF + 0x08#64) .full w08 ∗ ptsToU64 (spF + 0x10#64) .full w10 ∗
      ptsToUninit (spF + 0x18#64) 4 ∗ ptsTo (spF + 0x1c#64) .full bs1c ∗
      ptsToU64 (spF + 0x20#64) .full w20 ∗ ptsTo (spF + 0x28#64) .full bs28 ∗
      ptsToU64 (spF + 0x30#64) .full w30 ∗ ptsToU64 (spF + 0x38#64) .full w38 ∗
      ptsToU64 (spF + 0x40#64) .full w40 ∗ ptsToU64 (spF + 0x48#64) .full w48 ∗
      ptsToUninit (spF + 0x50#64) 4 ∗ ptsTo (spF + 0x54#64) .full bs54 ∗
      ptsToU64 (spF + 0x60#64) .full w60 ∗ ptsToU64 (spF + 0x80#64) .full w80 ∗
      ptsToU64 (spF + 0xa8#64) .full wa8 ∗ ptsToU64 (spF + 0xb0#64) .full wb0 ∗
      Words96At (spF + 0xb60#64) scTail96 ∗ Frame)
    (hk : Reaches onExit pc
      (ptsToUninit (spF + 0x08#64) 0x50 ∗ ptsToUninit (spF + 0x60#64) 8 ∗
        ptsToUninit (spF + 0x80#64) 8 ∗ ptsToUninit (spF + 0xa8#64) 16 ∗
        ptsToUninit (spF + 0xb60#64) 96 ∗ Frame) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hpre ?_
  refine reaches_forget_u64 (spF + 0x08#64) _ (by sep_frame; exact Entails.rfl)
    (reaches_forget_u64 (spF + 0x10#64) _ (by sep_frame; exact Entails.rfl)
      (reaches_forget_ptsTo_len (spF + 0x1c#64) 4 h1c (by sep_frame; exact Entails.rfl)
        (reaches_forget_u64 (spF + 0x20#64) _ (by sep_frame; exact Entails.rfl)
          (reaches_forget_ptsTo_len (spF + 0x28#64) 8 h28 (by sep_frame; exact Entails.rfl)
            (reaches_forget_u64 (spF + 0x30#64) _ (by sep_frame; exact Entails.rfl)
              (reaches_forget_u64 (spF + 0x38#64) _ (by sep_frame; exact Entails.rfl)
                (reaches_forget_u64 (spF + 0x40#64) _ (by sep_frame; exact Entails.rfl)
                  (reaches_forget_u64 (spF + 0x48#64) _ (by sep_frame; exact Entails.rfl)
                    (reaches_forget_ptsTo_len (spF + 0x54#64) 4 h54 (by sep_frame; exact Entails.rfl)
                      (reaches_forget_u64 (spF + 0x60#64) _ (by sep_frame; exact Entails.rfl)
                        (reaches_forget_u64 (spF + 0x80#64) _ (by sep_frame; exact Entails.rfl)
                          (reaches_forget_u64 (spF + 0xa8#64) _ (by sep_frame; exact Entails.rfl)
                            (reaches_forget_u64 (spF + 0xb0#64) _ (by sep_frame; exact Entails.rfl)
                              (reaches_forget_ptsTo_len (spF + 0xb60#64) 96 hsc96
                                (by rw [ptsTo_eq_words96 (spF + 0xb60#64) hsc96]
                                    dsimp only [Words96At, ptsToU128]
                                    simp only [BitVec.add_assoc, BitVec.reduceAdd]
                                    sep_frame; exact Entails.rfl) ?_))))))))))))))
  merge_seg (spF + 0x08#64) [8, 8, 4, 4, 8, 8, 8, 8, 8, 8, 4, 4]
  merge_seg (spF + 0xa8#64) [8, 8]
  exact Reaches.mono_pre (by sep_perm) hk

theorem dec_rik_forget_320 {onExit : ProcessOutcome → Prop} {pc spF : BitVec 64}
    {P Frame : SepProp} {post : BitVec 64 → SepProp}
    {bsPt24 tail16 pad22 : List (BitVec 8)} {remoteIk : IdentityKey}
    (htail16 : tail16.length = 16) (hpad22 : pad22.length = 22)
    (hpre : P ⊢
      ptsToUninit (spF + 0x320#64) 0x190 ∗
      ptsTo (spF + 0x4b0#64) .full (leBytes128 (word128OfBytesLE (bsPt24.drop 4) 0)) ∗
      ptsTo (spF + 0x4c0#64) .full (leBytes32 (word32OfBytesLE (bsPt24.drop 20) 0)) ∗
      ptsToUninit (spF + 0x4c4#64) 12 ∗
      ptsToU64 (spF + 0x4d0#64) .full resultOkNeg2Word ∗
      ptsTo (spF + 0x4d8#64) .full (leBytes32 (word32OfBytesLE bsPt24 0)) ∗
      ptsTo (spF + 0x4dc#64) .full (leBytes128 (word128OfBytesLE (bsPt24.drop 4) 0)) ∗
      ptsTo (spF + 0x4ec#64) .full (leBytes32 (word32OfBytesLE (bsPt24.drop 20) 0)) ∗
      ptsTo (spF + 0x4f0#64) .full tail16 ∗
      ptsToUninit (spF + 0x500#64) 0x110 ∗
      ptsToU8 (spF + 0x610#64) .full 0#8 ∗ ptsToU8 (spF + 0x611#64) .full 1#8 ∗
      ptsTo (spF + 0x612#64) .full (leBytes128 (word128OfBytesLE remoteIk.publicKey.bytes.val 0)) ∗
      ptsTo (spF + 0x622#64) .full (leBytes128 (word128OfBytesLE (remoteIk.publicKey.bytes.val.drop 16) 0)) ∗
      ptsTo (spF + 0x632#64) .full pad22 ∗
      ptsToUninit (spF + 0x648#64) 0x678 ∗
      ptsTo (spF + 0xcc0#64) .full (leBytes128 (word128OfBytesLE remoteIk.publicKey.bytes.val 0)) ∗
      ptsTo (spF + 0xcd0#64) .full (leBytes128 (word128OfBytesLE (remoteIk.publicKey.bytes.val.drop 16) 0)) ∗
      ptsToUninit (spF + 0xce0#64) 0x1c0 ∗ Frame)
    (hk : Reaches onExit pc (ptsToUninit (spF + 0x320#64) 0xb80 ∗ Frame) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hpre ?_
  refine reaches_forget_u64 (spF + 0x4d0#64) resultOkNeg2Word (by sep_frame; exact Entails.rfl)
    (reaches_forget_ptsTo_len (spF + 0x4d8#64) 4 rfl (by sep_frame; exact Entails.rfl)
      (reaches_forget_ptsTo_len (spF + 0x4dc#64) 16 rfl (by sep_frame; exact Entails.rfl)
        (reaches_forget_ptsTo_len (spF + 0x4ec#64) 4 rfl (by sep_frame; exact Entails.rfl)
          (reaches_forget_ptsTo_len (spF + 0x4f0#64) 16 htail16 (by sep_frame; exact Entails.rfl)
            (reaches_forget_ptsTo_len (spF + 0x4b0#64) 16 rfl (by sep_frame; exact Entails.rfl)
              (reaches_forget_ptsTo_len (spF + 0x4c0#64) 4 rfl (by sep_frame; exact Entails.rfl)
                (reaches_forget_u8 (spF + 0x610#64) 0#8 (by sep_frame; exact Entails.rfl)
                  (reaches_forget_u8 (spF + 0x611#64) 1#8 (by sep_frame; exact Entails.rfl)
                    (reaches_forget_ptsTo_len (spF + 0x612#64) 16 rfl (by sep_frame; exact Entails.rfl)
                      (reaches_forget_ptsTo_len (spF + 0x622#64) 16 rfl (by sep_frame; exact Entails.rfl)
                        (reaches_forget_ptsTo_len (spF + 0x632#64) 22 hpad22 (by sep_frame; exact Entails.rfl)
                          (reaches_forget_ptsTo_len (spF + 0xcc0#64) 16 rfl (by sep_frame; exact Entails.rfl)
                            (reaches_forget_ptsTo_len (spF + 0xcd0#64) 16 rfl (by sep_frame; exact Entails.rfl) ?_)))))))))))))
  merge_seg (spF + 0x320#64) [0x190, 16, 4, 12, 8, 4, 16, 4, 16, 0x110, 1, 1, 16, 16, 22, 0x678, 16, 16, 0x1c0]
  exact Reaches.mono_pre (by sep_perm) hk

/-! ## 3. Prologue & `load_session` (`+0x0000 → +0x0200`) -/

section Stages
attribute [local irreducible] DecHighUninit RustVecU8Own SessionStructureOwn OptSessionStructureOwn
  SignalMessageOwn ProtocolAddressOwn CliAddressOwn CliAddressRef DirOwn CoinsState
  CliHwStorageInv PollReadyVecResultOwn DecSignalPost VecProtoChainOwn OptProtoChainOwn
  OptPendingPreKeyOwn OptPendingKyberOwn ClonedVecParts

private theorem dec_happy_prologue_0000 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    {baseAddr : BitVec 64} {offT offS : Nat}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortPre : SepProp}
    (hdeps : DecHappyCoreDeps onExit pl ctx m baseAddr offT offS)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    {rb0 : MachineRegs} {rem physAvail slotsAvail : Nat}
    {sretPtr smPtr remotePtr localPtr sessPtr idPtr : BitVec 64}
    {dqR dqFs : Dfrac} {entries : FsPath → Option FsEntry}
    {rName : List (BitVec 8)} {rDev : BitVec 8} {chSess : DirChanges}
    {Frame : SepProp} {post : BitVec 64 → SepProp}
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3856 ≤ rb0.sp.toNat)
    (hrem : max (32 + m.mallocStackNeed) sops.pollStack ≤ rem) (hrName_le : rName.length ≤ 8180)
    (hdvr_sess : DirValidRead entries sessionsDirBytes chSess (addressTextBytes rName rDev))
    (hdeser_sess : ∀ bs, dirGetOpt entries sessionsDirBytes chSess (addressTextBytes rName rDev) = some bs →
      bs ≠ [] → sops.sessDeserBounded bs)
    (hpa : mallocPhysCost 24 + sops.sessPollPhys ≤ physAvail)
    (hsa : mallocSlotsCost 24 + sops.sessPollSlots ≤ slotsAvail)
    (hk : ∀ (futPtr : BitVec 64) (rOut : MachineRegs) (paL saL : Nat),
      physAvail - mallocPhysCost 24 - sops.sessPollPhys ≤ paL →
      slotsAvail - mallocSlotsCost 24 - sops.sessPollSlots ≤ saL →
      rOut.sp = rb0.sp - 3856#64 → rOut.x19 = (rb0.sp - 3856#64) + 0x610#64 →
      rOut.x27 = sretPtr → SimdV10To15Eq rb0 rOut →
      let spF := rb0.sp - 3856#64
      Reaches onExit (baseAddr + 0x0090#64)
        (ctx ∗ regsOwn rOut ∗ StackBelow spF rem ∗ ptsToUninit spF 0xc0 ∗
          DecArgSlots spF pl smPtr remotePtr localPtr sessPtr idPtr ∗
          ptsToUninit (spF + 0x140#64) 0x1b0 ∗
          ptsToU64 (spF + 0x2f0#64) .full futPtr ∗
          ptsToU64 (spF + 0x2f8#64) .full (pl.atomAddr loadSessionFutVtAtom.id) ∗
          DecWakerCtx spF pl ∗ ptsToUninit (spF + 0x318#64) 8 ∗ ptsToUninit (spF + 0x320#64) 0x2f0 ∗
          LoadSessionPollResultOwn m.Block (spF + 0x610#64)
            (evalLoadSession sops.sessDec entries chSess rName rDev) ∗
          DecHighUninit spF ∗ DecSavedRegs (spF + 0xea0#64) rb0 ∗
          BoxedFuture24AddrOwn m.Block futPtr sessPtr remotePtr 1#8 ∗
          DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
          CliAddressRef m.Block remotePtr dqR rName rDev ∗
          (CliAddressRef m.Block remotePtr dqR rName rDev -∗ CliAddressOwn m.Block remotePtr dqR rName rDev) ∗
          openatCap ∗ fsEntries dqFs entries ∗ m.Heap paL saL ∗ Frame) post) :
    Reaches onExit baseAddr
      (ctx ∗ regsOwn { rb0 with
          x0 := smPtr, x1 := remotePtr, x2 := localPtr, x3 := sessPtr,
          x4 := pl.atomAddr sessionStoreVtAtom.id, x5 := idPtr,
          x6 := pl.atomAddr identityStoreVtAtom.id, x8 := sretPtr } ∗
        StackBelow rb0.sp (3856 + rem) ∗ CliAddressOwn m.Block remotePtr dqR rName rDev ∗
        DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
        openatCap ∗ fsEntries dqFs entries ∗ m.Heap physAvail slotsAvail ∗ Frame) post := by
  let spF := rb0.sp - 3856#64
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have _ := hrem
  sym_stack_alloc 3856
  refine reaches_apply_sub (Entails.of_eq (dec_stack_init_split rb0 spF rfl))
    (by dsimp only [spF]; sep_frame; exact Entails.rfl) ?_
  (apply reaches_clean_ctx ctx; (case h => infer_instance); (case hdup => sep_cancel))
  refine reaches_pers_extract (vt_slot_load_session_n hdeps.vt_stores) ?_; sym_open_inv as ⟨_⟩
  rw [show baseAddr = baseAddr + 0#64 from (BitVec.add_zero _).symm]
  refine reaches_with_place_n decBlk0000Atom baseAddr 0x0000 0x0000 hdeps.no_veneers hdeps.blk0000
    rfl fun hsub _ => ?_
  have _ := hsub; sym_steps 9
  rw [show (rb0.sp - 0x70#64) - 0xea0#64 = spF by dsimp only [spF]; bv_omega,
      show (rb0.sp - 0x70#64) + 0x10#64 = spF + 0xeb0#64 by dsimp only [spF]; bv_omega]
  sym_steps 18; sym_step; sym_bind_regs rCallL
  (apply reaches_clean_ctx ctx; (case h => infer_instance); (case hdup => sep_cancel))
  rw [placeAtomAt_ne pl decBlk0000Atom.id lanon_0e93aae8a0e82aa84a1b3de7af9ca450_8AtomId _ (by decide),
      show (spF + 0xeb0#64) - 0x21#64 = spF + 0xe8f#64 by bv_omega,
      show rb0.sp - 0x70#64 = spF + 0xea0#64 by dsimp only [spF]; bv_omega]
  refine reaches_forget_u64 spF 0#64 (by sep_frame; exact Entails.rfl)
    (reaches_forget_u8 (spF + 0x2e8#64) 0#8 (by sep_frame; exact Entails.rfl) ?_)
  merge_seg spF [8, 0xb8]
  merge_seg (spF + 0x140#64) [0x1a8, 1, 7]
  refine reaches_blr_call (rb := rCallL) (cap := rem)
    (nextPc := baseAddr + 0x0074#64)
    (hs.load_session_ok sessPtr remotePtr physAvail slotsAvail) hspF_al
    (by dsimp only [rCallL]; rw [placeAtomAt_self])
    (by dsimp only [loadSessionSpec, boxed24AddrTraitSpec]; omega)
    (by dsimp only [loadSessionSpec, boxed24AddrTraitSpec]
        rw [show rCallL.sp = spF from rfl, pure_eq_emp ⟨rfl, rfl, by omega, by omega⟩, emp_sepConj]
        sep_frame; exact Entails.rfl)
    fun rRetL1 hcsL1 => ?_
  rw [show rCallL.sp = spF from rfl]; dsimp only [loadSessionSpec, boxed24AddrTraitSpec]
  sym_open_inv as ⟨hvtL⟩
  refine reaches_pers_extract hs.vt_load_session ?_; dsimp only [DynFutureVtableLoaded]
  sym_open_inv as ⟨_⟩
  refine reaches_with_place_n decBlk0000Atom baseAddr 0x0000 0x0074 hdeps.no_veneers hdeps.blk0000
    rfl fun hsub2 _ => ?_
  have _ := hsub2; have l1_sp := hcsL1.sp_eq; have l1_27 := hcsL1.x27_eq
  have hrL1 : rRetL1 = { rRetL1 with sp := spF, x1 := pl.atomAddr loadSessionFutVtAtom.id } := by
    cases rRetL1; dsimp only [rCallL] at l1_sp hvtL ⊢; rw [l1_sp, hvtL]
  rw [hrL1]; sym_steps 6; sym_step; sym_bind_regs rPollL
  (apply reaches_clean_ctx ctx; (case h => infer_instance); (case hdup => sep_cancel))
  sep_rw [cliAddressOwn_as_ref m.Block remotePtr dqR rName rDev]
  have hs610_al : (spF + 0x610#64).toNat % 8 = 0 := by dsimp only [spF]; bv_omega
  have hs610_368 : (spF + 0x610#64).toNat + 368 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  refine reaches_blr_call (rb := rPollL) (cap := rem)
    (nextPc := baseAddr + 0x0090#64)
    (hs.poll_load_session_ok (spF + 0x610#64) rRetL1.x0 sessPtr remotePtr .full dqR dqFs
      entries chSess rName rDev (physAvail - mallocPhysCost 24) (slotsAvail - mallocSlotsCost 24))
    hspF_al (by dsimp only [rPollL]; rw [placeAtomAt_self])
    (by dsimp only [loadSessionPollSpec]; omega)
    (by dsimp only [loadSessionPollSpec]
        rw [show rPollL.sp = spF from rfl,
            pure_eq_emp ⟨rfl, rfl, hs610_al, hs610_368, hrName_le, hdvr_sess, hdeser_sess, by omega, by omega⟩,
            emp_sepConj]
        sep_frame; exact Entails.rfl)
    fun rRetL2 hcsL2 => ?_
  rw [show rPollL.sp = spF from rfl]; dsimp only [loadSessionPollSpec]
  sym_open_inv as ⟨paL, saL, hpaL, hsaL⟩
  have l2_sp := hcsL2.sp_eq; have l2_19 := hcsL2.x19_eq; have l2_27 := hcsL2.x27_eq
  dsimp only [rPollL, rCallL] at l1_27 l2_sp l2_19 l2_27
  have hs_l2 := simdV10To15Eq_step (simdV10To15Eq_upd (simdV10To15Eq_step (simdV10To15Eq_upd
    (simdV10To15Eq_refl rb0)) hcsL1)) hcsL2
  exact Reaches.mono_pre
    (by dsimp only [DecSavedRegs, DecArgSlots, DecWakerCtx, ptsToU64, spF]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm)
    (hk rRetL1.x0 rRetL2 paL saL hpaL hsaL l2_sp l2_19 (l2_27.trans l1_27) hs_l2)

private theorem dec_happy_load_copy_drop_0090 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    {baseAddr : BitVec 64} {offT offS : Nat}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortPre : SepProp}
    (hdeps : DecHappyCoreDeps onExit pl ctx m baseAddr offT offS)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    {rb0 rb : MachineRegs} {spF futPtr sessPtr remotePtr sretPtr w610 w618 : BitVec 64}
    {w620 : BitVec 32} {rem pa sa : Nat} {mid36 tail312 : List (BitVec 8)}
    {Frame : SepProp} {post : BitVec 64 → SepProp}
    (hsp_al : spF.toNat % 16 = 0) (hf_bnd : spF.toNat + 3856 ≤ 2 ^ 64)
    (hrem : 32 + m.freeStackNeed ≤ rem) (hne3 : w610 ≠ (-3#64 : BitVec 64))
    (hmid : mid36.length = 36) (htl : tail312.length = 312)
    (hsp : rb.sp = spF) (hx19 : rb.x19 = spF + 0x610#64) (hx27 : rb.x27 = sretPtr)
    (hsimd : SimdV10To15Eq rb0 rb)
    (hk : ∀ rOut : MachineRegs, rOut.sp = spF → rOut.x20 = w610 →
      rOut.x21 = w620.zeroExtend 64 → rOut.x23 = spF + 0x610#64 → rOut.x25 = w618 →
      rOut.x27 = sretPtr → SimdV10To15Eq rb0 rOut →
      Reaches onExit (baseAddr + 0x013c#64)
        (ctx ∗ regsOwn rOut ∗ StackBelow spF rem ∗ ptsToUninit (spF + 0x2f0#64) 16 ∗
          ptsToUninit (spF + 0x320#64) 0x28 ∗ ptsTo (spF + 0x348#64) .full tail312 ∗
          Words36At (spF + 0x480#64) mid36 ∗ ptsToUninit (spF + 0x4a4#64) 0x16c ∗
          ptsToUninit (spF + 0x610#64) 368 ∗ m.Heap pa sa ∗ Frame) post) :
    Reaches onExit (baseAddr + 0x0090#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗
        ptsToU64 (spF + 0x2f0#64) .full futPtr ∗
        ptsToU64 (spF + 0x2f8#64) .full (pl.atomAddr loadSessionFutVtAtom.id) ∗
        ptsToUninit (spF + 0x320#64) 0x2f0 ∗
        ptsToU64 (spF + 0x610#64) .full w610 ∗ ptsToU64 (spF + 0x618#64) .full w618 ∗
        ptsToU32 (spF + 0x620#64) .full w620 ∗ Words36At (spF + 0x624#64) mid36 ∗
        ptsTo (spF + 0x648#64) .full tail312 ∗
        BoxedFuture24AddrOwn m.Block futPtr sessPtr remotePtr 1#8 ∗ m.Heap pa sa ∗ Frame) post := by
  have _ := hf_bnd; have _ := hrem
  refine reaches_pers_extract hs.vt_load_session ?_; dsimp only [DynFutureVtableLoaded]
  sym_open_inv as ⟨_⟩
  split_seg (spF + 0x320#64) [0x28, 312, 16, 16, 4, 0x16c]
  dsimp only [Words36At]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_with_place_n decBlk0000Atom baseAddr 0x0000 0x0090 hdeps.no_veneers hdeps.blk0000
    rfl fun hsub _ => ?_
  have _ := hsub
  have hr : rb = { rb with sp := spF, x19 := spF + 0x610#64, x27 := sretPtr } := by
    cases rb; dsimp only at hsp hx19 hx27 ⊢; rw [hsp, hx19, hx27]
  rw [hr]; sym_steps 2; sym_branch hbr3
  · exit_place baseAddr ctx 0x00dc#64
    refine reaches_with_place_n decBlk00dcAtom baseAddr 0x00dc 0x0000 hdeps.no_veneers hdeps.blk00dc
      rfl fun hsub1 hven1 => ?_
    have _ := hsub1; have _ := hven1 decBlk00dcAtom.id 0x30
    sym_steps 12
    have _ : spF + 0x348#64 ≠ 0#64 := by bv_omega
    have _ : spF + 0x648#64 ≠ 0#64 := by bv_omega
    have _ : (spF + 0x348#64).toNat + 312 ≤ (spF + 0x648#64).toNat := by bv_omega
    have _ := hsp_al
    sym_call (liftPlaceSymOk decBlk00dcAtom (baseAddr + 0x00dc#64) (hdeps.memcpy .full tail312))
    have hs1 := simdV10To15Eq_step (simdV10To15Eq_upd hsimd) ‹CalleeSavedPreserved _ _›
    sym_steps 3; exit_place baseAddr ctx 0x011c#64; sym_bind_regs rPreD
    refine opt_drop_at_n decBlk00dcAtom 0x00dc 0x40 0x011c 0x0128 rPreD rem hdeps.no_veneers
      hdeps.blk00dc (by rfl_kernel) rfl rfl hs.fut_drop_noop_ok hsp_al rfl
      (by rw [show rPreD.sp = spF from rfl]; sep_frame; exact Entails.rfl) fun rD hcsD => ?_
    rw [show rPreD.sp = spF from rfl]
    refine reaches_forget_boxed24 futPtr sessPtr remotePtr 1#8 (by sep_frame; exact Entails.rfl)
      fun hfut_ne => ?_
    have _ := hfut_ne
    refine reaches_with_place_n decBlk00dcAtom baseAddr 0x00dc 0x4c hdeps.no_veneers hdeps.blk00dc
      rfl fun hsub2 hven2 => ?_
    have _ := hsub2; have _ := hven2 decBlk00dcAtom.id 0x5c
    have hrD : rD = { rD with
        sp := spF, x19 := futPtr, x20 := w610, x21 := w620.zeroExtend 64,
        x22 := pl.atomAddr loadSessionFutVtAtom.id, x23 := spF + 0x610#64, x25 := w618,
        x27 := sretPtr } := by
      have p0 := hcsD.sp_eq; have p19 := hcsD.x19_eq; have p20 := hcsD.x20_eq
      have p21 := hcsD.x21_eq; have p22 := hcsD.x22_eq; have p23 := hcsD.x23_eq
      have p25 := hcsD.x25_eq; have p27 := hcsD.x27_eq
      cases rD; dsimp only [rPreD] at p0 p19 p20 p21 p22 p23 p25 p27 ⊢
      rw [p0, p19, p20, p21, p22, p23, p25, p27]
    rw [hrD]; sym_steps 1; sym_branch _hsz24; sym_steps 2
    sym_call (liftPlaceSymOk decBlk00dcAtom (baseAddr + 0x00dc#64)
      (dealloc_no_refund_in_rt_ctx m futPtr 24 pa sa hdeps.runtime hdeps.rt hdeps.m_ctx))
    have hs2 := simdV10To15Eq_step (simdV10To15Eq_upd (simdV10To15Eq_step hs1 hcsD))
      ‹CalleeSavedPreserved _ _›
    exit_place baseAddr ctx 0x013c#64; sym_bind_regs rOut
    (apply reaches_clean_ctx ctx; (case h => infer_instance); (case hdup => sep_cancel))
    refine reaches_forget_u64 (spF + 0x2f0#64) futPtr (by sep_frame; exact Entails.rfl)
      (reaches_forget_u64 (spF + 0x2f8#64) _ (by sep_frame; exact Entails.rfl)
        (reaches_forget_u64 (spF + 0x610#64) w610 (by sep_frame; exact Entails.rfl)
          (reaches_forget_u64 (spF + 0x618#64) w618 (by sep_frame; exact Entails.rfl)
            (reaches_forget_ptsTo_len (spF + 0x620#64) 4 (bs := leBytes32 w620) rfl
              (by dsimp only [ptsToU32]; sep_frame; exact Entails.rfl)
              (reaches_forget_words36 (spF + 0x624#64) (bs := mid36) hmid
                (by dsimp only [Words36At, ptsToU32, ptsToU128]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl)
                (reaches_forget_ptsTo_len (spF + 0x648#64) 312 htl (by sep_frame; exact Entails.rfl) ?_))))))
    merge_seg (spF + 0x2f0#64) [8, 8]
    merge_seg (spF + 0x610#64) [8, 8, 4, 36, 312]
    exact Reaches.mono_pre (by dsimp only [Words36At, ptsToU32, ptsToU128]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm)
      (hk rOut rfl rfl rfl rfl rfl rfl (simdV10To15Eq_upd hs2))
  · exfalso; apply hne3; have heq : w610 + 3#64 = 0#64 := bne_eq_false_iff_eq.mp hbr3; bv_omega

private theorem dec_happy_loaded_013c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (hdeps : DecryptHappyDeps onExit pl ctx m)
    {rb0 rb : MachineRegs} {spF : BitVec 64} {rem prevCap : Nat}
    {sretPtr smPtr remotePtr localPtr sessPtr idPtr prevBuf wOpt0 : BitVec 64}
    {dqSm : Dfrac} {sm : SignalMessage} {smAddrs : Option (List (BitVec 8))}
    {bs336 : List (BitVec 8)} {sd : ProtoSessionData}
    {Frame : SepProp} {post : BitVec 64 → SepProp}
    (hsp_al : spF.toNat % 16 = 0) (hf_bnd : spF.toNat + 3856 ≤ 2 ^ 64)
    (hrem : 16 ≤ rem) (hsm_ne : smPtr ≠ 0#64)
    (hpv_lt : prevCap < 2 ^ 63) (hpv_24 : 24 * prevCap < 2 ^ 63) (hpv_ne : prevBuf ≠ 0#64)
    (hpv_al : prevBuf.toNat % 8 = 0) (hpv_bnd : prevBuf.toNat + 24 * prevCap ≤ 2 ^ 64)
    (hl336 : bs336.length = 336) (hwOpt : IsVecCapWord wOpt0)
    (hsp : rb.sp = spF) (hx20 : rb.x20 = BitVec.ofNat 64 prevCap) (hx21 : rb.x21 = 0#64)
    (hx23 : rb.x23 = spF + 0x610#64) (hx25 : rb.x25 = prevBuf) (hx27 : rb.x27 = sretPtr)
    (hsimd : SimdV10To15Eq rb0 rb)
    (hk : ∀ rOut : MachineRegs,
      rOut.sp = spF → rOut.x23 = spF + 0x610#64 → SimdV10To15Eq rb0 rOut →
      Reaches onExit (pl.atomAddr decryptSignalAtom.id + 0x0200#64)
        (ctx ∗ regsOwn rOut ∗ StackBelow spF rem ∗
          DecSpillSlots spF sretPtr localPtr smPtr (sm.messageVersion.zeroExtend 32) ∗
          DecArgSlots spF pl smPtr remotePtr localPtr sessPtr idPtr ∗
          RustVecVecU8Own m.Block (spF + 0x140#64) .full [] ∗
          SessionStructureOwn m.Block (spF + 0x158#64) .full sd ∗
          ptsToUninit (spF + 0x2b0#64) 0x50 ∗ DecWakerCtx spF pl ∗ ptsToUninit (spF + 0x318#64) 8 ∗
          ptsToUninit (spF + 0x320#64) 0x2b0 ∗ DecClosureEnv spF smPtr remotePtr ∗
          DecSpeVecOwn m.Block spF false ∗ ptsToUninit (spF + 0x610#64) 0x890 ∗
          DecSavedRegs (spF + 0xea0#64) rb0 ∗ SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗ Frame) post) :
    let bs348 := leBytes32 0#32 ++ leBytes64 wOpt0 ++ bs336
    Reaches onExit (pl.atomAddr decryptSignalAtom.id + 0x013c#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗
        ptsToUninit spF 0xc0 ∗ DecArgSlots spF pl smPtr remotePtr localPtr sessPtr idPtr ∗
        ptsToUninit (spF + 0x140#64) 0x1c0 ∗ DecWakerCtx spF pl ∗ ptsToUninit (spF + 0x318#64) 8 ∗
        ptsToUninit (spF + 0x320#64) 0x28 ∗ ptsTo (spF + 0x348#64) .full (bs348.drop 36) ∗
        Words36At (spF + 0x480#64) (bs348.take 36) ∗ ptsToUninit (spF + 0x4a4#64) 0x16c ∗
        ptsToUninit (spF + 0x610#64) 0x890 ∗ DecSavedRegs (spF + 0xea0#64) rb0 ∗
        (if prevCap = 0 then emp else ptsToUninit prevBuf (24 * prevCap) ∗ m.Block prevBuf (24 * prevCap)) ∗
        ((ptsToU64 (spF + 0x158#64) .full wOpt0 ∗ ptsTo (spF + 0x160#64) .full bs336) -∗
          SessionStructureOwn m.Block (spF + 0x158#64) .full sd) ∗
        SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗ Frame) post := by
  intro bs348; have _ := hsp_al; have _ := hf_bnd; have _ := hrem; have _ := hsm_ne
  have hpv_ne123 := isVecCapWord_ne_neg123 (isVecCapWord_of_lt63 hpv_lt)
  have hwOpt_ne := (isVecCapWord_ne_neg123 hwOpt).2.2
  split_seg spF [0x58, 8, 0x18, 8, 0x18, 8, 4, 4, 0x18]
  split_seg (spF + 0x140#64) [16, 4, 16, 16, 4, 312, 0x50]
  split_seg (spF + 0x4a4#64) [0x12c, 8, 4, 1, 3, 8, 8, 8, 8, 8, 8]
  rw [decArgSlots_u64 spF pl smPtr remotePtr localPtr sessPtr idPtr]
  sep_rw [signalMessage_peek_ver m.Block smPtr dqSm sm smAddrs]; sym_open_inv as ⟨hsm_120⟩
  have _ : (smPtr + 0x70#64).toNat + 1 ≤ 2 ^ 64 := by bv_omega
  dsimp only [Words36At]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_with_decSub_n decWin0000Atom 0x0000 0x013c hdeps.no_veneers hdeps.code_dec
    decWin0000Atom_ok rfl fun hsub hven => ?_
  have _ := hsub; have _ := hven decWin0000Atom.id 0x1a4
  have hr : rb = { rb with
      sp := spF, x20 := BitVec.ofNat 64 prevCap, x21 := 0#64, x23 := spF + 0x610#64,
      x25 := prevBuf, x27 := sretPtr } := by
    cases rb; dsimp only at hsp hx20 hx21 hx23 hx25 hx27 ⊢; rw [hsp, hx20, hx21, hx23, hx25, hx27]
  rw [hr]; sym_steps 1; sym_branch hbr2
  · sym_steps 2; sym_branch hbr1
    · exfalso; exact hpv_ne123.2.2 (beq_iff_eq.mp hbr1)
    · sym_steps 13
      have _ : spF + 0x178#64 ≠ 0#64 := by bv_omega
      have _ : spF + 0x348#64 ≠ 0#64 := by bv_omega
      have _ : (spF + 0x178#64).toNat + 312 ≤ (spF + 0x348#64).toNat := by bv_omega
      have hl348 : bs348.length = 348 := by dsimp only [bs348]; simp [hl336]
      have _ : (bs348.drop 36).length = 312 := by simp [hl348]
      sym_call (liftDecSymOk decWin0000Atom 0x0000 (hdeps.memcpy .full (bs348.drop 36)))
      have hs1 := simdV10To15Eq_step (simdV10To15Eq_upd hsimd) ‹CalleeSavedPreserved _ _›
      refine reaches_apply_sub (Entails.of_eq (dec_loaded_pack_154 spF wOpt0 hl336))
        (by dsimp only [ptsToU32, ptsToU128]; simp only [sepConj_assoc]; sep_frame; exact Entails.rfl) ?_
      sym_steps 21; sym_branch hopt_none
      · exfalso; exact hwOpt_ne (beq_iff_eq.mp hopt_none)
      · exit_dec_sub pl ctx 0x0200#64; sym_bind_regs r0200
        sep_rw [sepImp_mp_swap (ptsToU8 (smPtr + 0x70#64) dqSm sm.messageVersion)
          (SignalMessageOwn m.Block smPtr dqSm sm smAddrs)]
        sep_rw [sepImp_mp_swap (ptsToU64 (spF + 0x158#64) .full wOpt0 ∗ ptsTo (spF + 0x160#64) .full bs336)
          (SessionStructureOwn m.Block (spF + 0x158#64) .full sd)]
        refine reaches_apply_sub (Entails.of_eq (decArgSlots_u64 spF pl smPtr remotePtr localPtr sessPtr idPtr).symm)
          (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl)
          (reaches_apply_sub (pack_empty_vecVec_from_parts m.Block (spF + 0x140#64) prevBuf prevCap
              (by bv_omega) hpv_lt hpv_24 hpv_ne hpv_al hpv_bnd)
            (by dsimp only [ptsToU32]; sep_frame; exact Entails.rfl)
            (reaches_forget_ptsTo_len (spF + 0x348#64) 312 (bs := bs348.drop 36) (by simp [hl348])
              (by sep_frame; exact Entails.rfl)
              (reaches_forget_words36 (spF + 0x480#64) (bs := bs348.take 36) (by simp [hl348])
                (by dsimp only [Words36At, ptsToU32, ptsToU128]; sep_frame; exact Entails.rfl) ?_)))
        merge_seg (spF + 0x320#64) [0x28, 312, 36, 0x12c]
        have htr8 : (BitVec.zeroExtend 64 (BitVec.truncate 32 2#64)).truncate 8 = 2#8 := rfl
        have htr8_64 : BitVec.zeroExtend 64 (BitVec.truncate 32 8#64) = 8#64 := rfl
        exact Reaches.mono_pre
          (by dsimp only [DecSpillSlots, DecClosureEnv, DecSpeVecOwn, ptsToU8, ptsToU32, ptsToU64]
              rw [htr8, htr8_64]; sep_perm)
          (hk r0200 rfl rfl (simdV10To15Eq_upd hs1))
  · exfalso; apply hpv_ne123.2.1
    have heq : BitVec.ofNat 64 prevCap + 2#64 = 0#64 := bne_eq_false_iff_eq.mp hbr2
    dsimp only [resultOkNeg2Word]; bv_omega

/-! ## 4. Single-Path Zero-Loop `SessionStructure::clone` (`+0x0200 → +0x0690`) -/

private theorem dec_happy_clone_stage1a {PoolHeap : Nat → Nat → SepProp}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (hpool : RatchetSmallPoolFor PoolHeap onExit pl ctx m)
    (hdeps : DecryptHappyDeps onExit pl ctx m)
    (rb0 rb : MachineRegs) (spF : BitVec 64) (rem pa sa : Nat) (sd : ProtoSessionData)
    (Frame : SepProp) (post : BitVec 64 → SepProp)
    (hsp_al : spF.toNat % 16 = 0) (hstk : 208 + m.mallocStackNeed ≤ rem)
    (h1ne : sd.localIdentityPublic.length ≠ 0) (h2ne : sd.remoteIdentityPublic.length ≠ 0)
    (h3ne : sd.rootKey.length ≠ 0)
    (hm1 : sd.localIdentityPublic.length ≤ MAX_MALLOC_REQ)
    (hm2 : sd.remoteIdentityPublic.length ≤ MAX_MALLOC_REQ)
    (hm3 : sd.rootKey.length ≤ MAX_MALLOC_REQ)
    (hpa : stage1aPhys sd ≤ pa) (hsa : stage1aSlots sd ≤ sa)
    (hsp : rb.sp = spF) (hx23 : rb.x23 = spF + 0x610#64) (hsimd : SimdV10To15Eq rb0 rb)
    (hk : ∀ (rb3 : MachineRegs) (o1 o2 o3 : BitVec 64),
      rb3.sp = spF → rb3.x23 = spF + 0x610#64 → rb3.x24 = sd.sessionVersion.zeroExtend 64 →
      rb3.x25 = BitVec.ofNat 64 sd.localIdentityPublic.length → rb3.x20 = o1 →
      rb3.x21 = BitVec.ofNat 64 sd.remoteIdentityPublic.length → rb3.x22 = o2 →
      rb3.x26 = BitVec.ofNat 64 sd.rootKey.length → SimdV10To15Eq rb0 rb3 →
      Reaches onExit (pl.atomAddr decryptSignalAtom.id + 0x308#64)
        (ctx ∗ regsOwn rb3 ∗ StackBelow spF rem ∗ ptsToU64 (spF + 0x48#64) .full o3 ∗
          ClonedVecParts m.Block o1 sd.localIdentityPublic ∗
          ClonedVecParts m.Block o2 sd.remoteIdentityPublic ∗
          ClonedVecParts m.Block o3 sd.rootKey ∗
          RustVecU8Own m.Block (spF + 0x158#64) .full sd.localIdentityPublic ∗
          RustVecU8Own m.Block (spF + 0x170#64) .full sd.remoteIdentityPublic ∗
          RustVecU8Own m.Block (spF + 0x188#64) .full sd.rootKey ∗
          ptsToU32 (spF + 0x2a0#64) .full sd.sessionVersion ∗
          PoolHeap (pa - stage1aPhys sd) (sa - stage1aSlots sd) ∗ Frame) post) :
    Reaches onExit (pl.atomAddr decryptSignalAtom.id + 0x200#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit (spF + 0x48#64) 8 ∗
        RustVecU8Own m.Block (spF + 0x158#64) .full sd.localIdentityPublic ∗
        RustVecU8Own m.Block (spF + 0x170#64) .full sd.remoteIdentityPublic ∗
        RustVecU8Own m.Block (spF + 0x188#64) .full sd.rootKey ∗
        ptsToU32 (spF + 0x2a0#64) .full sd.sessionVersion ∗ PoolHeap pa sa ∗ Frame) post := by
  have hshim0 := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hdeps.runtime hdeps.rt
  have hlt63 := max_malloc_req_lt_pow63
  dsimp only [stage1aPhys, stage1aSlots, vecU8ClonePhysCost, vecU8CloneSlotsCost] at hpa hsa
  simp only [h1ne, h2ne, h3ne, ↓reduceIte] at hpa hsa
  have hr0 : rb = { rb with sp := spF, x23 := spF + 0x610#64 } := by
    cases rb; dsimp only at hsp hx23 ⊢; rw [hsp, hx23]
  sep_rw [peek_rustVecU8_len m.Block (spF + 0x170#64) sd.remoteIdentityPublic]
  sep_rw [unpack_rustVecU8_full m.Block (spF + 0x158#64) sd.localIdentityPublic h1ne]
  sym_open_inv as ⟨b1, hbnd_1⟩; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_with_decSub_n decWin0200Atom 0x0200 0x000 hdeps.no_veneers hdeps.code_dec
    decWin0200Atom_ok rfl fun hsub hven => ?_
  have _ := hsub; have _ := hven decWin0200Atom.id 0x10; have _ := hven decWin0200Atom.id 0x1c
  have _ := hven decWin0200Atom.id 0x30; have _ := hsp_al; have _ := hstk
  rw [hr0]; sym_steps 2; sym_branch hbr1
  · exfalso; exact h1ne ((ofNat64_eq_zero_iff (n := sd.localIdentityPublic.length) (by omega)).mp hbr1)
  · sym_steps 1; sym_call (liftDecSymOk decWin0200Atom 0x0200 hshim0)
    have hs0a := simdV10To15Eq_step hsimd ‹CalleeSavedPreserved _ _›; sym_steps 2
    obtain ⟨_, _, _, _, _, _⟩ := alloc_u8_pure (pa := pa) (sa := sa) (by omega) hm1 (by omega) (by omega)
    sym_call (liftDecSymOk decWin0200Atom 0x0200 (hpool.alloc_std_ok pa sa))
    have hs0b := simdV10To15Eq_step hs0a ‹CalleeSavedPreserved _ _›; sym_branch hbr_oom
    · simp only [beq_iff_eq] at hbr_oom; simp only [hbr_oom, ne_eq, not_true_eq_false, false_and]
      exact reaches_contradict_false (by sep_cancel)
    · let o1 := rb_ret.x0; rw [ofNat64_toNat (by omega)]
      refine reaches_strip_alloc_pure (o := o1) (n := sd.localIdentityPublic.length)
        (by sep_frame; exact Entails.rfl) fun ho1Ne _ ho1Bnd => ?_
      sym_steps 3; obtain ⟨_, _, _⟩ := memcpy_u8_pure hm1 ho1Bnd hbnd_1
      sym_call (liftDecSymOk decWin0200Atom 0x0200 (hdeps.memcpy .full sd.localIdentityPublic))
      have hs0c := simdV10To15Eq_step hs0b ‹CalleeSavedPreserved _ _›; sym_steps 1
      sym_branch hbr2
      · exfalso; exact h2ne ((ofNat64_eq_zero_iff (n := sd.remoteIdentityPublic.length) (by omega)).mp hbr2)
      · exit_dec_sub pl ctx 0x23c#64; sym_bind_regs rb1
        sep_rw [sepImp_mp_swap (ptsToU64 (spF + 384#64) .full (BitVec.ofNat 64 sd.remoteIdentityPublic.length))
          (RustVecU8Own m.Block (spF + 368#64) .full sd.remoteIdentityPublic)]
        sep_rw [sepImp_mp_swap (ptsToU64 (spF + 352#64) .full b1 ∗
            ptsToU64 (spF + 360#64) .full (BitVec.ofNat 64 sd.localIdentityPublic.length) ∗
            ptsTo b1 .full sd.localIdentityPublic)
          (RustVecU8Own m.Block (spF + 344#64) .full sd.localIdentityPublic)]
        sep_rw [clonedVecParts_nonempty (block := m.Block) (outBuf := o1) h1ne (by omega) ho1Ne ho1Bnd]
        sep_rw [peek_rustVecU8_len m.Block (spF + 0x188#64) sd.rootKey]
        sep_rw [unpack_rustVecU8_nonempty m.Block (spF + 0x170#64) sd.remoteIdentityPublic h2ne]
        sym_open_inv as ⟨b2, hbnd_2⟩; simp only [BitVec.add_assoc, BitVec.reduceAdd]
        let pa1 := pa - mallocPhysCost sd.localIdentityPublic.length
        let sa1 := sa - mallocSlotsCost sd.localIdentityPublic.length
        refine reaches_with_decSub_n decWin0200Atom 0x0200 0x03c hdeps.no_veneers hdeps.code_dec
          decWin0200Atom_ok rfl fun hsub2 hven2 => ?_
        have _ := hsub2; have _ := hven2 decWin0200Atom.id 0x40; have _ := hven2 decWin0200Atom.id 0x4c
        have _ := hven2 decWin0200Atom.id 0x60
        sym_steps 1; sym_call (liftDecSymOk decWin0200Atom 0x0200 hshim0)
        have hs1a := simdV10To15Eq_step (simdV10To15Eq_upd hs0c) ‹CalleeSavedPreserved _ _›; sym_steps 2
        obtain ⟨_, _, _, _, _, _⟩ := alloc_u8_pure (pa := pa1) (sa := sa1) (by omega) hm2 (by omega) (by omega)
        sym_call (liftDecSymOk decWin0200Atom 0x0200 (hpool.alloc_std_ok pa1 sa1))
        have hs1b := simdV10To15Eq_step hs1a ‹CalleeSavedPreserved _ _›; sym_branch hbr_oom2
        · simp only [beq_iff_eq] at hbr_oom2; simp only [hbr_oom2, ne_eq, not_true_eq_false, false_and]
          exact reaches_contradict_false (by sep_cancel)
        · let o2 := rb_ret.x0; rw [ofNat64_toNat (by omega)]
          refine reaches_strip_alloc_pure (o := o2) (n := sd.remoteIdentityPublic.length)
            (by sep_frame; exact Entails.rfl) fun ho2Ne _ ho2Bnd => ?_
          sym_steps 3; obtain ⟨_, _, _⟩ := memcpy_u8_pure hm2 ho2Bnd hbnd_2
          sym_call (liftDecSymOk decWin0200Atom 0x0200 (hdeps.memcpy .full sd.remoteIdentityPublic))
          have hs1c := simdV10To15Eq_step hs1b ‹CalleeSavedPreserved _ _›; sym_steps 1
          sym_branch hbr3
          · exfalso; exact h3ne ((ofNat64_eq_zero_iff (n := sd.rootKey.length) (by omega)).mp hbr3)
          · exit_dec_sub pl ctx 0x26c#64; sym_bind_regs rb2
            sep_rw [sepImp_mp_swap (ptsToU64 (spF + 408#64) .full (BitVec.ofNat 64 sd.rootKey.length))
              (RustVecU8Own m.Block (spF + 392#64) .full sd.rootKey)]
            sep_rw [sepImp_mp_swap (ptsToU64 (spF + 376#64) .full b2 ∗ ptsTo b2 .full sd.remoteIdentityPublic)
              (RustVecU8Own m.Block (spF + 368#64) .full sd.remoteIdentityPublic)]
            sep_rw [clonedVecParts_nonempty (block := m.Block) (outBuf := o2) h2ne (by omega) ho2Ne ho2Bnd]
            sep_rw [unpack_rustVecU8_nonempty m.Block (spF + 0x188#64) sd.rootKey h3ne]
            sym_open_inv as ⟨b3, hbnd_3⟩; simp only [BitVec.add_assoc, BitVec.reduceAdd]
            let pa2 := pa1 - mallocPhysCost sd.remoteIdentityPublic.length
            let sa2 := sa1 - mallocSlotsCost sd.remoteIdentityPublic.length
            refine reaches_with_decSub_n decWin0200Atom 0x0200 0x06c hdeps.no_veneers hdeps.code_dec
              decWin0200Atom_ok rfl fun hsub3 hven3 => ?_
            have _ := hsub3; have _ := hven3 decWin0200Atom.id 0x70
            have _ := hven3 decWin0200Atom.id 0x7c; have _ := hven3 decWin0200Atom.id 0x90
            sym_steps 1; sym_call (liftDecSymOk decWin0200Atom 0x0200 hshim0)
            have hs2a := simdV10To15Eq_step (simdV10To15Eq_upd hs1c) ‹CalleeSavedPreserved _ _›; sym_steps 2
            obtain ⟨_, _, _, _, _, _⟩ := alloc_u8_pure (pa := pa2) (sa := sa2) (by omega) hm3 (by omega) (by omega)
            sym_call (liftDecSymOk decWin0200Atom 0x0200 (hpool.alloc_std_ok pa2 sa2))
            have hs2b := simdV10To15Eq_step hs2a ‹CalleeSavedPreserved _ _›; sym_branch hbr_oom3
            · simp only [beq_iff_eq] at hbr_oom3; simp only [hbr_oom3, ne_eq, not_true_eq_false, false_and]
              exact reaches_contradict_false (by sep_cancel)
            · let o3 := rb_ret.x0; rw [ofNat64_toNat (by omega)]
              refine reaches_strip_alloc_pure (o := o3) (n := sd.rootKey.length)
                (by sep_frame; exact Entails.rfl) fun ho3Ne _ ho3Bnd => ?_
              sym_steps 3; obtain ⟨_, _, _⟩ := memcpy_u8_pure hm3 ho3Bnd hbnd_3
              sym_call (liftDecSymOk decWin0200Atom 0x0200 (hdeps.memcpy .full sd.rootKey))
              have hs2c := simdV10To15Eq_step hs2b ‹CalleeSavedPreserved _ _›
              sym_steps 1; exit_dec_sub pl ctx 0x308#64; sym_bind_regs rb3
              have hp3 : pa2 - mallocPhysCost sd.rootKey.length = pa - stage1aPhys sd := by
                dsimp only [pa2, pa1, stage1aPhys, vecU8ClonePhysCost]
                simp only [h1ne, h2ne, h3ne, ↓reduceIte]; omega
              have hs3_eq : sa2 - mallocSlotsCost sd.rootKey.length = sa - stage1aSlots sd := by
                dsimp only [sa2, sa1, stage1aSlots, vecU8CloneSlotsCost]
                simp only [h1ne, h2ne, h3ne, ↓reduceIte]; omega
              sep_rw [sepImp_mp_swap (ptsToU64 (spF + 400#64) .full b3 ∗ ptsTo b3 .full sd.rootKey)
                (RustVecU8Own m.Block (spF + 392#64) .full sd.rootKey)]
              sep_rw [clonedVecParts_nonempty (block := m.Block) (outBuf := o3) h3ne (by omega) ho3Ne ho3Bnd]
              exact Reaches.mono_pre (by rw [hp3, hs3_eq]; dsimp only [ptsToU64]; sep_cancel)
                (hk rb3 o1 o2 o3 rfl rfl rfl rfl rfl rfl rfl rfl (simdV10To15Eq_upd hs2c))

@[expose] def stage1bPhys (sd : ProtoSessionData) : Nat :=
  amortizedOptChainClonePhys sd.senderChain + amortizedVecChainClonePhys sd.receiverChains

@[expose] def stage1bSlots (sd : ProtoSessionData) : Nat :=
  amortizedOptChainCloneSlots sd.senderChain + amortizedVecChainCloneSlots sd.receiverChains

private theorem dec_happy_clone_stage1b {PoolHeap : Nat → Nat → SepProp}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (hpool : RatchetSmallPoolFor PoolHeap onExit pl ctx m)
    (hdeps : DecryptHappyDeps onExit pl ctx m)
    (rb0 rb3 : MachineRegs) (spF o1 o2 : BitVec 64) (rem pa sa : Nat)
    (sd : ProtoSessionData) (sc rc : ProtoChainData)
    (Frame : SepProp) (post : BitVec 64 → SepProp)
    (hsp_al : spF.toNat % 16 = 0) (hstk : 208 + m.mallocStackNeed ≤ rem)
    (hsret_bnd : (spF + 0x610#64).toNat + 104 ≤ 2 ^ 64)
    (hd50_bnd : (spF + 0xd50#64).toNat + 104 ≤ 2 ^ 64)
    (hd08_24 : (spF + 0xd08#64).toNat + 24 ≤ 2 ^ 64)
    (hsc_eq : sd.senderChain = some sc) (hrc_eq : sd.receiverChains = [rc])
    (hcl_bnd : SessionStructureCloneBounded sd)
    (hpa : stage1bPhys sd ≤ pa) (hsa : stage1bSlots sd ≤ sa)
    (hsp : rb3.sp = spF) (hx23 : rb3.x23 = spF + 0x610#64)
    (hx24 : rb3.x24 = sd.sessionVersion.zeroExtend 64)
    (hx25 : rb3.x25 = BitVec.ofNat 64 sd.localIdentityPublic.length)
    (hx20 : rb3.x20 = o1) (hx21 : rb3.x21 = BitVec.ofNat 64 sd.remoteIdentityPublic.length)
    (hx22 : rb3.x22 = o2) (hx26 : rb3.x26 = BitVec.ofNat 64 sd.rootKey.length)
    (hsimd : SimdV10To15Eq rb0 rb3)
    (hk : ∀ (rb4 : MachineRegs) (scW0 rcOut : BitVec 64) (scTail96 : List (BitVec 8)),
      scTail96.length = 96 → rb4.sp = spF → rb4.x24 = sd.sessionVersion.zeroExtend 64 →
      rb4.x25 = BitVec.ofNat 64 sd.localIdentityPublic.length →
      rb4.x26 = 1#64 → rb4.x28 = rcOut → SimdV10To15Eq rb0 rb4 →
      Reaches onExit (pl.atomAddr decryptSignalAtom.id + 0x408#64)
        (ctx ∗ regsOwn rb4 ∗ StackBelow spF rem ∗ ptsToU64 (spF + 0x40#64) .full scW0 ∗
          ptsToU32 (spF + 0x54#64) .full sd.previousCounter ∗
          ptsToU64 (spF + 0x60#64) .full (BitVec.ofNat 64 sd.rootKey.length) ∗
          ptsToU64 (spF + 0x80#64) .full o2 ∗
          ptsToU64 (spF + 0xa8#64) .full (BitVec.ofNat 64 sd.remoteIdentityPublic.length) ∗
          ptsToU64 (spF + 0xb0#64) .full o1 ∗ ptsToUninit (spF + 0x610#64) 104 ∗
          Words96At (spF + 0xb60#64) scTail96 ∗
          ((ptsToU64 (spF + 0xd50#64) .full scW0 ∗ Words96At (spF + 0xd58#64) scTail96) -∗
            OptProtoChainOwn m.Block (spF + 0xd50#64) .full sd.senderChain) ∗
          ((ptsToU64 (spF + 0xd08#64) .full 1#64 ∗ ptsToU64 (spF + 0xd10#64) .full rcOut ∗
            ptsToU64 (spF + 0xd18#64) .full 1#64) -∗
            VecProtoChainOwn m.Block (spF + 0xd08#64) .full sd.receiverChains) ∗
          VecProtoChainOwn m.Block (spF + 0x1a0#64) .full sd.receiverChains ∗
          OptProtoChainOwn m.Block (spF + 0x1e8#64) .full sd.senderChain ∗
          ptsToU32 (spF + 0x2a4#64) .full sd.previousCounter ∗
          PoolHeap (pa - stage1bPhys sd) (sa - stage1bSlots sd) ∗ Frame) post) :
    Reaches onExit (pl.atomAddr decryptSignalAtom.id + 0x308#64)
      (ctx ∗ regsOwn rb3 ∗ StackBelow spF rem ∗ ptsToUninit (spF + 0x40#64) 8 ∗
        ptsToUninit (spF + 0x54#64) 4 ∗ ptsToUninit (spF + 0x60#64) 8 ∗
        ptsToUninit (spF + 0x80#64) 8 ∗ ptsToUninit (spF + 0xa8#64) 16 ∗
        ptsToUninit (spF + 0x610#64) 104 ∗ ptsToUninit (spF + 0xb60#64) 96 ∗
        VecProtoChainOwn m.Block (spF + 0x1a0#64) .full sd.receiverChains ∗
        OptProtoChainOwn m.Block (spF + 0x1e8#64) .full sd.senderChain ∗
        ptsToU32 (spF + 0x2a4#64) .full sd.previousCounter ∗ PoolHeap pa sa ∗ Frame) post := by
  rcases hcl_bnd with ⟨_, _, _, hsc_bnd, hrc_max, hrc_all, _⟩
  rw [hsc_eq] at hsc_bnd
  have hrc_bnd : _ := hrc_all rc (by rw [hrc_eq]; exact List.mem_cons_self ..)
  have hshim0 := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hdeps.runtime hdeps.rt
  have hlt63 := max_malloc_req_lt_pow63
  dsimp only [stage1bPhys, stage1bSlots, amortizedOptChainClonePhys, amortizedOptChainCloneSlots,
    amortizedVecChainClonePhys, amortizedVecChainCloneSlots] at hpa hsa
  rw [hsc_eq, hrc_eq] at hpa hsa
  dsimp only [List.length_singleton, LibsignalBinary.Proofs.Cli.RatchetDefs.amortizedChainSliceClonePhys,
    LibsignalBinary.Proofs.Cli.RatchetDefs.amortizedChainSliceCloneSlots] at hpa hsa
  simp only [Nat.one_ne_zero, ↓reduceIte, Nat.mul_one, Nat.add_zero] at hpa hsa
  have hr3 : rb3 = { rb3 with
      sp := spF, x23 := spF + 0x610#64, x24 := sd.sessionVersion.zeroExtend 64,
      x25 := BitVec.ofNat 64 sd.localIdentityPublic.length, x20 := o1,
      x21 := BitVec.ofNat 64 sd.remoteIdentityPublic.length, x22 := o2,
      x26 := BitVec.ofNat 64 sd.rootKey.length } := by
    cases rb3; dsimp only at hsp hx23 hx24 hx25 hx20 hx21 hx22 hx26 ⊢
    rw [hsp, hx23, hx24, hx25, hx20, hx21, hx22, hx26]
  sep_rw [peek_vecProtoChain_len m.Block (spF + 0x1a0#64) sd.receiverChains]
  rw [hsc_eq]; conv_lhs => unfold OptProtoChainOwn
  dsimp only
  sep_rw [protoChain_peek_cap m.Block (spF + 0x1e8#64) sc]; sym_open_inv as ⟨scCap, hsc63⟩
  refine reaches_with_decSub_n decWin0200Atom 0x0200 0x108 hdeps.no_veneers hdeps.code_dec
    decWin0200Atom_ok rfl fun hsub hven => ?_
  have _ := hsub; have _ := hven decWin0200Atom.id 0x130; have _ := hsp_al; have _ := hstk
  rw [hr3, hrc_eq]; simp only [List.length_singleton, BitVec.add_assoc, BitVec.reduceAdd]
  sym_steps 6; sym_branch hcmn
  · exact False.elim (ss_cap_ne_neg1 hsc63 (beq_iff_eq.mp hcmn))
  · sep_rw [sepImp_mp_swap (ptsToU64 (spF + 488#64) .full (BitVec.ofNat 64 scCap))
      (ProtoChainOwn m.Block (spF + 488#64) .full sc)]
    sym_steps 3
    sym_call (liftDecAtomOk decWin0200Atom 0x0200
      (hpool.chain_clone_ok m.Block (spF + 0x610#64) (spF + 488#64) .full sc pa sa))
    have hs1 := simdV10To15Eq_step hsimd ‹CalleeSavedPreserved _ _›
    sep_rw [reloc_protoChain m.Block .full sc (spF + 0x610#64) (spF + 0xd50#64) hd50_bnd]
    sym_open_inv as ⟨raw104, hraw104⟩
    have hraw_sp : ptsTo (spF + 0x610#64) .full raw104 =
        (ptsToU64 (spF + 0x610#64) .full (word64OfBytesLE raw104 0) ∗
          Words96At (spF + 0x618#64) (raw104.drop 8)) := by
      rw [split_ptsTo_word64 (spF + 0x610#64) (n := 96) hraw104,
          ptsTo_eq_words96 ((spF + 0x610#64) + 8#64) (by simp [hraw104])]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
    rw [hraw_sp]; dsimp only [Words96At]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    sym_steps 16; sym_branch _hbr_rc
    · exit_dec_sub pl ctx 0x378#64; sym_bind_regs r378
      rw [← ptsToU64_pair_eq (spF + 0xa8#64)]
      refine reaches_apply_sub (Entails.of_eq hraw_sp.symm)
        (by dsimp only [Words96At]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_ptsTo (spF + 0x610#64) 104 (by sep_frame; exact Entails.rfl) hraw104 ?_
      sep_rw [sepImp_mp_swap (ptsToU64 (spF + 432#64) .full 1#64)
        (VecProtoChainOwn m.Block (spF + 416#64) .full [rc])]
      have hwand_sc_dst : (ptsTo (spF + 0xd50#64) .full raw104 -∗ ProtoChainOwn m.Block (spF + 0xd50#64) .full sc) ⊢
          ((ptsToU64 (spF + 0xd50#64) .full (word64OfBytesLE raw104 0) ∗
            Words96At (spF + 0xd58#64) (raw104.drop 8)) -∗
            OptProtoChainOwn m.Block (spF + 0xd50#64) .full (some sc)) := by
        refine sepImp_intro ?_
        have hd50_eq : (ptsToU64 (spF + 0xd50#64) .full (word64OfBytesLE raw104 0) ∗
            Words96At (spF + 0xd58#64) (raw104.drop 8)) = ptsTo (spF + 0xd50#64) .full raw104 := by
          rw [split_ptsTo_word64 (spF + 0xd50#64) (n := 96) hraw104,
              ptsTo_eq_words96 ((spF + 0xd50#64) + 8#64) (by simp [hraw104])]
          simp only [BitVec.add_assoc, BitVec.reduceAdd]
        unfold OptProtoChainOwn; dsimp only; rw [hd50_eq]; exact sepImp_mp _ _
      sep_rw [hwand_sc_dst]
      conv_lhs => unfold VecProtoChainOwn
      sym_open_inv as ⟨rcCap, rcSrcBuf, h1a0_24, hrcLe, hrc63, hrc104, hrcSrcNe, hrcSrcAl, hrcSrcBnd⟩
      have hrcCapNe : rcCap ≠ 0 := by simp at hrcLe; omega
      simp only [List.length_singleton, hrcCapNe, ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd]
      let pa1 := pa - amortizedProtoChainClonePhys sc
      let sa1 := sa - amortizedProtoChainCloneSlots sc
      refine reaches_with_decSub_n decWin0200Atom 0x0200 0x178 hdeps.no_veneers hdeps.code_dec
        decWin0200Atom_ok rfl fun hsub2 hven2 => ?_
      have _ := hsub2; have _ := hven2 decWin0200Atom.id 0x184; have _ := hven2 decWin0200Atom.id 0x190
      have _ := hven2 decWin0200Atom.id 0x1c8
      sym_steps 3
      rw [show (1#64 : BitVec 64) * BitVec.zeroExtend 64 (BitVec.truncate 32 104#64) = 104#64 from rfl]
      sym_call (liftDecSymOk decWin0200Atom 0x0200 hshim0)
      have hsA := simdV10To15Eq_step (simdV10To15Eq_upd hs1) ‹CalleeSavedPreserved _ _›; sym_steps 2
      have h104_max : (104#64 : BitVec 64).toNat ≤ MAX_MALLOC_REQ := by decide
      have h8_le_104 : (8#64 : BitVec 64).toNat ≤ (104#64 : BitVec 64).toNat := by decide
      have _ : 1 ≤ (104#64 : BitVec 64).toNat := by decide
      have _ : (8#64 : BitVec 64).toNat ≤ 16 := by decide
      have _ : mallocPhysCost (104#64 : BitVec 64).toNat ≤ pa1 := by
        rw [show (104#64 : BitVec 64).toNat = 104 from rfl]; omega
      have _ : mallocSlotsCost (104#64 : BitVec 64).toNat ≤ sa1 := by
        rw [show (104#64 : BitVec 64).toNat = 104 from rfl]; omega
      sym_call (liftDecSymOk decWin0200Atom 0x0200 (hpool.alloc_std_ok pa1 sa1))
      have hsB := simdV10To15Eq_step hsA ‹CalleeSavedPreserved _ _›; sym_branch hbr_oom
      · simp only [beq_iff_eq] at hbr_oom; simp only [hbr_oom, ne_eq, not_true_eq_false, false_and]
        exact reaches_contradict_false (by sep_cancel)
      · let rcOut := rb_ret.x0
        refine reaches_strip_alloc_pure (o := rcOut) (n := 104) (by sep_frame; exact Entails.rfl)
          fun hrcOutNe _ hrcOutBnd => ?_
        dsimp only [ProtoChainSliceOwn]
        sym_steps 7; sym_branch _hbr_eq; sym_steps 4
        let pa2 := pa1 - mallocPhysCost 104
        let sa2 := sa1 - mallocSlotsCost 104
        sym_call (liftDecAtomOk decWin0200Atom 0x0200
          (hpool.chain_clone_ok m.Block (spF + 0x610#64) rcSrcBuf .full rc pa2 sa2))
        have hsC := simdV10To15Eq_step hsB ‹CalleeSavedPreserved _ _›
        sep_rw [reloc_protoChain m.Block .full rc (spF + 0x610#64) rcOut hrcOutBnd]
        sym_open_inv as ⟨rawRc, hrawRc⟩
        rw [ptsTo_eq_words104 (spF + 0x610#64) hrawRc]
        dsimp only [Words104At, Words96At]; simp only [List.drop_take]
        sym_steps 14; sym_branch _hbr_more
        exit_dec_sub pl ctx 0x408#64; sym_bind_regs rb4
        repeat rw [← ptsToU128_pair_eq]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
        have hpack_dst : (Words104At rcOut rawRc ∗
            (ptsTo rcOut .full rawRc -∗ ProtoChainOwn m.Block rcOut .full rc)) ⊢
            ProtoChainOwn m.Block rcOut .full rc := by
          rw [← ptsTo_eq_words104 rcOut hrawRc]; exact sepImp_mp_swap _ _
        have hforget_sret : Words104At (spF + 0x610#64) rawRc = ptsTo (spF + 0x610#64) .full rawRc :=
          (ptsTo_eq_words104 (spF + 0x610#64) hrawRc).symm
        refine reaches_forget_ptsTo (spF + 0x610#64) 104
          (by dsimp only [Words104At, Words96At] at hforget_sret
              simp only [List.drop_take] at hforget_sret; rw [← hforget_sret]; sep_frame; exact Entails.rfl)
          hrawRc
          (reaches_apply_sub hpack_dst
            (by dsimp only [Words104At, Words96At]; simp only [List.drop_take]
                sep_frame; exact Entails.rfl) ?_)
        have hpack_src_rc : (ptsToU64 (spF + 416#64) .full (BitVec.ofNat 64 rcCap) ∗
            ptsToU64 (spF + 424#64) .full rcSrcBuf ∗ ptsToU64 (spF + 432#64) .full 1#64 ∗
            ProtoChainOwn m.Block rcSrcBuf .full rc ∗
            ptsToUninit (rcSrcBuf + 104#64) (104 * (rcCap - 1)) ∗ m.Block rcSrcBuf (104 * rcCap)) ⊢
            VecProtoChainOwn m.Block (spF + 0x1a0#64) .full [rc] := by
          unfold VecProtoChainOwn
          simp only [ProtoChainSliceOwn, List.length_singleton, BitVec.add_assoc, BitVec.reduceAdd, Nat.mul_one]
          refine Entails.trans ?_ (sepExists_intro _ rcCap)
          refine Entails.trans ?_ (sepExists_intro _ rcSrcBuf)
          rw [pure_eq_emp ⟨h1a0_24, by simpa using hrcLe, hrc63, hrc104, hrcSrcNe, hrcSrcAl, hrcSrcBnd⟩, emp_sepConj]
          simp only [hrcCapNe, ↓reduceIte, AtomSep.sepConj_emp]; sep_perm
        have hwand_dst_rc : (ProtoChainOwn m.Block rcOut .full rc ∗ m.Block rcOut 104) ⊢
            ((ptsToU64 (spF + 0xd08#64) .full 1#64 ∗ ptsToU64 (spF + 0xd10#64) .full rcOut ∗
              ptsToU64 (spF + 0xd18#64) .full 1#64) -∗
              VecProtoChainOwn m.Block (spF + 0xd08#64) .full [rc]) := by
          refine sepImp_intro ?_; unfold VecProtoChainOwn
          simp only [ProtoChainSliceOwn, List.length_singleton, BitVec.add_assoc, BitVec.reduceAdd]
          refine Entails.trans ?_ (sepExists_intro _ 1); refine Entails.trans ?_ (sepExists_intro _ rcOut)
          rw [pure_eq_emp ⟨hd08_24, Nat.le_refl _, by decide, by decide, hrcOutNe, by omega, hrcOutBnd⟩, emp_sepConj]
          simp only [Nat.one_ne_zero, ↓reduceIte, Nat.sub_self, Nat.mul_zero, Nat.mul_one,
            ptsToUninit_zero, emp_sepConj, AtomSep.sepConj_emp]; sep_perm
        sep_rw [hpack_src_rc]; sep_rw [hwand_dst_rc]
        have hp_fin : pa2 - amortizedProtoChainClonePhys rc = pa - stage1bPhys sd := by
          dsimp only [pa2, pa1, stage1bPhys, amortizedOptChainClonePhys, amortizedVecChainClonePhys]
          rw [hsc_eq, hrc_eq]
          dsimp only [List.length_singleton, LibsignalBinary.Proofs.Cli.RatchetDefs.amortizedChainSliceClonePhys]
          simp only [Nat.one_ne_zero, ↓reduceIte, Nat.mul_one, Nat.add_zero]; omega
        have hs_fin : sa2 - amortizedProtoChainCloneSlots rc = sa - stage1bSlots sd := by
          dsimp only [sa2, sa1, stage1bSlots, amortizedOptChainCloneSlots, amortizedVecChainCloneSlots]
          rw [hsc_eq, hrc_eq]
          dsimp only [List.length_singleton, LibsignalBinary.Proofs.Cli.RatchetDefs.amortizedChainSliceCloneSlots]
          simp only [Nat.one_ne_zero, ↓reduceIte, Nat.mul_one, Nat.add_zero]; omega
        rw [hp_fin, hs_fin, ← hsc_eq, ← hrc_eq]
        exact Reaches.mono_pre
          (by rw [hsc_eq]; unfold OptProtoChainOwn; dsimp only [Words96At, ptsToU64, ptsToU32, ptsToU128]
              simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_cancel)
          (hk rb4 (word64OfBytesLE raw104 0) rcOut (raw104.drop 8) (by simp [hraw104])
            rfl rfl rfl rfl rfl (simdV10To15Eq_upd hsC))

@[expose] def stage2Phys (sd : ProtoSessionData) : Nat :=
  optPendingPreKeyClonePhysCost sd.pendingPreKey + optPendingKyberClonePhysCost sd.pendingKyberPreKey +
  vecU8ClonePhysCost sd.aliceBaseKey + vecU8ClonePhysCost sd.pqRatchetState

@[expose] def stage2Slots (sd : ProtoSessionData) : Nat :=
  optPendingPreKeyCloneSlotsCost sd.pendingPreKey + optPendingKyberCloneSlotsCost sd.pendingKyberPreKey +
  vecU8CloneSlotsCost sd.aliceBaseKey + vecU8CloneSlotsCost sd.pqRatchetState

private theorem dec_happy_clone_stage2 {PoolHeap : Nat → Nat → SepProp}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (hpool : RatchetSmallPoolFor PoolHeap onExit pl ctx m)
    (hdeps : DecryptHappyDeps onExit pl ctx m)
    (rb0 rb4 : MachineRegs) (spF o1 o2 o3 scW0 rcOut : BitVec 64) (msgVer32 : BitVec 32)
    (scTail96 : List (BitVec 8)) (rem pa sa : Nat)
    (sd : ProtoSessionData) (ppk : ProtoPendingPreKeyData) (pkk : ProtoPendingKyberData)
    (Frame : SepProp) (post : BitVec 64 → SepProp)
    (hsp_al : spF.toNat % 16 = 0) (hstk : 208 + m.mallocStackNeed ≤ rem)
    (hcc0_bnd : (spF + 0xcc0#64).toNat + 344 ≤ 2 ^ 64)
    (hcl_bnd : SessionStructureCloneBounded sd)
    (hver_nz : sd.sessionVersion ≠ 0#32) (hver_eq : sd.sessionVersion = msgVer32)
    (hppk_eq : sd.pendingPreKey = some ppk) (hppk_ne : ppk.baseKey.length ≠ 0)
    (hpkk_eq : sd.pendingKyberPreKey = some pkk) (hpkk_ne : pkk.ciphertext.length ≠ 0)
    (ha_ne : sd.aliceBaseKey.length ≠ 0) (hpq_ne : sd.pqRatchetState.length ≠ 0)
    (hrc_len1 : sd.receiverChains.length = 1) (hsc96 : scTail96.length = 96)
    (hpa : stage2Phys sd ≤ pa) (hsa : stage2Slots sd ≤ sa)
    (hsp : rb4.sp = spF) (hx24 : rb4.x24 = sd.sessionVersion.zeroExtend 64)
    (hx25 : rb4.x25 = BitVec.ofNat 64 sd.localIdentityPublic.length)
    (hx26 : rb4.x26 = 1#64) (hx28 : rb4.x28 = rcOut) (hsimd : SimdV10To15Eq rb0 rb4)
    (hk : ∀ rbOut : MachineRegs, rbOut.sp = spF → SimdV10To15Eq rb0 rbOut →
      Reaches onExit (pl.atomAddr decryptSignalAtom.id + 0x690#64)
        (ctx ∗ regsOwn rbOut ∗ StackBelow spF rem ∗ ptsToUninit (spF + 0x08#64) 0x50 ∗
          ptsToUninit (spF + 0x60#64) 8 ∗ ptsToUninit (spF + 0x80#64) 8 ∗
          ptsToU32 (spF + 0xa4#64) .full msgVer32 ∗ ptsToUninit (spF + 0xa8#64) 16 ∗
          ptsToUninit (spF + 0xb60#64) 96 ∗ SessionStructureOwn m.Block (spF + 0xcc0#64) .full sd ∗
          RustVecU8Own m.Block (spF + 0x1b8#64) .full sd.aliceBaseKey ∗
          RustVecU8Own m.Block (spF + 0x1d0#64) .full sd.pqRatchetState ∗
          OptPendingPreKeyOwn m.Block (spF + 0x250#64) .full sd.pendingPreKey ∗
          OptPendingKyberOwn m.Block (spF + 0x280#64) .full sd.pendingKyberPreKey ∗
          ptsToU32 (spF + 0x2a8#64) .full sd.remoteRegistrationId ∗
          ptsToU32 (spF + 0x2ac#64) .full sd.localRegistrationId ∗
          PoolHeap (pa - stage2Phys sd) (sa - stage2Slots sd) ∗ Frame) post) :
    Reaches onExit (pl.atomAddr decryptSignalAtom.id + 0x408#64)
      (ctx ∗ regsOwn rb4 ∗ StackBelow spF rem ∗ ptsToUninit (spF + 0x08#64) 0x38 ∗
        ptsToU64 (spF + 0x40#64) .full scW0 ∗ ptsToU64 (spF + 0x48#64) .full o3 ∗
        ptsToUninit (spF + 0x50#64) 4 ∗ ptsToU32 (spF + 0x54#64) .full sd.previousCounter ∗
        ptsToU64 (spF + 0x60#64) .full (BitVec.ofNat 64 sd.rootKey.length) ∗
        ptsToU64 (spF + 0x80#64) .full o2 ∗ ptsToU32 (spF + 0xa4#64) .full msgVer32 ∗
        ptsToU64 (spF + 0xa8#64) .full (BitVec.ofNat 64 sd.remoteIdentityPublic.length) ∗
        ptsToU64 (spF + 0xb0#64) .full o1 ∗ Words96At (spF + 0xb60#64) scTail96 ∗
        ptsToUninit (spF + 0xcc0#64) 344 ∗
        ClonedVecParts m.Block o1 sd.localIdentityPublic ∗
        ClonedVecParts m.Block o2 sd.remoteIdentityPublic ∗
        ClonedVecParts m.Block o3 sd.rootKey ∗
        ((ptsToU64 (spF + 0xd50#64) .full scW0 ∗ Words96At (spF + 0xd58#64) scTail96) -∗
          OptProtoChainOwn m.Block (spF + 0xd50#64) .full sd.senderChain) ∗
        ((ptsToU64 (spF + 0xd08#64) .full 1#64 ∗ ptsToU64 (spF + 0xd10#64) .full rcOut ∗
          ptsToU64 (spF + 0xd18#64) .full 1#64) -∗
          VecProtoChainOwn m.Block (spF + 0xd08#64) .full sd.receiverChains) ∗
        RustVecU8Own m.Block (spF + 0x1b8#64) .full sd.aliceBaseKey ∗
        RustVecU8Own m.Block (spF + 0x1d0#64) .full sd.pqRatchetState ∗
        OptPendingPreKeyOwn m.Block (spF + 0x250#64) .full sd.pendingPreKey ∗
        OptPendingKyberOwn m.Block (spF + 0x280#64) .full sd.pendingKyberPreKey ∗
        ptsToU32 (spF + 0x2a8#64) .full sd.remoteRegistrationId ∗
        ptsToU32 (spF + 0x2ac#64) .full sd.localRegistrationId ∗ PoolHeap pa sa ∗ Frame) post := by
  rcases hcl_bnd with ⟨_, _, _, _, _, _, hppk_bnd, hpkk_bnd, ha_max, hpq_max⟩
  rw [hppk_eq] at hppk_bnd; rw [hpkk_eq] at hpkk_bnd
  have hshim0 := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hdeps.runtime hdeps.rt
  have hlt63 := max_malloc_req_lt_pow63
  dsimp only [stage2Phys, stage2Slots, optPendingPreKeyClonePhysCost, optPendingPreKeyCloneSlotsCost,
    optPendingKyberClonePhysCost, optPendingKyberCloneSlotsCost, vecU8ClonePhysCost,
    vecU8CloneSlotsCost] at hpa hsa
  rw [hppk_eq, hpkk_eq] at hpa hsa
  simp only [hppk_ne, hpkk_ne, ha_ne, hpq_ne, ↓reduceIte] at hpa hsa
  split_seg (spF + 0x08#64) [8, 8, 4, 4, 8, 8, 8, 8]
  rw [hppk_eq, hpkk_eq]
  sep_rw [optPpk_some_peek m.Block (spF + 0x250#64) ppk]; sym_open_inv as ⟨pw0, hpw0⟩
  have hr4 : rb4 = { rb4 with
      sp := spF, x24 := sd.sessionVersion.zeroExtend 64,
      x25 := BitVec.ofNat 64 sd.localIdentityPublic.length, x26 := 1#64, x28 := rcOut } := by
    cases rb4; dsimp only at hsp hx24 hx25 hx26 hx28 ⊢; rw [hsp, hx24, hx25, hx26, hx28]
  refine reaches_with_decSub_n decWin0200Atom 0x0200 0x208 hdeps.no_veneers hdeps.code_dec
    decWin0200Atom_ok rfl fun hsub hven => ?_
  have _ := hsub; have _ := hsp_al; have _ := hstk
  have _ := hven decWin0200Atom.id 0x230; have _ := hven decWin0200Atom.id 0x23c
  have _ := hven decWin0200Atom.id 0x250; have _ := hven decWin0200Atom.id 0x27c
  have _ := hven decWin0200Atom.id 0x288; have _ := hven decWin0200Atom.id 0x29c
  have _ := hven decWin0200Atom.id 0x2b0; have _ := hven decWin0200Atom.id 0x2bc
  have _ := hven decWin0200Atom.id 0x2d0; have _ := hven decWin0200Atom.id 0x2f8
  have _ := hven decWin0200Atom.id 0x304; have _ := hven decWin0200Atom.id 0x318
  rw [hr4]; sym_steps 2; sym_branch hbr_p
  · exfalso; exact hpw0 (beq_iff_eq.mp hbr_p)
  · sep_rw [sepImp_mp_swap (ptsToU64 (spF + 592#64) .full pw0)
      (OptPendingPreKeyOwn m.Block (spF + 592#64) .full (some ppk))]
    sep_rw [optKyber_some_peek m.Block (spF + 0x280#64) pkk]; sym_open_inv as ⟨kw0, hkw0⟩
    sep_rw [optPpk_some_unpack m.Block (spF + 0x250#64) ppk]
    sym_open_inv as ⟨padOpt, padEnd, h250_48, hpadEnd, hpadOpt⟩
    sep_rw [unpack_rustVecU8_full m.Block (spF + 0x250#64) ppk.baseKey hppk_ne]
    sym_open_inv as ⟨bPpk, hbnd_p⟩; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    sym_steps 5; sym_branch hbr_p0
    · exfalso; exact hppk_ne ((ofNat64_eq_zero_iff (n := ppk.baseKey.length) (by omega)).mp hbr_p0)
    · sym_steps 1; sym_call (liftDecSymOk decWin0200Atom 0x0200 hshim0)
      have hsP1 := simdV10To15Eq_step hsimd ‹CalleeSavedPreserved _ _›; sym_steps 2
      obtain ⟨_, _, _, _, _, _⟩ := alloc_u8_pure (pa := pa) (sa := sa) (by omega) hppk_bnd (by omega) (by omega)
      sym_call (liftDecSymOk decWin0200Atom 0x0200 (hpool.alloc_std_ok pa sa))
      have hsP2 := simdV10To15Eq_step hsP1 ‹CalleeSavedPreserved _ _›; sym_branch hbr_oomP
      · simp only [beq_iff_eq] at hbr_oomP; simp only [hbr_oomP, ne_eq, not_true_eq_false, false_and]
        exact reaches_contradict_false (by sep_cancel)
      · let oPpk := rb_ret.x0; rw [ofNat64_toNat (by omega)]
        refine reaches_strip_alloc_pure (o := oPpk) (n := ppk.baseKey.length)
          (by sep_frame; exact Entails.rfl) fun hoPNe _ hoPBnd => ?_
        sym_steps 3; obtain ⟨_, _, _⟩ := memcpy_u8_pure hppk_bnd hoPBnd hbnd_p
        sym_call (liftDecSymOk decWin0200Atom 0x0200 (hdeps.memcpy .full ppk.baseKey))
        have hsP3 := simdV10To15Eq_step hsP2 ‹CalleeSavedPreserved _ _›; sym_steps 4
        sym_branch hbr_k
        · exfalso; exact hkw0 (beq_iff_eq.mp hbr_k)
        · sep_rw [sepImp_mp_swap (ptsToU64 (spF + 640#64) .full kw0)
            (OptPendingKyberOwn m.Block (spF + 640#64) .full (some pkk))]
          sep_rw [sepImp_mp_swap (ptsToU64 (spF + 600#64) .full bPpk ∗
              ptsToU64 (spF + 608#64) .full (BitVec.ofNat 64 ppk.baseKey.length) ∗
              ptsTo bPpk .full ppk.baseKey)
            (RustVecU8Own m.Block (spF + 592#64) .full ppk.baseKey)]
          sep_rw [optPpk_some_pack m.Block (spF + 592#64) ppk h250_48 hpadEnd hpadOpt]
          sep_rw [clonedVecParts_nonempty (block := m.Block) (outBuf := oPpk) hppk_ne (by omega) hoPNe hoPBnd]
          have hreg_eq : (ptsToU32 (spF + 680#64) .full sd.remoteRegistrationId ∗
              ptsToU32 (spF + 684#64) .full sd.localRegistrationId) =
              ptsToU64 (spF + 680#64) .full (regIdsWord sd) := by
            simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
              ptsToU32_regIds_eq (spF + 0x2a8#64) sd
          sep_rw [Entails.of_eq hreg_eq]
          sep_rw [peek_rustVecU8_len m.Block (spF + 0x1b8#64) sd.aliceBaseKey]
          sep_rw [optKyber_some_unpack m.Block (spF + 0x280#64) pkk]
          sym_open_inv as ⟨padKyb, h280_32, hpadKyb⟩
          sep_rw [unpack_rustVecU8_full m.Block (spF + 0x280#64) pkk.ciphertext hpkk_ne]
          sym_open_inv as ⟨bKyb, hbnd_k⟩; simp only [BitVec.add_assoc, BitVec.reduceAdd]
          let pa1 := pa - mallocPhysCost ppk.baseKey.length
          let sa1 := sa - mallocSlotsCost ppk.baseKey.length
          sym_steps 3; sym_branch hbr_k0
          · exfalso; exact hpkk_ne ((ofNat64_eq_zero_iff (n := pkk.ciphertext.length) (by omega)).mp hbr_k0)
          · sym_steps 1; sym_call (liftDecSymOk decWin0200Atom 0x0200 hshim0)
            have hsK1 := simdV10To15Eq_step hsP3 ‹CalleeSavedPreserved _ _›; sym_steps 2
            obtain ⟨_, _, _, _, _, _⟩ := alloc_u8_pure (pa := pa1) (sa := sa1) (by omega) hpkk_bnd (by omega) (by omega)
            sym_call (liftDecSymOk decWin0200Atom 0x0200 (hpool.alloc_std_ok pa1 sa1))
            have hsK2 := simdV10To15Eq_step hsK1 ‹CalleeSavedPreserved _ _›; sym_branch hbr_oomK
            · simp only [beq_iff_eq] at hbr_oomK; simp only [hbr_oomK, ne_eq, not_true_eq_false, false_and]
              exact reaches_contradict_false (by sep_cancel)
            · let oKyb := rb_ret.x0; rw [ofNat64_toNat (by omega)]
              refine reaches_strip_alloc_pure (o := oKyb) (n := pkk.ciphertext.length)
                (by sep_frame; exact Entails.rfl) fun hoKNe _ hoKBnd => ?_
              sym_steps 3; obtain ⟨_, _, _⟩ := memcpy_u8_pure hpkk_bnd hoKBnd hbnd_k
              sym_call (liftDecSymOk decWin0200Atom 0x0200 (hdeps.memcpy .full pkk.ciphertext))
              have hsK3 := simdV10To15Eq_step hsK2 ‹CalleeSavedPreserved _ _›; sym_steps 2
              sym_branch hbr_a
              · exfalso; exact ha_ne ((ofNat64_eq_zero_iff (n := sd.aliceBaseKey.length) (by omega)).mp hbr_a)
              · sep_rw [sepImp_mp_swap (ptsToU64 (spF + 456#64) .full (BitVec.ofNat 64 sd.aliceBaseKey.length))
                  (RustVecU8Own m.Block (spF + 440#64) .full sd.aliceBaseKey)]
                sep_rw [sepImp_mp_swap (ptsToU64 (spF + 648#64) .full bKyb ∗
                    ptsToU64 (spF + 656#64) .full (BitVec.ofNat 64 pkk.ciphertext.length) ∗
                    ptsTo bKyb .full pkk.ciphertext)
                  (RustVecU8Own m.Block (spF + 640#64) .full pkk.ciphertext)]
                sep_rw [optKyber_some_pack m.Block (spF + 640#64) pkk h280_32 hpadKyb]
                sep_rw [clonedVecParts_nonempty (block := m.Block) (outBuf := oKyb) hpkk_ne (by omega) hoKNe hoKBnd]
                sep_rw [peek_rustVecU8_len m.Block (spF + 0x1d0#64) sd.pqRatchetState]
                sep_rw [unpack_rustVecU8_nonempty m.Block (spF + 0x1b8#64) sd.aliceBaseKey ha_ne]
                sym_open_inv as ⟨bAlice, hbnd_a⟩; simp only [BitVec.add_assoc, BitVec.reduceAdd]
                let pa2 := pa1 - mallocPhysCost pkk.ciphertext.length
                let sa2 := sa1 - mallocSlotsCost pkk.ciphertext.length
                sym_steps 1; sym_call (liftDecSymOk decWin0200Atom 0x0200 hshim0)
                have hcsA1 := ‹CalleeSavedPreserved _ _›; have hsA1 := simdV10To15Eq_step hsK3 hcsA1
                sym_steps 2
                obtain ⟨_, _, _, _, _, _⟩ := alloc_u8_pure (pa := pa2) (sa := sa2) (by omega) ha_max (by omega) (by omega)
                sym_call (liftDecSymOk decWin0200Atom 0x0200 (hpool.alloc_std_ok pa2 sa2))
                have hcsA2 := ‹CalleeSavedPreserved _ _›; have hsA2 := simdV10To15Eq_step hsA1 hcsA2
                sym_branch hbr_oomA
                · simp only [beq_iff_eq] at hbr_oomA; simp only [hbr_oomA, ne_eq, not_true_eq_false, false_and]
                  exact reaches_contradict_false (by sep_cancel)
                · let oAlice := rb_ret.x0; rw [ofNat64_toNat (by omega)]
                  refine reaches_strip_alloc_pure (o := oAlice) (n := sd.aliceBaseKey.length)
                    (by sep_frame; exact Entails.rfl) fun hoANe _ hoABnd => ?_
                  sym_steps 3; obtain ⟨_, _, _⟩ := memcpy_u8_pure ha_max hoABnd hbnd_a
                  sym_call (liftDecSymOk decWin0200Atom 0x0200 (hdeps.memcpy .full sd.aliceBaseKey))
                  have hcsA3 := ‹CalleeSavedPreserved _ _›; have hsA3 := simdV10To15Eq_step hsA2 hcsA3
                  sym_steps 2; sym_branch hbr_pq
                  · exfalso; exact hpq_ne ((ofNat64_eq_zero_iff (n := sd.pqRatchetState.length) (by omega)).mp hbr_pq)
                  · sep_rw [sepImp_mp_swap (ptsToU64 (spF + 480#64) .full (BitVec.ofNat 64 sd.pqRatchetState.length))
                      (RustVecU8Own m.Block (spF + 464#64) .full sd.pqRatchetState)]
                    sep_rw [sepImp_mp_swap (ptsToU64 (spF + 448#64) .full bAlice ∗ ptsTo bAlice .full sd.aliceBaseKey)
                      (RustVecU8Own m.Block (spF + 440#64) .full sd.aliceBaseKey)]
                    sep_rw [clonedVecParts_nonempty (block := m.Block) (outBuf := oAlice) ha_ne (by omega) hoANe hoABnd]
                    sep_rw [unpack_rustVecU8_nonempty m.Block (spF + 0x1d0#64) sd.pqRatchetState hpq_ne]
                    sym_open_inv as ⟨bPq, hbnd_pq⟩; simp only [BitVec.add_assoc, BitVec.reduceAdd]
                    let pa3 := pa2 - mallocPhysCost sd.aliceBaseKey.length
                    let sa3 := sa2 - mallocSlotsCost sd.aliceBaseKey.length
                    sym_steps 6; sym_call (liftDecSymOk decWin0200Atom 0x0200 hshim0)
                    have hcsQ1 := ‹CalleeSavedPreserved _ _›; have hsQ1 := simdV10To15Eq_step hsA3 hcsQ1
                    sym_steps 2
                    obtain ⟨_, _, _, _, _, _⟩ := alloc_u8_pure (pa := pa3) (sa := sa3) (by omega) hpq_max (by omega) (by omega)
                    sym_call (liftDecSymOk decWin0200Atom 0x0200 (hpool.alloc_std_ok pa3 sa3))
                    have hcsQ2 := ‹CalleeSavedPreserved _ _›; have hsQ2 := simdV10To15Eq_step hsQ1 hcsQ2
                    sym_branch hbr_oomQ
                    · simp only [beq_iff_eq] at hbr_oomQ; simp only [hbr_oomQ, ne_eq, not_true_eq_false, false_and]
                      exact reaches_contradict_false (by sep_cancel)
                    · let oPq := rb_ret.x0; rw [ofNat64_toNat (by omega)]
                      refine reaches_strip_alloc_pure (o := oPq) (n := sd.pqRatchetState.length)
                        (by sep_frame; exact Entails.rfl) fun hoQNe _ hoQBnd => ?_
                      sym_steps 3; obtain ⟨_, _, _⟩ := memcpy_u8_pure hpq_max hoQBnd hbnd_pq
                      sym_call (liftDecSymOk decWin0200Atom 0x0200 (hdeps.memcpy .full sd.pqRatchetState))
                      have hcsQ3 := ‹CalleeSavedPreserved _ _›; have hsQ3 := simdV10To15Eq_step hsQ2 hcsQ3
                      sym_steps 6; sym_bind_regs rAsm
                      sep_rw [sepImp_mp_swap (ptsToU64 (spF + 472#64) .full bPq ∗ ptsTo bPq .full sd.pqRatchetState)
                        (RustVecU8Own m.Block (spF + 464#64) .full sd.pqRatchetState)]
                      sep_rw [clonedVecParts_nonempty (block := m.Block) (outBuf := oPq) hpq_ne (by omega) hoQNe hoQBnd]
                      split_seg (spF + 0xcc0#64)
                        [8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8, 16,16,16,16,16,16, 8,8,8,4,4,8,4,4,8,8,8,4,4,4,4,8]
                      refine reaches_materialize_uninit (spF + 0xde4#64) 4 (by sep_frame; exact Entails.rfl)
                        fun padPpkDst hpPpkDst =>
                        reaches_materialize_uninit (spF + 0xe04#64) 4 (by sep_frame; exact Entails.rfl)
                          fun padKybDst hpKybDst => ?_
                      have hd8_asm : rAsm.simd.v8.truncate 64 = regIdsWord sd := by
                        dsimp only [rAsm]
                        rw [hcsQ3.d8_eq]; dsimp only; rw [hcsQ2.d8_eq]; dsimp only; rw [hcsQ1.d8_eq]
                        dsimp only; rw [hcsA3.d8_eq]; dsimp only; rw [hcsA2.d8_eq]; dsimp only
                        rw [hcsA1.d8_eq]; exact zext128_trunc64 _
                      have hx24_asm : rAsm.x24 = sd.sessionVersion.zeroExtend 64 := by
                        dsimp only [rAsm]; apply BitVec.eq_of_getLsbD_eq; intro i hi
                        by_cases h32 : i < 32 <;> simp [h32]
                      have hx23_asm : rAsm.x23.truncate 32 = ppkIdVal ppk.preKeyId padOpt := by
                        dsimp only [rAsm]; apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
                      dsimp only [Words96At]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
                      sym_steps 53; sym_bind_regs rc1
                      have hz_or : ∀ w : BitVec 32,
                          BitVec.zeroExtend 64 (BitVec.truncate 32
                            (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
                              BitVec.zeroExtend 64 (BitVec.truncate 32
                                (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
                                  BitVec.zeroExtend 64 w)))) =
                          BitVec.zeroExtend 64 w := by
                        intro w; apply BitVec.eq_of_getLsbD_eq; intro i hi
                        by_cases h32 : i < 32 <;> simp [h32]
                      have ht32 : ∀ w : BitVec 32,
                          BitVec.truncate 32 (BitVec.zeroExtend 64 w) = w := by
                        intro w; apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
                      have hrc1_x8 : rc1.x8 = msgVer32.zeroExtend 64 := by
                        dsimp only [rc1]; rw [hver_eq]
                        have hnz : msgVer32 ≠ 0#32 := by rw [← hver_eq]; exact hver_nz
                        have hz0 : BitVec.truncate 32
                            (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
                              BitVec.zeroExtend 64 (BitVec.truncate 32
                                (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
                                  BitVec.zeroExtend 64 msgVer32))) = msgVer32 := by
                          apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
                        rw [hz0, show BitVec.truncate 32 (0#64 : BitVec 64) = 0#32 from rfl]
                        simp only [beq_iff_eq, hnz, ↓reduceIte, ht32]
                      have hrc1_rw : rc1 = { rc1 with x8 := msgVer32.zeroExtend 64 } := by
                        rw [← hrc1_x8]
                      rw [hrc1_rw]; sym_steps 11
                      simp only [hz_or]
                      try rw [hd8_asm]
                      sym_branch _hbr_ver
                      · exit_dec_sub pl ctx 0x690#64; sym_bind_regs rbOut
                        have hp_end : pa3 - mallocPhysCost sd.pqRatchetState.length = pa - stage2Phys sd := by
                          dsimp only [pa3, pa2, pa1, stage2Phys, optPendingPreKeyClonePhysCost,
                            optPendingKyberClonePhysCost, vecU8ClonePhysCost]
                          rw [hppk_eq, hpkk_eq]; simp only [hppk_ne, hpkk_ne, ha_ne, hpq_ne, ↓reduceIte]; omega
                        have hs_end : sa3 - mallocSlotsCost sd.pqRatchetState.length = sa - stage2Slots sd := by
                          dsimp only [sa3, sa2, sa1, stage2Slots, optPendingPreKeyCloneSlotsCost,
                            optPendingKyberCloneSlotsCost, vecU8CloneSlotsCost]
                          rw [hppk_eq, hpkk_eq]; simp only [hppk_ne, hpkk_ne, ha_ne, hpq_ne, ↓reduceIte]; omega
                        rw [hp_end, hs_end, ← ptsToU32_regIds_eq (spF + 0x2a8#64) sd]
                        refine reaches_apply_sub
                          (dec_pack_cloned_ss m.Block (spF + 0xcc0#64) sd ppk pkk o1 o2 o3 oAlice oPq oPpk oKyb
                            scW0 rcOut scTail96 padOpt padPpkDst padKybDst hcc0_bnd hppk_eq hpkk_eq hpPpkDst hpadOpt hpKybDst)
                          (by dsimp only [Words96At, ptsToU32, ptsToU64, ptsToU128]
                              simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
                        refine dec_forget_stage2_spills (spF := spF) rfl rfl rfl hsc96
                          (by dsimp only [Words96At, ptsToU128]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
                              sep_frame; exact Entails.rfl) ?_
                        rw [← hppk_eq, ← hpkk_eq]
                        exact Reaches.mono_pre (by sep_cancel)
                          (hk rbOut rfl (simdV10To15Eq_upd hsQ3))

/-! ## 5. Epilogue (`+0x250c → ret`) & Store/Trust Tail (`+0x07bc → +0x250c`) -/

private theorem dec_happy_exit_250c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {baseAddr : BitVec 64} {offS : Nat}
    {rb0 rb : MachineRegs} {rem : Nat}
    {sretPtr smPtr remotePtr localPtr sessPtr idPtr : BitVec 64}
    {bs40 : List (BitVec 8)} {Frame Out : SepProp}
    (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hblk : ctx ⊢ CodeAtomLoaded decBlk24d4Atom
      (placeAtomAt pl decBlk24d4Atom.id (baseAddr + BitVec.ofNat 64 (offS + 0xc0))))
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3856 ≤ rb0.sp.toNat)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hl40 : bs40.length = 40)
    (hsp : rb.sp = rb0.sp - 3856#64) (hx27 : rb.x27 = sretPtr)
    (hbfi : evalBfiW32 rb.x21 rb.x20 = word32OfBytesLE bs40 0)
    (hsimd : SimdV10To15Eq rb0 rb)
    (hwand : (ptsToU64 sretPtr .full rb.x25 ∗ ptsTo (sretPtr + 8#64) .full bs40) ∗ Frame ⊢ Out) :
    let spF := rb0.sp - 3856#64
    Reaches onExit (baseAddr + BitVec.ofNat 64 (offS + 0xf8))
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 48 ∗
        ptsToUninit spF 0xc0 ∗ DecArgSlots spF pl smPtr remotePtr localPtr sessPtr idPtr ∗
        ptsToUninit (spF + 0x140#64) 0x1c0 ∗ DecWakerCtx spF pl ∗ ptsToUninit (spF + 0x318#64) 8 ∗
        Words36At (spF + 0x320#64) (bs40.drop 4) ∗ ptsToUninit (spF + 0x344#64) 0xb5c ∗
        DecSavedRegs (spF + 0xea0#64) rb0 ∗ Frame)
      (DecExitPost rb0 rem Out) := by
  intro spF; have _ := hsret_al; have _ := hsret_48
  refine reaches_forget_decArgWaker spF smPtr remotePtr localPtr sessPtr idPtr
    (by sep_frame; exact Entails.rfl) ?_
  split_seg sretPtr [8, 4, 16, 16, 4]
  refine reaches_with_place_n decBlk24d4Atom baseAddr (offS + 0xc0) 0x38 hno_ven hblk
    (congrArg (BitVec.ofNat 64) (by omega)) fun hsub _ => ?_
  have _ := hsub
  have hr : rb = { rb with sp := spF, x27 := sretPtr } := by
    cases rb; dsimp only at hsp hx27 ⊢; rw [hsp, hx27]
  rw [hr]; dsimp only [Words36At, spF]
  sep_rw [Entails.of_eq (ptsToU128_pair_eq ((rb0.sp - 3856#64) + 0x320#64)
    (word128OfBytesLE (bs40.drop 4) 0) (word128OfBytesLE ((bs40.drop 4).drop 16) 0))]
  sym_steps 8
  have hsave_eq : (rb0.sp - 3856#64) + 0xea0#64 = rb0.sp - 0x70#64 := by bv_omega
  have _ : (rb0.sp - 0x70#64).toNat % 16 = 0 := by bv_omega
  rw [hsave_eq]; dsimp only [DecSavedRegs]; sym_steps 9; sym_bind_regs rbFin
  rw [← ptsToU128_pair_eq ((rb0.sp - 3856#64) + 0x320#64), bfi_step_eq rb.x21 rb.x20, hbfi,
      show rb0.sp - 0x70#64 = (rb0.sp - 3856#64) + 0xea0#64 by bv_omega]
  refine reaches_forget_words36 ((rb0.sp - 3856#64) + 0x320#64) (bs := bs40.drop 4) (by simp [hl40])
    (by dsimp only [Words36At, ptsToU32, ptsToU128]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl)
    (reaches_forget_ptsTo_len ((rb0.sp - 3856#64) + 0xea0#64) 16 rfl (by sep_frame; exact Entails.rfl)
      (reaches_forget_ptsTo_len (((rb0.sp - 3856#64) + 0xea0#64) + 0x10#64) 16 rfl (by sep_frame; exact Entails.rfl)
        (reaches_forget_ptsTo_len (((rb0.sp - 3856#64) + 0xea0#64) + 0x20#64) 16 rfl (by sep_frame; exact Entails.rfl)
          (reaches_forget_ptsTo_len (((rb0.sp - 3856#64) + 0xea0#64) + 0x30#64) 16 rfl (by sep_frame; exact Entails.rfl)
            (reaches_forget_ptsTo_len (((rb0.sp - 3856#64) + 0xea0#64) + 0x40#64) 16 rfl (by sep_frame; exact Entails.rfl)
              (reaches_forget_ptsTo_len (((rb0.sp - 3856#64) + 0xea0#64) + 0x50#64) 16 rfl (by sep_frame; exact Entails.rfl)
                (reaches_forget_ptsTo_len (((rb0.sp - 3856#64) + 0xea0#64) + 0x60#64) 16 rfl (by sep_frame; exact Entails.rfl) ?_)))))))
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  merge_seg (rb0.sp - 3856#64) [0x320, 36, 0xb5c, 16, 16, 16, 16, 16, 16, 16]
  have hsret_pack : (ptsToU64 sretPtr .full rb.x25 ∗ ptsToU32 (sretPtr + 8#64) .full (word32OfBytesLE bs40 0) ∗
      Words36At (sretPtr + 12#64) (bs40.drop 4)) ⊢ ptsToU64 sretPtr .full rb.x25 ∗ ptsTo (sretPtr + 8#64) .full bs40 := by
    have h40 := (ptsTo_40_eq_u32_words36 (sretPtr + 8#64) hl40).symm
    rw [show (sretPtr + 8#64) + 4#64 = sretPtr + 12#64 by bv_omega] at h40; rw [h40]; exact Entails.rfl
  dsimp only [Words36At] at hsret_pack
  refine reaches_apply_sub (Entails.trans (sepConj_mono_left Frame hsret_pack) hwand)
    (by dsimp only [ptsToU64, ptsToU32, ptsToU128]; simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
        sep_frame; exact Entails.rfl) ?_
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
  refine Reaches.mono_pre (Entails.trans (by sep_frame :
      _ ⊢ (StackBelow (rb0.sp - 3856#64) rem ∗ ptsToUninit (rb0.sp - 3856#64) 3856) ∗ (regsOwn rbFin ∗ Out))
    (sepConj_mono_left _ (Entails.of_eq hfree))) ?_
  refine Reaches.mono_post (fun _ => sepConj_mono_right _ ?_) (Reaches.refl onExit rb0.x30 _)
  exact Entails.trans (by sep_perm : _ ⊢ regsOwn rbFin ∗ StackBelow rb0.sp (rem + 3856) ∗ Out)
    (Entails.trans (pure_sepConj_intro_left hcs Entails.rfl)
      (sepExists_intro (fun r => ⌜CalleeSavedPreserved rb0 r⌝ ∗ regsOwn r ∗ StackBelow rb0.sp (rem + 3856) ∗ Out) rbFin))

private theorem dec_happy_store_ok_2468 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    {baseAddr : BitVec 64} {offT offS : Nat}
    (hdeps : DecHappyCoreDeps onExit pl ctx m baseAddr offT offS)
    {rb0 rb : MachineRegs} {rem pa sa : Nat}
    {sretPtr smPtr remotePtr localPtr sessPtr idPtr : BitVec 64}
    {sd'' : ProtoSessionData} {pt : List (BitVec 8)} {Frame Out : SepProp}
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3856 ≤ rb0.sp.toNat)
    (hrem : 96 + m.freeStackNeed ≤ rem)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hsp : rb.sp = rb0.sp - 3856#64) (hx22 : rb.x22 = (rb0.sp - 3856#64) + 0x2b4#64)
    (hx27 : rb.x27 = sretPtr) (hx28 : rb.x28 = (rb0.sp - 3856#64) + 0xc0#64)
    (hsimd : SimdV10To15Eq rb0 rb)
    (hwand : PollReadyVecResultOwn m.Block sretPtr (some pt) ∗ m.Heap pa sa ∗ Frame ⊢ Out) :
    let spF := rb0.sp - 3856#64
    Reaches onExit (baseAddr + BitVec.ofNat 64 (offS + 0x54))
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 48 ∗
        ptsToUninit spF 0xc0 ∗ DecArgSlots spF pl smPtr remotePtr localPtr sessPtr idPtr ∗
        RustVecVecU8Own m.Block (spF + 0x140#64) .full [] ∗
        SessionStructureOwn m.Block (spF + 0x158#64) .full sd'' ∗
        RustVecU8Own m.Block (spF + 0x2b0#64) .full pt ∗
        ptsToUninit (spF + 0x2c8#64) 0x38 ∗ DecWakerCtx spF pl ∗ ptsToUninit (spF + 0x318#64) 8 ∗
        ptsToUninit (spF + 0x320#64) 0xb80 ∗ DecSavedRegs (spF + 0xea0#64) rb0 ∗ m.Heap pa sa ∗ Frame)
      (DecExitPost rb0 rem Out) := by
  intro spF; have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have _ := hspF_al; have _ := hrem
  split_seg (spF + 0x320#64) [32, 4, 0x25c, 16, 4, 16, 0x8dc]
  refine reaches_materialize_uninit (spF + 0x5b4#64) 16 (by sep_frame; exact Entails.rfl)
    fun pad16 hpad16 => ?_
  sep_rw [reloc_vecU8 m.Block .full pt (spF + 0x2b0#64) (sretPtr + 8#64) (by bv_omega)]
  sym_open_inv as ⟨bsPt24, hbsPt24⟩
  have hpt_sp := split_ptsTo_24_u32_u128_u32 (spF + 0x2b0#64) hbsPt24
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpt_sp; rw [hpt_sp]
  let bs40 := bsPt24 ++ pad16
  have hl40 : bs40.length = 40 := by dsimp only [bs40]; simp [hbsPt24, hpad16]
  have hw0_32 : word32OfBytesLE bs40 0 = word32OfBytesLE bsPt24 0 := by
    have hle : leBytes32 (word32OfBytesLE bs40 0) = leBytes32 (word32OfBytesLE bsPt24 0) := by
      dsimp only [bs40]
      rw [AtomSep.Pure.leBytes32_word32OfBytesLE (by simp [hbsPt24, hpad16]),
          AtomSep.Pure.leBytes32_word32OfBytesLE (by simp [hbsPt24]), List.drop_zero,
          List.drop_zero, List.take_append_of_le_length (by simp [hbsPt24])]
    simpa [AtomSep.Pure.word32OfBytesLE_leBytes32] using congrArg (fun l => word32OfBytesLE l 0) hle
  sep_rw [sessionStructure_peek_cap (block := m.Block) (spF + 0x158#64) sd'']
  sym_open_inv as ⟨ssCap, ssRest, hss63⟩
  dsimp only [RustVecVecU8Own, RustVecU8SliceOwn]
  sym_open_inv as ⟨prevCap, prevBuf, _, _, hpv63, hpv24, hpvNe, _, _⟩
  simp only [List.length_nil, Nat.sub_zero, Nat.mul_zero, BitVec.add_zero, BitVec.add_assoc, BitVec.reduceAdd]
  sep_rw [Entails.of_eq (ptsToU64_pair_eq (spF + 0x148#64) prevBuf 0#64)]
  have hdrop_deps : DropDeps onExit pl ctx m.Heap m.Block m.freeStackNeed :=
    ⟨hdeps.no_veneers, fun ptr req pa' sa' =>
      dealloc_no_refund_in_rt_ctx m ptr req pa' sa' hdeps.runtime hdeps.rt hdeps.m_ctx⟩
  have h24f0 : ∀ rF : MachineRegs, rF.sp = spF → rF.x21 = (word32OfBytesLE bsPt24 0).zeroExtend 64 →
      rF.x27 = sretPtr → SimdV10To15Eq rb0 rF →
      Reaches onExit (baseAddr + BitVec.ofNat 64 (offS + 0xdc))
        (ctx ∗ regsOwn rF ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 48 ∗
          ptsToUninit spF 0xc0 ∗ DecArgSlots spF pl smPtr remotePtr localPtr sessPtr idPtr ∗
          ptsToUninit (spF + 0x140#64) 0x1c0 ∗ DecWakerCtx spF pl ∗ ptsToUninit (spF + 0x318#64) 8 ∗
          ptsToUninit (spF + 0x320#64) 32 ∗ ptsToUninit (spF + 0x340#64) 4 ∗
          ptsToUninit (spF + 0x344#64) 0x25c ∗ Words36At (spF + 0x5a0#64) (bs40.drop 4) ∗
          ptsToUninit (spF + 0x5c4#64) 0x8dc ∗ DecSavedRegs (spF + 0xea0#64) rb0 ∗
          (ptsTo (sretPtr + 8#64) .full bsPt24 -∗ RustVecU8Own m.Block (sretPtr + 8#64) .full pt) ∗
          m.Heap pa sa ∗ Frame)
        (DecExitPost rb0 rem Out) := by
    intro rF s_sp s_21 s_27 hsF; dsimp only [Words36At]
    refine reaches_with_place_n decBlk24d4Atom baseAddr (offS + 0xc0) 0x1c hdeps.no_veneers hdeps.blk24d4
      (congrArg (BitVec.ofNat 64) (by omega)) fun hsubF _ => ?_
    have _ := hsubF
    have hrF : rF = { rF with sp := spF, x21 := (word32OfBytesLE bsPt24 0).zeroExtend 64, x27 := sretPtr } := by
      cases rF; dsimp only at s_sp s_21 s_27 ⊢; rw [s_sp, s_21, s_27]
    rw [hrF]; sym_steps 7
    exit_place_off baseAddr ctx (offS + 0xf8)
    sym_bind_regs rEnd
    rw [← ptsToU128_pair_eq (spF + 0x320#64)]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    refine reaches_forget_words36 (spF + 0x5a0#64) (bs := bs40.drop 4) (by simp [hl40])
      (by dsimp only [Words36At, ptsToU32, ptsToU128]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    merge_seg (spF + 0x344#64) [0x25c, 36, 0x8dc]
    have hbfi : evalBfiW32 rEnd.x21 rEnd.x20 = word32OfBytesLE bs40 0 := by
      rw [hw0_32]; refine evalBfiW32_ubfm_lsr8 (word32OfBytesLE bsPt24 0) rfl ?_
      dsimp only [rEnd]; rw [show (BitfieldOp.UBFM == BitfieldOp.UBFM) = true from rfl, ite_eq_left rfl]
      exact dec_ubfm_lsr8_word32 (word32OfBytesLE bsPt24 0)
    have hpack_ok : (ptsToU64 sretPtr .full rEnd.x25 ∗ ptsTo (sretPtr + 8#64) .full bs40) ∗
        ((ptsTo (sretPtr + 8#64) .full bsPt24 -∗ RustVecU8Own m.Block (sretPtr + 8#64) .full pt) ∗
          m.Heap pa sa ∗ Frame) ⊢ Out := by
      refine Entails.trans ?_ hwand
      have hx25 : rEnd.x25 = resultOkNeg2Word := rfl
      have hs40 : ptsTo (sretPtr + 8#64) .full bs40 =
          (ptsTo (sretPtr + 8#64) .full bsPt24 ∗ ptsTo (sretPtr + 32#64) .full pad16) := by
        dsimp only [bs40]
        rw [ptsTo_append (dq := .full) (by simp [hbsPt24, hpad16]),
            show BitVec.ofNat 64 bsPt24.length = 24#64 by simp [hbsPt24]]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
      rw [hx25, hs40]
      have hpr : (ptsToU64 sretPtr .full resultOkNeg2Word ∗ ptsTo (sretPtr + 8#64) .full bsPt24 ∗
          (ptsTo (sretPtr + 8#64) .full bsPt24 -∗ RustVecU8Own m.Block (sretPtr + 8#64) .full pt) ∗
          ptsTo (sretPtr + 32#64) .full pad16) ⊢ PollReadyVecResultOwn m.Block sretPtr (some pt) := by
        unfold PollReadyVecResultOwn; refine Entails.trans ?_ (sepExists_intro _ pad16)
        rw [pure_eq_emp ⟨hsret_48, hpad16⟩, emp_sepConj]
        exact Entails.trans (by sep_perm : _ ⊢ ptsToU64 sretPtr .full resultOkNeg2Word ∗
          (ptsTo (sretPtr + 8#64) .full bsPt24 ∗
            (ptsTo (sretPtr + 8#64) .full bsPt24 -∗ RustVecU8Own m.Block (sretPtr + 8#64) .full pt)) ∗
          ptsTo (sretPtr + 32#64) .full pad16)
          (sepConj_mono_right _ (sepConj_mono_left _ (sepImp_mp_swap _ _)))
      exact Entails.trans (by sep_perm : _ ⊢ (ptsToU64 sretPtr .full resultOkNeg2Word ∗
        ptsTo (sretPtr + 8#64) .full bsPt24 ∗
        (ptsTo (sretPtr + 8#64) .full bsPt24 -∗ RustVecU8Own m.Block (sretPtr + 8#64) .full pt) ∗
        ptsTo (sretPtr + 32#64) .full pad16) ∗ (m.Heap pa sa ∗ Frame))
        (Entails.trans (sepConj_mono_left _ hpr) (by sep_perm))
    exact Reaches.mono_pre
      (by dsimp only [Words36At, ptsToU32, ptsToU128, spF]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm)
      (dec_happy_exit_250c (rb := rEnd) (smPtr := smPtr) (remotePtr := remotePtr)
        (localPtr := localPtr) (sessPtr := sessPtr) (idPtr := idPtr)
        (Frame := (ptsTo (sretPtr + 8#64) .full bsPt24 -∗ RustVecU8Own m.Block (sretPtr + 8#64) .full pt) ∗
          m.Heap pa sa ∗ Frame)
        hdeps.no_veneers hdeps.blk24d4 hsp0 hf_le hsret_al hsret_48 hl40 rfl rfl hbfi
        (simdV10To15Eq_upd hsF) hpack_ok)
  refine reaches_with_place_n decBlk2414Atom baseAddr offS 0x54 hdeps.no_veneers hdeps.blk2414
    rfl fun hsub hven => ?_
  have _ := hsub; have _ := hven decBlk2414Atom.id 0x78
  have hr : rb = { rb with sp := spF, x22 := spF + 0x2b4#64, x27 := sretPtr, x28 := spF + 0xc0#64 } := by
    cases rb; dsimp only at hsp hx22 hx27 hx28 ⊢; rw [hsp, hx22, hx27, hx28]
  rw [hr]; sym_steps 7; sym_branch hss_neg1
  · exact False.elim (ss_cap_ne_neg1 hss63 (beq_iff_eq.mp hss_neg1))
  · sep_rw [sepImp_mp_swap (ptsToU64 (spF + 0x158#64) .full (BitVec.ofNat 64 ssCap) ∗ ssRest)
      (SessionStructureOwn m.Block (spF + 0x158#64) .full sd'')]
    sym_steps 1; rw [show spF + BitVec.ofNat 64 (192 + 152) = spF + 0x158#64 by bv_omega]
    sym_call (liftPlaceAtomOk decBlk2414Atom (baseAddr + BitVec.ofNat 64 offS)
      (drop_glue_session_structure_code_ok m (spF + 0x158#64) sd'' pa sa hdrop_deps
        hdeps.code_drop_ss hdeps.code_drop_ch))
    have hs1 := simdV10To15Eq_step (simdV10To15Eq_upd hsimd) ‹CalleeSavedPreserved _ _›
    have hw36_5a0 : (ptsTo (spF + 0x5a0#64) .full (leBytes128 (word128OfBytesLE (bsPt24.drop 4) 0)) ∗
        ptsTo (spF + 0x5b0#64) .full (leBytes32 (word32OfBytesLE (bsPt24.drop 20) 0)) ∗
        ptsTo (spF + 0x5b4#64) .full pad16) = Words36At (spF + 0x5a0#64) (bs40.drop 4) := by
      have hd4 : bs40.drop 4 = bsPt24.drop 4 ++ pad16 := by
        dsimp only [bs40]; exact List.drop_append_of_le_length (by simp [hbsPt24])
      have hp16 : ptsTo (spF + 0x5b4#64) .full pad16 =
          ptsToU128 (spF + 0x5b4#64) .full (word128OfBytesLE ((bs40.drop 4).drop 20) 0) := by
        have hd20 : (bs40.drop 4).drop 20 = pad16 := by
          rw [hd4, List.drop_append_of_le_length (by simp [hbsPt24])]; simp [hbsPt24]
        dsimp only [ptsToU128]
        rw [hd20, AtomSep.Pure.leBytes128_word128OfBytesLE (by simp [hpad16]), List.drop_zero,
            List.take_of_length_le (by simp [hpad16])]
      have hw0 : word128OfBytesLE (bsPt24.drop 4) 0 = word128OfBytesLE (bs40.drop 4) 0 := by
        have hle : leBytes128 (word128OfBytesLE (bsPt24.drop 4) 0) =
            leBytes128 (word128OfBytesLE (bs40.drop 4) 0) := by
          rw [hd4, AtomSep.Pure.leBytes128_word128OfBytesLE (by simp [hbsPt24]),
              AtomSep.Pure.leBytes128_word128OfBytesLE (by simp [hbsPt24, hpad16])]
          simp [List.take_append_of_le_length (by simp [hbsPt24] : 16 ≤ (bsPt24.drop 4).length)]
        simpa [AtomSep.Pure.word128OfBytesLE_leBytes128] using congrArg (fun l => word128OfBytesLE l 0) hle
      have hw16 : word32OfBytesLE (bsPt24.drop 20) 0 = word32OfBytesLE ((bs40.drop 4).drop 16) 0 := by
        have hle : leBytes32 (word32OfBytesLE (bsPt24.drop 20) 0) =
            leBytes32 (word32OfBytesLE ((bs40.drop 4).drop 16) 0) := by
          rw [hd4, List.drop_append_of_le_length (by simp [hbsPt24]), List.drop_drop]; simp only [Nat.reduceAdd]
          rw [AtomSep.Pure.leBytes32_word32OfBytesLE (by simp [hbsPt24]),
              AtomSep.Pure.leBytes32_word32OfBytesLE (by simp [hbsPt24, hpad16])]
          simp [List.take_append_of_le_length (by simp [hbsPt24] : 4 ≤ (bsPt24.drop 20).length)]
        simpa [AtomSep.Pure.word32OfBytesLE_leBytes32] using congrArg (fun l => word32OfBytesLE l 0) hle
      dsimp only [ptsToU128] at hp16; rw [hp16, hw0, hw16]
      simpa only [ptsToU32, ptsToU128, BitVec.add_assoc, BitVec.reduceAdd] using
        words36_of_16_4_16 (spF + 0x5a0#64) (bs := bs40.drop 4) (by simp [hl40])
    refine reaches_apply_sub (Entails.of_eq hw36_5a0) (by simp only [sepConj_assoc]; sep_frame; exact Entails.rfl)
      (reaches_forget_ptsTo_len (spF + 0x2b4#64) (bs := leBytes128 (word128OfBytesLE (bsPt24.drop 4) 0)) 16 rfl
        (by dsimp (config := { failIfUnchanged := false }) only [ptsToU128]; sep_frame; exact Entails.rfl)
        (reaches_forget_ptsTo_len (spF + 0x2b0#64) (bs := leBytes32 (word32OfBytesLE bsPt24 0)) 4 rfl
          (by dsimp (config := { failIfUnchanged := false }) only [ptsToU32]; sep_frame; exact Entails.rfl)
          (reaches_forget_ptsTo_len (spF + 0x2c4#64) (bs := leBytes32 (word32OfBytesLE (bsPt24.drop 20) 0)) 4 rfl
            (by sep_frame; exact Entails.rfl) ?_)))
    sym_steps 1; sym_branch _hpv_len0
    exit_place_off baseAddr ctx (offS + 0xc0)
    refine reaches_with_place_n decBlk24d4Atom baseAddr (offS + 0xc0) 0x00 hdeps.no_veneers hdeps.blk24d4
      (by simp) fun hsubD hvenD => ?_
    have _ := hsubD; have _ := hvenD decBlk24d4Atom.id 0x18
    sym_steps 1; sym_branch hpv0
    · exit_place_off baseAddr ctx (offS + 0xdc)
      sym_bind_regs rF
      have hc0 : prevCap = 0 := (ofNat64_eq_zero_iff (n := prevCap) (by omega)).mp hpv0
      subst hc0; simp only [↓reduceIte]
      rw [← ptsToU64_pair_eq (spF + 0x148#64)]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
      refine reaches_forget_vecHdr24 (spF + 0x140#64) _ _ _
        (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      merge_seg (spF + 0x140#64) [24, 344, 4, 16, 4, 0x38]
      exact Reaches.mono_pre (by sep_cancel) (h24f0 rF rfl rfl rfl (simdV10To15Eq_upd hs1))
    · have hc_ne : prevCap ≠ 0 := fun h0 => by subst h0; simp at hpv0
      simp only [hc_ne, ↓reduceIte, emp_sepConj]; have _ := hpvNe
      have hmul24 : ((BitVec.ofNat 64 prevCap + (BitVec.ofNat 64 prevCap <<< 1)) <<< 3) =
          BitVec.ofNat 64 (24 * prevCap) := by
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_add, BitVec.toNat_shiftLeft, ofNat64_toNat (n := prevCap) (by omega),
          ofNat64_toNat (n := 24 * prevCap) (by omega)]; omega
      sym_steps 4; rw [hmul24]
      sym_call (liftPlaceSymOk decBlk24d4Atom (baseAddr + BitVec.ofNat 64 (offS + 0xc0))
        (dealloc_no_refund_in_rt_ctx m prevBuf (24 * prevCap) pa sa hdeps.runtime hdeps.rt hdeps.m_ctx))
      have hs2 := simdV10To15Eq_step (simdV10To15Eq_upd hs1) ‹CalleeSavedPreserved _ _›
      exit_place_off baseAddr ctx (offS + 0xdc)
      sym_bind_regs rF
      rw [← ptsToU64_pair_eq (spF + 0x148#64)]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
      refine reaches_forget_vecHdr24 (spF + 0x140#64) _ _ _
        (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      merge_seg (spF + 0x140#64) [24, 344, 4, 16, 4, 0x38]
      exact Reaches.mono_pre (by sep_cancel) (h24f0 rF rfl rfl rfl (simdV10To15Eq_upd hs2))

private theorem dec_happy_set_state_and_rik_07bc {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {abortPre : SepProp}
    (hdeps : DecryptHappyDeps onExit pl ctx m)
    (hproto : CliExtProtocol onExit pl ctx m F K pops abortPre)
    {rb0 rb : MachineRegs} {spF : BitVec 64} {rem pa sa : Nat}
    {sretPtr smPtr remotePtr localPtr sessPtr idPtr : BitVec 64} {msgVer32 : BitVec 32}
    {sd sd'' : ProtoSessionData} {pt : List (BitVec 8)} {remoteIk : IdentityKey}
    {Frame : SepProp} {post : BitVec 64 → SepProp}
    (hsp_al : spF.toNat % 16 = 0) (hf_bnd : spF.toNat + 3856 ≤ 2 ^ 64)
    (hrem : max (160 + m.freeStackNeed) pops.callStack ≤ rem)
    (hallow_set : pops.allowSetSessionState)
    (hrik_ne : ¬ sd''.remoteIdentityPublic.isEmpty)
    (hrik_dec : decodeIdentityKey sd''.remoteIdentityPublic = .ok remoteIk)
    (hrik_63 : sd''.remoteIdentityPublic.length < 2 ^ 63)
    (hsp : rb.sp = spF) (hx27 : rb.x27 = sretPtr) (hx28 : rb.x28 = spF + 0xc0#64)
    (hsimd : SimdV10To15Eq rb0 rb)
    (hk : ∀ rOut : MachineRegs, rOut.sp = spF → rOut.x0 = idPtr →
      rOut.x8 = pl.atomAddr identityStoreVtAtom.id → rOut.x19 = spF + 0x2c8#64 →
      rOut.x22 = spF + 0x2b4#64 → rOut.x27 = sretPtr → rOut.x28 = spF + 0xc0#64 →
      SimdV10To15Eq rb0 rOut →
      Reaches onExit (pl.atomAddr decryptSignalAtom.id + 0x201c#64)
        (ctx ∗ regsOwn rOut ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 48 ∗
          ptsToUninit spF 0xc0 ∗ DecArgSlots spF pl smPtr remotePtr localPtr sessPtr idPtr ∗
          RustVecVecU8Own m.Block (spF + 0x140#64) .full [] ∗
          SessionStructureOwn m.Block (spF + 0x158#64) .full sd'' ∗
          RustVecU8Own m.Block (spF + 0x2b0#64) .full pt ∗
          IdentityKeyAt (spF + 0x2c8#64) .full remoteIk ∗
          ptsToUninit (spF + 0x2e8#64) 0x18 ∗ DecWakerCtx spF pl ∗ ptsToUninit (spF + 0x318#64) 8 ∗
          ptsToUninit (spF + 0x320#64) 0xb80 ∗ DecSavedRegs (spF + 0xea0#64) rb0 ∗
          m.Heap pa sa ∗ Frame) post) :
    Reaches onExit (pl.atomAddr decryptSignalAtom.id + 0x07bc#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 48 ∗
        DecSpillSlots spF sretPtr localPtr smPtr msgVer32 ∗
        DecArgSlots spF pl smPtr remotePtr localPtr sessPtr idPtr ∗
        RustVecVecU8Own m.Block (spF + 0x140#64) .full [] ∗
        SessionStructureOwn m.Block (spF + 0x158#64) .full sd ∗
        ptsToUninit (spF + 0x2b0#64) 0x50 ∗ DecWakerCtx spF pl ∗ ptsToUninit (spF + 0x318#64) 8 ∗
        ptsToUninit (spF + 0x320#64) 0x1b0 ∗ PollReadyVecResultOwn m.Block (spF + 0x4d0#64) (some pt) ∗
        ptsToUninit (spF + 0x500#64) 0xd0 ∗ DecClosureEnv spF smPtr remotePtr ∗
        DecSpeVecOwn m.Block spF false ∗ ptsToUninit (spF + 0x610#64) 0x6b0 ∗
        SessionStructureOwn m.Block (spF + 0xcc0#64) .full sd'' ∗ ptsToUninit (spF + 0xe18#64) 0x88 ∗
        DecSavedRegs (spF + 0xea0#64) rb0 ∗ m.Heap pa sa ∗ Frame) post := by
  have _ : 160 + m.freeStackNeed ≤ rem := by omega
  have _ : pops.callStack ≤ rem := by omega
  refine reaches_forget_decSpillSlots spF sretPtr localPtr smPtr msgVer32 (by sep_frame; exact Entails.rfl)
    (reaches_forget_decClosureEnv spF smPtr remotePtr (by sep_frame; exact Entails.rfl) ?_)
  merge_seg (spF + 0x500#64) [0xd0, 0x28]
  split_seg (spF + 0x610#64) [344, 0x558]
  sep_rw [reloc_sessionStructure m.Block .full sd'' (spF + 0xcc0#64) (spF + 0x610#64) (by bv_omega)]
  sym_open_inv as ⟨raw344, hraw344⟩
  have hrec_in : (RustVecVecU8Own m.Block (spF + 0x140#64) .full [] ∗
      SessionStructureOwn m.Block (spF + 0x158#64) .full sd) ⊢
      SessionRecordRawOwn m.Block (spF + 0x140#64) .full [] (some sd) := by
    dsimp only [SessionRecordRawOwn]; delta OptSessionStructureOwn
    rw [pure_eq_emp (by bv_omega : (spF + 0x140#64).toNat + 368 ≤ 2 ^ 64), emp_sepConj,
        show (spF + 0x140#64) + 0x18#64 = spF + 0x158#64 by bv_omega]; exact Entails.rfl
  refine reaches_apply_sub hrec_in (by sep_frame; exact Entails.rfl) ?_
  refine reaches_with_decSub_n decWin07bcAtom 0x07bc 0x000 hdeps.no_veneers hdeps.code_dec
    decWin07bcAtom_ok rfl fun hsub hven => ?_
  have _ := hsub; have _ := hven decWin07bcAtom.id 0x0c; have _ := hven decWin07bcAtom.id 0x18
  have _ := hsp_al
  have hr0 : rb = { rb with sp := spF, x27 := sretPtr, x28 := spF + 0xc0#64 } := by
    cases rb; dsimp only at hsp hx27 hx28 ⊢; rw [hsp, hx27, hx28]
  rw [hr0]; sym_steps 3
  have _ : raw344.length < 2 ^ 63 := by omega
  have _ : (spF + 0x610#64).toNat + raw344.length ≤ 2 ^ 64 := by rw [hraw344]; bv_omega
  have _ : (spF + 0xcc0#64).toNat + raw344.length ≤ 2 ^ 64 := by rw [hraw344]; bv_omega
  rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 344#64) = BitVec.ofNat 64 raw344.length by
    rw [hraw344]; decide]
  sym_call (liftDecSymOk decWin07bcAtom 0x07bc (hdeps.memcpy .full raw344))
  have hs1 := simdV10To15Eq_step hsimd ‹CalleeSavedPreserved _ _›
  sep_rw [sepImp_mp_swap (ptsTo (spF + 0x610#64) .full raw344)
    (SessionStructureOwn m.Block (spF + 0x610#64) .full sd'')]
  refine reaches_forget_ptsTo_len (spF + 0xcc0#64) 344 hraw344 (by sep_frame; exact Entails.rfl) ?_
  sym_steps 2; rw [show spF + BitVec.ofNat 64 (192 + 128) = spF + 0x140#64 by bv_omega]
  sym_call (liftDecSymOk decWin07bcAtom 0x07bc
    (hproto.session_record_set_state_ok hallow_set (spF + 0x140#64) (spF + 0x610#64) [] (some sd) sd'' pa sa))
  have hs2 := simdV10To15Eq_step hs1 ‹CalleeSavedPreserved _ _›
  sym_steps 2; exit_dec_sub pl ctx 0x1ec4#64; sym_bind_regs r1ec4
  dsimp only [SessionRecordRawOwn]; sym_open_inv as ⟨_⟩
  rw [show (spF + 0x140#64) + 0x18#64 = spF + 0x158#64 by bv_omega]
  delta OptSessionStructureOwn
  merge_seg (spF + 0x610#64) [344, 0x558, 344, 0x88]
  dsimp only [DecSpeVecOwn]
  refine reaches_with_decSub_n decWin1e08Atom 0x1e08 0x0bc hdeps.no_veneers hdeps.code_dec
    decWin1e08Atom_ok rfl fun hsubS _ => ?_
  have _ := hsubS
  sym_steps 2; sym_branch _hlen0; sym_steps 1; sym_branch _hcap0
  exit_dec_sub pl ctx 0x1f88#64; sym_bind_regs r1f88
  refine reaches_forget_u64 (spF + 0x5f8#64) 0#64 (by sep_frame; exact Entails.rfl)
    (reaches_forget_u64 (spF + 0x600#64) 8#64 (by sep_frame; exact Entails.rfl)
      (reaches_forget_u64 (spF + 0x608#64) 0#64 (by sep_frame; exact Entails.rfl) ?_))
  merge_seg (spF + 0x500#64) [0xf8, 8, 8, 8]
  unfold PollReadyVecResultOwn; dsimp only; sym_open_inv as ⟨tail16, _, htail16⟩
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sep_rw [reloc_vecU8 m.Block .full pt (spF + 0x4d8#64) (spF + 0x2b0#64) (by bv_omega)]
  sym_open_inv as ⟨bsPt24, hbsPt24⟩
  have hpt_sp := split_ptsTo_24_u32_u128_u32 (spF + 0x4d8#64) hbsPt24
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpt_sp
  split_seg (spF + 0x320#64) [0x190, 16, 4, 12]
  split_seg (spF + 0x2b0#64) [4, 16, 4, 32, 0x18]
  split_seg (spF + 0x610#64) [56, 0x678, 16, 16, 0x1c0]
  rw [hpt_sp]
  refine reaches_with_decSub_n decWin1e08Atom 0x1e08 0x180 hdeps.no_veneers hdeps.code_dec
    decWin1e08Atom_ok rfl fun hsubE _ => ?_
  have _ := hsubE; sym_steps 7; sym_branch _hneg2; exit_dec_sub pl ctx 0x1fa8#64
  sep_rw [sessionStructure_peek_cap (block := m.Block) (spF + 0x158#64) sd'']
  sym_open_inv as ⟨ssCap, ssRest, hss63⟩
  refine reaches_with_decSub_n decWin1fa8Atom 0x1fa8 0x000 hdeps.no_veneers hdeps.code_dec
    decWin1fa8Atom_ok rfl fun hsubF hvenF => ?_
  have _ := hsubF; have _ := hvenF decWin1fa8Atom.id 0x30
  sym_steps 9; sym_branch hss_neg1
  · exact False.elim (ss_cap_ne_neg1 hss63 (beq_iff_eq.mp hss_neg1))
  · sep_rw [sepImp_mp_swap (ptsToU64 (spF + 0x158#64) .full (BitVec.ofNat 64 ssCap) ∗ ssRest)
      (SessionStructureOwn m.Block (spF + 0x158#64) .full sd'')]
    sym_steps 2; rw [show spF + BitVec.ofNat 64 (192 + 152) = spF + 0x158#64 by bv_omega]
    sym_call (liftDecSymOk decWin1fa8Atom 0x1fa8
      (hproto.session_state_remote_ik_ok (spF + 0x610#64) (spF + 0x158#64) .full sd''))
    have hs4 := simdV10To15Eq_step (simdV10To15Eq_upd (simdV10To15Eq_upd hs2))
      ‹CalleeSavedPreserved _ _›
    rw [hrik_dec]
    dsimp only [LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout.RemoteIkResultOwn, Except.map]
    sym_open_inv as ⟨pad22, _, hpad22⟩; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    dsimp only [IdentityKeyAt, PublicKeyAt, List.Vector.toList]; sym_open_inv as ⟨_⟩
    rw [dec_rik_split_128 (spF + 0x612#64) remoteIk]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    rw [decArgSlots_u64 spF pl smPtr remotePtr localPtr sessPtr idPtr]
    sep_rw [Entails.of_eq (ptsToU64_pair_eq (spF + 0x128#64) idPtr (pl.atomAddr identityStoreVtAtom.id))]
    sym_steps 2; sym_branch _htag; sym_steps 6; sym_branch _hzero; sym_steps 6
    exit_dec_sub pl ctx 0x201c#64; sym_bind_regs rOut
    rw [← ptsToU64_pair_eq (spF + 0x128#64)]
    refine reaches_apply_sub (Entails.of_eq (decArgSlots_u64 spF pl smPtr remotePtr localPtr sessPtr idPtr).symm)
      (by dsimp only [ptsToU64]; simp only [sepConj_assoc]; sep_frame; exact Entails.rfl) ?_
    rw [← ptsToU128_pair_eq (spF + 0x2c8#64)]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    refine reaches_apply_sub (dec_rik_pack_128 (spF + 0x2c8#64) remoteIk (by bv_omega))
      (by dsimp only [ptsToU128]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl)
      (reaches_apply_sub (Entails.trans (sepConj_mono_left _ (dec_pt24_pack (spF + 0x2b0#64) hbsPt24))
          (sepImp_mp_swap (ptsTo (spF + 0x2b0#64) .full bsPt24)
            (RustVecU8Own m.Block (spF + 0x2b0#64) .full pt)))
        (by dsimp only [ptsToU32, ptsToU128]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_)
    refine dec_rik_forget_320 (spF := spF) (bsPt24 := bsPt24) (remoteIk := remoteIk) htail16 hpad22
      (by sep_frame; exact Entails.rfl) ?_
    exact Reaches.mono_pre (by sep_perm)
      (hk rOut rfl rfl rfl rfl rfl rfl rfl (simdV10To15Eq_upd hs4))

private theorem dec_happy_trust_save_store_201c {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    {baseAddr : BitVec 64} {offT offS : Nat}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortPre : SepProp}
    (hdeps : DecHappyCoreDeps onExit pl ctx m baseAddr offT offS)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    {rb0 r0 : MachineRegs} {rem pa sa paOrig saOrig : Nat}
    {sretPtr smPtr remotePtr localPtr sessPtr idPtr : BitVec 64} {dqR dqFs : Dfrac}
    {entries : FsPath → Option FsEntry} {rName : List (BitVec 8)} {rDev : BitVec 8}
    {chIdOwn chIdPeers chSess : DirChanges} {serBs : List (BitVec 8)}
    {sd'' : ProtoSessionData} {pt : List (BitVec 8)} {remoteIk : IdentityKey} {Frame Out : SepProp}
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3856 ≤ rb0.sp.toNat)
    (hrem : 96 + m.mallocStackNeed + m.freeStackNeed + sops.pollStack ≤ rem)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hid_80 : idPtr.toNat + 80 ≤ 2 ^ 64) (hrName_le : rName.length ≤ 8180)
    (hdvr_id : DirValidRead entries identitiesDirBytes chIdPeers rName)
    (hch_peers : chIdPeers.length ≤ 64) (hch_sess : chSess.length ≤ 64)
    (hser_bnd : sops.sessSerBounded [] (some sd''))
    (hpeer : evalPeerIdentity entries chIdPeers rName = some (some remoteIk))
    (hsess_enc : sops.sessEnc [] (some sd'') = some serBs)
    (hpa : 3 * 2165000 + 2 * sops.pollPhys + sops.sessPollPhys ≤ pa)
    (hsa : 3 * 128 + 2 * sops.pollSlots + sops.sessPollSlots ≤ sa)
    (hpa_orig : paOrig ≤ pa - (3 * 2165000 + 2 * sops.pollPhys + sops.sessPollPhys))
    (hsa_orig : saOrig ≤ sa - (3 * 128 + 2 * sops.pollSlots + sops.sessPollSlots))
    (s_sp : r0.sp = rb0.sp - 3856#64) (s_0 : r0.x0 = idPtr)
    (s_8 : r0.x8 = pl.atomAddr identityStoreVtAtom.id)
    (s_19 : r0.x19 = (rb0.sp - 3856#64) + 0x2c8#64)
    (s_22 : r0.x22 = (rb0.sp - 3856#64) + 0x2b4#64)
    (s_27 : r0.x27 = sretPtr) (s_28 : r0.x28 = (rb0.sp - 3856#64) + 0xc0#64)
    (hs0 : SimdV10To15Eq rb0 r0)
    (hwand : ∀ pa' sa', paOrig ≤ pa' → saOrig ≤ sa' →
      PollReadyVecResultOwn m.Block sretPtr (some pt) ∗ CliAddressRef m.Block remotePtr dqR rName rDev ∗
        DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗
        DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full
          (dirUpsert chIdPeers rName remoteIk.publicKey.serialize) ∗
        DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full
          (dirUpsert chSess (addressTextBytes rName rDev) serBs) ∗
        openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa' sa' ∗ Frame ⊢ Out) :
    let spF := rb0.sp - 3856#64
    Reaches onExit (baseAddr + BitVec.ofNat 64 offT)
      (ctx ∗ regsOwn r0 ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 48 ∗
        ptsToUninit spF 0xc0 ∗ DecArgSlots spF pl smPtr remotePtr localPtr sessPtr idPtr ∗
        RustVecVecU8Own m.Block (spF + 0x140#64) .full [] ∗
        SessionStructureOwn m.Block (spF + 0x158#64) .full sd'' ∗
        RustVecU8Own m.Block (spF + 0x2b0#64) .full pt ∗
        IdentityKeyAt (spF + 0x2c8#64) .full remoteIk ∗
        ptsToUninit (spF + 0x2e8#64) 0x18 ∗ DecWakerCtx spF pl ∗ ptsToUninit (spF + 0x318#64) 8 ∗
        ptsToUninit (spF + 0x320#64) 0xb80 ∗ DecSavedRegs (spF + 0xea0#64) rb0 ∗
        CliAddressRef m.Block remotePtr dqR rName rDev ∗
        DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗
        DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
        DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
        openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa sa ∗ Frame)
      (DecExitPost rb0 rem Out) := by
  intro spF; have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have hs610_al : (spF + 0x610#64).toNat % 8 = 0 := by dsimp only [spF]; bv_omega
  have hs610_48 : (spF + 0x610#64).toNat + 48 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hpc32 := mallocPhysCost_le_linear 32; have hsc32 := mallocSlotsCost_le_const 32
  split_seg (spF + 0x2e8#64) [8, 8, 8]
  split_seg (spF + 0x320#64) [0x1f0, 16, 16, 4, 0xdc, 48, 0x860]
  rw [decArgSlots_u64 spF pl smPtr remotePtr localPtr sessPtr idPtr]
  refine reaches_pers_extract (vt_slot_is_trusted_id_n hdeps.vt_stores) ?_; sym_open_inv as ⟨_⟩
  refine reaches_with_place_n decBlk201cAtom baseAddr offT 0x00 hdeps.no_veneers hdeps.blk201c
    (by simp) fun hsub _ => ?_
  have _ := hsub
  have hr0 : r0 = { r0 with
      sp := spF, x0 := idPtr, x8 := pl.atomAddr identityStoreVtAtom.id,
      x19 := spF + 0x2c8#64, x22 := spF + 0x2b4#64, x27 := sretPtr, x28 := spF + 0xc0#64 } := by
    cases r0; dsimp only at s_sp s_0 s_8 s_19 s_22 s_27 s_28 ⊢; rw [s_sp, s_0, s_8, s_19, s_22, s_27, s_28]
  rw [hr0]; sym_steps 4; sym_step; sym_bind_regs rCallT
  (apply reaches_clean_ctx ctx; (case h => infer_instance); (case hdup => sep_cancel))
  refine reaches_blr_call (rb := rCallT) (cap := rem)
    (nextPc := baseAddr + BitVec.ofNat 64 (offT + 0x14))
    (hs.is_trusted_id_ok idPtr remotePtr (spF + 0x2c8#64) 1#8 pa sa) hspF_al
    (by dsimp only [rCallT]; exact place_ret_eq pl decBlk201cAtom baseAddr offT 0x14 (offT + 0x14))
    (by dsimp only [isTrustedIdentitySpec]; omega)
    (by dsimp only [isTrustedIdentitySpec]
        rw [show rCallT.sp = spF from rfl, pure_eq_emp ⟨rfl, rfl, rfl, rfl, by omega, by omega⟩, emp_sepConj]
        sep_frame; exact Entails.rfl)
    fun rRetT1 hcsT1 => ?_
  rw [show rCallT.sp = spF from rfl]; dsimp only [isTrustedIdentitySpec]; sym_open_inv as ⟨hvtT⟩
  refine reaches_pers_extract hs.vt_is_trusted_id ?_; dsimp only [DynFutureVtableLoaded]
  sym_open_inv as ⟨_⟩
  refine reaches_with_place_n decBlk201cAtom baseAddr offT 0x14 hdeps.no_veneers hdeps.blk201c
    rfl fun hsub2 _ => ?_
  have _ := hsub2; have t1_sp := hcsT1.sp_eq; have t1_19 := hcsT1.x19_eq
  have t1_22 := hcsT1.x22_eq; have t1_27 := hcsT1.x27_eq; have t1_28 := hcsT1.x28_eq
  have hrT1 : rRetT1 = { rRetT1 with sp := spF, x1 := pl.atomAddr isTrustedIdentityFutVtAtom.id } := by
    cases rRetT1; dsimp only [rCallT] at t1_sp hvtT ⊢; rw [t1_sp, hvtT]
  rw [hrT1]; sym_steps 5; sym_step; sym_bind_regs rPollT
  (apply reaches_clean_ctx ctx; (case h => infer_instance); (case hdup => sep_cancel))
  refine reaches_blr_call (rb := rPollT) (cap := rem)
    (nextPc := baseAddr + BitVec.ofNat 64 (offT + 0x2c))
    (hs.poll_is_trusted_id_ok (spF + 0x610#64) rRetT1.x0 idPtr remotePtr (spF + 0x2c8#64) 1#8
      .full dqR .full dqFs entries chIdPeers rName rDev remoteIk
      (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32))
    hspF_al (by dsimp only [rPollT]; exact place_ret_eq pl decBlk201cAtom baseAddr offT 0x2c (offT + 0x2c))
    (by dsimp only [isTrustedIdentityPollSpec]; omega)
    (by dsimp only [isTrustedIdentityPollSpec]
        rw [show rPollT.sp = spF from rfl,
            pure_eq_emp ⟨rfl, rfl, hs610_al, hs610_48, hid_80, hrName_le, hdvr_id, by omega, by omega⟩,
            emp_sepConj]
        sep_frame; exact Entails.rfl)
    fun rRetT2 hcsT2 => ?_
  rw [show rPollT.sp = spF from rfl]; dsimp only [isTrustedIdentityPollSpec]
  rw [hpeer]; dsimp only [Option.map]; simp only [beq_self_eq_true]
  sym_open_inv as ⟨paT, saT, hpaT, hsaT⟩
  rw [pollReadyBool_some]; sym_open_inv as ⟨tail39, _, htail39⟩
  rcases tail39 with _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, rest36⟩⟩⟩
  · simp at htail39
  · simp at htail39
  · simp at htail39
  · have hl36 : rest36.length = 36 := by simp at htail39; omega
    have h618_sp : (ptsToU8 ((spF + 0x610#64) + 8#64) .full 1#8 ∗
        ptsTo ((spF + 0x610#64) + 9#64) .full (b1 :: b2 :: b3 :: rest36)) =
        (ptsToU8 (spF + 0x618#64) .full 1#8 ∗ ptsTo (spF + 0x619#64) .full [b1, b2] ∗
          ptsToU8 (spF + 0x61b#64) .full b3 ∗ Words36At (spF + 0x61c#64) rest36) := by
      dsimp only [ptsToU8]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      apply congrArg (AtomSep.sepConj _)
      change ptsTo (spF + 1561#64) .full ([b1, b2] ++ ([b3] ++ rest36)) = _
      rw [ptsTo_append (dq := .full) (by simp [hl36]),
          ptsTo_append (dq := .full) (by simp [hl36])]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]
      rw [ptsTo_eq_words36 (spF + 1564#64) hl36]
    change _ ∧ _ at *
    refine reaches_apply_sub (Entails.of_eq h618_sp)
      (by simp only [sepConj_assoc]; sep_frame; exact Entails.rfl) ?_
    have t2_sp := hcsT2.sp_eq; have t2_19 := hcsT2.x19_eq; have t2_22 := hcsT2.x22_eq
    have t2_27 := hcsT2.x27_eq; have t2_28 := hcsT2.x28_eq
    dsimp only [rPollT, rCallT] at t1_19 t1_22 t1_27 t1_28 t2_sp t2_19 t2_22 t2_27 t2_28
    have hrT2 : rRetT2 = { rRetT2 with
        sp := spF, x19 := spF + 0x2c8#64, x22 := spF + 0x2b4#64, x27 := sretPtr, x28 := spF + 0xc0#64 } := by
      cases rRetT2; dsimp only at t2_sp t2_19 t2_22 t2_27 t2_28 ⊢
      rw [t2_sp, t2_19, t1_19, t2_22, t1_22, t2_27, t1_27, t2_28, t1_28]
    have hs_t2 := simdV10To15Eq_step (simdV10To15Eq_upd (simdV10To15Eq_step (simdV10To15Eq_upd hs0) hcsT1)) hcsT2
    refine reaches_with_place_n decBlk201cAtom baseAddr offT 0x2c hdeps.no_veneers hdeps.blk201c
      rfl fun hsub3 _ => ?_
    have _ := hsub3; rw [hrT2]; sym_steps 2; sym_branch _hne3
    exit_place_off baseAddr ctx (offT + 0x10c)
    refine reaches_pers_extract hs.vt_is_trusted_id ?_; dsimp only [DynFutureVtableLoaded]
    sym_open_inv as ⟨_⟩
    dsimp only [Words36At]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    refine reaches_with_place_n decWin2128Atom baseAddr (offT + 0x10c) 0x00 hdeps.no_veneers hdeps.blk2128
      (by simp) fun hsub4 _ => ?_
    have _ := hsub4; sym_steps 13
    exit_place_off baseAddr ctx (offT + 0x140)
    sym_bind_regs rPreT
    refine opt_drop_x20_at_n decWin2128Atom (offT + 0x10c) 0x34 (offT + 0x140) (offT + 0x14c)
      rPreT rem hdeps.no_veneers hdeps.blk2128 (by rfl_kernel) (by omega) (by omega)
      hs.fut_drop_noop_ok hspF_al rfl
      (by rw [show rPreT.sp = spF from rfl]; sep_frame; exact Entails.rfl) fun rDT hcsDT => ?_
    rw [show rPreT.sp = spF from rfl]
    refine reaches_forget_boxed32Trust rRetT1.x0 idPtr remotePtr (spF + 0x2c8#64) 1#8 1#8
      (by sep_frame; exact Entails.rfl) fun hfutT_ne => ?_
    have _ := hfutT_ne
    refine reaches_with_place_n decWin2128Atom baseAddr (offT + 0x10c) 0x40 hdeps.no_veneers hdeps.blk2128
      (congrArg (BitVec.ofNat 64) (by omega)) fun hsub5 hven5 => ?_
    have _ := hsub5; have _ := hven5 decWin2128Atom.id 0x050; have _ : m.freeStackNeed ≤ rem := by omega
    have hrDT : rDT = { rDT with
        sp := spF, x19 := spF + 0x2c8#64, x20 := rRetT1.x0, x21 := 1#64,
        x22 := spF + 0x2b4#64, x25 := resultOkNeg2Word, x26 := pl.atomAddr isTrustedIdentityFutVtAtom.id,
        x27 := sretPtr, x28 := spF + 0xc0#64 } := by
      have p0 := hcsDT.sp_eq; have p19 := hcsDT.x19_eq; have p20 := hcsDT.x20_eq
      have p21 := hcsDT.x21_eq; have p22 := hcsDT.x22_eq; have p25 := hcsDT.x25_eq
      have p26 := hcsDT.x26_eq; have p27 := hcsDT.x27_eq; have p28 := hcsDT.x28_eq
      cases rDT; dsimp only [rPreT] at p0 p19 p20 p21 p22 p25 p26 p27 p28 ⊢
      rw [p0, p19, p20, p21, p22, p25, p26, p27, p28]; rfl
    rw [hrDT]; sym_steps 1; sym_branch _hsz32; sym_steps 2
    sym_call (liftPlaceSymOk decWin2128Atom (baseAddr + BitVec.ofNat 64 (offT + 0x10c))
      (dealloc_no_refund_in_rt_ctx m rRetT1.x0 32 paT saT hdeps.runtime hdeps.rt hdeps.m_ctx))
    have hsD := simdV10To15Eq_step (simdV10To15Eq_step (simdV10To15Eq_upd hs_t2) hcsDT)
      ‹CalleeSavedPreserved _ _›
    sym_steps 1; sym_branch _hneg2; sym_branch _htbz1
    exit_place_off baseAddr ctx (offT + 0x16c)
    refine reaches_forget_u64 (spF + 0x2f0#64) _ (by sep_frame; exact Entails.rfl)
      (reaches_forget_u64 (spF + 0x2f8#64) _ (by sep_frame; exact Entails.rfl)
        (reaches_forget_words36 (spF + 0x510#64) (bs := rest36) hl36
          (by dsimp only [Words36At, ptsToU32, ptsToU128]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl)
          (reaches_forget_u64 (spF + 0x610#64) resultOkNeg2Word (by sep_frame; exact Entails.rfl)
            (reaches_forget_u8 (spF + 0x618#64) 1#8 (by sep_frame; exact Entails.rfl)
              (reaches_forget_ptsTo_len (spF + 0x619#64) 2 rfl (by sep_frame; exact Entails.rfl)
                (reaches_forget_u8 (spF + 0x61b#64) b3 (by sep_frame; exact Entails.rfl)
                  (reaches_forget_words36 (spF + 0x61c#64) (bs := rest36) hl36
                    (by dsimp only [Words36At, ptsToU32, ptsToU128]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_)))))))
    merge_seg (spF + 0x320#64) [0x1f0, 36, 0xdc, 8, 1, 2, 1, 36, 0x860]
    split_seg (spF + 0x320#64) [0x220, 16, 16, 4, 12, 36, 0x7c, 48, 0x860]
    (apply reaches_clean_ctx ctx; (case h => infer_instance); (case hdup => sep_cancel))
    refine reaches_pers_extract (vt_slot_save_identity_n hdeps.vt_stores) ?_; sym_open_inv as ⟨_⟩
    sep_rw [Entails.of_eq (ptsToU64_pair_eq (spF + 0x128#64) idPtr (pl.atomAddr identityStoreVtAtom.id))]
    refine reaches_with_place_n decWin2128Atom baseAddr (offT + 0x10c) 0x60 hdeps.no_veneers hdeps.blk2128
      (congrArg (BitVec.ofNat 64) (by omega)) fun hsub6 _ => ?_
    have _ := hsub6
    sym_steps 4; sym_step; sym_bind_regs rCall1
    (apply reaches_clean_ctx ctx; (case h => infer_instance); (case hdup => sep_cancel))
    refine reaches_blr_call (rb := rCall1) (cap := rem)
      (nextPc := baseAddr + BitVec.ofNat 64 (offT + 0x180))
      (hs.save_identity_ok idPtr remotePtr (spF + 0x2c8#64) paT saT) hspF_al
      (by dsimp only [rCall1]; exact place_ret_eq pl decWin2128Atom baseAddr (offT + 0x10c) 0x74 (offT + 0x180))
      (by dsimp only [saveIdentitySpec, boxed32Ptr3TraitSpec]; omega)
      (by dsimp only [saveIdentitySpec, boxed32Ptr3TraitSpec]
          rw [show rCall1.sp = spF from rfl, pure_eq_emp ⟨rfl, rfl, rfl, by omega, by omega⟩, emp_sepConj]
          sep_frame; exact Entails.rfl)
      fun rRet1 hcs1 => ?_
    rw [show rCall1.sp = spF from rfl]; dsimp only [saveIdentitySpec, boxed32Ptr3TraitSpec]
    sym_open_inv as ⟨hvt1⟩
    refine reaches_pers_extract hs.vt_save_identity ?_; dsimp only [DynFutureVtableLoaded]
    sym_open_inv as ⟨_⟩
    refine reaches_with_place_n decWin2128Atom baseAddr (offT + 0x10c) 0x74 hdeps.no_veneers hdeps.blk2128
      (congrArg (BitVec.ofNat 64) (by omega)) fun hsub6 _ => ?_
    have _ := hsub6; have h1_sp := hcs1.sp_eq; have h1_22 := hcs1.x22_eq
    have h1_27 := hcs1.x27_eq; have h1_28 := hcs1.x28_eq
    have hr1 : rRet1 = { rRet1 with sp := spF, x1 := pl.atomAddr saveIdentityFutVtAtom.id } := by
      cases rRet1; dsimp only [rCall1] at h1_sp hvt1 ⊢; rw [h1_sp, hvt1]
    rw [hr1]; sym_steps 5; sym_step; sym_bind_regs rPoll1
    (apply reaches_clean_ctx ctx; (case h => infer_instance); (case hdup => sep_cancel))
    refine reaches_blr_call (rb := rPoll1) (cap := rem)
      (nextPc := baseAddr + BitVec.ofNat 64 (offT + 0x198))
      (hs.poll_save_identity_ok (spF + 0x610#64) rRet1.x0 idPtr remotePtr (spF + 0x2c8#64) dqR .full dqFs
        entries chIdPeers rName rDev remoteIk (paT - mallocPhysCost 32) (saT - mallocSlotsCost 32))
      hspF_al (by dsimp only [rPoll1]; exact place_ret_eq pl decWin2128Atom baseAddr (offT + 0x10c) 0x8c (offT + 0x198))
      (by dsimp only [saveIdentityPollSpec]; omega)
      (by dsimp only [saveIdentityPollSpec]
          rw [show rPoll1.sp = spF from rfl,
              pure_eq_emp ⟨rfl, rfl, hs610_al, hs610_48, hid_80, hrName_le, hch_peers, hdvr_id, by omega, by omega⟩,
              emp_sepConj]
          sep_frame; exact Entails.rfl)
      fun rRet2 hcs2 => ?_
    rw [show rPoll1.sp = spF from rfl]; dsimp only [saveIdentityPollSpec]; rw [hpeer]; dsimp only
    sym_open_inv as ⟨pa1, sa1, hpa1, hsa1⟩; rw [pollReadyBool_some]; sym_open_inv as ⟨tail39', _, htail39'⟩
    have h618_rep : (ptsToU8 ((spF + 0x610#64) + 8#64) .full (if (remoteIk != remoteIk) then 1#8 else 0#8) ∗
        ptsTo ((spF + 0x610#64) + 9#64) .full tail39') =
        (ptsToU32 (spF + 0x618#64) .full (word32OfBytesLE (0#8 :: tail39') 0) ∗
          ptsToU128 (spF + 0x61c#64) .full (word128OfBytesLE ((0#8 :: tail39').drop 4) 0) ∗
          ptsToU128 (spF + 0x62c#64) .full (word128OfBytesLE ((0#8 :: tail39').drop 20) 0) ∗
          ptsToU32 (spF + 0x63c#64) .full (word32OfBytesLE ((0#8 :: tail39').drop 36) 0)) := by
      have hne_self : (remoteIk != remoteIk) = false := by simp
      rw [hne_self]; simp only [Bool.false_eq_true, ↓reduceIte]
      have ha := (ptsTo_append (addr := spF + 0x618#64) (dq := .full) (bs1 := [0#8]) (bs2 := tail39')
        (by simp [htail39'])).symm
      dsimp only [ptsToU8]
      simp only [BitVec.add_assoc, BitVec.reduceAdd, List.singleton_append, List.length_singleton] at ha ⊢
      rw [ha, ptsTo_40_eq_u32_words36 (spF + 0x618#64) (by simp [htail39'])]
      dsimp only [Words36At]; simp only [List.drop_drop, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]
    change _ ∧ _ at *
    refine reaches_apply_sub (Entails.of_eq h618_rep) (by simp only [sepConj_assoc]; sep_frame; exact Entails.rfl) ?_
    (apply reaches_clean_ctx ctx; (case h => infer_instance); (case hdup => sep_cancel))
    refine reaches_pers_extract hs.vt_save_identity ?_; dsimp only [DynFutureVtableLoaded]; sym_open_inv as ⟨_⟩
    refine reaches_with_place_n decWin2128Atom baseAddr (offT + 0x10c) 0x8c hdeps.no_veneers hdeps.blk2128
      (congrArg (BitVec.ofNat 64) (by omega)) fun hsub7 _ => ?_
    have _ := hsub7; have h2_sp := hcs2.sp_eq; have h2_22 := hcs2.x22_eq
    have h2_27 := hcs2.x27_eq; have h2_28 := hcs2.x28_eq
    dsimp only [rPoll1, rCall1] at h1_22 h1_27 h1_28 h2_sp h2_22 h2_27 h2_28
    have hr2 : rRet2 = { rRet2 with sp := spF, x22 := spF + 0x2b4#64, x27 := sretPtr, x28 := spF + 0xc0#64 } := by
      cases rRet2; dsimp only at h2_sp h2_22 h2_27 h2_28 ⊢
      rw [h2_sp, h2_22, h1_22, h2_27, h1_27, h2_28, h1_28]
    rw [hr2]; sym_steps 2; sym_branch _hne3
    exit_place_off baseAddr ctx (offT + 0x350)
    refine reaches_with_place_n decBlk236cAtom baseAddr (offT + 0x350) 0x00 hdeps.no_veneers hdeps.blk236c
      (by simp) fun hsub8 _ => ?_
    have _ := hsub8; sym_steps 11
    exit_place_off baseAddr ctx (offT + 0x37c)
    sym_bind_regs rPreD1
    have hs_chain1 := simdV10To15Eq_upd (simdV10To15Eq_upd
      (simdV10To15Eq_step (simdV10To15Eq_upd (simdV10To15Eq_step (simdV10To15Eq_upd hsD) hcs1)) hcs2))
    refine opt_drop_at_n decBlk236cAtom (offT + 0x350) 0x2c (offT + 0x37c) (offT + 0x388)
      rPreD1 rem hdeps.no_veneers hdeps.blk236c (by rfl_kernel) (by omega) (by omega)
      hs.fut_drop_noop_ok hspF_al rfl
      (by rw [show rPreD1.sp = spF from rfl]; sep_frame; exact Entails.rfl) fun rD1 hcsD1 => ?_
    rw [show rPreD1.sp = spF from rfl]
    refine reaches_forget_boxed32Ptr3 rRet1.x0 idPtr remotePtr (spF + 0x2c8#64) 1#8
      (by sep_frame; exact Entails.rfl) fun hfut1_ne => ?_
    have _ := hfut1_ne
    refine reaches_with_place_n decBlk236cAtom baseAddr (offT + 0x350) 0x38 hdeps.no_veneers hdeps.blk236c
      (congrArg (BitVec.ofNat 64) (by omega)) fun hsub9 hven9 => ?_
    have _ := hsub9; have _ := hven9 decBlk236cAtom.id 0x48
    have hrD1 : rD1 = { rD1 with
        sp := spF, x19 := rRet1.x0, x20 := pl.atomAddr saveIdentityFutVtAtom.id,
        x22 := spF + 0x2b4#64, x25 := resultOkNeg2Word, x27 := sretPtr, x28 := spF + 0xc0#64 } := by
      have p0 := hcsD1.sp_eq; have p19 := hcsD1.x19_eq; have p20 := hcsD1.x20_eq
      have p22 := hcsD1.x22_eq; have p25 := hcsD1.x25_eq; have p27 := hcsD1.x27_eq; have p28 := hcsD1.x28_eq
      cases rD1; dsimp only [rPreD1] at p0 p19 p20 p22 p25 p27 p28 ⊢
      rw [p0, p19, p20, p22, p25, p27, p28]
    rw [hrD1]; sym_steps 1; sym_branch _hsz32; sym_steps 2
    sym_call (liftPlaceSymOk decBlk236cAtom (baseAddr + BitVec.ofNat 64 (offT + 0x350))
      (dealloc_no_refund_in_rt_ctx m rRet1.x0 32 pa1 sa1 hdeps.runtime hdeps.rt hdeps.m_ctx))
    have hs_afterD1 := simdV10To15Eq_step (simdV10To15Eq_step hs_chain1 hcsD1) ‹CalleeSavedPreserved _ _›
    sym_steps 1; sym_branch _hneg2_ok
    rw [← ptsToU64_pair_eq (spF + 0x128#64)]
    sep_rw [Entails.of_eq (ptsToU64_pair_eq (spF + 0x118#64) sessPtr (pl.atomAddr sessionStoreVtAtom.id))]
    dsimp only [IdentityKeyAt, PublicKeyAt, List.Vector.toList]; sym_open_inv as ⟨_⟩
    refine reaches_forget_ptsTo_len (spF + 0x2c8#64) 32 remoteIk.publicKey.bytes.property (by sep_frame; exact Entails.rfl)
      (reaches_forget_u64 (spF + 0x2f0#64) _ (by sep_frame; exact Entails.rfl)
        (reaches_forget_u64 (spF + 0x2f8#64) _ (by sep_frame; exact Entails.rfl)
          (reaches_forget_ptsTo_len (spF + 0x540#64) 16 (bs := leBytes128 (word128OfBytesLE ((0#8 :: tail39').drop 4) 0)) rfl
            (by dsimp only [ptsToU128]; sep_frame; exact Entails.rfl)
            (reaches_forget_ptsTo_len (spF + 0x550#64) 16 (bs := leBytes128 (word128OfBytesLE ((0#8 :: tail39').drop 20) 0)) rfl
              (by sep_frame; exact Entails.rfl)
              (reaches_forget_ptsTo_len (spF + 0x560#64) 4 (bs := leBytes32 (word32OfBytesLE ((0#8 :: tail39').drop 36) 0)) rfl
                (by dsimp only [ptsToU32]; sep_frame; exact Entails.rfl)
                (reaches_forget_u64 (spF + 0x610#64) resultOkNeg2Word (by sep_frame; exact Entails.rfl)
                  (reaches_forget_ptsTo_len (spF + 0x618#64) 4 (bs := leBytes32 (word32OfBytesLE (0#8 :: tail39') 0)) rfl
                    (by sep_frame; exact Entails.rfl)
                    (reaches_forget_ptsTo_len (spF + 0x61c#64) 16 (bs := leBytes128 (word128OfBytesLE ((0#8 :: tail39').drop 4) 0)) rfl
                      (by sep_frame; exact Entails.rfl)
                      (reaches_forget_ptsTo_len (spF + 0x62c#64) 16 (bs := leBytes128 (word128OfBytesLE ((0#8 :: tail39').drop 20) 0)) rfl
                        (by sep_frame; exact Entails.rfl)
                        (reaches_forget_ptsTo_len (spF + 0x63c#64) 4 (bs := leBytes32 (word32OfBytesLE ((0#8 :: tail39').drop 36) 0)) rfl
                          (by sep_frame; exact Entails.rfl) ?_))))))))))
    merge_seg (spF + 0x610#64) [8, 4, 16, 16, 4]
    (apply reaches_clean_ctx ctx; (case h => infer_instance); (case hdup => sep_cancel))
    refine reaches_pers_extract (vt_slot_store_session_n hdeps.vt_stores) ?_; sym_open_inv as ⟨_⟩
    sym_steps 4; sym_step; sym_bind_regs rCall2
    (apply reaches_clean_ctx ctx; (case h => infer_instance); (case hdup => sep_cancel))
    refine reaches_blr_call (rb := rCall2) (cap := rem)
      (nextPc := baseAddr + BitVec.ofNat 64 (offT + 0x3b8))
      (hs.store_session_ok sessPtr remotePtr (spF + 0x140#64) pa1 sa1) hspF_al
      (by dsimp only [rCall2]; exact place_ret_eq pl decBlk236cAtom baseAddr (offT + 0x350) 0x68 (offT + 0x3b8))
      (by dsimp only [storeSessionSpec, boxed32Ptr3TraitSpec]; omega)
      (by dsimp only [storeSessionSpec, boxed32Ptr3TraitSpec]
          rw [show rCall2.sp = spF from rfl, show spF + BitVec.ofNat 64 (192 + 128) = spF + 0x140#64 by bv_omega,
              pure_eq_emp ⟨rfl, rfl, rfl, by omega, by omega⟩, emp_sepConj]; sep_frame; exact Entails.rfl)
      fun rRet3 hcs3 => ?_
    rw [show rCall2.sp = spF from rfl, show spF + BitVec.ofNat 64 (192 + 128) = spF + 0x140#64 by bv_omega]
    dsimp only [storeSessionSpec, boxed32Ptr3TraitSpec]; sym_open_inv as ⟨hvt2⟩
    refine reaches_pers_extract hs.vt_store_session ?_; dsimp only [DynFutureVtableLoaded]
    sym_open_inv as ⟨_⟩
    refine reaches_with_place_n decBlk236cAtom baseAddr (offT + 0x350) 0x68 hdeps.no_veneers hdeps.blk236c
      (congrArg (BitVec.ofNat 64) (by omega)) fun hsub10 _ => ?_
    have _ := hsub10; have h3_sp := hcs3.sp_eq; have h3_22 := hcs3.x22_eq
    have h3_27 := hcs3.x27_eq; have h3_28 := hcs3.x28_eq
    have hr3 : rRet3 = { rRet3 with sp := spF, x1 := pl.atomAddr storeSessionFutVtAtom.id } := by
      cases rRet3; dsimp only [rCall2] at h3_sp hvt2 ⊢; rw [h3_sp, hvt2]
    rw [hr3]; sym_steps 5; sym_step; sym_bind_regs rPoll2
    (apply reaches_clean_ctx ctx; (case h => infer_instance); (case hdup => sep_cancel))
    have hrec_in : (RustVecVecU8Own m.Block (spF + 0x140#64) .full [] ∗
        SessionStructureOwn m.Block (spF + 0x158#64) .full sd'') ⊢
        SessionRecordRawOwn m.Block (spF + 0x140#64) .full [] (some sd'') := by
      dsimp only [SessionRecordRawOwn]; delta OptSessionStructureOwn
      rw [pure_eq_emp (by dsimp only [spF]; bv_omega : (spF + 0x140#64).toNat + 368 ≤ 2 ^ 64), emp_sepConj,
          show (spF + 0x140#64) + 0x18#64 = spF + 0x158#64 by bv_omega]; exact Entails.rfl
    refine reaches_apply_sub hrec_in (by sep_frame; exact Entails.rfl) ?_
    refine reaches_blr_call (rb := rPoll2) (cap := rem)
      (nextPc := baseAddr + BitVec.ofNat 64 (offT + 0x3d0))
      (hs.poll_store_session_ok (spF + 0x610#64) rRet3.x0 sessPtr remotePtr (spF + 0x140#64) dqR .full
        chSess rName rDev [] (some sd'') (pa1 - mallocPhysCost 32) (sa1 - mallocSlotsCost 32))
      hspF_al (by dsimp only [rPoll2]; exact place_ret_eq pl decBlk236cAtom baseAddr (offT + 0x350) 0x80 (offT + 0x3d0))
      (by dsimp only [storeSessionPollSpec]; omega)
      (by dsimp only [storeSessionPollSpec]
          rw [show rPoll2.sp = spF from rfl,
              pure_eq_emp ⟨rfl, rfl, hs610_al, hs610_48, hrName_le, hch_sess, hser_bnd, by omega, by omega⟩,
              emp_sepConj]
          sep_frame; exact Entails.rfl)
      fun rRet4 hcs4 => ?_
    rw [show rPoll2.sp = spF from rfl, ← ptsToU64_pair_eq (spF + 0x118#64)]
    refine reaches_apply_sub (Entails.of_eq (decArgSlots_u64 spF pl smPtr remotePtr localPtr sessPtr idPtr).symm)
      (by dsimp only [ptsToU64]; simp only [sepConj_assoc]; sep_frame; exact Entails.rfl) ?_
    dsimp only [storeSessionPollSpec, SessionRecordRawOwn]
    rw [show (spF + 0x140#64) + 0x18#64 = spF + 0x158#64 by bv_omega, hsess_enc]
    dsimp only; sym_open_inv as ⟨pa2, sa2, hpa2, hsa2, _⟩; delta OptSessionStructureOwn
    rw [pollReadyUnit_true]; sym_open_inv as ⟨tail40, _, htail40⟩
    merge_seg (spF + 0x2c8#64) [32, 8]
    merge_seg (spF + 0x320#64) [0x220, 16, 16, 4, 12]
    split_seg (spF + 0x570#64) [16, 16, 4]
    have h618_sp2 := ptsTo_40_eq_u32_words36 (spF + 0x618#64) htail40
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at h618_sp2 ⊢
    rw [h618_sp2]; dsimp only [Words36At]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    have h4_sp := hcs4.sp_eq; have h4_22 := hcs4.x22_eq; have h4_27 := hcs4.x27_eq; have h4_28 := hcs4.x28_eq
    dsimp only [rPoll2, rCall2] at h3_22 h3_27 h3_28 h4_sp h4_22 h4_27 h4_28
    have hr4 : rRet4 = { rRet4 with sp := spF, x22 := spF + 0x2b4#64, x27 := sretPtr, x28 := spF + 0xc0#64 } := by
      cases rRet4; dsimp only at h4_sp h4_22 h4_27 h4_28 ⊢
      rw [h4_sp, h4_22, h3_22, h4_27, h3_27, h4_28, h3_28]
    have hs_chain2 := simdV10To15Eq_step (simdV10To15Eq_upd (simdV10To15Eq_step (simdV10To15Eq_upd hs_afterD1) hcs3)) hcs4
    refine reaches_apply_sub
      (Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono_right ctx hs.vt_store_session))
      (by sep_frame; exact Entails.rfl) ?_
    dsimp only [DynFutureVtableLoaded]; sym_open_inv as ⟨_⟩
    refine reaches_with_place_n decBlk236cAtom baseAddr (offT + 0x350) 0x80 hdeps.no_veneers hdeps.blk236c
      (congrArg (BitVec.ofNat 64) (by omega)) fun hsub11 _ => ?_
    have _ := hsub11; rw [hr4]; sym_steps 2
    exit_place_off baseAddr ctx (offT + 0x3d8)
    sym_bind_regs rNe
    refine Reaches.mono_pre (by sep_perm) (hdeps.jump_ne rNe _ _ (by dsimp only [rNe]; decide) ?_)
    refine reaches_with_place_n decBlk2414Atom baseAddr offS 0x00 hdeps.no_veneers hdeps.blk2414
      (by simp) fun hsub11b _ => ?_
    have _ := hsub11b; sym_steps 11
    exit_place_off baseAddr ctx (offS + 0x2c)
    sym_bind_regs rPreD2
    refine opt_drop_at_n decBlk2414Atom offS 0x2c (offS + 0x2c) (offS + 0x38)
      rPreD2 rem hdeps.no_veneers hdeps.blk2414 (by rfl_kernel) (by omega) (by omega)
      hs.fut_drop_noop_ok hspF_al rfl
      (by rw [show rPreD2.sp = spF from rfl]; sep_frame; exact Entails.rfl) fun rD2 hcsD2 => ?_
    rw [show rPreD2.sp = spF from rfl]
    refine reaches_forget_boxed32Ptr3 rRet3.x0 sessPtr remotePtr (spF + 0x140#64) 1#8
      (by sep_frame; exact Entails.rfl) fun hfut2_ne => ?_
    have _ := hfut2_ne
    refine reaches_with_place_n decBlk2414Atom baseAddr offS 0x38 hdeps.no_veneers hdeps.blk2414
      rfl fun hsub12 hven12 => ?_
    have _ := hsub12; have _ := hven12 decBlk2414Atom.id 0x48
    have hrD2 : rD2 = { rD2 with
        sp := spF, x19 := rRet3.x0, x20 := pl.atomAddr storeSessionFutVtAtom.id,
        x22 := spF + 0x2b4#64, x25 := resultOkNeg2Word, x27 := sretPtr, x28 := spF + 0xc0#64 } := by
      have p0 := hcsD2.sp_eq; have p19 := hcsD2.x19_eq; have p20 := hcsD2.x20_eq
      have p22 := hcsD2.x22_eq; have p25 := hcsD2.x25_eq; have p27 := hcsD2.x27_eq; have p28 := hcsD2.x28_eq
      cases rD2; dsimp only [rPreD2] at p0 p19 p20 p22 p25 p27 p28 ⊢
      rw [p0, p19, p20, p22, p25, p27, p28]
    rw [hrD2]; sym_steps 1; sym_branch _hsz32; sym_steps 2
    sym_call (liftPlaceSymOk decBlk2414Atom (baseAddr + BitVec.ofNat 64 offS)
      (dealloc_no_refund_in_rt_ctx m rRet3.x0 32 pa2 sa2 hdeps.runtime hdeps.rt hdeps.m_ctx))
    have hsF := simdV10To15Eq_step (simdV10To15Eq_step (simdV10To15Eq_upd hs_chain2) hcsD2)
      ‹CalleeSavedPreserved _ _›
    sym_steps 1; sym_branch _hok
    exit_place_off baseAddr ctx (offS + 0x54)
    sym_bind_regs rOk
    refine reaches_forget_u64 (spF + 0x2f0#64) _ (by sep_frame; exact Entails.rfl)
      (reaches_forget_u64 (spF + 0x2f8#64) _ (by sep_frame; exact Entails.rfl)
        (reaches_forget_words36 (spF + 0x570#64) (bs := tail40.drop 4) (by simp [htail40])
          (by dsimp only [Words36At, ptsToU32, ptsToU128]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl)
          (reaches_forget_u64 (spF + 0x610#64) resultOkNeg2Word (by sep_frame; exact Entails.rfl)
            (reaches_forget_ptsTo_len (spF + 0x618#64) 4 (bs := leBytes32 (word32OfBytesLE tail40 0)) rfl
              (by sep_frame; exact Entails.rfl)
              (reaches_forget_words36 (spF + 0x61c#64) (bs := tail40.drop 4) (by simp [htail40])
                (by dsimp only [Words36At, ptsToU32, ptsToU128]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_)))))
    merge_seg (spF + 0x2c8#64) [40, 8, 8]
    merge_seg (spF + 0x320#64) [0x250, 36, 0x7c, 8, 4, 36, 0x860]
    exact Reaches.mono_pre (by dsimp only [spF]; sep_perm)
      (dec_happy_store_ok_2468 m hdeps (rb := rOk) (pa := pa2) (sa := sa2)
        (smPtr := smPtr) (remotePtr := remotePtr) (localPtr := localPtr)
        (sessPtr := sessPtr) (idPtr := idPtr) (sd'' := sd'') (pt := pt)
        (Frame := CliAddressRef m.Block remotePtr dqR rName rDev ∗
          DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗
          DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full
            (dirUpsert chIdPeers rName remoteIk.publicKey.serialize) ∗
          DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full
            (dirUpsert chSess (addressTextBytes rName rDev) serBs) ∗
          openatCap ∗ fsEntries dqFs entries ∗ Frame)
        hsp0 hf_le (by omega) hsret_al hsret_48 rfl rfl rfl rfl (simdV10To15Eq_upd hsF)
        (Entails.trans (by sep_perm) (hwand pa2 sa2 (by omega) (by omega))))

theorem ratchet_budget_split (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps)
    (serLen ctLen physAvail slotsAvail paL saL : Nat)
    (hct : ctLen ≤ serLen + 4096)
    (hpa_in : ratchetPhys pops sops serLen ≤ physAvail)
    (hsa_in : ratchetSlots pops sops serLen ≤ slotsAvail)
    (hpaL : physAvail - mallocPhysCost 24 - sops.sessPollPhys ≤ paL)
    (hsaL : slotsAvail - mallocSlotsCost 24 - sops.sessPollSlots ≤ saL) :
    mallocPhysCost 24 + sops.sessPollPhys ≤ physAvail ∧
    mallocSlotsCost 24 + sops.sessPollSlots ≤ slotsAvail ∧
    SMALL_POOL_ENTRY_PHYS + 33554432 + tryDecryptPhysCost pops ctLen +
      (3 * 2165000 + 2 * sops.pollPhys + sops.sessPollPhys) ≤ paL ∧
    SMALL_POOL_ENTRY_SLOTS + 16384 + tryDecryptSlotsCost pops ctLen +
      (3 * 128 + 2 * sops.pollSlots + sops.sessPollSlots) ≤ saL ∧
    physAvail - ratchetPhys pops sops serLen ≤
      paL - SMALL_POOL_ENTRY_PHYS - 33554432 - tryDecryptPhysCost pops ctLen -
        (3 * 2165000 + 2 * sops.pollPhys + sops.sessPollPhys) ∧
    slotsAvail - ratchetSlots pops sops serLen ≤
      saL - SMALL_POOL_ENTRY_SLOTS - 16384 - tryDecryptSlotsCost pops ctLen -
        (3 * 128 + 2 * sops.pollSlots + sops.sessPollSlots) := by
  have hpc24 := mallocPhysCost_le_linear 24; have hsc24 := mallocSlotsCost_le_const 24
  have hpc33 := mallocPhysCost_le_linear 33; have hsc33 := mallocSlotsCost_le_const 33
  have hpc32 := mallocPhysCost_le_linear 32; have hsc32 := mallocSlotsCost_le_const 32
  have hpc23 := mallocPhysCost_le_linear 23; have hsc23 := mallocSlotsCost_le_const 23
  have hpcCt := mallocPhysCost_le_linear ctLen
  have hscCt := mallocSlotsCost_le_const ctLen
  dsimp only [ratchetPhys, ratchetSlots, tryDecryptPhysCost, tryDecryptSlotsCost,
    SMALL_POOL_ENTRY_PHYS, POOL_PHYS_POT_MAX, POOL_PHYS_RESERVE,
    SMALL_POOL_ENTRY_SLOTS, POOL_SLOTS_WARMUP, POOL_SLOTS_RESERVE] at hpa_in hsa_in ⊢
  have hmaxP := Nat.le_max_right (sops.otrPhys serLen)
    (pops.consumeMkPhys + pops.spqrRecvPhys + 7 * pops.callPhys + 5500000 + serLen)
  have hmaxS := Nat.le_max_right (sops.otrSlots serLen)
    (pops.consumeMkSlots + pops.spqrRecvSlots + 7 * pops.callSlots + 320)
  simp only [show ∀ x y : Nat, x.max y = max x y from fun _ _ => rfl] at hpa_in hsa_in ⊢
  omega

theorem ratchet_stack_split {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps)
    (hrm : Nat) (h : ratchetStack m.mallocStackNeed m.freeStackNeed pops sops ≤ hrm) :
    3856 ≤ hrm ∧
    tryDecryptStackNeed m pops ≤ hrm - 3856 ∧
    96 + m.mallocStackNeed + m.freeStackNeed + sops.pollStack ≤ hrm - 3856 ∧
    64 + m.mallocStackNeed + m.freeStackNeed ≤ hrm - 3856 ∧
    208 + m.mallocStackNeed ≤ hrm - 3856 ∧
    max (160 + m.freeStackNeed) pops.callStack ≤ hrm - 3856 := by
  dsimp only [ratchetStack, tryDecryptStackNeed] at h ⊢; omega

/-! ## 6. Shared Happy-Path Driver & Top-Level `decrypt_signal_happy_ok` -/

/-- Shared happy-path `decrypt_signal` driver (prologue, `load_session`, copy/drop,
`is_trusted_identity`, `save_identity`, `store_session`, cleanup, and epilogue), parameterized
by the middle clone/`try_decrypt`/persist step `hmid` from `+0x013c` to `+offT`. -/
theorem decrypt_signal_happy_driver_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {baseAddr : BitVec 64} {offT offS : Nat}
    {popsHs : CliProtocolModelOps} {otrPqrValid : List (BitVec 8) → Prop}
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem)
    (evalTry : ProtoSessionData → SignalMessage → List (BitVec 8) → BitVec 8 →
      List (BitVec 8) → BitVec 8 → List (BitVec 8) →
      HrmEval (List (BitVec 8) × ProtoSessionData × IdentityKey))
    (persistMut : ProtoSessionData → ProtoSessionData → ProtoSessionData)
    (abortEnv : SepProp) {abortPre : SepProp}
    (sretPtr smPtr remotePtr localPtr sessPtr idPtr nextPtr : BitVec 64)
    (dqSm dqR dqL dqFs dqTape : Dfrac) (entries : FsPath → Option FsEntry)
    (sm : SignalMessage) (smAddrs : Option (List (BitVec 8)))
    (rName : List (BitVec 8)) (rDev : BitVec 8) (lName : List (BitVec 8)) (lDev : BitVec 8)
    (chIdOwn chIdPeers chSess : DirChanges) (tape : List (BitVec 8))
    (physAvail slotsAvail : Nat)
    (hdeps : DecHappyCoreDeps onExit pl ctx m baseAddr offT offS)
    (hs : CliExtStoresSpqr onExit pl ctx m F K popsHs
      { cliStoresSpqrOps with otrPqrValid := otrPqrValid } abortPre)
    (hstack : ratchetStack m.mallocStackNeed m.freeStackNeed synProtocolOps cliStoresSpqrOps ≤
      synHrmStack := by omega)
    (hmid : ∀ (rb0 r13c : MachineRegs) (prevCap paL saL : Nat) (prevBuf wOpt0 : BitVec 64)
        (bs336 : List (BitVec 8)) (sd pt sdAfter remoteIk : _)
        (sc rc : ProtoChainData) (ppk : ProtoPendingPreKeyData) (pkk : ProtoPendingKyberData)
        (Out : SepProp),
      rb0.sp.toNat % 16 = 0 → 3856 ≤ rb0.sp.toNat →
      (rb0.sp - 3856#64).toNat % 16 = 0 → (rb0.sp - 3856#64).toNat + 3856 ≤ 2 ^ 64 →
      smPtr ≠ 0#64 → smPtr.toNat % 8 = 0 → remotePtr ≠ 0#64 → remotePtr.toNat % 8 = 0 →
      localPtr ≠ 0#64 → localPtr.toNat % 8 = 0 → rName.length ≤ 8180 →
      (serviceIdParse uuidTryParse rName).isSome → (serviceIdParse uuidTryParse lName).isSome →
      8 ≤ sm.serialized.length → sm.serialized.length < 2 ^ 58 →
      sm.pqRatchet.length ≤ 2097152 → sm.ciphertext.length ≤ MAX_MALLOC_REQ →
      sm.ciphertext.length ≤ sm.serialized.length + 4096 → smAddrs = sm.addresses →
      ratchetPhys synProtocolOps cliStoresSpqrOps sm.serialized.length ≤ physAvail →
      ratchetSlots synProtocolOps cliStoresSpqrOps sm.serialized.length ≤ slotsAvail →
      physAvail - mallocPhysCost 24 - cliStoresSpqrOps.sessPollPhys ≤ paL →
      slotsAvail - mallocSlotsCost 24 - cliStoresSpqrOps.sessPollSlots ≤ saL →
      prevCap < 2 ^ 63 → 24 * prevCap < 2 ^ 63 → prevBuf ≠ 0#64 →
      prevBuf.toNat % 8 = 0 → prevBuf.toNat + 24 * prevCap ≤ 2 ^ 64 →
      bs336.length = 336 → IsVecCapWord wOpt0 →
      sd.sessionVersion ≠ 0#32 → sd.sessionVersion = sm.messageVersion.zeroExtend 32 →
      sd.localIdentityPublic.length = 33 → sd.remoteIdentityPublic.length = 33 →
      sd.rootKey.length = 32 → sd.aliceBaseKey.length = 33 → sd.pqRatchetState.length ≠ 0 →
      sd.senderChain = some sc → sd.receiverChains = [rc] →
      sd.pendingPreKey = some ppk → ppk.baseKey.length ≠ 0 →
      sd.pendingKyberPreKey = some pkk → pkk.ciphertext.length ≠ 0 →
      SessionStructureCloneBounded sd →
      amortizedSessionClonePhysCost sd ≤ 33554432 →
      amortizedSessionCloneSlotsCost sd ≤ 16384 →
      evalTry sd sm rName rDev lName lDev tape = .ok (pt, sdAfter, remoteIk) →
      synTryHappyDom sd sm rName lName tape →
      r13c.sp = rb0.sp - 3856#64 → r13c.x20 = BitVec.ofNat 64 prevCap → r13c.x21 = 0#64 →
      r13c.x23 = (rb0.sp - 3856#64) + 0x610#64 → r13c.x25 = prevBuf → r13c.x27 = sretPtr →
      SimdV10To15Eq rb0 r13c →
      (∀ (rTrust : MachineRegs) (pa1 sa1 : Nat) (np' : BitVec 64) (tp' : List (BitVec 8)),
        3 * 2165000 + 2 * cliStoresSpqrOps.pollPhys + cliStoresSpqrOps.sessPollPhys ≤ pa1 →
        3 * 128 + 2 * cliStoresSpqrOps.pollSlots + cliStoresSpqrOps.sessPollSlots ≤ sa1 →
        physAvail - ratchetPhys synProtocolOps cliStoresSpqrOps sm.serialized.length ≤
          pa1 - (3 * 2165000 + 2 * cliStoresSpqrOps.pollPhys + cliStoresSpqrOps.sessPollPhys) →
        slotsAvail - ratchetSlots synProtocolOps cliStoresSpqrOps sm.serialized.length ≤
          sa1 - (3 * 128 + 2 * cliStoresSpqrOps.pollSlots + cliStoresSpqrOps.sessPollSlots) →
        rTrust.sp = rb0.sp - 3856#64 → rTrust.x0 = idPtr →
        rTrust.x8 = pl.atomAddr identityStoreVtAtom.id →
        rTrust.x19 = (rb0.sp - 3856#64) + 0x2c8#64 → rTrust.x22 = (rb0.sp - 3856#64) + 0x2b4#64 →
        rTrust.x27 = sretPtr → rTrust.x28 = (rb0.sp - 3856#64) + 0xc0#64 →
        SimdV10To15Eq rb0 rTrust →
        Reaches onExit (baseAddr + BitVec.ofNat 64 offT)
          (ctx ∗ regsOwn rTrust ∗ StackBelow (rb0.sp - 3856#64) (synHrmStack - 3856) ∗ ptsToUninit sretPtr 48 ∗
            ptsToUninit (rb0.sp - 3856#64) 0xc0 ∗ DecArgSlots (rb0.sp - 3856#64) pl smPtr remotePtr localPtr sessPtr idPtr ∗
            RustVecVecU8Own m.Block ((rb0.sp - 3856#64) + 0x140#64) .full [] ∗
            SessionStructureOwn m.Block ((rb0.sp - 3856#64) + 0x158#64) .full (persistMut sd sdAfter) ∗
            RustVecU8Own m.Block ((rb0.sp - 3856#64) + 0x2b0#64) .full pt ∗
            IdentityKeyAt ((rb0.sp - 3856#64) + 0x2c8#64) .full remoteIk ∗
            ptsToUninit ((rb0.sp - 3856#64) + 0x2e8#64) 0x18 ∗ DecWakerCtx (rb0.sp - 3856#64) pl ∗
            ptsToUninit ((rb0.sp - 3856#64) + 0x318#64) 8 ∗
            ptsToUninit ((rb0.sp - 3856#64) + 0x320#64) 0xb80 ∗ DecSavedRegs ((rb0.sp - 3856#64) + 0xea0#64) rb0 ∗
            CliAddressRef m.Block remotePtr dqR rName rDev ∗
            (CliAddressRef m.Block remotePtr dqR rName rDev -∗ CliAddressOwn m.Block remotePtr dqR rName rDev) ∗
            SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗
            CliAddressOwn m.Block localPtr dqL lName lDev ∗
            DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗
            DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
            DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
            CoinsState pl dqTape np' tp' ∗ CliHwStorageInv pl ∗ openatCap ∗
            fsEntries dqFs entries ∗ m.Heap pa1 sa1)
          (DecExitPost rb0 (synHrmStack - 3856) Out)) →
      Reaches onExit (baseAddr + 0x013c#64)
        (ctx ∗ regsOwn r13c ∗ StackBelow (rb0.sp - 3856#64) (synHrmStack - 3856) ∗
          ptsToUninit (rb0.sp - 3856#64) 0xc0 ∗
          DecArgSlots (rb0.sp - 3856#64) pl smPtr remotePtr localPtr sessPtr idPtr ∗
          ptsToUninit ((rb0.sp - 3856#64) + 0x140#64) 0x1c0 ∗ DecWakerCtx (rb0.sp - 3856#64) pl ∗
          ptsToUninit ((rb0.sp - 3856#64) + 0x318#64) 8 ∗
          ptsToUninit ((rb0.sp - 3856#64) + 0x320#64) 0x28 ∗
          ptsTo ((rb0.sp - 3856#64) + 0x348#64) .full ((leBytes32 0#32 ++ leBytes64 wOpt0 ++ bs336).drop 36) ∗
          Words36At ((rb0.sp - 3856#64) + 0x480#64) ((leBytes32 0#32 ++ leBytes64 wOpt0 ++ bs336).take 36) ∗
          ptsToUninit ((rb0.sp - 3856#64) + 0x4a4#64) 0x16c ∗
          ptsToUninit ((rb0.sp - 3856#64) + 0x610#64) 0x890 ∗ DecSavedRegs ((rb0.sp - 3856#64) + 0xea0#64) rb0 ∗
          (if prevCap = 0 then emp else ptsToUninit prevBuf (24 * prevCap) ∗ m.Block prevBuf (24 * prevCap)) ∗
          ((ptsToU64 ((rb0.sp - 3856#64) + 0x158#64) .full wOpt0 ∗
            ptsTo ((rb0.sp - 3856#64) + 0x160#64) .full bs336) -∗
            SessionStructureOwn m.Block ((rb0.sp - 3856#64) + 0x158#64) .full sd) ∗
          ptsToUninit sretPtr 48 ∗ CliAddressOwn m.Block remotePtr dqR rName rDev ∗
          CliAddressOwn m.Block localPtr dqL lName lDev ∗
          SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗
          DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗
          DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
          DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
          CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗ openatCap ∗
          fsEntries dqFs entries ∗ m.Heap paL saL)
        (DecExitPost rb0 (synHrmStack - 3856) Out)) :
    AbiCallOk onExit (pl.symAddr ratchetDecryptSignalSym) ctx
      (ratchetDecryptSignalSpec m (mkSynHops evalTry persistMut) abortEnv
        sretPtr smPtr remotePtr localPtr sessPtr idPtr nextPtr
        dqSm dqR dqL dqFs dqTape entries sm smAddrs rName rDev lName lDev
        chIdOwn chIdPeers chSess tape physAvail slotsAvail) := by
  rw [hdeps.sym_decrypt_signal]; apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  dsimp only [ratchetDecryptSignalSpec, mkSynHops]
  refine reaches_pure_4th fun ⟨hx8, hx0, hx1, hx2, hx3, hx4, hx5, hx6,
    hsret_ne, hsret_al, hsret_48, hsm_ne, hsm_al, hrem_ne, hrem_al,
    hloc_ne, hloc_al, hsess_ne, hsess_al, hid_ne, hid_al, hid_80,
    hsm_addrs, _hpanic_fs, hdom_ok, hpa_in, hsa_in⟩ => ?_
  obtain ⟨hrName_le, _hlName_le, hr_sid, hl_sid, hsm_ser8, hsm_ser58, hsm_pq, hsm_ct_max,
    hsm_ct_ser, hdvr_sess, hdvr_id, hch_peers, hch_sess, hdeser_sess,
    sd, pt, sdAfter, remoteIk, hload, hsv_nz, hsv_eq, hloc33, hrem33, hrk32, halice33, hpq_ne,
    ⟨sc, hsc_eq, _⟩, ⟨rc, hrc_eq, _⟩, ⟨ppk, hppk_eq, hppk_ne⟩, ⟨pkk, hpkk_eq, hpkk_ne⟩,
    hcl_bnd, hcl_phys, hcl_slots, htry_eq, hpeer_eq, hser_bnd, htry_dom⟩ := hdom_ok
  let sdPersist := persistMut sd sdAfter
  have hsess_enc : cliStoresSpqrOps.sessEnc [] (some sdPersist) =
      some (LibsignalBinary.Proofs.Protocol.SessionEncode1.encodeRecordStructure [] (some sdPersist)) := rfl
  let serBs := LibsignalBinary.Proofs.Protocol.SessionEncode1.encodeRecordStructure [] (some sdPersist)
  have hres_ok : synDecSignalEval evalTry persistMut entries sm rName rDev lName lDev
      chIdOwn chIdPeers chSess tape =
      .ok (pt, chIdOwn, dirUpsert chIdPeers rName remoteIk.publicKey.serialize,
        dirUpsert chSess (addressTextBytes rName rDev) serBs) := by
    unfold synDecSignalEval; rw [hload]; dsimp only
    have hsv_f : (sd.sessionVersion == 0#32) = false := beq_false_of_ne hsv_nz
    have hne_f : (sd.sessionVersion != sm.messageVersion.zeroExtend 32) = false := by rw [hsv_eq]; simp
    simp only [hsv_f, Bool.false_eq_true, ↓reduceIte, hne_f]
    rw [htry_eq, hpeer_eq]; dsimp only
    simp only [beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact rfl
  rw [hres_ok]; simp only [HrmEval.isPanic, Bool.false_eq_true, ↓reduceIte, AtomSep.sepConj_emp]
  apply Reaches.assert_pure (φ := synHrmStack ≤ rb0.sp.toNat) (by dsimp only [StackBelow]; sep_frame)
  intro hsp_ge_hrm
  have hstkS := ratchet_stack_split m synProtocolOps cliStoresSpqrOps synHrmStack hstack
  have hf_le : 3856 ≤ rb0.sp.toNat := by omega
  let rem := synHrmStack - 3856
  have hrem_eq : synHrmStack = 3856 + rem := by omega
  let spF := rb0.sp - 3856#64
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have hf_bnd : spF.toNat + 3856 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hs158_344 : (spF + 0x158#64).toNat + 344 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hbud0 := ratchet_budget_split synProtocolOps cliStoresSpqrOps sm.serialized.length
    sm.ciphertext.length physAvail slotsAvail
    (physAvail - mallocPhysCost 24 - cliStoresSpqrOps.sessPollPhys)
    (slotsAvail - mallocSlotsCost 24 - cliStoresSpqrOps.sessPollSlots)
    hsm_ct_ser hpa_in hsa_in (Nat.le_refl _) (Nat.le_refl _)
  let paOrig := physAvail - ratchetPhys synProtocolOps cliStoresSpqrOps sm.serialized.length
  let saOrig := slotsAvail - ratchetSlots synProtocolOps cliStoresSpqrOps sm.serialized.length
  let Out := DecSignalPost m sretPtr smPtr remotePtr localPtr sessPtr idPtr dqSm dqR dqL dqFs dqTape
    entries sm smAddrs rName rDev lName lDev paOrig saOrig
    (.ok (pt, chIdOwn, dirUpsert chIdPeers rName remoteIk.publicKey.serialize,
      dirUpsert chSess (addressTextBytes rName rDev) serBs))
  have hr0_eq : regsOwn rb0 = regsOwn ({ rb0 with
      x0 := smPtr, x1 := remotePtr, x2 := localPtr, x3 := sessPtr,
      x4 := pl.atomAddr sessionStoreVtAtom.id, x5 := idPtr,
      x6 := pl.atomAddr identityStoreVtAtom.id, x8 := sretPtr }) := by
    congr 1; cases rb0; dsimp only at hx0 hx1 hx2 hx3 hx4 hx5 hx6 hx8 ⊢
    rw [hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx8]
  suffices h : Reaches onExit baseAddr
      (ctx ∗ regsOwn { rb0 with
          x0 := smPtr, x1 := remotePtr, x2 := localPtr, x3 := sessPtr,
          x4 := pl.atomAddr sessionStoreVtAtom.id, x5 := idPtr,
          x6 := pl.atomAddr identityStoreVtAtom.id, x8 := sretPtr } ∗
        StackBelow rb0.sp (3856 + rem) ∗ ptsToUninit sretPtr 48 ∗
        SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗
        CliAddressOwn m.Block remotePtr dqR rName rDev ∗
        CliAddressOwn m.Block localPtr dqL lName lDev ∗
        DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗
        DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
        DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
        CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗ openatCap ∗
        fsEntries dqFs entries ∗ m.Heap physAvail slotsAvail)
      (DecExitPost rb0 rem Out) by
    refine Eq.mp ?_ h; congr 1
    · congr 1; rw [← hr0_eq, ← hrem_eq]
    · funext pc'; dsimp only [DecExitPost, Out, paOrig, saOrig]
      rw [show rem + 3856 = synHrmStack by omega]; unfold DecSignalPost; rfl
  refine Reaches.mono_pre (by sep_perm)
    (dec_happy_prologue_0000 m hdeps hs (rb0 := rb0) (rem := rem)
      (physAvail := physAvail) (slotsAvail := slotsAvail)
      (sretPtr := sretPtr) (smPtr := smPtr) (remotePtr := remotePtr) (localPtr := localPtr)
      (sessPtr := sessPtr) (idPtr := idPtr) (dqR := dqR) (dqFs := dqFs) (entries := entries)
      (rName := rName) (rDev := rDev) (chSess := chSess)
      (Frame := ptsToUninit sretPtr 48 ∗ SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗
        CliAddressOwn m.Block localPtr dqL lName lDev ∗
        DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗
        DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
        CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl)
      hsp0 hf_le (by have := hstkS.2.2.1; exact Nat.max_le.mpr ⟨by omega, by dsimp only; omega⟩)
      hrName_le hdvr_sess hdeser_sess hbud0.1 hbud0.2.1
      fun futPtr rRetL2 paL saL hpaL hsaL l2_sp l2_19 l2_27 hs_l2 => ?_)
  dsimp only
  rw [hload]
  sep_rw [sepImp_mp_swap (CliAddressRef m.Block remotePtr dqR rName rDev)
    (CliAddressOwn m.Block remotePtr dqR rName rDev)]
  dsimp only [LoadSessionPollResultOwn, SessionRecordRawOwn, RustVecVecU8Own, RustVecU8SliceOwn]
  sym_open_inv as ⟨prevCap, prevBuf, _, _, _, hpv_lt, hpv_24, hpv_ne, hpv_al, hpv_bnd⟩
  simp only [List.length_nil, Nat.sub_zero, Nat.mul_zero, BitVec.add_zero, ↓reduceIte, emp_sepConj]
  rw [show (spF + 0x610#64) + 0x18#64 = spF + 0x628#64 by dsimp only [spF]; bv_omega]
  delta OptSessionStructureOwn; dsimp only
  sep_rw [by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
    relocHead_sessionStructure m.Block sd (spF + 0x628#64) (spF + 0x158#64) hs158_344]
  sym_open_inv as ⟨wOpt0, bs336, hwOpt, hl336⟩
  let bs348 := leBytes32 0#32 ++ leBytes64 wOpt0 ++ bs336
  have hl348 : bs348.length = 348 := by dsimp only [bs348]; simp [hl336]
  have h620_pack : (ptsToU64 ((spF + 0x610#64) + 16#64) .full 0#64 ∗
      ptsToU64 (spF + 0x628#64) .full wOpt0 ∗ ptsTo (spF + 0x630#64) .full bs336) =
      (ptsToU32 (spF + 0x620#64) .full 0#32 ∗ Words36At (spF + 0x624#64) (bs348.take 36) ∗
        ptsTo (spF + 0x648#64) .full (bs348.drop 36)) := by
    rw [show (spF + 0x610#64) + 16#64 = spF + 0x620#64 by bv_omega, split_u64_zero_u32_pair (spF + 0x620#64)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]; congr 1; dsimp only [ptsToU32, ptsToU64]
    have ha1 := (ptsTo_append (addr := spF + 1576#64) (dq := .full) (bs1 := leBytes64 wOpt0)
      (bs2 := bs336) (by simp [hl336])).symm
    simp only [show (leBytes64 wOpt0).length = 8 by simp, BitVec.add_assoc, BitVec.reduceAdd] at ha1
    have ha2 := (ptsTo_append (addr := spF + 1572#64) (dq := .full) (bs1 := leBytes32 0#32)
      (bs2 := leBytes64 wOpt0 ++ bs336) (by simp [hl336])).symm
    simp only [show (leBytes32 0#32).length = 4 by simp, BitVec.add_assoc, BitVec.reduceAdd] at ha2
    rw [ha1, ha2, ← List.append_assoc]; change ptsTo (spF + 1572#64) .full bs348 = _
    conv_lhs => rw [(List.take_append_drop 36 bs348).symm]
    rw [ptsTo_append (addr := spF + 1572#64) (dq := .full) (by simp [hl348]),
        show (bs348.take 36).length = 36 by simp [hl348],
        ptsTo_eq_words36 (spF + 1572#64) (by simp [hl348])]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_apply_sub (Entails.of_eq h620_pack) (by simp only [sepConj_assoc]; sep_frame; exact Entails.rfl) ?_
  have hpv_ne3 : BitVec.ofNat 64 prevCap ≠ (-3#64 : BitVec 64) := by
    intro h; have ht := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        show (-3#64 : BitVec 64).toNat = 2 ^ 64 - 3 by decide] at ht; omega
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine Reaches.mono_pre (by dsimp only [spF]; sep_perm)
    (dec_happy_load_copy_drop_0090 m hdeps hs (rb0 := rb0) (rb := rRetL2) (spF := spF)
      (futPtr := futPtr) (sessPtr := sessPtr) (remotePtr := remotePtr) (sretPtr := sretPtr)
      (w610 := BitVec.ofNat 64 prevCap) (w618 := prevBuf) (w620 := 0#32)
      (rem := rem) (pa := paL) (sa := saL) (mid36 := bs348.take 36) (tail312 := bs348.drop 36)
      (Frame := ptsToUninit sretPtr 48 ∗ ptsToUninit spF 0xc0 ∗
        DecArgSlots spF pl smPtr remotePtr localPtr sessPtr idPtr ∗
        ptsToUninit (spF + 0x140#64) 0x1b0 ∗ DecWakerCtx spF pl ∗ ptsToUninit (spF + 0x318#64) 8 ∗
        DecHighUninit spF ∗ DecSavedRegs (spF + 0xea0#64) rb0 ∗
        (if prevCap = 0 then emp else ptsToUninit prevBuf (24 * prevCap) ∗ m.Block prevBuf (24 * prevCap)) ∗
        ((ptsToU64 (spF + 0x158#64) .full wOpt0 ∗ ptsTo (spF + 0x160#64) .full bs336) -∗
          SessionStructureOwn m.Block (spF + 0x158#64) .full sd) ∗
        SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗
        CliAddressOwn m.Block remotePtr dqR rName rDev ∗ CliAddressOwn m.Block localPtr dqL lName lDev ∗
        DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗
        DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
        DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
        CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗ openatCap ∗ fsEntries dqFs entries)
      hspF_al hf_bnd (by have := hstkS.2.2.2.1; omega) hpv_ne3 (by simp [hl348]) (by simp [hl348]) l2_sp l2_19 l2_27 hs_l2
      fun r13c q_sp q_20 q_21 q_23 q_25 q_27 hsD => ?_)
  rw [decHighUninit_eq]
  merge_seg (spF + 0x140#64) [0x1b0, 16]
  merge_seg (spF + 0x610#64) [368, 0x720]
  refine Reaches.mono_pre
    (by dsimp only [DecSavedRegs, DecArgSlots, DecWakerCtx, Words36At, bs348, spF]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm)
    (hmid rb0 r13c prevCap paL saL prevBuf wOpt0 bs336 sd pt sdAfter remoteIk sc rc ppk pkk Out
      hsp0 hf_le hspF_al hf_bnd hsm_ne hsm_al hrem_ne hrem_al hloc_ne hloc_al hrName_le hr_sid hl_sid hsm_ser8 hsm_ser58 hsm_pq
      hsm_ct_max hsm_ct_ser hsm_addrs hpa_in hsa_in hpaL hsaL hpv_lt hpv_24 hpv_ne hpv_al hpv_bnd
      hl336 hwOpt hsv_nz hsv_eq hloc33 hrem33 hrk32 halice33 hpq_ne hsc_eq hrc_eq hppk_eq hppk_ne
      hpkk_eq hpkk_ne hcl_bnd hcl_phys hcl_slots htry_eq htry_dom q_sp q_20 q_21 q_23 q_25 q_27 hsD
      fun rTrust pa1 sa1 np' tp' hpa1 hsa1 hpa1_o hsa1_o s_sp s_0 s_8 s_19 s_22 s_27 s_28 hsTrust =>
        Reaches.mono_pre (by sep_perm)
          (dec_happy_trust_save_store_201c m hdeps hs (rb0 := rb0) (r0 := rTrust) (rem := rem)
            (pa := pa1) (sa := sa1) (paOrig := paOrig) (saOrig := saOrig)
            (sretPtr := sretPtr) (smPtr := smPtr) (remotePtr := remotePtr) (localPtr := localPtr)
            (sessPtr := sessPtr) (idPtr := idPtr) (dqR := dqR) (dqFs := dqFs) (entries := entries)
            (rName := rName) (rDev := rDev) (chIdOwn := chIdOwn) (chIdPeers := chIdPeers)
            (chSess := chSess) (serBs := serBs) (sd'' := sdPersist) (pt := pt) (remoteIk := remoteIk)
            (Frame := (CliAddressRef m.Block remotePtr dqR rName rDev -∗ CliAddressOwn m.Block remotePtr dqR rName rDev) ∗
              SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗
              CliAddressOwn m.Block localPtr dqL lName lDev ∗
              CoinsState pl dqTape np' tp' ∗ CliHwStorageInv pl)
            hsp0 hf_le hstkS.2.2.1 hsret_al hsret_48 hid_80 hrName_le hdvr_id hch_peers hch_sess
            hser_bnd hpeer_eq hsess_enc hpa1 hsa1 hpa1_o hsa1_o
            s_sp s_0 s_8 s_19 s_22 s_27 s_28 hsTrust
            fun pa2 sa2 hpa2 hsa2 => by
              let rest := PollReadyVecResultOwn m.Block sretPtr (some pt) ∗
                SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗
                CliAddressOwn m.Block localPtr dqL lName lDev ∗
                DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗
                DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full
                  (dirUpsert chIdPeers rName remoteIk.publicKey.serialize) ∗
                DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full
                  (dirUpsert chSess (addressTextBytes rName rDev) serBs) ∗
                CoinsState pl dqTape np' tp' ∗ CliHwStorageInv pl ∗ openatCap ∗
                fsEntries dqFs entries ∗ m.Heap pa2 sa2
              refine Entails.trans (by dsimp only [rest]; sep_perm : _ ⊢
                (CliAddressRef m.Block remotePtr dqR rName rDev ∗
                  (CliAddressRef m.Block remotePtr dqR rName rDev -∗ CliAddressOwn m.Block remotePtr dqR rName rDev)) ∗ rest) ?_
              exact Entails.trans (sepConj_mono_left rest (sepImp_mp_swap _ _))
                (Entails.trans (by dsimp only [rest]; sep_perm)
                  (decSignalPost_ok_n (np' := np') (tp' := tp') (pa := pa2) (sa := sa2) rfl hpa2 hsa2))))

/-- Single-path happy-path AAPCS64 contract for clean `libsignal_cli_ratchet::decrypt_signal`
(`decryptSignalAtom`) over `mkSynHops evalTry (fun _ sd' => sd')`, parameterized by guard overrides
on `synProtocolOps` / `cliStoresSpqrOps` (keeping all heap/stack budgets definitionally equal). -/
theorem decrypt_signal_happy_ops_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {allowConsumeMk allowAllocFmt : Prop}
    {bobPre : IdentityKey → CryptoGames.LibsignalSession.PrivateKey →
      CryptoGames.LibsignalSession.KeyPair → IdentityKey →
      CryptoGames.LibsignalSession.PublicKey → List (BitVec 8) →
      Option CryptoGames.LibsignalSession.KeyPair → Prop}
    {otrPqrValid : List (BitVec 8) → Prop}
    (m : MallocngIface onExit pl) (hpool : RatchetSmallPool onExit pl ctx m)
    (F : ShaCompress) (K : MlKem)
    (evalTry : ProtoSessionData → SignalMessage → List (BitVec 8) → BitVec 8 →
      List (BitVec 8) → BitVec 8 → List (BitVec 8) →
      HrmEval (List (BitVec 8) × ProtoSessionData × IdentityKey))
    (abortEnv : SepProp) {abortPre : SepProp}
    (sretPtr smPtr remotePtr localPtr sessPtr idPtr nextPtr : BitVec 64)
    (dqSm dqR dqL dqFs dqTape : Dfrac) (entries : FsPath → Option FsEntry)
    (sm : SignalMessage) (smAddrs : Option (List (BitVec 8)))
    (rName : List (BitVec 8)) (rDev : BitVec 8) (lName : List (BitVec 8)) (lDev : BitVec 8)
    (chIdOwn chIdPeers chSess : DirChanges) (tape : List (BitVec 8))
    (physAvail slotsAvail : Nat)
    (hdeps : DecryptHappyDeps onExit pl ctx m)
    (hproto : CliExtProtocol onExit pl ctx m F K
      { synProtocolOps with
        allowConsumeMk := allowConsumeMk
        allowAllocFormat := allowAllocFmt
        bobPre := bobPre } abortPre)
    (hs : CliExtStoresSpqr onExit pl ctx m F K
      { synProtocolOps with
        allowConsumeMk := allowConsumeMk
        allowAllocFormat := allowAllocFmt
        bobPre := bobPre }
      { cliStoresSpqrOps with otrPqrValid := otrPqrValid } abortPre)
    (hrik : ∀ sd sm0 rNm rDv lNm lDv tp pt sd' rik,
      evalTry sd sm0 rNm rDv lNm lDv tp = .ok (pt, sd', rik) →
      sd'.remoteIdentityPublic = sd.remoteIdentityPublic ∧
      decodeIdentityKey sd.remoteIdentityPublic = .ok rik)
    (htry : ∀ sretP stateP senderP receiverP smP nextP dS dR dSm dTp sd0 sdAfter sm0 smA
        sNm sDv32 sDv rNm rDv32 rDv tp pt rik pA sA,
      sDv32.truncate 8 = sDv → rDv32.truncate 8 = rDv →
      evalTry sd0 sm0 sNm sDv rNm rDv tp = .ok (pt, sdAfter, rik) →
      AbiCallOk onExit (pl.atomAddr tryDecryptWithStateAtom.id) ctx
        (synTryDecryptHappySpec m synProtocolOps sretP stateP senderP receiverP smP nextP
          dS dR dSm dTp sd0 sdAfter sm0 smA sNm sDv32 rNm rDv32 tp pt pA sA))
    (hstack : ratchetStack m.mallocStackNeed m.freeStackNeed synProtocolOps cliStoresSpqrOps ≤
      synHrmStack := by omega) :
    AbiCallOk onExit (pl.symAddr ratchetDecryptSignalSym) ctx
      (ratchetDecryptSignalSpec m (mkSynHops evalTry (fun _ sd' => sd')) abortEnv
        sretPtr smPtr remotePtr localPtr sessPtr idPtr nextPtr
        dqSm dqR dqL dqFs dqTape entries sm smAddrs rName rDev lName lDev
        chIdOwn chIdPeers chSess tape physAvail slotsAvail) := by
  refine decrypt_signal_happy_driver_ok m F K evalTry (fun _ sd' => sd') abortEnv
    sretPtr smPtr remotePtr localPtr sessPtr idPtr nextPtr dqSm dqR dqL dqFs dqTape entries
    sm smAddrs rName rDev lName lDev chIdOwn chIdPeers chSess tape physAvail slotsAvail
    hdeps.toCore hs hstack ?_
  intro rb0 r13c prevCap paL saL prevBuf wOpt0 bs336 sd pt sdAfter remoteIk sc rc ppk pkk Out
    hsp0 hf_le hspF_al hf_bnd hsm_ne hsm_al hrem_ne hrem_al hloc_ne hloc_al hrName_le hr_sid hl_sid hsm_ser8 hsm_ser58 hsm_pq
    hsm_ct_max hsm_ct_ser hsm_addrs hpa_in hsa_in hpaL hsaL hpv_lt hpv_24 hpv_ne hpv_al hpv_bnd
    hl336 hwOpt hsv_nz hsv_eq hloc33 hrem33 hrk32 halice33 hpq_ne hsc_eq hrc_eq hppk_eq hppk_ne
    hpkk_eq hpkk_ne hcl_bnd hcl_phys hcl_slots htry_eq htry_dom q_sp q_20 q_21 q_23 q_25 q_27 hsD hcont
  let rem := synHrmStack - 3856
  let spF := rb0.sp - 3856#64
  have hstkS := ratchet_stack_split m synProtocolOps cliStoresSpqrOps synHrmStack hstack
  obtain ⟨hrik_eq, hrik_dec0⟩ := hrik sd sm rName rDev lName lDev tape pt sdAfter remoteIk htry_eq
  have hrik_ne : ¬ sdAfter.remoteIdentityPublic.isEmpty := by
    rw [hrik_eq]; cases h : sd.remoteIdentityPublic with | nil => simp [h] at hrem33 | cons _ _ => simp
  have hrik_dec : decodeIdentityKey sdAfter.remoteIdentityPublic = .ok remoteIk := by
    rw [hrik_eq]; exact hrik_dec0
  have hrik_63 : sdAfter.remoteIdentityPublic.length < 2 ^ 63 := by rw [hrik_eq, hrem33]; decide
  refine Reaches.mono_pre (by dsimp only [spF]; sep_perm)
    (dec_happy_loaded_013c m hdeps (rb0 := rb0) (rb := r13c) (spF := spF) (rem := rem)
      (prevCap := prevCap) (sretPtr := sretPtr) (smPtr := smPtr) (remotePtr := remotePtr)
      (localPtr := localPtr) (sessPtr := sessPtr) (idPtr := idPtr) (prevBuf := prevBuf)
      (wOpt0 := wOpt0) (dqSm := dqSm) (sm := sm) (smAddrs := smAddrs) (bs336 := bs336) (sd := sd)
      (Frame := ptsToUninit sretPtr 48 ∗ CliAddressOwn m.Block remotePtr dqR rName rDev ∗
        CliAddressOwn m.Block localPtr dqL lName lDev ∗
        DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗
        DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
        DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
        CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗ openatCap ∗
        fsEntries dqFs entries ∗ m.Heap paL saL)
      hspF_al hf_bnd (by have := hstkS.2.2.2.1; omega) hsm_ne hpv_lt hpv_24 hpv_ne hpv_al hpv_bnd hl336 hwOpt
      q_sp q_20 q_21 q_23 q_25 q_27 hsD fun r0200 s_sp s_23 hs200 => ?_)
  rcases hpool with ⟨PoolHeap, hpFor⟩
  let paP := paL - SMALL_POOL_ENTRY_PHYS
  let saP := saL - SMALL_POOL_ENTRY_SLOTS
  have hbudL := ratchet_budget_split synProtocolOps cliStoresSpqrOps sm.serialized.length
    sm.ciphertext.length physAvail slotsAvail paL saL hsm_ct_ser hpa_in hsa_in hpaL hsaL
  have hpaL_ge := hbudL.2.2.1
  have hsaL_ge := hbudL.2.2.2.1
  have hpaOrig_le := hbudL.2.2.2.2.1
  have hsaOrig_le := hbudL.2.2.2.2.2
  have hpaP_eq : paL = paP + SMALL_POOL_ENTRY_PHYS := by omega
  have hsaP_eq : saL = saP + SMALL_POOL_ENTRY_SLOTS := by omega
  rw [hpaP_eq, hsaP_eq]
  refine reaches_apply_sub (hpFor.enter paP saP) (by sep_frame; exact Entails.rfl) ?_
  have hcl_sum_p : stage1aPhys sd + stage1bPhys sd + stage2Phys sd = amortizedSessionClonePhysCost sd := by
    dsimp only [stage1aPhys, stage1bPhys, stage2Phys, amortizedSessionClonePhysCost]; omega
  have hcl_sum_s : stage1aSlots sd + stage1bSlots sd + stage2Slots sd = amortizedSessionCloneSlotsCost sd := by
    dsimp only [stage1aSlots, stage1bSlots, stage2Slots, amortizedSessionCloneSlotsCost]; omega
  dsimp only [DecSpillSlots]
  split_seg spF [8, 0x38, 8, 8, 4, 4]
  split_seg (spF + 0x60#64) [8, 0x10]
  split_seg (spF + 0x80#64) [8, 0x10]
  split_seg (spF + 0xa8#64) [16, 8]
  split_seg (spF + 0x610#64) [104, 0x4e8, 96, 0x100, 344, 0x88]
  conv in (SessionStructureOwn m.Block (spF + 0x158#64) .full sd) => unfold SessionStructureOwn
  sym_open_inv as ⟨hss_bnd⟩; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine Reaches.mono_pre (by sep_perm)
    (dec_happy_clone_stage1a m hpFor hdeps rb0 r0200 spF rem paP saP sd _ _
      hspF_al hstkS.2.2.2.2.1 (by omega) (by omega) (by omega) hcl_bnd.1 hcl_bnd.2.1 hcl_bnd.2.2.1
      (by omega) (by omega) s_sp s_23 hs200 fun rb3 o1 o2 o3 b3_sp b3_23 b3_24 b3_25 b3_20 b3_21 b3_22 b3_26 hs3 => ?_)
  refine Reaches.mono_pre (by sep_perm)
    (dec_happy_clone_stage1b m hpFor hdeps rb0 rb3 spF o1 o2 rem (paP - stage1aPhys sd) (saP - stage1aSlots sd)
      sd sc rc _ _ hspF_al hstkS.2.2.2.2.1 (by dsimp only [spF]; bv_omega) (by dsimp only [spF]; bv_omega)
      (by dsimp only [spF]; bv_omega) hsc_eq hrc_eq hcl_bnd (by omega) (by omega)
      b3_sp b3_23 b3_24 b3_25 b3_20 b3_21 b3_22 b3_26 hs3
      fun rb4 scW0 rcOut scTail96 hsc96 b4_sp b4_24 b4_25 b4_26 b4_28 hs4 => ?_)
  refine Reaches.mono_pre (by sep_perm)
    (dec_happy_clone_stage2 m hpFor hdeps rb0 rb4 spF o1 o2 o3 scW0 rcOut
      (sm.messageVersion.zeroExtend 32) scTail96 rem (paP - stage1aPhys sd - stage1bPhys sd)
      (saP - stage1aSlots sd - stage1bSlots sd) sd ppk pkk _ _
      hspF_al hstkS.2.2.2.2.1 (by dsimp only [spF]; bv_omega) hcl_bnd hsv_nz hsv_eq
      hppk_eq hppk_ne hpkk_eq hpkk_ne (by omega) hpq_ne (by simp [hrc_eq]) hsc96
      (by omega) (by omega) b4_sp b4_24 b4_25 b4_26 b4_28 hs4 fun r0690 o_sp hs0690 => ?_)
  let paAfterCl := paP - stage1aPhys sd - stage1bPhys sd - stage2Phys sd
  let saAfterCl := saP - stage1aSlots sd - stage1bSlots sd - stage2Slots sd
  refine reaches_apply_sub (hpFor.exit paAfterCl saAfterCl) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub (dec_repack_ss m.Block spF sd hss_bnd) (by sep_frame; exact Entails.rfl) ?_
  merge_seg spF [8, 0x50]
  merge_seg (spF + 0x60#64) [8, 0x10]
  merge_seg (spF + 0x80#64) [8, 0x10]
  merge_seg (spF + 0xa8#64) [16, 8]
  merge_seg (spF + 0x610#64) [104, 0x4e8, 96, 0x100]
  have hs4d0_ne : spF + 0x4d0#64 ≠ 0#64 := by dsimp only [spF]; bv_omega
  have hs4d0_al : (spF + 0x4d0#64).toNat % 8 = 0 := by dsimp only [spF]; bv_omega
  have hs4d0_48 : (spF + 0x4d0#64).toNat + 48 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hscc0_ne : spF + 0xcc0#64 ≠ 0#64 := by dsimp only [spF]; bv_omega
  have hscc0_al : (spF + 0xcc0#64).toNat % 8 = 0 := by dsimp only [spF]; bv_omega
  have _ : tryDecryptStackNeed m synProtocolOps ≤ rem := hstkS.2.1
  have _ : tryDecryptPhysCost synProtocolOps sm.ciphertext.length ≤ paAfterCl := by omega
  have _ : tryDecryptSlotsCost synProtocolOps sm.ciphertext.length ≤ saAfterCl := by omega
  have _ : sd.localIdentityPublic.length < 2 ^ 63 := by omega
  have _ : sd.remoteIdentityPublic.length < 2 ^ 63 := by omega
  have _ : rName.length < 2 ^ 30 := by omega
  refine reaches_apply_sub
    (Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono_right ctx hproto.maxLogOff))
    (by sep_frame; exact Entails.rfl) ?_
  dsimp only [MaxLogOffCtx]
  split_seg (spF + 0x320#64) [0x1b0, 48, 0xd0]
  sep_rw [cliAddressOwn_as_protocolAddr m.Block remotePtr dqR rName rDev]
  sym_open_inv as ⟨rDev32, hrDev32⟩
  sep_rw [cliAddressOwn_as_protocolAddr m.Block localPtr dqL lName lDev]
  sym_open_inv as ⟨lDev32, hlDev32⟩
  dsimp only [DecClosureEnv]
  refine reaches_with_decSub_n decWin0690Atom 0x0690 0x000 hdeps.no_veneers hdeps.code_dec
    decWin0690Atom_ok rfl fun hsubT hvenT => ?_
  have _ := hsubT; have _ := hvenT decWin0690Atom.id 0x1c
  have hr690 : r0690 = { r0690 with sp := spF } := by cases r0690; dsimp only at o_sp ⊢; rw [o_sp]
  rw [hr690]; sym_steps 7
  sym_call (liftDecAtomOk decWin0690Atom 0x0690
    (htry (spF + 0x4d0#64) (spF + 0xcc0#64) remotePtr localPtr smPtr nextPtr dqR dqL dqSm dqTape
      sd sdAfter sm smAddrs rName rDev32 rDev lName lDev32 lDev tape pt remoteIk paAfterCl saAfterCl
      hrDev32 hlDev32 htry_eq))
  have hsAfterTry := simdV10To15Eq_step (simdV10To15Eq_upd hs0690) ‹CalleeSavedPreserved _ _›
  sym_open_inv as ⟨pa1, sa1, np', tp', hpa1, hsa1⟩
  sep_rw [sepImp_mp_swap (ProtocolAddressOwn m.Block remotePtr dqR rName rDev32)
    (CliAddressOwn m.Block remotePtr dqR rName rDev)]
  sep_rw [sepImp_mp_swap (ProtocolAddressOwn m.Block localPtr dqL lName lDev32)
    (CliAddressOwn m.Block localPtr dqL lName lDev)]
  sep_rw [cliAddressOwn_as_ref m.Block remotePtr dqR rName rDev]
  sep_rw [peek_pollReadyVec_some m.Block (spF + 0x4d0#64) pt]
  rw [← shiftAtomPl_symAddr_apply (pl := pl) (parentId := decryptSignalAtom.id)
      (subId := decWin0690Atom.id) (startOff := 0x0690) (sym := maxLogLevelFilterSym)]
  dsimp only [maxLogLevelFilterSym]; sym_steps 2; sym_branch _hne2; sym_steps 5; sym_branch _hlog_lo
  exit_dec_sub pl ctx 0x07bc#64; sym_bind_regs r07bc
  sep_rw [sepImp_mp_swap (ptsToU64 (spF + 0x4d0#64) .full resultOkNeg2Word)
    (PollReadyVecResultOwn m.Block (spF + 0x4d0#64) (some pt))]
  (apply reaches_clean_ctx ctx; (case h => infer_instance); (case hdup => sep_cancel))
  refine Reaches.mono_pre (by dsimp only [DecSpillSlots, DecClosureEnv, spF]; sep_perm)
    (dec_happy_set_state_and_rik_07bc m hdeps hproto (rb0 := rb0) (rb := r07bc) (spF := spF)
      (rem := rem) (pa := pa1) (sa := sa1) (sretPtr := sretPtr) (smPtr := smPtr)
      (remotePtr := remotePtr) (localPtr := localPtr) (sessPtr := sessPtr) (idPtr := idPtr)
      (msgVer32 := sm.messageVersion.zeroExtend 32) (sd := sd) (sd'' := sdAfter) (pt := pt)
      (remoteIk := remoteIk)
      (Frame := CliAddressRef m.Block remotePtr dqR rName rDev ∗
        (CliAddressRef m.Block remotePtr dqR rName rDev -∗ CliAddressOwn m.Block remotePtr dqR rName rDev) ∗
        SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗
        CliAddressOwn m.Block localPtr dqL lName lDev ∗
        DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗
        DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
        DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
        CoinsState pl dqTape np' tp' ∗ CliHwStorageInv pl ∗ openatCap ∗ fsEntries dqFs entries)
      hspF_al hf_bnd hstkS.2.2.2.2.2 trivial hrik_ne hrik_dec hrik_63 rfl rfl rfl (simdV10To15Eq_upd hsAfterTry)
      fun r201c s_sp s_0 s_8 s_19 s_22 s_27 s_28 hs201c =>
        Reaches.mono_pre (by dsimp only [spF]; sep_perm)
          (hcont r201c pa1 sa1 np' tp' (by omega) (by omega)
            (Nat.le_trans hpaOrig_le (by omega)) (Nat.le_trans hsaOrig_le (by omega))
            s_sp s_0 s_8 s_19 s_22 s_27 s_28 hs201c))

/-- Single-path happy-path AAPCS64 contract for clean `libsignal_cli_ratchet::decrypt_signal`
(`decryptSignalAtom`) over `mkSynHops evalTry (fun _ sd' => sd')`, parameterized by a happy-path
`try_decrypt_with_state<Coins>` contract (`synTryDecryptHappySpec`) and narrow `DecryptHappyDeps`. -/
theorem decrypt_signal_happy_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (hpool : RatchetSmallPool onExit pl ctx m)
    (F : ShaCompress) (K : MlKem)
    (evalTry : ProtoSessionData → SignalMessage → List (BitVec 8) → BitVec 8 →
      List (BitVec 8) → BitVec 8 → List (BitVec 8) →
      HrmEval (List (BitVec 8) × ProtoSessionData × IdentityKey))
    (abortEnv : SepProp) {abortPre : SepProp}
    (sretPtr smPtr remotePtr localPtr sessPtr idPtr nextPtr : BitVec 64)
    (dqSm dqR dqL dqFs dqTape : Dfrac) (entries : FsPath → Option FsEntry)
    (sm : SignalMessage) (smAddrs : Option (List (BitVec 8)))
    (rName : List (BitVec 8)) (rDev : BitVec 8) (lName : List (BitVec 8)) (lDev : BitVec 8)
    (chIdOwn chIdPeers chSess : DirChanges) (tape : List (BitVec 8))
    (physAvail slotsAvail : Nat)
    (hdeps : DecryptHappyDeps onExit pl ctx m)
    (hproto : CliExtProtocol onExit pl ctx m F K synProtocolOps abortPre)
    (hs : CliExtStoresSpqr onExit pl ctx m F K synProtocolOps cliStoresSpqrOps abortPre)
    (hrik : ∀ sd sm0 rNm rDv lNm lDv tp pt sd' rik,
      evalTry sd sm0 rNm rDv lNm lDv tp = .ok (pt, sd', rik) →
      sd'.remoteIdentityPublic = sd.remoteIdentityPublic ∧
      decodeIdentityKey sd.remoteIdentityPublic = .ok rik)
    (htry : ∀ sretP stateP senderP receiverP smP nextP dS dR dSm dTp sd0 sdAfter sm0 smA
        sNm sDv32 sDv rNm rDv32 rDv tp pt rik pA sA,
      sDv32.truncate 8 = sDv → rDv32.truncate 8 = rDv →
      evalTry sd0 sm0 sNm sDv rNm rDv tp = .ok (pt, sdAfter, rik) →
      AbiCallOk onExit (pl.atomAddr tryDecryptWithStateAtom.id) ctx
        (synTryDecryptHappySpec m synProtocolOps sretP stateP senderP receiverP smP nextP
          dS dR dSm dTp sd0 sdAfter sm0 smA sNm sDv32 rNm rDv32 tp pt pA sA))
    (hstack : ratchetStack m.mallocStackNeed m.freeStackNeed synProtocolOps cliStoresSpqrOps ≤
      synHrmStack := by omega) :
    AbiCallOk onExit (pl.symAddr ratchetDecryptSignalSym) ctx
      (ratchetDecryptSignalSpec m (mkSynHops evalTry (fun _ sd' => sd')) abortEnv
        sretPtr smPtr remotePtr localPtr sessPtr idPtr nextPtr
        dqSm dqR dqL dqFs dqTape entries sm smAddrs rName rDev lName lDev
        chIdOwn chIdPeers chSess tape physAvail slotsAvail) := by
  have hpeq : synProtocolOps =
      { synProtocolOps with
        allowConsumeMk := synProtocolOps.allowConsumeMk
        allowAllocFormat := synProtocolOps.allowAllocFormat
        bobPre := synProtocolOps.bobPre } := rfl
  have hseq : cliStoresSpqrOps =
      { cliStoresSpqrOps with otrPqrValid := cliStoresSpqrOps.otrPqrValid } := rfl
  exact decrypt_signal_happy_ops_ok (allowConsumeMk := synProtocolOps.allowConsumeMk)
    (allowAllocFmt := synProtocolOps.allowAllocFormat) (bobPre := synProtocolOps.bobPre)
    (otrPqrValid := cliStoresSpqrOps.otrPqrValid)
    m hpool F K evalTry abortEnv sretPtr smPtr remotePtr localPtr sessPtr idPtr nextPtr
    dqSm dqR dqL dqFs dqTape entries sm smAddrs rName rDev lName lDev chIdOwn chIdPeers chSess
    tape physAvail slotsAvail hdeps (hpeq ▸ hproto) (hseq ▸ hpeq ▸ hs) hrik htry hstack

end Stages

end BugInjection.Proofs.Computational.SynRatchet.DecryptSignalHappy
