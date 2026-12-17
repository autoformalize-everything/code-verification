/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs
public import LibsignalBinary.Proofs.Cli.StoresDefs
public import LibsignalBinary.Proofs.Cli.StoresSpecs
public import LibsignalBinary.Proofs.Cli.StoresSessionPreKey1 -- proof-setup: allow-public-import
import VerifiedLibraries.MuslRust
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Cli.StoresDrop1
import LibsignalBinary.Proofs.Cli.StoresSessionPreKey2
import GeneratedLean.CliAtoms

/-!
# `libsignal_cli::stores::IdentityFiles` Vtables, Trait Methods, & Own-Dir Polls (`Cli.StoresIdentity1`)

Proves the 5 `DynFutureVtableLoaded` `.rodata` lemmas, the 5 async trait-method `AbiCallOk`
contracts (`get_identity`, `save_identity`, `is_trusted_identity`, `get_identity_key_pair`,
`get_local_registration_id`), and the `0-sorry` `{closure#0}` poll contracts for
`IdentityFiles::get_identity_key_pair` (`53i`) and `IdentityFiles::get_local_registration_id`
(`77i`) in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.StoresIdentity1

open Arm64
open Arm64.Process (ProcessOutcome)
open LibsignalBinary.Proofs.Runtime.Defs (openatCap)
open AtomSep (
  AbiSpec AbiCallOk Dfrac MachineRegs CalleeSavedPreserved SepProp SepPersistent
  Entails Reaches ReachesAt regsOwn StackBelow emp emp_sepConj fdCredit fsEntries
  ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToU128 ptsToUninit ptsTo_nil ptsTo_append ptsToUninit_add ptsToUninit_zero
  sepExists_intro sepExists_elim pure_sepConj_elim_left pure_sepConj_intro_left
  sepConj_assoc sepConj_mono sepConj_mono_left sepConj_mono_right bupd_intro
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open CryptoGames.LibsignalSession (IdentityKey PrivateKey)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.RustStd (
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
)
open LibsignalBinary.Proofs.Runtime.AllocShims (
  rust_no_alloc_shim_in_runtime_ctx rust_alloc_in_runtime_ctx
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  resultOkNeg2Word speTagBaseWord isSpeStringTag
  SignalProtocolErrorOwn SignalProtocolErrorValOwn SignalProtocolErrorAnyOwn
  ResultNeg2AnyErrOwn RustVecU8Own
  PublicKeyAt IdentityKeyAt PrivateKeyAt IdentityKeyPairAt ProtoSessionData
)
open LibsignalBinary.Proofs.Cli.IoDefs (FILE_CAP)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (
  DirOwn CliStoresDropPlacement
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  dealloc_no_refund_in_runtime_ctx reaches_bind_framed
  reaches_forget_ptsTo reaches_forget_vecHdr24 reaches_forget_vec_data ofNat64_eq_zero_iff
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (
  getIdentityFutVtAtom saveIdentityFutVtAtom isTrustedIdentityFutVtAtom
  getIdentityKeyPairFutVtAtom getLocalRegistrationIdFutVtAtom
  getIdentityPollAtom saveIdentityPollAtom isTrustedIdentityPollAtom
  getIdentityKeyPairPollAtom getLocalRegistrationIdPollAtom
  evalGetIdentityKeyPair evalGetLocalRegId
  PollReadyIdentityKeyPairResultOwn PollReadyU32ResultOwn
  BoxedFuture16SelfOwn BoxedFuture24AddrOwn BoxedFuture32Ptr3Own BoxedFuture32TrustOwn
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs (
  getIdentitySpec saveIdentitySpec isTrustedIdentitySpec
  getIdentityKeyPairSpec getLocalRegistrationIdSpec
  boxed16SelfTraitSpec boxed24AddrTraitSpec boxed32Ptr3TraitSpec
)
open LibsignalBinary.Proofs.Cli.StoresDefs (
  DIR_GET_PHYS DIR_GET_SLOTS
  regIdFileBytes idKeyPairFileBytes identitiesDirBytes
  tryFromIdentityKeyPair DirValidRead dirGetOpt
  IdentityKeyPairResultOwn
  dirGetSpec_frameX16 dirGetSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.StoresSpecs (
  identityKeyPairTryFromSpec_frameX16 identityKeyPairTryFromSpec_frameX30
  CliStoresPlacement CliStoresCodeCtxPart2 CliStoresCodeCtxPart3
  CliStoresDataCtxPart1 CliStoresDataCtxPart2 CliStoresLoadedCtx
  CliStoresExtDeps CliStoresIntraDeps
)
open LibsignalBinary.Proofs.Cli.StoresSessionPreKey1 (
  pers_pair DynFutureVtableLoaded dyn_future_vtable_of_rodata
  dirGetOpt_length_le_file_cap reaches_materialize_uninit
  leBytes64_word64_exact leBytes128_word128_exact
  ptsToU64_pair_eq split_ptsTo_word64 split_ptsTo_word128
  pure_intro_left Relocatable HeadRelocatable
  relocatable_ptsTo relocatable_ptsToU8 headRelocatable_speAnyOwn
)
open LibsignalBinary.Proofs.Cli.StoresSessionPreKey2 (
  rodata_dir_ptsTo ptsTo_split40 speOwn_to_any cmn_neg2_ne
)
open LibsignalBinary.Generated.Cli (
  lanon_003f00a79e91920624d59726495b7b90_13Atom
  lanon_003f00a79e91920624d59726495b7b90_17Atom
  lanon_003f00a79e91920624d59726495b7b90_51Atom
  lanon_003f00a79e91920624d59726495b7b90_67Atom
  rNvXs4_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_13IdentityFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits16IdentityKeyStore12get_identityAtom
  rNvXs4_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_13IdentityFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits16IdentityKeyStore13save_identityAtom
  rNvXs4_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_13IdentityFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits16IdentityKeyStore19is_trusted_identityAtom
  rNvXs4_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_13IdentityFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits16IdentityKeyStore21get_identity_key_pairAtom
  rNvXs4_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_13IdentityFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits16IdentityKeyStore25get_local_registration_idAtom
)

attribute [local simp]
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  dirGetSpec_frameX16 dirGetSpec_frameX30
  identityKeyPairTryFromSpec_frameX16 identityKeyPairTryFromSpec_frameX30

abbrev getIdentityAtom := rNvXs4_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_13IdentityFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits16IdentityKeyStore12get_identityAtom
abbrev saveIdentityAtom := rNvXs4_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_13IdentityFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits16IdentityKeyStore13save_identityAtom
abbrev isTrustedIdentityAtom := rNvXs4_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_13IdentityFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits16IdentityKeyStore19is_trusted_identityAtom
abbrev getIdentityKeyPairAtom := rNvXs4_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_13IdentityFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits16IdentityKeyStore21get_identity_key_pairAtom
abbrev getLocalRegistrationIdAtom := rNvXs4_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_13IdentityFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits16IdentityKeyStore25get_local_registration_idAtom

abbrev regIdFileAtom := lanon_003f00a79e91920624d59726495b7b90_13Atom
abbrev idKeyPairFileAtom := lanon_003f00a79e91920624d59726495b7b90_17Atom
abbrev identitiesDirAtom := lanon_003f00a79e91920624d59726495b7b90_51Atom
abbrev malformedMsgAtom := lanon_003f00a79e91920624d59726495b7b90_67Atom

/-! ## 1. `dyn Future` Vtables & `.rodata` Slices -/

theorem get_identity_vtable_loaded (pl : LinkPlacement) :
    CliStoresLoadedCtx pl ⊢ DynFutureVtableLoaded pl getIdentityFutVtAtom getIdentityPollAtom 24 :=
  Entails.trans (by unfold CliStoresLoadedCtx CliStoresDataCtxPart2; sep_cancel)
    (dyn_future_vtable_of_rodata pl getIdentityFutVtAtom getIdentityPollAtom 24)

theorem save_identity_vtable_loaded (pl : LinkPlacement) :
    CliStoresLoadedCtx pl ⊢ DynFutureVtableLoaded pl saveIdentityFutVtAtom saveIdentityPollAtom 32 :=
  Entails.trans (by unfold CliStoresLoadedCtx CliStoresDataCtxPart2; sep_cancel)
    (dyn_future_vtable_of_rodata pl saveIdentityFutVtAtom saveIdentityPollAtom 32)

theorem is_trusted_identity_vtable_loaded (pl : LinkPlacement) :
    CliStoresLoadedCtx pl ⊢ DynFutureVtableLoaded pl isTrustedIdentityFutVtAtom isTrustedIdentityPollAtom 32 :=
  Entails.trans (by unfold CliStoresLoadedCtx CliStoresDataCtxPart2; sep_cancel)
    (dyn_future_vtable_of_rodata pl isTrustedIdentityFutVtAtom isTrustedIdentityPollAtom 32)

theorem get_identity_key_pair_vtable_loaded (pl : LinkPlacement) :
    CliStoresLoadedCtx pl ⊢ DynFutureVtableLoaded pl getIdentityKeyPairFutVtAtom getIdentityKeyPairPollAtom 16 :=
  Entails.trans (by unfold CliStoresLoadedCtx CliStoresDataCtxPart2; sep_cancel)
    (dyn_future_vtable_of_rodata pl getIdentityKeyPairFutVtAtom getIdentityKeyPairPollAtom 16)

theorem get_local_registration_id_vtable_loaded (pl : LinkPlacement) :
    CliStoresLoadedCtx pl ⊢ DynFutureVtableLoaded pl getLocalRegistrationIdFutVtAtom getLocalRegistrationIdPollAtom 16 :=
  Entails.trans (by unfold CliStoresLoadedCtx CliStoresDataCtxPart2; sep_cancel)
    (dyn_future_vtable_of_rodata pl getLocalRegistrationIdFutVtAtom getLocalRegistrationIdPollAtom 16)

theorem rodata_reg_id_file_ptsTo (pl : LinkPlacement) :
    CliStoresLoadedCtx pl ⊢
      ⌜(pl.atomAddr regIdFileAtom.id).toNat + regIdFileBytes.length ≤ 2 ^ 64⌝ ∗
      ptsTo (pl.atomAddr regIdFileAtom.id) .discarded regIdFileBytes :=
  Entails.trans (by unfold CliStoresLoadedCtx CliStoresDataCtxPart1; sep_cancel)
    (rodata_dir_ptsTo regIdFileAtom pl regIdFileBytes)

theorem rodata_id_key_pair_file_ptsTo (pl : LinkPlacement) :
    CliStoresLoadedCtx pl ⊢
      ⌜(pl.atomAddr idKeyPairFileAtom.id).toNat + idKeyPairFileBytes.length ≤ 2 ^ 64⌝ ∗
      ptsTo (pl.atomAddr idKeyPairFileAtom.id) .discarded idKeyPairFileBytes :=
  Entails.trans (by unfold CliStoresLoadedCtx CliStoresDataCtxPart1; sep_cancel)
    (rodata_dir_ptsTo idKeyPairFileAtom pl idKeyPairFileBytes)

theorem rodata_identities_dir_ptsTo (pl : LinkPlacement) :
    CliStoresLoadedCtx pl ⊢
      ⌜(pl.atomAddr identitiesDirAtom.id).toNat + identitiesDirBytes.length ≤ 2 ^ 64⌝ ∗
      ptsTo (pl.atomAddr identitiesDirAtom.id) .discarded identitiesDirBytes :=
  Entails.trans (by unfold CliStoresLoadedCtx CliStoresDataCtxPart1; sep_cancel)
    (rodata_dir_ptsTo identitiesDirAtom pl identitiesDirBytes)

theorem rodata_malformed_msg_ptsTo (pl : LinkPlacement) :
    CliStoresLoadedCtx pl ⊢
      ⌜(pl.atomAddr malformedMsgAtom.id).toNat + malformedMsgAtom.bytes.length ≤ 2 ^ 64⌝ ∗
      ptsTo (pl.atomAddr malformedMsgAtom.id) .discarded malformedMsgAtom.bytes :=
  Entails.trans (by unfold CliStoresLoadedCtx CliStoresDataCtxPart1; sep_cancel)
    (rodata_dir_ptsTo malformedMsgAtom pl malformedMsgAtom.bytes)

/-! ## 2. Five Async Trait-Method `Box::new(Future)` Contracts -/

private theorem mov_w_trunc8 (x : BitVec 64) :
    BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
        BitVec.zeroExtend 64 (BitVec.truncate 32 x)))) = BitVec.truncate 8 x := by
  rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) = 0#64 from rfl, BitVec.zero_or]
  apply BitVec.eq_of_toNat_eq; simp

theorem identity_files_get_identity_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {sessDec : List (BitVec 8) → Option (List (List (BitVec 8)) × Option ProtoSessionData)}
    {sessEnc : List (List (BitVec 8)) → Option ProtoSessionData → Option (List (BitVec 8))}
    {sessDeserBounded : _} {sessSerBounded : _} {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat}
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots)
    (selfPtr addrPtr : BitVec 64) (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.atomAddr getIdentityAtom.id) ctx
      (getIdentitySpec m selfPtr addrPtr physAvail slotsAvail) := by
  have hcode : ctx ⊢ CodeAtomLoaded getIdentityAtom pl :=
    hctx.trans (by unfold CliStoresLoadedCtx CliStoresCodeCtxPart2; sep_cancel)
  have hven14 := hpl.no_veneers getIdentityAtom.id 0x14; have hven20 := hpl.no_veneers getIdentityAtom.id 0x20
  have hshim := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) (pl := pl) hpl.runtime hext.runtimeCtx
  have halloc := rust_alloc_in_runtime_ctx m physAvail slotsAvail hpl.runtime hext.runtimeCtx hext.mallocCtx
  apply AbiCallOk.of_exact_stack; intro rb _hsp; dsimp only [getIdentitySpec, boxed24AddrTraitSpec]
  sym_open_inv as ⟨hx0, hx1, hphys, hslots⟩; subst hx0 hx1
  sym_stack_alloc 32; sym_steps; sym_call hshim; sym_steps
  have hpure_alloc : 1 ≤ (24#64 : BitVec 64).toNat ∧ (24#64 : BitVec 64).toNat ≤ MAX_MALLOC_REQ ∧
      (8#64 : BitVec 64).toNat ≤ 16 ∧ (8#64 : BitVec 64).toNat ≤ (24#64 : BitVec 64).toNat ∧
      mallocPhysCost (24#64 : BitVec 64).toNat ≤ physAvail ∧ mallocSlotsCost (24#64 : BitVec 64).toNat ≤ slotsAvail :=
    ⟨by decide, by decide, by decide, by decide, hphys, hslots⟩
  sym_call halloc; sym_open_inv as ⟨hnew_ne, hnew_al16, _, hnew_bnd⟩; sym_branch hbr_oom
  · exfalso; simp at hbr_oom; exact hnew_ne hbr_oom
  · sym_steps; sym_stack_free; sym_ret; unfold BoxedFuture24AddrOwn
    simp only [show ∀ p : BitVec 64, (p + 16#64) + 1#64 = p + 17#64 from fun _ => by bv_omega, ← ptsToU64_pair_eq]
    refine Entails.trans ?_ (bupd_intro _); sep_cancel; exact ⟨hnew_ne, by omega, hnew_bnd⟩

theorem identity_files_save_identity_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {sessDec : List (BitVec 8) → Option (List (List (BitVec 8)) × Option ProtoSessionData)}
    {sessEnc : List (List (BitVec 8)) → Option ProtoSessionData → Option (List (BitVec 8))}
    {sessDeserBounded : _} {sessSerBounded : _} {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat}
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots)
    (selfPtr addrPtr keyPtr : BitVec 64) (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.atomAddr saveIdentityAtom.id) ctx
      (saveIdentitySpec m selfPtr addrPtr keyPtr physAvail slotsAvail) := by
  have hcode : ctx ⊢ CodeAtomLoaded saveIdentityAtom pl :=
    hctx.trans (by unfold CliStoresLoadedCtx CliStoresCodeCtxPart2; sep_cancel)
  have hven1c := hpl.no_veneers saveIdentityAtom.id 0x1c; have hven28 := hpl.no_veneers saveIdentityAtom.id 0x28
  have hshim := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) (pl := pl) hpl.runtime hext.runtimeCtx
  have halloc := rust_alloc_in_runtime_ctx m physAvail slotsAvail hpl.runtime hext.runtimeCtx hext.mallocCtx
  apply AbiCallOk.of_exact_stack; intro rb _hsp; dsimp only [saveIdentitySpec, boxed32Ptr3TraitSpec]
  sym_open_inv as ⟨hx0, hx1, hx2, hphys, hslots⟩; subst hx0 hx1 hx2
  sym_stack_alloc 48; sym_steps; sym_call hshim; sym_steps
  have hpure_alloc : 1 ≤ (32#64 : BitVec 64).toNat ∧ (32#64 : BitVec 64).toNat ≤ MAX_MALLOC_REQ ∧
      (8#64 : BitVec 64).toNat ≤ 16 ∧ (8#64 : BitVec 64).toNat ≤ (32#64 : BitVec 64).toNat ∧
      mallocPhysCost (32#64 : BitVec 64).toNat ≤ physAvail ∧ mallocSlotsCost (32#64 : BitVec 64).toNat ≤ slotsAvail :=
    ⟨by decide, by decide, by decide, by decide, hphys, hslots⟩
  sym_call halloc; sym_open_inv as ⟨hnew_ne, hnew_al16, _, hnew_bnd⟩; sym_branch hbr_oom
  · exfalso; simp at hbr_oom; exact hnew_ne hbr_oom
  · sym_steps; sym_stack_free; sym_ret; unfold BoxedFuture32Ptr3Own
    simp only [show ∀ p : BitVec 64, (p + 16#64) + 8#64 = p + 24#64 from fun _ => by bv_omega,
      show ∀ p : BitVec 64, (p + 24#64) + 1#64 = p + 25#64 from fun _ => by bv_omega, ← ptsToU64_pair_eq]
    refine Entails.trans ?_ (bupd_intro _); sep_cancel; exact ⟨hnew_ne, by omega, hnew_bnd⟩

theorem identity_files_is_trusted_identity_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {sessDec : List (BitVec 8) → Option (List (List (BitVec 8)) × Option ProtoSessionData)}
    {sessEnc : List (List (BitVec 8)) → Option ProtoSessionData → Option (List (BitVec 8))}
    {sessDeserBounded : _} {sessSerBounded : _} {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat}
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots)
    (selfPtr addrPtr keyPtr : BitVec 64) (dir : BitVec 8) (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.atomAddr isTrustedIdentityAtom.id) ctx
      (isTrustedIdentitySpec m selfPtr addrPtr keyPtr dir physAvail slotsAvail) := by
  have hcode : ctx ⊢ CodeAtomLoaded isTrustedIdentityAtom pl :=
    hctx.trans (by unfold CliStoresLoadedCtx CliStoresCodeCtxPart2; sep_cancel)
  have hven20 := hpl.no_veneers isTrustedIdentityAtom.id 0x20
  have hven2c := hpl.no_veneers isTrustedIdentityAtom.id 0x2c
  have hshim := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) (pl := pl) hpl.runtime hext.runtimeCtx
  have halloc := rust_alloc_in_runtime_ctx m physAvail slotsAvail hpl.runtime hext.runtimeCtx hext.mallocCtx
  apply AbiCallOk.of_exact_stack; intro rb _hsp; dsimp only [isTrustedIdentitySpec]
  sym_open_inv as ⟨hx0, hx1, hx2, hx3, hphys, hslots⟩; subst hx0 hx1 hx2
  sym_stack_alloc 48; sym_steps; sym_call hshim; sym_steps
  have hpure_alloc : 1 ≤ (32#64 : BitVec 64).toNat ∧ (32#64 : BitVec 64).toNat ≤ MAX_MALLOC_REQ ∧
      (8#64 : BitVec 64).toNat ≤ 16 ∧ (8#64 : BitVec 64).toNat ≤ (32#64 : BitVec 64).toNat ∧
      mallocPhysCost (32#64 : BitVec 64).toNat ≤ physAvail ∧ mallocSlotsCost (32#64 : BitVec 64).toNat ≤ slotsAvail :=
    ⟨by decide, by decide, by decide, by decide, hphys, hslots⟩
  sym_call halloc; sym_open_inv as ⟨hnew_ne, hnew_al16, _, hnew_bnd⟩; sym_branch hbr_oom
  · exfalso; simp at hbr_oom; exact hnew_ne hbr_oom
  · sym_steps; sym_stack_free; rw [mov_w_trunc8, hx3]; sym_ret; unfold BoxedFuture32TrustOwn
    simp only [show ∀ p : BitVec 64, (p + 16#64) + 8#64 = p + 24#64 from fun _ => by bv_omega,
      show ∀ p : BitVec 64, (p + 24#64) + 1#64 = p + 25#64 from fun _ => by bv_omega,
      show ∀ p : BitVec 64, (p + 25#64) + 1#64 = p + 26#64 from fun _ => by bv_omega, ← ptsToU64_pair_eq]
    refine Entails.trans ?_ (bupd_intro _); sep_cancel; exact ⟨hnew_ne, by omega, hnew_bnd⟩

set_option hygiene false in
local macro "prove_boxed16_self_trait" fnAtom:ident "," specDef:ident : tactic =>
  `(tactic| (
    have hcode : ctx ⊢ CodeAtomLoaded $fnAtom pl :=
      hctx.trans (by unfold CliStoresLoadedCtx CliStoresCodeCtxPart2; sep_cancel)
    have hven10 := hpl.no_veneers ($fnAtom).id 0x10; have hven1c := hpl.no_veneers ($fnAtom).id 0x1c
    have hshim := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) (pl := pl) hpl.runtime hext.runtimeCtx
    have halloc := rust_alloc_in_runtime_ctx m physAvail slotsAvail hpl.runtime hext.runtimeCtx hext.mallocCtx
    apply AbiCallOk.of_exact_stack; intro rb _hsp; unfold $specDef:ident boxed16SelfTraitSpec; dsimp only
    sym_open_inv as ⟨hx0, hphys, hslots⟩; subst hx0
    sym_stack_alloc 32; sym_steps; sym_call hshim; sym_steps
    have hpure_alloc : 1 ≤ (16#64 : BitVec 64).toNat ∧ (16#64 : BitVec 64).toNat ≤ MAX_MALLOC_REQ ∧
        (8#64 : BitVec 64).toNat ≤ 16 ∧ (8#64 : BitVec 64).toNat ≤ (16#64 : BitVec 64).toNat ∧
        mallocPhysCost (16#64 : BitVec 64).toNat ≤ physAvail ∧ mallocSlotsCost (16#64 : BitVec 64).toNat ≤ slotsAvail :=
      ⟨by decide, by decide, by decide, by decide, hphys, hslots⟩
    sym_call halloc; sym_open_inv as ⟨hnew_ne, hnew_al16, _, hnew_bnd⟩; sym_branch hbr_oom
    · exfalso; simp at hbr_oom; exact hnew_ne hbr_oom
    · sym_steps; sym_stack_free; sym_ret; unfold BoxedFuture16SelfOwn
      simp only [show ∀ p : BitVec 64, (p + 8#64) + 1#64 = p + 9#64 from fun _ => by bv_omega]
      refine Entails.trans ?_ (bupd_intro _); sep_cancel; exact ⟨hnew_ne, by omega, hnew_bnd⟩))

theorem identity_files_get_identity_key_pair_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {sessDec : List (BitVec 8) → Option (List (List (BitVec 8)) × Option ProtoSessionData)}
    {sessEnc : List (List (BitVec 8)) → Option ProtoSessionData → Option (List (BitVec 8))}
    {sessDeserBounded : _} {sessSerBounded : _} {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat}
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots)
    (selfPtr : BitVec 64) (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.atomAddr getIdentityKeyPairAtom.id) ctx
      (getIdentityKeyPairSpec m selfPtr physAvail slotsAvail) := by
  prove_boxed16_self_trait getIdentityKeyPairAtom, getIdentityKeyPairSpec

theorem identity_files_get_local_registration_id_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {sessDec : List (BitVec 8) → Option (List (List (BitVec 8)) × Option ProtoSessionData)}
    {sessEnc : List (List (BitVec 8)) → Option ProtoSessionData → Option (List (BitVec 8))}
    {sessDeserBounded : _} {sessSerBounded : _} {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat}
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots)
    (selfPtr : BitVec 64) (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.atomAddr getLocalRegistrationIdAtom.id) ctx
      (getLocalRegistrationIdSpec m selfPtr physAvail slotsAvail) := by
  prove_boxed16_self_trait getLocalRegistrationIdAtom, getLocalRegistrationIdSpec

/-! ## 3. `Relocatable 72` & `IdentityFiles::get_identity_key_pair::{closure#0}` (`53i`) -/

private theorem reaches_sep_apply {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {Src P Q R : SepProp} {post : BitVec 64 → SepProp}
    (h : P ⊢ Q) (hperm : Src ⊢ P ∗ R)
    (hk : Reaches onExit pc (Q ∗ R) post) :
    Reaches onExit pc Src post :=
  Reaches.mono_pre (Entails.trans hperm (sepConj_mono_left _ h)) hk

@[expose] def CsAboveX23 (rb0 r : MachineRegs) : Prop :=
  CalleeSavedPreserved
    { rb0 with
      x19 := r.x19, x20 := r.x20, x21 := r.x21, x22 := r.x22, x29 := r.x29, sp := r.sp } r

private theorem reaches_join {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P : SepProp} {rb0 rbC : MachineRegs} {sp0 x19_0 x20_0 x29_0 : BitVec 64} {Q : SepProp}
    (hsp : rbC.sp = sp0) (hx19 : rbC.x19 = x19_0) (hx20 : rbC.x20 = x20_0) (hx29 : rbC.x29 = x29_0)
    (hcs : CsAboveX23 rb0 rbC) (hperm : P ⊢ regsOwn rbC ∗ Q) :
    Reaches onExit pc P (fun pc' => ⌜pc' = pc⌝ ∗
      ∃ₛ rbJ : MachineRegs,
        ⌜rbJ.sp = sp0 ∧ rbJ.x19 = x19_0 ∧ rbJ.x20 = x20_0 ∧ rbJ.x29 = x29_0 ∧
          CsAboveX23 rb0 rbJ⌝ ∗
        regsOwn rbJ ∗ Q) := by
  refine Reaches.mono_pre hperm (Reaches.mono_post (fun _ => sepConj_mono_right _ ?_) (ReachesAt.refl onExit pc _))
  refine Entails.trans ?_ (sepExists_intro _ rbC)
  exact pure_sepConj_intro_left ⟨hsp, hx19, hx20, hx29, hcs⟩ Entails.rfl

theorem HeadRelocatable.toRelocatable {sz : Nat} {okW0 : BitVec 64 → Prop} {P : BitVec 64 → SepProp}
    (hsz : 8 ≤ sz := by decide) (hP : HeadRelocatable sz okW0 P) : Relocatable sz P := by
  intro ptr hptr
  refine Entails.trans (hP ptr hptr) ?_
  apply sepExists_elim; intro w0; apply sepExists_elim; intro bsTail; apply sepExists_elim; intro H
  apply pure_sepConj_elim_left; rintro ⟨_, hlen, hrec⟩
  have hw_len : (leBytes64 w0).length = 8 := rfl
  have htot : (leBytes64 w0).length + bsTail.length ≤ 2 ^ 64 := by omega
  have hf : ∀ q : BitVec 64, ptsTo q .full (leBytes64 w0 ++ bsTail) =
      (ptsToU64 q .full w0 ∗ ptsTo (q + 8#64) .full bsTail) := by
    intro q; unfold ptsToU64; rw [ptsTo_append htot, hw_len]
  rw [← sepConj_assoc, ← hf ptr]
  refine Entails.trans ?_ (sepExists_intro _ (leBytes64 w0 ++ bsTail))
  refine Entails.trans ?_ (sepExists_intro _ H)
  refine pure_intro_left ⟨by simp [hw_len, hlen]; omega, fun dst hdst => ?_⟩
  rw [hf dst, sepConj_assoc]; exact hrec dst hdst

theorem relocatable_speAnyOwn (block : BitVec 64 → Nat → SepProp) :
    Relocatable 48 (fun p => SignalProtocolErrorAnyOwn block p .full) :=
  HeadRelocatable.toRelocatable (by decide) (headRelocatable_speAnyOwn block)

theorem relocatable_identityKeyPairAt (ik : IdentityKey) (sk : PrivateKey) :
    Relocatable 64 (fun p => IdentityKeyPairAt p .full ik sk) := by
  have hik : ik.publicKey.bytes.toList.length = 32 := ik.publicKey.bytes.2
  have hsk : sk.bytes.toList.length = 32 := sk.bytes.2
  have h1 : Relocatable 32 (fun p => IdentityKeyAt p .full ik) :=
    Relocatable.bound_left (relocatable_ptsTo ik.publicKey.bytes.toList hik)
  have h2 : Relocatable 32 (fun p => PrivateKeyAt p .full sk) :=
    Relocatable.bound_left (relocatable_ptsTo sk.bytes.toList hsk)
  unfold IdentityKeyPairAt
  exact Relocatable.bound_left (h1.seq h2)

theorem relocatable_pollReadyIdentityKeyPairResultOwn (block : BitVec 64 → Nat → SepProp)
    (optKp : Option (IdentityKey × PrivateKey)) :
    Relocatable 72 (fun p => PollReadyIdentityKeyPairResultOwn block p optKp) := by
  cases optKp with
  | some kp =>
    rcases kp with ⟨ik, sk⟩
    dsimp only [PollReadyIdentityKeyPairResultOwn]
    refine Relocatable.sepExists fun pad7 => Relocatable.congr (fun p _ => ?_)
      (Relocatable.bound_pure_left (pad7.length = 7) fun hp7 =>
        (relocatable_ptsToU8 0#8).seq ((relocatable_identityKeyPairAt ik sk).seq (relocatable_ptsTo pad7 hp7)))
    rw [show BitVec.ofNat 64 1 = 1#64 from rfl, show BitVec.ofNat 64 64 = 64#64 from rfl,
      show (p + 1#64) + 64#64 = p + 65#64 by bv_omega]
    exact ⟨by sep_perm, by sep_perm⟩
  | none =>
    dsimp only [PollReadyIdentityKeyPairResultOwn]
    refine Relocatable.sepExists fun pad7 => Relocatable.sepExists fun tail16 => Relocatable.congr (fun p _ => ?_)
      (Relocatable.bound_pure_left (pad7.length = 7 ∧ tail16.length = 16) fun ⟨hp7, ht16⟩ =>
        (relocatable_ptsToU8 1#8).seq ((relocatable_ptsTo pad7 hp7).seq
          ((relocatable_speAnyOwn block).seq (relocatable_ptsTo tail16 ht16))))
    rw [show BitVec.ofNat 64 1 = 1#64 from rfl, show BitVec.ofNat 64 7 = 7#64 from rfl,
      show BitVec.ofNat 64 48 = 48#64 from rfl,
      show (p + 1#64) + 7#64 = p + 8#64 by bv_omega, show (p + 8#64) + 48#64 = p + 56#64 by bv_omega]
    exact ⟨by sep_perm, by sep_perm⟩

theorem idKpResultOwn_to_pollReady (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (res : Except _ (IdentityKey × PrivateKey)) :
    IdentityKeyPairResultOwn block p res ⊢ PollReadyIdentityKeyPairResultOwn block p res.toOption := by
  cases res with
  | ok kp => rcases kp with ⟨ik, sk⟩; exact Entails.rfl
  | error err =>
    dsimp only [IdentityKeyPairResultOwn, PollReadyIdentityKeyPairResultOwn, Except.toOption]
    apply sepExists_elim; intro pad7; apply sepExists_elim; intro tail16
    apply pure_sepConj_elim_left; intro hp
    refine Entails.trans ?_ (sepExists_intro _ pad7)
    refine Entails.trans ?_ (sepExists_intro _ tail16)
    refine pure_sepConj_intro_left hp ?_
    sep_rw [speOwn_to_any]; sep_cancel

theorem ptsTo_split72 (p : BitVec 64) {bs : List (BitVec 8)} (h : bs.length = 72) :
    ptsTo p .full bs =
      (ptsToU128 p .full (word128OfBytesLE bs 0) ∗
       ptsToU128 (p + 16#64) .full (word128OfBytesLE (bs.drop 16) 0) ∗
       ptsToU128 (p + 32#64) .full (word128OfBytesLE (bs.drop 32) 0) ∗
       ptsToU128 (p + 48#64) .full (word128OfBytesLE (bs.drop 48) 0) ∗
       ptsToU64 (p + 64#64) .full (word64OfBytesLE (bs.drop 64) 0)) := by
  rw [split_ptsTo_word128 p (n := 56) h,
    split_ptsTo_word128 (p + 16#64) (n := 40) (by simp [h]),
    split_ptsTo_word128 ((p + 16#64) + 16#64) (n := 24) (by simp [h]),
    split_ptsTo_word128 (((p + 16#64) + 16#64) + 16#64) (n := 8) (by simp [h])]
  simp only [List.drop_drop, Nat.reduceAdd]; unfold ptsToU64
  rw [leBytes64_word64_exact (xs := bs.drop 64) (by simp [h]),
    show (p + 16#64) + 16#64 = p + 32#64 by bv_omega,
    show (p + 32#64) + 16#64 = p + 48#64 by bv_omega,
    show (p + 48#64) + 16#64 = p + 64#64 by bv_omega]

private theorem ptsTo_leBytes128_pair (p : BitVec 64) (a b : BitVec 128) :
    ptsTo p .full (leBytes128 a ++ leBytes128 b) =
      (ptsToU128 p .full a ∗ ptsToU128 (p + 16#64) .full b) := by
  have ha : (leBytes128 a).length = 16 := rfl; have hb : (leBytes128 b).length = 16 := rfl
  unfold ptsToU128; rw [ptsTo_append (by omega), ha]

private theorem intro_ptsTo_nil (p : BitVec 64) (dq : Dfrac) (C P : SepProp) :
    C ∗ P ⊢ C ∗ ptsTo p dq [] ∗ P := by
  rw [ptsTo_nil, emp_sepConj]; exact Entails.rfl

theorem dirLookup_eq (ch : List (List (BitVec 8) × List (BitVec 8))) (nm : List (BitVec 8)) :
    ExtDepsStoresLayout.dirLookup ch nm = StoresDefs.dirLookup ch nm := by
  induction ch with | nil => rfl | cons kv _ ih => rcases kv with ⟨_, _⟩; simp only [ExtDepsStoresLayout.dirLookup, StoresDefs.dirLookup, ih]

theorem dirUpsert_eq (ch : List (List (BitVec 8) × List (BitVec 8))) (nm val : List (BitVec 8)) :
    ExtDepsStoresLayout.dirUpsert ch nm val = StoresDefs.dirUpsert ch nm val := by
  induction ch with | nil => rfl | cons kv _ ih => rcases kv with ⟨_, _⟩; simp only [ExtDepsStoresLayout.dirUpsert, StoresDefs.dirUpsert, ih]

theorem dirGetOpt_eq (entries : FsPath → Option FsEntry) (db : List (BitVec 8)) (ch : List (List (BitVec 8) × List (BitVec 8))) (nm : List (BitVec 8)) :
    ExtDepsStoresLayout.dirGetOpt entries db ch nm = StoresDefs.dirGetOpt entries db ch nm := by
  unfold ExtDepsStoresLayout.dirGetOpt StoresDefs.dirGetOpt; rw [dirLookup_eq]; rfl

theorem dirValidRead_iff (entries : FsPath → Option FsEntry) (db : List (BitVec 8)) (ch : List (List (BitVec 8) × List (BitVec 8))) (nm : List (BitVec 8)) :
    ExtDepsStoresLayout.DirValidRead entries db ch nm ↔ StoresDefs.DirValidRead entries db ch nm := by
  unfold ExtDepsStoresLayout.DirValidRead StoresDefs.DirValidRead; rw [dirLookup_eq]; rfl

@[expose] def getIdKpPollAtomSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (sretPtr futPtr selfPtr : BitVec 64)
    (dqOwn dqPath dqFn dqFs : Dfrac)
    (entries : FsPath → Option FsEntry) (chOwn : List (List (BitVec 8) × List (BitVec 8)))
    (physAvail slotsAvail codecPhys codecSlots : Nat) : AbiSpec where
  stackNeed := 32944 + Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed))
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = futPtr ∧ sretPtr.toNat + 72 ≤ 2 ^ 64 ∧
      (pl.atomAddr idKeyPairFileAtom.id).toNat + idKeyPairFileBytes.length ≤ 2 ^ 64 ∧
      DirValidRead entries [] chOwn idKeyPairFileBytes ∧
      DIR_GET_PHYS + codecPhys ≤ physAvail ∧ DIR_GET_SLOTS + codecSlots ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 72 ∗
    BoxedFuture16SelfOwn m.Block futPtr selfPtr 0#8 ∗
    DirOwn m.Block selfPtr 1#64 0 dqOwn chOwn ∗
    ptsTo 1#64 dqPath [] ∗
    ptsTo (pl.atomAddr idKeyPairFileAtom.id) dqFn idKeyPairFileBytes ∗
    openatCap ∗ fsEntries dqFs entries ∗ m.Heap physAvail slotsAvail
  post := fun _ _ =>
    PollReadyIdentityKeyPairResultOwn m.Block sretPtr (evalGetIdentityKeyPair entries chOwn) ∗
    BoxedFuture16SelfOwn m.Block futPtr selfPtr 1#8 ∗
    DirOwn m.Block selfPtr 1#64 0 dqOwn chOwn ∗
    ptsTo 1#64 dqPath [] ∗
    ptsTo (pl.atomAddr idKeyPairFileAtom.id) dqFn idKeyPairFileBytes ∗
    openatCap ∗ fsEntries dqFs entries ∗
    m.Heap (physAvail - (DIR_GET_PHYS + codecPhys)) (slotsAvail - (DIR_GET_SLOTS + codecSlots))

set_option maxHeartbeats 400000 in
theorem identity_files_get_identity_key_pair_poll_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {sessDec : List (BitVec 8) → Option (List (List (BitVec 8)) × Option ProtoSessionData)}
    {sessEnc : List (List (BitVec 8)) → Option ProtoSessionData → Option (List (BitVec 8))}
    {sessDeserBounded : _} {sessSerBounded : _} {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat}
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots)
    {allowDirPut : Prop} (hintra : CliStoresIntraDeps onExit pl ctx m allowDirPut)
    (sretPtr futPtr selfPtr : BitVec 64) (dqOwn dqPath dqFn dqFs : Dfrac)
    (entries : FsPath → Option FsEntry) (chOwn : List (List (BitVec 8) × List (BitVec 8)))
    (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.atomAddr getIdentityKeyPairPollAtom.id) ctx
      (getIdKpPollAtomSpec m sretPtr futPtr selfPtr dqOwn dqPath dqFn dqFs entries chOwn
        physAvail slotsAvail keyCodecPhys keyCodecSlots) := by
  have hcode : ctx ⊢ CodeAtomLoaded getIdentityKeyPairPollAtom pl :=
    hctx.trans (by unfold CliStoresLoadedCtx CliStoresCodeCtxPart3; sep_cancel)
  have hv38 := hpl.no_veneers getIdentityKeyPairPollAtom.id 0x38
  have hv54 := hpl.no_veneers getIdentityKeyPairPollAtom.id 0x54
  have hv68 := hpl.no_veneers getIdentityKeyPairPollAtom.id 0x68
  have hdropPl : CliStoresDropPlacement pl := { runtime := hpl.runtime, no_veneers := hpl.no_veneers }
  let maxSt := Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed))
  have hf_le : m.freeStackNeed ≤ 32768 + maxSt := by
    have : m.freeStackNeed ≤ maxSt :=
      Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right 64 _))
    omega
  apply AbiCallOk.of_exact_stack; intro rb _hsp; dsimp only [getIdKpPollAtomSpec]
  sym_open_inv as ⟨hx8, hx0, hsret, hfn_bnd, hvread, hphys, hslots⟩; subst hx8 hx0
  unfold BoxedFuture16SelfOwn; sym_open_inv as ⟨hfut_ne, hfut_al, hfut_bnd⟩
  rw [show 32944 + maxSt = 176 + (32768 + maxSt) by omega]
  sym_stack_alloc 176; let spF := rb.sp - 176#64
  have hspF : spF.toNat + 176 ≤ 2 ^ 64 := by
    dsimp +zetaDelta only [spF]; rw [BitVec.toNat_sub_of_le (by bv_omega)]; have := rb.sp.isLt; change _ - 176 + 176 ≤ _; omega
  have h8_bnd : (spF + 8#64).toNat + 72 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by change spF.toNat + 8 < _; omega)]; change spF.toNat + 8 + 72 ≤ _; omega
  have h80_bnd : (spF + 80#64).toNat + 48 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by change spF.toNat + 80 < _; omega)]; change spF.toNat + 80 + 48 ≤ _; omega
  sym_steps to 0x38
  rw [show (rb.sp - 176#64) + 128#64 - 48#64 = spF + 80#64 by dsimp +zetaDelta only [spF]; bv_omega]
  have hsplit128 : ptsToUninit spF 128 =
      (ptsToUninit spF 8 ∗ ptsToUninit (spF + 8#64) 72 ∗ ptsToUninit (spF + 80#64) 48) := by
    have h1 := ptsToUninit_add (addr := spF) (m := 8) (n := 120) (by decide)
    have h2 := ptsToUninit_add (addr := spF + 8#64) (m := 72) (n := 48) (by decide)
    change ptsToUninit spF 128 = _
    rw [show (128 : Nat) = 8 + 120 from rfl, h1, show spF + BitVec.ofNat 64 8 = spF + 8#64 from rfl,
        show (120 : Nat) = 72 + 48 from rfl, h2, show (spF + 8#64) + BitVec.ofNat 64 72 = spF + 80#64 by bv_omega]
  dsimp +zetaDelta only [spF] at hsplit128; rw [hsplit128]
  have hget_pre : ((rb.sp - 176#64) + 80#64).toNat + 48 ≤ 2 ^ 64 ∧ (1#64 : BitVec 64).toNat + ([] : List (BitVec 8)).length ≤ 2 ^ 64 ∧
      (pl.atomAddr idKeyPairFileAtom.id).toNat + idKeyPairFileBytes.length ≤ 2 ^ 64 ∧
      DirValidRead entries [] chOwn idKeyPairFileBytes ∧ DIR_GET_PHYS ≤ physAvail ∧ DIR_GET_SLOTS ≤ slotsAvail :=
    ⟨h80_bnd, by decide, hfn_bnd, hvread, by omega, by omega⟩
  sym_call (hintra.dir_get_ok ((rb.sp - 176#64) + 80#64) selfPtr 1#64 (pl.atomAddr idKeyPairFileAtom.id)
    dqOwn dqPath dqFn dqFs entries [] chOwn idKeyPairFileBytes physAvail slotsAvail)
  sym_bind_regs rbAfterGet
  have hcs0 : CsAboveX23 rb rbAfterGet := by
    have hc : CalleeSavedPreserved _ rb_ret := ‹_›
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      hc.d8_eq, hc.d9_eq, hc.d10_eq, hc.d11_eq, hc.d12_eq, hc.d13_eq, hc.d14_eq, hc.d15_eq⟩
  let p1 := physAvail - DIR_GET_PHYS; let s1 := slotsAvail - DIR_GET_SLOTS
  let pEnd := physAvail - (DIR_GET_PHYS + keyCodecPhys); let sEnd := slotsAvail - (DIR_GET_SLOTS + keyCodecSlots)
  have hjoin : ReachesAt onExit (pl.atomAddr getIdentityKeyPairPollAtom.id + 0x3c#64)
      (pl.atomAddr getIdentityKeyPairPollAtom.id + 0x88#64)
      (ctx ∗ regsOwn rbAfterGet ∗ StackBelow (rb.sp - 176#64) (32768 + maxSt) ∗
        ptsToUninit ((rb.sp - 176#64) + 8#64) 72 ∗
        ResultNeg2AnyErrOwn m.Block 24 (RustVecU8Own m.Block) ((rb.sp - 176#64) + 80#64) .full
          (dirGetOpt entries [] chOwn idKeyPairFileBytes) ∗
        m.Heap p1 s1)
      (∃ₛ rbJ : MachineRegs,
        ⌜rbJ.sp = rb.sp - 176#64 ∧ rbJ.x19 = rb.x0 ∧ rbJ.x20 = rb.x8 ∧ rbJ.x29 = (rb.sp - 176#64) + 128#64 ∧
          CsAboveX23 rb rbJ⌝ ∗
        regsOwn rbJ ∗ StackBelow (rb.sp - 176#64) (32768 + maxSt) ∗
        PollReadyIdentityKeyPairResultOwn m.Block ((rb.sp - 176#64) + 8#64) (evalGetIdentityKeyPair entries chOwn) ∗
        ptsToUninit ((rb.sp - 176#64) + 80#64) 48 ∗
        m.Heap pEnd sEnd) := by
    unfold ReachesAt; dsimp +zetaDelta only [rbAfterGet]
    have heval_eq : evalGetIdentityKeyPair entries chOwn =
        match dirGetOpt entries [] chOwn idKeyPairFileBytes with
        | none => none | some bs => (tryFromIdentityKeyPair bs).toOption := by
      unfold evalGetIdentityKeyPair; rw [dirGetOpt_eq]; rfl
    rw [heval_eq]
    cases hget : dirGetOpt entries [] chOwn idKeyPairFileBytes with
    | none =>
      dsimp only [ResultNeg2AnyErrOwn]
      refine Reaches.mono_pre (by
        sep_rw [headRelocatable_speAnyOwn m.Block ((rb.sp - 176#64) + 80#64) h80_bnd]; exact Entails.rfl) ?_
      sym_open_inv as ⟨w0, bsTail, Hspe, hw0_ne, htail_len, hrec_spe⟩
      rw [ptsTo_split40 (((rb.sp - 176#64) + 80#64) + 8#64) htail_len,
        show ((rb.sp - 176#64) + 80#64) + 8#64 = (rb.sp - 176#64) + 88#64 by bv_omega,
        show ((rb.sp - 176#64) + 88#64) + 8#64 = (rb.sp - 176#64) + 96#64 by bv_omega,
        show ((rb.sp - 176#64) + 88#64) + 16#64 = (rb.sp - 176#64) + 104#64 by bv_omega,
        show ((rb.sp - 176#64) + 88#64) + 24#64 = (rb.sp - 176#64) + 112#64 by bv_omega]
      have hsplit72 : ptsToUninit ((rb.sp - 176#64) + 8#64) 72 =
          (ptsToUninit ((rb.sp - 176#64) + 8#64) 8 ∗
           ptsToUninit ((rb.sp - 176#64) + 16#64) 16 ∗
           ptsToUninit ((rb.sp - 176#64) + 32#64) 16 ∗
           ptsToUninit ((rb.sp - 176#64) + 48#64) 16 ∗
           ptsToUninit ((rb.sp - 176#64) + 64#64) 16) := by
        have a1 := ptsToUninit_add (addr := (rb.sp - 176#64) + 8#64) (m := 8) (n := 64) (by decide)
        have a2 := ptsToUninit_add (addr := (rb.sp - 176#64) + 16#64) (m := 16) (n := 48) (by decide)
        have a3 := ptsToUninit_add (addr := (rb.sp - 176#64) + 32#64) (m := 16) (n := 32) (by decide)
        have a4 := ptsToUninit_add (addr := (rb.sp - 176#64) + 48#64) (m := 16) (n := 16) (by decide)
        rw [show (8 : Nat) + 64 = 72 from rfl, show ((rb.sp - 176#64) + 8#64) + BitVec.ofNat 64 8 = (rb.sp - 176#64) + 16#64 by bv_omega] at a1
        rw [show (16 : Nat) + 48 = 64 from rfl, show ((rb.sp - 176#64) + 16#64) + BitVec.ofNat 64 16 = (rb.sp - 176#64) + 32#64 by bv_omega] at a2
        rw [show (16 : Nat) + 32 = 48 from rfl, show ((rb.sp - 176#64) + 32#64) + BitVec.ofNat 64 16 = (rb.sp - 176#64) + 48#64 by bv_omega] at a3
        rw [show (16 : Nat) + 16 = 32 from rfl, show ((rb.sp - 176#64) + 48#64) + BitVec.ofNat 64 16 = (rb.sp - 176#64) + 64#64 by bv_omega] at a4
        rw [a1, a2, a3, a4]
      rw [hsplit72]
      sep_rw [Entails.of_eq (ptsToU64_pair_eq ((rb.sp - 176#64) + 80#64) w0 (word64OfBytesLE bsTail 0))]
      sep_rw [Entails.of_eq (ptsToU64_pair_eq ((rb.sp - 176#64) + 96#64) (word64OfBytesLE (bsTail.drop 8) 0) (word64OfBytesLE (bsTail.drop 16) 0))]
      sym_steps to 0x48; sym_branch hbr_cmn
      · sym_steps to 0x88
        refine reaches_materialize_uninit (((rb.sp - 176#64) + 8#64) + 1#64) 7 (by sep_frame; exact Entails.rfl) fun pad7 hpad7 => ?_
        refine reaches_materialize_uninit ((rb.sp - 176#64) + 64#64) 16 (by sep_frame; exact Entails.rfl) fun tail16 htail16 => ?_
        refine reaches_forget_ptsTo ((rb.sp - 176#64) + 80#64) 16 (by sep_frame; exact Entails.rfl) rfl ?_
        refine reaches_forget_ptsTo ((rb.sp - 176#64) + 96#64) 16 (by sep_frame; exact Entails.rfl) rfl ?_
        refine reaches_forget_ptsTo ((rb.sp - 176#64) + 112#64) 16 (by sep_frame; exact Entails.rfl) rfl ?_
        have hm48 : (ptsToUninit ((rb.sp - 176#64) + 80#64) 16 ∗ ptsToUninit ((rb.sp - 176#64) + 96#64) 16 ∗
            ptsToUninit ((rb.sp - 176#64) + 112#64) 16) = ptsToUninit ((rb.sp - 176#64) + 80#64) 48 := by
          have b1 := ptsToUninit_add (addr := (rb.sp - 176#64) + 80#64) (m := 16) (n := 32) (by decide)
          have b2 := ptsToUninit_add (addr := (rb.sp - 176#64) + 96#64) (m := 16) (n := 16) (by decide)
          rw [show (16 : Nat) + 32 = 48 from rfl, show ((rb.sp - 176#64) + 80#64) + BitVec.ofNat 64 16 = (rb.sp - 176#64) + 96#64 by bv_omega] at b1
          rw [show (16 : Nat) + 16 = 32 from rfl, show ((rb.sp - 176#64) + 96#64) + BitVec.ofNat 64 16 = (rb.sp - 176#64) + 112#64 by bv_omega] at b2
          rw [← b2, ← b1]
        sep_rw [Entails.of_eq hm48]
        have h16_bnd : ((rb.sp - 176#64) + 16#64).toNat + 48 ≤ 2 ^ 64 := by
          dsimp +zetaDelta only [spF] at hspF
          rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by change (rb.sp - 176#64).toNat + 16 < _; omega)]
          change (rb.sp - 176#64).toNat + 16 + 48 ≤ _; omega
        sep_rw [Entails.of_eq (ptsToU64_pair_eq ((rb.sp - 176#64) + 16#64) w0 (word64OfBytesLE bsTail 0)).symm]
        sep_rw [Entails.of_eq (ptsToU64_pair_eq ((rb.sp - 176#64) + 32#64) (word64OfBytesLE (bsTail.drop 8) 0) (word64OfBytesLE (bsTail.drop 16) 0)).symm]
        have h40 := (ptsTo_split40 ((rb.sp - 176#64) + 24#64) htail_len).symm
        rw [show ((rb.sp - 176#64) + 24#64) + 8#64 = (rb.sp - 176#64) + 32#64 by bv_omega,
          show ((rb.sp - 176#64) + 24#64) + 16#64 = ((rb.sp - 176#64) + 32#64) + 8#64 by bv_omega,
          show ((rb.sp - 176#64) + 24#64) + 24#64 = (rb.sp - 176#64) + 48#64 by bv_omega] at h40
        have hu128_eq : ptsTo ((rb.sp - 176#64) + 48#64) .full (leBytes128 (word128OfBytesLE (bsTail.drop 24) 0)) =
            ptsToU128 ((rb.sp - 176#64) + 48#64) .full (word128OfBytesLE (bsTail.drop 24) 0) := rfl
        rw [hu128_eq, show ((rb.sp - 176#64) + 16#64) + 8#64 = (rb.sp - 176#64) + 24#64 by bv_omega]
        sep_rw [Entails.of_eq h40]
        rw [show (rb.sp - 176#64) + 24#64 = ((rb.sp - 176#64) + 16#64) + 8#64 by bv_omega]
        have hu8_eq : ptsTo ((rb.sp - 176#64) + 8#64) .full
            [BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64))] =
            ptsToU8 ((rb.sp - 176#64) + 8#64) .full 1#8 := rfl
        rw [hu8_eq]
        have hpack_none : (ptsToU8 ((rb.sp - 176#64) + 8#64) .full 1#8 ∗
            ptsTo (((rb.sp - 176#64) + 8#64) + 1#64) .full pad7 ∗
            SignalProtocolErrorAnyOwn m.Block ((rb.sp - 176#64) + 16#64) .full ∗
            ptsTo ((rb.sp - 176#64) + 64#64) .full tail16) ⊢
            PollReadyIdentityKeyPairResultOwn m.Block ((rb.sp - 176#64) + 8#64) none := by
          unfold PollReadyIdentityKeyPairResultOwn
          refine Entails.trans ?_ (sepExists_intro _ pad7); refine Entails.trans ?_ (sepExists_intro _ tail16)
          rw [show ((rb.sp - 176#64) + 8#64) + 8#64 = (rb.sp - 176#64) + 16#64 by bv_omega,
              show ((rb.sp - 176#64) + 8#64) + 56#64 = (rb.sp - 176#64) + 64#64 by bv_omega]
          exact pure_sepConj_intro_left ⟨h8_bnd, hpad7, htail16⟩ (by sep_perm)
        refine reaches_sep_apply (hrec_spe ((rb.sp - 176#64) + 16#64) h16_bnd) (by sep_frame; exact Entails.rfl) ?_
        refine reaches_sep_apply hpack_none (by sep_frame; exact Entails.rfl) ?_
        refine reaches_sep_apply
          (m.Heap_mono (phys := p1) (slots := s1) (phys' := pEnd) (slots' := sEnd)
            (by dsimp +zetaDelta only [p1, pEnd]; omega) (by dsimp +zetaDelta only [s1, sEnd]; omega))
          (by sep_frame; exact Entails.rfl) ?_
        sym_bind_regs rbJ
        have hcs_none : CsAboveX23 rb rbJ := by
          have hc : CalleeSavedPreserved _ rb_ret := ‹_›
          exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            hc.d8_eq, hc.d9_eq, hc.d10_eq, hc.d11_eq, hc.d12_eq, hc.d13_eq, hc.d14_eq, hc.d15_eq⟩
        exact reaches_join rfl rfl rfl rfl hcs_none (by sep_cancel)
      · exfalso; simp at hbr_cmn; exact cmn_neg2_ne hw0_ne hbr_cmn
    | some bs =>
      dsimp only [ResultNeg2AnyErrOwn]; sym_open_inv as ⟨pad16, _, _, hpad16⟩
      rw [show ((rb.sp - 176#64) + 80#64) + 8#64 = (rb.sp - 176#64) + 88#64 by bv_omega,
          show ((rb.sp - 176#64) + 80#64) + BitVec.ofNat 64 (8 + 24) = (rb.sp - 176#64) + 112#64 by bv_omega]
      unfold RustVecU8Own; sym_open_inv as ⟨capB, bufB, _, hleB, h63B, hneB, hbufB⟩
      have hlen_fc : bs.length ≤ FILE_CAP := dirGetOpt_length_le_file_cap hvread hget
      rw [show ((rb.sp - 176#64) + 88#64) + 8#64 = (rb.sp - 176#64) + 96#64 by bv_omega,
          show ((rb.sp - 176#64) + 88#64) + 16#64 = (rb.sp - 176#64) + 104#64 by bv_omega]
      sep_rw [Entails.of_eq (ptsToU64_pair_eq ((rb.sp - 176#64) + 80#64) resultOkNeg2Word (BitVec.ofNat 64 capB))]
      sep_rw [Entails.of_eq (ptsToU64_pair_eq ((rb.sp - 176#64) + 96#64) bufB (BitVec.ofNat 64 bs.length))]
      sym_steps to 0x54
      refine reaches_forget_ptsTo ((rb.sp - 176#64) + 80#64) 16 (by sep_frame; exact Entails.rfl) rfl ?_
      refine reaches_forget_ptsTo ((rb.sp - 176#64) + 96#64) 16 (by sep_frame; exact Entails.rfl) rfl ?_
      refine reaches_forget_ptsTo ((rb.sp - 176#64) + 112#64) 16 (by sep_frame; exact Entails.rfl) hpad16 ?_
      have hm48 : (ptsToUninit ((rb.sp - 176#64) + 80#64) 16 ∗ ptsToUninit ((rb.sp - 176#64) + 96#64) 16 ∗
          ptsToUninit ((rb.sp - 176#64) + 112#64) 16) = ptsToUninit ((rb.sp - 176#64) + 80#64) 48 := by
        have b1 := ptsToUninit_add (addr := (rb.sp - 176#64) + 80#64) (m := 16) (n := 32) (by decide)
        have b2 := ptsToUninit_add (addr := (rb.sp - 176#64) + 96#64) (m := 16) (n := 16) (by decide)
        rw [show (16 : Nat) + 32 = 48 from rfl, show ((rb.sp - 176#64) + 80#64) + BitVec.ofNat 64 16 = (rb.sp - 176#64) + 96#64 by bv_omega] at b1
        rw [show (16 : Nat) + 16 = 32 from rfl, show ((rb.sp - 176#64) + 96#64) + BitVec.ofNat 64 16 = (rb.sp - 176#64) + 112#64 by bv_omega] at b2
        rw [← b2, ← b1]
      sep_rw [Entails.of_eq hm48]
      by_cases hc0 : capB = 0
      · subst hc0; have hbs0 : bs = [] := List.eq_nil_of_length_eq_zero (by omega); subst hbs0
        simp only [↓reduceIte, List.length_nil]; refine Reaches.mono_pre (intro_ptsTo_nil bufB .full _ _) ?_
        have htf_pre : ((rb.sp - 176#64) + 8#64).toNat + 72 ≤ 2 ^ 64 ∧
            bufB.toNat + ([] : List (BitVec 8)).length ≤ 2 ^ 64 ∧
            ([] : List (BitVec 8)).length ≤ FILE_CAP ∧ keyCodecPhys ≤ p1 ∧ keyCodecSlots ≤ s1 :=
          ⟨h8_bnd, by have := bufB.isLt; simp; omega, by decide,
            by dsimp +zetaDelta only [p1]; omega, by dsimp +zetaDelta only [s1]; omega⟩
        sym_call (hext.identity_key_pair_try_from_ok ((rb.sp - 176#64) + 8#64) bufB .full [] p1 s1)
        sym_open_inv as ⟨paT, saT, hpaT, hsaT⟩; simp only [ptsTo_nil bufB .full, emp_sepConj]
        sep_rw [idKpResultOwn_to_pollReady m.Block ((rb.sp - 176#64) + 8#64) (tryFromIdentityKeyPair [])]
        sep_rw [m.Heap_mono (phys := paT) (slots := saT) (phys' := pEnd) (slots' := sEnd)
          (by dsimp +zetaDelta only [p1, pEnd] at *; omega) (by dsimp +zetaDelta only [s1, sEnd] at *; omega)]
        have hc_tf : CalleeSavedPreserved _ rb_ret := ‹_›; sym_steps to 0x88; sym_bind_regs rbJ
        have hcs1 : CsAboveX23 rb rbJ :=
          ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            hc_tf.13.trans hcs0.13, hc_tf.14.trans hcs0.14, hc_tf.15.trans hcs0.15, hc_tf.16.trans hcs0.16,
            hc_tf.17.trans hcs0.17, hc_tf.18.trans hcs0.18, hc_tf.19.trans hcs0.19, hc_tf.20.trans hcs0.20⟩
        exact reaches_join rfl rfl rfl rfl hcs1 (by sep_cancel)
      · simp only [hc0, ↓reduceIte]
        have htf_pre : ((rb.sp - 176#64) + 8#64).toNat + 72 ≤ 2 ^ 64 ∧
            bufB.toNat + bs.length ≤ 2 ^ 64 ∧ bs.length ≤ FILE_CAP ∧ keyCodecPhys ≤ p1 ∧ keyCodecSlots ≤ s1 :=
          ⟨h8_bnd, by omega, hlen_fc, by dsimp +zetaDelta only [p1]; omega, by dsimp +zetaDelta only [s1]; omega⟩
        sym_call (hext.identity_key_pair_try_from_ok ((rb.sp - 176#64) + 8#64) bufB .full bs p1 s1)
        sym_open_inv as ⟨paT, saT, hpaT, hsaT⟩
        sep_rw [idKpResultOwn_to_pollReady m.Block ((rb.sp - 176#64) + 8#64) (tryFromIdentityKeyPair bs)]
        sep_rw [m.Heap_mono (phys := paT) (slots := saT) (phys' := pEnd) (slots' := sEnd)
          (by dsimp +zetaDelta only [p1, pEnd] at *; omega) (by dsimp +zetaDelta only [s1, sEnd] at *; omega)]
        sym_bind_regs rbAfterTf
        have hcs1 : CsAboveX23 rb rbAfterTf := by
          have hc_tf : CalleeSavedPreserved _ rb_ret := ‹_›
          exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            hc_tf.13.trans hcs0.13, hc_tf.14.trans hcs0.14, hc_tf.15.trans hcs0.15, hc_tf.16.trans hcs0.16,
            hc_tf.17.trans hcs0.17, hc_tf.18.trans hcs0.18, hc_tf.19.trans hcs0.19, hc_tf.20.trans hcs0.20⟩
        dsimp +zetaDelta only [rbAfterTf]; sym_branch hbr_cbz
        · exfalso; exact hc0 ((ofNat64_eq_zero_iff (by omega)).mp (by simpa using hbr_cbz))
        · refine reaches_forget_vec_data bufB capB bs hleB (by omega) (by sep_frame; exact Entails.rfl) ?_
          sym_steps to 0x68
          sym_call (dealloc_no_refund_in_runtime_ctx m bufB capB pEnd sEnd hdropPl hext.runtimeCtx hext.mallocCtx)
          have hc_fr : CalleeSavedPreserved _ rb_ret := ‹_›; sym_steps to 0x88; sym_bind_regs rbJ
          have hcs2 : CsAboveX23 rb rbJ :=
            ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
              hc_fr.13.trans hcs1.13, hc_fr.14.trans hcs1.14, hc_fr.15.trans hcs1.15, hc_fr.16.trans hcs1.16,
              hc_fr.17.trans hcs1.17, hc_fr.18.trans hcs1.18, hc_fr.19.trans hcs1.19, hc_fr.20.trans hcs1.20⟩
          exact reaches_join rfl rfl rfl rfl hcs2 (by sep_cancel)
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl) hjoin ?_
  sym_open_inv as ⟨rbJ, hspJ, hx19J, hx20J, hx29J, hcsJ⟩
  have hrJ : rbJ = { rbJ with
      sp := rb.sp - 176#64, x19 := rb.x0, x20 := rb.x8, x29 := (rb.sp - 176#64) + 128#64 } := by
    cases rbJ; subst hspJ hx19J hx20J hx29J; rfl
  rw [hrJ]
  refine Reaches.mono_pre (by
    sep_rw [relocatable_pollReadyIdentityKeyPairResultOwn m.Block
      (evalGetIdentityKeyPair entries chOwn) ((rb.sp - 176#64) + 8#64) h8_bnd]; exact Entails.rfl) ?_
  sym_open_inv as ⟨bs72, H72, hbs72, hrec72⟩
  rw [ptsTo_split72 ((rb.sp - 176#64) + 8#64) hbs72,
    show ((rb.sp - 176#64) + 8#64) + 16#64 = (rb.sp - 176#64) + 24#64 by bv_omega,
    show ((rb.sp - 176#64) + 8#64) + 32#64 = (rb.sp - 176#64) + 40#64 by bv_omega,
    show ((rb.sp - 176#64) + 8#64) + 48#64 = (rb.sp - 176#64) + 56#64 by bv_omega,
    show ((rb.sp - 176#64) + 8#64) + 64#64 = (rb.sp - 176#64) + 72#64 by bv_omega]
  have hsret72 : ptsToUninit rb.x8 72 =
      (ptsToUninit rb.x8 16 ∗ ptsToUninit (rb.x8 + 16#64) 32 ∗
       ptsToUninit (rb.x8 + 48#64) 16 ∗ ptsToUninit (rb.x8 + 64#64) 8) := by
    have c1 := ptsToUninit_add (addr := rb.x8) (m := 16) (n := 56) (by decide)
    have c2 := ptsToUninit_add (addr := rb.x8 + 16#64) (m := 32) (n := 24) (by decide)
    have c3 := ptsToUninit_add (addr := rb.x8 + 48#64) (m := 16) (n := 8) (by decide)
    change ptsToUninit rb.x8 72 = _
    rw [show (72 : Nat) = 16 + 56 from rfl, c1, show rb.x8 + BitVec.ofNat 64 16 = rb.x8 + 16#64 from rfl,
        show (56 : Nat) = 32 + 24 from rfl, c2, show (rb.x8 + 16#64) + BitVec.ofNat 64 32 = rb.x8 + 48#64 by bv_omega,
        show (24 : Nat) = 16 + 8 from rfl, c3, show (rb.x8 + 48#64) + BitVec.ofNat 64 16 = rb.x8 + 64#64 by bv_omega]
  rw [hsret72]; sym_steps
  refine reaches_forget_ptsTo ((rb.sp - 176#64) + 8#64) 16 (by sep_frame; exact Entails.rfl) rfl ?_
  refine reaches_forget_ptsTo ((rb.sp - 176#64) + 24#64) 16 (by sep_frame; exact Entails.rfl) rfl ?_
  refine reaches_forget_ptsTo ((rb.sp - 176#64) + 40#64) 16 (by sep_frame; exact Entails.rfl) rfl ?_
  refine reaches_forget_ptsTo ((rb.sp - 176#64) + 56#64) 16 (by sep_frame; exact Entails.rfl) rfl ?_
  refine reaches_forget_ptsTo ((rb.sp - 176#64) + 72#64) 8 (by sep_frame; exact Entails.rfl) rfl ?_
  have hm72 : (ptsToUninit ((rb.sp - 176#64) + 8#64) 16 ∗ ptsToUninit ((rb.sp - 176#64) + 24#64) 16 ∗
      ptsToUninit ((rb.sp - 176#64) + 40#64) 16 ∗ ptsToUninit ((rb.sp - 176#64) + 56#64) 16 ∗
      ptsToUninit ((rb.sp - 176#64) + 72#64) 8) = ptsToUninit ((rb.sp - 176#64) + 8#64) 72 := by
    have d1 := ptsToUninit_add (addr := (rb.sp - 176#64) + 8#64) (m := 16) (n := 56) (by decide)
    have d2 := ptsToUninit_add (addr := (rb.sp - 176#64) + 24#64) (m := 16) (n := 40) (by decide)
    have d3 := ptsToUninit_add (addr := (rb.sp - 176#64) + 40#64) (m := 16) (n := 24) (by decide)
    have d4 := ptsToUninit_add (addr := (rb.sp - 176#64) + 56#64) (m := 16) (n := 8) (by decide)
    rw [show (16 : Nat) + 56 = 72 from rfl, show ((rb.sp - 176#64) + 8#64) + BitVec.ofNat 64 16 = (rb.sp - 176#64) + 24#64 by bv_omega] at d1
    rw [show (16 : Nat) + 40 = 56 from rfl, show ((rb.sp - 176#64) + 24#64) + BitVec.ofNat 64 16 = (rb.sp - 176#64) + 40#64 by bv_omega] at d2
    rw [show (16 : Nat) + 24 = 40 from rfl, show ((rb.sp - 176#64) + 40#64) + BitVec.ofNat 64 16 = (rb.sp - 176#64) + 56#64 by bv_omega] at d3
    rw [show (16 : Nat) + 8 = 24 from rfl, show ((rb.sp - 176#64) + 56#64) + BitVec.ofNat 64 16 = (rb.sp - 176#64) + 72#64 by bv_omega] at d4
    rw [← d4, ← d3, ← d2, ← d1]
  sep_rw [Entails.of_eq hm72]; sep_rw [Entails.of_eq hsplit128.symm]; sym_stack_free
  rw [show 32768 + maxSt + 176 = 32944 + maxSt by omega,
    ptsTo_leBytes128_pair (rb.x8 + 16#64), show (rb.x8 + 16#64) + 16#64 = rb.x8 + 32#64 by bv_omega]
  have hf72 := (ptsTo_split72 rb.x8 hbs72).symm
  unfold ptsToU128 at hf72 ⊢; unfold ptsToU64 at hf72
  refine reaches_sep_apply (Entails.of_eq hf72) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_sep_apply (hrec72 rb.x8 hsret) (by sep_frame; exact Entails.rfl) ?_
  dsimp only [CsAboveX23] at hcsJ
  rcases hcsJ with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  sym_ret; exact ⟨hfut_ne, hfut_al, by omega⟩

end LibsignalBinary.Proofs.Cli.StoresIdentity1
