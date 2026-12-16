/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Cli.HandshakeInitiate1 -- proof-setup: allow-public-import
import VerifiedLibraries.RustStd
import VerifiedLibraries.MuslRust
import LibsignalBinary.Proofs.Common.AtomSepHoareBase
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Protocol.DropGlue
import LibsignalBinary.Proofs.Cli.HandshakeDrops3
import LibsignalBinary.Proofs.Cli.RatchetClone0
import LibsignalBinary.Proofs.Cli.RatchetDrop1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt2
import LibsignalBinary.Proofs.Cli.RatchetEncrypt3

/-!
# `libsignal_cli_handshake::initiate` Step 1 & Shared Cleanups (`+0x03b4..+0x075c`) (`Cli.HandshakeInitiate2b`)

Proves store vtable extractors, scalar clamping helpers, `InitiateParams75c`, shared error cleanup
epilogues (`+0x1570`, `+0x1564`, `+0x1558`, `+0x12d4`, `+0x12c0`, `+0x153c`), ephemeral `baseKp`
generation (`+0x03b4..+0x043c`), `get_identity_key_pair` poll (`+0x043c..+0x05e8`), `1568`-byte
Kyber pre-key clone, `is_same_account`, `InitiateParams75c` staging (`+0x05e8..+0x075c`), and
`initiate_step_3b4_to_75c` in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 20000

public section

namespace LibsignalBinary.Proofs.Cli.HandshakeInitiate2b

open Arm64
open Arm64.Process (ProcessOutcome)
open LibsignalBinary.Proofs.Runtime.Defs (openatCap)
open AtomSep (SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved AbiSpec AbiCallOk
  CodeAtomLoaded StackBelow Reaches ReachesAt emp regsOwn ptsTo ptsToU8 ptsToU16 ptsToU32 ptsToU64
  ptsToU128 ptsToUninit fdCredit fsEntries emp_sepConj sepConj_emp sepConj_comm sepConj_assoc
  sepConj_mono sepConj_mono_left sepConj_mono_right sepExists sepExists_intro sepExists_elim
  sepExists_mono sepExists_sepConj_left pure_sepConj_intro_left pure_sepConj_elim_left sepImp
  sepImp_intro sepImp_mp pers_dup ptsTo_append ptsToUninit_add ptsToUninit_zero)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Common (clampScalarBytes)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30)
open VerifiedLibraries.RustStd (rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30 rdlAllocSpec_frameX16 rdlAllocSpec_frameX30)
open CryptoGames.LibsignalSession (ShaCompress PublicKey PrivateKey KeyPair IdentityKey)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open LibsignalBinary.Proofs.Common.AtomSepHoareBase (listNatSum UninitSegments ptsToUninit_eq_segments)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_no_alloc_shim_in_runtime_ctx rust_alloc_in_runtime_ctx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord speTagBaseWord RustBoxSliceOwn
  RustVecVecU8Own RustVecU8SliceOwn PublicKeyAt PrivateKeyAt KeyPairAt IdentityKeyAt IdentityKeyPairAt
  ProtocolAddressOwn SignalProtocolErrorAnyOwn ProtoSessionData SessionStructureOwn
  OptSessionStructureOwn SessionRecordRawOwn)
open LibsignalBinary.Proofs.Protocol.DropGlue (dropGlueSessionStructureSpec_frameX16 dropGlueSessionStructureSpec_frameX30)
open LibsignalBinary.Proofs.Cli.Coins (CoinsState coinsDraw coinsDraw_fst_length)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmPlacement)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (CliAddressOwn OptPreKeyIdAt OptPublicKeyAt
  PreKeyBundleData PreKeyBundleOwn PollReadyUnitResultOwn DirOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (BoxSliceRegsOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 (isSameAccountBool
  privateKeyDerivePubBytesSpec_frameX16 privateKeyDerivePubBytesSpec_frameX30
  identityKeyIsSameAccountSpec_frameX16 identityKeyIsSameAccountSpec_frameX30)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol3 (x25519Drop32CallSpec_frameX16 x25519Drop32CallSpec_frameX30)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps CliExtProtocol)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (sessionStoreVtAtom identityStoreVtAtom
  getIdentityKeyPairFutVtAtom getIdentityKeyPairSym getLocalRegistrationIdSym saveIdentitySym
  storeSessionSym StoresTraitVtablesLoaded stores_trait_vtables_of_hrm_ctx
  cliAddressOwn_to_protocolAddressOwn protocolAddressOwn_to_cliAddressOwn DynFutureVtableLoaded
  noopRetSpec noopRetSpec_frameX16 noopRetSpec_frameX30 DirValidRead idKeyPairFileBytes
  evalGetIdentityKeyPair PollReadyIdentityKeyPairResultOwn BoxedFuture16SelfOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs (boxed16SelfTraitSpec getIdentityKeyPairSpec
  getIdentityKeyPairPollSpec boxed16SelfTraitSpec_frameX16 boxed16SelfTraitSpec_frameX30)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliStoresSpqrOps CliExtStoresSpqr)
open LibsignalBinary.Proofs.Cli.HrmSpecs (DirChanges)
open LibsignalBinary.Proofs.Cli.HandshakeBase (handshakeInitiateAtom hrm_memcpy_uninit_ok)
open LibsignalBinary.Proofs.Cli.HandshakeDrops3 (handshake_drop_glue_session_structure_hrm_ok)
open LibsignalBinary.Proofs.Cli.HandshakeClone0 (reaches_strip_alloc_pure)
open LibsignalBinary.Proofs.Cli.RatchetClone0 (SimdCsEq simdCsEq_v8_15 pure_eq_emp ptsToU64_pair_eq ofNat64_eq_zero_iff)
open LibsignalBinary.Proofs.Cli.RatchetDrop1 (freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  dealloc_no_refund_in_hrm_ctx reaches_bind_framed reaches_forget_vecHdr24 reaches_merge_uninit)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (SavedRegs96 split_ptsTo_word64 split_ptsTo_word128
  reaches_materialize_uninit reaches_blr_call relocHead_speAny)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt2 (spe_copy_tag_own reaches_forget_ptsTo_len reaches_forget_u64 reaches_forget_u8)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt3 (readSlice_zero_leBytes128_pair
  word128OfBytesLE_leBytes128_pair_0 word128OfBytesLE_leBytes128_pair_16 ptsToU128_pair_eq
  reaches_apply_sub sessionStructure_peek_cap)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate0 (CliHandshakeInitLoadedCtx hsInit_ctx_hrm hsInit_ctx_code initKeyPairFromRaw32 coinsFillUninitDropSpec_frameX16
  coinsFillUninitDropSpec_frameX30 hrm_coins_fill_uninit_drop_ok clampScalar_toList_eq
  reaches_forget_boxed16Self InitiateLocals InitiateWakerSlots initiate_epilogue_350 mul24_bv_eq
  ss_cap_ne_neg1 hs_drop_prev_elems_err)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate1 (regs_eq_of_fields simdCsEq_of_cs
  reaches_pers_extract reaches_clean_ctx neg3_add3_ne_zero_iff sepImp_mp_swap split_ptsTo_word64_dq
  split_ptsTo_word128_dq publicKeyAt_as_wwq split_ptsTo_40_5x64 pack_leBytes64_5 split_ptsTo_48_6x64)

attribute [local simp]
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  dropGlueSessionStructureSpec_frameX16 dropGlueSessionStructureSpec_frameX30
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
  coinsFillUninitDropSpec_frameX16 coinsFillUninitDropSpec_frameX30
  privateKeyDerivePubBytesSpec_frameX16 privateKeyDerivePubBytesSpec_frameX30
  identityKeyIsSameAccountSpec_frameX16 identityKeyIsSameAccountSpec_frameX30
  x25519Drop32CallSpec_frameX16 x25519Drop32CallSpec_frameX30
  boxed16SelfTraitSpec_frameX16 boxed16SelfTraitSpec_frameX30
  noopRetSpec_frameX16 noopRetSpec_frameX30
  readSlice_zero_leBytes128_pair word128OfBytesLE_leBytes128_pair_0 word128OfBytesLE_leBytes128_pair_16

@[local simp] private theorem readSlice_leBytes64_pair (a b : BitVec 64) : AtomSep.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16 = leBytes64 a ++ leBytes64 b := rfl
@[local simp] private theorem word64_leBytes64_pair_0 (a b : BitVec 64) : word64OfBytesLE (leBytes64 a ++ leBytes64 b) 0 = a := by simp
@[local simp] private theorem word64_leBytes64_pair_8 (a b : BitVec 64) : word64OfBytesLE (leBytes64 a ++ leBytes64 b) 8 = b := by simp
@[local simp] private theorem readSlice_leBytes64_pair_8 (a b : BitVec 64) : AtomSep.Pure.readSlice (leBytes64 a ++ leBytes64 b) 8 8 = leBytes64 b := rfl
@[local simp] private theorem readSlice_4_0_4 (b0 b1 b2 b3 : BitVec 8) : AtomSep.Pure.readSlice [b0, b1, b2, b3] 0 4 = [b0, b1, b2, b3] := rfl
@[local simp] private theorem readSlice_7_0_4 (b0 b1 b2 b3 b4 b5 b6 : BitVec 8) : AtomSep.Pure.readSlice [b0, b1, b2, b3, b4, b5, b6] 0 4 = [b0, b1, b2, b3] := rfl
@[local simp] private theorem writeSlice_7_0 (u0 u1 u2 u3 u4 u5 u6 b0 b1 b2 b3 : BitVec 8) : AtomSep.Pure.writeSlice [u0, u1, u2, u3, u4, u5, u6] 0 [b0, b1, b2, b3] = [b0, b1, b2, b3, u4, u5, u6] := rfl
@[local simp] private theorem writeSlice_7_3 (u0 u1 u2 u3 u4 u5 u6 b0 b1 b2 b3 : BitVec 8) : AtomSep.Pure.writeSlice [u0, u1, u2, u3, u4, u5, u6] 3 [b0, b1, b2, b3] = [u0, u1, u2, b0, b1, b2, b3] := rfl
@[local simp] private theorem leBytes32_word32_4 (x0 x1 x2 x3 : BitVec 8) : leBytes32 (word32OfBytesLE [x0, x1, x2, x3] 0) = [x0, x1, x2, x3] := AtomSep.Pure.leBytes32_word32OfBytesLE (xs := [x0, x1, x2, x3]) (off := 0) (by simp)
@[local simp] private theorem truncate8_zeroExtend64 (b : BitVec 8) : BitVec.truncate 8 (BitVec.zeroExtend 64 b) = b := by bv_omega

private theorem uninit_seg (a : BitVec 64) (ns : List Nat) {N : Nat}
    (hsum : listNatSum ns = N := by decide) (hb : listNatSum ns ≤ 2 ^ 64 := by decide) :
    ptsToUninit a N = UninitSegments a ns := hsum ▸ ptsToUninit_eq_segments ns a hb

/-! ## 1. Vtable Extractors, Clamping Helpers, & `InitiateParams75c` -/

theorem vt_slot_get_id_kp {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (hctx : ctx ⊢ CliHandshakeInitLoadedCtx pl) :
    ctx ⊢ ⌜(pl.atomAddr identityStoreVtAtom.id).toNat % 8 = 0 ∧ (pl.atomAddr identityStoreVtAtom.id).toNat + 64 ≤ 2 ^ 48⌝ ∗
      ptsToU64 (pl.atomAddr identityStoreVtAtom.id + 0x18#64) .discarded (pl.symAddr getIdentityKeyPairSym) :=
  Entails.trans (stores_trait_vtables_of_hrm_ctx (hsInit_ctx_hrm hctx))
    (by dsimp only [StoresTraitVtablesLoaded]; exact pure_sepConj_elim_left fun ⟨_, _, h1, h2, _⟩ => pure_sepConj_intro_left ⟨h1, h2⟩ (by sep_cancel))

theorem vt_slot_get_local_reg {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (hctx : ctx ⊢ CliHandshakeInitLoadedCtx pl) :
    ctx ⊢ ⌜(pl.atomAddr identityStoreVtAtom.id).toNat % 8 = 0 ∧ (pl.atomAddr identityStoreVtAtom.id).toNat + 64 ≤ 2 ^ 48⌝ ∗
      ptsToU64 (pl.atomAddr identityStoreVtAtom.id + 0x20#64) .discarded (pl.symAddr getLocalRegistrationIdSym) :=
  Entails.trans (stores_trait_vtables_of_hrm_ctx (hsInit_ctx_hrm hctx))
    (by dsimp only [StoresTraitVtablesLoaded]; exact pure_sepConj_elim_left fun ⟨_, _, h1, h2, _⟩ => pure_sepConj_intro_left ⟨h1, h2⟩ (by sep_cancel))

theorem vt_slot_save_identity {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (hctx : ctx ⊢ CliHandshakeInitLoadedCtx pl) :
    ctx ⊢ ⌜(pl.atomAddr identityStoreVtAtom.id).toNat % 8 = 0 ∧ (pl.atomAddr identityStoreVtAtom.id).toNat + 64 ≤ 2 ^ 48⌝ ∗
      ptsToU64 (pl.atomAddr identityStoreVtAtom.id + 0x28#64) .discarded (pl.symAddr saveIdentitySym) :=
  Entails.trans (stores_trait_vtables_of_hrm_ctx (hsInit_ctx_hrm hctx))
    (by dsimp only [StoresTraitVtablesLoaded]; exact pure_sepConj_elim_left fun ⟨_, _, h1, h2, _⟩ => pure_sepConj_intro_left ⟨h1, h2⟩ (by sep_cancel))

theorem vt_slot_store_session {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (hctx : ctx ⊢ CliHandshakeInitLoadedCtx pl) :
    ctx ⊢ ⌜(pl.atomAddr sessionStoreVtAtom.id).toNat % 8 = 0 ∧ (pl.atomAddr sessionStoreVtAtom.id).toNat + 40 ≤ 2 ^ 48⌝ ∗
      ptsToU64 (pl.atomAddr sessionStoreVtAtom.id + 0x20#64) .discarded (pl.symAddr storeSessionSym) :=
  Entails.trans (stores_trait_vtables_of_hrm_ctx (hsInit_ctx_hrm hctx))
    (by dsimp only [StoresTraitVtablesLoaded]; exact pure_sepConj_elim_left fun ⟨h1, h2, _⟩ => pure_sepConj_intro_left ⟨h1, h2⟩ (by sep_cancel))

theorem drop_min_length_eq {α : Type} (xs : List α) (n : Nat) : xs.drop (min xs.length n) = xs.drop n := by
  by_cases h : xs.length ≤ n
  · rw [Nat.min_eq_left h, List.drop_of_length_le (Nat.le_refl _), List.drop_of_length_le h]
  · rw [Nat.min_eq_right (by omega)]

theorem clampScalarBytes_split32 {raw : List (BitVec 8)} (h32 : raw.length = 32) :
    ∃ b0 mid30 b31, mid30.length = 30 ∧ raw = [b0] ++ mid30 ++ [b31] ∧
      clampScalarBytes raw = [b0 &&& 0xf8#8] ++ mid30 ++ [(b31 &&& 0x7f#8) ||| 0x40#8] := by
  rcases raw with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7,
    _ | ⟨b8, _ | ⟨b9, _ | ⟨b10, _ | ⟨b11, _ | ⟨b12, _ | ⟨b13, _ | ⟨b14, _ | ⟨b15,
    _ | ⟨b16, _ | ⟨b17, _ | ⟨b18, _ | ⟨b19, _ | ⟨b20, _ | ⟨b21, _ | ⟨b22, _ | ⟨b23,
    _ | ⟨b24, _ | ⟨b25, _ | ⟨b26, _ | ⟨b27, _ | ⟨b28, _ | ⟨b29, _ | ⟨b30, _ | ⟨b31, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
    <;> try (exfalso; simp at h32; done)
  exact ⟨b0, [b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
    b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30], b31, rfl, rfl, rfl⟩

/-- Staged `InitiatorParameters` + `baseKp` + `preKeyId` + `1568`-byte `kpkClone` ownership across
`spF + 0x298 .. spF + 0x5d8` (`0x340 = 832` B) established at `+0x075c`. -/
@[expose] def InitiateParams75c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (spF kpkClonePtr : BitVec 64)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (baseKp : KeyPair) (bundle : PreKeyBundleData) (selfSession : Bool) : SepProp :=
  ⌜kpkClonePtr ≠ 0#64 ∧ kpkClonePtr.toNat + 1568 ≤ 2 ^ 64⌝ ∗
  KeyPairAt (spF + 0x298#64) .full baseKp ∗ ptsToUninit (spF + 0x2d8#64) 0x28 ∗
  OptPreKeyIdAt (spF + 0x300#64) .full bundle.preKeyId ∗ ptsToUninit (spF + 0x308#64) 0x40 ∗
  IdentityKeyPairAt (spF + 0x348#64) .full ourIk ourIdSk ∗ KeyPairAt (spF + 0x388#64) .full baseKp ∗
  IdentityKeyAt (spF + 0x3c8#64) .full bundle.identityKey ∗ PublicKeyAt (spF + 0x3e8#64) .full bundle.signedPreKeyPublic ∗
  PublicKeyAt (spF + 0x408#64) .full bundle.signedPreKeyPublic ∗ ptsToU64 (spF + 0x428#64) .full kpkClonePtr ∗
  ptsToU64 (spF + 0x430#64) .full 1568#64 ∗ OptPublicKeyAt (spF + 0x438#64) .full bundle.preKeyPublic ∗
  ptsToU8 (spF + 0x459#64) .full (if selfSession then 1#8 else 0#8) ∗ ptsToUninit (spF + 0x45a#64) 0x17e ∗
  ptsTo kpkClonePtr .full bundle.kyberPreKeyPublicRaw ∗ m.Block kpkClonePtr 1568

private theorem reaches_forget_optPreKeyId {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (p : BitVec 64) (opt : Option (BitVec 32)) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ OptPreKeyIdAt p .full opt ∗ R) (hk : Reaches onExit pc (ptsToUninit p 8 ∗ R) post) : Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_
  cases opt with
  | none =>
    dsimp only [OptPreKeyIdAt]; rw [sepExists_sepConj_left]; refine Reaches.exists_left fun t4 => ?_
    simp only [sepConj_assoc]; refine Reaches.pure_left fun ⟨_, hl4⟩ =>
      reaches_forget_ptsTo_len p 4 rfl (by sep_frame; exact Entails.rfl)
        (reaches_forget_ptsTo_len (p + 4#64) 4 hl4 (by sep_frame; exact Entails.rfl) (reaches_merge_uninit p 4 4 (by decide) (by sep_frame) hk))
  | some _ =>
    dsimp only [OptPreKeyIdAt]; simp only [sepConj_assoc]; refine Reaches.pure_left fun _ =>
      reaches_forget_ptsTo_len p 4 rfl (by sep_frame; exact Entails.rfl)
        (reaches_forget_ptsTo_len (p + 4#64) 4 rfl (by sep_frame; exact Entails.rfl) (reaches_merge_uninit p 4 4 (by decide) (by sep_frame) hk))

private theorem reaches_forget_optPublicKey {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (p : BitVec 64) (opt : Option PublicKey) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ OptPublicKeyAt p .full opt ∗ R) (hk : Reaches onExit pc (ptsToUninit p 33 ∗ R) post) : Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_
  cases opt with
  | none =>
    dsimp only [OptPublicKeyAt]; rw [sepExists_sepConj_left]; refine Reaches.exists_left fun t32 => ?_
    simp only [sepConj_assoc]; refine Reaches.pure_left fun ⟨_, hl32⟩ =>
      reaches_forget_u8 p 0#8 (by sep_frame; exact Entails.rfl)
        (reaches_forget_ptsTo_len (p + 1#64) 32 hl32 (by sep_frame; exact Entails.rfl) (reaches_merge_uninit p 1 32 (by decide) (by sep_frame) hk))
  | some pk =>
    dsimp only [OptPublicKeyAt, PublicKeyAt]; simp only [sepConj_assoc]
    refine Reaches.pure_left fun _ => Reaches.mono_pre
      (by sep_perm : _ ⊢ ⌜(p + 1#64).toNat + 32 ≤ 2 ^ 64⌝ ∗ (ptsToU8 p .full 1#8 ∗ ptsTo (p + 1#64) .full pk.bytes.toList ∗ R))
      (Reaches.pure_left fun _ => reaches_forget_u8 p 1#8 (by sep_frame; exact Entails.rfl)
        (reaches_forget_ptsTo_len (p + 1#64) 32 (List.Vector.toList_length pk.bytes) (by sep_frame; exact Entails.rfl) (reaches_merge_uninit p 1 32 (by decide) (by sep_frame) hk)))

theorem reaches_forget_keyPair {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (p : BitVec 64) (kp : KeyPair) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ KeyPairAt p .full kp ∗ R) (hk : Reaches onExit pc (ptsToUninit p 64 ∗ R) post) : Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_
  dsimp only [KeyPairAt, PublicKeyAt, PrivateKeyAt]; simp only [sepConj_assoc]
  refine Reaches.pure_left fun _ => Reaches.pure_left fun _ => Reaches.mono_pre
    (by sep_perm : _ ⊢ ⌜(p + 32#64).toNat + 32 ≤ 2 ^ 64⌝ ∗ (ptsTo p .full kp.publicKey.bytes.toList ∗ ptsTo (p + 32#64) .full kp.privateKey.bytes.toList ∗ R))
    (Reaches.pure_left fun _ => reaches_forget_ptsTo_len p 32 (List.Vector.toList_length kp.publicKey.bytes) (by sep_frame; exact Entails.rfl)
      (reaches_forget_ptsTo_len (p + 32#64) 32 (List.Vector.toList_length kp.privateKey.bytes) (by sep_frame; exact Entails.rfl) (reaches_merge_uninit p 32 32 (by decide) (by sep_frame) hk)))

private theorem reaches_forget_pubKey {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (p : BitVec 64) (pk : PublicKey) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ PublicKeyAt p .full pk ∗ R) (hk : Reaches onExit pc (ptsToUninit p 32 ∗ R) post) : Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_; dsimp only [PublicKeyAt]; simp only [sepConj_assoc]
  exact Reaches.pure_left fun _ => reaches_forget_ptsTo_len p 32 (List.Vector.toList_length pk.bytes) (by sep_frame) hk

theorem reaches_forget_paramsStack_298 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (spF kpkClonePtr : BitVec 64) (ourIk : IdentityKey) (ourIdSk : PrivateKey)
    (baseKp : KeyPair) (bundle : PreKeyBundleData) (selfS : Bool) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ (KeyPairAt (spF + 0x298#64) .full baseKp ∗ ptsToUninit (spF + 0x2d8#64) 0x28 ∗
      OptPreKeyIdAt (spF + 0x300#64) .full bundle.preKeyId ∗ ptsToUninit (spF + 0x308#64) 0x40 ∗
      IdentityKeyPairAt (spF + 0x348#64) .full ourIk ourIdSk ∗ KeyPairAt (spF + 0x388#64) .full baseKp ∗
      IdentityKeyAt (spF + 0x3c8#64) .full bundle.identityKey ∗ PublicKeyAt (spF + 0x3e8#64) .full bundle.signedPreKeyPublic ∗
      PublicKeyAt (spF + 0x408#64) .full bundle.signedPreKeyPublic ∗ ptsToU64 (spF + 0x428#64) .full kpkClonePtr ∗
      ptsToU64 (spF + 0x430#64) .full 1568#64 ∗ OptPublicKeyAt (spF + 0x438#64) .full bundle.preKeyPublic ∗
      ptsToU8 (spF + 0x459#64) .full (if selfS then 1#8 else 0#8) ∗ ptsToUninit (spF + 0x45a#64) 0x17e) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit (spF + 0x298#64) 0x340 ∗ R) post) : Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm (reaches_forget_keyPair (spF + 0x298#64) baseKp (by sep_frame; exact Entails.rfl)
    (reaches_forget_optPreKeyId (spF + 0x300#64) bundle.preKeyId (by sep_frame; exact Entails.rfl)
      (reaches_forget_keyPair (spF + 0x348#64) ⟨ourIk.publicKey, ourIdSk⟩ (by
          have hkp : IdentityKeyPairAt (spF + 0x348#64) .full ourIk ourIdSk = KeyPairAt (spF + 0x348#64) .full ⟨ourIk.publicKey, ourIdSk⟩ := rfl
          rw [hkp]; sep_frame; exact Entails.rfl)
        (reaches_forget_keyPair (spF + 0x388#64) baseKp (by sep_frame; exact Entails.rfl)
          (reaches_forget_pubKey (spF + 0x3c8#64) bundle.identityKey.publicKey (by dsimp only [IdentityKeyAt]; sep_frame; exact Entails.rfl)
            (reaches_forget_pubKey (spF + 0x3e8#64) bundle.signedPreKeyPublic (by sep_frame; exact Entails.rfl)
              (reaches_forget_pubKey (spF + 0x408#64) bundle.signedPreKeyPublic (by sep_frame; exact Entails.rfl)
                (reaches_forget_u64 (spF + 0x428#64) kpkClonePtr (by sep_frame; exact Entails.rfl)
                  (reaches_forget_u64 (spF + 0x430#64) 1568#64 (by sep_frame; exact Entails.rfl)
                    (reaches_forget_optPublicKey (spF + 0x438#64) bundle.preKeyPublic (by sep_frame; exact Entails.rfl)
                      (reaches_forget_u8 (spF + 0x459#64) _ (by sep_frame; exact Entails.rfl) ?_)))))))))))
  have hm := uninit_seg (spF + 0x298#64) [64, 0x28, 8, 0x40, 64, 64, 32, 32, 32, 8, 8, 33, 1, 0x17e] (N := 0x340)
  exact Reaches.mono_pre (by rw [hm]; dsimp only [UninitSegments]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm) hk

/-! ## 2. Shared Error Cleanup Epilogues (`+0x1570`, `+0x1564`, `+0x1558`, `+0x12d4`, `+0x12c0`, `+0x153c`) -/

section Cleanups
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
  {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps}
  {sops : CliStoresSpqrOps} {abortP abortPre : SepProp}

set_option maxHeartbeats 400000 in
private theorem err_1570_curr {rb0 rb : MachineRegs} {rem pa sa : Nat} (sretPtr : BitVec 64) (curr : Option ProtoSessionData)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHandshakeInitLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat) (hrem : 128 + m.freeStackNeed ≤ rem)
    (hsp : rb.sp = rb0.sp - 7408#64) (hx19 : rb.x19 = sretPtr) (hx23 : rb.x23 = (rb0.sp - 7408#64) + 0x80#64) (hsimd : SimdCsEq rb0 rb) :
    let spF := rb0.sp - 7408#64
    ReachesAt onExit (pl.atomAddr handshakeInitiateAtom.id + 0x1570#64) (pl.atomAddr handshakeInitiateAtom.id + 0x1584#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ OptSessionStructureOwn m.Block (spF + 0x140#64) .full curr ∗ m.Heap pa sa)
      (∃ₛ r1 : MachineRegs, ⌜r1.sp = spF ∧ r1.x19 = sretPtr ∧ r1.x21 = rb.x21 ∧ r1.x24 = rb.x24 ∧ r1.x25 = rb.x25 ∧ r1.x26 = rb.x26 ∧
          r1.x27 = rb.x27 ∧ r1.x28 = rb.x28 ∧ r1.x29 = rb.x29 ∧ SimdCsEq rb0 r1⌝ ∗
        regsOwn r1 ∗ StackBelow spF rem ∗ ptsToUninit (spF + 0x140#64) 344 ∗ m.Heap pa sa) := by
  have hcode := hsInit_ctx_code hctx; have hv_ss := hpl.no_veneers handshakeInitiateAtom.id 0x1580
  have _ := hcode; have _ := hv_ss; have _ := hsp0; have _ := hf_le; have _ := hrem
  intro spF; have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have _ := hspF_al; unfold ReachesAt
  rw [regs_eq_of_fields rb { rb with sp := spF, x19 := sretPtr, x23 := spF + 0x80#64 } (h19 := hx19) (h23 := hx23) (hsp := hsp)]
  cases curr with
  | none =>
    dsimp only [OptSessionStructureOwn]; sym_open_inv as ⟨tail336, _, hl336⟩; dsimp only [spF]; sym_steps to 0x1584
    refine reaches_forget_u64 ((rb0.sp - 7408#64) + 0x140#64) vecNoneNicheWord (by sep_frame; exact Entails.rfl)
      (reaches_forget_ptsTo_len ((rb0.sp - 7408#64) + 0x148#64) 336 hl336 (by sep_frame; exact Entails.rfl)
        (reaches_merge_uninit ((rb0.sp - 7408#64) + 0x140#64) 8 336 (by decide)
          (by rw [show ((rb0.sp - 7408#64) + 0x140#64) + 8#64 = (rb0.sp - 7408#64) + 0x148#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_))
    sym_bind_regs r1; sym_pack_post [r1]
  | some sd =>
    dsimp only [OptSessionStructureOwn]
    refine reaches_apply_sub (sessionStructure_peek_cap (block := m.Block) (spF + 0x140#64) sd) (by sep_frame; exact Entails.rfl) ?_
    sym_open_inv as ⟨ssCap, ssRest, hss63⟩; dsimp only [spF]; sym_steps to 0x1578; sym_branch heq1
    · exact False.elim (ss_cap_ne_neg1 hss63 (beq_iff_eq.mp heq1))
    · have hrest : (ptsToU64 ((rb0.sp - 7408#64) + 0x140#64) .full (BitVec.ofNat 64 ssCap) ∗ ssRest ∗
          ((ptsToU64 ((rb0.sp - 7408#64) + 0x140#64) .full (BitVec.ofNat 64 ssCap) ∗ ssRest) -∗ SessionStructureOwn m.Block ((rb0.sp - 7408#64) + 0x140#64) .full sd)) ⊢
          SessionStructureOwn m.Block ((rb0.sp - 7408#64) + 0x140#64) .full sd := Entails.trans (by rw [← sepConj_assoc]; exact Entails.rfl) (sepImp_mp_swap _ _)
      refine reaches_apply_sub hrest (by sep_frame; exact Entails.rfl) ?_; sym_steps to 0x1580
      sym_call (handshake_drop_glue_session_structure_hrm_ok m ((rb0.sp - 7408#64) + 0x140#64) sd pa sa hpl (hsInit_ctx_hrm hctx) hrt hm)
      have hcsS := ‹CalleeSavedPreserved _ _›; sym_bind_regs r1; sym_pack_post [r1]; exact simdCsEq_of_cs hsimd hcsS

set_option maxHeartbeats 400000 in
private theorem err_1584_prev {rb0 r1 : MachineRegs} {rem pa sa pCap : Nat} (sretPtr pBuf : BitVec 64) (prev : List (List (BitVec 8)))
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHandshakeInitLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat) (hrem : 128 + m.freeStackNeed ≤ rem)
    (hpLe : prev.length ≤ pCap) (hp63 : pCap < 2 ^ 63) (hpBnd : pBuf.toNat + 24 * pCap ≤ 2 ^ 64)
    (hsp1 : r1.sp = rb0.sp - 7408#64) (h19_1 : r1.x19 = sretPtr) (hsimd1 : SimdCsEq rb0 r1) :
    let spF := rb0.sp - 7408#64
    ReachesAt onExit (pl.atomAddr handshakeInitiateAtom.id + 0x1584#64) (pl.atomAddr handshakeInitiateAtom.id + 0x15b8#64)
      (ctx ∗ regsOwn r1 ∗ StackBelow spF rem ∗ ptsToU64 ((spF + 0x128#64) + 8#64) .full pBuf ∗
        ptsToU64 ((spF + 0x128#64) + 16#64) .full (BitVec.ofNat 64 prev.length) ∗
        (if pCap = 0 then emp else RustVecU8SliceOwn m.Block pBuf .full prev ∗
          (ptsToUninit (pBuf + BitVec.ofNat 64 (24 * prev.length)) (24 * (pCap - prev.length)) ∗ m.Block pBuf (24 * pCap))) ∗ m.Heap pa sa)
      (∃ₛ r2 : MachineRegs, ⌜r2.sp = spF ∧ r2.x19 = sretPtr ∧ r2.x20 = pBuf ∧ r2.x21 = r1.x21 ∧ r2.x24 = r1.x24 ∧ r2.x25 = r1.x25 ∧
          r2.x26 = r1.x26 ∧ r2.x27 = r1.x27 ∧ r2.x28 = r1.x28 ∧ r2.x29 = r1.x29 ∧ SimdCsEq rb0 r2⌝ ∗
        regsOwn r2 ∗ StackBelow spF rem ∗ ptsToU64 ((spF + 0x128#64) + 8#64) .full pBuf ∗
        ptsToU64 ((spF + 0x128#64) + 16#64) .full (BitVec.ofNat 64 prev.length) ∗
        (if pCap = 0 then emp else ptsToUninit pBuf (24 * pCap) ∗ m.Block pBuf (24 * pCap)) ∗ m.Heap pa sa) := by
  have hcode := hsInit_ctx_code hctx; have _ := hcode; have _ := hsp0; have _ := hf_le
  intro spF; have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  unfold ReachesAt; rw [regs_eq_of_fields r1 { r1 with sp := spF, x19 := sretPtr } (h19 := h19_1) (hsp := hsp1)]
  have hp16 : (ptsToU64 ((spF + 0x128#64) + 8#64) .full pBuf ∗ ptsToU64 ((spF + 0x128#64) + 16#64) .full (BitVec.ofNat 64 prev.length)) =
      ptsTo (spF + 0x130#64) .full (leBytes64 pBuf ++ leBytes64 (BitVec.ofNat 64 prev.length)) := by
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using ptsToU64_pair_eq (spF + 0x130#64) pBuf (BitVec.ofNat 64 prev.length)
  sep_rw [Entails.of_eq hp16]
  cases prev with
  | nil =>
    simp only [List.length_nil, Nat.mul_zero, Nat.sub_zero, RustVecU8SliceOwn, emp_sepConj, BitVec.add_zero]
    dsimp only [spF]; sym_steps to 0x15b8; sep_rw [Entails.of_eq hp16.symm]; sym_bind_regs r2; sym_pack_post [r2]
  | cons v0 rest =>
    have hne0 : pCap ≠ 0 := by simp only [List.length_cons] at hpLe; omega
    simp only [hne0, ↓reduceIte]
    have hlen_ne : BitVec.ofNat 64 (v0 :: rest).length ≠ 0#64 := fun heq => by
      have ht := congrArg BitVec.toNat heq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht; simp at ht
    dsimp only [spF]; sym_steps to 0x1588; sym_branch hz
    · exact False.elim (hlen_ne (beq_iff_eq.mp hz))
    · sym_steps to 0x15a0; sym_bind_regs rLoop
      refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
        (hs_drop_prev_elems_err (rb0 := rb0) (pa := pa) (sa := sa) (rb0.sp - 7408#64) hpl hctx hrt hm hspF_al (by omega) rest v0 pBuf rLoop
          (by simp only [List.length_cons] at hpLe; omega) (by simp only [List.length_cons] at hpLe; omega)
          rfl rfl (by dsimp only [rLoop, List.length_cons]) (simdCsEq_v8_15 hsimd1)) ?_
      sym_open_inv as ⟨r2, hsp2, h19_2, h20_2, h21_2, h24_2, h25_2, h26_2, h27_2, h28_2, h29_2, hsimd2⟩
      refine reaches_merge_uninit pBuf (24 * (rest.length + 1)) (24 * (pCap - (v0 :: rest).length))
        (by simp only [List.length_cons] at hpLe ⊢; omega) (by simp only [List.length_cons]; sep_frame; exact Entails.rfl) ?_
      rw [show 24 * (rest.length + 1) + 24 * (pCap - (v0 :: rest).length) = 24 * pCap by simp only [List.length_cons] at hpLe ⊢; omega]
      sep_rw [Entails.of_eq hp16.symm]; sym_pack_post [r2]

set_option maxHeartbeats 400000 in
/-- Drops `SessionRecordRawOwn m.Block (spF + 0x128) .full prev curr` at `+0x1570..+0x15d8` and
returns through `initiate_epilogue_350`. -/
theorem initiate_err_1570 {Frame Out : SepProp} {rb0 rb : MachineRegs} {rem pa sa : Nat}
    (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr : BitVec 64)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHandshakeInitLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat) (hrem : 128 + m.freeStackNeed ≤ rem)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hsp : rb.sp = rb0.sp - 7408#64) (hx19 : rb.x19 = sretPtr)
    (hx23 : rb.x23 = (rb0.sp - 7408#64) + 0x80#64) (hx26_ne3 : rb.x26 ≠ (-3#64 : BitVec 64)) (hsimd : SimdCsEq rb0 rb)
    (hwand : (ptsToU64 sretPtr .full rb.x26 ∗ ptsTo (sretPtr + 8#64) .full
      (leBytes64 rb.x27 ++ leBytes64 rb.x25 ++ leBytes64 rb.x28 ++ leBytes64 rb.x24 ++ leBytes64 rb.x21)) ∗ m.Heap pa sa ∗ Frame ⊢ Out) :
    let spF := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x1570#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 48 ∗ ptsToUninit spF 0x80 ∗
        InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
        SessionRecordRawOwn m.Block (spF + 0x128#64) .full prev curr ∗ ptsToUninit (spF + 0x298#64) 0x340 ∗
        InitiateWakerSlots pl spF ∗ ptsToUninit (spF + 0x5f0#64) 0x16a0 ∗ SavedRegs96 (spF + 0x1c90#64) rb0 ∗ m.Heap pa sa ∗ Frame)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 7408) ∗ Out) := by
  have hcode := hsInit_ctx_code hctx; have hv_df := hpl.no_veneers handshakeInitiateAtom.id 0x15d0
  have _ := hcode; have _ := hv_df; intro spF
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have _ := hspF_al; dsimp only [SessionRecordRawOwn]; sym_open_inv as ⟨_⟩
  rw [show (spF + 0x128#64) + 0x18#64 = spF + 0x140#64 by bv_omega]
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
    (err_1570_curr (rb0 := rb0) (rb := rb) (rem := rem) (pa := pa) (sa := sa) sretPtr curr hpl hctx hs.runtimeCtx hm hsp0 hf_le hrem hsp hx19 hx23 hsimd) ?_
  sym_open_inv as ⟨r1, hsp1, h19_1, h21_1, h24_1, h25_1, h26_1, h27_1, h28_1, h29_1, hsimd1⟩
  dsimp only [RustVecVecU8Own]; simp only [↓reduceIte]
  sym_open_inv as ⟨pCap, pBuf, _, hpLe, hp63, hp24_63, hpNe, _, hpBnd⟩
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
    (err_1584_prev (rb0 := rb0) (r1 := r1) (rem := rem) (pa := pa) (sa := sa) (pCap := pCap)
      sretPtr pBuf prev hpl hctx hs.runtimeCtx hm hsp0 hf_le hrem hpLe hp63 hpBnd hsp1 h19_1 hsimd1) ?_
  sym_open_inv as ⟨r2, hsp2, h19_2, h20_2, h21_2, h24_2, h25_2, h26_2, h27_2, h28_2, _, hsimd2⟩
  have hfin : ∀ (rE : MachineRegs), rE.sp = spF → rE.x19 = sretPtr → rE.x21 = rb.x21 → rE.x24 = rb.x24 →
      rE.x25 = rb.x25 → rE.x26 = rb.x26 → rE.x27 = rb.x27 → rE.x28 = rb.x28 → SimdCsEq rb0 rE →
      Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x15d4#64)
        (ctx ∗ regsOwn rE ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 48 ∗ ptsToUninit spF 0x80 ∗
          InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
          ptsToU64 (spF + 0x128#64) .full (BitVec.ofNat 64 pCap) ∗ ptsToU64 ((spF + 0x128#64) + 8#64) .full pBuf ∗
          ptsToU64 ((spF + 0x128#64) + 16#64) .full (BitVec.ofNat 64 prev.length) ∗
          ptsToUninit (spF + 0x140#64) 344 ∗ ptsToUninit (spF + 0x298#64) 0x340 ∗
          InitiateWakerSlots pl spF ∗ ptsToUninit (spF + 0x5f0#64) 0x16a0 ∗ SavedRegs96 (spF + 0x1c90#64) rb0 ∗ m.Heap pa sa ∗ Frame)
        (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 7408) ∗ Out) := by
    intro rE e_sp e_19 e_21 e_24 e_25 e_26 e_27 e_28 e_simd
    rw [regs_eq_of_fields rE { rE with sp := spF, x19 := sretPtr, x21 := rb.x21, x24 := rb.x24, x25 := rb.x25, x26 := rb.x26, x27 := rb.x27, x28 := rb.x28 }
      (h19 := e_19) (h21 := e_21) (h24 := e_24) (h25 := e_25) (h26 := e_26) (h27 := e_27) (h28 := e_28) (hsp := e_sp)]
    dsimp only [spF]; sym_steps to 0x15d8; sym_branch hne3
    · refine reaches_forget_vecHdr24 ((rb0.sp - 7408#64) + 0x128#64) _ _ _ (by sep_frame; exact Entails.rfl) ?_
      have hm := uninit_seg ((rb0.sp - 7408#64) + 0x128#64) [24, 344, 0x340] (N := 0x4b0)
      sym_bind_regs rOut
      exact Reaches.mono_pre (by rw [hm]; dsimp only [UninitSegments]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm)
        (initiate_epilogue_350 (rb := rOut) (remotePtr := remotePtr) (localPtr := localPtr) (sessPtr := sessPtr)
          (idPtr := idPtr) (bundlePtr := bundlePtr) (Frame := m.Heap pa sa ∗ Frame) hctx hsp0 hf_le hsret_al hsret_48 rfl rfl (simdCsEq_v8_15 e_simd) hwand)
    · exact False.elim (neg3_add3_ne_zero_iff hx26_ne3 (bne_eq_false_iff_eq.mp hne3))
  rw [regs_eq_of_fields r2 { r2 with sp := spF, x19 := sretPtr, x20 := pBuf, x21 := rb.x21, x24 := rb.x24, x25 := rb.x25, x26 := rb.x26, x27 := rb.x27, x28 := rb.x28 }
    (h19 := h19_2) (h20 := h20_2) (h21 := h21_2.trans h21_1) (h24 := h24_2.trans h24_1) (h25 := h25_2.trans h25_1) (h26 := h26_2.trans h26_1) (h27 := h27_2.trans h27_1) (h28 := h28_2.trans h28_1) (hsp := hsp2)]
  dsimp only [spF]; sym_steps to 0x15bc; sym_branch hc0
  · have hp0 : pCap = 0 := (ofNat64_eq_zero_iff (by omega)).mp (beq_iff_eq.mp hc0)
    subst hp0; simp only [↓reduceIte, emp_sepConj]; sym_steps to 0x15d4; sym_bind_regs rE
    exact Reaches.mono_pre (by sep_perm) (hfin rE rfl rfl rfl rfl rfl rfl rfl rfl (simdCsEq_v8_15 hsimd2))
  · have hp_ne : pCap ≠ 0 := fun h0 => by subst h0; simp at hc0
    simp only [hp_ne, ↓reduceIte]; have _ := hpNe; sym_steps to 0x15d0; sym_bind_regs rPreF
    rw [regs_eq_of_fields rPreF { rPreF with x1 := BitVec.ofNat 64 (24 * pCap) } (h1 := mul24_bv_eq pCap)]
    (apply reaches_clean_ctx ctx; (case h => infer_instance))
    sym_call (dealloc_no_refund_in_hrm_ctx m pBuf (24 * pCap) pa sa hpl hs.runtimeCtx hm)
    have hcsF := ‹CalleeSavedPreserved _ _›; (apply reaches_clean_ctx ctx; (case h => infer_instance))
    sym_bind_regs rE
    exact Reaches.mono_pre (by sep_perm) (hfin rE rfl rfl rfl rfl rfl rfl rfl rfl (simdCsEq_of_cs hsimd2 hcsF))

set_option maxHeartbeats 400000 in
theorem initiate_err_1564 {Frame Out : SepProp} {rb0 rb : MachineRegs} {rem pa sa : Nat}
    (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr kpkClonePtr : BitVec 64)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (baseKp : KeyPair) (bundle : PreKeyBundleData) (selfS : Bool)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHandshakeInitLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat) (hrem : 128 + m.freeStackNeed ≤ rem)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hkpk_len : bundle.kyberPreKeyPublicRaw.length = 1568)
    (hsp : rb.sp = rb0.sp - 7408#64) (hx1 : rb.x1 = 1568#64) (hx19 : rb.x19 = sretPtr)
    (hx23 : rb.x23 = (rb0.sp - 7408#64) + 0x80#64) (hx26_ne3 : rb.x26 ≠ (-3#64 : BitVec 64)) (hsimd : SimdCsEq rb0 rb)
    (hwand : (ptsToU64 sretPtr .full rb.x26 ∗ ptsTo (sretPtr + 8#64) .full
      (leBytes64 rb.x27 ++ leBytes64 rb.x25 ++ leBytes64 rb.x28 ++ leBytes64 rb.x24 ++ leBytes64 rb.x21)) ∗ m.Heap pa sa ∗ Frame ⊢ Out) :
    let spF := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x1564#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 48 ∗ ptsToUninit spF 0x80 ∗
        InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
        SessionRecordRawOwn m.Block (spF + 0x128#64) .full prev curr ∗
        InitiateParams75c m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗
        InitiateWakerSlots pl spF ∗ ptsToUninit (spF + 0x5f0#64) 0x16a0 ∗ SavedRegs96 (spF + 0x1c90#64) rb0 ∗ m.Heap pa sa ∗ Frame)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 7408) ∗ Out) := by
  have hcode := hsInit_ctx_code hctx; have hv := hpl.no_veneers handshakeInitiateAtom.id 0x156c
  have _ := hcode; have _ := hv; intro spF; have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have _ := hspF_al; dsimp only [InitiateParams75c]; sym_open_inv as ⟨hkpk_ne, _⟩; have _ := hkpk_ne
  refine reaches_forget_ptsTo_len kpkClonePtr 1568 hkpk_len (by sep_frame; exact Entails.rfl) ?_
  rw [regs_eq_of_fields rb { rb with sp := spF, x1 := 1568#64, x19 := sretPtr, x23 := spF + 0x80#64 } (h1 := hx1) (h19 := hx19) (h23 := hx23) (hsp := hsp)]
  dsimp only [spF]; sym_steps to 0x156c; (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (dealloc_no_refund_in_hrm_ctx m kpkClonePtr 1568 pa sa hpl hs.runtimeCtx hm)
  have hcs := ‹CalleeSavedPreserved _ _›
  refine reaches_forget_paramsStack_298 (rb0.sp - 7408#64) kpkClonePtr ourIk ourIdSk baseKp bundle selfS (by sep_frame; exact Entails.rfl) ?_
  sym_bind_regs rRet
  exact Reaches.mono_pre (by sep_perm)
    (initiate_err_1570 (rb := rRet) (Frame := Frame) sretPtr remotePtr localPtr sessPtr idPtr bundlePtr prev curr hpl hctx hm hs
      hsp0 hf_le hrem hsret_al hsret_48 rfl rfl rfl hx26_ne3 (simdCsEq_of_cs hsimd hcs) hwand)

set_option maxHeartbeats 400000 in
theorem initiate_err_1558 {Frame Out : SepProp} {rb0 rb : MachineRegs} {rem pa sa : Nat}
    (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr kpkClonePtr : BitVec 64)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (baseKp : KeyPair) (bundle : PreKeyBundleData) (selfS : Bool)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHandshakeInitLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat) (hrem : 128 + m.freeStackNeed ≤ rem)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hkpk_len : bundle.kyberPreKeyPublicRaw.length = 1568) (hsp : rb.sp = rb0.sp - 7408#64) (hx19 : rb.x19 = sretPtr)
    (hx23 : rb.x23 = (rb0.sp - 7408#64) + 0x80#64) (hx26_ne3 : rb.x26 ≠ (-3#64 : BitVec 64)) (hsimd : SimdCsEq rb0 rb)
    (hwand : (ptsToU64 sretPtr .full rb.x26 ∗ ptsTo (sretPtr + 8#64) .full
      (leBytes64 rb.x27 ++ leBytes64 rb.x25 ++ leBytes64 rb.x28 ++ leBytes64 rb.x24 ++ leBytes64 rb.x21)) ∗ m.Heap pa sa ∗ Frame ⊢ Out) :
    let spF := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x1558#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 48 ∗ ptsToUninit spF 0x80 ∗
        InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
        SessionRecordRawOwn m.Block (spF + 0x128#64) .full prev curr ∗
        InitiateParams75c m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗
        InitiateWakerSlots pl spF ∗ ptsToUninit (spF + 0x5f0#64) 0x16a0 ∗ SavedRegs96 (spF + 0x1c90#64) rb0 ∗ m.Heap pa sa ∗ Frame)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 7408) ∗ Out) := by
  have hcode := hsInit_ctx_code hctx; have _ := hcode; intro spF
  dsimp only [InitiateParams75c]; sym_open_inv as ⟨hkpk_ne, hkpk_bnd⟩
  have hsp_5b9 := uninit_seg (spF + 0x45a#64) [0x15f, 1, 0x1e] (N := 0x17e)
  dsimp only [UninitSegments] at hsp_5b9; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hsp_5b9
  sep_rw [Entails.of_eq hsp_5b9]
  rw [regs_eq_of_fields rb { rb with sp := spF, x19 := sretPtr, x23 := spF + 0x80#64 } (h19 := hx19) (h23 := hx23) (hsp := hsp)]
  dsimp only [spF]; sym_steps to 0x1564
  refine reaches_forget_u8 ((rb0.sp - 7408#64) + 0x5b9#64) 0#8 (by sep_frame; exact Entails.rfl) ?_
  sep_rw [Entails.of_eq hsp_5b9.symm]; sym_bind_regs r1
  exact Reaches.mono_pre (by dsimp only [InitiateParams75c]; rw [pure_eq_emp ⟨hkpk_ne, hkpk_bnd⟩, emp_sepConj]; sep_perm)
    (initiate_err_1564 (rb := r1) (Frame := Frame) sretPtr remotePtr localPtr sessPtr idPtr bundlePtr kpkClonePtr
      ourIk ourIdSk baseKp bundle selfS prev curr hpl hctx hm hs hsp0 hf_le hrem hsret_al hsret_48 hkpk_len rfl rfl rfl rfl hx26_ne3 (simdCsEq_v8_15 hsimd) hwand)

set_option maxHeartbeats 400000 in
theorem initiate_err_12d4 {Frame Out : SepProp} {rb0 rb : MachineRegs} {rem pa sa : Nat}
    (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr kpkClonePtr : BitVec 64)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (baseKp : KeyPair) (bundle : PreKeyBundleData) (selfS : Bool)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHandshakeInitLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat) (hrem : 128 + m.freeStackNeed ≤ rem)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hkpk_len : bundle.kyberPreKeyPublicRaw.length = 1568) (hsp : rb.sp = rb0.sp - 7408#64) (hx19 : rb.x19 = sretPtr)
    (hx26_ne3 : rb.x26 ≠ (-3#64 : BitVec 64)) (hsimd : SimdCsEq rb0 rb)
    (hwand : (ptsToU64 sretPtr .full rb.x26 ∗ ptsTo (sretPtr + 8#64) .full
      (leBytes64 rb.x27 ++ leBytes64 rb.x25 ++ leBytes64 rb.x28 ++ leBytes64 rb.x24 ++ leBytes64 rb.x21)) ∗ m.Heap pa sa ∗ Frame ⊢ Out) :
    let spF := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x12d4#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 48 ∗ ptsToUninit spF 0x80 ∗
        InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
        SessionRecordRawOwn m.Block (spF + 0x128#64) .full prev curr ∗
        InitiateParams75c m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗
        InitiateWakerSlots pl spF ∗ ptsToUninit (spF + 0x5f0#64) 0x16a0 ∗ SavedRegs96 (spF + 0x1c90#64) rb0 ∗ m.Heap pa sa ∗ Frame)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 7408) ∗ Out) := by
  have hcode := hsInit_ctx_code hctx; have _ := hcode; intro spF
  dsimp only [InitiateParams75c]; sym_open_inv as ⟨hkpk_ne, hkpk_bnd⟩
  have hsp_5b9 := uninit_seg (spF + 0x45a#64) [0x15f, 1, 0x1e] (N := 0x17e)
  dsimp only [UninitSegments] at hsp_5b9; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hsp_5b9
  sep_rw [Entails.of_eq hsp_5b9]
  rw [regs_eq_of_fields rb { rb with sp := spF, x19 := sretPtr } (h19 := hx19) (hsp := hsp)]
  dsimp only [spF]; sym_steps to 0x1564
  refine reaches_forget_u8 ((rb0.sp - 7408#64) + 0x5b9#64) 0#8 (by sep_frame; exact Entails.rfl) ?_
  sep_rw [Entails.of_eq hsp_5b9.symm]; sym_bind_regs r1
  exact Reaches.mono_pre (by dsimp only [InitiateParams75c]; rw [pure_eq_emp ⟨hkpk_ne, hkpk_bnd⟩, emp_sepConj]; sep_perm)
    (initiate_err_1564 (rb := r1) (Frame := Frame) sretPtr remotePtr localPtr sessPtr idPtr bundlePtr kpkClonePtr
      ourIk ourIdSk baseKp bundle selfS prev curr hpl hctx hm hs hsp0 hf_le hrem hsret_al hsret_48 hkpk_len rfl rfl rfl rfl hx26_ne3 (simdCsEq_v8_15 hsimd) hwand)

set_option maxHeartbeats 400000 in
theorem initiate_err_12c0 {Frame Out : SepProp} {rb0 rb : MachineRegs} {rem pa sa : Nat}
    (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr kpkClonePtr ctPtr ctLen : BitVec 64)
    (ctBs : List (BitVec 8)) (ourIk : IdentityKey) (ourIdSk : PrivateKey) (baseKp : KeyPair)
    (bundle : PreKeyBundleData) (selfS : Bool) (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHandshakeInitLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat) (hrem : 128 + m.freeStackNeed ≤ rem)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hkpk_len : bundle.kyberPreKeyPublicRaw.length = 1568) (hsp : rb.sp = rb0.sp - 7408#64) (hx19 : rb.x19 = sretPtr)
    (hx26_ne3 : rb.x26 ≠ (-3#64 : BitVec 64)) (hsimd : SimdCsEq rb0 rb)
    (hwand : (ptsToU64 sretPtr .full rb.x26 ∗ ptsTo (sretPtr + 8#64) .full
      (leBytes64 rb.x27 ++ leBytes64 rb.x25 ++ leBytes64 rb.x28 ++ leBytes64 rb.x24 ++ leBytes64 rb.x21)) ∗ m.Heap pa sa ∗ Frame ⊢ Out) :
    let spF := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x12c0#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 48 ∗ ptsToUninit spF 0x60 ∗
        ptsToU64 (spF + 0x60#64) .full ctPtr ∗ ptsToU64 (spF + 0x68#64) .full ctLen ∗ ptsToUninit (spF + 0x70#64) 0x10 ∗
        BoxSliceRegsOwn m.Block ctPtr ctLen ctBs ∗ InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
        SessionRecordRawOwn m.Block (spF + 0x128#64) .full prev curr ∗
        InitiateParams75c m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗
        InitiateWakerSlots pl spF ∗ ptsToUninit (spF + 0x5f0#64) 0x16a0 ∗ SavedRegs96 (spF + 0x1c90#64) rb0 ∗ m.Heap pa sa ∗ Frame)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 7408) ∗ Out) := by
  have hcode := hsInit_ctx_code hctx; have hv := hpl.no_veneers handshakeInitiateAtom.id 0x12d0
  have _ := hcode; have _ := hv; intro spF; have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have _ := hspF_al; dsimp only [BoxSliceRegsOwn]; sym_open_inv as ⟨hct63, hct_ne, hct_bnd, hct_eq⟩
  have _ := hct_ne; have _ := hct_bnd; subst hct_eq
  have hfin : ∀ r1 : MachineRegs, r1.sp = spF → r1.x19 = sretPtr → r1.x21 = rb.x21 → r1.x24 = rb.x24 → r1.x25 = rb.x25 →
      r1.x26 = rb.x26 → r1.x27 = rb.x27 → r1.x28 = rb.x28 → SimdCsEq rb0 r1 →
      Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x12d4#64)
        (ctx ∗ regsOwn r1 ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 48 ∗ ptsToUninit spF 0x60 ∗
          ptsToU64 (spF + 0x60#64) .full ctPtr ∗ ptsToU64 (spF + 0x68#64) .full (BitVec.ofNat 64 ctBs.length) ∗
          ptsToUninit (spF + 0x70#64) 0x10 ∗ InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
          SessionRecordRawOwn m.Block (spF + 0x128#64) .full prev curr ∗
          InitiateParams75c m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗
          InitiateWakerSlots pl spF ∗ ptsToUninit (spF + 0x5f0#64) 0x16a0 ∗ SavedRegs96 (spF + 0x1c90#64) rb0 ∗ m.Heap pa sa ∗ Frame)
        (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 7408) ∗ Out) := by
    intro r1 h1s h19 h21 h24 h25 h26 h27 h28 hs1
    refine reaches_forget_u64 (spF + 0x60#64) ctPtr (by sep_frame; exact Entails.rfl)
      (reaches_forget_u64 (spF + 0x68#64) _ (by sep_frame; exact Entails.rfl) ?_)
    have hseg := uninit_seg spF [0x60, 8, 8, 0x10] (N := 0x80)
    exact Reaches.mono_pre (by rw [hseg]; dsimp only [UninitSegments, spF]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm)
      (initiate_err_12d4 (rb := r1) (pa := pa) (sa := sa) (Frame := Frame) sretPtr remotePtr localPtr sessPtr idPtr bundlePtr kpkClonePtr
        ourIk ourIdSk baseKp bundle selfS prev curr hpl hctx hm hs hsp0 hf_le hrem hsret_al hsret_48 hkpk_len h1s h19 (h26 ▸ hx26_ne3) hs1
        (by rw [h21, h24, h25, h26, h27, h28]; exact hwand))
  rw [regs_eq_of_fields rb { rb with sp := spF, x19 := sretPtr } (h19 := hx19) (hsp := hsp)]
  dsimp only [spF]; sym_steps to 0x12c4; sym_branch hz
  · have hl0 : ctBs.length = 0 := (ofNat64_eq_zero_iff (by omega)).mp (beq_iff_eq.mp hz)
    simp only [hl0, ↓reduceIte, emp_sepConj]; sym_bind_regs r1
    exact Reaches.mono_pre (by rw [hl0]; dsimp only [spF]; sep_perm) (hfin r1 rfl rfl rfl rfl rfl rfl rfl rfl (simdCsEq_v8_15 hsimd))
  · have hl_ne : ctBs.length ≠ 0 := fun h0 => by simp [h0] at hz
    simp only [hl_ne, ↓reduceIte]; refine reaches_forget_ptsTo_len ctPtr ctBs.length rfl (by sep_frame; exact Entails.rfl) ?_
    sym_steps to 0x12d0; (apply reaches_clean_ctx ctx; (case h => infer_instance))
    sym_call (dealloc_no_refund_in_hrm_ctx m ctPtr ctBs.length pa sa hpl hs.runtimeCtx hm)
    have hcs := ‹CalleeSavedPreserved _ _›; sym_bind_regs rRet
    exact Reaches.mono_pre (by dsimp only [spF]; sep_perm) (hfin rRet rfl rfl rfl rfl rfl rfl rfl rfl (simdCsEq_of_cs hsimd hcs))

set_option maxHeartbeats 400000 in
theorem initiate_err_153c {Frame Out : SepProp} {rb0 rb : MachineRegs} {rem pa sa : Nat}
    (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr kpkClonePtr secBuf : BitVec 64)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (baseKp : KeyPair) (bundle : PreKeyBundleData) (selfS : Bool)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHandshakeInitLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat) (hrem : 128 + m.freeStackNeed ≤ rem)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hkpk_len : bundle.kyberPreKeyPublicRaw.length = 1568) (hsec_ne : secBuf ≠ 0#64)
    (hsp : rb.sp = rb0.sp - 7408#64) (hx1 : rb.x1 = 192#64) (hx19 : rb.x19 = sretPtr)
    (hx23 : rb.x23 = (rb0.sp - 7408#64) + 0x80#64) (hx25 : rb.x25 = secBuf)
    (hx26 : rb.x26 = speTagBaseWord + 10#64) (hsimd : SimdCsEq rb0 rb)
    (hwand : PollReadyUnitResultOwn m.Block sretPtr false ∗ m.Heap pa sa ∗ Frame ⊢ Out) :
    let spF := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x153c#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 48 ∗ ptsToUninit spF 0x80 ∗
        InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
        SessionRecordRawOwn m.Block (spF + 0x128#64) .full prev curr ∗
        InitiateParams75c m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗
        InitiateWakerSlots pl spF ∗ ptsToUninit (spF + 0x5f0#64) 0x16a0 ∗ SavedRegs96 (spF + 0x1c90#64) rb0 ∗
        ptsToUninit secBuf 192 ∗ m.Block secBuf 192 ∗ m.Heap pa sa ∗ Frame)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 7408) ∗ Out) := by
  have hcode := hsInit_ctx_code hctx; have hv := hpl.no_veneers handshakeInitiateAtom.id 0x1544
  have _ := hcode; have _ := hv; have _ := hsec_ne; intro spF; have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have _ := hspF_al
  rw [regs_eq_of_fields rb { rb with sp := spF, x1 := 192#64, x19 := sretPtr, x23 := spF + 0x80#64, x25 := secBuf, x26 := speTagBaseWord + 10#64 }
    (h1 := hx1) (h19 := hx19) (h23 := hx23) (h25 := hx25) (h26 := hx26) (hsp := hsp)]
  dsimp only [spF]; sym_steps to 0x1544; (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (dealloc_no_refund_in_hrm_ctx m secBuf 192 pa sa hpl hs.runtimeCtx hm); have hcs := ‹CalleeSavedPreserved _ _›
  have h5f0_sp := uninit_seg ((rb0.sp - 7408#64) + 0x5f0#64) [0x348, 32, 0x1338] (N := 0x16a0)
  dsimp only [UninitSegments] at h5f0_sp; simp only [BitVec.add_assoc, BitVec.reduceAdd] at h5f0_sp
  sep_rw [Entails.of_eq h5f0_sp]
  refine reaches_materialize_uninit ((rb0.sp - 7408#64) + 0x938#64) 32 (by sep_frame; exact Entails.rfl) fun bs32 hl32 => ?_
  have hbs32 : ptsTo ((rb0.sp - 7408#64) + 0x938#64) .full bs32 =
      (ptsToU64 ((rb0.sp - 7408#64) + 0x938#64) .full (word64OfBytesLE bs32 0) ∗
        ptsToU64 ((rb0.sp - 7408#64) + 0x940#64) .full (word64OfBytesLE (bs32.drop 8) 0) ∗
        ptsToU64 ((rb0.sp - 7408#64) + 0x948#64) .full (word64OfBytesLE (bs32.drop 16) 0) ∗
        ptsToU64 ((rb0.sp - 7408#64) + 0x950#64) .full (word64OfBytesLE (bs32.drop 24) 0)) := by
    rw [split_ptsTo_word64 _ (n := 24) hl32, split_ptsTo_word64 _ (n := 16) (by simp [hl32]), split_ptsTo_word64 _ (n := 8) (by simp [hl32]),
      split_ptsTo_word64 _ (n := 0) (by simp [hl32]), List.eq_nil_of_length_eq_zero (by simp [hl32] : ((((bs32.drop 8).drop 8).drop 8).drop 8).length = 0),
      AtomSep.ptsTo_nil, sepConj_emp]; simp only [List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd]
  sep_rw [Entails.of_eq hbs32]; (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_steps to 0x1558; sep_rw [Entails.of_eq hbs32.symm]
  refine reaches_forget_ptsTo_len ((rb0.sp - 7408#64) + 0x938#64) 32 hl32 (by sep_frame; exact Entails.rfl) ?_
  sep_rw [Entails.of_eq h5f0_sp.symm]; sym_bind_regs r1
  exact Reaches.mono_pre (by sep_perm)
    (initiate_err_1558 (rb := r1) (Frame := Frame) sretPtr remotePtr localPtr sessPtr idPtr bundlePtr kpkClonePtr
      ourIk ourIdSk baseKp bundle selfS prev curr hpl hctx hm hs hsp0 hf_le hrem hsret_al hsret_48 hkpk_len rfl rfl rfl
      (by dsimp only [r1, speTagBaseWord]; decide) (by dsimp only [r1]; exact simdCsEq_of_cs hsimd hcs)
      (Entails.trans (sepConj_mono_left _ (spe_copy_tag_own m.Block sretPtr 10 hsret_48 (by decide) (by simp))) hwand))

/-! ## 3. Private Layout Splitters, Lenses, & Step 1a–1c Helpers -/

private theorem getD_of_drop_cons {bs rest : List (BitVec 8)} {k : Nat} {b d : BitVec 8} (h : bs.drop k = b :: rest) : bs.getD k d = b := by
  rw [List.getD_eq_getElem?_getD, show bs[k]? = (bs.drop k)[0]? by simp [List.getElem?_drop], h]; rfl

private theorem split32_qpair (p : BitVec 64) (d : Dfrac) (bs : List (BitVec 8)) (h : bs.length = 32) :
    ptsTo p d bs = (ptsToU128 p d (word128OfBytesLE bs 0) ∗ ptsToU128 (p + 16#64) d (word128OfBytesLE (bs.drop 16) 0)) := by
  rw [split_ptsTo_word128_dq p d (n := 16) h, split_ptsTo_word128_dq (p + 16#64) d (n := 0) (by simp [h]),
    List.eq_nil_of_length_eq_zero (by simp [h] : ((bs.drop 16).drop 16).length = 0), AtomSep.ptsTo_nil, sepConj_emp]

private theorem optPreKeyIdAt_reloc_u64 (src dst : BitVec 64) (dq : Dfrac) (opt : Option (BitVec 32)) (hdst : dst.toNat + 8 ≤ 2 ^ 64) :
    OptPreKeyIdAt src dq opt ⊢ ∃ₛ w : BitVec 64,
      ptsToU64 src dq w ∗ (ptsToU64 src dq w -∗ OptPreKeyIdAt src dq opt) ∗ (ptsToU64 dst .full w -∗ OptPreKeyIdAt dst .full opt) := by
  cases opt with
  | none =>
    dsimp only [OptPreKeyIdAt]; refine sepExists_elim fun t4 => pure_sepConj_elim_left fun ⟨hs, hl4⟩ => ?_
    let bs8 := leBytes32 0#32 ++ t4
    have hjoin : ∀ (p : BitVec 64) (d : Dfrac), (ptsToU32 p d 0#32 ∗ ptsTo (p + 4#64) d t4) = ptsToU64 p d (word64OfBytesLE bs8 0) := fun p d => by
      have ha := (ptsTo_append (addr := p) (dq := d) (bs1 := leBytes32 0#32) (bs2 := t4) (by simp [hl4])).symm
      rw [show BitVec.ofNat 64 (leBytes32 0#32).length = 4#64 from rfl] at ha
      dsimp only [ptsToU32]; rw [ha, split_ptsTo_word64_dq p d (n := 0) (by simp [hl4]),
        List.eq_nil_of_length_eq_zero (by simp [bs8, hl4] : (bs8.drop 8).length = 0), AtomSep.ptsTo_nil, sepConj_emp]
    rw [hjoin src dq]; refine Entails.trans ?_ (sepExists_intro _ (word64OfBytesLE bs8 0))
    conv_lhs => rw [← sepConj_emp (ptsToU64 src dq _), ← sepConj_emp (ptsToU64 src dq _ ∗ emp)]
    rw [sepConj_assoc]; refine sepConj_mono_right _ (sepConj_mono (sepImp_intro ?_) (sepImp_intro ?_))
    · rw [emp_sepConj, ← hjoin src dq]; exact Entails.trans (by rw [pure_eq_emp ⟨hs, hl4⟩, emp_sepConj]; exact Entails.rfl) (sepExists_intro _ t4)
    · rw [emp_sepConj, ← hjoin dst .full]; exact Entails.trans (by rw [pure_eq_emp ⟨hdst, hl4⟩, emp_sepConj]; exact Entails.rfl) (sepExists_intro _ t4)
  | some id =>
    dsimp only [OptPreKeyIdAt]; refine pure_sepConj_elim_left fun hs => ?_
    let bs8 := leBytes32 1#32 ++ leBytes32 id
    have hjoin : ∀ (p : BitVec 64) (d : Dfrac), (ptsToU32 p d 1#32 ∗ ptsToU32 (p + 4#64) d id) = ptsToU64 p d (word64OfBytesLE bs8 0) := fun p d => by
      have ha := (ptsTo_append (addr := p) (dq := d) (bs1 := leBytes32 1#32) (bs2 := leBytes32 id) (by simp)).symm
      rw [show BitVec.ofNat 64 (leBytes32 1#32).length = 4#64 from rfl] at ha
      dsimp only [ptsToU32]; rw [ha, split_ptsTo_word64_dq p d (n := 0) rfl, List.eq_nil_of_length_eq_zero (rfl : (bs8.drop 8).length = 0), AtomSep.ptsTo_nil, sepConj_emp]
    rw [hjoin src dq]; refine Entails.trans ?_ (sepExists_intro _ (word64OfBytesLE bs8 0))
    conv_lhs => rw [← sepConj_emp (ptsToU64 src dq _), ← sepConj_emp (ptsToU64 src dq _ ∗ emp)]
    rw [sepConj_assoc]; refine sepConj_mono_right _ (sepConj_mono (sepImp_intro ?_) (sepImp_intro ?_))
    · rw [emp_sepConj, ← hjoin src dq, pure_eq_emp hs, emp_sepConj]; exact Entails.rfl
    · rw [emp_sepConj, ← hjoin dst .full, pure_eq_emp hdst, emp_sepConj]; exact Entails.rfl

private theorem fold_initKeyPairFromRaw32 (p : BitVec 64) {raw : List (BitVec 8)} (h32 : raw.length = 32) (hp : p.toNat + 64 ≤ 2 ^ 64) :
    (ptsTo p .full (CryptoGames.RFC7748.x25519Pubkey (clampScalarBytes raw)) ∗ ptsTo (p + 32#64) .full (clampScalarBytes raw)) ⊢
    KeyPairAt p .full (initKeyPairFromRaw32 raw h32) := by
  have hc := clampScalar_toList_eq h32
  dsimp only [KeyPairAt, PublicKeyAt, PrivateKeyAt, initKeyPairFromRaw32]
  rw [pure_eq_emp hp, pure_eq_emp (by omega), pure_eq_emp (by bv_omega)]
  simp only [emp_sepConj, hc]; exact Entails.rfl

private theorem preKeyBundle_spk_preKeyId (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (dq : Dfrac) (b : PreKeyBundleData) :
    PreKeyBundleOwn block ptr dq b ⊢
      (PublicKeyAt (ptr + 0x18#64) dq b.signedPreKeyPublic ∗ OptPreKeyIdAt (ptr + 0x70#64) dq b.preKeyId) ∗
      ((PublicKeyAt (ptr + 0x18#64) dq b.signedPreKeyPublic ∗ OptPreKeyIdAt (ptr + 0x70#64) dq b.preKeyId) -∗ PreKeyBundleOwn block ptr dq b) := by
  unfold PreKeyBundleOwn; refine sepExists_elim fun p1 => sepExists_elim fun p2 => sepExists_elim fun p3 => pure_sepConj_elim_left fun hp => ?_
  refine Entails.trans (by sep_frame; exact Entails.rfl) (sepConj_mono_right _ (sepImp_intro ?_))
  refine Entails.trans ?_ (sepExists_intro _ p1); refine Entails.trans ?_ (sepExists_intro _ p2); refine Entails.trans ?_ (sepExists_intro _ p3)
  rw [pure_eq_emp hp, emp_sepConj]; sep_perm

private theorem preKeyBundle_ik_kpk (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (dq : Dfrac) (b : PreKeyBundleData) :
    PreKeyBundleOwn block ptr dq b ⊢
      (RustBoxSliceOwn block (ptr + 0x58#64) dq b.kyberPreKeyPublicRaw ∗ IdentityKeyAt (ptr + 0x78#64) dq b.identityKey) ∗
      ((RustBoxSliceOwn block (ptr + 0x58#64) dq b.kyberPreKeyPublicRaw ∗ IdentityKeyAt (ptr + 0x78#64) dq b.identityKey) -∗ PreKeyBundleOwn block ptr dq b) := by
  unfold PreKeyBundleOwn; refine sepExists_elim fun p1 => sepExists_elim fun p2 => sepExists_elim fun p3 => pure_sepConj_elim_left fun hp => ?_
  refine Entails.trans (by sep_frame; exact Entails.rfl) (sepConj_mono_right _ (sepImp_intro ?_))
  refine Entails.trans ?_ (sepExists_intro _ p1); refine Entails.trans ?_ (sepExists_intro _ p2); refine Entails.trans ?_ (sepExists_intro _ p3)
  rw [pure_eq_emp hp, emp_sepConj]; sep_perm

private theorem preKeyBundle_opk (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (dq : Dfrac) (b : PreKeyBundleData) :
    PreKeyBundleOwn block ptr dq b ⊢ OptPublicKeyAt (ptr + 0x9c#64) dq b.preKeyPublic ∗ (OptPublicKeyAt (ptr + 0x9c#64) dq b.preKeyPublic -∗ PreKeyBundleOwn block ptr dq b) := by
  unfold PreKeyBundleOwn; refine sepExists_elim fun p1 => sepExists_elim fun p2 => sepExists_elim fun p3 => pure_sepConj_elim_left fun hp => ?_
  refine Entails.trans (by sep_frame; exact Entails.rfl) (sepConj_mono_right _ (sepImp_intro ?_))
  refine Entails.trans ?_ (sepExists_intro _ p1); refine Entails.trans ?_ (sepExists_intro _ p2); refine Entails.trans ?_ (sepExists_intro _ p3)
  rw [pure_eq_emp hp, emp_sepConj]; sep_perm

private theorem rustBoxSlice_1568_lens (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (dq : Dfrac) {bs : List (BitVec 8)} (hlen : bs.length = 1568) :
    RustBoxSliceOwn block ptr dq bs ⊢ ∃ₛ bufPtr : BitVec 64, ⌜bufPtr ≠ 0#64 ∧ bufPtr.toNat + 1568 ≤ 2 ^ 64⌝ ∗
      ptsToU64 ptr dq bufPtr ∗ ptsToU64 (ptr + 8#64) dq 1568#64 ∗ ptsTo bufPtr dq bs ∗
      ((ptsToU64 ptr dq bufPtr ∗ ptsToU64 (ptr + 8#64) dq 1568#64 ∗ ptsTo bufPtr dq bs) -∗ RustBoxSliceOwn block ptr dq bs) := by
  unfold RustBoxSliceOwn; refine sepExists_elim fun bufPtr => pure_sepConj_elim_left fun ⟨hp16, _, hne, hbnd⟩ => ?_
  simp only [hlen, show (1568 = 0) = False by decide, ↓reduceIte] at hbnd ⊢
  refine Entails.trans ?_ (sepExists_intro _ bufPtr); rw [pure_eq_emp ⟨hne, hbnd⟩, emp_sepConj]
  let Extra := if dq = .full then block bufPtr 1568 else emp
  refine Entails.trans (by dsimp only [Extra]; sep_perm : _ ⊢ ptsToU64 ptr dq bufPtr ∗ ptsToU64 (ptr + 8#64) dq 1568#64 ∗ ptsTo bufPtr dq bs ∗ Extra)
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_))))
  refine Entails.trans ?_ (sepExists_intro _ bufPtr); rw [pure_eq_emp ⟨hp16, by decide, hne, hbnd⟩, emp_sepConj]; dsimp only [Extra]; sep_perm

private theorem split_ptsTo_32_opk (p : BitVec 64) (dq : Dfrac) {bs : List (BitVec 8)} (hl : bs.length = 32) :
    ptsTo p dq bs = (ptsToU32 p dq (word32OfBytesLE bs 0) ∗ ptsToU16 (p + 4#64) dq (word16OfBytesLE (bs.drop 4) 0) ∗
        ptsToU8 (p + 6#64) dq (bs.getD 6 0#8) ∗ ptsToU64 (p + 7#64) dq (word64OfBytesLE (bs.drop 7) 0) ∗
        ptsToU128 (p + 15#64) dq (word128OfBytesLE (bs.drop 15) 0) ∗ ptsToU8 (p + 31#64) dq (bs.getD 31 0#8)) := by
  have e4 : leBytes32 (word32OfBytesLE bs 0) = bs.take 4 := by simpa only [List.drop_zero] using AtomSep.Pure.leBytes32_word32OfBytesLE (xs := bs) (off := 0) (by omega)
  have e2 : leBytes16 (word16OfBytesLE (bs.drop 4) 0) = (bs.drop 4).take 2 := by simpa only [List.drop_zero] using AtomSep.Pure.leBytes16_word16OfBytesLE (xs := bs.drop 4) (off := 0) (by simp [hl])
  have e8 : leBytes64 (word64OfBytesLE (bs.drop 7) 0) = (bs.drop 7).take 8 := by simpa only [List.drop_zero] using AtomSep.Pure.leBytes64_word64OfBytesLE (xs := bs.drop 7) (off := 0) (by simp [hl])
  have e16 : leBytes128 (word128OfBytesLE (bs.drop 15) 0) = (bs.drop 15).take 16 := by simpa only [List.drop_zero] using AtomSep.Pure.leBytes128_word128OfBytesLE (xs := bs.drop 15) (off := 0) (by simp [hl])
  have e1a : [bs.getD 6 0#8] = (bs.drop 6).take 1 := by
    rcases h6 : bs.drop 6 with _ | ⟨b6, _⟩
    · exfalso; simpa [hl] using congrArg List.length h6
    · rw [getD_of_drop_cons h6]; rfl
  have e1b : [bs.getD 31 0#8] = bs.drop 31 := by
    rcases h31 : bs.drop 31 with _ | ⟨b31, rest⟩
    · exfalso; simpa [hl] using congrArg List.length h31
    have hr0 : rest = [] := by simpa [hl] using congrArg List.length h31
    rw [getD_of_drop_cons h31, hr0]
  dsimp only [ptsToU32, ptsToU16, ptsToU8, ptsToU64, ptsToU128]; rw [e4, e2, e1a, e8, e16, e1b]
  have a5 := (ptsTo_append (addr := p + 15#64) (dq := dq) (bs1 := (bs.drop 15).take 16) (bs2 := bs.drop 31) (by simp [hl])).symm
  rw [show BitVec.ofNat 64 ((bs.drop 15).take 16).length = 16#64 by simp [hl], show (p + 15#64) + 16#64 = p + 31#64 by bv_omega, show (bs.drop 15).take 16 ++ bs.drop 31 = bs.drop 15 by simpa [List.drop_drop] using List.take_append_drop 16 (bs.drop 15)] at a5
  have a4 := (ptsTo_append (addr := p + 7#64) (dq := dq) (bs1 := (bs.drop 7).take 8) (bs2 := bs.drop 15) (by simp [hl])).symm
  rw [show BitVec.ofNat 64 ((bs.drop 7).take 8).length = 8#64 by simp [hl], show (p + 7#64) + 8#64 = p + 15#64 by bv_omega, show (bs.drop 7).take 8 ++ bs.drop 15 = bs.drop 7 by simpa [List.drop_drop] using List.take_append_drop 8 (bs.drop 7)] at a4
  have a3 := (ptsTo_append (addr := p + 6#64) (dq := dq) (bs1 := (bs.drop 6).take 1) (bs2 := bs.drop 7) (by simp [hl])).symm
  rw [show BitVec.ofNat 64 ((bs.drop 6).take 1).length = 1#64 by simp [hl], show (p + 6#64) + 1#64 = p + 7#64 by bv_omega, show (bs.drop 6).take 1 ++ bs.drop 7 = bs.drop 6 by simpa [List.drop_drop] using List.take_append_drop 1 (bs.drop 6)] at a3
  have a2 := (ptsTo_append (addr := p + 4#64) (dq := dq) (bs1 := (bs.drop 4).take 2) (bs2 := bs.drop 6) (by simp [hl])).symm
  rw [show BitVec.ofNat 64 ((bs.drop 4).take 2).length = 2#64 by simp [hl], show (p + 4#64) + 2#64 = p + 6#64 by bv_omega, show (bs.drop 4).take 2 ++ bs.drop 6 = bs.drop 4 by simpa [List.drop_drop] using List.take_append_drop 2 (bs.drop 4)] at a2
  have a1 := (ptsTo_append (addr := p) (dq := dq) (bs1 := bs.take 4) (bs2 := bs.drop 4) (by simp [hl])).symm
  rw [show BitVec.ofNat 64 (bs.take 4).length = 4#64 by simp [hl], List.take_append_drop] at a1; rw [a5, a4, a3, a2, a1]

private theorem join_ptsTo_32_opk (p : BitVec 64) (pk : PublicKey) (hp0 : (p - 1#64).toNat + 33 ≤ 2 ^ 64) :
    (ptsToU8 (p - 1#64) .full 1#8 ∗ ptsToU32 p .full (word32OfBytesLE pk.bytes.toList 0) ∗
      ptsToU16 (p + 4#64) .full (word16OfBytesLE (pk.bytes.toList.drop 4) 0) ∗ ptsToU8 (p + 6#64) .full (pk.bytes.toList.getD 6 0#8) ∗
      ptsToU64 (p + 7#64) .full (word64OfBytesLE (pk.bytes.toList.drop 7) 0) ∗ ptsToU128 (p + 15#64) .full (word128OfBytesLE (pk.bytes.toList.drop 15) 0) ∗
      ptsToU8 (p + 31#64) .full (pk.bytes.toList.getD 31 0#8)) ⊢ OptPublicKeyAt (p - 1#64) .full (some pk) := by
  dsimp only [OptPublicKeyAt, PublicKeyAt]; have hp : p.toNat + 32 ≤ 2 ^ 64 := by bv_omega
  rw [show (p - 1#64) + 1#64 = p by bv_omega, pure_eq_emp hp0, emp_sepConj, pure_eq_emp hp, emp_sepConj, split_ptsTo_32_opk p .full (bs := pk.bytes.toList) pk.bytes.2]; sep_perm

private theorem repack_48_32_16 {bs32 bs16 : List (BitVec 8)} (h32 : bs32.length = 32) (h16 : bs16.length = 16) :
    let bs48 := bs32 ++ bs16
    (leBytes64 (word64OfBytesLE bs48 0) ++ leBytes64 (word64OfBytesLE (bs48.drop 8) 0)) ++
      (leBytes64 (word64OfBytesLE (bs48.drop 16) 0) ++ leBytes64 (word64OfBytesLE (bs48.drop 24) 0)) = bs32 ∧
    leBytes64 (word64OfBytesLE (bs48.drop 32) 0) ++ leBytes64 (word64OfBytesLE (bs48.drop 40) 0) = bs16 := by
  intro bs48
  have w0 : leBytes64 (word64OfBytesLE bs48 0) = bs32.take 8 := by rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by simp [bs48, h32, h16]), List.drop_zero, List.take_append_of_le_length (by omega)]
  have w1 : leBytes64 (word64OfBytesLE (bs48.drop 8) 0) = (bs32.drop 8).take 8 := by rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by simp [bs48, h32, h16]), List.drop_zero, List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp [h32])]
  have w2 : leBytes64 (word64OfBytesLE (bs48.drop 16) 0) = (bs32.drop 16).take 8 := by rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by simp [bs48, h32, h16]), List.drop_zero, List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp [h32])]
  have w3 : leBytes64 (word64OfBytesLE (bs48.drop 24) 0) = bs32.drop 24 := by rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by simp [bs48, h32, h16]), List.drop_zero, List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp [h32]), List.take_of_length_le (by simp [h32])]
  have hdrop32 : bs48.drop 32 = bs16 := by simp [bs48, h32]
  have w4 : leBytes64 (word64OfBytesLE (bs48.drop 32) 0) = bs16.take 8 := by rw [hdrop32, AtomSep.Pure.leBytes64_word64OfBytesLE (by omega), List.drop_zero]
  have w5 : leBytes64 (word64OfBytesLE (bs48.drop 40) 0) = bs16.drop 8 := by
    rw [show bs48.drop 40 = bs16.drop 8 by rw [show (40 : Nat) = 32 + 8 from rfl, ← List.drop_drop, hdrop32], AtomSep.Pure.leBytes64_word64OfBytesLE (by simp [h16]), List.drop_zero, List.take_of_length_le (by simp [h16])]
  refine ⟨?_, by rw [w4, w5, List.take_append_drop]⟩; rw [w0, w1, w2, w3]
  have t2 : (bs32.drop 16).take 8 ++ bs32.drop 24 = bs32.drop 16 := by simpa [List.drop_drop] using List.take_append_drop 8 (bs32.drop 16)
  have t1 : (bs32.drop 8).take 8 ++ bs32.drop 16 = bs32.drop 8 := by simpa [List.drop_drop] using List.take_append_drop 8 (bs32.drop 8)
  rw [t2, List.append_assoc, t1, List.take_append_drop]

private theorem split_idKp_poll_some (sret dst : BitVec 64) (ourIk : IdentityKey) (ourIdSk : PrivateKey) (hdst : dst.toNat + 64 ≤ 2 ^ 64) :
    ∃ a0 a1 a2 a3 a4 a5 a6 : BitVec 8, ∃ ikTail25 skHead7 mid16 : List (BitVec 8), ∃ w55 : BitVec 64, ∃ a63 : BitVec 8,
      ikTail25.length = 25 ∧ skHead7.length = 7 ∧ mid16.length = 16 ∧
      ((ptsToU8 sret .full 0#8 ∗ IdentityKeyPairAt (sret + 1#64) .full ourIk ourIdSk) ⊢
        ptsTo sret .full [0#8, a0, a1, a2, a3, a4, a5, a6] ∗ ptsTo (sret + 8#64) .full ((ikTail25 ++ skHead7) ++ mid16) ∗
        ptsToU64 (sret + 0x38#64) .full w55 ∗ ptsToU8 (sret + 0x40#64) .full a63) ∧
      ((ptsTo dst .full [a0, a1, a2, a3, a4, a5, a6] ∗ ptsTo (dst + 7#64) .full (ikTail25 ++ skHead7)) ⊢
        PublicKeyAt dst .full ourIk.publicKey ∗ ptsTo (dst + 32#64) .full skHead7) ∧
      ((ptsTo (dst + 32#64) .full skHead7 ∗ ptsTo (dst + 39#64) .full mid16 ∗ ptsToU64 (dst + 55#64) .full w55 ∗ ptsToU8 (dst + 63#64) .full a63) ⊢
        PrivateKeyAt (dst + 32#64) .full ourIdSk) := by
  have hik32 : ourIk.publicKey.bytes.toList.length = 32 := ourIk.publicKey.bytes.2
  have hsk32 : ourIdSk.bytes.toList.length = 32 := ourIdSk.bytes.2
  rcases h_ik : ourIk.publicKey.bytes.toList with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, ikTail25⟩⟩⟩⟩⟩⟩⟩ <;> try (exfalso; rw [h_ik] at hik32; simp at hik32; done)
  have hl25 : ikTail25.length = 25 := by rw [h_ik] at hik32; simp at hik32; omega
  let skBs := ourIdSk.bytes.toList; let skHead7 := skBs.take 7; let mid16 := (skBs.drop 7).take 16
  let w55 := word64OfBytesLE (skBs.drop 23) 0; let a63 := skBs.getD 31 0#8
  have hl7 : skHead7.length = 7 := by simp [skHead7, skBs, hsk32]
  have hl16 : mid16.length = 16 := by simp [mid16, skBs, hsk32]
  have hw55 : leBytes64 w55 = (skBs.drop 23).take 8 := by simpa only [List.drop_zero] using AtomSep.Pure.leBytes64_word64OfBytesLE (xs := skBs.drop 23) (off := 0) (by simp [skBs, hsk32])
  have ha63 : [a63] = skBs.drop 31 := by
    rcases h31 : skBs.drop 31 with _ | ⟨b31, rest⟩
    · exfalso; simpa [skBs, hsk32] using congrArg List.length h31
    have hr0 : rest = [] := by simpa [skBs, hsk32] using congrArg List.length h31
    dsimp only [a63]; rw [getD_of_drop_cons h31, hr0]
  have hsk_eq : skHead7 ++ mid16 ++ leBytes64 w55 ++ [a63] = skBs := by
    rw [hw55, ha63]
    have t3 : (skBs.drop 23).take 8 ++ skBs.drop 31 = skBs.drop 23 := by simpa [List.drop_drop] using List.take_append_drop 8 (skBs.drop 23)
    have t2 : mid16 ++ skBs.drop 23 = skBs.drop 7 := by simpa [mid16, List.drop_drop] using List.take_append_drop 16 (skBs.drop 7)
    simp only [List.append_assoc, t3, t2, skHead7, List.take_append_drop]
  refine ⟨a0, a1, a2, a3, a4, a5, a6, ikTail25, skHead7, mid16, w55, a63, hl25, hl7, hl16, ?_, ?_, ?_⟩
  · dsimp only [IdentityKeyPairAt, IdentityKeyAt, KeyPairAt, PublicKeyAt, PrivateKeyAt]
    refine Entails.trans (by sep_perm : _ ⊢ ⌜(sret + 1#64).toNat + 64 ≤ 2 ^ 64⌝ ∗ (⌜(sret + 1#64).toNat + 32 ≤ 2 ^ 64⌝ ∗ (⌜((sret + 1#64) + 32#64).toNat + 32 ≤ 2 ^ 64⌝ ∗ (ptsToU8 sret .full 0#8 ∗ ptsTo (sret + 1#64) .full ourIk.publicKey.bytes.toList ∗ ptsTo ((sret + 1#64) + 32#64) .full ourIdSk.bytes.toList))))
      (pure_sepConj_elim_left fun _ => pure_sepConj_elim_left fun _ => pure_sepConj_elim_left fun _ => ?_)
    change (ptsTo sret .full [0#8] ∗ ptsTo (sret + 1#64) .full ourIk.publicKey.bytes.toList ∗ ptsTo ((sret + 1#64) + 32#64) .full skBs) ⊢ _
    rw [h_ik, show (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: ikTail25) = [a0, a1, a2, a3, a4, a5, a6] ++ ikTail25 from rfl, ← hsk_eq]
    have j1 := (ptsTo_append (addr := sret + 1#64) (dq := .full) (bs1 := [a0, a1, a2, a3, a4, a5, a6] ++ ikTail25) (bs2 := skHead7 ++ mid16 ++ leBytes64 w55 ++ [a63]) (by simp [hl25, hl7, hl16])).symm
    rw [show BitVec.ofNat 64 ([a0, a1, a2, a3, a4, a5, a6] ++ ikTail25).length = 32#64 by simp [hl25]] at j1
    have j0 := (ptsTo_append (addr := sret) (dq := .full) (bs1 := [0#8]) (bs2 := ([a0, a1, a2, a3, a4, a5, a6] ++ ikTail25) ++ (skHead7 ++ mid16 ++ leBytes64 w55 ++ [a63])) (by simp [hl25, hl7, hl16])).symm
    rw [show BitVec.ofNat 64 ([0#8] : List (BitVec 8)).length = 1#64 from rfl] at j0
    have s1 := ptsTo_append (addr := sret) (dq := .full) (bs1 := [0#8, a0, a1, a2, a3, a4, a5, a6]) (bs2 := ((ikTail25 ++ skHead7) ++ mid16) ++ (leBytes64 w55 ++ [a63])) (by simp [hl25, hl7, hl16])
    rw [show BitVec.ofNat 64 ([0#8, a0, a1, a2, a3, a4, a5, a6] : List (BitVec 8)).length = 8#64 from rfl] at s1
    have s2 := ptsTo_append (addr := sret + 8#64) (dq := .full) (bs1 := (ikTail25 ++ skHead7) ++ mid16) (bs2 := leBytes64 w55 ++ [a63]) (by simp [hl25, hl7, hl16])
    rw [show BitVec.ofNat 64 ((ikTail25 ++ skHead7) ++ mid16).length = 48#64 by simp [hl25, hl7, hl16], show (sret + 8#64) + 48#64 = sret + 0x38#64 by bv_omega] at s2
    have s3 := ptsTo_append (addr := sret + 0x38#64) (dq := .full) (bs1 := leBytes64 w55) (bs2 := [a63]) (by simp)
    rw [show BitVec.ofNat 64 (leBytes64 w55).length = 8#64 from rfl, show (sret + 0x38#64) + 8#64 = sret + 0x40#64 by bv_omega] at s3
    dsimp only [ptsToU64, ptsToU8]
    rw [j1, j0, show [0#8] ++ (([a0, a1, a2, a3, a4, a5, a6] ++ ikTail25) ++ (skHead7 ++ mid16 ++ leBytes64 w55 ++ [a63])) = [0#8, a0, a1, a2, a3, a4, a5, a6] ++ (((ikTail25 ++ skHead7) ++ mid16) ++ (leBytes64 w55 ++ [a63])) by simp [List.append_assoc], s1, s2, s3]; sep_perm
  · dsimp only [PublicKeyAt]; rw [pure_eq_emp (by omega : dst.toNat + 32 ≤ 2 ^ 64), emp_sepConj, h_ik]
    have j := (ptsTo_append (addr := dst) (dq := .full) (bs1 := [a0, a1, a2, a3, a4, a5, a6]) (bs2 := ikTail25 ++ skHead7) (by simp [hl25, hl7])).symm
    have s := ptsTo_append (addr := dst) (dq := .full) (bs1 := [a0, a1, a2, a3, a4, a5, a6] ++ ikTail25) (bs2 := skHead7) (by simp [hl25, hl7])
    rw [show BitVec.ofNat 64 ([a0, a1, a2, a3, a4, a5, a6] : List (BitVec 8)).length = 7#64 from rfl] at j
    rw [show BitVec.ofNat 64 ([a0, a1, a2, a3, a4, a5, a6] ++ ikTail25).length = 32#64 by simp [hl25]] at s
    rw [j, ← List.append_assoc, s]; exact Entails.rfl
  · dsimp only [PrivateKeyAt, ptsToU64, ptsToU8]; rw [pure_eq_emp (by bv_omega : (dst + 32#64).toNat + 32 ≤ 2 ^ 64), emp_sepConj]
    change _ ⊢ ptsTo (dst + 32#64) .full skBs; rw [← hsk_eq]
    have j3 := (ptsTo_append (addr := dst + 55#64) (dq := .full) (bs1 := leBytes64 w55) (bs2 := [a63]) (by simp)).symm
    rw [show BitVec.ofNat 64 (leBytes64 w55).length = 8#64 from rfl, show (dst + 55#64) + 8#64 = dst + 63#64 by bv_omega] at j3
    have j2 := (ptsTo_append (addr := dst + 39#64) (dq := .full) (bs1 := mid16) (bs2 := leBytes64 w55 ++ [a63]) (by simp [hl16])).symm
    rw [show BitVec.ofNat 64 mid16.length = 16#64 by simp [hl16], show (dst + 39#64) + 16#64 = dst + 55#64 by bv_omega] at j2
    have j1 := (ptsTo_append (addr := dst + 32#64) (dq := .full) (bs1 := skHead7) (bs2 := mid16 ++ (leBytes64 w55 ++ [a63])) (by simp [hl7, hl16])).symm
    rw [show BitVec.ofNat 64 skHead7.length = 7#64 by simp [hl7], show (dst + 32#64) + 7#64 = dst + 39#64 by bv_omega] at j1
    rw [j3, j2, j1]; simp only [List.append_assoc]; exact Entails.rfl

private theorem obtain_bytes7 {bs : List (BitVec 8)} (h : bs.length = 7) : ∃ b0 b1 b2 b3 b4 b5 b6, bs = [b0, b1, b2, b3, b4, b5, b6] := by
  rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | _⟩⟩⟩⟩⟩⟩⟩ <;> try (exfalso; simp at h; done)
  exact ⟨b0, b1, b2, b3, b4, b5, b6, rfl⟩

private theorem reaches_opt_drop_560 {P Frame : SepProp} {rb : MachineRegs} {dropFn : BitVec 64} {rem : Nat} {post : BitVec 64 → SepProp}
    (hctx : ctx ⊢ CliHandshakeInitLoadedCtx pl) (hdrop : AbiCallOk onExit dropFn ctx noopRetSpec) (hsp : rb.sp.toNat % 16 = 0) (hx8 : rb.x8 = dropFn)
    (hpre : P ⊢ ctx ∗ regsOwn rb ∗ StackBelow rb.sp rem ∗ Frame)
    (hcont : ∀ rb', CalleeSavedPreserved rb rb' → Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x56c#64) (ctx ∗ regsOwn rb' ∗ StackBelow rb.sp rem ∗ Frame) post) :
    Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x560#64) P post := by
  have hcode := hsInit_ctx_code hctx; have _ := hcode; refine Reaches.mono_pre hpre ?_
  rw [regs_eq_of_fields rb { rb with x8 := dropFn } (h8 := hx8)]; sym_branch hbr
  · sym_bind_regs r0; exact hcont r0 (by constructor <;> rfl)
  · sym_steps; sym_step; sym_bind_regs rC
    exact reaches_blr_call (Frame := Frame) (rb := rC) (cap := rem) (nextPc := pl.atomAddr handshakeInitiateAtom.id + 0x56c#64) hdrop hsp rfl (Nat.zero_le rem)
      (by dsimp only [noopRetSpec]; rw [show rC.sp = rb.sp from rfl, emp_sepConj]; sep_perm)
      fun rb' hcs => Reaches.mono_pre (by dsimp only [noopRetSpec]; rw [show rC.sp = rb.sp from rfl, emp_sepConj]; sep_perm) (hcont rb' (CalleeSavedPreserved.trans (by constructor <;> rfl) hcs))

set_option maxHeartbeats 400000 in
private theorem initiate_base_kp_3b4_to_43c {rb0 r1 : MachineRegs} {rem : Nat} {post : BitVec 64 → SepProp}
    (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr nextPtr : BitVec 64) {dqB dqTape : Dfrac} (bundle : PreKeyBundleData) (tape0 : List (BitVec 8)) {Keep : SepProp}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHandshakeInitLoadedCtx pl) (hproto : CliExtProtocol onExit pl ctx m F K pops abortP)
    (_hsp0 : rb0.sp.toNat % 16 = 0) (_hf_le : 7408 ≤ rb0.sp.toNat) (hrem : 128 + pops.callStack ≤ rem)
    (hsp : r1.sp = rb0.sp - 7408#64) (hx0 : r1.x0 = (rb0.sp - 7408#64) + 0x1600#64) (hx1 : r1.x1 = 32#64) (hx19 : r1.x19 = sretPtr)
    (hx21 : r1.x21 = (rb0.sp - 7408#64) + 0x298#64) (hx23 : r1.x23 = (rb0.sp - 7408#64) + 0x80#64) (hx29 : r1.x29 = (rb0.sp - 7408#64) + 0x1c90#64) (hsimd : SimdCsEq rb0 r1)
    (hk : ∀ (r2 : MachineRegs), let spF := rb0.sp - 7408#64
      let baseKp := initKeyPairFromRaw32 (coinsDraw tape0 32).1 (coinsDraw_fst_length tape0 32)
      r2.sp = spF → r2.x0 = idPtr → r2.x8 = pl.atomAddr identityStoreVtAtom.id → r2.x19 = sretPtr → r2.x20 = spF + 0x8b0#64 →
      r2.x21 = spF + 0x298#64 → r2.x23 = spF + 0x80#64 → r2.x29 = spF + 0x1c90#64 → SimdCsEq rb0 r2 →
      Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x43c#64)
        (ctx ∗ regsOwn r2 ∗ StackBelow spF rem ∗ InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
          KeyPairAt (spF + 0x298#64) .full baseKp ∗ PublicKeyAt (spF + 0x2d8#64) .full bundle.signedPreKeyPublic ∗
          ptsToU64 (spF + 0x2f8#64) .full (bundlePtr + 0x58#64) ∗ OptPreKeyIdAt (spF + 0x300#64) .full bundle.preKeyId ∗
          ptsToUninit (spF + 0x308#64) 0x2d0 ∗ ptsToUninit (spF + 0x5f0#64) 0x16a0 ∗ PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗
          CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (min tape0.length 32)) (tape0.drop 32) ∗ Keep) post) :
    let spF := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x3b4#64)
      (ctx ∗ regsOwn r1 ∗ StackBelow spF rem ∗ InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
        ptsToUninit (spF + 0x298#64) 0x340 ∗ ptsToUninit (spF + 0x5f0#64) 0x16a0 ∗ PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗
        CoinsState pl dqTape nextPtr tape0 ∗ Keep) post := by
  have hcode := hsInit_ctx_code hctx; have hv1 := hpl.no_veneers handshakeInitiateAtom.id 0x3b4
  have hv2 := hpl.no_veneers handshakeInitiateAtom.id 0x3f0; have hv3 := hpl.no_veneers handshakeInitiateAtom.id 0x408
  have _ := hcode; have _ := hrem; have _ := hv1; have _ := hv2; have _ := hv3; intro spF
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have h298_64 : (spF + 0x298#64).toNat + 64 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have h2d8_32 : (spF + 0x2d8#64).toNat + 32 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have h300_8 : (spF + 0x300#64).toNat + 8 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hfe0_32 : (spF + 0xfe0#64).toNat + 32 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have h1600_32 : (spF + 0x1600#64).toNat + 32 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have _ := hspF_al; have _ := hfe0_32; have _ := h1600_32
  have h298_sp := uninit_seg (spF + 0x298#64) [32, 32, 8, 8, 16, 8, 8, 0x2d0] (N := 0x340)
  have h5f0_sp := uninit_seg (spF + 0x5f0#64) [0x9f0, 16, 16, 0x600, 32, 0x670] (N := 0x16a0)
  dsimp only [UninitSegments] at h298_sp h5f0_sp; simp only [BitVec.add_assoc, BitVec.reduceAdd] at h298_sp h5f0_sp
  sep_rw [Entails.of_eq h298_sp]; sep_rw [Entails.of_eq h5f0_sp]
  rw [regs_eq_of_fields r1 { r1 with sp := spF, x0 := spF + 0x1600#64, x1 := 32#64, x19 := sretPtr, x21 := spF + 0x298#64, x23 := spF + 0x80#64, x29 := spF + 0x1c90#64 }
    (h0 := hx0) (h1 := hx1) (h19 := hx19) (h21 := hx21) (h23 := hx23) (h29 := hx29) (hsp := hsp)]; dsimp only [spF]
  sym_call (hrm_coins_fill_uninit_drop_ok dqTape ((rb0.sp - 7408#64) + 0x1600#64) nextPtr 32 tape0 hpl hctx)
  have hcsC := ‹CalleeSavedPreserved _ _›; rw [drop_min_length_eq tape0 32]
  have h32 : (coinsDraw tape0 32).1.length = 32 := coinsDraw_fst_length tape0 32; obtain ⟨b0, mid30, b31, hl30, hraw_eq, hcl_eq⟩ := clampScalarBytes_split32 h32
  have hsp_raw : ptsTo ((rb0.sp - 7408#64) + 0x1600#64) .full (coinsDraw tape0 32).1 = (ptsToU8 ((rb0.sp - 7408#64) + 0x1600#64) .full b0 ∗ ptsTo ((rb0.sp - 7408#64) + 0x1601#64) .full mid30 ∗ ptsToU8 ((rb0.sp - 7408#64) + 0x161f#64) .full b31) := by
    rw [hraw_eq]; dsimp only [ptsToU8]
    have a1 := ptsTo_append (addr := (rb0.sp - 7408#64) + 0x1600#64) (dq := .full) (bs1 := [b0]) (bs2 := mid30 ++ [b31]) (by simp [hl30])
    have a2 := ptsTo_append (addr := (rb0.sp - 7408#64) + 0x1601#64) (dq := .full) (bs1 := mid30) (bs2 := [b31]) (by simp [hl30])
    rw [show BitVec.ofNat 64 ([b0] : List (BitVec 8)).length = 1#64 from rfl, show ((rb0.sp - 7408#64) + 0x1600#64) + 1#64 = (rb0.sp - 7408#64) + 0x1601#64 by bv_omega] at a1
    rw [show BitVec.ofNat 64 mid30.length = 30#64 by simp [hl30], show ((rb0.sp - 7408#64) + 0x1601#64) + 30#64 = (rb0.sp - 7408#64) + 0x161f#64 by bv_omega] at a2
    rw [List.append_assoc, a1, a2]
  sep_rw [Entails.of_eq hsp_raw]; (apply reaches_clean_ctx ctx; (case h => infer_instance)); sym_steps to 0x3e0
  have hjoin_cl : ∀ (v0 v31 : BitVec 8), v0 = b0 &&& 0xf8#8 → v31 = (b31 &&& 0x7f#8) ||| 0x40#8 →
      (ptsToU8 ((rb0.sp - 7408#64) + 0x1600#64) .full v0 ∗ ptsTo ((rb0.sp - 7408#64) + 0x1601#64) .full mid30 ∗ ptsToU8 ((rb0.sp - 7408#64) + 0x161f#64) .full v31) ⊢
      ptsTo ((rb0.sp - 7408#64) + 0x1600#64) .full (clampScalarBytes (coinsDraw tape0 32).1) := by
    rintro _ _ rfl rfl; rw [hcl_eq]; dsimp only [ptsToU8]
    have a1 := (ptsTo_append (addr := (rb0.sp - 7408#64) + 0x1600#64) (dq := .full) (bs1 := [b0 &&& 0xf8#8]) (bs2 := mid30 ++ [(b31 &&& 0x7f#8) ||| 0x40#8]) (by simp [hl30])).symm
    have a2 := (ptsTo_append (addr := (rb0.sp - 7408#64) + 0x1601#64) (dq := .full) (bs1 := mid30) (bs2 := [(b31 &&& 0x7f#8) ||| 0x40#8]) (by simp [hl30])).symm
    rw [show BitVec.ofNat 64 ([b0 &&& 0xf8#8] : List (BitVec 8)).length = 1#64 from rfl, show ((rb0.sp - 7408#64) + 0x1600#64) + 1#64 = (rb0.sp - 7408#64) + 0x1601#64 by bv_omega] at a1
    rw [show BitVec.ofNat 64 mid30.length = 30#64 by simp [hl30], show ((rb0.sp - 7408#64) + 0x1601#64) + 30#64 = (rb0.sp - 7408#64) + 0x161f#64 by bv_omega] at a2
    rw [a2, a1, ← List.append_assoc]; exact Entails.rfl
  refine Reaches.mono_pre (Entails.trans (by sep_frame; exact Entails.rfl) (sepConj_mono_left _ (hjoin_cl _ _
    (by ext i hi; simp only [BitVec.truncate_eq_setWidth, BitVec.getElem_setWidth, BitVec.getElem_and]; match i, hi with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => simp)
    (by ext i hi; simp only [BitVec.truncate_eq_setWidth, BitVec.getElem_setWidth, BitVec.getElem_or, BitVec.getElem_and]; match i, hi with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => simp)))) ?_
  have hcl32 : (clampScalarBytes (coinsDraw tape0 32).1).length = 32 := by rw [hcl_eq]; simp [hl30]
  sep_rw [Entails.of_eq (split32_qpair ((rb0.sp - 7408#64) + 0x1600#64) .full _ hcl32)]; sym_steps to 0x3f0
  have hfe0_join : (ptsToU128 ((rb0.sp - 7408#64) + 0xfe0#64) .full (word128OfBytesLE (clampScalarBytes (coinsDraw tape0 32).1) 0) ∗ ptsToU128 ((rb0.sp - 7408#64) + 0xff0#64) .full (word128OfBytesLE ((clampScalarBytes (coinsDraw tape0 32).1).drop 16) 0)) =
      ptsTo ((rb0.sp - 7408#64) + 0xfe0#64) .full (clampScalarBytes (coinsDraw tape0 32).1) := by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using (split32_qpair ((rb0.sp - 7408#64) + 0xfe0#64) .full _ hcl32).symm
  sep_rw [Entails.of_eq hfe0_join]; sep_rw [Entails.of_eq (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using (split32_qpair ((rb0.sp - 7408#64) + 0x1600#64) .full _ hcl32).symm)]
  refine reaches_forget_ptsTo_len ((rb0.sp - 7408#64) + 0x1600#64) 32 hcl32 (by sep_frame; exact Entails.rfl) ?_; (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (hproto.private_key_derive_pub_ok ((rb0.sp - 7408#64) + 0x298#64) ((rb0.sp - 7408#64) + 0xfe0#64) .full (clampScalarBytes (coinsDraw tape0 32).1))
  have hcsD := ‹CalleeSavedPreserved _ _›; sep_rw [Entails.of_eq (split32_qpair ((rb0.sp - 7408#64) + 0xfe0#64) .full _ hcl32)]
  (apply reaches_clean_ctx ctx; (case h => infer_instance)); sym_steps to 0x408; sep_rw [Entails.of_eq hfe0_join]
  sep_rw [Entails.of_eq (show ptsTo ((rb0.sp - 7408#64) + 0x2b8#64) .full (leBytes128 (word128OfBytesLE (clampScalarBytes (coinsDraw tape0 32).1) 0) ++ leBytes128 (word128OfBytesLE ((clampScalarBytes (coinsDraw tape0 32).1).drop 16) 0)) = ptsTo ((rb0.sp - 7408#64) + 0x2b8#64) .full (clampScalarBytes (coinsDraw tape0 32).1) by rw [← ptsToU128_pair_eq, ← split32_qpair _ .full _ hcl32])]
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (hproto.x25519_static_drop_ok ((rb0.sp - 7408#64) + 0xfe0#64) (clampScalarBytes (coinsDraw tape0 32).1)); have hcsX := ‹CalleeSavedPreserved _ _›
  have h5f0_back := uninit_seg ((rb0.sp - 7408#64) + 0x5f0#64) [0x9f0, 32, 0x600, 32, 0x670] (N := 0x16a0)
  dsimp only [UninitSegments] at h5f0_back; simp only [BitVec.add_assoc, BitVec.reduceAdd] at h5f0_back
  sep_rw [Entails.of_eq h5f0_back.symm]
  refine reaches_apply_sub (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using fold_initKeyPairFromRaw32 ((rb0.sp - 7408#64) + 0x298#64) h32 h298_64) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub (preKeyBundle_spk_preKeyId m.Block bundlePtr dqB bundle) (by sep_frame; exact Entails.rfl) ?_
  sep_rw [Entails.of_eq (publicKeyAt_as_wwq (bundlePtr + 0x18#64) dqB bundle.signedPreKeyPublic)]; sym_open_inv as ⟨hspk_bnd⟩
  refine reaches_apply_sub (optPreKeyIdAt_reloc_u64 (bundlePtr + 0x70#64) ((rb0.sp - 7408#64) + 0x300#64) dqB bundle.preKeyId h300_8) (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨wOptId⟩; dsimp only [InitiateLocals]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  (apply reaches_clean_ctx ctx; (case h => infer_instance)); sym_steps to 0x43c; sym_bind_regs rOut
  have hfold_spk_src : (ptsToU64 (bundlePtr + 0x18#64) dqB (word64OfBytesLE bundle.signedPreKeyPublic.bytes.toList 0) ∗ ptsToU64 (bundlePtr + 0x20#64) dqB (word64OfBytesLE (bundle.signedPreKeyPublic.bytes.toList.drop 8) 0) ∗ ptsToU128 (bundlePtr + 0x28#64) dqB (word128OfBytesLE (bundle.signedPreKeyPublic.bytes.toList.drop 16) 0)) ⊢ PublicKeyAt (bundlePtr + 0x18#64) dqB bundle.signedPreKeyPublic := by
    rw [publicKeyAt_as_wwq, pure_eq_emp hspk_bnd, emp_sepConj]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
  have hfold_spk_dst : (ptsToU64 ((rb0.sp - 7408#64) + 0x2d8#64) .full (word64OfBytesLE bundle.signedPreKeyPublic.bytes.toList 0) ∗ ptsToU64 ((rb0.sp - 7408#64) + 0x2e0#64) .full (word64OfBytesLE (bundle.signedPreKeyPublic.bytes.toList.drop 8) 0) ∗ ptsToU128 ((rb0.sp - 7408#64) + 0x2e8#64) .full (word128OfBytesLE (bundle.signedPreKeyPublic.bytes.toList.drop 16) 0)) ⊢ PublicKeyAt ((rb0.sp - 7408#64) + 0x2d8#64) .full bundle.signedPreKeyPublic := by
    rw [publicKeyAt_as_wwq, pure_eq_emp h2d8_32, emp_sepConj]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
  refine reaches_apply_sub hfold_spk_src (by sep_frame; exact Entails.rfl)
    (reaches_apply_sub hfold_spk_dst (by sep_frame; exact Entails.rfl)
      (reaches_apply_sub (sepImp_mp_swap (ptsToU64 (bundlePtr + 0x70#64) dqB wOptId) (OptPreKeyIdAt (bundlePtr + 0x70#64) dqB bundle.preKeyId)) (by sep_frame; exact Entails.rfl)
        (reaches_apply_sub (sepImp_mp_swap (ptsToU64 ((rb0.sp - 7408#64) + 0x300#64) .full wOptId) (OptPreKeyIdAt ((rb0.sp - 7408#64) + 0x300#64) .full bundle.preKeyId)) (by sep_frame; exact Entails.rfl)
          (reaches_apply_sub (sepImp_mp_swap (PublicKeyAt (bundlePtr + 0x18#64) dqB bundle.signedPreKeyPublic ∗ OptPreKeyIdAt (bundlePtr + 0x70#64) dqB bundle.preKeyId) (PreKeyBundleOwn m.Block bundlePtr dqB bundle)) (by sep_frame; exact Entails.rfl) ?_))))
  exact Reaches.mono_pre (by dsimp only [InitiateLocals]; sep_perm)
    (hk rOut rfl rfl rfl rfl rfl rfl rfl rfl (by dsimp only [rOut]; exact simdCsEq_of_cs (simdCsEq_of_cs (simdCsEq_of_cs hsimd hcsC) hcsD) hcsX))

private theorem ok_5f0_split (spF : BitVec 64) :
    ptsToUninit (spF + 0x5f0#64) 0x1010 = (ptsToUninit (spF + 0x5f0#64) 0x158 ∗ ptsToUninit (spF + 0x748#64) 8 ∗
      ptsToUninit (spF + 0x750#64) 1 ∗ ptsToUninit (spF + 0x751#64) 7 ∗ ptsToUninit (spF + 0x758#64) 7 ∗ ptsToUninit (spF + 0x75f#64) 0xea1) := by
  simpa only [UninitSegments, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc] using uninit_seg (spF + 0x5f0#64) [0x158, 8, 1, 7, 7, 0xea1] (N := 0x1010)

set_option maxHeartbeats 400000 in
private theorem initiate_poll_id_kp_err_460 {Frame Out : SepProp} {rb0 rP : MachineRegs} {rem paP saP : Nat}
    (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr futPtr : BitVec 64) (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHandshakeInitLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat) (hrem : 128 + m.freeStackNeed ≤ rem)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hspP : rP.sp = rb0.sp - 7408#64) (hx19 : rP.x19 = sretPtr) (hx20 : rP.x20 = (rb0.sp - 7408#64) + 0x8b0#64) (hx29 : rP.x29 = (rb0.sp - 7408#64) + 0x1c90#64) (hsimdP : SimdCsEq rb0 rP)
    (herr : PollReadyUnitResultOwn m.Block sretPtr false ∗ m.Heap paP saP ∗ Frame ⊢ Out) :
    let spF := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x460#64)
      (ctx ∗ regsOwn rP ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 48 ∗ ptsToUninit spF 0x80 ∗
        InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗ SessionRecordRawOwn m.Block (spF + 0x128#64) .full prev curr ∗
        ptsToUninit (spF + 0x298#64) 0x328 ∗ ptsToU64 (spF + 0x5c0#64) .full futPtr ∗
        ptsToU64 (spF + 0x5c8#64) .full (pl.atomAddr getIdentityKeyPairFutVtAtom.id) ∗ ptsToUninit (spF + 0x5d0#64) 8 ∗ InitiateWakerSlots pl spF ∗
        ptsToUninit (spF + 0x5f0#64) 0x1010 ∗ PollReadyIdentityKeyPairResultOwn m.Block (spF + 0x1600#64) none ∗
        ptsToUninit (spF + 0x1648#64) 0x648 ∗ SavedRegs96 (spF + 0x1c90#64) rb0 ∗ BoxedFuture16SelfOwn m.Block futPtr idPtr 1#8 ∗ m.Heap paP saP ∗ Frame)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 7408) ∗ Out) := by
  have hcode := hsInit_ctx_code hctx; have hv := hpl.no_veneers handshakeInitiateAtom.id 0x57c; have _ := hcode; have _ := hv; intro spF
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  refine reaches_pers_extract hs.vt_get_id_kp ?_; dsimp only [DynFutureVtableLoaded]; sym_open_inv
  dsimp only [PollReadyIdentityKeyPairResultOwn]; sym_open_inv as ⟨pad7, tail16, _, hl7, hl16⟩
  obtain ⟨p0, p1, p2, p3, p4, p5, p6, rfl⟩ := obtain_bytes7 hl7
  have hpad_join : (ptsToU8 (spF + 0x1600#64) .full 1#8 ∗ ptsTo ((spF + 0x1600#64) + 1#64) .full [p0, p1, p2, p3, p4, p5, p6]) = ptsTo (spF + 0x1600#64) .full [1#8, p0, p1, p2, p3, p4, p5, p6] := by
    simpa only [ptsToU8, List.length_singleton, List.singleton_append] using (ptsTo_append (addr := spF + 0x1600#64) (dq := .full) (bs1 := [1#8]) (bs2 := [p0, p1, p2, p3, p4, p5, p6]) (by simp)).symm
  sep_rw [Entails.of_eq hpad_join]
  refine reaches_apply_sub (relocHead_speAny m.Block ((spF + 0x1600#64) + 8#64) sretPtr hsret_48) (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨wSpe, bs40, hwSpe, hl40⟩
  sep_rw [Entails.of_eq (split_ptsTo_40_5x64 (((spF + 0x1600#64) + 8#64) + 8#64) hl40)]
  have ht16 : ptsTo ((spF + 0x1600#64) + 56#64) .full tail16 = (ptsToU64 (spF + 0x1638#64) .full (word64OfBytesLE tail16 0) ∗ ptsToU8 (spF + 0x1640#64) .full (tail16.getD 8 0#8) ∗ ptsTo (spF + 0x1641#64) .full (tail16.drop 9)) := by
    rw [show (spF + 0x1600#64) + 56#64 = spF + 0x1638#64 by bv_omega, split_ptsTo_word64 (spF + 0x1638#64) (n := 8) hl16]
    rcases h8 : tail16.drop 8 with _ | ⟨b8, rest7⟩
    · exfalso; simpa [hl16] using congrArg List.length h8
    rw [getD_of_drop_cons h8, show tail16.drop 9 = rest7 by rw [show (9 : Nat) = 8 + 1 from rfl, ← List.drop_drop, h8, List.drop_succ_cons, List.drop_zero]]; dsimp only [ptsToU8]
    have a := ptsTo_append (addr := spF + 0x1640#64) (dq := .full) (bs1 := [b8]) (bs2 := rest7) (by have h := congrArg List.length h8; simp [hl16] at h; simp; omega)
    rw [List.singleton_append, show BitVec.ofNat 64 ([b8] : List (BitVec 8)).length = 1#64 from rfl, show (spF + 0x1640#64) + 1#64 = spF + 0x1641#64 by bv_omega] at a
    rw [show (spF + 0x1638#64) + 8#64 = spF + 0x1640#64 by bv_omega, a]
  sep_rw [Entails.of_eq ht16]
  have hsp0_split : ptsToUninit spF 0x80 = (ptsToUninit spF 0x78 ∗ ptsToUninit (spF + 0x78#64) 8) := ptsToUninit_add (addr := spF) (m := 0x78) (n := 8) (by decide)
  sep_rw [Entails.of_eq hsp0_split]; sep_rw [Entails.of_eq (ok_5f0_split spF)]
  refine reaches_materialize_uninit (spF + 0x758#64) 7 (by sep_frame; exact Entails.rfl) fun u7 hu7 => ?_
  obtain ⟨u0, u1, u2, u3, u4, u5, u6, rfl⟩ := obtain_bytes7 hu7
  rw [regs_eq_of_fields rP { rP with sp := spF, x19 := sretPtr, x20 := spF + 0x8b0#64, x29 := spF + 0x1c90#64 } (h19 := hx19) (h20 := hx20) (h29 := hx29) (hsp := hspP)]
  dsimp only [spF]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_steps to 0x540; dsimp only [AtomSep.Pure.writeSlice, leBytes32, List.take, List.drop, List.append]
  sym_steps to 0x560; sym_bind_regs rPreD
  refine reaches_opt_drop_560 (rb := rPreD) (rem := rem) hctx hs.fut_drop_noop_ok hspF_al rfl (by dsimp only [rPreD]; sep_frame; exact Entails.rfl) fun rAD hcsD => ?_
  rw [show rPreD.sp = rb0.sp - 7408#64 from rfl]; dsimp only [rPreD] at hcsD
  refine reaches_forget_boxed16Self futPtr idPtr 1#8 (by sep_frame; exact Entails.rfl) fun hfut_ne => ?_; have _ := hfut_ne
  rw [regs_eq_of_fields rAD { rAD with sp := rb0.sp - 7408#64, x19 := sretPtr, x20 := futPtr, x21 := word64OfBytesLE (bs40.drop 32) 0, x22 := 1#64, x23 := pl.atomAddr getIdentityKeyPairFutVtAtom.id, x24 := word64OfBytesLE (bs40.drop 24) 0, x25 := word64OfBytesLE (bs40.drop 8) 0, x26 := wSpe, x27 := word64OfBytesLE bs40 0, x28 := word64OfBytesLE (bs40.drop 16) 0, x29 := (rb0.sp - 7408#64) + 0x1c90#64 }
    (h19 := hcsD.x19_eq) (h20 := hcsD.x20_eq) (h21 := hcsD.x21_eq) (h22 := hcsD.x22_eq) (h23 := hcsD.x23_eq) (h24 := hcsD.x24_eq) (h25 := hcsD.x25_eq) (h26 := hcsD.x26_eq) (h27 := hcsD.x27_eq) (h28 := hcsD.x28_eq) (h29 := hcsD.x29_eq) (hsp := hcsD.sp_eq)]
  sym_steps to 0x57c; (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (dealloc_no_refund_in_hrm_ctx m futPtr 16 paP saP hpl hs.runtimeCtx hm)
  have hcsF := ‹CalleeSavedPreserved _ _›; (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_steps to 0x1570; dsimp only [AtomSep.Pure.writeSlice, leBytes32, List.take, List.drop, List.append]
  refine reaches_forget_u64 ((rb0.sp - 7408#64) + 0x78#64) _ (by sep_frame; exact Entails.rfl) ?_; sep_rw [Entails.of_eq hsp0_split.symm]
  refine reaches_forget_u64 ((rb0.sp - 7408#64) + 0x5c0#64) _ (by sep_frame; exact Entails.rfl)
    (reaches_forget_u64 ((rb0.sp - 7408#64) + 0x5c8#64) _ (by sep_frame; exact Entails.rfl)
      (reaches_forget_u64 ((rb0.sp - 7408#64) + 0x748#64) _ (by sep_frame; exact Entails.rfl)
        (reaches_forget_u8 ((rb0.sp - 7408#64) + 0x750#64) _ (by sep_frame; exact Entails.rfl)
          (reaches_forget_ptsTo_len ((rb0.sp - 7408#64) + 0x758#64) 7 rfl (by sep_frame; exact Entails.rfl) ?_))))
  sep_rw [Entails.of_eq (ok_5f0_split (rb0.sp - 7408#64)).symm]
  sep_rw [Entails.of_eq (split_ptsTo_40_5x64 (((rb0.sp - 7408#64) + 0x1600#64) + 16#64) hl40).symm]
  sep_rw [Entails.of_eq ht16.symm]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_forget_ptsTo_len ((rb0.sp - 7408#64) + 0x1600#64) 8 rfl (by sep_frame; exact Entails.rfl)
    (reaches_forget_u64 ((rb0.sp - 7408#64) + 0x1608#64) _ (by sep_frame; exact Entails.rfl)
      (reaches_forget_ptsTo_len ((rb0.sp - 7408#64) + 0x1610#64) 40 hl40 (by sep_frame; exact Entails.rfl)
        (reaches_forget_ptsTo_len ((rb0.sp - 7408#64) + 0x1638#64) 16 hl16 (by sep_frame; exact Entails.rfl) ?_)))
  have hm298 := uninit_seg ((rb0.sp - 7408#64) + 0x298#64) [0x328, 8, 8, 8] (N := 0x340)
  have hm5f0 := uninit_seg ((rb0.sp - 7408#64) + 0x5f0#64) [0x1010, 8, 8, 40, 16, 0x648] (N := 0x16a0)
  sym_bind_regs rE
  exact Reaches.mono_pre (by rw [hm298, hm5f0]; dsimp only [UninitSegments]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm)
    (initiate_err_1570 (rb := rE) (pa := paP) (sa := saP)
      (Frame := ((ptsToU64 sretPtr .full wSpe ∗ ptsTo (sretPtr + 8#64) .full bs40) -∗ SignalProtocolErrorAnyOwn m.Block sretPtr .full) ∗ Frame)
      sretPtr remotePtr localPtr sessPtr idPtr bundlePtr prev curr hpl hctx hm hs hsp0 hf_le hrem hsret_al hsret_48 rfl rfl rfl hwSpe.2
      (by dsimp only [rE]; exact simdCsEq_of_cs (simdCsEq_of_cs hsimdP hcsD) hcsF)
      (by rw [show rE.x26 = wSpe from rfl, show leBytes64 rE.x27 ++ leBytes64 rE.x25 ++ leBytes64 rE.x28 ++ leBytes64 rE.x24 ++ leBytes64 rE.x21 = bs40 from pack_leBytes64_5 hl40]
          exact Entails.trans (by sep_perm : _ ⊢ ((ptsToU64 sretPtr .full wSpe ∗ ptsTo (sretPtr + 8#64) .full bs40) ∗ ((ptsToU64 sretPtr .full wSpe ∗ ptsTo (sretPtr + 8#64) .full bs40) -∗ SignalProtocolErrorAnyOwn m.Block sretPtr .full)) ∗ m.Heap paP saP ∗ Frame) (Entails.trans (sepConj_mono_left _ (sepImp_mp_swap _ _)) herr)))

private theorem ok_30f_join (spF : BitVec 64) {bs32 bs48 : List (BitVec 8)}
    (hrep32 : (leBytes64 (word64OfBytesLE bs48 0) ++ leBytes64 (word64OfBytesLE (bs48.drop 8) 0)) ++
      (leBytes64 (word64OfBytesLE (bs48.drop 16) 0) ++ leBytes64 (word64OfBytesLE (bs48.drop 24) 0)) = bs32) :
    (ptsTo (spF + 0x30f#64) .full (leBytes64 (word64OfBytesLE bs48 0) ++ leBytes64 (word64OfBytesLE (bs48.drop 8) 0)) ∗
      ptsTo (spF + 0x31f#64) .full (leBytes64 (word64OfBytesLE (bs48.drop 16) 0) ++ leBytes64 (word64OfBytesLE (bs48.drop 24) 0))) = ptsTo (spF + 0x30f#64) .full bs32 := by
  have a := (ptsTo_append (addr := spF + 0x30f#64) (dq := .full)
    (bs1 := leBytes64 (word64OfBytesLE bs48 0) ++ leBytes64 (word64OfBytesLE (bs48.drop 8) 0))
    (bs2 := leBytes64 (word64OfBytesLE (bs48.drop 16) 0) ++ leBytes64 (word64OfBytesLE (bs48.drop 24) 0)) (by simp)).symm
  rw [show BitVec.ofNat 64 (leBytes64 (word64OfBytesLE bs48 0) ++ leBytes64 (word64OfBytesLE (bs48.drop 8) 0)).length = 16#64 from rfl,
    show (spF + 0x30f#64) + 16#64 = spF + 0x31f#64 by bv_omega, hrep32] at a; exact a

set_option maxHeartbeats 400000 in
private theorem initiate_poll_id_kp_post_580 {Rest : SepProp} {rb0 rF : MachineRegs} {rem : Nat} {post : BitVec 64 → SepProp}
    (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr : BitVec 64) (ourIk : IdentityKey) (ourIdSk : PrivateKey)
    {a0 a1 a2 a3 a4 a5 a6 v0 v1 v2 v3 v4 v5 v6 a63 : BitVec 8} {ikTail25 skHead7 mid16 bs48 pad7 b1600 : List (BitVec 8)} {w55 w5c0 w5c8 : BitVec 64}
    (hctx : ctx ⊢ CliHandshakeInitLoadedCtx pl) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat)
    (hl25 : ikTail25.length = 25) (hl7 : skHead7.length = 7) (hl16 : mid16.length = 16) (hbs48 : bs48 = (ikTail25 ++ skHead7) ++ mid16)
    (hl1600 : b1600.length = 8) (hlpad7 : pad7.length = 7)
    (hdst_pk : (ptsTo ((rb0.sp - 7408#64) + 0x308#64) .full [a0, a1, a2, a3, a4, a5, a6] ∗ ptsTo ((rb0.sp - 7408#64) + 0x30f#64) .full (ikTail25 ++ skHead7)) ⊢
      PublicKeyAt ((rb0.sp - 7408#64) + 0x308#64) .full ourIk.publicKey ∗ ptsTo ((rb0.sp - 7408#64) + 0x328#64) .full skHead7)
    (hdst_sk : (ptsTo ((rb0.sp - 7408#64) + 0x328#64) .full skHead7 ∗ ptsTo ((rb0.sp - 7408#64) + 0x32f#64) .full mid16 ∗
        ptsToU64 ((rb0.sp - 7408#64) + 0x33f#64) .full w55 ∗ ptsToU8 ((rb0.sp - 7408#64) + 0x347#64) .full a63) ⊢ PrivateKeyAt ((rb0.sp - 7408#64) + 0x328#64) .full ourIdSk)
    (hspF : rF.sp = rb0.sp - 7408#64) (hx19 : rF.x19 = sretPtr) (hx21 : rF.x21 = word64OfBytesLE (bs48.drop 40) 0) (hx22 : rF.x22 = 0#64)
    (hx24 : rF.x24 = word64OfBytesLE (bs48.drop 32) 0) (hx25 : rF.x25 = word64OfBytesLE (bs48.drop 16) 0) (hx26 : rF.x26 = word64OfBytesLE bs48 0)
    (hx27 : rF.x27 = word64OfBytesLE (bs48.drop 8) 0) (hx28 : rF.x28 = word64OfBytesLE (bs48.drop 24) 0) (hx29 : rF.x29 = (rb0.sp - 7408#64) + 0x1c90#64) (hsimdF : SimdCsEq rb0 rF)
    (hok : ∀ (r3 : MachineRegs), let spF := rb0.sp - 7408#64
      r3.sp = spF → r3.x2 = bundlePtr + 0x78#64 → r3.x8 = spF + 0x298#64 → r3.x9 = spF + 0x2d8#64 → r3.x10 = spF + 0x308#64 → r3.x19 = sretPtr →
      r3.x22 = spF + 0x80#64 → r3.x23 = spF + 0x80#64 → r3.x27 = spF + 0x30f#64 → r3.x29 = spF + 0x1c90#64 →
      r3.simd.v0 = word128OfBytesLE ourIk.publicKey.bytes.toList 0 → r3.simd.v1 = word128OfBytesLE (ourIk.publicKey.bytes.toList.drop 16) 0 → SimdCsEq rb0 r3 →
      Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x5e8#64)
        (ctx ∗ regsOwn r3 ∗ StackBelow spF rem ∗ ptsToUninit spF 0x80 ∗ InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
          IdentityKeyPairAt (spF + 0x308#64) .full ourIk ourIdSk ∗ ptsToUninit (spF + 0x348#64) 0x290 ∗ ptsToUninit (spF + 0x5f0#64) 0x16a0 ∗ Rest) post) :
    let spF := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x580#64)
      (ctx ∗ regsOwn rF ∗ StackBelow spF rem ∗ ptsToUninit spF 0x78 ∗ ptsTo (spF + 0x78#64) .full (leBytes64 (spF + 0x298#64)) ∗
        InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗ ptsTo (spF + 0x308#64) .full [v0, v1, v2, v3, v4, v5, v6] ∗
        ptsToUninit (spF + 0x30f#64) 16 ∗ ptsToUninit (spF + 0x31f#64) 16 ∗ ptsToUninit (spF + 0x32f#64) 16 ∗
        ptsToUninit (spF + 0x33f#64) 8 ∗ ptsToUninit (spF + 0x347#64) 1 ∗ ptsToUninit (spF + 0x348#64) 0x278 ∗
        ptsToU64 (spF + 0x5c0#64) .full w5c0 ∗ ptsToU64 (spF + 0x5c8#64) .full w5c8 ∗ ptsToUninit (spF + 0x5d0#64) 8 ∗
        ptsToUninit (spF + 0x5f0#64) 0x158 ∗ ptsTo (spF + 0x748#64) .full (leBytes64 w55) ∗ ptsTo (spF + 0x750#64) .full [a63] ∗
        ptsToUninit (spF + 0x751#64) 7 ∗ ptsTo (spF + 0x758#64) .full [a0, a1, a2, a3, a4, a5, a6] ∗ ptsToUninit (spF + 0x75f#64) 0xea1 ∗
        ptsTo (spF + 0x1600#64) .full b1600 ∗ ptsTo (spF + 0x1608#64) .full bs48 ∗ ptsToU64 (spF + 0x1638#64) .full w55 ∗
        ptsToU8 (spF + 0x1640#64) .full a63 ∗ ptsTo (spF + 0x1641#64) .full pad7 ∗ ptsToUninit (spF + 0x1648#64) 0x648 ∗ Rest) post := by
  have hcode := hsInit_ctx_code hctx; have _ := hcode; have _ := hsp0; intro spF
  have h308_64 : (spF + 0x308#64).toNat + 64 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hl48 : bs48.length = 48 := by rw [hbs48]; simp [hl25, hl7, hl16]
  have hsp0_split : ptsToUninit spF 0x80 = (ptsToUninit spF 0x78 ∗ ptsToUninit (spF + 0x78#64) 8) := ptsToUninit_add (addr := spF) (m := 0x78) (n := 8) (by decide)
  rw [regs_eq_of_fields rF { rF with sp := spF, x19 := sretPtr, x21 := word64OfBytesLE (bs48.drop 40) 0, x22 := 0#64, x24 := word64OfBytesLE (bs48.drop 32) 0, x25 := word64OfBytesLE (bs48.drop 16) 0, x26 := word64OfBytesLE bs48 0, x27 := word64OfBytesLE (bs48.drop 8) 0, x28 := word64OfBytesLE (bs48.drop 24) 0, x29 := spF + 0x1c90#64 }
    (h19 := hx19) (h21 := hx21) (h22 := hx22) (h24 := hx24) (h25 := hx25) (h26 := hx26) (h27 := hx27) (h28 := hx28) (h29 := hx29) (hsp := hspF)]
  dsimp only [spF, InitiateLocals]; sym_steps to 0x5b0; simp only [readSlice_7_0_4, leBytes32_word32_4, writeSlice_7_3]
  sym_steps to 0x5d0; simp only [leBytes32_word32_4, writeSlice_7_0]
  obtain ⟨hrep32, hrep16⟩ := repack_48_32_16 (bs32 := ikTail25 ++ skHead7) (bs16 := mid16) (by simp [hl25, hl7]) hl16
  rw [← hbs48] at hrep32 hrep16; sep_rw [Entails.of_eq (ok_30f_join (rb0.sp - 7408#64) hrep32)]
  refine reaches_apply_sub hdst_pk (by sep_frame; exact Entails.rfl) ?_
  have hpk_q : PublicKeyAt ((rb0.sp - 7408#64) + 0x308#64) .full ourIk.publicKey =
      (ptsToU128 ((rb0.sp - 7408#64) + 0x308#64) .full (word128OfBytesLE ourIk.publicKey.bytes.toList 0) ∗
        ptsToU128 ((rb0.sp - 7408#64) + 0x318#64) .full (word128OfBytesLE (ourIk.publicKey.bytes.toList.drop 16) 0)) := by
    dsimp only [PublicKeyAt]; rw [pure_eq_emp (by dsimp only [spF] at h308_64; omega), emp_sepConj]
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using split32_qpair ((rb0.sp - 7408#64) + 0x308#64) .full ourIk.publicKey.bytes.toList (by simp)
  sep_rw [Entails.of_eq hpk_q]; sym_steps to 0x5e8; sym_bind_regs rOut
  sep_rw [Entails.of_eq hpk_q.symm]; rw [hrep16]; refine reaches_apply_sub hdst_sk (by sep_frame; exact Entails.rfl) ?_
  have hfold_idkp : (PublicKeyAt ((rb0.sp - 7408#64) + 0x308#64) .full ourIk.publicKey ∗ PrivateKeyAt ((rb0.sp - 7408#64) + 0x328#64) .full ourIdSk) ⊢ IdentityKeyPairAt ((rb0.sp - 7408#64) + 0x308#64) .full ourIk ourIdSk := by
    dsimp only [IdentityKeyPairAt, KeyPairAt]; rw [pure_eq_emp h308_64, emp_sepConj]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
  refine reaches_apply_sub hfold_idkp (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 ((rb0.sp - 7408#64) + 0x78#64) _ (by sep_frame; exact Entails.rfl) ?_; sep_rw [Entails.of_eq hsp0_split.symm]
  refine reaches_forget_u64 ((rb0.sp - 7408#64) + 0x5c0#64) _ (by sep_frame; exact Entails.rfl)
    (reaches_forget_u64 ((rb0.sp - 7408#64) + 0x5c8#64) _ (by sep_frame; exact Entails.rfl)
      (reaches_forget_u64 ((rb0.sp - 7408#64) + 0x748#64) _ (by sep_frame; exact Entails.rfl)
        (reaches_forget_u8 ((rb0.sp - 7408#64) + 0x750#64) _ (by sep_frame; exact Entails.rfl)
          (reaches_forget_ptsTo_len ((rb0.sp - 7408#64) + 0x758#64) 7 rfl (by sep_frame; exact Entails.rfl) ?_))))
  sep_rw [Entails.of_eq (ok_5f0_split (rb0.sp - 7408#64)).symm]
  refine reaches_forget_ptsTo_len ((rb0.sp - 7408#64) + 0x1600#64) 8 hl1600 (by sep_frame; exact Entails.rfl)
    (reaches_forget_ptsTo_len ((rb0.sp - 7408#64) + 0x1608#64) 48 hl48 (by sep_frame; exact Entails.rfl)
      (reaches_forget_u64 ((rb0.sp - 7408#64) + 0x1638#64) _ (by sep_frame; exact Entails.rfl)
        (reaches_forget_u8 ((rb0.sp - 7408#64) + 0x1640#64) _ (by sep_frame; exact Entails.rfl)
          (reaches_forget_ptsTo_len ((rb0.sp - 7408#64) + 0x1641#64) 7 hlpad7 (by sep_frame; exact Entails.rfl) ?_))))
  have hm348 := uninit_seg ((rb0.sp - 7408#64) + 0x348#64) [0x278, 8, 8, 8] (N := 0x290)
  have hm5f0 := uninit_seg ((rb0.sp - 7408#64) + 0x5f0#64) [0x1010, 8, 48, 8, 1, 7, 0x648] (N := 0x16a0)
  exact Reaches.mono_pre (by rw [hm348, hm5f0]; dsimp only [UninitSegments, InitiateLocals]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm)
    (hok rOut rfl (by dsimp only [rOut]) (by dsimp only [rOut]) (by dsimp only [rOut]) (by dsimp only [rOut]) rfl rfl rfl (by dsimp only [rOut]) rfl (by dsimp only [rOut]) (by dsimp only [rOut]) (by dsimp only [rOut]; exact hsimdF))

set_option maxHeartbeats 400000 in
private theorem initiate_poll_id_kp_ok_460 {Keep : SepProp} {rb0 rP : MachineRegs} {rem paP saP : Nat} {post : BitVec 64 → SepProp}
    (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr futPtr : BitVec 64) (baseKp : KeyPair) (bundle : PreKeyBundleData) (ourIk : IdentityKey) (ourIdSk : PrivateKey)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHandshakeInitLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat) (hrem : 128 + m.freeStackNeed ≤ rem)
    (hspP : rP.sp = rb0.sp - 7408#64) (hx19 : rP.x19 = sretPtr) (hx20 : rP.x20 = (rb0.sp - 7408#64) + 0x8b0#64)
    (hx21 : rP.x21 = (rb0.sp - 7408#64) + 0x298#64) (hx29 : rP.x29 = (rb0.sp - 7408#64) + 0x1c90#64) (hsimdP : SimdCsEq rb0 rP)
    (hok : ∀ (r3 : MachineRegs), let spF := rb0.sp - 7408#64
      r3.sp = spF → r3.x2 = bundlePtr + 0x78#64 → r3.x8 = spF + 0x298#64 → r3.x9 = spF + 0x2d8#64 → r3.x10 = spF + 0x308#64 → r3.x19 = sretPtr →
      r3.x22 = spF + 0x80#64 → r3.x23 = spF + 0x80#64 → r3.x27 = spF + 0x30f#64 → r3.x29 = spF + 0x1c90#64 →
      r3.simd.v0 = word128OfBytesLE ourIk.publicKey.bytes.toList 0 → r3.simd.v1 = word128OfBytesLE (ourIk.publicKey.bytes.toList.drop 16) 0 → SimdCsEq rb0 r3 →
      Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x5e8#64)
        (ctx ∗ regsOwn r3 ∗ StackBelow spF rem ∗ ptsToUninit spF 0x80 ∗ InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
          KeyPairAt (spF + 0x298#64) .full baseKp ∗ PublicKeyAt (spF + 0x2d8#64) .full bundle.signedPreKeyPublic ∗
          ptsToU64 (spF + 0x2f8#64) .full (bundlePtr + 0x58#64) ∗ OptPreKeyIdAt (spF + 0x300#64) .full bundle.preKeyId ∗
          IdentityKeyPairAt (spF + 0x308#64) .full ourIk ourIdSk ∗ ptsToUninit (spF + 0x348#64) 0x290 ∗ ptsToUninit (spF + 0x5f0#64) 0x16a0 ∗ m.Heap paP saP ∗ Keep) post) :
    let spF := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x460#64)
      (ctx ∗ regsOwn rP ∗ StackBelow spF rem ∗ ptsToUninit spF 0x80 ∗ InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
        KeyPairAt (spF + 0x298#64) .full baseKp ∗ PublicKeyAt (spF + 0x2d8#64) .full bundle.signedPreKeyPublic ∗
        ptsToU64 (spF + 0x2f8#64) .full (bundlePtr + 0x58#64) ∗ OptPreKeyIdAt (spF + 0x300#64) .full bundle.preKeyId ∗
        ptsToUninit (spF + 0x308#64) 0x2b8 ∗ ptsToU64 (spF + 0x5c0#64) .full futPtr ∗
        ptsToU64 (spF + 0x5c8#64) .full (pl.atomAddr getIdentityKeyPairFutVtAtom.id) ∗ ptsToUninit (spF + 0x5d0#64) 8 ∗
        ptsToUninit (spF + 0x5f0#64) 0x1010 ∗ PollReadyIdentityKeyPairResultOwn m.Block (spF + 0x1600#64) (some (ourIk, ourIdSk)) ∗
        ptsToUninit (spF + 0x1648#64) 0x648 ∗ BoxedFuture16SelfOwn m.Block futPtr idPtr 1#8 ∗ m.Heap paP saP ∗ Keep) post := by
  have hcode := hsInit_ctx_code hctx; have hv := hpl.no_veneers handshakeInitiateAtom.id 0x57c
  have _ := hcode; have _ := hv; have _ := hrem; intro spF; have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have h308_64 : (spF + 0x308#64).toNat + 64 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  refine reaches_pers_extract hs.vt_get_id_kp ?_; dsimp only [DynFutureVtableLoaded]; sym_open_inv
  dsimp only [PollReadyIdentityKeyPairResultOwn]; sym_open_inv as ⟨pad7, _, hlpad7⟩
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, ikTail25, skHead7, mid16, w55, a63, hl25, hl7, hl16, hsrc, hdst_pk, hdst_sk⟩ :=
    split_idKp_poll_some (spF + 0x1600#64) (spF + 0x308#64) ourIk ourIdSk h308_64
  rw [List.append_assoc] at hsrc; refine reaches_apply_sub hsrc (by sep_frame; exact Entails.rfl) ?_
  have hl48 : (ikTail25 ++ (skHead7 ++ mid16)).length = 48 := by simp [hl25, hl7, hl16]
  sep_rw [Entails.of_eq (split_ptsTo_48_6x64 ((spF + 0x1600#64) + 8#64) hl48)]
  have hsp0_split : ptsToUninit spF 0x80 = (ptsToUninit spF 0x78 ∗ ptsToUninit (spF + 0x78#64) 8) := ptsToUninit_add (addr := spF) (m := 0x78) (n := 8) (by decide)
  have h308_sp := uninit_seg (spF + 0x308#64) [7, 16, 16, 16, 8, 1, 0x278] (N := 0x2b8)
  dsimp only [UninitSegments] at h308_sp; simp only [BitVec.add_assoc, BitVec.reduceAdd] at h308_sp
  sep_rw [Entails.of_eq hsp0_split]; sep_rw [Entails.of_eq h308_sp]; sep_rw [Entails.of_eq (ok_5f0_split spF)]
  refine reaches_materialize_uninit (spF + 0x758#64) 7 (by sep_frame; exact Entails.rfl) fun u7 hu7 => ?_
  obtain ⟨u0, u1, u2, u3, u4, u5, u6, rfl⟩ := obtain_bytes7 hu7
  refine reaches_materialize_uninit (spF + 0x308#64) 7 (by sep_frame; exact Entails.rfl) fun v7 hv7 => ?_
  obtain ⟨v0, v1, v2, v3, v4, v5, v6, rfl⟩ := obtain_bytes7 hv7
  rw [regs_eq_of_fields rP { rP with sp := spF, x19 := sretPtr, x20 := spF + 0x8b0#64, x21 := spF + 0x298#64, x29 := spF + 0x1c90#64 } (h19 := hx19) (h20 := hx20) (h21 := hx21) (h29 := hx29) (hsp := hspP)]
  dsimp only [spF]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_steps to 0x540; simp only [readSlice_7_0_4, leBytes32_word32_4, writeSlice_7_0]
  sym_steps to 0x560; simp only [leBytes32_word32_4, writeSlice_7_3]; sym_bind_regs rPreD
  refine reaches_opt_drop_560 (rb := rPreD) (rem := rem) hctx hs.fut_drop_noop_ok hspF_al rfl (by dsimp only [rPreD]; sep_frame; exact Entails.rfl) fun rAD hcsD => ?_
  rw [show rPreD.sp = rb0.sp - 7408#64 from rfl]
  refine reaches_forget_boxed16Self futPtr idPtr 1#8 (by sep_frame; exact Entails.rfl) fun hfut_ne => ?_; have _ := hfut_ne
  rw [regs_eq_of_fields rAD { rAD with sp := rb0.sp - 7408#64, x19 := sretPtr, x20 := futPtr, x21 := rPreD.x21, x22 := 0#64, x23 := pl.atomAddr getIdentityKeyPairFutVtAtom.id, x24 := rPreD.x24, x25 := rPreD.x25, x26 := rPreD.x26, x27 := rPreD.x27, x28 := rPreD.x28, x29 := (rb0.sp - 7408#64) + 0x1c90#64 }
    (h19 := hcsD.x19_eq) (h20 := hcsD.x20_eq) (h21 := hcsD.x21_eq) (h22 := hcsD.x22_eq) (h23 := hcsD.x23_eq) (h24 := hcsD.x24_eq) (h25 := hcsD.x25_eq) (h26 := hcsD.x26_eq) (h27 := hcsD.x27_eq) (h28 := hcsD.x28_eq) (h29 := hcsD.x29_eq) (hsp := hcsD.sp_eq)]
  dsimp only [rPreD]; sym_steps to 0x57c; (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (dealloc_no_refund_in_hrm_ctx m futPtr 16 paP saP hpl hs.runtimeCtx hm)
  have hcsF := ‹CalleeSavedPreserved _ _›; (apply reaches_clean_ctx ctx; (case h => infer_instance)); sym_bind_regs rF
  sep_rw [Entails.of_eq (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using (split_ptsTo_48_6x64 ((rb0.sp - 7408#64) + 0x1608#64) hl48).symm)]
  simp only [truncate8_zeroExtend64]; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hdst_pk hdst_sk
  exact Reaches.mono_pre (by sep_perm)
    (initiate_poll_id_kp_post_580 (rb0 := rb0) (rF := rF) (rem := rem) (v0 := v0) (v1 := v1) (v2 := v2) (v3 := v3) (v4 := v4) (v5 := v5) (v6 := v6)
      (bs48 := ikTail25 ++ (skHead7 ++ mid16)) (b1600 := [0#8, a0, a1, a2, a3, a4, a5, a6]) (pad7 := pad7)
      (w5c0 := futPtr) (w5c8 := pl.atomAddr getIdentityKeyPairFutVtAtom.id)
      (Rest := KeyPairAt ((rb0.sp - 7408#64) + 0x298#64) .full baseKp ∗ PublicKeyAt ((rb0.sp - 7408#64) + 0x2d8#64) .full bundle.signedPreKeyPublic ∗
        ptsToU64 ((rb0.sp - 7408#64) + 0x2f8#64) .full (bundlePtr + 0x58#64) ∗ OptPreKeyIdAt ((rb0.sp - 7408#64) + 0x300#64) .full bundle.preKeyId ∗ m.Heap paP saP ∗ Keep)
      sretPtr remotePtr localPtr sessPtr idPtr bundlePtr ourIk ourIdSk hctx hsp0 hf_le hl25 hl7 hl16 (List.append_assoc _ _ _).symm rfl hlpad7 hdst_pk hdst_sk
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by dsimp only [rF]; exact simdCsEq_of_cs (simdCsEq_of_cs hsimdP hcsD) hcsF)
      fun r3 hsp3 h2 h8 h9 h10 h19 h22 h23 h27 h29 hv0 hv1 hsimd3 => Reaches.mono_pre (by sep_perm) (hok r3 hsp3 h2 h8 h9 h10 h19 h22 h23 h27 h29 hv0 hv1 hsimd3))

set_option maxHeartbeats 400000 in
private theorem initiate_poll_id_kp_43c_to_5e8 {Keep Out : SepProp} {rb0 r2 : MachineRegs} {rem pa1 sa1 : Nat}
    (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr : BitVec 64) {dqOwn dqFs : Dfrac} {entries : FsPath → Option FsEntry} {chIdOwn : DirChanges}
    (baseKp : KeyPair) (bundle : PreKeyBundleData) (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHandshakeInitLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat) (hrem : 128 + m.mallocStackNeed + m.freeStackNeed + sops.pollStack ≤ rem)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_48 : sretPtr.toNat + 48 ≤ 2 ^ 64) (hv_idkp : DirValidRead entries [] chIdOwn idKeyPairFileBytes)
    (hpa1 : 132608 + sops.keyPollPhys ≤ pa1) (hsa1 : 32 + sops.keyPollSlots ≤ sa1)
    (hsp2 : r2.sp = rb0.sp - 7408#64) (hx0_2 : r2.x0 = idPtr) (hx8_2 : r2.x8 = pl.atomAddr identityStoreVtAtom.id) (hx19_2 : r2.x19 = sretPtr)
    (hx20_2 : r2.x20 = (rb0.sp - 7408#64) + 0x8b0#64) (hx21_2 : r2.x21 = (rb0.sp - 7408#64) + 0x298#64) (hx29_2 : r2.x29 = (rb0.sp - 7408#64) + 0x1c90#64) (hsimd2 : SimdCsEq rb0 r2)
    (herr : evalGetIdentityKeyPair entries chIdOwn = none → ∀ pa' sa', pa1 - (132608 + sops.keyPollPhys) ≤ pa' → sa1 - (32 + sops.keyPollSlots) ≤ sa' →
      PollReadyUnitResultOwn m.Block sretPtr false ∗ DirOwn m.Block idPtr 1#64 0 dqOwn chIdOwn ∗ openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa' sa' ∗ Keep ⊢ Out)
    (hok : ∀ (ourIk : IdentityKey) (ourIdSk : PrivateKey) pa2 sa2 (r3 : MachineRegs), let spF := rb0.sp - 7408#64
      evalGetIdentityKeyPair entries chIdOwn = some (ourIk, ourIdSk) → pa1 - (132608 + sops.keyPollPhys) ≤ pa2 → sa1 - (32 + sops.keyPollSlots) ≤ sa2 →
      r3.sp = spF → r3.x2 = bundlePtr + 0x78#64 → r3.x8 = spF + 0x298#64 → r3.x9 = spF + 0x2d8#64 → r3.x10 = spF + 0x308#64 → r3.x19 = sretPtr →
      r3.x22 = spF + 0x80#64 → r3.x23 = spF + 0x80#64 → r3.x27 = spF + 0x30f#64 → r3.x29 = spF + 0x1c90#64 →
      r3.simd.v0 = word128OfBytesLE ourIk.publicKey.bytes.toList 0 → r3.simd.v1 = word128OfBytesLE (ourIk.publicKey.bytes.toList.drop 16) 0 → SimdCsEq rb0 r3 →
      Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x5e8#64)
        (ctx ∗ regsOwn r3 ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 48 ∗ ptsToUninit spF 0x80 ∗
          InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗ SessionRecordRawOwn m.Block (spF + 0x128#64) .full prev curr ∗
          KeyPairAt (spF + 0x298#64) .full baseKp ∗ PublicKeyAt (spF + 0x2d8#64) .full bundle.signedPreKeyPublic ∗
          ptsToU64 (spF + 0x2f8#64) .full (bundlePtr + 0x58#64) ∗ OptPreKeyIdAt (spF + 0x300#64) .full bundle.preKeyId ∗
          IdentityKeyPairAt (spF + 0x308#64) .full ourIk ourIdSk ∗ ptsToUninit (spF + 0x348#64) 0x290 ∗ InitiateWakerSlots pl spF ∗
          ptsToUninit (spF + 0x5f0#64) 0x16a0 ∗ SavedRegs96 (spF + 0x1c90#64) rb0 ∗ DirOwn m.Block idPtr 1#64 0 dqOwn chIdOwn ∗ openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa2 sa2 ∗ Keep)
        (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 7408) ∗ Out)) :
    let spF := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x43c#64)
      (ctx ∗ regsOwn r2 ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 48 ∗ ptsToUninit spF 0x80 ∗
        InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗ SessionRecordRawOwn m.Block (spF + 0x128#64) .full prev curr ∗
        KeyPairAt (spF + 0x298#64) .full baseKp ∗ PublicKeyAt (spF + 0x2d8#64) .full bundle.signedPreKeyPublic ∗
        ptsToU64 (spF + 0x2f8#64) .full (bundlePtr + 0x58#64) ∗ OptPreKeyIdAt (spF + 0x300#64) .full bundle.preKeyId ∗
        ptsToUninit (spF + 0x308#64) 0x2d0 ∗ InitiateWakerSlots pl spF ∗ ptsToUninit (spF + 0x5f0#64) 0x16a0 ∗
        SavedRegs96 (spF + 0x1c90#64) rb0 ∗ DirOwn m.Block idPtr 1#64 0 dqOwn chIdOwn ∗ openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa1 sa1 ∗ Keep)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 7408) ∗ Out) := by
  have hcode := hsInit_ctx_code hctx; have _ := hcode; intro spF
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have h1600_al : (spF + 0x1600#64).toNat % 8 = 0 := by dsimp only [spF]; bv_omega
  have h1600_72 : (spF + 0x1600#64).toNat + 72 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hpa16 : mallocPhysCost 16 ≤ pa1 := Nat.le_trans (by decide : mallocPhysCost 16 ≤ 132608) (by omega)
  have hsa16 : mallocSlotsCost 16 ≤ sa1 := Nat.le_trans (by decide : mallocSlotsCost 16 ≤ 32) (by omega)
  refine reaches_pers_extract (vt_slot_get_id_kp hctx) ?_; sym_open_inv
  have h308_sp := uninit_seg (spF + 0x308#64) [0x2b8, 8, 8, 8] (N := 0x2d0)
  have h5f0_sp := uninit_seg (spF + 0x5f0#64) [0x1010, 72, 0x648] (N := 0x16a0)
  dsimp only [UninitSegments] at h308_sp h5f0_sp; simp only [BitVec.add_assoc, BitVec.reduceAdd] at h308_sp h5f0_sp
  sep_rw [Entails.of_eq h308_sp]; sep_rw [Entails.of_eq h5f0_sp]
  rw [regs_eq_of_fields r2 { r2 with sp := spF, x0 := idPtr, x8 := pl.atomAddr identityStoreVtAtom.id, x19 := sretPtr, x20 := spF + 0x8b0#64, x21 := spF + 0x298#64, x29 := spF + 0x1c90#64 }
    (h0 := hx0_2) (h8 := hx8_2) (h19 := hx19_2) (h20 := hx20_2) (h21 := hx21_2) (h29 := hx29_2) (hsp := hsp2)]
  dsimp only [spF]; sym_steps to 0x440; sym_step; sym_bind_regs rC; (apply reaches_clean_ctx ctx; (case h => infer_instance))
  refine reaches_blr_call (rb := rC) (cap := rem) (nextPc := pl.atomAddr handshakeInitiateAtom.id + 0x444#64) (hs.get_id_kp_ok idPtr pa1 sa1) hspF_al rfl
    (by dsimp [getIdentityKeyPairSpec, boxed16SelfTraitSpec]; omega)
    (by dsimp only [getIdentityKeyPairSpec, boxed16SelfTraitSpec]; rw [show rC.sp = rb0.sp - 7408#64 from rfl, pure_eq_emp ⟨rfl, hpa16, hsa16⟩, emp_sepConj]; sep_frame; exact Entails.rfl)
    fun rF hcsF => ?_
  rw [show rC.sp = rb0.sp - 7408#64 from rfl]; dsimp only [getIdentityKeyPairSpec, boxed16SelfTraitSpec]; sym_open_inv as ⟨hvt⟩
  refine reaches_pers_extract hs.vt_get_id_kp ?_; dsimp only [DynFutureVtableLoaded]; sym_open_inv
  rw [regs_eq_of_fields rF { rF with sp := rb0.sp - 7408#64, x1 := pl.atomAddr getIdentityKeyPairFutVtAtom.id, x19 := sretPtr, x20 := (rb0.sp - 7408#64) + 0x8b0#64, x21 := (rb0.sp - 7408#64) + 0x298#64, x29 := (rb0.sp - 7408#64) + 0x1c90#64 }
    (h1 := hvt) (h19 := hcsF.x19_eq) (h20 := hcsF.x20_eq) (h21 := hcsF.x21_eq) (h29 := hcsF.x29_eq) (hsp := hcsF.sp_eq)]
  sym_steps to 0x45c; sym_step; sym_bind_regs rPoll; (apply reaches_clean_ctx ctx; (case h => infer_instance))
  have hpaP : sops.keyPollPhys ≤ pa1 - mallocPhysCost 16 := by (have : mallocPhysCost 16 ≤ 132608 := by decide); omega
  have hsaP : sops.keyPollSlots ≤ sa1 - mallocSlotsCost 16 := by (have : mallocSlotsCost 16 ≤ 32 := by decide); omega
  refine reaches_blr_call (rb := rPoll) (cap := rem) (nextPc := pl.atomAddr handshakeInitiateAtom.id + 0x460#64)
    (hs.poll_get_id_kp_ok ((rb0.sp - 7408#64) + 0x1600#64) rF.x0 idPtr dqOwn dqFs entries chIdOwn (pa1 - mallocPhysCost 16) (sa1 - mallocSlotsCost 16))
    hspF_al rfl (by dsimp [getIdentityKeyPairPollSpec]; omega)
    (by dsimp only [getIdentityKeyPairPollSpec]; rw [show rPoll.sp = rb0.sp - 7408#64 from rfl, pure_eq_emp ⟨rfl, rfl, h1600_al, h1600_72, hv_idkp, hpaP, hsaP⟩, emp_sepConj]; sep_frame; exact Entails.rfl)
    fun rP hcsP => ?_
  rw [show rPoll.sp = rb0.sp - 7408#64 from rfl]; dsimp only [getIdentityKeyPairPollSpec]; sym_open_inv as ⟨paP, saP, hpaP', hsaP'⟩
  have hpa_bound : pa1 - (132608 + sops.keyPollPhys) ≤ paP := by (have : mallocPhysCost 16 ≤ 132608 := by decide); omega
  have hsa_bound : sa1 - (32 + sops.keyPollSlots) ≤ saP := by (have : mallocSlotsCost 16 ≤ 32 := by decide); omega
  have hsimdP : SimdCsEq rb0 rP := simdCsEq_of_cs (simdCsEq_of_cs hsimd2 hcsF) hcsP
  cases hidkp : evalGetIdentityKeyPair entries chIdOwn with
  | none =>
    refine reaches_forget_keyPair ((rb0.sp - 7408#64) + 0x298#64) baseKp (by sep_frame; exact Entails.rfl)
      (reaches_forget_pubKey ((rb0.sp - 7408#64) + 0x2d8#64) bundle.signedPreKeyPublic (by sep_frame; exact Entails.rfl)
        (reaches_forget_u64 ((rb0.sp - 7408#64) + 0x2f8#64) _ (by sep_frame; exact Entails.rfl)
          (reaches_forget_optPreKeyId ((rb0.sp - 7408#64) + 0x300#64) bundle.preKeyId (by sep_frame; exact Entails.rfl) ?_)))
    have hm298 := uninit_seg ((rb0.sp - 7408#64) + 0x298#64) [64, 32, 8, 8, 0x2b8] (N := 0x328)
    exact Reaches.mono_pre (by rw [hm298]; dsimp only [UninitSegments]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm)
      (initiate_poll_id_kp_err_460 (rb0 := rb0) (rP := rP) (rem := rem) (paP := paP) (saP := saP)
        (Frame := DirOwn m.Block idPtr 1#64 0 dqOwn chIdOwn ∗ openatCap ∗ fsEntries dqFs entries ∗ Keep)
        sretPtr remotePtr localPtr sessPtr idPtr bundlePtr rF.x0 prev curr hpl hctx hm hs hsp0 hf_le (by omega) hsret_al hsret_48
        hcsP.sp_eq hcsP.x19_eq hcsP.x20_eq hcsP.x29_eq hsimdP (Entails.trans (by sep_perm) (herr hidkp paP saP hpa_bound hsa_bound)))
  | some p =>
    rcases p with ⟨ourIk, ourIdSk⟩
    exact Reaches.mono_pre (by sep_perm)
      (initiate_poll_id_kp_ok_460 (rb0 := rb0) (rP := rP) (rem := rem) (paP := paP) (saP := saP)
        (Keep := ptsToUninit sretPtr 48 ∗ SessionRecordRawOwn m.Block ((rb0.sp - 7408#64) + 0x128#64) .full prev curr ∗
          InitiateWakerSlots pl (rb0.sp - 7408#64) ∗ SavedRegs96 ((rb0.sp - 7408#64) + 0x1c90#64) rb0 ∗
          DirOwn m.Block idPtr 1#64 0 dqOwn chIdOwn ∗ openatCap ∗ fsEntries dqFs entries ∗ Keep)
        sretPtr remotePtr localPtr sessPtr idPtr bundlePtr rF.x0 baseKp bundle ourIk ourIdSk
        hpl hctx hm hs hsp0 hf_le (by omega) hcsP.sp_eq hcsP.x19_eq hcsP.x20_eq hcsP.x21_eq hcsP.x29_eq hsimdP
        fun r3 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 => Reaches.mono_pre (by sep_perm) (hok ourIk ourIdSk paP saP r3 hidkp hpa_bound hsa_bound h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13))

private theorem spF_5f0_split (spF : BitVec 64) :
    ptsToUninit (spF + 0x5f0#64) 0x16a0 =
      (ptsToUninit (spF + 0x5f0#64) 0x180 ∗ ptsToUninit (spF + 0x770#64) 16 ∗ ptsToUninit (spF + 0x780#64) 16 ∗
        ptsToUninit (spF + 0x790#64) 0x190 ∗ ptsToUninit (spF + 0x920#64) 16 ∗ ptsToUninit (spF + 0x930#64) 16 ∗
        ptsToUninit (spF + 0x940#64) 0x80 ∗ ptsToUninit (spF + 0x9c0#64) 16 ∗ ptsToUninit (spF + 0x9d0#64) 16 ∗
        ptsToUninit (spF + 0x9e0#64) 0x600 ∗ ptsToUninit (spF + 0xfe0#64) 16 ∗ ptsToUninit (spF + 0xff0#64) 16 ∗
        ptsToUninit (spF + 0x1000#64) 16 ∗ ptsToUninit (spF + 0x1010#64) 16 ∗ ptsToUninit (spF + 0x1020#64) 0x5e0 ∗
        ptsToUninit (spF + 0x1600#64) 16 ∗ ptsToUninit (spF + 0x1610#64) 16 ∗ ptsToUninit (spF + 0x1620#64) 16 ∗
        ptsToUninit (spF + 0x1630#64) 16 ∗ ptsToUninit (spF + 0x1640#64) 0x650) := by
  simpa only [UninitSegments, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc] using
    uninit_seg (spF + 0x5f0#64) [0x180, 16, 16, 0x190, 16, 16, 0x80, 16, 16, 0x600, 16, 16, 16, 16, 0x5e0, 16, 16, 16, 16, 0x650] (N := 0x16a0)

private theorem reaches_cleanup_684 {pc : BitVec 64} {P R : SepProp} {post : BitVec 64 → SepProp}
    (spF : BitVec 64) (baseKp : KeyPair) (spk : PublicKey) (ourIk : IdentityKey) (ourIdSk : PrivateKey) (w2f8 : BitVec 64)
    (h298_64 : (spF + 0x298#64).toNat + 64 ≤ 2 ^ 64) (h298_pub : (spF + 0x298#64).toNat + 32 ≤ 2 ^ 64) (h298_priv : ((spF + 0x298#64) + 32#64).toNat + 32 ≤ 2 ^ 64)
    (hperm : P ⊢ (ptsToU128 (spF + 0x298#64) .full (word128OfBytesLE baseKp.publicKey.bytes.toList 0) ∗
      ptsToU128 (spF + 0x2a8#64) .full (word128OfBytesLE (baseKp.publicKey.bytes.toList.drop 16) 0) ∗
      ptsToU128 (spF + 0x2b8#64) .full (word128OfBytesLE baseKp.privateKey.bytes.toList 0) ∗
      ptsToU128 (spF + 0x2c8#64) .full (word128OfBytesLE (baseKp.privateKey.bytes.toList.drop 16) 0) ∗
      ptsToU128 (spF + 0x2d8#64) .full (word128OfBytesLE spk.bytes.toList 0) ∗
      ptsToU128 (spF + 0x2e8#64) .full (word128OfBytesLE (spk.bytes.toList.drop 16) 0) ∗ ptsToU64 (spF + 0x2f8#64) .full w2f8 ∗
      IdentityKeyAt (spF + 0x308#64) .full ourIk ∗ ptsToU128 (spF + 0x328#64) .full (word128OfBytesLE ourIdSk.bytes.toList 0) ∗
      ptsToU128 (spF + 0x338#64) .full (word128OfBytesLE (ourIdSk.bytes.toList.drop 16) 0) ∗ ptsToUninit (spF + 0x348#64) 0x290) ∗ R)
    (hk : Reaches onExit pc (KeyPairAt (spF + 0x298#64) .full baseKp ∗ ptsToUninit (spF + 0x2d8#64) 0x28 ∗ ptsToUninit (spF + 0x308#64) 0x2d0 ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_
  sep_rw [Entails.of_eq (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using (split32_qpair (spF + 0x298#64) .full baseKp.publicKey.bytes.toList (by simp)).symm)]
  sep_rw [Entails.of_eq (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using (split32_qpair (spF + 0x2b8#64) .full baseKp.privateKey.bytes.toList (by simp)).symm)]
  sep_rw [Entails.of_eq (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using (split32_qpair (spF + 0x2d8#64) .full spk.bytes.toList (by simp)).symm)]
  sep_rw [Entails.of_eq (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using (split32_qpair (spF + 0x328#64) .full ourIdSk.bytes.toList (by simp)).symm)]
  have hfold_bkp : (ptsTo (spF + 0x298#64) .full baseKp.publicKey.bytes.toList ∗ ptsTo (spF + 0x2b8#64) .full baseKp.privateKey.bytes.toList) ⊢ KeyPairAt (spF + 0x298#64) .full baseKp := by
    dsimp only [KeyPairAt, PublicKeyAt, PrivateKeyAt]; rw [pure_eq_emp h298_64, pure_eq_emp h298_pub, pure_eq_emp h298_priv]; simp only [emp_sepConj, BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
  refine reaches_apply_sub hfold_bkp (by sep_frame; exact Entails.rfl)
    (reaches_forget_ptsTo_len (bs := spk.bytes.toList) (spF + 0x2d8#64) 32 (by simp) (by sep_frame; exact Entails.rfl)
      (reaches_forget_u64 (spF + 0x2f8#64) _ (by sep_frame; exact Entails.rfl)
        (reaches_forget_pubKey (spF + 0x308#64) ourIk.publicKey (by dsimp only [IdentityKeyAt]; sep_frame; exact Entails.rfl)
          (reaches_forget_ptsTo_len (bs := ourIdSk.bytes.toList) (spF + 0x328#64) 32 (by simp) (by sep_frame; exact Entails.rfl) ?_))))
  have hm1 := uninit_seg (spF + 0x2d8#64) [32, 8] (N := 0x28)
  have hm2 := uninit_seg (spF + 0x308#64) [32, 32, 0x290] (N := 0x2d0)
  exact Reaches.mono_pre (by rw [hm1, hm2]; dsimp only [UninitSegments]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm) hk

private theorem reaches_reset_5f0_16a0 {pc : BitVec 64} {P R : SepProp} {post : BitVec 64 → SepProp} (spF : BitVec 64)
    {v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 : BitVec 128}
    (hperm : P ⊢ (ptsToUninit (spF + 0x5f0#64) 0x180 ∗ ptsToU128 (spF + 0x770#64) .full v1 ∗ ptsToU128 (spF + 0x780#64) .full v2 ∗
      ptsToUninit (spF + 0x790#64) 0x190 ∗ ptsToU128 (spF + 0x920#64) .full v3 ∗ ptsToU128 (spF + 0x930#64) .full v4 ∗
      ptsToUninit (spF + 0x940#64) 0x80 ∗ ptsToU128 (spF + 0x9c0#64) .full v5 ∗ ptsToU128 (spF + 0x9d0#64) .full v6 ∗
      ptsToUninit (spF + 0x9e0#64) 0x600 ∗ ptsToU128 (spF + 0xfe0#64) .full v7 ∗ ptsToU128 (spF + 0xff0#64) .full v8 ∗
      ptsToU128 (spF + 0x1000#64) .full v9 ∗ ptsToU128 (spF + 0x1010#64) .full v10 ∗ ptsToUninit (spF + 0x1020#64) 0x5e0 ∗
      ptsToU128 (spF + 0x1600#64) .full v11 ∗ ptsToU128 (spF + 0x1610#64) .full v12 ∗ ptsToU128 (spF + 0x1620#64) .full v13 ∗
      ptsToU128 (spF + 0x1630#64) .full v14 ∗ ptsToUninit (spF + 0x1640#64) 0x650) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit (spF + 0x5f0#64) 0x16a0 ∗ R) post) : Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_; dsimp only [ptsToU128]
  refine reaches_forget_ptsTo_len (bs := leBytes128 v1) (spF + 0x770#64) 16 rfl (by sep_frame; exact Entails.rfl)
    (reaches_forget_ptsTo_len (bs := leBytes128 v2) (spF + 0x780#64) 16 rfl (by sep_frame; exact Entails.rfl)
      (reaches_forget_ptsTo_len (bs := leBytes128 v3) (spF + 0x920#64) 16 rfl (by sep_frame; exact Entails.rfl)
        (reaches_forget_ptsTo_len (bs := leBytes128 v4) (spF + 0x930#64) 16 rfl (by sep_frame; exact Entails.rfl)
          (reaches_forget_ptsTo_len (bs := leBytes128 v5) (spF + 0x9c0#64) 16 rfl (by sep_frame; exact Entails.rfl)
            (reaches_forget_ptsTo_len (bs := leBytes128 v6) (spF + 0x9d0#64) 16 rfl (by sep_frame; exact Entails.rfl)
              (reaches_forget_ptsTo_len (bs := leBytes128 v7) (spF + 0xfe0#64) 16 rfl (by sep_frame; exact Entails.rfl)
                (reaches_forget_ptsTo_len (bs := leBytes128 v8) (spF + 0xff0#64) 16 rfl (by sep_frame; exact Entails.rfl)
                  (reaches_forget_ptsTo_len (bs := leBytes128 v9) (spF + 0x1000#64) 16 rfl (by sep_frame; exact Entails.rfl)
                    (reaches_forget_ptsTo_len (bs := leBytes128 v10) (spF + 0x1010#64) 16 rfl (by sep_frame; exact Entails.rfl)
                      (reaches_forget_ptsTo_len (bs := leBytes128 v11) (spF + 0x1600#64) 16 rfl (by sep_frame; exact Entails.rfl)
                        (reaches_forget_ptsTo_len (bs := leBytes128 v12) (spF + 0x1610#64) 16 rfl (by sep_frame; exact Entails.rfl)
                          (reaches_forget_ptsTo_len (bs := leBytes128 v13) (spF + 0x1620#64) 16 rfl (by sep_frame; exact Entails.rfl)
                            (reaches_forget_ptsTo_len (bs := leBytes128 v14) (spF + 0x1630#64) 16 rfl (by sep_frame; exact Entails.rfl)
                              (Reaches.mono_pre (by rw [spF_5f0_split spF]; sep_perm) hk))))))))))))))

set_option maxHeartbeats 400000 in
private theorem initiate_clone_same_5e8_to_688 {Keep : SepProp} {rb0 r3 : MachineRegs} {rem pa2 sa2 : Nat} {post : BitVec 64 → SepProp}
    (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr : BitVec 64) {dqR dqL dqB : Dfrac} {rName lName : List (BitVec 8)} {rDev lDev : BitVec 8}
    (baseKp : KeyPair) (bundle : PreKeyBundleData) (ourIk : IdentityKey) (ourIdSk : PrivateKey)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHandshakeInitLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hproto : CliExtProtocol onExit pl ctx m F K pops abortP) (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (_hsp0 : rb0.sp.toNat % 16 = 0) (_hf_le : 7408 ≤ rb0.sp.toNat) (hrem : 1200 + m.mallocStackNeed ≤ rem)
    (hkpk_len : bundle.kyberPreKeyPublicRaw.length = 1568) (hpa2 : 207872 ≤ pa2) (hsa2 : 32 ≤ sa2)
    (hsp : r3.sp = rb0.sp - 7408#64) (hx2 : r3.x2 = bundlePtr + 0x78#64) (hx8 : r3.x8 = (rb0.sp - 7408#64) + 0x298#64)
    (hx9 : r3.x9 = (rb0.sp - 7408#64) + 0x2d8#64) (hx10 : r3.x10 = (rb0.sp - 7408#64) + 0x308#64) (hx19 : r3.x19 = sretPtr)
    (hx22 : r3.x22 = (rb0.sp - 7408#64) + 0x80#64) (hx23 : r3.x23 = (rb0.sp - 7408#64) + 0x80#64) (hx27 : r3.x27 = (rb0.sp - 7408#64) + 0x30f#64)
    (hx29 : r3.x29 = (rb0.sp - 7408#64) + 0x1c90#64) (hv0 : r3.simd.v0 = word128OfBytesLE ourIk.publicKey.bytes.toList 0)
    (hv1 : r3.simd.v1 = word128OfBytesLE (ourIk.publicKey.bytes.toList.drop 16) 0) (hsimd : SimdCsEq rb0 r3)
    (hk : ∀ (kpkClonePtr : BitVec 64) (r4 : MachineRegs), let spF := rb0.sp - 7408#64
      let selfS := isSameAccountBool ourIk lName bundle.identityKey rName
      kpkClonePtr ≠ 0#64 → kpkClonePtr.toNat + 1568 ≤ 2 ^ 64 → r4.sp = spF → r4.x0 = (if selfS then 1#64 else 0#64) → r4.x19 = sretPtr →
      r4.x22 = spF + 0x80#64 → r4.x23 = spF + 0x80#64 → r4.x25 = 1568#64 → r4.x26 = kpkClonePtr → r4.x27 = spF + 0x30f#64 → r4.x29 = spF + 0x1c90#64 → SimdCsEq rb0 r4 →
      Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x688#64)
        (ctx ∗ regsOwn r4 ∗ StackBelow spF rem ∗ InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
          KeyPairAt (spF + 0x298#64) .full baseKp ∗ ptsToUninit (spF + 0x2d8#64) 0x28 ∗ OptPreKeyIdAt (spF + 0x300#64) .full bundle.preKeyId ∗
          ptsToUninit (spF + 0x308#64) 0x2d0 ∗ ptsToUninit (spF + 0x5f0#64) 0x180 ∗
          ptsToU128 (spF + 0x770#64) .full (word128OfBytesLE bundle.signedPreKeyPublic.bytes.toList 0) ∗
          ptsToU128 (spF + 0x780#64) .full (word128OfBytesLE (bundle.signedPreKeyPublic.bytes.toList.drop 16) 0) ∗ ptsToUninit (spF + 0x790#64) 0x190 ∗
          ptsToU128 (spF + 0x920#64) .full (word128OfBytesLE bundle.identityKey.publicKey.bytes.toList 0) ∗
          ptsToU128 (spF + 0x930#64) .full (word128OfBytesLE (bundle.identityKey.publicKey.bytes.toList.drop 16) 0) ∗ ptsToUninit (spF + 0x940#64) 0x80 ∗
          ptsToU128 (spF + 0x9c0#64) .full (word128OfBytesLE bundle.signedPreKeyPublic.bytes.toList 0) ∗
          ptsToU128 (spF + 0x9d0#64) .full (word128OfBytesLE (bundle.signedPreKeyPublic.bytes.toList.drop 16) 0) ∗ ptsToUninit (spF + 0x9e0#64) 0x600 ∗
          ptsToU128 (spF + 0xfe0#64) .full (word128OfBytesLE ourIk.publicKey.bytes.toList 0) ∗
          ptsToU128 (spF + 0xff0#64) .full (word128OfBytesLE (ourIk.publicKey.bytes.toList.drop 16) 0) ∗
          ptsToU128 (spF + 0x1000#64) .full (word128OfBytesLE ourIdSk.bytes.toList 0) ∗
          ptsToU128 (spF + 0x1010#64) .full (word128OfBytesLE (ourIdSk.bytes.toList.drop 16) 0) ∗ ptsToUninit (spF + 0x1020#64) 0x5e0 ∗
          ptsToU128 (spF + 0x1600#64) .full (word128OfBytesLE baseKp.publicKey.bytes.toList 0) ∗
          ptsToU128 (spF + 0x1610#64) .full (word128OfBytesLE (baseKp.publicKey.bytes.toList.drop 16) 0) ∗
          ptsToU128 (spF + 0x1620#64) .full (word128OfBytesLE baseKp.privateKey.bytes.toList 0) ∗
          ptsToU128 (spF + 0x1630#64) .full (word128OfBytesLE (baseKp.privateKey.bytes.toList.drop 16) 0) ∗ ptsToUninit (spF + 0x1640#64) 0x650 ∗
          ptsTo kpkClonePtr .full bundle.kyberPreKeyPublicRaw ∗ m.Block kpkClonePtr 1568 ∗ CliAddressOwn m.Block remotePtr dqR rName rDev ∗
          CliAddressOwn m.Block localPtr dqL lName lDev ∗ PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗
          m.Heap (pa2 - mallocPhysCost 1568) (sa2 - mallocSlotsCost 1568) ∗ Keep) post) :
    let spF := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x5e8#64)
      (ctx ∗ regsOwn r3 ∗ StackBelow spF rem ∗ InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
        KeyPairAt (spF + 0x298#64) .full baseKp ∗ PublicKeyAt (spF + 0x2d8#64) .full bundle.signedPreKeyPublic ∗
        ptsToU64 (spF + 0x2f8#64) .full (bundlePtr + 0x58#64) ∗ OptPreKeyIdAt (spF + 0x300#64) .full bundle.preKeyId ∗
        IdentityKeyPairAt (spF + 0x308#64) .full ourIk ourIdSk ∗ ptsToUninit (spF + 0x348#64) 0x290 ∗ ptsToUninit (spF + 0x5f0#64) 0x16a0 ∗
        CliAddressOwn m.Block remotePtr dqR rName rDev ∗ CliAddressOwn m.Block localPtr dqL lName lDev ∗ PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗ m.Heap pa2 sa2 ∗ Keep) post := by
  have hcode := hsInit_ctx_code hctx; have hv1 := hpl.no_veneers handshakeInitiateAtom.id 0x64c
  have hv2 := hpl.no_veneers handshakeInitiateAtom.id 0x658; have hv3 := hpl.no_veneers handshakeInitiateAtom.id 0x66c
  have hv4 := hpl.no_veneers handshakeInitiateAtom.id 0x684
  have _ := hcode; have _ := hrem; have _ := hv1; have _ := hv2; have _ := hv3; have _ := hv4; intro spF
  sep_rw [Entails.of_eq (spF_5f0_split spF)]
  dsimp only [KeyPairAt, IdentityKeyPairAt, IdentityKeyAt, PublicKeyAt, PrivateKeyAt]
  sym_open_inv as ⟨h298_64, h298_pub, h298_priv, h2d8_32, h308_64, h308_pub, h308_priv⟩
  sep_rw [Entails.of_eq (split32_qpair (spF + 0x298#64) .full baseKp.publicKey.bytes.toList (by simp))]
  sep_rw [Entails.of_eq (split32_qpair ((spF + 0x298#64) + 32#64) .full baseKp.privateKey.bytes.toList (by simp))]
  sep_rw [Entails.of_eq (split32_qpair (spF + 0x2d8#64) .full bundle.signedPreKeyPublic.bytes.toList (by simp))]
  sep_rw [Entails.of_eq (split32_qpair ((spF + 0x308#64) + 32#64) .full ourIdSk.bytes.toList (by simp))]
  refine reaches_apply_sub (preKeyBundle_ik_kpk m.Block bundlePtr dqB bundle) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub (rustBoxSlice_1568_lens m.Block (bundlePtr + 0x58#64) dqB hkpk_len) (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨kpkSrcPtr, hkpk_ne, hkpk_bnd⟩; have _ := hkpk_ne; have _ := hkpk_bnd
  have hunf_ik : IdentityKeyAt (bundlePtr + 0x78#64) dqB bundle.identityKey ⊢ ⌜(bundlePtr + 0x78#64).toNat + 32 ≤ 2 ^ 64⌝ ∗
      ptsToU128 (bundlePtr + 0x78#64) dqB (word128OfBytesLE bundle.identityKey.publicKey.bytes.toList 0) ∗
      ptsToU128 ((bundlePtr + 0x78#64) + 16#64) dqB (word128OfBytesLE (bundle.identityKey.publicKey.bytes.toList.drop 16) 0) := by
    dsimp only [IdentityKeyAt, PublicKeyAt]; rw [split32_qpair (bundlePtr + 0x78#64) dqB bundle.identityKey.publicKey.bytes.toList (by simp)]; exact Entails.rfl
  refine reaches_apply_sub hunf_ik (by sep_frame; exact Entails.rfl) ?_; sym_open_inv as ⟨hik_bnd⟩
  let r3' : MachineRegs := { r3 with sp := spF, x2 := bundlePtr + 0x78#64, x8 := spF + 0x298#64, x9 := spF + 0x2d8#64, x10 := spF + 0x308#64, x19 := sretPtr, x22 := spF + 0x80#64, x23 := spF + 0x80#64, x27 := spF + 0x30f#64, x29 := spF + 0x1c90#64, simd := { r3.simd with v0 := word128OfBytesLE ourIk.publicKey.bytes.toList 0, v1 := word128OfBytesLE (ourIk.publicKey.bytes.toList.drop 16) 0 } }
  have hr3 : r3 = r3' := by cases r3 with | mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ simd => cases simd; dsimp only [r3'] at *; subst_vars; rfl
  rw [hr3]; dsimp only [r3', spF, InitiateLocals]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_steps to 0x64c; (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (rust_no_alloc_shim_in_runtime_ctx hpl.runtime hs.runtimeCtx); have hcsS := ‹CalleeSavedPreserved _ _›
  (apply reaches_clean_ctx ctx; (case h => infer_instance)); sym_steps to 0x658
  have hpa_1568 : mallocPhysCost 1568 ≤ pa2 := Nat.le_trans (by decide : mallocPhysCost 1568 ≤ 207872) hpa2
  have hsa_1568 : mallocSlotsCost 1568 ≤ sa2 := Nat.le_trans (by decide : mallocSlotsCost 1568 ≤ 32) hsa2
  have hpure_al : 1 ≤ (1568#64 : BitVec 64).toNat ∧ (1568#64 : BitVec 64).toNat ≤ MAX_MALLOC_REQ ∧
      (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤ 16 ∧ (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤ (1568#64 : BitVec 64).toNat ∧
      mallocPhysCost (1568#64 : BitVec 64).toNat ≤ pa2 ∧ mallocSlotsCost (1568#64 : BitVec 64).toNat ≤ sa2 :=
    ⟨by decide, by decide, by decide, by decide, hpa_1568, hsa_1568⟩
  have _ := hpa_1568; have _ := hsa_1568
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (rust_alloc_in_runtime_ctx m pa2 sa2 hpl.runtime hs.runtimeCtx hm); have hcsA := ‹CalleeSavedPreserved _ _›
  sym_open_inv as ⟨hkpk_cne, _, _, hkpk_cbnd⟩; (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_branch hcz
  · exact False.elim (hkpk_cne (beq_iff_eq.mp hcz))
  · sym_steps to 0x66c; sym_bind_regs rMc
    have hdst_mc : rMc.x0.toNat + (BitVec.ofNat 64 bundle.kyberPreKeyPublicRaw.length).toNat ≤ 2 ^ 64 := by simp [hkpk_len]; omega
    have hsrc_mc : rMc.x1.toNat + (BitVec.ofNat 64 bundle.kyberPreKeyPublicRaw.length).toNat ≤ 2 ^ 64 := by dsimp only [rMc]; simp [hkpk_len]; omega
    have hlen_mc : bundle.kyberPreKeyPublicRaw.length = (BitVec.ofNat 64 bundle.kyberPreKeyPublicRaw.length).toNat := by simp [hkpk_len]
    rw [regs_eq_of_fields rMc { rMc with x2 := BitVec.ofNat 64 bundle.kyberPreKeyPublicRaw.length } (h2 := by dsimp only [rMc]; rw [hkpk_len])]
    (apply reaches_clean_ctx ctx; (case h => infer_instance))
    sym_call (hrm_memcpy_uninit_ok dqB bundle.kyberPreKeyPublicRaw hpl (hsInit_ctx_hrm hctx)); have hcsM := ‹CalleeSavedPreserved _ _›
    sep_rw [Entails.of_eq (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using (split32_qpair (bundlePtr + 0x78#64) dqB bundle.identityKey.publicKey.bytes.toList (by simp)).symm)]
    have hfold_ik_src : ptsTo (bundlePtr + 0x78#64) dqB bundle.identityKey.publicKey.bytes.toList ⊢ IdentityKeyAt (bundlePtr + 0x78#64) dqB bundle.identityKey := by
      dsimp only [IdentityKeyAt, PublicKeyAt]; rw [pure_eq_emp hik_bnd, emp_sepConj]; exact Entails.rfl
    have hfold_ourIk : ptsTo ((rb0.sp - 7408#64) + 0x308#64) .full ourIk.publicKey.bytes.toList ⊢ IdentityKeyAt ((rb0.sp - 7408#64) + 0x308#64) .full ourIk := by
      dsimp only [IdentityKeyAt, PublicKeyAt]; rw [pure_eq_emp h308_pub, emp_sepConj]; exact Entails.rfl
    refine reaches_apply_sub hfold_ik_src (by sep_frame; exact Entails.rfl)
      (reaches_apply_sub hfold_ourIk (by sep_frame; exact Entails.rfl)
        (reaches_apply_sub (sepImp_mp_swap (ptsToU64 (bundlePtr + 0x58#64) dqB kpkSrcPtr ∗ ptsToU64 ((bundlePtr + 0x58#64) + 8#64) dqB 1568#64 ∗ ptsTo kpkSrcPtr dqB bundle.kyberPreKeyPublicRaw) (RustBoxSliceOwn m.Block (bundlePtr + 0x58#64) dqB bundle.kyberPreKeyPublicRaw))
          (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl)
          (reaches_apply_sub (cliAddressOwn_to_protocolAddressOwn m.Block localPtr dqL lName lDev) (by sep_frame; exact Entails.rfl) ?_)))
    sym_open_inv as ⟨lDev32, hlDev32⟩
    refine reaches_apply_sub (cliAddressOwn_to_protocolAddressOwn m.Block remotePtr dqR rName rDev) (by sep_frame; exact Entails.rfl) ?_
    sym_open_inv as ⟨rDev32, hrDev32⟩; (apply reaches_clean_ctx ctx; (case h => infer_instance)); sym_steps to 0x684
    (apply reaches_clean_ctx ctx; (case h => infer_instance))
    sym_call (hproto.identity_key_same_account_ok ((rb0.sp - 7408#64) + 0x308#64) localPtr (bundlePtr + 0x78#64) remotePtr .full dqL dqB dqR ourIk lName lDev32 bundle.identityKey rName rDev32)
    have hcsI := ‹CalleeSavedPreserved _ _›; sym_open_inv as ⟨hsame_x0⟩
    refine reaches_apply_sub (hlDev32 ▸ protocolAddressOwn_to_cliAddressOwn m.Block localPtr dqL lName lDev32) (by sep_frame; exact Entails.rfl)
      (reaches_apply_sub (hrDev32 ▸ protocolAddressOwn_to_cliAddressOwn m.Block remotePtr dqR rName rDev32) (by sep_frame; exact Entails.rfl)
        (reaches_apply_sub (sepImp_mp_swap (RustBoxSliceOwn m.Block (bundlePtr + 0x58#64) dqB bundle.kyberPreKeyPublicRaw ∗ IdentityKeyAt (bundlePtr + 0x78#64) dqB bundle.identityKey) (PreKeyBundleOwn m.Block bundlePtr dqB bundle)) (by sep_frame; exact Entails.rfl)
          (reaches_cleanup_684 (rb0.sp - 7408#64) baseKp bundle.signedPreKeyPublic ourIk ourIdSk (bundlePtr + 0x58#64) h298_64 h298_pub h298_priv (by sep_frame; exact Entails.rfl) ?_)))
    sym_bind_regs rOut
    exact Reaches.mono_pre (by dsimp only [InitiateLocals]; sep_perm)
      (hk rMc.x0 rOut hkpk_cne (by dsimp only [rMc]; omega) rfl hsame_x0 rfl rfl rfl rfl rfl rfl rfl
        (by dsimp only [rOut]; exact simdCsEq_of_cs (simdCsEq_of_cs (simdCsEq_of_cs (simdCsEq_of_cs hsimd hcsS) hcsA) hcsM) hcsI))

private theorem fold_params75c (m : MallocngIface onExit pl) (spF kpkClonePtr : BitVec 64)
    (baseKp : KeyPair) (bundle : PreKeyBundleData) (ourIk : IdentityKey) (ourIdSk : PrivateKey) (selfS : Bool)
    (hf_le : 7408 ≤ spF.toNat + 7408 ∧ spF.toNat + 0x5d8 ≤ 2 ^ 64) (hkpk_ne : kpkClonePtr ≠ 0#64) (hkpk_bnd : kpkClonePtr.toNat + 1568 ≤ 2 ^ 64) :
    (KeyPairAt (spF + 0x298#64) .full baseKp ∗ ptsToUninit (spF + 0x2d8#64) 0x28 ∗ OptPreKeyIdAt (spF + 0x300#64) .full bundle.preKeyId ∗
      ptsToUninit (spF + 0x308#64) 0x40 ∗
      ptsTo (spF + 0x348#64) .full (leBytes128 (word128OfBytesLE ourIk.publicKey.bytes.toList 0) ++ leBytes128 (word128OfBytesLE (ourIk.publicKey.bytes.toList.drop 16) 0)) ∗
      ptsTo (spF + 0x368#64) .full (leBytes128 (word128OfBytesLE ourIdSk.bytes.toList 0) ++ leBytes128 (word128OfBytesLE (ourIdSk.bytes.toList.drop 16) 0)) ∗
      ptsTo (spF + 0x388#64) .full (leBytes128 (word128OfBytesLE baseKp.publicKey.bytes.toList 0) ++ leBytes128 (word128OfBytesLE (baseKp.publicKey.bytes.toList.drop 16) 0)) ∗
      ptsTo (spF + 0x3a8#64) .full (leBytes128 (word128OfBytesLE baseKp.privateKey.bytes.toList 0) ++ leBytes128 (word128OfBytesLE (baseKp.privateKey.bytes.toList.drop 16) 0)) ∗
      ptsTo (spF + 0x3c8#64) .full (leBytes128 (word128OfBytesLE bundle.identityKey.publicKey.bytes.toList 0) ++ leBytes128 (word128OfBytesLE (bundle.identityKey.publicKey.bytes.toList.drop 16) 0)) ∗
      ptsTo (spF + 0x3e8#64) .full (leBytes128 (word128OfBytesLE bundle.signedPreKeyPublic.bytes.toList 0) ++ leBytes128 (word128OfBytesLE (bundle.signedPreKeyPublic.bytes.toList.drop 16) 0)) ∗
      ptsTo (spF + 0x408#64) .full (leBytes128 (word128OfBytesLE bundle.signedPreKeyPublic.bytes.toList 0) ++ leBytes128 (word128OfBytesLE (bundle.signedPreKeyPublic.bytes.toList.drop 16) 0)) ∗
      ptsToU64 (spF + 0x428#64) .full kpkClonePtr ∗ ptsToU64 (spF + 0x430#64) .full 1568#64 ∗
      OptPublicKeyAt (spF + 0x438#64) .full bundle.preKeyPublic ∗ ptsToU8 (spF + 0x459#64) .full (if selfS then 1#8 else 0#8) ∗
      ptsToUninit (spF + 0x45a#64) 0x17e ∗ ptsTo kpkClonePtr .full bundle.kyberPreKeyPublicRaw ∗ m.Block kpkClonePtr 1568) ⊢
    InitiateParams75c m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS := by
  have _ := hf_le
  simp only [← ptsToU128_pair_eq, (split32_qpair _ .full ourIk.publicKey.bytes.toList (by simp)).symm, (split32_qpair _ .full ourIdSk.bytes.toList (by simp)).symm,
    (split32_qpair _ .full baseKp.publicKey.bytes.toList (by simp)).symm, (split32_qpair _ .full baseKp.privateKey.bytes.toList (by simp)).symm,
    (split32_qpair _ .full bundle.identityKey.publicKey.bytes.toList (by simp)).symm, (split32_qpair _ .full bundle.signedPreKeyPublic.bytes.toList (by simp)).symm]
  dsimp only [InitiateParams75c]
  rw [show KeyPairAt (spF + 0x388#64) .full baseKp = (⌜(spF + 0x388#64).toNat + 64 ≤ 2 ^ 64⌝ ∗ PublicKeyAt (spF + 0x388#64) .full baseKp.publicKey ∗ PrivateKeyAt ((spF + 0x388#64) + 32#64) .full baseKp.privateKey) from rfl]
  dsimp only [IdentityKeyPairAt, IdentityKeyAt, PublicKeyAt, PrivateKeyAt]
  rw [pure_eq_emp ⟨hkpk_ne, hkpk_bnd⟩, pure_eq_emp (by bv_omega), pure_eq_emp (by bv_omega), pure_eq_emp (by bv_omega), pure_eq_emp (by bv_omega),
    pure_eq_emp (by bv_omega), pure_eq_emp (by bv_omega), pure_eq_emp (by bv_omega), pure_eq_emp (by bv_omega), pure_eq_emp (by bv_omega)]
  simp only [emp_sepConj, BitVec.add_assoc, BitVec.reduceAdd]; sep_perm

set_option maxHeartbeats 400000 in
private theorem initiate_copy_opk_70c_to_75c {rb0 r : MachineRegs} {rem : Nat} {R : SepProp} {post : BitVec 64 → SepProp}
    (bundlePtr : BitVec 64) {dqB : Dfrac} (optPk : Option PublicKey)
    (hctx : ctx ⊢ CliHandshakeInitLoadedCtx pl) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat)
    (hsp : r.sp = rb0.sp - 7408#64) (hx8 : r.x8 = bundlePtr) (hx27 : r.x27 = (rb0.sp - 7408#64) + 0x30f#64) (hsimd : SimdCsEq rb0 r)
    (hk : ∀ rOut : MachineRegs, rOut.sp = rb0.sp - 7408#64 → rOut.x19 = r.x19 → rOut.x20 = r.x20 → rOut.x21 = r.x21 →
      rOut.x22 = r.x22 → rOut.x23 = r.x23 → rOut.x24 = r.x24 → rOut.x29 = r.x29 → SimdCsEq rb0 rOut →
      Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x75c#64)
        (ctx ∗ regsOwn rOut ∗ StackBelow (rb0.sp - 7408#64) rem ∗ OptPublicKeyAt (bundlePtr + 0x9c#64) dqB optPk ∗ OptPublicKeyAt ((rb0.sp - 7408#64) + 0x438#64) .full optPk ∗ R) post) :
    Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x70c#64)
      (ctx ∗ regsOwn r ∗ StackBelow (rb0.sp - 7408#64) rem ∗ OptPublicKeyAt (bundlePtr + 0x9c#64) dqB optPk ∗
        ptsToU8 ((rb0.sp - 7408#64) + 0x438#64) .full 0#8 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x439#64) 32 ∗ R) post := by
  have hcode := hsInit_ctx_code hctx; have _ := hcode; have _ := hsp0; have _ := hf_le
  rw [regs_eq_of_fields r { r with sp := rb0.sp - 7408#64, x8 := bundlePtr, x27 := (rb0.sp - 7408#64) + 0x30f#64 } (h8 := hx8) (h27 := hx27) (hsp := hsp)]
  cases optPk with
  | none =>
    dsimp only [OptPublicKeyAt]; sym_open_inv as ⟨tail32, hopk_bnd, hl32⟩
    refine reaches_materialize_uninit ((rb0.sp - 7408#64) + 0x439#64) 32 (by sep_frame; exact Entails.rfl) fun dst32 hdst32 => ?_
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; sym_steps to 0x75c; sym_bind_regs rOut
    have hopk_dst : (ptsToU8 ((rb0.sp - 7408#64) + 0x438#64) .full 0#8 ∗ ptsTo ((rb0.sp - 7408#64) + 0x439#64) .full dst32) ⊢ OptPublicKeyAt ((rb0.sp - 7408#64) + 0x438#64) .full none := by
      dsimp only [OptPublicKeyAt]; refine Entails.trans ?_ (sepExists_intro _ dst32)
      rw [pure_eq_emp ⟨by bv_omega, hdst32⟩, emp_sepConj, show ((rb0.sp - 7408#64) + 0x438#64) + 1#64 = (rb0.sp - 7408#64) + 0x439#64 by bv_omega]; exact Entails.rfl
    have hopk_src : (ptsToU8 (bundlePtr + 0x9c#64) dqB 0#8 ∗ ptsTo (bundlePtr + 0x9d#64) dqB tail32) ⊢ OptPublicKeyAt (bundlePtr + 0x9c#64) dqB none := by
      dsimp only [OptPublicKeyAt]; refine Entails.trans ?_ (sepExists_intro _ tail32); rw [pure_eq_emp ⟨hopk_bnd, hl32⟩, emp_sepConj]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
    refine reaches_apply_sub hopk_dst (by sep_frame; exact Entails.rfl) (reaches_apply_sub hopk_src (by sep_frame; exact Entails.rfl) ?_)
    exact Reaches.mono_pre (by sep_perm) (hk rOut rfl rfl rfl rfl rfl rfl rfl rfl (simdCsEq_v8_15 hsimd))
  | some opkPk =>
    dsimp only [OptPublicKeyAt, PublicKeyAt]; sym_open_inv as ⟨hopk_bnd, hopk_pk_bnd⟩
    sep_rw [Entails.of_eq (split_ptsTo_32_opk ((bundlePtr + 0x9c#64) + 1#64) dqB (bs := opkPk.bytes.toList) (by simp))]
    have h439_sp := uninit_seg ((rb0.sp - 7408#64) + 0x439#64) [4, 2, 1, 8, 16, 1] (N := 32)
    dsimp only [UninitSegments] at h439_sp; simp only [BitVec.add_assoc, BitVec.reduceAdd] at h439_sp
    sep_rw [Entails.of_eq h439_sp]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sym_steps to 0x75c; sym_bind_regs rOut
    have hopk_dst : (ptsToU8 ((rb0.sp - 7408#64) + 0x438#64) .full 1#8 ∗ ptsToU32 ((rb0.sp - 7408#64) + 0x439#64) .full (word32OfBytesLE opkPk.bytes.toList 0) ∗
        ptsToU16 ((rb0.sp - 7408#64) + 0x43d#64) .full (word16OfBytesLE (opkPk.bytes.toList.drop 4) 0) ∗ ptsToU8 ((rb0.sp - 7408#64) + 0x43f#64) .full (opkPk.bytes.toList.getD 6 0#8) ∗
        ptsToU64 ((rb0.sp - 7408#64) + 0x440#64) .full (word64OfBytesLE (opkPk.bytes.toList.drop 7) 0) ∗ ptsToU128 ((rb0.sp - 7408#64) + 0x448#64) .full (word128OfBytesLE (opkPk.bytes.toList.drop 15) 0) ∗
        ptsToU8 ((rb0.sp - 7408#64) + 0x458#64) .full (opkPk.bytes.toList.getD 31 0#8)) ⊢ OptPublicKeyAt ((rb0.sp - 7408#64) + 0x438#64) .full (some opkPk) := by
      simpa only [show ((rb0.sp - 7408#64) + 0x439#64) - 1#64 = (rb0.sp - 7408#64) + 0x438#64 by bv_omega, BitVec.add_assoc, BitVec.reduceAdd] using join_ptsTo_32_opk ((rb0.sp - 7408#64) + 0x439#64) opkPk (by bv_omega)
    have hopk_src : (ptsToU8 (bundlePtr + 0x9c#64) dqB 1#8 ∗ ptsToU32 (bundlePtr + 0x9d#64) dqB (word32OfBytesLE opkPk.bytes.toList 0) ∗
        ptsToU16 (bundlePtr + 0xa1#64) dqB (word16OfBytesLE (opkPk.bytes.toList.drop 4) 0) ∗ ptsToU8 (bundlePtr + 0xa3#64) dqB (opkPk.bytes.toList.getD 6 0#8) ∗
        ptsToU64 (bundlePtr + 0xa4#64) dqB (word64OfBytesLE (opkPk.bytes.toList.drop 7) 0) ∗ ptsToU128 (bundlePtr + 0xac#64) dqB (word128OfBytesLE (opkPk.bytes.toList.drop 15) 0) ∗
        ptsToU8 (bundlePtr + 0xbc#64) dqB (opkPk.bytes.toList.getD 31 0#8)) ⊢ OptPublicKeyAt (bundlePtr + 0x9c#64) dqB (some opkPk) := by
      dsimp only [OptPublicKeyAt, PublicKeyAt]; rw [pure_eq_emp hopk_bnd, emp_sepConj, pure_eq_emp hopk_pk_bnd, emp_sepConj, split_ptsTo_32_opk ((bundlePtr + 0x9c#64) + 1#64) dqB (bs := opkPk.bytes.toList) (by simp)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
    refine reaches_apply_sub hopk_dst (by sep_frame; exact Entails.rfl) (reaches_apply_sub hopk_src (by sep_frame; exact Entails.rfl) ?_)
    exact Reaches.mono_pre (by sep_perm) (hk rOut rfl rfl rfl rfl rfl rfl rfl rfl (simdCsEq_v8_15 hsimd))

set_option maxHeartbeats 400000 in
private theorem initiate_stage_params_688_to_75c {rb0 r4 : MachineRegs} {rem : Nat} {post : BitVec 64 → SepProp}
    (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr kpkClonePtr : BitVec 64) {dqB : Dfrac}
    (baseKp : KeyPair) (bundle : PreKeyBundleData) (ourIk : IdentityKey) (ourIdSk : PrivateKey) (selfS : Bool) {Keep : SepProp}
    (hctx : ctx ⊢ CliHandshakeInitLoadedCtx pl) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat)
    (hkpk_ne : kpkClonePtr ≠ 0#64) (hkpk_bnd : kpkClonePtr.toNat + 1568 ≤ 2 ^ 64)
    (hsp : r4.sp = rb0.sp - 7408#64) (hx0 : r4.x0 = (if selfS then 1#64 else 0#64)) (hx19 : r4.x19 = sretPtr)
    (hx22 : r4.x22 = (rb0.sp - 7408#64) + 0x80#64) (hx23 : r4.x23 = (rb0.sp - 7408#64) + 0x80#64) (hx25 : r4.x25 = 1568#64)
    (hx26 : r4.x26 = kpkClonePtr) (hx27 : r4.x27 = (rb0.sp - 7408#64) + 0x30f#64) (hx29 : r4.x29 = (rb0.sp - 7408#64) + 0x1c90#64) (hsimd : SimdCsEq rb0 r4)
    (hk : ∀ (r5 : MachineRegs), let spF := rb0.sp - 7408#64
      r5.sp = spF → r5.x19 = sretPtr → r5.x20 = spF + 0x348#64 → r5.x21 = spF + 0x388#64 → r5.x22 = spF + 0x408#64 → r5.x23 = spF + 0x80#64 → r5.x24 = spF + 0x3e8#64 → r5.x29 = spF + 0x1c90#64 → SimdCsEq rb0 r5 →
      Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x75c#64)
        (ctx ∗ regsOwn r5 ∗ StackBelow spF rem ∗ ptsToUninit spF 0x78 ∗ ptsToU64 (spF + 0x78#64) .full (spF + 0x3c8#64) ∗
          InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗ InitiateParams75c m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗
          ptsToUninit (spF + 0x5f0#64) 0x16a0 ∗ PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗ Keep) post) :
    let spF := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x688#64)
      (ctx ∗ regsOwn r4 ∗ StackBelow spF rem ∗ ptsToUninit spF 0x80 ∗ InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
        KeyPairAt (spF + 0x298#64) .full baseKp ∗ ptsToUninit (spF + 0x2d8#64) 0x28 ∗ OptPreKeyIdAt (spF + 0x300#64) .full bundle.preKeyId ∗
        ptsToUninit (spF + 0x308#64) 0x2d0 ∗ ptsToUninit (spF + 0x5f0#64) 0x180 ∗
        ptsToU128 (spF + 0x770#64) .full (word128OfBytesLE bundle.signedPreKeyPublic.bytes.toList 0) ∗
        ptsToU128 (spF + 0x780#64) .full (word128OfBytesLE (bundle.signedPreKeyPublic.bytes.toList.drop 16) 0) ∗ ptsToUninit (spF + 0x790#64) 0x190 ∗
        ptsToU128 (spF + 0x920#64) .full (word128OfBytesLE bundle.identityKey.publicKey.bytes.toList 0) ∗
        ptsToU128 (spF + 0x930#64) .full (word128OfBytesLE (bundle.identityKey.publicKey.bytes.toList.drop 16) 0) ∗ ptsToUninit (spF + 0x940#64) 0x80 ∗
        ptsToU128 (spF + 0x9c0#64) .full (word128OfBytesLE bundle.signedPreKeyPublic.bytes.toList 0) ∗
        ptsToU128 (spF + 0x9d0#64) .full (word128OfBytesLE (bundle.signedPreKeyPublic.bytes.toList.drop 16) 0) ∗ ptsToUninit (spF + 0x9e0#64) 0x600 ∗
        ptsToU128 (spF + 0xfe0#64) .full (word128OfBytesLE ourIk.publicKey.bytes.toList 0) ∗
        ptsToU128 (spF + 0xff0#64) .full (word128OfBytesLE (ourIk.publicKey.bytes.toList.drop 16) 0) ∗
        ptsToU128 (spF + 0x1000#64) .full (word128OfBytesLE ourIdSk.bytes.toList 0) ∗
        ptsToU128 (spF + 0x1010#64) .full (word128OfBytesLE (ourIdSk.bytes.toList.drop 16) 0) ∗ ptsToUninit (spF + 0x1020#64) 0x5e0 ∗
        ptsToU128 (spF + 0x1600#64) .full (word128OfBytesLE baseKp.publicKey.bytes.toList 0) ∗
        ptsToU128 (spF + 0x1610#64) .full (word128OfBytesLE (baseKp.publicKey.bytes.toList.drop 16) 0) ∗
        ptsToU128 (spF + 0x1620#64) .full (word128OfBytesLE baseKp.privateKey.bytes.toList 0) ∗
        ptsToU128 (spF + 0x1630#64) .full (word128OfBytesLE (baseKp.privateKey.bytes.toList.drop 16) 0) ∗ ptsToUninit (spF + 0x1640#64) 0x650 ∗
        ptsTo kpkClonePtr .full bundle.kyberPreKeyPublicRaw ∗ m.Block kpkClonePtr 1568 ∗ PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗ Keep) post := by
  have hcode := hsInit_ctx_code hctx; have _ := hcode; intro spF
  have hsp0_split : ptsToUninit spF 0x80 = (ptsToUninit spF 0x78 ∗ ptsToUninit (spF + 0x78#64) 8) := ptsToUninit_add (addr := spF) (m := 0x78) (n := 8) (by decide)
  have h308_sp := uninit_seg (spF + 0x308#64) [0x40, 32, 32, 32, 32, 32, 32, 32, 8, 8, 1, 32, 1, 0x17e] (N := 0x2d0)
  dsimp only [UninitSegments] at h308_sp; simp only [BitVec.add_assoc, BitVec.reduceAdd] at h308_sp
  sep_rw [Entails.of_eq hsp0_split]; sep_rw [Entails.of_eq h308_sp]
  refine reaches_apply_sub (preKeyBundle_opk m.Block bundlePtr dqB bundle) (by sep_frame; exact Entails.rfl) ?_
  rw [regs_eq_of_fields r4 { r4 with sp := spF, x0 := if selfS then 1#64 else 0#64, x19 := sretPtr, x22 := spF + 0x80#64, x23 := spF + 0x80#64, x25 := 1568#64, x26 := kpkClonePtr, x27 := spF + 0x30f#64, x29 := spF + 0x1c90#64 }
    (h0 := hx0) (h19 := hx19) (h22 := hx22) (h23 := hx23) (h25 := hx25) (h26 := hx26) (h27 := hx27) (h29 := hx29) (hsp := hsp)]
  dsimp only [spF, InitiateLocals]; sym_steps to 0x70c
  rw [show BitVec.truncate 8 (if selfS then 1#64 else 0#64 : BitVec 64) = if selfS then 1#8 else 0#8 by cases selfS <;> rfl]; sym_bind_regs rMid
  refine reaches_reset_5f0_16a0 (rb0.sp - 7408#64) (by sep_frame; exact Entails.rfl)
    (Reaches.mono_pre (by sep_frame; exact Entails.rfl)
      (initiate_copy_opk_70c_to_75c (rb0 := rb0) (r := rMid) (rem := rem) (R := _) bundlePtr bundle.preKeyPublic hctx hsp0 hf_le rfl rfl rfl (simdCsEq_v8_15 hsimd)
        fun rOut hspO h19O h20O h21O h22O h23O h24O h29O hsimdO =>
          reaches_apply_sub (sepImp_mp_swap (OptPublicKeyAt (bundlePtr + 0x9c#64) dqB bundle.preKeyPublic) (PreKeyBundleOwn m.Block bundlePtr dqB bundle)) (by sep_frame; exact Entails.rfl)
            (reaches_apply_sub (fold_params75c m (rb0.sp - 7408#64) kpkClonePtr baseKp bundle ourIk ourIdSk selfS ⟨by omega, by bv_omega⟩ hkpk_ne hkpk_bnd) (by sep_frame; exact Entails.rfl)
              (Reaches.mono_pre (by dsimp only [InitiateLocals]; sep_perm) (hk rOut hspO h19O h20O h21O h22O h23O h24O h29O hsimdO)))))

end Cleanups

/-! ## 4. Combined Step 1 (`+0x03b4..+0x075c`) -/

/-- Combined Step 1 (`+0x03b4..+0x075c`): generates `baseKp`, polls `get_identity_key_pair`, clones
`bundle.kyberPreKeyPublicRaw`, computes `selfSession`, and stages `InitiateParams75c`. -/
theorem initiate_step_3b4_to_75c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortP abortPre Keep Out : SepProp} {rb0 r1 : MachineRegs} {rem pa1 sa1 : Nat}
    (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr nextPtr : BitVec 64)
    {dqR dqL dqB dqOwn dqFs dqTape : Dfrac} {entries : FsPath → Option FsEntry}
    {rName lName : List (BitVec 8)} {rDev lDev : BitVec 8} {chIdOwn : DirChanges}
    (bundle : PreKeyBundleData) (tape0 : List (BitVec 8)) (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHandshakeInitLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hproto : CliExtProtocol onExit pl ctx m F K pops abortP) (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat)
    (hrem : 1200 + m.mallocStackNeed + m.freeStackNeed + pops.callStack + sops.pollStack ≤ rem)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hkpk_len : bundle.kyberPreKeyPublicRaw.length = 1568) (hv_idkp : DirValidRead entries [] chIdOwn idKeyPairFileBytes)
    (hpa1 : 340480 + sops.keyPollPhys ≤ pa1) (hsa1 : 64 + sops.keyPollSlots ≤ sa1)
    (hsp : r1.sp = rb0.sp - 7408#64) (hx0 : r1.x0 = (rb0.sp - 7408#64) + 0x1600#64) (hx1 : r1.x1 = 32#64)
    (hx19 : r1.x19 = sretPtr) (hx21 : r1.x21 = (rb0.sp - 7408#64) + 0x298#64)
    (hx23 : r1.x23 = (rb0.sp - 7408#64) + 0x80#64) (hx29 : r1.x29 = (rb0.sp - 7408#64) + 0x1c90#64) (hsimd : SimdCsEq rb0 r1)
    (herr : evalGetIdentityKeyPair entries chIdOwn = none → ∀ pa' sa' np' tp',
      pa1 - (340480 + sops.keyPollPhys) ≤ pa' → sa1 - (64 + sops.keyPollSlots) ≤ sa' →
      PollReadyUnitResultOwn m.Block sretPtr false ∗ CliAddressOwn m.Block remotePtr dqR rName rDev ∗
        CliAddressOwn m.Block localPtr dqL lName lDev ∗ DirOwn m.Block idPtr 1#64 0 dqOwn chIdOwn ∗
        PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗ CoinsState pl dqTape np' tp' ∗ openatCap ∗ fsEntries dqFs entries ∗
        m.Heap pa' sa' ∗ Keep ⊢ Out)
    (hok : ∀ (ourIk : IdentityKey) (ourIdSk : PrivateKey) (kpkClonePtr : BitVec 64) pa2 sa2 (r5 : MachineRegs),
      let spF := rb0.sp - 7408#64
      let baseKp := initKeyPairFromRaw32 (coinsDraw tape0 32).1 (coinsDraw_fst_length tape0 32)
      let np1 := nextPtr + BitVec.ofNat 64 (min tape0.length 32); let tape1 := tape0.drop 32
      let selfS := isSameAccountBool ourIk lName bundle.identityKey rName
      evalGetIdentityKeyPair entries chIdOwn = some (ourIk, ourIdSk) →
      pa1 - (340480 + sops.keyPollPhys) ≤ pa2 → sa1 - (64 + sops.keyPollSlots) ≤ sa2 →
      r5.sp = spF → r5.x19 = sretPtr → r5.x20 = spF + 0x348#64 → r5.x21 = spF + 0x388#64 →
      r5.x22 = spF + 0x408#64 → r5.x23 = spF + 0x80#64 → r5.x24 = spF + 0x3e8#64 → r5.x29 = spF + 0x1c90#64 → SimdCsEq rb0 r5 →
      Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x75c#64)
        (ctx ∗ regsOwn r5 ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 48 ∗ ptsToUninit spF 0x78 ∗
          ptsToU64 (spF + 0x78#64) .full (spF + 0x3c8#64) ∗ InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
          SessionRecordRawOwn m.Block (spF + 0x128#64) .full prev curr ∗
          InitiateParams75c m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗
          InitiateWakerSlots pl spF ∗ ptsToUninit (spF + 0x5f0#64) 0x16a0 ∗ SavedRegs96 (spF + 0x1c90#64) rb0 ∗
          CliAddressOwn m.Block remotePtr dqR rName rDev ∗ CliAddressOwn m.Block localPtr dqL lName lDev ∗
          DirOwn m.Block idPtr 1#64 0 dqOwn chIdOwn ∗ PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗
          CoinsState pl dqTape np1 tape1 ∗ openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa2 sa2 ∗ Keep)
        (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 7408) ∗ Out)) :
    let spF := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x3b4#64)
      (ctx ∗ regsOwn r1 ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 48 ∗ ptsToUninit spF 0x80 ∗
        InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
        SessionRecordRawOwn m.Block (spF + 0x128#64) .full prev curr ∗
        ptsToUninit (spF + 0x298#64) 0x340 ∗ InitiateWakerSlots pl spF ∗ ptsToUninit (spF + 0x5f0#64) 0x16a0 ∗ SavedRegs96 (spF + 0x1c90#64) rb0 ∗
        CliAddressOwn m.Block remotePtr dqR rName rDev ∗ CliAddressOwn m.Block localPtr dqL lName lDev ∗
        DirOwn m.Block idPtr 1#64 0 dqOwn chIdOwn ∗ PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗
        CoinsState pl dqTape nextPtr tape0 ∗ openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa1 sa1 ∗ Keep)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 7408) ∗ Out) := by
  intro spF
  refine Reaches.mono_pre (by dsimp only [spF]; sep_perm)
    (initiate_base_kp_3b4_to_43c (rb0 := rb0) (r1 := r1) (rem := rem) (dqB := dqB) (dqTape := dqTape)
      (Keep := ptsToUninit sretPtr 48 ∗ ptsToUninit spF 0x80 ∗ SessionRecordRawOwn m.Block (spF + 0x128#64) .full prev curr ∗
        InitiateWakerSlots pl spF ∗ SavedRegs96 (spF + 0x1c90#64) rb0 ∗ CliAddressOwn m.Block remotePtr dqR rName rDev ∗
        CliAddressOwn m.Block localPtr dqL lName lDev ∗ DirOwn m.Block idPtr 1#64 0 dqOwn chIdOwn ∗ openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa1 sa1 ∗ Keep)
      sretPtr remotePtr localPtr sessPtr idPtr bundlePtr nextPtr bundle tape0 hpl hctx hproto hsp0 hf_le (by omega) hsp hx0 hx1 hx19 hx21 hx23 hx29 hsimd
      fun r2 h2_sp h2_0 h2_8 h2_19 h2_20 h2_21 _ h2_29 h2_simd => ?_)
  refine Reaches.mono_pre (by dsimp only [spF]; sep_perm)
    (initiate_poll_id_kp_43c_to_5e8 (rb0 := rb0) (r2 := r2) (rem := rem) (pa1 := pa1) (sa1 := sa1)
      (dqOwn := dqOwn) (dqFs := dqFs) (entries := entries) (chIdOwn := chIdOwn)
      (Keep := CliAddressOwn m.Block remotePtr dqR rName rDev ∗ CliAddressOwn m.Block localPtr dqL lName lDev ∗
        PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗ CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (min tape0.length 32)) (tape0.drop 32) ∗ Keep)
      sretPtr remotePtr localPtr sessPtr idPtr bundlePtr (initKeyPairFromRaw32 (coinsDraw tape0 32).1 (coinsDraw_fst_length tape0 32)) bundle prev curr
      hpl hctx hm hs hsp0 hf_le (by omega) hsret_al hsret_48 hv_idkp (by omega) (by omega) h2_sp h2_0 h2_8 h2_19 h2_20 h2_21 h2_29 h2_simd
      (fun hn pa' sa' hpa' hsa' => Entails.trans (by sep_perm) (herr hn pa' sa' (nextPtr + BitVec.ofNat 64 (min tape0.length 32)) (tape0.drop 32) (by omega) (by omega)))
      fun ourIk ourIdSk pa2 sa2 r3 hidkp hpa2 hsa2 h3_sp h3_2 h3_8 h3_9 h3_10 h3_19 h3_22 h3_23 h3_27 h3_29 hv0 hv1 h3_simd => ?_)
  refine Reaches.mono_pre (by dsimp only [spF]; sep_perm)
    (initiate_clone_same_5e8_to_688 (rb0 := rb0) (r3 := r3) (rem := rem) (pa2 := pa2) (sa2 := sa2)
      (dqR := dqR) (dqL := dqL) (dqB := dqB) (rName := rName) (lName := lName) (rDev := rDev) (lDev := lDev)
      (Keep := ptsToUninit sretPtr 48 ∗ ptsToUninit spF 0x80 ∗ SessionRecordRawOwn m.Block (spF + 0x128#64) .full prev curr ∗
        InitiateWakerSlots pl spF ∗ SavedRegs96 (spF + 0x1c90#64) rb0 ∗ DirOwn m.Block idPtr 1#64 0 dqOwn chIdOwn ∗
        CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (min tape0.length 32)) (tape0.drop 32) ∗ openatCap ∗ fsEntries dqFs entries ∗ Keep)
      sretPtr remotePtr localPtr sessPtr idPtr bundlePtr (initKeyPairFromRaw32 (coinsDraw tape0 32).1 (coinsDraw_fst_length tape0 32)) bundle ourIk ourIdSk
      hpl hctx hm hproto hs hsp0 hf_le (by omega) hkpk_len (by omega) (by omega) h3_sp h3_2 h3_8 h3_9 h3_10 h3_19 h3_22 h3_23 h3_27 h3_29 hv0 hv1 h3_simd
      fun kpkClonePtr r4 hk_ne hk_bnd h4_sp h4_0 h4_19 h4_22 h4_23 h4_25 h4_26 h4_27 h4_29 h4_simd => ?_)
  exact Reaches.mono_pre (by dsimp only [spF]; sep_perm)
    (initiate_stage_params_688_to_75c (m := m) (rb0 := rb0) (r4 := r4) (rem := rem) (dqB := dqB)
      (Keep := ptsToUninit sretPtr 48 ∗ SessionRecordRawOwn m.Block (spF + 0x128#64) .full prev curr ∗ InitiateWakerSlots pl spF ∗
        SavedRegs96 (spF + 0x1c90#64) rb0 ∗ CliAddressOwn m.Block remotePtr dqR rName rDev ∗ CliAddressOwn m.Block localPtr dqL lName lDev ∗
        DirOwn m.Block idPtr 1#64 0 dqOwn chIdOwn ∗ CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (min tape0.length 32)) (tape0.drop 32) ∗
        openatCap ∗ fsEntries dqFs entries ∗ m.Heap (pa2 - mallocPhysCost 1568) (sa2 - mallocSlotsCost 1568) ∗ Keep)
      sretPtr remotePtr localPtr sessPtr idPtr bundlePtr kpkClonePtr (initKeyPairFromRaw32 (coinsDraw tape0 32).1 (coinsDraw_fst_length tape0 32)) bundle ourIk ourIdSk
      (isSameAccountBool ourIk lName bundle.identityKey rName) hctx hsp0 hf_le hk_ne hk_bnd h4_sp h4_0 h4_19 h4_22 h4_23 h4_25 h4_26 h4_27 h4_29 h4_simd
      fun r5 h5_sp h5_19 h5_20 h5_21 h5_22 h5_23 h5_24 h5_29 h5_simd =>
        Reaches.mono_pre (by dsimp only [spF]; sep_perm)
          (hok ourIk ourIdSk kpkClonePtr (pa2 - mallocPhysCost 1568) (sa2 - mallocSlotsCost 1568) r5 hidkp
            (by (have : mallocPhysCost 1568 ≤ 207872 := by decide); omega) (by (have : mallocSlotsCost 1568 ≤ 32 := by decide); omega)
            h5_sp h5_19 h5_20 h5_21 h5_22 h5_23 h5_24 h5_29 h5_simd))

end LibsignalBinary.Proofs.Cli.HandshakeInitiate2b
