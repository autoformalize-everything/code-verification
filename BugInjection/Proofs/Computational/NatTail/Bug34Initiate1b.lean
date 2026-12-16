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
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Top -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.Coins -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsTypes -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HrmSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeInitiate0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeInitiate2b -- proof-setup: allow-public-import
public import BugInjection.Proofs.Computational.NatTail.Bug34Initiate1a -- proof-setup: allow-public-import
import VerifiedLibraries.RustStd
import VerifiedLibraries.MuslRust
import LibsignalBinary.Proofs.Common.AtomSepHoareBase
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol1
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol3
import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs
import LibsignalBinary.Proofs.Cli.HandshakeInitiate1
import LibsignalBinary.Proofs.Cli.HandshakeInitiate2b2
import LibsignalBinary.Proofs.Cli.RatchetClone0
import LibsignalBinary.Proofs.Cli.RatchetDrop1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt2
import LibsignalBinary.Proofs.Cli.RatchetEncrypt3
import BugInjection.Proofs.Computational.NatTail.InitiateHelpers

/-!
# `Natural/Bug34` Mutated `initiate` Part 1b (`0x3b4..0xb60`) (`NatTail.Bug34Initiate1b`)

Proves `bug34_step1_3b4_to_754` (`baseKp` keygen, `get_identity_key_pair`, `kpkClone`,
`is_same_account`, `InitiateParams75c` staging) and `bug34_step2_754_to_b60` (`secBuf`
alloc and `dh1..dh3` with `opk = none`) for `natural-34-initiator-session-ratchet-key-as-base-key`.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048

public section

namespace BugInjection.Proofs.Computational.NatTail.Bug34Initiate1b

open Arm64
open Arm64.Process (ProcessOutcome)
open LibsignalBinary.Proofs.Runtime.Defs (openatCap)
open AtomSep (
  SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved AbiCallOk
  StackBelow Reaches
  emp regsOwn ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToU128 ptsToUninit fdCredit fsEntries
  emp_sepConj sepConj_emp sepConj_comm sepConj_assoc sepConj_mono sepConj_mono_left
  sepConj_mono_right sepExists sepExists_intro sepExists_elim pure_sepConj_intro_left
  pure_sepConj_elim_left ptsTo_append ptsToUninit_add
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Common (clampScalarBytes)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30)
open VerifiedLibraries.RustStd (
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
)
open CryptoGames.RFC7748 (x25519Ref)
open CryptoGames.LibsignalSession (
  ShaCompress PublicKey PrivateKey KeyPair IdentityKey
)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open LibsignalBinary.Proofs.Common.AtomSepHoareBase (UninitSegments)
open LibsignalBinary.Proofs.Runtime.AllocShims (
  rust_no_alloc_shim_in_runtime_ctx rust_alloc_in_runtime_ctx
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  RustBoxSliceOwn PublicKeyAt PrivateKeyAt KeyPairAt IdentityKeyAt IdentityKeyPairAt
)
open LibsignalBinary.Proofs.Cli.Coins (CoinsState coinsDraw coinsDraw_fst_length)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (
  CliAddressOwn OptPreKeyIdAt OptPublicKeyAt PreKeyBundleData PreKeyBundleOwn DirOwn
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 (
  isSameAccountBool
  privateKeyDerivePubBytesSpec_frameX16 privateKeyDerivePubBytesSpec_frameX30
  identityKeyIsSameAccountSpec_frameX16 identityKeyIsSameAccountSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol3 (
  x25519Drop32CallSpec_frameX16 x25519Drop32CallSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps CliExtProtocol)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (
  identityStoreVtAtom getIdentityKeyPairFutVtAtom DynFutureVtableLoaded noopRetSpec
  cliAddressOwn_to_protocolAddressOwn protocolAddressOwn_to_cliAddressOwn
  DirValidRead idKeyPairFileBytes evalGetIdentityKeyPair PollReadyIdentityKeyPairResultOwn
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs (
  boxed16SelfTraitSpec getIdentityKeyPairSpec getIdentityKeyPairPollSpec
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliStoresSpqrOps CliExtStoresSpqr)
open LibsignalBinary.Proofs.Cli.HrmSpecs (DirChanges)
open LibsignalBinary.Proofs.Cli.RatchetClone0 (SimdCsEq simdCsEq_v8_15 pure_eq_emp)
open LibsignalBinary.Proofs.Cli.RatchetDrop1 (
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  dealloc_no_refund_in_rt_ctx reaches_merge_uninit
)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (reaches_materialize_uninit reaches_blr_call)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt2 (
  reaches_forget_ptsTo_len reaches_forget_u64 reaches_forget_u8
)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt3 (
  readSlice_zero_leBytes128_pair word128OfBytesLE_leBytes128_pair_0
  word128OfBytesLE_leBytes128_pair_16 ptsToU128_pair_eq reaches_apply_sub
)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate0 (
  initKeyPairFromRaw32 coinsFillUninitDropSpec_frameX16 coinsFillUninitDropSpec_frameX30
  reaches_forget_boxed16Self InitiateLocals
)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate1 (
  regs_eq_of_fields simdCsEq_of_cs reaches_pers_extract reaches_clean_ctx
  sepImp_mp_swap publicKeyAt_as_wwq split_ptsTo_48_6x64
)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate2b (clampScalarBytes_split32 InitiateParams75c)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate2b2 (reaches_mono_pre')
open BugInjection.Proofs.Computational.NatTail.InitiateHelpers (
  memcpy_uninit_ctx_ok coins_fill_uninit_drop_ctx_ok vt_slot_get_id_kp_ok
  uninit_seg obtain_bytes7 split32_qpair ptsTo_append_len
  fold_initKeyPairFromRaw32 optPreKeyIdAt_reloc_u64 preKeyBundle_spk_preKeyId
  preKeyBundle_ik_kpk preKeyBundle_opk rustBoxSlice_1568_lens repack_48_32_16
  split_idKp_poll_some curveAgr_ok_open reaches_forget_1600 reaches_forget_privKey
  params75c_dh_lens
)
open BugInjection.Proofs.Computational.NatTail.Bug34Initiate1a (
  bug34InitiateAtom Bug34InitPlacement Bug34InitCtx
)

attribute [local simp]
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
  coinsFillUninitDropSpec_frameX16 coinsFillUninitDropSpec_frameX30
  privateKeyDerivePubBytesSpec_frameX16 privateKeyDerivePubBytesSpec_frameX30
  identityKeyIsSameAccountSpec_frameX16 identityKeyIsSameAccountSpec_frameX30
  x25519Drop32CallSpec_frameX16 x25519Drop32CallSpec_frameX30
  readSlice_zero_leBytes128_pair word128OfBytesLE_leBytes128_pair_0
  word128OfBytesLE_leBytes128_pair_16

@[local simp] private theorem readSlice_leBytes64_pair (a b : BitVec 64) :
    AtomSep.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16 = leBytes64 a ++ leBytes64 b := rfl
@[local simp] private theorem word64_leBytes64_pair_0 (a b : BitVec 64) :
    word64OfBytesLE (leBytes64 a ++ leBytes64 b) 0 = a := by simp
@[local simp] private theorem word64_leBytes64_pair_8 (a b : BitVec 64) :
    word64OfBytesLE (leBytes64 a ++ leBytes64 b) 8 = b := by simp
@[local simp] private theorem readSlice_leBytes64_pair_8 (a b : BitVec 64) :
    AtomSep.Pure.readSlice (leBytes64 a ++ leBytes64 b) 8 8 = leBytes64 b := rfl
@[local simp] private theorem readSlice_7_0_4 (b0 b1 b2 b3 b4 b5 b6 : BitVec 8) :
    AtomSep.Pure.readSlice [b0, b1, b2, b3, b4, b5, b6] 0 4 = [b0, b1, b2, b3] := rfl
@[local simp] private theorem writeSlice_7_0 (u0 u1 u2 u3 u4 u5 u6 b0 b1 b2 b3 : BitVec 8) :
    AtomSep.Pure.writeSlice [u0, u1, u2, u3, u4, u5, u6] 0 [b0, b1, b2, b3] =
      [b0, b1, b2, b3, u4, u5, u6] := rfl
@[local simp] private theorem writeSlice_7_3 (u0 u1 u2 u3 u4 u5 u6 b0 b1 b2 b3 : BitVec 8) :
    AtomSep.Pure.writeSlice [u0, u1, u2, u3, u4, u5, u6] 3 [b0, b1, b2, b3] =
      [u0, u1, u2, b0, b1, b2, b3] := rfl
@[local simp] private theorem leBytes32_word32_4 (x0 x1 x2 x3 : BitVec 8) :
    leBytes32 (word32OfBytesLE [x0, x1, x2, x3] 0) = [x0, x1, x2, x3] :=
  AtomSep.Pure.leBytes32_word32OfBytesLE (xs := [x0, x1, x2, x3]) (off := 0) (by simp)
@[local simp] private theorem truncate8_zeroExtend64 (b : BitVec 8) :
    BitVec.truncate 8 (BitVec.zeroExtend 64 b) = b := by bv_omega

/-! ## 1. Local Stack Splitters & `drop` Helper (`0x560`) -/

private theorem drop_min_length_eq {α : Type*} (xs : List α) (n : Nat) :
    xs.drop (min xs.length n) = xs.drop n := by
  by_cases h : xs.length ≤ n
  · rw [Nat.min_eq_left h, List.drop_of_length_le (Nat.le_refl _), List.drop_of_length_le h]
  · rw [Nat.min_eq_right (Nat.le_of_not_ge h)]

private theorem bug34_opt_drop_560 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx P Frame : SepProp} [SepPersistent ctx] {rb : MachineRegs} {dropFn : BitVec 64}
    {rem : Nat} {post : BitVec 64 → SepProp}
    (hctx : Bug34InitCtx pl ctx) (hdrop : AbiCallOk onExit dropFn ctx noopRetSpec)
    (hsp : rb.sp.toNat % 16 = 0) (hx8 : rb.x8 = dropFn)
    (hpre : P ⊢ ctx ∗ regsOwn rb ∗ StackBelow rb.sp rem ∗ Frame)
    (hcont : ∀ rb', CalleeSavedPreserved rb rb' →
      Reaches onExit (pl.atomAddr bug34InitiateAtom.id + 0x56c#64)
        (ctx ∗ regsOwn rb' ∗ StackBelow rb.sp rem ∗ Frame) post) :
    Reaches onExit (pl.atomAddr bug34InitiateAtom.id + 0x560#64) P post := by
  have _ := hctx.initiate
  refine Reaches.mono_pre hpre ?_
  rw [regs_eq_of_fields rb { rb with x8 := dropFn } (h8 := hx8)]
  sym_branch hdz
  · sym_bind_regs r0
    exact hcont r0
      { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl, x23_eq := rfl, x24_eq := rfl,
        x25_eq := rfl, x26_eq := rfl, x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
        d8_eq := rfl, d9_eq := rfl, d10_eq := rfl, d11_eq := rfl, d12_eq := rfl, d13_eq := rfl,
        d14_eq := rfl, d15_eq := rfl }
  · sym_steps; sym_step; sym_bind_regs rC
    have hcs0 : CalleeSavedPreserved rb rC :=
      { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl, x23_eq := rfl, x24_eq := rfl,
        x25_eq := rfl, x26_eq := rfl, x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
        d8_eq := rfl, d9_eq := rfl, d10_eq := rfl, d11_eq := rfl, d12_eq := rfl, d13_eq := rfl,
        d14_eq := rfl, d15_eq := rfl }
    exact reaches_blr_call (Frame := Frame) (rb := rC) (cap := rem)
      (nextPc := pl.atomAddr bug34InitiateAtom.id + 0x56c#64) hdrop hsp rfl (Nat.zero_le rem)
      (by dsimp only [noopRetSpec]; rw [show rC.sp = rb.sp from rfl, emp_sepConj]; sep_perm)
      fun rb' hcs => Reaches.mono_pre
        (by dsimp only [noopRetSpec]; rw [show rC.sp = rb.sp from rfl, emp_sepConj]; sep_perm)
        (hcont rb' (CalleeSavedPreserved.trans hcs0 hcs))

private theorem ok_5f0_split (spB : BitVec 64) :
    ptsToUninit (spB + 0x5f0#64) 0x1010 =
      (ptsToUninit (spB + 0x5f0#64) 0x158 ∗ ptsToUninit (spB + 0x748#64) 8 ∗
        ptsToUninit (spB + 0x750#64) 1 ∗ ptsToUninit (spB + 0x751#64) 7 ∗
        ptsToUninit (spB + 0x758#64) 7 ∗ ptsToUninit (spB + 0x75f#64) 0xea1) := by
  simpa only [UninitSegments, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc] using
    uninit_seg (spB + 0x5f0#64) [0x158, 8, 1, 7, 7, 0xea1] (N := 0x1010)

private theorem ok_30f_join (spB : BitVec 64) {bs32 bs48 : List (BitVec 8)}
    (hrep32 : (leBytes64 (word64OfBytesLE bs48 0) ++ leBytes64 (word64OfBytesLE (bs48.drop 8) 0)) ++
      (leBytes64 (word64OfBytesLE (bs48.drop 16) 0) ++
        leBytes64 (word64OfBytesLE (bs48.drop 24) 0)) = bs32) :
    (ptsTo (spB + 0x30f#64) .full
        (leBytes64 (word64OfBytesLE bs48 0) ++ leBytes64 (word64OfBytesLE (bs48.drop 8) 0)) ∗
      ptsTo (spB + 0x31f#64) .full
        (leBytes64 (word64OfBytesLE (bs48.drop 16) 0) ++
          leBytes64 (word64OfBytesLE (bs48.drop 24) 0))) =
    ptsTo (spB + 0x30f#64) .full bs32 := by
  have a := (ptsTo_append (addr := spB + 0x30f#64) (dq := .full)
    (bs1 := leBytes64 (word64OfBytesLE bs48 0) ++ leBytes64 (word64OfBytesLE (bs48.drop 8) 0))
    (bs2 := leBytes64 (word64OfBytesLE (bs48.drop 16) 0) ++
      leBytes64 (word64OfBytesLE (bs48.drop 24) 0)) (by simp)).symm
  rw [show BitVec.ofNat 64
      (leBytes64 (word64OfBytesLE bs48 0) ++ leBytes64 (word64OfBytesLE (bs48.drop 8) 0)).length =
      16#64 from rfl,
    show (spB + 0x30f#64) + 16#64 = spB + 0x31f#64 by bv_omega, hrep32] at a
  exact a

private theorem spB_5f0_split (spB : BitVec 64) :
    ptsToUninit (spB + 0x5f0#64) 0x16a0 =
      (ptsToUninit (spB + 0x5f0#64) 0x180 ∗ ptsToUninit (spB + 0x770#64) 16 ∗
        ptsToUninit (spB + 0x780#64) 16 ∗ ptsToUninit (spB + 0x790#64) 0x190 ∗
        ptsToUninit (spB + 0x920#64) 16 ∗ ptsToUninit (spB + 0x930#64) 16 ∗
        ptsToUninit (spB + 0x940#64) 0x80 ∗ ptsToUninit (spB + 0x9c0#64) 16 ∗
        ptsToUninit (spB + 0x9d0#64) 16 ∗ ptsToUninit (spB + 0x9e0#64) 0x600 ∗
        ptsToUninit (spB + 0xfe0#64) 16 ∗ ptsToUninit (spB + 0xff0#64) 16 ∗
        ptsToUninit (spB + 0x1000#64) 16 ∗ ptsToUninit (spB + 0x1010#64) 16 ∗
        ptsToUninit (spB + 0x1020#64) 0x5e0 ∗ ptsToUninit (spB + 0x1600#64) 16 ∗
        ptsToUninit (spB + 0x1610#64) 16 ∗ ptsToUninit (spB + 0x1620#64) 16 ∗
        ptsToUninit (spB + 0x1630#64) 16 ∗ ptsToUninit (spB + 0x1640#64) 0x650) := by
  simpa only [UninitSegments, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc] using
    uninit_seg (spB + 0x5f0#64)
      [0x180, 16, 16, 0x190, 16, 16, 0x80, 16, 16, 0x600, 16, 16, 16, 16, 0x5e0, 16, 16, 16, 16, 0x650]
      (N := 0x16a0)

private theorem cleanup_684 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp} (spB : BitVec 64)
    (baseKp : KeyPair) (spk : PublicKey) (ourIk : IdentityKey) (ourIdSk : PrivateKey)
    (kpkFieldPtr : BitVec 64)
    (h298_64 : (spB + 0x298#64).toNat + 64 ≤ 2 ^ 64)
    (h298_pub : (spB + 0x298#64).toNat + 32 ≤ 2 ^ 64)
    (h298_priv : ((spB + 0x298#64) + 32#64).toNat + 32 ≤ 2 ^ 64)
    (hperm : P ⊢
      (ptsToU128 (spB + 0x298#64) .full (word128OfBytesLE baseKp.publicKey.bytes.toList 0) ∗
        ptsToU128 (spB + 0x2a8#64) .full (word128OfBytesLE (baseKp.publicKey.bytes.toList.drop 16) 0) ∗
        ptsToU128 (spB + 0x2b8#64) .full (word128OfBytesLE baseKp.privateKey.bytes.toList 0) ∗
        ptsToU128 (spB + 0x2c8#64) .full (word128OfBytesLE (baseKp.privateKey.bytes.toList.drop 16) 0) ∗
        ptsToU128 (spB + 0x2d8#64) .full (word128OfBytesLE spk.bytes.toList 0) ∗
        ptsToU128 (spB + 0x2e8#64) .full (word128OfBytesLE (spk.bytes.toList.drop 16) 0) ∗
        ptsToU64 (spB + 0x2f8#64) .full kpkFieldPtr ∗
        IdentityKeyAt (spB + 0x308#64) .full ourIk ∗
        ptsToU128 (spB + 0x328#64) .full (word128OfBytesLE ourIdSk.bytes.toList 0) ∗
        ptsToU128 (spB + 0x338#64) .full (word128OfBytesLE (ourIdSk.bytes.toList.drop 16) 0) ∗
        ptsToUninit (spB + 0x348#64) 0x290) ∗ R)
    (hk : Reaches onExit pc (KeyPairAt (spB + 0x298#64) .full baseKp ∗
      ptsToUninit (spB + 0x2d8#64) 0x28 ∗ ptsToUninit (spB + 0x308#64) 0x2d0 ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_
  have hfold_bkp :
      (ptsToU128 (spB + 0x298#64) .full (word128OfBytesLE baseKp.publicKey.bytes.toList 0) ∗
        ptsToU128 (spB + 0x2a8#64) .full (word128OfBytesLE (baseKp.publicKey.bytes.toList.drop 16) 0) ∗
        ptsToU128 (spB + 0x2b8#64) .full (word128OfBytesLE baseKp.privateKey.bytes.toList 0) ∗
        ptsToU128 (spB + 0x2c8#64) .full (word128OfBytesLE (baseKp.privateKey.bytes.toList.drop 16) 0)) ⊢
      KeyPairAt (spB + 0x298#64) .full baseKp := by
    dsimp only [KeyPairAt, PublicKeyAt, PrivateKeyAt]
    rw [pure_eq_emp h298_64, pure_eq_emp h298_pub, pure_eq_emp h298_priv, emp_sepConj, emp_sepConj,
      emp_sepConj, split32_qpair (spB + 0x298#64) .full _ (by simp),
      split32_qpair ((spB + 0x298#64) + 32#64) .full _ (by simp)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
  refine reaches_apply_sub hfold_bkp (by sep_frame; exact Entails.rfl) ?_
  have h308_ik : IdentityKeyAt (spB + 0x308#64) .full ourIk ⊢
      ptsTo (spB + 0x308#64) .full ourIk.publicKey.bytes.toList := by
    dsimp only [IdentityKeyAt, PublicKeyAt]; exact pure_sepConj_elim_left fun _ => Entails.rfl
  refine reaches_apply_sub h308_ik (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spB + 0x2d8#64) 16 rfl (by sep_frame; exact Entails.rfl)
    (reaches_forget_ptsTo_len (spB + 0x2e8#64) 16 rfl (by sep_frame; exact Entails.rfl)
      (reaches_forget_u64 (spB + 0x2f8#64) kpkFieldPtr (by sep_frame; exact Entails.rfl)
        (reaches_forget_ptsTo_len (bs := ourIk.publicKey.bytes.toList) (spB + 0x308#64) 32
          (List.Vector.toList_length _) (by sep_frame; exact Entails.rfl)
          (reaches_forget_ptsTo_len (spB + 0x328#64) 16 rfl (by sep_frame; exact Entails.rfl)
            (reaches_forget_ptsTo_len (spB + 0x338#64) 16 rfl (by sep_frame; exact Entails.rfl) ?_)))))
  have hm2d8 := uninit_seg (spB + 0x2d8#64) [16, 16, 8] (N := 0x28)
  have hm308 := uninit_seg (spB + 0x308#64) [32, 16, 16, 0x290] (N := 0x2d0)
  dsimp only [UninitSegments] at hm2d8 hm308
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hm2d8 hm308
  exact Reaches.mono_pre (by rw [hm2d8, hm308]; sep_perm) hk

private theorem reset_5f0_16a0 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp} (spB : BitVec 64)
    {v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 : BitVec 128}
    (hperm : P ⊢
      (ptsToUninit (spB + 0x5f0#64) 0x180 ∗
        ptsToU128 (spB + 0x770#64) .full v1 ∗ ptsToU128 (spB + 0x780#64) .full v2 ∗
        ptsToUninit (spB + 0x790#64) 0x190 ∗
        ptsToU128 (spB + 0x920#64) .full v3 ∗ ptsToU128 (spB + 0x930#64) .full v4 ∗
        ptsToUninit (spB + 0x940#64) 0x80 ∗
        ptsToU128 (spB + 0x9c0#64) .full v5 ∗ ptsToU128 (spB + 0x9d0#64) .full v6 ∗
        ptsToUninit (spB + 0x9e0#64) 0x600 ∗
        ptsToU128 (spB + 0xfe0#64) .full v7 ∗ ptsToU128 (spB + 0xff0#64) .full v8 ∗
        ptsToU128 (spB + 0x1000#64) .full v9 ∗ ptsToU128 (spB + 0x1010#64) .full v10 ∗
        ptsToUninit (spB + 0x1020#64) 0x5e0 ∗
        ptsToU128 (spB + 0x1600#64) .full v11 ∗ ptsToU128 (spB + 0x1610#64) .full v12 ∗
        ptsToU128 (spB + 0x1620#64) .full v13 ∗ ptsToU128 (spB + 0x1630#64) .full v14 ∗
        ptsToUninit (spB + 0x1640#64) 0x650) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit (spB + 0x5f0#64) 0x16a0 ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm
    (reaches_forget_ptsTo_len (bs := leBytes128 v1) (spB + 0x770#64) 16 rfl (by sep_frame; exact Entails.rfl)
      (reaches_forget_ptsTo_len (bs := leBytes128 v2) (spB + 0x780#64) 16 rfl (by sep_frame; exact Entails.rfl)
        (reaches_forget_ptsTo_len (bs := leBytes128 v3) (spB + 0x920#64) 16 rfl (by sep_frame; exact Entails.rfl)
          (reaches_forget_ptsTo_len (bs := leBytes128 v4) (spB + 0x930#64) 16 rfl (by sep_frame; exact Entails.rfl)
            (reaches_forget_ptsTo_len (bs := leBytes128 v5) (spB + 0x9c0#64) 16 rfl (by sep_frame; exact Entails.rfl)
              (reaches_forget_ptsTo_len (bs := leBytes128 v6) (spB + 0x9d0#64) 16 rfl (by sep_frame; exact Entails.rfl)
                (reaches_forget_ptsTo_len (bs := leBytes128 v7) (spB + 0xfe0#64) 16 rfl (by sep_frame; exact Entails.rfl)
                  (reaches_forget_ptsTo_len (bs := leBytes128 v8) (spB + 0xff0#64) 16 rfl (by sep_frame; exact Entails.rfl)
                    (reaches_forget_ptsTo_len (bs := leBytes128 v9) (spB + 0x1000#64) 16 rfl (by sep_frame; exact Entails.rfl)
                      (reaches_forget_ptsTo_len (bs := leBytes128 v10) (spB + 0x1010#64) 16 rfl (by sep_frame; exact Entails.rfl)
                        (reaches_forget_ptsTo_len (bs := leBytes128 v11) (spB + 0x1600#64) 16 rfl (by sep_frame; exact Entails.rfl)
                          (reaches_forget_ptsTo_len (bs := leBytes128 v12) (spB + 0x1610#64) 16 rfl (by sep_frame; exact Entails.rfl)
                            (reaches_forget_ptsTo_len (bs := leBytes128 v13) (spB + 0x1620#64) 16 rfl (by sep_frame; exact Entails.rfl)
                              (reaches_forget_ptsTo_len (bs := leBytes128 v14) (spB + 0x1630#64) 16 rfl (by sep_frame; exact Entails.rfl)
                                (Reaches.mono_pre (by rw [spB_5f0_split spB]; sep_perm) hk)))))))))))))))

private theorem fold_params75c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (spB kpkClonePtr : BitVec 64)
    (baseKp : KeyPair) (bundle : PreKeyBundleData) (ourIk : IdentityKey)
    (ourIdSk : PrivateKey) (selfS : Bool)
    (hf_le : spB.toNat + 0x5d8 ≤ 2 ^ 64)
    (hkpk_ne : kpkClonePtr ≠ 0#64) (hkpk_bnd : kpkClonePtr.toNat + 1568 ≤ 2 ^ 64) :
    (KeyPairAt (spB + 0x298#64) .full baseKp ∗ ptsToUninit (spB + 0x2d8#64) 0x28 ∗
      OptPreKeyIdAt (spB + 0x300#64) .full bundle.preKeyId ∗ ptsToUninit (spB + 0x308#64) 0x40 ∗
      ptsTo (spB + 0x348#64) .full (leBytes128 (word128OfBytesLE ourIk.publicKey.bytes.toList 0) ++
        leBytes128 (word128OfBytesLE (ourIk.publicKey.bytes.toList.drop 16) 0)) ∗
      ptsTo (spB + 0x368#64) .full (leBytes128 (word128OfBytesLE ourIdSk.bytes.toList 0) ++
        leBytes128 (word128OfBytesLE (ourIdSk.bytes.toList.drop 16) 0)) ∗
      ptsTo (spB + 0x388#64) .full (leBytes128 (word128OfBytesLE baseKp.publicKey.bytes.toList 0) ++
        leBytes128 (word128OfBytesLE (baseKp.publicKey.bytes.toList.drop 16) 0)) ∗
      ptsTo (spB + 0x3a8#64) .full (leBytes128 (word128OfBytesLE baseKp.privateKey.bytes.toList 0) ++
        leBytes128 (word128OfBytesLE (baseKp.privateKey.bytes.toList.drop 16) 0)) ∗
      ptsTo (spB + 0x3c8#64) .full
        (leBytes128 (word128OfBytesLE bundle.identityKey.publicKey.bytes.toList 0) ++
        leBytes128 (word128OfBytesLE (bundle.identityKey.publicKey.bytes.toList.drop 16) 0)) ∗
      ptsTo (spB + 0x3e8#64) .full
        (leBytes128 (word128OfBytesLE bundle.signedPreKeyPublic.bytes.toList 0) ++
        leBytes128 (word128OfBytesLE (bundle.signedPreKeyPublic.bytes.toList.drop 16) 0)) ∗
      ptsTo (spB + 0x408#64) .full
        (leBytes128 (word128OfBytesLE bundle.signedPreKeyPublic.bytes.toList 0) ++
        leBytes128 (word128OfBytesLE (bundle.signedPreKeyPublic.bytes.toList.drop 16) 0)) ∗
      ptsToU64 (spB + 0x428#64) .full kpkClonePtr ∗ ptsToU64 (spB + 0x430#64) .full 1568#64 ∗
      OptPublicKeyAt (spB + 0x438#64) .full bundle.preKeyPublic ∗
      ptsToU8 (spB + 0x459#64) .full (if selfS then 1#8 else 0#8) ∗
      ptsToUninit (spB + 0x45a#64) 0x17e ∗ ptsTo kpkClonePtr .full bundle.kyberPreKeyPublicRaw ∗
      m.Block kpkClonePtr 1568) ⊢
    InitiateParams75c m spB kpkClonePtr ourIk ourIdSk baseKp bundle selfS := by
  have _ := hf_le
  simp only [← ptsToU128_pair_eq,
    (split32_qpair _ .full ourIk.publicKey.bytes.toList (by simp)).symm,
    (split32_qpair _ .full ourIdSk.bytes.toList (by simp)).symm,
    (split32_qpair _ .full baseKp.publicKey.bytes.toList (by simp)).symm,
    (split32_qpair _ .full baseKp.privateKey.bytes.toList (by simp)).symm,
    (split32_qpair _ .full bundle.identityKey.publicKey.bytes.toList (by simp)).symm,
    (split32_qpair _ .full bundle.signedPreKeyPublic.bytes.toList (by simp)).symm]
  dsimp only [InitiateParams75c]
  rw [show KeyPairAt (spB + 0x388#64) .full baseKp =
      (⌜(spB + 0x388#64).toNat + 64 ≤ 2 ^ 64⌝ ∗ PublicKeyAt (spB + 0x388#64) .full baseKp.publicKey ∗
        PrivateKeyAt ((spB + 0x388#64) + 32#64) .full baseKp.privateKey) from rfl]
  dsimp only [IdentityKeyPairAt, IdentityKeyAt, PublicKeyAt, PrivateKeyAt]
  rw [pure_eq_emp ⟨hkpk_ne, hkpk_bnd⟩, pure_eq_emp (by bv_omega), pure_eq_emp (by bv_omega),
    pure_eq_emp (by bv_omega), pure_eq_emp (by bv_omega), pure_eq_emp (by bv_omega),
    pure_eq_emp (by bv_omega), pure_eq_emp (by bv_omega), pure_eq_emp (by bv_omega),
    pure_eq_emp (by bv_omega)]
  simp only [emp_sepConj, BitVec.add_assoc, BitVec.reduceAdd]; sep_perm

/-! ## 2. Step 1 (`0x3b4..0x754`): `baseKp`, `get_identity_key_pair`, `kpkClone`, & `InitiateParams75c` -/

set_option maxHeartbeats 400000 in
private theorem bug34_base_kp_3b4_to_43c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps}
    {abortP Keep : SepProp} {rb0 r1 : MachineRegs} {rem : Nat}
    {post : BitVec 64 → SepProp}
    (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr nextPtr : BitVec 64)
    {dqB dqTape : Dfrac} (bundle : PreKeyBundleData) (tape0 : List (BitVec 8))
    (hpl : Bug34InitPlacement pl) (hctx : Bug34InitCtx pl ctx)
    (hproto : CliExtProtocol onExit pl ctx m F K pops abortP)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat)
    (hrem : 1200 + pops.callStack ≤ rem)
    (hsp : r1.sp = rb0.sp - 7392#64) (hx0 : r1.x0 = (rb0.sp - 7408#64) + 0x1600#64)
    (hx1 : r1.x1 = 32#64) (hx19 : r1.x19 = sretPtr)
    (hx21 : r1.x21 = (rb0.sp - 7408#64) + 0x298#64)
    (hx28 : r1.x28 = (rb0.sp - 7408#64) + 0x80#64)
    (hx29 : r1.x29 = (rb0.sp - 7408#64) + 0x1c90#64) (hsimd : SimdCsEq rb0 r1)
    (hk : ∀ (r2 : MachineRegs),
      let spB := rb0.sp - 7408#64
      let baseKp := initKeyPairFromRaw32 (coinsDraw tape0 32).1 (coinsDraw_fst_length tape0 32)
      let np1 := nextPtr + BitVec.ofNat 64 (min tape0.length 32)
      let tape1 := tape0.drop 32
      r2.sp = rb0.sp - 7392#64 → r2.x0 = idPtr → r2.x8 = pl.atomAddr identityStoreVtAtom.id →
      r2.x19 = sretPtr → r2.x20 = spB + 0x8b0#64 → r2.x21 = spB + 0x298#64 →
      r2.x29 = spB + 0x1c90#64 → SimdCsEq rb0 r2 →
      Reaches onExit (pl.atomAddr bug34InitiateAtom.id + 0x43c#64)
        (ctx ∗ regsOwn r2 ∗ StackBelow (rb0.sp - 7392#64) rem ∗
          InitiateLocals pl spB remotePtr localPtr sessPtr idPtr bundlePtr ∗
          KeyPairAt (spB + 0x298#64) .full baseKp ∗
          PublicKeyAt (spB + 0x2d8#64) .full bundle.signedPreKeyPublic ∗
          ptsToU64 (spB + 0x2f8#64) .full (bundlePtr + 0x58#64) ∗
          OptPreKeyIdAt (spB + 0x300#64) .full bundle.preKeyId ∗
          ptsToUninit (spB + 0x308#64) 0x2d0 ∗
          ptsToUninit (spB + 0x5f0#64) 0x16a0 ∗
          PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗
          CoinsState pl dqTape np1 tape1 ∗ Keep) post) :
    let spB := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr bug34InitiateAtom.id + 0x3b4#64)
      (ctx ∗ regsOwn r1 ∗ StackBelow (rb0.sp - 7392#64) rem ∗
        InitiateLocals pl spB remotePtr localPtr sessPtr idPtr bundlePtr ∗
        ptsToUninit (spB + 0x298#64) 0x340 ∗
        ptsToUninit (spB + 0x5f0#64) 0x16a0 ∗
        PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗
        CoinsState pl dqTape nextPtr tape0 ∗ Keep) post := by
  have _ := hctx.initiate
  have _ := hpl.no_veneers bug34InitiateAtom.id 0x3b4
  have _ := hpl.no_veneers bug34InitiateAtom.id 0x3f0
  have _ := hpl.no_veneers bug34InitiateAtom.id 0x408
  have _ := hsp0; have _ := hf_le; have _ := hrem
  intro spB
  have h298_64 : (spB + 0x298#64).toNat + 64 ≤ 2 ^ 64 := by dsimp only [spB]; bv_omega
  have h2d8_32 : (spB + 0x2d8#64).toNat + 32 ≤ 2 ^ 64 := by dsimp only [spB]; bv_omega
  have h300_8 : (spB + 0x300#64).toNat + 8 ≤ 2 ^ 64 := by dsimp only [spB]; bv_omega
  have h298_sp := uninit_seg (spB + 0x298#64) [32, 32, 32, 8, 8, 0x2d0] (N := 0x340)
  have h5f0_sp := uninit_seg (spB + 0x5f0#64) [0x9f0, 32, 0x600, 32, 0x670] (N := 0x16a0)
  dsimp only [UninitSegments] at h298_sp h5f0_sp
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h298_sp h5f0_sp
  sep_rw [Entails.of_eq h298_sp]; sep_rw [Entails.of_eq h5f0_sp]
  rw [regs_eq_of_fields r1
    ({ r1 with
        sp := spB + 0x10#64, x0 := spB + 0x1600#64, x1 := 32#64, x19 := sretPtr,
        x21 := spB + 0x298#64, x28 := spB + 0x80#64, x29 := spB + 0x1c90#64 })
    (h0 := hx0) (h1 := hx1) (h19 := hx19) (h21 := hx21) (h28 := hx28) (h29 := hx29)
    (hsp := by rw [hsp]; dsimp only [spB]; bv_omega)]
  dsimp only [spB]
  rw [show rb0.sp - 7392#64 = (rb0.sp - 7408#64) + 0x10#64 by bv_omega]
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (coins_fill_uninit_drop_ctx_ok dqTape ((rb0.sp - 7408#64) + 0x1600#64) nextPtr 32 tape0
    hpl.coins hctx.coins)
  have hcsC := ‹CalleeSavedPreserved _ _›; rw [drop_min_length_eq tape0 32]
  have h32 : (coinsDraw tape0 32).1.length = 32 := coinsDraw_fst_length tape0 32
  obtain ⟨b0, mid30, b31, hl30, hraw_eq, hcl_eq⟩ := clampScalarBytes_split32 h32
  have hsp_raw : ptsTo ((rb0.sp - 7408#64) + 0x1600#64) .full (coinsDraw tape0 32).1 =
      (ptsToU8 ((rb0.sp - 7408#64) + 0x1600#64) .full b0 ∗
        ptsTo ((rb0.sp - 7408#64) + 0x1601#64) .full mid30 ∗
        ptsToU8 ((rb0.sp - 7408#64) + 0x161f#64) .full b31) := by
    rw [hraw_eq]; dsimp only [ptsToU8]
    have a1 := ptsTo_append (addr := (rb0.sp - 7408#64) + 0x1600#64) (dq := .full)
      (bs1 := [b0]) (bs2 := mid30 ++ [b31]) (by simp [hl30])
    have a2 := ptsTo_append (addr := (rb0.sp - 7408#64) + 0x1601#64) (dq := .full)
      (bs1 := mid30) (bs2 := [b31]) (by simp [hl30])
    rw [show BitVec.ofNat 64 ([b0] : List (BitVec 8)).length = 1#64 from rfl,
      show ((rb0.sp - 7408#64) + 0x1600#64) + 1#64 = (rb0.sp - 7408#64) + 0x1601#64 by bv_omega] at a1
    rw [show BitVec.ofNat 64 mid30.length = 30#64 by simp [hl30],
      show ((rb0.sp - 7408#64) + 0x1601#64) + 30#64 = (rb0.sp - 7408#64) + 0x161f#64 by bv_omega] at a2
    rw [List.append_assoc, a1, a2]
  sep_rw [Entails.of_eq hsp_raw]
  (apply reaches_clean_ctx ctx; (case h => infer_instance)); sym_steps to 0x3e0
  have hjoin_cl : ∀ (v0 v31 : BitVec 8),
      v0 = b0 &&& 0xf8#8 → v31 = (b31 &&& 0x7f#8) ||| 0x40#8 →
      (ptsToU8 ((rb0.sp - 7408#64) + 0x1600#64) .full v0 ∗
        ptsTo ((rb0.sp - 7408#64) + 0x1601#64) .full mid30 ∗
        ptsToU8 ((rb0.sp - 7408#64) + 0x161f#64) .full v31) ⊢
      ptsTo ((rb0.sp - 7408#64) + 0x1600#64) .full (clampScalarBytes (coinsDraw tape0 32).1) := by
    rintro _ _ rfl rfl; rw [hcl_eq]; dsimp only [ptsToU8]
    have a1 := (ptsTo_append (addr := (rb0.sp - 7408#64) + 0x1600#64) (dq := .full)
      (bs1 := [b0 &&& 0xf8#8]) (bs2 := mid30 ++ [(b31 &&& 0x7f#8) ||| 0x40#8]) (by simp [hl30])).symm
    have a2 := (ptsTo_append (addr := (rb0.sp - 7408#64) + 0x1601#64) (dq := .full)
      (bs1 := mid30) (bs2 := [(b31 &&& 0x7f#8) ||| 0x40#8]) (by simp [hl30])).symm
    rw [show BitVec.ofNat 64 ([b0 &&& 0xf8#8] : List (BitVec 8)).length = 1#64 from rfl,
      show ((rb0.sp - 7408#64) + 0x1600#64) + 1#64 = (rb0.sp - 7408#64) + 0x1601#64 by bv_omega] at a1
    rw [show BitVec.ofNat 64 mid30.length = 30#64 by simp [hl30],
      show ((rb0.sp - 7408#64) + 0x1601#64) + 30#64 = (rb0.sp - 7408#64) + 0x161f#64 by bv_omega] at a2
    rw [a2, a1, ← List.append_assoc]; exact Entails.rfl
  refine Reaches.mono_pre (Entails.trans (by sep_frame; exact Entails.rfl)
    (sepConj_mono_left _ (hjoin_cl _ _
      (by ext i hi; simp only [BitVec.truncate_eq_setWidth, BitVec.getElem_setWidth, BitVec.getElem_and]
          match i, hi with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => simp)
      (by ext i hi; simp only [BitVec.truncate_eq_setWidth, BitVec.getElem_setWidth,
            BitVec.getElem_or, BitVec.getElem_and]
          match i, hi with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => simp)))) ?_
  have hcl32 : (clampScalarBytes (coinsDraw tape0 32).1).length = 32 := by rw [hcl_eq]; simp [hl30]
  sep_rw [Entails.of_eq (split32_qpair ((rb0.sp - 7408#64) + 0x1600#64) .full _ hcl32)]
  sym_steps to 0x3f0
  have hfe0_join :
      (ptsToU128 ((rb0.sp - 7408#64) + 0xfe0#64) .full
          (word128OfBytesLE (clampScalarBytes (coinsDraw tape0 32).1) 0) ∗
        ptsToU128 ((rb0.sp - 7408#64) + 0xff0#64) .full
          (word128OfBytesLE ((clampScalarBytes (coinsDraw tape0 32).1).drop 16) 0)) =
      ptsTo ((rb0.sp - 7408#64) + 0xfe0#64) .full (clampScalarBytes (coinsDraw tape0 32).1) := by
    have hsp := (split32_qpair ((rb0.sp - 7408#64) + 0xfe0#64) .full _ hcl32).symm
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using hsp
  sep_rw [Entails.of_eq hfe0_join]
  have h1600_j := (split32_qpair ((rb0.sp - 7408#64) + 0x1600#64) .full _ hcl32).symm
  sep_rw [Entails.of_eq (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using h1600_j)]
  refine reaches_forget_ptsTo_len ((rb0.sp - 7408#64) + 0x1600#64) 32 hcl32
    (by sep_frame; exact Entails.rfl) ?_
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (hproto.private_key_derive_pub_ok ((rb0.sp - 7408#64) + 0x298#64)
    ((rb0.sp - 7408#64) + 0xfe0#64) .full (clampScalarBytes (coinsDraw tape0 32).1))
  have hcsD := ‹CalleeSavedPreserved _ _›
  sep_rw [Entails.of_eq (split32_qpair ((rb0.sp - 7408#64) + 0xfe0#64) .full _ hcl32)]
  (apply reaches_clean_ctx ctx; (case h => infer_instance)); sym_steps to 0x408
  sep_rw [Entails.of_eq hfe0_join]
  sep_rw [Entails.of_eq (show ptsTo ((rb0.sp - 7408#64) + 0x2b8#64) .full
      (leBytes128 (word128OfBytesLE (clampScalarBytes (coinsDraw tape0 32).1) 0) ++
        leBytes128 (word128OfBytesLE ((clampScalarBytes (coinsDraw tape0 32).1).drop 16) 0)) =
      ptsTo ((rb0.sp - 7408#64) + 0x2b8#64) .full (clampScalarBytes (coinsDraw tape0 32).1) by
    rw [← ptsToU128_pair_eq, ← split32_qpair _ .full _ hcl32])]
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (hproto.x25519_static_drop_ok ((rb0.sp - 7408#64) + 0xfe0#64)
    (clampScalarBytes (coinsDraw tape0 32).1))
  have hcsX := ‹CalleeSavedPreserved _ _›
  sep_rw [Entails.of_eq (by simpa only [spB] using h5f0_sp.symm)]
  have hfold_kp := fold_initKeyPairFromRaw32 ((rb0.sp - 7408#64) + 0x298#64) h32 h298_64
  refine reaches_apply_sub (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using hfold_kp)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub (preKeyBundle_spk_preKeyId m.Block bundlePtr dqB bundle)
    (by sep_frame; exact Entails.rfl) ?_
  sep_rw [Entails.of_eq (publicKeyAt_as_wwq (bundlePtr + 0x18#64) dqB bundle.signedPreKeyPublic)]
  sym_open_inv as ⟨hspk_bnd⟩
  refine reaches_apply_sub
    (optPreKeyIdAt_reloc_u64 (bundlePtr + 0x70#64) ((rb0.sp - 7408#64) + 0x300#64) dqB
      bundle.preKeyId h300_8)
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨wOptId⟩; dsimp only [InitiateLocals]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  (apply reaches_clean_ctx ctx; (case h => infer_instance)); sym_steps to 0x43c; sym_bind_regs rOut
  have hfold_spk_src :
      (ptsToU64 (bundlePtr + 0x18#64) dqB (word64OfBytesLE bundle.signedPreKeyPublic.bytes.toList 0) ∗
        ptsToU64 (bundlePtr + 0x20#64) dqB
          (word64OfBytesLE (bundle.signedPreKeyPublic.bytes.toList.drop 8) 0) ∗
        ptsToU128 (bundlePtr + 0x28#64) dqB
          (word128OfBytesLE (bundle.signedPreKeyPublic.bytes.toList.drop 16) 0)) ⊢
      PublicKeyAt (bundlePtr + 0x18#64) dqB bundle.signedPreKeyPublic := by
    rw [publicKeyAt_as_wwq, pure_eq_emp hspk_bnd, emp_sepConj]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
  have hfold_spk_dst :
      (ptsToU64 ((rb0.sp - 7408#64) + 0x2d8#64) .full
          (word64OfBytesLE bundle.signedPreKeyPublic.bytes.toList 0) ∗
        ptsToU64 ((rb0.sp - 7408#64) + 0x2e0#64) .full
          (word64OfBytesLE (bundle.signedPreKeyPublic.bytes.toList.drop 8) 0) ∗
        ptsToU128 ((rb0.sp - 7408#64) + 0x2e8#64) .full
          (word128OfBytesLE (bundle.signedPreKeyPublic.bytes.toList.drop 16) 0)) ⊢
      PublicKeyAt ((rb0.sp - 7408#64) + 0x2d8#64) .full bundle.signedPreKeyPublic := by
    rw [publicKeyAt_as_wwq, pure_eq_emp h2d8_32, emp_sepConj]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
  refine reaches_apply_sub hfold_spk_src (by sep_frame; exact Entails.rfl)
    (reaches_apply_sub hfold_spk_dst (by sep_frame; exact Entails.rfl)
      (reaches_apply_sub (sepImp_mp_swap (ptsToU64 (bundlePtr + 0x70#64) dqB wOptId)
          (OptPreKeyIdAt (bundlePtr + 0x70#64) dqB bundle.preKeyId))
        (by sep_frame; exact Entails.rfl)
        (reaches_apply_sub (sepImp_mp_swap (ptsToU64 ((rb0.sp - 7408#64) + 0x300#64) .full wOptId)
            (OptPreKeyIdAt ((rb0.sp - 7408#64) + 0x300#64) .full bundle.preKeyId))
          (by sep_frame; exact Entails.rfl)
          (reaches_apply_sub (sepImp_mp_swap
              (PublicKeyAt (bundlePtr + 0x18#64) dqB bundle.signedPreKeyPublic ∗
                OptPreKeyIdAt (bundlePtr + 0x70#64) dqB bundle.preKeyId)
              (PreKeyBundleOwn m.Block bundlePtr dqB bundle))
            (by sep_frame; exact Entails.rfl) ?_))))
  rw [show StackBelow ((rb0.sp - 7408#64) + 0x10#64) rem = StackBelow (rb0.sp - 7392#64) rem
        by rw [show (rb0.sp - 7408#64) + 0x10#64 = rb0.sp - 7392#64 by bv_omega]]
  exact Reaches.mono_pre (by dsimp only [InitiateLocals]; sep_perm)
    (hk rOut (by dsimp only [rOut]; bv_omega) rfl rfl rfl rfl rfl rfl
      (by dsimp only [rOut]; exact simdCsEq_of_cs (simdCsEq_of_cs (simdCsEq_of_cs hsimd hcsC) hcsD) hcsX))

set_option maxHeartbeats 400000 in
private theorem bug34_idkp_43c_to_5e8 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortPre Keep : SepProp} {rb0 r2 : MachineRegs} {rem pa1 sa1 : Nat}
    {post : BitVec 64 → SepProp}
    (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr : BitVec 64)
    {dqOwn dqFs : Dfrac} {entries : FsPath → Option FsEntry} {chIdOwn : DirChanges}
    (baseKp : KeyPair) (bundle : PreKeyBundleData) (ourIk : IdentityKey) (ourIdSk : PrivateKey)
    (hpl : Bug34InitPlacement pl) (hctx : Bug34InitCtx pl ctx) (hm : ctx ⊢ m.Ctx)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat)
    (hrem : 128 + m.mallocStackNeed + m.freeStackNeed + sops.pollStack ≤ rem)
    (hv_idkp : DirValidRead entries [] chIdOwn idKeyPairFileBytes)
    (hidkp : evalGetIdentityKeyPair entries chIdOwn = some (ourIk, ourIdSk))
    (hpa1 : 132608 + sops.keyPollPhys ≤ pa1) (hsa1 : 32 + sops.keyPollSlots ≤ sa1)
    (hsp2 : r2.sp = rb0.sp - 7392#64) (hx0_2 : r2.x0 = idPtr)
    (hx8_2 : r2.x8 = pl.atomAddr identityStoreVtAtom.id) (hx19_2 : r2.x19 = sretPtr)
    (hx20_2 : r2.x20 = (rb0.sp - 7408#64) + 0x8b0#64)
    (hx21_2 : r2.x21 = (rb0.sp - 7408#64) + 0x298#64)
    (hx29_2 : r2.x29 = (rb0.sp - 7408#64) + 0x1c90#64) (hsimd2 : SimdCsEq rb0 r2)
    (hok : ∀ pa2 sa2 (r3 : MachineRegs),
      let spB := rb0.sp - 7408#64
      pa1 - (132608 + sops.keyPollPhys) ≤ pa2 → sa1 - (32 + sops.keyPollSlots) ≤ sa2 →
      r3.sp = rb0.sp - 7392#64 → r3.x2 = bundlePtr + 0x78#64 → r3.x8 = spB + 0x298#64 →
      r3.x9 = spB + 0x2d8#64 → r3.x10 = spB + 0x308#64 → r3.x19 = sretPtr →
      r3.x22 = spB + 0x80#64 → r3.x28 = spB + 0x80#64 → r3.x29 = spB + 0x1c90#64 →
      r3.simd.v0 = word128OfBytesLE ourIk.publicKey.bytes.toList 0 →
      r3.simd.v1 = word128OfBytesLE (ourIk.publicKey.bytes.toList.drop 16) 0 →
      SimdCsEq rb0 r3 →
      Reaches onExit (pl.atomAddr bug34InitiateAtom.id + 0x5e8#64)
        (ctx ∗ regsOwn r3 ∗ StackBelow (rb0.sp - 7392#64) rem ∗ ptsToUninit (spB + 0x10#64) 0x70 ∗
          InitiateLocals pl spB remotePtr localPtr sessPtr idPtr bundlePtr ∗
          KeyPairAt (spB + 0x298#64) .full baseKp ∗
          PublicKeyAt (spB + 0x2d8#64) .full bundle.signedPreKeyPublic ∗
          ptsToU64 (spB + 0x2f8#64) .full (bundlePtr + 0x58#64) ∗
          OptPreKeyIdAt (spB + 0x300#64) .full bundle.preKeyId ∗
          IdentityKeyPairAt (spB + 0x308#64) .full ourIk ourIdSk ∗
          ptsToUninit (spB + 0x348#64) 0x290 ∗
          ptsToUninit (spB + 0x5f0#64) 0x16a0 ∗
          DirOwn m.Block idPtr 1#64 0 dqOwn chIdOwn ∗
          openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa2 sa2 ∗ Keep) post) :
    let spB := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr bug34InitiateAtom.id + 0x43c#64)
      (ctx ∗ regsOwn r2 ∗ StackBelow (rb0.sp - 7392#64) rem ∗ ptsToUninit (spB + 0x10#64) 0x70 ∗
        InitiateLocals pl spB remotePtr localPtr sessPtr idPtr bundlePtr ∗
        KeyPairAt (spB + 0x298#64) .full baseKp ∗
        PublicKeyAt (spB + 0x2d8#64) .full bundle.signedPreKeyPublic ∗
        ptsToU64 (spB + 0x2f8#64) .full (bundlePtr + 0x58#64) ∗
        OptPreKeyIdAt (spB + 0x300#64) .full bundle.preKeyId ∗
        ptsToUninit (spB + 0x308#64) 0x2d0 ∗
        ptsToUninit (spB + 0x5f0#64) 0x16a0 ∗
        DirOwn m.Block idPtr 1#64 0 dqOwn chIdOwn ∗
        openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa1 sa1 ∗ Keep) post := by
  have _ := hctx.initiate
  have _ := hpl.no_veneers bug34InitiateAtom.id 0x57c
  have _ := hrem
  intro spB
  have hspF_al : (rb0.sp - 7392#64).toNat % 16 = 0 := by bv_omega
  have h1600_al : (spB + 0x1600#64).toNat % 8 = 0 := by dsimp only [spB]; bv_omega
  have h1600_72 : (spB + 0x1600#64).toNat + 72 ≤ 2 ^ 64 := by dsimp only [spB]; bv_omega
  have h308_64 : (spB + 0x308#64).toNat + 64 ≤ 2 ^ 64 := by dsimp only [spB]; bv_omega
  have hpa16 : mallocPhysCost 16 ≤ pa1 :=
    Nat.le_trans (by decide : mallocPhysCost 16 ≤ 132608) (by omega)
  have hsa16 : mallocSlotsCost 16 ≤ sa1 :=
    Nat.le_trans (by decide : mallocSlotsCost 16 ≤ 32) (by omega)
  refine reaches_pers_extract (vt_slot_get_id_kp_ok hctx.storesVt) ?_; sym_open_inv
  have h308_sp0 := uninit_seg (spB + 0x308#64) [0x2b8, 8, 8, 8] (N := 0x2d0)
  have h5f0_sp0 := uninit_seg (spB + 0x5f0#64) [0x1010, 72, 0x648] (N := 0x16a0)
  dsimp only [UninitSegments] at h308_sp0 h5f0_sp0
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h308_sp0 h5f0_sp0
  sep_rw [Entails.of_eq h308_sp0]; sep_rw [Entails.of_eq h5f0_sp0]
  rw [regs_eq_of_fields r2
    ({ r2 with
        sp := spB + 0x10#64, x0 := idPtr, x8 := pl.atomAddr identityStoreVtAtom.id,
        x19 := sretPtr, x20 := spB + 0x8b0#64, x21 := spB + 0x298#64, x29 := spB + 0x1c90#64 })
    (h0 := hx0_2) (h8 := hx8_2) (h19 := hx19_2) (h20 := hx20_2) (h21 := hx21_2)
    (h29 := hx29_2) (hsp := by rw [hsp2]; dsimp only [spB]; bv_omega)]
  dsimp only [spB]; sym_steps to 0x440; sym_step; sym_bind_regs rC
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  have hrC_sp : rC.sp = rb0.sp - 7392#64 := by dsimp only [rC]; bv_omega
  refine reaches_blr_call (rb := rC) (cap := rem)
    (nextPc := pl.atomAddr bug34InitiateAtom.id + 0x444#64)
    (hs.get_id_kp_ok idPtr pa1 sa1) (by rw [hrC_sp]; exact hspF_al) rfl
    (by dsimp [getIdentityKeyPairSpec, boxed16SelfTraitSpec]; omega)
    (by dsimp only [getIdentityKeyPairSpec, boxed16SelfTraitSpec]
        rw [hrC_sp, pure_eq_emp ⟨rfl, hpa16, hsa16⟩, emp_sepConj]
        sep_frame; exact Entails.rfl) fun rF hcsF => ?_
  rw [hrC_sp]
  dsimp only [getIdentityKeyPairSpec, boxed16SelfTraitSpec]; sym_open_inv as ⟨hvt⟩
  refine reaches_pers_extract hs.vt_get_id_kp ?_; dsimp only [DynFutureVtableLoaded]; sym_open_inv
  rw [regs_eq_of_fields rF
    ({ rF with
        sp := (rb0.sp - 7408#64) + 0x10#64, x1 := pl.atomAddr getIdentityKeyPairFutVtAtom.id,
        x19 := sretPtr, x20 := (rb0.sp - 7408#64) + 0x8b0#64,
        x21 := (rb0.sp - 7408#64) + 0x298#64, x29 := (rb0.sp - 7408#64) + 0x1c90#64 })
    (h1 := hvt) (h19 := hcsF.x19_eq) (h20 := hcsF.x20_eq) (h21 := hcsF.x21_eq)
    (h29 := hcsF.x29_eq) (hsp := hcsF.sp_eq)]
  sym_steps to 0x45c; sym_step; sym_bind_regs rPoll
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  have hrPoll_sp : rPoll.sp = rb0.sp - 7392#64 := by dsimp only [rPoll]; bv_omega
  have hpaP : sops.keyPollPhys ≤ pa1 - mallocPhysCost 16 := by
    (have : mallocPhysCost 16 ≤ 132608 := by decide); omega
  have hsaP : sops.keyPollSlots ≤ sa1 - mallocSlotsCost 16 := by
    (have : mallocSlotsCost 16 ≤ 32 := by decide); omega
  refine reaches_blr_call (rb := rPoll) (cap := rem)
    (nextPc := pl.atomAddr bug34InitiateAtom.id + 0x460#64)
    (hs.poll_get_id_kp_ok ((rb0.sp - 7408#64) + 0x1600#64) rF.x0 idPtr dqOwn dqFs entries chIdOwn
      (pa1 - mallocPhysCost 16) (sa1 - mallocSlotsCost 16))
    (by rw [hrPoll_sp]; exact hspF_al) rfl (by dsimp [getIdentityKeyPairPollSpec]; omega)
    (by dsimp only [getIdentityKeyPairPollSpec]
        rw [hrPoll_sp,
          pure_eq_emp ⟨rfl, rfl, h1600_al, h1600_72, hv_idkp, hpaP, hsaP⟩,
          emp_sepConj]
        sep_frame; exact Entails.rfl) fun rP hcsP => ?_
  rw [hrPoll_sp]
  dsimp only [getIdentityKeyPairPollSpec]; sym_open_inv as ⟨paP, saP, hpaP', hsaP'⟩
  have hsimdP : SimdCsEq rb0 rP := simdCsEq_of_cs (simdCsEq_of_cs hsimd2 hcsF) hcsP
  refine reaches_pers_extract hs.vt_get_id_kp ?_; dsimp only [DynFutureVtableLoaded]; sym_open_inv
  rw [hidkp]; dsimp only [PollReadyIdentityKeyPairResultOwn]
  sym_open_inv as ⟨pad7, _, hlpad7⟩
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, ikTail25, skHead7, mid16, w55, a63, hl25, hl7, hl16,
      hsrc, hdst_pk, hdst_sk⟩ :=
    split_idKp_poll_some ((rb0.sp - 7408#64) + 0x1600#64) ((rb0.sp - 7408#64) + 0x308#64)
      ourIk ourIdSk h308_64
  rw [List.append_assoc] at hsrc
  refine reaches_apply_sub hsrc (by sep_frame; exact Entails.rfl) ?_
  let bs48 := ikTail25 ++ (skHead7 ++ mid16)
  have hl48 : bs48.length = 48 := by simp [bs48, hl25, hl7, hl16]
  sep_rw [Entails.of_eq (split_ptsTo_48_6x64 (((rb0.sp - 7408#64) + 0x1600#64) + 8#64) hl48)]
  have hsp0_split : ptsToUninit ((rb0.sp - 7408#64) + 0x10#64) 0x70 =
      (ptsToUninit ((rb0.sp - 7408#64) + 0x10#64) 0x68 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x78#64) 8) := by
    have h := ptsToUninit_add (addr := (rb0.sp - 7408#64) + 0x10#64) (m := 0x68) (n := 8) (by decide)
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using h
  have h308_sp := uninit_seg ((rb0.sp - 7408#64) + 0x308#64) [7, 16, 16, 16, 8, 1, 0x278] (N := 0x2b8)
  dsimp only [UninitSegments] at h308_sp; simp only [BitVec.add_assoc, BitVec.reduceAdd] at h308_sp
  sep_rw [Entails.of_eq hsp0_split]; sep_rw [Entails.of_eq h308_sp]
  sep_rw [Entails.of_eq (ok_5f0_split (rb0.sp - 7408#64))]
  refine reaches_materialize_uninit ((rb0.sp - 7408#64) + 0x758#64) 7
    (by sep_frame; exact Entails.rfl) fun u7 hu7 => ?_
  obtain ⟨u0, u1, u2, u3, u4, u5, u6, rfl⟩ := obtain_bytes7 hu7
  refine reaches_materialize_uninit ((rb0.sp - 7408#64) + 0x308#64) 7
    (by sep_frame; exact Entails.rfl) fun v7 hv7 => ?_
  obtain ⟨v0, v1, v2, v3, v4, v5, v6, rfl⟩ := obtain_bytes7 hv7
  rw [regs_eq_of_fields rP
    ({ rP with
        sp := (rb0.sp - 7408#64) + 0x10#64, x19 := sretPtr,
        x20 := (rb0.sp - 7408#64) + 0x8b0#64, x21 := (rb0.sp - 7408#64) + 0x298#64,
        x29 := (rb0.sp - 7408#64) + 0x1c90#64 })
    (h19 := hcsP.x19_eq) (h20 := hcsP.x20_eq) (h21 := hcsP.x21_eq)
    (h29 := hcsP.x29_eq) (hsp := hcsP.sp_eq)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_steps to 0x540; simp only [readSlice_7_0_4, leBytes32_word32_4, writeSlice_7_0]
  sym_steps to 0x560; simp only [leBytes32_word32_4, writeSlice_7_3]; sym_bind_regs rPreD
  have hrPD_sp : rPreD.sp = rb0.sp - 7392#64 := by dsimp only [rPreD]; bv_omega
  refine bug34_opt_drop_560 (rb := rPreD) (rem := rem) hctx hs.fut_drop_noop_ok
    (by rw [hrPD_sp]; exact hspF_al) rfl
    (by rw [hrPD_sp]; dsimp only [rPreD]; sep_frame; exact Entails.rfl) fun rAD hcsD => ?_
  rw [hrPD_sp]
  refine reaches_forget_boxed16Self rF.x0 idPtr 1#8 (by sep_frame; exact Entails.rfl) fun hfut_ne => ?_
  have _ := hfut_ne
  rw [regs_eq_of_fields rAD
    ({ rAD with
        sp := (rb0.sp - 7408#64) + 0x10#64, x19 := sretPtr, x20 := rF.x0, x21 := rPreD.x21,
        x22 := 0#64, x23 := rPreD.x23, x24 := rPreD.x24, x25 := rPreD.x25, x26 := rPreD.x26,
        x27 := rPreD.x27, x28 := pl.atomAddr getIdentityKeyPairFutVtAtom.id,
        x29 := (rb0.sp - 7408#64) + 0x1c90#64 })
    (h19 := hcsD.x19_eq) (h20 := hcsD.x20_eq) (h21 := hcsD.x21_eq) (h22 := hcsD.x22_eq)
    (h23 := hcsD.x23_eq) (h24 := hcsD.x24_eq) (h25 := hcsD.x25_eq) (h26 := hcsD.x26_eq)
    (h27 := hcsD.x27_eq) (h28 := hcsD.x28_eq) (h29 := hcsD.x29_eq)
    (hsp := hcsD.sp_eq)]
  dsimp only [rPreD]
  rw [show StackBelow (rb0.sp - 7392#64) rem = StackBelow ((rb0.sp - 7408#64) + 0x10#64) rem
        by rw [show rb0.sp - 7392#64 = (rb0.sp - 7408#64) + 0x10#64 by bv_omega]]
  sym_steps to 0x57c
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (dealloc_no_refund_in_rt_ctx m rF.x0 16 paP saP hpl.runtime hs.runtimeCtx hm)
  have hcsDe := ‹CalleeSavedPreserved _ _›
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  have hsp48 := (split_ptsTo_48_6x64 ((rb0.sp - 7408#64) + 0x1608#64) hl48).symm
  sep_rw [Entails.of_eq (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using hsp48)]
  simp only [truncate8_zeroExtend64]; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hdst_pk hdst_sk
  dsimp only [InitiateLocals]
  sym_steps to 0x5b0; simp only [readSlice_7_0_4, leBytes32_word32_4, writeSlice_7_3]
  sym_steps to 0x5d0; simp only [leBytes32_word32_4, writeSlice_7_0]
  obtain ⟨hrep32, hrep16⟩ :=
    repack_48_32_16 (bs32 := ikTail25 ++ skHead7) (bs16 := mid16) (by simp [hl25, hl7]) hl16
  have hbs48_eq : bs48 = (ikTail25 ++ skHead7) ++ mid16 := (List.append_assoc _ _ _).symm
  rw [← hbs48_eq] at hrep32 hrep16
  sep_rw [Entails.of_eq (ok_30f_join (rb0.sp - 7408#64) hrep32)]
  refine reaches_apply_sub hdst_pk (by sep_frame; exact Entails.rfl) ?_
  have hpk_q : PublicKeyAt ((rb0.sp - 7408#64) + 0x308#64) .full ourIk.publicKey =
      (ptsToU128 ((rb0.sp - 7408#64) + 0x308#64) .full (word128OfBytesLE ourIk.publicKey.bytes.toList 0) ∗
        ptsToU128 ((rb0.sp - 7408#64) + 0x318#64) .full
          (word128OfBytesLE (ourIk.publicKey.bytes.toList.drop 16) 0)) := by
    dsimp only [PublicKeyAt]; rw [pure_eq_emp (by dsimp only [spB] at h308_64; omega), emp_sepConj]
    have hq := split32_qpair ((rb0.sp - 7408#64) + 0x308#64) .full ourIk.publicKey.bytes.toList (by simp)
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using hq
  sep_rw [Entails.of_eq hpk_q]; sym_steps to 0x5e8; sym_bind_regs rOut
  sep_rw [Entails.of_eq hpk_q.symm]; rw [hrep16]
  refine reaches_apply_sub hdst_sk (by sep_frame; exact Entails.rfl) ?_
  have hfold_idkp :
      (PublicKeyAt ((rb0.sp - 7408#64) + 0x308#64) .full ourIk.publicKey ∗
        PrivateKeyAt ((rb0.sp - 7408#64) + 0x328#64) .full ourIdSk) ⊢
      IdentityKeyPairAt ((rb0.sp - 7408#64) + 0x308#64) .full ourIk ourIdSk := by
    dsimp only [IdentityKeyPairAt, KeyPairAt]
    rw [pure_eq_emp h308_64, emp_sepConj]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    exact Entails.rfl
  refine reaches_apply_sub hfold_idkp (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 ((rb0.sp - 7408#64) + 0x78#64) _ (by sep_frame; exact Entails.rfl) ?_
  sep_rw [Entails.of_eq hsp0_split.symm]
  refine reaches_forget_u64 ((rb0.sp - 7408#64) + 0x5c0#64) _ (by sep_frame; exact Entails.rfl)
    (reaches_forget_u64 ((rb0.sp - 7408#64) + 0x5c8#64) _ (by sep_frame; exact Entails.rfl)
      (reaches_forget_u64 ((rb0.sp - 7408#64) + 0x748#64) _ (by sep_frame; exact Entails.rfl)
        (reaches_forget_u8 ((rb0.sp - 7408#64) + 0x750#64) _ (by sep_frame; exact Entails.rfl)
          (reaches_forget_ptsTo_len ((rb0.sp - 7408#64) + 0x758#64) 7 rfl
            (by sep_frame; exact Entails.rfl) ?_))))
  sep_rw [Entails.of_eq (ok_5f0_split (rb0.sp - 7408#64)).symm]
  refine reaches_forget_ptsTo_len ((rb0.sp - 7408#64) + 0x1600#64) 8 rfl
    (by sep_frame; exact Entails.rfl)
    (reaches_forget_ptsTo_len ((rb0.sp - 7408#64) + 0x1608#64) 48 hl48
      (by sep_frame; exact Entails.rfl)
      (reaches_forget_u64 ((rb0.sp - 7408#64) + 0x1638#64) _ (by sep_frame; exact Entails.rfl)
        (reaches_forget_u8 ((rb0.sp - 7408#64) + 0x1640#64) _ (by sep_frame; exact Entails.rfl)
          (reaches_forget_ptsTo_len ((rb0.sp - 7408#64) + 0x1641#64) 7 hlpad7
            (by sep_frame; exact Entails.rfl) ?_))))
  have hm348 := uninit_seg ((rb0.sp - 7408#64) + 0x348#64) [0x278, 8, 8, 8] (N := 0x290)
  have hm5f0 := uninit_seg ((rb0.sp - 7408#64) + 0x5f0#64) [0x1010, 8, 48, 8, 1, 7, 0x648] (N := 0x16a0)
  have hpa_bound : pa1 - (132608 + sops.keyPollPhys) ≤ paP := by
    (have : mallocPhysCost 16 ≤ 132608 := by decide); omega
  have hsa_bound : sa1 - (32 + sops.keyPollSlots) ≤ saP := by
    (have : mallocSlotsCost 16 ≤ 32 := by decide); omega
  rw [show StackBelow ((rb0.sp - 7408#64) + 0x10#64) rem = StackBelow (rb0.sp - 7392#64) rem
        by rw [show (rb0.sp - 7408#64) + 0x10#64 = rb0.sp - 7392#64 by bv_omega]]
  exact Reaches.mono_pre
    (by rw [hm348, hm5f0]; dsimp only [UninitSegments, InitiateLocals]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm)
    (hok paP saP rOut hpa_bound hsa_bound (by dsimp only [rOut]; bv_omega) (by dsimp only [rOut])
      (by dsimp only [rOut]) rfl rfl rfl
      rfl rfl rfl
      (by dsimp only [rOut]) (by dsimp only [rOut])
      (by dsimp only [rOut]; exact simdCsEq_of_cs (simdCsEq_of_cs hsimdP hcsD) hcsDe))

set_option maxHeartbeats 400000 in
private theorem bug34_clone_stage_5e8_to_754 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortP abortPre Keep : SepProp} {rb0 r3 : MachineRegs} {rem pa2 sa2 : Nat}
    {post : BitVec 64 → SepProp}
    (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr : BitVec 64)
    {dqR dqL dqB : Dfrac} {rName lName : List (BitVec 8)} {rDev lDev : BitVec 8}
    (baseKp : KeyPair) (bundle : PreKeyBundleData) (ourIk : IdentityKey) (ourIdSk : PrivateKey)
    (hpl : Bug34InitPlacement pl) (hctx : Bug34InitCtx pl ctx) (hm : ctx ⊢ m.Ctx)
    (hproto : CliExtProtocol onExit pl ctx m F K pops abortP)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat)
    (hrem : 1200 + m.mallocStackNeed ≤ rem)
    (hkpk_len : bundle.kyberPreKeyPublicRaw.length = 1568)
    (hopk_none : bundle.preKeyPublic = none)
    (hpa2 : 207872 ≤ pa2) (hsa2 : 32 ≤ sa2)
    (hsp : r3.sp = rb0.sp - 7392#64) (hx2 : r3.x2 = bundlePtr + 0x78#64)
    (hx8 : r3.x8 = (rb0.sp - 7408#64) + 0x298#64)
    (hx9 : r3.x9 = (rb0.sp - 7408#64) + 0x2d8#64)
    (hx10 : r3.x10 = (rb0.sp - 7408#64) + 0x308#64) (hx19 : r3.x19 = sretPtr)
    (hx22 : r3.x22 = (rb0.sp - 7408#64) + 0x80#64)
    (hx28 : r3.x28 = (rb0.sp - 7408#64) + 0x80#64)
    (hx29 : r3.x29 = (rb0.sp - 7408#64) + 0x1c90#64)
    (hv0 : r3.simd.v0 = word128OfBytesLE ourIk.publicKey.bytes.toList 0)
    (hv1 : r3.simd.v1 = word128OfBytesLE (ourIk.publicKey.bytes.toList.drop 16) 0)
    (hsimd : SimdCsEq rb0 r3)
    (hk : ∀ (kpkClonePtr : BitVec 64) (r5 : MachineRegs),
      let spB := rb0.sp - 7408#64
      let selfS := isSameAccountBool ourIk lName bundle.identityKey rName
      r5.sp = rb0.sp - 7392#64 → r5.x19 = sretPtr → r5.x20 = spB + 0x348#64 →
      r5.x21 = spB + 0x3c8#64 → r5.x22 = spB + 0x408#64 → r5.x23 = spB + 0x3e8#64 →
      r5.x29 = spB + 0x1c90#64 → SimdCsEq rb0 r5 →
      Reaches onExit (pl.atomAddr bug34InitiateAtom.id + 0x754#64)
        (ctx ∗ regsOwn r5 ∗ StackBelow (rb0.sp - 7392#64) rem ∗ ptsToUninit (spB + 0x10#64) 0x70 ∗
          InitiateLocals pl spB remotePtr localPtr sessPtr idPtr bundlePtr ∗
          InitiateParams75c m spB kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗
          ptsToUninit (spB + 0x5f0#64) 0x16a0 ∗
          CliAddressOwn m.Block remotePtr dqR rName rDev ∗
          CliAddressOwn m.Block localPtr dqL lName lDev ∗
          PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗
          m.Heap (pa2 - mallocPhysCost 1568) (sa2 - mallocSlotsCost 1568) ∗ Keep) post) :
    let spB := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr bug34InitiateAtom.id + 0x5e8#64)
      (ctx ∗ regsOwn r3 ∗ StackBelow (rb0.sp - 7392#64) rem ∗ ptsToUninit (spB + 0x10#64) 0x70 ∗
        InitiateLocals pl spB remotePtr localPtr sessPtr idPtr bundlePtr ∗
        KeyPairAt (spB + 0x298#64) .full baseKp ∗
        PublicKeyAt (spB + 0x2d8#64) .full bundle.signedPreKeyPublic ∗
        ptsToU64 (spB + 0x2f8#64) .full (bundlePtr + 0x58#64) ∗
        OptPreKeyIdAt (spB + 0x300#64) .full bundle.preKeyId ∗
        IdentityKeyPairAt (spB + 0x308#64) .full ourIk ourIdSk ∗
        ptsToUninit (spB + 0x348#64) 0x290 ∗
        ptsToUninit (spB + 0x5f0#64) 0x16a0 ∗
        CliAddressOwn m.Block remotePtr dqR rName rDev ∗
        CliAddressOwn m.Block localPtr dqL lName lDev ∗
        PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗
        m.Heap pa2 sa2 ∗ Keep) post := by
  have _ := hctx.initiate
  have _ := hpl.no_veneers bug34InitiateAtom.id 0x64c
  have _ := hpl.no_veneers bug34InitiateAtom.id 0x658
  have _ := hpl.no_veneers bug34InitiateAtom.id 0x66c
  have _ := hpl.no_veneers bug34InitiateAtom.id 0x684
  have _ := hsp0; have _ := hf_le; have _ := hrem
  intro spB
  sep_rw [Entails.of_eq (spB_5f0_split spB)]
  dsimp only [KeyPairAt, IdentityKeyPairAt, IdentityKeyAt, PublicKeyAt, PrivateKeyAt]
  sym_open_inv as ⟨h298_64, h298_pub, h298_priv, h2d8_32, h308_64, h308_pub, h308_priv⟩
  sep_rw [Entails.of_eq (split32_qpair (spB + 0x298#64) .full baseKp.publicKey.bytes.toList (by simp))]
  sep_rw [Entails.of_eq (split32_qpair ((spB + 0x298#64) + 32#64) .full baseKp.privateKey.bytes.toList (by simp))]
  sep_rw [Entails.of_eq (split32_qpair (spB + 0x2d8#64) .full bundle.signedPreKeyPublic.bytes.toList (by simp))]
  sep_rw [Entails.of_eq (split32_qpair ((spB + 0x308#64) + 32#64) .full ourIdSk.bytes.toList (by simp))]
  refine reaches_apply_sub (preKeyBundle_ik_kpk m.Block bundlePtr dqB bundle)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub (rustBoxSlice_1568_lens m.Block (bundlePtr + 0x58#64) dqB hkpk_len)
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨kpkSrcPtr, hkpk_ne, hkpk_bnd⟩; have _ := hkpk_ne; have _ := hkpk_bnd
  have hunf_ik : IdentityKeyAt (bundlePtr + 0x78#64) dqB bundle.identityKey ⊢
      ⌜(bundlePtr + 0x78#64).toNat + 32 ≤ 2 ^ 64⌝ ∗
      ptsToU128 (bundlePtr + 0x78#64) dqB (word128OfBytesLE bundle.identityKey.publicKey.bytes.toList 0) ∗
      ptsToU128 ((bundlePtr + 0x78#64) + 16#64) dqB
        (word128OfBytesLE (bundle.identityKey.publicKey.bytes.toList.drop 16) 0) := by
    dsimp only [IdentityKeyAt, PublicKeyAt]
    rw [split32_qpair (bundlePtr + 0x78#64) dqB bundle.identityKey.publicKey.bytes.toList (by simp)]
    exact Entails.rfl
  refine reaches_apply_sub hunf_ik (by sep_frame; exact Entails.rfl) ?_; sym_open_inv as ⟨hik_bnd⟩
  have hsp_eq : rb0.sp - 7392#64 = spB + 0x10#64 := by dsimp only [spB]; bv_omega
  let r3' : MachineRegs :=
    { r3 with
        sp := spB + 0x10#64, x2 := bundlePtr + 0x78#64, x8 := spB + 0x298#64,
        x9 := spB + 0x2d8#64, x10 := spB + 0x308#64, x19 := sretPtr, x22 := spB + 0x80#64,
        x28 := spB + 0x80#64, x29 := spB + 0x1c90#64,
        simd :=
          { r3.simd with
              v0 := word128OfBytesLE ourIk.publicKey.bytes.toList 0,
              v1 := word128OfBytesLE (ourIk.publicKey.bytes.toList.drop 16) 0 } }
  have hr3 : r3 = r3' := by
    have hsp' : r3.sp = spB + 0x10#64 := hsp.trans hsp_eq
    clear hsp
    cases r3 with
    | mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ simd =>
      cases simd; dsimp only [r3'] at *; subst_vars; rfl
  rw [hr3, show StackBelow (rb0.sp - 7392#64) rem = StackBelow (spB + 0x10#64) rem by rw [hsp_eq]]
  dsimp only [r3', spB, InitiateLocals]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_steps to 0x64c; (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (rust_no_alloc_shim_in_runtime_ctx hpl.runtime hs.runtimeCtx)
  have hcsS := ‹CalleeSavedPreserved _ _›
  (apply reaches_clean_ctx ctx; (case h => infer_instance)); sym_steps to 0x658
  have hpa_1568 : mallocPhysCost 1568 ≤ pa2 :=
    Nat.le_trans (by decide : mallocPhysCost 1568 ≤ 207872) hpa2
  have hsa_1568 : mallocSlotsCost 1568 ≤ sa2 :=
    Nat.le_trans (by decide : mallocSlotsCost 1568 ≤ 32) hsa2
  have hpure_al : 1 ≤ (1568#64 : BitVec 64).toNat ∧ (1568#64 : BitVec 64).toNat ≤ MAX_MALLOC_REQ ∧
      (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤ 16 ∧
      (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤ (1568#64 : BitVec 64).toNat ∧
      mallocPhysCost (1568#64 : BitVec 64).toNat ≤ pa2 ∧
      mallocSlotsCost (1568#64 : BitVec 64).toNat ≤ sa2 :=
    ⟨by decide, by decide, by decide, by decide, hpa_1568, hsa_1568⟩
  have _ := hpa_1568; have _ := hsa_1568
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (rust_alloc_in_runtime_ctx m pa2 sa2 hpl.runtime hs.runtimeCtx hm)
  have hcsA := ‹CalleeSavedPreserved _ _›
  sym_open_inv as ⟨hkpk_cne, _, _, hkpk_cbnd⟩
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_branch hcz
  · exact False.elim (hkpk_cne (beq_iff_eq.mp hcz))
  · sym_steps to 0x66c; sym_bind_regs rMc
    let kpkClonePtr := rMc.x0
    have hdst_mc : rMc.x0.toNat + (BitVec.ofNat 64 bundle.kyberPreKeyPublicRaw.length).toNat ≤ 2 ^ 64 := by
      simp [hkpk_len]; omega
    have hsrc_mc : rMc.x1.toNat + (BitVec.ofNat 64 bundle.kyberPreKeyPublicRaw.length).toNat ≤ 2 ^ 64 := by
      dsimp only [rMc]; simp [hkpk_len]; omega
    have hlen_mc : bundle.kyberPreKeyPublicRaw.length =
        (BitVec.ofNat 64 bundle.kyberPreKeyPublicRaw.length).toNat := by simp [hkpk_len]
    rw [regs_eq_of_fields rMc { rMc with x2 := BitVec.ofNat 64 bundle.kyberPreKeyPublicRaw.length }
      (h2 := by dsimp only [rMc]; rw [hkpk_len])]
    (apply reaches_clean_ctx ctx; (case h => infer_instance))
    sym_call (memcpy_uninit_ctx_ok dqB bundle.kyberPreKeyPublicRaw hpl.sym_memcpy hctx.memcpy)
    have hcsM := ‹CalleeSavedPreserved _ _›
    have hq_ik := (split32_qpair (bundlePtr + 0x78#64) dqB bundle.identityKey.publicKey.bytes.toList (by simp)).symm
    sep_rw [Entails.of_eq (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using hq_ik)]
    have hfold_ik_src : ptsTo (bundlePtr + 0x78#64) dqB bundle.identityKey.publicKey.bytes.toList ⊢
        IdentityKeyAt (bundlePtr + 0x78#64) dqB bundle.identityKey := by
      dsimp only [IdentityKeyAt, PublicKeyAt]; rw [pure_eq_emp hik_bnd, emp_sepConj]; exact Entails.rfl
    have hfold_ourIk : ptsTo ((rb0.sp - 7408#64) + 0x308#64) .full ourIk.publicKey.bytes.toList ⊢
        IdentityKeyAt ((rb0.sp - 7408#64) + 0x308#64) .full ourIk := by
      dsimp only [IdentityKeyAt, PublicKeyAt]; rw [pure_eq_emp h308_pub, emp_sepConj]; exact Entails.rfl
    refine reaches_apply_sub hfold_ik_src (by sep_frame; exact Entails.rfl)
      (reaches_apply_sub hfold_ourIk (by sep_frame; exact Entails.rfl)
        (reaches_apply_sub (sepImp_mp_swap
            (ptsToU64 (bundlePtr + 0x58#64) dqB kpkSrcPtr ∗
              ptsToU64 ((bundlePtr + 0x58#64) + 8#64) dqB 1568#64 ∗
              ptsTo kpkSrcPtr dqB bundle.kyberPreKeyPublicRaw)
            (RustBoxSliceOwn m.Block (bundlePtr + 0x58#64) dqB bundle.kyberPreKeyPublicRaw))
          (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl)
          (reaches_apply_sub (cliAddressOwn_to_protocolAddressOwn m.Block localPtr dqL lName lDev)
            (by sep_frame; exact Entails.rfl) ?_)))
    sym_open_inv as ⟨lDev32, hlDev32⟩
    refine reaches_apply_sub (cliAddressOwn_to_protocolAddressOwn m.Block remotePtr dqR rName rDev)
      (by sep_frame; exact Entails.rfl) ?_
    sym_open_inv as ⟨rDev32, hrDev32⟩
    (apply reaches_clean_ctx ctx; (case h => infer_instance)); sym_steps to 0x684
    (apply reaches_clean_ctx ctx; (case h => infer_instance))
    sym_call (hproto.identity_key_same_account_ok ((rb0.sp - 7408#64) + 0x308#64) localPtr
      (bundlePtr + 0x78#64) remotePtr .full dqL dqB dqR ourIk lName lDev32
      bundle.identityKey rName rDev32)
    have hcsI := ‹CalleeSavedPreserved _ _›; sym_open_inv as ⟨hsame_x0⟩
    refine reaches_apply_sub (hlDev32 ▸ protocolAddressOwn_to_cliAddressOwn m.Block localPtr dqL lName lDev32)
      (by sep_frame; exact Entails.rfl)
      (reaches_apply_sub (hrDev32 ▸ protocolAddressOwn_to_cliAddressOwn m.Block remotePtr dqR rName rDev32)
        (by sep_frame; exact Entails.rfl)
        (reaches_apply_sub (sepImp_mp_swap
            (RustBoxSliceOwn m.Block (bundlePtr + 0x58#64) dqB bundle.kyberPreKeyPublicRaw ∗
              IdentityKeyAt (bundlePtr + 0x78#64) dqB bundle.identityKey)
            (PreKeyBundleOwn m.Block bundlePtr dqB bundle))
          (by sep_frame; exact Entails.rfl)
          (cleanup_684 (rb0.sp - 7408#64) baseKp bundle.signedPreKeyPublic ourIk ourIdSk
            (bundlePtr + 0x58#64) h298_64 h298_pub h298_priv (by sep_frame; exact Entails.rfl) ?_)))
    have h308_sp := uninit_seg ((rb0.sp - 7408#64) + 0x308#64)
      [0x40, 32, 32, 32, 32, 32, 32, 32, 8, 8, 1, 32, 1, 0x17e] (N := 0x2d0)
    dsimp only [UninitSegments] at h308_sp; simp only [BitVec.add_assoc, BitVec.reduceAdd] at h308_sp
    sep_rw [Entails.of_eq h308_sp]
    refine reaches_apply_sub (preKeyBundle_opk m.Block bundlePtr dqB bundle)
      (by sep_frame; exact Entails.rfl) ?_
    have hopk_open : OptPublicKeyAt (bundlePtr + 0x9c#64) dqB bundle.preKeyPublic ⊢
        (sepExists fun tail32 =>
          ⌜(bundlePtr + 0x9c#64).toNat + 33 ≤ 2 ^ 64 ∧ tail32.length = 32⌝ ∗
            ptsToU8 (bundlePtr + 0x9c#64) dqB 0#8 ∗ ptsTo (bundlePtr + 0x9d#64) dqB tail32) := by
      rw [hopk_none]; dsimp only [OptPublicKeyAt]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
    refine reaches_apply_sub hopk_open (by sep_frame; exact Entails.rfl) ?_
    sym_open_inv as ⟨tail32, hopk_bnd, hl32⟩
    refine reaches_materialize_uninit ((rb0.sp - 7408#64) + 0x439#64) 32
      (by sep_frame; exact Entails.rfl) fun dst32 hdst32 => ?_
    let selfS := isSameAccountBool ourIk lName bundle.identityKey rName
    sym_bind_regs rAfterI
    rw [regs_eq_of_fields rAfterI { rAfterI with x0 := if selfS then 1#64 else 0#64 }
      (h0 := hsame_x0)]
    sym_steps to 0x754
    rw [show BitVec.truncate 8 (if selfS then 1#64 else 0#64 : BitVec 64) =
      if selfS then 1#8 else 0#8 by cases selfS <;> rfl]
    sym_bind_regs rOut
    have hopk_dst : (ptsToU8 ((rb0.sp - 7408#64) + 0x438#64) .full 0#8 ∗
        ptsTo ((rb0.sp - 7408#64) + 0x439#64) .full dst32) ⊢
        OptPublicKeyAt ((rb0.sp - 7408#64) + 0x438#64) .full bundle.preKeyPublic := by
      rw [hopk_none]; dsimp only [OptPublicKeyAt]
      refine Entails.trans ?_ (sepExists_intro _ dst32)
      rw [pure_eq_emp ⟨by bv_omega, hdst32⟩, emp_sepConj,
        show ((rb0.sp - 7408#64) + 0x438#64) + 1#64 = (rb0.sp - 7408#64) + 0x439#64 by bv_omega]
      exact Entails.rfl
    have hopk_src : (ptsToU8 (bundlePtr + 0x9c#64) dqB 0#8 ∗
        ptsTo (bundlePtr + 0x9d#64) dqB tail32) ⊢
        OptPublicKeyAt (bundlePtr + 0x9c#64) dqB bundle.preKeyPublic := by
      rw [hopk_none]; dsimp only [OptPublicKeyAt]
      refine Entails.trans ?_ (sepExists_intro _ tail32)
      rw [pure_eq_emp ⟨hopk_bnd, hl32⟩, emp_sepConj]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
      exact Entails.rfl
    refine reset_5f0_16a0 (rb0.sp - 7408#64) (by sep_frame; exact Entails.rfl)
      (reaches_apply_sub hopk_dst (by sep_frame; exact Entails.rfl)
        (reaches_apply_sub hopk_src (by sep_frame; exact Entails.rfl)
          (reaches_apply_sub (sepImp_mp_swap
              (OptPublicKeyAt (bundlePtr + 0x9c#64) dqB bundle.preKeyPublic)
              (PreKeyBundleOwn m.Block bundlePtr dqB bundle))
            (by sep_frame; exact Entails.rfl)
            (reaches_apply_sub (fold_params75c m (rb0.sp - 7408#64) kpkClonePtr baseKp bundle
                ourIk ourIdSk selfS (by bv_omega) hkpk_cne (by dsimp only [kpkClonePtr, rMc]; omega))
              (by sep_frame; exact Entails.rfl) ?_))))
    rw [show StackBelow ((rb0.sp - 7408#64) + 0x10#64) rem = StackBelow (rb0.sp - 7392#64) rem
          by rw [show (rb0.sp - 7408#64) + 0x10#64 = rb0.sp - 7392#64 by bv_omega]]
    exact Reaches.mono_pre (by dsimp only [InitiateLocals]; sep_perm)
      (hk kpkClonePtr rOut (by dsimp only [rOut]; bv_omega) rfl rfl rfl rfl rfl rfl
        (simdCsEq_v8_15 (simdCsEq_of_cs (simdCsEq_of_cs (simdCsEq_of_cs (simdCsEq_of_cs hsimd hcsS) hcsA) hcsM) hcsI)))

set_option maxHeartbeats 400000 in
/-- Combined happy-path Step 1 (`0x3b4..0x754`) for Bug34's mutated `initiate`. -/
theorem bug34_step1_3b4_to_754 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortP abortPre Keep : SepProp} {rb0 r1 : MachineRegs} {rem pa1 sa1 : Nat}
    {post : BitVec 64 → SepProp}
    (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr nextPtr : BitVec 64)
    {dqR dqL dqB dqOwn dqFs dqTape : Dfrac} {entries : FsPath → Option FsEntry}
    {rName lName : List (BitVec 8)} {rDev lDev : BitVec 8} {chIdOwn : DirChanges}
    (bundle : PreKeyBundleData) (tape0 : List (BitVec 8))
    (ourIk : IdentityKey) (ourIdSk : PrivateKey)
    (hpl : Bug34InitPlacement pl) (hctx : Bug34InitCtx pl ctx) (hm : ctx ⊢ m.Ctx)
    (hproto : CliExtProtocol onExit pl ctx m F K pops abortP)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat)
    (hrem : 1200 + m.mallocStackNeed + m.freeStackNeed + pops.callStack + sops.pollStack ≤ rem)
    (hkpk_len : bundle.kyberPreKeyPublicRaw.length = 1568)
    (hopk_none : bundle.preKeyPublic = none)
    (hv_idkp : DirValidRead entries [] chIdOwn idKeyPairFileBytes)
    (hidkp : evalGetIdentityKeyPair entries chIdOwn = some (ourIk, ourIdSk))
    (hpa1 : 340480 + sops.keyPollPhys ≤ pa1) (hsa1 : 64 + sops.keyPollSlots ≤ sa1)
    (hsp : r1.sp = rb0.sp - 7392#64) (hx0 : r1.x0 = (rb0.sp - 7408#64) + 0x1600#64)
    (hx1 : r1.x1 = 32#64) (hx19 : r1.x19 = sretPtr)
    (hx21 : r1.x21 = (rb0.sp - 7408#64) + 0x298#64)
    (hx28 : r1.x28 = (rb0.sp - 7408#64) + 0x80#64)
    (hx29 : r1.x29 = (rb0.sp - 7408#64) + 0x1c90#64) (hsimd : SimdCsEq rb0 r1)
    (hok : ∀ (kpkClonePtr : BitVec 64) pa3 sa3 (r5 : MachineRegs),
      let spB := rb0.sp - 7408#64
      let baseKp := initKeyPairFromRaw32 (coinsDraw tape0 32).1 (coinsDraw_fst_length tape0 32)
      let np1 := nextPtr + BitVec.ofNat 64 (min tape0.length 32)
      let tape1 := tape0.drop 32
      let selfS := isSameAccountBool ourIk lName bundle.identityKey rName
      pa1 - (340480 + sops.keyPollPhys) ≤ pa3 → sa1 - (64 + sops.keyPollSlots) ≤ sa3 →
      r5.sp = rb0.sp - 7392#64 → r5.x19 = sretPtr → r5.x20 = spB + 0x348#64 →
      r5.x21 = spB + 0x3c8#64 → r5.x22 = spB + 0x408#64 → r5.x23 = spB + 0x3e8#64 →
      r5.x29 = spB + 0x1c90#64 → SimdCsEq rb0 r5 →
      Reaches onExit (pl.atomAddr bug34InitiateAtom.id + 0x754#64)
        (ctx ∗ regsOwn r5 ∗ StackBelow (rb0.sp - 7392#64) rem ∗ ptsToUninit (spB + 0x10#64) 0x70 ∗
          InitiateLocals pl spB remotePtr localPtr sessPtr idPtr bundlePtr ∗
          InitiateParams75c m spB kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗
          ptsToUninit (spB + 0x5f0#64) 0x16a0 ∗
          CliAddressOwn m.Block remotePtr dqR rName rDev ∗
          CliAddressOwn m.Block localPtr dqL lName lDev ∗
          DirOwn m.Block idPtr 1#64 0 dqOwn chIdOwn ∗
          PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗
          CoinsState pl dqTape np1 tape1 ∗ openatCap ∗ fsEntries dqFs entries ∗
          m.Heap pa3 sa3 ∗ Keep) post) :
    let spB := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr bug34InitiateAtom.id + 0x3b4#64)
      (ctx ∗ regsOwn r1 ∗ StackBelow (rb0.sp - 7392#64) rem ∗ ptsToUninit (spB + 0x10#64) 0x70 ∗
        InitiateLocals pl spB remotePtr localPtr sessPtr idPtr bundlePtr ∗
        ptsToUninit (spB + 0x298#64) 0x340 ∗ ptsToUninit (spB + 0x5f0#64) 0x16a0 ∗
        CliAddressOwn m.Block remotePtr dqR rName rDev ∗
        CliAddressOwn m.Block localPtr dqL lName lDev ∗
        DirOwn m.Block idPtr 1#64 0 dqOwn chIdOwn ∗
        PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗
        CoinsState pl dqTape nextPtr tape0 ∗ openatCap ∗ fsEntries dqFs entries ∗
        m.Heap pa1 sa1 ∗ Keep) post := by
  exact reaches_mono_pre'
    (bug34_base_kp_3b4_to_43c (rem := rem) (dqB := dqB) (dqTape := dqTape)
      (Keep := ptsToUninit ((rb0.sp - 7408#64) + 0x10#64) 0x70 ∗
        CliAddressOwn m.Block remotePtr dqR rName rDev ∗
        CliAddressOwn m.Block localPtr dqL lName lDev ∗
        DirOwn m.Block idPtr 1#64 0 dqOwn chIdOwn ∗
        openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa1 sa1 ∗ Keep)
      sretPtr remotePtr localPtr sessPtr idPtr bundlePtr nextPtr
      bundle tape0 hpl hctx hproto hsp0 hf_le (by omega) hsp hx0 hx1 hx19 hx21 hx28 hx29 hsimd
      fun r2 hsp2 hx0_2 hx8_2 hx19_2 hx20_2 hx21_2 hx29_2 hsimd2 =>
        reaches_mono_pre'
          (bug34_idkp_43c_to_5e8 (rem := rem) (pa1 := pa1) (sa1 := sa1) (dqOwn := dqOwn) (dqFs := dqFs)
            (Keep := CliAddressOwn m.Block remotePtr dqR rName rDev ∗
              CliAddressOwn m.Block localPtr dqL lName lDev ∗
              PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗
              CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (min tape0.length 32))
                (tape0.drop 32) ∗ Keep)
            sretPtr remotePtr localPtr sessPtr idPtr bundlePtr
            (initKeyPairFromRaw32 (coinsDraw tape0 32).1 (coinsDraw_fst_length tape0 32))
            bundle ourIk ourIdSk hpl hctx hm hs hsp0 hf_le (by omega) hv_idkp hidkp
            (by omega) (by omega) hsp2 hx0_2 hx8_2 hx19_2 hx20_2 hx21_2 hx29_2 hsimd2
            fun pa2 sa2 r3 hpa2 hsa2 hsp3 hx2_3 hx8_3 hx9_3 hx10_3 hx19_3 hx22_3 hx28_3 hx29_3
                hv0_3 hv1_3 hsimd3 =>
              reaches_mono_pre'
                (bug34_clone_stage_5e8_to_754 (rem := rem) (pa2 := pa2) (sa2 := sa2)
                  (dqR := dqR) (dqL := dqL) (dqB := dqB) (rName := rName) (lName := lName)
                  (rDev := rDev) (lDev := lDev)
                  (Keep := DirOwn m.Block idPtr 1#64 0 dqOwn chIdOwn ∗
                    CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (min tape0.length 32))
                      (tape0.drop 32) ∗ openatCap ∗ fsEntries dqFs entries ∗ Keep)
                  sretPtr remotePtr localPtr sessPtr idPtr bundlePtr
                  (initKeyPairFromRaw32 (coinsDraw tape0 32).1 (coinsDraw_fst_length tape0 32))
                  bundle ourIk ourIdSk hpl hctx hm hproto hs hsp0 hf_le (by omega)
                  hkpk_len hopk_none (by omega) (by omega)
                  hsp3 hx2_3 hx8_3 hx9_3 hx10_3 hx19_3 hx22_3 hx28_3 hx29_3 hv0_3 hv1_3 hsimd3
                  fun kpkClonePtr r5 hsp5 hx19_5 hx20_5 hx21_5 hx22_5 hx23_5 hx29_5 hsimd5 =>
                    Reaches.mono_pre (by sep_perm)
                      (hok kpkClonePtr (pa2 - mallocPhysCost 1568) (sa2 - mallocSlotsCost 1568) r5
                        (by (have : mallocPhysCost 1568 ≤ 207872 := by decide); omega)
                        (by (have : mallocSlotsCost 1568 ≤ 32 := by decide); omega)
                        hsp5 hx19_5 hx20_5 hx21_5 hx22_5 hx23_5 hx29_5 hsimd5))
                (by sep_perm))
          (by sep_perm))
    (by sep_perm)

/-! ## 3. Step 2 (`0x754..0xb60`): `secBuf` Alloc & `dh1..dh3` (`opk = none`) -/

set_option maxHeartbeats 400000 in
/-- Happy-path Step 2 (`0x754..0xb60`) for Bug34's mutated `initiate` (`opk = none`). -/
theorem bug34_step2_754_to_b60 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortP abortPre Keep : SepProp} {rb0 r5 : MachineRegs} {rem pa2 sa2 : Nat}
    {post : BitVec 64 → SepProp}
    (sretPtr kpkClonePtr : BitVec 64)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (baseKp : KeyPair)
    (bundle : PreKeyBundleData) (selfS : Bool)
    (hpl : Bug34InitPlacement pl) (hctx : Bug34InitCtx pl ctx) (hm : ctx ⊢ m.Ctx)
    (hproto : CliExtProtocol onExit pl ctx m F K pops abortP)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat)
    (hrem : 4256 + m.mallocStackNeed + m.freeStackNeed + pops.callStack ≤ rem)
    (hopk_none : bundle.preKeyPublic = none)
    (hdh1 : ((x25519Ref ourIdSk.bytes bundle.signedPreKeyPublic.bytes).toList ==
      List.replicate 32 0#8) = false)
    (hdh2 : ((x25519Ref baseKp.privateKey.bytes bundle.identityKey.publicKey.bytes).toList ==
      List.replicate 32 0#8) = false)
    (hdh3 : ((x25519Ref baseKp.privateKey.bytes bundle.signedPreKeyPublic.bytes).toList ==
      List.replicate 32 0#8) = false)
    (hpa2 : 1039360 ≤ pa2) (hsa2 : 160 ≤ sa2)
    (hsp : r5.sp = rb0.sp - 7392#64) (hx19 : r5.x19 = sretPtr)
    (hx20 : r5.x20 = (rb0.sp - 7408#64) + 0x348#64)
    (hx21 : r5.x21 = (rb0.sp - 7408#64) + 0x3c8#64)
    (hx22 : r5.x22 = (rb0.sp - 7408#64) + 0x408#64)
    (hx23 : r5.x23 = (rb0.sp - 7408#64) + 0x3e8#64)
    (hx29 : r5.x29 = (rb0.sp - 7408#64) + 0x1c90#64) (hsimd : SimdCsEq rb0 r5)
    (hok : ∀ (secBuf : BitVec 64) pa4 sa4 (r7 : MachineRegs),
      let spB := rb0.sp - 7408#64
      let dh1 := (x25519Ref ourIdSk.bytes bundle.signedPreKeyPublic.bytes).toList
      let dh2 := (x25519Ref baseKp.privateKey.bytes bundle.identityKey.publicKey.bytes).toList
      let dh3 := (x25519Ref baseKp.privateKey.bytes bundle.signedPreKeyPublic.bytes).toList
      secBuf ≠ 0#64 → secBuf.toNat + 192 ≤ 2 ^ 64 →
      pa2 - 1039360 ≤ pa4 → sa2 - 160 ≤ sa4 →
      r7.sp = rb0.sp - 7392#64 → r7.x19 = sretPtr →
      r7.x20 = spB + 0x348#64 → r7.x21 = spB + 0x3c8#64 →
      r7.x22 = spB + 0x408#64 → r7.x29 = spB + 0x1c90#64 → SimdCsEq rb0 r7 →
      Reaches onExit (pl.atomAddr bug34InitiateAtom.id + 0xb60#64)
        (ctx ∗ regsOwn r7 ∗ StackBelow (rb0.sp - 7392#64) rem ∗
          InitiateParams75c m spB kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗
          ptsToUninit (spB + 0x5f0#64) 0x1670 ∗
          ptsTo (spB + 0x1c60#64) .full (leBytes64 192#64 ++ leBytes64 secBuf) ∗
          ptsToU64 (spB + 0x1c70#64) .full 128#64 ∗ ptsToUninit (spB + 0x1c78#64) 0x18 ∗
          ptsTo secBuf .full (List.replicate 32 0xff#8 ++ dh1 ++ dh2 ++ dh3) ∗
          ptsToUninit (secBuf + 128#64) 64 ∗ m.Block secBuf 192 ∗
          m.Heap pa4 sa4 ∗ Keep) post) :
    let spB := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr bug34InitiateAtom.id + 0x754#64)
      (ctx ∗ regsOwn r5 ∗ StackBelow (rb0.sp - 7392#64) rem ∗
        InitiateParams75c m spB kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗
        ptsToUninit (spB + 0x5f0#64) 0x16a0 ∗ m.Heap pa2 sa2 ∗ Keep) post := by
  have _ := hctx.initiate
  have _ := hpl.no_veneers bug34InitiateAtom.id 0x754
  have _ := hpl.no_veneers bug34InitiateAtom.id 0x760
  have _ := hpl.no_veneers bug34InitiateAtom.id 0x798
  have _ := hpl.no_veneers bug34InitiateAtom.id 0x7f8
  have _ := hpl.no_veneers bug34InitiateAtom.id 0x810
  have _ := hpl.no_veneers bug34InitiateAtom.id 0x870
  have _ := hpl.no_veneers bug34InitiateAtom.id 0x8d4
  have _ := hpl.no_veneers bug34InitiateAtom.id 0x8ec
  have _ := hpl.no_veneers bug34InitiateAtom.id 0x96c
  have _ := hpl.no_veneers bug34InitiateAtom.id 0x9d4
  have _ := hpl.no_veneers bug34InitiateAtom.id 0x9ec
  have _ := hsp0; have _ := hf_le; have _ := hrem
  intro spB
  have hc192 : mallocPhysCost 192 ≤ 207872 ∧ mallocSlotsCost 192 ≤ 32 := by decide
  have hc32 : mallocPhysCost 32 ≤ 207872 ∧ mallocSlotsCost 32 ≤ 32 := by decide
  have h5f0_sp := uninit_seg (spB + 0x5f0#64) [0x3b0, 32, 0xc40, 24, 0x648, 16, 8, 0x18] (N := 0x16a0)
  dsimp only [UninitSegments] at h5f0_sp; simp only [BitVec.add_assoc, BitVec.reduceAdd] at h5f0_sp
  sep_rw [Entails.of_eq h5f0_sp]
  refine reaches_apply_sub (params75c_dh_lens m spB kpkClonePtr ourIk ourIdSk baseKp bundle selfS)
    (by sep_frame; exact Entails.rfl) ?_
  have hsp_eq : rb0.sp - 7392#64 = spB + 0x10#64 := by dsimp only [spB]; bv_omega
  rw [regs_eq_of_fields r5
    ({ r5 with
        sp := spB + 0x10#64, x19 := sretPtr, x20 := spB + 0x348#64, x21 := spB + 0x3c8#64,
        x22 := spB + 0x408#64, x23 := spB + 0x3e8#64, x29 := spB + 0x1c90#64 })
    (h19 := hx19) (h20 := hx20) (h21 := hx21) (h22 := hx22) (h23 := hx23) (h29 := hx29)
    (hsp := hsp.trans hsp_eq), hsp_eq]
  dsimp only [spB]; (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (rust_no_alloc_shim_in_runtime_ctx hpl.runtime hs.runtimeCtx)
  have hcsS := ‹CalleeSavedPreserved _ _›
  (apply reaches_clean_ctx ctx; (case h => infer_instance)); sym_steps to 0x760
  have hpure_al : 1 ≤ (192#64 : BitVec 64).toNat ∧ (192#64 : BitVec 64).toNat ≤ MAX_MALLOC_REQ ∧
      (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤ 16 ∧
      (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤ (192#64 : BitVec 64).toNat ∧
      mallocPhysCost (192#64 : BitVec 64).toNat ≤ pa2 ∧
      mallocSlotsCost (192#64 : BitVec 64).toNat ≤ sa2 :=
    ⟨by decide, by decide, by decide, by decide, Nat.le_trans hc192.1 (by omega),
     Nat.le_trans hc192.2 (by omega)⟩
  have _ := hpure_al
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (rust_alloc_in_runtime_ctx m pa2 sa2 hpl.runtime hs.runtimeCtx hm)
  have hcsA := ‹CalleeSavedPreserved _ _›
  sym_open_inv as ⟨hsec_ne, _, _, hsec_bnd⟩
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_branch hcz
  · exact False.elim (hsec_ne (beq_iff_eq.mp hcz))
  · sym_bind_regs rA; let secBuf := rA.x0
    have hsec_sp := uninit_seg secBuf [32, 32, 32, 32, 64] (N := 192)
    dsimp only [UninitSegments] at hsec_sp; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hsec_sp
    sep_rw [Entails.of_eq hsec_sp]; sym_steps to 0x798
    have hff : ∀ v : BitVec 128, v = BitVec.allOnes 128 →
        leBytes128 v ++ leBytes128 v = List.replicate 32 0xff#8 := by rintro _ rfl; decide
    rw [hff _ (by decide), show (BitVec.zeroExtend 64 (BitVec.truncate 32 192#64)).toNat = 192 from rfl]
    have hpaA_ge : pa2 - 207872 ≤ pa2 - mallocPhysCost 192 := Nat.sub_le_sub_left hc192.1 pa2
    have hsaA_ge : sa2 - 32 ≤ sa2 - mallocSlotsCost 192 := Nat.sub_le_sub_left hc192.2 sa2
    generalize hpaA_eq : pa2 - mallocPhysCost 192 = paA at hpaA_ge ⊢
    generalize hsaA_eq : sa2 - mallocSlotsCost 192 = saA at hsaA_ge ⊢
    clear hpure_al hpaA_eq hsaA_eq
    have hsimdA : SimdCsEq rb0 _ := simdCsEq_v8_15 (simdCsEq_of_cs (simdCsEq_of_cs hsimd hcsS) hcsA)
    -- DH1
    (apply reaches_clean_ctx ctx; (case h => infer_instance))
    sym_call (hproto.private_key_calc_agr_ok ((rb0.sp - 7408#64) + 0x1600#64)
      ((rb0.sp - 7408#64) + 0x368#64) ((rb0.sp - 7408#64) + 0x3e8#64) .full .full
      ourIdSk bundle.signedPreKeyPublic paA saA)
    have hcs1 := ‹CalleeSavedPreserved _ _›
    let dh1 := (x25519Ref ourIdSk.bytes bundle.signedPreKeyPublic.bytes).toList
    have hl1len : dh1.length = 32 := List.Vector.toList_length _
    refine reaches_apply_sub (curveAgr_ok_open m.Heap m.Block paA saA
        ((rb0.sp - 7408#64) + 0x1600#64) ourIdSk bundle.signedPreKeyPublic hdh1)
      (by sep_frame; exact Entails.rfl) ?_
    sym_open_inv as ⟨dh1Ptr, hdh1_ne, hdh1_bnd⟩; have _ := hdh1_ne; have _ := hdh1_bnd
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    (apply reaches_clean_ctx ctx; (case h => infer_instance))
    sym_steps to 0x7f8; sym_bind_regs rM1
    have _ : rM1.x0.toNat + (BitVec.ofNat 64 dh1.length).toNat ≤ 2 ^ 64 := by
      rw [hl1len]; change rM1.x0.toNat + 32 ≤ 2 ^ 64; dsimp only [rM1]; bv_omega
    have _ : rM1.x1.toNat + (BitVec.ofNat 64 dh1.length).toNat ≤ 2 ^ 64 := by
      rw [hl1len]; change rM1.x1.toNat + 32 ≤ 2 ^ 64; dsimp only [rM1]; omega
    have _ : dh1.length = (BitVec.ofNat 64 dh1.length).toNat := by rw [hl1len]; rfl
    rw [regs_eq_of_fields rM1 { rM1 with x2 := BitVec.ofNat 64 dh1.length } (h2 := by rw [hl1len])]
    (apply reaches_clean_ctx ctx; (case h => infer_instance))
    sym_call (memcpy_uninit_ctx_ok .full dh1 hpl.sym_memcpy hctx.memcpy)
    have hcsM1 := ‹CalleeSavedPreserved _ _›
    (apply reaches_clean_ctx ctx; (case h => infer_instance)); sym_steps to 0x810
    refine reaches_forget_ptsTo_len dh1Ptr 32 (bs := dh1) hl1len
      (by sep_frame; exact Entails.rfl) ?_
    have hpaB_ge : paA - 207872 ≤ paA - mallocPhysCost 32 := Nat.sub_le_sub_left hc32.1 paA
    have hsaB_ge : saA - 32 ≤ saA - mallocSlotsCost 32 := Nat.sub_le_sub_left hc32.2 saA
    generalize hpaB_eq : paA - mallocPhysCost 32 = paB at hpaB_ge ⊢
    generalize hsaB_eq : saA - mallocSlotsCost 32 = saB at hsaB_ge ⊢
    clear hpaB_eq hsaB_eq
    (apply reaches_clean_ctx ctx; (case h => infer_instance))
    sym_call (dealloc_no_refund_in_rt_ctx m dh1Ptr 32 paB saB hpl.runtime hs.runtimeCtx hm)
    have hcsD1 := ‹CalleeSavedPreserved _ _›
    refine reaches_forget_1600 (p := (rb0.sp - 7408#64) + 0x1600#64)
      (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    sep_rw [Entails.of_eq (ptsTo_append_len secBuf (List.replicate 32 0xff#8) dh1 32 rfl (by simp [hl1len]))]
    (apply reaches_clean_ctx ctx; (case h => infer_instance)); sym_steps to 0x84c
    -- DH2
    refine reaches_apply_sub (show PrivateKeyAt ((rb0.sp - 7408#64) + 0x3a8#64) .full baseKp.privateKey ⊢
        ⌜((rb0.sp - 7408#64) + 0x3a8#64).toNat + 32 ≤ 2 ^ 64⌝ ∗
          ptsTo ((rb0.sp - 7408#64) + 0x3a8#64) .full baseKp.privateKey.bytes.toList from Entails.rfl)
      (by sep_frame; exact Entails.rfl) ?_
    sym_open_inv as ⟨h3a8_bnd⟩
    sep_rw [Entails.of_eq (split32_qpair ((rb0.sp - 7408#64) + 0x3a8#64) .full
      baseKp.privateKey.bytes.toList (by simp))]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    (apply reaches_clean_ctx ctx; (case h => infer_instance)); sym_steps to 0x870
    have hq3a8 := (split32_qpair ((rb0.sp - 7408#64) + 0x3a8#64) .full baseKp.privateKey.bytes.toList (by simp)).symm
    have hq9a0 := (split32_qpair ((rb0.sp - 7408#64) + 0x9a0#64) .full baseKp.privateKey.bytes.toList (by simp)).symm
    sep_rw [Entails.of_eq (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using hq3a8)]
    sep_rw [Entails.of_eq (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using hq9a0)]
    refine reaches_apply_sub (show ptsTo ((rb0.sp - 7408#64) + 0x3a8#64) .full
        baseKp.privateKey.bytes.toList ⊢
        PrivateKeyAt ((rb0.sp - 7408#64) + 0x3a8#64) .full baseKp.privateKey by
      dsimp only [PrivateKeyAt]; rw [pure_eq_emp h3a8_bnd, emp_sepConj]; exact Entails.rfl)
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_apply_sub (show ptsTo ((rb0.sp - 7408#64) + 0x9a0#64) .full
        baseKp.privateKey.bytes.toList ⊢
        PrivateKeyAt ((rb0.sp - 7408#64) + 0x9a0#64) .full baseKp.privateKey by
      dsimp only [PrivateKeyAt]; rw [pure_eq_emp (by bv_omega), emp_sepConj]; exact Entails.rfl)
      (by sep_frame; exact Entails.rfl) ?_
    (apply reaches_clean_ctx ctx; (case h => infer_instance))
    sym_call (hproto.private_key_calc_agr_ok ((rb0.sp - 7408#64) + 0x1600#64)
      ((rb0.sp - 7408#64) + 0x9a0#64) ((rb0.sp - 7408#64) + 0x3c8#64) .full .full
      baseKp.privateKey bundle.identityKey.publicKey paB saB)
    have hcs2 := ‹CalleeSavedPreserved _ _›
    let dh2 := (x25519Ref baseKp.privateKey.bytes bundle.identityKey.publicKey.bytes).toList
    have hl2len : dh2.length = 32 := List.Vector.toList_length _
    refine reaches_apply_sub (curveAgr_ok_open m.Heap m.Block paB saB
        ((rb0.sp - 7408#64) + 0x1600#64) baseKp.privateKey bundle.identityKey.publicKey hdh2)
      (by sep_frame; exact Entails.rfl) ?_
    sym_open_inv as ⟨dh2Ptr, hdh2_ne, hdh2_bnd⟩; have _ := hdh2_ne; have _ := hdh2_bnd
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    (apply reaches_clean_ctx ctx; (case h => infer_instance))
    sym_steps to 0x8d4; sym_bind_regs rM2
    have _ : rM2.x0.toNat + (BitVec.ofNat 64 dh2.length).toNat ≤ 2 ^ 64 := by
      rw [hl2len]; change rM2.x0.toNat + 32 ≤ 2 ^ 64; dsimp only [rM2]; bv_omega
    have _ : rM2.x1.toNat + (BitVec.ofNat 64 dh2.length).toNat ≤ 2 ^ 64 := by
      rw [hl2len]; change rM2.x1.toNat + 32 ≤ 2 ^ 64; dsimp only [rM2]; omega
    have _ : dh2.length = (BitVec.ofNat 64 dh2.length).toNat := by rw [hl2len]; rfl
    rw [regs_eq_of_fields rM2 { rM2 with x2 := BitVec.ofNat 64 dh2.length } (h2 := by rw [hl2len])]
    (apply reaches_clean_ctx ctx; (case h => infer_instance))
    sym_call (memcpy_uninit_ctx_ok .full dh2 hpl.sym_memcpy hctx.memcpy)
    have hcsM2 := ‹CalleeSavedPreserved _ _›
    (apply reaches_clean_ctx ctx; (case h => infer_instance)); sym_steps to 0x8ec
    refine reaches_forget_ptsTo_len dh2Ptr 32 (bs := dh2) hl2len
      (by sep_frame; exact Entails.rfl) ?_
    have hpaC_ge : paB - 207872 ≤ paB - mallocPhysCost 32 := Nat.sub_le_sub_left hc32.1 paB
    have hsaC_ge : saB - 32 ≤ saB - mallocSlotsCost 32 := Nat.sub_le_sub_left hc32.2 saB
    generalize hpaC_eq : paB - mallocPhysCost 32 = paC at hpaC_ge ⊢
    generalize hsaC_eq : saB - mallocSlotsCost 32 = saC at hsaC_ge ⊢
    clear hpaC_eq hsaC_eq
    (apply reaches_clean_ctx ctx; (case h => infer_instance))
    sym_call (dealloc_no_refund_in_rt_ctx m dh2Ptr 32 paC saC hpl.runtime hs.runtimeCtx hm)
    have hcsD2 := ‹CalleeSavedPreserved _ _›
    (apply reaches_clean_ctx ctx; (case h => infer_instance)); sym_steps to 0x95c
    refine reaches_forget_1600 (p := (rb0.sp - 7408#64) + 0x1600#64)
      (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    sep_rw [Entails.of_eq (ptsTo_append_len secBuf (List.replicate 32 0xff#8 ++ dh1) dh2 64
      (by simp [dh1]) (by simp [hl2len]))]
    -- DH3
    (apply reaches_clean_ctx ctx; (case h => infer_instance)); sym_steps to 0x96c
    (apply reaches_clean_ctx ctx; (case h => infer_instance))
    sym_call (hproto.private_key_calc_agr_ok ((rb0.sp - 7408#64) + 0x1600#64)
      ((rb0.sp - 7408#64) + 0x9a0#64) ((rb0.sp - 7408#64) + 0x3e8#64) .full .full
      baseKp.privateKey bundle.signedPreKeyPublic paC saC)
    have hcs3 := ‹CalleeSavedPreserved _ _›
    let dh3 := (x25519Ref baseKp.privateKey.bytes bundle.signedPreKeyPublic.bytes).toList
    have hl3len : dh3.length = 32 := List.Vector.toList_length _
    refine reaches_apply_sub (curveAgr_ok_open m.Heap m.Block paC saC
        ((rb0.sp - 7408#64) + 0x1600#64) baseKp.privateKey bundle.signedPreKeyPublic hdh3)
      (by sep_frame; exact Entails.rfl) ?_
    sym_open_inv as ⟨dh3Ptr, hdh3_ne, hdh3_bnd⟩; have _ := hdh3_ne; have _ := hdh3_bnd
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    (apply reaches_clean_ctx ctx; (case h => infer_instance))
    sym_steps to 0x9d4; sym_bind_regs rM3
    have _ : rM3.x0.toNat + (BitVec.ofNat 64 dh3.length).toNat ≤ 2 ^ 64 := by
      rw [hl3len]; change rM3.x0.toNat + 32 ≤ 2 ^ 64; dsimp only [rM3]; bv_omega
    have _ : rM3.x1.toNat + (BitVec.ofNat 64 dh3.length).toNat ≤ 2 ^ 64 := by
      rw [hl3len]; change rM3.x1.toNat + 32 ≤ 2 ^ 64; dsimp only [rM3]; omega
    have _ : dh3.length = (BitVec.ofNat 64 dh3.length).toNat := by rw [hl3len]; rfl
    rw [regs_eq_of_fields rM3 { rM3 with x2 := BitVec.ofNat 64 dh3.length } (h2 := by rw [hl3len])]
    (apply reaches_clean_ctx ctx; (case h => infer_instance))
    sym_call (memcpy_uninit_ctx_ok .full dh3 hpl.sym_memcpy hctx.memcpy)
    have hcsM3 := ‹CalleeSavedPreserved _ _›
    (apply reaches_clean_ctx ctx; (case h => infer_instance)); sym_steps to 0x9ec
    refine reaches_forget_ptsTo_len dh3Ptr 32 (bs := dh3) hl3len
      (by sep_frame; exact Entails.rfl) ?_
    have hpa4_ge : paC - 207872 ≤ paC - mallocPhysCost 32 := Nat.sub_le_sub_left hc32.1 paC
    have hsa4_ge : saC - 32 ≤ saC - mallocSlotsCost 32 := Nat.sub_le_sub_left hc32.2 saC
    generalize hpa4_eq : paC - mallocPhysCost 32 = pa4 at hpa4_ge ⊢
    generalize hsa4_eq : saC - mallocSlotsCost 32 = sa4 at hsa4_ge ⊢
    clear hpa4_eq hsa4_eq
    (apply reaches_clean_ctx ctx; (case h => infer_instance))
    sym_call (dealloc_no_refund_in_rt_ctx m dh3Ptr 32 pa4 sa4 hpl.runtime hs.runtimeCtx hm)
    have hcsD3 := ‹CalleeSavedPreserved _ _›
    (apply reaches_clean_ctx ctx; (case h => infer_instance)); sym_steps to 0xa64
    refine reaches_forget_1600 (p := (rb0.sp - 7408#64) + 0x1600#64)
      (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    sep_rw [Entails.of_eq (ptsTo_append_len secBuf (List.replicate 32 0xff#8 ++ dh1 ++ dh2) dh3 96
      (by simp [dh1, dh2]) (by simp [hl3len]))]
    -- OPK = none -> jump to 0xb60
    refine reaches_apply_sub (show OptPublicKeyAt ((rb0.sp - 7408#64) + 0x438#64) .full
        bundle.preKeyPublic ⊢
        ∃ₛ tail32, ⌜((rb0.sp - 7408#64) + 0x438#64).toNat + 33 ≤ 2 ^ 64 ∧ tail32.length = 32⌝ ∗
          ptsToU8 ((rb0.sp - 7408#64) + 0x438#64) .full 0#8 ∗
          ptsTo (((rb0.sp - 7408#64) + 0x438#64) + 1#64) .full tail32 by
      rw [hopk_none]; exact Entails.rfl)
      (by sep_frame; exact Entails.rfl) ?_
    sym_open_inv as ⟨tail32, hopk_bnd, htail32⟩; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    (apply reaches_clean_ctx ctx; (case h => infer_instance)); sym_steps to 0xb60; sym_bind_regs rOut
    refine reaches_apply_sub (show (ptsToU8 ((rb0.sp - 7408#64) + 0x438#64) .full 0#8 ∗
        ptsTo ((rb0.sp - 7408#64) + 0x439#64) .full tail32) ⊢
        OptPublicKeyAt ((rb0.sp - 7408#64) + 0x438#64) .full bundle.preKeyPublic by
      rw [hopk_none]; dsimp only [OptPublicKeyAt]; refine Entails.trans ?_ (sepExists_intro _ tail32)
      rw [pure_eq_emp ⟨hopk_bnd, htail32⟩, emp_sepConj]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
      exact Entails.rfl) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_privKey (p := (rb0.sp - 7408#64) + 0x9a0#64) (sk := baseKp.privateKey)
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_apply_sub (sepImp_mp_swap
      (PrivateKeyAt ((rb0.sp - 7408#64) + 0x368#64) .full ourIdSk ∗
        PrivateKeyAt ((rb0.sp - 7408#64) + 0x3a8#64) .full baseKp.privateKey ∗
        PublicKeyAt ((rb0.sp - 7408#64) + 0x3c8#64) .full bundle.identityKey.publicKey ∗
        PublicKeyAt ((rb0.sp - 7408#64) + 0x3e8#64) .full bundle.signedPreKeyPublic ∗
        OptPublicKeyAt ((rb0.sp - 7408#64) + 0x438#64) .full bundle.preKeyPublic)
      (InitiateParams75c m (rb0.sp - 7408#64) kpkClonePtr ourIk ourIdSk baseKp bundle selfS))
      (by sep_frame; exact Entails.rfl) ?_
    have h5f0_1670 := uninit_seg ((rb0.sp - 7408#64) + 0x5f0#64) [0x3b0, 32, 0xc40, 24, 0x648] (N := 0x1670)
    dsimp only [UninitSegments] at h5f0_1670
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at h5f0_1670
    refine reaches_apply_sub (Entails.of_eq h5f0_1670.symm) (by sep_frame; exact Entails.rfl) ?_
    have hsimdOut : SimdCsEq rb0 rOut :=
      simdCsEq_v8_15 (simdCsEq_of_cs (simdCsEq_of_cs (simdCsEq_of_cs (simdCsEq_of_cs
        (simdCsEq_of_cs (simdCsEq_of_cs (simdCsEq_of_cs (simdCsEq_of_cs (simdCsEq_of_cs
          hsimdA hcs1) hcsM1) hcsD1) hcs2) hcsM2) hcsD2) hcs3) hcsM3) hcsD3)
    have hsub5 : ∀ (a b c d e k : Nat),
        a - k ≤ b → b - k ≤ c → c - k ≤ d → d - k ≤ e → a - 5 * k ≤ e := by
      intro a b c d e k h1 h2 h3 h4; omega
    have hpa4_out : pa2 - 1039360 ≤ pa4 :=
      hsub5 pa2 paA paB paC pa4 207872 hpaA_ge hpaB_ge hpaC_ge hpa4_ge
    have hsa4_out : sa2 - 160 ≤ sa4 :=
      hsub5 sa2 saA saB saC sa4 32 hsaA_ge hsaB_ge hsaC_ge hsa4_ge
    rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 192#64) = 192#64 from rfl,
      show BitVec.zeroExtend 64 (BitVec.truncate 32 32#64) + 96#64 = 128#64 from rfl,
      show StackBelow ((rb0.sp - 7408#64) + 0x10#64) rem = StackBelow (rb0.sp - 7392#64) rem
        by rw [show (rb0.sp - 7408#64) + 0x10#64 = rb0.sp - 7392#64 by bv_omega]]
    exact reaches_mono_pre'
      (hok secBuf pa4 sa4 rOut hsec_ne hsec_bnd hpa4_out hsa4_out
        (by dsimp only [rOut]; bv_omega) rfl rfl rfl rfl rfl hsimdOut)
      (by dsimp only [ptsToU64]; sep_perm)

end BugInjection.Proofs.Computational.NatTail.Bug34Initiate1b
