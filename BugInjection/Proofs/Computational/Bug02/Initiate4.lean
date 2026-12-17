/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Computational.Bug02.Initiate1
import BugInjection.Proofs.Computational.Bug02.InitiateKit
public import LibsignalBinary.Proofs.Runtime.Defs
import LibsignalBinary.Proofs.Common.RflKernel
import VerifiedLibraries.RustStd
import VerifiedLibraries.MuslRust
import LibsignalBinary.Proofs.Protocol.Placement
import LibsignalBinary.Proofs.Protocol.DropGlue
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol2
import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs
import LibsignalBinary.Proofs.Cli.HandshakeInitiate2b
import LibsignalBinary.Proofs.Cli.HandshakeInitiate2b2
import LibsignalBinary.Proofs.Cli.HandshakeInitiate2b4
import LibsignalBinary.Proofs.Cli.RatchetClone0
import LibsignalBinary.Proofs.Cli.RatchetDrop1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt2
import LibsignalBinary.Proofs.Cli.RatchetEncrypt3
import ProofLib.ABI.FrameAuto

/-!
# Mutated `libsignal_cli_handshake::initiate` Stages 3–4 & Top-Level Contract (`Bug02.Initiate4`)

Proves Stages 3–4 (`+0x0b64..+0x1884` + `+0x034c` epilogue) via `Bug02.InitiateKit` carved
sub-windows and assembles `bug02_handshake_initiate_ok` (`HrmSpecs.handshakeInitiateSpec`) on
`bug02InitDom` / `bug02InitEval` (omitting both `set_unacknowledged_*` calls).
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048

public section

namespace BugInjection.Proofs.Computational.Bug02.Initiate4

open LibsignalBinary.Proofs.Runtime.Defs (openatCap)
open scoped LibsignalBinary.Proofs.Common.RflKernel
open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Qp Dfrac Entails MachineRegs CalleeSavedPreserved AbiSpec AbiCallOk
  CodeAtomLoaded StackBelow Reaches emp regsOwn ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToU128
  ptsToUninit fdCredit fsEntries emp_sepConj sepConj_emp sepConj_comm sepConj_assoc
  sepConj_mono sepConj_mono_left sepConj_mono_right sepConj_elim_right
  sepExists sepExists_intro sepExists_elim sepExists_mono sepExists_sepConj_left
  sepImp sepImp_intro pure_sepConj_elim_left ptsTo_append ptsToUninit_add
  ptsTo_halve ptsTo_agree
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Common (clampScalarBytes)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30)
open VerifiedLibraries.RustStd (
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.MLKEM (Kyber1024EncapsTerminates)
open CryptoGames.RFC7748 (x25519Ref)
open CryptoGames.LibsignalSession (ShaCompress PublicKey PrivateKey KeyPair IdentityKey ChainKey)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open LibsignalBinary.Generated.Cli (cst8Atom lanon_003f00a79e91920624d59726495b7b90_51Atom)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  resultOkNeg2Word RustVecU8Own RustVecVecU8Own RustBoxSliceOwn PublicKeyAt PrivateKeyAt
  KeyPairAt IdentityKeyAt IdentityKeyPairAt ChainKeyAt ProtoSessionData SessionStructureOwn
  OptSessionStructureOwn SessionRecordRawOwn
)
open LibsignalBinary.Proofs.Protocol.DropGlue (
  dropGlueSessionStructureSpec_frameX16 dropGlueSessionStructureSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.Coins (CoinsState coinsDraw coinsDraw_fst_length coinsFillSym)
open LibsignalBinary.Proofs.Cli.HrmSpecs (DirChanges CliHrmModelOps handshakeInitiateSpec)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (
  addressTextBytes CliAddressRef CliAddressOwn OptPreKeyIdAt OptPublicKeyAt
  PreKeyBundleData PreKeyBundleOwn HandshakeKeysAt PollReadyUnitResultOwn DirOwn
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (
  kemCiphertextSerializeSym BoxSliceRegsOwn CreateChainResultOwn SpqrParamsOwn SpqrByteVecResultOwn
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 (
  isSameAccountBool kemCiphertextSerializeSpec
  kemCiphertextSerializeSpec_frameX16 kemCiphertextSerializeSpec_frameX30
  privateKeyDerivePubBytesSpec_frameX16 privateKeyDerivePubBytesSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol2 (
  protoSessionNew sessionStateNewSpec_frameX16 sessionStateNewSpec_frameX30
  sessionStateWithReceiverChainSpec_frameX16 sessionStateWithReceiverChainSpec_frameX30
  sessionStateWithSenderChainSpec_frameX16 sessionStateWithSenderChainSpec_frameX30
  setKyberCiphertextSpec_frameX16 setKyberCiphertextSpec_frameX30
  sessionRecordPromoteStateSpec_frameX16 sessionRecordPromoteStateSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol3 (
  handshakeKeysDeriveSpec_frameX16 handshakeKeysDeriveSpec_frameX30
  kyber1024EncapsulateSpec_frameX16 kyber1024EncapsulateSpec_frameX30
  rootKeyCreateChainSpec_frameX16 rootKeyCreateChainSpec_frameX30
  x25519Drop32CallSpec_frameX16 x25519Drop32CallSpec_frameX30
  spqrChainParamsSpec_frameX16 spqrChainParamsSpec_frameX30
  spqrInitialStateRes spqrInitialStateSpec_frameX16 spqrInitialStateSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (
  identityStoreVtAtom getLocalRegistrationIdFutVtAtom saveIdentityFutVtAtom storeSessionFutVtAtom
  DynFutureVtableLoaded dirUpsert DirValidRead regIdFileBytes identitiesDirBytes
  evalGetLocalRegId evalPeerIdentity PollReadyU32ResultOwn PollReadyBoolResultOwn
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs (
  boxed16SelfTraitSpec boxed32Ptr3TraitSpec getLocalRegistrationIdSpec
  getLocalRegistrationIdPollSpec saveIdentitySpec saveIdentityPollSpec
  storeSessionSpec storeSessionPollSpec
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliStoresSpqrOps)
open LibsignalBinary.Proofs.Cli.RatchetClone0 (
  SimdCsEq simdCsEq_v8_15 simdCsEq_upd pure_eq_emp ptsToU64_pair_eq ofNat64_eq_zero_iff
  reloc_vecU8 reloc_sessionStructure
)
open LibsignalBinary.Proofs.Cli.RatchetDrop1 (
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30 reaches_forget_vecHdr24
)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (
  SavedRegs96 split_ptsTo_word64 split_ptsTo_word128 reaches_ptsTo_lt_pow64
  reaches_materialize_uninit relocHead_sessionStructure
)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt2 (reaches_forget_ptsTo_len reaches_forget_boxed32Ptr3)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt3 (
  readSlice_zero_leBytes128_pair word128OfBytesLE_leBytes128_pair_0
  word128OfBytesLE_leBytes128_pair_16 ptsToU128_pair_eq reaches_apply_sub sessionStructure_peek_cap
)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate0 (
  initKeyPairFromRaw32 initKemCoins initKemCoins_length initBuildSecrets initSpqrParams
  coinsFillUninitDropSpec coinsFillUninitDropSpec_frameX16 coinsFillUninitDropSpec_frameX30
  mallocPhysCost_le_of_le_1600 mallocSlotsCost_le_32
  handshakeInitPhys handshakeInitSlots handshakeInitStack
  reaches_forget_boxed16Self mul24_bv_eq ss_cap_ne_neg1
)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate1 (
  regs_eq_of_fields simdCsEq_of_cs reaches_pers_extract cliAddressOwn_as_ref
  neg1_add1_ne_zero_iff sepImp_mp_swap split_ptsTo_48_6x64
)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate2b (
  drop_min_length_eq clampScalarBytes_split32 reaches_forget_paramsStack_298
)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate2b2 (
  mk_lens reaches_mono_pre' sub_step le_sub_of_le sub_mono_l
)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (shiftAtomPl_atomAddr_ne)
open BugInjection.Proofs.Computational.Tier1b.Bug02Witness (
  bug02BuildSessionState bug02InitDom bug02InitEval
)
open BugInjection.Proofs.Computational.Bug02.Carve (bug02InitiateAtom)
open BugInjection.Proofs.Computational.Bug02.InitiateKit
open BugInjection.Proofs.Computational.Bug02.Initiate1 (
  Bug02InitiateEnv Bug02InitiateLocals Bug02WakerSlots Bug02Params758
  bug02_vt_get_reg_id bug02_vt_save_id bug02_vt_store_session bug02_cst8_off48_u64
  bug02_memcpy_uninit_ok bug02_dealloc_ok bug02_coins_fill_uninit_drop_ok
  bug02_rust_no_alloc_shim_ok bug02_rust_alloc_ok bug02_initiate_epilogue_34c
  bug02_initiate_to_b64
)

attribute [local simp]
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
  coinsFillUninitDropSpec_frameX16 coinsFillUninitDropSpec_frameX30
  kemCiphertextSerializeSpec_frameX16 kemCiphertextSerializeSpec_frameX30
  privateKeyDerivePubBytesSpec_frameX16 privateKeyDerivePubBytesSpec_frameX30
  handshakeKeysDeriveSpec_frameX16 handshakeKeysDeriveSpec_frameX30
  kyber1024EncapsulateSpec_frameX16 kyber1024EncapsulateSpec_frameX30
  rootKeyCreateChainSpec_frameX16 rootKeyCreateChainSpec_frameX30
  x25519Drop32CallSpec_frameX16 x25519Drop32CallSpec_frameX30
  spqrChainParamsSpec_frameX16 spqrChainParamsSpec_frameX30
  spqrInitialStateSpec_frameX16 spqrInitialStateSpec_frameX30
  dropGlueSessionStructureSpec_frameX16 dropGlueSessionStructureSpec_frameX30
  sessionStateNewSpec_frameX16 sessionStateNewSpec_frameX30
  sessionStateWithReceiverChainSpec_frameX16 sessionStateWithReceiverChainSpec_frameX30
  sessionStateWithSenderChainSpec_frameX16 sessionStateWithSenderChainSpec_frameX30
  setKyberCiphertextSpec_frameX16 setKyberCiphertextSpec_frameX30
  sessionRecordPromoteStateSpec_frameX16 sessionRecordPromoteStateSpec_frameX30
  readSlice_zero_leBytes128_pair word128OfBytesLE_leBytes128_pair_0
  word128OfBytesLE_leBytes128_pair_16
  readSlice_leBytes32_pair word32_leBytes32_pair_0 word32_leBytes32_pair_4 trunc8_zext64_32
  readSlice_leBytes64_pair word64_leBytes64_pair_0 word64_leBytes64_pair_8 readSlice_leBytes64_pair_8
  truncate8_zeroExtend64 truncate32_zeroExtend64 add_1c80_sub_50 add_1c80_sub_30

/-! ## 1. Stage 3 Helpers, Lenses, & Sub-Steps (`+0x0b64..+0x12e4`) -/

section Private

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
  {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
  {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps} {abortPre : SepProp}

private def drawWord (tape1 : List (BitVec 8)) (k : Nat) : BitVec 32 :=
  word32OfBytesLE (coinsDraw (tape1.drop (4 * k)) 4).1 0

private def npAfter (np1 : BitVec 64) (tape1 : List (BitVec 8)) (k : Nat) : BitVec 64 :=
  np1 + BitVec.ofNat 64 (min tape1.length (4 * k))

private def coins4StepSpec (pl : LinkPlacement) (dqTape : Dfrac) (dstPtr np1 : BitVec 64)
    (tape1 : List (BitVec 8)) (k : Nat) : AbiSpec where
  stackNeed := 80
  pre := fun rb =>
    ⌜rb.x0 = dstPtr ∧ rb.x1 = 4#64 ∧ dstPtr.toNat + 4 ≤ 2 ^ 64⌝ ∗
    ptsToU32 dstPtr .full 0#32 ∗ CoinsState pl dqTape (npAfter np1 tape1 k) (tape1.drop (4 * k))
  post := fun _ _ =>
    ptsToU32 dstPtr .full (drawWord tape1 k) ∗
    CoinsState pl dqTape (npAfter np1 tape1 (k + 1)) (tape1.drop (4 * (k + 1)))

private #derive_abi_frames coins4StepSpec

private theorem bug02_coins4_step_ok (env : Bug02InitiateEnv onExit pl ctx m F K pops sops abortPre)
    (dqTape : Dfrac) (dstPtr np1 : BitVec 64) (tape1 : List (BitVec 8)) (k : Nat) :
    AbiCallOk onExit (pl.symAddr coinsFillSym) ctx (coins4StepSpec pl dqTape dstPtr np1 tape1 k) := by
  have hraw := bug02_coins_fill_uninit_drop_ok env dqTape dstPtr (npAfter np1 tape1 k) 4 (tape1.drop (4 * k))
  intro rb cap hsp hcap; dsimp only [coins4StepSpec]; sym_open_inv as ⟨h0, h1, hb⟩
  refine reaches_forget_ptsTo_len (bs := leBytes32 0#32) dstPtr 4 rfl
    (by dsimp only [ptsToU32]; sep_frame; exact Entails.rfl) ?_
  have h1' : rb.x1.toNat = 4 := by rw [h1]; rfl
  have hp : ptsTo dstPtr .full (coinsDraw (tape1.drop (4 * k)) 4).1 =
      ptsToU32 dstPtr .full (drawWord tape1 k) := by
    dsimp only [ptsToU32, drawWord]
    rw [AtomSep.Pure.leBytes32_word32OfBytesLE (xs := (coinsDraw (tape1.drop (4 * k)) 4).1) (off := 0)
        (by simp [coinsDraw_fst_length]),
      List.drop_zero, List.take_of_length_le (by simp [coinsDraw_fst_length])]
  have hc : CoinsState pl dqTape
      (npAfter np1 tape1 k + BitVec.ofNat 64 (min (tape1.drop (4 * k)).length 4))
      ((tape1.drop (4 * k)).drop (min (tape1.drop (4 * k)).length 4)) =
      CoinsState pl dqTape (npAfter np1 tape1 (k + 1)) (tape1.drop (4 * (k + 1))) := by
    rw [drop_min_length_eq, List.drop_drop, show 4 * k + 4 = 4 * (k + 1) by omega]
    have hmin : min tape1.length (4 * k) + min (tape1.drop (4 * k)).length 4 =
        min tape1.length (4 * (k + 1)) := by simp [List.length_drop]; omega
    have hnp : npAfter np1 tape1 k + BitVec.ofNat 64 (min (tape1.drop (4 * k)).length 4) =
        npAfter np1 tape1 (k + 1) := by dsimp only [npAfter]; rw [← hmin]; bv_omega
    rw [hnp]
  refine Reaches.mono_pre (by dsimp only [coinsFillUninitDropSpec]; rw [pure_eq_emp ⟨h0, h1', hb⟩, emp_sepConj]; sep_perm)
    (Reaches.mono_post (fun _ => sepConj_mono_right _ (sepExists_mono fun _ =>
      sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (by dsimp only [coinsFillUninitDropSpec]; rw [hp, hc]; exact Entails.rfl)))))
      (hraw rb cap hsp hcap))

private theorem drawWord_trunc8 (tape1 : List (BitVec 8)) (i : Nat) :
    (drawWord tape1 i).truncate 8 = (coinsDraw (tape1.drop (4 * i)) 4).1.getD 0 0#8 := by
  dsimp only [drawWord]; have hd : (coinsDraw (tape1.drop (4 * i)) 4).1.length = 4 := coinsDraw_fst_length _ 4
  rcases hcs : (coinsDraw (tape1.drop (4 * i)) 4).1 with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | _⟩⟩⟩⟩
    <;> try (exfalso; rw [hcs] at hd; simp at hd; done)
  have hle := AtomSep.Pure.leBytes32_word32OfBytesLE (xs := [b0, b1, b2, b3]) (off := 0) (by simp)
  rw [List.drop_zero] at hle; have hhead := congrArg List.head? hle; unfold leBytes32 at hhead
  simp only [List.take_succ_cons, List.head?_cons, Option.some.injEq] at hhead
  simpa using BitVec.eq_of_toNat_eq (by simpa using congrArg BitVec.toNat hhead)

private def ptsToU8List (p : BitVec 64) : List (BitVec 8) → SepProp
  | [] => emp
  | b :: bs => ptsToU8 p .full b ∗ ptsToU8List (p + 1#64) bs

private theorem ptsToU8List_entails (p : BitVec 64) : ∀ (bs : List (BitVec 8)),
    bs.length ≤ 2 ^ 64 → ptsToU8List p bs ⊢ ptsTo p .full bs
  | [], _ => by simp [ptsToU8List, AtomSep.ptsTo_nil]; exact Entails.rfl
  | b :: bs, h => by
    dsimp only [ptsToU8List]
    refine Entails.trans (sepConj_mono_right _ (ptsToU8List_entails (p + 1#64) bs (by simp at h; omega))) ?_
    have j := ptsTo_append_len p [b] bs 1 rfl (by simp at h; omega)
    dsimp only [ptsToU8]; rw [j]; exact Entails.rfl

private def coinsBytes (p : BitVec 64) (tape1 : List (BitVec 8)) : Nat → Nat → SepProp
  | _, 0 => emp
  | i, n + 1 => ptsToU8 (p + BitVec.ofNat 64 i) .full ((drawWord tape1 i).truncate 8) ∗
      coinsBytes p tape1 (i + 1) n

private theorem coinsBytes_join (p : BitVec 64) (tape1 : List (BitVec 8)) :
    coinsBytes p tape1 0 32 ⊢ ptsTo p .full (initKemCoins tape1) := by
  have h := ptsToU8List_entails p (initKemCoins tape1) (by simp [initKemCoins_length])
  have hr : List.range 32 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15,
      16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] := by decide
  unfold initKemCoins at h ⊢; rw [hr] at h ⊢
  simp only [List.map_cons, List.map_nil, ← drawWord_trunc8, ptsToU8List, coinsBytes,
    BitVec.add_zero, BitVec.add_assoc, BitVec.reduceAdd] at h ⊢
  exact h

private def coinsSlots (spF : BitVec 64) (tape1 : List (BitVec 8)) : Nat → BitVec 64 → Nat → SepProp
  | _, _, 0 => emp
  | k, off, n + 1 => ptsToU32 (spF + off) .full (drawWord tape1 k) ∗
      coinsSlots spF tape1 (k + 1) (off - 4#64) n

private def coinsPairs (spF : BitVec 64) (tape1 : List (BitVec 8)) : Nat → BitVec 64 → Nat → SepProp
  | _, _, 0 => emp
  | k, off, n + 1 =>
      ptsTo (spF + off) .full (leBytes32 (drawWord tape1 (k + 1)) ++ leBytes32 (drawWord tape1 k)) ∗
      coinsPairs spF tape1 (k + 2) (off - 8#64) n

private theorem coinsSlots_to_pairs (spF : BitVec 64) (tape1 : List (BitVec 8)) :
    ∀ k (off : BitVec 64) n,
      coinsSlots spF tape1 k off (2 * n) ⊢ coinsPairs spF tape1 k (off - 4#64) n
  | _, _, 0 => Entails.rfl
  | k, off, n + 1 => by
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega]
    dsimp only [coinsSlots, coinsPairs]
    have hadd : (spF + (off - 4#64)) + 4#64 = spF + off := by bv_omega
    have hsub : (off - 4#64) - 4#64 = off - 8#64 := by bv_omega
    have hp := ptsToU32_pair_eq (spF + (off - 4#64)) (drawWord tape1 (k + 1)) (drawWord tape1 k)
    rw [hadd] at hp; rw [hsub, ← hp]
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsToU32 (spF + (off - 4#64)) .full (drawWord tape1 (k + 1)) ∗
        ptsToU32 (spF + off) .full (drawWord tape1 k)) ∗
        coinsSlots spF tape1 (k + 2) (off - 8#64) (2 * n)) ?_
    have hrec := coinsSlots_to_pairs spF tape1 (k + 2) (off - 8#64) n
    rw [show (off - 8#64) - 4#64 = (off - 4#64) - 8#64 by bv_omega] at hrec
    exact sepConj_mono_right _ hrec

private theorem bupd_coinsPairs (spF : BitVec 64) (tape1 : List (BitVec 8)) :
    ∀ k (off : BitVec 64) n, 8 * (n + 1) ≤ 2 ^ 64 →
      coinsPairs spF tape1 k off (n + 1) ⊢ |==> ptsToUninit (spF + (off - BitVec.ofNat 64 (8 * n))) (8 * (n + 1))
  | k, off, 0, _ => by
    dsimp only [coinsPairs]
    simp only [Nat.mul_zero, BitVec.sub_zero, sepConj_emp]
    exact bupd_pts (spF + off) rfl
  | k, off, n + 1, h => by
    dsimp only [coinsPairs]
    have h1 : ptsTo (spF + off) .full (leBytes32 (drawWord tape1 (k + 1)) ++ leBytes32 (drawWord tape1 k)) ⊢
        |==> ptsToUninit (spF + off) 8 := bupd_pts (spF + off) rfl
    have h2 := bupd_coinsPairs spF tape1 (k + 2) (off - 8#64) n (by omega)
    have hbase : spF + ((off - 8#64) - BitVec.ofNat 64 (8 * n)) =
        spF + (off - BitVec.ofNat 64 (8 * (n + 1))) := by bv_omega
    have htop : (spF + (off - BitVec.ofNat 64 (8 * (n + 1)))) + BitVec.ofNat 64 (8 * (n + 1)) =
        spF + off := by bv_omega
    have hm := ptsToUninit_add (addr := spF + (off - BitVec.ofNat 64 (8 * (n + 1))))
      (m := 8 * (n + 1)) (n := 8) (by omega)
    rw [htop] at hm; rw [hbase] at h2
    refine Entails.trans (Entails.trans (sepConj_mono h1 h2) (AtomSep.bupd_sepConj _ _)) (AtomSep.bupd_mono ?_)
    rw [show 8 * (n + 1 + 1) = 8 * (n + 1) + 8 by omega, hm]; sep_perm

private theorem params758_kpk_lens (m : MallocngIface onExit pl) (spF kpkClonePtr : BitVec 64)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (baseKp : KeyPair) (bundle : PreKeyBundleData) (selfS : Bool) :
    Bug02Params758 m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS ⊢
      ⌜kpkClonePtr ≠ 0#64 ∧ kpkClonePtr.toNat + 1568 ≤ 2 ^ 64⌝ ∗
      (ptsToU64 (spF + 0x418#64) .full kpkClonePtr ∗ ptsToU64 (spF + 0x420#64) .full 1568#64 ∗
        ptsTo kpkClonePtr .full bundle.kyberPreKeyPublicRaw) ∗
      ((ptsToU64 (spF + 0x418#64) .full kpkClonePtr ∗ ptsToU64 (spF + 0x420#64) .full 1568#64 ∗
        ptsTo kpkClonePtr .full bundle.kyberPreKeyPublicRaw) -∗
        Bug02Params758 m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS) := by
  dsimp only [Bug02Params758]; refine pure_sepConj_elim_left fun hp => ?_
  rw [pure_eq_emp hp]; simp only [emp_sepConj]; refine mk_lens (by sep_frame; exact Entails.rfl) ?_; sep_perm

private theorem params758_spk3f8_selfS_lens (m : MallocngIface onExit pl) (spF kpkClonePtr : BitVec 64)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (baseKp : KeyPair) (bundle : PreKeyBundleData) (selfS : Bool) :
    Bug02Params758 m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS ⊢
      (PublicKeyAt (spF + 0x3f8#64) .full bundle.signedPreKeyPublic ∗
        ptsToU8 (spF + 0x449#64) .full (if selfS then 1#8 else 0#8)) ∗
      ((PublicKeyAt (spF + 0x3f8#64) .full bundle.signedPreKeyPublic ∗
        ptsToU8 (spF + 0x449#64) .full (if selfS then 1#8 else 0#8)) -∗
        Bug02Params758 m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS) := by
  unfold Bug02Params758; refine pure_sepConj_elim_left fun hp => ?_
  rw [pure_eq_emp hp]; simp only [emp_sepConj]; refine mk_lens (by sep_frame; exact Entails.rfl) ?_; sep_perm

private def kemCtSerializeBorrowSpec (m : MallocngIface onExit pl) (selfPtr bufPtr : BitVec 64)
    (ct : List (BitVec 8)) (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 48 + m.mallocStackNeed
  pre := fun rb =>
    ⌜rb.x0 = selfPtr ∧ ct.length = 1568 ∧ selfPtr.toNat + 16 ≤ 2 ^ 64 ∧
      bufPtr ≠ 0#64 ∧ bufPtr.toNat + 1568 ≤ 2 ^ 64 ∧
      mallocPhysCost 1569 ≤ physAvail ∧ mallocSlotsCost 1569 ≤ slotsAvail⌝ ∗
    ptsToU64 selfPtr .full bufPtr ∗ ptsToU64 (selfPtr + 8#64) .full 1568#64 ∗
    ptsTo bufPtr .full ct ∗ m.Heap physAvail slotsAvail
  post := fun _ rb' =>
    ptsToU64 selfPtr .full bufPtr ∗ ptsToU64 (selfPtr + 8#64) .full 1568#64 ∗ ptsTo bufPtr .full ct ∗
    BoxSliceRegsOwn m.Block rb'.x0 rb'.x1 (8#8 :: ct) ∗
    m.Heap (physAvail - mallocPhysCost 1569) (slotsAvail - mallocSlotsCost 1569)

private #derive_abi_frames kemCtSerializeBorrowSpec

private theorem bug02_kem_ct_serialize_borrowed_ok
    (env : Bug02InitiateEnv onExit pl ctx m F K pops sops abortPre)
    (selfPtr bufPtr : BitVec 64) {ct : List (BitVec 8)} (hlen : ct.length = 1568) (pa sa : Nat) :
    AbiCallOk onExit (pl.symAddr kemCiphertextSerializeSym) ctx
      (kemCtSerializeBorrowSpec m selfPtr bufPtr ct pa sa) := by
  let qh : Qp := Qp.full.div2
  have hnot_full : ¬ (Dfrac.own qh = Dfrac.full) := fun h => by
    have hv := congrArg (fun d => match d with | .own q => q.val | .discarded => 0) h
    dsimp only [qh, Dfrac.full, Qp.div2, Qp.full] at hv; grind
  let Rhalf : SepProp :=
    ptsTo selfPtr (.own qh) (leBytes64 bufPtr) ∗
    ptsTo (selfPtr + 8#64) (.own qh) (leBytes64 1568#64) ∗
    ptsTo bufPtr (.own qh) ct
  refine AbiCallOk.conseq
    (spec := (kemCiphertextSerializeSpec m selfPtr (.own qh) ct pa sa).frame Rhalf)
    (Nat.le_refl _) (fun rb => ?_) (fun _ rb' => ?_)
    (AbiCallOk.frame Rhalf (env.kem_ct_serialize_ok selfPtr (.own qh) ct pa sa))
  · dsimp only [kemCtSerializeBorrowSpec, AbiSpec.frame, kemCiphertextSerializeSpec, Rhalf, ptsToU64]
    refine pure_sepConj_elim_left fun ⟨hx0, _, hs16, hne, hbnd, hpa, hsa⟩ => ?_
    rw [ptsTo_halve selfPtr Qp.full (leBytes64 bufPtr),
      ptsTo_halve (selfPtr + 8#64) Qp.full (leBytes64 1568#64), ptsTo_halve bufPtr Qp.full ct]
    have hbox : (ptsTo selfPtr (.own qh) (leBytes64 bufPtr) ∗
        ptsTo (selfPtr + 8#64) (.own qh) (leBytes64 1568#64) ∗ ptsTo bufPtr (.own qh) ct) ⊢
        RustBoxSliceOwn m.Block selfPtr (.own qh) ct := by
      dsimp only [RustBoxSliceOwn, ptsToU64]; refine Entails.trans ?_ (sepExists_intro _ bufPtr)
      rw [pure_eq_emp ⟨hs16, by omega, hne, by omega⟩, emp_sepConj]
      simp only [hlen, show (1568 = 0) = False by decide, eq_false hnot_full, ↓reduceIte, sepConj_emp]; sep_perm
    rw [pure_eq_emp ⟨hx0, hlen, hpa, hsa⟩, emp_sepConj]
    refine Entails.trans ?_ (sepConj_mono_left _ (sepConj_mono_left _ hbox)); sep_perm
  · dsimp only [kemCtSerializeBorrowSpec, AbiSpec.frame, kemCiphertextSerializeSpec, RustBoxSliceOwn, Rhalf, ptsToU64]
    rw [sepExists_sepConj_left, sepExists_sepConj_left]; refine sepExists_elim fun b' => ?_
    simp only [sepConj_assoc]; refine pure_sepConj_elim_left fun _ => ?_
    simp only [hlen, show (1568 = 0) = False by decide, eq_false hnot_full, ↓reduceIte, sepConj_emp]
    refine Entails.trans (by sep_frame; exact Entails.rfl :
      _ ⊢ (ptsTo selfPtr (.own qh) (leBytes64 b') ∗ ptsTo selfPtr (.own qh) (leBytes64 bufPtr)) ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ (AtomSep.extract_pers (ptsTo_agree rfl))) ?_
    rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hle_eq => ?_
    have hb_eq : b' = bufPtr := by simpa using congrArg (fun bs => word64OfBytesLE bs 0) hle_eq
    subst hb_eq
    rw [ptsTo_halve selfPtr Qp.full (leBytes64 b'),
      ptsTo_halve (selfPtr + 8#64) Qp.full (leBytes64 1568#64), ptsTo_halve b' Qp.full ct]; sep_perm

private theorem pack64_lo32 (a b : BitVec 32) :
    (a.zeroExtend 64 ||| (b.zeroExtend 64 <<< 32)).truncate 32 = a := by
  ext i hi; simp [BitVec.truncate_eq_setWidth]

private theorem pack64_hi32 (a b : BitVec 32) :
    ((a.zeroExtend 64 ||| (b.zeroExtend 64 <<< 32)) >>> 32).truncate 32 = b := by
  ext i hi; simp [BitVec.truncate_eq_setWidth, show 32 + i < 64 by omega]
  simp [BitVec.getLsbD, BitVec.getElem_eq_testBit_toNat]

private theorem leBytes64_pack32 (a b : BitVec 32) :
    leBytes64 (a.zeroExtend 64 ||| (b.zeroExtend 64 <<< 32)) = leBytes32 a ++ leBytes32 b := by
  have h : ∀ (w : BitVec 64), leBytes64 w = leBytes32 (w.truncate 32) ++ leBytes32 ((w >>> 32).truncate 32) := by
    intro w; unfold leBytes64 leBytes32
    simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (ext i hi; simp [BitVec.truncate_eq_setWidth]; first | (intro _; omega) | (rw [decide_eq_true (by omega)]; simp only [Bool.true_and]; congr 1; omega))
  rw [h, pack64_lo32, pack64_hi32]

private theorem split_createChain_ok (sret dstRk dstCk : BitVec 64) {sendRk : List (BitVec 8)}
    (sendCk : ChainKey) (hrk32 : sendRk.length = 32) (hdstCk : dstCk.toNat + 36 ≤ 2 ^ 64) :
    ∃ (w0 w28 ck0 : BitVec 32) (x20 : BitVec 64) (q4 ck4 qTail : BitVec 128),
      ((ptsTo (sret + 4#64) .full sendRk ∗ ChainKeyAt (sret + 0x24#64) .full sendCk) ⊢
        ptsToU32 (sret + 4#64) .full w0 ∗ ptsToU128 (sret + 8#64) .full q4 ∗ ptsToU64 (sret + 0x18#64) .full x20 ∗
        ptsToU64 (sret + 0x20#64) .full (w28.zeroExtend 64 ||| (ck0.zeroExtend 64 <<< 32)) ∗
        ptsToU128 (sret + 0x28#64) .full ck4 ∗ ptsToU128 (sret + 0x38#64) .full qTail) ∧
      ((ptsTo dstRk .full (leBytes32 w0) ∗ ptsTo (dstRk + 4#64) .full (leBytes128 q4) ∗
          ptsTo (dstRk + 0x14#64) .full (leBytes64 x20) ∗ ptsTo (dstRk + 0x1c#64) .full (leBytes32 w28)) ⊢
        ptsTo dstRk .full sendRk) ∧
      ((ptsTo dstCk .full (leBytes32 ck0) ∗ ptsTo (dstCk + 4#64) .full (leBytes128 ck4) ∗
          ptsTo (dstCk + 0x14#64) .full (leBytes128 qTail)) ⊢ ChainKeyAt dstCk .full sendCk) := by
  let ckBs := keyToBytes32 sendCk.key; have hck32 : ckBs.length = 32 := by simp [ckBs, keyToBytes32]
  let w0 := word32OfBytesLE sendRk 0; let q4 := word128OfBytesLE (sendRk.drop 4) 0
  let x20 := word64OfBytesLE (sendRk.drop 20) 0; let w28 := word32OfBytesLE (sendRk.drop 28) 0
  let ck0 := word32OfBytesLE ckBs 0; let ck4 := word128OfBytesLE (ckBs.drop 4) 0
  let qTail := word128OfBytesLE (ckBs.drop 20 ++ leBytes32 sendCk.index) 0
  have ew0 : leBytes32 w0 = sendRk.take 4 := by
    simpa only [List.drop_zero] using AtomSep.Pure.leBytes32_word32OfBytesLE (xs := sendRk) (off := 0) (by omega)
  have eq4 : leBytes128 q4 = (sendRk.drop 4).take 16 := by
    simpa only [List.drop_zero] using AtomSep.Pure.leBytes128_word128OfBytesLE (xs := sendRk.drop 4) (off := 0) (by simp [hrk32])
  have ex20 : leBytes64 x20 = (sendRk.drop 20).take 8 := by
    simpa only [List.drop_zero] using AtomSep.Pure.leBytes64_word64OfBytesLE (xs := sendRk.drop 20) (off := 0) (by simp [hrk32])
  have ew28 : leBytes32 w28 = sendRk.drop 28 := by
    rw [AtomSep.Pure.leBytes32_word32OfBytesLE (xs := sendRk.drop 28) (off := 0) (by simp [hrk32]),
      List.drop_zero, List.take_of_length_le (by simp [hrk32])]
  have hrk_eq : leBytes32 w0 ++ (leBytes128 q4 ++ (leBytes64 x20 ++ leBytes32 w28)) = sendRk := by
    rw [ew0, eq4, ex20, ew28,
      show (sendRk.drop 20).take 8 ++ sendRk.drop 28 = sendRk.drop 20 by
        simpa [List.drop_drop] using List.take_append_drop 8 (sendRk.drop 20),
      show (sendRk.drop 4).take 16 ++ sendRk.drop 20 = sendRk.drop 4 by
        simpa [List.drop_drop] using List.take_append_drop 16 (sendRk.drop 4), List.take_append_drop]
  have eck0 : leBytes32 ck0 = ckBs.take 4 := by
    simpa only [List.drop_zero] using AtomSep.Pure.leBytes32_word32OfBytesLE (xs := ckBs) (off := 0) (by omega)
  have eck4 : leBytes128 ck4 = (ckBs.drop 4).take 16 := by
    simpa only [List.drop_zero] using AtomSep.Pure.leBytes128_word128OfBytesLE (xs := ckBs.drop 4) (off := 0) (by simp [hck32])
  have eqTail : leBytes128 qTail = ckBs.drop 20 ++ leBytes32 sendCk.index := by
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (xs := ckBs.drop 20 ++ leBytes32 sendCk.index) (off := 0) (by simp [hck32]),
      List.drop_zero, List.take_of_length_le (by simp [hck32])]
  have hck_eq : leBytes32 ck0 ++ (leBytes128 ck4 ++ ckBs.drop 20) = ckBs := by
    rw [eck0, eck4,
      show (ckBs.drop 4).take 16 ++ ckBs.drop 20 = ckBs.drop 4 by
        simpa [List.drop_drop] using List.take_append_drop 16 (ckBs.drop 4), List.take_append_drop]
  have hrk_pts : ∀ p : BitVec 64, ptsTo p .full sendRk =
      (ptsTo p .full (leBytes32 w0) ∗ ptsTo (p + 4#64) .full (leBytes128 q4) ∗
       ptsTo (p + 0x14#64) .full (leBytes64 x20) ∗ ptsTo (p + 0x1c#64) .full (leBytes32 w28)) := fun p => by
    conv_lhs => rw [← hrk_eq]
    rw [← ptsTo_append_len p (leBytes32 w0) _ 4 rfl (by simp),
      ← ptsTo_append_len (p + 4#64) (leBytes128 q4) _ 16 rfl (by simp),
      ← ptsTo_append_len ((p + 4#64) + 16#64) (leBytes64 x20) (leBytes32 w28) 8 rfl (by simp)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hck_pts : ∀ p : BitVec 64, (ptsTo p .full ckBs ∗ ptsToU32 (p + 0x20#64) .full sendCk.index) =
      (ptsTo p .full (leBytes32 ck0) ∗ ptsTo (p + 4#64) .full (leBytes128 ck4) ∗
       ptsTo (p + 0x14#64) .full (leBytes128 qTail)) := fun p => by
    dsimp only [ptsToU32]; conv_lhs => rw [← hck_eq]
    rw [← ptsTo_append_len p (leBytes32 ck0) _ 4 rfl (by simp [hck32]),
      ← ptsTo_append_len (p + 4#64) (leBytes128 ck4) _ 16 rfl (by simp [hck32]),
      eqTail, ← ptsTo_append_len (p + 0x14#64) (ckBs.drop 20) (leBytes32 sendCk.index) 12 (by simp [hck32]) (by simp)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
  refine ⟨w0, w28, ck0, x20, q4, ck4, qTail, ?_,
    by rw [hrk_pts dstRk]; sep_perm,
    by dsimp only [ChainKeyAt]; rw [pure_eq_emp hdstCk, emp_sepConj, hck_pts dstCk]; sep_perm⟩
  dsimp only [ChainKeyAt]
  refine Entails.trans (by sep_perm : _ ⊢ ⌜(sret + 0x24#64).toNat + 36 ≤ 2 ^ 64⌝ ∗
    (ptsTo (sret + 4#64) .full sendRk ∗ (ptsTo (sret + 0x24#64) .full ckBs ∗
      ptsToU32 ((sret + 0x24#64) + 0x20#64) .full sendCk.index))) ?_
  refine pure_sepConj_elim_left fun _ => ?_
  rw [hrk_pts (sret + 4#64), hck_pts (sret + 0x24#64)]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hstrad : (ptsTo (sret + 0x20#64) .full (leBytes32 w28) ∗ ptsTo (sret + 0x24#64) .full (leBytes32 ck0)) =
      ptsTo (sret + 0x20#64) .full (leBytes64 (w28.zeroExtend 64 ||| (ck0.zeroExtend 64 <<< 32))) := by
    rw [leBytes64_pack32]; simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
      ptsTo_append_len (sret + 0x20#64) (leBytes32 w28) (leBytes32 ck0) 4 rfl (by simp)
  dsimp only [ptsToU32, ptsToU64, ptsToU128]
  refine Entails.trans (by sep_frame; exact Entails.rfl :
    _ ⊢ (ptsTo (sret + 0x20#64) .full (leBytes32 w28) ∗ ptsTo (sret + 0x24#64) .full (leBytes32 ck0)) ∗ _) ?_
  rw [hstrad]; sep_perm

private theorem fold_spqrParamsOwn (p authPtr : BitVec 64) {pqrKey pad4 : List (BitVec 8)} (selfS : Bool)
    (hp : p.toNat + 0x28 ≤ 2 ^ 64) (hpad : pad4.length = 4) (hauth_ne : authPtr ≠ 0#64)
    (hpqr32 : pqrKey.length = 32) (hauth_bnd : authPtr.toNat + 32 ≤ 2 ^ 64) :
    (ptsTo p .full (leBytes64 authPtr) ∗ ptsTo (p + 8#64) .full (leBytes64 32#64) ∗
      ptsTo (p + 0x10#64) .full (leBytes32 (if selfS then 0xffffffff#32 else 25000#32)) ∗
      ptsTo (p + 0x14#64) .full (leBytes32 2000#32) ∗
      ptsTo (p + 0x18#64) .full (leBytes64 0x0000000100000000#64) ∗
      ptsTo (p + 0x20#64) .full (leBytes32 1#32) ∗ ptsTo (p + 0x24#64) .full pad4 ∗
      ptsTo authPtr .full pqrKey) ⊢
      SpqrParamsOwn p authPtr .full .full (initSpqrParams pqrKey selfS) := by
  have hd0 : ptsTo (p + 0x18#64) .full (leBytes64 0x0000000100000000#64) =
      (ptsToU32 (p + 0x18#64) .full 0#32 ∗ ptsToU32 (p + 0x1c#64) .full 1#32) := by
    have h := (ptsToU32_pair_eq (p + 0x18#64) 0#32 1#32).symm
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at h; exact h
  rw [hd0]; unfold SpqrParamsOwn; refine Entails.trans ?_ (sepExists_intro _ pad4); dsimp only [initSpqrParams]
  rw [pure_eq_emp ⟨hp, hpad, hauth_ne, by omega, by omega⟩, emp_sepConj,
    show BitVec.ofNat 64 pqrKey.length = 32#64 by simp [hpqr32]]
  dsimp only [ptsToU64, ptsToU32, CryptoVerification.LibsignalSpqrV1.Direction.toI32,
    CryptoVerification.LibsignalSpqrV1.Version.toI32]; sep_perm



local macro "b02_coins_call" env:ident "," dqTape:ident "," rb0:ident "," np1:ident "," tape1:ident "," hsimd:ident ","
    w:ident "," sOff:term "," locOff:num "," k:num : tactic =>
  `(tactic| (
    sym_steps to $locOff
    b02_call $w, $sOff, $locOff, ($env).hpl.no_veneers,
      (bug02_coins4_step_ok $env $dqTape ((MachineRegs.sp $rb0 - 7392#64) + 0x15f0#64) $np1 $tape1 $k)
    have cs := ‹CalleeSavedPreserved _ _›
    replace $hsimd := simdCsEq_of_cs $hsimd cs
    clear cs))

local macro "b02_coins8" env:ident "," dqTape:ident "," rb0:ident "," np1:ident "," tape1:ident "," hsimd:ident ","
    w:ident "," sOff:term "," o0:num "," k0:num "," o1:num "," k1:num "," o2:num "," k2:num "," o3:num "," k3:num ","
    o4:num "," k4:num "," o5:num "," k5:num "," o6:num "," k6:num "," o7:num "," k7:num : tactic =>
  `(tactic| (
    b02_coins_call $env, $dqTape, $rb0, $np1, $tape1, $hsimd, $w, $sOff, $o0, $k0
    b02_coins_call $env, $dqTape, $rb0, $np1, $tape1, $hsimd, $w, $sOff, $o1, $k1
    b02_coins_call $env, $dqTape, $rb0, $np1, $tape1, $hsimd, $w, $sOff, $o2, $k2
    b02_coins_call $env, $dqTape, $rb0, $np1, $tape1, $hsimd, $w, $sOff, $o3, $k3
    b02_coins_call $env, $dqTape, $rb0, $np1, $tape1, $hsimd, $w, $sOff, $o4, $k4
    b02_coins_call $env, $dqTape, $rb0, $np1, $tape1, $hsimd, $w, $sOff, $o5, $k5
    b02_coins_call $env, $dqTape, $rb0, $np1, $tape1, $hsimd, $w, $sOff, $o6, $k6
    b02_coins_call $env, $dqTape, $rb0, $np1, $tape1, $hsimd, $w, $sOff, $o7, $k7))

private theorem bug02_coins_all_b84_to_fa8 {rb0 rb : MachineRegs} {rem : Nat} {dqTape : Dfrac} {Keep : SepProp}
    {post : BitVec 64 → SepProp} (sretPtr np1 : BitVec 64) (tape1 : List (BitVec 8))
    (env : Bug02InitiateEnv onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (_hf_le : 7392 ≤ rb0.sp.toNat) (hrem : 80 ≤ rem)
    (hsp : rb.sp = rb0.sp - 7392#64) (hx19 : rb.x19 = sretPtr)
    (hx20 : rb.x20 = (rb0.sp - 7392#64) + 0x338#64) (hx21 : rb.x21 = (rb0.sp - 7392#64) + 0x378#64)
    (hx29 : rb.x29 = (rb0.sp - 7392#64) + 0x1c80#64) (hsimd : SimdCsEq rb0 rb)
    (hk : ∀ rFac : MachineRegs, let spF := rb0.sp - 7392#64
      rFac.sp = spF → rFac.x0 = spF + 0x9b0#64 → rFac.x1 = spF + 0xfd0#64 → rFac.x8 = spF + 0x15f0#64 →
      rFac.x19 = sretPtr → rFac.x20 = spF + 0x338#64 → rFac.x21 = spF + 0x378#64 →
      rFac.x29 = spF + 0x1c80#64 → SimdCsEq rb0 rFac →
      Reaches onExit (pl.atomAddr bug02InitiateAtom.id + 0xfa8#64)
        (ctx ∗ regsOwn rFac ∗ StackBelow spF rem ∗ ptsToUninit (spF + 0x08#64) 0x5c ∗ ptsToUninit (spF + 0x68#64) 4 ∗
          ptsTo (spF + 0xfd0#64) .full (initKemCoins tape1) ∗ ptsToUninit (spF + 0x15f0#64) 4 ∗
          CoinsState pl dqTape (np1 + BitVec.ofNat 64 (min tape1.length 128)) (tape1.drop 128) ∗ Keep) post) :
    let spF := rb0.sp - 7392#64
    Reaches onExit (pl.atomAddr bug02InitiateAtom.id + 0xb84#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit (spF + 0x08#64) 0x5c ∗
        ptsToUninit (spF + 0x68#64) 4 ∗ ptsToUninit (spF + 0xfd0#64) 32 ∗ ptsToUninit (spF + 0x15f0#64) 4 ∗
        CoinsState pl dqTape np1 tape1 ∗ Keep) post := by
  intro spF
  have h15f0_4 : ((rb0.sp - 7392#64) + 0x15f0#64).toNat + 4 ≤ 2 ^ 64 := by bv_omega
  have hc0 : CoinsState pl dqTape np1 tape1 = CoinsState pl dqTape (npAfter np1 tape1 0) (tape1.drop (4 * 0)) := by
    dsimp only [npAfter]; simp
  rw [hc0]; clear hc0
  b02_split_uninit spF + 0x08#64, 0x5c, [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4]
  b02_enter b02Win0b84, 0xb84, 0x0, env.hcode, env.hpl.no_veneers, b02Win0b84_ok
  rw [regs_eq_of_fields rb { rb with
      sp := spF, x19 := sretPtr, x20 := spF + 0x338#64, x21 := spF + 0x378#64, x29 := spF + 0x1c80#64 }
    (h19 := hx19) (h20 := hx20) (h21 := hx21) (h29 := hx29) (hsp := hsp)]; dsimp only [spF]
  b02_coins8 env, dqTape, rb0, np1, tape1, hsimd, b02Win0b84, 0xb84,
    0x10, 0, 0x2c, 1, 0x48, 2, 0x64, 3, 0x80, 4, 0x9c, 5, 0xb8, 6, 0xd4, 7
  b02_exit ctx 0xc5c#64
  b02_enter b02Win0c5c, 0xc5c, 0x0, env.hcode, env.hpl.no_veneers, b02Win0c5c_ok
  b02_coins8 env, dqTape, rb0, np1, tape1, hsimd, b02Win0c5c, 0xc5c,
    0x18, 8, 0x34, 9, 0x50, 10, 0x6c, 11, 0x88, 12, 0xa4, 13, 0xc0, 14, 0xdc, 15
  b02_exit ctx 0xd3c#64
  b02_enter b02Win0d3c, 0xd3c, 0x0, env.hcode, env.hpl.no_veneers, b02Win0d3c_ok
  b02_coins8 env, dqTape, rb0, np1, tape1, hsimd, b02Win0d3c, 0xd3c,
    0x18, 16, 0x34, 17, 0x50, 18, 0x6c, 19, 0x88, 20, 0xa4, 21, 0xc0, 22, 0xdc, 23
  b02_exit ctx 0xe1c#64
  b02_enter b02Win0e1c, 0xe1c, 0x0, env.hcode, env.hpl.no_veneers, b02Win0e1c_ok
  b02_coins8 env, dqTape, rb0, np1, tape1, hsimd, b02Win0e1c, 0xe1c,
    0x18, 24, 0x30, 25, 0x48, 26, 0x60, 27, 0x78, 28, 0x90, 29, 0xa8, 30, 0xc0, 31
  b02_exit ctx 0xee0#64
  have hjoin22 := coinsSlots_to_pairs (rb0.sp - 7392#64) tape1 1 0x60#64 11
  simp only [coinsSlots, BitVec.reduceSub, sepConj_emp] at hjoin22
  refine reaches_apply_sub hjoin22 (by sep_frame; exact Entails.rfl) ?_
  b02_split_uninit (rb0.sp - 7392#64) + 0xfd0#64, 32, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
  b02_enter b02Win0ee0, 0xee0, 0x0, env.hcode, env.hpl.no_veneers, b02Win0ee0_ok
  simp only [coinsPairs, BitVec.reduceSub, sepConj_emp]
  sym_steps to 0xc8; sym_bind_regs rFac
  have hfold_pairs := bupd_coinsPairs (rb0.sp - 7392#64) tape1 1 0x5c#64 10 (by decide)
  simp only [coinsPairs, BitVec.reduceSub, sepConj_emp] at hfold_pairs
  b02_forget [hfold_pairs, bupd_u32 ((rb0.sp - 7392#64) + 0x08#64),
    bupd_u32 ((rb0.sp - 7392#64) + 0x68#64), bupd_u32 ((rb0.sp - 7392#64) + 0x15f0#64)]
  b02_merge_uninit (rb0.sp - 7392#64) + 0x08#64, 0x5c, [4, 88]
  have hjoin32 : coinsBytes ((rb0.sp - 7392#64) + 0xfd0#64) tape1 0 32 ⊢
      ptsTo ((rb0.sp - 7392#64) + 0xfd0#64) .full (initKemCoins tape1) :=
    coinsBytes_join _ tape1
  refine reaches_apply_sub hjoin32
    (by simp only [coinsBytes, BitVec.add_zero, BitVec.add_assoc, sepConj_emp]; sep_frame; exact Entails.rfl) ?_
  b02_exit ctx 0xfa8#64
  exact Reaches.mono_pre (by dsimp only [npAfter]; sep_perm)
    (hk rFac rfl rfl rfl rfl rfl rfl rfl rfl (simdCsEq_v8_15 hsimd))


/-! ## 3. `encapsulate`, `Ciphertext::serialize`, & `HandshakeKeys::derive` (`+0x0fa8..+0x1098`) -/

private theorem bug02_encaps_derive_fa8_to_1098 {Keep : SepProp} {rb0 rFac : MachineRegs}
    {rem pa3 sa3 : Nat} {post : BitVec 64 → SepProp}
    (sretPtr secBuf : BitVec 64) (kpkRaw tape1 dh1 dh2 dh3 : List (BitVec 8))
    (env : Bug02InitiateEnv onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7392 ≤ rb0.sp.toNat)
    (hrem : 128 + m.mallocStackNeed + m.freeStackNeed + pops.callStack ≤ rem)
    (hkpk_len : kpkRaw.length = 1568) (hterm : Kyber1024EncapsTerminates kpkRaw)
    (hsec_len : (List.replicate 32 0xff#8 ++ dh1 ++ dh2 ++ dh3).length = 128)
    (hsec_ne : secBuf ≠ 0#64) (hsec_bnd : secBuf.toNat + 192 ≤ 2 ^ 64)
    (hpa3 : 623616 ≤ pa3) (hsa3 : 96 ≤ sa3)
    (hF_sp : rFac.sp = rb0.sp - 7392#64) (hF_0 : rFac.x0 = (rb0.sp - 7392#64) + 0x9b0#64)
    (hF_1 : rFac.x1 = (rb0.sp - 7392#64) + 0xfd0#64) (hF_8 : rFac.x8 = (rb0.sp - 7392#64) + 0x15f0#64)
    (hF_19 : rFac.x19 = sretPtr) (hF_20 : rFac.x20 = (rb0.sp - 7392#64) + 0x338#64)
    (hF_21 : rFac.x21 = (rb0.sp - 7392#64) + 0x378#64) (hF_29 : rFac.x29 = (rb0.sp - 7392#64) + 0x1c80#64)
    (hF_simd : SimdCsEq rb0 rFac)
    (hok : ∀ (ctPtr ctLen : BitVec 64) paS saS (rEnd : MachineRegs),
      let spF := rb0.sp - 7392#64
      let (ctBs, ssBs) := pops.kyberEncaps kpkRaw (initKemCoins tape1)
      let (rk, ck, pqrKey) := pops.deriveKeys (initBuildSecrets dh1 dh2 dh3 none ssBs)
      ctBs.length = 1568 → pa3 - 623616 ≤ paS → sa3 - 96 ≤ saS →
      rEnd.sp = spF → rEnd.x19 = sretPtr → rEnd.x20 = spF + 0x338#64 →
      rEnd.x21 = spF + 0x378#64 → rEnd.x29 = spF + 0x1c80#64 → SimdCsEq rb0 rEnd →
      Reaches onExit (pl.atomAddr bug02InitiateAtom.id + 0x1098#64)
        (ctx ∗ regsOwn rEnd ∗ StackBelow spF rem ∗ ptsToUninit spF 0x60 ∗
          ptsToU64 (spF + 0x60#64) .full ctPtr ∗ ptsToU64 (spF + 0x68#64) .full ctLen ∗
          BoxSliceRegsOwn m.Block ctPtr ctLen (8#8 :: ctBs) ∗
          HandshakeKeysAt (spF + 0x920#64) .full rk ck pqrKey ∗
          ptsToUninit (spF + 0x984#64) 0x12fc ∗ m.Heap paS saS ∗ Keep) post) :
    let spF := rb0.sp - 7392#64
    let secPrefix := List.replicate 32 0xff#8 ++ dh1 ++ dh2 ++ dh3
    Reaches onExit (pl.atomAddr bug02InitiateAtom.id + 0xfa8#64)
      (ctx ∗ regsOwn rFac ∗ StackBelow spF rem ∗ ptsToUninit spF 8 ∗ ptsToUninit (spF + 0x08#64) 0x58 ∗
        ptsToUninit (spF + 0x60#64) 8 ∗ ptsToUninit (spF + 0x68#64) 8 ∗
        ptsToUninit (spF + 0x920#64) 100 ∗ ptsToUninit (spF + 0x984#64) 0x2c ∗
        ptsTo (spF + 0x9b0#64) .full kpkRaw ∗ ptsTo (spF + 0xfd0#64) .full (initKemCoins tape1) ∗
        ptsToUninit (spF + 0xff0#64) 0x600 ∗ ptsToUninit (spF + 0x15f0#64) 4 ∗
        ptsToUninit (spF + 0x15f4#64) 1596 ∗ ptsToUninit (spF + 0x1c30#64) 32 ∗
        ptsTo (spF + 0x1c50#64) .full (leBytes64 192#64 ++ leBytes64 secBuf) ∗
        ptsToU64 (spF + 0x1c60#64) .full 128#64 ∗ ptsToUninit (spF + 0x1c68#64) 0x18 ∗
        ptsTo secBuf .full secPrefix ∗ ptsToUninit (secBuf + 128#64) 64 ∗
        m.Block secBuf 192 ∗ m.Heap pa3 sa3 ∗ Keep) post := by
  intro spF secPrefix; dsimp only [spF]
  have hbnds : ((rb0.sp - 7392#64) + 0xfd0#64).toNat + 1568 ≤ 2 ^ 64 ∧
      ((rb0.sp - 7392#64) + 0x15f0#64).toNat + 1568 ≤ 2 ^ 64 ∧
      ((rb0.sp - 7392#64) + 0x15f0#64).toNat + 16 ≤ 2 ^ 64 := ⟨by bv_omega, by bv_omega, by bv_omega⟩
  rcases hbnds with ⟨hfd0_1568, h15f0_1568, h15f0_16⟩
  have hc32 : mallocPhysCost 32 ≤ 207872 ∧ mallocSlotsCost 32 ≤ 32 := ⟨mallocPhysCost_le_of_le_1600 (by decide), mallocSlotsCost_le_32 32⟩
  have hc1568 : mallocPhysCost 1568 ≤ 207872 ∧ mallocSlotsCost 1568 ≤ 32 := ⟨mallocPhysCost_le_of_le_1600 (by decide), mallocSlotsCost_le_32 1568⟩
  have hc1569 : mallocPhysCost 1569 ≤ 207872 ∧ mallocSlotsCost 1569 ≤ 32 := ⟨mallocPhysCost_le_of_le_1600 (by decide), mallocSlotsCost_le_32 1569⟩
  b02_merge_uninit (rb0.sp - 7392#64) + 0x15f0#64, 1600, [4, 1596]
  b02_enter b02Win0fa8, 0xfa8, 0x0, env.hcode, env.hpl.no_veneers, b02Win0fa8_ok
  rw [regs_eq_of_fields rFac { rFac with
      sp := rb0.sp - 7392#64, x0 := (rb0.sp - 7392#64) + 0x9b0#64, x1 := (rb0.sp - 7392#64) + 0xfd0#64,
      x8 := (rb0.sp - 7392#64) + 0x15f0#64, x19 := sretPtr, x20 := (rb0.sp - 7392#64) + 0x338#64,
      x21 := (rb0.sp - 7392#64) + 0x378#64, x29 := (rb0.sp - 7392#64) + 0x1c80#64 }
    (h0 := hF_0) (h1 := hF_1) (h8 := hF_8) (h19 := hF_19) (h20 := hF_20) (h21 := hF_21) (h29 := hF_29) (hsp := hF_sp)]
  b02_call b02Win0fa8, 0xfa8, 0x0, env.hpl.no_veneers,
    (env.kyber_encaps_ok ((rb0.sp - 7392#64) + 0x15f0#64) ((rb0.sp - 7392#64) + 0x9b0#64)
      ((rb0.sp - 7392#64) + 0xfd0#64) .full .full kpkRaw (initKemCoins tape1))
  have hcsE := ‹CalleeSavedPreserved _ _›
  let ctBs := (pops.kyberEncaps kpkRaw (initKemCoins tape1)).1
  let ssBs := (pops.kyberEncaps kpkRaw (initKemCoins tape1)).2
  obtain ⟨hct_len0, hss_len0⟩ := env.encaps_len kpkRaw (initKemCoins tape1) hkpk_len (initKemCoins_length tape1)
  have hct_len : ctBs.length = 1568 := hct_len0
  have hss_len : ssBs.length = 32 := hss_len0
  sep_rw [Entails.of_eq (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
    (ptsTo_append_len ((rb0.sp - 7392#64) + 0x15f0#64) ctBs ssBs 1568 hct_len (by omega)).symm)]
  b02_forget [bupd_pts ((rb0.sp - 7392#64) + 0xfd0#64) (initKemCoins_length tape1)]
  b02_merge_uninit (rb0.sp - 7392#64) + 0xfd0#64, 1568, [32, 0x600]
  sym_steps to 0x14; sym_bind_regs rMcCt
  have hdst_mc1 : rMcCt.x0.toNat + (1568#64 : BitVec 64).toNat ≤ 2 ^ 64 := hfd0_1568
  have hsrc_mc1 : rMcCt.x1.toNat + (1568#64 : BitVec 64).toNat ≤ 2 ^ 64 := h15f0_1568
  have hlen_mc1 : ctBs.length = (1568#64 : BitVec 64).toNat := hct_len
  b02_call b02Win0fa8, 0xfa8, 0x14, env.hpl.no_veneers, (bug02_memcpy_uninit_ok env .full ctBs)
  have hcsMc1 := ‹CalleeSavedPreserved _ _›
  have hss_qp := split32_qpair ((rb0.sp - 7392#64) + 0x1c10#64) .full ssBs hss_len
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hss_qp
  sep_rw [Entails.of_eq hss_qp]
  sym_steps to 0x24
  b02_call b02Win0fa8, 0xfa8, 0x24, env.hpl.no_veneers, (bug02_rust_no_alloc_shim_ok env)
  have hcsS1 := ‹CalleeSavedPreserved _ _›
  sym_steps to 0x30; sym_bind_regs rReq1
  rw [regs_eq_of_fields rReq1 { rReq1 with x0 := 32#64, x1 := 1#64 } (h0 := rfl) (h1 := rfl)]
  have hpa_32 : mallocPhysCost 32 ≤ pa3 := by omega
  have hsa_32 : mallocSlotsCost 32 ≤ sa3 := by omega
  b02_call b02Win0fa8, 0xfa8, 0x30, env.hpl.no_veneers, (bug02_rust_alloc_ok env pa3 sa3)
  have hcsA1 := ‹CalleeSavedPreserved _ _›
  sym_open_inv as ⟨hss_ne, _, _, hss_bnd0⟩
  have hss_bnd : _ + 32 ≤ 2 ^ 64 := Nat.add_le_add_right hss_bnd0 32
  let pa3a := pa3 - mallocPhysCost 32; let sa3a := sa3 - mallocSlotsCost 32
  sym_branch hz1; · exact False.elim (hss_ne (beq_iff_eq.mp hz1))
  sym_steps to 0x44; sym_bind_regs rSs
  b02_call b02Win0fa8, 0xfa8, 0x44, env.hpl.no_veneers, (bug02_rust_no_alloc_shim_ok env)
  have hcsS2 := ‹CalleeSavedPreserved _ _›
  sym_steps to 0x50; sym_bind_regs rReq2
  rw [regs_eq_of_fields rReq2 { rReq2 with x0 := 1568#64, x1 := 1#64 } (h0 := rfl) (h1 := rfl)]
  have hpa_1568 : mallocPhysCost 1568 ≤ pa3a := by omega
  have hsa_1568 : mallocSlotsCost 1568 ≤ sa3a := by omega
  b02_call b02Win0fa8, 0xfa8, 0x50, env.hpl.no_veneers, (bug02_rust_alloc_ok env pa3a sa3a)
  have hcsA2 := ‹CalleeSavedPreserved _ _›
  sym_open_inv as ⟨hct_ne, _, _, hct_bnd0⟩
  have hct_bnd : _ + 1568 ≤ 2 ^ 64 := Nat.add_le_add_right hct_bnd0 1568
  let pa3b := pa3a - mallocPhysCost 1568; let sa3b := sa3a - mallocSlotsCost 1568
  sym_branch hz2; · exact False.elim (hct_ne (beq_iff_eq.mp hz2))
  sym_steps to 0x68; sym_bind_regs rMc2
  have hct_bv : BitVec.ofNat 64 ctBs.length = 1568#64 := by rw [hct_len]
  have hdst_mc2 : rMc2.x0.toNat + (BitVec.ofNat 64 ctBs.length).toNat ≤ 2 ^ 64 := by rw [hct_bv]; exact hct_bnd
  have hsrc_mc2 : rMc2.x1.toNat + (BitVec.ofNat 64 ctBs.length).toNat ≤ 2 ^ 64 := by rw [hct_bv]; exact hfd0_1568
  have hlen_mc2 : ctBs.length = (BitVec.ofNat 64 ctBs.length).toNat := by rw [hct_bv, hct_len]; rfl
  rw [regs_eq_of_fields rMc2 { rMc2 with x2 := BitVec.ofNat 64 ctBs.length } (h2 := hct_bv.symm)]
  b02_call b02Win0fa8, 0xfa8, 0x68, env.hpl.no_veneers, (bug02_memcpy_uninit_ok env .full ctBs)
  have hcsMc2 := ‹CalleeSavedPreserved _ _›
  b02_forget [bupd_pts ((rb0.sp - 7392#64) + 0x15f0#64) hct_len]
  b02_split_uninit (rb0.sp - 7392#64) + 0x15f0#64, 1568, [8, 8, 1552]
  sym_steps to 0x7c
  have hser_pa : mallocPhysCost 1569 ≤ pa3b := by omega
  have hser_sa : mallocSlotsCost 1569 ≤ sa3b := by omega
  b02_call b02Win0fa8, 0xfa8, 0x7c, env.hpl.no_veneers,
    (bug02_kem_ct_serialize_borrowed_ok env ((rb0.sp - 7392#64) + 0x15f0#64) rMc2.x0 hct_len pa3b sa3b)
  have hcsSer := ‹CalleeSavedPreserved _ _›; sym_bind_regs rSer
  b02_forget [bupd_pts rMc2.x0 hct_len]
  b02_exit ctx 0x1028#64
  -- Stage 3b (`0x1028..0x1098`): dealloc `ctBuf`/`ssBuf`, `HandshakeKeys::derive`, dealloc `secBuf`
  let paS := pa3b - mallocPhysCost 1569; let saS := sa3b - mallocSlotsCost 1569
  b02_enter b02Win1028, 0x1028, 0x0, env.hcode, env.hpl.no_veneers, b02Win1028_ok
  b02_merge_uninit (rb0.sp - 7392#64) + 0x60#64, 16, [8, 8]
  sym_steps to 0x10
  b02_call b02Win1028, 0x1028, 0x10, env.hpl.no_veneers, (bug02_dealloc_ok env rMc2.x0 1568 paS saS)
  have hcsF1 := ‹CalleeSavedPreserved _ _›
  b02_split_uninit secBuf + 128#64, 64, [32, 32]
  sym_steps to 0x44
  sep_rw [Entails.of_eq (show ptsTo rSs.x26 .full
      (leBytes128 (word128OfBytesLE ssBs 0) ++ leBytes128 (word128OfBytesLE (ssBs.drop 16) 0)) =
      ptsTo rSs.x26 .full ssBs by rw [← ptsToU128_pair_eq, ← split32_qpair _ .full _ hss_len])]
  b02_forget [bupd_pts rSs.x26 hss_len]
  b02_call b02Win1028, 0x1028, 0x44, env.hpl.no_veneers, (bug02_dealloc_ok env rSs.x26 32 paS saS)
  have hcsF2 := ‹CalleeSavedPreserved _ _›
  have hsec_join : (ptsTo secBuf .full secPrefix ∗ ptsTo (secBuf + 128#64) .full
      (leBytes128 (word128OfBytesLE ssBs 0) ++ leBytes128 (word128OfBytesLE (ssBs.drop 16) 0))) =
      ptsTo secBuf .full (initBuildSecrets dh1 dh2 dh3 none ssBs) := by
    rw [← ptsToU128_pair_eq, ← split32_qpair _ .full _ hss_len]
    simpa only [initBuildSecrets, Option.getD_none, List.append_nil] using
      ptsTo_append_len secBuf secPrefix ssBs 128 hsec_len (by omega)
  sep_rw [Entails.of_eq hsec_join]
  have hsecrets_len : (initBuildSecrets dh1 dh2 dh3 none ssBs).length = 160 := by
    simp only [initBuildSecrets, Option.getD_none, List.append_nil, List.length_append]
    simp only [List.length_append] at hsec_len; omega
  sym_steps to 0x58; sym_bind_regs rDer
  rw [regs_eq_of_fields rDer { rDer with x1 := BitVec.ofNat 64 (initBuildSecrets dh1 dh2 dh3 none ssBs).length }
    (h1 := by dsimp only [rDer]; rw [hsecrets_len])]
  b02_call b02Win1028, 0x1028, 0x58, env.hpl.no_veneers,
    (env.handshake_keys_derive_ok ((rb0.sp - 7392#64) + 0x920#64) secBuf .full
      (initBuildSecrets dh1 dh2 dh3 none ssBs) paS saS)
  have hcsD := ‹CalleeSavedPreserved _ _›
  b02_forget [bupd_pts secBuf hsecrets_len]
  b02_merge_uninit secBuf, 192, [160, 32]
  sym_steps to 0x6c
  b02_call b02Win1028, 0x1028, 0x6c, env.hpl.no_veneers, (bug02_dealloc_ok env secBuf 192 paS saS)
  have hcsF3 := ‹CalleeSavedPreserved _ _›; sym_bind_regs rEnd
  b02_forget [bupd_pts ((rb0.sp - 7392#64) + 0x9b0#64) hkpk_len,
    bupd_pts ((rb0.sp - 7392#64) + 0xfd0#64) hct_len,
    bupd_u64 ((rb0.sp - 7392#64) + 0x15f0#64), bupd_u64 ((rb0.sp - 7392#64) + 0x15f8#64),
    bupd_u128 ((rb0.sp - 7392#64) + 0x1c10#64), bupd_u128 ((rb0.sp - 7392#64) + 0x1c20#64),
    bupd_raw ((rb0.sp - 7392#64) + 0x1c30#64), bupd_raw ((rb0.sp - 7392#64) + 0x1c50#64),
    bupd_u64 ((rb0.sp - 7392#64) + 0x1c60#64)]
  b02_merge_uninit (rb0.sp - 7392#64) + 0x984#64, 0x12fc, [0x2c, 1568, 1568, 8, 8, 1552, 16, 16, 32, 16, 8, 0x18]
  b02_merge_uninit rb0.sp - 7392#64, 0x60, [8, 0x58]
  simp only [← ptsToU64_pair_eq ((rb0.sp - 7392#64) + 0x60#64), BitVec.add_assoc, BitVec.reduceAdd]
  b02_exit ctx 0x1098#64
  have hsimd_ser : SimdCsEq rb0 rSer :=
    simdCsEq_of_cs (simdCsEq_v8_15 (simdCsEq_of_cs (simdCsEq_v8_15 (simdCsEq_of_cs (simdCsEq_v8_15
      (simdCsEq_of_cs (simdCsEq_v8_15 (simdCsEq_of_cs (simdCsEq_v8_15 (simdCsEq_of_cs (simdCsEq_v8_15
        (simdCsEq_of_cs (simdCsEq_v8_15 (simdCsEq_of_cs (simdCsEq_v8_15 hF_simd) hcsE)) hcsMc1)) hcsS1)) hcsA1)) hcsS2)) hcsA2)) hcsMc2)) hcsSer
  exact Reaches.mono_pre (by sep_perm)
    (hok rSer.x0 rSer.x1 paS saS rEnd hct_len (by omega) (by omega) rfl rfl rfl rfl rfl
      (simdCsEq_of_cs (simdCsEq_v8_15 (simdCsEq_of_cs (simdCsEq_v8_15
        (simdCsEq_of_cs (simdCsEq_v8_15 (simdCsEq_of_cs (simdCsEq_v8_15 hsimd_ser) hcsF1)) hcsF2)) hcsD)) hcsF3))

/-! ## 4. Rearrange Keys, `sendKp`, & `RootKey::create_chain` (`+0x1098..+0x1188`) -/

private theorem bug02_keys_chain_1098_to_1188 {Rest : SepProp} {rb0 r8 : MachineRegs}
    {rem pa4 sa4 : Nat} {post : BitVec 64 → SepProp}
    (sretPtr np2 : BitVec 64) {dqTape : Dfrac} (rk pqrKey tape2 : List (BitVec 8))
    (ck : ChainKey) (theirRk : PublicKey)
    (env : Bug02InitiateEnv onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7392 ≤ rb0.sp.toNat)
    (hrem : 80 + pops.callStack ≤ rem)
    (hpa : pops.callPhys ≤ pa4) (hsa : pops.callSlots ≤ sa4)
    (hsp : r8.sp = rb0.sp - 7392#64) (hx19 : r8.x19 = sretPtr)
    (hx20 : r8.x20 = (rb0.sp - 7392#64) + 0x338#64) (hx21 : r8.x21 = (rb0.sp - 7392#64) + 0x378#64)
    (hx29 : r8.x29 = (rb0.sp - 7392#64) + 0x1c80#64) (hsimd : SimdCsEq rb0 r8)
    (hk : ∀ pa5 sa5 (rB : MachineRegs), let spF := rb0.sp - 7392#64
      let sendKp := initKeyPairFromRaw32 (coinsDraw tape2 32).1 (coinsDraw_fst_length tape2 32)
      let np3 := np2 + BitVec.ofNat 64 (min tape2.length 32); let tape3 := tape2.drop 32
      pqrKey.length = 32 → pa4 - pops.callPhys ≤ pa5 → sa4 - pops.callSlots ≤ sa5 →
      rB.sp = spF → rB.x19 = sretPtr → rB.x20 = spF + 0x338#64 → rB.x21 = spF + 0x378#64 →
      rB.x22 = spF + 0xfd0#64 → rB.x25 = spF + 0x8a0#64 → rB.x26 = spF + 0x15f0#64 →
      rB.x29 = spF + 0x1c80#64 → SimdCsEq rb0 rB →
      Reaches onExit (pl.atomAddr bug02InitiateAtom.id + 0x1188#64)
        (ctx ∗ regsOwn rB ∗ StackBelow spF rem ∗ ptsToU64 (spF + 0x70#64) .full (spF + 0x3f8#64) ∗
          PublicKeyAt (spF + 0x3f8#64) .full theirRk ∗ ptsToUninit (spF + 0x5e0#64) 0x2e0 ∗
          ChainKeyAt (spF + 0x8c0#64) .full ck ∗ ptsToUninit (spF + 0x8e4#64) 0x0c ∗
          ptsTo (spF + 0x8f0#64) .full pqrKey ∗ ptsToUninit (spF + 0x910#64) 0xa0 ∗
          KeyPairAt (spF + 0x9b0#64) .full sendKp ∗ ptsToUninit (spF + 0x9f0#64) 0xc00 ∗
          CreateChainResultOwn m.Block (spF + 0x15f0#64) .full (pops.createChainEval rk theirRk sendKp.privateKey) ∗
          ptsToUninit (spF + 0x1638#64) 0x648 ∗ CoinsState pl dqTape np3 tape3 ∗ m.Heap pa5 sa5 ∗ Rest) post) :
    let spF := rb0.sp - 7392#64
    Reaches onExit (pl.atomAddr bug02InitiateAtom.id + 0x1098#64)
      (ctx ∗ regsOwn r8 ∗ StackBelow spF rem ∗ ptsToU64 (spF + 0x70#64) .full (spF + 0x3f8#64) ∗
        PublicKeyAt (spF + 0x3f8#64) .full theirRk ∗ ptsToUninit (spF + 0x5e0#64) 0x340 ∗
        HandshakeKeysAt (spF + 0x920#64) .full rk ck pqrKey ∗
        ptsToUninit (spF + 0x984#64) 0x12fc ∗ CoinsState pl dqTape np2 tape2 ∗ m.Heap pa4 sa4 ∗ Rest) post := by
  intro spF
  have hbnds : spF.toNat % 16 = 0 ∧ (spF + 0x8c0#64).toNat + 36 ≤ 2 ^ 64 ∧
      (spF + 0x9b0#64).toNat + 64 ≤ 2 ^ 64 ∧ (spF + 0x9d0#64).toNat + 32 ≤ 2 ^ 64 ∧
      spF + 0x8a0#64 ≠ 0#64 ∧ (spF + 0x15f0#64).toNat + 32 ≤ 2 ^ 64 := by
    dsimp only [spF]; exact ⟨by bv_omega, by bv_omega, by bv_omega, by bv_omega, by bv_omega, by bv_omega⟩
  rcases hbnds with ⟨hspF_al, h8c0_36, h9b0_64, h9d0_32, h8a0_ne, h15f0_32⟩
  dsimp only [HandshakeKeysAt, ChainKeyAt]; sym_open_inv as ⟨_, hrk32, hpqr32⟩
  have hck32 : (keyToBytes32 ck.key).length = 32 := by simp [keyToBytes32]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  b02_split_uninit spF + 0x5e0#64, 0x340, [0x2a0, 16, 8, 8, 8, 16, 8, 16, 16, 4, 0x0c, 8, 16, 8, 0x10]
  b02_split_uninit spF + 0x984#64, 0x12fc, [0xc6c, 16, 16, 0x670]
  sep_rw [Entails.of_eq (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using split32_8_16_8 (spF + 0x920#64) hrk32)]
  sep_rw [Entails.of_eq (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using split32_8_16_8 (spF + 0x940#64) hpqr32)]
  sep_rw [Entails.of_eq (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using split32_qpair (spF + 0x960#64) .full _ hck32)]
  b02_enter b02Win1098, 0x1098, 0x0, env.hcode, env.hpl.no_veneers, b02Win1098_ok
  rw [regs_eq_of_fields r8 { r8 with sp := spF, x19 := sretPtr, x20 := spF + 0x338#64, x21 := spF + 0x378#64, x29 := spF + 0x1c80#64 }
    (h19 := hx19) (h20 := hx20) (h21 := hx21) (h29 := hx29) (hsp := hsp)]; dsimp only [spF]
  sym_steps to 0x74
  sep_rw [Entails.of_eq (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using (split32_8_16_8 ((rb0.sp - 7392#64) + 0x8a0#64) hrk32).symm)]
  sep_rw [Entails.of_eq (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using (split32_8_16_8 ((rb0.sp - 7392#64) + 0x8f0#64) hpqr32).symm)]
  sep_rw [Entails.of_eq (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using (split32_qpair ((rb0.sp - 7392#64) + 0x8c0#64) .full _ hck32).symm)]
  sep_rw [Entails.of_eq (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using (split32_8_16_8 ((rb0.sp - 7392#64) + 0x920#64) hrk32).symm)]
  sep_rw [Entails.of_eq (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using (split32_8_16_8 ((rb0.sp - 7392#64) + 0x940#64) hpqr32).symm)]
  sep_rw [Entails.of_eq (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using (split32_qpair ((rb0.sp - 7392#64) + 0x960#64) .full _ hck32).symm)]
  have hfold_ck : (ptsTo ((rb0.sp - 7392#64) + 0x8c0#64) .full (keyToBytes32 ck.key) ∗
      ptsToU32 ((rb0.sp - 7392#64) + 0x8e0#64) .full ck.index) ⊢ ChainKeyAt ((rb0.sp - 7392#64) + 0x8c0#64) .full ck := by
    dsimp only [ChainKeyAt]; rw [pure_eq_emp h8c0_36, emp_sepConj]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
  refine reaches_apply_sub hfold_ck (by sep_frame; exact Entails.rfl) ?_
  b02_forget [bupd_raw ((rb0.sp - 7392#64) + 0x880#64), bupd_u64 ((rb0.sp - 7392#64) + 0x890#64),
    bupd_pts ((rb0.sp - 7392#64) + 0x920#64) hrk32, bupd_pts ((rb0.sp - 7392#64) + 0x940#64) hpqr32,
    bupd_pts ((rb0.sp - 7392#64) + 0x960#64) hck32, bupd_u32 ((rb0.sp - 7392#64) + 0x980#64),
    bupd_u128 ((rb0.sp - 7392#64) + 0x15f0#64), bupd_u128 ((rb0.sp - 7392#64) + 0x1600#64)]
  b02_merge_uninit (rb0.sp - 7392#64) + 0x5e0#64, 0x2c0, [0x2a0, 16, 8, 8]
  b02_repart_uninit (rb0.sp - 7392#64) + 0x910#64, 0xce0, [0x10, 32, 32, 32, 4, 0xc6c], [0xa0, 32, 16, 16, 0x5e0, 16, 16, 0x600]
  b02_merge_uninit (rb0.sp - 7392#64) + 0x15f0#64, 32, [16, 16]
  b02_call b02Win1098, 0x1098, 0x74, env.hpl.no_veneers,
    (bug02_coins_fill_uninit_drop_ok env dqTape ((rb0.sp - 7392#64) + 0x15f0#64) np2 32 tape2)
  have hcsC := ‹CalleeSavedPreserved _ _›; rw [drop_min_length_eq tape2 32]
  b02_exit ctx 0x1110#64
  -- `0x1110..0x1188`: clamp `sendKp`, derive pubkey, drop static secret, `RootKey::create_chain`
  b02_enter b02Win1110, 0x1110, 0x0, env.hcode, env.hpl.no_veneers, b02Win1110_ok
  have h32 : (coinsDraw tape2 32).1.length = 32 := coinsDraw_fst_length tape2 32
  obtain ⟨b0, mid30, b31, hl30, hsplit32, hcl_eq⟩ := clampScalarBytes_split32 h32
  have h15f0_sp : ptsTo ((rb0.sp - 7392#64) + 0x15f0#64) .full (coinsDraw tape2 32).1 =
      (ptsToU8 ((rb0.sp - 7392#64) + 0x15f0#64) .full b0 ∗ ptsTo ((rb0.sp - 7392#64) + 0x15f1#64) .full mid30 ∗
       ptsToU8 ((rb0.sp - 7392#64) + 0x160f#64) .full b31) := by
    rw [hsplit32]; simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
      b02_split_raw32_1_30_1 ((rb0.sp - 7392#64) + 0x15f0#64) b0 b31 hl30
  sep_rw [Entails.of_eq h15f0_sp]
  sym_steps to 0x34
  have hjoin_cl : ∀ (v0 v31 : BitVec 8), v0 = b0 &&& 0xf8#8 → v31 = (b31 &&& 0x7f#8) ||| 0x40#8 →
      (ptsToU8 ((rb0.sp - 7392#64) + 0x15f0#64) .full v0 ∗ ptsTo ((rb0.sp - 7392#64) + 0x15f1#64) .full mid30 ∗
       ptsToU8 ((rb0.sp - 7392#64) + 0x160f#64) .full v31) ⊢
      ptsTo ((rb0.sp - 7392#64) + 0x15f0#64) .full (clampScalarBytes (coinsDraw tape2 32).1) := fun _ _ hv0 hv31 => by
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
      b02_join_clamped_32 ((rb0.sp - 7392#64) + 0x15f0#64) b0 b31 hl30 hcl_eq hv0 hv31
  refine Reaches.mono_pre (Entails.trans (by sep_frame; exact Entails.rfl) (sepConj_mono_left _ (hjoin_cl _ _
    (by ext i hi; simp only [BitVec.truncate_eq_setWidth, BitVec.getElem_setWidth, BitVec.getElem_and]
        match i, hi with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => simp)
    (by ext i hi; simp only [BitVec.truncate_eq_setWidth, BitVec.getElem_setWidth, BitVec.getElem_or, BitVec.getElem_and]
        match i, hi with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => simp)))) ?_
  have hcl32 : (clampScalarBytes (coinsDraw tape2 32).1).length = 32 := by rw [hcl_eq]; simp [hl30]
  sep_rw [Entails.of_eq (split32_qpair ((rb0.sp - 7392#64) + 0x15f0#64) .full _ hcl32)]
  sym_steps to 0x44
  sep_rw [Entails.of_eq (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using (split32_qpair ((rb0.sp - 7392#64) + 0xfd0#64) .full _ hcl32).symm)]
  sep_rw [Entails.of_eq (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using (split32_qpair ((rb0.sp - 7392#64) + 0x15f0#64) .full _ hcl32).symm)]
  b02_forget [bupd_pts ((rb0.sp - 7392#64) + 0x15f0#64) hcl32]
  b02_call b02Win1110, 0x1110, 0x44, env.hpl.no_veneers,
    (env.private_key_derive_pub_ok ((rb0.sp - 7392#64) + 0x9b0#64) ((rb0.sp - 7392#64) + 0xfd0#64)
      .full (clampScalarBytes (coinsDraw tape2 32).1))
  have hcsD := ‹CalleeSavedPreserved _ _›
  sep_rw [Entails.of_eq (split32_qpair ((rb0.sp - 7392#64) + 0xfd0#64) .full _ hcl32)]
  sym_steps to 0x5c
  sep_rw [Entails.of_eq (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using (split32_qpair ((rb0.sp - 7392#64) + 0x9d0#64) .full _ hcl32).symm)]
  sep_rw [Entails.of_eq (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using (split32_qpair ((rb0.sp - 7392#64) + 0xfd0#64) .full _ hcl32).symm)]
  b02_call b02Win1110, 0x1110, 0x5c, env.hpl.no_veneers,
    (env.x25519_static_drop_ok ((rb0.sp - 7392#64) + 0xfd0#64) (clampScalarBytes (coinsDraw tape2 32).1))
  have hcsX := ‹CalleeSavedPreserved _ _›
  refine reaches_apply_sub (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
      fold_initKeyPairFromRaw32 ((rb0.sp - 7392#64) + 0x9b0#64) h32 h9b0_64)
    (by sep_frame; exact Entails.rfl) ?_
  dsimp only [KeyPairAt]; sym_open_inv as ⟨_⟩; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  b02_repart_uninit (rb0.sp - 7392#64) + 0x15f0#64, 0x690, [32, 0x670], [72, 0x648]
  sym_steps to 0x74
  b02_call b02Win1110, 0x1110, 0x74, env.hpl.no_veneers,
    (env.root_key_create_chain_ok ((rb0.sp - 7392#64) + 0x15f0#64) ((rb0.sp - 7392#64) + 0x8a0#64)
      ((rb0.sp - 7392#64) + 0x3f8#64) ((rb0.sp - 7392#64) + 0x9d0#64) .full .full .full
      rk theirRk (initKeyPairFromRaw32 (coinsDraw tape2 32).1 h32).privateKey pa4 sa4)
  have hcsCh := ‹CalleeSavedPreserved _ _›; sym_open_inv as ⟨pa5, sa5, hpa5, hsa5⟩; sym_bind_regs rB
  b02_forget [bupd_pts ((rb0.sp - 7392#64) + 0x8a0#64) hrk32]
  b02_merge_uninit (rb0.sp - 7392#64) + 0x5e0#64, 0x2e0, [0x2c0, 32]
  b02_merge_uninit (rb0.sp - 7392#64) + 0x9f0#64, 0xc00, [0x5e0, 32, 0x600]
  have hfold_kp2 : (PublicKeyAt ((rb0.sp - 7392#64) + 0x9b0#64) .full (initKeyPairFromRaw32 (coinsDraw tape2 32).1 h32).publicKey ∗
      PrivateKeyAt ((rb0.sp - 7392#64) + 0x9d0#64) .full (initKeyPairFromRaw32 (coinsDraw tape2 32).1 h32).privateKey) ⊢
      KeyPairAt ((rb0.sp - 7392#64) + 0x9b0#64) .full (initKeyPairFromRaw32 (coinsDraw tape2 32).1 h32) := by
    dsimp only [KeyPairAt]; rw [pure_eq_emp h9b0_64, emp_sepConj]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
  refine reaches_apply_sub hfold_kp2 (by sep_frame; exact Entails.rfl) ?_
  b02_exit ctx 0x1188#64
  have hsimdA : SimdCsEq rb0 _ := simdCsEq_of_cs (simdCsEq_v8_15 hsimd) hcsC
  exact Reaches.mono_pre (by sep_perm)
    (hk pa5 sa5 rB hpqr32 hpa5 hsa5 rfl rfl rfl rfl rfl rfl rfl rfl
      (simdCsEq_of_cs (simdCsEq_v8_15 (simdCsEq_of_cs (simdCsEq_v8_15 (simdCsEq_of_cs (simdCsEq_v8_15 hsimdA) hcsD)) hcsX)) hcsCh))


/-- Steps `Bug02`'s mutated `initiate` from `+0x0b64` through `kpk` copy, 32 `coins_fill(4)` draws,
`kyber::encapsulate`, `kem::Ciphertext::serialize`, `HandshakeKeys::derive`, `sendKp`,
`RootKey::create_chain`, `spqr_chain_params`, and `spqr::initial_state` (`Ok(pqState)`),
arriving at `+0x12e4`. -/
private theorem bug02_initiate_b64_to_12e4 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortPre Keep : SepProp} {rb0 r7 : MachineRegs} {rem pa3 sa3 : Nat}
    {dqTape : Dfrac} {post : BitVec 64 → SepProp}
    (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr kpkClonePtr secBuf np1 : BitVec 64)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (baseKp : KeyPair)
    (bundle : PreKeyBundleData) (selfS : Bool) (tape1 : List (BitVec 8))
    (dh1 dh2 dh3 sendRk pqState : List (BitVec 8)) (sendCk : ChainKey)
    (env : Bug02InitiateEnv onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7392 ≤ rb0.sp.toNat)
    (hrem : 128 + m.mallocStackNeed + m.freeStackNeed + pops.callStack ≤ rem)
    (hkpk_len : bundle.kyberPreKeyPublicRaw.length = 1568)
    (hterm : Kyber1024EncapsTerminates bundle.kyberPreKeyPublicRaw)
    (hsec_len : (List.replicate 32 0xff#8 ++ dh1 ++ dh2 ++ dh3).length = 128)
    (hsec_ne : secBuf ≠ 0#64) (hsec_bnd : secBuf.toNat + 192 ≤ 2 ^ 64)
    (hcc_ok :
      let (_, ssBs) := pops.kyberEncaps bundle.kyberPreKeyPublicRaw (initKemCoins tape1)
      let (rk, _, _) := pops.deriveKeys (initBuildSecrets dh1 dh2 dh3 none ssBs)
      let sendKp := initKeyPairFromRaw32 (coinsDraw (tape1.drop 128) 32).1 (coinsDraw_fst_length (tape1.drop 128) 32)
      pops.createChainEval rk bundle.signedPreKeyPublic sendKp.privateKey = .ok (sendRk, sendCk))
    (hspqr_ok :
      let (_, ssBs) := pops.kyberEncaps bundle.kyberPreKeyPublicRaw (initKemCoins tape1)
      let (_, _, pqrKey) := pops.deriveKeys (initBuildSecrets dh1 dh2 dh3 none ssBs)
      spqrInitialStateRes F K (initSpqrParams pqrKey selfS) = .ok pqState)
    (hpa3 : 623616 + 2 * pops.callPhys ≤ pa3) (hsa3 : 96 + 2 * pops.callSlots ≤ sa3)
    (hsp : r7.sp = rb0.sp - 7392#64) (hx19 : r7.x19 = sretPtr)
    (hx20 : r7.x20 = (rb0.sp - 7392#64) + 0x338#64) (hx21 : r7.x21 = (rb0.sp - 7392#64) + 0x378#64)
    (hx22 : r7.x22 = (rb0.sp - 7392#64) + 0x3f8#64) (hx23 : r7.x23 = (rb0.sp - 7392#64) + 0x80#64)
    (hx29 : r7.x29 = (rb0.sp - 7392#64) + 0x1c80#64) (hsimd : SimdCsEq rb0 r7)
    (hok : ∀ (ctPtr ctLen : BitVec 64) pa6 sa6 (r9 : MachineRegs),
      let spF := rb0.sp - 7392#64
      let (ctBs, ssBs) := pops.kyberEncaps bundle.kyberPreKeyPublicRaw (initKemCoins tape1)
      let (_, ck, _) := pops.deriveKeys (initBuildSecrets dh1 dh2 dh3 none ssBs)
      let sendKp := initKeyPairFromRaw32 (coinsDraw (tape1.drop 128) 32).1 (coinsDraw_fst_length (tape1.drop 128) 32)
      let np2 := np1 + BitVec.ofNat 64 (min tape1.length 128)
      let tape2 := tape1.drop 128
      let np3 := np2 + BitVec.ofNat 64 (min tape2.length 32)
      let tape3 := tape2.drop 32
      ctBs.length = 1568 → sendRk.length = 32 →
      pa3 - (623616 + 2 * pops.callPhys) ≤ pa6 → sa3 - (96 + 2 * pops.callSlots) ≤ sa6 →
      r9.sp = spF → r9.x19 = sretPtr → r9.x20 = spF + 0x338#64 → r9.x21 = spF + 0x378#64 →
      r9.x24 = spF + 0x1c30#64 → r9.x29 = spF + 0x1c80#64 → SimdCsEq rb0 r9 →
      Reaches onExit (pl.atomAddr bug02InitiateAtom.id + 0x12e4#64)
        (ctx ∗ regsOwn r9 ∗ StackBelow spF rem ∗ ptsToUninit spF 0x60 ∗
          ptsToU64 (spF + 0x60#64) .full ctPtr ∗ ptsToU64 (spF + 0x68#64) .full ctLen ∗
          ptsToU64 (spF + 0x70#64) .full (spF + 0x3f8#64) ∗ ptsToU64 (spF + 0x78#64) .full (spF + 0x3b8#64) ∗
          BoxSliceRegsOwn m.Block ctPtr ctLen (8#8 :: ctBs) ∗
          Bug02InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
          Bug02Params758 m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗
          Bug02WakerSlots pl spF ∗ ptsToUninit (spF + 0x5e0#64) 0x2e0 ∗ ChainKeyAt (spF + 0x8c0#64) .full ck ∗
          ptsToUninit (spF + 0x8e4#64) 0x2c ∗ ChainKeyAt (spF + 0x910#64) .full sendCk ∗
          ptsToUninit (spF + 0x934#64) 0x7c ∗ KeyPairAt (spF + 0x9b0#64) .full sendKp ∗
          ptsToUninit (spF + 0x9f0#64) 0x5e0 ∗ ptsToU64 (spF + 0xfd0#64) .full 0#64 ∗
          RustVecU8Own m.Block (spF + 0xfd8#64) .full pqState ∗ ptsToUninit (spF + 0xff0#64) 0xc40 ∗
          ptsTo (spF + 0x1c30#64) .full sendRk ∗ ptsToUninit (spF + 0x1c50#64) 0x30 ∗
          CoinsState pl dqTape np3 tape3 ∗ m.Heap pa6 sa6 ∗ Keep) post) :
    let spF := rb0.sp - 7392#64
    let secPrefix := List.replicate 32 0xff#8 ++ dh1 ++ dh2 ++ dh3
    Reaches onExit (pl.atomAddr bug02InitiateAtom.id + 0xb64#64)
      (ctx ∗ regsOwn r7 ∗ StackBelow spF rem ∗
        ptsToUninit spF 0x78 ∗ ptsToU64 (spF + 0x78#64) .full (spF + 0x3b8#64) ∗
        Bug02InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
        Bug02Params758 m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗
        Bug02WakerSlots pl spF ∗ ptsToUninit (spF + 0x5e0#64) 0x1670 ∗
        ptsTo (spF + 0x1c50#64) .full (leBytes64 192#64 ++ leBytes64 secBuf) ∗
        ptsToU64 (spF + 0x1c60#64) .full 128#64 ∗ ptsToUninit (spF + 0x1c68#64) 0x18 ∗
        ptsTo secBuf .full secPrefix ∗ ptsToUninit (secBuf + 128#64) 64 ∗
        m.Block secBuf 192 ∗ CoinsState pl dqTape np1 tape1 ∗ m.Heap pa3 sa3 ∗ Keep) post := by
  have _ := hx23; intro spF secPrefix
  have hbnds : (spF + 0x910#64).toNat + 36 ≤ 2 ^ 64 ∧ (spF + 0x9b0#64).toNat + 1568 ≤ 2 ^ 64 ∧
      spF.toNat % 16 = 0 ∧ (spF + 0x15f0#64).toNat + 40 ≤ 2 ^ 64 ∧
      spF + 0x8f0#64 ≠ 0#64 ∧ (spF + 0x8f0#64).toNat + 32 ≤ 2 ^ 64 ∧
      spF + 0x15f0#64 ≠ 0#64 ∧ (spF + 0x15f0#64).toNat % 8 = 0 ∧
      spF + 0xfd0#64 ≠ 0#64 ∧ (spF + 0xfd0#64).toNat % 8 = 0 ∧ (spF + 0xfd0#64).toNat + 0x20 ≤ 2 ^ 64 := by
    dsimp only [spF]
    exact ⟨by bv_omega, by bv_omega, by bv_omega, by bv_omega, by bv_omega, by bv_omega,
      by bv_omega, by bv_omega, by bv_omega, by bv_omega, by bv_omega⟩
  rcases hbnds with ⟨h910_36, h9b0_1568, hspF_al, h15f0_40, h8f0_ne, h8f0_32, h15f0_ne, h15f0_al, hfd0_ne, hfd0_al, hfd0_32⟩
  b02_split_uninit spF, 0x78, [8, 0x5c, 4, 4, 4, 8]
  b02_split_uninit spF + 0x5e0#64, 0x1670, [0x340, 100, 0x2c, 1568, 32, 0x600, 4, 1596, 32]
  refine reaches_apply_sub (params758_kpk_lens m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS)
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨hkpk_ne, hkpk_bnd⟩
  b02_enter b02Win0b64, 0xb64, 0x0, env.hcode, env.hpl.no_veneers, b02Win0b64_ok
  rw [regs_eq_of_fields r7 { r7 with
      sp := spF, x19 := sretPtr, x20 := spF + 0x338#64, x21 := spF + 0x378#64,
      x22 := spF + 0x3f8#64, x29 := spF + 0x1c80#64 }
    (h19 := hx19) (h20 := hx20) (h21 := hx21) (h22 := hx22) (h29 := hx29) (hsp := hsp)]; dsimp only [spF]
  sym_steps to 0x1c; sym_bind_regs rMc
  have hkpk_bv : BitVec.ofNat 64 bundle.kyberPreKeyPublicRaw.length = 1568#64 := by rw [hkpk_len]
  have hdst_mc0 : rMc.x0.toNat + (BitVec.ofNat 64 bundle.kyberPreKeyPublicRaw.length).toNat ≤ 2 ^ 64 := by
    rw [hkpk_bv]; exact h9b0_1568
  have hsrc_mc0 : rMc.x1.toNat + (BitVec.ofNat 64 bundle.kyberPreKeyPublicRaw.length).toNat ≤ 2 ^ 64 := by
    rw [hkpk_bv]; exact hkpk_bnd
  have hlen_mc0 : bundle.kyberPreKeyPublicRaw.length = (BitVec.ofNat 64 bundle.kyberPreKeyPublicRaw.length).toNat := by
    rw [hkpk_bv, hkpk_len]; rfl
  rw [regs_eq_of_fields rMc { rMc with x2 := BitVec.ofNat 64 bundle.kyberPreKeyPublicRaw.length }
    (h2 := hkpk_bv.symm)]
  b02_call b02Win0b64, 0xb64, 0x1c, env.hpl.no_veneers, (bug02_memcpy_uninit_ok env .full bundle.kyberPreKeyPublicRaw)
  have hcsM := ‹CalleeSavedPreserved _ _›; sym_bind_regs rB84
  b02_exit ctx 0xb84#64
  refine reaches_apply_sub (sepImp_mp_swap
      (ptsToU64 ((rb0.sp - 7392#64) + 0x418#64) .full kpkClonePtr ∗
       ptsToU64 ((rb0.sp - 7392#64) + 0x420#64) .full 1568#64 ∗ ptsTo kpkClonePtr .full bundle.kyberPreKeyPublicRaw)
      (Bug02Params758 m (rb0.sp - 7392#64) kpkClonePtr ourIk ourIdSk baseKp bundle selfS))
    (by sep_frame; exact Entails.rfl) ?_
  refine Reaches.mono_pre (by dsimp only [spF, ptsToU64]; sep_perm)
    (bug02_coins_all_b84_to_fa8 (rb0 := rb0) (rb := rB84) (rem := rem) (dqTape := dqTape)
      (Keep := ptsToUninit spF 8 ∗ ptsToUninit (spF + 0x64#64) 4 ∗ ptsToUninit (spF + 0x6c#64) 4 ∗
        ptsToU64 (spF + 0x70#64) .full (spF + 0x3f8#64) ∗ ptsToU64 (spF + 0x78#64) .full (spF + 0x3b8#64) ∗
        Bug02InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
        Bug02Params758 m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗ Bug02WakerSlots pl spF ∗
        ptsToUninit (spF + 0x5e0#64) 0x340 ∗ ptsToUninit (spF + 0x920#64) 100 ∗ ptsToUninit (spF + 0x984#64) 0x2c ∗
        ptsTo (spF + 0x9b0#64) .full bundle.kyberPreKeyPublicRaw ∗ ptsToUninit (spF + 0xff0#64) 0x600 ∗
        ptsToUninit (spF + 0x15f4#64) 1596 ∗ ptsToUninit (spF + 0x1c30#64) 32 ∗
        ptsTo (spF + 0x1c50#64) .full (leBytes64 192#64 ++ leBytes64 secBuf) ∗ ptsToU64 (spF + 0x1c60#64) .full 128#64 ∗
        ptsToUninit (spF + 0x1c68#64) 0x18 ∗ ptsTo secBuf .full secPrefix ∗ ptsToUninit (secBuf + 128#64) 64 ∗
        m.Block secBuf 192 ∗ m.Heap pa3 sa3 ∗ Keep)
      sretPtr np1 tape1 env hsp0 hf_le (by omega) rfl rfl rfl rfl rfl (simdCsEq_of_cs (simdCsEq_v8_15 hsimd) hcsM)
      fun rFac hF_sp hF_0 hF_1 hF_8 hF_19 hF_20 hF_21 hF_29 hF_simd => ?_)
  b02_repart_uninit spF + 0x08#64, 0x68, [0x5c, 4, 4, 4], [0x58, 8, 8]
  let np2 := np1 + BitVec.ofNat 64 (min tape1.length 128); let tape2 := tape1.drop 128
  let KeepShared := ptsToU64 (spF + 0x70#64) .full (spF + 0x3f8#64) ∗ ptsToU64 (spF + 0x78#64) .full (spF + 0x3b8#64) ∗
    Bug02InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
    Bug02Params758 m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗ Bug02WakerSlots pl spF ∗
    ptsToUninit (spF + 0x5e0#64) 0x340 ∗ CoinsState pl dqTape np2 tape2 ∗ Keep
  refine Reaches.mono_pre (by dsimp only [spF, KeepShared, np2, tape2]; sep_perm)
    (bug02_encaps_derive_fa8_to_1098 (rb0 := rb0) (rFac := rFac) (rem := rem) (pa3 := pa3) (sa3 := sa3)
      (Keep := KeepShared) sretPtr secBuf bundle.kyberPreKeyPublicRaw tape1 dh1 dh2 dh3 env hsp0 hf_le hrem
      hkpk_len hterm hsec_len hsec_ne hsec_bnd (by omega) (by omega)
      hF_sp hF_0 hF_1 hF_8 hF_19 hF_20 hF_21 hF_29 hF_simd
      fun ctPtr ctLen pa4 sa4 r8 hct_len hpa4 hsa4 hsp8 h19_8 h20_8 h21_8 h29_8 hsimd8 => ?_)
  let ctBs := (pops.kyberEncaps bundle.kyberPreKeyPublicRaw (initKemCoins tape1)).1
  let ssBs := (pops.kyberEncaps bundle.kyberPreKeyPublicRaw (initKemCoins tape1)).2
  let dk := pops.deriveKeys (initBuildSecrets dh1 dh2 dh3 none ssBs)
  let rk := dk.1; let ck := dk.2.1; let pqrKey := dk.2.2
  refine reaches_apply_sub (params758_spk3f8_selfS_lens m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS)
    (by dsimp only [spF, KeepShared]; sep_frame; exact Entails.rfl) ?_
  let RestChain := ptsToUninit spF 0x60 ∗ ptsToU64 (spF + 0x60#64) .full ctPtr ∗ ptsToU64 (spF + 0x68#64) .full ctLen ∗
    ptsToU64 (spF + 0x78#64) .full (spF + 0x3b8#64) ∗ BoxSliceRegsOwn m.Block ctPtr ctLen (8#8 :: ctBs) ∗
    Bug02InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
    ptsToU8 (spF + 0x449#64) .full (if selfS then 1#8 else 0#8) ∗
    ((PublicKeyAt (spF + 0x3f8#64) .full bundle.signedPreKeyPublic ∗ ptsToU8 (spF + 0x449#64) .full (if selfS then 1#8 else 0#8)) -∗
      Bug02Params758 m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS) ∗ Bug02WakerSlots pl spF ∗ Keep
  refine reaches_mono_pre'
    (bug02_keys_chain_1098_to_1188 (rb0 := rb0) (r8 := r8) (rem := rem) (pa4 := pa4) (sa4 := sa4)
      (dqTape := dqTape) (Rest := RestChain)
      sretPtr np2 rk pqrKey tape2 ck bundle.signedPreKeyPublic env hsp0 hf_le (by omega)
      (by omega) (by omega) hsp8 h19_8 h20_8 h21_8 h29_8 hsimd8
      fun pa5 sa5 rB hpqr32 hpa5 hsa5 hspB h19B h20B h21B h22B h25B h26B h29B hsimdB => ?_)
    (by dsimp only [spF, KeepShared, RestChain, dk, rk, ck, pqrKey, ctBs]; sep_perm)
  dsimp only [RestChain]
  have hcc_eq : pops.createChainEval rk bundle.signedPreKeyPublic
      (initKeyPairFromRaw32 (coinsDraw tape2 32).1 (coinsDraw_fst_length tape2 32)).privateKey =
      .ok (sendRk, sendCk) := hcc_ok
  rw [hcc_eq]; dsimp only [CreateChainResultOwn]; sym_open_inv as ⟨_, hsrk32⟩
  obtain ⟨w0, w28, ck0, x20, q4, ck4, qTail, hsrc_cc, hdst_srk, hdst_sck⟩ :=
    split_createChain_ok (spF + 0x15f0#64) (spF + 0x1c30#64) (spF + 0x910#64) sendCk hsrk32 h910_36
  refine reaches_apply_sub hsrc_cc (by dsimp only [spF]; sep_frame; exact Entails.rfl) ?_
  b02_split_uninit spF + 0x910#64, 0xa0, [4, 16, 16, 0x7c]
  b02_split_uninit spF + 0x9f0#64, 0xc00, [0x5e0, 32, 0x600]
  b02_split_uninit spF + 0x1638#64, 0x648, [0x5f8, 4, 16, 8, 4, 0x30]
  b02_enter b02Win1188, 0x1188, 0x0, env.hcode, env.hpl.no_veneers, b02Win1188_ok
  rw [regs_eq_of_fields rB { rB with
      sp := spF, x19 := sretPtr, x20 := spF + 0x338#64, x21 := spF + 0x378#64, x22 := spF + 0xfd0#64,
      x25 := spF + 0x8a0#64, x26 := spF + 0x15f0#64, x29 := spF + 0x1c80#64 }
    (h19 := h19B) (h20 := h20B) (h21 := h21B) (h22 := h22B) (h25 := h25B) (h26 := h26B) (h29 := h29B) (hsp := hspB)]
  dsimp only [spF]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_steps to 0x90; sym_bind_regs rCp
  rw [pack64_lo32 w28 ck0, pack64_hi32 w28 ck0]; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hdst_srk hdst_sck
  refine reaches_apply_sub hdst_srk (by sep_frame; exact Entails.rfl)
    (reaches_apply_sub hdst_sck (by sep_frame; exact Entails.rfl)
      (reaches_apply_sub (sepImp_mp_swap
          (PublicKeyAt ((rb0.sp - 7392#64) + 0x3f8#64) .full bundle.signedPreKeyPublic ∗
           ptsToU8 ((rb0.sp - 7392#64) + 0x449#64) .full (if selfS then 1#8 else 0#8))
          (Bug02Params758 m (rb0.sp - 7392#64) kpkClonePtr ourIk ourIdSk baseKp bundle selfS))
        (by sep_frame; exact Entails.rfl) ?_))
  b02_forget [bupd_u32 ((rb0.sp - 7392#64) + 0x15f0#64), bupd_u32 ((rb0.sp - 7392#64) + 0x15f4#64),
    bupd_u128 ((rb0.sp - 7392#64) + 0x15f8#64), bupd_u64 ((rb0.sp - 7392#64) + 0x1608#64),
    bupd_u64 ((rb0.sp - 7392#64) + 0x1610#64), bupd_u128 ((rb0.sp - 7392#64) + 0x1618#64),
    bupd_u128 ((rb0.sp - 7392#64) + 0x1628#64)]
  b02_repart_uninit (rb0.sp - 7392#64) + 0x15f0#64, 0x640, [4, 4, 16, 8, 8, 16, 16, 0x5f8], [8, 8, 4, 4, 8, 4, 4, 0x618]
  refine reaches_materialize_uninit ((rb0.sp - 7392#64) + 0x1614#64) 4 (by sep_frame; exact Entails.rfl) fun padSpqr hpadSpqr => ?_
  have hx0_cp : (BitVec.zeroExtend 32 (if selfS = true then 1#8 else 0#8) != 0#32) = selfS := by cases selfS <;> decide
  b02_call b02Win1188, 0x1188, 0x90, env.hpl.no_veneers, (env.spqr_chain_params_ok selfS)
  have hcsCp := ‹CalleeSavedPreserved _ _›; sym_open_inv as ⟨hx0_ret, hx1_ret⟩; sym_bind_regs rAfterCp
  b02_exit ctx 0x121c#64
  -- `0x121c..0x12e4`: `spqr::initial_state` (`Ok(pqState)`)
  refine reaches_pers_extract (bug02_cst8_off48_u64 env) ?_
  b02_enter b02Win121c, 0x121c, 0x0, env.hcode, env.hpl.no_veneers, b02Win121c_ok
  rw [← shiftAtomPl_atomAddr_ne pl bug02InitiateAtom.id b02Win121c.id
    CryptoVerification.BugInjection.MutantAtoms.cst8_off48AtomId 0x121c (by decide)]
  rw [regs_eq_of_fields rAfterCp { rAfterCp with
      x0 := if selfS then 0xffffffff#64 else 25000#64, x1 := 2000#64,
      x24 := (rb0.sp - 7392#64) + 0x1c30#64 }
    (h0 := hx0_ret) (h1 := hx1_ret)
    (h24 := by change rCp.x24 = _; dsimp only [rCp]; rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl)]
  have hauth_lt : (initSpqrParams pqrKey selfS).authKey.length ≤ 1024 := by simp [initSpqrParams, hpqr32]
  have hpa5' : pops.callPhys ≤ pa5 := by omega
  have hsa5' : pops.callSlots ≤ sa5 := by omega
  sym_steps to 0x40
  rw [show BitVec.truncate 32 (if selfS then 0xffffffff#64 else 25000#64) =
      if selfS then 0xffffffff#32 else 25000#32 by cases selfS <;> rfl]
  have hfold_spqr := fold_spqrParamsOwn ((rb0.sp - 7392#64) + 0x15f0#64) ((rb0.sp - 7392#64) + 0x8f0#64) selfS
    h15f0_40 hpadSpqr h8f0_ne hpqr32 h8f0_32
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hfold_spqr
  refine reaches_apply_sub hfold_spqr (by sep_frame; exact Entails.rfl) ?_
  b02_call b02Win121c, 0x121c, 0x40, env.hpl.no_veneers,
    (env.spqr_initial_state_ok ((rb0.sp - 7392#64) + 0x15f0#64) ((rb0.sp - 7392#64) + 0x8f0#64)
      ((rb0.sp - 7392#64) + 0xfd0#64) .full .full (initSpqrParams pqrKey selfS) emp pa5 sa5)
  have hcsIs := ‹CalleeSavedPreserved _ _›; sym_open_inv as ⟨pa6, sa6, hpa6, hsa6⟩
  have hspqr_eq : spqrInitialStateRes F K (initSpqrParams pqrKey selfS) = .ok pqState := hspqr_ok
  rw [hspqr_eq]; dsimp only [SpqrByteVecResultOwn]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  b02_forget [bupd_spqrParams ((rb0.sp - 7392#64) + 0x15f0#64) ((rb0.sp - 7392#64) + 0x8f0#64) hpqr32]
  b02_merge_uninit (rb0.sp - 7392#64) + 0x8e4#64, 0x2c, [0x0c, 32]
  b02_merge_uninit (rb0.sp - 7392#64) + 0xff0#64, 0xc40, [0x600, 0x28, 0x618]
  sym_steps to 0xc8; sym_bind_regs r9
  b02_exit ctx 0x12e4#64
  exact Reaches.mono_pre (by dsimp only [spF, dk, ck, ctBs, np2, tape2]; sep_perm)
    (hok ctPtr ctLen pa6 sa6 r9 hct_len hsrk32 (by omega) (by omega) rfl rfl rfl rfl rfl rfl
      (simdCsEq_v8_15 (simdCsEq_of_cs (simdCsEq_v8_15 (simdCsEq_of_cs (simdCsEq_v8_15 hsimdB) hcsCp)) hcsIs)))

/-! ## 2. Stage 4 Predicates, Lenses, & Sub-Steps (`+0x12e4..+0x1884` -> `+0x034c`) -/

private def Bug02Params44a (m : MallocngIface onExit pl) (spF kpkClonePtr : BitVec 64)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (baseKp : KeyPair)
    (bundle : PreKeyBundleData) (selfS : Bool) : SepProp :=
  ⌜kpkClonePtr ≠ 0#64 ∧ kpkClonePtr.toNat + 1568 ≤ 2 ^ 64⌝ ∗
  KeyPairAt (spF + 0x288#64) .full baseKp ∗ ptsToUninit (spF + 0x2c8#64) 0x28 ∗
  OptPreKeyIdAt (spF + 0x2f0#64) .full bundle.preKeyId ∗ ptsToUninit (spF + 0x2f8#64) 0x40 ∗
  IdentityKeyPairAt (spF + 0x338#64) .full ourIk ourIdSk ∗ KeyPairAt (spF + 0x378#64) .full baseKp ∗
  IdentityKeyAt (spF + 0x3b8#64) .full bundle.identityKey ∗
  PublicKeyAt (spF + 0x3d8#64) .full bundle.signedPreKeyPublic ∗
  PublicKeyAt (spF + 0x3f8#64) .full bundle.signedPreKeyPublic ∗
  ptsToU64 (spF + 0x418#64) .full kpkClonePtr ∗ ptsToU64 (spF + 0x420#64) .full 1568#64 ∗
  OptPublicKeyAt (spF + 0x428#64) .full bundle.preKeyPublic ∗
  ptsToU8 (spF + 0x449#64) .full (if selfS then 1#8 else 0#8) ∗ ptsToUninit (spF + 0x44a#64) 6 ∗
  ptsTo kpkClonePtr .full bundle.kyberPreKeyPublicRaw ∗ m.Block kpkClonePtr 1568

private abbrev bug02Sd3 (ourIk : IdentityKey) (bundle : PreKeyBundleData) (basePub : PublicKey)
    (sendKp : KeyPair) (sendRk : List (BitVec 8)) (ck sendCk : ChainKey)
    (pqState ctBs : List (BitVec 8)) : ProtoSessionData :=
  { localIdentityPublic := ourIk.serialize
    remoteIdentityPublic := bundle.identityKey.serialize
    rootKey := sendRk
    aliceBaseKey := basePub.serialize
    pqRatchetState := pqState
    receiverChains := [{ senderRatchetKey := bundle.signedPreKeyPublic.serialize
                         senderRatchetKeyPrivate := []
                         messageKeys := []
                         chainKey := some (.ofChainKey ck) }]
    senderChain := some { senderRatchetKey := sendKp.publicKey.serialize
                          senderRatchetKeyPrivate := sendKp.privateKey.bytes.toList
                          messageKeys := []
                          chainKey := some (.ofChainKey sendCk) }
    pendingPreKey := none
    pendingKyberPreKey := some { ciphertext := 8#8 :: ctBs, preKeyId := 0xffffffff#32 }
    sessionVersion := 4#32
    previousCounter := 0#32
    remoteRegistrationId := 0#32
    localRegistrationId := 0#32 }

private theorem word64_truncate32_leBytes32_append (id : BitVec 32) {rest : List (BitVec 8)}
    (hr : 4 ≤ rest.length) : (word64OfBytesLE (leBytes32 id ++ rest) 0).truncate 32 = id := by
  have htake : ∀ w : BitVec 64, (leBytes64 w).take 4 = leBytes32 (w.truncate 32) := fun w => by
    unfold leBytes64 leBytes32
    simp only [List.take_succ_cons, List.take_zero, List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (ext i hi; simp [BitVec.truncate_eq_setWidth]; omega)
  have hle := AtomSep.Pure.leBytes64_word64OfBytesLE (xs := leBytes32 id ++ rest) (off := 0)
    (by simp [show (leBytes32 id).length = 4 from rfl]; omega)
  rw [List.drop_zero] at hle
  have ht4 := congrArg (List.take 4) hle; have h4 : (leBytes32 id).length = 4 := rfl
  rw [htake, List.take_take, show min 4 8 = 4 from rfl,
    List.take_append_of_le_length (Nat.le_of_eq h4.symm),
    List.take_of_length_le (Nat.le_of_eq h4)] at ht4
  simpa using congrArg (fun xs => word32OfBytesLE xs 0) ht4

private theorem bug02Params758_to_44a (m : MallocngIface onExit pl) (spF kpkClonePtr : BitVec 64)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (baseKp : KeyPair)
    (bundle : PreKeyBundleData) (selfS : Bool) :
    Bug02Params758 m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS =
      (Bug02Params44a m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗
        ptsToUninit (spF + 0x450#64) 0x178) := by
  dsimp only [Bug02Params758, Bug02Params44a]
  rw [ptsToUninit_add (addr := spF + 0x44a#64) (m := 6) (n := 0x178) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm

private theorem params758_build_keys_lens (m : MallocngIface onExit pl) (spF kpkClonePtr : BitVec 64)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (baseKp : KeyPair)
    (bundle : PreKeyBundleData) (selfS : Bool) :
    Bug02Params758 m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS ⊢
      (IdentityKeyAt (spF + 0x338#64) .full ourIk ∗ PublicKeyAt (spF + 0x378#64) .full baseKp.publicKey ∗
        IdentityKeyAt (spF + 0x3b8#64) .full bundle.identityKey ∗
        PublicKeyAt (spF + 0x3f8#64) .full bundle.signedPreKeyPublic) ∗
      ((IdentityKeyAt (spF + 0x338#64) .full ourIk ∗ PublicKeyAt (spF + 0x378#64) .full baseKp.publicKey ∗
          IdentityKeyAt (spF + 0x3b8#64) .full bundle.identityKey ∗
          PublicKeyAt (spF + 0x3f8#64) .full bundle.signedPreKeyPublic) -∗
        Bug02Params758 m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS) := by
  dsimp only [Bug02Params758, IdentityKeyPairAt, KeyPairAt]
  refine Entails.trans (by sep_perm : _ ⊢
    (IdentityKeyAt (spF + 0x338#64) .full ourIk ∗ PublicKeyAt (spF + 0x378#64) .full baseKp.publicKey ∗
      IdentityKeyAt (spF + 0x3b8#64) .full bundle.identityKey ∗
      PublicKeyAt (spF + 0x3f8#64) .full bundle.signedPreKeyPublic) ∗
    (⌜kpkClonePtr ≠ 0#64 ∧ kpkClonePtr.toNat + 1568 ≤ 2 ^ 64⌝ ∗
      (⌜(spF + 0x288#64).toNat + 64 ≤ 2 ^ 64⌝ ∗ PublicKeyAt (spF + 0x288#64) .full baseKp.publicKey ∗
        PrivateKeyAt ((spF + 0x288#64) + 32#64) .full baseKp.privateKey) ∗
      ptsToUninit (spF + 0x2c8#64) 0x28 ∗ OptPreKeyIdAt (spF + 0x2f0#64) .full bundle.preKeyId ∗
      ptsToUninit (spF + 0x2f8#64) 0x40 ∗ ⌜(spF + 0x338#64).toNat + 64 ≤ 2 ^ 64⌝ ∗
      PrivateKeyAt ((spF + 0x338#64) + 32#64) .full ourIdSk ∗ ⌜(spF + 0x378#64).toNat + 64 ≤ 2 ^ 64⌝ ∗
      PrivateKeyAt ((spF + 0x378#64) + 32#64) .full baseKp.privateKey ∗
      PublicKeyAt (spF + 0x3d8#64) .full bundle.signedPreKeyPublic ∗
      ptsToU64 (spF + 0x418#64) .full kpkClonePtr ∗ ptsToU64 (spF + 0x420#64) .full 1568#64 ∗
      OptPublicKeyAt (spF + 0x428#64) .full bundle.preKeyPublic ∗
      ptsToU8 (spF + 0x449#64) .full (if selfS then 1#8 else 0#8) ∗ ptsToUninit (spF + 0x44a#64) 0x17e ∗
      ptsTo kpkClonePtr .full bundle.kyberPreKeyPublicRaw ∗ m.Block kpkClonePtr 1568))
    (sepConj_mono_right _ (sepImp_intro (by sep_perm)))

private theorem preKeyBundleOwn_reg_ik_lens (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (b : PreKeyBundleData) :
    PreKeyBundleOwn block ptr dq b ⊢
      ⌜ptr.toNat + 192 ≤ 2 ^ 64⌝ ∗
      (IdentityKeyAt (ptr + 0x78#64) dq b.identityKey ∗ ptsToU32 (ptr + 0x98#64) dq b.registrationId) ∗
      ((IdentityKeyAt (ptr + 0x78#64) dq b.identityKey ∗ ptsToU32 (ptr + 0x98#64) dq b.registrationId) -∗
        PreKeyBundleOwn block ptr dq b) := by
  unfold PreKeyBundleOwn
  refine sepExists_elim fun p1 => sepExists_elim fun p2 => sepExists_elim fun p3 =>
    pure_sepConj_elim_left fun ⟨hbnd, hl1, hl2, hl3⟩ => ?_
  rw [pure_eq_emp hbnd, emp_sepConj]
  refine mk_lens (by sep_frame; exact Entails.rfl) ?_
  refine Entails.trans ?_ (sepExists_intro _ p1); refine Entails.trans ?_ (sepExists_intro _ p2)
  refine Entails.trans ?_ (sepExists_intro _ p3)
  rw [pure_eq_emp ⟨hbnd, hl1, hl2, hl3⟩, emp_sepConj]; sep_perm

private theorem sessionStructure_set_regs_450_lens (block : BitVec 64 → Nat → SepProp)
    (spF : BitVec 64) (sd : ProtoSessionData) (remReg locReg : BitVec 32) :
    SessionStructureOwn block (spF + 0x450#64) .full sd ⊢
      ⌜(spF + 0x450#64).toNat + 344 ≤ 2 ^ 64⌝ ∗
      (ptsToU32 (spF + 0x5a0#64) .full sd.remoteRegistrationId ∗
        ptsToU32 (spF + 0x5a4#64) .full sd.localRegistrationId) ∗
      ((ptsToU32 (spF + 0x5a0#64) .full remReg ∗ ptsToU32 (spF + 0x5a4#64) .full locReg) -∗
        SessionStructureOwn block (spF + 0x450#64) .full
          { sd with remoteRegistrationId := remReg, localRegistrationId := locReg }) := by
  dsimp only [SessionStructureOwn]; refine pure_sepConj_elim_left fun hbnd => ?_
  rw [pure_eq_emp hbnd, emp_sepConj,
    show (spF + 0x450#64) + 0x150#64 = spF + 0x5a0#64 by simp only [BitVec.add_assoc, BitVec.reduceAdd],
    show (spF + 0x450#64) + 0x154#64 = spF + 0x5a4#64 by simp only [BitVec.add_assoc, BitVec.reduceAdd]]
  let Borrow := ptsToU32 (spF + 0x5a0#64) .full sd.remoteRegistrationId ∗
    ptsToU32 (spF + 0x5a4#64) .full sd.localRegistrationId
  refine Entails.trans (by dsimp only [Borrow]; sep_frame; exact Entails.rfl : _ ⊢ Borrow ∗ _)
    (sepConj_mono_right Borrow (sepImp_intro (by rw [emp_sepConj]; sep_perm)))

private theorem bug02_save_id_slots_eq (pl : LinkPlacement)
    (spF remotePtr localPtr idPtr bundlePtr : BitVec 64) :
    (ptsTo (spF + 0xd0#64) .full (leBytes64 remotePtr ++ leBytes64 localPtr) ∗
      ptsTo (spF + 0xf0#64) .full (leBytes64 idPtr ++ leBytes64 (pl.atomAddr identityStoreVtAtom.id)) ∗
      ptsTo (spF + 0x100#64) .full (leBytes64 bundlePtr ++ leBytes64 (spF + 0x1c6f#64))) =
    (ptsToU64 (spF + 0xd0#64) .full remotePtr ∗ ptsToU64 (spF + 0xd8#64) .full localPtr ∗
      ptsToU64 (spF + 0xf0#64) .full idPtr ∗
      ptsTo (spF + 0xf8#64) .full (leBytes64 (pl.atomAddr identityStoreVtAtom.id) ++ leBytes64 bundlePtr) ∗
      ptsToU64 (spF + 0x108#64) .full (spF + 0x1c6f#64)) := by
  rw [← ptsToU64_pair_eq (spF + 0xd0#64), ← ptsToU64_pair_eq (spF + 0xf0#64),
    ← ptsToU64_pair_eq (spF + 0x100#64), ← ptsToU64_pair_eq (spF + 0xf8#64)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm

private theorem pack_reloc_sd3 {block : BitVec 64 → Nat → SepProp} (spF : BitVec 64) (w0 : BitVec 64)
    (bs336 : List (BitVec 8)) (hl336 : bs336.length = 336) (sd : ProtoSessionData) :
    (ptsTo (spF + 0x450#64) .full (leBytes64 w0) ∗
      ptsTo (spF + 0x458#64) .full (leBytes64 (word64OfBytesLE (bs336.take 48) 0)) ∗
      ptsTo (spF + 0x460#64) .full (leBytes64 (word64OfBytesLE ((bs336.take 48).drop 8) 0)) ∗
      ptsTo (spF + 0x468#64) .full (leBytes64 (word64OfBytesLE ((bs336.take 48).drop 16) 0)) ∗
      ptsTo (spF + 0x470#64) .full (leBytes64 (word64OfBytesLE ((bs336.take 48).drop 24) 0)) ∗
      ptsTo (spF + 0x478#64) .full (leBytes64 (word64OfBytesLE ((bs336.take 48).drop 32) 0)) ∗
      ptsTo (spF + 0x480#64) .full (leBytes64 (word64OfBytesLE ((bs336.take 48).drop 40) 0)) ∗
      ptsTo (spF + 0x488#64) .full (bs336.drop 48) ∗
      ((ptsToU64 (spF + 0x450#64) .full w0 ∗ ptsTo ((spF + 0x450#64) + 8#64) .full bs336) -∗
        SessionStructureOwn block (spF + 0x450#64) .full sd)) ⊢
    SessionStructureOwn block (spF + 0x450#64) .full sd := by
  have hl48 : (bs336.take 48).length = 48 := by simp [hl336]
  have hb48 := (split_ptsTo_48_6x64 (spF + 0x458#64) hl48).symm
  have hb_all := ptsTo_append_len (spF + 0x458#64) (bs336.take 48) (bs336.drop 48) 48 hl48 (by simp [hl336])
  rw [List.take_append_drop 48 bs336] at hb_all
  dsimp only [ptsToU64] at hb48 ⊢; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hb48 hb_all ⊢
  have hhead : (ptsTo (spF + 0x450#64) .full (leBytes64 w0) ∗
      ptsTo (spF + 0x458#64) .full (leBytes64 (word64OfBytesLE (bs336.take 48) 0)) ∗
      ptsTo (spF + 0x460#64) .full (leBytes64 (word64OfBytesLE ((bs336.take 48).drop 8) 0)) ∗
      ptsTo (spF + 0x468#64) .full (leBytes64 (word64OfBytesLE ((bs336.take 48).drop 16) 0)) ∗
      ptsTo (spF + 0x470#64) .full (leBytes64 (word64OfBytesLE ((bs336.take 48).drop 24) 0)) ∗
      ptsTo (spF + 0x478#64) .full (leBytes64 (word64OfBytesLE ((bs336.take 48).drop 32) 0)) ∗
      ptsTo (spF + 0x480#64) .full (leBytes64 (word64OfBytesLE ((bs336.take 48).drop 40) 0)) ∗
      ptsTo (spF + 0x488#64) .full (bs336.drop 48)) ⊢
      (ptsTo (spF + 0x450#64) .full (leBytes64 w0) ∗ ptsTo (spF + 0x458#64) .full bs336) := by
    rw [← hb_all, ← hb48]; simp only [sepConj_assoc]; exact Entails.rfl
  exact Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ hhead) (sepImp_mp_swap _ _))

/-! ## 2. Sub-Step 4a (`+0x12e4..+0x1474`): Build `bug02Sd3`, Relocate to `spF + 0x450`, Skip `log!` -/

private theorem bug02_build_state_12e4_to_1360 {Keep : SepProp} {rb0 r9 : MachineRegs} {rem pa6 sa6 : Nat}
    {post : BitVec 64 → SepProp} (sretPtr ctPtr ctLen : BitVec 64)
    (ctBs sendRk pqState : List (BitVec 8)) (ourIk : IdentityKey) (basePub : PublicKey)
    (sendKp : KeyPair) (bundle : PreKeyBundleData) (ck sendCk : ChainKey)
    (env : Bug02InitiateEnv onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7392 ≤ rb0.sp.toNat)
    (hrem : 48 + m.freeStackNeed + pops.callStack ≤ rem) (hsrk32 : sendRk.length = 32)
    (hpa6 : 3 * pops.callPhys ≤ pa6) (hsa6 : 3 * pops.callSlots ≤ sa6)
    (hsp : r9.sp = rb0.sp - 7392#64) (hx19 : r9.x19 = sretPtr)
    (hx20 : r9.x20 = (rb0.sp - 7392#64) + 0x338#64) (hx21 : r9.x21 = (rb0.sp - 7392#64) + 0x378#64)
    (hx24 : r9.x24 = (rb0.sp - 7392#64) + 0x1c30#64) (hx29 : r9.x29 = (rb0.sp - 7392#64) + 0x1c80#64)
    (hsimd : SimdCsEq rb0 r9)
    (hok : ∀ pa7 sa7 (r10 : MachineRegs), let spF := rb0.sp - 7392#64
      pa6 - 3 * pops.callPhys ≤ pa7 → sa6 - 3 * pops.callSlots ≤ sa7 → r10.sp = spF → r10.x19 = sretPtr →
      r10.x22 = spF + 0x15f0#64 → r10.x29 = spF + 0x1c80#64 → SimdCsEq rb0 r10 →
      Reaches onExit (pl.atomAddr bug02InitiateAtom.id + 0x1360#64)
        (ctx ∗ regsOwn r10 ∗ StackBelow spF rem ∗ ptsToUninit spF 0x80 ∗
          IdentityKeyAt (spF + 0x338#64) .full ourIk ∗ PublicKeyAt (spF + 0x378#64) .full basePub ∗
          IdentityKeyAt (spF + 0x3b8#64) .full bundle.identityKey ∗
          PublicKeyAt (spF + 0x3f8#64) .full bundle.signedPreKeyPublic ∗
          ptsToUninit (spF + 0x5e0#64) 0x1010 ∗
          SessionStructureOwn m.Block (spF + 0x15f0#64) .full
            (bug02Sd3 ourIk bundle basePub sendKp sendRk ck sendCk pqState ctBs) ∗
          ptsToUninit (spF + 0x1748#64) 0x538 ∗ m.Heap pa7 sa7 ∗ Keep) post) :
    let spF := rb0.sp - 7392#64
    Reaches onExit (pl.atomAddr bug02InitiateAtom.id + 0x12e4#64)
      (ctx ∗ regsOwn r9 ∗ StackBelow spF rem ∗ ptsToUninit spF 0x60 ∗
        ptsToU64 (spF + 0x60#64) .full ctPtr ∗ ptsToU64 (spF + 0x68#64) .full ctLen ∗
        ptsToU64 (spF + 0x70#64) .full (spF + 0x3f8#64) ∗ ptsToU64 (spF + 0x78#64) .full (spF + 0x3b8#64) ∗
        BoxSliceRegsOwn m.Block ctPtr ctLen (8#8 :: ctBs) ∗
        IdentityKeyAt (spF + 0x338#64) .full ourIk ∗ PublicKeyAt (spF + 0x378#64) .full basePub ∗
        IdentityKeyAt (spF + 0x3b8#64) .full bundle.identityKey ∗
        PublicKeyAt (spF + 0x3f8#64) .full bundle.signedPreKeyPublic ∗
        ptsToUninit (spF + 0x5e0#64) 0x2e0 ∗ ChainKeyAt (spF + 0x8c0#64) .full ck ∗
        ptsToUninit (spF + 0x8e4#64) 0x2c ∗ ChainKeyAt (spF + 0x910#64) .full sendCk ∗
        ptsToUninit (spF + 0x934#64) 0x7c ∗ KeyPairAt (spF + 0x9b0#64) .full sendKp ∗
        ptsToUninit (spF + 0x9f0#64) 0x5e0 ∗ ptsToU64 (spF + 0xfd0#64) .full 0#64 ∗
        RustVecU8Own m.Block (spF + 0xfd8#64) .full pqState ∗ ptsToUninit (spF + 0xff0#64) 0xc40 ∗
        ptsTo (spF + 0x1c30#64) .full sendRk ∗ ptsToUninit (spF + 0x1c50#64) 0x30 ∗
        m.Heap pa6 sa6 ∗ Keep) post := by
  have ⟨_, _, _, hfd0_al, hfd0_344, h15f0_al, h15f0_344, _, h1c30_32, h1c50_24⟩ :=
    b02_frame_bounds hsp0 hf_le
  dsimp only
  b02_split_uninit (rb0.sp - 7392#64) + 0xff0#64, 0xc40, [312, 0x4c8, 344, 0x4e8]
  b02_split_uninit (rb0.sp - 7392#64) + 0x1c50#64, 0x30, [8, 16, 24]
  refine reaches_apply_sub (reloc_vecU8 m.Block .full pqState ((rb0.sp - 7392#64) + 0xfd8#64)
    ((rb0.sp - 7392#64) + 0x1c50#64) h1c50_24) (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨bsPq, hlPq⟩
  have hsplit24 : ∀ a : BitVec 64, ptsTo a .full bsPq =
      (ptsToU64 a .full (word64OfBytesLE bsPq 0) ∗
        ptsToU128 (a + 8#64) .full (word128OfBytesLE (bsPq.drop 8) 0)) := fun a => by
    rw [split_ptsTo_word64 a (n := 16) hlPq, split_ptsTo_word128 (a + 8#64) (n := 0) (by simp [hlPq]),
      List.eq_nil_of_length_eq_zero (by simp [hlPq] : ((bsPq.drop 8).drop 16).length = 0),
      AtomSep.ptsTo_nil, sepConj_emp]
  have hsp_fd8 := hsplit24 ((rb0.sp - 7392#64) + 0xfd8#64)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hsp_fd8
  sep_rw [Entails.of_eq hsp_fd8]
  b02_enter b02Win12e4, 0x12e4, 0x0, env.hcode, env.hpl.no_veneers, b02Win12e4_ok
  rw [regs_eq_of_fields r9 { r9 with
      sp := rb0.sp - 7392#64, x19 := sretPtr, x20 := (rb0.sp - 7392#64) + 0x338#64,
      x21 := (rb0.sp - 7392#64) + 0x378#64, x24 := (rb0.sp - 7392#64) + 0x1c30#64,
      x29 := (rb0.sp - 7392#64) + 0x1c80#64 }
    (h19 := hx19) (h20 := hx20) (h21 := hx21) (h24 := hx24) (h29 := hx29) (hsp := hsp)]
  sym_steps to 0x38
  have hpq_dst : (ptsTo ((rb0.sp - 7392#64) + 0x1c50#64) .full (leBytes64 (word64OfBytesLE bsPq 0)) ∗
      ptsTo ((rb0.sp - 7392#64) + 0x1c58#64) .full (leBytes128 (word128OfBytesLE (bsPq.drop 8) 0)) ∗
      (ptsTo ((rb0.sp - 7392#64) + 0x1c50#64) .full bsPq -∗
        RustVecU8Own m.Block ((rb0.sp - 7392#64) + 0x1c50#64) .full pqState)) ⊢
      RustVecU8Own m.Block ((rb0.sp - 7392#64) + 0x1c50#64) .full pqState := by
    have hj := hsplit24 ((rb0.sp - 7392#64) + 0x1c50#64)
    dsimp only [ptsToU64, ptsToU128] at hj; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hj
    rw [← sepConj_assoc, ← hj]; exact sepImp_mp_swap _ _
  refine reaches_apply_sub hpq_dst (by sep_frame; exact Entails.rfl) ?_
  have hpa_c1 : pops.callPhys ≤ pa6 := by omega
  have hsa_c1 : pops.callSlots ≤ sa6 := by omega
  b02_call b02Win12e4, 0x12e4, 0x38, env.hpl.no_veneers,
    (env.session_state_new_ok ((rb0.sp - 7392#64) + 0x15f0#64) ((rb0.sp - 7392#64) + 0x338#64)
      ((rb0.sp - 7392#64) + 0x3b8#64) ((rb0.sp - 7392#64) + 0x1c30#64) ((rb0.sp - 7392#64) + 0x378#64)
      ((rb0.sp - 7392#64) + 0x1c50#64) .full .full .full .full 4#8 ourIk bundle.identityKey sendRk basePub
      pqState pa6 sa6)
  have hcs1 := ‹CalleeSavedPreserved _ _›; sym_open_inv as ⟨pa6a, sa6a, hpa6a, hsa6a⟩
  b02_forget [bupd_u64 ((rb0.sp - 7392#64) + 0xfd0#64), bupd_u64 ((rb0.sp - 7392#64) + 0xfd8#64),
    bupd_u128 ((rb0.sp - 7392#64) + 0xfe0#64)]
  b02_merge_uninit (rb0.sp - 7392#64) + 0xfd0#64, 344, [8, 8, 16, 312]
  have hpa_c2 : pops.callPhys ≤ pa6a := by omega
  have hsa_c2 : pops.callSlots ≤ sa6a := by omega
  have hrc_len : (protoSessionNew 4#8 ourIk bundle.identityKey sendRk basePub pqState).receiverChains.length ≤ 5 :=
    Nat.zero_le 5
  sym_steps to 0x50
  b02_call b02Win12e4, 0x12e4, 0x50, env.hpl.no_veneers,
    (env.session_state_with_recv_ok ((rb0.sp - 7392#64) + 0xfd0#64) ((rb0.sp - 7392#64) + 0x15f0#64)
      ((rb0.sp - 7392#64) + 0x3f8#64) ((rb0.sp - 7392#64) + 0x8c0#64) .full .full
      (protoSessionNew 4#8 ourIk bundle.identityKey sendRk basePub pqState) bundle.signedPreKeyPublic ck pa6a sa6a)
  have hcs2 := ‹CalleeSavedPreserved _ _›; sym_open_inv as ⟨pa6b, sa6b, hpa6b, hsa6b⟩
  dsimp only [protoSessionNew, List.length_nil, Nat.zero_sub, List.nil_append, List.drop]
  have hpa_c3 : pops.callPhys ≤ pa6b := by omega
  have hsa_c3 : pops.callSlots ≤ sa6b := by omega
  sym_steps to 0x68
  let sd2 : ProtoSessionData :=
    { protoSessionNew 4#8 ourIk bundle.identityKey sendRk basePub pqState with
      receiverChains := [{ senderRatchetKey := bundle.signedPreKeyPublic.serialize
                           senderRatchetKeyPrivate := []
                           messageKeys := []
                           chainKey := some (.ofChainKey ck) }] }
  b02_call b02Win12e4, 0x12e4, 0x68, env.hpl.no_veneers,
    (env.session_state_with_send_ok ((rb0.sp - 7392#64) + 0x15f0#64) ((rb0.sp - 7392#64) + 0xfd0#64)
      ((rb0.sp - 7392#64) + 0x9b0#64) ((rb0.sp - 7392#64) + 0x910#64) .full .full sd2 sendKp sendCk pa6b sa6b)
  have hcs3 := ‹CalleeSavedPreserved _ _›; sym_open_inv as ⟨pa7, sa7, hpa7, hsa7⟩
  have h60_pair := ptsToU64_pair_eq ((rb0.sp - 7392#64) + 0x60#64) ctPtr ctLen
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h60_pair
  sep_rw [Entails.of_eq h60_pair]; sym_steps to 0x78
  b02_call b02Win12e4, 0x12e4, 0x78, env.hpl.no_veneers,
    (env.session_state_set_kyber_ct_ok ((rb0.sp - 7392#64) + 0x15f0#64)
      { sd2 with senderChain := some { senderRatchetKey := sendKp.publicKey.serialize
                                       senderRatchetKeyPrivate := sendKp.privateKey.bytes.toList
                                       messageKeys := []
                                       chainKey := some (.ofChainKey sendCk) } } (8#8 :: ctBs) pa7 sa7)
  have hcs4 := ‹CalleeSavedPreserved _ _›; sym_bind_regs r10
  b02_forget [bupd_raw ((rb0.sp - 7392#64) + 0x60#64), bupd_u64 ((rb0.sp - 7392#64) + 0x70#64),
    bupd_u64 ((rb0.sp - 7392#64) + 0x78#64), bupd_chainKey ((rb0.sp - 7392#64) + 0x8c0#64),
    bupd_chainKey ((rb0.sp - 7392#64) + 0x910#64), bupd_keyPair ((rb0.sp - 7392#64) + 0x9b0#64),
    bupd_pts ((rb0.sp - 7392#64) + 0x1c30#64) hsrk32]
  b02_merge_uninit rb0.sp - 7392#64, 0x80, [0x60, 16, 8, 8]
  b02_merge_uninit (rb0.sp - 7392#64) + 0x5e0#64, 0x1010, [0x2e0, 36, 0x2c, 36, 0x7c, 64, 0x5e0, 344, 0x4c8]
  b02_merge_uninit (rb0.sp - 7392#64) + 0x1748#64, 0x538, [0x4e8, 32, 24, 24]
  b02_exit ctx 0x1360#64
  exact Reaches.mono_pre (by dsimp only [sd2, protoSessionNew, bug02Sd3]; sep_perm)
    (hok pa7 sa7 r10 (by omega) (by omega) rfl rfl rfl rfl
      (simdCsEq_of_cs (simdCsEq_of_cs (simdCsEq_of_cs (simdCsEq_of_cs hsimd hcs1) hcs2) hcs3) hcs4))

private theorem bug02_reloc_1360_to_1474 {Keep : SepProp} {rb0 r10 : MachineRegs} {rem : Nat}
    {post : BitVec 64 → SepProp} (sretPtr : BitVec 64) (sd : ProtoSessionData)
    (env : Bug02InitiateEnv onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7392 ≤ rb0.sp.toNat) (hrem : 0 ≤ rem)
    (hsp : r10.sp = rb0.sp - 7392#64) (hx19 : r10.x19 = sretPtr)
    (hx22 : r10.x22 = (rb0.sp - 7392#64) + 0x15f0#64)
    (hx29 : r10.x29 = (rb0.sp - 7392#64) + 0x1c80#64) (hsimd : SimdCsEq rb0 r10)
    (hok : ∀ rM : MachineRegs, let spF := rb0.sp - 7392#64
      rM.sp = spF → rM.x19 = sretPtr → rM.x20 = spF + 0x450#64 → rM.x29 = spF + 0x1c80#64 →
      SimdCsEq rb0 rM →
      Reaches onExit (pl.atomAddr bug02InitiateAtom.id + 0x1474#64)
        (ctx ∗ regsOwn rM ∗ StackBelow spF rem ∗ SessionStructureOwn m.Block (spF + 0x450#64) .full sd ∗
          ptsToUninit (spF + 0x5a8#64) 1 ∗ ptsToU8 (spF + 0x5a9#64) .full 1#8 ∗
          ptsToUninit (spF + 0x5aa#64) 6 ∗ ptsToUninit (spF + 0x5b0#64) 24 ∗
          ptsToUninit (spF + 0x5e0#64) 0x16a0 ∗ Keep) post) :
    let spF := rb0.sp - 7392#64
    Reaches onExit (pl.atomAddr bug02InitiateAtom.id + 0x1360#64)
      (ctx ∗ regsOwn r10 ∗ StackBelow spF rem ∗ ptsToUninit (spF + 0x450#64) 0x178 ∗
        ptsToUninit (spF + 0x5e0#64) 0x1010 ∗ SessionStructureOwn m.Block (spF + 0x15f0#64) .full sd ∗
        ptsToUninit (spF + 0x1748#64) 0x538 ∗ Keep) post := by
  have h450_344 : ((rb0.sp - 7392#64) + 0x450#64).toNat + (8 + 336) ≤ 2 ^ 64 := by bv_omega
  have _ := hrem; dsimp only
  refine reaches_apply_sub (relocHead_sessionStructure m.Block sd ((rb0.sp - 7392#64) + 0x15f0#64)
    ((rb0.sp - 7392#64) + 0x450#64) h450_344) (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨w0, bs336, hw0, hl336⟩
  have hl48 : (bs336.take 48).length = 48 := by simp [hl336]
  have hl288 : (bs336.drop 48).length = 288 := by simp [hl336]
  have hbs336_sp : ptsTo ((rb0.sp - 7392#64) + 0x15f8#64) .full bs336 =
      (ptsTo ((rb0.sp - 7392#64) + 0x15f8#64) .full (bs336.take 48) ∗
        ptsTo ((rb0.sp - 7392#64) + 0x1628#64) .full (bs336.drop 48)) := by
    have ha := (ptsTo_append_len ((rb0.sp - 7392#64) + 0x15f8#64) (bs336.take 48) (bs336.drop 48) 48 hl48
      (by simp [hl336])).symm
    rw [List.take_append_drop 48 bs336] at ha; simpa only [BitVec.add_assoc, BitVec.reduceAdd] using ha
  sep_rw [Entails.of_eq hbs336_sp]
  sep_rw [Entails.of_eq (split_ptsTo_48_6x64 ((rb0.sp - 7392#64) + 0x15f8#64) hl48)]
  b02_split_uninit (rb0.sp - 7392#64) + 0x5e0#64, 0x1010, [0x180, 288, 0xd70]
  b02_split_uninit (rb0.sp - 7392#64) + 0x450#64, 0x178, [8, 8, 8, 8, 8, 8, 8, 288, 1, 1, 6, 24]
  refine b02_reaches_with_maxLogSub b02Win1360 0x1360 env.hmaxLogOff (by sep_frame; exact Entails.rfl) ?_
  refine reaches_ptsTo_lt_pow64 (bs := leBytes64 0#64)
    (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) fun hlog_va => ?_
  b02_enter b02Win1360, 0x1360, 0x0, env.hcode, env.hpl.no_veneers, b02Win1360_ok
  rw [regs_eq_of_fields r10 { r10 with
      sp := rb0.sp - 7392#64, x19 := sretPtr, x22 := (rb0.sp - 7392#64) + 0x15f0#64,
      x29 := (rb0.sp - 7392#64) + 0x1c80#64 } (h19 := hx19) (h22 := hx22) (h29 := hx29) (hsp := hsp)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]; sym_steps to 0x28
  b02_call b02Win1360, 0x1360, 0x28, env.hpl.no_veneers, (bug02_memcpy_uninit_ok env .full (bs336.drop 48))
  have hcsM1 := ‹CalleeSavedPreserved _ _›; sym_open_inv as ⟨_⟩
  sym_steps to 0x30; sym_branch hcmn1
  · exact False.elim (neg1_add1_ne_zero_iff hw0.1 (beq_iff_eq.mp hcmn1))
  sym_steps to 0x44
  b02_call b02Win1360, 0x1360, 0x44, env.hpl.no_veneers, (bug02_memcpy_uninit_ok env .full (bs336.drop 48))
  have hcsM2 := ‹CalleeSavedPreserved _ _›; sym_open_inv as ⟨_⟩
  sym_steps to 0x114; sym_bind_regs rM
  have hpack := pack_reloc_sd3 (block := m.Block) (rb0.sp - 7392#64) w0 bs336 hl336 sd
  dsimp only [ptsToU64] at hpack; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpack
  refine reaches_apply_sub hpack (by sep_frame; exact Entails.rfl) ?_
  b02_forget [bupd_pts ((rb0.sp - 7392#64) + 0x760#64) hl288, bupd_u64 ((rb0.sp - 7392#64) + 0x15f0#64),
    bupd_u64 ((rb0.sp - 7392#64) + 0x15f8#64), bupd_u64 ((rb0.sp - 7392#64) + 0x1600#64),
    bupd_u64 ((rb0.sp - 7392#64) + 0x1608#64), bupd_u64 ((rb0.sp - 7392#64) + 0x1610#64),
    bupd_u64 ((rb0.sp - 7392#64) + 0x1618#64), bupd_u64 ((rb0.sp - 7392#64) + 0x1620#64),
    bupd_pts ((rb0.sp - 7392#64) + 0x1628#64) hl288]
  b02_merge_uninit (rb0.sp - 7392#64) + 0x5e0#64, 0x16a0, [0x180, 288, 0xd70, 8, 8, 8, 8, 8, 8, 8, 288, 0x538]
  b02_exit ctx 0x1474#64
  exact Reaches.mono_pre (by dsimp only [ptsToU8]; sep_perm)
    (hok rM rfl rfl rfl rfl (simdCsEq_of_cs (simdCsEq_of_cs hsimd hcsM1) hcsM2))

/-! ## 3. Sub-Step 4b (`+0x1474..+0x15f8`): `get_local_registration_id` Happy Path -/

local macro "b02_drop_fut_x23" env:ident "," rb0:ident "," rem:ident "," hspF_al:ident ","
    vt:term "," w:ident "," wOff:term "," wOk:ident "," r1:ident "," futSz:num "," pa:ident "," sa:ident ","
    hl40:ident "," forgetFut:tactic "," rOut:ident "," exitOff:term "," hcsD:ident "," hcsF:ident : tactic =>
  `(tactic| (
    refine reaches_pers_extract $vt ?_; dsimp only [DynFutureVtableLoaded]; sym_open_inv
    b02_enter $w, $wOff, 0x0, ($env).hcode, ($env).hpl.no_veneers, $wOk
    sym_steps to 0x20; sym_bind_regs rD0
    refine b02_opt_drop_x23 0x20 (rb := rD0) (rem := $rem)
      (AbiCallOk.mono_ctx (sepConj_elim_right _ _) ($env).hs.fut_drop_noop_ok) $hspF_al rfl (by assumption) (by rfl_kernel)
      (by rw [show rD0.sp = MachineRegs.sp $rb0 - 7392#64 from rfl]; sep_frame; exact Entails.rfl) fun rD1 $hcsD => ?_
    rw [show rD0.sp = MachineRegs.sp $rb0 - 7392#64 from rfl]; b02_rw_cs rD0 $hcsD
    $forgetFut
    sym_steps to 0x3c
    b02_call $w, $wOff, 0x3c, ($env).hpl.no_veneers, (bug02_dealloc_ok $env ($r1).x0 $futSz $pa $sa)
    have $hcsF := ‹CalleeSavedPreserved _ _›
    sym_steps to 0x48; sym_bind_regs $rOut; b02_exit ctx $exitOff
    have hpoll48 := b02_bupd_poll48_5x64 ((MachineRegs.sp $rb0 - 7392#64) + 0x15f0#64) (w0 := resultOkNeg2Word) $hl40
    dsimp only [resultOkNeg2Word, ptsToU64] at hpoll48; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpoll48
    b02_forget [hpoll48]
    b02_merge_uninit (MachineRegs.sp $rb0 - 7392#64) + 0x5e0#64, 0x16a0, [0x1010, 48, 0x660]))

private theorem bug02_get_local_reg_1474_to_15f8 {Keep : SepProp} {rb0 rM : MachineRegs} {rem pa7 sa7 : Nat}
    {dqIdOwn dqFs : Dfrac} {entries : FsPath → Option FsEntry} {chIdOwn : DirChanges}
    {post : BitVec 64 → SepProp}
    (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr : BitVec 64) (localRegId : BitVec 32)
    (env : Bug02InitiateEnv onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7392 ≤ rb0.sp.toNat)
    (hrem : 128 + m.mallocStackNeed + m.freeStackNeed + sops.pollStack ≤ rem)
    (hv_reg : DirValidRead entries [] chIdOwn regIdFileBytes)
    (hreg : evalGetLocalRegId entries chIdOwn = some localRegId)
    (hpa7 : 132224 + sops.pollPhys ≤ pa7) (hsa7 : 32 + sops.pollSlots ≤ sa7)
    (hsp : rM.sp = rb0.sp - 7392#64) (hx19 : rM.x19 = sretPtr)
    (hx20 : rM.x20 = (rb0.sp - 7392#64) + 0x450#64) (hx29 : rM.x29 = (rb0.sp - 7392#64) + 0x1c80#64)
    (hsimd : SimdCsEq rb0 rM)
    (hok : ∀ pa8 sa8 (r12 : MachineRegs), let spF := rb0.sp - 7392#64
      pa7 - (132224 + sops.pollPhys) ≤ pa8 → sa7 - (32 + sops.pollSlots) ≤ sa8 →
      r12.sp = spF → r12.x19 = sretPtr → r12.x20 = spF + 0x450#64 →
      r12.x27.truncate 32 = localRegId → r12.x29 = spF + 0x1c80#64 → SimdCsEq rb0 r12 →
      Reaches onExit (pl.atomAddr bug02InitiateAtom.id + 0x15f8#64)
        (ctx ∗ regsOwn r12 ∗ StackBelow spF rem ∗
          Bug02InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
          ptsToU64 (spF + 0x5b0#64) .full (spF + 0x450#64) ∗ ptsToUninit (spF + 0x5b8#64) 16 ∗
          Bug02WakerSlots pl spF ∗ ptsToUninit (spF + 0x5e0#64) 0x16a0 ∗
          DirOwn m.Block idPtr 1#64 0 dqIdOwn chIdOwn ∗ openatCap ∗ fsEntries dqFs entries ∗
          m.Heap pa8 sa8 ∗ Keep) post) :
    let spF := rb0.sp - 7392#64
    Reaches onExit (pl.atomAddr bug02InitiateAtom.id + 0x1474#64)
      (ctx ∗ regsOwn rM ∗ StackBelow spF rem ∗
        Bug02InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
        ptsToUninit (spF + 0x5b0#64) 24 ∗ Bug02WakerSlots pl spF ∗ ptsToUninit (spF + 0x5e0#64) 0x16a0 ∗
        DirOwn m.Block idPtr 1#64 0 dqIdOwn chIdOwn ∗ openatCap ∗ fsEntries dqFs entries ∗
        m.Heap pa7 sa7 ∗ Keep) post := by
  have ⟨hspF_al, _, _, _, _, h15f0_al, _, h15f0_48, _, _⟩ := b02_frame_bounds hsp0 hf_le
  have hm16p : mallocPhysCost 16 = 131840 := by decide
  have hm16s : mallocSlotsCost 16 = 32 := by decide
  have hpa16 : mallocPhysCost 16 ≤ pa7 := by omega
  have hsa16 : mallocSlotsCost 16 ≤ sa7 := by omega
  dsimp only
  refine reaches_pers_extract (bug02_vt_get_reg_id env) ?_; sym_open_inv
  refine reaches_pers_extract env.hs.vt_get_local_reg ?_; dsimp only [DynFutureVtableLoaded]; sym_open_inv
  b02_split_uninit (rb0.sp - 7392#64) + 0x5b0#64, 24, [8, 8, 8]
  b02_split_uninit (rb0.sp - 7392#64) + 0x5e0#64, 0x16a0, [0x1010, 48, 0x660]
  b02_enter b02Win1474, 0x1474, 0x0, env.hcode, env.hpl.no_veneers, b02Win1474_ok
  rw [regs_eq_of_fields rM { rM with
      sp := rb0.sp - 7392#64, x19 := sretPtr, x20 := (rb0.sp - 7392#64) + 0x450#64,
      x29 := (rb0.sp - 7392#64) + 0x1c80#64 } (h19 := hx19) (h20 := hx20) (h29 := hx29) (hsp := hsp)]
  dsimp only [Bug02InitiateLocals]; sym_steps to 0xc; sym_step; sym_bind_regs rCall1
  refine b02_blr (rb := rCall1) (cap := rem) (nextPc := _ + 0x10#64)
    (AbiCallOk.mono_ctx (sepConj_elim_right _ _) (env.hs.get_local_reg_ok idPtr pa7 sa7))
    hspF_al rfl (by dsimp [getLocalRegistrationIdSpec, boxed16SelfTraitSpec]; omega)
    (by dsimp only [getLocalRegistrationIdSpec, boxed16SelfTraitSpec]
        rw [show rCall1.sp = rb0.sp - 7392#64 from rfl, pure_eq_emp ⟨rfl, hpa16, hsa16⟩, emp_sepConj]
        sep_frame; exact Entails.rfl) fun r1 hcs1 => ?_
  rw [show rCall1.sp = rb0.sp - 7392#64 from rfl]
  dsimp only [getLocalRegistrationIdSpec, boxed16SelfTraitSpec]; sym_open_inv as ⟨hvt1⟩
  b02_rw_cs_x1 rCall1 hcs1 hvt1
  sym_steps to 0x28; sym_step; sym_bind_regs rCall2
  refine b02_blr (rb := rCall2) (cap := rem) (nextPc := _ + 0x2c#64)
    (AbiCallOk.mono_ctx (sepConj_elim_right _ _)
      (env.hs.poll_get_local_reg_ok ((rb0.sp - 7392#64) + 0x15f0#64) r1.x0 idPtr dqIdOwn dqFs entries chIdOwn
        (pa7 - mallocPhysCost 16) (sa7 - mallocSlotsCost 16)))
    hspF_al rfl (by dsimp [getLocalRegistrationIdPollSpec]; omega)
    (by dsimp only [getLocalRegistrationIdPollSpec]
        rw [show rCall2.sp = rb0.sp - 7392#64 from rfl,
          pure_eq_emp ⟨rfl, rfl, h15f0_al, h15f0_48, hv_reg, by omega, by omega⟩, emp_sepConj]
        sep_frame; exact Entails.rfl) fun r2 hcs2 => ?_
  rw [show rCall2.sp = rb0.sp - 7392#64 from rfl]
  dsimp only [getLocalRegistrationIdPollSpec]; rw [hreg]; sym_open_inv as ⟨pa8, sa8, hpa8, hsa8⟩
  dsimp only [PollReadyU32ResultOwn]; sym_open_inv as ⟨tail36, _, hl36⟩
  let bs40 := leBytes32 localRegId ++ tail36
  have hl40 : bs40.length = 40 := by simp [bs40, hl36, show (leBytes32 localRegId).length = 4 from rfl]
  have h15f8_40 : (ptsToU32 (((rb0.sp - 7392#64) + 0x15f0#64) + 8#64) .full localRegId ∗
      ptsTo (((rb0.sp - 7392#64) + 0x15f0#64) + 12#64) .full tail36) =
      ptsTo ((rb0.sp - 7392#64) + 0x15f8#64) .full bs40 := by
    have ha := ptsTo_append_len ((rb0.sp - 7392#64) + 0x15f8#64) (leBytes32 localRegId) tail36 4 rfl (by simp [hl36])
    dsimp only [ptsToU32, bs40]; simpa only [BitVec.add_assoc, BitVec.reduceAdd] using ha
  sep_rw [Entails.of_eq h15f8_40]; sep_rw [Entails.of_eq (b02_split_ptsTo_15f8 (rb0.sp - 7392#64) hl40)]
  b02_rw_cs rCall2 hcs2; dsimp only [resultOkNeg2Word, ptsToU64]
  sym_steps to 0x13c; b02_exit ctx 0x15b0#64
  b02_drop_fut_x23 env, rb0, rem, hspF_al, env.hs.vt_get_local_reg, b02Win15b0, 0x15b0, b02Win15b0_ok, r1, 16, pa8, sa8, hl40,
    (refine reaches_forget_boxed16Self r1.x0 idPtr 1#8 (by sep_frame; exact Entails.rfl) fun hne_fut => ?_), r12, 0x15f8#64, hcsD1, hcsF
  b02_forget [bupd_raw ((rb0.sp - 7392#64) + 0x5b8#64), bupd_raw ((rb0.sp - 7392#64) + 0x5c0#64)]
  b02_merge_uninit (rb0.sp - 7392#64) + 0x5b8#64, 16, [8, 8]
  have hsimd2 : SimdCsEq rb0 r2 := simdCsEq_of_cs (simdCsEq_of_cs hsimd hcs1) hcs2
  exact Reaches.mono_pre (by dsimp only [Bug02InitiateLocals, ptsToU64]; sep_perm)
    (hok pa8 sa8 r12 (by omega) (by omega) rfl rfl rfl
      (word64_truncate32_leBytes32_append localRegId (by omega)) rfl
      (simdCsEq_of_cs (simdCsEq_of_cs hsimd2 hcsD1) hcsF))

/-! ## 4. Sub-Step 4c (`+0x15f8..+0x16f8`): Registration-ID Stores & `save_identity` Happy Path -/

private theorem bug02_save_id_15f8_to_16f8 {Keep : SepProp} {rb0 r12 : MachineRegs} {rem pa8 sa8 : Nat}
    {dqR dqB dqFs : Dfrac} {entries : FsPath → Option FsEntry} {rName : List (BitVec 8)} {rDev : BitVec 8}
    {chIdPeers : DirChanges} {post : BitVec 64 → SepProp}
    (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr : BitVec 64)
    (ctBs sendRk pqState : List (BitVec 8)) (ourIk : IdentityKey) (basePub : PublicKey)
    (sendKp : KeyPair) (bundle : PreKeyBundleData) (ck sendCk : ChainKey) (localRegId : BitVec 32)
    (env : Bug02InitiateEnv onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7392 ≤ rb0.sp.toNat)
    (hrem : 48 + m.mallocStackNeed + m.freeStackNeed + sops.pollStack ≤ rem)
    (hid_80 : idPtr.toNat + 80 ≤ 2 ^ 64) (hrn_len : rName.length ≤ 8180) (hpeers_cap : chIdPeers.length ≤ 64)
    (hv_peers : DirValidRead entries identitiesDirBytes chIdPeers rName)
    (hpeer : evalPeerIdentity entries chIdPeers rName = some none)
    (hpa8 : 132608 + sops.pollPhys ≤ pa8) (hsa8 : 32 + sops.pollSlots ≤ sa8)
    (hsp : r12.sp = rb0.sp - 7392#64) (hx19 : r12.x19 = sretPtr)
    (hx20 : r12.x20 = (rb0.sp - 7392#64) + 0x450#64) (hx27 : r12.x27.truncate 32 = localRegId)
    (hx29 : r12.x29 = (rb0.sp - 7392#64) + 0x1c80#64) (hsimd : SimdCsEq rb0 r12)
    (hok : ∀ pa9 sa9 (r13 : MachineRegs), let spF := rb0.sp - 7392#64
      pa8 - (132608 + sops.pollPhys) ≤ pa9 → sa8 - (32 + sops.pollSlots) ≤ sa9 →
      r13.sp = spF → r13.x19 = sretPtr → r13.x20 = spF + 0x450#64 → r13.x29 = spF + 0x1c80#64 →
      SimdCsEq rb0 r13 →
      Reaches onExit (pl.atomAddr bug02InitiateAtom.id + 0x16f8#64)
        (ctx ∗ regsOwn r13 ∗ StackBelow spF rem ∗
          Bug02InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
          SessionStructureOwn m.Block (spF + 0x450#64) .full
            (bug02BuildSessionState ourIk bundle basePub sendKp sendRk ck sendCk pqState ctBs localRegId) ∗
          ptsToU8 (spF + 0x5a9#64) .full 1#8 ∗ ptsToUninit (spF + 0x5b0#64) 24 ∗
          Bug02WakerSlots pl spF ∗ ptsToUninit (spF + 0x5e0#64) 0x16a0 ∗
          CliAddressOwn m.Block remotePtr dqR rName rDev ∗
          DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full
            (dirUpsert chIdPeers rName bundle.identityKey.publicKey.serialize) ∗
          PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗ openatCap ∗ fsEntries dqFs entries ∗
          m.Heap pa9 sa9 ∗ Keep) post) :
    let spF := rb0.sp - 7392#64
    Reaches onExit (pl.atomAddr bug02InitiateAtom.id + 0x15f8#64)
      (ctx ∗ regsOwn r12 ∗ StackBelow spF rem ∗
        Bug02InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
        SessionStructureOwn m.Block (spF + 0x450#64) .full
          (bug02Sd3 ourIk bundle basePub sendKp sendRk ck sendCk pqState ctBs) ∗
        ptsToU8 (spF + 0x5a9#64) .full 1#8 ∗ ptsToU64 (spF + 0x5b0#64) .full (spF + 0x450#64) ∗
        ptsToUninit (spF + 0x5b8#64) 16 ∗ Bug02WakerSlots pl spF ∗ ptsToUninit (spF + 0x5e0#64) 0x16a0 ∗
        CliAddressOwn m.Block remotePtr dqR rName rDev ∗
        DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
        PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗ openatCap ∗ fsEntries dqFs entries ∗
        m.Heap pa8 sa8 ∗ Keep) post := by
  have ⟨hspF_al, _, _, _, _, h15f0_al, _, h15f0_48, _, _⟩ := b02_frame_bounds hsp0 hf_le
  have hm32p : mallocPhysCost 32 = 132608 := by decide
  have hm32s : mallocSlotsCost 32 = 32 := by decide
  have hpa32 : mallocPhysCost 32 ≤ pa8 := by omega
  have hsa32 : mallocSlotsCost 32 ≤ sa8 := by omega
  dsimp only
  refine reaches_pers_extract (bug02_vt_save_id env) ?_; sym_open_inv
  refine reaches_pers_extract env.hs.vt_save_identity ?_; dsimp only [DynFutureVtableLoaded]; sym_open_inv
  b02_split_uninit (rb0.sp - 7392#64) + 0x5b8#64, 16, [8, 8]
  b02_split_uninit (rb0.sp - 7392#64) + 0x5e0#64, 0x16a0, [0x1010, 48, 0x660]
  refine reaches_apply_sub (sessionStructure_set_regs_450_lens m.Block (rb0.sp - 7392#64)
    (bug02Sd3 ourIk bundle basePub sendKp sendRk ck sendCk pqState ctBs) bundle.registrationId localRegId)
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨_⟩
  refine reaches_apply_sub (preKeyBundleOwn_reg_ik_lens m.Block bundlePtr dqB bundle)
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨_⟩
  refine reaches_apply_sub (cliAddressOwn_as_ref m.Block remotePtr dqR rName rDev)
    (by sep_frame; exact Entails.rfl) ?_
  dsimp only [Bug02InitiateLocals]
  have hslots := bug02_save_id_slots_eq pl (rb0.sp - 7392#64) remotePtr localPtr idPtr bundlePtr
  refine reaches_apply_sub (Entails.of_eq hslots) (by sep_frame; exact Entails.rfl) ?_
  b02_enter b02Win15f8, 0x15f8, 0x0, env.hcode, env.hpl.no_veneers, b02Win15f8_ok
  rw [regs_eq_of_fields r12 { r12 with
      sp := rb0.sp - 7392#64, x19 := sretPtr, x20 := (rb0.sp - 7392#64) + 0x450#64,
      x29 := (rb0.sp - 7392#64) + 0x1c80#64 } (h19 := hx19) (h20 := hx20) (h29 := hx29) (hsp := hsp)]
  sym_steps to 0x24; sym_step; sym_bind_regs rCall1
  refine b02_blr (rb := rCall1) (cap := rem) (nextPc := _ + 0x28#64)
    (AbiCallOk.mono_ctx (sepConj_elim_right _ _)
      (env.hs.save_identity_ok idPtr remotePtr (bundlePtr + 0x78#64) pa8 sa8))
    hspF_al rfl (by dsimp [saveIdentitySpec, boxed32Ptr3TraitSpec]; omega)
    (by dsimp only [saveIdentitySpec, boxed32Ptr3TraitSpec]
        rw [show rCall1.sp = rb0.sp - 7392#64 from rfl, pure_eq_emp ⟨rfl, rfl, rfl, hpa32, hsa32⟩, emp_sepConj]
        sep_frame; exact Entails.rfl) fun r1 hcs1 => ?_
  rw [show rCall1.sp = rb0.sp - 7392#64 from rfl]
  dsimp only [saveIdentitySpec, boxed32Ptr3TraitSpec]; sym_open_inv as ⟨hvt1⟩
  have hsd_eq : { bug02Sd3 ourIk bundle basePub sendKp sendRk ck sendCk pqState ctBs with
      remoteRegistrationId := bundle.registrationId, localRegistrationId := localRegId } =
      bug02BuildSessionState ourIk bundle basePub sendKp sendRk ck sendCk pqState ctBs localRegId := rfl
  have hpack_sd : (ptsTo ((rb0.sp - 7392#64) + 0x5a0#64) .full (leBytes32 bundle.registrationId) ∗
      ptsTo ((rb0.sp - 7392#64) + 0x5a4#64) .full (leBytes32 (r12.x27.truncate 32)) ∗
      ((ptsToU32 ((rb0.sp - 7392#64) + 0x5a0#64) .full bundle.registrationId ∗
          ptsToU32 ((rb0.sp - 7392#64) + 0x5a4#64) .full localRegId) -∗
        SessionStructureOwn m.Block ((rb0.sp - 7392#64) + 0x450#64) .full
          (bug02BuildSessionState ourIk bundle basePub sendKp sendRk ck sendCk pqState ctBs localRegId))) ⊢
      SessionStructureOwn m.Block ((rb0.sp - 7392#64) + 0x450#64) .full
        (bug02BuildSessionState ourIk bundle basePub sendKp sendRk ck sendCk pqState ctBs localRegId) := by
    rw [hx27]; dsimp only [ptsToU32]; exact Entails.trans (by rw [← sepConj_assoc]; exact Entails.rfl) (sepImp_mp_swap _ _)
  rw [hsd_eq]
  refine reaches_apply_sub hpack_sd (by sep_frame; exact Entails.rfl) ?_
  b02_rw_cs_x1 rCall1 hcs1 hvt1
  b02_forget [bupd_u64 ((rb0.sp - 7392#64) + 0x5b0#64)]
  sym_steps to 0x40; sym_step; sym_bind_regs rCall2
  refine b02_blr (rb := rCall2) (cap := rem) (nextPc := _ + 0x44#64)
    (AbiCallOk.mono_ctx (sepConj_elim_right _ _)
      (env.hs.poll_save_identity_ok ((rb0.sp - 7392#64) + 0x15f0#64) r1.x0 idPtr remotePtr (bundlePtr + 0x78#64)
        dqR dqB dqFs entries chIdPeers rName rDev bundle.identityKey (pa8 - mallocPhysCost 32) (sa8 - mallocSlotsCost 32)))
    hspF_al rfl (by dsimp [saveIdentityPollSpec]; omega)
    (by dsimp only [saveIdentityPollSpec]
        rw [show rCall2.sp = rb0.sp - 7392#64 from rfl,
          pure_eq_emp ⟨rfl, rfl, h15f0_al, h15f0_48, hid_80, hrn_len, hpeers_cap, hv_peers, by omega, by omega⟩,
          emp_sepConj]
        sep_frame; exact Entails.rfl) fun r2 hcs2 => ?_
  rw [show rCall2.sp = rb0.sp - 7392#64 from rfl]
  dsimp only [saveIdentityPollSpec]; rw [hpeer]; dsimp only; sym_open_inv as ⟨pa9, sa9, hpa9, hsa9⟩
  refine reaches_apply_sub (Entails.of_eq hslots.symm) (by sep_frame; exact Entails.rfl)
    (reaches_apply_sub (sepImp_mp_swap (CliAddressRef m.Block remotePtr dqR rName rDev)
        (CliAddressOwn m.Block remotePtr dqR rName rDev)) (by sep_frame; exact Entails.rfl)
      (reaches_apply_sub (sepImp_mp_swap
          (IdentityKeyAt (bundlePtr + 0x78#64) dqB bundle.identityKey ∗
            ptsToU32 (bundlePtr + 0x98#64) dqB bundle.registrationId)
          (PreKeyBundleOwn m.Block bundlePtr dqB bundle)) (by sep_frame; exact Entails.rfl) ?_))
  dsimp only [PollReadyBoolResultOwn]; sym_open_inv as ⟨tail39, _, hl39⟩
  let bs40 := [0#8] ++ tail39; have hl40 : bs40.length = 40 := by simp [bs40, hl39]
  have h15f8_40 : (ptsToU8 (((rb0.sp - 7392#64) + 0x15f0#64) + 8#64) .full 0#8 ∗
      ptsTo (((rb0.sp - 7392#64) + 0x15f0#64) + 9#64) .full tail39) =
      ptsTo ((rb0.sp - 7392#64) + 0x15f8#64) .full bs40 := by
    have ha := ptsTo_append_len ((rb0.sp - 7392#64) + 0x15f8#64) [0#8] tail39 1 rfl (by simp [hl39])
    dsimp only [ptsToU8, bs40]; simpa only [BitVec.add_assoc, BitVec.reduceAdd] using ha
  sep_rw [Entails.of_eq h15f8_40]; sep_rw [Entails.of_eq (b02_split_ptsTo_15f8 (rb0.sp - 7392#64) hl40)]
  b02_rw_cs rCall2 hcs2; dsimp only [resultOkNeg2Word, ptsToU64]
  sym_steps to 0xb8; b02_exit ctx 0x16b0#64
  b02_drop_fut_x23 env, rb0, rem, hspF_al, env.hs.vt_save_identity, b02Win16b0, 0x16b0, b02Win16b0_ok, r1, 32, pa9, sa9, hl40,
    (refine reaches_forget_boxed32Ptr3 r1.x0 idPtr remotePtr (bundlePtr + 0x78#64) 1#8 (by sep_frame; exact Entails.rfl) fun hne_fut => ?_), r13, 0x16f8#64, hcsD1, hcsF
  b02_forget [bupd_raw ((rb0.sp - 7392#64) + 0x5b0#64), bupd_raw ((rb0.sp - 7392#64) + 0x5b8#64)]
  b02_merge_uninit (rb0.sp - 7392#64) + 0x5b0#64, 24, [8, 8, 8]
  have hsimd2 : SimdCsEq rb0 r2 := simdCsEq_of_cs (simdCsEq_of_cs hsimd hcs1) hcs2
  exact Reaches.mono_pre (by dsimp only [Bug02InitiateLocals]; sep_perm)
    (hok pa9 sa9 r13 (by omega) (by omega) rfl rfl rfl rfl (simdCsEq_of_cs (simdCsEq_of_cs hsimd2 hcsD1) hcsF))

/-! ## 5. Sub-Step 4d (`+0x16f8..+0x1884` -> `+0x034c`): `promote_state`, `store_session`, & Epilogue -/

private theorem bug02_promote_store_16f8_to_ret {Frame Out : SepProp} {rb0 r13 : MachineRegs}
    {rem pa9 sa9 : Nat} {dqR : Dfrac} {rName : List (BitVec 8)} {rDev : BitVec 8}
    {chSess : DirChanges}
    (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr kpkClonePtr : BitVec 64)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (baseKp : KeyPair)
    (bundle : PreKeyBundleData) (selfS : Bool) (newSd : ProtoSessionData) (serBs : List (BitVec 8))
    (env : Bug02InitiateEnv onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7392 ≤ rb0.sp.toNat)
    (hrem : 128 + m.mallocStackNeed + m.freeStackNeed + pops.callStack + sops.pollStack ≤ rem)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hkpk_len : bundle.kyberPreKeyPublicRaw.length = 1568) (hrn_len : rName.length ≤ 8180)
    (hsess_cap : chSess.length ≤ 64) (hprom_nil : pops.promotePrev [] none = [])
    (hsess_ser : sops.sessSerBounded [] (some newSd))
    (hsess_enc : sops.sessEnc [] (some newSd) = some serBs)
    (hpa9 : 132608 + pops.callPhys + sops.sessPollPhys ≤ pa9)
    (hsa9 : 32 + pops.callSlots + sops.sessPollSlots ≤ sa9)
    (hsp : r13.sp = rb0.sp - 7392#64) (hx19 : r13.x19 = sretPtr)
    (hx20 : r13.x20 = (rb0.sp - 7392#64) + 0x450#64) (hx29 : r13.x29 = (rb0.sp - 7392#64) + 0x1c80#64)
    (hsimd : SimdCsEq rb0 r13)
    (hok_out : ∀ pa' sa',
      pa9 - (132608 + pops.callPhys + sops.sessPollPhys) ≤ pa' →
      sa9 - (32 + pops.callSlots + sops.sessPollSlots) ≤ sa' →
      PollReadyUnitResultOwn m.Block sretPtr true ∗ CliAddressOwn m.Block remotePtr dqR rName rDev ∗
        DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full
          (dirUpsert chSess (addressTextBytes rName rDev) serBs) ∗
        m.Heap pa' sa' ∗ Frame ⊢ Out) :
    let spF := rb0.sp - 7392#64
    Reaches onExit (pl.atomAddr bug02InitiateAtom.id + 0x16f8#64)
      (ctx ∗ regsOwn r13 ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 48 ∗ ptsToUninit spF 0x80 ∗
        Bug02InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
        SessionRecordRawOwn m.Block (spF + 0x118#64) .full [] none ∗
        Bug02Params44a m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗
        SessionStructureOwn m.Block (spF + 0x450#64) .full newSd ∗
        ptsToUninit (spF + 0x5a8#64) 1 ∗ ptsToU8 (spF + 0x5a9#64) .full 1#8 ∗
        ptsToUninit (spF + 0x5aa#64) 6 ∗ ptsToUninit (spF + 0x5b0#64) 24 ∗
        Bug02WakerSlots pl spF ∗ ptsToUninit (spF + 0x5e0#64) 0x16a0 ∗
        SavedRegs96 (spF + 0x1c80#64) rb0 ∗ CliAddressOwn m.Block remotePtr dqR rName rDev ∗
        DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗ m.Heap pa9 sa9 ∗ Frame)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp (rem + 7392) ∗ Out) := by
  have ⟨hspF_al, h118_ne, h118_al, _, _, h15f0_al, h15f0_344, h15f0_48, _, _⟩ :=
    b02_frame_bounds hsp0 hf_le
  have _ := env.archiveCurrBounded_none
  have hm32p : mallocPhysCost 32 = 132608 := by decide
  have hm32s : mallocSlotsCost 32 = 32 := by decide
  dsimp only
  refine reaches_pers_extract (bug02_vt_store_session env) ?_; sym_open_inv
  refine reaches_pers_extract env.hs.vt_store_session ?_; dsimp only [DynFutureVtableLoaded]; sym_open_inv
  b02_split_uninit (rb0.sp - 7392#64) + 0x5e0#64, 0x16a0, [0x1010, 344, 0x538]
  b02_split_uninit (rb0.sp - 7392#64) + 0x5b0#64, 24, [8, 8, 8]
  refine reaches_apply_sub (reloc_sessionStructure m.Block .full newSd ((rb0.sp - 7392#64) + 0x450#64)
    ((rb0.sp - 7392#64) + 0x15f0#64) h15f0_344) (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨bs344, hl344⟩
  refine reaches_apply_sub (cliAddressOwn_as_ref m.Block remotePtr dqR rName rDev)
    (by sep_frame; exact Entails.rfl) ?_
  dsimp only [Bug02InitiateLocals]
  have hd0 : ptsTo ((rb0.sp - 7392#64) + 0xd0#64) .full (leBytes64 remotePtr ++ leBytes64 localPtr) =
      (ptsToU64 ((rb0.sp - 7392#64) + 0xd0#64) .full remotePtr ∗
        ptsToU64 ((rb0.sp - 7392#64) + 0xd8#64) .full localPtr) := by
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
      (ptsToU64_pair_eq ((rb0.sp - 7392#64) + 0xd0#64) remotePtr localPtr).symm
  sep_rw [Entails.of_eq hd0]
  b02_enter b02Win16f8, 0x16f8, 0x0, env.hcode, env.hpl.no_veneers, b02Win16f8_ok
  rw [regs_eq_of_fields r13 { r13 with
      sp := rb0.sp - 7392#64, x19 := sretPtr, x20 := (rb0.sp - 7392#64) + 0x450#64,
      x29 := (rb0.sp - 7392#64) + 0x1c80#64 } (h19 := hx19) (h20 := hx20) (h29 := hx29) (hsp := hsp)]
  sym_steps to 0x14
  b02_call b02Win16f8, 0x16f8, 0x14, env.hpl.no_veneers, (bug02_memcpy_uninit_ok env .full bs344)
  have hcsM := ‹CalleeSavedPreserved _ _›; sym_open_inv as ⟨_⟩
  refine reaches_apply_sub (sepImp_mp_swap (ptsTo ((rb0.sp - 7392#64) + 0x15f0#64) .full bs344)
      (SessionStructureOwn m.Block ((rb0.sp - 7392#64) + 0x15f0#64) .full newSd))
    (by sep_frame; exact Entails.rfl) ?_
  b02_forget [bupd_pts ((rb0.sp - 7392#64) + 0x450#64) hl344]
  have hpa_p : pops.callPhys ≤ pa9 := by omega
  have hsa_p : pops.callSlots ≤ sa9 := by omega
  sym_steps to 0x28
  b02_call b02Win16f8, 0x16f8, 0x28, env.hpl.no_veneers,
    (env.session_record_promote_state_ok ((rb0.sp - 7392#64) + 0x118#64)
      ((rb0.sp - 7392#64) + 0x15f0#64) [] none newSd pa9 sa9)
  have hcsP := ‹CalleeSavedPreserved _ _›; sym_open_inv as ⟨pa10, sa10, hpa10, hsa10⟩; rw [hprom_nil]
  b02_repart_uninit (rb0.sp - 7392#64) + 0x15f0#64, 0x690, [344, 0x538], [48, 0x660]
  have hpa32 : mallocPhysCost 32 ≤ pa10 := by omega
  have hsa32 : mallocSlotsCost 32 ≤ sa10 := by omega
  sym_steps to 0x3c; sym_step; sym_bind_regs rCall1
  refine b02_blr (rb := rCall1) (cap := rem) (nextPc := _ + 0x40#64)
    (AbiCallOk.mono_ctx (sepConj_elim_right _ _)
      (env.hs.store_session_ok sessPtr remotePtr ((rb0.sp - 7392#64) + 0x118#64) pa10 sa10))
    hspF_al rfl (by dsimp [storeSessionSpec, boxed32Ptr3TraitSpec]; omega)
    (by dsimp only [storeSessionSpec, boxed32Ptr3TraitSpec]
        rw [show rCall1.sp = rb0.sp - 7392#64 from rfl, pure_eq_emp ⟨rfl, rfl, rfl, hpa32, hsa32⟩, emp_sepConj]
        sep_frame; exact Entails.rfl) fun r1 hcs1 => ?_
  rw [show rCall1.sp = rb0.sp - 7392#64 from rfl]
  dsimp only [storeSessionSpec, boxed32Ptr3TraitSpec]; sym_open_inv as ⟨hvt1⟩
  b02_rw_cs_x1 rCall1 hcs1 hvt1
  sym_steps to 0x58; sym_step; sym_bind_regs rCall2
  refine b02_blr (rb := rCall2) (cap := rem) (nextPc := _ + 0x5c#64)
    (AbiCallOk.mono_ctx (sepConj_elim_right _ _)
      (env.hs.poll_store_session_ok ((rb0.sp - 7392#64) + 0x15f0#64) r1.x0 sessPtr remotePtr
        ((rb0.sp - 7392#64) + 0x118#64) dqR .full chSess rName rDev [] (some newSd)
        (pa10 - mallocPhysCost 32) (sa10 - mallocSlotsCost 32)))
    hspF_al rfl (by dsimp [storeSessionPollSpec]; omega)
    (by dsimp only [storeSessionPollSpec]
        rw [show rCall2.sp = rb0.sp - 7392#64 from rfl,
          pure_eq_emp ⟨rfl, rfl, h15f0_al, h15f0_48, hrn_len, hsess_cap, hsess_ser, by omega, by omega⟩,
          emp_sepConj]
        sep_frame; exact Entails.rfl) fun r2 hcs2 => ?_
  rw [show rCall2.sp = rb0.sp - 7392#64 from rfl]
  dsimp only [storeSessionPollSpec]; rw [hsess_enc]; dsimp only; sym_open_inv as ⟨pa11, sa11, hpa11, hsa11⟩
  sep_rw [Entails.of_eq hd0.symm]
  refine reaches_apply_sub (sepImp_mp_swap (CliAddressRef m.Block remotePtr dqR rName rDev)
      (CliAddressOwn m.Block remotePtr dqR rName rDev)) (by sep_frame; exact Entails.rfl) ?_
  dsimp only [PollReadyUnitResultOwn]; simp only [↓reduceIte]; sym_open_inv as ⟨tail40, _, hl40⟩
  have h15f8_40 := b02_split_ptsTo_15f8 (rb0.sp - 7392#64) hl40
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sep_rw [Entails.of_eq h15f8_40]
  b02_rw_cs rCall2 hcs2; dsimp only [resultOkNeg2Word, ptsToU64]
  sym_steps to 0x94; b02_exit ctx 0x178c#64
  b02_drop_fut_x23 env, rb0, rem, hspF_al, env.hs.vt_store_session, b02Win178c, 0x178c, b02Win178c_ok, r1, 32, pa11, sa11, hl40,
    (refine reaches_forget_boxed32Ptr3 r1.x0 sessPtr remotePtr ((rb0.sp - 7392#64) + 0x118#64) 1#8 (by sep_frame; exact Entails.rfl) fun hne_fut => ?_), r14, 0x17d4#64, hcsD1, hcsF
  b02_forget [bupd_raw ((rb0.sp - 7392#64) + 0x5b0#64), bupd_raw ((rb0.sp - 7392#64) + 0x5b8#64)]
  b02_merge_uninit (rb0.sp - 7392#64) + 0x5b0#64, 24, [8, 8, 8]
  -- `+0x17d4..+0x1884` -> `+0x034c`: free `kpkClonePtr`, drop `SessionStructure`, free prev vec, epilogue.
  dsimp only [Bug02Params44a]; sym_open_inv as ⟨hkpk_ne, hkpk_bnd⟩
  b02_forget [bupd_pts kpkClonePtr hkpk_len]
  b02_enter b02Win17d4, 0x17d4, 0x0, env.hcode, env.hpl.no_veneers, b02Win17d4_ok
  sym_steps to 0x14
  b02_call b02Win17d4, 0x17d4, 0x14, env.hpl.no_veneers, (bug02_dealloc_ok env kpkClonePtr 1568 pa11 sa11)
  have hcsKpk := ‹CalleeSavedPreserved _ _›
  b02_forget [bupd_raw ((rb0.sp - 7392#64) + 0x5a9#64)]
  b02_merge_uninit (rb0.sp - 7392#64) + 0x44a#64, 0x17e, [6, 344, 1, 1, 6, 24]
  have hsh : ∀ k : BitVec 64, ((rb0.sp - 7392#64) - 0x10#64) + k = (rb0.sp - 7392#64) + (k - 0x10#64) :=
    fun k => by bv_omega
  refine reaches_forget_paramsStack_298 ((rb0.sp - 7392#64) - 0x10#64) kpkClonePtr ourIk ourIdSk baseKp
    bundle selfS (by simp only [hsh, BitVec.reduceSub]; sep_frame; exact Entails.rfl) ?_
  rw [hsh 0x298#64]; simp only [BitVec.reduceSub]
  dsimp only [SessionRecordRawOwn, OptSessionStructureOwn]; sym_open_inv as ⟨_⟩
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_apply_sub (sessionStructure_peek_cap (block := m.Block) ((rb0.sp - 7392#64) + 0x130#64) newSd)
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨ssCap, ssRest, hss63⟩; sym_steps to 0x20; sym_branch heq1
  · exact False.elim (ss_cap_ne_neg1 hss63 (beq_iff_eq.mp heq1))
  have hss_back : ptsToU64 ((rb0.sp - 7392#64) + 0x130#64) .full (BitVec.ofNat 64 ssCap) ∗ ssRest ∗
      (ptsToU64 ((rb0.sp - 7392#64) + 0x130#64) .full (BitVec.ofNat 64 ssCap) ∗ ssRest -∗
        SessionStructureOwn m.Block ((rb0.sp - 7392#64) + 0x130#64) .full newSd) ⊢
      SessionStructureOwn m.Block ((rb0.sp - 7392#64) + 0x130#64) .full newSd := by
    rw [← sepConj_assoc]; exact sepImp_mp_swap _ _
  refine reaches_apply_sub hss_back (by sep_frame; exact Entails.rfl) ?_
  sym_steps to 0x2c
  b02_acall b02Win17d4, 0x17d4, 0x2c, env.hpl.no_veneers,
    (env.hdropSs ((rb0.sp - 7392#64) + 0x130#64) newSd pa11 sa11)
  have hcsS := ‹CalleeSavedPreserved _ _›
  dsimp only [RustVecVecU8Own]; simp only [↓reduceIte, List.length_nil, Nat.mul_zero, Nat.sub_zero,
    LibsignalBinary.Proofs.Protocol.DefsLayout.RustVecU8SliceOwn, emp_sepConj, BitVec.add_zero]
  sym_open_inv as ⟨pCap, pBuf, _, _, hp63, _, hpNe, _, _⟩
  have hp16 : (ptsToU64 ((rb0.sp - 7392#64) + 0x120#64) .full pBuf ∗
      ptsToU64 ((rb0.sp - 7392#64) + 0x128#64) .full 0#64) =
      ptsTo ((rb0.sp - 7392#64) + 0x120#64) .full (leBytes64 pBuf ++ leBytes64 0#64) := by
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
      ptsToU64_pair_eq ((rb0.sp - 7392#64) + 0x120#64) pBuf 0#64
  simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_rw [Entails.of_eq hp16]
  sym_steps to 0x90; b02_exit ctx 0x1864#64
  have hsimd2 : SimdCsEq rb0 r2 :=
    simdCsEq_of_cs (simdCsEq_of_cs (simdCsEq_of_cs (simdCsEq_of_cs hsimd hcsM) hcsP) hcs1) hcs2
  have hsimdS : SimdCsEq rb0 _ :=
    simdCsEq_of_cs (simdCsEq_of_cs (simdCsEq_of_cs (simdCsEq_of_cs hsimd2 hcsD1) hcsF) hcsKpk) hcsS
  have hfin34c : ∀ (rE : MachineRegs) (c0 p0 l0 : BitVec 64),
      rE.sp = rb0.sp - 7392#64 → rE.x19 = sretPtr → rE.x26 = resultOkNeg2Word → SimdCsEq rb0 rE →
      Reaches onExit (pl.atomAddr bug02InitiateAtom.id + 0x34c#64)
        (ctx ∗ regsOwn rE ∗ StackBelow (rb0.sp - 7392#64) rem ∗ ptsToUninit sretPtr 48 ∗
          ptsToUninit (rb0.sp - 7392#64) 0x80 ∗
          Bug02InitiateLocals pl (rb0.sp - 7392#64) remotePtr localPtr sessPtr idPtr bundlePtr ∗
          ptsToU64 ((rb0.sp - 7392#64) + 0x118#64) .full c0 ∗
          ptsToU64 ((rb0.sp - 7392#64) + 0x120#64) .full p0 ∗
          ptsToU64 ((rb0.sp - 7392#64) + 0x128#64) .full l0 ∗
          ptsToUninit ((rb0.sp - 7392#64) + 0x130#64) 344 ∗
          ptsToUninit ((rb0.sp - 7392#64) + 0x288#64) 0x340 ∗
          Bug02WakerSlots pl (rb0.sp - 7392#64) ∗ ptsToUninit ((rb0.sp - 7392#64) + 0x5e0#64) 0x16a0 ∗
          SavedRegs96 ((rb0.sp - 7392#64) + 0x1c80#64) rb0 ∗
          CliAddressOwn m.Block remotePtr dqR rName rDev ∗
          DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full
            (dirUpsert chSess (addressTextBytes rName rDev) serBs) ∗ m.Heap pa11 sa11 ∗ Frame)
        (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp (rem + 7392) ∗ Out) :=
    fun rE c0 p0 l0 hspE h19E h26E hsimdE => by
      refine reaches_forget_vecHdr24 ((rb0.sp - 7392#64) + 0x118#64) c0 p0 l0
        (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      b02_merge_uninit (rb0.sp - 7392#64) + 0x118#64, 0x4b0, [24, 344, 0x340]
      refine Reaches.mono_pre (by sep_perm)
        (bug02_initiate_epilogue_34c (rb := rE) (remotePtr := remotePtr) (localPtr := localPtr)
          (sessPtr := sessPtr) (idPtr := idPtr) (bundlePtr := bundlePtr)
          (Frame := CliAddressOwn m.Block remotePtr dqR rName rDev ∗
            DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full
              (dirUpsert chSess (addressTextBytes rName rDev) serBs) ∗ m.Heap pa11 sa11 ∗ Frame)
          env.hcode env.hpl.no_veneers hsp0 hf_le hsret_al hsret_48 hspE h19E hsimdE ?_)
      rw [h26E]
      have hunit : ptsToU64 sretPtr .full resultOkNeg2Word ∗
          ptsTo (sretPtr + 8#64) .full (leBytes64 rE.x27 ++ leBytes64 rE.x25 ++ leBytes64 rE.x28 ++
            leBytes64 rE.x24 ++ leBytes64 rE.x21) ⊢
          PollReadyUnitResultOwn m.Block sretPtr true := by
        dsimp only [PollReadyUnitResultOwn]; simp only [↓reduceIte]
        refine Entails.trans ?_ (sepExists_intro _ (leBytes64 rE.x27 ++ leBytes64 rE.x25 ++
          leBytes64 rE.x28 ++ leBytes64 rE.x24 ++ leBytes64 rE.x21))
        rw [pure_eq_emp ⟨hsret_48, by simp⟩, emp_sepConj]; exact Entails.rfl
      exact Entails.trans (sepConj_mono_left _ hunit)
        (Entails.trans (by sep_perm) (hok_out pa11 sa11 (by omega) (by omega)))
  b02_enter b02Win1864, 0x1864, 0x0, env.hcode, env.hpl.no_veneers, b02Win1864_ok
  sym_steps to 0x4; sym_branch hc0
  · have hp0 : pCap = 0 := (ofNat64_eq_zero_iff (by omega)).mp (beq_iff_eq.mp hc0)
    subst hp0; simp only [↓reduceIte, emp_sepConj]; sym_steps; sym_bind_regs rE
    b02_exit ctx 0x34c#64; sep_rw [Entails.of_eq hp16.symm]
    exact Reaches.mono_pre (by dsimp only [Bug02InitiateLocals]; sep_perm)
      (hfin34c rE 0#64 pBuf 0#64 rfl rfl rfl (simdCsEq_upd hsimdS rfl))
  · have hp_ne : pCap ≠ 0 := fun h0 => by subst h0; simp at hc0
    simp only [hp_ne, ↓reduceIte]
    sym_steps to 0x18; sym_bind_regs rPreF
    rw [regs_eq_of_fields rPreF { rPreF with x1 := BitVec.ofNat 64 (24 * pCap) } (h1 := mul24_bv_eq pCap)]
    b02_call b02Win1864, 0x1864, 0x18, env.hpl.no_veneers, (bug02_dealloc_ok env pBuf (24 * pCap) pa11 sa11)
    have hcsFp := ‹CalleeSavedPreserved _ _›
    sym_steps; sym_bind_regs rE; b02_exit ctx 0x34c#64; sep_rw [Entails.of_eq hp16.symm]
    exact Reaches.mono_pre (by dsimp only [Bug02InitiateLocals]; sep_perm)
      (hfin34c rE (BitVec.ofNat 64 pCap) pBuf 0#64 rfl rfl rfl
        (simdCsEq_upd (simdCsEq_of_cs (simdCsEq_upd hsimdS rfl) hcsFp) rfl))


end Private

/-! ## 6. Top-Level `bug02_handshake_initiate_ok` Contract -/

private theorem bug02InitEval_isPanic_false (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps)
    (entries : FsPath → Option FsEntry) (rName : List (BitVec 8)) (rDev : BitVec 8)
    (lName : List (BitVec 8)) (lDev : BitVec 8) (chIdOwn chIdPeers chSess : DirChanges)
    (bundle : PreKeyBundleData) (tape : List (BitVec 8)) :
    (bug02InitEval pops sops entries rName rDev lName lDev chIdOwn chIdPeers chSess bundle tape).isPanic =
      false := by
  dsimp only [bug02InitEval]
  repeat' split
  all_goals rfl

private theorem mk_ok_out {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (hops : CliHrmModelOps) (abortEnv : SepProp) (rb0 : MachineRegs)
    (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr nextPtr : BitVec 64)
    (dqR dqL dqB dqFs dqTape dqSp : Dfrac) (entries : FsPath → Option FsEntry)
    (rName : List (BitVec 8)) (rDev : BitVec 8) (lName : List (BitVec 8)) (lDev : BitVec 8)
    (chIdOwn chIdPeers chSess : DirChanges) (bundle : PreKeyBundleData) (tape : List (BitVec 8))
    (physAvail slotsAvail pa' sa' : Nat)
    (chIdOwn' chIdPeers' chSess' : DirChanges) (np' : BitVec 64) (tp' : List (BitVec 8))
    (heval_ok : hops.initEval entries rName rDev lName lDev chIdOwn chIdPeers chSess bundle tape =
      .ok (chIdOwn', chIdPeers', chSess'))
    (hpa : physAvail - hops.initPhys ≤ pa') (hsa : slotsAvail - hops.initSlots ≤ sa') :
    PollReadyUnitResultOwn m.Block sretPtr true ∗ ptsToU32 rb0.sp dqSp 0#32 ∗
      CliAddressOwn m.Block remotePtr dqR rName rDev ∗ CliAddressOwn m.Block localPtr dqL lName lDev ∗
      DirOwn m.Block idPtr 1#64 0 .full chIdOwn' ∗
      DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers' ∗
      DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess' ∗
      PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗ CoinsState pl dqTape np' tp' ∗
      openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa' sa' ⊢
    (handshakeInitiateSpec m hops abortEnv sretPtr remotePtr localPtr sessPtr idPtr bundlePtr nextPtr
      dqR dqL dqB dqFs dqTape dqSp entries rName rDev lName lDev chIdOwn chIdPeers chSess
      bundle tape physAvail slotsAvail).post rb0 rb0 := by
  dsimp only [handshakeInitiateSpec]; rw [heval_ok]; dsimp only
  refine Entails.trans ?_ (sepExists_intro _ pa'); refine Entails.trans ?_ (sepExists_intro _ sa')
  refine Entails.trans ?_ (sepExists_intro _ np'); refine Entails.trans ?_ (sepExists_intro _ tp')
  rw [pure_eq_emp ⟨hpa, hsa⟩, emp_sepConj]; exact Entails.rfl

private theorem reaches_pull_pre_pure {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C : SepProp} {P : Prop} {Rest : SepProp} {post : BitVec 64 → SepProp}
    (hk : P → Reaches onExit pc (A ∗ B ∗ C ∗ Rest) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ (⌜P⌝ ∗ Rest)) post :=
  Reaches.mono_pre (by sep_perm) (Reaches.pure_left hk)

/-- End-to-end AAPCS64 contract for `Bug02`'s mutated `libsignal_cli_handshake::initiate`
(`bug02InitiateAtom`) satisfying `handshakeInitiateSpec` at `bug02InitDom` / `bug02InitEval`,
with zero `set_unacknowledged_*` callees and zero `CliHrmLoadedCtx` dependency. -/
theorem bug02_handshake_initiate_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {abortPre : SepProp}
    (m : MallocngIface onExit pl)
    (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) (hops : CliHrmModelOps) (abortEnv : SepProp)
    (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr nextPtr : BitVec 64)
    (dqR dqL dqB dqFs dqTape dqSp : Dfrac) (entries : FsPath → Option FsEntry)
    (rName : List (BitVec 8)) (rDev : BitVec 8) (lName : List (BitVec 8)) (lDev : BitVec 8)
    (chIdOwn chIdPeers chSess : DirChanges) (bundle : PreKeyBundleData) (tape : List (BitVec 8))
    (physAvail slotsAvail : Nat)
    (env : Bug02InitiateEnv onExit pl ctx m CryptoVerification.SignalSession.realCrypto.F
      CryptoVerification.SignalSession.realPqxdhPrims.K pops sops abortPre)
    (hprom_nil : pops.promotePrev [] none = [])
    (hdom : hops.initDom = bug02InitDom pops sops := by rfl)
    (heval : hops.initEval = bug02InitEval pops sops := by rfl)
    (hphys : handshakeInitPhys pops sops ≤ hops.initPhys := by omega)
    (hslots : handshakeInitSlots pops sops ≤ hops.initSlots := by omega)
    (hstack : handshakeInitStack m.mallocStackNeed m.freeStackNeed pops sops ≤ hops.hrmStack := by omega) :
    AbiCallOk onExit (pl.atomAddr bug02InitiateAtom.id) ctx
      (handshakeInitiateSpec m hops abortEnv sretPtr remotePtr localPtr sessPtr idPtr bundlePtr nextPtr
        dqR dqL dqB dqFs dqTape dqSp entries rName rDev lName lDev chIdOwn chIdPeers chSess
        bundle tape physAvail slotsAvail) := by
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  have hstack_cap : 12000 + m.mallocStackNeed + m.freeStackNeed + pops.callStack + sops.pollStack ≤ hops.hrmStack := by
    simpa only [handshakeInitStack] using hstack
  let rem : Nat := hops.hrmStack - 7392
  have hcap_eq : hops.hrmStack = rem + 7392 := by dsimp only [rem]; omega
  let Out : SepProp :=
    (handshakeInitiateSpec m hops abortEnv sretPtr remotePtr localPtr sessPtr idPtr bundlePtr nextPtr
      dqR dqL dqB dqFs dqTape dqSp entries rName rDev lName lDev chIdOwn chIdPeers chSess
      bundle tape physAvail slotsAvail).post rb0 rb0
  change Reaches onExit (pl.atomAddr bug02InitiateAtom.id)
    (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp hops.hrmStack ∗
      (handshakeInitiateSpec m hops abortEnv sretPtr remotePtr localPtr sessPtr idPtr bundlePtr nextPtr
        dqR dqL dqB dqFs dqTape dqSp entries rName rDev lName lDev chIdOwn chIdPeers chSess
        bundle tape physAvail slotsAvail).pre rb0)
    (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
      regsOwn rb' ∗ StackBelow rb0.sp hops.hrmStack ∗ Out)
  rw [hcap_eq]; dsimp only [handshakeInitiateSpec]
  have hno_panic : (hops.initEval entries rName rDev lName lDev chIdOwn chIdPeers chSess bundle tape).isPanic = false := by
    rw [heval]; exact bug02InitEval_isPanic_false pops sops entries rName rDev lName lDev chIdOwn chIdPeers chSess bundle tape
  rw [hno_panic]; simp only [Bool.false_eq_true, ↓reduceIte, sepConj_emp]
  refine reaches_pull_pre_pure fun hpure => ?_
  rcases hpure with ⟨hx8, hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7,
    _, hsret_al, hsret_48, _, _, _, _, _, _, _, _, hid_80, _, _,
    hdom_in, hpa_in, hsa_in⟩
  rw [hdom] at hdom_in
  rcases hdom_in with ⟨hrn_len, _, hspk_sig, hkpk_sig, hkpk_len, _, hopk_none,
    hv_idkp, hv_reg, hv_peers, hv_sess, hpeers_cap, hsess_cap, hpeer, hsess_empty, hls_none,
    hspk, hkpk, hterm, ourIk, ourIdSk, localRegId, sendRk, sendCk, pqState, serBs,
    hidkp, hreg, hsame_false, hdh1, hdh2, hdh3, hcc_ok, hspqr_ok, hsess_ser, hsess_enc⟩
  have hpa_tot : handshakeInitPhys pops sops ≤ physAvail := Nat.le_trans hphys hpa_in
  have hsa_tot : handshakeInitSlots pops sops ≤ slotsAvail := Nat.le_trans hslots hsa_in
  have hsdb : ∀ bs,
      LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.dirGetOpt entries
        LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.sessionsDirBytes chSess (addressTextBytes rName rDev) = some bs →
      bs ≠ [] → sops.sessDeserBounded bs := fun bs hbs hne => absurd (hsess_empty bs hbs) hne
  -- Stages 1–2 (`+0x0000..+0x0b64`)
  refine reaches_mono_pre'
    (bug02_initiate_to_b64 (dqR := dqR) (dqL := dqL) (dqB := dqB) (dqFs := dqFs) (dqTape := dqTape) (dqSp := dqSp)
      (rName := rName) (lName := lName) (rDev := rDev) (lDev := lDev)
      (Out := Out) (rb0 := rb0) (rem := rem) (pa0 := physAvail) (sa0 := slotsAvail)
      sretPtr remotePtr localPtr sessPtr idPtr bundlePtr nextPtr bundle tape ourIk ourIdSk
      env hsp0 (by dsimp only [rem]; omega) hx8 hx0 hx1 hx2 hx3 hx4 hx5 hx6 hx7 hid_80 hrn_len
      hspk_sig hkpk_sig hkpk_len hopk_none hv_idkp hv_peers hv_sess hsdb hpeer hspk hkpk hls_none
      hidkp hdh1 hdh2 hdh3
      (Nat.le_trans (by unfold handshakeInitPhys; omega) hpa_tot)
      (Nat.le_trans (by unfold handshakeInitSlots; omega) hsa_tot)
      fun kpkClonePtr secBuf pa3 sa3 r7 hf_le hsec_ne hsec_bnd hcpa3 hcsa3
          hsp7 hx19_7 hx20_7 hx21_7 hx22_7 hx23_7 hx29_7 hsimd7 => ?_)
    (by sep_perm)
  let baseKp := initKeyPairFromRaw32 (coinsDraw tape 32).1 (coinsDraw_fst_length tape 32)
  let selfS := isSameAccountBool ourIk lName bundle.identityKey rName
  let dh1 := (x25519Ref ourIdSk.bytes bundle.signedPreKeyPublic.bytes).toList
  let dh2 := (x25519Ref baseKp.privateKey.bytes bundle.identityKey.publicKey.bytes).toList
  let dh3 := (x25519Ref baseKp.privateKey.bytes bundle.signedPreKeyPublic.bytes).toList
  let np1 := nextPtr + BitVec.ofNat 64 (min tape.length 32); let tape1 := tape.drop 32
  have hsec_len : (List.replicate 32 0xff#8 ++ dh1 ++ dh2 ++ dh3).length = 128 := by simp [dh1, dh2, dh3]
  -- Stage 3 (`+0x0b64..+0x12e4`)
  refine reaches_mono_pre'
    (bug02_initiate_b64_to_12e4 (dqTape := dqTape)
      (Keep := ptsToUninit sretPtr 48 ∗
        SessionRecordRawOwn m.Block ((rb0.sp - 7392#64) + 0x118#64) .full [] none ∗
        SavedRegs96 ((rb0.sp - 7392#64) + 0x1c80#64) rb0 ∗ ptsToU32 rb0.sp dqSp 0#32 ∗
        CliAddressOwn m.Block remotePtr dqR rName rDev ∗ CliAddressOwn m.Block localPtr dqL lName lDev ∗
        DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗
        DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
        DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
        PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗ openatCap ∗ fsEntries dqFs entries)
      (rb0 := rb0) (r7 := r7) (rem := rem) (pa3 := pa3) (sa3 := sa3)
      sretPtr remotePtr localPtr sessPtr idPtr bundlePtr kpkClonePtr secBuf np1
      ourIk ourIdSk baseKp bundle selfS tape1 dh1 dh2 dh3 sendRk pqState sendCk
      env hsp0 hf_le (by dsimp only [rem]; omega) hkpk_len hterm hsec_len hsec_ne hsec_bnd
      (by dsimp only [dh1, dh2, dh3, tape1, baseKp]; exact hcc_ok)
      (by dsimp only [selfS, dh1, dh2, dh3, tape1, baseKp]; rw [hsame_false]; exact hspqr_ok)
      (le_sub_of_le rfl (Nat.le_trans (by unfold handshakeInitPhys; omega) hpa_tot) hcpa3)
      (le_sub_of_le rfl (Nat.le_trans (by unfold handshakeInitSlots; omega) hsa_tot) hcsa3)
      hsp7 hx19_7 hx20_7 hx21_7 hx22_7 hx23_7 hx29_7 hsimd7
      fun ctPtr ctLen pa6 sa6 r9 _ hsrk32 hpa6 hsa6 hsp9 hx19_9 hx20_9 hx21_9 hx24_9 hx29_9 hsimd9 => ?_)
    (by sep_perm)
  have hcpa6 := sub_step rfl hcpa3 hpa6; have hcsa6 := sub_step rfl hcsa3 hsa6
  have hpa6_lo : 397440 + 4 * pops.callPhys + 2 * sops.pollPhys + sops.sessPollPhys ≤ pa6 :=
    le_sub_of_le rfl (Nat.le_trans (by unfold handshakeInitPhys; omega) hpa_tot) hcpa6
  have hsa6_lo : 96 + 4 * pops.callSlots + 2 * sops.pollSlots + sops.sessPollSlots ≤ sa6 :=
    le_sub_of_le rfl (Nat.le_trans (by unfold handshakeInitSlots; omega) hsa_tot) hcsa6
  let kemRes := pops.kyberEncaps bundle.kyberPreKeyPublicRaw (initKemCoins tape1)
  let dkRes := pops.deriveKeys (initBuildSecrets dh1 dh2 dh3 none kemRes.2)
  let sendKp := initKeyPairFromRaw32 (coinsDraw (tape1.drop 128) 32).1 (coinsDraw_fst_length (tape1.drop 128) 32)
  let np2 := np1 + BitVec.ofNat 64 (min tape1.length 128); let tape2 := tape1.drop 128
  let np3 := np2 + BitVec.ofNat 64 (min tape2.length 32); let tape3 := tape2.drop 32
  -- Stage 4 (`+0x12e4..+0x1884` -> `+0x034c`)
  refine reaches_apply_sub (params758_build_keys_lens m (rb0.sp - 7392#64) kpkClonePtr ourIk ourIdSk baseKp bundle selfS)
    (by sep_frame; exact Entails.rfl) ?_
  refine Reaches.mono_pre (by dsimp only [kemRes, dkRes, sendKp, np2, tape2, np3, tape3]; sep_perm)
    (bug02_build_state_12e4_to_1360 (rb0 := rb0) (r9 := r9) (rem := rem) (pa6 := pa6) (sa6 := sa6)
      sretPtr ctPtr ctLen kemRes.1 sendRk pqState ourIk baseKp.publicKey sendKp bundle dkRes.2.1 sendCk
      env hsp0 hf_le (by dsimp only [rem]; omega) hsrk32 (by omega) (by omega)
      hsp9 hx19_9 hx20_9 hx21_9 hx24_9 hx29_9 hsimd9
      fun pa7 sa7 r10 hpa7 hsa7 hsp10 h19_10 h22_10 h29_10 hsimd10 => ?_)
  refine reaches_apply_sub (sepImp_mp_swap
      (IdentityKeyAt ((rb0.sp - 7392#64) + 0x338#64) .full ourIk ∗
        PublicKeyAt ((rb0.sp - 7392#64) + 0x378#64) .full baseKp.publicKey ∗
        IdentityKeyAt ((rb0.sp - 7392#64) + 0x3b8#64) .full bundle.identityKey ∗
        PublicKeyAt ((rb0.sp - 7392#64) + 0x3f8#64) .full bundle.signedPreKeyPublic)
      (Bug02Params758 m (rb0.sp - 7392#64) kpkClonePtr ourIk ourIdSk baseKp bundle selfS))
    (by sep_frame; exact Entails.rfl) ?_
  sep_rw [Entails.of_eq (bug02Params758_to_44a m (rb0.sp - 7392#64) kpkClonePtr ourIk ourIdSk baseKp bundle selfS)]
  refine Reaches.mono_pre (by sep_perm)
    (bug02_reloc_1360_to_1474 (rb0 := rb0) (r10 := r10) (rem := rem) sretPtr
      (bug02Sd3 ourIk bundle baseKp.publicKey sendKp sendRk dkRes.2.1 sendCk pqState kemRes.1)
      env hsp0 hf_le (Nat.zero_le rem) hsp10 h19_10 h22_10 h29_10 hsimd10
      fun rM hspM h19M h20M h29M hsimdM => ?_)
  refine reaches_mono_pre'
    (bug02_get_local_reg_1474_to_15f8 (dqIdOwn := .full) (dqFs := dqFs)
      (Keep := SessionStructureOwn m.Block ((rb0.sp - 7392#64) + 0x450#64) .full
          (bug02Sd3 ourIk bundle baseKp.publicKey sendKp sendRk dkRes.2.1 sendCk pqState kemRes.1) ∗
        ptsToUninit ((rb0.sp - 7392#64) + 0x5a8#64) 1 ∗ ptsToU8 ((rb0.sp - 7392#64) + 0x5a9#64) .full 1#8 ∗
        ptsToUninit ((rb0.sp - 7392#64) + 0x5aa#64) 6 ∗
        Bug02Params44a m (rb0.sp - 7392#64) kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗
        ptsToUninit (rb0.sp - 7392#64) 0x80 ∗ ptsToUninit sretPtr 48 ∗
        SessionRecordRawOwn m.Block ((rb0.sp - 7392#64) + 0x118#64) .full [] none ∗
        SavedRegs96 ((rb0.sp - 7392#64) + 0x1c80#64) rb0 ∗
        CliAddressOwn m.Block remotePtr dqR rName rDev ∗
        DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
        DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
        PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗ ptsToU32 rb0.sp dqSp 0#32 ∗
        CliAddressOwn m.Block localPtr dqL lName lDev ∗ CoinsState pl dqTape np3 tape3)
      (rb0 := rb0) (rM := rM) (rem := rem) (pa7 := pa7) (sa7 := sa7)
      sretPtr remotePtr localPtr sessPtr idPtr bundlePtr localRegId
      env hsp0 hf_le (by dsimp only [rem]; omega) hv_reg hreg (by omega) (by omega) hspM h19M h20M h29M hsimdM
      fun pa8 sa8 r12 hpa8 hsa8 hsp12 h19_12 h20_12 h27_12 h29_12 hsimd12 => ?_) (by sep_perm)
  refine reaches_mono_pre'
    (bug02_save_id_15f8_to_16f8 (dqR := dqR) (dqB := dqB) (dqFs := dqFs) (rDev := rDev)
      (Keep := ptsToUninit ((rb0.sp - 7392#64) + 0x5a8#64) 1 ∗ ptsToUninit ((rb0.sp - 7392#64) + 0x5aa#64) 6 ∗
        Bug02Params44a m (rb0.sp - 7392#64) kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗
        ptsToUninit (rb0.sp - 7392#64) 0x80 ∗ ptsToUninit sretPtr 48 ∗
        SessionRecordRawOwn m.Block ((rb0.sp - 7392#64) + 0x118#64) .full [] none ∗
        SavedRegs96 ((rb0.sp - 7392#64) + 0x1c80#64) rb0 ∗ DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗
        DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗ ptsToU32 rb0.sp dqSp 0#32 ∗
        CliAddressOwn m.Block localPtr dqL lName lDev ∗ CoinsState pl dqTape np3 tape3)
      (rb0 := rb0) (r12 := r12) (rem := rem) (pa8 := pa8) (sa8 := sa8)
      sretPtr remotePtr localPtr sessPtr idPtr bundlePtr kemRes.1 sendRk pqState ourIk baseKp.publicKey
      sendKp bundle dkRes.2.1 sendCk localRegId env hsp0 hf_le (by dsimp only [rem]; omega) hid_80 hrn_len hpeers_cap
      hv_peers hpeer (by omega) (by omega) hsp12 h19_12 h20_12 h27_12 h29_12 hsimd12
      fun pa9 sa9 r13 hpa9 hsa9 hsp13 h19_13 h20_13 h29_13 hsimd13 => ?_) (by sep_perm)
  refine Reaches.mono_pre (by sep_perm)
    (bug02_promote_store_16f8_to_ret (dqR := dqR) (rDev := rDev)
      (rb0 := rb0) (r13 := r13) (rem := rem) (pa9 := pa9) (sa9 := sa9)
      (Frame := DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗
        DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full
          (dirUpsert chIdPeers rName bundle.identityKey.publicKey.serialize) ∗
        PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗ openatCap ∗ fsEntries dqFs entries ∗
        ptsToU32 rb0.sp dqSp 0#32 ∗ CliAddressOwn m.Block localPtr dqL lName lDev ∗ CoinsState pl dqTape np3 tape3)
      sretPtr remotePtr localPtr sessPtr idPtr bundlePtr kpkClonePtr ourIk ourIdSk baseKp bundle selfS
      (bug02BuildSessionState ourIk bundle baseKp.publicKey sendKp sendRk dkRes.2.1 sendCk pqState kemRes.1 localRegId)
      serBs env hsp0 hf_le (by dsimp only [rem]; omega) hsret_al hsret_48 hkpk_len hrn_len hsess_cap hprom_nil
      hsess_ser hsess_enc (by omega) (by omega) hsp13 h19_13 h20_13 h29_13 hsimd13
      fun pa' sa' hpa' hsa' => ?_)
  have hev_ok : hops.initEval entries rName rDev lName lDev chIdOwn chIdPeers chSess bundle tape =
      .ok (chIdOwn, dirUpsert chIdPeers rName bundle.identityKey.publicKey.serialize,
        dirUpsert chSess (addressTextBytes rName rDev) serBs) := by
    rw [heval]; unfold bug02InitEval
    rw [hidkp]; dsimp only; rw [hcc_ok]; dsimp only; rw [hsame_false, hspqr_ok]; dsimp only
    rw [hreg]; dsimp only; rw [hsess_enc]
  have hpa_fin : pa6 - (397440 + 4 * pops.callPhys + 2 * sops.pollPhys + sops.sessPollPhys) ≤ pa' :=
    sub_step (by omega) (sub_step rfl (sub_step rfl hpa7 hpa8) hpa9) hpa'
  have hsa_fin : sa6 - (96 + 4 * pops.callSlots + 2 * sops.pollSlots + sops.sessPollSlots) ≤ sa' :=
    sub_step (by omega) (sub_step rfl (sub_step rfl hsa7 hsa8) hsa9) hsa'
  exact Entails.trans (by sep_perm)
    (mk_ok_out m hops abortEnv rb0 sretPtr remotePtr localPtr sessPtr idPtr bundlePtr nextPtr
      dqR dqL dqB dqFs dqTape dqSp entries rName rDev lName lDev chIdOwn chIdPeers chSess
      bundle tape physAvail slotsAvail pa' sa' chIdOwn
      (dirUpsert chIdPeers rName bundle.identityKey.publicKey.serialize)
      (dirUpsert chSess (addressTextBytes rName rDev) serBs) np3 tape3 hev_ok
      (sub_mono_l (Nat.le_trans (by unfold handshakeInitPhys; omega) hphys) (sub_step rfl hcpa6 hpa_fin))
      (sub_mono_l (Nat.le_trans (by unfold handshakeInitSlots; omega) hslots) (sub_step rfl hcsa6 hsa_fin)))

end BugInjection.Proofs.Computational.Bug02.Initiate4
