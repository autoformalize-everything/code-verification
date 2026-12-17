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
public import LibsignalBinary.Proofs.Common.AtomSepHoareBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionClone0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.TripleRatchet1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeClone0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetTryDecrypt0 -- proof-setup: allow-public-import
public import BugInjection.Proofs.Computational.SynRatchet.RatchetProtoHelpers -- proof-setup: allow-public-import
public import BugInjection.Proofs.Computational.SynRatchet.WhisperRefute -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.CryptoHkdf1
import LibsignalBinary.Proofs.Protocol.RatchetKeys1a
import LibsignalBinary.Proofs.Protocol.RatchetKeys1
import LibsignalBinary.Proofs.Protocol.TripleRatchet10a
import LibsignalBinary.Proofs.Protocol.PoolAllocRatchet
import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0
import LibsignalBinary.Proofs.Cli.RatchetDefs
import LibsignalBinary.Proofs.Cli.RatchetEncrypt3
import LibsignalBinary.Proofs.Cli.LinkBudgets

/-!
# Shared Pure, Layout, & Stage Helpers for Mutated `try_decrypt_with_state<Coins>` (`SynRatchet.TryDecryptCommon`)

Provides image-free byte-copy/word-split/packing lemmas, `TryDecryptIn`/`TryDecryptPost`/
`TryDecryptExt`/`CalleeSavedStackAt` stage abstractions, pure evaluator unpacking for
`evalTryDecryptBug03` / `evalTryDecryptBug11`, and abstract heap/stack budget bundles shared by
`Bug03TryDecrypt` and `Bug11TryDecrypt`.
-/

set_option autoImplicit false

public section

namespace BugInjection.Proofs.Computational.SynRatchet.TryDecryptCommon

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  CalleeSavedPreserved Dfrac Entails MachineRegs Reaches SepProp StackBelow emp emp_sepConj
  extract_pers ptsTo ptsToU8 ptsToU16 ptsToU32 ptsToU64 ptsToU128 ptsToUninit ptsToUninit_add
  ptsToUninit_va_bound ptsToUninit_zero ptsTo_append ptsTo_nil ptsTo_va_bound
  pure_sepConj_elim_left pure_sepConj_intro_left regsOwn sepConj_assoc sepConj_elim_right
  sepConj_emp sepConj_mono_left sepConj_mono_right sepExists_elim sepExists_intro sepExists_mono
  sepImp_intro sepImp_mp stackBelow_free_uninit
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open CryptoGames.AES256 (aes256Dec)
open CryptoGames.CBC (blockToBytesLE bytesToBlock)
open CryptoGames.HKDF (Salt bytesToKey32)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.LibsignalSession (
  ChainKey IdentityKey KeyPair MessageKeyGenerator MessageKeys MessageType PrivateKey
  PublicKey RatchetState ReceiverChain SenderChain ShaCompress SignalMessage
  SignalProtocolError TripleRatchet aesCbcDecrypt
)
open CryptoGames.RFC7748 (x25519Pubkey)
open CryptoGames.Ratchet (clampScalar)
open CryptoVerification.LibsignalAesCbc (bytesToKey)
open CryptoVerification.LibsignalSpqrV1 (
  Recv recv recvKeyToSalt? spqrDeps spqrHkdfWith
)
open CryptoVerification.LibsignalTripleRatchetRepr (serviceIdParse uuidTryParse)
open CryptoVerification.SignalSession (realCrypto realPqxdhPrims)
open CryptoVerification.SessionModel.AdvanceAndFrame (step1)
open LibsignalBinary.Proofs.Common.AtomSepHoareBase (
  UninitSegments listNatSum ptsToUninit_eq_segments
)
open LibsignalBinary.Proofs.Crypto.Aes.CbcDefs (AesCbcDecResultOwn)
open LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures (AesHwStorageInv)
open LibsignalBinary.Proofs.Spqr.Gf16Accel (SpqrOnceStorageInv)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  ChainKeyAt IdentityKeyAt KeyPairAt OptBoxSliceOwn OptProtoChainKeyOwn OptSenderChainAt
  OptVecU8Own PrivateKeyAt ProtoChainData ProtoChainKeyData ProtoChainOwn ProtoChainSliceOwn
  ProtoMessageKeyData ProtoSessionData ProtocolAddressOwn PublicKeyAt RatchetStateOwn
  ResultNeg2AnyErrOwn RustBoxSliceOwn RustVecU8Own SessionStructureOwn SignalMessageOwn
  TripleRatchetOwn TripleRatchetResultOwn VecProtoChainOwn VecProtoMessageKeyOwn
  messageTypeByte resultOkNeg2Word vecNoneNicheWord
)
open LibsignalBinary.Proofs.Protocol.DoubleRatchet1a (ConsumeMessageKeyResultOwn)
open LibsignalBinary.Proofs.Protocol.RatchetKeys1a (
  hkdfExpand_length_64 keyToBytes32_bytesToKey32_of_len32
)
open LibsignalBinary.Proofs.Protocol.RatchetKeys1 (createChainEval)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (
  SimdCsEq reaches_forget_ptsTo reaches_mat_uninit reaches_merge_uninit
)
open LibsignalBinary.Proofs.Protocol.TripleRatchet1 (
  trApplyPhysNeed trApplySlotsNeed trApplyStackNeed
)
open LibsignalBinary.Proofs.Protocol.PoolAllocRatchet (
  CONSUME_MK_POOL_PHYS CONSUME_MK_POOL_SLOTS
)
open LibsignalBinary.Proofs.Cli.Coins (CoinsState coinsFillSpec)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (CliHwStorageInv PollReadyVecResultOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (
  BoxSliceRegsOwn CreateChainResultOwn FindRecvChainKeyResultOwn LocalIkResultOwn
  MessageKeyGenVal MessageKeyGenValOwn RemoteIkResultOwn SpqrRecvResultOwn decodeIdentityKey
  serializeProtocolAddresses
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 (isSameAccountBool)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol3 (applyTrProto evalMkgGenerateKeys)
open LibsignalBinary.Proofs.Cli.HandshakeClone0 (
  RelocAt ofNat64_toNat pure_eq_emp reloc_optChainKey reloc_pair reloc_ptsTo reloc_vecChain
  reloc_vecU8
)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0 (
  hs_x25519Pubkey_len reloc_optSenderChain reloc_publicKey serializeProtocolAddresses_isSome
)
open LibsignalBinary.Proofs.Cli.RatchetDefs (
  evalDhRatchetStep evalTryDecryptWithState ratchetIsSelfSend
)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt3 (reaches_apply_sub)
open LibsignalBinary.Proofs.Cli.RatchetTryDecrypt0 (
  applyTrProto_trSessionAfter_eq tryDecryptPhysCost tryDecryptSlotsCost tryDecryptStackNeed
)
open BugInjection.Proofs.Computational.SynRatchet.RatchetProtoHelpers (
  RatchetStateOwnProto RecvChainsMatchKeys TripleRatchetOwnProto
)
open BugInjection.Proofs.Computational.SynRatchet.WhisperRefute (
  evalDhRatchetStepBug11 evalTryDecryptBug03 evalTryDecryptBug11
  setNthRecvChainPriv synProtocolOps synSpqrRecvGreater synTryHappyDom
)

/-! ## 0. Shared Scoped Simp Attributes & Segment Tactics -/

@[scoped simp] theorem coinsFillSpec_frameX16 (pl : LinkPlacement) (dq : Dfrac)
    (dst next : BitVec 64) (old tape : List (BitVec 8)) :
    (coinsFillSpec pl dq dst next old tape).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[scoped simp] theorem coinsFillSpec_frameX30 (pl : LinkPlacement) (dq : Dfrac)
    (dst next : BitVec 64) (old tape : List (BitVec 8)) :
    (coinsFillSpec pl dq dst next old tape).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

attribute [scoped simp]
  VerifiedLibraries.RustStd.rustNoAllocShimSpec_frameX16
  VerifiedLibraries.RustStd.rustNoAllocShimSpec_frameX30
  VerifiedLibraries.RustStd.rdlAllocSpec_frameX16
  VerifiedLibraries.RustStd.rdlAllocSpec_frameX30
  VerifiedLibraries.MuslRust.memcpyUninitSpec_frameX16
  VerifiedLibraries.MuslRust.memcpyUninitSpec_frameX30
  LibsignalBinary.Proofs.Crypto.Aes.CbcDefs.aes256CbcDecryptSpec_frameX16
  LibsignalBinary.Proofs.Crypto.Aes.CbcDefs.aes256CbcDecryptSpec_frameX30
  LibsignalBinary.Proofs.Protocol.CoreCurve.privateKeySerializeSpec_frameX16
  LibsignalBinary.Proofs.Protocol.CoreCurve.privateKeySerializeSpec_frameX30
  LibsignalBinary.Proofs.Cli.ExtDepsProtocol1.identityKeyIsSameAccountSpec_frameX16
  LibsignalBinary.Proofs.Cli.ExtDepsProtocol1.identityKeyIsSameAccountSpec_frameX30
  LibsignalBinary.Proofs.Cli.ExtDepsProtocol1.privateKeyDerivePubBytesSpec_frameX16
  LibsignalBinary.Proofs.Cli.ExtDepsProtocol1.privateKeyDerivePubBytesSpec_frameX30
  LibsignalBinary.Proofs.Cli.ExtDepsProtocol1.publicKeySerializeSpec_frameX16
  LibsignalBinary.Proofs.Cli.ExtDepsProtocol1.publicKeySerializeSpec_frameX30
  LibsignalBinary.Proofs.Cli.ExtDepsProtocol1.signalMessageVerifyMacSpec_frameX16
  LibsignalBinary.Proofs.Cli.ExtDepsProtocol1.signalMessageVerifyMacSpec_frameX30
  LibsignalBinary.Proofs.Cli.ExtDepsProtocol2.clearUnackPreKeyMsgSpec_frameX16
  LibsignalBinary.Proofs.Cli.ExtDepsProtocol2.clearUnackPreKeyMsgSpec_frameX30
  LibsignalBinary.Proofs.Cli.ExtDepsProtocol2.sessionStateLocalIkSpec_frameX16
  LibsignalBinary.Proofs.Cli.ExtDepsProtocol2.sessionStateLocalIkSpec_frameX30
  LibsignalBinary.Proofs.Cli.ExtDepsProtocol2.sessionStateRemoteIkSpec_frameX16
  LibsignalBinary.Proofs.Cli.ExtDepsProtocol2.sessionStateRemoteIkSpec_frameX30
  LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.chainKeyToPbSpec_frameX16
  LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.chainKeyToPbSpec_frameX30
  LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.mkgGenerateKeysSpec_frameX16
  LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.mkgGenerateKeysSpec_frameX30
  LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.ratchetFindRecvChainKeySpec_frameX16
  LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.ratchetFindRecvChainKeySpec_frameX30
  LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.rawVecGrowOneSpec_frameX16
  LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.rawVecGrowOneSpec_frameX30
  LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.rootKeyCreateChainSpec_frameX16
  LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.rootKeyCreateChainSpec_frameX30
  LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.spqrRecvSpec_frameX16
  LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.spqrRecvSpec_frameX30
  LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.trApplyToSessionStateSpec_frameX16
  LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.trApplyToSessionStateSpec_frameX30
  LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.trFromSessionStateSpec_frameX16
  LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.trFromSessionStateSpec_frameX30
  LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.x25519Drop32CallSpec_frameX16
  LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.x25519Drop32CallSpec_frameX30
  BugInjection.Proofs.Computational.SynRatchet.RatchetProtoHelpers.consumeMkZeroJumpProtoSpec_frameX16
  BugInjection.Proofs.Computational.SynRatchet.RatchetProtoHelpers.consumeMkZeroJumpProtoSpec_frameX30
  BugInjection.Proofs.Computational.SynRatchet.RatchetProtoHelpers.trApplyToSessionStateProtoSpec_frameX16
  BugInjection.Proofs.Computational.SynRatchet.RatchetProtoHelpers.trApplyToSessionStateProtoSpec_frameX30

theorem reaches_apply_eq {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P A B R : SepProp} {post : BitVec 64 → SepProp}
    (heq : A = B) (hperm : P ⊢ A ∗ R) (hk : Reaches onExit pc (B ∗ R) post) :
    Reaches onExit pc P post :=
  Reaches.mono_pre (Entails.trans hperm (sepConj_mono_left R (Entails.of_eq heq))) hk

scoped macro "split_seg" base:term:max ns:term:max : tactic =>
  `(tactic| (have hseg := ptsToUninit_eq_segments (base := $base) $ns (by decide)
             dsimp only [UninitSegments, listNatSum] at hseg
             simp only [Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd] at hseg
             rw [hseg]))

scoped macro "merge_seg" base:term:max ns:term:max : tactic =>
  `(tactic| (have hseg := ptsToUninit_eq_segments (base := $base) $ns (by decide)
             dsimp only [UninitSegments, listNatSum] at hseg
             simp only [Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd] at hseg
             refine reaches_apply_eq hseg.symm (by sep_frame; exact Entails.rfl) ?_))

scoped macro "forget_u" p:term:max n:term:max : tactic =>
  `(tactic| refine reaches_forget_ptsTo $p $n
      (by (try dsimp only [ptsToU8, ptsToU16, ptsToU32, ptsToU64, ptsToU128]); sep_frame; exact Entails.rfl)
      (by simp [leBytes16, leBytes32, leBytes64, leBytes128, keyToBytes32, blockToBytesLE]) ?_)

/-! ## 1. Pure BitVec, Slice, & Byte-Copy Helpers -/

theorem bv64_add_bound {p : BitVec 64} {off n cap : Nat}
    (hp : p.toNat + cap ≤ 2 ^ 64) (hcap : cap < 2 ^ 64) (h : off + n ≤ cap) :
    (p + BitVec.ofNat 64 off).toNat + n ≤ 2 ^ 64 := by
  by_cases hn : n = 0
  · subst hn; simp only [Nat.add_zero]; exact Nat.le_of_lt (p + BitVec.ofNat 64 off).isLt
  · rw [BitVec.toNat_add, ofNat64_toNat (by omega), Nat.mod_eq_of_lt (by omega)]; omega

private theorem bv64_add_mod_dvd {p : BitVec 64} {off cap k : Nat} (hk : k ∣ 8)
    (hp8 : p.toNat % 8 = 0) (hp : p.toNat + cap ≤ 2 ^ 64) (_hcap : cap < 2 ^ 64)
    (hoff : off < cap) (hdvd : off % k = 0) :
    (p + BitVec.ofNat 64 off).toNat % k = 0 := by
  rcases hk with ⟨m, hm⟩
  rw [BitVec.toNat_add, ofNat64_toNat (by omega),
      Nat.mod_eq_of_lt (show p.toNat + off < 2 ^ 64 by omega)]
  have : p.toNat % k = 0 := Nat.dvd_iff_mod_eq_zero.mp (Nat.dvd_trans ⟨m, hm⟩ (Nat.dvd_iff_mod_eq_zero.mpr hp8))
  rw [Nat.add_mod, this, hdvd]; simp

private theorem bv64_add_nz {p : BitVec 64} {off cap : Nat}
    (hp : p.toNat + cap ≤ 2 ^ 64) (_hcap : cap < 2 ^ 64) (hpos : 0 < off) (hoff : off < cap) :
    p + BitVec.ofNat 64 off ≠ 0#64 := by
  intro h0; have ht := congrArg BitVec.toNat h0
  rw [BitVec.toNat_add, ofNat64_toNat (by omega),
      Nat.mod_eq_of_lt (show p.toNat + off < 2 ^ 64 by omega)] at ht
  change p.toNat + off = 0 at ht; omega

theorem trunc8_zext64_trunc32 (x : BitVec 64) :
    (BitVec.zeroExtend 64 (x.truncate 32)).truncate 8 = x.truncate 8 := by bv_omega

theorem trunc32_zext64 (x : BitVec 32) : (BitVec.zeroExtend 64 x).truncate 32 = x := by bv_omega

theorem trunc16_zext64 (x : BitVec 16) : BitVec.truncate 16 (BitVec.zeroExtend 64 x) = x := by bv_omega

theorem trunc8_zext64 (b : BitVec 8) : BitVec.truncate 8 (BitVec.zeroExtend 64 b) = b := by
  revert b; decide

theorem ofNat64_add_one_ne_zero {n : Nat} (hn : n < 2 ^ 63) :
    BitVec.ofNat 64 n + 1#64 ≠ 0#64 := by
  intro h; have ht := congrArg BitVec.toNat h
  rw [BitVec.toNat_add, ofNat64_toNat (by omega), show (1#64 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega)] at ht
  change n + 1 = 0 at ht; omega

theorem cbz_ofNat64_eq_zero {n : Nat} (hn : n < 2 ^ 63) (h : (BitVec.ofNat 64 n == 0#64) = true) :
    n = 0 := by
  have ht := congrArg BitVec.toNat (beq_iff_eq.mp h)
  rwa [ofNat64_toNat (by omega), show (0#64 : BitVec 64).toNat = 0 from rfl] at ht

theorem bne_ofNat64_eq {a b : Nat} (ha : a < 2 ^ 63) (hb : b < 2 ^ 63)
    (h : (BitVec.ofNat 64 a != BitVec.ofNat 64 b) = false) : a = b := by
  have ht := congrArg BitVec.toNat (by simpa [bne_iff_ne] using h : BitVec.ofNat 64 a = BitVec.ofNat 64 b)
  rwa [ofNat64_toNat (by omega), ofNat64_toNat (by omega)] at ht

theorem madd_104_zext (n : Nat) (base : BitVec 64) (h : 104 * n < 2 ^ 64) :
    base + BitVec.ofNat 64 n * BitVec.zeroExtend 64 (BitVec.truncate 32 104#64) =
      base + BitVec.ofNat 64 (104 * n) := by
  rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 104#64) = 104#64 by decide]
  congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, ofNat64_toNat (by omega), show (104#64 : BitVec 64).toNat = 104 from rfl,
      ofNat64_toNat h, Nat.mul_comm, Nat.mod_eq_of_lt h]

theorem len_add1_lt6 {n : Nat} (h : n ≤ 4) : (BitVec.ofNat 64 n + 1#64).toNat < 6 := by
  rw [BitVec.toNat_add, ofNat64_toNat (by omega), show (1#64 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  omega

theorem simdCsEq_step' {r0 r1 r1' r2 : MachineRegs}
    (h1 : SimdCsEq r0 r1) (h2 : CalleeSavedPreserved r1' r2)
    (heq : SimdCsEq r1 r1' := by exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) :
    SimdCsEq r0 r2 := by
  dsimp only [SimdCsEq] at h1 heq ⊢
  obtain ⟨e8, e9, e10, e11, e12, e13, e14, e15⟩ := h1
  obtain ⟨f8, f9, f10, f11, f12, f13, f14, f15⟩ := heq
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, d8, d9, d10, d11, d12, d13, d14, d15⟩ := h2
  exact ⟨d8.trans (f8.trans e8), d9.trans (f9.trans e9), d10.trans (f10.trans e10),
    d11.trans (f11.trans e11), d12.trans (f12.trans e12), d13.trans (f13.trans e13),
    d14.trans (f14.trans e14), d15.trans (f15.trans e15)⟩

theorem prev_ctr_sub_eq (idx : BitVec 32) :
    idx - BitVec.truncate 32
        (if (idx == BitVec.truncate 32 0#64) = true then
          BitVec.zeroExtend 64 (BitVec.truncate 32 0#64)
        else BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) + 1#64) =
      if (idx == 0#32) = true then 0#32 else idx - 1#32 := by
  by_cases h : idx = 0#32 <;> simp [h]

theorem clamp_byte31_exact (b : BitVec 8) :
    BitVec.truncate 8
      (BitVec.zeroExtend 64
        (BitVec.truncate 32
          (64#64 &&& ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 6 - 1) |||
            BitVec.zeroExtend 64 b &&& BitVec.ofNat 64 (Nat.shiftLeft 1 6 - 1)))) =
      (b &&& 0x7f#8) ||| 0x40#8 := by
  revert b; decide

private theorem clampScalar_bytes_eq (bs : List (BitVec 8)) (h : bs.length = 32) :
    [bs[0]'(by omega) &&& 0xf8#8] ++ (bs.drop 1).take 30 ++
      [(bs[31]'(by omega) &&& 0x7f#8) ||| 0x40#8] =
      (clampScalar ⟨bs, h⟩).toList := by
  rw [show (clampScalar ⟨bs, h⟩).toList =
      (bs.set 0 (bs[0]'(by omega) &&& 0xf8#8)).set 31 ((bs[31]'(by omega) &&& 0x7f#8) ||| 0x40#8) by
    simp [clampScalar, List.Vector.toList, List.Vector.set, List.Vector.get]]
  apply List.ext_getElem (by simp [h])
  intro i hi1 hi2
  have hlt : i < 32 := by simp [h] at hi2; exact hi2
  by_cases h0 : i = 0
  · subst h0; simp
  · by_cases h31 : i = 31
    · subst h31; simp [h]
    · simp only [List.append_assoc, List.getElem_append, List.length_cons, List.length_nil,
        List.length_take, List.length_drop, h, show ¬ i < 1 by omega, show i - 1 < min 30 (32 - 1) by omega,
        ↓reduceDIte, List.getElem_take, List.getElem_drop, List.getElem_set,
        show (31 : Nat) ≠ i by omega, show (0 : Nat) ≠ i by omega, ↓reduceIte]
      congr 1; omega

private theorem take_append_take_drop {α : Type*} (bs : List α) (a b : Nat) :
    bs.take a ++ (bs.drop a).take b = bs.take (a + b) := by
  have h1 : bs.take a = (bs.take (a + b)).take a := by rw [List.take_take, Nat.min_eq_left (by omega)]
  have h2 : (bs.drop a).take b = (bs.take (a + b)).drop a := by rw [List.drop_take, Nat.add_sub_cancel_left]
  rw [h1, h2, List.take_append_drop]

private theorem singleton_getElem_eq_take_drop {α : Type*} (bs : List α) (i : Nat)
    (hi : i < bs.length) : [bs[i]'hi] = (bs.drop i).take 1 := by
  list_solve

private theorem extr8_slice_eq (bs : List (BitVec 8)) (off : Nat) (h : off + 9 ≤ bs.length) :
    leBytes64 ((((BitVec.zeroExtend 64 (bs[off + 8]'(by omega))) ++
      word64OfBytesLE bs off) >>> 8).truncate 64) = (bs.drop (off + 1)).take 8 := by
  have hsh :
      (((BitVec.zeroExtend 64 (bs[off + 8]'(by omega))) ++
        word64OfBytesLE bs off) >>> 8).truncate 64 =
      word64OfBytesLE bs (off + 1) := by
    have hg : ∀ (k : Nat) (hk : k < 9), bs.getD (off + k) 0#8 = bs[off + k]'(by omega) :=
      fun k hk => by simp [List.getD, List.getElem?_eq_getElem (by omega : off + k < bs.length)]
    unfold word64OfBytesLE word32OfBytesLE
    simp only [Nat.add_assoc, Nat.reduceAdd, show bs.getD off 0#8 = bs[off]'(by omega) from hg 0 (by decide),
      hg 1 (by decide), hg 2 (by decide), hg 3 (by decide), hg 4 (by decide),
      hg 5 (by decide), hg 6 (by decide), hg 7 (by decide), hg 8 (by decide)]
    apply BitVec.eq_of_toNat_eq
    have hap : ∀ {m n} (a : BitVec m) (b : BitVec n), (a ++ b).toNat = a.toNat * 2 ^ n + b.toNat :=
      fun a b => by rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt b.isLt, Nat.shiftLeft_eq]
    simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth,
      BitVec.toNat_ushiftRight, hap, Nat.shiftRight_eq_div_pow]
    have := (bs[off]'(by omega)).isLt; have := (bs[off + 1]'(by omega)).isLt
    have := (bs[off + 2]'(by omega)).isLt; have := (bs[off + 3]'(by omega)).isLt
    have := (bs[off + 4]'(by omega)).isLt; have := (bs[off + 5]'(by omega)).isLt
    have := (bs[off + 6]'(by omega)).isLt; have := (bs[off + 7]'(by omega)).isLt
    have := (bs[off + 8]'(by omega)).isLt; omega
  rw [hsh, AtomSep.Pure.leBytes64_word64OfBytesLE (by omega)]

private theorem word64_trunc8_eq {bs : List (BitVec 8)} {off : Nat} (h : off + 8 ≤ bs.length) :
    (word64OfBytesLE bs off).truncate 8 = bs[off]'(by omega) := by
  have h0 := congrArg (fun l => l[0]?) (AtomSep.Pure.leBytes64_word64OfBytesLE (xs := bs) (off := off) h)
  simp only [leBytes64, List.getElem?_cons_zero, List.getElem?_take, List.getElem?_drop,
    Nat.zero_lt_succ, ↓reduceIte, Nat.add_zero, List.getElem?_eq_getElem (by omega : off < bs.length),
    Option.some.injEq] at h0
  exact h0

theorem readSlice_word32 {bs : List (BitVec 8)} {off : Nat} (h : off + 4 ≤ bs.length) :
    word32OfBytesLE (AtomSep.Pure.readSlice bs off 4) 0 = word32OfBytesLE bs off := by
  simpa [AtomSep.Pure.readSlice, AtomSep.Pure.leBytes32_word32OfBytesLE h] using
    AtomSep.Pure.word32OfBytesLE_leBytes32 (word32OfBytesLE bs off)

theorem readSlice_word16 {bs : List (BitVec 8)} {off : Nat} (h : off + 2 ≤ bs.length) :
    word16OfBytesLE (AtomSep.Pure.readSlice bs off 2) 0 = word16OfBytesLE bs off := by
  simpa [AtomSep.Pure.readSlice, AtomSep.Pure.leBytes16_word16OfBytesLE h] using
    AtomSep.Pure.word16OfBytesLE_leBytes16 (word16OfBytesLE bs off)

theorem readSlice_word64 {bs : List (BitVec 8)} {off : Nat} (h : off + 8 ≤ bs.length) :
    word64OfBytesLE (AtomSep.Pure.readSlice bs off 8) 0 = word64OfBytesLE bs off := by
  simpa [AtomSep.Pure.readSlice, AtomSep.Pure.leBytes64_word64OfBytesLE h] using
    AtomSep.Pure.word64OfBytesLE_leBytes64 (word64OfBytesLE bs off)

theorem readSlice_byte {bs : List (BitVec 8)} {off : Nat} (h : off < bs.length) :
    (AtomSep.Pure.readSlice bs off 1).getD 0 0#8 = bs[off]'h := by
  simp [AtomSep.Pure.readSlice, h]

private theorem word64_eq_of_leBytes64 {a b : BitVec 64} (h : leBytes64 a = leBytes64 b) : a = b := by
  simpa only [AtomSep.Pure.word64OfBytesLE_leBytes64] using congrArg (fun l => word64OfBytesLE l 0) h

theorem readSlice16_word64_0 {bs : List (BitVec 8)} {off : Nat} (h : off + 16 ≤ bs.length) :
    word64OfBytesLE (AtomSep.Pure.readSlice bs off 16) 0 = word64OfBytesLE bs off :=
  word64_eq_of_leBytes64 <| by
    rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by simp [AtomSep.Pure.readSlice]; omega),
        AtomSep.Pure.leBytes64_word64OfBytesLE (by omega)]
    simp [AtomSep.Pure.readSlice, List.take_take]

theorem readSlice16_word64_8 {bs : List (BitVec 8)} {off : Nat} (h : off + 16 ≤ bs.length) :
    word64OfBytesLE (AtomSep.Pure.readSlice bs off 16) 8 = word64OfBytesLE bs (off + 8) :=
  word64_eq_of_leBytes64 <| by
    rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by simp [AtomSep.Pure.readSlice]; omega),
        AtomSep.Pure.leBytes64_word64OfBytesLE (by omega)]
    simp [AtomSep.Pure.readSlice, List.drop_take, List.drop_drop, List.take_take]

theorem writeSlice_loc7_eq (loc7 c0 c3 : List (BitVec 8))
    (h7 : loc7.length = 7) (h0 : c0.length = 4) (h3 : c3.length = 4) :
    AtomSep.Pure.writeSlice (AtomSep.Pure.writeSlice loc7 0 c0) 3 c3 = c0.take 3 ++ c3 := by
  have hs1 : AtomSep.Pure.writeSlice loc7 0 c0 = c0 ++ loc7.drop 4 := by list_solve
  rw [hs1]; unfold AtomSep.Pure.writeSlice
  rw [h3, List.take_append_of_le_length (by omega),
      List.drop_eq_nil_of_le (by simp [h0, h7]), List.append_nil]

scoped macro "simp_loc_ik" bs:ident l7:ident hl7:ident : tactic =>
  `(tactic| simp only [readSlice_word64 (bs := $bs) (off := 7) (by omega),
      readSlice16_word64_0 (bs := $bs) (off := 15) (by omega),
      readSlice16_word64_8 (bs := $bs) (off := 15) (by omega),
      readSlice_byte (bs := $bs) (off := 31) (by omega), Nat.reduceAdd, trunc8_zext64,
      writeSlice_loc7_eq $l7 (leBytes32 (word32OfBytesLE $bs 0))
        (leBytes32 (word32OfBytesLE $bs 3)) $hl7 rfl rfl])

scoped macro "simp_rem_ik" bs:ident : tactic =>
  `(tactic| simp only [readSlice_word32 (bs := $bs) (off := 0) (by omega),
      readSlice_word16 (bs := $bs) (off := 4) (by omega),
      readSlice16_word64_0 (bs := $bs) (off := 6) (by omega),
      readSlice16_word64_8 (bs := $bs) (off := 6) (by omega),
      readSlice_word64 (bs := $bs) (off := 23) (by omega),
      readSlice_byte (bs := $bs) (off := 22) (by omega),
      readSlice_byte (bs := $bs) (off := 31) (by omega), Nat.reduceAdd, trunc8_zext64])

theorem readSlice_leBytes64_1_7 (w : BitVec 64) :
    AtomSep.Pure.readSlice (leBytes64 w) 1 7 = (leBytes64 w).drop 1 := by
  unfold AtomSep.Pure.readSlice leBytes64; rfl

@[scoped simp] theorem readSlice_zero_leBytes64_pair (a b : BitVec 64) :
    AtomSep.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16 = leBytes64 a ++ leBytes64 b := by
  unfold AtomSep.Pure.readSlice leBytes64; rfl

@[scoped simp] theorem word64OfBytesLE_leBytes64_pair_0 (a b : BitVec 64) :
    word64OfBytesLE (leBytes64 a ++ leBytes64 b) 0 = a :=
  AtomSep.word64OfBytesLE_append_leBytes64_zero a (leBytes64 b)

@[scoped simp] theorem word64OfBytesLE_leBytes64_pair_8 (a b : BitVec 64) :
    word64OfBytesLE (leBytes64 a ++ leBytes64 b) 8 = b := by
  rw [AtomSep.word64OfBytesLE_append_leBytes64_eight a (leBytes64 b),
      AtomSep.Pure.word64OfBytesLE_leBytes64]

@[scoped simp] theorem readSlice_zero_leBytes128_pair (a b : BitVec 128) :
    AtomSep.Pure.readSlice (leBytes128 a ++ leBytes128 b) 0 32 = leBytes128 a ++ leBytes128 b := by
  unfold AtomSep.Pure.readSlice leBytes128; rfl

@[scoped simp] theorem word128OfBytesLE_leBytes128_pair_0 (a b : BitVec 128) :
    word128OfBytesLE (leBytes128 a ++ leBytes128 b) 0 = a := by
  have h : leBytes128 (word128OfBytesLE (leBytes128 a ++ leBytes128 b) 0) = leBytes128 a := by
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by simp), List.drop_zero,
      List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
  simpa only [AtomSep.Pure.word128OfBytesLE_leBytes128] using congrArg (fun bs => word128OfBytesLE bs 0) h

@[scoped simp] theorem word128OfBytesLE_leBytes128_pair_16 (a b : BitVec 128) :
    word128OfBytesLE (leBytes128 a ++ leBytes128 b) 16 = b := by
  have h : leBytes128 (word128OfBytesLE (leBytes128 a ++ leBytes128 b) 16) = leBytes128 b := by
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by simp [leBytes128]),
      List.drop_append_of_le_length (by simp [leBytes128]),
      List.drop_eq_nil_of_le (by simp [leBytes128]), List.nil_append,
      List.take_of_length_le (by simp [leBytes128])]
  simpa only [AtomSep.Pure.word128OfBytesLE_leBytes128] using congrArg (fun bs => word128OfBytesLE bs 0) h

/-! ## 2. Spatial Word-Split, Layout Packing, & Relocation Helpers -/

theorem ratchetStateOwn_eq_proto (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (dq : Dfrac) (rs : RatchetState) :
    RatchetStateOwn block ptr dq rs =
      RatchetStateOwnProto block ptr dq rs (rs.receiverChains.map .ofReceiverChain) := rfl

theorem tripleRatchetOwn_eq_proto (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (dq : Dfrac) (tr : TripleRatchet (List (BitVec 8))) :
    TripleRatchetOwn block ptr dq tr =
      TripleRatchetOwnProto block ptr dq tr (tr.ratchet.receiverChains.map .ofReceiverChain) := rfl

private theorem ptsTo_chain_append {p : BitVec 64} {dq : Dfrac} {bs1 bs2 : List (BitVec 8)} {k : Nat}
    (h1 : bs1.length = k) (hsum : bs1.length + bs2.length ≤ 2 ^ 64) :
    (ptsTo p dq bs1 ∗ ptsTo (p + BitVec.ofNat 64 k) dq bs2) = ptsTo p dq (bs1 ++ bs2) := by
  subst h1; exact (ptsTo_append hsum).symm

theorem chainKeyAt_eq_ptsTo36 (ptr : BitVec 64) (dq : Dfrac) (ck : ChainKey) :
    ChainKeyAt ptr dq ck =
      (⌜ptr.toNat + 36 ≤ 2 ^ 64⌝ ∗ ptsTo ptr dq (keyToBytes32 ck.key ++ leBytes32 ck.index)) := by
  unfold ChainKeyAt
  rw [← ptsTo_chain_append (k := 32) (by simp [keyToBytes32]) (by simp [keyToBytes32, leBytes32])]; rfl

theorem ptsTo_pair64_eq (p : BitVec 64) (dq : Dfrac) (a b : BitVec 64) :
    ptsTo p dq (leBytes64 a ++ leBytes64 b) = (ptsToU64 p dq a ∗ ptsToU64 (p + 8#64) dq b) :=
  (ptsTo_chain_append (k := 8) rfl (by simp [leBytes64])).symm

theorem ptsTo_pair128_eq (p : BitVec 64) (a b : BitVec 128) :
    ptsTo p .full (leBytes128 a ++ leBytes128 b) =
      (ptsToU128 p .full a ∗ ptsToU128 (p + 16#64) .full b) :=
  (ptsTo_chain_append (k := 16) rfl (by simp [leBytes128])).symm

theorem ptsToU64_pair_u128 (p a b : BitVec 64) :
    (ptsToU64 p .full a ∗ ptsToU64 (p + 8#64) .full b) = ptsToU128 p .full (b ++ a) := by
  dsimp only [ptsToU64, ptsToU128]
  rw [AtomSep.Pure.leBytes128_append b a, ptsTo_chain_append (k := 8) rfl (by simp [leBytes64])]

theorem word128_zero_to_replicate32 (p : BitVec 64) :
    ptsTo p .full (leBytes128 0#128 ++ leBytes128 0#128) = ptsTo p .full (List.replicate 32 0#8) := rfl

private theorem split_ptsTo_word32 (p : BitVec 64) (dq : Dfrac) {bs : List (BitVec 8)} {n : Nat}
    (hlen : bs.length = 4 + n) (hbnd : 4 + n ≤ 2 ^ 64 := by decide) :
    ptsTo p dq bs = (ptsToU32 p dq (word32OfBytesLE bs 0) ∗ ptsTo (p + 4#64) dq (bs.drop 4)) := by
  have hw : leBytes32 (word32OfBytesLE bs 0) = bs.take 4 := by
    rw [AtomSep.Pure.leBytes32_word32OfBytesLE (by omega), List.drop_zero]
  dsimp only [ptsToU32]; rw [hw, ptsTo_chain_append (k := 4) (by simp [hlen]) (by simp [hlen]; omega),
    List.take_append_drop]

private theorem split_ptsTo_word64 (p : BitVec 64) (dq : Dfrac) {bs : List (BitVec 8)} {n : Nat}
    (hlen : bs.length = 8 + n) (hbnd : 8 + n ≤ 2 ^ 64 := by decide) :
    ptsTo p dq bs = (ptsToU64 p dq (word64OfBytesLE bs 0) ∗ ptsTo (p + 8#64) dq (bs.drop 8)) := by
  have hw : leBytes64 (word64OfBytesLE bs 0) = bs.take 8 := by
    rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by omega), List.drop_zero]
  dsimp only [ptsToU64]; rw [hw, ptsTo_chain_append (k := 8) (by simp [hlen]) (by simp [hlen]; omega),
    List.take_append_drop]

private theorem split_ptsTo_word128 (p : BitVec 64) (dq : Dfrac) {bs : List (BitVec 8)} {n : Nat}
    (hlen : bs.length = 16 + n) (hbnd : 16 + n ≤ 2 ^ 64 := by decide) :
    ptsTo p dq bs = (ptsToU128 p dq (word128OfBytesLE bs 0) ∗ ptsTo (p + 16#64) dq (bs.drop 16)) := by
  have hw : leBytes128 (word128OfBytesLE bs 0) = bs.take 16 := by
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega), List.drop_zero]
  dsimp only [ptsToU128]; rw [hw, ptsTo_chain_append (k := 16) (by simp [hlen]) (by simp [hlen]; omega),
    List.take_append_drop]

theorem ptsTo_split32_2Q (p : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (h : bs.length = 32) :
    ptsTo p dq bs =
      (ptsToU128 p dq (word128OfBytesLE bs 0) ∗ ptsToU128 (p + 16#64) dq (word128OfBytesLE bs 16)) := by
  rw [split_ptsTo_word128 p dq (n := 16) h,
      split_ptsTo_word128 (p + 16#64) dq (n := 0) (by simp [h]),
      show (bs.drop 16).drop 16 = [] by simp [h], ptsTo_nil, sepConj_emp]
  have h1 := AtomSep.Pure.leBytes128_word128OfBytesLE (xs := bs.drop 16) (off := 0) (by simp [h])
  have h2 := AtomSep.Pure.leBytes128_word128OfBytesLE (xs := bs) (off := 16) (by omega)
  rw [List.drop_zero] at h1
  have hw : word128OfBytesLE (bs.drop 16) 0 = word128OfBytesLE bs 16 := by
    simpa [AtomSep.Pure.word128OfBytesLE_leBytes128] using congrArg (fun l => word128OfBytesLE l 0) (h1.trans h2.symm)
  rw [hw]

theorem ptsTo_pair128_rev_eq (p : BitVec 64) {bs : List (BitVec 8)} (h : bs.length = 32) :
    ptsTo p .full (leBytes128 (word128OfBytesLE bs 0) ++ leBytes128 (word128OfBytesLE bs 16)) =
      ptsTo p .full bs := by
  rw [ptsTo_pair128_eq, ← ptsTo_split32_2Q p .full bs h]

theorem split_ptsTo24_Q_u64 (p : BitVec 64) {bs : List (BitVec 8)} (h : bs.length = 24) :
    ptsTo p .full bs =
      (ptsToU128 p .full (word128OfBytesLE bs 0) ∗
       ptsToU64 (p + 16#64) .full (word64OfBytesLE (bs.drop 16) 0)) := by
  rw [split_ptsTo_word128 p .full (n := 8) h,
      split_ptsTo_word64 (p + 16#64) .full (n := 0) (by simp [h]),
      show (bs.drop 16).drop 8 = [] by simp [h], ptsTo_nil, sepConj_emp]

theorem split_ptsTo36_16_4_16 (p : BitVec 64) (dq : Dfrac) {bs : List (BitVec 8)}
    (h : bs.length = 36) :
    ptsTo p dq bs =
      (ptsToU128 p dq (word128OfBytesLE bs 0) ∗
       ptsToU32 (p + 16#64) dq (word32OfBytesLE (bs.drop 16) 0) ∗
       ptsToU128 (p + 20#64) dq (word128OfBytesLE (bs.drop 20) 0)) := by
  rw [split_ptsTo_word128 p dq (n := 20) h,
      split_ptsTo_word32 (p + 16#64) dq (n := 16) (by simp [h]),
      split_ptsTo_word128 ((p + 16#64) + 4#64) dq (n := 0) (by simp [h]),
      show List.drop 16 (List.drop 4 (List.drop 16 bs)) = [] by simp [h], ptsTo_nil, sepConj_emp]
  simp only [List.drop_drop, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]

theorem split_ptsTo32_4_8_16_4 (p : BitVec 64) (dq : Dfrac) {bs : List (BitVec 8)}
    (h : bs.length = 32) :
    ptsTo p dq bs =
      (ptsToU32 p dq (word32OfBytesLE bs 0) ∗
       ptsToU64 (p + 4#64) dq (word64OfBytesLE (bs.drop 4) 0) ∗
       ptsToU128 (p + 12#64) dq (word128OfBytesLE (bs.drop 12) 0) ∗
       ptsToU32 (p + 28#64) dq (word32OfBytesLE (bs.drop 28) 0)) := by
  rw [split_ptsTo_word32 p dq (n := 28) h,
      split_ptsTo_word64 (p + 4#64) dq (n := 20) (by simp [h]),
      split_ptsTo_word128 ((p + 4#64) + 8#64) dq (n := 4) (by simp [h]),
      split_ptsTo_word32 (((p + 4#64) + 8#64) + 16#64) dq (n := 0) (by simp [h]),
      show List.drop 4 (List.drop 16 (List.drop 8 (List.drop 4 bs))) = [] by simp [h],
      ptsTo_nil, sepConj_emp]
  simp only [List.drop_drop, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]

private theorem ptsTo_split64_4Q (p : BitVec 64) {bs : List (BitVec 8)} {n : Nat}
    (h : bs.length = 64 + n) (hb : 64 + n ≤ 2 ^ 64 := by decide) :
    ptsTo p .full bs =
      (ptsToU128 p .full (word128OfBytesLE bs 0) ∗
       ptsToU128 (p + 16#64) .full (word128OfBytesLE (bs.drop 16) 0) ∗
       ptsToU128 (p + 32#64) .full (word128OfBytesLE (bs.drop 32) 0) ∗
       ptsToU128 (p + 48#64) .full (word128OfBytesLE (bs.drop 48) 0) ∗
       ptsTo (p + 64#64) .full (bs.drop 64)) := by
  rw [split_ptsTo_word128 p .full (n := 48 + n) (by omega) (by omega),
      split_ptsTo_word128 (p + 16#64) .full (n := 32 + n) (by simp [h]; omega) (by omega),
      split_ptsTo_word128 ((p + 16#64) + 16#64) .full (n := 16 + n) (by simp [h]; omega) (by omega),
      split_ptsTo_word128 (((p + 16#64) + 16#64) + 16#64) .full (n := n) (by simp [h]; omega) (by omega)]
  simp only [List.drop_drop, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]

/-- Word-split layout of an 88-byte `MessageKeyGenVal.seed` stack object. -/
abbrev MkgSplit88At (p : BitVec 64) (bs : List (BitVec 8)) : SepProp :=
  ptsToU32 p .full 1#32 ∗ ptsToU32 (p + 4#64) .full (word32OfBytesLE (bs.drop 4) 0) ∗
  ptsTo (p + 8#64) .full
    (leBytes64 (word64OfBytesLE (bs.drop 8) 0) ++ leBytes64 (word64OfBytesLE (bs.drop 16) 0)) ∗
  ptsToU128 (p + 24#64) .full (word128OfBytesLE (bs.drop 24) 0) ∗
  ptsToU128 (p + 40#64) .full (word128OfBytesLE (bs.drop 40) 0) ∗
  ptsToU128 (p + 56#64) .full (word128OfBytesLE (bs.drop 56) 0) ∗
  ptsToU128 (p + 72#64) .full (word128OfBytesLE (bs.drop 72) 0)

/-- Optional backing buffer for `RustVecU8Own`. -/
abbrev VecU8BufAt (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (cap : Nat)
    (bs : List (BitVec 8)) : SepProp :=
  if cap = 0 then emp
  else ptsTo ptr .full bs ∗ ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block ptr cap

/-- Optional backing buffer for `VecProtoChainOwn`. -/
abbrev RcSliceBufAt (block : BitVec 64 → Nat → SepProp) (rcBuf : BitVec 64) (rcCap : Nat)
    (chs : List ProtoChainData) : SepProp :=
  if rcCap = 0 then emp
  else ProtoChainSliceOwn block rcBuf .full chs ∗
    ptsToUninit (rcBuf + BitVec.ofNat 64 (104 * chs.length)) (104 * (rcCap - chs.length)) ∗
    block rcBuf (104 * rcCap)

private theorem split_ptsTo88 (p : BitVec 64) {bs : List (BitVec 8)}
    (h : bs.length = 88) (hw0 : word32OfBytesLE bs 0 = 1#32) :
    ptsTo p .full bs = MkgSplit88At p bs := by
  dsimp only [MkgSplit88At]
  rw [split_ptsTo_word32 p .full (n := 84) h, hw0,
      split_ptsTo_word32 (p + 4#64) .full (n := 80) (by simp [h]),
      split_ptsTo_word64 ((p + 4#64) + 4#64) .full (n := 72) (by simp [h]),
      split_ptsTo_word64 (((p + 4#64) + 4#64) + 8#64) .full (n := 64) (by simp [h]),
      ptsTo_split64_4Q ((((p + 4#64) + 4#64) + 8#64) + 8#64) (n := 0) (by simp [h]),
      show ((((bs.drop 4).drop 4).drop 8).drop 8).drop 64 = [] by simp [h],
      ptsTo_nil, sepConj_emp]
  simp only [List.drop_drop, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]
  have hp8 := ptsTo_pair64_eq (p + 8#64) .full (word64OfBytesLE (bs.drop 8) 0) (word64OfBytesLE (bs.drop 16) 0)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp8
  rw [hp8]; simp only [sepConj_assoc]

theorem split_ptsTo32_1_30_1 (p : BitVec 64) {bs : List (BitVec 8)} (h : bs.length = 32) :
    ptsTo p .full bs =
      (ptsToU8 p .full (bs[0]'(by omega)) ∗
       ptsTo (p + 1#64) .full ((bs.drop 1).take 30) ∗
       ptsToU8 (p + 31#64) .full (bs[31]'(by omega))) := by
  have h0 : bs = [bs[0]'(by omega)] ++ ((bs.drop 1).take 30 ++ [bs[31]'(by omega)]) := by list_solve
  dsimp only [ptsToU8]
  rw [show p + 31#64 = (p + 1#64) + 30#64 by bv_omega,
      ptsTo_chain_append (k := 30) (by simp [h]) (by simp [h]),
      ptsTo_chain_append (k := 1) rfl (by simp [h]), ← h0]

theorem pack_clamped_32 (p : BitVec 64) {bs : List (BitVec 8)} (h : bs.length = 32) :
    (ptsToU8 p .full (bs[0]'(by omega) &&& 0xf8#8) ∗
     ptsTo (p + 1#64) .full ((bs.drop 1).take 30) ∗
     ptsToU8 (p + 31#64) .full ((bs[31]'(by omega) &&& 0x7f#8) ||| 0x40#8)) =
      ptsTo p .full (clampScalar ⟨bs, h⟩).toList := by
  dsimp only [ptsToU8]
  rw [← clampScalar_bytes_eq bs h,
      show p + 31#64 = (p + 1#64) + 30#64 by bv_omega,
      ptsTo_chain_append (k := 30) (by simp [h]) (by simp [h]),
      ptsTo_chain_append (k := 1) rfl (by simp [h]), List.append_assoc]

/-- `4 × u128` slice view starting at byte offset `off` inside `bs`. -/
abbrev Words64At (p : BitVec 64) (bs : List (BitVec 8)) (off : Nat) : SepProp :=
  ptsToU128 p .full (word128OfBytesLE (bs.drop off) 0) ∗
  ptsToU128 (p + 16#64) .full (word128OfBytesLE (bs.drop (off + 16)) 0) ∗
  ptsToU128 (p + 32#64) .full (word128OfBytesLE (bs.drop (off + 32)) 0) ∗
  ptsToU128 (p + 48#64) .full (word128OfBytesLE (bs.drop (off + 48)) 0)

/-- `16 × u128` view of a 256-byte slice (tail of a 264-byte `TripleRatchet` stack copy). -/
@[expose] def Words256At (p : BitVec 64) (bs : List (BitVec 8)) : SepProp :=
  ptsToU128 p .full (word128OfBytesLE bs 0) ∗
  ptsToU128 (p + 16#64) .full (word128OfBytesLE (bs.drop 16) 0) ∗
  ptsToU128 (p + 32#64) .full (word128OfBytesLE (bs.drop 32) 0) ∗
  ptsToU128 (p + 48#64) .full (word128OfBytesLE (bs.drop 48) 0) ∗
  Words64At (p + 64#64) bs 64 ∗ Words64At (p + 128#64) bs 128 ∗ Words64At (p + 192#64) bs 192

private theorem ptsTo_eq_words256 (p : BitVec 64) {bs : List (BitVec 8)} (h : bs.length = 256) :
    ptsTo p .full bs = Words256At p bs := by
  unfold Words256At Words64At
  rw [ptsTo_split64_4Q p (n := 192) h,
      ptsTo_split64_4Q (p + 64#64) (n := 128) (by simp [h]),
      ptsTo_split64_4Q ((p + 64#64) + 64#64) (n := 64) (by simp [h]),
      ptsTo_split64_4Q (((p + 64#64) + 64#64) + 64#64) (n := 0) (by simp [h]),
      show (((bs.drop 64).drop 64).drop 64).drop 64 = [] by simp [h], ptsTo_nil, sepConj_emp]
  simp only [List.drop_drop, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]

theorem pack_scr9_eq (p : BitVec 64) (w : BitVec 64) (b : BitVec 8) :
    (ptsToU64 p .full w ∗ ptsToU8 (p + 8#64) .full b) = ptsTo p .full (leBytes64 w ++ [b]) :=
  ptsTo_chain_append (k := 8) rfl (by simp [leBytes64])

/-- Unaligned 32-byte write segments produced by copying `localIk` in `try_decrypt_with_state`. -/
abbrev LocalIkSegsAt (p : BitVec 64) (bs : List (BitVec 8)) (hb : bs.length = 32) : SepProp :=
  ptsTo p .full ((leBytes32 (word32OfBytesLE bs 0)).take 3 ++ leBytes32 (word32OfBytesLE bs 3)) ∗
  ptsToU64 (p + 7#64) .full (word64OfBytesLE bs 7) ∗
  ptsToU64 (p + 15#64) .full (word64OfBytesLE bs 15) ∗
  ptsToU64 (p + 23#64) .full (word64OfBytesLE bs 23) ∗
  ptsToU8 (p + 31#64) .full (bs[31]'(by omega))

/-- Unaligned 32-byte write segments produced by copying `remoteIk` in `try_decrypt_with_state`. -/
abbrev RemoteIkSegsAt (p : BitVec 64) (bs : List (BitVec 8)) (hb : bs.length = 32) : SepProp :=
  ptsToU32 p .full (word32OfBytesLE bs 0) ∗
  ptsToU16 (p + 4#64) .full (word16OfBytesLE bs 4) ∗
  ptsToU8 (p + 6#64) .full ((word64OfBytesLE bs 6).truncate 8) ∗
  ptsToU64 (p + 7#64) .full
    (word64OfBytesLE ((leBytes64 (word64OfBytesLE bs 6)).drop 1 ++ [(word64OfBytesLE bs 14).truncate 8]) 0) ∗
  ptsToU64 (p + 15#64) .full
    (((BitVec.zeroExtend 64 (bs[22]'(by omega)) ++ word64OfBytesLE bs 14) >>> 8).truncate 64) ∗
  ptsToU64 (p + 23#64) .full (word64OfBytesLE bs 23) ∗
  ptsToU8 (p + 31#64) .full (bs[31]'(by omega))

private theorem pack_local_ik_segs (p : BitVec 64) (bs : List (BitVec 8)) (hb : bs.length = 32) :
    LocalIkSegsAt p bs hb = ptsTo p .full bs := by
  have hbytes :
      (leBytes32 (word32OfBytesLE bs 0)).take 3 ++ leBytes32 (word32OfBytesLE bs 3) ++
        leBytes64 (word64OfBytesLE bs 7) ++ leBytes64 (word64OfBytesLE bs 15) ++
        leBytes64 (word64OfBytesLE bs 23) ++ [bs[31]'(by omega)] = bs := by
    rw [AtomSep.Pure.leBytes32_word32OfBytesLE (off := 0) (by omega),
        AtomSep.Pure.leBytes32_word32OfBytesLE (off := 3) (by omega),
        AtomSep.Pure.leBytes64_word64OfBytesLE (off := 7) (by omega),
        AtomSep.Pure.leBytes64_word64OfBytesLE (off := 15) (by omega),
        AtomSep.Pure.leBytes64_word64OfBytesLE (off := 23) (by omega),
        List.take_take, show min 3 4 = 3 from rfl,
        singleton_getElem_eq_take_drop bs 31 (by omega)]
    simp only [List.drop_zero, take_append_take_drop, Nat.reduceAdd]
    exact List.take_of_length_le (by omega)
  dsimp only [LocalIkSegsAt, ptsToU64, ptsToU8]
  rw [← sepConj_assoc, ptsTo_chain_append (k := 7) (by simp [leBytes32]) (by simp [leBytes32, leBytes64]),
      ← sepConj_assoc, ptsTo_chain_append (k := 15) (by simp [leBytes32, leBytes64]) (by simp [leBytes32, leBytes64]),
      ← sepConj_assoc, ptsTo_chain_append (k := 23) (by simp [leBytes32, leBytes64]) (by simp [leBytes32, leBytes64]),
      ptsTo_chain_append (k := 31) (by simp [leBytes32, leBytes64]) (by simp [leBytes32, leBytes64]), hbytes]

private theorem pack_remote_ik_segs (p : BitVec 64) (bs : List (BitVec 8)) (hb : bs.length = 32) :
    RemoteIkSegsAt p bs hb = ptsTo p .full bs := by
  have hx11 : leBytes64 (word64OfBytesLE ((leBytes64 (word64OfBytesLE bs 6)).drop 1 ++
      [(word64OfBytesLE bs 14).truncate 8]) 0) =
      (leBytes64 (word64OfBytesLE bs 6)).drop 1 ++ [(word64OfBytesLE bs 14).truncate 8] := by
    rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by simp [leBytes64])]; simp [leBytes64]
  have hbytes :
      leBytes32 (word32OfBytesLE bs 0) ++ leBytes16 (word16OfBytesLE bs 4) ++
        [(word64OfBytesLE bs 6).truncate 8] ++
        ((leBytes64 (word64OfBytesLE bs 6)).drop 1 ++ [(word64OfBytesLE bs 14).truncate 8]) ++
        leBytes64 ((((BitVec.zeroExtend 64 (bs[22]'(by omega))) ++ word64OfBytesLE bs 14) >>> 8).truncate 64) ++
        leBytes64 (word64OfBytesLE bs 23) ++ [bs[31]'(by omega)] = bs := by
    rw [AtomSep.Pure.leBytes64_word64OfBytesLE (off := 6) (by omega),
        word64_trunc8_eq (off := 6) (by omega), word64_trunc8_eq (off := 14) (by omega),
        extr8_slice_eq bs 14 (by omega),
        AtomSep.Pure.leBytes32_word32OfBytesLE (off := 0) (by omega),
        AtomSep.Pure.leBytes16_word16OfBytesLE (off := 4) (by omega),
        AtomSep.Pure.leBytes64_word64OfBytesLE (off := 23) (by omega),
        List.drop_take, List.drop_drop,
        singleton_getElem_eq_take_drop bs 6 (by omega),
        singleton_getElem_eq_take_drop bs 14 (by omega),
        singleton_getElem_eq_take_drop bs 31 (by omega)]
    simp only [Nat.reduceAdd, Nat.reduceSub, List.drop_zero, ← List.append_assoc, take_append_take_drop]
    exact List.take_of_length_le (by omega)
  dsimp only [RemoteIkSegsAt, ptsToU32, ptsToU16, ptsToU8, ptsToU64]; rw [hx11]
  rw [← sepConj_assoc, ptsTo_chain_append (k := 4) (by simp [leBytes32]) (by simp [leBytes32, leBytes16]),
      ← sepConj_assoc, ptsTo_chain_append (k := 6) (by simp [leBytes32, leBytes16]) (by simp [leBytes32, leBytes16]),
      ← sepConj_assoc, ptsTo_chain_append (k := 7) (by simp [leBytes32, leBytes16]) (by simp [leBytes32, leBytes16, leBytes64]),
      ← sepConj_assoc, ptsTo_chain_append (k := 15) (by simp [leBytes32, leBytes16, leBytes64]) (by simp [leBytes32, leBytes16, leBytes64]),
      ← sepConj_assoc, ptsTo_chain_append (k := 23) (by simp [leBytes32, leBytes16, leBytes64]) (by simp [leBytes32, leBytes16, leBytes64]),
      ptsTo_chain_append (k := 31) (by simp [leBytes32, leBytes16, leBytes64]) (by simp [leBytes32, leBytes16, leBytes64])]
  simpa only [List.append_assoc] using congrArg (ptsTo p .full) hbytes

theorem pack_privateKeyAt_pair128 (p : BitVec 64) (sk : PrivateKey) (hbnd : p.toNat + 32 ≤ 2 ^ 64) :
    ptsTo p .full
        (leBytes128 (word128OfBytesLE sk.bytes.toList 0) ++
         leBytes128 (word128OfBytesLE sk.bytes.toList 16)) ⊢
      PrivateKeyAt p .full sk := by
  unfold PrivateKeyAt; rw [pure_eq_emp hbnd, emp_sepConj, ptsTo_pair128_rev_eq p sk.bytes.toList_length]
  exact Entails.rfl

theorem pack_chainKeyAt_36 (p : BitVec 64) (ck : ChainKey) (hbnd : p.toNat + 36 ≤ 2 ^ 64) :
    let ckBs := keyToBytes32 ck.key ++ leBytes32 ck.index
    (ptsToU128 p .full (word128OfBytesLE ckBs 0) ∗
     ptsToU32 (p + 16#64) .full (word32OfBytesLE (ckBs.drop 16) 0) ∗
     ptsToU128 (p + 20#64) .full (word128OfBytesLE (ckBs.drop 20) 0)) ⊢
      ChainKeyAt p .full ck := by
  intro ckBs
  rw [chainKeyAt_eq_ptsTo36, pure_eq_emp hbnd, emp_sepConj,
      split_ptsTo36_16_4_16 p .full (by simp [keyToBytes32])]
  exact Entails.rfl

theorem pack_rk32_4_8_16_4 (p : BitVec 64) (rkBs : List (BitVec 8)) (h : rkBs.length = 32) :
    (ptsToU32 p .full (word32OfBytesLE rkBs 0) ∗
     ptsToU64 (p + 4#64) .full (word64OfBytesLE (rkBs.drop 4) 0) ∗
     ptsToU128 (p + 12#64) .full (word128OfBytesLE (rkBs.drop 12) 0) ∗
     ptsToU32 (p + 28#64) .full (word32OfBytesLE (rkBs.drop 28) 0)) =
      ptsTo p .full (keyToBytes32 (bytesToKey32 rkBs)) := by
  rw [keyToBytes32_bytesToKey32_of_len32 h, split_ptsTo32_4_8_16_4 p .full h]

theorem pack_createChainResult_ok (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (rkBs : List (BitVec 8)) (ck : ChainKey) (hbnd : p.toNat + 72 ≤ 2 ^ 64) (hrk : rkBs.length = 32) :
    (ptsToU32 p .full 0#32 ∗ ptsTo (p + 4#64) .full rkBs ∗ ChainKeyAt (p + 36#64) .full ck) ⊢
      CreateChainResultOwn block p .full (.ok (rkBs, ck)) := by
  unfold CreateChainResultOwn; dsimp only; rw [pure_eq_emp ⟨hbnd, hrk⟩, emp_sepConj]; sep_perm

theorem pack_optSenderChain_repack (p : BitVec 64) (sc : SenderChain) (h104 : p.toNat + 104 ≤ 2 ^ 64) :
    (ptsToU32 p .full 1#32 ∗ PublicKeyAt (p + 4#64) .full sc.ratchetKey.publicKey ∗
     ptsToU128 (p + 36#64) .full (word128OfBytesLE sc.ratchetKey.privateKey.bytes.toList 0) ∗
     ptsToU128 (p + 52#64) .full (word128OfBytesLE sc.ratchetKey.privateKey.bytes.toList 16) ∗
     ChainKeyAt (p + 68#64) .full sc.chainKey) ⊢
      OptSenderChainAt p .full (some sc) := by
  unfold OptSenderChainAt KeyPairAt PrivateKeyAt
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [ptsTo_split32_2Q (p + 36#64) .full sc.ratchetKey.privateKey.bytes.toList
        sc.ratchetKey.privateKey.bytes.toList_length,
      pure_eq_emp h104,
      pure_eq_emp (bv64_add_bound h104 (by decide) (by decide) : (p + 4#64).toNat + 64 ≤ 2 ^ 64),
      pure_eq_emp (bv64_add_bound h104 (by decide) (by decide) : (p + 36#64).toNat + 32 ≤ 2 ^ 64)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, emp_sepConj]; sep_perm

theorem pack_optSenderChain_from_words (p : BitVec 64) (pub : PublicKey) (priv : PrivateKey)
    (ck : ChainKey) (hbnd : p.toNat + 104 ≤ 2 ^ 64) :
    let ckBs := keyToBytes32 ck.key ++ leBytes32 ck.index
    (ptsToU32 p .full 1#32 ∗
     ptsToU128 (p + 4#64) .full (word128OfBytesLE pub.bytes.toList 0) ∗
     ptsToU128 (p + 20#64) .full (word128OfBytesLE pub.bytes.toList 16) ∗
     ptsToU128 (p + 36#64) .full (word128OfBytesLE priv.bytes.toList 0) ∗
     ptsToU128 (p + 52#64) .full (word128OfBytesLE priv.bytes.toList 16) ∗
     ptsToU128 (p + 68#64) .full (word128OfBytesLE ckBs 0) ∗
     ptsToU32 (p + 84#64) .full (word32OfBytesLE (ckBs.drop 16) 0) ∗
     ptsToU128 (p + 88#64) .full (word128OfBytesLE (ckBs.drop 20) 0)) ⊢
      OptSenderChainAt p .full (some ⟨⟨pub, priv⟩, ck⟩) := by
  intro ckBs; unfold OptSenderChainAt KeyPairAt PublicKeyAt PrivateKeyAt
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [chainKeyAt_eq_ptsTo36,
      ptsTo_split32_2Q (p + 4#64) .full pub.bytes.toList pub.bytes.toList_length,
      ptsTo_split32_2Q (p + 36#64) .full priv.bytes.toList priv.bytes.toList_length,
      split_ptsTo36_16_4_16 (p + 68#64) .full (by simp [keyToBytes32]),
      pure_eq_emp hbnd,
      pure_eq_emp (bv64_add_bound hbnd (by decide) (by decide) : (p + 4#64).toNat + 64 ≤ 2 ^ 64),
      pure_eq_emp (bv64_add_bound hbnd (by decide) (by decide) : (p + 4#64).toNat + 32 ≤ 2 ^ 64),
      pure_eq_emp (bv64_add_bound hbnd (by decide) (by decide) : (p + 36#64).toNat + 32 ≤ 2 ^ 64),
      pure_eq_emp (bv64_add_bound hbnd (by decide) (by decide) : (p + 68#64).toNat + 36 ≤ 2 ^ 64)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, emp_sepConj]; sep_perm

/-- Unpacked spatial components of `SignalMessageOwn` (replaces 9-conjunct repetitions). -/
@[expose] def SignalMessageParts (block : BitVec 64 → Nat → SepProp) (smPtr : BitVec 64)
    (dqSm : Dfrac) (sm : SignalMessage) (smAddrs : Option (List (BitVec 8)))
    (smPad7 : List (BitVec 8)) : SepProp :=
  RustVecU8Own block smPtr dqSm sm.pqRatchet ∗
  RustBoxSliceOwn block (smPtr + 0x18#64) dqSm sm.ciphertext ∗
  RustBoxSliceOwn block (smPtr + 0x28#64) dqSm sm.serialized ∗
  PublicKeyAt (smPtr + 0x38#64) dqSm sm.senderRatchetKey ∗
  OptBoxSliceOwn block (smPtr + 0x58#64) dqSm smAddrs ∗
  ptsToU32 (smPtr + 0x68#64) dqSm sm.counter ∗
  ptsToU32 (smPtr + 0x6c#64) dqSm sm.previousCounter ∗
  ptsToU8 (smPtr + 0x70#64) dqSm sm.messageVersion ∗
  ptsTo (smPtr + 0x71#64) dqSm smPad7

theorem reaches_pack_sm {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P R : SepProp}
    (block : BitVec 64 → Nat → SepProp) (smPtr : BitVec 64) (dqSm : Dfrac)
    (sm : SignalMessage) (smAddrs : Option (List (BitVec 8))) (smPad7 : List (BitVec 8))
    (h120 : smPtr.toNat + 120 ≤ 2 ^ 64) (h7 : smPad7.length = 7) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ SignalMessageParts block smPtr dqSm sm smAddrs smPad7 ∗ R)
    (hk : Reaches onExit pc (SignalMessageOwn block smPtr dqSm sm smAddrs ∗ R) post) :
    Reaches onExit pc P post :=
  reaches_apply_sub (by
      unfold SignalMessageOwn SignalMessageParts
      refine Entails.trans ?_ (sepExists_intro _ smPad7)
      rw [pure_eq_emp ⟨h120, h7⟩, emp_sepConj]; sep_perm) hperm hk

theorem reaches_close_sm_ct {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P R : SepProp}
    (block : BitVec 64 → Nat → SepProp) (smPtr ctPtr : BitVec 64) (dqSm : Dfrac)
    (sm : SignalMessage) (smAddrs : Option (List (BitVec 8))) {post : BitVec 64 → SepProp}
    (hperm : P ⊢
      ((ptsTo (smPtr + 0x18#64) dqSm (leBytes64 ctPtr ++ leBytes64 (BitVec.ofNat 64 sm.ciphertext.length)) ∗
        ptsTo ctPtr dqSm sm.ciphertext) ∗
       ((ptsTo (smPtr + 0x18#64) dqSm (leBytes64 ctPtr ++ leBytes64 (BitVec.ofNat 64 sm.ciphertext.length)) ∗
         ptsTo ctPtr dqSm sm.ciphertext) -∗ SignalMessageOwn block smPtr dqSm sm smAddrs)) ∗ R)
    (hk : Reaches onExit pc (SignalMessageOwn block smPtr dqSm sm smAddrs ∗ R) post) :
    Reaches onExit pc P post :=
  reaches_apply_sub (Entails.trans (Entails.of_eq (AtomSep.sepConj_comm _ _)) (sepImp_mp _ _)) hperm hk

private theorem pack_rustVecU8 (block : BitVec 64 → Nat → SepProp) (p ptr : BitVec 64)
    (cap : Nat) (bs : List (BitVec 8)) (hp24 : p.toNat + 24 ≤ 2 ^ 64) (hle : bs.length ≤ cap)
    (hc63 : cap < 2 ^ 63) (hnz : ptr ≠ 0#64) (hbnd : ptr.toNat + cap ≤ 2 ^ 64) :
    (ptsToU64 p .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (p + 8#64) .full ptr ∗
     ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 bs.length) ∗ VecU8BufAt block ptr cap bs) ⊢
      RustVecU8Own block p .full bs := by
  unfold RustVecU8Own
  refine Entails.trans ?_ (sepExists_intro _ cap)
  refine Entails.trans ?_ (sepExists_intro _ ptr)
  rw [pure_eq_emp ⟨hp24, hle, hc63, hnz, hbnd⟩, emp_sepConj]; simp only [↓reduceIte]; sep_perm

theorem pack_tripleRatchetProto (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (tr : TripleRatchet (List (BitVec 8))) (rcChs : List ProtoChainData)
    (hbnd : p.toNat + 264 ≤ 2 ^ 64) :
    (RatchetStateOwnProto block p .full tr.ratchet rcChs ∗
     RustVecU8Own block (p + 176#64) .full tr.pqrState ∗
     IdentityKeyAt (p + 200#64) .full tr.localIdentityKey ∗
     IdentityKeyAt (p + 232#64) .full tr.remoteIdentityKey) ⊢
      TripleRatchetOwnProto block p .full tr rcChs := by
  unfold TripleRatchetOwnProto; rw [pure_eq_emp hbnd, emp_sepConj]; sep_perm

theorem pack_tripleRatchetProto_full (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (tr : TripleRatchet (List (BitVec 8))) (rcChs : List ProtoChainData) (trPad4 : List (BitVec 8))
    (hbnd : p.toNat + 264 ≤ 2 ^ 64) (hpad : trPad4.length = 4) :
    (VecProtoChainOwn block p .full rcChs ∗
     OptSenderChainAt (p + 24#64) .full tr.ratchet.senderChain ∗
     ptsTo (p + 128#64) .full (keyToBytes32 tr.ratchet.rootKey) ∗
     ptsToU64 (p + 160#64) .full (BitVec.ofNat 64 tr.ratchet.maxForwardJumps) ∗
     ptsToU32 (p + 168#64) .full tr.ratchet.previousCounter ∗ ptsTo (p + 172#64) .full trPad4 ∗
     RustVecU8Own block (p + 176#64) .full tr.pqrState ∗
     IdentityKeyAt (p + 200#64) .full tr.localIdentityKey ∗
     IdentityKeyAt (p + 232#64) .full tr.remoteIdentityKey) ⊢
      TripleRatchetOwnProto block p .full tr rcChs := by
  unfold TripleRatchetOwnProto RatchetStateOwnProto; rw [pure_eq_emp hbnd, emp_sepConj]
  refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ trPad4))
  rw [pure_eq_emp ⟨by omega, hpad⟩, emp_sepConj]; sep_perm

private theorem pack_ratchetState_from_parts (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (rs : RatchetState) (rcCap : Nat) (rcBuf : BitVec 64) (trPad4 : List (BitVec 8))
    (h176 : p.toNat + 176 ≤ 2 ^ 64) (hpad : trPad4.length = 4)
    (hle : (rs.receiverChains.map ProtoChainData.ofReceiverChain).length ≤ rcCap)
    (hc63 : rcCap < 2 ^ 63) (h104 : 104 * rcCap < 2 ^ 63)
    (hnz : rcBuf ≠ 0#64) (hal : rcBuf.toNat % 8 = 0) (hbnd : rcBuf.toNat + 104 * rcCap ≤ 2 ^ 64) :
    let rcChs := rs.receiverChains.map ProtoChainData.ofReceiverChain
    (ptsToU64 p .full (BitVec.ofNat 64 rcCap) ∗ ptsToU64 (p + 8#64) .full rcBuf ∗
     ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 rcChs.length) ∗
     RcSliceBufAt block rcBuf rcCap rcChs ∗
     OptSenderChainAt (p + 24#64) .full rs.senderChain ∗
     ptsTo (p + 128#64) .full (keyToBytes32 rs.rootKey) ∗
     ptsToU64 (p + 160#64) .full (BitVec.ofNat 64 rs.maxForwardJumps) ∗
     ptsToU32 (p + 168#64) .full rs.previousCounter ∗ ptsTo (p + 172#64) .full trPad4) ⊢
      RatchetStateOwn block p .full rs := by
  intro rcChs; rw [ratchetStateOwn_eq_proto]; unfold RatchetStateOwnProto VecProtoChainOwn
  refine Entails.trans ?_ (sepExists_intro _ trPad4)
  rw [pure_eq_emp ⟨h176, hpad⟩, emp_sepConj]
  refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ rcCap))
  refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ rcBuf))
  rw [pure_eq_emp ⟨by omega, hle, hc63, h104, hnz, hal, hbnd⟩, emp_sepConj]
  dsimp only [RcSliceBufAt]; simp only [↓reduceIte]; sep_perm

private theorem protoChainSliceOwn_append_one (block : BitVec 64 → Nat → SepProp)
    (basePtr : BitVec 64) (dq : Dfrac) (chs : List ProtoChainData) (ch : ProtoChainData) :
    (ProtoChainSliceOwn block basePtr dq chs ∗
      ProtoChainOwn block (basePtr + BitVec.ofNat 64 (104 * chs.length)) dq ch) ⊢
      ProtoChainSliceOwn block basePtr dq (chs ++ [ch]) := by
  induction chs generalizing basePtr with
  | nil => simp [ProtoChainSliceOwn, emp_sepConj, sepConj_emp]; exact Entails.rfl
  | cons c cs ih =>
    simp only [ProtoChainSliceOwn, List.cons_append, List.length_cons]
    rw [show basePtr + BitVec.ofNat 64 (104 * (cs.length + 1)) =
        (basePtr + 104#64) + BitVec.ofNat 64 (104 * cs.length) by rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]; bv_omega,
      sepConj_assoc]
    exact sepConj_mono_right _ (ih (basePtr + 104#64))

private theorem vecProtoMessageKeyOwn_empty (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (hbnd : ptr.toNat + 24 ≤ 2 ^ 64) :
    (ptsToU64 ptr .full 0#64 ∗ ptsToU64 (ptr + 8#64) .full 8#64 ∗ ptsToU64 (ptr + 16#64) .full 0#64) ⊢
      VecProtoMessageKeyOwn block ptr .full [] := by
  unfold VecProtoMessageKeyOwn
  refine Entails.trans ?_ (sepExists_intro _ 0)
  refine Entails.trans ?_ (sepExists_intro _ 8#64)
  rw [pure_eq_emp ⟨hbnd, Nat.le_refl _, by decide, by decide, by decide, by decide, by decide⟩, emp_sepConj]
  simp only [↓reduceIte, List.length_nil, sepConj_emp]; exact Entails.rfl

theorem rustVecU8Own_empty (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (hbnd : ptr.toNat + 24 ≤ 2 ^ 64) :
    (ptsToU64 ptr .full 0#64 ∗ ptsToU64 (ptr + 8#64) .full 1#64 ∗ ptsToU64 (ptr + 16#64) .full 0#64) ⊢
      RustVecU8Own block ptr .full [] := by
  unfold RustVecU8Own
  refine Entails.trans ?_ (sepExists_intro _ 0)
  refine Entails.trans ?_ (sepExists_intro _ 1#64)
  rw [pure_eq_emp ⟨hbnd, Nat.le_refl _, by decide, by decide, by decide⟩, emp_sepConj]
  simp only [↓reduceIte, List.length_nil, sepConj_emp]; exact Entails.rfl

theorem rustVecU8Own_fresh (block : BitVec 64 → Nat → SepProp) (ptr bufPtr : BitVec 64)
    (bs : List (BitVec 8)) (hbnd : ptr.toNat + 24 ≤ 2 ^ 64) (hlt : bs.length < 2 ^ 63)
    (hne : bs.length ≠ 0) (hbufNe : bufPtr ≠ 0#64) (hbufBnd : bufPtr.toNat + bs.length ≤ 2 ^ 64) :
    (ptsToU64 ptr .full (BitVec.ofNat 64 bs.length) ∗ ptsToU64 (ptr + 8#64) .full bufPtr ∗
     ptsToU64 (ptr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
     ptsTo bufPtr .full bs ∗ block bufPtr bs.length) ⊢
      RustVecU8Own block ptr .full bs := by
  unfold RustVecU8Own
  refine Entails.trans ?_ (sepExists_intro _ bs.length)
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  rw [pure_eq_emp ⟨hbnd, Nat.le_refl _, hlt, hbufNe, hbufBnd⟩, emp_sepConj]
  simp only [hne, ↓reduceIte, Nat.sub_self, ptsToUninit_zero]; sep_perm

theorem split_protoChain_slot (rcBuf : BitVec 64) (len cap : Nat)
    (hlt : len + 1 ≤ cap) (h104 : 104 * cap < 2 ^ 63) :
    let dst := rcBuf + BitVec.ofNat 64 (104 * len)
    ptsToUninit dst (104 * cap - 104 * len) =
      (ptsToUninit dst 104 ∗
       ptsToUninit (rcBuf + BitVec.ofNat 64 (104 * (len + 1))) (104 * (cap - (len + 1)))) := by
  intro dst
  rw [show 104 * cap - 104 * len = 104 + 104 * (cap - (len + 1)) by omega,
      ptsToUninit_add (by omega),
      show dst + 104#64 = rcBuf + BitVec.ofNat 64 (104 * (len + 1)) by
        dsimp only [dst]; rw [Nat.mul_add, Nat.mul_one, BitVec.add_assoc, ← BitVec.ofNat_add]]

/-- Packs a newly appended `ProtoChainData` slot (33B pk + parameterized `sk` + empty mks +
relocated 32B `ckPbRaw32`) and closes `VecProtoChainOwn` for `rcChs0 ++ [ch0]`. -/
theorem pack_vecProtoChain_append_slot (block : BitVec 64 → Nat → SepProp)
    (hdrPtr rcBuf pkVecPtr : BitVec 64) (rcCap : Nat) (rcChs0 : List ProtoChainData)
    (theirEk : PublicKey) (skBs : List (BitVec 8)) (recvCk : ChainKey)
    (ckPbRaw32 : List (BitVec 8)) (skRaw : SepProp)
    (hsk_pack : skRaw ⊢ RustVecU8Own block (rcBuf + BitVec.ofNat 64 (104 * rcChs0.length) + 24#64) .full skBs)
    (hhdr24 : hdrPtr.toNat + 24 ≤ 2 ^ 64) (hlt : rcChs0.length + 1 ≤ rcCap)
    (hc63 : rcCap < 2 ^ 63) (h104 : 104 * rcCap < 2 ^ 63) (hrc_nz : rcBuf ≠ 0#64)
    (hrc_al : rcBuf.toNat % 8 = 0) (hrc_bnd : rcBuf.toNat + 104 * rcCap ≤ 2 ^ 64)
    (hpkVec_nz : pkVecPtr ≠ 0#64) (hpkVec_bnd : pkVecPtr.toNat + 33 ≤ 2 ^ 64)
    (hckPb32 : ckPbRaw32.length = 32) :
    let dst := rcBuf + BitVec.ofNat 64 (104 * rcChs0.length)
    let ch0 : ProtoChainData :=
      { senderRatchetKey := theirEk.serialize, senderRatchetKeyPrivate := skBs
        messageKeys := [], chainKey := some (.ofChainKey recvCk) }
    (ptsToU64 hdrPtr .full (BitVec.ofNat 64 rcCap) ∗ ptsToU64 (hdrPtr + 8#64) .full rcBuf ∗
     ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 rcChs0.length + 1#64) ∗
     ProtoChainSliceOwn block rcBuf .full rcChs0 ∗
     ptsToU64 dst .full 33#64 ∗ ptsToU64 (dst + 8#64) .full pkVecPtr ∗
     ptsToU64 (dst + 16#64) .full 33#64 ∗ ptsTo pkVecPtr .full theirEk.serialize ∗
     block pkVecPtr 33 ∗ skRaw ∗
     ptsToU64 (dst + 48#64) .full 0#64 ∗ ptsToU64 (dst + 56#64) .full 8#64 ∗
     ptsToU64 (dst + 64#64) .full 0#64 ∗
     ptsToU128 (dst + 72#64) .full (word128OfBytesLE ckPbRaw32 0) ∗
     ptsToU128 (dst + 88#64) .full (word128OfBytesLE ckPbRaw32 16) ∗
     (ptsTo (dst + 72#64) .full ckPbRaw32 -∗
       OptProtoChainKeyOwn block (dst + 72#64) .full (some (.ofChainKey recvCk))) ∗
     ptsToUninit (rcBuf + BitVec.ofNat 64 (104 * (rcChs0.length + 1)))
       (104 * (rcCap - (rcChs0.length + 1))) ∗
     block rcBuf (104 * rcCap)) ⊢
      VecProtoChainOwn block hdrPtr .full (rcChs0 ++ [ch0]) := by
  intro dst ch0
  have hdst_104 : dst.toNat + 104 ≤ 2 ^ 64 := by
    dsimp only [dst]; rw [BitVec.toNat_add, ofNat64_toNat (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hpk33 : theirEk.serialize.length = 33 := by simp [PublicKey.serialize, theirEk.bytes.toList_length]
  have hpk_own := rustVecU8Own_fresh block dst pkVecPtr theirEk.serialize (by omega)
    (by rw [hpk33]; decide) (by rw [hpk33]; decide) hpkVec_nz (by rw [hpk33]; exact hpkVec_bnd)
  rw [hpk33] at hpk_own
  have hmk_own := vecProtoMessageKeyOwn_empty block (dst + 48#64) (bv64_add_bound hdst_104 (by decide) (by decide))
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hmk_own
  have hck_own : (ptsToU128 (dst + 72#64) .full (word128OfBytesLE ckPbRaw32 0) ∗
      ptsToU128 (dst + 88#64) .full (word128OfBytesLE ckPbRaw32 16) ∗
      (ptsTo (dst + 72#64) .full ckPbRaw32 -∗
        OptProtoChainKeyOwn block (dst + 72#64) .full (some (.ofChainKey recvCk)))) ⊢
      OptProtoChainKeyOwn block (dst + 72#64) .full (some (.ofChainKey recvCk)) := by
    have hsp := ptsTo_split32_2Q (dst + 72#64) .full ckPbRaw32 hckPb32
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hsp
    rw [← sepConj_assoc, ← hsp]; exact Entails.trans (Entails.of_eq (AtomSep.sepConj_comm _ _)) (sepImp_mp _ _)
  have hch0 : _ ⊢ ProtoChainOwn block dst .full ch0 :=
    ((sepConj_mono_left _ hpk_own).trans
      (sepConj_mono_right _ ((sepConj_mono_left _ hsk_pack).trans
        (sepConj_mono_right _ ((sepConj_mono_left _ hmk_own).trans (sepConj_mono_right _ hck_own)))))).trans
      (by unfold ProtoChainOwn; rw [pure_eq_emp hdst_104, emp_sepConj]; sep_perm)
  have hslice := Entails.trans (sepConj_mono_right _ hch0) (protoChainSliceOwn_append_one block rcBuf .full rcChs0 ch0)
  unfold VecProtoChainOwn
  refine Entails.trans ?_ (sepExists_intro _ rcCap)
  refine Entails.trans ?_ (sepExists_intro _ rcBuf)
  have hlen1 : (rcChs0 ++ [ch0]).length = rcChs0.length + 1 := by simp
  have hne0 : rcCap ≠ 0 := by omega
  rw [pure_eq_emp ⟨hhdr24, by omega, hc63, h104, hrc_nz, hrc_al, hrc_bnd⟩, emp_sepConj,
      show BitVec.ofNat 64 rcChs0.length + 1#64 = BitVec.ofNat 64 (rcChs0 ++ [ch0]).length by rw [hlen1, BitVec.ofNat_add],
      hlen1]
  simp only [hne0, ↓reduceIte]
  refine Entails.trans (by sep_perm) (sepConj_mono_right _ (sepConj_mono_right _
    (sepConj_mono_right _ (sepConj_mono_left _ hslice))))

theorem pack_opt24_wand (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (opt : Option (List (BitVec 8))) {raw24 : List (BitVec 8)} (h : raw24.length = 24) :
    (ptsToU128 p .full (word128OfBytesLE raw24 0) ∗
     ptsToU64 (p + 16#64) .full (word64OfBytesLE (raw24.drop 16) 0) ∗
     (ptsTo p .full raw24 -∗ OptVecU8Own block p .full opt)) ⊢
      OptVecU8Own block p .full opt := by
  rw [← sepConj_assoc, ← split_ptsTo24_Q_u64 p h]
  exact Entails.trans (Entails.of_eq (AtomSep.sepConj_comm _ _)) (sepImp_mp _ _)

theorem pack_mkg88_wand (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (g : MessageKeyGenerator) {raw88 : List (BitVec 8)}
    (hlen : raw88.length = 88) (hw0 : word32OfBytesLE raw88 0 = 1#32) :
    (MkgSplit88At p raw88 ∗ (ptsTo p .full raw88 -∗ MessageKeyGenValOwn block p .full (.seed g))) ⊢
      MessageKeyGenValOwn block p .full (.seed g) := by
  rw [← split_ptsTo88 p hlen hw0]
  exact Entails.trans (Entails.of_eq (AtomSep.sepConj_comm _ _)) (sepImp_mp _ _)

private theorem reloc_ptsTo_len (dq : Dfrac) {bs : List (BitVec 8)} {n : Nat} (h : bs.length = n) :
    RelocAt (fun p => ptsTo p dq bs) dq n := h ▸ reloc_ptsTo dq bs

private theorem reloc_ratchetStateProto (block : BitVec 64 → Nat → SepProp) (dq : Dfrac)
    (rs : RatchetState) (rcChs : List ProtoChainData) :
    RelocAt (fun p => RatchetStateOwnProto block p dq rs rcChs) dq 176 := by
  intro src dst hdst; unfold RatchetStateOwnProto
  refine sepExists_elim fun pad => pure_sepConj_elim_left fun ⟨_, hpad⟩ => ?_
  have hall := reloc_pair
    (reloc_pair (reloc_pair (reloc_pair (reloc_vecChain block dq rcChs) (reloc_optSenderChain dq rs.senderChain))
      (reloc_pair (reloc_ptsTo_len dq (by simp [keyToBytes32] : (keyToBytes32 rs.rootKey).length = 32))
        (reloc_ptsTo dq (leBytes64 (BitVec.ofNat 64 rs.maxForwardJumps)))))
      (reloc_ptsTo dq (leBytes32 rs.previousCounter)))
    (reloc_ptsTo_len dq hpad) src dst hdst
  dsimp only at hall
  simp only [AtomSep.Pure.leBytes64_length, AtomSep.Pure.leBytes32_length,
    BitVec.add_assoc, Nat.reduceAdd, BitVec.reduceAdd] at hall
  refine Entails.trans (by dsimp only [ptsToU64, ptsToU32]; sep_perm)
    (Entails.trans hall (sepExists_mono fun raw => sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_))))
  refine Entails.trans (sepImp_mp _ _) (Entails.trans ?_ (sepExists_intro _ pad))
  rw [pure_eq_emp ⟨hdst, hpad⟩, emp_sepConj]; dsimp only [ptsToU64, ptsToU32]; sep_perm

private theorem reloc_tripleRatchetProto (block : BitVec 64 → Nat → SepProp) (dq : Dfrac)
    (tr : TripleRatchet (List (BitVec 8))) (rcChs : List ProtoChainData) :
    RelocAt (fun p => TripleRatchetOwnProto block p dq tr rcChs) dq 264 := by
  intro src dst hdst; unfold TripleRatchetOwnProto
  refine pure_sepConj_elim_left fun _ => ?_
  have hall := reloc_pair
    (reloc_pair (reloc_ratchetStateProto block dq tr.ratchet rcChs) (reloc_vecU8 block dq tr.pqrState))
    (reloc_pair (reloc_publicKey dq tr.localIdentityKey.publicKey)
      (reloc_publicKey dq tr.remoteIdentityKey.publicKey)) src dst hdst
  dsimp only at hall; simp only [BitVec.add_assoc, Nat.reduceAdd, BitVec.reduceAdd] at hall
  refine Entails.trans (by dsimp only [IdentityKeyAt]; sep_perm)
    (Entails.trans hall (sepExists_mono fun raw => sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_))))
  exact Entails.trans (sepImp_mp _ _) (pure_sepConj_intro_left hdst (by dsimp only [IdentityKeyAt]; sep_perm))

/-- Packs `spqrCap/spqrPtr/len/buf` into `RustVecU8Own`, packs `TripleRatchetOwnProto` at `src`,
and relocates it to `dst` in one step (for Stage 5b / Stage 4b `memcpy`). -/
theorem pack_reloc_tr_spqr (block : BitVec 64 → Nat → SepProp)
    (tr : TripleRatchet (List (BitVec 8))) (rcChs : List ProtoChainData)
    (src dst spqrPtr : BitVec 64) (spqrCap : Nat)
    (hsrc264 : src.toNat + 264 ≤ 2 ^ 64) (hdst264 : dst.toNat + 264 ≤ 2 ^ 64)
    (hle : tr.pqrState.length ≤ spqrCap) (hc63 : spqrCap < 2 ^ 63)
    (hnz : spqrPtr ≠ 0#64) (hbnd : spqrPtr.toNat + spqrCap ≤ 2 ^ 64) :
    (RatchetStateOwnProto block src .full tr.ratchet rcChs ∗
     ptsTo (src + 176#64) .full (leBytes64 (BitVec.ofNat 64 spqrCap) ++ leBytes64 spqrPtr) ∗
     ptsToU64 (src + 192#64) .full (BitVec.ofNat 64 tr.pqrState.length) ∗
     IdentityKeyAt (src + 200#64) .full tr.localIdentityKey ∗
     IdentityKeyAt (src + 232#64) .full tr.remoteIdentityKey ∗
     VecU8BufAt block spqrPtr spqrCap tr.pqrState) ⊢
      ∃ₛ trRaw264 : List (BitVec 8),
        ⌜trRaw264.length = 264⌝ ∗ ptsTo src .full trRaw264 ∗
        (ptsTo dst .full trRaw264 -∗ TripleRatchetOwnProto block dst .full tr rcChs) := by
  have hpqr := pack_rustVecU8 block (src + 176#64) spqrPtr spqrCap tr.pqrState
    (bv64_add_bound hsrc264 (by decide) (by decide)) hle hc63 hnz hbnd
  have hpair := ptsTo_pair64_eq (src + 176#64) .full (BitVec.ofNat 64 spqrCap) spqrPtr
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpqr hpair
  rw [hpair]
  refine Entails.trans (by sep_perm)
    (Entails.trans (sepConj_mono_left _ hpqr)
      (Entails.trans (by sep_perm)
        (Entails.trans (pack_tripleRatchetProto block src tr rcChs hsrc264)
          (reloc_tripleRatchetProto block .full tr rcChs src dst hdst264))))

/-- Shared 256-byte tail payload of `TripleRatchetOwn` at base `p` (`p = dst + 8#64`). -/
abbrev TrTail256At (block : BitVec 64 → Nat → SepProp) (p rcBuf : BitVec 64)
    (tr : TripleRatchet (List (BitVec 8))) (rcLen : Nat) (trPad4 : List (BitVec 8)) : SepProp :=
  ptsToU64 p .full rcBuf ∗ ptsToU64 (p + 8#64) .full (BitVec.ofNat 64 rcLen) ∗
  OptSenderChainAt (p + 16#64) .full tr.ratchet.senderChain ∗
  ptsTo (p + 120#64) .full (keyToBytes32 tr.ratchet.rootKey) ∗
  ptsToU64 (p + 152#64) .full (BitVec.ofNat 64 tr.ratchet.maxForwardJumps) ∗
  ptsToU32 (p + 160#64) .full tr.ratchet.previousCounter ∗ ptsTo (p + 164#64) .full trPad4 ∗
  RustVecU8Own block (p + 168#64) .full tr.pqrState ∗
  IdentityKeyAt (p + 192#64) .full tr.localIdentityKey ∗
  IdentityKeyAt (p + 224#64) .full tr.remoteIdentityKey

private theorem reloc_tripleRatchet_tail256 (block : BitVec 64 → Nat → SepProp)
    (tr : TripleRatchet (List (BitVec 8))) (rcBuf : BitVec 64) (rcLen : Nat)
    (trPad4 : List (BitVec 8)) (htrPad4 : trPad4.length = 4) :
    RelocAt (fun p => TrTail256At block p rcBuf tr rcLen trPad4) .full 256 := by
  have hall := reloc_pair
    (reloc_pair
      (reloc_pair (reloc_pair (reloc_ptsTo .full (leBytes64 rcBuf)) (reloc_ptsTo .full (leBytes64 (BitVec.ofNat 64 rcLen))))
        (reloc_pair (reloc_optSenderChain .full tr.ratchet.senderChain)
          (reloc_ptsTo_len .full (by simp [keyToBytes32] : (keyToBytes32 tr.ratchet.rootKey).length = 32))))
      (reloc_pair (reloc_pair (reloc_ptsTo .full (leBytes64 (BitVec.ofNat 64 tr.ratchet.maxForwardJumps)))
        (reloc_ptsTo .full (leBytes32 tr.ratchet.previousCounter))) (reloc_ptsTo_len .full htrPad4)))
    (reloc_pair (reloc_vecU8 block .full tr.pqrState)
      (reloc_pair (reloc_publicKey .full tr.localIdentityKey.publicKey)
        (reloc_publicKey .full tr.remoteIdentityKey.publicKey)))
  intro src dst hdst
  have h := hall src dst hdst; dsimp only at h
  simp only [AtomSep.Pure.leBytes64_length, AtomSep.Pure.leBytes32_length,
    Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd] at h
  refine Entails.trans (by dsimp only [TrTail256At, ptsToU64, ptsToU32, IdentityKeyAt]; sep_perm)
    (Entails.trans h (sepExists_mono fun raw => sepConj_mono_right _ (sepConj_mono_right _
      (sepImp_intro (Entails.trans (sepImp_mp _ _)
        (by dsimp only [TrTail256At, ptsToU64, ptsToU32, IdentityKeyAt]; sep_perm))))))

/-- Unpacks `TripleRatchetResultOwn (.ok tr)` at `src` into `rcCap`, `Words256At (src+8)`,
and a relocation wand targeting `dst+8` (shared by `Bug03.stage1b` and `Bug11.stage1b`). -/
theorem open_tr_from_session_ok (block : BitVec 64 → Nat → SepProp) (src dst : BitVec 64)
    (tr : TripleRatchet (List (BitVec 8))) (hdst256 : (dst + 8#64).toNat + 256 ≤ 2 ^ 64) :
    TripleRatchetResultOwn block src .full (.ok tr) ⊢
      ∃ₛ (trPad4 : List (BitVec 8)) (rcCap : Nat) (rcBuf : BitVec 64) (trTail256 : List (BitVec 8)),
        ⌜trPad4.length = 4 ∧ (tr.ratchet.receiverChains.map ProtoChainData.ofReceiverChain).length ≤ rcCap ∧
         rcCap < 2 ^ 63 ∧ 104 * rcCap < 2 ^ 63 ∧ rcBuf ≠ 0#64 ∧ rcBuf.toNat % 8 = 0 ∧
         rcBuf.toNat + 104 * rcCap ≤ 2 ^ 64 ∧ trTail256.length = 256⌝ ∗
        ptsToU64 src .full (BitVec.ofNat 64 rcCap) ∗ Words256At (src + 8#64) trTail256 ∗
        (ptsTo (dst + 8#64) .full trTail256 -∗
          TrTail256At block (dst + 8#64) rcBuf tr
            (tr.ratchet.receiverChains.map ProtoChainData.ofReceiverChain).length trPad4) ∗
        RcSliceBufAt block rcBuf rcCap (tr.ratchet.receiverChains.map ProtoChainData.ofReceiverChain) := by
  unfold TripleRatchetResultOwn; dsimp only; unfold TripleRatchetOwn RatchetStateOwn VecProtoChainOwn
  simp only [↓reduceIte]
  refine pure_sepConj_elim_left fun _ => ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun trPad4 => ?_
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨_, hpad⟩ => ?_
  rw [AtomSep.sepExists_sepConj_left, AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun rcCap => ?_
  rw [AtomSep.sepExists_sepConj_left, AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun rcBuf => ?_
  rw [sepConj_assoc, sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨_, hle, hc63, h104, hnz, hal, hbnd⟩ => ?_
  have hrel := reloc_tripleRatchet_tail256 block tr rcBuf
    (tr.ratchet.receiverChains.map ProtoChainData.ofReceiverChain).length trPad4 hpad
    (src + 8#64) (dst + 8#64) hdst256
  refine Entails.trans (by dsimp only [TrTail256At]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm)
    (Entails.trans (sepConj_mono_left _ hrel) ?_)
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun tail256 => ?_
  refine Entails.trans (by sep_perm : _ ⊢ ⌜tail256.length = 256⌝ ∗ _) (pure_sepConj_elim_left fun h256 => ?_)
  refine Entails.trans ?_ (sepExists_intro _ trPad4)
  refine Entails.trans ?_ (sepExists_intro _ rcCap)
  refine Entails.trans ?_ (sepExists_intro _ rcBuf)
  refine Entails.trans ?_ (sepExists_intro _ tail256)
  rw [ptsTo_eq_words256 (src + 8#64) h256]
  exact pure_sepConj_intro_left ⟨hpad, hle, hc63, h104, hnz, hal, hbnd, h256⟩ (by sep_perm)

/-- Unpacks `FindRecvChainKeyResultOwn p (some none)` directly into 6 word-split fields. -/
theorem open_find_recv_ck_none (p : BitVec 64) :
    FindRecvChainKeyResultOwn p (some none) ⊢
      ∃ₛ tail36 : List (BitVec 8),
        ⌜tail36.length = 36⌝ ∗
        ptsToU32 p .full 0#32 ∗ ptsToU32 (p + 4#64) .full (word32OfBytesLE tail36 0) ∗
        ptsToU64 (p + 8#64) .full (word64OfBytesLE (tail36.drop 4) 0) ∗
        ptsToU32 (p + 16#64) .full (word32OfBytesLE (tail36.drop 12) 0) ∗
        ptsToU32 (p + 20#64) .full (word32OfBytesLE (tail36.drop 16) 0) ∗
        ptsToU128 (p + 24#64) .full (word128OfBytesLE (tail36.drop 20) 0) := by
  unfold FindRecvChainKeyResultOwn; dsimp only
  refine sepExists_elim fun tail36 => pure_sepConj_elim_left fun ⟨_, h36⟩ => ?_
  refine Entails.trans ?_ (sepExists_intro _ tail36)
  rw [split_ptsTo_word32 (p + 4#64) .full (n := 32) h36,
      split_ptsTo_word64 ((p + 4#64) + 4#64) .full (n := 24) (by simp [h36]),
      split_ptsTo_word32 (((p + 4#64) + 4#64) + 8#64) .full (n := 20) (by simp [h36]),
      split_ptsTo_word32 ((((p + 4#64) + 4#64) + 8#64) + 4#64) .full (n := 16) (by simp [h36]),
      split_ptsTo_word128 (((((p + 4#64) + 4#64) + 8#64) + 4#64) + 4#64) .full (n := 0) (by simp [h36]),
      show ((((tail36.drop 4).drop 8).drop 4).drop 4).drop 16 = [] by simp [h36], ptsTo_nil, sepConj_emp]
  simp only [List.drop_drop, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]
  exact pure_sepConj_intro_left h36 (by sep_perm)

/-- Unpacks `ResultNeg2AnyErrOwn` for a `true` MAC verification result. -/
theorem open_mac_ok (block : BitVec 64 → Nat → SepProp) (p : BitVec 64) :
    ResultNeg2AnyErrOwn block 1 (fun q d b => ptsToU8 q d (if b = true then 1#8 else 0#8)) p .full (some true) ⊢
      ∃ₛ macTail : List (BitVec 8),
        ⌜macTail.length = 39⌝ ∗
        ptsToU64 p .full resultOkNeg2Word ∗ ptsToU8 (p + 8#64) .full 1#8 ∗
        ptsTo (p + 9#64) .full macTail := by
  unfold ResultNeg2AnyErrOwn; dsimp only
  refine sepExists_elim fun tail => pure_sepConj_elim_left fun ⟨_, _, h39⟩ => ?_
  refine Entails.trans ?_ (sepExists_intro _ tail)
  exact pure_sepConj_intro_left h39 (by simp only [Nat.reduceAdd, ↓reduceIte]; sep_perm)

/-- Unpacks `BoxSliceRegsOwn` for a 33-byte serialized `PublicKey`. -/
theorem open_pk_ser_33 (block : BitVec 64 → Nat → SepProp) (ptrReg lenReg : BitVec 64) (pk : PublicKey) :
    BoxSliceRegsOwn block ptrReg lenReg pk.serialize ⊢
      ⌜ptrReg ≠ 0#64 ∧ ptrReg.toNat + 33 ≤ 2 ^ 64 ∧ lenReg = 33#64 ∧ pk.serialize.length = 33⌝ ∗
      ptsTo ptrReg .full pk.serialize ∗ block ptrReg 33 := by
  have h33 : pk.serialize.length = 33 := by simp [PublicKey.serialize, pk.bytes.toList_length]
  unfold BoxSliceRegsOwn; rw [h33]; simp only [show (33 : Nat) ≠ 0 by decide, ↓reduceIte]
  exact pure_sepConj_elim_left fun ⟨_, hnz, hbnd, hlen⟩ => pure_sepConj_intro_left ⟨hnz, hbnd, hlen, trivial⟩ Entails.rfl

/-- Unpacks `LocalIkResultOwn (.ok ik)` directly into raw byte fields. -/
theorem open_local_ik_ok (block : BitVec 64 → Nat → SepProp) (p : BitVec 64) (ik : IdentityKey) :
    LocalIkResultOwn block p .full (.ok ik) ⊢
      ∃ₛ pad23 : List (BitVec 8),
        ⌜pad23.length = 23⌝ ∗
        ptsToU8 p .full 0#8 ∗ ptsTo (p + 1#64) .full ik.publicKey.bytes.toList ∗
        ptsTo (p + 33#64) .full pad23 := by
  unfold LocalIkResultOwn IdentityKeyAt PublicKeyAt
  refine sepExists_elim fun pad => pure_sepConj_elim_left fun ⟨_, h23⟩ => ?_
  refine Entails.trans (by sep_perm : _ ⊢ ⌜(p + 1#64).toNat + 32 ≤ 2 ^ 64⌝ ∗ _) (pure_sepConj_elim_left fun _ => ?_)
  refine Entails.trans ?_ (sepExists_intro _ pad)
  exact pure_sepConj_intro_left h23 (by sep_perm)

/-- Unpacks `RemoteIkResultOwn (.ok (some ik))` directly into raw byte fields. -/
theorem open_remote_ik_ok (block : BitVec 64 → Nat → SepProp) (p : BitVec 64) (ik : IdentityKey) :
    RemoteIkResultOwn block p .full (.ok (some ik)) ⊢
      ∃ₛ pad22 : List (BitVec 8),
        ⌜pad22.length = 22⌝ ∗
        ptsToU8 p .full 0#8 ∗ ptsToU8 (p + 1#64) .full 1#8 ∗
        ptsTo (p + 2#64) .full ik.publicKey.bytes.toList ∗ ptsTo (p + 34#64) .full pad22 := by
  unfold RemoteIkResultOwn IdentityKeyAt PublicKeyAt
  refine sepExists_elim fun pad => pure_sepConj_elim_left fun ⟨_, h22⟩ => ?_
  refine Entails.trans (by sep_perm : _ ⊢ ⌜(p + 2#64).toNat + 32 ≤ 2 ^ 64⌝ ∗ _) (pure_sepConj_elim_left fun _ => ?_)
  refine Entails.trans ?_ (sepExists_intro _ pad)
  exact pure_sepConj_intro_left h22 (by sep_perm)

private theorem reloc_optVecU8 (block : BitVec 64 → Nat → SepProp) (dq : Dfrac)
    (opt : Option (List (BitVec 8))) :
    RelocAt (fun p => OptVecU8Own block p dq opt) dq 24 := by
  cases opt with
  | none =>
    intro src dst hdst; unfold OptVecU8Own
    refine sepExists_elim fun tail => pure_sepConj_elim_left fun ⟨_, ht⟩ => ?_
    have hall := reloc_pair (reloc_ptsTo dq (leBytes64 vecNoneNicheWord)) (reloc_ptsTo_len dq ht) src dst hdst
    dsimp only at hall
    refine Entails.trans hall (sepExists_mono fun raw => sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_)))
    refine Entails.trans (sepImp_mp _ _) (Entails.trans ?_ (sepExists_intro _ tail))
    rw [pure_eq_emp ⟨hdst, ht⟩, emp_sepConj]; exact Entails.rfl
  | some bs => exact reloc_vecU8 block dq bs

/-- Exposes `RustVecU8Own` for a borrowed read-only slice + later deallocation. -/
theorem expose_vecU8_for_borrow (block : BitVec 64 → Nat → SepProp)
    (hdrPtr : BitVec 64) (bs : List (BitVec 8)) :
    RustVecU8Own block hdrPtr .full bs ⊢
      ∃ₛ (cap : Nat) (bp : BitVec 64),
        ⌜bs.length ≤ cap ∧ cap < 2 ^ 63 ∧ bp ≠ 0#64 ∧ bp.toNat + cap ≤ 2 ^ 64 ∧
          bs.length < 2 ^ 63 ∧ bp.toNat + bs.length ≤ 2 ^ 64⌝ ∗
        ptsToU64 hdrPtr .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (hdrPtr + 8#64) .full bp ∗
        ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
        ptsTo bp .full bs ∗
        (if cap = 0 then emp
         else ptsToUninit (bp + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bp cap) := by
  dsimp only [RustVecU8Own]
  refine sepExists_elim fun cap => sepExists_elim fun bp =>
    pure_sepConj_elim_left fun ⟨_, hle, hc63, hne, hbnd⟩ => ?_
  refine Entails.trans ?_ (sepExists_intro _ cap)
  refine Entails.trans ?_ (sepExists_intro _ bp)
  rw [pure_eq_emp ⟨hle, hc63, hne, hbnd, by omega, by omega⟩, emp_sepConj]
  by_cases hc0 : cap = 0
  · subst hc0; rw [List.eq_nil_of_length_eq_zero (by omega : bs.length = 0)]; simp [ptsTo_nil]; sep_perm
  · simp only [hc0, ↓reduceIte]; sep_perm

/-- Unpacks `CreateChainResultOwn (.ok (rkBs, ck))` directly into split words for `sym_steps`. -/
theorem open_c1_split (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (rkBs : List (BitVec 8)) (ck : ChainKey) :
    CreateChainResultOwn block p .full (.ok (rkBs, ck)) ⊢
      ⌜p.toNat + 72 ≤ 2 ^ 64 ∧ rkBs.length = 32⌝ ∗
      ptsToU32 p .full 0#32 ∗ ptsToU32 (p + 4#64) .full (word32OfBytesLE rkBs 0) ∗
      ptsToU64 (p + 8#64) .full (word64OfBytesLE (rkBs.drop 4) 0) ∗
      ptsToU128 (p + 16#64) .full (word128OfBytesLE (rkBs.drop 12) 0) ∗
      ptsToU32 (p + 32#64) .full (word32OfBytesLE (rkBs.drop 28) 0) ∗
      ptsToU128 (p + 36#64) .full (word128OfBytesLE (keyToBytes32 ck.key ++ leBytes32 ck.index) 0) ∗
      ptsToU32 (p + 52#64) .full (word32OfBytesLE ((keyToBytes32 ck.key ++ leBytes32 ck.index).drop 16) 0) ∗
      ptsToU128 (p + 56#64) .full (word128OfBytesLE ((keyToBytes32 ck.key ++ leBytes32 ck.index).drop 20) 0) := by
  unfold CreateChainResultOwn; dsimp only
  refine pure_sepConj_elim_left fun ⟨h72, hrk⟩ => ?_
  rw [split_ptsTo32_4_8_16_4 (p + 4#64) .full hrk, chainKeyAt_eq_ptsTo36 (p + 36#64) .full ck]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine Entails.trans (by sep_perm : _ ⊢ ⌜(p + 36#64).toNat + 36 ≤ 2 ^ 64⌝ ∗ _) (pure_sepConj_elim_left fun _ => ?_)
  rw [split_ptsTo36_16_4_16 (p + 36#64) .full (by simp [keyToBytes32, leBytes32])]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  exact pure_sepConj_intro_left ⟨h72, hrk⟩ (by sep_perm)

/-- Unpacks `ConsumeMessageKeyResultOwn (.ok (.seed g))` directly into word-split `mkgRaw88` + repack wand. -/
theorem open_cmk_ok_split88 (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (g : MessageKeyGenerator) :
    ConsumeMessageKeyResultOwn block p .full (.ok (.seed g)) ⊢
      ∃ₛ mkgRaw88 : List (BitVec 8),
        ⌜mkgRaw88.length = 88 ∧ word32OfBytesLE mkgRaw88 0 = 1#32⌝ ∗
        MkgSplit88At p mkgRaw88 ∗
        (ptsTo p .full mkgRaw88 -∗ MessageKeyGenValOwn block p .full (.seed g)) := by
  unfold ConsumeMessageKeyResultOwn; dsimp only; unfold MessageKeyGenValOwn
  refine sepExists_elim fun pad4 => sepExists_elim fun tail52 =>
    pure_sepConj_elim_left fun ⟨hal, hbnd, hp4, ht52⟩ => ?_
  have hrest := reloc_pair
    (reloc_pair (reloc_pair (reloc_ptsTo_len .full hp4) (reloc_vecU8 block .full g.seed))
      (reloc_ptsTo_len .full (AtomSep.Pure.leBytes32_length g.counter)))
    (reloc_ptsTo_len .full ht52) (p + 4#64) (p + 4#64) (by bv_omega)
  dsimp only at hrest; simp only [Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd] at hrest
  refine Entails.trans (by dsimp only [ptsToU32]; sep_perm) (Entails.trans (sepConj_mono_right (ptsToU32 p .full 1#32) hrest) ?_)
  rw [AtomSep.sepExists_sepConj_right]; refine sepExists_elim fun rest84 => ?_
  refine Entails.trans (by sep_perm :
    _ ⊢ ⌜rest84.length = 84⌝ ∗ ptsToU32 p .full 1#32 ∗ ptsTo (p + 4#64) .full rest84 ∗ _)
    (pure_sepConj_elim_left fun h84 => ?_)
  let raw88 := leBytes32 1#32 ++ rest84
  have hlen : raw88.length = 88 := by simp [raw88, h84]
  have hw0 : word32OfBytesLE raw88 0 = 1#32 := by simp [raw88]
  have happ : (ptsToU32 p .full 1#32 ∗ ptsTo (p + 4#64) .full rest84) = ptsTo p .full raw88 :=
    ptsTo_chain_append (k := 4) rfl (by simp [h84])
  refine Entails.trans ?_ (sepExists_intro _ raw88)
  refine pure_sepConj_intro_left ⟨hlen, hw0⟩ ?_
  rw [← sepConj_assoc, happ, ← split_ptsTo88 p hlen hw0]
  refine sepConj_mono_right _ (sepImp_intro ?_)
  rw [← happ]
  refine Entails.trans (by sep_perm : _ ⊢ ptsToU32 p .full 1#32 ∗ (ptsTo (p + 4#64) .full rest84 ∗ _)) ?_
  rw [pure_eq_emp h84, emp_sepConj]
  refine Entails.trans (sepConj_mono_right _ (Entails.trans (Entails.of_eq (AtomSep.sepConj_comm _ _)) (sepImp_mp _ _))) ?_
  refine Entails.trans ?_ (sepExists_intro _ pad4)
  refine Entails.trans ?_ (sepExists_intro _ tail52)
  rw [pure_eq_emp ⟨hal, hbnd, hp4, ht52⟩, emp_sepConj]; sep_perm

/-- Unpacks `SpqrRecvResultOwn (.ok spqrOut)` with `spqrPtr/len` pair and relocated `OptVecU8Own`. -/
theorem open_spqr_recv_ok (block : BitVec 64 → Nat → SepProp) (p optDst : BitVec 64)
    (spqrOut : Recv) (hopt : optDst.toNat + 24 ≤ 2 ^ 64) :
    SpqrRecvResultOwn block p .full (.ok spqrOut) ⊢
      ∃ₛ (spqrCap : Nat) (spqrPtr : BitVec 64) (optRaw24 : List (BitVec 8)),
        ⌜spqrOut.state.length ≤ spqrCap ∧ spqrCap < 2 ^ 63 ∧ spqrPtr ≠ 0#64 ∧
         spqrPtr.toNat + spqrCap ≤ 2 ^ 64 ∧ optRaw24.length = 24⌝ ∗
        ptsToU64 p .full (BitVec.ofNat 64 spqrCap) ∗
        ptsTo (p + 8#64) .full (leBytes64 spqrPtr ++ leBytes64 (BitVec.ofNat 64 spqrOut.state.length)) ∗
        ptsToU128 (p + 24#64) .full (word128OfBytesLE optRaw24 0) ∗
        ptsToU64 (p + 40#64) .full (word64OfBytesLE (optRaw24.drop 16) 0) ∗
        (ptsTo optDst .full optRaw24 -∗ OptVecU8Own block optDst .full spqrOut.key) ∗
        VecU8BufAt block spqrPtr spqrCap spqrOut.state := by
  unfold SpqrRecvResultOwn; dsimp only; unfold RustVecU8Own
  refine pure_sepConj_elim_left fun _ => ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun cap => ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun ptr => ?_
  refine Entails.trans (by simp only [↓reduceIte]; sep_perm :
    _ ⊢ ⌜p.toNat + 24 ≤ 2 ^ 64 ∧ spqrOut.state.length ≤ cap ∧ cap < 2 ^ 63 ∧ ptr ≠ 0#64 ∧
         ptr.toNat + cap ≤ 2 ^ 64⌝ ∗ OptVecU8Own block (p + 24#64) .full spqrOut.key ∗ _)
    (pure_sepConj_elim_left fun ⟨_, hle, hc63, hnz, hbnd⟩ => ?_)
  refine Entails.trans (sepConj_mono_left _ (reloc_optVecU8 block .full spqrOut.key (p + 24#64) optDst hopt)) ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun opt24 => ?_
  refine Entails.trans (by sep_perm : _ ⊢ ⌜opt24.length = 24⌝ ∗ _) (pure_sepConj_elim_left fun h24 => ?_)
  refine Entails.trans ?_ (sepExists_intro _ cap)
  refine Entails.trans ?_ (sepExists_intro _ ptr)
  refine Entails.trans ?_ (sepExists_intro _ opt24)
  refine pure_sepConj_intro_left ⟨hle, hc63, hnz, hbnd, h24⟩ ?_
  rw [ptsTo_pair64_eq (p + 8#64) .full ptr (BitVec.ofNat 64 spqrOut.state.length),
      split_ptsTo24_Q_u64 (p + 24#64) h24]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm

/-- Exposes `sm.ciphertext` + combined 16B header pair from `SignalMessageOwn` with a 1-step repack wand. -/
theorem open_sm_ct_pair (block : BitVec 64 → Nat → SepProp) (smPtr : BitVec 64)
    (dqSm : Dfrac) (sm : SignalMessage) (smAddrs : Option (List (BitVec 8))) :
    SignalMessageOwn block smPtr dqSm sm smAddrs ⊢
      ∃ₛ ctPtr : BitVec 64,
        ⌜sm.ciphertext.length < 2 ^ 63 ∧ ctPtr ≠ 0#64 ∧ ctPtr.toNat + sm.ciphertext.length < 2 ^ 64⌝ ∗
        ptsTo (smPtr + 0x18#64) dqSm (leBytes64 ctPtr ++ leBytes64 (BitVec.ofNat 64 sm.ciphertext.length)) ∗
        ptsTo ctPtr dqSm sm.ciphertext ∗
        ((ptsTo (smPtr + 0x18#64) dqSm (leBytes64 ctPtr ++ leBytes64 (BitVec.ofNat 64 sm.ciphertext.length)) ∗
          ptsTo ctPtr dqSm sm.ciphertext) -∗ SignalMessageOwn block smPtr dqSm sm smAddrs) := by
  unfold SignalMessageOwn
  refine sepExists_elim fun pad7 => pure_sepConj_elim_left fun ⟨h120, h7⟩ => ?_
  refine Entails.trans (by sep_perm : _ ⊢ RustBoxSliceOwn block (smPtr + 0x18#64) dqSm sm.ciphertext ∗ _) ?_
  have hbox_unfold : RustBoxSliceOwn block (smPtr + 0x18#64) dqSm sm.ciphertext ⊢
      ∃ₛ ctPtr : BitVec 64,
        ⌜(smPtr + 0x18#64).toNat + 16 ≤ 2 ^ 64 ∧ sm.ciphertext.length < 2 ^ 63 ∧ ctPtr ≠ 0#64 ∧
         ctPtr.toNat + sm.ciphertext.length ≤ 2 ^ 64⌝ ∗
        ptsToU64 (smPtr + 0x18#64) dqSm ctPtr ∗
        ptsToU64 (smPtr + 0x18#64 + 8#64) dqSm (BitVec.ofNat 64 sm.ciphertext.length) ∗
        (if sm.ciphertext.length = 0 then emp
         else ptsTo ctPtr dqSm sm.ciphertext ∗ (if dqSm = .full then block ctPtr sm.ciphertext.length else emp)) := by
    unfold RustBoxSliceOwn; exact Entails.rfl
  refine Entails.trans (sepConj_mono_left _ hbox_unfold) ?_
  rw [AtomSep.sepExists_sepConj_left]
  refine sepExists_elim fun ctPtr => ?_; rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨h16, h63, hnz, hbnd⟩ => ?_
  have hct0 : (if sm.ciphertext.length = 0 then emp
      else ptsTo ctPtr dqSm sm.ciphertext ∗ (if dqSm = .full then block ctPtr sm.ciphertext.length else emp)) =
      (ptsTo ctPtr dqSm sm.ciphertext ∗
        (if sm.ciphertext.length = 0 then emp else if dqSm = .full then block ctPtr sm.ciphertext.length else emp)) := by
    by_cases h0 : sm.ciphertext.length = 0
    · rw [List.length_eq_zero_iff.mp h0]; simp [ptsTo_nil]
    · simp [h0]
  rw [hct0]
  have hlt : ptsTo ctPtr dqSm sm.ciphertext ⊢ ⌜ctPtr.toNat + sm.ciphertext.length < 2 ^ 64⌝ ∗ ptsTo ctPtr dqSm sm.ciphertext := by
    by_cases h0 : sm.ciphertext = []
    · rw [h0]; exact pure_sepConj_intro_left (by simpa using ctPtr.isLt) Entails.rfl
    · refine Entails.trans (extract_pers (ptsTo_va_bound h0)) (pure_sepConj_elim_left fun hva => ?_)
      have : Arm64.USER_VA_LIMIT < 2 ^ 64 := by decide
      exact pure_sepConj_intro_left (by omega) Entails.rfl
  refine Entails.trans (by sep_perm : _ ⊢ ptsTo ctPtr dqSm sm.ciphertext ∗ _)
    (Entails.trans (sepConj_mono_left _ hlt)
      (Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (pure_sepConj_elim_left fun hstrict => ?_)))
  have hpair := ptsTo_pair64_eq (smPtr + 0x18#64) dqSm ctPtr (BitVec.ofNat 64 sm.ciphertext.length)
  refine Entails.trans ?_ (sepExists_intro _ ctPtr)
  refine pure_sepConj_intro_left ⟨h63, hnz, hstrict⟩ ?_
  refine Entails.trans (by rw [hpair]; sep_perm)
    (sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_)))
  refine Entails.trans ?_ (sepExists_intro _ pad7)
  refine pure_sepConj_intro_left ⟨h120, h7⟩ ?_
  have hbox_pack :
      (ptsToU64 (smPtr + 0x18#64) dqSm ctPtr ∗
       ptsToU64 (smPtr + 0x18#64 + 8#64) dqSm (BitVec.ofNat 64 sm.ciphertext.length) ∗
       ptsTo ctPtr dqSm sm.ciphertext ∗
       (if sm.ciphertext.length = 0 then emp
        else if dqSm = .full then block ctPtr sm.ciphertext.length else emp)) ⊢
        RustBoxSliceOwn block (smPtr + 0x18#64) dqSm sm.ciphertext := by
    unfold RustBoxSliceOwn; refine Entails.trans ?_ (sepExists_intro _ ctPtr)
    rw [pure_eq_emp ⟨h16, h63, hnz, hbnd⟩, emp_sepConj, hct0]; sep_perm
  refine Entails.trans (by rw [hpair]; sep_perm) (sepConj_mono_right _ (sepConj_mono_left _ hbox_pack))

/-- Opens `AesCbcDecResultOwn` (when `aesCbcDecrypt = some pt`) together with `outPtr.toNat + ct.length ≤ 2 ^ 64`. -/
theorem open_aes_ok (pl : LinkPlacement) (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (ck iv ct pt : List (BitVec 8)) (hct63 : ct.length < 2 ^ 63)
    (haes : aesCbcDecrypt aes256Dec (bytesToKey ck) (bytesToBlock iv) ct = some pt) :
    AesCbcDecResultOwn pl block p ck iv ct ⊢
      ∃ₛ outPtr : BitVec 64,
        ⌜outPtr ≠ 0#64 ∧ pt.length < ct.length ∧ outPtr.toNat + ct.length ≤ 2 ^ 64⌝ ∗
        ptsToU64 p .full (BitVec.ofNat 64 ct.length) ∗ ptsToU64 (p + 8#64) .full outPtr ∗
        ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 pt.length) ∗
        block outPtr ct.length ∗ ptsTo outPtr .full pt ∗
        ptsToUninit (outPtr + BitVec.ofNat 64 pt.length) (ct.length - pt.length) := by
  unfold AesCbcDecResultOwn; rw [haes]; dsimp only
  have hlim : Arm64.USER_VA_LIMIT < 2 ^ 64 := by decide
  refine sepExists_elim fun outPtr => pure_sepConj_elim_left fun ⟨hnz, hlt⟩ => ?_
  refine Entails.trans (by sep_perm :
      _ ⊢ ptsToUninit (outPtr + BitVec.ofNat 64 pt.length) (ct.length - pt.length) ∗ _)
    (Entails.trans (sepConj_mono_left _ (extract_pers (ptsToUninit_va_bound (by omega))))
      (Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (pure_sepConj_elim_left fun hu => ?_)))
  cases pt with
  | nil =>
    refine Entails.trans ?_ (sepExists_intro _ outPtr)
    exact pure_sepConj_intro_left ⟨hnz, hlt, by simp only [List.length_nil, BitVec.add_zero, Nat.sub_zero] at hu; omega⟩ (by sep_perm)
  | cons b bs =>
    refine Entails.trans (by sep_perm : _ ⊢ ptsTo outPtr .full (b :: bs) ∗ _)
      (Entails.trans (sepConj_mono_left _ (extract_pers (ptsTo_va_bound (List.cons_ne_nil b bs))))
        (Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (pure_sepConj_elim_left fun hp => ?_)))
    have hadd : (outPtr + BitVec.ofNat 64 (b :: bs).length).toNat = outPtr.toNat + (b :: bs).length := by
      rw [BitVec.toNat_add, ofNat64_toNat (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hadd] at hu
    refine Entails.trans ?_ (sepExists_intro _ outPtr)
    exact pure_sepConj_intro_left ⟨hnz, hlt, by omega⟩ (by sep_perm)

/-- Materializes `[sretPtr+32..47]` and packs `PollReadyVecResultOwn` from the `u128` AES header. -/
theorem reaches_pack_pollReady_from_u128 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (block : BitVec 64 → Nat → SepProp)
    (sretPtr outPtr : BitVec 64) (cap : Nat) (pt : List (BitVec 8))
    (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64) (hle : pt.length ≤ cap)
    (hcap63 : cap < 2 ^ 63) (hcap_ne : cap ≠ 0)
    (hout_ne : outPtr ≠ 0#64) (hout_bnd : outPtr.toNat + cap ≤ 2 ^ 64)
    {post : BitVec 64 → SepProp}
    (hperm : P ⊢
      (ptsToU64 sretPtr .full resultOkNeg2Word ∗
       ptsToU128 (sretPtr + 8#64) .full (outPtr ++ BitVec.ofNat 64 cap) ∗
       ptsToU64 (sretPtr + 24#64) .full (BitVec.ofNat 64 pt.length) ∗
       ptsToUninit (sretPtr + 32#64) 16 ∗
       block outPtr cap ∗ ptsTo outPtr .full pt ∗
       ptsToUninit (outPtr + BitVec.ofNat 64 pt.length) (cap - pt.length)) ∗ R)
    (hk : Reaches onExit pc (PollReadyVecResultOwn block sretPtr (some pt) ∗ R) post) :
    Reaches onExit pc P post := by
  have hs8 := (ptsToU64_pair_u128 (sretPtr + 8#64) (BitVec.ofNat 64 cap) outPtr).symm
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hs8
  refine reaches_mat_uninit (sretPtr + 32#64) 16 (Entails.trans hperm (by sep_perm)) fun srTail hsrTail => ?_
  have hv := pack_rustVecU8 block (sretPtr + 8#64) outPtr cap pt (by bv_omega) hle hcap63 hout_ne hout_bnd
  dsimp only [VecU8BufAt] at hv; simp only [hcap_ne, ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd] at hv
  have hpoll : (ptsToU64 sretPtr .full resultOkNeg2Word ∗
      ptsToU64 (sretPtr + 8#64) .full (BitVec.ofNat 64 cap) ∗
      ptsToU64 (sretPtr + 16#64) .full outPtr ∗
      ptsToU64 (sretPtr + 24#64) .full (BitVec.ofNat 64 pt.length) ∗
      ptsTo (sretPtr + 32#64) .full srTail ∗ block outPtr cap ∗ ptsTo outPtr .full pt ∗
      ptsToUninit (outPtr + BitVec.ofNat 64 pt.length) (cap - pt.length)) ⊢
      PollReadyVecResultOwn block sretPtr (some pt) := by
    unfold PollReadyVecResultOwn; dsimp only [ResultNeg2AnyErrOwn]
    refine Entails.trans ?_ (sepExists_intro _ srTail)
    rw [pure_eq_emp ⟨hsret48, hsrTail⟩, emp_sepConj]
    exact Entails.trans (by sep_perm) (sepConj_mono_right _ (sepConj_mono_left _ hv))
  refine Reaches.mono_pre (Entails.trans ?_ (sepConj_mono_left R hpoll)) hk
  rw [hs8]; sep_perm

/-- Destination-independent relocation (for `RawVec<Chain>::grow_one`). -/
private def IndepReloc (P : BitVec 64 → SepProp) (n : Nat) : Prop :=
  ∀ src : BitVec 64, P src ⊢ ∃ₛ (bs : List (BitVec 8)) (B : SepProp),
    ⌜bs.length = n ∧ ∀ dst : BitVec 64, dst.toNat + n ≤ 2 ^ 64 → (ptsTo dst .full bs ∗ B ⊢ P dst)⌝ ∗
    ptsTo src .full bs ∗ B

private theorem ireloc_ptsTo (bs : List (BitVec 8)) : IndepReloc (fun p => ptsTo p .full bs) bs.length := by
  intro src
  refine Entails.trans ?_ (sepExists_intro _ bs)
  refine Entails.trans ?_ (sepExists_intro _ emp)
  rw [pure_eq_emp ⟨rfl, fun _ _ => by rw [sepConj_emp]; exact Entails.rfl⟩, emp_sepConj, sepConj_emp]
  exact Entails.rfl

private theorem ireloc_congr {n : Nat} {P Q : BitVec 64 → SepProp}
    (heq : ∀ p, P p = Q p) (h : IndepReloc P n) : IndepReloc Q n := fun src =>
  heq src ▸ Entails.trans (h src) (sepExists_mono fun _ => sepExists_mono fun _ =>
    pure_sepConj_elim_left fun ⟨hl, hr⟩ => pure_sepConj_intro_left ⟨hl, fun d hd => heq d ▸ hr d hd⟩ Entails.rfl)

private theorem ireloc_guard {n : Nat} {P : BitVec 64 → SepProp} (φ : Prop) (h : φ → IndepReloc P n) :
    IndepReloc (fun p => ⌜p.toNat + n ≤ 2 ^ 64 ∧ φ⌝ ∗ P p) n := fun src =>
  pure_sepConj_elim_left fun ⟨_, hφ⟩ => Entails.trans (h hφ src)
    (sepExists_mono fun _ => sepExists_mono fun _ => pure_sepConj_elim_left fun ⟨hl, hr⟩ =>
      pure_sepConj_intro_left ⟨hl, fun d hd => pure_sepConj_intro_left ⟨hd, hφ⟩ (hr d hd)⟩ Entails.rfl)

private theorem ireloc_exists {α : Sort _} {n : Nat} {F : α → BitVec 64 → SepProp}
    (h : ∀ x, IndepReloc (F x) n) : IndepReloc (fun p => ∃ₛ x, F x p) n := fun src =>
  sepExists_elim fun x => Entails.trans (h x src)
    (sepExists_mono fun _ => sepExists_mono fun _ => pure_sepConj_elim_left fun ⟨hl, hr⟩ =>
      pure_sepConj_intro_left ⟨hl, fun d hd => Entails.trans (hr d hd) (sepExists_intro (fun y => F y d) x)⟩ Entails.rfl)

private theorem ireloc_pair {n1 n2 : Nat} {P1 P2 : BitVec 64 → SepProp}
    (hsum : n1 + n2 ≤ 2 ^ 64) (h1 : IndepReloc P1 n1) (h2 : IndepReloc P2 n2) :
    IndepReloc (fun p => P1 p ∗ P2 (p + BitVec.ofNat 64 n1)) (n1 + n2) := by
  intro src; dsimp only
  refine Entails.trans (sepConj_mono_left _ (h1 src))
    (Entails.trans (sepConj_mono_right _ (h2 (src + BitVec.ofNat 64 n1))) ?_)
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun bs1 => ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun B1 => ?_
  rw [AtomSep.sepExists_sepConj_right]; refine sepExists_elim fun bs2 => ?_
  rw [AtomSep.sepExists_sepConj_right]; refine sepExists_elim fun B2 => ?_
  have hp0 : ∀ (φ1 φ2 : Prop) (A1 A2 S1 S2 : SepProp),
      ((⌜φ1⌝ ∗ A1 ∗ S1) ∗ (⌜φ2⌝ ∗ A2 ∗ S2)) = (⌜φ1⌝ ∗ ⌜φ2⌝ ∗ (A1 ∗ A2) ∗ (S1 ∗ S2)) := by intros; sep_perm
  rw [hp0]
  refine pure_sepConj_elim_left fun ⟨hl1, hr1⟩ => pure_sepConj_elim_left fun ⟨hl2, hr2⟩ => ?_
  have hsum_eq : ∀ p : BitVec 64, (ptsTo p .full bs1 ∗ ptsTo (p + BitVec.ofNat 64 n1) .full bs2) =
      ptsTo p .full (bs1 ++ bs2) := fun p => ptsTo_chain_append hl1 (by omega)
  refine Entails.trans ?_ (sepExists_intro _ (bs1 ++ bs2))
  refine Entails.trans ?_ (sepExists_intro _ (B1 ∗ B2))
  rw [hsum_eq src]
  refine pure_sepConj_intro_left ⟨by simp [hl1, hl2], fun dst hd => ?_⟩ Entails.rfl
  have hdst2 : (dst + BitVec.ofNat 64 n1).toNat + n2 ≤ 2 ^ 64 := by
    by_cases hn2 : n2 = 0
    · subst hn2; simp only [Nat.add_zero]; exact Nat.le_of_lt (dst + BitVec.ofNat 64 n1).isLt
    · rw [BitVec.toNat_add, ofNat64_toNat (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  rw [← hsum_eq dst]
  exact Entails.trans (by sep_perm)
    (Entails.trans (sepConj_mono_left _ (hr1 dst (by omega))) (sepConj_mono_right _ (hr2 _ hdst2)))

private theorem ireloc_hdr24_frame (w0 w1 w2 : BitVec 64) (φ : Prop) (H : SepProp) :
    IndepReloc (fun p => ⌜p.toNat + 24 ≤ 2 ^ 64 ∧ φ⌝ ∗
      ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1 ∗ ptsToU64 (p + 16#64) .full w2 ∗ H) 24 := by
  have h24 : IndepReloc (fun p => ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1 ∗
      ptsToU64 (p + 16#64) .full w2) 24 :=
    ireloc_congr (fun _ => by simp [ptsToU64, sepConj_assoc])
      (ireloc_pair (by simp)
        (ireloc_pair (by simp) (ireloc_ptsTo (leBytes64 w0)) (ireloc_ptsTo (leBytes64 w1)))
        (ireloc_ptsTo (leBytes64 w2)))
  have hfr : IndepReloc (fun p => (ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1 ∗
      ptsToU64 (p + 16#64) .full w2) ∗ H) 24 := fun src => by
    refine Entails.trans (sepConj_mono_left H (h24 src)) ?_
    rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun bs => ?_
    rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun B => ?_
    rw [sepConj_assoc, sepConj_assoc]
    refine pure_sepConj_elim_left fun ⟨hl, hr⟩ => Entails.trans ?_ (sepExists_intro _ bs)
    refine Entails.trans ?_ (sepExists_intro _ (B ∗ H))
    exact pure_sepConj_intro_left ⟨hl, fun d hd => by rw [← sepConj_assoc]; exact sepConj_mono_left H (hr d hd)⟩ Entails.rfl
  exact ireloc_congr (fun _ => by simp only [sepConj_assoc]) (ireloc_guard φ fun _ => hfr)

private theorem ireloc_vecU8 (block : BitVec 64 → Nat → SepProp) (bs : List (BitVec 8)) :
    IndepReloc (fun p => RustVecU8Own block p .full bs) 24 :=
  ireloc_exists fun cap => ireloc_exists fun bp =>
    ireloc_hdr24_frame (BitVec.ofNat 64 cap) bp (BitVec.ofNat 64 bs.length) _ _

private theorem ireloc_optChainKey (block : BitVec 64 → Nat → SepProp) (opt : Option ProtoChainKeyData) :
    IndepReloc (fun p => OptProtoChainKeyOwn block p .full opt) 32 := by
  cases opt with
  | none =>
    exact ireloc_exists fun tail => ireloc_guard (tail.length = 24) fun hlen =>
      ireloc_pair (by simp) (ireloc_ptsTo (leBytes64 vecNoneNicheWord))
        (hlen ▸ ireloc_ptsTo tail : IndepReloc (fun q => ptsTo q .full tail) 24)
  | some ck =>
    exact ireloc_exists fun pad => ireloc_guard (pad.length = 4) fun hpad =>
      ireloc_congr (fun _ => by simp only [AtomSep.Pure.leBytes32_length, BitVec.add_assoc, BitVec.reduceAdd, ptsToU32])
        (ireloc_pair (by simp) (ireloc_vecU8 block ck.key)
          (ireloc_pair (by simp) (ireloc_ptsTo (leBytes32 ck.index))
            (hpad ▸ ireloc_ptsTo pad : IndepReloc (fun q => ptsTo q .full pad) 4)))

private theorem ireloc_protoChainSlice (block : BitVec 64 → Nat → SepProp)
    (chs : List ProtoChainData) (hbnd : 104 * chs.length ≤ 2 ^ 64) :
    IndepReloc (fun p => ProtoChainSliceOwn block p .full chs) (104 * chs.length) := by
  induction chs with
  | nil =>
    intro src; dsimp only [ProtoChainSliceOwn, List.length_nil, Nat.mul_zero]
    refine Entails.trans ?_ (sepExists_intro _ [])
    refine Entails.trans ?_ (sepExists_intro _ emp)
    rw [pure_eq_emp ⟨rfl, fun _ _ => by rw [ptsTo_nil, emp_sepConj]; exact Entails.rfl⟩,
        emp_sepConj, ptsTo_nil, emp_sepConj]; exact Entails.rfl
  | cons ch rest ih =>
    simp only [List.length_cons] at hbnd ⊢
    rw [show 104 * (rest.length + 1) = 104 + 104 * rest.length by omega]
    have hmk : IndepReloc (fun p => VecProtoMessageKeyOwn block p .full ch.messageKeys) 24 :=
      ireloc_exists fun cap => ireloc_exists fun bp =>
        ireloc_hdr24_frame (BitVec.ofNat 64 cap) bp (BitVec.ofNat 64 ch.messageKeys.length) _ _
    have hch : IndepReloc (fun p => ProtoChainOwn block p .full ch) 104 :=
      ireloc_congr (fun _ => by
          simp only [ProtoChainOwn, Nat.reduceAdd, and_true, sepConj_assoc])
        (ireloc_guard True fun _ =>
          ireloc_pair (by decide)
            (ireloc_pair (by decide)
              (ireloc_pair (by decide) (ireloc_vecU8 block ch.senderRatchetKey)
                (ireloc_vecU8 block ch.senderRatchetKeyPrivate))
              hmk)
            (ireloc_optChainKey block ch.chainKey))
    exact ireloc_pair (by omega) hch (ih (by omega))

/-- Exposes a `VecProtoChainOwn` buffer (empty or non-empty) in the exact `grow_one_chain_ok` precondition shape. -/
theorem expose_protoChainSlice_for_grow (block : BitVec 64 → Nat → SepProp)
    (rcBuf : BitVec 64) (rcCap : Nat) (chs : List ProtoChainData)
    (hle : chs.length ≤ rcCap) (h104 : 104 * rcCap < 2 ^ 63) :
    RcSliceBufAt block rcBuf rcCap chs ⊢
      ∃ₛ (usedBytes : List (BitVec 8)) (B : SepProp),
        ⌜usedBytes.length = 104 * chs.length ∧
         ∀ dst : BitVec 64, dst.toNat + 104 * chs.length ≤ 2 ^ 64 →
           (ptsTo dst .full usedBytes ∗ B ⊢ ProtoChainSliceOwn block dst .full chs)⌝ ∗
        (if rcCap = 0 then emp
         else ptsTo rcBuf .full usedBytes ∗
           ptsToUninit (rcBuf + BitVec.ofNat 64 usedBytes.length) (104 * rcCap - usedBytes.length) ∗
           block rcBuf (104 * rcCap)) ∗ B := by
  dsimp only [RcSliceBufAt]
  by_cases hc0 : rcCap = 0
  · have hnil : chs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil; simp only [hc0, ↓reduceIte, List.length_nil, Nat.mul_zero]
    refine Entails.trans ?_ (sepExists_intro _ [])
    refine Entails.trans ?_ (sepExists_intro _ emp)
    refine pure_sepConj_intro_left ⟨rfl, fun _ _ => by
      rw [ptsTo_nil, emp_sepConj]; unfold ProtoChainSliceOwn; exact Entails.rfl⟩ ?_
    rw [emp_sepConj]; exact Entails.rfl
  · simp only [hc0, ↓reduceIte]
    refine Entails.trans (sepConj_mono_left _ (ireloc_protoChainSlice block chs (by omega) rcBuf)) ?_
    rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun usedBytes => ?_
    rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun B => ?_
    rw [sepConj_assoc]
    refine pure_sepConj_elim_left fun ⟨hlen, hrep⟩ => Entails.trans ?_ (sepExists_intro _ usedBytes)
    refine Entails.trans ?_ (sepExists_intro _ B)
    rw [pure_eq_emp ⟨hlen, hrep⟩, emp_sepConj, hlen,
        show 104 * (rcCap - chs.length) = 104 * rcCap - 104 * chs.length by omega]
    sep_perm

/-! ## 3. Shared Stage Context (`TryDecryptIn`, `TryDecryptPost`, `TryDecryptExt`, Epilogue) -/

/-- Immutable caller arguments and invariants carried across every `try_decrypt_with_state` stage. -/
structure TryDecryptIn {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) where
  rb0 : MachineRegs
  sretPtr : BitVec 64
  statePtr : BitVec 64
  senderPtr : BitVec 64
  receiverPtr : BitVec 64
  smPtr : BitVec 64
  dqS : Dfrac
  dqR : Dfrac
  dqSm : Dfrac
  dqTape : Dfrac
  sd : ProtoSessionData
  sdAfter : ProtoSessionData
  sm : SignalMessage
  smAddrs : Option (List (BitVec 8))
  senderName : List (BitVec 8)
  senderDev32 : BitVec 32
  recipientName : List (BitVec 8)
  recipientDev32 : BitVec 32
  pt : List (BitVec 8)
  physAvail : Nat
  slotsAvail : Nat
  hsp0_al : rb0.sp.toNat % 16 = 0
  hsp0_ge : tryDecryptStackNeed m synProtocolOps ≤ rb0.sp.toNat
  hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64
  hsender_nz : senderPtr ≠ 0#64
  hsm_nz : smPtr ≠ 0#64
  hsm_al : smPtr.toNat % 8 = 0
  hsm_addrs : smAddrs = sm.addresses
  hsname_le : senderName.length ≤ 1048576
  hser_s : (serviceIdParse uuidTryParse senderName).isSome
  hser_r : (serviceIdParse uuidTryParse recipientName).isSome
  hsm_ser_lo : 8 ≤ sm.serialized.length
  hsm_ser_hi : sm.serialized.length < 2 ^ 58
  hsm_pqr_le : sm.pqRatchet.length ≤ 2097152
  hsm_ct_max : sm.ciphertext.length ≤ MAX_MALLOC_REQ
  hmsg_mt : rb0.x5.truncate 8 = messageTypeByte .whisper

namespace TryDecryptIn

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {m : MallocngIface onExit pl}

noncomputable abbrev sd1 (I : TryDecryptIn m) : ProtoSessionData := synProtocolOps.trSessionAfter I.sd

abbrev serAddrs (I : TryDecryptIn m) : Option (List (BitVec 8)) :=
  serializeProtocolAddresses uuidTryParse I.senderName I.senderDev32 I.recipientName I.recipientDev32

abbrev fb (I : TryDecryptIn m) (sz : Nat) : BitVec 64 := I.rb0.sp - BitVec.ofNat 64 sz

theorem serAddrs_iff (I : TryDecryptIn m) : I.senderPtr = 0#64 ↔ I.serAddrs = none :=
  ⟨fun h => absurd h I.hsender_nz, fun h => by
    have hs := serializeProtocolAddresses_isSome I.senderDev32 I.recipientDev32 I.hser_s I.hser_r
    simp [h] at hs⟩

theorem msg_mt32 (I : TryDecryptIn m) : (I.rb0.x5.truncate 32).truncate 8 = messageTypeByte .whisper := by
  rw [show (I.rb0.x5.truncate 32).truncate 8 = I.rb0.x5.truncate 8 by bv_omega]; exact I.hmsg_mt

private theorem fb_toNat (I : TryDecryptIn m) {sz : Nat}
    (hsz : sz ≤ tryDecryptStackNeed m synProtocolOps) (hsz64 : sz < 2 ^ 64 := by decide) :
    (I.fb sz).toNat = I.rb0.sp.toNat - sz := by
  have hge := I.hsp0_ge
  rw [fb, BitVec.toNat_sub_of_le (by rw [BitVec.le_def, ofNat64_toNat hsz64]; omega), ofNat64_toNat hsz64]

private theorem fb_bnd (I : TryDecryptIn m) {sz : Nat}
    (hsz : sz ≤ tryDecryptStackNeed m synProtocolOps) (hsz64 : sz < 2 ^ 64 := by decide) :
    (I.fb sz).toNat + sz ≤ 2 ^ 64 := by
  have := I.fb_toNat hsz hsz64; have := I.rb0.sp.isLt; have := I.hsp0_ge; omega

theorem fb_mod16 (I : TryDecryptIn m) {sz : Nat}
    (hsz : sz ≤ tryDecryptStackNeed m synProtocolOps) (hsz16 : sz % 16 = 0 := by decide)
    (hsz64 : sz < 2 ^ 64 := by decide) :
    (I.fb sz).toNat % 16 = 0 := by
  have := I.fb_toNat hsz hsz64; have := I.hsp0_al; have := I.hsp0_ge; omega

theorem fb_add_bound (I : TryDecryptIn m) {sz : Nat} {fb : BitVec 64}
    (hsz : sz ≤ tryDecryptStackNeed m synProtocolOps) (off : BitVec 64) (n : Nat)
    (hfb : fb = I.fb sz := by rfl) (h : off.toNat + n ≤ sz := by decide)
    (hsz64 : sz < 2 ^ 64 := by decide) :
    (fb + off).toNat + n ≤ 2 ^ 64 := by
  subst hfb; rw [show off = BitVec.ofNat 64 off.toNat by bv_omega]
  exact bv64_add_bound (I.fb_bnd hsz hsz64) hsz64 h

private theorem fb_add_mod (I : TryDecryptIn m) {sz : Nat} {fb : BitVec 64}
    (hsz : sz ≤ tryDecryptStackNeed m synProtocolOps) (off : BitVec 64) (k : Nat)
    (hk : k ∣ 8) (hfb : fb = I.fb sz) (hoff : off.toNat < sz)
    (hmod : off.toNat % k = 0) (hsz16 : sz % 16 = 0) (hsz64 : sz < 2 ^ 64) :
    (fb + off).toNat % k = 0 := by
  subst hfb; rw [show off = BitVec.ofNat 64 off.toNat by bv_omega]
  exact bv64_add_mod_dvd hk (by have := I.fb_mod16 hsz hsz16 hsz64; omega)
    (I.fb_bnd hsz hsz64) hsz64 hoff hmod

theorem fb_add_mod8 (I : TryDecryptIn m) {sz : Nat} {fb : BitVec 64}
    (hsz : sz ≤ tryDecryptStackNeed m synProtocolOps) (off : BitVec 64)
    (hfb : fb = I.fb sz := by rfl) (hoff : off.toNat < sz := by decide)
    (h8 : off.toNat % 8 = 0 := by decide) (hsz16 : sz % 16 = 0 := by decide)
    (hsz64 : sz < 2 ^ 64 := by decide) : (fb + off).toNat % 8 = 0 :=
  I.fb_add_mod hsz off 8 (by decide) hfb hoff h8 hsz16 hsz64

theorem fb_add_mod4 (I : TryDecryptIn m) {sz : Nat} {fb : BitVec 64}
    (hsz : sz ≤ tryDecryptStackNeed m synProtocolOps) (off : BitVec 64)
    (hfb : fb = I.fb sz := by rfl) (hoff : off.toNat < sz := by decide)
    (h4 : off.toNat % 4 = 0 := by decide) (hsz16 : sz % 16 = 0 := by decide)
    (hsz64 : sz < 2 ^ 64 := by decide) : (fb + off).toNat % 4 = 0 :=
  I.fb_add_mod hsz off 4 (by decide) hfb hoff h4 hsz16 hsz64

theorem fb_add_nz (I : TryDecryptIn m) {sz : Nat} {fb : BitVec 64}
    (hsz : sz ≤ tryDecryptStackNeed m synProtocolOps) (off : BitVec 64)
    (hfb : fb = I.fb sz := by rfl) (hpos : 0 < off.toNat := by decide)
    (hoff : off.toNat < sz := by decide) (hsz64 : sz < 2 ^ 64 := by decide) :
    fb + off ≠ 0#64 := by
  subst hfb; rw [show off = BitVec.ofNat 64 off.toNat by bv_omega]
  exact bv64_add_nz (I.fb_bnd hsz hsz64) hsz64 hpos hoff

theorem fb_add_back (I : TryDecryptIn m) (sz : Nat) :
    I.fb sz + BitVec.ofNat 64 sz = I.rb0.sp := by dsimp only [fb]; bv_omega

/-- Bundled remaining heap budget & final postcondition adequacy for stage chaining. -/
abbrev hpOk (I : TryDecryptIn m) (needP needS pa sa : Nat) : Prop :=
  needP ≤ pa ∧ needS ≤ sa ∧
  I.physAvail - tryDecryptPhysCost synProtocolOps I.sm.ciphertext.length ≤ pa - needP ∧
  I.slotsAvail - tryDecryptSlotsCost synProtocolOps I.sm.ciphertext.length ≤ sa - needS

/-- Instantiates `CliExtProtocol.signal_msg_verify_mac_ok` for `I`'s addresses and message. -/
theorem verifyMacCall (I : TryDecryptIn m) {ctx : SepProp} [AtomSep.SepPersistent ctx]
    {pops : LibsignalBinary.Proofs.Cli.ExtDepsProtocol.CliProtocolModelOps} {abortPre : SepProp}
    (pext : LibsignalBinary.Proofs.Cli.ExtDepsProtocol.CliExtProtocol onExit pl ctx m
      realCrypto.F realPqxdhPrims.K pops abortPre)
    (hallow : pops.allowSignalMsgVerifyMac) (sretPtr remIkPtr locIkPtr macKeyPtr : BitVec 64)
    (remIk locIk : IdentityKey) (macKey : BitVec 256) (pa sa : Nat) :
    AtomSep.AbiCallOk onExit (pl.symAddr LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout.signalMessageVerifyMacSym) ctx
      (LibsignalBinary.Proofs.Cli.ExtDepsProtocol1.signalMessageVerifyMacSpec realCrypto.F m.Heap m.Block
        sretPtr I.smPtr I.senderPtr I.receiverPtr remIkPtr locIkPtr macKeyPtr I.dqSm .full .full .full
        I.sm I.smAddrs
        (ProtocolAddressOwn m.Block I.senderPtr I.dqS I.senderName I.senderDev32 ∗
         ProtocolAddressOwn m.Block I.receiverPtr I.dqR I.recipientName I.recipientDev32)
        I.serAddrs remIk locIk macKey pa sa pops.callPhys pops.callSlots pops.callStack pops.verifyMacEval) :=
  pext.signal_msg_verify_mac_ok hallow sretPtr I.smPtr I.senderPtr I.receiverPtr
    remIkPtr locIkPtr macKeyPtr I.dqSm .full .full .full I.sm I.smAddrs
    (ProtocolAddressOwn m.Block I.senderPtr I.dqS I.senderName I.senderDev32 ∗
     ProtocolAddressOwn m.Block I.receiverPtr I.dqR I.recipientName I.recipientDev32)
    I.serAddrs remIk locIk macKey pa sa
    (fun _ => ⟨I.dqS, I.dqR, I.senderName, I.recipientName, I.senderDev32, I.recipientDev32, rfl, rfl⟩)

end TryDecryptIn

/-- Callee-saved register spill block (`96 B`) at `fb + csOff`. -/
abbrev CalleeSavedStackAt (csOff fb : BitVec 64) (rb0 : MachineRegs) : SepProp :=
  ptsTo (fb + csOff) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
  ptsTo (fb + csOff + 16#64) .full (leBytes64 rb0.x28 ++ leBytes64 rb0.x27) ∗
  ptsTo (fb + csOff + 32#64) .full (leBytes64 rb0.x26 ++ leBytes64 rb0.x25) ∗
  ptsTo (fb + csOff + 48#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗
  ptsTo (fb + csOff + 64#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
  ptsTo (fb + csOff + 80#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19)

/-- Forgets `CalleeSavedStackAt` (`96 B`), merges with `ptsToUninit fb locals`, and frees `StackBelow`. -/
theorem reaches_free_stack_epilogue {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {pc : BitVec 64} {P R : SepProp}
    (I : TryDecryptIn m) (locals frame : Nat) (csOff : BitVec 64)
    (hloc : frame ≤ tryDecryptStackNeed m synProtocolOps) {post : BitVec 64 → SepProp}
    (hperm : P ⊢
      (StackBelow (I.fb frame) (tryDecryptStackNeed m synProtocolOps - frame) ∗
       ptsToUninit (I.fb frame) locals ∗ CalleeSavedStackAt csOff (I.fb frame) I.rb0) ∗ R)
    (hk : Reaches onExit pc (StackBelow I.rb0.sp (tryDecryptStackNeed m synProtocolOps) ∗ R) post)
    (hframe : frame = locals + 96 := by decide) (hcs : csOff = BitVec.ofNat 64 locals := by decide)
    (hloc64 : frame < 2 ^ 64 := by decide) :
    Reaches onExit pc P post := by
  subst hframe hcs; let fb := I.fb (locals + 96)
  have h16 : ∀ a b : BitVec 64, (leBytes64 a ++ leBytes64 b).length = 16 := fun _ _ => by simp [leBytes64]
  have h96 : CalleeSavedStackAt (BitVec.ofNat 64 locals) fb I.rb0 =
      ptsTo (fb + BitVec.ofNat 64 locals) .full
        ((leBytes64 I.rb0.x29 ++ leBytes64 I.rb0.x30) ++ (leBytes64 I.rb0.x28 ++ leBytes64 I.rb0.x27) ++
         (leBytes64 I.rb0.x26 ++ leBytes64 I.rb0.x25) ++ (leBytes64 I.rb0.x24 ++ leBytes64 I.rb0.x23) ++
         (leBytes64 I.rb0.x22 ++ leBytes64 I.rb0.x21) ++ (leBytes64 I.rb0.x20 ++ leBytes64 I.rb0.x19)) := by
    dsimp only [CalleeSavedStackAt]
    rw [← sepConj_assoc, ptsTo_chain_append (k := 16) (h16 _ _) (by simp [h16]),
        ← sepConj_assoc, ptsTo_chain_append (k := 32) (by simp [h16]) (by simp [h16]),
        ← sepConj_assoc, ptsTo_chain_append (k := 48) (by simp [h16]) (by simp [h16]),
        ← sepConj_assoc, ptsTo_chain_append (k := 64) (by simp [h16]) (by simp [h16]),
        ptsTo_chain_append (k := 80) (by simp [h16]) (by simp [h16])]
  refine Reaches.mono_pre hperm ?_
  refine reaches_forget_ptsTo (fb + BitVec.ofNat 64 locals) 96 (by rw [← h96]; sep_frame; exact Entails.rfl) (by simp [h16]) ?_
  refine reaches_merge_uninit fb locals 96 (by omega) (by sep_frame; exact Entails.rfl) ?_
  have hsb := stackBelow_free_uninit (sp := I.rb0.sp) (rem := tryDecryptStackNeed m synProtocolOps - (locals + 96))
    (frame := locals + 96) (by have := I.hsp0_ge; omega)
  rw [show tryDecryptStackNeed m synProtocolOps - (locals + 96) + (locals + 96) =
      tryDecryptStackNeed m synProtocolOps by omega] at hsb
  exact reaches_apply_sub (Entails.of_eq hsb) (by sep_frame; exact Entails.rfl) (Reaches.mono_pre (by sep_frame) hk)

/-- Eliminates an empty (`cap = 0`) borrowed `RustVecU8Own` backing buffer without rewriting `bs` in `R`. -/
theorem reaches_elim_vecU8_zero {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (bs : List (BitVec 8)) (cap : Nat) (h0 : cap = 0) (hle : bs.length ≤ cap)
    {post : BitVec 64 → SepProp}
    (hperm : P ⊢
      (ptsTo ptr .full bs ∗
       (if cap = 0 then emp
        else ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block ptr cap)) ∗ R)
    (hk : Reaches onExit pc R post) :
    Reaches onExit pc P post := by
  have hnil : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
  refine Reaches.mono_pre (Entails.trans hperm ?_) hk
  simp only [h0, ↓reduceIte, hnil, ptsTo_nil, emp_sepConj]; exact Entails.rfl

/-- Eliminates the `cap ≠ 0` conditional on an owned `RustVecU8Own` backing buffer and merges
its live prefix `bs` + uninit tail `cap - bs.length` into `ptsToUninit ptr cap ∗ block ptr cap`. -/
theorem reaches_prep_free_optBuf {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (bs : List (BitVec 8)) (cap : Nat) (hne : cap ≠ 0) (hle : bs.length ≤ cap) (hc63 : cap < 2 ^ 63)
    {post : BitVec 64 → SepProp}
    (hperm : P ⊢
      (ptsTo ptr .full bs ∗
       (if cap = 0 then emp
        else ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block ptr cap)) ∗ R)
    (hk : Reaches onExit pc ((ptsToUninit ptr cap ∗ block ptr cap) ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_; simp only [hne, ↓reduceIte]
  refine reaches_forget_ptsTo ptr bs.length (by sep_frame; exact Entails.rfl) rfl ?_
  refine reaches_merge_uninit ptr bs.length (cap - bs.length) (by omega) (by sep_frame; exact Entails.rfl) ?_
  rw [Nat.add_sub_of_le hle]; exact Reaches.mono_pre (by sep_frame) hk

/-- Packs `localIk` segments at `dst` and forgets the 56-byte `LocalIkResultOwn` staging area at `tmp`. -/
theorem reaches_pack_local_ik_and_forget {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (dst tmp : BitVec 64) (bs pad23 : List (BitVec 8))
    (hb : bs.length = 32) (hp : pad23.length = 23) {post : BitVec 64 → SepProp}
    (hperm : P ⊢
      (LocalIkSegsAt dst bs hb ∗ ptsToU8 tmp .full 0#8 ∗ ptsTo (tmp + 1#64) .full bs ∗
       ptsTo (tmp + 33#64) .full pad23) ∗ R)
    (hk : Reaches onExit pc (ptsTo dst .full bs ∗ ptsToUninit tmp 56 ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_
  refine reaches_apply_sub (Entails.of_eq (pack_local_ik_segs dst bs hb)) (by sep_frame; exact Entails.rfl) ?_
  forget_u tmp 1
  refine reaches_forget_ptsTo (tmp + 1#64) 32 (by sep_frame; exact Entails.rfl) hb ?_
  refine reaches_forget_ptsTo (tmp + 33#64) 23 (by sep_frame; exact Entails.rfl) hp ?_
  merge_seg tmp [1, 32, 23]; exact Reaches.mono_pre (by sep_frame) hk

/-- Packs `remoteIk` segments at `remDst` plus both `IdentityKeyAt` predicates for `is_same_account`. -/
theorem reaches_pack_both_iks {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (locDst remDst : BitVec 64) (localIk remoteIk : IdentityKey)
    (hloc32 : locDst.toNat + 32 ≤ 2 ^ 64) (hrem32 : remDst.toNat + 32 ≤ 2 ^ 64)
    {post : BitVec 64 → SepProp}
    (hperm : P ⊢
      (ptsTo locDst .full localIk.publicKey.bytes.toList ∗
       RemoteIkSegsAt remDst remoteIk.publicKey.bytes.toList remoteIk.publicKey.bytes.toList_length) ∗ R)
    (hk : Reaches onExit pc (IdentityKeyAt locDst .full localIk ∗ IdentityKeyAt remDst .full remoteIk ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_
  refine reaches_apply_sub (Entails.of_eq (pack_remote_ik_segs remDst remoteIk.publicKey.bytes.toList
    remoteIk.publicKey.bytes.toList_length)) (by sep_frame; exact Entails.rfl) ?_
  have hpi : ∀ (p : BitVec 64) (ik : IdentityKey), p.toNat + 32 ≤ 2 ^ 64 →
      ptsTo p .full ik.publicKey.bytes.toList ⊢ IdentityKeyAt p .full ik := fun p ik h => by
    unfold IdentityKeyAt PublicKeyAt; rw [pure_eq_emp h, emp_sepConj]; exact Entails.rfl
  refine reaches_apply_sub (hpi locDst localIk hloc32) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub (hpi remDst remoteIk hrem32) (by sep_frame; exact Entails.rfl) ?_
  exact Reaches.mono_pre (by sep_frame) hk

/-- Forgets both `IdentityKeyAt` predicates back to `ptsToUninit _ 32`. -/
theorem reaches_forget_both_iks {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (locDst remDst : BitVec 64) (localIk remoteIk : IdentityKey)
    {post : BitVec 64 → SepProp}
    (hperm : P ⊢ (IdentityKeyAt locDst .full localIk ∗ IdentityKeyAt remDst .full remoteIk) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit locDst 32 ∗ ptsToUninit remDst 32 ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_
  sep_rw [(by unfold IdentityKeyAt PublicKeyAt; exact Entails.rfl : IdentityKeyAt locDst .full localIk ⊢ _)]
  sep_rw [(by unfold IdentityKeyAt PublicKeyAt; exact Entails.rfl : IdentityKeyAt remDst .full remoteIk ⊢ _)]
  sym_open_inv as ⟨_, _⟩
  refine reaches_forget_ptsTo locDst 32 (by sep_frame; exact Entails.rfl) localIk.publicKey.bytes.toList_length ?_
  refine reaches_forget_ptsTo remDst 32 (by sep_frame; exact Entails.rfl) remoteIk.publicKey.bytes.toList_length ?_
  exact Reaches.mono_pre (by sep_frame) hk

/-- Re-packs 4 `ptsTo` 32B pairs + 8 `ptsToU128`s at `dst+8..263` into `RatchetStateOwn dst`,
applies the `reloc_tripleRatchet_tail256` wand, and forgets the dead `src..src+263` copy into
`ptsToUninit src 40 ∗ ptsToUninit (src + 40) 224`. -/
theorem reaches_repack_tr256_and_forget40 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (block : BitVec 64 → Nat → SepProp)
    (dst src rcBuf : BitVec 64) (tr : TripleRatchet (List (BitVec 8))) (rcCap : Nat)
    (trPad4 trTail256 : List (BitVec 8))
    (hdst176 : dst.toNat + 176 ≤ 2 ^ 64) (hpad : trPad4.length = 4) (htail : trTail256.length = 256)
    (hle : (tr.ratchet.receiverChains.map ProtoChainData.ofReceiverChain).length ≤ rcCap) (hc63 : rcCap < 2 ^ 63)
    (h104 : 104 * rcCap < 2 ^ 63) (hrc_nz : rcBuf ≠ 0#64) (hrc_al : rcBuf.toNat % 8 = 0)
    (hrc_bnd : rcBuf.toNat + 104 * rcCap ≤ 2 ^ 64) {post : BitVec 64 → SepProp}
    (hperm : P ⊢
      (ptsToU64 dst .full (BitVec.ofNat 64 rcCap) ∗
       ptsTo (dst + 8#64) .full
         (leBytes128 (word128OfBytesLE trTail256 0) ++ leBytes128 (word128OfBytesLE (trTail256.drop 16) 0)) ∗
       ptsTo (dst + 40#64) .full
         (leBytes128 (word128OfBytesLE (trTail256.drop 32) 0) ++ leBytes128 (word128OfBytesLE (trTail256.drop 48) 0)) ∗
       ptsTo (dst + 72#64) .full
         (leBytes128 (word128OfBytesLE (trTail256.drop 64) 0) ++ leBytes128 (word128OfBytesLE (trTail256.drop 80) 0)) ∗
       ptsTo (dst + 104#64) .full
         (leBytes128 (word128OfBytesLE (trTail256.drop 96) 0) ++ leBytes128 (word128OfBytesLE (trTail256.drop 112) 0)) ∗
       Words64At (dst + 136#64) trTail256 128 ∗ Words64At (dst + 200#64) trTail256 192 ∗
       (ptsTo (dst + 8#64) .full trTail256 -∗
         TrTail256At block (dst + 8#64) rcBuf tr
           (tr.ratchet.receiverChains.map ProtoChainData.ofReceiverChain).length trPad4) ∗
       RcSliceBufAt block rcBuf rcCap (tr.ratchet.receiverChains.map ProtoChainData.ofReceiverChain) ∗
       ptsToU64 src .full (BitVec.ofNat 64 rcCap) ∗ Words256At (src + 8#64) trTail256) ∗ R)
    (hk : Reaches onExit pc
      (RatchetStateOwn block dst .full tr.ratchet ∗
       RustVecU8Own block (dst + 176#64) .full tr.pqrState ∗
       IdentityKeyAt (dst + 200#64) .full tr.localIdentityKey ∗
       IdentityKeyAt (dst + 232#64) .full tr.remoteIdentityKey ∗
       ptsToUninit src 40 ∗ ptsToUninit (src + 40#64) 224 ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_
  dsimp only [Words64At]
  rw [ptsTo_pair128_eq (dst + 8#64), ptsTo_pair128_eq (dst + 40#64),
      ptsTo_pair128_eq (dst + 72#64), ptsTo_pair128_eq (dst + 104#64)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, Nat.reduceAdd]
  have hpack := ptsTo_eq_words256 (dst + 8#64) htail
  unfold Words256At Words64At at hpack; simp only [BitVec.add_assoc, BitVec.reduceAdd, Nat.reduceAdd] at hpack
  refine reaches_apply_sub (Entails.of_eq hpack.symm) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub
    (sepImp_mp (ptsTo (dst + 8#64) .full trTail256)
      (TrTail256At block (dst + 8#64) rcBuf tr
        (tr.ratchet.receiverChains.map ProtoChainData.ofReceiverChain).length trPad4))
    (by sep_frame; exact Entails.rfl) ?_
  dsimp only [TrTail256At]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_apply_sub (pack_ratchetState_from_parts block dst tr.ratchet rcCap rcBuf trPad4
    hdst176 hpad hle hc63 h104 hrc_nz hrc_al hrc_bnd) (by sep_frame; exact Entails.rfl) ?_
  have hcomb : (ptsToU64 src .full (BitVec.ofNat 64 rcCap) ∗ Words256At (src + 8#64) trTail256) =
      ptsTo src .full (leBytes64 (BitVec.ofNat 64 rcCap) ++ trTail256) := by
    rw [← ptsTo_eq_words256 (src + 8#64) htail]; exact ptsTo_chain_append (k := 8) rfl (by simp [leBytes64, htail])
  refine reaches_forget_ptsTo src 264 (by rw [← hcomb]; sep_frame; exact Entails.rfl) (by simp [leBytes64, htail]) ?_
  rw [ptsToUninit_add (addr := src) (m := 40) (n := 224) (by decide)]
  exact Reaches.mono_pre (by sep_frame) hk

/-- Shared postcondition of `try_decrypt_with_state<Coins>`. -/
@[expose] noncomputable def TryDecryptPost {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} (I : TryDecryptIn m) : BitVec 64 → SepProp :=
  fun pc' => ⌜pc' = I.rb0.x30⌝ ∗ ∃ₛ rb',
    ⌜CalleeSavedPreserved I.rb0 rb'⌝ ∗ regsOwn rb' ∗
    StackBelow I.rb0.sp (tryDecryptStackNeed m synProtocolOps) ∗
    ∃ₛ (pa sa : Nat) (np' : BitVec 64) (tp' : List (BitVec 8)),
      ⌜I.physAvail - tryDecryptPhysCost synProtocolOps I.sm.ciphertext.length ≤ pa ∧
        I.slotsAvail - tryDecryptSlotsCost synProtocolOps I.sm.ciphertext.length ≤ sa⌝ ∗
      PollReadyVecResultOwn m.Block I.sretPtr (some I.pt) ∗
      SessionStructureOwn m.Block I.statePtr .full I.sdAfter ∗
      ProtocolAddressOwn m.Block I.senderPtr I.dqS I.senderName I.senderDev32 ∗
      ProtocolAddressOwn m.Block I.receiverPtr I.dqR I.recipientName I.recipientDev32 ∗
      SignalMessageOwn m.Block I.smPtr I.dqSm I.sm I.smAddrs ∗
      CoinsState pl I.dqTape np' tp' ∗ CliHwStorageInv pl ∗ m.Heap pa sa

/-- Outer environment minus `SignalMessageOwn` carried across stages. -/
@[expose] noncomputable def TryDecryptExtNoSm {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} (I : TryDecryptIn m)
    (sdCur : ProtoSessionData) (np : BitVec 64) (tp : List (BitVec 8)) : SepProp :=
  ptsToUninit I.sretPtr 48 ∗ SessionStructureOwn m.Block I.statePtr .full sdCur ∗
  ProtocolAddressOwn m.Block I.senderPtr I.dqS I.senderName I.senderDev32 ∗
  ProtocolAddressOwn m.Block I.receiverPtr I.dqR I.recipientName I.recipientDev32 ∗
  CoinsState pl I.dqTape np tp ∗ AesHwStorageInv pl ∗ SpqrOnceStorageInv pl

/-- Full outer environment (`TryDecryptExtNoSm` + `SignalMessageOwn`) carried across stages. -/
@[expose] noncomputable def TryDecryptExt {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} (I : TryDecryptIn m)
    (sdCur : ProtoSessionData) (np : BitVec 64) (tp : List (BitVec 8)) : SepProp :=
  SignalMessageOwn m.Block I.smPtr I.dqSm I.sm I.smAddrs ∗ TryDecryptExtNoSm I sdCur np tp

/-- Closes `TryDecryptPost I` right after `ret` (`pc = I.rb0.x30`). -/
theorem close_tryDecrypt_post {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} (I : TryDecryptIn m) (ctx : SepProp)
    (rbFin : MachineRegs) (pa sa : Nat) (np : BitVec 64) (tp : List (BitVec 8))
    (hsimd : SimdCsEq I.rb0 rbFin)
    (hpa : I.physAvail - tryDecryptPhysCost synProtocolOps I.sm.ciphertext.length ≤ pa)
    (hsa : I.slotsAvail - tryDecryptSlotsCost synProtocolOps I.sm.ciphertext.length ≤ sa)
    (hx19 : rbFin.x19 = I.rb0.x19 := by rfl) (hx20 : rbFin.x20 = I.rb0.x20 := by rfl)
    (hx21 : rbFin.x21 = I.rb0.x21 := by rfl) (hx22 : rbFin.x22 = I.rb0.x22 := by rfl)
    (hx23 : rbFin.x23 = I.rb0.x23 := by rfl) (hx24 : rbFin.x24 = I.rb0.x24 := by rfl)
    (hx25 : rbFin.x25 = I.rb0.x25 := by rfl) (hx26 : rbFin.x26 = I.rb0.x26 := by rfl)
    (hx27 : rbFin.x27 = I.rb0.x27 := by rfl) (hx28 : rbFin.x28 = I.rb0.x28 := by rfl)
    (hx29 : rbFin.x29 = I.rb0.x29 := by rfl) (hsp : rbFin.sp = I.rb0.sp := by rfl) :
    Reaches onExit I.rb0.x30
      (ctx ∗ regsOwn rbFin ∗ StackBelow I.rb0.sp (tryDecryptStackNeed m synProtocolOps) ∗
       PollReadyVecResultOwn m.Block I.sretPtr (some I.pt) ∗
       SessionStructureOwn m.Block I.statePtr .full I.sdAfter ∗
       ProtocolAddressOwn m.Block I.senderPtr I.dqS I.senderName I.senderDev32 ∗
       ProtocolAddressOwn m.Block I.receiverPtr I.dqR I.recipientName I.recipientDev32 ∗
       SignalMessageOwn m.Block I.smPtr I.dqSm I.sm I.smAddrs ∗
       CoinsState pl I.dqTape np tp ∗ AesHwStorageInv pl ∗ SpqrOnceStorageInv pl ∗ m.Heap pa sa)
      (TryDecryptPost I) := by
  have hcs : CalleeSavedPreserved I.rb0 rbFin :=
    ⟨hx19, hx20, hx21, hx22, hx23, hx24, hx25, hx26, hx27, hx28, hx29, hsp,
     hsimd.1, hsimd.2.1, hsimd.2.2.1, hsimd.2.2.2.1, hsimd.2.2.2.2.1,
     hsimd.2.2.2.2.2.1, hsimd.2.2.2.2.2.2.1, hsimd.2.2.2.2.2.2.2⟩
  refine Reaches.mono_pre ?_ (Reaches.refl onExit I.rb0.x30 _)
  refine Entails.trans (sepConj_elim_right ctx _) (Entails.trans ?_ (sepExists_intro _ rbFin))
  refine pure_sepConj_intro_left hcs (sepConj_mono_right _ (sepConj_mono_right _ ?_))
  refine Entails.trans ?_ (sepExists_intro _ pa)
  refine Entails.trans ?_ (sepExists_intro _ sa)
  refine Entails.trans ?_ (sepExists_intro _ np)
  refine Entails.trans ?_ (sepExists_intro _ tp)
  rw [pure_eq_emp ⟨hpa, hsa⟩, emp_sepConj]
  have hcli : (AesHwStorageInv pl ∗ SpqrOnceStorageInv pl) ⊢ CliHwStorageInv pl := by
    unfold CliHwStorageInv; exact Entails.rfl
  refine Entails.trans (by sep_perm : _ ⊢ (AesHwStorageInv pl ∗ SpqrOnceStorageInv pl) ∗ _) ?_
  exact Entails.trans (sepConj_mono_left _ hcli) (by sep_perm)

/-! ## 4. Pure Evaluator Unpacking & Budget Bundles for `Bug03` & `Bug11` -/

private theorem createChainEval_ok_props {F : ShaCompress} {rk : List (BitVec 8)}
    {pk : PublicKey} {sk : PrivateKey} {rk1 : List (BitVec 8)} {ck : ChainKey}
    (h : createChainEval F rk pk sk = .ok (rk1, ck)) :
    rk1.length = 32 ∧ ck.index = 0#32 := by
  unfold createChainEval at h; dsimp only at h
  split at h
  · nomatch h
  · injection h with hp; have h1 := congrArg Prod.fst hp; have h2 := congrArg Prod.snd hp
    subst h1 h2; exact ⟨by simp [hkdfExpand_length_64 F], rfl⟩

private theorem findReceiverChainIndex_none_of_key_none {rs : RatchetState} {ek : PublicKey}
    (h : rs.findReceiverChainKey ek = .ok none) : rs.findReceiverChainIndex ek = none := by
  unfold RatchetState.findReceiverChainKey at h
  cases hi : rs.findReceiverChainIndex ek with
  | none => rfl
  | some idx =>
    rw [hi] at h; dsimp only at h
    cases hc : rs.receiverChains[idx]? with
    | none => rw [hc] at h; nomatch h
    | some rc =>
      rw [hc] at h; dsimp only at h
      cases hk : rc.chainKey <;> (rw [hk] at h; nomatch h)

private theorem findReceiverChainIndex_append_self {rs : RatchetState} {ek : PublicKey}
    {ck : ChainKey} (hnone : rs.findReceiverChainIndex ek = none) :
    ({ rs with receiverChains := rs.receiverChains ++ [⟨ek, some ck, []⟩] } : RatchetState).findReceiverChainIndex ek =
      some rs.receiverChains.length := by
  unfold RatchetState.findReceiverChainIndex at hnone ⊢; dsimp only
  have hnot : ∀ rc ∈ rs.receiverChains, (rc.senderRatchetKey == ek) = false := by
    intro rc hrc; cases hb : (rc.senderRatchetKey == ek)
    · rfl
    · exfalso
      have hsome : (List.findIdx? (fun c : ReceiverChain => c.senderRatchetKey == ek) rs.receiverChains).isSome = true := by
        rw [List.findIdx?_isSome, List.any_eq_true]; exact ⟨rc, hrc, hb⟩
      rw [hnone] at hsome; simp at hsome
  clear hnone; generalize rs.receiverChains = rcs at hnot ⊢
  induction rcs with
  | nil => simp [List.findIdx?, List.findIdx?.go]
  | cons a t ih =>
    rw [List.cons_append, List.findIdx?_cons, hnot a List.mem_cons_self]
    simp [ih (fun rc hrc => hnot rc (List.mem_cons_of_mem a hrc))]

private theorem consumeMessageKey_zero_jump_eq (F : ShaCompress) (theirEk : PublicKey)
    (ck : ChainKey) (msgType : MessageType) (rs : RatchetState) (ci : Nat) (rc : ReceiverChain)
    (hidx0 : ck.index = 0#32) (hfind : rs.findReceiverChainIndex theirEk = some ci)
    (hget : rs.receiverChains[ci]? = some rc) :
    RatchetState.consumeMessageKey F theirEk ck 0#32 msgType rs =
      (.ok (ck.messageKeys F),
        { rs with receiverChains := rs.receiverChains.set ci { rc with chainKey := some (step1 F ck) } }) := by
  change CryptoGames.LibsignalSession.Mut.exec (RatchetState.consumeMessageKey F theirEk ck 0#32 msgType) rs = _
  unfold RatchetState.consumeMessageKey; rw [hidx0]
  have hnext : ck.nextChainKey F = .ok (step1 F ck) := by unfold ChainKey.nextChainKey step1; rw [hidx0]; simp
  simp only [show ¬ ((0#32 : BitVec 32) < 0#32) by decide, ↓reduceIte,
    show ((0#32 : BitVec 32) - 0#32).toNat = 0 by decide, show ¬ (rs.maxForwardJumps < 0) by omega,
    CryptoGames.LibsignalSession.Mut.exec, Bind.bind, ExceptT.bind, ExceptT.mk, ExceptT.run,
    StateT.run, StateT.bind, ExceptT.bindCont, liftM, monadLift, MonadLift.monadLift,
    MonadLiftT.monadLift, ExceptT.lift, Functor.map, StateT.map, get, MonadState.get, getThe,
    MonadStateOf.get, StateT.get, pure, ExceptT.pure, StateT.pure, RatchetState.advanceChain,
    CryptoGames.LibsignalSession.liftE, hnext, RatchetState.setReceiverChainKey, hfind, hget,
    set, MonadStateOf.set, StateT.set]

theorem recvChainsMatchKeys_map_ofReceiverChain (rcs : List ReceiverChain) :
    RecvChainsMatchKeys rcs (rcs.map ProtoChainData.ofReceiverChain) := by
  induction rcs with
  | nil => exact .nil
  | cons _ _ ih => exact .cons rfl ih

private theorem setNthRecvChainPriv_append_set (rcs : List ReceiverChain) (theirEk : PublicKey)
    (ck0 ck1 : ChainKey) (priv : List (BitVec 8)) :
    let ch0 : ProtoChainData :=
      { senderRatchetKey := theirEk.serialize, senderRatchetKeyPrivate := priv
        messageKeys := [], chainKey := some (.ofChainKey ck0) }
    ((rcs.map ProtoChainData.ofReceiverChain ++ [ch0]).set rcs.length
        { ch0 with chainKey := some (.ofChainKey ck1) }) =
      setNthRecvChainPriv rcs.length priv
        (((rcs ++ [(⟨theirEk, some ck0, []⟩ : ReceiverChain)]).set rcs.length
            (⟨theirEk, some ck1, []⟩ : ReceiverChain)).map ProtoChainData.ofReceiverChain) := by
  dsimp only
  rw [List.set_append, List.set_append]; simp only [List.length_map, Nat.lt_irrefl, ↓reduceIte, Nat.sub_self,
    List.set_cons_zero, List.map_append, List.map_singleton]
  unfold setNthRecvChainPriv
  apply List.ext_getElem (by simp)
  intro i hi1 _; simp only [List.getElem_mapIdx]
  by_cases hlt : i < rcs.length
  · simp [hlt, Nat.ne_of_lt hlt]
  · have : i = rcs.length := by simp at hi1; omega
    subst this; simp [ProtoChainData.ofReceiverChain]

private theorem recvChainsMatchKeys_append_one {rcs : List ReceiverChain}
    (theirEk : PublicKey) (ck : ChainKey) (priv : List (BitVec 8)) :
    RecvChainsMatchKeys (rcs ++ [⟨theirEk, some ck, []⟩])
      (rcs.map .ofReceiverChain ++
        [{ senderRatchetKey := theirEk.serialize, senderRatchetKeyPrivate := priv
           messageKeys := [], chainKey := some (.ofChainKey ck) }]) := by
  unfold RecvChainsMatchKeys
  induction rcs with
  | nil => exact List.Forall₂.cons rfl List.Forall₂.nil
  | cons _ _ ih => exact List.Forall₂.cons rfl ih

private theorem serializeProtocolAddresses_trunc8
    (sName : List (BitVec 8)) (sDev32 : BitVec 32) (sDev : BitVec 8)
    (rName : List (BitVec 8)) (rDev32 : BitVec 32) (rDev : BitVec 8)
    (hs : sDev32.truncate 8 = sDev) (hr : rDev32.truncate 8 = rDev) :
    serializeProtocolAddresses uuidTryParse sName sDev32 rName rDev32 =
      serializeProtocolAddresses uuidTryParse sName (sDev.zeroExtend 32) rName (rDev.zeroExtend 32) := by
  unfold serializeProtocolAddresses
  rw [hs, hr, show (sDev.zeroExtend 32).truncate 8 = sDev by bv_omega,
      show (rDev.zeroExtend 32).truncate 8 = rDev by bv_omega]

private theorem isEmpty_false_of_not {α : Type*} {xs : List α} (h : ¬ xs.isEmpty) :
    xs.isEmpty = false := by cases xs with | nil => exact absurd rfl h | cons _ _ => rfl

private theorem ratchetIsSelfSend_false {sd : ProtoSessionData} {localIk remoteIk : IdentityKey}
    {rName sName : List (BitVec 8)} (hloc : decodeIdentityKey sd.localIdentityPublic = .ok localIk)
    (hrem_ne : ¬ sd.remoteIdentityPublic.isEmpty)
    (hrem : decodeIdentityKey sd.remoteIdentityPublic = .ok remoteIk)
    (hsame : isSameAccountBool localIk rName remoteIk sName = false) :
    ratchetIsSelfSend sd rName sName = false := by
  unfold ratchetIsSelfSend; rw [hloc, hrem]; simp [isEmpty_false_of_not hrem_ne, hsame]

private theorem consumeMessageKey_append_zero {tr : TripleRatchet (List (BitVec 8))} {sm : SignalMessage}
    {recvCk : ChainKey} (rs1 : RatchetState)
    (hfind_none : tr.ratchet.findReceiverChainKey sm.senderRatchetKey = .ok none)
    (hctr0 : sm.counter = 0#32) (hrecv_idx0 : recvCk.index = 0#32)
    (hrcs_eq : rs1.receiverChains = tr.ratchet.receiverChains ++ [⟨sm.senderRatchetKey, some recvCk, []⟩]) :
    RatchetState.consumeMessageKey realCrypto.F sm.senderRatchetKey recvCk sm.counter .whisper rs1 =
      (.ok (recvCk.messageKeys realCrypto.F),
        { rs1 with
          receiverChains := rs1.receiverChains.set tr.ratchet.receiverChains.length
            ⟨sm.senderRatchetKey, some (step1 realCrypto.F recvCk), []⟩ }) := by
  have hfind1 : rs1.findReceiverChainIndex sm.senderRatchetKey = some tr.ratchet.receiverChains.length := by
    have h0 := findReceiverChainIndex_append_self (ck := recvCk) (findReceiverChainIndex_none_of_key_none hfind_none)
    unfold RatchetState.findReceiverChainIndex at h0 ⊢; rwa [hrcs_eq]
  have hget1 : rs1.receiverChains[tr.ratchet.receiverChains.length]? = some ⟨sm.senderRatchetKey, some recvCk, []⟩ := by
    rw [hrcs_eq, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
  rw [hctr0]
  exact consumeMessageKey_zero_jump_eq realCrypto.F sm.senderRatchetKey recvCk
    .whisper rs1 tr.ratchet.receiverChains.length ⟨sm.senderRatchetKey, some recvCk, []⟩ hrecv_idx0 hfind1 hget1

private theorem unpack_spqr_mac_aes {tr : TripleRatchet (List (BitVec 8))} {sm : SignalMessage}
    {mkg : MessageKeyGenerator} {rs2 : RatchetState} {sd sdOut : ProtoSessionData}
    {sName rName pt : List (BitVec 8)} {sDev32 rDev32 : BitVec 32} {sDev rDev : BitVec 8}
    {rik : IdentityKey} (hsd_tr : sDev32.truncate 8 = sDev) (hrd_tr : rDev32.truncate 8 = rDev)
    (h :
      (match recv (spqrDeps realCrypto.F realPqxdhPrims.K)
          (spqrHkdfWith realCrypto.F) tr.pqrState sm.pqRatchet with
      | .error (.panic _) => .panic
      | .error (.err _) => .err
      | .ok spqrOut =>
        match recvKeyToSalt? spqrOut.key with
        | none => .panic
        | some salt =>
          let mks := evalMkgGenerateKeys realCrypto.F (.seed mkg) salt
          let serAddrs := serializeProtocolAddresses uuidTryParse sName (sDev.zeroExtend 32)
            rName (rDev.zeroExtend 32)
          if !sm.verifyMacWithAddresses realCrypto.F serAddrs tr.remoteIdentityKey tr.localIdentityKey mks.macKey then .err
          else
            match aesCbcDecrypt aes256Dec (bytesToKey (keyToBytes32 mks.cipherKey))
                (bytesToBlock (blockToBytesLE mks.iv)) sm.ciphertext with
            | none => .err
            | some pt1 =>
              let tr' : TripleRatchet (List (BitVec 8)) := { tr with ratchet := rs2, pqrState := spqrOut.state }
              let sd' : ProtoSessionData := { applyTrProto tr' sd with pendingPreKey := none, pendingKyberPreKey := none }
              .ok (pt1, sd', tr.remoteIdentityKey)) =
      (LibsignalBinary.Proofs.Cli.HrmSpecs.HrmEval.ok (pt, sdOut, rik))) :
    ∃ (spqrOut : Recv) (salt : Salt),
      recv (spqrDeps realCrypto.F realPqxdhPrims.K) (spqrHkdfWith realCrypto.F) tr.pqrState sm.pqRatchet = .ok spqrOut ∧
      recvKeyToSalt? spqrOut.key = some salt ∧
      sm.verifyMacWithAddresses realCrypto.F
        (serializeProtocolAddresses uuidTryParse sName sDev32 rName rDev32)
        tr.remoteIdentityKey tr.localIdentityKey
        (evalMkgGenerateKeys realCrypto.F (.seed mkg) salt).macKey = true ∧
      aesCbcDecrypt aes256Dec
        (bytesToKey (keyToBytes32 (evalMkgGenerateKeys realCrypto.F (.seed mkg) salt).cipherKey))
        (bytesToBlock (blockToBytesLE (evalMkgGenerateKeys realCrypto.F (.seed mkg) salt).iv))
        sm.ciphertext = some pt ∧
      { applyTrProto { tr with ratchet := rs2, pqrState := spqrOut.state } sd with
        pendingPreKey := none, pendingKyberPreKey := none } = sdOut := by
  cases hspqr : recv (spqrDeps realCrypto.F realPqxdhPrims.K) (spqrHkdfWith realCrypto.F) tr.pqrState sm.pqRatchet with
  | error e => cases e <;> (rw [hspqr] at h; nomatch h)
  | ok spqrOut =>
    rw [hspqr] at h; dsimp only at h
    cases hsalt : recvKeyToSalt? spqrOut.key with
    | none => rw [hsalt] at h; nomatch h
    | some salt =>
      rw [hsalt] at h; dsimp only at h
      cases hmac0 : sm.verifyMacWithAddresses realCrypto.F
          (serializeProtocolAddresses uuidTryParse sName (sDev.zeroExtend 32) rName (rDev.zeroExtend 32))
          tr.remoteIdentityKey tr.localIdentityKey
          (evalMkgGenerateKeys realCrypto.F (.seed mkg) salt).macKey with
      | false => simp only [hmac0, Bool.not_false, ↓reduceIte] at h; nomatch h
      | true =>
        simp only [hmac0, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        cases haes : aesCbcDecrypt aes256Dec
            (bytesToKey (keyToBytes32 (evalMkgGenerateKeys realCrypto.F (.seed mkg) salt).cipherKey))
            (bytesToBlock (blockToBytesLE (evalMkgGenerateKeys realCrypto.F (.seed mkg) salt).iv))
            sm.ciphertext with
        | none => rw [haes] at h; nomatch h
        | some pt1 =>
          rw [haes] at h; dsimp only at h; injection h with hp
          have hpt : pt1 = pt := congrArg Prod.fst hp
          have hsd : _ = sdOut := congrArg (fun x => x.2.1) hp
          subst hpt
          exact ⟨spqrOut, salt, rfl, hsalt,
            by rw [serializeProtocolAddresses_trunc8 _ _ _ _ _ _ hsd_tr hrd_tr]; exact hmac0, haes, hsd⟩

/-- Shared happy-path trace fields for `Bug03TryTrace` and `Bug11TryTrace`. -/
structure TryTraceBase (sd : ProtoSessionData) (sm : SignalMessage)
    (senderName : List (BitVec 8)) (senderDev32 : BitVec 32)
    (recipientName : List (BitVec 8)) (recipientDev32 : BitVec 32)
    (pt : List (BitVec 8)) where
  localIk : IdentityKey
  remoteIk : IdentityKey
  tr : TripleRatchet (List (BitVec 8))
  oldSc : SenderChain
  rk1Bs : List (BitVec 8)
  recvCk : ChainKey
  spqrOut : Recv
  salt : Salt
  hloc : decodeIdentityKey sd.localIdentityPublic = .ok localIk
  hrem_ne : ¬ sd.remoteIdentityPublic.isEmpty
  hrem : decodeIdentityKey sd.remoteIdentityPublic = .ok remoteIk
  hsame : isSameAccountBool localIk recipientName remoteIk senderName = false
  htr : synProtocolOps.trExtract sd false = .ok tr
  hrcs_map : ∃ rcs : List ReceiverChain, sd.receiverChains = rcs.map .ofReceiverChain
  hfind_none : tr.ratchet.findReceiverChainKey sm.senderRatchetKey = .ok none
  hsc : tr.ratchet.senderChain = some oldSc
  hlen_le : tr.ratchet.receiverChains.length ≤ 4
  hmaxj : tr.ratchet.maxForwardJumps ≤ 25000
  hpqr_len : tr.pqrState.length ≤ 300000
  hpqr_val : synProtocolOps.trPqrValid tr.pqrState
  hpqr_gr : synSpqrRecvGreater tr.pqrState sm.pqRatchet
  hctr0 : sm.counter = 0#32
  hc1 : synProtocolOps.createChainEval (keyToBytes32 tr.ratchet.rootKey)
      sm.senderRatchetKey oldSc.ratchetKey.privateKey = .ok (rk1Bs, recvCk)
  hrk1_32 : rk1Bs.length = 32
  hrecv_idx0 : recvCk.index = 0#32
  hspqr : recv (spqrDeps realCrypto.F realPqxdhPrims.K) (spqrHkdfWith realCrypto.F) tr.pqrState sm.pqRatchet = .ok spqrOut
  hsalt : recvKeyToSalt? spqrOut.key = some salt
  hmac :
    let mks := evalMkgGenerateKeys realCrypto.F (.seed (recvCk.messageKeys realCrypto.F)) salt
    sm.verifyMacWithAddresses realCrypto.F
      (serializeProtocolAddresses uuidTryParse senderName senderDev32 recipientName recipientDev32)
      tr.remoteIdentityKey tr.localIdentityKey mks.macKey = true
  haes :
    let mks := evalMkgGenerateKeys realCrypto.F (.seed (recvCk.messageKeys realCrypto.F)) salt
    aesCbcDecrypt aes256Dec (bytesToKey (keyToBytes32 mks.cipherKey))
      (bytesToBlock (blockToBytesLE mks.iv)) sm.ciphertext = some pt

namespace TryTraceBase

variable {sd : ProtoSessionData} {sm : SignalMessage}
  {sName rName pt : List (BitVec 8)} {sDev32 rDev32 : BitVec 32}
  (T : TryTraceBase sd sm sName sDev32 rName rDev32 pt)

abbrev rcChs0 : List ProtoChainData := T.tr.ratchet.receiverChains.map .ofReceiverChain
abbrev mkg : MessageKeyGenerator := T.recvCk.messageKeys realCrypto.F
abbrev mks : MessageKeys := evalMkgGenerateKeys realCrypto.F (.seed T.mkg) T.salt
abbrev recvCkBs : List (BitVec 8) := keyToBytes32 T.recvCk.key ++ leBytes32 T.recvCk.index

theorem hmkg_seed : T.mkg.seed.length < 2 ^ 61 := by
  have h32 : T.mkg.seed.length = 32 := by
    dsimp only [mkg, ChainKey.messageKeys, CryptoGames.Ratchet.chainHmac,
      CryptoGames.HMAC.hmacWith, CryptoGames.HMAC.sha256With]
    simp [CryptoGames.HMAC.toBEBytes]
  omega

theorem hrem_ne_f (T : TryTraceBase sd sm sName sDev32 rName rDev32 pt) :
    sd.remoteIdentityPublic.isEmpty = false := isEmpty_false_of_not T.hrem_ne

theorem hspqr_np :
    !(recv (spqrDeps realCrypto.F realPqxdhPrims.K) (spqrHkdfWith realCrypto.F) T.tr.pqrState sm.pqRatchet).isPanic := by
  rw [T.hspqr]; rfl

theorem hspqr' :
    recv (spqrDeps CryptoVerification.LibsignalSpqrV1.sha256Compress CryptoGames.MLKEM.mlkem768Incremental)
      (spqrHkdfWith CryptoVerification.LibsignalSpqrV1.sha256Compress) T.tr.pqrState sm.pqRatchet = .ok T.spqrOut :=
  T.hspqr

theorem hmac' :
    sm.verifyMacWithAddresses CryptoVerification.LibsignalSpqrV1.sha256Compress
      (serializeProtocolAddresses uuidTryParse sName sDev32 rName rDev32)
      T.tr.remoteIdentityKey T.tr.localIdentityKey T.mks.macKey = true :=
  T.hmac

theorem hc1' :
    LibsignalBinary.Proofs.Protocol.RatchetKeys1.createChainEval
      CryptoVerification.LibsignalSpqrV1.sha256Compress (keyToBytes32 T.tr.ratchet.rootKey)
      sm.senderRatchetKey T.oldSc.ratchetKey.privateKey = .ok (T.rk1Bs, T.recvCk) :=
  T.hc1

theorem hmkg_k : ∀ mk, MessageKeyGenVal.seed T.mkg = .keys mk → T.spqrOut.key = none :=
  fun _ h => nomatch h

theorem hmkg_s : ∀ g, MessageKeyGenVal.seed T.mkg = .seed g → g.seed.length < 2 ^ 61 := by
  intro g h; cases h; exact T.hmkg_seed

end TryTraceBase

abbrev mkBug03Ch0 (sm : SignalMessage) (oldSc : SenderChain) (recvCk : ChainKey) : ProtoChainData :=
  { senderRatchetKey := sm.senderRatchetKey.serialize
    senderRatchetKeyPrivate := oldSc.ratchetKey.privateKey.bytes.toList
    messageKeys := [], chainKey := some (.ofChainKey recvCk) }

abbrev mkBug03Rs1 (tr : TripleRatchet (List (BitVec 8))) (sm : SignalMessage)
    (oldSc : SenderChain) (recvCk sendCk : ChainKey) (rk2Bs tape : List (BitVec 8))
    (h32 : (tape.take 32).length = 32) : RatchetState :=
  let newPriv : PrivateKey := ⟨clampScalar ⟨tape.take 32, h32⟩⟩
  let newPub : PublicKey := ⟨⟨x25519Pubkey newPriv.bytes.toList, hs_x25519Pubkey_len _⟩⟩
  { tr.ratchet with
    rootKey := bytesToKey32 rk2Bs, senderChain := some ⟨⟨newPub, newPriv⟩, sendCk⟩
    receiverChains := tr.ratchet.receiverChains ++ [⟨sm.senderRatchetKey, some recvCk, []⟩]
    previousCounter := if oldSc.chainKey.index == 0#32 then 0#32 else oldSc.chainKey.index - 1#32 }

/-- Unpacked happy-path execution trace for `evalTryDecryptBug03`. -/
structure Bug03TryTrace (sd sdAfter : ProtoSessionData) (sm : SignalMessage)
    (senderName : List (BitVec 8)) (senderDev32 : BitVec 32)
    (recipientName : List (BitVec 8)) (recipientDev32 : BitVec 32)
    (tape pt : List (BitVec 8))
    extends TryTraceBase sd sm senderName senderDev32 recipientName recipientDev32 pt where
  h32 : (tape.take 32).length = 32
  rk2Bs : List (BitVec 8)
  sendCk : ChainKey
  htape32 : 32 ≤ tape.length
  hc2 : synProtocolOps.createChainEval rk1Bs sm.senderRatchetKey
      ⟨clampScalar ⟨tape.take 32, h32⟩⟩ = .ok (rk2Bs, sendCk)
  hrk2_32 : rk2Bs.length = 32
  hsd_eq :
    let ch0 := mkBug03Ch0 sm oldSc recvCk
    let rcChs2 := (tr.ratchet.receiverChains.map ProtoChainData.ofReceiverChain ++ [ch0]).set
      tr.ratchet.receiverChains.length { ch0 with chainKey := some (.ofChainKey (step1 realCrypto.F recvCk)) }
    let rs1 := mkBug03Rs1 tr sm oldSc recvCk sendCk rk2Bs tape h32
    { { applyTrProto { tr with ratchet := rs1, pqrState := spqrOut.state } (synProtocolOps.trSessionAfter sd) with
        receiverChains := rcChs2 } with
      pendingPreKey := none, pendingKyberPreKey := none } = sdAfter

abbrev Bug03TryTraceOf {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} (I : TryDecryptIn m) (tape : List (BitVec 8)) :=
  Bug03TryTrace I.sd I.sdAfter I.sm I.senderName I.senderDev32 I.recipientName I.recipientDev32 tape I.pt

namespace Bug03TryTrace

variable {sd sdAfter : ProtoSessionData} {sm : SignalMessage}
  {sName rName tape pt : List (BitVec 8)} {sDev32 rDev32 : BitVec 32}
  (T : Bug03TryTrace sd sdAfter sm sName sDev32 rName rDev32 tape pt)

abbrev newPriv : PrivateKey := ⟨clampScalar ⟨tape.take 32, T.h32⟩⟩
abbrev newPub : PublicKey := ⟨⟨x25519Pubkey T.newPriv.bytes.toList, hs_x25519Pubkey_len _⟩⟩
abbrev prevCtr : BitVec 32 := if T.oldSc.chainKey.index == 0#32 then 0#32 else T.oldSc.chainKey.index - 1#32
abbrev skBs : List (BitVec 8) := T.oldSc.ratchetKey.privateKey.bytes.toList
abbrev ch0 : ProtoChainData := mkBug03Ch0 sm T.oldSc T.recvCk
abbrev rcChs1 : List ProtoChainData := T.rcChs0 ++ [T.ch0]
abbrev rcChs2 : List ProtoChainData :=
  T.rcChs1.set T.tr.ratchet.receiverChains.length
    { T.ch0 with chainKey := some (.ofChainKey (step1 realCrypto.F T.recvCk)) }
abbrev scNew : SenderChain := ⟨⟨T.newPub, T.newPriv⟩, T.sendCk⟩
abbrev rs1 : RatchetState := mkBug03Rs1 T.tr sm T.oldSc T.recvCk T.sendCk T.rk2Bs tape T.h32
abbrev tr1 : TripleRatchet (List (BitVec 8)) := { T.tr with ratchet := T.rs1 }
abbrev trFinal : TripleRatchet (List (BitVec 8)) := { T.tr1 with pqrState := T.spqrOut.state }
abbrev sendCkBs : List (BitVec 8) := keyToBytes32 T.sendCk.key ++ leBytes32 T.sendCk.index

theorem hc2' :
    LibsignalBinary.Proofs.Protocol.RatchetKeys1.createChainEval
      CryptoVerification.LibsignalSpqrV1.sha256Compress T.rk1Bs sm.senderRatchetKey T.newPriv =
      .ok (T.rk2Bs, T.sendCk) :=
  T.hc2

theorem hmatch1 : RecvChainsMatchKeys T.rs1.receiverChains T.rcChs1 :=
  recvChainsMatchKeys_append_one sm.senderRatchetKey T.recvCk T.skBs

theorem hfind1 : T.rs1.findReceiverChainIndex sm.senderRatchetKey = some T.tr.ratchet.receiverChains.length :=
  findReceiverChainIndex_append_self (findReceiverChainIndex_none_of_key_none T.hfind_none)

theorem hci1 : T.rcChs1[T.tr.ratchet.receiverChains.length]? = some T.ch0 := by
  dsimp only [rcChs1, TryTraceBase.rcChs0]
  rw [← List.length_map (f := ProtoChainData.ofReceiverChain),
      List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl

end Bug03TryTrace

theorem unpack_bug03_try_trace {sd sdAfter : ProtoSessionData} {sm : SignalMessage}
    {senderName : List (BitVec 8)} {senderDev32 : BitVec 32} {senderDev : BitVec 8}
    {recipientName : List (BitVec 8)} {recipientDev32 : BitVec 32} {recipientDev : BitVec 8}
    {tape pt : List (BitVec 8)} {rik : IdentityKey}
    (hsd_tr : senderDev32.truncate 8 = senderDev) (hrd_tr : recipientDev32.truncate 8 = recipientDev)
    (hdom : synTryHappyDom sd sm senderName recipientName tape)
    (heval : evalTryDecryptBug03 realCrypto.F realPqxdhPrims.K synProtocolOps
      sd sm senderName senderDev recipientName recipientDev tape = .ok (pt, sdAfter, rik)) :
    Nonempty (Bug03TryTrace sd sdAfter sm senderName senderDev32 recipientName recipientDev32 tape pt) := by
  obtain ⟨hdom_tr, localIk, remoteIk, hloc, hrem, hsame, tr, htr⟩ := hdom
  obtain ⟨hrem_ne, _, hrcs_map, _, hmaxj, _, _, hpqr_len, hpqr_val, hlen_le,
    _, hfind_none, hsc_some, hctr0, htape32, hpqr_gr⟩ := hdom_tr tr htr
  cases hsc : tr.ratchet.senderChain with
  | none => rw [hsc] at hsc_some; simp at hsc_some
  | some oldSc =>
    have hself := ratchetIsSelfSend_false hloc hrem_ne hrem hsame
    have h32 : (tape.take 32).length = 32 := by simp [List.length_take]; omega
    unfold evalTryDecryptBug03 at heval
    cases hclean : evalTryDecryptWithState realCrypto.F realPqxdhPrims.K synProtocolOps
        sd sm senderName senderDev recipientName recipientDev tape with
    | panic => rw [hclean] at heval; nomatch heval
    | err => rw [hclean] at heval; nomatch heval
    | ok v =>
      rcases v with ⟨pt0, sdClean, rik0⟩; rw [hclean] at heval; dsimp only at heval
      simp only [hself, htr] at heval; rw [hfind_none, hsc] at heval
      simp only [hlen_le, ↓reduceIte] at heval; injection heval with htuple
      have hpt0 : pt0 = pt := congrArg Prod.fst htuple
      have hsd_b03 : { sdClean with
          receiverChains := setNthRecvChainPriv tr.ratchet.receiverChains.length
            oldSc.ratchetKey.privateKey.bytes.toList sdClean.receiverChains } = sdAfter :=
        congrArg (fun x => x.2.1) htuple
      subst hpt0; unfold evalTryDecryptWithState at hclean
      simp only [hloc, hrem, isEmpty_false_of_not hrem_ne, hsame, Except.map, Bool.false_eq_true,
        ↓reduceIte, htr, hfind_none, Except.toOption] at hclean
      unfold evalDhRatchetStep at hclean; rw [hsc] at hclean; dsimp only at hclean
      cases hc1 : synProtocolOps.createChainEval (keyToBytes32 tr.ratchet.rootKey)
          sm.senderRatchetKey oldSc.ratchetKey.privateKey with
      | error _ => rw [hc1] at hclean; nomatch hclean
      | ok p1 =>
        rcases p1 with ⟨rk1Bs, recvCk⟩; rw [hc1] at hclean; dsimp only at hclean
        have ⟨hrk1_32, hrecv_idx0⟩ := createChainEval_ok_props (F := realCrypto.F) hc1
        simp only [h32, ↓reduceDIte] at hclean
        cases hc2 : synProtocolOps.createChainEval rk1Bs sm.senderRatchetKey
            ⟨clampScalar ⟨tape.take 32, h32⟩⟩ with
        | error _ => rw [hc2] at hclean; nomatch hclean
        | ok p2 =>
          rcases p2 with ⟨rk2Bs, sendCk⟩; rw [hc2] at hclean; dsimp only at hclean
          have ⟨hrk2_32, _⟩ := createChainEval_ok_props (F := realCrypto.F) hc2
          rw [show (tr.ratchet.receiverChains ++ [(⟨sm.senderRatchetKey, some recvCk, []⟩ : ReceiverChain)]).length - 5 = 0 by simp; omega,
              List.drop_zero] at hclean
          have hevict : synProtocolOps.dhRatchetEvict = true := rfl
          have hcommit : synProtocolOps.commitSpqrState = true := rfl
          have hvm : synProtocolOps.verifyMacEval = fun F sm a b c d => sm.verifyMacWithAddresses F a b c d := rfl
          have hcmk_ops : synProtocolOps.consumeMkEval = fun F => RatchetState.consumeMessageKey F := rfl
          simp only [hevict, hcommit, eq_self, ↓reduceIte, hvm, hcmk_ops] at hclean
          rw [consumeMessageKey_append_zero _ hfind_none hctr0 hrecv_idx0 rfl] at hclean; dsimp only at hclean
          obtain ⟨spqrOut, salt, hspqr, hsalt, hmac, haes, hsd_cl⟩ := unpack_spqr_mac_aes hsd_tr hrd_tr hclean
          refine ⟨⟨⟨localIk, remoteIk, tr, oldSc, rk1Bs, recvCk, spqrOut, salt,
            hloc, hrem_ne, hrem, hsame, htr, hrcs_map, hfind_none, hsc, hlen_le, hmaxj,
            hpqr_len, hpqr_val, hpqr_gr, hctr0, hc1, hrk1_32, hrecv_idx0, hspqr, hsalt, hmac, haes⟩,
            h32, rk2Bs, sendCk, htape32, hc2, hrk2_32, ?_⟩⟩
          rw [← hsd_b03, ← hsd_cl]; dsimp only [applyTrProto]
          have hafter : synProtocolOps.trSessionAfter sd = { sd with receiverChains := [] } ∨
              synProtocolOps.trSessionAfter sd = { sd with receiverChains := [], pqRatchetState := [] } :=
            LibsignalBinary.Proofs.Protocol.TripleRatchet10a.tr_session_after_eq sd
          rcases hafter with ha | ha <;> (rw [ha]; dsimp only; rw [setNthRecvChainPriv_append_set])

abbrev mkBug11Rs1 (tr : TripleRatchet (List (BitVec 8))) (sm : SignalMessage)
    (rk1Bs : List (BitVec 8)) (recvCk : ChainKey) : RatchetState :=
  { tr.ratchet with
    rootKey := bytesToKey32 rk1Bs
    receiverChains := tr.ratchet.receiverChains ++ [⟨sm.senderRatchetKey, some recvCk, []⟩] }

abbrev mkBug11Rs2 (tr : TripleRatchet (List (BitVec 8))) (sm : SignalMessage)
    (rk1Bs : List (BitVec 8)) (recvCk : ChainKey) : RatchetState :=
  let rs1 := mkBug11Rs1 tr sm rk1Bs recvCk
  { rs1 with
    receiverChains := rs1.receiverChains.set tr.ratchet.receiverChains.length
      ⟨sm.senderRatchetKey, some (step1 realCrypto.F recvCk), []⟩ }

/-- Unpacked happy-path execution trace for `evalTryDecryptBug11`. -/
structure Bug11TryTrace (sd sdAfter : ProtoSessionData) (sm : SignalMessage)
    (senderName : List (BitVec 8)) (senderDev32 : BitVec 32)
    (recipientName : List (BitVec 8)) (recipientDev32 : BitVec 32)
    (pt : List (BitVec 8))
    extends TryTraceBase sd sm senderName senderDev32 recipientName recipientDev32 pt where
  hsd_eq :
    { applyTrProto { tr with ratchet := mkBug11Rs2 tr sm rk1Bs recvCk, pqrState := spqrOut.state }
        (synProtocolOps.trSessionAfter sd) with
      pendingPreKey := none, pendingKyberPreKey := none } = sdAfter

abbrev Bug11TryTraceOf {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} (I : TryDecryptIn m) :=
  Bug11TryTrace I.sd I.sdAfter I.sm I.senderName I.senderDev32 I.recipientName I.recipientDev32 I.pt

namespace Bug11TryTrace

variable {sd sdAfter : ProtoSessionData} {sm : SignalMessage}
  {sName rName pt : List (BitVec 8)} {sDev32 rDev32 : BitVec 32}
  (T : Bug11TryTrace sd sdAfter sm sName sDev32 rName rDev32 pt)

abbrev rc0 : ReceiverChain := ⟨sm.senderRatchetKey, some T.recvCk, []⟩
abbrev ch0 : ProtoChainData := ProtoChainData.ofReceiverChain T.rc0
abbrev rs1 : RatchetState := mkBug11Rs1 T.tr sm T.rk1Bs T.recvCk
abbrev rs2 : RatchetState := mkBug11Rs2 T.tr sm T.rk1Bs T.recvCk
abbrev tr1 : TripleRatchet (List (BitVec 8)) := { T.tr with ratchet := T.rs1 }
abbrev tr2 : TripleRatchet (List (BitVec 8)) := { T.tr with ratchet := T.rs2 }
abbrev tr3 : TripleRatchet (List (BitVec 8)) := { T.tr2 with pqrState := T.spqrOut.state }

theorem hfind_ci : T.rs1.findReceiverChainIndex sm.senderRatchetKey = some T.tr.ratchet.receiverChains.length :=
  findReceiverChainIndex_append_self (findReceiverChainIndex_none_of_key_none T.hfind_none)

theorem hget_ci : T.rs1.receiverChains[T.tr.ratchet.receiverChains.length]? = some T.rc0 := by
  dsimp only [rs1]; rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl

theorem hrs2_proto_eq (block : BitVec 64 → Nat → SepProp) (p : BitVec 64) :
    RatchetStateOwnProto block p .full T.rs1
        ((T.rs1.receiverChains.map .ofReceiverChain).set T.tr.ratchet.receiverChains.length
          { T.ch0 with chainKey := some (.ofChainKey (step1 realCrypto.F T.recvCk)) }) =
      RatchetStateOwn block p .full T.rs2 := by
  rw [ratchetStateOwn_eq_proto]
  have hmap : (T.rs1.receiverChains.map .ofReceiverChain).set T.tr.ratchet.receiverChains.length
        { T.ch0 with chainKey := some (.ofChainKey (step1 realCrypto.F T.recvCk)) } =
      (T.rs1.receiverChains.set T.tr.ratchet.receiverChains.length
        ⟨sm.senderRatchetKey, some (step1 realCrypto.F T.recvCk), []⟩).map .ofReceiverChain := by
    rw [List.map_set]; rfl
  rw [hmap]; rfl

end Bug11TryTrace

theorem unpack_bug11_try_trace {sd sdAfter : ProtoSessionData} {sm : SignalMessage}
    {senderName : List (BitVec 8)} {senderDev32 : BitVec 32} {senderDev : BitVec 8}
    {recipientName : List (BitVec 8)} {recipientDev32 : BitVec 32} {recipientDev : BitVec 8}
    {tape pt : List (BitVec 8)} {rik : IdentityKey}
    (hsd_tr : senderDev32.truncate 8 = senderDev) (hrd_tr : recipientDev32.truncate 8 = recipientDev)
    (hdom : synTryHappyDom sd sm senderName recipientName tape)
    (heval : evalTryDecryptBug11 realCrypto.F realPqxdhPrims.K synProtocolOps
      sd sm senderName senderDev recipientName recipientDev tape = .ok (pt, sdAfter, rik)) :
    Nonempty (Bug11TryTrace sd sdAfter sm senderName senderDev32 recipientName recipientDev32 pt) := by
  obtain ⟨hdom_tr, localIk, remoteIk, hloc, hrem, hsame, tr, htr⟩ := hdom
  obtain ⟨hrem_ne, _, hrcs_map, _, hmaxj, _, _, hpqr_len, hpqr_val, hlen_le,
    _, hfind_none, hsc_some, hctr0, _, hpqr_gr⟩ := hdom_tr tr htr
  cases hsc : tr.ratchet.senderChain with
  | none => rw [hsc] at hsc_some; simp at hsc_some
  | some oldSc =>
    have hself := ratchetIsSelfSend_false hloc hrem_ne hrem hsame
    unfold evalTryDecryptBug11 at heval; dsimp only at heval
    simp only [hself, htr, hfind_none, Except.toOption] at heval
    unfold evalDhRatchetStepBug11 at heval; rw [hsc] at heval; dsimp only at heval
    cases hc1 : synProtocolOps.createChainEval (keyToBytes32 tr.ratchet.rootKey)
        sm.senderRatchetKey oldSc.ratchetKey.privateKey with
    | error _ => rw [hc1] at heval; nomatch heval
    | ok p1 =>
      rcases p1 with ⟨rk1Bs, recvCk⟩; rw [hc1] at heval; dsimp only at heval
      have ⟨hrk1_32, hrecv_idx0⟩ := createChainEval_ok_props (F := realCrypto.F) hc1
      rw [show (tr.ratchet.receiverChains ++ [(⟨sm.senderRatchetKey, some recvCk, []⟩ : ReceiverChain)]).length - 5 = 0 by simp; omega,
          List.drop_zero, ← hsc] at heval
      have hcmk_ops : synProtocolOps.consumeMkEval = fun F => RatchetState.consumeMessageKey F := rfl
      simp only [hcmk_ops] at heval
      rw [consumeMessageKey_append_zero _ hfind_none hctr0 hrecv_idx0 rfl] at heval; dsimp only at heval
      obtain ⟨spqrOut, salt, hspqr, hsalt, hmac, haes, hsd_cl⟩ := unpack_spqr_mac_aes hsd_tr hrd_tr heval
      refine ⟨⟨⟨localIk, remoteIk, tr, oldSc, rk1Bs, recvCk, spqrOut, salt,
        hloc, hrem_ne, hrem, hsame, htr, hrcs_map, hfind_none, hsc, hlen_le, hmaxj,
        hpqr_len, hpqr_val, hpqr_gr, hctr0, hc1, hrk1_32, hrecv_idx0, hspqr, hsalt, hmac, haes⟩, ?_⟩⟩
      dsimp only; rw [← hsd_cl]
      rw [applyTrProto_trSessionAfter_eq (pops := synProtocolOps) _ sd
        (LibsignalBinary.Proofs.Protocol.TripleRatchet10a.tr_session_after_eq sd)]

/-- Shared stack budget bounds for frame size `sz` (`1520` for Bug03, `1344` for Bug11). -/
structure TryStackBudgets {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (sz : Nat) : Prop where
  stkSz : sz ≤ tryDecryptStackNeed m synProtocolOps
  stkCall : synProtocolOps.callStack ≤ tryDecryptStackNeed m synProtocolOps - sz
  stkM32 : 32 + m.mallocStackNeed ≤ tryDecryptStackNeed m synProtocolOps - sz
  stkM48 : 48 + m.mallocStackNeed ≤ tryDecryptStackNeed m synProtocolOps - sz
  stkMalloc : m.mallocStackNeed ≤ tryDecryptStackNeed m synProtocolOps - sz
  stkFree : m.freeStackNeed ≤ tryDecryptStackNeed m synProtocolOps - sz
  stkAes : 4016 + max 256 (max m.mallocStackNeed (max m.freeStackNeed synProtocolOps.callStack)) ≤
    tryDecryptStackNeed m synProtocolOps - sz

private theorem mk_tryStackBudgets {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) {sz : Nat} (hsz : sz ≤ 1520) : TryStackBudgets m sz := by
  have hcallSt : synProtocolOps.callStack = 262144 := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (dsimp only [tryDecryptStackNeed]; try rw [hcallSt]; omega)

/-- Bundled stack/heap budgets for `Bug03TryDecrypt`. -/
structure Bug03Budgets {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ctLen physAvail slotsAvail : Nat) : Prop
    extends TryStackBudgets m 1520 where
  stkCmk : 480 + max 5120 (max m.mallocStackNeed m.freeStackNeed) ≤
    tryDecryptStackNeed m synProtocolOps - 1520
  stkTrApply : trApplyStackNeed m ≤ tryDecryptStackNeed m synProtocolOps - 1520
  stk80 : 80 ≤ tryDecryptStackNeed m synProtocolOps - 1520
  trApplyP : trApplyPhysNeed ≤ synProtocolOps.callPhys
  trApplyS : trApplySlotsNeed ≤ synProtocolOps.callSlots
  totP : 7 * synProtocolOps.callPhys + synProtocolOps.spqrRecvPhys +
    2 * mallocPhysCost 33 + 5 * mallocPhysCost 32 + mallocPhysCost ctLen ≤
    tryDecryptPhysCost synProtocolOps ctLen
  totS : 7 * synProtocolOps.callSlots + synProtocolOps.spqrRecvSlots +
    2 * mallocSlotsCost 33 + 5 * mallocSlotsCost 32 + mallocSlotsCost ctLen ≤
    tryDecryptSlotsCost synProtocolOps ctLen
  paLe : tryDecryptPhysCost synProtocolOps ctLen ≤ physAvail
  saLe : tryDecryptSlotsCost synProtocolOps ctLen ≤ slotsAvail

theorem bug03_tryDecrypt_budgets {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ctLen physAvail slotsAvail : Nat)
    (hpa : tryDecryptPhysCost synProtocolOps ctLen ≤ physAvail)
    (hsa : tryDecryptSlotsCost synProtocolOps ctLen ≤ slotsAvail) :
    Bug03Budgets m ctLen physAvail slotsAvail := by
  have hpc32 : mallocPhysCost 32 ≤ 200000 := by decide
  have hsc32 : mallocSlotsCost 32 ≤ 64 := by decide
  have hpc33 : mallocPhysCost 33 ≤ 200000 := by decide
  have hsc33 : mallocSlotsCost 33 ≤ 64 := by decide
  have hcallP : synProtocolOps.callPhys = 5500000 := rfl
  have hcallS : synProtocolOps.callSlots = 896 := rfl
  have hcallSt : synProtocolOps.callStack = 262144 := rfl
  have hcmkP : synProtocolOps.consumeMkPhys = CONSUME_MK_POOL_PHYS := rfl
  have hcmkS : synProtocolOps.consumeMkSlots = CONSUME_MK_POOL_SLOTS := rfl
  refine ⟨mk_tryStackBudgets m (by decide), ?_, ?_, ?_, ?_, ?_, ?_, ?_, hpa, hsa⟩ <;>
  · dsimp only [tryDecryptPhysCost, tryDecryptSlotsCost, tryDecryptStackNeed,
      trApplyPhysNeed, trApplySlotsNeed, trApplyStackNeed]
    try rw [hcallP]
    try rw [hcmkP]
    try rw [hcallS]
    try rw [hcmkS]
    try rw [hcallSt]
    try dsimp only [CONSUME_MK_POOL_PHYS, CONSUME_MK_POOL_SLOTS]
    omega

/-- Bundled stack/heap budgets for `Bug11TryDecrypt`. -/
structure Bug11Budgets {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ctLen physAvail slotsAvail : Nat) : Prop
    extends TryStackBudgets m 1344 where
  cmkP2 : 2 * mallocPhysCost 32 ≤ synProtocolOps.consumeMkPhys
  cmkS2 : 2 * mallocSlotsCost 32 ≤ synProtocolOps.consumeMkSlots
  totP : 6 * synProtocolOps.callPhys + synProtocolOps.consumeMkPhys + synProtocolOps.spqrRecvPhys +
    2 * mallocPhysCost 33 + mallocPhysCost 32 + mallocPhysCost ctLen ≤
    tryDecryptPhysCost synProtocolOps ctLen
  totS : 6 * synProtocolOps.callSlots + synProtocolOps.consumeMkSlots + synProtocolOps.spqrRecvSlots +
    2 * mallocSlotsCost 33 + mallocSlotsCost 32 + mallocSlotsCost ctLen ≤
    tryDecryptSlotsCost synProtocolOps ctLen
  paLe : tryDecryptPhysCost synProtocolOps ctLen ≤ physAvail
  saLe : tryDecryptSlotsCost synProtocolOps ctLen ≤ slotsAvail

theorem bug11_tryDecrypt_budgets {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ctLen physAvail slotsAvail : Nat)
    (hpa : tryDecryptPhysCost synProtocolOps ctLen ≤ physAvail)
    (hsa : tryDecryptSlotsCost synProtocolOps ctLen ≤ slotsAvail) :
    Bug11Budgets m ctLen physAvail slotsAvail := by
  have hcmkP : 2 * mallocPhysCost 32 ≤ synProtocolOps.consumeMkPhys := by
    dsimp only [synProtocolOps, LibsignalBinary.Proofs.Cli.LinkBudgets.cliProtocolOps, CONSUME_MK_POOL_PHYS]; decide
  have hcmkS : 2 * mallocSlotsCost 32 ≤ synProtocolOps.consumeMkSlots := by
    dsimp only [synProtocolOps, LibsignalBinary.Proofs.Cli.LinkBudgets.cliProtocolOps, CONSUME_MK_POOL_SLOTS]; decide
  refine ⟨mk_tryStackBudgets m (by decide), hcmkP, hcmkS, ?_, ?_, hpa, hsa⟩ <;>
    (dsimp only [tryDecryptPhysCost, tryDecryptSlotsCost]; omega)

end BugInjection.Proofs.Computational.SynRatchet.TryDecryptCommon
