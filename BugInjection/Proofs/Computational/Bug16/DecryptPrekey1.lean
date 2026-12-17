/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Computational.Bug16.DecryptPrekey0 -- proof-setup: allow-public-import
public import BugInjection.Proofs.Computational.Bug16.Kit -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol1
public import LibsignalBinary.Proofs.Runtime.Defs
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol2
import LibsignalBinary.Proofs.Cli.RatchetClone0
import LibsignalBinary.Proofs.Cli.RatchetDrop1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt1
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2a

/-!
# `Synthetic/Bug16` `message_decrypt_prekey::{closure#0}` Phase 1 (`+0x0000 → +0x36e8`)

Proves the concrete witness front-half (`load_session = Ok(None)` → `is_trusted = Ok(true)` →
`promote_matching_session = Ok(false)` → `get_signed_pre_key = Ok` → `get_kyber_pre_key = Ok` →
dummy error alloc/drop → `pm.preKeyId = none` → `+0x36e8`) on `bug16MdpClosureAtom`.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048

public section

namespace BugInjection.Proofs.Computational.Bug16.DecryptPrekey1

open LibsignalBinary.Proofs.Runtime.Defs (openatCap)
open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved
  CodeAtomLoaded StackBelow Reaches regsOwn
  ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToU128 ptsToUninit fdCredit fsEntries
  emp_sepConj sepConj_emp sepConj_assoc sepConj_mono sepConj_mono_left sepConj_mono_right
  sepConj_elim_left sepConj_elim_right sepExists_intro sepExists_elim
  pure_sepConj_elim_left pure_sepConj_intro_left ptsTo_append stackBelow_free_uninit
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30)
open VerifiedLibraries.RustStd (
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
)
open CryptoGames.LibsignalSession (ShaCompress KeyPair IdentityKey)
open CryptoGames.LibsignalSessionApi (KyberPayload PreKeySignalMessage)
open CryptoVerification.RecordCodecs (SignedPreKeyRecordStructure)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open LibsignalBinary.Generated.Cli (
  cst8Atom
  lanon_003f00a79e91920624d59726495b7b90_46Atom
  lanon_003f00a79e91920624d59726495b7b90_48Atom
  lanon_003f00a79e91920624d59726495b7b90_49Atom
  lanon_003f00a79e91920624d59726495b7b90_51Atom
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord resultOkNeg2Word speTagBaseWord
  RustVecVecU8Own RustBoxSliceOwn KeyPairAt KemKeyPairOwn
  SignalProtocolErrorValOwn SignalProtocolErrorAnyOwn
  OptSessionStructureOwn SessionRecordRawOwn
)
open LibsignalBinary.Proofs.Cli.HrmSpecs (DirChanges)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (
  addressTextBytes decimalBytes SignedPreKeyRecordStructureOwn
  OptPreKeyIdAt OptKyberPayloadOwn PreKeySignalMessageOwn CliAddressRef CliAddressOwn DirOwn
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (
  sessionStoreVtAtom identityStoreVtAtom preKeyStoreVtAtom
  signedPreKeyStoreVtAtom kyberPreKeyStoreVtAtom getKyberPreKeyFutVtAtom
  noopRetSpec_frameX16 noopRetSpec_frameX30 DirValidRead SpkFileBounded dirGetOpt
  sessionsDirBytes identitiesDirBytes signedPreKeysDirBytes
  oneTimeKyberDirBytes lastResortKyberDirBytes
  evalLoadSession evalPeerIdentity evalGetSignedPreKey evalGetKyberPreKey
  LoadSessionPollResultOwn PollReadyBoolResultOwn PollReadySignedPreKeyResultOwn
  BoxedFuture16IdOwn
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs (
  boxed24AddrTraitSpec boxed16IdTraitSpec
  loadSessionSpec loadSessionPollSpec isTrustedIdentitySpec isTrustedIdentityPollSpec
  getSignedPreKeySpec getSignedPreKeyPollSpec getKyberPreKeySpec getKyberPreKeyPollSpec
  boxed24AddrTraitSpec_frameX16 boxed24AddrTraitSpec_frameX30
  isTrustedIdentitySpec_frameX16 isTrustedIdentitySpec_frameX30
  boxed16IdTraitSpec_frameX16 boxed16IdTraitSpec_frameX30
  loadSessionPollSpec_frameX16 loadSessionPollSpec_frameX30
  isTrustedIdentityPollSpec_frameX16 isTrustedIdentityPollSpec_frameX30
  getSignedPreKeyPollSpec_frameX16 getSignedPreKeyPollSpec_frameX30
  getKyberPreKeyPollSpec_frameX16 getKyberPreKeyPollSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (
  curveKeyPairDecode BoxSliceRegsOwn PromoteMatchingResultOwn CurveKeyPairSerdeResultOwn
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 (
  kemKeyPairOpt kemKeyPairHeapAfter
  publicKeySerializeSpec_frameX16 publicKeySerializeSpec_frameX30
  curveKeyPairSerdeFromPubPrivSpec_frameX16 curveKeyPairSerdeFromPubPrivSpec_frameX30
  kemKeyPairFromPubPrivSpec_frameX16 kemKeyPairFromPubPrivSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol2 (
  sessionRecordPromoteMatchingSpec_frameX16 sessionRecordPromoteMatchingSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliStoresSpqrOps)
open LibsignalBinary.Proofs.Cli.StoresDropSpe (
  dropGlueSpeAnySpec_frameX16 dropGlueSpeAnySpec_frameX30
)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (
  shiftAtomPl shiftAtomPl_no_veneers
)
open LibsignalBinary.Proofs.Cli.HandshakeBase (pack_rustVecU8Own_full_exact)
open LibsignalBinary.Proofs.Cli.RatchetClone0 (pure_eq_emp ptsToU64_pair_eq)
open LibsignalBinary.Proofs.Cli.RatchetDrop1 (
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (split_ptsTo_word64 split_ptsTo_word128)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0 (
  MdpSavedRegs SimdV10To15Eq simdV10To15Eq_refl simdV10To15Eq_step
  BoxedFutRawOwn boxedFut24Addr_to_raw boxedFut32Trust_to_raw boxedFut16Id_to_raw
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront1 (
  MdpFrontArgs MdpArgsBlock peerTrustedBool
  regs_eq_of_fields simdV10To15Eq_upd sepImp_mp_swap
  reaches_pers_extract reaches_bupd_sub reaches_with_fut_vt split_ptsTo_word32
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2a (reaches_bind_framed)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2b (
  readSlice_7_0_4 readSlice_7_3_4 readSlice_8_1_4 readSlice_8_4_4
  writeSlice_7_0 writeSlice_7_3 zext64_trunc32 leBytes32_word32_4 orr_wzr_trunc32
  trunc8_zext64 obtain_bytes7 cap64_not_niche OptBlockOwn
  unpack_vecU8_full reaches_forget_vec_to_opt rustBoxSlice_ptr_lens split_kp_sret_1
)
open BugInjection.Proofs.Computational.Bug16.DecryptPrekey0
open BugInjection.Proofs.Computational.Bug16.Kit

attribute [local simp]
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  noopRetSpec_frameX16 noopRetSpec_frameX30
  boxed24AddrTraitSpec_frameX16 boxed24AddrTraitSpec_frameX30
  isTrustedIdentitySpec_frameX16 isTrustedIdentitySpec_frameX30
  boxed16IdTraitSpec_frameX16 boxed16IdTraitSpec_frameX30
  loadSessionPollSpec_frameX16 loadSessionPollSpec_frameX30
  isTrustedIdentityPollSpec_frameX16 isTrustedIdentityPollSpec_frameX30
  getSignedPreKeyPollSpec_frameX16 getSignedPreKeyPollSpec_frameX30
  getKyberPreKeyPollSpec_frameX16 getKyberPreKeyPollSpec_frameX30
  publicKeySerializeSpec_frameX16 publicKeySerializeSpec_frameX30
  sessionRecordPromoteMatchingSpec_frameX16 sessionRecordPromoteMatchingSpec_frameX30
  curveKeyPairSerdeFromPubPrivSpec_frameX16 curveKeyPairSerdeFromPubPrivSpec_frameX30
  kemKeyPairFromPubPrivSpec_frameX16 kemKeyPairFromPubPrivSpec_frameX30
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
  dropGlueSpeAnySpec_frameX16 dropGlueSpeAnySpec_frameX30
  readSlice_7_0_4 readSlice_7_3_4 readSlice_8_1_4 readSlice_8_4_4
  writeSlice_7_0 writeSlice_7_3 leBytes32_word32_4 zext64_trunc32 trunc8_zext64 orr_wzr_trunc32
  b16_setWidth64_append64 b16_truncate64_append64
  b16_leBytes128_word128_pair64 b16_leBytes128_append64
  b16_readSlice16_pair64 b16_word64_pair64_0 b16_word64_pair64_8 b16_zext128_trunc64

/-! ## 0. Shared Phase-1 State Abbreviations & Helpers -/

/-- Preserved outer future/saved-register header across Phases 1b–1d and 2a. -/
abbrev P1Header (pl : LinkPlacement) (block : BitVec 64 → Nat → SepProp)
    (a : MdpFrontArgs) (rb0 : MachineRegs) : SepProp :=
  ptsToUninit a.pollSretPtr 48 ∗ ptsToUninit a.futPtr 0x70 ∗
  MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
  SessionRecordRawOwn block (a.futPtr + 0xe0#64) .full [] none ∗
  ptsToUninit (a.futPtr + 0x250#64) 0x88 ∗ MdpSavedRegs (rb0.sp - 0x70#64) rb0

/-- Standard stack-frame slice shared across Phases 1c, 1d, and 2a. -/
abbrev P1BaseSp (a : MdpFrontArgs) (spF : BitVec 64) : SepProp :=
  ptsToUninit spF 0x80 ∗ ptsToU64 (spF + 0x80#64) .full (a.futPtr + 0x3a8#64) ∗
  ptsToUninit (spF + 0x88#64) 0x18 ∗ ptsToU64 (spF + 0xa0#64) .full a.pollSretPtr ∗
  ptsToU64 (spF + 0xa8#64) .full (a.futPtr + 0x502#64) ∗ ptsToU64 (spF + 0xb0#64) .full a.cxPtr ∗
  ptsToUninit (spF + 0xb8#64) 0xbe8

/-- Future + stack state after Phase 1a (`+0x057c`). -/
abbrev P1aState (pl : LinkPlacement) (a : MdpFrontArgs) (rb0 : MachineRegs) : SepProp :=
  ptsToUninit a.pollSretPtr 48 ∗ ptsToUninit a.futPtr 0x70 ∗
  MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗ ptsToUninit (a.futPtr + 0xe0#64) 0x708 ∗
  ptsToUninit (rb0.sp - 0xd10#64) 0xca0 ∗ MdpSavedRegs (rb0.sp - 0x70#64) rb0

/-- Active future + stack body at Phase 1b exit / Phase 1c entry (`+0x0ee0`). -/
abbrev P1bBody (pl : LinkPlacement) (a : MdpFrontArgs) (spF : BitVec 64) : SepProp :=
  Bug16PpiEnv pl a ∗ ptsToUninit (a.futPtr + 0x3a8#64) 0x60 ∗
  ptsToUninit (a.futPtr + 0x498#64) 0x69 ∗
  ptsToU8 (a.futPtr + 0x501#64) .full 0#8 ∗ ptsToU8 (a.futPtr + 0x502#64) .full 0#8 ∗
  ptsToUninit (a.futPtr + 0x503#64) 0x2e5 ∗
  ptsToUninit spF 0x80 ∗ ptsToU64 (spF + 0x80#64) .full (a.futPtr + 0x3a8#64) ∗
  ptsToUninit (spF + 0x88#64) 0x10 ∗ ptsToU64 (spF + 0x98#64) .full (a.futPtr + 0x3a0#64) ∗
  ptsToU64 (spF + 0xa0#64) .full a.pollSretPtr ∗
  ptsToU64 (spF + 0xa8#64) .full (a.futPtr + 0x502#64) ∗
  ptsToU64 (spF + 0xb0#64) .full a.cxPtr ∗ ptsToUninit (spF + 0xb8#64) 0xbe8

/-- Mid-Phase-1c body at `+0x1364` between `b16_phase1c1_get_spk_ok` and `b16_phase1c2_copy_spk_ok`. -/
private abbrev P1c1Body (pl : LinkPlacement) (block : BitVec 64 → Nat → SepProp)
    (a : MdpFrontArgs) (spF : BitVec 64) (ourSpkKp : KeyPair)
    (pubLen capPub capPriv capSig : Nat) (pubPtr privPtr sigPtr : BitVec 64) : SepProp :=
  Bug16PpiEnv pl a ∗ ptsToUninit (a.futPtr + 0x3a8#64) 64 ∗
  ptsToUninit (a.futPtr + 0x3e8#64) 0x20 ∗ ptsToUninit (a.futPtr + 0x498#64) 0x69 ∗
  ptsToU8 (a.futPtr + 0x501#64) .full 0#8 ∗ ptsToU8 (a.futPtr + 0x502#64) .full 0#8 ∗
  ptsToUninit (a.futPtr + 0x503#64) 5 ∗ ptsToUninit (a.futPtr + 0x508#64) 8 ∗
  ptsToUninit (a.futPtr + 0x510#64) 8 ∗ ptsToUninit (a.futPtr + 0x518#64) 0x2d0 ∗
  ptsToUninit spF 0x58 ∗ ptsToU64 (spF + 0x58#64) .full sigPtr ∗
  ptsToU64 (spF + 0x60#64) .full (BitVec.ofNat 64 pubLen) ∗ ptsToUninit (spF + 0x68#64) 16 ∗
  ptsToU64 (spF + 0x78#64) .full pubPtr ∗ ptsToU64 (spF + 0x80#64) .full (a.futPtr + 0x3a8#64) ∗
  ptsToUninit (spF + 0x88#64) 0x10 ∗ ptsToU64 (spF + 0x98#64) .full (BitVec.ofNat 64 capPriv) ∗
  ptsToU64 (spF + 0xa0#64) .full a.pollSretPtr ∗
  ptsToU64 (spF + 0xa8#64) .full (a.futPtr + 0x502#64) ∗ ptsToU64 (spF + 0xb0#64) .full a.cxPtr ∗
  ptsToU64 (spF + 0xb8#64) .full (BitVec.ofNat 64 capSig) ∗ ptsToU64 (spF + 0xc0#64) .full privPtr ∗
  ptsToUninit (spF + 0xc8#64) 0x348 ∗ ptsToUninit (spF + 0x410#64) 8 ∗
  ptsToUninit (spF + 0x418#64) 1 ∗ ptsToUninit (spF + 0x419#64) 79 ∗
  ptsToUninit (spF + 0x468#64) 0x4f8 ∗ ptsToUninit (spF + 0x960#64) 7 ∗
  ptsToUninit (spF + 0x967#64) 0x159 ∗
  CurveKeyPairSerdeResultOwn block (spF + 0xac0#64) .full (.ok ourSpkKp) ∗
  ptsToUninit (spF + 0xb08#64) 0x198 ∗
  OptBlockOwn block pubPtr capPub ∗ OptBlockOwn block privPtr capPriv ∗
  OptBlockOwn block sigPtr capSig

/-- Active future + stack body at Phase 1c exit / Phase 1d entry (`+0x0970`). -/
abbrev P1cBody (pl : LinkPlacement) (block : BitVec 64 → Nat → SepProp)
    (a : MdpFrontArgs) (spF : BitVec 64) (kp : KyberPayload) (kpkFut : BitVec 64) : SepProp :=
  Bug16PpiEnv pl a ∗ ptsToUninit (a.futPtr + 0x3e8#64) 0x20 ∗
  ptsToUninit (a.futPtr + 0x498#64) 0x69 ∗
  ptsToU8 (a.futPtr + 0x501#64) .full 0#8 ∗ ptsToU8 (a.futPtr + 0x502#64) .full 0#8 ∗
  ptsToUninit (a.futPtr + 0x503#64) 5 ∗
  ptsToU64 (a.futPtr + 0x508#64) .full kpkFut ∗
  ptsToU64 (a.futPtr + 0x510#64) .full (pl.atomAddr getKyberPreKeyFutVtAtom.id) ∗
  ptsToUninit (a.futPtr + 0x518#64) 0x2d0 ∗
  BoxedFuture16IdOwn block kpkFut a.kyberPreKeyStorePtr kp.preKeyId 0#8 ∗ P1BaseSp a spF

/-- Active future + stack body at Phase 1d exit / Phase 2a entry (`+0x36e8`). -/
abbrev P1dBody (pl : LinkPlacement) (block : BitVec 64 → Nat → SepProp)
    (a : MdpFrontArgs) (spF : BitVec 64) (kpkPub kpkSec : List (BitVec 8)) : SepProp :=
  Bug16PpiEnv pl a ∗ KemKeyPairOwn block (a.futPtr + 0x3e8#64) .full kpkPub kpkSec ∗
  ptsToU64 (a.futPtr + 0x498#64) .full (a.ctPtr + 0x90#64) ∗
  ptsToUninit (a.futPtr + 0x4a0#64) 0x61 ∗
  ptsToU8 (a.futPtr + 0x501#64) .full 1#8 ∗ ptsToU8 (a.futPtr + 0x502#64) .full 0#8 ∗
  ptsToUninit (a.futPtr + 0x503#64) 0x2e5 ∗ P1BaseSp a spF

theorem b16_split_pair (p x y q : BitVec 64) (hq : p + 8#64 = q := by bv_omega) :
    ptsTo p .full (leBytes64 x ++ leBytes64 y) = (ptsToU64 p .full x ∗ ptsToU64 q .full y) :=
  hq ▸ (ptsToU64_pair_eq p x y).symm

theorem b16_join_pair (p x y q : BitVec 64) (hq : p + 8#64 = q := by bv_omega) :
    (ptsToU64 p .full x ∗ ptsToU64 q .full y) = ptsTo p .full (leBytes64 x ++ leBytes64 y) :=
  hq ▸ ptsToU64_pair_eq p x y

private theorem b16_cap_niche2 {c : Nat} (hc : c < 2 ^ 63) :
    BitVec.ofNat 64 c + 2#64 ≠ 0#64 := by
  intro h; apply (cap64_not_niche hc).1; dsimp only [resultOkNeg2Word]; bv_omega

private theorem b16_repack_kpOpt (block : BitVec 64 → Nat → SepProp) (ctPtr : BitVec 64)
    (dqCt : Dfrac) (pm : PreKeySignalMessage) (kp : KyberPayload) (pad4 : List (BitVec 8))
    (hkp : pm.kyberPayload = some kp) (h24 : (ctPtr + 0x90#64).toNat + 24 ≤ 2 ^ 64)
    (hl4 : pad4.length = 4) :
    (RustBoxSliceOwn block (ctPtr + 0x90#64) dqCt kp.ciphertext ∗
      ptsToU32 (ctPtr + 0xa0#64) dqCt kp.preKeyId ∗ ptsTo (ctPtr + 0xa4#64) dqCt pad4) ⊢
      OptKyberPayloadOwn block (ctPtr + 0x90#64) dqCt pm.kyberPayload := by
  rw [hkp]; unfold OptKyberPayloadOwn; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine Entails.trans ?_ (sepExists_intro _ pad4)
  rw [pure_eq_emp ⟨h24, hl4⟩, emp_sepConj]; exact Entails.rfl

private theorem kemKeyPairHeapAfter_eq_some {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) {pubBs privBs ek dk : List (BitVec 8)} (pa sa : Nat)
    (hsome : kemKeyPairOpt pubBs privBs = some (ek, dk)) :
    kemKeyPairHeapAfter m pubBs privBs pa sa =
      m.Heap (pa - mallocPhysCost 1568 - mallocPhysCost 3168)
        (sa - mallocSlotsCost 1568 - mallocSlotsCost 3168) := by
  unfold kemKeyPairOpt at hsome; split at hsome
  · rename_i hc; simp only [Bool.and_eq_true] at hc
    unfold kemKeyPairHeapAfter; simp [hc.1.1.1, hc.1.1.2, hc.1.2, hc.2]
  · cases hsome

private theorem split_tail360_for_load (p : BitVec 64) {bs : List (BitVec 8)}
    (hl : bs.length = 360) :
    ptsTo p .full bs =
      (ptsToU64 p .full (word64OfBytesLE bs 0) ∗
        ptsToU32 (p + 8#64) .full (word32OfBytesLE (bs.drop 8) 0) ∗
        ptsToU128 (p + 12#64) .full (word128OfBytesLE (bs.drop 12) 0) ∗
        ptsToU128 (p + 28#64) .full (word128OfBytesLE (bs.drop 28) 0) ∗
        ptsToU32 (p + 44#64) .full (word32OfBytesLE (bs.drop 44) 0) ∗
        ptsTo (p + 48#64) .full (bs.drop 48)) := by
  rw [split_ptsTo_word64 p (n := 352) (by omega),
    split_ptsTo_word32 (p + 8#64) (n := 348) (by simp [hl]),
    split_ptsTo_word128 ((p + 8#64) + 4#64) (n := 332) (by simp [hl]),
    split_ptsTo_word128 (((p + 8#64) + 4#64) + 16#64) (n := 316) (by simp [hl]),
    split_ptsTo_word32 ((((p + 8#64) + 4#64) + 16#64) + 16#64) (n := 312) (by simp [hl])]
  simp only [List.drop_drop, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]

section Phase1

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
variable {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
variable {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
variable {abortPre Frame : SepProp} {post : BitVec 64 → SepProp}

/-! ## 1. Phase 1a: Entry & `load_session = Ok(None)` (`+0x0000 → +0x057c`) -/

/-- Steps `+0x0000 → +0x057c`: prologue, `load_session`, `poll_load_session = Ok(None)`,
`memcpy 312`, `loadSessionFut` drop, and `cmn x24, #1` branch to `+0x057c`. -/
theorem b16_phase1a_load_session_ok
    (d : Bug16MdpDeps pl ctx m F K pops sops abortPre) (a : MdpFrontArgs)
    {rb0 : MachineRegs} {rem pa sa : Nat} {dqR dqSess dqFs : Dfrac}
    {entries : FsPath → Option FsEntry} {chSess : DirChanges}
    {rName : List (BitVec 8)} {rDev : BitVec 8}
    (ha : Bug16MdpArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3344 ≤ rb0.sp.toNat)
    (hrem : 3344 + 48 + m.mallocStackNeed + m.freeStackNeed + sops.pollStack ≤ rem)
    (hpa : mallocPhysCost 24 + sops.sessPollPhys ≤ pa)
    (hsa : mallocSlotsCost 24 + sops.sessPollSlots ≤ sa)
    (hrn_len : rName.length ≤ 8180)
    (hv_sess : DirValidRead entries sessionsDirBytes chSess (addressTextBytes rName rDev))
    (hb_sess : ∀ bs, dirGetOpt entries sessionsDirBytes chSess (addressTextBytes rName rDev) = some bs →
      bs ≠ [] → sops.sessDeserBounded bs)
    (hload : evalLoadSession sops.sessDec entries chSess rName rDev = some none)
    (hx0 : rb0.x0 = a.pollSretPtr) (hx1 : rb0.x1 = a.futPtr) (hx2 : rb0.x2 = a.cxPtr)
    (hk : ∀ pa1 sa1 (r1 : MachineRegs),
      pa - (mallocPhysCost 24 + sops.sessPollPhys) ≤ pa1 →
      sa - (mallocSlotsCost 24 + sops.sessPollSlots) ≤ sa1 →
      B16CoreRegs rb0 r1 a →
      r1.x21 = a.futPtr + 0xe0#64 → r1.x26 = a.futPtr + 0x2d8#64 → r1.x27 = a.cxPtr →
      Reaches onExit (pl.atomAddr bug16MdpClosureAtom.id + 0x057c#64)
        (ctx ∗ regsOwn r1 ∗ StackBelow (rb0.sp - 0xd10#64) (rem - 3344) ∗
          P1aState pl a rb0 ∗
          DirOwn m.Block a.sessionStorePtr (pl.atomAddr cst8Atom.id) 8 dqSess chSess ∗
          CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
          openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa1 sa1 ∗ Frame) post) :
    Reaches onExit (pl.atomAddr bug16MdpClosureAtom.id)
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp rem ∗ ptsToUninit a.pollSretPtr 48 ∗
        Bug16MdpFutureInitOwn pl a.futPtr a.ctPtr a.remoteAddrPtr a.localAddrPtr
          a.sessionStorePtr a.identityStorePtr a.preKeyStorePtr a.signedPreKeyStorePtr
          a.kyberPreKeyStorePtr a.csprngPtr ∗
        DirOwn m.Block a.sessionStorePtr (pl.atomAddr cst8Atom.id) 8 dqSess chSess ∗
        CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
        openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa sa ∗ Frame) post := by
  let spF := rb0.sp - 0xd10#64
  have hfut_lt : a.futPtr.toNat + 0x7e8 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
  have hsp_lt : spF.toNat + 0xca0 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have h410_al : (spF + 0x410#64).toNat % 8 = 0 := by dsimp only [spF]; bv_omega
  have h410_368 : (spF + 0x410#64).toNat + 368 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  -- Carve 3344 = 0x70 + 0xca0 stack bytes
  have hcarve : StackBelow rb0.sp rem ⊢
      StackBelow spF (rem - 3344) ∗ ptsToUninit spF 0xca0 ∗
      ptsToUninit (rb0.sp - 0x70#64) 0x70 := by
    have h1 := stackBelow_free_uninit (sp := rb0.sp) (rem := rem - 0x70) (frame := 0x70) (by omega)
    rw [show rem - 0x70 + 0x70 = rem by omega] at h1
    have h2 := stackBelow_free_uninit (sp := rb0.sp - 0x70#64) (rem := rem - 3344)
      (frame := 0xca0) (by bv_omega)
    rw [show (rb0.sp - 0x70#64) - 0xca0#64 = spF by dsimp only [spF]; bv_omega,
      show rem - 3344 + 0xca0 = rem - 0x70 by omega] at h2
    exact Entails.trans (Entails.of_eq h1.symm)
      (Entails.trans (sepConj_mono_left _ (Entails.of_eq h2.symm)) (by sep_perm))
  refine b16_apply hcarve (hk := ?_)
  b16_split_uninit (rb0.sp - 0x70#64), 0x70, [16, 16, 16, 16, 16, 16, 16]
  b16_split_uninit spF, 0xca0, [8, 0xd0, 312, 32, 4, 0x1dc, 368, 0x720]
  dsimp only [Bug16MdpFutureInitOwn]
  -- Window 1: +0x0000..+0x0058
  rw [show pl.atomAddr bug16MdpClosureAtom.id =
    pl.atomAddr bug16MdpClosureAtom.id + 0#64 by bv_omega]
  b16_enter d b16Win0000Atom b16Win0000Atom_ok 0
  rw [regs_eq_of_fields rb0 { rb0 with x0 := a.pollSretPtr, x1 := a.futPtr, x2 := a.cxPtr }
    (h0 := hx0) (h1 := hx1) (h2 := hx2)]
  sym_steps to 0x24
  rw [show (rb0.sp - 112#64) - 3232#64 = spF by dsimp only [spF]; bv_omega]
  sym_steps; sym_bind_regs r0
  exit_b16_to ctx 0x018c#64
  have hsaved : (ptsTo (rb0.sp - 112#64) .full
      (leBytes64 (rb0.simd.v9.truncate 64) ++ leBytes64 (rb0.simd.v8.truncate 64)) ∗
      ptsTo ((rb0.sp - 112#64) + 16#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
      ptsTo ((rb0.sp - 112#64) + 32#64) .full (leBytes64 rb0.x28 ++ leBytes64 rb0.x27) ∗
      ptsTo ((rb0.sp - 112#64) + 48#64) .full (leBytes64 rb0.x26 ++ leBytes64 rb0.x25) ∗
      ptsTo ((rb0.sp - 112#64) + 64#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗
      ptsTo ((rb0.sp - 112#64) + 80#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
      ptsTo ((rb0.sp - 112#64) + 96#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19)) =
      MdpSavedRegs (rb0.sp - 0x70#64) rb0 := rfl
  sep_rw [Entails.of_eq hsaved, bupd_u64 spF]
  have hargs0 := b16_args_to_pairs7 pl a.futPtr a
  dsimp only [MdpArgsBlock] at hargs0
  sep_rw [Entails.of_eq hargs0]
  b16_split_uninit (a.futPtr + 0x70#64), 0x260, [32, 32, 32, 16, 0x1f0]
  b16_split_uninit (a.futPtr + 0x2d1#64), 0x517, [7, 8, 8, 0x500]
  refine reaches_pers_extract d.vt_sess_load (hk := ?_)
  refine reaches_with_fut_vt d.vt_load_session (hk := ?_)
  refine b16_apply (cliAddressOwn_split m.Block a.remoteAddrPtr dqR rName rDev) (hk := ?_)
  sym_open_inv as ⟨pad7R, hpad7R⟩
  -- Window 2: +0x018c..+0x0258
  b16_enter d b16Win018cAtom b16Win018cAtom_ok 0x18c [0x94, 0xc0]
  have hsimd0 : SimdV10To15Eq rb0 r0 := simdV10To15Eq_upd (simdV10To15Eq_refl rb0)
  rw [regs_eq_of_fields r0
    { r0 with
      sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr, x25 := spF + 0x3a0#64,
      x26 := a.futPtr + 0x2d8#64, x27 := a.cxPtr, x28 := spF + 0x210#64, x29 := rb0.sp - 0x60#64 }
    (h29 := by dsimp only [r0]; bv_omega)]
  sym_steps to 0x28; simp only [b16_truncate64_append64]
  sym_steps to 0x30; sym_step; sym_bind_regs rCallL
  have hsimdCL : SimdV10To15Eq rb0 rCallL := simdV10To15Eq_upd hsimd0
  have hmc24 : mallocPhysCost 24 ≤ pa ∧ mallocSlotsCost 24 ≤ sa := ⟨by omega, by omega⟩
  refine b16_blr (rb := rCallL) (cap := rem - 3344) (d.load_session_ok a.sessionStorePtr a.remoteAddrPtr pa sa) hspF_al
    (by dsimp [loadSessionSpec, boxed24AddrTraitSpec]; omega)
    (by dsimp only [loadSessionSpec, boxed24AddrTraitSpec]
        rw [pure_eq_emp ⟨rfl, rfl, hmc24.1, hmc24.2⟩, emp_sepConj]; sep_frame; exact Entails.rfl)
    fun rL hcsL => ?_
  dsimp only [loadSessionSpec, boxed24AddrTraitSpec]; sym_open_inv as ⟨hvt_l⟩
  have hsimdL : SimdV10To15Eq rb0 rL := simdV10To15Eq_step hsimdCL hcsL
  b16_rw_cs_x1 rCallL hcsL hvt_l
  sym_steps to 0x4c; sym_step; sym_bind_regs rCallP
  have hsimdCP : SimdV10To15Eq rb0 rCallP := simdV10To15Eq_upd hsimdL
  refine b16_blr (rb := rCallP) (cap := rem - 3344)
    (d.poll_load_session_ok (spF + 0x410#64) rL.x0 a.sessionStorePtr a.remoteAddrPtr
      dqSess dqR dqFs entries chSess rName rDev (pa - mallocPhysCost 24) (sa - mallocSlotsCost 24))
    hspF_al (by dsimp [loadSessionPollSpec]; omega)
    (by dsimp only [loadSessionPollSpec]
        rw [pure_eq_emp ⟨rfl, rfl, h410_al, h410_368, hrn_len, hv_sess, hb_sess, by omega, by omega⟩,
          emp_sepConj]
        sep_frame; exact Entails.rfl)
    fun rP hcsP => ?_
  dsimp only [loadSessionPollSpec]; sym_open_inv as ⟨pa1, sa1, hpa1, hsa1⟩
  rw [hload]; dsimp only [LoadSessionPollResultOwn]; sym_open_inv as ⟨tail360, _, htl360⟩
  have hsimdP : SimdV10To15Eq rb0 rP := simdV10To15Eq_step hsimdCP hcsP
  have h360_sp := split_tail360_for_load ((spF + 0x410#64) + 8#64) htl360
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h360_sp
  sep_rw [Entails.of_eq h360_sp]
  refine reaches_bupd_sub (boxedFut24Addr_to_raw m.Block rL.x0 a.sessionStorePtr a.remoteAddrPtr 1#8)
    (by sep_frame; exact Entails.rfl) ?_
  dsimp only [BoxedFutRawOwn]; sym_open_inv as ⟨hls_ne, hls_al, hls_lt⟩
  b16_rw_cs rCallP hcsP
  have htail312_len : (tail360.drop 48).length = 312 := by simp [htl360]
  sym_steps to 0x94
  b16_call_simd (liftB16SymOk b16Win018cAtom 0x18c (d.memcpy_uninit_ok .full (tail360.drop 48))),
    rb0, hsimdP, rM, hcsM, hsimdM
  sym_steps to 0xa4
  b16_drop_fut_and_free ctx d b16Win018cAtom 0x18c 0xb0#64 rPreD spF (rem - 3344) hspF_al
    rb0 hsimdM rL.x0 24 pa1 sa1 rF hcsF hsimdF
  sym_steps; sym_bind_regs r4c4
  exit_b16_to ctx 0x04c4#64
  -- Window 3: +0x04c4..+0x04d0
  b16_enter d b16Win04c4Atom b16Win04c4Atom_ok 0x4c4
  sym_steps; sym_bind_regs r1
  exit_b16_to ctx 0x057c#64
  -- Repack CliAddressOwn & forget temporary stack/future slots
  sep_rw [sepImp_mp_swap
    (CliAddressRef m.Block a.remoteAddrPtr dqR rName rDev ∗ ptsTo (a.remoteAddrPtr + 25#64) dqR pad7R)
    (CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev)]
  simp only [b16_leBytes128_append64, b16_word128_leBytes64_4_16]
  sep_rw [Entails.of_eq (b16_pack_mdpArgsBlock pl (a.futPtr + 0x70#64) a)]
  b16_forget [bupd_raw a.futPtr, bupd_raw (a.futPtr + 0x10#64),
    bupd_raw (a.futPtr + 0x20#64), bupd_raw (a.futPtr + 0x30#64),
    bupd_raw (a.futPtr + 0x40#64), bupd_raw (a.futPtr + 0x50#64),
    bupd_raw (a.futPtr + 0x60#64)]
  b16_merge_uninit a.futPtr, 0x70, [0x10, 0x10, 0x10, 0x10, 0x10, 0x10, 0x10]
  sep_rw [bupd_u8 (a.futPtr + 0x2d0#64), bupd_u64 (a.futPtr + 0x2d8#64),
    bupd_u64 (a.futPtr + 0x2e0#64)]
  b16_merge_uninit (a.futPtr + 0xe0#64), 0x708, [0x1f0, 1, 7, 8, 8, 0x500]
  sep_rw [Entails.of_eq h360_sp.symm]
  sep_rw [bupd_u64 (spF + 0x410#64), bupd_pts (spF + 0x418#64) htl360]
  b16_merge_uninit (spF + 0x410#64), 368, [8, 360]
  b16_forget [bupd_pts (spF + 0xd8#64) htail312_len, bupd_raw (spF + 0x210#64),
    bupd_u32 (spF + 0x230#64)]
  b16_merge_uninit spF, 0xca0, [8, 0xd0, 312, 32, 4, 0x1dc, 368, 0x720]
  exact Reaches.mono_pre (by dsimp only [P1aState, spF]; sep_perm)
    (hk pa1 sa1 r1 (by omega) (by omega) ⟨rfl, rfl, rfl, rfl, simdV10To15Eq_upd hsimdF⟩
      rfl rfl rfl)

/-! ## 2. Phase 1b: `is_trusted = Ok(true)` & `promote_matching_session = Ok(false)` (`+0x057c → +0x0ee0`) -/

/-- Steps `+0x057c → +0x0ee0`: initializes empty `SessionRecord`, runs `is_trusted_identity = Ok(true)`,
populates `Bug16PpiEnv`, calls `PublicKey::serialize` + `promote_matching_session = Ok(false)`,
frees the serialized base key, and branches on `pm.messageVersion ≠ 3` to `+0x0ee0`. -/
theorem b16_phase1b_trust_and_promote_ok
    (d : Bug16MdpDeps pl ctx m F K pops sops abortPre) (a : MdpFrontArgs)
    {rb0 r1 : MachineRegs} {rem pa1 sa1 : Nat} {dqCt dqR dqIdPeers dqFs : Dfrac}
    {entries : FsPath → Option FsEntry} {chIdPeers : DirChanges}
    {pm : PreKeySignalMessage} {innerAddrs : Option (List (BitVec 8))}
    {rName : List (BitVec 8)} {rDev : BitVec 8} {peerOpt : Option IdentityKey}
    (ha : Bug16MdpArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3344 ≤ rb0.sp.toNat)
    (hrem : 48 + m.mallocStackNeed + m.freeStackNeed + sops.pollStack + pops.callStack ≤ rem)
    (hpa1 : mallocPhysCost 32 + sops.pollPhys + mallocPhysCost 33 + pops.callPhys ≤ pa1)
    (hsa1 : mallocSlotsCost 32 + sops.pollSlots + mallocSlotsCost 33 + pops.callSlots ≤ sa1)
    (hrn_len : rName.length ≤ 8180)
    (hv_id : DirValidRead entries identitiesDirBytes chIdPeers rName)
    (hpeer : evalPeerIdentity entries chIdPeers rName = some peerOpt)
    (htrusted : peerTrustedBool peerOpt pm.identityKey = true)
    (hpm_bnd : pops.promoteMatchingBounded [] none)
    (hpm_eval : pops.promoteMatch [] none pm.messageVersion.toNat pm.baseKey.serialize =
      some (false, [], none))
    (hver_ne3 : pm.messageVersion ≠ 3#8)
    (hcore : B16CoreRegs rb0 r1 a)
    (hx21 : r1.x21 = a.futPtr + 0xe0#64) (hx26 : r1.x26 = a.futPtr + 0x2d8#64) (hx27 : r1.x27 = a.cxPtr)
    (hk : ∀ pa2 sa2 (r2 : MachineRegs),
      pa1 - (mallocPhysCost 32 + sops.pollPhys + mallocPhysCost 33 + pops.callPhys) ≤ pa2 →
      sa1 - (mallocSlotsCost 32 + sops.pollSlots + mallocSlotsCost 33 + pops.callSlots) ≤ sa2 →
      B16CoreRegs rb0 r2 a →
      r2.x8 = a.ctPtr → r2.x23 = a.signedPreKeyStorePtr →
      r2.x26 = pl.atomAddr signedPreKeyStoreVtAtom.id → r2.x27 = a.cxPtr →
      r2.x28 = (rb0.sp - 0xd10#64) + 0xac0#64 →
      Reaches onExit (pl.atomAddr bug16MdpClosureAtom.id + 0x0ee0#64)
        (ctx ∗ regsOwn r2 ∗ StackBelow (rb0.sp - 0xd10#64) rem ∗
          P1Header pl m.Block a rb0 ∗ P1bBody pl a (rb0.sp - 0xd10#64) ∗
          PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
          DirOwn m.Block (a.identityStorePtr + 40#64)
            (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 dqIdPeers chIdPeers ∗
          CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
          openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa2 sa2 ∗ Frame) post) :
    Reaches onExit (pl.atomAddr bug16MdpClosureAtom.id + 0x057c#64)
      (ctx ∗ regsOwn r1 ∗ StackBelow (rb0.sp - 0xd10#64) rem ∗
        P1aState pl a rb0 ∗
        PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
        DirOwn m.Block (a.identityStorePtr + 40#64)
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 dqIdPeers chIdPeers ∗
        CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
        openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa1 sa1 ∗ Frame) post := by
  let spF := rb0.sp - 0xd10#64
  rcases hcore with ⟨hsp, hx19, hx20, hx29, hsimd1⟩
  have hfut_lt : a.futPtr.toNat + 0x7e8 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
  have hfut_al : a.futPtr.toNat % 16 = 0 := ha.2.2.2.2.1
  have hsp_lt : spF.toNat + 0xca0 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have h410_al : (spF + 0x410#64).toNat % 8 = 0 := by dsimp only [spF]; bv_omega
  have h410_48 : (spF + 0x410#64).toNat + 48 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have h410_16 : (spF + 0x410#64).toNat + 16 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hid_80 : a.identityStorePtr.toNat + 80 ≤ 2 ^ 64 := by
    dsimp only [Bug16MdpArgsValid] at ha; omega
  have he0_ne : a.futPtr + 0xe0#64 ≠ 0#64 := by bv_omega
  have he0_al : (a.futPtr + 0xe0#64).toNat % 8 = 0 := by bv_omega
  dsimp only [P1aState, PreKeySignalMessageOwn]; sym_open_inv as ⟨pad7Pm, hct_248, hpad7Pm⟩
  refine b16_apply (cliAddressOwn_split m.Block a.remoteAddrPtr dqR rName rDev) (hk := ?_)
  sym_open_inv as ⟨pad7R, hpad7R⟩
  have hargs70_sp : MdpArgsBlock pl (a.futPtr + 0x70#64) a =
      (ptsTo (a.futPtr + 0x70#64) .full (leBytes64 a.ctPtr ++ leBytes64 a.remoteAddrPtr) ∗
        ptsToU64 (a.futPtr + 0x80#64) .full a.localAddrPtr ∗
        ptsToU64 (a.futPtr + 0x88#64) .full a.sessionStorePtr ∗
        ptsToU64 (a.futPtr + 0x90#64) .full (pl.atomAddr sessionStoreVtAtom.id) ∗
        ptsTo (a.futPtr + 0x98#64) .full (leBytes64 a.identityStorePtr ++ leBytes64 (pl.atomAddr identityStoreVtAtom.id)) ∗
        ptsTo (a.futPtr + 0xa8#64) .full (leBytes64 a.preKeyStorePtr ++ leBytes64 (pl.atomAddr preKeyStoreVtAtom.id)) ∗
        ptsTo (a.futPtr + 0xb8#64) .full (leBytes64 a.signedPreKeyStorePtr ++ leBytes64 (pl.atomAddr signedPreKeyStoreVtAtom.id)) ∗
        ptsTo (a.futPtr + 0xc8#64) .full (leBytes64 a.kyberPreKeyStorePtr ++ leBytes64 (pl.atomAddr kyberPreKeyStoreVtAtom.id)) ∗
        ptsToU64 (a.futPtr + 0xd8#64) .full a.csprngPtr) := by
    dsimp only [MdpArgsBlock]
    rw [← ptsToU64_pair_eq (a.futPtr + 0x70#64), ← ptsToU64_pair_eq (a.futPtr + 0x98#64),
      ← ptsToU64_pair_eq (a.futPtr + 0xa8#64), ← ptsToU64_pair_eq (a.futPtr + 0xb8#64),
      ← ptsToU64_pair_eq (a.futPtr + 0xc8#64)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
  sep_rw [Entails.of_eq hargs70_sp]
  b16_split_uninit (a.futPtr + 0xe0#64), 0x708, [16, 16, 336, 0x88, 16, 8, 8, 32, 32, 8, 32, 32, 16, 8, 8, 1, 7, 8, 8, 0x50, 0x90, 8, 0x20, 0x41, 1, 1, 0x2e5]
  b16_split_uninit (a.futPtr + 0x408#64), 0x90, [8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8]
  b16_split_uninit (a.futPtr + 0x4a0#64), 0x20, [8, 8, 8, 8]
  b16_split_uninit spF, 0xca0, [0x80, 8, 0x10, 16, 8, 8, 8, 8, 0x348, 48, 0x860]
  refine reaches_pers_extract d.vt_id_trusted (hk := ?_)
  refine reaches_with_fut_vt d.vt_is_trusted_id (hk := ?_)
  -- Window 4: +0x057c..+0x0738
  b16_enter d b16Win057cAtom b16Win057cAtom_ok 0x57c [0x124]
  refine b16_reaches_with_roSub b16Win057cAtom b16Cst16Off20Atom 0x57c
    (Entails.trans (sepConj_elim_right _ _) d.cst16_20_ro) (hk := ?_)
  rw [regs_eq_of_fields r1
    { r1 with
      sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr, x21 := a.futPtr + 0xe0#64,
      x26 := a.futPtr + 0x2d8#64, x27 := a.cxPtr, x29 := rb0.sp - 0x60#64 }
    (hsp := hsp) (h19 := hx19) (h20 := hx20) (h21 := hx21) (h26 := hx26) (h27 := hx27) (h29 := hx29)]
  sym_steps to 0x4c; simp only [b16_leBytes128_append64]
  have hre2d8 : (ptsTo (a.futPtr + 0x2d8#64) .full (leBytes64 a.ctPtr ++ leBytes64 a.remoteAddrPtr) ∗
      ptsTo (a.futPtr + 0x2e8#64) .full (leBytes64 a.localAddrPtr) ∗
      ptsTo (a.futPtr + 0x2f0#64) .full (leBytes64 (a.futPtr + 0xe0#64)) ∗
      ptsTo (a.futPtr + 0x2f8#64) .full (leBytes64 a.identityStorePtr ++
        leBytes64 (pl.atomAddr identityStoreVtAtom.id) ++
        (leBytes64 a.preKeyStorePtr ++ leBytes64 (pl.atomAddr preKeyStoreVtAtom.id))) ∗
      ptsTo (a.futPtr + 0x318#64) .full (leBytes64 a.signedPreKeyStorePtr ++
        leBytes64 (pl.atomAddr signedPreKeyStoreVtAtom.id) ++
        (leBytes64 a.kyberPreKeyStorePtr ++ leBytes64 (pl.atomAddr kyberPreKeyStoreVtAtom.id)))) =
      (ptsToU64 (a.futPtr + 0x2d8#64) .full a.ctPtr ∗
        ptsTo (a.futPtr + 0x2e0#64) .full (leBytes64 a.remoteAddrPtr ++ leBytes64 a.localAddrPtr ++
          (leBytes64 (a.futPtr + 0xe0#64) ++ leBytes64 a.identityStorePtr)) ∗
        ptsTo (a.futPtr + 0x300#64) .full (leBytes64 (pl.atomAddr identityStoreVtAtom.id) ++
          leBytes64 a.preKeyStorePtr ++ (leBytes64 (pl.atomAddr preKeyStoreVtAtom.id) ++
          leBytes64 a.signedPreKeyStorePtr)) ∗
        ptsTo (a.futPtr + 0x320#64) .full (leBytes64 (pl.atomAddr signedPreKeyStoreVtAtom.id) ++
          leBytes64 a.kyberPreKeyStorePtr) ∗
        ptsToU64 (a.futPtr + 0x330#64) .full (pl.atomAddr kyberPreKeyStoreVtAtom.id)) := by
    rw [← ptsToU64_pair_eq (a.futPtr + 0x2d8#64), b16_ptsTo_u64x4, b16_ptsTo_u64x4,
      b16_ptsTo_u64x4, b16_ptsTo_u64x4, ← ptsToU64_pair_eq (a.futPtr + 0x320#64)]
    dsimp only [ptsToU64]; simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
  sep_rw [Entails.of_eq hre2d8]
  sym_steps to 0x84; simp only [b16_truncate64_append64]
  sym_steps to 0x90; sym_step; sym_bind_regs rCallT
  have hsimdCT : SimdV10To15Eq rb0 rCallT := simdV10To15Eq_upd hsimd1
  have hmc32 : mallocPhysCost 32 ≤ pa1 ∧ mallocSlotsCost 32 ≤ sa1 := ⟨by omega, by omega⟩
  refine b16_blr (rb := rCallT) (cap := rem)
    (d.is_trusted_id_ok a.identityStorePtr a.remoteAddrPtr (a.ctPtr + 0xc8#64) 1#8 pa1 sa1)
    hspF_al (by dsimp [isTrustedIdentitySpec]; omega)
    (by dsimp only [isTrustedIdentitySpec]
        rw [pure_eq_emp ⟨rfl, rfl, rfl, by simp [rCallT], hmc32.1, hmc32.2⟩, emp_sepConj]
        sep_frame; exact Entails.rfl)
    fun rT hcsT => ?_
  dsimp only [isTrustedIdentitySpec]; sym_open_inv as ⟨hvt_t⟩
  have hsimdT : SimdV10To15Eq rb0 rT := simdV10To15Eq_step hsimdCT hcsT
  b16_rw_cs_x1 rCallT hcsT hvt_t
  sym_steps to 0xac; sym_step; sym_bind_regs rCallTP
  have hsimdCTP : SimdV10To15Eq rb0 rCallTP := simdV10To15Eq_upd hsimdT
  refine b16_blr (rb := rCallTP) (cap := rem)
    (d.poll_is_trusted_id_ok (spF + 0x410#64) rT.x0 a.identityStorePtr a.remoteAddrPtr
      (a.ctPtr + 0xc8#64) 1#8 dqIdPeers dqR dqCt dqFs entries chIdPeers rName rDev
      pm.identityKey (pa1 - mallocPhysCost 32) (sa1 - mallocSlotsCost 32))
    hspF_al (by dsimp [isTrustedIdentityPollSpec]; omega)
    (by dsimp only [isTrustedIdentityPollSpec]
        rw [pure_eq_emp ⟨rfl, rfl, h410_al, h410_48, hid_80, hrn_len, hv_id, by omega, by omega⟩,
          emp_sepConj]
        sep_frame; exact Entails.rfl)
    fun rTP hcsTP => ?_
  dsimp only [isTrustedIdentityPollSpec]; sym_open_inv as ⟨paT, saT, hpaT, hsaT⟩
  have htr_sub : ∀ {pc : BitVec 64} {P R : SepProp} {f : Option IdentityKey → Bool},
      (P ⊢ PollReadyBoolResultOwn m.Block (spF + 0x410#64) (Option.map f (some peerOpt)) ∗ R) →
      f peerOpt = true →
      Reaches onExit pc (PollReadyBoolResultOwn m.Block (spF + 0x410#64) (some true) ∗ R) post →
      Reaches onExit pc P post := fun hperm hf hk =>
    Reaches.mono_pre (Entails.trans hperm (by rw [Option.map_some, hf]; exact Entails.rfl)) hk
  rw [hpeer]
  refine htr_sub (by sep_frame; exact Entails.rfl)
    (by cases peerOpt with | none => rfl | some known => exact htrusted) ?_
  dsimp only [PollReadyBoolResultOwn]; sym_open_inv as ⟨tail39, _, htl39⟩
  have hsimdTP : SimdV10To15Eq rb0 rTP := simdV10To15Eq_step hsimdCTP hcsTP
  refine reaches_bupd_sub
    (boxedFut32Trust_to_raw m.Block rT.x0 a.identityStorePtr a.remoteAddrPtr (a.ctPtr + 0xc8#64) 1#8 1#8)
    (by sep_frame; exact Entails.rfl) ?_
  dsimp only [BoxedFutRawOwn]; sym_open_inv as ⟨htf_ne, htf_al, htf_lt⟩
  b16_rw_cs rCallTP hcsTP
  sym_steps to 0x108
  b16_drop_fut_and_free ctx d b16Win057cAtom 0x57c 0x114#64 rPreTD spF rem hspF_al
    rb0 hsimdTP rT.x0 32 paT saT rTF hcsTF hsimdTF
  have hre340 : (ptsTo (a.futPtr + 0x340#64) .full (leBytes64 a.remoteAddrPtr ++
        (leBytes64 a.localAddrPtr ++ (leBytes64 (a.futPtr + 0xe0#64) ++ leBytes64 a.identityStorePtr))) ∗
      ptsTo (a.futPtr + 0x360#64) .full (leBytes64 (pl.atomAddr identityStoreVtAtom.id) ++
        (leBytes64 a.preKeyStorePtr ++ (leBytes64 (pl.atomAddr preKeyStoreVtAtom.id) ++
        leBytes64 a.signedPreKeyStorePtr))) ∗
      ptsTo (a.futPtr + 0x380#64) .full (leBytes64 (pl.atomAddr signedPreKeyStoreVtAtom.id) ++
        leBytes64 a.kyberPreKeyStorePtr)) =
      (ptsToU64 (a.futPtr + 0x340#64) .full a.remoteAddrPtr ∗
        ptsToU64 (a.futPtr + 0x348#64) .full a.localAddrPtr ∗
        ptsToU64 (a.futPtr + 0x350#64) .full (a.futPtr + 0xe0#64) ∗
        ptsToU64 (a.futPtr + 0x358#64) .full a.identityStorePtr ∗
        ptsToU64 (a.futPtr + 0x360#64) .full (pl.atomAddr identityStoreVtAtom.id) ∗
        ptsToU64 (a.futPtr + 0x368#64) .full a.preKeyStorePtr ∗
        ptsToU64 (a.futPtr + 0x370#64) .full (pl.atomAddr preKeyStoreVtAtom.id) ∗
        ptsToU64 (a.futPtr + 0x378#64) .full a.signedPreKeyStorePtr ∗
        ptsToU64 (a.futPtr + 0x380#64) .full (pl.atomAddr signedPreKeyStoreVtAtom.id) ∗
        ptsToU64 (a.futPtr + 0x388#64) .full a.kyberPreKeyStorePtr) := by
    rw [b16_ptsTo_u64x4_r, b16_ptsTo_u64x4_r, ← ptsToU64_pair_eq (a.futPtr + 0x380#64)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
  simp only [b16_leBytes128_append64, List.append_assoc, b16_word128_leBytes64_4_16]
  sep_rw [Entails.of_eq hre340,
    Entails.of_eq (b16_split_pair (spF + 0x98#64) (a.futPtr + 0x3a0#64) a.pollSretPtr (spF + 0xa0#64))]
  sym_steps; sym_bind_regs r838
  exit_b16_to ctx 0x0838#64
  -- Pack empty SessionRecordRawOwn at a.futPtr + 0xe0
  refine b16_mat_uninit (a.futPtr + 0x100#64) 336 (hk := fun t336 ht336 => ?_)
  have hsr_empty : (ptsTo (a.futPtr + 0xe0#64) .full (leBytes64 0#64 ++ leBytes64 8#64) ∗
      ptsTo (a.futPtr + 0xf0#64) .full (leBytes128 (word128OfBytesLE
        (AtomSep.Pure.readSlice b16Cst16Off20Atom.bytes 0 16) 0)) ∗
      ptsTo (a.futPtr + 0x100#64) .full t336) ⊢
      SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] none := by
    have hc20 : leBytes128 (word128OfBytesLE
        (AtomSep.Pure.readSlice b16Cst16Off20Atom.bytes 0 16) 0) =
        leBytes64 0#64 ++ leBytes64 vecNoneNicheWord := by decide
    rw [hc20, ← ptsToU64_pair_eq (a.futPtr + 0xe0#64), ← ptsToU64_pair_eq (a.futPtr + 0xf0#64)]
    unfold SessionRecordRawOwn RustVecVecU8Own OptSessionStructureOwn
    simp only [List.length_nil, BitVec.add_assoc, BitVec.reduceAdd]
    rw [pure_eq_emp (by bv_omega : (a.futPtr + 0xe0#64).toNat + 368 ≤ 2 ^ 64), emp_sepConj]
    refine Entails.trans ?_ (sepConj_mono (sepExists_intro _ (0 : Nat)) (sepExists_intro _ t336))
    refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ 8#64))
    simp only [↓reduceIte, sepConj_emp]
    rw [pure_eq_emp (⟨by bv_omega, Nat.le_refl 0, by decide, by decide, by decide, by decide, by decide⟩),
      emp_sepConj, pure_eq_emp (⟨by bv_omega, ht336⟩), emp_sepConj]
    sep_perm
  refine b16_apply hsr_empty (hk := ?_)
  sep_rw [bupd_u64 (spF + 0x410#64), bupd_u8 (spF + 0x418#64), bupd_pts (spF + 0x419#64) htl39]
  b16_merge_uninit (spF + 0x410#64), 48, [8, 1, 39]
  b16_split_uninit (spF + 0x410#64), 48, [16, 32]
  -- Window 5: +0x0838..+0x089c
  b16_enter d b16Win0838Atom b16Win0838Atom_ok 0x838 [0x34, 0x54]
  sym_steps
  b16_call_simd (liftB16SymOk b16Win0838Atom 0x838
    (d.hp.public_key_serialize_ok (a.ctPtr + 0xa8#64) dqCt pm.baseKey paT saT)),
    rb0, hsimdTF, rSer, hcsSer, hsimdSer
  dsimp only [BoxSliceRegsOwn]; sym_open_inv as ⟨hser_len, hser_ne, hser_lt, hser_x1⟩
  have hbk_len : pm.baseKey.serialize.length = 33 := by
    unfold CryptoGames.LibsignalSession.PublicKey.serialize; simp
  rw [hbk_len] at hser_len hser_lt hser_x1 ⊢
  simp only [show ¬(33 = 0) by decide, ↓reduceIte]
  rw [regs_eq_of_fields rSer { rSer with x1 := 33#64 } (h1 := hser_x1)]
  sym_steps
  have hver_lt : pm.messageVersion.toNat < 2 ^ 63 := by omega
  have hbk_lt63 : pm.baseKey.serialize.length < 2 ^ 63 := by rw [hbk_len]; decide
  have hbk_lt2 : rSer.x0.toNat + pm.baseKey.serialize.length ≤ 2 ^ 64 := by rw [hbk_len]; exact hser_lt
  have hbk_bv : (33#64 : BitVec 64) = BitVec.ofNat 64 pm.baseKey.serialize.length := by rw [hbk_len]
  b16_call_simd (liftB16SymOk b16Win0838Atom 0x838
    (d.hp.session_record_promote_matching_ok (spF + 0x410#64) (a.futPtr + 0xe0#64) rSer.x0 .full
      [] none pm.messageVersion.toNat pm.baseKey.serialize
      (paT - mallocPhysCost 33) (saT - mallocSlotsCost 33))),
    rb0, hsimdSer, rPm, hcsPm, hsimdPm
  sym_open_inv as ⟨pa2, sa2, hpa2, hsa2⟩
  rw [hpm_eval]; dsimp only [PromoteMatchingResultOwn]; sym_open_inv as ⟨pad7PmRes, _, hpad7Res⟩
  sym_steps; sym_bind_regs r8f8
  exit_b16_to ctx 0x08f8#64
  -- Window 6: +0x08f8..+0x0900
  b16_enter d b16Win08f8Atom b16Win08f8Atom_ok 0x8f8
  sym_steps; sym_bind_regs r9f0
  exit_b16_to ctx 0x09f0#64
  -- Window 7: +0x09f0..+0x0a14
  b16_enter d b16Win09f0Atom b16Win09f0Atom_ok 0x9f0 [0x10]
  sep_rw [bupd_pts rSer.x0 hbk_len]
  sym_steps
  b16_call_simd (liftB16SymOk b16Win09f0Atom 0x9f0 (d.dealloc_ok rSer.x0 33 pa2 sa2)),
    rb0, hsimdPm, rDF, hcsDF, hsimdDF
  sym_steps; sym_branch hbr_v3; swap
  · simp at hbr_v3; exfalso; apply hver_ne3; bv_omega
  sym_bind_regs r2
  exit_b16_to ctx 0x0ee0#64
  -- Repack PreKeySignalMessageOwn, CliAddressOwn, MdpArgsBlock, Bug16PpiEnv, stack
  refine b16_apply (b16_repack_pm m.Block a.ctPtr dqCt pm innerAddrs pad7Pm hct_248 hpad7Pm) (hk := ?_)
  sep_rw [sepImp_mp_swap
    (CliAddressRef m.Block a.remoteAddrPtr dqR rName rDev ∗ ptsTo (a.remoteAddrPtr + 25#64) dqR pad7R)
    (CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev)]
  sep_rw [Entails.of_eq hargs70_sp.symm]
  b16_forget [bupd_u64 (a.futPtr + 0x2d8#64), bupd_raw (a.futPtr + 0x2e0#64),
    bupd_raw (a.futPtr + 0x300#64), bupd_raw (a.futPtr + 0x320#64),
    bupd_u64 (a.futPtr + 0x330#64), bupd_u64 (a.futPtr + 0x338#64)]
  b16_merge_uninit (a.futPtr + 0x2d8#64), 104, [8, 32, 32, 16, 8, 8]
  sep_rw [bupd_u64 (a.futPtr + 0x348#64), bupd_u64 (a.futPtr + 0x350#64),
    bupd_u64 (a.futPtr + 0x358#64), bupd_u64 (a.futPtr + 0x360#64),
    bupd_u64 (a.futPtr + 0x368#64), bupd_u64 (a.futPtr + 0x370#64),
    bupd_u64 (a.futPtr + 0x378#64), bupd_u64 (a.futPtr + 0x380#64),
    bupd_u64 (a.futPtr + 0x388#64), bupd_u64 (a.futPtr + 0x390#64)]
  b16_merge_uninit (a.futPtr + 0x348#64), 80, [8, 8, 8, 8, 8, 8, 8, 8, 8, 8]
  sep_rw [bupd_u64 (a.futPtr + 0x3a8#64), bupd_u64 (a.futPtr + 0x3b0#64)]
  b16_merge_uninit (a.futPtr + 0x3a8#64), 0x60, [8, 8, 0x50]
  sep_rw [bupd_u64 (a.futPtr + 0x438#64), bupd_u64 (a.futPtr + 0x440#64),
    bupd_u64 (a.futPtr + 0x448#64), bupd_u64 (a.futPtr + 0x450#64),
    bupd_u64 (a.futPtr + 0x458#64), bupd_u64 (a.futPtr + 0x460#64),
    bupd_u64 (a.futPtr + 0x468#64), bupd_u64 (a.futPtr + 0x470#64)]
  b16_merge_uninit (a.futPtr + 0x438#64), 64, [8, 8, 8, 8, 8, 8, 8, 8]
  sep_rw [bupd_u64 (a.futPtr + 0x4a0#64), bupd_u64 (a.futPtr + 0x4a8#64),
    bupd_u64 (a.futPtr + 0x4b0#64), bupd_u64 (a.futPtr + 0x4b8#64)]
  b16_merge_uninit (a.futPtr + 0x498#64), 0x69, [8, 8, 8, 8, 8, 0x41]
  sep_rw [bupd_u64 (spF + 0xb8#64), bupd_u64 (spF + 0xc0#64),
    bupd_u64 (spF + 0x410#64), bupd_u8 (spF + 0x418#64), bupd_pts (spF + 0x419#64) hpad7Res]
  b16_merge_uninit (spF + 0xb8#64), 0xbe8, [8, 8, 0x348, 8, 1, 7, 32, 0x860]
  exact Reaches.mono_pre (by dsimp only [P1Header, P1bBody, Bug16PpiEnv, ptsToU8, ptsToU64, spF]; sep_perm)
    (hk pa2 sa2 r2 (by omega) (by omega) ⟨rfl, rfl, rfl, rfl, simdV10To15Eq_upd hsimdDF⟩
      rfl rfl rfl rfl rfl)

/-! ## 3. Phase 1c: `get_signed_pre_key = Ok`, `KeyPair`, `get_kyber_pre_key` (`+0x0ee0 → +0x0970`) -/

/-- Unaligned 64-byte `ourSpkKp` copy (`b16Win1364Atom` `+0x00..+0x70`: `spF + 0xac1` → `a.futPtr + 0x3a8`). -/
private theorem b16_copy_spk_1364
    [SepPersistent (CodeAtomLoaded b16Win1364Atom
      (shiftAtomPl pl bug16MdpClosureAtom.id b16Win1364Atom.id 0x1364) ∗ ctx)]
    (a : MdpFrontArgs) (rb0 r : MachineRegs) (spF : BitVec 64) (ourSpkKp : KeyPair)
    (ha : Bug16MdpArgsValid a) (hspF_al : spF.toNat % 16 = 0)
    (hr_sp : r.sp = spF) (hr_12 : r.x12 = spF + 0x960#64) (hr_19 : r.x19 = a.futPtr)
    (hr_28 : r.x28 = spF + 0xac0#64) (hsimd : SimdV10To15Eq rb0 r) :
    let plS := shiftAtomPl pl bug16MdpClosureAtom.id b16Win1364Atom.id 0x1364
    Reaches onExit (plS.atomAddr b16Win1364Atom.id)
      ((CodeAtomLoaded b16Win1364Atom plS ∗ ctx) ∗ regsOwn r ∗
        CurveKeyPairSerdeResultOwn m.Block (spF + 0xac0#64) .full (.ok ourSpkKp) ∗
        ptsToU64 (spF + 0x80#64) .full (a.futPtr + 0x3a8#64) ∗
        ptsToU64 (spF + 0xa8#64) .full (a.futPtr + 0x502#64) ∗
        ptsToUninit (spF + 0x410#64) 8 ∗ ptsToUninit (spF + 0x418#64) 1 ∗
        ptsToUninit (spF + 0x960#64) 7 ∗ ptsToUninit (a.futPtr + 0x3a8#64) 64)
      (fun pc' => ⌜pc' = plS.atomAddr b16Win1364Atom.id + 0x70#64⌝ ∗
        ∃ₛ r', ⌜r'.sp = spF ∧ r'.x19 = a.futPtr ∧ r'.x20 = r.x20 ∧
          r'.x21 = a.futPtr + 0x3a8#64 ∧ r'.x22 = r.x22 ∧ r'.x23 = a.futPtr + 0x502#64 ∧
          r'.x25 = r.x25 ∧ r'.x26 = r.x26 ∧ r'.x27 = r.x27 ∧ r'.x28 = spF + 0xac0#64 ∧
          r'.x29 = r.x29 ∧ SimdV10To15Eq rb0 r'⌝ ∗
        (CodeAtomLoaded b16Win1364Atom plS ∗ ctx) ∗
        regsOwn r' ∗ KeyPairAt (a.futPtr + 0x3a8#64) .full ourSpkKp ∗
        ptsToU64 (spF + 0x80#64) .full (a.futPtr + 0x3a8#64) ∗
        ptsToU64 (spF + 0xa8#64) .full (a.futPtr + 0x502#64) ∗
        ptsToUninit (spF + 0x410#64) 8 ∗ ptsToUninit (spF + 0x418#64) 1 ∗
        ptsToUninit (spF + 0x960#64) 7 ∗ ptsToUninit (spF + 0xac0#64) 72) := by
  dsimp only; have hfut_lt : a.futPtr.toNat + 0x7e8 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
  dsimp only [CurveKeyPairSerdeResultOwn]; sym_open_inv as ⟨pad7K, _, hl7K⟩
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, qMid0, wMid2, wMid3, qMid4, w55, a63, hsp_kp, hfold_kp⟩ :=
    split_kp_sret_1 (spF + 0xac0#64) (a.futPtr + 0x3a8#64) ourSpkKp (by bv_omega)
  refine b16_apply hsp_kp (hk := ?_)
  b16_split_uninit (a.futPtr + 0x3a8#64), 64, [7, 16, 8, 8, 16, 8, 1]
  refine b16_mat_uninit (spF + 0x960#64) 7 (hk := fun u7 hu7 => ?_)
  obtain ⟨u0, u1, u2, u3, u4, u5, u6, rfl⟩ := obtain_bytes7 hu7
  refine b16_mat_uninit (a.futPtr + 0x3a8#64) 7 (hk := fun d7 hd7 => ?_)
  obtain ⟨d0, d1, d2, d3, d4, d5, d6, rfl⟩ := obtain_bytes7 hd7
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [regs_eq_of_fields r
    { r with sp := spF, x12 := spF + 0x960#64, x19 := a.futPtr, x28 := spF + 0xac0#64 }
    (hsp := hr_sp) (h12 := hr_12) (h19 := hr_19) (h28 := hr_28)]
  sym_steps to 0x70
  simp only [AtomSep.Pure.readSlice, AtomSep.Pure.writeSlice, orr_wzr_trunc32, trunc8_zext64,
    leBytes32_word32_4, List.take, List.drop]
  refine b16_apply hfold_kp
    (by dsimp only [ptsToU8, ptsToU64, ptsToU128]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  sym_bind_regs rOut
  sep_rw [bupd_pts (spF + 0x410#64) rfl, bupd_pts (spF + 0x418#64) rfl,
    bupd_pts (spF + 0x960#64) rfl, bupd_pts (spF + 0xac0#64) rfl,
    bupd_pts (spF + 0xac8#64) rfl, bupd_pts (spF + 0xad8#64) rfl,
    bupd_pts (spF + 0xae0#64) rfl, bupd_pts (spF + 0xae8#64) rfl,
    bupd_pts (spF + 0xaf8#64) rfl, bupd_pts (spF + 0xb00#64) rfl,
    bupd_pts (spF + 0xb01#64) hl7K]
  b16_merge_uninit (spF + 0xac0#64), 72, [8, 16, 8, 8, 16, 8, 1, 7]
  refine Reaches.mono_pre ?_ (Reaches.refl onExit _ _)
  refine Entails.trans ?_ (sepExists_intro _ rOut)
  exact pure_sepConj_intro_left ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, simdV10To15Eq_upd hsimd⟩
    (by dsimp only [ptsToU64]; sep_frame)

/-- Part 1 of Phase 1c (`+0x0ee0 → +0x1364`): `get_signed_pre_key = Ok`,
`curve::KeyPair::from_public_and_private = Ok`, drops future and exits to `+0x1364`. -/
private theorem b16_phase1c1_get_spk_ok
    (d : Bug16MdpDeps pl ctx m F K pops sops abortPre) (a : MdpFrontArgs)
    {rb0 r2 : MachineRegs} {rem pa2 sa2 : Nat} {dqCt dqSpk dqFs : Dfrac}
    {entries : FsPath → Option FsEntry} {chSpk : DirChanges}
    {pm : PreKeySignalMessage} {innerAddrs : Option (List (BitVec 8))}
    {spkRec : SignedPreKeyRecordStructure} {ourSpkKp : KeyPair}
    (ha : Bug16MdpArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3344 ≤ rb0.sp.toNat)
    (hrem : 304 + m.mallocStackNeed + m.freeStackNeed + sops.pollStack ≤ rem)
    (hpa2 : mallocPhysCost 16 + sops.spkPollPhys + mallocPhysCost 16 ≤ pa2)
    (hsa2 : mallocSlotsCost 16 + sops.spkPollSlots + mallocSlotsCost 16 ≤ sa2)
    (hv_spk : DirValidRead entries signedPreKeysDirBytes chSpk (decimalBytes pm.signedPreKeyId.toNat))
    (hb_spk : SpkFileBounded entries signedPreKeysDirBytes chSpk (decimalBytes pm.signedPreKeyId.toNat))
    (hspk_eval : evalGetSignedPreKey entries chSpk pm.signedPreKeyId = some spkRec)
    (hspk_kp : curveKeyPairDecode spkRec.publicKey spkRec.privateKey = .ok ourSpkKp)
    (hcore : B16CoreRegs rb0 r2 a)
    (hx8 : r2.x8 = a.ctPtr) (hx23 : r2.x23 = a.signedPreKeyStorePtr)
    (hx26 : r2.x26 = pl.atomAddr signedPreKeyStoreVtAtom.id) (hx27 : r2.x27 = a.cxPtr)
    (hx28 : r2.x28 = (rb0.sp - 0xd10#64) + 0xac0#64)
    (hk : ∀ paS saS capPub capPriv capSig (pubPtr privPtr sigPtr : BitVec 64) (r1364 : MachineRegs),
      pa2 - (mallocPhysCost 16 + sops.spkPollPhys) ≤ paS →
      sa2 - (mallocSlotsCost 16 + sops.spkPollSlots) ≤ saS →
      capPub < 2 ^ 63 → capPriv < 2 ^ 63 → capSig < 2 ^ 63 →
      pubPtr ≠ 0#64 → privPtr ≠ 0#64 → sigPtr ≠ 0#64 →
      B16CoreRegs rb0 r1364 a →
      r1364.x12 = (rb0.sp - 0xd10#64) + 0x960#64 → r1364.x22 = BitVec.ofNat 64 capPub →
      r1364.x25 = (rb0.sp - 0xd10#64) + 0x3a0#64 → r1364.x26 = a.futPtr + 0x3a0#64 →
      r1364.x27 = a.cxPtr → r1364.x28 = (rb0.sp - 0xd10#64) + 0xac0#64 →
      Reaches onExit (pl.atomAddr bug16MdpClosureAtom.id + 0x1364#64)
        (ctx ∗ regsOwn r1364 ∗ StackBelow (rb0.sp - 0xd10#64) rem ∗
          P1c1Body pl m.Block a (rb0.sp - 0xd10#64) ourSpkKp
            spkRec.publicKey.length capPub capPriv capSig pubPtr privPtr sigPtr ∗
          PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
          DirOwn m.Block a.signedPreKeyStorePtr
            (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id) 15 dqSpk chSpk ∗
          openatCap ∗ fsEntries dqFs entries ∗ m.Heap paS saS ∗ Frame) post) :
    Reaches onExit (pl.atomAddr bug16MdpClosureAtom.id + 0x0ee0#64)
      (ctx ∗ regsOwn r2 ∗ StackBelow (rb0.sp - 0xd10#64) rem ∗
        P1bBody pl a (rb0.sp - 0xd10#64) ∗
        PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
        DirOwn m.Block a.signedPreKeyStorePtr
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id) 15 dqSpk chSpk ∗
        openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa2 sa2 ∗ Frame) post := by
  let spF := rb0.sp - 0xd10#64
  rcases hcore with ⟨hsp, hx19, hx20, hx29, hsimd2⟩
  have hfut_lt : a.futPtr.toNat + 0x7e8 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
  have hsp_lt : spF.toNat + 0xca0 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have h410_al : (spF + 0x410#64).toNat % 8 = 0 := by dsimp only [spF]; bv_omega
  have h410_88 : (spF + 0x410#64).toNat + 88 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hac0_72 : (spF + 0xac0#64).toNat + 72 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hfree_rem : m.freeStackNeed ≤ rem := by omega
  dsimp only [P1bBody, PreKeySignalMessageOwn]; sym_open_inv as ⟨pad7Pm, hct_248, hpad7Pm⟩
  b16_split_uninit (a.futPtr + 0x3a8#64), 0x60, [64, 0x20]
  b16_split_uninit (a.futPtr + 0x503#64), 0x2e5, [5, 8, 8, 0x2d0]
  b16_split_uninit spF, 0x80, [0x58, 16, 16, 8]
  b16_split_uninit (spF + 0xb8#64), 0xbe8, [16, 0x348, 88, 0x4f8, 7, 0x159, 72, 0x198]
  refine reaches_pers_extract d.vt_spk_get (hk := ?_)
  refine reaches_with_fut_vt d.vt_get_spk (hk := ?_)
  -- Window 8: +0x0ee0..+0x0fbc
  b16_enter d b16Win0ee0Atom b16Win0ee0Atom_ok 0xee0 [0xa8, 0xc8]
  rw [regs_eq_of_fields r2
    { r2 with
      sp := spF, x8 := a.ctPtr, x19 := a.futPtr, x20 := a.pollSretPtr,
      x23 := a.signedPreKeyStorePtr, x26 := pl.atomAddr signedPreKeyStoreVtAtom.id,
      x27 := a.cxPtr, x28 := spF + 0xac0#64, x29 := rb0.sp - 0x60#64 }
    (hsp := hsp) (h8 := hx8) (h19 := hx19) (h20 := hx20) (h23 := hx23) (h26 := hx26)
    (h27 := hx27) (h28 := hx28) (h29 := hx29)]
  sym_steps to 0x0c; sym_step; sym_bind_regs rCallSpk
  have hsimdCS : SimdV10To15Eq rb0 rCallSpk := simdV10To15Eq_upd hsimd2
  refine b16_blr (rb := rCallSpk) (cap := rem) (d.get_spk_ok a.signedPreKeyStorePtr pm.signedPreKeyId pa2 sa2) hspF_al
    (by dsimp [getSignedPreKeySpec, boxed16IdTraitSpec]; omega)
    (by dsimp only [getSignedPreKeySpec, boxed16IdTraitSpec]
        rw [pure_eq_emp ⟨rfl, by simp [rCallSpk], by omega, by omega⟩, emp_sepConj]
        sep_frame; exact Entails.rfl)
    fun rS hcsS => ?_
  dsimp only [getSignedPreKeySpec, boxed16IdTraitSpec]; sym_open_inv as ⟨hvt_s⟩
  have hsimdS : SimdV10To15Eq rb0 rS := simdV10To15Eq_step hsimdCS hcsS
  b16_rw_cs_x1 rCallSpk hcsS hvt_s
  sym_steps to 0x34; sym_step; sym_bind_regs rCallSP
  have hsimdCSP : SimdV10To15Eq rb0 rCallSP := simdV10To15Eq_upd hsimdS
  refine b16_blr (rb := rCallSP) (cap := rem)
    (d.poll_get_spk_ok (spF + 0x410#64) rS.x0 a.signedPreKeyStorePtr pm.signedPreKeyId
      dqSpk dqFs entries chSpk (pa2 - mallocPhysCost 16) (sa2 - mallocSlotsCost 16))
    hspF_al (by dsimp [getSignedPreKeyPollSpec]; omega)
    (by dsimp only [getSignedPreKeyPollSpec]
        rw [pure_eq_emp ⟨rfl, rfl, h410_al, h410_88, hv_spk, hb_spk, by omega, by omega⟩, emp_sepConj]
        sep_frame; exact Entails.rfl)
    fun rSP hcsSP => ?_
  dsimp only [getSignedPreKeyPollSpec]; sym_open_inv as ⟨paS, saS, hpaS, hsaS⟩
  rw [hspk_eval]; dsimp only [PollReadySignedPreKeyResultOwn, SignedPreKeyRecordStructureOwn]
  sym_open_inv as ⟨pad4Spk, _, hpad4Spk⟩
  have hsimdSP : SimdV10To15Eq rb0 rSP := simdV10To15Eq_step hsimdCSP hcsSP
  refine b16_apply (unpack_vecU8_full m.Block (spF + 0x410#64) spkRec.publicKey) (hk := ?_)
  sym_open_inv as ⟨capPub, pubPtr, hpub_le, hcapPub63, hpub_ne, hpub_bnd⟩
  refine b16_apply (unpack_vecU8_full m.Block ((spF + 0x410#64) + 24#64) spkRec.privateKey) (hk := ?_)
  sym_open_inv as ⟨capPriv, privPtr, hpriv_le, hcapPriv63, hpriv_ne, hpriv_bnd⟩
  refine b16_apply (unpack_vecU8_full m.Block ((spF + 0x410#64) + 48#64) spkRec.signature) (hk := ?_)
  sym_open_inv as ⟨capSig, sigPtr, hsig_le, hcapSig63, hsig_ne, hsig_bnd⟩
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_bupd_sub (boxedFut16Id_to_raw m.Block rS.x0 a.signedPreKeyStorePtr pm.signedPreKeyId 1#8)
    (by sep_frame; exact Entails.rfl) ?_
  dsimp only [BoxedFutRawOwn]; sym_open_inv as ⟨hsf_ne, hsf_al, hsf_lt⟩
  sep_rw [bupd_u64 (spF + 0x80#64)]
  b16_merge_uninit (spF + 0x78#64), 16, [8, 8]
  b16_rw_cs rCallSP hcsSP
  sym_steps to 0x40; sym_branch hbrS2; swap
  · exact False.elim (b16_cap_niche2 hcapPub63 (by simpa using hbrS2))
  sym_steps to 0x8c
  b16_drop_fut_and_free ctx d b16Win0ee0Atom 0xee0 0x98#64 rPreSD spF rem hspF_al
    rb0 hsimdSP rS.x0 16 paS saS rSF hcsSF hsimdSF
  sep_rw [Entails.of_eq (b16_split_pair (spF + 0x58#64) sigPtr (BitVec.ofNat 64 spkRec.publicKey.length) (spF + 0x60#64)),
    Entails.of_eq (b16_split_pair (spF + 0x78#64) pubPtr (a.futPtr + 0x3a8#64) (spF + 0x80#64)),
    Entails.of_eq (b16_split_pair (spF + 0xb8#64) (BitVec.ofNat 64 capSig) privPtr (spF + 0xc0#64))]
  sym_steps; sym_branch hbrS1
  · exact False.elim (b16_cap_ne_niche hcapPub63 (by simpa using hbrS1))
  sym_steps
  have hpub_lt63 : spkRec.publicKey.length < 2 ^ 63 := by omega
  have hpriv_lt63 : spkRec.privateKey.length < 2 ^ 63 := by omega
  have hpub_bnd' : pubPtr.toNat + spkRec.publicKey.length ≤ 2 ^ 64 := by omega
  have hpriv_bnd' : privPtr.toNat + spkRec.privateKey.length ≤ 2 ^ 64 := by omega
  b16_call_simd (liftB16SymOk b16Win0ee0Atom 0xee0
    (d.hp.curve_kp_serde_ok (spF + 0xac0#64) pubPtr privPtr .full .full
      spkRec.publicKey spkRec.privateKey)),
    rb0, hsimdSF, rKp, hcsKp, hsimdKp
  rw [hspk_kp]
  dsimp only [CurveKeyPairSerdeResultOwn]; sym_open_inv as ⟨pad7Kp, _, hl7Kp⟩
  sym_steps; sym_bind_regs r1364
  exit_b16_to ctx 0x1364#64
  have hre_kp : (ptsToU8 (spF + 0xac0#64) .full 0#8 ∗ KeyPairAt ((spF + 0xac0#64) + 1#64) .full ourSpkKp ∗
      ptsTo ((spF + 0xac0#64) + 65#64) .full pad7Kp) ⊢
      CurveKeyPairSerdeResultOwn m.Block (spF + 0xac0#64) .full (.ok ourSpkKp) := by
    unfold CurveKeyPairSerdeResultOwn
    refine Entails.trans ?_ (sepExists_intro _ pad7Kp)
    rw [pure_eq_emp ⟨hac0_72, hl7Kp⟩, emp_sepConj]; exact Entails.rfl
  refine b16_apply hre_kp (hk := ?_)
  refine b16_apply (b16_repack_pm m.Block a.ctPtr dqCt pm innerAddrs pad7Pm hct_248 hpad7Pm) (hk := ?_)
  refine reaches_forget_vec_to_opt m.Block pubPtr spkRec.publicKey capPub hpub_le hpub_bnd
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_vec_to_opt m.Block privPtr spkRec.privateKey capPriv hpriv_le hpriv_bnd
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_vec_to_opt m.Block sigPtr spkRec.signature capSig hsig_le hsig_bnd
    (by sep_frame; exact Entails.rfl) ?_
  sep_rw [bupd_u64 (spF + 0x410#64), bupd_u64 (spF + 0x418#64),
    bupd_u64 (spF + 0x420#64), bupd_u64 (spF + 0x428#64), bupd_u64 (spF + 0x430#64),
    bupd_u64 (spF + 0x438#64), bupd_u64 (spF + 0x440#64), bupd_u64 (spF + 0x448#64),
    bupd_u64 (spF + 0x450#64), bupd_u64 (spF + 0x458#64), bupd_u32 (spF + 0x460#64),
    bupd_pts (spF + 0x464#64) hpad4Spk,
    bupd_u64 (a.futPtr + 0x508#64), bupd_u64 (a.futPtr + 0x510#64)]
  b16_merge_uninit (spF + 0x418#64), 80, [8, 8, 8, 8, 8, 8, 8, 8, 8, 4, 4]
  b16_split_uninit (spF + 0x418#64), 80, [1, 79]
  exact Reaches.mono_pre (by dsimp only [P1c1Body, ptsToU64, spF]; sep_perm)
    (hk paS saS capPub capPriv capSig pubPtr privPtr sigPtr r1364
      (by omega) (by omega) hcapPub63 hcapPriv63 hcapSig63 hpub_ne hpriv_ne hsig_ne
      ⟨rfl, rfl, rfl, rfl, simdV10To15Eq_upd hsimdKp⟩ rfl rfl rfl rfl rfl rfl)

/-- Steps `+0x0ee0 → +0x0970`: `get_signed_pre_key = Ok`, `curve::KeyPair::from_public_and_private = Ok`,
copies `ourSpkKp` to `a.futPtr + 0x3a8`, frees `spkRec` buffers, and dispatches `get_kyber_pre_key`. -/
theorem b16_phase1c_get_spk_ok
    (d : Bug16MdpDeps pl ctx m F K pops sops abortPre) (a : MdpFrontArgs)
    {rb0 r2 : MachineRegs} {rem pa2 sa2 : Nat} {dqCt dqSpk dqFs : Dfrac}
    {entries : FsPath → Option FsEntry} {chSpk : DirChanges}
    {pm : PreKeySignalMessage} {innerAddrs : Option (List (BitVec 8))}
    {spkRec : SignedPreKeyRecordStructure} {ourSpkKp : KeyPair} {kp : KyberPayload}
    (ha : Bug16MdpArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3344 ≤ rb0.sp.toNat)
    (hrem : 304 + m.mallocStackNeed + m.freeStackNeed + sops.pollStack ≤ rem)
    (hpa2 : mallocPhysCost 16 + sops.spkPollPhys + mallocPhysCost 16 ≤ pa2)
    (hsa2 : mallocSlotsCost 16 + sops.spkPollSlots + mallocSlotsCost 16 ≤ sa2)
    (hv_spk : DirValidRead entries signedPreKeysDirBytes chSpk (decimalBytes pm.signedPreKeyId.toNat))
    (hb_spk : SpkFileBounded entries signedPreKeysDirBytes chSpk (decimalBytes pm.signedPreKeyId.toNat))
    (hspk_eval : evalGetSignedPreKey entries chSpk pm.signedPreKeyId = some spkRec)
    (hspk_kp : curveKeyPairDecode spkRec.publicKey spkRec.privateKey = .ok ourSpkKp)
    (hkp : pm.kyberPayload = some kp)
    (hcore : B16CoreRegs rb0 r2 a)
    (hx8 : r2.x8 = a.ctPtr) (hx23 : r2.x23 = a.signedPreKeyStorePtr)
    (hx26 : r2.x26 = pl.atomAddr signedPreKeyStoreVtAtom.id) (hx27 : r2.x27 = a.cxPtr)
    (hx28 : r2.x28 = (rb0.sp - 0xd10#64) + 0xac0#64)
    (hk : ∀ kpkFut pa3 sa3 (r3 : MachineRegs),
      pa2 - (mallocPhysCost 16 + sops.spkPollPhys + mallocPhysCost 16) ≤ pa3 →
      sa2 - (mallocSlotsCost 16 + sops.spkPollSlots + mallocSlotsCost 16) ≤ sa3 →
      B16CoreRegs rb0 r3 a →
      r3.x0 = kpkFut → r3.x1 = pl.atomAddr getKyberPreKeyFutVtAtom.id →
      r3.x21 = a.futPtr + 0x3a8#64 → r3.x23 = a.futPtr + 0x502#64 →
      r3.x25 = (rb0.sp - 0xd10#64) + 0x3a0#64 → r3.x26 = a.futPtr + 0x3a0#64 → r3.x27 = a.cxPtr →
      Reaches onExit (pl.atomAddr bug16MdpClosureAtom.id + 0x0970#64)
        (ctx ∗ regsOwn r3 ∗ StackBelow (rb0.sp - 0xd10#64) rem ∗
          KeyPairAt (a.futPtr + 0x3a8#64) .full ourSpkKp ∗
          P1cBody pl m.Block a (rb0.sp - 0xd10#64) kp kpkFut ∗
          PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
          DirOwn m.Block a.signedPreKeyStorePtr
            (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id) 15 dqSpk chSpk ∗
          openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa3 sa3 ∗ Frame) post) :
    Reaches onExit (pl.atomAddr bug16MdpClosureAtom.id + 0x0ee0#64)
      (ctx ∗ regsOwn r2 ∗ StackBelow (rb0.sp - 0xd10#64) rem ∗
        P1bBody pl a (rb0.sp - 0xd10#64) ∗
        PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
        DirOwn m.Block a.signedPreKeyStorePtr
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id) 15 dqSpk chSpk ∗
        openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa2 sa2 ∗ Frame) post := by
  refine b16_phase1c1_get_spk_ok m d a ha hsp0 hf_le hrem hpa2 hsa2 hv_spk hb_spk hspk_eval hspk_kp
    hcore hx8 hx23 hx26 hx27 hx28
    fun paS saS capPub capPriv capSig pubPtr privPtr sigPtr r1364 hpaS hsaS hcp hcpr hcs
      hpn hprn hsn hcore' h12' h22' h25' h26' h27' h28' => ?_
  let spF := rb0.sp - 0xd10#64
  rcases hcore' with ⟨hsp, hx19, hx20, hx29, hsimdKp⟩
  have hsp_lt : spF.toNat + 0xca0 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have hfree_rem : m.freeStackNeed ≤ rem := by omega
  dsimp only [P1c1Body, PreKeySignalMessageOwn]; sym_open_inv as ⟨pad7Pm, hct_248, hpad7Pm⟩
  refine reaches_pers_extract d.vt_kpk_get (hk := ?_)
  -- Window 9: +0x1364..+0x143c
  b16_enter d b16Win1364Atom b16Win1364Atom_ok 0x1364 [0x80, 0x94, 0xa8]
  rw [BitVec.add_zero]
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
    (b16_copy_spk_1364 m a rb0 r1364 spF ourSpkKp ha hspF_al hsp h12' hx19 h28' hsimdKp)
    fun pc' => ?_
  sym_open_inv as ⟨rD1P, hpc', hspD1, h19D1, h20D1, h21D1, h22D1, h23D1, h25D1, h26D1, h27D1, h28D1, h29D1, hsimdD1P⟩
  rw [hpc']
  rw [regs_eq_of_fields rD1P
    { rD1P with
      sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr, x21 := a.futPtr + 0x3a8#64,
      x22 := BitVec.ofNat 64 capPub, x23 := a.futPtr + 0x502#64, x25 := spF + 0x3a0#64,
      x26 := a.futPtr + 0x3a0#64, x27 := a.cxPtr, x28 := spF + 0xac0#64, x29 := rb0.sp - 0x60#64 }
    (hsp := hspD1) (h19 := h19D1) (h20 := h20D1.trans hx20) (h21 := h21D1)
    (h22 := h22D1.trans h22') (h23 := h23D1) (h25 := h25D1.trans h25')
    (h26 := h26D1.trans h26') (h27 := h27D1.trans h27') (h28 := h28D1) (h29 := h29D1.trans hx29)]
  sym_bind_regs rD1P'
  b16_cond_dealloc_slot ctx d m b16Win1364Atom 0x1364 0x84#64 rD1P' spF rem
    (spF + 0x78#64) pubPtr capPub hcp paS saS rD1 hcsD1
  have hsimdD1 : SimdV10To15Eq rb0 rD1 := simdV10To15Eq_step hsimdD1P hcsD1
  b16_rw_cs rD1P' hcsD1
  sym_steps to 0x88; sym_bind_regs rD2P
  b16_cond_dealloc_slot ctx d m b16Win1364Atom 0x1364 0x98#64 rD2P spF rem
    (spF + 0xc0#64) privPtr capPriv hcpr paS saS rD2 hcsD2
  have hsimdD2 : SimdV10To15Eq rb0 rD2 := simdV10To15Eq_step (simdV10To15Eq_upd hsimdD1) hcsD2
  b16_rw_cs rD2P hcsD2
  sym_steps to 0x9c; sym_bind_regs rD3P
  b16_cond_dealloc_slot ctx d m b16Win1364Atom 0x1364 0xac#64 rD3P spF rem
    (spF + 0x58#64) sigPtr capSig hcs paS saS rD3 hcsD3
  have hsimdD3 : SimdV10To15Eq rb0 rD3 := simdV10To15Eq_step (simdV10To15Eq_upd hsimdD2) hcsD3
  b16_rw_cs rD3P hcsD3
  rw [hkp]; dsimp only [OptKyberPayloadOwn, Bug16PpiEnv]; sym_open_inv as ⟨pad4Kp, hkp24, hl4Kp⟩
  refine b16_apply (rustBoxSlice_ptr_lens m.Block (a.ctPtr + 0x90#64) dqCt kp.ciphertext) (hk := ?_)
  sym_open_inv as ⟨ctBoxPtr, hct_ne⟩; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_steps; sym_branch hbr_kpz
  · exact False.elim (hct_ne (by simpa using hbr_kpz))
  · sym_steps to 0xc8; sym_step; sym_bind_regs rCallKpk
    have hsimdCK : SimdV10To15Eq rb0 rCallKpk := simdV10To15Eq_upd hsimdD3
    refine b16_blr (rb := rCallKpk) (cap := rem) (d.get_kpk_ok a.kyberPreKeyStorePtr kp.preKeyId paS saS) hspF_al
      (by dsimp [getKyberPreKeySpec, boxed16IdTraitSpec]; omega)
      (by dsimp only [getKyberPreKeySpec, boxed16IdTraitSpec]
          rw [pure_eq_emp ⟨rfl, by simp [rCallKpk], by omega, by omega⟩, emp_sepConj]
          sep_frame; exact Entails.rfl)
      fun rK hcsK => ?_
    dsimp only [getKyberPreKeySpec, boxed16IdTraitSpec]; sym_open_inv as ⟨hvt_k⟩
    have hsimdK : SimdV10To15Eq rb0 rK := simdV10To15Eq_step hsimdCK hcsK
    b16_rw_cs_x1 rCallKpk hcsK hvt_k
    sym_steps; sym_bind_regs r3
    exit_b16_to ctx 0x0970#64
    sep_rw [sepImp_mp_swap (ptsToU64 (a.ctPtr + 0x90#64) dqCt ctBoxPtr)
      (RustBoxSliceOwn m.Block (a.ctPtr + 0x90#64) dqCt kp.ciphertext)]
    refine b16_apply (b16_repack_kpOpt m.Block a.ctPtr dqCt pm kp pad4Kp hkp hkp24 hl4Kp)
      (by dsimp only [ptsToU32]; sep_frame; exact Entails.rfl) ?_
    refine b16_apply (b16_repack_pm m.Block a.ctPtr dqCt pm innerAddrs pad7Pm hct_248 hpad7Pm) (hk := ?_)
    sep_rw [bupd_u64 (spF + 0x58#64), bupd_u64 (spF + 0x60#64),
      bupd_u64 (spF + 0x78#64), bupd_u64 (spF + 0x98#64), bupd_u64 (spF + 0xb8#64),
      bupd_u64 (spF + 0xc0#64)]
    b16_merge_uninit spF, 0x80, [0x58, 8, 8, 16, 8]
    b16_merge_uninit (spF + 0x88#64), 0x18, [0x10, 8]
    b16_merge_uninit (spF + 0xb8#64), 16, [8, 8]
    b16_merge_uninit (spF + 0x410#64), 88, [8, 1, 79]
    b16_merge_uninit (spF + 0xb8#64), 0xbe8, [16, 0x348, 88, 0x4f8, 7, 0x159, 72, 0x198]
    exact Reaches.mono_pre (by dsimp only [P1cBody, P1BaseSp, Bug16PpiEnv, ptsToU64, spF]; sep_perm)
      (hk rK.x0 (paS - mallocPhysCost 16) (saS - mallocSlotsCost 16) r3 (by omega) (by omega)
        ⟨rfl, rfl, rfl, rfl, simdV10To15Eq_upd hsimdK⟩ rfl rfl rfl rfl rfl rfl rfl)

/-! ## 4. Phase 1d: `get_kyber_pre_key = Ok`, `KemKeyPair`, Dummy SPE, `pm.preKeyId = none` (`+0x0970 → +0x36e8`) -/

/-- Steps `b16Win0be4Atom` `+0xf8 → +0x36e8`: allocates and drops the eager 21-byte dummy
`SignalProtocolError`, stores `a.ctPtr + 0x90` at `a.futPtr + 0x498`, checks `pm.preKeyId = none`
and `MAX_LOG = 0`, and exits to `+0x36e8`. -/
private theorem b16_phase1d_finish_0cdc
    [SepPersistent (CodeAtomLoaded b16Win0be4Atom
      (shiftAtomPl pl bug16MdpClosureAtom.id b16Win0be4Atom.id 0xbe4) ∗ ctx)]
    (d : Bug16MdpDeps pl ctx m F K pops sops abortPre) (a : MdpFrontArgs)
    (rb0 rKD3 : MachineRegs) (spF : BitVec 64) {dqCt : Dfrac}
    {pm : PreKeySignalMessage} {innerAddrs : Option (List (BitVec 8))} {kp : KyberPayload}
    (paK2 saK2 rem : Nat)
    (ha : Bug16MdpArgsValid a) (hsp_lt : spF.toNat + 0xca0 ≤ 2 ^ 64) (hspF_al : spF.toNat % 16 = 0)
    (hrem : 64 + m.mallocStackNeed + m.freeStackNeed ≤ rem)
    (hpa : mallocPhysCost 21 ≤ paK2) (hsa : mallocSlotsCost 21 ≤ saK2)
    (hkp : pm.kyberPayload = some kp) (hopk_none : pm.preKeyId = none)
    (hsp : rKD3.sp = spF) (h19 : rKD3.x19 = a.futPtr) (h20 : rKD3.x20 = a.pollSretPtr)
    (h23 : rKD3.x23 = a.futPtr + 0x502#64) (h25 : rKD3.x25 = spF + 0x3a0#64)
    (h26 : rKD3.x26 = a.futPtr + 0x3a0#64) (h27 : rKD3.x27 = a.cxPtr)
    (h29 : rKD3.x29 = rb0.sp - 0x60#64) (hsimd : SimdV10To15Eq rb0 rKD3) :
    let plS := shiftAtomPl pl bug16MdpClosureAtom.id b16Win0be4Atom.id 0xbe4
    Reaches onExit (plS.atomAddr b16Win0be4Atom.id + 0xf8#64)
      ((CodeAtomLoaded b16Win0be4Atom plS ∗ ctx) ∗ regsOwn rKD3 ∗ StackBelow spF rem ∗
        Bug16PpiEnv pl a ∗ ptsToUninit (a.futPtr + 0x498#64) 8 ∗
        ptsToUninit (spF + 0x410#64) 48 ∗
        PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗ m.Heap paK2 saK2)
      (fun pc' => ⌜pc' = pl.atomAddr bug16MdpClosureAtom.id + 0x36e8#64⌝ ∗
        ∃ₛ r4, ⌜r4.sp = spF ∧ r4.x8 = 0#64 ∧ r4.x19 = a.futPtr ∧ r4.x20 = a.pollSretPtr ∧
          r4.x23 = a.futPtr + 0x502#64 ∧ r4.x25 = spF + 0x3a0#64 ∧ r4.x26 = a.futPtr + 0x3a0#64 ∧
          r4.x27 = a.cxPtr ∧ r4.x29 = rb0.sp - 0x60#64 ∧ SimdV10To15Eq rb0 r4⌝ ∗
        ctx ∗ regsOwn r4 ∗ StackBelow spF rem ∗ Bug16PpiEnv pl a ∗
        ptsToU64 (a.futPtr + 0x498#64) .full (a.ctPtr + 0x90#64) ∗
        ptsToUninit (spF + 0x410#64) 48 ∗
        PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
        m.Heap (paK2 - mallocPhysCost 21) (saK2 - mallocSlotsCost 21)) := by
  dsimp only; let plS := shiftAtomPl pl bug16MdpClosureAtom.id b16Win0be4Atom.id 0xbe4
  have hfut_lt : a.futPtr.toNat + 0x7e8 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
  have h410_48 : (spF + 0x410#64).toNat + 48 ≤ 2 ^ 64 := by bv_omega
  have hcode : CodeAtomLoaded b16Win0be4Atom plS ∗ ctx ⊢ CodeAtomLoaded b16Win0be4Atom plS :=
    sepConj_elim_left _ _
  have hven := shiftAtomPl_no_veneers (parentId := bug16MdpClosureAtom.id)
    (subId := b16Win0be4Atom.id) (startOff := 0xbe4) d.no_veneers
  have _ := hcode; have _ := hven b16Win0be4Atom.id 0x100
  have _ := hven b16Win0be4Atom.id 0x10c; have _ := hven b16Win0be4Atom.id 0x158
  have hshim_rem : 0 ≤ rem := Nat.zero_le _
  have halloc_rem : m.mallocStackNeed ≤ rem := by omega
  have hdrop_rem : 32 + m.freeStackNeed ≤ rem := by omega
  dsimp only [PreKeySignalMessageOwn]; sym_open_inv as ⟨pad7Pm, hct_248, hpad7Pm⟩
  rw [hkp, hopk_none]; dsimp only [OptKyberPayloadOwn, OptPreKeyIdAt, Bug16PpiEnv]
  sym_open_inv as ⟨opkPad4, pad4Kp, _, hopkPad4, hkp24, hl4Kp⟩
  refine b16_apply (rustBoxSlice_ptr_lens m.Block (a.ctPtr + 0x90#64) dqCt kp.ciphertext) (hk := ?_)
  sym_open_inv as ⟨ctBoxPtr, hct_ne⟩; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine b16_reaches_with_roSub b16Win0be4Atom b16Lanon89Atom 0xbe4 d.lanon_89_ro (hk := ?_)
  refine b16_reaches_with_roSub b16Win0be4Atom b16Cst16Off30Atom 0xbe4 d.cst16_30_ro (hk := ?_)
  refine b16_reaches_with_maxLogSub b16Win0be4Atom 0xbe4 d.max_log_off (hk := ?_)
  b16_split_uninit (spF + 0x410#64), 48, [16, 8, 8, 1, 15]
  refine b16_mat_uninit (spF + 0x431#64) 15 (hk := fun pad15 hl15 => ?_)
  have hopk8 : (ptsToU32 (a.ctPtr + 0x78#64) dqCt 0#32 ∗ ptsTo (a.ctPtr + 0x7c#64) dqCt opkPad4) =
      ptsTo (a.ctPtr + 0x78#64) dqCt (leBytes32 0#32 ++ opkPad4) := by
    have h1 := (ptsTo_append (addr := a.ctPtr + 0x78#64) (dq := dqCt) (bs1 := leBytes32 0#32)
      (bs2 := opkPad4) (by simp [hopkPad4])).symm
    dsimp only [ptsToU32]
    simpa only [show (leBytes32 0#32).length = 4 from rfl, BitVec.add_assoc, BitVec.reduceAdd] using h1
  sep_rw [Entails.of_eq hopk8]
  rw [regs_eq_of_fields rKD3
    { rKD3 with
      sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr, x23 := a.futPtr + 0x502#64,
      x25 := spF + 0x3a0#64, x26 := a.futPtr + 0x3a0#64, x27 := a.cxPtr, x29 := rb0.sp - 0x60#64 }
    (hsp := hsp) (h19 := h19) (h20 := h20) (h23 := h23) (h25 := h25)
    (h26 := h26) (h27 := h27) (h29 := h29)]
  sym_steps
  b16_call_simd (liftB16SymOk b16Win0be4Atom 0xbe4 d.no_alloc_shim_ok),
    rb0, hsimd, rSh, hcsSh, hsimdSh
  sym_steps
  have hpure_alloc : 1 ≤ (BitVec.zeroExtend 64 21#32).toNat ∧
      (BitVec.zeroExtend 64 21#32).toNat ≤ MAX_MALLOC_REQ ∧
      (BitVec.zeroExtend 64 1#32).toNat ≤ 16 ∧
      (BitVec.zeroExtend 64 1#32).toNat ≤ (BitVec.zeroExtend 64 21#32).toNat ∧
      mallocPhysCost (BitVec.zeroExtend 64 21#32).toNat ≤ paK2 ∧
      mallocSlotsCost (BitVec.zeroExtend 64 21#32).toNat ≤ saK2 := by
    change 1 ≤ 21 ∧ 21 ≤ MAX_MALLOC_REQ ∧ 1 ≤ 16 ∧ 1 ≤ 21 ∧ mallocPhysCost 21 ≤ paK2 ∧ mallocSlotsCost 21 ≤ saK2
    dsimp [MAX_MALLOC_REQ]; exact ⟨by omega, by omega, by omega, by omega, hpa, hsa⟩
  b16_call_simd (liftB16SymOk b16Win0be4Atom 0xbe4 (d.alloc_ok paK2 saK2)),
    rb0, hsimdSh, rAl, hcsAl, hsimdAl
  rw [show (BitVec.zeroExtend 64 (BitVec.truncate 32 21#64)).toNat = 21 from rfl]
  refine Reaches.assert_pure
    (φ := rAl.x0 ≠ 0#64 ∧ rAl.x0.toNat % 16 = 0 ∧ rAl.x0.toNat + 21 ≤ USER_VA_LIMIT ∧ rAl.x0.toNat + 21 ≤ 2 ^ 64)
    (by sep_cancel) fun ⟨hbuf_nz, _, _, hbuf_bnd⟩ => ?_
  sym_branch hbr_oom
  · exact False.elim (hbuf_nz (beq_iff_eq.mp hbr_oom))
  · refine b16_mat_uninit rAl.x0 21 (hk := fun u21 hu21 => ?_)
    dsimp only [rAl] at hbuf_nz hbuf_bnd ⊢
    sym_steps to 0x13c
    have hw1_len : (AtomSep.Pure.writeSlice u21 0
        (leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice b16Lanon89Atom.bytes 0 16) 0))).length = 21 := by
      rw [AtomSep.Pure.writeSlice_length (by simp [hu21]), hu21]
    have _ := hw1_len
    sym_steps to 0x150; sym_branch hbr_ctz
    · exact False.elim (hct_ne (by simpa using hbr_ctz))
    · sym_step; sym_bind_regs rPreDrop
      let str21 := AtomSep.Pure.writeSlice
        (AtomSep.Pure.writeSlice u21 0
          (leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice b16Lanon89Atom.bytes 0 16) 0)))
        13 (leBytes64 (word64OfBytesLE (AtomSep.Pure.readSlice b16Lanon89Atom.bytes 13 8) 0))
      have hstr21 : str21.length = 21 := by
        dsimp only [str21]; rw [AtomSep.Pure.writeSlice_length (by simp [hw1_len]), hw1_len]
      have hc30_eq : leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice b16Cst16Off30Atom.bytes 0 16) 0) =
          leBytes64 (speTagBaseWord + 24#64) ++ leBytes64 21#64 := by decide
      have hspe_pack : (ptsTo ((spF + 0x3a0#64) + 112#64) .full
            (leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice b16Cst16Off30Atom.bytes 0 16) 0)) ∗
          ptsTo (spF + 1056#64) .full (leBytes64 rAl.x0) ∗
          ptsTo (spF + 1064#64) .full (leBytes64 (BitVec.zeroExtend 64 21#32)) ∗
          ptsTo (spF + 1072#64) .full [BitVec.truncate 8 3#64] ∗
          ptsTo (spF + 0x431#64) .full pad15 ∗ ptsTo rAl.x0 .full str21 ∗ m.Block rAl.x0 21) ⊢
          SignalProtocolErrorAnyOwn m.Block (spF + 0x410#64) .full := by
        rw [hc30_eq, ← ptsToU64_pair_eq ((spF + 0x3a0#64) + 112#64) (speTagBaseWord + 24#64) 21#64]
        have ht16 : (ptsTo (spF + 1072#64) .full [3#8] ∗ ptsTo (spF + 0x431#64) .full pad15) =
            ptsTo ((spF + 0x410#64) + 32#64) .full (3#8 :: pad15) := by
          have hp := (ptsTo_append (addr := spF + 1072#64) (dq := .full) (bs1 := [3#8]) (bs2 := pad15)
            (by simp [hl15])).symm
          simpa only [List.singleton_append, List.length_singleton, BitVec.add_assoc, BitVec.reduceAdd] using hp
        have hvec := pack_rustVecU8Own_full_exact (block := m.Block) (hdrPtr := (spF + 0x410#64) + 8#64)
          (bufPtr := rAl.x0) (bs := str21)
          ⟨by bv_omega, Nat.le_refl _, by rw [hstr21]; decide, hbuf_nz, by rw [hstr21]; exact hbuf_bnd⟩
          (by rw [hstr21]; decide)
        rw [hstr21] at hvec
        dsimp only [SignalProtocolErrorAnyOwn]
        refine Entails.trans ?_ (sepExists_intro _ (.withString 24 str21 (3#8 :: pad15)))
        dsimp only [SignalProtocolErrorValOwn]
        rw [pure_eq_emp ⟨h410_48, by decide, by simp [hl15]⟩, emp_sepConj]
        dsimp only [ptsToU64] at hvec ⊢
        simp only [BitVec.add_assoc, BitVec.reduceAdd] at ht16 hvec ⊢
        exact Entails.trans (by sep_rw [Entails.of_eq ht16]; sep_perm)
          (sepConj_mono_right _ (sepConj_mono_left _ hvec))
      refine b16_apply hspe_pack (hk := ?_)
      b16_call_simd (liftB16AtomOk b16Win0be4Atom 0xbe4
        (d.drop_spe_ok (spF + 0x410#64) (paK2 - mallocPhysCost 21) (saK2 - mallocSlotsCost 21))),
        rb0, hsimdAl, rPost, hcsPost, hsimdPost
      sym_steps
      sym_bind_regs r4
      exit_b16_to ctx 0x36e8#64
      sep_rw [Entails.of_eq hopk8.symm]
      have hre_opk : (ptsToU32 (a.ctPtr + 0x78#64) dqCt 0#32 ∗ ptsTo (a.ctPtr + 0x7c#64) dqCt opkPad4) ⊢
          OptPreKeyIdAt (a.ctPtr + 0x78#64) dqCt pm.preKeyId := by
        rw [hopk_none]; unfold OptPreKeyIdAt; refine Entails.trans ?_ (sepExists_intro _ opkPad4)
        rw [pure_eq_emp ⟨by bv_omega, hopkPad4⟩, emp_sepConj]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
      refine b16_apply hre_opk (hk := ?_)
      sep_rw [sepImp_mp_swap (ptsToU64 (a.ctPtr + 0x90#64) dqCt ctBoxPtr)
        (RustBoxSliceOwn m.Block (a.ctPtr + 0x90#64) dqCt kp.ciphertext)]
      refine b16_apply (b16_repack_kpOpt m.Block a.ctPtr dqCt pm kp pad4Kp hkp hkp24 hl4Kp)
        (by dsimp only [ptsToU32]; sep_frame; exact Entails.rfl) ?_
      refine b16_apply (b16_repack_pm m.Block a.ctPtr dqCt pm innerAddrs pad7Pm hct_248 hpad7Pm) (hk := ?_)
      refine Reaches.mono_pre ?_ (Reaches.refl onExit _ _)
      refine Entails.trans ?_ (sepExists_intro _ r4)
      exact pure_sepConj_intro_left
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, simdV10To15Eq_upd hsimdPost⟩
        (Entails.trans (by
            dsimp only [Bug16PpiEnv, PreKeySignalMessageOwn, ptsToU8, ptsToU64]
            rw [hkp, hopk_none]; dsimp only [OptPreKeyIdAt, OptKyberPayloadOwn]
            simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl)
          (sepConj_elim_left _ _))

/-- Steps `+0x0970 → +0x36e8`: `poll_get_kyber_pre_key = Ok`, `kem::KeyPair::from_public_and_private = Ok`,
stores `KemKeyPairOwn` at `a.futPtr + 0x3e8`, frees `kpkRec` buffers, runs the eager dummy SPE
alloc+drop, stores `a.ctPtr + 0x90` at `a.futPtr + 0x498`, and branches on `pm.preKeyId = none` to `+0x36e8`. -/
theorem b16_phase1d_get_kpk_ok
    (d : Bug16MdpDeps pl ctx m F K pops sops abortPre) (a : MdpFrontArgs)
    {rb0 r3 : MachineRegs} {rem pa3 sa3 : Nat} {kpkFut : BitVec 64}
    {dqCt dqOt dqLr dqFs : Dfrac} {entries : FsPath → Option FsEntry} {chOt chLr : DirChanges}
    {pm : PreKeySignalMessage} {innerAddrs : Option (List (BitVec 8))}
    {kp : KyberPayload} {kpkRec : SignedPreKeyRecordStructure} {kpkPub kpkSec : List (BitVec 8)}
    (ha : Bug16MdpArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3344 ≤ rb0.sp.toNat)
    (hrem : 64 + m.mallocStackNeed + m.freeStackNeed + sops.pollStack ≤ rem)
    (hpa3 : sops.kpkPollPhys + mallocPhysCost 1568 + mallocPhysCost 3168 + mallocPhysCost 21 ≤ pa3)
    (hsa3 : sops.kpkPollSlots + mallocSlotsCost 1568 + mallocSlotsCost 3168 + mallocSlotsCost 21 ≤ sa3)
    (hv_ot : DirValidRead entries oneTimeKyberDirBytes chOt (decimalBytes kp.preKeyId.toNat))
    (hv_lr : DirValidRead entries lastResortKyberDirBytes chLr (decimalBytes kp.preKeyId.toNat))
    (hb_ot : SpkFileBounded entries oneTimeKyberDirBytes chOt (decimalBytes kp.preKeyId.toNat))
    (hb_lr : SpkFileBounded entries lastResortKyberDirBytes chLr (decimalBytes kp.preKeyId.toNat))
    (hkpk_eval : evalGetKyberPreKey entries chOt chLr kp.preKeyId = some kpkRec)
    (hkpk_kem : kemKeyPairOpt kpkRec.publicKey kpkRec.privateKey = some (kpkPub, kpkSec))
    (hkp : pm.kyberPayload = some kp) (hopk_none : pm.preKeyId = none)
    (hcore : B16CoreRegs rb0 r3 a)
    (hx0 : r3.x0 = kpkFut) (hx1 : r3.x1 = pl.atomAddr getKyberPreKeyFutVtAtom.id)
    (hx21 : r3.x21 = a.futPtr + 0x3a8#64) (hx23 : r3.x23 = a.futPtr + 0x502#64)
    (hx25 : r3.x25 = (rb0.sp - 0xd10#64) + 0x3a0#64) (hx26 : r3.x26 = a.futPtr + 0x3a0#64)
    (hx27 : r3.x27 = a.cxPtr)
    (hk : ∀ pa4 sa4 (r4 : MachineRegs),
      pa3 - (sops.kpkPollPhys + mallocPhysCost 1568 + mallocPhysCost 3168 + mallocPhysCost 21) ≤ pa4 →
      sa3 - (sops.kpkPollSlots + mallocSlotsCost 1568 + mallocSlotsCost 3168 + mallocSlotsCost 21) ≤ sa4 →
      B16CoreRegs rb0 r4 a →
      r4.x8 = 0#64 → r4.x23 = a.futPtr + 0x502#64 →
      r4.x25 = (rb0.sp - 0xd10#64) + 0x3a0#64 → r4.x26 = a.futPtr + 0x3a0#64 → r4.x27 = a.cxPtr →
      Reaches onExit (pl.atomAddr bug16MdpClosureAtom.id + 0x36e8#64)
        (ctx ∗ regsOwn r4 ∗ StackBelow (rb0.sp - 0xd10#64) rem ∗
          P1dBody pl m.Block a (rb0.sp - 0xd10#64) kpkPub kpkSec ∗
          PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
          DirOwn m.Block a.kyberPreKeyStorePtr
            (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 dqOt chOt ∗
          DirOwn m.Block (a.kyberPreKeyStorePtr + 40#64)
            (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 dqLr chLr ∗
          openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa4 sa4 ∗ Frame) post) :
    Reaches onExit (pl.atomAddr bug16MdpClosureAtom.id + 0x0970#64)
      (ctx ∗ regsOwn r3 ∗ StackBelow (rb0.sp - 0xd10#64) rem ∗
        P1cBody pl m.Block a (rb0.sp - 0xd10#64) kp kpkFut ∗
        PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
        DirOwn m.Block a.kyberPreKeyStorePtr
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 dqOt chOt ∗
        DirOwn m.Block (a.kyberPreKeyStorePtr + 40#64)
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 dqLr chLr ∗
        openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa3 sa3 ∗ Frame) post := by
  let spF := rb0.sp - 0xd10#64
  rcases hcore with ⟨hsp, hx19, hx20, hx29, hsimd3⟩
  have hfut_lt : a.futPtr.toNat + 0x7e8 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
  have hsp_lt : spF.toNat + 0xca0 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have h410_al : (spF + 0x410#64).toNat % 8 = 0 := by dsimp only [spF]; bv_omega
  have h410_88 : (spF + 0x410#64).toNat + 88 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hac0_48 : (spF + 0xac0#64).toNat + 48 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hkpk_80 : a.kyberPreKeyStorePtr.toNat + 80 ≤ 2 ^ 64 := by
    dsimp only [Bug16MdpArgsValid] at ha; omega
  have hfree_rem : m.freeStackNeed ≤ rem := by omega
  dsimp only [P1cBody, P1BaseSp]
  b16_split_uninit (a.futPtr + 0x3e8#64), 0x20, [8, 8, 8, 8]
  b16_split_uninit (a.futPtr + 0x498#64), 0x69, [8, 0x61]
  b16_split_uninit spF, 0x80, [0x58, 16, 0x18]
  b16_split_uninit (spF + 0x88#64), 0x18, [0x10, 8]
  b16_split_uninit (spF + 0xb8#64), 0xbe8, [16, 0x348, 88, 0x658, 48, 0x1b0]
  refine reaches_with_fut_vt d.vt_get_kpk (hk := ?_)
  -- Window 10: +0x0970..+0x098c
  b16_enter d b16Win0970Atom b16Win0970Atom_ok 0x970
  rw [regs_eq_of_fields r3
    { r3 with
      sp := spF, x0 := kpkFut, x1 := pl.atomAddr getKyberPreKeyFutVtAtom.id,
      x19 := a.futPtr, x20 := a.pollSretPtr, x21 := a.futPtr + 0x3a8#64,
      x23 := a.futPtr + 0x502#64, x25 := spF + 0x3a0#64, x26 := a.futPtr + 0x3a0#64,
      x27 := a.cxPtr, x29 := rb0.sp - 0x60#64 }
    (hsp := hsp) (h0 := hx0) (h1 := hx1) (h19 := hx19) (h20 := hx20) (h21 := hx21)
    (h23 := hx23) (h25 := hx25) (h26 := hx26) (h27 := hx27) (h29 := hx29)]
  sym_steps to 0x0c; sym_step; sym_bind_regs rCallKP
  have hsimdCKP : SimdV10To15Eq rb0 rCallKP := simdV10To15Eq_upd hsimd3
  refine b16_blr (rb := rCallKP) (cap := rem)
    (d.poll_get_kpk_ok (spF + 0x410#64) kpkFut a.kyberPreKeyStorePtr kp.preKeyId
      dqOt dqLr dqFs entries chOt chLr pa3 sa3)
    hspF_al (by dsimp [getKyberPreKeyPollSpec]; omega)
    (by dsimp only [getKyberPreKeyPollSpec]
        rw [pure_eq_emp ⟨rfl, rfl, h410_al, h410_88, hkpk_80, hv_ot, hv_lr, hb_ot, hb_lr, by omega, by omega⟩,
          emp_sepConj]
        sep_frame; exact Entails.rfl)
    fun rKP hcsKP => ?_
  dsimp only [getKyberPreKeyPollSpec]; sym_open_inv as ⟨paK, saK, hpaK, hsaK⟩
  rw [hkpk_eval]; dsimp only [PollReadySignedPreKeyResultOwn, SignedPreKeyRecordStructureOwn]
  sym_open_inv as ⟨pad4Kpk, _, hpad4Kpk⟩
  have hsimdKP : SimdV10To15Eq rb0 rKP := simdV10To15Eq_step hsimdCKP hcsKP
  refine b16_apply (unpack_vecU8_full m.Block (spF + 0x410#64) kpkRec.publicKey) (hk := ?_)
  sym_open_inv as ⟨capPub, pubPtr, hpub_le, hcapPub63, hpub_ne, hpub_bnd⟩
  refine b16_apply (unpack_vecU8_full m.Block ((spF + 0x410#64) + 24#64) kpkRec.privateKey) (hk := ?_)
  sym_open_inv as ⟨capPriv, privPtr, hpriv_le, hcapPriv63, hpriv_ne, hpriv_bnd⟩
  refine b16_apply (unpack_vecU8_full m.Block ((spF + 0x410#64) + 48#64) kpkRec.signature) (hk := ?_)
  sym_open_inv as ⟨capSig, sigPtr, hsig_le, hcapSig63, hsig_ne, hsig_bnd⟩
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  b16_rw_cs rCallKP hcsKP
  sym_steps; sym_branch hbrK2; swap
  · exact False.elim (b16_cap_niche2 hcapPub63 (by simpa using hbrK2))
  sym_bind_regs rBe4
  exit_b16_to ctx 0x0be4#64
  refine reaches_with_fut_vt d.vt_get_kpk (hk := ?_)
  refine reaches_bupd_sub (boxedFut16Id_to_raw m.Block kpkFut a.kyberPreKeyStorePtr kp.preKeyId 1#8)
    (by sep_frame; exact Entails.rfl) ?_
  dsimp only [BoxedFutRawOwn]; sym_open_inv as ⟨hkf_ne, hkf_al, hkf_lt⟩
  -- Window 11: +0x0be4..+0x0d5c
  b16_enter d b16Win0be4Atom b16Win0be4Atom_ok 0xbe4 [0x58, 0x80, 0xc8, 0xe0, 0xf4]
  sym_steps to 0x3c
  b16_drop_fut_and_free ctx d b16Win0be4Atom 0xbe4 0x48#64 rPreKD spF rem hspF_al
    rb0 hsimdKP kpkFut 16 paK saK rKF hcsKF hsimdKF
  sep_rw [Entails.of_eq (b16_split_pair (spF + 0x58#64) sigPtr pubPtr (spF + 0x60#64)),
    Entails.of_eq (b16_split_pair (spF + 0xb8#64) (BitVec.ofNat 64 capSig) privPtr (spF + 0xc0#64))]
  sym_steps; sym_branch hbrK1
  · exact False.elim (b16_cap_ne_niche hcapPub63 (by simpa using hbrK1))
  sym_steps
  have hpub_lt63 : kpkRec.publicKey.length < 2 ^ 63 := by omega
  have hpriv_lt63 : kpkRec.privateKey.length < 2 ^ 63 := by omega
  have hpub_bnd' : pubPtr.toNat + kpkRec.publicKey.length ≤ 2 ^ 64 := by omega
  have hpriv_bnd' : privPtr.toNat + kpkRec.privateKey.length ≤ 2 ^ 64 := by omega
  b16_call_simd (liftB16SymOk b16Win0be4Atom 0xbe4
    (d.hp.kem_kp_serde_ok (spF + 0xac0#64) pubPtr privPtr .full .full
      kpkRec.publicKey kpkRec.privateKey paK saK)),
    rb0, hsimdKF, rKem, hcsKem, hsimdKem
  rw [hkpk_kem, kemKeyPairHeapAfter_eq_some m paK saK hkpk_kem]
  set paK2 := paK - mallocPhysCost 1568 - mallocPhysCost 3168
  set saK2 := saK - mallocSlotsCost 1568 - mallocSlotsCost 3168
  dsimp only [LibsignalBinary.Proofs.Protocol.DefsLayout.ResultNeg2AnyErrOwn, KemKeyPairOwn]
  sym_open_inv as ⟨tail8Kem, _, _, hl8Kem, _, hek_len, hdk_len⟩
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have unpack_box : ∀ (p : BitVec 64) (bs : List (BitVec 8)), bs.length ≠ 0 →
      RustBoxSliceOwn m.Block p .full bs ⊢
      ∃ₛ bp, ⌜bp ≠ 0#64 ∧ bp.toNat + bs.length ≤ 2 ^ 64⌝ ∗
        ptsToU64 p .full bp ∗ ptsToU64 (p + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
        ptsTo bp .full bs ∗ m.Block bp bs.length := fun p bs hnz => by
    unfold RustBoxSliceOwn
    refine sepExists_elim fun bp => pure_sepConj_elim_left fun ⟨_, _, hne, hb⟩ => ?_
    simp only [hnz, ↓reduceIte]
    refine Entails.trans ?_ (sepExists_intro _ bp)
    rw [pure_eq_emp ⟨hne, hb⟩, emp_sepConj]; sep_perm
  refine b16_apply (unpack_box (spF + 0xac8#64) kpkPub (by omega)) (hk := ?_)
  sym_open_inv as ⟨ekPtr, hek_ne, hek_bnd⟩
  refine b16_apply (unpack_box (spF + 0xad8#64) kpkSec (by omega)) (hk := ?_)
  sym_open_inv as ⟨dkPtr, hdk_ne, hdk_bnd⟩
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_steps to 0xb8; sym_bind_regs rKD1P
  have hkem_pack : (ptsToU64 (a.futPtr + 0x3e8#64) .full ekPtr ∗
      ptsToU64 (a.futPtr + 0x3f0#64) .full (BitVec.ofNat 64 kpkPub.length) ∗
      ptsToU64 (a.futPtr + 0x3f8#64) .full dkPtr ∗
      ptsToU64 (a.futPtr + 0x400#64) .full (BitVec.ofNat 64 kpkSec.length) ∗
      ptsTo ekPtr .full kpkPub ∗ m.Block ekPtr kpkPub.length ∗
      ptsTo dkPtr .full kpkSec ∗ m.Block dkPtr kpkSec.length) ⊢
      KemKeyPairOwn m.Block (a.futPtr + 0x3e8#64) .full kpkPub kpkSec := by
    unfold KemKeyPairOwn RustBoxSliceOwn
    simp only [BitVec.add_assoc, BitVec.reduceAdd, hek_len, hdk_len, OfNat.ofNat_ne_zero, ↓reduceIte]
    rw [pure_eq_emp ⟨by bv_omega, trivial, trivial⟩, emp_sepConj]
    refine Entails.trans ?_ (sepConj_mono (sepExists_intro _ ekPtr) (sepExists_intro _ dkPtr))
    rw [pure_eq_emp ⟨by bv_omega, by omega, hek_ne, by omega⟩, emp_sepConj,
      pure_eq_emp ⟨by bv_omega, by omega, hdk_ne, by omega⟩, emp_sepConj]
    sep_perm
  refine b16_apply hkem_pack (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_vec_to_opt m.Block pubPtr kpkRec.publicKey capPub hpub_le hpub_bnd
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_vec_to_opt m.Block privPtr kpkRec.privateKey capPriv hpriv_le hpriv_bnd
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_vec_to_opt m.Block sigPtr kpkRec.signature capSig hsig_le hsig_bnd
    (by sep_frame; exact Entails.rfl) ?_
  b16_cond_dealloc_slot ctx d m b16Win0be4Atom 0xbe4 0xcc#64 rKD1P spF rem
    (spF + 0x60#64) pubPtr capPub hcapPub63 paK2 saK2 rKD1 hcsKD1
  have hsimdKD1 : SimdV10To15Eq rb0 rKD1 := simdV10To15Eq_step (simdV10To15Eq_upd hsimdKem) hcsKD1
  b16_rw_cs rKD1P hcsKD1
  have hpb0 := b16_join_pair (spF + 0xb0#64) a.cxPtr (BitVec.ofNat 64 capSig) (spF + 0xb8#64)
  sep_rw [Entails.of_eq hpb0]
  sym_steps to 0xd4; sym_bind_regs rKD2P
  b16_cond_dealloc_slot ctx d m b16Win0be4Atom 0xbe4 0xe4#64 rKD2P spF rem
    (spF + 0xc0#64) privPtr capPriv hcapPriv63 paK2 saK2 rKD2 hcsKD2
  have hsimdKD2 : SimdV10To15Eq rb0 rKD2 := simdV10To15Eq_step (simdV10To15Eq_upd hsimdKD1) hcsKD2
  b16_rw_cs rKD2P hcsKD2
  sym_bind_regs rKD2'
  b16_cond_dealloc_slot ctx d m b16Win0be4Atom 0xbe4 0xf8#64 rKD2' spF rem
    (spF + 0x58#64) sigPtr capSig hcapSig63 paK2 saK2 rKD3 hcsKD3
  have hsimdKD3 : SimdV10To15Eq rb0 rKD3 := simdV10To15Eq_step hsimdKD2 hcsKD3
  sep_rw [bupd_u64 (spF + 0x410#64), bupd_u64 (spF + 0x418#64),
    bupd_u64 (spF + 0x420#64), bupd_u64 (spF + 0x428#64), bupd_u64 (spF + 0x430#64),
    bupd_u64 (spF + 0x438#64), bupd_u64 (spF + 0x440#64), bupd_u64 (spF + 0x448#64),
    bupd_u64 (spF + 0x450#64), bupd_u64 (spF + 0x458#64), bupd_u32 (spF + 0x460#64),
    bupd_pts (spF + 0x464#64) hpad4Kpk]
  b16_merge_uninit (spF + 0x410#64), 48, [8, 8, 8, 8, 8, 8]
  b16_merge_uninit (spF + 0x440#64), 40, [8, 8, 8, 8, 4, 4]
  refine reaches_bind_framed (by dsimp only [ptsToU8]; sep_frame; exact Entails.rfl)
    (b16_phase1d_finish_0cdc m d a rb0 rKD3 spF paK2 saK2 rem
      ha hsp_lt hspF_al (by omega) (by omega) (by omega) hkp hopk_none
      hcsKD3.sp_eq hcsKD3.x19_eq hcsKD3.x20_eq hcsKD3.x23_eq hcsKD3.x25_eq hcsKD3.x26_eq
      hcsKD3.x27_eq hcsKD3.x29_eq hsimdKD3)
    fun pc' => ?_
  sym_open_inv as ⟨r4, hpc', hsp4, h8_4, h19_4, h20_4, h23_4, h25_4, h26_4, h27_4, h29_4, hsimd4⟩
  rw [hpc']
  sep_rw [bupd_u64 (a.futPtr + 0x508#64), bupd_u64 (a.futPtr + 0x510#64)]
  b16_merge_uninit (a.futPtr + 0x503#64), 0x2e5, [5, 8, 8, 0x2d0]
  sep_rw [Entails.of_eq hpb0.symm]
  sep_rw [bupd_u64 (spF + 0x58#64), bupd_u64 (spF + 0x60#64),
    bupd_u64 (spF + 0x98#64), bupd_u64 (spF + 0xb8#64), bupd_u64 (spF + 0xc0#64),
    bupd_u64 (spF + 0xac0#64), bupd_u64 (spF + 0xac8#64), bupd_u64 (spF + 0xad0#64),
    bupd_u64 (spF + 0xad8#64), bupd_u64 (spF + 0xae0#64), bupd_pts (spF + 0xae8#64) hl8Kem]
  b16_merge_uninit spF, 0x80, [0x58, 8, 8, 0x18]
  b16_merge_uninit (spF + 0x88#64), 0x18, [0x10, 8]
  b16_merge_uninit (spF + 0xb8#64), 16, [8, 8]
  b16_merge_uninit (spF + 0x410#64), 88, [48, 40]
  b16_merge_uninit (spF + 0xac0#64), 48, [8, 8, 8, 8, 8, 8]
  b16_merge_uninit (spF + 0xb8#64), 0xbe8, [16, 0x348, 88, 0x658, 48, 0x1b0]
  exact Reaches.mono_pre (by dsimp only [P1dBody, P1BaseSp, ptsToU8, ptsToU64, spF]; sep_perm)
    (hk (paK2 - mallocPhysCost 21) (saK2 - mallocSlotsCost 21) r4 (by omega) (by omega)
      ⟨hsp4, h19_4, h20_4, h29_4, hsimd4⟩ h8_4 h23_4 h25_4 h26_4 h27_4)

end Phase1

end BugInjection.Proofs.Computational.Bug16.DecryptPrekey1
