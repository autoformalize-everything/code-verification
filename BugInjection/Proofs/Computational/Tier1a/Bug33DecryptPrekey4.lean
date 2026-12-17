/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import BugInjection.Proofs.Computational.Tier1a.MdpCommon
public import BugInjection.Proofs.Computational.Tier1a.Bug33DecryptPrekey3
public import LibsignalBinary.Proofs.Cli.SmallClonePool1
public import LibsignalBinary.Proofs.Cli.RatchetDefs
public import LibsignalBinary.Proofs.Cli.HandshakeClone0
import VerifiedLibraries.MuslRust
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Runtime.Spec
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Protocol.DefsSpecsWire
import LibsignalBinary.Proofs.Protocol.DropGlue
import LibsignalBinary.Proofs.Cli.Coins
import LibsignalBinary.Proofs.Cli.HrmSpecs
import LibsignalBinary.Proofs.Cli.ExtDepsTypes
import LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout
import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs
import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol1
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol2
import LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom
import LibsignalBinary.Proofs.Cli.HandshakeBase
import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0
import LibsignalBinary.Proofs.Cli.RatchetClone0
import LibsignalBinary.Proofs.Cli.RatchetDrop1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt3
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront1
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3b1

/-!
# `Natural/Bug33` `message_decrypt_prekey` Stage B (`Bug33DecryptPrekey4`)

Verifies `Bug33`'s Stage B on the concrete OPK happy path (`+0x15b0 -> rb0.x30`):
1. `bug33_stageb_clone_15b0` (`+0x15b0 -> +0x1b70`): copies `Bug33`'s 12B
   `PreKeyOffsets`, clones the 5 non-empty `Vec<u8>` fields of fresh Bob
   `bobSd`, packs `SessionStructureOwn` at `spF + 0xa80`, passes version check.
2. `bug33_stageb_try_decrypt_1b70` (`+0x1b70 -> +0x01e0`): calls
   `try_decrypt_with_state`, copies `sd''` into `SessionRecord`, skips empty
   `errs`, saves `pt` at `a.futPtr + 0x280`, starts `save_identity`.
3. `bug33_stageb_commit_01e0` (`+0x01e0 -> rb0.x30`): polls `save_identity`,
   calls & polls `mark_kyber_pre_key_used` (**no `remove_pre_key`!** -> `chOpk`
   unchanged), calls & polls `store_session`, drops `SessionStructure` + empty
   `prev`, writes `PollReadyVecResultOwn (some pt)`, sets state `1#8`, returns.
-/

@[expose] public section

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 20000

namespace BugInjection.Proofs.Computational.Tier1a.Bug33DecryptPrekey4

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep
open AtomSep.ObjLink
open VerifiedLibraries.Mallocng
open VerifiedLibraries.Mallocng.Pure
open VerifiedLibraries.MuslRust
open VerifiedLibraries.RustStd hiding ptsToU64_pair_eq
open CryptoGames.LibsignalSession
open CryptoGames.LibsignalSessionApi
open CryptoVerification.LibsignalSpqrV1
open LibsignalBinary.Generated.Cli
open LibsignalBinary.Proofs.Runtime.Spec
open LibsignalBinary.Proofs.Protocol.DefsLayout
open LibsignalBinary.Proofs.Cli.SmallClonePool1
open LibsignalBinary.Proofs.Cli.RatchetDefs (
  amortizedProtoChainClonePhys amortizedProtoChainCloneSlots
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire
open LibsignalBinary.Proofs.Protocol.DropGlue (
  dropGlueSessionStructureSpec_frameX16 dropGlueSessionStructureSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.Coins (CoinsState)
open LibsignalBinary.Proofs.Cli.HrmSpecs
open LibsignalBinary.Proofs.Cli.ExtDepsTypes
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol2
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom
open LibsignalBinary.Proofs.Cli.HandshakeBase (
  handshakeChainCloneAtom messageDecryptPrekeyClosureAtom
  tryDecryptWithStateAtom
)
open LibsignalBinary.Proofs.Cli.HandshakeClone0 (
  ProtoChainCloneBounded ofNat64_add_one_ne_zero ofNat64_eq_zero_iff
  reloc_protoChain reloc_vecU8
)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0 (
  TryDecryptWithStateBounded evalTryDecryptWithState tryDecryptPhysCost
  tryDecryptSlotsCost tryDecryptStackNeed tryDecryptWithStateSpec
  tryDecryptWithStateSpec_frameX16 tryDecryptWithStateSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.RatchetClone0 (ptsToU64_pair_eq pure_eq_emp)
open LibsignalBinary.Proofs.Cli.RatchetDrop1 (
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1
open LibsignalBinary.Proofs.Cli.RatchetEncrypt2
open LibsignalBinary.Proofs.Cli.RatchetEncrypt3
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a (
  ptsToU32_regIds_eq regIdWord
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront1 (
  MdpArgsBlock MdpFrontArgs MdpFrontArgsValid reaches_bupd_sub
  reaches_pers_extract reaches_with_fut_vt sepImp_mp_swap simdV10To15Eq_upd
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3b1 (
  split_vec24_4_16_4
)
open BugInjection.Proofs.Computational.Tier1a.MdpCommon
open BugInjection.Proofs.Computational.Tier1a.Bug33DecryptPrekeyAtoms
open BugInjection.Proofs.Computational.Tier1a.Bug33DecryptPrekeyBase

attribute [local irreducible] CliHwStorageInv

attribute [local simp]
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  noopRetSpec_frameX16 noopRetSpec_frameX30
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
  setSessionStateRawSpec_frameX16 setSessionStateRawSpec_frameX30
  tryDecryptWithStateSpec_frameX16 tryDecryptWithStateSpec_frameX30
  boxed32Ptr3TraitSpec_frameX16 boxed32Ptr3TraitSpec_frameX30
  saveIdentityPollSpec_frameX16 saveIdentityPollSpec_frameX30
  markKyberPreKeyUsedSpec_frameX16 markKyberPreKeyUsedSpec_frameX30
  markKyberPreKeyUsedPollSpec_frameX16 markKyberPreKeyUsedPollSpec_frameX30
  storeSessionPollSpec_frameX16 storeSessionPollSpec_frameX30
  dropGlueSessionStructureSpec_frameX16 dropGlueSessionStructureSpec_frameX30
  readSlice_zero_leBytes128_pair
  word128OfBytesLE_leBytes128_pair_0 word128OfBytesLE_leBytes128_pair_16

/-! ## 1. Stage B Public Types & Local Clone Macro -/

/-- Pool-backed `AbiSpec` for `Cli.handshakeChainCloneAtom` charging
`SMALL_POOL_ENTRY_* + amortizedProtoChainClone*`. -/
def bug33ChainCloneSpec (heap : Nat → Nat → SepProp)
    (dstBlock srcBlock : BitVec 64 → Nat → SepProp)
    (sretPtr srcPtr : BitVec 64) (dq : Dfrac) (ch : ProtoChainData)
    (physAvail slotsAvail allocStackNeed : Nat) : AbiSpec where
  stackNeed := 208 + allocStackNeed
  pre := fun rb =>
    ⌜rb.x0 = sretPtr ∧ rb.x1 = srcPtr ∧ sretPtr.toNat + 104 ≤ 2 ^ 64 ∧
      ProtoChainCloneBounded ch ∧
      SMALL_POOL_ENTRY_PHYS + amortizedProtoChainClonePhys ch ≤ physAvail ∧
      SMALL_POOL_ENTRY_SLOTS + amortizedProtoChainCloneSlots ch ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 104 ∗ ProtoChainOwn srcBlock srcPtr dq ch ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    ProtoChainOwn dstBlock sretPtr .full ch ∗
    ProtoChainOwn srcBlock srcPtr dq ch ∗
    heap (physAvail - SMALL_POOL_ENTRY_PHYS - amortizedProtoChainClonePhys ch)
      (slotsAvail - SMALL_POOL_ENTRY_SLOTS - amortizedProtoChainCloneSlots ch)

#derive_abi_frames bug33ChainCloneSpec

attribute [local simp] bug33ChainCloneSpec_frameX16 bug33ChainCloneSpec_frameX30

/-- Pure preconditions on fresh Bob `bobSd` needed by `Bug33`'s straight-line
Stage B `SessionStructure::clone` (`+0x15b0 -> +0x1b70`). -/
def Bug33FreshBobSd (sd : ProtoSessionData) (msgVer : BitVec 8) : Prop :=
  (∃ sc, sd.senderChain = some sc ∧
    sc.senderRatchetKey.length ≤ 64 ∧ sc.senderRatchetKeyPrivate.length ≤ 64 ∧
    (∀ ck, sc.chainKey = some ck → ck.key.length ≤ 64) ∧ sc.messageKeys = []) ∧
  sd.receiverChains = [] ∧
  sd.pendingPreKey = none ∧ sd.pendingKyberPreKey = none ∧
  1 ≤ sd.localIdentityPublic.length ∧ sd.localIdentityPublic.length ≤ 4096 ∧
  1 ≤ sd.remoteIdentityPublic.length ∧ sd.remoteIdentityPublic.length ≤ 4096 ∧
  1 ≤ sd.rootKey.length ∧ sd.rootKey.length ≤ 4096 ∧
  1 ≤ sd.aliceBaseKey.length ∧ sd.aliceBaseKey.length ≤ 4096 ∧
  1 ≤ sd.pqRatchetState.length ∧ sd.pqRatchetState.length ≤ 262144 ∧
  (if sd.sessionVersion == 0#32 then 2#32 else sd.sessionVersion) =
    msgVer.zeroExtend 32

/-- Stack state left live between `bug33_stageb_clone_15b0` (`+0x1b70`) and
`bug33_stageb_try_decrypt_1b70`. -/
def Bug33PostCloneStack {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (spF : BitVec 64) (a : MdpFrontArgs)
    (pm : PreKeySignalMessage) (bobSd : ProtoSessionData) : SepProp :=
  ptsToUninit spF 0x68 ∗
  ptsToU64 (spF + 0x68#64) .full (a.futPtr + 0xf8#64) ∗
  ptsToU64 (spF + 0x70#64) .full (a.futPtr + 0xe0#64) ∗
  ptsToU64 (spF + 0x78#64) .full (a.ctPtr + 0xc8#64) ∗
  ptsToUninit (spF + 0x80#64) 0x18 ∗
  ptsToU64 (spF + 0x98#64) .full a.localAddrPtr ∗
  ptsToUninit (spF + 0xa0#64) 0x10 ∗
  ptsToU64 (spF + 0xb0#64) .full a.ctPtr ∗
  ptsToU64 (spF + 0xb8#64) .full a.cxPtr ∗
  ptsToU32 (spF + 0xc0#64) .full (pm.message.messageVersion.zeroExtend 32) ∗
  ptsToUninit (spF + 0xc4#64) 4 ∗
  ptsToU64 (spF + 0xc8#64) .full a.pollSretPtr ∗
  ptsToU64 (spF + 0xd0#64) .full a.remoteAddrPtr ∗
  ptsToUninit (spF + 0xd8#64) 0x2b8 ∗
  ptsToU64 (spF + 0x390#64) .full a.remoteAddrPtr ∗
  ptsToUninit (spF + 0x398#64) 4 ∗
  ptsToU8 (spF + 0x39c#64) .full 3#8 ∗
  ptsToUninit (spF + 0x39d#64) 3 ∗
  ptsToU64 (spF + 0x3a0#64) .full (spF + 0x39c#64) ∗
  ptsToU64 (spF + 0x3a8#64) .full a.ctPtr ∗
  ptsToU64 (spF + 0x3b0#64) .full (spF + 0x390#64) ∗
  ptsToU64 (spF + 0x3b8#64) .full 0#64 ∗
  ptsToU64 (spF + 0x3c0#64) .full 8#64 ∗
  ptsToU64 (spF + 0x3c8#64) .full 0#64 ∗
  ptsToUninit (spF + 0x3d0#64) 0x6b0 ∗
  SessionStructureOwn m.Block (spF + 0xa80#64) .full bobSd ∗
  ptsToUninit (spF + 0xbd8#64) 0x88

private theorem bug33_maxLog_of_ctx {pl : LinkPlacement} {ctx : SepProp}
    (subAtom : CodeAtom) (startOff : Nat) (hlog : ctx ⊢ MaxLogOffCtx pl) :
    ctx ⊢ MaxLogOffCtx
      (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id subAtom.id startOff) := hlog

attribute [local irreducible]
  mallocPhysCost mallocSlotsCost
  amortizedProtoChainClonePhys amortizedProtoChainCloneSlots

/-! ## 2. Stage B Part 1: Fresh Bob `SessionStructure::clone` (`+0x15b0 -> +0x1b70`) -/

private abbrev Bug33CloneSrc23 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (a : MdpFrontArgs) (b2 b3 : BitVec 64)
    (sc : ProtoChainData) (bobSd : ProtoSessionData) : SepProp :=
  ptsToU64 (a.futPtr + 0x118#64) .full b2 ∗
  ptsToU64 (a.futPtr + 0x120#64) .full (BitVec.ofNat 64 bobSd.remoteIdentityPublic.length) ∗
  ptsTo b2 .full bobSd.remoteIdentityPublic ∗
  ptsToU64 (a.futPtr + 0x130#64) .full b3 ∗
  ptsToU64 (a.futPtr + 0x138#64) .full (BitVec.ofNat 64 bobSd.rootKey.length) ∗
  ptsTo b3 .full bobSd.rootKey ∗
  ProtoChainOwn m.Block (a.futPtr + 0x188#64) .full sc ∗
  ptsToU32 (a.futPtr + 0x244#64) .full bobSd.previousCounter

private abbrev Bug33CloneSrc45 (a : MdpFrontArgs) (spF b4 b5 wD8 : BitVec 64)
    (bobSd : ProtoSessionData) : SepProp :=
  ptsToU64 (spF + 0xd8#64) .full wD8 ∗
  ptsToU64 (spF + 0xe0#64) .full (BitVec.ofNat 64 bobSd.rootKey.length) ∗
  ptsToU64 (a.futPtr + 0x150#64) .full 0#64 ∗
  ptsToU64 (a.futPtr + 0x160#64) .full b4 ∗
  ptsToU64 (a.futPtr + 0x168#64) .full (BitVec.ofNat 64 bobSd.aliceBaseKey.length) ∗
  ptsTo b4 .full bobSd.aliceBaseKey ∗
  ptsToU64 (a.futPtr + 0x178#64) .full b5 ∗
  ptsToU64 (a.futPtr + 0x180#64) .full (BitVec.ofNat 64 bobSd.pqRatchetState.length) ∗
  ptsTo b5 .full bobSd.pqRatchetState ∗
  ptsToU64 (a.futPtr + 0x1f0#64) .full (-1#64) ∗
  ptsToU64 (a.futPtr + 0x220#64) .full (-1#64) ∗
  ptsToU64 (a.futPtr + 0x248#64) .full (regIdWord bobSd)

private abbrev Bug33PackUninit (spF : BitVec 64) : SepProp :=
  ptsToUninit (spF + 8#64) 16 ∗ ptsToUninit (spF + 0x1c#64) 4 ∗
  ptsToUninit (spF + 0x20#64) 8 ∗ ptsToUninit (spF + 0x2c#64) 4 ∗
  ptsToUninit (spF + 0x30#64) 8

private theorem bug33_stageb_clone_1798 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (a : MdpFrontArgs)
    {rb0 r : MachineRegs} {rem pa1 sa1 : Nat} {b2 b3 : BitVec 64}
    {sc : ProtoChainData} {bobSd : ProtoSessionData} {Keep : SepProp}
    {post : BitVec 64 → SepProp}
    (hpl : RuntimePlacement pl) (hven : ∀ id off, pl.veneerAt id off = none)
    (hctx : ctx ⊢ Bug33DecryptPrekeyCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hrts : RuntimeSatisfiesModule pl)
    (hspF_al : (rb0.sp - 0xcd0#64).toNat % 16 = 0)
    (hsp_lt : (rb0.sp - 0xcd0#64).toNat + 0xc60 ≤ 2 ^ 64)
    (hfut_lt : a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64)
    (hrem : 208 + m.mallocStackNeed ≤ rem)
    (h2_lo : 1 ≤ bobSd.remoteIdentityPublic.length)
    (h2_hi : bobSd.remoteIdentityPublic.length ≤ 4096)
    (h3_lo : 1 ≤ bobSd.rootKey.length) (h3_hi : bobSd.rootKey.length ≤ 4096)
    (hb2_bnd : b2.toNat + bobSd.remoteIdentityPublic.length ≤ 2 ^ 64)
    (hb3_bnd : b3.toNat + bobSd.rootKey.length ≤ 2 ^ 64)
    (hpa1 : mallocPhysCost bobSd.remoteIdentityPublic.length +
      mallocPhysCost bobSd.rootKey.length ≤ pa1)
    (hsa1 : mallocSlotsCost bobSd.remoteIdentityPublic.length +
      mallocSlotsCost bobSd.rootKey.length ≤ sa1)
    (hsp : r.sp = rb0.sp - 0xcd0#64) (hx19 : r.x19 = a.futPtr)
    (hx29 : r.x29 = rb0.sp - 0x60#64) (hsimd : SimdV10To15Eq rb0 r)
    (hk : ∀ (o2 o3 : BitVec 64) (rOut : MachineRegs),
      o2 ≠ 0#64 → o2.toNat + bobSd.remoteIdentityPublic.length ≤ 2 ^ 64 →
      o3 ≠ 0#64 → o3.toNat + bobSd.rootKey.length ≤ 2 ^ 64 →
      rOut.sp = rb0.sp - 0xcd0#64 → rOut.x19 = a.futPtr →
      rOut.x20 = (rb0.sp - 0xcd0#64) + 0x920#64 →
      rOut.x22 = r.x22 → rOut.x23 = r.x23 → rOut.x24 = r.x24 →
      rOut.x25 = r.x25 → rOut.x27 = r.x27 → rOut.x28 = r.x28 →
      rOut.x29 = rb0.sp - 0x60#64 → SimdV10To15Eq rb0 rOut →
      let spF := rb0.sp - 0xcd0#64
      Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x1830#64)
        (ctx ∗ regsOwn rOut ∗ StackBelow spF rem ∗
         ptsToU64 (spF + 0x48#64) .full o3 ∗
         ptsToU32 (spF + 0x54#64) .full bobSd.previousCounter ∗
         ptsToU64 (spF + 0x80#64) .full o2 ∗
         ptsToU64 (spF + 0xd8#64) .full
           (BitVec.ofNat 64 bobSd.remoteIdentityPublic.length) ∗
         ptsToU64 (spF + 0xe0#64) .full (BitVec.ofNat 64 bobSd.rootKey.length) ∗
         Bug33CloneSrc23 m a b2 b3 sc bobSd ∗
         ptsTo o2 .full bobSd.remoteIdentityPublic ∗
         m.Block o2 bobSd.remoteIdentityPublic.length ∗
         ptsTo o3 .full bobSd.rootKey ∗ m.Block o3 bobSd.rootKey.length ∗
         m.Heap (pa1 - mallocPhysCost bobSd.remoteIdentityPublic.length -
             mallocPhysCost bobSd.rootKey.length)
           (sa1 - mallocSlotsCost bobSd.remoteIdentityPublic.length -
             mallocSlotsCost bobSd.rootKey.length) ∗ Keep) post) :
    let spF := rb0.sp - 0xcd0#64
    Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x1798#64)
      (ctx ∗ regsOwn r ∗ StackBelow spF rem ∗
       ptsToUninit (spF + 0x48#64) 8 ∗ ptsToUninit (spF + 0x54#64) 4 ∗
       ptsToUninit (spF + 0x80#64) 8 ∗ ptsToUninit (spF + 0xd8#64) 8 ∗
       ptsToUninit (spF + 0xe0#64) 8 ∗
       Bug33CloneSrc23 m a b2 b3 sc bobSd ∗
       m.Heap pa1 sa1 ∗ Keep) post := by
  dsimp only [Bug33CloneSrc23]; set spF := rb0.sp - 0xcd0#64
  have _ := hspF_al; have _ := hsp_lt; have _ := hfut_lt
  have hmax : ∀ n, n ≤ 262144 → n ≤ MAX_MALLOC_REQ := by
    intro n hn; dsimp [MAX_MALLOC_REQ]; omega
  have hlen2_mod : (BitVec.ofNat 64 bobSd.remoteIdentityPublic.length).toNat =
      bobSd.remoteIdentityPublic.length := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlen3_mod : (BitVec.ofNat 64 bobSd.rootKey.length).toNat =
      bobSd.rootKey.length := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hshim_rem : 0 ≤ rem := Nat.zero_le _
  have halloc_rem : m.mallocStackNeed ≤ rem := by omega
  have hmc_rem : 0 ≤ rem := Nat.zero_le _
  refine reaches_with_bug33Mdp bug33MdpWin_1798 0x1798 0 hven hctx (by decide) rfl
    (by sep_frame; exact Entails.rfl) fun [_] _ hven1 => ?_
  have _ := hven1 bug33MdpWin_1798.id 0x14; have _ := hven1 bug33MdpWin_1798.id 0x20
  have _ := hven1 bug33MdpWin_1798.id 0x34; have _ := hven1 bug33MdpWin_1798.id 0x54
  have _ := hven1 bug33MdpWin_1798.id 0x60; have _ := hven1 bug33MdpWin_1798.id 0x74
  sym_regs
  sym_steps to 0xc; sym_branch hbr_l2z
  · have := (ofNat64_eq_zero_iff (by omega)).mp hbr_l2z; omega
  · mdp_clone_vec m rb0 hpl hrt hm hrts hmax bug33MdpWin_1798 0x1798
      bobSd.remoteIdentityPublic b2 h2_lo hlen2_mod pa1 sa1 (simdV10To15Eq_upd hsimd)
      rA2 ho2_ne ho2_bnd rM2 hsimdM2 hcsS2 hcsA2 hcsM2
    let pa2 := pa1 - mallocPhysCost bobSd.remoteIdentityPublic.length
    let sa2 := sa1 - mallocSlotsCost bobSd.remoteIdentityPublic.length
    sym_steps to 0x4c; sym_branch hbr_l3z
    · have := (ofNat64_eq_zero_iff (by omega)).mp hbr_l3z; omega
    · mdp_clone_vec m rb0 hpl hrt hm hrts hmax bug33MdpWin_1798 0x1798
        bobSd.rootKey b3 h3_lo hlen3_mod pa2 sa2 hsimdM2
        rA3 ho3_ne ho3_bnd rM3 hsimdM3 hcsS3 hcsA3 hcsM3
      refine reaches_apply_sub
        (mdp_protoChain_peek_word0 (block := m.Block) (p := a.futPtr + 0x188#64) (sc := sc))
        (by sep_frame; exact Entails.rfl) ?_
      sym_open_inv as ⟨scW0, hscW0_ne⟩
      sym_steps
      · sym_bind_regs r1830
        exit_mdp_to ctx 0x1830#64
        refine reaches_apply_sub
          (sepImp_mp_swap (ptsToU64 (a.futPtr + 0x188#64) .full scW0)
            (ProtoChainOwn m.Block (a.futPtr + 0x188#64) .full sc))
          (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
        exact Reaches.mono_pre
          (by dsimp only [Bug33CloneSrc23, ptsToU64, ptsToU32, pa2, sa2]; sep_cancel)
          (hk rA2.x0 rA3.x0 r1830 ho2_ne ho2_bnd ho3_ne ho3_bnd
            rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (simdV10To15Eq_upd hsimdM3))

private theorem bug33_stageb_clone_1870 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (a : MdpFrontArgs)
    {rb0 r : MachineRegs} {rem pa3 sa3 : Nat} {b4 b5 wD8 : BitVec 64}
    {bobSd : ProtoSessionData} {Keep : SepProp} {post : BitVec 64 → SepProp}
    (hpl : RuntimePlacement pl) (hven : ∀ id off, pl.veneerAt id off = none)
    (hctx : ctx ⊢ Bug33DecryptPrekeyCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hrts : RuntimeSatisfiesModule pl)
    (hspF_al : (rb0.sp - 0xcd0#64).toNat % 16 = 0)
    (hsp_lt : (rb0.sp - 0xcd0#64).toNat + 0xc60 ≤ 2 ^ 64)
    (hfut_lt : a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64)
    (hrem : 208 + m.mallocStackNeed ≤ rem)
    (h4_lo : 1 ≤ bobSd.aliceBaseKey.length) (h4_hi : bobSd.aliceBaseKey.length ≤ 4096)
    (h5_lo : 1 ≤ bobSd.pqRatchetState.length) (h5_hi : bobSd.pqRatchetState.length ≤ 262144)
    (hb4_bnd : b4.toNat + bobSd.aliceBaseKey.length ≤ 2 ^ 64)
    (hb5_bnd : b5.toNat + bobSd.pqRatchetState.length ≤ 2 ^ 64)
    (hpa3 : mallocPhysCost bobSd.aliceBaseKey.length + mallocPhysCost bobSd.pqRatchetState.length ≤ pa3)
    (hsa3 : mallocSlotsCost bobSd.aliceBaseKey.length + mallocSlotsCost bobSd.pqRatchetState.length ≤ sa3)
    (hsp : r.sp = rb0.sp - 0xcd0#64) (hx19 : r.x19 = a.futPtr)
    (hx24 : r.x24 = BitVec.zeroExtend 64 bobSd.sessionVersion)
    (hx25 : r.x25 = BitVec.ofNat 64 bobSd.localIdentityPublic.length)
    (hx29 : r.x29 = rb0.sp - 0x60#64) (hsimd : SimdV10To15Eq rb0 r)
    (hk : ∀ (o4 o5 : BitVec 64) (rOut : MachineRegs),
      o4 ≠ 0#64 → o4.toNat + bobSd.aliceBaseKey.length ≤ 2 ^ 64 →
      o5 ≠ 0#64 → o5.toNat + bobSd.pqRatchetState.length ≤ 2 ^ 64 →
      rOut.sp = rb0.sp - 0xcd0#64 → rOut.x19 = a.futPtr →
      rOut.x20 = 0#64 → rOut.x21 = o4 → rOut.x22 = wD8 → rOut.x23 = -1#64 →
      rOut.x24 = BitVec.ofNat 64 bobSd.aliceBaseKey.length →
      rOut.x25 = 8#64 → rOut.x26 = o5 →
      rOut.x27 = BitVec.ofNat 64 bobSd.pqRatchetState.length →
      rOut.x28 = BitVec.ofNat 64 bobSd.rootKey.length →
      rOut.x29 = rb0.sp - 0x60#64 →
      rOut.simd.v8.truncate 64 = regIdWord bobSd →
      SimdV10To15Eq rb0 rOut →
      let spF := rb0.sp - 0xcd0#64
      Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x1a78#64)
        (ctx ∗ regsOwn rOut ∗ StackBelow spF rem ∗
         ptsToU64 spF .full (-1#64) ∗ ptsToU64 (spF + 0x38#64) .full (-1#64) ∗
         ptsToU64 (spF + 0x58#64) .full (BitVec.ofNat 64 bobSd.localIdentityPublic.length) ∗
         ptsToU32 (spF + 0x64#64) .full bobSd.sessionVersion ∗
         Bug33CloneSrc45 a spF b4 b5 wD8 bobSd ∗
         ptsTo o4 .full bobSd.aliceBaseKey ∗ m.Block o4 bobSd.aliceBaseKey.length ∗
         ptsTo o5 .full bobSd.pqRatchetState ∗ m.Block o5 bobSd.pqRatchetState.length ∗
         m.Heap (pa3 - mallocPhysCost bobSd.aliceBaseKey.length - mallocPhysCost bobSd.pqRatchetState.length)
           (sa3 - mallocSlotsCost bobSd.aliceBaseKey.length - mallocSlotsCost bobSd.pqRatchetState.length) ∗
         Keep) post) :
    let spF := rb0.sp - 0xcd0#64
    Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x1870#64)
      (ctx ∗ regsOwn r ∗ StackBelow spF rem ∗
       ptsToUninit spF 8 ∗ ptsToUninit (spF + 0x38#64) 8 ∗
       ptsToUninit (spF + 0x58#64) 8 ∗ ptsToUninit (spF + 0x64#64) 4 ∗
       Bug33CloneSrc45 a spF b4 b5 wD8 bobSd ∗
       m.Heap pa3 sa3 ∗ Keep) post := by
  dsimp only [Bug33CloneSrc45]; set spF := rb0.sp - 0xcd0#64
  have _ := hspF_al; have _ := hsp_lt; have _ := hfut_lt
  have hmax : ∀ n, n ≤ 262144 → n ≤ MAX_MALLOC_REQ := by
    intro n hn; dsimp [MAX_MALLOC_REQ]; omega
  have hlen4_mod : (BitVec.ofNat 64 bobSd.aliceBaseKey.length).toNat =
      bobSd.aliceBaseKey.length := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlen5_mod : (BitVec.ofNat 64 bobSd.pqRatchetState.length).toNat =
      bobSd.pqRatchetState.length := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hshim_rem : 0 ≤ rem := Nat.zero_le _
  have halloc_rem : m.mallocStackNeed ≤ rem := by omega
  have hmc_rem : 0 ≤ rem := Nat.zero_le _
  refine reaches_with_bug33Mdp bug33MdpWin_186c 0x186c 4 hven hctx (by decide) rfl
    (by sep_frame; exact Entails.rfl) fun [_] _ _ => ?_
  sym_regs
  sym_steps; mdp_bind_upd rb0 hsimd r190c hsimd190c
  exit_mdp_to ctx 0x190c#64
  refine reaches_with_bug33Mdp bug33MdpWin_190c 0x190c 0 hven hctx (by decide) rfl
    (by sep_frame; exact Entails.rfl) fun [_] _ _ => ?_
  sym_steps; mdp_bind_upd rb0 hsimd190c r1968 hsimd1968
  exit_mdp_to ctx 0x1968#64
  refine reaches_with_bug33Mdp bug33MdpWin_1968 0x1968 0 hven hctx (by decide) rfl
    (by sep_frame; exact Entails.rfl) fun [_] _ _ => ?_
  sym_steps; mdp_bind_upd rb0 hsimd1968 r19cc hsimd19cc
  exit_mdp_to ctx 0x19cc#64
  refine reaches_with_bug33Mdp bug33MdpWin_19cc 0x19cc 0 hven hctx (by decide) rfl
    (by sep_frame; exact Entails.rfl) fun [_] _ hven5 => ?_
  have _ := hven5 bug33MdpWin_19cc.id 0x28; have _ := hven5 bug33MdpWin_19cc.id 0x34
  have _ := hven5 bug33MdpWin_19cc.id 0x48; have _ := hven5 bug33MdpWin_19cc.id 0x70
  have _ := hven5 bug33MdpWin_19cc.id 0x7c; have _ := hven5 bug33MdpWin_19cc.id 0x90
  sym_steps to 0x20; sym_branch hbr_l4z
  · have := (ofNat64_eq_zero_iff (by omega)).mp hbr_l4z; omega
  · mdp_clone_vec m rb0 hpl hrt hm hrts hmax bug33MdpWin_19cc 0x19cc
      bobSd.aliceBaseKey b4 h4_lo hlen4_mod pa3 sa3 (simdV10To15Eq_upd hsimd19cc)
      rA4 ho4_ne ho4_bnd rM4 hsimdM4 hcsS4 hcsA4 hcsM4
    let pa4 := pa3 - mallocPhysCost bobSd.aliceBaseKey.length
    let sa4 := sa3 - mallocSlotsCost bobSd.aliceBaseKey.length
    sym_steps to 0x58; sym_branch hbr_l5z
    · have := (ofNat64_eq_zero_iff (by omega)).mp hbr_l5z; omega
    · mdp_clone_vec m rb0 hpl hrt hm hrts hmax bug33MdpWin_19cc 0x19cc
        bobSd.pqRatchetState b5 h5_lo hlen5_mod pa4 sa4 hsimdM4
        rA5 ho5_ne ho5_bnd rM5 hsimdM5 hcsS5 hcsA5 hcsM5
      sym_steps; sym_bind_regs r1a78
      exit_mdp_to ctx 0x1a78#64
      have hd8_eq : r1a78.simd.v8.truncate 64 = regIdWord bobSd := by
        dsimp only [r1a78]
        rw [hcsM5.d8_eq, hcsA5.d8_eq, hcsS5.d8_eq, hcsM4.d8_eq, hcsA4.d8_eq, hcsS4.d8_eq]
        simp
      exact Reaches.mono_pre
        (by dsimp only [Bug33CloneSrc45, ptsToU64, ptsToU32, pa4, sa4]; sep_cancel)
        (hk rA4.x0 rA5.x0 r1a78 ho4_ne ho4_bnd ho5_ne ho5_bnd
          rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hd8_eq
          (simdV10To15Eq_upd hsimdM5))

private theorem bug33_stageb_pack_1a78 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (a : MdpFrontArgs)
    {rb0 r : MachineRegs} {rem : Nat}
    {o1 o2 o3 o4 o5 scW : BitVec 64} {scQ1 scQ2 scQ3 scQ4 scQ5 scQ6 : BitVec 128}
    {bsSc : List (BitVec 8)} {sc : ProtoChainData} {pm : PreKeySignalMessage}
    {bobSd : ProtoSessionData} {Keep : SepProp} {post : BitVec 64 → SepProp}
    (hven : ∀ id off, pl.veneerAt id off = none)
    (hctx : ctx ⊢ Bug33DecryptPrekeyCtx pl)
    (hspF_al : (rb0.sp - 0xcd0#64).toNat % 16 = 0)
    (hsp_lt : (rb0.sp - 0xcd0#64).toNat + 0xc60 ≤ 2 ^ 64)
    (hsc_s : bobSd.senderChain = some sc) (hrc_n : bobSd.receiverChains = [])
    (hppk_n : bobSd.pendingPreKey = none) (hpkp_n : bobSd.pendingKyberPreKey = none)
    (h1_lo : 1 ≤ bobSd.localIdentityPublic.length) (h1_hi : bobSd.localIdentityPublic.length ≤ 4096)
    (h2_lo : 1 ≤ bobSd.remoteIdentityPublic.length) (h2_hi : bobSd.remoteIdentityPublic.length ≤ 4096)
    (h3_lo : 1 ≤ bobSd.rootKey.length) (h3_hi : bobSd.rootKey.length ≤ 4096)
    (h4_lo : 1 ≤ bobSd.aliceBaseKey.length) (h4_hi : bobSd.aliceBaseKey.length ≤ 4096)
    (h5_lo : 1 ≤ bobSd.pqRatchetState.length) (h5_hi : bobSd.pqRatchetState.length ≤ 262144)
    (hver_eq : (if bobSd.sessionVersion == 0#32 then 2#32 else bobSd.sessionVersion) =
      pm.message.messageVersion.zeroExtend 32)
    (ho1_ne : o1 ≠ 0#64) (ho1_bnd : o1.toNat + bobSd.localIdentityPublic.length ≤ 2 ^ 64)
    (ho2_ne : o2 ≠ 0#64) (ho2_bnd : o2.toNat + bobSd.remoteIdentityPublic.length ≤ 2 ^ 64)
    (ho3_ne : o3 ≠ 0#64) (ho3_bnd : o3.toNat + bobSd.rootKey.length ≤ 2 ^ 64)
    (ho4_ne : o4 ≠ 0#64) (ho4_bnd : o4.toNat + bobSd.aliceBaseKey.length ≤ 2 ^ 64)
    (ho5_ne : o5 ≠ 0#64) (ho5_bnd : o5.toNat + bobSd.pqRatchetState.length ≤ 2 ^ 64)
    (hsc_w : ∀ p, ptsTo p .full bsSc =
      (ptsToU64 p .full scW ∗
       ptsToU128 (p + 8#64) .full scQ1 ∗ ptsToU128 (p + 24#64) .full scQ2 ∗
       ptsToU128 (p + 40#64) .full scQ3 ∗ ptsToU128 (p + 56#64) .full scQ4 ∗
       ptsToU128 (p + 72#64) .full scQ5 ∗ ptsToU128 (p + 88#64) .full scQ6))
    (hsp : r.sp = rb0.sp - 0xcd0#64) (hx19 : r.x19 = a.futPtr)
    (hx20 : r.x20 = 0#64) (hx21 : r.x21 = o4)
    (hx22 : r.x22 = BitVec.ofNat 64 bobSd.remoteIdentityPublic.length)
    (hx23 : r.x23 = -1#64) (hx24 : r.x24 = BitVec.ofNat 64 bobSd.aliceBaseKey.length)
    (hx25 : r.x25 = 8#64) (hx26 : r.x26 = o5)
    (hx27 : r.x27 = BitVec.ofNat 64 bobSd.pqRatchetState.length)
    (hx28 : r.x28 = BitVec.ofNat 64 bobSd.rootKey.length)
    (hx29 : r.x29 = rb0.sp - 0x60#64) (hd8 : r.simd.v8.truncate 64 = regIdWord bobSd)
    (hsimd : SimdV10To15Eq rb0 r)
    (hk : ∀ (rC : MachineRegs),
      rC.sp = rb0.sp - 0xcd0#64 → rC.x19 = a.futPtr →
      rC.x29 = rb0.sp - 0x60#64 → SimdV10To15Eq rb0 rC →
      let spF := rb0.sp - 0xcd0#64
      Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x1b70#64)
        (ctx ∗ regsOwn rC ∗ StackBelow spF rem ∗ Bug33PackUninit spF ∗
         ptsToUninit (spF + 0x38#64) 8 ∗
         ptsToUninit (spF + 0x40#64) 16 ∗ ptsToUninit (spF + 0x54#64) 4 ∗
         ptsToUninit (spF + 0x58#64) 8 ∗ ptsToUninit (spF + 0x64#64) 4 ∗
         ptsToUninit (spF + 0x80#64) 8 ∗ ptsToUninit (spF + 0xa0#64) 8 ∗
         ptsToU32 (spF + 0xc0#64) .full (pm.message.messageVersion.zeroExtend 32) ∗
         ptsToUninit (spF + 0x920#64) 96 ∗
         SessionStructureOwn m.Block (spF + 0xa80#64) .full bobSd ∗ Keep) post) :
    let spF := rb0.sp - 0xcd0#64
    Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x1a78#64)
      (ctx ∗ regsOwn r ∗ StackBelow spF rem ∗ Bug33PackUninit spF ∗
       ptsToU64 (spF + 0x38#64) .full (-1#64) ∗
       ptsToU64 (spF + 0x40#64) .full scW ∗ ptsToU64 (spF + 0x48#64) .full o3 ∗
       ptsToU32 (spF + 0x54#64) .full bobSd.previousCounter ∗
       ptsToU64 (spF + 0x58#64) .full (BitVec.ofNat 64 bobSd.localIdentityPublic.length) ∗
       ptsToU32 (spF + 0x64#64) .full bobSd.sessionVersion ∗
       ptsToU64 (spF + 0x80#64) .full o2 ∗ ptsToU64 (spF + 0xa0#64) .full o1 ∗
       ptsToU32 (spF + 0xc0#64) .full (pm.message.messageVersion.zeroExtend 32) ∗
       ptsTo (spF + 0x920#64) .full (leBytes128 scQ1 ++ leBytes128 scQ2) ∗
       ptsTo (spF + 0x940#64) .full (leBytes128 scQ3 ++ leBytes128 scQ4) ∗
       ptsTo (spF + 0x960#64) .full (leBytes128 scQ5 ++ leBytes128 scQ6) ∗
       ptsToUninit (spF + 0xa80#64) 344 ∗
       ptsTo o1 .full bobSd.localIdentityPublic ∗ m.Block o1 bobSd.localIdentityPublic.length ∗
       ptsTo o2 .full bobSd.remoteIdentityPublic ∗ m.Block o2 bobSd.remoteIdentityPublic.length ∗
       ptsTo o3 .full bobSd.rootKey ∗ m.Block o3 bobSd.rootKey.length ∗
       ptsTo o4 .full bobSd.aliceBaseKey ∗ m.Block o4 bobSd.aliceBaseKey.length ∗
       ptsTo o5 .full bobSd.pqRatchetState ∗ m.Block o5 bobSd.pqRatchetState.length ∗
       (ptsTo (spF + 0xb10#64) .full bsSc -∗ ProtoChainOwn m.Block (spF + 0xb10#64) .full sc) ∗
       Keep) post := by
  dsimp only [Bug33PackUninit]; set spF := rb0.sp - 0xcd0#64
  have _ := hspF_al; have _ := hsp_lt
  sym_uninit_split spF + 0xa80#64,
    List.replicate 19 8 ++ List.replicate 6 16 ++
    [8, 8, 8, 4, 4, 8, 4, 4, 8, 8, 8, 4, 4, 4, 4, 8]
  refine reaches_materialize_uninit (spF + 8#64) 16
    (by sep_frame; exact Entails.rfl) fun u08 hu08 => ?_
  refine reaches_materialize_uninit (spF + 0x1c#64) 4
    (by sep_frame; exact Entails.rfl) fun u1c hu1c => ?_
  refine reaches_materialize_uninit (spF + 0x20#64) 8
    (by sep_frame; exact Entails.rfl) fun u20 hu20 => ?_
  refine reaches_materialize_uninit (spF + 0x2c#64) 4
    (by sep_frame; exact Entails.rfl) fun u2c hu2c => ?_
  refine reaches_materialize_uninit (spF + 0x30#64) 8
    (by sep_frame; exact Entails.rfl) fun u30 hu30 => ?_
  refine reaches_materialize_uninit (spF + 0xba4#64) 4
    (by sep_frame; exact Entails.rfl) fun pPpk huPpk => ?_
  refine reaches_materialize_uninit (spF + 0xbc4#64) 4
    (by sep_frame; exact Entails.rfl) fun pPkp huPkp => ?_
  have hp40 := ptsToU64_pair_eq (spF + 0x40#64) scW o3
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp40
  sep_rw [Entails.of_eq hp40]
  refine reaches_with_bug33Mdp bug33MdpWin_1a78 0x1a78 0 hven hctx (by decide) rfl
    (by sep_frame; exact Entails.rfl) fun [_] _ _ => ?_
  sym_regs
  sym_steps to 0xf4; sym_branch hver_ne
  · exact False.elim (ver_check_contra bobSd.sessionVersion
      pm.message.messageVersion hver_eq hver_ne)
  · sym_bind_regs rC
    exit_mdp_to ctx 0x1b70#64
    have hsc_out := (hsc_w (spF + 0xb10#64)).symm
    dsimp only [ptsToU64, ptsToU128] at hsc_out
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hsc_out
    have hpack_clone := mdp_pack_cloned_ss (block := m.Block) (p := spF + 0xa80#64)
      (o1 := o1) (o2 := o2) (o3 := o3) (o4 := o4) (o5 := o5)
      (wPpk8 := word64OfBytesLE u08 8) (wPpk24 := word32OfBytesLE u30 0)
      (wPpk28 := word32OfBytesLE u30 4) (wPpk32 := word64OfBytesLE u20 0)
      (wPpk40 := word32OfBytesLE u2c 0) (wPkp8 := word64OfBytesLE u08 0)
      (wPkp24 := word32OfBytesLE u1c 0) (bsSc := bsSc) (pPpk := pPpk) (pPkp := pPkp)
      (by bv_omega) hsc_s hrc_n hppk_n hpkp_n
      h1_lo (by omega) h2_lo (by omega) h3_lo (by omega) h4_lo (by omega) h5_lo (by omega)
      ho1_ne ho1_bnd ho2_ne ho2_bnd ho3_ne ho3_bnd ho4_ne ho4_bnd ho5_ne ho5_bnd huPpk huPkp
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpack_clone
    rw [hd8]; sep_rw [Entails.of_eq hsc_out]
    refine reaches_apply_sub hpack_clone (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo_len (spF + 8#64) 16 hu08 (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo_len (spF + 0x1c#64) 4 hu1c (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo_len (spF + 0x20#64) 8 hu20 (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo_len (spF + 0x2c#64) 4 hu2c (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo_len (spF + 0x30#64) 8 hu30 (by sep_frame; exact Entails.rfl) ?_
    sym_reclaim spF + 0x38#64, 8
    sym_reclaim spF + 0x40#64, 16
    sym_reclaim spF + 0x54#64, 4
    sym_reclaim spF + 0x58#64, 8
    sym_reclaim spF + 0x64#64, 4
    sym_reclaim spF + 0x80#64, 8
    sym_reclaim spF + 0xa0#64, 8
    sym_reclaim spF + 0x920#64, 96
    exact Reaches.mono_pre (by dsimp only [Bug33PackUninit, ptsToU32]; sep_cancel)
      (hk rC rfl rfl rfl (simdV10To15Eq_upd hsimd))

theorem bug33_stageb_clone_15b0 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (a : MdpFrontArgs)
    {rb0 rB : MachineRegs} {rem paB saB : Nat} {dqCt : Dfrac}
    {pm : PreKeySignalMessage} {kp : KyberPayload}
    {innerAddrs : Option (List (BitVec 8))} {bobSd : ProtoSessionData}
    {Keep : SepProp} {post : BitVec 64 → SepProp}
    (hpl : RuntimePlacement pl) (hven : ∀ id off, pl.veneerAt id off = none)
    (hctx : ctx ⊢ Bug33DecryptPrekeyCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hrts : RuntimeSatisfiesModule pl)
    (hchain : ∀ srcBlock sretPtr srcPtr dq ch pa sa,
      AbiCallOk onExit (pl.atomAddr handshakeChainCloneAtom.id) ctx
        (bug33ChainCloneSpec m.Heap m.Block srcBlock sretPtr srcPtr dq ch pa sa
          m.mallocStackNeed))
    (ha : MdpFrontArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0)
    (hf_le : 3280 ≤ rb0.sp.toNat)
    (hrem : 208 + m.mallocStackNeed ≤ rem)
    (hpaB : 10000000 ≤ paB) (hsaB : 640 ≤ saB)
    (hfresh : Bug33FreshBobSd bobSd pm.message.messageVersion)
    (hspB : rB.sp = rb0.sp - 0xcd0#64) (hx19 : rB.x19 = a.futPtr)
    (hx21 : rB.x21 = a.remoteAddrPtr) (hx25 : rB.x25 = a.ctPtr + 0xc8#64)
    (hx27 : rB.x27 = a.pollSretPtr) (hx29 : rB.x29 = rb0.sp - 0x60#64)
    (hsimdB : SimdV10To15Eq rb0 rB)
    (hk : ∀ paC saC (rC : MachineRegs),
      paB - 10000000 ≤ paC → saB - 640 ≤ saC →
      rC.sp = rb0.sp - 0xcd0#64 → rC.x19 = a.futPtr →
      rC.x29 = rb0.sp - 0x60#64 → SimdV10To15Eq rb0 rC →
      let spF := rb0.sp - 0xcd0#64
      Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x1b70#64)
        (ctx ∗ regsOwn rC ∗ StackBelow spF rem ∗
         MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
         SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] (some bobSd) ∗
         ptsToUninit (a.futPtr + 0x250#64) 0x48 ∗
         ptsToU64 (a.futPtr + 0x298#64) .full
           (1#64 ||| (kp.preKeyId.zeroExtend 64 <<< 32)) ∗
         ptsToU32 (a.futPtr + 0x2a0#64) .full pm.signedPreKeyId ∗
         PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
         Bug33PostCloneStack m spF a pm bobSd ∗ m.Heap paC saC ∗ Keep) post) :
    let spF := rb0.sp - 0xcd0#64
    Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x15b0#64)
      (ctx ∗ regsOwn rB ∗ StackBelow spF rem ∗
       MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
       SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] (some bobSd) ∗
       ptsToUninit (a.futPtr + 0x250#64) 8 ∗
       ptsToU64 (a.futPtr + 0x258#64) .full
         (1#64 ||| (kp.preKeyId.zeroExtend 64 <<< 32)) ∗
       ptsToU32 (a.futPtr + 0x260#64) .full pm.signedPreKeyId ∗
       ptsToUninit (a.futPtr + 0x264#64) 0x40 ∗
       PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
       ptsToUninit spF 0xb8 ∗ ptsToU64 (spF + 0xb8#64) .full a.cxPtr ∗
       ptsToUninit (spF + 0xc0#64) 0xba0 ∗ m.Heap paB saB ∗ Keep) post := by
  dsimp only; set spF := rb0.sp - 0xcd0#64
  rcases hfresh with ⟨⟨sc, hsc_s, hsc1, hsc2, hsc3, hsc4⟩, hrc_n, hppk_n, hpkp_n,
    h1_lo, h1_hi, h2_lo, h2_hi, h3_lo, h3_hi, h4_lo, h4_hi, h5_lo, h5_hi, hver_eq⟩
  have ⟨hsc_bnd, hsc_p, hsc_s_cost⟩ := mdp_chain_clone_budget sc hsc1 hsc2 hsc3 hsc4
  have hfut_lt : a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
  have hsp_lt : spF.toNat + 0xc60 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have h3d0_104 : (spF + 0x3d0#64).toNat + 104 ≤ 2 ^ 64 := by bv_omega
  have hb10_104 : (spF + 0xb10#64).toNat + 104 ≤ 2 ^ 64 := by bv_omega
  have ⟨hbudP, hbudS⟩ := mdp_vec_clone_budget
    bobSd.localIdentityPublic.length bobSd.remoteIdentityPublic.length
    bobSd.rootKey.length bobSd.aliceBaseKey.length bobSd.pqRatchetState.length
    h1_hi h2_hi h3_hi h4_hi h5_hi
  have hmax : ∀ n, n ≤ 262144 → n ≤ MAX_MALLOC_REQ := by
    intro n hn; dsimp [MAX_MALLOC_REQ]; omega
  sym_uninit_split spF,
    [8, 16, 4, 4, 8, 4, 4, 8, 8, 8, 8, 4, 4, 8, 4, 4, 16, 8, 8, 16, 8, 8, 8, 8]
  sym_uninit_split spF + 0xc0#64,
    [4, 4, 16, 8, 8, 0x2a8, 8, 4, 1, 3, 8, 8, 8, 8, 8, 8, 0x550, 32, 32, 32, 0x100, 344, 0x88]
  sym_uninit_split a.futPtr + 0x264#64, [0x34, 8, 4]
  have hpf8 : (a.futPtr + 0xe0#64) + 0x18#64 = a.futPtr + 0xf8#64 := by
    rw [BitVec.add_assoc]; rfl
  have hsub24 : (a.futPtr + 0xf8#64) - 24#64 = a.futPtr + 0xe0#64 := by
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
  dsimp only [SessionRecordRawOwn, OptSessionStructureOwn, SessionStructureOwn]
  rw [hpf8]
  sym_open_inv as ⟨hrec_bnd, hss_bnd⟩
  rw [hsc_s, hrc_n, hppk_n, hpkp_n]
  dsimp only [RustVecU8Own, VecProtoChainOwn, OptProtoChainOwn,
    OptPendingPreKeyOwn, OptPendingKyberOwn]
  sym_open_inv as ⟨c1, b1, c2, b2, c3, b3, cRc, bRc, c4, b4, c5, b5,
    ppkT40, pkpT24,
    hb1_h, h1_le, h1_63, hb1_ne, hb1_bnd,
    hb2_h, h2_le, h2_63, hb2_ne, hb2_bnd,
    hb3_h, h3_le, h3_63, hb3_ne, hb3_bnd,
    hbRc_h, hRc_le, hRc_63, hRc_104, hbRc_ne, hbRc_al, hbRc_bnd,
    hb4_h, h4_le, h4_63, hb4_ne, hb4_bnd,
    hb5_h, h5_le, h5_63, hb5_ne, hb5_bnd,
    hppk_bnd, hppk_40, hpkp_bnd, hpkp_24⟩
  have hc1_nz : c1 ≠ 0 := by omega
  have hc2_nz : c2 ≠ 0 := by omega
  have hc3_nz : c3 ≠ 0 := by omega
  have hc4_nz : c4 ≠ 0 := by omega
  have hc5_nz : c5 ≠ 0 := by omega
  let pa1 := paB - mallocPhysCost bobSd.localIdentityPublic.length
  let sa1 := saB - mallocSlotsCost bobSd.localIdentityPublic.length
  let pa2 := pa1 - mallocPhysCost bobSd.remoteIdentityPublic.length
  let sa2 := sa1 - mallocSlotsCost bobSd.remoteIdentityPublic.length
  let pa3a := pa2 - mallocPhysCost bobSd.rootKey.length
  let sa3a := sa2 - mallocSlotsCost bobSd.rootKey.length
  let pa3 := pa3a - SMALL_POOL_ENTRY_PHYS - amortizedProtoChainClonePhys sc
  let sa3 := sa3a - SMALL_POOL_ENTRY_SLOTS - amortizedProtoChainCloneSlots sc
  have hpa1_ok : mallocPhysCost bobSd.remoteIdentityPublic.length +
      mallocPhysCost bobSd.rootKey.length ≤ pa1 := by omega
  have hsa1_ok : mallocSlotsCost bobSd.remoteIdentityPublic.length +
      mallocSlotsCost bobSd.rootKey.length ≤ sa1 := by omega
  have hpa3_ch : SMALL_POOL_ENTRY_PHYS + amortizedProtoChainClonePhys sc ≤ pa3a := by omega
  have hsa3_ch : SMALL_POOL_ENTRY_SLOTS + amortizedProtoChainCloneSlots sc ≤ sa3a := by omega
  have hpa3_ok : mallocPhysCost bobSd.aliceBaseKey.length +
      mallocPhysCost bobSd.pqRatchetState.length ≤ pa3 := by omega
  have hsa3_ok : mallocSlotsCost bobSd.aliceBaseKey.length +
      mallocSlotsCost bobSd.pqRatchetState.length ≤ sa3 := by omega
  have hpaC_ge : paB - 10000000 ≤ pa3 - mallocPhysCost bobSd.aliceBaseKey.length -
      mallocPhysCost bobSd.pqRatchetState.length := by omega
  have hsaC_ge : saB - 640 ≤ sa3 - mallocSlotsCost bobSd.aliceBaseKey.length -
      mallocSlotsCost bobSd.pqRatchetState.length := by omega
  have hb2_bnd' : b2.toNat + bobSd.remoteIdentityPublic.length ≤ 2 ^ 64 :=
    Nat.le_trans (Nat.add_le_add_left h2_le _) hb2_bnd
  have hb3_bnd' : b3.toNat + bobSd.rootKey.length ≤ 2 ^ 64 :=
    Nat.le_trans (Nat.add_le_add_left h3_le _) hb3_bnd
  have hb4_bnd' : b4.toNat + bobSd.aliceBaseKey.length ≤ 2 ^ 64 :=
    Nat.le_trans (Nat.add_le_add_left h4_le _) hb4_bnd
  have hb5_bnd' : b5.toNat + bobSd.pqRatchetState.length ≤ 2 ^ 64 :=
    Nat.le_trans (Nat.add_le_add_left h5_le _) hb5_bnd
  have hrepack_rec := mdp_repack_rec (block := m.Block) (p := a.futPtr + 0xe0#64) (prev := [])
    hrec_bnd hsc_s hrc_n hppk_n hpkp_n
    h1_le h1_63 hb1_ne hb1_bnd hc1_nz h2_le h2_63 hb2_ne hb2_bnd hc2_nz
    h3_le h3_63 hb3_ne hb3_bnd hc3_nz hRc_le hRc_63 hRc_104 hbRc_ne hbRc_al hbRc_bnd
    h4_le h4_63 hb4_ne hb4_bnd hc4_nz h5_le h5_63 hb5_ne hb5_bnd hc5_nz hppk_40 hpkp_24
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hrepack_rec
  have h68_sp := (ptsToU64_pair_eq (spF + 0x68#64) (a.futPtr + 0xf8#64) (a.futPtr + 0xe0#64)).symm
  have hb0_sp := (ptsToU64_pair_eq (spF + 0xb0#64) a.ctPtr a.cxPtr).symm
  have hc8_sp := (ptsToU64_pair_eq (spF + 0xc8#64) a.pollSretPtr a.remoteAddrPtr).symm
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h68_sp hb0_sp hc8_sp
  have hlen1_mod : (BitVec.ofNat 64 bobSd.localIdentityPublic.length).toNat =
      bobSd.localIdentityPublic.length := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  simp only [hc1_nz, hc2_nz, hc3_nz, hc4_nz, hc5_nz, ↓reduceIte,
    BitVec.add_assoc, BitVec.reduceAdd]
  have hreg_join := ptsToU32_regIds_eq (a.futPtr + 0x248#64) bobSd
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hreg_join
  sep_rw [Entails.of_eq hreg_join]
  dsimp only [MdpArgsBlock, PreKeySignalMessageOwn]
  sym_open_inv as ⟨pad7Pm, hct_248, hpad7Pm⟩
  dsimp only [LibsignalBinary.Proofs.Protocol.DefsLayout.SignalMessageOwn]
  sym_open_inv as ⟨pad7Sm, hsm_bnd, hpad7Sm⟩
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hmb_pair := ptsToU64_pair_eq (a.futPtr + 0x70#64) a.ctPtr a.remoteAddrPtr
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hmb_pair
  sep_rw [Entails.of_eq hmb_pair]
  refine reaches_with_bug33Mdp bug33MdpWin_150c 0x150c 0xa4 hven hctx (by decide) rfl
    (by sep_frame; exact Entails.rfl) fun [_] _ hven0 => ?_
  have _ := hven0 bug33MdpWin_150c.id 0x138; have _ := hven0 bug33MdpWin_150c.id 0x144
  have _ := hven0 bug33MdpWin_150c.id 0x158
  sym_regs
  sym_steps to 0xf4
  sym_reclaim spF + 0xb0#64, 16
  sym_steps to 0x124; sym_branch hbr_none
  · exact False.elim (Bool.eq_false_iff.mp (ofNat64_add_one_ne_zero h1_63) hbr_none)
  · sym_steps to 0x130; sym_branch hbr_l1z
    · have := (ofNat64_eq_zero_iff (by omega)).mp hbr_l1z; omega
    · have hshim_rem : 0 ≤ rem := Nat.zero_le _
      have halloc_rem : m.mallocStackNeed ≤ rem := by omega
      have hmc_rem : 0 ≤ rem := Nat.zero_le _
      mdp_clone_vec m rb0 hpl hrt hm hrts hmax bug33MdpWin_150c 0x150c
        bobSd.localIdentityPublic b1 h1_lo hlen1_mod paB saB (simdV10To15Eq_upd hsimdB)
        rA1 ho1_ne ho1_bnd rM1 hsimdM1 hcsS1 hcsA1 hcsM1
      sym_steps; sym_bind_regs r1798
      have h24_1798 : r1798.x24 = BitVec.zeroExtend 64 bobSd.sessionVersion := rfl
      have h25_1798 : r1798.x25 = BitVec.ofNat 64 bobSd.localIdentityPublic.length := rfl
      have h28_1798 : r1798.x28 = spF + 0x360#64 := rfl
      exit_mdp_to ctx 0x1798#64
      refine Reaches.mono_pre
        (by dsimp only [Bug33CloneSrc23, ptsToU64, ptsToU32, pa1, sa1]; sep_frame; exact Entails.rfl)
        (bug33_stageb_clone_1798 m a (rb0 := rb0) (r := r1798) (rem := rem)
          (pa1 := pa1) (sa1 := sa1) (b2 := b2) (b3 := b3) (sc := sc) (bobSd := bobSd)
          hpl hven hctx hrt hm hrts hspF_al hsp_lt hfut_lt hrem h2_lo h2_hi h3_lo h3_hi
          hb2_bnd' hb3_bnd' hpa1_ok hsa1_ok rfl rfl rfl (simdV10To15Eq_upd hsimdM1)
          fun o2 o3 r1830 ho2_ne ho2_bnd ho3_ne ho3_bnd
            hsp18 h19_18 h20_18 h22_18 h23_18 h24_18 h25_18 h27_18 h28_18 h29_18 hsimd18 => ?_)
      dsimp only [Bug33CloneSrc23]
      change r1830.sp = spF at hsp18; change r1830.x20 = spF + 0x920#64 at h20_18
      rw [h24_1798] at h24_18; rw [h25_1798] at h25_18; rw [h28_1798] at h28_18
      clear h24_1798 h25_1798 h28_1798 h22_18 h23_18 h27_18 hsimdM1 hcsM1 hcsA1 hcsS1 r1798 rM1
      sym_uninit_split spF + 0x3d0#64, [104, 0x4e8]
      refine reaches_with_bug33Mdp bug33MdpWin_1830 0x1830 0 hven hctx
        (by decide) rfl (by sep_frame; exact Entails.rfl) fun [_] _ hvenCh => ?_
      have _ := hvenCh bug33MdpWin_1830.id 0x8
      sym_regs
      sym_steps
      have hch_p : (spF + 0x3d0#64).toNat + 104 ≤ 2 ^ 64 ∧
          ProtoChainCloneBounded sc ∧
          SMALL_POOL_ENTRY_PHYS + amortizedProtoChainClonePhys sc ≤ pa3a ∧
          SMALL_POOL_ENTRY_SLOTS + amortizedProtoChainCloneSlots sc ≤ sa3a :=
        ⟨h3d0_104, hsc_bnd, hpa3_ch, hsa3_ch⟩
      sym_call (liftMdpAtomOk bug33MdpWin_1830 0x1830 (by decide)
        (hchain m.Block (spF + 0x3d0#64) (a.futPtr + 0x188#64) .full sc pa3a sa3a))
      mdp_bind_call rb0 hsimd18 rCh hcsCh hsimdCh
      refine reaches_apply_sub
        (reloc_protoChain m.Block .full sc (spF + 0x3d0#64)
          (spF + 0xb10#64) hb10_104)
        (by sep_frame; exact Entails.rfl) ?_
      sym_open_inv as ⟨bsSc, hbsSc_len⟩
      obtain ⟨scW, scQ1, scQ2, scQ3, scQ4, scQ5, scQ6, hsc_w⟩ :=
        split_ptsTo_104_words hbsSc_len
      have hsc_sp := hsc_w (spF + 0x3d0#64)
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hsc_sp
      sep_rw [Entails.of_eq hsc_sp]
      sym_steps; mdp_bind_upd rb0 hsimdCh r1870 hsimd1870
      exit_mdp_to ctx 0x1870#64
      sep_rw [Entails.of_eq hsc_sp.symm]
      sym_reclaim spF + 0x3d0#64, 0x550
      refine Reaches.mono_pre
        (by dsimp only [Bug33CloneSrc45, ptsToU64]; sep_frame; exact Entails.rfl)
        (bug33_stageb_clone_1870 m a (rb0 := rb0) (r := r1870) (rem := rem)
          (pa3 := pa3) (sa3 := sa3) (b4 := b4) (b5 := b5) (bobSd := bobSd)
          hpl hven hctx hrt hm hrts hspF_al hsp_lt hfut_lt hrem h4_lo h4_hi h5_lo h5_hi
          hb4_bnd' hb5_bnd' hpa3_ok hsa3_ok
          rfl rfl rfl rfl rfl hsimd1870
          fun o4 o5 r1a78 ho4_ne ho4_bnd ho5_ne ho5_bnd
            hsp1a h19_1a h20_1a h21_1a h22_1a h23_1a h24_1a h25_1a h26_1a
            h27_1a h28_1a h29_1a hd8_eq hsimd1a => ?_)
      dsimp only [Bug33CloneSrc45]
      refine reaches_apply_sub hrepack_rec
        (by dsimp only [ptsToU64, ptsToU32]; sep_frame; exact Entails.rfl) ?_
      refine reaches_apply_sub (mdp_repack_pm hsm_bnd hpad7Sm hct_248 hpad7Pm)
        (by dsimp only [ptsToU8]; sep_frame; exact Entails.rfl) ?_
      sep_rw [Entails.of_eq hmb_pair.symm]
      refine Reaches.mono_pre
        (by dsimp only [Bug33PackUninit, ptsToU64, ptsToU32]; sep_frame; exact Entails.rfl)
        (bug33_stageb_pack_1a78 m a (rb0 := rb0) (r := r1a78) (rem := rem)
          (o1 := rA1.x0) (o2 := o2) (o3 := o3) (o4 := o4) (o5 := o5)
          (scW := scW) (scQ1 := scQ1) (scQ2 := scQ2) (scQ3 := scQ3) (scQ4 := scQ4)
          (scQ5 := scQ5) (scQ6 := scQ6) (bsSc := bsSc) (sc := sc) (pm := pm) (bobSd := bobSd)
          hven hctx hspF_al hsp_lt hsc_s hrc_n hppk_n hpkp_n
          h1_lo h1_hi h2_lo h2_hi h3_lo h3_hi h4_lo h4_hi h5_lo h5_hi hver_eq
          ho1_ne ho1_bnd ho2_ne ho2_bnd ho3_ne ho3_bnd ho4_ne ho4_bnd ho5_ne ho5_bnd hsc_w
          hsp1a h19_1a h20_1a h21_1a h22_1a h23_1a h24_1a h25_1a h26_1a h27_1a h28_1a h29_1a
          hd8_eq hsimd1a fun rC hspC h19C h29C hsimdC => ?_)
      dsimp only [Bug33PackUninit]
      sym_reclaim a.futPtr + 0x250#64, 0x48
      sym_reclaim spF, 0x68
      sym_reclaim spF + 0x80#64, 0x18
      sym_reclaim spF + 0xa0#64, 0x10
      sym_reclaim spF + 0xd8#64, 0x2b8
      sym_reclaim spF + 0x3d0#64, 0x6b0
      rw [hsub24]
      sep_rw [Entails.of_eq h68_sp]; sep_rw [Entails.of_eq hb0_sp]
      sep_rw [Entails.of_eq hc8_sp]
      exact Reaches.mono_pre
        (by dsimp only [MdpArgsBlock, Bug33PostCloneStack, ptsToU8, ptsToU32, ptsToU64, spF]
            sep_perm)
        (hk (pa3 - mallocPhysCost bobSd.aliceBaseKey.length - mallocPhysCost bobSd.pqRatchetState.length)
          (sa3 - mallocSlotsCost bobSd.aliceBaseKey.length - mallocSlotsCost bobSd.pqRatchetState.length) rC
          hpaC_ge hsaC_ge hspC h19C h29C hsimdC)

/-! ## 3. Stage B Part 2: `try_decrypt_with_state` -> `save_identity` (`+0x1b70 -> +0x01e0`) -/

theorem bug33_stageb_try_decrypt_1b70 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (a : MdpFrontArgs)
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps}
    {sops : CliStoresSpqrOps} {abortPre Keep : SepProp}
    {rb0 rC : MachineRegs} {rem paC saC : Nat} {nextPtr : BitVec 64}
    {dqCt dqR dqL dqTape : Dfrac} {pm : PreKeySignalMessage}
    {innerAddrs : Option (List (BitVec 8))}
    {rName : List (BitVec 8)} {rDev : BitVec 8}
    {lName : List (BitVec 8)} {lDev : BitVec 8}
    {tape : List (BitVec 8)} {bobSd sd'' : ProtoSessionData}
    {pt : List (BitVec 8)} {post : BitVec 64 → SepProp}
    (hpl : RuntimePlacement pl) (hven : ∀ id off, pl.veneerAt id off = none)
    (hctx : ctx ⊢ Bug33DecryptPrekeyCtx pl)
    (hvt : ctx ⊢ StoresTraitVtablesLoaded pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (_hm : ctx ⊢ m.Ctx)
    (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hp : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (htry : ∀ sretPtr statePtr senderPtr receiverPtr smPtr np dqS dqR' dqSm dqTp
      sd sm smA mt st sN sD rN rD tp pa sa,
      AbiCallOk onExit (pl.atomAddr tryDecryptWithStateAtom.id) ctx
        (tryDecryptWithStateSpec m F K pops abortPre sretPtr statePtr senderPtr
          receiverPtr smPtr np dqS dqR' dqSm dqTp sd sm smA mt st sN sD rN rD tp pa sa))
    (ha : MdpFrontArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0)
    (hf_le : 3280 ≤ rb0.sp.toNat)
    (hrem : 208 + tryDecryptStackNeed m pops + pops.callStack + m.mallocStackNeed +
      m.freeStackNeed ≤ rem)
    (hsm_addrs : innerAddrs = pm.message.addresses)
    (htry_bnd : TryDecryptWithStateBounded F K pops bobSd pm.message rName lName tape)
    (htry_pred : pops.tryDecryptPred bobSd pm.message .preKey rName rDev lName lDev tape)
    (hset_allow : pops.allowSetSessionState)
    (htry_ok : evalTryDecryptWithState F K pops bobSd pm.message .preKey
      rName (rDev.zeroExtend 32) lName (lDev.zeroExtend 32) tape = .ok (pt, sd''))
    (hpaC : tryDecryptPhysCost pops pm.message.ciphertext.length +
      pops.callPhys + mallocPhysCost 32 ≤ paC)
    (hsaC : tryDecryptSlotsCost pops pm.message.ciphertext.length +
      pops.callSlots + mallocSlotsCost 32 ≤ saC)
    (hspC : rC.sp = rb0.sp - 0xcd0#64) (hx19 : rC.x19 = a.futPtr)
    (hx29 : rC.x29 = rb0.sp - 0x60#64) (hsimdC : SimdV10To15Eq rb0 rC)
    (hk : ∀ (saveFut nextPtr' : BitVec 64) (tape' : List (BitVec 8))
      paD saD (rD : MachineRegs),
      paC - tryDecryptPhysCost pops pm.message.ciphertext.length -
        pops.callPhys - mallocPhysCost 32 ≤ paD →
      saC - tryDecryptSlotsCost pops pm.message.ciphertext.length -
        pops.callSlots - mallocSlotsCost 32 ≤ saD →
      rD.sp = rb0.sp - 0xcd0#64 → rD.x0 = saveFut →
      rD.x1 = pl.atomAddr saveIdentityFutVtAtom.id →
      rD.x19 = a.futPtr → rD.x24 = a.cxPtr →
      rD.x26 = (rb0.sp - 0xcd0#64) + 0x230#64 →
      rD.x27 = a.pollSretPtr → rD.x28 = (rb0.sp - 0xcd0#64) + 0x360#64 →
      rD.x29 = rb0.sp - 0x60#64 → SimdV10To15Eq rb0 rD →
      let spF := rb0.sp - 0xcd0#64
      Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x01e0#64)
        (ctx ∗ regsOwn rD ∗ StackBelow spF rem ∗
         MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
         SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] (some sd'') ∗
         ptsToUninit (a.futPtr + 0x250#64) 0x30 ∗
         RustVecU8Own m.Block (a.futPtr + 0x280#64) .full pt ∗
         ptsToUninit (a.futPtr + 0x2a5#64) 3 ∗
         ptsToU64 (a.futPtr + 0x2a8#64) .full saveFut ∗
         ptsToU64 (a.futPtr + 0x2b0#64) .full (pl.atomAddr saveIdentityFutVtAtom.id) ∗
         ptsToUninit (a.futPtr + 0x2b8#64) 0x500 ∗
         LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.BoxedFuture32Ptr3Own
           m.Block saveFut a.identityStorePtr a.remoteAddrPtr (a.ctPtr + 0xc8#64) 0#8 ∗
         PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
         CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
         CliAddressOwn m.Block a.localAddrPtr dqL lName lDev ∗
         CoinsState pl dqTape nextPtr' tape' ∗ CliHwStorageInv pl ∗
         ptsToUninit spF 0xc60 ∗ m.Heap paD saD ∗ Keep) post) :
    let spF := rb0.sp - 0xcd0#64
    Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x1b70#64)
      (ctx ∗ regsOwn rC ∗ StackBelow spF rem ∗
       MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
       SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] (some bobSd) ∗
       ptsToUninit (a.futPtr + 0x250#64) 0x48 ∗
       ptsToUninit (a.futPtr + 0x2a5#64) 0x513 ∗
       PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
       CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
       CliAddressOwn m.Block a.localAddrPtr dqL lName lDev ∗
       CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗
       Bug33PostCloneStack m spF a pm bobSd ∗ m.Heap paC saC ∗ Keep) post := by
  dsimp only; set spF := rb0.sp - 0xcd0#64
  dsimp only [Bug33PostCloneStack]
  have hfut_lt : a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
  have hsp_lt : spF.toNat + 0xc60 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have h3d0_104 : (spF + 0x3d0#64).toNat + 104 ≤ 2 ^ 64 := by bv_omega
  have hb10_104 : (spF + 0xb10#64).toNat + 104 ≤ 2 ^ 64 := by bv_omega
  have h290_nz : spF + 0x290#64 ≠ 0#64 := by dsimp only [spF]; bv_omega
  have h290_al : (spF + 0x290#64).toNat % 8 = 0 := by dsimp only [spF]; bv_omega
  have h290_48 : (spF + 0x290#64).toNat + 48 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have ha80_nz : spF + 0xa80#64 ≠ 0#64 := by dsimp only [spF]; bv_omega
  have ha80_al : (spF + 0xa80#64).toNat % 8 = 0 := by dsimp only [spF]; bv_omega
  rcases ha with ⟨_, _, _, _, _, _, _, _, _, hct_nz, hct_al, hct_248,
    hrem_nz, hrem_al, hloc_nz, hloc_al, _⟩
  sep_rw [cliAddressOwn_to_protocolAddressOwn m.Block a.remoteAddrPtr dqR rName rDev]
  sym_open_inv as ⟨rDev32, hr32⟩
  sep_rw [cliAddressOwn_to_protocolAddressOwn m.Block a.localAddrPtr dqL lName lDev]
  sym_open_inv as ⟨lDev32, hl32⟩
  dsimp only [PreKeySignalMessageOwn]; sym_open_inv as ⟨pad7Pm, _, hpad7Pm⟩
  sym_uninit_split spF + 0xd8#64, [0x1b8, 48, 0xd0]
  have heval_eq := evalTryDecryptWithState_dev32_eq F K pops bobSd pm.message .preKey
    rName rDev32 rDev lName lDev32 lDev tape hr32 hl32
  have htry_ok' : evalTryDecryptWithState F K pops bobSd pm.message .preKey
      rName rDev32 lName lDev32 tape = .ok (pt, sd'') := by rw [heval_eq]; exact htry_ok
  have hpan_f : (evalTryDecryptWithState F K pops bobSd pm.message .preKey
      rName rDev32 lName lDev32 tape).isPanic = false := by rw [htry_ok']; rfl
  refine reaches_pers_extract (bug33_maxLog_of_ctx bug33MdpWin_1a78 0x1a78 hlog) (hk := ?_)
  refine reaches_with_bug33Mdp bug33MdpWin_1a78 0x1a78 0xf8 hven hctx (by decide) rfl
    (by sep_frame; exact Entails.rfl) fun [_] _ hven0 => ?_
  have _ := hven0 bug33MdpWin_1a78.id 0x114
  have hc8_pair := ptsToU64_pair_eq (spF + 0xc8#64) a.pollSretPtr a.remoteAddrPtr
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hc8_pair
  sep_rw [Entails.of_eq hc8_pair]
  sym_regs
  sym_steps 7
  have htrp : pops.tryDecryptPred bobSd pm.message .preKey rName
      (BitVec.truncate 8 rDev32) lName (BitVec.truncate 8 lDev32) tape := by
    simpa [hr32, hl32] using htry_pred
  have hpure_try : (spF + 0x290#64) ≠ 0#64 ∧ (spF + 0x290#64).toNat % 8 = 0 ∧
      (spF + 0x290#64).toNat + 48 ≤ 2 ^ 64 ∧
      (spF + 0xa80#64) ≠ 0#64 ∧ (spF + 0xa80#64).toNat % 8 = 0 ∧
      a.remoteAddrPtr ≠ 0#64 ∧ a.remoteAddrPtr.toNat % 8 = 0 ∧
      a.localAddrPtr ≠ 0#64 ∧ a.localAddrPtr.toNat % 8 = 0 ∧
      a.ctPtr ≠ 0#64 ∧ a.ctPtr.toNat % 8 = 0 ∧
      innerAddrs = pm.message.addresses ∧
      TryDecryptWithStateBounded F K pops bobSd pm.message rName lName tape ∧
      pops.tryDecryptPred bobSd pm.message .preKey rName
        (BitVec.truncate 8 rDev32) lName (BitVec.truncate 8 lDev32) tape ∧
      tryDecryptPhysCost pops pm.message.ciphertext.length ≤ paC ∧
      tryDecryptSlotsCost pops pm.message.ciphertext.length ≤ saC :=
    ⟨h290_nz, h290_al, h290_48, ha80_nz, ha80_al, hrem_nz, hrem_al, hloc_nz, hloc_al,
     hct_nz, hct_al, hsm_addrs, htry_bnd, htrp, by omega, by omega⟩
  have hcall_try := htry (spF + 0x290#64) (spF + 0xa80#64) a.remoteAddrPtr a.localAddrPtr
    a.ctPtr nextPtr dqR dqL dqCt dqTape bobSd pm.message innerAddrs .preKey 0#64
    rName rDev32 lName lDev32 tape paC saC
  dsimp only [tryDecryptWithStateSpec] at hcall_try
  rw [hpan_f, htry_ok'] at hcall_try
  simp only [Bool.false_eq_true, ↓reduceIte, sepConj_emp] at hcall_try
  sym_call (liftMdpAtomOk bug33MdpWin_1a78 0x1a78 (by decide) hcall_try)
  mdp_bind_call rb0 (simdV10To15Eq_upd hsimdC) rT hcsT hsimdT
  sym_open_inv as ⟨pa1, sa1, np', tp', hpa1, hsa1⟩
  refine reaches_apply_sub (mdp_repack_pm_top hct_248 hpad7Pm) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub
    (hr32 ▸ protocolAddressOwn_to_cliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev32)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub
    (hl32 ▸ protocolAddressOwn_to_cliAddressOwn m.Block a.localAddrPtr dqL lName lDev32)
    (by sep_frame; exact Entails.rfl) ?_
  dsimp only [PollReadyVecResultOwn, resultOkNeg2Word, MaxLogOffCtx]
  rw [show (spF + 0x290#64) + 8#64 = spF + 0x298#64 by bv_omega,
    show (spF + 0x290#64) + 32#64 = spF + 0x2b0#64 by bv_omega]
  sym_open_inv as ⟨tail16Ok, _, htail16Ok⟩
  sym_steps 11; sym_bind_regs r1ca0
  exit_mdp_to ctx 0x1ca0#64
  sym_uninit_split spF + 0x3d0#64, [344, 0x558]
  sep_rw [(relocAt_of_relocHead (relocHead_sessionStructure m.Block sd''))
    (spF + 0xa80#64) (spF + 0x3d0#64) (by bv_omega)]
  sym_open_inv as ⟨ssBs344, hss344⟩
  refine reaches_with_bug33Mdp bug33MdpWin_1ca0 0x1ca0 0 hven hctx (by decide) rfl
    (by sep_frame; exact Entails.rfl) fun [_] _ hven1 => ?_
  have _ := hven1 bug33MdpWin_1ca0.id 0x10; have _ := hven1 bug33MdpWin_1ca0.id 0x1c
  sym_steps 4
  have hmc_len : ssBs344.length = (BitVec.zeroExtend 64 (BitVec.truncate 32 344#64)).toNat := hss344
  have hmc_dst : (spF + 0x3d0#64).toNat +
      (BitVec.zeroExtend 64 (BitVec.truncate 32 344#64)).toNat ≤ 2 ^ 64 := by bv_omega
  have hmc_src : (spF + 0xa80#64).toNat +
      (BitVec.zeroExtend 64 (BitVec.truncate 32 344#64)).toNat ≤ 2 ^ 64 := by bv_omega
  sym_call (liftMdpSymOk bug33MdpWin_1ca0 0x1ca0 (mdp_memcpy_uninit_ok .full ssBs344 hpl hrt))
  sym_bind_regs rMc; have hcsMc := ‹CalleeSavedPreserved _ _›
  refine reaches_apply_sub
    (sepImp_mp_swap (ptsTo (spF + 0x3d0#64) .full ssBs344)
      (SessionStructureOwn m.Block (spF + 0x3d0#64) .full sd''))
    (by sep_frame; exact Entails.rfl) ?_
  sym_steps 2
  sym_call (liftMdpSymOk bug33MdpWin_1ca0 0x1ca0
    (hp.session_record_set_state_ok hset_allow (a.futPtr + 0xe0#64) (spF + 0x3d0#64)
      [] (some bobSd) sd'' pa1 sa1))
  mdp_bind_call rb0 (simdV10To15Eq_upd (simdV10To15Eq_step (simdV10To15Eq_upd hsimdT) hcsMc)) rSet hcsSet hsimdSet
  sym_steps 2; sym_bind_regs r3410
  exit_mdp_to ctx 0x3410#64
  sym_uninit_split a.futPtr + 0x250#64, [0x30, 4, 16, 4]
  sym_uninit_split a.futPtr + 0x2a5#64, [3, 8, 8, 0x500]
  sym_uninit_split spF + 0xd8#64, [0x198, 16, 4, 12]
  sep_rw [reloc_vecU8 m.Block .full pt (spF + 0x298#64) (a.futPtr + 0x280#64) (by bv_omega)]
  sym_open_inv as ⟨vecBs24, hvec24⟩
  sep_rw [split_vec24_4_16_4 (spF + 0x298#64) hvec24]
  dsimp only [MdpArgsBlock]
  have hid_pair := ptsToU64_pair_eq (a.futPtr + 0x98#64) a.identityStorePtr
    (pl.atomAddr LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.identityStoreVtAtom.id)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hid_pair ⊢
  sep_rw [Entails.of_eq hid_pair]
  refine reaches_pers_extract (vt_slot_save_id_of_vt hvt) (hk := ?_)
  refine reaches_with_bug33Mdp bug33MdpWin_3410 0x3410 0 hven hctx (by decide) rfl
    (by sep_frame; exact Entails.rfl) fun [_] _ _ => ?_
  sym_steps 22; sym_step; sym_bind_regs rCallS
  have hv := (split_vec24_4_16_4 (a.futPtr + 0x280#64) hvec24).symm
  dsimp only [ptsToU32, ptsToU128] at hv; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hv
  sep_rw [Entails.of_eq hv]
  refine reaches_apply_sub
    (sepImp_mp_swap (ptsTo (a.futPtr + 0x280#64) .full vecBs24)
      (RustVecU8Own m.Block (a.futPtr + 0x280#64) .full pt))
    (by sep_frame; exact Entails.rfl) ?_
  have hsimdCS : SimdV10To15Eq rb0 rCallS := simdV10To15Eq_upd (simdV10To15Eq_upd hsimdSet)
  refine reaches_mdp_blr rCallS rem
    (hs.save_identity_ok a.identityStorePtr a.remoteAddrPtr (a.ctPtr + 0xc8#64) pa1 sa1)
    hspF_al (by dsimp [saveIdentitySpec, boxed32Ptr3TraitSpec]; omega)
    (by dsimp only [saveIdentitySpec, boxed32Ptr3TraitSpec]
        rw [pure_eq_emp ⟨rfl, rfl, rfl, by omega, by omega⟩, emp_sepConj]
        sep_frame; exact Entails.rfl) fun rS1 hcsS1 => ?_
  dsimp only [saveIdentitySpec, boxed32Ptr3TraitSpec]; sym_open_inv as ⟨hvt_s1⟩
  have hsimdS1 : SimdV10To15Eq rb0 rS1 := simdV10To15Eq_step hsimdCS hcsS1
  sym_regs
  sym_steps 4; sym_bind_regs r01e0
  exit_mdp_to ctx 0x01e0#64
  sep_rw [Entails.of_eq hid_pair.symm]; sep_rw [Entails.of_eq hc8_pair.symm]
  sym_reclaim spF, 0xc60
  exact Reaches.mono_pre (by dsimp only [MdpArgsBlock, ptsToU64, spF]; sep_cancel)
    (hk rS1.x0 np' tp' (pa1 - mallocPhysCost 32) (sa1 - mallocSlotsCost 32) r01e0
      (by omega) (by omega) rfl rfl rfl rfl rfl rfl rfl rfl rfl (simdV10To15Eq_upd hsimdS1))

/-! ## 4. Stage B Part 3: Commit (`save_id` / `mark_kpk` / `store_sess`) & Return (`+0x01e0 -> rb0.x30`) -/

/-- `7`-instruction non-empty-capacity `prev` dealloc tail (`+0x0420..+0x043c`)
in `Bug33`'s `message_decrypt_prekey<Coins>` closure. -/
def bug33MdpWin_0420 : CodeAtom :=
  { id := { unit := "__bug33_mdp", idx := 0x420 }, align := 4,
    bytes := [
      0x8b080508#32, 0xaa1503e0#32, 0x52800102#32, 0xd37df101#32,
      0x94000000#32, 0x92800037#32, 0x14000c3b#32
    ].flatMap leBytes32,
    relocs := [
      { offset := 0x10, kind := .call26,
        target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false,
        addend := 0 }
    ] }

private theorem bug33_exit_at_3524 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (a : MdpFrontArgs)
    {rb0 rb : MachineRegs} {rem : Nat} {tail40 : List (BitVec 8)}
    {pt : List (BitVec 8)} {Frame Out : SepProp}
    (hven : ∀ id off, pl.veneerAt id off = none)
    (hctx : ctx ⊢ Bug33DecryptPrekeyCtx pl) (ha : MdpFrontArgsValid a)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3280 ≤ rb0.sp.toNat)
    (ht40 : tail40.length = 40)
    (hsp : rb.sp = rb0.sp - 0xcd0#64) (hx19 : rb.x19 = a.futPtr)
    (hx23 : rb.x23 = -2#64) (hx26 : rb.x26 = (rb0.sp - 0xcd0#64) + 0x230#64)
    (hx27 : rb.x27 = a.pollSretPtr)
    (hw22 : rb.x22.truncate 32 = word32OfBytesLE tail40 0)
    (hsimd : SimdV10To15Eq rb0 rb)
    (hwand : (PollReadyVecResultOwn m.Block a.pollSretPtr (some pt) ∗
      ptsToUninit a.futPtr 0x2a4 ∗ ptsToU8 (a.futPtr + 0x2a4#64) .full 1#8 ∗
      ptsToUninit (a.futPtr + 0x2a5#64) 0x513 ∗ Frame) ⊢ Out) :
    let spF := rb0.sp - 0xcd0#64
    Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x3524#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit a.pollSretPtr 48 ∗
       ptsToUninit a.futPtr 0x2a4 ∗ ptsToUninit (a.futPtr + 0x2a4#64) 1 ∗
       ptsToUninit (a.futPtr + 0x2a5#64) 0x513 ∗
       ptsToUninit spF 0x360 ∗
       ptsTo (spF + 0x360#64) .full
         (leBytes128 (word128OfBytesLE (tail40.drop 4) 0) ++
          leBytes128 (word128OfBytesLE (tail40.drop 20) 0)) ∗
       ptsToU32 (spF + 0x380#64) .full (word32OfBytesLE (tail40.drop 36) 0) ∗
       ptsToUninit (spF + 0x384#64) 0x8dc ∗
       MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗
       ((ptsToU64 a.pollSretPtr .full (-2#64) ∗
         ptsTo (a.pollSretPtr + 8#64) .full tail40) -∗
         PollReadyVecResultOwn m.Block a.pollSretPtr (some pt)) ∗ Frame)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗
        StackBelow rb0.sp (rem + 3280) ∗ Out) := by
  dsimp only; set spF := rb0.sp - 0xcd0#64
  have _ := ha.2.1; have _ := ha.2.2.1; have _ := ha.2.2.2.2.2.1
  have hsp_lt : spF.toNat + 0xc60 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have _ : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  sym_uninit_split a.pollSretPtr, [8, 4, 16, 16, 4]
  refine reaches_with_bug33Mdp bug33MdpWin_3524 0x3524 0 hven hctx (by decide) rfl
    (by sep_frame; exact Entails.rfl) fun [_] _ _ => ?_
  dsimp only [MdpSavedRegs]
  rw [show rb0.sp - 0x70#64 = spF + 0xc60#64 by dsimp only [spF]; bv_omega]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_regs
  sym_steps to 0x44
  have hsret_pack := (split_tail40_4_16_16_4 (a.pollSretPtr + 8#64) ht40).symm
  dsimp only [ptsToU32, ptsToU128] at hsret_pack
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hsret_pack
  rw [← hw22] at hsret_pack
  sep_rw [Entails.of_eq hsret_pack]
  refine reaches_apply_sub
    (sepImp_mp_swap (ptsToU64 a.pollSretPtr .full (-2#64) ∗ ptsTo (a.pollSretPtr + 8#64) .full tail40)
      (PollReadyVecResultOwn m.Block a.pollSretPtr (some pt)))
    (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub hwand
    (by dsimp only [ptsToU8]
        rw [show BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)) = 1#8 from rfl]
        sep_frame; exact Entails.rfl) ?_
  sym_reclaim spF, 3280
  have hfree := stackBelow_free_uninit (sp := rb0.sp) (rem := rem) (frame := 3280) hf_le
  have hsp_free : (StackBelow spF rem ∗ ptsToUninit spF 3280) ⊢
      StackBelow rb0.sp (rem + 3280) := by
    dsimp only [spF]; rw [show (3280#64 : BitVec 64) = 0xcd0#64 from rfl] at hfree
    exact Entails.of_eq hfree
  refine reaches_apply_sub hsp_free (by sep_frame; exact Entails.rfl) ?_
  sym_steps 1; sym_bind_regs rbFin
  have hcs : CalleeSavedPreserved rb0 rbFin := by
    rcases hsimd with ⟨h10, h11, h12, h13, h14, h15⟩
    exact {
      x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
      x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl,
      x27_eq := rfl, x28_eq := rfl, x29_eq := rfl,
      sp_eq := by dsimp [rbFin, spF]; bv_omega,
      d8_eq := by dsimp [rbFin]; simp, d9_eq := by dsimp [rbFin]; simp,
      d10_eq := h10, d11_eq := h11, d12_eq := h12, d13_eq := h13,
      d14_eq := h14, d15_eq := h15 }
  have hpc_eq : rbFin.x30 = rb0.x30 := rfl
  refine Reaches.mono_pre ?_ (Reaches.refl onExit rb0.x30 _)
  refine Entails.trans ?_ (sepExists_intro _ rbFin)
  exact pure_sepConj_intro_left hcs (by sep_cancel)

private def bug33FutLocalOff : MdpCommitFutSite → Nat
  | .saveId => 0x0
  | .markKpk => 0x7c
  | .storeSess => 0x110

private def bug33FutDstOff : MdpCommitFutSite → BitVec 64
  | .saveId => 0x2d0#64
  | .markKpk => 0x300#64
  | .storeSess => 0x330#64

private theorem bug33_fut_drop_ok (site : MdpCommitFutSite)
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (a : MdpFrontArgs)
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps}
    {sops : CliStoresSpqrOps} {abortPre Keep : SepProp}
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    {rb0 r : MachineRegs} {spF futPtr : BitVec 64}
    {rem pa sa : Nat} {tail40 : List (BitVec 8)} {post : BitVec 64 → SepProp}
    (hpl : RuntimePlacement pl) (hven : ∀ id off, pl.veneerAt id off = none)
    (hctx : ctx ⊢ Bug33DecryptPrekeyCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hfut_lt : a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64)
    (hsp_lt : spF.toNat + 0xc60 ≤ 2 ^ 64) (hspF_al : spF.toNat % 16 = 0)
    (hrem : 32 + m.freeStackNeed ≤ rem) (ht40 : tail40.length = 40)
    (hsp : r.sp = spF) (hx19 : r.x19 = a.futPtr) (hx23 : r.x23 = -2#64)
    (hx24 : r.x24 = a.cxPtr) (hx26 : r.x26 = spF + 0x230#64)
    (hx27 : r.x27 = a.pollSretPtr) (hx28 : r.x28 = spF + 0x360#64)
    (hx29 : r.x29 = rb0.sp - 0x60#64) (hsimd : SimdV10To15Eq rb0 r)
    (hk : ∀ rOut : MachineRegs,
      rOut.sp = spF → rOut.x19 = a.futPtr → rOut.x23 = -2#64 →
      rOut.x24 = a.cxPtr → rOut.x26 = spF + 0x230#64 →
      rOut.x27 = a.pollSretPtr → rOut.x28 = spF + 0x360#64 →
      rOut.x29 = rb0.sp - 0x60#64 → SimdV10To15Eq rb0 rOut →
      Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id +
          BitVec.ofNat 64 (0x218 + bug33FutLocalOff site + 0x4c))
        (ctx ∗ regsOwn rOut ∗ StackBelow spF rem ∗
         ptsToUninit (a.futPtr + 0x2a8#64) 8 ∗
         ptsToUninit (a.futPtr + 0x2b0#64) 8 ∗
         ptsToUninit (spF + bug33FutDstOff site) 36 ∗
         ptsToUninit (spF + 0x3d0#64) 48 ∗ m.Heap pa sa ∗ Keep) post) :
    Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id +
        BitVec.ofNat 64 (0x218 + bug33FutLocalOff site))
      (ctx ∗ regsOwn r ∗ StackBelow spF rem ∗
       ptsToU64 (a.futPtr + 0x2a8#64) .full futPtr ∗
       ptsToU64 (a.futPtr + 0x2b0#64) .full (pl.atomAddr site.vtAtom.id) ∗
       BoxedFutRawOwn m.Block futPtr 32 ∗
       ptsToUninit (spF + bug33FutDstOff site) 36 ∗
       ptsToU64 (spF + 0x3d0#64) .full (-2#64) ∗
       ptsTo (spF + 0x3d8#64) .full tail40 ∗ m.Heap pa sa ∗ Keep) post := by
  have _ := hfut_lt; have _ := hsp_lt; have _ := hspF_al
  have hfree_rem : m.freeStackNeed ≤ rem := by omega
  dsimp only [BoxedFutRawOwn]; sym_open_inv as ⟨hfp_ne, hfp_al, hfp_bnd⟩
  have hsp40 := split_tail40_4_16_16_4 (spF + 0x3d8#64) ht40
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hsp40
  sep_rw [hsp40]
  refine reaches_with_fut_vt (site.vtLoaded hs) (hk := ?_); dsimp only
  sym_uninit_split spF + bug33FutDstOff site, [32, 4]
  sym_regs
  cases site with
  | saveId =>
    dsimp only [bug33FutLocalOff, bug33FutDstOff, MdpCommitFutSite.vtAtom] at *
    mdp_fut_drop_arm reaches_with_bug33Mdp bug33MdpWin_0218 0x218 0x0 0x40 0x2c
      0x30#64 0x264#64 0x2a8#64 0x2b0#64 0x2d0#64 0x3d0#64
  | markKpk =>
    dsimp only [bug33FutLocalOff, bug33FutDstOff, MdpCommitFutSite.vtAtom] at *
    mdp_fut_drop_arm reaches_with_bug33Mdp bug33MdpWin_0218 0x218 0x7c 0xbc 0xa8
      0xac#64 0x2e0#64 0x2a8#64 0x2b0#64 0x300#64 0x3d0#64
  | storeSess =>
    dsimp only [bug33FutLocalOff, bug33FutDstOff, MdpCommitFutSite.vtAtom] at *
    mdp_fut_drop_arm reaches_with_bug33Mdp bug33MdpWin_0218 0x218 0x110 0x150 0x13c
      0x140#64 0x374#64 0x2a8#64 0x2b0#64 0x330#64 0x3d0#64

theorem bug33_stageb_commit_01e0 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (a : MdpFrontArgs)
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps}
    {sops : CliStoresSpqrOps} {abortPre Keep : SepProp}
    {rb0 rD : MachineRegs} {rem paD saD : Nat} {saveFut : BitVec 64}
    {dqCt dqR dqFs : Dfrac} {entries : FsPath → Option FsEntry}
    {pm : PreKeySignalMessage} {kp : KyberPayload}
    {innerAddrs : Option (List (BitVec 8))}
    {rName : List (BitVec 8)} {rDev : BitVec 8}
    {chIdPeers chKpkOt chKpkLr chSess : DirChanges}
    {chOt' chLr' : DirChanges} {serBs : List (BitVec 8)}
    {sd'' : ProtoSessionData} {pt : List (BitVec 8)}
    {Out : SepProp}
    (hpl : RuntimePlacement pl) (hven : ∀ id off, pl.veneerAt id off = none)
    (hctx : ctx ⊢ Bug33DecryptPrekeyCtx pl)
    (h420 : ctx ⊢ CodeAtomLoaded bug33MdpWin_0420
      (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id bug33MdpWin_0420.id 0x420))
    (hvt : ctx ⊢ StoresTraitVtablesLoaded pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (ha : MdpFrontArgsValid a) (hid_80 : a.identityStorePtr.toNat + 80 ≤ 2 ^ 64)
    (hkpk_80 : a.kyberPreKeyStorePtr.toNat + 80 ≤ 2 ^ 64)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3280 ≤ rb0.sp.toNat)
    (hrem : 208 + m.mallocStackNeed + m.freeStackNeed + sops.pollStack ≤ rem)
    (hrn_len : rName.length ≤ 8180)
    (hch_peers : chIdPeers.length ≤ 64) (hch_ot : chKpkOt.length ≤ 64)
    (hch_lr : chKpkLr.length ≤ 64) (hch_sess : chSess.length ≤ 64)
    (hv_peers : DirValidRead entries identitiesDirBytes chIdPeers rName)
    (hpeer_some : ∃ peerOpt, evalPeerIdentity entries chIdPeers rName = some peerOpt)
    (hv_ot : DirValidRead entries oneTimeKyberDirBytes chKpkOt
      (decimalBytes kp.preKeyId.toNat))
    (hv_lr : DirValidRead entries lastResortKyberDirBytes chKpkLr
      (decimalBytes kp.preKeyId.toNat ++ baseKeysSuffixBytes))
    (hmk_ok : evalMarkKyberUsed entries chKpkOt chKpkLr kp.preKeyId pm.signedPreKeyId
      pm.baseKey = (true, chOt', chLr'))
    (hser_bnd : sops.sessSerBounded [] (some sd''))
    (hser_ok : sops.sessEnc [] (some sd'') = some serBs)
    (hpaD : 2 * mallocPhysCost 32 + sops.pollPhys + sops.keyPollPhys +
      sops.sessPollPhys ≤ paD)
    (hsaD : 2 * mallocSlotsCost 32 + sops.pollSlots + sops.keyPollSlots +
      sops.sessPollSlots ≤ saD)
    (hspD : rD.sp = rb0.sp - 0xcd0#64) (hx0 : rD.x0 = saveFut)
    (hx1 : rD.x1 = pl.atomAddr saveIdentityFutVtAtom.id)
    (hx19 : rD.x19 = a.futPtr) (hx24 : rD.x24 = a.cxPtr)
    (hx26 : rD.x26 = (rb0.sp - 0xcd0#64) + 0x230#64)
    (hx27 : rD.x27 = a.pollSretPtr)
    (hx28 : rD.x28 = (rb0.sp - 0xcd0#64) + 0x360#64)
    (hx29 : rD.x29 = rb0.sp - 0x60#64) (hsimdD : SimdV10To15Eq rb0 rD)
    (hwand : ∀ paE saE,
      paD - 2 * mallocPhysCost 32 - sops.pollPhys - sops.keyPollPhys -
        sops.sessPollPhys ≤ paE →
      saD - 2 * mallocSlotsCost 32 - sops.pollSlots - sops.keyPollSlots -
        sops.sessPollSlots ≤ saE →
      (PollReadyVecResultOwn m.Block a.pollSretPtr (some pt) ∗
       ptsToUninit a.futPtr 0x2a4 ∗ ptsToU8 (a.futPtr + 0x2a4#64) .full 1#8 ∗
       ptsToUninit (a.futPtr + 0x2a5#64) 0x513 ∗
       MdpCommitDirs m a dqCt dqR dqFs entries pm innerAddrs rName rDev
         (dirUpsert chIdPeers rName pm.identityKey.publicKey.serialize) chOt' chLr'
         (dirUpsert chSess (addressTextBytes rName rDev) serBs) ∗
       m.Heap paE saE ∗ Keep) ⊢ Out) :
    let spF := rb0.sp - 0xcd0#64
    Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x01e0#64)
      (ctx ∗ regsOwn rD ∗ StackBelow spF rem ∗ ptsToUninit a.pollSretPtr 48 ∗
       ptsToUninit a.futPtr 0x70 ∗ MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
       SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] (some sd'') ∗
       ptsToUninit (a.futPtr + 0x250#64) 0x30 ∗
       RustVecU8Own m.Block (a.futPtr + 0x280#64) .full pt ∗
       ptsToU64 (a.futPtr + 0x298#64) .full
         (1#64 ||| (kp.preKeyId.zeroExtend 64 <<< 32)) ∗
       ptsToU32 (a.futPtr + 0x2a0#64) .full pm.signedPreKeyId ∗
       ptsToUninit (a.futPtr + 0x2a4#64) 1 ∗ ptsToUninit (a.futPtr + 0x2a5#64) 3 ∗
       ptsToU64 (a.futPtr + 0x2a8#64) .full saveFut ∗
       ptsToU64 (a.futPtr + 0x2b0#64) .full (pl.atomAddr saveIdentityFutVtAtom.id) ∗
       ptsToUninit (a.futPtr + 0x2b8#64) 0x500 ∗
       LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.BoxedFuture32Ptr3Own
         m.Block saveFut a.identityStorePtr a.remoteAddrPtr (a.ctPtr + 0xc8#64) 0#8 ∗
       MdpCommitDirs m a dqCt dqR dqFs entries pm innerAddrs rName rDev
         chIdPeers chKpkOt chKpkLr chSess ∗
       ptsToUninit spF 0xc60 ∗
       MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗ m.Heap paD saD ∗ Keep)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗
        StackBelow rb0.sp (rem + 3280) ∗ Out) := by
  dsimp only [MdpCommitDirs]; set spF := rb0.sp - 0xcd0#64
  have _ := ha.2.1; have hsret_48 : a.pollSretPtr.toNat + 48 ≤ 2 ^ 64 := ha.2.2.1
  have _ := ha.2.2.2.2.1; have hfut_lt : a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
  have hsp_lt : spF.toNat + 0xc60 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have h3d0_104 : (spF + 0x3d0#64).toNat + 104 ≤ 2 ^ 64 := by bv_omega
  have hb10_104 : (spF + 0xb10#64).toNat + 104 ≤ 2 ^ 64 := by bv_omega
  have h3d0_al : (spF + 0x3d0#64).toNat % 8 = 0 := by dsimp only [spF]; bv_omega
  have h3d0_48 : (spF + 0x3d0#64).toNat + 48 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hf8_al : (a.futPtr + 0xf8#64).toNat % 8 = 0 := by bv_omega
  have hf8_nz : a.futPtr + 0xf8#64 ≠ 0#64 := by bv_omega
  sym_uninit_split spF, [0x2d0, 36, 12, 36, 12, 36, 12, 16, 4, 12, 4, 0x4c, 48, 0x860]
  dsimp only [CliAddressOwn]; sym_open_inv as ⟨pad7R, hrem32, hl7R⟩
  dsimp only [PreKeySignalMessageOwn]; sym_open_inv as ⟨pad7Pm, hct248, hpad7Pm⟩
  refine reaches_apply_sub (mdp_cliAddr_ref_in hrem32) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_with_fut_vt hs.vt_save_identity (hk := ?_); dsimp only
  refine reaches_with_bug33Mdp bug33MdpWin_01e0 0x1e0 0 hven hctx (by decide) rfl
    (by sep_frame; exact Entails.rfl) fun [_] _ _ => ?_
  sym_regs
  sym_steps 3; sym_step; sym_bind_regs rPollS
  have hsimdPS : SimdV10To15Eq rb0 rPollS := simdV10To15Eq_upd hsimdD
  refine reaches_mdp_blr rPollS rem
    (hs.poll_save_identity_ok (spF + 0x3d0#64) saveFut a.identityStorePtr
        a.remoteAddrPtr (a.ctPtr + 0xc8#64) dqR dqCt dqFs entries chIdPeers
        rName rDev pm.identityKey paD saD)
    hspF_al (by dsimp [saveIdentityPollSpec]; omega)
    (by dsimp only [saveIdentityPollSpec]
        rw [pure_eq_emp ⟨rfl, rfl, h3d0_al, h3d0_48, hid_80, hrn_len, hch_peers,
          hv_peers, by omega, by omega⟩, emp_sepConj]
        sep_frame; exact Entails.rfl) fun rS2 hcsS2 => ?_
  dsimp only [saveIdentityPollSpec, CliAddressRef]
  sym_open_inv as ⟨pa1, sa1, hpa1, hsa1, _⟩
  rcases hpeer_some with ⟨peerOpt, hpeer_eq⟩
  rw [hpeer_eq]; dsimp only [PollReadyBoolResultOwn]
  sym_open_inv as ⟨tail39, _, hl39⟩
  let replaced := match peerOpt with | some known => known != pm.identityKey | none => false
  let bs40S : List (BitVec 8) := (if replaced then 1#8 else 0#8) :: tail39
  have hbs40S : bs40S.length = 40 := by simp [bs40S, hl39]
  have hjoin40S := mdp_join_u8_tail39 (spF + 0x3d0#64) (if replaced then 1#8 else 0#8) hl39
  simp only [replaced] at hjoin40S
  rw [show (spF + 0x3d0#64) + 8#64 = spF + 0x3d8#64 by bv_omega] at hjoin40S
  sep_rw [hjoin40S]
  refine reaches_bupd_sub
    (boxedFut32Ptr3_to_raw m.Block saveFut a.identityStorePtr a.remoteAddrPtr
      (a.ctPtr + 0xc8#64) 1#8) (by sep_frame; exact Entails.rfl) ?_
  have hsimdS2 : SimdV10To15Eq rb0 rS2 := simdV10To15Eq_step hsimdPS hcsS2
  sym_regs
  dsimp only [resultOkNeg2Word]; sym_steps 3; sym_bind_regs r0218
  exit_mdp_to ctx 0x0218#64
  refine Reaches.mono_pre
    (by dsimp only [bug33FutDstOff, MdpCommitFutSite.vtAtom]; sep_frame; exact Entails.rfl)
    (bug33_fut_drop_ok .saveId m a hs (r := r0218) (rem := rem) hpl hven hctx hrt hm hfut_lt hsp_lt hspF_al
      (by omega) hbs40S rfl rfl rfl rfl rfl rfl rfl rfl (simdV10To15Eq_upd hsimdS2)
      (fun r0264 f_sp f_19 _ f_24 f_26 f_27 f_28 f_29 f_simd => ?_))
  dsimp only [bug33FutLocalOff, bug33FutDstOff] at *
  have hpko_sp := ptsTo_pair32_eq_u64 (a.futPtr + 0x298#64) 1#32 kp.preKeyId
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpko_sp
  sep_rw [Entails.of_eq hpko_sp]
  dsimp only [MdpArgsBlock]
  have hkpk_pair := ptsToU64_pair_eq (a.futPtr + 0xc8#64) a.kyberPreKeyStorePtr
    (pl.atomAddr LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.kyberPreKeyStoreVtAtom.id)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hkpk_pair ⊢
  sep_rw [Entails.of_eq hkpk_pair]
  refine reaches_pers_extract (vt_slot_mark_kpk_of_vt hvt) (hk := ?_)
  refine reaches_with_bug33Mdp bug33MdpWin_0218 0x218 0x4c hven hctx (by decide) rfl
    (by sep_frame; exact Entails.rfl) fun [_] _ _ => ?_
  sym_regs
  sym_steps 8; sym_step; sym_bind_regs rCallK
  have hsimdCK : SimdV10To15Eq rb0 rCallK := simdV10To15Eq_upd f_simd
  refine reaches_mdp_blr rCallK rem
    (hs.mark_kpk_ok a.kyberPreKeyStorePtr (a.ctPtr + 0xa8#64)
        kp.preKeyId pm.signedPreKeyId pa1 sa1)
    hspF_al (by dsimp [markKyberPreKeyUsedSpec]; omega)
    (by dsimp only [markKyberPreKeyUsedSpec]
        rw [pure_eq_emp ⟨rfl, by dsimp only [rCallK]; simp,
          by dsimp only [rCallK]; simp, rfl, by omega, by omega⟩, emp_sepConj]
        sep_frame; exact Entails.rfl) fun rK1 hcsK1 => ?_
  dsimp only [markKyberPreKeyUsedSpec]; sym_open_inv as ⟨hvt_k1⟩
  have hsimdK1 : SimdV10To15Eq rb0 rK1 := simdV10To15Eq_step hsimdCK hcsK1
  sym_regs
  sym_steps 3; sym_bind_regs r007c
  exit_mdp_to ctx 0x007c#64
  sep_rw [Entails.of_eq hkpk_pair.symm]
  refine reaches_with_fut_vt hs.vt_mark_kpk (hk := ?_); dsimp only
  refine reaches_with_bug33Mdp bug33MdpWin_007c 0x7c 0 hven hctx (by decide) rfl
    (by sep_frame; exact Entails.rfl) fun [_] _ _ => ?_
  sym_steps 3; sym_step; sym_bind_regs rPollK
  have hsimdPK : SimdV10To15Eq rb0 rPollK := simdV10To15Eq_upd (simdV10To15Eq_upd hsimdK1)
  refine reaches_mdp_blr rPollK rem
    (hs.poll_mark_kpk_ok (spF + 0x3d0#64) rK1.x0 a.kyberPreKeyStorePtr
        (a.ctPtr + 0xa8#64) kp.preKeyId pm.signedPreKeyId dqCt dqFs entries
        chKpkOt chKpkLr pm.baseKey (pa1 - mallocPhysCost 32) (sa1 - mallocSlotsCost 32))
    hspF_al (by dsimp [markKyberPreKeyUsedPollSpec]; omega)
    (by dsimp only [markKyberPreKeyUsedPollSpec]
        rw [pure_eq_emp ⟨rfl, rfl, h3d0_al, h3d0_48, hkpk_80, hch_ot, hch_lr,
          hv_ot, hv_lr, by omega, by omega⟩, emp_sepConj]
        sep_frame; exact Entails.rfl) fun rK2 hcsK2 => ?_
  dsimp only [markKyberPreKeyUsedPollSpec]; rw [hmk_ok]; dsimp only
  dsimp only [PollReadyUnitResultOwn, resultOkNeg2Word]; simp only [↓reduceIte]
  sym_open_inv as ⟨pa2, sa2, hpa2, hsa2, tail40K, _, ht40K⟩
  rw [show (spF + 0x3d0#64) + 8#64 = spF + 0x3d8#64 by bv_omega]
  refine reaches_apply_sub (mdp_repack_pm_top hct248 hpad7Pm) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_bupd_sub
    (boxedFut32MarkKyber_to_raw m.Block rK1.x0 a.kyberPreKeyStorePtr
      (a.ctPtr + 0xa8#64) kp.preKeyId pm.signedPreKeyId 1#8)
    (by sep_frame; exact Entails.rfl) ?_
  have hsimdK2 : SimdV10To15Eq rb0 rK2 := simdV10To15Eq_step hsimdPK hcsK2
  sym_regs
  sym_steps 3; sym_bind_regs r0294
  exit_mdp_to ctx 0x0294#64
  refine Reaches.mono_pre
    (by dsimp only [bug33FutDstOff, MdpCommitFutSite.vtAtom]; sep_frame; exact Entails.rfl)
    (bug33_fut_drop_ok .markKpk m a hs (r := r0294) (rem := rem) hpl hven hctx hrt hm hfut_lt hsp_lt hspF_al
      (by omega) ht40K rfl rfl rfl rfl rfl rfl rfl rfl (simdV10To15Eq_upd hsimdK2)
      (fun r02e0 k_sp k_19 _ k_24 k_26 k_27 k_28 k_29 k_simd => ?_))
  dsimp only [bug33FutLocalOff, bug33FutDstOff] at *
  have hsess_pair := ptsToU64_pair_eq (a.futPtr + 0x88#64) a.sessionStorePtr
    (pl.atomAddr LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.sessionStoreVtAtom.id)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hsess_pair ⊢
  sep_rw [Entails.of_eq hsess_pair]
  refine reaches_pers_extract (vt_slot_store_session_of_vt hvt) (hk := ?_)
  refine reaches_with_fut_vt hs.vt_store_session (hk := ?_); dsimp only
  refine reaches_with_bug33Mdp bug33MdpWin_0218 0x218 0xc8 hven hctx (by decide) rfl
    (by sep_frame; exact Entails.rfl) fun [_] _ _ => ?_
  sym_regs
  sym_steps 4; sym_step; sym_bind_regs rCallT
  have hsimdCT : SimdV10To15Eq rb0 rCallT := simdV10To15Eq_upd k_simd
  refine reaches_mdp_blr rCallT rem
    (hs.store_session_ok a.sessionStorePtr a.remoteAddrPtr (a.futPtr + 0xe0#64) pa2 sa2)
    hspF_al (by dsimp [storeSessionSpec, boxed32Ptr3TraitSpec]; omega)
    (by dsimp only [storeSessionSpec, boxed32Ptr3TraitSpec]
        rw [pure_eq_emp ⟨rfl, rfl, rfl, by omega, by omega⟩, emp_sepConj]
        sep_frame; exact Entails.rfl) fun rT1 hcsT1 => ?_
  dsimp only [storeSessionSpec, boxed32Ptr3TraitSpec]; sym_open_inv as ⟨hvt_t1⟩
  have hsimdT1 : SimdV10To15Eq rb0 rT1 := simdV10To15Eq_step hsimdCT hcsT1
  sym_regs
  sym_steps 5; sym_step; sym_bind_regs rPollT
  have hsimdPT : SimdV10To15Eq rb0 rPollT := simdV10To15Eq_upd hsimdT1
  refine reaches_apply_sub (mdp_cliAddr_ref_in hrem32) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_mdp_blr rPollT rem
    (hs.poll_store_session_ok (spF + 0x3d0#64) rT1.x0 a.sessionStorePtr
        a.remoteAddrPtr (a.futPtr + 0xe0#64) dqR .full chSess rName rDev [] (some sd'')
        (pa2 - mallocPhysCost 32) (sa2 - mallocSlotsCost 32))
    hspF_al (by dsimp [storeSessionPollSpec]; omega)
    (by dsimp only [storeSessionPollSpec]
        rw [pure_eq_emp ⟨rfl, rfl, h3d0_al, h3d0_48, hrn_len, hch_sess, hser_bnd,
          by omega, by omega⟩, emp_sepConj]
        sep_frame; exact Entails.rfl) fun rT2 hcsT2 => ?_
  dsimp only [storeSessionPollSpec, CliAddressRef]; rw [hser_ok]; dsimp only
  dsimp only [PollReadyUnitResultOwn, resultOkNeg2Word]; simp only [↓reduceIte]
  sym_open_inv as ⟨pa3, sa3, hpa3, hsa3, tail40T, _, ht40T⟩
  rw [show (spF + 0x3d0#64) + 8#64 = spF + 0x3d8#64 by bv_omega]
  refine reaches_apply_sub (mdp_repack_cliAddr hrem32 hl7R) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_bupd_sub
    (boxedFut32Ptr3_to_raw m.Block rT1.x0 a.sessionStorePtr a.remoteAddrPtr
      (a.futPtr + 0xe0#64) 1#8) (by sep_frame; exact Entails.rfl) ?_
  have hsimdT2 : SimdV10To15Eq rb0 rT2 := simdV10To15Eq_step hsimdPT hcsT2
  sym_regs
  sym_steps 3; sym_bind_regs r0328
  exit_mdp_to ctx 0x0328#64
  sep_rw [Entails.of_eq hsess_pair.symm]
  refine Reaches.mono_pre
    (by dsimp only [bug33FutDstOff, MdpCommitFutSite.vtAtom]; sep_frame; exact Entails.rfl)
    (bug33_fut_drop_ok .storeSess m a hs (r := r0328) (rem := rem) hpl hven hctx hrt hm hfut_lt hsp_lt hspF_al
      (by omega) ht40T rfl rfl rfl rfl rfl rfl rfl rfl (simdV10To15Eq_upd hsimdT2)
      (fun r0374 t_sp t_19 _ t_24 t_26 t_27 t_28 t_29 t_simd => ?_))
  dsimp only [bug33FutLocalOff, bug33FutDstOff] at *
  sep_rw [reloc_vecU8 m.Block .full pt (a.futPtr + 0x280#64) (a.pollSretPtr + 8#64) (by bv_omega)]
  sym_open_inv as ⟨vecBs24, hvec24⟩
  sep_rw [split_vec24_4_16_4 (a.futPtr + 0x280#64) hvec24]
  dsimp only [SessionRecordRawOwn, OptSessionStructureOwn]
  rw [show (a.futPtr + 0xe0#64) + 0x18#64 = a.futPtr + 0xf8#64 by bv_omega]
  sym_open_inv as ⟨_⟩
  sep_rw [sessionStructure_peek_cap (block := m.Block) (a.futPtr + 0xf8#64) sd'']
  sym_open_inv as ⟨ssCap, ssRest, hss63⟩
  dsimp only [RustVecVecU8Own]
  sym_open_inv as ⟨prevCap, prevPtr, hprev_h, _, hprevCap63, hprev24_63,
    hprev_ne, hprev_al, hprev_bnd⟩
  have hprev_pair := ptsToU64_pair_eq (a.futPtr + 0xe8#64) prevPtr 0#64
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hprev_pair ⊢
  sep_rw [Entails.of_eq hprev_pair]
  refine reaches_with_bug33Mdp bug33MdpWin_0218 0x218 0x15c hven hctx (by decide) rfl
    (by sep_frame; exact Entails.rfl) fun [_] _ hven4 => ?_
  have _ := hven4 bug33MdpWin_0218.id 0x184
  sym_regs
  sym_steps 9; sym_branch hcmn_ss
  · exact False.elim (Bool.eq_false_iff.mp (ofNat64_add_one_ne_zero hss63) hcmn_ss)
  · refine reaches_apply_sub
      (sepImp_mp_swap (ptsToU64 (a.futPtr + 0xf8#64) .full (BitVec.ofNat 64 ssCap) ∗ ssRest)
        (SessionStructureOwn m.Block (a.futPtr + 0xf8#64) .full sd''))
      (by sep_frame; exact Entails.rfl) ?_
    have hdrop_rem : m.freeStackNeed ≤ rem := by omega
    sym_call (liftMdpAtomOk bug33MdpWin_0218 0x218 (by decide)
      (bug33_drop_glue_session_structure_ok m (a.futPtr + 0xf8#64) sd'' pa3 sa3
        hpl hven hctx hrt hm))
    mdp_bind_call rb0 (simdV10To15Eq_upd t_simd) rDrop hcsDrop hsimdDrop
    have hw22_drop : rDrop.x22.truncate 32 = word32OfBytesLE vecBs24 0 := by
      dsimp only [rDrop]; simp
    sym_steps 2; sym_bind_regs r0418
    exit_mdp_to ctx 0x0418#64
    refine reaches_materialize_uninit (spF + 0x374#64) 12 (by sep_frame; exact Entails.rfl)
      fun t12 ht12 => ?_
    refine reaches_materialize_uninit (spF + 0x380#64) 4 (by sep_frame; exact Entails.rfl)
      fun t4 ht4 => ?_
    let tail16 : List (BitVec 8) := t12 ++ t4
    let tail40 : List (BitVec 8) := vecBs24 ++ tail16
    have ht16 : tail16.length = 16 := by simp [tail16, ht12, ht4]
    have ht40 : tail40.length = 40 := by simp [tail40, hvec24, ht16]
    have hw0_eq := mdp_vec24_tail40_w0 (t12 := t12) (t4 := t4) hvec24
    have h360_32 := mdp_vec24_tail40_pack (spF + 0x360#64) hvec24 ht12 ht4
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at h360_32
    sep_rw [Entails.of_eq h360_32]
    refine reaches_apply_sub (mdp_wand_poll_vec hsret_48 hvec24 ht16)
      (by sep_frame; exact Entails.rfl) ?_
    sym_reclaim a.futPtr, 0xe0
    sym_reclaim a.futPtr + 0xf8#64, 0x1ac
    sym_reclaim a.futPtr + 0x2a5#64, 0x513
    sym_reclaim spF, 0x360
    sym_reclaim spF + 0x384#64, 0x8dc
    refine reaches_with_bug33Mdp bug33MdpWin_0418 0x418 0 hven hctx (by decide) rfl
      (by sep_frame; exact Entails.rfl) fun [_] _ _ => ?_
    have hwand3 := hwand pa3 sa3 (by omega) (by omega)
    dsimp only [MdpCommitDirs] at hwand3
    sym_steps 1; sym_branch hcbzC
    · have hc0 : prevCap = 0 := (ofNat64_eq_zero_iff (by omega)).mp hcbzC
      subst hc0; simp only [↓reduceIte]; sym_bind_regs r06d4
      exit_mdp_to ctx 0x06d4#64
      refine reaches_with_bug33Mdp bug33MdpWin_06d4 0x6d4 0 hven hctx (by decide) rfl
        (by sep_frame; exact Entails.rfl) fun [_] _ _ => ?_
      sym_steps 2; sym_bind_regs r3524
      exit_mdp_to ctx 0x3524#64
      sep_rw [Entails.of_eq hprev_pair.symm]
      sym_reclaim a.futPtr, 0x2a4
      exact Reaches.mono_pre (by sep_cancel)
        (bug33_exit_at_3524 m a hven hctx ha hsp0 hf_le ht40 rfl rfl rfl rfl rfl
          (by rw [← hw0_eq]; exact hw22_drop) (simdV10To15Eq_upd (simdV10To15Eq_upd hsimdDrop))
          hwand3)
    · have hc_ne : prevCap ≠ 0 := fun h0 => by subst h0; simp at hcbzC
      simp only [hc_ne, ↓reduceIte, List.length_nil, Nat.mul_zero, BitVec.add_zero,
        Nat.sub_zero, LibsignalBinary.Proofs.Protocol.DefsLayout.RustVecU8SliceOwn, emp_sepConj]
      sym_bind_regs r0420
      exit_mdp_to ctx 0x0420#64
      refine BugInjection.Proofs.Computational.Tier1a.SubAtomTransfer.reaches_with_subWindow
        bug33MdpWin_0420 0x420 0 hven h420 rfl (by sep_frame; exact Entails.rfl)
        fun [_] _ hven6 => ?_
      have _ := hven6 bug33MdpWin_0420.id 0x10
      sym_steps 3; sym_step
      sym_call (liftMdpSymOk bug33MdpWin_0420 0x420
        (ptsTo_drop_future_dealloc m prevPtr (24 * prevCap) pa3 sa3 hpl hrt hm))
      mdp_bind_call rb0 (simdV10To15Eq_upd hsimdDrop) rFv hcsFv hsimdFv
      sym_steps 2; sym_bind_regs r3524
      exit_mdp_to ctx 0x3524#64
      sep_rw [Entails.of_eq hprev_pair.symm]
      sym_reclaim a.futPtr, 0x2a4
      exact Reaches.mono_pre (by sep_cancel)
        (bug33_exit_at_3524 m a hven hctx ha hsp0 hf_le ht40 rfl rfl rfl rfl rfl
          (by rw [← hw0_eq]; exact hw22_drop) (simdV10To15Eq_upd hsimdFv)
          hwand3)

end BugInjection.Proofs.Computational.Tier1a.Bug33DecryptPrekey4
