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
public import VerifiedLibraries.MuslRust -- proof-setup: allow-public-import
public import GeneratedLean.BugInjectionMutantAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CoreCurve -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.Coins -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr -- proof-setup: allow-public-import
public import BugInjection.Proofs.Computational.SynRatchet.RatchetProtoHelpers -- proof-setup: allow-public-import
public import BugInjection.Proofs.Computational.SynRatchet.WhisperRefute -- proof-setup: allow-public-import
public import BugInjection.Proofs.Computational.SynRatchet.DecryptSignalHappy -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Protocol.SessionClone0
import LibsignalBinary.Proofs.Protocol.TripleRatchet1
import LibsignalBinary.Proofs.Cli.ExtDepsTypes
import LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol3
import LibsignalBinary.Proofs.Cli.HandshakeClone0
import LibsignalBinary.Proofs.Cli.RatchetDrop1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt3
import LibsignalBinary.Proofs.Cli.RatchetTryDecrypt0
import LibsignalBinary.Proofs.Cli.SpqrNoInvalidParams
import GeneratedLean.CliAtoms
import BugInjection.Proofs.Computational.SynRatchet.TryDecryptCommon

/-!
# Mutated `try_decrypt_with_state<Coins>` Contract for `Synthetic/Bug03` (`SynRatchet.Bug03TryDecrypt`)

Proves the layout-generic `0-sorry` happy-path contract `bug03_try_decrypt_happy_ok` for the
patched `libsignal_protocol::session_management::try_decrypt_with_state::<Coins>` machine code atom
compiled under `synthetic-recv-chain-priv-retained` (`Bug03`), where the DH ratchet push retains
the 32-byte `oldSc.ratchetKey.privateKey.serialize()` in the newly pushed receiver chain instead
of `vec![]`. Matches `DecryptSignalHappy.synTryDecryptHappySpec` for `evalTryDecryptBug03`.
-/

set_option autoImplicit false

public section

namespace BugInjection.Proofs.Computational.SynRatchet.Bug03TryDecrypt

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk Dfrac Entails MachineRegs Reaches SepPersistent SepProp StackBelow emp emp_sepConj
  ptsTo ptsToU8 ptsToU16 ptsToU32 ptsToU64 ptsToU128 ptsToUninit ptsTo_nil regsOwn
  sepConj_elim_right sepConj_mono_left sepImp_mp
)
open AtomSep.ObjLink (AtomId CodeAtom LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open CryptoGames.CBC (blockToBytesLE)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.Ratchet (clampScalar)
open CryptoGames.LibsignalSession (IdentityKey PublicKey PrivateKey SignalMessage)
open CryptoVerification.LibsignalSpqrV1 (recv spqrDeps spqrHkdfWith)
open CryptoVerification.SignalSession (realCrypto realPqxdhPrims)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimePlacement RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (
  rust_no_alloc_shim_in_runtime_ctx rust_alloc_in_runtime_ctx
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  ChainKeyAt IdentityKeyAt KeyPairAt OptProtoChainKeyOwn OptSenderChainAt PrivateKeyAt
  ProtoChainSliceOwn ProtoSessionData ProtocolAddressOwn PublicKeyAt RatchetStateOwn RustVecU8Own
  SignalMessageOwn TripleRatchetOwn VecProtoChainOwn messageTypeByte resultOkNeg2Word
)
open LibsignalBinary.Proofs.Protocol.CoreCurve (privateKeySerializeSym privateKeySerializeSpec)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (
  SimdCsEq simdCsEq_refl reaches_forget_ptsTo reaches_mat_uninit reaches_merge_uninit
)
open LibsignalBinary.Proofs.Protocol.TripleRatchet1 (
  trApplyPhysNeed trApplySlotsNeed trApplyStackNeed
)
open LibsignalBinary.Proofs.Cli.Coins (CoinsCodeCtx CoinsPlacement coinsDraw coins_fill_sym_ok)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (CliHwStorageInv)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliExtProtocol)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (
  CreateChainResultOwn MessageKeyGenVal MessageKeyGenValOwn MessageKeysAt
  ratchetConsumeMessageKeySym trApplyToSessionStateSym
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol3 (applyTrProto)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (
  protocolAddressFmtSpec protocolAddressFmtSpec_frameX16 protocolAddressFmtSpec_frameX30
  protocolAddressFmtSym
)
open LibsignalBinary.Proofs.Cli.HandshakeClone0 (ofNat64_toNat reloc_optChainKey)
open LibsignalBinary.Proofs.Cli.RatchetDrop1 (
  dealloc_no_refund_in_rt_ctx freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt3 (reaches_apply_sub)
open LibsignalBinary.Proofs.Cli.RatchetTryDecrypt0 (
  tryDecryptPhysCost tryDecryptSlotsCost tryDecryptStackNeed
)
open LibsignalBinary.Generated.Cli (lanon_0e93aae8a0e82aa84a1b3de7af9ca450_161Atom)
open BugInjection.Proofs.Computational.SynRatchet.RatchetProtoHelpers (
  RatchetStateOwnProto TripleRatchetOwnProto consumeMkZeroJumpProtoSpec
  trApplyToSessionStateProtoSpec
)
open BugInjection.Proofs.Computational.SynRatchet.WhisperRefute (
  evalTryDecryptBug03 synProtocolOps
)
open BugInjection.Proofs.Computational.SynRatchet.DecryptSignalHappy (synTryDecryptHappySpec)
open BugInjection.Proofs.Computational.SynRatchet.TryDecryptCommon
open scoped BugInjection.Proofs.Computational.SynRatchet.TryDecryptCommon

/-- Mutated `try_decrypt_with_state<Coins>` code atom for `Synthetic/Bug03`. -/
abbrev bug03TryDecryptAtom : CodeAtom :=
  CryptoVerification.BugInjection.MutantAtoms.rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtom

/-- Mutated `<String as fmt::Write>` vtable `AtomId` referenced at `0x408..0x40c`. -/
abbrev bug03FmtVtId : AtomId :=
  CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_161AtomId

attribute [local simp]
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  protocolAddressFmtSpec_frameX16 protocolAddressFmtSpec_frameX30

private theorem bv64_1424_sub_128 (p : BitVec 64) : p + 1424#64 - 128#64 = p + 1296#64 := by bv_omega
private theorem bv64_1424_sub_224 (p : BitVec 64) : p + 1424#64 - 224#64 = p + 1200#64 := by bv_omega

/-! ## 1. Narrow Callee Dependencies & Stage Context -/

/-- Narrow layout-generic callee dependencies for `bug03_try_decrypt_happy_ok`. -/
structure Bug03TryDecryptDeps (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] (m : MallocngIface onExit pl)
    (abortPre : SepProp := emp) : Prop where
  no_veneers : ∀ off, pl.veneerAt bug03TryDecryptAtom.id off = none
  vt_fmt : pl.atomAddr bug03FmtVtId = pl.atomAddr lanon_0e93aae8a0e82aa84a1b3de7af9ca450_161Atom.id
  code_td : ctx ⊢ CodeAtomLoaded bug03TryDecryptAtom pl
  rt_pl : RuntimePlacement pl
  coins_pl : CoinsPlacement pl
  rt_ctx : ctx ⊢ RuntimeLoadedCtx pl
  coins_ctx : ctx ⊢ CoinsCodeCtx pl
  m_ctx : ctx ⊢ m.Ctx
  memcpy : ∀ dq bs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq bs)
  priv_ser : ∀ sretPtr skPtr dq sk pa sa,
    AbiCallOk onExit (pl.symAddr privateKeySerializeSym) ctx
      (privateKeySerializeSpec m sretPtr skPtr dq sk pa sa)
  consume_mk_proto : ∀ sretPtr rsPtr theirEkPtr ckPtr addrStrPtr dqEk dqAddr
      rs rcChs theirEk ck msgType addrStr ci ch0 pa sa stackNeed,
    480 + max 5120 (max m.mallocStackNeed m.freeStackNeed) ≤ stackNeed →
    AbiCallOk onExit (pl.symAddr ratchetConsumeMessageKeySym) ctx
      (consumeMkZeroJumpProtoSpec realCrypto.F m.Heap m.Block sretPtr rsPtr theirEkPtr
        ckPtr addrStrPtr dqEk dqAddr rs rcChs theirEk ck msgType addrStr ci ch0 pa sa stackNeed)
  tr_apply_proto : ∀ trPtr statePtr tr rcChs sd sc pa sa physNeed slotsNeed stackNeed,
    trApplyPhysNeed ≤ physNeed → trApplySlotsNeed ≤ slotsNeed → trApplyStackNeed m ≤ stackNeed →
    AbiCallOk onExit (pl.symAddr trApplyToSessionStateSym) ctx
      (trApplyToSessionStateProtoSpec m.Heap m.Block trPtr statePtr tr rcChs sd sc
        pa sa physNeed slotsNeed stackNeed)
  pext : CliExtProtocol onExit pl ctx m realCrypto.F realPqxdhPrims.K synProtocolOps abortPre
  fmt_ok : ∀ addrPtr fmtPtr strPtr vtPtr dqAddr nameBytes dev32 pa sa,
    AbiCallOk onExit (pl.symAddr protocolAddressFmtSym) ctx
      (protocolAddressFmtSpec pl m.Heap m.Block addrPtr fmtPtr strPtr vtPtr dqAddr
        nameBytes dev32 pa sa synProtocolOps.callPhys synProtocolOps.callSlots
        synProtocolOps.callStack)

private structure Ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ctx : SepProp) [SepPersistent ctx] (m : MallocngIface onExit pl) (abortPre : SepProp) where
  deps : Bug03TryDecryptDeps onExit pl ctx m abortPre
  I : TryDecryptIn m
  tape : List (BitVec 8)
  T : Bug03TryTraceOf I tape
  B : Bug03Budgets m I.sm.ciphertext.length I.physAvail I.slotsAvail

section Stages

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {abortPre : SepProp}

namespace Ctx

private abbrev fb (C : Ctx ctx m abortPre) : BitVec 64 := C.I.fb 1520
private noncomputable abbrev stkRem (_C : Ctx ctx m abortPre) : Nat :=
  tryDecryptStackNeed m synProtocolOps - 1520
private noncomputable abbrev post (C : Ctx ctx m abortPre) : BitVec 64 → SepProp :=
  TryDecryptPost C.I
private noncomputable abbrev ext (C : Ctx ctx m abortPre) (np : BitVec 64) (tp : List (BitVec 8)) : SepProp :=
  TryDecryptExt C.I C.I.sd1 np tp
private noncomputable abbrev extNoSm (C : Ctx ctx m abortPre) (np : BitVec 64) (tp : List (BitVec 8)) : SepProp :=
  TryDecryptExtNoSm C.I C.I.sd1 np tp
private theorem hfb16 (C : Ctx ctx m abortPre) : C.fb.toNat % 16 = 0 := C.I.fb_mod16 C.B.stkSz

/-- Stack header slots `[fb+0..71]` shared with `stage3c_push_pack`. -/
private noncomputable abbrev hdr3 (C : Ctx ctx m abortPre)
    (skVecPtr skTmpPtr pkVecPtr pkTmpPtr : BitVec 64) : SepProp :=
  ptsToU64 C.fb .full skVecPtr ∗ ptsToUninit (C.fb + 8#64) 4 ∗
  ptsToU32 (C.fb + 12#64) .full (word32OfBytesLE (C.T.sendCkBs.drop 16) 0) ∗
  ptsToU64 (C.fb + 16#64) .full skTmpPtr ∗ ptsToU64 (C.fb + 24#64) .full pkVecPtr ∗
  ptsToU64 (C.fb + 32#64) .full pkTmpPtr ∗ ptsToUninit (C.fb + 40#64) 4 ∗
  ptsToU32 (C.fb + 44#64) .full (C.I.rb0.x5.truncate 32) ∗
  ptsToU64 (C.fb + 48#64) .full C.I.receiverPtr ∗ ptsToU32 (C.fb + 56#64) .full C.I.sm.counter ∗
  ptsToUninit (C.fb + 60#64) 4 ∗ ptsToU64 (C.fb + 64#64) .full C.I.senderPtr

/-- Unpacked `TripleRatchet` tail `[fb+96..335]` shared across Stages 3b, 3c, and 3d. -/
private noncomputable abbrev trTail3 (C : Ctx ctx m abortPre) (trPad4 : List (BitVec 8)) : SepProp :=
  ptsToU32 (C.fb + 96#64) .full 1#32 ∗
  ptsTo (C.fb + 100#64) .full C.T.oldSc.ratchetKey.publicKey.bytes.toList ∗
  ptsTo (C.fb + 132#64) .full C.T.oldSc.ratchetKey.privateKey.bytes.toList ∗
  ptsTo (C.fb + 164#64) .full (keyToBytes32 C.T.oldSc.chainKey.key) ∗
  ptsToU32 (C.fb + 196#64) .full C.T.oldSc.chainKey.index ∗
  ptsToU32 (C.fb + 200#64) .full (word32OfBytesLE C.T.rk2Bs 0) ∗
  ptsToU64 (C.fb + 204#64) .full (word64OfBytesLE (C.T.rk2Bs.drop 4) 0) ∗
  ptsToU128 (C.fb + 212#64) .full (word128OfBytesLE (C.T.rk2Bs.drop 12) 0) ∗
  ptsToU32 (C.fb + 228#64) .full (word32OfBytesLE (C.T.rk2Bs.drop 28) 0) ∗
  ptsToU64 (C.fb + 232#64) .full (BitVec.ofNat 64 C.T.tr.ratchet.maxForwardJumps) ∗
  ptsToU32 (C.fb + 240#64) .full C.T.prevCtr ∗ ptsTo (C.fb + 244#64) .full trPad4 ∗
  RustVecU8Own m.Block (C.fb + 248#64) .full C.T.tr.pqrState ∗
  IdentityKeyAt (C.fb + 272#64) .full C.T.tr.localIdentityKey ∗
  IdentityKeyAt (C.fb + 304#64) .full C.T.tr.remoteIdentityKey

/-- Unmodified scratch slots `[fb+448..1423]` shared across Stages 3b, 3c, and 3d. -/
private noncomputable abbrev scratch3 (C : Ctx ctx m abortPre)
    (skTmpCap : Nat) (skTmpPtr : BitVec 64) : SepProp :=
  ptsToUninit (C.fb + 448#64) 480 ∗
  PrivateKeyAt (C.fb + 928#64) .full C.T.oldSc.ratchetKey.privateKey ∗
  ptsToUninit (C.fb + 960#64) 32 ∗ ChainKeyAt (C.fb + 992#64) .full C.T.recvCk ∗
  ptsToUninit (C.fb + 1028#64) 12 ∗
  ptsTo (C.fb + 1040#64) .full C.T.newPub.bytes.toList ∗
  ptsTo (C.fb + 1072#64) .full C.T.newPriv.bytes.toList ∗
  ptsToUninit (C.fb + 1104#64) 128 ∗
  ptsTo (C.fb + 1232#64) .full
    (leBytes128 (word128OfBytesLE (C.T.recvCkBs.drop 20) 0) ++
     leBytes128 (word128OfBytesLE C.T.recvCkBs 0)) ∗
  ptsTo (C.fb + 1264#64) .full
    (leBytes128 (word128OfBytesLE (C.T.sendCkBs.drop 20) 0) ++
     leBytes128 (word128OfBytesLE C.T.sendCkBs 0)) ∗
  ptsToU64 (C.fb + 1296#64) .full (BitVec.ofNat 64 skTmpCap) ∗
  ptsToU64 (C.fb + 1304#64) .full skTmpPtr ∗ ptsToU64 (C.fb + 1312#64) .full 32#64 ∗
  ptsToUninit (C.fb + 1320#64) 104

/-- Serialized `pk`/`sk` heap buffers shared between Stages 3b and 3c. -/
private noncomputable abbrev pkSkBufs (C : Ctx ctx m abortPre)
    (pkTmpPtr pkVecPtr skTmpPtr skVecPtr : BitVec 64) (skTmpCap : Nat) : SepProp :=
  ptsTo pkTmpPtr .full C.I.sm.senderRatchetKey.serialize ∗ m.Block pkTmpPtr 33 ∗
  ptsTo pkVecPtr .full C.I.sm.senderRatchetKey.serialize ∗ m.Block pkVecPtr 33 ∗
  ptsTo skTmpPtr .full C.T.skBs ∗
  ptsToUninit (skTmpPtr + 32#64) (skTmpCap - 32) ∗ m.Block skTmpPtr skTmpCap ∗
  ptsTo skVecPtr .full C.T.skBs ∗ m.Block skVecPtr 32

/-- Stack header slots `[fb+0..71]` shared between Stages 2b and 3a. -/
private noncomputable abbrev hdr2 (C : Ctx ctx m abortPre) : SepProp :=
  ptsToUninit C.fb 44 ∗ ptsToU32 (C.fb + 44#64) .full (C.I.rb0.x5.truncate 32) ∗
  ptsToU64 (C.fb + 48#64) .full C.I.receiverPtr ∗ ptsToU32 (C.fb + 56#64) .full C.I.sm.counter ∗
  ptsToUninit (C.fb + 60#64) 4 ∗ ptsToU64 (C.fb + 64#64) .full C.I.senderPtr

end Ctx

/-! ## 2. Stage 5b (`0x6ec → ret`) & Stage 5a (`0x654 → 0x6ec`): MAC, AES, Apply, Return -/

private theorem stage5b_apply_ret (C : Ctx ctx m abortPre) (rb6 : MachineRegs)
    (np1 outPtr spqrPtr oldPqrPtr : BitVec 64) (tp1 macTail : List (BitVec 8))
    (spqrCap oldPqrCap pa7 sa7 : Nat) (hsimd6 : SimdCsEq C.I.rb0 rb6)
    (hct63 : C.I.sm.ciphertext.length < 2 ^ 63) (hpt_lt : C.I.pt.length < C.I.sm.ciphertext.length)
    (hout_nz : outPtr ≠ 0#64) (hout_bnd : outPtr.toNat + C.I.sm.ciphertext.length ≤ 2 ^ 64)
    (hspqr_le : C.T.spqrOut.state.length ≤ spqrCap) (hspqr_c63 : spqrCap < 2 ^ 63)
    (hspqr_nz : spqrPtr ≠ 0#64) (hspqr_bnd : spqrPtr.toNat + spqrCap ≤ 2 ^ 64)
    (hmacTail : macTail.length = 39)
    (hhp7 : C.I.hpOk synProtocolOps.callPhys synProtocolOps.callSlots pa7 sa7) :
    let fb := C.fb
    Reaches onExit (pl.atomAddr bug03TryDecryptAtom.id + 0x6ec#64)
      (ctx ∗
       regsOwn { rb6 with
         sp := fb, x29 := fb + 1424#64, x9 := fb + 720#64, x19 := C.I.sretPtr,
         x20 := fb + 336#64, x21 := C.I.statePtr,
         x24 := BitVec.ofNat 64 C.T.spqrOut.state.length } ∗
       StackBelow fb C.stkRem ∗
       ptsToUninit fb 16 ∗ ptsToU64 (fb + 16#64) .full (BitVec.ofNat 64 spqrCap) ∗
       ptsToUninit (fb + 24#64) 8 ∗ ptsToU64 (fb + 32#64) .full spqrPtr ∗
       ptsToUninit (fb + 40#64) 8 ∗ ptsToU64 (fb + 48#64) .full C.I.receiverPtr ∗
       ptsToU64 (fb + 56#64) .full C.I.smPtr ∗ ptsToU64 (fb + 64#64) .full C.I.senderPtr ∗
       RatchetStateOwnProto m.Block (fb + 72#64) .full C.T.tr1.ratchet C.T.rcChs2 ∗
       ptsToU64 (fb + 248#64) .full (BitVec.ofNat 64 oldPqrCap) ∗
       ptsToU64 (fb + 256#64) .full oldPqrPtr ∗
       ptsToU64 (fb + 264#64) .full (BitVec.ofNat 64 C.T.tr1.pqrState.length) ∗
       IdentityKeyAt (fb + 272#64) .full C.T.tr1.localIdentityKey ∗
       IdentityKeyAt (fb + 304#64) .full C.T.tr1.remoteIdentityKey ∗
       ptsToUninit (fb + 336#64) 80 ∗
       ptsToU64 (fb + 416#64) .full resultOkNeg2Word ∗ ptsToU8 (fb + 424#64) .full 1#8 ∗
       ptsTo (fb + 425#64) .full macTail ∗ ptsToUninit (fb + 464#64) 320 ∗
       ptsToU128 (fb + 784#64) .full (outPtr ++ BitVec.ofNat 64 C.I.sm.ciphertext.length) ∗
       ptsToU64 (fb + 800#64) .full (BitVec.ofNat 64 C.I.pt.length) ∗
       ptsToUninit (fb + 808#64) 184 ∗
       ptsToU128 (fb + 992#64) .full (outPtr ++ BitVec.ofNat 64 C.I.sm.ciphertext.length) ∗
       ptsToU64 (fb + 1008#64) .full (BitVec.ofNat 64 C.I.pt.length) ∗
       ptsToUninit (fb + 1016#64) 280 ∗
       ptsTo (fb + 1296#64) .full (keyToBytes32 C.T.mks.cipherKey) ∗
       ptsTo (fb + 1328#64) .full (keyToBytes32 C.T.mks.macKey) ∗
       ptsTo (fb + 1360#64) .full (blockToBytesLE C.T.mks.iv) ∗
       ptsToU32 (fb + 1376#64) .full C.T.mks.counter ∗ ptsToUninit (fb + 1380#64) 44 ∗
       CalleeSavedStackAt 1424#64 fb C.I.rb0 ∗ C.ext np1 tp1 ∗
       VecU8BufAt m.Block spqrPtr spqrCap C.T.spqrOut.state ∗
       m.Block outPtr C.I.sm.ciphertext.length ∗ ptsTo outPtr .full C.I.pt ∗
       ptsToUninit (outPtr + BitVec.ofNat 64 C.I.pt.length)
         (C.I.sm.ciphertext.length - C.I.pt.length) ∗ m.Heap pa7 sa7)
      C.post := by
  intro fb
  obtain ⟨hpa7, hsa7, hpa_fin, hsa_fin⟩ := hhp7
  have hcode := C.deps.code_td; have hfb16 := C.hfb16
  have v4d4 := C.deps.no_veneers 0x4d4; have v4e0 := C.deps.no_veneers 0x4e0
  have v4e8 := C.deps.no_veneers 0x4e8
  have hstk_call : 262144 ≤ C.stkRem := C.B.stkCall
  have hstk_80 : 80 ≤ C.stkRem := C.B.stk80
  dsimp only [Ctx.ext, TryDecryptExt, TryDecryptExtNoSm]
  forget_u (fb + 416#64) 8; forget_u (fb + 424#64) 1
  refine reaches_forget_ptsTo (fb + 425#64) 39 (by sep_frame; exact Entails.rfl) hmacTail ?_
  merge_seg (fb + 416#64) [8, 1, 39, 320]; split_seg (fb + 416#64) [264, 104]
  split_seg (fb + 336#64) [16, 8, 16, 16, 8, 16]; split_seg C.I.sretPtr [8, 16, 8, 16]
  forget_u (fb + 248#64) 8; forget_u (fb + 256#64) 8; merge_seg (fb + 248#64) [8, 8]
  sym_steps
  have h72_264 := C.I.fb_add_bound (fb := fb) C.B.stkSz 72#64 264
  have h416_264 := C.I.fb_add_bound (fb := fb) C.B.stkSz 416#64 264
  have htr_rel := pack_reloc_tr_spqr m.Block C.T.trFinal C.T.rcChs2 (fb + 72#64) (fb + 416#64)
    spqrPtr spqrCap h72_264 h416_264 hspqr_le hspqr_c63 hspqr_nz hspqr_bnd
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at htr_rel
  refine reaches_apply_sub htr_rel (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨trRaw264, htrRaw264⟩
  sym_call (C.deps.memcpy .full trRaw264)
  have hsimd6 := simdCsEq_step' hsimd6 hcs
  sym_open_inv as ⟨_⟩
  refine reaches_apply_sub
    (sepImp_mp (ptsTo (fb + 416#64) .full trRaw264)
      (TripleRatchetOwnProto m.Block (fb + 416#64) .full C.T.trFinal C.T.rcChs2))
    (by sep_frame; exact Entails.rfl) ?_
  sym_steps
  sym_call (C.deps.tr_apply_proto (fb + 416#64) C.I.statePtr C.T.trFinal C.T.rcChs2 C.I.sd1 C.T.scNew
    pa7 sa7 synProtocolOps.callPhys synProtocolOps.callSlots C.stkRem
    C.B.trApplyP C.B.trApplyS C.B.stkTrApply)
  have hsimd6 := simdCsEq_step' hsimd6 hcs
  sym_open_inv as ⟨pa8, sa8, hpa8, hsa8⟩
  sym_steps
  sym_call (C.deps.pext.session_state_clear_unack_ok C.I.statePtr
    { applyTrProto C.T.trFinal C.I.sd1 with receiverChains := C.T.rcChs2 } pa8 sa8)
  have hsimd6 := simdCsEq_step' hsimd6 hcs
  sym_steps to 0x38c
  refine reaches_pack_pollReady_from_u128 m.Block C.I.sretPtr outPtr C.I.sm.ciphertext.length C.I.pt
    C.I.hsret48 (by omega) hct63 (by omega) hout_nz hout_bnd (by sep_frame; exact Entails.rfl) ?_
  forget_u (fb + 16#64) 8; forget_u (fb + 32#64) 8; forget_u (fb + 48#64) 8
  forget_u (fb + 56#64) 8; forget_u (fb + 64#64) 8
  refine reaches_forget_ptsTo (fb + 72#64) 264 (by sep_frame; exact Entails.rfl) htrRaw264 ?_
  forget_u (fb + 336#64) 16; forget_u (fb + 352#64) 8; forget_u (fb + 376#64) 16
  forget_u (fb + 392#64) 8; forget_u (fb + 784#64) 16; forget_u (fb + 800#64) 8
  forget_u (fb + 992#64) 16; forget_u (fb + 1008#64) 8
  forget_u (fb + 1296#64) 32; forget_u (fb + 1328#64) 32; forget_u (fb + 1360#64) 16
  forget_u (fb + 1376#64) 4
  merge_seg fb [16, 8, 8, 8, 8, 8, 8, 8, 264, 16, 8, 16, 16, 8, 16, 264, 104, 16, 8, 184, 16, 8, 280, 32, 32, 16, 4, 44]
  dsimp only [CalleeSavedStackAt]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_steps to 0x3a8
  refine reaches_free_stack_epilogue C.I 1424 1520 1424#64 C.B.stkSz
    (by dsimp only [CalleeSavedStackAt]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  sym_steps
  rw [C.T.hsd_eq, C.I.fb_add_back 1520]
  have hcp : synProtocolOps.callPhys = 5500000 := rfl
  have hcs_o : synProtocolOps.callSlots = 896 := rfl
  sym_bind_regs rb_fin
  exact Reaches.mono_pre (by sep_frame)
    (close_tryDecrypt_post C.I ctx rb_fin pa8 sa8 np1 tp1 (by dsimp only [SimdCsEq, rb_fin]; exact hsimd6)
      (by omega) (by omega))

private theorem stage5a_mac_aes (C : Ctx ctx m abortPre) (rb5 : MachineRegs)
    (np1 spqrPtr : BitVec 64) (tp1 : List (BitVec 8)) (spqrCap pa5b sa5b : Nat)
    (hsimd : SimdCsEq C.I.rb0 rb5)
    (hspqr_le : C.T.spqrOut.state.length ≤ spqrCap) (hspqr_c63 : spqrCap < 2 ^ 63)
    (hspqr_nz : spqrPtr ≠ 0#64) (hspqr_bnd : spqrPtr.toNat + spqrCap ≤ 2 ^ 64)
    (hhp5b : C.I.hpOk
      (2 * synProtocolOps.callPhys + mallocPhysCost C.I.sm.ciphertext.length)
      (2 * synProtocolOps.callSlots + mallocSlotsCost C.I.sm.ciphertext.length)
      pa5b sa5b) :
    let fb := C.fb
    Reaches onExit (pl.atomAddr bug03TryDecryptAtom.id + 0x654#64)
      (ctx ∗
       regsOwn { rb5 with
         sp := fb, x29 := fb + 1424#64, x19 := C.I.sretPtr, x20 := fb + 336#64,
         x21 := C.I.statePtr, x22 := C.I.smPtr, x24 := BitVec.ofNat 64 C.T.spqrOut.state.length,
         x27 := fb + 72#64, x28 := fb + 1296#64 } ∗
       StackBelow fb C.stkRem ∗ ptsToUninit fb 16 ∗
       ptsToU64 (fb + 16#64) .full (BitVec.ofNat 64 spqrCap) ∗ ptsToUninit (fb + 24#64) 8 ∗
       ptsToU64 (fb + 32#64) .full spqrPtr ∗ ptsToUninit (fb + 40#64) 8 ∗
       ptsToU64 (fb + 48#64) .full C.I.receiverPtr ∗ ptsToU64 (fb + 56#64) .full C.I.smPtr ∗
       ptsToU64 (fb + 64#64) .full C.I.senderPtr ∗
       RatchetStateOwnProto m.Block (fb + 72#64) .full C.T.tr1.ratchet C.T.rcChs2 ∗
       RustVecU8Own m.Block (fb + 248#64) .full C.T.tr1.pqrState ∗
       IdentityKeyAt (fb + 272#64) .full C.T.tr1.localIdentityKey ∗
       IdentityKeyAt (fb + 304#64) .full C.T.tr1.remoteIdentityKey ∗
       ptsToUninit (fb + 336#64) 80 ∗ ptsToUninit (fb + 416#64) 48 ∗
       ptsToUninit (fb + 464#64) 528 ∗ ptsToUninit (fb + 992#64) 24 ∗
       ptsToUninit (fb + 1016#64) 280 ∗
       ptsTo (fb + 1296#64) .full (keyToBytes32 C.T.mks.cipherKey) ∗
       ptsTo (fb + 1328#64) .full (keyToBytes32 C.T.mks.macKey) ∗
       ptsTo (fb + 1360#64) .full (blockToBytesLE C.T.mks.iv) ∗
       ptsToU32 (fb + 1376#64) .full C.T.mks.counter ∗ ptsToUninit (fb + 1380#64) 44 ∗
       CalleeSavedStackAt 1424#64 fb C.I.rb0 ∗ C.ext np1 tp1 ∗
       VecU8BufAt m.Block spqrPtr spqrCap C.T.spqrOut.state ∗ m.Heap pa5b sa5b)
      C.post := by
  intro fb
  obtain ⟨hpa5b, hsa5b, hpa_fin, hsa_fin⟩ := hhp5b
  have hcode := C.deps.code_td; have hfb16 := C.hfb16
  have v674 := C.deps.no_veneers 0x674; have v6b0 := C.deps.no_veneers 0x6b0
  have v6e4 := C.deps.no_veneers 0x6e4
  have hstk_call : 262144 ≤ C.stkRem := C.B.stkCall
  have hstk_free : m.freeStackNeed ≤ C.stkRem := C.B.stkFree
  have hstk_aes : 4016 + max 256 (max m.mallocStackNeed (max m.freeStackNeed 262144)) ≤ C.stkRem := C.B.stkAes
  have hcp : synProtocolOps.callPhys = 5500000 := rfl
  have hcs_o : synProtocolOps.callSlots = 896 := rfl
  dsimp only [Ctx.ext, TryDecryptExt, TryDecryptExtNoSm]
  sym_steps
  have h416_al := C.I.fb_add_mod8 (fb := fb) C.B.stkSz 416#64
  have h416_48 := C.I.fb_add_bound (fb := fb) C.B.stkSz 416#64 48
  have h1328_32 := C.I.fb_add_bound (fb := fb) C.B.stkSz 1328#64 32
  have hser_iff := C.I.serAddrs_iff
  have hpa5_c : 5500000 ≤ pa5b := by omega
  have hsa5_c : 896 ≤ sa5b := by omega
  have hsm_addrs := C.I.hsm_addrs; have hsm_ser_lo := C.I.hsm_ser_lo; have hsm_ser_hi := C.I.hsm_ser_hi
  sym_call (C.I.verifyMacCall C.deps.pext trivial (fb + 416#64) (fb + 304#64) (fb + 272#64) (fb + 1328#64)
    C.T.tr1.remoteIdentityKey C.T.tr1.localIdentityKey C.T.mks.macKey pa5b sa5b)
  have hsimd := simdCsEq_step' hsimd hcs
  sym_open_inv as ⟨pa6, sa6, hpa6, hsa6⟩
  simp only [C.T.hmac', ↓reduceIte]
  sep_rw [open_mac_ok m.Block (fb + 416#64)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_open_inv as ⟨macTail, hmacTail⟩
  sym_steps
  sep_rw [open_sm_ct_pair m.Block C.I.smPtr C.I.dqSm C.I.sm C.I.smAddrs]
  sym_open_inv as ⟨ctPtr, hct63, hct_nz, hct_lt⟩
  sym_steps
  have hck32 : (keyToBytes32 C.T.mks.cipherKey).length = 32 := by simp [keyToBytes32]
  have hiv16 : (blockToBytesLE C.T.mks.iv).length = 16 := by simp [blockToBytesLE]
  have hsm_ct_max := C.I.hsm_ct_max
  sym_call (C.deps.pext.aes256_cbc_decrypt_ok (fb + 992#64) ctPtr (fb + 1296#64) (fb + 1360#64)
    C.I.dqSm .full .full C.I.sm.ciphertext (keyToBytes32 C.T.mks.cipherKey) (blockToBytesLE C.T.mks.iv) pa6 sa6)
  have hsimd := simdCsEq_step' hsimd hcs
  sym_open_inv as ⟨pa7, sa7, hpa7, hsa7⟩
  refine reaches_close_sm_ct m.Block C.I.smPtr ctPtr C.I.dqSm C.I.sm C.I.smAddrs (by sep_frame; exact Entails.rfl) ?_
  sep_rw [open_aes_ok pl m.Block (fb + 992#64) (keyToBytes32 C.T.mks.cipherKey)
    (blockToBytesLE C.T.mks.iv) C.I.sm.ciphertext C.I.pt hct63 C.T.haes]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_open_inv as ⟨outPtr, hout_nz, hpt_lt, hout_bnd⟩
  sep_rw [expose_vecU8_for_borrow m.Block (fb + 248#64) C.T.tr1.pqrState]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_open_inv as ⟨oldPqrCap, oldPqrPtr, holdPqr_le, holdPqr_c63, holdPqr_nz, holdPqr_bnd, _, _⟩
  have h992_q := ptsToU64_pair_u128 (fb + 992#64) (BitVec.ofNat 64 C.I.sm.ciphertext.length) outPtr
  rw [BitVec.add_assoc] at h992_q
  sym_steps
  sym_branch hbr_aes_err
  · exfalso; exact ofNat64_add_one_ne_zero hct63 (beq_iff_eq.mp hbr_aes_err)
  refine reaches_apply_sub (Entails.of_eq h992_q) (by sep_frame; exact Entails.rfl) ?_
  split_seg (fb + 464#64) [320, 16, 8, 184]
  sym_steps
  sym_branch hcbz_pqr
  · have h0 := cbz_ofNat64_eq_zero holdPqr_c63 hcbz_pqr
    refine reaches_elim_vecU8_zero m.Block oldPqrPtr C.T.tr1.pqrState oldPqrCap h0 holdPqr_le
      (by sep_frame; exact Entails.rfl) ?_
    sym_bind_regs rb6
    exact Reaches.mono_pre (by dsimp only [rb6, Ctx.ext, TryDecryptExt, TryDecryptExtNoSm]; sep_frame; try exact Entails.rfl)
      (stage5b_apply_ret C rb6 np1 outPtr spqrPtr oldPqrPtr tp1 macTail spqrCap oldPqrCap pa7 sa7
        (by dsimp only [SimdCsEq, rb6]; exact hsimd) hct63 hpt_lt hout_nz hout_bnd
        hspqr_le hspqr_c63 hspqr_nz hspqr_bnd hmacTail ⟨by omega, by omega, by omega, by omega⟩)
  · have hne : oldPqrCap ≠ 0 := fun h0 => by subst h0; simp at hcbz_pqr
    refine reaches_prep_free_optBuf m.Block oldPqrPtr C.T.tr1.pqrState oldPqrCap
      hne holdPqr_le holdPqr_c63 (by sep_frame; exact Entails.rfl) ?_
    sym_steps
    sym_call (dealloc_no_refund_in_rt_ctx m oldPqrPtr oldPqrCap pa7 sa7 C.deps.rt_pl C.deps.rt_ctx C.deps.m_ctx)
    have hsimd := simdCsEq_step' hsimd hcs
    sym_steps to 0x6ec; sym_bind_regs rb6
    exact Reaches.mono_pre (by dsimp only [rb6, Ctx.ext, TryDecryptExt, TryDecryptExtNoSm]; sep_frame; try exact Entails.rfl)
      (stage5b_apply_ret C rb6 np1 outPtr spqrPtr oldPqrPtr tp1 macTail spqrCap oldPqrCap pa7 sa7
        (by dsimp only [SimdCsEq, rb6]; exact hsimd) hct63 hpt_lt hout_nz hout_bnd
        hspqr_le hspqr_c63 hspqr_nz hspqr_bnd hmacTail ⟨by omega, by omega, by omega, by omega⟩)

/-! ## 3. Stage 4b (`0x5cc → 0x654`) & Stage 4a (`0x3ec → 0x5cc`): Fmt, ConsumeMk, SPQR, MKG -/

private theorem stage4b_spqr_mkg (C : Ctx ctx m abortPre) (rb5c : MachineRegs)
    (np1 fmtPtr : BitVec 64) (tp1 fmtBytes mkgRaw88 smPad7 : List (BitVec 8))
    (dead44 : BitVec 32) (fmtCap pa4b sa4b : Nat) (hsimd5c : SimdCsEq C.I.rb0 rb5c)
    (hsm120 : C.I.smPtr.toNat + 120 ≤ 2 ^ 64) (hsmPad7 : smPad7.length = 7)
    (hmkg88_len : mkgRaw88.length = 88) (hmkg88_w0 : word32OfBytesLE mkgRaw88 0 = 1#32)
    (hhp4b : C.I.hpOk
      (2 * synProtocolOps.callPhys + synProtocolOps.spqrRecvPhys + mallocPhysCost C.I.sm.ciphertext.length)
      (2 * synProtocolOps.callSlots + synProtocolOps.spqrRecvSlots + mallocSlotsCost C.I.sm.ciphertext.length)
      pa4b sa4b) :
    let fb := C.fb
    Reaches onExit (pl.atomAddr bug03TryDecryptAtom.id + 0x5cc#64)
      (ctx ∗
       regsOwn { rb5c with
         sp := fb, x29 := fb + 1424#64, x19 := C.I.sretPtr, x20 := fb + 336#64,
         x21 := C.I.statePtr, x23 := fb + 1296#64, x24 := 1#64, x25 := fb + 416#64,
         x26 := (word32OfBytesLE (mkgRaw88.drop 4) 0).zeroExtend 64 } ∗
       StackBelow fb C.stkRem ∗ ptsToUninit fb 16 ∗ ptsToUninit (fb + 16#64) 8 ∗
       ptsToU64 (fb + 24#64) .full (word64OfBytesLE (mkgRaw88.drop 16) 0) ∗
       ptsToU64 (fb + 32#64) .full (word64OfBytesLE (mkgRaw88.drop 8) 0) ∗
       ptsToUninit (fb + 40#64) 4 ∗ ptsToU32 (fb + 44#64) .full dead44 ∗
       ptsToU64 (fb + 48#64) .full C.I.receiverPtr ∗ ptsToU64 (fb + 56#64) .full C.I.smPtr ∗
       ptsToU64 (fb + 64#64) .full C.I.senderPtr ∗
       RatchetStateOwnProto m.Block (fb + 72#64) .full C.T.tr1.ratchet C.T.rcChs2 ∗
       RustVecU8Own m.Block (fb + 248#64) .full C.T.tr1.pqrState ∗
       IdentityKeyAt (fb + 272#64) .full C.T.tr1.localIdentityKey ∗
       IdentityKeyAt (fb + 304#64) .full C.T.tr1.remoteIdentityKey ∗
       ptsToUninit (fb + 336#64) 80 ∗ MkgSplit88At (fb + 416#64) mkgRaw88 ∗
       ptsToUninit (fb + 504#64) 200 ∗
       ptsToU128 (fb + 704#64) .full (word128OfBytesLE (C.T.recvCkBs.drop 20) 0) ∗
       ptsToU128 (fb + 720#64) .full (word128OfBytesLE C.T.recvCkBs 0) ∗
       ptsToUninit (fb + 736#64) 36 ∗ ptsToUninit (fb + 772#64) 108 ∗
       ptsToUninit (fb + 880#64) 16 ∗ ptsToUninit (fb + 896#64) 8 ∗
       ptsToUninit (fb + 904#64) 88 ∗
       ptsToU64 (fb + 992#64) .full (BitVec.ofNat 64 fmtCap) ∗
       ptsToU64 (fb + 1000#64) .full fmtPtr ∗
       ptsToU64 (fb + 1008#64) .full (BitVec.ofNat 64 fmtBytes.length) ∗
       ptsToUninit (fb + 1016#64) 24 ∗ ptsToUninit (fb + 1040#64) 24 ∗
       ptsToUninit (fb + 1064#64) 56 ∗
       ptsTo (fb + 1120#64) .full
         (leBytes128 (word128OfBytesLE (mkgRaw88.drop 24) 0) ++
          leBytes128 (word128OfBytesLE (mkgRaw88.drop 40) 0)) ∗
       ptsTo (fb + 1152#64) .full
         (leBytes128 (word128OfBytesLE (mkgRaw88.drop 56) 0) ++
          leBytes128 (word128OfBytesLE (mkgRaw88.drop 72) 0)) ∗
       ptsToUninit (fb + 1184#64) 112 ∗
       ptsTo (fb + 1296#64) .full
         (leBytes128 (word128OfBytesLE (mkgRaw88.drop 24) 0) ++
          leBytes128 (word128OfBytesLE (mkgRaw88.drop 40) 0)) ∗
       ptsToUninit (fb + 1328#64) 16 ∗ ptsToUninit (fb + 1344#64) 36 ∗
       ptsToUninit (fb + 1380#64) 44 ∗ CalleeSavedStackAt 1424#64 fb C.I.rb0 ∗
       (ptsTo (fb + 416#64) .full mkgRaw88 -∗ MessageKeyGenValOwn m.Block (fb + 416#64) .full (.seed C.T.mkg)) ∗
       SignalMessageParts m.Block C.I.smPtr C.I.dqSm C.I.sm C.I.smAddrs smPad7 ∗
       C.extNoSm np1 tp1 ∗ m.Heap pa4b sa4b)
      C.post := by
  intro fb
  obtain ⟨hpa4b, hsa4b, hpa_fin, hsa_fin⟩ := hhp4b
  have hcode := C.deps.code_td; have hfb16 := C.hfb16
  have v5e4 := C.deps.no_veneers 0x5e4; have v650 := C.deps.no_veneers 0x650
  have hstk_call : 262144 ≤ C.stkRem := C.B.stkCall
  have hsp : synProtocolOps.spqrRecvPhys =
      LibsignalBinary.Proofs.Spqr.PoolAlloc1a.SPQR_RECV_POOL_PHYS := rfl
  have hss : synProtocolOps.spqrRecvSlots =
      LibsignalBinary.Proofs.Spqr.PoolAlloc1a.SPQR_RECV_POOL_SLOTS := rfl
  dsimp only [SignalMessageParts, Ctx.extNoSm, TryDecryptExtNoSm, MkgSplit88At]
  forget_u (fb + 1296#64) 32; merge_seg (fb + 1296#64) [32, 16]
  sym_steps
  have hspqr_not_panic := C.T.hspqr_np
  have h248_nz := C.I.fb_add_nz (fb := fb) C.B.stkSz 248#64
  have h248_al := C.I.fb_add_mod8 (fb := fb) C.B.stkSz 248#64
  have h248_24 := C.I.fb_add_bound (fb := fb) C.B.stkSz 248#64 24
  have hsm_nz := C.I.hsm_nz; have hsm_al := C.I.hsm_al
  have hsm_24 : C.I.smPtr.toNat + 24 ≤ 2 ^ 64 := by omega
  have h1296_nz := C.I.fb_add_nz (fb := fb) C.B.stkSz 1296#64
  have h1296_al := C.I.fb_add_mod8 (fb := fb) C.B.stkSz 1296#64
  have h1296_30 := C.I.fb_add_bound (fb := fb) C.B.stkSz 1296#64 0x30
  have hpqr_len := C.T.hpqr_len; have hsm_pqr_le := C.I.hsm_pqr_le; have hpqr_val := C.T.hpqr_val
  have hpqr_term : synProtocolOps.spqrRecvTerminates C.T.tr1.pqrState C.I.sm.pqRatchet := C.T.hpqr_gr
  have hpa_spqr : synProtocolOps.spqrRecvPhys ≤ pa4b := by omega
  have hsa_spqr : synProtocolOps.spqrRecvSlots ≤ sa4b := by omega
  sym_call (C.deps.pext.spqr_recv_ok trivial (fb + 248#64) C.I.smPtr (fb + 1296#64) .full C.I.dqSm
    C.T.tr1.pqrState C.I.sm.pqRatchet pa4b sa4b)
  have hsimd := simdCsEq_step' hsimd5c hcs
  sym_open_inv as ⟨pa5a, sa5a, hpa5a, hsa5a⟩
  rw [C.T.hspqr']
  sep_rw [open_spqr_recv_ok m.Block (fb + 1296#64) (fb + 880#64) C.T.spqrOut
    (C.I.fb_add_bound (fb := fb) C.B.stkSz 880#64 24)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_open_inv as ⟨spqrCap, spqrPtr, optRaw24, hspqr_le, hspqr_c63, hspqr_nz, hspqr_bnd, hoptRaw24⟩
  sym_steps
  sym_branch hbr_spqr_err
  · exfalso; exact ofNat64_add_one_ne_zero hspqr_c63 (beq_iff_eq.mp hbr_spqr_err)
  sym_steps
  have hopt_p := pack_opt24_wand m.Block (fb + 880#64) C.T.spqrOut.key hoptRaw24
  have hmkg_p := pack_mkg88_wand m.Block (fb + 416#64) C.T.mkg hmkg88_len hmkg88_w0
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hopt_p hmkg_p
  refine reaches_apply_sub hopt_p (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub hmkg_p (by dsimp only [MkgSplit88At]; sep_frame; exact Entails.rfl) ?_
  forget_u (fb + 1296#64) 8; forget_u (fb + 1304#64) 16
  forget_u (fb + 1320#64) 16; forget_u (fb + 1336#64) 8
  merge_seg (fb + 1296#64) [8, 16, 16, 8, 36]
  have h416_al := C.I.fb_add_mod8 (fb := fb) C.B.stkSz 416#64
  have h416_88 := C.I.fb_add_bound (fb := fb) C.B.stkSz 416#64 88
  have h880_al := C.I.fb_add_mod8 (fb := fb) C.B.stkSz 880#64
  have h880_24 := C.I.fb_add_bound (fb := fb) C.B.stkSz 880#64 24
  have h1296_54 := C.I.fb_add_bound (fb := fb) C.B.stkSz 1296#64 0x54
  have hsalt := C.T.hsalt; have hmkg_k := C.T.hmkg_k; have hmkg_s := C.T.hmkg_s
  sym_call (C.deps.pext.mkg_generate_keys_ok trivial (fb + 416#64) (fb + 880#64) (fb + 1296#64)
    (.seed C.T.mkg) C.T.spqrOut.key C.T.salt pa5a sa5a)
  have hsimd := simdCsEq_step' hsimd hcs
  sym_open_inv as ⟨pa5b, sa5b, hpa5b, hsa5b⟩
  rw [bv64_1424_sub_128 fb]
  refine reaches_pack_sm m.Block C.I.smPtr C.I.dqSm C.I.sm C.I.smAddrs smPad7 hsm120 hsmPad7
    (by unfold SignalMessageParts; sep_frame; exact Entails.rfl) ?_
  forget_u (fb + 24#64) 8; forget_u (fb + 44#64) 4; merge_seg (fb + 40#64) [4, 4]
  forget_u (fb + 704#64) 16; forget_u (fb + 720#64) 16
  forget_u (fb + 992#64) 8; forget_u (fb + 1000#64) 8; forget_u (fb + 1008#64) 8
  forget_u (fb + 1120#64) 32; forget_u (fb + 1152#64) 32
  split_seg (fb + 416#64) [48, 40]
  merge_seg (fb + 464#64) [40, 200, 16, 16, 36, 108, 24, 88]
  merge_seg (fb + 992#64) [8, 8, 8]
  merge_seg (fb + 1016#64) [24, 24, 56, 32, 32, 112]
  sep_rw [(by unfold MessageKeysAt; exact Entails.rfl : MessageKeysAt (fb + 1296#64) .full C.T.mks ⊢ _)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_open_inv as ⟨_⟩
  sym_bind_regs rb5
  exact Reaches.mono_pre
    (by dsimp only [rb5, Ctx.ext, TryDecryptExt, TryDecryptExtNoSm]; sep_frame; try exact Entails.rfl)
    (stage5a_mac_aes C rb5 np1 spqrPtr tp1 spqrCap pa5b sa5b (by dsimp only [SimdCsEq, rb5]; exact hsimd)
      hspqr_le hspqr_c63 hspqr_nz hspqr_bnd ⟨by omega, by omega, by omega, by omega⟩)

private theorem stage4a_fmt_cmk (C : Ctx ctx m abortPre) (rb4 : MachineRegs)
    (np1 : BitVec 64) (tp1 : List (BitVec 8)) (pa4 sa4 : Nat)
    (hx24 : rb4.x24.truncate 8 = messageTypeByte .whisper)
    (hx28 : rb4.x28.truncate 32 = word32OfBytesLE (C.T.recvCkBs.drop 16) 0)
    (hsimd4 : SimdCsEq C.I.rb0 rb4)
    (hhp4 : C.I.hpOk
      (3 * synProtocolOps.callPhys + 2 * mallocPhysCost 32 + synProtocolOps.spqrRecvPhys +
        mallocPhysCost C.I.sm.ciphertext.length)
      (3 * synProtocolOps.callSlots + 2 * mallocSlotsCost 32 + synProtocolOps.spqrRecvSlots +
        mallocSlotsCost C.I.sm.ciphertext.length)
      pa4 sa4) :
    let fb := C.fb
    Reaches onExit (pl.atomAddr bug03TryDecryptAtom.id + 0x3ec#64)
      (ctx ∗
       regsOwn { rb4 with
         sp := fb, x29 := fb + 1424#64, x11 := fb + 720#64, x19 := C.I.sretPtr,
         x20 := fb + 336#64, x21 := C.I.statePtr, x22 := C.I.smPtr, x23 := fb + 1296#64,
         x25 := fb + 416#64 } ∗
       StackBelow fb C.stkRem ∗
       ptsToUninit fb 48 ∗ ptsToU64 (fb + 48#64) .full C.I.receiverPtr ∗
       ptsToU32 (fb + 56#64) .full C.I.sm.counter ∗ ptsToUninit (fb + 60#64) 4 ∗
       ptsToU64 (fb + 64#64) .full C.I.senderPtr ∗
       TripleRatchetOwnProto m.Block (fb + 72#64) .full C.T.tr1 C.T.rcChs1 ∗
       ptsToUninit (fb + 336#64) 368 ∗
       ptsToU128 (fb + 704#64) .full (word128OfBytesLE (C.T.recvCkBs.drop 20) 0) ∗
       ptsToU128 (fb + 720#64) .full (word128OfBytesLE C.T.recvCkBs 0) ∗
       ptsToUninit (fb + 736#64) 688 ∗ CalleeSavedStackAt 1424#64 fb C.I.rb0 ∗
       C.ext np1 tp1 ∗ m.Heap pa4 sa4)
      C.post := by
  intro fb
  obtain ⟨hpa4, hsa4, hpa_fin, hsa_fin⟩ := hhp4
  have hcode := C.deps.code_td; have hfb16 := C.hfb16
  have v438 := C.deps.no_veneers 0x438; have v46c := C.deps.no_veneers 0x46c
  have v5c8 := C.deps.no_veneers 0x5c8
  have hstk_call : 262144 ≤ C.stkRem := C.B.stkCall
  have hstk_free : m.freeStackNeed ≤ C.stkRem := C.B.stkFree
  have hstk_cmk := C.B.stkCmk
  have hcp : synProtocolOps.callPhys = 5500000 := rfl
  have hcs_o : synProtocolOps.callSlots = 896 := rfl
  dsimp only [Ctx.ext, TryDecryptExt, TryDecryptExtNoSm]
  split_seg (fb + 736#64) [16, 4, 16, 108, 16, 8, 88, 8, 8, 8, 24, 8, 8, 8, 56, 32, 32, 112, 32, 16, 36, 44]
  sym_steps
  have hvt_or : pl.atomAddr bug03FmtVtId = pl.atomAddr lanon_0e93aae8a0e82aa84a1b3de7af9ca450_161Atom.id ∨
      pl.atomAddr bug03FmtVtId = pl.atomAddr LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_115Atom.id :=
    Or.inl C.deps.vt_fmt
  have h1040_al := C.I.fb_add_mod8 (fb := fb) C.B.stkSz 1040#64
  have h1040_24 := C.I.fb_add_bound (fb := fb) C.B.stkSz 1040#64 24
  have h992_al := C.I.fb_add_mod8 (fb := fb) C.B.stkSz 992#64
  have h992_24 := C.I.fb_add_bound (fb := fb) C.B.stkSz 992#64 24
  have hsname_le := C.I.hsname_le
  have hpa4_c : 5500000 ≤ pa4 := by omega
  have hsa4_c : 896 ≤ sa4 := by omega
  sym_call (C.deps.fmt_ok C.I.senderPtr (fb + 1040#64) (fb + 992#64)
    (pl.atomAddr bug03FmtVtId) C.I.dqS C.I.senderName C.I.senderDev32 pa4 sa4)
  have hsimd := simdCsEq_step' hsimd4 hcs
  sym_open_inv as ⟨pa4a, sa4a, fmtBytes, hfmt_ret0, hpa4a, hsa4a⟩
  have hck736 := pack_chainKeyAt_36 (fb + 736#64) C.T.recvCk (C.I.fb_add_bound (fb := fb) C.B.stkSz 736#64 36)
  simp only [BitVec.add_assoc, BitVec.reduceAdd, ← hx28] at hck736
  refine reaches_apply_sub hck736 (by sep_frame; exact Entails.rfl) ?_
  sep_rw [expose_vecU8_for_borrow m.Block (fb + 992#64) fmtBytes]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_open_inv as ⟨fmtCap, fmtPtr, hfmt_le, hfmt_c63, hfmt_nz, hfmt_bnd, hfmt_l63, hfmt_lbnd⟩
  sep_rw [(by unfold TripleRatchetOwnProto; exact Entails.rfl :
      TripleRatchetOwnProto m.Block (fb + 72#64) .full C.T.tr1 C.T.rcChs1 ⊢ _)]
  sym_open_inv as ⟨_⟩
  sep_rw [(by unfold SignalMessageOwn; exact Entails.rfl :
      SignalMessageOwn m.Block C.I.smPtr C.I.dqSm C.I.sm C.I.smAddrs ⊢ _)]
  sym_open_inv as ⟨smPad7, hsm120, hsmPad7⟩
  split_seg fb [16, 8, 16, 4, 4]; split_seg (fb + 336#64) [80, 88, 200]
  sym_branch hbr_fmt
  · exfalso; simp [hfmt_ret0] at hbr_fmt
  sym_steps
  have h416_al := C.I.fb_add_mod8 (fb := fb) C.B.stkSz 416#64
  have h416_58 := C.I.fb_add_bound (fb := fb) C.B.stkSz 416#64 0x58
  have hmaxj64 : C.T.tr1.ratchet.maxForwardJumps < 2 ^ 64 := by
    change C.T.tr.ratchet.maxForwardJumps < 2 ^ 64; have := C.T.hmaxj; omega
  have hidx_ne_all1 : C.T.recvCk.index ≠ BitVec.allOnes 32 := by rw [C.T.hrecv_idx0]; decide
  have hpa4a_cmk : 2 * mallocPhysCost 32 ≤ pa4a := by omega
  have hsa4a_cmk : 2 * mallocSlotsCost 32 ≤ sa4a := by omega
  have hctr_eq : (BitVec.zeroExtend 64 C.I.sm.counter).truncate 32 = C.T.recvCk.index := by
    rw [C.T.hctr0, C.T.hrecv_idx0]; rfl
  have hsm_ctr_idx : C.I.sm.counter = C.T.recvCk.index := C.T.hctr0.trans C.T.hrecv_idx0.symm
  have hmatch1 := C.T.hmatch1; have hfind1 := C.T.hfind1; have hci1 := C.T.hci1
  sym_call (C.deps.consume_mk_proto (fb + 416#64) (fb + 72#64) (C.I.smPtr + 0x38#64) (fb + 736#64)
    fmtPtr C.I.dqSm .full C.T.tr1.ratchet C.T.rcChs1 C.I.sm.senderRatchetKey C.T.recvCk .whisper fmtBytes
    C.T.tr.ratchet.receiverChains.length C.T.ch0 pa4a sa4a C.stkRem C.B.stkCmk)
  have hsimd := simdCsEq_step' hsimd hcs
  sep_rw [open_cmk_ok_split88 m.Block (fb + 416#64) C.T.mkg]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_open_inv as ⟨mkgRaw88, hmkg88_len, hmkg88_w0⟩
  dsimp only [MkgSplit88At]
  forget_u (fb + 56#64) 4
  refine reaches_merge_uninit (fb + 56#64) 4 4 (by decide) (by sep_frame; exact Entails.rfl) ?_
  sym_steps
  have h24_pair := ptsTo_pair64_eq (fb + 24#64) .full
    (word64OfBytesLE (mkgRaw88.drop 16) 0) (word64OfBytesLE (mkgRaw88.drop 8) 0)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h24_pair
  refine reaches_apply_sub (Entails.of_eq h24_pair) (by sep_frame; exact Entails.rfl) ?_
  sym_branch hcbz_fmt
  · have h0 := cbz_ofNat64_eq_zero hfmt_c63 hcbz_fmt
    refine reaches_elim_vecU8_zero m.Block fmtPtr fmtBytes fmtCap h0 hfmt_le
      (by sep_frame; exact Entails.rfl) ?_
    sym_bind_regs rb5c
    exact Reaches.mono_pre
      (by dsimp only [rb5c, SignalMessageParts, Ctx.extNoSm, TryDecryptExtNoSm, MkgSplit88At]
          simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; try exact Entails.rfl)
      (stage4b_spqr_mkg C rb5c np1 fmtPtr tp1 fmtBytes mkgRaw88 smPad7 (rb4.x24.truncate 32) fmtCap
        (pa4a - 2 * mallocPhysCost 32) (sa4a - 2 * mallocSlotsCost 32)
        (by dsimp only [SimdCsEq, rb5c]; exact hsimd) hsm120 hsmPad7 hmkg88_len hmkg88_w0
        ⟨by omega, by omega, by omega, by omega⟩)
  · have hne : fmtCap ≠ 0 := fun h0 => by subst h0; simp at hcbz_fmt
    refine reaches_prep_free_optBuf m.Block fmtPtr fmtBytes fmtCap hne hfmt_le hfmt_c63
      (by sep_frame; exact Entails.rfl) ?_
    sym_steps
    sym_call (dealloc_no_refund_in_rt_ctx m fmtPtr fmtCap
      (pa4a - 2 * mallocPhysCost 32) (sa4a - 2 * mallocSlotsCost 32) C.deps.rt_pl C.deps.rt_ctx C.deps.m_ctx)
    have hsimd := simdCsEq_step' hsimd hcs; sym_bind_regs rb5c
    exact Reaches.mono_pre
      (by dsimp only [rb5c, SignalMessageParts, Ctx.extNoSm, TryDecryptExtNoSm, MkgSplit88At]
          simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; try exact Entails.rfl)
      (stage4b_spqr_mkg C rb5c np1 fmtPtr tp1 fmtBytes mkgRaw88 smPad7 (rb4.x24.truncate 32) fmtCap
        (pa4a - 2 * mallocPhysCost 32) (sa4a - 2 * mallocSlotsCost 32)
        (by dsimp only [SimdCsEq, rb5c]; exact hsimd) hsm120 hsmPad7 hmkg88_len hmkg88_w0
        ⟨by omega, by omega, by omega, by omega⟩)

/-! ## 4. Stage 3c (`0xba4 → 0x3ec`), Stage 3b (`0xadc → 0xba4`), Stage 3a (`0x8c0 → 0xadc`) -/

private theorem stage3c_push_pack (C : Ctx ctx m abortPre) (rbba : MachineRegs)
    (np1 rcBuf' pkTmpPtr pkVecPtr skTmpPtr skVecPtr : BitVec 64) (tp1 trPad4 : List (BitVec 8))
    (rcCap' skTmpCap paG saG : Nat)
    (hx28 : rbba.x28.truncate 32 = word32OfBytesLE (C.T.recvCkBs.drop 16) 0)
    (hsimd_b : SimdCsEq C.I.rb0 rbba) (htrPad4 : trPad4.length = 4)
    (hrc_lt' : C.T.rcChs0.length + 1 ≤ rcCap') (hrc_c63' : rcCap' < 2 ^ 63)
    (hrc_104c63' : 104 * rcCap' < 2 ^ 63) (hrc_nz' : rcBuf' ≠ 0#64)
    (hrc_al' : rcBuf'.toNat % 8 = 0) (hrc_bnd' : rcBuf'.toNat + 104 * rcCap' ≤ 2 ^ 64)
    (hpkTmp_nz : pkTmpPtr ≠ 0#64) (hpkVec_nz : pkVecPtr ≠ 0#64) (hpkVec_bnd : pkVecPtr.toNat + 33 ≤ 2 ^ 64)
    (hsk_le : 32 ≤ skTmpCap) (hsk_c63 : skTmpCap < 2 ^ 63) (hskTmp_nz : skTmpPtr ≠ 0#64)
    (hskVec_nz : skVecPtr ≠ 0#64) (hskVec_bnd : skVecPtr.toNat + 32 ≤ 2 ^ 64)
    (hhpG : C.I.hpOk
      (3 * synProtocolOps.callPhys + 2 * mallocPhysCost 32 + synProtocolOps.spqrRecvPhys +
        mallocPhysCost C.I.sm.ciphertext.length)
      (3 * synProtocolOps.callSlots + 2 * mallocSlotsCost 32 + synProtocolOps.spqrRecvSlots +
        mallocSlotsCost C.I.sm.ciphertext.length)
      paG saG) :
    let fb := C.fb
    Reaches onExit (pl.atomAddr bug03TryDecryptAtom.id + 0xba4#64)
      (ctx ∗
       regsOwn { rbba with
         sp := fb, x29 := fb + 1424#64, x19 := C.I.sretPtr, x20 := fb + 336#64,
         x21 := C.I.statePtr, x22 := C.I.smPtr, x23 := fb + 1296#64,
         x24 := BitVec.ofNat 64 C.T.rcChs0.length, x25 := fb + 416#64, x26 := 33#64, x27 := 32#64 } ∗
       StackBelow fb C.stkRem ∗ C.hdr3 skVecPtr skTmpPtr pkVecPtr pkTmpPtr ∗
       ptsToU64 (fb + 72#64) .full (BitVec.ofNat 64 rcCap') ∗
       ptsToU64 (fb + 80#64) .full rcBuf' ∗
       ptsToU64 (fb + 88#64) .full (BitVec.ofNat 64 C.T.rcChs0.length) ∗
       ProtoChainSliceOwn m.Block rcBuf' .full C.T.rcChs0 ∗
       ptsToUninit (rcBuf' + BitVec.ofNat 64 (104 * C.T.rcChs0.length))
         (104 * rcCap' - 104 * C.T.rcChs0.length) ∗ m.Block rcBuf' (104 * rcCap') ∗
       C.trTail3 trPad4 ∗ ptsToUninit (fb + 336#64) 80 ∗
       OptProtoChainKeyOwn m.Block (fb + 416#64) .full (some (.ofChainKey C.T.recvCk)) ∗
       C.scratch3 skTmpCap skTmpPtr ∗ CalleeSavedStackAt 1424#64 fb C.I.rb0 ∗
       C.pkSkBufs pkTmpPtr pkVecPtr skTmpPtr skVecPtr skTmpCap ∗
       C.ext np1 tp1 ∗ m.Heap paG saG)
      C.post := by
  intro fb
  have hcode := C.deps.code_td; have hfb16 := C.hfb16
  have vbf8 := C.deps.no_veneers 0xbf8; have vc0c := C.deps.no_veneers 0xc0c
  have hstk_free : m.freeStackNeed ≤ C.stkRem := C.B.stkFree
  dsimp only [Ctx.hdr3, Ctx.trTail3, Ctx.scratch3, Ctx.pkSkBufs]
  set dst := rcBuf' + BitVec.ofNat 64 (104 * C.T.rcChs0.length)
  have hdst_104 : dst.toNat + 104 ≤ 2 ^ 64 := by
    dsimp only [dst]; rw [BitVec.toNat_add, ofNat64_toNat (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  rw [split_protoChain_slot rcBuf' C.T.rcChs0.length rcCap' hrc_lt' hrc_104c63']
  split_seg dst [16, 16, 16, 16, 8, 16, 16]
  sep_rw [reloc_optChainKey m.Block .full (some (.ofChainKey C.T.recvCk)) (fb + 416#64) (dst + 72#64)
    (bv64_add_bound hdst_104 (by decide) (by decide))]
  sym_open_inv as ⟨ckPbRaw32, hckPb32⟩
  rw [ptsTo_split32_2Q (fb + 416#64) .full ckPbRaw32 hckPb32]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_steps to 0xba8; sym_steps to 0xbb0
  rw [show rcBuf' + BitVec.ofNat 64 C.T.rcChs0.length * BitVec.zeroExtend 64 (BitVec.truncate 32 104#64) = dst from
      madd_104_zext C.T.rcChs0.length rcBuf' (by omega)]
  sym_steps
  rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 8#64) = 8#64 by decide,
      ptsTo_pair64_eq dst .full 33#64 pkVecPtr, ptsTo_pair64_eq (dst + 16#64) .full 33#64 32#64,
      ptsTo_pair64_eq (dst + 32#64) .full skVecPtr 32#64, ptsTo_pair64_eq (dst + 48#64) .full 0#64 8#64]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hsk32 : C.T.skBs.length = 32 := C.T.oldSc.ratchetKey.privateKey.bytes.toList_length
  have hpk33 : C.I.sm.senderRatchetKey.serialize.length = 33 := by
    simp [PublicKey.serialize, C.I.sm.senderRatchetKey.bytes.toList_length]
  sym_branch hcbz_sk
  · exfalso; exact (by omega : skTmpCap ≠ 0) (cbz_ofNat64_eq_zero hsk_c63 hcbz_sk)
  sym_steps
  refine reaches_forget_ptsTo skTmpPtr 32 (by sep_frame; exact Entails.rfl) hsk32 ?_
  refine reaches_merge_uninit skTmpPtr 32 (skTmpCap - 32) (by omega) (by sep_frame; exact Entails.rfl) ?_
  rw [Nat.add_sub_of_le hsk_le]
  sym_call (dealloc_no_refund_in_rt_ctx m skTmpPtr skTmpCap paG saG C.deps.rt_pl C.deps.rt_ctx C.deps.m_ctx)
  have hsimd_b := simdCsEq_step' hsimd_b hcs
  sym_steps
  refine reaches_forget_ptsTo pkTmpPtr 33 (by sep_frame; exact Entails.rfl) hpk33 ?_
  sym_call (dealloc_no_refund_in_rt_ctx m pkTmpPtr 33 paG saG C.deps.rt_pl C.deps.rt_ctx C.deps.m_ctx)
  have hsimd_b := simdCsEq_step' hsimd_b hcs
  sym_steps
  sym_branch hbr_lt6
  swap
  · exfalso; rw [decide_eq_false_iff_not, BitVec.lt_def] at hbr_lt6
    exact hbr_lt6 (len_add1_lt6 (by have := C.T.hlen_le; simp [List.length_map]; omega))
  have hsk_own : (ptsToU64 (dst + 24#64) .full 32#64 ∗ ptsToU64 (dst + 32#64) .full skVecPtr ∗
      ptsToU64 (dst + 40#64) .full 32#64 ∗ ptsTo skVecPtr .full C.T.skBs ∗ m.Block skVecPtr 32) ⊢
      RustVecU8Own m.Block (dst + 24#64) .full C.T.skBs := by
    have h := rustVecU8Own_fresh m.Block (dst + 24#64) skVecPtr C.T.skBs
      (bv64_add_bound hdst_104 (by decide) (by decide)) (by rw [hsk32]; decide)
      (by rw [hsk32]; decide) hskVec_nz (by rw [hsk32]; exact hskVec_bnd)
    simp only [BitVec.add_assoc, BitVec.reduceAdd, hsk32] at h; exact h
  have hvec_rc1 := pack_vecProtoChain_append_slot m.Block (fb + 72#64) rcBuf' pkVecPtr rcCap'
    C.T.rcChs0 C.I.sm.senderRatchetKey C.T.skBs C.T.recvCk ckPbRaw32 _ hsk_own
    (C.I.fb_add_bound (fb := fb) C.B.stkSz 72#64 24) hrc_lt' hrc_c63' hrc_104c63' hrc_nz' hrc_al' hrc_bnd'
    hpkVec_nz hpkVec_bnd hckPb32
  dsimp only at hvec_rc1
  rw [show fb + 72#64 + 8#64 = fb + 80#64 by bv_omega,
      show fb + 72#64 + 16#64 = fb + 88#64 by bv_omega] at hvec_rc1
  refine reaches_apply_sub hvec_rc1 (by sep_frame; exact Entails.rfl) ?_
  forget_u (fb + 416#64) 16; forget_u (fb + 432#64) 16; merge_seg (fb + 416#64) [16, 16]
  refine reaches_forget_ptsTo (fb + 100#64) 32 (by sep_frame; exact Entails.rfl) C.T.oldSc.ratchetKey.publicKey.bytes.toList_length ?_
  refine reaches_forget_ptsTo (fb + 132#64) 32 (by sep_frame; exact Entails.rfl) hsk32 ?_
  forget_u (fb + 164#64) 32; forget_u (fb + 196#64) 4; merge_seg (fb + 100#64) [32, 32, 32, 4]
  split_seg (fb + 100#64) [16, 16, 16, 16, 16, 4, 16]
  split_seg (fb + 1104#64) [16, 32, 32, 16, 32]; split_seg (fb + 448#64) [256, 16, 16, 192]
  have hnpub_p := (ptsTo_pair128_rev_eq (fb + 1040#64) C.T.newPub.bytes.toList_length).symm
  have hnpriv_p := (ptsTo_pair128_rev_eq (fb + 1072#64) C.T.newPriv.bytes.toList_length).symm
  refine reaches_apply_sub (Entails.of_eq hnpub_p) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub (Entails.of_eq hnpriv_p) (by sep_frame; exact Entails.rfl) ?_
  sym_steps to 0x3ec
  have hsc_p := pack_optSenderChain_from_words (fb + 96#64) C.T.newPub C.T.newPriv C.T.sendCk
    (C.I.fb_add_bound (fb := fb) C.B.stkSz 96#64 104)
  have hrk2_p := pack_rk32_4_8_16_4 (fb + 200#64) C.T.rk2Bs C.T.hrk2_32
  have htr1_p := pack_tripleRatchetProto_full m.Block (fb + 72#64) C.T.tr1 C.T.rcChs1 trPad4
    (C.I.fb_add_bound (fb := fb) C.B.stkSz 72#64 264) htrPad4
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hsc_p hrk2_p htr1_p
  refine reaches_apply_sub hsc_p (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub (Entails.of_eq hrk2_p) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub htr1_p (by sep_frame; exact Entails.rfl) ?_
  forget_u fb 8; forget_u (fb + 12#64) 4; forget_u (fb + 16#64) 8
  forget_u (fb + 24#64) 8; forget_u (fb + 32#64) 8; forget_u (fb + 44#64) 4
  merge_seg fb [8, 4, 4, 8, 8, 8, 4, 4]; merge_seg (fb + 336#64) [80, 32, 256]
  sep_rw [(by unfold PrivateKeyAt; exact Entails.rfl : PrivateKeyAt (fb + 928#64) .full C.T.oldSc.ratchetKey.privateKey ⊢ _)]
  sym_open_inv as ⟨_⟩
  rw [chainKeyAt_eq_ptsTo36 (fb + 992#64) .full C.T.recvCk]; sym_open_inv as ⟨_⟩
  refine reaches_forget_ptsTo (fb + 928#64) 32 (by sep_frame; exact Entails.rfl) hsk32 ?_
  forget_u (fb + 992#64) 36; forget_u (fb + 1040#64) 32; forget_u (fb + 1072#64) 32
  forget_u (fb + 1120#64) 32; forget_u (fb + 1152#64) 32; forget_u (fb + 1184#64) 16
  forget_u (fb + 1232#64) 32; forget_u (fb + 1264#64) 32
  forget_u (fb + 1296#64) 8; forget_u (fb + 1304#64) 8; forget_u (fb + 1312#64) 8
  merge_seg (fb + 1040#64) [32, 32, 16, 32, 32, 16, 32]
  merge_seg (fb + 1232#64) [32, 32, 8, 8, 8, 104]
  merge_seg (fb + 736#64) [192, 32, 32, 36, 12, 192, 192]
  sym_bind_regs rb4
  exact Reaches.mono_pre (by dsimp only [rb4]; sep_frame; try exact Entails.rfl)
    (stage4a_fmt_cmk C rb4 np1 tp1 paG saG (by dsimp only [rb4]; exact C.I.msg_mt32)
      (by dsimp only [rb4]; exact hx28) (by dsimp only [SimdCsEq, rb4]; exact hsimd_b) hhpG)

private theorem stage3b_pb_grow (C : Ctx ctx m abortPre) (rb3b : MachineRegs)
    (np1 pkTmpPtr pkVecPtr skTmpPtr skVecPtr : BitVec 64) (tp1 trPad4 : List (BitVec 8))
    (skTmpCap pa3b sa3b : Nat)
    (hx28 : rb3b.x28.truncate 32 = word32OfBytesLE (C.T.recvCkBs.drop 16) 0)
    (hsimd : SimdCsEq C.I.rb0 rb3b) (htrPad4 : trPad4.length = 4)
    (hpkTmp_nz : pkTmpPtr ≠ 0#64) (hpkVec_nz : pkVecPtr ≠ 0#64) (hpkVec_bnd : pkVecPtr.toNat + 33 ≤ 2 ^ 64)
    (hsk_le : 32 ≤ skTmpCap) (hsk_c63 : skTmpCap < 2 ^ 63) (hskTmp_nz : skTmpPtr ≠ 0#64)
    (hskVec_nz : skVecPtr ≠ 0#64) (hskVec_bnd : skVecPtr.toNat + 32 ≤ 2 ^ 64)
    (hhp3b : C.I.hpOk
      (4 * synProtocolOps.callPhys + synProtocolOps.spqrRecvPhys +
        3 * mallocPhysCost 32 + mallocPhysCost C.I.sm.ciphertext.length)
      (4 * synProtocolOps.callSlots + synProtocolOps.spqrRecvSlots +
        3 * mallocSlotsCost 32 + mallocSlotsCost C.I.sm.ciphertext.length)
      pa3b sa3b) :
    let fb := C.fb
    Reaches onExit (pl.atomAddr bug03TryDecryptAtom.id + 0xadc#64)
      (ctx ∗
       regsOwn { rb3b with
         sp := fb, x29 := fb + 1424#64, x19 := C.I.sretPtr, x20 := fb + 336#64,
         x21 := C.I.statePtr, x22 := C.I.smPtr, x23 := fb + 1296#64,
         x25 := fb + 416#64, x26 := 33#64, x27 := 32#64 } ∗
       StackBelow fb C.stkRem ∗ C.hdr3 skVecPtr skTmpPtr pkVecPtr pkTmpPtr ∗
       VecProtoChainOwn m.Block (fb + 72#64) .full C.T.rcChs0 ∗
       C.trTail3 trPad4 ∗ ptsToUninit (fb + 336#64) 80 ∗ ptsToUninit (fb + 416#64) 32 ∗
       C.scratch3 skTmpCap skTmpPtr ∗ CalleeSavedStackAt 1424#64 fb C.I.rb0 ∗
       C.pkSkBufs pkTmpPtr pkVecPtr skTmpPtr skVecPtr skTmpCap ∗
       C.ext np1 tp1 ∗ m.Heap pa3b sa3b)
      C.post := by
  intro fb
  obtain ⟨hpa3b, hsa3b, hpa_fin, hsa_fin⟩ := hhp3b
  have hcode := C.deps.code_td; have hfb16 := C.hfb16
  have vb88 := C.deps.no_veneers 0xb88; have vba0 := C.deps.no_veneers 0xba0
  have hstk_call : 262144 ≤ C.stkRem := C.B.stkCall
  have hstk_m48 := C.B.stkM48
  have hcp : synProtocolOps.callPhys = 5500000 := rfl
  have hcs_o : synProtocolOps.callSlots = 896 := rfl
  dsimp only [Ctx.scratch3]
  sym_steps
  have h416_al := C.I.fb_add_mod8 (fb := fb) C.B.stkSz 416#64
  have h416_32 := C.I.fb_add_bound (fb := fb) C.B.stkSz 416#64 32
  have hpa3_32c : mallocPhysCost 32 ≤ pa3b := by omega
  have hsa3_32c : mallocSlotsCost 32 ≤ sa3b := by omega
  sym_call (C.deps.pext.chain_key_to_pb_ok (fb + 416#64) (fb + 992#64) .full C.T.recvCk pa3b sa3b)
  have hsimd := simdCsEq_step' hsimd hcs
  have hrc0_len : C.T.rcChs0.length = C.T.tr.ratchet.receiverChains.length := List.length_map _
  have hlen_le := C.T.hlen_le
  sep_rw [(by unfold VecProtoChainOwn; exact Entails.rfl :
      VecProtoChainOwn m.Block (fb + 72#64) .full C.T.rcChs0 ⊢ _)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, ↓reduceIte]
  sym_open_inv as ⟨rcCap, rcBuf, _, hrc_le, hrc_c63, hrc_104c63, hrc_nz, hrc_al, hrc_bnd⟩
  sym_steps
  sym_branch hgrow
  · have hne : C.T.rcChs0.length ≠ rcCap := fun heq => by simp [heq] at hgrow
    have hcap_ne0 : rcCap ≠ 0 := by omega
    simp only [hcap_ne0, ↓reduceIte,
      show 104 * (rcCap - C.T.rcChs0.length) = 104 * rcCap - 104 * C.T.rcChs0.length by omega]
    sym_bind_regs rbba
    exact Reaches.mono_pre (by dsimp only [rbba, Ctx.scratch3]; sep_frame; try exact Entails.rfl)
      (stage3c_push_pack C rbba np1 rcBuf pkTmpPtr pkVecPtr skTmpPtr skVecPtr
        tp1 trPad4 rcCap skTmpCap (pa3b - mallocPhysCost 32) (sa3b - mallocSlotsCost 32)
        (by dsimp only [rbba]; exact hx28) (by dsimp only [SimdCsEq, rbba]; exact hsimd)
        htrPad4 (by omega) hrc_c63 hrc_104c63 hrc_nz hrc_al hrc_bnd hpkTmp_nz hpkVec_nz hpkVec_bnd
        hsk_le hsk_c63 hskTmp_nz hskVec_nz hskVec_bnd ⟨by omega, by omega, by omega, by omega⟩)
  · have heq := bne_ofNat64_eq (by omega) hrc_c63 hgrow
    have h72_al := C.I.fb_add_mod8 (fb := fb) C.B.stkSz 72#64
    have h72_16 := C.I.fb_add_bound (fb := fb) C.B.stkSz 72#64 16
    have hpa_g : 5500000 ≤ pa3b - mallocPhysCost 32 := by omega
    have hsa_g : 896 ≤ sa3b - mallocSlotsCost 32 := by omega
    sep_rw [expose_protoChainSlice_for_grow m.Block rcBuf rcCap C.T.rcChs0 hrc_le hrc_104c63]
    sym_open_inv as ⟨usedBs, B_used, hused_len, hpack_used⟩
    sym_steps
    sym_call (C.deps.pext.grow_one_chain_ok (fb + 72#64) rcBuf rcCap usedBs
      (pa3b - mallocPhysCost 32) (sa3b - mallocSlotsCost 32) (by omega))
    have hsimd := simdCsEq_step' hsimd hcs
    sym_open_inv as ⟨newCap, newBuf, paG, saG, hnc_gt, hnc63, hnc104, hnb_nz, hnb_al, hnb_bnd, hpaG, hsaG⟩
    refine reaches_apply_sub (hpack_used newBuf (by omega)) (by sep_frame; exact Entails.rfl) ?_
    rw [hused_len]; sym_bind_regs rbba
    exact Reaches.mono_pre (by dsimp only [rbba, Ctx.scratch3]; sep_frame; try exact Entails.rfl)
      (stage3c_push_pack C rbba np1 newBuf pkTmpPtr pkVecPtr skTmpPtr skVecPtr
        tp1 trPad4 newCap skTmpCap paG saG (by dsimp only [rbba]; exact hx28)
        (by dsimp only [SimdCsEq, rbba]; exact hsimd)
        htrPad4 (by omega) hnc63 hnc104 hnb_nz hnb_al hnb_bnd hpkTmp_nz hpkVec_nz hpkVec_bnd
        hsk_le hsk_c63 hskTmp_nz hskVec_nz hskVec_bnd ⟨by omega, by omega, by omega, by omega⟩)

private theorem stage3a_ser (C : Ctx ctx m abortPre) (rb3 : MachineRegs)
    (np1 : BitVec 64) (tp1 trPad4 : List (BitVec 8)) (pa3 sa3 : Nat)
    (hx28 : rb3.x28.truncate 32 = word32OfBytesLE (C.T.recvCkBs.drop 16) 0)
    (hsimd3 : SimdCsEq C.I.rb0 rb3) (htrPad4 : trPad4.length = 4)
    (hhp3 : C.I.hpOk
      (4 * synProtocolOps.callPhys + synProtocolOps.spqrRecvPhys +
        2 * mallocPhysCost 33 + 5 * mallocPhysCost 32 + mallocPhysCost C.I.sm.ciphertext.length)
      (4 * synProtocolOps.callSlots + synProtocolOps.spqrRecvSlots +
        2 * mallocSlotsCost 33 + 5 * mallocSlotsCost 32 + mallocSlotsCost C.I.sm.ciphertext.length)
      pa3 sa3) :
    let fb := C.fb
    Reaches onExit (pl.atomAddr bug03TryDecryptAtom.id + 0x8c0#64)
      (ctx ∗
       regsOwn { rb3 with
         sp := fb, x29 := fb + 1424#64, x19 := C.I.sretPtr, x20 := fb + 336#64,
         x21 := C.I.statePtr, x22 := C.I.smPtr, x23 := fb + 1296#64, x25 := fb + 416#64,
         x26 := fb + 992#64, x27 := fb + 72#64 } ∗
       StackBelow fb C.stkRem ∗ C.hdr2 ∗
       VecProtoChainOwn m.Block (fb + 72#64) .full C.T.rcChs0 ∗
       OptSenderChainAt (fb + 96#64) .full (some C.T.oldSc) ∗ ptsToUninit (fb + 200#64) 32 ∗
       ptsToU64 (fb + 232#64) .full (BitVec.ofNat 64 C.T.tr.ratchet.maxForwardJumps) ∗
       ptsToU32 (fb + 240#64) .full C.T.tr.ratchet.previousCounter ∗ ptsTo (fb + 244#64) .full trPad4 ∗
       RustVecU8Own m.Block (fb + 248#64) .full C.T.tr.pqrState ∗
       IdentityKeyAt (fb + 272#64) .full C.T.tr.localIdentityKey ∗
       IdentityKeyAt (fb + 304#64) .full C.T.tr.remoteIdentityKey ∗
       ptsToUninit (fb + 336#64) 80 ∗
       CreateChainResultOwn m.Block (fb + 416#64) .full (.ok (C.T.rk2Bs, C.T.sendCk)) ∗
       ptsToUninit (fb + 488#64) 440 ∗
       PrivateKeyAt (fb + 928#64) .full C.T.oldSc.ratchetKey.privateKey ∗
       ptsToUninit (fb + 960#64) 32 ∗ ChainKeyAt (fb + 992#64) .full C.T.recvCk ∗
       ptsToUninit (fb + 1028#64) 12 ∗
       ptsTo (fb + 1040#64) .full C.T.newPub.bytes.toList ∗
       ptsTo (fb + 1072#64) .full C.T.newPriv.bytes.toList ∗ ptsToUninit (fb + 1104#64) 128 ∗
       ptsTo (fb + 1232#64) .full
         (leBytes128 (word128OfBytesLE (C.T.recvCkBs.drop 20) 0) ++
          leBytes128 (word128OfBytesLE C.T.recvCkBs 0)) ∗
       ptsToUninit (fb + 1264#64) 160 ∗ CalleeSavedStackAt 1424#64 fb C.I.rb0 ∗
       C.ext np1 tp1 ∗ m.Heap pa3 sa3)
      C.post := by
  intro fb
  obtain ⟨hpa3, hsa3, hpa_fin, hsa_fin⟩ := hhp3
  have hcode := C.deps.code_td; have hfb16 := C.hfb16
  have v908 := C.deps.no_veneers 0x908; have v9f4 := C.deps.no_veneers 0x9f4
  have va04 := C.deps.no_veneers 0xa04; have va18 := C.deps.no_veneers 0xa18
  have va88 := C.deps.no_veneers 0xa88; have vab4 := C.deps.no_veneers 0xab4
  have vac0 := C.deps.no_veneers 0xac0; have vad8 := C.deps.no_veneers 0xad8
  have hstk_m32 := C.B.stkM32; have hstk_malloc := C.B.stkMalloc; have hstk_80 := C.B.stk80
  dsimp only [Ctx.hdr2, Ctx.ext, TryDecryptExt]
  sep_rw [(by unfold OptSenderChainAt KeyPairAt ChainKeyAt; exact Entails.rfl :
      OptSenderChainAt (fb + 96#64) .full (some C.T.oldSc) ⊢ _)]
  sep_rw [open_c1_split m.Block (fb + 416#64) C.T.rk2Bs C.T.sendCk]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_open_inv as ⟨_, _, _, _, _, _⟩
  sep_rw [(by unfold SignalMessageOwn; exact Entails.rfl :
      SignalMessageOwn m.Block C.I.smPtr C.I.dqSm C.I.sm C.I.smAddrs ⊢ _)]
  sym_open_inv as ⟨smPad7, hsm120, hsmPad7⟩
  split_seg (fb + 200#64) [4, 8, 16, 4]; split_seg (fb + 1264#64) [32, 24, 104]
  sym_steps
  have hpa3_33 : mallocPhysCost 33 ≤ pa3 := by omega
  have hsa3_33 : mallocSlotsCost 33 ≤ sa3 := by omega
  sym_call (C.deps.pext.public_key_serialize_ok (C.I.smPtr + 0x38#64) C.I.dqSm C.I.sm.senderRatchetKey pa3 sa3)
  have hsimd := simdCsEq_step' hsimd3 hcs
  sep_rw [open_pk_ser_33 m.Block rb_ret.x0 rb_ret.x1 C.I.sm.senderRatchetKey]
  sym_open_inv as ⟨hpkTmp_nz, _, hpkLen_eq, hpk33⟩
  rw [hpkLen_eq]; set pkTmpPtr := rb_ret.x0
  split_seg fb [8, 4, 4, 8, 8, 8, 4]
  sym_steps
  sym_call (rust_no_alloc_shim_in_runtime_ctx C.deps.rt_pl C.deps.rt_ctx)
  have hsimd := simdCsEq_step' hsimd hcs
  sym_steps
  have hpa3_33b : mallocPhysCost (33#64 : BitVec 64).toNat ≤ pa3 - mallocPhysCost 33 := by
    change mallocPhysCost 33 ≤ pa3 - mallocPhysCost 33; omega
  have hsa3_33b : mallocSlotsCost (33#64 : BitVec 64).toNat ≤ sa3 - mallocSlotsCost 33 := by
    change mallocSlotsCost 33 ≤ sa3 - mallocSlotsCost 33; omega
  sym_call (rust_alloc_in_runtime_ctx m (pa3 - mallocPhysCost 33) (sa3 - mallocSlotsCost 33)
    C.deps.rt_pl C.deps.rt_ctx C.deps.m_ctx)
  have hsimd := simdCsEq_step' hsimd hcs
  sym_open_inv as ⟨hpkVec_nz, _, _, hpkVec_bnd⟩
  have hpkVec_bnd : rb_ret.x0.toNat + 33 ≤ 2 ^ 64 := by omega
  set pkVecPtr := rb_ret.x0
  sym_branch hbr_pk_oom
  · exfalso; exact hpkVec_nz (beq_iff_eq.mp hbr_pk_oom)
  sym_steps
  sym_call (C.deps.memcpy .full C.I.sm.senderRatchetKey.serialize)
  have hsimd := simdCsEq_step' hsimd hcs; sym_open_inv as ⟨_⟩
  sym_steps
  rw [bv64_1424_sub_128 fb,
      show pa3 - mallocPhysCost 33 - mallocPhysCost 33 = pa3 - 2 * mallocPhysCost 33 by omega,
      show sa3 - mallocSlotsCost 33 - mallocSlotsCost 33 = sa3 - 2 * mallocSlotsCost 33 by omega]
  have h1296_al := C.I.fb_add_mod8 (fb := fb) C.B.stkSz 1296#64
  have h1296_24 := C.I.fb_add_bound (fb := fb) C.B.stkSz 1296#64 24
  have hpa3_32a : mallocPhysCost 32 ≤ pa3 - 2 * mallocPhysCost 33 := by omega
  have hsa3_32a : mallocSlotsCost 32 ≤ sa3 - 2 * mallocSlotsCost 33 := by omega
  sym_call (C.deps.priv_ser (fb + 1296#64) (fb + 928#64) .full C.T.oldSc.ratchetKey.privateKey
    (pa3 - 2 * mallocPhysCost 33) (sa3 - 2 * mallocSlotsCost 33))
  have hsimd := simdCsEq_step' hsimd hcs
  have hsk32 : C.T.skBs.length = 32 := C.T.oldSc.ratchetKey.privateKey.bytes.toList_length
  sep_rw [(by unfold RustVecU8Own; exact Entails.rfl : RustVecU8Own m.Block (fb + 1296#64) .full C.T.skBs ⊢ _)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_open_inv as ⟨skTmpCap, skTmpPtr, _, hsk_le, hsk_c63, hskTmp_nz, _⟩
  simp only [show skTmpCap ≠ 0 by omega, ↓reduceIte]; rw [hsk32] at hsk_le ⊢
  sym_steps
  sym_call (rust_no_alloc_shim_in_runtime_ctx C.deps.rt_pl C.deps.rt_ctx)
  have hsimd := simdCsEq_step' hsimd hcs
  sym_steps
  have hpa3_32b : mallocPhysCost (32#64 : BitVec 64).toNat ≤ pa3 - 2 * mallocPhysCost 33 - mallocPhysCost 32 := by
    change mallocPhysCost 32 ≤ _; omega
  have hsa3_32b : mallocSlotsCost (32#64 : BitVec 64).toNat ≤ sa3 - 2 * mallocSlotsCost 33 - mallocSlotsCost 32 := by
    change mallocSlotsCost 32 ≤ _; omega
  sym_call (rust_alloc_in_runtime_ctx m (pa3 - 2 * mallocPhysCost 33 - mallocPhysCost 32)
    (sa3 - 2 * mallocSlotsCost 33 - mallocSlotsCost 32) C.deps.rt_pl C.deps.rt_ctx C.deps.m_ctx)
  have hsimd := simdCsEq_step' hsimd hcs
  sym_open_inv as ⟨hskVec_nz, _, _, hskVec_bnd⟩
  have hskVec_bnd : rb_ret.x0.toNat + 32 ≤ 2 ^ 64 := by omega
  set skVecPtr := rb_ret.x0
  sym_steps
  sym_branch hbr_sk_oom
  · exfalso; exact hskVec_nz (beq_iff_eq.mp hbr_sk_oom)
  sym_steps
  sym_call (C.deps.memcpy .full C.T.skBs)
  have hsimd := simdCsEq_step' hsimd hcs; sym_open_inv as ⟨_⟩
  forget_u (fb + 416#64) 4; forget_u (fb + 420#64) 4; forget_u (fb + 424#64) 8
  forget_u (fb + 432#64) 16; forget_u (fb + 448#64) 4; forget_u (fb + 452#64) 16
  forget_u (fb + 468#64) 4; forget_u (fb + 472#64) 16
  merge_seg (fb + 416#64) [4, 4, 8, 16, 4, 16, 4, 16, 440]; split_seg (fb + 416#64) [32, 480]
  sep_rw [(by unfold PublicKeyAt; exact Entails.rfl : PublicKeyAt (fb + 100#64) .full C.T.oldSc.ratchetKey.publicKey ⊢ _)]
  sep_rw [(by unfold PrivateKeyAt; exact Entails.rfl : PrivateKeyAt (fb + 132#64) .full C.T.oldSc.ratchetKey.privateKey ⊢ _)]
  sym_open_inv as ⟨_, _⟩
  rw [prev_ctr_sub_eq]
  refine reaches_pack_sm m.Block C.I.smPtr C.I.dqSm C.I.sm C.I.smAddrs smPad7 hsm120 hsmPad7
    (by unfold SignalMessageParts; sep_frame; exact Entails.rfl) ?_
  sym_bind_regs rb3b
  exact Reaches.mono_pre
    (by dsimp only [rb3b, Ctx.hdr3, Ctx.trTail3, Ctx.scratch3, Ctx.pkSkBufs, Ctx.ext, TryDecryptExt]
        sep_frame; try exact Entails.rfl)
    (stage3b_pb_grow C rb3b np1 pkTmpPtr pkVecPtr skTmpPtr skVecPtr tp1 trPad4 skTmpCap
      (pa3 - 2 * mallocPhysCost 33 - mallocPhysCost 32 - mallocPhysCost 32)
      (sa3 - 2 * mallocSlotsCost 33 - mallocSlotsCost 32 - mallocSlotsCost 32)
      (by dsimp only [rb3b]; exact hx28) (by dsimp only [SimdCsEq, rb3b]; exact hsimd)
      htrPad4 hpkTmp_nz hpkVec_nz hpkVec_bnd hsk_le hsk_c63 hskTmp_nz hskVec_nz hskVec_bnd
      ⟨by omega, by omega, by omega, by omega⟩)

/-! ## 5. Stage 2b (`0x790 → 0x8c0`) & Stage 2a (`0x4f8 → 0x790`): DH Ratchet Chains & Coins -/

private theorem stage2b_coins_c2 (C : Ctx ctx m abortPre) (rb2b : MachineRegs)
    (nextPtr : BitVec 64) (trPad4 smPad7 : List (BitVec 8)) (pa2a sa2a : Nat)
    (hx1 : rb2b.x1.toNat = 32) (hv0 : rb2b.simd.v0 = 0#128)
    (hx28 : rb2b.x28.truncate 32 = word32OfBytesLE (C.T.recvCkBs.drop 16) 0)
    (hsimd : SimdCsEq C.I.rb0 rb2b)
    (htrPad4 : trPad4.length = 4) (hsm120 : C.I.smPtr.toNat + 120 ≤ 2 ^ 64) (hsmPad7 : smPad7.length = 7)
    (hhp2a : C.I.hpOk
      (5 * synProtocolOps.callPhys + synProtocolOps.spqrRecvPhys +
        2 * mallocPhysCost 33 + 5 * mallocPhysCost 32 + mallocPhysCost C.I.sm.ciphertext.length)
      (5 * synProtocolOps.callSlots + synProtocolOps.spqrRecvSlots +
        2 * mallocSlotsCost 33 + 5 * mallocSlotsCost 32 + mallocSlotsCost C.I.sm.ciphertext.length)
      pa2a sa2a) :
    let fb := C.fb
    Reaches onExit (pl.atomAddr bug03TryDecryptAtom.id + 0x790#64)
      (ctx ∗
       regsOwn { rb2b with
         sp := fb, x0 := fb + 416#64, x29 := fb + 1424#64, x19 := C.I.sretPtr,
         x20 := fb + 336#64, x21 := C.I.statePtr, x22 := C.I.smPtr, x23 := fb + 1296#64,
         x25 := fb + 416#64, x26 := fb + 992#64, x27 := fb + 72#64 } ∗
       StackBelow fb C.stkRem ∗ C.hdr2 ∗
       VecProtoChainOwn m.Block (fb + 72#64) .full C.T.rcChs0 ∗
       ptsToU32 (fb + 96#64) .full 1#32 ∗
       PublicKeyAt (fb + 100#64) .full C.T.oldSc.ratchetKey.publicKey ∗
       ptsToU128 (fb + 132#64) .full (word128OfBytesLE C.T.skBs 0) ∗
       ptsToU128 (fb + 148#64) .full (word128OfBytesLE C.T.skBs 16) ∗
       ChainKeyAt (fb + 164#64) .full C.T.oldSc.chainKey ∗
       ptsToU128 (fb + 200#64) .full 0#128 ∗ ptsToU128 (fb + 216#64) .full 0#128 ∗
       ptsToU64 (fb + 232#64) .full (BitVec.ofNat 64 C.T.tr.ratchet.maxForwardJumps) ∗
       ptsToU32 (fb + 240#64) .full C.T.tr.ratchet.previousCounter ∗
       ptsTo (fb + 244#64) .full trPad4 ∗
       RustVecU8Own m.Block (fb + 248#64) .full C.T.tr.pqrState ∗
       IdentityKeyAt (fb + 272#64) .full C.T.tr.localIdentityKey ∗
       IdentityKeyAt (fb + 304#64) .full C.T.tr.remoteIdentityKey ∗
       ptsToUninit (fb + 336#64) 80 ∗ ptsToUninit (fb + 416#64) 32 ∗
       ptsToU32 (fb + 448#64) .full (word32OfBytesLE (C.T.rk1Bs.drop 28) 0) ∗
       ptsToU128 (fb + 452#64) .full (word128OfBytesLE C.T.recvCkBs 0) ∗
       ptsToU32 (fb + 468#64) .full (word32OfBytesLE (C.T.recvCkBs.drop 16) 0) ∗
       ptsToU128 (fb + 472#64) .full (word128OfBytesLE (C.T.recvCkBs.drop 20) 0) ∗
       ptsToUninit (fb + 488#64) 440 ∗
       PrivateKeyAt (fb + 928#64) .full C.T.oldSc.ratchetKey.privateKey ∗
       ptsTo (fb + 960#64) .full (keyToBytes32 C.T.tr.ratchet.rootKey) ∗
       ptsToU128 (fb + 992#64) .full (word128OfBytesLE C.T.recvCkBs 0) ∗
       ptsToU32 (fb + 1008#64) .full (word32OfBytesLE (C.T.recvCkBs.drop 16) 0) ∗
       ptsToU128 (fb + 1012#64) .full (word128OfBytesLE (C.T.recvCkBs.drop 20) 0) ∗
       ptsToUninit (fb + 1028#64) 12 ∗
       ptsToU128 (fb + 1040#64) .full (word128OfBytesLE C.T.recvCkBs 0) ∗
       ptsToUninit (fb + 1056#64) 16 ∗ ptsToUninit (fb + 1072#64) 32 ∗
       ptsToU128 (fb + 1104#64) .full (word128OfBytesLE (C.T.recvCkBs.drop 20) 0) ∗
       ptsToUninit (fb + 1120#64) 80 ∗
       ptsToU32 (fb + 1200#64) .full (word32OfBytesLE C.T.rk1Bs 0) ∗
       ptsToU64 (fb + 1204#64) .full (word64OfBytesLE (C.T.rk1Bs.drop 4) 0) ∗
       ptsToU128 (fb + 1212#64) .full (word128OfBytesLE (C.T.rk1Bs.drop 12) 0) ∗
       ptsToU32 (fb + 1228#64) .full (word32OfBytesLE (C.T.rk1Bs.drop 28) 0) ∗
       ptsTo (fb + 1232#64) .full
         (leBytes128 (word128OfBytesLE (C.T.recvCkBs.drop 20) 0) ++
          leBytes128 (word128OfBytesLE C.T.recvCkBs 0)) ∗
       ptsToUninit (fb + 1264#64) 32 ∗
       ptsToU128 (fb + 1296#64) .full (word128OfBytesLE (C.T.rk1Bs.drop 12) 0) ∗
       ptsToUninit (fb + 1312#64) 16 ∗ ptsToUninit (fb + 1328#64) 96 ∗
       CalleeSavedStackAt 1424#64 fb C.I.rb0 ∗
       SignalMessageParts m.Block C.I.smPtr C.I.dqSm C.I.sm C.I.smAddrs smPad7 ∗
       C.extNoSm nextPtr C.tape ∗ m.Heap pa2a sa2a)
      C.post := by
  intro fb
  obtain ⟨hpa2a, hsa2a, hpa_fin, hsa_fin⟩ := hhp2a
  have hcode := C.deps.code_td; have hfb16 := C.hfb16
  have v794 := C.deps.no_veneers 0x794; have v7c8 := C.deps.no_veneers 0x7c8
  have v7d8 := C.deps.no_veneers 0x7d8; have v7ec := C.deps.no_veneers 0x7ec
  have hstk_call : 262144 ≤ C.stkRem := C.B.stkCall
  have hstk_80 : 80 ≤ C.stkRem := C.B.stk80
  have hcp : synProtocolOps.callPhys = 5500000 := rfl
  have hcs_o : synProtocolOps.callSlots = 896 := rfl
  dsimp only [SignalMessageParts, Ctx.extNoSm, TryDecryptExtNoSm]
  sym_steps; rw [hv0]
  have h416_32 := C.I.fb_add_bound (fb := fb) C.B.stkSz 416#64 32
  refine reaches_apply_sub (Entails.of_eq (word128_zero_to_replicate32 (fb + 416#64)))
    (by sep_frame; exact Entails.rfl) ?_
  sym_call (coins_fill_sym_ok (onExit := onExit) C.I.dqTape (fb + 416#64) nextPtr
    (List.replicate 32 0#8) C.tape C.deps.coins_pl C.deps.coins_ctx)
  have hsimd := simdCsEq_step' hsimd hcs
  have hdraw_eq : (coinsDraw C.tape 32).1 = C.tape.take 32 := by
    unfold coinsDraw; rw [Nat.min_eq_right C.T.htape32]; simp
  rw [hdraw_eq]
  set np1 := nextPtr + BitVec.ofNat 64 (min C.tape.length 32)
  set tp1 := C.tape.drop (min C.tape.length 32)
  refine Reaches.mono_pre
    (Entails.trans (by sep_frame; exact Entails.rfl :
        _ ⊢ ptsTo nextPtr C.I.dqTape (C.tape.take (min C.tape.length 32)) ∗ _)
      (sepConj_elim_right _ _)) ?_
  rw [split_ptsTo32_1_30_1 (fb + 416#64) C.T.h32]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  forget_u (fb + 1296#64) 16; merge_seg (fb + 1296#64) [16, 16]
  sym_steps to 0x7c0
  simp only [show BitVec.zeroExtend 64 (BitVec.truncate 32 64#64) = 64#64 by decide, clamp_byte31_exact]
  have hpack_c := pack_clamped_32 (fb + 416#64) C.T.h32
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpack_c
  refine reaches_apply_sub (Entails.of_eq hpack_c) (by sep_frame; exact Entails.rfl) ?_
  have hnewPriv32 : C.T.newPriv.bytes.toList.length = 32 := C.T.newPriv.bytes.toList_length
  forget_u (fb + 1040#64) 16; merge_seg (fb + 1040#64) [16, 16]
  sym_steps
  have h1424_sub128 := bv64_1424_sub_128 fb
  rw [AtomSep.readSlice_zero_full (hnewPriv32 : (clampScalar ⟨C.tape.take 32, C.T.h32⟩).toList.length = 32), h1424_sub128]
  refine reaches_apply_sub (Entails.of_eq (ptsTo_pair128_rev_eq (fb + 1296#64) hnewPriv32))
    (by sep_frame; exact Entails.rfl) ?_
  have h1040_32 := C.I.fb_add_bound (fb := fb) C.B.stkSz 1040#64 32
  have h1296_32 := C.I.fb_add_bound (fb := fb) C.B.stkSz 1296#64 32
  sym_call (C.deps.pext.private_key_derive_pub_ok (fb + 1040#64) (fb + 1296#64) .full C.T.newPriv.bytes.toList)
  have hsimd := simdCsEq_step' hsimd hcs
  sym_steps
  rw [AtomSep.readSlice_zero_full hnewPriv32, h1424_sub128]
  sym_call (C.deps.pext.x25519_static_drop_ok (fb + 1296#64) C.T.newPriv.bytes.toList)
  have hsimd := simdCsEq_step' hsimd hcs
  refine reaches_forget_ptsTo (fb + 416#64) 32 (by sep_frame; exact Entails.rfl) hnewPriv32 ?_
  forget_u (fb + 448#64) 4; forget_u (fb + 452#64) 16; forget_u (fb + 468#64) 4; forget_u (fb + 472#64) 16
  merge_seg (fb + 416#64) [32, 4, 16, 4, 16]
  have hrk1_1200 := split_ptsTo32_4_8_16_4 (fb + 1200#64) .full C.T.hrk1_32
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hrk1_1200
  refine reaches_apply_sub (Entails.of_eq hrk1_1200.symm) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub (pack_privateKeyAt_pair128 (fb + 1072#64) C.T.newPriv
    (C.I.fb_add_bound (fb := fb) C.B.stkSz 1072#64 32)) (by sep_frame; exact Entails.rfl) ?_
  sym_steps; rw [bv64_1424_sub_224 fb]
  have h1200_nz := C.I.fb_add_nz (fb := fb) C.B.stkSz 1200#64
  have h1200_32 := C.I.fb_add_bound (fb := fb) C.B.stkSz 1200#64 32
  have h416_al4 := C.I.fb_add_mod4 (fb := fb) C.B.stkSz 416#64
  have h416_72 := C.I.fb_add_bound (fb := fb) C.B.stkSz 416#64 72
  have hrk1_32 := C.T.hrk1_32
  have hpa2a_c2 : 5500000 ≤ pa2a := by omega
  have hsa2a_c2 : 896 ≤ sa2a := by omega
  sym_call (C.deps.pext.root_key_create_chain_ok (fb + 416#64) (fb + 1200#64)
    (C.I.smPtr + 0x38#64) (fb + 1072#64) .full C.I.dqSm .full C.T.rk1Bs C.I.sm.senderRatchetKey C.T.newPriv pa2a sa2a)
  have hsimd := simdCsEq_step' hsimd hcs
  sym_open_inv as ⟨pa3, sa3, hpa3, hsa3⟩
  rw [C.T.hc2']
  sep_rw [(by unfold CreateChainResultOwn; exact Entails.rfl :
      CreateChainResultOwn m.Block (fb + 416#64) .full (.ok (C.T.rk2Bs, C.T.sendCk)) ⊢ _)]
  dsimp only; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_open_inv as ⟨h416_72', _⟩
  sym_steps
  have hcc_p := pack_createChainResult_ok m.Block (fb + 416#64) C.T.rk2Bs C.T.sendCk h416_72' C.T.hrk2_32
  have hsc_p := pack_optSenderChain_repack (fb + 96#64) C.T.oldSc (C.I.fb_add_bound (fb := fb) C.B.stkSz 96#64 104)
  have hck992 := pack_chainKeyAt_36 (fb + 992#64) C.T.recvCk (C.I.fb_add_bound (fb := fb) C.B.stkSz 992#64 36)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hcc_p hsc_p hck992
  refine reaches_apply_sub hcc_p (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub hsc_p (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub hck992 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_pack_sm m.Block C.I.smPtr C.I.dqSm C.I.sm C.I.smAddrs smPad7 hsm120 hsmPad7
    (by unfold SignalMessageParts; sep_frame; exact Entails.rfl) ?_
  sep_rw [(by unfold PrivateKeyAt; exact Entails.rfl : PrivateKeyAt (fb + 1072#64) .full C.T.newPriv ⊢ _)]
  sym_open_inv as ⟨_⟩
  forget_u (fb + 200#64) 16; forget_u (fb + 216#64) 16; merge_seg (fb + 200#64) [16, 16]
  forget_u (fb + 960#64) 32; forget_u (fb + 1104#64) 16
  refine reaches_forget_ptsTo (fb + 1200#64) 32 (by sep_frame; exact Entails.rfl) C.T.hrk1_32 ?_
  merge_seg (fb + 1104#64) [16, 80, 32]; merge_seg (fb + 1264#64) [32, 32, 96]
  sym_bind_regs rb3
  exact Reaches.mono_pre (by dsimp only [rb3, Ctx.ext, TryDecryptExt, TryDecryptExtNoSm]; sep_frame; try exact Entails.rfl)
    (stage3a_ser C rb3 np1 tp1 trPad4 pa3 sa3 (by dsimp only [rb3]; exact hx28)
      (by dsimp only [SimdCsEq, rb3]; exact hsimd) htrPad4 ⟨by omega, by omega, by omega, by omega⟩)

/-! ## 6. Stage 1b+2a (`0x1e4 → 0x790`) & Top-Level Entry (`0x000 → 0x1e4`) -/

private theorem stage1b2a_tr_find_c1 (C : Ctx ctx m abortPre) (rb1b : MachineRegs) (nextPtr : BitVec 64)
    (hx24 : rb1b.x24.truncate 32 = C.I.rb0.x5.truncate 32) (hsimd : SimdCsEq C.I.rb0 rb1b) :
    let fb := C.fb
    Reaches onExit (pl.atomAddr bug03TryDecryptAtom.id + 0x1e4#64)
      (ctx ∗
       regsOwn { rb1b with
         sp := fb, x0 := 0#64, x29 := fb + 1424#64, x19 := C.I.sretPtr, x20 := fb + 336#64,
         x21 := C.I.statePtr, x22 := C.I.smPtr, x23 := fb + 1296#64, x28 := C.I.receiverPtr } ∗
       StackBelow fb C.stkRem ∗
       ptsToU64 fb .full 0#64 ∗ ptsToUninit (fb + 8#64) 56 ∗
       ptsToU64 (fb + 64#64) .full C.I.senderPtr ∗
       ptsToUninit (fb + 72#64) 264 ∗ ptsToUninit (fb + 336#64) 80 ∗
       ptsToUninit (fb + 416#64) 264 ∗ ptsToUninit (fb + 680#64) 616 ∗
       ptsToUninit (fb + 1296#64) 128 ∗ CalleeSavedStackAt 1424#64 fb C.I.rb0 ∗
       TryDecryptExt C.I C.I.sd nextPtr C.tape ∗ m.Heap C.I.physAvail C.I.slotsAvail)
      C.post := by
  intro fb
  have hcode := C.deps.code_td; have hfb16 := C.hfb16
  have v1f0 := C.deps.no_veneers 0x1f0; have v2b8 := C.deps.no_veneers 0x2b8
  have v53c := C.deps.no_veneers 0x53c
  have hstk_call : 262144 ≤ C.stkRem := C.B.stkCall
  have hcp : synProtocolOps.callPhys = 5500000 := rfl
  have hcs_o : synProtocolOps.callSlots = 896 := rfl
  dsimp only [TryDecryptExt, TryDecryptExtNoSm]
  sym_steps
  have h416_al := C.I.fb_add_mod8 (fb := fb) C.B.stkSz 416#64
  have h416_264 := C.I.fb_add_bound (fb := fb) C.B.stkSz 416#64 264
  have hpa0_c : 5500000 ≤ C.I.physAvail := by have := C.B.totP; have := C.B.paLe; omega
  have hsa0_c : 896 ≤ C.I.slotsAvail := by have := C.B.totS; have := C.B.saLe; omega
  sym_call (C.deps.pext.tr_from_session_ok (fb + 416#64) C.I.statePtr C.I.sd false
    C.I.physAvail C.I.slotsAvail (fun _ => C.T.hrcs_map))
  have hsimd := simdCsEq_step' hsimd hcs
  sym_open_inv as ⟨pa1, sa1, hpa1, hsa1⟩
  have htr' : LibsignalBinary.Proofs.Protocol.TripleRatchet10a.trExtract C.I.sd false = .ok C.T.tr := C.T.htr
  rw [htr']
  sep_rw [open_tr_from_session_ok m.Block (fb + 416#64) (fb + 72#64) C.T.tr
    (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using C.I.fb_add_bound (fb := fb) C.B.stkSz 80#64 256)]
  unfold Words256At Words64At; simp only [BitVec.add_assoc, BitVec.reduceAdd, Nat.reduceAdd]
  sym_open_inv as ⟨trPad4, rcCap, rcBuf, trTail256, htrPad4, hrc_le, hrc_c63, hrc_104, hrc_nz, hrc_al, hrc_bnd, htrTail256⟩
  split_seg (fb + 72#64) [8, 32, 32, 32, 32, 16, 16, 16, 16, 16, 16, 16, 16]
  split_seg (fb + 8#64) [40, 8, 4, 4]; split_seg (fb + 1296#64) [32, 16, 80]
  sep_rw [(by unfold SignalMessageOwn; exact Entails.rfl :
      SignalMessageOwn m.Block C.I.smPtr C.I.dqSm C.I.sm C.I.smAddrs ⊢ _)]
  sym_open_inv as ⟨smPad7, hsm120, hsmPad7⟩
  sym_steps
  sym_branch hbr_tr_err
  · exfalso; exact ofNat64_add_one_ne_zero hrc_c63 (beq_iff_eq.mp hbr_tr_err)
  sym_steps to 0x2b8
  refine reaches_repack_tr256_and_forget40 m.Block (fb + 72#64) (fb + 416#64) rcBuf C.T.tr rcCap
    trPad4 trTail256 (C.I.fb_add_bound (fb := fb) C.B.stkSz 72#64 176) htrPad4 htrTail256
    hrc_le hrc_c63 hrc_104 hrc_nz hrc_al hrc_bnd
    (by unfold Words256At Words64At; simp only [BitVec.add_assoc, BitVec.reduceAdd, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have h416_40 := C.I.fb_add_bound (fb := fb) C.B.stkSz 416#64 40
  sym_call (C.deps.pext.ratchet_find_recv_ck_ok (fb + 416#64) (fb + 72#64)
    (C.I.smPtr + 0x38#64) .full C.I.dqSm C.T.tr.ratchet C.I.sm.senderRatchetKey)
  have hsimd := simdCsEq_step' hsimd hcs
  rw [C.T.hfind_none]; dsimp only [Except.toOption]
  sep_rw [open_find_recv_ck_none (fb + 416#64)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_open_inv as ⟨findTail36, hfindTail36⟩
  split_seg (fb + 701#64) [211, 16, 368]
  sym_steps to 0x4f8
  forget_u fb 8; merge_seg fb [8, 40]
  forget_u (fb + 416#64) 4; forget_u (fb + 420#64) 4; forget_u (fb + 424#64) 8
  forget_u (fb + 432#64) 4; forget_u (fb + 436#64) 4; forget_u (fb + 440#64) 16
  forget_u (fb + 688#64) 8; forget_u (fb + 700#64) 1; forget_u (fb + 912#64) 16
  forget_u (fb + 1296#64) 32; forget_u (fb + 1328#64) 16
  merge_seg (fb + 336#64) [80, 4, 4, 8, 4, 4, 16, 224]
  merge_seg (fb + 680#64) [8, 8, 4, 1, 211, 16, 368, 32, 16, 80]
  merge_seg (fb + 336#64) [344, 744]
  sep_rw [(by unfold RatchetStateOwn; rw [C.T.hsc]; exact Entails.rfl :
      RatchetStateOwn m.Block (fb + 72#64) .full C.T.tr.ratchet ⊢ _)]
  sym_open_inv as ⟨trPad4', _, htrPad4'⟩
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sep_rw [(by unfold OptSenderChainAt KeyPairAt PrivateKeyAt; exact Entails.rfl :
      OptSenderChainAt (fb + 96#64) .full (some C.T.oldSc) ⊢ _)]
  dsimp only; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sym_open_inv as ⟨_, _, _⟩
  rw [ptsTo_split32_2Q (fb + 132#64) .full C.T.skBs C.T.oldSc.ratchetKey.privateKey.bytes.toList_length,
      ptsTo_split32_2Q (fb + 200#64) .full (keyToBytes32 C.T.tr.ratchet.rootKey) (by simp [keyToBytes32])]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  split_seg (fb + 336#64) [80, 72, 440, 32, 32, 16, 4, 16, 12, 16, 16, 32, 16, 80, 4, 8, 16, 4, 32, 32, 16, 16, 96]
  sym_steps
  refine reaches_apply_sub (pack_privateKeyAt_pair128 (fb + 928#64) C.T.oldSc.ratchetKey.privateKey
    (C.I.fb_add_bound (fb := fb) C.B.stkSz 928#64 32)) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub (Entails.of_eq (ptsTo_pair128_rev_eq (fb + 960#64)
      (bs := keyToBytes32 C.T.tr.ratchet.rootKey) (by simp [keyToBytes32])))
    (by sep_frame; exact Entails.rfl) ?_
  have h960_nz := C.I.fb_add_nz (fb := fb) C.B.stkSz 960#64
  have h960_32 := C.I.fb_add_bound (fb := fb) C.B.stkSz 960#64 32
  have hrk_32 : (keyToBytes32 C.T.tr.ratchet.rootKey).length = 32 := by simp [keyToBytes32]
  have h416_al4 := C.I.fb_add_mod4 (fb := fb) C.B.stkSz 416#64
  have h416_72 := C.I.fb_add_bound (fb := fb) C.B.stkSz 416#64 72
  have := C.B.totP; have := C.B.totS; have := C.B.paLe; have := C.B.saLe
  have hpa2_c1 : 5500000 ≤ pa1 := by omega
  have hsa2_c1 : 896 ≤ sa1 := by omega
  sym_call (C.deps.pext.root_key_create_chain_ok (fb + 416#64) (fb + 960#64)
    (C.I.smPtr + 0x38#64) (fb + 928#64) .full C.I.dqSm .full (keyToBytes32 C.T.tr.ratchet.rootKey)
    C.I.sm.senderRatchetKey C.T.oldSc.ratchetKey.privateKey pa1 sa1)
  have hsimd := simdCsEq_step' hsimd hcs
  sym_open_inv as ⟨pa2a, sa2a, hpa2a, hsa2a⟩
  rw [C.T.hc1']
  sep_rw [open_c1_split m.Block (fb + 416#64) C.T.rk1Bs C.T.recvCk]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_open_inv as ⟨_, _⟩
  split_seg fb [44, 4]
  sym_steps to 0x790
  forget_u (fb + 416#64) 4; forget_u (fb + 420#64) 4; forget_u (fb + 424#64) 8; forget_u (fb + 432#64) 16
  merge_seg (fb + 416#64) [4, 4, 8, 16]
  rw [hx24]; sym_bind_regs rb2b
  exact Reaches.mono_pre
    (by dsimp only [rb2b, Ctx.hdr2, SignalMessageParts, Ctx.extNoSm, TryDecryptExtNoSm]; sep_frame; try exact Entails.rfl)
    (stage2b_coins_c2 C rb2b nextPtr trPad4' smPad7 pa2a sa2a (by dsimp only [rb2b]; decide) rfl
      (by dsimp only [rb2b]; exact trunc32_zext64 _) (by dsimp only [SimdCsEq, rb2b]; exact hsimd)
      htrPad4' hsm120 hsmPad7 ⟨by omega, by omega, by omega, by omega⟩)

end Stages

/-- Layout-generic `0-sorry` happy-path whisper contract for Bug 03's mutated
`try_decrypt_with_state<Coins>` (`synthetic-recv-chain-priv-retained`), matching
`DecryptSignalHappy.synTryDecryptHappySpec` for `evalTryDecryptBug03`. -/
theorem bug03_try_decrypt_happy_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (abortPre : SepProp)
    (deps : Bug03TryDecryptDeps onExit pl ctx m abortPre)
    (sretPtr statePtr senderPtr receiverPtr smPtr nextPtr : BitVec 64)
    (dqS dqR dqSm dqTape : Dfrac)
    (sd sdAfter : ProtoSessionData) (sm : SignalMessage) (smAddrs : Option (List (BitVec 8)))
    (senderName : List (BitVec 8)) (senderDev32 : BitVec 32) (senderDev : BitVec 8)
    (recipientName : List (BitVec 8)) (recipientDev32 : BitVec 32) (recipientDev : BitVec 8)
    (tape pt : List (BitVec 8)) (rik : IdentityKey) (physAvail slotsAvail : Nat)
    (hsd_tr : senderDev32.truncate 8 = senderDev)
    (hrd_tr : recipientDev32.truncate 8 = recipientDev)
    (heval : evalTryDecryptBug03 realCrypto.F realPqxdhPrims.K synProtocolOps
      sd sm senderName senderDev recipientName recipientDev tape = .ok (pt, sdAfter, rik)) :
    AbiCallOk onExit (pl.atomAddr bug03TryDecryptAtom.id) ctx
      (synTryDecryptHappySpec m synProtocolOps sretPtr statePtr senderPtr receiverPtr smPtr
        nextPtr dqS dqR dqSm dqTape sd sdAfter sm smAddrs senderName senderDev32 recipientName
        recipientDev32 tape pt physAvail slotsAvail) := by
  have hcode := deps.code_td
  have v050 := deps.no_veneers 0x50; have v09c := deps.no_veneers 0x9c
  have v1e0 := deps.no_veneers 0x1e0
  apply AbiCallOk.of_exact_stack; intro rb0 hsp
  dsimp only [synTryDecryptHappySpec]
  sym_open_inv as ⟨hx0, hx1, hx2, hx3, hx4, hx5, _, _, _, hsret48,
    _, _, hsender_nz, _, _, _, hsm_nz, hsm_al, hsm_addrs, _, _, _,
    hser_s, hser_r, hsm_ser_lo, hsm_ser_hi, hsm_pqr_le, hsm_ct_max, hdom, hpa, hsa⟩
  obtain ⟨T⟩ := unpack_bug03_try_trace hsd_tr hrd_tr hdom heval
  have B := bug03_tryDecrypt_budgets m sm.ciphertext.length physAvail slotsAvail hpa hsa
  apply Reaches.assert_pure (φ := tryDecryptStackNeed m synProtocolOps ≤ rb0.sp.toNat)
    (by dsimp only [StackBelow]; sep_frame)
  intro hsp_ge
  let I : TryDecryptIn m :=
    ⟨rb0, sretPtr, statePtr, senderPtr, receiverPtr, smPtr, dqS, dqR, dqSm, dqTape,
     sd, sdAfter, sm, smAddrs, senderName, senderDev32, recipientName, recipientDev32,
     pt, physAvail, slotsAvail, hsp, hsp_ge, hsret48, hsender_nz, hsm_nz, hsm_al, hsm_addrs,
     LibsignalBinary.Proofs.Cli.SpqrNoInvalidParams.serviceIdParse_length_le_1048576 hser_s,
     hser_s, hser_r, hsm_ser_lo, hsm_ser_hi, hsm_pqr_le, hsm_ct_max, hx5⟩
  let C : Ctx ctx m abortPre := ⟨deps, I, tape, T, B⟩
  have hstk_1520 := B.stkSz
  have hstk_call : 262144 ≤ tryDecryptStackNeed m synProtocolOps - 1520 := B.stkCall
  sym_stack_alloc 96; sym_steps to 0x1c; sym_stack_alloc 1424
  set fb := C.fb; have hfb16 := C.hfb16
  rw [show rb0.sp - 96#64 - 1424#64 = fb by dsimp only [fb, C, Ctx.fb, I]; bv_omega,
      show rb0.sp - 96#64 = fb + 1424#64 by dsimp only [fb, C, Ctx.fb, I]; bv_omega,
      show tryDecryptStackNeed m synProtocolOps - 96 - 1424 =
        tryDecryptStackNeed m synProtocolOps - 1520 by omega]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  split_seg fb [8, 56, 8, 264, 32, 8, 1, 39, 56, 520, 4, 2, 122, 8, 1, 167, 32, 16, 80]
  sym_steps
  have h416_al := I.fb_add_mod8 (fb := fb) B.stkSz 416#64
  have h416_56 := I.fb_add_bound (fb := fb) B.stkSz 416#64 56
  sym_call (deps.pext.session_state_local_ik_ok (fb + 416#64) statePtr .full sd)
  have hsimd := simdCsEq_step' (simdCsEq_refl rb0) hcs
  rw [T.hloc]
  sep_rw [open_local_ik_ok m.Block (fb + 416#64) T.localIk]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_open_inv as ⟨locPad23, hlocPad23⟩
  have h1424_sub128 := bv64_1424_sub_128 fb
  rw [h1424_sub128]; split_seg (fb + 1296#64) [7, 8, 8, 8, 1]
  refine reaches_mat_uninit (fb + 1296#64) 7 (by sep_frame; exact Entails.rfl) fun loc7 hloc7 => ?_
  set locBs := T.localIk.publicKey.bytes.toList
  have hloc_bs32 : locBs.length = 32 := T.localIk.publicKey.bytes.toList_length
  sym_steps to 0x78
  simp only [readSlice_word32 (bs := locBs) (off := 0) (by omega),
    readSlice_word32 (bs := locBs) (off := 3) (by omega)]
  have hloc7_w : (AtomSep.Pure.writeSlice loc7 0 (leBytes32 (word32OfBytesLE locBs 0))).length = 7 := by
    rw [AtomSep.Pure.writeSlice_length (by simp [hloc7]), hloc7]
  sym_steps to 0x9c
  simp_loc_ik locBs loc7 hloc7
  refine reaches_pack_local_ik_and_forget (fb + 1296#64) (fb + 416#64) locBs locPad23 hloc_bs32 hlocPad23
    (by dsimp only [LocalIkSegsAt, ptsToU8, ptsToU64]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  sym_call (deps.pext.session_state_remote_ik_ok (fb + 416#64) statePtr .full sd)
  have hsimd := simdCsEq_step' hsimd hcs
  simp only [T.hrem_ne_f, Bool.false_eq_true, ↓reduceIte, T.hrem, Except.map]
  sep_rw [open_remote_ik_ok m.Block (fb + 416#64) T.remoteIk]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_open_inv as ⟨remPad22, hremPad22⟩
  set remBs := T.remoteIk.publicKey.bytes.toList
  have hrem_bs32 : remBs.length = 32 := T.remoteIk.publicKey.bytes.toList_length
  split_seg (fb + 72#64) [4, 2, 1, 8, 8, 8, 1, 232]
  sym_steps to 0x198
  simp_rem_ik remBs
  forget_u (fb + 416#64) 1; forget_u (fb + 417#64) 1
  refine reaches_forget_ptsTo (fb + 418#64) 32 (by sep_frame; exact Entails.rfl) hrem_bs32 ?_
  merge_seg (fb + 416#64) [1, 1, 32]; split_seg (fb + 416#64) [8, 1, 25]
  sym_steps to 0x1a4
  have hscr9 := pack_scr9_eq (fb + 416#64) (word64OfBytesLE remBs 6) ((word64OfBytesLE remBs 14).truncate 8)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hscr9
  refine reaches_apply_sub (Entails.of_eq hscr9) (by sep_frame; exact Entails.rfl) ?_
  sym_steps to 0x1e0
  simp only [h1424_sub128, readSlice_leBytes64_1_7, trunc16_zext64, trunc8_zext64]
  refine reaches_pack_both_iks (fb + 1296#64) (fb + 72#64) T.localIk T.remoteIk
    (I.fb_add_bound (fb := fb) B.stkSz 1296#64 32) (I.fb_add_bound (fb := fb) B.stkSz 72#64 32)
    (by dsimp only [RemoteIkSegsAt, ptsToU8, ptsToU16, ptsToU32, ptsToU64]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  sym_call (deps.pext.identity_key_same_account_ok (fb + 1296#64) receiverPtr (fb + 72#64) senderPtr
    .full dqR .full dqS T.localIk recipientName recipientDev32 T.remoteIk senderName senderDev32)
  have hsimd := simdCsEq_step' hsimd hcs
  rw [T.hsame]; sym_open_inv as ⟨hsame_ret⟩
  forget_u (fb + 416#64) 9
  refine reaches_forget_ptsTo (fb + 450#64) 22 (by sep_frame; exact Entails.rfl) hremPad22 ?_
  split_seg (fb + 472#64) [208, 8, 8, 4, 1, 291]; merge_seg (fb + 416#64) [9, 25, 22, 208]
  refine reaches_forget_both_iks (fb + 1296#64) (fb + 72#64) T.localIk T.remoteIk
    (by sep_frame; exact Entails.rfl) ?_
  merge_seg (fb + 72#64) [32, 232]
  forget_u (fb + 368#64) 8; forget_u (fb + 376#64) 1; merge_seg (fb + 336#64) [32, 8, 1, 39]
  forget_u (fb + 992#64) 4; forget_u (fb + 996#64) 2
  forget_u (fb + 1120#64) 8; forget_u (fb + 1128#64) 1
  merge_seg (fb + 680#64) [8, 8, 4, 1, 291, 4, 2, 122, 8, 1, 167]
  merge_seg (fb + 1296#64) [32, 16, 80]
  sep_rw [(by unfold CliHwStorageInv; exact Entails.rfl : CliHwStorageInv pl ⊢ _)]
  sym_bind_regs rb1b
  have hx24_1 : rb1b.x24.truncate 32 = C.I.rb0.x5.truncate 32 := by
    dsimp only [rb1b, C, I]
    rw [trunc32_zext64, show BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) = 0#64 from rfl,
        BitVec.zero_or, trunc32_zext64]
  refine Reaches.mono_pre ?_
    (stage1b2a_tr_find_c1 C rb1b nextPtr hx24_1 (by dsimp only [SimdCsEq, rb1b]; exact hsimd))
  dsimp only [rb1b, TryDecryptExt, TryDecryptExtNoSm, CalleeSavedStackAt, C, Ctx.stkRem, Ctx.fb, I, fb, ptsToU64]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [hx0, hx1, hx2, hx3, hx4, hsame_ret]
  sep_frame; try exact Entails.rfl

end BugInjection.Proofs.Computational.SynRatchet.Bug03TryDecrypt
