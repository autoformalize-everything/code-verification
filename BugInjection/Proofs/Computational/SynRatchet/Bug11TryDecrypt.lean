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
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsTypes -- proof-setup: allow-public-import
public import BugInjection.Proofs.Computational.SynRatchet.DecryptSignalHappy -- proof-setup: allow-public-import
public import BugInjection.Proofs.Computational.SynRatchet.RatchetProtoHelpers -- proof-setup: allow-public-import
public import BugInjection.Proofs.Computational.SynRatchet.MainRecvRunner -- proof-setup: allow-public-import
public import GeneratedLean.BugInjectionMutantAtoms -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Protocol.SessionClone0
import LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol3
import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr
import LibsignalBinary.Proofs.Cli.HandshakeClone0
import LibsignalBinary.Proofs.Cli.RatchetDrop1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt3
import LibsignalBinary.Proofs.Cli.RatchetTryDecrypt0
import LibsignalBinary.Proofs.Cli.SpqrNoInvalidParams
import GeneratedLean.CliAtoms
import BugInjection.Proofs.Computational.SynRatchet.WhisperRefute
import BugInjection.Proofs.Computational.SynRatchet.TryDecryptCommon

/-!
# Mutated `try_decrypt_with_state<Coins>` VDec Contract for `Synthetic/Bug11` (`SynRatchet.Bug11TryDecrypt`)

Proves `bug11_try_decrypt_happy_ok`, establishing `DecryptSignalHappy.synTryDecryptHappySpec`
for Bug 11's mutated `try_decrypt_with_state<Coins>` atom (`synthetic-dh-ratchet-no-send-step`,
where the sending DH half-step is omitted and `self.root_key = new_root_key`) against
`WhisperRefute.evalTryDecryptBug11`.
-/

set_option autoImplicit false

public section

namespace BugInjection.Proofs.Computational.SynRatchet.Bug11TryDecrypt

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk Dfrac Entails MachineRegs Reaches SepPersistent SepProp StackBelow emp
  ptsTo ptsToU8 ptsToU16 ptsToU32 ptsToU64 ptsToU128 ptsToUninit ptsTo_nil regsOwn sepImp_mp
)
open AtomSep.ObjLink (AtomId CodeAtom LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open CryptoGames.CBC (blockToBytesLE)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.LibsignalSession (IdentityKey PublicKey SignalMessage)
open CryptoVerification.LibsignalSpqrV1 (recv spqrDeps spqrHkdfWith)
open CryptoVerification.SignalSession (realCrypto realPqxdhPrims)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimePlacement RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (
  rust_no_alloc_shim_in_runtime_ctx rust_alloc_in_runtime_ctx
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  ChainKeyAt IdentityKeyAt KeyPairAt OptSenderChainAt PrivateKeyAt ProtoChainData
  ProtoChainSliceOwn ProtoSessionData ProtocolAddressOwn PublicKeyAt RatchetStateOwn
  RustVecU8Own SignalMessageOwn TripleRatchetOwn VecProtoChainOwn messageTypeByte resultOkNeg2Word
)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (
  SimdCsEq simdCsEq_refl reaches_forget_ptsTo reaches_mat_uninit
)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (CliHwStorageInv)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliExtProtocol)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (
  MessageKeyGenVal MessageKeyGenValOwn MessageKeysAt
)
open LibsignalBinary.Proofs.Protocol.DoubleRatchet1 (ratchetConsumeMessageKeySym)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol3 (applyTrProto)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (
  protocolAddressFmtSpec protocolAddressFmtSpec_frameX16 protocolAddressFmtSpec_frameX30
  protocolAddressFmtSym
)
open LibsignalBinary.Proofs.Cli.HandshakeClone0 (reloc_optChainKey)
open LibsignalBinary.Proofs.Cli.RatchetDrop1 (
  dealloc_no_refund_in_rt_ctx freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt3 (reaches_apply_sub)
open LibsignalBinary.Proofs.Cli.RatchetTryDecrypt0 (
  tryDecryptPhysCost tryDecryptSlotsCost tryDecryptStackNeed
)
open LibsignalBinary.Generated.Cli (lanon_0e93aae8a0e82aa84a1b3de7af9ca450_161Atom)
open BugInjection.Proofs.Computational.SynRatchet.RatchetProtoHelpers (
  TripleRatchetOwnProto consumeMkZeroJumpProtoSpec
)
open BugInjection.Proofs.Computational.SynRatchet.MainRecvRunner (synProtocolOpsSet)
open BugInjection.Proofs.Computational.SynRatchet.WhisperRefute (
  evalTryDecryptBug11 synProtocolOps
)
open BugInjection.Proofs.Computational.SynRatchet.DecryptSignalHappy (synTryDecryptHappySpec)
open BugInjection.Proofs.Computational.SynRatchet.TryDecryptCommon
open scoped BugInjection.Proofs.Computational.SynRatchet.TryDecryptCommon

/-- Mutated `try_decrypt_with_state<Coins>` code atom for `Synthetic/Bug11`. -/
abbrev bug11TryDecryptAtom : CodeAtom :=
  CryptoVerification.BugInjection.MutantAtoms.rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtom

/-- Mutated `<String as fmt::Write>` vtable `AtomId` referenced at `0x3f0..0x3f4`. -/
abbrev bug11FmtVtId : AtomId :=
  CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_161AtomId

attribute [local simp]
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  protocolAddressFmtSpec_frameX16 protocolAddressFmtSpec_frameX30

/-! ## 1. Narrow Callee Dependencies & Stage Context -/

/-- Narrow layout-generic callee dependencies for `bug11_try_decrypt_happy_ok`. -/
structure Bug11TryDecryptDeps (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] (m : MallocngIface onExit pl)
    (abortPre : SepProp := emp) : Prop where
  no_veneers : ∀ off, pl.veneerAt bug11TryDecryptAtom.id off = none
  vt_fmt : pl.atomAddr bug11FmtVtId = pl.atomAddr lanon_0e93aae8a0e82aa84a1b3de7af9ca450_161Atom.id
  code_td : ctx ⊢ CodeAtomLoaded bug11TryDecryptAtom pl
  rt_pl : RuntimePlacement pl
  rt_ctx : ctx ⊢ RuntimeLoadedCtx pl
  m_ctx : ctx ⊢ m.Ctx
  memcpy : ∀ dq bs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq bs)
  pext : CliExtProtocol onExit pl ctx m realCrypto.F realPqxdhPrims.K
    (synProtocolOpsSet True False) abortPre
  consume_mk_proto : ∀ sretPtr rsPtr theirEkPtr ckPtr addrStrPtr dqEk dqAddr rs rcChs theirEk ck
      msgType addrStr ci ch0 pa sa,
    AbiCallOk onExit (pl.symAddr ratchetConsumeMessageKeySym) ctx
      (consumeMkZeroJumpProtoSpec realCrypto.F m.Heap m.Block sretPtr rsPtr theirEkPtr
        ckPtr addrStrPtr dqEk dqAddr rs rcChs theirEk ck msgType addrStr ci ch0 pa sa
        synProtocolOps.callStack)
  fmt_ok : ∀ addrPtr fmtPtr strPtr vtPtr dqAddr nameBytes dev32 pa sa,
    AbiCallOk onExit (pl.symAddr protocolAddressFmtSym) ctx
      (protocolAddressFmtSpec pl m.Heap m.Block addrPtr fmtPtr strPtr vtPtr dqAddr
        nameBytes dev32 pa sa synProtocolOps.callPhys synProtocolOps.callSlots
        synProtocolOps.callStack)

private structure Ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ctx : SepProp) [SepPersistent ctx] (m : MallocngIface onExit pl) (abortPre : SepProp) where
  deps : Bug11TryDecryptDeps onExit pl ctx m abortPre
  I : TryDecryptIn m
  T : Bug11TryTraceOf I
  B : Bug11Budgets m I.sm.ciphertext.length I.physAvail I.slotsAvail
  nextPtr : BitVec 64
  tape : List (BitVec 8)

section Stages

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {abortPre : SepProp}

namespace Ctx

private abbrev fb (C : Ctx ctx m abortPre) : BitVec 64 := C.I.fb 1344
private noncomputable abbrev stkRem (_C : Ctx ctx m abortPre) : Nat :=
  tryDecryptStackNeed m synProtocolOps - 1344
private noncomputable abbrev ext (C : Ctx ctx m abortPre) : SepProp :=
  TryDecryptExt C.I C.I.sd1 C.nextPtr C.tape
private noncomputable abbrev extNoSm (C : Ctx ctx m abortPre) : SepProp :=
  TryDecryptExtNoSm C.I C.I.sd1 C.nextPtr C.tape
private noncomputable abbrev post (C : Ctx ctx m abortPre) : BitVec 64 → SepProp :=
  TryDecryptPost C.I
private theorem hfb16 (C : Ctx ctx m abortPre) : C.fb.toNat % 16 = 0 :=
  C.I.fb_mod16 C.B.stkSz

/-- Stack header slots `[fb+28..55]` shared across Stages 2–3. -/
private noncomputable abbrev hdr (C : Ctx ctx m abortPre) (c : BitVec 32) : SepProp :=
  ptsToU32 (C.fb + 28#64) .full (C.I.rb0.x5.truncate 32) ∗
  ptsToU64 (C.fb + 32#64) .full C.I.receiverPtr ∗
  ptsToU32 (C.fb + 40#64) .full c ∗ ptsToUninit (C.fb + 44#64) 4 ∗
  ptsToU64 (C.fb + 48#64) .full C.I.senderPtr

/-- Unpacked `TripleRatchet` tail `[fb+80..319]` shared with `stage2c_push_pack`. -/
private noncomputable abbrev trTail2bc (C : Ctx ctx m abortPre) (trPad4 : List (BitVec 8)) : SepProp :=
  ptsToU32 (C.fb + 80#64) .full 1#32 ∗
  PublicKeyAt (C.fb + 84#64) .full C.T.oldSc.ratchetKey.publicKey ∗
  ptsToU128 (C.fb + 116#64) .full (word128OfBytesLE C.T.oldSc.ratchetKey.privateKey.bytes.toList 0) ∗
  ptsToU128 (C.fb + 132#64) .full (word128OfBytesLE C.T.oldSc.ratchetKey.privateKey.bytes.toList 16) ∗
  ChainKeyAt (C.fb + 148#64) .full C.T.oldSc.chainKey ∗
  ptsToU32 (C.fb + 184#64) .full (word32OfBytesLE C.T.rk1Bs 0) ∗
  ptsToU64 (C.fb + 188#64) .full (word64OfBytesLE (C.T.rk1Bs.drop 4) 0) ∗
  ptsToU128 (C.fb + 196#64) .full (word128OfBytesLE (C.T.rk1Bs.drop 12) 0) ∗
  ptsToU32 (C.fb + 212#64) .full (word32OfBytesLE (C.T.rk1Bs.drop 28) 0) ∗
  ptsToU64 (C.fb + 216#64) .full (BitVec.ofNat 64 C.T.tr.ratchet.maxForwardJumps) ∗
  ptsToU32 (C.fb + 224#64) .full C.T.tr.ratchet.previousCounter ∗
  ptsTo (C.fb + 228#64) .full trPad4 ∗
  RustVecU8Own m.Block (C.fb + 232#64) .full C.T.tr.pqrState ∗
  IdentityKeyAt (C.fb + 256#64) .full C.T.tr.localIdentityKey ∗
  IdentityKeyAt (C.fb + 288#64) .full C.T.tr.remoteIdentityKey

/-- Unmodified scratch slots `[fb+424..1247]` shared across Stages 2b and 2c. -/
private noncomputable abbrev scratch2bc (C : Ctx ctx m abortPre) : SepProp :=
  ptsToU32 (C.fb + 424#64) .full (word32OfBytesLE (C.T.rk1Bs.drop 28) 0) ∗
  ptsToU128 (C.fb + 428#64) .full (word128OfBytesLE C.T.recvCkBs 0) ∗
  ptsToU32 (C.fb + 444#64) .full (word32OfBytesLE (C.T.recvCkBs.drop 16) 0) ∗
  ptsToU128 (C.fb + 448#64) .full (word128OfBytesLE (C.T.recvCkBs.drop 20) 0) ∗
  ptsToUninit (C.fb + 464#64) 288 ∗
  ChainKeyAt (C.fb + 752#64) .full C.T.recvCk ∗ ptsToUninit (C.fb + 788#64) 28 ∗
  ptsToU128 (C.fb + 816#64) .full (word128OfBytesLE C.T.recvCkBs 0) ∗
  ptsToUninit (C.fb + 832#64) 112 ∗
  ptsTo (C.fb + 944#64) .full (keyToBytes32 C.T.tr.ratchet.rootKey) ∗
  ptsToUninit (C.fb + 976#64) 64 ∗
  PrivateKeyAt (C.fb + 1040#64) .full C.T.oldSc.ratchetKey.privateKey ∗
  ptsToU128 (C.fb + 1072#64) .full (word128OfBytesLE (C.T.recvCkBs.drop 20) 0) ∗
  ptsTo (C.fb + 1088#64) .full
    (leBytes128 (word128OfBytesLE C.T.recvCkBs 0) ++
     leBytes128 (word128OfBytesLE (C.T.rk1Bs.drop 12) 0)) ∗
  ptsToUninit (C.fb + 1120#64) 80 ∗
  ptsToU128 (C.fb + 1200#64) .full (word128OfBytesLE (C.T.recvCkBs.drop 20) 0) ∗
  ptsToUninit (C.fb + 1216#64) 32

end Ctx

private theorem bv64_1248_sub_144 (p : BitVec 64) : p + 1248#64 - 144#64 = p + 1104#64 := by bv_omega
private theorem bv64_1248_sub_208 (p : BitVec 64) : p + 1248#64 - 208#64 = p + 1040#64 := by bv_omega
private theorem bv64_1248_sub_256 (p : BitVec 64) : p + 1248#64 - 256#64 = p + 992#64 := by bv_omega

/-! ## 2. Stage 4b (`0x6b4 → ret`) & Stage 4a (`0x628 → 0x6b4`): MAC, AES, Apply, Return -/

private theorem stage4b_apply_ret (C : Ctx ctx m abortPre) (rb6 : MachineRegs)
    (outPtr spqrPtr oldPqrPtr : BitVec 64) (macTail : List (BitVec 8))
    (spqrCap oldPqrCap pa6 sa6 : Nat) (hsimd6 : SimdCsEq C.I.rb0 rb6)
    (hct63 : C.I.sm.ciphertext.length < 2 ^ 63) (hpt_lt : C.I.pt.length < C.I.sm.ciphertext.length)
    (hout_nz : outPtr ≠ 0#64) (hout_bnd : outPtr.toNat + C.I.sm.ciphertext.length ≤ 2 ^ 64)
    (hspqr_le : C.T.spqrOut.state.length ≤ spqrCap) (hspqr_c63 : spqrCap < 2 ^ 63)
    (hspqr_nz : spqrPtr ≠ 0#64) (hspqr_bnd : spqrPtr.toNat + spqrCap ≤ 2 ^ 64)
    (hmacTail : macTail.length = 39)
    (hhp6 : C.I.hpOk synProtocolOps.callPhys synProtocolOps.callSlots pa6 sa6) :
    let fb := C.fb
    Reaches onExit (pl.atomAddr bug11TryDecryptAtom.id + 0x6b4#64)
      (ctx ∗
       regsOwn { rb6 with
         sp := fb, x29 := fb + 1248#64, x19 := C.I.sretPtr,
         x20 := fb + 320#64, x21 := C.I.statePtr, x24 := fb + 672#64 } ∗
       StackBelow fb C.stkRem ∗
       ptsToU64 fb .full (BitVec.ofNat 64 spqrCap) ∗ ptsToUninit (fb + 8#64) 8 ∗
       ptsToU64 (fb + 16#64) .full (BitVec.ofNat 64 C.T.spqrOut.state.length) ∗
       ptsToUninit (fb + 24#64) 4 ∗ ptsToU32 (fb + 28#64) .full (C.I.rb0.x5.truncate 32) ∗
       ptsToU64 (fb + 32#64) .full C.I.receiverPtr ∗ ptsToU64 (fb + 40#64) .full spqrPtr ∗
       ptsToU64 (fb + 48#64) .full C.I.senderPtr ∗
       RatchetStateOwn m.Block (fb + 56#64) .full C.T.tr2.ratchet ∗
       ptsToU64 (fb + 232#64) .full (BitVec.ofNat 64 oldPqrCap) ∗
       ptsToU64 (fb + 240#64) .full oldPqrPtr ∗
       ptsToU64 (fb + 248#64) .full (BitVec.ofNat 64 C.T.tr2.pqrState.length) ∗
       IdentityKeyAt (fb + 256#64) .full C.T.tr2.localIdentityKey ∗
       IdentityKeyAt (fb + 288#64) .full C.T.tr2.remoteIdentityKey ∗
       ptsToUninit (fb + 320#64) 72 ∗ ptsToU64 (fb + 392#64) .full resultOkNeg2Word ∗
       ptsToU8 (fb + 400#64) .full 1#8 ∗ ptsTo (fb + 401#64) .full macTail ∗
       ptsToUninit (fb + 440#64) 408 ∗
       ptsToU128 (fb + 848#64) .full (outPtr ++ BitVec.ofNat 64 C.I.sm.ciphertext.length) ∗
       ptsToU64 (fb + 864#64) .full (BitVec.ofNat 64 C.I.pt.length) ∗
       ptsToUninit (fb + 872#64) 168 ∗
       ptsToU128 (fb + 1040#64) .full (outPtr ++ BitVec.ofNat 64 C.I.sm.ciphertext.length) ∗
       ptsToU64 (fb + 1056#64) .full (BitVec.ofNat 64 C.I.pt.length) ∗
       ptsToUninit (fb + 1064#64) 40 ∗
       ptsTo (fb + 1104#64) .full (keyToBytes32 C.T.mks.cipherKey) ∗
       ptsTo (fb + 1136#64) .full (keyToBytes32 C.T.mks.macKey) ∗
       ptsTo (fb + 1168#64) .full (blockToBytesLE C.T.mks.iv) ∗
       ptsToU32 (fb + 1184#64) .full C.T.mks.counter ∗ ptsToUninit (fb + 1188#64) 60 ∗
       CalleeSavedStackAt 1248#64 fb C.I.rb0 ∗ C.ext ∗
       VecU8BufAt m.Block spqrPtr spqrCap C.T.spqrOut.state ∗
       m.Block outPtr C.I.sm.ciphertext.length ∗ ptsTo outPtr .full C.I.pt ∗
       ptsToUninit (outPtr + BitVec.ofNat 64 C.I.pt.length)
         (C.I.sm.ciphertext.length - C.I.pt.length) ∗ m.Heap pa6 sa6)
      C.post := by
  intro fb
  obtain ⟨hpa6, hsa6, hpa_fin, hsa_fin⟩ := hhp6
  have hcode := C.deps.code_td; have hfb16 := C.hfb16
  have v4bc := C.deps.no_veneers 0x4bc; have v4c8 := C.deps.no_veneers 0x4c8
  have v4d0 := C.deps.no_veneers 0x4d0
  have hstk_call : 262144 ≤ C.stkRem := C.B.stkCall
  have hcp : synProtocolOps.callPhys = 5500000 := rfl
  have hcs_o : synProtocolOps.callSlots = 896 := rfl
  dsimp only [Ctx.ext, TryDecryptExt, TryDecryptExtNoSm]
  forget_u (fb + 392#64) 8; forget_u (fb + 400#64) 1
  refine reaches_forget_ptsTo (fb + 401#64) 39 (by sep_frame; exact Entails.rfl) hmacTail ?_
  merge_seg (fb + 392#64) [8, 1, 39, 408]; split_seg (fb + 392#64) [264, 192]
  split_seg (fb + 320#64) [16, 8, 8, 16, 8, 16]; split_seg C.I.sretPtr [8, 16, 8, 16]
  forget_u (fb + 232#64) 8; forget_u (fb + 240#64) 8; merge_seg (fb + 232#64) [8, 8]
  sym_steps
  have h56_264 := C.I.fb_add_bound (fb := fb) C.B.stkSz 56#64 264
  have h392_264 := C.I.fb_add_bound (fb := fb) C.B.stkSz 392#64 264
  have htr3_rel := pack_reloc_tr_spqr m.Block C.T.tr3
    (C.T.tr3.ratchet.receiverChains.map .ofReceiverChain) (fb + 56#64) (fb + 392#64)
    spqrPtr spqrCap h56_264 h392_264 hspqr_le hspqr_c63 hspqr_nz hspqr_bnd
  rw [← ratchetStateOwn_eq_proto] at htr3_rel
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at htr3_rel
  refine reaches_apply_sub htr3_rel (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨trRaw264, htrRaw264⟩
  sym_call (C.deps.memcpy .full trRaw264)
  have hsimd6 := simdCsEq_step' hsimd6 hcs
  refine reaches_apply_sub
    (sepImp_mp (ptsTo (fb + 392#64) .full trRaw264)
      (TripleRatchetOwnProto m.Block (fb + 392#64) .full C.T.tr3
        (C.T.tr3.ratchet.receiverChains.map .ofReceiverChain)))
    (by sep_frame; exact Entails.rfl) ?_
  rw [← tripleRatchetOwn_eq_proto]
  sym_steps
  have hpa6_c : 5500000 ≤ pa6 := by omega
  have hsa6_c : 896 ≤ sa6 := by omega
  sym_call (C.deps.pext.tr_apply_to_session_ok (fb + 392#64) C.I.statePtr C.T.tr3 C.I.sd1 pa6 sa6)
  have hsimd6 := simdCsEq_step' hsimd6 hcs
  sym_open_inv as ⟨pa7, sa7, hpa7, hsa7⟩
  sym_steps
  sym_call (C.deps.pext.session_state_clear_unack_ok C.I.statePtr (applyTrProto C.T.tr3 C.I.sd1) pa7 sa7)
  have hsimd6 := simdCsEq_step' hsimd6 hcs
  sym_steps to 0x380
  refine reaches_pack_pollReady_from_u128 m.Block C.I.sretPtr outPtr C.I.sm.ciphertext.length C.I.pt
    C.I.hsret48 (by omega) hct63 (by omega) hout_nz hout_bnd (by sep_frame; exact Entails.rfl) ?_
  forget_u fb 8; forget_u (fb + 16#64) 8; forget_u (fb + 28#64) 4; forget_u (fb + 32#64) 8
  forget_u (fb + 40#64) 8; forget_u (fb + 48#64) 8
  refine reaches_forget_ptsTo (fb + 56#64) 264 (by sep_frame; exact Entails.rfl) htrRaw264 ?_
  forget_u (fb + 320#64) 16; forget_u (fb + 336#64) 8; forget_u (fb + 352#64) 16
  forget_u (fb + 368#64) 8; forget_u (fb + 848#64) 16; forget_u (fb + 864#64) 8
  forget_u (fb + 1040#64) 16; forget_u (fb + 1056#64) 8
  forget_u (fb + 1104#64) 32; forget_u (fb + 1136#64) 32; forget_u (fb + 1168#64) 16
  forget_u (fb + 1184#64) 4
  merge_seg fb [8, 8, 8, 4, 4, 8, 8, 8, 264]
  merge_seg (fb + 320#64) [16, 8, 8, 16, 8, 16, 264, 192]
  merge_seg (fb + 848#64) [16, 8, 168, 16, 8, 40, 32, 32, 16, 4, 60]
  merge_seg fb [320, 528, 400]
  dsimp only [CalleeSavedStackAt]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_steps to 0x39c
  refine reaches_free_stack_epilogue C.I 1248 1344 1248#64 C.B.stkSz
    (by dsimp only [CalleeSavedStackAt]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  sym_steps
  rw [C.T.hsd_eq, C.I.fb_add_back 1344]
  sym_bind_regs rb_fin
  exact Reaches.mono_pre (by sep_frame)
    (close_tryDecrypt_post C.I ctx rb_fin pa7 sa7 C.nextPtr C.tape
      (by dsimp only [SimdCsEq, rb_fin]; exact hsimd6) (by omega) (by omega))

private theorem stage4a_mac_aes (C : Ctx ctx m abortPre) (rb4 : MachineRegs)
    (spqrPtr : BitVec 64) (spqrCap pa4b sa4b : Nat) (hsimd : SimdCsEq C.I.rb0 rb4)
    (hspqr_le : C.T.spqrOut.state.length ≤ spqrCap) (hspqr_c63 : spqrCap < 2 ^ 63)
    (hspqr_nz : spqrPtr ≠ 0#64) (hspqr_bnd : spqrPtr.toNat + spqrCap ≤ 2 ^ 64)
    (hhp4b : C.I.hpOk
      (2 * synProtocolOps.callPhys + mallocPhysCost C.I.sm.ciphertext.length)
      (2 * synProtocolOps.callSlots + mallocSlotsCost C.I.sm.ciphertext.length)
      pa4b sa4b) :
    let fb := C.fb
    Reaches onExit (pl.atomAddr bug11TryDecryptAtom.id + 0x628#64)
      (ctx ∗
       regsOwn { rb4 with
         sp := fb, x29 := fb + 1248#64, x19 := C.I.sretPtr, x20 := fb + 320#64,
         x21 := C.I.statePtr, x22 := C.I.smPtr, x23 := fb + 944#64,
         x24 := fb + 672#64, x27 := fb + 56#64, x28 := fb + 1104#64 } ∗
       StackBelow fb C.stkRem ∗
       ptsToU64 fb .full (BitVec.ofNat 64 spqrCap) ∗ ptsToUninit (fb + 8#64) 8 ∗
       ptsToU64 (fb + 16#64) .full (BitVec.ofNat 64 C.T.spqrOut.state.length) ∗
       ptsToUninit (fb + 24#64) 4 ∗ ptsToU32 (fb + 28#64) .full (C.I.rb0.x5.truncate 32) ∗
       ptsToU64 (fb + 32#64) .full C.I.receiverPtr ∗ ptsToU64 (fb + 40#64) .full spqrPtr ∗
       ptsToU64 (fb + 48#64) .full C.I.senderPtr ∗
       RatchetStateOwn m.Block (fb + 56#64) .full C.T.tr2.ratchet ∗
       RustVecU8Own m.Block (fb + 232#64) .full C.T.tr2.pqrState ∗
       IdentityKeyAt (fb + 256#64) .full C.T.tr2.localIdentityKey ∗
       IdentityKeyAt (fb + 288#64) .full C.T.tr2.remoteIdentityKey ∗
       ptsToUninit (fb + 320#64) 72 ∗ ptsToUninit (fb + 392#64) 48 ∗
       ptsToUninit (fb + 440#64) 600 ∗ ptsToUninit (fb + 1040#64) 24 ∗
       ptsToUninit (fb + 1064#64) 40 ∗
       ptsTo (fb + 1104#64) .full (keyToBytes32 C.T.mks.cipherKey) ∗
       ptsTo (fb + 1136#64) .full (keyToBytes32 C.T.mks.macKey) ∗
       ptsTo (fb + 1168#64) .full (blockToBytesLE C.T.mks.iv) ∗
       ptsToU32 (fb + 1184#64) .full C.T.mks.counter ∗ ptsToUninit (fb + 1188#64) 60 ∗
       CalleeSavedStackAt 1248#64 fb C.I.rb0 ∗ C.ext ∗
       VecU8BufAt m.Block spqrPtr spqrCap C.T.spqrOut.state ∗ m.Heap pa4b sa4b)
      C.post := by
  intro fb
  obtain ⟨hpa4b, hsa4b, hpa_fin, hsa_fin⟩ := hhp4b
  have hcode := C.deps.code_td; have hfb16 := C.hfb16
  have v648 := C.deps.no_veneers 0x648; have v67c := C.deps.no_veneers 0x67c
  have v6b0 := C.deps.no_veneers 0x6b0
  have hstk_call : 262144 ≤ C.stkRem := C.B.stkCall
  have hstk_free : m.freeStackNeed ≤ C.stkRem := C.B.stkFree
  have hstk_aes : 4016 + max 256 (max m.mallocStackNeed (max m.freeStackNeed 262144)) ≤ C.stkRem := C.B.stkAes
  have hcp : synProtocolOps.callPhys = 5500000 := rfl
  have hcs_o : synProtocolOps.callSlots = 896 := rfl
  dsimp only [Ctx.ext, TryDecryptExt, TryDecryptExtNoSm]
  sym_steps
  have h392_al := C.I.fb_add_mod8 (fb := fb) C.B.stkSz 392#64
  have h392_48 := C.I.fb_add_bound (fb := fb) C.B.stkSz 392#64 48
  have h1136_32 := C.I.fb_add_bound (fb := fb) C.B.stkSz 1136#64 32
  have hser_iff := C.I.serAddrs_iff
  have hsm_addrs := C.I.hsm_addrs; have hsm_ser_lo := C.I.hsm_ser_lo; have hsm_ser_hi := C.I.hsm_ser_hi
  have hpa4_c : 5500000 ≤ pa4b := by omega
  have hsa4_c : 896 ≤ sa4b := by omega
  sym_call (C.I.verifyMacCall C.deps.pext trivial (fb + 392#64) (fb + 288#64) (fb + 256#64) (fb + 1136#64)
    C.T.tr2.remoteIdentityKey C.T.tr2.localIdentityKey C.T.mks.macKey pa4b sa4b)
  have hsimd := simdCsEq_step' hsimd hcs
  sym_open_inv as ⟨pa5, sa5, hpa5, hsa5⟩
  simp only [C.T.hmac', ↓reduceIte]
  sep_rw [open_mac_ok m.Block (fb + 392#64)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_open_inv as ⟨macTail, hmacTail⟩
  sym_steps
  sep_rw [open_sm_ct_pair m.Block C.I.smPtr C.I.dqSm C.I.sm C.I.smAddrs]
  sym_open_inv as ⟨ctPtr, hct63, hct_nz, hct_lt⟩
  sym_steps
  rw [bv64_1248_sub_144 fb, bv64_1248_sub_208 fb]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have h1040_24 := C.I.fb_add_bound (fb := fb) C.B.stkSz 1040#64 24
  have h1104_32 := C.I.fb_add_bound (fb := fb) C.B.stkSz 1104#64 32
  have h1168_16 := C.I.fb_add_bound (fb := fb) C.B.stkSz 1168#64 16
  have hck32 : (keyToBytes32 C.T.mks.cipherKey).length = 32 := by simp [keyToBytes32]
  have hiv16 : (blockToBytesLE C.T.mks.iv).length = 16 := by simp [blockToBytesLE]
  have hsm_ct_max := C.I.hsm_ct_max
  sym_call (C.deps.pext.aes256_cbc_decrypt_ok (fb + 1040#64) ctPtr (fb + 1104#64) (fb + 1168#64)
    C.I.dqSm .full .full C.I.sm.ciphertext (keyToBytes32 C.T.mks.cipherKey) (blockToBytesLE C.T.mks.iv) pa5 sa5)
  have hsimd := simdCsEq_step' hsimd hcs
  sym_open_inv as ⟨pa6, sa6, hpa6, hsa6⟩
  refine reaches_close_sm_ct m.Block C.I.smPtr ctPtr C.I.dqSm C.I.sm C.I.smAddrs (by sep_frame; exact Entails.rfl) ?_
  sep_rw [open_aes_ok pl m.Block (fb + 1040#64) (keyToBytes32 C.T.mks.cipherKey)
    (blockToBytesLE C.T.mks.iv) C.I.sm.ciphertext C.I.pt hct63 C.T.haes]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_open_inv as ⟨outPtr, hout_nz, hpt_lt, hout_bnd⟩
  sep_rw [expose_vecU8_for_borrow m.Block (fb + 232#64) C.T.tr2.pqrState]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_open_inv as ⟨oldPqrCap, oldPqrPtr, holdPqr_le, holdPqr_c63, holdPqr_nz, holdPqr_bnd, _, _⟩
  sym_steps
  sym_branch hbr_aes_err
  · exfalso; exact ofNat64_add_one_ne_zero hct63 (beq_iff_eq.mp hbr_aes_err)
  have h1040_q := ptsToU64_pair_u128 (fb + 1040#64) (BitVec.ofNat 64 C.I.sm.ciphertext.length) outPtr
  rw [BitVec.add_assoc] at h1040_q
  refine reaches_apply_sub (Entails.of_eq h1040_q) (by sep_frame; exact Entails.rfl) ?_
  split_seg (fb + 440#64) [408, 16, 8, 168]
  sym_steps
  sym_branch hcbz_pqr
  · have h0 := cbz_ofNat64_eq_zero holdPqr_c63 hcbz_pqr
    refine reaches_elim_vecU8_zero m.Block oldPqrPtr C.T.tr2.pqrState oldPqrCap h0 holdPqr_le
      (by sep_frame; exact Entails.rfl) ?_
    sym_bind_regs rb6
    exact Reaches.mono_pre
      (by dsimp only [rb6, Ctx.ext, TryDecryptExt, TryDecryptExtNoSm]; sep_frame; try exact Entails.rfl)
      (stage4b_apply_ret C rb6 outPtr spqrPtr oldPqrPtr macTail spqrCap oldPqrCap pa6 sa6
        (by dsimp only [SimdCsEq, rb6]; exact hsimd) hct63 hpt_lt hout_nz hout_bnd
        hspqr_le hspqr_c63 hspqr_nz hspqr_bnd hmacTail ⟨by omega, by omega, by omega, by omega⟩)
  · have hne : oldPqrCap ≠ 0 := fun h0 => by subst h0; simp at hcbz_pqr
    refine reaches_prep_free_optBuf m.Block oldPqrPtr C.T.tr2.pqrState oldPqrCap
      hne holdPqr_le holdPqr_c63 (by sep_frame; exact Entails.rfl) ?_
    sym_steps
    sym_call (dealloc_no_refund_in_rt_ctx m oldPqrPtr oldPqrCap pa6 sa6 C.deps.rt_pl C.deps.rt_ctx C.deps.m_ctx)
    have hsimd := simdCsEq_step' hsimd hcs
    sym_bind_regs rb6
    exact Reaches.mono_pre
      (by dsimp only [rb6, Ctx.ext, TryDecryptExt, TryDecryptExtNoSm]; sep_frame; try exact Entails.rfl)
      (stage4b_apply_ret C rb6 outPtr spqrPtr oldPqrPtr macTail spqrCap oldPqrCap pa6 sa6
        (by dsimp only [SimdCsEq, rb6]; exact hsimd) hct63 hpt_lt hout_nz hout_bnd
        hspqr_le hspqr_c63 hspqr_nz hspqr_bnd hmacTail ⟨by omega, by omega, by omega, by omega⟩)

/-! ## 3. Stage 3b (`0x5a4 → 0x628`) & Stage 3a (`0x3d8 → 0x5a4`): Fmt, ConsumeMk, SPQR, MKG -/

private theorem stage3b_spqr_mkg (C : Ctx ctx m abortPre) (rb5 : MachineRegs)
    (fmtPtr : BitVec 64) (mkgRaw88 fmtBytes smPad7 : List (BitVec 8))
    (fmtCap pa3b sa3b : Nat) (hsimd5 : SimdCsEq C.I.rb0 rb5)
    (hsm120 : C.I.smPtr.toNat + 120 ≤ 2 ^ 64) (hsmPad7 : smPad7.length = 7)
    (hmkg88_len : mkgRaw88.length = 88) (hmkg88_w0 : word32OfBytesLE mkgRaw88 0 = 1#32)
    (hhp3b : C.I.hpOk
      (2 * synProtocolOps.callPhys + synProtocolOps.spqrRecvPhys + mallocPhysCost C.I.sm.ciphertext.length)
      (2 * synProtocolOps.callSlots + synProtocolOps.spqrRecvSlots + mallocSlotsCost C.I.sm.ciphertext.length)
      pa3b sa3b) :
    let fb := C.fb
    Reaches onExit (pl.atomAddr bug11TryDecryptAtom.id + 0x5a4#64)
      (ctx ∗
       regsOwn { rb5 with
         sp := fb, x29 := fb + 1248#64, x19 := C.I.sretPtr,
         x20 := fb + 320#64, x21 := C.I.statePtr, x22 := C.I.smPtr, x23 := fb + 944#64,
         x24 := fb + 672#64, x25 := fb + 392#64,
         x26 := (word32OfBytesLE (mkgRaw88.drop 4) 0).zeroExtend 64 } ∗
       StackBelow fb C.stkRem ∗ ptsToUninit fb 8 ∗
       ptsToU64 (fb + 8#64) .full (word64OfBytesLE (mkgRaw88.drop 16) 0) ∗
       ptsToU64 (fb + 16#64) .full (word64OfBytesLE (mkgRaw88.drop 8) 0) ∗
       ptsToUninit (fb + 24#64) 4 ∗ C.hdr 1#32 ∗
       RatchetStateOwn m.Block (fb + 56#64) .full C.T.rs2 ∗
       RustVecU8Own m.Block (fb + 232#64) .full C.T.tr1.pqrState ∗
       IdentityKeyAt (fb + 256#64) .full C.T.tr1.localIdentityKey ∗
       IdentityKeyAt (fb + 288#64) .full C.T.tr1.remoteIdentityKey ∗
       ptsToUninit (fb + 320#64) 72 ∗ MkgSplit88At (fb + 392#64) mkgRaw88 ∗
       ptsToUninit (fb + 480#64) 192 ∗
       ptsTo (fb + 672#64) .full
         (leBytes128 (word128OfBytesLE (C.T.recvCkBs.drop 20) 0) ++
          leBytes128 (word128OfBytesLE C.T.recvCkBs 0)) ∗
       ptsToUninit (fb + 704#64) 48 ∗
       ptsTo (fb + 752#64) .full
         (leBytes128 (word128OfBytesLE (mkgRaw88.drop 24) 0) ++
          leBytes128 (word128OfBytesLE (mkgRaw88.drop 40) 0)) ∗
       ptsTo (fb + 784#64) .full
         (leBytes128 (word128OfBytesLE (mkgRaw88.drop 56) 0) ++
          leBytes128 (word128OfBytesLE (mkgRaw88.drop 72) 0)) ∗
       ptsToUninit (fb + 816#64) 224 ∗
       ptsTo (fb + 1040#64) .full (leBytes64 (BitVec.ofNat 64 fmtCap) ++ leBytes64 fmtPtr) ∗
       ptsToU64 (fb + 1056#64) .full (BitVec.ofNat 64 fmtBytes.length) ∗
       ptsToUninit (fb + 1064#64) 40 ∗
       ptsTo (fb + 1104#64) .full
         (leBytes128 (word128OfBytesLE (mkgRaw88.drop 24) 0) ++
          leBytes128 (word128OfBytesLE (mkgRaw88.drop 40) 0)) ∗
       ptsToUninit (fb + 1136#64) 112 ∗
       CalleeSavedStackAt 1248#64 fb C.I.rb0 ∗ C.extNoSm ∗
       SignalMessageParts m.Block C.I.smPtr C.I.dqSm C.I.sm C.I.smAddrs smPad7 ∗
       (ptsTo (fb + 392#64) .full mkgRaw88 -∗ MessageKeyGenValOwn m.Block (fb + 392#64) .full (.seed C.T.mkg)) ∗
       m.Heap pa3b sa3b)
      C.post := by
  intro fb
  obtain ⟨hpa3b, hsa3b, hpa_fin, hsa_fin⟩ := hhp3b
  have hcode := C.deps.code_td; have hfb16 := C.hfb16
  have v5b8 := C.deps.no_veneers 0x5b8; have v624 := C.deps.no_veneers 0x624
  have hstk_call : 262144 ≤ C.stkRem := C.B.stkCall
  have hsp : synProtocolOps.spqrRecvPhys =
      LibsignalBinary.Proofs.Spqr.PoolAlloc1a.SPQR_RECV_POOL_PHYS := rfl
  have hss : synProtocolOps.spqrRecvSlots =
      LibsignalBinary.Proofs.Spqr.PoolAlloc1a.SPQR_RECV_POOL_SLOTS := rfl
  dsimp only [Ctx.hdr, Ctx.extNoSm, TryDecryptExtNoSm, SignalMessageParts, MkgSplit88At]
  forget_u (fb + 1104#64) 32
  split_seg (fb + 1136#64) [16, 36, 60]; merge_seg (fb + 1104#64) [32, 16]
  sym_steps
  rw [bv64_1248_sub_144 fb]
  have h1104_al := C.I.fb_add_mod8 (fb := fb) C.B.stkSz 1104#64
  have h1104_30 := C.I.fb_add_bound (fb := fb) C.B.stkSz 1104#64 0x30
  have h1104_nz := C.I.fb_add_nz (fb := fb) C.B.stkSz 1104#64
  have h232_al := C.I.fb_add_mod8 (fb := fb) C.B.stkSz 232#64
  have h232_24 := C.I.fb_add_bound (fb := fb) C.B.stkSz 232#64 24
  have h232_nz := C.I.fb_add_nz (fb := fb) C.B.stkSz 232#64
  have hsm_nz := C.I.hsm_nz; have hsm_al := C.I.hsm_al
  have hsm_24 : C.I.smPtr.toNat + 24 ≤ 2 ^ 64 := by omega
  have hpqr_len := C.T.hpqr_len; have hsm_pqr_le := C.I.hsm_pqr_le
  have hpqr_val := C.T.hpqr_val
  have hpqr_term : synProtocolOps.spqrRecvTerminates C.T.tr1.pqrState C.I.sm.pqRatchet := C.T.hpqr_gr
  have hspqr_np := C.T.hspqr_np
  have hpa3b_spqr : synProtocolOps.spqrRecvPhys ≤ pa3b := by omega
  have hsa3b_spqr : synProtocolOps.spqrRecvSlots ≤ sa3b := by omega
  sym_call (C.deps.pext.spqr_recv_ok trivial (fb + 232#64) C.I.smPtr (fb + 1104#64) .full C.I.dqSm
    C.T.tr1.pqrState C.I.sm.pqRatchet pa3b sa3b)
  have hsimd := simdCsEq_step' hsimd5 hcs
  sym_open_inv as ⟨pa4a, sa4a, hpa4a, hsa4a⟩
  rw [C.T.hspqr']
  have h992_24 := C.I.fb_add_bound (fb := fb) C.B.stkSz 992#64 24
  sep_rw [open_spqr_recv_ok m.Block (fb + 1104#64) (fb + 992#64) C.T.spqrOut h992_24]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_open_inv as ⟨spqrCap, spqrPtr, optRaw24, hspqr_le, hspqr_c63, hspqr_nz, hspqr_bnd, hoptRaw24⟩
  split_seg (fb + 816#64) [176, 16, 8, 24]
  sym_steps
  sym_branch hbr_spqr_err
  · exfalso; exact ofNat64_add_one_ne_zero hspqr_c63 (beq_iff_eq.mp hbr_spqr_err)
  sym_steps to 0x5f8
  forget_u (fb + 40#64) 4; merge_seg (fb + 40#64) [4, 4]
  sym_steps
  rw [bv64_1248_sub_144 fb, bv64_1248_sub_256 fb, show BitVec.truncate 32 1#64 = 1#32 from rfl]
  have hopt_w := pack_opt24_wand m.Block (fb + 992#64) C.T.spqrOut.key hoptRaw24
  have hmkg_w := pack_mkg88_wand m.Block (fb + 392#64) C.T.mkg hmkg88_len hmkg88_w0
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hopt_w hmkg_w
  refine reaches_apply_sub hopt_w (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub hmkg_w (by dsimp only [MkgSplit88At]; sep_frame; exact Entails.rfl) ?_
  forget_u (fb + 1104#64) 8; forget_u (fb + 1112#64) 16
  forget_u (fb + 1128#64) 16; forget_u (fb + 1144#64) 8
  merge_seg (fb + 1104#64) [8, 16, 16, 8, 36]
  have h392_al := C.I.fb_add_mod8 (fb := fb) C.B.stkSz 392#64
  have h392_88 := C.I.fb_add_bound (fb := fb) C.B.stkSz 392#64 88
  have h992_al := C.I.fb_add_mod8 (fb := fb) C.B.stkSz 992#64
  have h1104_54 := C.I.fb_add_bound (fb := fb) C.B.stkSz 1104#64 0x54
  have hsalt := C.T.hsalt; have hmkg_k := C.T.hmkg_k; have hmkg_s := C.T.hmkg_s
  sym_call (C.deps.pext.mkg_generate_keys_ok trivial (fb + 392#64) (fb + 992#64) (fb + 1104#64)
    (.seed C.T.mkg) C.T.spqrOut.key C.T.salt pa4a sa4a)
  have hsimd := simdCsEq_step' hsimd hcs
  sym_open_inv as ⟨pa4b, sa4b, hpa4b, hsa4b⟩
  refine reaches_pack_sm m.Block C.I.smPtr C.I.dqSm C.I.sm C.I.smAddrs smPad7 hsm120 hsmPad7
    (by unfold SignalMessageParts; sep_frame; exact Entails.rfl) ?_
  forget_u (fb + 8#64) 8; forget_u (fb + 672#64) 32; forget_u (fb + 752#64) 32
  forget_u (fb + 784#64) 32; forget_u (fb + 1040#64) 16; forget_u (fb + 1056#64) 8
  split_seg (fb + 392#64) [48, 40]
  merge_seg (fb + 440#64) [40, 192, 32, 48, 32, 32, 176, 24, 24]
  merge_seg (fb + 1040#64) [16, 8]
  sep_rw [(by unfold MessageKeysAt; exact Entails.rfl : MessageKeysAt (fb + 1104#64) .full C.T.mks ⊢ _)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_open_inv as ⟨_⟩
  sym_bind_regs rb4
  exact Reaches.mono_pre
    (by dsimp only [rb4, Ctx.ext, TryDecryptExt, TryDecryptExtNoSm]; sep_frame; try exact Entails.rfl)
    (stage4a_mac_aes C rb4 spqrPtr spqrCap pa4b sa4b (by dsimp only [SimdCsEq, rb4]; exact hsimd)
      hspqr_le hspqr_c63 hspqr_nz hspqr_bnd ⟨by omega, by omega, by omega, by omega⟩)

private theorem stage3a_fmt_cmk (C : Ctx ctx m abortPre) (rb3 : MachineRegs) (pa3 sa3 : Nat)
    (hx28 : rb3.x28.truncate 32 = word32OfBytesLE (C.T.recvCkBs.drop 16) 0)
    (hsimd3 : SimdCsEq C.I.rb0 rb3)
    (hhp3 : C.I.hpOk
      (3 * synProtocolOps.callPhys + synProtocolOps.consumeMkPhys + synProtocolOps.spqrRecvPhys +
        mallocPhysCost C.I.sm.ciphertext.length)
      (3 * synProtocolOps.callSlots + synProtocolOps.consumeMkSlots + synProtocolOps.spqrRecvSlots +
        mallocSlotsCost C.I.sm.ciphertext.length)
      pa3 sa3) :
    let fb := C.fb
    Reaches onExit (pl.atomAddr bug11TryDecryptAtom.id + 0x3d8#64)
      (ctx ∗
       regsOwn { rb3 with
         sp := fb, x29 := fb + 1248#64, x19 := C.I.sretPtr,
         x20 := fb + 320#64, x21 := C.I.statePtr, x22 := C.I.smPtr, x23 := fb + 944#64,
         x24 := fb + 672#64, x25 := fb + 392#64 } ∗
       StackBelow fb C.stkRem ∗ ptsToUninit fb 28 ∗ C.hdr C.I.sm.counter ∗
       TripleRatchetOwn m.Block (fb + 56#64) .full C.T.tr1 ∗
       ptsToUninit (fb + 320#64) 352 ∗
       ptsToU128 (fb + 672#64) .full (word128OfBytesLE (C.T.recvCkBs.drop 20) 0) ∗
       ptsToU128 (fb + 688#64) .full (word128OfBytesLE C.T.recvCkBs 0) ∗
       ptsToUninit (fb + 704#64) 544 ∗
       CalleeSavedStackAt 1248#64 fb C.I.rb0 ∗ C.ext ∗ m.Heap pa3 sa3)
      C.post := by
  intro fb
  obtain ⟨hpa3, hsa3, hpa_fin, hsa_fin⟩ := hhp3
  have hcode := C.deps.code_td; have hfb16 := C.hfb16
  have v41c := C.deps.no_veneers 0x41c; have v448 := C.deps.no_veneers 0x448
  have v5a0 := C.deps.no_veneers 0x5a0
  have hstk_call : 262144 ≤ C.stkRem := C.B.stkCall
  have hstk_free : m.freeStackNeed ≤ C.stkRem := C.B.stkFree
  have hcp : synProtocolOps.callPhys = 5500000 := rfl
  have hcs_o : synProtocolOps.callSlots = 896 := rfl
  dsimp only [Ctx.hdr, Ctx.ext, TryDecryptExt, TryDecryptExtNoSm]
  have h672_32 := ptsTo_pair128_eq (fb + 672#64)
    (word128OfBytesLE (C.T.recvCkBs.drop 20) 0) (word128OfBytesLE C.T.recvCkBs 0)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h672_32
  refine reaches_apply_sub (Entails.of_eq h672_32.symm) (by sep_frame; exact Entails.rfl) ?_
  split_seg (fb + 704#64) [16, 4, 16, 12, 32, 32, 128, 8, 8, 8, 72, 16, 8, 40, 144]
  sym_steps
  rw [bv64_1248_sub_208 fb, C.deps.vt_fmt]
  have hfmt_str_pair := ptsTo_pair64_eq (fb + 1040#64) .full 0#64 1#64
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hfmt_str_pair
  refine reaches_apply_sub (Entails.of_eq hfmt_str_pair) (by sep_frame; exact Entails.rfl) ?_
  have hvt_or : pl.atomAddr lanon_0e93aae8a0e82aa84a1b3de7af9ca450_161Atom.id =
        pl.atomAddr lanon_0e93aae8a0e82aa84a1b3de7af9ca450_161Atom.id ∨
      pl.atomAddr lanon_0e93aae8a0e82aa84a1b3de7af9ca450_161Atom.id =
        pl.atomAddr LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_115Atom.id :=
    Or.inl rfl
  have h944_al := C.I.fb_add_mod8 (fb := fb) C.B.stkSz 944#64
  have h944_24 := C.I.fb_add_bound (fb := fb) C.B.stkSz 944#64 24
  have h1040_al := C.I.fb_add_mod8 (fb := fb) C.B.stkSz 1040#64
  have h1040_24 := C.I.fb_add_bound (fb := fb) C.B.stkSz 1040#64 24
  have hsname_le := C.I.hsname_le
  have hpa3_c : 5500000 ≤ pa3 := by omega
  have hsa3_c : 896 ≤ sa3 := by omega
  sym_call (C.deps.fmt_ok C.I.senderPtr (fb + 944#64) (fb + 1040#64)
    (pl.atomAddr lanon_0e93aae8a0e82aa84a1b3de7af9ca450_161Atom.id)
    C.I.dqS C.I.senderName C.I.senderDev32 pa3 sa3)
  have hsimd := simdCsEq_step' hsimd3 hcs
  sym_open_inv as ⟨pa3a, sa3a, fmtBytes, hfmt_ret0, hpa3a, hsa3a⟩
  sep_rw [expose_vecU8_for_borrow m.Block (fb + 1040#64) fmtBytes]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_open_inv as ⟨fmtCap, fmtPtr, hfmt_le, hfmt_c63, hfmt_nz, hfmt_bnd, hfmt_len63, hfmt_va⟩
  have hfmt_pair := ptsTo_pair64_eq (fb + 1040#64) .full (BitVec.ofNat 64 fmtCap) fmtPtr
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hfmt_pair
  refine reaches_apply_sub (Entails.of_eq hfmt_pair.symm) (by sep_frame; exact Entails.rfl) ?_
  have hck704 := pack_chainKeyAt_36 (fb + 704#64) C.T.recvCk (C.I.fb_add_bound (fb := fb) C.B.stkSz 704#64 36)
  simp only [BitVec.add_assoc, BitVec.reduceAdd, ← hx28] at hck704
  refine reaches_apply_sub hck704 (by sep_frame; exact Entails.rfl) ?_
  sep_rw [(by unfold TripleRatchetOwn; exact Entails.rfl : TripleRatchetOwn m.Block (fb + 56#64) .full C.T.tr1 ⊢ _)]
  sym_open_inv as ⟨_⟩
  sep_rw [(by unfold SignalMessageOwn; exact Entails.rfl : SignalMessageOwn m.Block C.I.smPtr C.I.dqSm C.I.sm C.I.smAddrs ⊢ _)]
  sym_open_inv as ⟨smPad7, hsm120, hsmPad7⟩
  split_seg (fb + 320#64) [72, 88, 192]
  sym_branch hbr_fmt
  · exfalso; simp [hfmt_ret0] at hbr_fmt
  sym_steps
  set rcChs1 := C.T.tr1.ratchet.receiverChains.map ProtoChainData.ofReceiverChain
  have hrc1_match := recvChainsMatchKeys_map_ofReceiverChain C.T.tr1.ratchet.receiverChains
  have hrc1_get : rcChs1[C.T.tr.ratchet.receiverChains.length]? = some C.T.ch0 := by
    dsimp only [rcChs1]; rw [List.getElem?_map, C.T.hget_ci]; rfl
  sep_rw [Entails.of_eq (ratchetStateOwn_eq_proto m.Block (fb + 56#64) .full C.T.tr1.ratchet)]
  have h392_al := C.I.fb_add_mod8 (fb := fb) C.B.stkSz 392#64
  have h392_58 := C.I.fb_add_bound (fb := fb) C.B.stkSz 392#64 0x58
  have hctr_tr : (BitVec.zeroExtend 64 C.I.sm.counter).truncate 32 = C.T.recvCk.index := by
    rw [trunc32_zext64, C.T.hctr0, C.T.hrecv_idx0]
  have hsm_ctr_idx : C.I.sm.counter = C.T.recvCk.index := C.T.hctr0.trans C.T.hrecv_idx0.symm
  have hmt_tr : (BitVec.zeroExtend 64 (C.I.rb0.x5.truncate 32)).truncate 8 = messageTypeByte .whisper := by
    rw [trunc8_zext64_trunc32, C.I.hmsg_mt]
  have hmaxj64 : C.T.tr1.ratchet.maxForwardJumps < 2 ^ 64 := by
    change C.T.tr.ratchet.maxForwardJumps < 2 ^ 64; have := C.T.hmaxj; omega
  have hidx_ne_all1 : C.T.recvCk.index ≠ BitVec.allOnes 32 := by rw [C.T.hrecv_idx0]; decide
  have hfind_ci := C.T.hfind_ci
  have hpa3a_cmk : 2 * mallocPhysCost 32 ≤ pa3a := by have := C.B.cmkP2; omega
  have hsa3a_cmk : 2 * mallocSlotsCost 32 ≤ sa3a := by have := C.B.cmkS2; omega
  sym_call (C.deps.consume_mk_proto (fb + 392#64) (fb + 56#64) (C.I.smPtr + 0x38#64)
    (fb + 704#64) fmtPtr C.I.dqSm .full C.T.tr1.ratchet rcChs1 C.I.sm.senderRatchetKey C.T.recvCk
    .whisper fmtBytes C.T.tr.ratchet.receiverChains.length C.T.ch0 pa3a sa3a)
  have hsimd := simdCsEq_step' hsimd hcs
  set pa3b := pa3a - 2 * mallocPhysCost 32
  set sa3b := sa3a - 2 * mallocSlotsCost 32
  have hpa3b : pa3a - synProtocolOps.consumeMkPhys ≤ pa3b := by have := C.B.cmkP2; omega
  have hsa3b : sa3a - synProtocolOps.consumeMkSlots ≤ sa3b := by have := C.B.cmkS2; omega
  sep_rw [Entails.of_eq (C.T.hrs2_proto_eq m.Block (fb + 56#64))]
  sep_rw [open_cmk_ok_split88 m.Block (fb + 392#64) C.T.mkg]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_open_inv as ⟨mkgRaw88, hmkg88_len, hmkg88_w0⟩
  dsimp only [MkgSplit88At]
  split_seg fb [8, 16, 4]; split_seg (fb + 1104#64) [32, 112]
  sym_steps
  have h8_pair := ptsTo_pair64_eq (fb + 8#64) .full
    (word64OfBytesLE (mkgRaw88.drop 16) 0) (word64OfBytesLE (mkgRaw88.drop 8) 0)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h8_pair
  refine reaches_apply_sub (Entails.of_eq h8_pair) (by sep_frame; exact Entails.rfl) ?_
  merge_seg (fb + 704#64) [36, 12]
  merge_seg (fb + 816#64) [128, 24, 72]
  sym_branch hcbz_fmt
  · have h0 := cbz_ofNat64_eq_zero hfmt_c63 hcbz_fmt
    refine reaches_elim_vecU8_zero m.Block fmtPtr fmtBytes fmtCap h0 hfmt_le
      (by sep_frame; exact Entails.rfl) ?_
    sym_bind_regs rb5
    exact Reaches.mono_pre
      (by dsimp only [rb5, Ctx.hdr, Ctx.extNoSm, TryDecryptExtNoSm, SignalMessageParts, MkgSplit88At]
          simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_cancel)
      (stage3b_spqr_mkg C rb5 fmtPtr mkgRaw88 fmtBytes smPad7 fmtCap pa3b sa3b
        (by dsimp only [SimdCsEq, rb5]; exact hsimd) hsm120 hsmPad7 hmkg88_len hmkg88_w0
        ⟨by omega, by omega, by omega, by omega⟩)
  · have hne : fmtCap ≠ 0 := fun h0 => by subst h0; simp at hcbz_fmt
    refine reaches_prep_free_optBuf m.Block fmtPtr fmtBytes fmtCap hne hfmt_le hfmt_c63
      (by sep_frame; exact Entails.rfl) ?_
    sym_steps
    sym_call (dealloc_no_refund_in_rt_ctx m fmtPtr fmtCap pa3b sa3b C.deps.rt_pl C.deps.rt_ctx C.deps.m_ctx)
    have hsimd := simdCsEq_step' hsimd hcs
    sym_bind_regs rb5
    exact Reaches.mono_pre
      (by dsimp only [rb5, Ctx.hdr, Ctx.extNoSm, TryDecryptExtNoSm, SignalMessageParts, MkgSplit88At]
          simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_cancel)
      (stage3b_spqr_mkg C rb5 fmtPtr mkgRaw88 fmtBytes smPad7 fmtCap pa3b sa3b
        (by dsimp only [SimdCsEq, rb5]; exact hsimd) hsm120 hsmPad7 hmkg88_len hmkg88_w0
        ⟨by omega, by omega, by omega, by omega⟩)

/-! ## 4. Stage 2c (`0x908 → 0x3d8`), Stage 2b (`0x814 → 0x908`), Stage 2a (`0x4e0 → 0x814`): Bug 11 Recv-Only DH Step -/

private theorem stage2c_push_pack (C : Ctx ctx m abortPre) (rb9 : MachineRegs)
    (pkTmpPtr pkVecPtr rcBuf' : BitVec 64) (trPad4 smPad7 : List (BitVec 8))
    (rcCap' paG saG : Nat)
    (hx28 : rb9.x28.truncate 32 = word32OfBytesLE (C.T.recvCkBs.drop 16) 0)
    (hsimd9 : SimdCsEq C.I.rb0 rb9)
    (htrPad4 : trPad4.length = 4) (hsm120 : C.I.smPtr.toNat + 120 ≤ 2 ^ 64) (hsmPad7 : smPad7.length = 7)
    (hpkTmp_nz : pkTmpPtr ≠ 0#64) (hpkVec_nz : pkVecPtr ≠ 0#64) (hpkVec_bnd : pkVecPtr.toNat + 33 ≤ 2 ^ 64)
    (hrc_lt' : C.T.rcChs0.length + 1 ≤ rcCap') (hrc_c63' : rcCap' < 2 ^ 63)
    (hrc_104c63' : 104 * rcCap' < 2 ^ 63) (hrc_nz' : rcBuf' ≠ 0#64)
    (hrc_al' : rcBuf'.toNat % 8 = 0) (hrc_bnd' : rcBuf'.toNat + 104 * rcCap' ≤ 2 ^ 64)
    (hhpG : C.I.hpOk
      (3 * synProtocolOps.callPhys + synProtocolOps.consumeMkPhys + synProtocolOps.spqrRecvPhys +
        mallocPhysCost C.I.sm.ciphertext.length)
      (3 * synProtocolOps.callSlots + synProtocolOps.consumeMkSlots + synProtocolOps.spqrRecvSlots +
        mallocSlotsCost C.I.sm.ciphertext.length)
      paG saG) :
    let fb := C.fb
    Reaches onExit (pl.atomAddr bug11TryDecryptAtom.id + 0x908#64)
      (ctx ∗
       regsOwn { rb9 with
         sp := fb, x29 := fb + 1248#64, x19 := C.I.sretPtr, x20 := pkVecPtr,
         x21 := C.I.statePtr, x22 := C.I.smPtr, x23 := fb + 944#64, x24 := fb + 672#64,
         x25 := fb + 392#64, x26 := 33#64, x27 := BitVec.ofNat 64 C.T.rcChs0.length } ∗
       StackBelow fb C.stkRem ∗
       ptsToUninit fb 16 ∗ ptsToU64 (fb + 16#64) .full pkTmpPtr ∗
       ptsToUninit (fb + 24#64) 4 ∗ C.hdr C.I.sm.counter ∗
       ptsToU64 (fb + 56#64) .full (BitVec.ofNat 64 rcCap') ∗
       ptsToU64 (fb + 64#64) .full rcBuf' ∗
       ptsToU64 (fb + 72#64) .full (BitVec.ofNat 64 C.T.rcChs0.length) ∗
       ProtoChainSliceOwn m.Block rcBuf' .full C.T.rcChs0 ∗
       ptsToUninit (rcBuf' + BitVec.ofNat 64 (104 * C.T.rcChs0.length))
         (104 * rcCap' - 104 * C.T.rcChs0.length) ∗ m.Block rcBuf' (104 * rcCap') ∗
       C.trTail2bc trPad4 ∗ ptsToUninit (fb + 320#64) 72 ∗
       LibsignalBinary.Proofs.Protocol.DefsLayout.OptProtoChainKeyOwn m.Block (fb + 392#64) .full
         (some (.ofChainKey C.T.recvCk)) ∗
       C.scratch2bc ∗ CalleeSavedStackAt 1248#64 fb C.I.rb0 ∗
       ptsTo pkTmpPtr .full C.I.sm.senderRatchetKey.serialize ∗ m.Block pkTmpPtr 33 ∗
       ptsTo pkVecPtr .full C.I.sm.senderRatchetKey.serialize ∗ m.Block pkVecPtr 33 ∗
       C.extNoSm ∗ SignalMessageParts m.Block C.I.smPtr C.I.dqSm C.I.sm C.I.smAddrs smPad7 ∗
       m.Heap paG saG)
      C.post := by
  intro fb
  have hcode := C.deps.code_td; have hfb16 := C.hfb16
  have v960 := C.deps.no_veneers 0x960
  have hstk_free : m.freeStackNeed ≤ C.stkRem := C.B.stkFree
  dsimp only [Ctx.hdr, Ctx.trTail2bc, Ctx.scratch2bc, Ctx.extNoSm, TryDecryptExtNoSm]
  set dst := rcBuf' + BitVec.ofNat 64 (104 * C.T.rcChs0.length)
  have hdst_104 : dst.toNat + 104 ≤ 2 ^ 64 := by
    dsimp only [dst]
    rw [BitVec.toNat_add, LibsignalBinary.Proofs.Cli.HandshakeClone0.ofNat64_toNat (by omega),
        Nat.mod_eq_of_lt (by omega)]; omega
  rw [split_protoChain_slot rcBuf' C.T.rcChs0.length rcCap' hrc_lt' hrc_104c63']
  split_seg dst [16, 16, 16, 16, 8, 16, 16]
  have hdst72_32 : (dst + 72#64).toNat + 32 ≤ 2 ^ 64 := bv64_add_bound hdst_104 (by decide) (by decide)
  sep_rw [reloc_optChainKey m.Block .full (some (.ofChainKey C.T.recvCk)) (fb + 392#64) (dst + 72#64) hdst72_32]
  sym_open_inv as ⟨ckPbRaw32, hckPb32⟩
  rw [ptsTo_split32_2Q (fb + 392#64) .full ckPbRaw32 hckPb32]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_steps to 0x914
  rw [show rcBuf' + BitVec.ofNat 64 C.T.rcChs0.length *
      BitVec.zeroExtend 64 (BitVec.truncate 32 104#64) = dst from
      madd_104_zext C.T.rcChs0.length rcBuf' (by omega)]
  sym_steps
  rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) = 1#64 by decide,
      show BitVec.zeroExtend 64 (BitVec.truncate 32 8#64) = 8#64 by decide,
      ptsTo_pair64_eq dst .full 33#64 pkVecPtr, ptsTo_pair64_eq (dst + 16#64) .full 33#64 0#64,
      ptsTo_pair64_eq (dst + 32#64) .full 1#64 0#64, ptsTo_pair64_eq (dst + 48#64) .full 0#64 8#64]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hpk33 : C.I.sm.senderRatchetKey.serialize.length = 33 := by
    simp [PublicKey.serialize, C.I.sm.senderRatchetKey.bytes.toList_length]
  refine reaches_forget_ptsTo pkTmpPtr 33 (by sep_frame; exact Entails.rfl) hpk33 ?_
  sym_call (dealloc_no_refund_in_rt_ctx m pkTmpPtr 33 paG saG C.deps.rt_pl C.deps.rt_ctx C.deps.m_ctx)
  have hsimd9 := simdCsEq_step' hsimd9 hcs
  have hlen_lt6 : (BitVec.ofNat 64 C.T.rcChs0.length + 1#64).toNat < 6 :=
    len_add1_lt6 (by have := C.T.hlen_le; simp [List.length_map]; omega)
  split_seg (fb + 464#64) [208, 32, 48]
  sym_steps
  sym_branch hbr_lt6
  swap
  · exfalso; rw [decide_eq_false_iff_not, BitVec.lt_def] at hbr_lt6; exact hbr_lt6 hlen_lt6
  sym_steps to 0x3d8
  have h672_split := ptsTo_pair128_eq (fb + 672#64)
    (word128OfBytesLE (C.T.recvCkBs.drop 20) 0) (word128OfBytesLE C.T.recvCkBs 0)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h672_split
  refine reaches_apply_sub (Entails.of_eq h672_split) (by sep_frame; exact Entails.rfl) ?_
  have hsk_e := rustVecU8Own_empty m.Block (dst + 24#64) (bv64_add_bound hdst_104 (by decide) (by decide))
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hsk_e
  have hvec_rc1 := pack_vecProtoChain_append_slot m.Block (fb + 56#64) rcBuf' pkVecPtr rcCap'
    C.T.rcChs0 C.I.sm.senderRatchetKey [] C.T.recvCk ckPbRaw32
    (ptsToU64 (dst + 24#64) .full 0#64 ∗ ptsToU64 (dst + 32#64) .full 1#64 ∗ ptsToU64 (dst + 40#64) .full 0#64)
    hsk_e (C.I.fb_add_bound (fb := fb) C.B.stkSz 56#64 24) hrc_lt' hrc_c63' hrc_104c63'
    hrc_nz' hrc_al' hrc_bnd' hpkVec_nz hpkVec_bnd hckPb32
  have hrc1_map : C.T.rcChs0 ++ [ProtoChainData.mk C.I.sm.senderRatchetKey.serialize [] []
      (some (.ofChainKey C.T.recvCk))] = C.T.rs1.receiverChains.map .ofReceiverChain := by
    simp [ProtoChainData.ofReceiverChain]
  dsimp only at hvec_rc1
  rw [show (fb + 56#64) + 8#64 = fb + 64#64 by bv_omega,
      show (fb + 56#64) + 16#64 = fb + 72#64 by bv_omega, hrc1_map] at hvec_rc1
  refine reaches_apply_sub hvec_rc1 (by sep_frame; exact Entails.rfl) ?_
  have hsc_p := pack_optSenderChain_repack (fb + 80#64) C.T.oldSc
    (C.I.fb_add_bound (fb := fb) C.B.stkSz 80#64 104)
  rw [← C.T.hsc] at hsc_p
  have hrk_p := pack_rk32_4_8_16_4 (fb + 184#64) C.T.rk1Bs C.T.hrk1_32
  have htr1_p := pack_tripleRatchetProto_full m.Block (fb + 56#64) C.T.tr1
    (C.T.rs1.receiverChains.map .ofReceiverChain) trPad4
    (C.I.fb_add_bound (fb := fb) C.B.stkSz 56#64 264) htrPad4
  rw [← tripleRatchetOwn_eq_proto] at htr1_p
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hsc_p hrk_p htr1_p
  refine reaches_apply_sub hsc_p (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub (Entails.of_eq hrk_p) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub htr1_p (by sep_frame; exact Entails.rfl) ?_
  refine reaches_pack_sm m.Block C.I.smPtr C.I.dqSm C.I.sm C.I.smAddrs smPad7 hsm120 hsmPad7
    (by sep_frame; exact Entails.rfl) ?_
  forget_u (fb + 16#64) 8; merge_seg fb [16, 8, 4]
  forget_u (fb + 392#64) 16; forget_u (fb + 408#64) 16; forget_u (fb + 424#64) 4
  forget_u (fb + 428#64) 16; forget_u (fb + 444#64) 4; forget_u (fb + 448#64) 16
  merge_seg (fb + 320#64) [72, 16, 16, 4, 16, 4, 16, 208]
  rw [chainKeyAt_eq_ptsTo36 (fb + 752#64) .full C.T.recvCk]; sym_open_inv as ⟨_⟩
  forget_u (fb + 752#64) 36; forget_u (fb + 816#64) 16; forget_u (fb + 944#64) 32
  sep_rw [(by unfold PrivateKeyAt; exact Entails.rfl : PrivateKeyAt (fb + 1040#64) .full C.T.oldSc.ratchetKey.privateKey ⊢ _)]
  sym_open_inv as ⟨_⟩
  refine reaches_forget_ptsTo (fb + 1040#64) 32 (by sep_frame; exact Entails.rfl)
    C.T.oldSc.ratchetKey.privateKey.bytes.toList_length ?_
  forget_u (fb + 1072#64) 16; forget_u (fb + 1088#64) 32; forget_u (fb + 1200#64) 16
  merge_seg (fb + 704#64) [48, 36, 28, 16, 112, 32]
  merge_seg (fb + 976#64) [64, 32, 16, 32, 80, 16, 32]
  merge_seg (fb + 704#64) [272, 272]
  sym_bind_regs rb3
  exact Reaches.mono_pre
    (by dsimp only [rb3, Ctx.hdr, Ctx.ext, TryDecryptExt, TryDecryptExtNoSm]; sep_frame; try exact Entails.rfl)
    (stage3a_fmt_cmk C rb3 paG saG (by dsimp only [rb3]; exact hx28)
      (by dsimp only [SimdCsEq, rb3]; exact hsimd9) hhpG)

private theorem stage2b_pb_grow (C : Ctx ctx m abortPre) (rb2b : MachineRegs)
    (pkTmpPtr pkVecPtr : BitVec 64) (trPad4 smPad7 : List (BitVec 8)) (pa2b sa2b : Nat)
    (hx28 : rb2b.x28.truncate 32 = word32OfBytesLE (C.T.recvCkBs.drop 16) 0)
    (hsimd : SimdCsEq C.I.rb0 rb2b)
    (htrPad4 : trPad4.length = 4) (hsm120 : C.I.smPtr.toNat + 120 ≤ 2 ^ 64) (hsmPad7 : smPad7.length = 7)
    (hpkTmp_nz : pkTmpPtr ≠ 0#64) (hpkVec_nz : pkVecPtr ≠ 0#64) (hpkVec_bnd : pkVecPtr.toNat + 33 ≤ 2 ^ 64)
    (hhp2b : C.I.hpOk
      (4 * synProtocolOps.callPhys + synProtocolOps.consumeMkPhys + synProtocolOps.spqrRecvPhys +
        mallocPhysCost 32 + mallocPhysCost C.I.sm.ciphertext.length)
      (4 * synProtocolOps.callSlots + synProtocolOps.consumeMkSlots + synProtocolOps.spqrRecvSlots +
        mallocSlotsCost 32 + mallocSlotsCost C.I.sm.ciphertext.length)
      pa2b sa2b) :
    let fb := C.fb
    Reaches onExit (pl.atomAddr bug11TryDecryptAtom.id + 0x814#64)
      (ctx ∗
       regsOwn { rb2b with
         sp := fb, x29 := fb + 1248#64, x19 := C.I.sretPtr, x20 := pkVecPtr,
         x21 := C.I.statePtr, x22 := C.I.smPtr, x23 := fb + 944#64, x24 := fb + 672#64,
         x25 := fb + 392#64, x26 := 33#64 } ∗
       StackBelow fb C.stkRem ∗
       ptsToUninit fb 16 ∗ ptsToU64 (fb + 16#64) .full pkTmpPtr ∗
       ptsToUninit (fb + 24#64) 4 ∗ C.hdr C.I.sm.counter ∗
       VecProtoChainOwn m.Block (fb + 56#64) .full C.T.rcChs0 ∗
       C.trTail2bc trPad4 ∗ ptsToUninit (fb + 320#64) 72 ∗ ptsToUninit (fb + 392#64) 32 ∗
       C.scratch2bc ∗ CalleeSavedStackAt 1248#64 fb C.I.rb0 ∗
       ptsTo pkTmpPtr .full C.I.sm.senderRatchetKey.serialize ∗ m.Block pkTmpPtr 33 ∗
       ptsTo pkVecPtr .full C.I.sm.senderRatchetKey.serialize ∗ m.Block pkVecPtr 33 ∗
       C.extNoSm ∗ SignalMessageParts m.Block C.I.smPtr C.I.dqSm C.I.sm C.I.smAddrs smPad7 ∗
       m.Heap pa2b sa2b)
      C.post := by
  intro fb
  obtain ⟨hpa2b, hsa2b, hpa_fin, hsa_fin⟩ := hhp2b
  have hcode := C.deps.code_td; have hfb16 := C.hfb16
  have v8ec := C.deps.no_veneers 0x8ec; have v904 := C.deps.no_veneers 0x904
  have hstk_call : 262144 ≤ C.stkRem := C.B.stkCall
  have hstk_m48 : 48 + m.mallocStackNeed ≤ C.stkRem := C.B.stkM48
  have hcp : synProtocolOps.callPhys = 5500000 := rfl
  have hcs_o : synProtocolOps.callSlots = 896 := rfl
  dsimp only [Ctx.scratch2bc]
  sym_steps
  have h392_32 := C.I.fb_add_bound (fb := fb) C.B.stkSz 392#64 32
  have hpa_pb : mallocPhysCost 32 ≤ pa2b := by omega
  have hsa_pb : mallocSlotsCost 32 ≤ sa2b := by omega
  sym_call (C.deps.pext.chain_key_to_pb_ok (fb + 392#64) (fb + 752#64) .full C.T.recvCk pa2b sa2b)
  have hsimd := simdCsEq_step' hsimd hcs
  set pa2c := pa2b - mallocPhysCost 32; set sa2c := sa2b - mallocSlotsCost 32
  sep_rw [(by unfold VecProtoChainOwn; exact Entails.rfl :
      VecProtoChainOwn m.Block (fb + 56#64) .full C.T.rcChs0 ⊢ _)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, ↓reduceIte]
  sym_open_inv as ⟨rcCap, rcBuf, _, hrc_le, hrc_c63, hrc_104c63, hrc_nz, hrc_al, hrc_bnd⟩
  sym_steps
  sym_branch hgrow
  · have hne : C.T.rcChs0.length ≠ rcCap := fun heq => by simp [heq] at hgrow
    have hcap_ne0 : rcCap ≠ 0 := by omega
    simp only [hcap_ne0, ↓reduceIte, show 104 * (rcCap - C.T.rcChs0.length) =
      104 * rcCap - 104 * C.T.rcChs0.length by omega]
    sym_bind_regs rb9
    exact Reaches.mono_pre (by dsimp only [rb9, Ctx.scratch2bc]; sep_frame; try exact Entails.rfl)
      (stage2c_push_pack C rb9 pkTmpPtr pkVecPtr rcBuf trPad4 smPad7 rcCap pa2c sa2c
        (by dsimp only [rb9]; exact hx28) (by dsimp only [SimdCsEq, rb9]; exact hsimd)
        htrPad4 hsm120 hsmPad7 hpkTmp_nz hpkVec_nz hpkVec_bnd
        (by omega) hrc_c63 hrc_104c63 hrc_nz hrc_al hrc_bnd
        ⟨by omega, by omega, by omega, by omega⟩)
  · have heq := bne_ofNat64_eq (by omega) hrc_c63 hgrow
    have hcap_le1000 : rcCap ≤ 1000 := by have := C.T.hlen_le; simp [List.length_map] at heq; omega
    have h56_al := C.I.fb_add_mod8 (fb := fb) C.B.stkSz 56#64
    have h56_16 := C.I.fb_add_bound (fb := fb) C.B.stkSz 56#64 16
    have hpaG_need : 5500000 ≤ pa2c := by omega
    have hsaG_need : 896 ≤ sa2c := by omega
    sep_rw [expose_protoChainSlice_for_grow m.Block rcBuf rcCap C.T.rcChs0 hrc_le hrc_104c63]
    sym_open_inv as ⟨usedBytes, B_rest, hused_len, hB_repack⟩
    sym_steps
    sym_call (C.deps.pext.grow_one_chain_ok (fb + 56#64) rcBuf rcCap usedBytes pa2c sa2c hcap_le1000)
    have hsimd := simdCsEq_step' hsimd hcs
    sym_open_inv as ⟨rcCap', rcBuf', paG, saG, hgt', hrc_c63', hrc_104c63', hrc_nz', hrc_al', hrc_bnd', hpaG, hsaG⟩
    refine reaches_apply_sub (hB_repack rcBuf' (by omega)) (by sep_frame; exact Entails.rfl) ?_
    rw [hused_len]
    sym_bind_regs rb9
    exact Reaches.mono_pre (by dsimp only [rb9, Ctx.scratch2bc]; sep_frame; try exact Entails.rfl)
      (stage2c_push_pack C rb9 pkTmpPtr pkVecPtr rcBuf' trPad4 smPad7 rcCap' paG saG
        (by dsimp only [rb9]; exact hx28) (by dsimp only [SimdCsEq, rb9]; exact hsimd)
        htrPad4 hsm120 hsmPad7 hpkTmp_nz hpkVec_nz hpkVec_bnd
        (by omega) hrc_c63' hrc_104c63' hrc_nz' hrc_al' hrc_bnd'
        ⟨by omega, by omega, by omega, by omega⟩)

private theorem stage2a_c1_ser (C : Ctx ctx m abortPre) (rb2 : MachineRegs) (pa2 sa2 : Nat)
    (hsimd2 : SimdCsEq C.I.rb0 rb2)
    (hhp2 : C.I.hpOk
      (5 * synProtocolOps.callPhys + synProtocolOps.consumeMkPhys + synProtocolOps.spqrRecvPhys +
        2 * mallocPhysCost 33 + mallocPhysCost 32 + mallocPhysCost C.I.sm.ciphertext.length)
      (5 * synProtocolOps.callSlots + synProtocolOps.consumeMkSlots + synProtocolOps.spqrRecvSlots +
        2 * mallocSlotsCost 33 + mallocSlotsCost 32 + mallocSlotsCost C.I.sm.ciphertext.length)
      pa2 sa2) :
    let fb := C.fb
    Reaches onExit (pl.atomAddr bug11TryDecryptAtom.id + 0x4e0#64)
      (ctx ∗
       regsOwn { rb2 with
         sp := fb, x29 := fb + 1248#64, x19 := C.I.sretPtr,
         x20 := fb + 320#64, x21 := C.I.statePtr, x22 := C.I.smPtr, x23 := fb + 944#64,
         x24 := fb + 672#64, x25 := fb + 392#64, x27 := fb + 56#64 } ∗
       StackBelow fb C.stkRem ∗ ptsToUninit fb 28 ∗ C.hdr C.I.sm.counter ∗
       TripleRatchetOwn m.Block (fb + 56#64) .full C.T.tr ∗ ptsToUninit (fb + 320#64) 928 ∗
       CalleeSavedStackAt 1248#64 fb C.I.rb0 ∗ C.ext ∗ m.Heap pa2 sa2)
      C.post := by
  intro fb
  obtain ⟨hpa2, hsa2, hpa_fin, hsa_fin⟩ := hhp2
  have hcode := C.deps.code_td; have hfb16 := C.hfb16
  have v520 := C.deps.no_veneers 0x520; have v748 := C.deps.no_veneers 0x748
  have v7ec := C.deps.no_veneers 0x7ec; have v7fc := C.deps.no_veneers 0x7fc
  have v810 := C.deps.no_veneers 0x810
  have hstk_call : 262144 ≤ C.stkRem := C.B.stkCall
  have hstk_m32 : 32 + m.mallocStackNeed ≤ C.stkRem := C.B.stkM32
  have hstk_m : m.mallocStackNeed ≤ C.stkRem := C.B.stkMalloc
  have hcp : synProtocolOps.callPhys = 5500000 := rfl
  have hcs_o : synProtocolOps.callSlots = 896 := rfl
  dsimp only [Ctx.ext, TryDecryptExt, TryDecryptExtNoSm]
  sep_rw [(by unfold TripleRatchetOwn RatchetStateOwn; exact Entails.rfl :
      TripleRatchetOwn m.Block (fb + 56#64) .full C.T.tr ⊢ _)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_open_inv as ⟨trPad4, _, _, htrPad4⟩
  rw [C.T.hsc]
  sep_rw [(by unfold OptSenderChainAt KeyPairAt PrivateKeyAt; exact Entails.rfl :
      OptSenderChainAt (fb + 80#64) .full (some C.T.oldSc) ⊢ _)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_open_inv as ⟨_, _, _⟩
  rw [ptsTo_split32_2Q (fb + 116#64) .full C.T.oldSc.ratchetKey.privateKey.bytes.toList
        C.T.oldSc.ratchetKey.privateKey.bytes.toList_length,
      ptsTo_split32_2Q (fb + 184#64) .full (keyToBytes32 C.T.tr.ratchet.rootKey) (by simp [keyToBytes32])]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  split_seg (fb + 320#64) [72, 72, 288, 16, 4, 16, 28, 16, 112, 32, 64, 32, 16, 32, 80, 16, 32]
  sep_rw [(by unfold SignalMessageOwn; exact Entails.rfl :
      SignalMessageOwn m.Block C.I.smPtr C.I.dqSm C.I.sm C.I.smAddrs ⊢ _)]
  sym_open_inv as ⟨smPad7, hsm120, hsmPad7⟩
  sym_steps
  rw [bv64_1248_sub_208 fb]
  refine reaches_apply_sub (pack_privateKeyAt_pair128 (fb + 1040#64) C.T.oldSc.ratchetKey.privateKey
    (C.I.fb_add_bound (fb := fb) C.B.stkSz 1040#64 32)) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub
    (Entails.of_eq (ptsTo_pair128_rev_eq (fb + 944#64) (bs := keyToBytes32 C.T.tr.ratchet.rootKey)
      (by simp [keyToBytes32])))
    (by sep_frame; exact Entails.rfl) ?_
  have h392_al := C.I.fb_add_mod8 (fb := fb) C.B.stkSz 392#64
  have h392_72 := C.I.fb_add_bound (fb := fb) C.B.stkSz 392#64 72
  have h944_nz := C.I.fb_add_nz (fb := fb) C.B.stkSz 944#64
  have h944_32 := C.I.fb_add_bound (fb := fb) C.B.stkSz 944#64 32
  have hrk_32 : (keyToBytes32 C.T.tr.ratchet.rootKey).length = 32 := by simp [keyToBytes32]
  have hpa2_c : 5500000 ≤ pa2 := by omega
  have hsa2_c : 896 ≤ sa2 := by omega
  sym_call (C.deps.pext.root_key_create_chain_ok (fb + 392#64) (fb + 944#64)
    (C.I.smPtr + 0x38#64) (fb + 1040#64) .full C.I.dqSm .full (keyToBytes32 C.T.tr.ratchet.rootKey)
    C.I.sm.senderRatchetKey C.T.oldSc.ratchetKey.privateKey pa2 sa2)
  have hsimd := simdCsEq_step' hsimd2 hcs
  sym_open_inv as ⟨pa2a, sa2a, hpa2a, hsa2a⟩
  rw [C.T.hc1']
  sep_rw [open_c1_split m.Block (fb + 392#64) C.T.rk1Bs C.T.recvCk]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_open_inv as ⟨_, _⟩
  forget_u (fb + 184#64) 16; forget_u (fb + 200#64) 16
  merge_seg (fb + 184#64) [16, 16]; split_seg (fb + 184#64) [4, 8, 16, 4]
  split_seg fb [16, 8, 4]
  sym_steps
  sym_call (C.deps.pext.public_key_serialize_ok (C.I.smPtr + 0x38#64) C.I.dqSm C.I.sm.senderRatchetKey pa2a sa2a)
  have hsimd := simdCsEq_step' hsimd hcs
  sep_rw [open_pk_ser_33 m.Block rb_ret.x0 rb_ret.x1 C.I.sm.senderRatchetKey]
  sym_open_inv as ⟨hpkTmp_nz, _, hpkLen_eq, hpk33⟩
  rw [hpkLen_eq]; set pkTmpPtr := rb_ret.x0
  sym_steps
  sym_call (rust_no_alloc_shim_in_runtime_ctx C.deps.rt_pl C.deps.rt_ctx)
  have hsimd := simdCsEq_step' hsimd hcs
  sym_steps
  have hpa2_33b : mallocPhysCost (33#64 : BitVec 64).toNat ≤ pa2a - mallocPhysCost 33 := by
    change mallocPhysCost 33 ≤ pa2a - mallocPhysCost 33; omega
  have hsa2_33b : mallocSlotsCost (33#64 : BitVec 64).toNat ≤ sa2a - mallocSlotsCost 33 := by
    change mallocSlotsCost 33 ≤ sa2a - mallocSlotsCost 33; omega
  sym_call (rust_alloc_in_runtime_ctx m (pa2a - mallocPhysCost 33) (sa2a - mallocSlotsCost 33)
    C.deps.rt_pl C.deps.rt_ctx C.deps.m_ctx)
  have hsimd := simdCsEq_step' hsimd hcs
  sym_open_inv as ⟨hpkVec_nz, _, _, hpkVec_bnd⟩
  have hpkVec_bnd : rb_ret.x0.toNat + 33 ≤ 2 ^ 64 := by omega
  set pkVecPtr := rb_ret.x0
  sym_branch hbr_pk_oom
  · exfalso; exact hpkVec_nz (beq_iff_eq.mp hbr_pk_oom)
  sym_steps
  sym_call (C.deps.memcpy .full C.I.sm.senderRatchetKey.serialize)
  have hsimd := simdCsEq_step' hsimd hcs
  sym_open_inv as ⟨_⟩
  forget_u (fb + 392#64) 4; forget_u (fb + 396#64) 4; forget_u (fb + 400#64) 8; forget_u (fb + 408#64) 16
  merge_seg (fb + 392#64) [4, 4, 8, 16]
  have hck752 := pack_chainKeyAt_36 (fb + 752#64) C.T.recvCk (C.I.fb_add_bound (fb := fb) C.B.stkSz 752#64 36)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hck752
  refine reaches_apply_sub hck752 (by sep_frame; exact Entails.rfl) ?_
  sym_bind_regs rb2b
  exact Reaches.mono_pre
    (by dsimp only [rb2b, Ctx.trTail2bc, Ctx.scratch2bc, Ctx.extNoSm, TryDecryptExtNoSm, SignalMessageParts]
        sep_frame; try exact Entails.rfl)
    (stage2b_pb_grow C rb2b pkTmpPtr pkVecPtr trPad4 smPad7
      (pa2a - mallocPhysCost 33 - mallocPhysCost 33) (sa2a - mallocSlotsCost 33 - mallocSlotsCost 33)
      (by dsimp only [rb2b]; exact trunc32_zext64 _) (by dsimp only [SimdCsEq, rb2b]; exact hsimd)
      htrPad4 hsm120 hsmPad7 hpkTmp_nz hpkVec_nz hpkVec_bnd
      ⟨by omega, by omega, by omega, by omega⟩)

/-! ## 5. Stage 1b (`0x1e4 → 0x4e0`) & Top-Level Entry (`0x000 → 0x1e4`): `bug11_try_decrypt_happy_ok` -/

private theorem stage1b_tr_find (C : Ctx ctx m abortPre) (rb1b : MachineRegs)
    (hx28 : rb1b.x28.truncate 32 = C.I.rb0.x5.truncate 32) (hsimd1b : SimdCsEq C.I.rb0 rb1b) :
    let fb := C.fb
    Reaches onExit (pl.atomAddr bug11TryDecryptAtom.id + 0x1e4#64)
      (ctx ∗
       regsOwn { rb1b with
         sp := fb, x0 := 0#64, x29 := fb + 1248#64, x19 := C.I.sretPtr,
         x20 := fb + 320#64, x21 := C.I.statePtr, x22 := C.I.smPtr, x23 := fb + 944#64,
         x24 := C.I.receiverPtr } ∗
       StackBelow fb C.stkRem ∗
       ptsToU64 fb .full 0#64 ∗ ptsToUninit (fb + 8#64) 40 ∗
       ptsToU64 (fb + 48#64) .full C.I.senderPtr ∗
       ptsToUninit (fb + 56#64) 264 ∗ ptsToUninit (fb + 320#64) 72 ∗
       ptsToUninit (fb + 392#64) 264 ∗ ptsToUninit (fb + 656#64) 592 ∗
       CalleeSavedStackAt 1248#64 fb C.I.rb0 ∗ TryDecryptExt C.I C.I.sd C.nextPtr C.tape ∗
       m.Heap C.I.physAvail C.I.slotsAvail)
      C.post := by
  intro fb
  have hcode := C.deps.code_td; have hfb16 := C.hfb16
  have v1f0 := C.deps.no_veneers 0x1f0; have v2b0 := C.deps.no_veneers 0x2b0
  have hstk_call : 262144 ≤ C.stkRem := C.B.stkCall
  have hcp : synProtocolOps.callPhys = 5500000 := rfl
  have hcs_o : synProtocolOps.callSlots = 896 := rfl
  dsimp only [TryDecryptExt, TryDecryptExtNoSm]
  sym_steps
  have h392_al := C.I.fb_add_mod8 (fb := fb) C.B.stkSz 392#64
  have h392_264 := C.I.fb_add_bound (fb := fb) C.B.stkSz 392#64 264
  have hpa0_c : 5500000 ≤ C.I.physAvail := by have := C.B.totP; have := C.B.paLe; omega
  have hsa0_c : 896 ≤ C.I.slotsAvail := by have := C.B.totS; have := C.B.saLe; omega
  sym_call (C.deps.pext.tr_from_session_ok (fb + 392#64) C.I.statePtr C.I.sd false
    C.I.physAvail C.I.slotsAvail (fun _ => C.T.hrcs_map))
  have hsimd := simdCsEq_step' hsimd1b hcs
  sym_open_inv as ⟨pa1, sa1, hpa1, hsa1⟩
  have htr' : LibsignalBinary.Proofs.Protocol.TripleRatchet10a.trExtract C.I.sd false = .ok C.T.tr := C.T.htr
  rw [htr']
  sep_rw [open_tr_from_session_ok m.Block (fb + 392#64) (fb + 56#64) C.T.tr
    (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using C.I.fb_add_bound (fb := fb) C.B.stkSz 64#64 256)]
  unfold Words256At Words64At; simp only [BitVec.add_assoc, BitVec.reduceAdd, Nat.reduceAdd]
  sym_open_inv as ⟨trPad4, rcCap, rcBuf, trTail256, htrPad4, hrc_le, hrc_c63, hrc_104, hrc_nz, hrc_al, hrc_bnd, htrTail256⟩
  split_seg (fb + 56#64) [8, 32, 32, 32, 32, 16, 16, 16, 16, 16, 16, 16, 16]
  split_seg (fb + 8#64) [20, 4, 8, 4, 4]
  split_seg (fb + 656#64) [8, 4, 1, 355, 16, 64, 32, 16, 96]
  sep_rw [(by unfold SignalMessageOwn; exact Entails.rfl :
      SignalMessageOwn m.Block C.I.smPtr C.I.dqSm C.I.sm C.I.smAddrs ⊢ _)]
  sym_open_inv as ⟨smPad7, hsm120, hsmPad7⟩
  have h400_pair := ptsTo_pair128_eq (fb + 400#64)
    (word128OfBytesLE trTail256 0) (word128OfBytesLE (trTail256.drop 16) 0)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h400_pair
  refine reaches_apply_sub (Entails.of_eq h400_pair.symm) (by sep_frame; exact Entails.rfl) ?_
  sym_steps
  sym_branch hbr_tr_err
  · exfalso; exact ofNat64_add_one_ne_zero hrc_c63 (beq_iff_eq.mp hbr_tr_err)
  sym_steps to 0x2b0
  refine reaches_apply_sub (Entails.of_eq h400_pair) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_repack_tr256_and_forget40 m.Block (fb + 56#64) (fb + 392#64) rcBuf C.T.tr rcCap
    trPad4 trTail256 (C.I.fb_add_bound (fb := fb) C.B.stkSz 56#64 176) htrPad4 htrTail256
    hrc_le hrc_c63 hrc_104 hrc_nz hrc_al hrc_bnd
    (by unfold Words256At Words64At; simp only [BitVec.add_assoc, BitVec.reduceAdd, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have h392_40 := C.I.fb_add_bound (fb := fb) C.B.stkSz 392#64 40
  sym_call (C.deps.pext.ratchet_find_recv_ck_ok (fb + 392#64) (fb + 56#64)
    (C.I.smPtr + 0x38#64) .full C.I.dqSm C.T.tr.ratchet C.I.sm.senderRatchetKey)
  have hsimd := simdCsEq_step' hsimd hcs
  rw [C.T.hfind_none]; dsimp only [Except.toOption]
  sep_rw [open_find_recv_ck_none (fb + 392#64)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_open_inv as ⟨findTail36, hfindTail36⟩
  sym_steps to 0x4e0
  have htr56_p := pack_tripleRatchetProto m.Block (fb + 56#64) C.T.tr C.T.rcChs0
    (C.I.fb_add_bound (fb := fb) C.B.stkSz 56#64 264)
  rw [← ratchetStateOwn_eq_proto, ← tripleRatchetOwn_eq_proto] at htr56_p
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at htr56_p
  refine reaches_apply_sub htr56_p (by sep_frame; exact Entails.rfl) ?_
  refine reaches_pack_sm m.Block C.I.smPtr C.I.dqSm C.I.sm C.I.smAddrs smPad7 hsm120 hsmPad7
    (by unfold SignalMessageParts; sep_frame; exact Entails.rfl) ?_
  forget_u fb 8; merge_seg fb [8, 20]
  forget_u (fb + 392#64) 4; forget_u (fb + 396#64) 4; forget_u (fb + 400#64) 8
  forget_u (fb + 408#64) 4; forget_u (fb + 412#64) 4; forget_u (fb + 416#64) 16
  forget_u (fb + 656#64) 8; forget_u (fb + 668#64) 1; forget_u (fb + 1024#64) 16
  forget_u (fb + 1104#64) 32; forget_u (fb + 1136#64) 16
  merge_seg (fb + 320#64) [72, 4, 4, 8, 4, 4, 16, 224]
  merge_seg (fb + 656#64) [8, 4, 1, 355, 16, 64, 32, 16, 96]
  merge_seg (fb + 320#64) [336, 592]
  rw [hx28]
  sym_bind_regs rb2
  have := C.B.totP; have := C.B.totS; have := C.B.paLe; have := C.B.saLe
  refine Reaches.mono_pre
    (by dsimp only [rb2, Ctx.hdr, Ctx.ext, TryDecryptExt, TryDecryptExtNoSm]; sep_frame; try exact Entails.rfl)
    (stage2a_c1_ser C rb2 pa1 sa1 (by dsimp only [SimdCsEq, rb2]; exact hsimd)
      ⟨by omega, by omega, by omega, by omega⟩)

end Stages

/-- Layout-generic `0-sorry` happy-path whisper contract for Bug 11's mutated
`try_decrypt_with_state<Coins>` (`synthetic-dh-ratchet-no-send-step`), matching
`DecryptSignalHappy.synTryDecryptHappySpec` for `evalTryDecryptBug11`. -/
theorem bug11_try_decrypt_happy_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (abortPre : SepProp)
    (deps : Bug11TryDecryptDeps onExit pl ctx m abortPre)
    (sretPtr statePtr senderPtr receiverPtr smPtr nextPtr : BitVec 64)
    (dqS dqR dqSm dqTape : Dfrac)
    (sd sdAfter : ProtoSessionData) (sm : SignalMessage) (smAddrs : Option (List (BitVec 8)))
    (senderName : List (BitVec 8)) (senderDev32 : BitVec 32) (senderDev : BitVec 8)
    (recipientName : List (BitVec 8)) (recipientDev32 : BitVec 32) (recipientDev : BitVec 8)
    (tape pt : List (BitVec 8)) (rik : IdentityKey) (physAvail slotsAvail : Nat)
    (hsd_tr : senderDev32.truncate 8 = senderDev)
    (hrd_tr : recipientDev32.truncate 8 = recipientDev)
    (heval : evalTryDecryptBug11 realCrypto.F realPqxdhPrims.K synProtocolOps
      sd sm senderName senderDev recipientName recipientDev tape = .ok (pt, sdAfter, rik)) :
    AbiCallOk onExit (pl.atomAddr bug11TryDecryptAtom.id) ctx
      (synTryDecryptHappySpec m synProtocolOps
        sretPtr statePtr senderPtr receiverPtr smPtr nextPtr dqS dqR dqSm dqTape
        sd sdAfter sm smAddrs senderName senderDev32 recipientName recipientDev32
        tape pt physAvail slotsAvail) := by
  have hcode := deps.code_td
  have v050 := deps.no_veneers 0x50; have v09c := deps.no_veneers 0x9c
  have v1e0 := deps.no_veneers 0x1e0
  apply AbiCallOk.of_exact_stack; intro rb0 hsp
  dsimp only [synTryDecryptHappySpec]
  sym_open_inv as ⟨hx0, hx1, hx2, hx3, hx4, hx5, _, _, _, hsret48,
    _, _, hsender_nz, _, _, _, hsm_nz, hsm_al, hsm_addrs, _, _, _,
    hser_s, hser_r, hsm_ser_lo, hsm_ser_hi, hsm_pqr_le, hsm_ct_max, hdom, hpa, hsa⟩
  obtain ⟨T⟩ := unpack_bug11_try_trace hsd_tr hrd_tr hdom heval
  have B := bug11_tryDecrypt_budgets m sm.ciphertext.length physAvail slotsAvail hpa hsa
  apply Reaches.assert_pure (φ := tryDecryptStackNeed m synProtocolOps ≤ rb0.sp.toNat)
    (by dsimp only [StackBelow]; sep_frame)
  intro hsp_ge
  let I : TryDecryptIn m :=
    ⟨rb0, sretPtr, statePtr, senderPtr, receiverPtr, smPtr, dqS, dqR, dqSm, dqTape,
     sd, sdAfter, sm, smAddrs, senderName, senderDev32, recipientName, recipientDev32,
     pt, physAvail, slotsAvail, hsp, hsp_ge, hsret48, hsender_nz, hsm_nz, hsm_al, hsm_addrs,
     LibsignalBinary.Proofs.Cli.SpqrNoInvalidParams.serviceIdParse_length_le_1048576 hser_s,
     hser_s, hser_r, hsm_ser_lo, hsm_ser_hi, hsm_pqr_le, hsm_ct_max, hx5⟩
  let C : Ctx ctx m abortPre := ⟨deps, I, T, B, nextPtr, tape⟩
  have hstk_1344 := B.stkSz
  have hstk_call : 262144 ≤ tryDecryptStackNeed m synProtocolOps - 1344 := B.stkCall
  sym_stack_alloc 96; sym_steps to 0x1c; sym_stack_alloc 1248
  set fb := C.fb
  have hfb16 := C.hfb16
  rw [show rb0.sp - 96#64 - 1248#64 = fb by dsimp only [fb, C, Ctx.fb, I]; bv_omega,
      show rb0.sp - 96#64 = fb + 1248#64 by dsimp only [fb, C, Ctx.fb, I]; bv_omega,
      show tryDecryptStackNeed m synProtocolOps - 96 - 1248 =
        tryDecryptStackNeed m synProtocolOps - 1344 by omega]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  split_seg fb [8, 40, 8, 264, 72, 56, 256, 4, 2, 42, 8, 1, 183, 8, 1, 151, 32, 112]
  sym_steps
  have h392_al := I.fb_add_mod8 (fb := fb) B.stkSz 392#64
  have h392_56 := I.fb_add_bound (fb := fb) B.stkSz 392#64 56
  sym_call (deps.pext.session_state_local_ik_ok (fb + 392#64) statePtr .full sd)
  have hsimd := simdCsEq_step' (simdCsEq_refl rb0) hcs
  rw [T.hloc]
  sep_rw [open_local_ik_ok m.Block (fb + 392#64) T.localIk]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_open_inv as ⟨locPad23, hlocPad23⟩
  split_seg (fb + 1104#64) [7, 8, 8, 8, 1]
  refine reaches_mat_uninit (fb + 1104#64) 7 (by sep_frame; exact Entails.rfl) fun loc7 hloc7 => ?_
  set locBs := T.localIk.publicKey.bytes.toList
  have hloc_bs32 : locBs.length = 32 := T.localIk.publicKey.bytes.toList_length
  sym_steps to 0x78
  simp only [readSlice_word32 (bs := locBs) (off := 0) (by omega),
    readSlice_word32 (bs := locBs) (off := 3) (by omega)]
  have hloc7_w : (AtomSep.Pure.writeSlice loc7 0 (leBytes32 (word32OfBytesLE locBs 0))).length = 7 := by
    rw [AtomSep.Pure.writeSlice_length (by simp [hloc7]), hloc7]
  sym_steps to 0x9c
  simp_loc_ik locBs loc7 hloc7
  refine reaches_pack_local_ik_and_forget (fb + 1104#64) (fb + 392#64) locBs locPad23 hloc_bs32 hlocPad23
    (by dsimp only [LocalIkSegsAt, ptsToU8, ptsToU64]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  sym_call (deps.pext.session_state_remote_ik_ok (fb + 392#64) statePtr .full sd)
  have hsimd := simdCsEq_step' hsimd hcs
  simp only [T.hrem_ne_f, Bool.false_eq_true, ↓reduceIte, T.hrem, Except.map]
  sep_rw [open_remote_ik_ok m.Block (fb + 392#64) T.remoteIk]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_open_inv as ⟨remPad22, hremPad22⟩
  set remBs := T.remoteIk.publicKey.bytes.toList
  have hrem_bs32 : remBs.length = 32 := T.remoteIk.publicKey.bytes.toList_length
  split_seg (fb + 56#64) [4, 2, 1, 8, 8, 8, 1, 232]
  sym_steps to 0x198
  simp_rem_ik remBs
  forget_u (fb + 392#64) 1; forget_u (fb + 393#64) 1
  refine reaches_forget_ptsTo (fb + 394#64) 32 (by sep_frame; exact Entails.rfl) hrem_bs32 ?_
  merge_seg (fb + 392#64) [1, 1, 32]; split_seg (fb + 392#64) [8, 1, 25]
  sym_steps to 0x1a4
  have hscr9 := pack_scr9_eq (fb + 392#64) (word64OfBytesLE remBs 6) ((word64OfBytesLE remBs 14).truncate 8)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hscr9
  refine reaches_apply_sub (Entails.of_eq hscr9) (by sep_frame; exact Entails.rfl) ?_
  sym_steps to 0x1e0
  rw [bv64_1248_sub_144 fb]
  simp only [trunc16_zext64, trunc8_zext64]
  refine reaches_pack_both_iks (fb + 1104#64) (fb + 56#64) T.localIk T.remoteIk
    (I.fb_add_bound (fb := fb) B.stkSz 1104#64 32) (I.fb_add_bound (fb := fb) B.stkSz 56#64 32)
    (by dsimp only [RemoteIkSegsAt, ptsToU8, ptsToU16, ptsToU32, ptsToU64]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  sym_call (deps.pext.identity_key_same_account_ok (fb + 1104#64) receiverPtr (fb + 56#64) senderPtr
    .full dqR .full dqS T.localIk recipientName recipientDev32 T.remoteIk senderName senderDev32)
  have hsimd := simdCsEq_step' hsimd hcs
  rw [T.hsame]; sym_open_inv as ⟨hsame_ret⟩
  forget_u (fb + 392#64) 9
  refine reaches_forget_ptsTo (fb + 426#64) 22 (by sep_frame; exact Entails.rfl) hremPad22 ?_
  split_seg (fb + 448#64) [208, 48]; merge_seg (fb + 392#64) [9, 25, 22, 208]
  refine reaches_forget_both_iks (fb + 1104#64) (fb + 56#64) T.localIk T.remoteIk
    (by sep_frame; exact Entails.rfl) ?_
  merge_seg (fb + 56#64) [32, 232]
  forget_u (fb + 704#64) 4; forget_u (fb + 708#64) 2
  forget_u (fb + 752#64) 8; forget_u (fb + 760#64) 1
  forget_u (fb + 944#64) 8; forget_u (fb + 952#64) 1
  merge_seg (fb + 656#64) [48, 4, 2, 42, 8, 1, 183]
  merge_seg (fb + 944#64) [8, 1, 151, 32, 112]
  merge_seg (fb + 656#64) [288, 304]
  sep_rw [(by unfold CliHwStorageInv; exact Entails.rfl : CliHwStorageInv pl ⊢ _)]
  sym_bind_regs rb1b
  have hx28_1 : rb1b.x28.truncate 32 = C.I.rb0.x5.truncate 32 := by
    dsimp only [rb1b, C, I]
    rw [trunc32_zext64, show BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) = 0#64 from rfl,
        BitVec.zero_or, trunc32_zext64]
  refine Reaches.mono_pre ?_
    (stage1b_tr_find C rb1b hx28_1 (by dsimp only [SimdCsEq, rb1b]; exact hsimd))
  dsimp only [rb1b, TryDecryptExt, TryDecryptExtNoSm, CalleeSavedStackAt, C, Ctx.stkRem, Ctx.fb, I, fb, ptsToU64]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [hx0, hx1, hx2, hx3, hx4, hsame_ret]
  sep_frame; try exact Entails.rfl

end BugInjection.Proofs.Computational.SynRatchet.Bug11TryDecrypt
