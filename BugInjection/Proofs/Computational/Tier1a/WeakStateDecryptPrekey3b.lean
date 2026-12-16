/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Protocol.DefsLayout
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire
public import LibsignalBinary.Proofs.Protocol.Placement
public import LibsignalBinary.Proofs.Cli.Coins
public import LibsignalBinary.Proofs.Cli.ExtDepsTypes
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol
public import LibsignalBinary.Proofs.Cli.HandshakeBase
public import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront1
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1c
public import BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekeyAtoms
public import BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekeyBase
public import BugInjection.Proofs.Computational.Tier1a.WeakStateTryDecryptErr1
public import BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekey3a
import LibsignalBinary.Proofs.Protocol.DropGlue
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol3
import LibsignalBinary.Proofs.Cli.ParseProstVarint1
import LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom
import LibsignalBinary.Proofs.Cli.HandshakeClone0
import LibsignalBinary.Proofs.Cli.RatchetClone0
import LibsignalBinary.Proofs.Cli.RatchetDrop1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt2
import LibsignalBinary.Proofs.Cli.RatchetEncrypt3
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2a
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3a2
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev2c
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev2e
import BugInjection.Proofs.Computational.Tier1a.WeakStatePrev2a
import BugInjection.Proofs.Computational.Tier1a.WeakStatePrev2

/-!
# `Historical/WeakState` Stage B Part 1b (`WeakStateDecryptPrekey3b`)

Steps `WeakState`'s `message_decrypt_prekey<Coins>` from `+0x1c08` through:
1. First `try_decrypt_with_state<Coins>` on the freshly promoted session
   `bobSd`, returning `MacFailSpeOwn` (`tag = 24 ≠ 23 DuplicatedMessage`).
2. Error logging (`try_decrypt_from_record` closure), `RawVec<SPE>::grow_one`,
   pushing the tag-24 error into `errs`, and `drop_glue<SessionStructure>` on
   the failed current clone (`+0x2cd4 -> +0x1db0 -> +0x1e6c`).
3. Decoding the archived session `prev = [encodeSessionStructure old_sd]` via
   `WeakStatePrev2.mdp_decode_old_session_at_20f4` (`+0x20f4 -> +0x1f6c`).
4. Second `try_decrypt_with_state<Coins>` on `old_sd`, succeeding with
   `Ok(pt, oldSd')` and branching to `+0x2d50`.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 20000

@[expose] public section

namespace BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekey3b

open Arm64 (leBytes64 leBytes128 word64OfBytesLE word128OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep
open AtomSep.ObjLink
open VerifiedLibraries.Mallocng
open VerifiedLibraries.Mallocng.Pure
open CryptoGames.LibsignalSession
open CryptoGames.LibsignalSessionApi
open CryptoVerification.LibsignalSpqrV1
open LibsignalBinary.Proofs.Runtime.Spec
open LibsignalBinary.Proofs.Protocol.Placement (decodeVarintSlowSym)
open LibsignalBinary.Proofs.Protocol.DefsLayout
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire
open LibsignalBinary.Proofs.Protocol.DropGlue (
  dropGlueSessionStructureSpec_frameX16 dropGlueSessionStructureSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.Coins (CoinsState)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol3
open LibsignalBinary.Proofs.Cli.ParseProstVarint1 (CliProstBufCursorOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom
open LibsignalBinary.Proofs.Cli.HandshakeBase (
  messageDecryptPrekeyClosureAtom tryDecryptFromRecordClosureSpec_frameX16
  tryDecryptFromRecordClosureSpec_frameX30 tryDecryptWithStateAtom
)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0 (
  TryDecryptWithStateBounded evalTryDecryptWithState tryDecryptPhysCost
  tryDecryptSlotsCost tryDecryptStackNeed tryDecryptWithStateSpec
  tryDecryptWithStateSpec_frameX16 tryDecryptWithStateSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.RatchetClone0 (ptsToU64_pair_eq pure_eq_emp)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt3
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1 (MdpArgs)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a (HandshakeSmallPool)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront1 (
  MdpArgsBlock MdpFrontArgs MdpFrontArgsValid reaches_pers_extract
  simdV10To15Eq_upd split_uninit
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0 (
  SessionStructureArchiveBounded encodeSessionStructure
  encodeSessionStructure_ne_nil_of_ver_ne_zero sessionDecodePhys
  sessionDecodeSlots
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1c (
  chainMergeSubStack relocAny_pair relocAny_ptsTo relocAny_vecU8
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev2c (
  cst16Off20Val cst16Off20Val_eq cst16Off20Val_split
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev2e (
  zero64_split_u32 zero128_split
)
open BugInjection.Proofs.Computational.Tier1a.MdpCommon
open BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekeyAtoms
open BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekeyBase
open BugInjection.Proofs.Computational.Tier1a.WeakStateTryDecryptErr1 (
  MacFailSpeOwn TryDecryptMacFailPath tryDecryptMacFailSpec
)
open BugInjection.Proofs.Computational.Tier1a.WeakStatePrev2a (
  MdpMergeSavedRegs
)
open BugInjection.Proofs.Computational.Tier1a.WeakStatePrev2 (
  MdpEmptySessionSlotsOwn mdp_decode_old_session_at_20f4
)
open BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekey3a

attribute [local irreducible] CliHwStorageInv mallocPhysCost mallocSlotsCost

private theorem tryDecryptMacFailSpec_frameX16 {onExit pl} (m : MallocngIface onExit pl)
    {F K pops sretPtr statePtr senderPtr receiverPtr smPtr nextPtr dqS dqR dqSm dqTape
     sd sm smAddrs msgType sessType senderName senderDev32 recipientName recipientDev32
     tape physAvail slotsAvail rb v} :
    (tryDecryptMacFailSpec m F K pops sretPtr statePtr senderPtr receiverPtr smPtr nextPtr
      dqS dqR dqSm dqTape sd sm smAddrs msgType sessType senderName senderDev32
      recipientName recipientDev32 tape physAvail slotsAvail).pre { rb with x16 := v } =
    (tryDecryptMacFailSpec m F K pops sretPtr statePtr senderPtr receiverPtr smPtr nextPtr
      dqS dqR dqSm dqTape sd sm smAddrs msgType sessType senderName senderDev32
      recipientName recipientDev32 tape physAvail slotsAvail).pre rb := rfl

private theorem tryDecryptMacFailSpec_frameX30 {onExit pl} (m : MallocngIface onExit pl)
    {F K pops sretPtr statePtr senderPtr receiverPtr smPtr nextPtr dqS dqR dqSm dqTape
     sd sm smAddrs msgType sessType senderName senderDev32 recipientName recipientDev32
     tape physAvail slotsAvail rb v} :
    (tryDecryptMacFailSpec m F K pops sretPtr statePtr senderPtr receiverPtr smPtr nextPtr
      dqS dqR dqSm dqTape sd sm smAddrs msgType sessType senderName senderDev32
      recipientName recipientDev32 tape physAvail slotsAvail).pre { rb with x30 := v } =
    (tryDecryptMacFailSpec m F K pops sretPtr statePtr senderPtr receiverPtr smPtr nextPtr
      dqS dqR dqSm dqTape sd sm smAddrs msgType sessType senderName senderDev32
      recipientName recipientDev32 tape physAvail slotsAvail).pre rb := rfl

attribute [local simp]
  tryDecryptMacFailSpec_frameX16 tryDecryptMacFailSpec_frameX30
  tryDecryptWithStateSpec_frameX16 tryDecryptWithStateSpec_frameX30
  tryDecryptFromRecordClosureSpec_frameX16 tryDecryptFromRecordClosureSpec_frameX30
  rawVecGrowOneSpec_frameX16 rawVecGrowOneSpec_frameX30
  dropGlueSessionStructureSpec_frameX16 dropGlueSessionStructureSpec_frameX30
  readSlice_zero_leBytes128_pair
  word128OfBytesLE_leBytes128_pair_0 word128OfBytesLE_leBytes128_pair_16

/-! ## 1. Pure Helpers for `MacFailSpeOwn` Relocation -/

private theorem macFailSpe_split_48 {block : BitVec 64 → Nat → SepProp}
    {src : BitVec 64} :
    MacFailSpeOwn block src ⊢
      ∃ₛ (raw : List (BitVec 8)) (H : SepProp),
        ⌜raw.length = 48 ∧ word64OfBytesLE raw 0 = speTagBaseWord + 24#64 ∧
          (∀ dst, dst.toNat + 48 ≤ 2 ^ 64 →
            ptsTo dst .full raw ∗ H ⊢ MacFailSpeOwn block dst)⌝ ∗
        ptsTo src .full raw ∗ H := by
  unfold MacFailSpeOwn
  refine sepExists_elim fun strBs => sepExists_elim fun tail16 => ?_
  unfold SignalProtocolErrorValOwn
  refine pure_sepConj_elim_left fun ⟨_, htag, hlen16⟩ => ?_
  have h40 := (relocAny_pair (n1 := 24) (n2 := 16) (by decide)
    (relocAny_vecU8 block .full strBs) (hlen16 ▸ relocAny_ptsTo .full tail16)) (src + 8#64)
  dsimp only at h40
  have haddr : (src + 8#64) + 24#64 = src + 32#64 := by bv_omega
  rw [haddr] at h40
  refine Entails.trans (sepConj_mono_right _ h40) ?_
  rw [AtomSep.sepExists_sepConj_right]
  refine sepExists_elim fun raw40 => ?_
  rw [AtomSep.sepExists_sepConj_right]
  refine sepExists_elim fun H => ?_
  rw [sepConj_comm, sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨hl40, hrec40⟩ => ?_
  let w24 : BitVec 64 := speTagBaseWord + 24#64
  let raw := leBytes64 w24 ++ raw40
  have hl48 : raw.length = 48 := by simp [raw, AtomSep.Pure.leBytes64_length, hl40]
  have hw0 : word64OfBytesLE raw 0 = w24 := by
    have h1 : leBytes64 (word64OfBytesLE raw 0) = leBytes64 w24 := by
      rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by omega), List.drop_zero]
      dsimp only [raw]
      rw [List.take_append_of_le_length (by simp [AtomSep.Pure.leBytes64_length]),
        List.take_of_length_le (by simp [AtomSep.Pure.leBytes64_length])]
    simpa only [AtomSep.Pure.word64OfBytesLE_leBytes64] using
      congrArg (fun bs => word64OfBytesLE bs 0) h1
  refine Entails.trans ?_ (sepExists_intro _ raw)
  refine Entails.trans ?_ (sepExists_intro _ H)
  refine pure_sepConj_intro_left ⟨hl48, hw0, fun dst hdst => ?_⟩ ?_
  · refine Entails.trans ?_ (sepExists_intro _ strBs)
    refine Entails.trans ?_ (sepExists_intro _ tail16)
    dsimp only
    refine pure_sepConj_intro_left ⟨hdst, htag, hlen16⟩ ?_
    have hsp := ptsTo_append (addr := dst) (dq := .full) (bs1 := leBytes64 w24) (bs2 := raw40)
      (by simp [AtomSep.Pure.leBytes64_length, hl40])
    simp only [AtomSep.Pure.leBytes64_length] at hsp
    change (ptsTo dst .full (leBytes64 w24 ++ raw40) ∗ H) ⊢ _
    rw [hsp, sepConj_assoc]
    refine sepConj_mono_right _ ?_
    have hdst40 : (dst + 8#64).toNat + 40 ≤ 2 ^ 64 := by bv_omega
    have hback := hrec40 (dst + 8#64) hdst40
    rwa [show (dst + 8#64) + 24#64 = dst + 32#64 by bv_omega] at hback
  · have hsp := (ptsTo_append (addr := src) (dq := .full) (bs1 := leBytes64 w24) (bs2 := raw40)
      (by simp [AtomSep.Pure.leBytes64_length, hl40])).symm
    simp only [AtomSep.Pure.leBytes64_length] at hsp
    dsimp only [ptsToU64, raw]
    rw [sepConj_comm, ← sepConj_assoc, ← hsp]; exact Entails.rfl

private theorem split_ptsTo_48_q3 (p : BitVec 64) {bs : List (BitVec 8)} (hl : bs.length = 48) :
    ptsTo p .full bs =
      (ptsTo p .full (leBytes128 (word128OfBytesLE bs 0) ++
          leBytes128 (word128OfBytesLE (bs.drop 16) 0)) ∗
       ptsToU128 (p + 32#64) .full (word128OfBytesLE (bs.drop 32) 0)) := by
  dsimp only [ptsToU128]
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega),
    AtomSep.Pure.leBytes128_word128OfBytesLE (by simp [hl]),
    AtomSep.Pure.leBytes128_word128OfBytesLE (by simp [hl])]
  have h1 : bs.take 16 ++ (bs.drop 16).take 16 = bs.take 32 := by
    conv_rhs => rw [show (32 : Nat) = 16 + 16 from rfl, List.take_add]
  have h2 : (bs.drop 32).take 16 = bs.drop 32 := List.take_of_length_le (by simp [hl])
  simp only [List.drop_zero, h1, h2]
  have ha := ptsTo_append (addr := p) (dq := .full) (bs1 := bs.take 32) (bs2 := bs.drop 32)
    (by simp [hl])
  rw [List.take_append_drop, show (bs.take 32).length = 32 by simp [hl]] at ha
  exact ha

private theorem split_ptsTo_48_w0 (p : BitVec 64) {bs : List (BitVec 8)} (hl : bs.length = 48) :
    ptsTo p .full bs =
      (ptsToU64 p .full (word64OfBytesLE bs 0) ∗ ptsTo (p + 8#64) .full (bs.drop 8)) := by
  dsimp only [ptsToU64]
  rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by omega), List.drop_zero]
  have ha := ptsTo_append (addr := p) (dq := .full) (bs1 := bs.take 8) (bs2 := bs.drop 8)
    (by simp [hl])
  rw [List.take_append_drop, show (bs.take 8).length = 8 by simp [hl]] at ha
  exact ha

/-! ## 2. Stage B Part 1b: First MAC-Fail Attempt -> Archived Decode -> Second Ok Attempt (`+0x1c08 -> +0x2d50`) -/

private abbrev Ws3bCommonProto {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (a : MdpFrontArgs) (dqCt dqR dqL : Dfrac)
    (pm : PreKeySignalMessage) (innerAddrs : Option (List (BitVec 8)))
    (rName : List (BitVec 8)) (rDev32 : BitVec 32)
    (lName : List (BitVec 8)) (lDev32 : BitVec 32) : SepProp :=
  LibsignalBinary.Proofs.Protocol.DefsLayout.SignalMessageOwn m.Block a.ctPtr dqCt pm.message innerAddrs ∗
  LibsignalBinary.Proofs.Protocol.DefsLayout.ProtocolAddressOwn m.Block a.remoteAddrPtr dqR rName rDev32 ∗
  LibsignalBinary.Proofs.Protocol.DefsLayout.ProtocolAddressOwn m.Block a.localAddrPtr dqL lName lDev32

private abbrev Ws3bTry1Stack (a : MdpFrontArgs) (spF : BitVec 64) : SepProp :=
  ptsToU64 (spF + 0x70#64) .full a.remoteAddrPtr ∗
  ptsToU64 (spF + 0x78#64) .full a.localAddrPtr ∗
  ptsToU64 (spF + 0xa0#64) .full a.ctPtr ∗
  ptsToU64 (spF + 0xb0#64) .full a.cxPtr

private abbrev Ws3bPrevHdr (a : MdpFrontArgs) (prevBuf elemPtr : BitVec 64)
    (oldSd : ProtoSessionData) : SepProp :=
  ptsToU64 (a.futPtr + 0xe8#64) .full prevBuf ∗
  ptsToU64 (a.futPtr + 0xf0#64) .full 1#64 ∗
  ptsTo (prevBuf + 8#64) .full (leBytes64 elemPtr) ∗
  ptsTo (prevBuf + 16#64) .full
    (leBytes64 (BitVec.ofNat 64 (encodeSessionStructure oldSd).length))

private abbrev Ws3bErrVecStack (spF errBuf : BitVec 64) (errCap : Nat) : SepProp :=
  ptsToU64 (spF + 0x3c8#64) .full (BitVec.ofNat 64 errCap) ∗
  ptsToU64 (spF + 0x3d0#64) .full errBuf ∗
  ptsToU64 (spF + 0x3d8#64) .full 1#64 ∗
  ptsToU64 (spF + 0x3e0#64) .full (-1#64)

private def mkPrevMdpArgs (a : MdpFrontArgs) (sret : BitVec 64) : MdpArgs :=
  { pollSretPtr := sret, futPtr := a.futPtr, cxPtr := a.cxPtr,
    ctPtr := a.ctPtr, remoteAddrPtr := a.remoteAddrPtr, localAddrPtr := a.localAddrPtr,
    sessionStorePtr := a.sessionStorePtr, identityStorePtr := a.identityStorePtr,
    preKeyStorePtr := a.preKeyStorePtr, signedPreKeyStorePtr := a.signedPreKeyStorePtr,
    kyberPreKeyStorePtr := a.kyberPreKeyStorePtr, csprngPtr := a.csprngPtr,
    wakerVt := a.wakerVt }

private theorem ws_stageb_try1_1c08 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (a : MdpFrontArgs)
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps}
    {Keep : SepProp} {rb0 rC : MachineRegs} {rem paC saC : Nat}
    {nextPtr : BitVec 64} {dqCt dqR dqL dqTape : Dfrac}
    {pm : PreKeySignalMessage} {innerAddrs : Option (List (BitVec 8))}
    {rName : List (BitVec 8)} {rDev32 : BitVec 32}
    {lName : List (BitVec 8)} {lDev32 : BitVec 32}
    {tape : List (BitVec 8)} {bobSd : ProtoSessionData}
    {post : BitVec 64 → SepProp}
    (hven : ∀ id off, pl.veneerAt id off = none)
    (hctx : ctx ⊢ WeakStateDecryptPrekeyCtx pl)
    (htry_fail : ∀ sretPtr statePtr senderPtr receiverPtr smPtr np dqS dqR' dqSm dqTp
      sd sm smA mt st sN sD rN rD tp pa sa,
      AbiCallOk onExit (pl.atomAddr tryDecryptWithStateAtom.id) ctx
        (tryDecryptMacFailSpec m F K pops sretPtr statePtr senderPtr receiverPtr smPtr np
          dqS dqR' dqSm dqTp sd sm smA mt st sN sD rN rD tp pa sa))
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3312 ≤ rb0.sp.toNat)
    (hct_nz : a.ctPtr ≠ 0#64) (hct_al : a.ctPtr.toNat % 8 = 0)
    (hrem_nz : a.remoteAddrPtr ≠ 0#64) (hrem_al : a.remoteAddrPtr.toNat % 8 = 0)
    (hloc_nz : a.localAddrPtr ≠ 0#64) (hloc_al : a.localAddrPtr.toNat % 8 = 0)
    (hrem_td : tryDecryptStackNeed m pops ≤ rem)
    (hsm_addrs : innerAddrs = pm.message.addresses)
    (htry1_bnd : TryDecryptWithStateBounded F K pops bobSd pm.message rName lName tape)
    (htry1_fail : TryDecryptMacFailPath F K pops bobSd pm.message .preKey
      rName rDev32 lName lDev32 tape)
    (hpaC : tryDecryptPhysCost pops pm.message.ciphertext.length ≤ paC)
    (hsaC : tryDecryptSlotsCost pops pm.message.ciphertext.length ≤ saC)
    (hspC : rC.sp = rb0.sp - 0xce0#64) (hx19 : rC.x19 = a.futPtr)
    (hx27 : rC.x27 = (rb0.sp - 0xce0#64) + 0x210#64)
    (hx29 : rC.x29 = rb0.sp - 0x60#64) (hsimdC : SimdV10To15Eq rb0 rC)
    (hk : ∀ (pa1 sa1 : Nat) (sdErr1 : ProtoSessionData) (nextPtr1 : BitVec 64)
      (tape1 rawErr1 : List (BitVec 8)) (HErr1 : SepProp) (r2cd4 : MachineRegs),
      paC - tryDecryptPhysCost pops pm.message.ciphertext.length ≤ pa1 →
      saC - tryDecryptSlotsCost pops pm.message.ciphertext.length ≤ sa1 →
      rawErr1.length = 48 →
      (∀ dst, dst.toNat + 48 ≤ 2 ^ 64 →
        (ptsTo dst .full rawErr1 ∗ HErr1) ⊢ MacFailSpeOwn m.Block dst) →
      r2cd4.sp = rb0.sp - 0xce0#64 → r2cd4.x19 = a.futPtr →
      r2cd4.x23 = speTagBaseWord + 0x18#64 → r2cd4.x25 = a.remoteAddrPtr →
      r2cd4.x26 = (rb0.sp - 0xce0#64) + 0x370#64 →
      r2cd4.x27 = (rb0.sp - 0xce0#64) + 0x210#64 →
      r2cd4.x28 = a.cxPtr → r2cd4.x29 = rb0.sp - 0x60#64 →
      SimdV10To15Eq rb0 r2cd4 →
      let spF := rb0.sp - 0xce0#64
      Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x2cd4#64)
        (ctx ∗ regsOwn r2cd4 ∗ StackBelow spF rem ∗
         Ws3bCommonProto m a dqCt dqR dqL pm innerAddrs rName rDev32 lName lDev32 ∗
         CoinsState pl dqTape nextPtr1 tape1 ∗ CliHwStorageInv pl ∗
         Ws3bTry1Stack a spF ∗
         ptsTo (spF + 0x270#64) .full rawErr1 ∗ HErr1 ∗
         ptsToU64 (spF + 0x3a0#64) .full a.remoteAddrPtr ∗
         ptsToU8 (spF + 0x3ac#64) .full 3#8 ∗
         SessionStructureOwn m.Block (spF + 0xa90#64) .full sdErr1 ∗
         m.Heap pa1 sa1 ∗ Keep) post) :
    let spF := rb0.sp - 0xce0#64
    Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x1c08#64)
      (ctx ∗ regsOwn rC ∗ StackBelow spF rem ∗
       Ws3bCommonProto m a dqCt dqR dqL pm innerAddrs rName rDev32 lName lDev32 ∗
       CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗
       Ws3bTry1Stack a spF ∗
       ptsToUninit (spF + 0x270#64) 48 ∗
       ptsToU64 (spF + 0x3a0#64) .full a.remoteAddrPtr ∗
       ptsToU8 (spF + 0x3ac#64) .full 3#8 ∗
       SessionStructureOwn m.Block (spF + 0xa90#64) .full bobSd ∗
       m.Heap paC saC ∗ Keep) post := by
  dsimp only [Ws3bCommonProto, Ws3bTry1Stack]; set spF := rb0.sp - 0xce0#64
  have hsp_lt : spF.toNat + 0xc70 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have h270_nz : spF + 0x270#64 ≠ 0#64 := by dsimp only [spF]; bv_omega
  have h270_al : (spF + 0x270#64).toNat % 8 = 0 := by dsimp only [spF]; bv_omega
  have h270_48 : (spF + 0x270#64).toNat + 48 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have ha90_nz : spF + 0xa90#64 ≠ 0#64 := by dsimp only [spF]; bv_omega
  have ha90_al : (spF + 0xa90#64).toNat % 8 = 0 := by dsimp only [spF]; bv_omega
  refine reaches_with_wsMdp wsMdpWin_1b10 0x1b10 0xf8 hven hctx (by decide) rfl
    (by sep_frame; exact Entails.rfl) fun [_] hcode0 hven0 => ?_
  have _ := hcode0; have _ := hven0 wsMdpWin_1b10.id 0x114
  change rC.sp = spF at hspC; change rC.x27 = spF + 0x210#64 at hx27
  sym_regs
  sym_steps to 0x114
  sym_call (liftMdpAtomOk wsMdpWin_1b10 0x1b10 (by decide)
    (htry_fail (spF + 0x270#64) (spF + 0xa90#64) a.remoteAddrPtr a.localAddrPtr a.ctPtr
      nextPtr dqR dqL dqCt dqTape bobSd pm.message innerAddrs .preKey 0#64
      rName rDev32 lName lDev32 tape paC saC))
  mdp_bind_call rb0 (simdV10To15Eq_upd hsimdC) rTd1 hcsTd1 hsimdTd1
  sym_open_inv as ⟨pa1, sa1, sdErr1, nextPtr1, tape1, hpa1, hsa1⟩
  refine reaches_apply_sub (macFailSpe_split_48 (block := m.Block) (src := spF + 0x270#64))
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨rawErr1, HErr1, hraw48, hrawW0, hpackErr1⟩
  have hw0_sp := split_ptsTo_48_w0 (spF + 0x270#64) hraw48
  rw [hrawW0] at hw0_sp
  sep_rw [Entails.of_eq hw0_sp]
  sym_steps; sym_bind_regs r2cd4
  exit_mdp_to ctx 0x2cd4#64
  sep_rw [Entails.of_eq hw0_sp.symm]
  exact Reaches.mono_pre (by dsimp only [Ws3bCommonProto, Ws3bTry1Stack, ptsToU64, spF]; sep_cancel)
    (hk pa1 sa1 sdErr1 nextPtr1 tape1 rawErr1 HErr1 r2cd4 hpa1 hsa1 hraw48 hpackErr1
      rfl rfl rfl rfl rfl rfl rfl rfl (simdV10To15Eq_upd hsimdTd1))

private theorem ws_stageb_try2_1f6c {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (a : MdpFrontArgs)
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps}
    {abortPre Keep : SepProp}
    {rb0 r1f6c : MachineRegs} {rem pa3 sa3 errCap : Nat}
    {errBuf nextPtr1 : BitVec 64} {dqCt dqR dqL dqTape : Dfrac}
    {pm : PreKeySignalMessage} {innerAddrs : Option (List (BitVec 8))}
    {rName : List (BitVec 8)} {rDev : BitVec 8} {rDev32 : BitVec 32}
    {lName : List (BitVec 8)} {lDev : BitVec 8} {lDev32 : BitVec 32}
    {tape1 : List (BitVec 8)} {oldSd oldSd' : ProtoSessionData}
    {pt : List (BitVec 8)} {post : BitVec 64 → SepProp}
    (hven : ∀ id off, pl.veneerAt id off = none)
    (hctx : ctx ⊢ WeakStateDecryptPrekeyCtx pl)
    (htry_ok : ∀ sretPtr statePtr senderPtr receiverPtr smPtr np dqS dqR' dqSm dqTp
      sd sm smA mt st sN sD rN rD tp pa sa,
      AbiCallOk onExit (pl.atomAddr tryDecryptWithStateAtom.id) ctx
        (tryDecryptWithStateSpec m F K pops abortPre sretPtr statePtr senderPtr receiverPtr
          smPtr np dqS dqR' dqSm dqTp sd sm smA mt st sN sD rN rD tp pa sa))
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3312 ≤ rb0.sp.toNat)
    (hct_nz : a.ctPtr ≠ 0#64) (hct_al : a.ctPtr.toNat % 8 = 0)
    (hrem_nz : a.remoteAddrPtr ≠ 0#64) (hrem_al : a.remoteAddrPtr.toNat % 8 = 0)
    (hloc_nz : a.localAddrPtr ≠ 0#64) (hloc_al : a.localAddrPtr.toNat % 8 = 0)
    (hr32 : rDev32.truncate 8 = rDev) (hl32 : lDev32.truncate 8 = lDev)
    (hrem_td : tryDecryptStackNeed m pops ≤ rem)
    (hsm_addrs : innerAddrs = pm.message.addresses)
    (htry2_bnd : TryDecryptWithStateBounded F K pops oldSd pm.message rName lName tape1)
    (htry2_pred : pops.tryDecryptPred oldSd pm.message .preKey rName rDev lName lDev tape1)
    (htry2_ok : evalTryDecryptWithState F K pops oldSd pm.message .preKey
      rName (rDev.zeroExtend 32) lName (lDev.zeroExtend 32) tape1 = .ok (pt, oldSd'))
    (hpa3 : tryDecryptPhysCost pops pm.message.ciphertext.length ≤ pa3)
    (hsa3 : tryDecryptSlotsCost pops pm.message.ciphertext.length ≤ sa3)
    (hsp_3 : r1f6c.sp = rb0.sp - 0xce0#64) (hx21_3 : r1f6c.x21 = (rb0.sp - 0xce0#64) + 0xa90#64)
    (hx19_3 : r1f6c.x19 = a.futPtr) (hx29_3 : r1f6c.x29 = rb0.sp - 0x60#64)
    (hsimd_3 : SimdV10To15Eq rb0 r1f6c)
    (hk : ∀ (nextPtr2 : BitVec 64) (tape2 : List (BitVec 8)) pa4 sa4 (rD : MachineRegs),
      pa3 - tryDecryptPhysCost pops pm.message.ciphertext.length ≤ pa4 →
      sa3 - tryDecryptSlotsCost pops pm.message.ciphertext.length ≤ sa4 →
      rD.sp = rb0.sp - 0xce0#64 → rD.x19 = a.futPtr →
      rD.x21 = (rb0.sp - 0xce0#64) + 0xa90#64 →
      rD.x27 = (rb0.sp - 0xce0#64) + 0x210#64 →
      rD.x29 = rb0.sp - 0x60#64 → SimdV10To15Eq rb0 rD →
      let spF := rb0.sp - 0xce0#64
      Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x2d50#64)
        (ctx ∗ regsOwn rD ∗ StackBelow spF rem ∗
         LibsignalBinary.Proofs.Protocol.DefsLayout.SignalMessageOwn m.Block a.ctPtr dqCt pm.message innerAddrs ∗
         CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
         CliAddressOwn m.Block a.localAddrPtr dqL lName lDev ∗
         CoinsState pl dqTape nextPtr2 tape2 ∗ CliHwStorageInv pl ∗
         ptsToU64 (spF + 0x70#64) .full a.remoteAddrPtr ∗
         ptsToUninit (spF + 0x78#64) 0x38 ∗
         PollReadyVecResultOwn m.Block (spF + 0x270#64) (some pt) ∗
         ptsToUninit (spF + 0x2a0#64) 0x128 ∗
         Ws3bErrVecStack spF errBuf errCap ∗
         SessionStructureOwn m.Block (spF + 0x930#64) .full oldSd' ∗
         m.Heap pa4 sa4 ∗ Keep) post) :
    let spF := rb0.sp - 0xce0#64
    Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x1f6c#64)
      (ctx ∗ regsOwn r1f6c ∗ StackBelow spF rem ∗
       Ws3bCommonProto m a dqCt dqR dqL pm innerAddrs rName rDev32 lName lDev32 ∗
       CoinsState pl dqTape nextPtr1 tape1 ∗ CliHwStorageInv pl ∗
       ptsToU64 (spF + 0x70#64) .full a.remoteAddrPtr ∗
       ptsToU64 (spF + 0x78#64) .full a.localAddrPtr ∗
       ptsToUninit (spF + 0x80#64) 16 ∗ ptsToUninit (spF + 0x90#64) 16 ∗
       ptsToU64 (spF + 0xa0#64) .full a.ctPtr ∗
       ptsToU32 (spF + 0xa8#64) .full (pm.message.messageVersion.zeroExtend 32) ∗
       ptsToUninit (spF + 0xac#64) 4 ∗
       ptsToUninit (spF + 0x270#64) 48 ∗ ptsToUninit (spF + 0x2a0#64) 0x100 ∗
       ptsToU64 (spF + 0x3a0#64) .full a.remoteAddrPtr ∗
       ptsToUninit (spF + 0x3a8#64) 4 ∗ ptsToU8 (spF + 0x3ac#64) .full 3#8 ∗
       ptsToUninit (spF + 0x3ad#64) 3 ∗
       ptsToU64 (spF + 0x3b0#64) .full (spF + 0x3ac#64) ∗
       ptsToU64 (spF + 0x3b8#64) .full a.ctPtr ∗
       ptsToU64 (spF + 0x3c0#64) .full (spF + 0x3a0#64) ∗
       Ws3bErrVecStack spF errBuf errCap ∗
       SessionStructureOwn m.Block (spF + 0x930#64) .full oldSd ∗
       m.Heap pa3 sa3 ∗ Keep) post := by
  dsimp only [Ws3bCommonProto, Ws3bErrVecStack]; set spF := rb0.sp - 0xce0#64
  have hsp_lt : spF.toNat + 0xc70 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have h270_nz : spF + 0x270#64 ≠ 0#64 := by dsimp only [spF]; bv_omega
  have h270_al : (spF + 0x270#64).toNat % 8 = 0 := by dsimp only [spF]; bv_omega
  have h270_48 : (spF + 0x270#64).toNat + 48 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have h930_nz : spF + 0x930#64 ≠ 0#64 := by dsimp only [spF]; bv_omega
  have h930_al : (spF + 0x930#64).toNat % 8 = 0 := by dsimp only [spF]; bv_omega
  have heval2 := evalTryDecryptWithState_dev32_eq F K pops oldSd pm.message .preKey
    rName rDev32 rDev lName lDev32 lDev tape1 hr32 hl32
  have htry2_ok' : evalTryDecryptWithState F K pops oldSd pm.message .preKey
      rName rDev32 lName lDev32 tape1 = .ok (pt, oldSd') := by
    rw [heval2]; exact htry2_ok
  have hpan2_f : (evalTryDecryptWithState F K pops oldSd pm.message .preKey
      rName rDev32 lName lDev32 tape1).isPanic = false := by
    rw [htry2_ok']; rfl
  have htrp2 : pops.tryDecryptPred oldSd pm.message .preKey rName (rDev32.truncate 8)
      lName (lDev32.truncate 8) tape1 := by
    rw [hr32, hl32]; exact htry2_pred
  refine reaches_with_wsMdp wsMdpWin_1f20 0x1f20 0x4c hven hctx (by decide) rfl
    (by sep_frame; exact Entails.rfl) fun [_] hcode4 hven4 => ?_
  have _ := hcode4; have _ := hven4 wsMdpWin_1f20.id 0x68
  change r1f6c.sp = spF at hsp_3; change r1f6c.x21 = spF + 0xa90#64 at hx21_3
  have hx29_sp : r1f6c.x29 = spF + 0xc80#64 := by rw [hx29_3]; dsimp only [spF]; bv_omega
  sym_regs
  sym_steps to 0x68
  sym_call (liftMdpAtomOk wsMdpWin_1f20 0x1f20 (by decide)
    (htry_ok (spF + 0x270#64) (spF + 0x930#64) a.remoteAddrPtr a.localAddrPtr a.ctPtr
      nextPtr1 dqR dqL dqCt dqTape oldSd pm.message innerAddrs .preKey 1#64
      rName rDev32 lName lDev32 tape1 pa3 sa3))
  mdp_bind_call rb0 (simdV10To15Eq_upd hsimd_3) rTd2 hcsTd2 hsimdTd2
  rw [htry2_ok']; dsimp only
  sym_open_inv as ⟨pa4, sa4, nextPtr2, tape2, hpa4, hsa4⟩
  dsimp only [PollReadyVecResultOwn]
  sym_open_inv as ⟨tail16Pt, hsp624, hl16Pt⟩
  sym_steps; sym_bind_regs rD
  exit_mdp_to ctx 0x2d50#64
  refine reaches_apply_sub (mdp_repack_pollReadyVec_ok hsp624 hl16Pt)
    (by dsimp only [ptsToU64, LibsignalBinary.Proofs.Protocol.DefsLayout.resultOkNeg2Word]; sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub
    (hr32 ▸ LibsignalBinary.Proofs.Cli.ExtDepsProtocol1.protocolAddressOwn_to_cliAddressOwn
      m.Block a.remoteAddrPtr dqR rName rDev32)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub
    (hl32 ▸ LibsignalBinary.Proofs.Cli.ExtDepsProtocol1.protocolAddressOwn_to_cliAddressOwn
      m.Block a.localAddrPtr dqL lName lDev32)
    (by sep_frame; exact Entails.rfl) ?_
  sym_reclaim spF + 0x78#64, 0x38
  sym_reclaim spF + 0x2a0#64, 0x128
  exact Reaches.mono_pre (by dsimp only [Ws3bErrVecStack, ptsToU64, spF]; sep_cancel)
    (hk nextPtr2 tape2 pa4 sa4 rD hpa4 hsa4 rfl rfl rfl rfl
      (by dsimp only [rD, spF]; bv_omega) (simdV10To15Eq_upd hsimdTd2))

private theorem ws_stageb_err_and_prev_init_2cd4 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (a : MdpFrontArgs)
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps}
    {abortPre Keep : SepProp} {rb0 r2cd4 : MachineRegs}
    {rem pa1 sa1 : Nat} {prevBuf elemPtr : BitVec 64}
    {sdErr1 oldSd : ProtoSessionData} {rawErr1 : List (BitVec 8)}
    {HErr1 : SepProp} {post : BitVec 64 → SepProp}
    (hpl : WeakStatePlacement pl)
    (hctx : ctx ⊢ WeakStateDecryptPrekeyCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hp : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3312 ≤ rb0.sp.toNat)
    (hrem_log : 432 ≤ rem) (hrem_call : pops.callStack ≤ rem)
    (hrem_free : 128 + m.freeStackNeed ≤ rem)
    (hver_old : oldSd.sessionVersion = 4#32)
    (harch : SessionStructureArchiveBounded oldSd)
    (heptr_bd : elemPtr.toNat + (encodeSessionStructure oldSd).length ≤ 2 ^ 64)
    (hraw48 : rawErr1.length = 48)
    (hpackErr1 : ∀ dst, dst.toNat + 48 ≤ 2 ^ 64 →
      (ptsTo dst .full rawErr1 ∗ HErr1) ⊢ MacFailSpeOwn m.Block dst)
    (hpa1 : pops.callPhys ≤ pa1) (hsa1 : pops.callSlots ≤ sa1)
    (hsp2c : r2cd4.sp = rb0.sp - 0xce0#64) (h19_2c : r2cd4.x19 = a.futPtr)
    (h23_2c : r2cd4.x23 = speTagBaseWord + 0x18#64) (h25_2c : r2cd4.x25 = a.remoteAddrPtr)
    (h26_2c : r2cd4.x26 = (rb0.sp - 0xce0#64) + 0x370#64)
    (h27_2c : r2cd4.x27 = (rb0.sp - 0xce0#64) + 0x210#64)
    (h28_2c : r2cd4.x28 = a.cxPtr) (h29_2c : r2cd4.x29 = rb0.sp - 0x60#64)
    (hsimdTd1 : SimdV10To15Eq rb0 r2cd4)
    (hk : ∀ (errCap : Nat) (errBuf : BitVec 64) pa2 sa2 (r20f4 : MachineRegs),
      1 ≤ errCap → 48 * errCap < 2 ^ 63 →
      errBuf ≠ 0#64 → errBuf.toNat % 8 = 0 → errBuf.toNat + 48 * errCap ≤ 2 ^ 64 →
      pa1 - pops.callPhys ≤ pa2 → sa1 - pops.callSlots ≤ sa2 →
      MdpMergeSavedRegs rb0 (mkPrevMdpArgs a r20f4.x20) prevBuf r20f4 →
      let spF := rb0.sp - 0xce0#64
      Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x20f4#64)
        (ctx ∗ regsOwn r20f4 ∗ StackBelow spF rem ∗
         Ws3bPrevHdr a prevBuf elemPtr oldSd ∗
         ptsToUninit (spF + 0x80#64) 16 ∗ ptsToUninit (spF + 0x90#64) 16 ∗
         ptsToUninit (spF + 0xb8#64) 8 ∗
         ptsToU128 (spF + 0xc0#64) .full cst16Off20Val ∗
         ptsToUninit (spF + 0x270#64) 48 ∗
         Ws3bErrVecStack spF errBuf errCap ∗
         ptsToUninit (spF + 0x3e8#64) 0x178 ∗
         ptsToUninit (spF + 0x560#64) 320 ∗
         ptsToUninit (spF + 0x6a0#64) 320 ∗
         ptsToUninit (spF + 0x7e0#64) 320 ∗
         MdpEmptySessionSlotsOwn spF ∗
         ptsToUninit (spF + 0xa88#64) 8 ∗
         ptsToUninit (spF + 0xa90#64) 104 ∗
         ptsToUninit (spF + 0xaf8#64) 240 ∗
         CliProstBufCursorOwn (spF + 0xbe8#64) (spF + 0x920#64) elemPtr
           (encodeSessionStructure oldSd) ∗
         ptsToUninit (spF + 0xbf0#64) 104 ∗
         ptsToUninit (spF + 0xc58#64) 24 ∗
         MacFailSpeOwn m.Block errBuf ∗
         ptsToUninit (errBuf + 48#64) (48 * (errCap - 1)) ∗
         m.Block errBuf (48 * errCap) ∗
         m.Heap pa2 sa2 ∗ Keep) post) :
    let spF := rb0.sp - 0xce0#64
    Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x2cd4#64)
      (ctx ∗ regsOwn r2cd4 ∗ StackBelow spF rem ∗
       Ws3bPrevHdr a prevBuf elemPtr oldSd ∗
       ptsToUninit (spF + 0x80#64) 32 ∗
       ptsToUninit (spF + 0xb8#64) 0x18 ∗
       ptsTo (spF + 0x270#64) .full rawErr1 ∗ HErr1 ∗
       ptsToU64 (spF + 0x3c8#64) .full 0#64 ∗
       ptsToU64 (spF + 0x3d0#64) .full 8#64 ∗
       ptsToU64 (spF + 0x3d8#64) .full 0#64 ∗
       ptsToUninit (spF + 0x3e0#64) 0x6b0 ∗
       SessionStructureOwn m.Block (spF + 0xa90#64) .full sdErr1 ∗
       ptsToUninit (spF + 0xbe8#64) 0x88 ∗
       m.Heap pa1 sa1 ∗ Keep) post := by
  dsimp only [Ws3bPrevHdr]; set spF := rb0.sp - 0xce0#64
  have hven : ∀ id off, pl.veneerAt id off = none := hpl.no_veneers
  have hsp_lt : spF.toNat + 0xc70 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have h3c8_al : (spF + 0x3c8#64).toNat % 8 = 0 := by dsimp only [spF]; bv_omega
  have h3c8_16 : (spF + 0x3c8#64).toNat + 16 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  let encBs := encodeSessionStructure oldSd
  have henc_ne : encBs ≠ [] :=
    encodeSessionStructure_ne_nil_of_ver_ne_zero (by rw [hver_old]; decide)
  have henc_pos : 1 ≤ encBs.length := List.length_pos_of_ne_nil henc_ne
  have henc_24 : encBs.length ≤ 2 ^ 24 :=
    Nat.le_trans harch.2.2.2.2.2.2.2.2.2.2 (by decide)
  sym_uninit_split spF + 0x3e0#64, [32, 16, 0x680]
  sep_rw [Entails.of_eq (split_ptsTo_48_q3 (spF + 0x270#64) hraw48)]
  refine reaches_with_wsMdp wsMdpWin_2cd4 0x2cd4 0 hven hctx (by decide) rfl
    (by sep_frame; exact Entails.rfl) fun [_] hcode1 hven1 => ?_
  have _ := hcode1
  have _ := hven1 wsMdpWin_2cd4.id 0x48
  have _ := hven1 wsMdpWin_2cd4.id 0x60
  change r2cd4.sp = spF at hsp2c; change r2cd4.x26 = spF + 0x370#64 at h26_2c
  change r2cd4.x27 = spF + 0x210#64 at h27_2c
  sym_regs
  sym_steps to 0x48
  sym_call (liftMdpAtomOk wsMdpWin_2cd4 0x2cd4 (by decide)
    (ws_try_decrypt_from_record_closure_ok hctx hlog))
  mdp_bind_call rb0 (simdV10To15Eq_upd hsimdTd1) rLog hcsLog hsimdLog
  sym_steps to 0x60
  have hgrow_p : (spF + 0x3c8#64).toNat % 8 = 0 ∧ (spF + 0x3c8#64).toNat + 16 ≤ 2 ^ 64 ∧
      1 ≤ 48 ∧ ([] : List (BitVec 8)).length ≤ 48 * 0 ∧ 48 * max 4 (2 * 0) < 2 ^ 62 ∧
      pops.callPhys ≤ pa1 ∧ pops.callSlots ≤ sa1 :=
    ⟨h3c8_al, h3c8_16, by decide, by decide, by decide, hpa1, hsa1⟩
  sym_call (liftMdpSymOk wsMdpWin_2cd4 0x2cd4
    (hp.grow_one_spe_ok (spF + 0x3c8#64) 8#64 0 [] pa1 sa1 (by decide)))
  mdp_bind_call rb0 hsimdLog rGr hcsGr hsimdGr
  sym_open_inv as ⟨errCap, errBuf, pa2, sa2, hcap_pos, hcap_le, hcap48,
    hebuf_nz, hebuf_al, hebuf_bd, hpa2, hsa2⟩
  dsimp only [List.length_nil, Nat.sub_zero]
  simp only [AtomSep.ptsTo_nil, emp_sepConj]
  have hebuf_sp : ptsToUninit errBuf (48 * errCap) =
      (ptsToUninit errBuf 32 ∗ ptsToUninit (errBuf + 32#64) 16 ∗
       ptsToUninit (errBuf + 48#64) (48 * (errCap - 1))) := by
    rw [split_uninit errBuf 48 (48 * (errCap - 1)) (48 * errCap) (by omega) (by omega),
      split_uninit errBuf 32 16 48]
    simp only [sepConj_assoc]
  sep_rw [Entails.of_eq hebuf_sp]
  sym_steps; sym_bind_regs r1db0
  exit_mdp_to ctx 0x1db0#64
  sym_reclaim spF + 0x270#64, 48
  sym_reclaim spF + 0x3e0#64, 0x6b0
  sym_uninit_split spF + 0x3e0#64, [8, 0x6a8]
  sym_uninit_split spF + 0x80#64, [16, 16]
  sym_uninit_split spF + 0xb8#64, [8, 16]
  refine reaches_with_wsMdp wsMdpWin_1db0 0x1db0 0 hven hctx (by decide) rfl
    (by sep_frame; exact Entails.rfl) fun [_] hcode2 hven2 => ?_
  have _ := hcode2; have _ := hven2 wsMdpWin_1db0.id 0x14
  have hc20 := ws_ctx_cst16_20_u128 hctx
  have hc50 := ws_ctx_cst16_50_u128 hpl hctx
  have hc70 := ws_ctx_cst16_70_u128 hpl hctx
  have hc18 := ws_ctx_cst8_18_exists_u64 hctx
  have hc10 := ws_ctx_cst8_10_u64 hctx
  rw [← shiftAtomPl_atomAddr_ne pl messageDecryptPrekeyClosureAtom.id wsMdpWin_1db0.id _ 0x1db0] at hc20 hc50 hc70 hc18 hc10
  dsimp only [ptsToU128, ptsToU64] at hc20 hc50 hc70 hc10
  refine reaches_pers_extract hc20 (hk := ?_)
  refine reaches_pers_extract hc50 (hk := ?_)
  refine reaches_pers_extract hc70 (hk := ?_)
  refine reaches_pers_extract hc18 (hk := ?_)
  sym_open_inv as ⟨w18⟩
  dsimp only [ptsToU64]
  refine reaches_pers_extract hc10 (hk := ?_)
  rw [cst16Off20Val_eq]
  sym_steps to 0x14
  have hdrop_rem : m.freeStackNeed ≤ rem := by omega
  sym_call (liftMdpAtomOk wsMdpWin_1db0 0x1db0 (by decide)
    (ws_drop_glue_session_structure_ok m (spF + 0xa90#64) sdErr1 pa2 sa2 hpl hctx hrt hm))
  mdp_bind_call rb0 (simdV10To15Eq_upd hsimdGr) rDr hcsDr hsimdDr
  have herr_repack :
      (ptsTo errBuf .full (leBytes128 (word128OfBytesLE rawErr1 0) ++
          leBytes128 (word128OfBytesLE (rawErr1.drop 16) 0)) ∗
       ptsToU128 (errBuf + 32#64) .full (word128OfBytesLE (rawErr1.drop 32) 0) ∗
       HErr1) ⊢ MacFailSpeOwn m.Block errBuf := by
    rw [← sepConj_assoc, ← split_ptsTo_48_q3 errBuf hraw48]
    exact hpackErr1 errBuf (by omega)
  refine reaches_apply_sub herr_repack (by dsimp only [ptsToU128]; sep_frame; exact Entails.rfl) ?_
  sym_steps; sym_bind_regs r1e6c
  exit_mdp_to ctx 0x1e6c#64
  sym_uninit_split spF + 0x3e8#64,
    [0x178, 320, 320, 320, 8, 8, 8, 8, 16, 8, 16, 8, 16, 8, 16, 8, 16, 8, 16, 96, 8, 40, 8, 24, 16, 8]
  have hel_pair := ptsToU64_pair_eq (prevBuf + 8#64) elemPtr (BitVec.ofNat 64 encBs.length)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hel_pair
  sep_rw [Entails.of_eq hel_pair]
  sym_uninit_split spF + 0xbe8#64, [8, 0x80]
  refine reaches_with_wsMdp wsMdpWin_1e6c 0x1e6c 0 hven hctx (by decide) rfl
    (by sep_frame; exact Entails.rfl) fun [_] hcode3 _ => ?_
  have _ := hcode3
  have hx29_e6c : r1e6c.x29 = spF + 0xc80#64 := by
    have : r1e6c.x29 = rb0.sp - 0x60#64 := rfl
    rw [this]; dsimp only [spF]; bv_omega
  rw [LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront1.regs_eq_of_fields
    r1e6c { r1e6c with x29 := spF + 0xc80#64 } (h29 := hx29_e6c)]
  sym_regs
  sym_steps to 0x6c
  sym_steps 1
  sym_branch hcbnz_len
  · sym_bind_regs r20f4
    exit_mdp_to ctx 0x20f4#64
    sep_rw [Entails.of_eq hel_pair.symm]
    have hz128 := zero128_split
    have hz64 := zero64_split_u32
    have hc20_sp := cst16Off20Val_split
    dsimp only [ptsToU128, ptsToU64] at hz128 hz64 hc20_sp
    rw [hz128 (spF + 0x940#64), hz128 (spF + 0x958#64),
      hz128 (spF + 0x970#64), hz128 (spF + 0x988#64),
      hz128 (spF + 0x9a0#64), hc20_sp (spF + 0x9b8#64),
      show leBytes64 0#64 ++ leBytes64 0#64 = leBytes128 0#128 by decide,
      hz128 (spF + 0xa78#64)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    rw [hz64 (spF + 0xa78#64), hz64 (spF + 0xa80#64)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    have hpack_cur :
        (ptsTo (spF + 0xbe8#64) .full (leBytes64 (spF + 0x920#64)) ∗
         ptsTo (spF + 0x920#64) .full (leBytes64 elemPtr) ∗
         ptsTo (spF + 0x928#64) .full (leBytes64 (BitVec.ofNat 64 encBs.length))) ⊢
        CliProstBufCursorOwn (spF + 0xbe8#64) (spF + 0x920#64) elemPtr encBs := by
      unfold CliProstBufCursorOwn; dsimp only [ptsToU64]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      exact pure_sepConj_intro_left ⟨by bv_omega, by bv_omega, by dsimp only [encBs]; omega⟩ Entails.rfl
    sep_rw [hpack_cur]
    sym_uninit_split spF + 0xa90#64, [104, 240]
    sym_uninit_split spF + 0xbf0#64, [104, 24]
    sym_reclaim spF + 0x80#64, 16
    sym_reclaim spF + 0x90#64, 16
    sym_reclaim spF + 0xb8#64, 8
    have hs20f4 : MdpMergeSavedRegs rb0 (mkPrevMdpArgs a r20f4.x20) prevBuf r20f4 :=
      ⟨rfl, rfl, rfl, trivial, rfl, rfl, rfl, rfl, rfl, rfl, rfl, simdV10To15Eq_upd hsimdDr⟩
    exact Reaches.mono_pre
      (by dsimp only [Ws3bPrevHdr, Ws3bErrVecStack, MdpEmptySessionSlotsOwn,
            ptsToU128, ptsToU64, ptsToU32, vecNoneNicheWord, spF]
          sep_cancel)
      (hk errCap errBuf pa2 sa2 r20f4 (by omega) hcap48 hebuf_nz hebuf_al hebuf_bd
        hpa2 hsa2 hs20f4)
  · exfalso
    have hzero : encBs.length = 0 := by
      have h0 : BitVec.ofNat 64 encBs.length = 0#64 := by
        simpa only [bne_eq_false_iff_eq] using hcbnz_len
      have h1 := congrArg BitVec.toNat h0
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h1
      exact h1
    omega

private theorem ws3b_budget {T P D c0 c1 c2 c3 c4 : Nat}
    (h0 : 2 * T + P + D ≤ c0) (h1 : c0 - T ≤ c1) (h2 : c1 - P ≤ c2)
    (h3 : c2 - D ≤ c3) (h4 : c3 - T ≤ c4) :
    T ≤ c0 ∧ P ≤ c1 ∧ D ≤ c2 ∧ T ≤ c3 ∧ c0 - 2 * T - P - D ≤ c4 := by omega

private theorem ws3b_budget1 {T P D c0 : Nat} (h0 : 2 * T + P + D ≤ c0) : T ≤ c0 := by omega
private theorem ws3b_budget2 {T P D c0 c1 : Nat} (h0 : 2 * T + P + D ≤ c0) (h1 : c0 - T ≤ c1) :
    P ≤ c1 := by omega
private theorem ws3b_budget3 {T P D c0 c1 c2 : Nat} (h0 : 2 * T + P + D ≤ c0)
    (h1 : c0 - T ≤ c1) (h2 : c1 - P ≤ c2) : D ≤ c2 := by omega
private theorem ws3b_budget4 {T P D c0 c1 c2 c3 : Nat} (h0 : 2 * T + P + D ≤ c0)
    (h1 : c0 - T ≤ c1) (h2 : c1 - P ≤ c2) (h3 : c2 - D ≤ c3) : T ≤ c3 := by omega

theorem ws_stageb_try1_prev_try2 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (hpool : HandshakeSmallPool onExit pl ctx m)
    (a : MdpFrontArgs)
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps}
    {abortPre Keep : SepProp}
    {rb0 rC : MachineRegs} {rem paC saC : Nat} {nextPtr : BitVec 64}
    {dqCt dqR dqL dqTape : Dfrac} {pm : PreKeySignalMessage}
    {innerAddrs : Option (List (BitVec 8))}
    {rName : List (BitVec 8)} {rDev : BitVec 8}
    {lName : List (BitVec 8)} {lDev : BitVec 8}
    {tape : List (BitVec 8)}
    {bobSd oldSd oldSd' : ProtoSessionData}
    {pt : List (BitVec 8)} {post : BitVec 64 → SepProp}
    (hpl : WeakStatePlacement pl)
    (hctx : ctx ⊢ WeakStateDecryptPrekeyCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hrts : RuntimeSatisfiesModule pl)
    (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hwire : ProtocolExtWire onExit pl ctx m)
    (hp : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (hslow : ∀ p s d dqO dqD b pa sa, AbiCallOk onExit (pl.symAddr decodeVarintSlowSym) ctx
      (decodeVarintSlowCallSpec (96 + m.mallocStackNeed) p s d dqO dqD b
        (⌜mallocPhysCost 72 ≤ pa ∧ mallocSlotsCost 72 ≤ sa⌝ ∗ m.Heap pa sa)
        (fun k bp => ProstDecodeErrorInnerOwn m.Block bp k 0 [] ∗
          m.Heap (pa - mallocPhysCost 72) (sa - mallocSlotsCost 72))))
    (htry_fail : ∀ sretPtr statePtr senderPtr receiverPtr smPtr np dqS dqR' dqSm dqTp
      sd sm smA mt st sN sD rN rD tp pa sa,
      AbiCallOk onExit (pl.atomAddr tryDecryptWithStateAtom.id) ctx
        (tryDecryptMacFailSpec m F K pops sretPtr statePtr senderPtr receiverPtr smPtr np
          dqS dqR' dqSm dqTp sd sm smA mt st sN sD rN rD tp pa sa))
    (htry_ok : ∀ sretPtr statePtr senderPtr receiverPtr smPtr np dqS dqR' dqSm dqTp
      sd sm smA mt st sN sD rN rD tp pa sa,
      AbiCallOk onExit (pl.atomAddr tryDecryptWithStateAtom.id) ctx
        (tryDecryptWithStateSpec m F K pops abortPre sretPtr statePtr senderPtr receiverPtr
          smPtr np dqS dqR' dqSm dqTp sd sm smA mt st sN sD rN rD tp pa sa))
    (ha : MdpFrontArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0)
    (hf_le : 3312 ≤ rb0.sp.toNat)
    (hrem_td : tryDecryptStackNeed m pops ≤ rem)
    (hrem_prev : 432 + chainMergeSubStack m pops ≤ rem)
    (hrem_call : pops.callStack ≤ rem)
    (hrem_free : 128 + m.freeStackNeed ≤ rem)
    (hsm_addrs : innerAddrs = pm.message.addresses)
    (hver_old : oldSd.sessionVersion = 4#32)
    (hver_msg : pm.message.messageVersion.zeroExtend 32 = 4#32)
    (harch : SessionStructureArchiveBounded oldSd)
    (htry1_bnd : TryDecryptWithStateBounded F K pops bobSd pm.message rName lName tape)
    (htry1_fail : ∀ rDev32 lDev32, rDev32.truncate 8 = rDev → lDev32.truncate 8 = lDev →
      TryDecryptMacFailPath F K pops bobSd pm.message .preKey
        rName rDev32 lName lDev32 tape)
    (htry2_bnd : ∀ tp', TryDecryptWithStateBounded F K pops oldSd pm.message rName lName tp')
    (htry2_pred : ∀ tp', pops.tryDecryptPred oldSd pm.message .preKey rName rDev lName lDev tp')
    (htry2_ok : ∀ tp', evalTryDecryptWithState F K pops oldSd pm.message .preKey
      rName (rDev.zeroExtend 32) lName (lDev.zeroExtend 32) tp' = .ok (pt, oldSd'))
    (hpaC : 2 * tryDecryptPhysCost pops pm.message.ciphertext.length +
      pops.callPhys + sessionDecodePhys pops oldSd ≤ paC)
    (hsaC : 2 * tryDecryptSlotsCost pops pm.message.ciphertext.length +
      pops.callSlots + sessionDecodeSlots pops oldSd ≤ saC)
    (hspC : rC.sp = rb0.sp - 0xce0#64) (hx19 : rC.x19 = a.futPtr)
    (hx27 : rC.x27 = (rb0.sp - 0xce0#64) + 0x210#64)
    (hx29 : rC.x29 = rb0.sp - 0x60#64) (hsimdC : SimdV10To15Eq rb0 rC)
    (hk : ∀ (errCap : Nat) (errBuf nextPtr2 : BitVec 64) (tape2 : List (BitVec 8))
      paD saD (rD : MachineRegs),
      1 ≤ errCap → 48 * errCap < 2 ^ 63 →
      errBuf ≠ 0#64 → errBuf.toNat % 8 = 0 → errBuf.toNat + 48 * errCap ≤ 2 ^ 64 →
      paC - 2 * tryDecryptPhysCost pops pm.message.ciphertext.length -
        pops.callPhys - sessionDecodePhys pops oldSd ≤ paD →
      saC - 2 * tryDecryptSlotsCost pops pm.message.ciphertext.length -
        pops.callSlots - sessionDecodeSlots pops oldSd ≤ saD →
      rD.sp = rb0.sp - 0xce0#64 → rD.x19 = a.futPtr →
      rD.x21 = (rb0.sp - 0xce0#64) + 0xa90#64 →
      rD.x27 = (rb0.sp - 0xce0#64) + 0x210#64 →
      rD.x29 = rb0.sp - 0x60#64 → SimdV10To15Eq rb0 rD →
      let spF := rb0.sp - 0xce0#64
      Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x2d50#64)
        (ctx ∗ regsOwn rD ∗ StackBelow spF rem ∗ ptsToUninit a.pollSretPtr 48 ∗
         ptsToUninit a.futPtr 0x70 ∗ MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
         SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full
           [encodeSessionStructure oldSd] (some bobSd) ∗
         PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
         CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
         CliAddressOwn m.Block a.localAddrPtr dqL lName lDev ∗
         CoinsState pl dqTape nextPtr2 tape2 ∗ CliHwStorageInv pl ∗
         ptsToUninit spF 0x60 ∗
         ptsToU64 (spF + 0x60#64) .full (a.ctPtr + 0xc8#64) ∗
         ptsToU64 (spF + 0x68#64) .full (a.futPtr + 0xe0#64) ∗
         ptsToU64 (spF + 0x70#64) .full a.remoteAddrPtr ∗
         ptsToUninit (spF + 0x78#64) 0x38 ∗
         ptsToU64 (spF + 0xb0#64) .full a.cxPtr ∗
         ptsToUninit (spF + 0xb8#64) 0x18 ∗
         ptsToU64 (spF + 0xd0#64) .full a.pollSretPtr ∗
         ptsToUninit (spF + 0xd8#64) 0x198 ∗
         PollReadyVecResultOwn m.Block (spF + 0x270#64) (some pt) ∗
         ptsToUninit (spF + 0x2a0#64) 0x128 ∗
         ptsToU64 (spF + 0x3c8#64) .full (BitVec.ofNat 64 errCap) ∗
         ptsToU64 (spF + 0x3d0#64) .full errBuf ∗
         ptsToU64 (spF + 0x3d8#64) .full 1#64 ∗
         ptsToU64 (spF + 0x3e0#64) .full (-1#64) ∗
         ptsToUninit (spF + 0x3e8#64) 0x538 ∗
         ptsToU64 (spF + 0x920#64) .full 0#64 ∗
         ptsToUninit (spF + 0x928#64) 8 ∗
         SessionStructureOwn m.Block (spF + 0x930#64) .full oldSd' ∗
         ptsToUninit (spF + 0xa88#64) 8 ∗
         ptsToUninit (spF + 0xa90#64) 0x1e0 ∗
         MacFailSpeOwn m.Block errBuf ∗
         ptsToUninit (errBuf + 48#64) (48 * (errCap - 1)) ∗
         m.Block errBuf (48 * errCap) ∗
         MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗ m.Heap paD saD ∗ Keep) post) :
    let spF := rb0.sp - 0xce0#64
    Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x1c08#64)
      (ctx ∗ regsOwn rC ∗ StackBelow spF rem ∗ ptsToUninit a.pollSretPtr 48 ∗
       ptsToUninit a.futPtr 0x70 ∗ MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
       SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full
         [encodeSessionStructure oldSd] (some bobSd) ∗
       PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
       CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
       CliAddressOwn m.Block a.localAddrPtr dqL lName lDev ∗
       CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗
       WeakStatePostCloneStack m spF a pm bobSd ∗
       MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗ m.Heap paC saC ∗ Keep) post := by
  dsimp only; set spF := rb0.sp - 0xce0#64
  have hven : ∀ id off, pl.veneerAt id off = none := hpl.no_veneers
  have hsp_lt : spF.toNat + 0xc70 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  rcases ha with ⟨_, _, _, _, _, _, _, _, _, hct_nz, hct_al, hct_248,
    hrem_nz, hrem_al, hloc_nz, hloc_al, _⟩
  dsimp only [WeakStatePostCloneStack]
  sep_rw [cliAddressOwn_to_protocolAddressOwn m.Block a.remoteAddrPtr dqR rName rDev]
  sym_open_inv as ⟨rDev32, hr32⟩
  sep_rw [cliAddressOwn_to_protocolAddressOwn m.Block a.localAddrPtr dqL lName lDev]
  sym_open_inv as ⟨lDev32, hl32⟩
  dsimp only [PreKeySignalMessageOwn]; sym_open_inv as ⟨pad7Pm, _, hpad7Pm⟩
  sym_uninit_split spF + 0xd8#64, [0x198, 48, 0x100]
  -- 1. First try_decrypt_with_state at +0x1c08 -> +0x2cd4
  refine Reaches.mono_pre
    (by dsimp only [Ws3bCommonProto, Ws3bTry1Stack, ptsToU64]; sep_frame; exact Entails.rfl) <|
    ws_stageb_try1_1c08 m a (rb0 := rb0) (rC := rC) (rem := rem) (paC := paC) (saC := saC)
      (nextPtr := nextPtr) (rDev32 := rDev32) (lDev32 := lDev32) (tape := tape) (bobSd := bobSd)
      hven hctx htry_fail hsp0 hf_le hct_nz hct_al hrem_nz hrem_al hloc_nz hloc_al
      hrem_td hsm_addrs htry1_bnd (htry1_fail rDev32 lDev32 hr32 hl32)
      (ws3b_budget1 hpaC) (ws3b_budget1 hsaC)
      hspC hx19 hx27 hx29 hsimdC
      fun pa1 sa1 sdErr1 nextPtr1 tape1 rawErr1 HErr1 r2cd4 hpa1 hsa1 hraw48 hpackErr1
        hsp2c h19_2c h23_2c h25_2c h26_2c h27_2c h28_2c h29_2c hsimdTd1 => ?_
  dsimp only [Ws3bCommonProto, Ws3bTry1Stack]
  -- Unpack SessionRecordRawOwn [encodeSessionStructure oldSd] (some bobSd)
  let encBs := encodeSessionStructure oldSd
  have henc_ne : encBs ≠ [] :=
    encodeSessionStructure_ne_nil_of_ver_ne_zero (by rw [hver_old]; decide)
  have henc_pos : 1 ≤ encBs.length := List.length_pos_of_ne_nil henc_ne
  dsimp only [SessionRecordRawOwn]
  sym_open_inv as ⟨hrec368⟩
  sym_open_inv [RustVecVecU8Own] as ⟨prevCap, prevBuf, hprev24, hpcap_ge1, hpcap63,
    hp24_63, hpbuf_nz, hpbuf_al, hpbuf_bd⟩
  dsimp only [List.length_singleton] at hpcap_ge1 ⊢
  have hpcap_ne0 : prevCap ≠ 0 := Nat.ne_of_gt hpcap_ge1
  simp only [hpcap_ne0, ↓reduceIte]
  dsimp only [RustVecU8SliceOwn]; rw [sepConj_emp]
  sym_open_inv [RustVecU8Own] as ⟨elemCap, elemPtr, helem24, hecap_ge, hecap63,
    heptr_nz, heptr_bd⟩
  have hecap_ne0 : elemCap ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le henc_pos hecap_ge)
  simp only [hecap_ne0, ↓reduceIte]
  rw [show (a.futPtr + 0xe0#64) + 16#64 = a.futPtr + 0xf0#64 by bv_omega,
    show (a.futPtr + 0xe0#64) + 8#64 = a.futPtr + 0xe8#64 by bv_omega]
  -- 2-4. Push err1, drop sdErr1, init prev decode cursor (+0x2cd4 -> +0x20f4)
  refine Reaches.mono_pre (by dsimp only [Ws3bPrevHdr, ptsToU64]; sep_frame; exact Entails.rfl) <|
    ws_stageb_err_and_prev_init_2cd4 m a (rb0 := rb0) (r2cd4 := r2cd4) (rem := rem)
      (pa1 := pa1) (sa1 := sa1) (prevBuf := prevBuf) (elemPtr := elemPtr)
      (sdErr1 := sdErr1) (oldSd := oldSd) (rawErr1 := rawErr1) (HErr1 := HErr1)
      hpl hctx hrt hm hlog hp hsp0 hf_le (Nat.le_trans (Nat.le_add_right _ _) hrem_prev)
      hrem_call hrem_free hver_old harch
      (Nat.le_trans (Nat.add_le_add_left hecap_ge _) heptr_bd)
      hraw48 hpackErr1 (ws3b_budget2 hpaC hpa1) (ws3b_budget2 hsaC hsa1)
      hsp2c h19_2c h23_2c h25_2c h26_2c h27_2c h28_2c h29_2c hsimdTd1
      fun errCap errBuf pa2 sa2 r20f4 hcap_pos hcap48 hebuf_nz hebuf_al hebuf_bd
        hpa2 hsa2 hs20f4 => ?_
  dsimp only [Ws3bPrevHdr, Ws3bErrVecStack]
  -- 5. Full archived-session decode (+0x20f4 -> +0x1f6c)
  refine Reaches.mono_pre (by sep_frame; exact Entails.rfl) <|
    mdp_decode_old_session_at_20f4 m hpool pops (mkPrevMdpArgs a r20f4.x20) oldSd
      (pm.message.messageVersion.zeroExtend 32) prevBuf elemPtr .full
      rem pa2 sa2 rb0 r20f4 _ post hsp0 hf_le
      (Nat.le_trans (Nat.add_le_add_right (by decide) _) hrem_prev) hver_old harch hver_msg
      (ws3b_budget3 hpaC hpa1 hpa2) (ws3b_budget3 hsaC hsa1 hsa2)
      hpl hctx hrt hm hrts hwire hp hslow hs20f4
      fun r1f6c pa3 sa3 hsp_3 hx21_3 hx19_3 _ _ _ _ _ hx29_3 hsimd_3 hpa3 hsa3 => ?_
  -- Repack SessionRecordRawOwn [encodeSessionStructure oldSd] (some bobSd)
  have hpack_elem :
      (ptsToU64 prevBuf .full (BitVec.ofNat 64 elemCap) ∗
       ptsTo (prevBuf + 8#64) .full (leBytes64 elemPtr) ∗
       ptsTo (prevBuf + 16#64) .full (leBytes64 (BitVec.ofNat 64 encBs.length)) ∗
       ptsTo elemPtr .full encBs ∗
       ptsToUninit (elemPtr + BitVec.ofNat 64 encBs.length) (elemCap - encBs.length) ∗
       m.Block elemPtr elemCap) ⊢
      RustVecU8Own m.Block prevBuf .full encBs := by
    unfold RustVecU8Own; dsimp only [ptsToU64]
    refine Entails.trans ?_ (sepExists_intro _ elemCap)
    refine Entails.trans ?_ (sepExists_intro _ elemPtr)
    simp only [hecap_ne0, ↓reduceIte]
    exact pure_sepConj_intro_left ⟨helem24, hecap_ge, hecap63, heptr_nz, heptr_bd⟩ Entails.rfl
  sep_rw [hpack_elem]
  have hpack_rec :
      (ptsToU64 (a.futPtr + 0xe0#64) .full (BitVec.ofNat 64 prevCap) ∗
       ptsToU64 (a.futPtr + 0xe8#64) .full prevBuf ∗
       ptsToU64 (a.futPtr + 0xf0#64) .full 1#64 ∗
       RustVecU8Own m.Block prevBuf .full encBs ∗
       ptsToUninit (prevBuf + 24#64) (24 * (prevCap - 1)) ∗
       m.Block prevBuf (24 * prevCap) ∗
       OptSessionStructureOwn m.Block (a.futPtr + 0xf8#64) .full (some bobSd)) ⊢
      SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [encBs] (some bobSd) := by
    unfold SessionRecordRawOwn RustVecVecU8Own; dsimp only [ptsToU64]
    refine pure_sepConj_intro_left hrec368 ?_
    refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ prevCap))
    refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ prevBuf))
    dsimp only [List.length_singleton, RustVecU8SliceOwn]
    rw [sepConj_emp]
    simp only [BitVec.add_assoc, BitVec.reduceAdd, hpcap_ne0, ↓reduceIte, sepConj_assoc]
    exact pure_sepConj_intro_left
      ⟨hprev24, hpcap_ge1, hpcap63, hp24_63, hpbuf_nz, hpbuf_al, hpbuf_bd⟩ Entails.rfl
  rw [show (a.futPtr + 0xe0#64) + 24#64 = a.futPtr + 0xf8#64 by bv_omega]
  refine reaches_apply_sub hpack_rec
    (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
  -- 6. Second try_decrypt_with_state at +0x1f6c -> +0x2d50
  refine Reaches.mono_pre
    (by dsimp only [Ws3bCommonProto, Ws3bErrVecStack, ptsToU64]; sep_frame; exact Entails.rfl) <|
    ws_stageb_try2_1f6c m a (rb0 := rb0) (r1f6c := r1f6c) (rem := rem) (pa3 := pa3) (sa3 := sa3)
      (errCap := errCap) (errBuf := errBuf) (nextPtr1 := nextPtr1) (rDev32 := rDev32)
      (lDev32 := lDev32) (tape1 := tape1) (oldSd := oldSd) (oldSd' := oldSd') (pt := pt)
      hven hctx htry_ok hsp0 hf_le hct_nz hct_al hrem_nz hrem_al hloc_nz hloc_al hr32 hl32
      hrem_td hsm_addrs (htry2_bnd tape1) (htry2_pred tape1) (htry2_ok tape1)
      (ws3b_budget4 hpaC hpa1 hpa2 hpa3) (ws3b_budget4 hsaC hsa1 hsa2 hsa3)
      hsp_3 hx21_3 hx19_3 (by rw [hx29_3]; bv_omega) hsimd_3
      fun nextPtr2 tape2 pa4 sa4 rD hpa4 hsa4 hspD h19D h21D h27D h29D hsimdD => ?_
  refine reaches_apply_sub (mdp_repack_pm_top hct_248 hpad7Pm) (by sep_frame; exact Entails.rfl) ?_
  sym_reclaim spF, 0x60
  sym_reclaim spF + 0xb8#64, 0x18
  sym_reclaim spF + 0x3e8#64, 0x538
  sym_reclaim spF + 0xa90#64, 0x1e0
  exact Reaches.mono_pre (by dsimp only [Ws3bErrVecStack, ptsToU64, spF]; sep_perm)
    (hk errCap errBuf nextPtr2 tape2 pa4 sa4 rD
      hcap_pos hcap48 hebuf_nz hebuf_al hebuf_bd
      (ws3b_budget hpaC hpa1 hpa2 hpa3 hpa4).2.2.2.2
      (ws3b_budget hsaC hsa1 hsa2 hsa3 hsa4).2.2.2.2
      hspD h19D h21D h27D h29D hsimdD)

end BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekey3b
