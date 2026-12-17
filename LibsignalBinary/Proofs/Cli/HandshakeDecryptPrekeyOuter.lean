/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import LibsignalBinary.Proofs.Cli.HrmSpecs
public import LibsignalBinary.Proofs.Cli.HandshakeBase
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Cli.HandshakeClone0
import LibsignalBinary.Proofs.Cli.RatchetClone0
import LibsignalBinary.Proofs.Cli.RatchetEncrypt1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt2
import LibsignalBinary.Proofs.Cli.RatchetEncrypt3
import ProofLib.ABI.FrameAuto

/-!
# Outer `libsignal_cli_handshake::decrypt_prekey` Wrapper (`Cli.HandshakeDecryptPrekeyOuter`)

Defines `messageDecryptPrekeyClosureSpec` (`messageDecryptPrekeyClosureAtom`, `+0x060`) and proves
`handshake_decrypt_prekey_of_closure_ok` (`564` B) in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048

public section

namespace LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyOuter

open Arm64
open Arm64.Process (ProcessOutcome)
open LibsignalBinary.Proofs.Runtime.Defs (openatCap)
open AtomSep (SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved AbiSpec AbiCallOk
  CodeAtomLoaded StackBelow stackBelow_free_uninit Reaches regsOwn emp ptsTo ptsToU8 ptsToU64 ptsToU128
  ptsToUninit fdCredit fsEntries emp_sepConj sepConj_emp sepConj_comm sepConj_assoc sepConj_mono_left
  sepConj_mono_right sepExists_intro sepExists_elim sepExists_mono sepExists_sepConj_right
  pure_sepConj_intro_left pure_sepConj_elim_left sepImp_intro sepImp_mp ptsTo_append ptsToUninit_add)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoGames.LibsignalSessionApi (PreKeySignalMessage)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open LibsignalBinary.Proofs.Protocol.DefsLayout (resultOkNeg2Word RustVecU8Own)
open LibsignalBinary.Generated.Cli (
  cst8Atom lanon_003f00a79e91920624d59726495b7b90_46Atom lanon_003f00a79e91920624d59726495b7b90_47Atom
  lanon_003f00a79e91920624d59726495b7b90_48Atom lanon_003f00a79e91920624d59726495b7b90_49Atom
  lanon_003f00a79e91920624d59726495b7b90_51Atom lanon_f338034f43cf1bed19add95adef97012_1Atom)
open LibsignalBinary.Proofs.Cli.Coins (CoinsState)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (handshakeDecryptPrekeySym CliHrmPlacement CliHrmLoadedCtx)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (CliAddressOwn PreKeySignalMessageOwn PollReadyVecResultOwn DirOwn CliHwStorageInv)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (
  sessionStoreVtAtom identityStoreVtAtom preKeyStoreVtAtom signedPreKeyStoreVtAtom kyberPreKeyStoreVtAtom)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliStoresSpqrOps)
open LibsignalBinary.Proofs.Cli.HrmSpecs (DirChanges CliHrmModelOps handshakeDecryptPrekeySpec)
open LibsignalBinary.Proofs.Cli.HandshakeBase (handshakeDecryptPrekeyAtom messageDecryptPrekeyClosureAtom
  hrm_ctx_decrypt_prekey reaches_contradict_false reaches_pure_4th ptsToU64_pair_eq)
open LibsignalBinary.Proofs.Cli.HandshakeClone0 (reaches_forget_ptsTo reaches_merge_uninit reloc_pair reloc_vecU8)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0 (tryDecryptStackNeed)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0 (
  handshakeDecPrekeyDom handshakeDecPrekeyEval handshakeDecPrekeyPhys handshakeDecPrekeySlots handshakeDecPrekeyStack)
open LibsignalBinary.Proofs.Cli.RatchetClone0 (SimdCsEq pure_eq_emp)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (
  split_ptsTo_word128 reaches_ptsTo_lt_pow64 RelocHead reloc_ptsTo_len relocHead_speAny)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt2 (reaches_forget_u64)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt3 (ptsToU128_pair_eq readSlice_zero_leBytes128_pair
  word128OfBytesLE_leBytes128_pair_0 word128OfBytesLE_leBytes128_pair_16 reaches_apply_sub)
attribute [local irreducible] CliHwStorageInv

attribute [local simp]
  readSlice_zero_leBytes128_pair word128OfBytesLE_leBytes128_pair_0 word128OfBytesLE_leBytes128_pair_16

/-! ## 1. Stack-Allocated `message_decrypt_prekey` Future Layout & `AbiSpec` -/

/-- Initial `0x7d8`-byte (`2008` B) state-`0` stack layout of `message_decrypt_prekey::{closure#0}`
prepared at `[sp .. sp + 0x7d8)` by `handshakeDecryptPrekeyAtom` (`+0x000..+0x054`). -/
@[expose] def MdpFutureInitOwn (pl : LinkPlacement)
    (futPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr csprngPtr : BitVec 64) : SepProp :=
  ptsToU64 futPtr .full ctPtr ∗ ptsToU64 (futPtr + 0x08#64) .full remotePtr ∗
  ptsToU64 (futPtr + 0x10#64) .full localPtr ∗ ptsToU64 (futPtr + 0x18#64) .full sessPtr ∗
  ptsToU64 (futPtr + 0x20#64) .full (pl.atomAddr sessionStoreVtAtom.id) ∗
  ptsToU64 (futPtr + 0x28#64) .full idPtr ∗
  ptsToU64 (futPtr + 0x30#64) .full (pl.atomAddr identityStoreVtAtom.id) ∗
  ptsToU64 (futPtr + 0x38#64) .full opkPtr ∗
  ptsToU64 (futPtr + 0x40#64) .full (pl.atomAddr preKeyStoreVtAtom.id) ∗
  ptsToU64 (futPtr + 0x48#64) .full spkPtr ∗
  ptsToU64 (futPtr + 0x50#64) .full (pl.atomAddr signedPreKeyStoreVtAtom.id) ∗
  ptsToU64 (futPtr + 0x58#64) .full kpkPtr ∗
  ptsToU64 (futPtr + 0x60#64) .full (pl.atomAddr kyberPreKeyStoreVtAtom.id) ∗
  ptsToU64 (futPtr + 0x68#64) .full csprngPtr ∗ ptsToUninit (futPtr + 0x70#64) 0x250 ∗
  ptsToU8 (futPtr + 0x2c0#64) .full 0#8 ∗ ptsToUninit (futPtr + 0x2c1#64) 0x517

/-- `24`-byte stack `Context` / `RawWaker` block `[wakerVt, wakerVt, 0]` at `cxPtr`. -/
@[expose] def MdpWakerCtxOwn (cxPtr wakerVt : BitVec 64) : SepProp :=
  ptsToU64 cxPtr .full wakerVt ∗ ptsToU64 (cxPtr + 8#64) .full wakerVt ∗ ptsToU64 (cxPtr + 16#64) .full 0#64

/-- Stack budget for `messageDecryptPrekeyClosureAtom` (`handshakeDecPrekeyStack` minus `2144` B). -/
@[expose] def messageDecryptPrekeyClosureStack {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) : Nat :=
  14240 + tryDecryptStackNeed m pops + pops.callStack + sops.pollStack + m.mallocStackNeed + m.freeStackNeed + m.reallocStackNeed

/-- Spatial store/message/heap bundle shared by `messageDecryptPrekeyClosureSpec.pre` and `.post`. -/
@[expose] def MdpEnvOwn {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} (m : MallocngIface onExit pl)
    (ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr nextPtr : BitVec 64)
    (dqCt dqR dqL dqSpk dqFs dqTape : Dfrac) (entries : FsPath → Option FsEntry)
    (pm : PreKeySignalMessage) (innerAddrs : Option (List (BitVec 8)))
    (rName : List (BitVec 8)) (rDev : BitVec 8) (lName : List (BitVec 8)) (lDev : BitVec 8)
    (c1 c2 chSpk c4 c5 c6 c7 : DirChanges) (tape : List (BitVec 8)) (pa sa : Nat) : SepProp :=
  PreKeySignalMessageOwn m.Block ctPtr dqCt pm innerAddrs ∗
  CliAddressOwn m.Block remotePtr dqR rName rDev ∗ CliAddressOwn m.Block localPtr dqL lName lDev ∗
  DirOwn m.Block idPtr 1#64 0 .full c1 ∗
  DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full c2 ∗
  DirOwn m.Block spkPtr (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id) 15 dqSpk chSpk ∗
  DirOwn m.Block kpkPtr (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 .full c4 ∗
  DirOwn m.Block (kpkPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 .full c5 ∗
  DirOwn m.Block opkPtr (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id) 17 .full c6 ∗
  DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full c7 ∗
  CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗ openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa sa

/-- Post-poll spatial bundle shared by the `.err` and `.ok` arms of `messageDecryptPrekeyClosureSpec`. -/
@[expose] def MdpClosureReadyPost {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (pollSretPtr futPtr cxPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr
      spkPtr kpkPtr wakerVt nextPtr' : BitVec 64)
    (dqCt dqR dqL dqSpk dqFs dqTape : Dfrac) (entries : FsPath → Option FsEntry)
    (pm : PreKeySignalMessage) (innerAddrs optPt : Option (List (BitVec 8)))
    (rName : List (BitVec 8)) (rDev : BitVec 8) (lName : List (BitVec 8)) (lDev : BitVec 8)
    (c1 c2 chSpk c4 c5 c6 c7 : DirChanges) (tape' : List (BitVec 8)) (pa sa : Nat) : SepProp :=
  PollReadyVecResultOwn m.Block pollSretPtr optPt ∗
  ptsToUninit futPtr 0x2c0 ∗ ptsToU8 (futPtr + 0x2c0#64) .full 1#8 ∗
  ptsToUninit (futPtr + 0x2c1#64) 0x517 ∗ MdpWakerCtxOwn cxPtr wakerVt ∗
  MdpEnvOwn m ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr nextPtr'
    dqCt dqR dqL dqSpk dqFs dqTape entries pm innerAddrs rName rDev lName lDev c1 c2 chSpk c4 c5 c6 c7 tape' pa sa

/-- `AbiSpec` for `messageDecryptPrekeyClosureAtom` (`x0 = pollSretPtr`, `x1 = futPtr`, `x2 = cxPtr`),
polling `message_decrypt_prekey<Coins>` once from initial state `0` to `Poll::Ready` (`1#8` at `+0x2c0`). -/
@[expose] def messageDecryptPrekeyClosureSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) (abortEnv : SepProp)
    (pollSretPtr futPtr cxPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr
      csprngPtr wakerVt nextPtr : BitVec 64)
    (dqCt dqR dqL dqSpk dqFs dqTape : Dfrac) (entries : FsPath → Option FsEntry)
    (pm : PreKeySignalMessage) (innerAddrs : Option (List (BitVec 8)))
    (rName : List (BitVec 8)) (rDev : BitVec 8) (lName : List (BitVec 8)) (lDev : BitVec 8)
    (chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess : DirChanges)
    (tape : List (BitVec 8)) (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := messageDecryptPrekeyClosureStack m pops sops
  pre := fun rb =>
    let res := handshakeDecPrekeyEval F K pops sops entries pm rName rDev lName lDev
      chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape
    ⌜rb.x0 = pollSretPtr ∧ rb.x1 = futPtr ∧ rb.x2 = cxPtr ∧
      pollSretPtr ≠ 0#64 ∧ pollSretPtr.toNat % 8 = 0 ∧ pollSretPtr.toNat + 48 ≤ 2 ^ 64 ∧
      futPtr ≠ 0#64 ∧ futPtr.toNat % 16 = 0 ∧ futPtr.toNat + 0x7d8 ≤ 2 ^ 64 ∧
      cxPtr ≠ 0#64 ∧ cxPtr.toNat % 8 = 0 ∧ cxPtr.toNat + 24 ≤ 2 ^ 64 ∧
      ctPtr ≠ 0#64 ∧ ctPtr.toNat % 8 = 0 ∧ ctPtr.toNat + 248 ≤ 2 ^ 64 ∧
      remotePtr ≠ 0#64 ∧ remotePtr.toNat % 8 = 0 ∧ localPtr ≠ 0#64 ∧ localPtr.toNat % 8 = 0 ∧
      sessPtr ≠ 0#64 ∧ sessPtr.toNat % 8 = 0 ∧ idPtr ≠ 0#64 ∧ idPtr.toNat % 8 = 0 ∧ idPtr.toNat + 80 ≤ 2 ^ 64 ∧
      opkPtr ≠ 0#64 ∧ opkPtr.toNat % 8 = 0 ∧ spkPtr ≠ 0#64 ∧ spkPtr.toNat % 8 = 0 ∧
      kpkPtr ≠ 0#64 ∧ kpkPtr.toNat % 8 = 0 ∧ kpkPtr.toNat + 80 ≤ 2 ^ 64 ∧
      csprngPtr ≠ 0#64 ∧ wakerVt = pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_1Atom.id ∧
      innerAddrs = pm.message.addresses ∧ (res.isPanic = true → dqFs = .full) ∧
      handshakeDecPrekeyDom F K pops sops entries pm rName rDev lName lDev
        chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape ∧
      handshakeDecPrekeyPhys pops sops pm.serialized.length ≤ physAvail ∧
      handshakeDecPrekeySlots pops sops pm.serialized.length ≤ slotsAvail⌝ ∗
    ptsToUninit pollSretPtr 48 ∗
    MdpFutureInitOwn pl futPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr csprngPtr ∗
    MdpWakerCtxOwn cxPtr wakerVt ∗
    MdpEnvOwn m ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr nextPtr
      dqCt dqR dqL dqSpk dqFs dqTape entries pm innerAddrs rName rDev lName lDev
      chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape physAvail slotsAvail ∗
    (if res.isPanic then abortEnv else emp)
  post := fun _ _ =>
    match handshakeDecPrekeyEval F K pops sops entries pm rName rDev lName lDev
        chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape with
    | .panic => ⌜False⌝
    | .err =>
      ∃ₛ (pa sa : Nat) (c1 c2 c4 c5 c6 c7 : DirChanges) (np' : BitVec 64) (tp' : List (BitVec 8)),
        ⌜physAvail - handshakeDecPrekeyPhys pops sops pm.serialized.length ≤ pa ∧
          slotsAvail - handshakeDecPrekeySlots pops sops pm.serialized.length ≤ sa⌝ ∗
        MdpClosureReadyPost m pollSretPtr futPtr cxPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr
          spkPtr kpkPtr wakerVt np' dqCt dqR dqL dqSpk dqFs dqTape entries pm innerAddrs none
          rName rDev lName lDev c1 c2 chSpk c4 c5 c6 c7 tp' pa sa
    | .ok (pt, c1, c2, c4, c5, c6, c7) =>
      ∃ₛ (pa sa : Nat) (np' : BitVec 64) (tp' : List (BitVec 8)),
        ⌜physAvail - handshakeDecPrekeyPhys pops sops pm.serialized.length ≤ pa ∧
          slotsAvail - handshakeDecPrekeySlots pops sops pm.serialized.length ≤ sa⌝ ∗
        MdpClosureReadyPost m pollSretPtr futPtr cxPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr
          spkPtr kpkPtr wakerVt np' dqCt dqR dqL dqSpk dqFs dqTape entries pm innerAddrs (some pt)
          rName rDev lName lDev c1 c2 chSpk c4 c5 c6 c7 tp' pa sa

#derive_abi_frames messageDecryptPrekeyClosureSpec

/-! ## 2. Relocation, Byte-Slice, & Stack-Frame Helpers -/

private theorem regs_eq_of_fields (r r' : MachineRegs) (h0 : r.x0 = r'.x0 := by rfl)
    (h1 : r.x1 = r'.x1 := by rfl) (h2 : r.x2 = r'.x2 := by rfl) (h3 : r.x3 = r'.x3 := by rfl)
    (h4 : r.x4 = r'.x4 := by rfl) (h5 : r.x5 = r'.x5 := by rfl) (h6 : r.x6 = r'.x6 := by rfl)
    (h7 : r.x7 = r'.x7 := by rfl) (h8 : r.x8 = r'.x8 := by rfl) (h9 : r.x9 = r'.x9 := by rfl)
    (h10 : r.x10 = r'.x10 := by rfl) (h11 : r.x11 = r'.x11 := by rfl) (h12 : r.x12 = r'.x12 := by rfl)
    (h13 : r.x13 = r'.x13 := by rfl) (h14 : r.x14 = r'.x14 := by rfl) (h15 : r.x15 = r'.x15 := by rfl)
    (h16 : r.x16 = r'.x16 := by rfl) (h17 : r.x17 = r'.x17 := by rfl) (h18 : r.x18 = r'.x18 := by rfl)
    (h19 : r.x19 = r'.x19 := by rfl) (h20 : r.x20 = r'.x20 := by rfl) (h21 : r.x21 = r'.x21 := by rfl)
    (h22 : r.x22 = r'.x22 := by rfl) (h23 : r.x23 = r'.x23 := by rfl) (h24 : r.x24 = r'.x24 := by rfl)
    (h25 : r.x25 = r'.x25 := by rfl) (h26 : r.x26 = r'.x26 := by rfl) (h27 : r.x27 = r'.x27 := by rfl)
    (h28 : r.x28 = r'.x28 := by rfl) (h29 : r.x29 = r'.x29 := by rfl) (h30 : r.x30 = r'.x30 := by rfl)
    (hsp : r.sp = r'.sp := by rfl) (hp : r.pstate = r'.pstate := by rfl) (hf : r.fpsr = r'.fpsr := by rfl)
    (hs : r.simd = r'.simd := by rfl) : regsOwn r = regsOwn r' := by
  cases r; cases r'; dsimp only at *; subst_vars; rfl

private theorem reaches_pksm_bound_248 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {block : BitVec 64 → Nat → SepProp} {ctPtr : BitVec 64} {dq : Dfrac}
    {pm : PreKeySignalMessage} {ia : Option (List (BitVec 8))} {P R : SepProp} {post : BitVec 64 → SepProp}
    (hperm : P ⊢ PreKeySignalMessageOwn block ctPtr dq pm ia ∗ R)
    (hk : ctPtr.toNat + 248 ≤ 2 ^ 64 → Reaches onExit pc (PreKeySignalMessageOwn block ctPtr dq pm ia ∗ R) post) :
    Reaches onExit pc P post := by
  have hextract : PreKeySignalMessageOwn block ctPtr dq pm ia ⊢
      ⌜ctPtr.toNat + 248 ≤ 2 ^ 64⌝ ∗ PreKeySignalMessageOwn block ctPtr dq pm ia := by
    unfold PreKeySignalMessageOwn; refine sepExists_elim fun pad7 => pure_sepConj_elim_left fun hp => ?_
    refine pure_sepConj_intro_left hp.1 (Entails.trans ?_ (sepExists_intro _ pad7))
    exact pure_sepConj_intro_left hp Entails.rfl
  refine Reaches.mono_pre (Entails.trans hperm (sepConj_mono_left R hextract)) ?_; rw [sepConj_assoc]; exact Reaches.pure_left hk

private theorem relocHead_pollReadyVecResult (block : BitVec 64 → Nat → SepProp) (optPt : Option (List (BitVec 8))) :
    RelocHead (fun p => PollReadyVecResultOwn block p optPt) 40 (fun w => w ≠ (-3#64 : BitVec 64)) := by
  intro src dst hdst; cases optPt with
  | none =>
    refine Entails.trans (relocHead_speAny block src dst hdst) (sepExists_mono fun _ => sepExists_mono fun _ => ?_)
    exact pure_sepConj_elim_left fun ⟨hw, hl⟩ => pure_sepConj_intro_left ⟨hw.2, hl⟩ Entails.rfl
  | some pt =>
    unfold PollReadyVecResultOwn
    refine sepExists_elim fun tail16 => pure_sepConj_elim_left fun ⟨_, ht16⟩ => ?_
    have hdst40 : (dst + 8#64).toNat + (24 + 16) ≤ 2 ^ 64 := by
      rw [BitVec.toNat_add, show (8#64 : BitVec 64).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
    have hrel40 := reloc_pair (reloc_vecU8 block .full pt)
      (reloc_ptsTo_len .full tail16 16 ht16) (src + 8#64) (dst + 8#64) hdst40
    dsimp only at hrel40 ⊢
    rw [show BitVec.ofNat 64 24 = 24#64 from rfl, show (src + 8#64) + 24#64 = src + 32#64 by bv_omega,
        show (dst + 8#64) + 24#64 = dst + 32#64 by bv_omega] at hrel40
    refine Entails.trans (sepConj_mono_right _ hrel40) ?_
    rw [sepExists_sepConj_right]; refine Entails.trans ?_ (sepExists_intro _ resultOkNeg2Word)
    refine sepExists_mono fun bs40 => ?_
    let W := ptsTo (dst + 8#64) .full bs40 -∗
      (RustVecU8Own block (dst + 8#64) .full pt ∗ ptsTo (dst + 32#64) .full tail16)
    have hp : (ptsToU64 src .full resultOkNeg2Word ∗ (⌜bs40.length = 24 + 16⌝ ∗ ptsTo (src + 8#64) .full bs40 ∗ W)) =
        (⌜bs40.length = 40⌝ ∗ ptsToU64 src .full resultOkNeg2Word ∗ ptsTo (src + 8#64) .full bs40 ∗ W) := by
      simp only [Nat.reduceAdd]; sep_perm
    rw [hp]; refine pure_sepConj_elim_left fun hl40 => pure_sepConj_intro_left ⟨by decide, hl40⟩ ?_
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_))
    have hp2 : (W ∗ (ptsToU64 dst .full resultOkNeg2Word ∗ ptsTo (dst + 8#64) .full bs40)) =
        (ptsToU64 dst .full resultOkNeg2Word ∗ (W ∗ ptsTo (dst + 8#64) .full bs40)) := by sep_perm
    rw [hp2]; refine Entails.trans (sepConj_mono_right _ (sepImp_mp _ _)) ?_
    refine Entails.trans ?_ (sepExists_intro _ tail16)
    rw [pure_eq_emp ⟨hdst, ht16⟩, emp_sepConj]; sep_perm

private theorem ptsTo_u64_tail40_eq_u128x3 (p w0 : BitVec 64) {bs40 : List (BitVec 8)}
    (hl40 : bs40.length = 40) :
    (ptsToU64 p .full w0 ∗ ptsTo (p + 8#64) .full bs40) =
      (ptsToU128 p .full (word128OfBytesLE (leBytes64 w0 ++ bs40) 0) ∗
        ptsToU128 (p + 16#64) .full (word128OfBytesLE ((leBytes64 w0 ++ bs40).drop 16) 0) ∗
        ptsToU128 (p + 32#64) .full (word128OfBytesLE ((leBytes64 w0 ++ bs40).drop 32) 0)) := by
  have hl48 : (leBytes64 w0 ++ bs40).length = 48 := by simp [hl40]
  have happ := (ptsTo_append (addr := p) (dq := .full) (bs1 := leBytes64 w0) (bs2 := bs40) (by simp [hl40])).symm
  dsimp only [ptsToU64]
  rw [show (leBytes64 w0).length = 8 from rfl, show p + BitVec.ofNat 64 8 = p + 8#64 from rfl] at happ
  rw [happ, split_ptsTo_word128 p (n := 32) hl48, split_ptsTo_word128 (p + 16#64) (n := 16) (by simp [hl48]),
      split_ptsTo_word128 ((p + 16#64) + 16#64) (n := 0) (by simp [hl48]),
      show List.drop 16 (List.drop 16 (List.drop 16 (leBytes64 w0 ++ bs40))) = [] by simp [hl48],
      AtomSep.ptsTo_nil, sepConj_emp]
  simp only [List.drop_drop, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]

/-- Saved callee-saved registers (`x29, x30, x28, x21, x20, x19`, `48` B) at `fpBase = rb0.sp - 48`. -/
@[expose] def DecryptOuterSavedRegs (fpBase : BitVec 64) (rb0 : MachineRegs) : SepProp :=
  ptsTo fpBase .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
  ptsTo (fpBase + 16#64) .full (leBytes64 rb0.x28 ++ leBytes64 rb0.x21) ∗
  ptsTo (fpBase + 32#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19)

@[local simp] private theorem readSlice_zero_leBytes64_pair (a b : BitVec 64) :
    AtomSep.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16 = leBytes64 a ++ leBytes64 b := rfl
@[local simp] private theorem word64OfBytesLE_leBytes64_pair_0 (a b : BitVec 64) :
    word64OfBytesLE (leBytes64 a ++ leBytes64 b) 0 = a := by simp
@[local simp] private theorem word64OfBytesLE_leBytes64_pair_8 (a b : BitVec 64) :
    word64OfBytesLE (leBytes64 a ++ leBytes64 b) 8 = b := by simp

private theorem reaches_free_decryptOuterFrame {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp}
    (rb0 : MachineRegs) (rem : Nat) (wakerVt : BitVec 64) (q0 q1 q2 : BitVec 128) (hf_le : 2144 ≤ rb0.sp.toNat)
    (hperm : P ⊢ (StackBelow (rb0.sp - 2144#64) rem ∗ ptsToUninit (rb0.sp - 2144#64) 0x2c0 ∗
      ptsTo ((rb0.sp - 2144#64) + 0x2c0#64) .full [1#8] ∗ ptsToUninit ((rb0.sp - 2144#64) + 0x2c1#64) 0x517 ∗
      ptsToU64 ((rb0.sp - 2144#64) + 0x7d8#64) .full wakerVt ∗ ptsToU64 ((rb0.sp - 2144#64) + 0x7e0#64) .full wakerVt ∗
      ptsToU64 ((rb0.sp - 2144#64) + 0x7e8#64) .full 0#64 ∗ ptsToUninit ((rb0.sp - 2144#64) + 0x7f0#64) 8 ∗
      ptsTo ((rb0.sp - 2144#64) + 0x7f8#64) .full (leBytes128 q0) ∗
      ptsTo ((rb0.sp - 2144#64) + 0x808#64) .full (leBytes128 q1) ∗
      ptsTo ((rb0.sp - 2144#64) + 0x818#64) .full (leBytes128 q2) ∗ ptsToUninit ((rb0.sp - 2144#64) + 0x828#64) 8 ∗
      ptsTo ((rb0.sp - 2144#64) + 0x830#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
      ptsTo ((rb0.sp - 2144#64) + 0x840#64) .full (leBytes64 rb0.x28 ++ leBytes64 rb0.x21) ∗
      ptsTo ((rb0.sp - 2144#64) + 0x850#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19)) ∗ R)
    (hk : Reaches onExit pc (StackBelow rb0.sp (rem + 2144) ∗ R) post) : Reaches onExit pc P post := by
  let spF := rb0.sp - 2144#64
  refine Reaches.mono_pre hperm ?_; simp only [sepConj_assoc]
  refine reaches_forget_ptsTo (bs := [1#8]) (spF + 0x2c0#64) 1 (by sep_frame; exact Entails.rfl) rfl ?_; refine
    reaches_forget_u64 (spF + 0x7d8#64) wakerVt (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x7e0#64) wakerVt (by sep_frame; exact Entails.rfl) ?_; refine
    reaches_forget_u64 (spF + 0x7e8#64) 0#64 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo (bs := leBytes128 q0) (spF + 0x7f8#64) 16 (by sep_frame; exact Entails.rfl) rfl ?_; refine
    reaches_forget_ptsTo (bs := leBytes128 q1) (spF + 0x808#64) 16 (by sep_frame; exact Entails.rfl) rfl ?_
  refine reaches_forget_ptsTo (bs := leBytes128 q2) (spF + 0x818#64) 16 (by sep_frame; exact Entails.rfl) rfl ?_
  refine reaches_forget_ptsTo (bs := leBytes64 rb0.x29 ++ leBytes64 rb0.x30) (spF + 0x830#64) 16
    (by sep_frame; exact Entails.rfl) rfl ?_
  refine reaches_forget_ptsTo (bs := leBytes64 rb0.x28 ++ leBytes64 rb0.x21) (spF + 0x840#64) 16
    (by sep_frame; exact Entails.rfl) rfl ?_
  refine reaches_forget_ptsTo (bs := leBytes64 rb0.x20 ++ leBytes64 rb0.x19) (spF + 0x850#64) 16
    (by sep_frame; exact Entails.rfl) rfl ?_
  refine reaches_merge_uninit spF 0x2c0 1 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine
    reaches_merge_uninit spF 0x2c1 0x517 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x7d8 8 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine
    reaches_merge_uninit spF 0x7e0 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x7e8 8 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine
    reaches_merge_uninit spF 0x7f0 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x7f8 16 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine
    reaches_merge_uninit spF 0x808 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x818 16 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine
    reaches_merge_uninit spF 0x828 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x830 16 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine
    reaches_merge_uninit spF 0x840 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x850 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
  have hfree := stackBelow_free_uninit (sp := rb0.sp) (rem := rem) (frame := 2144) hf_le
  exact Reaches.mono_pre (Entails.trans (by sep_perm : _ ⊢ (StackBelow spF rem ∗ ptsToUninit spF 2144) ∗ R)
    (sepConj_mono_left R (Entails.of_eq hfree))) hk

/-! ## 3. Shared `+0x064..+0x1e0` Epilogue & Outer Wrapper Proof -/

private theorem decrypt_prekey_epilogue_64 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    {rb0 rb : MachineRegs} {rem : Nat} {sretPtr wakerVt : BitVec 64} {optPt : Option (List (BitVec 8))}
    {Frame Out : SepProp} (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hsp0 : rb0.sp.toNat % 16 = 0)
    (hf_le : 2144 ≤ rb0.sp.toNat) (hsret_al : sretPtr.toNat % 8 = 0) (hsret_48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hsp : rb.sp = rb0.sp - 2144#64) (hx19 : rb.x19 = sretPtr) (hx29 : rb.x29 = (rb0.sp - 2144#64) + 0x830#64)
    (hcs_mid : rb.x22 = rb0.x22 ∧ rb.x23 = rb0.x23 ∧ rb.x24 = rb0.x24 ∧
      rb.x25 = rb0.x25 ∧ rb.x26 = rb0.x26 ∧ rb.x27 = rb0.x27)
    (hsimd : SimdCsEq rb0 rb) (hwand : PollReadyVecResultOwn m.Block sretPtr optPt ∗ Frame ⊢ Out) :
    Reaches onExit (pl.atomAddr handshakeDecryptPrekeyAtom.id + 0x064#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 2144#64) rem ∗ ptsToUninit sretPtr 48 ∗
        PollReadyVecResultOwn m.Block ((rb0.sp - 2144#64) + 0x7f8#64) optPt ∗
        ptsToUninit (rb0.sp - 2144#64) 0x2c0 ∗ ptsToU8 ((rb0.sp - 2144#64) + 0x2c0#64) .full 1#8 ∗
        ptsToUninit ((rb0.sp - 2144#64) + 0x2c1#64) 0x517 ∗ MdpWakerCtxOwn ((rb0.sp - 2144#64) + 0x7d8#64) wakerVt ∗
        ptsToUninit ((rb0.sp - 2144#64) + 0x7f0#64) 8 ∗ ptsToUninit ((rb0.sp - 2144#64) + 0x828#64) 8 ∗
        DecryptOuterSavedRegs ((rb0.sp - 2144#64) + 0x830#64) rb0 ∗ Frame)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 2144) ∗ Out) := by
  have hcode : ctx ⊢ CodeAtomLoaded handshakeDecryptPrekeyAtom pl := hrm_ctx_decrypt_prekey hctx
  have _ := hsret_al; have hspF_al : (rb0.sp - 2144#64).toNat % 16 = 0 := by bv_omega
  refine reaches_apply_sub (relocHead_pollReadyVecResult m.Block optPt ((rb0.sp - 2144#64) + 0x7f8#64) sretPtr hsret_48)
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨w0, bs40, hw0_ne, hl40⟩
  rw [show ((rb0.sp - 2144#64) + 0x7f8#64) + 8#64 = (rb0.sp - 2144#64) + 0x800#64 by bv_omega]
  have hr : rb = { rb with sp := rb0.sp - 2144#64, x19 := sretPtr, x29 := (rb0.sp - 2144#64) + 0x830#64 } := by
    cases rb; dsimp only at hsp hx19 hx29 ⊢; rw [hsp, hx19, hx29]
  rw [hr]; sym_steps to 0x6c; sym_branch hpend; swap
  · exact False.elim ((by intro heq; apply hw0_ne; bv_omega : w0 + 3#64 ≠ 0#64) (by simpa using hpend))
  have hpack_src : (ptsToU64 ((rb0.sp - 2144#64) + 0x7f8#64) .full w0 ∗
        ptsTo ((rb0.sp - 2144#64) + 0x800#64) .full bs40) =
      (ptsToU128 ((rb0.sp - 2144#64) + 0x7f8#64) .full (word128OfBytesLE (leBytes64 w0 ++ bs40) 0) ∗
        ptsToU128 ((rb0.sp - 2144#64) + 0x808#64) .full (word128OfBytesLE ((leBytes64 w0 ++ bs40).drop 16) 0) ∗
        ptsToU128 ((rb0.sp - 2144#64) + 0x818#64) .full (word128OfBytesLE ((leBytes64 w0 ++ bs40).drop 32) 0)) := by
    simpa [BitVec.add_assoc, BitVec.reduceAdd] using ptsTo_u64_tail40_eq_u128x3 ((rb0.sp - 2144#64) + 0x7f8#64) w0 hl40
  sep_rw [Entails.of_eq hpack_src]
  sep_rw [Entails.of_eq (ptsToUninit_add (addr := sretPtr) (m := 32) (n := 16) (by decide))]
  sym_steps to 0xb0; repeat rw [← ptsToU128_pair_eq]
  dsimp only [MdpWakerCtxOwn, DecryptOuterSavedRegs]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sym_steps to 0x1e0
  refine reaches_free_decryptOuterFrame rb0 rem wakerVt
    (word128OfBytesLE (leBytes64 w0 ++ bs40) 0) (word128OfBytesLE ((leBytes64 w0 ++ bs40).drop 16) 0)
    (word128OfBytesLE ((leBytes64 w0 ++ bs40).drop 32) 0) hf_le
    (by dsimp only [ptsToU8, ptsToU128]; sep_frame; exact Entails.rfl) ?_
  sep_rw [Entails.of_eq (ptsTo_u64_tail40_eq_u128x3 sretPtr w0 hl40).symm]
  have hout : (((ptsToU64 sretPtr .full w0 ∗ ptsTo (sretPtr + 8#64) .full bs40) ∗
      ((ptsToU64 sretPtr .full w0 ∗ ptsTo (sretPtr + 8#64) .full bs40) -∗
        PollReadyVecResultOwn m.Block sretPtr optPt)) ∗ Frame) ⊢ Out :=
    Entails.trans (sepConj_mono_left Frame (Entails.trans (Entails.of_eq (sepConj_comm _ _)) (sepImp_mp _ _))) hwand
  refine reaches_apply_sub hout (by sep_frame; exact Entails.rfl) ?_
  sym_steps 1; sym_bind_regs rbFin
  rcases hcs_mid with ⟨e22, e23, e24, e25, e26, e27⟩
  rcases hsimd with ⟨ed8, ed9, ed10, ed11, ed12, ed13, ed14, ed15⟩
  have hcs : CalleeSavedPreserved rb0 rbFin :=
    { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := e22, x23_eq := e23, x24_eq := e24,
      x25_eq := e25, x26_eq := e26, x27_eq := e27, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
      d8_eq := ed8, d9_eq := ed9, d10_eq := ed10, d11_eq := ed11,
      d12_eq := ed12, d13_eq := ed13, d14_eq := ed14, d15_eq := ed15 }
  refine Reaches.mono_post (fun _ => sepConj_mono_right _ ?_) (Reaches.refl onExit rb0.x30 _)
  refine Entails.trans (by sep_frame : _ ⊢ regsOwn rbFin ∗ StackBelow rb0.sp (rem + 2144) ∗ Out) ?_
  exact Entails.trans (pure_sepConj_intro_left hcs Entails.rfl)
    (sepExists_intro (fun r => ⌜CalleeSavedPreserved rb0 r⌝ ∗ regsOwn r ∗ StackBelow rb0.sp (rem + 2144) ∗ Out) rbFin)

private theorem fold_mdpFutureInit_stk (pl : LinkPlacement) (rb0 : MachineRegs)
    (spF ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr wakerVt : BitVec 64) :
    (ptsTo spF .full (leBytes64 ctPtr ++ leBytes64 remotePtr) ∗
      ptsTo (spF + 16#64) .full (leBytes64 localPtr ++ leBytes64 sessPtr) ∗
      ptsTo (spF + 32#64) .full (leBytes64 (pl.atomAddr sessionStoreVtAtom.id) ++ leBytes64 idPtr) ∗
      ptsTo (spF + 48#64) .full (leBytes64 (pl.atomAddr identityStoreVtAtom.id) ++ leBytes64 opkPtr) ∗
      ptsTo (spF + 64#64) .full (leBytes128 (spkPtr ++ pl.atomAddr preKeyStoreVtAtom.id) ++
        leBytes128 (word128OfBytesLE (leBytes64 (pl.atomAddr preKeyStoreVtAtom.id) ++
          (leBytes64 spkPtr ++ (leBytes64 (pl.atomAddr signedPreKeyStoreVtAtom.id) ++ leBytes64 kpkPtr))) 16)) ∗
      ptsTo (spF + 96#64) .full (leBytes64 (pl.atomAddr kyberPreKeyStoreVtAtom.id) ++ leBytes64 (spF + 0x82f#64)) ∗
      ptsToUninit (spF + 0x70#64) 0x250 ∗ ptsTo (spF + 0x2c0#64) .full [BitVec.truncate 8 0#64] ∗
      ptsToUninit (spF + 0x2c1#64) 0x517 ∗ ptsTo (spF + 0x7d8#64) .full (leBytes64 wakerVt ++ leBytes64 wakerVt) ∗
      ptsTo (spF + 0x7e8#64) .full (leBytes64 0#64) ∗ ptsTo (spF + 0x830#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
      ptsTo (spF + 0x840#64) .full (leBytes64 rb0.x28 ++ leBytes64 rb0.x21) ∗
      ptsTo (spF + 0x850#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19)) ⊢
    (MdpFutureInitOwn pl spF ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr (spF + 0x82f#64) ∗
      MdpWakerCtxOwn (spF + 0x7d8#64) wakerVt ∗ DecryptOuterSavedRegs (spF + 0x830#64) rb0) := by
  have hq0 (a b : BitVec 64) : leBytes128 (b ++ a) = leBytes64 a ++ leBytes64 b := by
    rw [← (by simp : word128OfBytesLE (leBytes64 a ++ leBytes64 b) 0 = b ++ a),
      AtomSep.Pure.leBytes128_word128OfBytesLE (by simp), List.drop_zero, List.take_of_length_le (by simp)]
  have hq1 (a b c d : BitVec 64) :
      leBytes128 (word128OfBytesLE (leBytes64 a ++ (leBytes64 b ++ (leBytes64 c ++ leBytes64 d))) 16) =
        leBytes64 c ++ leBytes64 d := by
    rw [← List.append_assoc, ← hq0 a b, ← hq0 c d, word128OfBytesLE_leBytes128_pair_16, hq0]
  rw [← ptsToU128_pair_eq]; dsimp only [MdpFutureInitOwn, MdpWakerCtxOwn, DecryptOuterSavedRegs, ptsToU128, ptsToU8]
  rw [hq0, hq1, show BitVec.truncate 8 0#64 = 0#8 from rfl]
  simp only [← ptsToU64_pair_eq, BitVec.add_assoc, BitVec.reduceAdd]; dsimp only [ptsToU64]; sep_perm

set_option maxHeartbeats 400000 in
/-- Verifies `libsignal_cli_handshake::decrypt_prekey` (`564` B, `handshakeDecryptPrekeyAtom`)
against `HrmSpecs.handshakeDecryptPrekeySpec` given `hclosure` for `messageDecryptPrekeyClosureAtom`. -/
theorem handshake_decrypt_prekey_of_closure_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) (hops : CliHrmModelOps) (abortEnv : SepProp)
    (sretPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr nextPtr : BitVec 64)
    (dqCt dqR dqL dqSpk dqFs dqTape dqSp : Dfrac) (entries : FsPath → Option FsEntry)
    (pm : PreKeySignalMessage) (innerAddrs : Option (List (BitVec 8)))
    (rName : List (BitVec 8)) (rDev : BitVec 8) (lName : List (BitVec 8)) (lDev : BitVec 8)
    (chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess : DirChanges)
    (tape : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl)
    (hclosure : ∀ (pollSretPtr futPtr cxPtr csprngPtr : BitVec 64),
      AbiCallOk onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id) ctx
        (messageDecryptPrekeyClosureSpec m F K pops sops abortEnv
          pollSretPtr futPtr cxPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr
          csprngPtr (pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_1Atom.id) nextPtr
          dqCt dqR dqL dqSpk dqFs dqTape entries pm innerAddrs rName rDev lName lDev
          chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape physAvail slotsAvail))
    (hdom : hops.decPrekeyDom = handshakeDecPrekeyDom F K pops sops := by rfl)
    (heval : hops.decPrekeyEval = handshakeDecPrekeyEval F K pops sops := by rfl)
    (hphys : handshakeDecPrekeyPhys pops sops pm.serialized.length ≤ hops.hrmPhys pm.serialized.length := by omega)
    (hslots : handshakeDecPrekeySlots pops sops pm.serialized.length ≤ hops.hrmSlots pm.serialized.length := by omega)
    (hstack : handshakeDecPrekeyStack m pops sops ≤ hops.hrmStack := by omega) :
    AbiCallOk onExit (pl.symAddr handshakeDecryptPrekeySym) ctx
      (handshakeDecryptPrekeySpec m hops abortEnv
        sretPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr nextPtr
        dqCt dqR dqL dqSpk dqFs dqTape dqSp entries pm innerAddrs rName rDev lName lDev
        chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape physAvail slotsAvail) := by
  rw [hpl.sym_decrypt_prekey]
  have hcode : ctx ⊢ CodeAtomLoaded handshakeDecryptPrekeyAtom pl := hrm_ctx_decrypt_prekey hctx
  have hv_60 := hpl.no_veneers handshakeDecryptPrekeyAtom.id 0x60; have _ := hcode; have _ := hv_60
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  dsimp only [handshakeDecryptPrekeySpec]; rw [hdom, heval]
  refine reaches_pure_4th fun ⟨hx8, hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7,
    hsret_ne, hsret_al, hsret_48, hct_ne, hct_al, hrem_ne, hrem_al, hloc_ne, hloc_al,
    hsess_ne, hsess_al, hid_ne, hid_al, hid_80, hopk_ne, hopk_al, hspk_ne, hspk_al,
    hkpk_ne, hkpk_al, hkpk_80, hinner_addrs, hdqFs_panic, hdom_ok, hpa_in, hsa_in⟩ => ?_
  have _ := hsret_ne; have _ := hinner_addrs; have _ := hdqFs_panic
  refine reaches_pksm_bound_248 (by sep_frame; exact Entails.rfl) fun hct_248 => ?_
  let stackArgs := leBytes64 (pl.atomAddr preKeyStoreVtAtom.id) ++ leBytes64 spkPtr ++
    leBytes64 (pl.atomAddr signedPreKeyStoreVtAtom.id) ++ leBytes64 kpkPtr ++
    leBytes64 (pl.atomAddr kyberPreKeyStoreVtAtom.id)
  refine reaches_ptsTo_lt_pow64 (ptr := rb0.sp) (dq := dqSp) (bs := stackArgs)
    (by sep_frame; exact Entails.rfl) fun hsp_args_lt => ?_
  apply Reaches.assert_pure (φ := hops.hrmStack ≤ rb0.sp.toNat) (by dsimp only [StackBelow]; sep_frame)
  intro hsp_ge_hrm; have _ : 16384 ≤ hops.hrmStack := by dsimp only [handshakeDecPrekeyStack] at hstack; omega
  have hf_le : 2144 ≤ rb0.sp.toNat := by omega
  let rem := hops.hrmStack - 2144; have hrem_eq : hops.hrmStack = 2144 + rem := by omega
  have hrem_need : messageDecryptPrekeyClosureStack m pops sops ≤ rem := by
    dsimp only [handshakeDecPrekeyStack] at hstack; dsimp only [messageDecryptPrekeyClosureStack]; omega
  have hstackArgs_split : ptsTo rb0.sp dqSp stackArgs =
      (ptsTo rb0.sp dqSp (leBytes64 (pl.atomAddr preKeyStoreVtAtom.id) ++ leBytes64 spkPtr) ∗
        ptsTo (rb0.sp + 16#64) dqSp (leBytes64 (pl.atomAddr signedPreKeyStoreVtAtom.id) ++ leBytes64 kpkPtr) ∗
        ptsToU64 (rb0.sp + 32#64) dqSp (pl.atomAddr kyberPreKeyStoreVtAtom.id)) := by
    have ha1 := ptsTo_append (addr := rb0.sp) (dq := dqSp)
      (bs1 := leBytes64 (pl.atomAddr preKeyStoreVtAtom.id) ++ leBytes64 spkPtr)
      (bs2 := (leBytes64 (pl.atomAddr signedPreKeyStoreVtAtom.id) ++ leBytes64 kpkPtr) ++
        leBytes64 (pl.atomAddr kyberPreKeyStoreVtAtom.id)) (by simp)
    have ha2 := ptsTo_append (addr := rb0.sp + 16#64) (dq := dqSp)
      (bs1 := leBytes64 (pl.atomAddr signedPreKeyStoreVtAtom.id) ++ leBytes64 kpkPtr)
      (bs2 := leBytes64 (pl.atomAddr kyberPreKeyStoreVtAtom.id)) (by simp)
    dsimp only [stackArgs, ptsToU64]; simp only [List.append_assoc] at ha1 ha2 ⊢
    rw [show (leBytes64 (pl.atomAddr preKeyStoreVtAtom.id) ++ leBytes64 spkPtr).length = 16 from rfl,
        show rb0.sp + BitVec.ofNat 64 16 = rb0.sp + 16#64 from rfl] at ha1
    rw [show (leBytes64 (pl.atomAddr signedPreKeyStoreVtAtom.id) ++ leBytes64 kpkPtr).length = 16 from rfl,
        show (rb0.sp + 16#64) + BitVec.ofNat 64 16 = rb0.sp + 32#64 by bv_omega] at ha2; rw [ha1, ha2]
  sep_rw [Entails.of_eq hstackArgs_split]
  rw [regs_eq_of_fields rb0 ({ rb0 with
        x0 := ctPtr, x1 := remotePtr, x2 := localPtr, x3 := sessPtr, x4 := pl.atomAddr sessionStoreVtAtom.id,
        x5 := idPtr, x6 := pl.atomAddr identityStoreVtAtom.id, x7 := opkPtr, x8 := sretPtr })
        (h0 := hx0) (h1 := hx1) (h2 := hx2) (h3 := hx3) (h4 := hx4)
        (h5 := hx5) (h6 := hx6) (h7 := hx7) (h8 := hx8), hrem_eq]
  sym_stack_alloc 2144; sym_steps to 0x28
  rw [show (rb0.sp - 48#64) - 2096#64 = rb0.sp - 2144#64 by bv_omega]
  refine reaches_forget_u64 (rb0.sp - 2144#64) 0#64 (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (rb0.sp - 2144#64) 8 2088 (by decide) (by sep_frame; exact Entails.rfl) ?_
  sym_steps to 0x60; sym_bind_regs rCall; sep_rw [Entails.of_eq hstackArgs_split.symm]
  rw [show (rb0.sp - 48#64) - 88#64 = (rb0.sp - 2144#64) + 0x7d8#64 by bv_omega,
      show (rb0.sp - 48#64) - 1#64 = (rb0.sp - 2144#64) + 0x82f#64 by bv_omega,
      show rb0.sp - 48#64 = (rb0.sp - 2144#64) + 0x830#64 by bv_omega]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, Nat.add_sub_cancel_left]
  have htail64 : ptsToUninit ((rb0.sp - 2144#64) + 0x7f0#64) 64 =
      (ptsToUninit ((rb0.sp - 2144#64) + 0x7f0#64) 8 ∗ ptsToUninit ((rb0.sp - 2144#64) + 0x7f8#64) 48 ∗
        ptsToUninit ((rb0.sp - 2144#64) + 0x828#64) 8) := by
    rw [ptsToUninit_add (addr := (rb0.sp - 2144#64) + 0x7f0#64) (m := 8) (n := 56) (by decide),
        show ((rb0.sp - 2144#64) + 0x7f0#64) + 8#64 = (rb0.sp - 2144#64) + 0x7f8#64 by bv_omega,
        ptsToUninit_add (addr := (rb0.sp - 2144#64) + 0x7f8#64) (m := 48) (n := 8) (by decide),
        show ((rb0.sp - 2144#64) + 0x7f8#64) + 48#64 = (rb0.sp - 2144#64) + 0x828#64 by bv_omega]
  sep_rw [Entails.of_eq htail64]
  refine reaches_apply_sub
    (fold_mdpFutureInit_stk pl rb0 (rb0.sp - 2144#64) ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr
      (pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_1Atom.id))
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub (B := MdpEnvOwn m ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr nextPtr
      dqCt dqR dqL dqSpk dqFs dqTape entries pm innerAddrs rName rDev lName lDev
      chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape physAvail slotsAvail)
    Entails.rfl (by dsimp only [MdpEnvOwn]; sep_frame; exact Entails.rfl) ?_
  have ⟨hrC_x0, hrC_x1, hrC_x2, hpsr_ne, hpsr_al, hpsr_48, hfut_ne, hspF_al, hfut_bnd,
      hcx_ne, hcx_al, hcx_24, hcsprng_ne⟩ :
      rCall.x0 = (rb0.sp - 2144#64) + 0x7f8#64 ∧ rCall.x1 = rb0.sp - 2144#64 ∧
      rCall.x2 = (rb0.sp - 2144#64) + 0x7d8#64 ∧ (rb0.sp - 2144#64) + 0x7f8#64 ≠ 0#64 ∧
      ((rb0.sp - 2144#64) + 0x7f8#64).toNat % 8 = 0 ∧ ((rb0.sp - 2144#64) + 0x7f8#64).toNat + 48 ≤ 2 ^ 64 ∧
      rb0.sp - 2144#64 ≠ 0#64 ∧ (rb0.sp - 2144#64).toNat % 16 = 0 ∧ (rb0.sp - 2144#64).toNat + 0x7d8 ≤ 2 ^ 64 ∧
      (rb0.sp - 2144#64) + 0x7d8#64 ≠ 0#64 ∧ ((rb0.sp - 2144#64) + 0x7d8#64).toNat % 8 = 0 ∧
      ((rb0.sp - 2144#64) + 0x7d8#64).toNat + 24 ≤ 2 ^ 64 ∧ (rb0.sp - 2144#64) + 0x82f#64 ≠ 0#64 := by
    dsimp only [rCall]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> bv_omega
  have hpa_cl : handshakeDecPrekeyPhys pops sops pm.serialized.length ≤ physAvail := Nat.le_trans hphys hpa_in
  have hsa_cl : handshakeDecPrekeySlots pops sops pm.serialized.length ≤ slotsAvail := Nat.le_trans hslots hsa_in
  sym_call (hclosure ((rb0.sp - 2144#64) + 0x7f8#64) (rb0.sp - 2144#64)
    ((rb0.sp - 2144#64) + 0x7d8#64) ((rb0.sp - 2144#64) + 0x82f#64))
  sym_bind_regs rRet; have hcsRet : CalleeSavedPreserved rCall _ := ‹_›
  rw [show 2144 + rem = rem + 2144 by omega]
  have hrRet_29 : rRet.x29 = (rb0.sp - 2144#64) + 0x830#64 := by dsimp only [rRet]; bv_omega
  have hsimd_ret : SimdCsEq rb0 rRet :=
    ⟨hcsRet.d8_eq, hcsRet.d9_eq, hcsRet.d10_eq, hcsRet.d11_eq, hcsRet.d12_eq, hcsRet.d13_eq, hcsRet.d14_eq, hcsRet.d15_eq⟩
  cases hres : handshakeDecPrekeyEval F K pops sops entries pm rName rDev lName lDev
      chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape with
  | panic => dsimp only; exact reaches_contradict_false (by sep_cancel)
  | err =>
    dsimp only [MdpClosureReadyPost, MdpEnvOwn]
    sym_open_inv as ⟨pa', sa', c1, c2, c4, c5, c6, c7, np', tp', hpa', hsa'⟩
    refine Reaches.mono_pre (by sep_frame; exact Entails.rfl)
      (decrypt_prekey_epilogue_64 (rb := rRet) (optPt := none)
        (wakerVt := pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_1Atom.id)
        m hctx hsp0 hf_le hsret_al hsret_48 rfl rfl hrRet_29 ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ hsimd_ret ?_)
    refine Entails.trans ?_ (sepExists_intro _ pa'); refine Entails.trans ?_ (sepExists_intro _ sa')
    refine Entails.trans ?_ (sepExists_intro _ c1); refine Entails.trans ?_ (sepExists_intro _ c2)
    refine Entails.trans ?_ (sepExists_intro _ c4); refine Entails.trans ?_ (sepExists_intro _ c5)
    refine Entails.trans ?_ (sepExists_intro _ c6); refine Entails.trans ?_ (sepExists_intro _ c7)
    refine Entails.trans ?_ (sepExists_intro _ np'); refine Entails.trans ?_ (sepExists_intro _ tp')
    rw [pure_eq_emp ⟨by omega, by omega⟩, emp_sepConj]; sep_perm
  | ok val =>
    rcases val with ⟨pt, c1, c2, c4, c5, c6, c7⟩; dsimp only [MdpClosureReadyPost, MdpEnvOwn]
    sym_open_inv as ⟨pa', sa', np', tp', hpa', hsa'⟩
    refine Reaches.mono_pre (by sep_frame; exact Entails.rfl)
      (decrypt_prekey_epilogue_64 (rb := rRet) (optPt := some pt)
        (wakerVt := pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_1Atom.id)
        m hctx hsp0 hf_le hsret_al hsret_48 rfl rfl hrRet_29 ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ hsimd_ret ?_)
    refine Entails.trans ?_ (sepExists_intro _ pa'); refine Entails.trans ?_ (sepExists_intro _ sa')
    refine Entails.trans ?_ (sepExists_intro _ np'); refine Entails.trans ?_ (sepExists_intro _ tp')
    rw [pure_eq_emp ⟨by omega, by omega⟩, emp_sepConj]; sep_perm

end LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyOuter
