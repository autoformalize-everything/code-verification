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
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Model -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.Coins -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsTypes -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetTryDecrypt0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0 -- proof-setup: allow-public-import
public import GeneratedLean.CliAtoms -- proof-setup: allow-public-import
public import BugInjection.Proofs.Computational.NatTail.Bug21TryDecryptSubAtoms -- proof-setup: allow-public-import
import VerifiedLibraries.MuslRust
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Common.AtomSepHoareBase
import LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom
import LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol1
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol2
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol3
import LibsignalBinary.Proofs.Cli.RatchetClone0
import LibsignalBinary.Proofs.Cli.RatchetDrop1

/-!
# `Natural/Bug21` Mutated `try_decrypt_with_state<Coins>` — Contract & Stage 1 (`+0x000 → +0x6f8`)

Defines the panic-only `AbiSpec` (`bug21TryDecryptSpec`), placement/context structures
(`Bug21TryDecryptPlacement`, `Bug21TryDecryptCtx`), sub-atom stepping combinators, byte-level
layout lemmas, and Stage 1 (`+0x000 → +0x6f8`) for the mutated
`libsignal_protocol::session_management::try_decrypt_with_state<ratchet::Coins>` under
`Natural/Bug21` (`double_ratchet.rs:308`: `self.receiver_chains.pop()`).
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048

public section

namespace BugInjection.Proofs.Computational.NatTail.Bug21TryDecrypt1

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk AbiSpec Dfrac Entails MachineRegs Reaches SepPersistent SepProp StackBelow
  bupd_frame_r emp emp_sepConj ptsTo ptsToU16 ptsToU32 ptsToU64 ptsToU8 ptsToUninit
  ptsTo_append ptsTo_nil ptsTo_uninit_of_full ptsToUninit_add pure_sepConj_elim_left
  pure_sepConj_intro_left regsOwn sepConj_assoc sepConj_comm sepConj_elim_left
  sepConj_elim_right sepConj_emp sepConj_mono_left sepConj_mono_right sepExists_elim
  sepExists_intro sepImp_intro sepImp_mp
)
open AtomSep.ObjLink (AtomId CodeAtom LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.HKDF (bytesToKey32)
open CryptoGames.RFC7748 (x25519Pubkey)
open CryptoGames.Ratchet (clampScalar)
open CryptoGames.LibsignalSession (
  ShaCompress PublicKey PrivateKey KeyPair IdentityKey ChainKey SenderChain ReceiverChain
  RatchetState TripleRatchet SignalMessage MessageType
)
open CryptoVerification.SessionModel (ChainsOk)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open LibsignalBinary.Proofs.Common.AtomSepHoareBase (
  UninitSegments listNatSum ptsToUninit_eq_segments
)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  messageTypeByte RustVecU8Own PublicKeyAt PrivateKeyAt IdentityKeyAt KeyPairAt ChainKeyAt
  OptSenderChainAt VecProtoChainOwn RatchetStateOwn TripleRatchetOwn ProtoSessionData
  SessionStructureOwn ProtocolAddressOwn SignalMessageOwn
)
open LibsignalBinary.Proofs.Cli.Coins (CoinsState)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmPlacement CliRatchetDecryptLoadedCtx)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (CliHwStorageInv)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (
  decodeIdentityKey CreateChainResultOwn FindRecvChainKeyResultOwn
  LocalIkResultOwn RemoteIkResultOwn
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 (isSameAccountBool)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps CliExtProtocol)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliStoresSpqrOps CliExtStoresSpqr)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (
  checkSubCodeAtom codeAtomLoaded_subAtom shiftAtomPl shiftAtomPl_atomAddr_ne
  shiftAtomPl_atomAddr_self shiftAtomPl_no_veneers shiftAtomPl_symAddr_apply
)
open LibsignalBinary.Proofs.Cli.RatchetDefs (dropChainAtom)
open LibsignalBinary.Proofs.Cli.RatchetClone0 (pure_eq_emp reaches_pure_4th)
open LibsignalBinary.Proofs.Cli.RatchetDrop1 (reaches_merge_uninit)
open LibsignalBinary.Proofs.Cli.RatchetTryDecrypt0 (
  evalIsSelfSend reloc_tripleRatchet
)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0 (hs_x25519Pubkey_len)
open LibsignalBinary.Generated.Cli (lanon_0e93aae8a0e82aa84a1b3de7af9ca450_161Atom)
open BugInjection.Proofs.Computational.NatTail.Bug21TryDecryptSubAtoms (
  bug21TryDecryptAtom bug21DropChainAtomId bug21FmtWriteVtAtomId
  b21Win0000Atom b21Win0000Atom_ok
  b21Win0160Atom b21Win0160Atom_ok
  b21Win01e0Atom b21Win01e0Atom_ok
  b21Win0398Atom b21Win0398Atom_ok
  b21Win04dcAtom b21Win04dcAtom_ok
)

/-! ## 1. Domain Predicate, Budgets, & Panic-Only `AbiSpec` -/

/-- Pure domain predicate characterizing inputs that trigger `Natural/Bug21`'s `pop()` eviction
panic in `try_decrypt_with_state<ratchet::Coins>` (`5` existing receiver chains, fresh peer
ratchet key, `dh_ratchet_step` pops the newly pushed chain, `consume_message_key` panics in
`set_receiver_chain_key`). -/
@[expose] def Bug21TryDecryptDom (F : ShaCompress) (pops : CliProtocolModelOps)
    (sd : ProtoSessionData) (sm : SignalMessage) (msgType : MessageType)
    (senderName recipientName tape : List (BitVec 8)) : Prop :=
  sd.localIdentityPublic.length < 2 ^ 63 ∧
  sd.remoteIdentityPublic.length < 2 ^ 63 ∧
  sd.remoteIdentityPublic.isEmpty = false ∧
  senderName.length ≤ 1048576 ∧
  32 ≤ tape.length ∧
  (∃ localIk : IdentityKey, decodeIdentityKey sd.localIdentityPublic = .ok localIk) ∧
  (∃ remoteIk : IdentityKey, decodeIdentityKey sd.remoteIdentityPublic = .ok remoteIk) ∧
  (∃ rcs : List ReceiverChain, sd.receiverChains = rcs.map .ofReceiverChain) ∧
  ∃ tr : TripleRatchet (List (BitVec 8)),
    pops.trExtract sd (evalIsSelfSend sd recipientName senderName) = .ok tr ∧
    tr.ratchet.receiverChains.length = 5 ∧
    tr.ratchet.findReceiverChainKey sm.senderRatchetKey = .ok none ∧
    ∃ oldSc : SenderChain,
      tr.ratchet.senderChain = some oldSc ∧
      ∃ rk1Bs : List (BitVec 8), ∃ recvCk : ChainKey,
        pops.createChainEval (keyToBytes32 tr.ratchet.rootKey)
          sm.senderRatchetKey oldSc.ratchetKey.privateKey = .ok (rk1Bs, recvCk) ∧
        ∀ h32 : (tape.take 32).length = 32,
          let clamped := clampScalar ⟨tape.take 32, h32⟩
          let newPriv : PrivateKey := ⟨clamped⟩
          let newPub : PublicKey :=
            ⟨⟨x25519Pubkey clamped.toList, hs_x25519Pubkey_len clamped.toList⟩⟩
          ∃ rk2Bs : List (BitVec 8), ∃ sendCk : ChainKey,
            pops.createChainEval rk1Bs sm.senderRatchetKey newPriv = .ok (rk2Bs, sendCk) ∧
            let prevCtr : BitVec 32 :=
              if oldSc.chainKey.index == 0#32 then 0#32 else oldSc.chainKey.index - 1#32
            let rsPopped : RatchetState :=
              { tr.ratchet with
                rootKey := bytesToKey32 rk2Bs
                senderChain := some ⟨⟨newPub, newPriv⟩, sendCk⟩
                previousCounter := prevCtr }
            ChainsOk rsPopped ∧
            rsPopped.maxForwardJumps ≤ 25000 ∧
            pops.allowConsumeMk ∧
            pops.consumeMkDom sm.senderRatchetKey recvCk sm.counter msgType rsPopped ∧
            (pops.consumeMkEval F sm.senderRatchetKey recvCk sm.counter msgType rsPopped).1 =
              .error .panic

@[expose] def bug21TdPhys (pops : CliProtocolModelOps) : Nat :=
  5 * pops.callPhys + pops.consumeMkPhys + 2 * mallocPhysCost 33 + mallocPhysCost 32

@[expose] def bug21TdSlots (pops : CliProtocolModelOps) : Nat :=
  5 * pops.callSlots + pops.consumeMkSlots + 2 * mallocSlotsCost 33 + mallocSlotsCost 32

@[expose] def bug21TdStack {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (pops : CliProtocolModelOps) : Nat :=
  1456 + Nat.max 1184 (Nat.max (48 + m.mallocStackNeed) (Nat.max (48 + m.freeStackNeed) pops.callStack))

/-- Panic-only AAPCS64 contract for mutated `try_decrypt_with_state<ratchet::Coins>` under
`Natural/Bug21`: diverges to `Outcome.aborted` (`post := fun _ _ => ⌜False⌝`). -/
@[expose] def bug21TryDecryptSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (F : ShaCompress) (pops : CliProtocolModelOps)
    (abortPre : SepProp)
    (sretPtr statePtr senderPtr receiverPtr smPtr nextPtr : BitVec 64)
    (dqS dqR dqSm dqTape : Dfrac)
    (sd : ProtoSessionData) (sm : SignalMessage) (smAddrs : Option (List (BitVec 8)))
    (msgType : MessageType) (sessType : BitVec 64)
    (senderName : List (BitVec 8)) (senderDev32 : BitVec 32)
    (recipientName : List (BitVec 8)) (recipientDev32 : BitVec 32)
    (tape : List (BitVec 8)) (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := bug21TdStack m pops
  pre := fun rb =>
    ⌜rb.x0 = sretPtr ∧ rb.x1 = statePtr ∧ rb.x2 = senderPtr ∧ rb.x3 = receiverPtr ∧
      rb.x4 = smPtr ∧ rb.x5.truncate 8 = messageTypeByte msgType ∧ rb.x6 = sessType ∧
      sretPtr ≠ 0#64 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 48 ≤ 2 ^ 64 ∧
      statePtr ≠ 0#64 ∧ statePtr.toNat % 8 = 0 ∧
      senderPtr ≠ 0#64 ∧ senderPtr.toNat % 8 = 0 ∧
      receiverPtr ≠ 0#64 ∧ receiverPtr.toNat % 8 = 0 ∧
      smPtr ≠ 0#64 ∧ smPtr.toNat % 8 = 0 ∧
      smAddrs = sm.addresses ∧
      Bug21TryDecryptDom F pops sd sm msgType senderName recipientName tape ∧
      bug21TdPhys pops ≤ physAvail ∧ bug21TdSlots pops ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 48 ∗
    SessionStructureOwn m.Block statePtr .full sd ∗
    ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
    ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32 ∗
    SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗
    CoinsState pl dqTape nextPtr tape ∗
    CliHwStorageInv pl ∗
    m.Heap physAvail slotsAvail ∗
    abortPre
  post := fun _ _ => ⌜False⌝

#derive_abi_frames bug21TryDecryptSpec

/-! ## 2. Placement, Code Context, & Sub-Atom Combinators -/

/-- Placement obligations for `Natural/Bug21`'s mutated `try_decrypt_with_state<ratchet::Coins>`. -/
structure Bug21TryDecryptPlacement (pl : LinkPlacement) : Prop where
  hrm : CliHrmPlacement pl
  drop_chain_eq : pl.atomAddr bug21DropChainAtomId = pl.atomAddr dropChainAtom.id
  fmt_write_vt_eq :
    pl.atomAddr bug21FmtWriteVtAtomId =
      pl.atomAddr lanon_0e93aae8a0e82aa84a1b3de7af9ca450_161Atom.id

/-- Persistent code context bundling `CliRatchetDecryptLoadedCtx` with `bug21TryDecryptAtom`. -/
@[expose] def Bug21TryDecryptCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded bug21TryDecryptAtom pl ∗ CliRatchetDecryptLoadedCtx pl

instance instSepPersistentBug21TryDecryptCtx (pl : LinkPlacement) :
    SepPersistent (Bug21TryDecryptCtx pl) := by
  unfold Bug21TryDecryptCtx; infer_instance

theorem b21_ctx_td_code {pl : LinkPlacement} {ctx : SepProp}
    (h : ctx ⊢ Bug21TryDecryptCtx pl) : ctx ⊢ CodeAtomLoaded bug21TryDecryptAtom pl :=
  Entails.trans h (sepConj_elim_left _ _)

theorem b21_ctx_rd {pl : LinkPlacement} {ctx : SepProp}
    (h : ctx ⊢ Bug21TryDecryptCtx pl) : ctx ⊢ CliRatchetDecryptLoadedCtx pl :=
  Entails.trans h (sepConj_elim_right _ _)

theorem liftB21SymOk {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    (subAtom : CodeAtom) (startOff : Nat) {sym : String} {spec : AbiSpec}
    (h : AbiCallOk onExit (pl.symAddr sym) ctx spec) :
    AbiCallOk onExit ((shiftAtomPl pl bug21TryDecryptAtom.id subAtom.id startOff).symAddr sym)
      (CodeAtomLoaded subAtom (shiftAtomPl pl bug21TryDecryptAtom.id subAtom.id startOff) ∗ ctx)
      spec := by
  rw [shiftAtomPl_symAddr_apply]; exact AbiCallOk.mono_ctx (sepConj_elim_right _ _) h

theorem liftB21AtomOk {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    (subAtom : CodeAtom) (startOff : Nat) {calleeId : AtomId} {spec : AbiSpec}
    (h : AbiCallOk onExit (pl.atomAddr calleeId) ctx spec)
    (hne : calleeId ≠ subAtom.id := by decide) :
    AbiCallOk onExit
      ((shiftAtomPl pl bug21TryDecryptAtom.id subAtom.id startOff).atomAddr calleeId)
      (CodeAtomLoaded subAtom (shiftAtomPl pl bug21TryDecryptAtom.id subAtom.id startOff) ∗ ctx)
      spec := by
  rw [shiftAtomPl_atomAddr_ne pl bug21TryDecryptAtom.id subAtom.id calleeId startOff hne]
  exact AbiCallOk.mono_ctx (sepConj_elim_right _ _) h

theorem reaches_with_b21Sub {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx P rest : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    (subAtom : CodeAtom) (startOff localOff : Nat) {offBv : BitVec 64}
    (hpl : Bug21TryDecryptPlacement pl) (hctx : ctx ⊢ Bug21TryDecryptCtx pl)
    (hok : checkSubCodeAtom bug21TryDecryptAtom subAtom startOff = true)
    (hoff : offBv = BitVec.ofNat 64 (startOff + localOff) := by decide)
    (hperm : P ⊢ ctx ∗ rest := by sep_frame; exact Entails.rfl)
    (hk :
      let plSub := shiftAtomPl pl bug21TryDecryptAtom.id subAtom.id startOff
      let ctxSub := CodeAtomLoaded subAtom plSub ∗ ctx
      ∀ [SepPersistent ctxSub], (ctxSub ⊢ CodeAtomLoaded subAtom plSub) →
        (∀ id off, plSub.veneerAt id off = none) →
        Reaches onExit (plSub.atomAddr subAtom.id + BitVec.ofNat 64 localOff)
          (ctxSub ∗ rest) post) :
    Reaches onExit (pl.atomAddr bug21TryDecryptAtom.id + offBv) P post := by
  subst hoff; refine Reaches.mono_pre hperm ?_
  let plSub := shiftAtomPl pl bug21TryDecryptAtom.id subAtom.id startOff
  have hsub : ctx ⊢ CodeAtomLoaded subAtom plSub :=
    Entails.trans (b21_ctx_td_code hctx) (codeAtomLoaded_subAtom hok)
  have hdup : ctx ⊢ (CodeAtomLoaded subAtom plSub ∗ ctx) :=
    Entails.trans (Entails.of_eq (AtomSep.pers_dup ctx)) (sepConj_mono_left ctx hsub)
  have hpc : pl.atomAddr bug21TryDecryptAtom.id + BitVec.ofNat 64 (startOff + localOff) =
      plSub.atomAddr subAtom.id + BitVec.ofNat 64 localOff := by
    dsimp only [plSub]; rw [shiftAtomPl_atomAddr_self, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hven : ∀ id off, plSub.veneerAt id off = none :=
    shiftAtomPl_no_veneers (parentId := bug21TryDecryptAtom.id) (subId := subAtom.id)
      (startOff := startOff) hpl.hrm.no_veneers
  rw [hpc]
  exact Reaches.mono_pre (sepConj_mono_left rest hdup) (@hk inferInstance (sepConj_elim_left _ _) hven)

theorem reaches_exit_b21Sub {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {P : SepProp} {post : BitVec 64 → SepProp}
    (subAtom : CodeAtom) (startOff : Nat) (targetOff : BitVec 64) {pc : BitVec 64}
    (hk : Reaches onExit (pl.atomAddr bug21TryDecryptAtom.id + targetOff) P post)
    (htarget : pc = pl.atomAddr bug21TryDecryptAtom.id + targetOff := by
      simp [shiftAtomPl, LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom.shiftAtomAddr,
        BitVec.add_assoc, BitVec.reduceAdd]) :
    Reaches onExit pc
      (CodeAtomLoaded subAtom (shiftAtomPl pl bug21TryDecryptAtom.id subAtom.id startOff) ∗ P) post := by
  rw [htarget]
  exact Reaches.mono_pre (sepConj_elim_right _ _) hk

/-! ## 3. Shared Byte-Slice, Bitvector, & Relocation Helpers -/

theorem b21_ptsTo_join {p q : BitVec 64} {dq : Dfrac} {a b : List (BitVec 8)}
    (hq : q = p + BitVec.ofNat 64 a.length) (hbnd : a.length + b.length ≤ 2 ^ 64) :
    (ptsTo p dq a ∗ ptsTo q dq b) = ptsTo p dq (a ++ b) := by
  subst hq; exact (ptsTo_append hbnd).symm

theorem b21_ptsTo_split2 {p : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {n : Nat}
    (hn : n ≤ bs.length) (hbnd : bs.length ≤ 2 ^ 64) :
    ptsTo p dq bs = (ptsTo p dq (bs.take n) ∗ ptsTo (p + BitVec.ofNat 64 n) dq (bs.drop n)) := by
  conv_lhs => rw [← List.take_append_drop n bs]
  rw [ptsTo_append (by simp; omega), show (bs.take n).length = n by simp [hn]]

theorem b21_leBytes16_word16 {bs : List (BitVec 8)} (h : bs.length = 2) :
    leBytes16 (word16OfBytesLE bs 0) = bs := by
  rcases bs with _ | ⟨b0, _ | ⟨b1, _ | _⟩⟩ <;> simp at h
  simp only [word16OfBytesLE, leBytes16, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, List.cons.injEq, and_true]
  constructor
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, Nat.zero_add, hi,
      decide_true, Bool.true_and, ↓reduceIte]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and,
      show ¬(8 + i < 8) by omega, ↓reduceIte, show 8 + i - 8 = i by omega]

theorem b21_leBytes32_word32 {bs : List (BitVec 8)} (h : bs.length = 4) :
    leBytes32 (word32OfBytesLE bs 0) = bs := by
  have := AtomSep.Pure.leBytes32_word32OfBytesLE (xs := bs) (off := 0) (by omega)
  simpa [List.take_of_length_le (show bs.length ≤ 4 by omega)] using this

theorem b21_leBytes64_word64 {bs : List (BitVec 8)} (h : bs.length = 8) :
    leBytes64 (word64OfBytesLE bs 0) = bs := by
  have := AtomSep.Pure.leBytes64_word64OfBytesLE (xs := bs) (off := 0) (by omega)
  simpa [List.take_of_length_le (show bs.length ≤ 8 by omega)] using this

theorem b21_leBytes128_word128 {bs : List (BitVec 8)} (h : bs.length = 16) :
    leBytes128 (word128OfBytesLE bs 0) = bs := by
  have := AtomSep.Pure.leBytes128_word128OfBytesLE (xs := bs) (off := 0) (by omega)
  simpa [List.take_of_length_le (show bs.length ≤ 16 by omega)] using this

theorem b21_word64_trunc8 {bs : List (BitVec 8)} (h8 : bs.length = 8) :
    (word64OfBytesLE bs 0).truncate 8 = bs.getD 0 0#8 := by
  rcases bs with _ | ⟨c0, _ | ⟨c1, _ | ⟨c2, _ | ⟨c3, _ | ⟨c4, _ | ⟨c5, _ | ⟨c6, _ | ⟨c7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp at h8
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [word64OfBytesLE, word32OfBytesLE, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some, BitVec.getLsbD_setWidth, BitVec.getLsbD_append,
    hi, show i < 8 + 8 + 8 + 8 by omega, decide_true, Bool.true_and, ↓reduceIte]

theorem b21_extr64_8_bytes {r3 : List (BitVec 8)} {b22 : BitVec 8} (h8 : r3.length = 8) :
    BitVec.truncate 64 ((BitVec.zeroExtend 64 b22 ++ word64OfBytesLE r3 0) >>> 8) =
      word64OfBytesLE (r3.drop 1 ++ [b22]) 0 := by
  rcases r3 with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp at h8
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [List.drop_succ_cons, List.drop_zero, List.cons_append, List.nil_append,
    word64OfBytesLE, word32OfBytesLE, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append, BitVec.getLsbD_setWidth,
    hi, decide_true, Bool.true_and]
  split_ifs <;> try omega
  all_goals first
    | (congr 1; omega)
    | (simp [show 8 + i - 64 = i - 32 - 8 - 8 - 8 by omega,
         show i - 32 - 8 - 8 - 8 < 64 by omega])

theorem b21_word_of_readSlice_32 {bs : List (BitVec 8)} (h : bs.length = 32)
    (off : Nat) (h4 : off + 4 ≤ 32) :
    leBytes32 (word32OfBytesLE (AtomSep.Pure.readSlice bs off 4) 0) = (bs.drop off).take 4 := by
  have hl : (AtomSep.Pure.readSlice bs off 4).length = 4 := by
    simp [AtomSep.Pure.readSlice, h]; omega
  rw [b21_leBytes32_word32 hl]; rfl

theorem b21_word_of_readSlice_64 {bs : List (BitVec 8)} {n off : Nat}
    (h : bs.length = n) (h8 : off + 8 ≤ n) :
    leBytes64 (word64OfBytesLE (AtomSep.Pure.readSlice bs off 8) 0) = (bs.drop off).take 8 := by
  have hl : (AtomSep.Pure.readSlice bs off 8).length = 8 := by
    simp [AtomSep.Pure.readSlice, h]; omega
  rw [b21_leBytes64_word64 hl]; rfl

theorem b21_word_of_readSlice_128 {bs : List (BitVec 8)} {n off : Nat}
    (h : bs.length = n) (h16 : off + 16 ≤ n) :
    leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice bs off 16) 0) = (bs.drop off).take 16 := by
  have hl : (AtomSep.Pure.readSlice bs off 16).length = 16 := by
    simp [AtomSep.Pure.readSlice, h]; omega
  rw [b21_leBytes128_word128 hl]; rfl

theorem b21_word_of_readSlice_16 {bs : List (BitVec 8)} {n off : Nat}
    (h : bs.length = n) (h2 : off + 2 ≤ n) :
    leBytes16 (word16OfBytesLE (AtomSep.Pure.readSlice bs off 2) 0) = (bs.drop off).take 2 := by
  have hl : (AtomSep.Pure.readSlice bs off 2).length = 2 := by
    simp [AtomSep.Pure.readSlice, h]; omega
  rw [b21_leBytes16_word16 hl]; rfl

theorem b21_word64_readSlice_sub {bs : List (BitVec 8)} {n off w sub : Nat}
    (_h : bs.length = n) (hsub : sub + 8 ≤ w) (_hw : off + w ≤ n) :
    word64OfBytesLE (AtomSep.Pure.readSlice bs off w) sub =
      word64OfBytesLE (AtomSep.Pure.readSlice bs (off + sub) 8) 0 := by
  have hg : ∀ k < 8, (AtomSep.Pure.readSlice bs off w).getD (sub + k) 0#8 =
      (AtomSep.Pure.readSlice bs (off + sub) 8).getD k 0#8 := by
    intro k hk
    simp only [AtomSep.Pure.readSlice, List.getD, List.getElem?_take, List.getElem?_drop]
    have h1 : sub + k < w := by omega
    simp only [h1, hk, ↓reduceIte, show off + (sub + k) = off + sub + k by omega]
  simp only [word64OfBytesLE, word32OfBytesLE]
  have g0 := hg 0 (by omega); have g1 := hg 1 (by omega)
  have g2 := hg 2 (by omega); have g3 := hg 3 (by omega)
  have g4 := hg 4 (by omega); have g5 := hg 5 (by omega)
  have g6 := hg 6 (by omega); have g7 := hg 7 (by omega)
  simp only [Nat.add_zero] at g0
  simp only [Nat.zero_add, Nat.add_assoc, g0, g1, g2, g3, g4, g5, g6, g7]

theorem b21_word128_readSlice_sub {bs : List (BitVec 8)} {n off w sub : Nat}
    (_h : bs.length = n) (hsub : sub + 16 ≤ w) (_hw : off + w ≤ n) :
    word128OfBytesLE (AtomSep.Pure.readSlice bs off w) sub =
      word128OfBytesLE (AtomSep.Pure.readSlice bs (off + sub) 16) 0 := by
  have hg : ∀ k < 16, (AtomSep.Pure.readSlice bs off w).getD (sub + k) 0#8 =
      (AtomSep.Pure.readSlice bs (off + sub) 16).getD k 0#8 := by
    intro k hk
    simp only [AtomSep.Pure.readSlice, List.getD, List.getElem?_take, List.getElem?_drop]
    have h1 : sub + k < w := by omega
    simp only [h1, hk, ↓reduceIte, show off + (sub + k) = off + sub + k by omega]
  simp only [word128OfBytesLE, word64OfBytesLE, word32OfBytesLE]
  have g0 := hg 0 (by omega); have g1 := hg 1 (by omega)
  have g2 := hg 2 (by omega); have g3 := hg 3 (by omega)
  have g4 := hg 4 (by omega); have g5 := hg 5 (by omega)
  have g6 := hg 6 (by omega); have g7 := hg 7 (by omega)
  have g8 := hg 8 (by omega); have g9 := hg 9 (by omega)
  have g10 := hg 10 (by omega); have g11 := hg 11 (by omega)
  have g12 := hg 12 (by omega); have g13 := hg 13 (by omega)
  have g14 := hg 14 (by omega); have g15 := hg 15 (by omega)
  simp only [Nat.add_zero] at g0
  simp only [Nat.zero_add, Nat.add_assoc, g0, g1, g2, g3, g4, g5, g6, g7,
    g8, g9, g10, g11, g12, g13, g14, g15]

theorem b21_byte_of_readSlice_1 {bs : List (BitVec 8)} {n off : Nat}
    (_h : bs.length = n) (_h1 : off < n) :
    BitVec.truncate 8 (BitVec.zeroExtend 64 ((AtomSep.Pure.readSlice bs off 1).getD 0 0#8)) =
      bs.getD off 0#8 := by
  have htr : ∀ b : BitVec 8, BitVec.truncate 8 (BitVec.zeroExtend 64 b) = b := by
    intro b; apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
  rw [htr]
  simp [AtomSep.Pure.readSlice, List.getD, List.getElem?_drop]

theorem b21_readSlice_1_getD {bs : List (BitVec 8)} {n off : Nat}
    (_h : bs.length = n) (_h1 : off < n) :
    (AtomSep.Pure.readSlice bs off 1).getD 0 0#8 = bs.getD off 0#8 := by
  simp [AtomSep.Pure.readSlice, List.getD, List.getElem?_drop]

theorem b21_trunc8_zext64 (v : BitVec 8) : BitVec.truncate 8 (BitVec.zeroExtend 64 v) = v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]

theorem b21_trunc16_zext64 (v : BitVec 16) : BitVec.truncate 16 (BitVec.zeroExtend 64 v) = v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]

theorem b21_trunc32_zext64 (v : BitVec 32) : BitVec.truncate 32 (BitVec.zeroExtend 64 v) = v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]

theorem b21_readSlice_full {bs : List (BitVec 8)} {n : Nat} (h : bs.length = n) :
    AtomSep.Pure.readSlice bs 0 n = bs := by
  simp [AtomSep.Pure.readSlice, h]

theorem b21_ldr_str_q_16 {bs : List (BitVec 8)} (h : bs.length = 16) :
    leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice bs 0 16) 0) = bs := by
  rw [b21_readSlice_full h, b21_leBytes128_word128 h]

theorem b21_ldp_stp_q_32 {bs : List (BitVec 8)} (h : bs.length = 32) :
    leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice bs 0 32) 0) ++
      leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice bs 0 32) 16) = bs := by
  rw [b21_word128_readSlice_sub h (off := 0) (w := 32) (sub := 0) (by omega) (by omega),
      b21_word128_readSlice_sub h (off := 0) (w := 32) (sub := 16) (by omega) (by omega),
      show 0 + 0 = 0 from rfl, show 0 + 16 = 16 from rfl,
      b21_word_of_readSlice_128 h (off := 0) (by omega),
      b21_word_of_readSlice_128 h (off := 16) (by omega)]
  simp only [List.drop_zero,
    List.take_of_length_le (show (bs.drop 16).length ≤ 16 by simp [h]),
    List.take_append_drop]

/-- Argument-ordered wrapper around `RatchetDrop1.reaches_forget_ptsTo`. -/
theorem reaches_forget_ptsTo {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (p : BitVec 64) (bs : List (BitVec 8)) (n : Nat)
    (hlen : bs.length = n) (hperm : P ⊢ ptsTo p .full bs ∗ R)
    {post : BitVec 64 → SepProp}
    (hk : Reaches onExit pc (ptsToUninit p n ∗ R) post) : Reaches onExit pc P post :=
  LibsignalBinary.Proofs.Cli.RatchetDrop1.reaches_forget_ptsTo p n hperm hlen hk

/-- Exposes `TripleRatchetOwn` at `src` as its leading `u64` capacity word (`< 2^63`) plus a
raw 256-byte tail slice at `src + 8`, with a relocation wand to `dst`. -/
theorem reloc_tripleRatchet_split8 (block : BitVec 64 → Nat → SepProp)
    (tr : TripleRatchet (List (BitVec 8))) (src dst : BitVec 64)
    (hdst : dst.toNat + 264 ≤ 2 ^ 64) :
    TripleRatchetOwn block src .full tr ⊢
      ∃ₛ (cap : Nat) (tail256 : List (BitVec 8)),
        ⌜cap < 2 ^ 63 ∧ tail256.length = 256⌝ ∗
        ptsToU64 src .full (BitVec.ofNat 64 cap) ∗
        ptsTo (src + 8#64) .full tail256 ∗
        ((ptsToU64 dst .full (BitVec.ofNat 64 cap) ∗ ptsTo (dst + 8#64) .full tail256) -∗
          TripleRatchetOwn block dst .full tr) := by
  unfold TripleRatchetOwn RatchetStateOwn VecProtoChainOwn
  refine pure_sepConj_elim_left fun htr_bnd => ?_
  rw [AtomSep.sepExists_sepConj_left]
  refine sepExists_elim fun pad => ?_
  rw [AtomSep.sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨hrs_bnd, hpad⟩ => ?_
  rw [AtomSep.sepConj_assoc, AtomSep.sepExists_sepConj_left]
  refine sepExists_elim fun cap => ?_
  rw [AtomSep.sepExists_sepConj_left]
  refine sepExists_elim fun buf => ?_
  rw [AtomSep.sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨hvbnd, hlen_le, hcap_lt, hmul, hbuf_al, hbuf_ne, hbuf_bnd⟩ => ?_
  let rcs := tr.ratchet.receiverChains.map
    LibsignalBinary.Proofs.Protocol.DefsLayout.ProtoChainData.ofReceiverChain
  have hdst8 : (dst + 8#64).toNat + 256 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, show (8#64 : BitVec 64).toNat = 8 from rfl,
      Nat.mod_eq_of_lt (by omega)]; omega
  have hbuf_rel := LibsignalBinary.Proofs.Cli.RatchetClone0.reloc_ptsTo .full (leBytes64 buf)
  have hlen_rel := LibsignalBinary.Proofs.Cli.RatchetClone0.reloc_ptsTo .full
    (leBytes64 (BitVec.ofNat 64 rcs.length))
  have hosc_rel := LibsignalBinary.Proofs.Cli.RatchetTryDecrypt0.reloc_optSenderChain .full
    tr.ratchet.senderChain
  have hrk_rel := LibsignalBinary.Proofs.Cli.RatchetClone0.reloc_ptsTo .full
    (keyToBytes32 tr.ratchet.rootKey)
  have hmf_rel := LibsignalBinary.Proofs.Cli.RatchetClone0.reloc_ptsTo .full
    (leBytes64 (BitVec.ofNat 64 tr.ratchet.maxForwardJumps))
  have hpc_rel := LibsignalBinary.Proofs.Cli.RatchetClone0.reloc_ptsTo .full
    (leBytes32 tr.ratchet.previousCounter)
  have hpd_rel := LibsignalBinary.Proofs.Cli.RatchetClone0.reloc_ptsTo .full pad
  have hpq_rel := LibsignalBinary.Proofs.Cli.RatchetClone0.reloc_vecU8 block .full tr.pqrState
  have hlk_rel := LibsignalBinary.Proofs.Cli.RatchetTryDecrypt0.reloc_publicKey .full
    tr.localIdentityKey.publicKey
  have hrk2_rel := LibsignalBinary.Proofs.Cli.RatchetTryDecrypt0.reloc_publicKey .full
    tr.remoteIdentityKey.publicKey
  rw [show (leBytes64 buf).length = 8 by simp [leBytes64]] at hbuf_rel
  rw [show (leBytes64 (BitVec.ofNat 64 rcs.length)).length = 8 by simp [leBytes64]] at hlen_rel
  rw [show (keyToBytes32 tr.ratchet.rootKey).length = 32 by simp [keyToBytes32]] at hrk_rel
  rw [show (leBytes64 (BitVec.ofNat 64 tr.ratchet.maxForwardJumps)).length = 8 by simp [leBytes64]] at hmf_rel
  rw [show (leBytes32 tr.ratchet.previousCounter).length = 4 by simp [leBytes32]] at hpc_rel
  rw [hpad] at hpd_rel
  have h256 := LibsignalBinary.Proofs.Cli.RatchetClone0.reloc_pair hbuf_rel
    (LibsignalBinary.Proofs.Cli.RatchetClone0.reloc_pair hlen_rel
      (LibsignalBinary.Proofs.Cli.RatchetClone0.reloc_pair hosc_rel
        (LibsignalBinary.Proofs.Cli.RatchetClone0.reloc_pair hrk_rel
          (LibsignalBinary.Proofs.Cli.RatchetClone0.reloc_pair hmf_rel
            (LibsignalBinary.Proofs.Cli.RatchetClone0.reloc_pair hpc_rel
              (LibsignalBinary.Proofs.Cli.RatchetClone0.reloc_pair hpd_rel
                (LibsignalBinary.Proofs.Cli.RatchetClone0.reloc_pair hpq_rel
                  (LibsignalBinary.Proofs.Cli.RatchetClone0.reloc_pair hlk_rel hrk2_rel))))))))
    (src + 8#64) (dst + 8#64) hdst8
  dsimp only at h256
  have haddr_eq : ∀ p : BitVec 64,
      (ptsTo (p + 8#64) .full (leBytes64 buf) ∗
        (ptsTo ((p + 8#64) + 8#64) .full (leBytes64 (BitVec.ofNat 64 rcs.length)) ∗
          (OptSenderChainAt (((p + 8#64) + 8#64) + 8#64) .full tr.ratchet.senderChain ∗
            (ptsTo ((((p + 8#64) + 8#64) + 8#64) + 104#64) .full (keyToBytes32 tr.ratchet.rootKey) ∗
              (ptsTo (((((p + 8#64) + 8#64) + 8#64) + 104#64) + 32#64) .full (leBytes64 (BitVec.ofNat 64 tr.ratchet.maxForwardJumps)) ∗
                (ptsTo ((((((p + 8#64) + 8#64) + 8#64) + 104#64) + 32#64) + 8#64) .full (leBytes32 tr.ratchet.previousCounter) ∗
                  (ptsTo (((((((p + 8#64) + 8#64) + 8#64) + 104#64) + 32#64) + 8#64) + 4#64) .full pad ∗
                    (RustVecU8Own block ((((((((p + 8#64) + 8#64) + 8#64) + 104#64) + 32#64) + 8#64) + 4#64) + 4#64) .full tr.pqrState ∗
                      (PublicKeyAt (((((((((p + 8#64) + 8#64) + 8#64) + 104#64) + 32#64) + 8#64) + 4#64) + 4#64) + 24#64) .full tr.localIdentityKey.publicKey ∗
                        PublicKeyAt ((((((((((p + 8#64) + 8#64) + 8#64) + 104#64) + 32#64) + 8#64) + 4#64) + 4#64) + 24#64) + 32#64) .full tr.remoteIdentityKey.publicKey))))))))) =
      (ptsToU64 (p + 8#64) .full buf ∗
        ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 rcs.length) ∗
        OptSenderChainAt (p + 0x18#64) .full tr.ratchet.senderChain ∗
        ptsTo (p + 0x80#64) .full (keyToBytes32 tr.ratchet.rootKey) ∗
        ptsToU64 (p + 0xa0#64) .full (BitVec.ofNat 64 tr.ratchet.maxForwardJumps) ∗
        ptsToU32 (p + 0xa8#64) .full tr.ratchet.previousCounter ∗
        ptsTo (p + 0xac#64) .full pad ∗
        RustVecU8Own block (p + 0xb0#64) .full tr.pqrState ∗
        IdentityKeyAt (p + 0xc8#64) .full tr.localIdentityKey ∗
        IdentityKeyAt (p + 0xe8#64) .full tr.remoteIdentityKey) := by
    intro p; dsimp only [ptsToU64, ptsToU32, IdentityKeyAt]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  simp only [↓reduceIte]
  have hsplit : ((ptsToU64 src .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (src + 8#64) .full buf ∗
        ptsToU64 (src + 16#64) .full (BitVec.ofNat 64 rcs.length) ∗
        (if cap = 0 then emp else
          LibsignalBinary.Proofs.Protocol.DefsLayout.ProtoChainSliceOwn block buf .full rcs ∗
          ptsToUninit (buf + BitVec.ofNat 64 (104 * rcs.length)) (104 * (cap - rcs.length)) ∗
          block buf (104 * cap))) ∗
      (OptSenderChainAt (src + 0x18#64) .full tr.ratchet.senderChain ∗
        ptsTo (src + 0x80#64) .full (keyToBytes32 tr.ratchet.rootKey) ∗
        ptsToU64 (src + 0xa0#64) .full (BitVec.ofNat 64 tr.ratchet.maxForwardJumps) ∗
        ptsToU32 (src + 0xa8#64) .full tr.ratchet.previousCounter ∗
        ptsTo (src + 0xac#64) .full pad) ∗
      RustVecU8Own block (src + 0xb0#64) .full tr.pqrState ∗
      IdentityKeyAt (src + 0xc8#64) .full tr.localIdentityKey ∗
      IdentityKeyAt (src + 0xe8#64) .full tr.remoteIdentityKey) ⊢
    (ptsToU64 src .full (BitVec.ofNat 64 cap) ∗
      (if cap = 0 then emp else
        LibsignalBinary.Proofs.Protocol.DefsLayout.ProtoChainSliceOwn block buf .full rcs ∗
        ptsToUninit (buf + BitVec.ofNat 64 (104 * rcs.length)) (104 * (cap - rcs.length)) ∗
        block buf (104 * cap)) ∗
      (ptsToU64 (src + 8#64) .full buf ∗
        ptsToU64 (src + 16#64) .full (BitVec.ofNat 64 rcs.length) ∗
        OptSenderChainAt (src + 0x18#64) .full tr.ratchet.senderChain ∗
        ptsTo (src + 0x80#64) .full (keyToBytes32 tr.ratchet.rootKey) ∗
        ptsToU64 (src + 0xa0#64) .full (BitVec.ofNat 64 tr.ratchet.maxForwardJumps) ∗
        ptsToU32 (src + 0xa8#64) .full tr.ratchet.previousCounter ∗
        ptsTo (src + 0xac#64) .full pad ∗
        RustVecU8Own block (src + 0xb0#64) .full tr.pqrState ∗
        IdentityKeyAt (src + 0xc8#64) .full tr.localIdentityKey ∗
        IdentityKeyAt (src + 0xe8#64) .full tr.remoteIdentityKey)) := by sep_perm
  refine Entails.trans hsplit ?_
  rw [← haddr_eq src]
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ h256)) ?_
  rw [AtomSep.sepConj_comm (if cap = 0 then emp else _), ← AtomSep.sepConj_assoc,
      AtomSep.sepConj_comm (ptsToU64 src .full (BitVec.ofNat 64 cap)), AtomSep.sepConj_assoc,
      AtomSep.sepExists_sepConj_left]
  refine sepExists_elim fun tail256 => ?_
  rw [AtomSep.sepConj_assoc]
  refine pure_sepConj_elim_left fun htlen => ?_
  refine Entails.trans ?_ (sepExists_intro _ cap)
  refine Entails.trans ?_ (sepExists_intro _ tail256)
  rw [pure_eq_emp ⟨hcap_lt, htlen⟩, emp_sepConj]
  refine Entails.trans (by sep_perm) (sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_)))
  have hdst176 : dst.toNat + 176 ≤ 2 ^ 64 := by omega
  have hdst24 : dst.toNat + 24 ≤ 2 ^ 64 := by omega
  rw [pure_eq_emp hdst, emp_sepConj, AtomSep.sepExists_sepConj_left]
  refine Entails.trans ?_ (sepExists_intro _ pad)
  rw [AtomSep.sepConj_assoc, pure_eq_emp ⟨hdst176, hpad⟩, emp_sepConj]
  let W : SepProp :=
    ptsTo (dst + 8#64) .full (leBytes64 buf) ∗
      (ptsTo ((dst + 8#64) + 8#64) .full (leBytes64 (BitVec.ofNat 64 rcs.length)) ∗
        (OptSenderChainAt (((dst + 8#64) + 8#64) + 8#64) .full tr.ratchet.senderChain ∗
          (ptsTo ((((dst + 8#64) + 8#64) + 8#64) + 104#64) .full (keyToBytes32 tr.ratchet.rootKey) ∗
            (ptsTo (((((dst + 8#64) + 8#64) + 8#64) + 104#64) + 32#64) .full (leBytes64 (BitVec.ofNat 64 tr.ratchet.maxForwardJumps)) ∗
              (ptsTo ((((((dst + 8#64) + 8#64) + 8#64) + 104#64) + 32#64) + 8#64) .full (leBytes32 tr.ratchet.previousCounter) ∗
                (ptsTo (((((((dst + 8#64) + 8#64) + 8#64) + 104#64) + 32#64) + 8#64) + 4#64) .full pad ∗
                  (RustVecU8Own block ((((((((dst + 8#64) + 8#64) + 8#64) + 104#64) + 32#64) + 8#64) + 4#64) + 4#64) .full tr.pqrState ∗
                    (PublicKeyAt (((((((((dst + 8#64) + 8#64) + 8#64) + 104#64) + 32#64) + 8#64) + 4#64) + 4#64) + 24#64) .full tr.localIdentityKey.publicKey ∗
                      PublicKeyAt ((((((((((dst + 8#64) + 8#64) + 8#64) + 104#64) + 32#64) + 8#64) + 4#64) + 4#64) + 24#64) + 32#64) .full tr.remoteIdentityKey.publicKey))))))))
  have hmp := sepImp_mp (ptsTo (dst + 8#64) .full tail256) W
  refine Entails.trans (by sep_perm : _ ⊢
    ptsToU64 dst .full (BitVec.ofNat 64 cap) ∗
      (if cap = 0 then emp else
        LibsignalBinary.Proofs.Protocol.DefsLayout.ProtoChainSliceOwn block buf .full rcs ∗
        ptsToUninit (buf + BitVec.ofNat 64 (104 * rcs.length)) (104 * (cap - rcs.length)) ∗
        block buf (104 * cap)) ∗
      ((ptsTo (dst + 8#64) .full tail256 -∗ W) ∗ ptsTo (dst + 8#64) .full tail256)) ?_
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ hmp)) ?_
  dsimp only [W]
  rw [haddr_eq dst]
  have h2 : (ptsToU64 dst .full (BitVec.ofNat 64 cap) ∗
      (if cap = 0 then emp else
        LibsignalBinary.Proofs.Protocol.DefsLayout.ProtoChainSliceOwn block buf .full rcs ∗
        ptsToUninit (buf + BitVec.ofNat 64 (104 * rcs.length)) (104 * (cap - rcs.length)) ∗
        block buf (104 * cap)) ∗
      (ptsToU64 (dst + 8#64) .full buf ∗
        ptsToU64 (dst + 16#64) .full (BitVec.ofNat 64 rcs.length) ∗
        OptSenderChainAt (dst + 0x18#64) .full tr.ratchet.senderChain ∗
        ptsTo (dst + 0x80#64) .full (keyToBytes32 tr.ratchet.rootKey) ∗
        ptsToU64 (dst + 0xa0#64) .full (BitVec.ofNat 64 tr.ratchet.maxForwardJumps) ∗
        ptsToU32 (dst + 0xa8#64) .full tr.ratchet.previousCounter ∗
        ptsTo (dst + 0xac#64) .full pad ∗
        RustVecU8Own block (dst + 0xb0#64) .full tr.pqrState ∗
        IdentityKeyAt (dst + 0xc8#64) .full tr.localIdentityKey ∗
        IdentityKeyAt (dst + 0xe8#64) .full tr.remoteIdentityKey)) ⊢
    (((∃ₛ (cap' : Nat) (buf' : BitVec 64),
      ⌜dst.toNat + 24 ≤ 2 ^ 64 ∧ rcs.length ≤ cap' ∧
        cap' < 2 ^ 63 ∧ 104 * cap' < 2 ^ 63 ∧
        buf' ≠ 0#64 ∧ buf'.toNat % 8 = 0 ∧ buf'.toNat + 104 * cap' ≤ 2 ^ 64⌝ ∗
      ptsToU64 dst .full (BitVec.ofNat 64 cap') ∗
      ptsToU64 (dst + 8#64) .full buf' ∗
      ptsToU64 (dst + 16#64) .full (BitVec.ofNat 64 rcs.length) ∗
      (if cap' = 0 then emp else
        LibsignalBinary.Proofs.Protocol.DefsLayout.ProtoChainSliceOwn block buf' .full rcs ∗
        ptsToUninit (buf' + BitVec.ofNat 64 (104 * rcs.length)) (104 * (cap' - rcs.length)) ∗
        block buf' (104 * cap'))) ∗
      OptSenderChainAt (dst + 0x18#64) .full tr.ratchet.senderChain ∗
      ptsTo (dst + 0x80#64) .full (keyToBytes32 tr.ratchet.rootKey) ∗
      ptsToU64 (dst + 0xa0#64) .full (BitVec.ofNat 64 tr.ratchet.maxForwardJumps) ∗
      ptsToU32 (dst + 0xa8#64) .full tr.ratchet.previousCounter ∗
      ptsTo (dst + 0xac#64) .full pad) ∗
      RustVecU8Own block (dst + 0xb0#64) .full tr.pqrState ∗
      IdentityKeyAt (dst + 0xc8#64) .full tr.localIdentityKey ∗
      IdentityKeyAt (dst + 0xe8#64) .full tr.remoteIdentityKey) := by
    have hperm_out :
        (ptsToU64 dst .full (BitVec.ofNat 64 cap) ∗
          (if cap = 0 then emp else
            LibsignalBinary.Proofs.Protocol.DefsLayout.ProtoChainSliceOwn block buf .full rcs ∗
            ptsToUninit (buf + BitVec.ofNat 64 (104 * rcs.length)) (104 * (cap - rcs.length)) ∗
            block buf (104 * cap)) ∗
          (ptsToU64 (dst + 8#64) .full buf ∗
            ptsToU64 (dst + 16#64) .full (BitVec.ofNat 64 rcs.length) ∗
            OptSenderChainAt (dst + 0x18#64) .full tr.ratchet.senderChain ∗
            ptsTo (dst + 0x80#64) .full (keyToBytes32 tr.ratchet.rootKey) ∗
            ptsToU64 (dst + 0xa0#64) .full (BitVec.ofNat 64 tr.ratchet.maxForwardJumps) ∗
            ptsToU32 (dst + 0xa8#64) .full tr.ratchet.previousCounter ∗
            ptsTo (dst + 0xac#64) .full pad ∗
            RustVecU8Own block (dst + 0xb0#64) .full tr.pqrState ∗
            IdentityKeyAt (dst + 0xc8#64) .full tr.localIdentityKey ∗
            IdentityKeyAt (dst + 0xe8#64) .full tr.remoteIdentityKey)) ⊢
        (((ptsToU64 dst .full (BitVec.ofNat 64 cap) ∗
            ptsToU64 (dst + 8#64) .full buf ∗
            ptsToU64 (dst + 16#64) .full (BitVec.ofNat 64 rcs.length) ∗
            (if cap = 0 then emp else
              LibsignalBinary.Proofs.Protocol.DefsLayout.ProtoChainSliceOwn block buf .full rcs ∗
              ptsToUninit (buf + BitVec.ofNat 64 (104 * rcs.length)) (104 * (cap - rcs.length)) ∗
              block buf (104 * cap))) ∗
          OptSenderChainAt (dst + 0x18#64) .full tr.ratchet.senderChain ∗
          ptsTo (dst + 0x80#64) .full (keyToBytes32 tr.ratchet.rootKey) ∗
          ptsToU64 (dst + 0xa0#64) .full (BitVec.ofNat 64 tr.ratchet.maxForwardJumps) ∗
          ptsToU32 (dst + 0xa8#64) .full tr.ratchet.previousCounter ∗
          ptsTo (dst + 0xac#64) .full pad) ∗
          RustVecU8Own block (dst + 0xb0#64) .full tr.pqrState ∗
          IdentityKeyAt (dst + 0xc8#64) .full tr.localIdentityKey ∗
          IdentityKeyAt (dst + 0xe8#64) .full tr.remoteIdentityKey) := by sep_perm
    refine Entails.trans hperm_out (sepConj_mono_left _ (sepConj_mono_left _ ?_))
    refine Entails.trans ?_ (sepExists_intro _ cap)
    refine Entails.trans ?_ (sepExists_intro _ buf)
    rw [pure_eq_emp ⟨hdst24, hlen_le, hcap_lt, hmul, hbuf_al, hbuf_ne, hbuf_bnd⟩, emp_sepConj]
    exact Entails.rfl
  exact h2

private theorem b21_reassemble_32_local (bs : List (BitVec 8)) (h : bs.length = 32) :
    (bs.take 3) ++ (bs.drop 3).take 4 ++ (bs.drop 7).take 8 ++
      (bs.drop 15).take 8 ++ (bs.drop 23).take 8 ++ [bs.getD 31 0#8] = bs := by
  have h31 : [bs.getD 31 0#8] = (bs.drop 31).take 1 := by
    rw [List.take_one_drop_eq_of_lt_length (by omega)]
    simp [List.getD, List.getElem?_eq_getElem (by omega : 31 < bs.length)]
  rw [h31]
  simp only [← List.take_add, Nat.reduceAdd, List.take_of_length_le (Nat.le_of_eq h)]

private theorem b21_reassemble_32_remote (bs : List (BitVec 8)) (h : bs.length = 32) :
    (bs.take 4) ++ (bs.drop 4).take 2 ++ [bs.getD 6 0#8] ++
      (bs.drop 7).take 8 ++ (bs.drop 15).take 8 ++ (bs.drop 23).take 8 ++ [bs.getD 31 0#8] = bs := by
  have h6 : [bs.getD 6 0#8] = (bs.drop 6).take 1 := by
    rw [List.take_one_drop_eq_of_lt_length (by omega)]
    simp [List.getD, List.getElem?_eq_getElem (by omega : 6 < bs.length)]
  have h31 : [bs.getD 31 0#8] = (bs.drop 31).take 1 := by
    rw [List.take_one_drop_eq_of_lt_length (by omega)]
    simp [List.getD, List.getElem?_eq_getElem (by omega : 31 < bs.length)]
  rw [h6, h31]
  simp only [← List.take_add, Nat.reduceAdd, List.take_of_length_le (Nat.le_of_eq h)]

private theorem b21_reassemble_256 (bs : List (BitVec 8)) (h : bs.length = 256) :
    (bs.take 16) ++ (bs.drop 16).take 16 ++ (bs.drop 32).take 16 ++ (bs.drop 48).take 16 ++
      (bs.drop 64).take 16 ++ (bs.drop 80).take 16 ++ (bs.drop 96).take 16 ++ (bs.drop 112).take 16 ++
      (bs.drop 128).take 16 ++ (bs.drop 144).take 16 ++ (bs.drop 160).take 16 ++ (bs.drop 176).take 16 ++
      (bs.drop 192).take 16 ++ (bs.drop 208).take 16 ++ (bs.drop 224).take 16 ++ (bs.drop 240).take 16 = bs := by
  simp only [← List.take_add, Nat.reduceAdd, List.take_of_length_le (Nat.le_of_eq h)]

/-! ## 4. Stage 1 (`+0x000 → +0x6f8`: Identity Checks, `TripleRatchet`, `find_recv_ck`, `create_chain #1`) -/

set_option maxHeartbeats 1200000 in
/-- Stage 1 handoff: from entry `+0x000` of `bug21TryDecryptAtom`, steps through `local_ik`,
`remote_ik`, `is_same_account`, `TripleRatchet::from_session_state`, 264-byte relocation,
`find_receiver_chain_key` (`Ok(None)`), and `RootKey::create_chain #1` (`Ok(rk1Bs, recvCk)`),
delivering the exact state expected by Stage 2 at `+0x6f8`. -/
theorem bug21_td_stage1_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (abortPre : SepProp)
    (hpl : Bug21TryDecryptPlacement pl) (hctx : ctx ⊢ Bug21TryDecryptCtx pl)
    (pext : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (sretPtr statePtr senderPtr receiverPtr smPtr nextPtr : BitVec 64)
    (dqS dqR dqSm dqTape : Dfrac)
    (sd : ProtoSessionData) (sm : SignalMessage) (smAddrs : Option (List (BitVec 8)))
    (msgType : MessageType) (sessType : BitVec 64)
    (senderName : List (BitVec 8)) (senderDev32 : BitVec 32)
    (recipientName : List (BitVec 8)) (recipientDev32 : BitVec 32)
    (tape : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (rb0 : MachineRegs) (cap : Nat)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hcap0 : bug21TdStack m pops ≤ cap)
    (hpre_p :
      rb0.x0 = sretPtr ∧ rb0.x1 = statePtr ∧ rb0.x2 = senderPtr ∧ rb0.x3 = receiverPtr ∧
      rb0.x4 = smPtr ∧ rb0.x5.truncate 8 = messageTypeByte msgType ∧ rb0.x6 = sessType ∧
      sretPtr ≠ 0#64 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 48 ≤ 2 ^ 64 ∧
      statePtr ≠ 0#64 ∧ statePtr.toNat % 8 = 0 ∧
      senderPtr ≠ 0#64 ∧ senderPtr.toNat % 8 = 0 ∧
      receiverPtr ≠ 0#64 ∧ receiverPtr.toNat % 8 = 0 ∧
      smPtr ≠ 0#64 ∧ smPtr.toNat % 8 = 0 ∧
      smAddrs = sm.addresses ∧
      Bug21TryDecryptDom F pops sd sm msgType senderName recipientName tape ∧
      bug21TdPhys pops ≤ physAvail ∧ bug21TdSlots pops ≤ slotsAvail)
    (hk :
      let sp := rb0.sp - 0x5b0#64
      ∀ (rb1 : MachineRegs) (tr : TripleRatchet (List (BitVec 8))) (oldSc : SenderChain)
        (rk1Bs : List (BitVec 8)) (recvCk : ChainKey) (padRs4 : List (BitVec 8))
        (pa1 sa1 : Nat),
        rb1.sp = sp → rb1.x29 = sp + 0x550#64 →
        rb1.x22 = smPtr → rb1.x23 = sp + 0x2c0#64 →
        rb1.x24.truncate 8 = messageTypeByte msgType →
        rb1.x25 = sp + 0x190#64 → rb1.x26 = sp + 0x3c0#64 → rb1.x28 = sp + 0x38#64 →
        sp.toNat % 16 = 0 → sp.toNat + 0x5b0 ≤ 2 ^ 64 →
        pops.trExtract sd (evalIsSelfSend sd recipientName senderName) = .ok tr →
        tr.ratchet.receiverChains.length = 5 →
        tr.ratchet.senderChain = some oldSc →
        pops.createChainEval (keyToBytes32 tr.ratchet.rootKey)
          sm.senderRatchetKey oldSc.ratchetKey.privateKey = .ok (rk1Bs, recvCk) →
        rk1Bs.length = 32 → padRs4.length = 4 →
        physAvail - 2 * pops.callPhys ≤ pa1 → slotsAvail - 2 * pops.callSlots ≤ sa1 →
        Reaches onExit (pl.atomAddr bug21TryDecryptAtom.id + 0x6f8#64)
          (ctx ∗ regsOwn rb1 ∗ StackBelow sp (cap - 1456) ∗
            ptsToUninit sp 0x28 ∗
            ptsToU32 (sp + 0x28#64) .full sm.counter ∗
            ptsToUninit (sp + 0x2c#64) 4 ∗
            ptsToU64 (sp + 0x30#64) .full senderPtr ∗
            VecProtoChainOwn m.Block (sp + 0x38#64) .full
              (tr.ratchet.receiverChains.map .ofReceiverChain) ∗
            ptsToUninit (sp + 0x50#64) 0x64 ∗
            ptsToU32 (sp + 0xb4#64) .full oldSc.chainKey.index ∗
            ptsToUninit (sp + 0xb8#64) 32 ∗
            ptsToU64 (sp + 0xd8#64) .full (BitVec.ofNat 64 tr.ratchet.maxForwardJumps) ∗
            ptsToUninit (sp + 0xe0#64) 4 ∗
            ptsTo (sp + 0xe4#64) .full padRs4 ∗
            CreateChainResultOwn m.Block (sp + 0x190#64) .full (.ok (rk1Bs, recvCk)) ∗
            ptsToUninit (sp + 0x1d8#64) 0x378 ∗
            ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
            PublicKeyAt (smPtr + 0x38#64) dqSm sm.senderRatchetKey ∗
            CoinsState pl dqTape nextPtr tape ∗
            m.Heap pa1 sa1 ∗ abortPre)
          (fun _ => ⌜False⌝)) :
    Reaches onExit (pl.atomAddr bug21TryDecryptAtom.id)
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp cap ∗
        ptsToUninit sretPtr 48 ∗
        SessionStructureOwn m.Block statePtr .full sd ∗
        ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
        ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32 ∗
        SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗
        CoinsState pl dqTape nextPtr tape ∗
        CliHwStorageInv pl ∗
        m.Heap physAvail slotsAvail ∗
        abortPre)
      (fun _ => ⌜False⌝) := by
  rcases hpre_p with
    ⟨hx0, hx1, hx2, hx3, hx4, hx5, hx6,
     _, _, _, _, _, _, _, _, _, _, _, _,
     ⟨hloc_len, hrem_len, hrem_ne, _, _, ⟨localIk, hloc_ok⟩, ⟨remoteIk, hrem_ok⟩,
      hrcs_map, tr, htr_ok, hrc5, hfind_none, oldSc, hsc_some, rk1Bs, recvCk, hcc1_ok, _⟩,
     hphys, hslots⟩
  have hself_eq : evalIsSelfSend sd recipientName senderName =
      isSameAccountBool localIk recipientName remoteIk senderName := by
    unfold evalIsSelfSend
    rw [hloc_ok, hrem_ne]; simp only [Bool.false_eq_true, ↓reduceIte, hrem_ok]
  have hstack_ge : 1456 ≤ cap := by unfold bug21TdStack at hcap0; omega
  have hcap_1184 : 1184 ≤ cap - 1456 := by
    unfold bug21TdStack at hcap0; simp only [Nat.max_def] at hcap0; split_ifs at hcap0 <;> omega
  have hcap_call : pops.callStack ≤ cap - 1456 := by
    unfold bug21TdStack at hcap0; simp only [Nat.max_def] at hcap0; split_ifs at hcap0 <;> omega
  have hpa_call : pops.callPhys ≤ physAvail := by unfold bug21TdPhys at hphys; omega
  have hsa_call : pops.callSlots ≤ slotsAvail := by unfold bug21TdSlots at hslots; omega
  have hpc0 : pl.atomAddr bug21TryDecryptAtom.id = pl.atomAddr bug21TryDecryptAtom.id + 0#64 := by
    bv_omega
  rw [hpc0]
  -- Window 1: b21Win0000Atom (+0x000..+0x0ac)
  refine reaches_with_b21Sub b21Win0000Atom 0x0 0x0 hpl hctx b21Win0000Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hcode0 hven0 => ?_
  have _ := hcode0
  have _ := hven0 b21Win0000Atom.id 0x50
  have _ := hven0 b21Win0000Atom.id 0x9c
  set sp : BitVec 64 := rb0.sp - 0x5b0#64
  have hrb0 : regsOwn rb0 = regsOwn { rb0 with
      x0 := sretPtr, x1 := statePtr, x2 := senderPtr,
      x3 := receiverPtr, x4 := smPtr, x6 := sessType } :=
    congrArg regsOwn (by cases rb0; subst hx0 hx1 hx2 hx3 hx4 hx6; rfl)
  rw [hrb0]
  sym_stack_alloc 96
  sym_steps to 0x1c
  sym_stack_alloc 1360
  sym_steps to 0x20
  have hlo : 1456 ≤ rb0.sp.toNat := by bv_omega
  have hsp_al : sp.toNat % 16 = 0 := by
    rw [show sp = rb0.sp - 1456#64 from rfl, BitVec.toNat_sub_of_le (by simp [BitVec.le_def]; omega)]
    simp only [show (1456#64 : BitVec 64).toNat = 1456 from rfl]; omega
  have hsp_bnd : sp.toNat + 0x5b0 ≤ 2 ^ 64 := by
    have hhi : rb0.sp.toNat < 2 ^ 64 := rb0.sp.isLt
    rw [show sp = rb0.sp - 1456#64 from rfl, BitVec.toNat_sub_of_le (by simp [BitVec.le_def]; omega)]
    simp only [show (1456#64 : BitVec 64).toNat = 1456 from rfl]; omega
  have hsp_off : ∀ (off len : Nat), 0 < len ∧ off + len ≤ 0x5b0 →
      (sp + BitVec.ofNat 64 off).toNat + len ≤ 2 ^ 64 := by
    intro off len ⟨hpos, hle⟩
    have hoff_lt : off < 2 ^ 64 := by omega
    have hsum_lt : sp.toNat + off < 2 ^ 64 := by omega
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hoff_lt,
      Nat.mod_eq_of_lt hsum_lt]; omega
  have hsp_al8 : ∀ (off : Nat), off % 8 = 0 → off < 0x5b0 →
      (sp + BitVec.ofNat 64 off).toNat % 8 = 0 := by
    intro off h8 hle
    have hoff_lt : off < 2 ^ 64 := by omega
    have hsum_lt : sp.toNat + off < 2 ^ 64 := by omega
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hoff_lt,
      Nat.mod_eq_of_lt hsum_lt]; omega
  have hsp_rew : (rb0.sp - 96#64) - 0x550#64 = sp := by dsimp [sp]; bv_omega
  have hfp_rew : rb0.sp - 96#64 = sp + 0x550#64 := by dsimp [sp]; bv_omega
  have hframe_seg := ptsToUninit_eq_segments (base := sp)
    [0x30, 8, 0x158, 56, 0x138, 32, 0x140, 16, 0xe0] (by decide)
  dsimp only [UninitSegments, listNatSum] at hframe_seg
  simp only [Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd] at hframe_seg
  rw [hsp_rew, hfp_rew, show cap - 96 - 1360 = cap - 1456 by omega, hframe_seg]
  sym_steps to 0x50
  -- Call 1: SessionState::local_identity_key
  have _ := hsp_al8 0x190 (by decide) (by omega)
  have _ := hsp_off 0x190 56 (by omega)
  have _ := hsp_off 0x190 72 (by omega)
  have _ := hsp_off 0x190 40 (by omega)
  have _ := hsp_off 0x190 264 (by omega)
  sym_call (liftB21SymOk b21Win0000Atom 0x0
    (pext.session_state_local_ik_ok (sp + 0x190#64) statePtr .full sd))
  rw [hloc_ok]; dsimp only [LocalIkResultOwn, IdentityKeyAt, PublicKeyAt]
  sym_open_inv as ⟨pad23, _, hpad23, _⟩
  sym_steps to 0x78
  -- Split [sp+0x300..0x304) into 3 B + 1 B so overlapping `stur w9, [x23, #0x43]` (`sp+0x303`) is disjoint.
  have hlik_len : localIk.publicKey.bytes.toList.length = 32 := localIk.publicKey.bytes.toList_length
  rw [b21_word_of_readSlice_32 hlik_len 0 (by omega)]
  have hsplit300 : ptsTo (sp + 0x300#64) .full ((localIk.publicKey.bytes.toList.drop 0).take 4) =
      (ptsTo (sp + 0x300#64) .full (localIk.publicKey.bytes.toList.take 3) ∗
       ptsTo (sp + 0x303#64) .full (((localIk.publicKey.bytes.toList.drop 0).take 4).drop 3)) := by
    rw [b21_ptsTo_split2 (n := 3) (by simp [hlik_len]) (by simp [hlik_len])]
    simp only [List.drop_zero, List.take_take, show min 3 4 = 3 from rfl, BitVec.add_assoc, BitVec.reduceAdd]
  rw [hsplit300]
  refine LibsignalBinary.Proofs.Cli.RatchetDrop1.reaches_forget_ptsTo (sp + 0x303#64) 1
    (by sep_frame; exact Entails.rfl) (by simp [hlik_len]) ?_
  refine reaches_merge_uninit (sp + 0x303#64) 1 28 (by decide)
    (by rw [show (sp + 0x303#64) + 1#64 = sp + 0x304#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  sym_steps to 0x9c
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  -- Pack `IdentityKeyAt (sp + 0x300#64) .full localIk`
  rw [b21_word64_readSlice_sub hlik_len (off := 15) (w := 16) (sub := 0) (by omega) (by omega),
      b21_word64_readSlice_sub hlik_len (off := 15) (w := 16) (sub := 8) (by omega) (by omega),
      show 15 + 0 = 15 from rfl, show 15 + 8 = 23 from rfl,
      b21_byte_of_readSlice_1 hlik_len (off := 31) (by omega),
      b21_word_of_readSlice_32 hlik_len 3 (by omega),
      b21_word_of_readSlice_64 hlik_len (off := 7) (by omega),
      b21_word_of_readSlice_64 hlik_len (off := 15) (by omega),
      b21_word_of_readSlice_64 hlik_len (off := 23) (by omega)]
  have hjoin_lik :
      (ptsTo (sp + 0x300#64) .full (localIk.publicKey.bytes.toList.take 3) ∗
       ptsTo (sp + 0x303#64) .full ((localIk.publicKey.bytes.toList.drop 3).take 4) ∗
       ptsTo (sp + 0x307#64) .full ((localIk.publicKey.bytes.toList.drop 7).take 8) ∗
       ptsTo (sp + 0x30f#64) .full ((localIk.publicKey.bytes.toList.drop 15).take 8) ∗
       ptsTo (sp + 0x317#64) .full ((localIk.publicKey.bytes.toList.drop 23).take 8) ∗
       ptsTo (sp + 0x31f#64) .full [localIk.publicKey.bytes.toList.getD 31 0#8]) ⊢
      IdentityKeyAt (sp + 0x300#64) .full localIk := by
    have h1 := b21_ptsTo_join (p := sp + 0x300#64) (q := sp + 0x303#64) (dq := .full)
      (a := localIk.publicKey.bytes.toList.take 3)
      (b := (localIk.publicKey.bytes.toList.drop 3).take 4)
      (by simp [hlik_len]; try bv_omega) (by simp [hlik_len])
    have h2 := b21_ptsTo_join (p := sp + 0x300#64) (q := sp + 0x307#64) (dq := .full)
      (a := localIk.publicKey.bytes.toList.take 3 ++ (localIk.publicKey.bytes.toList.drop 3).take 4)
      (b := (localIk.publicKey.bytes.toList.drop 7).take 8)
      (by simp [hlik_len]; try bv_omega) (by simp [hlik_len])
    have h3 := b21_ptsTo_join (p := sp + 0x300#64) (q := sp + 0x30f#64) (dq := .full)
      (a := localIk.publicKey.bytes.toList.take 3 ++ (localIk.publicKey.bytes.toList.drop 3).take 4 ++
            (localIk.publicKey.bytes.toList.drop 7).take 8)
      (b := (localIk.publicKey.bytes.toList.drop 15).take 8)
      (by simp [hlik_len]; try bv_omega) (by simp [hlik_len])
    have h4 := b21_ptsTo_join (p := sp + 0x300#64) (q := sp + 0x317#64) (dq := .full)
      (a := localIk.publicKey.bytes.toList.take 3 ++ (localIk.publicKey.bytes.toList.drop 3).take 4 ++
            (localIk.publicKey.bytes.toList.drop 7).take 8 ++ (localIk.publicKey.bytes.toList.drop 15).take 8)
      (b := (localIk.publicKey.bytes.toList.drop 23).take 8)
      (by simp [hlik_len]; try bv_omega) (by simp [hlik_len])
    have h5 := b21_ptsTo_join (p := sp + 0x300#64) (q := sp + 0x31f#64) (dq := .full)
      (a := localIk.publicKey.bytes.toList.take 3 ++ (localIk.publicKey.bytes.toList.drop 3).take 4 ++
            (localIk.publicKey.bytes.toList.drop 7).take 8 ++ (localIk.publicKey.bytes.toList.drop 15).take 8 ++
            (localIk.publicKey.bytes.toList.drop 23).take 8)
      (b := [localIk.publicKey.bytes.toList.getD 31 0#8])
      (by simp [hlik_len]; try bv_omega) (by simp [hlik_len])
    refine Entails.trans (by sep_perm) ?_
    rw [← sepConj_assoc, h1, ← sepConj_assoc, h2, ← sepConj_assoc, h3, ← sepConj_assoc, h4, h5,
        b21_reassemble_32_local _ hlik_len]
    dsimp only [IdentityKeyAt, PublicKeyAt]
    rw [pure_eq_emp (hsp_off 0x300 32 (by omega)), emp_sepConj]; exact Entails.rfl
  refine Reaches.mono_pre (Entails.trans (by sep_frame; exact Entails.rfl)
    (sepConj_mono_left _ hjoin_lik)) ?_
  -- Reclaim [sp+0x190..0x1c8) (56 B) for `remote_identity_key`
  refine reaches_forget_ptsTo (sp + 0x190#64) [0#8] 1 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo (sp + 0x191#64) localIk.publicKey.bytes.toList 32 hlik_len
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo (sp + 0x1b1#64) pad23 23 hpad23 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (sp + 0x190#64) 1 32 (by decide)
    (by rw [show (sp + 0x190#64) + 1#64 = sp + 0x191#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (sp + 0x190#64) 33 23 (by decide)
    (by rw [show (sp + 0x190#64) + 33#64 = sp + 0x1b1#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  -- Also reclaim dead spill [sp+0x460..0x470)
  refine LibsignalBinary.Proofs.Cli.RatchetDrop1.reaches_forget_ptsTo (sp + 0x460#64) 8
    (by sep_frame; exact Entails.rfl) (by simp [hlik_len]) ?_
  refine LibsignalBinary.Proofs.Cli.RatchetDrop1.reaches_forget_ptsTo (sp + 0x468#64) 1
    (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_merge_uninit (sp + 0x460#64) 8 1 (by decide)
    (by rw [show (sp + 0x460#64) + 8#64 = sp + 0x468#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (sp + 0x460#64) 9 7 (by decide)
    (by rw [show (sp + 0x460#64) + 9#64 = sp + 0x469#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  -- Call 2: SessionState::remote_identity_key
  sym_call (liftB21SymOk b21Win0000Atom 0x0
    (pext.session_state_remote_ik_ok (sp + 0x190#64) statePtr .full sd))
  rw [hrem_ok]; simp only [Except.map]
  dsimp only [RemoteIkResultOwn, IdentityKeyAt, PublicKeyAt]
  sym_open_inv as ⟨pad22, _, hpad22, _⟩
  sym_steps
  -- Exit Window 1 at +0x160 (`b.ne` taken since tag 0 ≠ 1)
  refine reaches_exit_b21Sub b21Win0000Atom 0x0 0x160#64 ?_
  -- Window 2: b21Win0160Atom (+0x160..+0x1e0)
  refine reaches_with_b21Sub b21Win0160Atom 0x160 0x0 hpl hctx b21Win0160Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hcode1 hven1 => ?_
  have _ := hcode1
  have _ := hven1 b21Win0160Atom.id 0x7c
  -- Carve [sp+0x2d0..0x2d6) and [sp+0x3c0..0x3c9) out of [sp+0x1c8..0x300) and [sp+0x320..0x460)
  have hseg1c8 := ptsToUninit_eq_segments (base := sp + 0x1c8#64) [0x108, 6, 0x2a] (by decide)
  dsimp only [UninitSegments, listNatSum] at hseg1c8
  simp only [Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd] at hseg1c8
  have hseg320 := ptsToUninit_eq_segments (base := sp + 0x320#64) [0xa0, 9, 0x97] (by decide)
  dsimp only [UninitSegments, listNatSum] at hseg320
  simp only [Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd] at hseg320
  rw [hseg1c8, hseg320]
  sym_steps to 0x30
  -- Reclaim `RemoteIkResultOwn` [sp+0x190..0x1c8) (56 B) so +0x194/+0x19c can reuse sp+0x190..0x199!
  have hrik_len : remoteIk.publicKey.bytes.toList.length = 32 := remoteIk.publicKey.bytes.toList_length
  refine reaches_forget_ptsTo (sp + 0x190#64) [0#8] 1 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo (sp + 0x191#64) [1#8] 1 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo (sp + 0x192#64) remoteIk.publicKey.bytes.toList 32 hrik_len
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo (sp + 0x1b2#64) pad22 22 hpad22 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (sp + 0x190#64) 1 1 (by decide)
    (by rw [show (sp + 0x190#64) + 1#64 = sp + 0x191#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (sp + 0x190#64) 2 32 (by decide)
    (by rw [show (sp + 0x190#64) + 2#64 = sp + 0x192#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (sp + 0x190#64) 34 22 (by decide)
    (by rw [show (sp + 0x190#64) + 34#64 = sp + 0x1b2#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  sym_steps to 0x40
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hr0_4 := b21_word_of_readSlice_32 hrik_len 0 (by omega)
  have hr4_6 := b21_word_of_readSlice_16 hrik_len (off := 4) (by omega)
  have hr23_31 := b21_word_of_readSlice_64 hrik_len (off := 23) (by omega)
  rw [b21_word64_readSlice_sub hrik_len (off := 6) (w := 16) (sub := 0) (by omega) (by omega),
      b21_word64_readSlice_sub hrik_len (off := 6) (w := 16) (sub := 8) (by omega) (by omega),
      show 6 + 0 = 6 from rfl, show 6 + 8 = 14 from rfl,
      b21_readSlice_1_getD hrik_len (off := 22) (by omega),
      b21_byte_of_readSlice_1 hrik_len (off := 31) (by omega),
      b21_trunc16_zext64, hr0_4, hr4_6, hr23_31]
  -- Join [sp+0x190..0x198) (remoteIk[6..14]) and [sp+0x198..0x199) (remoteIk[14]) for `ldur x11, [x20, #0x51]`!
  have hr6_14 : leBytes64 (word64OfBytesLE (AtomSep.Pure.readSlice remoteIk.publicKey.bytes.toList 6 8) 0) =
      (remoteIk.publicKey.bytes.toList.drop 6).take 8 :=
    b21_word_of_readSlice_64 hrik_len (off := 6) (by omega)
  have hr14_len : (AtomSep.Pure.readSlice remoteIk.publicKey.bytes.toList 14 8).length = 8 := by
    simp [AtomSep.Pure.readSlice, hrik_len]
  have hr14_b0 : (word64OfBytesLE (AtomSep.Pure.readSlice remoteIk.publicKey.bytes.toList 14 8) 0).truncate 8 =
      remoteIk.publicKey.bytes.toList.getD 14 0#8 := by
    rw [b21_word64_trunc8 hr14_len]; simp [AtomSep.Pure.readSlice, List.getD, hrik_len]
  rw [hr6_14, hr14_b0]
  have hjoin_190 :
      (ptsTo (sp + 0x190#64) .full ((remoteIk.publicKey.bytes.toList.drop 6).take 8) ∗
       ptsTo (sp + 0x198#64) .full [remoteIk.publicKey.bytes.toList.getD 14 0#8]) =
      ptsTo (sp + 0x190#64) .full ((remoteIk.publicKey.bytes.toList.drop 6).take 9) := by
    rw [b21_ptsTo_join (by simp [hrik_len]; try bv_omega) (by simp [hrik_len])]
    congr 1; apply List.ext_getElem (by simp [hrik_len])
    intro i hi1 hi2
    simp only [List.getElem_append, List.length_take, List.length_drop, hrik_len,
      List.getElem_take, List.getElem_drop, List.getElem_singleton]
    by_cases h8 : i < 8
    · simp [h8]
    · have hi8 : i = 8 := by simp [hrik_len] at hi2; omega
      subst hi8
      simp [List.getD]
  refine Reaches.mono_pre (Entails.trans (by sep_frame; exact Entails.rfl)
    (sepConj_mono_left _ (Entails.of_eq hjoin_190))) ?_
  sym_steps to 0x7c
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  -- Pack `IdentityKeyAt (sp + 0x38#64) .full remoteIk`
  have hr4_6_re : leBytes16 (BitVec.truncate 16 (BitVec.zeroExtend 64
      (word16OfBytesLE ((remoteIk.publicKey.bytes.toList.drop 4).take 2) 0))) =
      (remoteIk.publicKey.bytes.toList.drop 4).take 2 := by
    rw [b21_trunc16_zext64, b21_leBytes16_word16 (by simp [hrik_len])]
  have hr23_31_re : leBytes64 (word64OfBytesLE
      ((remoteIk.publicKey.bytes.toList.drop 23).take 8) 0) =
      (remoteIk.publicKey.bytes.toList.drop 23).take 8 := by
    rw [b21_leBytes64_word64 (by simp [hrik_len])]
  have hr6_b : (word64OfBytesLE (AtomSep.Pure.readSlice remoteIk.publicKey.bytes.toList 6 8) 0).truncate 8 =
      remoteIk.publicKey.bytes.toList.getD 6 0#8 := by
    rw [b21_word64_trunc8 (by simp [AtomSep.Pure.readSlice, hrik_len])]
    simp [AtomSep.Pure.readSlice, List.getD, hrik_len]
  have hr7_15 : leBytes64 (word64OfBytesLE (AtomSep.Pure.readSlice ((remoteIk.publicKey.bytes.toList.drop 6).take 9) 1 8) 0) =
      (remoteIk.publicKey.bytes.toList.drop 7).take 8 := by
    rw [b21_word_of_readSlice_64 (n := 9) (by simp [hrik_len]) (off := 1) (by omega)]
    apply List.ext_getElem (by simp [hrik_len])
    intro i hi1 hi2; simp only [List.getElem_take, List.getElem_drop]; congr 1; omega
  have hr15_23 : leBytes64 (BitVec.truncate 64
      ((BitVec.zeroExtend 64 (remoteIk.publicKey.bytes.toList.getD 22 0#8) ++
        word64OfBytesLE (AtomSep.Pure.readSlice remoteIk.publicKey.bytes.toList 14 8) 0) >>> 8)) =
      (remoteIk.publicKey.bytes.toList.drop 15).take 8 := by
    rw [b21_extr64_8_bytes hr14_len, b21_leBytes64_word64 (by simp [hr14_len])]
    apply List.ext_getElem (by simp [AtomSep.Pure.readSlice, hrik_len])
    intro i hi1 hi2
    simp only [List.getElem_append, List.length_drop, List.getElem_drop,
      List.getElem_take, List.getElem_singleton, AtomSep.Pure.readSlice]
    by_cases h7 : i < 7
    · simp only [show i < (List.take 8 (List.drop 14 remoteIk.publicKey.bytes.toList)).length - 1 by simp [hrik_len]; omega,
        ↓reduceDIte]; congr 1; omega
    · have hi7 : i = 7 := by simp [hrik_len] at hi2; omega
      subst hi7
      simp [hrik_len, List.getD]
  rw [hr0_4, hr4_6_re, hr6_b, hr7_15, hr15_23, hr23_31_re, b21_trunc8_zext64]
  have hjoin_rik :
      (ptsTo (sp + 0x38#64) .full ((remoteIk.publicKey.bytes.toList.drop 0).take 4) ∗
       ptsTo (sp + 0x3c#64) .full ((remoteIk.publicKey.bytes.toList.drop 4).take 2) ∗
       ptsTo (sp + 0x3e#64) .full [remoteIk.publicKey.bytes.toList.getD 6 0#8] ∗
       ptsTo (sp + 0x3f#64) .full ((remoteIk.publicKey.bytes.toList.drop 7).take 8) ∗
       ptsTo (sp + 0x47#64) .full ((remoteIk.publicKey.bytes.toList.drop 15).take 8) ∗
       ptsTo (sp + 0x4f#64) .full ((remoteIk.publicKey.bytes.toList.drop 23).take 8) ∗
       ptsTo (sp + 0x57#64) .full [remoteIk.publicKey.bytes.toList.getD 31 0#8]) ⊢
      IdentityKeyAt (sp + 0x38#64) .full remoteIk := by
    simp only [List.drop_zero]
    have h1 := b21_ptsTo_join (p := sp + 0x38#64) (q := sp + 0x3c#64) (dq := .full)
      (a := remoteIk.publicKey.bytes.toList.take 4)
      (b := (remoteIk.publicKey.bytes.toList.drop 4).take 2)
      (by simp [hrik_len]; try bv_omega) (by simp [hrik_len])
    have h2 := b21_ptsTo_join (p := sp + 0x38#64) (q := sp + 0x3e#64) (dq := .full)
      (a := remoteIk.publicKey.bytes.toList.take 4 ++ (remoteIk.publicKey.bytes.toList.drop 4).take 2)
      (b := [remoteIk.publicKey.bytes.toList.getD 6 0#8])
      (by simp [hrik_len]; try bv_omega) (by simp [hrik_len])
    have h3 := b21_ptsTo_join (p := sp + 0x38#64) (q := sp + 0x3f#64) (dq := .full)
      (a := remoteIk.publicKey.bytes.toList.take 4 ++ (remoteIk.publicKey.bytes.toList.drop 4).take 2 ++
            [remoteIk.publicKey.bytes.toList.getD 6 0#8])
      (b := (remoteIk.publicKey.bytes.toList.drop 7).take 8)
      (by simp [hrik_len]; try bv_omega) (by simp [hrik_len])
    have h4 := b21_ptsTo_join (p := sp + 0x38#64) (q := sp + 0x47#64) (dq := .full)
      (a := remoteIk.publicKey.bytes.toList.take 4 ++ (remoteIk.publicKey.bytes.toList.drop 4).take 2 ++
            [remoteIk.publicKey.bytes.toList.getD 6 0#8] ++ (remoteIk.publicKey.bytes.toList.drop 7).take 8)
      (b := (remoteIk.publicKey.bytes.toList.drop 15).take 8)
      (by simp [hrik_len]; try bv_omega) (by simp [hrik_len])
    have h5 := b21_ptsTo_join (p := sp + 0x38#64) (q := sp + 0x4f#64) (dq := .full)
      (a := remoteIk.publicKey.bytes.toList.take 4 ++ (remoteIk.publicKey.bytes.toList.drop 4).take 2 ++
            [remoteIk.publicKey.bytes.toList.getD 6 0#8] ++ (remoteIk.publicKey.bytes.toList.drop 7).take 8 ++
            (remoteIk.publicKey.bytes.toList.drop 15).take 8)
      (b := (remoteIk.publicKey.bytes.toList.drop 23).take 8)
      (by simp [hrik_len]; try bv_omega) (by simp [hrik_len])
    have h6 := b21_ptsTo_join (p := sp + 0x38#64) (q := sp + 0x57#64) (dq := .full)
      (a := remoteIk.publicKey.bytes.toList.take 4 ++ (remoteIk.publicKey.bytes.toList.drop 4).take 2 ++
            [remoteIk.publicKey.bytes.toList.getD 6 0#8] ++ (remoteIk.publicKey.bytes.toList.drop 7).take 8 ++
            (remoteIk.publicKey.bytes.toList.drop 15).take 8 ++ (remoteIk.publicKey.bytes.toList.drop 23).take 8)
      (b := [remoteIk.publicKey.bytes.toList.getD 31 0#8])
      (by simp [hrik_len]; try bv_omega) (by simp [hrik_len])
    refine Entails.trans (by sep_perm) ?_
    rw [← sepConj_assoc, h1, ← sepConj_assoc, h2, ← sepConj_assoc, h3, ← sepConj_assoc, h4,
        ← sepConj_assoc, h5, h6, b21_reassemble_32_remote _ hrik_len]
    dsimp only [IdentityKeyAt, PublicKeyAt]
    rw [pure_eq_emp (hsp_off 0x38 32 (by omega)), emp_sepConj]; exact Entails.rfl
  refine Reaches.mono_pre (Entails.trans (by sep_frame; exact Entails.rfl)
    (sepConj_mono_left _ hjoin_rik)) ?_
  have hpack_lik :
      ptsTo (sp + 0x300#64) .full localIk.publicKey.bytes.toList ⊢
      IdentityKeyAt (sp + 0x300#64) .full localIk := by
    dsimp only [IdentityKeyAt, PublicKeyAt]
    rw [pure_eq_emp (hsp_off 0x300 32 (by omega)), emp_sepConj]; exact Entails.rfl
  refine Reaches.mono_pre (Entails.trans (by sep_frame; exact Entails.rfl)
    (sepConj_mono_left _ hpack_lik)) ?_
  -- Call 3: IdentityKey::is_same_account
  sym_call (liftB21SymOk b21Win0160Atom 0x160
    (pext.identity_key_same_account_ok (sp + 0x300#64) receiverPtr (sp + 0x38#64) senderPtr
      .full dqR .full dqS localIk recipientName recipientDev32 remoteIk senderName senderDev32))
  -- Fall through Window 2 at +0x1e0
  refine reaches_exit_b21Sub b21Win0160Atom 0x160 0x1e0#64 ?_
  -- Reclaim [sp+0x38..0x140) (264 B), [sp+0x190..0x298) (264 B), [sp+0x300..0x330) (48 B),
  -- [sp+0x2d0..0x2d6), [sp+0x3c0..0x3c9) back to clean uninit blocks!
  dsimp only [IdentityKeyAt, PublicKeyAt]
  sym_open_inv as ⟨hret_same, _, _⟩
  refine reaches_forget_ptsTo (sp + 0x38#64) remoteIk.publicKey.bytes.toList 32 hrik_len
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (sp + 0x38#64) 32 0x138 (by decide)
    (by rw [show (sp + 0x38#64) + 32#64 = sp + 0x58#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo (sp + 0x190#64) ((remoteIk.publicKey.bytes.toList.drop 6).take 9) 9
    (by simp [hrik_len]) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (sp + 0x190#64) 9 47 (by decide)
    (by rw [show (sp + 0x190#64) + 9#64 = sp + 0x199#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (sp + 0x190#64) 56 0x108 (by decide)
    (by rw [show (sp + 0x190#64) + 56#64 = sp + 0x1c8#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine LibsignalBinary.Proofs.Cli.RatchetDrop1.reaches_forget_ptsTo (sp + 0x2d0#64) 4
    (by sep_frame; exact Entails.rfl) (by simp [hrik_len]) ?_
  refine LibsignalBinary.Proofs.Cli.RatchetDrop1.reaches_forget_ptsTo (sp + 0x2d4#64) 2
    (by sep_frame; exact Entails.rfl) (by simp [hrik_len]) ?_
  refine reaches_merge_uninit (sp + 0x2d0#64) 4 2 (by decide)
    (by rw [show (sp + 0x2d0#64) + 4#64 = sp + 0x2d4#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (sp + 0x2d0#64) 6 0x2a (by decide)
    (by rw [show (sp + 0x2d0#64) + 6#64 = sp + 0x2d6#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo (sp + 0x300#64) localIk.publicKey.bytes.toList 32 hlik_len
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (sp + 0x300#64) 32 0xa0 (by decide)
    (by rw [show (sp + 0x300#64) + 32#64 = sp + 0x320#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine LibsignalBinary.Proofs.Cli.RatchetDrop1.reaches_forget_ptsTo (sp + 0x3c0#64) 8
    (by sep_frame; exact Entails.rfl) (by simp [hrik_len]) ?_
  refine LibsignalBinary.Proofs.Cli.RatchetDrop1.reaches_forget_ptsTo (sp + 0x3c8#64) 1
    (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_merge_uninit (sp + 0x3c0#64) 8 1 (by decide)
    (by rw [show (sp + 0x3c0#64) + 8#64 = sp + 0x3c8#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (sp + 0x3c0#64) 9 0x97 (by decide)
    (by rw [show (sp + 0x3c0#64) + 9#64 = sp + 0x3c9#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  -- Carve clean regions for Window 3:
  -- [sp+0x190..0x2d0) (0x140 = 320 B) -> [264, 56] (`sp+0x190..0x298` = 264 B sret; `sp+0x298..0x2d0` = 56 B scratch)
  -- [sp+0x038..0x190) (0x158 = 344 B) -> [264, 80] (`sp+0x038..0x140` = 264 B TR; `sp+0x140..0x190` = 80 B)
  -- [sp+0x000..0x030) -> [8, 0x20, 4, 4] (already `[0x00..0x08)` is `0#64` + `[0x08..0x30)` is 40 B uninit)
  have hseg190 := ptsToUninit_eq_segments (base := sp + 0x190#64) [264, 56] (by decide)
  dsimp only [UninitSegments, listNatSum] at hseg190
  simp only [Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd] at hseg190
  have hseg038 := ptsToUninit_eq_segments (base := sp + 0x38#64) [264, 80] (by decide)
  dsimp only [UninitSegments, listNatSum] at hseg038
  simp only [Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd] at hseg038
  rw [hseg190, hseg038]
  -- Window 3: b21Win01e0Atom (+0x1e0..+0x2b8)
  refine reaches_with_b21Sub b21Win01e0Atom 0x1e0 0x0 hpl hctx b21Win01e0Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hcode2 hven2 => ?_
  have _ := hcode2
  have _ := hven2 b21Win01e0Atom.id 0xc
  have _ := hven2 b21Win01e0Atom.id 0xc8
  sym_steps to 0xc
  -- Call 4: TripleRatchet::from_session_state
  rw [hret_same]
  have hself_nz :
      (BitVec.truncate 32
          (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
           BitVec.zeroExtend 64 (BitVec.truncate 32
             (if isSameAccountBool localIk recipientName remoteIk senderName then 1#64 else 0#64))) != 0#32) =
      evalIsSelfSend sd recipientName senderName := by
    rw [hself_eq]; cases isSameAccountBool localIk recipientName remoteIk senderName <;> decide
  sym_call (liftB21SymOk b21Win01e0Atom 0x1e0
    (pext.tr_from_session_ok (sp + 0x190#64) statePtr sd (evalIsSelfSend sd recipientName senderName)
      physAvail slotsAvail (fun _ => hrcs_map)))
  sym_open_inv as ⟨pa0, sa0, hpa0, hsa0⟩
  rw [← hself_eq, htr_ok]
  dsimp only [LibsignalBinary.Proofs.Protocol.DefsLayout.TripleRatchetResultOwn]
  -- Relocate `TripleRatchetOwn` from `sp + 0x190` to `sp + 0x38`
  refine Reaches.mono_pre (Entails.trans (by sep_frame; exact Entails.rfl)
    (sepConj_mono_left _ (reloc_tripleRatchet_split8 m.Block tr (sp + 0x190#64) (sp + 0x38#64)
      (hsp_off 0x38 264 (by omega))))) ?_
  sym_open_inv as ⟨rcCap0, tail256, hrcCap0_lt, htail256_len⟩
  -- Open `SignalMessageOwn` to expose `sm.counter` at `smPtr + 0x68` and `PublicKeyAt (smPtr + 0x38)`
  dsimp only [SignalMessageOwn]
  sym_open_inv as ⟨_smPad, _, _⟩
  simp only [Nat.reduceAdd]
  have hcmn_ne : (BitVec.ofNat 64 rcCap0 + 1#64 == 0#64) = false := by
    rw [beq_eq_false_iff_ne]
    intro h
    have h1 := congrArg BitVec.toNat h
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show (1#64 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1
    simp at h1
  sym_steps to 0x2c
  have hq : ∀ off : Nat, off + 16 ≤ 256 →
      leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice tail256 off 16) 0) =
        (tail256.drop off).take 16 :=
    fun off h16 => b21_word_of_readSlice_128 htail256_len h16
  have ht0_32 : (tail256.drop 0).take 16 ++ (tail256.drop 16).take 16 = tail256.take 32 := by
    simp only [List.drop_zero, ← List.take_add, Nat.reduceAdd]
  rw [hq 0 (by omega), hq 16 (by omega), hq 32 (by omega), ht0_32]
  sym_steps to 0xc8
  -- Reassemble `ptsTo (sp + 0x40#64) .full tail256` from the 4 `stp` (32 B) + 8 `stur` (16 B) stores and apply wand!
  have hq32 : leBytes128 (word128OfBytesLE (tail256.take 32) 0) ++
      leBytes128 (word128OfBytesLE (tail256.take 32) 16) = tail256.take 32 := by
    have hlen : (tail256.take 32).length = 32 := by simp [htail256_len]
    simpa [AtomSep.Pure.readSlice, List.take_of_length_le (Nat.le_of_eq hlen)] using b21_ldp_stp_q_32 hlen
  rw [hq32,
      b21_leBytes128_word128 (by simp [htail256_len]),
      hq 48 (by omega), hq 64 (by omega), hq 80 (by omega), hq 96 (by omega),
      hq 112 (by omega), hq 128 (by omega), hq 144 (by omega), hq 160 (by omega),
      hq 176 (by omega), hq 192 (by omega), hq 208 (by omega), hq 224 (by omega),
      hq 240 (by omega)]
  have hjoin_tr :
      (ptsTo (sp + 0x40#64) .full (tail256.take 32) ∗
       ptsTo (sp + 0x60#64) .full ((tail256.drop 32).take 16 ++ (tail256.drop 48).take 16) ∗
       ptsTo (sp + 0x80#64) .full ((tail256.drop 64).take 16 ++ (tail256.drop 80).take 16) ∗
       ptsTo (sp + 0xa0#64) .full ((tail256.drop 96).take 16 ++ (tail256.drop 112).take 16) ∗
       ptsTo (sp + 0xc0#64) .full ((tail256.drop 128).take 16) ∗
       ptsTo (sp + 0xd0#64) .full ((tail256.drop 144).take 16) ∗
       ptsTo (sp + 0xe0#64) .full ((tail256.drop 160).take 16) ∗
       ptsTo (sp + 0xf0#64) .full ((tail256.drop 176).take 16) ∗
       ptsTo (sp + 0x100#64) .full ((tail256.drop 192).take 16) ∗
       ptsTo (sp + 0x110#64) .full ((tail256.drop 208).take 16) ∗
       ptsTo (sp + 0x120#64) .full ((tail256.drop 224).take 16) ∗
       ptsTo (sp + 0x130#64) .full ((tail256.drop 240).take 16)) =
      ptsTo (sp + 0x40#64) .full tail256 := by
    have step32 : ∀ (k : Nat) (acc : List (BitVec 8)), acc.length = 32 * k → 32 * k + 32 ≤ 256 →
        (ptsTo (sp + 0x40#64) .full acc ∗
          ptsTo (sp + BitVec.ofNat 64 (0x40 + 32 * k)) .full
            ((tail256.drop (32 * k)).take 16 ++ (tail256.drop (32 * k + 16)).take 16)) =
        ptsTo (sp + 0x40#64) .full
          (acc ++ ((tail256.drop (32 * k)).take 16 ++ (tail256.drop (32 * k + 16)).take 16)) := by
      intro k acc ha hle
      exact b21_ptsTo_join (by rw [ha, BitVec.add_assoc, ← BitVec.ofNat_add])
        (by rw [ha, List.length_append, List.length_take, List.length_drop,
          List.length_take, List.length_drop, htail256_len]; omega)
    have step16 : ∀ (k : Nat) (acc : List (BitVec 8)), acc.length = 16 * k → 16 * k + 16 ≤ 256 →
        (ptsTo (sp + 0x40#64) .full acc ∗
          ptsTo (sp + BitVec.ofNat 64 (0x40 + 16 * k)) .full ((tail256.drop (16 * k)).take 16)) =
        ptsTo (sp + 0x40#64) .full (acc ++ (tail256.drop (16 * k)).take 16) := by
      intro k acc ha hle
      exact b21_ptsTo_join (by rw [ha, BitVec.add_assoc, ← BitVec.ofNat_add])
        (by rw [ha, List.length_take, List.length_drop, htail256_len]; omega)
    repeat rw [← sepConj_assoc]
    rw [step32 1 _ (by simp [htail256_len]) (by omega),
        step32 2 _ (by simp [htail256_len]) (by omega),
        step32 3 _ (by simp [htail256_len]) (by omega),
        step16 8 _ (by simp [htail256_len]) (by omega),
        step16 9 _ (by simp [htail256_len]) (by omega),
        step16 10 _ (by simp [htail256_len]) (by omega),
        step16 11 _ (by simp [htail256_len]) (by omega),
        step16 12 _ (by simp [htail256_len]) (by omega),
        step16 13 _ (by simp [htail256_len]) (by omega),
        step16 14 _ (by simp [htail256_len]) (by omega),
        step16 15 _ (by simp [htail256_len]) (by omega)]
    congr 1
    simp only [← List.append_assoc, ← List.take_add, Nat.reduceAdd,
      List.take_of_length_le (Nat.le_of_eq htail256_len)]
  refine Reaches.mono_pre (Entails.trans (by sep_frame; exact Entails.rfl)
    (sepConj_mono_left _ (Entails.of_eq hjoin_tr))) ?_
  have hwand_apply :
      (ptsToU64 (sp + 0x38#64) .full (BitVec.ofNat 64 rcCap0) ∗
       ptsTo (sp + 0x40#64) .full tail256 ∗
       ((ptsToU64 (sp + 0x38#64) .full (BitVec.ofNat 64 rcCap0) ∗
         ptsTo (sp + 0x38#64 + 8#64) .full tail256) -∗
        TripleRatchetOwn m.Block (sp + 0x38#64) .full tr)) ⊢
      TripleRatchetOwn m.Block (sp + 0x38#64) .full tr := by
    rw [show sp + 0x38#64 + 8#64 = sp + 0x40#64 by bv_omega]
    refine Entails.trans (by sep_perm)
      (sepImp_mp (ptsToU64 (sp + 0x38#64) .full (BitVec.ofNat 64 rcCap0) ∗
        ptsTo (sp + 0x40#64) .full tail256) (TripleRatchetOwn m.Block (sp + 0x38#64) .full tr))
  refine Reaches.mono_pre (Entails.trans (by sep_frame; exact Entails.rfl)
    (sepConj_mono_left _ hwand_apply)) ?_
  -- Reclaim [sp+0x190..0x298) (264 B) for `find_receiver_chain_key` (sret 40 B)
  refine reaches_forget_ptsTo (sp + 0x190#64) (leBytes64 (BitVec.ofNat 64 rcCap0)) 8
    (by simp [leBytes64]) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo (sp + 0x198#64) tail256 256 htail256_len
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (sp + 0x190#64) 8 256 (by decide)
    (by rw [show (sp + 0x190#64) + 8#64 = sp + 0x198#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  have hseg_find := ptsToUninit_eq_segments (base := sp + 0x190#64) [40, 224] (by decide)
  dsimp only [UninitSegments, listNatSum] at hseg_find
  simp only [Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd] at hseg_find
  rw [hseg_find]
  dsimp only [TripleRatchetOwn]
  sym_open_inv as ⟨_⟩
  -- Call 5: RatchetState::find_receiver_chain_key
  sym_call (liftB21SymOk b21Win01e0Atom 0x1e0
    (pext.ratchet_find_recv_ck_ok (sp + 0x190#64) (sp + 0x38#64) (smPtr + 0x38#64)
      .full dqSm tr.ratchet sm.senderRatchetKey))
  rw [hfind_none]; dsimp only [Except.toOption, FindRecvChainKeyResultOwn]
  sym_open_inv as ⟨tail36, _, htail36⟩
  sym_steps
  -- Exit Window 3 at +0x398 (`b.ne` taken since w10 = 0 ≠ 2)
  refine reaches_exit_b21Sub b21Win01e0Atom 0x1e0 0x398#64 ?_
  -- Window 4: b21Win0398Atom (+0x398..+0x3c0)
  refine reaches_with_b21Sub b21Win0398Atom 0x398 0x0 hpl hctx b21Win0398Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hcode3 hven3 => ?_
  sym_steps
  -- Exit Window 4 at +0x4dc (`b.ne` taken since w10 = 0 ≠ 1)
  refine reaches_exit_b21Sub b21Win0398Atom 0x398 0x4dc#64 ?_
  -- Reclaim ALL dead scratch in [sp+0x000..0x028), [sp+0x190..0x550) cleanly before Window 5!
  refine reaches_forget_ptsTo sp (leBytes64 0#64) 8 (by simp [leBytes64])
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo (sp + 0x20#64) (leBytes64 receiverPtr) 8 (by simp [leBytes64])
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit sp 8 0x18 (by decide)
    (by rw [show sp + 8#64 = sp + 8#64 from rfl]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit sp 0x20 8 (by decide)
    (by rw [show sp + 32#64 = sp + 0x20#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  -- Reclaim [sp+0x190..0x1b8) (40 B) + [sp+0x1b8..0x298) (224 B) + [sp+0x298..0x2d0) (56 B) +
  -- [sp+0x2d0..0x300) (48 B) + [sp+0x300..0x3c0) (192 B) + [sp+0x3c0..0x460) (160 B) +
  -- [sp+0x460..0x470) (16 B) + [sp+0x470..0x550) (224 B) = 0x3c0 (960 B) -> [72, 0x248, 32, 32, 0xf0]
  refine reaches_forget_ptsTo (sp + 0x190#64) (leBytes32 0#32) 4 (by simp [leBytes32])
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo (sp + 0x194#64) tail36 36 htail36 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (sp + 0x190#64) 4 36 (by decide)
    (by rw [show (sp + 0x190#64) + 4#64 = sp + 0x194#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (sp + 0x190#64) 40 224 (by decide)
    (by rw [show (sp + 0x190#64) + 40#64 = sp + 0x1b8#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo (sp + 0x2a0#64) (leBytes64 senderPtr) 8 (by simp [leBytes64])
    (by sep_frame; exact Entails.rfl) ?_
  refine LibsignalBinary.Proofs.Cli.RatchetDrop1.reaches_forget_ptsTo (sp + 0x2ac#64) 1
    (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_merge_uninit (sp + 0x298#64) 8 8 (by decide)
    (by rw [show (sp + 0x298#64) + 8#64 = sp + 0x2a0#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (sp + 0x298#64) 16 4 (by decide)
    (by rw [show (sp + 0x298#64) + 16#64 = sp + 0x2a8#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (sp + 0x298#64) 20 1 (by decide)
    (by rw [show (sp + 0x298#64) + 20#64 = sp + 0x2ac#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (sp + 0x298#64) 21 35 (by decide)
    (by rw [show (sp + 0x298#64) + 21#64 = sp + 0x2ad#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (sp + 0x190#64) 264 56 (by decide)
    (by rw [show (sp + 0x190#64) + 264#64 = sp + 0x298#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (sp + 0x190#64) 320 48 (by decide)
    (by rw [show (sp + 0x190#64) + 320#64 = sp + 0x2d0#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo (sp + 0x300#64) (tail256.take 32) 32 (by simp [htail256_len])
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo (sp + 0x320#64) ((tail256.drop 32).take 16) 16 (by simp [htail256_len])
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (sp + 0x300#64) 32 16 (by decide)
    (by rw [show (sp + 0x300#64) + 32#64 = sp + 0x320#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (sp + 0x300#64) 48 0x90 (by decide)
    (by rw [show (sp + 0x300#64) + 48#64 = sp + 0x330#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (sp + 0x190#64) 368 192 (by decide)
    (by rw [show (sp + 0x190#64) + 368#64 = sp + 0x300#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine LibsignalBinary.Proofs.Cli.RatchetDrop1.reaches_forget_ptsTo (sp + 0x410#64) 16
    (by sep_frame; exact Entails.rfl) (by simp [leBytes128]) ?_
  refine reaches_merge_uninit (sp + 0x3c0#64) 0x50 16 (by decide)
    (by rw [show (sp + 0x3c0#64) + 0x50#64 = sp + 0x410#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (sp + 0x3c0#64) 0x60 0x40 (by decide)
    (by rw [show (sp + 0x3c0#64) + 0x60#64 = sp + 0x420#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (sp + 0x190#64) 560 160 (by decide)
    (by rw [show (sp + 0x190#64) + 560#64 = sp + 0x3c0#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (sp + 0x190#64) 720 16 (by decide)
    (by rw [show (sp + 0x190#64) + 720#64 = sp + 0x460#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (sp + 0x190#64) 736 224 (by decide)
    (by rw [show (sp + 0x190#64) + 736#64 = sp + 0x470#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  -- Split [sp+0x190..0x550) (960 B) into [72 (`create_chain #1` sret), 0x248, 32 (`0x420`), 32 (`0x440`), 0xf0]
  have hseg_cc1 := ptsToUninit_eq_segments (base := sp + 0x190#64)
    [72, 0x248, 32, 32, 0xf0] (by decide)
  dsimp only [UninitSegments, listNatSum] at hseg_cc1
  simp only [Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd] at hseg_cc1
  rw [hseg_cc1]
  -- Window 5: b21Win04dcAtom (+0x4dc..+0x528)
  refine reaches_with_b21Sub b21Win04dcAtom 0x4dc 0x0 hpl hctx b21Win04dcAtom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hcode4 hven4 => ?_
  have _ := hcode4
  have _ := hven4 b21Win04dcAtom.id 0x40
  -- Open `RatchetStateOwn` and `OptSenderChainAt (some oldSc)`
  dsimp only [RatchetStateOwn]
  sym_open_inv as ⟨padRs4, _, hpadRs4⟩
  rw [hsc_some]
  dsimp only [OptSenderChainAt, KeyPairAt, PrivateKeyAt, ChainKeyAt]
  sym_open_inv as ⟨_, _, _, _⟩
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_steps to 0x38
  rw [b21_ptsTo_split2 (p := sp + 0xb8#64) (bs := keyToBytes32 tr.ratchet.rootKey) (n := 16)
    (by simp [keyToBytes32]) (by simp [keyToBytes32])]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_steps to 0x40
  -- Pack `PrivateKeyAt (sp + 0x420#64) .full oldSc.ratchetKey.privateKey` and `ptsTo (sp + 0x440#64) .full (keyToBytes32 tr.ratchet.rootKey)`
  have hsk_len : oldSc.ratchetKey.privateKey.bytes.toList.length = 32 :=
    oldSc.ratchetKey.privateKey.bytes.toList_length
  have hrk_len : (keyToBytes32 tr.ratchet.rootKey).length = 32 := by simp [keyToBytes32]
  rw [b21_word_of_readSlice_128 hsk_len (off := 0) (by omega),
      b21_word_of_readSlice_128 hsk_len (off := 16) (by omega),
      b21_word_of_readSlice_128 hrk_len (off := 0) (by omega),
      b21_word_of_readSlice_128 hrk_len (off := 16) (by omega)]
  have hsk_join :
      (oldSc.ratchetKey.privateKey.bytes.toList.drop 0).take 16 ++
        (oldSc.ratchetKey.privateKey.bytes.toList.drop 16).take 16 =
      oldSc.ratchetKey.privateKey.bytes.toList := by
    simp only [List.drop_zero,
      List.take_of_length_le (show (oldSc.ratchetKey.privateKey.bytes.toList.drop 16).length ≤ 16 by simp [hsk_len]),
      List.take_append_drop]
  have hrk_join :
      ((keyToBytes32 tr.ratchet.rootKey).drop 0).take 16 ++
        ((keyToBytes32 tr.ratchet.rootKey).drop 16).take 16 =
      keyToBytes32 tr.ratchet.rootKey := by
    simp only [List.drop_zero,
      List.take_of_length_le (show ((keyToBytes32 tr.ratchet.rootKey).drop 16).length ≤ 16 by simp [hrk_len]),
      List.take_append_drop]
  rw [hsk_join, hrk_join]
  have hpack_sk :
      ptsTo (sp + 0x420#64) .full oldSc.ratchetKey.privateKey.bytes.toList ⊢
      PrivateKeyAt (sp + 0x420#64) .full oldSc.ratchetKey.privateKey := by
    dsimp only [PrivateKeyAt]
    rw [pure_eq_emp (hsp_off 0x420 32 (by omega)), emp_sepConj]; exact Entails.rfl
  refine Reaches.mono_pre (Entails.trans (by sep_frame; exact Entails.rfl)
    (sepConj_mono_left _ hpack_sk)) ?_
  -- Call 6: RootKey::create_chain #1
  have hsp440_ne : sp + 0x440#64 ≠ 0#64 := by
    intro hz
    have h1 : (sp + 0x440#64).toNat = 0 := by rw [hz]; rfl
    have h2 : sp.toNat + 0x440 = 0 := by
      rw [BitVec.toNat_add, show (0x440#64 : BitVec 64).toNat = 0x440 from rfl,
        Nat.mod_eq_of_lt (by omega)] at h1; exact h1
    omega
  have _ := hsp_off 0x440 32 (by omega)
  have _ : pops.callPhys ≤ pa0 := by unfold bug21TdPhys at hphys; omega
  have _ : pops.callSlots ≤ sa0 := by unfold bug21TdSlots at hslots; omega
  sym_call (liftB21SymOk b21Win04dcAtom 0x4dc
    (pext.root_key_create_chain_ok (sp + 0x190#64) (sp + 0x440#64) (smPtr + 0x38#64)
      (sp + 0x420#64) .full dqSm .full (keyToBytes32 tr.ratchet.rootKey)
      sm.senderRatchetKey oldSc.ratchetKey.privateKey pa0 sa0))
  sym_open_inv as ⟨pa1, sa1, hpa1, hsa1⟩
  rw [hcc1_ok]
  dsimp only [CreateChainResultOwn]
  sym_open_inv as ⟨_, hrk1_len⟩
  sym_steps
  -- Exit Window 5 at +0x6f8 (`tbz w8, #0` taken since tag = 0)!
  refine reaches_exit_b21Sub b21Win04dcAtom 0x4dc 0x6f8#64 ?_
  -- Cleanly reclaim dead Stage-1 slots ([sp+0x50..0xb4), [sp+0xb8..0xd8), [sp+0xe0..0xe4), [sp+0x420..0x460))
  -- and re-pack `CreateChainResultOwn` for Stage 2!
  have hdrop_oldpk :
      PublicKeyAt (sp + 0x54#64) .full oldSc.ratchetKey.publicKey ⊢
      ptsTo (sp + 0x54#64) .full oldSc.ratchetKey.publicKey.bytes.toList := by
    dsimp only [PublicKeyAt]; exact pure_sepConj_elim_left fun _ => Entails.rfl
  refine Reaches.mono_pre (Entails.trans (by sep_frame; exact Entails.rfl)
    (sepConj_mono_left _ hdrop_oldpk)) ?_
  refine reaches_forget_ptsTo (sp + 0x50#64) (leBytes32 1#32) 4 (by simp [leBytes32])
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo (sp + 0x54#64) oldSc.ratchetKey.publicKey.bytes.toList 32
    oldSc.ratchetKey.publicKey.bytes.toList_length (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo (sp + 0x74#64) oldSc.ratchetKey.privateKey.bytes.toList 32 hsk_len
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo (sp + 0x94#64) (keyToBytes32 oldSc.chainKey.key) 32
    (by simp [keyToBytes32]) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (sp + 0x50#64) 4 32 (by decide)
    (by rw [show (sp + 0x50#64) + 4#64 = sp + 0x54#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (sp + 0x50#64) 36 32 (by decide)
    (by rw [show (sp + 0x50#64) + 36#64 = sp + 0x74#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (sp + 0x50#64) 68 32 (by decide)
    (by rw [show (sp + 0x50#64) + 68#64 = sp + 0x94#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine LibsignalBinary.Proofs.Cli.RatchetDrop1.reaches_forget_ptsTo (sp + 0xb8#64) 16
    (by sep_frame; exact Entails.rfl) (by simp [AtomSep.Pure.writeSlice, keyToBytes32, leBytes128]) ?_
  refine LibsignalBinary.Proofs.Cli.RatchetDrop1.reaches_forget_ptsTo (sp + 0xc8#64) 16
    (by sep_frame; exact Entails.rfl) (by simp [AtomSep.Pure.writeSlice, keyToBytes32, leBytes128]) ?_
  refine reaches_merge_uninit (sp + 0xb8#64) 16 16 (by decide)
    (by rw [show (sp + 0xb8#64) + 16#64 = sp + 0xc8#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo (sp + 0xe0#64) (leBytes32 tr.ratchet.previousCounter) 4
    (by simp [leBytes32]) (by sep_frame; exact Entails.rfl) ?_
  dsimp only [PrivateKeyAt]
  sym_open_inv as ⟨_⟩
  refine reaches_forget_ptsTo (sp + 0x420#64) oldSc.ratchetKey.privateKey.bytes.toList 32 hsk_len
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo (sp + 0x440#64) (keyToBytes32 tr.ratchet.rootKey) 32 hrk_len
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (sp + 0x1d8#64) 0x248 32 (by decide)
    (by rw [show (sp + 0x1d8#64) + 0x248#64 = sp + 0x420#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (sp + 0x1d8#64) 0x268 32 (by decide)
    (by rw [show (sp + 0x1d8#64) + 0x268#64 = sp + 0x440#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (sp + 0x1d8#64) 0x288 0xf0 (by decide)
    (by rw [show (sp + 0x1d8#64) + 0x288#64 = sp + 0x460#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  simp only [BitVec.add_assoc, BitVec.reduceAdd, Nat.reduceAdd]
  have hpack_cc1 :
      (ptsToU32 (sp + 0x190#64) .full 0#32 ∗ ptsTo (sp + 0x194#64) .full rk1Bs ∗
        ChainKeyAt (sp + 0x1b4#64) .full recvCk) ⊢
      CreateChainResultOwn m.Block (sp + 0x190#64) .full (.ok (rk1Bs, recvCk)) := by
    dsimp only [CreateChainResultOwn]
    rw [pure_eq_emp ⟨hsp_off 0x190 72 (by omega), hrk1_len⟩, emp_sepConj,
      show sp + 0x190#64 + 4#64 = sp + 0x194#64 by bv_omega,
      show sp + 0x190#64 + 0x24#64 = sp + 0x1b4#64 by bv_omega]
    exact Entails.rfl
  refine Reaches.mono_pre (Entails.trans (by sep_frame; exact Entails.rfl)
    (sepConj_mono_left _ hpack_cc1)) ?_
  sym_bind_regs rbEnd
  have hcont := hk rbEnd tr oldSc rk1Bs recvCk padRs4 pa1 sa1
    rfl rfl rfl rfl
    (by dsimp [rbEnd]; rw [← hx5]; apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi])
    rfl rfl rfl
    hsp_al hsp_bnd htr_ok hrc5 hsc_some hcc1_ok hrk1_len hpadRs4
    (by omega) (by omega)
  refine Reaches.mono_pre (by sep_frame; exact Entails.rfl)
    (Reaches.mono_post (fun _ => sepConj_elim_left _ _) (Reaches.frame _ hcont))

end BugInjection.Proofs.Computational.NatTail.Bug21TryDecrypt1
