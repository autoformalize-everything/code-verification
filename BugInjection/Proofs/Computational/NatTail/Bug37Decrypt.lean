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
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsTypes -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HrmSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetDecrypt1 -- proof-setup: allow-public-import
public import BugInjection.Proofs.Computational.NatTail.Bug37TryDecrypt -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Common.AtomSepHoareBase
import LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom
import LibsignalBinary.Proofs.Cli.SmallClonePool1
import LibsignalBinary.Proofs.Cli.RatchetClone0
import LibsignalBinary.Proofs.Cli.RatchetDrop1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt2
import LibsignalBinary.Proofs.Cli.RatchetEncrypt3
import LibsignalBinary.Proofs.Cli.RatchetEncrypt4
import LibsignalBinary.Proofs.Cli.RatchetTryDecrypt0
import LibsignalBinary.Proofs.Cli.RatchetDecrypt2
import LibsignalBinary.Proofs.Cli.RatchetDecrypt3
import LibsignalBinary.Proofs.Cli.RatchetDecrypt3a
import LibsignalBinary.Proofs.Cli.RatchetDecrypt4a
import GeneratedLean.CliAtoms

/-!
# Panic-Only `libsignal_cli_ratchet::decrypt_signal` Proof for `Natural/Bug37` (`NatTail.Bug37Decrypt`)

Proves `bug37_decrypt_signal_ok` along `Natural/Bug37`'s underflow-panic path:
`load_session` (`.ok (some ([], some sd))`) → session version match → inline `SessionStructure`
clone (`RatchetDecrypt2.dec_inline_session_clone`) → `Bug37TryDecrypt.bug37_ratchet_try_decrypt_ok`
→ `SIGABRT`, requiring zero `CliExtProtocol` and zero `CliExtStoresSpqr`.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048

public section

namespace BugInjection.Proofs.Computational.NatTail.Bug37Decrypt

open Arm64
open Arm64.Process (ProcessOutcome)
open LibsignalBinary.Proofs.Runtime.Defs (openatCap)
open AtomSep (
  AbiCallOk AbiSpec CalleeSavedPreserved Dfrac Entails MachineRegs Reaches
  SepPersistent SepProp StackBelow emp emp_sepConj fdCredit fsEntries
  ptsTo ptsToU128 ptsToU32 ptsToU64 ptsToU8 ptsToUninit ptsTo_append
  pure_sepConj_elim_left regsOwn sepConj_assoc sepConj_comm sepConj_emp
  sepConj_mono_left sepConj_mono_right sepExists_elim sepExists_intro sepImp_intro
)
open AtomSep.ObjLink (LinkPlacement)
open CryptoGames.LibsignalSession (SignalMessage)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open LibsignalBinary.Proofs.Common.AtomSepHoareBase (
  UninitSegments listNatSum ptsToUninit_eq_segments
)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  OptBoxSliceOwn OptSessionStructureOwn ProtocolAddressOwn ProtoSessionData
  PublicKeyAt RustBoxSliceOwn RustVecU8Own RustVecU8SliceOwn RustVecVecU8Own
  SessionRecordRawOwn SessionStructureOwn SignalMessageOwn
  resultOkNeg2Word vecNoneNicheWord
)
open LibsignalBinary.Proofs.Cli.HrmSpecs (DirChanges)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (
  CliHrmPlacement CliRatchetDecryptLoadedCtx ratchetDecryptSignalSym
)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (
  CliAddressOwn CliAddressRef DirOwn addressTextBytes
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (
  BoxedFuture24AddrOwn DirValidRead DynFutureVtableLoaded LoadSessionPollResultOwn
  cliDropGlueGetIdentityClosureAtom dirGetOpt evalLoadSession identityStoreVtAtom
  loadSessionFutVtAtom loadSessionPollAtom loadSessionSym noopRetSpec
  noopRetSpec_frameX16 noopRetSpec_frameX30 sessionStoreVtAtom sessionsDirBytes
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs (
  boxed24AddrTraitSpec boxed24AddrTraitSpec_frameX16 boxed24AddrTraitSpec_frameX30
  loadSessionPollSpec loadSessionSpec
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliStoresSpqrOps)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (
  shiftAtomPl shiftAtomPl_atomAddr_ne
)
open LibsignalBinary.Proofs.Cli.SmallClonePool1 (
  SMALL_POOL_ENTRY_PHYS SMALL_POOL_ENTRY_SLOTS
)
open LibsignalBinary.Proofs.Cli.RatchetDefs (
  SessionStructureCloneBounded amortizedSessionClonePhysCost
  amortizedSessionCloneSlotsCost decryptSignalAtom tryDecryptWithStateAtom
)
open LibsignalBinary.Proofs.Cli.RatchetClone0 (
  memcpy_in_rd ptsToU64_pair_eq pure_eq_emp reaches_contradict_false reaches_pure_4th
)
open LibsignalBinary.Proofs.Cli.RatchetDrop1 (
  dealloc_no_refund_in_hrm_ctx freeBlockNoRefundSpec_frameX16
  freeBlockNoRefundSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (
  IsVecCapWord reaches_blr_call relocHead_sessionStructure
)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt2 (
  reaches_forget_boxed24 reaches_forget_ptsTo_len reaches_forget_u64 reaches_forget_u8
)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt3 (
  reaches_apply_sub readSlice_zero_leBytes128_pair
  word128OfBytesLE_leBytes128_pair_0 word128OfBytesLE_leBytes128_pair_16
)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt4 (
  cliAddressOwn_as_ref reaches_clean_ctx reaches_pers_extract
)
open LibsignalBinary.Proofs.Cli.RatchetTryDecrypt0 (cliAddressOwn_as_protocolAddr)
open LibsignalBinary.Proofs.Cli.RatchetDecrypt1 (
  DecArgSlots DecClosureEnv DecSavedRegs DecWakerCtx RatchetSmallPool SimdV10To15Eq
  liftDecAtomOk liftDecSymOk readSlice16_leBytes64_pair reaches_exit_decSub
  reaches_with_decSub sepImp_mp_swap simdV10To15Eq_refl simdV10To15Eq_step
  simdV10To15Eq_upd word64_leBytes64_pair_0 word64_leBytes64_pair_8
)
open LibsignalBinary.Proofs.Cli.RatchetDecrypt2 (dec_inline_session_clone)
open LibsignalBinary.Proofs.Cli.RatchetDecrypt3a (
  DecSpeVecOwn DecSpillSlots Words36At decSub_ret_eq ptsTo_eq_words36
  reaches_forget_words36 vt_slot_load_session
)
open LibsignalBinary.Proofs.Cli.RatchetDecrypt3 (decArgSlots_u64)
open LibsignalBinary.Proofs.Cli.RatchetDecrypt4a (
  decWin0000Atom decWin0000Atom_ok decWin0690Atom decWin0690Atom_ok
  split_u64_zero_u32_pair
)
open LibsignalBinary.Generated.Cli (
  cst8Atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_8Atom
  lanon_0e93aae8a0e82aa84a1b3de7af9ca450_8AtomId
)
open BugInjection.Proofs.Computational.NatTail.Bug37TryDecrypt (
  Bug37TryDecryptDom bug37TdPhys bug37TdSlots bug37TdStack bug37TryDecryptSpec
  bug37TryDecryptSpec_frameX16 bug37TryDecryptSpec_frameX30
)

attribute [local simp]
  readSlice_zero_leBytes128_pair word128OfBytesLE_leBytes128_pair_0 word128OfBytesLE_leBytes128_pair_16
  readSlice16_leBytes64_pair word64_leBytes64_pair_0 word64_leBytes64_pair_8
  boxed24AddrTraitSpec_frameX16 boxed24AddrTraitSpec_frameX30
  noopRetSpec_frameX16 noopRetSpec_frameX30
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  bug37TryDecryptSpec_frameX16 bug37TryDecryptSpec_frameX30

local macro "split_seg" base:term:max ns:term:max : tactic =>
  `(tactic| (have hseg := ptsToUninit_eq_segments (base := $base) $ns (by decide)
             dsimp only [UninitSegments, listNatSum] at hseg
             simp only [Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd] at hseg
             rw [hseg]))

local macro "merge_seg" base:term:max ns:term:max : tactic =>
  `(tactic| (have hseg := ptsToUninit_eq_segments (base := $base) $ns (by decide)
             dsimp only [UninitSegments, listNatSum] at hseg
             simp only [Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd] at hseg
             refine reaches_apply_sub (Entails.of_eq hseg.symm) (by sep_frame; exact Entails.rfl) ?_))

local macro "exit_dec_sub" pl:term:max ctx:term:max off:term:max : tactic =>
  `(tactic| refine reaches_exit_decSub $pl $ctx $off
      (by simp [shiftAtomPl, LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom.shiftAtomAddr,
        BitVec.add_assoc, BitVec.reduceAdd]) ?_)

/-! ## 1. Minimal Store & `try_decrypt_with_state` Dependency Bundle & Spec -/

/-- Exact 4 store contracts needed to load the session before entering `Bug37TryDecrypt`
(matching the corresponding fields of `CliExtStoresSpqr`, with zero `spqr`/`kyber` deps). -/
structure Bug37DecryptStoreDeps (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] (m : MallocngIface onExit pl)
    (sops : CliStoresSpqrOps) : Prop where
  load_session_ok : ∀ s a pa sa,
    AbiCallOk onExit (pl.symAddr loadSessionSym) ctx (loadSessionSpec m s a pa sa)
  vt_load_session : ctx ⊢ DynFutureVtableLoaded pl loadSessionFutVtAtom loadSessionPollAtom 24
  poll_load_session_ok : ∀ sr fp sp ap d1 d2 d3 e ch nm dv pa sa,
    AbiCallOk onExit (pl.atomAddr loadSessionPollAtom.id) ctx
      (loadSessionPollSpec m sops.sessDec sops.sessDeserBounded sr fp sp ap d1 d2 d3 e ch nm dv
        pa sa sops.sessPollPhys sops.sessPollSlots sops.pollStack)
  fut_drop_noop_ok :
    AbiCallOk onExit (pl.atomAddr cliDropGlueGetIdentityClosureAtom.id) ctx noopRetSpec

/-- Domain predicate selecting `Natural/Bug37`'s whisper `decrypt_signal` panic path. -/
@[expose] def Bug37DecryptDom (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps)
    (entries : FsPath → Option FsEntry) (sm : SignalMessage)
    (rName : List (BitVec 8)) (rDev : BitVec 8) (lName : List (BitVec 8))
    (chSess : DirChanges) : Prop :=
  rName.length ≤ 8180 ∧
  DirValidRead entries sessionsDirBytes chSess (addressTextBytes rName rDev) ∧
  (∀ bs, dirGetOpt entries sessionsDirBytes chSess (addressTextBytes rName rDev) = some bs →
    bs ≠ [] → sops.sessDeserBounded bs) ∧
  ∃ sd : ProtoSessionData,
    evalLoadSession sops.sessDec entries chSess rName rDev = some (some ([], some sd)) ∧
    SessionStructureCloneBounded sd ∧
    amortizedSessionClonePhysCost sd ≤ 33554432 ∧
    amortizedSessionCloneSlotsCost sd ≤ 16384 ∧
    (if sd.sessionVersion == 0#32 then 2#32 else sd.sessionVersion) = sm.messageVersion.zeroExtend 32 ∧
    Bug37TryDecryptDom pops sd sm rName lName

@[expose] def bug37DecPhys (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) : Nat :=
  mallocPhysCost 24 + sops.sessPollPhys + SMALL_POOL_ENTRY_PHYS + 33554432 + bug37TdPhys pops

@[expose] def bug37DecSlots (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) : Nat :=
  mallocSlotsCost 24 + sops.sessPollSlots + SMALL_POOL_ENTRY_SLOTS + 16384 + bug37TdSlots pops

@[expose] def bug37DecStack (mStack fStack : Nat) (pops : CliProtocolModelOps)
    (sops : CliStoresSpqrOps) : Nat :=
  3856 + max (208 + mStack) (max (32 + fStack) (max sops.pollStack (bug37TdStack pops)))

/-- Panic-only `AbiSpec` for `libsignal_cli_ratchet::decrypt_signal` on `Bug37DecryptDom`. -/
@[expose] def bug37DecryptSignalSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps)
    (abortEnv : SepProp)
    (sretPtr smPtr remotePtr localPtr sessPtr idPtr : BitVec 64)
    (dqSm dqR dqL : Dfrac) (entries : FsPath → Option FsEntry)
    (sm : SignalMessage) (smAddrs : Option (List (BitVec 8)))
    (rName : List (BitVec 8)) (rDev : BitVec 8) (lName : List (BitVec 8)) (lDev : BitVec 8)
    (chSess : DirChanges) (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := bug37DecStack m.mallocStackNeed m.freeStackNeed pops sops
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = smPtr ∧ rb.x1 = remotePtr ∧ rb.x2 = localPtr ∧
      rb.x3 = sessPtr ∧ rb.x4 = pl.atomAddr sessionStoreVtAtom.id ∧
      rb.x5 = idPtr ∧ rb.x6 = pl.atomAddr identityStoreVtAtom.id ∧
      sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 48 ≤ 2 ^ 64 ∧
      smPtr ≠ 0#64 ∧ smPtr.toNat % 8 = 0 ∧
      remotePtr ≠ 0#64 ∧ remotePtr.toNat % 8 = 0 ∧
      localPtr ≠ 0#64 ∧ localPtr.toNat % 8 = 0 ∧
      Bug37DecryptDom pops sops entries sm rName rDev lName chSess ∧
      bug37DecPhys pops sops ≤ physAvail ∧ bug37DecSlots pops sops ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 48 ∗
    SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗
    CliAddressOwn m.Block remotePtr dqR rName rDev ∗
    CliAddressOwn m.Block localPtr dqL lName lDev ∗
    DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
    openatCap ∗ fsEntries .full entries ∗ m.Heap physAvail slotsAvail ∗ abortEnv
  post := fun _ _ => ⌜False⌝

@[simp] theorem bug37DecryptSignalSpec_frameX16 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps)
    (abortEnv : SepProp) (sretPtr smPtr remotePtr localPtr sessPtr idPtr : BitVec 64)
    (dqSm dqR dqL : Dfrac) (entries : FsPath → Option FsEntry)
    (sm : SignalMessage) (smAddrs : Option (List (BitVec 8)))
    (rName : List (BitVec 8)) (rDev : BitVec 8) (lName : List (BitVec 8)) (lDev : BitVec 8)
    (chSess : DirChanges) (pa sa : Nat) :
    (bug37DecryptSignalSpec m pops sops abortEnv sretPtr smPtr remotePtr localPtr sessPtr idPtr
      dqSm dqR dqL entries sm smAddrs rName rDev lName lDev chSess pa sa).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem bug37DecryptSignalSpec_frameX30 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps)
    (abortEnv : SepProp) (sretPtr smPtr remotePtr localPtr sessPtr idPtr : BitVec 64)
    (dqSm dqR dqL : Dfrac) (entries : FsPath → Option FsEntry)
    (sm : SignalMessage) (smAddrs : Option (List (BitVec 8)))
    (rName : List (BitVec 8)) (rDev : BitVec 8) (lName : List (BitVec 8)) (lDev : BitVec 8)
    (chSess : DirChanges) (pa sa : Nat) :
    (bug37DecryptSignalSpec m pops sops abortEnv sretPtr smPtr remotePtr localPtr sessPtr idPtr
      dqSm dqR dqL entries sm smAddrs rName rDev lName lDev chSess pa sa).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-! ## 2. Frame Layout & Straight-Line Panic Proof (`+0x0000 → +0x0690 → try_decrypt_with_state`) -/

private def DecHighUninit (spF : BitVec 64) : SepProp :=
  ptsToUninit (spF + 0x780#64) 0x720

private theorem decHighUninit_eq (spF : BitVec 64) :
    DecHighUninit spF = ptsToUninit (spF + 0x780#64) 0x720 := rfl

private theorem dec_stack_init_split (rb0 : MachineRegs) (spF : BitVec 64)
    (hspF : spF = rb0.sp - 3856#64) (_hf_le : 3856 ≤ rb0.sp.toNat) :
    ptsToUninit spF 3856 =
      (ptsToUninit spF 8 ∗ ptsToUninit (spF + 0x08#64) 0xb8 ∗
        ptsToUninit (spF + 0xc0#64) 16 ∗ ptsToUninit (spF + 0xd0#64) 16 ∗
        ptsToUninit (spF + 0xe0#64) 16 ∗ ptsToUninit (spF + 0xf0#64) 16 ∗
        ptsToUninit (spF + 0x100#64) 16 ∗ ptsToUninit (spF + 0x110#64) 16 ∗
        ptsToUninit (spF + 0x120#64) 16 ∗ ptsToUninit (spF + 0x130#64) 16 ∗
        ptsToUninit (spF + 0x140#64) 0x1a8 ∗ ptsToUninit (spF + 0x2e8#64) 1 ∗
        ptsToUninit (spF + 0x2e9#64) 7 ∗ ptsToUninit (spF + 0x2f0#64) 8 ∗
        ptsToUninit (spF + 0x2f8#64) 8 ∗ ptsToUninit (spF + 0x300#64) 8 ∗
        ptsToUninit (spF + 0x308#64) 8 ∗ ptsToUninit (spF + 0x310#64) 8 ∗
        ptsToUninit (spF + 0x318#64) 8 ∗ ptsToUninit (spF + 0x320#64) 0x2f0 ∗
        ptsToUninit (spF + 0x610#64) 368 ∗ DecHighUninit spF ∗
        ptsToUninit (rb0.sp - 0x70#64) 16 ∗ ptsToUninit ((rb0.sp - 0x70#64) + 0x10#64) 16 ∗
        ptsToUninit ((rb0.sp - 0x70#64) + 0x20#64) 16 ∗ ptsToUninit ((rb0.sp - 0x70#64) + 0x30#64) 16 ∗
        ptsToUninit ((rb0.sp - 0x70#64) + 0x40#64) 16 ∗ ptsToUninit ((rb0.sp - 0x70#64) + 0x50#64) 16 ∗
        ptsToUninit ((rb0.sp - 0x70#64) + 0x60#64) 16) := by
  rw [decHighUninit_eq]
  have heq70 : spF + 0xea0#64 = rb0.sp - 0x70#64 := by subst hspF; bv_omega
  have h1 := ptsToUninit_eq_segments (base := spF)
    [8, 0xb8, 16, 16, 16, 16, 16, 16, 16, 16, 0x1a8, 1, 7, 8, 8, 8, 8, 8, 8, 0x2f0, 368, 0x720, 0x70] (by decide)
  have h2 := ptsToUninit_eq_segments (base := rb0.sp - 0x70#64) [16, 16, 16, 16, 16, 16, 16] (by decide)
  dsimp only [UninitSegments, listNatSum] at h1 h2
  simp only [Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd] at h1 h2
  rw [h1, heq70, h2]

private theorem signalMessage_peek_ver (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (sm : SignalMessage) (addrs : Option (List (BitVec 8))) :
    SignalMessageOwn block ptr dq sm addrs ⊢
      ⌜ptr.toNat + 120 ≤ 2 ^ 64⌝ ∗ ptsToU8 (ptr + 0x70#64) dq sm.messageVersion ∗
      (ptsToU8 (ptr + 0x70#64) dq sm.messageVersion -∗ SignalMessageOwn block ptr dq sm addrs) := by
  unfold SignalMessageOwn; refine sepExists_elim fun pad => pure_sepConj_elim_left fun ⟨hbnd, hpad⟩ => ?_
  rw [pure_eq_emp hbnd, emp_sepConj]
  let Rest := RustVecU8Own block ptr dq sm.pqRatchet ∗
    RustBoxSliceOwn block (ptr + 0x18#64) dq sm.ciphertext ∗ RustBoxSliceOwn block (ptr + 0x28#64) dq sm.serialized ∗
    PublicKeyAt (ptr + 0x38#64) dq sm.senderRatchetKey ∗ OptBoxSliceOwn block (ptr + 0x58#64) dq addrs ∗
    ptsToU32 (ptr + 0x68#64) dq sm.counter ∗ ptsToU32 (ptr + 0x6c#64) dq sm.previousCounter ∗ ptsTo (ptr + 0x71#64) dq pad
  refine Entails.trans (by dsimp only [Rest]; sep_perm : _ ⊢ ptsToU8 (ptr + 0x70#64) dq sm.messageVersion ∗ Rest)
    (sepConj_mono_right _ (sepImp_intro ?_))
  dsimp only [Rest]; refine Entails.trans ?_ (sepExists_intro _ pad)
  rw [pure_eq_emp ⟨hbnd, hpad⟩, emp_sepConj]; sep_perm

private theorem isVecCapWord_ne_neg123 {w : BitVec 64} (hw : IsVecCapWord w) :
    w ≠ (-3#64 : BitVec 64) ∧ w ≠ resultOkNeg2Word ∧ w + 1#64 ≠ 0#64 := by
  rcases hw with ⟨hne1, hne2, hne3⟩; refine ⟨hne3, hne2, fun h1 => hne1 ?_⟩
  dsimp only [vecNoneNicheWord]; bv_omega

private theorem opt_drop_at_011c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx P Frame : SepProp} [SepPersistent ctx] {rb : MachineRegs} {dropFn : BitVec 64} {rem : Nat}
    {post : BitVec 64 → SepProp}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliRatchetDecryptLoadedCtx pl) (hdrop : AbiCallOk onExit dropFn ctx noopRetSpec)
    (hsp : rb.sp.toNat % 16 = 0) (hx8 : rb.x8 = dropFn) (hpre : P ⊢ ctx ∗ regsOwn rb ∗ StackBelow rb.sp rem ∗ Frame)
    (hcont : ∀ rb', CalleeSavedPreserved rb rb' →
      Reaches onExit (pl.atomAddr decryptSignalAtom.id + 0x0128#64) (ctx ∗ regsOwn rb' ∗ StackBelow rb.sp rem ∗ Frame) post) :
    Reaches onExit (pl.atomAddr decryptSignalAtom.id + 0x011c#64) P post := by
  refine Reaches.mono_pre hpre ?_
  refine reaches_with_decSub decWin0000Atom 0x0000 0x011c hpl hctx decWin0000Atom_ok rfl fun hsub _ => ?_
  have _ := hsub
  have hr : rb = { rb with x8 := dropFn } := by cases rb; dsimp only at hx8 ⊢; rw [hx8]
  rw [hr]; sym_branch _hdz
  · exit_dec_sub pl ctx 0x0128#64; sym_bind_regs r0; exact hcont r0 (by constructor <;> rfl)
  · sym_steps 1; sym_step; sym_bind_regs rC
    refine reaches_blr_call (Frame := Frame) (rb := rC) (cap := rem)
      (nextPc := pl.atomAddr decryptSignalAtom.id + 0x0128#64) hdrop hsp
      (by dsimp only [rC]; exact decSub_ret_eq pl decWin0000Atom 0x0000 0x0128 0x0128) (Nat.zero_le rem)
      (by dsimp only [noopRetSpec]; rw [show rC.sp = rb.sp from rfl, emp_sepConj]; sep_cancel)
      fun rb' hcs => Reaches.mono_pre
        (by dsimp only [noopRetSpec]; rw [show rC.sp = rb.sp from rfl, emp_sepConj]; exact Entails.rfl)
        (hcont rb' (CalleeSavedPreserved.trans (by constructor <;> rfl) hcs))

private theorem pack_empty_vecVec_from_parts (block : BitVec 64 → Nat → SepProp)
    (p prevBuf : BitVec 64) (prevCap : Nat)
    (hp24 : p.toNat + 24 ≤ 2 ^ 64) (hpv_lt : prevCap < 2 ^ 63) (hpv_24 : 24 * prevCap < 2 ^ 63)
    (hpv_ne : prevBuf ≠ 0#64) (hpv_al : prevBuf.toNat % 8 = 0)
    (hpv_bnd : prevBuf.toNat + 24 * prevCap ≤ 2 ^ 64) :
    (ptsTo p .full (leBytes64 (BitVec.ofNat 64 prevCap) ++ leBytes64 prevBuf) ∗
      ptsToU32 (p + 0x10#64) .full 0#32 ∗ ptsToU32 (p + 0x14#64) .full 0#32 ∗
      (if prevCap = 0 then emp else ptsToUninit prevBuf (24 * prevCap) ∗ block prevBuf (24 * prevCap))) ⊢
      RustVecVecU8Own block p .full [] := by
  rw [← ptsToU64_pair_eq p, show p + 0x14#64 = (p + 0x10#64) + 4#64 by bv_omega,
      ← sepConj_assoc (ptsToU32 (p + 0x10#64) _ _), ← split_u64_zero_u32_pair (p + 0x10#64)]
  dsimp only [RustVecVecU8Own, RustVecU8SliceOwn]
  refine Entails.trans ?_ (sepExists_intro _ prevCap); refine Entails.trans ?_ (sepExists_intro _ prevBuf)
  rw [pure_eq_emp ⟨hp24, Nat.zero_le _, hpv_lt, hpv_24, hpv_ne, hpv_al, hpv_bnd⟩, emp_sepConj]
  simp only [List.length_nil, Nat.sub_zero, Nat.mul_zero, BitVec.add_zero]
  by_cases hc0 : prevCap = 0 <;> simp only [hc0, ↓reduceIte, emp_sepConj] <;> dsimp only [ptsToU64] <;> sep_perm

section
attribute [local irreducible] DecHighUninit RustVecU8Own SessionStructureOwn
  OptSessionStructureOwn SignalMessageOwn ProtocolAddressOwn CliAddressOwn CliAddressRef
  DirOwn DecSpeVecOwn

set_option maxHeartbeats 600000 in
/-- Headline `AbiCallOk` proof for `libsignal_cli_ratchet::decrypt_signal` on `Natural/Bug37`'s
underflow-panic trigger (`Bug37DecryptDom`). -/
theorem bug37_decrypt_signal_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (hpool : RatchetSmallPool onExit pl ctx m)
    (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps)
    (abortEnv abortPre : SepProp)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliRatchetDecryptLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hstore : Bug37DecryptStoreDeps onExit pl ctx m sops)
    (habort : ∀ curEntries, abortEnv ∗ fsEntries .full curEntries ⊢ abortPre)
    (htry : ∀ sretP stateP senderP receiverP smP dS dR dSm sd0 sm0 smA mT sT sNm sDv rNm rDv pA sA,
      AbiCallOk onExit (pl.atomAddr tryDecryptWithStateAtom.id) ctx
        (bug37TryDecryptSpec m pops abortPre sretP stateP senderP receiverP smP
          dS dR dSm sd0 sm0 smA mT sT sNm sDv rNm rDv pA sA))
    (sretPtr smPtr remotePtr localPtr sessPtr idPtr : BitVec 64)
    (dqSm dqR dqL : Dfrac) (entries : FsPath → Option FsEntry)
    (sm : SignalMessage) (smAddrs : Option (List (BitVec 8)))
    (rName : List (BitVec 8)) (rDev : BitVec 8) (lName : List (BitVec 8)) (lDev : BitVec 8)
    (chSess : DirChanges) (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.symAddr ratchetDecryptSignalSym) ctx
      (bug37DecryptSignalSpec m pops sops abortEnv sretPtr smPtr remotePtr localPtr sessPtr idPtr
        dqSm dqR dqL entries sm smAddrs rName rDev lName lDev chSess physAvail slotsAvail) := by
  rw [hpl.sym_decrypt_signal]; apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  dsimp only [bug37DecryptSignalSpec]
  refine reaches_pure_4th fun ⟨hx8, hx0, hx1, hx2, hx3, hx4, hx5, hx6,
    hsret_al, hsret_48, hsm_ne, hsm_al, hrem_ne, hrem_al, hloc_ne, hloc_al,
    hdom, hpa_in, hsa_in⟩ => ?_
  rcases hdom with ⟨hrName_le, hdvr_sess, hdeser_sess, sd, hload, hcl_bnd, hcl_pa, hcl_sa, hver_eq, htd_dom⟩
  let rem := max (208 + m.mallocStackNeed) (max (32 + m.freeStackNeed) (max sops.pollStack (bug37TdStack pops)))
  have hrem_def : bug37DecStack m.mallocStackNeed m.freeStackNeed pops sops = 3856 + rem := rfl
  rw [hrem_def]
  have hrb0 : rb0 = { rb0 with
      x0 := smPtr, x1 := remotePtr, x2 := localPtr, x3 := sessPtr,
      x4 := pl.atomAddr sessionStoreVtAtom.id, x5 := idPtr,
      x6 := pl.atomAddr identityStoreVtAtom.id, x8 := sretPtr } := by
    cases rb0; dsimp only at hx8 hx0 hx1 hx2 hx3 hx4 hx5 hx6 ⊢
    rw [hx8, hx0, hx1, hx2, hx3, hx4, hx5, hx6]
  rw [hrb0]
  -- Stage 1: prologue & load_session (+0x0000 -> +0x0090)
  let spF := rb0.sp - 3856#64
  sym_stack_alloc 3856
  have hf_le : 3856 ≤ rb0.sp.toNat := by omega
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have hf_bnd : spF.toNat + 3856 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hs158_344 : (spF + 0x158#64).toNat + 344 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  refine reaches_apply_sub (Entails.of_eq (dec_stack_init_split rb0 spF rfl hf_le))
    (by dsimp only [spF]; sep_frame; exact Entails.rfl) ?_
  (apply reaches_clean_ctx ctx; (case h => infer_instance); (case hdup => sep_cancel))
  refine reaches_pers_extract (vt_slot_load_session hctx) ?_; sym_open_inv as ⟨_⟩
  rw [show pl.atomAddr decryptSignalAtom.id = pl.atomAddr decryptSignalAtom.id + 0#64 from (BitVec.add_zero _).symm]
  refine reaches_with_decSub decWin0000Atom 0x0000 0x0000 hpl hctx decWin0000Atom_ok rfl fun hsub _ => ?_
  have _ := hsub; sym_steps 9
  rw [show (rb0.sp - 0x70#64) - 0xea0#64 = spF by dsimp only [spF]; bv_omega,
      show (rb0.sp - 0x70#64) + 0x10#64 = spF + 0xeb0#64 by dsimp only [spF]; bv_omega]
  sym_steps 18; sym_step; sym_bind_regs rCallL
  (apply reaches_clean_ctx ctx; (case h => infer_instance); (case hdup => sep_cancel))
  have hwvt_eq : (shiftAtomPl pl decryptSignalAtom.id decWin0000Atom.id 0x0000).atomAddr lanon_0e93aae8a0e82aa84a1b3de7af9ca450_8AtomId =
      pl.atomAddr lanon_0e93aae8a0e82aa84a1b3de7af9ca450_8Atom.id :=
    shiftAtomPl_atomAddr_ne pl decryptSignalAtom.id decWin0000Atom.id _ 0x0000 (by decide)
  rw [hwvt_eq, show (spF + 0xeb0#64) - 0x21#64 = spF + 0xe8f#64 by bv_omega,
      show rb0.sp - 0x70#64 = spF + 0xea0#64 by dsimp only [spF]; bv_omega]
  refine reaches_forget_u64 spF 0#64 (by sep_frame; exact Entails.rfl)
    (reaches_forget_u8 (spF + 0x2e8#64) 0#8 (by sep_frame; exact Entails.rfl) ?_)
  merge_seg spF [8, 0xb8]
  merge_seg (spF + 0x140#64) [0x1a8, 1, 7]
  refine reaches_blr_call (rb := rCallL) (cap := rem) (nextPc := pl.atomAddr decryptSignalAtom.id + 0x0074#64)
    (hstore.load_session_ok sessPtr remotePtr physAvail slotsAvail) hspF_al
    (by dsimp only [rCallL]; exact decSub_ret_eq pl decWin0000Atom 0x0000 0x0074 0x0074)
    (by dsimp only [loadSessionSpec, boxed24AddrTraitSpec, rem]; omega)
    (by dsimp only [loadSessionSpec, boxed24AddrTraitSpec]
        rw [show rCallL.sp = spF from rfl, pure_eq_emp ⟨rfl, rfl, by dsimp [bug37DecPhys] at hpa_in; omega, by dsimp [bug37DecSlots] at hsa_in; omega⟩, emp_sepConj]
        sep_frame; exact Entails.rfl)
    fun rRetL1 hcsL1 => ?_
  rw [show rCallL.sp = spF from rfl]; dsimp only [loadSessionSpec, boxed24AddrTraitSpec]; sym_open_inv as ⟨hvtL⟩
  refine reaches_pers_extract hstore.vt_load_session ?_; dsimp only [DynFutureVtableLoaded]; sym_open_inv as ⟨_⟩
  refine reaches_with_decSub decWin0000Atom 0x0000 0x0074 hpl hctx decWin0000Atom_ok rfl fun hsub2 _ => ?_
  have _ := hsub2; have l1_sp := hcsL1.sp_eq; have l1_27 := hcsL1.x27_eq
  have hrL1 : rRetL1 = { rRetL1 with sp := spF, x1 := pl.atomAddr loadSessionFutVtAtom.id } := by
    cases rRetL1; dsimp only [rCallL] at l1_sp hvtL ⊢; rw [l1_sp, hvtL]
  rw [hrL1]; sym_steps 6; sym_step; sym_bind_regs rPollL
  (apply reaches_clean_ctx ctx; (case h => infer_instance); (case hdup => sep_cancel))
  sep_rw [cliAddressOwn_as_ref m.Block remotePtr dqR rName rDev]
  have hs610_al : (spF + 0x610#64).toNat % 8 = 0 := by dsimp only [spF]; bv_omega
  have hs610_368 : (spF + 0x610#64).toNat + 368 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  refine reaches_blr_call (rb := rPollL) (cap := rem) (nextPc := pl.atomAddr decryptSignalAtom.id + 0x0090#64)
    (hstore.poll_load_session_ok (spF + 0x610#64) rRetL1.x0 sessPtr remotePtr .full dqR .full
      entries chSess rName rDev (physAvail - mallocPhysCost 24) (slotsAvail - mallocSlotsCost 24))
    hspF_al (by dsimp only [rPollL]; exact decSub_ret_eq pl decWin0000Atom 0x0000 0x0090 0x0090)
    (by dsimp only [loadSessionPollSpec, rem]; omega)
    (by dsimp only [loadSessionPollSpec]
        rw [show rPollL.sp = spF from rfl, pure_eq_emp ⟨rfl, rfl, hs610_al, hs610_368, hrName_le, hdvr_sess, hdeser_sess,
          by dsimp [bug37DecPhys] at hpa_in; omega, by dsimp [bug37DecSlots] at hsa_in; omega⟩, emp_sepConj]
        sep_frame; exact Entails.rfl)
    fun rRetL2 hcsL2 => ?_
  rw [show rPollL.sp = spF from rfl]; dsimp only [loadSessionPollSpec]; sym_open_inv as ⟨paL, saL, hpaL, hsaL⟩
  have l2_sp := hcsL2.sp_eq; have l2_19 := hcsL2.x19_eq; have l2_27 := hcsL2.x27_eq
  dsimp only [rPollL, rCallL] at l1_27 l2_sp l2_19 l2_27
  have hs_l2 := simdV10To15Eq_step (simdV10To15Eq_upd (simdV10To15Eq_step (simdV10To15Eq_upd (simdV10To15Eq_refl rb0)) hcsL1)) hcsL2
  -- Stage 2: unpack LoadSessionPollResultOwn (`some (some ([], some sd))`) & copy/drop (+0x0090 -> +0x013c)
  rw [hload]
  sep_rw [sepImp_mp_swap (CliAddressRef m.Block remotePtr dqR rName rDev) (CliAddressOwn m.Block remotePtr dqR rName rDev)]
  dsimp only [LoadSessionPollResultOwn, SessionRecordRawOwn, RustVecVecU8Own, RustVecU8SliceOwn]
  sym_open_inv as ⟨prevCap, prevBuf, _, _, _, hpv_lt, hpv_24, hpv_ne, hpv_al, hpv_bnd⟩
  simp only [List.length_nil, Nat.sub_zero, Nat.mul_zero, BitVec.add_zero, ↓reduceIte, emp_sepConj]
  have hrel_sd : OptSessionStructureOwn m.Block ((spF + 0x610#64) + 0x18#64) .full (some sd) ⊢
      ∃ₛ (wOpt0 : BitVec 64) (bs336 : List (BitVec 8)),
        ⌜IsVecCapWord wOpt0 ∧ bs336.length = 336⌝ ∗
        ptsToU64 (spF + 0x628#64) .full wOpt0 ∗ ptsTo (spF + 0x630#64) .full bs336 ∗
        ((ptsToU64 (spF + 0x158#64) .full wOpt0 ∗ ptsTo (spF + 0x160#64) .full bs336) -∗
          SessionStructureOwn m.Block (spF + 0x158#64) .full sd) := by
    rw [show (spF + 0x610#64) + 0x18#64 = spF + 0x628#64 by bv_omega,
        show OptSessionStructureOwn m.Block (spF + 0x628#64) .full (some sd) =
          SessionStructureOwn m.Block (spF + 0x628#64) .full sd by delta OptSessionStructureOwn; rfl]
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
      relocHead_sessionStructure m.Block sd (spF + 0x628#64) (spF + 0x158#64) hs158_344
  sep_rw [hrel_sd]; sym_open_inv as ⟨wOpt0, bs336, hwOpt, hl336⟩
  let bs348 := leBytes32 0#32 ++ leBytes64 wOpt0 ++ bs336
  have hl348 : bs348.length = 348 := by dsimp only [bs348]; simp [hl336]
  have h620_pack : (ptsToU64 ((spF + 0x610#64) + 16#64) .full 0#64 ∗ ptsToU64 (spF + 0x628#64) .full wOpt0 ∗ ptsTo (spF + 0x630#64) .full bs336) =
      (ptsToU32 (spF + 0x620#64) .full 0#32 ∗ Words36At (spF + 0x624#64) (bs348.take 36) ∗ ptsTo (spF + 0x648#64) .full (bs348.drop 36)) := by
    rw [show (spF + 0x610#64) + 16#64 = spF + 0x620#64 by bv_omega, split_u64_zero_u32_pair (spF + 0x620#64)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    rw [sepConj_assoc]
    apply congrArg (ptsToU32 (spF + 1568#64) .full 0#32 ∗ ·)
    dsimp only [ptsToU32, ptsToU64]
    have ha1 := (ptsTo_append (addr := spF + 1576#64) (dq := .full) (bs1 := leBytes64 wOpt0) (bs2 := bs336) (by simp [hl336])).symm
    simp only [show (leBytes64 wOpt0).length = 8 by simp, BitVec.add_assoc, BitVec.reduceAdd] at ha1
    have ha2 := (ptsTo_append (addr := spF + 1572#64) (dq := .full) (bs1 := leBytes32 0#32) (bs2 := leBytes64 wOpt0 ++ bs336) (by simp [hl336])).symm
    simp only [show (leBytes32 0#32).length = 4 by simp, BitVec.add_assoc, BitVec.reduceAdd] at ha2
    rw [ha1, ha2, ← List.append_assoc]; change ptsTo (spF + 1572#64) .full bs348 = _
    conv_lhs => rw [(List.take_append_drop 36 bs348).symm]
    rw [ptsTo_append (addr := spF + 1572#64) (dq := .full) (by simp [hl348]),
        show (bs348.take 36).length = 36 by simp [hl348], ptsTo_eq_words36 (spF + 1572#64) (by simp [hl348])]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_apply_sub
    (Entails.trans (Entails.of_eq (AtomSep.pers_dup ctx)) (sepConj_mono_right ctx hstore.vt_load_session))
    (by sep_frame; exact Entails.rfl) ?_
  dsimp only [DynFutureVtableLoaded]; sym_open_inv as ⟨_⟩
  refine reaches_apply_sub (Entails.of_eq h620_pack) (by simp only [sepConj_assoc]; sep_frame; exact Entails.rfl) ?_
  have hpv_cap : IsVecCapWord (BitVec.ofNat 64 prevCap) := by
    have htn : (BitVec.ofNat 64 prevCap).toNat = prevCap := Nat.mod_eq_of_lt (by omega)
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> have ht := congrArg BitVec.toNat h <;> rw [htn] at ht
    · rw [show vecNoneNicheWord.toNat = 2 ^ 64 - 1 by decide] at ht; omega
    · rw [show resultOkNeg2Word.toNat = 2 ^ 64 - 2 by decide] at ht; omega
    · rw [show (-3#64 : BitVec 64).toNat = 2 ^ 64 - 3 by decide] at ht; omega
  have hpv_ne123 := isVecCapWord_ne_neg123 hpv_cap
  split_seg (spF + 0x320#64) [0x28, 312, 16, 16, 4, 0x16c]
  dsimp only [Words36At]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_with_decSub decWin0000Atom 0x0000 0x0090 hpl hctx decWin0000Atom_ok rfl fun hsub3 hven3 => ?_
  have _ := hsub3; have _ := hven3 decWin0000Atom.id 0x10c
  have hrL2 : rRetL2 = { rRetL2 with sp := spF, x19 := spF + 0x610#64, x27 := sretPtr } := by
    cases rRetL2; dsimp only at l2_sp l2_19 l2_27 l1_27 ⊢; rw [l2_sp, l2_19, l2_27.trans l1_27]
  rw [hrL2]; sym_steps 2; sym_branch hbr3
  · sym_steps 12
    have _ : spF + 0x348#64 ≠ 0#64 := by bv_omega
    have _ : spF + 0x648#64 ≠ 0#64 := by bv_omega
    have _ : (spF + 0x348#64).toNat + 312 ≤ (spF + 0x648#64).toNat := by bv_omega
    have hl312 : (bs348.drop 36).length = 312 := by simp [hl348]
    sym_call (liftDecSymOk decWin0000Atom 0x0000 (memcpy_in_rd .full (bs348.drop 36) hpl hctx))
    have hs1 := simdV10To15Eq_step (simdV10To15Eq_upd hs_l2) ‹CalleeSavedPreserved _ _›
    sym_steps 3; exit_dec_sub pl ctx 0x011c#64; sym_bind_regs rPreD
    refine opt_drop_at_011c (rb := rPreD) (rem := rem) hpl hctx hstore.fut_drop_noop_ok hspF_al rfl
      (by rw [show rPreD.sp = spF from rfl]; sep_frame; exact Entails.rfl) fun rD hcsD => ?_
    rw [show rPreD.sp = spF from rfl]
    refine reaches_forget_boxed24 rRetL1.x0 sessPtr remotePtr 1#8 (by sep_frame; exact Entails.rfl) fun hfut_ne => ?_
    have _ := hfut_ne
    refine reaches_with_decSub decWin0000Atom 0x0000 0x0128 hpl hctx decWin0000Atom_ok rfl fun hsub4 hven4 => ?_
    have _ := hsub4; have _ := hven4 decWin0000Atom.id 0x138
    have hrD : rD = { rD with
        sp := spF, x19 := rRetL1.x0, x20 := BitVec.ofNat 64 prevCap, x21 := 0#64,
        x22 := pl.atomAddr loadSessionFutVtAtom.id, x23 := spF + 0x610#64, x25 := prevBuf, x27 := sretPtr } := by
      have p0 := hcsD.sp_eq; have p19 := hcsD.x19_eq; have p20 := hcsD.x20_eq; have p21 := hcsD.x21_eq
      have p22 := hcsD.x22_eq; have p23 := hcsD.x23_eq; have p25 := hcsD.x25_eq; have p27 := hcsD.x27_eq
      cases rD; dsimp only [rPreD] at p0 p19 p20 p21 p22 p23 p25 p27 ⊢
      rw [p0, p19, p20, p21, p22, p23, p25, p27]; rfl
    rw [hrD]; sym_steps 1; sym_branch _hsz24; sym_steps 2
    sym_call (liftDecSymOk decWin0000Atom 0x0000 (dealloc_no_refund_in_hrm_ctx m rRetL1.x0 24 paL saL hpl hrt hm))
    have hs2 := simdV10To15Eq_step (simdV10To15Eq_upd (simdV10To15Eq_step hs1 hcsD)) ‹CalleeSavedPreserved _ _›
    exit_dec_sub pl ctx 0x013c#64; sym_bind_regs r13c
    (apply reaches_clean_ctx ctx; (case h => infer_instance); (case hdup => sep_cancel))
    refine reaches_forget_u64 (spF + 0x2f0#64) rRetL1.x0 (by sep_frame; exact Entails.rfl)
      (reaches_forget_u64 (spF + 0x2f8#64) _ (by sep_frame; exact Entails.rfl)
        (reaches_forget_u64 (spF + 0x610#64) (BitVec.ofNat 64 prevCap) (by sep_frame; exact Entails.rfl)
          (reaches_forget_u64 (spF + 0x618#64) prevBuf (by sep_frame; exact Entails.rfl)
            (reaches_forget_ptsTo_len (spF + 0x620#64) 4 (bs := leBytes32 0#32) rfl (by dsimp only [ptsToU32]; sep_frame; exact Entails.rfl)
              (reaches_forget_words36 (spF + 0x624#64) (bs := bs348.take 36) (by simp [hl348])
                (by dsimp only [Words36At, ptsToU32, ptsToU128]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl)
                (reaches_forget_ptsTo_len (spF + 0x648#64) 312 hl312 (by sep_frame; exact Entails.rfl) ?_))))))
    rw [decHighUninit_eq]
    merge_seg (spF + 0x140#64) [0x1b0, 8, 8]
    merge_seg (spF + 0x610#64) [8, 8, 4, 36, 312, 0x720]
    -- Stage 3: loaded-session move & dispatch (+0x013c -> +0x0200)
    split_seg spF [0x58, 8, 0x18, 8, 0x18, 8, 4, 4, 0x18]
    split_seg (spF + 0x140#64) [16, 4, 16, 16, 4, 312, 0x50]
    split_seg (spF + 0x4a4#64) [0x12c, 8, 4, 1, 3, 8, 8, 8, 8, 8, 8]
    sep_rw [signalMessage_peek_ver m.Block smPtr dqSm sm smAddrs]; sym_open_inv as ⟨hsm_120⟩
    have _ : (smPtr + 0x70#64).toNat + 1 ≤ 2 ^ 64 := by bv_omega
    refine reaches_with_decSub decWin0000Atom 0x0000 0x013c hpl hctx decWin0000Atom_ok rfl fun hsub5 hven5 => ?_
    have _ := hsub5; have _ := hven5 decWin0000Atom.id 0x1a4
    sym_steps 1; sym_branch hbr2
    · sym_steps 2; sym_branch hbr1
      · exfalso; exact hpv_ne123.2.2 (beq_iff_eq.mp hbr1)
      · sym_steps 13
        have _ : spF + 0x178#64 ≠ 0#64 := by bv_omega
        have _ : spF + 0x348#64 ≠ 0#64 := by bv_omega
        have _ : (spF + 0x178#64).toNat + 312 ≤ (spF + 0x348#64).toNat := by bv_omega
        sym_call (liftDecSymOk decWin0000Atom 0x0000 (memcpy_in_rd .full (bs348.drop 36) hpl hctx))
        have hs3 := simdV10To15Eq_step (simdV10To15Eq_upd (simdV10To15Eq_upd hs2)) ‹CalleeSavedPreserved _ _›
        have h154_pack : (ptsToU128 (spF + 0x154#64) .full (word128OfBytesLE (bs348.take 36) 0) ∗
            ptsToU128 (spF + 0x164#64) .full (word128OfBytesLE ((bs348.take 36).drop 16) 0) ∗
            ptsToU32 (spF + 0x174#64) .full (word32OfBytesLE ((bs348.take 36).drop 32) 0) ∗
            ptsTo (spF + 0x178#64) .full (bs348.drop 36)) =
            (ptsToU32 (spF + 0x154#64) .full 0#32 ∗ ptsToU64 (spF + 0x158#64) .full wOpt0 ∗ ptsTo (spF + 0x160#64) .full bs336) := by
          have hw36 := (ptsTo_eq_words36 (spF + 0x154#64) (bs := bs348.take 36) (by simp [hl348])).symm
          dsimp only [Words36At] at hw36; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hw36
          rw [← sepConj_assoc, ← sepConj_assoc,
              show ((ptsToU128 (spF + 0x154#64) .full (word128OfBytesLE (bs348.take 36) 0) ∗
                ptsToU128 (spF + 0x164#64) .full (word128OfBytesLE ((bs348.take 36).drop 16) 0)) ∗
                ptsToU32 (spF + 0x174#64) .full (word32OfBytesLE ((bs348.take 36).drop 32) 0)) =
                (ptsToU128 (spF + 0x154#64) .full (word128OfBytesLE (bs348.take 36) 0) ∗
                  ptsToU128 (spF + 0x164#64) .full (word128OfBytesLE ((bs348.take 36).drop 16) 0) ∗
                  ptsToU32 (spF + 0x174#64) .full (word32OfBytesLE ((bs348.take 36).drop 32) 0)) by sep_perm, hw36]
          have happ := (ptsTo_append (addr := spF + 0x154#64) (dq := .full) (bs1 := bs348.take 36) (bs2 := bs348.drop 36) (by simp [hl348])).symm
          rw [show (bs348.take 36).length = 36 by simp [hl348], List.take_append_drop] at happ
          simp only [BitVec.add_assoc, BitVec.reduceAdd] at happ; rw [happ]; dsimp only [bs348]
          rw [List.append_assoc, ptsTo_append (addr := spF + 0x154#64) (dq := .full) (by simp [hl336]),
              ptsTo_append (addr := (spF + 0x154#64) + BitVec.ofNat 64 (leBytes32 0#32).length) (dq := .full) (by simp [hl336])]
          simp only [show (leBytes32 0#32).length = 4 by simp, show (leBytes64 wOpt0).length = 8 by simp, BitVec.add_assoc, BitVec.reduceAdd]; rfl
        refine reaches_apply_sub (Entails.of_eq h154_pack) (by dsimp only [ptsToU32, ptsToU128]; simp only [sepConj_assoc]; sep_frame; exact Entails.rfl) ?_
        sym_steps 21; sym_branch hopt_none
        · exfalso; exact (isVecCapWord_ne_neg123 hwOpt).2.2 (beq_iff_eq.mp hopt_none)
        · exit_dec_sub pl ctx 0x0200#64; sym_bind_regs r0200
          sep_rw [sepImp_mp_swap (ptsToU8 (smPtr + 0x70#64) dqSm sm.messageVersion) (SignalMessageOwn m.Block smPtr dqSm sm smAddrs)]
          sep_rw [sepImp_mp_swap (ptsToU64 (spF + 0x158#64) .full wOpt0 ∗ ptsTo (spF + 0x160#64) .full bs336) (SessionStructureOwn m.Block (spF + 0x158#64) .full sd)]
          refine reaches_apply_sub (pack_empty_vecVec_from_parts m.Block (spF + 0x140#64) prevBuf prevCap (by bv_omega) hpv_lt hpv_24 hpv_ne hpv_al hpv_bnd)
            (by dsimp only [ptsToU32]; sep_frame; exact Entails.rfl)
            (reaches_forget_ptsTo_len (spF + 0x348#64) 312 (bs := bs348.drop 36) hl312 (by sep_frame; exact Entails.rfl)
              (reaches_forget_words36 (spF + 0x480#64) (bs := bs348.take 36) (by simp [hl348])
                (by dsimp only [Words36At, ptsToU32, ptsToU128]; sep_frame; exact Entails.rfl) ?_))
          merge_seg (spF + 0x320#64) [0x28, 312, 36, 0x12c]
          -- Stage 4: inline SessionStructure clone (+0x0200 -> +0x0690)
          split_seg spF [8, 0x50]; split_seg (spF + 0x60#64) [8, 0x10]
          split_seg (spF + 0x80#64) [8, 0x10]; split_seg (spF + 0xa8#64) [16, 8]
          split_seg (spF + 0x610#64) [104, 0x4e8, 96, 0x100, 344, 0x88]
          have htr8 : (BitVec.zeroExtend 64 (BitVec.truncate 32 2#64)).truncate 8 = 2#8 := rfl
          have htr8_64 : BitVec.zeroExtend 64 (BitVec.truncate 32 8#64) = 8#64 := rfl
          refine Reaches.mono_pre ?_
            (dec_inline_session_clone m hpool hpl hctx hrt rb0 r0200 spF (sm.messageVersion.zeroExtend 32) rem paL saL sd
              (ptsToUninit sretPtr 48 ∗ ptsToUninit spF 8 ∗ ptsToU64 (spF + 0x58#64) .full sretPtr ∗
                ptsToUninit (spF + 0x68#64) 0x10 ∗ ptsToU64 (spF + 0x78#64) .full localPtr ∗
                ptsToUninit (spF + 0x88#64) 0x10 ∗ ptsToU64 (spF + 0x98#64) .full smPtr ∗
                ptsToUninit (spF + 0xa0#64) 4 ∗ ptsToUninit (spF + 0xb8#64) 8 ∗
                DecArgSlots spF pl smPtr remotePtr localPtr sessPtr idPtr ∗
                RustVecVecU8Own m.Block (spF + 0x140#64) .full [] ∗
                ptsToUninit (spF + 0x2b0#64) 0x50 ∗ DecWakerCtx spF pl ∗ ptsToUninit (spF + 0x318#64) 8 ∗
                ptsToUninit (spF + 0x320#64) 0x2b0 ∗ DecClosureEnv spF smPtr remotePtr ∗
                DecSpeVecOwn m.Block spF false ∗ ptsToUninit (spF + 0x678#64) 0x4e8 ∗
                ptsToUninit (spF + 0xbc0#64) 0x100 ∗ ptsToUninit (spF + 0xe18#64) 0x88 ∗ DecSavedRegs (spF + 0xea0#64) rb0 ∗
                SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗
                CliAddressOwn m.Block remotePtr dqR rName rDev ∗ CliAddressOwn m.Block localPtr dqL lName lDev ∗
                DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
                openatCap ∗ fsEntries .full entries ∗ abortEnv)
              _ hspF_al hf_bnd (by dsimp [rem]; omega) hcl_bnd
              (by dsimp [bug37DecPhys] at hpa_in; omega)
              (by dsimp [bug37DecSlots] at hsa_in; omega)
              rfl rfl (simdV10To15Eq_upd hs3) fun rbCl hcl_sp _ _ => ?_)
          · unfold DecSpeVecOwn
            dsimp only [DecArgSlots, DecWakerCtx, DecSavedRegs, DecClosureEnv,
              ptsToU8, ptsToU32, ptsToU64]
            simp only [BitVec.add_assoc, BitVec.reduceAdd]
            rw [htr8, htr8_64]; sep_perm
          intro sessVer
          have hver_true : (sessVer == sm.messageVersion.zeroExtend 32) = true := by
            dsimp only [sessVer]; rw [hver_eq]; exact beq_self_eq_true _
          rw [hver_true]; simp only [↓reduceIte]
          -- Stage 5: 7 instructions (+0x0690 -> bl try_decrypt_with_state) -> abort!
          split_seg (spF + 0x320#64) [0x1b0, 48, 0xd0]
          sep_rw [cliAddressOwn_as_protocolAddr m.Block remotePtr dqR rName rDev]; sym_open_inv as ⟨rDev32, _⟩
          sep_rw [cliAddressOwn_as_protocolAddr m.Block localPtr dqL lName lDev]; sym_open_inv as ⟨lDev32, _⟩
          refine reaches_apply_sub (habort entries) (by sep_frame; exact Entails.rfl) ?_
          dsimp only [DecClosureEnv]
          refine reaches_with_decSub decWin0690Atom 0x0690 0x000 hpl hctx decWin0690Atom_ok rfl fun hsub6 hven6 => ?_
          have _ := hsub6; have _ := hven6 decWin0690Atom.id 0x1c
          have hrbCl : rbCl = { rbCl with sp := spF } := by cases rbCl; dsimp only at hcl_sp ⊢; rw [hcl_sp]
          have _ : (spF + 0x4d0#64).toNat % 8 = 0 := by dsimp only [spF]; bv_omega
          have _ : (spF + 0x4d0#64).toNat + 48 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
          have _ : bug37TdStack pops ≤ rem := by dsimp [rem]; omega
          have _ : bug37TdPhys pops ≤ paL - SMALL_POOL_ENTRY_PHYS - amortizedSessionClonePhysCost sd := by
            dsimp [bug37DecPhys] at hpa_in; omega
          have _ : bug37TdSlots pops ≤ saL - SMALL_POOL_ENTRY_SLOTS - amortizedSessionCloneSlotsCost sd := by
            dsimp [bug37DecSlots] at hsa_in; omega
          rw [hrbCl]; sym_steps 7
          sym_call (liftDecAtomOk decWin0690Atom 0x0690
            (htry (spF + 0x4d0#64) (spF + 0xcc0#64) remotePtr localPtr smPtr dqR dqL dqSm
              sd sm smAddrs .whisper 0#64 rName rDev32 lName lDev32
              (paL - SMALL_POOL_ENTRY_PHYS - amortizedSessionClonePhysCost sd)
              (saL - SMALL_POOL_ENTRY_SLOTS - amortizedSessionCloneSlotsCost sd)))
          exact reaches_contradict_false (by sep_cancel)
    · exfalso; apply hpv_ne123.2.1; have heq : BitVec.ofNat 64 prevCap + 2#64 = 0#64 := bne_eq_false_iff_eq.mp hbr2
      dsimp only [resultOkNeg2Word]; bv_omega
  · exfalso; apply hpv_ne123.1; have heq : BitVec.ofNat 64 prevCap + 3#64 = 0#64 := bne_eq_false_iff_eq.mp hbr3
    bv_omega

end

end BugInjection.Proofs.Computational.NatTail.Bug37Decrypt
