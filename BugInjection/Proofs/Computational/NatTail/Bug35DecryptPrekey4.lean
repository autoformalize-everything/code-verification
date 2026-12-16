/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib -- proof-setup: allow-public-import
public import VerifiedLibraries.Mallocng -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HrmSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsTypes -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt3f1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0 -- proof-setup: allow-public-import
public import BugInjection.Proofs.Computational.NatTail.Bug35DecryptPrekey1 -- proof-setup: allow-public-import
public import BugInjection.Proofs.Computational.NatTail.Bug35DecryptPrekey3 -- proof-setup: allow-public-import
import VerifiedLibraries.MuslRust
import LibsignalBinary.Proofs.Common.RflKernel
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Protocol.DropGlue
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol2
import LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout
import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs
import LibsignalBinary.Proofs.Cli.HandshakeBase
import LibsignalBinary.Proofs.Cli.HandshakeClone0
import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3a1
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3a2
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3b1
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront1
import LibsignalBinary.Proofs.Cli.RatchetDefs
import LibsignalBinary.Proofs.Cli.RatchetDrop1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt2
import LibsignalBinary.Proofs.Cli.RatchetEncrypt3
import LibsignalBinary.Proofs.Cli.SmallClonePool1
import LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom
import BugInjection.Proofs.Computational.NatTail.Bug35DecryptPrekeySubAtoms
import BugInjection.Proofs.Computational.NatTail.Bug35DecryptPrekey2
import GeneratedLean.CliAtoms

/-!
# `Natural/Bug35` `message_decrypt_prekey` Stage B Tail & Top-Level `decrypt_prekey`

Proves the Stage B decrypt, `SessionRecord::set_session_state`, `save_identity`, `store_session`,
`SessionRecord` drop, and epilogue (`+0x1554` → `ret`), then composes Stages A + B with
`bug35_decrypt_prekey_of_closure_ok` to establish `bug35_handshake_decrypt_prekey_ok`
(`CliHrmLoadedCtx`-free).
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 20000

public section

namespace BugInjection.Proofs.Computational.NatTail.Bug35DecryptPrekey4

open Arm64
open Arm64.Process (ProcessOutcome)
open LibsignalBinary.Proofs.Runtime.Defs (openatCap)
open AtomSep (
  SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved AbiCallOk
  CodeAtomLoaded StackBelow Reaches emp regsOwn ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToU128
  ptsToUninit fdCredit fsEntries emp_sepConj sepConj_emp sepConj_assoc sepConj_comm
  sepConj_mono sepConj_mono_left sepConj_mono_right sepConj_elim_right
  pure_sepConj_intro_left sepExists_intro ptsTo_append
)
open AtomSep.ObjLink (CodeAtom LinkPlacement)
open VerifiedLibraries.MuslRust (memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoGames.LibsignalSessionApi (PreKeySignalMessage)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open LibsignalBinary.Generated.Cli (
  cst8Atom lanon_003f00a79e91920624d59726495b7b90_51Atom
  lanon_f338034f43cf1bed19add95adef97012_1Atom
)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  resultOkNeg2Word RustVecU8Own RustVecU8SliceOwn RustVecVecU8Own
  ProtoSessionData SessionStructureOwn OptSessionStructureOwn SessionRecordRawOwn
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (MaxLogOffCtx)
open scoped LibsignalBinary.Proofs.Common.RflKernel
open LibsignalBinary.Proofs.Cli.Coins (CoinsState)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (handshakeDecryptPrekeySym)
open LibsignalBinary.Proofs.Cli.HrmSpecs (
  DirChanges HrmEval CliHrmModelOps handshakeDecryptPrekeySpec
)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (
  addressTextBytes CliAddressRef CliAddressOwn PreKeySignalMessageOwn
  PollReadyUnitResultOwn PollReadyVecResultOwn DirOwn CliHwStorageInv
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps CliExtProtocol)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol2 (
  setSessionStateRawSpec_frameX16 setSessionStateRawSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (
  sessionStoreVtAtom identityStoreVtAtom saveIdentityFutVtAtom storeSessionFutVtAtom
  saveIdentityPollAtom storeSessionPollAtom cliDropGlueGetIdentityClosureAtom
  StoresTraitVtablesLoaded saveIdentitySym storeSessionSym noopRetSpec
  noopRetSpec_frameX16 noopRetSpec_frameX30 DirValidRead dirUpsert identitiesDirBytes
  evalPeerIdentity PollReadyBoolResultOwn
  cliAddressOwn_to_protocolAddressOwn protocolAddressOwn_to_cliAddressOwn
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs (
  saveIdentitySpec storeSessionSpec boxed32Ptr3TraitSpec
  saveIdentityPollSpec storeSessionPollSpec
  boxed32Ptr3TraitSpec_frameX16 boxed32Ptr3TraitSpec_frameX30
  saveIdentityPollSpec_frameX16 saveIdentityPollSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliStoresSpqrOps CliExtStoresSpqr)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0 (
  evalTryDecryptWithState
  tryDecryptPhysCost tryDecryptSlotsCost tryDecryptStackNeed
  tryDecryptWithStateSpec tryDecryptWithStateSpec_frameX16 tryDecryptWithStateSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt3f1 (ProtocolAddrFmtOk SpqrRecvPanicOk)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0 (
  evalTryDecryptWithState_dev32_eq
  MdpSavedRegs SimdV10To15Eq simdV10To15Eq_refl simdV10To15Eq_step
  boxedFut32Ptr3_to_raw handshakeDecPrekeyPhys handshakeDecPrekeySlots
  handshakeDecPrekeyStack
  tryDecryptPhysCost_le_linear tryDecryptSlotsCost_le_const
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyOuter (
  MdpWakerCtxOwn MdpEnvOwn messageDecryptPrekeyClosureStack
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1 (
  zext128_trunc64
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a (
  uninit_merge reaches_forget_at
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3a1 (reaches_forget_argsBlock)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3a2 (uninit_merge_off)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3b1 (
  neg3_add3_ne_zero split_vec24_4_16_4
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront1 (
  MdpFrontArgs MdpArgsBlock regs_eq_of_fields simdV10To15Eq_upd sepImp_mp_swap
  reaches_pers_extract reaches_bupd_sub reaches_with_fut_vt cs_of_fields split_uninit
)
open LibsignalBinary.Proofs.Cli.HandshakeClone0 (
  pure_eq_emp reaches_mat_uninit ofNat64_eq_zero_iff reloc_vecU8
)
open LibsignalBinary.Proofs.Cli.RatchetDefs (
  mallocPhysCost_le_linear mallocSlotsCost_le_const
  amortizedSessionClonePhysCost amortizedSessionCloneSlotsCost
)
open LibsignalBinary.Proofs.Cli.RatchetDrop1 (
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  dealloc_no_refund_in_rt_ctx reaches_forget_vecHdr24 ofNat64_add_one_ne_zero
)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (
  relocAt_of_relocHead relocHead_sessionStructure reaches_blr_call
)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt2 (reaches_forget_ptsTo_len)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt3 (
  readSlice_zero_leBytes128_pair word128OfBytesLE_leBytes128_pair_0
  word128OfBytesLE_leBytes128_pair_16 reaches_apply_sub sessionStructure_peek_cap
)
open LibsignalBinary.Proofs.Cli.SmallClonePool1 (SMALL_POOL_ENTRY_PHYS SMALL_POOL_ENTRY_SLOTS)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (
  shiftAtomPl shiftAtomAddr checkSubCodeAtom
)
open BugInjection.Proofs.Computational.NatTail.Bug35DecryptPrekeySubAtoms (
  bug35MdpClosureAtom b35Win0000Atom b35Win0000Atom_ok b35Win0210Atom b35Win0210Atom_ok
  b35Win03e8Atom b35Win03e8Atom_ok b35Win0a48Atom b35Win0a48Atom_ok
  b35Win1370Atom b35Win1370Atom_ok b35Win167cAtom b35Win167cAtom_ok
  b35Win34b4Atom b35Win34b4Atom_ok b35Win35c4Atom b35Win35c4Atom_ok
)
open BugInjection.Proofs.Computational.NatTail.Bug35DecryptPrekey1 (
  Bug35DecPrekeyPlacement Bug35DecPrekeyCtx b35_ctx_stores_vt b35_memcpy_uninit_ok
  bug35DecPrekeyDom bug35DecPrekeyEval bug35DecPrekeyEval_eq_ok
  bug35_drop_session_structure_ok bug35_try_decrypt_with_state_ok
  Bug35MdpFutureInitOwn Bug35MdpClosureReadyPost bug35MdpClosureSpec
  bug35_decrypt_prekey_of_closure_ok liftB35SymOk liftB35AtomOk
  reaches_with_b35Sub
)
open BugInjection.Proofs.Computational.NatTail.Bug35DecryptPrekey2 (
  B35FrontArgsValid b35_stageA_entry_to_08a0 exit_b35Sub
)
open BugInjection.Proofs.Computational.NatTail.Bug35DecryptPrekey3 (
  Bug35SmallPool B35PostClonePre b35_stageB_clone_to_1554
)

attribute [local irreducible] CliHwStorageInv

attribute [local simp]
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  setSessionStateRawSpec_frameX16 setSessionStateRawSpec_frameX30
  tryDecryptWithStateSpec_frameX16 tryDecryptWithStateSpec_frameX30
  boxed32Ptr3TraitSpec_frameX16 boxed32Ptr3TraitSpec_frameX30
  saveIdentityPollSpec_frameX16 saveIdentityPollSpec_frameX30
  noopRetSpec_frameX16 noopRetSpec_frameX30
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  LibsignalBinary.Proofs.Protocol.DropGlue.dropGlueSessionStructureSpec_frameX16
  LibsignalBinary.Proofs.Protocol.DropGlue.dropGlueSessionStructureSpec_frameX30
  readSlice_zero_leBytes128_pair word128OfBytesLE_leBytes128_pair_0
  word128OfBytesLE_leBytes128_pair_16

/-! ## 1. Auxiliary Sub-Atom (`+0x0530` `prev.cap ≠ 0` dealloc), Vtable Slots, & Helpers -/

private def b35Win0530Atom : CodeAtom where
  id := { unit := "__b35_mdp", idx := 0x0530 }
  align := 4
  bytes := ([
    0x8b080508#32, 0xaa1503e0#32, 0x52800102#32, 0xd37df101#32,
    0x94000000#32, 0x92800037#32, 0x14000c1f#32
  ] : List (BitVec 32)).flatMap leBytes32
  relocs := [
    { offset := 0x10, kind := .call26,
      target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 }
  ]

private theorem b35Win0530Atom_ok :
    checkSubCodeAtom bug35MdpClosureAtom b35Win0530Atom 0x0530 = true := by
  rfl_kernel

local macro "exit_b35_to " c:term:max targetOff:term : tactic =>
  `(tactic| (apply exit_b35Sub $c $targetOff; on_goal 1 => (dsimp only [shiftAtomPl, shiftAtomAddr]; simp only [BEq.rfl, ↓reduceIte, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]; try rfl)))

private theorem b35_vt_save_identity {pl : LinkPlacement} {ctx : SepProp}
    (h : ctx ⊢ Bug35DecPrekeyCtx pl) :
    ctx ⊢ ptsToU64 (pl.atomAddr identityStoreVtAtom.id + 0x28#64) .discarded
      (pl.symAddr saveIdentitySym) :=
  Entails.trans (b35_ctx_stores_vt h) (by unfold StoresTraitVtablesLoaded; dsimp only; sep_cancel)

private theorem b35_vt_store_session {pl : LinkPlacement} {ctx : SepProp}
    (h : ctx ⊢ Bug35DecPrekeyCtx pl) :
    ctx ⊢ ptsToU64 (pl.atomAddr sessionStoreVtAtom.id + 0x20#64) .discarded
      (pl.symAddr storeSessionSym) :=
  Entails.trans (b35_ctx_stores_vt h) (by unfold StoresTraitVtablesLoaded; dsimp only; sep_cancel)

private theorem reaches_with_b35MaxLog {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (subAtom : CodeAtom) (startOff : Nat)
    {ctx P R : SepProp} [SepPersistent ctx] {pc : BitVec 64} {post : BitVec 64 → SepProp}
    (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hperm : P ⊢ ctx ∗ R := by sep_frame; exact Entails.rfl)
    (hk : Reaches onExit pc (ctx ∗
      ptsToU64 ((shiftAtomPl pl bug35MdpClosureAtom.id subAtom.id startOff).symAddr
        "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER") .discarded 0#64 ∗ R) post) :
    Reaches onExit pc P post := by
  rw [LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom.shiftAtomPl_symAddr_apply] at hk
  exact Reaches.mono_pre hperm (reaches_pers_extract hlog (hperm := Entails.rfl) hk)

private theorem split_tail40_4_32_4 (p : BitVec 64) {bs : List (BitVec 8)} (h : bs.length = 40) :
    ptsTo p .full bs =
      (ptsToU32 p .full (word32OfBytesLE bs 0) ∗
        ptsTo (p + 4#64) .full
          (leBytes128 (word128OfBytesLE (bs.drop 4) 0) ++
            leBytes128 (word128OfBytesLE (bs.drop 20) 0)) ∗
        ptsToU32 (p + 36#64) .full (word32OfBytesLE (bs.drop 36) 0)) := by
  have h4 := LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront1.split_tail40_for_exit p h
  rw [show p + 20#64 = (p + 4#64) + 16#64 by bv_omega,
      ← sepConj_assoc (ptsToU128 (p + 4#64) .full _),
      LibsignalBinary.Proofs.Cli.RatchetEncrypt3.ptsToU128_pair_eq] at h4
  exact h4

private theorem forget_ptsTo_len_eq (p : BitVec 64) (bs : List (BitVec 8)) (n : Nat)
    (hl : bs.length = n) : ptsTo p .full bs ⊢ |==> ptsToUninit p n := by
  rw [← hl]; exact AtomSep.ptsTo_uninit_of_full p bs

private theorem mul24_eq (cap : Nat) (h : 24 * cap < 2 ^ 63) :
    (BitVec.ofNat 64 cap + BitVec.ofNat 64 cap <<< 1) <<< 3 = BitVec.ofNat 64 (24 * cap) := by
  apply BitVec.eq_of_toNat_eq
  have h1 : cap < 2 ^ 64 := by omega
  have h2 : 2 * cap < 2 ^ 64 := by omega
  have h3 : cap + 2 * cap < 2 ^ 64 := by omega
  have h4 : 24 * cap < 2 ^ 64 := by omega
  have hsh1 : cap * 2 ^ 1 = 2 * cap := by omega
  have hsh3 : (cap + 2 * cap) * 2 ^ 3 = 24 * cap := by omega
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt h1, Nat.shiftLeft_eq, hsh1, Nat.mod_eq_of_lt h2]
  rw [Nat.mod_eq_of_lt h3, hsh3, Nat.mod_eq_of_lt h4]

/-! ## 2. Stage B Part 1 (`+0x1554` → `+0x3510`): `try_decrypt_with_state` & `set_session_state` -/

set_option maxHeartbeats 500000 in
private theorem b35_try_decrypt_to_3510 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (a : MdpFrontArgs)
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {abortPre Frame : SepProp}
    (hp : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (hfmt_ok : ProtocolAddrFmtOk onExit pl ctx m pops)
    (hspqr_panic : SpqrRecvPanicOk onExit pl ctx m F K pops abortPre)
    {rb0 rb : MachineRegs} {rem pa sa : Nat} {nextPtr : BitVec 64}
    {dqCt dqR dqL dqTape : Dfrac} {pm : PreKeySignalMessage}
    {innerAddrs : Option (List (BitVec 8))}
    {rName : List (BitVec 8)} {rDev : BitVec 8} {lName : List (BitVec 8)} {lDev : BitVec 8}
    {tape : List (BitVec 8)} {sd sd'' : ProtoSessionData} {pt : List (BitVec 8)}
    {post : BitVec 64 → SepProp}
    (hpl : Bug35DecPrekeyPlacement pl) (hndef_mc : pl.undefWeak "memcpy" = false)
    (hctx : ctx ⊢ Bug35DecPrekeyCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ m.Ctx) (hlog : ctx ⊢ MaxLogOffCtx pl)
    (ha : B35FrontArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3312 ≤ rb0.sp.toNat)
    (hrem : 432 + tryDecryptStackNeed m pops + pops.callStack ≤ rem)
    (hsm_addrs : innerAddrs = pm.message.addresses)
    (htry_bnd : LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0.TryDecryptWithStateBounded
      F K pops sd pm.message rName lName tape)
    (htd_pred : pops.tryDecryptPred sd pm.message .preKey rName rDev lName lDev tape)
    (hset : pops.allowSetSessionState) (hevict : pops.dhRatchetEvict = true)
    (hcommit : pops.commitSpqrState = true := by rfl)
    (hmlkem : pops.allowMlKem := by trivial)
    (htd_ok : evalTryDecryptWithState F K pops sd pm.message .preKey rName (rDev.zeroExtend 32)
      lName (lDev.zeroExtend 32) tape = .ok (pt, sd''))
    (hpa : tryDecryptPhysCost pops pm.message.ciphertext.length ≤ pa)
    (hsa : tryDecryptSlotsCost pops pm.message.ciphertext.length ≤ sa)
    (hsp : rb.sp = rb0.sp - 0xcf0#64) (hx19 : rb.x19 = a.futPtr)
    (hx20 : rb.x20 = a.pollSretPtr) (hx27 : rb.x27 = (rb0.sp - 0xcf0#64) + 0x220#64)
    (hx29 : rb.x29 = rb0.sp - 0x60#64) (hsimd : SimdV10To15Eq rb0 rb)
    (hk : ∀ pa1 sa1 np' tp' vecBs24 (rOk : MachineRegs),
      pa - tryDecryptPhysCost pops pm.message.ciphertext.length ≤ pa1 →
      sa - tryDecryptSlotsCost pops pm.message.ciphertext.length ≤ sa1 →
      vecBs24.length = 24 →
      rOk.sp = rb0.sp - 0xcf0#64 → rOk.x19 = a.futPtr → rOk.x20 = a.pollSretPtr →
      rOk.x22.truncate 32 = word32OfBytesLE vecBs24 0 → rOk.x25 = a.cxPtr →
      rOk.x27 = (rb0.sp - 0xcf0#64) + 0x220#64 → rOk.x28 = (rb0.sp - 0xcf0#64) + 0x380#64 →
      rOk.x29 = rb0.sp - 0x60#64 → SimdV10To15Eq rb0 rOk →
      let spF := rb0.sp - 0xcf0#64
      Reaches onExit (pl.atomAddr bug35MdpClosureAtom.id + 0x3510#64)
        (ctx ∗ regsOwn rOk ∗ StackBelow spF rem ∗ ptsToUninit a.pollSretPtr 48 ∗
          ptsToUninit a.futPtr 0x70 ∗ MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
          SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] (some sd'') ∗
          ptsToUninit (a.futPtr + 0x250#64) 0x30 ∗ ptsToUninit (a.futPtr + 0x280#64) 24 ∗
          ptsToU32 (a.futPtr + 0x298#64) .full 2#32 ∗ ptsToUninit (a.futPtr + 0x29c#64) 0x24 ∗
          ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗ ptsToUninit (a.futPtr + 0x2c1#64) 0x4cf ∗
          ptsToUninit spF 0xa0 ∗ ptsToU64 (spF + 0xa0#64) .full a.remoteAddrPtr ∗
          ptsToUninit (spF + 0xa8#64) 8 ∗ ptsToU64 (spF + 0xb0#64) .full (a.ctPtr + 0xc8#64) ∗
          ptsToUninit (spF + 0xb8#64) 0x1a8 ∗
          ptsToU128 (spF + 0x260#64) .full (word128OfBytesLE (vecBs24.drop 4) 0) ∗
          ptsToU32 (spF + 0x270#64) .full (word32OfBytesLE (vecBs24.drop 20) 0) ∗
          ptsToUninit (spF + 0x274#64) 0xa0c ∗
          (ptsTo (a.futPtr + 0x280#64) .full vecBs24 -∗
            RustVecU8Own m.Block (a.futPtr + 0x280#64) .full pt) ∗
          PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
          CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
          CliAddressOwn m.Block a.localAddrPtr dqL lName lDev ∗
          CoinsState pl dqTape np' tp' ∗ CliHwStorageInv pl ∗
          MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗ m.Heap pa1 sa1 ∗ Frame) post) :
    Reaches onExit (pl.atomAddr bug35MdpClosureAtom.id + 0x1554#64)
      (B35PostClonePre m a rb0 rb rem pa sa dqCt pm innerAddrs sd ctx
        (CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
          CliAddressOwn m.Block a.localAddrPtr dqL lName lDev ∗
          CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗ Frame)) post := by
  dsimp only [B35PostClonePre]; set spF := rb0.sp - 0xcf0#64
  have hfut_lt : a.futPtr.toNat + 0x790 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
  have hsp_lt : spF.toNat + 0xc80 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have h280_nz : spF + 0x280#64 ≠ 0#64 := by dsimp only [spF]; bv_omega
  have h280_al : (spF + 0x280#64).toNat % 8 = 0 := by dsimp only [spF]; bv_omega
  have h280_48 : (spF + 0x280#64).toNat + 48 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have haa0_nz : spF + 0xaa0#64 ≠ 0#64 := by dsimp only [spF]; bv_omega
  have haa0_al : (spF + 0xaa0#64).toNat % 8 = 0 := by dsimp only [spF]; bv_omega
  rcases ha with ⟨_, _, _, _, _, _, _, _, _, hct_nz, hct_al, hct_248,
    hrem_nz, hrem_al, hloc_nz, hloc_al, _⟩
  sep_rw [cliAddressOwn_to_protocolAddressOwn m.Block a.remoteAddrPtr dqR rName rDev]
  sym_open_inv as ⟨rDev32, hr32⟩
  sep_rw [cliAddressOwn_to_protocolAddressOwn m.Block a.localAddrPtr dqL lName lDev]
  sym_open_inv as ⟨lDev32, hl32⟩
  dsimp only [PreKeySignalMessageOwn]; sym_open_inv as ⟨pad7Pm, _, hpad7Pm⟩
  sep_rw [← uninit_merge_off spF 0xd8 0x1a8 0x130 0x280 0x2d8,
    ← uninit_merge_off spF 0x280 48 0x100 0x2b0 0x130]
  have heval_eq := evalTryDecryptWithState_dev32_eq F K pops sd pm.message .preKey
    rName rDev32 rDev lName lDev32 lDev tape hr32 hl32
  have htd_32 : evalTryDecryptWithState F K pops sd pm.message .preKey
      rName rDev32 lName lDev32 tape = .ok (pt, sd'') := by
    rw [heval_eq]; exact htd_ok
  -- Step 1: try_decrypt_with_state (`+0x1554` -> `+0x167c`)
  refine reaches_with_b35MaxLog b35Win1370Atom 0x1370 hlog (by sep_frame; exact Entails.rfl) ?_
  refine reaches_with_b35Sub b35Win1370Atom 0x1370 0x1e4 hpl hctx b35Win1370Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun [_] hsub1 hven1 => ?_
  have _ := hsub1; have _ := hven1 b35Win1370Atom.id 0x200
  have _ := hspF_al; have _ := hrem
  rw [regs_eq_of_fields rb ({ rb with
      sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr, x27 := spF + 0x220#64,
      x29 := rb0.sp - 0x60#64 })
    (hsp := hsp) (h19 := hx19) (h20 := hx20) (h27 := hx27) (h29 := hx29)]
  sym_steps 7
  have htd_pred32 : pops.tryDecryptPred sd pm.message .preKey
      rName (rDev32.truncate 8) lName (lDev32.truncate 8) tape := by
    rw [hr32, hl32]; exact htd_pred
  have hcall_try := bug35_try_decrypt_with_state_ok m F K pops abortPre hpl hndef_mc hctx hrt hm
    hp hfmt_ok hspqr_panic (spF + 0x280#64) (spF + 0xaa0#64) a.remoteAddrPtr a.localAddrPtr
    a.ctPtr nextPtr dqR dqL dqCt dqTape sd pm.message innerAddrs .preKey 0#64
    rName rDev32 lName lDev32 tape pa sa hevict hcommit hmlkem
  dsimp only [tryDecryptWithStateSpec] at hcall_try
  rw [htd_32] at hcall_try
  simp only [HrmEval.isPanic, Bool.false_eq_true, ↓reduceIte, sepConj_emp] at hcall_try
  have htd_pure : (spF + 0x280#64) ≠ 0#64 ∧ (spF + 0x280#64).toNat % 8 = 0 ∧
      (spF + 0x280#64).toNat + 48 ≤ 2 ^ 64 ∧ (spF + 0xaa0#64) ≠ 0#64 ∧
      (spF + 0xaa0#64).toNat % 8 = 0 ∧ a.remoteAddrPtr ≠ 0#64 ∧ a.remoteAddrPtr.toNat % 8 = 0 ∧
      a.localAddrPtr ≠ 0#64 ∧ a.localAddrPtr.toNat % 8 = 0 ∧ a.ctPtr ≠ 0#64 ∧
      a.ctPtr.toNat % 8 = 0 ∧ innerAddrs = pm.message.addresses ∧
      LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0.TryDecryptWithStateBounded
        F K pops sd pm.message rName lName tape ∧
      pops.tryDecryptPred sd pm.message .preKey rName (rDev32.truncate 8)
        lName (lDev32.truncate 8) tape ∧
      tryDecryptPhysCost pops pm.message.ciphertext.length ≤ pa ∧
      tryDecryptSlotsCost pops pm.message.ciphertext.length ≤ sa :=
    ⟨h280_nz, h280_al, h280_48, haa0_nz, haa0_al, hrem_nz, hrem_al, hloc_nz, hloc_al,
     hct_nz, hct_al, hsm_addrs, htry_bnd, htd_pred32, hpa, hsa⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := htd_pure
  sym_call (liftB35AtomOk b35Win1370Atom 0x1370 hcall_try)
  have hcs1 := ‹CalleeSavedPreserved _ _›
  sym_open_inv as ⟨pa1, sa1, np', tp', hpa1, hsa1⟩
  have hrepack_env :
      (LibsignalBinary.Proofs.Protocol.DefsLayout.SignalMessageOwn m.Block a.ctPtr dqCt pm.message innerAddrs ∗
        LibsignalBinary.Proofs.Cli.ExtDepsTypes.OptPreKeyIdAt (a.ctPtr + 0x78#64) dqCt pm.preKeyId ∗
        LibsignalBinary.Proofs.Protocol.DefsLayout.RustBoxSliceOwn m.Block (a.ctPtr + 0x80#64) dqCt pm.serialized ∗
        LibsignalBinary.Proofs.Cli.ExtDepsTypes.OptKyberPayloadOwn m.Block (a.ctPtr + 0x90#64) dqCt pm.kyberPayload ∗
        LibsignalBinary.Proofs.Protocol.DefsLayout.PublicKeyAt (a.ctPtr + 0xa8#64) dqCt pm.baseKey ∗
        LibsignalBinary.Proofs.Protocol.DefsLayout.IdentityKeyAt (a.ctPtr + 0xc8#64) dqCt pm.identityKey ∗
        ptsToU32 (a.ctPtr + 0xe8#64) dqCt pm.registrationId ∗
        ptsToU32 (a.ctPtr + 0xec#64) dqCt pm.signedPreKeyId ∗
        ptsToU8 (a.ctPtr + 0xf0#64) dqCt pm.messageVersion ∗
        ptsTo (a.ctPtr + 0xf1#64) dqCt pad7Pm ∗
        LibsignalBinary.Proofs.Protocol.DefsLayout.ProtocolAddressOwn m.Block a.remoteAddrPtr dqR rName rDev32 ∗
        LibsignalBinary.Proofs.Protocol.DefsLayout.ProtocolAddressOwn m.Block a.localAddrPtr dqL lName lDev32) ⊢
      (PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
        CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
        CliAddressOwn m.Block a.localAddrPtr dqL lName lDev) := by
    have hrA := hr32 ▸ protocolAddressOwn_to_cliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev32
    have hlA := hl32 ▸ protocolAddressOwn_to_cliAddressOwn m.Block a.localAddrPtr dqL lName lDev32
    have hpm :
        (LibsignalBinary.Proofs.Protocol.DefsLayout.SignalMessageOwn m.Block a.ctPtr dqCt pm.message innerAddrs ∗
          LibsignalBinary.Proofs.Cli.ExtDepsTypes.OptPreKeyIdAt (a.ctPtr + 0x78#64) dqCt pm.preKeyId ∗
          LibsignalBinary.Proofs.Protocol.DefsLayout.RustBoxSliceOwn m.Block (a.ctPtr + 0x80#64) dqCt pm.serialized ∗
          LibsignalBinary.Proofs.Cli.ExtDepsTypes.OptKyberPayloadOwn m.Block (a.ctPtr + 0x90#64) dqCt pm.kyberPayload ∗
          LibsignalBinary.Proofs.Protocol.DefsLayout.PublicKeyAt (a.ctPtr + 0xa8#64) dqCt pm.baseKey ∗
          LibsignalBinary.Proofs.Protocol.DefsLayout.IdentityKeyAt (a.ctPtr + 0xc8#64) dqCt pm.identityKey ∗
          ptsToU32 (a.ctPtr + 0xe8#64) dqCt pm.registrationId ∗
          ptsToU32 (a.ctPtr + 0xec#64) dqCt pm.signedPreKeyId ∗
          ptsToU8 (a.ctPtr + 0xf0#64) dqCt pm.messageVersion ∗
          ptsTo (a.ctPtr + 0xf1#64) dqCt pad7Pm) ⊢
        PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs := by
      dsimp only [PreKeySignalMessageOwn]
      refine Entails.trans ?_ (sepExists_intro _ pad7Pm)
      exact pure_sepConj_intro_left ⟨hct_248, hpad7Pm⟩ (by sep_perm)
    exact Entails.trans (by sep_perm)
      (Entails.trans (sepConj_mono_left _ hpm) (sepConj_mono_right _ (sepConj_mono hrA hlA)))
  refine reaches_apply_sub hrepack_env (by sep_frame; exact Entails.rfl) ?_
  dsimp only [PollReadyVecResultOwn, resultOkNeg2Word]
  rw [show (spF + 0x280#64) + 8#64 = spF + 0x288#64 by bv_omega,
      show (spF + 0x280#64) + 32#64 = spF + 0x2a0#64 by bv_omega]
  sym_open_inv as ⟨tail16Ok, _, htail16Ok⟩
  sym_steps 9; sym_bind_regs r167c; exit_b35_to ctx 0x167c#64
  -- Step 2: memcpy(sp+0x3f0, sp+0xaa0, 344) + SessionRecord::set_session_state (`+0x167c` -> `+0x34b4`)
  sep_rw [← uninit_merge_off spF 0x3f0 344 0x558 0x548 0x6b0,
    (relocAt_of_relocHead (relocHead_sessionStructure m.Block sd''))
      (spF + 0xaa0#64) (spF + 0x3f0#64) (by bv_omega)]
  sym_open_inv as ⟨ssBs344, hss344⟩
  refine reaches_with_b35Sub b35Win167cAtom 0x167c 0 hpl hctx b35Win167cAtom_ok rfl
    (by sep_frame; exact Entails.rfl) fun [_] hsub2 hven2 => ?_
  have _ := hsub2; have _ := hven2 b35Win167cAtom.id 0xc; have _ := hven2 b35Win167cAtom.id 0x18
  sym_steps 3
  have hmc_len : ssBs344.length = (BitVec.zeroExtend 64 (BitVec.truncate 32 344#64)).toNat := hss344
  have hmc_dst : (spF + 0x3f0#64).toNat +
      (BitVec.zeroExtend 64 (BitVec.truncate 32 344#64)).toNat ≤ 2 ^ 64 := by bv_omega
  have hmc_src : (spF + 0xaa0#64).toNat +
      (BitVec.zeroExtend 64 (BitVec.truncate 32 344#64)).toNat ≤ 2 ^ 64 := by bv_omega
  sym_call (liftB35SymOk b35Win167cAtom 0x167c (b35_memcpy_uninit_ok .full ssBs344 hpl hctx))
  have hcs2 := ‹CalleeSavedPreserved _ _›
  refine reaches_apply_sub
    (sepImp_mp_swap (ptsTo (spF + 0x3f0#64) .full ssBs344)
      (SessionStructureOwn m.Block (spF + 0x3f0#64) .full sd''))
    (by sep_frame; exact Entails.rfl) ?_
  have hrem_free : 160 + m.freeStackNeed ≤ rem := by
    have := m.freeStackNeed_le
    unfold tryDecryptStackNeed at hrem
    omega
  have _ := hrem_free
  sym_steps 2
  sym_call (liftB35SymOk b35Win167cAtom 0x167c
    (hp.session_record_set_state_ok hset (a.futPtr + 0xe0#64) (spF + 0x3f0#64)
      [] (some sd) sd'' pa1 sa1))
  have hcs3 := ‹CalleeSavedPreserved _ _›
  sym_steps 2; sym_bind_regs r34b4; exit_b35_to ctx 0x34b4#64
  -- Step 3: Empty errs + copy pt vecBs24 (`+0x34b4` -> `+0x3510`)
  sep_rw [reloc_vecU8 m.Block .full pt (spF + 0x288#64) (a.futPtr + 0x280#64) (by bv_omega),
    ← uninit_merge_off a.futPtr 0x250 0x30 24 0x280 0x48,
    ← uninit_merge_off spF 0xd8 0x188 0x20 0x260 0x1a8,
    ← uninit_merge_off spF 0x260 16 16 0x270 0x20,
    ← uninit_merge_off spF 0x270 4 12 0x274 16]
  sym_open_inv as ⟨vecBs24, hvec24⟩
  sep_rw [split_vec24_4_16_4 (spF + 0x288#64) hvec24]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_with_b35Sub b35Win34b4Atom 0x34b4 0 hpl hctx b35Win34b4Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun [_] hsub3 _ => ?_
  have _ := hsub3
  sym_steps to 0x5c; sym_bind_regs r3510; exit_b35_to ctx 0x3510#64
  -- Reclaim all dead spF slots (keeping only 0xa0, 0xb0, 0x260, 0x270)
  refine reaches_forget_at (spF + 0x60#64) 8 ?_; refine reaches_forget_at (spF + 0x68#64) 8 ?_
  refine reaches_forget_at (spF + 0x88#64) 8 ?_; refine reaches_forget_at (spF + 0xa8#64) 8 ?_
  refine reaches_forget_at (spF + 0xb8#64) 4 ?_; refine reaches_forget_at (spF + 0xc8#64) 8 ?_
  refine reaches_forget_at (spF + 0xd0#64) 8 ?_; refine reaches_forget_at (spF + 0x280#64) 8 ?_
  refine reaches_forget_at (spF + 0x288#64) 4 ?_; refine reaches_forget_at (spF + 0x28c#64) 16 ?_
  refine reaches_forget_at (spF + 0x29c#64) 4 ?_; refine reaches_forget_at (spF + 0x3b0#64) 8 ?_
  refine reaches_forget_at (spF + 0x3bc#64) 1 ?_; refine reaches_forget_at (spF + 0x3d8#64) 8 ?_
  refine reaches_forget_at (spF + 0x3e0#64) 8 ?_; refine reaches_forget_at (spF + 0x3e8#64) 8 ?_
  sep_rw [forget_ptsTo_len_eq (spF + 0x2a0#64) tail16Ok 16 htail16Ok,
    forget_ptsTo_len_eq (spF + 0xaa0#64) ssBs344 344 hss344,
    uninit_merge spF 0x60 8 0x68, uninit_merge spF 0x68 8 0x70,
    uninit_merge spF 0x70 0x18 0x88, uninit_merge spF 0x88 8 0x90,
    uninit_merge spF 0x90 0x10 0xa0,
    uninit_merge_off spF 0xb8 4 0xc 0xbc 0x10,
    uninit_merge_off spF 0xb8 0x10 8 0xc8 0x18,
    uninit_merge_off spF 0xb8 0x18 8 0xd0 0x20,
    uninit_merge_off spF 0xb8 0x20 0x188 0xd8 0x1a8,
    uninit_merge_off spF 0x274 12 8 0x280 20,
    uninit_merge_off spF 0x274 20 4 0x288 24,
    uninit_merge_off spF 0x274 24 16 0x28c 40,
    uninit_merge_off spF 0x274 40 4 0x29c 44,
    uninit_merge_off spF 0x274 44 16 0x2a0 60,
    uninit_merge_off spF 0x274 60 0x100 0x2b0 0x13c,
    uninit_merge_off spF 0x274 0x13c 8 0x3b0 0x144,
    uninit_merge_off spF 0x274 0x144 4 0x3b8 0x148,
    uninit_merge_off spF 0x274 0x148 1 0x3bc 0x149,
    uninit_merge_off spF 0x274 0x149 0x1b 0x3bd 0x164,
    uninit_merge_off spF 0x274 0x164 8 0x3d8 0x16c,
    uninit_merge_off spF 0x274 0x16c 8 0x3e0 0x174,
    uninit_merge_off spF 0x274 0x174 8 0x3e8 0x17c,
    uninit_merge_off spF 0x274 0x17c 344 0x3f0 0x2d4,
    uninit_merge_off spF 0x274 0x2d4 0x558 0x548 0x82c,
    uninit_merge_off spF 0x274 0x82c 344 0xaa0 0x984,
    uninit_merge_off spF 0x274 0x984 0x88 0xbf8 0xa0c]
  have hw22_ok : r3510.x22.truncate 32 = word32OfBytesLE vecBs24 0 := by
    dsimp only [r3510]; simp
  exact Reaches.mono_pre (by dsimp only [spF, ptsToU32, ptsToU64, ptsToU128]; sep_cancel)
    (hk pa1 sa1 np' tp' vecBs24 r3510 hpa1 hsa1 hvec24 rfl rfl rfl hw22_ok rfl rfl rfl rfl
      (simdV10To15Eq_upd (simdV10To15Eq_upd (simdV10To15Eq_step (simdV10To15Eq_step
        (simdV10To15Eq_upd (simdV10To15Eq_step (simdV10To15Eq_upd hsimd) hcs1)) hcs2) hcs3))))

/-! ## 3. Stage B Part 2 (`+0x3510` → `+0x03e8`): `save_identity` + Poll + Drop -/

set_option maxHeartbeats 500000 in
private theorem b35_save_identity_to_03e8 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (a : MdpFrontArgs)
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortPre Rest : SepProp} (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    {rb0 rb : MachineRegs} {rem pa sa : Nat} {dqCt dqR dqFs : Dfrac}
    {entries : FsPath → Option FsEntry} {pm : PreKeySignalMessage}
    {innerAddrs : Option (List (BitVec 8))} {rName : List (BitVec 8)} {rDev : BitVec 8}
    {chIdPeers : DirChanges} {pt vecBs24 : List (BitVec 8)} {post : BitVec 64 → SepProp}
    (hpl : Bug35DecPrekeyPlacement pl) (hctx : ctx ⊢ Bug35DecPrekeyCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (ha : B35FrontArgsValid a) (hid_80 : a.identityStorePtr.toNat + 80 ≤ 2 ^ 64)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3312 ≤ rb0.sp.toNat)
    (hrem : 128 + m.mallocStackNeed + m.freeStackNeed + sops.pollStack ≤ rem)
    (hrn_len : rName.length ≤ 8180) (hch_cap : chIdPeers.length ≤ 64)
    (hv_peers : DirValidRead entries identitiesDirBytes chIdPeers rName)
    (hpeer_some : ∃ peerOpt, evalPeerIdentity entries chIdPeers rName = some peerOpt)
    (hpa : mallocPhysCost 32 + sops.pollPhys ≤ pa)
    (hsa : mallocSlotsCost 32 + sops.pollSlots ≤ sa) (hvec24 : vecBs24.length = 24)
    (hsp : rb.sp = rb0.sp - 0xcf0#64) (hx19 : rb.x19 = a.futPtr)
    (hx20 : rb.x20 = a.pollSretPtr) (hw22 : rb.x22.truncate 32 = word32OfBytesLE vecBs24 0)
    (hx25 : rb.x25 = a.cxPtr) (hx27 : rb.x27 = (rb0.sp - 0xcf0#64) + 0x220#64)
    (hx28 : rb.x28 = (rb0.sp - 0xcf0#64) + 0x380#64) (hx29 : rb.x29 = rb0.sp - 0x60#64)
    (hsimd : SimdV10To15Eq rb0 rb)
    (hok : ∀ pa2 sa2 (rOut : MachineRegs),
      pa - mallocPhysCost 32 - sops.pollPhys ≤ pa2 →
      sa - mallocSlotsCost 32 - sops.pollSlots ≤ sa2 →
      rOut.sp = rb0.sp - 0xcf0#64 → rOut.x19 = a.futPtr → rOut.x20 = a.pollSretPtr →
      rOut.x25 = a.cxPtr → rOut.x27 = (rb0.sp - 0xcf0#64) + 0x220#64 →
      rOut.x28 = (rb0.sp - 0xcf0#64) + 0x380#64 → rOut.x29 = rb0.sp - 0x60#64 →
      SimdV10To15Eq rb0 rOut →
      let spF := rb0.sp - 0xcf0#64
      Reaches onExit (pl.atomAddr bug35MdpClosureAtom.id + 0x03e8#64)
        (ctx ∗ regsOwn rOut ∗ StackBelow spF rem ∗
          MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
          RustVecU8Own m.Block (a.futPtr + 0x280#64) .full pt ∗
          ptsToU32 (a.futPtr + 0x298#64) .full 2#32 ∗ ptsToUninit (a.futPtr + 0x29c#64) 0x24 ∗
          ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗ ptsToUninit (a.futPtr + 0x2c1#64) 0x4cf ∗
          ptsToUninit spF 0xc80 ∗
          PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
          CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
          DirOwn m.Block (a.identityStorePtr + 40#64)
            (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full
            (dirUpsert chIdPeers rName pm.identityKey.publicKey.serialize) ∗
          openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa2 sa2 ∗ Rest) post) :
    let spF := rb0.sp - 0xcf0#64
    Reaches onExit (pl.atomAddr bug35MdpClosureAtom.id + 0x3510#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗
        MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
        ptsToUninit (a.futPtr + 0x280#64) 24 ∗
        ptsToU32 (a.futPtr + 0x298#64) .full 2#32 ∗ ptsToUninit (a.futPtr + 0x29c#64) 0x24 ∗
        ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗ ptsToUninit (a.futPtr + 0x2c1#64) 0x4cf ∗
        ptsToUninit spF 0xa0 ∗ ptsToU64 (spF + 0xa0#64) .full a.remoteAddrPtr ∗
        ptsToUninit (spF + 0xa8#64) 8 ∗ ptsToU64 (spF + 0xb0#64) .full (a.ctPtr + 0xc8#64) ∗
        ptsToUninit (spF + 0xb8#64) 0x1a8 ∗
        ptsToU128 (spF + 0x260#64) .full (word128OfBytesLE (vecBs24.drop 4) 0) ∗
        ptsToU32 (spF + 0x270#64) .full (word32OfBytesLE (vecBs24.drop 20) 0) ∗
        ptsToUninit (spF + 0x274#64) 0xa0c ∗
        (ptsTo (a.futPtr + 0x280#64) .full vecBs24 -∗
          RustVecU8Own m.Block (a.futPtr + 0x280#64) .full pt) ∗
        PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
        CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
        DirOwn m.Block (a.identityStorePtr + 40#64)
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
        openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa sa ∗ Rest) post := by
  intro spF
  have hfut_lt : a.futPtr.toNat + 0x790 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
  have hsp_lt : spF.toNat + 0xc80 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have h3f0_al : (spF + 0x3f0#64).toNat % 8 = 0 := by dsimp only [spF]; bv_omega
  have h3f0_48 : (spF + 0x3f0#64).toNat + 48 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  refine reaches_pers_extract (b35_vt_save_identity hctx) (by sep_frame; exact Entails.rfl) ?_
  sep_rw [← uninit_merge_off a.futPtr 0x280 4 20 0x284 24,
    ← uninit_merge_off a.futPtr 0x284 16 4 0x294 20,
    ← uninit_merge_off a.futPtr 0x2c1 7 0x4c8 0x2c8 0x4cf,
    ← uninit_merge_off a.futPtr 0x2c8 8 0x4c0 0x2d0 0x4c8,
    ← uninit_merge_off a.futPtr 0x2d0 8 0x4b8 0x2d8 0x4c0,
    ← uninit_merge_off spF 0x274 0x4c 0x9c0 0x2c0 0xa0c,
    ← uninit_merge_off spF 0x2c0 32 0x9a0 0x2e0 0x9c0,
    ← uninit_merge_off spF 0x2e0 4 0x99c 0x2e4 0x9a0,
    ← uninit_merge_off spF 0x2e4 0x10c 0x890 0x3f0 0x99c,
    ← uninit_merge_off spF 0x3f0 48 0x860 0x420 0x890]
  dsimp only [MdpArgsBlock]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  -- Step 1: call save_identity (`+0x3510` -> `+0x0060`)
  refine reaches_with_b35Sub b35Win34b4Atom 0x34b4 0x5c hpl hctx b35Win34b4Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun [_] hsub1 _ => ?_
  have _ := hsub1
  rw [regs_eq_of_fields rb ({ rb with
      sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr, x25 := a.cxPtr,
      x27 := spF + 0x220#64, x28 := spF + 0x380#64, x29 := rb0.sp - 0x60#64 })
    (hsp := hsp) (h19 := hx19) (h20 := hx20) (h25 := hx25) (h27 := hx27)
    (h28 := hx28) (h29 := hx29)]
  sym_steps 10; sym_step; sym_bind_regs rCallS
  have hpack_pt : (ptsToU32 (a.futPtr + 0x280#64) .full (rb.x22.truncate 32) ∗
      ptsToU128 (a.futPtr + 0x284#64) .full (word128OfBytesLE (vecBs24.drop 4) 0) ∗
      ptsToU32 (a.futPtr + 0x294#64) .full (word32OfBytesLE (vecBs24.drop 20) 0) ∗
      (ptsTo (a.futPtr + 0x280#64) .full vecBs24 -∗
        RustVecU8Own m.Block (a.futPtr + 0x280#64) .full pt)) ⊢
      RustVecU8Own m.Block (a.futPtr + 0x280#64) .full pt := by
    rw [hw22]
    have hv := (split_vec24_4_16_4 (a.futPtr + 0x280#64) hvec24).symm
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hv
    refine Entails.trans (by sep_perm)
      (Entails.trans (sepConj_mono (Entails.of_eq hv) Entails.rfl) (sepImp_mp_swap _ _))
  refine reaches_apply_sub hpack_pt
    (by dsimp only [ptsToU32, ptsToU128]; sep_frame; exact Entails.rfl) ?_
  have hsimdCS : SimdV10To15Eq rb0 rCallS := simdV10To15Eq_upd hsimd
  refine reaches_blr_call (rb := rCallS) (cap := rem)
    (nextPc := (shiftAtomPl pl bug35MdpClosureAtom.id b35Win34b4Atom.id 0x34b4).atomAddr
      b35Win34b4Atom.id + 0x88#64)
    (hs.save_identity_ok a.identityStorePtr a.remoteAddrPtr (a.ctPtr + 0xc8#64) pa sa)
    hspF_al rfl (by dsimp [saveIdentitySpec, boxed32Ptr3TraitSpec]; omega)
    (by dsimp only [saveIdentitySpec, boxed32Ptr3TraitSpec]
        rw [pure_eq_emp ⟨rfl, rfl, rfl, by omega, by omega⟩, emp_sepConj]
        sep_frame; exact Entails.rfl) fun rS1 hcsS1 => ?_
  dsimp only [saveIdentitySpec, boxed32Ptr3TraitSpec]; sym_open_inv as ⟨hvt_s1⟩
  have hsimdS1 : SimdV10To15Eq rb0 rS1 := simdV10To15Eq_step hsimdCS hcsS1
  rw [regs_eq_of_fields rS1 ({ rS1 with
      sp := spF, x1 := pl.atomAddr saveIdentityFutVtAtom.id, x19 := a.futPtr,
      x20 := a.pollSretPtr, x25 := a.cxPtr, x27 := spF + 0x220#64, x28 := spF + 0x380#64,
      x29 := rb0.sp - 0x60#64 })
    (hsp := hcsS1.sp_eq) (h1 := hvt_s1) (h19 := hcsS1.x19_eq) (h20 := hcsS1.x20_eq)
    (h25 := hcsS1.x25_eq) (h27 := hcsS1.x27_eq) (h28 := hcsS1.x28_eq) (h29 := hcsS1.x29_eq)]
  sym_steps 3; sym_bind_regs r0060; exit_b35_to ctx 0x0060#64
  -- Step 2: poll save_identity (`+0x0060` -> `+0x02d8`)
  refine reaches_with_fut_vt hs.vt_save_identity (by sep_frame; exact Entails.rfl) ?_; dsimp only
  dsimp only [CliAddressOwn]; sym_open_inv as ⟨pad7R, hrem32, hl7R⟩
  dsimp only [PreKeySignalMessageOwn]; sym_open_inv as ⟨pad7Pm, hct248, hpad7Pm⟩
  have href_in : (RustVecU8Own m.Block a.remoteAddrPtr dqR rName ∗
      ptsToU8 (a.remoteAddrPtr + 24#64) dqR rDev) ⊢
      CliAddressRef m.Block a.remoteAddrPtr dqR rName rDev := by
    unfold CliAddressRef; rw [pure_eq_emp hrem32, emp_sepConj]; exact Entails.rfl
  refine reaches_apply_sub href_in (by sep_frame; exact Entails.rfl) ?_
  refine reaches_with_b35Sub b35Win0000Atom 0 0x60 hpl hctx b35Win0000Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun [_] hsub2 _ => ?_
  have _ := hsub2
  sym_steps 3; sym_step; sym_bind_regs rPollS
  have hsimdPS : SimdV10To15Eq rb0 rPollS := simdV10To15Eq_upd (simdV10To15Eq_upd hsimdS1)
  refine reaches_blr_call (rb := rPollS) (cap := rem)
    (nextPc := (shiftAtomPl pl bug35MdpClosureAtom.id b35Win0000Atom.id 0).atomAddr
      b35Win0000Atom.id + 0x70#64)
    (hs.poll_save_identity_ok (spF + 0x3f0#64) rS1.x0 a.identityStorePtr a.remoteAddrPtr
      (a.ctPtr + 0xc8#64) dqR dqCt dqFs entries chIdPeers rName rDev pm.identityKey
      (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32))
    hspF_al rfl (by dsimp [saveIdentityPollSpec]; omega)
    (by dsimp only [saveIdentityPollSpec]
        rw [pure_eq_emp ⟨rfl, rfl, h3f0_al, h3f0_48, hid_80, hrn_len, hch_cap,
          hv_peers, by omega, by omega⟩, emp_sepConj]
        sep_frame; exact Entails.rfl) fun rS2 hcsS2 => ?_
  obtain ⟨peerOpt, hpeer_eq⟩ := hpeer_some
  dsimp only [saveIdentityPollSpec]
  rw [hpeer_eq]
  dsimp only [PollReadyBoolResultOwn, resultOkNeg2Word]
  sym_open_inv as ⟨pa2, sa2, tail39S, hpa2, hsa2, _, ht39S⟩
  dsimp only [CliAddressRef]
  sym_open_inv as ⟨_⟩
  have hsimdS2 : SimdV10To15Eq rb0 rS2 := simdV10To15Eq_step hsimdPS hcsS2
  rw [show (spF + 0x3f0#64) + 8#64 = spF + 0x3f8#64 by bv_omega,
    show (spF + 0x3f0#64) + 9#64 = spF + 0x3f9#64 by bv_omega]
  rw [regs_eq_of_fields rS2 ({ rS2 with
      sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr, x25 := a.cxPtr,
      x27 := spF + 0x220#64, x28 := spF + 0x380#64, x29 := rb0.sp - 0x60#64 })
    (hsp := hcsS2.sp_eq) (h19 := hcsS2.x19_eq) (h20 := hcsS2.x20_eq) (h25 := hcsS2.x25_eq)
    (h27 := hcsS2.x27_eq) (h28 := hcsS2.x28_eq) (h29 := hcsS2.x29_eq)]
  sym_steps 3; sym_bind_regs r02d8; exit_b35_to ctx 0x02d8#64
  -- Step 3: drop save_identity future + check [futPtr + 0x298] == 2 -> +0x03e8
  refine reaches_bupd_sub
    (boxedFut32Ptr3_to_raw m.Block rS1.x0 a.identityStorePtr a.remoteAddrPtr (a.ctPtr + 0xc8#64) 1#8)
    (by sep_frame; exact Entails.rfl) ?_
  dsimp only [LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0.BoxedFutRawOwn]
  sym_open_inv as ⟨hs1_ne, _, _⟩; have _ := hs1_ne
  let bByte : BitVec 8 :=
    if (match peerOpt with | some known => known != pm.identityKey | none => false) then 1#8 else 0#8
  let tail40S : List (BitVec 8) := bByte :: tail39S
  have hmerge40 : (ptsToU8 (spF + 0x3f8#64) .full bByte ∗ ptsTo (spF + 0x3f9#64) .full tail39S) ⊢
      ptsTo (spF + 0x3f8#64) .full tail40S := by
    have heq := ptsTo_append (addr := spF + 0x3f8#64) (dq := .full)
      (bs1 := [bByte]) (bs2 := tail39S) (by simp [ht39S])
    rw [show (spF + 0x3f8#64) + BitVec.ofNat 64 [bByte].length = spF + 0x3f9#64 by
      simp only [List.length_singleton]; bv_omega] at heq
    simpa [AtomSep.ptsToU8, List.singleton_append, tail40S] using Entails.of_eq heq.symm
  refine reaches_apply_sub hmerge40 (by sep_frame; exact Entails.rfl) ?_
  have ht40S : tail40S.length = 40 := by simp [tail40S, ht39S]
  have ht40S_sp := split_tail40_4_32_4 (spF + 0x3f8#64) ht40S
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at ht40S_sp
  sep_rw [Entails.of_eq ht40S_sp]
  refine reaches_with_fut_vt hs.vt_save_identity (by sep_frame; exact Entails.rfl) ?_; dsimp only
  refine reaches_with_b35Sub b35Win0210Atom 0x210 0xc8 hpl hctx b35Win0210Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun [_] hsub3 hven3 => ?_
  have _ := hsub3; have _ := hven3 b35Win0210Atom.id 0x108
  sym_steps 9; sym_bind_regs rPreD
  have hsimdPreD : SimdV10To15Eq rb0 rPreD := simdV10To15Eq_upd (simdV10To15Eq_upd hsimdS2)
  have hjoinD : ∀ rD : MachineRegs, CalleeSavedPreserved rPreD rD →
      Reaches onExit ((shiftAtomPl pl bug35MdpClosureAtom.id b35Win0210Atom.id 0x210).atomAddr
        b35Win0210Atom.id + 0xf8#64)
        ((CodeAtomLoaded b35Win0210Atom
            (shiftAtomPl pl bug35MdpClosureAtom.id b35Win0210Atom.id 0x210) ∗ ctx) ∗
          regsOwn rD ∗ StackBelow spF rem ∗
          ptsToU64 (pl.atomAddr saveIdentityFutVtAtom.id) .discarded
            (pl.atomAddr cliDropGlueGetIdentityClosureAtom.id) ∗
          ptsToU64 (pl.atomAddr saveIdentityFutVtAtom.id + 0x08#64) .discarded 32#64 ∗
          ptsToU64 (pl.atomAddr saveIdentityFutVtAtom.id + 0x10#64) .discarded 8#64 ∗
          ptsToU64 (pl.atomAddr saveIdentityFutVtAtom.id + 0x18#64) .discarded
            (pl.atomAddr saveIdentityPollAtom.id) ∗
          ptsToU64 (a.futPtr + 0x2c8#64) .full rS1.x0 ∗
          ptsToU64 (a.futPtr + 0x2d0#64) .full (pl.atomAddr saveIdentityFutVtAtom.id) ∗
          ptsToU32 (a.futPtr + 0x298#64) .full 2#32 ∗
          ptsToUninit rS1.x0 32 ∗ m.Block rS1.x0 32 ∗
          ptsTo (spF + 0x2c0#64) .full
            (leBytes128 (word128OfBytesLE (tail40S.drop 4) 0) ++
              leBytes128 (word128OfBytesLE (tail40S.drop 20) 0)) ∗
          ptsToU32 (spF + 0x2e0#64) .full (word32OfBytesLE (tail40S.drop 36) 0) ∗
          ptsToU64 (spF + 0x3f0#64) .full (-2#64) ∗
          ptsTo (spF + 0x3f8#64) .full tail40S ∗
          ptsToU64 (spF + 0xa0#64) .full a.remoteAddrPtr ∗
          ptsToU64 (spF + 0xb0#64) .full (a.ctPtr + 0xc8#64) ∗
          ptsToU128 (spF + 0x260#64) .full (word128OfBytesLE (vecBs24.drop 4) 0) ∗
          ptsToU32 (spF + 0x270#64) .full (word32OfBytesLE (vecBs24.drop 20) 0) ∗
          ptsToUninit spF 0xa0 ∗ ptsToUninit (spF + 0xa8#64) 8 ∗
          ptsToUninit (spF + 0xb8#64) 0x1a8 ∗ ptsToUninit (spF + 0x274#64) 0x4c ∗
          ptsToUninit (spF + 0x2e4#64) 0x10c ∗ ptsToUninit (spF + 0x420#64) 0x860 ∗
          ptsToUninit (a.futPtr + 0x29c#64) 0x24 ∗ ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗
          ptsToUninit (a.futPtr + 0x2c1#64) 7 ∗ ptsToUninit (a.futPtr + 0x2d8#64) 0x4b8 ∗
          MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
          RustVecU8Own m.Block (a.futPtr + 0x280#64) .full pt ∗
          LibsignalBinary.Proofs.Protocol.DefsLayout.SignalMessageOwn m.Block a.ctPtr dqCt pm.message innerAddrs ∗
          LibsignalBinary.Proofs.Cli.ExtDepsTypes.OptPreKeyIdAt (a.ctPtr + 0x78#64) dqCt pm.preKeyId ∗
          LibsignalBinary.Proofs.Protocol.DefsLayout.RustBoxSliceOwn m.Block (a.ctPtr + 0x80#64) dqCt pm.serialized ∗
          LibsignalBinary.Proofs.Cli.ExtDepsTypes.OptKyberPayloadOwn m.Block (a.ctPtr + 0x90#64) dqCt pm.kyberPayload ∗
          LibsignalBinary.Proofs.Protocol.DefsLayout.PublicKeyAt (a.ctPtr + 0xa8#64) dqCt pm.baseKey ∗
          LibsignalBinary.Proofs.Protocol.DefsLayout.IdentityKeyAt (a.ctPtr + 0xc8#64) dqCt pm.identityKey ∗
          ptsToU32 (a.ctPtr + 0xe8#64) dqCt pm.registrationId ∗
          ptsToU32 (a.ctPtr + 0xec#64) dqCt pm.signedPreKeyId ∗
          ptsToU8 (a.ctPtr + 0xf0#64) dqCt pm.messageVersion ∗
          ptsTo (a.ctPtr + 0xf1#64) dqCt pad7Pm ∗
          RustVecU8Own m.Block a.remoteAddrPtr dqR rName ∗
          ptsToU8 (a.remoteAddrPtr + 24#64) dqR rDev ∗
          ptsTo (a.remoteAddrPtr + 25#64) dqR pad7R ∗
          DirOwn m.Block (a.identityStorePtr + 40#64)
            (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full
            (dirUpsert chIdPeers rName pm.identityKey.publicKey.serialize) ∗
          openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa2 sa2 ∗ Rest) post := by
    intro rD hcsD
    have hsimdD : SimdV10To15Eq rb0 rD := simdV10To15Eq_step hsimdPreD hcsD
    rw [regs_eq_of_fields rD ({ rD with
        sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr, x21 := rS1.x0, x23 := -2#64,
        x24 := pl.atomAddr saveIdentityFutVtAtom.id, x25 := a.cxPtr, x27 := spF + 0x220#64,
        x28 := spF + 0x380#64, x29 := rb0.sp - 0x60#64 })
      (hsp := hcsD.sp_eq) (h19 := hcsD.x19_eq) (h20 := hcsD.x20_eq) (h21 := hcsD.x21_eq)
      (h23 := hcsD.x23_eq) (h24 := hcsD.x24_eq) (h25 := hcsD.x25_eq) (h27 := hcsD.x27_eq)
      (h28 := hcsD.x28_eq) (h29 := hcsD.x29_eq)]
    have _ := hspF_al; have _ := hrem
    sym_steps 4
    sym_call (liftB35SymOk b35Win0210Atom 0x210
      (dealloc_no_refund_in_rt_ctx m rS1.x0 32 pa2 sa2 hpl.hrm.runtime hrt hm))
    have hcsF := ‹CalleeSavedPreserved _ _›
    sym_steps 5; sym_bind_regs rOut; exit_b35_to ctx 0x03e8#64
    -- Repack CliAddressOwn & PreKeySignalMessageOwn, coalesce stack & futPtr[0x2c1..]
    have hrepack_addr : (RustVecU8Own m.Block a.remoteAddrPtr dqR rName ∗
        ptsToU8 (a.remoteAddrPtr + 24#64) dqR rDev ∗
        ptsTo (a.remoteAddrPtr + 25#64) dqR pad7R) ⊢
        CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev := by
      unfold CliAddressOwn; refine Entails.trans ?_ (sepExists_intro _ pad7R)
      rw [pure_eq_emp ⟨hrem32, hl7R⟩, emp_sepConj]; exact Entails.rfl
    have hrepack_pm :
        (LibsignalBinary.Proofs.Protocol.DefsLayout.SignalMessageOwn m.Block a.ctPtr dqCt pm.message innerAddrs ∗
          LibsignalBinary.Proofs.Cli.ExtDepsTypes.OptPreKeyIdAt (a.ctPtr + 0x78#64) dqCt pm.preKeyId ∗
          LibsignalBinary.Proofs.Protocol.DefsLayout.RustBoxSliceOwn m.Block (a.ctPtr + 0x80#64) dqCt pm.serialized ∗
          LibsignalBinary.Proofs.Cli.ExtDepsTypes.OptKyberPayloadOwn m.Block (a.ctPtr + 0x90#64) dqCt pm.kyberPayload ∗
          LibsignalBinary.Proofs.Protocol.DefsLayout.PublicKeyAt (a.ctPtr + 0xa8#64) dqCt pm.baseKey ∗
          LibsignalBinary.Proofs.Protocol.DefsLayout.IdentityKeyAt (a.ctPtr + 0xc8#64) dqCt pm.identityKey ∗
          ptsToU32 (a.ctPtr + 0xe8#64) dqCt pm.registrationId ∗
          ptsToU32 (a.ctPtr + 0xec#64) dqCt pm.signedPreKeyId ∗
          ptsToU8 (a.ctPtr + 0xf0#64) dqCt pm.messageVersion ∗
          ptsTo (a.ctPtr + 0xf1#64) dqCt pad7Pm) ⊢
        PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs := by
      unfold PreKeySignalMessageOwn; refine Entails.trans ?_ (sepExists_intro _ pad7Pm)
      rw [pure_eq_emp ⟨hct248, hpad7Pm⟩, emp_sepConj]; exact Entails.rfl
    refine reaches_apply_sub hrepack_addr (by sep_frame; exact Entails.rfl) ?_
    refine reaches_apply_sub hrepack_pm (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_at (a.futPtr + 0x2c8#64) 8 ?_
    refine reaches_forget_at (a.futPtr + 0x2d0#64) 8 ?_
    refine reaches_forget_at (spF + 0xa0#64) 8 ?_
    refine reaches_forget_at (spF + 0xb0#64) 8 ?_
    refine reaches_forget_at (spF + 0x260#64) 16 ?_
    refine reaches_forget_at (spF + 0x270#64) 4 ?_
    refine reaches_forget_ptsTo_len (spF + 0x2c0#64)
      (bs := leBytes128 (word128OfBytesLE (tail40S.drop 4) 0) ++
        leBytes128 (word128OfBytesLE (tail40S.drop 20) 0))
      32 rfl (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_at (spF + 0x2e0#64) 4 ?_
    refine reaches_forget_at (spF + 0x3f0#64) 8 ?_
    sep_rw [forget_ptsTo_len_eq (spF + 0x3f8#64) tail40S 40 ht40S,
      uninit_merge_off a.futPtr 0x2c1 7 8 0x2c8 15,
      uninit_merge_off a.futPtr 0x2c1 15 8 0x2d0 23,
      uninit_merge_off a.futPtr 0x2c1 23 0x4b8 0x2d8 0x4cf,
      uninit_merge spF 0xa0 8 0xa8, uninit_merge spF 0xa8 8 0xb0,
      uninit_merge spF 0xb0 8 0xb8, uninit_merge spF 0xb8 0x1a8 0x260,
      uninit_merge spF 0x260 16 0x270, uninit_merge spF 0x270 4 0x274,
      uninit_merge spF 0x274 0x4c 0x2c0, uninit_merge spF 0x2c0 32 0x2e0,
      uninit_merge spF 0x2e0 4 0x2e4, uninit_merge spF 0x2e4 0x10c 0x3f0,
      uninit_merge spF 0x3f0 8 0x3f8, uninit_merge spF 0x3f8 40 0x420,
      uninit_merge spF 0x420 0x860 0xc80]
    exact Reaches.mono_pre (by dsimp only [spF]; sep_cancel)
      (hok pa2 sa2 rOut hpa2 hsa2 rfl rfl rfl rfl rfl rfl rfl
        (simdV10To15Eq_upd (simdV10To15Eq_step hsimdD hcsF)))
  sym_branch hdz
  · sym_bind_regs rD0; sep_rw [Entails.of_eq ht40S_sp.symm]
    exact Reaches.mono_pre
      (by dsimp only [MdpArgsBlock, ptsToU32, ptsToU64]; sep_cancel)
      (hjoinD rD0 cs_of_fields)
  · sym_steps 1; sym_step; sym_bind_regs rCallD
    have hcsPre : CalleeSavedPreserved rPreD rCallD := cs_of_fields
    exact reaches_blr_call (rb := rCallD) (cap := rem)
      (nextPc := (shiftAtomPl pl bug35MdpClosureAtom.id b35Win0210Atom.id 0x210).atomAddr
        b35Win0210Atom.id + 0xf8#64)
      hs.fut_drop_noop_ok hspF_al rfl (by dsimp [noopRetSpec]; omega)
      (by dsimp only [noopRetSpec]; sep_frame; exact Entails.rfl)
      fun rD1 hcsD1 => by
        sep_rw [Entails.of_eq ht40S_sp.symm]
        exact Reaches.mono_pre
          (by dsimp only [MdpArgsBlock, ptsToU32, ptsToU64]; sep_cancel)
          (hjoinD rD1 (CalleeSavedPreserved.trans hcsPre hcsD1))

/-! ## 4. Stage B Part 3 (`+0x03e8` → `ret`): `store_session`, `SessionRecord` Drop, & Epilogue -/

set_option maxHeartbeats 500000 in
private theorem b35_store_session_to_ret {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (a : MdpFrontArgs)
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortPre Frame Out : SepProp} (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    {rb0 rb : MachineRegs} {rem pa sa : Nat} {dqR dqFs : Dfrac}
    {entries : FsPath → Option FsEntry} {rName : List (BitVec 8)} {rDev : BitVec 8}
    {chSess : DirChanges} {sd'' : ProtoSessionData} {pt serBs : List (BitVec 8)}
    (hpl : Bug35DecPrekeyPlacement pl) (hctx : ctx ⊢ Bug35DecPrekeyCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (ha : B35FrontArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3312 ≤ rb0.sp.toNat)
    (hrem : 128 + m.mallocStackNeed + m.freeStackNeed + sops.pollStack ≤ rem)
    (hrn_len : rName.length ≤ 8180) (hch_cap : chSess.length ≤ 64)
    (hbnd_ser : sops.sessSerBounded [] (some sd''))
    (hser : sops.sessEnc [] (some sd'') = some serBs)
    (hpa : mallocPhysCost 32 + sops.sessPollPhys ≤ pa)
    (hsa : mallocSlotsCost 32 + sops.sessPollSlots ≤ sa)
    (hsp : rb.sp = rb0.sp - 0xcf0#64) (hx19 : rb.x19 = a.futPtr)
    (hx20 : rb.x20 = a.pollSretPtr) (hx25 : rb.x25 = a.cxPtr)
    (hx27 : rb.x27 = (rb0.sp - 0xcf0#64) + 0x220#64)
    (hx28 : rb.x28 = (rb0.sp - 0xcf0#64) + 0x380#64) (hx29 : rb.x29 = rb0.sp - 0x60#64)
    (hsimd : SimdV10To15Eq rb0 rb)
    (hwand : ∀ pa2 sa2,
      pa - mallocPhysCost 32 - sops.sessPollPhys ≤ pa2 →
      sa - mallocSlotsCost 32 - sops.sessPollSlots ≤ sa2 →
      (PollReadyVecResultOwn m.Block a.pollSretPtr (some pt) ∗
        ptsToUninit a.futPtr 0x2c0 ∗ ptsToU8 (a.futPtr + 0x2c0#64) .full 1#8 ∗
        ptsToUninit (a.futPtr + 0x2c1#64) 0x4cf ∗
        CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
        DirOwn m.Block a.sessionStorePtr (pl.atomAddr cst8Atom.id) 8 .full
          (dirUpsert chSess (addressTextBytes rName rDev) serBs) ∗
        openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa2 sa2) ∗ Frame ⊢ Out) :
    let spF := rb0.sp - 0xcf0#64
    Reaches onExit (pl.atomAddr bug35MdpClosureAtom.id + 0x03e8#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit a.pollSretPtr 48 ∗
        ptsToUninit a.futPtr 0x70 ∗ MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
        SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] (some sd'') ∗
        ptsToUninit (a.futPtr + 0x250#64) 0x30 ∗
        RustVecU8Own m.Block (a.futPtr + 0x280#64) .full pt ∗
        ptsToU32 (a.futPtr + 0x298#64) .full 2#32 ∗ ptsToUninit (a.futPtr + 0x29c#64) 0x24 ∗
        ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗ ptsToUninit (a.futPtr + 0x2c1#64) 0x4cf ∗
        ptsToUninit spF 0xc80 ∗ MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗
        CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
        DirOwn m.Block a.sessionStorePtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
        openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa sa ∗ Frame)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 3312) ∗ Out) := by
  intro spF
  have hfut_lt : a.futPtr.toNat + 0x790 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
  have hsp_lt : spF.toNat + 0xc80 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have h3f0_al : (spF + 0x3f0#64).toNat % 8 = 0 := by dsimp only [spF]; bv_omega
  have h3f0_48 : (spF + 0x3f0#64).toNat + 48 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hsret_48 : a.pollSretPtr.toNat + 48 ≤ 2 ^ 64 := ha.2.2.1
  have hf8_al : (a.futPtr + 0xf8#64).toNat % 8 = 0 := by rcases ha with ⟨_, _, _, _, h8, _⟩; bv_omega
  have hf8_nz : a.futPtr + 0xf8#64 ≠ 0#64 := by bv_omega
  refine reaches_pers_extract (b35_vt_store_session hctx) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_with_fut_vt hs.vt_store_session (by sep_frame; exact Entails.rfl) ?_; dsimp only
  sep_rw [← uninit_merge_off a.futPtr 0x2c1 7 0x4c8 0x2c8 0x4cf,
    ← uninit_merge_off a.futPtr 0x2c8 8 0x4c0 0x2d0 0x4c8,
    ← uninit_merge_off a.futPtr 0x2d0 8 0x4b8 0x2d8 0x4c0,
    ← uninit_merge_off spF 0 0x350 0x930 0x350 0xc80,
    ← uninit_merge_off spF 0x350 32 0x910 0x370 0x930,
    ← uninit_merge_off spF 0x370 4 0x90c 0x374 0x910,
    ← uninit_merge_off spF 0x374 0x7c 0x890 0x3f0 0x90c,
    ← uninit_merge_off spF 0x3f0 48 0x860 0x420 0x890]
  dsimp only [MdpArgsBlock]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_with_b35Sub b35Win03e8Atom 0x3e8 0 hpl hctx b35Win03e8Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun [_] hsub1 hven1 => ?_
  have _ := hsub1; have _ := hven1 b35Win03e8Atom.id 0x88; have _ := hven1 b35Win03e8Atom.id 0xbc
  rw [regs_eq_of_fields rb ({ rb with
      sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr, x25 := a.cxPtr,
      x27 := spF + 0x220#64, x28 := spF + 0x380#64, x29 := rb0.sp - 0x60#64 })
    (hsp := hsp) (h19 := hx19) (h20 := hx20) (h25 := hx25) (h27 := hx27)
    (h28 := hx28) (h29 := hx29)]
  -- Step 1: store_session + poll_store_session
  sym_steps 4; sym_step; sym_bind_regs rCallT
  have hsimdCT : SimdV10To15Eq rb0 rCallT := simdV10To15Eq_upd hsimd
  refine reaches_blr_call (rb := rCallT) (cap := rem)
    (nextPc := (shiftAtomPl pl bug35MdpClosureAtom.id b35Win03e8Atom.id 0x3e8).atomAddr
      b35Win03e8Atom.id + 0x14#64)
    (hs.store_session_ok a.sessionStorePtr a.remoteAddrPtr (a.futPtr + 0xe0#64) pa sa)
    hspF_al rfl (by dsimp [storeSessionSpec, boxed32Ptr3TraitSpec]; omega)
    (by dsimp only [storeSessionSpec, boxed32Ptr3TraitSpec]
        rw [pure_eq_emp ⟨rfl, rfl, rfl, by omega, by omega⟩, emp_sepConj]
        sep_frame; exact Entails.rfl) fun rT1 hcsT1 => ?_
  dsimp only [storeSessionSpec, boxed32Ptr3TraitSpec]; sym_open_inv as ⟨hvt_t1⟩
  have hsimdT1 : SimdV10To15Eq rb0 rT1 := simdV10To15Eq_step hsimdCT hcsT1
  rw [regs_eq_of_fields rT1 ({ rT1 with
      sp := spF, x1 := pl.atomAddr storeSessionFutVtAtom.id, x19 := a.futPtr,
      x20 := a.pollSretPtr, x25 := a.cxPtr, x27 := spF + 0x220#64, x28 := spF + 0x380#64,
      x29 := rb0.sp - 0x60#64 })
    (hsp := hcsT1.sp_eq) (h1 := hvt_t1) (h19 := hcsT1.x19_eq) (h20 := hcsT1.x20_eq)
    (h25 := hcsT1.x25_eq) (h27 := hcsT1.x27_eq) (h28 := hcsT1.x28_eq) (h29 := hcsT1.x29_eq)]
  dsimp only [CliAddressOwn]; sym_open_inv as ⟨pad7R, hrem32, hl7R⟩
  have href_in : (RustVecU8Own m.Block a.remoteAddrPtr dqR rName ∗
      ptsToU8 (a.remoteAddrPtr + 24#64) dqR rDev) ⊢
      CliAddressRef m.Block a.remoteAddrPtr dqR rName rDev := by
    unfold CliAddressRef; rw [pure_eq_emp hrem32, emp_sepConj]; exact Entails.rfl
  refine reaches_apply_sub href_in (by sep_frame; exact Entails.rfl) ?_
  sym_steps 5; sym_step; sym_bind_regs rPollT
  have hsimdPT : SimdV10To15Eq rb0 rPollT := simdV10To15Eq_upd hsimdT1
  refine reaches_blr_call (rb := rPollT) (cap := rem)
    (nextPc := (shiftAtomPl pl bug35MdpClosureAtom.id b35Win03e8Atom.id 0x3e8).atomAddr
      b35Win03e8Atom.id + 0x2c#64)
    (hs.poll_store_session_ok (spF + 0x3f0#64) rT1.x0 a.sessionStorePtr a.remoteAddrPtr
      (a.futPtr + 0xe0#64) dqR .full chSess rName rDev [] (some sd'')
      (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32))
    hspF_al rfl (by dsimp [storeSessionPollSpec]; omega)
    (by dsimp only [storeSessionPollSpec]
        rw [pure_eq_emp ⟨rfl, rfl, h3f0_al, h3f0_48, hrn_len, hch_cap, hbnd_ser,
          by omega, by omega⟩, emp_sepConj]
        sep_frame; exact Entails.rfl) fun rT2 hcsT2 => ?_
  dsimp only [storeSessionPollSpec]
  rw [hser]; dsimp only [PollReadyUnitResultOwn, resultOkNeg2Word]; simp only [↓reduceIte]
  sym_open_inv as ⟨pa2, sa2, tail40U, hpa2, hsa2, _, ht40U⟩
  dsimp only [CliAddressRef]
  sym_open_inv as ⟨_⟩
  have hsimdT2 : SimdV10To15Eq rb0 rT2 := simdV10To15Eq_step hsimdPT hcsT2
  have hrepack_addr : (RustVecU8Own m.Block a.remoteAddrPtr dqR rName ∗
      ptsToU8 (a.remoteAddrPtr + 24#64) dqR rDev ∗
      ptsTo (a.remoteAddrPtr + 25#64) dqR pad7R) ⊢
      CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev := by
    unfold CliAddressOwn; refine Entails.trans ?_ (sepExists_intro _ pad7R)
    rw [pure_eq_emp ⟨hrem32, hl7R⟩, emp_sepConj]; exact Entails.rfl
  refine reaches_apply_sub hrepack_addr (by sep_frame; exact Entails.rfl) ?_
  rw [show (spF + 0x3f0#64) + 8#64 = spF + 0x3f8#64 by bv_omega]
  refine reaches_bupd_sub
    (boxedFut32Ptr3_to_raw m.Block rT1.x0 a.sessionStorePtr a.remoteAddrPtr (a.futPtr + 0xe0#64) 1#8)
    (by sep_frame; exact Entails.rfl) ?_
  dsimp only [LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0.BoxedFutRawOwn]
  sym_open_inv as ⟨ht1_ne, _, _⟩; have _ := ht1_ne
  have ht40U_sp := split_tail40_4_32_4 (spF + 0x3f8#64) ht40U
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at ht40U_sp
  sep_rw [Entails.of_eq ht40U_sp]
  rw [regs_eq_of_fields rT2 ({ rT2 with
      sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr, x25 := a.cxPtr,
      x27 := spF + 0x220#64, x28 := spF + 0x380#64, x29 := rb0.sp - 0x60#64 })
    (hsp := hcsT2.sp_eq) (h19 := hcsT2.x19_eq) (h20 := hcsT2.x20_eq) (h25 := hcsT2.x25_eq)
    (h27 := hcsT2.x27_eq) (h28 := hcsT2.x28_eq) (h29 := hcsT2.x29_eq)]
  -- Step 2: drop store_session future (`+0x0414` -> `+0x0460`)
  sym_steps to 0x6c; sym_bind_regs rPreD
  have hsimdPreD : SimdV10To15Eq rb0 rPreD := simdV10To15Eq_upd hsimdT2
  let post : BitVec 64 → SepProp := fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
    ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 3312) ∗ Out
  have hjoinD : ∀ rD : MachineRegs, CalleeSavedPreserved rPreD rD →
      Reaches onExit ((shiftAtomPl pl bug35MdpClosureAtom.id b35Win03e8Atom.id 0x3e8).atomAddr
        b35Win03e8Atom.id + 0x78#64)
        ((CodeAtomLoaded b35Win03e8Atom
            (shiftAtomPl pl bug35MdpClosureAtom.id b35Win03e8Atom.id 0x3e8) ∗ ctx) ∗
          regsOwn rD ∗ StackBelow spF rem ∗ ptsToUninit a.pollSretPtr 48 ∗
          ptsToU64 (pl.atomAddr storeSessionFutVtAtom.id) .discarded
            (pl.atomAddr cliDropGlueGetIdentityClosureAtom.id) ∗
          ptsToU64 (pl.atomAddr storeSessionFutVtAtom.id + 0x08#64) .discarded 32#64 ∗
          ptsToU64 (pl.atomAddr storeSessionFutVtAtom.id + 0x10#64) .discarded 8#64 ∗
          ptsToU64 (pl.atomAddr storeSessionFutVtAtom.id + 0x18#64) .discarded
            (pl.atomAddr storeSessionPollAtom.id) ∗
          ptsToU64 (a.futPtr + 0x2c8#64) .full rT1.x0 ∗
          ptsToU64 (a.futPtr + 0x2d0#64) .full (pl.atomAddr storeSessionFutVtAtom.id) ∗
          ptsToUninit rT1.x0 32 ∗ m.Block rT1.x0 32 ∗
          ptsTo (spF + 0x350#64) .full
            (leBytes128 (word128OfBytesLE (tail40U.drop 4) 0) ++
              leBytes128 (word128OfBytesLE (tail40U.drop 20) 0)) ∗
          ptsToU32 (spF + 0x370#64) .full (word32OfBytesLE (tail40U.drop 36) 0) ∗
          ptsToU64 (spF + 0x3f0#64) .full (-2#64) ∗
          ptsTo (spF + 0x3f8#64) .full tail40U ∗
          ptsToUninit spF 0x350 ∗ ptsToUninit (spF + 0x374#64) 0x7c ∗
          ptsToUninit (spF + 0x420#64) 0x860 ∗
          ptsToUninit a.futPtr 0x70 ∗ MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
          SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] (some sd'') ∗
          ptsToUninit (a.futPtr + 0x250#64) 0x30 ∗
          RustVecU8Own m.Block (a.futPtr + 0x280#64) .full pt ∗
          ptsToU32 (a.futPtr + 0x298#64) .full 2#32 ∗ ptsToUninit (a.futPtr + 0x29c#64) 0x24 ∗
          ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗ ptsToUninit (a.futPtr + 0x2c1#64) 7 ∗
          ptsToUninit (a.futPtr + 0x2d8#64) 0x4b8 ∗ MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗
          CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
          DirOwn m.Block a.sessionStorePtr (pl.atomAddr cst8Atom.id) 8 .full
            (dirUpsert chSess (addressTextBytes rName rDev) serBs) ∗
          openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa2 sa2 ∗ Frame) post := by
    intro rD hcsD
    have hsimdD : SimdV10To15Eq rb0 rD := simdV10To15Eq_step hsimdPreD hcsD
    rw [regs_eq_of_fields rD ({ rD with
        sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr, x21 := rT1.x0, x23 := -2#64,
        x24 := pl.atomAddr storeSessionFutVtAtom.id, x27 := spF + 0x220#64,
        x28 := spF + 0x380#64, x29 := rb0.sp - 0x60#64 })
      (hsp := hcsD.sp_eq) (h19 := hcsD.x19_eq) (h20 := hcsD.x20_eq) (h21 := hcsD.x21_eq)
      (h23 := hcsD.x23_eq) (h24 := hcsD.x24_eq) (h27 := hcsD.x27_eq) (h28 := hcsD.x28_eq)
      (h29 := hcsD.x29_eq)]
    have _ := hspF_al; have _ := hrem; have _ := hf8_al; have _ := hf8_nz
    sym_steps 4
    sym_call (liftB35SymOk b35Win03e8Atom 0x3e8
      (dealloc_no_refund_in_rt_ctx m rT1.x0 32 pa2 sa2 hpl.hrm.runtime hrt hm))
    have hcsF := ‹CalleeSavedPreserved _ _›
    -- Reclaim fut slots & prepare spF + 0x380..0x3a4 for pt + 16B tail
    refine reaches_forget_at (a.futPtr + 0x2c8#64) 8 ?_
    refine reaches_forget_at (a.futPtr + 0x2d0#64) 8 ?_
    refine reaches_forget_at (a.futPtr + 0x298#64) 4 ?_
    refine reaches_forget_ptsTo_len (spF + 0x350#64)
      (bs := leBytes128 (word128OfBytesLE (tail40U.drop 4) 0) ++
        leBytes128 (word128OfBytesLE (tail40U.drop 20) 0))
      32 rfl (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_at (spF + 0x370#64) 4 ?_
    refine reaches_forget_at (spF + 0x3f0#64) 8 ?_
    sep_rw [forget_ptsTo_len_eq (spF + 0x3f8#64) tail40U 40 ht40U,
      uninit_merge_off a.futPtr 0x298 4 0x24 0x29c 0x28,
      uninit_merge_off a.futPtr 0x2c1 7 8 0x2c8 15,
      uninit_merge_off a.futPtr 0x2c1 15 8 0x2d0 23,
      uninit_merge_off a.futPtr 0x2c1 23 0x4b8 0x2d8 0x4cf,
      uninit_merge spF 0x350 32 0x370, uninit_merge spF 0x370 4 0x374,
      uninit_merge spF 0x374 0x7c 0x3f0, uninit_merge spF 0x3f0 8 0x3f8,
      uninit_merge spF 0x3f8 40 0x420, uninit_merge spF 0x420 0x860 0xc80,
      ← uninit_merge spF 0x380 0x900 0xc80,
      ← uninit_merge_off spF 0x380 16 0x8f0 0x390 0x900,
      ← uninit_merge_off spF 0x390 4 0x8ec 0x394 0x8f0,
      ← uninit_merge_off spF 0x394 16 0x8dc 0x3a4 0x8ec,
      reloc_vecU8 m.Block .full pt (a.futPtr + 0x280#64) (a.pollSretPtr + 8#64) (by bv_omega)]
    sym_open_inv as ⟨vecBs24, hvec24⟩
    sep_rw [split_vec24_4_16_4 (a.futPtr + 0x280#64) hvec24]
    dsimp only [SessionRecordRawOwn, OptSessionStructureOwn]
    rw [show (a.futPtr + 0xe0#64) + 0x18#64 = a.futPtr + 0xf8#64 by bv_omega]
    sym_open_inv as ⟨_⟩
    sep_rw [sessionStructure_peek_cap (block := m.Block) (a.futPtr + 0xf8#64) sd'']
    sym_open_inv as ⟨ssCap, ssRest, hss63⟩
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    -- Step 3: copy pt to w22 + [sp+0x380..0x394], call drop_glue<SessionStructure>
    sym_steps 11; sym_branch hcmn_ss
    · exact False.elim (Bool.eq_false_iff.mp (ofNat64_add_one_ne_zero hss63) hcmn_ss)
    · have hrestore_ss : (ptsToU64 (a.futPtr + 0xf8#64) .full (BitVec.ofNat 64 ssCap) ∗ ssRest ∗
          ((ptsToU64 (a.futPtr + 0xf8#64) .full (BitVec.ofNat 64 ssCap) ∗ ssRest) -∗
            SessionStructureOwn m.Block (a.futPtr + 0xf8#64) .full sd'')) ⊢
          SessionStructureOwn m.Block (a.futPtr + 0xf8#64) .full sd'' := by
        rw [← sepConj_assoc]; exact sepImp_mp_swap _ _
      refine reaches_apply_sub hrestore_ss (by sep_frame; exact Entails.rfl) ?_
      sym_call (liftB35AtomOk b35Win03e8Atom 0x3e8
        (bug35_drop_session_structure_ok m (a.futPtr + 0xf8#64) sd'' pa2 sa2 hpl hctx hrt hm))
      have hcsSS := ‹CalleeSavedPreserved _ _›
      -- Step 4: drop RustVecVecU8Own [] (either cap = 0 -> +0x0a48 or cap != 0 -> +0x0530 -> +0x35c4)
      let aOld : LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1.MdpArgs :=
        { pollSretPtr := a.pollSretPtr, futPtr := a.futPtr, cxPtr := a.cxPtr, ctPtr := a.ctPtr,
          remoteAddrPtr := a.remoteAddrPtr, localAddrPtr := a.localAddrPtr,
          sessionStorePtr := a.sessionStorePtr, identityStorePtr := a.identityStorePtr,
          preKeyStorePtr := a.preKeyStorePtr, signedPreKeyStorePtr := a.signedPreKeyStorePtr,
          kyberPreKeyStorePtr := a.kyberPreKeyStorePtr, csprngPtr := a.csprngPtr,
          wakerVt := a.wakerVt }
      dsimp only [RustVecVecU8Own, List.length_nil]
      sym_open_inv as ⟨prevCap, prevBuf, _, _, hcap63, h24cap, _, _, _⟩
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      sym_steps 3; sym_branch hcbz_cap
      -- Helper epilogue at +0x35c4 -> ret (shared by both cap = 0 and cap != 0)
      · have hc0 : prevCap = 0 := (ofNat64_eq_zero_iff (by omega)).mp hcbz_cap
        subst hc0; simp only [↓reduceIte]
        sym_bind_regs r0a48; exit_b35_to ctx 0x0a48#64
        refine reaches_with_b35Sub b35Win0a48Atom 0x0a48 0 hpl hctx b35Win0a48Atom_ok rfl
          (by sep_frame; exact Entails.rfl) fun [_] hsubA _ => ?_
        have _ := hsubA; sym_steps 2; sym_bind_regs r35c4; exit_b35_to ctx 0x35c4#64
        refine reaches_forget_vecHdr24 (a.futPtr + 0xe0#64) _ _ _ (by sep_frame; exact Entails.rfl) ?_
        refine reaches_forget_argsBlock (pl := pl) (a.futPtr + 0x70#64) aOld (by bv_omega)
          (by dsimp only [MdpArgsBlock, LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a.MdpArgsBlock,
                aOld, ptsToU64]
              simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
        dsimp only [ptsToU32, ptsToU128]
        refine reaches_forget_at (a.futPtr + 0x280#64) 4 ?_
        refine reaches_forget_at (a.futPtr + 0x284#64) 16 ?_
        refine reaches_forget_at (a.futPtr + 0x294#64) 4 ?_
        sep_rw [uninit_merge a.futPtr 0x70 0x70 0xe0,
          uninit_merge a.futPtr 0xe0 24 0xf8,
          uninit_merge a.futPtr 0xf8 344 0x250,
          uninit_merge a.futPtr 0x250 0x30 0x280,
          uninit_merge a.futPtr 0x280 4 0x284,
          uninit_merge a.futPtr 0x284 16 0x294,
          uninit_merge a.futPtr 0x294 4 0x298,
          uninit_merge a.futPtr 0x298 0x28 0x2c0]
        -- Materialize 16B tail at spF + 0x394..0x3a4 for PollReadyVecResultOwn
        refine reaches_mat_uninit (spF + 0x394#64) 16 (by sep_frame; exact Entails.rfl)
          fun tail16 htl16 => ?_
        have htail40_eq : (ptsToU128 (spF + 0x380#64) .full (word128OfBytesLE (vecBs24.drop 4) 0) ∗
            ptsToU32 (spF + 0x390#64) .full (word32OfBytesLE (vecBs24.drop 20) 0) ∗
            ptsTo (spF + 0x394#64) .full tail16) =
            (ptsTo (spF + 0x380#64) .full
              (leBytes128 (word128OfBytesLE ((vecBs24 ++ tail16).drop 4) 0) ++
                leBytes128 (word128OfBytesLE ((vecBs24 ++ tail16).drop 20) 0)) ∗
              ptsToU32 (spF + 0x3a0#64) .full (word32OfBytesLE ((vecBs24 ++ tail16).drop 36) 0)) := by
          have hl36 : (vecBs24.drop 4 ++ tail16).length = 36 := by simp [hvec24, htl16]
          have h1 : (ptsToU128 (spF + 0x380#64) .full (word128OfBytesLE (vecBs24.drop 4) 0) ∗
              ptsToU32 (spF + 0x390#64) .full (word32OfBytesLE (vecBs24.drop 20) 0) ∗
              ptsTo (spF + 0x394#64) .full tail16) = ptsTo (spF + 0x380#64) .full (vecBs24.drop 4 ++ tail16) := by
            have ha1 := ptsTo_append (addr := spF + 0x380#64) (dq := .full)
              (bs1 := vecBs24.drop 4) (bs2 := tail16) (by simp [hvec24, htl16])
            rw [show (vecBs24.drop 4).length = 20 by simp [hvec24],
                show (spF + 0x380#64) + BitVec.ofNat 64 20 = spF + 0x394#64 by bv_omega] at ha1
            have ha2 := LibsignalBinary.Proofs.Cli.RatchetEncrypt1.split_ptsTo_word128
              (spF + 0x380#64) (bs := vecBs24.drop 4) (n := 4) (by simp [hvec24])
            have ha3 := LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1.split_ptsTo_word32
              ((spF + 0x380#64) + 16#64) (bs := (vecBs24.drop 4).drop 16) (n := 0) (by simp [hvec24])
            rw [show ((vecBs24.drop 4).drop 16).drop 4 = [] by simp [hvec24],
                AtomSep.ptsTo_nil, sepConj_emp, List.drop_drop,
                show (spF + 0x380#64) + 16#64 = spF + 0x390#64 by bv_omega] at ha3
            rw [ha1, ha2, List.drop_drop, show (spF + 0x380#64) + 16#64 = spF + 0x390#64 by bv_omega,
              ha3, sepConj_assoc]
          have h2 := split_tail40_4_32_4 (spF + 0x37c#64) (bs := vecBs24 ++ tail16) (by simp [hvec24, htl16])
          have h3 := LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1.split_ptsTo_word32
            (spF + 0x37c#64) (bs := vecBs24 ++ tail16) (n := 36) (by simp [hvec24, htl16])
          rw [show (vecBs24 ++ tail16).drop 4 = vecBs24.drop 4 ++ tail16 by
                rw [List.drop_append_of_le_length (by omega)]] at h3
          -- Direct equality on the 36-byte tail:
          rw [h1, show vecBs24.drop 4 ++ tail16 = (vecBs24 ++ tail16).drop 4 by
                rw [List.drop_append_of_le_length (by omega)]]
          have hb36 : ptsTo (spF + 0x380#64) .full ((vecBs24 ++ tail16).drop 4) =
              (ptsTo (spF + 0x380#64) .full
                (leBytes128 (word128OfBytesLE ((vecBs24 ++ tail16).drop 4) 0) ++
                  leBytes128 (word128OfBytesLE ((vecBs24 ++ tail16).drop 20) 0)) ∗
                ptsToU32 (spF + 0x3a0#64) .full (word32OfBytesLE ((vecBs24 ++ tail16).drop 36) 0)) := by
            have hs1 := LibsignalBinary.Proofs.Cli.RatchetEncrypt1.split_ptsTo_word128
              (spF + 0x380#64) (bs := (vecBs24 ++ tail16).drop 4) (n := 20) (by simp [hvec24, htl16])
            have hs2 := LibsignalBinary.Proofs.Cli.RatchetEncrypt1.split_ptsTo_word128
              ((spF + 0x380#64) + 16#64) (bs := ((vecBs24 ++ tail16).drop 4).drop 16) (n := 4)
              (by simp [hvec24, htl16])
            have hs3 := LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1.split_ptsTo_word32
              (((spF + 0x380#64) + 16#64) + 16#64)
              (bs := (((vecBs24 ++ tail16).drop 4).drop 16).drop 16) (n := 0) (by simp [hvec24, htl16])
            rw [show ((((vecBs24 ++ tail16).drop 4).drop 16).drop 16).drop 4 = [] by simp [hvec24, htl16],
                AtomSep.ptsTo_nil, sepConj_emp] at hs3
            rw [hs1, hs2, hs3]; simp only [List.drop_drop, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]
            rw [← sepConj_assoc, ← LibsignalBinary.Proofs.Cli.RatchetEncrypt3.ptsToU128_pair_eq]
            simp only [BitVec.add_assoc, BitVec.reduceAdd]
          exact hb36
        sep_rw [Entails.of_eq htail40_eq]
        sep_rw [← uninit_merge_off a.pollSretPtr 0 8 40 8 48,
          ← uninit_merge_off a.pollSretPtr 8 4 36 12 40,
          ← uninit_merge_off a.pollSretPtr 12 16 20 28 36,
          ← uninit_merge_off a.pollSretPtr 28 16 4 44 20]
        dsimp only [MdpSavedRegs]
        have hsp_ep : spF + 0xc80#64 = rb0.sp - 0x70#64 := by dsimp only [spF]; bv_omega
        refine reaches_with_b35Sub b35Win35c4Atom 0x35c4 0 hpl hctx b35Win35c4Atom_ok rfl
          (by sep_frame; exact Entails.rfl) fun [_] hsubE _ => ?_
        have _ := hsubE
        sym_steps 10; rw [hsp_ep]; sym_steps 7; sym_bind_regs rbFin
        -- Assemble PollReadyVecResultOwn at a.pollSretPtr & free 3312B stack frame
        have hpack_sret :
            (ptsToU64 a.pollSretPtr .full resultOkNeg2Word ∗
              ptsToU32 (a.pollSretPtr + 8#64) .full (word32OfBytesLE vecBs24 0) ∗
              ptsToU128 (a.pollSretPtr + 12#64) .full (word128OfBytesLE ((vecBs24 ++ tail16).drop 4) 0) ∗
              ptsToU128 (a.pollSretPtr + 28#64) .full (word128OfBytesLE ((vecBs24 ++ tail16).drop 20) 0) ∗
              ptsToU32 (a.pollSretPtr + 44#64) .full (word32OfBytesLE ((vecBs24 ++ tail16).drop 36) 0) ∗
              (ptsTo (a.pollSretPtr + 8#64) .full vecBs24 -∗
                RustVecU8Own m.Block (a.pollSretPtr + 8#64) .full pt)) ⊢
            PollReadyVecResultOwn m.Block a.pollSretPtr (some pt) := by
          have hw0 : word32OfBytesLE vecBs24 0 = word32OfBytesLE (vecBs24 ++ tail16) 0 := by
            have h := List.take_append_of_le_length (l₁ := vecBs24) (l₂ := tail16) (i := 4) (by omega)
            have he : leBytes32 (word32OfBytesLE vecBs24 0) =
                leBytes32 (word32OfBytesLE (vecBs24 ++ tail16) 0) := by
              rw [AtomSep.Pure.leBytes32_word32OfBytesLE (by omega),
                  AtomSep.Pure.leBytes32_word32OfBytesLE (by simp [hvec24, htl16]),
                  List.drop_zero, List.drop_zero, h]
            simpa only [AtomSep.Pure.word32OfBytesLE_leBytes32] using
              congrArg (fun bs => word32OfBytesLE bs 0) he
          have hpair := LibsignalBinary.Proofs.Cli.RatchetEncrypt3.ptsToU128_pair_eq
            (a.pollSretPtr + 12#64) (word128OfBytesLE ((vecBs24 ++ tail16).drop 4) 0)
            (word128OfBytesLE ((vecBs24 ++ tail16).drop 20) 0)
          simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpair
          have h40 := (split_tail40_4_32_4 (a.pollSretPtr + 8#64)
            (bs := vecBs24 ++ tail16) (by simp [hvec24, htl16])).symm
          simp only [BitVec.add_assoc, BitVec.reduceAdd] at h40
          have happ := ptsTo_append (addr := a.pollSretPtr + 8#64) (dq := .full)
            (bs1 := vecBs24) (bs2 := tail16) (by simp [hvec24, htl16])
          rw [hvec24, show (a.pollSretPtr + 8#64) + BitVec.ofNat 64 24 = a.pollSretPtr + 32#64 by bv_omega] at happ
          unfold PollReadyVecResultOwn
          refine Entails.trans ?_ (sepExists_intro _ tail16)
          rw [pure_eq_emp ⟨hsret_48, htl16⟩, emp_sepConj, hw0]
          sep_rw [Entails.of_eq hpair, Entails.of_eq h40, Entails.of_eq happ]
          sep_rw [sepImp_mp_swap (ptsTo (a.pollSretPtr + 8#64) .full vecBs24)
            (RustVecU8Own m.Block (a.pollSretPtr + 8#64) .full pt)]
          sep_perm
        refine reaches_apply_sub hpack_sret
          (by dsimp only [resultOkNeg2Word, ptsToU32, ptsToU64, ptsToU128]
              sep_frame; exact Entails.rfl) ?_
        -- Forget spF + 0x380..0x3a4 and MdpSavedRegs, merge stack to 3312B, sym_stack_free, sym_ret
        refine reaches_forget_ptsTo_len (spF + 0x380#64)
          (bs := leBytes128 (word128OfBytesLE ((vecBs24 ++ tail16).drop 4) 0) ++
            leBytes128 (word128OfBytesLE ((vecBs24 ++ tail16).drop 20) 0))
          32 rfl (by sep_frame; exact Entails.rfl) ?_
        refine reaches_forget_at (spF + 0x3a0#64) 4 ?_
        refine reaches_forget_ptsTo_len (rb0.sp - 112#64) 16 rfl (by sep_frame; exact Entails.rfl) ?_
        refine reaches_forget_ptsTo_len (rb0.sp - 96#64) 16 rfl (by sep_frame; exact Entails.rfl) ?_
        refine reaches_forget_ptsTo_len (rb0.sp - 80#64) 16 rfl (by sep_frame; exact Entails.rfl) ?_
        refine reaches_forget_ptsTo_len (rb0.sp - 64#64) 16 rfl (by sep_frame; exact Entails.rfl) ?_
        refine reaches_forget_ptsTo_len (rb0.sp - 48#64) 16 rfl (by sep_frame; exact Entails.rfl) ?_
        refine reaches_forget_ptsTo_len (rb0.sp - 32#64) 16 rfl (by sep_frame; exact Entails.rfl) ?_
        refine reaches_forget_ptsTo_len (rb0.sp - 16#64) 16 rfl (by sep_frame; exact Entails.rfl) ?_
        sep_rw [uninit_merge spF 0x380 32 0x3a0, uninit_merge spF 0x3a0 4 0x3a4,
          uninit_merge spF 0x3a4 0x8dc 0xc80]
        have hstk3312 : (ptsToUninit spF 0xc80 ∗ ptsToUninit (rb0.sp - 112#64) 16 ∗
            ptsToUninit (rb0.sp - 96#64) 16 ∗ ptsToUninit (rb0.sp - 80#64) 16 ∗
            ptsToUninit (rb0.sp - 64#64) 16 ∗ ptsToUninit (rb0.sp - 48#64) 16 ∗
            ptsToUninit (rb0.sp - 32#64) 16 ∗ ptsToUninit (rb0.sp - 16#64) 16 ∗
            StackBelow spF rem) ⊢ StackBelow rb0.sp (rem + 3312) := by
          have hm1 : ptsToUninit (rb0.sp - 112#64) 16 ∗ ptsToUninit (rb0.sp - 96#64) 16 =
              ptsToUninit (rb0.sp - 112#64) 32 := by
            rw [show rb0.sp - 96#64 = (rb0.sp - 112#64) + 16#64 by bv_omega]
            exact uninit_merge (rb0.sp - 112#64) 16 16 32
          have hm2 : ptsToUninit (rb0.sp - 112#64) 32 ∗ ptsToUninit (rb0.sp - 80#64) 16 =
              ptsToUninit (rb0.sp - 112#64) 48 := by
            rw [show rb0.sp - 80#64 = (rb0.sp - 112#64) + 32#64 by bv_omega]
            exact uninit_merge (rb0.sp - 112#64) 32 16 48
          have hm3 : ptsToUninit (rb0.sp - 112#64) 48 ∗ ptsToUninit (rb0.sp - 64#64) 16 =
              ptsToUninit (rb0.sp - 112#64) 64 := by
            rw [show rb0.sp - 64#64 = (rb0.sp - 112#64) + 48#64 by bv_omega]
            exact uninit_merge (rb0.sp - 112#64) 48 16 64
          have hm4 : ptsToUninit (rb0.sp - 112#64) 64 ∗ ptsToUninit (rb0.sp - 48#64) 16 =
              ptsToUninit (rb0.sp - 112#64) 80 := by
            rw [show rb0.sp - 48#64 = (rb0.sp - 112#64) + 64#64 by bv_omega]
            exact uninit_merge (rb0.sp - 112#64) 64 16 80
          have hm5 : ptsToUninit (rb0.sp - 112#64) 80 ∗ ptsToUninit (rb0.sp - 32#64) 16 =
              ptsToUninit (rb0.sp - 112#64) 96 := by
            rw [show rb0.sp - 32#64 = (rb0.sp - 112#64) + 80#64 by bv_omega]
            exact uninit_merge (rb0.sp - 112#64) 80 16 96
          have hm6 : ptsToUninit (rb0.sp - 112#64) 96 ∗ ptsToUninit (rb0.sp - 16#64) 16 =
              ptsToUninit (rb0.sp - 112#64) 112 := by
            rw [show rb0.sp - 16#64 = (rb0.sp - 112#64) + 96#64 by bv_omega]
            exact uninit_merge (rb0.sp - 112#64) 96 16 112
          have hm7 : ptsToUninit spF 0xc80 ∗ ptsToUninit (rb0.sp - 112#64) 112 =
              ptsToUninit spF 3312 := by
            rw [show rb0.sp - 112#64 = spF + BitVec.ofNat 64 0xc80 by dsimp only [spF]; bv_omega]
            exact uninit_merge spF 0xc80 112 3312
          sep_rw [Entails.of_eq hm1, Entails.of_eq hm2, Entails.of_eq hm3, Entails.of_eq hm4,
            Entails.of_eq hm5, Entails.of_eq hm6, Entails.of_eq hm7]
          have hf := Entails.of_eq (AtomSep.stackBelow_free_uninit
            (sp := rb0.sp) (rem := rem) (frame := 3312) hf_le)
          rw [show rb0.sp - BitVec.ofNat 64 3312 = spF from rfl] at hf
          exact Entails.trans (by sep_perm) hf
        refine reaches_apply_sub hstk3312 (by sep_frame; exact Entails.rfl) ?_
        have hsimdFin : SimdV10To15Eq rb0 rbFin :=
          simdV10To15Eq_upd (simdV10To15Eq_upd (simdV10To15Eq_upd (simdV10To15Eq_upd
            (simdV10To15Eq_step (simdV10To15Eq_step hsimdD hcsF) hcsSS))))
        have hcsFin : CalleeSavedPreserved rb0 rbFin :=
          cs_of_fields
            (hd8 := by dsimp only [rbFin]; exact zext128_trunc64 _)
            (hd9 := by dsimp only [rbFin]; exact zext128_trunc64 _)
            (hd10 := hsimdFin.1) (hd11 := hsimdFin.2.1) (hd12 := hsimdFin.2.2.1)
            (hd13 := hsimdFin.2.2.2.1) (hd14 := hsimdFin.2.2.2.2.1)
            (hd15 := hsimdFin.2.2.2.2.2)
        sym_steps 1; sym_bind_regs rbRet
        have hcsRet : CalleeSavedPreserved rb0 rbRet := hcsFin
        refine Reaches.mono_post (fun _ => sepConj_mono_right _ ?_) (Reaches.refl onExit rb0.x30 _)
        refine Entails.trans ?_ (sepExists_intro _ rbRet)
        refine pure_sepConj_intro_left hcsRet ?_
        have hw := hwand pa2 sa2 hpa2 hsa2
        refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ hw))
        dsimp only [ptsToU8]; sep_cancel
      · have hc_ne : prevCap ≠ 0 := fun h0 => by subst h0; simp at hcbz_cap
        simp only [hc_ne, ↓reduceIte, RustVecU8SliceOwn, Nat.mul_zero, BitVec.add_zero,
          Nat.sub_zero, emp_sepConj]
        sym_bind_regs r0530; exit_b35_to ctx 0x0530#64
        refine reaches_with_b35Sub b35Win0530Atom 0x0530 0 hpl hctx b35Win0530Atom_ok rfl
          (by sep_frame; exact Entails.rfl) fun [_] hsubD hvenD => ?_
        have _ := hsubD; have _ := hvenD b35Win0530Atom.id 0x10
        sym_steps 4; rw [mul24_eq prevCap h24cap]
        sym_call (liftB35SymOk b35Win0530Atom 0x0530
          (dealloc_no_refund_in_rt_ctx m prevBuf (24 * prevCap) pa2 sa2 hpl.hrm.runtime hrt hm))
        have hcsP := ‹CalleeSavedPreserved _ _›
        sym_steps 2; sym_bind_regs r35c4; exit_b35_to ctx 0x35c4#64
        refine reaches_forget_vecHdr24 (a.futPtr + 0xe0#64) _ _ _ (by sep_frame; exact Entails.rfl) ?_
        refine reaches_forget_argsBlock (pl := pl) (a.futPtr + 0x70#64) aOld (by bv_omega)
          (by dsimp only [MdpArgsBlock, LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a.MdpArgsBlock,
                aOld, ptsToU64]
              simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
        dsimp only [ptsToU32, ptsToU128]
        refine reaches_forget_at (a.futPtr + 0x280#64) 4 ?_
        refine reaches_forget_at (a.futPtr + 0x284#64) 16 ?_
        refine reaches_forget_at (a.futPtr + 0x294#64) 4 ?_
        sep_rw [uninit_merge a.futPtr 0x70 0x70 0xe0,
          uninit_merge a.futPtr 0xe0 24 0xf8,
          uninit_merge a.futPtr 0xf8 344 0x250,
          uninit_merge a.futPtr 0x250 0x30 0x280,
          uninit_merge a.futPtr 0x280 4 0x284,
          uninit_merge a.futPtr 0x284 16 0x294,
          uninit_merge a.futPtr 0x294 4 0x298,
          uninit_merge a.futPtr 0x298 0x28 0x2c0]
        refine reaches_mat_uninit (spF + 0x394#64) 16 (by sep_frame; exact Entails.rfl)
          fun tail16 htl16 => ?_
        have htail40_eq : (ptsToU128 (spF + 0x380#64) .full (word128OfBytesLE (vecBs24.drop 4) 0) ∗
            ptsToU32 (spF + 0x390#64) .full (word32OfBytesLE (vecBs24.drop 20) 0) ∗
            ptsTo (spF + 0x394#64) .full tail16) =
            (ptsTo (spF + 0x380#64) .full
              (leBytes128 (word128OfBytesLE ((vecBs24 ++ tail16).drop 4) 0) ++
                leBytes128 (word128OfBytesLE ((vecBs24 ++ tail16).drop 20) 0)) ∗
              ptsToU32 (spF + 0x3a0#64) .full (word32OfBytesLE ((vecBs24 ++ tail16).drop 36) 0)) := by
          have h1 : (ptsToU128 (spF + 0x380#64) .full (word128OfBytesLE (vecBs24.drop 4) 0) ∗
              ptsToU32 (spF + 0x390#64) .full (word32OfBytesLE (vecBs24.drop 20) 0) ∗
              ptsTo (spF + 0x394#64) .full tail16) = ptsTo (spF + 0x380#64) .full (vecBs24.drop 4 ++ tail16) := by
            have ha1 := ptsTo_append (addr := spF + 0x380#64) (dq := .full)
              (bs1 := vecBs24.drop 4) (bs2 := tail16) (by simp [hvec24, htl16])
            rw [show (vecBs24.drop 4).length = 20 by simp [hvec24],
                show (spF + 0x380#64) + BitVec.ofNat 64 20 = spF + 0x394#64 by bv_omega] at ha1
            have ha2 := LibsignalBinary.Proofs.Cli.RatchetEncrypt1.split_ptsTo_word128
              (spF + 0x380#64) (bs := vecBs24.drop 4) (n := 4) (by simp [hvec24])
            have ha3 := LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1.split_ptsTo_word32
              ((spF + 0x380#64) + 16#64) (bs := (vecBs24.drop 4).drop 16) (n := 0) (by simp [hvec24])
            rw [show ((vecBs24.drop 4).drop 16).drop 4 = [] by simp [hvec24],
                AtomSep.ptsTo_nil, sepConj_emp, List.drop_drop,
                show (spF + 0x380#64) + 16#64 = spF + 0x390#64 by bv_omega] at ha3
            rw [ha1, ha2, List.drop_drop, show (spF + 0x380#64) + 16#64 = spF + 0x390#64 by bv_omega,
              ha3, sepConj_assoc]
          rw [h1, show vecBs24.drop 4 ++ tail16 = (vecBs24 ++ tail16).drop 4 by
                rw [List.drop_append_of_le_length (by omega)]]
          have hs1 := LibsignalBinary.Proofs.Cli.RatchetEncrypt1.split_ptsTo_word128
            (spF + 0x380#64) (bs := (vecBs24 ++ tail16).drop 4) (n := 20) (by simp [hvec24, htl16])
          have hs2 := LibsignalBinary.Proofs.Cli.RatchetEncrypt1.split_ptsTo_word128
            ((spF + 0x380#64) + 16#64) (bs := ((vecBs24 ++ tail16).drop 4).drop 16) (n := 4)
            (by simp [hvec24, htl16])
          have hs3 := LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1.split_ptsTo_word32
            (((spF + 0x380#64) + 16#64) + 16#64)
            (bs := (((vecBs24 ++ tail16).drop 4).drop 16).drop 16) (n := 0) (by simp [hvec24, htl16])
          rw [show ((((vecBs24 ++ tail16).drop 4).drop 16).drop 16).drop 4 = [] by simp [hvec24, htl16],
              AtomSep.ptsTo_nil, sepConj_emp] at hs3
          rw [hs1, hs2, hs3]; simp only [List.drop_drop, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]
          rw [← sepConj_assoc, ← LibsignalBinary.Proofs.Cli.RatchetEncrypt3.ptsToU128_pair_eq]
          simp only [BitVec.add_assoc, BitVec.reduceAdd]
        sep_rw [Entails.of_eq htail40_eq]
        sep_rw [← uninit_merge_off a.pollSretPtr 0 8 40 8 48,
          ← uninit_merge_off a.pollSretPtr 8 4 36 12 40,
          ← uninit_merge_off a.pollSretPtr 12 16 20 28 36,
          ← uninit_merge_off a.pollSretPtr 28 16 4 44 20]
        dsimp only [MdpSavedRegs]
        have hsp_ep : spF + 0xc80#64 = rb0.sp - 0x70#64 := by dsimp only [spF]; bv_omega
        refine reaches_with_b35Sub b35Win35c4Atom 0x35c4 0 hpl hctx b35Win35c4Atom_ok rfl
          (by sep_frame; exact Entails.rfl) fun [_] hsubE _ => ?_
        have _ := hsubE
        sym_steps 10; rw [hsp_ep]; sym_steps 7; sym_bind_regs rbFin
        have hpack_sret :
            (ptsToU64 a.pollSretPtr .full resultOkNeg2Word ∗
              ptsToU32 (a.pollSretPtr + 8#64) .full (word32OfBytesLE vecBs24 0) ∗
              ptsToU128 (a.pollSretPtr + 12#64) .full (word128OfBytesLE ((vecBs24 ++ tail16).drop 4) 0) ∗
              ptsToU128 (a.pollSretPtr + 28#64) .full (word128OfBytesLE ((vecBs24 ++ tail16).drop 20) 0) ∗
              ptsToU32 (a.pollSretPtr + 44#64) .full (word32OfBytesLE ((vecBs24 ++ tail16).drop 36) 0) ∗
              (ptsTo (a.pollSretPtr + 8#64) .full vecBs24 -∗
                RustVecU8Own m.Block (a.pollSretPtr + 8#64) .full pt)) ⊢
            PollReadyVecResultOwn m.Block a.pollSretPtr (some pt) := by
          have hw0 : word32OfBytesLE vecBs24 0 = word32OfBytesLE (vecBs24 ++ tail16) 0 := by
            have h := List.take_append_of_le_length (l₁ := vecBs24) (l₂ := tail16) (i := 4) (by omega)
            have he : leBytes32 (word32OfBytesLE vecBs24 0) =
                leBytes32 (word32OfBytesLE (vecBs24 ++ tail16) 0) := by
              rw [AtomSep.Pure.leBytes32_word32OfBytesLE (by omega),
                  AtomSep.Pure.leBytes32_word32OfBytesLE (by simp [hvec24, htl16]),
                  List.drop_zero, List.drop_zero, h]
            simpa only [AtomSep.Pure.word32OfBytesLE_leBytes32] using
              congrArg (fun bs => word32OfBytesLE bs 0) he
          have hpair := LibsignalBinary.Proofs.Cli.RatchetEncrypt3.ptsToU128_pair_eq
            (a.pollSretPtr + 12#64) (word128OfBytesLE ((vecBs24 ++ tail16).drop 4) 0)
            (word128OfBytesLE ((vecBs24 ++ tail16).drop 20) 0)
          simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpair
          have h40 := (split_tail40_4_32_4 (a.pollSretPtr + 8#64)
            (bs := vecBs24 ++ tail16) (by simp [hvec24, htl16])).symm
          simp only [BitVec.add_assoc, BitVec.reduceAdd] at h40
          have happ := ptsTo_append (addr := a.pollSretPtr + 8#64) (dq := .full)
            (bs1 := vecBs24) (bs2 := tail16) (by simp [hvec24, htl16])
          rw [hvec24, show (a.pollSretPtr + 8#64) + BitVec.ofNat 64 24 = a.pollSretPtr + 32#64 by bv_omega] at happ
          unfold PollReadyVecResultOwn
          refine Entails.trans ?_ (sepExists_intro _ tail16)
          rw [pure_eq_emp ⟨hsret_48, htl16⟩, emp_sepConj, hw0]
          sep_rw [Entails.of_eq hpair, Entails.of_eq h40, Entails.of_eq happ]
          sep_rw [sepImp_mp_swap (ptsTo (a.pollSretPtr + 8#64) .full vecBs24)
            (RustVecU8Own m.Block (a.pollSretPtr + 8#64) .full pt)]
          sep_perm
        refine reaches_apply_sub hpack_sret
          (by dsimp only [resultOkNeg2Word, ptsToU32, ptsToU64, ptsToU128]
              sep_frame; exact Entails.rfl) ?_
        refine reaches_forget_ptsTo_len (spF + 0x380#64)
          (bs := leBytes128 (word128OfBytesLE ((vecBs24 ++ tail16).drop 4) 0) ++
            leBytes128 (word128OfBytesLE ((vecBs24 ++ tail16).drop 20) 0))
          32 rfl (by sep_frame; exact Entails.rfl) ?_
        refine reaches_forget_at (spF + 0x3a0#64) 4 ?_
        refine reaches_forget_ptsTo_len (rb0.sp - 112#64) 16 rfl (by sep_frame; exact Entails.rfl) ?_
        refine reaches_forget_ptsTo_len (rb0.sp - 96#64) 16 rfl (by sep_frame; exact Entails.rfl) ?_
        refine reaches_forget_ptsTo_len (rb0.sp - 80#64) 16 rfl (by sep_frame; exact Entails.rfl) ?_
        refine reaches_forget_ptsTo_len (rb0.sp - 64#64) 16 rfl (by sep_frame; exact Entails.rfl) ?_
        refine reaches_forget_ptsTo_len (rb0.sp - 48#64) 16 rfl (by sep_frame; exact Entails.rfl) ?_
        refine reaches_forget_ptsTo_len (rb0.sp - 32#64) 16 rfl (by sep_frame; exact Entails.rfl) ?_
        refine reaches_forget_ptsTo_len (rb0.sp - 16#64) 16 rfl (by sep_frame; exact Entails.rfl) ?_
        sep_rw [uninit_merge spF 0x380 32 0x3a0, uninit_merge spF 0x3a0 4 0x3a4,
          uninit_merge spF 0x3a4 0x8dc 0xc80]
        have hstk3312 : (ptsToUninit spF 0xc80 ∗ ptsToUninit (rb0.sp - 112#64) 16 ∗
            ptsToUninit (rb0.sp - 96#64) 16 ∗ ptsToUninit (rb0.sp - 80#64) 16 ∗
            ptsToUninit (rb0.sp - 64#64) 16 ∗ ptsToUninit (rb0.sp - 48#64) 16 ∗
            ptsToUninit (rb0.sp - 32#64) 16 ∗ ptsToUninit (rb0.sp - 16#64) 16 ∗
            StackBelow spF rem) ⊢ StackBelow rb0.sp (rem + 3312) := by
          have hm1 : ptsToUninit (rb0.sp - 112#64) 16 ∗ ptsToUninit (rb0.sp - 96#64) 16 =
              ptsToUninit (rb0.sp - 112#64) 32 := by
            rw [show rb0.sp - 96#64 = (rb0.sp - 112#64) + 16#64 by bv_omega]
            exact uninit_merge (rb0.sp - 112#64) 16 16 32
          have hm2 : ptsToUninit (rb0.sp - 112#64) 32 ∗ ptsToUninit (rb0.sp - 80#64) 16 =
              ptsToUninit (rb0.sp - 112#64) 48 := by
            rw [show rb0.sp - 80#64 = (rb0.sp - 112#64) + 32#64 by bv_omega]
            exact uninit_merge (rb0.sp - 112#64) 32 16 48
          have hm3 : ptsToUninit (rb0.sp - 112#64) 48 ∗ ptsToUninit (rb0.sp - 64#64) 16 =
              ptsToUninit (rb0.sp - 112#64) 64 := by
            rw [show rb0.sp - 64#64 = (rb0.sp - 112#64) + 48#64 by bv_omega]
            exact uninit_merge (rb0.sp - 112#64) 48 16 64
          have hm4 : ptsToUninit (rb0.sp - 112#64) 64 ∗ ptsToUninit (rb0.sp - 48#64) 16 =
              ptsToUninit (rb0.sp - 112#64) 80 := by
            rw [show rb0.sp - 48#64 = (rb0.sp - 112#64) + 64#64 by bv_omega]
            exact uninit_merge (rb0.sp - 112#64) 64 16 80
          have hm5 : ptsToUninit (rb0.sp - 112#64) 80 ∗ ptsToUninit (rb0.sp - 32#64) 16 =
              ptsToUninit (rb0.sp - 112#64) 96 := by
            rw [show rb0.sp - 32#64 = (rb0.sp - 112#64) + 80#64 by bv_omega]
            exact uninit_merge (rb0.sp - 112#64) 80 16 96
          have hm6 : ptsToUninit (rb0.sp - 112#64) 96 ∗ ptsToUninit (rb0.sp - 16#64) 16 =
              ptsToUninit (rb0.sp - 112#64) 112 := by
            rw [show rb0.sp - 16#64 = (rb0.sp - 112#64) + 96#64 by bv_omega]
            exact uninit_merge (rb0.sp - 112#64) 96 16 112
          have hm7 : ptsToUninit spF 0xc80 ∗ ptsToUninit (rb0.sp - 112#64) 112 =
              ptsToUninit spF 3312 := by
            rw [show rb0.sp - 112#64 = spF + BitVec.ofNat 64 0xc80 by dsimp only [spF]; bv_omega]
            exact uninit_merge spF 0xc80 112 3312
          sep_rw [Entails.of_eq hm1, Entails.of_eq hm2, Entails.of_eq hm3, Entails.of_eq hm4,
            Entails.of_eq hm5, Entails.of_eq hm6, Entails.of_eq hm7]
          have hf := Entails.of_eq (AtomSep.stackBelow_free_uninit
            (sp := rb0.sp) (rem := rem) (frame := 3312) hf_le)
          rw [show rb0.sp - BitVec.ofNat 64 3312 = spF from rfl] at hf
          exact Entails.trans (by sep_perm) hf
        refine reaches_apply_sub hstk3312 (by sep_frame; exact Entails.rfl) ?_
        have hsimdFin : SimdV10To15Eq rb0 rbFin :=
          simdV10To15Eq_upd (simdV10To15Eq_upd (simdV10To15Eq_step
            (simdV10To15Eq_upd (simdV10To15Eq_upd
              (simdV10To15Eq_step (simdV10To15Eq_step hsimdD hcsF) hcsSS))) hcsP))
        have hcsFin : CalleeSavedPreserved rb0 rbFin :=
          cs_of_fields
            (hd8 := by dsimp only [rbFin]; exact zext128_trunc64 _)
            (hd9 := by dsimp only [rbFin]; exact zext128_trunc64 _)
            (hd10 := hsimdFin.1) (hd11 := hsimdFin.2.1) (hd12 := hsimdFin.2.2.1)
            (hd13 := hsimdFin.2.2.2.1) (hd14 := hsimdFin.2.2.2.2.1)
            (hd15 := hsimdFin.2.2.2.2.2)
        sym_steps 1; sym_bind_regs rbRet
        have hcsRet : CalleeSavedPreserved rb0 rbRet := hcsFin
        refine Reaches.mono_post (fun _ => sepConj_mono_right _ ?_) (Reaches.refl onExit rb0.x30 _)
        refine Entails.trans ?_ (sepExists_intro _ rbRet)
        refine pure_sepConj_intro_left hcsRet ?_
        have hw := hwand pa2 sa2 hpa2 hsa2
        refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ hw))
        dsimp only [ptsToU8]; sep_cancel
  sym_branch hdz
  · sym_bind_regs rD0; sep_rw [Entails.of_eq ht40U_sp.symm]
    exact Reaches.mono_pre
      (by dsimp only [MdpArgsBlock, ptsToU32, ptsToU64]; sep_cancel)
      (hjoinD rD0 cs_of_fields)
  · sym_steps 1; sym_step; sym_bind_regs rCallD
    have hcsPre : CalleeSavedPreserved rPreD rCallD := cs_of_fields
    exact reaches_blr_call (rb := rCallD) (cap := rem)
      (nextPc := (shiftAtomPl pl bug35MdpClosureAtom.id b35Win03e8Atom.id 0x3e8).atomAddr
        b35Win03e8Atom.id + 0x78#64)
      hs.fut_drop_noop_ok hspF_al rfl (by dsimp [noopRetSpec]; omega)
      (by dsimp only [noopRetSpec]; sep_frame; exact Entails.rfl)
      fun rD1 hcsD1 => by
        sep_rw [Entails.of_eq ht40U_sp.symm]
        exact Reaches.mono_pre
          (by dsimp only [MdpArgsBlock, ptsToU32, ptsToU64]; sep_cancel)
          (hjoinD rD1 (CalleeSavedPreserved.trans hcsPre hcsD1))

/-! ## 5. Top-Level `bug35_mdp_closure_ok` & `bug35_handshake_decrypt_prekey_ok` -/

set_option maxHeartbeats 500000 in
/-- Full closure contract for Bug35's `bug35MdpClosureAtom` on `bug35DecPrekeyDom` /
`bug35DecPrekeyEval` (`CliHrmLoadedCtx`-free). -/
theorem bug35_mdp_closure_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) (abortPre : SepProp)
    (hpl : Bug35DecPrekeyPlacement pl) (hndef_mc : pl.undefWeak "memcpy" = false := by rfl)
    (hctx : ctx ⊢ Bug35DecPrekeyCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ m.Ctx) (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hp : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (hpool : Bug35SmallPool onExit pl ctx m)
    (hfmt_ok : ProtocolAddrFmtOk onExit pl ctx m pops)
    (hspqr_panic : SpqrRecvPanicOk onExit pl ctx m F K pops abortPre)
    (hevict : pops.dhRatchetEvict = true := by rfl)
    (pollSretPtr futPtr cxPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr
      csprngPtr wakerVt nextPtr : BitVec 64)
    (dqCt dqR dqL dqSpk dqFs dqTape : Dfrac) (entries : FsPath → Option FsEntry)
    (pm : PreKeySignalMessage) (innerAddrs : Option (List (BitVec 8)))
    (rName : List (BitVec 8)) (rDev : BitVec 8) (lName : List (BitVec 8)) (lDev : BitVec 8)
    (chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess : DirChanges)
    (tape : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hcommit : pops.commitSpqrState = true := by rfl)
    (hmlkem : pops.allowMlKem := by trivial) :
    AbiCallOk onExit (pl.atomAddr bug35MdpClosureAtom.id) ctx
      (bug35MdpClosureSpec m F K pops sops pollSretPtr futPtr cxPtr ctPtr remotePtr localPtr
        sessPtr idPtr opkPtr spkPtr kpkPtr csprngPtr wakerVt nextPtr dqCt dqR dqL dqSpk dqFs
        dqTape entries pm innerAddrs rName rDev lName lDev chIdOwn chIdPeers chSpk chKpkOt
        chKpkLr chOpk chSess tape physAvail slotsAvail) := by
  intro rb0 stackCap hsp0 hneed
  dsimp only [bug35MdpClosureSpec]
  refine LibsignalBinary.Proofs.Cli.HandshakeBase.reaches_pure_4th fun hpre => ?_
  rcases hpre with ⟨hx0, hx1, hx2, hs1, hs2, hs3, hf1, hf2, hf3, hcx1, hcx2, hcx3,
    hct1, hct2, hct3, hr1, hr2, hl1, hl2, hss1, hss2, hid1, hid2, hid3,
    hopk1, hopk2, hspk1, hspk2, hkpk1, hkpk2, hkpk3, hcs1, _, hsm_addrs, hdom, hpa_tot, hsa_tot⟩
  rcases hdom with ⟨hrn_len, _, _, _, _, _, _, _, _, _, hct_le, hv_sess, hv_peers,
    hch_id, hch_sess, hbs_deser, hpeer_some,
    sd, remIk, pt, sd'', serBs, sc, rc0, ppk, pkp,
    hload, hpm_bnd, hpm, hrem_ne, hrem_dec, hpk_eq, hsv4, hmv4,
    h1ne, h3ne, hal_ne, hpq_ne, hsc_eq, hrc_eq, hppk_eq, hppk_ne, hpkp_eq, hpkp_ne,
    htarget, htd_ok, hser_bnd, hser_ok⟩
  have h2ne : sd.remoteIdentityPublic ≠ [] := by
    intro h0; rw [h0] at hrem_ne; simp at hrem_ne
  rcases htarget with ⟨hcl_bnd, _, hcl_phys, hcl_slots, htry_bnd, htd_pred, hset, _⟩
  let a : MdpFrontArgs :=
    { pollSretPtr := pollSretPtr, futPtr := futPtr, cxPtr := cxPtr, ctPtr := ctPtr,
      remoteAddrPtr := remotePtr, localAddrPtr := localPtr, sessionStorePtr := sessPtr,
      identityStorePtr := idPtr, preKeyStorePtr := opkPtr, signedPreKeyStorePtr := spkPtr,
      kyberPreKeyStorePtr := kpkPtr, csprngPtr := csprngPtr, wakerVt := wakerVt }
  have ha : B35FrontArgsValid a :=
    ⟨hs1, hs2, hs3, hf1, hf2, hf3, hcx1, hcx2, hcx3, hct1, hct2, hct3,
     hr1, hr2, hl1, hl2, hss1, hss2, hid1, hid2, hid3, hopk1, hopk2, hspk1, hspk2, hkpk1, hkpk2, hkpk3, hcs1⟩
  have heval := bug35DecPrekeyEval_eq_ok (chIdOwn := chIdOwn) (chIdPeers := chIdPeers)
    (chSpk := chSpk) (chKpkOt := chKpkOt) (chKpkLr := chKpkLr) (chOpk := chOpk)
    hload hpm hrem_ne hrem_dec hpk_eq hsv4 hmv4 htd_ok hser_ok
  rw [heval]; dsimp only
  -- Stack & resource budget arithmetic
  dsimp only [bug35MdpClosureSpec, messageDecryptPrekeyClosureStack] at hneed
  let rem := stackCap - 3312
  have hstack_eq : stackCap = rem + 3312 := by dsimp only [rem]; omega
  have hrem_a : 80 + m.mallocStackNeed + m.freeStackNeed + pops.callStack + sops.pollStack ≤ rem := by
    dsimp only [rem]; omega
  have hrem_cl : 208 + m.mallocStackNeed ≤ rem := by dsimp only [rem]; omega
  have hrem_td : 432 + tryDecryptStackNeed m pops + pops.callStack ≤ rem := by
    dsimp only [rem]; omega
  have hrem_st : 128 + m.mallocStackNeed + m.freeStackNeed + sops.pollStack ≤ rem := by
    dsimp only [rem]; omega
  have hmc32p : mallocPhysCost 32 ≤ 132608 := by decide
  have hmc32s : mallocSlotsCost 32 ≤ 32 := by decide
  have hsp_p : SMALL_POOL_ENTRY_PHYS ≤ 5000000 := by decide
  have hsp_s : SMALL_POOL_ENTRY_SLOTS ≤ 112 := by decide
  have htd_p := tryDecryptPhysCost_le_linear pops pm.message.ciphertext.length
  have htd_s := tryDecryptSlotsCost_le_const pops pm.message.ciphertext.length
  have hphys_budget :
      (1300000 + sops.sessPollPhys + pops.callPhys) +
      (SMALL_POOL_ENTRY_PHYS + amortizedSessionClonePhysCost sd) +
      tryDecryptPhysCost pops pm.message.ciphertext.length +
      (mallocPhysCost 32 + sops.pollPhys) +
      (mallocPhysCost 32 + sops.sessPollPhys) ≤
      handshakeDecPrekeyPhys pops sops pm.serialized.length := by
    unfold handshakeDecPrekeyPhys; omega
  have hslots_budget :
      (96 + sops.sessPollSlots + pops.callSlots) +
      (SMALL_POOL_ENTRY_SLOTS + amortizedSessionCloneSlotsCost sd) +
      tryDecryptSlotsCost pops pm.message.ciphertext.length +
      (mallocSlotsCost 32 + sops.pollSlots) +
      (mallocSlotsCost 32 + sops.sessPollSlots) ≤
      handshakeDecPrekeySlots pops sops pm.serialized.length := by
    unfold handshakeDecPrekeySlots; omega
  rw [hstack_eq]
  dsimp only [Bug35MdpFutureInitOwn, MdpEnvOwn]
  -- Stage A (`+0x0000` -> `+0x08a0`)
  refine Reaches.mono_pre (by dsimp only [a, MdpArgsBlock]; sep_cancel; exact Entails.rfl)
    (b35_stageA_entry_to_08a0 (rem := rem) (pa0 := physAvail) (sa0 := slotsAvail)
      (dqCt := dqCt) (dqR := dqR) (dqSess := .full) (dqFs := dqFs)
      m a hpl hctx hrt hm hp hs ha hsp0 hx0 hx1 hx2 hrem_a hrn_len hv_sess hbs_deser
      hload hpm_bnd hpm hrem_ne hrem_dec hpk_eq (by omega) (by omega)
      fun hf_le pa1 sa1 rA hpa1 hsa1 hrA1 hrA2 hrA3 hrA4 hrA5 hsimdA => ?_)
  -- Stage B Clone (`+0x08a0` -> `+0x1554`)
  refine b35_stageB_clone_to_1554 m a hpool hpl hctx hrt ha hsp0 hf_le hrem_cl hcl_bnd hsv4 hmv4
    h1ne h2ne h3ne hal_ne hpq_ne hsc_eq hrc_eq hppk_eq hppk_ne hpkp_eq hpkp_ne
    (by omega) (by omega) hrA1 hrA2 hrA3 hrA4 hrA5 hsimdA
    fun rC hrC1 hrC2 hrC3 hrC4 hrC5 hsimdC => ?_
  -- Stage B TryDecrypt + SetSessionState (`+0x1554` -> `+0x3510`)
  refine Reaches.mono_pre (by dsimp only [B35PostClonePre]; sep_cancel; exact Entails.rfl)
    (b35_try_decrypt_to_3510 m a hp hfmt_ok hspqr_panic hpl hndef_mc hctx hrt hm hlog ha
      hsp0 hf_le hrem_td hsm_addrs htry_bnd htd_pred hset hevict hcommit hmlkem htd_ok (by omega) (by omega)
      hrC1 hrC2 hrC3 hrC4 hrC5 hsimdC
      fun pa3 sa3 np' tp' vecBs24 rT hpa3 hsa3 hvec24 hrT1 hrT2 hrT3 hrT4 hrT5 hrT6 hrT7 hrT8
        hsimdT => ?_)
  -- Stage B SaveIdentity (`+0x3510` -> `+0x03e8`)
  refine Reaches.mono_pre (by sep_cancel; exact Entails.rfl)
    (b35_save_identity_to_03e8 m a hs hpl hctx hrt hm ha hid3 hsp0 hf_le hrem_st hrn_len
      hch_id hv_peers hpeer_some (by omega) (by omega) hvec24 hrT1 hrT2 hrT3 hrT4 hrT5 hrT6 hrT7
      hrT8 hsimdT fun pa4 sa4 rS hpa4 hsa4 hrS1 hrS2 hrS3 hrS4 hrS5 hrS6 hrS7 hsimdS => ?_)
  -- Stage B StoreSession + Drop + Epilogue (`+0x03e8` -> `ret`)
  refine Reaches.mono_pre (by sep_cancel; exact Entails.rfl)
    (b35_store_session_to_ret m a hs hpl hctx hrt hm ha hsp0 hf_le hrem_st hrn_len hch_sess
      hser_bnd hser_ok (by omega) (by omega) hrS1 hrS2 hrS3 hrS4 hrS5 hrS6 hrS7 hsimdS
      fun pa5 sa5 hpa5 hsa5 => ?_)
  dsimp only [Bug35MdpClosureReadyPost, MdpEnvOwn, a]
  refine Entails.trans ?_ (sepExists_intro _ pa5)
  refine Entails.trans ?_ (sepExists_intro _ sa5)
  refine Entails.trans ?_ (sepExists_intro _ np')
  refine Entails.trans ?_ (sepExists_intro _ tp')
  rw [pure_eq_emp ⟨by omega, by omega⟩, emp_sepConj]; sep_cancel

/-- Top-level `handshakeDecryptPrekeySpec` contract for `Natural/Bug35` (`CliHrmLoadedCtx`-free). -/
theorem bug35_handshake_decrypt_prekey_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) (hops : CliHrmModelOps)
    (abortEnv : SepProp) {abortPre : SepProp}
    (hpl : Bug35DecPrekeyPlacement pl) (hndef_mc : pl.undefWeak "memcpy" = false := by rfl)
    (hctx : ctx ⊢ Bug35DecPrekeyCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ m.Ctx) (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hp : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (hpool : Bug35SmallPool onExit pl ctx m)
    (hfmt_ok : ProtocolAddrFmtOk onExit pl ctx m pops)
    (hspqr_panic : SpqrRecvPanicOk onExit pl ctx m F K pops abortPre)
    (hevict : pops.dhRatchetEvict = true := by rfl)
    (sretPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr nextPtr : BitVec 64)
    (dqCt dqR dqL dqSpk dqFs dqTape dqSp : Dfrac) (entries : FsPath → Option FsEntry)
    (pm : PreKeySignalMessage) (innerAddrs : Option (List (BitVec 8)))
    (rName : List (BitVec 8)) (rDev : BitVec 8) (lName : List (BitVec 8)) (lDev : BitVec 8)
    (chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess : DirChanges)
    (tape : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hdom : hops.decPrekeyDom = bug35DecPrekeyDom F K pops sops := by rfl)
    (heval : hops.decPrekeyEval = bug35DecPrekeyEval F K pops sops := by rfl)
    (hphys : handshakeDecPrekeyPhys pops sops pm.serialized.length ≤
      hops.hrmPhys pm.serialized.length := by omega)
    (hslots : handshakeDecPrekeySlots pops sops pm.serialized.length ≤
      hops.hrmSlots pm.serialized.length := by omega)
    (hstack : handshakeDecPrekeyStack m pops sops ≤ hops.hrmStack := by omega)
    (hcommit : pops.commitSpqrState = true := by rfl)
    (hmlkem : pops.allowMlKem := by trivial) :
    AbiCallOk onExit (pl.symAddr handshakeDecryptPrekeySym) ctx
      (handshakeDecryptPrekeySpec m hops abortEnv sretPtr ctPtr remotePtr localPtr
        sessPtr idPtr opkPtr spkPtr kpkPtr nextPtr dqCt dqR dqL dqSpk dqFs dqTape dqSp entries pm
        innerAddrs rName rDev lName lDev chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape
        physAvail slotsAvail) :=
  bug35_decrypt_prekey_of_closure_ok m F K pops sops hops abortEnv
    sretPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr nextPtr
    dqCt dqR dqL dqSpk dqFs dqTape dqSp entries pm innerAddrs rName rDev lName lDev
    chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape physAvail slotsAvail
    hpl hctx
    (fun pollSretPtr futPtr cxPtr csprngPtr =>
      bug35_mdp_closure_ok m F K pops sops abortPre hpl hndef_mc hctx hrt hm hlog hp hs hpool
        hfmt_ok hspqr_panic hevict pollSretPtr futPtr cxPtr ctPtr remotePtr localPtr sessPtr
        idPtr opkPtr spkPtr kpkPtr csprngPtr _ nextPtr dqCt dqR dqL dqSpk dqFs dqTape
        entries pm innerAddrs rName rDev lName lDev chIdOwn chIdPeers chSpk chKpkOt chKpkLr
        chOpk chSess tape physAvail slotsAvail hcommit hmlkem)
    hdom heval hphys hslots hstack

end BugInjection.Proofs.Computational.NatTail.Bug35DecryptPrekey4
