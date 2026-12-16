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
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsTypes -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HrmSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront1 -- proof-setup: allow-public-import
public import BugInjection.Proofs.Computational.NatTail.Bug35DecryptPrekey1 -- proof-setup: allow-public-import
import VerifiedLibraries.MuslRust
import LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol1
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol2
import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs
import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt1
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2a
import LibsignalBinary.Proofs.Cli.RatchetDefs
import LibsignalBinary.Proofs.Cli.RatchetClone0
import LibsignalBinary.Proofs.Cli.RatchetDrop1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt2
import LibsignalBinary.Proofs.Cli.RatchetEncrypt3
import LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom

/-!
# `Natural/Bug35` `message_decrypt_prekey` Stage A (`+0x0000` → `+0x08a0`)

Proves Bug35's existing-session fast path from entry `+0x0000` (`state = 0`) through
`load_session`, `SessionRecordRawOwn` copy, `PublicKey::serialize`, `promote_matching_session`,
`remote_identity_key`, `PublicKey::eq`, `drop_glue<process_prekey_impl>` (`state = 1`), and
Stage B stack setup to `+0x08a0`, completely skipping `is_trusted_identity`.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 20000

public section

namespace BugInjection.Proofs.Computational.NatTail.Bug35DecryptPrekey2

open Arm64
open Arm64.Process (ProcessOutcome)
open LibsignalBinary.Proofs.Runtime.Defs (openatCap)
open AtomSep (
  SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved AbiCallOk
  CodeAtomLoaded StackBelow Reaches emp regsOwn ptsTo ptsToU8 ptsToU16 ptsToU32 ptsToU64 ptsToU128
  ptsToUninit fdCredit fsEntries emp_sepConj sepConj_emp sepConj_comm sepConj_assoc
  sepConj_mono sepConj_mono_left sepConj_mono_right sepConj_elim_left sepConj_elim_right
  sepExists_intro sepExists_elim sepExists_mono sepExists_sepConj_left
  pure_sepConj_intro_left pure_sepConj_elim_left sepImp_intro sepImp_mp pers_dup
  ptsTo_append ptsToUninit_add
)
open AtomSep.ObjLink (CodeAtom LinkPlacement)
open VerifiedLibraries.MuslRust (
  memcpyUninitSpec memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open CryptoGames.LibsignalSession (ShaCompress IdentityKey PublicKey SignalProtocolError)
open CryptoGames.LibsignalSessionApi (PreKeySignalMessage)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open LibsignalBinary.Generated.Cli (cst8Atom)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord resultOkNeg2Word RustVecU8Own RustVecVecU8Own RustVecU8SliceOwn
  PublicKeyAt IdentityKeyAt ProtoSessionData SessionStructureOwn OptSessionStructureOwn
  SessionRecordRawOwn SignalMessageOwn RustBoxSliceOwn
)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (
  addressTextBytes CliAddressRef CliAddressOwn PreKeySignalMessageOwn DirOwn
  OptPreKeyIdAt OptKyberPayloadOwn
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (
  decodeIdentityKey BoxSliceRegsOwn RemoteIkResultOwn PromoteMatchingResultOwn
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps CliExtProtocol)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 (
  publicKeyEqSpec_frameX16 publicKeyEqSpec_frameX30
  publicKeySerializeSpec_frameX16 publicKeySerializeSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol2 (
  sessionStateRemoteIkSpec_frameX16 sessionStateRemoteIkSpec_frameX30
  sessionRecordPromoteMatchingSpec_frameX16 sessionRecordPromoteMatchingSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (
  sessionStoreVtAtom identityStoreVtAtom preKeyStoreVtAtom signedPreKeyStoreVtAtom
  kyberPreKeyStoreVtAtom loadSessionFutVtAtom cliDropGlueGetIdentityClosureAtom
  loadSessionPollAtom StoresTraitVtablesLoaded
  loadSessionSym storeSessionSym saveIdentitySym noopRetSpec noopRetSpec_frameX16
  noopRetSpec_frameX30 DirValidRead dirGetOpt sessionsDirBytes evalLoadSession
  LoadSessionPollResultOwn BoxedFuture24AddrOwn
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs (
  loadSessionSpec boxed24AddrTraitSpec loadSessionPollSpec
  loadSessionPollSpec_frameX16 loadSessionPollSpec_frameX30
  boxed24AddrTraitSpec_frameX16 boxed24AddrTraitSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliStoresSpqrOps CliExtStoresSpqr)
open LibsignalBinary.Proofs.Cli.HrmSpecs (DirChanges)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt1 (td_ctx_memcpy)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0 (
  MdpSavedRegs SimdV10To15Eq simdV10To15Eq_refl simdV10To15Eq_step
  BoxedFutRawOwn boxedFut24Addr_to_raw
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront1 (
  MdpFrontArgs MdpArgsBlock regs_eq_of_fields simdV10To15Eq_upd sepImp_mp_swap
  reaches_pers_extract reaches_bupd_sub reaches_with_fut_vt HasCtx StripMdpSub
  neg1_add1_ne_zero neg2_add2_ne_zero neg3_add3_ne_zero split_tail40_for_exit
  reaches_forget_argsBlock cs_of_fields split_uninit
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2a (
  split_ptsTo_32_4_2_8_8_8_2 reaches_forget_u32 reaches_forget_u16
)
open LibsignalBinary.Proofs.Cli.RatchetDefs (mallocPhysCost_le_linear mallocSlotsCost_le_const)
open LibsignalBinary.Proofs.Cli.RatchetClone0 (pure_eq_emp RelocAt reloc_pair)
open LibsignalBinary.Proofs.Cli.RatchetDrop1 (
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  dealloc_no_refund_in_rt_ctx reaches_merge_uninit
)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (
  RelocHead reloc_u64 reloc_ptsTo_len relocHead_of_word_tail
  relocHead_exists relocHead_frame_r relocHead_pair relocAt_of_relocHead
  IsVecCapWord relocHead_sessionStructure split_ptsTo_word64
  reaches_materialize_uninit reaches_blr_call
)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt2 (
  reaches_forget_ptsTo_len reaches_forget_u64 reaches_forget_u8
)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt3 (
  readSlice_zero_leBytes128_pair word128OfBytesLE_leBytes128_pair_0
  word128OfBytesLE_leBytes128_pair_16 reaches_apply_sub
)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (
  shiftAtomPl shiftAtomAddr
)
open BugInjection.Proofs.Computational.NatTail.Bug35DecryptPrekeySubAtoms (
  bug35MdpClosureAtom b35Win0000Atom b35Win0000Atom_ok b35Win0210Atom b35Win0210Atom_ok
  b35Win03e8Atom b35Win03e8Atom_ok b35Win05b8Atom b35Win05b8Atom_ok
  b35Win0b20Atom b35Win0b20Atom_ok
)
open BugInjection.Proofs.Computational.NatTail.Bug35DecryptPrekey1 (
  Bug35DecPrekeyPlacement Bug35DecPrekeyCtx b35_ctx_try_decrypt b35_ctx_stores_vt
  bug35DropPpiState1Spec_frameX16 bug35DropPpiState1Spec_frameX30
  bug35_drop_process_prekey_state1_ok liftB35SymOk liftB35AtomOk reaches_with_b35Sub
)

attribute [local simp]
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  noopRetSpec_frameX16 noopRetSpec_frameX30
  boxed24AddrTraitSpec_frameX16 boxed24AddrTraitSpec_frameX30
  loadSessionPollSpec_frameX16 loadSessionPollSpec_frameX30
  publicKeyEqSpec_frameX16 publicKeyEqSpec_frameX30
  publicKeySerializeSpec_frameX16 publicKeySerializeSpec_frameX30
  sessionStateRemoteIkSpec_frameX16 sessionStateRemoteIkSpec_frameX30
  sessionRecordPromoteMatchingSpec_frameX16 sessionRecordPromoteMatchingSpec_frameX30
  bug35DropPpiState1Spec_frameX16 bug35DropPpiState1Spec_frameX30
  readSlice_zero_leBytes128_pair word128OfBytesLE_leBytes128_pair_0
  word128OfBytesLE_leBytes128_pair_16

/-! ## 1. Validity, Vtable Slots, Sub-Atom Exit, & Stage-B Precondition -/

/-- Valid argument invariants for Bug35's `message_decrypt_prekey` (`futPtr` is 8-byte aligned
with size `0x790`, matching Bug35's `decrypt_prekey` outer stack layout). -/
@[expose] def B35FrontArgsValid (a : MdpFrontArgs) : Prop :=
  a.pollSretPtr ≠ 0#64 ∧ a.pollSretPtr.toNat % 8 = 0 ∧ a.pollSretPtr.toNat + 48 ≤ 2 ^ 64 ∧
  a.futPtr ≠ 0#64 ∧ a.futPtr.toNat % 8 = 0 ∧ a.futPtr.toNat + 0x790 ≤ 2 ^ 64 ∧
  a.cxPtr ≠ 0#64 ∧ a.cxPtr.toNat % 8 = 0 ∧ a.cxPtr.toNat + 24 ≤ 2 ^ 64 ∧
  a.ctPtr ≠ 0#64 ∧ a.ctPtr.toNat % 8 = 0 ∧ a.ctPtr.toNat + 248 ≤ 2 ^ 64 ∧
  a.remoteAddrPtr ≠ 0#64 ∧ a.remoteAddrPtr.toNat % 8 = 0 ∧
  a.localAddrPtr ≠ 0#64 ∧ a.localAddrPtr.toNat % 8 = 0 ∧
  a.sessionStorePtr ≠ 0#64 ∧ a.sessionStorePtr.toNat % 8 = 0 ∧
  a.identityStorePtr ≠ 0#64 ∧ a.identityStorePtr.toNat % 8 = 0 ∧
  a.identityStorePtr.toNat + 80 ≤ 2 ^ 64 ∧
  a.preKeyStorePtr ≠ 0#64 ∧ a.preKeyStorePtr.toNat % 8 = 0 ∧
  a.signedPreKeyStorePtr ≠ 0#64 ∧ a.signedPreKeyStorePtr.toNat % 8 = 0 ∧
  a.kyberPreKeyStorePtr ≠ 0#64 ∧ a.kyberPreKeyStorePtr.toNat % 8 = 0 ∧
  a.kyberPreKeyStorePtr.toNat + 80 ≤ 2 ^ 64 ∧
  a.csprngPtr ≠ 0#64

theorem b35_vt_load_session {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ Bug35DecPrekeyCtx pl) :
    ctx ⊢ ptsToU64 (pl.atomAddr sessionStoreVtAtom.id + 0x18#64) .discarded
      (pl.symAddr loadSessionSym) :=
  Entails.trans (b35_ctx_stores_vt hctx)
    (by unfold StoresTraitVtablesLoaded; exact pure_sepConj_elim_left fun _ => by sep_cancel)

theorem b35_vt_store_session {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ Bug35DecPrekeyCtx pl) :
    ctx ⊢ ptsToU64 (pl.atomAddr sessionStoreVtAtom.id + 0x20#64) .discarded
      (pl.symAddr storeSessionSym) :=
  Entails.trans (b35_ctx_stores_vt hctx)
    (by unfold StoresTraitVtablesLoaded; exact pure_sepConj_elim_left fun _ => by sep_cancel)

theorem b35_vt_save_identity {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ Bug35DecPrekeyCtx pl) :
    ctx ⊢ ptsToU64 (pl.atomAddr identityStoreVtAtom.id + 0x28#64) .discarded
      (pl.symAddr saveIdentitySym) :=
  Entails.trans (b35_ctx_stores_vt hctx)
    (by unfold StoresTraitVtablesLoaded; exact pure_sepConj_elim_left fun _ => by sep_cancel)

theorem b35_memcpy_uninit_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (dqSrc : Dfrac)
    (bs : List (BitVec 8)) (hpl : Bug35DecPrekeyPlacement pl)
    (hctx : ctx ⊢ Bug35DecPrekeyCtx pl) :
    AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dqSrc bs) :=
  AbiCallOk.mono_ctx (td_ctx_memcpy (b35_ctx_try_decrypt hctx))
    (VerifiedLibraries.MuslRust.memcpy_uninit_sym_ok dqSrc bs hpl.hrm.sym_memcpy)

theorem exit_b35Sub {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} (ctx : SepProp)
    {P Q : SepProp} {post : BitVec 64 → SepProp} {pcSub : BitVec 64} (targetOff : BitVec 64)
    (hpc : pcSub = pl.atomAddr bug35MdpClosureAtom.id + targetOff)
    [hd : HasCtx ctx P] [hs : StripMdpSub ctx P Q]
    (hk : Reaches onExit (pl.atomAddr bug35MdpClosureAtom.id + targetOff) (ctx ∗ Q) post) :
    Reaches onExit pcSub P post := by
  rw [hpc]; exact Reaches.mono_pre (Entails.trans hd.dup (sepConj_mono_right ctx hs.entails)) hk

macro "exit_b35_to " c:term:max targetOff:term : tactic =>
  `(tactic| (apply exit_b35Sub $c $targetOff; on_goal 1 => (dsimp only [shiftAtomPl, shiftAtomAddr]; simp only [BEq.rfl, ↓reduceIte, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]; try rfl)))

/-- Spatial state of `bug35MdpClosureAtom` at `+0x08a0#64` (Stage B entry, right before
cloning `sd.localIdentityPublic`). -/
@[expose] def B35StageBPre {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (a : MdpFrontArgs) (rb0 rb : MachineRegs)
    (rem pa sa : Nat) (dqCt : Dfrac) (pm : PreKeySignalMessage)
    (innerAddrs : Option (List (BitVec 8))) (sd : ProtoSessionData)
    (ctx Frame : SepProp) : SepProp :=
  let spF := rb0.sp - 0xcf0#64
  ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit a.pollSretPtr 48 ∗
  ptsToUninit a.futPtr 0x70 ∗ MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
  SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] (some sd) ∗
  ptsToUninit (a.futPtr + 0x250#64) 0x48 ∗
  ptsToU32 (a.futPtr + 0x298#64) .full 2#32 ∗
  ptsToUninit (a.futPtr + 0x29c#64) 0x24 ∗
  ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗
  ptsToUninit (a.futPtr + 0x2c1#64) 0x4cf ∗
  PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
  ptsToUninit spF 0x60 ∗
  ptsToU64 (spF + 0x60#64) .full (a.futPtr + 0xf8#64) ∗
  ptsToU64 (spF + 0x68#64) .full (a.futPtr + 0xe0#64) ∗
  ptsToUninit (spF + 0x70#64) 0x18 ∗
  ptsToU64 (spF + 0x88#64) .full a.localAddrPtr ∗
  ptsToUninit (spF + 0x90#64) 0x10 ∗
  ptsToU64 (spF + 0xa0#64) .full a.remoteAddrPtr ∗
  ptsToU64 (spF + 0xa8#64) .full a.ctPtr ∗
  ptsToU64 (spF + 0xb0#64) .full (a.ctPtr + 0xc8#64) ∗
  ptsToU32 (spF + 0xb8#64) .full (pm.message.messageVersion.zeroExtend 32) ∗
  ptsToUninit (spF + 0xbc#64) 0xc ∗
  ptsToU64 (spF + 0xc8#64) .full a.cxPtr ∗
  ptsToU64 (spF + 0xd0#64) .full a.pollSretPtr ∗
  ptsToUninit (spF + 0xd8#64) 0x2d8 ∗
  ptsToU64 (spF + 0x3b0#64) .full a.remoteAddrPtr ∗
  ptsToUninit (spF + 0x3b8#64) 4 ∗
  ptsToU8 (spF + 0x3bc#64) .full 3#8 ∗
  ptsToUninit (spF + 0x3bd#64) 0x1b ∗
  ptsToU64 (spF + 0x3d8#64) .full 0#64 ∗
  ptsToU64 (spF + 0x3e0#64) .full 8#64 ∗
  ptsToU64 (spF + 0x3e8#64) .full 0#64 ∗
  ptsToUninit (spF + 0x3f0#64) 0x890 ∗
  MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗ m.Heap pa sa ∗ Frame

/-! ## 2. Byte / Word Split Helpers -/

private theorem ptsTo_pair64_split (p a b : BitVec 64) :
    ptsTo p .full (leBytes64 a ++ leBytes64 b) =
      (ptsToU64 p .full a ∗ ptsToU64 (p + 8#64) .full b) := by
  have h := ptsTo_append (addr := p) (dq := .full)
    (bs1 := leBytes64 a) (bs2 := leBytes64 b) (by simp)
  rw [show (leBytes64 a).length = 8 from rfl, show p + BitVec.ofNat 64 8 = p + 8#64 from rfl] at h
  exact h

private theorem ptsTo_quad64_split (p a b c d : BitVec 64) :
    ptsTo p .full ((leBytes64 a ++ leBytes64 b) ++ (leBytes64 c ++ leBytes64 d)) =
      (ptsToU64 p .full a ∗ ptsToU64 (p + 8#64) .full b ∗
        ptsToU64 (p + 16#64) .full c ∗ ptsToU64 (p + 24#64) .full d) := by
  have h1 := ptsTo_append (addr := p) (dq := .full)
    (bs1 := leBytes64 a ++ leBytes64 b) (bs2 := leBytes64 c ++ leBytes64 d) (by simp)
  rw [show (leBytes64 a ++ leBytes64 b).length = 16 from rfl,
      show p + BitVec.ofNat 64 16 = p + 16#64 from rfl] at h1
  rw [h1, ptsTo_pair64_split p a b, ptsTo_pair64_split (p + 16#64) c d,
      show (p + 16#64) + 8#64 = p + 24#64 by bv_omega, sepConj_assoc]

private theorem leBytes128_append64 (a b : BitVec 64) :
    leBytes128 (b ++ a) = leBytes64 a ++ leBytes64 b := by
  have h0 : word128OfBytesLE (leBytes64 a ++ leBytes64 b) 0 = b ++ a := by simp
  rw [← h0, AtomSep.Pure.leBytes128_word128OfBytesLE (by simp), List.drop_zero,
      List.take_of_length_le (by simp)]

private theorem word128_quad64_16_r (a b c d : BitVec 64) :
    word128OfBytesLE (leBytes64 a ++ (leBytes64 b ++ (leBytes64 c ++ leBytes64 d))) 16 =
      d ++ c := by
  rw [← List.append_assoc, ← leBytes128_append64 a b, ← leBytes128_append64 c d,
      word128OfBytesLE_leBytes128_pair_16]

private theorem truncate64_append64 (a b : BitVec 64) :
    BitVec.truncate 64 (b ++ a) = a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_append, hi, decide_true, Bool.true_and,
    ↓reduceIte]

private theorem split_360_8_40_312 (p : BitVec 64) {bs : List (BitVec 8)} (h : bs.length = 360) :
    ptsTo p .full bs =
      (ptsToU64 p .full (word64OfBytesLE bs 0) ∗
        ptsTo (p + 8#64) .full ((bs.drop 8).take 40) ∗
        ptsTo (p + 48#64) .full (bs.drop 48)) := by
  rw [split_ptsTo_word64 p (n := 352) (by omega)]
  have ht : bs.drop 8 = (bs.drop 8).take 40 ++ (bs.drop 8).drop 40 :=
    (List.take_append_drop 40 _).symm
  have hl1 : ((bs.drop 8).take 40).length = 40 := by simp [h]
  have hl2 : ((bs.drop 8).drop 40).length = 312 := by simp [h]
  conv_lhs => rhs; rw [ht]
  rw [ptsTo_append (addr := p + 8#64) (by rw [hl1, hl2]; decide), hl1,
      show (p + 8#64) + BitVec.ofNat 64 40 = p + 48#64 by bv_omega, List.drop_drop]

private theorem relocHead_sessionRecordRawOwn (block : BitVec 64 → Nat → SepProp)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData) :
    RelocHead (fun p => SessionRecordRawOwn block p .full prev curr) 360 IsVecCapWord := by
  have hvec : RelocHead (fun p => RustVecVecU8Own block p .full prev) 16 IsVecCapWord := by
    unfold RustVecVecU8Own
    refine relocHead_exists fun cap => relocHead_exists fun bufPtr => ?_
    intro src dst hdst; simp only [↓reduceIte]
    refine pure_sepConj_elim_left fun ⟨_, hle, hc63, hc24, hne, hal, hbnd⟩ => ?_
    have hw0 : IsVecCapWord (BitVec.ofNat 64 cap) := by
      unfold IsVecCapWord vecNoneNicheWord resultOkNeg2Word
      refine ⟨?_, ?_, ?_⟩ <;> bv_omega
    let HeapRest := if cap = 0 then emp else
      RustVecU8SliceOwn block bufPtr .full prev ∗
      (ptsToUninit (bufPtr + BitVec.ofNat 64 (24 * prev.length)) (24 * (cap - prev.length)) ∗
        block bufPtr (24 * cap))
    have hp := relocHead_frame_r HeapRest
      (relocHead_of_word_tail hw0
        (reloc_pair (reloc_u64 .full bufPtr) (reloc_u64 .full (BitVec.ofNat 64 prev.length))))
      src dst hdst
    dsimp only [HeapRest] at hp; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp
    refine Entails.trans (by sep_perm) (Entails.trans hp (sepExists_mono fun w0 =>
      sepExists_mono fun bs16 => ?_))
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_)))
    rw [pure_eq_emp ⟨hdst, hle, hc63, hc24, hne, hal, hbnd⟩, emp_sepConj]
    exact Entails.trans (sepImp_mp _ _) (by sep_perm)
  have hopt : RelocAt (fun q => OptSessionStructureOwn block q .full curr) .full 344 := by
    cases curr with
    | none =>
      intro src dst hdst; dsimp only [OptSessionStructureOwn]
      refine sepExists_elim fun t336 => pure_sepConj_elim_left fun ⟨_, hl⟩ => ?_
      have hp := reloc_pair (reloc_u64 .full vecNoneNicheWord)
        (reloc_ptsTo_len .full t336 336 hl) src dst hdst
      dsimp only at hp
      refine Entails.trans hp (sepExists_mono fun bs =>
        sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_)))
      refine Entails.trans (sepImp_mp _ _) (Entails.trans ?_ (sepExists_intro _ t336))
      rw [pure_eq_emp ⟨hdst, hl⟩, emp_sepConj]; exact Entails.rfl
    | some sd => exact relocAt_of_relocHead (relocHead_sessionStructure block sd)
  intro src dst hdst; dsimp only [SessionRecordRawOwn]
  refine pure_sepConj_elim_left fun _ => ?_
  have hp := relocHead_pair hvec hopt (by decide) src dst hdst
  dsimp only at hp; simp only [show BitVec.ofNat 64 (8 + 16) = 0x18#64 from rfl] at hp
  refine Entails.trans hp (sepExists_mono fun w0 => sepExists_mono fun bs360 => ?_)
  refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_)))
  rw [pure_eq_emp hdst, emp_sepConj]; exact sepImp_mp _ _

private theorem rustVecU8_head_cap (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (bs : List (BitVec 8)) :
    RustVecU8Own block p .full bs ⊢
      ∃ₛ wCap : BitVec 64, ⌜wCap ≠ vecNoneNicheWord⌝ ∗ ptsToU64 p .full wCap ∗
        (ptsToU64 p .full wCap -∗ RustVecU8Own block p .full bs) := by
  unfold RustVecU8Own
  refine sepExists_elim fun cap => sepExists_elim fun buf =>
    pure_sepConj_elim_left fun hp => ?_
  have hw_ne : BitVec.ofNat 64 cap ≠ vecNoneNicheWord := by
    intro heq; have ht := congrArg BitVec.toNat heq; have hc63 := hp.2.2.1
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        show vecNoneNicheWord.toNat = 2 ^ 64 - 1 by decide] at ht; omega
  refine Entails.trans ?_ (sepExists_intro _ (BitVec.ofNat 64 cap))
  refine pure_sepConj_intro_left hw_ne ?_
  refine sepConj_mono_right (ptsToU64 p .full (BitVec.ofNat 64 cap)) (sepImp_intro ?_)
  refine Entails.trans ?_ (sepExists_intro _ cap)
  refine Entails.trans ?_ (sepExists_intro _ buf)
  refine pure_sepConj_intro_left hp ?_; sep_perm

private theorem rustVecU8_len_lt63 (block : BitVec 64 → Nat → SepProp) (q : BitVec 64)
    (bs : List (BitVec 8)) :
    RustVecU8Own block q .full bs ⊢ ⌜bs.length < 2 ^ 63⌝ ∗ RustVecU8Own block q .full bs := by
  unfold RustVecU8Own
  refine sepExists_elim fun cap => sepExists_elim fun buf =>
    pure_sepConj_elim_left fun hp => ?_
  refine pure_sepConj_intro_left (Nat.lt_of_le_of_lt hp.2.1 hp.2.2.1) ?_
  refine Entails.trans ?_ (sepExists_intro _ cap)
  refine Entails.trans ?_ (sepExists_intro _ buf)
  exact pure_sepConj_intro_left hp Entails.rfl

private theorem sessionStructure_head_and_rem_lt (block : BitVec 64 → Nat → SepProp)
    (p : BitVec 64) (sd : ProtoSessionData) :
    SessionStructureOwn block p .full sd ⊢
      ∃ₛ wCap : BitVec 64, ⌜wCap ≠ vecNoneNicheWord ∧ sd.remoteIdentityPublic.length < 2 ^ 63⌝ ∗
        ptsToU64 p .full wCap ∗ (ptsToU64 p .full wCap -∗ SessionStructureOwn block p .full sd) := by
  unfold SessionStructureOwn
  refine pure_sepConj_elim_left fun hR => ?_
  refine Entails.trans (sepConj_mono (rustVecU8_head_cap block p sd.localIdentityPublic)
    (sepConj_mono_left _ (rustVecU8_len_lt63 block (p + 0x18#64) sd.remoteIdentityPublic))) ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun w => ?_
  simp only [sepConj_assoc]
  refine pure_sepConj_elim_left fun hPw => ?_
  refine Entails.trans (by sep_perm : _ ⊢ ⌜sd.remoteIdentityPublic.length < 2 ^ 63⌝ ∗ _)
    (pure_sepConj_elim_left fun hQ => ?_)
  refine Entails.trans ?_ (sepExists_intro _ w)
  refine pure_sepConj_intro_left ⟨hPw, hQ⟩ ?_
  refine sepConj_mono_right (ptsToU64 p .full w) (sepImp_intro ?_)
  refine pure_sepConj_intro_left hR ?_
  exact Entails.trans (by sep_perm)
    (sepConj_mono_left _ (sepImp_mp_swap (ptsToU64 p .full w) _))

/-! ## 3. Stage A Part 1: Entry `+0x0000` → `load_session` → `+0x05b8` -/

set_option maxHeartbeats 500000 in
private theorem b35_load_copy_to_05b8 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (a : MdpFrontArgs)
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortPre Keep : SepProp} {rb0 rb : MachineRegs} {rem paL saL : Nat}
    {lsFut wHead : BitVec 64} {bs360 : List (BitVec 8)} {sd : ProtoSessionData}
    {post : BitVec 64 → SepProp}
    (hpl : Bug35DecPrekeyPlacement pl) (hctx : ctx ⊢ Bug35DecPrekeyCtx pl)
    (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (ha : B35FrontArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3312 ≤ rb0.sp.toNat)
    (hrem : 48 + m.freeStackNeed ≤ rem) (hwHead : IsVecCapWord wHead) (hbs360 : bs360.length = 360)
    (hsp : rb.sp = rb0.sp - 0xcf0#64) (hx19 : rb.x19 = a.futPtr)
    (hx20 : rb.x20 = a.pollSretPtr) (hx21 : rb.x21 = (rb0.sp - 0xcf0#64) + 0x3f0#64)
    (hx24 : rb.x24 = a.futPtr + 0x2c8#64) (hx25 : rb.x25 = wHead)
    (hx27 : rb.x27 = (rb0.sp - 0xcf0#64) + 0x220#64)
    (hx28 : rb.x28 = (rb0.sp - 0xcf0#64) + 0x380#64)
    (hx29 : rb.x29 = rb0.sp - 0x60#64) (hsimd : SimdV10To15Eq rb0 rb)
    (hk : ∀ (rS : MachineRegs) (w1 : BitVec 64) (tail352 : List (BitVec 8)),
      tail352.length = 352 →
      rS.sp = rb0.sp - 0xcf0#64 → rS.x19 = a.futPtr → rS.x20 = a.pollSretPtr →
      rS.x21 = a.futPtr + 0xe0#64 → rS.x23 = w1 → rS.x24 = a.futPtr + 0x2c8#64 →
      rS.x25 = wHead → rS.x29 = rb0.sp - 0x60#64 → SimdV10To15Eq rb0 rS →
      let spF := rb0.sp - 0xcf0#64
      Reaches onExit (pl.atomAddr bug35MdpClosureAtom.id + 0x05b8#64)
        (ctx ∗ regsOwn rS ∗ StackBelow spF rem ∗
          ptsToUninit (a.futPtr + 0xe0#64) 16 ∗ ptsTo (a.futPtr + 0xf0#64) .full tail352 ∗
          ((ptsToU64 (a.futPtr + 0xe0#64) .full wHead ∗
            ptsTo (a.futPtr + 0xe8#64) .full (leBytes64 w1 ++ tail352)) -∗
            SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] (some sd)) ∗
          ptsToUninit (a.futPtr + 0x2c8#64) 16 ∗
          ptsToUninit spF 0xc8 ∗ ptsToU64 (spF + 0xc8#64) .full a.cxPtr ∗
          ptsToUninit (spF + 0xd0#64) 0xbb0 ∗ m.Heap paL saL ∗ Keep) post) :
    let spF := rb0.sp - 0xcf0#64
    Reaches onExit (pl.atomAddr bug35MdpClosureAtom.id + 0x0210#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗
        ptsToUninit (a.futPtr + 0xe0#64) 0x170 ∗
        ((ptsToU64 (a.futPtr + 0xe0#64) .full wHead ∗
          ptsTo ((a.futPtr + 0xe0#64) + 8#64) .full bs360) -∗
          SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] (some sd)) ∗
        ptsToU64 (a.futPtr + 0x2c8#64) .full lsFut ∗
        ptsToU64 (a.futPtr + 0x2d0#64) .full (pl.atomAddr loadSessionFutVtAtom.id) ∗
        BoxedFuture24AddrOwn m.Block lsFut a.sessionStorePtr a.remoteAddrPtr 1#8 ∗
        ptsToUninit spF 0xc8 ∗ ptsToU64 (spF + 0xc8#64) .full a.cxPtr ∗
        ptsToUninit (spF + 0xd0#64) 0x18 ∗ ptsToUninit (spF + 0xe8#64) 0x138 ∗
        ptsToUninit (spF + 0x220#64) 32 ∗ ptsToUninit (spF + 0x240#64) 4 ∗
        ptsToUninit (spF + 0x244#64) 0x1ac ∗
        ptsToU64 (spF + 0x3f0#64) .full wHead ∗
        ptsToU64 (spF + 0x3f8#64) .full (word64OfBytesLE bs360 0) ∗
        ptsTo (spF + 0x400#64) .full ((bs360.drop 8).take 40) ∗
        ptsTo (spF + 0x428#64) .full (bs360.drop 48) ∗
        ptsToUninit (spF + 0x560#64) 0x720 ∗ m.Heap paL saL ∗ Keep) post := by
  dsimp only; set spF := rb0.sp - 0xcf0#64
  have hfut_lt : a.futPtr.toNat + 0x790 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
  have hsp_lt : spF.toNat + 0xc80 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  let w1 := word64OfBytesLE bs360 0
  let t40 := (bs360.drop 8).take 40
  let t312 := bs360.drop 48
  have hl40 : t40.length = 40 := by simp [t40, hbs360]
  have hl312 : t312.length = 312 := by simp [t312, hbs360]
  refine reaches_bupd_sub (boxedFut24Addr_to_raw m.Block lsFut a.sessionStorePtr
    a.remoteAddrPtr 1#8) (by sep_frame; exact Entails.rfl) ?_
  dsimp only [BoxedFutRawOwn]; sym_open_inv as ⟨hls_ne, _, _⟩; have _ := hls_ne
  have ht40_sp := split_tail40_for_exit (spF + 0x400#64) hl40
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at ht40_sp
  sep_rw [Entails.of_eq ht40_sp]
  refine reaches_with_fut_vt hs.vt_load_session (hk := ?_); dsimp only
  refine reaches_with_b35Sub b35Win0210Atom 0x210 0 hpl hctx b35Win0210Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun [_] hcode2 hven2 => ?_
  have _ := hcode2; have hv28 := hven2 b35Win0210Atom.id 0x28
  have hv54 := hven2 b35Win0210Atom.id 0x54; have _ := hv28; have _ := hv54
  rw [regs_eq_of_fields rb ({ rb with
      sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr,
      x21 := spF + 0x3f0#64, x24 := a.futPtr + 0x2c8#64, x25 := wHead, x27 := spF + 0x220#64,
      x28 := spF + 0x380#64, x29 := rb0.sp - 0x60#64 })
    (hsp := hsp) (h19 := hx19) (h20 := hx20) (h21 := hx21) (h24 := hx24) (h25 := hx25)
    (h27 := hx27) (h28 := hx28) (h29 := hx29)]
  have hmc1_1 : t312.length = (BitVec.zeroExtend 64 (BitVec.truncate 32 312#64)).toNat := hl312
  have hmc1_2 : (spF + 0xe8#64).toNat +
      (BitVec.zeroExtend 64 (BitVec.truncate 32 312#64)).toNat ≤ 2 ^ 64 := by bv_omega
  have hmc1_3 : (spF + 0x428#64).toNat +
      (BitVec.zeroExtend 64 (BitVec.truncate 32 312#64)).toNat ≤ 2 ^ 64 := by bv_omega
  sym_steps; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_call (liftB35SymOk b35Win0210Atom 0x210 (b35_memcpy_uninit_ok .full t312 hpl hctx))
  sym_bind_regs rM1; have hcsM1 := ‹CalleeSavedPreserved _ _›
  have hsimdM1 : SimdV10To15Eq rb0 rM1 := simdV10To15Eq_upd (simdV10To15Eq_step hsimd hcsM1)
  sym_steps to 0x38; sym_bind_regs rPreD
  have hsimdPD : SimdV10To15Eq rb0 rPreD := simdV10To15Eq_upd hsimdM1
  have hjoinD : ∀ rD : MachineRegs, CalleeSavedPreserved rPreD rD →
      Reaches onExit ((shiftAtomPl pl bug35MdpClosureAtom.id b35Win0210Atom.id 0x210).atomAddr
        b35Win0210Atom.id + 0x44#64)
        ((CodeAtomLoaded b35Win0210Atom
            (shiftAtomPl pl bug35MdpClosureAtom.id b35Win0210Atom.id 0x210) ∗ ctx) ∗
          regsOwn rD ∗ StackBelow spF rem ∗
          ptsToU64 (pl.atomAddr loadSessionFutVtAtom.id) .discarded
            (pl.atomAddr cliDropGlueGetIdentityClosureAtom.id) ∗
          ptsToU64 (pl.atomAddr loadSessionFutVtAtom.id + 0x08#64) .discarded 24#64 ∗
          ptsToU64 (pl.atomAddr loadSessionFutVtAtom.id + 0x10#64) .discarded 8#64 ∗
          ptsToU64 (pl.atomAddr loadSessionFutVtAtom.id + 0x18#64) .discarded
            (pl.atomAddr loadSessionPollAtom.id) ∗
          ptsToUninit (a.futPtr + 0xe0#64) 0x170 ∗
          ((ptsToU64 (a.futPtr + 0xe0#64) .full wHead ∗
            ptsTo (a.futPtr + 0xe8#64) .full bs360) -∗
            SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] (some sd)) ∗
          ptsToU64 (a.futPtr + 0x2c8#64) .full lsFut ∗
          ptsToU64 (a.futPtr + 0x2d0#64) .full (pl.atomAddr loadSessionFutVtAtom.id) ∗
          ptsToUninit lsFut 24 ∗ m.Block lsFut 24 ∗
          ptsToUninit spF 0xc8 ∗ ptsToU64 (spF + 0xc8#64) .full a.cxPtr ∗
          ptsToUninit (spF + 0xd0#64) 0x18 ∗ ptsTo (spF + 0xe8#64) .full t312 ∗
          ptsTo (spF + 0x220#64) .full (leBytes128 (word128OfBytesLE (t40.drop 4) 0) ++
            leBytes128 (word128OfBytesLE (t40.drop 20) 0)) ∗
          ptsToU32 (spF + 0x240#64) .full (word32OfBytesLE (t40.drop 36) 0) ∗
          ptsToUninit (spF + 0x244#64) 0x1ac ∗
          ptsToU64 (spF + 0x3f0#64) .full wHead ∗ ptsToU64 (spF + 0x3f8#64) .full w1 ∗
          ptsToU32 (spF + 0x400#64) .full (word32OfBytesLE t40 0) ∗
          ptsToU128 (spF + 0x404#64) .full (word128OfBytesLE (t40.drop 4) 0) ∗
          ptsToU128 (spF + 0x414#64) .full (word128OfBytesLE (t40.drop 20) 0) ∗
          ptsToU32 (spF + 0x424#64) .full (word32OfBytesLE (t40.drop 36) 0) ∗
          ptsTo (spF + 0x428#64) .full t312 ∗ ptsToUninit (spF + 0x560#64) 0x720 ∗
          m.Heap paL saL ∗ Keep) post := by
    intro rD hcsD
    have hsimdD : SimdV10To15Eq rb0 rD := simdV10To15Eq_step hsimdPD hcsD
    rw [regs_eq_of_fields rD ({ rD with
        sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr,
        x21 := lsFut, x22 := (word32OfBytesLE t40 0).zeroExtend 64, x23 := w1,
        x24 := a.futPtr + 0x2c8#64, x25 := wHead, x26 := pl.atomAddr loadSessionFutVtAtom.id,
        x27 := spF + 0x220#64, x28 := spF + 0x380#64, x29 := rb0.sp - 0x60#64 })
      (hsp := hcsD.sp_eq) (h19 := hcsD.x19_eq) (h20 := hcsD.x20_eq) (h21 := hcsD.x21_eq)
      (h22 := hcsD.x22_eq) (h23 := hcsD.x23_eq) (h24 := hcsD.x24_eq) (h25 := hcsD.x25_eq)
      (h26 := hcsD.x26_eq) (h27 := hcsD.x27_eq) (h28 := hcsD.x28_eq) (h29 := hcsD.x29_eq)]
    have hfree_rem : m.freeStackNeed ≤ rem := by omega
    sym_steps
    sym_call (liftB35SymOk b35Win0210Atom 0x210
      (dealloc_no_refund_in_rt_ctx m lsFut 24 paL saL hpl.hrm.runtime hrt_ctx hm))
    sym_bind_regs rF; have hcsF := ‹CalleeSavedPreserved _ _›
    have hsimdF : SimdV10To15Eq rb0 rF := simdV10To15Eq_upd (simdV10To15Eq_step hsimdD hcsF)
    sym_steps; sym_branch hbr2; swap
    · exact False.elim (neg2_add2_ne_zero hwHead.2.1 (by simpa using hbr2))
    · sym_bind_regs rB0; exit_b35_to ctx 0x04dc#64
      have hhe0 : ptsToUninit (a.futPtr + 0xe0#64) 0x170 =
          (ptsToUninit (a.futPtr + 0xe0#64) 16 ∗ ptsToUninit (a.futPtr + 0xf0#64) 4 ∗
            ptsToUninit (a.futPtr + 0xf4#64) 16 ∗ ptsToUninit (a.futPtr + 0x104#64) 16 ∗
            ptsToUninit (a.futPtr + 0x114#64) 4 ∗ ptsToUninit (a.futPtr + 0x118#64) 312) := by
        rw [split_uninit (a.futPtr + 0xe0#64) 16 352 0x170,
            show (a.futPtr + 0xe0#64) + 16#64 = a.futPtr + 0xf0#64 by bv_omega,
            split_uninit (a.futPtr + 0xf0#64) 4 348 352,
            show (a.futPtr + 0xf0#64) + 4#64 = a.futPtr + 0xf4#64 by bv_omega,
            split_uninit (a.futPtr + 0xf4#64) 16 332 348,
            show (a.futPtr + 0xf4#64) + 16#64 = a.futPtr + 0x104#64 by bv_omega,
            split_uninit (a.futPtr + 0x104#64) 16 316 332,
            show (a.futPtr + 0x104#64) + 16#64 = a.futPtr + 0x114#64 by bv_omega,
            split_uninit (a.futPtr + 0x114#64) 4 312 316,
            show (a.futPtr + 0x114#64) + 4#64 = a.futPtr + 0x118#64 by bv_omega]
      sep_rw [Entails.of_eq hhe0]
      refine reaches_with_b35Sub b35Win03e8Atom 0x3e8 0xf4 hpl hctx b35Win03e8Atom_ok rfl
        (by sep_frame; exact Entails.rfl) fun [_] hcode4 hven4 => ?_
      have _ := hcode4; have hv128 := hven4 b35Win03e8Atom.id 0x128; have _ := hv128
      have hmc2_1 : t312.length = (BitVec.zeroExtend 64 (BitVec.truncate 32 312#64)).toNat := hl312
      have hmc2_2 : (a.futPtr + 0x118#64).toNat +
          (BitVec.zeroExtend 64 (BitVec.truncate 32 312#64)).toNat ≤ 2 ^ 64 := by bv_omega
      have hmc2_3 : (spF + 0xe8#64).toNat +
          (BitVec.zeroExtend 64 (BitVec.truncate 32 312#64)).toNat ≤ 2 ^ 64 := by bv_omega
      sym_steps; sym_branch hbr1
      · exact False.elim (neg1_add1_ne_zero hwHead.1 (by simpa using hbr1))
      · sym_steps
        sym_call (liftB35SymOk b35Win03e8Atom 0x3e8 (b35_memcpy_uninit_ok .full t312 hpl hctx))
        sym_bind_regs rM2; have hcsM2 := ‹CalleeSavedPreserved _ _›
        have hsimdM2 : SimdV10To15Eq rb0 rM2 :=
          simdV10To15Eq_upd (simdV10To15Eq_step (simdV10To15Eq_upd hsimdF) hcsM2)
        sym_steps; sym_bind_regs rS0; exit_b35_to ctx 0x05b8#64
        have hf0_pack :
            (ptsToU32 (a.futPtr + 0xf0#64) .full (word32OfBytesLE t40 0) ∗
              ptsTo (a.futPtr + 0xf4#64) .full (leBytes128 (word128OfBytesLE (t40.drop 4) 0)) ∗
              ptsToU128 (a.futPtr + 0x104#64) .full (word128OfBytesLE (t40.drop 20) 0) ∗
              ptsToU32 (a.futPtr + 0x114#64) .full (word32OfBytesLE (t40.drop 36) 0) ∗
              ptsTo (a.futPtr + 0x118#64) .full t312) =
            ptsTo (a.futPtr + 0xf0#64) .full (t40 ++ t312) := by
          dsimp only [ptsToU128]
          have ht := (split_tail40_for_exit (a.futPtr + 0xf0#64) hl40).symm
          dsimp only [ptsToU128] at ht; simp only [BitVec.add_assoc, BitVec.reduceAdd] at ht
          have hm := (ptsTo_append (addr := a.futPtr + 0xf0#64) (dq := .full)
            (bs1 := t40) (bs2 := t312) (by simp [hl40, hl312])).symm
          rw [hl40, show (a.futPtr + 0xf0#64) + 40#64 = a.futPtr + 0x118#64 by bv_omega] at hm
          rw [← hm, ← ht]; simp only [sepConj_assoc]
        have hbs360_eq : leBytes64 w1 ++ (t40 ++ t312) = bs360 := by
          have h8 : leBytes64 w1 = bs360.take 8 := by
            dsimp only [w1]; rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by omega), List.drop_zero]
          have h40 : t40 ++ t312 = bs360.drop 8 := by
            dsimp only [t40, t312]; rw [show (48 : Nat) = 8 + 40 from rfl, ← List.drop_drop]
            exact List.take_append_drop 40 _
          rw [h8, h40, List.take_append_drop]
        dsimp only [ptsToU32, ptsToU128] at hf0_pack
        sep_rw [Entails.of_eq hf0_pack]; rw [← hbs360_eq]
        sep_rw [Entails.of_eq ht40_sp.symm]
        refine reaches_forget_u64 (a.futPtr + 0x2c8#64) _ (by sep_frame; exact Entails.rfl) ?_
        refine reaches_forget_u64 (a.futPtr + 0x2d0#64) _ (by sep_frame; exact Entails.rfl) ?_
        refine reaches_merge_uninit (a.futPtr + 0x2c8#64) 8 8 (by decide)
          (by sep_frame; exact Entails.rfl) ?_
        refine reaches_forget_ptsTo_len (spF + 0xe8#64) 312 hl312
          (by sep_frame; exact Entails.rfl) ?_
        refine reaches_forget_ptsTo_len (spF + 0x220#64) 32 rfl
          (by sep_frame; exact Entails.rfl) ?_
        refine reaches_forget_u32 (spF + 0x240#64) _
          (by dsimp only [ptsToU32]; sep_frame; exact Entails.rfl) ?_
        refine reaches_forget_u64 (spF + 0x3f0#64) _ (by sep_frame; exact Entails.rfl) ?_
        refine reaches_forget_u64 (spF + 0x3f8#64) _ (by sep_frame; exact Entails.rfl) ?_
        refine reaches_forget_ptsTo_len (spF + 0x400#64) 40 hl40
          (by sep_frame; exact Entails.rfl) ?_
        refine reaches_forget_ptsTo_len (spF + 0x428#64) 312 hl312
          (by sep_frame; exact Entails.rfl) ?_
        refine reaches_merge_uninit (spF + 0xd0#64) 0x18 0x138 (by decide)
          (by sep_frame; exact Entails.rfl) ?_
        refine reaches_merge_uninit (spF + 0xd0#64) 0x150 32 (by decide)
          (by sep_frame; exact Entails.rfl) ?_
        refine reaches_merge_uninit (spF + 0xd0#64) 0x170 4 (by decide)
          (by sep_frame; exact Entails.rfl) ?_
        refine reaches_merge_uninit (spF + 0xd0#64) 0x174 0x1ac (by decide)
          (by sep_frame; exact Entails.rfl) ?_
        refine reaches_merge_uninit (spF + 0xd0#64) 0x320 8 (by decide)
          (by sep_frame; exact Entails.rfl) ?_
        refine reaches_merge_uninit (spF + 0xd0#64) 0x328 8 (by decide)
          (by sep_frame; exact Entails.rfl) ?_
        refine reaches_merge_uninit (spF + 0xd0#64) 0x330 40 (by decide)
          (by sep_frame; exact Entails.rfl) ?_
        refine reaches_merge_uninit (spF + 0xd0#64) 0x358 312 (by decide)
          (by sep_frame; exact Entails.rfl) ?_
        refine reaches_merge_uninit (spF + 0xd0#64) 0x490 0x720 (by decide)
          (by sep_frame; exact Entails.rfl) ?_
        exact Reaches.mono_pre (by dsimp only [spF, ptsToU32, ptsToU64]; sep_cancel)
          (hk rS0 w1 (t40 ++ t312) (by simp [hl40, hl312]) rfl rfl rfl rfl rfl rfl rfl rfl
            (simdV10To15Eq_upd hsimdM2))
  sym_branch hdz
  · sym_bind_regs rD0
    exact Reaches.mono_pre (by dsimp only [ptsToU64, ptsToU32, ptsToU128]; sep_cancel)
      (hjoinD rD0 cs_of_fields)
  · sym_steps to 0x40; sym_step; sym_bind_regs rCallD
    have hcsPre : CalleeSavedPreserved rPreD rCallD := cs_of_fields
    exact reaches_blr_call (rb := rCallD) (cap := rem)
      (nextPc := (shiftAtomPl pl bug35MdpClosureAtom.id b35Win0210Atom.id 0x210).atomAddr
        b35Win0210Atom.id + 0x44#64)
      (AbiCallOk.mono_ctx (sepConj_elim_right _ _) hs.fut_drop_noop_ok)
      hspF_al rfl (by dsimp [noopRetSpec]; omega)
      (by dsimp only [noopRetSpec]; sep_frame; try exact Entails.rfl)
      fun rD1 hcsD1 =>
        Reaches.mono_pre
          (by dsimp only [noopRetSpec, rCallD, ptsToU64, ptsToU32, ptsToU128]; sep_cancel)
          (hjoinD rD1 (CalleeSavedPreserved.trans hcsPre hcsD1))

set_option maxHeartbeats 500000 in
private theorem b35_entry_load_to_05b8 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (a : MdpFrontArgs)
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortPre Keep : SepProp} {rb0 : MachineRegs} {rem pa0 sa0 : Nat}
    {dqR dqSess dqFs : Dfrac} {entries : FsPath → Option FsEntry}
    {rName : List (BitVec 8)} {rDev : BitVec 8} {chSess : DirChanges}
    {sd : ProtoSessionData} {post : BitVec 64 → SepProp}
    (hpl : Bug35DecPrekeyPlacement pl) (hctx : ctx ⊢ Bug35DecPrekeyCtx pl)
    (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (ha : B35FrontArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0)
    (hx0 : rb0.x0 = a.pollSretPtr) (hx1 : rb0.x1 = a.futPtr) (hx2 : rb0.x2 = a.cxPtr)
    (hrem : 48 + m.mallocStackNeed + m.freeStackNeed + sops.pollStack ≤ rem)
    (hrn_len : rName.length ≤ 8180)
    (hv_sess : DirValidRead entries sessionsDirBytes chSess (addressTextBytes rName rDev))
    (hbs_deser : ∀ bs, dirGetOpt entries sessionsDirBytes chSess (addressTextBytes rName rDev) =
      some bs → bs ≠ [] → sops.sessDeserBounded bs)
    (hload : evalLoadSession sops.sessDec entries chSess rName rDev = some (some ([], some sd)))
    (hpa0 : 200000 + sops.sessPollPhys ≤ pa0) (hsa0 : 32 + sops.sessPollSlots ≤ sa0)
    (hk : 3312 ≤ rb0.sp.toNat → ∀ (paL saL : Nat) (rS : MachineRegs)
      (wHead w1 : BitVec 64) (tail352 : List (BitVec 8)),
      pa0 - (200000 + sops.sessPollPhys) ≤ paL → sa0 - (32 + sops.sessPollSlots) ≤ saL →
      tail352.length = 352 →
      rS.sp = rb0.sp - 0xcf0#64 → rS.x19 = a.futPtr → rS.x20 = a.pollSretPtr →
      rS.x21 = a.futPtr + 0xe0#64 → rS.x23 = w1 → rS.x24 = a.futPtr + 0x2c8#64 →
      rS.x25 = wHead → rS.x29 = rb0.sp - 0x60#64 → SimdV10To15Eq rb0 rS →
      let spF := rb0.sp - 0xcf0#64
      Reaches onExit (pl.atomAddr bug35MdpClosureAtom.id + 0x05b8#64)
        (ctx ∗ regsOwn rS ∗ StackBelow spF rem ∗ ptsToUninit a.pollSretPtr 48 ∗
          ptsToUninit a.futPtr 0x70 ∗ MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
          ptsToUninit (a.futPtr + 0xe0#64) 16 ∗ ptsTo (a.futPtr + 0xf0#64) .full tail352 ∗
          ((ptsToU64 (a.futPtr + 0xe0#64) .full wHead ∗
            ptsTo (a.futPtr + 0xe8#64) .full (leBytes64 w1 ++ tail352)) -∗
            SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] (some sd)) ∗
          ptsToUninit (a.futPtr + 0x250#64) 0x70 ∗ ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗
          ptsToUninit (a.futPtr + 0x2c1#64) 0x4cf ∗
          ptsToUninit spF 0xc8 ∗ ptsToU64 (spF + 0xc8#64) .full a.cxPtr ∗
          ptsToUninit (spF + 0xd0#64) 0xbb0 ∗ MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗
          CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
          DirOwn m.Block a.sessionStorePtr (pl.atomAddr cst8Atom.id) 8 dqSess chSess ∗
          openatCap ∗ fsEntries dqFs entries ∗ m.Heap paL saL ∗ Keep) post) :
    Reaches onExit (pl.atomAddr bug35MdpClosureAtom.id)
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (rem + 3312) ∗ ptsToUninit a.pollSretPtr 48 ∗
        MdpArgsBlock pl a.futPtr a ∗ ptsToUninit (a.futPtr + 0x70#64) 0x250 ∗
        ptsToU8 (a.futPtr + 0x2c0#64) .full 0#8 ∗ ptsToUninit (a.futPtr + 0x2c1#64) 0x4cf ∗
        CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
        DirOwn m.Block a.sessionStorePtr (pl.atomAddr cst8Atom.id) 8 dqSess chSess ∗
        openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa0 sa0 ∗ Keep) post := by
  apply Reaches.assert_pure (φ := 3312 ≤ rb0.sp.toNat) (by dsimp only [StackBelow]; sep_frame)
  intro hf_le
  set spF := rb0.sp - 0xcf0#64
  have hfut_lt : a.futPtr.toNat + 0x790 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
  have hsp_lt : spF.toNat + 0xc80 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have h3f0_al : (spF + 0x3f0#64).toNat % 8 = 0 := by dsimp only [spF]; bv_omega
  have h3f0_368 : (spF + 0x3f0#64).toNat + 368 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hmc24 : mallocPhysCost 24 ≤ 132608 ∧ mallocSlotsCost 24 ≤ 32 := by decide
  have hpa24 : mallocPhysCost 24 ≤ pa0 := by omega
  have hsa24 : mallocSlotsCost 24 ≤ sa0 := by omega
  have h70_sp : ptsToUninit (a.futPtr + 0x70#64) 0x250 =
      (ptsToUninit (a.futPtr + 0x70#64) 32 ∗ ptsToUninit (a.futPtr + 0x90#64) 32 ∗
        ptsToUninit (a.futPtr + 0xb0#64) 32 ∗ ptsToUninit (a.futPtr + 0xd0#64) 16 ∗
        ptsToUninit (a.futPtr + 0xe0#64) 0x170 ∗ ptsToUninit (a.futPtr + 0x250#64) 0x70) := by
    rw [split_uninit (a.futPtr + 0x70#64) 32 0x230 0x250,
        show (a.futPtr + 0x70#64) + 32#64 = a.futPtr + 0x90#64 by bv_omega,
        split_uninit (a.futPtr + 0x90#64) 32 0x210 0x230,
        show (a.futPtr + 0x90#64) + 32#64 = a.futPtr + 0xb0#64 by bv_omega,
        split_uninit (a.futPtr + 0xb0#64) 32 0x1f0 0x210,
        show (a.futPtr + 0xb0#64) + 32#64 = a.futPtr + 0xd0#64 by bv_omega,
        split_uninit (a.futPtr + 0xd0#64) 16 0x1e0 0x1f0,
        show (a.futPtr + 0xd0#64) + 16#64 = a.futPtr + 0xe0#64 by bv_omega,
        split_uninit (a.futPtr + 0xe0#64) 0x170 0x70 0x1e0,
        show (a.futPtr + 0xe0#64) + 0x170#64 = a.futPtr + 0x250#64 by bv_omega]
  have h2c1_sp : ptsToUninit (a.futPtr + 0x2c1#64) 0x4cf =
      (ptsToUninit (a.futPtr + 0x2c1#64) 7 ∗ ptsToUninit (a.futPtr + 0x2c8#64) 8 ∗
        ptsToUninit (a.futPtr + 0x2d0#64) 8 ∗ ptsToUninit (a.futPtr + 0x2d8#64) 0x4b8) := by
    rw [split_uninit (a.futPtr + 0x2c1#64) 7 0x4c8 0x4cf,
        show (a.futPtr + 0x2c1#64) + 7#64 = a.futPtr + 0x2c8#64 by bv_omega,
        split_uninit (a.futPtr + 0x2c8#64) 8 0x4c0 0x4c8,
        show (a.futPtr + 0x2c8#64) + 8#64 = a.futPtr + 0x2d0#64 by bv_omega,
        split_uninit (a.futPtr + 0x2d0#64) 8 0x4b8 0x4c0,
        show (a.futPtr + 0x2d0#64) + 8#64 = a.futPtr + 0x2d8#64 by bv_omega]
  sep_rw [Entails.of_eq h70_sp]; sep_rw [Entails.of_eq h2c1_sp]
  dsimp only [MdpArgsBlock, CliAddressOwn]; sym_open_inv as ⟨pad7R, hrem32, hl7R⟩
  have hrepack_addr :
      (RustVecU8Own m.Block a.remoteAddrPtr dqR rName ∗
        ptsToU8 (a.remoteAddrPtr + 24#64) dqR rDev ∗
        ptsTo (a.remoteAddrPtr + 25#64) dqR pad7R) ⊢
      CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev := by
    unfold CliAddressOwn; refine Entails.trans ?_ (sepExists_intro _ pad7R)
    rw [pure_eq_emp ⟨hrem32, hl7R⟩, emp_sepConj]; exact Entails.rfl
  refine reaches_pers_extract (b35_vt_load_session hctx) (hk := ?_)
  refine reaches_with_fut_vt hs.vt_load_session (hk := ?_); dsimp only
  rw [← BitVec.add_zero (pl.atomAddr bug35MdpClosureAtom.id)]
  refine reaches_with_b35Sub b35Win0000Atom 0 0 hpl hctx b35Win0000Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun [_] hcode0 _ => ?_
  have _ := hcode0
  rw [regs_eq_of_fields rb0 ({ rb0 with x0 := a.pollSretPtr, x1 := a.futPtr, x2 := a.cxPtr })
    (h0 := hx0) (h1 := hx1) (h2 := hx2)]
  (conv => arg 3; simp only [show rem + 3312 = 3312 + rem by omega])
  sym_stack_alloc 3312; sym_steps to 0x28
  rw [show (rb0.sp - 112#64) - 3200#64 = spF by dsimp only [spF]; bv_omega]
  refine reaches_forget_u64 spF 0#64 (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 8 3192 (by decide) (by sep_frame; exact Entails.rfl) ?_
  have hfold_saved :
      (ptsTo (rb0.sp - 112#64) .full
          (leBytes64 (rb0.simd.v9.truncate 64) ++ leBytes64 (rb0.simd.v8.truncate 64)) ∗
        ptsTo ((rb0.sp - 112#64) + 16#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        ptsTo ((rb0.sp - 112#64) + 32#64) .full (leBytes64 rb0.x28 ++ leBytes64 rb0.x27) ∗
        ptsTo ((rb0.sp - 112#64) + 48#64) .full (leBytes64 rb0.x26 ++ leBytes64 rb0.x25) ∗
        ptsTo ((rb0.sp - 112#64) + 64#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗
        ptsTo ((rb0.sp - 112#64) + 80#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
        ptsTo ((rb0.sp - 112#64) + 96#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19)) ⊢
      MdpSavedRegs (rb0.sp - 0x70#64) rb0 := by
    rw [show rb0.sp - 112#64 = rb0.sp - 0x70#64 from rfl]; dsimp only [MdpSavedRegs]; sep_perm
  refine reaches_apply_sub hfold_saved (by sep_frame; exact Entails.rfl) ?_
  have hsp_ls : ptsToUninit spF 0xc80 =
      (ptsToUninit spF 0xc8 ∗ ptsToUninit (spF + 0xc8#64) 8 ∗ ptsToUninit (spF + 0xd0#64) 0x18 ∗
        ptsToUninit (spF + 0xe8#64) 0x138 ∗ ptsToUninit (spF + 0x220#64) 32 ∗
        ptsToUninit (spF + 0x240#64) 4 ∗ ptsToUninit (spF + 0x244#64) 0x1ac ∗
        ptsToUninit (spF + 0x3f0#64) 368 ∗ ptsToUninit (spF + 0x560#64) 0x720) := by
    rw [split_uninit spF 0xc8 0xbb8 0xc80,
        split_uninit (spF + 0xc8#64) 8 0xbb0 0xbb8,
        show (spF + 0xc8#64) + 8#64 = spF + 0xd0#64 by bv_omega,
        split_uninit (spF + 0xd0#64) 0x18 0xb98 0xbb0,
        show (spF + 0xd0#64) + 0x18#64 = spF + 0xe8#64 by bv_omega,
        split_uninit (spF + 0xe8#64) 0x138 0xa60 0xb98,
        show (spF + 0xe8#64) + 0x138#64 = spF + 0x220#64 by bv_omega,
        split_uninit (spF + 0x220#64) 32 0xa40 0xa60,
        show (spF + 0x220#64) + 32#64 = spF + 0x240#64 by bv_omega,
        split_uninit (spF + 0x240#64) 4 0xa3c 0xa40,
        show (spF + 0x240#64) + 4#64 = spF + 0x244#64 by bv_omega,
        split_uninit (spF + 0x244#64) 0x1ac 0x890 0xa3c,
        show (spF + 0x244#64) + 0x1ac#64 = spF + 0x3f0#64 by bv_omega,
        split_uninit (spF + 0x3f0#64) 368 0x720 0x890,
        show (spF + 0x3f0#64) + 0x170#64 = spF + 0x560#64 by bv_omega]
  sep_rw [Entails.of_eq hsp_ls]
  have hq00 := (ptsTo_quad64_split a.futPtr a.ctPtr a.remoteAddrPtr a.localAddrPtr
    a.sessionStorePtr).symm
  have hp60 := (ptsTo_pair64_split (a.futPtr + 0x60#64)
    (pl.atomAddr kyberPreKeyStoreVtAtom.id) a.csprngPtr).symm
  have hq20 := (ptsTo_quad64_split (a.futPtr + 0x20#64)
    (pl.atomAddr sessionStoreVtAtom.id) a.identityStorePtr
    (pl.atomAddr identityStoreVtAtom.id) a.preKeyStorePtr).symm
  have hq40 := (ptsTo_quad64_split (a.futPtr + 0x40#64)
    (pl.atomAddr preKeyStoreVtAtom.id) a.signedPreKeyStorePtr
    (pl.atomAddr signedPreKeyStoreVtAtom.id) a.kyberPreKeyStorePtr).symm
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hq00 hp60 hq20 hq40
  sep_rw [Entails.of_eq hq00]; sep_rw [Entails.of_eq hp60]
  sym_steps to 0xf8
  sep_rw [Entails.of_eq hq00.symm]; sep_rw [Entails.of_eq hq20]; sep_rw [Entails.of_eq hq40]
  sym_steps to 0x11c; simp only [truncate64_append64]
  sym_steps to 0x120; sym_step; sym_bind_regs rCallL
  sep_rw [Entails.of_eq hq20.symm]; sep_rw [Entails.of_eq hq40.symm]
  sep_rw [Entails.of_eq hp60.symm]
  have hsimdCL : SimdV10To15Eq rb0 rCallL := simdV10To15Eq_upd (simdV10To15Eq_refl rb0)
  simp only [word128_quad64_16_r, leBytes128_append64]
  have hfold_args70 :
      (ptsTo (a.futPtr + 0x70#64) .full
          (leBytes64 a.ctPtr ++ leBytes64 a.remoteAddrPtr ++
            (leBytes64 a.localAddrPtr ++ leBytes64 a.sessionStorePtr)) ∗
        ptsTo (a.futPtr + 0x90#64) .full
          (leBytes64 (pl.atomAddr sessionStoreVtAtom.id) ++ leBytes64 a.identityStorePtr ++
            (leBytes64 (pl.atomAddr identityStoreVtAtom.id) ++ leBytes64 a.preKeyStorePtr)) ∗
        ptsTo (a.futPtr + 0xb0#64) .full
          (leBytes64 (pl.atomAddr preKeyStoreVtAtom.id) ++ leBytes64 a.signedPreKeyStorePtr ++
            (leBytes64 (pl.atomAddr signedPreKeyStoreVtAtom.id) ++
              leBytes64 a.kyberPreKeyStorePtr)) ∗
        ptsTo (a.futPtr + 0xd0#64) .full
          (leBytes64 (pl.atomAddr kyberPreKeyStoreVtAtom.id) ++ leBytes64 a.csprngPtr)) ⊢
      MdpArgsBlock pl (a.futPtr + 0x70#64) a := by
    rw [ptsTo_quad64_split (a.futPtr + 0x70#64), ptsTo_quad64_split (a.futPtr + 0x90#64),
        ptsTo_quad64_split (a.futPtr + 0xb0#64), ptsTo_pair64_split (a.futPtr + 0xd0#64)]
    dsimp only [MdpArgsBlock]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
  refine reaches_apply_sub hfold_args70 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_argsBlock a.futPtr a (by dsimp only [MdpArgsBlock]; sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u8 (a.futPtr + 0x2c0#64) 0#8 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_blr_call (rb := rCallL) (cap := rem)
    (nextPc := (shiftAtomPl pl bug35MdpClosureAtom.id b35Win0000Atom.id 0).atomAddr
      b35Win0000Atom.id + 0x124#64)
    (hs.load_session_ok a.sessionStorePtr a.remoteAddrPtr pa0 sa0)
    (by dsimp only [rCallL]; exact hspF_al) rfl
    (by dsimp [loadSessionSpec, boxed24AddrTraitSpec]; omega)
    (by dsimp only [loadSessionSpec, boxed24AddrTraitSpec]
        rw [pure_eq_emp ⟨rfl, rfl, hpa24, hsa24⟩, emp_sepConj]; sep_frame; exact Entails.rfl)
    fun rL1 hcsL1 => ?_
  dsimp only [loadSessionSpec, boxed24AddrTraitSpec]
  sym_open_inv as ⟨hvt_l1⟩
  have hsimdL1 : SimdV10To15Eq rb0 rL1 := simdV10To15Eq_step hsimdCL hcsL1
  have hx29_init : (rb0.sp - 112#64) + 16#64 = rb0.sp - 0x60#64 := by bv_omega
  rw [regs_eq_of_fields rL1 ({ rL1 with
      sp := spF, x1 := pl.atomAddr loadSessionFutVtAtom.id,
      x19 := a.futPtr, x20 := a.pollSretPtr, x24 := a.futPtr + 0x2c8#64, x25 := a.cxPtr,
      x27 := spF + 0x220#64, x28 := spF + 0x380#64, x29 := rb0.sp - 0x60#64 })
    (hsp := hcsL1.sp_eq) (h1 := hvt_l1) (h19 := hcsL1.x19_eq) (h20 := hcsL1.x20_eq)
    (h24 := hcsL1.x24_eq) (h25 := hcsL1.x25_eq) (h27 := hcsL1.x27_eq)
    (h28 := hcsL1.x28_eq) (h29 := hcsL1.x29_eq.trans hx29_init)]
  sym_steps to 0x13c; sym_step; sym_bind_regs rPollL
  have hpaPL : sops.sessPollPhys ≤ pa0 - mallocPhysCost 24 := by omega
  have hsaPL : sops.sessPollSlots ≤ sa0 - mallocSlotsCost 24 := by omega
  have href_in :
      (RustVecU8Own m.Block a.remoteAddrPtr dqR rName ∗
        ptsToU8 (a.remoteAddrPtr + 24#64) dqR rDev) ⊢
      CliAddressRef m.Block a.remoteAddrPtr dqR rName rDev := by
    unfold CliAddressRef; rw [pure_eq_emp hrem32, emp_sepConj]; exact Entails.rfl
  refine reaches_apply_sub href_in (by sep_frame; exact Entails.rfl) ?_
  refine reaches_blr_call (rb := rPollL) (cap := rem)
    (nextPc := (shiftAtomPl pl bug35MdpClosureAtom.id b35Win0000Atom.id 0).atomAddr
      b35Win0000Atom.id + 0x140#64)
    (hs.poll_load_session_ok (spF + 0x3f0#64) rL1.x0 a.sessionStorePtr a.remoteAddrPtr
      dqSess dqR dqFs entries chSess rName rDev (pa0 - mallocPhysCost 24)
      (sa0 - mallocSlotsCost 24))
    hspF_al rfl (by dsimp [loadSessionPollSpec]; omega)
    (by dsimp only [loadSessionPollSpec]
        rw [pure_eq_emp ⟨rfl, rfl, h3f0_al, h3f0_368, hrn_len, hv_sess, hbs_deser, hpaPL, hsaPL⟩,
          emp_sepConj]
        sep_frame; exact Entails.rfl)
    fun rL2 hcsL2 => ?_
  dsimp only [loadSessionPollSpec, CliAddressRef]
  sym_open_inv as ⟨paL, saL, hpaL, hsaL, _⟩
  have hsimdL2 : SimdV10To15Eq rb0 rL2 := simdV10To15Eq_step hsimdL1 hcsL2
  refine reaches_apply_sub hrepack_addr (by sep_frame; try exact Entails.rfl) ?_
  rw [regs_eq_of_fields rL2 ({ rL2 with
      sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr,
      x21 := spF + 0x3f0#64, x24 := a.futPtr + 0x2c8#64, x27 := spF + 0x220#64,
      x28 := spF + 0x380#64, x29 := rb0.sp - 0x60#64 })
    (hsp := hcsL2.sp_eq) (h19 := hcsL2.x19_eq) (h20 := hcsL2.x20_eq) (h21 := hcsL2.x21_eq)
    (h24 := hcsL2.x24_eq) (h27 := hcsL2.x27_eq) (h28 := hcsL2.x28_eq) (h29 := hcsL2.x29_eq)]
  rw [hload]; dsimp only [LoadSessionPollResultOwn]
  have hrec_bnd : (a.futPtr + 0xe0#64).toNat + 368 ≤ 2 ^ 64 := by bv_omega
  refine reaches_apply_sub
    (relocHead_sessionRecordRawOwn m.Block [] (some sd) (spF + 0x3f0#64)
      (a.futPtr + 0xe0#64) hrec_bnd)
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨wHead, bs360, hwHead, hbs360⟩
  have h360_sp := split_360_8_40_312 ((spF + 0x3f0#64) + 8#64) hbs360
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h360_sp
  sep_rw [Entails.of_eq h360_sp]
  sym_steps; sym_branch hbr3; swap
  · exact False.elim (neg3_add3_ne_zero hwHead.2.2 (by simpa using hbr3))
  · sym_bind_regs rP0; exit_b35_to ctx 0x0210#64
    refine Reaches.mono_pre
      (by dsimp only [rPollL, spF, MdpArgsBlock, ptsToU64]; sep_cancel)
      (b35_load_copy_to_05b8 (rb := rP0) (rem := rem) (paL := paL) (saL := saL)
        (lsFut := rL1.x0) (wHead := wHead) (bs360 := bs360) (sd := sd)
        (Keep := ptsToUninit a.pollSretPtr 48 ∗ ptsToUninit a.futPtr 0x70 ∗
          MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗ ptsToUninit (a.futPtr + 0x250#64) 0x70 ∗
          ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗ ptsToUninit (a.futPtr + 0x2c1#64) 7 ∗
          ptsToUninit (a.futPtr + 0x2d8#64) 0x4b8 ∗ MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗
          CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
          DirOwn m.Block a.sessionStorePtr (pl.atomAddr cst8Atom.id) 8 dqSess chSess ∗
          openatCap ∗ fsEntries dqFs entries ∗ Keep)
        m a hpl hctx hrt_ctx hm hs ha hsp0 hf_le (by omega) hwHead hbs360
        rfl rfl rfl rfl rfl rfl rfl rfl rfl (simdV10To15Eq_upd hsimdL2)
        fun rS w1 tail352 htl352 hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8 hsimdS => ?_)
    refine reaches_merge_uninit (a.futPtr + 0x2c1#64) 7 16 (by decide)
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (a.futPtr + 0x2c1#64) 0x17 0x4b8 (by decide)
      (by sep_frame; exact Entails.rfl) ?_
    exact Reaches.mono_pre (by dsimp only [spF]; sep_cancel)
      (hk hf_le paL saL rS wHead w1 tail352 (by omega) (by omega) htl352
        hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8 hsimdS)

/-! ## 4. Stage A Part 2: `+0x05b8` → `promote_matching_session` + `remote_identity_key` → `+0x0b20` -/

private theorem split_b35_fut_2c1 (futPtr : BitVec 64) (hfut : futPtr.toNat + 0x790 ≤ 2 ^ 64) :
    ptsToUninit (futPtr + 0x2c1#64) 0x4cf =
      (ptsToUninit (futPtr + 0x2c1#64) 7 ∗
        ptsToUninit (futPtr + 0x2c8#64) 16 ∗ ptsToUninit (futPtr + 0x2d8#64) 8 ∗
        ptsToUninit (futPtr + 0x2e0#64) 8 ∗ ptsToUninit (futPtr + 0x2e8#64) 32 ∗
        ptsToUninit (futPtr + 0x308#64) 32 ∗ ptsToUninit (futPtr + 0x328#64) 8 ∗
        ptsToUninit (futPtr + 0x330#64) 8 ∗ ptsToUninit (futPtr + 0x338#64) 0x60 ∗
        ptsToUninit (futPtr + 0x398#64) 8 ∗ ptsToUninit (futPtr + 0x3a0#64) 16 ∗
        ptsToUninit (futPtr + 0x3b0#64) 8 ∗ ptsToUninit (futPtr + 0x3b8#64) 8 ∗
        ptsToUninit (futPtr + 0x3c0#64) 8 ∗ ptsToUninit (futPtr + 0x3c8#64) 8 ∗
        ptsToUninit (futPtr + 0x3d0#64) 8 ∗ ptsToUninit (futPtr + 0x3d8#64) 8 ∗
        ptsToUninit (futPtr + 0x3e0#64) 16 ∗ ptsToUninit (futPtr + 0x3f0#64) 8 ∗
        ptsToUninit (futPtr + 0x3f8#64) 8 ∗ ptsToUninit (futPtr + 0x400#64) 8 ∗
        ptsToUninit (futPtr + 0x408#64) 8 ∗ ptsToUninit (futPtr + 0x410#64) 8 ∗
        ptsToUninit (futPtr + 0x418#64) 8 ∗ ptsToUninit (futPtr + 0x420#64) 8 ∗
        ptsToUninit (futPtr + 0x428#64) 8 ∗ ptsToUninit (futPtr + 0x430#64) 8 ∗
        ptsToUninit (futPtr + 0x438#64) 8 ∗ ptsToUninit (futPtr + 0x440#64) 8 ∗
        ptsToUninit (futPtr + 0x448#64) 8 ∗ ptsToUninit (futPtr + 0x450#64) 8 ∗
        ptsToUninit (futPtr + 0x458#64) 8 ∗ ptsToUninit (futPtr + 0x460#64) 0x41 ∗
        ptsToUninit (futPtr + 0x4a1#64) 1 ∗ ptsToUninit (futPtr + 0x4a2#64) 1 ∗
        ptsToUninit (futPtr + 0x4a3#64) 0x2e5 ∗ ptsToUninit (futPtr + 0x788#64) 1 ∗
        ptsToUninit (futPtr + 0x789#64) 7) := by
  have _ := hfut
  rw [split_uninit (futPtr + 0x2c1#64) 7 0x4c8 0x4cf,
      show (futPtr + 0x2c1#64) + 7#64 = futPtr + 0x2c8#64 by bv_omega,
      split_uninit (futPtr + 0x2c8#64) 16 0x4b8 0x4c8,
      show (futPtr + 0x2c8#64) + 16#64 = futPtr + 0x2d8#64 by bv_omega,
      split_uninit (futPtr + 0x2d8#64) 8 0x4b0 0x4b8,
      show (futPtr + 0x2d8#64) + 8#64 = futPtr + 0x2e0#64 by bv_omega,
      split_uninit (futPtr + 0x2e0#64) 8 0x4a8 0x4b0,
      show (futPtr + 0x2e0#64) + 8#64 = futPtr + 0x2e8#64 by bv_omega,
      split_uninit (futPtr + 0x2e8#64) 32 0x488 0x4a8,
      show (futPtr + 0x2e8#64) + 32#64 = futPtr + 0x308#64 by bv_omega,
      split_uninit (futPtr + 0x308#64) 32 0x468 0x488,
      show (futPtr + 0x308#64) + 32#64 = futPtr + 0x328#64 by bv_omega,
      split_uninit (futPtr + 0x328#64) 8 0x460 0x468,
      show (futPtr + 0x328#64) + 8#64 = futPtr + 0x330#64 by bv_omega,
      split_uninit (futPtr + 0x330#64) 8 0x458 0x460,
      show (futPtr + 0x330#64) + 8#64 = futPtr + 0x338#64 by bv_omega,
      split_uninit (futPtr + 0x338#64) 0x60 0x3f8 0x458,
      show (futPtr + 0x338#64) + 0x60#64 = futPtr + 0x398#64 by bv_omega,
      split_uninit (futPtr + 0x398#64) 8 0x3f0 0x3f8,
      show (futPtr + 0x398#64) + 8#64 = futPtr + 0x3a0#64 by bv_omega,
      split_uninit (futPtr + 0x3a0#64) 16 0x3e0 0x3f0,
      show (futPtr + 0x3a0#64) + 16#64 = futPtr + 0x3b0#64 by bv_omega,
      split_uninit (futPtr + 0x3b0#64) 8 0x3d8 0x3e0,
      show (futPtr + 0x3b0#64) + 8#64 = futPtr + 0x3b8#64 by bv_omega,
      split_uninit (futPtr + 0x3b8#64) 8 0x3d0 0x3d8,
      show (futPtr + 0x3b8#64) + 8#64 = futPtr + 0x3c0#64 by bv_omega,
      split_uninit (futPtr + 0x3c0#64) 8 0x3c8 0x3d0,
      show (futPtr + 0x3c0#64) + 8#64 = futPtr + 0x3c8#64 by bv_omega,
      split_uninit (futPtr + 0x3c8#64) 8 0x3c0 0x3c8,
      show (futPtr + 0x3c8#64) + 8#64 = futPtr + 0x3d0#64 by bv_omega,
      split_uninit (futPtr + 0x3d0#64) 8 0x3b8 0x3c0,
      show (futPtr + 0x3d0#64) + 8#64 = futPtr + 0x3d8#64 by bv_omega,
      split_uninit (futPtr + 0x3d8#64) 8 0x3b0 0x3b8,
      show (futPtr + 0x3d8#64) + 8#64 = futPtr + 0x3e0#64 by bv_omega,
      split_uninit (futPtr + 0x3e0#64) 16 0x3a0 0x3b0,
      show (futPtr + 0x3e0#64) + 16#64 = futPtr + 0x3f0#64 by bv_omega,
      split_uninit (futPtr + 0x3f0#64) 8 0x398 0x3a0,
      show (futPtr + 0x3f0#64) + 8#64 = futPtr + 0x3f8#64 by bv_omega,
      split_uninit (futPtr + 0x3f8#64) 8 0x390 0x398,
      show (futPtr + 0x3f8#64) + 8#64 = futPtr + 0x400#64 by bv_omega,
      split_uninit (futPtr + 0x400#64) 8 0x388 0x390,
      show (futPtr + 0x400#64) + 8#64 = futPtr + 0x408#64 by bv_omega,
      split_uninit (futPtr + 0x408#64) 8 0x380 0x388,
      show (futPtr + 0x408#64) + 8#64 = futPtr + 0x410#64 by bv_omega,
      split_uninit (futPtr + 0x410#64) 8 0x378 0x380,
      show (futPtr + 0x410#64) + 8#64 = futPtr + 0x418#64 by bv_omega,
      split_uninit (futPtr + 0x418#64) 8 0x370 0x378,
      show (futPtr + 0x418#64) + 8#64 = futPtr + 0x420#64 by bv_omega,
      split_uninit (futPtr + 0x420#64) 8 0x368 0x370,
      show (futPtr + 0x420#64) + 8#64 = futPtr + 0x428#64 by bv_omega,
      split_uninit (futPtr + 0x428#64) 8 0x360 0x368,
      show (futPtr + 0x428#64) + 8#64 = futPtr + 0x430#64 by bv_omega,
      split_uninit (futPtr + 0x430#64) 8 0x358 0x360,
      show (futPtr + 0x430#64) + 8#64 = futPtr + 0x438#64 by bv_omega,
      split_uninit (futPtr + 0x438#64) 8 0x350 0x358,
      show (futPtr + 0x438#64) + 8#64 = futPtr + 0x440#64 by bv_omega,
      split_uninit (futPtr + 0x440#64) 8 0x348 0x350,
      show (futPtr + 0x440#64) + 8#64 = futPtr + 0x448#64 by bv_omega,
      split_uninit (futPtr + 0x448#64) 8 0x340 0x348,
      show (futPtr + 0x448#64) + 8#64 = futPtr + 0x450#64 by bv_omega,
      split_uninit (futPtr + 0x450#64) 8 0x338 0x340,
      show (futPtr + 0x450#64) + 8#64 = futPtr + 0x458#64 by bv_omega,
      split_uninit (futPtr + 0x458#64) 8 0x330 0x338,
      show (futPtr + 0x458#64) + 8#64 = futPtr + 0x460#64 by bv_omega,
      split_uninit (futPtr + 0x460#64) 0x41 0x2ef 0x330,
      show (futPtr + 0x460#64) + 0x41#64 = futPtr + 0x4a1#64 by bv_omega,
      split_uninit (futPtr + 0x4a1#64) 1 0x2ee 0x2ef,
      show (futPtr + 0x4a1#64) + 1#64 = futPtr + 0x4a2#64 by bv_omega,
      split_uninit (futPtr + 0x4a2#64) 1 0x2ed 0x2ee,
      show (futPtr + 0x4a2#64) + 1#64 = futPtr + 0x4a3#64 by bv_omega,
      split_uninit (futPtr + 0x4a3#64) 0x2e5 8 0x2ed,
      show (futPtr + 0x4a3#64) + 0x2e5#64 = futPtr + 0x788#64 by bv_omega,
      split_uninit (futPtr + 0x788#64) 1 7 8,
      show (futPtr + 0x788#64) + 1#64 = futPtr + 0x789#64 by bv_omega]

private theorem reaches_forget_b35_ppi_slots {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (futPtr : BitVec 64)
    {w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 w16 w17 w18 w19 w20 w21 : BitVec 64}
    {q0 q1 : BitVec 128} {post : BitVec 64 → SepProp}
    (hperm : P ⊢
      (ptsToUninit (futPtr + 0x2c1#64) 7 ∗
        ptsToU64 (futPtr + 0x2c8#64) .full w0 ∗ ptsToU64 (futPtr + 0x2d0#64) .full w1 ∗
        ptsToU64 (futPtr + 0x2d8#64) .full w2 ∗ ptsToU64 (futPtr + 0x2e0#64) .full w3 ∗
        ptsToU64 (futPtr + 0x2e8#64) .full w4 ∗ ptsToU64 (futPtr + 0x2f0#64) .full w5 ∗
        ptsToU64 (futPtr + 0x2f8#64) .full w6 ∗ ptsToU64 (futPtr + 0x300#64) .full w7 ∗
        ptsToU64 (futPtr + 0x308#64) .full w8 ∗ ptsToU64 (futPtr + 0x310#64) .full w9 ∗
        ptsToU64 (futPtr + 0x318#64) .full w10 ∗ ptsToU64 (futPtr + 0x320#64) .full w11 ∗
        ptsToU64 (futPtr + 0x328#64) .full w12 ∗ ptsToU64 (futPtr + 0x330#64) .full w13 ∗
        ptsToUninit (futPtr + 0x338#64) 0x60 ∗
        ptsToU64 (futPtr + 0x398#64) .full w14 ∗ ptsTo (futPtr + 0x3a0#64) .full (leBytes128 q0) ∗
        ptsToU64 (futPtr + 0x3b0#64) .full w15 ∗ ptsToU64 (futPtr + 0x3b8#64) .full w16 ∗
        ptsToU64 (futPtr + 0x3c0#64) .full w17 ∗ ptsToU64 (futPtr + 0x3c8#64) .full w18 ∗
        ptsToU64 (futPtr + 0x3d0#64) .full w19 ∗ ptsToU64 (futPtr + 0x3d8#64) .full w14 ∗
        ptsTo (futPtr + 0x3e0#64) .full (leBytes128 q1) ∗
        ptsToU64 (futPtr + 0x3f0#64) .full w15 ∗ ptsToU64 (futPtr + 0x3f8#64) .full w16 ∗
        ptsToU64 (futPtr + 0x400#64) .full w17 ∗ ptsToU64 (futPtr + 0x408#64) .full w18 ∗
        ptsToU64 (futPtr + 0x410#64) .full w19 ∗
        ptsToU64 (futPtr + 0x418#64) .full w20 ∗ ptsToU64 (futPtr + 0x420#64) .full w12 ∗
        ptsToU64 (futPtr + 0x428#64) .full w2 ∗ ptsToU64 (futPtr + 0x430#64) .full w21 ∗
        ptsToUninit (futPtr + 0x438#64) 8 ∗
        ptsToU64 (futPtr + 0x440#64) .full w20 ∗ ptsToU64 (futPtr + 0x448#64) .full w12 ∗
        ptsToU64 (futPtr + 0x450#64) .full w2 ∗ ptsToU64 (futPtr + 0x458#64) .full w21 ∗
        ptsToUninit (futPtr + 0x460#64) 0x41 ∗
        ptsToU8 (futPtr + 0x4a1#64) .full 0#8 ∗ ptsToU8 (futPtr + 0x4a2#64) .full 1#8 ∗
        ptsToUninit (futPtr + 0x4a3#64) 0x2e5 ∗ ptsToU8 (futPtr + 0x788#64) .full 1#8 ∗
        ptsToUninit (futPtr + 0x789#64) 7) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit (futPtr + 0x2c1#64) 0x4cf ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_
  refine reaches_forget_u64 (futPtr + 0x2c8#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (futPtr + 0x2d0#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (futPtr + 0x2d8#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (futPtr + 0x2e0#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (futPtr + 0x2e8#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (futPtr + 0x2f0#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (futPtr + 0x2f8#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (futPtr + 0x300#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (futPtr + 0x308#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (futPtr + 0x310#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (futPtr + 0x318#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (futPtr + 0x320#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (futPtr + 0x328#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (futPtr + 0x330#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (futPtr + 0x398#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (futPtr + 0x3a0#64) 16 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (futPtr + 0x3b0#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (futPtr + 0x3b8#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (futPtr + 0x3c0#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (futPtr + 0x3c8#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (futPtr + 0x3d0#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (futPtr + 0x3d8#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (futPtr + 0x3e0#64) 16 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (futPtr + 0x3f0#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (futPtr + 0x3f8#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (futPtr + 0x400#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (futPtr + 0x408#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (futPtr + 0x410#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (futPtr + 0x418#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (futPtr + 0x420#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (futPtr + 0x428#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (futPtr + 0x430#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (futPtr + 0x440#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (futPtr + 0x448#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (futPtr + 0x450#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (futPtr + 0x458#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u8 (futPtr + 0x4a1#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u8 (futPtr + 0x4a2#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u8 (futPtr + 0x788#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (futPtr + 0x2c1#64) 7 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (futPtr + 0x2c1#64) 0xf 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (futPtr + 0x2c1#64) 0x17 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (futPtr + 0x2c1#64) 0x1f 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (futPtr + 0x2c1#64) 0x27 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (futPtr + 0x2c1#64) 0x2f 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (futPtr + 0x2c1#64) 0x37 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (futPtr + 0x2c1#64) 0x3f 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (futPtr + 0x2c1#64) 0x47 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (futPtr + 0x2c1#64) 0x4f 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (futPtr + 0x2c1#64) 0x57 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (futPtr + 0x2c1#64) 0x5f 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (futPtr + 0x2c1#64) 0x67 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (futPtr + 0x2c1#64) 0x6f 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (futPtr + 0x2c1#64) 0x77 0x60 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (futPtr + 0x2c1#64) 0xd7 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (futPtr + 0x2c1#64) 0xdf 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (futPtr + 0x2c1#64) 0xef 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (futPtr + 0x2c1#64) 0xf7 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (futPtr + 0x2c1#64) 0xff 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (futPtr + 0x2c1#64) 0x107 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (futPtr + 0x2c1#64) 0x10f 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (futPtr + 0x2c1#64) 0x117 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (futPtr + 0x2c1#64) 0x11f 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (futPtr + 0x2c1#64) 0x12f 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (futPtr + 0x2c1#64) 0x137 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (futPtr + 0x2c1#64) 0x13f 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (futPtr + 0x2c1#64) 0x147 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (futPtr + 0x2c1#64) 0x14f 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (futPtr + 0x2c1#64) 0x157 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (futPtr + 0x2c1#64) 0x15f 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (futPtr + 0x2c1#64) 0x167 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (futPtr + 0x2c1#64) 0x16f 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (futPtr + 0x2c1#64) 0x177 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (futPtr + 0x2c1#64) 0x17f 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (futPtr + 0x2c1#64) 0x187 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (futPtr + 0x2c1#64) 0x18f 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (futPtr + 0x2c1#64) 0x197 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (futPtr + 0x2c1#64) 0x19f 0x41 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (futPtr + 0x2c1#64) 0x1e0 1 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (futPtr + 0x2c1#64) 0x1e1 1 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (futPtr + 0x2c1#64) 0x1e2 0x2e5 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (futPtr + 0x2c1#64) 0x4c7 1 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (futPtr + 0x2c1#64) 0x4c8 7 (by decide) (by sep_frame; exact Entails.rfl) ?_
  exact Reaches.mono_pre (by sep_perm) hk

/-- Reusable spatial bundle for the `process_prekey_impl` slots inside `a.futPtr + 0x2c1..0x790`
created by `+0x05b8..+0x069c` and cleared at `+0x0824`. -/
@[expose] def B35PpiEnvOwn (pl : LinkPlacement) (a : MdpFrontArgs) (st4a2 st788 : BitVec 8) :
    SepProp :=
  ptsToUninit (a.futPtr + 0x2c1#64) 7 ∗
  ptsToU64 (a.futPtr + 0x2c8#64) .full a.ctPtr ∗
  ptsToU64 (a.futPtr + 0x2d0#64) .full a.remoteAddrPtr ∗
  ptsToU64 (a.futPtr + 0x2d8#64) .full a.localAddrPtr ∗
  ptsToU64 (a.futPtr + 0x2e0#64) .full (a.futPtr + 0xe0#64) ∗
  ptsToU64 (a.futPtr + 0x2e8#64) .full a.identityStorePtr ∗
  ptsToU64 (a.futPtr + 0x2f0#64) .full (pl.atomAddr identityStoreVtAtom.id) ∗
  ptsToU64 (a.futPtr + 0x2f8#64) .full a.preKeyStorePtr ∗
  ptsToU64 (a.futPtr + 0x300#64) .full (pl.atomAddr preKeyStoreVtAtom.id) ∗
  ptsToU64 (a.futPtr + 0x308#64) .full a.signedPreKeyStorePtr ∗
  ptsToU64 (a.futPtr + 0x310#64) .full (pl.atomAddr signedPreKeyStoreVtAtom.id) ∗
  ptsToU64 (a.futPtr + 0x318#64) .full a.kyberPreKeyStorePtr ∗
  ptsToU64 (a.futPtr + 0x320#64) .full (pl.atomAddr kyberPreKeyStoreVtAtom.id) ∗
  ptsToU64 (a.futPtr + 0x328#64) .full a.remoteAddrPtr ∗
  ptsToU64 (a.futPtr + 0x330#64) .full (a.ctPtr + 0xc8#64) ∗
  ptsToUninit (a.futPtr + 0x338#64) 0x60 ∗
  ptsToU64 (a.futPtr + 0x398#64) .full a.signedPreKeyStorePtr ∗
  ptsTo (a.futPtr + 0x3a0#64) .full (leBytes128 (a.kyberPreKeyStorePtr ++
    pl.atomAddr signedPreKeyStoreVtAtom.id)) ∗
  ptsToU64 (a.futPtr + 0x3b0#64) .full (pl.atomAddr kyberPreKeyStoreVtAtom.id) ∗
  ptsToU64 (a.futPtr + 0x3b8#64) .full a.preKeyStorePtr ∗
  ptsToU64 (a.futPtr + 0x3c0#64) .full (pl.atomAddr preKeyStoreVtAtom.id) ∗
  ptsToU64 (a.futPtr + 0x3c8#64) .full a.identityStorePtr ∗
  ptsToU64 (a.futPtr + 0x3d0#64) .full (pl.atomAddr identityStoreVtAtom.id) ∗
  ptsToU64 (a.futPtr + 0x3d8#64) .full a.signedPreKeyStorePtr ∗
  ptsTo (a.futPtr + 0x3e0#64) .full (leBytes128 (a.kyberPreKeyStorePtr ++
    pl.atomAddr signedPreKeyStoreVtAtom.id)) ∗
  ptsToU64 (a.futPtr + 0x3f0#64) .full (pl.atomAddr kyberPreKeyStoreVtAtom.id) ∗
  ptsToU64 (a.futPtr + 0x3f8#64) .full a.preKeyStorePtr ∗
  ptsToU64 (a.futPtr + 0x400#64) .full (pl.atomAddr preKeyStoreVtAtom.id) ∗
  ptsToU64 (a.futPtr + 0x408#64) .full a.identityStorePtr ∗
  ptsToU64 (a.futPtr + 0x410#64) .full (pl.atomAddr identityStoreVtAtom.id) ∗
  ptsToU64 (a.futPtr + 0x418#64) .full a.ctPtr ∗
  ptsToU64 (a.futPtr + 0x420#64) .full a.remoteAddrPtr ∗
  ptsToU64 (a.futPtr + 0x428#64) .full a.localAddrPtr ∗
  ptsToU64 (a.futPtr + 0x430#64) .full (a.futPtr + 0xe0#64) ∗
  ptsToUninit (a.futPtr + 0x438#64) 8 ∗
  ptsToU64 (a.futPtr + 0x440#64) .full a.ctPtr ∗
  ptsToU64 (a.futPtr + 0x448#64) .full a.remoteAddrPtr ∗
  ptsToU64 (a.futPtr + 0x450#64) .full a.localAddrPtr ∗
  ptsToU64 (a.futPtr + 0x458#64) .full (a.futPtr + 0xe0#64) ∗
  ptsToUninit (a.futPtr + 0x460#64) 0x41 ∗
  ptsToU8 (a.futPtr + 0x4a1#64) .full 0#8 ∗
  ptsToU8 (a.futPtr + 0x4a2#64) .full st4a2 ∗
  ptsToUninit (a.futPtr + 0x4a3#64) 0x2e5 ∗
  ptsToU8 (a.futPtr + 0x788#64) .full st788 ∗
  ptsToUninit (a.futPtr + 0x789#64) 7

set_option maxHeartbeats 500000 in
private theorem b35_promote_to_0b20 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (a : MdpFrontArgs)
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {abortPre Frame : SepProp}
    {rb0 rb : MachineRegs} {rem pa sa : Nat}
    {wHead w1 : BitVec 64} {tail352 : List (BitVec 8)}
    {dqCt : Dfrac} {pm : PreKeySignalMessage} {innerAddrs : Option (List (BitVec 8))}
    {sd : ProtoSessionData} {remIk : IdentityKey} {post : BitVec 64 → SepProp}
    (hpl : Bug35DecPrekeyPlacement pl) (hctx : ctx ⊢ Bug35DecPrekeyCtx pl)
    (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hp : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (ha : B35FrontArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3312 ≤ rb0.sp.toNat)
    (hrem : 80 + m.mallocStackNeed + m.freeStackNeed + pops.callStack ≤ rem)
    (hpa : 1100000 + pops.callPhys ≤ pa) (hsa : 64 + pops.callSlots ≤ sa)
    (ht352 : tail352.length = 352)
    (hpm_bnd : pops.promoteMatchingBounded [] (some sd))
    (hpm : pops.promoteMatch [] (some sd) pm.messageVersion.toNat pm.baseKey.serialize =
      some (true, [], some sd))
    (hrem_ne : sd.remoteIdentityPublic.isEmpty = false)
    (hrem_dec : decodeIdentityKey sd.remoteIdentityPublic = .ok remIk)
    (hsp : rb.sp = rb0.sp - 0xcf0#64) (hx19 : rb.x19 = a.futPtr)
    (hx20 : rb.x20 = a.pollSretPtr) (hx21 : rb.x21 = a.futPtr + 0xe0#64)
    (hx23 : rb.x23 = w1) (hx24 : rb.x24 = a.futPtr + 0x2c8#64)
    (hx25 : rb.x25 = wHead) (hx29 : rb.x29 = rb0.sp - 0x60#64)
    (hsimd : SimdV10To15Eq rb0 rb)
    (hk : ∀ (paP saP : Nat) (rOut : MachineRegs),
      pa - (1100000 + pops.callPhys) ≤ paP → sa - (64 + pops.callSlots) ≤ saP →
      rOut.sp = rb0.sp - 0xcf0#64 → rOut.x19 = a.futPtr →
      rOut.x21 = (rb0.sp - 0xcf0#64) + 0x380#64 → rOut.x26 = a.futPtr + 0x4a2#64 →
      rOut.x29 = rb0.sp - 0x60#64 → SimdV10To15Eq rb0 rOut →
      let spF := rb0.sp - 0xcf0#64
      Reaches onExit (pl.atomAddr bug35MdpClosureAtom.id + 0x0b20#64)
        (ctx ∗ regsOwn rOut ∗ StackBelow spF rem ∗ ptsToUninit a.pollSretPtr 48 ∗
          ptsToUninit a.futPtr 0x70 ∗ MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
          SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] (some sd) ∗
          ptsToUninit (a.futPtr + 0x250#64) 0x70 ∗ ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗
          B35PpiEnvOwn pl a 0#8 0#8 ∗
          PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
          ptsToUninit spF 0xb8 ∗ ptsToU64 (spF + 0xb8#64) .full (a.futPtr + 0x338#64) ∗
          ptsToU64 (spF + 0xc0#64) .full (a.futPtr + 0x788#64) ∗
          ptsToU64 (spF + 0xc8#64) .full a.cxPtr ∗
          ptsToU64 (spF + 0xd0#64) .full a.pollSretPtr ∗
          ptsToUninit (spF + 0xd8#64) 0x318 ∗
          RemoteIkResultOwn m.Block (spF + 0x3f0#64) .full (.ok (some remIk)) ∗
          ptsToUninit (spF + 0x428#64) 0x858 ∗
          MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗ m.Heap paP saP ∗ Frame) post) :
    let spF := rb0.sp - 0xcf0#64
    Reaches onExit (pl.atomAddr bug35MdpClosureAtom.id + 0x05b8#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit a.pollSretPtr 48 ∗
        ptsToUninit a.futPtr 0x70 ∗ MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
        ptsToUninit (a.futPtr + 0xe0#64) 16 ∗ ptsTo (a.futPtr + 0xf0#64) .full tail352 ∗
        ((ptsToU64 (a.futPtr + 0xe0#64) .full wHead ∗
          ptsTo (a.futPtr + 0xe8#64) .full (leBytes64 w1 ++ tail352)) -∗
          SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] (some sd)) ∗
        ptsToUninit (a.futPtr + 0x250#64) 0x70 ∗ ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗
        ptsToUninit (a.futPtr + 0x2c1#64) 0x4cf ∗
        PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
        ptsToUninit spF 0xc8 ∗ ptsToU64 (spF + 0xc8#64) .full a.cxPtr ∗
        ptsToUninit (spF + 0xd0#64) 0xbb0 ∗ MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗
        m.Heap pa sa ∗ Frame) post := by
  dsimp only; set spF := rb0.sp - 0xcf0#64
  have hfut_lt : a.futPtr.toNat + 0x790 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
  have hsp_lt : spF.toNat + 0xc80 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have h3f0_al : (spF + 0x3f0#64).toNat % 8 = 0 := by dsimp only [spF]; bv_omega
  have hpa33_val : mallocPhysCost 33 ≤ 1081400 :=
    Nat.le_trans (mallocPhysCost_le_linear 33) (by decide)
  have hsa33_val := mallocSlotsCost_le_const 33
  sep_rw [Entails.of_eq (split_b35_fut_2c1 a.futPtr hfut_lt)]
  have hsp_00 : ptsToUninit spF 0xc8 =
      (ptsToUninit spF 0xb8 ∗ ptsToUninit (spF + 0xb8#64) 8 ∗
        ptsToUninit (spF + 0xc0#64) 8) := by
    rw [split_uninit spF 0xb8 16 0xc8,
        split_uninit (spF + 0xb8#64) 8 8 16,
        show (spF + 0xb8#64) + 8#64 = spF + 0xc0#64 by bv_omega]
  have hsp_d0 : ptsToUninit (spF + 0xd0#64) 0xbb0 =
      (ptsToUninit (spF + 0xd0#64) 8 ∗ ptsToUninit (spF + 0xd8#64) 0x318 ∗
        ptsToUninit (spF + 0x3f0#64) 16 ∗ ptsToUninit (spF + 0x400#64) 40 ∗
        ptsToUninit (spF + 0x428#64) 0x858) := by
    rw [split_uninit (spF + 0xd0#64) 8 0xba8 0xbb0,
        show (spF + 0xd0#64) + 8#64 = spF + 0xd8#64 by bv_omega,
        split_uninit (spF + 0xd8#64) 0x318 0x890 0xba8,
        show (spF + 0xd8#64) + 0x318#64 = spF + 0x3f0#64 by bv_omega,
        split_uninit (spF + 0x3f0#64) 16 0x880 0x890,
        show (spF + 0x3f0#64) + 16#64 = spF + 0x400#64 by bv_omega,
        split_uninit (spF + 0x400#64) 40 0x858 0x880,
        show (spF + 0x400#64) + 40#64 = spF + 0x428#64 by bv_omega]
  sep_rw [Entails.of_eq hsp_00]; sep_rw [Entails.of_eq hsp_d0]
  dsimp only [MdpArgsBlock, PreKeySignalMessageOwn]; sym_open_inv as ⟨pad7Pm, hct_248, hpad7Pm⟩
  have hrepack_pm :
      (SignalMessageOwn m.Block a.ctPtr dqCt pm.message innerAddrs ∗
        OptPreKeyIdAt (a.ctPtr + 0x78#64) dqCt pm.preKeyId ∗
        RustBoxSliceOwn m.Block (a.ctPtr + 0x80#64) dqCt pm.serialized ∗
        OptKyberPayloadOwn m.Block (a.ctPtr + 0x90#64) dqCt pm.kyberPayload ∗
        PublicKeyAt (a.ctPtr + 0xa8#64) dqCt pm.baseKey ∗
        IdentityKeyAt (a.ctPtr + 0xc8#64) dqCt pm.identityKey ∗
        ptsToU32 (a.ctPtr + 0xe8#64) dqCt pm.registrationId ∗
        ptsToU32 (a.ctPtr + 0xec#64) dqCt pm.signedPreKeyId ∗
        ptsToU8 (a.ctPtr + 0xf0#64) dqCt pm.messageVersion ∗
        ptsTo (a.ctPtr + 0xf1#64) dqCt pad7Pm) ⊢
      PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs := by
    unfold PreKeySignalMessageOwn; refine Entails.trans ?_ (sepExists_intro _ pad7Pm)
    rw [pure_eq_emp ⟨hct_248, hpad7Pm⟩, emp_sepConj]; exact Entails.rfl
  have hp70 := (ptsTo_pair64_split (a.futPtr + 0x70#64) a.ctPtr a.remoteAddrPtr).symm
  have hp98 := (ptsTo_pair64_split (a.futPtr + 0x98#64) a.identityStorePtr
    (pl.atomAddr identityStoreVtAtom.id)).symm
  have hpa8 := (ptsTo_pair64_split (a.futPtr + 0xa8#64) a.preKeyStorePtr
    (pl.atomAddr preKeyStoreVtAtom.id)).symm
  have hpb8 := (ptsTo_pair64_split (a.futPtr + 0xb8#64) a.signedPreKeyStorePtr
    (pl.atomAddr signedPreKeyStoreVtAtom.id)).symm
  have hpc8 := (ptsTo_pair64_split (a.futPtr + 0xc8#64) a.kyberPreKeyStorePtr
    (pl.atomAddr kyberPreKeyStoreVtAtom.id)).symm
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp70 hp98 hpa8 hpb8 hpc8
  sep_rw [Entails.of_eq hp70, Entails.of_eq hp98, Entails.of_eq hpa8,
    Entails.of_eq hpb8, Entails.of_eq hpc8]
  refine reaches_with_b35Sub b35Win05b8Atom 0x5b8 0 hpl hctx b35Win05b8Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun [_] hcode5 hven5 => ?_
  have _ := hcode5
  have hv_e8 := hven5 b35Win05b8Atom.id 0xe8; have hv_108 := hven5 b35Win05b8Atom.id 0x108
  have hv_17c := hven5 b35Win05b8Atom.id 0x17c; have hv_194 := hven5 b35Win05b8Atom.id 0x194
  have _ := hv_e8; have _ := hv_108; have _ := hv_17c; have _ := hv_194
  rw [regs_eq_of_fields rb ({ rb with
      sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr,
      x21 := a.futPtr + 0xe0#64, x23 := w1, x24 := a.futPtr + 0x2c8#64, x25 := wHead,
      x29 := rb0.sp - 0x60#64 })
    (hsp := hsp) (h19 := hx19) (h20 := hx20) (h21 := hx21) (h23 := hx23) (h24 := hx24)
    (h25 := hx25) (h29 := hx29)]
  sym_steps to 0x3c
  sep_rw [Entails.of_eq hp70.symm, Entails.of_eq hp98.symm, Entails.of_eq hpa8.symm,
    Entails.of_eq hpb8.symm, Entails.of_eq hpc8.symm]
  simp only [leBytes128_append64]
  sep_rw [Entails.of_eq (ptsTo_pair64_split (a.futPtr + 0x2c8#64) a.ctPtr a.remoteAddrPtr),
    Entails.of_eq (ptsTo_quad64_split (a.futPtr + 0x2e8#64) a.identityStorePtr
      (pl.atomAddr identityStoreVtAtom.id) a.preKeyStorePtr (pl.atomAddr preKeyStoreVtAtom.id)),
    Entails.of_eq (ptsTo_quad64_split (a.futPtr + 0x308#64) a.signedPreKeyStorePtr
      (pl.atomAddr signedPreKeyStoreVtAtom.id) a.kyberPreKeyStorePtr
      (pl.atomAddr kyberPreKeyStoreVtAtom.id))]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hfold_rec :
      (ptsTo (a.futPtr + 0xe0#64) .full (leBytes64 wHead ++ leBytes64 w1) ∗
        ptsTo (a.futPtr + 0xf0#64) .full tail352 ∗
        ((ptsToU64 (a.futPtr + 0xe0#64) .full wHead ∗
          ptsTo (a.futPtr + 0xe8#64) .full (leBytes64 w1 ++ tail352)) -∗
          SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] (some sd))) ⊢
      SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] (some sd) := by
    rw [ptsTo_pair64_split (a.futPtr + 0xe0#64) wHead w1,
        show (a.futPtr + 0xe0#64) + 8#64 = a.futPtr + 0xe8#64 by bv_omega,
        sepConj_assoc, ← sepConj_assoc (ptsToU64 (a.futPtr + 0xe8#64) .full w1)]
    dsimp only [ptsToU64]
    rw [show a.futPtr + 0xf0#64 = (a.futPtr + 0xe8#64) + BitVec.ofNat 64 (leBytes64 w1).length
          by dsimp [leBytes64]; bv_omega,
        ← ptsTo_append (addr := a.futPtr + 0xe8#64) (dq := .full)
          (bs1 := leBytes64 w1) (bs2 := tail352) (by simp [ht352]),
        ← sepConj_assoc]
    exact sepImp_mp_swap _ _
  refine reaches_apply_sub hfold_rec (by sep_frame; exact Entails.rfl) ?_
  have hp310 := (ptsTo_pair64_split (a.futPtr + 0x310#64)
    (pl.atomAddr signedPreKeyStoreVtAtom.id) a.kyberPreKeyStorePtr).symm
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp310
  sep_rw [Entails.of_eq hp310]
  have hser_len : pm.baseKey.serialize.length = 33 := by simp [PublicKey.serialize]
  have hpa_ser : mallocPhysCost 33 ≤ pa := by omega
  have hsa_ser : mallocSlotsCost 33 ≤ sa := by omega
  have hst_ser : 32 + m.mallocStackNeed ≤ rem := by omega
  sym_steps to 0xe8
  sep_rw [Entails.of_eq hp310.symm]
  sym_call (liftB35SymOk b35Win05b8Atom 0x5b8
    (hp.public_key_serialize_ok (a.ctPtr + 0xa8#64) dqCt pm.baseKey pa sa))
  sym_bind_regs rSer; have hcsSer := ‹CalleeSavedPreserved _ _›
  have hsimdSer : SimdV10To15Eq rb0 rSer := simdV10To15Eq_upd (simdV10To15Eq_step hsimd hcsSer)
  dsimp only [BoxSliceRegsOwn]; sym_open_inv as ⟨_, hbk_ne, hbk_lt, hbk_len_reg⟩
  simp only [hser_len, show ¬(33 = 0) by decide, ↓reduceIte] at hbk_lt hbk_len_reg ⊢
  rw [regs_eq_of_fields rSer ({ rSer with x1 := 33#64 }) (h1 := hbk_len_reg)]
  sym_steps
  have hw1_ver : ((pm.messageVersion.zeroExtend 64).truncate 32).zeroExtend 64 =
      BitVec.ofNat 64 pm.messageVersion.toNat := by
    apply BitVec.eq_of_toNat_eq; have hlt : pm.messageVersion.toNat < 256 := pm.messageVersion.isLt
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : pm.messageVersion.toNat < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : pm.messageVersion.toNat < 2 ^ 32)]
  have hver_lt63 : pm.messageVersion.toNat < 2 ^ 63 := Nat.lt_trans pm.messageVersion.isLt (by decide)
  have hbk_lt63 : pm.baseKey.serialize.length < 2 ^ 63 := by rw [hser_len]; decide
  have h3f0_16 : (spF + 1008#64).toNat + 16 ≤ 2 ^ 64 := by bv_omega
  have hpa_pm : pops.callPhys ≤ pa - mallocPhysCost 33 := by omega
  have hsa_pm : pops.callSlots ≤ sa - mallocSlotsCost 33 := by omega
  have hst_pm : pops.callStack ≤ rem := by omega
  have h1008_al : (spF + 1008#64).toNat % 8 = 0 := h3f0_al
  have hrec_ne : a.futPtr + 0xe0#64 ≠ 0#64 := by bv_omega
  have hrec_al : (a.futPtr + 0xe0#64).toNat % 8 = 0 := by have := ha.2.2.2.2.1; bv_omega
  have hx3_ser : (33#64 : BitVec 64) = BitVec.ofNat 64 pm.baseKey.serialize.length := by
    rw [hser_len]
  sym_call (liftB35SymOk b35Win05b8Atom 0x5b8
    (hp.session_record_promote_matching_ok (spF + 1008#64) (a.futPtr + 0xe0#64) rSer.x0 .full
      [] (some sd) pm.messageVersion.toNat pm.baseKey.serialize
      (pa - mallocPhysCost 33) (sa - mallocSlotsCost 33)))
  sym_bind_regs rPm; have hcsPm := ‹CalleeSavedPreserved _ _›
  have hsimdPm : SimdV10To15Eq rb0 rPm := simdV10To15Eq_upd (simdV10To15Eq_step hsimdSer hcsPm)
  sym_open_inv as ⟨paP, saP, hpaP, hsaP⟩
  refine reaches_forget_ptsTo_len rSer.x0 (bs := pm.baseKey.serialize) 33 hser_len
    (by sep_frame; exact Entails.rfl) ?_
  rw [hpm]; dsimp only [PromoteMatchingResultOwn, ↓reduceIte]
  sym_open_inv as ⟨pad7M, _, hpad7M⟩
  have hfree_rem : m.freeStackNeed ≤ rem := by omega
  sym_steps
  sym_call (liftB35SymOk b35Win05b8Atom 0x5b8
    (dealloc_no_refund_in_rt_ctx m rSer.x0 33 paP saP hpl.hrm.runtime hrt_ctx hm))
  sym_bind_regs rD; have hcsD := ‹CalleeSavedPreserved _ _›
  have hsimdD : SimdV10To15Eq rb0 rD := simdV10To15Eq_upd (simdV10To15Eq_step hsimdPm hcsD)
  refine reaches_apply_sub hrepack_pm (by dsimp only [ptsToU8]; sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 1008#64) 0#64 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u8 ((spF + 1008#64) + 8#64) 1#8 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len ((spF + 1008#64) + 9#64) 7 hpad7M
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x3f0#64) 8 1 (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x3f0#64) 9 7 (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x3f0#64) 16 40 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  dsimp only [SessionRecordRawOwn, OptSessionStructureOwn]
  sym_open_inv as ⟨hrec_368⟩
  have hf8_eq : (a.futPtr + 0xe0#64) + 0x18#64 = a.futPtr + 0xf8#64 := by bv_omega
  rw [hf8_eq]
  refine reaches_apply_sub (sessionStructure_head_and_rem_lt m.Block (a.futPtr + 0xf8#64) sd)
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨wCap, hwCap_ne, hrem_lt63⟩
  sym_steps; sym_branch hbr_niche
  · exact False.elim (neg1_add1_ne_zero hwCap_ne (by simpa using hbr_niche))
  · refine reaches_apply_sub
      (sepImp_mp_swap (ptsToU64 (a.futPtr + 0xf8#64) .full wCap)
        (SessionStructureOwn m.Block (a.futPtr + 0xf8#64) .full sd))
      (by sep_frame; exact Entails.rfl) ?_
    sym_steps
    sym_call (liftB35SymOk b35Win05b8Atom 0x5b8
      (hp.session_state_remote_ik_ok (spF + 1008#64) (a.futPtr + 0xf8#64) .full sd))
    sym_bind_regs rRik; have hcsRik := ‹CalleeSavedPreserved _ _›
    have hsimdRik : SimdV10To15Eq rb0 rRik :=
      simdV10To15Eq_upd (simdV10To15Eq_step hsimdD hcsRik)
    have hrepack_rec :
        (RustVecVecU8Own m.Block (a.futPtr + 0xe0#64) .full [] ∗
          SessionStructureOwn m.Block (a.futPtr + 0xf8#64) .full sd) ⊢
        SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] (some sd) := by
      unfold SessionRecordRawOwn OptSessionStructureOwn
      rw [hf8_eq, pure_eq_emp hrec_368, emp_sepConj]; exact Entails.rfl
    rw [hrem_dec]; dsimp only [Except.map, RemoteIkResultOwn]
    sym_open_inv as ⟨p22, hp56, hl22⟩
    sym_steps; sym_bind_regs rOut; exit_b35_to ctx 0x0b20#64
    refine reaches_apply_sub hrepack_rec (by sep_frame; exact Entails.rfl) ?_
    have hre_rik :
        (ptsToU8 (spF + 1008#64) .full 0#8 ∗ ptsToU8 ((spF + 1008#64) + 1#64) .full 1#8 ∗
          IdentityKeyAt ((spF + 1008#64) + 2#64) .full remIk ∗
          ptsTo ((spF + 1008#64) + 0x22#64) .full p22) ⊢
        RemoteIkResultOwn m.Block (spF + 0x3f0#64) .full (.ok (some remIk)) := by
      unfold RemoteIkResultOwn; refine Entails.trans ?_ (sepExists_intro _ p22)
      rw [show spF + 1008#64 = spF + 0x3f0#64 from rfl, pure_eq_emp ⟨hp56, hl22⟩, emp_sepConj]
      exact Entails.rfl
    refine reaches_apply_sub hre_rik (by sep_frame; exact Entails.rfl) ?_
    exact Reaches.mono_pre
      (by dsimp only [MdpArgsBlock, B35PpiEnvOwn, spF, ptsToU8, ptsToU64];
          simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_cancel)
      (hk paP saP rOut (by omega) (by omega) rfl rfl rfl rfl rfl (simdV10To15Eq_upd hsimdRik))

/-! ## 5. Stage A Part 3: `+0x0b20` → `PublicKey::eq` → `drop_glue<ppi>` → `+0x08a0` -/

private theorem low32_2_or_shift32 (y : BitVec 64) :
    (2#64 ||| y <<< 32).truncate 32 = 2#32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hsh : (y <<< 32).getLsbD i = false := by
    rw [BitVec.getLsbD_shiftLeft]; simp [show ¬(32 ≤ i) by omega]
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_or, hsh, Bool.or_false]
  simp only [BitVec.getLsbD_ofNat, hi, show i < 64 by omega, decide_true, Bool.true_and]

set_option maxHeartbeats 500000 in
private theorem b35_pkEq_and_setup_to_08a0 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (a : MdpFrontArgs)
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {abortPre Frame : SepProp}
    {rb0 rb : MachineRegs} {rem pa sa : Nat}
    {dqCt : Dfrac} {pm : PreKeySignalMessage} {innerAddrs : Option (List (BitVec 8))}
    {sd : ProtoSessionData} {remIk : IdentityKey} {post : BitVec 64 → SepProp}
    (hpl : Bug35DecPrekeyPlacement pl) (hctx : ctx ⊢ Bug35DecPrekeyCtx pl)
    (hp : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (ha : B35FrontArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3312 ≤ rb0.sp.toNat)
    (hrem : 80 ≤ rem)
    (hpk_eq : pm.identityKey.publicKey = remIk.publicKey)
    (hsp : rb.sp = rb0.sp - 0xcf0#64) (hx19 : rb.x19 = a.futPtr)
    (hx21 : rb.x21 = (rb0.sp - 0xcf0#64) + 0x380#64) (hx26 : rb.x26 = a.futPtr + 0x4a2#64)
    (hx29 : rb.x29 = rb0.sp - 0x60#64) (hsimd : SimdV10To15Eq rb0 rb)
    (hk : ∀ (rOut : MachineRegs),
      rOut.sp = rb0.sp - 0xcf0#64 → rOut.x19 = a.futPtr → rOut.x20 = a.pollSretPtr →
      rOut.x24 = (rb0.sp - 0xcf0#64) + 0x380#64 → rOut.x29 = rb0.sp - 0x60#64 →
      SimdV10To15Eq rb0 rOut →
      Reaches onExit (pl.atomAddr bug35MdpClosureAtom.id + 0x08a0#64)
        (B35StageBPre m a rb0 rOut rem pa sa dqCt pm innerAddrs sd ctx Frame) post) :
    let spF := rb0.sp - 0xcf0#64
    Reaches onExit (pl.atomAddr bug35MdpClosureAtom.id + 0x0b20#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit a.pollSretPtr 48 ∗
        ptsToUninit a.futPtr 0x70 ∗ MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
        SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] (some sd) ∗
        ptsToUninit (a.futPtr + 0x250#64) 0x70 ∗ ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗
        B35PpiEnvOwn pl a 0#8 0#8 ∗
        PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
        ptsToUninit spF 0xb8 ∗ ptsToU64 (spF + 0xb8#64) .full (a.futPtr + 0x338#64) ∗
        ptsToU64 (spF + 0xc0#64) .full (a.futPtr + 0x788#64) ∗
        ptsToU64 (spF + 0xc8#64) .full a.cxPtr ∗
        ptsToU64 (spF + 0xd0#64) .full a.pollSretPtr ∗
        ptsToUninit (spF + 0xd8#64) 0x318 ∗
        RemoteIkResultOwn m.Block (spF + 0x3f0#64) .full (.ok (some remIk)) ∗
        ptsToUninit (spF + 0x428#64) 0x858 ∗
        MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗ m.Heap pa sa ∗ Frame) post := by
  dsimp only; set spF := rb0.sp - 0xcf0#64
  have hfut_lt : a.futPtr.toNat + 0x790 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
  have hsp_lt : spF.toNat + 0xc80 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have h428 : ptsToUninit (spF + 0x428#64) 0x858 =
      (ptsToUninit (spF + 0x428#64) 0x508 ∗ ptsToUninit (spF + 0x930#64) 4 ∗
        ptsToUninit (spF + 0x934#64) 2 ∗ ptsToUninit (spF + 0x936#64) 0x16a ∗
        ptsToUninit (spF + 0xaa0#64) 8 ∗ ptsToUninit (spF + 0xaa8#64) 2 ∗
        ptsToUninit (spF + 0xaaa#64) 0x1d6) := by
    rw [split_uninit (spF + 0x428#64) 0x508 0x350 0x858,
        show (spF + 0x428#64) + 0x508#64 = spF + 0x930#64 by bv_omega,
        split_uninit (spF + 0x930#64) 4 0x34c 0x350,
        show (spF + 0x930#64) + 4#64 = spF + 0x934#64 by bv_omega,
        split_uninit (spF + 0x934#64) 2 0x34a 0x34c,
        show (spF + 0x934#64) + 2#64 = spF + 0x936#64 by bv_omega,
        split_uninit (spF + 0x936#64) 0x16a 0x1e0 0x34a,
        show (spF + 0x936#64) + 0x16a#64 = spF + 0xaa0#64 by bv_omega,
        split_uninit (spF + 0xaa0#64) 8 0x1d8 0x1e0,
        show (spF + 0xaa0#64) + 8#64 = spF + 0xaa8#64 by bv_omega,
        split_uninit (spF + 0xaa8#64) 2 0x1d6 0x1d8,
        show (spF + 0xaa8#64) + 2#64 = spF + 0xaaa#64 by bv_omega]
  sep_rw [Entails.of_eq h428]
  dsimp only [RemoteIkResultOwn, IdentityKeyAt, PublicKeyAt]
  sym_open_inv as ⟨pad22, _, hpad22, _⟩
  have hbs32 : remIk.publicKey.bytes.toList.length = 32 := remIk.publicKey.bytes.property
  have ht32 := split_ptsTo_32_4_2_8_8_8_2 ((spF + 0x3f0#64) + 2#64) hbs32
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at ht32
  sep_rw [Entails.of_eq ht32]
  dsimp only [PreKeySignalMessageOwn, IdentityKeyAt, B35PpiEnvOwn]
  sym_open_inv as ⟨pad7Pm, hct_248, hpad7Pm⟩
  have hrepack_pm :
      (SignalMessageOwn m.Block a.ctPtr dqCt pm.message innerAddrs ∗
        OptPreKeyIdAt (a.ctPtr + 0x78#64) dqCt pm.preKeyId ∗
        RustBoxSliceOwn m.Block (a.ctPtr + 0x80#64) dqCt pm.serialized ∗
        OptKyberPayloadOwn m.Block (a.ctPtr + 0x90#64) dqCt pm.kyberPayload ∗
        PublicKeyAt (a.ctPtr + 0xa8#64) dqCt pm.baseKey ∗
        PublicKeyAt (a.ctPtr + 0xc8#64) dqCt pm.identityKey.publicKey ∗
        ptsToU32 (a.ctPtr + 0xe8#64) dqCt pm.registrationId ∗
        ptsToU32 (a.ctPtr + 0xec#64) dqCt pm.signedPreKeyId ∗
        ptsToU8 (a.ctPtr + 0xf0#64) dqCt pm.messageVersion ∗
        ptsTo (a.ctPtr + 0xf1#64) dqCt pad7Pm) ⊢
      PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs := by
    unfold PreKeySignalMessageOwn IdentityKeyAt
    refine Entails.trans ?_ (sepExists_intro _ pad7Pm)
    rw [pure_eq_emp ⟨hct_248, hpad7Pm⟩, emp_sepConj]; exact Entails.rfl
  refine reaches_with_b35Sub b35Win0b20Atom 0xb20 0 hpl hctx b35Win0b20Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun [_] hcodeB hvenB => ?_
  have _ := hcodeB; have hv68 := hvenB b35Win0b20Atom.id 0x68; have _ := hv68
  rw [regs_eq_of_fields rb ({ rb with
      sp := spF, x19 := a.futPtr, x21 := spF + 0x380#64,
      x26 := a.futPtr + 0x4a2#64, x29 := rb0.sp - 0x60#64 })
    (hsp := hsp) (h19 := hx19) (h21 := hx21) (h26 := hx26) (h29 := hx29)]
  sym_steps to 0x34
  refine reaches_forget_u8 (spF + 0x3f0#64) 0#8 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u8 ((spF + 0x3f0#64) + 1#64) 1#8 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u32 (spF + 0x3f2#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u16 (spF + 0x3f6#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x3f8#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x400#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x408#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u16 (spF + 0x410#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x3f0#64) 1 1 (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x3f0#64) 2 4 (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x3f0#64) 6 2 (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x3f0#64) 8 8 (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x3f0#64) 16 8 (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x3f0#64) 24 8 (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  have h3f0_dst : ptsToUninit (spF + 0x3f0#64) 32 =
      (ptsToUninit (spF + 0x3f0#64) 4 ∗ ptsToUninit (spF + 0x3f4#64) 2 ∗
        ptsToUninit (spF + 0x3f6#64) 8 ∗ ptsToUninit (spF + 0x3fe#64) 8 ∗
        ptsToUninit (spF + 0x406#64) 8 ∗ ptsToUninit (spF + 0x40e#64) 2) := by
    rw [split_uninit (spF + 0x3f0#64) 4 28 32,
        show (spF + 0x3f0#64) + 4#64 = spF + 0x3f4#64 by bv_omega,
        split_uninit (spF + 0x3f4#64) 2 26 28,
        show (spF + 0x3f4#64) + 2#64 = spF + 0x3f6#64 by bv_omega,
        split_uninit (spF + 0x3f6#64) 8 18 26,
        show (spF + 0x3f6#64) + 8#64 = spF + 0x3fe#64 by bv_omega,
        split_uninit (spF + 0x3fe#64) 8 10 18,
        show (spF + 0x3fe#64) + 8#64 = spF + 0x406#64 by bv_omega,
        split_uninit (spF + 0x406#64) 8 2 10,
        show (spF + 0x406#64) + 8#64 = spF + 0x40e#64 by bv_omega]
  sep_rw [Entails.of_eq h3f0_dst]
  sym_steps to 0x68
  have hpk_re :
      (ptsTo (spF + 1008#64) .full (leBytes32 (word32OfBytesLE remIk.publicKey.bytes.toList 0)) ∗
        ptsTo (spF + 1012#64) .full
          (leBytes16 (word16OfBytesLE (remIk.publicKey.bytes.toList.drop 4) 0)) ∗
        ptsTo ((spF + 0x380#64) + 118#64) .full
          (leBytes64 (word64OfBytesLE (remIk.publicKey.bytes.toList.drop 6) 0)) ∗
        ptsTo ((spF + 0x380#64) + 126#64) .full
          (leBytes64 (word64OfBytesLE (remIk.publicKey.bytes.toList.drop 14) 0)) ∗
        ptsTo ((spF + 0x380#64) + 134#64) .full
          (leBytes64 (word64OfBytesLE (remIk.publicKey.bytes.toList.drop 22) 0)) ∗
        ptsTo (spF + 1038#64) .full
          (leBytes16 (word16OfBytesLE (remIk.publicKey.bytes.toList.drop 30) 0))) ⊢
      PublicKeyAt (spF + 1008#64) .full remIk.publicKey := by
    have hsp32 := (split_ptsTo_32_4_2_8_8_8_2 (spF + 1008#64) hbs32).symm
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hsp32 ⊢
    dsimp only [PublicKeyAt]
    rw [pure_eq_emp (by bv_omega : (spF + 1008#64).toNat + 32 ≤ 2 ^ 64), emp_sepConj, ← hsp32]
    dsimp only [ptsToU16, ptsToU32, ptsToU64]; exact Entails.rfl
  refine reaches_apply_sub hpk_re (by sep_frame; exact Entails.rfl) ?_
  sym_call (liftB35SymOk b35Win0b20Atom 0xb20
    (hp.public_key_eq_ok (a.ctPtr + 200#64) (spF + 1008#64) dqCt .full
      pm.identityKey.publicKey remIk.publicKey))
  sym_bind_regs rEq; have hcsEq := ‹CalleeSavedPreserved _ _›
  have hsimdEq : SimdV10To15Eq rb0 rEq := simdV10To15Eq_upd (simdV10To15Eq_step hsimd hcsEq)
  sym_open_inv as ⟨hx0_ret⟩
  have hbeq : (pm.identityKey.publicKey == remIk.publicKey) = true := by rw [hpk_eq]; simp
  have hx0_1 : rEq.x0 = 1#64 := by simpa [hbeq] using hx0_ret
  rw [regs_eq_of_fields rEq ({ rEq with x0 := 1#64 }) (h0 := hx0_1)]
  sym_steps; sym_bind_regs rBack; exit_b35_to ctx 0x079c#64
  -- Reclaim spF + 0x3f0..0xc80 back into ptsToUninit (spF + 0x3f0) 0x890
  have hpk_unfold : PublicKeyAt (spF + 0x3f0#64) .full remIk.publicKey ⊢
      ptsTo (spF + 0x3f0#64) .full remIk.publicKey.bytes.toList := by
    unfold PublicKeyAt; exact pure_sepConj_elim_left fun _ => Entails.rfl
  refine reaches_apply_sub hpk_unfold (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0x3f0#64) 32 hbs32 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len ((spF + 0x3f0#64) + 0x22#64) 22 hpad22
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u32 (spF + 0x930#64) _ (by dsimp only [ptsToU32]; sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u16 (spF + 0x934#64) _ (by dsimp only [ptsToU16]; sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0xaa0#64) _ (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u16 (spF + 0xaa8#64) _ (by dsimp only [ptsToU16]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x3f0#64) 32 2 (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x3f0#64) 34 22 (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x3f0#64) 56 0x508 (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x3f0#64) 0x540 4 (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x3f0#64) 0x544 2 (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x3f0#64) 0x546 0x16a (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x3f0#64) 0x6b0 8 (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x3f0#64) 0x6b8 2 (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x3f0#64) 0x6ba 0x1d6 (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  -- Prepare futPtr + 0x250..0x2c0 and spF + 0x00..0x3f0 for +0x079c..+0x08a0
  have h250_sp : ptsToUninit (a.futPtr + 0x250#64) 0x70 =
      (ptsToUninit (a.futPtr + 0x250#64) 8 ∗ ptsToUninit (a.futPtr + 0x258#64) 8 ∗
        ptsToUninit (a.futPtr + 0x260#64) 8 ∗ ptsToUninit (a.futPtr + 0x268#64) 4 ∗
        ptsToUninit (a.futPtr + 0x26c#64) 4 ∗ ptsToUninit (a.futPtr + 0x270#64) 8 ∗
        ptsToUninit (a.futPtr + 0x278#64) 8 ∗ ptsToUninit (a.futPtr + 0x280#64) 24 ∗
        ptsToUninit (a.futPtr + 0x298#64) 16 ∗ ptsToUninit (a.futPtr + 0x2a8#64) 4 ∗
        ptsToUninit (a.futPtr + 0x2ac#64) 20) := by
    rw [split_uninit (a.futPtr + 0x250#64) 8 0x68 0x70,
        show (a.futPtr + 0x250#64) + 8#64 = a.futPtr + 0x258#64 by bv_omega,
        split_uninit (a.futPtr + 0x258#64) 8 0x60 0x68,
        show (a.futPtr + 0x258#64) + 8#64 = a.futPtr + 0x260#64 by bv_omega,
        split_uninit (a.futPtr + 0x260#64) 8 0x58 0x60,
        show (a.futPtr + 0x260#64) + 8#64 = a.futPtr + 0x268#64 by bv_omega,
        split_uninit (a.futPtr + 0x268#64) 4 0x54 0x58,
        show (a.futPtr + 0x268#64) + 4#64 = a.futPtr + 0x26c#64 by bv_omega,
        split_uninit (a.futPtr + 0x26c#64) 4 0x50 0x54,
        show (a.futPtr + 0x26c#64) + 4#64 = a.futPtr + 0x270#64 by bv_omega,
        split_uninit (a.futPtr + 0x270#64) 8 0x48 0x50,
        show (a.futPtr + 0x270#64) + 8#64 = a.futPtr + 0x278#64 by bv_omega,
        split_uninit (a.futPtr + 0x278#64) 8 0x40 0x48,
        show (a.futPtr + 0x278#64) + 8#64 = a.futPtr + 0x280#64 by bv_omega,
        split_uninit (a.futPtr + 0x280#64) 24 40 0x40,
        show (a.futPtr + 0x280#64) + 24#64 = a.futPtr + 0x298#64 by bv_omega,
        split_uninit (a.futPtr + 0x298#64) 16 24 40,
        show (a.futPtr + 0x298#64) + 16#64 = a.futPtr + 0x2a8#64 by bv_omega,
        split_uninit (a.futPtr + 0x2a8#64) 4 20 24,
        show (a.futPtr + 0x2a8#64) + 4#64 = a.futPtr + 0x2ac#64 by bv_omega]
  have hsp00_sp : ptsToUninit spF 0xb8 =
      (ptsToUninit spF 0x60 ∗ ptsToUninit (spF + 0x60#64) 16 ∗
        ptsToUninit (spF + 0x70#64) 0x18 ∗ ptsToUninit (spF + 0x88#64) 8 ∗
        ptsToUninit (spF + 0x90#64) 0x10 ∗ ptsToUninit (spF + 0xa0#64) 8 ∗
        ptsToUninit (spF + 0xa8#64) 8 ∗ ptsToUninit (spF + 0xb0#64) 8) := by
    rw [split_uninit spF 0x60 0x58 0xb8,
        split_uninit (spF + 0x60#64) 16 0x48 0x58,
        show (spF + 0x60#64) + 16#64 = spF + 0x70#64 by bv_omega,
        split_uninit (spF + 0x70#64) 0x18 0x30 0x48,
        show (spF + 0x70#64) + 0x18#64 = spF + 0x88#64 by bv_omega,
        split_uninit (spF + 0x88#64) 8 0x28 0x30,
        show (spF + 0x88#64) + 8#64 = spF + 0x90#64 by bv_omega,
        split_uninit (spF + 0x90#64) 0x10 0x18 0x28,
        show (spF + 0x90#64) + 0x10#64 = spF + 0xa0#64 by bv_omega,
        split_uninit (spF + 0xa0#64) 8 16 0x18,
        show (spF + 0xa0#64) + 8#64 = spF + 0xa8#64 by bv_omega,
        split_uninit (spF + 0xa8#64) 8 8 16,
        show (spF + 0xa8#64) + 8#64 = spF + 0xb0#64 by bv_omega]
  have hspd8_sp : ptsToUninit (spF + 0xd8#64) 0x318 =
      (ptsToUninit (spF + 0xd8#64) 0x2d8 ∗ ptsToUninit (spF + 0x3b0#64) 8 ∗
        ptsToUninit (spF + 0x3b8#64) 4 ∗ ptsToUninit (spF + 0x3bc#64) 1 ∗
        ptsToUninit (spF + 0x3bd#64) 3 ∗ ptsToUninit (spF + 0x3c0#64) 8 ∗
        ptsToUninit (spF + 0x3c8#64) 8 ∗ ptsToUninit (spF + 0x3d0#64) 8 ∗
        ptsToUninit (spF + 0x3d8#64) 8 ∗ ptsToUninit (spF + 0x3e0#64) 8 ∗
        ptsToUninit (spF + 0x3e8#64) 8) := by
    rw [split_uninit (spF + 0xd8#64) 0x2d8 0x40 0x318,
        show (spF + 0xd8#64) + 0x2d8#64 = spF + 0x3b0#64 by bv_omega,
        split_uninit (spF + 0x3b0#64) 8 0x38 0x40,
        show (spF + 0x3b0#64) + 8#64 = spF + 0x3b8#64 by bv_omega,
        split_uninit (spF + 0x3b8#64) 4 0x34 0x38,
        show (spF + 0x3b8#64) + 4#64 = spF + 0x3bc#64 by bv_omega,
        split_uninit (spF + 0x3bc#64) 1 0x33 0x34,
        show (spF + 0x3bc#64) + 1#64 = spF + 0x3bd#64 by bv_omega,
        split_uninit (spF + 0x3bd#64) 3 0x30 0x33,
        show (spF + 0x3bd#64) + 3#64 = spF + 0x3c0#64 by bv_omega,
        split_uninit (spF + 0x3c0#64) 8 0x28 0x30,
        show (spF + 0x3c0#64) + 8#64 = spF + 0x3c8#64 by bv_omega,
        split_uninit (spF + 0x3c8#64) 8 0x20 0x28,
        show (spF + 0x3c8#64) + 8#64 = spF + 0x3d0#64 by bv_omega,
        split_uninit (spF + 0x3d0#64) 8 0x18 0x20,
        show (spF + 0x3d0#64) + 8#64 = spF + 0x3d8#64 by bv_omega,
        split_uninit (spF + 0x3d8#64) 8 16 0x18,
        show (spF + 0x3d8#64) + 8#64 = spF + 0x3e0#64 by bv_omega,
        split_uninit (spF + 0x3e0#64) 8 8 16,
        show (spF + 0x3e0#64) + 8#64 = spF + 0x3e8#64 by bv_omega]
  sep_rw [Entails.of_eq h250_sp, Entails.of_eq hsp00_sp, Entails.of_eq hspd8_sp]
  -- Materialize 8 uninit bytes at spF + 0xa8 (read at +0x07e0, unused in pko20[4..19])
  refine reaches_materialize_uninit (spF + 0xa8#64) 8 (by sep_frame; exact Entails.rfl)
    fun bsA8 hbsA8 => ?_
  have hbsA8_u64 : ptsTo (spF + 0xa8#64) .full bsA8 =
      ptsToU64 (spF + 0xa8#64) .full (word64OfBytesLE bsA8 0) := by
    dsimp only [ptsToU64]
    rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by omega), List.drop_zero,
        List.take_of_length_le (by omega)]
  sep_rw [Entails.of_eq hbsA8_u64]
  refine reaches_forget_u64 (spF + 0xc0#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_with_b35Sub b35Win05b8Atom 0x5b8 0x1e4 hpl hctx b35Win05b8Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun [_] hcode5b hven5b => ?_
  have _ := hcode5b; have hv210 := hven5b b35Win05b8Atom.id 0x210; have _ := hv210
  sym_steps to 0x210; sym_bind_regs rPreDr
  have hpreDr_lo2 : rPreDr.x22.truncate 32 = 2#32 := by
    dsimp only [rPreDr]
    have hx8_2 :
        (BitVec.zeroExtend 64
          (BitVec.truncate 32
            (BitVec.zeroExtend 64
              (BitVec.truncate 32
                (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
                  BitVec.zeroExtend 64 (BitVec.truncate 32 0#64))) <<< 8)) &&&
          ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 8 - 1) |||
        BitVec.zeroExtend 64 (BitVec.truncate 32 2#64) &&&
          BitVec.ofNat 64 (Nat.shiftLeft 1 8 - 1)) = 2#64 := by decide
    rw [hx8_2]; exact low32_2_or_shift32 _
  have h4a2_eq : ptsTo (a.futPtr + 0x4a2#64) .full [BitVec.truncate 8 1#64] =
      ptsToU8 (a.futPtr + 0x4a2#64) .full 1#8 := rfl
  sep_rw [Entails.of_eq h4a2_eq]
  sym_call (liftB35AtomOk b35Win05b8Atom 0x5b8
    (bug35_drop_process_prekey_state1_ok (a.futPtr + 0x338#64) .full hctx))
  sym_bind_regs rDr; have hcsDr := ‹CalleeSavedPreserved _ _›
  have hsimdDr : SimdV10To15Eq rb0 rDr :=
    simdV10To15Eq_upd (simdV10To15Eq_step (simdV10To15Eq_upd hsimdEq) hcsDr)
  sym_steps to 0x27c
  -- Combine [futPtr + 0x258..0x268] into 16 bytes for `ldr q0, [x8]` at +0x0838
  have h258_pair := (ptsTo_pair64_split (a.futPtr + 0x258#64) rDr.x22 rDr.x25).symm
  have h70_pair := (ptsTo_pair64_split (a.futPtr + 0x70#64) a.ctPtr a.remoteAddrPtr).symm
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h258_pair h70_pair
  dsimp only [MdpArgsBlock]
  refine reaches_apply_sub hrepack_pm (by sep_frame; exact Entails.rfl) ?_
  sep_rw [LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a.pksm_peek_msgVer
    m.Block a.ctPtr dqCt pm innerAddrs]
  dsimp only [SessionRecordRawOwn, OptSessionStructureOwn]
  sym_open_inv as ⟨hrec_368⟩
  have hf8_eq : (a.futPtr + 0xe0#64) + 0x18#64 = a.futPtr + 0xf8#64 := by bv_omega
  rw [hf8_eq]
  refine reaches_apply_sub (sessionStructure_head_and_rem_lt m.Block (a.futPtr + 0xf8#64) sd)
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨wCap, hwCap_ne, _⟩
  sep_rw [Entails.of_eq h258_pair, Entails.of_eq h70_pair]
  -- Prepare spF + 0xb8 (4B u32 + 4B uninit -> merge with spF + 0xc0 = 12B uninit)
  refine reaches_forget_u64 (spF + 0xb8#64) (a.futPtr + 0x338#64) (by sep_frame; exact Entails.rfl) ?_
  have hbc_sp : ptsToUninit (spF + 0xb8#64) 8 =
      (ptsToUninit (spF + 0xb8#64) 4 ∗ ptsToUninit (spF + 0xbc#64) 4) := by
    rw [split_uninit (spF + 0xb8#64) 4 4 8,
        show (spF + 0xb8#64) + 4#64 = spF + 0xbc#64 by bv_omega]
  sep_rw [Entails.of_eq hbc_sp]
  -- Combine spF + 0xa0 and spF + 0xa8 into 16B uninit for `stp x23, x10, [sp, #0xa0]`
  refine reaches_forget_u64 (spF + 0xa8#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0xa0#64) 8 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  sym_steps to 0x2e4; sym_branch hbr_n
  · exact False.elim (neg1_add1_ne_zero hwCap_ne (by simpa using hbr_n))
  · sym_bind_regs rOut; exit_b35_to ctx 0x08a0#64
    -- Restore MdpArgsBlock, SessionRecordRawOwn, PreKeySignalMessageOwn
    sep_rw [Entails.of_eq h258_pair.symm, Entails.of_eq h70_pair.symm]
    refine reaches_apply_sub
      (sepImp_mp_swap (ptsToU64 (a.futPtr + 0xf8#64) .full wCap)
        (SessionStructureOwn m.Block (a.futPtr + 0xf8#64) .full sd))
      (by sep_frame; exact Entails.rfl) ?_
    have hrepack_rec :
        (RustVecVecU8Own m.Block (a.futPtr + 0xe0#64) .full [] ∗
          SessionStructureOwn m.Block (a.futPtr + 0xf8#64) .full sd) ⊢
        SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] (some sd) := by
      unfold SessionRecordRawOwn OptSessionStructureOwn
      rw [hf8_eq, pure_eq_emp hrec_368, emp_sepConj]; exact Entails.rfl
    refine reaches_apply_sub hrepack_rec (by sep_frame; exact Entails.rfl) ?_
    refine reaches_apply_sub
      (sepImp_mp_swap (ptsToU8 (a.ctPtr + 0x70#64) dqCt pm.message.messageVersion)
        (PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs))
      (by dsimp only [ptsToU8]; sep_frame; exact Entails.rfl) ?_
    -- Extract [a.futPtr + 0x298] u32 = 2#32 and forget [0x29c..0x2ac]
    have h298_split :
        ptsTo (a.futPtr + 0x298#64) .full (leBytes128 (rDr.x25 ++ rDr.x22)) =
        (ptsToU32 (a.futPtr + 0x298#64) .full 2#32 ∗
          ptsToU32 (a.futPtr + 0x29c#64) .full ((rDr.x22 >>> 32).truncate 32) ∗
          ptsToU64 (a.futPtr + 0x2a0#64) .full rDr.x25) := by
      rw [leBytes128_append64, ptsTo_pair64_split (a.futPtr + 0x298#64) rDr.x22 rDr.x25,
          show (a.futPtr + 0x298#64) + 8#64 = a.futPtr + 0x2a0#64 by bv_omega,
          ← LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1.ptsToU32_pair_u64
            (a.futPtr + 0x298#64) rDr.x22,
          show (a.futPtr + 0x298#64) + 4#64 = a.futPtr + 0x29c#64 by bv_omega,
          sepConj_assoc]
      have hlo2 : rDr.x22.truncate 32 = 2#32 := hpreDr_lo2
      rw [hlo2]
    sep_rw [Entails.of_eq h298_split]
    -- Forget [a.futPtr + 0x250..0x280], [0x29c..0x2ac], [0x2c1..0x790]
    refine reaches_forget_u64 (a.futPtr + 0x250#64) _ (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (a.futPtr + 0x258#64) _ (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (a.futPtr + 0x260#64) _ (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u32 (a.futPtr + 0x268#64) _ (by dsimp only [ptsToU32]; sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u32 (a.futPtr + 0x26c#64) _ (by dsimp only [ptsToU32]; sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (a.futPtr + 0x270#64) _ (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (a.futPtr + 0x278#64) _ (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (a.futPtr + 0x250#64) 8 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (a.futPtr + 0x250#64) 16 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (a.futPtr + 0x250#64) 24 4 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (a.futPtr + 0x250#64) 28 4 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (a.futPtr + 0x250#64) 32 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (a.futPtr + 0x250#64) 40 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (a.futPtr + 0x250#64) 48 24 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u32 (a.futPtr + 0x29c#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (a.futPtr + 0x2a0#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u32 (a.futPtr + 0x2a8#64) _ (by dsimp only [ptsToU32]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (a.futPtr + 0x29c#64) 4 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (a.futPtr + 0x29c#64) 12 4 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (a.futPtr + 0x29c#64) 16 20 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_b35_ppi_slots a.futPtr
      (by dsimp only [ptsToU8, ptsToU64]; sep_frame; exact Entails.rfl) ?_
    -- Split stp pairs at spF + 0x60 and spF + 0xa0, forget spF + 0x3c0..0x3d8
    rw [show (a.futPtr + 248#64) - 24#64 = a.futPtr + 0xe0#64 by bv_omega,
        show BitVec.zeroExtend 64 (BitVec.truncate 32 8#64) = 8#64 from rfl,
        show BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 3#64)) = 3#8 from rfl]
    sep_rw [Entails.of_eq (ptsTo_pair64_split (spF + 0x60#64) (a.futPtr + 0xf8#64)
        (a.futPtr + 0xe0#64)),
      Entails.of_eq (ptsTo_pair64_split (spF + 0xa0#64) a.remoteAddrPtr a.ctPtr)]
    refine reaches_forget_u64 (spF + 0x3c0#64) _ (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (spF + 0x3c8#64) _ (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (spF + 0x3d0#64) _ (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0xbc#64) 4 8 (by decide)
      (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x3bd#64) 3 8 (by decide)
      (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x3bd#64) 11 8 (by decide)
      (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x3bd#64) 19 8 (by decide)
      (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    exact Reaches.mono_pre
      (by dsimp only [B35StageBPre, MdpArgsBlock, spF, ptsToU8, ptsToU32, ptsToU64];
          simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_cancel)
      (hk rOut rfl rfl rfl rfl rfl (simdV10To15Eq_upd hsimdDr))

/-! ## 6. Composed Stage A Theorem (`+0x0000` → `+0x08a0`) -/

/-- Steps Bug35's `message_decrypt_prekey` closure from entry `+0x0000` (initial poll state `0#8`)
through `load_session`, `promote_matching_session`, `remote_identity_key`, `PublicKey::eq`, and
`drop_glue<process_prekey_impl>` (`state = 1`) directly to Stage B at `+0x08a0#64`. -/
theorem b35_stageA_entry_to_08a0 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (a : MdpFrontArgs)
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortPre Keep : SepProp} {rb0 : MachineRegs} {rem pa0 sa0 : Nat}
    {dqCt dqR dqSess dqFs : Dfrac} {entries : FsPath → Option FsEntry}
    {pm : PreKeySignalMessage} {innerAddrs : Option (List (BitVec 8))}
    {rName : List (BitVec 8)} {rDev : BitVec 8} {chSess : DirChanges}
    {sd : ProtoSessionData} {remIk : IdentityKey} {post : BitVec 64 → SepProp}
    (hpl : Bug35DecPrekeyPlacement pl) (hctx : ctx ⊢ Bug35DecPrekeyCtx pl)
    (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hp : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (ha : B35FrontArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0)
    (hx0 : rb0.x0 = a.pollSretPtr) (hx1 : rb0.x1 = a.futPtr) (hx2 : rb0.x2 = a.cxPtr)
    (hrem : 80 + m.mallocStackNeed + m.freeStackNeed + pops.callStack + sops.pollStack ≤ rem)
    (hrn_len : rName.length ≤ 8180)
    (hv_sess : DirValidRead entries sessionsDirBytes chSess (addressTextBytes rName rDev))
    (hbs_deser : ∀ bs, dirGetOpt entries sessionsDirBytes chSess (addressTextBytes rName rDev) =
      some bs → bs ≠ [] → sops.sessDeserBounded bs)
    (hload : evalLoadSession sops.sessDec entries chSess rName rDev = some (some ([], some sd)))
    (hpm_bnd : pops.promoteMatchingBounded [] (some sd))
    (hpm : pops.promoteMatch [] (some sd) pm.messageVersion.toNat pm.baseKey.serialize =
      some (true, [], some sd))
    (hrem_ne : sd.remoteIdentityPublic.isEmpty = false)
    (hrem_dec : decodeIdentityKey sd.remoteIdentityPublic = .ok remIk)
    (hpk_eq : pm.identityKey.publicKey = remIk.publicKey)
    (hpa0 : 1300000 + sops.sessPollPhys + pops.callPhys ≤ pa0)
    (hsa0 : 96 + sops.sessPollSlots + pops.callSlots ≤ sa0)
    (hk : 3312 ≤ rb0.sp.toNat → ∀ (pa1 sa1 : Nat) (rOut : MachineRegs),
      pa0 - (1300000 + sops.sessPollPhys + pops.callPhys) ≤ pa1 →
      sa0 - (96 + sops.sessPollSlots + pops.callSlots) ≤ sa1 →
      rOut.sp = rb0.sp - 0xcf0#64 → rOut.x19 = a.futPtr → rOut.x20 = a.pollSretPtr →
      rOut.x24 = (rb0.sp - 0xcf0#64) + 0x380#64 → rOut.x29 = rb0.sp - 0x60#64 →
      SimdV10To15Eq rb0 rOut →
      Reaches onExit (pl.atomAddr bug35MdpClosureAtom.id + 0x08a0#64)
        (B35StageBPre m a rb0 rOut rem pa1 sa1 dqCt pm innerAddrs sd ctx
          (CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
            DirOwn m.Block a.sessionStorePtr (pl.atomAddr cst8Atom.id) 8 dqSess chSess ∗
            openatCap ∗ fsEntries dqFs entries ∗ Keep)) post) :
    Reaches onExit (pl.atomAddr bug35MdpClosureAtom.id)
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (rem + 3312) ∗ ptsToUninit a.pollSretPtr 48 ∗
        MdpArgsBlock pl a.futPtr a ∗ ptsToUninit (a.futPtr + 0x70#64) 0x250 ∗
        ptsToU8 (a.futPtr + 0x2c0#64) .full 0#8 ∗ ptsToUninit (a.futPtr + 0x2c1#64) 0x4cf ∗
        PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
        CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
        DirOwn m.Block a.sessionStorePtr (pl.atomAddr cst8Atom.id) 8 dqSess chSess ∗
        openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa0 sa0 ∗ Keep) post := by
  refine Reaches.mono_pre (by sep_perm)
    (b35_entry_load_to_05b8 (rem := rem) (pa0 := pa0) (sa0 := sa0)
      (dqR := dqR) (dqSess := dqSess) (dqFs := dqFs)
      (Keep := PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗ Keep)
      m a hpl hctx hrt_ctx hm hs ha hsp0 hx0 hx1 hx2 (by omega) hrn_len hv_sess hbs_deser hload
      (by omega) (by omega)
      fun hf_le paL saL rS wHead w1 tail352 hpaL hsaL htl352 hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8
        hsimdS => ?_)
  refine Reaches.mono_pre (by sep_perm)
    (b35_promote_to_0b20 (rb := rS) (rem := rem) (pa := paL) (sa := saL)
      (dqCt := dqCt) (innerAddrs := innerAddrs)
      (wHead := wHead) (w1 := w1) (tail352 := tail352)
      (Frame := CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
        DirOwn m.Block a.sessionStorePtr (pl.atomAddr cst8Atom.id) 8 dqSess chSess ∗
        openatCap ∗ fsEntries dqFs entries ∗ Keep)
      m a hpl hctx hrt_ctx hm hp ha hsp0 hf_le (by omega) (by omega) (by omega) htl352
      hpm_bnd hpm hrem_ne hrem_dec hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8 hsimdS
      fun paP saP rB hpaP hsaP hb1 hb2 hb3 hb4 hb5 hsimdB => ?_)
  exact b35_pkEq_and_setup_to_08a0 (rb := rB) (rem := rem) (pa := paP) (sa := saP)
    m a hpl hctx hp ha hsp0 hf_le (by omega) hpk_eq hb1 hb2 hb3 hb4 hb5 hsimdB
    fun rOut hr1 hr2 hr3 hr4 hr5 hsimdOut =>
      hk hf_le paP saP rOut (by omega) (by omega) hr1 hr2 hr3 hr4 hr5 hsimdOut

end BugInjection.Proofs.Computational.NatTail.Bug35DecryptPrekey2
