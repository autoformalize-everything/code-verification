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
public import LibsignalBinary.Proofs.Cli.HrmSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetDefs -- proof-setup: allow-public-import
import VerifiedLibraries.MuslRust
import LibsignalBinary.Proofs.Common.AtomSepHoareBase
import LibsignalBinary.Proofs.Runtime.Spec
import LibsignalBinary.Proofs.Protocol.Placement
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Protocol.DefsSpecsWire
import LibsignalBinary.Proofs.Cli.Coins
import LibsignalBinary.Proofs.Cli.ExtDepsTypes
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol1
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol2
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol3
import LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout
import LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout
import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs
import LibsignalBinary.Proofs.Cli.RatchetClone0
import LibsignalBinary.Proofs.Cli.RatchetDrop1
import LibsignalBinary.Proofs.Cli.RatchetDrop3
import LibsignalBinary.Proofs.Cli.RatchetEncrypt1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt2
import LibsignalBinary.Proofs.Cli.RatchetEncrypt3
import LibsignalBinary.Proofs.Cli.RatchetEncrypt4
import LibsignalBinary.Proofs.Cli.RatchetEncrypt5
import GeneratedLean.CliAtoms

/-!
# Top-Level `libsignal_cli_ratchet::encrypt` Proof (`Cli.RatchetEncrypt`)

Consolidates `ratchetEncFullDom`, `unack` dispatch (`+0x348`), `remote_identity_key` (`+0x2cc`),
`prev` drop / OTR error / `otr_from_session` (`+0x20c`), post-`poll_load_session` 4-way dispatch
(`+0x0ac..+0x20c`), and entry prologue (`+0x000..+0x0ac`) to prove `ratchet_encrypt_of_dom_ok`
and `ratchet_encrypt_ok` (`ratchetEncryptSpec`) for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.RatchetEncrypt

open Arm64
open Arm64.Process (ProcessOutcome)
open LibsignalBinary.Proofs.Runtime.Defs (openatCap)
open AtomSep (
  AbiCallOk CalleeSavedPreserved Dfrac Entails MachineRegs Qp Reaches SepPersistent SepProp
  StackBelow emp emp_sepConj fdCredit fsEntries ptsTo ptsToU128 ptsToU32 ptsToU64 ptsToU8
  ptsToUninit ptsTo_append regsOwn sepConj sepConj_assoc sepConj_emp sepConj_mono_left
  sepConj_mono_right sepExists_intro sepImp_intro sepImp_mp
)
open AtomSep.ObjLink (LinkPlacement)
open CryptoGames.LibsignalSession (IdentityKey OutgoingTripleRatchet PublicKey ShaCompress SignalProtocolError)
open CryptoVerification.LibsignalTripleRatchetRepr (UuidParser addrBytes serviceIdParse uuidTryParse)
open CryptoVerification.LibsignalSpqrV1 (MlKem sendPanicsB spqrDeps spqrHkdfWith spqrV1)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30)
open LibsignalBinary.Proofs.Common.AtomSepHoareBase (UninitSegments listNatSum ptsToUninit_eq_segments)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.Placement (maxLogLevelFilterSym)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  IdentityKeyAt OptSessionStructureOwn OutgoingTripleRatchetOwn OutgoingTripleRatchetResultOwn
  ProtoSessionData PublicKeyAt RustVecU8Own RustVecU8SliceOwn RustVecVecU8Own SessionRecordRawOwn
  SessionStructureOwn SignalProtocolErrorAnyOwn resultOkNeg2Word speTagBaseWord vecNoneNicheWord
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (MaxLogOffCtx)
open LibsignalBinary.Proofs.Cli.Coins (CoinsState)
open LibsignalBinary.Proofs.Cli.HrmSpecs (CliHrmModelOps DirChanges HrmEval ratchetEncryptSpec)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmLoadedCtx CliHrmPlacement ratchetEncryptSym)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (
  CiphertextMessageVal CliAddressOwn CliAddressRef DirOwn PollReadyCiphertextResultOwn
  addressTextBytes CliHwStorageInv
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 (PksmNewBounded)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol2 (
  sessionStateRemoteIkSpec_frameX16 sessionStateRemoteIkSpec_frameX30
  sessionStateUnackItemsSpec_frameX16 sessionStateUnackItemsSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol3 (
  applyOtrProto otrFromSessionStateSpec_frameX16 otrFromSessionStateSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (
  RemoteIkResultOwn decodeIdentityKey serializeProtocolAddresses
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliExtProtocol CliProtocolModelOps)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (
  BoxedFuture24AddrOwn DirValidRead DynFutureVtableLoaded LoadSessionPollResultOwn dirGetOpt
  evalLoadSession evalPeerIdentity identitiesDirBytes identityStoreVtAtom loadSessionFutVtAtom
  noopRetSpec_frameX16 noopRetSpec_frameX30 sessionStoreVtAtom sessionsDirBytes
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs (
  boxed24AddrTraitSpec boxed24AddrTraitSpec_frameX16 boxed24AddrTraitSpec_frameX30
  loadSessionPollSpec loadSessionPollSpec_frameX16 loadSessionPollSpec_frameX30 loadSessionSpec
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliExtStoresSpqr CliStoresSpqrOps coinsTapePad otrEncryptPure)
open LibsignalBinary.Proofs.Cli.RatchetDefs (
  ctx_encrypt_code encryptAtom mallocPhysCost_le_linear mallocSlotsCost_le_const
  ratchetEncDom ratchetEncEval ratchetEncFinish ratchetPhys ratchetSlots ratchetStack
)
open LibsignalBinary.Proofs.Cli.RatchetClone0 (
  SimdCsEq memcpy_in_hrm memcpy_u8_pure ofNat64_eq_zero_iff ptsToU64_pair_eq pure_eq_emp
  reaches_pure_4th simdCsEq_refl simdCsEq_step simdCsEq_upd simdCsEq_v8_15
)
open LibsignalBinary.Proofs.Cli.RatchetDrop1 (
  dealloc_no_refund_in_hrm_ctx freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.RatchetDrop3 (
  dropGlueSessionStructureSpec_frameX16 dropGlueSessionStructureSpec_frameX30
  drop_glue_session_structure_atom_ok
)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (
  IsVecCapWord SavedRegs96 reaches_blr_call reaches_materialize_uninit reaches_ptsTo_lt_pow64
  relocHead_otr relocHead_sessionStructure relocHead_speAny relocHead_vecU8
  split_ptsTo_word128 split_ptsTo_word64
)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt2 (
  reaches_forget_boxed24 reaches_forget_ptsTo_len reaches_forget_u64 reaches_forget_u8
  speOwn_to_any spe_copy_tag_own spe_sessionNotFound_some_own
  stringCloneVecSpec_frameX16 stringCloneVecSpec_frameX30 string_clone_vec_ok
)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt3 (
  EncryptLocals EncryptPollSlots OptOtrSlotOwn encrypt_cleanup_err encrypt_epilogue_err
  ptsToU128_pair_eq reaches_apply_sub readSlice_zero_leBytes128_pair sessionStructure_peek_cap
  ss_cap_ne_neg1 word128OfBytesLE_leBytes128_pair_0 word128OfBytesLE_leBytes128_pair_16
  word64OfBytesLE_append_prefix
)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt4 (
  cliAddressOwn_as_ref neg2_add2_ne_zero_iff neg3_add3_ne_zero_iff reaches_clean_ctx
  reaches_forget_pair24 reaches_pers_extract sepImp_mp_swap simdCsEq_trans_cs
)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt5 (
  EncryptEvalHwand EncryptExitPost StoresDirSep add_2592000_pos add_off bs40_pad_words
  encrypt_prekey_from_8cc encrypt_prekey_prep_to_8cc encrypt_unack_none_branch
  encrypt_unack_some_none_branch isVecCapWord_add_one_ne_zero otrSessionAfter_props
  ratchetEncFromUnack reaches_forget_u32 reaches_opt_drop_at split_ptsTo_48_hdr
  split_ptsTo_word16 split_ptsTo_word32 split_sessionStructure_localReg vt_slot_load_session
)
open LibsignalBinary.Generated.Cli (
  cst8Atom lanon_003f00a79e91920624d59726495b7b90_51Atom
  lanon_0e93aae8a0e82aa84a1b3de7af9ca450_122AtomId lanon_0e93aae8a0e82aa84a1b3de7af9ca450_8Atom
)

attribute [local irreducible] CliHwStorageInv
attribute [local simp]
  readSlice_zero_leBytes128_pair word128OfBytesLE_leBytes128_pair_0 word128OfBytesLE_leBytes128_pair_16
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  boxed24AddrTraitSpec_frameX16 boxed24AddrTraitSpec_frameX30
  loadSessionPollSpec_frameX16 loadSessionPollSpec_frameX30
  noopRetSpec_frameX16 noopRetSpec_frameX30
  otrFromSessionStateSpec_frameX16 otrFromSessionStateSpec_frameX30
  sessionStateRemoteIkSpec_frameX16 sessionStateRemoteIkSpec_frameX30
  sessionStateUnackItemsSpec_frameX16 sessionStateUnackItemsSpec_frameX30
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  dropGlueSessionStructureSpec_frameX16 dropGlueSessionStructureSpec_frameX30
  stringCloneVecSpec_frameX16 stringCloneVecSpec_frameX30

local macro "split_seg" base:term:max ns:term:max : tactic =>
  `(tactic| (have hseg := ptsToUninit_eq_segments (base := $base) $ns (by decide)
             dsimp only [UninitSegments, listNatSum] at hseg
             simp only [Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd] at hseg
             refine reaches_apply_sub (Entails.of_eq hseg) (by sep_frame; exact Entails.rfl) ?_))

local macro "merge_seg" base:term:max ns:term:max : tactic =>
  `(tactic| (have hseg := ptsToUninit_eq_segments (base := $base) $ns (by decide)
             dsimp only [UninitSegments, listNatSum] at hseg
             simp only [Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd] at hseg
             refine reaches_apply_sub (Entails.of_eq hseg.symm) (by sep_frame; exact Entails.rfl) ?_))

local macro "clean_ctx" c:term:max : tactic =>
  `(tactic| (apply reaches_clean_ctx $c; (case h => infer_instance); (case hdup => sep_cancel)))

local macro "f_u8" p:term:max : tactic =>
  `(tactic| refine reaches_forget_u8 $p _ (by sep_frame; exact Entails.rfl) ?_)
local macro "f_u32" p:term:max : tactic =>
  `(tactic| refine reaches_forget_u32 $p _ (by sep_frame; exact Entails.rfl) ?_)
local macro "f_u64" p:term:max : tactic =>
  `(tactic| refine reaches_forget_u64 $p _ (by sep_frame; exact Entails.rfl) ?_)
local macro "f_pts" p:term:max n:term:max hl:term:max : tactic =>
  `(tactic| refine reaches_forget_ptsTo_len $p $n $hl (by sep_frame; exact Entails.rfl) ?_)
local macro "f_pair24" p:term:max : tactic =>
  `(tactic| refine reaches_forget_pair24 $p (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_)

/-! ## 0. Domain Refinement & Pure / Memory Splitters -/

/-- Full domain predicate for `libsignal_cli_ratchet::encrypt`: `ratchetEncDom` plus the `SPQR`
non-silent-`Err` alignment when `senderChainKey.index == u32::MAX`. -/
@[expose] def ratchetEncFullDom
    (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps)
    (entries : FsPath → Option FsEntry) (ptext : List (BitVec 8))
    (rName : List (BitVec 8)) (rDev : BitVec 8)
    (lName : List (BitVec 8)) (lDev : BitVec 8)
    (chIdOwn chIdPeers chSess : DirChanges) (tape : List (BitVec 8)) : Prop :=
  ratchetEncDom F K pops sops entries ptext rName rDev lName lDev chIdOwn chIdPeers chSess tape ∧
  ∀ prev sd otr,
    evalLoadSession sops.sessDec entries chSess rName rDev = some (some (prev, some sd)) →
    pops.otrExtract sd = .ok otr →
    sops.otrPqrValid otr.pqrState ∧
    (otr.senderChainKey.index = BitVec.allOnes 32 →
      sendPanicsB (spqrDeps F K) (spqrHkdfWith F) otr.pqrState (coinsTapePad tape) = true ∨
        ((spqrV1 F K).send otr.pqrState (coinsTapePad tape)).isSome = true) ∧
    (pops.allowSampleNttExcuse ∨ sops.spqrSendTerminates otr.pqrState (coinsTapePad tape))

private theorem serializeProtocolAddresses_len_le_64 (u : UuidParser)
    (sN : List (BitVec 8)) (sD : BitVec 32) (rN : List (BitVec 8)) (rD : BitVec 32) (a : List (BitVec 8))
    (h : serializeProtocolAddresses u sN sD rN rD = some a) : a.length ≤ 64 := by
  unfold serializeProtocolAddresses at h
  cases hs : serviceIdParse u sN
  · rw [hs] at h; cases h
  · rename_i s; cases hr : serviceIdParse u rN
    · rw [hs, hr] at h; cases h
    · rename_i r; rw [hs, hr] at h; injection h with ha; subst ha; simp [addrBytes]

private theorem ratchetEncFinish_isPanic_false (sops : CliStoresSpqrOps)
    (entries : FsPath → Option FsEntry) (rName : List (BitVec 8)) (rDev : BitVec 8)
    (c1 c2 c3 : DirChanges) (prev : List (List (BitVec 8))) (sd : ProtoSessionData)
    (cm : CiphertextMessageVal) (ik : IdentityKey) (otr' : OutgoingTripleRatchet (List (BitVec 8))) :
    (ratchetEncFinish sops entries rName rDev c1 c2 c3 prev sd cm ik otr').isPanic = false := by
  dsimp only [ratchetEncFinish]
  cases evalPeerIdentity entries c2 rName with
  | none => rfl
  | some p =>
    cases p <;> dsimp only <;> split <;> try rfl
    all_goals (cases sops.sessEnc prev (some _) <;> rfl)

private theorem isPanic_unack_some_none (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps)
    (entries : FsPath → Option FsEntry) (ptext rName : List (BitVec 8)) (rDev : BitVec 8)
    (lName : List (BitVec 8)) (lDev : BitVec 8) (c1 c2 c3 : DirChanges) (tape : List (BitVec 8))
    (sd : ProtoSessionData) (otr : OutgoingTripleRatchet (List (BitVec 8))) (ik : IdentityKey)
    (hun : pops.unackEval sd = some none) :
    (ratchetEncFromUnack F K pops sops entries ptext rName rDev lName lDev c1 c2 c3 tape sd otr ik).isPanic =
      (otr.senderChainKey.index == BitVec.allOnes 32 ||
        sendPanicsB (spqrDeps F K) (spqrHkdfWith F) otr.pqrState (coinsTapePad tape)) := by
  dsimp only [ratchetEncFromUnack]; rw [hun]; dsimp only
  split
  · rename_i h; rw [h]; rfl
  · rename_i h; rw [Bool.eq_false_iff.mpr h]
    cases sops.otrEncryptEval F K otr ptext none (coinsTapePad tape) with
    | error _ => rfl
    | ok v => exact ratchetEncFinish_isPanic_false _ _ _ _ _ _ _ _ _ _ _ v.2

private theorem isPanic_unack_prekey (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps)
    (entries : FsPath → Option FsEntry) (ptext rName : List (BitVec 8)) (rDev : BitVec 8)
    (lName : List (BitVec 8)) (lDev : BitVec 8) (c1 c2 c3 : DirChanges) (tape : List (BitVec 8))
    (sd : ProtoSessionData) (otr : OutgoingTripleRatchet (List (BitVec 8))) (ik : IdentityKey)
    {opkId kpkId : Option (BitVec 32)} {tvSec : BitVec 64} {tvNsec : BitVec 32}
    {bk : PublicKey} {kyberCtOpt : Option (List (BitVec 8))} {spkId : BitVec 32}
    (hun : pops.unackEval sd = some (some (opkId, kpkId, tvSec, tvNsec, bk, kyberCtOpt, spkId)))
    (hslt : (tvSec + 2592000#64).slt 0#64 = false) :
    (ratchetEncFromUnack F K pops sops entries ptext rName rDev lName lDev c1 c2 c3 tape sd otr ik).isPanic =
      (otr.senderChainKey.index == BitVec.allOnes 32 ||
        sendPanicsB (spqrDeps F K) (spqrHkdfWith F) otr.pqrState (coinsTapePad tape)) := by
  dsimp only [ratchetEncFromUnack]; rw [hun]; dsimp only; rw [hslt]; simp only [Bool.false_eq_true, ↓reduceIte]
  split
  · rename_i h; rw [h]; rfl
  · rename_i h; rw [Bool.eq_false_iff.mpr h]
    cases sops.otrEncryptEval F K otr ptext _ (coinsTapePad tape) with
    | error _ => rfl
    | ok v =>
      rcases v with ⟨sm, otr'⟩; dsimp only
      cases pops.pksmBuild otr'.sessionVersion sd.localRegistrationId opkId spkId _ bk otr'.localIdentityKey sm with
      | error _ => rfl
      | ok pm => exact ratchetEncFinish_isPanic_false _ _ _ _ _ _ _ _ _ _ _ otr'

private theorem split_idKey32_rik (p : BitVec 64) (ik : IdentityKey) :
    let bs := ik.publicKey.bytes.toList
    ptsTo p .full bs =
      (ptsToU32 p .full (word32OfBytesLE bs 0) ∗ ptsTo (p + 0x04#64) .full (leBytes16 (word16OfBytesLE (bs.drop 4) 0)) ∗
       ptsToU64 (p + 0x06#64) .full (word64OfBytesLE (bs.drop 6) 0) ∗ ptsToU64 (p + 0x0e#64) .full (word64OfBytesLE (bs.drop 14) 0) ∗
       ptsToU64 (p + 0x16#64) .full (word64OfBytesLE (bs.drop 22) 0) ∗ ptsTo (p + 0x1e#64) .full (leBytes16 (word16OfBytesLE (bs.drop 30) 0))) := by
  intro bs; have hl : bs.length = 32 := ik.publicKey.bytes.property
  rw [split_ptsTo_word32 p (n := 28) hl, split_ptsTo_word16 (p + 4#64) (n := 26) (by simp [hl]),
    split_ptsTo_word64 ((p + 4#64) + 2#64) (n := 18) (by simp [hl]), split_ptsTo_word64 (((p + 4#64) + 2#64) + 8#64) (n := 10) (by simp [hl]),
    split_ptsTo_word64 ((((p + 4#64) + 2#64) + 8#64) + 8#64) (n := 2) (by simp [hl]), split_ptsTo_word16 (((((p + 4#64) + 2#64) + 8#64) + 8#64) + 8#64) (n := 0) (by simp [hl]),
    show (((((bs.drop 4).drop 2).drop 8).drop 8).drop 8).drop 2 = [] by apply List.eq_nil_of_length_eq_zero; simp [hl], AtomSep.ptsTo_nil, sepConj_emp]
  simp only [List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd]

private theorem split_ptsTo_48_q3 (p : BitVec 64) {bs : List (BitVec 8)} (hl : bs.length = 48) :
    ptsTo p .full bs =
      (ptsToU128 p .full (word128OfBytesLE bs 0) ∗ ptsToU128 (p + 0x10#64) .full (word128OfBytesLE (bs.drop 16) 0) ∗
       ptsToU128 (p + 0x20#64) .full (word128OfBytesLE (bs.drop 32) 0)) := by
  rw [split_ptsTo_word128 p (n := 32) hl, split_ptsTo_word128 (p + 16#64) (n := 16) (by simp [hl]),
    split_ptsTo_word128 ((p + 16#64) + 16#64) (n := 0) (by simp [hl]),
    show ((bs.drop 16).drop 16).drop 16 = [] by apply List.eq_nil_of_length_eq_zero; simp [hl], AtomSep.ptsTo_nil, sepConj_emp]
  simp only [List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd]

private theorem split_ptsTo_192_otr (p : BitVec 64) {bs : List (BitVec 8)} (hl : bs.length = 192) :
    ptsTo p .full bs =
      (ptsToU128 p .full (word128OfBytesLE bs 0) ∗ ptsToU64 (p + 0x10#64) .full (word64OfBytesLE (bs.drop 0x10) 0) ∗
       ptsToU128 (p + 0x18#64) .full (word128OfBytesLE (bs.drop 0x18) 0) ∗ ptsToU64 (p + 0x28#64) .full (word64OfBytesLE (bs.drop 0x28) 0) ∗
       ptsToU128 (p + 0x30#64) .full (word128OfBytesLE (bs.drop 0x30) 0) ∗ ptsToU128 (p + 0x40#64) .full (word128OfBytesLE (bs.drop 0x40) 0) ∗
       ptsToU128 (p + 0x50#64) .full (word128OfBytesLE (bs.drop 0x50) 0) ∗ ptsToU128 (p + 0x60#64) .full (word128OfBytesLE (bs.drop 0x60) 0) ∗
       ptsToU128 (p + 0x70#64) .full (word128OfBytesLE (bs.drop 0x70) 0) ∗ ptsToU128 (p + 0x80#64) .full (word128OfBytesLE (bs.drop 0x80) 0) ∗
       ptsToU128 (p + 0x90#64) .full (word128OfBytesLE (bs.drop 0x90) 0) ∗ ptsToU128 (p + 0xa0#64) .full (word128OfBytesLE (bs.drop 0xa0) 0) ∗
       ptsToU128 (p + 0xb0#64) .full (word128OfBytesLE (bs.drop 0xb0) 0)) := by
  rw [split_ptsTo_word128 p (n := 176) hl, split_ptsTo_word64 (p + 16#64) (n := 168) (by simp [hl]),
    split_ptsTo_word128 ((p + 16#64) + 8#64) (n := 152) (by simp [hl]), split_ptsTo_word64 (((p + 16#64) + 8#64) + 16#64) (n := 144) (by simp [hl]),
    split_ptsTo_word128 ((((p + 16#64) + 8#64) + 16#64) + 8#64) (n := 128) (by simp [hl]),
    split_ptsTo_word128 (((((p + 16#64) + 8#64) + 16#64) + 8#64) + 16#64) (n := 112) (by simp [hl]),
    split_ptsTo_word128 ((((((p + 16#64) + 8#64) + 16#64) + 8#64) + 16#64) + 16#64) (n := 96) (by simp [hl]),
    split_ptsTo_word128 (((((((p + 16#64) + 8#64) + 16#64) + 8#64) + 16#64) + 16#64) + 16#64) (n := 80) (by simp [hl]),
    split_ptsTo_word128 ((((((((p + 16#64) + 8#64) + 16#64) + 8#64) + 16#64) + 16#64) + 16#64) + 16#64) (n := 64) (by simp [hl]),
    split_ptsTo_word128 (((((((((p + 16#64) + 8#64) + 16#64) + 8#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) (n := 48) (by simp [hl]),
    split_ptsTo_word128 ((((((((((p + 16#64) + 8#64) + 16#64) + 8#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) (n := 32) (by simp [hl]),
    split_ptsTo_word128 (((((((((((p + 16#64) + 8#64) + 16#64) + 8#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) (n := 16) (by simp [hl]),
    split_ptsTo_word128 ((((((((((((p + 16#64) + 8#64) + 16#64) + 8#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) (n := 0) (by simp [hl])]
  have hnil : (((((((((((((bs.drop 16).drop 8).drop 16).drop 8).drop 16).drop 16).drop 16).drop 16).drop 16).drop 16).drop 16).drop 16).drop 16) = [] := by
    apply List.eq_nil_of_length_eq_zero; simp [hl]
  rw [hnil, AtomSep.ptsTo_nil, sepConj_emp]; simp only [List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd]

private theorem split_ptsTo_24_tail (p : BitVec 64) {bs : List (BitVec 8)} (hl : bs.length = 336) :
    ptsTo p .full bs =
      (ptsToU128 p .full (word128OfBytesLE bs 0) ∗ ptsToU64 (p + 16#64) .full (word64OfBytesLE (bs.drop 16) 0) ∗ ptsTo (p + 24#64) .full (bs.drop 24)) := by
  rw [split_ptsTo_word128 p (n := 320) hl, split_ptsTo_word64 (p + 16#64) (n := 312) (by simp [hl])]
  simp only [List.drop_drop, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]

private theorem split_ptsTo_40_tail (p : BitVec 64) {bs : List (BitVec 8)} {n : Nat}
    (hl : bs.length = 40 + n) (hbnd : 40 + n ≤ 2 ^ 64 := by decide) :
    ptsTo p .full bs =
      (ptsToU64 p .full (word64OfBytesLE bs 0) ∗ ptsToU64 (p + 8#64) .full (word64OfBytesLE (bs.drop 8) 0) ∗
       ptsToU128 (p + 16#64) .full (word128OfBytesLE (bs.drop 16) 0) ∗ ptsToU64 (p + 32#64) .full (word64OfBytesLE (bs.drop 32) 0) ∗
       ptsTo (p + 40#64) .full (bs.drop 40)) := by
  rw [split_ptsTo_word64 p (n := 32 + n) (by omega) (by omega), split_ptsTo_word64 (p + 8#64) (n := 24 + n) (by simp [hl]; omega) (by omega),
    split_ptsTo_word128 ((p + 8#64) + 8#64) (n := 8 + n) (by simp [hl]; omega) (by omega),
    split_ptsTo_word64 (((p + 8#64) + 8#64) + 16#64) (n := n) (by simp [hl]; omega) (by omega)]
  simp only [List.drop_drop, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]

private theorem snf_spe_pack {block : BitVec 64 → Nat → SepProp} {sretPtr wVec0 vtDisp : BitVec 64}
    {rName bsVec16 pad7 : List (BitVec 8)} {rDev : BitVec 8}
    (hsret_248 : sretPtr.toNat + 248 ≤ 2 ^ 64) (hlVec16 : bsVec16.length = 16) (hpad7 : pad7.length = 7) :
    let tail16 := [rDev] ++ pad7 ++ leBytes64 vtDisp
    let bs40 := bsVec16 ++ tail16 ++ leBytes64 15#64
    let WandVec := (ptsToU64 (sretPtr + 8#64) .full wVec0 ∗ ptsTo ((sretPtr + 8#64) + 8#64) .full bsVec16) -∗ RustVecU8Own block (sretPtr + 8#64) .full rName
    bs40.length = 40 ∧ word64OfBytesLE bs40 0 = word64OfBytesLE bsVec16 0 ∧
    word64OfBytesLE (bs40.drop 8) 0 = word64OfBytesLE (bsVec16.drop 8) 0 ∧
    word128OfBytesLE (bs40.drop 16) 0 = word128OfBytesLE tail16 0 ∧ word64OfBytesLE (bs40.drop 32) 0 = 15#64 ∧
    ((ptsToU64 (sretPtr + 8#64) .full wVec0 ∗ ptsTo (sretPtr + 16#64) .full bs40) ∗ WandVec ⊢ SignalProtocolErrorAnyOwn block (sretPtr + 8#64) .full) := by
  intro tail16 bs40 WandVec
  have hlT16 : tail16.length = 16 := by simp [tail16, hpad7, leBytes64]
  have hl40 : bs40.length = 40 := by simp [bs40, hlVec16, hlT16, leBytes64]
  have hb0 : word64OfBytesLE bs40 0 = word64OfBytesLE bsVec16 0 := by
    rw [show bs40 = bsVec16 ++ (tail16 ++ leBytes64 15#64) by simp [bs40, List.append_assoc], word64OfBytesLE_append_prefix (by omega)]
  have hb8 : word64OfBytesLE (bs40.drop 8) 0 = word64OfBytesLE (bsVec16.drop 8) 0 := by
    rw [show bs40 = bsVec16 ++ (tail16 ++ leBytes64 15#64) by simp [bs40, List.append_assoc], List.drop_append_of_le_length (by omega), word64OfBytesLE_append_prefix (by simp [hlVec16])]
  have hb16 : word128OfBytesLE (bs40.drop 16) 0 = word128OfBytesLE tail16 0 := by
    have hd16 : bs40.drop 16 = tail16 ++ leBytes64 15#64 := by
      rw [show bs40 = bsVec16 ++ (tail16 ++ leBytes64 15#64) by simp [bs40, List.append_assoc], List.drop_append_of_le_length (by omega), List.drop_eq_nil_of_le (by omega), List.nil_append]
    have hle : leBytes128 (word128OfBytesLE (bs40.drop 16) 0) = leBytes128 (word128OfBytesLE tail16 0) := by
      rw [hd16, AtomSep.Pure.leBytes128_word128OfBytesLE (by simp [hlT16, leBytes64]), AtomSep.Pure.leBytes128_word128OfBytesLE (by simp [hlT16])]
      simp only [List.drop_zero, List.take_append_of_le_length (by omega : 16 ≤ tail16.length)]
    simpa only [AtomSep.Pure.word128OfBytesLE_leBytes128] using congrArg (fun x => word128OfBytesLE x 0) hle
  have hb32 : word64OfBytesLE (bs40.drop 32) 0 = 15#64 := by
    have hd32 : bs40.drop 32 = leBytes64 15#64 := by
      rw [show bs40 = (bsVec16 ++ tail16) ++ leBytes64 15#64 by simp [bs40, List.append_assoc], List.drop_append_of_le_length (by simp [hlVec16, hlT16]), List.drop_eq_nil_of_le (by simp [hlVec16, hlT16]), List.nil_append]
    rw [hd32, AtomSep.Pure.word64OfBytesLE_leBytes64]
  refine ⟨hl40, hb0, hb8, hb16, hb32, ?_⟩
  have hsplit : ptsTo (sretPtr + 16#64) .full bs40 = (ptsTo ((sretPtr + 8#64) + 8#64) .full bsVec16 ∗ ptsTo ((sretPtr + 8#64) + 24#64) .full (tail16 ++ leBytes64 15#64)) := by
    rw [show bs40 = bsVec16 ++ (tail16 ++ leBytes64 15#64) by simp [bs40, List.append_assoc]]
    have happ := ptsTo_append (addr := sretPtr + 16#64) (dq := .full) (bs1 := bsVec16) (bs2 := tail16 ++ leBytes64 15#64) (by simp [hlVec16, hlT16, leBytes64])
    rw [show BitVec.ofNat 64 bsVec16.length = 16#64 by simp [hlVec16], show sretPtr + 16#64 = (sretPtr + 8#64) + 8#64 by bv_omega,
      show ((sretPtr + 8#64) + 8#64) + 16#64 = (sretPtr + 8#64) + 24#64 by bv_omega] at happ
    rw [show sretPtr + 16#64 = (sretPtr + 8#64) + 8#64 by bv_omega]; exact happ
  rw [hsplit]
  refine Entails.trans (by dsimp only [WandVec]; sep_perm : _ ⊢ ((ptsToU64 (sretPtr + 8#64) .full wVec0 ∗ ptsTo ((sretPtr + 8#64) + 8#64) .full bsVec16) ∗ WandVec) ∗ ptsTo ((sretPtr + 8#64) + 24#64) .full (tail16 ++ leBytes64 15#64)) ?_
  exact Entails.trans (sepConj_mono_left _ (sepImp_mp_swap _ _)) (spe_sessionNotFound_some_own block (sretPtr + 8#64) rName (tail16 ++ leBytes64 15#64) (by bv_omega) (by simp [hlT16, leBytes64]))

private theorem merge_snf_tail16 (p : BitVec 64) (rDev : BitVec 8) {pad7 : List (BitVec 8)} (vtDisp : BitVec 64) (hpad7 : pad7.length = 7) :
    (ptsToU8 p .full rDev ∗ ptsTo (p + 1#64) .full pad7 ∗ ptsToU64 (p + 8#64) .full vtDisp) ⊢
      ptsToU128 p .full (word128OfBytesLE ([rDev] ++ pad7 ++ leBytes64 vtDisp) 0) := by
  have ha1 := (ptsTo_append (addr := p) (dq := .full) (bs1 := [rDev]) (bs2 := pad7) (by simp [hpad7])).symm
  have ha2 := (ptsTo_append (addr := p) (dq := .full) (bs1 := [rDev] ++ pad7) (bs2 := leBytes64 vtDisp) (by simp [hpad7, leBytes64])).symm
  rw [show ([rDev] : List (BitVec 8)).length = 1 from rfl] at ha1; rw [show ([rDev] ++ pad7).length = 8 by simp [hpad7]] at ha2
  have h16 := split_ptsTo_word128 p (bs := [rDev] ++ pad7 ++ leBytes64 vtDisp) (n := 0) (by simp [hpad7, leBytes64])
  rw [show ([rDev] ++ pad7 ++ leBytes64 vtDisp).drop 16 = [] by apply List.eq_nil_of_length_eq_zero; simp [hpad7, leBytes64], AtomSep.ptsTo_nil, sepConj_emp] at h16
  exact Entails.of_eq (by dsimp only [ptsToU8, ptsToU64]; rw [← sepConj_assoc, ha1, ha2, h16])

private theorem pack_empty_prev_vec {block : BitVec 64 → Nat → SepProp} {p prevBuf : BitVec 64} {prevCap : Nat}
    (hp24 : p.toNat + 24 ≤ 2 ^ 64) (hpv63 : prevCap < 2 ^ 63) (hpv24 : 24 * prevCap < 2 ^ 63) (hpvNe : prevBuf ≠ 0#64) (hpvAl : prevBuf.toNat % 8 = 0) (hpvBnd : prevBuf.toNat + 24 * prevCap ≤ 2 ^ 64) :
    (ptsToU64 p .full (BitVec.ofNat 64 prevCap) ∗ ptsToU64 (p + 8#64) .full prevBuf ∗ ptsToU64 (p + 16#64) .full 0#64 ∗ if prevCap = 0 then emp else ptsToUninit prevBuf (24 * prevCap) ∗ block prevBuf (24 * prevCap)) ⊢ RustVecVecU8Own block p .full [] := by
  let nilV : List (List (BitVec 8)) := []
  have hpv_if : (if prevCap = 0 then emp else RustVecU8SliceOwn block prevBuf .full nilV ∗ (if Dfrac.full = .full then ptsToUninit (prevBuf + BitVec.ofNat 64 (24 * nilV.length)) (24 * (prevCap - nilV.length)) ∗ block prevBuf (24 * prevCap) else emp)) =
      (if prevCap = 0 then emp else ptsToUninit prevBuf (24 * prevCap) ∗ block prevBuf (24 * prevCap)) := by split <;> simp [nilV, RustVecU8SliceOwn, emp_sepConj]
  dsimp only [RustVecVecU8Own]; refine Entails.trans ?_ (sepExists_intro _ prevCap); refine Entails.trans ?_ (sepExists_intro _ prevBuf)
  rw [pure_eq_emp ⟨hp24, Nat.zero_le _, hpv63, hpv24, hpvNe, hpvAl, hpvBnd⟩, emp_sepConj, hpv_if, show BitVec.ofNat 64 nilV.length = 0#64 from rfl]; sep_perm

private theorem enc_pa_bounds {callP sessPollP pollP otrP hrmP pa paL mc : Nat}
    (h1 : 48000000 + 6 * callP + otrP + 2 * sessPollP + 2 * pollP ≤ hrmP) (hpa_in : hrmP ≤ pa) (hpc : mc ≤ 1081344 + 24) (hpaL : pa - mc - sessPollP ≤ paL) :
    1093620 ≤ paL ∧ (∀ p, paL - 1093620 ≤ p → pa - hrmP ≤ p) ∧ 6630000 + 2 * callP + sessPollP + 2 * pollP + otrP ≤ paL ∧ pa - hrmP ≤ paL - (6630000 + 2 * callP + sessPollP + 2 * pollP + otrP) := by
  have hmp : mc + sessPollP ≤ pa := by clear hpaL; omega
  have heq : (pa - hrmP) + hrmP = (pa - (mc + sessPollP)) + (mc + sessPollP) := (Nat.sub_add_cancel hpa_in).trans (Nat.sub_add_cancel hmp).symm
  rw [Nat.sub_sub] at hpaL; generalize pa - hrmP = q at heq ⊢; generalize pa - (mc + sessPollP) = d at heq hpaL
  refine ⟨by omega, fun p hp => ?_, by omega, Nat.le_sub_of_add_le (by omega)⟩
  have hp' := Nat.le_add_of_sub_le hp; clear hp; omega

private theorem enc_sa_bounds {callS sessPollS pollS otrS hrmS sa saL ms : Nat}
    (h1 : 18000 + 6 * callS + otrS + 2 * sessPollS + 2 * pollS ≤ hrmS) (hsa_in : hrmS ≤ sa) (hsc : ms ≤ 64) (hsaL : sa - ms - sessPollS ≤ saL) :
    64 ≤ saL ∧ (∀ s, saL - 64 ≤ s → sa - hrmS ≤ s) ∧ 384 + 2 * callS + sessPollS + 2 * pollS + otrS ≤ saL ∧ sa - hrmS ≤ saL - (384 + 2 * callS + sessPollS + 2 * pollS + otrS) := by
  have hmp : ms + sessPollS ≤ sa := by clear hsaL; omega
  have heq : (sa - hrmS) + hrmS = (sa - (ms + sessPollS)) + (ms + sessPollS) := (Nat.sub_add_cancel hsa_in).trans (Nat.sub_add_cancel hmp).symm
  rw [Nat.sub_sub] at hsaL; generalize sa - hrmS = q at heq ⊢; generalize sa - (ms + sessPollS) = d at heq hsaL
  refine ⟨by omega, fun s hs => ?_, by omega, Nat.le_sub_of_add_le (by omega)⟩
  have hs' := Nat.le_add_of_sub_le hs; clear hs; omega

/-! ## 1. `unacknowledged_pre_key_message_items` & `remote_identity_key` (`+0x2cc..exit`) -/

section EncryptAssembly

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
  {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
  {abortPre Frame Out : SepProp}

set_option maxHeartbeats 400000 in
private theorem encrypt_unack_dispatch_348 {rb0 rb : MachineRegs} {rem pa sa paOrig saOrig : Nat}
    {sretPtr ptPtr remotePtr localPtr sessPtr idPtr nextPtr futPtr0 futVt0 wakerVt : BitVec 64}
    {dqPt dqR dqL dqFs dqTape : Dfrac} {entries : FsPath → Option FsEntry}
    {ptext rName lName : List (BitVec 8)} {rDev lDev : BitVec 8}
    {chIdOwn chIdPeers chSess : DirChanges} {tape : List (BitVec 8)}
    {sd : ProtoSessionData} {otr : OutgoingTripleRatchet (List (BitVec 8))} {remoteIk : IdentityKey}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hproto : CliExtProtocol onExit pl ctx m F K pops abortPre) (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3040 ≤ rb0.sp.toNat)
    (hrem : 256 + m.mallocStackNeed + m.freeStackNeed + pops.callStack + sops.pollStack + sops.otrStack ≤ rem)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_248 : sretPtr.toNat + 248 ≤ 2 ^ 64)
    (hrem_ne : remotePtr ≠ 0#64) (hrem_al : remotePtr.toNat % 8 = 0) (hloc_ne : localPtr ≠ 0#64) (hid_80 : idPtr.toNat + 80 ≤ 2 ^ 64)
    (hpt_lt : ptext.length < 2 ^ 30) (hpqr_le : otr.pqrState.length ≤ 300000)
    (hrName_le : rName.length ≤ 8180) (hlName_le : lName.length ≤ 8180)
    (hval_id : DirValidRead entries identitiesDirBytes chIdPeers rName)
    (hch_peers : chIdPeers.length ≤ 64) (hch_sess : chSess.length ≤ 64)
    (hppk_ts : ∀ p, sd.pendingPreKey = some p → p.timestamp.toNat < 2 ^ 63)
    (hotr_post : ∀ serAddrs sm otr',
      sops.otrEncryptEval F K otr ptext serAddrs (coinsTapePad tape) = .ok (sm, otr') →
      sops.sessSerBounded [] (some (applyOtrProto otr' sd)) ∧
      ∀ opkId kpkId tvSec tvNsec bk kyberCtOpt spkId,
        pops.unackEval sd = some (some (opkId, kpkId, tvSec, tvNsec, bk, kyberCtOpt, spkId)) →
        (∀ a, serAddrs = some a → a.length ≤ 64) →
        PksmNewBounded (match kpkId, kyberCtOpt with | some id, some bs => some ⟨id, bs⟩ | _, _ => none) sm)
    (hsendPre_none : pops.unackEval sd = some none →
      sops.otrSendPre otr ptext none (coinsTapePad tape))
    (hsendPre_some : (∃ opkId kpkId tvSec tvNsec bk kyberCtOpt spkId,
        pops.unackEval sd = some (some (opkId, kpkId, tvSec, tvNsec, bk, kyberCtOpt, spkId))) →
      sops.otrSendPre otr ptext
        (serializeProtocolAddresses uuidTryParse lName (lDev.zeroExtend 32) rName (rDev.zeroExtend 32))
        (coinsTapePad tape))
    (hpan_dom : sops.otrPqrValid otr.pqrState ∧ (otr.senderChainKey.index = BitVec.allOnes 32 →
      sendPanicsB (spqrDeps F K) (spqrHkdfWith F) otr.pqrState (coinsTapePad tape) = true ∨
      ((spqrV1 F K).send otr.pqrState (coinsTapePad tape)).isSome = true) ∧
      (pops.allowSampleNttExcuse ∨ sops.spqrSendTerminates otr.pqrState (coinsTapePad tape)))
    (hunack_dom : ∀ opkId kpkId tvSec tvNsec bk kyberCtOpt spkId,
      pops.unackEval sd = some (some (opkId, kpkId, tvSec, tvNsec, bk, kyberCtOpt, spkId)) →
      0 ≤ tvSec.toInt ∧ tvSec.toInt + 2592000 < 2 ^ 63 ∧ tvNsec.toNat < 1000000000 ∧ (∀ bs, kyberCtOpt = some bs → bs.length ≤ 65536))
    (hpa : 6630000 + pops.callPhys + sops.sessPollPhys + 2 * sops.pollPhys + sops.otrPhys ptext.length ≤ pa)
    (hsa : 384 + pops.callSlots + sops.sessPollSlots + 2 * sops.pollSlots + sops.otrSlots ptext.length ≤ sa)
    (hpa_orig : paOrig ≤ pa - (6630000 + pops.callPhys + sops.sessPollPhys + 2 * sops.pollPhys + sops.otrPhys ptext.length))
    (hsa_orig : saOrig ≤ sa - (384 + pops.callSlots + sops.sessPollSlots + 2 * sops.pollSlots + sops.otrSlots ptext.length))
    (hsp : rb.sp = rb0.sp - 3040#64) (hx0 : rb.x0 = (rb0.sp - 3040#64) + 0x128#64) (hx8 : rb.x8 = (rb0.sp - 3040#64) + 0x580#64)
    (hx19 : rb.x19 = sretPtr) (hx20 : rb.x20 = (rb0.sp - 3040#64) + 0x58#64) (hx22 : rb.x22 = (rb0.sp - 3040#64) + 0x8b8#64)
    (hx23 : rb.x23 = (rb0.sp - 3040#64) + 0x58#64) (hx25 : rb.x25 = (rb0.sp - 3040#64) + 0x580#64)
    (hx26 : rb.x26 = (rb0.sp - 3040#64) + 0x9d0#64) (hx27 : rb.x27 = (rb0.sp - 3040#64) + 0xc0#64)
    (hx28 : rb.x28 = (rb0.sp - 3040#64) + 0x4a0#64) (hx29 : rb.x29 = (rb0.sp - 3040#64) + 0xb80#64) (hsimd : SimdCsEq rb0 rb)
    (hwand : (ratchetEncFromUnack F K pops sops entries ptext rName rDev lName lDev chIdOwn chIdPeers chSess tape sd otr remoteIk).isPanic = false →
      EncryptEvalHwand m paOrig saOrig sretPtr ptPtr remotePtr localPtr sessPtr idPtr dqPt dqR dqL dqFs dqTape entries ptext rName lName rDev lDev Frame Out
      (ratchetEncFromUnack F K pops sops entries ptext rName rDev lName lDev chIdOwn chIdPeers chSess tape sd otr remoteIk)) :
    let spF := rb0.sp - 3040#64
    let ev := ratchetEncFromUnack F K pops sops entries ptext rName rDev lName lDev chIdOwn chIdPeers chSess tape sd otr remoteIk
    Reaches onExit (pl.atomAddr encryptAtom.id + 0x348#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 248 ∗ ptsToUninit spF 0x50 ∗
        ptsToU64 (spF + 0x50#64) .full (spF + 0x128#64) ∗ EncryptLocals pl spF ptPtr (BitVec.ofNat 64 ptext.length) remotePtr localPtr sessPtr idPtr ∗
        RustVecVecU8Own m.Block (spF + 0x110#64) .full [] ∗ SessionStructureOwn m.Block (spF + 0x128#64) .full (pops.otrSessionAfter sd) ∗
        ptsToU64 (spF + 0x280#64) .full (spF + 0x128#64) ∗ OutgoingTripleRatchetOwn m.Block (spF + 0x288#64) .full otr ∗
        IdentityKeyAt (spF + 0x350#64) .full remoteIk ∗ ptsToUninit (spF + 0x370#64) 248 ∗
        EncryptPollSlots spF 1#8 futPtr0 futVt0 wakerVt ∗ ptsToUninit (spF + 0x4a0#64) 216 ∗
        ptsToUninit (spF + 0x578#64) 8 ∗ ptsToUninit (spF + 0x580#64) 0x600 ∗
        SavedRegs96 (spF + 0xb80#64) rb0 ∗ ptsTo ptPtr dqPt ptext ∗
        CliAddressOwn m.Block remotePtr dqR rName rDev ∗ CliAddressOwn m.Block localPtr dqL lName lDev ∗
        StoresDirSep m idPtr sessPtr chIdOwn chIdPeers chSess ∗ CoinsState pl dqTape nextPtr tape ∗
        CliHwStorageInv pl ∗ m.Heap pa sa ∗ (if ev.isPanic then abortPre else fsEntries dqFs entries) ∗ Frame)
      (EncryptExitPost rb0 rem Out) := by
  have hcode := ctx_encrypt_code hctx; have hven := hpl.no_veneers encryptAtom.id 0x348
  have _ := hcode; have _ := hven; have _ := hlName_le; intro spF ev
  have ⟨hreg_eq, hunack_eq, hppk_eq⟩ := otrSessionAfter_props hproto sd
  have hppk_ts' : ∀ p, (pops.otrSessionAfter sd).pendingPreKey = some p → p.timestamp.toNat < 2 ^ 63 := hppk_eq ▸ hppk_ts
  have hs580_al : ((rb0.sp - 3040#64) + 0x580#64).toNat % 8 = 0 := by clear * - hsp0 hf_le; bv_omega
  have _ := hppk_ts'; have _ := hs580_al
  split_seg (spF + 0x580#64) [0x58, 0x5a8]
  have hr : rb = { rb with
      sp := spF, x0 := spF + 0x128#64, x8 := spF + 0x580#64, x19 := sretPtr, x20 := spF + 0x58#64,
      x22 := spF + 0x8b8#64, x23 := spF + 0x58#64, x25 := spF + 0x580#64, x26 := spF + 0x9d0#64, x27 := spF + 0xc0#64, x28 := spF + 0x4a0#64, x29 := spF + 0xb80#64 } := by
    cases rb; simp_all only [spF]
  rw [hr]
  cases hun : pops.unackEval sd with
  | none =>
    have hev_p : ev.isPanic = false := by dsimp only [ev, ratchetEncFromUnack]; rw [hun]; rfl
    have hwand := hwand hev_p
    dsimp only [ratchetEncFromUnack] at hwand; rw [hun] at hwand; dsimp only [EncryptEvalHwand] at hwand
    rw [hev_p]; simp only [Bool.false_eq_true, ↓reduceIte]; dsimp only [spF]
    sym_call (hproto.session_state_unack_items_ok ((rb0.sp - 3040#64) + 0x580#64) ((rb0.sp - 3040#64) + 0x128#64) .full (pops.otrSessionAfter sd))
    have hcs := ‹CalleeSavedPreserved _ _›; sym_bind_regs r34c; rw [hunack_eq, hun]; dsimp only
    exact Reaches.mono_pre (by sep_frame)
      (encrypt_unack_none_branch (rb0 := rb0) (rb := r34c) (rem := rem) (pa := pa) (sa := sa)
        (ptPtr := ptPtr) (ptLen := BitVec.ofNat 64 ptext.length) (remotePtr := remotePtr) (localPtr := localPtr)
        (sessPtr := sessPtr) (idPtr := idPtr) (futPtr0 := futPtr0) (futVt0 := futVt0) (wakerVt := wakerVt)
        (sdCur := pops.otrSessionAfter sd) (otr := otr) (remoteIk := remoteIk)
        (Frame := ptsTo ptPtr dqPt ptext ∗ CliAddressOwn m.Block remotePtr dqR rName rDev ∗ CliAddressOwn m.Block localPtr dqL lName lDev ∗
          StoresDirSep m idPtr sessPtr chIdOwn chIdPeers chSess ∗ CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗ fsEntries dqFs entries ∗ Frame)
        hpl hctx hs.runtimeCtx hm hsp0 hf_le (by omega) hsret_al hsret_248 rfl rfl rfl rfl
        (by dsimp only [SimdCsEq, r34c]; exact simdCsEq_trans_cs hsimd hcs ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
        (Entails.trans (by dsimp only [StoresDirSep]; sep_perm) (hwand pa sa chIdOwn chIdPeers chSess nextPtr tape (by omega) (by omega))))
  | some opt =>
    cases opt with
    | none =>
      have hev_p := isPanic_unack_some_none F K pops sops entries ptext rName rDev lName lDev chIdOwn chIdPeers chSess tape sd otr remoteIk hun
      have hwand' : (otr.senderChainKey.index == BitVec.allOnes 32 || sendPanicsB (spqrDeps F K) (spqrHkdfWith F) otr.pqrState (coinsTapePad tape)) = false →
          EncryptEvalHwand m paOrig saOrig sretPtr ptPtr remotePtr localPtr sessPtr idPtr dqPt dqR dqL dqFs dqTape entries ptext rName lName rDev lDev Frame Out
          (if otr.senderChainKey.index == BitVec.allOnes 32 || sendPanicsB (spqrDeps F K) (spqrHkdfWith F) otr.pqrState (coinsTapePad tape) then .panic
           else match sops.otrEncryptEval F K otr ptext none (coinsTapePad tape) with | .error _ => .err | .ok (sm, otr') => ratchetEncFinish sops entries rName rDev chIdOwn chIdPeers chSess [] sd (.signal sm sm.addresses) remoteIk otr') := by
        intro hp; have hw := hwand (hev_p.trans hp); dsimp only [ratchetEncFromUnack] at hw; rw [hun] at hw; exact hw
      dsimp only [ev]; rw [hev_p]; dsimp only [spF]
      sym_call (hproto.session_state_unack_items_ok ((rb0.sp - 3040#64) + 0x580#64) ((rb0.sp - 3040#64) + 0x128#64) .full (pops.otrSessionAfter sd))
      have hcs := ‹CalleeSavedPreserved _ _›; sym_bind_regs r34c; rw [hunack_eq, hun]; dsimp only
      exact Reaches.mono_pre (by sep_frame)
        (encrypt_unack_some_none_branch (rb0 := rb0) (rb := r34c) (rem := rem) (pa := pa) (sa := sa) (paOrig := paOrig) (saOrig := saOrig)
          (sretPtr := sretPtr) (ptPtr := ptPtr) (remotePtr := remotePtr) (localPtr := localPtr) (sessPtr := sessPtr) (idPtr := idPtr)
          (nextPtr := nextPtr) (futPtr0 := futPtr0) (futVt0 := futVt0) (wakerVt := wakerVt)
          (sd := sd) (otr := otr) (remoteIk := remoteIk) (Frame := Frame)
          hpl hctx hm hproto hs hsp0 hf_le (by omega) hsret_al hsret_248 hrem_ne hrem_al hid_80 hpt_lt hpqr_le hrName_le
          hval_id hch_peers hch_sess (fun sm otr' h => (hotr_post none sm otr' h).1) (hsendPre_none hun) hpan_dom (by omega) (by omega) (by omega) (by omega)
          rfl rfl rfl rfl rfl rfl rfl rfl rfl
          (by dsimp only [SimdCsEq, r34c]; exact simdCsEq_trans_cs hsimd hcs ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) hwand')
    | some items =>
      rcases items with ⟨opkId, kpkId, tvSec, tvNsec, bk, kyberCtOpt, spkId⟩
      obtain ⟨htv0, htv_lt, htv_ns, hct_le⟩ := hunack_dom opkId kpkId tvSec tvNsec bk kyberCtOpt spkId hun
      have hslt := (add_2592000_pos htv0 htv_lt).1
      have hev_p := isPanic_unack_prekey F K pops sops entries ptext rName rDev lName lDev chIdOwn chIdPeers chSess tape sd otr remoteIk hun hslt
      dsimp only [ev]; rw [hev_p]
      have hwand_raw : (otr.senderChainKey.index == BitVec.allOnes 32 || sendPanicsB (spqrDeps F K) (spqrHkdfWith F) otr.pqrState (coinsTapePad tape)) = false →
          EncryptEvalHwand m paOrig saOrig sretPtr ptPtr remotePtr localPtr sessPtr idPtr dqPt dqR dqL dqFs dqTape entries ptext rName lName rDev lDev Frame Out
          (ratchetEncFromUnack F K pops sops entries ptext rName rDev lName lDev chIdOwn chIdPeers chSess tape sd otr remoteIk) :=
        fun hp => hwand (hev_p.trans hp)
      refine reaches_apply_sub (split_sessionStructure_localReg m.Block (spF + 0x128#64) (pops.otrSessionAfter sd)) (by sep_frame; exact Entails.rfl) ?_
      rw [hreg_eq, add_off spF 0x128#64 0x154#64 0x27c#64]; dsimp only [spF]
      sym_call (hproto.session_state_unack_items_ok ((rb0.sp - 3040#64) + 0x580#64) ((rb0.sp - 3040#64) + 0x128#64) (.own Qp.half) (pops.otrSessionAfter sd))
      have hcs := ‹CalleeSavedPreserved _ _›; sym_bind_regs r34c; rw [hunack_eq, hun]
      let p0 := rb0.sp - 3040#64
      have hsimd_c : SimdCsEq rb0 r34c := by dsimp only [SimdCsEq, r34c]; exact simdCsEq_trans_cs hsimd hcs ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      have hpost_8cc : ∀ (rb8 : MachineRegs) (wOpkId : BitVec 32) (pa1 sa1 : Nat),
          pa - 1200000 ≤ pa1 → sa - 64 ≤ sa1 → (∀ id, opkId = some id → wOpkId = id) →
          rb8.sp = p0 → rb8.x19 = sretPtr → rb8.x20 = p0 + 0x58#64 → rb8.x22 = p0 + 0x8b8#64 →
          rb8.x24 = (if opkId.isSome then 1#64 else 0#64) → rb8.x25 = p0 + 0x580#64 → rb8.x26 = p0 + 0x9d0#64 →
          rb8.x27 = p0 + 0xc0#64 → rb8.x28 = p0 + 0x4a0#64 → rb8.x29 = p0 + 0xb80#64 → SimdCsEq rb0 rb8 →
          Reaches onExit (pl.atomAddr encryptAtom.id + 0x8cc#64)
            (ctx ∗ regsOwn rb8 ∗ StackBelow p0 rem ∗ ptsToUninit sretPtr 248 ∗ ptsToUninit p0 0x14 ∗
              ptsToU32 (p0 + 0x14#64) .full sd.localRegistrationId ∗ ptsToUninit (p0 + 0x18#64) 0x0c ∗
              ptsToU32 (p0 + 0x24#64) .full spkId ∗ ptsToUninit (p0 + 0x28#64) 0x0c ∗
              ptsToU32 (p0 + 0x34#64) .full wOpkId ∗ ptsToU64 (p0 + 0x38#64) .full (p0 + 0x288#64) ∗
              ptsToU64 (p0 + 0x40#64) .full (p0 + 0x350#64) ∗ ptsToU64 (p0 + 0x48#64) .full (p0 + 0xc0#64) ∗
              ptsToU64 (p0 + 0x50#64) .full (p0 + 0x128#64) ∗ EncryptLocals pl p0 ptPtr (BitVec.ofNat 64 ptext.length) remotePtr localPtr sessPtr idPtr ∗
              RustVecVecU8Own m.Block (p0 + 0x110#64) .full [] ∗ SessionStructureOwn m.Block (p0 + 0x128#64) .full (pops.otrSessionAfter sd) ∗
              ptsToU64 (p0 + 0x280#64) .full (p0 + 0x128#64) ∗ OutgoingTripleRatchetOwn m.Block (p0 + 0x288#64) .full otr ∗
              IdentityKeyAt (p0 + 0x350#64) .full remoteIk ∗ ptsToUninit (p0 + 0x370#64) 248 ∗
              EncryptPollSlots p0 1#8 futPtr0 futVt0 wakerVt ∗ ptsToUninit (p0 + 0x4a0#64) 216 ∗ ptsToUninit (p0 + 0x578#64) 8 ∗
              ptsToUninit (p0 + 0x580#64) 0x320 ∗
              ExtDepsTypes.OptKyberPayloadOwn m.Block (p0 + 0x8a0#64) .full (match (generalizing := false) kpkId, kyberCtOpt with | some id, some bs => some ⟨id, bs⟩ | _, _ => none) ∗
              ptsToUninit (p0 + 0x8b8#64) 0x1fc ∗ PublicKeyAt (p0 + 0xab4#64) .full bk ∗ ptsToUninit (p0 + 0xad4#64) 0xac ∗
              SavedRegs96 (p0 + 0xb80#64) rb0 ∗ m.Heap pa1 sa1 ∗
              (ptsTo ptPtr dqPt ptext ∗ CliAddressOwn m.Block remotePtr dqR rName rDev ∗ CliAddressOwn m.Block localPtr dqL lName lDev ∗
                StoresDirSep m idPtr sessPtr chIdOwn chIdPeers chSess ∗ CoinsState pl dqTape nextPtr tape ∗
                CliHwStorageInv pl ∗ (if (otr.senderChainKey.index == BitVec.allOnes 32 || sendPanicsB (spqrDeps F K) (spqrHkdfWith F) otr.pqrState (coinsTapePad tape)) then abortPre else fsEntries dqFs entries) ∗ Frame))
            (EncryptExitPost rb0 rem Out) := by
        intro rb8 wOpkId pa1 sa1 hpa1 hsa1 hwOpkId fsp fx19 fx20 fx22 fx24 fx25 fx26 _ fx28 fx29 fsimd
        exact Reaches.mono_pre (by dsimp only [p0]; sep_frame)
          (encrypt_prekey_from_8cc (rb0 := rb0) (rb := rb8) (rem := rem) (pa1 := pa1) (sa1 := sa1) (paOrig := paOrig) (saOrig := saOrig)
            (nextPtr := nextPtr) (futPtr0 := futPtr0) (futVt0 := futVt0) (wakerVt := wakerVt) (sd := sd) (otr := otr) (remoteIk := remoteIk)
            (opkId := opkId) (spkId := spkId) (wOpkId := wOpkId)
            (kyberOpt := match (generalizing := false) kpkId, kyberCtOpt with | some id, some bs => some ⟨id, bs⟩ | _, _ => none) (bk := bk) (Frame := Frame)
            hpl hctx hm hproto hs hsp0 hf_le (by omega) hsret_al hsret_248 hrem_ne hrem_al hloc_ne hid_80 hpt_lt hpqr_le hrName_le
            hval_id hch_peers hch_sess
            (fun sm otr' h => by have ⟨hser, hpk⟩ := hotr_post _ sm otr' h; exact ⟨hpk opkId kpkId tvSec tvNsec bk kyberCtOpt spkId hun (serializeProtocolAddresses_len_le_64 _ _ _ _ _), hser⟩)
            (hsendPre_some ⟨opkId, kpkId, tvSec, tvNsec, bk, kyberCtOpt, spkId, hun⟩)
            hwOpkId hpan_dom (by omega) (by omega) (by omega) (by omega) fsp fx19 fx20 fx22 fx24 fx25 fx26 fx28 fx29 fsimd
            fun hp => by
              have hw := hwand_raw hp; dsimp only [ratchetEncFromUnack] at hw; rw [hun] at hw; dsimp only at hw
              rw [hslt] at hw; simp only [Bool.false_eq_true, ↓reduceIte] at hw; rw [hp] at hw ⊢; exact hw)
      cases kyberCtOpt with
      | none =>
        dsimp only
        have hct_n : SessionStructureOwn m.Block (p0 + 0x128#64) (.own Qp.half) (pops.otrSessionAfter sd) ⊢
            emp ∗ (emp -∗ SessionStructureOwn m.Block (p0 + 0x128#64) (.own Qp.half) (pops.otrSessionAfter sd)) :=
          Entails.trans (Entails.of_eq (emp_sepConj _).symm) (sepConj_mono_right _ (sepImp_intro (Entails.of_eq (sepConj_emp _))))
        refine reaches_apply_sub hct_n (by dsimp only [p0]; sep_frame; exact Entails.rfl) ?_
        refine Reaches.mono_pre (by dsimp only [p0]; sep_frame; exact Entails.rfl)
          (encrypt_prekey_prep_to_8cc (rb0 := rb0) (rb := r34c) (rem := rem) (pa := pa) (sa := sa)
            (sretPtr := sretPtr) (ptPtr := ptPtr) (ptLen := BitVec.ofNat 64 ptext.length) (remotePtr := remotePtr) (localPtr := localPtr)
            (sessPtr := sessPtr) (idPtr := idPtr) (futPtr0 := futPtr0) (futVt0 := futVt0) (wakerVt := wakerVt) (dqCt := .full)
            (sd := sd) (otr := otr) (remoteIk := remoteIk) (opkId := opkId) (kpkId := kpkId) (tvSec := tvSec) (tvNsec := tvNsec)
            (bk := bk) (kyberCtOpt := none) (ctSlice := none) (spkId := spkId) (SliceBorrow := emp)
            hpl hctx hm hproto hs hsp0 hf_le (by omega) htv0 htv_lt htv_ns hct_le ⟨rfl, rfl⟩ (by omega) (by omega)
            rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hsimd_c fun rb8 wOpkId pa1 sa1 hpa1 hsa1 hw fsp f19 f20 f22 f24 f25 f26 f27 f28 f29 fs =>
              Reaches.mono_pre (by dsimp only [p0]; cases kpkId <;> dsimp only <;> sep_cancel) (hpost_8cc rb8 wOpkId pa1 sa1 hpa1 hsa1 hw fsp f19 f20 f22 f24 f25 f26 f27 f28 f29 fs))
      | some ctBs =>
        dsimp only; sym_open_inv as ⟨ctPtr, dqCt, restore⟩
        have hct_s : restore ∗ ((ptsTo ctPtr dqCt ctBs ∗ restore) -∗ SessionStructureOwn m.Block (p0 + 0x128#64) (.own Qp.half) (pops.otrSessionAfter sd)) ⊢
            (ptsTo ctPtr dqCt ctBs -∗ SessionStructureOwn m.Block (p0 + 0x128#64) (.own Qp.half) (pops.otrSessionAfter sd)) :=
          sepImp_intro (Entails.trans (by sep_perm) (sepImp_mp (ptsTo ctPtr dqCt ctBs ∗ restore) _))
        refine reaches_apply_sub hct_s (by dsimp only [p0]; sep_frame; exact Entails.rfl) ?_
        refine Reaches.mono_pre (by dsimp only [p0]; sep_frame; exact Entails.rfl)
          (encrypt_prekey_prep_to_8cc (rb0 := rb0) (rb := r34c) (rem := rem) (pa := pa) (sa := sa)
            (sretPtr := sretPtr) (ptPtr := ptPtr) (ptLen := BitVec.ofNat 64 ptext.length) (remotePtr := remotePtr) (localPtr := localPtr)
            (sessPtr := sessPtr) (idPtr := idPtr) (futPtr0 := futPtr0) (futVt0 := futVt0) (wakerVt := wakerVt) (dqCt := dqCt)
            (sd := sd) (otr := otr) (remoteIk := remoteIk) (opkId := opkId) (kpkId := kpkId) (tvSec := tvSec) (tvNsec := tvNsec)
            (bk := bk) (kyberCtOpt := some ctBs) (ctSlice := some (ctPtr, ctBs)) (spkId := spkId) (SliceBorrow := ptsTo ctPtr dqCt ctBs)
            hpl hctx hm hproto hs hsp0 hf_le (by omega) htv0 htv_lt htv_ns hct_le ⟨ctPtr, rfl, rfl⟩ (by omega) (by omega)
            rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hsimd_c fun rb8 wOpkId pa1 sa1 hpa1 hsa1 hw fsp f19 f20 f22 f24 f25 f26 f27 f28 f29 fs =>
              Reaches.mono_pre (by dsimp only [p0]; cases kpkId <;> dsimp only <;> sep_cancel) (hpost_8cc rb8 wOpkId pa1 sa1 hpa1 hsa1 hw fsp f19 f20 f22 f24 f25 f26 f27 f28 f29 fs))

set_option maxHeartbeats 400000 in
private theorem encrypt_remote_ik_from_2cc {rb0 rb : MachineRegs} {rem pa sa paOrig saOrig : Nat}
    {sretPtr ptPtr remotePtr localPtr sessPtr idPtr nextPtr futPtr0 futVt0 wakerVt : BitVec 64}
    {dqPt dqR dqL dqFs dqTape : Dfrac} {entries : FsPath → Option FsEntry}
    {ptext rName lName : List (BitVec 8)} {rDev lDev : BitVec 8}
    {chIdOwn chIdPeers chSess : DirChanges} {tape : List (BitVec 8)}
    {sd : ProtoSessionData} {otr : OutgoingTripleRatchet (List (BitVec 8))}
    {evTop : HrmEval (CiphertextMessageVal × DirChanges × DirChanges × DirChanges)}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hproto : CliExtProtocol onExit pl ctx m F K pops abortPre) (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3040 ≤ rb0.sp.toNat)
    (hrem : 256 + m.mallocStackNeed + m.freeStackNeed + pops.callStack + sops.pollStack + sops.otrStack ≤ rem)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_248 : sretPtr.toNat + 248 ≤ 2 ^ 64)
    (hrem_ne : remotePtr ≠ 0#64) (hrem_al : remotePtr.toNat % 8 = 0) (hloc_ne : localPtr ≠ 0#64) (hid_80 : idPtr.toNat + 80 ≤ 2 ^ 64)
    (hpt_lt : ptext.length < 2 ^ 30) (hpqr_le : otr.pqrState.length ≤ 300000)
    (hrName_le : rName.length ≤ 8180) (hlName_le : lName.length ≤ 8180)
    (hval_id : DirValidRead entries identitiesDirBytes chIdPeers rName)
    (hch_peers : chIdPeers.length ≤ 64) (hch_sess : chSess.length ≤ 64)
    (hrik_lt : sd.remoteIdentityPublic.length < 2 ^ 63) (hrik_ne : ¬ sd.remoteIdentityPublic.isEmpty)
    (hppk_ts : ∀ p, sd.pendingPreKey = some p → p.timestamp.toNat < 2 ^ 63)
    (hotr_post : ∀ serAddrs sm otr',
      sops.otrEncryptEval F K otr ptext serAddrs (coinsTapePad tape) = .ok (sm, otr') →
      sops.sessSerBounded [] (some (applyOtrProto otr' sd)) ∧
      ∀ opkId kpkId tvSec tvNsec bk kyberCtOpt spkId,
        pops.unackEval sd = some (some (opkId, kpkId, tvSec, tvNsec, bk, kyberCtOpt, spkId)) →
        (∀ a, serAddrs = some a → a.length ≤ 64) →
        PksmNewBounded (match kpkId, kyberCtOpt with | some id, some bs => some ⟨id, bs⟩ | _, _ => none) sm)
    (hsendPre_none : pops.unackEval sd = some none →
      sops.otrSendPre otr ptext none (coinsTapePad tape))
    (hsendPre_some : (∃ opkId kpkId tvSec tvNsec bk kyberCtOpt spkId,
        pops.unackEval sd = some (some (opkId, kpkId, tvSec, tvNsec, bk, kyberCtOpt, spkId))) →
      sops.otrSendPre otr ptext
        (serializeProtocolAddresses uuidTryParse lName (lDev.zeroExtend 32) rName (rDev.zeroExtend 32))
        (coinsTapePad tape))
    (hpan_dom : sops.otrPqrValid otr.pqrState ∧ (otr.senderChainKey.index = BitVec.allOnes 32 →
      sendPanicsB (spqrDeps F K) (spqrHkdfWith F) otr.pqrState (coinsTapePad tape) = true ∨
      ((spqrV1 F K).send otr.pqrState (coinsTapePad tape)).isSome = true) ∧
      (pops.allowSampleNttExcuse ∨ sops.spqrSendTerminates otr.pqrState (coinsTapePad tape)))
    (hunack_dom : ∀ opkId kpkId tvSec tvNsec bk kyberCtOpt spkId,
      pops.unackEval sd = some (some (opkId, kpkId, tvSec, tvNsec, bk, kyberCtOpt, spkId)) →
      0 ≤ tvSec.toInt ∧ tvSec.toInt + 2592000 < 2 ^ 63 ∧ tvNsec.toNat < 1000000000 ∧ (∀ bs, kyberCtOpt = some bs → bs.length ≤ 65536))
    (hev_eq : evTop = match decodeIdentityKey sd.remoteIdentityPublic with
      | .error _ => .err
      | .ok remoteIk => ratchetEncFromUnack F K pops sops entries ptext rName rDev lName lDev chIdOwn chIdPeers chSess tape sd otr remoteIk)
    (hpa : 6630000 + pops.callPhys + sops.sessPollPhys + 2 * sops.pollPhys + sops.otrPhys ptext.length ≤ pa)
    (hsa : 384 + pops.callSlots + sops.sessPollSlots + 2 * sops.pollSlots + sops.otrSlots ptext.length ≤ sa)
    (hpa_orig : paOrig ≤ pa - (6630000 + pops.callPhys + sops.sessPollPhys + 2 * sops.pollPhys + sops.otrPhys ptext.length))
    (hsa_orig : saOrig ≤ sa - (384 + pops.callSlots + sops.sessPollSlots + 2 * sops.pollSlots + sops.otrSlots ptext.length))
    (hsp : rb.sp = rb0.sp - 3040#64) (hx0 : rb.x0 = (rb0.sp - 3040#64) + 0x128#64) (hx8 : rb.x8 = (rb0.sp - 3040#64) + 0x580#64)
    (hx19 : rb.x19 = sretPtr) (hx20 : rb.x20 = (rb0.sp - 3040#64) + 0x58#64) (hx22 : rb.x22 = (rb0.sp - 3040#64) + 0x8b8#64)
    (hx23 : rb.x23 = (rb0.sp - 3040#64) + 0x58#64) (hx24 : rb.x24 = (rb0.sp - 3040#64) + 0x58#64)
    (hx25 : rb.x25 = (rb0.sp - 3040#64) + 0x580#64) (hx26 : rb.x26 = (rb0.sp - 3040#64) + 0x9d0#64)
    (hx27 : rb.x27 = (rb0.sp - 3040#64) + 0xc0#64) (hx28 : rb.x28 = (rb0.sp - 3040#64) + 0x4a0#64)
    (hx29 : rb.x29 = (rb0.sp - 3040#64) + 0xb80#64) (hsimd : SimdCsEq rb0 rb)
    (hwand : evTop.isPanic = false → EncryptEvalHwand m paOrig saOrig sretPtr ptPtr remotePtr localPtr sessPtr idPtr dqPt dqR dqL dqFs dqTape entries ptext rName lName rDev lDev Frame Out evTop) :
    let spF := rb0.sp - 3040#64
    Reaches onExit (pl.atomAddr encryptAtom.id + 0x2cc#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 248 ∗ ptsToUninit spF 0x50 ∗
        ptsToU64 (spF + 0x50#64) .full (spF + 0x128#64) ∗ EncryptLocals pl spF ptPtr (BitVec.ofNat 64 ptext.length) remotePtr localPtr sessPtr idPtr ∗
        RustVecVecU8Own m.Block (spF + 0x110#64) .full [] ∗ SessionStructureOwn m.Block (spF + 0x128#64) .full (pops.otrSessionAfter sd) ∗
        ptsToU64 (spF + 0x280#64) .full (spF + 0x128#64) ∗ OutgoingTripleRatchetOwn m.Block (spF + 0x288#64) .full otr ∗
        ptsToUninit (spF + 0x350#64) 280 ∗ EncryptPollSlots spF 1#8 futPtr0 futVt0 wakerVt ∗
        ptsToUninit (spF + 0x4a0#64) 216 ∗ ptsToUninit (spF + 0x578#64) 8 ∗ ptsToUninit (spF + 0x580#64) 0x600 ∗
        SavedRegs96 (spF + 0xb80#64) rb0 ∗ ptsTo ptPtr dqPt ptext ∗
        CliAddressOwn m.Block remotePtr dqR rName rDev ∗ CliAddressOwn m.Block localPtr dqL lName lDev ∗
        StoresDirSep m idPtr sessPtr chIdOwn chIdPeers chSess ∗ CoinsState pl dqTape nextPtr tape ∗
        CliHwStorageInv pl ∗ m.Heap pa sa ∗ (if evTop.isPanic then abortPre else fsEntries dqFs entries) ∗ Frame)
      (EncryptExitPost rb0 rem Out) := by
  have hcode := ctx_encrypt_code hctx; have hven := hpl.no_veneers encryptAtom.id 0x2cc; have _ := hcode; have _ := hven; intro spF
  have hrik_eq : (pops.otrSessionAfter sd).remoteIdentityPublic = sd.remoteIdentityPublic := by rcases hproto.otr_session_after_eq sd with h | h <;> rw [h]
  have hrik_lt' : (pops.otrSessionAfter sd).remoteIdentityPublic.length < 2 ^ 63 := hrik_eq ▸ hrik_lt
  have hs580_al : ((rb0.sp - 3040#64) + 0x580#64).toNat % 8 = 0 := by clear * - hsp0 hf_le; bv_omega
  have _ := hrik_lt'; have _ := hs580_al
  split_seg (spF + 0x580#64) [56, 0x5c8]
  have hr : rb = { rb with
      sp := spF, x0 := spF + 0x128#64, x8 := spF + 0x580#64, x19 := sretPtr, x20 := spF + 0x58#64,
      x22 := spF + 0x8b8#64, x23 := spF + 0x58#64, x24 := spF + 0x58#64, x25 := spF + 0x580#64, x26 := spF + 0x9d0#64,
      x27 := spF + 0xc0#64, x28 := spF + 0x4a0#64, x29 := spF + 0xb80#64 } := by
    cases rb; simp_all only [spF]
  rw [hr]; dsimp only [spF]
  sym_call (hproto.session_state_remote_ik_ok ((rb0.sp - 3040#64) + 0x580#64) ((rb0.sp - 3040#64) + 0x128#64) .full (pops.otrSessionAfter sd))
  have hcs := ‹CalleeSavedPreserved _ _›; have hsimd_c := simdCsEq_trans_cs hsimd hcs ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [hrik_eq, Bool.eq_false_iff.mpr hrik_ne]; simp only [Bool.false_eq_true, ↓reduceIte]; let p0 := rb0.sp - 3040#64
  cases hdec : decodeIdentityKey sd.remoteIdentityPublic with
  | error err =>
    rw [hev_eq] at hwand ⊢; rw [hdec] at hwand ⊢; have hwand := hwand rfl; dsimp only [EncryptEvalHwand] at hwand
    simp only [HrmEval.isPanic, Bool.false_eq_true, ↓reduceIte]; dsimp only [Except.map, RemoteIkResultOwn]
    sym_open_inv as ⟨pad7, tail32, w0, w1, _, hpad7, hlTail32⟩; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    split_seg (p0 + 0x5b8#64) [0x418, 16, 8, 192, 0xd8]
    refine reaches_materialize_uninit (p0 + 0x9d0#64) 16 (by sep_frame; exact Entails.rfl) fun pad16 hpad16 => ?_
    refine reaches_materialize_uninit (p0 + 0x9e0#64) 8 (by sep_frame; exact Entails.rfl) fun pad8 hpad8 => ?_
    have hp9d0 : ptsTo (p0 + 0x9d0#64) .full pad16 = ptsToU128 (p0 + 0x9d0#64) .full (word128OfBytesLE pad16 0) := by
      rw [split_ptsTo_word128 (p0 + 0x9d0#64) (n := 0) hpad16, show pad16.drop 16 = [] by apply List.eq_nil_of_length_eq_zero; simp [hpad16], AtomSep.ptsTo_nil, sepConj_emp]
    have hp9e0 : ptsTo (p0 + 0x9e0#64) .full pad8 = ptsToU64 (p0 + 0x9e0#64) .full (word64OfBytesLE pad8 0) := by
      rw [split_ptsTo_word64 (p0 + 0x9e0#64) (n := 0) hpad8, show pad8.drop 8 = [] by apply List.eq_nil_of_length_eq_zero; simp [hpad8], AtomSep.ptsTo_nil, sepConj_emp]
    refine reaches_apply_sub (Entails.of_eq hp9d0) (by sep_frame; exact Entails.rfl) (reaches_apply_sub (Entails.of_eq hp9e0) (by sep_frame; exact Entails.rfl) ?_)
    unfold EncryptExitPost; dsimp only [p0]; sym_steps to 0x474; sym_bind_regs r474
    f_u8 ((rb0.sp - 3040#64) + 0x580#64); f_pts ((rb0.sp - 3040#64) + 0x581#64) 7 hpad7
    f_u64 ((rb0.sp - 3040#64) + 0x588#64); f_u64 ((rb0.sp - 3040#64) + 0x590#64); f_pts ((rb0.sp - 3040#64) + 0x598#64) 32 hlTail32
    merge_seg ((rb0.sp - 3040#64) + 0x578#64) [8, 1, 7, 8, 8, 32, 0x418]
    let bs40 := leBytes64 w0 ++ leBytes64 w1 ++ pad16 ++ pad8
    obtain ⟨hl40, hb0, hb8, hb16, hb32⟩ := bs40_pad_words w0 w1 hpad16 hpad8
    have hspe : (ptsToU64 (sretPtr + 8#64) .full r474.x27 ∗ ptsTo (sretPtr + 16#64) .full bs40) ∗ emp ⊢ SignalProtocolErrorAnyOwn m.Block (sretPtr + 8#64) .full := by
      have hx27_eq : r474.x27 = speTagBaseWord + BitVec.ofNat 64 20 := by dsimp only [r474, speTagBaseWord]; decide
      rw [sepConj_emp, hx27_eq, show sretPtr + 16#64 = (sretPtr + 8#64) + 8#64 by bv_omega]
      exact spe_copy_tag_own m.Block (sretPtr + 8#64) 20 (by bv_omega) (by decide) hl40
    exact Reaches.mono_pre (by rw [← hb16, ← hb32]; dsimp only [OptOtrSlotOwn, ptsToU128, ptsToU64]; simp only [Option.isSome_some, ↓reduceIte]; sep_cancel)
      (encrypt_cleanup_err (m := m) (rb := r474) (pa := pa) (sa := sa) (ptPtr := ptPtr) (ptLen := BitVec.ofNat 64 ptext.length)
        (remotePtr := remotePtr) (localPtr := localPtr) (sessPtr := sessPtr) (idPtr := idPtr) (futPtr := futPtr0) (futVt := futVt0)
        (wakerVt := wakerVt) (w280 := (rb0.sp - 3040#64) + 0x128#64) (sdCur := pops.otrSessionAfter sd) (otrOpt := some otr) (bs40 := bs40) (SpeHeap := emp)
        (Frame := ptsTo ptPtr dqPt ptext ∗ CliAddressOwn m.Block remotePtr dqR rName rDev ∗ CliAddressOwn m.Block localPtr dqL lName lDev ∗
          StoresDirSep m idPtr sessPtr chIdOwn chIdPeers chSess ∗ CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗ fsEntries dqFs entries ∗ Frame)
        hpl hctx hs.runtimeCtx hm hsp0 hf_le (by omega) hsret_al hsret_248 hl40 rfl rfl rfl rfl hb0.symm hb8.symm
        (by dsimp only [SimdCsEq, r474]; exact hsimd_c) hspe
        (Entails.trans (by dsimp only [StoresDirSep]; sep_perm) (hwand pa sa chIdOwn chIdPeers chSess nextPtr tape (by omega) (by omega))))
  | ok remoteIk =>
    rw [hev_eq] at hwand ⊢; rw [hdec] at hwand ⊢; dsimp only [Except.map, RemoteIkResultOwn, IdentityKeyAt, PublicKeyAt]
    sym_open_inv as ⟨pad22, _, hpad22, _⟩
    refine reaches_apply_sub (Entails.of_eq (split_idKey32_rik (p0 + 0x582#64) remoteIk)) (by dsimp only [p0]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    split_seg (p0 + 0x350#64) [4, 2, 16, 8, 2, 248]; split_seg (p0 + 0x5b8#64) [0x2b0, 4, 2, 0x292, 8, 2, 0x76]
    dsimp only [p0]; sym_steps to 0x348; sym_bind_regs r348
    refine reaches_apply_sub (Entails.of_eq (ptsToU64_pair_eq ((rb0.sp - 3040#64) + 0x356#64) _ _).symm)
      (by simp (config := { failIfUnchanged := false }) only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    have hpack_350 : (ptsToU32 ((rb0.sp - 3040#64) + 0x350#64) .full (word32OfBytesLE remoteIk.publicKey.bytes.toList 0) ∗
        ptsTo ((rb0.sp - 3040#64) + 0x354#64) .full (leBytes16 (word16OfBytesLE (remoteIk.publicKey.bytes.toList.drop 4) 0)) ∗
        ptsToU64 ((rb0.sp - 3040#64) + 0x356#64) .full (word64OfBytesLE (remoteIk.publicKey.bytes.toList.drop 6) 0) ∗
        ptsToU64 ((rb0.sp - 3040#64) + 0x35e#64) .full (word64OfBytesLE (remoteIk.publicKey.bytes.toList.drop 14) 0) ∗
        ptsToU64 ((rb0.sp - 3040#64) + 0x366#64) .full (word64OfBytesLE (remoteIk.publicKey.bytes.toList.drop 22) 0) ∗
        ptsTo ((rb0.sp - 3040#64) + 0x36e#64) .full (leBytes16 (word16OfBytesLE (remoteIk.publicKey.bytes.toList.drop 30) 0))) ⊢
        IdentityKeyAt ((rb0.sp - 3040#64) + 0x350#64) .full remoteIk := by
      have hsym := (split_idKey32_rik ((rb0.sp - 3040#64) + 0x350#64) remoteIk).symm
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hsym; dsimp only [IdentityKeyAt, PublicKeyAt]
      rw [pure_eq_emp (by clear * - hf_le; bv_omega), emp_sepConj, hsym]; exact Entails.rfl
    have hpack_582 := (split_idKey32_rik ((rb0.sp - 3040#64) + 0x582#64) remoteIk).symm
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpack_582
    refine reaches_apply_sub hpack_350 (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl)
      (reaches_apply_sub (Entails.of_eq hpack_582) (by sep_frame; exact Entails.rfl) ?_)
    f_u8 ((rb0.sp - 3040#64) + 0x580#64); f_u8 ((rb0.sp - 3040#64) + 0x581#64)
    refine reaches_forget_ptsTo_len ((rb0.sp - 3040#64) + 0x582#64) 32 remoteIk.publicKey.bytes.property (by dsimp only [List.Vector.toList]; sep_frame; exact Entails.rfl) ?_
    f_pts ((rb0.sp - 3040#64) + 0x5a2#64) 22 hpad22; f_u32 ((rb0.sp - 3040#64) + 0x868#64); f_pts ((rb0.sp - 3040#64) + 0x86c#64) 2 rfl
    f_u64 ((rb0.sp - 3040#64) + 0xb00#64); f_pts ((rb0.sp - 3040#64) + 0xb08#64) 2 rfl
    merge_seg ((rb0.sp - 3040#64) + 0x580#64) [1, 1, 32, 22, 0x2b0, 4, 2, 0x292, 8, 2, 0x76]
    exact Reaches.mono_pre (by sep_frame)
      (encrypt_unack_dispatch_348 (rb0 := rb0) (rb := r348) (rem := rem) (pa := pa) (sa := sa) (paOrig := paOrig) (saOrig := saOrig)
        (sretPtr := sretPtr) (ptPtr := ptPtr) (remotePtr := remotePtr) (localPtr := localPtr) (sessPtr := sessPtr) (idPtr := idPtr)
        (nextPtr := nextPtr) (futPtr0 := futPtr0) (futVt0 := futVt0) (wakerVt := wakerVt)
        (sd := sd) (otr := otr) (remoteIk := remoteIk) (Frame := Frame)
        hpl hctx hm hproto hs hsp0 hf_le hrem hsret_al hsret_248 hrem_ne hrem_al hloc_ne hid_80 hpt_lt hpqr_le hrName_le hlName_le
        hval_id hch_peers hch_sess hppk_ts hotr_post hsendPre_none hsendPre_some hpan_dom hunack_dom hpa hsa hpa_orig hsa_orig
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by dsimp only [SimdCsEq, r348]; exact hsimd_c) hwand)

/-! ## 2. `prev` Drop (`+0x57c`), OTR Error (`+0x22c`), & `otr_from_session` (`+0x20c..+0x2cc`) -/

set_option maxHeartbeats 400000 in
private theorem encrypt_drop_prev_epilogue_57c {rb0 rb : MachineRegs} {rem pa sa : Nat}
    {sretPtr ptPtr ptLen remotePtr localPtr sessPtr idPtr futPtr futVt wakerVt : BitVec 64}
    {bs40 : List (BitVec 8)} {SpeHeap : SepProp}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3040 ≤ rb0.sp.toNat) (hrem : 96 + m.freeStackNeed ≤ rem)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_248 : sretPtr.toNat + 248 ≤ 2 ^ 64) (hl40 : bs40.length = 40)
    (hsp : rb.sp = rb0.sp - 3040#64) (hx19 : rb.x19 = sretPtr)
    (hx21 : rb.x21 = word64OfBytesLE bs40 0) (hx23 : rb.x23 = word64OfBytesLE (bs40.drop 8) 0)
    (hx26 : rb.x26 = (rb0.sp - 3040#64) + 0x9d0#64) (hx28 : rb.x28 = (rb0.sp - 3040#64) + 0x4a0#64) (hsimd : SimdCsEq rb0 rb)
    (hspe : (ptsToU64 (sretPtr + 8#64) .full rb.x27 ∗ ptsTo (sretPtr + 16#64) .full bs40) ∗ SpeHeap ⊢ SignalProtocolErrorAnyOwn m.Block (sretPtr + 8#64) .full)
    (hwand : PollReadyCiphertextResultOwn m.Block sretPtr none ∗ m.Heap pa sa ∗ Frame ⊢ Out) :
    let spF := rb0.sp - 3040#64
    Reaches onExit (pl.atomAddr encryptAtom.id + 0x57c#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 248 ∗ ptsToUninit spF 0x58 ∗
        EncryptLocals pl spF ptPtr ptLen remotePtr localPtr sessPtr idPtr ∗ RustVecVecU8Own m.Block (spF + 0x110#64) .full [] ∗
        ptsToUninit (spF + 0x128#64) 832 ∗ EncryptPollSlots spF 0#8 futPtr futVt wakerVt ∗ ptsToUninit (spF + 0x4a0#64) 216 ∗
        ptsToUninit (spF + 0x578#64) 0x458 ∗ ptsToU128 (spF + 0x9d0#64) .full (word128OfBytesLE (bs40.drop 16) 0) ∗
        ptsToU64 (spF + 0x9e0#64) .full (word64OfBytesLE (bs40.drop 32) 0) ∗ ptsToUninit (spF + 0x9e8#64) 192 ∗
        ptsToUninit (spF + 0xaa8#64) 0xd8 ∗ SavedRegs96 (spF + 0xb80#64) rb0 ∗ m.Heap pa sa ∗ SpeHeap ∗ Frame)
      (EncryptExitPost rb0 rem Out) := by
  have hcode := ctx_encrypt_code hctx; have hven := hpl.no_veneers encryptAtom.id 0x5c8; have _ := hcode; have _ := hven; have _ := hrem
  intro spF; unfold EncryptExitPost
  have hr : rb = { rb with sp := spF, x19 := sretPtr, x21 := word64OfBytesLE bs40 0, x23 := word64OfBytesLE (bs40.drop 8) 0, x26 := spF + 0x9d0#64, x28 := spF + 0x4a0#64 } := by
    cases rb; simp_all only [spF]
  rw [hr]; dsimp only [RustVecVecU8Own, RustVecU8SliceOwn, spF]
  sym_open_inv as ⟨prevCap, prevBuf, _, _, hpv63, _, hpvNe, _, _⟩
  simp only [List.length_nil, Nat.sub_zero, Nat.mul_zero, BitVec.add_zero]
  sym_steps to 0x5b4; sym_branch hpv0
  · have hc0 : prevCap = 0 := (ofNat64_eq_zero_iff (by omega)).mp hpv0; subst hc0; simp only [↓reduceIte]
    f_u64 ((rb0.sp - 3040#64) + 0x110#64); f_u64 ((rb0.sp - 3040#64) + 0x118#64); f_u64 ((rb0.sp - 3040#64) + 0x120#64)
    merge_seg ((rb0.sp - 3040#64) + 0x110#64) [8, 8, 8, 832]; sym_bind_regs r2
    exact Reaches.mono_pre (by sep_perm)
      (encrypt_epilogue_err (m := m) (rb := r2) (ptPtr := ptPtr) (ptLen := ptLen) (remotePtr := remotePtr) (localPtr := localPtr) (sessPtr := sessPtr) (idPtr := idPtr)
        (otrFlag := 0#8) (futPtr := futPtr) (futVt := futVt) (wakerVt := wakerVt) (SpeHeap := SpeHeap) (Frame := m.Heap pa sa ∗ Frame)
        hctx hsp0 hf_le hsret_al hsret_248 hl40 rfl rfl rfl rfl rfl rfl (simdCsEq_upd hsimd rfl) hspe (by simpa only [sepConj_assoc] using hwand))
  · have hc_ne : prevCap ≠ 0 := fun h0 => by subst h0; simp at hpv0
    simp only [hc_ne, ↓reduceIte]; have _ := hpvNe; sym_steps to 0x5c8
    sym_call (dealloc_no_refund_in_hrm_ctx m prevBuf (24 * prevCap) pa sa hpl hrt hm); have hcsPv := ‹CalleeSavedPreserved _ _›
    f_u64 ((rb0.sp - 3040#64) + 0x110#64); f_u64 ((rb0.sp - 3040#64) + 0x118#64); f_u64 ((rb0.sp - 3040#64) + 0x120#64)
    merge_seg ((rb0.sp - 3040#64) + 0x110#64) [8, 8, 8, 832]; sym_bind_regs r2
    exact Reaches.mono_pre (by sep_perm)
      (encrypt_epilogue_err (m := m) (rb := r2) (ptPtr := ptPtr) (ptLen := ptLen) (remotePtr := remotePtr) (localPtr := localPtr) (sessPtr := sessPtr) (idPtr := idPtr)
        (otrFlag := 0#8) (futPtr := futPtr) (futVt := futVt) (wakerVt := wakerVt) (SpeHeap := SpeHeap) (Frame := m.Heap pa sa ∗ Frame)
        hctx hsp0 hf_le hsret_al hsret_248 hl40 rfl rfl rfl rfl rfl rfl
        (by dsimp only [SimdCsEq, r2]; exact simdCsEq_trans_cs hsimd hcsPv ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
        hspe (by simpa only [sepConj_assoc] using hwand))

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 400000 in
private theorem encrypt_otr_err_22c {rb0 rb : MachineRegs} {rem pa sa : Nat}
    {sretPtr ptPtr ptLen remotePtr localPtr sessPtr idPtr futPtr0 futVt0 wakerVt : BitVec 64}
    {sdCur : ProtoSessionData} {err : SignalProtocolError}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hproto : CliExtProtocol onExit pl ctx m F K pops abortPre) (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3040 ≤ rb0.sp.toNat) (hrem : 96 + m.freeStackNeed ≤ rem)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_248 : sretPtr.toNat + 248 ≤ 2 ^ 64)
    (hsp : rb.sp = rb0.sp - 3040#64) (hx19 : rb.x19 = sretPtr) (hx21 : rb.x21 = (rb0.sp - 3040#64) + 0x580#64)
    (hx25 : rb.x25 = (rb0.sp - 3040#64) + 0x580#64) (hx26 : rb.x26 = (rb0.sp - 3040#64) + 0x9d0#64)
    (hx28 : rb.x28 = (rb0.sp - 3040#64) + 0x4a0#64) (hx29 : rb.x29 = (rb0.sp - 3040#64) + 0xb80#64) (hsimd : SimdCsEq rb0 rb)
    (hwand : PollReadyCiphertextResultOwn m.Block sretPtr none ∗ m.Heap pa sa ∗ Frame ⊢ Out) :
    let spF := rb0.sp - 3040#64
    Reaches onExit (pl.atomAddr encryptAtom.id + 0x22c#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 248 ∗ ptsToUninit spF 0x50 ∗
        ptsToU64 (spF + 0x50#64) .full (spF + 0x128#64) ∗ EncryptLocals pl spF ptPtr ptLen remotePtr localPtr sessPtr idPtr ∗
        RustVecVecU8Own m.Block (spF + 0x110#64) .full [] ∗ SessionStructureOwn m.Block (spF + 0x128#64) .full sdCur ∗
        ptsToU64 (spF + 0x280#64) .full (spF + 0x128#64) ∗ ptsToUninit (spF + 0x288#64) 480 ∗
        EncryptPollSlots spF 0#8 futPtr0 futVt0 wakerVt ∗ ptsToUninit (spF + 0x4a0#64) 216 ∗ ptsToUninit (spF + 0x578#64) 8 ∗
        OutgoingTripleRatchetResultOwn m.Block (spF + 0x580#64) .full (.error err) ∗ ptsToUninit (spF + 0x648#64) 0x538 ∗
        SavedRegs96 (spF + 0xb80#64) rb0 ∗ m.Heap pa sa ∗ Frame)
      (EncryptExitPost rb0 rem Out) := by
  have hcode := ctx_encrypt_code hctx; have hven_ss := hpl.no_veneers encryptAtom.id 0x578; have _ := hcode; have _ := hven_ss; intro spF
  refine reaches_pers_extract hproto.maxLogOff ?_; dsimp only [MaxLogOffCtx]
  refine reaches_ptsTo_lt_pow64 (ptr := pl.symAddr maxLogLevelFilterSym) (bs := leBytes64 0#64) (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) fun _ => ?_
  dsimp only [OutgoingTripleRatchetResultOwn]; sym_open_inv as ⟨tail144, _, htail144⟩
  refine reaches_apply_sub (Entails.trans (speOwn_to_any (err := err)) (relocHead_speAny m.Block (spF + 0x588#64) (sretPtr + 8#64) (by bv_omega)))
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨wSpe, bs40, _, hl40⟩
  let bs48 := leBytes64 wSpe ++ bs40; have hl48 : bs48.length = 48 := by simp [bs48, leBytes64, hl40]
  have hmerge48 : (ptsToU64 (spF + 0x588#64) .full wSpe ∗ ptsTo ((spF + 0x588#64) + 8#64) .full bs40) ⊢ ptsTo (spF + 0x588#64) .full bs48 :=
    Entails.of_eq (by unfold ptsToU64; exact (ptsTo_append (addr := spF + 0x588#64) (dq := .full) (bs1 := leBytes64 wSpe) (bs2 := bs40) (by simp [leBytes64, hl40])).symm)
  refine reaches_apply_sub (Entails.trans hmerge48 (Entails.of_eq (split_ptsTo_48_q3 (spF + 0x588#64) hl48))) (by sep_frame; exact Entails.rfl) ?_
  split_seg (spF + 0x648#64) [0x208, 16, 8, 0x168, 16, 8, 192, 8, 32, 16, 0xa0]
  have hr : rb = { rb with sp := spF, x19 := sretPtr, x21 := spF + 0x580#64, x25 := spF + 0x580#64, x26 := spF + 0x9d0#64, x28 := spF + 0x4a0#64, x29 := spF + 0xb80#64 } := by
    cases rb; simp_all only [spF]
  rw [hr]; dsimp only [EncryptPollSlots, spF]; sym_steps to 0x544
  repeat rw [← ptsToU128_pair_eq]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hhdr_eq : ∀ p : BitVec 64, ptsTo p .full bs48 = (ptsToU64 p .full wSpe ∗ ptsToU64 (p + 8#64) .full (word64OfBytesLE bs40 0) ∗
      ptsToU64 (p + 16#64) .full (word64OfBytesLE (bs40.drop 8) 0) ∗ ptsToU128 (p + 24#64) .full (word128OfBytesLE (bs40.drop 16) 0) ∗
      ptsToU64 (p + 40#64) .full (word64OfBytesLE (bs40.drop 32) 0)) := fun p => by
    have hhdr := split_ptsTo_48_hdr p hl48
    have hw0 : word64OfBytesLE bs48 0 = wSpe := by dsimp only [bs48]; rw [word64OfBytesLE_append_prefix (by simp [leBytes64]), AtomSep.Pure.word64OfBytesLE_leBytes64]
    have hd8 : bs48.drop 8 = bs40 := by simp [bs48, leBytes64]
    rw [hw0, hd8, show bs48.drop 16 = bs40.drop 8 by rw [show (16 : Nat) = 8 + 8 from rfl, ← List.drop_drop, hd8],
      show bs48.drop 24 = bs40.drop 16 by rw [show (24 : Nat) = 8 + 16 from rfl, ← List.drop_drop, hd8],
      show bs48.drop 40 = bs40.drop 32 by rw [show (40 : Nat) = 8 + 32 from rfl, ← List.drop_drop, hd8]] at hhdr
    exact hhdr
  have hab0_q3 := (split_ptsTo_48_q3 ((rb0.sp - 3040#64) + 0xab0#64) hl48).symm.trans (hhdr_eq _)
  have h588_q3 := (split_ptsTo_48_q3 ((rb0.sp - 3040#64) + 0x588#64) hl48).symm
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hab0_q3 h588_q3
  refine reaches_apply_sub (Entails.of_eq hab0_q3) (by sep_frame; exact Entails.rfl)
    (reaches_apply_sub (Entails.of_eq h588_q3) (by sep_frame; exact Entails.rfl) ?_)
  refine reaches_apply_sub (sessionStructure_peek_cap (block := m.Block) ((rb0.sp - 3040#64) + 0x128#64) sdCur) (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨ssCap, ssRest, hss63⟩; sym_steps to 0x570; sym_branch hcmn
  · exact False.elim (ss_cap_ne_neg1 hss63 (beq_iff_eq.mp hcmn))
  · refine reaches_apply_sub (sepImp_mp_swap (ptsToU64 ((rb0.sp - 3040#64) + 0x128#64) .full (BitVec.ofNat 64 ssCap) ∗ ssRest) (SessionStructureOwn m.Block ((rb0.sp - 3040#64) + 0x128#64) .full sdCur)) (by sep_frame; exact Entails.rfl) ?_
    sym_steps to 0x578; clean_ctx ctx
    sym_call (drop_glue_session_structure_atom_ok m ((rb0.sp - 3040#64) + 0x128#64) sdCur pa sa hpl hctx hs.runtimeCtx hm)
    have hcsSs := ‹CalleeSavedPreserved _ _›; sym_bind_regs r57c
    have hab0_pack := (hhdr_eq ((rb0.sp - 3040#64) + 0xab0#64)).symm; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hab0_pack
    refine reaches_apply_sub (Entails.of_eq hab0_pack) (by sep_frame; exact Entails.rfl) ?_
    f_u64 ((rb0.sp - 3040#64) + 0x50#64); f_u64 ((rb0.sp - 3040#64) + 0x280#64); f_u64 ((rb0.sp - 3040#64) + 0x580#64)
    f_pts ((rb0.sp - 3040#64) + 0x588#64) 48 hl48; f_pts ((rb0.sp - 3040#64) + 0x5b8#64) 144 htail144
    f_pair24 ((rb0.sp - 3040#64) + 0x850#64); f_pts ((rb0.sp - 3040#64) + 0xab0#64) 48 hl48
    merge_seg (rb0.sp - 3040#64) [0x50, 8]; merge_seg ((rb0.sp - 3040#64) + 0x128#64) [344, 8, 480]
    merge_seg ((rb0.sp - 3040#64) + 0x578#64) [8, 8, 48, 144, 0x208, 24, 0x168]; merge_seg ((rb0.sp - 3040#64) + 0xaa8#64) [8, 48, 0xa0]
    have hsimd' : SimdCsEq rb0 r57c := by dsimp only [SimdCsEq, r57c]; exact simdCsEq_trans_cs hsimd hcsSs ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    let SpeHeap := (ptsToU64 (sretPtr + 8#64) .full wSpe ∗ ptsTo (sretPtr + 16#64) .full bs40) -∗ SignalProtocolErrorAnyOwn m.Block (sretPtr + 8#64) .full
    exact Reaches.mono_pre (by dsimp only [EncryptPollSlots, SpeHeap]; sep_frame)
      (encrypt_drop_prev_epilogue_57c (rb0 := rb0) (rb := r57c) (rem := rem) (pa := pa) (sa := sa)
        (ptPtr := ptPtr) (ptLen := ptLen) (remotePtr := remotePtr) (localPtr := localPtr) (sessPtr := sessPtr) (idPtr := idPtr)
        (futPtr := futPtr0) (futVt := futVt0) (wakerVt := wakerVt) (bs40 := bs40) (SpeHeap := SpeHeap) (Frame := Frame)
        hpl hctx hs.runtimeCtx hm hsp0 hf_le hrem hsret_al hsret_248 hl40 rfl rfl rfl rfl rfl rfl hsimd'
        (sepImp_mp_swap (ptsToU64 (sretPtr + 8#64) .full wSpe ∗ ptsTo (sretPtr + 16#64) .full bs40) _) hwand)

set_option maxHeartbeats 400000 in
private theorem encrypt_otr_from_20c {rb0 rb : MachineRegs} {rem pa sa paOrig saOrig : Nat}
    {sretPtr ptPtr remotePtr localPtr sessPtr idPtr nextPtr futPtr0 futVt0 wakerVt : BitVec 64}
    {dqPt dqR dqL dqFs dqTape : Dfrac} {entries : FsPath → Option FsEntry}
    {ptext rName lName : List (BitVec 8)} {rDev lDev : BitVec 8}
    {chIdOwn chIdPeers chSess : DirChanges} {tape : List (BitVec 8)}
    {sd : ProtoSessionData} {evTop : HrmEval (CiphertextMessageVal × DirChanges × DirChanges × DirChanges)}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hproto : CliExtProtocol onExit pl ctx m F K pops abortPre) (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3040 ≤ rb0.sp.toNat)
    (hrem : 256 + m.mallocStackNeed + m.freeStackNeed + pops.callStack + sops.pollStack + sops.otrStack ≤ rem)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_248 : sretPtr.toNat + 248 ≤ 2 ^ 64)
    (hrem_ne : remotePtr ≠ 0#64) (hrem_al : remotePtr.toNat % 8 = 0) (hloc_ne : localPtr ≠ 0#64) (hid_80 : idPtr.toNat + 80 ≤ 2 ^ 64)
    (hpt_lt : ptext.length < 2 ^ 30) (hrName_le : rName.length ≤ 8180) (hlName_le : lName.length ≤ 8180)
    (hval_id : DirValidRead entries identitiesDirBytes chIdPeers rName)
    (hch_peers : chIdPeers.length ≤ 64) (hch_sess : chSess.length ≤ 64)
    (hrik_lt : sd.remoteIdentityPublic.length < 2 ^ 63) (hppk_ts : ∀ p, sd.pendingPreKey = some p → p.timestamp.toNat < 2 ^ 63)
    (hotr_dom : ∀ otr, pops.otrExtract sd = .ok otr → ¬ sd.remoteIdentityPublic.isEmpty ∧ otr.pqrState.length ≤ 300000 ∧
      (pops.unackEval sd = some none → sops.otrSendPre otr ptext none (coinsTapePad tape)) ∧
      ((∃ opkId kpkId tvSec tvNsec bk kyberCtOpt spkId,
          pops.unackEval sd = some (some (opkId, kpkId, tvSec, tvNsec, bk, kyberCtOpt, spkId))) →
        sops.otrSendPre otr ptext
          (serializeProtocolAddresses uuidTryParse lName (lDev.zeroExtend 32) rName (rDev.zeroExtend 32))
          (coinsTapePad tape)) ∧
      (∀ serAddrs sm otr', sops.otrEncryptEval F K otr ptext serAddrs (coinsTapePad tape) = .ok (sm, otr') →
        sops.sessSerBounded [] (some (applyOtrProto otr' (pops.otrSessionAfter sd))) ∧ sops.sessSerBounded [] (some (applyOtrProto otr' sd)) ∧
        ∀ opkId kpkId tvSec tvNsec bk kyberCtOpt spkId, pops.unackEval sd = some (some (opkId, kpkId, tvSec, tvNsec, bk, kyberCtOpt, spkId)) →
          (∀ a, serAddrs = some a → a.length ≤ 64) → PksmNewBounded (match kpkId, kyberCtOpt with | some id, some bs => some ⟨id, bs⟩ | _, _ => none) sm))
    (hpan_dom : ∀ otr, pops.otrExtract sd = .ok otr → sops.otrPqrValid otr.pqrState ∧ (otr.senderChainKey.index = BitVec.allOnes 32 →
      sendPanicsB (spqrDeps F K) (spqrHkdfWith F) otr.pqrState (coinsTapePad tape) = true ∨ ((spqrV1 F K).send otr.pqrState (coinsTapePad tape)).isSome = true) ∧
      (pops.allowSampleNttExcuse ∨ sops.spqrSendTerminates otr.pqrState (coinsTapePad tape)))
    (hunack_dom : ∀ opkId kpkId tvSec tvNsec bk kyberCtOpt spkId, pops.unackEval sd = some (some (opkId, kpkId, tvSec, tvNsec, bk, kyberCtOpt, spkId)) →
      0 ≤ tvSec.toInt ∧ tvSec.toInt + 2592000 < 2 ^ 63 ∧ tvNsec.toNat < 1000000000 ∧ (∀ bs, kyberCtOpt = some bs → bs.length ≤ 65536))
    (hev_eq : evTop = match pops.otrExtract sd with
      | .error _ => .err
      | .ok otr => match if sd.remoteIdentityPublic.isEmpty then .ok none else (decodeIdentityKey sd.remoteIdentityPublic).map some with
        | .error _ => .err | .ok none => .panic
        | .ok (some remoteIk) => ratchetEncFromUnack F K pops sops entries ptext rName rDev lName lDev chIdOwn chIdPeers chSess tape sd otr remoteIk)
    (hpa : 6630000 + 2 * pops.callPhys + sops.sessPollPhys + 2 * sops.pollPhys + sops.otrPhys ptext.length ≤ pa)
    (hsa : 384 + 2 * pops.callSlots + sops.sessPollSlots + 2 * sops.pollSlots + sops.otrSlots ptext.length ≤ sa)
    (hpa_orig : paOrig ≤ pa - (6630000 + 2 * pops.callPhys + sops.sessPollPhys + 2 * sops.pollPhys + sops.otrPhys ptext.length))
    (hsa_orig : saOrig ≤ sa - (384 + 2 * pops.callSlots + sops.sessPollSlots + 2 * sops.pollSlots + sops.otrSlots ptext.length))
    (hsp : rb.sp = rb0.sp - 3040#64) (hx19 : rb.x19 = sretPtr) (hx20 : rb.x20 = (rb0.sp - 3040#64) + 0x58#64)
    (hx21 : rb.x21 = (rb0.sp - 3040#64) + 0x128#64) (hx25 : rb.x25 = (rb0.sp - 3040#64) + 0x580#64)
    (hx26 : rb.x26 = (rb0.sp - 3040#64) + 0x9d0#64) (hx28 : rb.x28 = (rb0.sp - 3040#64) + 0x4a0#64)
    (hx29 : rb.x29 = (rb0.sp - 3040#64) + 0xb80#64) (hsimd : SimdCsEq rb0 rb)
    (hwand : evTop.isPanic = false → EncryptEvalHwand m paOrig saOrig sretPtr ptPtr remotePtr localPtr sessPtr idPtr dqPt dqR dqL dqFs dqTape entries ptext rName lName rDev lDev Frame Out evTop) :
    let spF := rb0.sp - 3040#64
    Reaches onExit (pl.atomAddr encryptAtom.id + 0x20c#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 248 ∗ ptsToUninit spF 0x50 ∗
        ptsToU64 (spF + 0x50#64) .full (spF + 0x128#64) ∗ EncryptLocals pl spF ptPtr (BitVec.ofNat 64 ptext.length) remotePtr localPtr sessPtr idPtr ∗
        RustVecVecU8Own m.Block (spF + 0x110#64) .full [] ∗ SessionStructureOwn m.Block (spF + 0x128#64) .full sd ∗
        ptsToUninit (spF + 0x280#64) 488 ∗ EncryptPollSlots spF 0#8 futPtr0 futVt0 wakerVt ∗
        ptsToUninit (spF + 0x4a0#64) 216 ∗ ptsToUninit (spF + 0x578#64) 8 ∗ ptsToUninit (spF + 0x580#64) 0x600 ∗
        SavedRegs96 (spF + 0xb80#64) rb0 ∗ ptsTo ptPtr dqPt ptext ∗
        CliAddressOwn m.Block remotePtr dqR rName rDev ∗ CliAddressOwn m.Block localPtr dqL lName lDev ∗
        StoresDirSep m idPtr sessPtr chIdOwn chIdPeers chSess ∗ CoinsState pl dqTape nextPtr tape ∗
        CliHwStorageInv pl ∗ m.Heap pa sa ∗ (if evTop.isPanic then abortPre else fsEntries dqFs entries) ∗ Frame)
      (EncryptExitPost rb0 rem Out) := by
  have hcode := ctx_encrypt_code hctx; have hven := hpl.no_veneers encryptAtom.id 0x228; have _ := hcode; have _ := hven; intro spF
  split_seg (spF + 0x280#64) [8, 480]; split_seg (spF + 0x580#64) [200, 0x538]
  have hr : rb = { rb with sp := spF, x19 := sretPtr, x20 := spF + 0x58#64, x21 := spF + 0x128#64, x25 := spF + 0x580#64, x26 := spF + 0x9d0#64, x28 := spF + 0x4a0#64, x29 := spF + 0xb80#64 } := by
    cases rb; simp_all only [spF]
  rw [hr]; dsimp only [spF]; sym_steps
  sym_call (hproto.otr_from_session_ok ((rb0.sp - 3040#64) + 0x580#64) ((rb0.sp - 3040#64) + 0x128#64) sd pa sa)
  have hcs := ‹CalleeSavedPreserved _ _›; have hsimd_c := simdCsEq_trans_cs hsimd hcs ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  sym_open_inv as ⟨pa1, sa1, hpa1, hsa1⟩; sym_bind_regs r22c
  cases hotr : pops.otrExtract sd with
  | error err =>
    rw [hev_eq] at hwand ⊢; rw [hotr] at hwand ⊢; have hwand := hwand rfl; dsimp only [EncryptEvalHwand] at hwand
    simp only [HrmEval.isPanic, Bool.false_eq_true, ↓reduceIte]
    exact Reaches.mono_pre (by sep_frame)
      (encrypt_otr_err_22c (rb0 := rb0) (rb := r22c) (rem := rem) (pa := pa1) (sa := sa1)
        (ptPtr := ptPtr) (ptLen := BitVec.ofNat 64 ptext.length) (remotePtr := remotePtr) (localPtr := localPtr) (sessPtr := sessPtr) (idPtr := idPtr)
        (futPtr0 := futPtr0) (futVt0 := futVt0) (wakerVt := wakerVt) (sdCur := pops.otrSessionAfter sd) (err := err)
        (Frame := ptsTo ptPtr dqPt ptext ∗ CliAddressOwn m.Block remotePtr dqR rName rDev ∗ CliAddressOwn m.Block localPtr dqL lName lDev ∗
          StoresDirSep m idPtr sessPtr chIdOwn chIdPeers chSess ∗ CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗ fsEntries dqFs entries ∗ Frame)
        hpl hctx hm hproto hs hsp0 hf_le (by omega) hsret_al hsret_248 rfl rfl rfl rfl rfl rfl rfl
        (by dsimp only [SimdCsEq, r22c]; exact hsimd_c)
        (Entails.trans (by dsimp only [StoresDirSep]; sep_perm) (hwand pa1 sa1 chIdOwn chIdPeers chSess nextPtr tape (by omega) (by omega))))
  | ok otr =>
    obtain ⟨hrik_ne, hpqr_le, hsendPre_none, hsendPre_some, hotr_post_full⟩ := hotr_dom otr hotr
    have hev_eq' : evTop = match decodeIdentityKey sd.remoteIdentityPublic with
        | .error _ => .err
        | .ok remoteIk => ratchetEncFromUnack F K pops sops entries ptext rName rDev lName lDev chIdOwn chIdPeers chSess tape sd otr remoteIk := by
      rw [hev_eq, hotr, Bool.eq_false_iff.mpr hrik_ne]; simp only [Bool.false_eq_true, ↓reduceIte]; cases decodeIdentityKey sd.remoteIdentityPublic <;> rfl
    dsimp only [OutgoingTripleRatchetResultOwn]; let p0 := rb0.sp - 3040#64
    refine reaches_apply_sub (relocHead_otr m.Block otr (p0 + 0x580#64) (p0 + 0x288#64) (by dsimp only [p0]; clear * - hf_le; bv_omega)) (by dsimp only [p0]; sep_frame; exact Entails.rfl) ?_
    sym_open_inv as ⟨w0, bsTail, hw0, hl192⟩
    refine reaches_apply_sub (Entails.of_eq (split_ptsTo_192_otr (p0 + 0x588#64) hl192)) (by dsimp only [p0]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    split_seg (p0 + 0x288#64) [8, 16, 8, 16, 8, 32, 32, 32, 32, 16, 280]
    split_seg (p0 + 0x648#64) [0x208, 16, 8, 0xe8, 16, 8, 0x218]
    dsimp only [EncryptPollSlots, p0, r22c]; sym_steps to 0x234; sym_branch hcmn
    · exact False.elim (isVecCapWord_add_one_ne_zero hw0 (beq_iff_eq.mp hcmn))
    · sym_steps to 0x2cc; sym_bind_regs r2cc; repeat rw [← ptsToU128_pair_eq]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      have hpack_290 := (split_ptsTo_192_otr ((rb0.sp - 3040#64) + 0x290#64) hl192).symm
      have hpack_588 := (split_ptsTo_192_otr ((rb0.sp - 3040#64) + 0x588#64) hl192).symm
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpack_290 hpack_588
      refine reaches_apply_sub (Entails.of_eq hpack_290) (by sep_frame; exact Entails.rfl) (reaches_apply_sub (Entails.of_eq hpack_588) (by sep_frame; exact Entails.rfl) ?_)
      refine reaches_apply_sub (sepImp_mp_swap (ptsToU64 ((rb0.sp - 3040#64) + 0x288#64) .full w0 ∗ ptsTo ((rb0.sp - 3040#64) + 0x290#64) .full bsTail) (OutgoingTripleRatchetOwn m.Block ((rb0.sp - 3040#64) + 0x288#64) .full otr)) (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u64 ((rb0.sp - 3040#64) + 0x580#64) _ (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
      f_pts ((rb0.sp - 3040#64) + 0x588#64) 192 hl192; f_pair24 ((rb0.sp - 3040#64) + 0x850#64); f_pair24 ((rb0.sp - 3040#64) + 0x950#64)
      merge_seg ((rb0.sp - 3040#64) + 0x580#64) [8, 192, 0x208, 24, 0xe8, 24, 0x218]
      simp only [show BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)) = 1#8 from rfl]
      exact Reaches.mono_pre (by dsimp only [EncryptPollSlots, ptsToU64]; sep_frame)
        (encrypt_remote_ik_from_2cc (rb0 := rb0) (rb := r2cc) (rem := rem) (pa := pa1) (sa := sa1) (paOrig := paOrig) (saOrig := saOrig)
          (sretPtr := sretPtr) (ptPtr := ptPtr) (remotePtr := remotePtr) (localPtr := localPtr) (sessPtr := sessPtr) (idPtr := idPtr)
          (nextPtr := nextPtr) (futPtr0 := futPtr0) (futVt0 := futVt0) (wakerVt := wakerVt) (sd := sd) (otr := otr) (evTop := evTop) (Frame := Frame)
          hpl hctx hm hproto hs hsp0 hf_le hrem hsret_al hsret_248 hrem_ne hrem_al hloc_ne hid_80 hpt_lt hpqr_le hrName_le hlName_le
          hval_id hch_peers hch_sess hrik_lt hrik_ne hppk_ts (fun serAddrs sm otr' h => (hotr_post_full serAddrs sm otr' h).2)
          hsendPre_none hsendPre_some (hpan_dom otr hotr) hunack_dom hev_eq' (by omega) (by omega) (by omega) (by omega)
          rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by dsimp only [SimdCsEq, r2cc]; exact hsimd_c) hwand)

/-! ## 3. Post-`poll_load_session` Copy/Drop (`+0x0ac..+0x158`) & 4-Way Dispatch (`+0x158..+0x20c`) -/

set_option maxHeartbeats 400000 in
private theorem encrypt_after_poll_0ac_to_158 {rb0 rb : MachineRegs} {rem pa sa : Nat}
    {sretPtr sessPtr remotePtr futPtr0 wakerVt w24 w27 w21 w23 w5b0 : BitVec 64} {q5a0 : BitVec 128}
    {bs312 : List (BitVec 8)} {post : BitVec 64 → SepProp}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3040 ≤ rb0.sp.toNat) (hrem : 96 + m.freeStackNeed ≤ rem)
    (hne3 : w24 ≠ (-3#64 : BitVec 64)) (hl312 : bs312.length = 312)
    (hsp : rb.sp = rb0.sp - 3040#64) (hx19 : rb.x19 = sretPtr)
    (hx20 : rb.x20 = (rb0.sp - 3040#64) + 0x580#64) (hx29 : rb.x29 = (rb0.sp - 3040#64) + 0xb80#64) (hsimd : SimdCsEq rb0 rb)
    (hcont : ∀ r158 : MachineRegs,
      r158.sp = rb0.sp - 3040#64 → r158.x19 = sretPtr → r158.x21 = w21 → r158.x23 = w23 → r158.x24 = w24 →
      r158.x25 = (rb0.sp - 3040#64) + 0x580#64 → r158.x27 = w27 → r158.x28 = (rb0.sp - 3040#64) + 0x4a0#64 →
      r158.x29 = (rb0.sp - 3040#64) + 0xb80#64 → SimdCsEq rb0 r158 →
      let spF := rb0.sp - 3040#64
      Reaches onExit (pl.atomAddr encryptAtom.id + 0x158#64)
        (ctx ∗ regsOwn r158 ∗ StackBelow spF rem ∗ EncryptPollSlots spF 0#8 futPtr0 (pl.atomAddr loadSessionFutVtAtom.id) wakerVt ∗
          ptsToUninit (spF + 0x580#64) 0x178 ∗ ptsTo (spF + 0x6f8#64) .full bs312 ∗
          ptsToU128 (spF + 0x830#64) .full q5a0 ∗ ptsToU64 (spF + 0x840#64) .full w5b0 ∗
          ptsToUninit (spF + 0x848#64) 0x338 ∗ m.Heap pa sa ∗ Frame) post) :
    let spF := rb0.sp - 3040#64
    Reaches onExit (pl.atomAddr encryptAtom.id + 0x0ac#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ EncryptPollSlots spF 0#8 futPtr0 (pl.atomAddr loadSessionFutVtAtom.id) wakerVt ∗
        BoxedFuture24AddrOwn m.Block futPtr0 sessPtr remotePtr 1#8 ∗
        ptsToU64 (spF + 0x580#64) .full w24 ∗ ptsToU64 (spF + 0x588#64) .full w27 ∗
        ptsToU64 (spF + 0x590#64) .full w21 ∗ ptsToU64 (spF + 0x598#64) .full w23 ∗
        ptsToU128 (spF + 0x5a0#64) .full q5a0 ∗ ptsToU64 (spF + 0x5b0#64) .full w5b0 ∗
        ptsTo (spF + 0x5b8#64) .full bs312 ∗ ptsToUninit (spF + 0x6f0#64) 0x490 ∗ m.Heap pa sa ∗ Frame) post := by
  have hcode := ctx_encrypt_code hctx; have hven_mc := hpl.no_veneers encryptAtom.id 0x128
  have hven_fr := hpl.no_veneers encryptAtom.id 0x154; have _ := hcode; have _ := hven_mc; have _ := hven_fr; have _ := hrem
  intro spF; have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; clear * - hsp0 hf_le; bv_omega
  split_seg (spF + 0x6f0#64) [8, 312, 16, 8, 0x338]
  have hr : rb = { rb with sp := spF, x19 := sretPtr, x20 := spF + 0x580#64, x29 := spF + 0xb80#64 } := by
    cases rb; simp_all only [spF]
  rw [hr]; dsimp only [EncryptPollSlots, spF]; sym_steps to 0x0b4; sym_branch hpend
  · sym_steps to 0x128
    have hmc_pure := memcpy_u8_pure (n := 312) (dst := (rb0.sp - 3040#64) + 0x6f8#64) (src := (rb0.sp - 3040#64) + 0x5b8#64) (by decide) (by clear * - hf_le; bv_omega) (by clear * - hf_le; bv_omega)
    have _ := hl312; have _ := hmc_pure.1; have _ := hmc_pure.2.1; have _ := hmc_pure.2.2
    rw [← hl312]; sym_call (memcpy_in_hrm .full bs312 hpl hctx); have hcsMc := ‹CalleeSavedPreserved _ _›
    refine reaches_pers_extract hs.vt_load_session ?_; dsimp only [DynFutureVtableLoaded]; sym_open_inv
    sym_steps to 0x138; sym_bind_regs rPreD
    refine reaches_opt_drop_at 0x138#64 0x144#64 (Or.inr ⟨rfl, rfl⟩) (rb := rPreD) (rem := rem) hctx hs.fut_drop_noop_ok (by dsimp only [rPreD]; exact hspF_al) rfl (by sep_frame; exact Entails.rfl) fun rPostD hcsD => ?_
    rw [show rPreD.sp = rb0.sp - 3040#64 from rfl]
    refine reaches_forget_boxed24 futPtr0 sessPtr remotePtr 1#8 (by sep_frame; exact Entails.rfl) fun hfut_ne => ?_
    have _ := hfut_ne
    have hd_sp := hcsD.sp_eq; have hd_19 := hcsD.x19_eq; have hd_20 := hcsD.x20_eq; have hd_21 := hcsD.x21_eq
    have hd_22 := hcsD.x22_eq; have hd_23 := hcsD.x23_eq; have hd_24 := hcsD.x24_eq; have hd_25 := hcsD.x25_eq
    have hd_27 := hcsD.x27_eq; have hd_28 := hcsD.x28_eq; have hd_29 := hcsD.x29_eq
    have hrD : rPostD = { rPostD with sp := rb0.sp - 3040#64, x19 := sretPtr, x20 := futPtr0, x21 := w21, x22 := pl.atomAddr loadSessionFutVtAtom.id, x23 := w23, x24 := w24, x25 := (rb0.sp - 3040#64) + 0x580#64, x27 := w27, x28 := (rb0.sp - 3040#64) + 0x4a0#64, x29 := (rb0.sp - 3040#64) + 0xb80#64 } := by
      cases rPostD; dsimp only at hd_sp hd_19 hd_20 hd_21 hd_22 hd_23 hd_24 hd_25 hd_27 hd_28 hd_29 ⊢
      rw [hd_sp, hd_19, hd_20, hd_21, hd_22, hd_23, hd_24, hd_25, hd_27, hd_28, hd_29]
    rw [hrD]; sym_steps to 0x154
    (apply reaches_clean_ctx ctx; (case h => infer_instance); (case hdup => sep_frame))
    sym_call (dealloc_no_refund_in_hrm_ctx m futPtr0 24 pa sa hpl hs.runtimeCtx hm)
    have hcsFr := ‹CalleeSavedPreserved _ _›; sym_bind_regs r158
    f_u64 ((rb0.sp - 3040#64) + 0x580#64); f_u64 ((rb0.sp - 3040#64) + 0x588#64); f_u64 ((rb0.sp - 3040#64) + 0x590#64); f_u64 ((rb0.sp - 3040#64) + 0x598#64)
    f_pair24 ((rb0.sp - 3040#64) + 0x5a0#64); f_pts ((rb0.sp - 3040#64) + 0x5b8#64) 312 hl312
    merge_seg ((rb0.sp - 3040#64) + 0x580#64) [8, 8, 8, 8, 24, 312, 8]
    have hsimd1 : SimdCsEq rb0 r158 := by
      dsimp only [SimdCsEq, r158]
      exact simdCsEq_trans_cs (simdCsEq_trans_cs (simdCsEq_trans_cs hsimd hcsMc ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) hcsD ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) hcsFr ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact Reaches.mono_pre (by dsimp only [EncryptPollSlots]; sep_frame) (hcont r158 rfl rfl rfl rfl rfl rfl rfl rfl rfl hsimd1)
  · exact False.elim (neg3_add3_ne_zero_iff hne3 (bne_eq_false_iff_eq.mp hpend))

set_option maxHeartbeats 400000 in
private theorem encrypt_snf_some_none_158 {rb0 rb : MachineRegs} {rem pa sa : Nat}
    {sretPtr ptPtr ptLen remotePtr localPtr sessPtr idPtr futPtr0 wakerVt w27 w21 w23 w5b0 : BitVec 64} {q5a0 : BitVec 128} {dqR : Dfrac} {rName bs312 : List (BitVec 8)} {rDev : BitVec 8}
    (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (hven : pl.veneerAt encryptAtom.id 0x42c = none) (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3040 ≤ rb0.sp.toNat) (hrem : 96 + m.mallocStackNeed ≤ rem) (hsret_al : sretPtr.toNat % 8 = 0) (hsret_248 : sretPtr.toNat + 248 ≤ 2 ^ 64)
    (hrem_ne : remotePtr ≠ 0#64) (hrem_al : remotePtr.toNat % 8 = 0) (hrName_le : rName.length ≤ 8180) (hl312 : bs312.length = 312) (hpa : 1093620 ≤ pa) (hsa : 64 ≤ sa)
    (hsp : rb.sp = rb0.sp - 3040#64) (hx19 : rb.x19 = sretPtr) (hx24 : rb.x24 = vecNoneNicheWord) (hx25 : rb.x25 = (rb0.sp - 3040#64) + 0x580#64) (hx28 : rb.x28 = (rb0.sp - 3040#64) + 0x4a0#64) (hsimd : SimdCsEq rb0 rb)
    (hwand : ∀ pa2 sa2, pa - 1093620 ≤ pa2 → sa - 64 ≤ sa2 → PollReadyCiphertextResultOwn m.Block sretPtr none ∗ CliAddressOwn m.Block remotePtr dqR rName rDev ∗ m.Heap pa2 sa2 ∗ Frame ⊢ Out) :
    let spF := rb0.sp - 3040#64
    Reaches onExit (pl.atomAddr encryptAtom.id + 0x158#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 248 ∗ ptsToUninit spF 0x58 ∗ EncryptLocals pl spF ptPtr ptLen remotePtr localPtr sessPtr idPtr ∗ ptsToUninit (spF + 0x110#64) 0x358 ∗
        EncryptPollSlots spF 0#8 futPtr0 (pl.atomAddr loadSessionFutVtAtom.id) wakerVt ∗ ptsToUninit (spF + 0x4a0#64) 216 ∗ ptsToUninit (spF + 0x578#64) 8 ∗ ptsToUninit (spF + 0x580#64) 0x178 ∗
        ptsTo (spF + 0x6f8#64) .full bs312 ∗ ptsToU128 (spF + 0x830#64) .full q5a0 ∗ ptsToU64 (spF + 0x840#64) .full w5b0 ∗ ptsToUninit (spF + 0x848#64) 0x338 ∗ SavedRegs96 (spF + 0xb80#64) rb0 ∗ CliAddressOwn m.Block remotePtr dqR rName rDev ∗ m.Heap pa sa ∗ Frame)
      (EncryptExitPost rb0 rem Out) := by
  have hcode := ctx_encrypt_code hctx; have _ := hcode; have _ := hven; have _ := hrem; intro spF; have _ := w27; have _ := w21; have _ := w23
  have hpc := mallocPhysCost_le_linear rName.length; have hsc := mallocSlotsCost_le_const rName.length; have _ := hrName_le
  split_seg (spF + 0x580#64) [24, 1, 7, 8, 0x150]; split_seg (spF + 0x848#64) [0x188, 16, 8, 192, 0xd8]
  refine reaches_materialize_uninit (spF + 0x599#64) 7 (by sep_frame; exact Entails.rfl) fun pad7 hpad7 => ?_
  dsimp only [CliAddressOwn]; sym_open_inv as ⟨addrPad7, hrem_32, haddrPad7⟩
  have hr : rb = { rb with sp := spF, x19 := sretPtr, x24 := vecNoneNicheWord, x25 := spF + 0x580#64, x28 := spF + 0x4a0#64 } := by cases rb; simp_all only [spF]
  rw [hr]; unfold EncryptExitPost; dsimp only [EncryptLocals, spF]
  have h580_ne : (rb0.sp - 3040#64) + 0x580#64 ≠ 0#64 := by clear * - hf_le; bv_omega
  have h580_al : ((rb0.sp - 3040#64) + 0x580#64).toNat % 8 = 0 := by clear * - hsp0 hf_le; bv_omega
  have h580_24 : ((rb0.sp - 3040#64) + 0x580#64).toNat + 24 ≤ 2 ^ 64 := by clear * - hf_le; bv_omega
  have _ := h580_ne; have _ := h580_al; have _ := h580_24
  have hr_max : rName.length ≤ MAX_MALLOC_REQ := by unfold MAX_MALLOC_REQ; omega
  sym_steps to 0x42c
  sym_call (string_clone_vec_ok m remotePtr ((rb0.sp - 3040#64) + 0x580#64) dqR rName pa sa hs.runtime hs.runtimeCtx hm)
  have hcsCl := ‹CalleeSavedPreserved _ _›; sym_open_inv as ⟨pa1, sa1, hpa1, hsa1⟩
  refine reaches_apply_sub (relocHead_vecU8 m.Block rName ((rb0.sp - 3040#64) + 0x580#64) (sretPtr + 8#64) (by bv_omega)) (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨wVec0, bsVec16, _, hlVec16⟩
  have hvec16 : ptsTo (((rb0.sp - 3040#64) + 0x580#64) + 8#64) .full bsVec16 =
      (ptsToU64 ((rb0.sp - 3040#64) + 0x588#64) .full (word64OfBytesLE bsVec16 0) ∗ ptsToU64 ((rb0.sp - 3040#64) + 0x590#64) .full (word64OfBytesLE (bsVec16.drop 8) 0)) := by
    rw [split_ptsTo_word64 (((rb0.sp - 3040#64) + 0x580#64) + 8#64) (n := 8) hlVec16, split_ptsTo_word64 ((((rb0.sp - 3040#64) + 0x580#64) + 8#64) + 8#64) (n := 0) (by simp [hlVec16]),
      show (bsVec16.drop 8).drop 8 = [] by apply List.eq_nil_of_length_eq_zero; simp [hlVec16], AtomSep.ptsTo_nil, sepConj_emp]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_apply_sub (Entails.of_eq hvec16) (by sep_frame; exact Entails.rfl) ?_
  sym_steps to 0x454; sym_bind_regs r454
  refine reaches_apply_sub (merge_snf_tail16 ((rb0.sp - 3040#64) + 0x598#64) rDev _ hpad7) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  sym_steps to 0x5cc; sym_bind_regs r5cc; let vtDisp := pl.atomAddr lanon_0e93aae8a0e82aa84a1b3de7af9ca450_122AtomId
  obtain ⟨hl40, hb0, hb8, hb16, hb32, hspe⟩ := snf_spe_pack (block := m.Block) (sretPtr := sretPtr) (wVec0 := wVec0) (vtDisp := vtDisp) (rName := rName) (rDev := rDev) hsret_248 hlVec16 hpad7
  have hb16' := hb16.trans (congrArg (word128OfBytesLE · 0) (List.append_assoc [rDev] pad7 (leBytes64 vtDisp)))
  have hb32' : word64OfBytesLE ((bsVec16 ++ ([rDev] ++ pad7 ++ leBytes64 vtDisp) ++ leBytes64 15#64).drop 32) 0 = BitVec.zeroExtend 64 (BitVec.truncate 32 15#64) := hb32
  f_u64 ((rb0.sp - 3040#64) + 0x580#64); f_u64 ((rb0.sp - 3040#64) + 0x588#64); f_u64 ((rb0.sp - 3040#64) + 0x590#64)
  f_pts ((rb0.sp - 3040#64) + 0x598#64) 16 rfl; f_pts ((rb0.sp - 3040#64) + 0x6f8#64) 312 hl312; f_pair24 ((rb0.sp - 3040#64) + 0x830#64)
  merge_seg ((rb0.sp - 3040#64) + 0x578#64) [8, 8, 8, 8, 16, 0x150, 312, 24, 0x188]
  have hpack_addr : (RustVecU8Own m.Block remotePtr dqR rName ∗ ptsToU8 (remotePtr + 24#64) dqR rDev ∗ ptsTo (remotePtr + 25#64) dqR addrPad7) ⊢ CliAddressOwn m.Block remotePtr dqR rName rDev := by
    dsimp only [CliAddressOwn]; refine Entails.trans ?_ (sepExists_intro _ addrPad7); rw [pure_eq_emp ⟨hrem_32, haddrPad7⟩, emp_sepConj]; sep_frame
  refine reaches_apply_sub hpack_addr (by sep_frame; exact Entails.rfl) ?_
  have hsimd1 : SimdCsEq rb0 r5cc := by dsimp only [SimdCsEq, r5cc]; exact simdCsEq_trans_cs hsimd hcsCl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact Reaches.mono_pre (by rw [← hb16', ← hb32']; dsimp only [EncryptLocals, ptsToU128, ptsToU64]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm)
    (encrypt_epilogue_err (m := m) (rb := r5cc) (ptPtr := ptPtr) (ptLen := ptLen) (remotePtr := remotePtr) (localPtr := localPtr) (sessPtr := sessPtr) (idPtr := idPtr)
      (otrFlag := 0#8) (futPtr := futPtr0) (futVt := pl.atomAddr loadSessionFutVtAtom.id) (wakerVt := wakerVt)
      (bs40 := bsVec16 ++ ([rDev] ++ pad7 ++ leBytes64 vtDisp) ++ leBytes64 15#64)
      (SpeHeap := (ptsToU64 (sretPtr + 8#64) .full wVec0 ∗ ptsTo ((sretPtr + 8#64) + 8#64) .full bsVec16) -∗ RustVecU8Own m.Block (sretPtr + 8#64) .full rName)
      (Frame := CliAddressOwn m.Block remotePtr dqR rName rDev ∗ m.Heap pa1 sa1 ∗ Frame)
      hctx hsp0 hf_le hsret_al hsret_248 hl40 rfl rfl rfl rfl hb0.symm hb8.symm hsimd1 hspe
      (Entails.trans (by sep_perm) (hwand pa1 sa1 (by clear * - hpc hrName_le hpa1; omega) (by clear * - hsc hsa1; omega))))

set_option maxHeartbeats 400000 in
private theorem encrypt_snf_curr_none_158 {rb0 rb : MachineRegs} {rem pa sa : Nat}
    {sretPtr ptPtr ptLen remotePtr localPtr sessPtr idPtr futPtr0 wakerVt prevBuf w5b0 : BitVec 64} {prevCap : Nat} {q5a0 : BitVec 128} {dqR : Dfrac} {rName bs312 : List (BitVec 8)} {rDev : BitVec 8}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3040 ≤ rb0.sp.toNat) (hrem : 96 + m.mallocStackNeed + m.freeStackNeed ≤ rem) (hsret_al : sretPtr.toNat % 8 = 0) (hsret_248 : sretPtr.toNat + 248 ≤ 2 ^ 64)
    (hrem_ne : remotePtr ≠ 0#64) (hrem_al : remotePtr.toNat % 8 = 0) (hrName_le : rName.length ≤ 8180) (hl312 : bs312.length = 312) (hpv63 : prevCap < 2 ^ 63) (hpv24 : 24 * prevCap < 2 ^ 63) (hpvNe : prevBuf ≠ 0#64) (hpvAl : prevBuf.toNat % 8 = 0) (hpvBnd : prevBuf.toNat + 24 * prevCap ≤ 2 ^ 64)
    (hpa : 1093620 ≤ pa) (hsa : 64 ≤ sa) (hsp : rb.sp = rb0.sp - 3040#64) (hx19 : rb.x19 = sretPtr) (hx21 : rb.x21 = 0#64) (hx23 : rb.x23 = vecNoneNicheWord) (hx24 : rb.x24 = BitVec.ofNat 64 prevCap)
    (hx25 : rb.x25 = (rb0.sp - 3040#64) + 0x580#64) (hx27 : rb.x27 = prevBuf) (hx28 : rb.x28 = (rb0.sp - 3040#64) + 0x4a0#64) (hx29 : rb.x29 = (rb0.sp - 3040#64) + 0xb80#64) (hsimd : SimdCsEq rb0 rb)
    (hwand : ∀ pa2 sa2, pa - 1093620 ≤ pa2 → sa - 64 ≤ sa2 → PollReadyCiphertextResultOwn m.Block sretPtr none ∗ CliAddressOwn m.Block remotePtr dqR rName rDev ∗ m.Heap pa2 sa2 ∗ Frame ⊢ Out) :
    let spF := rb0.sp - 3040#64
    Reaches onExit (pl.atomAddr encryptAtom.id + 0x158#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 248 ∗ ptsToUninit spF 0x58 ∗ EncryptLocals pl spF ptPtr ptLen remotePtr localPtr sessPtr idPtr ∗ ptsToUninit (spF + 0x110#64) 0x358 ∗
        EncryptPollSlots spF 0#8 futPtr0 (pl.atomAddr loadSessionFutVtAtom.id) wakerVt ∗ ptsToUninit (spF + 0x4a0#64) 216 ∗ ptsToUninit (spF + 0x578#64) 8 ∗ ptsToUninit (spF + 0x580#64) 0x178 ∗
        ptsTo (spF + 0x6f8#64) .full bs312 ∗ ptsToU128 (spF + 0x830#64) .full q5a0 ∗ ptsToU64 (spF + 0x840#64) .full w5b0 ∗ ptsToUninit (spF + 0x848#64) 0x338 ∗ SavedRegs96 (spF + 0xb80#64) rb0 ∗
        (if prevCap = 0 then emp else ptsToUninit prevBuf (24 * prevCap) ∗ m.Block prevBuf (24 * prevCap)) ∗ CliAddressOwn m.Block remotePtr dqR rName rDev ∗ m.Heap pa sa ∗ Frame) (EncryptExitPost rb0 rem Out) := by
  have hcode := ctx_encrypt_code hctx; have hven_mc := hpl.no_veneers encryptAtom.id 0x1b8
  have hven_cl := hpl.no_veneers encryptAtom.id 0x1d0; have _ := hcode; have _ := hven_mc; have _ := hven_cl; intro spF
  have hpc := mallocPhysCost_le_linear rName.length; have hsc := mallocSlotsCost_le_const rName.length; have _ := hrName_le
  split_seg spF [0x50, 8]; split_seg (spF + 0x110#64) [16, 16, 16, 8, 312, 488]
  split_seg (spF + 0x580#64) [24, 1, 7, 8, 0x150]; split_seg (spF + 0x848#64) [0x188, 16, 8, 192, 0x58, 16, 8, 0x68]
  refine reaches_materialize_uninit (spF + 0x599#64) 7 (by sep_frame; exact Entails.rfl) fun pad7 hpad7 => ?_
  dsimp only [CliAddressOwn]; sym_open_inv as ⟨addrPad7, hrem_32, haddrPad7⟩
  have hw24_ne2 : BitVec.ofNat 64 prevCap + 2#64 ≠ 0#64 := by
    apply neg2_add2_ne_zero_iff; intro heq; have h := congrArg BitVec.toNat heq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), show resultOkNeg2Word.toNat = 2 ^ 64 - 2 by decide] at h; omega
  have hw24_ne1 : BitVec.ofNat 64 prevCap + 1#64 ≠ 0#64 := ss_cap_ne_neg1 hpv63
  have hr : rb = { rb with sp := spF, x19 := sretPtr, x21 := 0#64, x23 := vecNoneNicheWord, x24 := BitVec.ofNat 64 prevCap, x25 := spF + 0x580#64, x27 := prevBuf, x28 := spF + 0x4a0#64, x29 := spF + 0xb80#64 } := by
    cases rb; simp_all only [spF]
  rw [hr]; dsimp only [EncryptLocals, spF]; sym_steps to 0x160; sym_branch hb2
  · sym_steps to 0x180; sym_branch hb1
    · exact False.elim (hw24_ne1 (beq_iff_eq.mp hb1))
    · sym_steps to 0x1b8
      have hmc_pure := memcpy_u8_pure (n := 312) (dst := ((rb0.sp - 3040#64) + 0x58#64) + 0xf0#64) (src := (rb0.sp - 3040#64) + 0x6f8#64) (by decide) (by clear * - hf_le; bv_omega) (by clear * - hf_le; bv_omega)
      have _ := hl312; have _ := hmc_pure.1; have _ := hmc_pure.2.1; have _ := hmc_pure.2.2
      rw [show BitVec.ofNat 64 (88 + 240) = 0x148#64 from rfl, ← hl312]
      sym_call (memcpy_in_hrm .full bs312 hpl hctx); have hcsMc := ‹CalleeSavedPreserved _ _›
      have h580_ne : (rb0.sp - 3040#64) + 0x580#64 ≠ 0#64 := by clear * - hf_le; bv_omega
      have h580_al : ((rb0.sp - 3040#64) + 0x580#64).toNat % 8 = 0 := by clear * - hsp0 hf_le; bv_omega
      have h580_24 : ((rb0.sp - 3040#64) + 0x580#64).toNat + 24 ≤ 2 ^ 64 := by clear * - hf_le; bv_omega
      have hr_max : rName.length ≤ MAX_MALLOC_REQ := by unfold MAX_MALLOC_REQ; omega
      have _ := h580_ne; have _ := h580_al; have _ := h580_24; have _ := hrem; sym_steps to 0x1d0
      sym_call (string_clone_vec_ok m remotePtr ((rb0.sp - 3040#64) + 0x580#64) dqR rName pa sa hs.runtime hs.runtimeCtx hm)
      have hcsCl := ‹CalleeSavedPreserved _ _›; sym_open_inv as ⟨pa1, sa1, hpa1, hsa1⟩
      refine reaches_apply_sub (relocHead_vecU8 m.Block rName ((rb0.sp - 3040#64) + 0x580#64) (sretPtr + 8#64) (by bv_omega)) (by sep_frame; exact Entails.rfl) ?_
      sym_open_inv as ⟨wVec0, bsVec16, hwVec0, hlVec16⟩
      have hvec16 : ptsTo (((rb0.sp - 3040#64) + 0x580#64) + 8#64) .full bsVec16 =
          (ptsToU64 ((rb0.sp - 3040#64) + 0x588#64) .full (word64OfBytesLE bsVec16 0) ∗ ptsToU64 ((rb0.sp - 3040#64) + 0x590#64) .full (word64OfBytesLE (bsVec16.drop 8) 0)) := by
        rw [split_ptsTo_word64 (((rb0.sp - 3040#64) + 0x580#64) + 8#64) (n := 8) hlVec16, split_ptsTo_word64 ((((rb0.sp - 3040#64) + 0x580#64) + 8#64) + 8#64) (n := 0) (by simp [hlVec16]),
          show (bsVec16.drop 8).drop 8 = [] by apply List.eq_nil_of_length_eq_zero; simp [hlVec16], AtomSep.ptsTo_nil, sepConj_emp]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
      refine reaches_apply_sub (Entails.of_eq hvec16) (by sep_frame; exact Entails.rfl) ?_
      sym_steps to 0x1f8
      refine reaches_apply_sub (merge_snf_tail16 ((rb0.sp - 3040#64) + 0x598#64) rDev _ hpad7) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      sym_steps to 0x208; sym_branch hbVec
      · repeat rw [← ptsToU64_pair_eq]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]; sym_steps to 0x57c; sym_bind_regs r57c
        let vtDisp := pl.atomAddr lanon_0e93aae8a0e82aa84a1b3de7af9ca450_122AtomId
        obtain ⟨hl40, hb0, hb8, hb16, hb32, hspe⟩ := snf_spe_pack (block := m.Block) (sretPtr := sretPtr) (wVec0 := wVec0) (vtDisp := vtDisp) (rName := rName) (rDev := rDev) hsret_248 hlVec16 hpad7
        have hb16' := hb16.trans (congrArg (word128OfBytesLE · 0) (List.append_assoc [rDev] pad7 (leBytes64 vtDisp)))
        have hb32' : word64OfBytesLE ((bsVec16 ++ ([rDev] ++ pad7 ++ leBytes64 vtDisp) ++ leBytes64 15#64).drop 32) 0 = BitVec.zeroExtend 64 (BitVec.truncate 32 15#64) := hb32
        have hpack_addr : (RustVecU8Own m.Block remotePtr dqR rName ∗ ptsToU8 (remotePtr + 24#64) dqR rDev ∗ ptsTo (remotePtr + 25#64) dqR addrPad7) ⊢ CliAddressOwn m.Block remotePtr dqR rName rDev := by
          dsimp only [CliAddressOwn]; refine Entails.trans ?_ (sepExists_intro _ addrPad7); rw [pure_eq_emp ⟨hrem_32, haddrPad7⟩, emp_sepConj]; sep_frame
        refine reaches_apply_sub (pack_empty_prev_vec (p := (rb0.sp - 3040#64) + 0x110#64) (by clear * - hf_le; bv_omega) hpv63 hpv24 hpvNe hpvAl hpvBnd)
          (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) (reaches_apply_sub hpack_addr (by sep_frame; exact Entails.rfl) ?_)
        f_u64 ((rb0.sp - 3040#64) + 0x50#64); f_u64 ((rb0.sp - 3040#64) + 0x128#64); f_pair24 ((rb0.sp - 3040#64) + 0x130#64); f_pts ((rb0.sp - 3040#64) + 0x148#64) 312 hl312
        f_u64 ((rb0.sp - 3040#64) + 0x580#64); f_u64 ((rb0.sp - 3040#64) + 0x588#64); f_u64 ((rb0.sp - 3040#64) + 0x590#64)
        f_pts ((rb0.sp - 3040#64) + 0x598#64) 16 rfl; f_pts ((rb0.sp - 3040#64) + 0x6f8#64) 312 hl312
        f_pair24 ((rb0.sp - 3040#64) + 0x830#64); f_pair24 ((rb0.sp - 3040#64) + 0xb00#64)
        merge_seg (rb0.sp - 3040#64) [0x50, 8]; merge_seg ((rb0.sp - 3040#64) + 0x128#64) [8, 24, 312, 488]
        merge_seg ((rb0.sp - 3040#64) + 0x578#64) [8, 8, 8, 8, 16, 0x150, 312, 24, 0x188]; merge_seg ((rb0.sp - 3040#64) + 0xaa8#64) [0x58, 24, 0x68]
        have hsimd2 : SimdCsEq rb0 r57c := by
          dsimp only [SimdCsEq, r57c]; exact simdCsEq_trans_cs (simdCsEq_trans_cs hsimd hcsMc ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) hcsCl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact Reaches.mono_pre (by rw [← hb16', ← hb32']; dsimp only [EncryptLocals, ptsToU128, ptsToU64]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm)
          (encrypt_drop_prev_epilogue_57c (rb0 := rb0) (rb := r57c) (rem := rem) (pa := pa1) (sa := sa1) (ptPtr := ptPtr) (ptLen := ptLen) (remotePtr := remotePtr) (localPtr := localPtr)
            (sessPtr := sessPtr) (idPtr := idPtr) (futPtr := futPtr0) (futVt := pl.atomAddr loadSessionFutVtAtom.id) (wakerVt := wakerVt)
            (bs40 := bsVec16 ++ ([rDev] ++ pad7 ++ leBytes64 vtDisp) ++ leBytes64 15#64)
            (SpeHeap := (ptsToU64 (sretPtr + 8#64) .full wVec0 ∗ ptsTo ((sretPtr + 8#64) + 8#64) .full bsVec16) -∗ RustVecU8Own m.Block (sretPtr + 8#64) .full rName)
            (Frame := CliAddressOwn m.Block remotePtr dqR rName rDev ∗ Frame)
            hpl hctx hs.runtimeCtx hm hsp0 hf_le (by clear * - hrem; omega) hsret_al hsret_248 hl40
            rfl rfl hb0.symm hb8.symm rfl rfl hsimd2 hspe (Entails.trans (by sep_perm) (hwand pa1 sa1 (by clear * - hpc hrName_le hpa1; omega) (by clear * - hsc hsa1; omega))))
      · exact False.elim (neg2_add2_ne_zero_iff hwVec0.2.1 (bne_eq_false_iff_eq.mp hbVec))
  · exact False.elim (hw24_ne2 (bne_eq_false_iff_eq.mp hb2))

private theorem encrypt_load_err_158 {rb0 rb : MachineRegs} {rem : Nat}
    {sretPtr ptPtr ptLen remotePtr localPtr sessPtr idPtr futPtr0 wakerVt wSpe : BitVec 64} {bs40 bs312 : List (BitVec 8)} {SpeHeap : SepProp}
    (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3040 ≤ rb0.sp.toNat) (hsret_al : sretPtr.toNat % 8 = 0) (hsret_248 : sretPtr.toNat + 248 ≤ 2 ^ 64) (hl40 : bs40.length = 40) (hl312 : bs312.length = 312)
    (hsp : rb.sp = rb0.sp - 3040#64) (hx19 : rb.x19 = sretPtr) (hx21 : rb.x21 = word64OfBytesLE bs40 0) (hx23 : rb.x23 = word64OfBytesLE (bs40.drop 8) 0) (hx24 : rb.x24 = resultOkNeg2Word) (hx25 : rb.x25 = (rb0.sp - 3040#64) + 0x580#64)
    (hx27 : rb.x27 = wSpe) (hx28 : rb.x28 = (rb0.sp - 3040#64) + 0x4a0#64) (hsimd : SimdCsEq rb0 rb)
    (hspe : (ptsToU64 (sretPtr + 8#64) .full wSpe ∗ ptsTo (sretPtr + 16#64) .full bs40) ∗ SpeHeap ⊢ SignalProtocolErrorAnyOwn m.Block (sretPtr + 8#64) .full)
    (hwand : PollReadyCiphertextResultOwn m.Block sretPtr none ∗ Frame ⊢ Out) :
    let spF := rb0.sp - 3040#64
    Reaches onExit (pl.atomAddr encryptAtom.id + 0x158#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 248 ∗ ptsToUninit spF 0x58 ∗ EncryptLocals pl spF ptPtr ptLen remotePtr localPtr sessPtr idPtr ∗ ptsToUninit (spF + 0x110#64) 0x358 ∗
        EncryptPollSlots spF 0#8 futPtr0 (pl.atomAddr loadSessionFutVtAtom.id) wakerVt ∗ ptsToUninit (spF + 0x4a0#64) 216 ∗ ptsToUninit (spF + 0x578#64) 8 ∗ ptsToUninit (spF + 0x580#64) 0x178 ∗ ptsTo (spF + 0x6f8#64) .full bs312 ∗
        ptsToU128 (spF + 0x830#64) .full (word128OfBytesLE (bs40.drop 16) 0) ∗ ptsToU64 (spF + 0x840#64) .full (word64OfBytesLE (bs40.drop 32) 0) ∗ ptsToUninit (spF + 0x848#64) 0x338 ∗ SavedRegs96 (spF + 0xb80#64) rb0 ∗ SpeHeap ∗ Frame)
      (EncryptExitPost rb0 rem Out) := by
  have hcode := ctx_encrypt_code hctx; have _ := hcode; intro spF
  split_seg (spF + 0x848#64) [0x188, 16, 8, 192, 0xd8]
  have hr : rb = { rb with sp := spF, x19 := sretPtr, x21 := word64OfBytesLE bs40 0, x23 := word64OfBytesLE (bs40.drop 8) 0, x24 := resultOkNeg2Word, x25 := spF + 0x580#64, x27 := wSpe, x28 := spF + 0x4a0#64 } := by
    cases rb; simp_all only [spF]
  rw [hr]; unfold EncryptExitPost; dsimp only [spF]; sym_steps to 0x5cc; sym_bind_regs r5cc
  f_pts ((rb0.sp - 3040#64) + 0x6f8#64) 312 hl312; f_pair24 ((rb0.sp - 3040#64) + 0x830#64)
  merge_seg ((rb0.sp - 3040#64) + 0x578#64) [8, 0x178, 312, 24, 0x188]
  exact Reaches.mono_pre (by sep_frame)
    (encrypt_epilogue_err (m := m) (rb := r5cc) (ptPtr := ptPtr) (ptLen := ptLen) (remotePtr := remotePtr) (localPtr := localPtr) (sessPtr := sessPtr) (idPtr := idPtr)
      (otrFlag := 0#8) (futPtr := futPtr0) (futVt := pl.atomAddr loadSessionFutVtAtom.id) (wakerVt := wakerVt) (SpeHeap := SpeHeap) (Frame := Frame)
      hctx hsp0 hf_le hsret_al hsret_248 hl40 rfl rfl rfl rfl rfl rfl (by dsimp only [SimdCsEq, r5cc]; exact hsimd) hspe hwand)

set_option maxHeartbeats 400000 in
private theorem encrypt_loaded_some_sd_158 {rb0 rb : MachineRegs} {rem : Nat}
    {sretPtr ptPtr ptLen remotePtr localPtr sessPtr idPtr prevBuf wSd0 : BitVec 64}
    {prevCap : Nat} {bs336 : List (BitVec 8)} {sd : ProtoSessionData} {post : BitVec 64 → SepProp}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3040 ≤ rb0.sp.toNat) (hl336 : bs336.length = 336) (hwSd0 : IsVecCapWord wSd0)
    (hpv63 : prevCap < 2 ^ 63) (hpv24 : 24 * prevCap < 2 ^ 63) (hpvNe : prevBuf ≠ 0#64) (hpvAl : prevBuf.toNat % 8 = 0) (hpvBnd : prevBuf.toNat + 24 * prevCap ≤ 2 ^ 64)
    (hsp : rb.sp = rb0.sp - 3040#64) (hx19 : rb.x19 = sretPtr) (hx21 : rb.x21 = 0#64) (hx23 : rb.x23 = wSd0) (hx24 : rb.x24 = BitVec.ofNat 64 prevCap)
    (hx25 : rb.x25 = (rb0.sp - 3040#64) + 0x580#64) (hx27 : rb.x27 = prevBuf) (hx28 : rb.x28 = (rb0.sp - 3040#64) + 0x4a0#64) (hx29 : rb.x29 = (rb0.sp - 3040#64) + 0xb80#64) (hsimd : SimdCsEq rb0 rb)
    (hcont : ∀ r20c : MachineRegs, r20c.sp = rb0.sp - 3040#64 → r20c.x19 = sretPtr → r20c.x20 = (rb0.sp - 3040#64) + 0x58#64 →
      r20c.x21 = (rb0.sp - 3040#64) + 0x128#64 → r20c.x25 = (rb0.sp - 3040#64) + 0x580#64 →
      r20c.x26 = (rb0.sp - 3040#64) + 0x9d0#64 → r20c.x28 = (rb0.sp - 3040#64) + 0x4a0#64 →
      r20c.x29 = (rb0.sp - 3040#64) + 0xb80#64 → SimdCsEq rb0 r20c →
      let spF := rb0.sp - 3040#64
      Reaches onExit (pl.atomAddr encryptAtom.id + 0x20c#64)
        (ctx ∗ regsOwn r20c ∗ StackBelow spF rem ∗ ptsToUninit spF 0x50 ∗ ptsToU64 (spF + 0x50#64) .full (spF + 0x128#64) ∗ EncryptLocals pl spF ptPtr ptLen remotePtr localPtr sessPtr idPtr ∗
          RustVecVecU8Own m.Block (spF + 0x110#64) .full [] ∗ SessionStructureOwn m.Block (spF + 0x128#64) .full sd ∗ ptsToUninit (spF + 0x280#64) 488 ∗ ptsToUninit (spF + 0x580#64) 0x600 ∗ Frame) post) :
    let spF := rb0.sp - 3040#64
    Reaches onExit (pl.atomAddr encryptAtom.id + 0x158#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit spF 0x58 ∗ EncryptLocals pl spF ptPtr ptLen remotePtr localPtr sessPtr idPtr ∗ ptsToUninit (spF + 0x110#64) 0x358 ∗ ptsToUninit (spF + 0x580#64) 0x178 ∗ ptsTo (spF + 0x6f8#64) .full (bs336.drop 24) ∗
        ptsToU128 (spF + 0x830#64) .full (word128OfBytesLE bs336 0) ∗ ptsToU64 (spF + 0x840#64) .full (word64OfBytesLE (bs336.drop 16) 0) ∗ ptsToUninit (spF + 0x848#64) 0x338 ∗
        (if prevCap = 0 then emp else ptsToUninit prevBuf (24 * prevCap) ∗ m.Block prevBuf (24 * prevCap)) ∗ ((ptsToU64 (spF + 0x128#64) .full wSd0 ∗ ptsTo ((spF + 0x128#64) + 8#64) .full bs336) -∗ SessionStructureOwn m.Block (spF + 0x128#64) .full sd) ∗ Frame) post := by
  have hcode := ctx_encrypt_code hctx; have hven_mc := hpl.no_veneers encryptAtom.id 0x1b8; have _ := hcode; have _ := hven_mc; intro spF
  have hl312 : (bs336.drop 24).length = 312 := by simp [hl336]
  split_seg spF [0x50, 8]; split_seg (spF + 0x110#64) [16, 16, 16, 8, 312, 488]
  have hw24_ne2 : BitVec.ofNat 64 prevCap + 2#64 ≠ 0#64 := by
    apply neg2_add2_ne_zero_iff; intro heq; have h := congrArg BitVec.toNat heq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), show resultOkNeg2Word.toNat = 2 ^ 64 - 2 by decide] at h; omega
  have hw24_ne1 : BitVec.ofNat 64 prevCap + 1#64 ≠ 0#64 := ss_cap_ne_neg1 hpv63
  have hr : rb = { rb with sp := spF, x19 := sretPtr, x21 := 0#64, x23 := wSd0, x24 := BitVec.ofNat 64 prevCap, x25 := spF + 0x580#64, x27 := prevBuf, x28 := spF + 0x4a0#64, x29 := spF + 0xb80#64 } := by
    cases rb; simp_all only [spF]
  rw [hr]; dsimp only [EncryptLocals, spF]; sym_steps to 0x160; sym_branch hb2
  · sym_steps to 0x180; sym_branch hb1
    · exact False.elim (hw24_ne1 (beq_iff_eq.mp hb1))
    · sym_steps to 0x1b8
      have hmc_pure := memcpy_u8_pure (n := 312) (dst := ((rb0.sp - 3040#64) + 0x58#64) + 0xf0#64) (src := (rb0.sp - 3040#64) + 0x6f8#64) (by decide) (by clear * - hf_le; bv_omega) (by clear * - hf_le; bv_omega)
      have _ := hl312; have _ := hmc_pure.1; have _ := hmc_pure.2.1; have _ := hmc_pure.2.2
      rw [show BitVec.ofNat 64 (88 + 240) = 0x148#64 from rfl, ← hl312]
      sym_call (memcpy_in_hrm .full (bs336.drop 24) hpl hctx); have hcsMc := ‹CalleeSavedPreserved _ _›
      sym_steps to 0x1c4; sym_branch hbSd
      · sym_bind_regs r20c; repeat rw [← ptsToU64_pair_eq]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
        have hpack_336 := (split_ptsTo_24_tail ((rb0.sp - 3040#64) + 0x130#64) hl336).symm; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpack_336
        refine reaches_apply_sub (pack_empty_prev_vec (p := (rb0.sp - 3040#64) + 0x110#64) (by clear * - hf_le; bv_omega) hpv63 hpv24 hpvNe hpvAl hpvBnd)
          (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl)
          (reaches_apply_sub (Entails.of_eq hpack_336) (by sep_frame; exact Entails.rfl)
            (reaches_apply_sub (sepImp_mp_swap (ptsToU64 ((rb0.sp - 3040#64) + 0x128#64) .full wSd0 ∗ ptsTo ((rb0.sp - 3040#64) + 0x130#64) .full bs336) (SessionStructureOwn m.Block ((rb0.sp - 3040#64) + 0x128#64) .full sd)) (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_))
        f_pts ((rb0.sp - 3040#64) + 0x6f8#64) 312 hl312; f_pair24 ((rb0.sp - 3040#64) + 0x830#64)
        merge_seg ((rb0.sp - 3040#64) + 0x580#64) [0x178, 312, 24, 0x338]
        have hsimd1 : SimdCsEq rb0 r20c := by dsimp only [SimdCsEq, r20c]; exact simdCsEq_trans_cs hsimd hcsMc ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact Reaches.mono_pre (by dsimp only [EncryptLocals, ptsToU64]; sep_frame) (hcont r20c rfl rfl rfl rfl rfl rfl rfl rfl hsimd1)
      · exact False.elim (isVecCapWord_add_one_ne_zero hwSd0 (bne_eq_false_iff_eq.mp hbSd))
  · exact False.elim (hw24_ne2 (bne_eq_false_iff_eq.mp hb2))

/-! ## 4. Entry Prologue (`+0x000..+0x0ac`) & Top-Level `ratchet_encrypt_ok` -/

set_option maxHeartbeats 400000 in
private theorem enc_prologue_to_0ac (m : MallocngIface onExit pl) (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    {rb0 : MachineRegs} {rem physAvail slotsAvail : Nat} {sretPtr ptPtr ptLen remotePtr localPtr sessPtr idPtr : BitVec 64} {dqR dqFs dqSp : Dfrac} {entries : FsPath → Option FsEntry}
    {rName : List (BitVec 8)} {rDev : BitVec 8} {chSess : DirChanges} {post : BitVec 64 → SepProp} (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3040 ≤ rb0.sp.toNat) (hrem : max (32 + m.mallocStackNeed) sops.pollStack ≤ rem)
    (hrName_le : rName.length ≤ 8180) (hdvr_sess : DirValidRead entries sessionsDirBytes chSess (addressTextBytes rName rDev))
    (hdeser : ∀ bs, dirGetOpt entries sessionsDirBytes chSess (addressTextBytes rName rDev) = some bs → bs ≠ [] → sops.sessDeserBounded bs)
    (hpa : mallocPhysCost 24 + sops.sessPollPhys ≤ physAvail) (hsa : mallocSlotsCost 24 + sops.sessPollSlots ≤ slotsAvail)
    (hk : ∀ (futPtr0 : BitVec 64) (rOut : MachineRegs) (paL saL : Nat), physAvail - mallocPhysCost 24 - sops.sessPollPhys ≤ paL →
      slotsAvail - mallocSlotsCost 24 - sops.sessPollSlots ≤ saL → rOut.sp = rb0.sp - 3040#64 → rOut.x19 = sretPtr →
      rOut.x20 = (rb0.sp - 3040#64) + 0x580#64 → rOut.x29 = (rb0.sp - 3040#64) + 0xb80#64 → SimdCsEq rb0 rOut →
      let spF := rb0.sp - 3040#64; let wakerVt := pl.atomAddr lanon_0e93aae8a0e82aa84a1b3de7af9ca450_8Atom.id
      Reaches onExit (pl.atomAddr encryptAtom.id + 0x0ac#64)
        (ctx ∗ regsOwn rOut ∗ StackBelow spF rem ∗ ptsToUninit spF 0x58 ∗ EncryptLocals pl spF ptPtr ptLen remotePtr localPtr sessPtr idPtr ∗ ptsToUninit (spF + 0x110#64) 0x358 ∗ EncryptPollSlots spF 0#8 futPtr0 (pl.atomAddr loadSessionFutVtAtom.id) wakerVt ∗
          ptsToUninit (spF + 0x4a0#64) 216 ∗ ptsToUninit (spF + 0x578#64) 8 ∗ LoadSessionPollResultOwn m.Block (spF + 0x580#64) (evalLoadSession sops.sessDec entries chSess rName rDev) ∗ ptsToUninit (spF + 0x6f0#64) 0x490 ∗ SavedRegs96 (spF + 0xb80#64) rb0 ∗ BoxedFuture24AddrOwn m.Block futPtr0 sessPtr remotePtr 1#8 ∗
          ptsToU64 rb0.sp dqSp 0#64 ∗ ptsToU32 (rb0.sp + 8#64) dqSp 0#32 ∗ DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗ CliAddressRef m.Block remotePtr dqR rName rDev ∗
          (CliAddressRef m.Block remotePtr dqR rName rDev -∗ CliAddressOwn m.Block remotePtr dqR rName rDev) ∗ openatCap ∗ fsEntries dqFs entries ∗ m.Heap paL saL ∗ Frame) post) :
    Reaches onExit (pl.atomAddr encryptAtom.id)
      (ctx ∗ regsOwn { rb0 with x0 := ptPtr, x1 := ptLen, x2 := remotePtr, x3 := localPtr, x4 := sessPtr, x5 := pl.atomAddr sessionStoreVtAtom.id, x6 := idPtr, x7 := pl.atomAddr identityStoreVtAtom.id, x8 := sretPtr } ∗ StackBelow rb0.sp (3040 + rem) ∗
        ptsToU64 rb0.sp dqSp 0#64 ∗ ptsToU32 (rb0.sp + 8#64) dqSp 0#32 ∗ CliAddressOwn m.Block remotePtr dqR rName rDev ∗ DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗ openatCap ∗ fsEntries dqFs entries ∗ m.Heap physAvail slotsAvail ∗ Frame) post := by
  have hcode := ctx_encrypt_code hctx; have _ := hcode; have _ := hrem
  let spF := rb0.sp - 3040#64; have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; clear * - hsp0 hf_le; bv_omega
  sym_stack_alloc 3040
  have heq60 : spF + 0xb80#64 = rb0.sp - 0x60#64 := by dsimp only [spF]; bv_omega
  split_seg spF [8, 0x50, 8, 4, 4, 16, 16, 16, 16, 16, 16, 16, 16, 16, 4, 4, 16, 0x358, 2, 6, 8, 8, 8, 8, 8, 8, 216, 8, 368, 0x490, 0x60]
  rw [heq60]; split_seg (rb0.sp - 0x60#64) [16, 16, 16, 16, 16, 16]; clean_ctx ctx
  refine reaches_pers_extract (vt_slot_load_session hctx) ?_; sym_open_inv as ⟨_⟩
  rw [show pl.atomAddr encryptAtom.id = pl.atomAddr encryptAtom.id + 0#64 from (BitVec.add_zero _).symm]
  sym_steps 8; rw [show (rb0.sp - 0x60#64) - 0xb80#64 = spF by dsimp only [spF]; clear * - hf_le; bv_omega]
  sym_steps 27; sym_step; sym_bind_regs rCallL; clean_ctx ctx
  rw [show (rb0.sp - 0x60#64) - 0x11#64 = spF + 0xb6f#64 by dsimp only [spF]; clear * - hf_le; bv_omega, show rb0.sp - 0x60#64 = spF + 0xb80#64 by dsimp only [spF]; clear * - hf_le; bv_omega]
  have h468_sp : ptsTo (spF + 0x468#64) .full (leBytes16 0#16) = (ptsToU8 (spF + 0x468#64) .full 0#8 ∗ ptsToU8 (spF + 0x469#64) .full 0#8) := by
    have ha := ptsTo_append (addr := spF + 0x468#64) (dq := .full) (bs1 := [0#8]) (bs2 := [0#8]) (by decide)
    rw [show ([0#8] ++ [0#8] : List (BitVec 8)) = leBytes16 0#16 from rfl, show BitVec.ofNat 64 ([0#8] : List (BitVec 8)).length = 1#64 from rfl, add_off spF 0x468#64 1#64 0x469#64] at ha; exact ha
  f_u64 spF; merge_seg spF [8, 0x50]; refine reaches_apply_sub (Entails.of_eq h468_sp) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_blr_call (rb := rCallL) (cap := rem) (nextPc := pl.atomAddr encryptAtom.id + 0x090#64)
    (hs.load_session_ok sessPtr remotePtr physAvail slotsAvail) hspF_al rfl
    (by dsimp only [loadSessionSpec, boxed24AddrTraitSpec]; omega)
    (by dsimp only [loadSessionSpec, boxed24AddrTraitSpec]; rw [show rCallL.sp = spF from rfl, pure_eq_emp ⟨rfl, rfl, by omega, by omega⟩, emp_sepConj]; sep_frame; exact Entails.rfl)
    fun rRet1 hcs1 => ?_
  rw [show rCallL.sp = spF from rfl]; dsimp only [loadSessionSpec, boxed24AddrTraitSpec]; sym_open_inv as ⟨hvtL⟩
  refine reaches_pers_extract hs.vt_load_session ?_; dsimp only [DynFutureVtableLoaded]; sym_open_inv as ⟨_⟩
  have l1_sp := hcs1.sp_eq; have l1_19 := hcs1.x19_eq; have l1_29 := hcs1.x29_eq
  have hrL1 : rRet1 = { rRet1 with sp := spF, x1 := pl.atomAddr loadSessionFutVtAtom.id } := by
    cases rRet1; dsimp only [rCallL] at l1_sp hvtL ⊢; rw [l1_sp, hvtL]
  rw [hrL1]; sym_steps 6; sym_step; sym_bind_regs rPollL; clean_ctx ctx
  sep_rw [cliAddressOwn_as_ref m.Block remotePtr dqR rName rDev]
  have hs580_al : (spF + 0x580#64).toNat % 8 = 0 := by dsimp only [spF]; clear * - hsp0 hf_le; bv_omega
  have hs580_368 : (spF + 0x580#64).toNat + 368 ≤ 2 ^ 64 := by dsimp only [spF]; clear * - hf_le; bv_omega
  refine reaches_blr_call (rb := rPollL) (cap := rem) (nextPc := pl.atomAddr encryptAtom.id + 0x0ac#64)
    (hs.poll_load_session_ok (spF + 0x580#64) rRet1.x0 sessPtr remotePtr .full dqR dqFs entries chSess rName rDev (physAvail - mallocPhysCost 24) (slotsAvail - mallocSlotsCost 24))
    hspF_al rfl (by dsimp only [loadSessionPollSpec]; omega)
    (by dsimp only [loadSessionPollSpec]; rw [show rPollL.sp = spF from rfl, pure_eq_emp ⟨rfl, rfl, hs580_al, hs580_368, hrName_le, hdvr_sess, hdeser, by omega, by omega⟩, emp_sepConj]; sep_frame; exact Entails.rfl)
    fun rRet2 hcs2 => ?_
  rw [show rPollL.sp = spF from rfl]; dsimp only [loadSessionPollSpec]; sym_open_inv as ⟨paL, saL, hpaL, hsaL⟩
  have l2_sp := hcs2.sp_eq; have l2_19 := hcs2.x19_eq; have l2_20 := hcs2.x20_eq; have l2_29 := hcs2.x29_eq
  dsimp only [rPollL, rCallL] at l1_19 l1_29 l2_sp l2_19 l2_20 l2_29
  have hs_l2 := simdCsEq_trans_cs (simdCsEq_trans_cs (simdCsEq_refl rb0) hcs1 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) hcs2 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  clean_ctx ctx
  exact Reaches.mono_pre
    (by dsimp only [SavedRegs96, EncryptLocals, EncryptPollSlots, spF]
        simp only [← ptsToU64_pair_eq, ptsToU64, ptsToU32, show BitVec.truncate 32 0#64 = 0#32 from rfl, BitVec.add_assoc, BitVec.reduceAdd]; sep_perm)
    (hk rRet1.x0 rRet2 paL saL hpaL hsaL l2_sp (l2_19.trans l1_19) l2_20 ((l2_29.trans l1_29).trans (by clear * - hf_le; bv_omega)) hs_l2)

end EncryptAssembly

set_option maxHeartbeats 400000 in
/-- End-to-end AAPCS64 contract for `libsignal_cli_ratchet::encrypt`, parameterized over any
domain `hops.encDom` refining `ratchetEncFullDom`. -/
theorem ratchet_encrypt_of_dom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) (hops : CliHrmModelOps) (abortEnv : SepProp) {abortPre : SepProp} (sretPtr ptPtr remotePtr localPtr sessPtr idPtr nextPtr : BitVec 64)
    (dqPt dqR dqL dqFs dqTape dqSp : Dfrac) (entries : FsPath → Option FsEntry) (ptext rName : List (BitVec 8)) (rDev : BitVec 8) (lName : List (BitVec 8)) (lDev : BitVec 8)
    (chIdOwn chIdPeers chSess : DirChanges) (tape : List (BitVec 8)) (physAvail slotsAvail : Nat) (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (hproto : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre) (habort : ∀ curEntries, abortEnv ∗ fsEntries .full curEntries ⊢ abortPre := by intro curEntries; exact sepExists_intro (fun c => abortEnv ∗ fsEntries .full c) curEntries)
    (hdom : ∀ ent pt rn rd ln ld c1 c2 c3 tp, hops.encDom ent pt rn rd ln ld c1 c2 c3 tp →
      ratchetEncFullDom F K pops sops ent pt rn rd ln ld c1 c2 c3 tp)
    (heval : hops.encEval = ratchetEncEval F K pops sops := by rfl) (hphys : ratchetPhys pops sops ptext.length ≤ hops.hrmPhys ptext.length := by omega) (hslots : ratchetSlots pops sops ptext.length ≤ hops.hrmSlots ptext.length := by omega)
    (hstack : ratchetStack m.mallocStackNeed m.freeStackNeed pops sops ≤ hops.hrmStack := by omega) :
    AbiCallOk onExit (pl.symAddr ratchetEncryptSym) ctx
      (ratchetEncryptSpec m hops abortEnv sretPtr ptPtr remotePtr localPtr sessPtr idPtr nextPtr
        dqPt dqR dqL dqFs dqTape dqSp entries ptext rName rDev lName lDev
        chIdOwn chIdPeers chSess tape physAvail slotsAvail) := by
  rw [hpl.sym_encrypt]; apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  dsimp only [ratchetEncryptSpec]; rw [heval]
  refine reaches_pure_4th fun ⟨hx8, hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7, hsret_ne, hsret_al, hsret_248, hrem_ne, hrem_al, hloc_ne, hloc_al, hsess_ne, hsess_al, hid_ne, hid_al, hid_80, hpt_bnd, hpt_lt, hpan_fs, hdom_in, hpa_in, hsa_in⟩ => ?_
  have _ := hsret_ne; have _ := hloc_ne; have _ := hloc_al; have _ := hsess_ne; have _ := hsess_al; have _ := hid_ne; have _ := hid_al; have _ := hpt_bnd
  obtain ⟨⟨hrName_le, hlName_le, _, _, hval_sess, hval_id, hch_peers, hch_sess, hdeser, hload_dom⟩, hpan_all⟩ :=
    hdom entries ptext rName rDev lName lDev chIdOwn chIdPeers chSess tape hdom_in
  apply Reaches.assert_pure (φ := hops.hrmStack ≤ rb0.sp.toNat) (by dsimp only [StackBelow]; sep_frame)
  intro hsp_ge
  have hstk_lb : 16384 ≤ hops.hrmStack := by dsimp only [ratchetStack] at hstack; omega
  have hf_le : 3040 ≤ rb0.sp.toNat := by omega
  let rem := hops.hrmStack - 3040; have hrem_eq : hops.hrmStack = 3040 + rem := by omega
  have hrem_all : 256 + m.mallocStackNeed + m.freeStackNeed + pops.callStack + sops.pollStack + sops.otrStack ≤ rem := by dsimp only [ratchetStack] at hstack; omega
  have hpa_lb : ratchetPhys pops sops ptext.length ≤ physAvail := Nat.le_trans hphys hpa_in
  have hsa_lb : ratchetSlots pops sops ptext.length ≤ slotsAvail := Nat.le_trans hslots hsa_in
  simp only [ratchetPhys, ratchetSlots, show ∀ x y : Nat, x.max y = max x y from fun _ _ => rfl] at hphys hpa_lb hslots hsa_lb
  have hpc24 := mallocPhysCost_le_linear 24; have hsc24 := mallocSlotsCost_le_const 24
  let paOrig := physAvail - hops.hrmPhys ptext.length; let saOrig := slotsAvail - hops.hrmSlots ptext.length
  let PostOut : HrmEval (CiphertextMessageVal × DirChanges × DirChanges × DirChanges) → SepProp := fun res => match res with
    | .panic => ⌜False⌝
    | .err =>
      ∃ₛ (pa sa : Nat) (c1 c2 c3 : DirChanges) (np' : BitVec 64) (tp' : List (BitVec 8)), ⌜paOrig ≤ pa ∧ saOrig ≤ sa⌝ ∗ PollReadyCiphertextResultOwn m.Block sretPtr none ∗
        ptsToU64 rb0.sp dqSp 0#64 ∗ ptsToU32 (rb0.sp + 8#64) dqSp 0#32 ∗ ptsTo ptPtr dqPt ptext ∗ CliAddressOwn m.Block remotePtr dqR rName rDev ∗ CliAddressOwn m.Block localPtr dqL lName lDev ∗ DirOwn m.Block idPtr 1#64 0 .full c1 ∗
        DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full c2 ∗ DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full c3 ∗ CoinsState pl dqTape np' tp' ∗ CliHwStorageInv pl ∗ openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa sa
    | .ok (cm, c1, c2, c3) =>
      ∃ₛ (pa sa : Nat) (np' : BitVec 64) (tp' : List (BitVec 8)), ⌜paOrig ≤ pa ∧ saOrig ≤ sa⌝ ∗ PollReadyCiphertextResultOwn m.Block sretPtr (some cm) ∗ ptsToU64 rb0.sp dqSp 0#64 ∗ ptsToU32 (rb0.sp + 8#64) dqSp 0#32 ∗ ptsTo ptPtr dqPt ptext ∗
        CliAddressOwn m.Block remotePtr dqR rName rDev ∗ CliAddressOwn m.Block localPtr dqL lName lDev ∗ DirOwn m.Block idPtr 1#64 0 .full c1 ∗ DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full c2 ∗
        DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full c3 ∗ CoinsState pl dqTape np' tp' ∗ CliHwStorageInv pl ∗ openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa sa
  let evTop := ratchetEncEval F K pops sops entries ptext rName rDev lName lDev chIdOwn chIdPeers chSess tape
  have hwand_top : evTop.isPanic = false → EncryptEvalHwand m paOrig saOrig sretPtr ptPtr remotePtr localPtr sessPtr idPtr dqPt dqR dqL dqFs dqTape entries ptext rName lName rDev lDev (ptsToU64 rb0.sp dqSp 0#64 ∗ ptsToU32 (rb0.sp + 8#64) dqSp 0#32) (PostOut evTop) evTop := by
    cases evTop with
    | panic => intro hp; cases hp
    | err =>
      intro _; dsimp only [EncryptEvalHwand, PostOut]; intro pa2 sa2 c1 c2 c3 np' tp' hpa2 hsa2
      refine Entails.trans ?_ (sepExists_intro _ pa2); refine Entails.trans ?_ (sepExists_intro _ sa2)
      refine Entails.trans ?_ (sepExists_intro _ c1); refine Entails.trans ?_ (sepExists_intro _ c2)
      refine Entails.trans ?_ (sepExists_intro _ c3); refine Entails.trans ?_ (sepExists_intro _ np')
      refine Entails.trans ?_ (sepExists_intro _ tp'); rw [pure_eq_emp ⟨hpa2, hsa2⟩, emp_sepConj]; sep_perm
    | ok v =>
      intro _; rcases v with ⟨cm, c1, c2, c3⟩; dsimp only [EncryptEvalHwand, PostOut]; intro pa2 sa2 np' tp' hpa2 hsa2
      refine Entails.trans ?_ (sepExists_intro _ pa2); refine Entails.trans ?_ (sepExists_intro _ sa2)
      refine Entails.trans ?_ (sepExists_intro _ np'); refine Entails.trans ?_ (sepExists_intro _ tp')
      rw [pure_eq_emp ⟨hpa2, hsa2⟩, emp_sepConj]; sep_perm
  have hr0_eq : regsOwn rb0 = regsOwn { rb0 with
      x0 := ptPtr, x1 := BitVec.ofNat 64 ptext.length, x2 := remotePtr, x3 := localPtr, x4 := sessPtr, x5 := pl.atomAddr sessionStoreVtAtom.id, x6 := idPtr, x7 := pl.atomAddr identityStoreVtAtom.id, x8 := sretPtr } := by
    congr 1; cases rb0; dsimp only at hx0 hx1 hx2 hx3 hx4 hx5 hx6 hx7 hx8 ⊢; rw [hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7, hx8]
  suffices h : Reaches onExit (pl.atomAddr encryptAtom.id)
      (ctx ∗ regsOwn { rb0 with x0 := ptPtr, x1 := BitVec.ofNat 64 ptext.length, x2 := remotePtr, x3 := localPtr, x4 := sessPtr, x5 := pl.atomAddr sessionStoreVtAtom.id, x6 := idPtr, x7 := pl.atomAddr identityStoreVtAtom.id, x8 := sretPtr } ∗
        StackBelow rb0.sp (3040 + rem) ∗ ptsToUninit sretPtr 248 ∗ ptsToU64 rb0.sp dqSp 0#64 ∗ ptsToU32 (rb0.sp + 8#64) dqSp 0#32 ∗ ptsTo ptPtr dqPt ptext ∗ CliAddressOwn m.Block remotePtr dqR rName rDev ∗ CliAddressOwn m.Block localPtr dqL lName lDev ∗
        DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗ DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗ DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
        CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗ openatCap ∗ fsEntries dqFs entries ∗ m.Heap physAvail slotsAvail ∗ (if evTop.isPanic then abortEnv else emp))
      (EncryptExitPost rb0 rem (PostOut evTop)) by
    refine Eq.mp ?_ h; congr 1
    · congr 1; rw [← hr0_eq, ← hrem_eq]
    · funext pc'; dsimp only [EncryptExitPost, PostOut, paOrig, saOrig, evTop]; rw [show rem + 3040 = hops.hrmStack by omega]
      cases ratchetEncEval F K pops sops entries ptext rName rDev lName lDev chIdOwn chIdPeers chSess tape with | panic => rfl | err => rfl | ok v => rcases v with ⟨_, _, _, _⟩; rfl
  refine Reaches.mono_pre (by sep_perm)
    (enc_prologue_to_0ac m hs (rb0 := rb0) (rem := rem) (physAvail := physAvail) (slotsAvail := slotsAvail) (sretPtr := sretPtr) (ptPtr := ptPtr) (ptLen := BitVec.ofNat 64 ptext.length)
      (remotePtr := remotePtr) (localPtr := localPtr) (sessPtr := sessPtr) (idPtr := idPtr) (dqR := dqR) (dqFs := dqFs) (dqSp := dqSp) (entries := entries) (rName := rName) (rDev := rDev) (chSess := chSess)
      (Frame := ptsToUninit sretPtr 248 ∗ ptsTo ptPtr dqPt ptext ∗ CliAddressOwn m.Block localPtr dqL lName lDev ∗ DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗
        DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗ CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗ (if evTop.isPanic then abortEnv else emp))
      hctx hsp0 hf_le (by clear * - hrem_all; omega) hrName_le hval_sess hdeser (by clear * - hpa_lb hpc24; omega) (by clear * - hsa_lb hsc24; omega)
      fun futPtr0 rOut paL saL hpaL hsaL hspO hx19O hx20O hx29O hsimdO => ?_)
  obtain ⟨hpaL_snf, hpaO_snf, hb_paOtr, hb_paOtrO⟩ := enc_pa_bounds (callP := pops.callPhys) (sessPollP := sops.sessPollPhys) (pollP := sops.pollPhys) (otrP := sops.otrPhys ptext.length) (by have hm := Nat.le_max_left (sops.otrPhys ptext.length) (pops.consumeMkPhys + pops.spqrRecvPhys + 7 * pops.callPhys + 5500000 + ptext.length); clear * - hphys hm; omega) hpa_in hpc24 hpaL
  obtain ⟨hsaL_snf, hsaO_snf, hb_saOtr, hb_saOtrO⟩ := enc_sa_bounds (callS := pops.callSlots) (sessPollS := sops.sessPollSlots) (pollS := sops.pollSlots) (otrS := sops.otrSlots ptext.length) (by have hm := Nat.le_max_left (sops.otrSlots ptext.length) (pops.consumeMkSlots + pops.spqrRecvSlots + 7 * pops.callSlots + 320); clear * - hslots hm; omega) hsa_in hsc24 hsaL
  have hrem_f : 96 + m.freeStackNeed ≤ rem := by clear * - hrem_all; omega
  have hrem_m : 96 + m.mallocStackNeed ≤ rem := by clear * - hrem_all; omega
  have hrem_mf : 96 + m.mallocStackNeed + m.freeStackNeed ≤ rem := by clear * - hrem_all; omega
  dsimp only; sep_rw [sepImp_mp_swap (CliAddressRef m.Block remotePtr dqR rName rDev) (CliAddressOwn m.Block remotePtr dqR rName rDev)]
  let spF := rb0.sp - 3040#64; let wakerVt := pl.atomAddr lanon_0e93aae8a0e82aa84a1b3de7af9ca450_8Atom.id
  let SnfBase := ptsTo ptPtr dqPt ptext ∗ CliAddressOwn m.Block localPtr dqL lName lDev ∗ StoresDirSep m idPtr sessPtr chIdOwn chIdPeers chSess ∗
    CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗ ptsToU64 rb0.sp dqSp 0#64 ∗ ptsToU32 (rb0.sp + 8#64) dqSp 0#32
  let SnfPayload := SnfBase ∗ fsEntries dqFs entries
  let StackMid := ptsToUninit sretPtr 248 ∗ ptsToUninit spF 0x58 ∗ EncryptLocals pl spF ptPtr (BitVec.ofNat 64 ptext.length) remotePtr localPtr sessPtr idPtr ∗
    ptsToUninit (spF + 0x110#64) 0x358 ∗ ptsToUninit (spF + 0x4a0#64) 216 ∗ ptsToUninit (spF + 0x578#64) 8 ∗ SavedRegs96 (spF + 0xb80#64) rb0
  cases hload : evalLoadSession sops.sessDec entries chSess rName rDev with
  | none =>
    have hev_err : evTop = .err := by dsimp only [evTop, ratchetEncEval]; rw [hload]
    have hwand := hwand_top (by rw [hev_err]; rfl); rw [hev_err] at hwand ⊢; dsimp only [EncryptEvalHwand] at hwand
    simp only [show HrmEval.err.isPanic = false from rfl, Bool.false_eq_true, ↓reduceIte, sepConj_emp]
    dsimp only [LoadSessionPollResultOwn]; sym_open_inv as ⟨tail312, _, htl312⟩
    refine reaches_apply_sub (relocHead_speAny m.Block (spF + 0x588#64) (sretPtr + 8#64) (by bv_omega)) (by dsimp only [spF]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    sym_open_inv as ⟨wSpe, bs40, _, hl40⟩
    have hbs40 := split_ptsTo_40_tail (spF + 0x590#64) (bs := bs40) (n := 0) hl40
    rw [show bs40.drop 40 = [] by apply List.eq_nil_of_length_eq_zero; simp [hl40], AtomSep.ptsTo_nil, sepConj_emp] at hbs40
    simp only [spF, BitVec.add_assoc, BitVec.reduceAdd] at hbs40
    refine reaches_apply_sub (Entails.of_eq hbs40) (by dsimp only [spF]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    let SpeWand := (ptsToU64 (sretPtr + 8#64) .full wSpe ∗ ptsTo ((sretPtr + 8#64) + 8#64) .full bs40) -∗ SignalProtocolErrorAnyOwn m.Block (sretPtr + 8#64) .full
    exact Reaches.mono_pre (by dsimp only [StackMid, SnfPayload, SnfBase, StoresDirSep, SpeWand, spF, wakerVt]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm)
      (encrypt_after_poll_0ac_to_158 (Frame := StackMid ∗ SpeWand ∗ CliAddressOwn m.Block remotePtr dqR rName rDev ∗ SnfPayload) (rem := rem) (pa := paL) (sa := saL) (futPtr0 := futPtr0) (sessPtr := sessPtr) (remotePtr := remotePtr) (wakerVt := wakerVt)
        (w24 := resultOkNeg2Word) (w27 := wSpe) (w21 := word64OfBytesLE bs40 0) (w23 := word64OfBytesLE (bs40.drop 8) 0) (q5a0 := word128OfBytesLE (bs40.drop 16) 0) (w5b0 := word64OfBytesLE (bs40.drop 32) 0) (bs312 := tail312)
        hpl hctx hm hs hsp0 hf_le hrem_f (by decide) htl312 hspO hx19O hx20O hx29O hsimdO
        fun r158 p0 p1 p2 p3 p4 p5 p6 p7 _ hs158 =>
          Reaches.mono_pre (by dsimp only [StackMid, spF, wakerVt]; sep_perm)
            (encrypt_load_err_158 (m := m) (ptPtr := ptPtr) (ptLen := BitVec.ofNat 64 ptext.length) (remotePtr := remotePtr) (localPtr := localPtr) (sessPtr := sessPtr) (idPtr := idPtr)
              (futPtr0 := futPtr0) (wakerVt := wakerVt) (SpeHeap := SpeWand) (Frame := m.Heap paL saL ∗ CliAddressOwn m.Block remotePtr dqR rName rDev ∗ SnfPayload)
              hctx hsp0 hf_le hsret_al hsret_248 hl40 htl312 p0 p1 p2 p3 p4 p5 p6 p7 hs158
              (by dsimp only [SpeWand]; rw [show sretPtr + 16#64 = (sretPtr + 8#64) + 8#64 by bv_omega]; exact sepImp_mp_swap _ _)
              (Entails.trans (by dsimp only [SnfPayload, SnfBase, StoresDirSep]; sep_perm) (hwand paL saL chIdOwn chIdPeers chSess nextPtr tape (hpaO_snf paL (Nat.sub_le _ _)) (hsaO_snf saL (Nat.sub_le _ _))))))
  | some optRec =>
    cases optRec with
    | none =>
      have hev_err : evTop = .err := by dsimp only [evTop, ratchetEncEval]; rw [hload]
      have hwand := hwand_top (by rw [hev_err]; rfl); rw [hev_err] at hwand ⊢; dsimp only [EncryptEvalHwand] at hwand
      simp only [show HrmEval.err.isPanic = false from rfl, Bool.false_eq_true, ↓reduceIte, sepConj_emp]
      dsimp only [LoadSessionPollResultOwn]; sym_open_inv as ⟨tail360, _, htl360⟩
      have htl312 : (tail360.drop 48).length = 312 := by simp [htl360]
      have h360 : ptsTo (((rb0.sp - 3040#64) + 0x580#64) + 8#64) .full tail360 =
          (ptsToU64 ((rb0.sp - 3040#64) + 0x588#64) .full (word64OfBytesLE tail360 0) ∗ ptsToU64 ((rb0.sp - 3040#64) + 0x590#64) .full (word64OfBytesLE (tail360.drop 8) 0) ∗ ptsToU64 ((rb0.sp - 3040#64) + 0x598#64) .full (word64OfBytesLE (tail360.drop 16) 0) ∗
           ptsToU128 ((rb0.sp - 3040#64) + 0x5a0#64) .full (word128OfBytesLE (tail360.drop 24) 0) ∗ ptsToU64 ((rb0.sp - 3040#64) + 0x5b0#64) .full (word64OfBytesLE (tail360.drop 40) 0) ∗ ptsTo ((rb0.sp - 3040#64) + 0x5b8#64) .full (tail360.drop 48)) := by
        rw [split_ptsTo_word64 (((rb0.sp - 3040#64) + 0x580#64) + 8#64) (n := 352) htl360, split_ptsTo_40_tail ((((rb0.sp - 3040#64) + 0x580#64) + 8#64) + 8#64) (n := 312) (by simp [htl360])]
        simp only [List.drop_drop, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]
      rw [h360]
      exact Reaches.mono_pre (by dsimp only [StackMid, SnfPayload, SnfBase, StoresDirSep, spF, wakerVt]; sep_perm)
        (encrypt_after_poll_0ac_to_158 (Frame := StackMid ∗ CliAddressOwn m.Block remotePtr dqR rName rDev ∗ SnfPayload) (rem := rem) (pa := paL) (sa := saL) (futPtr0 := futPtr0) (sessPtr := sessPtr) (remotePtr := remotePtr) (wakerVt := wakerVt)
          (w24 := vecNoneNicheWord) (w27 := word64OfBytesLE tail360 0) (w21 := word64OfBytesLE (tail360.drop 8) 0) (w23 := word64OfBytesLE (tail360.drop 16) 0) (q5a0 := word128OfBytesLE (tail360.drop 24) 0) (w5b0 := word64OfBytesLE (tail360.drop 40) 0) (bs312 := tail360.drop 48)
          hpl hctx hm hs hsp0 hf_le hrem_f (by decide) htl312 hspO hx19O hx20O hx29O hsimdO
          fun r158 p0 p1 p2 p3 p4 p5 p6 p7 _ hs158 =>
            Reaches.mono_pre (by dsimp only [StackMid, spF, wakerVt]; sep_perm)
              (encrypt_snf_some_none_158 (Frame := SnfPayload) (pa := paL) (sa := saL) (ptPtr := ptPtr) (ptLen := BitVec.ofNat 64 ptext.length) (localPtr := localPtr) (sessPtr := sessPtr) (idPtr := idPtr) (futPtr0 := futPtr0) (wakerVt := wakerVt) (dqR := dqR) (rDev := rDev)
                (w27 := word64OfBytesLE tail360 0) (w21 := word64OfBytesLE (tail360.drop 8) 0) (w23 := word64OfBytesLE (tail360.drop 16) 0) (q5a0 := word128OfBytesLE (tail360.drop 24) 0) (w5b0 := word64OfBytesLE (tail360.drop 40) 0) (bs312 := tail360.drop 48)
                hctx hm (hpl.no_veneers encryptAtom.id 0x42c) hs hsp0 hf_le hrem_m hsret_al hsret_248 hrem_ne hrem_al hrName_le htl312 hpaL_snf hsaL_snf p0 p1 p4 p5 p7 hs158
                fun pa2 sa2 hpa2 hsa2 => Entails.trans (by dsimp only [SnfPayload, SnfBase, StoresDirSep]; sep_perm) (hwand pa2 sa2 chIdOwn chIdPeers chSess nextPtr tape (hpaO_snf pa2 hpa2) (hsaO_snf sa2 hsa2))))
    | some pair =>
      rcases pair with ⟨prev, curr⟩; obtain ⟨rfl, hcurr_dom⟩ := hload_dom prev curr hload
      dsimp only [LoadSessionPollResultOwn, SessionRecordRawOwn, RustVecVecU8Own]; sym_open_inv as ⟨prevCap, prevBuf, _, _, _, hpv63, hpv24, hpvNe, hpvAl, hpvBnd⟩
      let nilV : List (List (BitVec 8)) := []
      have hpv_if : (if prevCap = 0 then emp else RustVecU8SliceOwn m.Block prevBuf .full nilV ∗ (if Dfrac.full = .full then ptsToUninit (prevBuf + BitVec.ofNat 64 (24 * nilV.length)) (24 * (prevCap - nilV.length)) ∗ m.Block prevBuf (24 * prevCap) else emp)) =
          (if prevCap = 0 then emp else ptsToUninit prevBuf (24 * prevCap) ∗ m.Block prevBuf (24 * prevCap)) := by split <;> simp [nilV, RustVecU8SliceOwn, emp_sepConj]
      rw [hpv_if, show BitVec.ofNat 64 nilV.length = 0#64 from rfl, add_off (rb0.sp - 3040#64) 0x580#64 8#64 0x588#64, add_off (rb0.sp - 3040#64) 0x580#64 16#64 0x590#64, add_off (rb0.sp - 3040#64) 0x580#64 0x18#64 0x598#64]
      let PrevBlk := if prevCap = 0 then emp else ptsToUninit prevBuf (24 * prevCap) ∗ m.Block prevBuf (24 * prevCap)
      have hpv_ne3 : BitVec.ofNat 64 prevCap ≠ (-3#64 : BitVec 64) := by
        intro h; have ht := congrArg BitVec.toNat h; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), show (-3#64 : BitVec 64).toNat = 2 ^ 64 - 3 by decide] at ht; omega
      cases curr with
      | none =>
        have hev_err : evTop = .err := by dsimp only [evTop, ratchetEncEval]; rw [hload]
        have hwand := hwand_top (by rw [hev_err]; rfl); rw [hev_err] at hwand ⊢; dsimp only [EncryptEvalHwand] at hwand
        simp only [show HrmEval.err.isPanic = false from rfl, Bool.false_eq_true, ↓reduceIte, sepConj_emp]
        dsimp only [OptSessionStructureOwn]; sym_open_inv as ⟨tail336, _, htl336⟩
        have htl312 : (tail336.drop 24).length = 312 := by simp [htl336]
        have hs24 := split_ptsTo_24_tail ((rb0.sp - 3040#64) + 0x5a0#64) htl336; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hs24
        rw [add_off (rb0.sp - 3040#64) 0x598#64 8#64 0x5a0#64, hs24]
        exact Reaches.mono_pre (by dsimp only [StackMid, PrevBlk, SnfPayload, SnfBase, StoresDirSep, spF, wakerVt]; sep_perm)
          (encrypt_after_poll_0ac_to_158 (Frame := StackMid ∗ PrevBlk ∗ CliAddressOwn m.Block remotePtr dqR rName rDev ∗ SnfPayload) (rem := rem) (pa := paL) (sa := saL) (futPtr0 := futPtr0) (sessPtr := sessPtr) (remotePtr := remotePtr) (wakerVt := wakerVt)
            (w24 := BitVec.ofNat 64 prevCap) (w27 := prevBuf) (w21 := 0#64) (w23 := vecNoneNicheWord) (q5a0 := word128OfBytesLE tail336 0) (w5b0 := word64OfBytesLE (tail336.drop 16) 0) (bs312 := tail336.drop 24)
            hpl hctx hm hs hsp0 hf_le hrem_f hpv_ne3 htl312 hspO hx19O hx20O hx29O hsimdO
            fun r158 p0 p1 p2 p3 p4 p5 p6 p7 p8 hs158 =>
              Reaches.mono_pre (by dsimp only [StackMid, PrevBlk, spF, wakerVt]; sep_perm)
                (encrypt_snf_curr_none_158 (Frame := SnfPayload) (pa := paL) (sa := saL) (ptPtr := ptPtr) (ptLen := BitVec.ofNat 64 ptext.length) (localPtr := localPtr) (sessPtr := sessPtr) (idPtr := idPtr) (futPtr0 := futPtr0) (wakerVt := wakerVt) (dqR := dqR) (rDev := rDev)
                  (q5a0 := word128OfBytesLE tail336 0) (w5b0 := word64OfBytesLE (tail336.drop 16) 0) (bs312 := tail336.drop 24) hpl hctx hm hs hsp0 hf_le hrem_mf hsret_al hsret_248 hrem_ne hrem_al hrName_le
                  htl312 hpv63 hpv24 hpvNe hpvAl hpvBnd hpaL_snf hsaL_snf p0 p1 p2 p3 p4 p5 p6 p7 p8 hs158
                  fun pa2 sa2 hpa2 hsa2 => Entails.trans (by dsimp only [SnfPayload, SnfBase, StoresDirSep]; sep_perm) (hwand pa2 sa2 chIdOwn chIdPeers chSess nextPtr tape (hpaO_snf pa2 hpa2) (hsaO_snf sa2 hsa2))))
      | some sd =>
        obtain ⟨hrik_lt, hppk_ts, hotr_dom, hunack_dom⟩ := hcurr_dom sd rfl
        have hev_eq : evTop = match pops.otrExtract sd with
            | .error _ => .err
            | .ok otr => match if sd.remoteIdentityPublic.isEmpty then .ok none else (decodeIdentityKey sd.remoteIdentityPublic).map some with
              | .error _ => .err | .ok none => .panic
              | .ok (some remoteIk) => ratchetEncFromUnack F K pops sops entries ptext rName rDev lName lDev chIdOwn chIdPeers chSess tape sd otr remoteIk := by
          dsimp only [evTop, ratchetEncEval, ratchetEncFromUnack]; rw [hload]; dsimp only
          cases pops.otrExtract sd with | error _ => rfl | ok otr =>
            cases sd.remoteIdentityPublic.isEmpty with
            | true => simp only [↓reduceIte]
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]; cases decodeIdentityKey sd.remoteIdentityPublic with
              | error _ => rfl | ok remoteIk =>
                dsimp only [Except.map]; cases pops.unackEval sd with | none => rfl | some opt =>
                  cases opt with
                  | none =>
                    dsimp only; split; · rfl
                    cases sops.otrEncryptEval F K otr ptext none (coinsTapePad tape) with | error _ => rfl | ok v => rcases v with ⟨_, _⟩; rfl
                  | some tup =>
                    rcases tup with ⟨_, kpkId, _, _, _, kyberCtOpt, _⟩; dsimp only; split; · rfl
                    split; · rfl
                    cases kpkId <;> cases kyberCtOpt <;> dsimp only <;>
                      (cases sops.otrEncryptEval F K otr ptext _ (coinsTapePad tape) with | error _ => rfl | ok v => rcases v with ⟨_, _⟩; dsimp only; cases pops.pksmBuild _ _ _ _ _ _ _ _ <;> rfl)
        dsimp only [OptSessionStructureOwn]
        refine reaches_apply_sub (relocHead_sessionStructure m.Block sd ((rb0.sp - 3040#64) + 0x598#64) (spF + 0x128#64) (by dsimp only [spF]; clear * - hf_le; bv_omega)) (by sep_frame; exact Entails.rfl) ?_
        sym_open_inv as ⟨wSd0, bs336, hwSd0, hl336⟩; have hl312 : (bs336.drop 24).length = 312 := by simp [hl336]
        have hs24 := split_ptsTo_24_tail ((rb0.sp - 3040#64) + 0x5a0#64) hl336; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hs24
        rw [add_off (rb0.sp - 3040#64) 0x598#64 8#64 0x5a0#64, hs24]
        have habort_if : (if evTop.isPanic then abortEnv else emp) ∗ fsEntries dqFs entries ⊢ if evTop.isPanic then abortPre else fsEntries dqFs entries := by
          cases hp : evTop.isPanic <;> simp only [Bool.false_eq_true, ↓reduceIte, emp_sepConj]; · exact Entails.rfl
          rw [hpan_fs hp]; exact habort entries
        let SdWand := (ptsToU64 (spF + 0x128#64) .full wSd0 ∗ ptsTo ((spF + 0x128#64) + 8#64) .full bs336) -∗ SessionStructureOwn m.Block (spF + 0x128#64) .full sd
        let FullPayload := CliAddressOwn m.Block remotePtr dqR rName rDev ∗ SnfBase ∗ (if evTop.isPanic then abortPre else fsEntries dqFs entries)
        exact Reaches.mono_pre (by dsimp only [StackMid, PrevBlk, SdWand, FullPayload, SnfBase, StoresDirSep, spF, wakerVt]; sep_rw [habort_if]; sep_perm)
          (encrypt_after_poll_0ac_to_158 (Frame := StackMid ∗ PrevBlk ∗ SdWand ∗ FullPayload) (rem := rem) (pa := paL) (sa := saL) (futPtr0 := futPtr0) (sessPtr := sessPtr) (remotePtr := remotePtr) (wakerVt := wakerVt)
            (w24 := BitVec.ofNat 64 prevCap) (w27 := prevBuf) (w21 := 0#64) (w23 := wSd0) (q5a0 := word128OfBytesLE bs336 0) (w5b0 := word64OfBytesLE (bs336.drop 16) 0) (bs312 := bs336.drop 24)
            hpl hctx hm hs hsp0 hf_le hrem_f hpv_ne3 hl312 hspO hx19O hx20O hx29O hsimdO
            fun r158 p0 p1 p2 p3 p4 p5 p6 p7 p8 hs158 =>
              Reaches.mono_pre (by dsimp only [StackMid, PrevBlk, SdWand, spF, wakerVt]; sep_perm)
                (encrypt_loaded_some_sd_158 (m := m) (rem := rem) (sd := sd) (ptPtr := ptPtr) (ptLen := BitVec.ofNat 64 ptext.length) (remotePtr := remotePtr) (localPtr := localPtr) (sessPtr := sessPtr) (idPtr := idPtr)
                  (Frame := EncryptPollSlots spF 0#8 futPtr0 (pl.atomAddr loadSessionFutVtAtom.id) wakerVt ∗ ptsToUninit sretPtr 248 ∗ ptsToUninit (spF + 0x4a0#64) 216 ∗ ptsToUninit (spF + 0x578#64) 8 ∗ SavedRegs96 (spF + 0xb80#64) rb0 ∗ m.Heap paL saL ∗ FullPayload)
                  hpl hctx hsp0 hf_le hl336 hwSd0 hpv63 hpv24 hpvNe hpvAl hpvBnd p0 p1 p2 p3 p4 p5 p6 p7 p8 hs158
                  fun r20c q0 q1 q2 q3 q4 q5 q6 q7 hs20c =>
                    Reaches.mono_pre (by dsimp only [FullPayload, SnfBase, spF, wakerVt]; sep_perm)
                      (encrypt_otr_from_20c (pa := paL) (sa := saL) (paOrig := paOrig) (saOrig := saOrig) (ptPtr := ptPtr) (localPtr := localPtr) (sessPtr := sessPtr) (idPtr := idPtr) (nextPtr := nextPtr)
                        (futPtr0 := futPtr0) (futVt0 := pl.atomAddr loadSessionFutVtAtom.id) (wakerVt := wakerVt) (dqPt := dqPt) (dqR := dqR) (dqL := dqL) (dqFs := dqFs) (dqTape := dqTape) (rDev := rDev) (lDev := lDev)
                        (chIdOwn := chIdOwn) (Frame := ptsToU64 rb0.sp dqSp 0#64 ∗ ptsToU32 (rb0.sp + 8#64) dqSp 0#32)
                        hpl hctx hm hproto hs hsp0 hf_le hrem_all hsret_al hsret_248 hrem_ne hrem_al hloc_ne hid_80
                        hpt_lt hrName_le hlName_le hval_id hch_peers hch_sess hrik_lt hppk_ts hotr_dom (hpan_all [] sd · hload)
                        hunack_dom hev_eq hb_paOtr hb_saOtr hb_paOtrO hb_saOtrO
                        q0 q1 q2 q3 q4 q5 q6 q7 hs20c hwand_top)))

/-- End-to-end AAPCS64 contract for `libsignal_cli_ratchet::encrypt` at `ratchetEncFullDom`. -/
theorem ratchet_encrypt_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) (hops : CliHrmModelOps) (abortEnv : SepProp) {abortPre : SepProp} (sretPtr ptPtr remotePtr localPtr sessPtr idPtr nextPtr : BitVec 64)
    (dqPt dqR dqL dqFs dqTape dqSp : Dfrac) (entries : FsPath → Option FsEntry) (ptext rName : List (BitVec 8)) (rDev : BitVec 8) (lName : List (BitVec 8)) (lDev : BitVec 8)
    (chIdOwn chIdPeers chSess : DirChanges) (tape : List (BitVec 8)) (physAvail slotsAvail : Nat) (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (hproto : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre) (habort : ∀ curEntries, abortEnv ∗ fsEntries .full curEntries ⊢ abortPre := by intro curEntries; exact sepExists_intro (fun c => abortEnv ∗ fsEntries .full c) curEntries)
    (hdom : hops.encDom = ratchetEncFullDom F K pops sops := by rfl) (heval : hops.encEval = ratchetEncEval F K pops sops := by rfl)
    (hphys : ratchetPhys pops sops ptext.length ≤ hops.hrmPhys ptext.length := by omega) (hslots : ratchetSlots pops sops ptext.length ≤ hops.hrmSlots ptext.length := by omega) (hstack : ratchetStack m.mallocStackNeed m.freeStackNeed pops sops ≤ hops.hrmStack := by omega) :
    AbiCallOk onExit (pl.symAddr ratchetEncryptSym) ctx
      (ratchetEncryptSpec m hops abortEnv sretPtr ptPtr remotePtr localPtr sessPtr idPtr nextPtr dqPt dqR dqL dqFs dqTape dqSp entries ptext rName rDev lName lDev chIdOwn chIdPeers chSess tape physAvail slotsAvail) :=
  ratchet_encrypt_of_dom_ok m F K pops sops hops abortEnv sretPtr ptPtr remotePtr localPtr sessPtr idPtr nextPtr dqPt dqR dqL dqFs dqTape dqSp entries ptext rName rDev lName lDev chIdOwn chIdPeers chSess tape physAvail slotsAvail hpl hctx hm hproto hs habort (fun _ _ _ _ _ _ _ _ _ _ h => hdom ▸ h) heval hphys hslots hstack

end LibsignalBinary.Proofs.Cli.RatchetEncrypt
