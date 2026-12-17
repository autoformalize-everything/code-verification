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
public import LibsignalBinary.Proofs.Runtime.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.Coins -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HrmSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsTypes -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol3 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetClone0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetEncrypt1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetEncrypt3 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Common.AtomSepHoareBase
import LibsignalBinary.Proofs.Protocol.Placement
import LibsignalBinary.Proofs.Protocol.DefsSpecsWire
import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs
import LibsignalBinary.Proofs.Cli.RatchetDrop1
import LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom
import LibsignalBinary.Proofs.Cli.RatchetEncrypt2
import LibsignalBinary.Proofs.Cli.RatchetEncrypt4
import GeneratedLean.CliAtoms

/-!
# `libsignal_cli_ratchet::encrypt` Trust/Store Tail, OTR Bridge, & PreKey Pipeline (`Cli.RatchetEncrypt5`)

Consolidates fractional halving (`split_sessionStructure_localReg`), trust-check / save-identity /
apply / store tail (`encrypt_trust_and_finish`), OTR call bridge (`reaches_otr_encrypt_at_entry`),
`unackEval = none` / `some none` / `some (some ..)` pre-key preparation, `pksm_new`, and post-OTR
branches for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.RatchetEncrypt5

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk CalleeSavedPreserved Dfrac Entails MachineRegs Qp Reaches ReachesAt SepPersistent
  SepProp StackBelow assert_pure_left emp emp_sepConj fdCredit fsEntries ptsTo ptsToU128 ptsToU32
  ptsToU64 ptsToU8 ptsToUninit ptsToUninit_add ptsTo_agree ptsTo_append ptsTo_split_own pure_elim
  pure_intro pure_sepConj_elim_left pure_sepConj_intro_left pure_sepConj_pure regsOwn sepConj
  sepConj_assoc sepConj_emp sepConj_left_comm sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists_congr sepExists_elim sepExists_intro sepExists_sepConj_left sepExists_sepConj_right
  sepImp_intro sepImp_mp
)
open AtomSep.ObjLink (CodeAtom CodeAtomLoaded LinkPlacement)
open CryptoGames.LibsignalSession (
  IdentityKey OutgoingTripleRatchet PublicKey ShaCompress SignalMessage SignalProtocolError
)
open CryptoGames.LibsignalSessionApi (KyberPayload PreKeySignalMessage)
open CryptoVerification.LibsignalTripleRatchetRepr (uuidTryParse)
open CryptoVerification.LibsignalSpqrV1 (MlKem sendPanicsB spqrDeps spqrHkdfWith spqrV1)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open LibsignalBinary.Proofs.Common.AtomSepHoareBase (UninitSegments listNatSum ptsToUninit_eq_segments)
open LibsignalBinary.Proofs.Runtime.Defs (
  TimespecVal TimespecMemOwn DurationResultOwn systemTimeAddPure
  durationSinceOkSpec_frameX16 durationSinceOkSpec_frameX30
  systemTimeAddSpec_frameX16 systemTimeAddSpec_frameX30
  openatCap
)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.Placement (maxLogLevelFilterSym)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord resultOkNeg2Word speTagBaseWord SignalProtocolErrorAnyOwn SignalMessageOwn
  SignalMessageResultOwn RustVecU8Own RustVecVecU8Own RustBoxSliceOwn PublicKeyAt IdentityKeyAt
  KeyPairAt ChainKeyAt ProtocolAddressOwn ProtoMessageKeyData ProtoMessageKeyOwn
  ProtoMessageKeySliceOwn VecProtoMessageKeyOwn ProtoChainKeyData OptProtoChainKeyOwn
  ProtoChainData ProtoChainOwn ProtoChainSliceOwn VecProtoChainOwn OptProtoChainOwn
  ProtoPendingPreKeyData OptPendingPreKeyOwn ProtoPendingKyberData OptPendingKyberOwn
  ProtoSessionData SessionStructureOwn OutgoingTripleRatchetOwn
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (MaxLogOffCtx)
open LibsignalBinary.Proofs.Cli.Coins (CoinsState)
open LibsignalBinary.Proofs.Cli.HrmSpecs (DirChanges HrmEval)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmPlacement CliHrmLoadedCtx reaches_of_sampleNttStuck)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (
  addressTextBytes CliAddressOwn CliAddressRef OptPreKeyIdAt OptKyberPayloadOwn
  PreKeySignalMessageOwn PreKeySignalMessageResultOwn CiphertextMessageVal CiphertextMessageOwn
  PollReadyCiphertextResultOwn DirOwn CliHwStorageInv
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 (
  PksmNewBounded cliAddressOwn_to_protocolAddressOwn protocolAddressOwn_to_cliAddressOwn
  pksmNewSpec_frameX16 pksmNewSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (serializeProtocolAddresses UnackItemsResultOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps CliExtProtocol)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol3 (
  applyOtrProto otrApplyToSessionStateSpec_frameX16 otrApplyToSessionStateSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (
  sessionStoreVtAtom identityStoreVtAtom saveIdentityFutVtAtom isTrustedIdentityFutVtAtom
  DynFutureVtableLoaded StoresTraitVtablesLoaded stores_trait_vtables_of_hrm_ctx
  dirUpsert DirValidRead identitiesDirBytes evalPeerIdentity
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (
  OtrValidAddrs otrEncryptCoinsAtom coinsTapePad spqrSendTapeAfter spqrSendNextPtrAfter
  otrEncryptPure otrEncryptCoinsSpec_frameX16 otrEncryptCoinsSpec_frameX30
  CliStoresSpqrOps CliExtStoresSpqr
)
open LibsignalBinary.Proofs.Cli.RatchetDefs (
  encryptAtom ctx_encrypt_code aesHwStorageInv_of_ptsTo ratchetEncFinish
  mallocPhysCost_le_linear mallocSlotsCost_le_const
)
open LibsignalBinary.Proofs.Cli.RatchetClone0 (
  SimdCsEq simdCsEq_v8_15 simdCsEq_step pure_eq_emp ptsToU64_pair_eq ofNat64_eq_zero_iff ite_true_of
)
open LibsignalBinary.Proofs.Cli.RatchetDrop1 (
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30 dealloc_no_refund_in_hrm_ctx
  reaches_bind_framed reaches_forget_ptsTo reaches_forget_pair16 reaches_forget_niche_tail
  reaches_forget_u32_pad4 OptKyberSrcOwn optMapKyberPhysCost optMapKyberSlotsCost
  optMapKyberSpec_frameX16 optMapKyberSpec_frameX30 opt_map_kyber_atom_ok
)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (
  shiftAtomPl shiftAtomPl_atomAddr_self checkSubCodeAtom codeAtomLoaded_subAtom
)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (
  SavedRegs96 IsVecCapWord split_ptsTo_word64 split_ptsTo_word128 reaches_materialize_uninit
  reaches_ptsTo_lt_pow64 reaches_blr_call relocAt_of_relocHead relocHead_vecU8 relocHead_speAny
  relocHead_otr relocHead_signalMessage relocHead_pksm reloc_optKyberPayload
)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt2 (
  Words192At ptsTo_eq_words192 speOwn_to_any spe_copy_tag_own spe_withString_own
  stringCloneVecSpec_frameX16 stringCloneVecSpec_frameX30 string_clone_vec_ok
  reaches_forget_ptsTo_len reaches_forget_u64 reaches_forget_boxed32Ptr3 reaches_forget_boxed32Trust
)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt3 (
  readSlice_zero_leBytes128_pair word128OfBytesLE_leBytes128_pair_0 word128OfBytesLE_leBytes128_pair_16
  word64OfBytesLE_append_prefix ptsToU128_pair_eq reaches_apply_sub OptOtrSlotOwn EncryptLocals
  EncryptPollSlots encrypt_cleanup_err encrypt_drop_cm_cleanup_err
)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt4 (
  simdCsEq_trans_cs reaches_pers_extract reaches_clean_ctx cliAddressOwn_as_ref vt_slot_save_identity
  pollReadyBool_some applyOtrProto_otrSessionAfter neg2_add2_ne_zero_iff neg3_add3_ne_zero_iff
  sepImp_mp_swap split_ptsTo_40_off8 reaches_forget_poll48 reaches_forget_pair24
  reaches_opt_drop_d90 encrypt_store_session_from_e04
)
open LibsignalBinary.Generated.Cli (cst8Atom lanon_003f00a79e91920624d59726495b7b90_51Atom)

attribute [local simp]
  readSlice_zero_leBytes128_pair word128OfBytesLE_leBytes128_pair_0 word128OfBytesLE_leBytes128_pair_16
  otrApplyToSessionStateSpec_frameX16 otrApplyToSessionStateSpec_frameX30
  stringCloneVecSpec_frameX16 stringCloneVecSpec_frameX30
  otrEncryptCoinsSpec_frameX16 otrEncryptCoinsSpec_frameX30
  optMapKyberSpec_frameX16 optMapKyberSpec_frameX30
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  durationSinceOkSpec_frameX16 durationSinceOkSpec_frameX30
  systemTimeAddSpec_frameX16 systemTimeAddSpec_frameX30
  pksmNewSpec_frameX16 pksmNewSpec_frameX30
attribute [local irreducible] CliHwStorageInv

/-! ## 1. Segment/Forget Macros, Shared Abbreviations, & Fractional Halving -/

theorem add_off (p a b c : BitVec 64) (h : a + b = c := by rfl) : (p + a) + b = p + c := by
  rw [BitVec.add_assoc, h]

theorem truncate32_zeroExtend64 (v : BitVec 32) : BitVec.truncate 32 (BitVec.zeroExtend 64 v) = v := by bv_omega

theorem isVecCapWord_add_one_ne_zero {w : BitVec 64} (hw : IsVecCapWord w) : w + 1#64 ≠ 0#64 := by
  have h1 := hw.1; unfold Protocol.DefsLayout.vecNoneNicheWord at h1; bv_omega

theorem reaches_forget_u32 {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P R : SepProp}
    (addr : BitVec 64) (v : BitVec 32) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ ptsToU32 addr .full v ∗ R) (hk : Reaches onExit pc (ptsToUninit addr 4 ∗ R) post) :
    Reaches onExit pc P post :=
  reaches_forget_ptsTo_len addr 4 rfl hperm hk

theorem reaches_forget_idKey32 {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P R : SepProp}
    (addr : BitVec 64) (ik : IdentityKey) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ IdentityKeyAt addr .full ik ∗ R) (hk : Reaches onExit pc (ptsToUninit addr 32 ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_; dsimp only [IdentityKeyAt, PublicKeyAt]; simp only [sepConj_assoc]
  exact Reaches.pure_left fun _ => reaches_forget_ptsTo_len addr 32 (by simp) Entails.rfl hk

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

local macro "f_u32" p:term:max : tactic =>
  `(tactic| refine reaches_forget_u32 $p _ (by sep_frame; exact Entails.rfl) ?_)
local macro "f_u64" p:term:max : tactic =>
  `(tactic| refine reaches_forget_u64 $p _ (by sep_frame; exact Entails.rfl) ?_)
local macro "f_u128" p:term:max : tactic =>
  `(tactic| refine reaches_forget_ptsTo_len $p 16 rfl (by dsimp (config := { failIfUnchanged := false }) only [ptsToU128]; sep_frame; exact Entails.rfl) ?_)
local macro "f_pts" p:term:max n:term:max hl:term:max : tactic =>
  `(tactic| refine reaches_forget_ptsTo_len $p $n $hl (by sep_frame; exact Entails.rfl) ?_)
local macro "f_pair24" p:term:max : tactic =>
  `(tactic| refine reaches_forget_pair24 $p (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_)
local macro "f_id32" p:term:max ik:term:max : tactic =>
  `(tactic| refine reaches_forget_idKey32 $p $ik (by sep_frame; exact Entails.rfl) ?_)

theorem split_ptsTo_word16 (p : BitVec 64) {bs : List (BitVec 8)} {n : Nat}
    (hl : bs.length = 2 + n) (hbnd : 2 + n ≤ 2 ^ 64 := by decide) :
    ptsTo p .full bs = (ptsTo p .full (leBytes16 (word16OfBytesLE bs 0)) ∗ ptsTo (p + 2#64) .full (bs.drop 2)) := by
  have hbs : bs = bs.take 2 ++ bs.drop 2 := (List.take_append_drop 2 bs).symm
  have hle : leBytes16 (word16OfBytesLE bs 0) = bs.take 2 := by rw [AtomSep.Pure.leBytes16_word16OfBytesLE (by omega), List.drop_zero]
  have happ := ptsTo_append (addr := p) (dq := .full) (bs1 := bs.take 2) (bs2 := bs.drop 2) (by simp [hl]; omega)
  rw [← hbs, show (bs.take 2).length = 2 by simp [hl], ← hle] at happ; exact happ

theorem split_ptsTo_word32 (p : BitVec 64) {bs : List (BitVec 8)} {n : Nat}
    (hl : bs.length = 4 + n) (hbnd : 4 + n ≤ 2 ^ 64 := by decide) :
    ptsTo p .full bs = (ptsToU32 p .full (word32OfBytesLE bs 0) ∗ ptsTo (p + 4#64) .full (bs.drop 4)) := by
  have hbs : bs = bs.take 4 ++ bs.drop 4 := (List.take_append_drop 4 bs).symm
  have hle : leBytes32 (word32OfBytesLE bs 0) = bs.take 4 := by rw [AtomSep.Pure.leBytes32_word32OfBytesLE (by omega), List.drop_zero]
  have happ := ptsTo_append (addr := p) (dq := .full) (bs1 := bs.take 4) (bs2 := bs.drop 4) (by simp [hl]; omega)
  unfold ptsToU32; rw [← hbs, show (bs.take 4).length = 4 by simp [hl], ← hle] at happ; exact happ

private theorem ptsTo_eq_u64 (p : BitVec 64) {bs : List (BitVec 8)} (hl : bs.length = 8) :
    ptsTo p .full bs = ptsToU64 p .full (word64OfBytesLE bs 0) := by
  rw [split_ptsTo_word64 p (n := 0) hl, show bs.drop 8 = [] by apply List.eq_nil_of_length_eq_zero; simp [hl], AtomSep.ptsTo_nil, sepConj_emp]

private theorem ptsTo_eq_u128 (p : BitVec 64) {bs : List (BitVec 8)} (hl : bs.length = 16) :
    ptsTo p .full bs = ptsToU128 p .full (word128OfBytesLE bs 0) := by
  rw [split_ptsTo_word128 p (n := 0) hl, show bs.drop 16 = [] by apply List.eq_nil_of_length_eq_zero; simp [hl], AtomSep.ptsTo_nil, sepConj_emp]

theorem bs40_pad_words (w0 w1 : BitVec 64) {pad16 pad8 : List (BitVec 8)} (h16 : pad16.length = 16) (h8 : pad8.length = 8) :
    let bs40 := leBytes64 w0 ++ leBytes64 w1 ++ pad16 ++ pad8
    bs40.length = 40 ∧ word64OfBytesLE bs40 0 = w0 ∧ word64OfBytesLE (bs40.drop 8) 0 = w1 ∧
    word128OfBytesLE (bs40.drop 16) 0 = word128OfBytesLE pad16 0 ∧ word64OfBytesLE (bs40.drop 32) 0 = word64OfBytesLE pad8 0 := by
  intro bs40
  have hb16 : word128OfBytesLE (bs40.drop 16) 0 = word128OfBytesLE pad16 0 := by
    have hd16 : bs40.drop 16 = pad16 ++ pad8 := by
      rw [show bs40 = (leBytes64 w0 ++ leBytes64 w1) ++ (pad16 ++ pad8) by simp [bs40, List.append_assoc],
        List.drop_append_of_le_length (by simp), List.drop_eq_nil_of_le (by simp), List.nil_append]
    have hle : leBytes128 (word128OfBytesLE (bs40.drop 16) 0) = leBytes128 (word128OfBytesLE pad16 0) := by
      rw [hd16, AtomSep.Pure.leBytes128_word128OfBytesLE (by simp [h16, h8]), AtomSep.Pure.leBytes128_word128OfBytesLE (by simp [h16])]
      simp only [List.drop_zero, List.take_append_of_le_length (by simp [h16] : 16 ≤ pad16.length)]
    simpa only [AtomSep.Pure.word128OfBytesLE_leBytes128] using congrArg (fun bs => word128OfBytesLE bs 0) hle
  have hb32 : word64OfBytesLE (bs40.drop 32) 0 = word64OfBytesLE pad8 0 := by
    rw [show bs40 = (leBytes64 w0 ++ leBytes64 w1 ++ pad16) ++ pad8 by simp [bs40, List.append_assoc],
      List.drop_append_of_le_length (by simp [h16]), List.drop_eq_nil_of_le (by simp [h16]), List.nil_append]
  refine ⟨by simp [bs40, h16, h8], ?_, ?_, hb16, hb32⟩
  · rw [show bs40 = leBytes64 w0 ++ (leBytes64 w1 ++ pad16 ++ pad8) by simp [bs40, List.append_assoc],
      word64OfBytesLE_append_prefix (by simp), AtomSep.Pure.word64OfBytesLE_leBytes64]
  · rw [show bs40.drop 8 = leBytes64 w1 ++ (pad16 ++ pad8) by simp [bs40, List.drop_append, List.append_assoc],
      word64OfBytesLE_append_prefix (by simp), AtomSep.Pure.word64OfBytesLE_leBytes64]

private theorem ptsTo_half_split (addr : BitVec 64) (bs : List (BitVec 8)) :
    ptsTo addr .full bs = (ptsTo addr (.own Qp.half) bs ∗ ptsTo addr (.own Qp.half) bs) := by
  change ptsTo addr (.own Qp.full) bs = _; rw [Qp.full_eq_half_add_half, ptsTo_split_own]

private theorem own_half_ne_full : Dfrac.own Qp.half ≠ Dfrac.full := fun h => by
  have hq := congrArg (fun d => match d with | .own q => q.val | .discarded => 0) h
  dsimp only [Qp.half, Qp.full] at hq; grind

private class Halveable (F : Dfrac → SepProp) where
  halve : F .full ⊢ F (.own Qp.half) ∗ (F (.own Qp.half) -∗ F .full)

private instance halve_emp : Halveable (fun _ => emp) :=
  ⟨by rw [emp_sepConj]; exact sepImp_intro (by rw [emp_sepConj]; exact Entails.rfl)⟩
private instance halve_pure {φ : Prop} : Halveable (fun _ => ⌜φ⌝) :=
  ⟨pure_elim fun h => by rw [pure_eq_emp h]; exact halve_emp.halve⟩
private instance halve_ptsTo {p : BitVec 64} {bs : List (BitVec 8)} : Halveable (fun dq => ptsTo p dq bs) :=
  ⟨by rw [ptsTo_half_split]; exact sepConj_mono_right _ (sepImp_intro Entails.rfl)⟩
private instance halve_u8 {p : BitVec 64} {v : BitVec 8} : Halveable (fun dq => ptsToU8 p dq v) := halve_ptsTo
private instance halve_u32 {p : BitVec 64} {v : BitVec 32} : Halveable (fun dq => ptsToU32 p dq v) := halve_ptsTo
private instance halve_u64 {p : BitVec 64} {v : BitVec 64} : Halveable (fun dq => ptsToU64 p dq v) := halve_ptsTo
private instance (priority := 100) halve_ite_full {P : SepProp} : Halveable (fun dq => if dq = .full then P else emp) :=
  ⟨by simp only [↓reduceIte, eq_false own_half_ne_full, emp_sepConj]; exact sepImp_intro (by rw [sepConj_emp]; exact Entails.rfl)⟩
private instance (priority := 50) halve_ite_const {c : Prop} [Decidable c] {F G : Dfrac → SepProp} [hf : Halveable F] [hg : Halveable G] :
    Halveable (fun dq => if c then F dq else G dq) :=
  ⟨by by_cases hc : c <;> simp only [hc, ↓reduceIte]; exacts [hf.halve, hg.halve]⟩
private instance halve_sep {F G : Dfrac → SepProp} [hf : Halveable F] [hg : Halveable G] : Halveable (fun dq => F dq ∗ G dq) :=
  ⟨Entails.trans (sepConj_mono hf.halve hg.halve) (by
    have hp : ((F (.own Qp.half) ∗ (F (.own Qp.half) -∗ F .full)) ∗ (G (.own Qp.half) ∗ (G (.own Qp.half) -∗ G .full))) =
        ((F (.own Qp.half) ∗ G (.own Qp.half)) ∗ ((F (.own Qp.half) -∗ F .full) ∗ (G (.own Qp.half) -∗ G .full))) := by sep_perm
    rw [hp]; refine sepConj_mono_right _ (sepImp_intro ?_)
    have hp2 : (((F (.own Qp.half) -∗ F .full) ∗ (G (.own Qp.half) -∗ G .full)) ∗ (F (.own Qp.half) ∗ G (.own Qp.half))) =
        (((F (.own Qp.half) -∗ F .full) ∗ F (.own Qp.half)) ∗ ((G (.own Qp.half) -∗ G .full) ∗ G (.own Qp.half))) := by sep_perm
    rw [hp2]; exact sepConj_mono (sepImp_mp _ _) (sepImp_mp _ _))⟩

private theorem halve_exists_det {α : Sort _} {G H : α → Dfrac → SepProp}
    (hsplit : ∀ x, G x .full = (G x (.own Qp.half) ∗ G x (.own Qp.half)))
    (hagree : ∀ x y, (G x (.own Qp.half) ∗ G y (.own Qp.half)) ⊢ ⌜x = y⌝)
    [hh : ∀ x, Halveable (H x)] : Halveable (fun dq => ∃ₛ x, G x dq ∗ H x dq) :=
  ⟨sepExists_elim fun x => by
    rw [hsplit x]; refine Entails.trans (sepConj_mono_right _ (hh x).halve) ?_
    have hp1 : ((G x (.own Qp.half) ∗ G x (.own Qp.half)) ∗ (H x (.own Qp.half) ∗ (H x (.own Qp.half) -∗ H x .full))) =
        ((G x (.own Qp.half) ∗ H x (.own Qp.half)) ∗ (G x (.own Qp.half) ∗ (H x (.own Qp.half) -∗ H x .full))) := by sep_perm
    rw [hp1]; refine sepConj_mono (sepExists_intro (fun y => G y (.own Qp.half) ∗ H y (.own Qp.half)) x) (sepImp_intro ?_)
    rw [sepExists_sepConj_right]; refine sepExists_elim fun y => ?_
    have hp2 : ((G x (.own Qp.half) ∗ (H x (.own Qp.half) -∗ H x .full)) ∗ (G y (.own Qp.half) ∗ H y (.own Qp.half))) =
        ((G x (.own Qp.half) ∗ G y (.own Qp.half)) ∗ ((H x (.own Qp.half) -∗ H x .full) ∗ H y (.own Qp.half))) := by sep_perm
    rw [hp2]; refine Entails.trans (sepConj_mono_left _ (assert_pure_left (hagree x y))) ?_
    rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hxy => ?_; subst hxy
    rw [← hsplit x]; exact Entails.trans (sepConj_mono_right _ (sepImp_mp _ _)) (sepExists_intro (fun z => G z .full ∗ H z .full) x)⟩

private theorem halve_ex_pad (p : BitVec 64) (k : Nat) (H : List (BitVec 8) → Dfrac → SepProp) [∀ b, Halveable (H b)] :
    Halveable (fun dq => ∃ₛ b : List (BitVec 8), (⌜b.length = k⌝ ∗ ptsTo p dq b) ∗ H b dq) :=
  halve_exists_det
    (fun b => by
      have hp : (⌜b.length = k⌝ : SepProp) = (⌜b.length = k⌝ ∗ ⌜b.length = k⌝) := by rw [pure_sepConj_pure, and_self]
      rw [ptsTo_half_split]; conv_lhs => rw [hp]
      sep_perm)
    (fun b1 b2 => by rw [sepConj_assoc]; refine pure_sepConj_elim_left fun h1 => ?_; rw [sepConj_left_comm]; exact pure_sepConj_elim_left fun h2 => ptsTo_agree (h1.trans h2.symm))

private theorem halve_ex_u64 (p : BitVec 64) (H : BitVec 64 → Dfrac → SepProp) [∀ w, Halveable (H w)] :
    Halveable (fun dq => ∃ₛ w : BitVec 64, ptsToU64 p dq w ∗ H w dq) :=
  halve_exists_det (fun w => ptsTo_half_split p (leBytes64 w)) (fun w1 w2 =>
    Entails.trans (ptsTo_agree (by simp)) (pure_elim fun h => pure_intro (by simpa using congrArg (fun bs => word64OfBytesLE bs 0) h)))

private theorem halve_ex_cap (p : BitVec 64) (H : Nat → Dfrac → SepProp) [∀ c, Halveable (H c)] :
    Halveable (fun dq => ∃ₛ c : Nat, (⌜c < 2 ^ 63⌝ ∗ ptsToU64 p dq (BitVec.ofNat 64 c)) ∗ H c dq) :=
  halve_exists_det
    (fun c => by
      have hp : (⌜c < 2 ^ 63⌝ : SepProp) = (⌜c < 2 ^ 63⌝ ∗ ⌜c < 2 ^ 63⌝) := by rw [pure_sepConj_pure, and_self]
      rw [show ptsToU64 p .full (BitVec.ofNat 64 c) = (ptsToU64 p (.own Qp.half) (BitVec.ofNat 64 c) ∗ ptsToU64 p (.own Qp.half) (BitVec.ofNat 64 c)) from ptsTo_half_split p _]
      conv_lhs => rw [hp]
      sep_perm)
    (fun c1 c2 => by
      rw [sepConj_assoc]; refine pure_sepConj_elim_left fun h1 => ?_; rw [sepConj_left_comm]; refine pure_sepConj_elim_left fun h2 => ?_
      refine Entails.trans (ptsTo_agree (by simp)) (pure_elim fun h => pure_intro ?_)
      have hn := congrArg BitVec.toNat (show BitVec.ofNat 64 c1 = BitVec.ofNat 64 c2 by simpa using congrArg (fun bs => word64OfBytesLE bs 0) h)
      simp only [BitVec.toNat_ofNat] at hn; omega)

private theorem halve_vec_hdr (p : BitVec 64) (len : Nat) (φ : Nat → BitVec 64 → Prop) (Body : Nat → BitVec 64 → Dfrac → SepProp)
    (hcap : ∀ c bp, φ c bp → c < 2 ^ 63) [hb : ∀ c bp, Halveable (Body c bp)] :
    Halveable (fun dq => ∃ₛ cap : Nat, ∃ₛ bufPtr : BitVec 64, ⌜φ cap bufPtr⌝ ∗
      ptsToU64 p dq (BitVec.ofNat 64 cap) ∗ ptsToU64 (p + 8#64) dq bufPtr ∗ ptsToU64 (p + 16#64) dq (BitVec.ofNat 64 len) ∗ Body cap bufPtr dq) := by
  have heq : ∀ dq, (∃ₛ cap : Nat, ∃ₛ bufPtr : BitVec 64, ⌜φ cap bufPtr⌝ ∗ ptsToU64 p dq (BitVec.ofNat 64 cap) ∗ ptsToU64 (p + 8#64) dq bufPtr ∗
      ptsToU64 (p + 16#64) dq (BitVec.ofNat 64 len) ∗ Body cap bufPtr dq) =
      (∃ₛ cap : Nat, (⌜cap < 2 ^ 63⌝ ∗ ptsToU64 p dq (BitVec.ofNat 64 cap)) ∗ ∃ₛ bufPtr : BitVec 64, ptsToU64 (p + 8#64) dq bufPtr ∗
        (⌜φ cap bufPtr⌝ ∗ ptsToU64 (p + 16#64) dq (BitVec.ofNat 64 len) ∗ Body cap bufPtr dq)) := by
    intro dq; apply sepExists_congr; intro cap; rw [sepExists_sepConj_right]; apply sepExists_congr; intro bp
    have hp : (⌜φ cap bp⌝ : SepProp) = (⌜cap < 2 ^ 63⌝ ∗ ⌜φ cap bp⌝) := by
      rw [pure_sepConj_pure]; exact congrArg AtomSep.pure (propext ⟨fun h => ⟨hcap cap bp h, h⟩, And.right⟩)
    conv_lhs => rw [hp]
    sep_perm
  simp only [heq]; exact @halve_ex_cap p _ fun _ => @halve_ex_u64 (p + 8#64) _ _

private instance halve_vecU8 {block : BitVec 64 → Nat → SepProp} {p : BitVec 64} {bs : List (BitVec 8)} :
    Halveable (fun dq => RustVecU8Own block p dq bs) := halve_vec_hdr p bs.length _ _ fun _ _ ⟨_, _, h, _⟩ => h

private instance halve_msgKey {block : BitVec 64 → Nat → SepProp} {p : BitVec 64} {mk : ProtoMessageKeyData} :
    Halveable (fun dq => ProtoMessageKeyOwn block p dq mk) := by
  have heq : ∀ dq, ProtoMessageKeyOwn block p dq mk = ∃ₛ pad, (⌜pad.length = 4⌝ ∗ ptsTo (p + 100#64) dq pad) ∗
      (⌜p.toNat + 104 ≤ 2 ^ 64⌝ ∗ RustVecU8Own block p dq mk.cipherKey ∗ RustVecU8Own block (p + 24#64) dq mk.macKey ∗
        RustVecU8Own block (p + 48#64) dq mk.iv ∗ RustVecU8Own block (p + 72#64) dq mk.seed ∗ ptsToU32 (p + 96#64) dq mk.index) := by
    intro dq; unfold ProtoMessageKeyOwn; apply sepExists_congr; intro pad; rw [← pure_sepConj_pure]; sep_perm
  simp only [heq]; exact halve_ex_pad (p + 100#64) 4 _

private instance halve_msgKeySlice {block : BitVec 64 → Nat → SepProp} (p : BitVec 64) (mks : List ProtoMessageKeyData) :
    Halveable (fun dq => ProtoMessageKeySliceOwn block p dq mks) := by
  induction mks generalizing p with
  | nil => dsimp only [ProtoMessageKeySliceOwn]; infer_instance
  | cons _ _ ih => dsimp only [ProtoMessageKeySliceOwn]; have := ih (p + 104#64); infer_instance

private instance halve_vecMsgKey {block : BitVec 64 → Nat → SepProp} {p : BitVec 64} {mks : List ProtoMessageKeyData} :
    Halveable (fun dq => VecProtoMessageKeyOwn block p dq mks) := halve_vec_hdr p mks.length _ _ fun _ _ ⟨_, _, h, _⟩ => h

private instance halve_optChainKey {block : BitVec 64 → Nat → SepProp} {p : BitVec 64} {opt : Option ProtoChainKeyData} :
    Halveable (fun dq => OptProtoChainKeyOwn block p dq opt) := by
  cases opt with
  | none =>
    have heq : ∀ dq, OptProtoChainKeyOwn block p dq none = ∃ₛ t, (⌜t.length = 24⌝ ∗ ptsTo (p + 8#64) dq t) ∗ (⌜p.toNat + 32 ≤ 2 ^ 64⌝ ∗ ptsToU64 p dq vecNoneNicheWord) := by
      intro dq; unfold OptProtoChainKeyOwn; apply sepExists_congr; intro t; rw [← pure_sepConj_pure]; sep_perm
    simp only [heq]; exact halve_ex_pad (p + 8#64) 24 _
  | some ck =>
    have heq : ∀ dq, OptProtoChainKeyOwn block p dq (some ck) = ∃ₛ pad, (⌜pad.length = 4⌝ ∗ ptsTo (p + 28#64) dq pad) ∗
        (⌜p.toNat + 32 ≤ 2 ^ 64⌝ ∗ RustVecU8Own block p dq ck.key ∗ ptsToU32 (p + 24#64) dq ck.index) := by
      intro dq; unfold OptProtoChainKeyOwn; apply sepExists_congr; intro pad; rw [← pure_sepConj_pure]; sep_perm
    simp only [heq]; exact halve_ex_pad (p + 28#64) 4 _

private instance halve_chain {block : BitVec 64 → Nat → SepProp} {p : BitVec 64} {ch : ProtoChainData} :
    Halveable (fun dq => ProtoChainOwn block p dq ch) := by unfold ProtoChainOwn; infer_instance

private instance halve_chainSlice {block : BitVec 64 → Nat → SepProp} (p : BitVec 64) (chs : List ProtoChainData) :
    Halveable (fun dq => ProtoChainSliceOwn block p dq chs) := by
  induction chs generalizing p with
  | nil => dsimp only [ProtoChainSliceOwn]; infer_instance
  | cons _ _ ih => dsimp only [ProtoChainSliceOwn]; have := ih (p + 104#64); infer_instance

private instance halve_vecChain {block : BitVec 64 → Nat → SepProp} {p : BitVec 64} {chs : List ProtoChainData} :
    Halveable (fun dq => VecProtoChainOwn block p dq chs) := halve_vec_hdr p chs.length _ _ fun _ _ ⟨_, _, h, _⟩ => h

private instance halve_optChain {block : BitVec 64 → Nat → SepProp} {p : BitVec 64} {opt : Option ProtoChainData} :
    Halveable (fun dq => OptProtoChainOwn block p dq opt) := by
  cases opt with
  | none =>
    have heq : ∀ dq, OptProtoChainOwn block p dq none = ∃ₛ t, (⌜t.length = 96⌝ ∗ ptsTo (p + 8#64) dq t) ∗ (⌜p.toNat + 104 ≤ 2 ^ 64⌝ ∗ ptsToU64 p dq vecNoneNicheWord) := by
      intro dq; unfold OptProtoChainOwn; apply sepExists_congr; intro t; rw [← pure_sepConj_pure]; sep_perm
    simp only [heq]; exact halve_ex_pad (p + 8#64) 96 _
  | some _ => dsimp only [OptProtoChainOwn]; infer_instance

private instance halve_optPreKey {block : BitVec 64 → Nat → SepProp} {p : BitVec 64} {opt : Option ProtoPendingPreKeyData} :
    Halveable (fun dq => OptPendingPreKeyOwn block p dq opt) := by
  cases opt with
  | none =>
    have heq : ∀ dq, OptPendingPreKeyOwn block p dq none = ∃ₛ t, (⌜t.length = 40⌝ ∗ ptsTo (p + 8#64) dq t) ∗ (⌜p.toNat + 48 ≤ 2 ^ 64⌝ ∗ ptsToU64 p dq vecNoneNicheWord) := by
      intro dq; unfold OptPendingPreKeyOwn; apply sepExists_congr; intro t; rw [← pure_sepConj_pure]; sep_perm
    simp only [heq]; exact halve_ex_pad (p + 8#64) 40 _
  | some pk =>
    cases hid : pk.preKeyId with
    | none =>
      have heq : ∀ dq, OptPendingPreKeyOwn block p dq (some pk) = ∃ₛ padEnd, (⌜padEnd.length = 4⌝ ∗ ptsTo (p + 44#64) dq padEnd) ∗
          ∃ₛ padId, (⌜padId.length = 4⌝ ∗ ptsTo (p + 28#64) dq padId) ∗ (⌜p.toNat + 48 ≤ 2 ^ 64⌝ ∗ RustVecU8Own block p dq pk.baseKey ∗
            ptsToU32 (p + 24#64) dq 0#32 ∗ ptsToU64 (p + 32#64) dq pk.timestamp ∗ ptsToU32 (p + 40#64) dq pk.signedPreKeyId) := by
        intro dq; unfold OptPendingPreKeyOwn; simp only [hid]; apply sepExists_congr; intro padEnd
        simp only [sepExists_sepConj_left, sepExists_sepConj_right]; apply sepExists_congr; intro padId; rw [← pure_sepConj_pure]; sep_perm
      simp only [heq]; exact @halve_ex_pad (p + 44#64) 4 _ fun _ => @halve_ex_pad (p + 28#64) 4 _ _
    | some id =>
      have heq : ∀ dq, OptPendingPreKeyOwn block p dq (some pk) = ∃ₛ padEnd, (⌜padEnd.length = 4⌝ ∗ ptsTo (p + 44#64) dq padEnd) ∗
          (⌜p.toNat + 48 ≤ 2 ^ 64⌝ ∗ RustVecU8Own block p dq pk.baseKey ∗ ptsToU32 (p + 24#64) dq 1#32 ∗ ptsToU32 (p + 28#64) dq id ∗
            ptsToU64 (p + 32#64) dq pk.timestamp ∗ ptsToU32 (p + 40#64) dq pk.signedPreKeyId) := by
        intro dq; unfold OptPendingPreKeyOwn; simp only [hid]; apply sepExists_congr; intro padEnd; rw [← pure_sepConj_pure]; sep_perm
      simp only [heq]; exact halve_ex_pad (p + 44#64) 4 _

private instance halve_optKyber {block : BitVec 64 → Nat → SepProp} {p : BitVec 64} {opt : Option ProtoPendingKyberData} :
    Halveable (fun dq => OptPendingKyberOwn block p dq opt) := by
  cases opt with
  | none =>
    have heq : ∀ dq, OptPendingKyberOwn block p dq none = ∃ₛ t, (⌜t.length = 24⌝ ∗ ptsTo (p + 8#64) dq t) ∗ (⌜p.toNat + 32 ≤ 2 ^ 64⌝ ∗ ptsToU64 p dq vecNoneNicheWord) := by
      intro dq; unfold OptPendingKyberOwn; apply sepExists_congr; intro t; rw [← pure_sepConj_pure]; sep_perm
    simp only [heq]; exact halve_ex_pad (p + 8#64) 24 _
  | some pk =>
    have heq : ∀ dq, OptPendingKyberOwn block p dq (some pk) = ∃ₛ pad, (⌜pad.length = 4⌝ ∗ ptsTo (p + 28#64) dq pad) ∗
        (⌜p.toNat + 32 ≤ 2 ^ 64⌝ ∗ RustVecU8Own block p dq pk.ciphertext ∗ ptsToU32 (p + 24#64) dq pk.preKeyId) := by
      intro dq; unfold OptPendingKyberOwn; apply sepExists_congr; intro pad; rw [← pure_sepConj_pure]; sep_perm
    simp only [heq]; exact halve_ex_pad (p + 28#64) 4 _

set_option synthInstance.maxSize 2048 in
theorem split_sessionStructure_localReg (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (sd : ProtoSessionData) :
    SessionStructureOwn block ptr .full sd ⊢ SessionStructureOwn block ptr (.own Qp.half) sd ∗
      ptsToU32 (ptr + 0x154#64) (.own Qp.half) sd.localRegistrationId ∗
      ((SessionStructureOwn block ptr (.own Qp.half) sd ∗ ptsToU32 (ptr + 0x154#64) (.own Qp.half) sd.localRegistrationId) -∗
       SessionStructureOwn block ptr .full sd) := by
  let Pre : Dfrac → SepProp := fun dq =>
    ⌜ptr.toNat + 344 ≤ 2 ^ 64⌝ ∗ RustVecU8Own block ptr dq sd.localIdentityPublic ∗
    RustVecU8Own block (ptr + 0x18#64) dq sd.remoteIdentityPublic ∗ RustVecU8Own block (ptr + 0x30#64) dq sd.rootKey ∗
    VecProtoChainOwn block (ptr + 0x48#64) dq sd.receiverChains ∗ RustVecU8Own block (ptr + 0x60#64) dq sd.aliceBaseKey ∗
    RustVecU8Own block (ptr + 0x78#64) dq sd.pqRatchetState ∗ OptProtoChainOwn block (ptr + 0x90#64) dq sd.senderChain ∗
    OptPendingPreKeyOwn block (ptr + 0xf8#64) dq sd.pendingPreKey ∗ OptPendingKyberOwn block (ptr + 0x128#64) dq sd.pendingKyberPreKey ∗
    ptsToU32 (ptr + 0x148#64) dq sd.sessionVersion ∗ ptsToU32 (ptr + 0x14c#64) dq sd.previousCounter ∗
    ptsToU32 (ptr + 0x150#64) dq sd.remoteRegistrationId
  have hss : ∀ dq, SessionStructureOwn block ptr dq sd = (Pre dq ∗ ptsToU32 (ptr + 0x154#64) dq sd.localRegistrationId) := by
    intro dq; unfold SessionStructureOwn; dsimp only [Pre]; sep_perm
  have hpre : Halveable Pre := by dsimp only [Pre]; infer_instance
  have hreg : ptsToU32 (ptr + 0x154#64) .full sd.localRegistrationId =
      (ptsToU32 (ptr + 0x154#64) (.own Qp.half) sd.localRegistrationId ∗ ptsToU32 (ptr + 0x154#64) (.own Qp.half) sd.localRegistrationId) :=
    ptsTo_half_split _ _
  rw [hss .full, hss (.own Qp.half), hreg]; refine Entails.trans (sepConj_mono_left _ hpre.halve) ?_
  have hp1 : ((Pre (.own Qp.half) ∗ (Pre (.own Qp.half) -∗ Pre .full)) ∗
      (ptsToU32 (ptr + 0x154#64) (.own Qp.half) sd.localRegistrationId ∗ ptsToU32 (ptr + 0x154#64) (.own Qp.half) sd.localRegistrationId)) =
      ((Pre (.own Qp.half) ∗ ptsToU32 (ptr + 0x154#64) (.own Qp.half) sd.localRegistrationId) ∗
       ptsToU32 (ptr + 0x154#64) (.own Qp.half) sd.localRegistrationId ∗ (Pre (.own Qp.half) -∗ Pre .full)) := by sep_perm
  rw [hp1]; refine sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_))
  have hp2 : ((Pre (.own Qp.half) -∗ Pre .full) ∗ ((Pre (.own Qp.half) ∗ ptsToU32 (ptr + 0x154#64) (.own Qp.half) sd.localRegistrationId) ∗
       ptsToU32 (ptr + 0x154#64) (.own Qp.half) sd.localRegistrationId)) =
      (((Pre (.own Qp.half) -∗ Pre .full) ∗ Pre (.own Qp.half)) ∗
       (ptsToU32 (ptr + 0x154#64) (.own Qp.half) sd.localRegistrationId ∗ ptsToU32 (ptr + 0x154#64) (.own Qp.half) sd.localRegistrationId)) := by sep_perm
  rw [hp2, ← hreg]; exact sepConj_mono_left _ (sepImp_mp _ _)

theorem vt_slot_load_session {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (hctx : ctx ⊢ CliHrmLoadedCtx pl) :
    ctx ⊢ ⌜(pl.atomAddr sessionStoreVtAtom.id).toNat % 8 = 0 ∧ (pl.atomAddr sessionStoreVtAtom.id).toNat + 40 ≤ 2 ^ 48⌝ ∗
      ptsToU64 (pl.atomAddr sessionStoreVtAtom.id + 0x18#64) .discarded (pl.symAddr ExtDepsStoresLayout.loadSessionSym) :=
  Entails.trans (stores_trait_vtables_of_hrm_ctx hctx)
    (by dsimp only [StoresTraitVtablesLoaded]; exact pure_sepConj_elim_left fun ⟨h1, h2, _⟩ => pure_sepConj_intro_left ⟨h1, h2⟩ (by sep_cancel))

private theorem vt_slot_is_trusted_id {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (hctx : ctx ⊢ CliHrmLoadedCtx pl) :
    ctx ⊢ ⌜(pl.atomAddr identityStoreVtAtom.id).toNat % 8 = 0 ∧ (pl.atomAddr identityStoreVtAtom.id).toNat + 64 ≤ 2 ^ 48⌝ ∗
      ptsToU64 (pl.atomAddr identityStoreVtAtom.id + 0x30#64) .discarded (pl.symAddr ExtDepsStoresLayout.isTrustedIdentitySym) :=
  Entails.trans (stores_trait_vtables_of_hrm_ctx hctx)
    (by dsimp only [StoresTraitVtablesLoaded]; exact pure_sepConj_elim_left fun ⟨_, _, h1, h2, _⟩ => pure_sepConj_intro_left ⟨h1, h2⟩ (by sep_cancel))

private theorem ptsTo_eq_words192_u64 (p : BitVec 64) {bs : List (BitVec 8)} (hl : bs.length = 200) :
    ptsTo p .full bs = (Words192At p (bs.take 192) ∗ ptsToU64 (p + 0xc0#64) .full (word64OfBytesLE (bs.drop 192) 0)) := by
  have hbs : bs = bs.take 192 ++ bs.drop 192 := (List.take_append_drop 192 bs).symm
  have happ := ptsTo_append (addr := p) (dq := .full) (bs1 := bs.take 192) (bs2 := bs.drop 192) (by simp [hl])
  rw [← hbs, show BitVec.ofNat 64 (bs.take 192).length = 0xc0#64 by simp [hl]] at happ
  rw [happ, ptsTo_eq_words192 p (by simp [hl]), ptsTo_eq_u64 (p + 0xc0#64) (by simp [hl])]

theorem split_ptsTo_48_hdr (p : BitVec 64) {bs : List (BitVec 8)} (hl : bs.length = 48) :
    ptsTo p .full bs = (ptsToU64 p .full (word64OfBytesLE bs 0) ∗ ptsToU64 (p + 0x08#64) .full (word64OfBytesLE (bs.drop 8) 0) ∗
      ptsToU64 (p + 0x10#64) .full (word64OfBytesLE (bs.drop 16) 0) ∗ ptsToU128 (p + 0x18#64) .full (word128OfBytesLE (bs.drop 24) 0) ∗
      ptsToU64 (p + 0x28#64) .full (word64OfBytesLE (bs.drop 40) 0)) := by
  rw [split_ptsTo_word64 p (n := 40) hl, split_ptsTo_word64 (p + 8#64) (n := 32) (by simp [hl]),
    split_ptsTo_word64 ((p + 8#64) + 8#64) (n := 24) (by simp [hl]), split_ptsTo_word128 (((p + 8#64) + 8#64) + 8#64) (n := 8) (by simp [hl]),
    ptsTo_eq_u64 _ (by simp [hl])]
  simp only [List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd]

private theorem split_ptsTo_112 (p : BitVec 64) {bs : List (BitVec 8)} (hl : bs.length = 112) :
    ptsTo p .full bs = (ptsTo p .full (bs.take 48) ∗ ptsToU128 (p + 0x30#64) .full (word128OfBytesLE (bs.drop 48) 0) ∗
      ptsToU128 (p + 0x40#64) .full (word128OfBytesLE (bs.drop 64) 0) ∗ ptsToU128 (p + 0x50#64) .full (word128OfBytesLE (bs.drop 80) 0) ∗
      ptsToU128 (p + 0x60#64) .full (word128OfBytesLE (bs.drop 96) 0)) := by
  have hbs : bs = bs.take 48 ++ bs.drop 48 := (List.take_append_drop 48 bs).symm
  have happ := ptsTo_append (addr := p) (dq := .full) (bs1 := bs.take 48) (bs2 := bs.drop 48) (by simp [hl])
  rw [← hbs, show BitVec.ofNat 64 (bs.take 48).length = 0x30#64 by simp [hl]] at happ
  rw [happ, split_ptsTo_word128 (p + 0x30#64) (n := 48) (by simp [hl]), split_ptsTo_word128 ((p + 0x30#64) + 16#64) (n := 32) (by simp [hl]),
    split_ptsTo_word128 (((p + 0x30#64) + 16#64) + 16#64) (n := 16) (by simp [hl]), ptsTo_eq_u128 ((((p + 0x30#64) + 16#64) + 16#64) + 16#64) (by simp [hl])]
  simp only [List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd]

private theorem split_ptsTo_240 (p : BitVec 64) {bs : List (BitVec 8)} (hl : bs.length = 240) :
    ptsTo p .full bs = (ptsTo p .full (bs.take 48) ∗ Words192At (p + 0x30#64) (bs.drop 48)) := by
  have hbs : bs = bs.take 48 ++ bs.drop 48 := (List.take_append_drop 48 bs).symm
  have happ := ptsTo_append (addr := p) (dq := .full) (bs1 := bs.take 48) (bs2 := bs.drop 48) (by simp [hl])
  rw [← hbs, show BitVec.ofNat 64 (bs.take 48).length = 0x30#64 by simp [hl]] at happ
  rw [happ, ptsTo_eq_words192 (p + 0x30#64) (by simp [hl])]

theorem reaches_opt_drop_at (off nextOff : BitVec 64)
    (hoff : (off = 0xbc0#64 ∧ nextOff = 0xbcc#64) ∨ (off = 0x138#64 ∧ nextOff = 0x144#64))
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx P Frame : SepProp} [SepPersistent ctx]
    {rb : MachineRegs} {dropFn : BitVec 64} {rem : Nat} {post : BitVec 64 → SepProp}
    (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hdrop : AbiCallOk onExit dropFn ctx ExtDepsStoresLayout.noopRetSpec)
    (hsp : rb.sp.toNat % 16 = 0) (hx8 : rb.x8 = dropFn) (hpre : P ⊢ ctx ∗ regsOwn rb ∗ StackBelow rb.sp rem ∗ Frame)
    (hcont : ∀ rb', CalleeSavedPreserved rb rb' → Reaches onExit (pl.atomAddr encryptAtom.id + nextOff) (ctx ∗ regsOwn rb' ∗ StackBelow rb.sp rem ∗ Frame) post) :
    Reaches onExit (pl.atomAddr encryptAtom.id + off) P post := by
  have hcode := ctx_encrypt_code hctx; have _ := hcode; refine Reaches.mono_pre hpre ?_
  have hr : rb = { rb with x8 := dropFn } := by cases rb; dsimp only at hx8 ⊢; rw [hx8]
  rw [hr]
  rcases hoff with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (
    sym_branch hdz
    · sym_bind_regs r0; exact hcont r0 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · sym_steps; sym_step; sym_bind_regs rC
      refine reaches_blr_call (Frame := Frame) (rb := rC) (cap := rem) (nextPc := pl.atomAddr encryptAtom.id + _) hdrop (by dsimp only [rC]; exact hsp) rfl (Nat.zero_le rem)
        (by dsimp only [ExtDepsStoresLayout.noopRetSpec]; rw [show rC.sp = rb.sp from rfl, emp_sepConj]; sep_perm)
        fun rb' hcs => Reaches.mono_pre (by dsimp only [ExtDepsStoresLayout.noopRetSpec]; rw [show rC.sp = rb.sp from rfl, emp_sepConj]; exact Entails.rfl)
          (hcont rb' (AtomSep.CalleeSavedPreserved.trans (b := rC) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hcs)))

theorem otrSessionAfter_props {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {abortPre : SepProp}
    (hproto : CliExtProtocol onExit pl ctx m F K pops abortPre) (sd : ProtoSessionData) :
    (pops.otrSessionAfter sd).localRegistrationId = sd.localRegistrationId ∧
    pops.unackEval (pops.otrSessionAfter sd) = pops.unackEval sd ∧
    (pops.otrSessionAfter sd).pendingPreKey = sd.pendingPreKey := by
  rcases hproto.otr_session_after_eq sd with h | h <;> rw [h]
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, hproto.unackEval_clear_pqr sd, rfl⟩

/-! ## 2. Shared Frame/Post Definitions & Trust / Save / Apply / Store Tail (`+0xa8c..exit`) -/

@[expose] def EncryptFinishCore {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (rb0 : MachineRegs) (sretPtr ptPtr ptLen remotePtr localPtr sessPtr idPtr futPtr futVt wakerVt : BitVec 64)
    (sdCur : ProtoSessionData) (otr' : OutgoingTripleRatchet (List (BitVec 8))) (remoteIk : IdentityKey) (cm : CiphertextMessageVal) : SepProp :=
  let spF := rb0.sp - 3040#64
  ptsToUninit sretPtr 248 ∗ ptsToUninit spF 0x38 ∗ ptsToU64 (spF + 0x38#64) .full (spF + 0x288#64) ∗
    ptsToU64 (spF + 0x40#64) .full (spF + 0x350#64) ∗ ptsToU64 (spF + 0x48#64) .full (spF + 0xc0#64) ∗ ptsToU64 (spF + 0x50#64) .full (spF + 0x128#64) ∗
    EncryptLocals pl spF ptPtr ptLen remotePtr localPtr sessPtr idPtr ∗ RustVecVecU8Own m.Block (spF + 0x110#64) .full [] ∗
    SessionStructureOwn m.Block (spF + 0x128#64) .full sdCur ∗ ptsToU64 (spF + 0x280#64) .full (spF + 0x128#64) ∗
    OutgoingTripleRatchetOwn m.Block (spF + 0x288#64) .full otr' ∗ IdentityKeyAt (spF + 0x350#64) .full remoteIk ∗
    CiphertextMessageOwn m.Block (spF + 0x370#64) .full cm ∗ EncryptPollSlots spF 1#8 futPtr futVt wakerVt ∗
    ptsToUninit (spF + 0x4a0#64) 216 ∗ ptsToUninit (spF + 0x578#64) 8 ∗ ptsToUninit (spF + 0x580#64) 0x600 ∗ SavedRegs96 (spF + 0xb80#64) rb0

@[expose] def EncryptExitPost (rb0 : MachineRegs) (rem : Nat) (Out : SepProp) (pc' : BitVec 64) : SepProp :=
  ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 3040) ∗ Out

@[expose] def EncryptEvalHwand {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (paOrig saOrig : Nat)
    (sretPtr ptPtr remotePtr localPtr sessPtr idPtr : BitVec 64)
    (dqPt dqR dqL dqFs dqTape : Dfrac) (entries : FsPath → Option FsEntry)
    (ptext rName lName : List (BitVec 8)) (rDev lDev : BitVec 8)
    (Frame Out : SepProp)
    (ev : HrmEval (CiphertextMessageVal × DirChanges × DirChanges × DirChanges)) : Prop :=
  match ev with
  | .panic => False
  | .err => ∀ (pa2 sa2 : Nat) (c1 c2 c3 : DirChanges) (np' : BitVec 64) (tp' : List (BitVec 8)), paOrig ≤ pa2 → saOrig ≤ sa2 →
      PollReadyCiphertextResultOwn m.Block sretPtr none ∗ ptsTo ptPtr dqPt ptext ∗
      CliAddressOwn m.Block remotePtr dqR rName rDev ∗ CliAddressOwn m.Block localPtr dqL lName lDev ∗
      DirOwn m.Block idPtr 1#64 0 .full c1 ∗ DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full c2 ∗
      DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full c3 ∗ CoinsState pl dqTape np' tp' ∗ CliHwStorageInv pl ∗
      openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa2 sa2 ∗ Frame ⊢ Out
  | .ok (cmOut, c1, c2, c3) => ∀ (pa2 sa2 : Nat) (np' : BitVec 64) (tp' : List (BitVec 8)), paOrig ≤ pa2 → saOrig ≤ sa2 →
      PollReadyCiphertextResultOwn m.Block sretPtr (some cmOut) ∗ ptsTo ptPtr dqPt ptext ∗
      CliAddressOwn m.Block remotePtr dqR rName rDev ∗ CliAddressOwn m.Block localPtr dqL lName lDev ∗
      DirOwn m.Block idPtr 1#64 0 .full c1 ∗ DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full c2 ∗
      DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full c3 ∗ CoinsState pl dqTape np' tp' ∗ CliHwStorageInv pl ∗
      openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa2 sa2 ∗ Frame ⊢ Out

@[expose] def ratchetEncFromUnack
    (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps)
    (entries : FsPath → Option FsEntry) (ptext : List (BitVec 8))
    (rName : List (BitVec 8)) (rDev : BitVec 8) (lName : List (BitVec 8)) (lDev : BitVec 8)
    (chIdOwn chIdPeers chSess : DirChanges) (tape : List (BitVec 8))
    (sd : ProtoSessionData) (otr : OutgoingTripleRatchet (List (BitVec 8))) (remoteIk : IdentityKey) :
    HrmEval (CiphertextMessageVal × DirChanges × DirChanges × DirChanges) :=
  let padded := coinsTapePad tape
  match pops.unackEval sd with
  | none => .err
  | some none =>
    if otr.senderChainKey.index == BitVec.allOnes 32 || sendPanicsB (spqrDeps F K) (spqrHkdfWith F) otr.pqrState padded then .panic
    else match sops.otrEncryptEval F K otr ptext none padded with
      | .error _ => .err
      | .ok (sm, otr') => ratchetEncFinish sops entries rName rDev chIdOwn chIdPeers chSess [] sd (.signal sm sm.addresses) remoteIk otr'
  | some (some (opkId, kpkId, tvSec, _tvNsec, bk, kyberCtOpt, spkId)) =>
    if (tvSec + 2592000#64).slt 0#64 then .err
    else
      let kyberOpt : Option KyberPayload := match kpkId, kyberCtOpt with | some id, some bs => some ⟨id, bs⟩ | _, _ => none
      let serAddrs := serializeProtocolAddresses uuidTryParse lName (lDev.zeroExtend 32) rName (rDev.zeroExtend 32)
      if otr.senderChainKey.index == BitVec.allOnes 32 || sendPanicsB (spqrDeps F K) (spqrHkdfWith F) otr.pqrState padded then .panic
      else match sops.otrEncryptEval F K otr ptext serAddrs padded with
        | .error _ => .err
        | .ok (sm, otr') =>
          match pops.pksmBuild otr'.sessionVersion sd.localRegistrationId opkId spkId kyberOpt bk otr'.localIdentityKey sm with
          | .error _ => .err
          | .ok pm => ratchetEncFinish sops entries rName rDev chIdOwn chIdPeers chSess [] sd (.preKey pm sm.addresses) remoteIk otr'

abbrev StoresDirSep {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (idPtr sessPtr : BitVec 64) (chIdOwn chIdPeers chSess : DirChanges) : SepProp :=
  DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗
  DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
  DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗ openatCap

private def TrustFinishPost {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} (m : MallocngIface onExit pl)
    (paOrig saOrig : Nat) (sretPtr remotePtr sessPtr idPtr : BitVec 64) (dqR dqFs : Dfrac) (entries : FsPath → Option FsEntry)
    (rName : List (BitVec 8)) (rDev : BitVec 8) (Frame Out : SepProp) (ev : HrmEval (CiphertextMessageVal × DirChanges × DirChanges × DirChanges)) : Prop :=
  match ev with
  | .panic => False
  | .err => ∀ (pa' sa' : Nat) (c1 c2 c3 : DirChanges), paOrig ≤ pa' → saOrig ≤ sa' →
      PollReadyCiphertextResultOwn m.Block sretPtr none ∗ CliAddressRef m.Block remotePtr dqR rName rDev ∗
      StoresDirSep m idPtr sessPtr c1 c2 c3 ∗ fsEntries dqFs entries ∗ m.Heap pa' sa' ∗ Frame ⊢ Out
  | .ok (cmOut, c1, c2, c3) => ∀ pa' sa' : Nat, paOrig ≤ pa' → saOrig ≤ sa' →
      PollReadyCiphertextResultOwn m.Block sretPtr (some cmOut) ∗ CliAddressRef m.Block remotePtr dqR rName rDev ∗
      StoresDirSep m idPtr sessPtr c1 c2 c3 ∗ fsEntries dqFs entries ∗ m.Heap pa' sa' ∗ Frame ⊢ Out

section FinishAndPrekey

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
  {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
  {abortPre Frame Out : SepProp}

set_option maxHeartbeats 400000 in
private theorem encrypt_apply_step {rb0 rb : MachineRegs} {rem pa1 sa1 : Nat}
    {sretPtr : BitVec 64} {sd : ProtoSessionData} {otr' : OutgoingTripleRatchet (List (BitVec 8))}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hproto : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3040 ≤ rb0.sp.toNat) (hrem : 128 + max m.mallocStackNeed m.freeStackNeed ≤ rem)
    (hpa1 : mallocPhysCost 32 ≤ pa1) (hsa1 : mallocSlotsCost 32 ≤ sa1)
    (hsp : rb.sp = rb0.sp - 3040#64) (hx19 : rb.x19 = sretPtr) (hx20 : rb.x20 = (rb0.sp - 3040#64) + 0x58#64)
    (hx25 : rb.x25 = (rb0.sp - 3040#64) + 0x580#64) (hx26 : rb.x26 = (rb0.sp - 3040#64) + 0x9d0#64)
    (hx27 : rb.x27 = resultOkNeg2Word) (hx28 : rb.x28 = (rb0.sp - 3040#64) + 0x4a0#64) (hsimd : SimdCsEq rb0 rb) :
    let spF := rb0.sp - 3040#64
    ReachesAt onExit (pl.atomAddr encryptAtom.id + 0xdb0#64) (pl.atomAddr encryptAtom.id + 0xe04#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToU64 (spF + 0x38#64) .full (spF + 0x288#64) ∗
        SessionStructureOwn m.Block (spF + 0x128#64) .full (pops.otrSessionAfter sd) ∗ ptsToU64 (spF + 0x280#64) .full (spF + 0x128#64) ∗
        OutgoingTripleRatchetOwn m.Block (spF + 0x288#64) .full otr' ∗ ptsToU8 (spF + 0x469#64) .full 1#8 ∗
        ptsToUninit (spF + 0x580#64) 200 ∗ m.Heap pa1 sa1)
      (∃ₛ r : MachineRegs, ⌜r.sp = spF ∧ r.x19 = sretPtr ∧ r.x20 = spF + 0x58#64 ∧ r.x25 = spF + 0x580#64 ∧
          r.x26 = spF + 0x9d0#64 ∧ r.x28 = spF + 0x4a0#64 ∧ SimdCsEq rb0 r⌝ ∗
        regsOwn r ∗ StackBelow spF rem ∗ ptsToU64 (spF + 0x38#64) .full (spF + 0x288#64) ∗
        SessionStructureOwn m.Block (spF + 0x128#64) .full (applyOtrProto otr' sd) ∗ ptsToU64 (spF + 0x280#64) .full (spF + 0x128#64) ∗
        ptsToUninit (spF + 0x288#64) 200 ∗ ptsToU8 (spF + 0x469#64) .full 0#8 ∗
        ptsToUninit (spF + 0x580#64) 200 ∗ m.Heap (pa1 - mallocPhysCost 32) (sa1 - mallocSlotsCost 32)) := by
  have hcode := ctx_encrypt_code hctx; have hven_app := hpl.no_veneers encryptAtom.id 0xe00
  have _ := hcode; have _ := hven_app; have _ := hrem; have _ := hpa1; have _ := hsa1; intro spF; unfold ReachesAt
  have hs580_200 : (spF + 0x580#64).toNat + (8 + 192) ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  refine reaches_apply_sub (relocAt_of_relocHead (relocHead_otr m.Block otr') (by decide) (spF + 0x288#64) (spF + 0x580#64) hs580_200) (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨bs200, hl200⟩
  refine reaches_apply_sub (Entails.of_eq (ptsTo_eq_words192_u64 (spF + 0x288#64) hl200)) (by sep_frame; exact Entails.rfl) ?_
  have hr : rb = { rb with sp := spF, x19 := sretPtr, x20 := spF + 0x58#64, x25 := spF + 0x580#64, x26 := spF + 0x9d0#64, x27 := resultOkNeg2Word, x28 := spF + 0x4a0#64 } := by
    cases rb; simp_all only [spF]
  rw [hr]; dsimp only [Words192At, spF]; sym_steps to 0xe00
  repeat rw [← ptsToU128_pair_eq]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hdst_otr : (Words192At ((rb0.sp - 3040#64) + 0x580#64) (bs200.take 192) ∗
      ptsToU64 ((rb0.sp - 3040#64) + 0x640#64) .full (word64OfBytesLE (bs200.drop 192) 0) ∗
      (ptsTo ((rb0.sp - 3040#64) + 0x580#64) .full bs200 -∗ OutgoingTripleRatchetOwn m.Block ((rb0.sp - 3040#64) + 0x580#64) .full otr')) ⊢
      OutgoingTripleRatchetOwn m.Block ((rb0.sp - 3040#64) + 0x580#64) .full otr' := by
    have heq := (ptsTo_eq_words192_u64 ((rb0.sp - 3040#64) + 0x580#64) hl200).symm
    rw [add_off _ 0x580#64 0xc0#64 0x640#64] at heq; dsimp only [Words192At] at heq ⊢
    refine Entails.trans ?_ (sepImp_mp_swap (ptsTo ((rb0.sp - 3040#64) + 0x580#64) .full bs200) _); rw [← heq]; sep_perm
  have hsrc_otr := (ptsTo_eq_words192_u64 ((rb0.sp - 3040#64) + 0x288#64) hl200).symm
  dsimp only [Words192At] at hdst_otr hsrc_otr
  refine reaches_apply_sub hdst_otr (by dsimp only [ptsToU128, ptsToU64]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub (Entails.of_eq hsrc_otr) (by dsimp only [ptsToU128, ptsToU64]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  f_pts ((rb0.sp - 3040#64) + 0x288#64) 200 hl200; clean_ctx ctx
  sym_call (hproto.otr_apply_to_session_ok ((rb0.sp - 3040#64) + 0x580#64) ((rb0.sp - 3040#64) + 0x128#64) otr' (pops.otrSessionAfter sd) pa1 sa1)
  have hcsApp := ‹CalleeSavedPreserved _ _›; rw [applyOtrProto_otrSessionAfter (hproto.otr_session_after_eq sd)]
  sym_bind_regs rOut; have _ := simdCsEq_trans_cs hsimd hcsApp ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩; sym_pack_post [rOut]

set_option maxHeartbeats 400000 in
private theorem encrypt_apply_from_db0 {rb0 rb : MachineRegs} {rem pa1 sa1 paOrig saOrig : Nat}
    {sretPtr ptPtr ptLen remotePtr localPtr sessPtr idPtr futPtr1 wakerVt : BitVec 64} {dqR dqFs : Dfrac}
    {entries : FsPath → Option FsEntry} {rName : List (BitVec 8)} {rDev : BitVec 8} {chIdOwn chIdPeers' chSess : DirChanges}
    {sd : ProtoSessionData} {otr' : OutgoingTripleRatchet (List (BitVec 8))} {remoteIk : IdentityKey} {cm : CiphertextMessageVal}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (hproto : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3040 ≤ rb0.sp.toNat)
    (hrem : 256 + m.mallocStackNeed + m.freeStackNeed + sops.pollStack ≤ rem) (hsret_al : sretPtr.toNat % 8 = 0) (hsret_248 : sretPtr.toNat + 248 ≤ 2 ^ 64)
    (hrName_le : rName.length ≤ 8180) (hch_sess : chSess.length ≤ 64) (hser_bnd : sops.sessSerBounded [] (some (applyOtrProto otr' sd)))
    (hpa1 : 3250000 + sops.sessPollPhys ≤ pa1) (hsa1 : 192 + sops.sessPollSlots ≤ sa1) (hpa_orig : paOrig ≤ pa1 - (3250000 + sops.sessPollPhys))
    (hsa_orig : saOrig ≤ sa1 - (192 + sops.sessPollSlots)) (hsp : rb.sp = rb0.sp - 3040#64) (hx19 : rb.x19 = sretPtr) (hx20 : rb.x20 = (rb0.sp - 3040#64) + 0x58#64)
    (hx25 : rb.x25 = (rb0.sp - 3040#64) + 0x580#64) (hx26 : rb.x26 = (rb0.sp - 3040#64) + 0x9d0#64) (hx27 : rb.x27 = resultOkNeg2Word)
    (hx28 : rb.x28 = (rb0.sp - 3040#64) + 0x4a0#64) (hsimd : SimdCsEq rb0 rb)
    (hwandOk : ∀ (pa' sa' : Nat) (serBs : List (BitVec 8)), sops.sessEnc [] (some (applyOtrProto otr' sd)) = some serBs → paOrig ≤ pa' → saOrig ≤ sa' →
      PollReadyCiphertextResultOwn m.Block sretPtr (some cm) ∗ CliAddressRef m.Block remotePtr dqR rName rDev ∗
      StoresDirSep m idPtr sessPtr chIdOwn chIdPeers' (dirUpsert chSess (addressTextBytes rName rDev) serBs) ∗ fsEntries dqFs entries ∗ m.Heap pa' sa' ∗ Frame ⊢ Out)
    (hwandErr : ∀ (pa' sa' : Nat) (c3 : DirChanges), sops.sessEnc [] (some (applyOtrProto otr' sd)) = none → paOrig ≤ pa' → saOrig ≤ sa' →
      PollReadyCiphertextResultOwn m.Block sretPtr none ∗ CliAddressRef m.Block remotePtr dqR rName rDev ∗
      StoresDirSep m idPtr sessPtr chIdOwn chIdPeers' c3 ∗ fsEntries dqFs entries ∗ m.Heap pa' sa' ∗ Frame ⊢ Out) :
    Reaches onExit (pl.atomAddr encryptAtom.id + 0xdb0#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 3040#64) rem ∗
        EncryptFinishCore m rb0 sretPtr ptPtr ptLen remotePtr localPtr sessPtr idPtr futPtr1 (pl.atomAddr saveIdentityFutVtAtom.id) wakerVt (pops.otrSessionAfter sd) otr' remoteIk cm ∗
        CliAddressRef m.Block remotePtr dqR rName rDev ∗ StoresDirSep m idPtr sessPtr chIdOwn chIdPeers' chSess ∗ fsEntries dqFs entries ∗ m.Heap pa1 sa1 ∗ Frame)
      (EncryptExitPost rb0 rem Out) := by
  have hpc32 := mallocPhysCost_le_linear 32; have hsc32 := mallocSlotsCost_le_const 32
  let spF := rb0.sp - 3040#64; dsimp only [EncryptFinishCore, EncryptPollSlots, EncryptExitPost]
  split_seg (spF + 0x580#64) [200, 0x538]
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
    (encrypt_apply_step hpl hctx hproto hsp0 hf_le (by omega) (by omega) (by omega) hsp hx19 hx20 hx25 hx26 hx27 hx28 hsimd) ?_
  sym_open_inv as ⟨r1, ha_sp, ha_19, ha_20, ha_25, ha_26, ha_28, hsimdA⟩
  merge_seg (spF + 0x580#64) [200, 0x538]; clean_ctx ctx
  exact Reaches.mono_pre (by dsimp only [EncryptPollSlots]; sep_cancel)
    (encrypt_store_session_from_e04 (m := m) (rb := r1) (pa1 := pa1 - mallocPhysCost 32) (sa1 := sa1 - mallocSlotsCost 32)
      (paOrig := paOrig) (saOrig := saOrig) (ptPtr := ptPtr) (ptLen := ptLen) (remotePtr := remotePtr) (localPtr := localPtr)
      (sessPtr := sessPtr) (idPtr := idPtr) (futPtr1 := futPtr1) (wakerVt := wakerVt) (w38 := (rb0.sp - 3040#64) + 0x288#64)
      (sdAfter := applyOtrProto otr' sd) (remoteIk := remoteIk) (cm := cm) (Frame := Frame)
      hpl hctx hm hs hsp0 hf_le hrem hsret_al hsret_248 hrName_le hch_sess hser_bnd (by omega) (by omega) (by omega) (by omega)
      ha_sp ha_19 ha_20 ha_25 ha_26 ha_28 hsimdA (fun pa' sa' serBs hs h1 h2 => by simpa only [sepConj_assoc] using hwandOk pa' sa' serBs hs h1 h2)
      (fun pa' sa' c3 hs h1 h2 => by simpa only [sepConj_assoc] using hwandErr pa' sa' c3 hs h1 h2))

private theorem split_ptsTo_bool_off8 (base : BitVec 64) (b : BitVec 8) {t : List (BitVec 8)} (ht : t.length = 39) :
    (ptsToU8 (base + 8#64) .full b ∗ ptsTo (base + 9#64) .full t) ⊢ ptsToU64 (base + 8#64) .full (word64OfBytesLE (b :: t) 0) ∗
      ptsToU64 (base + 16#64) .full (word64OfBytesLE ((b :: t).drop 8) 0) ∗ ptsToU128 (base + 24#64) .full (word128OfBytesLE ((b :: t).drop 16) 0) ∗
      ptsToU64 (base + 40#64) .full (word64OfBytesLE ((b :: t).drop 32) 0) := by
  have hm := (ptsTo_append (addr := base + 8#64) (dq := .full) (bs1 := [b]) (bs2 := t) (by simp [ht])).symm
  rw [show BitVec.ofNat 64 ([b] : List (BitVec 8)).length = 1#64 from rfl, add_off base 8#64 1#64 9#64] at hm
  exact Entails.trans (Entails.of_eq hm) (split_ptsTo_40_off8 base (by simp [ht]))

set_option maxHeartbeats 400000 in
private theorem encrypt_save_post_poll {rb0 rb : MachineRegs} {rem pa1 sa1 paOrig saOrig : Nat}
    {sretPtr ptPtr ptLen remotePtr localPtr sessPtr idPtr futPtr1 wakerVt : BitVec 64} {dqR dqFs : Dfrac}
    {entries : FsPath → Option FsEntry} {rName : List (BitVec 8)} {rDev : BitVec 8} {bSave : Bool} {chIdOwn chIdPeers' chSess : DirChanges}
    {sd : ProtoSessionData} {otr' : OutgoingTripleRatchet (List (BitVec 8))} {remoteIk : IdentityKey} {cm : CiphertextMessageVal}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (hproto : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3040 ≤ rb0.sp.toNat)
    (hrem : 256 + m.mallocStackNeed + m.freeStackNeed + sops.pollStack ≤ rem) (hsret_al : sretPtr.toNat % 8 = 0) (hsret_248 : sretPtr.toNat + 248 ≤ 2 ^ 64)
    (hrName_le : rName.length ≤ 8180) (hch_sess : chSess.length ≤ 64) (hser_bnd : sops.sessSerBounded [] (some (applyOtrProto otr' sd)))
    (hpa1 : 3250000 + sops.sessPollPhys ≤ pa1) (hsa1 : 192 + sops.sessPollSlots ≤ sa1) (hpa_orig : paOrig ≤ pa1 - (3250000 + sops.sessPollPhys))
    (hsa_orig : saOrig ≤ sa1 - (192 + sops.sessPollSlots)) (hsp : rb.sp = rb0.sp - 3040#64) (hx19 : rb.x19 = sretPtr) (hx20 : rb.x20 = (rb0.sp - 3040#64) + 0x58#64)
    (hx22 : rb.x22 = (rb0.sp - 3040#64) + 0x8b8#64) (hx25 : rb.x25 = (rb0.sp - 3040#64) + 0x580#64) (hx26 : rb.x26 = (rb0.sp - 3040#64) + 0x9d0#64)
    (hx28 : rb.x28 = (rb0.sp - 3040#64) + 0x4a0#64) (hsimd : SimdCsEq rb0 rb)
    (hwandOk : ∀ (pa' sa' : Nat) (serBs : List (BitVec 8)), sops.sessEnc [] (some (applyOtrProto otr' sd)) = some serBs → paOrig ≤ pa' → saOrig ≤ sa' →
      PollReadyCiphertextResultOwn m.Block sretPtr (some cm) ∗ CliAddressRef m.Block remotePtr dqR rName rDev ∗
      StoresDirSep m idPtr sessPtr chIdOwn chIdPeers' (dirUpsert chSess (addressTextBytes rName rDev) serBs) ∗ fsEntries dqFs entries ∗ m.Heap pa' sa' ∗ Frame ⊢ Out)
    (hwandErr : ∀ (pa' sa' : Nat) (c3 : DirChanges), sops.sessEnc [] (some (applyOtrProto otr' sd)) = none → paOrig ≤ pa' → saOrig ≤ sa' →
      PollReadyCiphertextResultOwn m.Block sretPtr none ∗ CliAddressRef m.Block remotePtr dqR rName rDev ∗
      StoresDirSep m idPtr sessPtr chIdOwn chIdPeers' c3 ∗ fsEntries dqFs entries ∗ m.Heap pa' sa' ∗ Frame ⊢ Out) :
    let spF := rb0.sp - 3040#64
    Reaches onExit (pl.atomAddr encryptAtom.id + 0xc1c#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 248 ∗ ptsToUninit spF 0x38 ∗ ptsToU64 (spF + 0x38#64) .full (spF + 0x288#64) ∗
        ptsToU64 (spF + 0x40#64) .full (spF + 0x350#64) ∗ ptsToU64 (spF + 0x48#64) .full (spF + 0xc0#64) ∗ ptsToU64 (spF + 0x50#64) .full (spF + 0x128#64) ∗
        EncryptLocals pl spF ptPtr ptLen remotePtr localPtr sessPtr idPtr ∗ RustVecVecU8Own m.Block (spF + 0x110#64) .full [] ∗
        SessionStructureOwn m.Block (spF + 0x128#64) .full (pops.otrSessionAfter sd) ∗ ptsToU64 (spF + 0x280#64) .full (spF + 0x128#64) ∗
        OutgoingTripleRatchetOwn m.Block (spF + 0x288#64) .full otr' ∗ IdentityKeyAt (spF + 0x350#64) .full remoteIk ∗
        CiphertextMessageOwn m.Block (spF + 0x370#64) .full cm ∗ EncryptPollSlots spF 1#8 futPtr1 (pl.atomAddr saveIdentityFutVtAtom.id) wakerVt ∗
        ptsToUninit (spF + 0x4a0#64) 216 ∗ ptsToUninit (spF + 0x578#64) 8 ∗ ExtDepsStoresLayout.PollReadyBoolResultOwn m.Block (spF + 0x580#64) (some bSave) ∗
        ptsToUninit (spF + 0x5b0#64) 0x3e0 ∗ ptsToUninit (spF + 0x990#64) 24 ∗ ptsToUninit (spF + 0x9a8#64) 0x1d8 ∗ SavedRegs96 (spF + 0xb80#64) rb0 ∗
        ExtDepsStoresLayout.BoxedFuture32Ptr3Own m.Block futPtr1 idPtr remotePtr (spF + 0x350#64) 1#8 ∗ CliAddressRef m.Block remotePtr dqR rName rDev ∗
        StoresDirSep m idPtr sessPtr chIdOwn chIdPeers' chSess ∗ fsEntries dqFs entries ∗ m.Heap pa1 sa1 ∗ Frame)
      (EncryptExitPost rb0 rem Out) := by
  have hcode := ctx_encrypt_code hctx; have hven_d1 := hpl.no_veneers encryptAtom.id 0xdac; have _ := hcode; have _ := hven_d1
  intro spF; unfold EncryptExitPost; have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  refine reaches_pers_extract hs.vt_save_identity ?_; dsimp only [DynFutureVtableLoaded]; sym_open_inv
  rw [pollReadyBool_some]; sym_open_inv as ⟨tail39, _, hl39⟩
  have hl40 : ((if bSave then (1#8 : BitVec 8) else 0#8) :: tail39).length = 40 := by simp [hl39]
  refine reaches_apply_sub (split_ptsTo_bool_off8 (spF + 0x580#64) _ hl39) (by sep_frame; exact Entails.rfl) ?_
  have hr : rb = { rb with sp := spF, x19 := sretPtr, x20 := spF + 0x58#64, x22 := spF + 0x8b8#64, x25 := spF + 0x580#64, x26 := spF + 0x9d0#64, x28 := spF + 0x4a0#64 } := by
    cases rb; simp_all only [spF]
  rw [hr]; dsimp only [EncryptLocals, EncryptPollSlots, spF]; sym_steps to 0xd90; sym_bind_regs rPreD1
  refine reaches_opt_drop_d90 (rb := rPreD1) (rem := rem) hctx hs.fut_drop_noop_ok (by dsimp only [rPreD1]; exact hspF_al) rfl
    (by rw [show rPreD1.sp = rb0.sp - 3040#64 from rfl]; sep_frame; exact Entails.rfl) fun rAfterD1 hcsD1 => ?_
  rw [show rPreD1.sp = rb0.sp - 3040#64 from rfl]
  refine reaches_forget_boxed32Ptr3 futPtr1 idPtr remotePtr ((rb0.sp - 3040#64) + 0x350#64) 1#8 (by sep_frame; exact Entails.rfl) fun _ => ?_
  have hd1_sp := hcsD1.sp_eq; have hd1_19 := hcsD1.x19_eq; have hd1_20 := hcsD1.x20_eq; have hd1_22 := hcsD1.x22_eq
  have hd1_24 := hcsD1.x24_eq; have hd1_25 := hcsD1.x25_eq; have hd1_26 := hcsD1.x26_eq; have hd1_27 := hcsD1.x27_eq; have hd1_28 := hcsD1.x28_eq
  have hrD1 : rAfterD1 = { rAfterD1 with sp := rb0.sp - 3040#64, x19 := sretPtr, x20 := (rb0.sp - 3040#64) + 0x58#64, x22 := futPtr1, x24 := pl.atomAddr saveIdentityFutVtAtom.id, x25 := (rb0.sp - 3040#64) + 0x580#64, x26 := (rb0.sp - 3040#64) + 0x9d0#64, x27 := resultOkNeg2Word, x28 := (rb0.sp - 3040#64) + 0x4a0#64 } := by
    cases rAfterD1; dsimp only [rPreD1, resultOkNeg2Word] at hd1_sp hd1_19 hd1_20 hd1_22 hd1_24 hd1_25 hd1_26 hd1_27 hd1_28 ⊢; rw [hd1_sp, hd1_19, hd1_20, hd1_22, hd1_24, hd1_25, hd1_26, hd1_27, hd1_28]
  rw [hrD1]; sym_steps to 0xdac; clean_ctx ctx
  sym_call (dealloc_no_refund_in_hrm_ctx m futPtr1 32 pa1 sa1 hpl hs.runtimeCtx hm); have hcsF1 := ‹CalleeSavedPreserved _ _›
  refine reaches_forget_poll48 ((rb0.sp - 3040#64) + 0x580#64) hl40 (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  f_pair24 ((rb0.sp - 3040#64) + 0x990#64); merge_seg ((rb0.sp - 3040#64) + 0x580#64) [48, 0x3e0, 24, 0x1d8]
  sym_bind_regs rDb0
  have hsimd_chain := simdCsEq_trans_cs (simdCsEq_trans_cs hsimd hcsD1 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) hcsF1 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact Reaches.mono_pre (by dsimp only [EncryptFinishCore, EncryptLocals, EncryptPollSlots, ptsToU128, ptsToU64, ptsToU8, ptsToU32]; sep_cancel)
    (encrypt_apply_from_db0 (m := m) (rb := rDb0) (pa1 := pa1) (sa1 := sa1) (paOrig := paOrig) (saOrig := saOrig)
      (ptPtr := ptPtr) (ptLen := ptLen) (remotePtr := remotePtr) (localPtr := localPtr) (sessPtr := sessPtr) (idPtr := idPtr)
      (futPtr1 := futPtr1) (wakerVt := wakerVt) (sd := sd) (otr' := otr') (remoteIk := remoteIk) (cm := cm) (Frame := Frame)
      hpl hctx hm hproto hs hsp0 hf_le hrem hsret_al hsret_248 hrName_le hch_sess hser_bnd hpa1 hsa1 hpa_orig hsa_orig
      rfl rfl rfl rfl rfl rfl rfl (by dsimp only [SimdCsEq, rDb0]; exact hsimd_chain) hwandOk hwandErr)

set_option maxHeartbeats 400000 in
private theorem encrypt_save_and_store_tail {rb0 rb : MachineRegs} {rem pa0 sa0 paOrig saOrig : Nat}
    {sretPtr ptPtr ptLen remotePtr localPtr sessPtr idPtr futPtr0 futVt0 wakerVt : BitVec 64} {dqR dqFs : Dfrac}
    {entries : FsPath → Option FsEntry} {rName : List (BitVec 8)} {rDev : BitVec 8} {chIdOwn chIdPeers chSess : DirChanges}
    {peerOpt : Option IdentityKey} {sd : ProtoSessionData} {otr' : OutgoingTripleRatchet (List (BitVec 8))} {remoteIk : IdentityKey} {cm : CiphertextMessageVal}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (hproto : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3040 ≤ rb0.sp.toNat)
    (hrem : 256 + m.mallocStackNeed + m.freeStackNeed + sops.pollStack ≤ rem) (hsret_al : sretPtr.toNat % 8 = 0) (hsret_248 : sretPtr.toNat + 248 ≤ 2 ^ 64)
    (hid_80 : idPtr.toNat + 80 ≤ 2 ^ 64) (hrName_le : rName.length ≤ 8180) (hval_id : DirValidRead entries identitiesDirBytes chIdPeers rName)
    (hch_peers : chIdPeers.length ≤ 64) (hch_sess : chSess.length ≤ 64) (hser_bnd : sops.sessSerBounded [] (some (applyOtrProto otr' sd)))
    (heval : evalPeerIdentity entries chIdPeers rName = some peerOpt) (hpa0 : 4340000 + sops.sessPollPhys + sops.pollPhys ≤ pa0) (hsa0 : 256 + sops.sessPollSlots + sops.pollSlots ≤ sa0)
    (hpa_orig : paOrig ≤ pa0 - (4340000 + sops.sessPollPhys + sops.pollPhys)) (hsa_orig : saOrig ≤ sa0 - (256 + sops.sessPollSlots + sops.pollSlots))
    (hsp : rb.sp = rb0.sp - 3040#64) (hx19 : rb.x19 = sretPtr) (hx20 : rb.x20 = (rb0.sp - 3040#64) + 0x58#64) (hx22 : rb.x22 = (rb0.sp - 3040#64) + 0x8b8#64)
    (hx25 : rb.x25 = (rb0.sp - 3040#64) + 0x580#64) (hx26 : rb.x26 = (rb0.sp - 3040#64) + 0x9d0#64) (hx28 : rb.x28 = (rb0.sp - 3040#64) + 0x4a0#64) (hsimd : SimdCsEq rb0 rb)
    (hwandOk : ∀ (pa' sa' : Nat) (serBs : List (BitVec 8)), sops.sessEnc [] (some (applyOtrProto otr' sd)) = some serBs → paOrig ≤ pa' → saOrig ≤ sa' →
      PollReadyCiphertextResultOwn m.Block sretPtr (some cm) ∗ CliAddressRef m.Block remotePtr dqR rName rDev ∗
      StoresDirSep m idPtr sessPtr chIdOwn (dirUpsert chIdPeers rName remoteIk.publicKey.serialize) (dirUpsert chSess (addressTextBytes rName rDev) serBs) ∗
      fsEntries dqFs entries ∗ m.Heap pa' sa' ∗ Frame ⊢ Out)
    (hwandErr : ∀ (pa' sa' : Nat) (c3 : DirChanges), sops.sessEnc [] (some (applyOtrProto otr' sd)) = none → paOrig ≤ pa' → saOrig ≤ sa' →
      PollReadyCiphertextResultOwn m.Block sretPtr none ∗ CliAddressRef m.Block remotePtr dqR rName rDev ∗
      StoresDirSep m idPtr sessPtr chIdOwn (dirUpsert chIdPeers rName remoteIk.publicKey.serialize) c3 ∗
      fsEntries dqFs entries ∗ m.Heap pa' sa' ∗ Frame ⊢ Out) :
    Reaches onExit (pl.atomAddr encryptAtom.id + 0xbf0#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 3040#64) rem ∗
        EncryptFinishCore m rb0 sretPtr ptPtr ptLen remotePtr localPtr sessPtr idPtr futPtr0 futVt0 wakerVt (pops.otrSessionAfter sd) otr' remoteIk cm ∗
        CliAddressRef m.Block remotePtr dqR rName rDev ∗ StoresDirSep m idPtr sessPtr chIdOwn chIdPeers chSess ∗ fsEntries dqFs entries ∗ m.Heap pa0 sa0 ∗ Frame)
      (EncryptExitPost rb0 rem Out) := by
  have hcode := ctx_encrypt_code hctx; have hpc32 := mallocPhysCost_le_linear 32; have hsc32 := mallocSlotsCost_le_const 32
  have _ := hcode; let spF := rb0.sp - 3040#64; dsimp only [EncryptFinishCore, EncryptExitPost, StoresDirSep]
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have hs580_al : ((rb0.sp - 3040#64) + 0x580#64).toNat % 8 = 0 := by bv_omega
  have hs580_48 : ((rb0.sp - 3040#64) + 0x580#64).toNat + 48 ≤ 2 ^ 64 := by bv_omega
  refine reaches_pers_extract (vt_slot_save_identity hctx) ?_; sym_open_inv
  split_seg (spF + 0x580#64) [48, 0x3e0, 24, 0x1d8]
  have hr : rb = { rb with sp := spF, x19 := sretPtr, x20 := spF + 0x58#64, x22 := spF + 0x8b8#64, x25 := spF + 0x580#64, x26 := spF + 0x9d0#64, x28 := spF + 0x4a0#64 } := by
    cases rb; simp_all only [spF]
  rw [hr]; dsimp only [EncryptLocals, EncryptPollSlots, spF]; sym_steps; sym_step; sym_bind_regs rCall1
  refine reaches_blr_call (rb := rCall1) (cap := rem) (nextPc := pl.atomAddr encryptAtom.id + 0xc04#64)
    (hs.save_identity_ok idPtr remotePtr ((rb0.sp - 3040#64) + 0x350#64) pa0 sa0) hspF_al rfl
    (by dsimp only [ExtDepsStoresSpecs.saveIdentitySpec, ExtDepsStoresSpecs.boxed32Ptr3TraitSpec]; omega)
    (by dsimp only [ExtDepsStoresSpecs.saveIdentitySpec, ExtDepsStoresSpecs.boxed32Ptr3TraitSpec]
        rw [show rCall1.sp = rb0.sp - 3040#64 from rfl, pure_eq_emp ⟨rfl, rfl, rfl, by omega, by omega⟩, emp_sepConj]; sep_frame; exact Entails.rfl)
    fun rRet1 hcs1 => ?_
  rw [show rCall1.sp = rb0.sp - 3040#64 from rfl]
  dsimp only [ExtDepsStoresSpecs.saveIdentitySpec, ExtDepsStoresSpecs.boxed32Ptr3TraitSpec]; sym_open_inv as ⟨hvt1⟩
  refine reaches_pers_extract hs.vt_save_identity ?_; dsimp only [DynFutureVtableLoaded]; sym_open_inv
  have h1_sp := hcs1.sp_eq; have h1_19 := hcs1.x19_eq; have h1_20 := hcs1.x20_eq; have h1_22 := hcs1.x22_eq
  have h1_25 := hcs1.x25_eq; have h1_26 := hcs1.x26_eq; have h1_28 := hcs1.x28_eq
  have hx1_1 : rRet1 = { rRet1 with sp := rb0.sp - 3040#64, x1 := pl.atomAddr saveIdentityFutVtAtom.id } := by
    cases rRet1; dsimp only [rCall1] at h1_sp hvt1 ⊢; rw [h1_sp, hvt1]
  rw [hx1_1]; sym_steps; sym_step; sym_bind_regs rPoll1
  refine reaches_blr_call (rb := rPoll1) (cap := rem) (nextPc := pl.atomAddr encryptAtom.id + 0xc1c#64)
    (hs.poll_save_identity_ok ((rb0.sp - 3040#64) + 0x580#64) rRet1.x0 idPtr remotePtr ((rb0.sp - 3040#64) + 0x350#64)
      dqR .full dqFs entries chIdPeers rName rDev remoteIk (pa0 - mallocPhysCost 32) (sa0 - mallocSlotsCost 32)) hspF_al rfl
    (by dsimp only [ExtDepsStoresSpecs.saveIdentityPollSpec]; omega)
    (by dsimp only [ExtDepsStoresSpecs.saveIdentityPollSpec]
        rw [show rPoll1.sp = rb0.sp - 3040#64 from rfl, pure_eq_emp ⟨rfl, rfl, hs580_al, hs580_48, hid_80, hrName_le, hch_peers, hval_id, by omega, by omega⟩, emp_sepConj]; sep_frame; exact Entails.rfl)
    fun rRet2 hcs2 => ?_
  rw [show rPoll1.sp = rb0.sp - 3040#64 from rfl]; dsimp only [ExtDepsStoresSpecs.saveIdentityPollSpec]; rw [heval]; dsimp only
  sym_open_inv as ⟨pa1, sa1, hpa1, hsa1⟩
  have h2_sp := hcs2.sp_eq; have h2_19 := hcs2.x19_eq; have h2_20 := hcs2.x20_eq; have h2_22 := hcs2.x22_eq
  have h2_25 := hcs2.x25_eq; have h2_26 := hcs2.x26_eq; have h2_28 := hcs2.x28_eq
  dsimp only [rPoll1, rCall1] at h1_19 h1_20 h1_22 h1_25 h1_26 h1_28 h2_sp h2_19 h2_20 h2_22 h2_25 h2_26 h2_28
  have hr2 : rRet2 = { rRet2 with sp := rb0.sp - 3040#64, x19 := sretPtr, x20 := (rb0.sp - 3040#64) + 0x58#64, x22 := (rb0.sp - 3040#64) + 0x8b8#64, x25 := (rb0.sp - 3040#64) + 0x580#64, x26 := (rb0.sp - 3040#64) + 0x9d0#64, x28 := (rb0.sp - 3040#64) + 0x4a0#64 } := by
    cases rRet2; dsimp only at h2_sp h2_19 h2_20 h2_22 h2_25 h2_26 h2_28 ⊢; rw [h2_sp, h2_19, h1_19, h2_20, h1_20, h2_22, h1_22, h2_25, h1_25, h2_26, h1_26, h2_28, h1_28]
  rw [hr2]; clean_ctx ctx
  have hsimd2 := simdCsEq_trans_cs (simdCsEq_trans_cs hsimd hcs1 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) hcs2 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hnext := encrypt_save_post_poll (m := m) (rb := { rRet2 with sp := rb0.sp - 3040#64, x19 := sretPtr, x20 := (rb0.sp - 3040#64) + 0x58#64, x22 := (rb0.sp - 3040#64) + 0x8b8#64, x25 := (rb0.sp - 3040#64) + 0x580#64, x26 := (rb0.sp - 3040#64) + 0x9d0#64, x28 := (rb0.sp - 3040#64) + 0x4a0#64 })
    (pa1 := pa1) (sa1 := sa1) (paOrig := paOrig) (saOrig := saOrig) (ptPtr := ptPtr) (ptLen := ptLen) (remotePtr := remotePtr) (localPtr := localPtr)
    (sessPtr := sessPtr) (idPtr := idPtr) (futPtr1 := rRet1.x0) (wakerVt := wakerVt) (bSave := peerOpt.elim false (· != remoteIk))
    (chIdPeers' := dirUpsert chIdPeers rName remoteIk.publicKey.serialize) (sd := sd) (otr' := otr') (remoteIk := remoteIk) (cm := cm) (Frame := Frame)
    hpl hctx hm hproto hs hsp0 hf_le hrem hsret_al hsret_248 hrName_le hch_sess hser_bnd (by omega) (by omega) (by omega) (by omega) rfl rfl rfl rfl rfl rfl rfl hsimd2 hwandOk hwandErr
  exact Reaches.mono_pre (by cases peerOpt <;> (dsimp only [Option.elim, EncryptLocals, EncryptPollSlots, StoresDirSep, ptsToU64, ptsToU32, ptsToU8]; sep_cancel)) hnext

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 400000 in
private theorem encrypt_untrusted_from_c94 {rb0 rb : MachineRegs} {rem pa1 sa1 : Nat}
    {sretPtr ptPtr ptLen remotePtr localPtr sessPtr idPtr futPtr0 futVt0 wakerVt : BitVec 64}
    {dqR : Dfrac} {rName : List (BitVec 8)} {rDev : BitVec 8}
    {sdCur : ProtoSessionData} {otr' : OutgoingTripleRatchet (List (BitVec 8))} {remoteIk : IdentityKey} {cm : CiphertextMessageVal}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hproto : CliExtProtocol onExit pl ctx m F K pops abortPre) (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3040 ≤ rb0.sp.toNat) (hrem : 96 + m.mallocStackNeed + m.freeStackNeed ≤ rem)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_248 : sretPtr.toNat + 248 ≤ 2 ^ 64)
    (hrem_ne : remotePtr ≠ 0#64) (hrem_al : remotePtr.toNat % 8 = 0) (hrName_le : rName.length ≤ 8180)
    (hpa1 : mallocPhysCost rName.length ≤ pa1) (hsa1 : mallocSlotsCost rName.length ≤ sa1)
    (hsp : rb.sp = rb0.sp - 3040#64) (hx19 : rb.x19 = sretPtr) (hx25 : rb.x25 = (rb0.sp - 3040#64) + 0x580#64)
    (hx26 : rb.x26 = (rb0.sp - 3040#64) + 0x9d0#64) (hx28 : rb.x28 = (rb0.sp - 3040#64) + 0x4a0#64) (hsimd : SimdCsEq rb0 rb)
    (hwand : ∀ pa' sa', pa1 - mallocPhysCost rName.length ≤ pa' → sa1 - mallocSlotsCost rName.length ≤ sa' →
      PollReadyCiphertextResultOwn m.Block sretPtr none ∗ CliAddressRef m.Block remotePtr dqR rName rDev ∗ m.Heap pa' sa' ∗ Frame ⊢ Out) :
    let spF := rb0.sp - 3040#64
    Reaches onExit (pl.atomAddr encryptAtom.id + 0xc94#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 248 ∗ ptsToUninit spF 0x50 ∗ ptsToU64 (spF + 0x50#64) .full (spF + 0x128#64) ∗
        EncryptLocals pl spF ptPtr ptLen remotePtr localPtr sessPtr idPtr ∗ RustVecVecU8Own m.Block (spF + 0x110#64) .full [] ∗
        SessionStructureOwn m.Block (spF + 0x128#64) .full sdCur ∗ ptsToU64 (spF + 0x280#64) .full (spF + 0x128#64) ∗
        OutgoingTripleRatchetOwn m.Block (spF + 0x288#64) .full otr' ∗ IdentityKeyAt (spF + 0x350#64) .full remoteIk ∗ CiphertextMessageOwn m.Block (spF + 0x370#64) .full cm ∗
        EncryptPollSlots spF 1#8 futPtr0 futVt0 wakerVt ∗ ptsToUninit (spF + 0x4a0#64) 216 ∗ ptsToUninit (spF + 0x578#64) 8 ∗
        ptsToUninit (spF + 0x580#64) 0x600 ∗ SavedRegs96 (spF + 0xb80#64) rb0 ∗ CliAddressRef m.Block remotePtr dqR rName rDev ∗ m.Heap pa1 sa1 ∗ Frame)
      (EncryptExitPost rb0 rem Out) := by
  have hcode := ctx_encrypt_code hctx; have hven_cl := hpl.no_veneers encryptAtom.id 0xd34; have _ := hcode; have _ := hven_cl; intro spF; unfold EncryptExitPost
  have hs580_ne : ((rb0.sp - 3040#64) + 0x580#64) ≠ 0#64 := by bv_omega
  have hs580_al : ((rb0.sp - 3040#64) + 0x580#64).toNat % 8 = 0 := by bv_omega
  have hs580_24 : ((rb0.sp - 3040#64) + 0x580#64).toNat + 24 ≤ 2 ^ 64 := by bv_omega
  have hrName_max : rName.length ≤ MAX_MALLOC_REQ := by dsimp only [MAX_MALLOC_REQ]; omega
  refine reaches_pers_extract hproto.maxLogOff ?_; dsimp only [MaxLogOffCtx]
  refine reaches_ptsTo_lt_pow64 (ptr := pl.symAddr maxLogLevelFilterSym) (bs := leBytes64 0#64) (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) fun hlog_va => ?_
  split_seg (spF + 0x580#64) [24, 1, 7, 0x430, 16, 8, 192, 0xd8]
  dsimp only [CliAddressRef]; sym_open_inv as ⟨hrem_32⟩
  have hr : rb = { rb with sp := spF, x19 := sretPtr, x25 := spF + 0x580#64, x26 := spF + 0x9d0#64, x28 := spF + 0x4a0#64 } := by
    cases rb; simp_all only [spF]
  rw [hr]; dsimp only [EncryptLocals, spF, maxLogLevelFilterSym] at hlog_va ⊢; sym_steps to 0xd34; clean_ctx ctx
  sym_call (string_clone_vec_ok m remotePtr ((rb0.sp - 3040#64) + 0x580#64) dqR rName pa1 sa1 hs.runtime hs.runtimeCtx hm)
  have hcsCl := ‹CalleeSavedPreserved _ _›; sym_open_inv as ⟨pa2, sa2, hpa2, hsa2⟩
  have hsret16_24 : (sretPtr + 16#64).toNat + (8 + 16) ≤ 2 ^ 64 := by bv_omega
  refine reaches_apply_sub (relocAt_of_relocHead (relocHead_vecU8 m.Block rName) (by decide) ((rb0.sp - 3040#64) + 0x580#64) (sretPtr + 16#64) hsret16_24) (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨bsVec24, hlVec24⟩
  have hvec_sp : ptsTo ((rb0.sp - 3040#64) + 0x580#64) .full bsVec24 = (ptsToU64 ((rb0.sp - 3040#64) + 0x580#64) .full (word64OfBytesLE bsVec24 0) ∗
      ptsToU64 ((rb0.sp - 3040#64) + 0x588#64) .full (word64OfBytesLE (bsVec24.drop 8) 0) ∗ ptsTo ((rb0.sp - 3040#64) + 0x590#64) .full (bsVec24.drop 16)) := by
    rw [split_ptsTo_word64 ((rb0.sp - 3040#64) + 0x580#64) (n := 16) hlVec24, split_ptsTo_word64 (((rb0.sp - 3040#64) + 0x580#64) + 8#64) (n := 8) (by simp [hlVec24])]
    simp only [List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_apply_sub (Entails.of_eq hvec_sp) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_materialize_uninit ((rb0.sp - 3040#64) + 0x599#64) 7 (by sep_frame; exact Entails.rfl) fun pad7 hpad7 => ?_
  refine reaches_materialize_uninit ((rb0.sp - 3040#64) + 0x9e0#64) 8 (by sep_frame; exact Entails.rfl) fun pad8 hpad8 => ?_
  refine reaches_apply_sub (Entails.of_eq (ptsTo_eq_u64 _ hpad8)) (by sep_frame; exact Entails.rfl) ?_; sym_steps to 0xd48
  have htr_dev : (BitVec.zeroExtend 64 rDev).truncate 8 = rDev := by bv_omega
  have h16_pack : (ptsTo ((rb0.sp - 3040#64) + 0x590#64) .full (bsVec24.drop 16) ∗
      ptsToU8 ((rb0.sp - 3040#64) + 0x598#64) .full ((BitVec.zeroExtend 64 rDev).truncate 8) ∗
      ptsTo ((rb0.sp - 3040#64) + 0x599#64) .full pad7) =
      ptsToU128 ((rb0.sp - 3040#64) + 0x590#64) .full (word128OfBytesLE (bsVec24.drop 16 ++ (rDev :: pad7)) 0) := by
    dsimp only [ptsToU8]; rw [htr_dev]
    have h1 := (ptsTo_append (addr := (rb0.sp - 3040#64) + 0x598#64) (dq := .full) (bs1 := [rDev]) (bs2 := pad7) (by simp [hpad7])).symm
    rw [show BitVec.ofNat 64 ([rDev] : List (BitVec 8)).length = 1#64 from rfl, add_off _ 0x598#64 1#64 0x599#64] at h1
    have h2 := (ptsTo_append (addr := (rb0.sp - 3040#64) + 0x590#64) (dq := .full) (bs1 := bsVec24.drop 16) (bs2 := rDev :: pad7) (by simp [hlVec24, hpad7])).symm
    rw [show BitVec.ofNat 64 (bsVec24.drop 16).length = 8#64 by simp [hlVec24], add_off _ 0x590#64 8#64 0x598#64] at h2
    rw [h1, List.singleton_append, h2, ptsTo_eq_u128 _ (by simp [hlVec24, hpad7])]
  refine reaches_apply_sub (Entails.of_eq h16_pack) (by sep_frame; exact Entails.rfl) ?_; sym_steps to 0xd5c
  f_u64 ((rb0.sp - 3040#64) + 0x580#64); f_u64 ((rb0.sp - 3040#64) + 0x588#64); f_u128 ((rb0.sp - 3040#64) + 0x590#64)
  merge_seg ((rb0.sp - 3040#64) + 0x578#64) [8, 8, 8, 16, 0x430]
  have hrem_repack : (RustVecU8Own m.Block remotePtr dqR rName ∗ ptsToU8 (remotePtr + 24#64) dqR rDev) ⊢ CliAddressRef m.Block remotePtr dqR rName rDev := by
    dsimp only [CliAddressRef]; rw [pure_eq_emp hrem_32, emp_sepConj]; exact Entails.rfl
  refine reaches_apply_sub hrem_repack (by dsimp only [ptsToU8]; sep_frame; exact Entails.rfl) ?_
  sym_bind_regs rD5c
  let bs40 := bsVec24 ++ ([rDev] ++ pad7 ++ pad8)
  have hl40 : bs40.length = 40 := by simp [bs40, hlVec24, hpad7, hpad8]
  have hb40_0 : word64OfBytesLE bs40 0 = word64OfBytesLE bsVec24 0 := word64OfBytesLE_append_prefix (by omega)
  have hb40_8 : word64OfBytesLE (bs40.drop 8) 0 = word64OfBytesLE (bsVec24.drop 8) 0 := by
    rw [show bs40.drop 8 = bsVec24.drop 8 ++ ([rDev] ++ pad7 ++ pad8) by simp [bs40, List.drop_append, hlVec24]]
    exact word64OfBytesLE_append_prefix (by simp [hlVec24])
  have hb40_16 : word128OfBytesLE (bs40.drop 16) 0 = word128OfBytesLE (bsVec24.drop 16 ++ (rDev :: pad7)) 0 := by
    have hd16 : bs40.drop 16 = (bsVec24.drop 16 ++ (rDev :: pad7)) ++ pad8 := by simp [bs40, List.drop_append, hlVec24, List.append_assoc]
    have hle : leBytes128 (word128OfBytesLE (bs40.drop 16) 0) = leBytes128 (word128OfBytesLE (bsVec24.drop 16 ++ (rDev :: pad7)) 0) := by
      rw [hd16, AtomSep.Pure.leBytes128_word128OfBytesLE (by simp [hlVec24, hpad7, hpad8]), AtomSep.Pure.leBytes128_word128OfBytesLE (by simp [hlVec24, hpad7])]
      simp only [List.drop_zero, List.take_append_of_le_length (by simp [hlVec24, hpad7] : 16 ≤ (bsVec24.drop 16 ++ (rDev :: pad7)).length)]
    simpa only [AtomSep.Pure.word128OfBytesLE_leBytes128] using congrArg (fun bs => word128OfBytesLE bs 0) hle
  have hb40_32 : word64OfBytesLE (bs40.drop 32) 0 = word64OfBytesLE pad8 0 := by
    rw [show bs40 = (bsVec24 ++ (rDev :: pad7)) ++ pad8 by simp [bs40, List.append_assoc],
      List.drop_append_of_le_length (by simp [hlVec24, hpad7]), List.drop_eq_nil_of_le (by simp [hlVec24, hpad7]), List.nil_append]
  have hsimdC := simdCsEq_trans_cs hsimd hcsCl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hspe : (ptsToU64 (sretPtr + 8#64) .full rD5c.x27 ∗ ptsTo (sretPtr + 16#64) .full bs40) ∗
      (ptsTo (sretPtr + 16#64) .full bsVec24 -∗ RustVecU8Own m.Block (sretPtr + 16#64) .full rName) ⊢
      SignalProtocolErrorAnyOwn m.Block (sretPtr + 8#64) .full := by
    have hx27_eq : rD5c.x27 = speTagBaseWord + BitVec.ofNat 64 12 := by dsimp only [rD5c, speTagBaseWord]; decide
    have happ := ptsTo_append (addr := sretPtr + 16#64) (dq := .full) (bs1 := bsVec24) (bs2 := [rDev] ++ pad7 ++ pad8) (by simp [hlVec24, hpad7, hpad8])
    rw [show BitVec.ofNat 64 bsVec24.length = 24#64 by simp [hlVec24], show (sretPtr + 16#64) + 24#64 = (sretPtr + 8#64) + 32#64 by bv_omega] at happ
    have h16 : sretPtr + 16#64 = (sretPtr + 8#64) + 8#64 := by bv_omega
    dsimp only [bs40]; rw [hx27_eq, happ]
    refine Entails.trans ?_ (spe_withString_own m.Block (sretPtr + 8#64) 12 rName ([rDev] ++ pad7 ++ pad8) (by bv_omega) (by decide) (by simp [hpad7, hpad8]))
    rw [← h16]
    have hp : ((ptsToU64 (sretPtr + 8#64) .full (speTagBaseWord + BitVec.ofNat 64 12) ∗ (ptsTo (sretPtr + 16#64) .full bsVec24 ∗ ptsTo ((sretPtr + 8#64) + 32#64) .full ([rDev] ++ pad7 ++ pad8))) ∗
        (ptsTo (sretPtr + 16#64) .full bsVec24 -∗ RustVecU8Own m.Block (sretPtr + 16#64) .full rName)) =
        (ptsToU64 (sretPtr + 8#64) .full (speTagBaseWord + BitVec.ofNat 64 12) ∗ ((ptsTo (sretPtr + 16#64) .full bsVec24 -∗ RustVecU8Own m.Block (sretPtr + 16#64) .full rName) ∗ ptsTo (sretPtr + 16#64) .full bsVec24) ∗
        ptsTo ((sretPtr + 8#64) + 32#64) .full ([rDev] ++ pad7 ++ pad8)) := by sep_perm
    rw [hp]; exact sepConj_mono_right _ (sepConj_mono_left _ (sepImp_mp _ _))
  clean_ctx ctx
  exact Reaches.mono_pre (by rw [← hb40_16, ← hb40_32]; dsimp only [EncryptLocals, OptOtrSlotOwn, EncryptPollSlots, ptsToU128, ptsToU64, ptsToU32, ptsToU8]; sep_cancel)
    (encrypt_drop_cm_cleanup_err (m := m) (rb := rD5c) (pa := pa2) (sa := sa2) (ptPtr := ptPtr) (ptLen := ptLen) (remotePtr := remotePtr) (localPtr := localPtr)
      (sessPtr := sessPtr) (idPtr := idPtr) (futPtr := futPtr0) (futVt := futVt0) (wakerVt := wakerVt) (w280 := (rb0.sp - 3040#64) + 0x128#64)
      (sdCur := sdCur) (otrOpt := some otr') (remoteIk := remoteIk) (cm := cm) (bs40 := bs40)
      (SpeHeap := ptsTo (sretPtr + 16#64) .full bsVec24 -∗ RustVecU8Own m.Block (sretPtr + 16#64) .full rName) (Frame := CliAddressRef m.Block remotePtr dqR rName rDev ∗ Frame)
      hpl hctx hs.runtimeCtx hm hsp0 hf_le (by omega) hsret_al hsret_248 hl40 rfl rfl rfl rfl hb40_0.symm hb40_8.symm
      (by dsimp only [SimdCsEq, rD5c]; exact hsimdC) hspe (Entails.trans (by sep_perm) (hwand pa2 sa2 hpa2 hsa2)))

set_option maxHeartbeats 400000 in
private theorem encrypt_trust_err_branch {rb0 rb : MachineRegs} {rem paT saT paOrig saOrig : Nat}
    {sretPtr ptPtr ptLen remotePtr localPtr sessPtr idPtr futPtrT wakerVt : BitVec 64} {dqR dqFs : Dfrac}
    {entries : FsPath → Option FsEntry} {rName : List (BitVec 8)} {rDev : BitVec 8} {chIdOwn chIdPeers chSess : DirChanges}
    {sd : ProtoSessionData} {otr' : OutgoingTripleRatchet (List (BitVec 8))} {remoteIk : IdentityKey} {cm : CiphertextMessageVal}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3040 ≤ rb0.sp.toNat) (hrem : 96 + m.freeStackNeed ≤ rem) (hsret_al : sretPtr.toNat % 8 = 0) (hsret_248 : sretPtr.toNat + 248 ≤ 2 ^ 64)
    (hpa_orig : paOrig ≤ paT) (hsa_orig : saOrig ≤ saT) (hsp : rb.sp = rb0.sp - 3040#64) (hx19 : rb.x19 = sretPtr)
    (hx25 : rb.x25 = (rb0.sp - 3040#64) + 0x580#64) (hx26 : rb.x26 = (rb0.sp - 3040#64) + 0x9d0#64) (hx28 : rb.x28 = (rb0.sp - 3040#64) + 0x4a0#64) (hsimdT0 : SimdCsEq rb0 rb)
    (hwand : TrustFinishPost m paOrig saOrig sretPtr remotePtr sessPtr idPtr dqR dqFs entries rName rDev Frame Out .err) :
    let spF := rb0.sp - 3040#64
    Reaches onExit (pl.atomAddr encryptAtom.id + 0xabc#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 248 ∗ ptsToUninit spF 0x38 ∗ ptsToU64 (spF + 0x38#64) .full (spF + 0x288#64) ∗
        ptsToU64 (spF + 0x40#64) .full (spF + 0x350#64) ∗ ptsToU64 (spF + 0x48#64) .full (spF + 0xc0#64) ∗ ptsToU64 (spF + 0x50#64) .full (spF + 0x128#64) ∗
        EncryptLocals pl spF ptPtr ptLen remotePtr localPtr sessPtr idPtr ∗ RustVecVecU8Own m.Block (spF + 0x110#64) .full [] ∗
        SessionStructureOwn m.Block (spF + 0x128#64) .full (pops.otrSessionAfter sd) ∗ ptsToU64 (spF + 0x280#64) .full (spF + 0x128#64) ∗
        OutgoingTripleRatchetOwn m.Block (spF + 0x288#64) .full otr' ∗ IdentityKeyAt (spF + 0x350#64) .full remoteIk ∗
        CiphertextMessageOwn m.Block (spF + 0x370#64) .full cm ∗ EncryptPollSlots spF 1#8 futPtrT (pl.atomAddr isTrustedIdentityFutVtAtom.id) wakerVt ∗
        ptsToUninit (spF + 0x4a0#64) 216 ∗ ptsToUninit (spF + 0x578#64) 8 ∗ SignalProtocolErrorAnyOwn m.Block (spF + 0x580#64) .full ∗
        ptsToUninit (spF + 0x5b0#64) 0x3c0 ∗ ptsToUninit (spF + 0x970#64) 24 ∗ ptsToUninit (spF + 0x988#64) 0x1f8 ∗ SavedRegs96 (spF + 0xb80#64) rb0 ∗
        ExtDepsStoresLayout.BoxedFuture32TrustOwn m.Block futPtrT idPtr remotePtr (spF + 0x350#64) 0#8 1#8 ∗ CliAddressRef m.Block remotePtr dqR rName rDev ∗
        StoresDirSep m idPtr sessPtr chIdOwn chIdPeers chSess ∗ fsEntries dqFs entries ∗ m.Heap paT saT ∗ Frame)
      (EncryptExitPost rb0 rem Out) := by
  have hcode := ctx_encrypt_code hctx; have hven_d0 := hpl.no_veneers encryptAtom.id 0xbdc; have _ := hcode; have _ := hven_d0
  intro spF; unfold EncryptExitPost; have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have hsret48 : (sretPtr + 8#64).toNat + 48 ≤ 2 ^ 64 := by bv_omega
  refine reaches_pers_extract hs.vt_is_trusted_id ?_; dsimp only [DynFutureVtableLoaded]; sym_open_inv
  refine reaches_apply_sub (relocHead_speAny m.Block ((rb0.sp - 3040#64) + 0x580#64) (sretPtr + 8#64) hsret48) (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨wSpe, bs40, hwSpe, hl40⟩
  refine reaches_apply_sub (split_ptsTo_40_off8 ((rb0.sp - 3040#64) + 0x580#64) hl40) (by sep_frame; exact Entails.rfl) ?_
  have hr : rb = { rb with sp := spF, x19 := sretPtr, x25 := spF + 0x580#64, x26 := spF + 0x9d0#64, x28 := spF + 0x4a0#64 } := by
    cases rb; simp_all only [spF]
  rw [hr]; dsimp only [EncryptLocals, EncryptPollSlots, spF]; sym_steps to 0xac4; sym_branch hpend0
  · sym_steps to 0xbc0; sym_bind_regs rPreD0
    refine reaches_opt_drop_at 0xbc0#64 0xbcc#64 (Or.inl ⟨rfl, rfl⟩) (rb := rPreD0) (rem := rem) hctx hs.fut_drop_noop_ok (by dsimp only [rPreD0]; exact hspF_al) rfl
      (by rw [show rPreD0.sp = rb0.sp - 3040#64 from rfl]; sep_frame; exact Entails.rfl) fun rAfterD0 hcsD0 => ?_
    rw [show rPreD0.sp = rb0.sp - 3040#64 from rfl]
    refine reaches_forget_boxed32Trust futPtrT idPtr remotePtr ((rb0.sp - 3040#64) + 0x350#64) 0#8 1#8 (by sep_frame; exact Entails.rfl) fun _ => ?_
    have hd0_sp := hcsD0.sp_eq; have hd0_19 := hcsD0.x19_eq; have hd0_21 := hcsD0.x21_eq; have hd0_22 := hcsD0.x22_eq
    have hd0_23 := hcsD0.x23_eq; have hd0_24 := hcsD0.x24_eq; have hd0_26 := hcsD0.x26_eq; have hd0_27 := hcsD0.x27_eq; have hd0_28 := hcsD0.x28_eq
    have hrD0 : rAfterD0 = { rAfterD0 with sp := rb0.sp - 3040#64, x19 := sretPtr, x21 := word64OfBytesLE bs40 0, x22 := pl.atomAddr isTrustedIdentityFutVtAtom.id, x23 := word64OfBytesLE (bs40.drop 8) 0, x24 := futPtrT, x26 := (rb0.sp - 3040#64) + 0x9d0#64, x27 := wSpe, x28 := (rb0.sp - 3040#64) + 0x4a0#64 } := by
      cases rAfterD0; dsimp only [rPreD0] at hd0_sp hd0_19 hd0_21 hd0_22 hd0_23 hd0_24 hd0_26 hd0_27 hd0_28 ⊢; rw [hd0_sp, hd0_19, hd0_21, hd0_22, hd0_23, hd0_24, hd0_26, hd0_27, hd0_28]
    rw [hrD0]; sym_steps to 0xbdc; clean_ctx ctx
    sym_call (dealloc_no_refund_in_hrm_ctx m futPtrT 32 paT saT hpl hs.runtimeCtx hm); have hcsF0 := ‹CalleeSavedPreserved _ _›
    split_seg ((rb0.sp - 3040#64) + 0x988#64) [0x48, 16, 8, 192, 0xd8]
    sym_steps to 0xbe4; sym_branch herr0
    · sym_steps to 0xd5c
      refine reaches_forget_poll48 ((rb0.sp - 3040#64) + 0x580#64) hl40 (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      f_pair24 ((rb0.sp - 3040#64) + 0x970#64); f_u64 ((rb0.sp - 3040#64) + 0x38#64); f_u64 ((rb0.sp - 3040#64) + 0x40#64); f_u64 ((rb0.sp - 3040#64) + 0x48#64)
      merge_seg (rb0.sp - 3040#64) [0x38, 8, 8, 8]; merge_seg ((rb0.sp - 3040#64) + 0x578#64) [8, 48, 0x3c0, 24, 0x48]
      sym_bind_regs rErr0
      have hsimdE := simdCsEq_trans_cs (simdCsEq_trans_cs hsimdT0 hcsD0 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) hcsF0 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      exact Reaches.mono_pre (by dsimp only [EncryptLocals, EncryptPollSlots, OptOtrSlotOwn, ptsToU128, ptsToU64, ptsToU32, ptsToU8]; sep_cancel)
        (encrypt_drop_cm_cleanup_err (m := m) (rb := rErr0) (pa := paT) (sa := saT) (ptPtr := ptPtr) (ptLen := ptLen) (remotePtr := remotePtr) (localPtr := localPtr)
          (sessPtr := sessPtr) (idPtr := idPtr) (futPtr := futPtrT) (futVt := pl.atomAddr isTrustedIdentityFutVtAtom.id) (wakerVt := wakerVt)
          (w280 := (rb0.sp - 3040#64) + 0x128#64) (sdCur := pops.otrSessionAfter sd) (otrOpt := some otr') (remoteIk := remoteIk) (cm := cm) (bs40 := bs40)
          (SpeHeap := (ptsToU64 (sretPtr + 8#64) .full wSpe ∗ ptsTo (sretPtr + 16#64) .full bs40) -∗ SignalProtocolErrorAnyOwn m.Block (sretPtr + 8#64) .full)
          (Frame := CliAddressRef m.Block remotePtr dqR rName rDev ∗ StoresDirSep m idPtr sessPtr chIdOwn chIdPeers chSess ∗ fsEntries dqFs entries ∗ Frame)
          hpl hctx hs.runtimeCtx hm hsp0 hf_le hrem hsret_al hsret_248 hl40 rfl rfl rfl rfl rfl rfl (by dsimp only [SimdCsEq, rErr0]; exact hsimdE) (by rw [show rErr0.x27 = wSpe from rfl]; exact sepImp_mp_swap _ _)
          (Entails.trans (by sep_perm) (hwand paT saT chIdOwn chIdPeers chSess hpa_orig hsa_orig)))
    · exact False.elim (neg2_add2_ne_zero_iff hwSpe.1 (bne_eq_false_iff_eq.mp herr0))
  · exact False.elim (neg3_add3_ne_zero_iff hwSpe.2 (bne_eq_false_iff_eq.mp hpend0))

private theorem word64_cons_bit0 (b : BitVec 8) (rest : List (BitVec 8)) : (word64OfBytesLE (b :: rest) 0).getLsbD 0 = b.getLsbD 0 := by
  unfold Arm64.word64OfBytesLE Arm64.word32OfBytesLE; simp only [BitVec.getLsbD_append, show (0 : Nat) < 32 by decide, show (0 : Nat) < 8 by decide, ↓reduceIte]; rfl

set_option maxHeartbeats 400000 in
private theorem encrypt_trust_post_dealloc {rb0 rb : MachineRegs} {rem paT saT paOrig saOrig : Nat}
    {sretPtr ptPtr ptLen remotePtr localPtr sessPtr idPtr futPtrT wakerVt : BitVec 64} {dqR dqFs : Dfrac}
    {entries : FsPath → Option FsEntry} {rName tail39 : List (BitVec 8)} {rDev : BitVec 8} {chIdOwn chIdPeers chSess : DirChanges}
    {peerOpt : Option IdentityKey} {trusted : Bool} {sd : ProtoSessionData} {otr' : OutgoingTripleRatchet (List (BitVec 8))} {remoteIk : IdentityKey} {cm : CiphertextMessageVal}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (hproto : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3040 ≤ rb0.sp.toNat)
    (hrem : 256 + m.mallocStackNeed + m.freeStackNeed + sops.pollStack ≤ rem) (hsret_al : sretPtr.toNat % 8 = 0) (hsret_248 : sretPtr.toNat + 248 ≤ 2 ^ 64)
    (hrem_ne : remotePtr ≠ 0#64) (hrem_al : remotePtr.toNat % 8 = 0) (hid_80 : idPtr.toNat + 80 ≤ 2 ^ 64) (hrName_le : rName.length ≤ 8180)
    (hval_id : DirValidRead entries identitiesDirBytes chIdPeers rName) (hch_peers : chIdPeers.length ≤ 64)
    (hch_sess : chSess.length ≤ 64) (hser_bnd : sops.sessSerBounded [] (some (applyOtrProto otr' sd))) (heval : evalPeerIdentity entries chIdPeers rName = some peerOpt)
    (hpaT : 4340000 + sops.sessPollPhys + sops.pollPhys ≤ paT) (hsaT : 256 + sops.sessPollSlots + sops.pollSlots ≤ saT) (hpa_orig : paOrig ≤ paT - (4340000 + sops.sessPollPhys + sops.pollPhys))
    (hsa_orig : saOrig ≤ saT - (256 + sops.sessPollSlots + sops.pollSlots)) (hsp : rb.sp = rb0.sp - 3040#64) (hx19 : rb.x19 = sretPtr) (hx20 : rb.x20 = (rb0.sp - 3040#64) + 0x58#64)
    (hx21 : rb.x21 = word64OfBytesLE ((if trusted then (1#8 : BitVec 8) else 0#8) :: tail39) 0) (hx25 : rb.x25 = (rb0.sp - 3040#64) + 0x580#64)
    (hx26 : rb.x26 = (rb0.sp - 3040#64) + 0x9d0#64) (hx27 : rb.x27 = 0xfffffffffffffffe#64) (hx28 : rb.x28 = (rb0.sp - 3040#64) + 0x4a0#64) (hsimdB : SimdCsEq rb0 rb)
    (hwand : TrustFinishPost m paOrig saOrig sretPtr remotePtr sessPtr idPtr dqR dqFs entries rName rDev Frame Out
      (if !trusted then .err else match sops.sessEnc [] (some (applyOtrProto otr' sd)) with
        | none => .err | some serBs => .ok (cm, chIdOwn, dirUpsert chIdPeers rName remoteIk.publicKey.serialize, dirUpsert chSess (addressTextBytes rName rDev) serBs))) :
    Reaches onExit (pl.atomAddr encryptAtom.id + 0xbe0#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 3040#64) rem ∗
        EncryptFinishCore m rb0 sretPtr ptPtr ptLen remotePtr localPtr sessPtr idPtr futPtrT (pl.atomAddr isTrustedIdentityFutVtAtom.id) wakerVt (pops.otrSessionAfter sd) otr' remoteIk cm ∗
        CliAddressRef m.Block remotePtr dqR rName rDev ∗ StoresDirSep m idPtr sessPtr chIdOwn chIdPeers chSess ∗ fsEntries dqFs entries ∗ m.Heap paT saT ∗ Frame)
      (EncryptExitPost rb0 rem Out) := by
  have hcode := ctx_encrypt_code hctx; have hpcN := mallocPhysCost_le_linear rName.length; have hscN := mallocSlotsCost_le_const rName.length; have _ := hcode
  dsimp only [EncryptFinishCore, EncryptExitPost, TrustFinishPost] at hwand ⊢
  cases trusted
  · simp only [Bool.false_eq_true, Bool.not_false, ↓reduceIte] at hx21 hwand
    have hr : rb = { rb with sp := rb0.sp - 3040#64, x19 := sretPtr, x20 := (rb0.sp - 3040#64) + 0x58#64, x21 := word64OfBytesLE (0#8 :: tail39) 0, x25 := (rb0.sp - 3040#64) + 0x580#64, x26 := (rb0.sp - 3040#64) + 0x9d0#64, x27 := 0xfffffffffffffffe#64, x28 := (rb0.sp - 3040#64) + 0x4a0#64 } := by
      cases rb; simp_all only
    rw [hr]; sym_steps to 0xbec; sym_branch htbz
    · f_u64 ((rb0.sp - 3040#64) + 0x38#64); f_u64 ((rb0.sp - 3040#64) + 0x40#64); f_u64 ((rb0.sp - 3040#64) + 0x48#64)
      merge_seg (rb0.sp - 3040#64) [0x38, 8, 8, 8]; sym_bind_regs rC94
      exact Reaches.mono_pre (by dsimp only [EncryptLocals, EncryptPollSlots, StoresDirSep, ptsToU64, ptsToU32, ptsToU8]; sep_cancel)
        (encrypt_untrusted_from_c94 (m := m) (rb := rC94) (pa1 := paT) (sa1 := saT) (ptPtr := ptPtr) (ptLen := ptLen) (remotePtr := remotePtr) (localPtr := localPtr)
          (sessPtr := sessPtr) (idPtr := idPtr) (futPtr0 := futPtrT) (futVt0 := pl.atomAddr isTrustedIdentityFutVtAtom.id) (wakerVt := wakerVt)
          (sdCur := pops.otrSessionAfter sd) (otr' := otr') (remoteIk := remoteIk) (cm := cm)
          (Frame := StoresDirSep m idPtr sessPtr chIdOwn chIdPeers chSess ∗ fsEntries dqFs entries ∗ Frame)
          hpl hctx hm hproto hs hsp0 hf_le (by omega) hsret_al hsret_248 hrem_ne hrem_al hrName_le (by omega) (by omega) rfl rfl rfl rfl rfl (by dsimp only [SimdCsEq, rC94]; exact hsimdB)
          fun pa' sa' hpa' hsa' => Entails.trans (by sep_perm) (hwand pa' sa' chIdOwn chIdPeers chSess (by omega) (by omega)))
    · exfalso; rw [word64_cons_bit0] at htbz; simp at htbz
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hx21 hwand
    have hr : rb = { rb with sp := rb0.sp - 3040#64, x19 := sretPtr, x20 := (rb0.sp - 3040#64) + 0x58#64, x21 := word64OfBytesLE (1#8 :: tail39) 0, x25 := (rb0.sp - 3040#64) + 0x580#64, x26 := (rb0.sp - 3040#64) + 0x9d0#64, x27 := 0xfffffffffffffffe#64, x28 := (rb0.sp - 3040#64) + 0x4a0#64 } := by
      cases rb; simp_all only
    rw [hr]; sym_steps to 0xbec; sym_branch htbz
    · exfalso; rw [word64_cons_bit0] at htbz; simp at htbz
    · sym_bind_regs rBf0; exact Reaches.mono_pre (by dsimp only [EncryptFinishCore, EncryptLocals, EncryptPollSlots, ptsToU64, ptsToU32, ptsToU8]; sep_cancel)
        (encrypt_save_and_store_tail (m := m) (rb := rBf0) (pa0 := paT) (sa0 := saT) (paOrig := paOrig) (saOrig := saOrig) (ptPtr := ptPtr) (ptLen := ptLen)
          (remotePtr := remotePtr) (localPtr := localPtr) (sessPtr := sessPtr) (idPtr := idPtr) (futPtr0 := futPtrT) (futVt0 := pl.atomAddr isTrustedIdentityFutVtAtom.id)
          (wakerVt := wakerVt) (peerOpt := peerOpt) (sd := sd) (otr' := otr') (remoteIk := remoteIk) (cm := cm) (Frame := Frame)
          hpl hctx hm hproto hs hsp0 hf_le hrem hsret_al hsret_248 hid_80 hrName_le hval_id hch_peers hch_sess hser_bnd heval hpaT hsaT hpa_orig hsa_orig
          rfl rfl rfl rfl rfl rfl rfl (by dsimp only [SimdCsEq, rBf0]; exact hsimdB)
          (fun pa' sa' serBs hsess hpa' hsa' => by rw [hsess] at hwand; exact hwand pa' sa' hpa' hsa')
          (fun pa' sa' c3 hsess hpa' hsa' => by rw [hsess] at hwand; exact hwand pa' sa' chIdOwn (dirUpsert chIdPeers rName remoteIk.publicKey.serialize) c3 hpa' hsa'))

set_option maxHeartbeats 400000 in
private theorem encrypt_trust_some_branch {rb0 rb : MachineRegs} {rem paT saT paOrig saOrig : Nat}
    {sretPtr ptPtr ptLen remotePtr localPtr sessPtr idPtr futPtrT wakerVt : BitVec 64} {dqR dqFs : Dfrac}
    {entries : FsPath → Option FsEntry} {rName : List (BitVec 8)} {rDev : BitVec 8} {chIdOwn chIdPeers chSess : DirChanges}
    {peerOpt : Option IdentityKey} {trusted : Bool} {sd : ProtoSessionData} {otr' : OutgoingTripleRatchet (List (BitVec 8))} {remoteIk : IdentityKey} {cm : CiphertextMessageVal}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (hproto : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3040 ≤ rb0.sp.toNat)
    (hrem : 256 + m.mallocStackNeed + m.freeStackNeed + sops.pollStack ≤ rem) (hsret_al : sretPtr.toNat % 8 = 0) (hsret_248 : sretPtr.toNat + 248 ≤ 2 ^ 64)
    (hrem_ne : remotePtr ≠ 0#64) (hrem_al : remotePtr.toNat % 8 = 0) (hid_80 : idPtr.toNat + 80 ≤ 2 ^ 64) (hrName_le : rName.length ≤ 8180)
    (hval_id : DirValidRead entries identitiesDirBytes chIdPeers rName) (hch_peers : chIdPeers.length ≤ 64)
    (hch_sess : chSess.length ≤ 64) (hser_bnd : sops.sessSerBounded [] (some (applyOtrProto otr' sd))) (heval : evalPeerIdentity entries chIdPeers rName = some peerOpt)
    (hpaT : 4340000 + sops.sessPollPhys + sops.pollPhys ≤ paT) (hsaT : 256 + sops.sessPollSlots + sops.pollSlots ≤ saT) (hpa_orig : paOrig ≤ paT - (4340000 + sops.sessPollPhys + sops.pollPhys))
    (hsa_orig : saOrig ≤ saT - (256 + sops.sessPollSlots + sops.pollSlots)) (hsp : rb.sp = rb0.sp - 3040#64) (hx19 : rb.x19 = sretPtr) (hx20 : rb.x20 = (rb0.sp - 3040#64) + 0x58#64)
    (hx25 : rb.x25 = (rb0.sp - 3040#64) + 0x580#64) (hx26 : rb.x26 = (rb0.sp - 3040#64) + 0x9d0#64) (hx28 : rb.x28 = (rb0.sp - 3040#64) + 0x4a0#64) (hsimdT0 : SimdCsEq rb0 rb)
    (hwand : TrustFinishPost m paOrig saOrig sretPtr remotePtr sessPtr idPtr dqR dqFs entries rName rDev Frame Out
      (if !trusted then .err else match sops.sessEnc [] (some (applyOtrProto otr' sd)) with
        | none => .err | some serBs => .ok (cm, chIdOwn, dirUpsert chIdPeers rName remoteIk.publicKey.serialize, dirUpsert chSess (addressTextBytes rName rDev) serBs))) :
    let spF := rb0.sp - 3040#64
    Reaches onExit (pl.atomAddr encryptAtom.id + 0xabc#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 248 ∗ ptsToUninit spF 0x38 ∗ ptsToU64 (spF + 0x38#64) .full (spF + 0x288#64) ∗
        ptsToU64 (spF + 0x40#64) .full (spF + 0x350#64) ∗ ptsToU64 (spF + 0x48#64) .full (spF + 0xc0#64) ∗ ptsToU64 (spF + 0x50#64) .full (spF + 0x128#64) ∗
        EncryptLocals pl spF ptPtr ptLen remotePtr localPtr sessPtr idPtr ∗ RustVecVecU8Own m.Block (spF + 0x110#64) .full [] ∗
        SessionStructureOwn m.Block (spF + 0x128#64) .full (pops.otrSessionAfter sd) ∗ ptsToU64 (spF + 0x280#64) .full (spF + 0x128#64) ∗
        OutgoingTripleRatchetOwn m.Block (spF + 0x288#64) .full otr' ∗ IdentityKeyAt (spF + 0x350#64) .full remoteIk ∗
        CiphertextMessageOwn m.Block (spF + 0x370#64) .full cm ∗ EncryptPollSlots spF 1#8 futPtrT (pl.atomAddr isTrustedIdentityFutVtAtom.id) wakerVt ∗
        ptsToUninit (spF + 0x4a0#64) 216 ∗ ptsToUninit (spF + 0x578#64) 8 ∗ ExtDepsStoresLayout.PollReadyBoolResultOwn m.Block (spF + 0x580#64) (some trusted) ∗
        ptsToUninit (spF + 0x5b0#64) 0x3c0 ∗ ptsToUninit (spF + 0x970#64) 24 ∗ ptsToUninit (spF + 0x988#64) 0x1f8 ∗ SavedRegs96 (spF + 0xb80#64) rb0 ∗
        ExtDepsStoresLayout.BoxedFuture32TrustOwn m.Block futPtrT idPtr remotePtr (spF + 0x350#64) 0#8 1#8 ∗ CliAddressRef m.Block remotePtr dqR rName rDev ∗
        StoresDirSep m idPtr sessPtr chIdOwn chIdPeers chSess ∗ fsEntries dqFs entries ∗ m.Heap paT saT ∗ Frame)
      (EncryptExitPost rb0 rem Out) := by
  have hcode := ctx_encrypt_code hctx; have hven_d0 := hpl.no_veneers encryptAtom.id 0xbdc; have _ := hcode; have _ := hven_d0
  intro spF; unfold EncryptExitPost; have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  refine reaches_pers_extract hs.vt_is_trusted_id ?_; dsimp only [DynFutureVtableLoaded]; sym_open_inv
  rw [pollReadyBool_some]; sym_open_inv as ⟨tail39, _, hl39⟩
  have hl40 : ((if trusted then (1#8 : BitVec 8) else 0#8) :: tail39).length = 40 := by simp [hl39]
  refine reaches_apply_sub (split_ptsTo_bool_off8 (spF + 0x580#64) _ hl39) (by sep_frame; exact Entails.rfl) ?_
  have hr : rb = { rb with sp := spF, x19 := sretPtr, x20 := spF + 0x58#64, x25 := spF + 0x580#64, x26 := spF + 0x9d0#64, x28 := spF + 0x4a0#64 } := by
    cases rb; simp_all only [spF]
  rw [hr]; dsimp only [EncryptLocals, EncryptPollSlots, spF]; sym_steps to 0xbc0; sym_bind_regs rPreD0
  refine reaches_opt_drop_at 0xbc0#64 0xbcc#64 (Or.inl ⟨rfl, rfl⟩) (rb := rPreD0) (rem := rem) hctx hs.fut_drop_noop_ok (by dsimp only [rPreD0]; exact hspF_al) rfl
    (by rw [show rPreD0.sp = rb0.sp - 3040#64 from rfl]; sep_frame; exact Entails.rfl) fun rAfterD0 hcsD0 => ?_
  rw [show rPreD0.sp = rb0.sp - 3040#64 from rfl]
  refine reaches_forget_boxed32Trust futPtrT idPtr remotePtr ((rb0.sp - 3040#64) + 0x350#64) 0#8 1#8 (by sep_frame; exact Entails.rfl) fun _ => ?_
  have hd0_sp := hcsD0.sp_eq; have hd0_19 := hcsD0.x19_eq; have hd0_20 := hcsD0.x20_eq; have hd0_21 := hcsD0.x21_eq; have hd0_22 := hcsD0.x22_eq
  have hd0_24 := hcsD0.x24_eq; have hd0_25 := hcsD0.x25_eq; have hd0_26 := hcsD0.x26_eq; have hd0_27 := hcsD0.x27_eq; have hd0_28 := hcsD0.x28_eq
  have hrD0 : rAfterD0 = { rAfterD0 with sp := rb0.sp - 3040#64, x19 := sretPtr, x20 := (rb0.sp - 3040#64) + 0x58#64, x21 := word64OfBytesLE ((if trusted then (1#8 : BitVec 8) else 0#8) :: tail39) 0, x22 := pl.atomAddr isTrustedIdentityFutVtAtom.id, x24 := futPtrT, x25 := (rb0.sp - 3040#64) + 0x580#64, x26 := (rb0.sp - 3040#64) + 0x9d0#64, x27 := 0xfffffffffffffffe#64, x28 := (rb0.sp - 3040#64) + 0x4a0#64 } := by
    cases rAfterD0; dsimp only [rPreD0, resultOkNeg2Word] at hd0_sp hd0_19 hd0_20 hd0_21 hd0_22 hd0_24 hd0_25 hd0_26 hd0_27 hd0_28 ⊢; rw [hd0_sp, hd0_19, hd0_20, hd0_21, hd0_22, hd0_24, hd0_25, hd0_26, hd0_27, hd0_28]
  rw [hrD0]; sym_steps to 0xbdc; clean_ctx ctx
  sym_call (dealloc_no_refund_in_hrm_ctx m futPtrT 32 paT saT hpl hs.runtimeCtx hm); have hcsF0 := ‹CalleeSavedPreserved _ _›
  refine reaches_forget_poll48 ((rb0.sp - 3040#64) + 0x580#64) hl40 (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  f_pair24 ((rb0.sp - 3040#64) + 0x970#64); merge_seg ((rb0.sp - 3040#64) + 0x580#64) [48, 0x3c0, 24, 0x1f8]
  sym_bind_regs rBe0
  have hsimdB := simdCsEq_trans_cs (simdCsEq_trans_cs hsimdT0 hcsD0 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) hcsF0 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact Reaches.mono_pre (by dsimp only [EncryptFinishCore, EncryptLocals, EncryptPollSlots, ptsToU64, ptsToU32, ptsToU8]; sep_cancel)
    (encrypt_trust_post_dealloc (m := m) (rb := rBe0) (paT := paT) (saT := saT) (paOrig := paOrig) (saOrig := saOrig) (ptPtr := ptPtr) (ptLen := ptLen)
      (remotePtr := remotePtr) (localPtr := localPtr) (sessPtr := sessPtr) (idPtr := idPtr) (futPtrT := futPtrT) (wakerVt := wakerVt) (tail39 := tail39)
      (peerOpt := peerOpt) (trusted := trusted) (sd := sd) (otr' := otr') (remoteIk := remoteIk) (cm := cm) (Frame := Frame)
      hpl hctx hm hproto hs hsp0 hf_le hrem hsret_al hsret_248 hrem_ne hrem_al hid_80 hrName_le hval_id hch_peers hch_sess hser_bnd heval
      hpaT hsaT hpa_orig hsa_orig rfl rfl rfl rfl rfl rfl rfl rfl hsimdB hwand)

set_option maxHeartbeats 400000 in
private theorem encrypt_trust_and_finish {rb0 rb : MachineRegs} {rem pa0 sa0 paOrig saOrig : Nat}
    {sretPtr ptPtr ptLen remotePtr localPtr sessPtr idPtr futPtr0 futVt0 wakerVt : BitVec 64} {dqR dqFs : Dfrac}
    {entries : FsPath → Option FsEntry} {rName : List (BitVec 8)} {rDev : BitVec 8} {chIdOwn chIdPeers chSess : DirChanges}
    {sd : ProtoSessionData} {otr' : OutgoingTripleRatchet (List (BitVec 8))} {remoteIk : IdentityKey} {cm : CiphertextMessageVal}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (hproto : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3040 ≤ rb0.sp.toNat)
    (hrem : 256 + m.mallocStackNeed + m.freeStackNeed + sops.pollStack ≤ rem) (hsret_al : sretPtr.toNat % 8 = 0) (hsret_248 : sretPtr.toNat + 248 ≤ 2 ^ 64)
    (hrem_ne : remotePtr ≠ 0#64) (hrem_al : remotePtr.toNat % 8 = 0) (hid_80 : idPtr.toNat + 80 ≤ 2 ^ 64) (hrName_le : rName.length ≤ 8180)
    (hval_id : DirValidRead entries identitiesDirBytes chIdPeers rName) (hch_peers : chIdPeers.length ≤ 64)
    (hch_sess : chSess.length ≤ 64) (hser_bnd : sops.sessSerBounded [] (some (applyOtrProto otr' sd)))
    (hpa0 : 5430000 + sops.sessPollPhys + 2 * sops.pollPhys ≤ pa0) (hsa0 : 320 + sops.sessPollSlots + 2 * sops.pollSlots ≤ sa0)
    (hpa_orig : paOrig ≤ pa0 - (5430000 + sops.sessPollPhys + 2 * sops.pollPhys)) (hsa_orig : saOrig ≤ sa0 - (320 + sops.sessPollSlots + 2 * sops.pollSlots))
    (hsp : rb.sp = rb0.sp - 3040#64) (hx19 : rb.x19 = sretPtr) (hx20 : rb.x20 = (rb0.sp - 3040#64) + 0x58#64)
    (hx25 : rb.x25 = (rb0.sp - 3040#64) + 0x580#64) (hx26 : rb.x26 = (rb0.sp - 3040#64) + 0x9d0#64) (hx28 : rb.x28 = (rb0.sp - 3040#64) + 0x4a0#64) (hsimd : SimdCsEq rb0 rb)
    (hwand : TrustFinishPost m paOrig saOrig sretPtr remotePtr sessPtr idPtr dqR dqFs entries rName rDev Frame Out
      (ratchetEncFinish sops entries rName rDev chIdOwn chIdPeers chSess [] sd cm remoteIk otr')) :
    Reaches onExit (pl.atomAddr encryptAtom.id + 0xa8c#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 3040#64) rem ∗
        EncryptFinishCore m rb0 sretPtr ptPtr ptLen remotePtr localPtr sessPtr idPtr futPtr0 futVt0 wakerVt (pops.otrSessionAfter sd) otr' remoteIk cm ∗
        CliAddressRef m.Block remotePtr dqR rName rDev ∗ StoresDirSep m idPtr sessPtr chIdOwn chIdPeers chSess ∗ fsEntries dqFs entries ∗ m.Heap pa0 sa0 ∗ Frame)
      (EncryptExitPost rb0 rem Out) := by
  have hcode := ctx_encrypt_code hctx; have hpc32 := mallocPhysCost_le_linear 32; have hsc32 := mallocSlotsCost_le_const 32
  have _ := hcode; let spF := rb0.sp - 3040#64; dsimp only [EncryptFinishCore, EncryptExitPost, StoresDirSep]
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have hs580_al : ((rb0.sp - 3040#64) + 0x580#64).toNat % 8 = 0 := by bv_omega
  have hs580_48 : ((rb0.sp - 3040#64) + 0x580#64).toNat + 48 ≤ 2 ^ 64 := by bv_omega
  refine reaches_pers_extract (vt_slot_is_trusted_id hctx) ?_; sym_open_inv
  split_seg (spF + 0x580#64) [48, 0x3c0, 24, 0x1f8]
  have hr : rb = { rb with sp := spF, x19 := sretPtr, x20 := spF + 0x58#64, x25 := spF + 0x580#64, x26 := spF + 0x9d0#64, x28 := spF + 0x4a0#64 } := by
    cases rb; simp_all only [spF]
  rw [hr]; dsimp only [EncryptLocals, EncryptPollSlots, spF]; sym_steps; sym_step; sym_bind_regs rCall0
  refine reaches_blr_call (rb := rCall0) (cap := rem) (nextPc := pl.atomAddr encryptAtom.id + 0xaa4#64)
    (hs.is_trusted_id_ok idPtr remotePtr ((rb0.sp - 3040#64) + 0x350#64) 0#8 pa0 sa0) hspF_al rfl
    (by dsimp only [ExtDepsStoresSpecs.isTrustedIdentitySpec]; omega)
    (by dsimp only [ExtDepsStoresSpecs.isTrustedIdentitySpec]; rw [show rCall0.sp = rb0.sp - 3040#64 from rfl, pure_eq_emp ⟨rfl, rfl, rfl, rfl, by omega, by omega⟩, emp_sepConj]; sep_frame; exact Entails.rfl)
    fun rRet0 hcs0 => ?_
  rw [show rCall0.sp = rb0.sp - 3040#64 from rfl]; dsimp only [ExtDepsStoresSpecs.isTrustedIdentitySpec]; sym_open_inv as ⟨hvt0⟩
  refine reaches_pers_extract hs.vt_is_trusted_id ?_; dsimp only [DynFutureVtableLoaded]; sym_open_inv
  have h0_sp := hcs0.sp_eq; have h0_19 := hcs0.x19_eq; have h0_20 := hcs0.x20_eq; have h0_25 := hcs0.x25_eq; have h0_26 := hcs0.x26_eq; have h0_28 := hcs0.x28_eq
  have hx1_0 : rRet0 = { rRet0 with sp := rb0.sp - 3040#64, x1 := pl.atomAddr isTrustedIdentityFutVtAtom.id } := by
    cases rRet0; dsimp only [rCall0] at h0_sp hvt0 ⊢; rw [h0_sp, hvt0]
  rw [hx1_0]; sym_steps; sym_step; sym_bind_regs rPoll0
  refine reaches_blr_call (rb := rPoll0) (cap := rem) (nextPc := pl.atomAddr encryptAtom.id + 0xabc#64)
    (hs.poll_is_trusted_id_ok ((rb0.sp - 3040#64) + 0x580#64) rRet0.x0 idPtr remotePtr ((rb0.sp - 3040#64) + 0x350#64) 0#8 .full dqR .full dqFs entries chIdPeers rName rDev remoteIk (pa0 - mallocPhysCost 32) (sa0 - mallocSlotsCost 32)) hspF_al rfl
    (by dsimp only [ExtDepsStoresSpecs.isTrustedIdentityPollSpec]; omega)
    (by dsimp only [ExtDepsStoresSpecs.isTrustedIdentityPollSpec]; rw [show rPoll0.sp = rb0.sp - 3040#64 from rfl, pure_eq_emp ⟨rfl, rfl, hs580_al, hs580_48, hid_80, hrName_le, hval_id, by omega, by omega⟩, emp_sepConj]; sep_frame; exact Entails.rfl)
    fun rRetT hcsT => ?_
  rw [show rPoll0.sp = rb0.sp - 3040#64 from rfl]; dsimp only [ExtDepsStoresSpecs.isTrustedIdentityPollSpec]; sym_open_inv as ⟨paT, saT, hpaT, hsaT⟩
  have ht_sp := hcsT.sp_eq; have ht_19 := hcsT.x19_eq; have ht_20 := hcsT.x20_eq; have ht_25 := hcsT.x25_eq; have ht_26 := hcsT.x26_eq; have ht_28 := hcsT.x28_eq
  dsimp only [rPoll0, rCall0] at h0_19 h0_20 h0_25 h0_26 h0_28 ht_sp ht_19 ht_20 ht_25 ht_26 ht_28
  have hrT : rRetT = { rRetT with sp := rb0.sp - 3040#64, x19 := sretPtr, x20 := (rb0.sp - 3040#64) + 0x58#64, x25 := (rb0.sp - 3040#64) + 0x580#64, x26 := (rb0.sp - 3040#64) + 0x9d0#64, x28 := (rb0.sp - 3040#64) + 0x4a0#64 } := by
    cases rRetT; dsimp only at ht_sp ht_19 ht_20 ht_25 ht_26 ht_28 ⊢; rw [ht_sp, ht_19, h0_19, ht_20, h0_20, ht_25, h0_25, ht_26, h0_26, ht_28, h0_28]
  rw [hrT]; have hsimdT0 := simdCsEq_trans_cs (simdCsEq_trans_cs hsimd hcs0 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) hcsT ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  dsimp only [ratchetEncFinish] at hwand; cases heval : evalPeerIdentity entries chIdPeers rName with
  | none =>
    rw [heval] at hwand; dsimp only [Option.map, ExtDepsStoresLayout.PollReadyBoolResultOwn] at hwand ⊢; clean_ctx ctx
    exact Reaches.mono_pre (by dsimp only [EncryptLocals, EncryptPollSlots, StoresDirSep, ptsToU64, ptsToU32, ptsToU8]; sep_cancel)
      (encrypt_trust_err_branch (m := m) (rb := { rRetT with sp := rb0.sp - 3040#64, x19 := sretPtr, x20 := (rb0.sp - 3040#64) + 0x58#64, x25 := (rb0.sp - 3040#64) + 0x580#64, x26 := (rb0.sp - 3040#64) + 0x9d0#64, x28 := (rb0.sp - 3040#64) + 0x4a0#64 })
        (paT := paT) (saT := saT) (paOrig := paOrig) (saOrig := saOrig) (ptPtr := ptPtr) (ptLen := ptLen) (remotePtr := remotePtr) (localPtr := localPtr)
        (sessPtr := sessPtr) (idPtr := idPtr) (futPtrT := rRet0.x0) (wakerVt := wakerVt) (sd := sd) (otr' := otr') (remoteIk := remoteIk) (cm := cm) (Frame := Frame)
        hpl hctx hm hs hsp0 hf_le (by omega) hsret_al hsret_248 (by omega) (by omega) rfl rfl rfl rfl rfl hsimdT0 hwand)
  | some peerOpt =>
    rw [heval] at hwand; dsimp only [Option.map] at hwand ⊢; clean_ctx ctx
    have hnext := encrypt_trust_some_branch (m := m) (rb := { rRetT with sp := rb0.sp - 3040#64, x19 := sretPtr, x20 := (rb0.sp - 3040#64) + 0x58#64, x25 := (rb0.sp - 3040#64) + 0x580#64, x26 := (rb0.sp - 3040#64) + 0x9d0#64, x28 := (rb0.sp - 3040#64) + 0x4a0#64 })
      (paT := paT) (saT := saT) (paOrig := paOrig) (saOrig := saOrig) (ptPtr := ptPtr) (ptLen := ptLen) (remotePtr := remotePtr) (localPtr := localPtr)
      (sessPtr := sessPtr) (idPtr := idPtr) (futPtrT := rRet0.x0) (wakerVt := wakerVt) (peerOpt := peerOpt) (trusted := peerOpt.elim true (· == remoteIk))
      (sd := sd) (otr' := otr') (remoteIk := remoteIk) (cm := cm) (Frame := Frame)
      hpl hctx hm hproto hs hsp0 hf_le hrem hsret_al hsret_248 hrem_ne hrem_al hid_80 hrName_le hval_id hch_peers hch_sess hser_bnd heval
      (by omega) (by omega) (by omega) (by omega) rfl rfl rfl rfl rfl rfl hsimdT0 (by cases peerOpt <;> exact hwand)
    exact Reaches.mono_pre (by cases peerOpt <;> (dsimp only [Option.elim, EncryptLocals, EncryptPollSlots, StoresDirSep, ptsToU64, ptsToU32, ptsToU8]; sep_cancel)) hnext

/-! ## 3. OTR Entry Bridge, Unack Helpers, & `none` / `some none` Branches -/

private theorem reaches_otr_encrypt_at_entry {addrOwn PostOnly : SepProp} {rb : MachineRegs} {cap pa sa : Nat}
    {sretPtr selfPtr ptPtr localAddrOptPtr remoteAddrPtr nextPtr : BitVec 64} {dqPt dqTape : Dfrac}
    {otr : OutgoingTripleRatchet (List (BitVec 8))} {ptext : List (BitVec 8)} {serializedAddrs : Option (List (BitVec 8))}
    {tape : List (BitVec 8)} {isPanic : Bool} {post : BitVec 64 → SepProp}
    (hproto : CliExtProtocol onExit pl ctx m F K pops abortPre) (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (hsp : rb.sp.toNat % 16 = 0) (hstk : sops.otrStack ≤ cap)
    (hx0 : rb.x0 = sretPtr) (hx1 : rb.x1 = selfPtr) (hx2 : rb.x2 = ptPtr) (hx3 : rb.x3 = BitVec.ofNat 64 ptext.length)
    (hx4 : rb.x4 = localAddrOptPtr) (hx5 : rb.x5 = remoteAddrPtr)
    (hsr_al : sretPtr.toNat % 8 = 0) (hsr_120 : sretPtr.toNat + 120 ≤ 2 ^ 64)
    (hsf_al : selfPtr.toNat % 8 = 0) (hsf_200 : selfPtr.toNat + 200 ≤ 2 ^ 64)
    (hpt_lt : ptext.length < 2 ^ 30) (hpqr_le : otr.pqrState.length ≤ 300000)
    (hpa : sops.otrPhys ptext.length ≤ pa) (hsa : sops.otrSlots ptext.length ≤ sa)
    (haddr : OtrValidAddrs m.Block localAddrOptPtr remoteAddrPtr serializedAddrs addrOwn)
    (hsendPre : sops.otrSendPre otr ptext serializedAddrs (coinsTapePad tape))
    (hterm_or_exc : pops.allowSampleNttExcuse ∨ sops.spqrSendTerminates otr.pqrState (coinsTapePad tape))
    (hpan_or_ok : (isPanic = true ∧ (sops.otrPqrValid otr.pqrState ∧
        (sops.spqrSendTerminates otr.pqrState (coinsTapePad tape) →
          (sendPanicsB (spqrDeps F K) (spqrHkdfWith F) otr.pqrState (coinsTapePad tape) = true ∨
            (((spqrV1 F K).send otr.pqrState (coinsTapePad tape)).isSome = true ∧ otr.senderChainKey.index = BitVec.allOnes 32))))) ∨
      (isPanic = false ∧ (sops.otrPqrValid otr.pqrState ∧ otr.senderChainKey.index ≠ BitVec.allOnes 32) ∧
        sendPanicsB (spqrDeps F K) (spqrHkdfWith F) otr.pqrState (coinsTapePad tape) = false ∧
        ∀ (rb' : MachineRegs) (pa' sa' : Nat), CalleeSavedPreserved rb rb' →
          pa - sops.otrPhys ptext.length ≤ pa' → sa - sops.otrSlots ptext.length ≤ sa' →
          Reaches onExit rb.x30
            (ctx ∗ regsOwn rb' ∗ StackBelow rb.sp cap ∗
              (match sops.otrEncryptEval F K otr ptext serializedAddrs (coinsTapePad tape) with
               | .ok (sm, otr') => SignalMessageResultOwn m.Block sretPtr .full (.ok (sm, sm.addresses)) ∗ OutgoingTripleRatchetOwn m.Block selfPtr .full otr'
               | .error err => SignalMessageResultOwn m.Block sretPtr .full (.error err) ∗ OutgoingTripleRatchetOwn m.Block selfPtr .full otr) ∗
              ptsTo ptPtr dqPt ptext ∗ addrOwn ∗ CoinsState pl dqTape (spqrSendNextPtrAfter F K nextPtr otr.pqrState tape)
                (spqrSendTapeAfter F K otr.pqrState tape) ∗ CliHwStorageInv pl ∗ m.Heap pa' sa' ∗ PostOnly ∗ Frame) post)) :
    Reaches onExit (pl.atomAddr otrEncryptCoinsAtom.id)
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ptsToUninit sretPtr 120 ∗ OutgoingTripleRatchetOwn m.Block selfPtr .full otr ∗
        ptsTo ptPtr dqPt ptext ∗ addrOwn ∗ CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗ m.Heap pa sa ∗
        (if isPanic then abortPre else PostOnly) ∗ Frame) post := by
  refine reaches_ptsTo_lt_pow64 (ptr := ptPtr) (bs := ptext) (by sep_frame; exact Entails.rfl) fun hpt_pow => ?_
  have hvalid : sops.otrPqrValid otr.pqrState := by rcases hpan_or_ok with ⟨_, hv, _⟩ | ⟨_, ⟨hv, _⟩, _, _⟩ <;> exact hv
  by_cases hterm : sops.spqrSendTerminates otr.pqrState (coinsTapePad tape)
  · rcases hpan_or_ok with ⟨hisPanic, _, hpan⟩ | ⟨hisPanic, ⟨_, hidx_ne⟩, hpan_f, hcont⟩
    · rw [hisPanic]; simp only [↓reduceIte]
      have hcall := hs.otr_encrypt_coins_panic rb sretPtr selfPtr ptPtr localAddrOptPtr remoteAddrPtr nextPtr
        dqPt dqTape otr ptext addrOwn serializedAddrs tape pa sa cap haddr hsp hstk hx0 hx1 hx2 hx3 hx4 hx5
        hsr_al hsr_120 hsf_al hsf_200 hpt_pow hpt_lt hpqr_le hvalid hterm (hpan hterm) hsendPre hpa hsa
      exact Reaches.mono_post (fun _ => pure_sepConj_elim_left False.elim) (Reaches.mono_pre (by sep_perm) (Reaches.frame Frame hcall))
    · rw [hisPanic]; simp only [Bool.false_eq_true, ↓reduceIte]
      refine reaches_blr_call (rb := rb) (cap := cap) (nextPc := rb.x30) (Frame := PostOnly ∗ Frame)
        (hs.otr_encrypt_coins_ok sretPtr selfPtr ptPtr localAddrOptPtr remoteAddrPtr nextPtr dqPt dqTape otr ptext addrOwn serializedAddrs tape pa sa haddr)
        hsp rfl hstk (by dsimp only [ExtDepsStoresSpqr.otrEncryptCoinsSpec]
                         rw [pure_eq_emp ⟨hx0, hx1, hx2, hx3, hx4, hx5, hsr_al, hsr_120, hsf_al, hsf_200, hpt_pow, hpt_lt, hpqr_le, hvalid, hidx_ne, hterm, hpan_f, hsendPre, hpa, hsa⟩, emp_sepConj]; sep_frame)
        fun rb' hcs => ?_
      dsimp only [ExtDepsStoresSpqr.otrEncryptCoinsSpec]; sym_open_inv as ⟨pa', sa', aesSt, hpa', hsa', haes⟩
      refine reaches_apply_sub (aesHwStorageInv_of_ptsTo haes) (by sep_frame; exact Entails.rfl) ?_
      refine Reaches.mono_pre (by unfold CliHwStorageInv; cases sops.otrEncryptEval F K otr ptext serializedAddrs (coinsTapePad tape) with | error _ => dsimp only; sep_perm | ok v => rcases v with ⟨_, _⟩; dsimp only; sep_perm) (hcont rb' pa' sa' hcs hpa' hsa')
  · have hexc : pops.allowSampleNttExcuse := hterm_or_exc.resolve_right hterm
    refine Reaches.mono_pre (by sep_perm) (reaches_pers_extract (hproto.excuseCtx hexc) ?_)
    have hcall := hs.otr_encrypt_coins_stuck hexc rb sretPtr selfPtr ptPtr localAddrOptPtr remoteAddrPtr nextPtr
      dqPt dqTape otr ptext addrOwn tape pa sa cap hsp hstk hx0 hx1 hx2 hx3 hx4 hx5 hsr_al hsr_120 hsf_al hsf_200 hpt_pow hpt_lt hpqr_le hvalid hterm hpa hsa
    refine Reaches.bind (Reaches.mono_pre (by sep_perm) (Reaches.frame (ExtDepsPlacement.SampleNttExcuseCtx onExit pl ∗ (if isPanic then abortPre else PostOnly) ∗ Frame) hcall))
      fun _ => reaches_of_sampleNttStuck (pl := pl) (by sep_frame; exact Entails.rfl)

private theorem split_tail84_unack (p : BitVec 64) {bs : List (BitVec 8)} (hl : bs.length = 84) :
    ptsTo (p + 4#64) .full bs ⊢
      ptsToU32 (p + 4#64) .full (word32OfBytesLE bs 0) ∗ ptsToU64 (p + 8#64) .full (word64OfBytesLE (bs.drop 4) 0) ∗
      ptsToU64 (p + 0x10#64) .full (word64OfBytesLE (bs.drop 12) 0) ∗ ptsToU32 (p + 0x18#64) .full (word32OfBytesLE (bs.drop 20) 0) ∗
      ptsToU128 (p + 0x1c#64) .full (word128OfBytesLE (bs.drop 24) 0) ∗ ptsToU128 (p + 0x2c#64) .full (word128OfBytesLE (bs.drop 40) 0) ∗
      ptsToU32 (p + 0x3c#64) .full (word32OfBytesLE (bs.drop 56) 0) ∗ ptsTo (p + 0x40#64) .full (bs.drop 60) := by
  rw [split_ptsTo_word32 (p + 4#64) (n := 80) hl, split_ptsTo_word64 ((p + 4#64) + 4#64) (n := 72) (by simp [hl]),
    split_ptsTo_word64 (((p + 4#64) + 4#64) + 8#64) (n := 64) (by simp [hl]), split_ptsTo_word32 ((((p + 4#64) + 4#64) + 8#64) + 8#64) (n := 60) (by simp [hl]),
    split_ptsTo_word128 (((((p + 4#64) + 4#64) + 8#64) + 8#64) + 4#64) (n := 44) (by simp [hl]),
    split_ptsTo_word128 ((((((p + 4#64) + 4#64) + 8#64) + 8#64) + 4#64) + 16#64) (n := 28) (by simp [hl]),
    split_ptsTo_word32 (((((((p + 4#64) + 4#64) + 8#64) + 8#64) + 4#64) + 16#64) + 16#64) (n := 24) (by simp [hl])]
  simp only [List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl

private theorem optPreKeyId_as_u32_pair (p : BitVec 64) (opt : Option (BitVec 32)) :
    OptPreKeyIdAt p .full opt ⊢ ∃ₛ wId : BitVec 32, ⌜(match opt with | none => True | some id => wId = id)⌝ ∗
      ptsToU32 p .full (if opt.isSome then 1#32 else 0#32) ∗ ptsToU32 (p + 4#64) .full wId := by
  cases opt with
  | none =>
    dsimp only [OptPreKeyIdAt, Option.isSome]; refine sepExists_elim fun tail4 => pure_sepConj_elim_left fun ⟨_, hl4⟩ => ?_
    rw [split_ptsTo_word32 (p + 4#64) (n := 0) hl4, show tail4.drop 4 = [] by apply List.eq_nil_of_length_eq_zero; simp [hl4], AtomSep.ptsTo_nil, sepConj_emp]
    refine Entails.trans ?_ (sepExists_intro _ (word32OfBytesLE tail4 0)); rw [pure_eq_emp trivial, emp_sepConj]; exact Entails.rfl
  | some id =>
    dsimp only [OptPreKeyIdAt, Option.isSome]; refine pure_sepConj_elim_left fun _ => Entails.trans ?_ (sepExists_intro _ id)
    rw [pure_eq_emp rfl, emp_sepConj]; exact Entails.rfl

private theorem optPreKeyId_as_u64 (p : BitVec 64) (opt : Option (BitVec 32)) :
    OptPreKeyIdAt p .full opt ⊢ ∃ₛ w : BitVec 64,
      ⌜w.getLsbD 0 = opt.isSome ∧ (∀ id, opt = some id → (w >>> 32).truncate 32 = id)⌝ ∗ ptsToU64 p .full w := by
  cases opt with
  | none =>
    dsimp only [OptPreKeyIdAt, Option.isSome]; refine sepExists_elim fun tail4 => pure_sepConj_elim_left fun ⟨_, hl4⟩ => ?_
    have hm := (ptsTo_append (addr := p) (dq := .full) (bs1 := leBytes32 0#32) (bs2 := tail4) (by simp [hl4])).symm
    rw [show BitVec.ofNat 64 (leBytes32 0#32).length = 4#64 from rfl] at hm; dsimp only [ptsToU32]; rw [hm, ptsTo_eq_u64 p (by simp [hl4])]
    have hb0 : (word64OfBytesLE (leBytes32 0#32 ++ tail4) 0).getLsbD 0 = false := by
      unfold Arm64.leBytes32 Arm64.word64OfBytesLE Arm64.word32OfBytesLE
      simp only [List.cons_append, List.getD_cons_zero, BitVec.getLsbD_append, show (0 : Nat) < 32 by decide, show (0 : Nat) < 8 by decide, ↓reduceIte]; decide
    refine Entails.trans ?_ (sepExists_intro _ (word64OfBytesLE (leBytes32 0#32 ++ tail4) 0))
    rw [pure_eq_emp ⟨hb0, fun _ h => by cases h⟩, emp_sepConj]; exact Entails.rfl
  | some id =>
    dsimp only [OptPreKeyIdAt, Option.isSome]; refine pure_sepConj_elim_left fun _ => ?_
    have hm := (ptsTo_append (addr := p) (dq := .full) (bs1 := leBytes32 1#32) (bs2 := leBytes32 id) (by simp)).symm
    rw [show BitVec.ofNat 64 (leBytes32 1#32).length = 4#64 from rfl] at hm; dsimp only [ptsToU32]; rw [hm, ptsTo_eq_u64 p (by simp)]
    have hw_eq : word64OfBytesLE (leBytes32 1#32 ++ leBytes32 id) 0 = id ++ 1#32 := by
      unfold Arm64.word64OfBytesLE; simp only [Nat.zero_add, AtomSep.word32OfBytesLE_append_leBytes32_four, AtomSep.word32OfBytesLE_append_leBytes32_zero, AtomSep.word32OfBytesLE_leBytes32]
    rw [hw_eq]
    have hb1 : (id ++ 1#32).getLsbD 0 = true := by simp only [BitVec.getLsbD_append, show (0 : Nat) < 32 by decide, ↓reduceIte]; rfl
    have hhi : ((id ++ 1#32) >>> 32).truncate 32 = id := by
      ext i hi; simp only [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append, show ¬ (32 + i < 32) by omega, ↓reduceIte, Nat.add_sub_cancel_left]
    refine Entails.trans ?_ (sepExists_intro _ (id ++ 1#32)); rw [pure_eq_emp ⟨hb1, fun _ h => Option.some.inj h ▸ hhi⟩, emp_sepConj]; exact Entails.rfl

private theorem pad4_pubkey_36_eq (p : BitVec 64) {pad4 : List (BitVec 8)} (hpad4 : pad4.length = 4) (bk : PublicKey) :
    ptsTo p .full (pad4 ++ bk.bytes.toList) =
      (ptsToU128 p .full (word128OfBytesLE (pad4 ++ bk.bytes.toList) 0) ∗
       ptsToU128 (p + 16#64) .full (word128OfBytesLE ((pad4 ++ bk.bytes.toList).drop 16) 0) ∗
       ptsToU32 (p + 32#64) .full (word32OfBytesLE ((pad4 ++ bk.bytes.toList).drop 32) 0)) := by
  rw [split_ptsTo_word128 p (n := 20) (by simp [hpad4]), split_ptsTo_word128 (p + 16#64) (n := 4) (by simp [hpad4]),
    split_ptsTo_word32 ((p + 16#64) + 16#64) (n := 0) (by simp [hpad4]),
    show (((pad4 ++ bk.bytes.toList).drop 16).drop 16).drop 4 = [] by apply List.eq_nil_of_length_eq_zero; simp [hpad4],
    AtomSep.ptsTo_nil, sepConj_emp]
  simp only [List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd]

private theorem join_pad4_pubkey_36 (p : BitVec 64) {pad4 : List (BitVec 8)} (hpad4 : pad4.length = 4) (bk : PublicKey) :
    (ptsTo p .full pad4 ∗ PublicKeyAt (p + 4#64) .full bk) ⊢
      ptsToU128 p .full (word128OfBytesLE (pad4 ++ bk.bytes.toList) 0) ∗
      ptsToU128 (p + 16#64) .full (word128OfBytesLE ((pad4 ++ bk.bytes.toList).drop 16) 0) ∗
      ptsToU32 (p + 32#64) .full (word32OfBytesLE ((pad4 ++ bk.bytes.toList).drop 32) 0) := by
  dsimp only [PublicKeyAt]; refine sepConj_mono_right _ (pure_sepConj_elim_left fun _ => Entails.rfl) |>.trans ?_
  have hm := (ptsTo_append (addr := p) (dq := .full) (bs1 := pad4) (bs2 := bk.bytes.toList) (by simp [hpad4])).symm
  rw [show BitVec.ofNat 64 pad4.length = 4#64 by simp [hpad4]] at hm; rw [hm, pad4_pubkey_36_eq p hpad4 bk]; exact Entails.rfl

private theorem split_pad4_pubkey_36 (p : BitVec 64) {pad4 : List (BitVec 8)} (hpad4 : pad4.length = 4) (bk : PublicKey) :
    (ptsToU128 p .full (word128OfBytesLE (pad4 ++ bk.bytes.toList) 0) ∗
      ptsToU128 (p + 16#64) .full (word128OfBytesLE ((pad4 ++ bk.bytes.toList).drop 16) 0) ∗
      ptsToU32 (p + 32#64) .full (word32OfBytesLE ((pad4 ++ bk.bytes.toList).drop 32) 0)) ⊢
      ptsTo p .full pad4 ∗ ptsToU128 (p + 4#64) .full (word128OfBytesLE bk.bytes.toList 0) ∗
      ptsToU128 (p + 20#64) .full (word128OfBytesLE (bk.bytes.toList.drop 16) 0) := by
  rw [← pad4_pubkey_36_eq p hpad4 bk, ptsTo_append (addr := p) (dq := .full) (bs1 := pad4) (bs2 := bk.bytes.toList) (by simp [hpad4]),
    show BitVec.ofNat 64 pad4.length = 4#64 by simp [hpad4], split_ptsTo_word128 (p + 4#64) (n := 16) (by simp), ptsTo_eq_u128 ((p + 4#64) + 16#64) (by simp)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl

private theorem pubkey_eq_u128_pair (p : BitVec 64) (pk : PublicKey) (hbnd : p.toNat + 32 ≤ 2 ^ 64) :
    PublicKeyAt p .full pk = (ptsToU128 p .full (word128OfBytesLE pk.bytes.toList 0) ∗ ptsToU128 (p + 16#64) .full (word128OfBytesLE (pk.bytes.toList.drop 16) 0)) := by
  dsimp only [PublicKeyAt]; rw [pure_eq_emp hbnd, emp_sepConj, split_ptsTo_word128 p (n := 16) (by simp), ptsTo_eq_u128 _ (by simp)]

theorem add_2592000_pos {tvSec : BitVec 64} (h0 : 0 ≤ tvSec.toInt) (hlt : tvSec.toInt + 2592000 < 2 ^ 63) :
    (tvSec + 2592000#64).slt 0#64 = false ∧ tvSec + 2592000#64 ≠ 0#64 := by
  have h1 := tvSec.toInt_eq_toNat_cond; have h2 := (tvSec + 2592000#64).toInt_eq_toNat_cond; have h3 := tvSec.isLt
  have hadd : (tvSec + 2592000#64).toNat = tvSec.toNat + 2592000 := by
    rw [BitVec.toNat_add, show (2592000#64 : BitVec 64).toNat = 2592000 from rfl, Nat.mod_eq_of_lt (by split at h1 <;> omega)]
  rw [BitVec.slt_eq_decide]; simp only [decide_eq_false_iff_not, not_lt, BitVec.toInt_zero]
  exact ⟨by split at h1 <;> split at h2 <;> omega, fun heq => by have h := congrArg BitVec.toNat heq; simp only [BitVec.toNat_ofNat] at h; omega⟩

private theorem otr_panic_or_ok_split {otr : OutgoingTripleRatchet (List (BitVec 8))} {tape : List (BitVec 8)}
    (hdom : sops.otrPqrValid otr.pqrState ∧ (otr.senderChainKey.index = BitVec.allOnes 32 →
      sendPanicsB (spqrDeps F K) (spqrHkdfWith F) otr.pqrState (coinsTapePad tape) = true ∨
      ((spqrV1 F K).send otr.pqrState (coinsTapePad tape)).isSome = true)) :
    let panB := otr.senderChainKey.index == BitVec.allOnes 32 || sendPanicsB (spqrDeps F K) (spqrHkdfWith F) otr.pqrState (coinsTapePad tape)
    (panB = true ∧ (sops.otrPqrValid otr.pqrState ∧ (sops.spqrSendTerminates otr.pqrState (coinsTapePad tape) →
      (sendPanicsB (spqrDeps F K) (spqrHkdfWith F) otr.pqrState (coinsTapePad tape) = true ∨
        (((spqrV1 F K).send otr.pqrState (coinsTapePad tape)).isSome = true ∧ otr.senderChainKey.index = BitVec.allOnes 32))))) ∨
    (panB = false ∧ (sops.otrPqrValid otr.pqrState ∧ otr.senderChainKey.index ≠ BitVec.allOnes 32) ∧
      sendPanicsB (spqrDeps F K) (spqrHkdfWith F) otr.pqrState (coinsTapePad tape) = false) := by
  intro panB; by_cases hp : sendPanicsB (spqrDeps F K) (spqrHkdfWith F) otr.pqrState (coinsTapePad tape) = true
  · left; exact ⟨by dsimp only [panB]; rw [hp, Bool.or_true], hdom.1, fun _ => Or.inl hp⟩
  · have hpf : sendPanicsB (spqrDeps F K) (spqrHkdfWith F) otr.pqrState (coinsTapePad tape) = false := Bool.eq_false_iff.mpr hp
    by_cases hi : otr.senderChainKey.index = BitVec.allOnes 32
    · exact Or.inl ⟨by dsimp only [panB]; simp [hi], hdom.1, fun _ => Or.inr ⟨(hdom.2 hi).resolve_left hp, hi⟩⟩
    · have hif : (otr.senderChainKey.index == BitVec.allOnes 32) = false := beq_false_of_ne hi
      exact Or.inr ⟨by dsimp only [panB]; rw [hif, hpf]; rfl, ⟨hdom.1, hi⟩, hpf⟩

private theorem rejoin_finish_hwand {sretPtr ptPtr remotePtr localPtr sessPtr idPtr np' : BitVec 64}
    {dqPt dqR dqL dqFs dqTape : Dfrac} {entries : FsPath → Option FsEntry} {ptext rName lName tp' : List (BitVec 8)}
    {rDev lDev : BitVec 8} {c1 c2 c3 : DirChanges} {pa2 sa2 : Nat} {res : Option CiphertextMessageVal}
    (hq : PollReadyCiphertextResultOwn m.Block sretPtr res ∗ ptsTo ptPtr dqPt ptext ∗ CliAddressOwn m.Block remotePtr dqR rName rDev ∗ CliAddressOwn m.Block localPtr dqL lName lDev ∗ DirOwn m.Block idPtr 1#64 0 .full c1 ∗ DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full c2 ∗ DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full c3 ∗ CoinsState pl dqTape np' tp' ∗ CliHwStorageInv pl ∗ openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa2 sa2 ∗ Frame ⊢ Out) :
    PollReadyCiphertextResultOwn m.Block sretPtr res ∗ CliAddressRef m.Block remotePtr dqR rName rDev ∗ StoresDirSep m idPtr sessPtr c1 c2 c3 ∗ fsEntries dqFs entries ∗ m.Heap pa2 sa2 ∗ ((CliAddressRef m.Block remotePtr dqR rName rDev -∗ CliAddressOwn m.Block remotePtr dqR rName rDev) ∗ ptsTo ptPtr dqPt ptext ∗ CliAddressOwn m.Block localPtr dqL lName lDev ∗ CoinsState pl dqTape np' tp' ∗ CliHwStorageInv pl ∗ Frame) ⊢ Out := by
  refine Entails.trans (by sep_perm : _ ⊢ ((CliAddressRef m.Block remotePtr dqR rName rDev -∗ CliAddressOwn m.Block remotePtr dqR rName rDev) ∗ CliAddressRef m.Block remotePtr dqR rName rDev) ∗ (PollReadyCiphertextResultOwn m.Block sretPtr res ∗ ptsTo ptPtr dqPt ptext ∗ CliAddressOwn m.Block localPtr dqL lName lDev ∗ StoresDirSep m idPtr sessPtr c1 c2 c3 ∗ CoinsState pl dqTape np' tp' ∗ CliHwStorageInv pl ∗ fsEntries dqFs entries ∗ m.Heap pa2 sa2 ∗ Frame)) ?_
  exact Entails.trans (sepConj_mono_left _ (sepImp_mp _ _)) (Entails.trans (by dsimp only [StoresDirSep]; sep_perm) hq)

private theorem reaches_step_bl_call26 (atom : CodeAtom) (off : Nat) (targetId : AtomSep.ObjLink.AtomId)
    {nextPc : BitVec 64} {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded atom pl) (hven : pl.veneerAt atom.id off = none)
    (hrel : AtomSep.ObjLink.relocSiteAt atom.relocs off = some ⟨off, .call26, .atom targetId 0, 0⟩ := by decide)
    (hnot_pair : AtomSep.ObjLink.isStandaloneRelocOffset atom off = true := by decide)
    (hw0 : word32OfBytesLE atom.bytes off &&& 0xfc000000#32 = 0x94000000#32 := by decide)
    (halign_atom : Nat.max atom.align 4 % 4 = 0 := by decide)
    (hnext : (pl.atomAddr atom.id + BitVec.ofNat 64 off) + 4#64 = nextPc := by rw [BitVec.add_assoc]; rfl)
    (hcont : Reaches onExit (pl.atomAddr targetId) (ctx ∗ regsOwn { rb with x30 := nextPc } ∗ Frame) post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off) (ctx ∗ regsOwn rb ∗ Frame) post := by
  refine reaches_pers_extract (Entails.trans hcode (AtomSep.ObjLink.codeAtomLoaded_word_singleReloc hrel hnot_pair halign_atom)) ?_
  sym_open_inv as ⟨wElf, hsr, halign⟩
  have hsr' := (AtomSep.ObjLink.singleRelocRealizesWord_iff _ _ _ _ _ _ _).mpr hsr
  simp only [AtomSep.ObjLink.singleRelocRealizesWord, AtomSep.ObjLink.LinkPlacement.isUndefWeakTarget,
    AtomSep.ObjLink.LinkPlacement.resolveTarget_zero, AtomSep.ObjLink.LinkPlacement.targetBase,
    hven, Option.getD_none, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
    AtomSep.ObjLink.branchInRangeBV_iff, beq_iff_eq, BitVec.add_zero] at hsr'
  rcases hsr' with ⟨hrange, rfl⟩
  exact Reaches.mono_pre (by sep_perm) (AtomSep.ReachesAt.to_reaches
    (AtomSep.ReachesAt.frame (ctx ∗ Frame) (AtomSep.ReachesAt.of_evalPureInstr halign (AtomSep.decode_branchWord_bl hw0 hrange) (AtomSep.evalPureInstr?_branch_bl _ (pl.atomAddr targetId) rb)))
    (Reaches.mono_pre (by rw [hnext]; sep_perm) hcont))

set_option maxRecDepth 100000 in
private theorem reaches_step_bl_otr (off : Nat) (nextPc : BitVec 64) {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hoff : off = 0x3a4 ∨ off = 0x8dc) (hcode : ctx ⊢ CodeAtomLoaded encryptAtom pl) (hven : pl.veneerAt encryptAtom.id off = none)
    (hcont : Reaches onExit (pl.atomAddr otrEncryptCoinsAtom.id) (ctx ∗ regsOwn { rb with x30 := nextPc } ∗ Frame) post)
    (hnext : (pl.atomAddr encryptAtom.id + BitVec.ofNat 64 off) + 4#64 = nextPc := by rw [BitVec.add_assoc]; rfl) :
    Reaches onExit (pl.atomAddr encryptAtom.id + BitVec.ofNat 64 off) (ctx ∗ regsOwn rb ∗ Frame) post := by
  rcases hoff with rfl | rfl <;> exact reaches_step_bl_call26 encryptAtom _ otrEncryptCoinsAtom.id hcode hven (hnext := hnext) (hcont := hcont)

set_option maxHeartbeats 400000 in
theorem encrypt_unack_none_branch {rb0 rb : MachineRegs} {rem pa sa : Nat}
    {sretPtr ptPtr ptLen remotePtr localPtr sessPtr idPtr futPtr0 futVt0 wakerVt : BitVec 64}
    {sdCur : ProtoSessionData} {otr : OutgoingTripleRatchet (List (BitVec 8))} {remoteIk : IdentityKey}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3040 ≤ rb0.sp.toNat) (hrem : 96 + m.freeStackNeed ≤ rem)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_248 : sretPtr.toNat + 248 ≤ 2 ^ 64)
    (hsp : rb.sp = rb0.sp - 3040#64) (hx19 : rb.x19 = sretPtr) (hx26 : rb.x26 = (rb0.sp - 3040#64) + 0x9d0#64)
    (hx28 : rb.x28 = (rb0.sp - 3040#64) + 0x4a0#64) (hsimd : SimdCsEq rb0 rb)
    (hwand : PollReadyCiphertextResultOwn m.Block sretPtr none ∗ m.Heap pa sa ∗ Frame ⊢ Out) :
    let spF := rb0.sp - 3040#64
    Reaches onExit (pl.atomAddr encryptAtom.id + 0x34c#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 248 ∗ ptsToUninit spF 0x50 ∗
        ptsToU64 (spF + 0x50#64) .full (spF + 0x128#64) ∗ EncryptLocals pl spF ptPtr ptLen remotePtr localPtr sessPtr idPtr ∗
        RustVecVecU8Own m.Block (spF + 0x110#64) .full [] ∗ SessionStructureOwn m.Block (spF + 0x128#64) .full sdCur ∗
        ptsToU64 (spF + 0x280#64) .full (spF + 0x128#64) ∗ OutgoingTripleRatchetOwn m.Block (spF + 0x288#64) .full otr ∗
        IdentityKeyAt (spF + 0x350#64) .full remoteIk ∗ ptsToUninit (spF + 0x370#64) 248 ∗
        EncryptPollSlots spF 1#8 futPtr0 futVt0 wakerVt ∗ ptsToUninit (spF + 0x4a0#64) 216 ∗ ptsToUninit (spF + 0x578#64) 8 ∗
        UnackItemsResultOwn (spF + 0x580#64) none ∗ ptsToUninit (spF + 0x5d8#64) 0x5a8 ∗
        SavedRegs96 (spF + 0xb80#64) rb0 ∗ m.Heap pa sa ∗ Frame)
      (EncryptExitPost rb0 rem Out) := by
  have hcode := ctx_encrypt_code hctx; have _ := hcode; intro spF; unfold EncryptExitPost
  dsimp only [UnackItemsResultOwn]; sym_open_inv as ⟨pad4, tail64, sPtr, sBs, _, hpad4, htail64, _, _, _⟩
  split_seg (spF + 0x5d8#64) [0x3f8, 16, 8, 192, 0xd8]
  refine reaches_materialize_uninit (spF + 0x9d0#64) 16 (by sep_frame; exact Entails.rfl) fun pad16 hpad16 => ?_
  refine reaches_materialize_uninit (spF + 0x9e0#64) 8 (by sep_frame; exact Entails.rfl) fun pad8 hpad8 => ?_
  refine reaches_apply_sub (Entails.of_eq (ptsTo_eq_u128 _ hpad16)) (by sep_frame; exact Entails.rfl)
    (reaches_apply_sub (Entails.of_eq (ptsTo_eq_u64 _ hpad8)) (by sep_frame; exact Entails.rfl) ?_)
  have hr : rb = { rb with sp := spF, x19 := sretPtr, x26 := spF + 0x9d0#64, x28 := spF + 0x4a0#64 } := by
    cases rb; simp_all only [spF]
  rw [hr]; dsimp only [spF]; sym_steps to 0x474
  f_id32 ((rb0.sp - 3040#64) + 0x350#64) remoteIk; merge_seg ((rb0.sp - 3040#64) + 0x350#64) [32, 248]
  f_u32 ((rb0.sp - 3040#64) + 0x580#64); f_pts ((rb0.sp - 3040#64) + 0x584#64) 4 hpad4
  f_u64 ((rb0.sp - 3040#64) + 0x588#64); f_u64 ((rb0.sp - 3040#64) + 0x590#64); f_pts ((rb0.sp - 3040#64) + 0x598#64) 64 htail64
  merge_seg ((rb0.sp - 3040#64) + 0x578#64) [8, 4, 4, 8, 8, 64, 0x3f8]; sym_bind_regs r474
  let bs40 := leBytes64 sPtr ++ leBytes64 (BitVec.ofNat 64 sBs.length) ++ pad16 ++ pad8
  obtain ⟨hl40, hb40_0, hb40_8, hb40_16, hb40_32⟩ := bs40_pad_words sPtr (BitVec.ofNat 64 sBs.length) hpad16 hpad8
  have hspe : (ptsToU64 (sretPtr + 8#64) .full r474.x27 ∗ ptsTo (sretPtr + 16#64) .full bs40) ∗ emp ⊢
      SignalProtocolErrorAnyOwn m.Block (sretPtr + 8#64) .full := by
    have hx27_eq : r474.x27 = speTagBaseWord + BitVec.ofNat 64 20 := by dsimp only [r474, speTagBaseWord]; decide
    rw [sepConj_emp, hx27_eq, show sretPtr + 16#64 = (sretPtr + 8#64) + 8#64 by bv_omega]
    exact spe_copy_tag_own m.Block (sretPtr + 8#64) 20 (by bv_omega) (by decide) hl40
  exact Reaches.mono_pre (by rw [← hb40_16, ← hb40_32]; dsimp only [OptOtrSlotOwn, ptsToU128, ptsToU64]; sep_cancel)
    (encrypt_cleanup_err (m := m) (rb := r474) (pa := pa) (sa := sa) (ptPtr := ptPtr) (ptLen := ptLen)
      (remotePtr := remotePtr) (localPtr := localPtr) (sessPtr := sessPtr) (idPtr := idPtr) (futPtr := futPtr0) (futVt := futVt0)
      (wakerVt := wakerVt) (w280 := (rb0.sp - 3040#64) + 0x128#64) (sdCur := sdCur) (otrOpt := some otr) (bs40 := bs40)
      (SpeHeap := emp) (Frame := ptsTo sPtr .discarded sBs ∗ Frame) hpl hctx hrt hm hsp0 hf_le hrem hsret_al hsret_248 hl40
      rfl rfl rfl rfl hb40_0.symm hb40_8.symm (by dsimp only [SimdCsEq, r474]; exact hsimd) hspe (Entails.trans (by sep_cancel) hwand))

set_option maxHeartbeats 400000 in
private theorem encrypt_unack_some_none_err_arm {rb0 rb : MachineRegs} {rem pa' sa' paOrig saOrig : Nat}
    {sretPtr ptPtr ptLen remotePtr localPtr sessPtr idPtr nextPtr futPtr0 futVt0 wakerVt : BitVec 64}
    {dqPt dqR dqL dqFs dqTape : Dfrac} {entries : FsPath → Option FsEntry} {ptext rName lName : List (BitVec 8)} {rDev lDev : BitVec 8}
    {chIdOwn chIdPeers chSess : DirChanges} {tape : List (BitVec 8)} {sd : ProtoSessionData}
    {otr : OutgoingTripleRatchet (List (BitVec 8))} {remoteIk : IdentityKey} {err : SignalProtocolError}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3040 ≤ rb0.sp.toNat) (hrem : 256 + m.mallocStackNeed + m.freeStackNeed + sops.pollStack ≤ rem)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_248 : sretPtr.toNat + 248 ≤ 2 ^ 64)
    (hpa' : 5430000 + sops.sessPollPhys + 2 * sops.pollPhys ≤ pa') (hsa' : 320 + sops.sessPollSlots + 2 * sops.pollSlots ≤ sa')
    (hpa_orig : paOrig ≤ pa' - (5430000 + sops.sessPollPhys + 2 * sops.pollPhys)) (hsa_orig : saOrig ≤ sa' - (320 + sops.sessPollSlots + 2 * sops.pollSlots))
    (hsp : rb.sp = rb0.sp - 3040#64) (hx19 : rb.x19 = sretPtr) (hx20 : rb.x20 = (rb0.sp - 3040#64) + 0x58#64)
    (hx25 : rb.x25 = (rb0.sp - 3040#64) + 0x580#64) (hx26 : rb.x26 = (rb0.sp - 3040#64) + 0x9d0#64)
    (hx28 : rb.x28 = (rb0.sp - 3040#64) + 0x4a0#64) (hx29 : rb.x29 = (rb0.sp - 3040#64) + 0xb80#64) (hsimd : SimdCsEq rb0 rb)
    (hwand : EncryptEvalHwand m paOrig saOrig sretPtr ptPtr remotePtr localPtr sessPtr idPtr dqPt dqR dqL dqFs dqTape entries ptext rName lName rDev lDev Frame Out .err) :
    let spF := rb0.sp - 3040#64
    Reaches onExit (pl.atomAddr encryptAtom.id + 0x3a8#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 248 ∗ ptsToUninit spF 0x38 ∗
        ptsToU64 (spF + 0x38#64) .full (spF + 0x288#64) ∗ ptsToU64 (spF + 0x40#64) .full (spF + 0x350#64) ∗
        ptsToU64 (spF + 0x48#64) .full (spF + 0xc0#64) ∗ ptsToU64 (spF + 0x50#64) .full (spF + 0x128#64) ∗
        EncryptLocals pl spF ptPtr ptLen remotePtr localPtr sessPtr idPtr ∗ RustVecVecU8Own m.Block (spF + 0x110#64) .full [] ∗
        SessionStructureOwn m.Block (spF + 0x128#64) .full (pops.otrSessionAfter sd) ∗ ptsToU64 (spF + 0x280#64) .full (spF + 0x128#64) ∗
        (SignalMessageResultOwn m.Block (spF + 0x580#64) .full (.error err) ∗ OutgoingTripleRatchetOwn m.Block (spF + 0x288#64) .full otr) ∗
        IdentityKeyAt (spF + 0x350#64) .full remoteIk ∗ ptsToUninit (spF + 0x370#64) 248 ∗
        EncryptPollSlots spF 1#8 futPtr0 futVt0 wakerVt ∗ ptsToUninit (spF + 0x4a0#64) 216 ∗ ptsToUninit (spF + 0x578#64) 8 ∗
        ptsToUninit (spF + 0x5f8#64) 0x588 ∗ SavedRegs96 (spF + 0xb80#64) rb0 ∗
        ptsTo ptPtr dqPt ptext ∗ CliAddressOwn m.Block remotePtr dqR rName rDev ∗ CliAddressOwn m.Block localPtr dqL lName lDev ∗
        StoresDirSep m idPtr sessPtr chIdOwn chIdPeers chSess ∗
        CoinsState pl dqTape (spqrSendNextPtrAfter F K nextPtr otr.pqrState tape) (spqrSendTapeAfter F K otr.pqrState tape) ∗
        CliHwStorageInv pl ∗ fsEntries dqFs entries ∗ m.Heap pa' sa' ∗ Frame)
      (EncryptExitPost rb0 rem Out) := by
  have hcode := ctx_encrypt_code hctx; have _ := hcode; intro spF
  have hr : rb = { rb with sp := spF, x19 := sretPtr, x20 := spF + 0x58#64, x25 := spF + 0x580#64, x26 := spF + 0x9d0#64, x28 := spF + 0x4a0#64, x29 := spF + 0xb80#64 } := by
    cases rb; simp_all only [spF]
  rw [hr]; unfold EncryptExitPost; dsimp only [SignalMessageResultOwn]; sym_open_inv as ⟨tail64, _, hl64⟩
  refine reaches_apply_sub (Entails.trans speOwn_to_any (relocHead_speAny m.Block (spF + 0x588#64) (sretPtr + 8#64) (by bv_omega)))
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨wSpe, bs40, _, hl40⟩
  refine reaches_apply_sub (split_ptsTo_40_off8 (spF + 0x588#64) hl40) (by sep_frame; exact Entails.rfl) ?_
  split_seg (spF + 0x5f8#64) [0x3d8, 16, 8, 192, 0x58, 16, 8, 0x68]
  dsimp only [spF]; sym_steps to 0x474
  f_u64 ((rb0.sp - 3040#64) + 0x38#64); f_u64 ((rb0.sp - 3040#64) + 0x40#64); f_u64 ((rb0.sp - 3040#64) + 0x48#64)
  merge_seg (rb0.sp - 3040#64) [0x38, 8, 8, 8]
  f_id32 ((rb0.sp - 3040#64) + 0x350#64) remoteIk; merge_seg ((rb0.sp - 3040#64) + 0x350#64) [32, 248]
  f_u64 ((rb0.sp - 3040#64) + 0x580#64); f_u64 ((rb0.sp - 3040#64) + 0x588#64); f_u64 ((rb0.sp - 3040#64) + 0x590#64)
  f_u64 ((rb0.sp - 3040#64) + 0x598#64); f_u128 ((rb0.sp - 3040#64) + 0x5a0#64); f_u64 ((rb0.sp - 3040#64) + 0x5b0#64)
  f_pts ((rb0.sp - 3040#64) + 0x5b8#64) 64 hl64; f_u128 ((rb0.sp - 3040#64) + 0xb00#64); f_u64 ((rb0.sp - 3040#64) + 0xb10#64)
  merge_seg ((rb0.sp - 3040#64) + 0x578#64) [8, 8, 8, 8, 8, 16, 8, 64, 0x3d8]
  merge_seg ((rb0.sp - 3040#64) + 0xaa8#64) [0x58, 16, 8, 0x68]; sym_bind_regs r474
  exact Reaches.mono_pre (by dsimp only [OptOtrSlotOwn, ptsToU128, ptsToU64]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_cancel)
    (encrypt_cleanup_err (m := m) (rb0 := rb0) (rb := r474) (rem := rem) (pa := pa') (sa := sa') (sretPtr := sretPtr)
      (ptPtr := ptPtr) (ptLen := ptLen) (remotePtr := remotePtr) (localPtr := localPtr) (sessPtr := sessPtr) (idPtr := idPtr)
      (futPtr := futPtr0) (futVt := futVt0) (wakerVt := wakerVt) (w280 := (rb0.sp - 3040#64) + 0x128#64)
      (sdCur := pops.otrSessionAfter sd) (otrOpt := some otr) (bs40 := bs40)
      (SpeHeap := (ptsToU64 (sretPtr + 8#64) .full wSpe ∗ ptsTo (sretPtr + 16#64) .full bs40) -∗ SignalProtocolErrorAnyOwn m.Block (sretPtr + 8#64) .full)
      (Frame := ptsTo ptPtr dqPt ptext ∗ CliAddressOwn m.Block remotePtr dqR rName rDev ∗ CliAddressOwn m.Block localPtr dqL lName lDev ∗
        StoresDirSep m idPtr sessPtr chIdOwn chIdPeers chSess ∗
        CoinsState pl dqTape (spqrSendNextPtrAfter F K nextPtr otr.pqrState tape) (spqrSendTapeAfter F K otr.pqrState tape) ∗
        CliHwStorageInv pl ∗ fsEntries dqFs entries ∗ Frame) (Out := Out)
      hpl hctx hs.runtimeCtx hm hsp0 hf_le (by omega) hsret_al hsret_248 hl40 rfl rfl rfl rfl rfl rfl
      (by dsimp only [SimdCsEq, r474]; exact hsimd) (by rw [show r474.x27 = wSpe from rfl]; exact sepImp_mp_swap _ _)
      (Entails.trans (by dsimp only [StoresDirSep]; sep_perm) (hwand pa' sa' chIdOwn chIdPeers chSess (spqrSendNextPtrAfter F K nextPtr otr.pqrState tape) (spqrSendTapeAfter F K otr.pqrState tape) (by omega) (by omega))))

set_option maxHeartbeats 400000 in
private theorem encrypt_unack_some_none_ok_arm {rb0 rb : MachineRegs} {rem pa' sa' paOrig saOrig : Nat}
    {sretPtr ptPtr ptLen remotePtr localPtr sessPtr idPtr nextPtr futPtr0 futVt0 wakerVt : BitVec 64}
    {dqPt dqR dqL dqFs dqTape : Dfrac} {entries : FsPath → Option FsEntry} {ptext rName lName : List (BitVec 8)} {rDev lDev : BitVec 8}
    {chIdOwn chIdPeers chSess : DirChanges} {tape : List (BitVec 8)} {sd : ProtoSessionData}
    {otr otr' : OutgoingTripleRatchet (List (BitVec 8))} {sm : SignalMessage} {remoteIk : IdentityKey}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hproto : CliExtProtocol onExit pl ctx m F K pops abortPre) (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3040 ≤ rb0.sp.toNat) (hrem : 256 + m.mallocStackNeed + m.freeStackNeed + sops.pollStack ≤ rem)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_248 : sretPtr.toNat + 248 ≤ 2 ^ 64)
    (hrem_ne : remotePtr ≠ 0#64) (hrem_al : remotePtr.toNat % 8 = 0) (hid_80 : idPtr.toNat + 80 ≤ 2 ^ 64)
    (hrName_le : rName.length ≤ 8180) (hval_id : DirValidRead entries identitiesDirBytes chIdPeers rName)
    (hch_peers : chIdPeers.length ≤ 64) (hch_sess : chSess.length ≤ 64) (hser_bnd : sops.sessSerBounded [] (some (applyOtrProto otr' sd)))
    (hpa' : 5430000 + sops.sessPollPhys + 2 * sops.pollPhys ≤ pa') (hsa' : 320 + sops.sessPollSlots + 2 * sops.pollSlots ≤ sa')
    (hpa_orig : paOrig ≤ pa' - (5430000 + sops.sessPollPhys + 2 * sops.pollPhys)) (hsa_orig : saOrig ≤ sa' - (320 + sops.sessPollSlots + 2 * sops.pollSlots))
    (hsp : rb.sp = rb0.sp - 3040#64) (hx19 : rb.x19 = sretPtr) (hx20 : rb.x20 = (rb0.sp - 3040#64) + 0x58#64)
    (hx25 : rb.x25 = (rb0.sp - 3040#64) + 0x580#64) (hx26 : rb.x26 = (rb0.sp - 3040#64) + 0x9d0#64)
    (hx28 : rb.x28 = (rb0.sp - 3040#64) + 0x4a0#64) (hx29 : rb.x29 = (rb0.sp - 3040#64) + 0xb80#64) (hsimd : SimdCsEq rb0 rb)
    (hwand : EncryptEvalHwand m paOrig saOrig sretPtr ptPtr remotePtr localPtr sessPtr idPtr dqPt dqR dqL dqFs dqTape entries ptext rName lName rDev lDev Frame Out
      (ratchetEncFinish sops entries rName rDev chIdOwn chIdPeers chSess [] sd (.signal sm sm.addresses) remoteIk otr')) :
    let spF := rb0.sp - 3040#64
    Reaches onExit (pl.atomAddr encryptAtom.id + 0x3a8#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 248 ∗ ptsToUninit spF 0x38 ∗
        ptsToU64 (spF + 0x38#64) .full (spF + 0x288#64) ∗ ptsToU64 (spF + 0x40#64) .full (spF + 0x350#64) ∗
        ptsToU64 (spF + 0x48#64) .full (spF + 0xc0#64) ∗ ptsToU64 (spF + 0x50#64) .full (spF + 0x128#64) ∗
        EncryptLocals pl spF ptPtr ptLen remotePtr localPtr sessPtr idPtr ∗ RustVecVecU8Own m.Block (spF + 0x110#64) .full [] ∗
        SessionStructureOwn m.Block (spF + 0x128#64) .full (pops.otrSessionAfter sd) ∗ ptsToU64 (spF + 0x280#64) .full (spF + 0x128#64) ∗
        (SignalMessageResultOwn m.Block (spF + 0x580#64) .full (.ok (sm, sm.addresses)) ∗ OutgoingTripleRatchetOwn m.Block (spF + 0x288#64) .full otr') ∗
        IdentityKeyAt (spF + 0x350#64) .full remoteIk ∗ ptsToUninit (spF + 0x370#64) 248 ∗
        EncryptPollSlots spF 1#8 futPtr0 futVt0 wakerVt ∗ ptsToUninit (spF + 0x4a0#64) 216 ∗ ptsToUninit (spF + 0x578#64) 8 ∗
        ptsToUninit (spF + 0x5f8#64) 0x588 ∗ SavedRegs96 (spF + 0xb80#64) rb0 ∗
        ptsTo ptPtr dqPt ptext ∗ CliAddressOwn m.Block remotePtr dqR rName rDev ∗ CliAddressOwn m.Block localPtr dqL lName lDev ∗
        StoresDirSep m idPtr sessPtr chIdOwn chIdPeers chSess ∗
        CoinsState pl dqTape (spqrSendNextPtrAfter F K nextPtr otr.pqrState tape) (spqrSendTapeAfter F K otr.pqrState tape) ∗
        CliHwStorageInv pl ∗ fsEntries dqFs entries ∗ m.Heap pa' sa' ∗ Frame)
      (EncryptExitPost rb0 rem Out) := by
  have hcode := ctx_encrypt_code hctx; have _ := hcode; intro spF
  have hr : rb = { rb with sp := spF, x19 := sretPtr, x20 := spF + 0x58#64, x25 := spF + 0x580#64, x26 := spF + 0x9d0#64, x28 := spF + 0x4a0#64, x29 := spF + 0xb80#64 } := by
    cases rb; simp_all only [spF]
  rw [hr]; dsimp only [SignalMessageResultOwn]
  refine reaches_apply_sub (relocHead_signalMessage m.Block sm sm.addresses (spF + 0x580#64) (spF + 0x378#64) (by dsimp only [spF]; bv_omega)) (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨w0, bs112, hw0, hl112⟩; have hw0_ne := isVecCapWord_add_one_ne_zero hw0
  refine reaches_apply_sub (Entails.of_eq (split_ptsTo_112 (spF + 0x588#64) hl112)) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub (Entails.of_eq (split_ptsTo_48_hdr (spF + 0x588#64) (bs := bs112.take 48) (by rw [List.length_take, hl112]; decide))) (by sep_frame; exact Entails.rfl) ?_
  split_seg (spF + 0x370#64) [8, 8, 8, 8, 8, 16, 8, 32, 32, 120]
  split_seg (spF + 0x5f8#64) [0x508, 16, 8, 0x68]
  refine reaches_materialize_uninit (spF + 0x3f0#64) 120 (by sep_frame; exact Entails.rfl) fun tail120 htail120 => ?_
  dsimp only [spF]; sym_steps to 0x3d0; sym_branch hcmn
  · exact False.elim (hw0_ne (beq_iff_eq.mp hcmn))
  · sym_steps to 0xa8c
    refine reaches_apply_sub (Entails.of_eq (ptsToU128_pair_eq ((rb0.sp - 3040#64) + 0x3b0#64) _ _).symm) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl)
      (reaches_apply_sub (Entails.of_eq (ptsToU128_pair_eq ((rb0.sp - 3040#64) + 0x3d0#64) _ _).symm) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_)
    have hdst48 := (split_ptsTo_48_hdr ((rb0.sp - 3040#64) + 0x380#64) (bs := bs112.take 48) (by rw [List.length_take, hl112]; decide)).symm
    have hdst112 := (split_ptsTo_112 ((rb0.sp - 3040#64) + 0x380#64) hl112).symm
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hdst48 hdst112
    refine reaches_apply_sub (Entails.of_eq hdst48) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl)
      (reaches_apply_sub (Entails.of_eq hdst112) (by sep_frame; exact Entails.rfl) ?_)
    have hcm_pack : (ptsToU64 ((rb0.sp - 3040#64) + 0x370#64) .full (-9223372036854775808#64) ∗
        (ptsToU64 ((rb0.sp - 3040#64) + 0x378#64) .full w0 ∗ ptsTo ((rb0.sp - 3040#64) + 0x380#64) .full bs112) ∗
        ((ptsToU64 ((rb0.sp - 3040#64) + 0x378#64) .full w0 ∗ ptsTo ((rb0.sp - 3040#64) + 0x380#64) .full bs112) -∗ SignalMessageOwn m.Block ((rb0.sp - 3040#64) + 0x378#64) .full sm sm.addresses) ∗
        ptsTo ((rb0.sp - 3040#64) + 0x3f0#64) .full tail120) ⊢ CiphertextMessageOwn m.Block ((rb0.sp - 3040#64) + 0x370#64) .full (.signal sm sm.addresses) := by
      dsimp only [CiphertextMessageOwn]; refine Entails.trans ?_ (sepExists_intro _ tail120)
      rw [pure_eq_emp ⟨by bv_omega, htail120⟩, emp_sepConj, add_off _ 0x370#64 8#64 0x378#64, add_off _ 0x370#64 0x80#64 0x3f0#64]
      rw [show (-9223372036854775808#64 : BitVec 64) = speTagBaseWord by dsimp only [speTagBaseWord]; decide]
      refine sepConj_mono_right _ ?_; rw [← sepConj_assoc]; exact sepConj_mono_left _ (sepImp_mp_swap _ _)
    refine reaches_apply_sub hcm_pack (by simp only [sepConj_assoc]; sep_frame; exact Entails.rfl) ?_
    have hsrc48 := (split_ptsTo_48_hdr ((rb0.sp - 3040#64) + 0x588#64) (bs := bs112.take 48) (by rw [List.length_take, hl112]; decide)).symm
    have hsrc112 := (split_ptsTo_112 ((rb0.sp - 3040#64) + 0x588#64) hl112).symm
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hsrc48 hsrc112
    refine reaches_apply_sub (Entails.of_eq hsrc48) (by sep_frame; exact Entails.rfl) (reaches_apply_sub (Entails.of_eq hsrc112) (by sep_frame; exact Entails.rfl) ?_)
    f_u64 ((rb0.sp - 3040#64) + 0x580#64); f_pts ((rb0.sp - 3040#64) + 0x588#64) 112 hl112
    f_u128 ((rb0.sp - 3040#64) + 0xb00#64); f_u64 ((rb0.sp - 3040#64) + 0xb10#64)
    merge_seg ((rb0.sp - 3040#64) + 0x580#64) [8, 112, 0x508, 16, 8, 0x68]
    refine reaches_apply_sub (cliAddressOwn_as_ref m.Block remotePtr dqR rName rDev) (by sep_frame; exact Entails.rfl) ?_
    sym_bind_regs rA8c
    exact Reaches.mono_pre (by dsimp only [EncryptFinishCore, StoresDirSep]; sep_cancel)
      (encrypt_trust_and_finish (m := m) (rb0 := rb0) (rb := rA8c) (rem := rem) (pa0 := pa') (sa0 := sa') (paOrig := paOrig) (saOrig := saOrig)
        (sretPtr := sretPtr) (ptPtr := ptPtr) (ptLen := ptLen) (remotePtr := remotePtr) (localPtr := localPtr) (sessPtr := sessPtr) (idPtr := idPtr)
        (futPtr0 := futPtr0) (futVt0 := futVt0) (wakerVt := wakerVt) (sd := sd) (otr' := otr') (remoteIk := remoteIk) (cm := .signal sm sm.addresses)
        (Frame := (CliAddressRef m.Block remotePtr dqR rName rDev -∗ CliAddressOwn m.Block remotePtr dqR rName rDev) ∗
          ptsTo ptPtr dqPt ptext ∗ CliAddressOwn m.Block localPtr dqL lName lDev ∗
          CoinsState pl dqTape (spqrSendNextPtrAfter F K nextPtr otr.pqrState tape) (spqrSendTapeAfter F K otr.pqrState tape) ∗ CliHwStorageInv pl ∗ Frame) (Out := Out)
        hpl hctx hm hproto hs hsp0 hf_le hrem hsret_al hsret_248 hrem_ne hrem_al hid_80 hrName_le hval_id hch_peers hch_sess hser_bnd
        hpa' hsa' hpa_orig hsa_orig rfl rfl rfl rfl rfl rfl (by dsimp only [SimdCsEq, rA8c]; exact hsimd)
        (by cases hfin : ratchetEncFinish sops entries rName rDev chIdOwn chIdPeers chSess [] sd (.signal sm sm.addresses) remoteIk otr' with
            | panic => rw [hfin] at hwand; exact hwand
            | err => rw [hfin] at hwand; intro pa2 sa2 c1 c2 c3 hpa2 hsa2; exact rejoin_finish_hwand (by simpa only [sepConj_assoc] using hwand pa2 sa2 c1 c2 c3 (spqrSendNextPtrAfter F K nextPtr otr.pqrState tape) (spqrSendTapeAfter F K otr.pqrState tape) hpa2 hsa2)
            | ok val => rcases val with ⟨cmOut, c1, c2, c3⟩; rw [hfin] at hwand; intro pa2 sa2 hpa2 hsa2; exact rejoin_finish_hwand (by simpa only [sepConj_assoc] using hwand pa2 sa2 (spqrSendNextPtrAfter F K nextPtr otr.pqrState tape) (spqrSendTapeAfter F K otr.pqrState tape) hpa2 hsa2)))

set_option maxHeartbeats 400000 in
theorem encrypt_unack_some_none_branch {rb0 rb : MachineRegs} {rem pa sa paOrig saOrig : Nat}
    {sretPtr ptPtr remotePtr localPtr sessPtr idPtr nextPtr futPtr0 futVt0 wakerVt : BitVec 64}
    {dqPt dqR dqL dqFs dqTape : Dfrac} {entries : FsPath → Option FsEntry} {ptext rName lName : List (BitVec 8)} {rDev lDev : BitVec 8}
    {chIdOwn chIdPeers chSess : DirChanges} {tape : List (BitVec 8)} {sd : ProtoSessionData} {otr : OutgoingTripleRatchet (List (BitVec 8))} {remoteIk : IdentityKey}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hproto : CliExtProtocol onExit pl ctx m F K pops abortPre) (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3040 ≤ rb0.sp.toNat) (hrem : 256 + m.mallocStackNeed + m.freeStackNeed + sops.pollStack + sops.otrStack ≤ rem)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_248 : sretPtr.toNat + 248 ≤ 2 ^ 64) (hrem_ne : remotePtr ≠ 0#64) (hrem_al : remotePtr.toNat % 8 = 0)
    (hid_80 : idPtr.toNat + 80 ≤ 2 ^ 64) (hpt_lt : ptext.length < 2 ^ 30) (hpqr_le : otr.pqrState.length ≤ 300000)
    (hrName_le : rName.length ≤ 8180) (hval_id : DirValidRead entries identitiesDirBytes chIdPeers rName)
    (hch_peers : chIdPeers.length ≤ 64) (hch_sess : chSess.length ≤ 64)
    (hser_bnd : ∀ sm otr', sops.otrEncryptEval F K otr ptext none (coinsTapePad tape) = .ok (sm, otr') → sops.sessSerBounded [] (some (applyOtrProto otr' sd)))
    (hsendPre : sops.otrSendPre otr ptext none (coinsTapePad tape))
    (hpan_dom : sops.otrPqrValid otr.pqrState ∧ (otr.senderChainKey.index = BitVec.allOnes 32 → sendPanicsB (spqrDeps F K) (spqrHkdfWith F) otr.pqrState (coinsTapePad tape) = true ∨ ((spqrV1 F K).send otr.pqrState (coinsTapePad tape)).isSome = true) ∧ (pops.allowSampleNttExcuse ∨ sops.spqrSendTerminates otr.pqrState (coinsTapePad tape)))
    (hpa : 5430000 + sops.sessPollPhys + 2 * sops.pollPhys + sops.otrPhys ptext.length ≤ pa) (hsa : 320 + sops.sessPollSlots + 2 * sops.pollSlots + sops.otrSlots ptext.length ≤ sa)
    (hpa_orig : paOrig ≤ pa - (5430000 + sops.sessPollPhys + 2 * sops.pollPhys + sops.otrPhys ptext.length)) (hsa_orig : saOrig ≤ sa - (320 + sops.sessPollSlots + 2 * sops.pollSlots + sops.otrSlots ptext.length))
    (hsp : rb.sp = rb0.sp - 3040#64) (hx19 : rb.x19 = sretPtr) (hx20 : rb.x20 = (rb0.sp - 3040#64) + 0x58#64)
    (hx23 : rb.x23 = (rb0.sp - 3040#64) + 0x58#64) (hx25 : rb.x25 = (rb0.sp - 3040#64) + 0x580#64)
    (hx26 : rb.x26 = (rb0.sp - 3040#64) + 0x9d0#64) (hx27 : rb.x27 = (rb0.sp - 3040#64) + 0xc0#64)
    (hx28 : rb.x28 = (rb0.sp - 3040#64) + 0x4a0#64) (hx29 : rb.x29 = (rb0.sp - 3040#64) + 0xb80#64) (hsimd : SimdCsEq rb0 rb)
    (hwand : (otr.senderChainKey.index == BitVec.allOnes 32 || sendPanicsB (spqrDeps F K) (spqrHkdfWith F) otr.pqrState (coinsTapePad tape)) = false →
      EncryptEvalHwand m paOrig saOrig sretPtr ptPtr remotePtr localPtr sessPtr idPtr dqPt dqR dqL dqFs dqTape entries ptext rName lName rDev lDev Frame Out
      (if otr.senderChainKey.index == BitVec.allOnes 32 || sendPanicsB (spqrDeps F K) (spqrHkdfWith F) otr.pqrState (coinsTapePad tape) then .panic
       else match sops.otrEncryptEval F K otr ptext none (coinsTapePad tape) with | .error _ => .err | .ok (sm, otr') => ratchetEncFinish sops entries rName rDev chIdOwn chIdPeers chSess [] sd (.signal sm sm.addresses) remoteIk otr')) :
    let spF := rb0.sp - 3040#64
    let isPan := otr.senderChainKey.index == BitVec.allOnes 32 || sendPanicsB (spqrDeps F K) (spqrHkdfWith F) otr.pqrState (coinsTapePad tape)
    Reaches onExit (pl.atomAddr encryptAtom.id + 0x34c#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 248 ∗ ptsToUninit spF 0x50 ∗
        ptsToU64 (spF + 0x50#64) .full (spF + 0x128#64) ∗ EncryptLocals pl spF ptPtr (BitVec.ofNat 64 ptext.length) remotePtr localPtr sessPtr idPtr ∗
        RustVecVecU8Own m.Block (spF + 0x110#64) .full [] ∗ SessionStructureOwn m.Block (spF + 0x128#64) .full (pops.otrSessionAfter sd) ∗
        ptsToU64 (spF + 0x280#64) .full (spF + 0x128#64) ∗ OutgoingTripleRatchetOwn m.Block (spF + 0x288#64) .full otr ∗
        IdentityKeyAt (spF + 0x350#64) .full remoteIk ∗ ptsToUninit (spF + 0x370#64) 248 ∗
        EncryptPollSlots spF 1#8 futPtr0 futVt0 wakerVt ∗ ptsToUninit (spF + 0x4a0#64) 216 ∗ ptsToUninit (spF + 0x578#64) 8 ∗
        UnackItemsResultOwn (spF + 0x580#64) (some none) ∗ ptsToUninit (spF + 0x5d8#64) 0x5a8 ∗
        SavedRegs96 (spF + 0xb80#64) rb0 ∗ ptsTo ptPtr dqPt ptext ∗
        CliAddressOwn m.Block remotePtr dqR rName rDev ∗ CliAddressOwn m.Block localPtr dqL lName lDev ∗
        StoresDirSep m idPtr sessPtr chIdOwn chIdPeers chSess ∗
        CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗ m.Heap pa sa ∗
        (if isPan then abortPre else fsEntries dqFs entries) ∗ Frame)
      (EncryptExitPost rb0 rem Out) := by
  have hcode := ctx_encrypt_code hctx; have hven := hpl.no_veneers encryptAtom.id 0x3a4; have _ := hcode; have _ := hven; intro spF isPan
  dsimp only [UnackItemsResultOwn]; sym_open_inv as ⟨tail84, _, htail84⟩
  refine reaches_apply_sub (split_tail84_unack (spF + 0x580#64) htail84) (by sep_frame; exact Entails.rfl) ?_
  split_seg spF [0x38, 8, 16]; split_seg (spF + 0x5d8#64) [0x298, 32, 4, 0x2ec]
  have hr : rb = { rb with sp := spF, x19 := sretPtr, x20 := spF + 0x58#64, x23 := spF + 0x58#64, x25 := spF + 0x580#64, x26 := spF + 0x9d0#64, x27 := spF + 0xc0#64, x28 := spF + 0x4a0#64, x29 := spF + 0xb80#64 } := by
    cases rb; simp_all only [spF]
  rw [hr]; dsimp only [EncryptLocals, spF]; sym_steps
  refine reaches_step_bl_otr 0x3a4 (pl.atomAddr encryptAtom.id + 0x3a8#64) (Or.inl rfl) hcode hven ?_; sym_bind_regs rCall
  refine reaches_apply_sub (Entails.of_eq (ptsToU64_pair_eq ((rb0.sp - 3040#64) + 0x40#64) _ _).symm) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  f_u32 ((rb0.sp - 3040#64) + 0x580#64); f_u32 ((rb0.sp - 3040#64) + 0x584#64); f_u64 ((rb0.sp - 3040#64) + 0x588#64); f_u64 ((rb0.sp - 3040#64) + 0x590#64)
  f_u32 ((rb0.sp - 3040#64) + 0x598#64); f_u128 ((rb0.sp - 3040#64) + 0x59c#64); f_u128 ((rb0.sp - 3040#64) + 0x5ac#64); f_u32 ((rb0.sp - 3040#64) + 0x5bc#64)
  have htail24 : (tail84.drop 60).length = 24 := by simp [htail84]
  f_pts ((rb0.sp - 3040#64) + 0x5c0#64) 24 htail24; f_pts ((rb0.sp - 3040#64) + 0x870#64) 32 rfl; f_u32 ((rb0.sp - 3040#64) + 0x890#64)
  merge_seg ((rb0.sp - 3040#64) + 0x580#64) [4, 4, 8, 8, 4, 16, 16, 4, 24, 0x298, 32, 4, 0x2ec]
  split_seg ((rb0.sp - 3040#64) + 0x580#64) [120, 0x588]
  have hpan_sp := otr_panic_or_ok_split (sops := sops) (tape := tape) ⟨hpan_dom.1, hpan_dom.2.1⟩; let spF0 := rb0.sp - 3040#64
  have hsimd_c : SimdCsEq rb0 rCall := by dsimp only [SimdCsEq, rCall]; exact hsimd
  have hsp_al : rCall.sp.toNat % 16 = 0 := by change (rb0.sp - 3040#64).toNat % 16 = 0; clear * - hsp0 hf_le; bv_omega
  have h580_al : (spF0 + 0x580#64).toNat % 8 = 0 := by dsimp only [spF0]; clear * - hsp0 hf_le; bv_omega
  have h580_120 : (spF0 + 0x580#64).toNat + 120 ≤ 2 ^ 64 := by dsimp only [spF0]; clear * - hf_le; bv_omega
  have h288_al : (spF0 + 0x288#64).toNat % 8 = 0 := by dsimp only [spF0]; clear * - hsp0 hf_le; bv_omega
  have h288_200 : (spF0 + 0x288#64).toNat + 200 ≤ 2 ^ 64 := by dsimp only [spF0]; clear * - hf_le; bv_omega
  refine Reaches.mono_pre ?_ (reaches_otr_encrypt_at_entry (m := m) (rb := rCall) (cap := rem) (pa := pa) (sa := sa)
    (sretPtr := spF0 + 0x580#64) (selfPtr := spF0 + 0x288#64) (ptPtr := ptPtr) (localAddrOptPtr := 0#64) (remoteAddrPtr := remotePtr)
    (nextPtr := nextPtr) (dqPt := dqPt) (dqTape := dqTape) (addrOwn := emp) (PostOnly := fsEntries dqFs entries) (serializedAddrs := none) (isPanic := isPan)
    (Frame := ptsToUninit sretPtr 248 ∗ ptsToUninit spF0 0x38 ∗ ptsToU64 (spF0 + 0x38#64) .full (spF0 + 0x288#64) ∗
      ptsToU64 (spF0 + 0x40#64) .full (spF0 + 0x350#64) ∗ ptsToU64 (spF0 + 0x48#64) .full (spF0 + 0xc0#64) ∗ ptsToU64 (spF0 + 0x50#64) .full (spF0 + 0x128#64) ∗
      EncryptLocals pl spF0 ptPtr (BitVec.ofNat 64 ptext.length) remotePtr localPtr sessPtr idPtr ∗ RustVecVecU8Own m.Block (spF0 + 0x110#64) .full [] ∗
      SessionStructureOwn m.Block (spF0 + 0x128#64) .full (pops.otrSessionAfter sd) ∗ ptsToU64 (spF0 + 0x280#64) .full (spF0 + 0x128#64) ∗
      IdentityKeyAt (spF0 + 0x350#64) .full remoteIk ∗ ptsToUninit (spF0 + 0x370#64) 248 ∗ EncryptPollSlots spF0 1#8 futPtr0 futVt0 wakerVt ∗
      ptsToUninit (spF0 + 0x4a0#64) 216 ∗ ptsToUninit (spF0 + 0x578#64) 8 ∗ ptsToUninit (spF0 + 0x5f8#64) 0x588 ∗ SavedRegs96 (spF0 + 0xb80#64) rb0 ∗
      CliAddressOwn m.Block remotePtr dqR rName rDev ∗ CliAddressOwn m.Block localPtr dqL lName lDev ∗ StoresDirSep m idPtr sessPtr chIdOwn chIdPeers chSess ∗ Frame)
    hproto hs hsp_al (by omega) rfl rfl rfl rfl rfl rfl h580_al h580_120 h288_al h288_200 hpt_lt hpqr_le (by omega) (by omega) (Or.inl ⟨rfl, rfl, rfl⟩) hsendPre hpan_dom.2.2
    (by rcases hpan_sp with ⟨hp1, hp2⟩ | ⟨hp1, hi_ne, hpf⟩
        · exact Or.inl ⟨hp1, hp2⟩
        · refine Or.inr ⟨hp1, hi_ne, hpf, fun rb' pa' sa' hcs hpa' hsa' => ?_⟩
          have hwand := hwand hp1; rw [hp1] at hwand; simp only [Bool.false_eq_true, ↓reduceIte] at hwand
          rw [show rCall.x30 = pl.atomAddr encryptAtom.id + 0x3a8#64 from rfl, show rCall.sp = spF0 from rfl]
          cases hotr : sops.otrEncryptEval F K otr ptext none (coinsTapePad tape) with
          | error err =>
            rw [hotr] at hwand
            exact Reaches.mono_pre (by dsimp only [spF0]; simp only [emp_sepConj]; sep_cancel)
              (encrypt_unack_some_none_err_arm (rb := rb') (pa' := pa') (sa' := sa') (paOrig := paOrig) (saOrig := saOrig) (ptLen := BitVec.ofNat 64 ptext.length) (nextPtr := nextPtr) (futPtr0 := futPtr0) (futVt0 := futVt0) (wakerVt := wakerVt) (Frame := Frame)
                hpl hctx hm hs hsp0 hf_le (by omega) hsret_al hsret_248 (by omega) (by omega) (by omega) (by omega) hcs.sp_eq hcs.x19_eq hcs.x20_eq hcs.x25_eq hcs.x26_eq hcs.x28_eq hcs.x29_eq (simdCsEq_step hsimd_c hcs) hwand)
          | ok pair =>
            rcases pair with ⟨sm, otr'⟩; rw [hotr] at hwand
            exact Reaches.mono_pre (by dsimp only [spF0]; simp only [emp_sepConj]; sep_cancel)
              (encrypt_unack_some_none_ok_arm (rb := rb') (pa' := pa') (sa' := sa') (paOrig := paOrig) (saOrig := saOrig) (ptLen := BitVec.ofNat 64 ptext.length) (nextPtr := nextPtr) (futPtr0 := futPtr0) (futVt0 := futVt0) (wakerVt := wakerVt) (Frame := Frame)
                hpl hctx hm hproto hs hsp0 hf_le (by omega) hsret_al hsret_248 hrem_ne hrem_al hid_80 hrName_le hval_id hch_peers hch_sess (hser_bnd sm otr' hotr)
                (by omega) (by omega) (by omega) (by omega) hcs.sp_eq hcs.x19_eq hcs.x20_eq hcs.x25_eq hcs.x26_eq hcs.x28_eq hcs.x29_eq (simdCsEq_step hsimd_c hcs) hwand)))
  rw [show rCall.sp = spF0 from rfl]; dsimp only [EncryptLocals, spF0, isPan]; simp only [emp_sepConj]; sep_cancel

/-! ## 4. PreKey Prep (`+0x34c..+0x8cc`) -/

private theorem split_u64_zero_u32_pair (p : BitVec 64) : ptsToU64 p .full 0#64 = (ptsToU32 p .full 0#32 ∗ ptsToU32 (p + 4#64) .full 0#32) := by
  dsimp only [ptsToU64, ptsToU32]; have h := ptsTo_append (addr := p) (dq := .full) (bs1 := leBytes32 0#32) (bs2 := leBytes32 0#32) (by decide)
  rw [show (leBytes32 0#32).length = 4 from rfl, show leBytes32 0#32 ++ leBytes32 0#32 = leBytes64 0#64 from rfl] at h; exact h

private theorem tvSec_ult_bound {tvSec : BitVec 64} (h0 : 0 ≤ tvSec.toInt) (hlt : tvSec.toInt + 2592000 < 2 ^ 63) :
    tvSec.ult 0x7fffffffffd87300#64 = true ∧ TimespecVal.Ge ⟨tvSec, 0#32⟩ ⟨0#64, 0#32⟩ := by
  have h1 := tvSec.toInt_eq_toNat_cond; have h2 := tvSec.isLt; have htn : tvSec.toNat + 2592000 < 2 ^ 63 := by split at h1 <;> omega
  refine ⟨by rw [BitVec.ult_eq_decide, decide_eq_true_eq, show (0x7fffffffffd87300#64 : BitVec 64).toNat = 2 ^ 63 - 2592000 by decide]; omega, ?_⟩
  dsimp only [TimespecVal.Ge]; by_cases hz : tvSec = 0#64
  · exact Or.inr ⟨hz, Nat.zero_le _⟩
  · have hne : tvSec.toNat ≠ 0 := fun h => hz (BitVec.eq_of_toNat_eq h); exact Or.inl (by rw [BitVec.toInt_zero]; split at h1 <;> omega)

private theorem encryptLocals_borrow_f0_f8 (pl : LinkPlacement) (spF ptPtr ptLen remotePtr localPtr sessPtr idPtr : BitVec 64) :
    EncryptLocals pl spF ptPtr ptLen remotePtr localPtr sessPtr idPtr ⊢
      (ptsToU64 (spF + 0xf0#64) .full 0#64 ∗ ptsToU32 (spF + 0xf8#64) .full 0#32) ∗
      ((ptsToU64 (spF + 0xf0#64) .full 0#64 ∗ ptsToU32 (spF + 0xf8#64) .full 0#32) -∗ EncryptLocals pl spF ptPtr ptLen remotePtr localPtr sessPtr idPtr) := by
  let R : SepProp :=
    ptsToU64 (spF + 0x58#64) .full 0#64 ∗ ptsToU32 (spF + 0x60#64) .full 0#32 ∗ ptsToUninit (spF + 0x64#64) 4 ∗
    ptsToU64 (spF + 0x68#64) .full ptPtr ∗ ptsToU64 (spF + 0x70#64) .full ptLen ∗ ptsToU64 (spF + 0x78#64) .full remotePtr ∗
    ptsToU64 (spF + 0x80#64) .full localPtr ∗ ptsToU64 (spF + 0x88#64) .full sessPtr ∗ ptsToU64 (spF + 0x90#64) .full (pl.atomAddr sessionStoreVtAtom.id) ∗
    ptsToU64 (spF + 0x98#64) .full idPtr ∗ ptsToU64 (spF + 0xa0#64) .full (pl.atomAddr identityStoreVtAtom.id) ∗
    ptsToU64 (spF + 0xa8#64) .full (spF + 0xb6f#64) ∗ ptsToU64 (spF + 0xb0#64) .full ptPtr ∗ ptsToU64 (spF + 0xb8#64) .full ptLen ∗
    ptsToU64 (spF + 0xc0#64) .full remotePtr ∗ ptsToU64 (spF + 0xc8#64) .full localPtr ∗ ptsToU64 (spF + 0xd0#64) .full sessPtr ∗
    ptsToU64 (spF + 0xd8#64) .full (pl.atomAddr sessionStoreVtAtom.id) ∗ ptsToU64 (spF + 0xe0#64) .full idPtr ∗
    ptsToU64 (spF + 0xe8#64) .full (pl.atomAddr identityStoreVtAtom.id) ∗ ptsToUninit (spF + 0xfc#64) 4 ∗
    ptsToU64 (spF + 0x100#64) .full (spF + 0xb6f#64) ∗ ptsToU64 (spF + 0x108#64) .full remotePtr
  exact Entails.trans (by dsimp only [EncryptLocals, R]; sep_perm : EncryptLocals pl spF ptPtr ptLen remotePtr localPtr sessPtr idPtr ⊢ _ ∗ R)
    (sepConj_mono_right _ (sepImp_intro (by dsimp only [EncryptLocals, R]; sep_perm)))

private def enc714Atom : CodeAtom :=
  { id := { unit := "__enc_sub", idx := 0x714 }, align := 4,
    relocs := [{ offset := 0x1c, kind := .adrpHi21, target := .sym maxLogLevelFilterSym false, addend := 0 }],
    bytes := [0xb940fbe8#32, 0xf9407be9#32, 0x6b08003f#32, 0x1a9f27e8#32, 0xeb09001f#32, 0x1a9fa7e9#32, 0x1a890109#32, 0x90000008#32, 0x360005a9#32].flatMap leBytes32 }
set_option maxRecDepth 100000 in
private theorem enc714Atom_ok : checkSubCodeAtom encryptAtom enc714Atom 0x714 = true := by decide

private theorem eval_cset_730 {t tvSec : BitVec 64} (htv0 : 0 ≤ tvSec.toInt) (htv_lt : tvSec.toInt + 2592000 < 2 ^ 63) :
    BitVec.zeroExtend 64 (BitVec.truncate 32 (if (tvSec + 2592000#64 == 0#64) = true then t
      else BitVec.zeroExtend 64 (BitVec.truncate 32 (if (0#64 : BitVec 64).sle (tvSec + 2592000#64) = true then
        BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) else BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) + 1#64)))) = 0#64 := by
  have ⟨hp1, hp2⟩ := add_2592000_pos htv0 htv_lt
  have hsle : (0#64 : BitVec 64).sle (tvSec + 2592000#64) = true := by rw [BitVec.sle_eq_not_slt, hp1]; exact Bool.not_false
  rw [beq_eq_false_iff_ne.mpr hp2, hsle]; simp only [Bool.false_eq_true, ↓reduceIte, BitVec.setWidth_zero]

private theorem step_714_to_7e8 {rb0 rb : MachineRegs} {tvSec z64 : BitVec 64} {z32 : BitVec 32} {post : BitVec 64 → SepProp}
    (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3040 ≤ rb0.sp.toNat)
    (htv0 : 0 ≤ tvSec.toInt) (htv_lt : tvSec.toInt + 2592000 < 2 ^ 63) (hz64 : z64 = 0#64) (hz32 : z32 = 0#32)
    (hsp : rb.sp = rb0.sp - 3040#64) (hx0 : rb.x0 = tvSec + 2592000#64) (hsimd : SimdCsEq rb0 rb)
    (hcont : ∀ r7e8 : MachineRegs, r7e8.sp = rb0.sp - 3040#64 → r7e8.x8 = Arm64.Obj.pageOf (pl.symAddr maxLogLevelFilterSym) →
      r7e8.x19 = rb.x19 → r7e8.x20 = rb.x20 → r7e8.x22 = rb.x22 → r7e8.x23 = rb.x23 → r7e8.x24 = rb.x24 →
      r7e8.x25 = rb.x25 → r7e8.x26 = rb.x26 → r7e8.x28 = rb.x28 → r7e8.x29 = rb.x29 → SimdCsEq rb0 r7e8 →
      Reaches onExit (pl.atomAddr encryptAtom.id + 0x7e8#64)
        (ctx ∗ regsOwn r7e8 ∗ ptsToU64 ((rb0.sp - 3040#64) + 0xf0#64) .full z64 ∗ ptsToU32 ((rb0.sp - 3040#64) + 0xf8#64) .full z32 ∗ Frame) post) :
    Reaches onExit (pl.atomAddr encryptAtom.id + 0x714#64)
      (ctx ∗ regsOwn rb ∗ ptsToU64 ((rb0.sp - 3040#64) + 0xf0#64) .full z64 ∗ ptsToU32 ((rb0.sp - 3040#64) + 0xf8#64) .full z32 ∗ Frame) post := by
  subst hz64 hz32; have _ := hsp0; have _ := hf_le
  let plSub := shiftAtomPl pl encryptAtom.id enc714Atom.id 0x714
  have hsub : ctx ⊢ CodeAtomLoaded enc714Atom plSub := Entails.trans (ctx_encrypt_code hctx) (codeAtomLoaded_subAtom enc714Atom_ok)
  refine reaches_pers_extract hsub ?_
  rw [show pl.atomAddr encryptAtom.id + 0x714#64 = plSub.atomAddr enc714Atom.id from (shiftAtomPl_atomAddr_self pl encryptAtom.id enc714Atom.id 0x714).symm]
  have hr : rb = { rb with sp := rb0.sp - 3040#64, x0 := tvSec + 2592000#64 } := by cases rb; simp_all only
  rw [hr]; sym_steps to 0x1c
  sym_generalize_regs r730 keeping [sp, x9, x19, x20, x22, x23, x24, x25, x26, x28, x29, v8, v9, v10, v11, v12, v13, v14, v15]
    as [hsp7, hx9_raw, g19, g20, g22, g23, g24, g25, g26, g28, g29, gv8, gv9, gv10, gv11, gv12, gv13, gv14, gv15]
  have hx9_0 : r730.x9 = 0#64 := hx9_raw.trans (eval_cset_730 htv0 htv_lt)
  have hsimd7 : SimdCsEq rb0 r730 := by
    obtain ⟨e8, e9, e10, e11, e12, e13, e14, e15⟩ := hsimd
    exact ⟨congrArg (·.truncate 64) gv8 |>.trans e8, congrArg (·.truncate 64) gv9 |>.trans e9, congrArg (·.truncate 64) gv10 |>.trans e10, congrArg (·.truncate 64) gv11 |>.trans e11, congrArg (·.truncate 64) gv12 |>.trans e12, congrArg (·.truncate 64) gv13 |>.trans e13, congrArg (·.truncate 64) gv14 |>.trans e14, congrArg (·.truncate 64) gv15 |>.trans e15⟩
  have hr730 : r730 = { r730 with sp := rb0.sp - 3040#64, x9 := 0#64 } := by cases r730; dsimp only at hsp7 hx9_0 ⊢; rw [hsp7, hx9_0]
  rw [hr730]; sym_steps to 0xd4; sym_bind_regs r7e8
  rw [show plSub.atomAddr enc714Atom.id + 0xd4#64 = pl.atomAddr encryptAtom.id + 0x7e8#64 by dsimp only [plSub]; rw [shiftAtomPl_atomAddr_self]; bv_omega]
  exact Reaches.mono_pre (by dsimp only [ptsToU64, ptsToU32]; sep_cancel)
    (hcont r7e8 rfl rfl g19 g20 g22 g23 g24 g25 g26 g28 g29 (by dsimp only [SimdCsEq, r7e8]; exact hsimd7))

private theorem step_7e8_to_89c_x8 {rb0 rb : MachineRegs} {regId : BitVec 32} {post : BitVec 64 → SepProp}
    (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hmaxLog : ctx ⊢ MaxLogOffCtx pl) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3040 ≤ rb0.sp.toNat)
    (hsp : rb.sp = rb0.sp - 3040#64) (hx8 : rb.x8 = Arm64.Obj.pageOf (pl.symAddr maxLogLevelFilterSym)) (hsimd : SimdCsEq rb0 rb)
    (hcont : ∀ r89c : MachineRegs, r89c.sp = rb0.sp - 3040#64 → r89c.x8 = 0#64 → r89c.x19 = rb.x19 → r89c.x20 = rb.x20 → r89c.x22 = rb.x22 →
      r89c.x23 = rb.x23 → r89c.x24 = rb.x24 → r89c.x25 = rb.x25 → r89c.x26 = rb.x26 → r89c.x27 = (rb0.sp - 3040#64) + 0xc0#64 →
      r89c.x28 = rb.x28 → r89c.x29 = rb.x29 → SimdCsEq rb0 r89c → let spF := rb0.sp - 3040#64
      Reaches onExit (pl.atomAddr encryptAtom.id + 0x89c#64)
        (ctx ∗ regsOwn r89c ∗ ptsToU32 (spF + 0x14#64) .full regId ∗ ptsToU64 (spF + 0x48#64) .full (spF + 0xc0#64) ∗
          ptsToU32 (spF + 0x27c#64) (.own Qp.half) regId ∗ ptsToU64 (spF + 0x280#64) .full (spF + 0x128#64) ∗ Frame) post) :
    let spF := rb0.sp - 3040#64
    Reaches onExit (pl.atomAddr encryptAtom.id + 0x7e8#64)
      (ctx ∗ regsOwn rb ∗ ptsToUninit (spF + 0x14#64) 4 ∗ ptsToU64 (spF + 0x48#64) .full (spF + 0xc0#64) ∗
        ptsToU32 (spF + 0x27c#64) (.own Qp.half) regId ∗ ptsToU64 (spF + 0x280#64) .full (spF + 0x128#64) ∗ Frame) post := by
  have hcode := ctx_encrypt_code hctx; have _ := hcode; have _ := hsp0; have _ := hf_le; intro spF
  refine reaches_pers_extract hmaxLog ?_; dsimp only [MaxLogOffCtx]
  refine reaches_ptsTo_lt_pow64 (ptr := pl.symAddr maxLogLevelFilterSym) (bs := leBytes64 0#64) (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) fun hlog_va => ?_
  have hr : rb = { rb with sp := rb0.sp - 3040#64, x8 := Arm64.Obj.pageOf (pl.symAddr maxLogLevelFilterSym) } := by cases rb; simp_all only
  rw [hr]; dsimp only [maxLogLevelFilterSym, spF] at hlog_va ⊢; sym_steps to 0x89c; sym_bind_regs r89c; clean_ctx ctx
  exact Reaches.mono_pre (by dsimp only [ptsToU64, ptsToU32]; sep_cancel) (hcont r89c rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by dsimp only [SimdCsEq, r89c]; exact hsimd))

private theorem unack_ct_words (spF : BitVec 64) (dqCt : Dfrac) (SliceBorrow : SepProp)
    (kyberCtOpt : Option (List (BitVec 8))) (ctSlice : Option (BitVec 64 × List (BitVec 8)))
    (hslice_rel : kyberCtOpt.casesOn (ctSlice = none ∧ SliceBorrow = emp) (fun bs => ∃ p, ctSlice = some (p, bs) ∧ SliceBorrow = ptsTo p dqCt bs)) :
    (ctSlice.casesOn (∃ₛ tail8 : List (BitVec 8), ⌜tail8.length = 8⌝ ∗ ptsToU64 (spF + 0x5c0#64) .full 0#64 ∗ ptsTo (spF + 0x5c8#64) .full tail8)
      (fun (ctPtr, ctBs) => ⌜ctPtr ≠ 0#64 ∧ ctBs.length < 2 ^ 63 ∧ ctPtr.toNat + ctBs.length ≤ 2 ^ 64⌝ ∗ ptsToU64 (spF + 0x5c0#64) .full ctPtr ∗ ptsToU64 (spF + 0x5c8#64) .full (BitVec.ofNat 64 ctBs.length))) ⊢
      ∃ₛ wCtPtr wCtLen : BitVec 64, ⌜kyberCtOpt.casesOn (wCtPtr = 0#64 ∧ SliceBorrow = emp) (fun ctBs => wCtPtr ≠ 0#64 ∧ wCtPtr.toNat + ctBs.length ≤ 2 ^ 64 ∧ wCtLen = BitVec.ofNat 64 ctBs.length ∧ SliceBorrow = ptsTo wCtPtr dqCt ctBs)⌝ ∗
        ptsToU64 (spF + 0x5c0#64) .full wCtPtr ∗ ptsToU64 (spF + 0x5c8#64) .full wCtLen := by
  rcases kyberCtOpt with _ | ctBs
  · rcases hslice_rel with ⟨hcs_n, hsb⟩; subst hcs_n; dsimp only; refine sepExists_elim fun tail8 => pure_sepConj_elim_left fun hl8 => ?_
    rw [ptsTo_eq_u64 _ hl8]; refine Entails.trans ?_ (sepExists_intro _ 0#64); refine Entails.trans ?_ (sepExists_intro _ (word64OfBytesLE tail8 0))
    exact pure_sepConj_intro_left ⟨rfl, hsb⟩ Entails.rfl
  · rcases hslice_rel with ⟨ctPtr, hcs_s, hsb⟩; subst hcs_s; dsimp only; refine pure_sepConj_elim_left fun ⟨hne, _, hbnd⟩ => ?_
    refine Entails.trans ?_ (sepExists_intro _ ctPtr); refine Entails.trans ?_ (sepExists_intro _ (BitVec.ofNat 64 ctBs.length))
    exact pure_sepConj_intro_left ⟨hne, hbnd, rfl, hsb⟩ Entails.rfl

set_option maxHeartbeats 400000 in
private theorem encrypt_opt_map_kyber_89c {SliceBorrow : SepProp} {rb0 rb : MachineRegs} {rem pa sa : Nat}
    {wCtPtr wCtLen wKpk : BitVec 64} {dqCt : Dfrac} {kpkId : Option (BitVec 32)} {kyberCtOpt : Option (List (BitVec 8))} {post : BitVec 64 → SepProp}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (_hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3040 ≤ rb0.sp.toNat) (hrem : 64 + m.mallocStackNeed ≤ rem)
    (hct_le : ∀ bs, kyberCtOpt = some bs → bs.length ≤ 65536)
    (hwKpk0 : wKpk.getLsbD 0 = kpkId.isSome) (hwKpkHi : ∀ id, kpkId = some id → (wKpk >>> 32).truncate 32 = id)
    (hct_n : kyberCtOpt = none → wCtPtr = 0#64 ∧ SliceBorrow = emp)
    (hct_s : ∀ ctBs, kyberCtOpt = some ctBs → wCtPtr ≠ 0#64 ∧ wCtPtr.toNat + ctBs.length ≤ 2 ^ 64 ∧ wCtLen = BitVec.ofNat 64 ctBs.length ∧ SliceBorrow = ptsTo wCtPtr dqCt ctBs)
    (hpa : 1200000 ≤ pa) (hsa : 64 ≤ sa) (hsp : rb.sp = rb0.sp - 3040#64) (hx8 : rb.x8 = 0#64) (hx23 : rb.x23 = wCtPtr) (hsimd : SimdCsEq rb0 rb)
    (hcont : ∀ (rb8 : MachineRegs) (pa1 sa1 : Nat), CalleeSavedPreserved rb rb8 → SimdCsEq rb0 rb8 → pa - 1200000 ≤ pa1 → sa - 64 ≤ sa1 →
      Reaches onExit (pl.atomAddr encryptAtom.id + 0x8cc#64)
        (ctx ∗ regsOwn rb8 ∗ StackBelow (rb0.sp - 3040#64) rem ∗ ptsToUninit ((rb0.sp - 3040#64) + 0x18#64) 8 ∗ ptsToUninit ((rb0.sp - 3040#64) + 0x28#64) 8 ∗
          ptsToUninit ((rb0.sp - 3040#64) + 0x580#64) 24 ∗ OptKyberPayloadOwn m.Block ((rb0.sp - 3040#64) + 0x8a0#64) .full (match kpkId, kyberCtOpt with | some id, some bs => some ⟨id, bs⟩ | _, _ => none) ∗
          SliceBorrow ∗ m.Heap pa1 sa1 ∗ Frame) post) :
    let spF := rb0.sp - 3040#64
    Reaches onExit (pl.atomAddr encryptAtom.id + 0x89c#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToU64 (spF + 0x18#64) .full wCtLen ∗ ptsToU64 (spF + 0x28#64) .full wKpk ∗
        ptsToUninit (spF + 0x580#64) 4 ∗ ptsToUninit (spF + 0x584#64) 4 ∗ ptsToUninit (spF + 0x588#64) 8 ∗ ptsToUninit (spF + 0x590#64) 8 ∗
        ptsToUninit (spF + 0x8a0#64) 24 ∗ SliceBorrow ∗ m.Heap pa sa ∗ Frame) post := by
  have hcode := ctx_encrypt_code hctx; have hven := hpl.no_veneers encryptAtom.id 0x8c8; have _ := hcode; have _ := hven; intro spF
  have hs8a0 : ((rb0.sp - 3040#64) + 0x8a0#64).toNat + 24 ≤ 2 ^ 64 := by bv_omega
  have hp0 : optMapKyberPhysCost none ≤ pa := Nat.zero_le _; have hs0 : optMapKyberSlotsCost none ≤ sa := Nat.zero_le _
  have hpack0 : ptsToU64 ((rb0.sp - 3040#64) + 0x588#64) .full 0#64 = OptKyberSrcOwn ((rb0.sp - 3040#64) + 0x580#64) .full dqCt none := by
    dsimp only [OptKyberSrcOwn]; rw [add_off _ 0x580#64 8#64 0x588#64]
  have hr : rb = { rb with sp := spF, x8 := 0#64, x23 := wCtPtr } := by cases rb; simp_all only [spF]
  rw [hr]; dsimp only [spF]; sym_branch hcbz23
  · have hkc_n : kyberCtOpt = none := by cases hkc : kyberCtOpt with | none => rfl | some bs => exact False.elim ((hct_s bs hkc).1 (beq_iff_eq.mp hcbz23))
    sym_steps to 0x8c8; sym_bind_regs rPre
    refine reaches_apply_sub (Entails.of_eq hpack0) (by sep_frame; exact Entails.rfl) ?_
    sym_call (opt_map_kyber_atom_ok m ((rb0.sp - 3040#64) + 0x8a0#64) ((rb0.sp - 3040#64) + 0x580#64) .full dqCt none pa sa hpl hctx hrt hm)
    sym_bind_regs rb8; have hcs := ‹CalleeSavedPreserved rPre _›
    have hcs8 : CalleeSavedPreserved rb rb8 := ⟨rfl, rfl, rfl, rfl, hx23.symm, rfl, rfl, rfl, rfl, rfl, rfl, hsp.symm, hcs.d8_eq, hcs.d9_eq, hcs.d10_eq, hcs.d11_eq, hcs.d12_eq, hcs.d13_eq, hcs.d14_eq, hcs.d15_eq⟩
    dsimp only [OptKyberSrcOwn, optMapKyberPhysCost, optMapKyberSlotsCost, Option.map, Nat.sub_zero]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    f_u64 ((rb0.sp - 3040#64) + 0x18#64); f_u64 ((rb0.sp - 3040#64) + 0x28#64); f_u64 ((rb0.sp - 3040#64) + 0x588#64)
    merge_seg ((rb0.sp - 3040#64) + 0x580#64) [4, 4, 8, 8]
    refine Reaches.mono_pre ?_ (hcont rb8 pa sa hcs8 (simdCsEq_step hsimd hcs8) (by omega) (by omega))
    rw [hkc_n]; cases kpkId <;> { dsimp only; sep_cancel }
  · have ⟨ctBs, hkc_s⟩ : ∃ bs, kyberCtOpt = some bs := by cases hkc : kyberCtOpt with | none => exact False.elim ((beq_eq_false_iff_ne.mp hcbz23) (hct_n hkc).1) | some bs => exact ⟨bs, rfl⟩
    rcases hct_s ctBs hkc_s with ⟨hwne, hwbnd, hwlen, hsb_eq⟩; have hbs65 : ctBs.length ≤ 65536 := hct_le ctBs hkc_s
    sym_steps to 0x8a4; sym_branch htbz9
    · have hkpk_n : kpkId = none := by cases hk : kpkId with | none => rfl | some id => rw [hk] at htbz9; simp at htbz9
      sym_steps to 0x8c8; sym_bind_regs rPre
      refine reaches_apply_sub (Entails.of_eq hpack0) (by sep_frame; exact Entails.rfl) ?_
      sym_call (opt_map_kyber_atom_ok m ((rb0.sp - 3040#64) + 0x8a0#64) ((rb0.sp - 3040#64) + 0x580#64) .full dqCt none pa sa hpl hctx hrt hm)
      sym_bind_regs rb8; have hcs := ‹CalleeSavedPreserved rPre _›
      have hcs8 : CalleeSavedPreserved rb rb8 := ⟨rfl, rfl, rfl, rfl, hx23.symm, rfl, rfl, rfl, rfl, rfl, rfl, hsp.symm, hcs.d8_eq, hcs.d9_eq, hcs.d10_eq, hcs.d11_eq, hcs.d12_eq, hcs.d13_eq, hcs.d14_eq, hcs.d15_eq⟩
      dsimp only [OptKyberSrcOwn, optMapKyberPhysCost, optMapKyberSlotsCost, Option.map, Nat.sub_zero]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
      f_u64 ((rb0.sp - 3040#64) + 0x18#64); f_u64 ((rb0.sp - 3040#64) + 0x28#64); f_u64 ((rb0.sp - 3040#64) + 0x588#64)
      merge_seg ((rb0.sp - 3040#64) + 0x580#64) [4, 4, 8, 8]
      refine Reaches.mono_pre ?_ (hcont rb8 pa sa hcs8 (simdCsEq_step hsimd hcs8) (by omega) (by omega)); rw [hkpk_n]; sep_cancel
    · have ⟨id, hkpk_s⟩ : ∃ id, kpkId = some id := by cases hk : kpkId with | none => rw [hk] at htbz9; simp at htbz9 | some id => exact ⟨id, rfl⟩
      have hid_eq := hwKpkHi id hkpk_s; have hpc := mallocPhysCost_le_linear ctBs.length; have hsc := mallocSlotsCost_le_const ctBs.length
      have hmax : ctBs.length ≤ MAX_MALLOC_REQ := by dsimp only [MAX_MALLOC_REQ]; omega
      have hps_s : optMapKyberPhysCost (some (id, wCtPtr, ctBs)) ≤ pa := by dsimp only [optMapKyberPhysCost]; split <;> omega
      have hss_s : optMapKyberSlotsCost (some (id, wCtPtr, ctBs)) ≤ sa := by dsimp only [optMapKyberSlotsCost]; split <;> omega
      sym_steps to 0x8c8; sym_bind_regs rPre
      have hpackS : (ptsToU32 ((rb0.sp - 3040#64) + 0x580#64) .full ((wKpk >>> 32).truncate 32) ∗
          ptsToU64 ((rb0.sp - 3040#64) + 0x588#64) .full wCtPtr ∗ ptsToU64 ((rb0.sp - 3040#64) + 0x590#64) .full wCtLen ∗ SliceBorrow) ⊢
          OptKyberSrcOwn ((rb0.sp - 3040#64) + 0x580#64) .full dqCt (some (id, wCtPtr, ctBs)) := by
        dsimp only [OptKyberSrcOwn]; rw [hsb_eq, hwlen, hid_eq, pure_eq_emp ⟨hwne, hwbnd, hmax⟩, emp_sepConj]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
      refine reaches_apply_sub hpackS (by simp only [sepConj_assoc]; sep_frame; exact Entails.rfl) ?_
      sym_call (opt_map_kyber_atom_ok m ((rb0.sp - 3040#64) + 0x8a0#64) ((rb0.sp - 3040#64) + 0x580#64) .full dqCt (some (id, wCtPtr, ctBs)) pa sa hpl hctx hrt hm)
      sym_bind_regs rb8; have hcs := ‹CalleeSavedPreserved rPre _›
      have hcs8 : CalleeSavedPreserved rb rb8 := ⟨rfl, rfl, rfl, rfl, hx23.symm, rfl, rfl, rfl, rfl, rfl, rfl, hsp.symm, hcs.d8_eq, hcs.d9_eq, hcs.d10_eq, hcs.d11_eq, hcs.d12_eq, hcs.d13_eq, hcs.d14_eq, hcs.d15_eq⟩
      dsimp only [OptKyberSrcOwn, Option.map]; sym_open_inv; simp only [BitVec.add_assoc, BitVec.reduceAdd]
      f_u64 ((rb0.sp - 3040#64) + 0x18#64); f_u64 ((rb0.sp - 3040#64) + 0x28#64); f_u32 ((rb0.sp - 3040#64) + 0x580#64)
      f_u64 ((rb0.sp - 3040#64) + 0x588#64); f_u64 ((rb0.sp - 3040#64) + 0x590#64)
      merge_seg ((rb0.sp - 3040#64) + 0x580#64) [4, 4, 8, 8]
      refine Reaches.mono_pre ?_ (hcont rb8 (pa - optMapKyberPhysCost (some (id, wCtPtr, ctBs))) (sa - optMapKyberSlotsCost (some (id, wCtPtr, ctBs))) hcs8 (simdCsEq_step hsimd hcs8) (by dsimp only [optMapKyberPhysCost]; split <;> omega) (by dsimp only [optMapKyberSlotsCost]; split <;> omega))
      rw [hkpk_s, hkc_s, hsb_eq]; sep_cancel

set_option maxHeartbeats 400000 in
private theorem encrypt_prekey_prep_34c_to_6dc {SliceBorrow : SepProp} {rb0 rb : MachineRegs} {sretPtr : BitVec 64} {dqCt : Dfrac}
    {opkId kpkId : Option (BitVec 32)} {tvSec : BitVec 64} {tvNsec spkId : BitVec 32} {bk : PublicKey}
    {kyberCtOpt : Option (List (BitVec 8))} {ctSlice : Option (BitVec 64 × List (BitVec 8))} {post : BitVec 64 → SepProp}
    (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3040 ≤ rb0.sp.toNat)
    (hslice_rel : kyberCtOpt.casesOn (ctSlice = none ∧ SliceBorrow = emp) (fun bs => ∃ p, ctSlice = some (p, bs) ∧ SliceBorrow = ptsTo p dqCt bs))
    (hsp : rb.sp = rb0.sp - 3040#64) (hx19 : rb.x19 = sretPtr) (hx20 : rb.x20 = (rb0.sp - 3040#64) + 0x58#64)
    (hx22 : rb.x22 = (rb0.sp - 3040#64) + 0x8b8#64) (hx23 : rb.x23 = (rb0.sp - 3040#64) + 0x58#64)
    (hx25 : rb.x25 = (rb0.sp - 3040#64) + 0x580#64) (hx26 : rb.x26 = (rb0.sp - 3040#64) + 0x9d0#64)
    (hx27 : rb.x27 = (rb0.sp - 3040#64) + 0xc0#64) (hx28 : rb.x28 = (rb0.sp - 3040#64) + 0x4a0#64)
    (hx29 : rb.x29 = (rb0.sp - 3040#64) + 0xb80#64) (hsimd : SimdCsEq rb0 rb)
    (hcont : ∀ (r6dc : MachineRegs) (wOpkId : BitVec 32) (wKpk wCtPtr wCtLen : BitVec 64),
      (∀ id, opkId = some id → wOpkId = id) → wKpk.getLsbD 0 = kpkId.isSome → (∀ id, kpkId = some id → (wKpk >>> 32).truncate 32 = id) →
      (kyberCtOpt = none → wCtPtr = 0#64 ∧ SliceBorrow = emp) →
      (∀ ctBs, kyberCtOpt = some ctBs → wCtPtr ≠ 0#64 ∧ wCtPtr.toNat + ctBs.length ≤ 2 ^ 64 ∧ wCtLen = BitVec.ofNat 64 ctBs.length ∧ SliceBorrow = ptsTo wCtPtr dqCt ctBs) →
      r6dc.sp = rb0.sp - 3040#64 → r6dc.x0 = (rb0.sp - 3040#64) + 0xb00#64 → r6dc.x1 = 0#64 → r6dc.x2 = 0#64 → r6dc.x8 = (rb0.sp - 3040#64) + 0x580#64 →
      r6dc.x19 = sretPtr → r6dc.x20 = (rb0.sp - 3040#64) + 0x58#64 → r6dc.x21 = BitVec.zeroExtend 64 tvNsec →
      r6dc.x22 = (rb0.sp - 3040#64) + 0x8b8#64 → r6dc.x23 = wCtPtr → r6dc.x24 = (if opkId.isSome then 1#64 else 0#64) →
      r6dc.x25 = (rb0.sp - 3040#64) + 0x580#64 → r6dc.x26 = (rb0.sp - 3040#64) + 0x9d0#64 → r6dc.x27 = tvSec →
      r6dc.x28 = (rb0.sp - 3040#64) + 0x4a0#64 → r6dc.x29 = (rb0.sp - 3040#64) + 0xb80#64 → SimdCsEq rb0 r6dc →
      let spF := rb0.sp - 3040#64
      Reaches onExit (pl.atomAddr encryptAtom.id + 0x6dc#64)
        (ctx ∗ regsOwn r6dc ∗ ptsToUninit spF 0x14 ∗ ptsToUninit (spF + 0x14#64) 4 ∗
          ptsToU64 (spF + 0x18#64) .full wCtLen ∗ ptsToUninit (spF + 0x20#64) 4 ∗ ptsToU32 (spF + 0x24#64) .full spkId ∗
          ptsToU64 (spF + 0x28#64) .full wKpk ∗ ptsToUninit (spF + 0x30#64) 4 ∗ ptsToU32 (spF + 0x34#64) .full wOpkId ∗
          ptsToU64 (spF + 0x38#64) .full (spF + 0x288#64) ∗ ptsToU64 (spF + 0x40#64) .full (spF + 0x350#64) ∗
          ptsToU64 (spF + 0x48#64) .full (spF + 0xc0#64) ∗ ptsToUninit (spF + 0x580#64) 24 ∗ ptsToUninit (spF + 0x598#64) 0x300 ∗
          ptsToUninit (spF + 0x898#64) 8 ∗ ptsToUninit (spF + 0x8a0#64) 24 ∗ ptsToUninit (spF + 0x8b8#64) 0x1fc ∗
          PublicKeyAt (spF + 0xab4#64) .full bk ∗ ptsToUninit (spF + 0xad4#64) 0x2c ∗
          TimespecMemOwn (spF + 0xb00#64) .full ⟨tvSec, tvNsec⟩ ∗ ptsToUninit (spF + 0xb0c#64) 0x74 ∗ Frame) post) :
    let spF := rb0.sp - 3040#64
    Reaches onExit (pl.atomAddr encryptAtom.id + 0x34c#64)
      (ctx ∗ regsOwn rb ∗ ptsToUninit spF 0x50 ∗
        UnackItemsResultOwn (spF + 0x580#64) (some (some ⟨opkId, kpkId, tvSec, tvNsec, bk, ctSlice, spkId⟩)) ∗
        ptsToUninit (spF + 0x5d8#64) 0x5a8 ∗ Frame) post := by
  have hcode := ctx_encrypt_code hctx; have _ := hcode; have _ := hsp0; intro spF
  dsimp only [UnackItemsResultOwn]; sym_open_inv as ⟨padTs4, padEnd4, _, hpadTs4, hpadEnd4⟩
  refine reaches_apply_sub (optPreKeyId_as_u32_pair (spF + 0x580#64) opkId) (by sep_frame; exact Entails.rfl) ?_; sym_open_inv as ⟨wOpkId, hwOpkId⟩
  refine reaches_apply_sub (optPreKeyId_as_u64 (spF + 0x588#64) kpkId) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_; sym_open_inv as ⟨wKpk, hwKpk0, hwKpkHi⟩
  refine reaches_apply_sub (join_pad4_pubkey_36 (spF + 0x59c#64) hpadTs4 bk) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub (unack_ct_words spF dqCt SliceBorrow kyberCtOpt ctSlice hslice_rel)
    (by rcases ctSlice with _ | ⟨_, _⟩ <;> { dsimp only; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; try exact Entails.rfl }) ?_; sym_open_inv as ⟨wCtPtr, wCtLen, hct_info⟩
  split_seg spF [0x14, 4, 8, 4, 4, 8, 4, 4, 8, 16]
  split_seg (spF + 0x5d8#64) [0x298, 32, 4, 4, 8, 24, 0x1f8, 32, 4, 0x2c, 8, 4, 0x74]
  have hr : rb = { rb with sp := spF, x19 := sretPtr, x20 := spF + 0x58#64, x22 := spF + 0x8b8#64, x23 := spF + 0x58#64, x25 := spF + 0x580#64, x26 := spF + 0x9d0#64, x27 := spF + 0xc0#64, x28 := spF + 0x4a0#64, x29 := spF + 0xb80#64 } := by
    cases rb; simp_all only [spF]
  rw [hr]; dsimp only [spF]; sym_steps to 0x354; sym_branch hcmn1
  · exfalso; cases opkId <;> simp at hcmn1
  · sym_steps to 0x390
    refine reaches_apply_sub (Entails.of_eq (ptsToU128_pair_eq ((rb0.sp - 3040#64) + 0x870#64) _ _).symm) (by sep_frame; exact Entails.rfl) ?_
    sym_branch hcmp2
    · sym_steps to 0x6dc
      sym_generalize_regs r6dc keeping [sp, x0, x1, x2, x8, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, v8, v9, v10, v11, v12, v13, v14, v15]
        as [gsp, gx0, gx1, gx2, gx8, gx19, gx20, gx21, gx22, gx23, gx24, gx25, gx26, gx27, gx28, gx29, gv8, gv9, gv10, gv11, gv12, gv13, gv14, gv15]
      refine reaches_apply_sub (Entails.of_eq (ptsToU64_pair_eq ((rb0.sp - 3040#64) + 0x40#64) _ _).symm) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl)
        (reaches_apply_sub (Entails.of_eq (ptsToU128_pair_eq ((rb0.sp - 3040#64) + 0xab0#64) _ _).symm) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl)
          (reaches_apply_sub (split_pad4_pubkey_36 ((rb0.sp - 3040#64) + 0xab0#64) hpadTs4 bk) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl)
            (reaches_apply_sub (Entails.of_eq (pubkey_eq_u128_pair ((rb0.sp - 3040#64) + 0xab4#64) bk (by clear * - hf_le; bv_omega)).symm) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_)))
      f_u32 ((rb0.sp - 3040#64) + 0x580#64); f_u32 ((rb0.sp - 3040#64) + 0x584#64); f_u64 ((rb0.sp - 3040#64) + 0x588#64); f_u64 ((rb0.sp - 3040#64) + 0x590#64)
      f_u32 ((rb0.sp - 3040#64) + 0x598#64); f_u128 ((rb0.sp - 3040#64) + 0x59c#64); f_u128 ((rb0.sp - 3040#64) + 0x5ac#64); f_u32 ((rb0.sp - 3040#64) + 0x5bc#64)
      f_u64 ((rb0.sp - 3040#64) + 0x5c0#64); f_u64 ((rb0.sp - 3040#64) + 0x5c8#64); f_u32 ((rb0.sp - 3040#64) + 0x5d0#64); f_pts ((rb0.sp - 3040#64) + 0x5d4#64) 4 hpadEnd4
      f_u128 ((rb0.sp - 3040#64) + 0x870#64); f_u128 ((rb0.sp - 3040#64) + 0x880#64); f_u32 ((rb0.sp - 3040#64) + 0x890#64); f_pts ((rb0.sp - 3040#64) + 0xab0#64) 4 hpadTs4
      merge_seg ((rb0.sp - 3040#64) + 0x580#64) [4, 4, 8, 8]
      merge_seg ((rb0.sp - 3040#64) + 0x598#64) [4, 16, 16, 4, 8, 8, 4, 4, 0x298, 16, 16, 4, 4]
      merge_seg ((rb0.sp - 3040#64) + 0x8b8#64) [0x1f8, 4]
      have hts_pack : (ptsToU64 ((rb0.sp - 3040#64) + 0xb00#64) .full tvSec ∗ ptsToU32 ((rb0.sp - 3040#64) + 0xb08#64) .full tvNsec) =
          TimespecMemOwn ((rb0.sp - 3040#64) + 0xb00#64) .full ⟨tvSec, tvNsec⟩ := by
        dsimp only [TimespecMemOwn]; rw [add_off _ 0xb00#64 8#64 0xb08#64]
      refine reaches_apply_sub (Entails.of_eq hts_pack) (by dsimp only [ptsToU64, ptsToU32]; sep_frame; exact Entails.rfl) ?_
      have hsimd6dc : SimdCsEq rb0 r6dc := by
        obtain ⟨e8, e9, e10, e11, e12, e13, e14, e15⟩ := hsimd
        exact ⟨congrArg (·.truncate 64) gv8 |>.trans e8, congrArg (·.truncate 64) gv9 |>.trans e9, congrArg (·.truncate 64) gv10 |>.trans e10, congrArg (·.truncate 64) gv11 |>.trans e11, congrArg (·.truncate 64) gv12 |>.trans e12, congrArg (·.truncate 64) gv13 |>.trans e13, congrArg (·.truncate 64) gv14 |>.trans e14, congrArg (·.truncate 64) gv15 |>.trans e15⟩
      exact Reaches.mono_pre (by dsimp only [ptsToU64, ptsToU32]; sep_cancel)
        (hcont r6dc wOpkId wKpk wCtPtr wCtLen (fun id h => by subst h; exact hwOpkId) hwKpk0 hwKpkHi
          (fun h => by rw [h] at hct_info; exact hct_info) (fun bs h => by rw [h] at hct_info; exact hct_info)
          gsp (gx0.trans (by clear * -; bv_omega)) gx1 gx2 gx8 gx19 gx20 gx21 gx22 gx23 (gx24.trans (by cases opkId <;> rfl)) gx25 gx26 gx27 gx28 gx29 hsimd6dc)
    · exfalso; cases opkId <;> simp at hcmp2

set_option maxHeartbeats 400000 in
private theorem encrypt_prekey_prep_6dc_to_8cc {SliceBorrow : SepProp} {rb0 r6dc : MachineRegs} {rem pa sa : Nat}
    {sretPtr ptPtr ptLen remotePtr localPtr sessPtr idPtr : BitVec 64} {dqCt : Dfrac} {sd : ProtoSessionData}
    {opkId kpkId : Option (BitVec 32)} {tvSec wKpk wCtPtr wCtLen : BitVec 64} {tvNsec spkId wOpkId : BitVec 32} {bk : PublicKey}
    {kyberCtOpt : Option (List (BitVec 8))} {post : BitVec 64 → SepProp}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hproto : CliExtProtocol onExit pl ctx m F K pops abortPre) (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3040 ≤ rb0.sp.toNat) (hrem : 144 + m.mallocStackNeed ≤ rem)
    (htv0 : 0 ≤ tvSec.toInt) (htv_lt : tvSec.toInt + 2592000 < 2 ^ 63) (htv_ns : tvNsec.toNat < 1000000000)
    (hct_le : ∀ bs, kyberCtOpt = some bs → bs.length ≤ 65536) (hwOpkId : ∀ id, opkId = some id → wOpkId = id)
    (hwKpk0 : wKpk.getLsbD 0 = kpkId.isSome) (hwKpkHi : ∀ id, kpkId = some id → (wKpk >>> 32).truncate 32 = id)
    (hct_n : kyberCtOpt = none → wCtPtr = 0#64 ∧ SliceBorrow = emp)
    (hct_s : ∀ ctBs, kyberCtOpt = some ctBs → wCtPtr ≠ 0#64 ∧ wCtPtr.toNat + ctBs.length ≤ 2 ^ 64 ∧ wCtLen = BitVec.ofNat 64 ctBs.length ∧ SliceBorrow = ptsTo wCtPtr dqCt ctBs)
    (hpa : 1200000 ≤ pa) (hsa : 64 ≤ sa) (hsp : r6dc.sp = rb0.sp - 3040#64) (hx0 : r6dc.x0 = (rb0.sp - 3040#64) + 0xb00#64)
    (hx1 : r6dc.x1 = 0#64) (hx2 : r6dc.x2 = 0#64) (hx8 : r6dc.x8 = (rb0.sp - 3040#64) + 0x580#64)
    (hx19 : r6dc.x19 = sretPtr) (hx20 : r6dc.x20 = (rb0.sp - 3040#64) + 0x58#64) (hx21 : r6dc.x21 = BitVec.zeroExtend 64 tvNsec)
    (hx22 : r6dc.x22 = (rb0.sp - 3040#64) + 0x8b8#64) (hx23 : r6dc.x23 = wCtPtr) (hx24 : r6dc.x24 = (if opkId.isSome then 1#64 else 0#64))
    (hx25 : r6dc.x25 = (rb0.sp - 3040#64) + 0x580#64) (hx26 : r6dc.x26 = (rb0.sp - 3040#64) + 0x9d0#64)
    (hx27 : r6dc.x27 = tvSec) (hx28 : r6dc.x28 = (rb0.sp - 3040#64) + 0x4a0#64) (hx29 : r6dc.x29 = (rb0.sp - 3040#64) + 0xb80#64) (hsimd : SimdCsEq rb0 r6dc)
    (hcont : ∀ (rb8 : MachineRegs) (wOpkId' : BitVec 32) (pa1 sa1 : Nat), pa - 1200000 ≤ pa1 → sa - 64 ≤ sa1 → (∀ id, opkId = some id → wOpkId' = id) →
      rb8.sp = rb0.sp - 3040#64 → rb8.x19 = sretPtr → rb8.x20 = (rb0.sp - 3040#64) + 0x58#64 → rb8.x22 = (rb0.sp - 3040#64) + 0x8b8#64 →
      rb8.x24 = (if opkId.isSome then 1#64 else 0#64) → rb8.x25 = (rb0.sp - 3040#64) + 0x580#64 → rb8.x26 = (rb0.sp - 3040#64) + 0x9d0#64 →
      rb8.x27 = (rb0.sp - 3040#64) + 0xc0#64 → rb8.x28 = (rb0.sp - 3040#64) + 0x4a0#64 → rb8.x29 = (rb0.sp - 3040#64) + 0xb80#64 → SimdCsEq rb0 rb8 →
      let spF := rb0.sp - 3040#64; let kyberOpt : Option KyberPayload := match kpkId, kyberCtOpt with | some id, some bs => some ⟨id, bs⟩ | _, _ => none
      Reaches onExit (pl.atomAddr encryptAtom.id + 0x8cc#64)
        (ctx ∗ regsOwn rb8 ∗ StackBelow spF rem ∗ ptsToUninit spF 0x14 ∗ ptsToU32 (spF + 0x14#64) .full sd.localRegistrationId ∗
          ptsToUninit (spF + 0x18#64) 0x0c ∗ ptsToU32 (spF + 0x24#64) .full spkId ∗ ptsToUninit (spF + 0x28#64) 0x0c ∗ ptsToU32 (spF + 0x34#64) .full wOpkId' ∗
          ptsToU64 (spF + 0x38#64) .full (spF + 0x288#64) ∗ ptsToU64 (spF + 0x40#64) .full (spF + 0x350#64) ∗ ptsToU64 (spF + 0x48#64) .full (spF + 0xc0#64) ∗
          EncryptLocals pl spF ptPtr ptLen remotePtr localPtr sessPtr idPtr ∗ SessionStructureOwn m.Block (spF + 0x128#64) .full (pops.otrSessionAfter sd) ∗
          ptsToU64 (spF + 0x280#64) .full (spF + 0x128#64) ∗ ptsToUninit (spF + 0x580#64) 0x320 ∗ OptKyberPayloadOwn m.Block (spF + 0x8a0#64) .full kyberOpt ∗
          ptsToUninit (spF + 0x8b8#64) 0x1fc ∗ PublicKeyAt (spF + 0xab4#64) .full bk ∗ ptsToUninit (spF + 0xad4#64) 0xac ∗ m.Heap pa1 sa1 ∗ Frame) post) :
    let spF := rb0.sp - 3040#64
    Reaches onExit (pl.atomAddr encryptAtom.id + 0x6dc#64)
      (ctx ∗ regsOwn r6dc ∗ StackBelow spF rem ∗ ptsToUninit spF 0x14 ∗ ptsToUninit (spF + 0x14#64) 4 ∗
        ptsToU64 (spF + 0x18#64) .full wCtLen ∗ ptsToUninit (spF + 0x20#64) 4 ∗ ptsToU32 (spF + 0x24#64) .full spkId ∗
        ptsToU64 (spF + 0x28#64) .full wKpk ∗ ptsToUninit (spF + 0x30#64) 4 ∗ ptsToU32 (spF + 0x34#64) .full wOpkId ∗
        ptsToU64 (spF + 0x38#64) .full (spF + 0x288#64) ∗ ptsToU64 (spF + 0x40#64) .full (spF + 0x350#64) ∗ ptsToU64 (spF + 0x48#64) .full (spF + 0xc0#64) ∗
        EncryptLocals pl spF ptPtr ptLen remotePtr localPtr sessPtr idPtr ∗ ptsToU32 (spF + 0x27c#64) (.own Qp.half) sd.localRegistrationId ∗
        ((SessionStructureOwn m.Block (spF + 0x128#64) (.own Qp.half) (pops.otrSessionAfter sd) ∗ ptsToU32 (spF + 0x27c#64) (.own Qp.half) sd.localRegistrationId) -∗
          SessionStructureOwn m.Block (spF + 0x128#64) .full (pops.otrSessionAfter sd)) ∗
        SliceBorrow ∗ (SliceBorrow -∗ SessionStructureOwn m.Block (spF + 0x128#64) (.own Qp.half) (pops.otrSessionAfter sd)) ∗
        ptsToU64 (spF + 0x280#64) .full (spF + 0x128#64) ∗ ptsToUninit (spF + 0x580#64) 24 ∗ ptsToUninit (spF + 0x598#64) 0x300 ∗
        ptsToUninit (spF + 0x898#64) 8 ∗ ptsToUninit (spF + 0x8a0#64) 24 ∗ ptsToUninit (spF + 0x8b8#64) 0x1fc ∗
        PublicKeyAt (spF + 0xab4#64) .full bk ∗ ptsToUninit (spF + 0xad4#64) 0x2c ∗ TimespecMemOwn (spF + 0xb00#64) .full ⟨tvSec, tvNsec⟩ ∗
        ptsToUninit (spF + 0xb0c#64) 0x74 ∗ m.Heap pa sa ∗ Frame) post := by
  have hcode := ctx_encrypt_code hctx; have hven1 := hpl.no_veneers encryptAtom.id 0x6dc; have hven2 := hpl.no_veneers encryptAtom.id 0x710
  have _ := hcode; have _ := hven1; have _ := hven2; intro spF
  have ⟨_htv_ult, hge0⟩ := tvSec_ult_bound htv0 htv_lt; have hts_wf : (⟨tvSec, tvNsec⟩ : TimespecVal).WellFormed := htv_ns
  have hge : TimespecVal.Ge ⟨tvSec, tvNsec⟩ ⟨0#64, 0#32⟩ := by dsimp only [TimespecVal.Ge] at hge0 ⊢; rcases hge0 with h | ⟨h, _⟩; exacts [Or.inl h, Or.inr ⟨h, Nat.zero_le _⟩]
  have h0_wf : (⟨0#64, 0#32⟩ : TimespecVal).WellFormed := by dsimp only [TimespecVal.WellFormed]; decide
  have hsec_sub : tvSec.toInt - (0#64 : BitVec 64).toInt < (2 ^ 64 - 1 : Int) := by rw [BitVec.toInt_zero]; omega
  have hb00_ne : (rb0.sp - 3040#64) + 0xb00#64 ≠ 0#64 := by clear * - hf_le; bv_omega
  have hb00_al : ((rb0.sp - 3040#64) + 0xb00#64).toNat % 8 = 0 := by clear * - hsp0 hf_le; bv_omega
  have hb00_12 : ((rb0.sp - 3040#64) + 0xb00#64).toNat + 12 ≤ 2 ^ 64 := by clear * - hf_le; bv_omega
  have h580_ne : (rb0.sp - 3040#64) + 0x580#64 ≠ 0#64 := by clear * - hf_le; bv_omega
  have h580_al : ((rb0.sp - 3040#64) + 0x580#64).toNat % 8 = 0 := by clear * - hsp0 hf_le; bv_omega
  have h580_24b : ((rb0.sp - 3040#64) + 0x580#64).toNat + 24 ≤ 2 ^ 64 := by clear * - hf_le; bv_omega
  have hr6dc : r6dc = { r6dc with sp := spF, x0 := spF + 0xb00#64, x1 := 0#64, x2 := 0#64, x8 := spF + 0x580#64, x19 := sretPtr, x20 := spF + 0x58#64, x21 := BitVec.zeroExtend 64 tvNsec, x22 := spF + 0x8b8#64, x23 := wCtPtr, x24 := if opkId.isSome then 1#64 else 0#64, x25 := spF + 0x580#64, x26 := spF + 0x9d0#64, x27 := tvSec, x28 := spF + 0x4a0#64, x29 := spF + 0xb80#64 } := by
    cases r6dc; simp_all only [spF]
  rw [hr6dc]; dsimp only [spF]
  sym_call (hs.runtime.duration_since_ok_ok (onExit := onExit) ((rb0.sp - 3040#64) + 0xb00#64) ((rb0.sp - 3040#64) + 0x580#64) .full ⟨tvSec, tvNsec⟩ ⟨0#64, 0#32⟩ hs.runtimeCtx)
  have hcs1 := ‹CalleeSavedPreserved _ _›; dsimp only [DurationResultOwn]
  refine reaches_apply_sub (Entails.of_eq (split_u64_zero_u32_pair ((rb0.sp - 3040#64) + 0x580#64))) (by sep_frame; exact Entails.rfl) ?_
  have hx1_arg : (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 tvNsec))).truncate 32 = tvNsec := by rw [truncate32_zeroExtend64, truncate32_zeroExtend64]
  have hdn_lt : (0#32 : BitVec 32).toNat < 1000000000 := by decide
  have hds_lt : (2592000#64 : BitVec 64).toNat < 2 ^ 63 := by decide
  have hadd_ovf : tvSec.toInt + ((2592000#64 : BitVec 64).toNat : Int) + (if tvNsec.toNat + (0#32 : BitVec 32).toNat < 1000000000 then (0 : Int) else 1) < 2 ^ 63 := by simp only [BitVec.toNat_ofNat]; omega
  sym_steps to 0x710
  sym_call (hs.runtime.system_time_add_ok (onExit := onExit) ⟨tvSec, tvNsec⟩ 2592000#64 0#32 hs.runtimeCtx)
  have hcs2 := ‹CalleeSavedPreserved _ _›; sym_open_inv as ⟨hx0_raw, _⟩; sym_bind_regs r714
  have hx0_714 : r714.x0 = tvSec + 2592000#64 := by
    dsimp only [systemTimeAddPure, r714] at hx0_raw ⊢; rw [show (0#32 : BitVec 32).toNat = 0 from rfl, Nat.add_zero, ite_true_of htv_ns] at hx0_raw; exact hx0_raw
  have hsimd714 : SimdCsEq rb0 r714 := by dsimp only [SimdCsEq, r714]; exact simdCsEq_step (by dsimp only [SimdCsEq]; exact simdCsEq_step (simdCsEq_v8_15 hsimd) hcs1) hcs2
  refine reaches_apply_sub (encryptLocals_borrow_f0_f8 pl (rb0.sp - 3040#64) ptPtr ptLen remotePtr localPtr sessPtr idPtr) (by sep_frame; exact Entails.rfl) ?_
  refine Reaches.mono_pre (by simp only [sepConj_assoc, BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl)
    (step_714_to_7e8 (rb0 := rb0) (rb := r714) (z64 := 0#64) (z32 := 0#32) hctx hsp0 hf_le htv0 htv_lt rfl rfl rfl hx0_714 hsimd714 ?_)
  intro r7e8 hsp_7e8 hx8_7e8 hx19_7e8 hx20_7e8 hx22_7e8 hx23_7e8 hx24_7e8 hx25_7e8 hx26_7e8 hx28_7e8 hx29_7e8 hsimd7e8
  refine reaches_apply_sub (sepImp_mp_swap (ptsToU64 ((rb0.sp - 3040#64) + 0xf0#64) .full 0#64 ∗ ptsToU32 ((rb0.sp - 3040#64) + 0xf8#64) .full 0#32) (EncryptLocals pl (rb0.sp - 3040#64) ptPtr ptLen remotePtr localPtr sessPtr idPtr)) (by simp only [sepConj_assoc]; sep_frame; exact Entails.rfl) ?_
  refine Reaches.mono_pre (by sep_frame; exact Entails.rfl)
    (step_7e8_to_89c_x8 (rb0 := rb0) (rb := r7e8) (regId := sd.localRegistrationId) hctx hproto.maxLogOff hsp0 hf_le hsp_7e8 hx8_7e8 hsimd7e8 ?_)
  intro r89c hsp_89c hx8_89c hx19_89c hx20_89c hx22_89c hx23_89c hx24_89c hx25_89c hx26_89c hx27_89c hx28_89c hx29_89c hsimd89c
  dsimp only [TimespecMemOwn]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  f_u32 ((rb0.sp - 3040#64) + 0x580#64); f_u32 ((rb0.sp - 3040#64) + 0x584#64); f_u64 ((rb0.sp - 3040#64) + 0x588#64)
  f_u32 ((rb0.sp - 3040#64) + 0x590#64); f_pts ((rb0.sp - 3040#64) + 0x898#64) 8 rfl
  f_u64 ((rb0.sp - 3040#64) + 0xb00#64); f_u32 ((rb0.sp - 3040#64) + 0xb08#64)
  merge_seg ((rb0.sp - 3040#64) + 0x590#64) [4, 4]
  refine Reaches.mono_pre (by sep_frame; exact Entails.rfl)
    (encrypt_opt_map_kyber_89c (SliceBorrow := SliceBorrow) (rb0 := rb0) (rb := r89c) (rem := rem) (pa := pa) (sa := sa) hpl hctx hs.runtimeCtx hm hsp0 hf_le (by omega) hct_le hwKpk0 hwKpkHi
      hct_n hct_s hpa hsa hsp_89c hx8_89c (hx23_89c.trans hx23_7e8) hsimd89c ?_)
  intro rb8 pa1 sa1 hcs3 hsimd8 hpa1 hsa1
  let Hss := SessionStructureOwn m.Block ((rb0.sp - 3040#64) + 0x128#64) (.own Qp.half) (pops.otrSessionAfter sd)
  let Hreg := ptsToU32 ((rb0.sp - 3040#64) + 0x27c#64) (.own Qp.half) sd.localRegistrationId
  let Hfull := SessionStructureOwn m.Block ((rb0.sp - 3040#64) + 0x128#64) .full (pops.otrSessionAfter sd)
  have hreunite : (SliceBorrow ∗ (SliceBorrow -∗ Hss) ∗ Hreg ∗ ((Hss ∗ Hreg) -∗ Hfull)) ⊢ Hfull :=
    Entails.trans (by sep_perm : _ ⊢ (SliceBorrow ∗ (SliceBorrow -∗ Hss)) ∗ (Hreg ∗ ((Hss ∗ Hreg) -∗ Hfull)))
      (Entails.trans (sepConj_mono_left _ (sepImp_mp_swap SliceBorrow Hss))
        (Entails.trans (by sep_perm : _ ⊢ (Hss ∗ Hreg) ∗ ((Hss ∗ Hreg) -∗ Hfull)) (sepImp_mp_swap (Hss ∗ Hreg) Hfull)))
  refine reaches_apply_sub hreunite (by dsimp only [Hss, Hreg, Hfull]; simp only [sepConj_assoc]; sep_frame; exact Entails.rfl) ?_
  merge_seg ((rb0.sp - 3040#64) + 0x18#64) [8, 4]; merge_seg ((rb0.sp - 3040#64) + 0x28#64) [8, 4]
  merge_seg ((rb0.sp - 3040#64) + 0x580#64) [24, 0x300, 8]; merge_seg ((rb0.sp - 3040#64) + 0xad4#64) [0x2c, 8, 4, 0x74]; clean_ctx ctx
  exact Reaches.mono_pre (by sep_cancel)
    (hcont rb8 wOpkId pa1 sa1 hpa1 hsa1 hwOpkId (hcs3.sp_eq.trans hsp_89c) (hcs3.x19_eq.trans (hx19_89c.trans hx19_7e8))
      (hcs3.x20_eq.trans (hx20_89c.trans hx20_7e8)) (hcs3.x22_eq.trans (hx22_89c.trans hx22_7e8)) (hcs3.x24_eq.trans (hx24_89c.trans hx24_7e8))
      (hcs3.x25_eq.trans (hx25_89c.trans hx25_7e8)) (hcs3.x26_eq.trans (hx26_89c.trans hx26_7e8)) (hcs3.x27_eq.trans hx27_89c)
      (hcs3.x28_eq.trans (hx28_89c.trans hx28_7e8)) (hcs3.x29_eq.trans (hx29_89c.trans hx29_7e8)) hsimd8)

theorem encrypt_prekey_prep_to_8cc {SliceBorrow : SepProp} {rb0 rb : MachineRegs} {rem pa sa : Nat}
    {sretPtr ptPtr ptLen remotePtr localPtr sessPtr idPtr futPtr0 futVt0 wakerVt : BitVec 64}
    {dqCt : Dfrac} {sd : ProtoSessionData} {otr : OutgoingTripleRatchet (List (BitVec 8))} {remoteIk : IdentityKey}
    {opkId kpkId : Option (BitVec 32)} {tvSec : BitVec 64} {tvNsec spkId : BitVec 32} {bk : PublicKey}
    {kyberCtOpt : Option (List (BitVec 8))} {ctSlice : Option (BitVec 64 × List (BitVec 8))} {post : BitVec 64 → SepProp}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hproto : CliExtProtocol onExit pl ctx m F K pops abortPre) (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3040 ≤ rb0.sp.toNat) (hrem : 144 + m.mallocStackNeed ≤ rem)
    (htv0 : 0 ≤ tvSec.toInt) (htv_lt : tvSec.toInt + 2592000 < 2 ^ 63) (htv_ns : tvNsec.toNat < 1000000000)
    (hct_le : ∀ bs, kyberCtOpt = some bs → bs.length ≤ 65536)
    (hslice_rel : kyberCtOpt.casesOn (ctSlice = none ∧ SliceBorrow = emp) (fun bs => ∃ p, ctSlice = some (p, bs) ∧ SliceBorrow = ptsTo p dqCt bs))
    (hpa : 1200000 ≤ pa) (hsa : 64 ≤ sa) (hsp : rb.sp = rb0.sp - 3040#64) (hx19 : rb.x19 = sretPtr)
    (hx20 : rb.x20 = (rb0.sp - 3040#64) + 0x58#64) (hx22 : rb.x22 = (rb0.sp - 3040#64) + 0x8b8#64)
    (hx23 : rb.x23 = (rb0.sp - 3040#64) + 0x58#64) (hx25 : rb.x25 = (rb0.sp - 3040#64) + 0x580#64)
    (hx26 : rb.x26 = (rb0.sp - 3040#64) + 0x9d0#64) (hx27 : rb.x27 = (rb0.sp - 3040#64) + 0xc0#64)
    (hx28 : rb.x28 = (rb0.sp - 3040#64) + 0x4a0#64) (hx29 : rb.x29 = (rb0.sp - 3040#64) + 0xb80#64) (hsimd : SimdCsEq rb0 rb)
    (hcont : ∀ (rb8 : MachineRegs) (wOpkId : BitVec 32) (pa1 sa1 : Nat), pa - 1200000 ≤ pa1 → sa - 64 ≤ sa1 → (∀ id, opkId = some id → wOpkId = id) →
      rb8.sp = rb0.sp - 3040#64 → rb8.x19 = sretPtr → rb8.x20 = (rb0.sp - 3040#64) + 0x58#64 → rb8.x22 = (rb0.sp - 3040#64) + 0x8b8#64 →
      rb8.x24 = (if opkId.isSome then 1#64 else 0#64) → rb8.x25 = (rb0.sp - 3040#64) + 0x580#64 → rb8.x26 = (rb0.sp - 3040#64) + 0x9d0#64 →
      rb8.x27 = (rb0.sp - 3040#64) + 0xc0#64 → rb8.x28 = (rb0.sp - 3040#64) + 0x4a0#64 → rb8.x29 = (rb0.sp - 3040#64) + 0xb80#64 → SimdCsEq rb0 rb8 →
      let spF := rb0.sp - 3040#64; let kyberOpt : Option KyberPayload := match kpkId, kyberCtOpt with | some id, some bs => some ⟨id, bs⟩ | _, _ => none
      Reaches onExit (pl.atomAddr encryptAtom.id + 0x8cc#64)
        (ctx ∗ regsOwn rb8 ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 248 ∗ ptsToUninit spF 0x14 ∗ ptsToU32 (spF + 0x14#64) .full sd.localRegistrationId ∗
          ptsToUninit (spF + 0x18#64) 0x0c ∗ ptsToU32 (spF + 0x24#64) .full spkId ∗ ptsToUninit (spF + 0x28#64) 0x0c ∗ ptsToU32 (spF + 0x34#64) .full wOpkId ∗
          ptsToU64 (spF + 0x38#64) .full (spF + 0x288#64) ∗ ptsToU64 (spF + 0x40#64) .full (spF + 0x350#64) ∗ ptsToU64 (spF + 0x48#64) .full (spF + 0xc0#64) ∗
          ptsToU64 (spF + 0x50#64) .full (spF + 0x128#64) ∗ EncryptLocals pl spF ptPtr ptLen remotePtr localPtr sessPtr idPtr ∗
          RustVecVecU8Own m.Block (spF + 0x110#64) .full [] ∗ SessionStructureOwn m.Block (spF + 0x128#64) .full (pops.otrSessionAfter sd) ∗
          ptsToU64 (spF + 0x280#64) .full (spF + 0x128#64) ∗ OutgoingTripleRatchetOwn m.Block (spF + 0x288#64) .full otr ∗
          IdentityKeyAt (spF + 0x350#64) .full remoteIk ∗ ptsToUninit (spF + 0x370#64) 248 ∗ EncryptPollSlots spF 1#8 futPtr0 futVt0 wakerVt ∗
          ptsToUninit (spF + 0x4a0#64) 216 ∗ ptsToUninit (spF + 0x578#64) 8 ∗ ptsToUninit (spF + 0x580#64) 0x320 ∗
          OptKyberPayloadOwn m.Block (spF + 0x8a0#64) .full kyberOpt ∗ ptsToUninit (spF + 0x8b8#64) 0x1fc ∗ PublicKeyAt (spF + 0xab4#64) .full bk ∗
          ptsToUninit (spF + 0xad4#64) 0xac ∗ SavedRegs96 (spF + 0xb80#64) rb0 ∗ m.Heap pa1 sa1 ∗ Frame) post) :
    let spF := rb0.sp - 3040#64
    Reaches onExit (pl.atomAddr encryptAtom.id + 0x34c#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 248 ∗ ptsToUninit spF 0x50 ∗
        ptsToU64 (spF + 0x50#64) .full (spF + 0x128#64) ∗ EncryptLocals pl spF ptPtr ptLen remotePtr localPtr sessPtr idPtr ∗
        RustVecVecU8Own m.Block (spF + 0x110#64) .full [] ∗ ptsToU32 (spF + 0x27c#64) (.own Qp.half) sd.localRegistrationId ∗
        ((SessionStructureOwn m.Block (spF + 0x128#64) (.own Qp.half) (pops.otrSessionAfter sd) ∗ ptsToU32 (spF + 0x27c#64) (.own Qp.half) sd.localRegistrationId) -∗
          SessionStructureOwn m.Block (spF + 0x128#64) .full (pops.otrSessionAfter sd)) ∗
        SliceBorrow ∗ (SliceBorrow -∗ SessionStructureOwn m.Block (spF + 0x128#64) (.own Qp.half) (pops.otrSessionAfter sd)) ∗
        ptsToU64 (spF + 0x280#64) .full (spF + 0x128#64) ∗ OutgoingTripleRatchetOwn m.Block (spF + 0x288#64) .full otr ∗
        IdentityKeyAt (spF + 0x350#64) .full remoteIk ∗ ptsToUninit (spF + 0x370#64) 248 ∗
        EncryptPollSlots spF 1#8 futPtr0 futVt0 wakerVt ∗ ptsToUninit (spF + 0x4a0#64) 216 ∗ ptsToUninit (spF + 0x578#64) 8 ∗
        UnackItemsResultOwn (spF + 0x580#64) (some (some ⟨opkId, kpkId, tvSec, tvNsec, bk, ctSlice, spkId⟩)) ∗
        ptsToUninit (spF + 0x5d8#64) 0x5a8 ∗ SavedRegs96 (spF + 0xb80#64) rb0 ∗ m.Heap pa sa ∗ Frame) post := by
  intro spF
  refine Reaches.mono_pre (by dsimp only [spF]; sep_frame; exact Entails.rfl)
    (encrypt_prekey_prep_34c_to_6dc (SliceBorrow := SliceBorrow) hctx hsp0 hf_le hslice_rel hsp hx19 hx20 hx22 hx23 hx25 hx26 hx27 hx28 hx29 hsimd ?_)
  intro r6dc wOpkId wKpk wCtPtr wCtLen hwOpkId hwKpk0 hwKpkHi hct_n hct_s gsp gx0 gx1 gx2 gx8 gx19 gx20 gx21 gx22 gx23 gx24 gx25 gx26 gx27 gx28 gx29 gsimd spF1
  refine Reaches.mono_pre (by dsimp only [spF1]; sep_frame; exact Entails.rfl)
    (encrypt_prekey_prep_6dc_to_8cc (sd := sd) hpl hctx hm hproto hs hsp0 hf_le hrem htv0 htv_lt htv_ns hct_le hwOpkId hwKpk0 hwKpkHi hct_n hct_s hpa hsa gsp gx0 gx1 gx2 gx8 gx19 gx20 gx21 gx22 gx23 gx24 gx25 gx26 gx27 gx28 gx29 gsimd ?_)
  intro rb8 wOpkId' pa1 sa1 hpa1 hsa1 hwOpkId' fsp fx19 fx20 fx22 fx24 fx25 fx26 fx27 fx28 fx29 fsimd spF2 kyberOpt2
  exact Reaches.mono_pre (by dsimp only [spF2, kyberOpt2]; cases kpkId <;> cases kyberCtOpt <;> dsimp only <;> sep_cancel)
    (hcont rb8 wOpkId' pa1 sa1 hpa1 hsa1 hwOpkId' fsp fx19 fx20 fx22 fx24 fx25 fx26 fx27 fx28 fx29 fsimd)

/-! ## 5. PreKey Post-OTR, `pksm_new`, & Error Cleanup (`+0x8cc..exit`) -/

set_option maxHeartbeats 400000 in
private theorem encrypt_c54_to_474 {rb0 rb : MachineRegs} {rem pa' sa' : Nat}
    {sretPtr w21 w23 w27 : BitVec 64} {q16 : BitVec 128} {w32 : BitVec 64} {kyberOpt : Option KyberPayload} {post : BitVec 64 → SepProp}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3040 ≤ rb0.sp.toNat) (hrem : m.freeStackNeed ≤ rem)
    (hsp : rb.sp = rb0.sp - 3040#64) (hx10 : rb.x10 = (rb0.sp - 3040#64) + 0xb00#64) (hx19 : rb.x19 = sretPtr) (hx21 : rb.x21 = w21) (hx23 : rb.x23 = w23)
    (hx26 : rb.x26 = (rb0.sp - 3040#64) + 0x9d0#64) (hx27 : rb.x27 = w27) (hx28 : rb.x28 = (rb0.sp - 3040#64) + 0x4a0#64) (hx29 : rb.x29 = (rb0.sp - 3040#64) + 0xb80#64) (hsimd : SimdCsEq rb0 rb)
    (hcont : ∀ r474 : MachineRegs, r474.sp = rb0.sp - 3040#64 → r474.x19 = sretPtr → r474.x21 = w21 → r474.x23 = w23 →
      r474.x26 = (rb0.sp - 3040#64) + 0x9d0#64 → r474.x27 = w27 → r474.x28 = (rb0.sp - 3040#64) + 0x4a0#64 → SimdCsEq rb0 r474 →
      let spF := rb0.sp - 3040#64
      Reaches onExit (pl.atomAddr encryptAtom.id + 0x474#64)
        (ctx ∗ regsOwn r474 ∗ StackBelow spF rem ∗ ptsToUninit (spF + 0x8a0#64) 24 ∗
          ptsToU128 (spF + 0x9d0#64) .full q16 ∗ ptsToU64 (spF + 0x9e0#64) .full w32 ∗ ptsToUninit (spF + 0xb00#64) 24 ∗ m.Heap pa' sa' ∗ Frame) post) :
    let spF := rb0.sp - 3040#64
    Reaches onExit (pl.atomAddr encryptAtom.id + 0xc54#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ OptKyberPayloadOwn m.Block (spF + 0x8a0#64) .full kyberOpt ∗
        ptsToUninit (spF + 0x9d0#64) 16 ∗ ptsToUninit (spF + 0x9e0#64) 8 ∗ ptsToU128 (spF + 0xb00#64) .full q16 ∗ ptsToU64 (spF + 0xb10#64) .full w32 ∗ m.Heap pa' sa' ∗ Frame) post := by
  have hcode := ctx_encrypt_code hctx; have hven := hpl.no_veneers encryptAtom.id 0xc78; have _ := hcode; have _ := hven; have _ := hsp0; have _ := hf_le; intro spF
  have hr : rb = { rb with sp := spF, x10 := spF + 0xb00#64, x19 := sretPtr, x21 := w21, x23 := w23, x26 := spF + 0x9d0#64, x27 := w27, x28 := spF + 0x4a0#64, x29 := spF + 0xb80#64 } := by
    cases rb; simp_all only [spF]
  rw [hr]; cases kyberOpt with
  | none =>
    dsimp only [OptKyberPayloadOwn, spF]; sym_open_inv as ⟨tail16, _, htail16⟩; sym_steps to 0xc68; sym_branch hcbz
    refine reaches_forget_niche_tail ((rb0.sp - 3040#64) + 0x8a0#64) 0#64 24 (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) (by omega) ?_
    f_u128 ((rb0.sp - 3040#64) + 0xb00#64); f_u64 ((rb0.sp - 3040#64) + 0xb10#64); merge_seg ((rb0.sp - 3040#64) + 0xb00#64) [16, 8]
    sym_bind_regs r474; exact Reaches.mono_pre (by dsimp only [ptsToU128, ptsToU64]; sep_cancel) (hcont r474 rfl rfl rfl rfl rfl rfl rfl (by dsimp only [SimdCsEq, r474]; exact hsimd))
  | some kp =>
    dsimp only [OptKyberPayloadOwn, RustBoxSliceOwn, spF]; sym_open_inv as ⟨pad4, bufPtr, _, hpad4, _, hlen_lt, hbuf_ne, _⟩; sym_steps to 0xc68; sym_branch hcbz0
    · exact False.elim (hbuf_ne (beq_iff_eq.mp hcbz0))
    · sym_steps to 0xc70; sym_branch hcbz1
      · have hl0 : kp.ciphertext.length = 0 := (ofNat64_eq_zero_iff (by omega)).mp hcbz1; simp only [hl0, ↓reduceIte, emp_sepConj]
        refine reaches_forget_pair16 ((rb0.sp - 3040#64) + 0x8a0#64) _ _ (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl)
          (reaches_forget_u32_pad4 ((rb0.sp - 3040#64) + 0x8b0#64) _ hpad4 (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_)
        f_u128 ((rb0.sp - 3040#64) + 0xb00#64); f_u64 ((rb0.sp - 3040#64) + 0xb10#64)
        merge_seg ((rb0.sp - 3040#64) + 0x8a0#64) [16, 8]; merge_seg ((rb0.sp - 3040#64) + 0xb00#64) [16, 8]
        sym_bind_regs r474; exact Reaches.mono_pre (by dsimp only [ptsToU128, ptsToU64]; sep_cancel) (hcont r474 rfl rfl rfl rfl rfl rfl rfl (by dsimp only [SimdCsEq, r474]; exact hsimd))
      · have hl_ne : kp.ciphertext.length ≠ 0 := fun h0 => by simp [h0] at hcbz1
        simp only [hl_ne, ↓reduceIte]; refine reaches_forget_ptsTo bufPtr kp.ciphertext.length (by sep_frame; exact Entails.rfl) rfl ?_
        sym_steps to 0xc78; sym_bind_regs rDe; have hsd : SimdCsEq rb0 rDe := by dsimp only [SimdCsEq, rDe]; exact hsimd
        sym_call (dealloc_no_refund_in_hrm_ctx m bufPtr kp.ciphertext.length pa' sa' hpl hs.runtimeCtx hm)
        have hcs := ‹CalleeSavedPreserved rDe _›; sym_steps to 0x474
        refine reaches_forget_pair16 ((rb0.sp - 3040#64) + 0x8a0#64) _ _ (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl)
          (reaches_forget_u32_pad4 ((rb0.sp - 3040#64) + 0x8b0#64) _ hpad4 (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_)
        f_u128 ((rb0.sp - 3040#64) + 0xb00#64); f_u64 ((rb0.sp - 3040#64) + 0xb10#64)
        merge_seg ((rb0.sp - 3040#64) + 0x8a0#64) [16, 8]; merge_seg ((rb0.sp - 3040#64) + 0xb00#64) [16, 8]
        sym_bind_regs r474; exact Reaches.mono_pre (by dsimp only [ptsToU128, ptsToU64]; sep_cancel) (hcont r474 rfl rfl rfl rfl rfl rfl rfl (by dsimp only [SimdCsEq, r474]; exact simdCsEq_step hsd hcs))

set_option maxHeartbeats 400000 in
private theorem encrypt_pksm_err_9ac {rb0 rb : MachineRegs} {rem : Nat} {sretPtr : BitVec 64} {err : SignalProtocolError} {post : BitVec 64 → SepProp}
    (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3040 ≤ rb0.sp.toNat) (hsret_248 : sretPtr.toNat + 248 ≤ 2 ^ 64)
    (hsp : rb.sp = rb0.sp - 3040#64) (hx19 : rb.x19 = sretPtr) (hx22 : rb.x22 = (rb0.sp - 3040#64) + 0x8b8#64)
    (hx25 : rb.x25 = (rb0.sp - 3040#64) + 0x580#64) (hx26 : rb.x26 = (rb0.sp - 3040#64) + 0x9d0#64) (hx28 : rb.x28 = (rb0.sp - 3040#64) + 0x4a0#64) (hsimd : SimdCsEq rb0 rb)
    (hcont : ∀ (r474 : MachineRegs) (wSpe : BitVec 64) (bs40 : List (BitVec 8)), bs40.length = 40 →
      r474.sp = rb0.sp - 3040#64 → r474.x19 = sretPtr → r474.x26 = (rb0.sp - 3040#64) + 0x9d0#64 → r474.x28 = (rb0.sp - 3040#64) + 0x4a0#64 →
      r474.x27 = wSpe → r474.x21 = word64OfBytesLE bs40 0 → r474.x23 = word64OfBytesLE (bs40.drop 8) 0 → SimdCsEq rb0 r474 →
      let spF := rb0.sp - 3040#64
      Reaches onExit (pl.atomAddr encryptAtom.id + 0x474#64)
        (ctx ∗ regsOwn r474 ∗ StackBelow spF rem ∗ ptsToUninit (spF + 0x580#64) 248 ∗ ptsToUninit (spF + 0x930#64) 24 ∗
          ptsToU128 (spF + 0x9d0#64) .full (word128OfBytesLE (bs40.drop 16) 0) ∗ ptsToU64 (spF + 0x9e0#64) .full (word64OfBytesLE (bs40.drop 32) 0) ∗
          ((ptsToU64 (sretPtr + 8#64) .full wSpe ∗ ptsTo (sretPtr + 16#64) .full bs40) -∗ SignalProtocolErrorAnyOwn m.Block (sretPtr + 8#64) .full) ∗ Frame) post) :
    let spF := rb0.sp - 3040#64
    Reaches onExit (pl.atomAddr encryptAtom.id + 0x9ac#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ PreKeySignalMessageResultOwn m.Block (spF + 0x580#64) .full (.error err) ∗
        ptsToUninit (spF + 0x930#64) 16 ∗ ptsToUninit (spF + 0x940#64) 8 ∗ ptsToUninit (spF + 0x9d0#64) 16 ∗ ptsToUninit (spF + 0x9e0#64) 8 ∗ Frame) post := by
  have hcode := ctx_encrypt_code hctx; have _ := hcode; have _ := hsp0; have _ := hf_le; intro spF
  have hr : rb = { rb with sp := spF, x19 := sretPtr, x22 := spF + 0x8b8#64, x25 := spF + 0x580#64, x26 := spF + 0x9d0#64, x28 := spF + 0x4a0#64 } := by
    cases rb; simp_all only [spF]
  rw [hr]; dsimp only [PreKeySignalMessageResultOwn]; sym_open_inv as ⟨tail192, _, hl192⟩
  refine reaches_apply_sub (Entails.trans speOwn_to_any (relocHead_speAny m.Block (spF + 0x588#64) (sretPtr + 8#64) (by bv_omega))) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨wSpe, bs40, _, hl40⟩
  refine reaches_apply_sub (split_ptsTo_40_off8 (spF + 0x588#64) hl40) (by sep_frame; exact Entails.rfl) ?_
  dsimp only [spF]; sym_steps to 0x474; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  f_u64 ((rb0.sp - 3040#64) + 0x580#64); f_u64 ((rb0.sp - 3040#64) + 0x588#64); f_u64 ((rb0.sp - 3040#64) + 0x590#64); f_u64 ((rb0.sp - 3040#64) + 0x598#64)
  f_u128 ((rb0.sp - 3040#64) + 0x5a0#64); f_u64 ((rb0.sp - 3040#64) + 0x5b0#64); f_pts ((rb0.sp - 3040#64) + 0x5b8#64) 192 hl192
  f_u128 ((rb0.sp - 3040#64) + 0x930#64); f_pts ((rb0.sp - 3040#64) + 0x940#64) 8 rfl
  merge_seg ((rb0.sp - 3040#64) + 0x580#64) [8, 8, 8, 8, 16, 8, 192]; merge_seg ((rb0.sp - 3040#64) + 0x930#64) [16, 8]
  sym_bind_regs r474; exact Reaches.mono_pre (by dsimp only [ptsToU128, ptsToU64]; sep_cancel) (hcont r474 wSpe bs40 hl40 rfl rfl rfl rfl rfl rfl rfl (by dsimp only [SimdCsEq, r474]; exact hsimd))

private def enc9acAtom : CodeAtom :=
  { id := { unit := "__enc_sub", idx := 0x9ac }, align := 4, relocs := [], bytes := [
      0xf942c3e8#32, 0x3dc00b20#32, 0xf942c7fb#32, 0xf942dbe9#32, 0xf942cbf5#32, 0xf942cff7#32, 0xb100051f#32, 0x3c8782c0#32, 0xf904a3e9#32, 0x54001580#32, 0x3ccb8320#32, 0x3ccc8321#32, 0x910ca7e9#32, 0x3ccd8322#32,
      0xf901bbe8#32, 0x910163e8#32, 0x3c8ff120#32, 0x910ce7e9#32, 0x3cce8320#32, 0x3c8ff121#32, 0x910d27e9#32, 0x3cc78321#32, 0x3c8ff122#32, 0x910d67e9#32, 0x3cc98322#32, 0x3c8ff120#32, 0x3cc88320#32, 0x910ba7e9#32,
      0x3c8ff121#32, 0x910be7e9#32, 0x3cc38321#32, 0x3c8ff120#32, 0x3cca8320#32, 0x910c27e9#32, 0x3c8ff122#32, 0x910c67e9#32, 0x3cc58322#32, 0x3c8ff120#32, 0x3cc48320#32, 0x910aa7e9#32, 0x3c8ff121#32, 0x910ae7e9#32,
      0x910ce108#32, 0x3c8ff120#32, 0x3cc68320#32, 0x910b27e9#32, 0x3c8ff122#32, 0x910b67e9#32, 0x3c8ff120#32, 0x3cc782c0#32, 0xf944a3e9#32, 0xf901bffb#32, 0xf901c3f5#32, 0xf901c7f7#32, 0x3d800100#32, 0xf901d3e9#32 ].flatMap leBytes32 }
set_option maxRecDepth 100000 in
private theorem enc9acAtom_ok : checkSubCodeAtom encryptAtom enc9acAtom 0x9ac = true := by decide

set_option maxHeartbeats 400000 in
private theorem encrypt_pksm_ok_9ac {rb0 rb : MachineRegs} {rem : Nat} {sretPtr : BitVec 64}
    {pm : PreKeySignalMessage} {serAddrs : Option (List (BitVec 8))} {post : BitVec 64 → SepProp}
    (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3040 ≤ rb0.sp.toNat)
    (hsp : rb.sp = rb0.sp - 3040#64) (hx19 : rb.x19 = sretPtr) (hx20 : rb.x20 = (rb0.sp - 3040#64) + 0x58#64)
    (hx22 : rb.x22 = (rb0.sp - 3040#64) + 0x8b8#64) (hx25 : rb.x25 = (rb0.sp - 3040#64) + 0x580#64)
    (hx26 : rb.x26 = (rb0.sp - 3040#64) + 0x9d0#64) (hx28 : rb.x28 = (rb0.sp - 3040#64) + 0x4a0#64) (hsimd : SimdCsEq rb0 rb)
    (hcont : ∀ rA8c : MachineRegs, rA8c.sp = rb0.sp - 3040#64 → rA8c.x19 = sretPtr → rA8c.x20 = (rb0.sp - 3040#64) + 0x58#64 →
      rA8c.x25 = (rb0.sp - 3040#64) + 0x580#64 → rA8c.x26 = (rb0.sp - 3040#64) + 0x9d0#64 → rA8c.x28 = (rb0.sp - 3040#64) + 0x4a0#64 → SimdCsEq rb0 rA8c →
      let spF := rb0.sp - 3040#64
      Reaches onExit (pl.atomAddr encryptAtom.id + 0xa8c#64)
        (ctx ∗ regsOwn rA8c ∗ StackBelow spF rem ∗ CiphertextMessageOwn m.Block (spF + 0x370#64) .full (.preKey pm serAddrs) ∗
          ptsToUninit (spF + 0x580#64) 248 ∗ ptsToUninit (spF + 0x930#64) 24 ∗ Frame) post) :
    let spF := rb0.sp - 3040#64
    Reaches onExit (pl.atomAddr encryptAtom.id + 0x9ac#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit (spF + 0x370#64) 248 ∗
        PreKeySignalMessageResultOwn m.Block (spF + 0x580#64) .full (.ok (pm, serAddrs)) ∗
        ptsToUninit (spF + 0x930#64) 16 ∗ ptsToUninit (spF + 0x940#64) 8 ∗ Frame) post := by
  have _ := hsp0; intro spF; let plSub := shiftAtomPl pl encryptAtom.id enc9acAtom.id 0x9ac
  have hsub : ctx ⊢ CodeAtomLoaded enc9acAtom plSub := Entails.trans (ctx_encrypt_code hctx) (codeAtomLoaded_subAtom enc9acAtom_ok)
  refine reaches_pers_extract hsub ?_; rw [show pl.atomAddr encryptAtom.id + 0x9ac#64 = plSub.atomAddr enc9acAtom.id from (shiftAtomPl_atomAddr_self pl encryptAtom.id enc9acAtom.id 0x9ac).symm]
  have hr : rb = { rb with sp := spF, x19 := sretPtr, x20 := spF + 0x58#64, x22 := spF + 0x8b8#64, x25 := spF + 0x580#64, x26 := spF + 0x9d0#64, x28 := spF + 0x4a0#64 } := by
    cases rb; simp_all only [spF]
  rw [hr]; dsimp only [PreKeySignalMessageResultOwn]
  refine reaches_apply_sub (relocHead_pksm m.Block pm serAddrs (spF + 0x580#64) (spF + 0x370#64) (by dsimp only [spF]; bv_omega)) (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨w0, bs240, hw0, hl240⟩; have hw0_ne := isVecCapWord_add_one_ne_zero hw0
  refine reaches_apply_sub (Entails.of_eq (split_ptsTo_240 (spF + 0x588#64) hl240)) (by sep_frame; exact Entails.rfl)
    (reaches_apply_sub (Entails.of_eq (split_ptsTo_48_hdr (spF + 0x588#64) (bs := bs240.take 48) (by rw [List.length_take, hl240]; decide))) (by sep_frame; exact Entails.rfl) ?_)
  split_seg (spF + 0x370#64) [8, 8, 8, 8, 16, 8, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16]
  dsimp only [Words192At, spF]; sym_steps to 0x24; sym_branch hcmn
  · exact False.elim (hw0_ne (beq_iff_eq.mp hcmn))
  · sym_steps to 0xe0
    rw [show plSub.atomAddr enc9acAtom.id + 0xe0#64 = pl.atomAddr encryptAtom.id + 0xa8c#64 by dsimp only [plSub]; rw [shiftAtomPl_atomAddr_self]; bv_omega]
    have hdst48 := (split_ptsTo_48_hdr ((rb0.sp - 3040#64) + 0x378#64) (bs := bs240.take 48) (by rw [List.length_take, hl240]; decide)).symm
    have hdst240 := (split_ptsTo_240 ((rb0.sp - 3040#64) + 0x378#64) hl240).symm
    dsimp only [Words192At, ptsToU128, ptsToU64] at hdst48 hdst240; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hdst48 hdst240
    refine reaches_apply_sub (Entails.of_eq hdst48) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl)
      (reaches_apply_sub (Entails.of_eq hdst240) (by sep_frame; exact Entails.rfl) ?_)
    have hcm_pack : ((ptsToU64 ((rb0.sp - 3040#64) + 0x370#64) .full w0 ∗ ptsTo ((rb0.sp - 3040#64) + 0x378#64) .full bs240) ∗
        ((ptsToU64 ((rb0.sp - 3040#64) + 0x370#64) .full w0 ∗ ptsTo ((rb0.sp - 3040#64) + 0x378#64) .full bs240) -∗ PreKeySignalMessageOwn m.Block ((rb0.sp - 3040#64) + 0x370#64) .full pm serAddrs)) ⊢
        CiphertextMessageOwn m.Block ((rb0.sp - 3040#64) + 0x370#64) .full (.preKey pm serAddrs) := sepImp_mp_swap _ _
    refine reaches_apply_sub hcm_pack (by dsimp only [ptsToU64]; simp only [sepConj_assoc]; sep_frame; exact Entails.rfl) ?_
    have hsrc48 := (split_ptsTo_48_hdr ((rb0.sp - 3040#64) + 0x588#64) (bs := bs240.take 48) (by rw [List.length_take, hl240]; decide)).symm
    have hsrc240 := (split_ptsTo_240 ((rb0.sp - 3040#64) + 0x588#64) hl240).symm
    dsimp only [Words192At, ptsToU128, ptsToU64] at hsrc48 hsrc240; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hsrc48 hsrc240
    refine reaches_apply_sub (Entails.of_eq hsrc48) (by dsimp (config := { failIfUnchanged := false }) only [ptsToU128, ptsToU64]; sep_frame; exact Entails.rfl)
      (reaches_apply_sub (Entails.of_eq hsrc240) (by sep_frame; exact Entails.rfl) ?_)
    f_u64 ((rb0.sp - 3040#64) + 0x580#64); f_pts ((rb0.sp - 3040#64) + 0x588#64) 240 hl240
    f_u128 ((rb0.sp - 3040#64) + 0x930#64); f_pts ((rb0.sp - 3040#64) + 0x940#64) 8 rfl
    merge_seg ((rb0.sp - 3040#64) + 0x580#64) [8, 240]; merge_seg ((rb0.sp - 3040#64) + 0x930#64) [16, 8]
    sym_bind_regs rA8c; exact Reaches.mono_pre (by sep_cancel) (hcont rA8c rfl rfl rfl rfl rfl rfl (by dsimp only [SimdCsEq, rA8c]; exact hsimd))

private theorem peek_otr_ik_ver (block : BitVec 64 → Nat → SepProp) (p : BitVec 64) (otr : OutgoingTripleRatchet (List (BitVec 8))) :
    let ikBs := otr.localIdentityKey.publicKey.bytes.toList
    OutgoingTripleRatchetOwn block p .full otr ⊢
      ptsToU128 (p + 0x58#64) .full (word128OfBytesLE ikBs 0) ∗ ptsToU128 (p + 0x68#64) .full (word128OfBytesLE (ikBs.drop 16) 0) ∗
      ptsToU8 (p + 0xc0#64) .full otr.sessionVersion ∗
      ((ptsToU128 (p + 0x58#64) .full (word128OfBytesLE ikBs 0) ∗ ptsToU128 (p + 0x68#64) .full (word128OfBytesLE (ikBs.drop 16) 0) ∗
        ptsToU8 (p + 0xc0#64) .full otr.sessionVersion) -∗ OutgoingTripleRatchetOwn block p .full otr) := by
  intro ikBs; unfold OutgoingTripleRatchetOwn; refine sepExists_elim fun pad => pure_sepConj_elim_left fun ⟨hp200, hl7⟩ => ?_
  have hik : IdentityKeyAt (p + 0x58#64) .full otr.localIdentityKey =
      (ptsToU128 (p + 0x58#64) .full (word128OfBytesLE ikBs 0) ∗ ptsToU128 (p + 0x68#64) .full (word128OfBytesLE (ikBs.drop 16) 0)) := by
    dsimp only [IdentityKeyAt, ikBs]; rw [pubkey_eq_u128_pair (p + 0x58#64) otr.localIdentityKey.publicKey (by clear * - hp200; bv_omega), add_off p 0x58#64 16#64 0x68#64]
  rw [hik]
  let Rest := RustVecU8Own block p .full otr.pqrState ∗ KeyPairAt (p + 0x18#64) .full otr.senderRatchetKey ∗
    IdentityKeyAt (p + 0x78#64) .full otr.remoteIdentityKey ∗ ChainKeyAt (p + 0x98#64) .full otr.senderChainKey ∗
    ptsToU32 (p + 0xbc#64) .full otr.previousCounter ∗ ptsTo (p + 0xc1#64) .full pad
  refine Entails.trans (by dsimp only [Rest]; sep_perm : _ ⊢ ptsToU128 (p + 0x58#64) .full (word128OfBytesLE ikBs 0) ∗ ptsToU128 (p + 0x68#64) .full (word128OfBytesLE (ikBs.drop 16) 0) ∗ ptsToU8 (p + 0xc0#64) .full otr.sessionVersion ∗ Rest) ?_
  refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_)))
  refine Entails.trans ?_ (sepExists_intro _ pad); dsimp only [Rest]; rw [pure_eq_emp ⟨hp200, hl7⟩, emp_sepConj]; sep_cancel

set_option maxHeartbeats 400000 in
private theorem encrypt_prekey_otr_err_8e0 {rb0 rb : MachineRegs} {rem pa' sa' : Nat}
    {sretPtr ptPtr ptLen remotePtr localPtr sessPtr idPtr futPtr0 futVt0 wakerVt : BitVec 64}
    {sd : ProtoSessionData} {otr : OutgoingTripleRatchet (List (BitVec 8))} {remoteIk : IdentityKey}
    {err : SignalProtocolError} {kyberOpt : Option KyberPayload} {bk : PublicKey} {spkId wOpkId : BitVec 32}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3040 ≤ rb0.sp.toNat) (hrem : 96 + m.freeStackNeed ≤ rem)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_248 : sretPtr.toNat + 248 ≤ 2 ^ 64)
    (hsp : rb.sp = rb0.sp - 3040#64) (hx19 : rb.x19 = sretPtr) (hx25 : rb.x25 = (rb0.sp - 3040#64) + 0x580#64)
    (hx26 : rb.x26 = (rb0.sp - 3040#64) + 0x9d0#64) (hx28 : rb.x28 = (rb0.sp - 3040#64) + 0x4a0#64) (hx29 : rb.x29 = (rb0.sp - 3040#64) + 0xb80#64) (hsimd : SimdCsEq rb0 rb)
    (hwand : PollReadyCiphertextResultOwn m.Block sretPtr none ∗ m.Heap pa' sa' ∗ Frame ⊢ Out) :
    let spF := rb0.sp - 3040#64
    Reaches onExit (pl.atomAddr encryptAtom.id + 0x8e0#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 248 ∗ ptsToUninit spF 0x14 ∗
        ptsToU32 (spF + 0x14#64) .full sd.localRegistrationId ∗ ptsToUninit (spF + 0x18#64) 0x0c ∗ ptsToU32 (spF + 0x24#64) .full spkId ∗
        ptsToUninit (spF + 0x28#64) 0x0c ∗ ptsToU32 (spF + 0x34#64) .full wOpkId ∗
        ptsToU64 (spF + 0x38#64) .full (spF + 0x288#64) ∗ ptsToU64 (spF + 0x40#64) .full (spF + 0x350#64) ∗
        ptsToU64 (spF + 0x48#64) .full (spF + 0xc0#64) ∗ ptsToU64 (spF + 0x50#64) .full (spF + 0x128#64) ∗
        EncryptLocals pl spF ptPtr ptLen remotePtr localPtr sessPtr idPtr ∗ RustVecVecU8Own m.Block (spF + 0x110#64) .full [] ∗
        SessionStructureOwn m.Block (spF + 0x128#64) .full (pops.otrSessionAfter sd) ∗ ptsToU64 (spF + 0x280#64) .full (spF + 0x128#64) ∗
        OutgoingTripleRatchetOwn m.Block (spF + 0x288#64) .full otr ∗ IdentityKeyAt (spF + 0x350#64) .full remoteIk ∗
        ptsToUninit (spF + 0x370#64) 248 ∗ EncryptPollSlots spF 1#8 futPtr0 futVt0 wakerVt ∗ ptsToUninit (spF + 0x4a0#64) 216 ∗
        ptsToUninit (spF + 0x578#64) 8 ∗ SignalMessageResultOwn m.Block (spF + 0x580#64) .full (.error err) ∗
        ptsToUninit (spF + 0x5f8#64) 0x2a8 ∗ OptKyberPayloadOwn m.Block (spF + 0x8a0#64) .full kyberOpt ∗
        ptsToUninit (spF + 0x8b8#64) 0x1fc ∗ PublicKeyAt (spF + 0xab4#64) .full bk ∗ ptsToUninit (spF + 0xad4#64) 0xac ∗
        SavedRegs96 (spF + 0xb80#64) rb0 ∗ m.Heap pa' sa' ∗ Frame) (EncryptExitPost rb0 rem Out) := by
  have hcode := ctx_encrypt_code hctx; have _ := hcode; intro spF; unfold EncryptExitPost
  dsimp only [SignalMessageResultOwn]; sym_open_inv as ⟨tail64, _, htail64⟩
  refine reaches_apply_sub (Entails.trans speOwn_to_any (relocHead_speAny m.Block (spF + 0x588#64) (sretPtr + 8#64) (by bv_omega))) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨wSpe, bs40, _, hl40⟩
  refine reaches_apply_sub (split_ptsTo_40_off8 (spF + 0x588#64) hl40) (by sep_frame; exact Entails.rfl) ?_
  split_seg (spF + 0x8b8#64) [0x118, 16, 8, 192, 12]; split_seg (spF + 0xad4#64) [0x2c, 16, 8, 0x68]
  have hr : rb = { rb with sp := spF, x19 := sretPtr, x25 := spF + 0x580#64, x26 := spF + 0x9d0#64, x28 := spF + 0x4a0#64, x29 := spF + 0xb80#64 } := by
    cases rb; simp_all only [spF]
  rw [hr]; dsimp only [spF]; sym_steps to 0xc54; sym_bind_regs rC54
  have hx10_c : rC54.x10 = (rb0.sp - 3040#64) + 0xb00#64 := by dsimp only [rC54]; clear * -; bv_omega
  refine Reaches.mono_pre (by dsimp only [ptsToU128, ptsToU64]; sep_frame; exact Entails.rfl)
    (encrypt_c54_to_474 (rb0 := rb0) (rb := rC54) (rem := rem) (pa' := pa') (sa' := sa')
      (sretPtr := sretPtr) (w21 := word64OfBytesLE bs40 0) (w23 := word64OfBytesLE (bs40.drop 8) 0) (w27 := wSpe)
      (q16 := word128OfBytesLE (bs40.drop 16) 0) (w32 := word64OfBytesLE (bs40.drop 32) 0) (kyberOpt := kyberOpt)
      hpl hctx hm hs hsp0 hf_le (by omega) rfl hx10_c rfl rfl rfl rfl rfl rfl rfl (by dsimp only [SimdCsEq, rC54]; exact hsimd) ?_)
  intro r474 gsp gx19 gx21 gx23 gx26 gx27 gx28 gsimd spF1; dsimp only [spF1]
  f_u32 ((rb0.sp - 3040#64) + 0x14#64); f_u32 ((rb0.sp - 3040#64) + 0x24#64); f_u32 ((rb0.sp - 3040#64) + 0x34#64)
  f_u64 ((rb0.sp - 3040#64) + 0x38#64); f_u64 ((rb0.sp - 3040#64) + 0x40#64); f_u64 ((rb0.sp - 3040#64) + 0x48#64)
  f_id32 ((rb0.sp - 3040#64) + 0x350#64) remoteIk
  f_u64 ((rb0.sp - 3040#64) + 0x580#64); f_u64 ((rb0.sp - 3040#64) + 0x588#64); f_u64 ((rb0.sp - 3040#64) + 0x590#64); f_u64 ((rb0.sp - 3040#64) + 0x598#64)
  f_u128 ((rb0.sp - 3040#64) + 0x5a0#64); f_u64 ((rb0.sp - 3040#64) + 0x5b0#64); f_pts ((rb0.sp - 3040#64) + 0x5b8#64) 64 htail64
  refine reaches_forget_ptsTo_len ((rb0.sp - 3040#64) + 0xab4#64) 32 bk.bytes.property (by dsimp only [PublicKeyAt, List.Vector.toList]; sym_open_inv; sep_frame; exact Entails.rfl) ?_
  merge_seg (rb0.sp - 3040#64) [0x14, 4, 0x0c, 4, 0x0c, 4, 8, 8, 8]
  merge_seg ((rb0.sp - 3040#64) + 0x350#64) [32, 248]
  merge_seg ((rb0.sp - 3040#64) + 0x578#64) [8, 8, 8, 8, 8, 16, 8, 64, 0x2a8, 24, 0x118]
  merge_seg ((rb0.sp - 3040#64) + 0xaa8#64) [12, 32, 0x2c, 24, 0x68]
  exact Reaches.mono_pre (by dsimp only [OptOtrSlotOwn, ptsToU64]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_cancel)
    (encrypt_cleanup_err (m := m) (rb := r474) (pa := pa') (sa := sa') (ptPtr := ptPtr) (ptLen := ptLen)
      (remotePtr := remotePtr) (localPtr := localPtr) (sessPtr := sessPtr) (idPtr := idPtr) (futPtr := futPtr0) (futVt := futVt0)
      (wakerVt := wakerVt) (w280 := (rb0.sp - 3040#64) + 0x128#64) (sdCur := pops.otrSessionAfter sd) (otrOpt := some otr) (bs40 := bs40)
      (SpeHeap := (ptsToU64 (sretPtr + 8#64) .full wSpe ∗ ptsTo (sretPtr + 16#64) .full bs40) -∗ SignalProtocolErrorAnyOwn m.Block (sretPtr + 8#64) .full)
      (Frame := Frame) hpl hctx hs.runtimeCtx hm hsp0 hf_le hrem hsret_al hsret_248 hl40 gsp gx19 gx26 gx28 gx21 gx23 gsimd (by rw [gx27]; exact sepImp_mp_swap _ _) hwand)

private def enc90cAtom : CodeAtom :=
  { id := { unit := "__enc_sub", idx := 0x90c }, align := 4, relocs := [], bytes := [
      0x3cc38320#32, 0xf9045fe8#32, 0x911f67e9#32, 0xf85903a8#32, 0x3cc48321#32, 0x912543e5#32, 0x3c8382c0#32, 0x3cc68320#32,
      0xd10283a6#32, 0xf90477e8#32, 0xf9445be8#32, 0xd10203a7#32, 0x3c8682c0#32, 0x3dc00140#32, 0x2a1803e2#32, 0x3cc58322#32,
      0x3c8482c1#32, 0x3ccf4341#32, 0x3c8ff120#32, 0x910163e9#32, 0x3dc0cb20#32, 0xf904b3e8#32, 0x910a2128#32, 0x9122e3e9#32,
      0x3c8982c0#32, 0x3cce4340#32, 0x394d23e0#32, 0x3c8582c2#32, 0xb94017e1#32, 0xb94037e3#32, 0xad088740#32, 0xb94027e4#32,
      0xf90463fb#32, 0xad400102#32, 0x911603e8#32, 0xf90467f5#32, 0xf9046bf7#32 ].flatMap leBytes32 }
set_option maxRecDepth 100000 in
private theorem enc90cAtom_ok : checkSubCodeAtom encryptAtom enc90cAtom 0x90c = true := by decide

set_option maxHeartbeats 400000 in
private theorem encrypt_prekey_step_8e0_to_9a8 {rb0 rb : MachineRegs} {sretPtr : BitVec 64} {regId spkId wOpkId : BitVec 32}
    {opkId : Option (BitVec 32)} {otr' : OutgoingTripleRatchet (List (BitVec 8))} {sm : SignalMessage} {serAddrs : Option (List (BitVec 8))}
    {kyberOpt : Option KyberPayload} {bk : PublicKey} {post : BitVec 64 → SepProp}
    (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3040 ≤ rb0.sp.toNat) (hwOpkId : ∀ id, opkId = some id → wOpkId = id)
    (hsp : rb.sp = rb0.sp - 3040#64) (hx19 : rb.x19 = sretPtr) (hx20 : rb.x20 = (rb0.sp - 3040#64) + 0x58#64)
    (hx22 : rb.x22 = (rb0.sp - 3040#64) + 0x8b8#64) (hx24 : rb.x24 = (if opkId.isSome then 1#64 else 0#64))
    (hx25 : rb.x25 = (rb0.sp - 3040#64) + 0x580#64) (hx26 : rb.x26 = (rb0.sp - 3040#64) + 0x9d0#64)
    (hx28 : rb.x28 = (rb0.sp - 3040#64) + 0x4a0#64) (hx29 : rb.x29 = (rb0.sp - 3040#64) + 0xb80#64) (hsimd : SimdCsEq rb0 rb)
    (hcont : ∀ rCall : MachineRegs, rCall.sp = rb0.sp - 3040#64 → rCall.x8 = (rb0.sp - 3040#64) + 0x580#64 →
      rCall.x0.truncate 8 = otr'.sessionVersion → rCall.x1.truncate 32 = regId →
      rCall.x2.truncate 32 = (if opkId.isSome then 1#32 else 0#32) → (∀ id, opkId = some id → rCall.x3.truncate 32 = id) →
      rCall.x4.truncate 32 = spkId → rCall.x5 = (rb0.sp - 3040#64) + 0x950#64 → rCall.x6 = (rb0.sp - 3040#64) + 0xae0#64 → rCall.x7 = (rb0.sp - 3040#64) + 0xb00#64 →
      rCall.x19 = sretPtr → rCall.x20 = (rb0.sp - 3040#64) + 0x58#64 → rCall.x22 = (rb0.sp - 3040#64) + 0x8b8#64 →
      rCall.x25 = (rb0.sp - 3040#64) + 0x580#64 → rCall.x26 = (rb0.sp - 3040#64) + 0x9d0#64 → rCall.x28 = (rb0.sp - 3040#64) + 0x4a0#64 → rCall.x29 = (rb0.sp - 3040#64) + 0xb80#64 → SimdCsEq rb0 rCall →
      let spF := rb0.sp - 3040#64
      Reaches onExit (pl.atomAddr encryptAtom.id + 0x9a8#64)
        (ctx ∗ regsOwn rCall ∗ ptsToU64 spF .full (spF + 0x8b8#64) ∗ ptsToUninit (spF + 8#64) 0x0c ∗
          ptsToU32 (spF + 0x14#64) .full regId ∗ ptsToU32 (spF + 0x24#64) .full spkId ∗ ptsToU32 (spF + 0x34#64) .full wOpkId ∗
          OutgoingTripleRatchetOwn m.Block (spF + 0x288#64) .full otr' ∗ ptsToUninit (spF + 0x580#64) 248 ∗ ptsToUninit (spF + 0x678#64) 0x240 ∗
          SignalMessageOwn m.Block (spF + 0x8b8#64) .full sm serAddrs ∗ ptsToUninit (spF + 0x930#64) 16 ∗ ptsToUninit (spF + 0x940#64) 8 ∗ ptsToUninit (spF + 0x948#64) 8 ∗
          OptKyberPayloadOwn m.Block (spF + 0x950#64) .full kyberOpt ∗ ptsToUninit (spF + 0x968#64) 0x178 ∗
          PublicKeyAt (spF + 0xae0#64) .full bk ∗ IdentityKeyAt (spF + 0xb00#64) .full otr'.localIdentityKey ∗ ptsToUninit (spF + 0xb20#64) 0x60 ∗ Frame) post) :
    let spF := rb0.sp - 3040#64
    Reaches onExit (pl.atomAddr encryptAtom.id + 0x8e0#64)
      (ctx ∗ regsOwn rb ∗ ptsToUninit spF 0x14 ∗ ptsToU32 (spF + 0x14#64) .full regId ∗ ptsToU32 (spF + 0x24#64) .full spkId ∗ ptsToU32 (spF + 0x34#64) .full wOpkId ∗
        OutgoingTripleRatchetOwn m.Block (spF + 0x288#64) .full otr' ∗ SignalMessageResultOwn m.Block (spF + 0x580#64) .full (.ok (sm, serAddrs)) ∗
        ptsToUninit (spF + 0x5f8#64) 0x2a8 ∗ OptKyberPayloadOwn m.Block (spF + 0x8a0#64) .full kyberOpt ∗
        ptsToUninit (spF + 0x8b8#64) 0x1fc ∗ PublicKeyAt (spF + 0xab4#64) .full bk ∗ ptsToUninit (spF + 0xad4#64) 0xac ∗ Frame) post := by
  have hcode := ctx_encrypt_code hctx; have _ := hcode; have _ := hsp0; intro spF; dsimp only [SignalMessageResultOwn]
  refine reaches_apply_sub (relocHead_signalMessage m.Block sm serAddrs (spF + 0x580#64) (spF + 0x8b8#64) (by dsimp only [spF]; clear * - hf_le; bv_omega)) (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨w0, bs112, hw0, hl112⟩; have hw0_ne := isVecCapWord_add_one_ne_zero hw0
  refine reaches_apply_sub (Entails.of_eq (split_ptsTo_112 (spF + 0x588#64) hl112)) (by sep_frame; exact Entails.rfl)
    (reaches_apply_sub (Entails.of_eq (split_ptsTo_48_hdr (spF + 0x588#64) (bs := bs112.take 48) (by rw [List.length_take, hl112]; decide))) (by sep_frame; exact Entails.rfl) ?_)
  refine reaches_apply_sub (reloc_optKyberPayload m.Block .full kyberOpt (spF + 0x8a0#64) (spF + 0x950#64) (by dsimp only [spF]; clear * - hf_le; bv_omega)) (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨bsKyb24, hlKyb24⟩
  have hkyb_sp : ptsTo (spF + 0x8a0#64) .full bsKyb24 = (ptsToU128 (spF + 0x8a0#64) .full (word128OfBytesLE bsKyb24 0) ∗ ptsToU64 (spF + 0x8b0#64) .full (word64OfBytesLE (bsKyb24.drop 16) 0)) := by
    rw [split_ptsTo_word128 (spF + 0x8a0#64) (n := 8) hlKyb24, add_off spF 0x8a0#64 16#64 0x8b0#64, ptsTo_eq_u64 _ (by simp [hlKyb24])]
  have hbk_sp : PublicKeyAt (spF + 0xab4#64) .full bk = (ptsToU128 (spF + 0xab4#64) .full (word128OfBytesLE bk.bytes.toList 0) ∗ ptsToU128 (spF + 0xac4#64) .full (word128OfBytesLE (bk.bytes.toList.drop 16) 0)) := by
    rw [pubkey_eq_u128_pair (spF + 0xab4#64) bk (by dsimp only [spF]; clear * - hf_le; bv_omega), add_off spF 0xab4#64 16#64 0xac4#64]
  refine reaches_apply_sub (Entails.of_eq hkyb_sp) (by sep_frame; exact Entails.rfl)
    (reaches_apply_sub (Entails.of_eq hbk_sp) (by sep_frame; exact Entails.rfl) (reaches_apply_sub (peek_otr_ik_ver m.Block (spF + 0x288#64) otr') (by sep_frame; exact Entails.rfl) ?_))
  simp only [add_off spF 0x288#64 0x58#64 0x2e0#64, add_off spF 0x288#64 0x68#64 0x2f0#64, add_off spF 0x288#64 0xc0#64 0x348#64]
  split_seg (spF + 0x8b8#64) [8, 8, 8, 8, 16, 8, 16, 16, 16, 16, 16, 8, 8, 16, 8, 0x14c]
  split_seg (spF + 0xad4#64) [12, 32, 16, 8, 8, 0x60]; split_seg spF [8, 0x0c]
  have hr : rb = { rb with sp := spF, x19 := sretPtr, x20 := spF + 0x58#64, x22 := spF + 0x8b8#64, x24 := if opkId.isSome then 1#64 else 0#64, x25 := spF + 0x580#64, x26 := spF + 0x9d0#64, x28 := spF + 0x4a0#64, x29 := spF + 0xb80#64 } := by
    cases rb; simp_all only [spF]
  rw [hr]; dsimp only [spF]; sym_steps to 0x908; sym_branch hcmn
  · exact False.elim (hw0_ne (beq_iff_eq.mp hcmn))
  · let plSub := shiftAtomPl pl encryptAtom.id enc90cAtom.id 0x90c
    have hsub : ctx ⊢ CodeAtomLoaded enc90cAtom plSub := Entails.trans hcode (codeAtomLoaded_subAtom enc90cAtom_ok)
    refine reaches_pers_extract hsub ?_; rw [show pl.atomAddr encryptAtom.id + 0x90c#64 = plSub.atomAddr enc90cAtom.id from (shiftAtomPl_atomAddr_self pl encryptAtom.id enc90cAtom.id 0x90c).symm]
    sym_steps to 0x94
    rw [show plSub.atomAddr enc90cAtom.id + 0x94#64 = pl.atomAddr encryptAtom.id + 0x9a0#64 by dsimp only [plSub]; rw [shiftAtomPl_atomAddr_self]; bv_omega]
    f_u128 ((rb0.sp - 3040#64) + 0xb00#64); f_u64 ((rb0.sp - 3040#64) + 0xb10#64)
    merge_seg ((rb0.sp - 3040#64) + 0xb00#64) [16, 8, 8]; clean_ctx ctx
    rw [show (rb0.sp - 3040#64 + 0xb80#64) - 0x80#64 = (rb0.sp - 3040#64) + 0xb00#64 by clear * -; bv_omega]
    sym_steps to 0x9a8; sym_bind_regs rCall
    have hdst48 := (split_ptsTo_48_hdr ((rb0.sp - 3040#64) + 0x8c0#64) (bs := bs112.take 48) (by rw [List.length_take, hl112]; decide)).symm
    have hdst112 := (split_ptsTo_112 ((rb0.sp - 3040#64) + 0x8c0#64) hl112).symm
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hdst48 hdst112
    refine reaches_apply_sub (Entails.of_eq hdst48) (by dsimp (config := { failIfUnchanged := false }) only [ptsToU128, ptsToU64]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_apply_sub (Entails.of_eq hdst112) (by dsimp (config := { failIfUnchanged := false }) only [ptsToU128]; sep_frame; exact Entails.rfl) ?_
    refine reaches_apply_sub (sepImp_mp_swap (ptsToU64 ((rb0.sp - 3040#64) + 0x8b8#64) .full w0 ∗ ptsTo ((rb0.sp - 3040#64) + 0x8c0#64) .full bs112) (SignalMessageOwn m.Block ((rb0.sp - 3040#64) + 0x8b8#64) .full sm serAddrs)) (by dsimp (config := { failIfUnchanged := false }) only [ptsToU64]; simp only [sepConj_assoc]; sep_frame; exact Entails.rfl) ?_
    have hkyb_dst : (ptsToU128 ((rb0.sp - 3040#64) + 0x950#64) .full (word128OfBytesLE bsKyb24 0) ∗ ptsToU64 ((rb0.sp - 3040#64) + 0x960#64) .full (word64OfBytesLE (bsKyb24.drop 16) 0)) = ptsTo ((rb0.sp - 3040#64) + 0x950#64) .full bsKyb24 := by
      rw [split_ptsTo_word128 ((rb0.sp - 3040#64) + 0x950#64) (n := 8) hlKyb24, add_off _ 0x950#64 16#64 0x960#64, ptsTo_eq_u64 _ (by simp [hlKyb24])]
    refine reaches_apply_sub (Entails.of_eq hkyb_dst) (by dsimp (config := { failIfUnchanged := false }) only [ptsToU128, ptsToU64]; sep_frame; exact Entails.rfl) ?_
    refine reaches_apply_sub (sepImp_mp_swap (ptsTo ((rb0.sp - 3040#64) + 0x950#64) .full bsKyb24) (OptKyberPayloadOwn m.Block ((rb0.sp - 3040#64) + 0x950#64) .full kyberOpt)) (by simp only [sepConj_assoc]; sep_frame; exact Entails.rfl) ?_
    have hbk_dst : ptsTo ((rb0.sp - 3040#64) + 0xae0#64) .full (leBytes128 (word128OfBytesLE bk.bytes.toList 0) ++ leBytes128 (word128OfBytesLE (bk.bytes.toList.drop 16) 0)) = PublicKeyAt ((rb0.sp - 3040#64) + 0xae0#64) .full bk := by
      rw [← ptsToU128_pair_eq]; exact (pubkey_eq_u128_pair ((rb0.sp - 3040#64) + 0xae0#64) bk (by clear * - hf_le; bv_omega)).symm
    have hik_dst : ptsTo ((rb0.sp - 3040#64) + 0xb00#64) .full (leBytes128 (word128OfBytesLE otr'.localIdentityKey.publicKey.bytes.toList 0) ++ leBytes128 (word128OfBytesLE (otr'.localIdentityKey.publicKey.bytes.toList.drop 16) 0)) = IdentityKeyAt ((rb0.sp - 3040#64) + 0xb00#64) .full otr'.localIdentityKey := by
      dsimp only [IdentityKeyAt]; rw [← ptsToU128_pair_eq]; exact (pubkey_eq_u128_pair ((rb0.sp - 3040#64) + 0xb00#64) otr'.localIdentityKey.publicKey (by clear * - hf_le; bv_omega)).symm
    refine reaches_apply_sub (Entails.of_eq hbk_dst) (by sep_frame; exact Entails.rfl) (reaches_apply_sub (Entails.of_eq hik_dst) (by sep_frame; exact Entails.rfl) ?_)
    let OtrBorrow := ptsToU128 ((rb0.sp - 3040#64) + 0x2e0#64) .full (word128OfBytesLE otr'.localIdentityKey.publicKey.bytes.toList 0) ∗ ptsToU128 ((rb0.sp - 3040#64) + 0x2f0#64) .full (word128OfBytesLE (otr'.localIdentityKey.publicKey.bytes.toList.drop 16) 0) ∗ ptsToU8 ((rb0.sp - 3040#64) + 0x348#64) .full otr'.sessionVersion
    refine reaches_apply_sub (sepImp_mp_swap OtrBorrow (OutgoingTripleRatchetOwn m.Block ((rb0.sp - 3040#64) + 0x288#64) .full otr')) (by dsimp only [OtrBorrow, ptsToU128, ptsToU8]; simp only [sepConj_assoc]; sep_frame; exact Entails.rfl) ?_
    have hsrc48 := (split_ptsTo_48_hdr ((rb0.sp - 3040#64) + 0x588#64) (bs := bs112.take 48) (by rw [List.length_take, hl112]; decide)).symm
    have hsrc112 := (split_ptsTo_112 ((rb0.sp - 3040#64) + 0x588#64) hl112).symm
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hsrc48 hsrc112
    refine reaches_apply_sub (Entails.of_eq hsrc48) (by dsimp (config := { failIfUnchanged := false }) only [ptsToU128, ptsToU64]; sep_frame; exact Entails.rfl)
      (reaches_apply_sub (Entails.of_eq hsrc112) (by dsimp (config := { failIfUnchanged := false }) only [ptsToU128]; sep_frame; exact Entails.rfl) ?_)
    f_u64 ((rb0.sp - 3040#64) + 0x580#64); f_pts ((rb0.sp - 3040#64) + 0x588#64) 112 hl112
    f_u128 ((rb0.sp - 3040#64) + 0x8a0#64); f_u64 ((rb0.sp - 3040#64) + 0x8b0#64)
    f_u128 ((rb0.sp - 3040#64) + 0xab4#64); f_u128 ((rb0.sp - 3040#64) + 0xac4#64)
    split_seg ((rb0.sp - 3040#64) + 0x5f8#64) [128, 0x228]
    merge_seg ((rb0.sp - 3040#64) + 0x580#64) [8, 112, 128]; merge_seg ((rb0.sp - 3040#64) + 0x678#64) [0x228, 16, 8]; merge_seg ((rb0.sp - 3040#64) + 0x968#64) [0x14c, 16, 16, 12]
    have hr0 : rCall.x0.truncate 8 = otr'.sessionVersion := by dsimp only [rCall]; apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
    have hr2 : rCall.x2.truncate 32 = (if opkId.isSome then 1#32 else 0#32) := by dsimp only [rCall]; cases opkId <;> simp
    have hr3 : ∀ id, opkId = some id → rCall.x3.truncate 32 = id := fun id hid => by subst hid; dsimp only [rCall]; rw [hwOpkId id rfl]; exact truncate32_zeroExtend64 id
    exact Reaches.mono_pre (by dsimp only [ptsToU64, ptsToU32]; sep_cancel)
      (hcont rCall rfl rfl hr0 (truncate32_zeroExtend64 regId) hr2 hr3 (truncate32_zeroExtend64 spkId) rfl (by dsimp only [rCall]; bv_omega) rfl rfl rfl rfl rfl rfl rfl rfl (by dsimp only [SimdCsEq, rCall]; exact hsimd))

private theorem pksm_call_9a8 {rb : MachineRegs} {spF : BitVec 64} {rem pa' sa' : Nat} {ver : BitVec 8} {regId spkId : BitVec 32} {opkId : Option (BitVec 32)}
    {kyberOpt : Option KyberPayload} {bk : PublicKey} {ik : IdentityKey} {sm : SignalMessage} {serAddrs : Option (List (BitVec 8))} {post : BitVec 64 → SepProp}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hproto : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (hsp : rb.sp = spF) (hsp_al : spF.toNat % 16 = 0) (_ : spF.toNat + 8 ≤ 2 ^ 64) (hrem : pops.callStack ≤ rem)
    (hsret_al : (spF + 0x580#64).toNat % 8 = 0) (hsret_248 : (spF + 0x580#64).toNat + 248 ≤ 2 ^ 64)
    (hpksm_bnd : PksmNewBounded kyberOpt sm) (hpa : pops.callPhys ≤ pa') (hsa : pops.callSlots ≤ sa')
    (hx8 : rb.x8 = spF + 0x580#64) (hx0 : rb.x0.truncate 8 = ver) (hx1 : rb.x1.truncate 32 = regId)
    (hx2 : rb.x2.truncate 32 = (if opkId.isSome then 1#32 else 0#32)) (hx3 : ∀ id, opkId = some id → rb.x3.truncate 32 = id)
    (hx4 : rb.x4.truncate 32 = spkId) (hx5 : rb.x5 = spF + 0x950#64) (hx6 : rb.x6 = spF + 0xae0#64) (hx7 : rb.x7 = spF + 0xb00#64)
    (hcont : ∀ r9ac pa2 sa2, CalleeSavedPreserved rb r9ac → pa' - pops.callPhys ≤ pa2 → sa' - pops.callSlots ≤ sa2 →
      Reaches onExit (pl.atomAddr encryptAtom.id + 0x9ac#64)
        (ctx ∗ regsOwn r9ac ∗ StackBelow spF rem ∗ PreKeySignalMessageResultOwn m.Block (spF + 0x580#64) .full ((pops.pksmBuild ver regId opkId spkId kyberOpt bk ik sm).map (·, serAddrs)) ∗
          ptsToU64 spF .full (spF + 0x8b8#64) ∗ ptsToUninit (spF + 0x950#64) 24 ∗ PublicKeyAt (spF + 0xae0#64) .full bk ∗
          IdentityKeyAt (spF + 0xb00#64) .full ik ∗ ptsToUninit (spF + 0x8b8#64) 120 ∗ m.Heap pa2 sa2 ∗ Frame) post) :
    Reaches onExit (pl.atomAddr encryptAtom.id + 0x9a8#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit (spF + 0x580#64) 248 ∗ ptsToU64 spF .full (spF + 0x8b8#64) ∗
        OptKyberPayloadOwn m.Block (spF + 0x950#64) .full kyberOpt ∗ PublicKeyAt (spF + 0xae0#64) .full bk ∗
        IdentityKeyAt (spF + 0xb00#64) .full ik ∗ SignalMessageOwn m.Block (spF + 0x8b8#64) .full sm serAddrs ∗ m.Heap pa' sa' ∗ Frame) post := by
  have hcode := ctx_encrypt_code hctx; have hven := hpl.no_veneers encryptAtom.id 0x9a8; have _ := hcode; have _ := hven
  let rb' : MachineRegs := { rb with sp := spF, x8 := spF + 0x580#64, x5 := spF + 0x950#64, x6 := spF + 0xae0#64, x7 := spF + 0xb00#64 }
  have hrb : rb = rb' := by cases rb; dsimp only [rb'] at hsp hx8 hx5 hx6 hx7 ⊢; rw [hsp, hx8, hx5, hx6, hx7]
  refine reaches_apply_sub (Entails.of_eq (congrArg regsOwn hrb)) (by sep_frame; exact Entails.rfl) ?_
  cases opkId with
  | none =>
    have hx2' : rb'.x2.truncate 32 = 0#32 := hx2
    sym_call (hproto.pksm_new_ok (spF + 0x580#64) (spF + 0x950#64) (spF + 0xae0#64) (spF + 0xb00#64) (spF + 0x8b8#64) .full .full ver regId none spkId kyberOpt bk ik sm serAddrs pa' sa')
    have hcs0 : CalleeSavedPreserved rb _ := hrb ▸ ‹CalleeSavedPreserved rb' _›; sym_open_inv as ⟨pa2, sa2, hpa2, hsa2⟩; sym_bind_regs r9ac
    exact Reaches.mono_pre (by sep_cancel) (hcont r9ac pa2 sa2 { sp_eq := hsp.symm, d8_eq := hcs0.d8_eq, d9_eq := hcs0.d9_eq, d10_eq := hcs0.d10_eq, d11_eq := hcs0.d11_eq, d12_eq := hcs0.d12_eq, d13_eq := hcs0.d13_eq, d14_eq := hcs0.d14_eq, d15_eq := hcs0.d15_eq } hpa2 hsa2)
  | some id =>
    have hx2' : rb'.x2.truncate 32 = 1#32 := hx2; have hx3' : rb'.x3.truncate 32 = id := hx3 id rfl
    sym_call (hproto.pksm_new_ok (spF + 0x580#64) (spF + 0x950#64) (spF + 0xae0#64) (spF + 0xb00#64) (spF + 0x8b8#64) .full .full ver regId (some id) spkId kyberOpt bk ik sm serAddrs pa' sa')
    have hcs0 : CalleeSavedPreserved rb _ := hrb ▸ ‹CalleeSavedPreserved rb' _›; sym_open_inv as ⟨pa2, sa2, hpa2, hsa2⟩; sym_bind_regs r9ac
    exact Reaches.mono_pre (by sep_cancel) (hcont r9ac pa2 sa2 { sp_eq := hsp.symm, d8_eq := hcs0.d8_eq, d9_eq := hcs0.d9_eq, d10_eq := hcs0.d10_eq, d11_eq := hcs0.d11_eq, d12_eq := hcs0.d12_eq, d13_eq := hcs0.d13_eq, d14_eq := hcs0.d14_eq, d15_eq := hcs0.d15_eq } hpa2 hsa2)

set_option maxHeartbeats 400000 in
private theorem encrypt_prekey_ok_8e0 {rb0 rb : MachineRegs} {rem pa' sa' paOrig saOrig : Nat}
    {sretPtr ptPtr ptLen remotePtr localPtr sessPtr idPtr nextPtr futPtr0 futVt0 wakerVt : BitVec 64}
    {dqPt dqR dqL dqFs dqTape : Dfrac} {entries : FsPath → Option FsEntry} {ptext rName lName : List (BitVec 8)} {rDev lDev : BitVec 8}
    {chIdOwn chIdPeers chSess : DirChanges} {tape : List (BitVec 8)} {sd : ProtoSessionData}
    {otr otr' : OutgoingTripleRatchet (List (BitVec 8))} {sm : SignalMessage} {remoteIk : IdentityKey}
    {opkId : Option (BitVec 32)} {spkId wOpkId : BitVec 32} {kyberOpt : Option KyberPayload} {bk : PublicKey}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hproto : CliExtProtocol onExit pl ctx m F K pops abortPre) (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3040 ≤ rb0.sp.toNat) (hrem : 256 + m.mallocStackNeed + m.freeStackNeed + pops.callStack + sops.pollStack ≤ rem)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_248 : sretPtr.toNat + 248 ≤ 2 ^ 64)
    (hrem_ne : remotePtr ≠ 0#64) (hrem_al : remotePtr.toNat % 8 = 0) (hid_80 : idPtr.toNat + 80 ≤ 2 ^ 64)
    (hrName_le : rName.length ≤ 8180) (hval_id : DirValidRead entries identitiesDirBytes chIdPeers rName)
    (hch_peers : chIdPeers.length ≤ 64) (hch_sess : chSess.length ≤ 64)
    (hpksm_bnd : PksmNewBounded kyberOpt sm) (hser_bnd : sops.sessSerBounded [] (some (applyOtrProto otr' sd)))
    (hwOpkId : ∀ id, opkId = some id → wOpkId = id)
    (hpa' : 5430000 + pops.callPhys + sops.sessPollPhys + 2 * sops.pollPhys ≤ pa') (hsa' : 320 + pops.callSlots + sops.sessPollSlots + 2 * sops.pollSlots ≤ sa')
    (hpa_orig : paOrig ≤ pa' - (5430000 + pops.callPhys + sops.sessPollPhys + 2 * sops.pollPhys)) (hsa_orig : saOrig ≤ sa' - (320 + pops.callSlots + sops.sessPollSlots + 2 * sops.pollSlots))
    (hsp : rb.sp = rb0.sp - 3040#64) (hx19 : rb.x19 = sretPtr) (hx20 : rb.x20 = (rb0.sp - 3040#64) + 0x58#64)
    (hx22 : rb.x22 = (rb0.sp - 3040#64) + 0x8b8#64) (hx24 : rb.x24 = (if opkId.isSome then 1#64 else 0#64))
    (hx25 : rb.x25 = (rb0.sp - 3040#64) + 0x580#64) (hx26 : rb.x26 = (rb0.sp - 3040#64) + 0x9d0#64)
    (hx28 : rb.x28 = (rb0.sp - 3040#64) + 0x4a0#64) (hx29 : rb.x29 = (rb0.sp - 3040#64) + 0xb80#64) (hsimd : SimdCsEq rb0 rb)
    (hwand : EncryptEvalHwand m paOrig saOrig sretPtr ptPtr remotePtr localPtr sessPtr idPtr dqPt dqR dqL dqFs dqTape entries ptext rName lName rDev lDev Frame Out
      (match pops.pksmBuild otr'.sessionVersion sd.localRegistrationId opkId spkId kyberOpt bk otr'.localIdentityKey sm with
       | .error _ => .err | .ok pm => ratchetEncFinish sops entries rName rDev chIdOwn chIdPeers chSess [] sd (.preKey pm sm.addresses) remoteIk otr')) :
    let spF := rb0.sp - 3040#64
    Reaches onExit (pl.atomAddr encryptAtom.id + 0x8e0#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 248 ∗ ptsToUninit spF 0x14 ∗
        ptsToU32 (spF + 0x14#64) .full sd.localRegistrationId ∗ ptsToUninit (spF + 0x18#64) 0x0c ∗ ptsToU32 (spF + 0x24#64) .full spkId ∗
        ptsToUninit (spF + 0x28#64) 0x0c ∗ ptsToU32 (spF + 0x34#64) .full wOpkId ∗
        ptsToU64 (spF + 0x38#64) .full (spF + 0x288#64) ∗ ptsToU64 (spF + 0x40#64) .full (spF + 0x350#64) ∗
        ptsToU64 (spF + 0x48#64) .full (spF + 0xc0#64) ∗ ptsToU64 (spF + 0x50#64) .full (spF + 0x128#64) ∗
        EncryptLocals pl spF ptPtr ptLen remotePtr localPtr sessPtr idPtr ∗ RustVecVecU8Own m.Block (spF + 0x110#64) .full [] ∗
        SessionStructureOwn m.Block (spF + 0x128#64) .full (pops.otrSessionAfter sd) ∗ ptsToU64 (spF + 0x280#64) .full (spF + 0x128#64) ∗
        OutgoingTripleRatchetOwn m.Block (spF + 0x288#64) .full otr' ∗ IdentityKeyAt (spF + 0x350#64) .full remoteIk ∗
        ptsToUninit (spF + 0x370#64) 248 ∗ EncryptPollSlots spF 1#8 futPtr0 futVt0 wakerVt ∗ ptsToUninit (spF + 0x4a0#64) 216 ∗
        ptsToUninit (spF + 0x578#64) 8 ∗ SignalMessageResultOwn m.Block (spF + 0x580#64) .full (.ok (sm, sm.addresses)) ∗
        ptsToUninit (spF + 0x5f8#64) 0x2a8 ∗ OptKyberPayloadOwn m.Block (spF + 0x8a0#64) .full kyberOpt ∗
        ptsToUninit (spF + 0x8b8#64) 0x1fc ∗ PublicKeyAt (spF + 0xab4#64) .full bk ∗ ptsToUninit (spF + 0xad4#64) 0xac ∗
        SavedRegs96 (spF + 0xb80#64) rb0 ∗ ptsTo ptPtr dqPt ptext ∗ CliAddressOwn m.Block remotePtr dqR rName rDev ∗
        CliAddressOwn m.Block localPtr dqL lName lDev ∗ StoresDirSep m idPtr sessPtr chIdOwn chIdPeers chSess ∗
        CoinsState pl dqTape (spqrSendNextPtrAfter F K nextPtr otr.pqrState tape) (spqrSendTapeAfter F K otr.pqrState tape) ∗
        CliHwStorageInv pl ∗ fsEntries dqFs entries ∗ m.Heap pa' sa' ∗ Frame) (EncryptExitPost rb0 rem Out) := by
  have hcode := ctx_encrypt_code hctx; have hven := hpl.no_veneers encryptAtom.id 0x9a8; have _ := hcode; have _ := hven
  intro spF
  refine Reaches.mono_pre (by dsimp only [spF]; sep_frame; exact Entails.rfl)
    (encrypt_prekey_step_8e0_to_9a8 hctx hsp0 hf_le hwOpkId hsp hx19 hx20 hx22 hx24 hx25 hx26 hx28 hx29 hsimd ?_)
  intro rCall csp cx8 cx0 cx1 cx2 cx3 cx4 cx5 cx6 cx7 cx19 cx20 cx22 cx25 cx26 cx28 cx29 csimd spF1; dsimp only [spF1]
  have hsp_al : (rb0.sp - 3040#64).toNat % 16 = 0 := by clear * - hsp0 hf_le; bv_omega
  have hsp8 : (rb0.sp - 3040#64).toNat + 8 ≤ 2 ^ 64 := by clear * - hf_le; bv_omega
  have hsret_al' : ((rb0.sp - 3040#64) + 0x580#64).toNat % 8 = 0 := by clear * - hsp0 hf_le; bv_omega
  have hsret_248' : ((rb0.sp - 3040#64) + 0x580#64).toNat + 248 ≤ 2 ^ 64 := by clear * - hf_le; bv_omega
  refine Reaches.mono_pre (by sep_frame; exact Entails.rfl)
    (pksm_call_9a8 (m := m) (rb := rCall) (spF := rb0.sp - 3040#64) (rem := rem) (pa' := pa') (sa' := sa')
      (ver := otr'.sessionVersion) (regId := sd.localRegistrationId) (spkId := spkId) (opkId := opkId) (kyberOpt := kyberOpt)
      (bk := bk) (ik := otr'.localIdentityKey) (sm := sm) (serAddrs := sm.addresses)
      hpl hctx hproto csp hsp_al hsp8 (by omega) hsret_al' hsret_248' hpksm_bnd (by omega) (by omega) cx8 cx0 cx1 cx2 cx3 cx4 cx5 cx6 cx7 ?_)
  intro r9ac pa2 sa2 hcsPk hpa2 hsa2
  have hsimd9 := simdCsEq_step csimd hcsPk
  have r9sp := hcsPk.sp_eq.trans csp; have r9x19 := hcsPk.x19_eq.trans cx19; have r9x20 := hcsPk.x20_eq.trans cx20
  have r9x22 := hcsPk.x22_eq.trans cx22; have r9x25 := hcsPk.x25_eq.trans cx25; have r9x26 := hcsPk.x26_eq.trans cx26; have r9x28 := hcsPk.x28_eq.trans cx28
  f_u64 (rb0.sp - 3040#64); f_u32 ((rb0.sp - 3040#64) + 0x14#64); f_u32 ((rb0.sp - 3040#64) + 0x24#64); f_u32 ((rb0.sp - 3040#64) + 0x34#64)
  refine reaches_forget_ptsTo_len ((rb0.sp - 3040#64) + 0xae0#64) 32 bk.bytes.property (by dsimp only [PublicKeyAt, List.Vector.toList]; sym_open_inv; sep_frame; exact Entails.rfl) ?_
  f_id32 ((rb0.sp - 3040#64) + 0xb00#64) otr'.localIdentityKey
  merge_seg (rb0.sp - 3040#64) [8, 0x0c, 4, 0x0c, 4, 0x0c, 4]
  cases hpk : pops.pksmBuild otr'.sessionVersion sd.localRegistrationId opkId spkId kyberOpt bk otr'.localIdentityKey sm with
  | error err =>
    rw [hpk] at hwand; dsimp only [Except.map]; dsimp only [EncryptEvalHwand] at hwand; unfold EncryptExitPost
    f_u64 ((rb0.sp - 3040#64) + 0x38#64); f_u64 ((rb0.sp - 3040#64) + 0x40#64); f_u64 ((rb0.sp - 3040#64) + 0x48#64)
    merge_seg (rb0.sp - 3040#64) [0x38, 8, 8, 8]; split_seg ((rb0.sp - 3040#64) + 0x968#64) [0x68, 16, 8, 192, 0x38]
    refine Reaches.mono_pre (by sep_frame; exact Entails.rfl)
      (encrypt_pksm_err_9ac (m := m) (rb0 := rb0) (rb := r9ac) (rem := rem) (sretPtr := sretPtr) (err := err) hctx hsp0 hf_le hsret_248 r9sp r9x19 r9x22 r9x25 r9x26 r9x28 hsimd9 ?_)
    intro r474 wSpe bs40 hl40 gsp gx19 gx26 gx28 gx27 gx21 gx23 gsimd spF2; dsimp only [spF2]
    f_id32 ((rb0.sp - 3040#64) + 0x350#64) remoteIk; merge_seg ((rb0.sp - 3040#64) + 0x350#64) [32, 248]
    merge_seg ((rb0.sp - 3040#64) + 0x578#64) [8, 248, 0x240, 120, 24, 8, 24, 0x68]; merge_seg ((rb0.sp - 3040#64) + 0xaa8#64) [0x38, 32, 32, 0x60]
    exact Reaches.mono_pre (by dsimp only [OptOtrSlotOwn]; sep_frame)
      (encrypt_cleanup_err (m := m) (rb := r474) (pa := pa2) (sa := sa2) (ptPtr := ptPtr) (ptLen := ptLen)
        (remotePtr := remotePtr) (localPtr := localPtr) (sessPtr := sessPtr) (idPtr := idPtr) (futPtr := futPtr0) (futVt := futVt0)
        (wakerVt := wakerVt) (w280 := (rb0.sp - 3040#64) + 0x128#64) (sdCur := pops.otrSessionAfter sd) (otrOpt := some otr') (bs40 := bs40)
        (SpeHeap := (ptsToU64 (sretPtr + 8#64) .full wSpe ∗ ptsTo (sretPtr + 16#64) .full bs40) -∗ SignalProtocolErrorAnyOwn m.Block (sretPtr + 8#64) .full)
        (Frame := ptsTo ptPtr dqPt ptext ∗ CliAddressOwn m.Block remotePtr dqR rName rDev ∗ CliAddressOwn m.Block localPtr dqL lName lDev ∗
          StoresDirSep m idPtr sessPtr chIdOwn chIdPeers chSess ∗
          CoinsState pl dqTape (spqrSendNextPtrAfter F K nextPtr otr.pqrState tape) (spqrSendTapeAfter F K otr.pqrState tape) ∗
          CliHwStorageInv pl ∗ fsEntries dqFs entries ∗ Frame)
        hpl hctx hs.runtimeCtx hm hsp0 hf_le (by omega) hsret_al hsret_248 hl40 gsp gx19 gx26 gx28 gx21 gx23 gsimd (by rw [gx27]; exact sepImp_mp_swap _ _)
        (Entails.trans (by dsimp only [StoresDirSep]; sep_perm) (hwand pa2 sa2 chIdOwn chIdPeers chSess (spqrSendNextPtrAfter F K nextPtr otr.pqrState tape) (spqrSendTapeAfter F K otr.pqrState tape) (by omega) (by omega))))
  | ok pm =>
    rw [hpk] at hwand; dsimp only at hwand; dsimp only [Except.map]
    refine Reaches.mono_pre (by sep_frame; exact Entails.rfl)
      (encrypt_pksm_ok_9ac (m := m) (rb0 := rb0) (rb := r9ac) (rem := rem) (sretPtr := sretPtr) (pm := pm)
        (serAddrs := sm.addresses) hctx hsp0 hf_le r9sp r9x19 r9x20 r9x22 r9x25 r9x26 r9x28 hsimd9 ?_)
    intro rA8c gsp gx19 gx20 gx25 gx26 gx28 gsimd spF2; dsimp only [spF2]
    merge_seg ((rb0.sp - 3040#64) + 0x580#64) [248, 0x240, 120, 24, 8, 24, 0x178, 32, 32, 0x60]
    refine reaches_apply_sub (cliAddressOwn_as_ref m.Block remotePtr dqR rName rDev) (by sep_frame; exact Entails.rfl) ?_
    exact Reaches.mono_pre (by dsimp only [EncryptFinishCore]; sep_frame)
      (encrypt_trust_and_finish (m := m) (rb0 := rb0) (rb := rA8c) (rem := rem) (pa0 := pa2) (sa0 := sa2) (paOrig := paOrig) (saOrig := saOrig)
        (sretPtr := sretPtr) (ptPtr := ptPtr) (ptLen := ptLen) (remotePtr := remotePtr) (localPtr := localPtr) (sessPtr := sessPtr) (idPtr := idPtr)
        (futPtr0 := futPtr0) (futVt0 := futVt0) (wakerVt := wakerVt) (sd := sd) (otr' := otr')
        (remoteIk := remoteIk) (cm := .preKey pm sm.addresses)
        (Frame := (CliAddressRef m.Block remotePtr dqR rName rDev -∗ CliAddressOwn m.Block remotePtr dqR rName rDev) ∗
          ptsTo ptPtr dqPt ptext ∗ CliAddressOwn m.Block localPtr dqL lName lDev ∗
          CoinsState pl dqTape (spqrSendNextPtrAfter F K nextPtr otr.pqrState tape) (spqrSendTapeAfter F K otr.pqrState tape) ∗ CliHwStorageInv pl ∗ Frame) (Out := Out)
        hpl hctx hm hproto hs hsp0 hf_le (by omega) hsret_al hsret_248 hrem_ne hrem_al hid_80 hrName_le hval_id hch_peers hch_sess hser_bnd
        (by omega) (by omega) (by omega) (by omega) gsp gx19 gx20 gx25 gx26 gx28 gsimd
        (by cases hfin : ratchetEncFinish sops entries rName rDev chIdOwn chIdPeers chSess [] sd (.preKey pm sm.addresses) remoteIk otr' with
            | panic => rw [hfin] at hwand; exact hwand
            | err => rw [hfin] at hwand; intro pa3 sa3 c1 c2 c3 hpa3 hsa3; exact rejoin_finish_hwand (by simpa only [sepConj_assoc] using hwand pa3 sa3 c1 c2 c3 (spqrSendNextPtrAfter F K nextPtr otr.pqrState tape) (spqrSendTapeAfter F K otr.pqrState tape) hpa3 hsa3)
            | ok val => rcases val with ⟨cmOut, c1, c2, c3⟩; rw [hfin] at hwand; intro pa3 sa3 hpa3 hsa3; exact rejoin_finish_hwand (by simpa only [sepConj_assoc] using hwand pa3 sa3 (spqrSendNextPtrAfter F K nextPtr otr.pqrState tape) (spqrSendTapeAfter F K otr.pqrState tape) hpa3 hsa3)))

set_option maxHeartbeats 400000 in
theorem encrypt_prekey_from_8cc {rb0 rb : MachineRegs} {rem pa1 sa1 paOrig saOrig : Nat}
    {sretPtr ptPtr remotePtr localPtr sessPtr idPtr nextPtr futPtr0 futVt0 wakerVt : BitVec 64}
    {dqPt dqR dqL dqFs dqTape : Dfrac} {entries : FsPath → Option FsEntry} {ptext rName lName : List (BitVec 8)} {rDev lDev : BitVec 8}
    {chIdOwn chIdPeers chSess : DirChanges} {tape : List (BitVec 8)} {sd : ProtoSessionData}
    {otr : OutgoingTripleRatchet (List (BitVec 8))} {remoteIk : IdentityKey}
    {opkId : Option (BitVec 32)} {spkId wOpkId : BitVec 32} {kyberOpt : Option KyberPayload} {bk : PublicKey}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hproto : CliExtProtocol onExit pl ctx m F K pops abortPre) (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3040 ≤ rb0.sp.toNat) (hrem : 256 + m.mallocStackNeed + m.freeStackNeed + pops.callStack + sops.pollStack + sops.otrStack ≤ rem)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_248 : sretPtr.toNat + 248 ≤ 2 ^ 64)
    (hrem_ne : remotePtr ≠ 0#64) (hrem_al : remotePtr.toNat % 8 = 0) (hloc_ne : localPtr ≠ 0#64) (hid_80 : idPtr.toNat + 80 ≤ 2 ^ 64)
    (hpt_lt : ptext.length < 2 ^ 30) (hpqr_le : otr.pqrState.length ≤ 300000)
    (hrName_le : rName.length ≤ 8180) (hval_id : DirValidRead entries identitiesDirBytes chIdPeers rName)
    (hch_peers : chIdPeers.length ≤ 64) (hch_sess : chSess.length ≤ 64)
    (hotr_post_dom : ∀ sm otr', sops.otrEncryptEval F K otr ptext (serializeProtocolAddresses uuidTryParse lName (lDev.zeroExtend 32) rName (rDev.zeroExtend 32)) (coinsTapePad tape) = .ok (sm, otr') →
      PksmNewBounded kyberOpt sm ∧ sops.sessSerBounded [] (some (applyOtrProto otr' sd)))
    (hsendPre : sops.otrSendPre otr ptext (serializeProtocolAddresses uuidTryParse lName (lDev.zeroExtend 32) rName (rDev.zeroExtend 32)) (coinsTapePad tape))
    (hwOpkId : ∀ id, opkId = some id → wOpkId = id)
    (hpan_dom : sops.otrPqrValid otr.pqrState ∧ (otr.senderChainKey.index = BitVec.allOnes 32 →
      sendPanicsB (spqrDeps F K) (spqrHkdfWith F) otr.pqrState (coinsTapePad tape) = true ∨ ((spqrV1 F K).send otr.pqrState (coinsTapePad tape)).isSome = true) ∧
      (pops.allowSampleNttExcuse ∨ sops.spqrSendTerminates otr.pqrState (coinsTapePad tape)))
    (hpa1 : 5430000 + pops.callPhys + sops.sessPollPhys + 2 * sops.pollPhys + sops.otrPhys ptext.length ≤ pa1)
    (hsa1 : 320 + pops.callSlots + sops.sessPollSlots + 2 * sops.pollSlots + sops.otrSlots ptext.length ≤ sa1)
    (hpa_orig : paOrig ≤ pa1 - (5430000 + pops.callPhys + sops.sessPollPhys + 2 * sops.pollPhys + sops.otrPhys ptext.length))
    (hsa_orig : saOrig ≤ sa1 - (320 + pops.callSlots + sops.sessPollSlots + 2 * sops.pollSlots + sops.otrSlots ptext.length))
    (hsp : rb.sp = rb0.sp - 3040#64) (hx19 : rb.x19 = sretPtr) (hx20 : rb.x20 = (rb0.sp - 3040#64) + 0x58#64)
    (hx22 : rb.x22 = (rb0.sp - 3040#64) + 0x8b8#64) (hx24 : rb.x24 = (if opkId.isSome then 1#64 else 0#64))
    (hx25 : rb.x25 = (rb0.sp - 3040#64) + 0x580#64) (hx26 : rb.x26 = (rb0.sp - 3040#64) + 0x9d0#64)
    (hx28 : rb.x28 = (rb0.sp - 3040#64) + 0x4a0#64) (hx29 : rb.x29 = (rb0.sp - 3040#64) + 0xb80#64) (hsimd : SimdCsEq rb0 rb)
    (hwand : (otr.senderChainKey.index == BitVec.allOnes 32 || sendPanicsB (spqrDeps F K) (spqrHkdfWith F) otr.pqrState (coinsTapePad tape)) = false →
      EncryptEvalHwand m paOrig saOrig sretPtr ptPtr remotePtr localPtr sessPtr idPtr dqPt dqR dqL dqFs dqTape entries ptext rName lName rDev lDev Frame Out
      (let serAddrs := serializeProtocolAddresses uuidTryParse lName (lDev.zeroExtend 32) rName (rDev.zeroExtend 32)
       if otr.senderChainKey.index == BitVec.allOnes 32 || sendPanicsB (spqrDeps F K) (spqrHkdfWith F) otr.pqrState (coinsTapePad tape) then .panic
       else match sops.otrEncryptEval F K otr ptext serAddrs (coinsTapePad tape) with
         | .error _ => .err
         | .ok (sm, otr') => match pops.pksmBuild otr'.sessionVersion sd.localRegistrationId opkId spkId kyberOpt bk otr'.localIdentityKey sm with
           | .error _ => .err | .ok pm => ratchetEncFinish sops entries rName rDev chIdOwn chIdPeers chSess [] sd (.preKey pm sm.addresses) remoteIk otr')) :
    let spF := rb0.sp - 3040#64
    let isPan := otr.senderChainKey.index == BitVec.allOnes 32 || sendPanicsB (spqrDeps F K) (spqrHkdfWith F) otr.pqrState (coinsTapePad tape)
    Reaches onExit (pl.atomAddr encryptAtom.id + 0x8cc#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 248 ∗ ptsToUninit spF 0x14 ∗
        ptsToU32 (spF + 0x14#64) .full sd.localRegistrationId ∗ ptsToUninit (spF + 0x18#64) 0x0c ∗ ptsToU32 (spF + 0x24#64) .full spkId ∗
        ptsToUninit (spF + 0x28#64) 0x0c ∗ ptsToU32 (spF + 0x34#64) .full wOpkId ∗
        ptsToU64 (spF + 0x38#64) .full (spF + 0x288#64) ∗ ptsToU64 (spF + 0x40#64) .full (spF + 0x350#64) ∗
        ptsToU64 (spF + 0x48#64) .full (spF + 0xc0#64) ∗ ptsToU64 (spF + 0x50#64) .full (spF + 0x128#64) ∗
        EncryptLocals pl spF ptPtr (BitVec.ofNat 64 ptext.length) remotePtr localPtr sessPtr idPtr ∗
        RustVecVecU8Own m.Block (spF + 0x110#64) .full [] ∗ SessionStructureOwn m.Block (spF + 0x128#64) .full (pops.otrSessionAfter sd) ∗
        ptsToU64 (spF + 0x280#64) .full (spF + 0x128#64) ∗ OutgoingTripleRatchetOwn m.Block (spF + 0x288#64) .full otr ∗
        IdentityKeyAt (spF + 0x350#64) .full remoteIk ∗ ptsToUninit (spF + 0x370#64) 248 ∗
        EncryptPollSlots spF 1#8 futPtr0 futVt0 wakerVt ∗ ptsToUninit (spF + 0x4a0#64) 216 ∗ ptsToUninit (spF + 0x578#64) 8 ∗
        ptsToUninit (spF + 0x580#64) 0x320 ∗ OptKyberPayloadOwn m.Block (spF + 0x8a0#64) .full kyberOpt ∗
        ptsToUninit (spF + 0x8b8#64) 0x1fc ∗ PublicKeyAt (spF + 0xab4#64) .full bk ∗ ptsToUninit (spF + 0xad4#64) 0xac ∗
        SavedRegs96 (spF + 0xb80#64) rb0 ∗ ptsTo ptPtr dqPt ptext ∗ CliAddressOwn m.Block remotePtr dqR rName rDev ∗
        CliAddressOwn m.Block localPtr dqL lName lDev ∗ StoresDirSep m idPtr sessPtr chIdOwn chIdPeers chSess ∗
        CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗ m.Heap pa1 sa1 ∗ (if isPan then abortPre else fsEntries dqFs entries) ∗ Frame)
      (EncryptExitPost rb0 rem Out) := by
  have hcode := ctx_encrypt_code hctx; have hven := hpl.no_veneers encryptAtom.id 0x8dc; have _ := hcode; have _ := hven
  intro spF isPan; let serAddrs := serializeProtocolAddresses uuidTryParse lName (lDev.zeroExtend 32) rName (rDev.zeroExtend 32)
  split_seg (spF + 0x580#64) [120, 0x2a8]
  have hr : rb = { rb with sp := spF, x19 := sretPtr, x20 := spF + 0x58#64, x22 := spF + 0x8b8#64, x24 := if opkId.isSome then 1#64 else 0#64, x25 := spF + 0x580#64, x26 := spF + 0x9d0#64, x28 := spF + 0x4a0#64, x29 := spF + 0xb80#64 } := by
    cases rb; simp_all only [spF]
  rw [hr]; dsimp only [EncryptLocals, spF]; sym_steps
  refine reaches_step_bl_otr 0x8dc (pl.atomAddr encryptAtom.id + 0x8e0#64) (Or.inr rfl) hcode hven ?_; sym_bind_regs rCall
  have hpan_sp := otr_panic_or_ok_split (sops := sops) (tape := tape) ⟨hpan_dom.1, hpan_dom.2.1⟩; let p0 := rb0.sp - 3040#64
  have hsp_al : rCall.sp.toNat % 16 = 0 := by change p0.toNat % 16 = 0; dsimp only [p0]; clear * - hsp0 hf_le; bv_omega
  have h580_al : (p0 + 0x580#64).toNat % 8 = 0 := by dsimp only [p0]; clear * - hsp0 hf_le; bv_omega
  have h580_120 : (p0 + 0x580#64).toNat + 120 ≤ 2 ^ 64 := by dsimp only [p0]; clear * - hf_le; bv_omega
  have h288_al : (p0 + 0x288#64).toNat % 8 = 0 := by dsimp only [p0]; clear * - hsp0 hf_le; bv_omega
  have h288_200 : (p0 + 0x288#64).toNat + 200 ≤ 2 ^ 64 := by dsimp only [p0]; clear * - hf_le; bv_omega
  sep_rw [cliAddressOwn_to_protocolAddressOwn m.Block remotePtr dqR rName rDev]; sym_open_inv as ⟨rDev32, hrDev32⟩
  sep_rw [cliAddressOwn_to_protocolAddressOwn m.Block localPtr dqL lName lDev]; sym_open_inv as ⟨lDev32, hlDev32⟩
  have hser_eq : serAddrs = serializeProtocolAddresses uuidTryParse lName lDev32 rName rDev32 := by
    dsimp only [serAddrs, serializeProtocolAddresses]; rw [hlDev32, hrDev32]; dsimp only [BitVec.zeroExtend, BitVec.truncate]
    rw [BitVec.setWidth_setWidth_of_le lDev (by decide), BitVec.setWidth_eq, BitVec.setWidth_setWidth_of_le rDev (by decide), BitVec.setWidth_eq]
  refine Reaches.mono_pre ?_ (reaches_otr_encrypt_at_entry (m := m) (rb := rCall) (cap := rem) (pa := pa1) (sa := sa1)
    (sretPtr := p0 + 0x580#64) (selfPtr := p0 + 0x288#64) (ptPtr := ptPtr) (localAddrOptPtr := localPtr) (remoteAddrPtr := remotePtr)
    (nextPtr := nextPtr) (dqPt := dqPt) (dqTape := dqTape)
    (addrOwn := ProtocolAddressOwn m.Block localPtr dqL lName lDev32 ∗ ProtocolAddressOwn m.Block remotePtr dqR rName rDev32)
    (PostOnly := fsEntries dqFs entries) (serializedAddrs := serAddrs) (tape := tape) (isPanic := isPan)
    (Frame := ptsToUninit sretPtr 248 ∗ ptsToUninit p0 0x14 ∗ ptsToU32 (p0 + 0x14#64) .full sd.localRegistrationId ∗
      ptsToUninit (p0 + 0x18#64) 0x0c ∗ ptsToU32 (p0 + 0x24#64) .full spkId ∗ ptsToUninit (p0 + 0x28#64) 0x0c ∗
      ptsToU32 (p0 + 0x34#64) .full wOpkId ∗ ptsToU64 (p0 + 0x38#64) .full (p0 + 0x288#64) ∗
      ptsToU64 (p0 + 0x40#64) .full (p0 + 0x350#64) ∗ ptsToU64 (p0 + 0x48#64) .full (p0 + 0xc0#64) ∗
      ptsToU64 (p0 + 0x50#64) .full (p0 + 0x128#64) ∗ EncryptLocals pl p0 ptPtr (BitVec.ofNat 64 ptext.length) remotePtr localPtr sessPtr idPtr ∗
      RustVecVecU8Own m.Block (p0 + 0x110#64) .full [] ∗ SessionStructureOwn m.Block (p0 + 0x128#64) .full (pops.otrSessionAfter sd) ∗
      ptsToU64 (p0 + 0x280#64) .full (p0 + 0x128#64) ∗ IdentityKeyAt (p0 + 0x350#64) .full remoteIk ∗
      ptsToUninit (p0 + 0x370#64) 248 ∗ EncryptPollSlots p0 1#8 futPtr0 futVt0 wakerVt ∗ ptsToUninit (p0 + 0x4a0#64) 216 ∗
      ptsToUninit (p0 + 0x578#64) 8 ∗ ptsToUninit (p0 + 0x5f8#64) 0x2a8 ∗ OptKyberPayloadOwn m.Block (p0 + 0x8a0#64) .full kyberOpt ∗
      ptsToUninit (p0 + 0x8b8#64) 0x1fc ∗ PublicKeyAt (p0 + 0xab4#64) .full bk ∗ ptsToUninit (p0 + 0xad4#64) 0xac ∗
      SavedRegs96 (p0 + 0xb80#64) rb0 ∗ StoresDirSep m idPtr sessPtr chIdOwn chIdPeers chSess ∗ Frame)
    hproto hs hsp_al (by omega) rfl rfl rfl rfl rfl rfl h580_al h580_120 h288_al h288_200 hpt_lt hpqr_le (by omega) (by omega)
    (Or.inr ⟨hloc_ne, dqL, dqR, lName, rName, lDev32, rDev32, hser_eq, rfl⟩) hsendPre hpan_dom.2.2 ?_)
  · dsimp only [p0, EncryptLocals, isPan]; sep_cancel
  · rcases hpan_sp with ⟨hp1, hp2⟩ | ⟨hp1, hi_ne, hpf⟩
    · exact Or.inl ⟨hp1, hp2⟩
    · refine Or.inr ⟨hp1, hi_ne, hpf, fun rb' pa' sa' hcs hpa' hsa' => ?_⟩
      have hwand := hwand hp1; dsimp only at hwand; rw [hp1] at hwand; simp only [Bool.false_eq_true, ↓reduceIte] at hwand
      rw [show rCall.x30 = pl.atomAddr encryptAtom.id + 0x8e0#64 from rfl, show rCall.sp = p0 from rfl]
      sep_rw [protocolAddressOwn_to_cliAddressOwn m.Block localPtr dqL lName lDev32]; sep_rw [protocolAddressOwn_to_cliAddressOwn m.Block remotePtr dqR rName rDev32]; rw [hlDev32, hrDev32]
      have hsimd' := simdCsEq_step (by dsimp only [SimdCsEq, rCall]; exact hsimd) hcs
      cases hotr : sops.otrEncryptEval F K otr ptext serAddrs (coinsTapePad tape) with
      | error err =>
        dsimp only [serAddrs] at hotr; rw [hotr] at hwand; dsimp only [EncryptEvalHwand] at hwand
        exact Reaches.mono_pre (by dsimp only [p0]; sep_frame)
          (encrypt_prekey_otr_err_8e0 (rb0 := rb0) (rb := rb') (rem := rem) (pa' := pa') (sa' := sa')
            (ptPtr := ptPtr) (ptLen := BitVec.ofNat 64 ptext.length) (remotePtr := remotePtr) (localPtr := localPtr)
            (sessPtr := sessPtr) (idPtr := idPtr) (futPtr0 := futPtr0) (futVt0 := futVt0) (wakerVt := wakerVt)
            (sd := sd) (otr := otr) (remoteIk := remoteIk) (err := err) (kyberOpt := kyberOpt) (bk := bk) (spkId := spkId) (wOpkId := wOpkId)
            (Frame := ptsTo ptPtr dqPt ptext ∗ CliAddressOwn m.Block remotePtr dqR rName rDev ∗ CliAddressOwn m.Block localPtr dqL lName lDev ∗
              StoresDirSep m idPtr sessPtr chIdOwn chIdPeers chSess ∗
              CoinsState pl dqTape (spqrSendNextPtrAfter F K nextPtr otr.pqrState tape) (spqrSendTapeAfter F K otr.pqrState tape) ∗
              CliHwStorageInv pl ∗ fsEntries dqFs entries ∗ Frame)
            hpl hctx hm hs hsp0 hf_le (by omega) hsret_al hsret_248 hcs.sp_eq hcs.x19_eq hcs.x25_eq hcs.x26_eq hcs.x28_eq hcs.x29_eq hsimd'
            (Entails.trans (by dsimp only [StoresDirSep]; sep_perm) (hwand pa' sa' chIdOwn chIdPeers chSess (spqrSendNextPtrAfter F K nextPtr otr.pqrState tape) (spqrSendTapeAfter F K otr.pqrState tape) (by omega) (by omega))))
      | ok val =>
        rcases val with ⟨sm, otr'⟩; obtain ⟨hpksm_bnd, hser_bnd⟩ := hotr_post_dom sm otr' hotr
        dsimp only [serAddrs] at hotr; rw [hotr] at hwand
        exact Reaches.mono_pre (by dsimp only [p0, serAddrs]; sep_cancel)
          (encrypt_prekey_ok_8e0 (rb0 := rb0) (rb := rb') (rem := rem) (pa' := pa') (sa' := sa') (paOrig := paOrig) (saOrig := saOrig)
            (ptPtr := ptPtr) (ptLen := BitVec.ofNat 64 ptext.length) (remotePtr := remotePtr) (localPtr := localPtr)
            (sessPtr := sessPtr) (idPtr := idPtr) (nextPtr := nextPtr) (futPtr0 := futPtr0) (futVt0 := futVt0) (wakerVt := wakerVt)
            (sd := sd) (otr := otr) (otr' := otr') (sm := sm) (remoteIk := remoteIk) (opkId := opkId) (spkId := spkId) (wOpkId := wOpkId) (kyberOpt := kyberOpt) (bk := bk) (Frame := Frame)
            hpl hctx hm hproto hs hsp0 hf_le (by omega) hsret_al hsret_248 hrem_ne hrem_al hid_80 hrName_le hval_id hch_peers hch_sess
            hpksm_bnd hser_bnd hwOpkId (by omega) (by omega) (by omega) (by omega) hcs.sp_eq hcs.x19_eq hcs.x20_eq hcs.x22_eq hcs.x24_eq hcs.x25_eq hcs.x26_eq hcs.x28_eq hcs.x29_eq hsimd' hwand)

end FinishAndPrekey

end LibsignalBinary.Proofs.Cli.RatchetEncrypt5
