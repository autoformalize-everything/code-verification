/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Computational.Bug16.DecryptPrekey0 -- proof-setup: allow-public-import
public import BugInjection.Proofs.Computational.Bug16.Kit -- proof-setup: allow-public-import
import BugInjection.Proofs.Computational.Bug16.DecryptPrekey1
public import LibsignalBinary.Proofs.Runtime.Defs
import BugInjection.Proofs.Computational.Bug16.DecryptPrekey2
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol1
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol3
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3a1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt2
import LibsignalBinary.Proofs.Cli.RatchetEncrypt3

/-!
# `Synthetic/Bug16` `message_decrypt_prekey::{closure#0}` Phase 3 & Outer `decrypt_prekey`

Proves Phase 3 (`+0x1784 → ret`: session clone, `bobSd1.sessionVersion ≠ pm.message.messageVersion`
version mismatch, `try_decrypt_from_record` error accumulation/drop, `"decryption failed"` error
packing, `SessionRecord` drop, and `Poll::Ready(Err)` return), composes Phases 1–3 into
`bug16_message_decrypt_prekey_closure_ok`, and wraps the `600`-byte outer
`bug16DecryptPrekeyAtom` into `bug16_decrypt_prekey_ok`.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048

public section

namespace BugInjection.Proofs.Computational.Bug16.DecryptPrekey3

open LibsignalBinary.Proofs.Runtime.Defs (openatCap)
open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved AbiSpec AbiCallOk
  CodeAtomLoaded StackBelow Reaches emp regsOwn ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToU128
  ptsToUninit fdCredit fsEntries emp_sepConj sepConj_emp sepConj_assoc sepConj_mono_left
  sepConj_mono_right sepConj_elim_left sepConj_elim_right sepExists_intro sepExists_elim
  pure_sepConj_elim_left pure_sepConj_intro_left sepImp_intro sepImp_mp ptsTo_append
  stackBelow_free_uninit)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open CryptoGames.MLKEM (Kyber1024DecapsTerminates)
open CryptoGames.LibsignalSession (ShaCompress KeyPair)
open CryptoGames.LibsignalSessionApi (PreKeySignalMessage)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open LibsignalBinary.Generated.Cli (cst8Atom lanon_003f00a79e91920624d59726495b7b90_46Atom
  lanon_003f00a79e91920624d59726495b7b90_48Atom lanon_003f00a79e91920624d59726495b7b90_49Atom
  lanon_003f00a79e91920624d59726495b7b90_51Atom lanon_f338034f43cf1bed19add95adef97012_20Atom)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord speTagBaseWord
  RustVecU8Own RustVecVecU8Own ProtoChainData ProtoChainOwn OptProtoChainOwn VecProtoChainOwn
  OptPendingPreKeyOwn OptPendingKyberOwn ProtoSessionData SessionStructureOwn
  OptSessionStructureOwn SessionRecordRawOwn SignalProtocolErrorAnyOwn)
open LibsignalBinary.Proofs.Protocol.Placement (maxLogLevelFilterSym)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (DirOwn CliAddressOwn PreKeySignalMessageOwn
  PollReadyVecResultOwn addressTextBytes decimalBytes)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (sessionStoreVtAtom identityStoreVtAtom
  preKeyStoreVtAtom signedPreKeyStoreVtAtom kyberPreKeyStoreVtAtom DirValidRead SpkFileBounded
  dirGetOpt sessionsDirBytes identitiesDirBytes signedPreKeysDirBytes oneTimeKyberDirBytes
  lastResortKyberDirBytes idKeyPairFileBytes regIdFileBytes evalLoadSession evalPeerIdentity
  evalGetSignedPreKey evalGetKyberPreKey evalGetIdentityKeyPair evalGetLocalRegId)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (curveKeyPairDecode)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 (isSameAccountBool kemKeyPairOpt)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliStoresSpqrOps)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (shiftAtomPl shiftAtomPl_symAddr_apply)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (freeBlockNoRefundSpec_frameX16
  freeBlockNoRefundSpec_frameX30 ofNat64_eq_zero_iff)
open LibsignalBinary.Proofs.Cli.StoresDropSpe (dropGlueSpeAnySpec_frameX16 dropGlueSpeAnySpec_frameX30)
open LibsignalBinary.Proofs.Cli.HandshakeBase (ptsToU64_pair_eq)
open LibsignalBinary.Proofs.Cli.HandshakeClone0 (pure_eq_emp ofNat64_toNat ClonedVecParts
  pack_clonedVecParts max_malloc_req_lt_pow63 ProtoChainCloneBounded reloc_protoChain)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0 (MdpSavedRegs SimdV10To15Eq simdV10To15Eq_step)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront1 (MdpFrontArgs MdpArgsBlock
  peerTrustedBool regs_eq_of_fields cs_of_fields simdV10To15Eq_upd sepImp_mp_swap)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a (Words96At ptsTo_eq_words96
  unpack_rustVecU8_nonempty repack_vec_nonempty peek_vecProtoChain_len protoChain_peek_cap
  pksm_peek_msgVer ClonedOptPpkParts ClonedOptPkpParts pack_clonedOptPpkParts pack_clonedOptPkpParts)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3a1 (split_tail40_34ec repack_tail36_3558
  split_ptsTo_48_q3 pack_dec_failed_spe_wand lanon20_bytes_q0_b16)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (split_ptsTo_word64)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt2 (spe_copy_tag_own)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt3 (ptsToU128_pair_eq readSlice_zero_leBytes128_pair
  word128OfBytesLE_leBytes128_pair_0 word128OfBytesLE_leBytes128_pair_16)
open BugInjection.Proofs.Computational.Bug16.StoreSession (Bug16WritePre bug16WriteEntries
  bug16StoreSessionStackNeed bug16StoreSessionPhys bug16StoreSessionSlots)
open BugInjection.Proofs.Computational.Bug16.DecryptPrekey0
open BugInjection.Proofs.Computational.Bug16.Kit
open BugInjection.Proofs.Computational.Bug16.DecryptPrekey1 (P1Header P1bBody P1dBody
  b16_split_pair b16_join_pair b16_phase1a_load_session_ok b16_phase1b_trust_and_promote_ok
  b16_phase1c_get_spk_ok b16_phase1d_get_kpk_ok)
open BugInjection.Proofs.Computational.Bug16.DecryptPrekey2 (P2cState b16_phase2a_id_kp_and_bob_ok
  b16_phase2b_bob_and_promote_ok b16_phase2c_drop_ppi_and_store_session_ok)

attribute [local simp]
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  dropGlueSpeAnySpec_frameX16 dropGlueSpeAnySpec_frameX30
  bug16ChainCloneSpec_frameX16 bug16ChainCloneSpec_frameX30
  readSlice_zero_leBytes128_pair word128OfBytesLE_leBytes128_pair_0
  word128OfBytesLE_leBytes128_pair_16

/-! ## 1. Small Pure & Spatial Helpers -/

private theorem b16_lanon20_bytes_eq :
    b16Lanon20Atom.bytes = lanon_f338034f43cf1bed19add95adef97012_20Atom.bytes := rfl

private theorem b16_cst16_40_bytes_eq :
    b16Cst16Off40Atom.bytes = leBytes64 0x8000000000000018#64 ++ leBytes64 17#64 := by decide

private theorem b16_mul3pow2_shift {n k : Nat} (hk : 3 * 2 ^ k * n < 2 ^ 64) :
    ((BitVec.ofNat 64 n + (BitVec.ofNat 64 n <<< 1)) <<< k) = BitVec.ofNat 64 (3 * 2 ^ k * n) := by
  have hle : 3 * n ≤ 3 * 2 ^ k * n := by
    calc 3 * n = 3 * 1 * n := by omega
      _ ≤ 3 * 2 ^ k * n := Nat.mul_le_mul_right n (Nat.mul_le_mul_left 3 Nat.one_le_two_pow)
  have hlt : 3 * n < 2 ^ 64 := Nat.lt_of_le_of_lt hle hk
  have h1 := ofNat64_toNat (n := n) (by omega)
  have h2 := ofNat64_toNat (n := 3 * 2 ^ k * n) hk
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, h1, h2, Nat.shiftLeft_eq]
  have h3 : n + n * 2 = 3 * n := by omega
  rw [show 2 ^ 1 = 2 from rfl, Nat.mod_eq_of_lt (by omega : n * 2 < 2 ^ 64), h3,
    Nat.mod_eq_of_lt hlt, Nat.mul_right_comm 3 n (2 ^ k), Nat.mod_eq_of_lt hk]

private theorem b16_pack_empty_vecProtoChain (block : BitVec 64 → Nat → SepProp)
    (p : BitVec 64) (hbnd : p.toNat + 24 ≤ 2 ^ 64) :
    (ptsToU64 p .full 0#64 ∗ ptsToU64 (p + 8#64) .full 8#64 ∗ ptsToU64 (p + 16#64) .full 0#64) ⊢
      VecProtoChainOwn block p .full [] := by
  unfold VecProtoChainOwn
  refine Entails.trans ?_ (sepExists_intro _ 0); refine Entails.trans ?_ (sepExists_intro _ 8#64)
  rw [pure_eq_emp ⟨hbnd, Nat.le_refl 0, by decide, by decide, by decide, by decide, by decide⟩, emp_sepConj]
  simp only [↓reduceIte, sepConj_emp]; exact Entails.rfl

private theorem b16_pack_u64_tail40_eq_u128x3 (p w0 : BitVec 64) {bs40 : List (BitVec 8)}
    (hl40 : bs40.length = 40) :
    (ptsToU64 p .full w0 ∗ ptsTo (p + 8#64) .full bs40) =
      (ptsToU128 p .full (word128OfBytesLE (leBytes64 w0 ++ bs40) 0) ∗
        ptsToU128 (p + 16#64) .full (word128OfBytesLE ((leBytes64 w0 ++ bs40).drop 16) 0) ∗
        ptsToU128 (p + 32#64) .full (word128OfBytesLE ((leBytes64 w0 ++ bs40).drop 32) 0)) := by
  have hl48 : (leBytes64 w0 ++ bs40).length = 48 := by simp [hl40]
  have happ := ptsTo_append (addr := p) (dq := .full) (bs1 := leBytes64 w0) (bs2 := bs40) (by simp [hl40])
  rw [show (leBytes64 w0).length = 8 from rfl, show p + BitVec.ofNat 64 8 = p + 8#64 from rfl] at happ
  dsimp only [ptsToU64]; rw [← happ, split_ptsTo_48_q3 p hl48]

/-- Heap cost for Phase 3's single `SessionStructure` clone + `grow_one` + `"decryption failed"`. -/
@[expose] def bug16Phase3Phys (sd : ProtoSessionData) (sc : ProtoChainData)
    (pops : CliProtocolModelOps) : Nat :=
  mallocPhysCost sd.localIdentityPublic.length + mallocPhysCost sd.remoteIdentityPublic.length +
  mallocPhysCost sd.rootKey.length + bug16ChainClonePhys sc +
  mallocPhysCost sd.aliceBaseKey.length + mallocPhysCost sd.pqRatchetState.length +
  pops.callPhys + mallocPhysCost 17

/-- Slot cost for Phase 3. -/
@[expose] def bug16Phase3Slots (sd : ProtoSessionData) (sc : ProtoChainData)
    (pops : CliProtocolModelOps) : Nat :=
  mallocSlotsCost sd.localIdentityPublic.length + mallocSlotsCost sd.remoteIdentityPublic.length +
  mallocSlotsCost sd.rootKey.length + bug16ChainCloneSlots sc +
  mallocSlotsCost sd.aliceBaseKey.length + mallocSlotsCost sd.pqRatchetState.length +
  pops.callSlots + mallocSlotsCost 17

/-- Stack budget for Phase 3 (post-`sub sp, #0xca0`). -/
@[expose] def bug16Phase3Stack {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (pops : CliProtocolModelOps) : Nat :=
  432 + pops.callStack + m.mallocStackNeed + m.freeStackNeed + m.reallocStackNeed

private def MdpArgsTail (pl : LinkPlacement) (p : BitVec 64) (a : MdpFrontArgs) : SepProp :=
  ptsToU64 (p + 0x18#64) .full a.sessionStorePtr ∗
  ptsToU64 (p + 0x20#64) .full (pl.atomAddr sessionStoreVtAtom.id) ∗
  ptsToU64 (p + 0x28#64) .full a.identityStorePtr ∗
  ptsToU64 (p + 0x30#64) .full (pl.atomAddr identityStoreVtAtom.id) ∗
  ptsToU64 (p + 0x38#64) .full a.preKeyStorePtr ∗
  ptsToU64 (p + 0x40#64) .full (pl.atomAddr preKeyStoreVtAtom.id) ∗
  ptsToU64 (p + 0x48#64) .full a.signedPreKeyStorePtr ∗
  ptsToU64 (p + 0x50#64) .full (pl.atomAddr signedPreKeyStoreVtAtom.id) ∗
  ptsToU64 (p + 0x58#64) .full a.kyberPreKeyStorePtr ∗
  ptsToU64 (p + 0x60#64) .full (pl.atomAddr kyberPreKeyStoreVtAtom.id) ∗
  ptsToU64 (p + 0x68#64) .full a.csprngPtr

private theorem b16_arg70_split (pl : LinkPlacement) (p : BitVec 64) (a : MdpFrontArgs) :
    MdpArgsBlock pl p a =
      (ptsTo p .full (leBytes64 a.ctPtr ++ leBytes64 a.remoteAddrPtr) ∗
        ptsToU64 (p + 0x10#64) .full a.localAddrPtr ∗ MdpArgsTail pl p a) := by
  dsimp only [MdpArgsBlock, MdpArgsTail]; rw [← ptsToU64_pair_eq p]; simp only [sepConj_assoc]

private theorem b16_unpack_vec_nonempty_full (block : BitVec 64 → Nat → SepProp)
    (p : BitVec 64) (bs : List (BitVec 8)) (hne : bs.length ≠ 0) :
    RustVecU8Own block p .full bs ⊢
      ∃ₛ cap buf, ⌜cap < 2 ^ 63 ∧ buf.toNat + bs.length ≤ 2 ^ 64⌝ ∗
        ptsToU64 p .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (p + 8#64) .full buf ∗
        ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 bs.length) ∗ ptsTo buf .full bs ∗
        ((ptsToU64 p .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (p + 8#64) .full buf ∗
          ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 bs.length) ∗ ptsTo buf .full bs) -∗
          RustVecU8Own block p .full bs) := by
  unfold RustVecU8Own; refine sepExists_elim fun cap => sepExists_elim fun buf => ?_
  refine pure_sepConj_elim_left fun ⟨hp24, hle, hc63, hbn, hbnd⟩ => ?_
  have hcnz : cap ≠ 0 := by omega
  simp only [hcnz, ↓reduceIte]
  refine Entails.trans ?_ (sepExists_intro _ cap); refine Entails.trans ?_ (sepExists_intro _ buf)
  rw [pure_eq_emp ⟨hc63, by omega⟩, emp_sepConj]
  refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢
    ptsToU64 p .full _ ∗ ptsToU64 (p + 8#64) .full _ ∗ ptsToU64 (p + 16#64) .full _ ∗
    ptsTo buf .full _ ∗ _) ?_
  iterate 4 (refine sepConj_mono_right _ ?_)
  refine sepImp_intro ?_; refine Entails.trans ?_ (sepExists_intro _ cap)
  refine Entails.trans ?_ (sepExists_intro _ buf)
  rw [pure_eq_emp ⟨hp24, hle, hc63, hbn, hbnd⟩, emp_sepConj]; simp only [hcnz, ↓reduceIte]; sep_perm

private theorem b16_pairs96_to_words96 (p : BitVec 64) {bs : List (BitVec 8)} (hl : bs.length = 96) :
    (ptsTo p .full (leBytes128 (word128OfBytesLE bs 0) ++ leBytes128 (word128OfBytesLE (bs.drop 0x10) 0)) ∗
      ptsTo (p + 0x20#64) .full
        (leBytes128 (word128OfBytesLE (bs.drop 0x20) 0) ++ leBytes128 (word128OfBytesLE (bs.drop 0x30) 0)) ∗
      ptsTo (p + 0x40#64) .full
        (leBytes128 (word128OfBytesLE (bs.drop 0x40) 0) ++ leBytes128 (word128OfBytesLE (bs.drop 0x50) 0))) =
      Words96At p bs := by
  rw [← ptsTo_eq_words96 p hl, LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a.ptsTo_eq_pairs96 p hl]
  dsimp only [LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a.Pairs96At]

private theorem b16_adapt_sc_wand (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (sc : ProtoChainData) {scBs : List (BitVec 8)} (hl : scBs.length = 104) :
    (ptsTo p .full scBs -∗ ProtoChainOwn block p .full sc) ⊢
      ((ptsToU64 p .full (word64OfBytesLE scBs 0) ∗ Words96At (p + 8#64) (scBs.drop 8)) -∗
        OptProtoChainOwn block p .full (some sc)) := by
  refine sepImp_intro ?_
  have hjoin : (ptsToU64 p .full (word64OfBytesLE scBs 0) ∗ Words96At (p + 8#64) (scBs.drop 8)) =
      ptsTo p .full scBs := by
    rw [split_ptsTo_word64 p (n := 96) hl, ptsTo_eq_words96 (p + 8#64) (by simp [hl])]
  rw [hjoin]; exact sepImp_mp _ _

private theorem b16_fold_ss (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (sd : ProtoSessionData) (hb : p.toNat + 344 ≤ 2 ^ 64) :
    (RustVecU8Own block p .full sd.localIdentityPublic ∗
      RustVecU8Own block (p + 0x18#64) .full sd.remoteIdentityPublic ∗
      RustVecU8Own block (p + 0x30#64) .full sd.rootKey ∗
      VecProtoChainOwn block (p + 0x48#64) .full sd.receiverChains ∗
      RustVecU8Own block (p + 0x60#64) .full sd.aliceBaseKey ∗
      RustVecU8Own block (p + 0x78#64) .full sd.pqRatchetState ∗
      OptProtoChainOwn block (p + 0x90#64) .full sd.senderChain ∗
      OptPendingPreKeyOwn block (p + 0xf8#64) .full sd.pendingPreKey ∗
      OptPendingKyberOwn block (p + 0x128#64) .full sd.pendingKyberPreKey ∗
      ptsToU32 (p + 0x148#64) .full sd.sessionVersion ∗
      ptsToU32 (p + 0x14c#64) .full sd.previousCounter ∗
      ptsToU32 (p + 0x150#64) .full sd.remoteRegistrationId ∗
      ptsToU32 (p + 0x154#64) .full sd.localRegistrationId) ⊢
      SessionStructureOwn block p .full sd := by
  unfold SessionStructureOwn; rw [pure_eq_emp hb, emp_sepConj]; sep_perm

private theorem b16_fold_sr (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (sd : ProtoSessionData) (hsr : p.toNat + 368 ≤ 2 ^ 64) :
    (RustVecVecU8Own block p .full [] ∗ SessionStructureOwn block (p + 24#64) .full sd) ⊢
      SessionRecordRawOwn block p .full [] (some sd) := by
  unfold SessionRecordRawOwn OptSessionStructureOwn; dsimp only
  rw [pure_eq_emp hsr, emp_sepConj]; exact Entails.rfl

private theorem b16_pack_none_ppk (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    {tl : List (BitVec 8)} (hb : p.toNat + 48 ≤ 2 ^ 64) (hl : tl.length = 40) :
    (ptsToU64 p .full vecNoneNicheWord ∗ ptsTo (p + 8#64) .full tl) ⊢
      OptPendingPreKeyOwn block p .full none := by
  unfold OptPendingPreKeyOwn; refine Entails.trans ?_ (sepExists_intro _ tl)
  rw [pure_eq_emp ⟨hb, hl⟩, emp_sepConj]; exact Entails.rfl

private theorem b16_pack_none_pkp (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    {tl : List (BitVec 8)} (hb : p.toNat + 32 ≤ 2 ^ 64) (hl : tl.length = 24) :
    (ptsToU64 p .full vecNoneNicheWord ∗ ptsTo (p + 8#64) .full tl) ⊢
      OptPendingKyberOwn block p .full none := by
  unfold OptPendingKyberOwn; refine Entails.trans ?_ (sepExists_intro _ tl)
  rw [pure_eq_emp ⟨hb, hl⟩, emp_sepConj]; exact Entails.rfl

private theorem b16_sr_peel_loc_ver (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (sd : ProtoSessionData) (hne : sd.localIdentityPublic.length ≠ 0) :
    SessionRecordRawOwn block p .full [] (some sd) ⊢
      ∃ₛ cap1 buf1, ⌜cap1 < 2 ^ 63 ∧ buf1.toNat + sd.localIdentityPublic.length ≤ 2 ^ 64⌝ ∗
        ptsToU64 (p + 0x18#64) .full (BitVec.ofNat 64 cap1) ∗ ptsToU64 (p + 0x20#64) .full buf1 ∗
        ptsToU64 (p + 0x28#64) .full (BitVec.ofNat 64 sd.localIdentityPublic.length) ∗
        ptsTo buf1 .full sd.localIdentityPublic ∗ ptsToU32 (p + 0x160#64) .full sd.sessionVersion ∗
        ((ptsToU64 (p + 0x18#64) .full (BitVec.ofNat 64 cap1) ∗ ptsToU64 (p + 0x20#64) .full buf1 ∗
          ptsToU64 (p + 0x28#64) .full (BitVec.ofNat 64 sd.localIdentityPublic.length) ∗
          ptsTo buf1 .full sd.localIdentityPublic ∗ ptsToU32 (p + 0x160#64) .full sd.sessionVersion) -∗
          SessionRecordRawOwn block p .full [] (some sd)) := by
  unfold SessionRecordRawOwn OptSessionStructureOwn; dsimp only; unfold SessionStructureOwn
  refine pure_sepConj_elim_left fun hsr => ?_
  rw [AtomSep.sepConj_comm (RustVecVecU8Own _ _ _ _)]
  refine b16_pure_mul fun hss => ?_
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sep_rw [b16_unpack_vec_nonempty_full block (p + 24#64) sd.localIdentityPublic hne]
  refine b16_sepExists_mul fun cap1 => b16_sepExists_mul fun buf1 => b16_pure_mul fun hcb => ?_
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine Entails.trans ?_ (sepExists_intro _ cap1); refine Entails.trans ?_ (sepExists_intro _ buf1)
  rw [pure_eq_emp hcb, emp_sepConj]
  refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢
    ptsToU64 (p + 24#64) .full _ ∗ ptsToU64 (p + 32#64) .full _ ∗ ptsToU64 (p + 40#64) .full _ ∗
    ptsTo buf1 .full _ ∗ ptsToU32 (p + 352#64) .full _ ∗ _) ?_
  iterate 5 (refine sepConj_mono_right _ ?_)
  refine sepImp_intro ?_; rw [pure_eq_emp hsr, pure_eq_emp hss, emp_sepConj]
  have hmp := sepImp_mp_swap
    (ptsToU64 (p + 24#64) .full (BitVec.ofNat 64 cap1) ∗ ptsToU64 (p + 32#64) .full buf1 ∗
      ptsToU64 (p + 40#64) .full (BitVec.ofNat 64 sd.localIdentityPublic.length) ∗
      ptsTo buf1 .full sd.localIdentityPublic)
    (RustVecU8Own block (p + 24#64) .full sd.localIdentityPublic)
  exact Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ hmp) (by sep_perm))

/-- Stack slots & `o1` clone produced by Phase 3a1 Window 1 (`+0x1784 → +0x195c`). -/
private abbrev P3a1Win1Done (block : BitVec 64 → Nat → SepProp) (a : MdpFrontArgs) (spF : BitVec 64)
    (msgVer : BitVec 8) (o1 : BitVec 64) (locPub : List (BitVec 8)) : SepProp :=
  ptsToU64 (spF + 0x50#64) .full (a.futPtr + 0xf8#64) ∗
  ptsToU64 (spF + 0x58#64) .full (a.futPtr + 0xe0#64) ∗
  ptsToU64 (spF + 0x78#64) .full a.localAddrPtr ∗
  ptsToU64 (spF + 0x98#64) .full a.ctPtr ∗ ptsToUninit (spF + 0xa0#64) 8 ∗
  ptsToU32 (spF + 0xa8#64) .full (msgVer.zeroExtend 32) ∗ ptsToUninit (spF + 0xac#64) 4 ∗
  ptsToU64 (spF + 0xb0#64) .full a.cxPtr ∗ ptsToU64 (spF + 0xc0#64) .full o1 ∗
  ptsToUninit (spF + 0xc8#64) 0x308 ∗ ptsToU64 (spF + 0x3d0#64) .full a.remoteAddrPtr ∗
  ptsToUninit (spF + 0x3d8#64) 4 ∗ ptsToU8 (spF + 0x3dc#64) .full 3#8 ∗
  ptsToUninit (spF + 0x3dd#64) 3 ∗ ptsToU64 (spF + 0x3e0#64) .full (spF + 0x3dc#64) ∗
  ptsToU64 (spF + 0x3e8#64) .full a.ctPtr ∗ ptsToU64 (spF + 0x3f0#64) .full (spF + 0x3d0#64) ∗
  ptsToU64 (spF + 0x3f8#64) .full 0#64 ∗ ptsToU64 (spF + 0x400#64) .full 8#64 ∗
  ptsToU64 (spF + 0x408#64) .full 0#64 ∗ ClonedVecParts block o1 locPub

/-- Phase-3a1 exit / Phase-3a2 entry stack + cloned-parts state (`+0x1ba4`). -/
private abbrev P3a1Sp (block : BitVec 64 → Nat → SepProp) (a : MdpFrontArgs) (spF : BitVec 64)
    (bobSd1 : ProtoSessionData) (sc : ProtoChainData) (msgVer : BitVec 8)
    (o1 o2 o3 scW0 : BitVec 64) (scTail96 : List (BitVec 8)) : SepProp :=
  P3a1Win1Done block a spF msgVer o1 bobSd1.localIdentityPublic ∗
  ptsToUninit spF 0x28 ∗
  ptsToU64 (spF + 0x28#64) .full (BitVec.ofNat 64 bobSd1.remoteIdentityPublic.length) ∗
  ptsToU64 (spF + 0x30#64) .full scW0 ∗ ptsToU64 (spF + 0x38#64) .full o3 ∗
  ptsToUninit (spF + 0x40#64) 4 ∗ ptsToU32 (spF + 0x44#64) .full bobSd1.previousCounter ∗
  ptsToU64 (spF + 0x48#64) .full (BitVec.ofNat 64 bobSd1.rootKey.length) ∗
  ptsToU64 (spF + 0x60#64) .full (BitVec.ofNat 64 bobSd1.localIdentityPublic.length) ∗
  ptsToUninit (spF + 0x68#64) 16 ∗
  ptsToU32 (spF + 0x80#64) .full bobSd1.sessionVersion ∗ ptsToUninit (spF + 0x84#64) 0x14 ∗
  ptsToU64 (spF + 0xb8#64) .full o2 ∗
  ptsToUninit (spF + 0x410#64) 0x550 ∗ Words96At (spF + 0x960#64) scTail96 ∗
  ptsToUninit (spF + 0x9c0#64) 0x2e0 ∗
  ClonedVecParts block o2 bobSd1.remoteIdentityPublic ∗
  ClonedVecParts block o3 bobSd1.rootKey ∗
  ((ptsToU64 (spF + 0xb50#64) .full scW0 ∗ Words96At (spF + 0xb58#64) scTail96) -∗
    OptProtoChainOwn block (spF + 0xb50#64) .full (some sc))

/-- Stack slots `spF + 0x00..0x3f8` preserved across Phase 3b1 (`+0x1e80 → +0x3450`). -/
private abbrev P3a2Prefix (a : MdpFrontArgs) (spF : BitVec 64) : SepProp :=
  ptsToUninit spF 0x50 ∗ ptsToU64 (spF + 0x50#64) .full (a.futPtr + 0xf8#64) ∗
  ptsToUninit (spF + 0x58#64) 0x58 ∗ ptsToU64 (spF + 0xb0#64) .full a.cxPtr ∗
  ptsToUninit (spF + 0xb8#64) 0x324 ∗ ptsToU8 (spF + 0x3dc#64) .full 3#8 ∗
  ptsToUninit (spF + 0x3dd#64) 3 ∗ ptsToU64 (spF + 0x3e0#64) .full (spF + 0x3dc#64) ∗
  ptsToU64 (spF + 0x3e8#64) .full a.ctPtr ∗ ptsToU64 (spF + 0x3f0#64) .full (spF + 0x3d0#64)

/-- Phase-3a2 exit / Phase-3b entry stack + cloned `SessionStructure` state (`+0x1e80`). -/
private abbrev P3a2Sp (block : BitVec 64 → Nat → SepProp) (a : MdpFrontArgs) (spF : BitVec 64)
    (bobSd1 : ProtoSessionData) : SepProp :=
  P3a2Prefix a spF ∗
  ptsToU64 (spF + 0x3f8#64) .full 0#64 ∗ ptsToU64 (spF + 0x400#64) .full 8#64 ∗
  ptsToU64 (spF + 0x408#64) .full 0#64 ∗ ptsToUninit (spF + 0x410#64) 0x6b0 ∗
  SessionStructureOwn block (spF + 0xac0#64) .full bobSd1 ∗ ptsToUninit (spF + 0xc18#64) 0x88

section Phase3

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
variable {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
variable {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
variable {abortPre Frame : SepProp} {post : BitVec 64 → SepProp}

/-! ## 2. Phase 3a1: Clone Front (`+0x1784 → +0x1ba4`) -/

/-- Window 1 (`+0x1784 → +0x195c`): initializes `errs`, reads `messageVersion`, and clones
`localIdentityPublic`. -/
private theorem b16_phase3a1_win1_ok
    (d : Bug16MdpDeps pl ctx m F K pops sops abortPre) (a : MdpFrontArgs)
    {rb0 r7 : MachineRegs} {rem pa7 sa7 : Nat} {dqCt : Dfrac}
    {pm : PreKeySignalMessage} {innerAddrs : Option (List (BitVec 8))}
    {bobSd1 : ProtoSessionData}
    (ha : Bug16MdpArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3344 ≤ rb0.sp.toNat)
    (hrem_a : m.mallocStackNeed ≤ rem)
    (hpa_l : mallocPhysCost bobSd1.localIdentityPublic.length ≤ pa7)
    (hsa_l : mallocSlotsCost bobSd1.localIdentityPublic.length ≤ sa7)
    (hloc_ne : bobSd1.localIdentityPublic.length ≠ 0)
    (hloc_max : bobSd1.localIdentityPublic.length ≤ MAX_MALLOC_REQ)
    (hcore : B16CoreRegs rb0 r7 a)
    (hx25 : r7.x25 = (rb0.sp - 0xd10#64) + 0x3a0#64) (hx27 : r7.x27 = a.cxPtr)
    (hx28 : r7.x28 = (rb0.sp - 0xd10#64) + 0x210#64)
    (hk : ∀ o1 (r95c : MachineRegs),
      B16CoreRegs rb0 r95c a →
      r95c.x23 = BitVec.ofNat 64 bobSd1.localIdentityPublic.length →
      r95c.x25 = (rb0.sp - 0xd10#64) + 0x3a0#64 →
      r95c.x28 = bobSd1.sessionVersion.zeroExtend 64 →
      Reaches onExit (pl.atomAddr bug16MdpClosureAtom.id + 0x195c#64)
        (ctx ∗ regsOwn r95c ∗ StackBelow (rb0.sp - 0xd10#64) rem ∗
          MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
          SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] (some bobSd1) ∗
          ptsToUninit (a.futPtr + 0x250#64) 0x598 ∗
          P3a1Win1Done m.Block a (rb0.sp - 0xd10#64) pm.message.messageVersion o1 bobSd1.localIdentityPublic ∗
          ptsToUninit (rb0.sp - 0xd10#64) 0x50 ∗
          ptsToUninit ((rb0.sp - 0xd10#64) + 0x60#64) 0x18 ∗
          ptsToUninit ((rb0.sp - 0xd10#64) + 0x80#64) 0x18 ∗
          ptsToUninit ((rb0.sp - 0xd10#64) + 0xb8#64) 8 ∗
          ptsToUninit ((rb0.sp - 0xd10#64) + 0x410#64) 0x890 ∗
          PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
          m.Heap (pa7 - mallocPhysCost bobSd1.localIdentityPublic.length)
            (sa7 - mallocSlotsCost bobSd1.localIdentityPublic.length) ∗ Frame) post) :
    Reaches onExit (pl.atomAddr bug16MdpClosureAtom.id + 0x1784#64)
      (ctx ∗ regsOwn r7 ∗ StackBelow (rb0.sp - 0xd10#64) rem ∗
        P2cState pl m.Block a (rb0.sp - 0xd10#64) bobSd1 ∗
        PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
        m.Heap pa7 sa7 ∗ Frame) post := by
  set spF := rb0.sp - 0xd10#64
  rcases hcore with ⟨hsp, hx19, hx20, hx29, hsimd7⟩
  have hloc_63 : bobSd1.localIdentityPublic.length < 2 ^ 63 := Nat.lt_of_le_of_lt hloc_max max_malloc_req_lt_pow63
  have hfut_lt : a.futPtr.toNat + 0x7e8 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
  have hsp_lt : spF.toNat + 0xca0 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  dsimp only [P2cState]
  have harg70 := b16_arg70_split pl (a.futPtr + 0x70#64) a
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at harg70
  sep_rw [Entails.of_eq harg70]
  b16_split_uninit spF, 0xca0, [0x50, 16, 0x18, 8, 0x18, 8, 8, 4, 4, 8, 8, 8, 0x308, 8, 4, 1, 3, 8, 8, 8, 8, 8, 8, 0x890]
  refine b16_apply (pksm_peek_msgVer m.Block a.ctPtr dqCt pm innerAddrs) (hk := ?_)
  refine b16_apply (b16_sr_peel_loc_ver m.Block (a.futPtr + 0xe0#64) bobSd1 hloc_ne) (hk := ?_)
  sym_open_inv as ⟨cap1, buf1, hcap1_63, hbuf1_bnd⟩
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  b16_enter d b16Win1784Atom b16Win1784Atom_ok 0x1784 [0x74, 0x80, 0x94]
  rw [regs_eq_of_fields r7
    { r7 with
      sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr,
      x25 := spF + 0x3a0#64, x27 := a.cxPtr, x28 := spF + 0x210#64, x29 := rb0.sp - 0x60#64 }
    (hsp := hsp) (h19 := hx19) (h20 := hx20) (h25 := hx25) (h27 := hx27) (h28 := hx28) (h29 := hx29)]
  sym_steps to 0x60; sym_branch hbr_none
  · exact False.elim (b16_cap_ne_niche hcap1_63 (by simpa using hbr_none))
  b16_clone_vec d, b16Win1784Atom, 0x1784, rb0, hsimd7,
    bobSd1.localIdentityPublic, hloc_ne, hloc_max, hbuf1_bnd, pa7, sa7,
    0x6c, 0x74, 0x80, 0x84, 0x94, rS1, hcsS1, rA1, hcsA1, ho1_ne, ho1_bnd, rM1, hcsM1, hsimdM1
  sym_steps; sym_bind_regs r95c
  exit_b16_to ctx 0x195c#64
  sep_rw [sepImp_mp_swap
      (ptsToU64 (a.futPtr + 0xf8#64) .full (BitVec.ofNat 64 cap1) ∗
        ptsToU64 (a.futPtr + 0x100#64) .full buf1 ∗
        ptsToU64 (a.futPtr + 0x108#64) .full (BitVec.ofNat 64 bobSd1.localIdentityPublic.length) ∗
        ptsTo buf1 .full bobSd1.localIdentityPublic ∗
        ptsToU32 (a.futPtr + 0x240#64) .full bobSd1.sessionVersion)
      (SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] (some bobSd1)),
    sepImp_mp_swap (ptsToU8 (a.ctPtr + 0x70#64) dqCt pm.message.messageVersion)
      (PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs),
    Entails.of_eq harg70.symm]
  refine b16_apply (LibsignalBinary.Proofs.Cli.HandshakeClone0.clonedVecParts_nonempty
    (block := m.Block) hloc_ne hloc_63 ho1_ne ho1_bnd) (hk := ?_)
  rw [show (a.futPtr + 248#64) - 24#64 = a.futPtr + 0xe0#64 by clear * -; bv_omega]
  sep_rw [Entails.of_eq (b16_split_pair (spF + 0x50#64) (a.futPtr + 0xf8#64) (a.futPtr + 0xe0#64) (spF + 0x58#64))]
  exact Reaches.mono_pre (by dsimp only [P3a1Win1Done, ptsToU64, ptsToU32, ptsToU8, spF]; sep_perm)
    (hk rA1.x0 r95c ⟨rfl, rfl, rfl, rfl, simdV10To15Eq_upd hsimdM1⟩ rfl rfl rfl)

/-- Steps `+0x1784 → +0x1ba4`: initializes `errs`, reads `pm.message.messageVersion`, clones
`localIdentityPublic`, `remoteIdentityPublic`, `rootKey`, and `senderChain = some sc`, and skips
empty `receiverChains`, `pendingPreKey = none`, and `pendingKyberPreKey = none`. -/
private theorem b16_phase3a1_clone_front_ok
    (d : Bug16MdpDeps pl ctx m F K pops sops abortPre) (a : MdpFrontArgs)
    {rb0 r7 : MachineRegs} {rem pa7 sa7 : Nat} {dqCt : Dfrac}
    {pm : PreKeySignalMessage} {innerAddrs : Option (List (BitVec 8))}
    {bobSd1 : ProtoSessionData} {sc : ProtoChainData}
    (ha : Bug16MdpArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3344 ≤ rb0.sp.toNat)
    (hrem : bug16Phase3Stack m pops ≤ rem)
    (hpa7 : bug16Phase3Phys bobSd1 sc pops ≤ pa7) (hsa7 : bug16Phase3Slots bobSd1 sc pops ≤ sa7)
    (hsc : bobSd1.senderChain = some sc) (hrc : bobSd1.receiverChains = [])
    (hppk : bobSd1.pendingPreKey = none) (hpkp : bobSd1.pendingKyberPreKey = none)
    (hsc_bnd : ProtoChainCloneBounded sc)
    (hloc_ne : bobSd1.localIdentityPublic.length ≠ 0) (hloc_max : bobSd1.localIdentityPublic.length ≤ MAX_MALLOC_REQ)
    (hrem_ne : bobSd1.remoteIdentityPublic.length ≠ 0) (hrem_max : bobSd1.remoteIdentityPublic.length ≤ MAX_MALLOC_REQ)
    (hrk_ne : bobSd1.rootKey.length ≠ 0) (hrk_max : bobSd1.rootKey.length ≤ MAX_MALLOC_REQ)
    (hcore : B16CoreRegs rb0 r7 a)
    (hx25 : r7.x25 = (rb0.sp - 0xd10#64) + 0x3a0#64) (hx27 : r7.x27 = a.cxPtr)
    (hx28 : r7.x28 = (rb0.sp - 0xd10#64) + 0x210#64)
    (hk : ∀ o1 o2 o3 scW0 (scTail96 : List (BitVec 8)) (rBa4 : MachineRegs),
      scTail96.length = 96 → B16CoreRegs rb0 rBa4 a →
      rBa4.x22 = vecNoneNicheWord → rBa4.x23 = 8#64 → rBa4.x24 = vecNoneNicheWord → rBa4.x27 = 0#64 →
      let pa8 := pa7 - mallocPhysCost bobSd1.localIdentityPublic.length -
        mallocPhysCost bobSd1.remoteIdentityPublic.length -
        mallocPhysCost bobSd1.rootKey.length - bug16ChainClonePhys sc
      let sa8 := sa7 - mallocSlotsCost bobSd1.localIdentityPublic.length -
        mallocSlotsCost bobSd1.remoteIdentityPublic.length -
        mallocSlotsCost bobSd1.rootKey.length - bug16ChainCloneSlots sc
      Reaches onExit (pl.atomAddr bug16MdpClosureAtom.id + 0x1ba4#64)
        (ctx ∗ regsOwn rBa4 ∗ StackBelow (rb0.sp - 0xd10#64) rem ∗
          MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
          SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] (some bobSd1) ∗
          ptsToUninit (a.futPtr + 0x250#64) 0x598 ∗
          P3a1Sp m.Block a (rb0.sp - 0xd10#64) bobSd1 sc pm.message.messageVersion o1 o2 o3 scW0 scTail96 ∗
          PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
          m.Heap pa8 sa8 ∗ Frame) post) :
    Reaches onExit (pl.atomAddr bug16MdpClosureAtom.id + 0x1784#64)
      (ctx ∗ regsOwn r7 ∗ StackBelow (rb0.sp - 0xd10#64) rem ∗
        P2cState pl m.Block a (rb0.sp - 0xd10#64) bobSd1 ∗
        PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
        m.Heap pa7 sa7 ∗ Frame) post := by
  set spF := rb0.sp - 0xd10#64
  have hrem_63 : bobSd1.remoteIdentityPublic.length < 2 ^ 63 := Nat.lt_of_le_of_lt hrem_max max_malloc_req_lt_pow63
  have hrk_63 : bobSd1.rootKey.length < 2 ^ 63 := Nat.lt_of_le_of_lt hrk_max max_malloc_req_lt_pow63
  have hsp_lt : spF.toNat + 0xca0 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have hrem_a : m.mallocStackNeed ≤ rem := by dsimp only [bug16Phase3Stack] at hrem; omega
  have hrem_ch : 208 + m.mallocStackNeed ≤ rem := by dsimp only [bug16Phase3Stack] at hrem; omega
  have hpa_c : mallocPhysCost bobSd1.localIdentityPublic.length +
      mallocPhysCost bobSd1.remoteIdentityPublic.length +
      mallocPhysCost bobSd1.rootKey.length + bug16ChainClonePhys sc ≤ pa7 := by
    dsimp only [bug16Phase3Phys] at hpa7; omega
  have hsa_c : mallocSlotsCost bobSd1.localIdentityPublic.length +
      mallocSlotsCost bobSd1.remoteIdentityPublic.length +
      mallocSlotsCost bobSd1.rootKey.length + bug16ChainCloneSlots sc ≤ sa7 := by
    dsimp only [bug16Phase3Slots] at hsa7; omega
  refine b16_phase3a1_win1_ok m d a ha hsp0 hf_le hrem_a (by omega) (by omega) hloc_ne hloc_max
    hcore hx25 hx27 hx28 fun o1 r95c hcore9 h23_9 h25_9 h28_9 => ?_
  rcases hcore9 with ⟨hsp9, h19_9, h20_9, h29_9, hsimdM1'⟩
  have hspF : rb0.sp - 0xd10#64 = spF := rfl
  simp only [hspF]
  b16_split_uninit spF, 0x50, [0x28, 8, 8, 8, 4, 4, 8]
  b16_split_uninit (spF + 0x60#64), 0x18, [8, 16]
  b16_split_uninit (spF + 0x80#64), 0x18, [4, 0x14]
  b16_split_uninit (spF + 0x410#64), 0x890, [104, 0x4e8, 32, 32, 32, 0x2e0]
  dsimp only [SessionRecordRawOwn, OptSessionStructureOwn, SessionStructureOwn]
  sym_open_inv as ⟨hsr_368, hss_344⟩
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine b16_apply (unpack_rustVecU8_nonempty m.Block (a.futPtr + 0x110#64)
      bobSd1.remoteIdentityPublic hrem_ne) (hk := ?_)
  sym_open_inv as ⟨buf2, hbuf2_bnd⟩
  refine b16_apply (unpack_rustVecU8_nonempty m.Block (a.futPtr + 0x128#64)
      bobSd1.rootKey hrk_ne) (hk := ?_)
  sym_open_inv as ⟨buf3, hbuf3_bnd⟩
  rw [hsc, hrc]; dsimp only [OptProtoChainOwn]
  refine b16_apply (protoChain_peek_cap m.Block (a.futPtr + 0x188#64) sc) (hk := ?_)
  sym_open_inv as ⟨scCap, hscCap63⟩
  refine b16_apply (peek_vecProtoChain_len m.Block (a.futPtr + 0x140#64) []) (hk := ?_)
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  -- Window 2: +0x195c..+0x1a40
  b16_enter d b16Win195cAtom b16Win195cAtom_ok 0x195c [0x10, 0x1c, 0x30, 0x4c, 0x58, 0x6c, 0x98]
  rw [regs_eq_of_fields r95c
    { r95c with
      sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr,
      x23 := BitVec.ofNat 64 bobSd1.localIdentityPublic.length,
      x25 := spF + 0x3a0#64, x28 := bobSd1.sessionVersion.zeroExtend 64, x29 := rb0.sp - 0x60#64 }
    (hsp := hsp9) (h19 := h19_9) (h20 := h20_9) (h23 := h23_9) (h25 := h25_9) (h28 := h28_9) (h29 := h29_9)]
  set pa7_1 := pa7 - mallocPhysCost bobSd1.localIdentityPublic.length
  set sa7_1 := sa7 - mallocSlotsCost bobSd1.localIdentityPublic.length
  b16_clone_vec d, b16Win195cAtom, 0x195c, rb0, hsimdM1',
    bobSd1.remoteIdentityPublic, hrem_ne, hrem_max, hbuf2_bnd, pa7_1, sa7_1,
    0x08, 0x10, 0x1c, 0x20, 0x30, rS2, hcsS2, rA2, hcsA2, ho2_ne, ho2_bnd, rM2, hcsM2, hsimdM2
  set pa7_2 := pa7_1 - mallocPhysCost bobSd1.remoteIdentityPublic.length
  set sa7_2 := sa7_1 - mallocSlotsCost bobSd1.remoteIdentityPublic.length
  b16_clone_vec d, b16Win195cAtom, 0x195c, rb0, hsimdM2,
    bobSd1.rootKey, hrk_ne, hrk_max, hbuf3_bnd, pa7_2, sa7_2,
    0x44, 0x4c, 0x58, 0x5c, 0x6c, rS3, hcsS3, rA3, hcsA3, ho3_ne, ho3_bnd, rM3, hcsM3, hsimdM3
  sym_steps to 0x8c; sym_branch hbr_sc
  · exact False.elim (b16_cap_ne_niche hscCap63 (by simpa using hbr_sc))
  sep_rw [sepImp_mp_swap (ptsToU64 (a.futPtr + 0x188#64) .full (BitVec.ofNat 64 scCap))
    (ProtoChainOwn m.Block (a.futPtr + 0x188#64) .full sc)]
  sym_steps to 0x98
  set pa7_3 := pa7_2 - mallocPhysCost bobSd1.rootKey.length
  set sa7_3 := sa7_2 - mallocSlotsCost bobSd1.rootKey.length
  b16_call_simd (liftB16AtomOk b16Win195cAtom 0x195c
    (d.chain_clone_ok (spF + 0x410#64) (a.futPtr + 0x188#64) .full sc pa7_3 sa7_3)),
    rb0, hsimdM3, rCh, hcsCh, hsimdCh
  refine b16_apply (reloc_protoChain m.Block .full sc (spF + 0x410#64) (spF + 0xb50#64) (by bv_omega)) (hk := ?_)
  sym_open_inv as ⟨scBs, hscBs_len⟩
  have hsc_sp : ptsTo (spF + 0x410#64) .full scBs =
      (ptsToU64 (spF + 0x410#64) .full (word64OfBytesLE scBs 0) ∗
        Words96At (spF + 0x418#64) (scBs.drop 8)) := by
    rw [split_ptsTo_word64 (spF + 0x410#64) (n := 96) hscBs_len,
      show (spF + 0x410#64) + 8#64 = spF + 0x418#64 by bv_omega,
      ptsTo_eq_words96 (spF + 0x418#64) (by simp [hscBs_len])]
  sep_rw [Entails.of_eq hsc_sp]
  dsimp only [Words96At]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_steps; sym_bind_regs rAd8
  exit_b16_to ctx 0x1ad8#64
  refine b16_apply (repack_vec_nonempty m.Block (a.futPtr + 0x110#64) buf2 rA2.x0
      hrem_ne hrem_63 ho2_ne ho2_bnd)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine b16_apply (repack_vec_nonempty m.Block (a.futPtr + 0x128#64) buf3 rA3.x0
      hrk_ne hrk_63 ho3_ne ho3_bnd)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  sep_rw [sepImp_mp_swap (ptsToU64 (a.futPtr + 0x150#64) .full 0#64)
    (VecProtoChainOwn m.Block (a.futPtr + 0x140#64) .full [])]
  have hsc_re := hsc_sp.symm
  dsimp only [Words96At] at hsc_re; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hsc_re
  sep_rw [Entails.of_eq hsc_re, bupd_pts (spF + 0x410#64) hscBs_len]
  b16_merge_uninit (spF + 0x410#64), 0x550, [104, 0x4e8]
  have hw96_dst := b16_pairs96_to_words96 (spF + 0x960#64) (by simp [hscBs_len] : (scBs.drop 8).length = 96)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hw96_dst
  sep_rw [Entails.of_eq hw96_dst]
  have hsc_wand := b16_adapt_sc_wand m.Block (spF + 0xb50#64) sc hscBs_len
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hsc_wand
  refine b16_apply hsc_wand (hk := ?_)
  rw [hppk, hpkp]; dsimp only [OptPendingPreKeyOwn, OptPendingKyberOwn]
  sym_open_inv as ⟨ppkTail, pkpTail, hppk48, hppkTl, hpkp32, hpkpTl⟩
  -- Windows 3..6: +0x1ad8 → +0x1b30 → +0x1b48 → +0x1b94 → +0x1ba4
  b16_enter d b16Win1ad8Atom b16Win1ad8Atom_ok 0x1ad8
  sym_steps; sym_bind_regs rB30; exit_b16_to ctx 0x1b30#64
  b16_enter d b16Win1b30Atom b16Win1b30Atom_ok 0x1b30
  sym_steps; sym_bind_regs rB48; exit_b16_to ctx 0x1b48#64
  b16_enter d b16Win1b48Atom b16Win1b48Atom_ok 0x1b48
  sym_steps; sym_bind_regs rB94; exit_b16_to ctx 0x1b94#64
  b16_enter d b16Win1b94Atom b16Win1b94Atom_ok 0x1b94
  sym_steps; sym_bind_regs rBa4; exit_b16_to ctx 0x1ba4#64
  have hppk_ok := b16_pack_none_ppk m.Block (a.futPtr + 0x1f0#64)
    (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using hppk48) hppkTl
  have hpkp_ok := b16_pack_none_pkp m.Block (a.futPtr + 0x220#64)
    (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using hpkp32) hpkpTl
  have hss_ok := b16_fold_ss m.Block (a.futPtr + 0xf8#64) bobSd1
    (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using hss_344)
  have hsr_ok := b16_fold_sr m.Block (a.futPtr + 0xe0#64) bobSd1 hsr_368
  rw [hsc, hrc, hppk, hpkp] at hss_ok; dsimp only [OptProtoChainOwn] at hss_ok
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hppk_ok hpkp_ok hss_ok hsr_ok
  sep_rw [hppk_ok, hpkp_ok, hss_ok, hsr_ok]
  have hsimdBa4 : SimdV10To15Eq rb0 rBa4 := by
    dsimp only [SimdV10To15Eq, rBa4, rB94, rB48, rB30, rAd8]; exact hsimdCh
  exact Reaches.mono_pre (by dsimp only [P3a1Sp, P3a1Win1Done, ptsToU64, ptsToU32, ptsToU8, spF, pa7_1, sa7_1, pa7_2, sa7_2, pa7_3, sa7_3]; sep_perm)
    (hk o1 rA2.x0 rA3.x0 (word64OfBytesLE scBs 0) (scBs.drop 8) rBa4 (by simp [hscBs_len])
      ⟨rfl, rfl, rfl, rfl, hsimdBa4⟩ rfl rfl rfl rfl)

/-! ## 3. Phase 3a2: Clone Tail, Assemble `SessionStructure`, & Version Mismatch (`+0x1ba4 → +0x1e80`) -/

/-- Steps `+0x1ba4 → +0x1e80`: clones `aliceBaseKey` and `pqRatchetState`, packs the cloned
`SessionStructureOwn` at `spF + 0xac0`, and takes the `bobSd1.sessionVersion ≠ pm.message.messageVersion`
branch to `+0x1e80`. -/
private theorem b16_phase3a2_clone_assemble_ok
    (d : Bug16MdpDeps pl ctx m F K pops sops abortPre) (a : MdpFrontArgs)
    {rb0 rBa4 : MachineRegs} {rem pa8 sa8 : Nat} {o1 o2 o3 scW0 : BitVec 64}
    {scTail96 : List (BitVec 8)} {bobSd1 : ProtoSessionData} {sc : ProtoChainData} {msgVer : BitVec 8}
    (ha : Bug16MdpArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3344 ≤ rb0.sp.toNat)
    (hrem : m.mallocStackNeed ≤ rem)
    (hpa8 : mallocPhysCost bobSd1.aliceBaseKey.length + mallocPhysCost bobSd1.pqRatchetState.length ≤ pa8)
    (hsa8 : mallocSlotsCost bobSd1.aliceBaseKey.length + mallocSlotsCost bobSd1.pqRatchetState.length ≤ sa8)
    (hsc : bobSd1.senderChain = some sc) (hrc : bobSd1.receiverChains = [])
    (hppk : bobSd1.pendingPreKey = none) (hpkp : bobSd1.pendingKyberPreKey = none)
    (habk_ne : bobSd1.aliceBaseKey.length ≠ 0) (habk_max : bobSd1.aliceBaseKey.length ≤ MAX_MALLOC_REQ)
    (hpq_ne : bobSd1.pqRatchetState.length ≠ 0) (hpq_max : bobSd1.pqRatchetState.length ≤ MAX_MALLOC_REQ)
    (hver_nz : bobSd1.sessionVersion ≠ 0#32) (hver_ne : bobSd1.sessionVersion ≠ msgVer.zeroExtend 32)
    (hsc96 : scTail96.length = 96)
    (hcore : B16CoreRegs rb0 rBa4 a)
    (hx22 : rBa4.x22 = vecNoneNicheWord) (hx23 : rBa4.x23 = 8#64)
    (hx24 : rBa4.x24 = vecNoneNicheWord) (hx27 : rBa4.x27 = 0#64)
    (hk : ∀ rE80 : MachineRegs,
      B16CoreRegs rb0 rE80 a → rE80.x9 = msgVer.zeroExtend 64 →
      let pa9 := pa8 - mallocPhysCost bobSd1.aliceBaseKey.length -
        mallocPhysCost bobSd1.pqRatchetState.length
      let sa9 := sa8 - mallocSlotsCost bobSd1.aliceBaseKey.length -
        mallocSlotsCost bobSd1.pqRatchetState.length
      Reaches onExit (pl.atomAddr bug16MdpClosureAtom.id + 0x1e80#64)
        (ctx ∗ regsOwn rE80 ∗ StackBelow (rb0.sp - 0xd10#64) rem ∗
          SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] (some bobSd1) ∗
          P3a2Sp m.Block a (rb0.sp - 0xd10#64) bobSd1 ∗ m.Heap pa9 sa9 ∗ Frame) post) :
    Reaches onExit (pl.atomAddr bug16MdpClosureAtom.id + 0x1ba4#64)
      (ctx ∗ regsOwn rBa4 ∗ StackBelow (rb0.sp - 0xd10#64) rem ∗
        SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] (some bobSd1) ∗
        P3a1Sp m.Block a (rb0.sp - 0xd10#64) bobSd1 sc msgVer o1 o2 o3 scW0 scTail96 ∗
        m.Heap pa8 sa8 ∗ Frame) post := by
  set spF := rb0.sp - 0xd10#64
  rcases hcore with ⟨hsp, hx19, hx20, hx29, hsimdBa4⟩
  have habk_63 : bobSd1.aliceBaseKey.length < 2 ^ 63 := Nat.lt_of_le_of_lt habk_max max_malloc_req_lt_pow63
  have hpq_63 : bobSd1.pqRatchetState.length < 2 ^ 63 := Nat.lt_of_le_of_lt hpq_max max_malloc_req_lt_pow63
  have hfut_lt : a.futPtr.toNat + 0x7e8 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
  have hsp_lt : spF.toNat + 0xca0 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  dsimp only [P3a1Sp, P3a1Win1Done]
  b16_split_uninit spF, 0x28, [8, 8, 8, 4, 4, 4, 4]
  refine b16_mat_u64 spF (hk := fun u0 => ?_)
  refine b16_mat_u64 (spF + 8#64) (hk := fun u8 => ?_)
  refine b16_mat_u64 (spF + 0x10#64) (hk := fun u10 => ?_)
  refine b16_mat_u32 (spF + 0x18#64) (hk := fun u18 => ?_)
  refine b16_mat_u32 (spF + 0x1c#64) (hk := fun u1c => ?_)
  refine b16_mat_u32 (spF + 0x20#64) (hk := fun u20 => ?_)
  refine b16_mat_u32 (spF + 0x24#64) (hk := fun u24 => ?_)
  have hp20 : (ptsToU32 (spF + 0x20#64) .full u20 ∗ ptsToU32 (spF + 0x24#64) .full u24) =
      ptsTo (spF + 0x20#64) .full (leBytes32 u20 ++ leBytes32 u24) := by
    dsimp only [ptsToU32]; symm
    simpa only [AtomSep.length_leBytes32, BitVec.add_assoc, BitVec.reduceAdd] using
      ptsTo_append (addr := spF + 0x20#64) (dq := .full) (bs1 := leBytes32 u20) (bs2 := leBytes32 u24) (by simp)
  sep_rw [Entails.of_eq hp20, Entails.of_eq (b16_join_pair (spF + 0xb8#64) o2 o1 (spF + 0xc0#64))]
  b16_split_uninit (spF + 0x9c0#64), 0x2e0, [0x100, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 16, 16, 16, 16, 16, 16, 8, 8, 8, 4, 4, 8, 4, 4, 8, 8, 8, 4, 4, 4, 4, 8, 0x88]
  refine b16_mat_uninit (spF + 0xbe4#64) 4 (hk := fun padPpk hpPpk => ?_)
  refine b16_mat_uninit (spF + 0xc04#64) 4 (hk := fun padPkp hpPkp => ?_)
  have hsc96_pairs : Words96At (spF + 0x960#64) scTail96 =
      LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a.Pairs96At (spF + 0x960#64) scTail96 := by
    rw [← ptsTo_eq_words96 (spF + 0x960#64) hsc96,
      LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a.ptsTo_eq_pairs96 (spF + 0x960#64) hsc96]
  sep_rw [Entails.of_eq hsc96_pairs]
  dsimp only [LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a.Pairs96At,
    SessionRecordRawOwn, OptSessionStructureOwn, SessionStructureOwn]
  sym_open_inv as ⟨hsr_368, hss_344⟩
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine b16_apply (unpack_rustVecU8_nonempty m.Block (a.futPtr + 0x158#64)
      bobSd1.aliceBaseKey habk_ne) (hk := ?_)
  sym_open_inv as ⟨bufA, hbufA_bnd⟩
  refine b16_apply (unpack_rustVecU8_nonempty m.Block (a.futPtr + 0x170#64)
      bobSd1.pqRatchetState hpq_ne) (hk := ?_)
  sym_open_inv as ⟨bufPq, hbufPq_bnd⟩
  have hreg_u64 := regIds_u32_pair_eq_u64 (a.futPtr + 0x248#64)
    bobSd1.remoteRegistrationId bobSd1.localRegistrationId
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hreg_u64 ⊢
  sep_rw [Entails.of_eq hreg_u64]
  -- Window 7: +0x1ba4..+0x1d30
  b16_enter d b16Win1ba4Atom b16Win1ba4Atom_ok 0x1ba4 [0x14, 0x20, 0x34, 0x54, 0x60, 0x74]
  rw [regs_eq_of_fields rBa4
    { rBa4 with
      sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr, x22 := vecNoneNicheWord,
      x23 := 8#64, x24 := vecNoneNicheWord, x27 := 0#64, x29 := rb0.sp - 0x60#64 }
    (hsp := hsp) (h19 := hx19) (h20 := hx20) (h22 := hx22) (h23 := hx23) (h24 := hx24)
    (h27 := hx27) (h29 := hx29)]
  b16_clone_vec d, b16Win1ba4Atom, 0x1ba4, rb0, hsimdBa4,
    bobSd1.aliceBaseKey, habk_ne, habk_max, hbufA_bnd, pa8, sa8,
    0x0c, 0x14, 0x20, 0x24, 0x34, rSA, hcsSA, rAA, hcsAA, hoA_ne, hoA_bnd, rMA, hcsMA, hsimdMA
  set pa8_1 := pa8 - mallocPhysCost bobSd1.aliceBaseKey.length
  set sa8_1 := sa8 - mallocSlotsCost bobSd1.aliceBaseKey.length
  b16_clone_vec d, b16Win1ba4Atom, 0x1ba4, rb0, hsimdMA,
    bobSd1.pqRatchetState, hpq_ne, hpq_max, hbufPq_bnd, pa8_1, sa8_1,
    0x44, 0x54, 0x60, 0x64, 0x74, rSPq, hcsSPq, rAPq, hcsAPq, hoPq_ne, hoPq_bnd, rMPq, hcsMPq, hsimdMPq
  sym_steps to 0x188; sym_branch hbr_ver; swap
  · exfalso; simp [hver_nz] at hbr_ver; exact hver_ne (by bv_omega)
  sym_bind_regs rE80
  exit_b16_to ctx 0x1e80#64
  refine b16_apply (repack_vec_nonempty m.Block (a.futPtr + 0x158#64) bufA rAA.x0
      habk_ne habk_63 hoA_ne hoA_bnd)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine b16_apply (repack_vec_nonempty m.Block (a.futPtr + 0x170#64) bufPq rAPq.x0
      hpq_ne hpq_63 hoPq_ne hoPq_bnd)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  sep_rw [Entails.of_eq hreg_u64.symm]
  have hss_re := b16_fold_ss m.Block (a.futPtr + 0xf8#64) bobSd1
    (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using hss_344)
  have hsr_re := b16_fold_sr m.Block (a.futPtr + 0xe0#64) bobSd1 hsr_368
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hss_re hsr_re
  sep_rw [hss_re, hsr_re]
  have hd8_eq : BitVec.truncate 64 rMPq.simd.v8 =
      (BitVec.zeroExtend 64 bobSd1.remoteRegistrationId |||
        BitVec.zeroExtend 64 bobSd1.localRegistrationId <<< 32) := by
    rw [hcsMPq.d8_eq, hcsAPq.d8_eq, hcsSPq.d8_eq, hcsMA.d8_eq, hcsAA.d8_eq, hcsSA.d8_eq]; simp
  rw [hd8_eq]
  have hdst_reg := (regIds_u32_pair_eq_u64 (spF + 0xc10#64)
    bobSd1.remoteRegistrationId bobSd1.localRegistrationId).symm
  dsimp only [ptsToU64] at hdst_reg; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hdst_reg
  sep_rw [Entails.of_eq hdst_reg]
  have hv1 := pack_clonedVecParts (block := m.Block) (hdrPtr := spF + 0xac0#64) (outBuf := o1) (bs := bobSd1.localIdentityPublic) (by bv_omega)
  have hv2 := pack_clonedVecParts (block := m.Block) (hdrPtr := spF + 0xad8#64) (outBuf := o2) (bs := bobSd1.remoteIdentityPublic) (by bv_omega)
  have hv3 := pack_clonedVecParts (block := m.Block) (hdrPtr := spF + 0xaf0#64) (outBuf := o3) (bs := bobSd1.rootKey) (by bv_omega)
  have hv4 := b16_pack_empty_vecProtoChain m.Block (spF + 0xb08#64) (by bv_omega)
  have hv5 := pack_clonedVecParts (block := m.Block) (hdrPtr := spF + 0xb20#64) (outBuf := rAA.x0) (bs := bobSd1.aliceBaseKey) (by bv_omega)
  have hv6 := pack_clonedVecParts (block := m.Block) (hdrPtr := spF + 0xb38#64) (outBuf := rAPq.x0) (bs := bobSd1.pqRatchetState) (by bv_omega)
  have hv7 := sepImp_mp_swap (ptsToU64 (spF + 0xb50#64) .full scW0 ∗ Words96At (spF + 0xb58#64) scTail96)
    (OptProtoChainOwn m.Block (spF + 0xb50#64) .full (some sc))
  have hv8 := pack_clonedOptPpkParts (block := m.Block) (p := spF + 0xbb8#64)
    (wCap := vecNoneNicheWord) (wBuf := u10) (wTs := u8) (wOpt0 := u20) (wOpt1 := u24)
    (wSpk := u1c) (padEnd := padPpk) (opt := none) (by bv_omega) hpPpk
  have hv9 := pack_clonedOptPkpParts (block := m.Block) (p := spF + 0xbe8#64)
    (wCap := vecNoneNicheWord) (wBuf := u0) (wId := u18) (pad := padPkp) (opt := none)
    (by bv_omega) hpPkp
  dsimp only [ClonedOptPpkParts, ClonedOptPkpParts] at hv8 hv9
  rw [pure_eq_emp rfl, sepConj_emp] at hv8 hv9
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hv1 hv2 hv3 hv4 hv5 hv6 hv7 hv8 hv9
  dsimp only [Words96At, ptsToU64, ptsToU32, ptsToU128] at hv1 hv2 hv3 hv4 hv5 hv6 hv7 hv8 hv9 ⊢
  sep_rw [hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9]
  have hfold_ss := b16_fold_ss m.Block (spF + 0xac0#64) bobSd1 (by bv_omega)
  rw [hsc, hrc, hppk, hpkp] at hfold_ss
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hfold_ss
  refine b16_apply hfold_ss (by dsimp only [ptsToU32]; sep_frame; exact Entails.rfl) ?_
  b16_forget [bupd_u64 spF, bupd_u64 (spF + 8#64), bupd_u64 (spF + 0x10#64),
    bupd_u32 (spF + 0x18#64), bupd_u32 (spF + 0x1c#64), bupd_raw (spF + 0x20#64),
    bupd_u64 (spF + 0x28#64), bupd_u64 (spF + 0x30#64), bupd_u64 (spF + 0x38#64),
    bupd_u32 (spF + 0x44#64), bupd_u64 (spF + 0x48#64), bupd_u64 (spF + 0x58#64),
    bupd_u64 (spF + 0x60#64), bupd_u64 (spF + 0x78#64), bupd_u32 (spF + 0x80#64),
    bupd_u64 (spF + 0x98#64), bupd_u64 (spF + 0xa0#64), bupd_u32 (spF + 0xa8#64),
    bupd_raw (spF + 0xb8#64), bupd_u64 (spF + 0x3d0#64),
    bupd_raw (spF + 0x960#64), bupd_raw (spF + 0x980#64), bupd_raw (spF + 0x9a0#64)]
  b16_merge_uninit spF, 80, [8, 8, 8, 4, 4, 8, 8, 8, 8, 4, 4, 8]
  b16_merge_uninit (spF + 0x58#64), 0x58, [8, 8, 16, 8, 4, 0x14, 8, 8, 4, 4]
  b16_merge_uninit (spF + 0xb8#64), 0x324, [16, 0x308, 8, 4]
  b16_merge_uninit (spF + 0x410#64), 0x6b0, [0x550, 32, 32, 32, 0x100]
  exact Reaches.mono_pre (by dsimp only [P3a2Sp, P3a2Prefix, spF, pa8_1, sa8_1]; sep_perm)
    (hk rE80 ⟨rfl, rfl, rfl, rfl, simdV10To15Eq_upd hsimdMPq⟩ rfl)

/-! ## 4. Phase 3b: Error Path, Cleanup, `Poll::Ready(Err)`, & Return (`+0x1e80 → ret`) -/

private theorem b16_ss_peek_cap (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (sd : ProtoSessionData) :
    SessionStructureOwn block p .full sd ⊢
      ∃ₛ c0 : Nat, ⌜c0 < 2 ^ 63⌝ ∗ ptsToU64 p .full (BitVec.ofNat 64 c0) ∗
        (ptsToU64 p .full (BitVec.ofNat 64 c0) -∗ SessionStructureOwn block p .full sd) := by
  conv => lhs; unfold SessionStructureOwn
  refine pure_sepConj_elim_left fun hb344 => ?_
  conv => lhs; arg 1; unfold RustVecU8Own
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun c0 => ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun b0 => ?_
  simp only [sepConj_assoc, ↓reduceIte]; refine pure_sepConj_elim_left fun hpv => ?_
  refine Entails.trans ?_ (sepExists_intro _ c0); rw [pure_eq_emp hpv.2.2.1, emp_sepConj]
  refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ ptsToU64 p .full _ ∗ _)
    (sepConj_mono_right _ (sepImp_intro ?_))
  unfold SessionStructureOwn; rw [pure_eq_emp hb344, emp_sepConj]
  have hv : (ptsToU64 p .full (BitVec.ofNat 64 c0) ∗ ptsToU64 (p + 8#64) .full b0 ∗
      ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 sd.localIdentityPublic.length) ∗
      (if c0 = 0 then emp else ptsTo b0 .full sd.localIdentityPublic ∗
        ptsToUninit (b0 + BitVec.ofNat 64 sd.localIdentityPublic.length)
          (c0 - sd.localIdentityPublic.length) ∗ block b0 c0)) ⊢
      RustVecU8Own block p .full sd.localIdentityPublic := by
    unfold RustVecU8Own; refine Entails.trans ?_ (sepExists_intro _ c0)
    refine Entails.trans ?_ (sepExists_intro _ b0)
    rw [pure_eq_emp hpv, emp_sepConj]; simp only [↓reduceIte]; sep_perm
  refine Entails.trans (by sep_frame; exact Entails.rfl)
    (Entails.trans (sepConj_mono_left _ hv) (by sep_perm))

private theorem b16_sr_peek_prev0_cap (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (sd : ProtoSessionData) :
    SessionRecordRawOwn block p .full [] (some sd) ⊢
      ∃ₛ c0 : Nat, ⌜c0 < 2 ^ 63⌝ ∗
        ptsToU64 (p + 16#64) .full 0#64 ∗ ptsToU64 (p + 24#64) .full (BitVec.ofNat 64 c0) ∗
        ((ptsToU64 (p + 16#64) .full 0#64 ∗ ptsToU64 (p + 24#64) .full (BitVec.ofNat 64 c0)) -∗
          SessionRecordRawOwn block p .full [] (some sd)) := by
  conv => lhs; unfold SessionRecordRawOwn OptSessionStructureOwn; dsimp only
  refine pure_sepConj_elim_left fun hsr => ?_
  conv => lhs; arg 1; unfold RustVecVecU8Own; simp only [List.length_nil]
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun pCap => ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun pBuf => ?_
  simp only [sepConj_assoc]; refine pure_sepConj_elim_left fun hp => ?_
  sep_rw [b16_ss_peek_cap block (p + 24#64) sd]
  refine b16_sepExists_mul fun c0 => b16_pure_mul fun hc0 => ?_
  refine Entails.trans ?_ (sepExists_intro _ c0); rw [pure_eq_emp hc0, emp_sepConj]
  refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢
      ptsToU64 (p + 16#64) .full 0#64 ∗ ptsToU64 (p + 24#64) .full (BitVec.ofNat 64 c0) ∗ _)
    (sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_)))
  unfold SessionRecordRawOwn OptSessionStructureOwn; dsimp only
  rw [pure_eq_emp hsr, emp_sepConj]
  have hmp := sepImp_mp_swap (ptsToU64 (p + 24#64) .full (BitVec.ofNat 64 c0))
    (SessionStructureOwn block (p + 24#64) .full sd)
  have hv : (ptsToU64 p .full (BitVec.ofNat 64 pCap) ∗ ptsToU64 (p + 8#64) .full pBuf ∗
      ptsToU64 (p + 16#64) .full 0#64 ∗
      (if pCap = 0 then emp else ptsToUninit pBuf (24 * pCap) ∗ block pBuf (24 * pCap))) ⊢
      RustVecVecU8Own block p .full [] := by
    unfold RustVecVecU8Own
    simp only [List.length_nil, LibsignalBinary.Proofs.Protocol.DefsLayout.RustVecU8SliceOwn,
      emp_sepConj, ↓reduceIte, Nat.sub_zero, Nat.mul_zero, BitVec.add_zero]
    refine Entails.trans ?_ (sepExists_intro _ pCap); refine Entails.trans ?_ (sepExists_intro _ pBuf)
    rw [pure_eq_emp hp, emp_sepConj]; sep_perm
  simp only [LibsignalBinary.Proofs.Protocol.DefsLayout.RustVecU8SliceOwn,
    emp_sepConj, ↓reduceIte, Nat.sub_zero, Nat.mul_zero, BitVec.add_zero]
  refine Entails.trans (by sep_frame; exact Entails.rfl)
    (Entails.trans (sepConj_mono_left _ hmp)
      (Entails.trans (by sep_frame; exact Entails.rfl)
        (Entails.trans (sepConj_mono_left _ hv) (by sep_perm))))

/-- Steps `+0x1e80 → +0x3450`: runs `try_decrypt_from_record::{closure#0}`, pushes the version-mismatch
error into `errs`, drops the cloned `SessionStructure`, and skips logging (`MAX_LOG_LEVEL_FILTER = 0`). -/
private theorem b16_phase3b1_try_dec_ok
    (d : Bug16MdpDeps pl ctx m F K pops sops abortPre) (a : MdpFrontArgs)
    {rb0 rE80 : MachineRegs} {rem pa9 sa9 : Nat} {bobSd1 : ProtoSessionData} {msgVer : BitVec 8}
    (_ha : Bug16MdpArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3344 ≤ rb0.sp.toNat)
    (hrem : bug16Phase3Stack m pops ≤ rem)
    (hpa9 : pops.callPhys ≤ pa9) (hsa9 : pops.callSlots ≤ sa9)
    (hcore : B16CoreRegs rb0 rE80 a) (hx9 : rE80.x9 = msgVer.zeroExtend 64)
    (hk : ∀ errCap errBuf pa10 sa10 (r450 : MachineRegs),
      0 < errCap → errCap < 2 ^ 63 → 48 * errCap < 2 ^ 63 →
      errBuf ≠ 0#64 → errBuf.toNat % 8 = 0 → errBuf.toNat + 48 * errCap ≤ 2 ^ 64 →
      pa9 - pops.callPhys ≤ pa10 → sa9 - pops.callSlots ≤ sa10 →
      B16CoreRegs rb0 r450 a →
      r450.x25 = (rb0.sp - 0xd10#64) + 0x3a0#64 →
      r450.x27 = a.cxPtr → r450.x28 = (rb0.sp - 0xd10#64) + 0x210#64 →
      Reaches onExit (pl.atomAddr bug16MdpClosureAtom.id + 0x3450#64)
        (ctx ∗ regsOwn r450 ∗ StackBelow (rb0.sp - 0xd10#64) rem ∗
          SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] (some bobSd1) ∗
          P3a2Prefix a (rb0.sp - 0xd10#64) ∗
          ptsToU64 ((rb0.sp - 0xd10#64) + 0x3f8#64) .full (BitVec.ofNat 64 errCap) ∗
          ptsToU64 ((rb0.sp - 0xd10#64) + 0x400#64) .full errBuf ∗
          ptsToU64 ((rb0.sp - 0xd10#64) + 0x408#64) .full 1#64 ∗
          ptsToU64 ((rb0.sp - 0xd10#64) + 0x410#64) .full vecNoneNicheWord ∗
          ptsToUninit ((rb0.sp - 0xd10#64) + 0x418#64) 0x800 ∗
          ptsToUninit ((rb0.sp - 0xd10#64) + 0xc18#64) 0x88 ∗
          SignalProtocolErrorAnyOwn m.Block errBuf .full ∗
          ptsToUninit (errBuf + 48#64) (48 * errCap - 48) ∗
          m.Block errBuf (48 * errCap) ∗ m.Heap pa10 sa10 ∗ Frame) post) :
    Reaches onExit (pl.atomAddr bug16MdpClosureAtom.id + 0x1e80#64)
      (ctx ∗ regsOwn rE80 ∗ StackBelow (rb0.sp - 0xd10#64) rem ∗
        SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] (some bobSd1) ∗
        P3a2Sp m.Block a (rb0.sp - 0xd10#64) bobSd1 ∗ m.Heap pa9 sa9 ∗ Frame) post := by
  set spF := rb0.sp - 0xd10#64
  rcases hcore with ⟨hsp, hx19, hx20, hx29, hsimdE80⟩
  have hsp_lt : spF.toNat + 0xca0 ≤ 2 ^ 64 := by dsimp only [spF]; clear * - hf_le; bv_omega
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; clear * - hsp0 hf_le; bv_omega
  have hrem_432 : 432 ≤ rem := by dsimp only [bug16Phase3Stack] at hrem; omega
  have hrem_cs : pops.callStack ≤ rem := by dsimp only [bug16Phase3Stack] at hrem; omega
  have hrem_ds : 128 + m.freeStackNeed ≤ rem := by dsimp only [bug16Phase3Stack] at hrem; omega
  dsimp only [P3a2Sp, P3a2Prefix]
  b16_split_uninit (spF + 0x410#64), 0x6b0, [8, 4, 36, 0x680]
  refine b16_mat_uninit (spF + 0x41c#64) 36 (hk := fun spePad36 hspe36 => ?_)
  refine b16_apply (b16_sr_peek_prev0_cap m.Block (a.futPtr + 0xe0#64) bobSd1) (hk := ?_)
  sym_open_inv as ⟨c0, hc0_63⟩
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  -- Windows 8–11: +0x1e80 → +0x2da8 → +0x3128 → +0x3364 → +0x3450
  b16_enter d b16Win1e80Atom b16Win1e80Atom_ok 0x1e80 [0x28, 0x40, 0x70]
  rw [regs_eq_of_fields rE80
    { rE80 with
      sp := spF, x9 := msgVer.zeroExtend 64, x19 := a.futPtr, x20 := a.pollSretPtr,
      x29 := rb0.sp - 0x60#64 }
    (hsp := hsp) (h9 := hx9) (h19 := hx19) (h20 := hx20) (h29 := hx29)]
  sym_steps to 0x28
  b16_call_simd (liftB16AtomOk b16Win1e80Atom 0x1e80 d.try_dec_closure_ok),
    rb0, hsimdE80, rTc, hcsTc, hsimdTc
  sym_steps to 0x40
  b16_call_simd (liftB16SymOk b16Win1e80Atom 0x1e80
    (d.hp.grow_one_spe_ok (spF + 0x3f8#64) 8#64 0 [] pa9 sa9 (by omega))),
    rb0, hsimdTc, rGr, hcsGr, hsimdGr
  sym_open_inv as ⟨errCap, errBuf, pa10, sa10, herrCap_pos, herrCap63, herr48_63,
    herrBuf_ne, herrBuf_al, herrBuf_bnd, hpa10, hsa10⟩
  simp only [Nat.sub_zero, AtomSep.ptsTo_nil, emp_sepConj]
  let spe40 : List (BitVec 8) := leBytes32 (msgVer.zeroExtend 32) ++ spePad36
  have hspe40_len : spe40.length = 40 := by dsimp only [spe40]; simp [hspe36]
  have h40 : (ptsToU32 (spF + 0x418#64) .full (msgVer.zeroExtend 32) ∗ ptsTo (spF + 0x41c#64) .full spePad36) =
      ptsTo (spF + 0x418#64) .full spe40 := by
    dsimp only [spe40, ptsToU32]; symm
    simpa only [AtomSep.length_leBytes32, BitVec.add_assoc, BitVec.reduceAdd] using
      ptsTo_append (addr := spF + 0x418#64) (dq := .full)
        (bs1 := leBytes32 (msgVer.zeroExtend 32)) (bs2 := spePad36) (by simp [hspe36])
  have hspe_eq := b16_pack_u64_tail40_eq_u128x3 (spF + 0x410#64) 0x8000000000000006#64 hspe40_len
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hspe_eq
  have herr_sp : ptsToUninit errBuf (48 * errCap) =
      (ptsToUninit errBuf 32 ∗ ptsToUninit (errBuf + 32#64) 16 ∗
        ptsToUninit (errBuf + 48#64) (48 * errCap - 48)) := by
    conv_lhs => rw [show 48 * errCap = 48 + (48 * errCap - 48) by omega]
    rw [AtomSep.ptsToUninit_add (by omega), AtomSep.ptsToUninit_add (m := 32) (n := 16) (by decide),
      sepConj_assoc]
  sep_rw [Entails.of_eq h40, Entails.of_eq hspe_eq, Entails.of_eq herr_sp]
  sym_steps to 0x70
  b16_call_simd (liftB16AtomOk b16Win1e80Atom 0x1e80 (d.drop_ss_ok (spF + 0xac0#64) bobSd1 pa10 sa10)),
    rb0, hsimdGr, rDs, hcsDs, hsimdDs
  have herr0_spe : (ptsTo errBuf .full
      (leBytes128 (word128OfBytesLE (leBytes64 0x8000000000000006#64 ++ spe40) 0) ++
        leBytes128 (word128OfBytesLE ((leBytes64 0x8000000000000006#64 ++ spe40).drop 16) 0)) ∗
      ptsTo (errBuf + 32#64) .full
        (leBytes128 (word128OfBytesLE ((leBytes64 0x8000000000000006#64 ++ spe40).drop 32) 0))) ⊢
      SignalProtocolErrorAnyOwn m.Block errBuf .full := by
    rw [← ptsToU128_pair_eq]
    have hq3 := (b16_pack_u64_tail40_eq_u128x3 errBuf 0x8000000000000006#64 hspe40_len).symm
    dsimp only [ptsToU128] at hq3 ⊢; rw [sepConj_assoc, hq3]
    have htag : speTagBaseWord + BitVec.ofNat 64 6 = 0x8000000000000006#64 := rfl
    rw [← htag]; exact spe_copy_tag_own m.Block errBuf 6 (by omega) (by decide) hspe40_len
  refine b16_apply herr0_spe (hk := ?_)
  sep_rw [bupd_u128 (spF + 0x410#64), bupd_u128 (spF + 0x420#64), bupd_u128 (spF + 0x430#64)]
  b16_split_uninit (spF + 0x410#64), 16, [8, 8]
  sym_steps; sym_bind_regs rDa8; exit_b16_to ctx 0x2da8#64
  b16_enter d b16Win2da8Atom b16Win2da8Atom_ok 0x2da8
  sym_steps; sym_bind_regs r128; exit_b16_to ctx 0x3128#64
  b16_enter d b16Win3128Atom b16Win3128Atom_ok 0x3128
  refine b16_reaches_with_maxLogSub b16Win3128Atom 0x3128
    (Entails.trans (sepConj_elim_right _ _) d.max_log_off) (hk := ?_)
  sym_steps to 0x14; sym_branch hbr_snone
  · exact False.elim (b16_cap_ne_niche hc0_63 (by simpa using hbr_snone))
  have hsym_log_eq : (shiftAtomPl pl bug16MdpClosureAtom.id b16Win3128Atom.id 0x3128).symAddr maxLogLevelFilterSym =
      (shiftAtomPl pl bug16MdpClosureAtom.id b16Win3364Atom.id 0x3364).symAddr maxLogLevelFilterSym := by
    rw [shiftAtomPl_symAddr_apply, shiftAtomPl_symAddr_apply]
  dsimp only [maxLogLevelFilterSym] at hsym_log_eq
  sym_steps; rw [hsym_log_eq]; sym_bind_regs r364; exit_b16_to ctx 0x3364#64
  b16_enter d b16Win3364Atom b16Win3364Atom_ok 0x3364
  refine b16_reaches_with_maxLogSub b16Win3364Atom 0x3364
    (Entails.trans (sepConj_elim_right _ _) d.max_log_off) (hk := ?_)
  sym_steps; sym_bind_regs r450; exit_b16_to ctx 0x3450#64
  sep_rw [sepImp_mp_swap
    (ptsToU64 (a.futPtr + 0xf0#64) .full 0#64 ∗ ptsToU64 (a.futPtr + 0xf8#64) .full (BitVec.ofNat 64 c0))
    (SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] (some bobSd1))]
  b16_merge_uninit (spF + 0x418#64), 0x800, [8, 16, 16, 0x680, 344]
  have hsimd450 : SimdV10To15Eq rb0 r450 := by
    dsimp only [SimdV10To15Eq, r450, r364, r128, rDa8]; exact hsimdDs
  exact Reaches.mono_pre (by dsimp only [P3a2Prefix, ptsToU64, vecNoneNicheWord, spF]; sep_perm)
    (hk errCap errBuf pa10 sa10 r450 herrCap_pos herrCap63 herr48_63 herrBuf_ne herrBuf_al herrBuf_bnd
      hpa10 hsa10 ⟨rfl, rfl, rfl, rfl, hsimd450⟩ rfl rfl rfl)

/-- Steps `+0x1e80 → ret`: allocates `"decryption failed"`, drops `errs` and the live
`SessionRecord`, writes `Poll::Ready(Err)` to `a.pollSretPtr`, sets state `1#8` at
`a.futPtr + 0x2d0`, restores `MdpSavedRegs`, frees the `3344`-byte frame, and returns. -/
private theorem b16_phase3b_err_and_ret_ok {Out : SepProp}
    (d : Bug16MdpDeps pl ctx m F K pops sops abortPre) (a : MdpFrontArgs)
    {rb0 rE80 : MachineRegs} {rem pa9 sa9 : Nat} {bobSd1 : ProtoSessionData} {msgVer : BitVec 8}
    (ha : Bug16MdpArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3344 ≤ rb0.sp.toNat)
    (hrem : bug16Phase3Stack m pops ≤ rem)
    (hpa9 : pops.callPhys + mallocPhysCost 17 ≤ pa9)
    (hsa9 : pops.callSlots + mallocSlotsCost 17 ≤ sa9)
    (hcore : B16CoreRegs rb0 rE80 a) (hx9 : rE80.x9 = msgVer.zeroExtend 64)
    (hwand : ∀ paF saF,
      pa9 - pops.callPhys - mallocPhysCost 17 ≤ paF →
      sa9 - pops.callSlots - mallocSlotsCost 17 ≤ saF →
      (PollReadyVecResultOwn m.Block a.pollSretPtr none ∗
        ptsToUninit a.futPtr 0x2d0 ∗ ptsToU8 (a.futPtr + 0x2d0#64) .full 1#8 ∗
        ptsToUninit (a.futPtr + 0x2d1#64) 0x517 ∗ m.Heap paF saF) ∗ Frame ⊢ Out) :
    Reaches onExit (pl.atomAddr bug16MdpClosureAtom.id + 0x1e80#64)
      (ctx ∗ regsOwn rE80 ∗ StackBelow (rb0.sp - 0xd10#64) rem ∗
        ptsToUninit a.pollSretPtr 48 ∗ ptsToUninit a.futPtr 0x70 ∗
        MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
        SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] (some bobSd1) ∗
        ptsToUninit (a.futPtr + 0x250#64) 0x598 ∗
        P3a2Sp m.Block a (rb0.sp - 0xd10#64) bobSd1 ∗
        MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗ m.Heap pa9 sa9 ∗ Frame)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 3344) ∗ Out) := by
  set spF := rb0.sp - 0xd10#64
  have hsret_48 : a.pollSretPtr.toNat + 48 ≤ 2 ^ 64 := ha.2.2.1
  have hsp_lt : spF.toNat + 0xca0 ≤ 2 ^ 64 := by dsimp only [spF]; clear * - hf_le; bv_omega
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; clear * - hsp0 hf_le; bv_omega
  have hrem_ma : m.mallocStackNeed ≤ rem := by dsimp only [bug16Phase3Stack] at hrem; omega
  have hrem_fr : m.freeStackNeed ≤ rem := by dsimp only [bug16Phase3Stack] at hrem; omega
  have hrem_ds : 128 + m.freeStackNeed ≤ rem := by dsimp only [bug16Phase3Stack] at hrem; omega
  have hrem_de : 32 + m.freeStackNeed ≤ rem := by dsimp only [bug16Phase3Stack] at hrem; omega
  refine Reaches.mono_pre (by dsimp only [spF]; sep_perm)
    (b16_phase3b1_try_dec_ok (pa9 := pa9) (sa9 := sa9) (bobSd1 := bobSd1)
      (Frame := ptsToUninit a.pollSretPtr 48 ∗ ptsToUninit a.futPtr 0x70 ∗
        MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗ ptsToUninit (a.futPtr + 0x250#64) 0x598 ∗
        MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗ Frame)
      m d a ha hsp0 hf_le hrem (by omega) (by omega) hcore hx9
      fun errCap errBuf pa10 sa10 r450 herrCap_pos herrCap63 herr48_63 herrBuf_ne herrBuf_al
        herrBuf_bnd hpa10 hsa10 hcore450 h25_450 h27_450 h28_450 => ?_)
  rcases hcore450 with ⟨hsp450, h19_450, h20_450, h29_450, hsimd450⟩
  have hspF : rb0.sp - 0xd10#64 = spF := rfl
  simp only [hspF]
  dsimp only [P3a2Prefix]
  b16_split_uninit (spF + 0xb8#64), 0x324, [0x1c8, 16, 4, 12, 16, 8, 8, 1, 15, 0xd0, 16, 4, 16, 0x18]
  -- Window 12: +0x3450..+0x34d0
  b16_enter d b16Win3450Atom b16Win3450Atom_ok 0x3450 [0x0, 0xc, 0x6c]
  rw [regs_eq_of_fields r450
    { r450 with
      sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr,
      x25 := spF + 0x3a0#64, x27 := a.cxPtr, x28 := spF + 0x210#64, x29 := rb0.sp - 0x60#64 }
    (hsp := hsp450) (h19 := h19_450) (h20 := h20_450) (h25 := h25_450) (h27 := h27_450) (h28 := h28_450) (h29 := h29_450)]
  refine b16_reaches_with_roSub b16Win3450Atom b16Lanon20Atom 0x3450
    (Entails.trans (sepConj_elim_right _ _) d.lanon_20_ro) (hk := ?_)
  refine b16_reaches_with_roSub b16Win3450Atom b16Cst16Off40Atom 0x3450
    (Entails.trans (sepConj_elim_right _ _) d.cst16_40_ro) (hk := ?_)
  b16_call_simd (liftB16SymOk b16Win3450Atom 0x3450 d.no_alloc_shim_ok),
    rb0, hsimd450, rS17, hcsS17, hsimdS17
  sym_steps to 0xc
  b16_call_simd (liftB16SymOk b16Win3450Atom 0x3450 (d.alloc_ok pa10 sa10)),
    rb0, hsimdS17, rA17, hcsA17, hsimdA17
  sym_open_inv as ⟨hb17_ne, hb17_al, _, hb17_bnd⟩
  rw [show (BitVec.zeroExtend 64 (BitVec.truncate 32 17#64)).toNat = 17 by decide] at hb17_bnd
  sym_steps to 0x10; sym_branch hbr_17z
  · exact False.elim (hb17_ne (by simpa using hbr_17z))
  b16_split_uninit rA17.x0, 17, [16, 1]
  sym_steps to 0x6c
  set paF := pa10 - mallocPhysCost 17; set saF := sa10 - mallocSlotsCost 17
  b16_call_simd (liftB16AtomOk b16Win3450Atom 0x3450 (d.drop_spe_ok errBuf paF saF)),
    rb0, hsimdA17, rDsp, hcsDsp, hsimdDsp
  sym_steps; sym_bind_regs r584; exit_b16_to ctx 0x3584#64
  have herr_merge : (ptsToUninit errBuf 48 ∗ ptsToUninit (errBuf + 48#64) (48 * errCap - 48)) =
      ptsToUninit errBuf (48 * errCap) := by
    rw [← AtomSep.ptsToUninit_add (addr := errBuf) (m := 48) (n := 48 * errCap - 48) (by omega),
      show 48 + (48 * errCap - 48) = 48 * errCap by omega]
  sep_rw [Entails.of_eq herr_merge]
  refine b16_mat_uninit (spF + 0x2c1#64) 15 (hk := fun tail15 ht15 => ?_)
  have hc40_sp : ptsToU128 (spF + 0x2a0#64) .full (word128OfBytesLE b16Cst16Off40Atom.bytes 0) =
      (ptsToU64 (spF + 0x2a0#64) .full 0x8000000000000018#64 ∗ ptsToU64 (spF + 0x2a8#64) .full 17#64) := by
    dsimp only [ptsToU128, ptsToU64]
    rw [b16_leBytes128_word128_exact (by decide), b16_cst16_40_bytes_eq,
      ptsTo_append (addr := spF + 0x2a0#64) (by simp),
      show (leBytes64 0x8000000000000018#64).length = 8 from rfl,
      show (spF + 0x2a0#64) + 8#64 = spF + 0x2a8#64 by clear * -; bv_omega]
  let tail40 := leBytes64 17#64 ++ leBytes64 rA17.x0 ++ leBytes64 17#64 ++ ([3#8] ++ tail15)
  have htail40_len : tail40.length = 40 := by dsimp only [tail40]; simp [ht15]
  have hpack40 : (ptsToU64 (spF + 0x2a8#64) .full 17#64 ∗
      ptsToU64 (spF + 0x2b0#64) .full rA17.x0 ∗ ptsToU64 (spF + 0x2b8#64) .full 17#64 ∗
      ptsToU8 (spF + 0x2c0#64) .full 3#8 ∗ ptsTo (spF + 0x2c1#64) .full tail15) =
      ptsTo (spF + 0x2a8#64) .full tail40 := by
    dsimp only [tail40, ptsToU64, ptsToU8]; symm
    rw [ptsTo_append (by simp [ht15]), ptsTo_append (by simp), ptsTo_append (by simp), ptsTo_append (by simp [ht15])]
    simp only [List.length_append, List.length_singleton, AtomSep.length_leBytes64, Nat.reduceAdd,
      BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
  rw [b16_lanon20_bytes_eq]
  sep_rw [Entails.of_eq hc40_sp, Entails.of_eq hpack40,
    Entails.of_eq (split_tail40_34ec (spF + 0x2a8#64) htail40_len),
    Entails.of_eq (lanon20_bytes_q0_b16 rA17.x0 hb17_bnd)]
  refine b16_apply (pack_dec_failed_spe_wand m.Block a.pollSretPtr rA17.x0 tail15
      hsret_48 hb17_ne hb17_bnd ht15) (hk := ?_)
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  -- Window 13: +0x3584..+0x35bc
  b16_enter d b16Win3584Atom b16Win3584Atom_ok 0x3584 [0x18]
  sym_steps to 0x04; sym_branch hbr_ec0
  · exact False.elim (b16_ofNat64_ne_zero (Nat.ne_of_gt herrCap_pos) (by omega) (by simpa using hbr_ec0))
  sym_steps to 0x18; rw [b16_mul3pow2_shift (k := 4) (by omega)]
  b16_call_simd (liftB16SymOk b16Win3584Atom 0x3584 (d.dealloc_ok errBuf (48 * errCap) paF saF)),
    rb0, hsimdDsp, rDe, hcsDe, hsimdDe
  sym_steps; sym_bind_regs r5f4; exit_b16_to ctx 0x35f4#64
  -- Window 14: +0x35f4..+0x36b8 (ret!)
  dsimp only [SessionRecordRawOwn, OptSessionStructureOwn]
  sym_open_inv as ⟨_hsr_368⟩; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  dsimp only [RustVecVecU8Own]
  sym_open_inv as ⟨prevCap, prevBuf, _hprev_24, _, hprevCap63, _hprev_ne, _hprev_bnd⟩
  simp only [List.length_nil, BitVec.add_assoc, BitVec.reduceAdd]
  b16_enter d b16Win35f4Atom b16Win35f4Atom_ok 0x35f4 [0x28, 0x78]
  refine b16_apply (b16_ss_peek_cap m.Block (a.futPtr + 0xf8#64) bobSd1) (hk := ?_)
  sym_open_inv as ⟨c1, hc1_63⟩
  sym_steps to 0x24; sym_branch hbr_ss_none
  · exact False.elim (b16_cap_ne_niche hc1_63 (by simpa using hbr_ss_none))
  sep_rw [sepImp_mp_swap (ptsToU64 (a.futPtr + 0xf8#64) .full (BitVec.ofNat 64 c1))
    (SessionStructureOwn m.Block (a.futPtr + 0xf8#64) .full bobSd1)]
  b16_call_simd (liftB16AtomOk b16Win35f4Atom 0x35f4 (d.drop_ss_ok (a.futPtr + 0xf8#64) bobSd1 paF saF)),
    rb0, hsimdDe, rDss, hcsDss, hsimdDss
  sep_rw [Entails.of_eq (repack_tail36_3558 (spF + 0x3a0#64) htail40_len),
    Entails.of_eq (b16_join_pair (a.futPtr + 0xe8#64) prevBuf 0#64 (a.futPtr + 0xf0#64))]
  b16_split_uninit a.pollSretPtr, 48, [8, 4, 16, 16, 4]
  b16_split_uninit (a.futPtr + 0x250#64), 0x598, [0x80, 1, 0x517]
  sym_steps to 0x60; sym_bind_regs rPrev
  refine b16_reaches_frame_sub d b16Win35f4Atom 0x35f4 0x7c#64 rPrev
    (LocalIn := StackBelow spF rem ∗ ptsToU64 (a.futPtr + 0xe0#64) .full (BitVec.ofNat 64 prevCap) ∗
      (if prevCap = 0 then emp else ptsToUninit prevBuf (24 * prevCap) ∗ m.Block prevBuf (24 * prevCap)) ∗
      m.Heap paF saF)
    (LocalOut := StackBelow spF rem ∗ ptsToU64 (a.futPtr + 0xe0#64) .full (BitVec.ofNat 64 prevCap) ∗
      m.Heap paF saF)
    (by simp only [LibsignalBinary.Proofs.Protocol.DefsLayout.RustVecU8SliceOwn,
          emp_sepConj, ↓reduceIte, Nat.sub_zero, Nat.mul_zero, BitVec.add_zero]
        sep_frame; exact Entails.rfl)
    (fun [_] => by
      sym_steps to 0x64; sym_branch hbr_pc0
      · have hpc0 : prevCap = 0 := (ofNat64_eq_zero_iff (by omega)).mp (by simpa using hbr_pc0)
        subst hpc0; simp only [↓reduceIte, emp_sepConj]; sym_bind_regs rP0
        refine Reaches.mono_pre ?_ (Reaches.refl _ _ _)
        refine Entails.trans ?_ (sepExists_intro _ rP0)
        exact pure_sepConj_intro_left cs_of_fields
          (Entails.trans (by sep_frame; exact Entails.rfl) (sepConj_elim_left _ _))
      · have hpc_ne : prevCap ≠ 0 := fun h0 => by subst h0; simp at hbr_pc0
        simp only [hpc_ne, ↓reduceIte]; sym_steps to 0x78
        rw [b16_mul3pow2_shift (k := 3) (by omega : 3 * 2 ^ 3 * prevCap < 2 ^ 64)]
        sym_call (liftB16SymOk b16Win35f4Atom 0x35f4 (d.dealloc_ok prevBuf (24 * prevCap) paF saF))
        sym_bind_regs rP1; have hcsP1 := ‹CalleeSavedPreserved _ _›
        refine Reaches.mono_pre ?_ (Reaches.refl _ _ _)
        refine Entails.trans ?_ (sepExists_intro _ rP1)
        exact pure_sepConj_intro_left
          (cs_of_fields (hd8 := hcsP1.d8_eq) (hd9 := hcsP1.d9_eq) (hd10 := hcsP1.d10_eq)
            (hd11 := hcsP1.d11_eq) (hd12 := hcsP1.d12_eq) (hd13 := hcsP1.d13_eq)
            (hd14 := hcsP1.d14_eq) (hd15 := hcsP1.d15_eq))
          (Entails.trans (by sep_frame; exact Entails.rfl) (sepConj_elim_left _ _)))
    fun rP hcsP => ?_
  have hsimdP : SimdV10To15Eq rb0 rP := simdV10To15Eq_step (simdV10To15Eq_upd hsimdDss) hcsP
  b16_rw_cs rPrev hcsP
  dsimp only [MdpSavedRegs]
  have hsp_add : spF + 0xca0#64 = rb0.sp - 0x70#64 := by dsimp only [spF]; clear * -; bv_omega
  sym_steps to 0xa4; rw [hsp_add]
  sym_steps to 0xc0; sym_step; sym_bind_regs rRet
  have hsret_join : (ptsToU32 (a.pollSretPtr + 8#64) .full (word32OfBytesLE tail40 0) ∗
      ptsToU128 (a.pollSretPtr + 12#64) .full (word128OfBytesLE (tail40.drop 4) 0) ∗
      ptsToU128 (a.pollSretPtr + 28#64) .full (word128OfBytesLE (tail40.drop 20) 0) ∗
      ptsToU32 (a.pollSretPtr + 44#64) .full (word32OfBytesLE (tail40.drop 36) 0)) =
      ptsTo (a.pollSretPtr + 8#64) .full tail40 := by
    dsimp only [ptsToU32, ptsToU128]
    rw [AtomSep.Pure.leBytes32_word32OfBytesLE (by omega),
      AtomSep.Pure.leBytes128_word128OfBytesLE (by simp [htail40_len]),
      AtomSep.Pure.leBytes128_word128OfBytesLE (by simp [htail40_len]),
      AtomSep.Pure.leBytes32_word32OfBytesLE (by simp [htail40_len])]
    have hsplit : tail40 = ((tail40.take 4 ++ (tail40.drop 4).take 16) ++ (tail40.drop 20).take 16) ++ (tail40.drop 36).take 4 := by
      have s1 : tail40.take 4 ++ (tail40.drop 4).take 16 = tail40.take 20 := by
        simpa using (List.take_add (l := tail40) (i := 4) (j := 16)).symm
      have s2 : tail40.take 20 ++ (tail40.drop 20).take 16 = tail40.take 36 := by
        simpa using (List.take_add (l := tail40) (i := 20) (j := 16)).symm
      have s3 : tail40.take 36 ++ (tail40.drop 36).take 4 = tail40.take 40 := by
        simpa using (List.take_add (l := tail40) (i := 36) (j := 4)).symm
      rw [s1, s2, s3, List.take_of_length_le (by omega : tail40.length ≤ 40)]
    conv_rhs => rw [hsplit]
    rw [ptsTo_append (by simp [htail40_len]), ptsTo_append (by simp [htail40_len]),
      ptsTo_append (by simp [htail40_len])]
    simp only [List.drop_zero, List.length_append, List.length_take, List.length_drop, htail40_len,
      Nat.reduceSub, Nat.min_eq_left (by decide : 4 ≤ 40), Nat.min_eq_left (by decide : 16 ≤ 36),
      Nat.min_eq_left (by decide : 16 ≤ 20), Nat.reduceAdd,
      BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
  sep_rw [Entails.of_eq hsret_join]
  refine b16_apply (sepImp_mp_swap
      (ptsToU64 a.pollSretPtr .full 0x8000000000000018#64 ∗ ptsTo (a.pollSretPtr + 8#64) .full tail40)
      (PollReadyVecResultOwn m.Block a.pollSretPtr none))
    (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
  b16_forget [b16_forget_mdpArgs pl (a.futPtr + 0x70#64) a,
    bupd_u64 (a.futPtr + 0xe0#64), bupd_raw (a.futPtr + 0xe8#64)]
  b16_merge_uninit a.futPtr, 0x2d0, [0x70, 112, 8, 16, 344, 0x80]
  b16_forget [bupd_u64 (spF + 0x50#64), bupd_u64 (spF + 0xb0#64),
    bupd_pts (spF + 0x280#64) rfl, bupd_u32 (spF + 0x290#64),
    bupd_u64 (spF + 0x2a0#64), bupd_u32 (spF + 0x2a8#64),
    bupd_u128 (spF + 0x2ac#64), bupd_u32 (spF + 0x2bc#64),
    bupd_u128 (spF + 0x2c0#64), bupd_raw (spF + 0x3a0#64),
    bupd_u32 (spF + 0x3c0#64), bupd_u8 (spF + 0x3dc#64), bupd_u64 (spF + 0x3e0#64),
    bupd_u64 (spF + 0x3e8#64), bupd_u64 (spF + 0x3f0#64), bupd_u64 (spF + 0x3f8#64),
    bupd_u64 (spF + 0x400#64), bupd_u64 (spF + 0x408#64), bupd_u64 (spF + 0x410#64),
    bupd_raw (rb0.sp - 0x70#64), bupd_raw ((rb0.sp - 0x70#64) + 16#64),
    bupd_raw ((rb0.sp - 0x70#64) + 32#64), bupd_raw ((rb0.sp - 0x70#64) + 48#64),
    bupd_raw ((rb0.sp - 0x70#64) + 64#64), bupd_raw ((rb0.sp - 0x70#64) + 80#64),
    bupd_raw ((rb0.sp - 0x70#64) + 96#64)]
  rw [← hsp_add]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  b16_merge_uninit spF, 0xd10, [0x50, 8, 0x58, 8, 0x1c8, 16, 4, 12, 8, 4, 16, 4, 16, 0xd0, 32, 4, 0x18, 1, 3, 8, 8, 8, 8, 8, 8, 8, 0x800, 0x88, 16, 16, 16, 16, 16, 16, 16]
  have hst_free : (StackBelow spF rem ∗ ptsToUninit spF (0xd00 + 16)) ⊢ StackBelow rb0.sp (rem + 3344) :=
    Entails.of_eq (stackBelow_free_uninit (sp := rb0.sp) (rem := rem) (frame := 3344) hf_le)
  refine b16_apply hst_free (by dsimp only [spF]; sep_frame; exact Entails.rfl) ?_
  refine b16_apply (hwand paF saF (by omega) (by omega)) (by dsimp only [ptsToU8]; sep_frame; exact Entails.rfl) ?_
  have hcs_ret : CalleeSavedPreserved rb0 rRet :=
    cs_of_fields (hd8 := by simp [rRet]) (hd9 := by simp [rRet])
      (hd10 := hsimdP.1) (hd11 := hsimdP.2.1) (hd12 := hsimdP.2.2.1)
      (hd13 := hsimdP.2.2.2.1) (hd14 := hsimdP.2.2.2.2.1) (hd15 := hsimdP.2.2.2.2.2)
  refine Reaches.mono_pre ?_ (Reaches.refl onExit rb0.x30 _)
  refine Entails.trans ?_ (sepExists_intro _ rRet)
  exact Entails.trans (by sep_perm) (pure_sepConj_intro_left hcs_ret Entails.rfl)

end Phase3

/-! ## 5. Composed Closure Spec (`bug16_message_decrypt_prekey_closure_ok`) -/

/-- Total stack budget for `bug16MdpClosureAtom` on our witness path. -/
@[expose] def bug16MdpClosureStack {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) : Nat :=
  3344 + 1184 + m.mallocStackNeed + m.freeStackNeed + m.reallocStackNeed +
    sops.pollStack + pops.callStack + bug16StoreSessionStackNeed m

/-- Physical heap budget for Phase 1 (`+0x0000 → +0x36e8`). -/
@[expose] def bug16Phase1Phys (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) : Nat :=
  mallocPhysCost 24 + sops.sessPollPhys + mallocPhysCost 32 + sops.pollPhys +
  mallocPhysCost 33 + pops.callPhys + mallocPhysCost 16 + sops.spkPollPhys +
  mallocPhysCost 16 + sops.kpkPollPhys + mallocPhysCost 1568 + mallocPhysCost 3168 + mallocPhysCost 21

/-- Heap slot budget for Phase 1 (`+0x0000 → +0x36e8`). -/
@[expose] def bug16Phase1Slots (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) : Nat :=
  mallocSlotsCost 24 + sops.sessPollSlots + mallocSlotsCost 32 + sops.pollSlots +
  mallocSlotsCost 33 + pops.callSlots + mallocSlotsCost 16 + sops.spkPollSlots +
  mallocSlotsCost 16 + sops.kpkPollSlots + mallocSlotsCost 1568 + mallocSlotsCost 3168 + mallocSlotsCost 21

/-- Physical heap budget for Phase 2 (`+0x36e8 → +0x1784`). -/
@[expose] def bug16Phase2Phys (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) : Nat :=
  mallocPhysCost 16 + sops.keyPollPhys + pops.callPhys + mallocPhysCost 16 + sops.pollPhys +
  pops.callPhys + mallocPhysCost 32 + bug16StoreSessionPhys sops.sessPollPhys

/-- Heap slot budget for Phase 2 (`+0x36e8 → +0x1784`). -/
@[expose] def bug16Phase2Slots (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) : Nat :=
  mallocSlotsCost 16 + sops.keyPollSlots + pops.callSlots + mallocSlotsCost 16 + sops.pollSlots +
  pops.callSlots + mallocSlotsCost 32 + bug16StoreSessionSlots sops.sessPollSlots

/-- Physical heap budget for Phases 1–2 (`+0x0000 → +0x1784`). -/
@[expose] def bug16Phases12Phys (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) : Nat :=
  bug16Phase1Phys pops sops + bug16Phase2Phys pops sops

/-- Heap slot budget for Phases 1–2 (`+0x0000 → +0x1784`). -/
@[expose] def bug16Phases12Slots (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) : Nat :=
  bug16Phase1Slots pops sops + bug16Phase2Slots pops sops

/-- Total physical heap budget for `bug16MdpClosureAtom` on our witness path. -/
@[expose] def bug16MdpClosurePhys (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps)
    (bobSd1 : ProtoSessionData) (sc : ProtoChainData) : Nat :=
  bug16Phases12Phys pops sops + bug16Phase3Phys bobSd1 sc pops

/-- Total heap slot budget for `bug16MdpClosureAtom` on our witness path. -/
@[expose] def bug16MdpClosureSlots (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps)
    (bobSd1 : ProtoSessionData) (sc : ProtoChainData) : Nat :=
  bug16Phases12Slots pops sops + bug16Phase3Slots bobSd1 sc pops

/-- Witness preconditions for `Bug16`'s single concrete path through `message_decrypt_prekey`. -/
structure Bug16MdpWitnessHyps (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps)
    (w : B16Wit) : Prop where
  allow_mlkem : pops.allowMlKem
  rn_len : w.rName.length ≤ 8180
  ln_len : w.lName.length ≤ 8180
  v_sess : DirValidRead w.entries sessionsDirBytes [] (addressTextBytes w.rName w.rDev)
  b_sess : ∀ bs, dirGetOpt w.entries sessionsDirBytes [] (addressTextBytes w.rName w.rDev) = some bs →
    bs ≠ [] → sops.sessDeserBounded bs
  hload : evalLoadSession sops.sessDec w.entries [] w.rName w.rDev = some none
  v_id_peers : DirValidRead w.entries identitiesDirBytes w.chIdPeers w.rName
  peer_opt : ∃ peerOpt, evalPeerIdentity w.entries w.chIdPeers w.rName = some peerOpt ∧
    peerTrustedBool peerOpt w.pm.identityKey = true
  pm_bnd : pops.promoteMatchingBounded [] none
  pm_eval : pops.promoteMatch [] none w.pm.messageVersion.toNat w.pm.baseKey.serialize = some (false, [], none)
  ver_ne3 : w.pm.messageVersion ≠ 3#8
  v_spk : DirValidRead w.entries signedPreKeysDirBytes w.chSpk (decimalBytes w.pm.signedPreKeyId.toNat)
  b_spk : SpkFileBounded w.entries signedPreKeysDirBytes w.chSpk (decimalBytes w.pm.signedPreKeyId.toNat)
  spk_eval : evalGetSignedPreKey w.entries w.chSpk w.pm.signedPreKeyId = some w.spkRec
  spk_kp : curveKeyPairDecode w.spkRec.publicKey w.spkRec.privateKey = .ok w.ourSpkKp
  kp_some : w.pm.kyberPayload = some w.kp
  v_ot : DirValidRead w.entries oneTimeKyberDirBytes w.chOt (decimalBytes w.kp.preKeyId.toNat)
  v_lr : DirValidRead w.entries lastResortKyberDirBytes w.chLr (decimalBytes w.kp.preKeyId.toNat)
  b_ot : SpkFileBounded w.entries oneTimeKyberDirBytes w.chOt (decimalBytes w.kp.preKeyId.toNat)
  b_lr : SpkFileBounded w.entries lastResortKyberDirBytes w.chLr (decimalBytes w.kp.preKeyId.toNat)
  kpk_eval : evalGetKyberPreKey w.entries w.chOt w.chLr w.kp.preKeyId = some w.kpkRec
  kpk_kem : kemKeyPairOpt w.kpkRec.publicKey w.kpkRec.privateKey = some (w.kpkPub, w.kpkSec)
  opk_none : w.pm.preKeyId = none
  v_id_kp : DirValidRead w.entries [] w.chIdOwn idKeyPairFileBytes
  id_kp_eval : evalGetIdentityKeyPair w.entries w.chIdOwn = some (w.ourIk, w.ourIdSk)
  dec_term : Kyber1024DecapsTerminates w.kpkSec
  bob_pre : pops.bobPre w.ourIk w.ourIdSk w.ourSpkKp w.pm.identityKey w.pm.baseKey w.kp.ciphertext none
  bob_eval : pops.bobEval w.ourIk w.ourIdSk w.ourSpkKp w.pm.identityKey w.pm.baseKey w.kpkPub w.kpkSec
    w.kp.ciphertext none (isSameAccountBool w.ourIk w.lName w.pm.identityKey w.rName) w.ourSpkKp = .ok w.bobSd0
  v_reg : DirValidRead w.entries [] w.chIdOwn regIdFileBytes
  reg_eval : evalGetLocalRegId w.entries w.chIdOwn = some w.localRegId
  bob_sd1_eq : w.bobSd1 = { w.bobSd0 with remoteRegistrationId := w.pm.registrationId, localRegistrationId := w.localRegId }
  archive_bnd : pops.archiveCurrBounded none
  prom_prev : pops.promotePrev [] none = []
  sess_ser_bnd : sops.sessSerBounded [] (some w.bobSd1)
  sess_enc : sops.sessEnc [] (some w.bobSd1) = some w.serBytes
  write_pre : Bug16WritePre w.entries sessionsDirBytes (addressTextBytes w.rName w.rDev) w.serBytes
  sc_some : w.bobSd1.senderChain = some w.sc
  rc_nil : w.bobSd1.receiverChains = []
  ppk_none : w.bobSd1.pendingPreKey = none
  pkp_none : w.bobSd1.pendingKyberPreKey = none
  sc_bnd : ProtoChainCloneBounded w.sc
  loc_ne : w.bobSd1.localIdentityPublic.length ≠ 0
  loc_max : w.bobSd1.localIdentityPublic.length ≤ MAX_MALLOC_REQ
  rem_ne : w.bobSd1.remoteIdentityPublic.length ≠ 0
  rem_max : w.bobSd1.remoteIdentityPublic.length ≤ MAX_MALLOC_REQ
  rk_ne : w.bobSd1.rootKey.length ≠ 0
  rk_max : w.bobSd1.rootKey.length ≤ MAX_MALLOC_REQ
  abk_ne : w.bobSd1.aliceBaseKey.length ≠ 0
  abk_max : w.bobSd1.aliceBaseKey.length ≤ MAX_MALLOC_REQ
  pq_ne : w.bobSd1.pqRatchetState.length ≠ 0
  pq_max : w.bobSd1.pqRatchetState.length ≤ MAX_MALLOC_REQ
  ver_nz : w.bobSd1.sessionVersion ≠ 0#32
  ver_ne : w.bobSd1.sessionVersion ≠ w.pm.message.messageVersion.zeroExtend 32

/-- `AbiSpec` for `bug16MdpClosureAtom` on the `Bug16` witness path:
mutates `DirOwn ... [] ↦ [(addrTxt, serBytes)]` AND `fsEntries .full entries ↦ fsEntries .full dirtyEntries`,
then returns `Poll::Ready(Err)` with state `1#8` at `a.futPtr + 0x2d0`. -/
@[expose] def bug16MdpClosureSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps)
    (a : MdpFrontArgs) (dqCt dqR dqL dqIdOwn dqIdPeers dqSpk dqOt dqLr : Dfrac)
    (innerAddrs : Option (List (BitVec 8))) (w : B16Wit) (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := bug16MdpClosureStack m pops sops
  pre := fun rb =>
    ⌜rb.x0 = a.pollSretPtr ∧ rb.x1 = a.futPtr ∧ rb.x2 = a.cxPtr ∧ Bug16MdpArgsValid a ∧
      bug16MdpClosurePhys pops sops w.bobSd1 w.sc ≤ physAvail ∧
      bug16MdpClosureSlots pops sops w.bobSd1 w.sc ≤ slotsAvail⌝ ∗
    ptsToUninit a.pollSretPtr 48 ∗
    Bug16MdpFutureInitOwn pl a.futPtr a.ctPtr a.remoteAddrPtr a.localAddrPtr a.sessionStorePtr
      a.identityStorePtr a.preKeyStorePtr a.signedPreKeyStorePtr a.kyberPreKeyStorePtr a.csprngPtr ∗
    B16StoresOwn pl m.Block a dqCt dqR dqL dqIdOwn dqIdPeers dqSpk dqOt dqLr innerAddrs w [] ∗
    openatCap ∗ fsEntries .full w.entries ∗ m.Heap physAvail slotsAvail
  post := fun _ _ =>
    let addrTxt := addressTextBytes w.rName w.rDev
    let dirtyEntries := bug16WriteEntries w.entries sessionsDirBytes addrTxt w.serBytes
    ∃ₛ paF saF : Nat,
      ⌜physAvail - bug16MdpClosurePhys pops sops w.bobSd1 w.sc ≤ paF ∧
        slotsAvail - bug16MdpClosureSlots pops sops w.bobSd1 w.sc ≤ saF⌝ ∗
      PollReadyVecResultOwn m.Block a.pollSretPtr none ∗
      ptsToUninit a.futPtr 0x2d0 ∗ ptsToU8 (a.futPtr + 0x2d0#64) .full 1#8 ∗
      ptsToUninit (a.futPtr + 0x2d1#64) 0x517 ∗
      B16StoresOwn pl m.Block a dqCt dqR dqL dqIdOwn dqIdPeers dqSpk dqOt dqLr innerAddrs w [(addrTxt, w.serBytes)] ∗
      openatCap ∗ fsEntries .full dirtyEntries ∗ m.Heap paF saF

#derive_abi_frames bug16MdpClosureSpec

attribute [local irreducible] mallocPhysCost mallocSlotsCost

private theorem b16_reaches_forget_kp_60 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp} (ptr : BitVec 64) (kp : KeyPair)
    (hperm : P ⊢ (LibsignalBinary.Proofs.Protocol.DefsLayout.KeyPairAt ptr .full kp ∗
      ptsToUninit (ptr + 0x40#64) 0x20) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit ptr 0x60 ∗ R) post) : Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_
  dsimp only [LibsignalBinary.Proofs.Protocol.DefsLayout.KeyPairAt,
    LibsignalBinary.Proofs.Protocol.DefsLayout.PublicKeyAt,
    LibsignalBinary.Proofs.Protocol.DefsLayout.PrivateKeyAt]
  sym_open_inv as ⟨_, _, _⟩
  sep_rw [bupd_pts ptr (List.Vector.toList_length kp.publicKey.bytes),
    bupd_pts (ptr + 32#64) (List.Vector.toList_length kp.privateKey.bytes)]
  b16_merge_uninit ptr, 0x60, [32, 32, 0x20]
  exact Reaches.mono_pre (by sep_perm) hk

section Compose

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
variable {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
variable {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
variable {abortPre Frame : SepProp} {post : BitVec 64 → SepProp}

/-- Elaborates continuation `hr` before matching precondition `P ⊢ Q`. -/
private theorem reaches_pre {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P Q : SepProp}
    {post : BitVec 64 → SepProp} (hr : Reaches onExit pc Q post) (h : P ⊢ Q) :
    Reaches onExit pc P post := Reaches.mono_pre h hr

private abbrev B16IdP (pl : LinkPlacement) (b : BitVec 64 → Nat → SepProp) (p : BitVec 64) (dq : Dfrac) (ch : List (List (BitVec 8) × List (BitVec 8))) :=
  DirOwn b (p + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 dq ch
private abbrev B16Spk (pl : LinkPlacement) (b : BitVec 64 → Nat → SepProp) (p : BitVec 64) (dq : Dfrac) (ch : List (List (BitVec 8) × List (BitVec 8))) :=
  DirOwn b p (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id) 15 dq ch
private abbrev B16Ot (pl : LinkPlacement) (b : BitVec 64 → Nat → SepProp) (p : BitVec 64) (dq : Dfrac) (ch : List (List (BitVec 8) × List (BitVec 8))) :=
  DirOwn b p (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 dq ch
private abbrev B16Lr (pl : LinkPlacement) (b : BitVec 64 → Nat → SepProp) (p : BitVec 64) (dq : Dfrac) (ch : List (List (BitVec 8) × List (BitVec 8))) :=
  DirOwn b (p + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 dq ch
private abbrev B16Sess (pl : LinkPlacement) (b : BitVec 64 → Nat → SepProp) (p : BitVec 64) (ch : List (List (BitVec 8) × List (BitVec 8))) :=
  DirOwn b p (pl.atomAddr cst8Atom.id) 8 .full ch

/-- Composes Phases 1a–1d (`+0x0000 → +0x36e8`). -/
private theorem b16_phase1_ok
    (d : Bug16MdpDeps pl ctx m F K pops sops abortPre) (a : MdpFrontArgs)
    {rb0 : MachineRegs} {rem pa0 sa0 : Nat} {dqCt dqR dqIdPeers dqSpk dqOt dqLr : Dfrac}
    {innerAddrs : Option (List (BitVec 8))} {w : B16Wit}
    (hw : Bug16MdpWitnessHyps pops sops w) (ha : Bug16MdpArgsValid a)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3344 ≤ rb0.sp.toNat)
    (hrem : 1184 + m.mallocStackNeed + m.freeStackNeed + m.reallocStackNeed +
      sops.pollStack + pops.callStack + bug16StoreSessionStackNeed m ≤ rem)
    (hpa0 : bug16Phase1Phys pops sops ≤ pa0) (hsa0 : bug16Phase1Slots pops sops ≤ sa0)
    (hx0 : rb0.x0 = a.pollSretPtr) (hx1 : rb0.x1 = a.futPtr) (hx2 : rb0.x2 = a.cxPtr)
    (hk : ∀ pa4 sa4 (r4 : MachineRegs),
      pa0 - bug16Phase1Phys pops sops ≤ pa4 → sa0 - bug16Phase1Slots pops sops ≤ sa4 →
      B16CoreRegs rb0 r4 a → r4.x8 = 0#64 → r4.x23 = a.futPtr + 0x502#64 →
      r4.x25 = (rb0.sp - 0xd10#64) + 0x3a0#64 → r4.x26 = a.futPtr + 0x3a0#64 → r4.x27 = a.cxPtr →
      Reaches onExit (pl.atomAddr bug16MdpClosureAtom.id + 0x36e8#64)
        (ctx ∗ regsOwn r4 ∗ StackBelow (rb0.sp - 0xd10#64) rem ∗
          P1Header pl m.Block a rb0 ∗ P1dBody pl m.Block a (rb0.sp - 0xd10#64) w.kpkPub w.kpkSec ∗
          LibsignalBinary.Proofs.Protocol.DefsLayout.KeyPairAt (a.futPtr + 0x3a8#64) .full w.ourSpkKp ∗
          PreKeySignalMessageOwn m.Block a.ctPtr dqCt w.pm innerAddrs ∗
          CliAddressOwn m.Block a.remoteAddrPtr dqR w.rName w.rDev ∗
          B16IdP pl m.Block a.identityStorePtr dqIdPeers w.chIdPeers ∗
          B16Spk pl m.Block a.signedPreKeyStorePtr dqSpk w.chSpk ∗
          B16Ot pl m.Block a.kyberPreKeyStorePtr dqOt w.chOt ∗
          B16Lr pl m.Block a.kyberPreKeyStorePtr dqLr w.chLr ∗
          B16Sess pl m.Block a.sessionStorePtr [] ∗
          openatCap ∗ fsEntries .full w.entries ∗ m.Heap pa4 sa4 ∗ Frame) post) :
    Reaches onExit (pl.atomAddr bug16MdpClosureAtom.id)
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (rem + 3344) ∗ ptsToUninit a.pollSretPtr 48 ∗
        Bug16MdpFutureInitOwn pl a.futPtr a.ctPtr a.remoteAddrPtr a.localAddrPtr a.sessionStorePtr
          a.identityStorePtr a.preKeyStorePtr a.signedPreKeyStorePtr a.kyberPreKeyStorePtr a.csprngPtr ∗
        PreKeySignalMessageOwn m.Block a.ctPtr dqCt w.pm innerAddrs ∗
        CliAddressOwn m.Block a.remoteAddrPtr dqR w.rName w.rDev ∗
        B16IdP pl m.Block a.identityStorePtr dqIdPeers w.chIdPeers ∗
        B16Spk pl m.Block a.signedPreKeyStorePtr dqSpk w.chSpk ∗
        B16Ot pl m.Block a.kyberPreKeyStorePtr dqOt w.chOt ∗
        B16Lr pl m.Block a.kyberPreKeyStorePtr dqLr w.chLr ∗
        B16Sess pl m.Block a.sessionStorePtr [] ∗
        openatCap ∗ fsEntries .full w.entries ∗ m.Heap pa0 sa0 ∗ Frame) post := by
  dsimp only [bug16Phase1Phys] at hpa0; dsimp only [bug16Phase1Slots] at hsa0
  rcases hw.peer_opt with ⟨peerOpt, hpeer, htrusted⟩
  let K3 := B16Spk pl m.Block a.signedPreKeyStorePtr dqSpk w.chSpk ∗
    B16Ot pl m.Block a.kyberPreKeyStorePtr dqOt w.chOt ∗
    B16Lr pl m.Block a.kyberPreKeyStorePtr dqLr w.chLr
  refine reaches_pre
    (b16_phase1a_load_session_ok (rem := rem + 3344) (pa := pa0) (sa := sa0)
      (dqR := dqR) (dqSess := .full) (dqFs := .full)
      (Frame := PreKeySignalMessageOwn m.Block a.ctPtr dqCt w.pm innerAddrs ∗
        B16IdP pl m.Block a.identityStorePtr dqIdPeers w.chIdPeers ∗ K3 ∗ Frame) m d a ha hsp0 hf_le
      (by clear * - hrem; omega) (by clear * - hpa0; omega) (by clear * - hsa0; omega)
      hw.rn_len hw.v_sess hw.b_sess hw.hload hx0 hx1 hx2
      fun pa1 sa1 r1 hpa1 hsa1 hcore1 h21_1 h26_1 h27_1 => ?_) (by dsimp only [K3]; sep_perm)
  rw [Nat.add_sub_cancel]
  refine reaches_pre
    (b16_phase1b_trust_and_promote_ok (rem := rem) (pa1 := pa1) (sa1 := sa1)
      (dqCt := dqCt) (dqR := dqR) (dqIdPeers := dqIdPeers) (dqFs := .full)
      (innerAddrs := innerAddrs) (rDev := w.rDev)
      (Frame := B16Sess pl m.Block a.sessionStorePtr [] ∗ K3 ∗ Frame) m d a ha hsp0 hf_le
      (by clear * - hrem; omega) (by clear * - hpa0 hpa1; omega) (by clear * - hsa0 hsa1; omega)
      hw.rn_len hw.v_id_peers hpeer htrusted hw.pm_bnd hw.pm_eval hw.ver_ne3 hcore1 h21_1 h26_1 h27_1
      fun pa2 sa2 r2 hpa2 hsa2 hcore2 h8_2 h23_2 h26_2 h27_2 h28_2 => ?_) (by sep_perm)
  let F1c := P1Header pl m.Block a rb0 ∗ CliAddressOwn m.Block a.remoteAddrPtr dqR w.rName w.rDev ∗
    B16IdP pl m.Block a.identityStorePtr dqIdPeers w.chIdPeers ∗
    B16Sess pl m.Block a.sessionStorePtr [] ∗ Frame
  refine reaches_pre
    (b16_phase1c_get_spk_ok (rem := rem) (pa2 := pa2) (sa2 := sa2)
      (dqCt := dqCt) (dqSpk := dqSpk) (dqFs := .full) (innerAddrs := innerAddrs)
      (Frame := B16Ot pl m.Block a.kyberPreKeyStorePtr dqOt w.chOt ∗
        B16Lr pl m.Block a.kyberPreKeyStorePtr dqLr w.chLr ∗ F1c) m d a ha hsp0 hf_le
      (by clear * - hrem; omega) (by clear * - hpa0 hpa1 hpa2; omega) (by clear * - hsa0 hsa1 hsa2; omega)
      hw.v_spk hw.b_spk hw.spk_eval hw.spk_kp hw.kp_some hcore2 h8_2 h23_2 h26_2 h27_2 h28_2
      fun kpkFut pa3 sa3 r3 hpa3 hsa3 hcore3 h0_3 h1_3 h21_3 h23_3 h25_3 h26_3 h27_3 => ?_)
    (by dsimp only [K3, F1c]; sep_perm)
  refine reaches_pre
    (b16_phase1d_get_kpk_ok (rem := rem) (pa3 := pa3) (sa3 := sa3) (kpkFut := kpkFut)
      (dqCt := dqCt) (dqOt := dqOt) (dqLr := dqLr) (dqFs := .full) (innerAddrs := innerAddrs)
      (Frame := LibsignalBinary.Proofs.Protocol.DefsLayout.KeyPairAt (a.futPtr + 0x3a8#64) .full w.ourSpkKp ∗
        B16Spk pl m.Block a.signedPreKeyStorePtr dqSpk w.chSpk ∗ F1c) m d a ha hsp0 hf_le
      (by clear * - hrem; omega) (by clear * - hpa0 hpa1 hpa2 hpa3; omega)
      (by clear * - hsa0 hsa1 hsa2 hsa3; omega)
      hw.v_ot hw.v_lr hw.b_ot hw.b_lr hw.kpk_eval hw.kpk_kem hw.kp_some hw.opk_none
      hcore3 h0_3 h1_3 h21_3 h23_3 h25_3 h26_3 h27_3
      fun pa4 sa4 r4 hpa4 hsa4 hcore4 h8_4 h23_4 h25_4 h26_4 h27_4 => ?_) (by sep_perm)
  exact reaches_pre
    (hk pa4 sa4 r4 (by dsimp only [bug16Phase1Phys]; clear * - hpa0 hpa1 hpa2 hpa3 hpa4; omega)
      (by dsimp only [bug16Phase1Slots]; clear * - hsa0 hsa1 hsa2 hsa3 hsa4; omega)
      hcore4 h8_4 h23_4 h25_4 h26_4 h27_4) (by dsimp only [F1c]; sep_perm)

/-- Composes Phases 2a–2c (`+0x36e8 → +0x1784`). -/
private theorem b16_phase2_all_ok
    (d : Bug16MdpDeps pl ctx m F K pops sops abortPre) (a : MdpFrontArgs)
    {rb0 r4 : MachineRegs} {rem pa4 sa4 : Nat} {dqCt dqR dqL dqIdOwn : Dfrac}
    {innerAddrs : Option (List (BitVec 8))} {w : B16Wit}
    (hcst8_ro : ctx ⊢ ptsTo (pl.atomAddr cst8Atom.id) .discarded sessionsDirBytes)
    (hcst8_bnd : (pl.atomAddr cst8Atom.id).toNat + sessionsDirBytes.length ≤ 2 ^ 64)
    (hw : Bug16MdpWitnessHyps pops sops w) (ha : Bug16MdpArgsValid a)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3344 ≤ rb0.sp.toNat)
    (hrem : 1184 + m.mallocStackNeed + m.freeStackNeed + m.reallocStackNeed +
      sops.pollStack + pops.callStack + bug16StoreSessionStackNeed m ≤ rem)
    (hpa4 : bug16Phase2Phys pops sops ≤ pa4) (hsa4 : bug16Phase2Slots pops sops ≤ sa4)
    (hcore4 : B16CoreRegs rb0 r4 a) (h8_4 : r4.x8 = 0#64) (h23_4 : r4.x23 = a.futPtr + 0x502#64)
    (h25_4 : r4.x25 = (rb0.sp - 0xd10#64) + 0x3a0#64) (h26_4 : r4.x26 = a.futPtr + 0x3a0#64)
    (h27_4 : r4.x27 = a.cxPtr)
    (hk : ∀ pa7 sa7 (r7 : MachineRegs),
      pa4 - bug16Phase2Phys pops sops ≤ pa7 → sa4 - bug16Phase2Slots pops sops ≤ sa7 →
      B16CoreRegs rb0 r7 a → r7.x25 = (rb0.sp - 0xd10#64) + 0x3a0#64 →
      r7.x27 = a.cxPtr → r7.x28 = (rb0.sp - 0xd10#64) + 0x210#64 →
      Reaches onExit (pl.atomAddr bug16MdpClosureAtom.id + 0x1784#64)
        (ctx ∗ regsOwn r7 ∗ StackBelow (rb0.sp - 0xd10#64) rem ∗
          ptsToUninit a.pollSretPtr 48 ∗ ptsToUninit a.futPtr 0x70 ∗ MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗
          P2cState pl m.Block a (rb0.sp - 0xd10#64) w.bobSd1 ∗
          PreKeySignalMessageOwn m.Block a.ctPtr dqCt w.pm innerAddrs ∗
          CliAddressOwn m.Block a.remoteAddrPtr dqR w.rName w.rDev ∗
          CliAddressOwn m.Block a.localAddrPtr dqL w.lName w.lDev ∗
          DirOwn m.Block a.identityStorePtr 1#64 0 dqIdOwn w.chIdOwn ∗
          B16Sess pl m.Block a.sessionStorePtr [(addressTextBytes w.rName w.rDev, w.serBytes)] ∗
          openatCap ∗
          fsEntries .full (bug16WriteEntries w.entries sessionsDirBytes (addressTextBytes w.rName w.rDev) w.serBytes) ∗
          m.Heap pa7 sa7 ∗ Frame) post) :
    Reaches onExit (pl.atomAddr bug16MdpClosureAtom.id + 0x36e8#64)
      (ctx ∗ regsOwn r4 ∗ StackBelow (rb0.sp - 0xd10#64) rem ∗
        P1Header pl m.Block a rb0 ∗ P1dBody pl m.Block a (rb0.sp - 0xd10#64) w.kpkPub w.kpkSec ∗
        LibsignalBinary.Proofs.Protocol.DefsLayout.KeyPairAt (a.futPtr + 0x3a8#64) .full w.ourSpkKp ∗
        PreKeySignalMessageOwn m.Block a.ctPtr dqCt w.pm innerAddrs ∗
        CliAddressOwn m.Block a.remoteAddrPtr dqR w.rName w.rDev ∗
        CliAddressOwn m.Block a.localAddrPtr dqL w.lName w.lDev ∗
        DirOwn m.Block a.identityStorePtr 1#64 0 dqIdOwn w.chIdOwn ∗
        B16Sess pl m.Block a.sessionStorePtr [] ∗
        openatCap ∗ fsEntries .full w.entries ∗ m.Heap pa4 sa4 ∗ Frame) post := by
  dsimp only [bug16Phase2Phys] at hpa4; dsimp only [bug16Phase2Slots] at hsa4
  let REM := CliAddressOwn m.Block a.remoteAddrPtr dqR w.rName w.rDev
  let LOC := CliAddressOwn m.Block a.localAddrPtr dqL w.lName w.lDev
  refine reaches_pre
    (b16_phase2a_id_kp_and_bob_ok (rem := rem) (pa4 := pa4) (sa4 := sa4)
      (dqCt := dqCt) (dqL := dqL) (dqR := dqR) (dqIdOwn := dqIdOwn) (dqFs := .full)
      (lDev := w.lDev) (rDev := w.rDev) (innerAddrs := innerAddrs)
      (Frame := P1Header pl m.Block a rb0 ∗ B16Sess pl m.Block a.sessionStorePtr [] ∗ Frame)
      m d a ha hsp0 hf_le (by omega) (by omega) (by omega)
      hw.v_id_kp hw.id_kp_eval hw.kp_some hw.allow_mlkem hw.dec_term hw.bob_pre hw.bob_eval
      hcore4 h8_4 h23_4 h25_4 h26_4 h27_4
      fun pa5 sa5 r5 hpa5 hsa5 hcore5 h25_5 h26_5 => ?_) (by sep_perm)
  let F2b := ptsToUninit a.pollSretPtr 48 ∗ ptsToUninit a.futPtr 0x70 ∗
    MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗ ptsToUninit (a.futPtr + 0x250#64) 0x88 ∗
    LibsignalBinary.Proofs.Protocol.DefsLayout.KeyPairAt (a.futPtr + 0x3a8#64) .full w.ourSpkKp ∗
    ptsToUninit (a.futPtr + 0x3e8#64) 0x20 ∗ ptsToU8 (a.futPtr + 0x502#64) .full 0#8 ∗
    ptsToUninit (a.futPtr + 0x503#64) 5 ∗ MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗
    B16Sess pl m.Block a.sessionStorePtr [] ∗ REM ∗ LOC ∗ Frame
  refine reaches_pre
    (b16_phase2b_bob_and_promote_ok (rem := rem) (pa5 := pa5) (sa5 := sa5)
      (dqCt := dqCt) (dqIdOwn := dqIdOwn) (dqFs := .full) (innerAddrs := innerAddrs)
      (kpkPub := w.kpkPub) (kpkSec := w.kpkSec) (bobSd0 := w.bobSd0) (Frame := F2b)
      m d a ha hsp0 hf_le (by omega) (by omega) (by omega)
      hw.v_reg hw.reg_eval hw.kp_some hw.opk_none hw.archive_bnd hw.prom_prev
      hcore5 h25_5 h26_5
      fun pa6 sa6 r6 hpa6 hsa6 hcore6 h10_6 h11_6 h21_6 h22_6 h23_6 h24_6 h25_6 h26_6 h28_6 => ?_)
    (by dsimp only [F2b, P1Header, REM, LOC]; sep_perm)
  rw [← hw.bob_sd1_eq]
  refine b16_reaches_forget_kp_60 (a.futPtr + 0x3a8#64) w.ourSpkKp
    (by dsimp only [F2b]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_pre
    (b16_phase2c_drop_ppi_and_store_session_ok (rem := rem) (pa6 := pa6) (sa6 := sa6)
      (dqR := dqR) (kpkId := w.kp.preKeyId) (spkId := w.pm.signedPreKeyId)
      (Frame := ptsToUninit a.pollSretPtr 48 ∗ ptsToUninit a.futPtr 0x70 ∗ MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗
        PreKeySignalMessageOwn m.Block a.ctPtr dqCt w.pm innerAddrs ∗
        LOC ∗ DirOwn m.Block a.identityStorePtr 1#64 0 dqIdOwn w.chIdOwn ∗ Frame)
      m d a ha hsp0 hf_le (by omega) (by omega) (by omega)
      hw.rn_len hw.sess_ser_bnd hw.sess_enc hw.write_pre hcst8_ro hcst8_bnd
      hcore6 h10_6 h11_6 h21_6 h22_6 h23_6 h24_6 h25_6 h26_6 h28_6
      fun pa7 sa7 r7 hpa7 hsa7 hcore7 h25_7 h27_7 h28_7 => ?_)
    (by dsimp only [F2b, REM, LOC]; sep_perm)
  exact reaches_pre
    (hk pa7 sa7 r7 (by dsimp only [bug16Phase2Phys]; omega) (by dsimp only [bug16Phase2Slots]; omega)
      hcore7 h25_7 h27_7 h28_7)
    (by dsimp only [LOC]; sep_perm)

/-- Composes Phases 3a1–3b (`+0x1784 → ret`). -/
private theorem b16_phase3_all_ok {Out : SepProp}
    (d : Bug16MdpDeps pl ctx m F K pops sops abortPre) (a : MdpFrontArgs)
    {rb0 r7 : MachineRegs} {rem pa7 sa7 : Nat} {dqCt : Dfrac}
    {innerAddrs : Option (List (BitVec 8))} {w : B16Wit}
    (hw : Bug16MdpWitnessHyps pops sops w) (ha : Bug16MdpArgsValid a)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3344 ≤ rb0.sp.toNat)
    (hrem : bug16Phase3Stack m pops ≤ rem)
    (hpa7 : bug16Phase3Phys w.bobSd1 w.sc pops ≤ pa7)
    (hsa7 : bug16Phase3Slots w.bobSd1 w.sc pops ≤ sa7)
    (hcore7 : B16CoreRegs rb0 r7 a) (h25_7 : r7.x25 = (rb0.sp - 0xd10#64) + 0x3a0#64)
    (h27_7 : r7.x27 = a.cxPtr) (h28_7 : r7.x28 = (rb0.sp - 0xd10#64) + 0x210#64)
    (hwand : ∀ paF saF,
      pa7 - bug16Phase3Phys w.bobSd1 w.sc pops ≤ paF →
      sa7 - bug16Phase3Slots w.bobSd1 w.sc pops ≤ saF →
      (PollReadyVecResultOwn m.Block a.pollSretPtr none ∗
        ptsToUninit a.futPtr 0x2d0 ∗ ptsToU8 (a.futPtr + 0x2d0#64) .full 1#8 ∗
        ptsToUninit (a.futPtr + 0x2d1#64) 0x517 ∗ m.Heap paF saF) ∗
        (PreKeySignalMessageOwn m.Block a.ctPtr dqCt w.pm innerAddrs ∗ Frame) ⊢ Out) :
    Reaches onExit (pl.atomAddr bug16MdpClosureAtom.id + 0x1784#64)
      (ctx ∗ regsOwn r7 ∗ StackBelow (rb0.sp - 0xd10#64) rem ∗
        ptsToUninit a.pollSretPtr 48 ∗ ptsToUninit a.futPtr 0x70 ∗ MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗
        P2cState pl m.Block a (rb0.sp - 0xd10#64) w.bobSd1 ∗
        PreKeySignalMessageOwn m.Block a.ctPtr dqCt w.pm innerAddrs ∗
        m.Heap pa7 sa7 ∗ Frame)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 3344) ∗ Out) := by
  have hrem_ma : m.mallocStackNeed ≤ rem := by dsimp only [bug16Phase3Stack] at hrem; omega
  let F3a1 := ptsToUninit a.pollSretPtr 48 ∗ ptsToUninit a.futPtr 0x70 ∗ MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗ Frame
  refine reaches_pre
    (b16_phase3a1_clone_front_ok (rem := rem) (pa7 := pa7) (sa7 := sa7)
      (dqCt := dqCt) (pm := w.pm) (innerAddrs := innerAddrs) (Frame := F3a1) m d a ha hsp0 hf_le
      hrem hpa7 hsa7 hw.sc_some hw.rc_nil hw.ppk_none hw.pkp_none hw.sc_bnd
      hw.loc_ne hw.loc_max hw.rem_ne hw.rem_max hw.rk_ne hw.rk_max
      hcore7 h25_7 h27_7 h28_7
      fun o1 o2 o3 scW0 scTail96 rBa4 hsc96 hcoreB h22_B h23_B h24_B h27_B => ?_)
    (by dsimp only [F3a1]; sep_perm)
  dsimp only [bug16Phase3Phys] at hpa7; dsimp only [bug16Phase3Slots] at hsa7
  let F3a2 := MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗ PreKeySignalMessageOwn m.Block a.ctPtr dqCt w.pm innerAddrs ∗
    ptsToUninit (a.futPtr + 0x250#64) 0x598 ∗ F3a1
  refine reaches_pre
    (b16_phase3a2_clone_assemble_ok (rem := rem)
      (pa8 := pa7 - mallocPhysCost w.bobSd1.localIdentityPublic.length -
        mallocPhysCost w.bobSd1.remoteIdentityPublic.length -
        mallocPhysCost w.bobSd1.rootKey.length - bug16ChainClonePhys w.sc)
      (sa8 := sa7 - mallocSlotsCost w.bobSd1.localIdentityPublic.length -
        mallocSlotsCost w.bobSd1.remoteIdentityPublic.length -
        mallocSlotsCost w.bobSd1.rootKey.length - bug16ChainCloneSlots w.sc)
      (o1 := o1) (o2 := o2) (o3 := o3) (scW0 := scW0)
      (Frame := F3a2) m d a ha hsp0 hf_le hrem_ma (by omega) (by omega)
      hw.sc_some hw.rc_nil hw.ppk_none hw.pkp_none
      hw.abk_ne hw.abk_max hw.pq_ne hw.pq_max hw.ver_nz hw.ver_ne
      hsc96 hcoreB h22_B h23_B h24_B h27_B fun rE80 hcoreE h9_E => ?_)
    (by dsimp only [F3a2]; sep_perm)
  exact reaches_pre
    (b16_phase3b_err_and_ret_ok (rem := rem) (bobSd1 := w.bobSd1)
      (pa9 := pa7 - mallocPhysCost w.bobSd1.localIdentityPublic.length -
        mallocPhysCost w.bobSd1.remoteIdentityPublic.length -
        mallocPhysCost w.bobSd1.rootKey.length - bug16ChainClonePhys w.sc -
        mallocPhysCost w.bobSd1.aliceBaseKey.length - mallocPhysCost w.bobSd1.pqRatchetState.length)
      (sa9 := sa7 - mallocSlotsCost w.bobSd1.localIdentityPublic.length -
        mallocSlotsCost w.bobSd1.remoteIdentityPublic.length -
        mallocSlotsCost w.bobSd1.rootKey.length - bug16ChainCloneSlots w.sc -
        mallocSlotsCost w.bobSd1.aliceBaseKey.length - mallocSlotsCost w.bobSd1.pqRatchetState.length)
      (Frame := PreKeySignalMessageOwn m.Block a.ctPtr dqCt w.pm innerAddrs ∗ Frame)
      m d a ha hsp0 hf_le hrem (by omega) (by omega) hcoreE h9_E fun paF saF hpaF hsaF =>
        hwand paF saF (by dsimp only [bug16Phase3Phys]; omega) (by dsimp only [bug16Phase3Slots]; omega))
    (by dsimp only [F3a2, F3a1]; sep_perm)

/-- Composes Phases 1–3 into a full `AbiCallOk` on `bug16MdpClosureAtom`. -/
theorem bug16_message_decrypt_prekey_closure_ok
    (d : Bug16MdpDeps pl ctx m F K pops sops abortPre) (a : MdpFrontArgs)
    {dqCt dqR dqL dqIdOwn dqIdPeers dqSpk dqOt dqLr : Dfrac}
    {innerAddrs : Option (List (BitVec 8))} {w : B16Wit} {physAvail slotsAvail : Nat}
    (hcst8_ro : ctx ⊢ ptsTo (pl.atomAddr cst8Atom.id) .discarded sessionsDirBytes)
    (hcst8_bnd : (pl.atomAddr cst8Atom.id).toNat + sessionsDirBytes.length ≤ 2 ^ 64)
    (hw : Bug16MdpWitnessHyps pops sops w) :
    AbiCallOk onExit (pl.atomAddr bug16MdpClosureAtom.id) ctx
      (bug16MdpClosureSpec m pops sops a dqCt dqR dqL dqIdOwn dqIdPeers dqSpk dqOt dqLr
        innerAddrs w physAvail slotsAvail) := by
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  let rem := bug16MdpClosureStack m pops sops - 3344
  have hrem_eq : bug16MdpClosureStack m pops sops = rem + 3344 := by
    dsimp only [rem, bug16MdpClosureStack]; clear * -; omega
  dsimp only [bug16MdpClosureSpec]; rw [hrem_eq]
  apply Reaches.assert_pure (φ := rem + 3344 ≤ rb0.sp.toNat) (by
    dsimp only [StackBelow]; sep_cancel); intro hsp_bnd
  sym_open_inv as ⟨hx0, hx1, hx2, ha, hpa0, hsa0⟩
  have hf_le : 3344 ≤ rb0.sp.toNat := by clear * - hsp_bnd; omega
  have hrem_ge : 1184 + m.mallocStackNeed + m.freeStackNeed + m.reallocStackNeed +
      sops.pollStack + pops.callStack + bug16StoreSessionStackNeed m ≤ rem := by
    dsimp only [rem, bug16MdpClosureStack]; clear * -; omega
  have hrem_p3 : bug16Phase3Stack m pops ≤ rem := by
    dsimp only [rem, bug16MdpClosureStack, bug16Phase3Stack]; clear * -; omega
  dsimp only [bug16MdpClosurePhys, bug16Phases12Phys] at hpa0
  dsimp only [bug16MdpClosureSlots, bug16Phases12Slots] at hsa0
  dsimp only [B16StoresOwn]
  let S2 := CliAddressOwn m.Block a.localAddrPtr dqL w.lName w.lDev ∗
    DirOwn m.Block a.identityStorePtr 1#64 0 dqIdOwn w.chIdOwn
  let F2 := B16IdP pl m.Block a.identityStorePtr dqIdPeers w.chIdPeers ∗
    B16Spk pl m.Block a.signedPreKeyStorePtr dqSpk w.chSpk ∗
    B16Ot pl m.Block a.kyberPreKeyStorePtr dqOt w.chOt ∗
    B16Lr pl m.Block a.kyberPreKeyStorePtr dqLr w.chLr
  refine reaches_pre
    (b16_phase1_ok (rem := rem) (pa0 := physAvail) (sa0 := slotsAvail)
      (dqCt := dqCt) (dqR := dqR) (dqIdPeers := dqIdPeers) (dqSpk := dqSpk) (dqOt := dqOt)
      (dqLr := dqLr) (innerAddrs := innerAddrs) (w := w) (Frame := S2) m d a hw ha hsp0 hf_le
      hrem_ge (by clear * - hpa0; omega) (by clear * - hsa0; omega) hx0 hx1 hx2
      fun pa4 sa4 r4 hpa4 hsa4 hcore4 h8_4 h23_4 h25_4 h26_4 h27_4 => ?_)
    (by dsimp only [S2, B16IdP, B16Spk, B16Ot, B16Lr, B16Sess]; sep_perm)
  refine reaches_pre
    (b16_phase2_all_ok (rem := rem) (pa4 := pa4) (sa4 := sa4)
      (dqCt := dqCt) (dqR := dqR) (dqL := dqL) (dqIdOwn := dqIdOwn) (innerAddrs := innerAddrs) (w := w)
      (Frame := F2) m d a hcst8_ro hcst8_bnd hw ha hsp0 hf_le
      hrem_ge (by clear * - hpa0 hpa4; omega) (by clear * - hsa0 hsa4; omega) hcore4 h8_4 h23_4 h25_4 h26_4 h27_4
      fun pa7 sa7 r7 hpa7 hsa7 hcore7 h25_7 h27_7 h28_7 => ?_)
    (by dsimp only [F2, S2]; sep_perm)
  let Rest := CliAddressOwn m.Block a.remoteAddrPtr dqR w.rName w.rDev ∗ S2 ∗ F2 ∗
    B16Sess pl m.Block a.sessionStorePtr [(addressTextBytes w.rName w.rDev, w.serBytes)] ∗
    openatCap ∗ fsEntries .full (bug16WriteEntries w.entries sessionsDirBytes (addressTextBytes w.rName w.rDev) w.serBytes)
  refine reaches_pre
    (b16_phase3_all_ok (rem := rem) (pa7 := pa7) (sa7 := sa7)
      (dqCt := dqCt) (innerAddrs := innerAddrs) (w := w) (Frame := Rest)
      m d a hw ha hsp0 hf_le hrem_p3
      (by clear * - hpa0 hpa4 hpa7; omega) (by clear * - hsa0 hsa4 hsa7; omega)
      hcore7 h25_7 h27_7 h28_7 fun paF saF hpaF hsaF => ?_)
    (by dsimp only [Rest, S2]; sep_perm)
  refine Entails.trans ?_ (sepExists_intro _ paF); refine Entails.trans ?_ (sepExists_intro _ saF)
  rw [pure_eq_emp ⟨by dsimp only [bug16MdpClosurePhys, bug16Phases12Phys]; clear * - hpa0 hpa4 hpa7 hpaF; omega,
    by dsimp only [bug16MdpClosureSlots, bug16Phases12Slots]; clear * - hsa0 hsa4 hsa7 hsaF; omega⟩, emp_sepConj]
  dsimp only [B16StoresOwn, Rest, S2, F2, B16IdP, B16Spk, B16Ot, B16Lr, B16Sess]; sep_perm

/-! ## 6. Outer `bug16DecryptPrekeyAtom` Wrapper (`600` B, `2160` B Frame) -/

/-- Pointer-parameterized variant of `B16StoresOwn` for `bug16DecryptPrekeySpec`. -/
abbrev B16StoresAt (pl : LinkPlacement) (block : BitVec 64 → Nat → SepProp)
    (ctPtr remotePtr localPtr sessPtr idPtr spkPtr kpkPtr : BitVec 64)
    (dqCt dqR dqL dqIdOwn dqIdPeers dqSpk dqOt dqLr : Dfrac)
    (innerAddrs : Option (List (BitVec 8))) (w : B16Wit)
    (sessCh : List (List (BitVec 8) × List (BitVec 8))) : SepProp :=
  B16StoresOwn pl block
    ⟨0#64, 0#64, 0#64, ctPtr, remotePtr, localPtr, sessPtr, idPtr, 0#64, spkPtr, kpkPtr, 0#64, 0#64⟩
    dqCt dqR dqL dqIdOwn dqIdPeers dqSpk dqOt dqLr innerAddrs w sessCh

/-- `AbiSpec` for `bug16DecryptPrekeyAtom` (`libsignal_cli_handshake::decrypt_prekey`) on the
`Bug16` witness path — identical calling convention to `HrmSpecs.handshakeDecryptPrekeySpec`,
returning `PollReadyVecResultOwn ... none` with `fsEntries .full dirtyEntries` committed! -/
@[expose] def bug16DecryptPrekeySpec (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps)
    (sretPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr : BitVec 64)
    (dqCt dqR dqL dqIdOwn dqIdPeers dqSpk dqOt dqLr : Dfrac)
    (innerAddrs : Option (List (BitVec 8))) (w : B16Wit) (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 2160 + bug16MdpClosureStack m pops sops
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = ctPtr ∧ rb.x1 = remotePtr ∧ rb.x2 = localPtr ∧
      rb.x3 = sessPtr ∧ rb.x4 = pl.atomAddr sessionStoreVtAtom.id ∧
      rb.x5 = idPtr ∧ rb.x6 = pl.atomAddr identityStoreVtAtom.id ∧ rb.x7 = opkPtr ∧
      sretPtr ≠ 0#64 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 48 ≤ 2 ^ 64 ∧
      ctPtr ≠ 0#64 ∧ ctPtr.toNat % 8 = 0 ∧ ctPtr.toNat + 248 ≤ 2 ^ 64 ∧
      remotePtr ≠ 0#64 ∧ remotePtr.toNat % 8 = 0 ∧ localPtr ≠ 0#64 ∧ localPtr.toNat % 8 = 0 ∧
      sessPtr ≠ 0#64 ∧ sessPtr.toNat % 8 = 0 ∧ idPtr ≠ 0#64 ∧ idPtr.toNat % 8 = 0 ∧
      idPtr.toNat + 80 ≤ 2 ^ 64 ∧ opkPtr ≠ 0#64 ∧ opkPtr.toNat % 8 = 0 ∧
      spkPtr ≠ 0#64 ∧ spkPtr.toNat % 8 = 0 ∧ kpkPtr ≠ 0#64 ∧ kpkPtr.toNat % 8 = 0 ∧
      kpkPtr.toNat + 80 ≤ 2 ^ 64 ∧
      bug16MdpClosurePhys pops sops w.bobSd1 w.sc ≤ physAvail ∧
      bug16MdpClosureSlots pops sops w.bobSd1 w.sc ≤ slotsAvail⌝ ∗
    ptsTo rb.sp .full
      (leBytes64 (pl.atomAddr preKeyStoreVtAtom.id) ++ leBytes64 spkPtr ++
        leBytes64 (pl.atomAddr signedPreKeyStoreVtAtom.id) ++ leBytes64 kpkPtr ++
        leBytes64 (pl.atomAddr kyberPreKeyStoreVtAtom.id)) ∗
    ptsToUninit sretPtr 48 ∗
    B16StoresAt pl m.Block ctPtr remotePtr localPtr sessPtr idPtr spkPtr kpkPtr
      dqCt dqR dqL dqIdOwn dqIdPeers dqSpk dqOt dqLr innerAddrs w [] ∗
    openatCap ∗ fsEntries .full w.entries ∗ m.Heap physAvail slotsAvail
  post := fun rb _ =>
    let addrTxt := addressTextBytes w.rName w.rDev
    let dirtyEntries := bug16WriteEntries w.entries sessionsDirBytes addrTxt w.serBytes
    ∃ₛ paF saF : Nat,
      ⌜physAvail - bug16MdpClosurePhys pops sops w.bobSd1 w.sc ≤ paF ∧
        slotsAvail - bug16MdpClosureSlots pops sops w.bobSd1 w.sc ≤ saF⌝ ∗
      ptsTo rb.sp .full
        (leBytes64 (pl.atomAddr preKeyStoreVtAtom.id) ++ leBytes64 spkPtr ++
          leBytes64 (pl.atomAddr signedPreKeyStoreVtAtom.id) ++ leBytes64 kpkPtr ++
          leBytes64 (pl.atomAddr kyberPreKeyStoreVtAtom.id)) ∗
      PollReadyVecResultOwn m.Block sretPtr none ∗
      B16StoresAt pl m.Block ctPtr remotePtr localPtr sessPtr idPtr spkPtr kpkPtr
        dqCt dqR dqL dqIdOwn dqIdPeers dqSpk dqOt dqLr innerAddrs w [(addrTxt, w.serBytes)] ∗
      openatCap ∗ fsEntries .full dirtyEntries ∗ m.Heap paF saF

#derive_abi_frames bug16DecryptPrekeySpec

/-- Verifies `bug16DecryptPrekeyAtom` (`600` B) on the `Bug16` witness path via
`bug16_message_decrypt_prekey_closure_ok`. -/
theorem bug16_decrypt_prekey_ok
    (d : Bug16MdpDeps pl ctx m F K pops sops abortPre)
    (sretPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr : BitVec 64)
    {dqCt dqR dqL dqIdOwn dqIdPeers dqSpk dqOt dqLr : Dfrac}
    {innerAddrs : Option (List (BitVec 8))} {w : B16Wit} {physAvail slotsAvail : Nat}
    (hcst8_ro : ctx ⊢ ptsTo (pl.atomAddr cst8Atom.id) .discarded sessionsDirBytes)
    (hcst8_bnd : (pl.atomAddr cst8Atom.id).toNat + sessionsDirBytes.length ≤ 2 ^ 64)
    (hw : Bug16MdpWitnessHyps pops sops w) :
    AbiCallOk onExit (pl.atomAddr bug16DecryptPrekeyAtom.id) ctx
      (bug16DecryptPrekeySpec m pops sops sretPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr
        spkPtr kpkPtr dqCt dqR dqL dqIdOwn dqIdPeers dqSpk dqOt dqLr innerAddrs w
        physAvail slotsAvail) := by
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  dsimp only [bug16DecryptPrekeySpec]
  apply Reaches.assert_pure (φ := 2160 + bug16MdpClosureStack m pops sops ≤ rb0.sp.toNat)
    (by dsimp only [StackBelow]; sep_frame); intro hsp_bnd
  sym_open_inv as ⟨hx8, hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7,
    hsret_ne, hsret_al, hsret_48, hct_ne, hct_al, hct_248, hrem_ne, hrem_al,
    hloc_ne, hloc_al, hsess_ne, hsess_al, hid_ne, hid_al, hid_80,
    hopk_ne, hopk_al, hspk_ne, hspk_al, hkpk_ne, hkpk_al, hkpk_80, hpa0, hsa0⟩
  have hcode : ctx ⊢ CodeAtomLoaded bug16DecryptPrekeyAtom pl := d.dec_code
  have _ := d.no_veneers bug16DecryptPrekeyAtom.id 0x60
  have hf_le : 2160 ≤ rb0.sp.toNat := by omega
  set spF := rb0.sp - 2160#64
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have hspF_ne : spF ≠ 0#64 := by
    dsimp only [spF, bug16MdpClosureStack] at hsp_bnd ⊢; bv_omega
  sym_stack_alloc 2160
  b16_split_uninit spF, 2160, [16, 16, 16, 16, 32, 16, 0x260, 1, 0x517, 16, 8, 8, 48, 8, 16, 16, 16]
  have harg40 : ptsTo rb0.sp .full
      (leBytes64 (pl.atomAddr preKeyStoreVtAtom.id) ++ leBytes64 spkPtr ++
        leBytes64 (pl.atomAddr signedPreKeyStoreVtAtom.id) ++ leBytes64 kpkPtr ++
        leBytes64 (pl.atomAddr kyberPreKeyStoreVtAtom.id)) =
      (ptsTo rb0.sp .full
          (leBytes64 (pl.atomAddr preKeyStoreVtAtom.id) ++
            (leBytes64 spkPtr ++ (leBytes64 (pl.atomAddr signedPreKeyStoreVtAtom.id) ++ leBytes64 kpkPtr))) ∗
        ptsToU64 (rb0.sp + 32#64) .full (pl.atomAddr kyberPreKeyStoreVtAtom.id)) := by
    dsimp only [ptsToU64]
    simpa only [List.length_append, AtomSep.length_leBytes64, Nat.reduceAdd, List.append_assoc] using
      ptsTo_append (addr := rb0.sp) (dq := .full)
        (bs1 := leBytes64 (pl.atomAddr preKeyStoreVtAtom.id) ++ leBytes64 spkPtr ++
          leBytes64 (pl.atomAddr signedPreKeyStoreVtAtom.id) ++ leBytes64 kpkPtr)
        (bs2 := leBytes64 (pl.atomAddr kyberPreKeyStoreVtAtom.id)) (by simp)
  sep_rw [Entails.of_eq harg40]
  let rbIn : MachineRegs :=
    { rb0 with
      x0 := ctPtr, x1 := remotePtr, x2 := localPtr, x3 := sessPtr,
      x4 := pl.atomAddr sessionStoreVtAtom.id, x5 := idPtr,
      x6 := pl.atomAddr identityStoreVtAtom.id, x7 := opkPtr, x8 := sretPtr }
  rw [regs_eq_of_fields rb0 rbIn (h0 := hx0) (h1 := hx1) (h2 := hx2) (h3 := hx3) (h4 := hx4)
    (h5 := hx5) (h6 := hx6) (h7 := hx7) (h8 := hx8)]
  have hsp840 : spF + 0x840#64 = rb0.sp - 48#64 := by dsimp only [spF]; bv_omega
  have hsp850 : spF + 0x850#64 = (rb0.sp - 48#64) + 16#64 := by dsimp only [spF]; bv_omega
  have hsp860 : spF + 0x860#64 = (rb0.sp - 48#64) + 32#64 := by dsimp only [spF]; bv_omega
  rw [hsp840, hsp850, hsp860]
  sym_steps to 0x24
  have hsp_sub1 : (rb0.sp - 48#64) - 2112#64 = spF := by dsimp only [spF]; bv_omega
  have hsp_sub2 : (rb0.sp - 48#64) - 1#64 = spF + 0x83f#64 := by dsimp only [spF]; bv_omega
  rw [hsp_sub1, hsp_sub2, ← hsp850, ← hsp860, ← hsp840]
  sym_steps to 0x28
  sep_rw [bupd_u64 spF]
  b16_merge_uninit spF, 16, [8, 8]
  sym_steps to 0x60
  let a : MdpFrontArgs :=
    { pollSretPtr := spF + 0x808#64, futPtr := spF, cxPtr := spF + 0x7e8#64,
      ctPtr := ctPtr, remoteAddrPtr := remotePtr, localAddrPtr := localPtr,
      sessionStorePtr := sessPtr, identityStorePtr := idPtr, preKeyStorePtr := opkPtr,
      signedPreKeyStorePtr := spkPtr, kyberPreKeyStorePtr := kpkPtr,
      csprngPtr := spF + 0x83f#64,
      wakerVt := pl.atomAddr CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_1AtomId }
  have ha_valid : Bug16MdpArgsValid a := by
    dsimp only [Bug16MdpArgsValid, a, spF]
    exact ⟨by bv_omega, by bv_omega, by bv_omega, hspF_ne, hspF_al, by bv_omega,
      by bv_omega, by bv_omega, by bv_omega, hct_ne, hct_al, hct_248,
      hrem_ne, hrem_al, hloc_ne, hloc_al, hsess_ne, hsess_al, hid_ne, hid_al, hid_80,
      hopk_ne, hopk_al, hspk_ne, hspk_al, hkpk_ne, hkpk_al, hkpk_80, by bv_omega⟩
  have hfut_fold :
      (ptsTo spF .full (leBytes64 ctPtr ++ leBytes64 remotePtr) ∗
        ptsTo (spF + 16#64) .full (leBytes64 localPtr ++ leBytes64 sessPtr) ∗
        ptsTo (spF + 32#64) .full (leBytes64 (pl.atomAddr sessionStoreVtAtom.id) ++ leBytes64 idPtr) ∗
        ptsTo (spF + 48#64) .full (leBytes64 (pl.atomAddr identityStoreVtAtom.id) ++ leBytes64 opkPtr) ∗
        ptsTo (spF + 64#64) .full (leBytes128 (spkPtr ++ pl.atomAddr preKeyStoreVtAtom.id) ++
          leBytes128 (word128OfBytesLE (leBytes64 (pl.atomAddr preKeyStoreVtAtom.id) ++
            (leBytes64 spkPtr ++ (leBytes64 (pl.atomAddr signedPreKeyStoreVtAtom.id) ++ leBytes64 kpkPtr))) 16)) ∗
        ptsTo (spF + 96#64) .full (leBytes64 (pl.atomAddr kyberPreKeyStoreVtAtom.id) ++ leBytes64 (spF + 0x83f#64)) ∗
        ptsToUninit (spF + 0x70#64) 0x260 ∗ ptsTo (spF + 0x2d0#64) .full [BitVec.truncate 8 0#64] ∗
        ptsToUninit (spF + 0x2d1#64) 0x517) ⊢
      Bug16MdpFutureInitOwn pl spF ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr (spF + 0x83f#64) := by
    rw [← ptsToU128_pair_eq]; dsimp only [Bug16MdpFutureInitOwn, ptsToU128, ptsToU8]
    rw [b16_leBytes128_append64, b16_word128_leBytes64_4_16, show BitVec.truncate 8 0#64 = 0#8 from rfl]
    simp only [← ptsToU64_pair_eq, BitVec.add_assoc, BitVec.reduceAdd]; dsimp only [ptsToU64]; sep_perm
  refine b16_apply hfut_fold (hk := ?_)
  rw [show B16StoresAt pl m.Block ctPtr remotePtr localPtr sessPtr idPtr spkPtr kpkPtr
      dqCt dqR dqL dqIdOwn dqIdPeers dqSpk dqOt dqLr innerAddrs w [] =
    B16StoresOwn pl m.Block a dqCt dqR dqL dqIdOwn dqIdPeers dqSpk dqOt dqLr innerAddrs w [] from rfl]
  sym_call (bug16_message_decrypt_prekey_closure_ok m d a hcst8_ro hcst8_bnd hw)
  sym_bind_regs rMdp; have hcsMdp := ‹CalleeSavedPreserved _ _›
  sym_open_inv as ⟨paF, saF, hpaF, hsaF⟩
  refine b16_apply (LibsignalBinary.Proofs.Cli.RatchetEncrypt1.relocHead_speAny m.Block (spF + 0x808#64) sretPtr hsret_48)
    (by dsimp only [PollReadyVecResultOwn, a]; sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨w0, bs40, hw0_ne, hl40⟩
  sym_steps to 0x6c; sym_branch hpend; swap
  · exact False.elim ((by intro h; apply hw0_ne.2; bv_omega : w0 + 3#64 ≠ 0#64) (by simpa using hpend))
  have hpack_src := b16_pack_u64_tail40_eq_u128x3 (spF + 0x808#64) w0 hl40
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpack_src ⊢
  sep_rw [Entails.of_eq hpack_src]
  b16_split_uninit sretPtr, 48, [32, 16]
  sym_steps to 0xb0
  rw [← ptsToU128_pair_eq]
  sep_rw [Entails.of_eq (b16_pack_u64_tail40_eq_u128x3 sretPtr w0 hl40).symm]
  refine b16_apply (sepImp_mp_swap
      (ptsToU64 sretPtr .full w0 ∗ ptsTo (sretPtr + 8#64) .full bs40)
      (SignalProtocolErrorAnyOwn m.Block sretPtr .full))
    (by dsimp only [ptsToU64, ptsToU128]; sep_frame; exact Entails.rfl) ?_
  sym_steps to 0x21c; sym_step; sym_bind_regs rOut
  sep_rw [Entails.of_eq harg40.symm]
  b16_forget [bupd_u8 (spF + 0x2d0#64), bupd_raw (spF + 0x7e8#64),
    bupd_u64 (spF + 0x7f8#64), bupd_u128 (spF + 0x808#64), bupd_u128 (spF + 0x818#64),
    bupd_u128 (spF + 0x828#64), bupd_raw (spF + 0x840#64), bupd_raw (spF + 0x850#64),
    bupd_raw (spF + 0x860#64)]
  b16_merge_uninit spF, 0x870, [0x2d0, 1, 0x517, 16, 8, 8, 16, 16, 16, 8, 16, 16, 16]
  have hfree' : (StackBelow (rb0.sp - 2160#64) (2160 + bug16MdpClosureStack m pops sops - 2160) ∗
      ptsToUninit (rb0.sp - 2160#64) (2144 + 16)) =
      StackBelow rb0.sp (2160 + bug16MdpClosureStack m pops sops) := by
    rw [Nat.add_sub_cancel_left, show (2144 + 16 : Nat) = 2160 from rfl,
      stackBelow_free_uninit (sp := rb0.sp) (rem := bug16MdpClosureStack m pops sops) (frame := 2160) hf_le,
      Nat.add_comm]
  have hcs_out : CalleeSavedPreserved rb0 rOut :=
    cs_of_fields (hsp := by dsimp only [rOut, rbIn, spF]; bv_omega)
      (hd8 := hcsMdp.d8_eq) (hd9 := hcsMdp.d9_eq) (hd10 := hcsMdp.d10_eq)
      (hd11 := hcsMdp.d11_eq) (hd12 := hcsMdp.d12_eq) (hd13 := hcsMdp.d13_eq)
      (hd14 := hcsMdp.d14_eq) (hd15 := hcsMdp.d15_eq)
  refine Reaches.mono_pre ?_ (Reaches.refl onExit rb0.x30 _)
  refine Entails.trans ?_ (sepExists_intro _ rOut)
  refine Entails.trans ?_ (pure_sepConj_intro_left hcs_out Entails.rfl)
  refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepExists_intro _ paF)))
  refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepExists_intro _ saF)))
  rw [pure_eq_emp ⟨hpaF, hsaF⟩, emp_sepConj]
  dsimp only [spF]; sep_rw [Entails.of_eq hfree']
  dsimp only [B16StoresOwn, B16StoresAt, PollReadyVecResultOwn]; sep_perm

end Compose

end BugInjection.Proofs.Computational.Bug16.DecryptPrekey3
