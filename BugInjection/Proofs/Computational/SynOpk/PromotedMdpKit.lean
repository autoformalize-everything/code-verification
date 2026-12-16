/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Computational.PrekeyReject.MdpKit -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetEncrypt1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SmallClonePool1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeClone0 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Cli.LinkBudgets
import LibsignalBinary.Proofs.Cli.RatchetClone0
import LibsignalBinary.Proofs.Cli.RatchetEncrypt3
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront1

/-!
# Shared Promoted-Session `message_decrypt_prekey` Proof Kit (`SynOpk.PromotedMdpKit`)

Shared structural helpers for promoted-session `message_decrypt_prekey::{closure#0}` proofs
(`SynOpk.Bug06DecryptPrekey` and `SynOpk.Bug07DecryptPrekey`):
- BitVec / little-endian byte & quad-word splitting/regrouping lemmas.
- `SessionRecordRawOwn` relocation & reassembly (`relocHead_sessionRecordRawOwn`,
  `repack_sr_head48_tail312`, `unpack_sessionRecordRaw_some`, `repack_promoted_sessionRecordRaw`).
- Non-empty `OptPendingPreKeyOwn`, `OptPendingKyberOwn`, singleton `VecProtoChainOwn`, and
  promoted `SessionStructure::clone` cost/packing combinators (`pack_cloned_ss_promoted`,
  `promoted_clone_costs`, `promoted_clone_vec`, `mdp_promoted_budgets`).
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048

public section

namespace BugInjection.Proofs.Computational.SynOpk.PromotedMdpKit

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved AbiCallOk
  StackBelow Reaches emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToU128 ptsToUninit
  emp_sepConj sepConj_emp sepConj_assoc sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists_intro sepExists_elim sepExists_mono pure_sepConj_intro_left pure_sepConj_elim_left
  sepImp_intro sepImp_mp ptsTo_append
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_no_alloc_shim_in_runtime_ctx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord resultOkNeg2Word RustVecU8Own RustVecU8SliceOwn RustVecVecU8Own
  ProtoChainData ProtoChainOwn ProtoChainSliceOwn VecProtoChainOwn OptProtoChainOwn
  ProtoPendingPreKeyData OptPendingPreKeyOwn ProtoPendingKyberData OptPendingKyberOwn
  ProtoSessionData SessionStructureOwn OptSessionStructureOwn SessionRecordRawOwn
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (
  sessionStoreVtAtom identityStoreVtAtom preKeyStoreVtAtom signedPreKeyStoreVtAtom
  kyberPreKeyStoreVtAtom
)
open LibsignalBinary.Proofs.Cli.LinkBudgets (cliStoresSpqrOps)
open LibsignalBinary.Proofs.Cli.RatchetDefs (
  vecU8ClonePhysCost vecU8CloneSlotsCost amortizedProtoChainClonePhys
  amortizedProtoChainCloneSlots amortizedOptChainClonePhys amortizedOptChainCloneSlots
  amortizedVecChainClonePhys amortizedVecChainCloneSlots
  amortizedChainSliceClonePhys amortizedChainSliceCloneSlots
  optPendingPreKeyClonePhysCost optPendingPreKeyCloneSlotsCost
  optPendingKyberClonePhysCost optPendingKyberCloneSlotsCost
  amortizedSessionClonePhysCost amortizedSessionCloneSlotsCost
  mallocPhysCost_le_linear mallocSlotsCost_le_const
)
open LibsignalBinary.Proofs.Cli.RatchetClone0 (pure_eq_emp ptsToU64_pair_eq RelocAt reloc_pair)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (
  RelocHead reloc_u64 reloc_ptsTo_len relocHead_of_word_tail relocHead_exists
  relocHead_frame_r relocHead_pair relocAt_of_relocHead IsVecCapWord relocHead_sessionStructure
  split_ptsTo_word64
)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt3 (ptsToU128_pair_eq)
open LibsignalBinary.Proofs.Cli.SmallClonePool1 (SMALL_POOL_ENTRY_PHYS SMALL_POOL_ENTRY_SLOTS)
open LibsignalBinary.Proofs.Cli.HandshakeClone0 (
  ofNat64_toNat ofNat64_eq_zero_iff reaches_strip_alloc_pure
  ClonedVecParts clonedVecParts_nonempty pack_rustVecU8Src
  alloc_u8_pure memcpy_u8_pure
)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0 (tryDecryptPhysCost tryDecryptSlotsCost)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0 (
  handshakeDecPrekeyPhys handshakeDecPrekeySlots
  tryDecryptPhysCost_le_linear tryDecryptSlotsCost_le_const
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1 (
  MdpArgs split_ptsTo_word32 split_tail40_for_exit
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a (
  MdpArgsBlock regIdWord Words96At Words104At ptsTo_eq_words96 ptsTo_eq_words104
  ppkIdBytes ppkIdField_eq_u32_pair ClonedOptPpkParts ClonedOptPkpParts
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront1 (sepImp_mp_swap)
open BugInjection.Proofs.Computational.SynOpk.Ops (synOpkProtocolOps)
open BugInjection.Proofs.Computational.SynOpk.MdpCommon (liftSubSymOk pack_cloned_ss)
open BugInjection.Proofs.Computational.PrekeyReject.MdpKit (
  split_bs360 fold_mdpArgsBlock_q mdp_small_malloc_phys
)

/-! ## 1. BitVec, Little-Endian Byte, & `MdpArgsBlock` Regrouping Lemmas -/

theorem leBytes128_word128_pair64 (x y : BitVec 64) :
    leBytes128 (word128OfBytesLE (leBytes64 x ++ leBytes64 y) 0) = leBytes64 x ++ leBytes64 y := by
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by simp), List.drop_zero,
    List.take_of_length_le (by simp)]

theorem readSlice32_leBytes64_quad (a b c d : BitVec 64) :
    AtomSep.Pure.readSlice (leBytes64 a ++ leBytes64 b ++ (leBytes64 c ++ leBytes64 d)) 0 32 =
      leBytes64 a ++ leBytes64 b ++ (leBytes64 c ++ leBytes64 d) := by
  unfold AtomSep.Pure.readSlice leBytes64; rfl

theorem word128_quad64_16 (a b c d : BitVec 64) :
    word128OfBytesLE (leBytes64 a ++ leBytes64 b ++ (leBytes64 c ++ leBytes64 d)) 16 =
      word128OfBytesLE (leBytes64 c ++ leBytes64 d) 0 := by
  have h : leBytes128
      (word128OfBytesLE (leBytes64 a ++ leBytes64 b ++ (leBytes64 c ++ leBytes64 d)) 16) =
      leBytes64 c ++ leBytes64 d := by
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by simp), List.drop_append_of_le_length (by simp)]
    change (List.drop 0 (leBytes64 c ++ leBytes64 d)).take 16 = leBytes64 c ++ leBytes64 d
    rw [List.drop_zero, List.take_of_length_le (by simp)]
  simpa only [AtomSep.Pure.word128OfBytesLE_leBytes128, leBytes128_word128_pair64]
    using congrArg (fun bs => word128OfBytesLE bs 0) h

theorem word128_quad64_0_r (a b c d : BitVec 64) :
    word128OfBytesLE (leBytes64 a ++ (leBytes64 b ++ (leBytes64 c ++ leBytes64 d))) 0 =
      word128OfBytesLE (leBytes64 a ++ leBytes64 b) 0 := by
  have h : leBytes128
      (word128OfBytesLE (leBytes64 a ++ leBytes64 b ++ (leBytes64 c ++ leBytes64 d)) 0) =
      leBytes64 a ++ leBytes64 b := by
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by simp), List.drop_zero,
      List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
  have h0 : word128OfBytesLE (leBytes64 a ++ leBytes64 b ++ (leBytes64 c ++ leBytes64 d)) 0 =
      word128OfBytesLE (leBytes64 a ++ leBytes64 b) 0 := by
    simpa only [AtomSep.Pure.word128OfBytesLE_leBytes128, leBytes128_word128_pair64]
      using congrArg (fun bs => word128OfBytesLE bs 0) h
  simpa only [List.append_assoc] using h0

theorem word128_quad64_16_r (a b c d : BitVec 64) :
    word128OfBytesLE (leBytes64 a ++ (leBytes64 b ++ (leBytes64 c ++ leBytes64 d))) 16 =
      word128OfBytesLE (leBytes64 c ++ leBytes64 d) 0 := by
  simpa only [List.append_assoc] using word128_quad64_16 a b c d

theorem setWidth64_append64 (b a : BitVec 64) : BitVec.setWidth 64 (b ++ a) = a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_append]; simp [hi]

theorem truncate64_append64 (b a : BitVec 64) : (b ++ a).truncate 64 = a :=
  setWidth64_append64 b a

theorem leBytes128_append64 (b a : BitVec 64) :
    leBytes128 (b ++ a) = leBytes64 a ++ leBytes64 b := by
  have h : word128OfBytesLE (leBytes64 a ++ leBytes64 b) 0 = b ++ a := by simp
  rw [← h, leBytes128_word128_pair64]

theorem word128_pair64_trunc64 (a b : BitVec 64) :
    (word128OfBytesLE (leBytes64 a ++ leBytes64 b) 0).truncate 64 = a := by
  simp; exact setWidth64_append64 b a

theorem zext64_trunc32 (x : BitVec 32) : (x.zeroExtend 64).truncate 32 = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_setWidth, hi, show i < 64 by omega, decide_true, Bool.true_and]

theorem zext64_trunc8 (x : BitVec 8) : (x.zeroExtend 64).truncate 8 = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_setWidth, hi, show i < 64 by omega, decide_true, Bool.true_and]

theorem ptsTo_pair64_split (p a b : BitVec 64) :
    ptsTo p .full (leBytes64 a ++ leBytes64 b) =
      (ptsToU64 p .full a ∗ ptsToU64 (p + 8#64) .full b) :=
  (ptsToU64_pair_eq p a b).symm

theorem ptsTo_quad64_split (p a b c d : BitVec 64) :
    ptsTo p .full (leBytes64 a ++ leBytes64 b ++ (leBytes64 c ++ leBytes64 d)) =
      (ptsToU64 p .full a ∗ ptsToU64 (p + 8#64) .full b ∗
        ptsToU64 (p + 16#64) .full c ∗ ptsToU64 (p + 24#64) .full d) := by
  have ha := ptsTo_append (addr := p) (dq := .full)
    (bs1 := leBytes64 a ++ leBytes64 b) (bs2 := leBytes64 c ++ leBytes64 d) (by simp)
  simp only [List.length_append, show ∀ x, (leBytes64 x).length = 8 by simp, Nat.reduceAdd] at ha
  rw [ha, ptsTo_pair64_split, ptsTo_pair64_split, BitVec.add_assoc, sepConj_assoc]
  rfl

theorem mdp_init_pairs (pl : LinkPlacement) (p : BitVec 64) (a : MdpArgs) :
    (ptsToU64 p .full a.ctPtr ∗ ptsToU64 (p + 8#64) .full a.remoteAddrPtr ∗
      ptsToU64 (p + 16#64) .full a.localAddrPtr ∗
      ptsToU64 (p + 24#64) .full a.sessionStorePtr ∗
      ptsToU64 (p + 32#64) .full (pl.atomAddr sessionStoreVtAtom.id) ∗
      ptsToU64 (p + 40#64) .full a.identityStorePtr ∗
      ptsToU64 (p + 48#64) .full (pl.atomAddr identityStoreVtAtom.id) ∗
      ptsToU64 (p + 56#64) .full a.preKeyStorePtr ∗
      ptsToU64 (p + 64#64) .full (pl.atomAddr preKeyStoreVtAtom.id) ∗
      ptsToU64 (p + 72#64) .full a.signedPreKeyStorePtr ∗
      ptsToU64 (p + 80#64) .full (pl.atomAddr signedPreKeyStoreVtAtom.id) ∗
      ptsToU64 (p + 88#64) .full a.kyberPreKeyStorePtr ∗
      ptsToU64 (p + 96#64) .full (pl.atomAddr kyberPreKeyStoreVtAtom.id) ∗
      ptsToU64 (p + 104#64) .full a.csprngPtr) =
    (ptsTo p .full (leBytes64 a.ctPtr ++ leBytes64 a.remoteAddrPtr) ∗
      ptsTo (p + 16#64) .full (leBytes64 a.localAddrPtr ++ leBytes64 a.sessionStorePtr) ∗
      ptsTo (p + 32#64) .full
        (leBytes64 (pl.atomAddr sessionStoreVtAtom.id) ++ leBytes64 a.identityStorePtr) ∗
      ptsTo (p + 48#64) .full
        (leBytes64 (pl.atomAddr identityStoreVtAtom.id) ++ leBytes64 a.preKeyStorePtr) ∗
      ptsTo (p + 64#64) .full
        (leBytes64 (pl.atomAddr preKeyStoreVtAtom.id) ++ leBytes64 a.signedPreKeyStorePtr) ∗
      ptsTo (p + 80#64) .full
        (leBytes64 (pl.atomAddr signedPreKeyStoreVtAtom.id) ++ leBytes64 a.kyberPreKeyStorePtr) ∗
      ptsTo (p + 96#64) .full
        (leBytes64 (pl.atomAddr kyberPreKeyStoreVtAtom.id) ++ leBytes64 a.csprngPtr)) := by
  have hf := (fold_mdpArgsBlock_q pl p a).symm
  dsimp only [MdpArgsBlock] at hf; exact hf

theorem mdp_h70_norm (pl : LinkPlacement) (p : BitVec 64) (a : MdpArgs) :
    (ptsTo p .full (leBytes64 a.ctPtr ++ leBytes64 a.remoteAddrPtr ++
        (leBytes64 a.localAddrPtr ++ leBytes64 a.sessionStorePtr)) ∗
      ptsTo (p + 0x20#64) .full (leBytes64 (pl.atomAddr sessionStoreVtAtom.id) ++
        leBytes64 a.identityStorePtr ++
        (leBytes64 (pl.atomAddr identityStoreVtAtom.id) ++ leBytes64 a.preKeyStorePtr)) ∗
      ptsTo (p + 0x40#64) .full (leBytes64 (pl.atomAddr preKeyStoreVtAtom.id) ++
        leBytes64 a.signedPreKeyStorePtr ++
        (leBytes64 (pl.atomAddr signedPreKeyStoreVtAtom.id) ++ leBytes64 a.kyberPreKeyStorePtr)) ∗
      ptsTo (p + 0x60#64) .full
        (leBytes64 (pl.atomAddr kyberPreKeyStoreVtAtom.id) ++ leBytes64 a.csprngPtr)) =
      MdpArgsBlock pl p a := by
  dsimp only [MdpArgsBlock]
  simp only [ptsTo_quad64_split, ptsTo_pair64_split, BitVec.add_assoc, BitVec.reduceAdd,
    sepConj_assoc]

theorem mdp_2c8_regroup (pl : LinkPlacement) (a : MdpArgs) :
    (ptsTo (a.futPtr + 0x2c8#64) .full (leBytes64 a.ctPtr ++ leBytes64 a.remoteAddrPtr) ∗
      ptsToU64 (a.futPtr + 0x2d8#64) .full a.localAddrPtr ∗
      ptsToU64 (a.futPtr + 0x2e0#64) .full (a.futPtr + 0xe0#64) ∗
      ptsTo (a.futPtr + 0x2e8#64) .full
        (leBytes64 a.identityStorePtr ++ leBytes64 (pl.atomAddr identityStoreVtAtom.id) ++
          (leBytes64 a.preKeyStorePtr ++ leBytes64 (pl.atomAddr preKeyStoreVtAtom.id))) ∗
      ptsTo (a.futPtr + 0x308#64) .full
        (leBytes64 a.signedPreKeyStorePtr ++ leBytes64 (pl.atomAddr signedPreKeyStoreVtAtom.id) ++
          (leBytes64 a.kyberPreKeyStorePtr ++ leBytes64 (pl.atomAddr kyberPreKeyStoreVtAtom.id)))) =
    (ptsToU64 (a.futPtr + 0x2c8#64) .full a.ctPtr ∗
      ptsTo (a.futPtr + 0x2d0#64) .full
        (leBytes64 a.remoteAddrPtr ++ leBytes64 a.localAddrPtr ++
          (leBytes64 (a.futPtr + 0xe0#64) ++ leBytes64 a.identityStorePtr)) ∗
      ptsTo (a.futPtr + 0x2f0#64) .full
        (leBytes64 (pl.atomAddr identityStoreVtAtom.id) ++ leBytes64 a.preKeyStorePtr ++
          (leBytes64 (pl.atomAddr preKeyStoreVtAtom.id) ++ leBytes64 a.signedPreKeyStorePtr)) ∗
      ptsTo (a.futPtr + 0x310#64) .full
        (leBytes64 (pl.atomAddr signedPreKeyStoreVtAtom.id) ++ leBytes64 a.kyberPreKeyStorePtr) ∗
      ptsToU64 (a.futPtr + 0x320#64) .full (pl.atomAddr kyberPreKeyStoreVtAtom.id)) := by
  rw [ptsTo_pair64_split (a.futPtr + 0x2c8#64), ptsTo_quad64_split (a.futPtr + 0x2e8#64),
    ptsTo_quad64_split (a.futPtr + 0x308#64), ptsTo_quad64_split (a.futPtr + 0x2d0#64),
    ptsTo_quad64_split (a.futPtr + 0x2f0#64), ptsTo_pair64_split (a.futPtr + 0x310#64)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm

theorem split_pko16_u32 (p : BitVec 64) (w0 w1 : BitVec 64) (hlo : w0.truncate 32 = 2#32) :
    ptsTo p .full (leBytes64 w0 ++ leBytes64 w1) =
      (ptsToU32 p .full 2#32 ∗ ptsTo (p + 4#64) .full ((leBytes64 w0).drop 4 ++ leBytes64 w1)) := by
  have h16 : (leBytes64 w0 ++ leBytes64 w1).length = 16 := by simp
  rw [split_ptsTo_word32 p (n := 12) h16]
  have hw32 : word32OfBytesLE (leBytes64 w0 ++ leBytes64 w1) 0 = 2#32 := by
    have h4 : leBytes32 (word32OfBytesLE (leBytes64 w0 ++ leBytes64 w1) 0) =
        leBytes32 (w0.truncate 32) := by
      rw [AtomSep.Pure.leBytes32_word32OfBytesLE (by simp), List.drop_zero,
        List.take_append_of_le_length (by simp)]
      have hbyte : ∀ k : Nat, k + 8 ≤ 32 →
          BitVec.extractLsb' k 8 w0 = BitVec.extractLsb' k 8 (w0.truncate 32) := by
        intro k hk; apply BitVec.eq_of_getLsbD_eq; intro j hj
        simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, hj, decide_true,
          Bool.true_and, show k + j < 32 by omega]
      simp only [leBytes64, leBytes32, List.take,
        hbyte 0 (by decide), hbyte 8 (by decide), hbyte 16 (by decide), hbyte 24 (by decide)]
    rw [hlo] at h4
    simpa only [AtomSep.Pure.word32OfBytesLE_leBytes32]
      using congrArg (fun bs => word32OfBytesLE bs 0) h4
  rw [hw32, List.drop_append_of_le_length (by simp)]

/-! ## 2. `SessionRecordRawOwn` Relocation & Reassembly -/

theorem relocHead_sessionRecordRawOwn (block : BitVec 64 → Nat → SepProp)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData) :
    RelocHead (fun p => SessionRecordRawOwn block p .full prev curr) 360 IsVecCapWord := by
  have hvec : RelocHead (fun p => RustVecVecU8Own block p .full prev) 16 IsVecCapWord := by
    unfold RustVecVecU8Own
    refine relocHead_exists fun cap => relocHead_exists fun bufPtr => ?_
    intro src dst hdst; simp only [↓reduceIte]
    refine pure_sepConj_elim_left fun ⟨_, hle, hc63, hc24, hne, hal, hbnd⟩ => ?_
    have hw0 : IsVecCapWord (BitVec.ofNat 64 cap) := by
      unfold IsVecCapWord vecNoneNicheWord resultOkNeg2Word; refine ⟨?_, ?_, ?_⟩ <;> bv_omega
    let HeapRest := (if cap = 0 then emp else
      RustVecU8SliceOwn block bufPtr .full prev ∗
      (ptsToUninit (bufPtr + BitVec.ofNat 64 (24 * prev.length)) (24 * (cap - prev.length)) ∗
        block bufPtr (24 * cap)))
    have hp := relocHead_frame_r HeapRest
      (relocHead_of_word_tail hw0
        (reloc_pair (reloc_u64 .full bufPtr) (reloc_u64 .full (BitVec.ofNat 64 prev.length))))
      src dst hdst
    dsimp only [HeapRest] at hp; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp
    refine Entails.trans (by sep_perm)
      (Entails.trans hp (sepExists_mono fun w0 => sepExists_mono fun bs16 => ?_))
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
      refine Entails.trans hp
        (sepExists_mono fun bs => sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_)))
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

theorem repack_sr_head48_tail312 (p : BitVec 64) (srW0 : BitVec 64) {srBs360 : List (BitVec 8)}
    (hsr360 : srBs360.length = 360) :
    (ptsTo p .full (leBytes64 srW0 ++ leBytes64 (word64OfBytesLE srBs360 0)) ∗
      ptsToU32 (p + 0x10#64) .full (word32OfBytesLE ((srBs360.drop 8).take 40) 0) ∗
      ptsToU128 (p + 0x14#64) .full (word128OfBytesLE (((srBs360.drop 8).take 40).drop 4) 0) ∗
      ptsToU128 (p + 0x24#64) .full (word128OfBytesLE (((srBs360.drop 8).take 40).drop 20) 0) ∗
      ptsToU32 (p + 0x34#64) .full (word32OfBytesLE (((srBs360.drop 8).take 40).drop 36) 0) ∗
      ptsTo (p + 0x38#64) .full (srBs360.drop 48)) =
    (ptsToU64 p .full srW0 ∗ ptsTo (p + 8#64) .full srBs360) := by
  have hsr40 : ((srBs360.drop 8).take 40).length = 40 := by simp [hsr360]
  rw [← ptsToU64_pair_eq p, split_bs360 (p + 8#64) hsr360]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [split_tail40_for_exit (p + 0x10#64) hsr40]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]

theorem repack_sr_tail352 (p : BitVec 64) {bs360 : List (BitVec 8)} (hbs : bs360.length = 360) :
    (ptsToU32 p .full (word32OfBytesLE ((bs360.drop 8).take 40) 0) ∗
      ptsToU128 (p + 4#64) .full (word128OfBytesLE (((bs360.drop 8).take 40).drop 4) 0) ∗
      ptsToU128 (p + 20#64) .full (word128OfBytesLE (((bs360.drop 8).take 40).drop 20) 0) ∗
      ptsToU32 (p + 36#64) .full (word32OfBytesLE (((bs360.drop 8).take 40).drop 36) 0) ∗
      ptsTo (p + 40#64) .full (bs360.drop 48)) ⊢
    ptsTo p .full (bs360.drop 8) := by
  have h40 := (split_tail40_for_exit p (tail40 := (bs360.drop 8).take 40) (by simp [hbs])).symm
  have hap : (ptsTo p .full ((bs360.drop 8).take 40) ∗ ptsTo (p + 40#64) .full (bs360.drop 48)) =
      ptsTo p .full (bs360.drop 8) := by
    have h := (ptsTo_append (addr := p) (dq := .full)
      (bs1 := (bs360.drop 8).take 40) (bs2 := (bs360.drop 8).drop 40) (by simp [hbs])).symm
    rw [List.take_append_drop, show ((bs360.drop 8).take 40).length = 40 by simp [hbs],
      List.drop_drop] at h
    simpa only [Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd] using h
  refine Entails.trans (by sep_perm)
    (Entails.trans (sepConj_mono_left _ (Entails.of_eq h40)) (Entails.of_eq hap))

theorem fold_sr_pair_tail352 (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (wCap : BitVec 64) {bs360 : List (BitVec 8)} (hbs : bs360.length = 360)
    (sd : ProtoSessionData) :
    (ptsTo p .full (leBytes64 wCap ++ leBytes64 (word64OfBytesLE bs360 0)) ∗
      ptsTo (p + 16#64) .full (bs360.drop 8) ∗
      ((ptsToU64 p .full wCap ∗ ptsTo (p + 8#64) .full bs360) -∗
        SessionRecordRawOwn block p .full [] (some sd))) ⊢
    SessionRecordRawOwn block p .full [] (some sd) := by
  rw [ptsTo_pair64_split p wCap (word64OfBytesLE bs360 0), sepConj_assoc,
    ← sepConj_assoc (ptsToU64 (p + 8#64) .full (word64OfBytesLE bs360 0))]
  have hjoin : (ptsToU64 (p + 8#64) .full (word64OfBytesLE bs360 0) ∗
      ptsTo (p + 16#64) .full (bs360.drop 8)) = ptsTo (p + 8#64) .full bs360 := by
    have h := (split_ptsTo_word64 (p + 8#64) (bs := bs360) (n := 352) (by omega)).symm
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using h
  rw [hjoin, ← sepConj_assoc]; exact sepImp_mp_swap _ _

theorem unpack_sessionRecordRaw_some (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (sd : ProtoSessionData) :
    SessionRecordRawOwn block p .full [] (some sd) ⊢
      ⌜p.toNat + 368 ≤ 2 ^ 64⌝ ∗ RustVecVecU8Own block p .full [] ∗
      SessionStructureOwn block (p + 0x18#64) .full sd := by
  dsimp only [SessionRecordRawOwn, OptSessionStructureOwn]; exact Entails.rfl

theorem repack_sessionRecordRaw_some (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (sd : ProtoSessionData) (hp368 : p.toNat + 368 ≤ 2 ^ 64) :
    (RustVecVecU8Own block p .full [] ∗ SessionStructureOwn block (p + 0x18#64) .full sd) ⊢
      SessionRecordRawOwn block p .full [] (some sd) := by
  dsimp only [SessionRecordRawOwn, OptSessionStructureOwn]
  rw [pure_eq_emp hp368, emp_sepConj]; exact Entails.rfl

theorem repack_sessionStructure_raw (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (sd : ProtoSessionData) (hp344 : p.toNat + 344 ≤ 2 ^ 64) :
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
  dsimp only [SessionStructureOwn]; rw [pure_eq_emp hp344, emp_sepConj]; sep_perm

theorem repack_promoted_sessionStructure (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (sd : ProtoSessionData) (sc rc : ProtoChainData)
    (ppk : ProtoPendingPreKeyData) (pkp : ProtoPendingKyberData)
    (hp344 : p.toNat + 344 ≤ 2 ^ 64)
    (hsc : sd.senderChain = some sc) (hrc : sd.receiverChains = [rc])
    (hppk : sd.pendingPreKey = some ppk) (hpkp : sd.pendingKyberPreKey = some pkp) :
    (RustVecU8Own block p .full sd.localIdentityPublic ∗
      RustVecU8Own block (p + 0x18#64) .full sd.remoteIdentityPublic ∗
      RustVecU8Own block (p + 0x30#64) .full sd.rootKey ∗
      VecProtoChainOwn block (p + 0x48#64) .full [rc] ∗
      RustVecU8Own block (p + 0x60#64) .full sd.aliceBaseKey ∗
      RustVecU8Own block (p + 0x78#64) .full sd.pqRatchetState ∗
      ProtoChainOwn block (p + 0x90#64) .full sc ∗
      OptPendingPreKeyOwn block (p + 0xf8#64) .full (some ppk) ∗
      OptPendingKyberOwn block (p + 0x128#64) .full (some pkp) ∗
      ptsToU32 (p + 0x148#64) .full sd.sessionVersion ∗
      ptsToU32 (p + 0x14c#64) .full sd.previousCounter ∗
      ptsToU32 (p + 0x150#64) .full sd.remoteRegistrationId ∗
      ptsToU32 (p + 0x154#64) .full sd.localRegistrationId) ⊢
    SessionStructureOwn block p .full sd := by
  dsimp only [SessionStructureOwn]
  rw [hsc, hrc, hppk, hpkp, pure_eq_emp hp344, emp_sepConj]
  dsimp only [OptProtoChainOwn]; sep_perm

theorem repack_promoted_sessionRecordRaw (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (sd : ProtoSessionData) (sc rc : ProtoChainData)
    (ppk : ProtoPendingPreKeyData) (pkp : ProtoPendingKyberData)
    (hp368 : p.toNat + 368 ≤ 2 ^ 64) (hp344 : (p + 0x18#64).toNat + 344 ≤ 2 ^ 64)
    (hsc : sd.senderChain = some sc) (hrc : sd.receiverChains = [rc])
    (hppk : sd.pendingPreKey = some ppk) (hpkp : sd.pendingKyberPreKey = some pkp) :
    (RustVecVecU8Own block p .full [] ∗
      RustVecU8Own block (p + 0x18#64) .full sd.localIdentityPublic ∗
      RustVecU8Own block (p + 0x30#64) .full sd.remoteIdentityPublic ∗
      RustVecU8Own block (p + 0x48#64) .full sd.rootKey ∗
      VecProtoChainOwn block (p + 0x60#64) .full [rc] ∗
      RustVecU8Own block (p + 0x78#64) .full sd.aliceBaseKey ∗
      RustVecU8Own block (p + 0x90#64) .full sd.pqRatchetState ∗
      ProtoChainOwn block (p + 0xa8#64) .full sc ∗
      OptPendingPreKeyOwn block (p + 0x110#64) .full (some ppk) ∗
      OptPendingKyberOwn block (p + 0x140#64) .full (some pkp) ∗
      ptsToU32 (p + 0x160#64) .full sd.sessionVersion ∗
      ptsToU32 (p + 0x164#64) .full sd.previousCounter ∗
      ptsToU32 (p + 0x168#64) .full sd.remoteRegistrationId ∗
      ptsToU32 (p + 0x16c#64) .full sd.localRegistrationId) ⊢
    SessionRecordRawOwn block p .full [] (some sd) := by
  have hss := repack_promoted_sessionStructure block (p + 0x18#64) sd sc rc ppk pkp
    hp344 hsc hrc hppk hpkp
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hss
  exact Entails.trans (sepConj_mono_right _ hss) (repack_sessionRecordRaw_some block p sd hp368)

/-! ## 3. Promoted `PendingPreKey`, `PendingKyber`, Singleton `VecProtoChain`, & Clone Packing -/

theorem unpack_ppk_nonempty (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (ppk : ProtoPendingPreKeyData) (hne : ppk.baseKey.length ≠ 0) :
    OptPendingPreKeyOwn block p .full (some ppk) ⊢
      ∃ₛ (padOpt padEnd : List (BitVec 8)) (bCap : Nat) (bBuf : BitVec 64),
        ⌜p.toNat + 48 ≤ 2 ^ 64 ∧ padEnd.length = 4 ∧
          Option.elim ppk.preKeyId (padOpt.length = 4) (fun _ => True) ∧
          bCap < 2 ^ 63 ∧ ppk.baseKey.length ≤ bCap ∧ bBuf ≠ 0#64 ∧
          bBuf.toNat + bCap ≤ 2 ^ 64⌝ ∗
        ptsToU64 p .full (BitVec.ofNat 64 bCap) ∗
        ptsToU64 (p + 8#64) .full bBuf ∗
        ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 ppk.baseKey.length) ∗
        ptsTo bBuf .full ppk.baseKey ∗
        ptsToUninit (bBuf + BitVec.ofNat 64 ppk.baseKey.length) (bCap - ppk.baseKey.length) ∗
        block bBuf bCap ∗
        ptsToU32 (p + 0x18#64) .full (word32OfBytesLE (ppkIdBytes ppk.preKeyId padOpt) 0) ∗
        ptsToU32 (p + 0x1c#64) .full (word32OfBytesLE ((ppkIdBytes ppk.preKeyId padOpt).drop 4) 0) ∗
        ptsToU64 (p + 0x20#64) .full ppk.timestamp ∗
        ptsToU32 (p + 0x28#64) .full ppk.signedPreKeyId ∗
        ptsTo (p + 0x2c#64) .full padEnd := by
  dsimp only [OptPendingPreKeyOwn]
  refine sepExists_elim fun padEnd => pure_sepConj_elim_left fun ⟨hb48, hpE⟩ => ?_
  have hvec : RustVecU8Own block p .full ppk.baseKey ⊢
      ∃ₛ (bCap : Nat) (bBuf : BitVec 64),
        ⌜bCap < 2 ^ 63 ∧ ppk.baseKey.length ≤ bCap ∧ bBuf ≠ 0#64 ∧ bBuf.toNat + bCap ≤ 2 ^ 64⌝ ∗
        ptsToU64 p .full (BitVec.ofNat 64 bCap) ∗ ptsToU64 (p + 8#64) .full bBuf ∗
        ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 ppk.baseKey.length) ∗
        ptsTo bBuf .full ppk.baseKey ∗
        ptsToUninit (bBuf + BitVec.ofNat 64 ppk.baseKey.length) (bCap - ppk.baseKey.length) ∗
        block bBuf bCap := by
    dsimp only [RustVecU8Own]
    refine sepExists_elim fun bCap => sepExists_elim fun bBuf =>
      pure_sepConj_elim_left fun ⟨_, hle, hc63, hneB, hbB⟩ => ?_
    have hcn : bCap ≠ 0 := by omega
    simp only [hcn, ↓reduceIte]
    refine Entails.trans ?_ (sepExists_intro _ bCap); refine Entails.trans ?_ (sepExists_intro _ bBuf)
    rw [pure_eq_emp ⟨hc63, hle, hneB, hbB⟩, emp_sepConj]; sep_perm
  rcases hpk : ppk.preKeyId with _ | id
  · simp only [Option.elim]; sep_rw [hvec]; simp only [AtomSep.sepExists_sepConj_left]
    refine sepExists_elim fun bCap => sepExists_elim fun bBuf => ?_
    rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hbp => ?_
    simp only [AtomSep.sepExists_sepConj_right]; refine sepExists_elim fun padId => ?_
    refine Entails.trans (by sep_perm : _ ⊢ ⌜padId.length = 4⌝ ∗ _)
      (pure_sepConj_elim_left fun hpI => ?_)
    have hid := ppkIdField_eq_u32_pair (p + 0x18#64) none padId (by bv_omega) hpI
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hid ⊢
    refine Entails.trans ?_ (sepExists_intro _ padId); refine Entails.trans ?_ (sepExists_intro _ padEnd)
    refine Entails.trans ?_ (sepExists_intro _ bCap); refine Entails.trans ?_ (sepExists_intro _ bBuf)
    refine pure_sepConj_intro_left ⟨hb48, hpE, hpI, hbp⟩ ?_
    sep_rw [Entails.of_eq hid]; sep_perm
  · simp only [Option.elim]; sep_rw [hvec]; simp only [AtomSep.sepExists_sepConj_left]
    refine sepExists_elim fun bCap => sepExists_elim fun bBuf => ?_
    rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hbp => ?_
    have hid := ppkIdField_eq_u32_pair (p + 0x18#64) (some id) [] (by bv_omega) trivial
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hid ⊢
    refine Entails.trans ?_ (sepExists_intro _ []); refine Entails.trans ?_ (sepExists_intro _ padEnd)
    refine Entails.trans ?_ (sepExists_intro _ bCap); refine Entails.trans ?_ (sepExists_intro _ bBuf)
    refine pure_sepConj_intro_left ⟨hb48, hpE, trivial, hbp⟩ ?_
    sep_rw [Entails.of_eq hid]; sep_perm

theorem repack_ppk_nonempty (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (ppk : ProtoPendingPreKeyData) (padOpt padEnd : List (BitVec 8)) (bCap : Nat) (bBuf : BitVec 64)
    (hp : p.toNat + 48 ≤ 2 ^ 64 ∧ padEnd.length = 4 ∧
      Option.elim ppk.preKeyId (padOpt.length = 4) (fun _ => True) ∧
      bCap < 2 ^ 63 ∧ ppk.baseKey.length ≤ bCap ∧ bBuf ≠ 0#64 ∧
      bBuf.toNat + bCap ≤ 2 ^ 64) (hne : ppk.baseKey.length ≠ 0) :
    ptsToU64 p .full (BitVec.ofNat 64 bCap) ∗
    ptsToU64 (p + 8#64) .full bBuf ∗
    ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 ppk.baseKey.length) ∗
    ptsTo bBuf .full ppk.baseKey ∗
    ptsToUninit (bBuf + BitVec.ofNat 64 ppk.baseKey.length) (bCap - ppk.baseKey.length) ∗
    block bBuf bCap ∗
    ptsToU32 (p + 0x18#64) .full (word32OfBytesLE (ppkIdBytes ppk.preKeyId padOpt) 0) ∗
    ptsToU32 (p + 0x1c#64) .full (word32OfBytesLE ((ppkIdBytes ppk.preKeyId padOpt).drop 4) 0) ∗
    ptsToU64 (p + 0x20#64) .full ppk.timestamp ∗
    ptsToU32 (p + 0x28#64) .full ppk.signedPreKeyId ∗
    ptsTo (p + 0x2c#64) .full padEnd ⊢
      OptPendingPreKeyOwn block p .full (some ppk) := by
  rcases hp with ⟨hb48, hpE, hpO, hc63, hle, hneB, hbB⟩
  have hcn : bCap ≠ 0 := by omega
  have hvec := pack_rustVecU8Src (block := block) (ptr := p) (bufPtr := bBuf) (dq := .full)
    (cap := bCap) (bs := ppk.baseKey) ⟨by bv_omega, hle, hc63, hneB, hbB⟩
  simp only [hcn, ↓reduceIte] at hvec
  dsimp only [OptPendingPreKeyOwn]
  refine Entails.trans ?_ (sepExists_intro _ padEnd)
  rw [pure_eq_emp ⟨hb48, hpE⟩, emp_sepConj]
  rcases hpk : ppk.preKeyId with _ | id
  · simp only [hpk, Option.elim] at hpO ⊢
    have hid := (ppkIdField_eq_u32_pair (p + 0x18#64) none padOpt (by bv_omega) hpO).symm
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hid
    sep_rw [hvec, Entails.of_eq hid]
    refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _ (sepExists_intro _ padOpt)))
    rw [pure_eq_emp hpO, emp_sepConj]; sep_perm
  · dsimp only
    have hid := (ppkIdField_eq_u32_pair (p + 0x18#64) (some id) padOpt (by bv_omega) trivial).symm
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hid
    sep_rw [hvec, Entails.of_eq hid]; sep_perm

theorem unpack_pkp_nonempty (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (pkp : ProtoPendingKyberData) (hne : pkp.ciphertext.length ≠ 0) :
    OptPendingKyberOwn block p .full (some pkp) ⊢
      ∃ₛ (padEnd : List (BitVec 8)) (cCap : Nat) (cBuf : BitVec 64),
        ⌜p.toNat + 32 ≤ 2 ^ 64 ∧ padEnd.length = 4 ∧
          cCap < 2 ^ 63 ∧ pkp.ciphertext.length ≤ cCap ∧ cBuf ≠ 0#64 ∧
          cBuf.toNat + cCap ≤ 2 ^ 64⌝ ∗
        ptsToU64 p .full (BitVec.ofNat 64 cCap) ∗
        ptsToU64 (p + 8#64) .full cBuf ∗
        ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 pkp.ciphertext.length) ∗
        ptsTo cBuf .full pkp.ciphertext ∗
        ptsToUninit (cBuf + BitVec.ofNat 64 pkp.ciphertext.length) (cCap - pkp.ciphertext.length) ∗
        block cBuf cCap ∗
        ptsToU32 (p + 0x18#64) .full pkp.preKeyId ∗
        ptsTo (p + 0x1c#64) .full padEnd := by
  dsimp only [OptPendingKyberOwn, RustVecU8Own]
  refine sepExists_elim fun padEnd => pure_sepConj_elim_left fun ⟨hb32, hpE⟩ => ?_
  simp only [AtomSep.sepExists_sepConj_left]
  refine sepExists_elim fun cCap => sepExists_elim fun cBuf => ?_
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨_, hle, hc63, hneB, hbB⟩ => ?_
  have hcn : cCap ≠ 0 := by omega
  simp only [hcn, ↓reduceIte]
  refine Entails.trans ?_ (sepExists_intro _ padEnd); refine Entails.trans ?_ (sepExists_intro _ cCap)
  refine Entails.trans ?_ (sepExists_intro _ cBuf)
  rw [pure_eq_emp ⟨hb32, hpE, hc63, hle, hneB, hbB⟩, emp_sepConj]; sep_perm

theorem repack_pkp_nonempty (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (pkp : ProtoPendingKyberData) (padEnd : List (BitVec 8)) (cCap : Nat) (cBuf : BitVec 64)
    (hp : p.toNat + 32 ≤ 2 ^ 64 ∧ padEnd.length = 4 ∧
      cCap < 2 ^ 63 ∧ pkp.ciphertext.length ≤ cCap ∧ cBuf ≠ 0#64 ∧
      cBuf.toNat + cCap ≤ 2 ^ 64) (hne : pkp.ciphertext.length ≠ 0) :
    ptsToU64 p .full (BitVec.ofNat 64 cCap) ∗
    ptsToU64 (p + 8#64) .full cBuf ∗
    ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 pkp.ciphertext.length) ∗
    ptsTo cBuf .full pkp.ciphertext ∗
    ptsToUninit (cBuf + BitVec.ofNat 64 pkp.ciphertext.length) (cCap - pkp.ciphertext.length) ∗
    block cBuf cCap ∗
    ptsToU32 (p + 0x18#64) .full pkp.preKeyId ∗
    ptsTo (p + 0x1c#64) .full padEnd ⊢
      OptPendingKyberOwn block p .full (some pkp) := by
  rcases hp with ⟨hb32, hpE, hc63, hle, hneB, hbB⟩
  have hcn : cCap ≠ 0 := by omega
  have hvec := pack_rustVecU8Src (block := block) (ptr := p) (bufPtr := cBuf) (dq := .full)
    (cap := cCap) (bs := pkp.ciphertext) ⟨by bv_omega, hle, hc63, hneB, hbB⟩
  simp only [hcn, ↓reduceIte] at hvec
  dsimp only [OptPendingKyberOwn]
  refine Entails.trans ?_ (sepExists_intro _ padEnd)
  rw [pure_eq_emp ⟨hb32, hpE⟩, emp_sepConj]
  sep_rw [hvec]; sep_perm

theorem repack_rc_singleton (block : BitVec 64 → Nat → SepProp) (p rcBuf : BitVec 64)
    (rcCap : Nat) (rc : ProtoChainData)
    (hp24 : p.toNat + 24 ≤ 2 ^ 64) (hle : 1 ≤ rcCap) (hc63 : rcCap < 2 ^ 63)
    (hc104 : 104 * rcCap < 2 ^ 63) (hne : rcBuf ≠ 0#64) (hal : rcBuf.toNat % 8 = 0)
    (hbnd : rcBuf.toNat + 104 * rcCap ≤ 2 ^ 64) :
    (ptsToU64 p .full (BitVec.ofNat 64 rcCap) ∗ ptsToU64 (p + 8#64) .full rcBuf ∗
      ptsToU64 (p + 16#64) .full 1#64 ∗ ProtoChainOwn block rcBuf .full rc ∗
      ptsToUninit (rcBuf + 104#64) (104 * (rcCap - 1)) ∗ block rcBuf (104 * rcCap)) ⊢
    VecProtoChainOwn block p .full [rc] := by
  have hcn : rcCap ≠ 0 := by omega
  dsimp only [VecProtoChainOwn]
  refine Entails.trans ?_ (sepExists_intro _ rcCap)
  refine Entails.trans ?_ (sepExists_intro _ rcBuf)
  rw [pure_eq_emp ⟨hp24, hle, hc63, hc104, hne, hal, hbnd⟩, emp_sepConj]
  simp only [hcn, List.length_singleton, ↓reduceIte, ProtoChainSliceOwn, sepConj_emp,
    Nat.mul_one]
  sep_perm

theorem pack_cloned_rc_104 (block : BitVec 64 → Nat → SepProp) (rcOut : BitVec 64)
    (rc : ProtoChainData) {rcBs : List (BitVec 8)} (hrcBs : rcBs.length = 104) :
    (ptsTo rcOut .full
        (leBytes128 (word128OfBytesLE (rcBs.take 96) 0) ++
          leBytes128 (word128OfBytesLE ((rcBs.take 96).drop 0x10) 0)) ∗
      ptsTo (rcOut + 0x20#64) .full (leBytes128 (word128OfBytesLE ((rcBs.take 96).drop 0x20) 0)) ∗
      ptsTo (rcOut + 0x30#64) .full
        (leBytes128 (word128OfBytesLE ((rcBs.take 96).drop 0x30) 0) ++
          leBytes128 (word128OfBytesLE ((rcBs.take 96).drop 0x40) 0)) ∗
      ptsTo (rcOut + 0x50#64) .full (leBytes128 (word128OfBytesLE ((rcBs.take 96).drop 0x50) 0)) ∗
      ptsTo (rcOut + 0x60#64) .full (leBytes64 (word64OfBytesLE (rcBs.drop 0x60) 0)) ∗
      (ptsTo rcOut .full rcBs -∗ ProtoChainOwn block rcOut .full rc)) ⊢
    ProtoChainOwn block rcOut .full rc := by
  have hp := (ptsTo_eq_words104 rcOut hrcBs).symm
  dsimp only [Words104At, Words96At, ptsToU128, ptsToU64] at hp
  have h0 := ptsToU128_pair_eq rcOut
    (word128OfBytesLE (rcBs.take 96) 0) (word128OfBytesLE ((rcBs.take 96).drop 0x10) 0)
  have h48 := ptsToU128_pair_eq (rcOut + 0x30#64)
    (word128OfBytesLE ((rcBs.take 96).drop 0x30) 0) (word128OfBytesLE ((rcBs.take 96).drop 0x40) 0)
  dsimp only [ptsToU128] at h0 h48; simp only [BitVec.add_assoc, BitVec.reduceAdd] at h0 h48
  have hp' : (ptsTo rcOut .full
      (leBytes128 (word128OfBytesLE (rcBs.take 96) 0) ++
        leBytes128 (word128OfBytesLE ((rcBs.take 96).drop 0x10) 0)) ∗
      ptsTo (rcOut + 0x20#64) .full (leBytes128 (word128OfBytesLE ((rcBs.take 96).drop 0x20) 0)) ∗
      ptsTo (rcOut + 0x30#64) .full
        (leBytes128 (word128OfBytesLE ((rcBs.take 96).drop 0x30) 0) ++
          leBytes128 (word128OfBytesLE ((rcBs.take 96).drop 0x40) 0)) ∗
      ptsTo (rcOut + 0x50#64) .full (leBytes128 (word128OfBytesLE ((rcBs.take 96).drop 0x50) 0)) ∗
      ptsTo (rcOut + 0x60#64) .full (leBytes64 (word64OfBytesLE (rcBs.drop 0x60) 0))) ⊢
      ptsTo rcOut .full rcBs := by
    rw [← h0, ← h48, ← hp]; sep_perm
  exact Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ hp') (sepImp_mp_swap _ _))

theorem sc_wand_split_104 (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (sc : ProtoChainData) {scBs : List (BitVec 8)} (hscBs : scBs.length = 104) :
    (ptsTo p .full scBs -∗ ProtoChainOwn block p .full sc) ⊢
      ((ptsToU64 p .full (word64OfBytesLE scBs 0) ∗ Words96At (p + 8#64) (scBs.drop 8)) -∗
        ProtoChainOwn block p .full sc) := by
  refine sepImp_intro ?_
  have hw96 := (ptsTo_eq_words96 (p + 8#64) (bs := scBs.drop 8) (by simp [hscBs])).symm
  have hsp8 := (split_ptsTo_word64 p (bs := scBs) (n := 96) (by omega)).symm
  refine Entails.trans (by sep_perm)
    (Entails.trans (sepConj_mono_left _ (Entails.of_eq hw96))
      (Entails.trans (by sep_perm)
        (Entails.trans (sepConj_mono_left _ (Entails.of_eq hsp8)) (sepImp_mp_swap _ _))))

theorem pack_cloned_ss_promoted {block : BitVec 64 → Nat → SepProp}
    {base o1 o2 o3 oAlice oPq rcOut oPpk oPkp : BitVec 64}
    {scBs ppkPadOpt padPpkDst padPkpDst : List (BitVec 8)}
    {sd : ProtoSessionData} {sc rc : ProtoChainData}
    {ppk : ProtoPendingPreKeyData} {pkp : ProtoPendingKyberData}
    (hbnd : base.toNat + 344 ≤ 2 ^ 64)
    (hpPpkDst : padPpkDst.length = 4) (hpPkpDst : padPkpDst.length = 4)
    (hsc_eq : sd.senderChain = some sc) (hrc_eq : sd.receiverChains = [rc])
    (hppk_eq : sd.pendingPreKey = some ppk) (hpkp_eq : sd.pendingKyberPreKey = some pkp)
    (hppk0 : ppk.baseKey.length ≠ 0) (hppk63 : ppk.baseKey.length < 2 ^ 63)
    (hoPpk_ne : oPpk ≠ 0#64) (hoPpk_bnd : oPpk.toNat + ppk.baseKey.length ≤ 2 ^ 64)
    (hppkPadO : Option.elim ppk.preKeyId (ppkPadOpt.length = 4) (fun _ => True))
    (hpkp0 : pkp.ciphertext.length ≠ 0) (hpkp63 : pkp.ciphertext.length < 2 ^ 63)
    (hoPkp_ne : oPkp ≠ 0#64) (hoPkp_bnd : oPkp.toNat + pkp.ciphertext.length ≤ 2 ^ 64)
    (hrcOut_ne : rcOut ≠ 0#64) (hrcOut_al : rcOut.toNat % 8 = 0)
    (hrcOut_bnd : rcOut.toNat + 104 ≤ 2 ^ 64) :
    ptsToU64 base .full (BitVec.ofNat 64 sd.localIdentityPublic.length) ∗
    ptsToU64 (base + 0x08#64) .full o1 ∗
    ptsToU64 (base + 0x10#64) .full (BitVec.ofNat 64 sd.localIdentityPublic.length) ∗
    ptsToU64 (base + 0x18#64) .full (BitVec.ofNat 64 sd.remoteIdentityPublic.length) ∗
    ptsToU64 (base + 0x20#64) .full o2 ∗
    ptsToU64 (base + 0x28#64) .full (BitVec.ofNat 64 sd.remoteIdentityPublic.length) ∗
    ptsToU64 (base + 0x30#64) .full (BitVec.ofNat 64 sd.rootKey.length) ∗
    ptsToU64 (base + 0x38#64) .full o3 ∗
    ptsToU64 (base + 0x40#64) .full (BitVec.ofNat 64 sd.rootKey.length) ∗
    ptsToU64 (base + 0x48#64) .full 1#64 ∗
    ptsToU64 (base + 0x50#64) .full rcOut ∗
    ptsToU64 (base + 0x58#64) .full 1#64 ∗
    ptsToU64 (base + 0x60#64) .full (BitVec.ofNat 64 sd.aliceBaseKey.length) ∗
    ptsToU64 (base + 0x68#64) .full oAlice ∗
    ptsToU64 (base + 0x70#64) .full (BitVec.ofNat 64 sd.aliceBaseKey.length) ∗
    ptsToU64 (base + 0x78#64) .full (BitVec.ofNat 64 sd.pqRatchetState.length) ∗
    ptsToU64 (base + 0x80#64) .full oPq ∗
    ptsToU64 (base + 0x88#64) .full (BitVec.ofNat 64 sd.pqRatchetState.length) ∗
    ptsToU64 (base + 0x90#64) .full (word64OfBytesLE scBs 0) ∗
    Words96At (base + 0x98#64) (scBs.drop 8) ∗
    ptsToU64 (base + 0xf8#64) .full (BitVec.ofNat 64 ppk.baseKey.length) ∗
    ptsToU64 (base + 0x100#64) .full oPpk ∗
    ptsToU64 (base + 0x108#64) .full (BitVec.ofNat 64 ppk.baseKey.length) ∗
    ptsToU32 (base + 0x110#64) .full (word32OfBytesLE (ppkIdBytes ppk.preKeyId ppkPadOpt) 0) ∗
    ptsToU32 (base + 0x114#64) .full (word32OfBytesLE ((ppkIdBytes ppk.preKeyId ppkPadOpt).drop 4) 0) ∗
    ptsToU64 (base + 0x118#64) .full ppk.timestamp ∗
    ptsToU32 (base + 0x120#64) .full ppk.signedPreKeyId ∗
    ptsTo (base + 0x124#64) .full padPpkDst ∗
    ptsToU64 (base + 0x128#64) .full (BitVec.ofNat 64 pkp.ciphertext.length) ∗
    ptsToU64 (base + 0x130#64) .full oPkp ∗
    ptsToU64 (base + 0x138#64) .full (BitVec.ofNat 64 pkp.ciphertext.length) ∗
    ptsToU32 (base + 0x140#64) .full pkp.preKeyId ∗
    ptsTo (base + 0x144#64) .full padPkpDst ∗
    ptsToU32 (base + 0x148#64) .full sd.sessionVersion ∗
    ptsToU32 (base + 0x14c#64) .full sd.previousCounter ∗
    ptsToU64 (base + 0x150#64) .full (regIdWord sd) ∗
    ClonedVecParts block o1 sd.localIdentityPublic ∗
    ClonedVecParts block o2 sd.remoteIdentityPublic ∗
    ClonedVecParts block o3 sd.rootKey ∗
    ClonedVecParts block oAlice sd.aliceBaseKey ∗
    ClonedVecParts block oPq sd.pqRatchetState ∗
    ((ptsToU64 (base + 0x90#64) .full (word64OfBytesLE scBs 0) ∗
      Words96At (base + 0x98#64) (scBs.drop 8)) -∗
      ProtoChainOwn block (base + 0x90#64) .full sc) ∗
    ProtoChainOwn block rcOut .full rc ∗ block rcOut 104 ∗
    ptsTo oPpk .full ppk.baseKey ∗ block oPpk ppk.baseKey.length ∗
    ptsTo oPkp .full pkp.ciphertext ∗ block oPkp pkp.ciphertext.length ⊢
    SessionStructureOwn block base .full sd := by
  have hrcOut_wand :
      (ProtoChainOwn block rcOut .full rc ∗ block rcOut 104) ⊢
      ((ptsToU64 (base + 0x48#64) .full 1#64 ∗ ptsToU64 (base + 0x50#64) .full rcOut ∗
        ptsToU64 (base + 0x58#64) .full 1#64) -∗
        VecProtoChainOwn block (base + 0x48#64) .full [rc]) := by
    refine sepImp_intro ?_; dsimp only [VecProtoChainOwn, List.length_singleton]
    refine Entails.trans ?_ (sepExists_intro _ 1); refine Entails.trans ?_ (sepExists_intro _ rcOut)
    rw [pure_eq_emp ⟨by bv_omega, Nat.le_refl _, by decide, by decide, hrcOut_ne, hrcOut_al, hrcOut_bnd⟩,
      emp_sepConj]
    simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte, ProtoChainSliceOwn, Nat.sub_self,
      Nat.mul_zero, Nat.mul_one, AtomSep.ptsToUninit_zero, emp_sepConj, sepConj_emp,
      BitVec.add_assoc, BitVec.reduceAdd]
    sep_perm
  have hppk_parts :
      (ptsTo oPpk .full ppk.baseKey ∗ block oPpk ppk.baseKey.length) ⊢
      ClonedOptPpkParts block (BitVec.ofNat 64 ppk.baseKey.length) oPpk ppk.timestamp
        (word32OfBytesLE (ppkIdBytes ppk.preKeyId ppkPadOpt) 0)
        (word32OfBytesLE ((ppkIdBytes ppk.preKeyId ppkPadOpt).drop 4) 0)
        ppk.signedPreKeyId sd.pendingPreKey := by
    rw [hppk_eq]; dsimp only [ClonedOptPpkParts]
    refine Entails.trans ?_ (sepExists_intro _ ppkPadOpt)
    have hpo : match ppk.preKeyId with | none => ppkPadOpt.length = 4 | some _ => True := by
      cases hpk : ppk.preKeyId
      · simpa [hpk] using hppkPadO
      · trivial
    rw [pure_eq_emp ⟨hpo, rfl, rfl, rfl, rfl, rfl⟩, emp_sepConj]
    exact clonedVecParts_nonempty hppk0 hppk63 hoPpk_ne hoPpk_bnd
  have hpkp_parts :
      (ptsTo oPkp .full pkp.ciphertext ∗ block oPkp pkp.ciphertext.length) ⊢
      ClonedOptPkpParts block (BitVec.ofNat 64 pkp.ciphertext.length) oPkp pkp.preKeyId
        sd.pendingKyberPreKey := by
    rw [hpkp_eq]; dsimp only [ClonedOptPkpParts]
    rw [pure_eq_emp ⟨rfl, rfl⟩, emp_sepConj]
    exact clonedVecParts_nonempty hpkp0 hpkp63 hoPkp_ne hoPkp_bnd
  have hpack := pack_cloned_ss (block := block) (base := base) (o1 := o1) (o2 := o2) (o3 := o3)
    (oAlice := oAlice) (oPq := oPq) (scW0 := word64OfBytesLE scBs 0) (rcOut := rcOut)
    (ppkWCap := BitVec.ofNat 64 ppk.baseKey.length) (ppkWBuf := oPpk) (ppkWTs := ppk.timestamp)
    (pkpWCap := BitVec.ofNat 64 pkp.ciphertext.length) (pkpWBuf := oPkp)
    (ppkWOpt0 := word32OfBytesLE (ppkIdBytes ppk.preKeyId ppkPadOpt) 0)
    (ppkWOpt1 := word32OfBytesLE ((ppkIdBytes ppk.preKeyId ppkPadOpt).drop 4) 0)
    (ppkWSpk := ppk.signedPreKeyId) (pkpWId := pkp.preKeyId)
    (scTail96 := scBs.drop 8) (padPpkDst := padPpkDst) (padPkpDst := padPkpDst) (sd := sd)
    hbnd hpPpkDst hpPkpDst
  rw [hsc_eq, hrc_eq] at hpack; dsimp only [OptProtoChainOwn, List.length_singleton] at hpack
  sep_rw [hrcOut_wand, hppk_parts, hpkp_parts]
  exact Entails.trans (by sep_perm) hpack

theorem promoted_clone_costs {sd : ProtoSessionData} {sc rc : ProtoChainData}
    {ppk : ProtoPendingPreKeyData} {pkp : ProtoPendingKyberData}
    (h10 : sd.localIdentityPublic.length ≠ 0) (h20 : sd.remoteIdentityPublic.length ≠ 0)
    (h30 : sd.rootKey.length ≠ 0) (h50 : sd.aliceBaseKey.length ≠ 0)
    (h60 : sd.pqRatchetState.length ≠ 0) (hppk0 : ppk.baseKey.length ≠ 0)
    (hpkp0 : pkp.ciphertext.length ≠ 0)
    (hsc : sd.senderChain = some sc) (hrc : sd.receiverChains = [rc])
    (hppk : sd.pendingPreKey = some ppk) (hpkp : sd.pendingKyberPreKey = some pkp) :
    amortizedSessionClonePhysCost sd =
      mallocPhysCost sd.localIdentityPublic.length +
      mallocPhysCost sd.remoteIdentityPublic.length +
      mallocPhysCost sd.rootKey.length +
      amortizedProtoChainClonePhys sc +
      (mallocPhysCost 104 + amortizedProtoChainClonePhys rc) +
      mallocPhysCost ppk.baseKey.length +
      mallocPhysCost pkp.ciphertext.length +
      mallocPhysCost sd.aliceBaseKey.length +
      mallocPhysCost sd.pqRatchetState.length ∧
    amortizedSessionCloneSlotsCost sd =
      mallocSlotsCost sd.localIdentityPublic.length +
      mallocSlotsCost sd.remoteIdentityPublic.length +
      mallocSlotsCost sd.rootKey.length +
      amortizedProtoChainCloneSlots sc +
      (mallocSlotsCost 104 + amortizedProtoChainCloneSlots rc) +
      mallocSlotsCost ppk.baseKey.length +
      mallocSlotsCost pkp.ciphertext.length +
      mallocSlotsCost sd.aliceBaseKey.length +
      mallocSlotsCost sd.pqRatchetState.length := by
  constructor
  · unfold amortizedSessionClonePhysCost amortizedOptChainClonePhys amortizedVecChainClonePhys
      optPendingPreKeyClonePhysCost optPendingKyberClonePhysCost
    rw [hsc, hrc, hppk, hpkp]
    simp only [vecU8ClonePhysCost, amortizedChainSliceClonePhys, List.length_singleton,
      h10, h20, h30, h50, h60, hppk0, hpkp0, Nat.one_ne_zero, ↓reduceIte, Nat.mul_one, Nat.add_zero]
  · unfold amortizedSessionCloneSlotsCost amortizedOptChainCloneSlots amortizedVecChainCloneSlots
      optPendingPreKeyCloneSlotsCost optPendingKyberCloneSlotsCost
    rw [hsc, hrc, hppk, hpkp]
    simp only [vecU8CloneSlotsCost, amortizedChainSliceCloneSlots, List.length_singleton,
      h10, h20, h30, h50, h60, hppk0, hpkp0, Nat.one_ne_zero, ↓reduceIte, Nat.mul_one, Nat.add_zero]

theorem mdp_ver_eq_elim {v : BitVec 32} {mv : BitVec 8}
    (hver : (if v == 0#32 then 2#32 else v) = mv.zeroExtend 32)
    (hne : (BitVec.truncate 32
      (if (v == BitVec.truncate 32 0#64) = true then BitVec.zeroExtend 64 (BitVec.truncate 32 2#64)
       else BitVec.zeroExtend 64 v) != mv.zeroExtend 32) = true) : False := by
  simp only [bne_iff_ne, ne_eq] at hne
  apply hne
  by_cases hv0 : v = 0#32 <;> simp [hv0] at hver ⊢ <;> exact hver

/-! ## 4. Non-Empty `Vec<u8>` Clone Tactic & Promoted Budget Lemma -/

/-- Steps a non-empty `Vec<u8>::clone` (`cbz -> midSteps -> rust_no_alloc_shim -> alloc -> cbz -> memcpy`)
inside a `SynOpkPool` sub-atom window. -/
macro "promoted_clone_vec " parentId:term:arg subAtom:term:arg startOff:term:arg
    preSteps:num midSteps:num copySteps:num
    hplR:term:arg hrt:term:arg hpool:term:arg hmem_ok:term:arg
    bs:term:arg srcBuf:term:arg hne0:term:arg hmax:term:arg hbndSrc:term:arg
    paCur:term:arg saCur:term:arg
    outPtr:ident houtNe:ident houtBnd:ident hcsS:ident hcsA:ident hcsM:ident : tactic =>
  `(tactic| (
    sym_steps $preSteps; sym_branch hcbz_v
    · exact False.elim ($hne0 ((ofNat64_eq_zero_iff (by omega)).mp hcbz_v))
    sym_steps $midSteps
    sym_call (liftSubSymOk $parentId $subAtom $startOff (rust_no_alloc_shim_in_runtime_ctx $hplR $hrt))
    have $hcsS:ident := ‹CalleeSavedPreserved _ _›
    sym_steps 2
    obtain ⟨_, _, _, _, _, _⟩ := alloc_u8_pure (n := ($bs).length) (pa := $paCur) (sa := $saCur)
      (by omega) $hmax (by omega) (by omega)
    sym_call (liftSubSymOk $parentId $subAtom $startOff (($hpool).alloc_std_ok $paCur $saCur))
    have $hcsA:ident := ‹CalleeSavedPreserved _ _›
    sym_bind_regs rA_v; let $outPtr:ident := rA_v.x0
    rw [ofNat64_toNat (by omega)]
    refine reaches_strip_alloc_pure (o := $outPtr) (n := ($bs).length)
      (by sep_frame; exact Entails.rfl) fun $houtNe:ident _ $houtBnd:ident => ?_
    sym_branch hcbz_o
    · exact False.elim ($houtNe (by simpa using hcbz_o))
    sym_steps $copySteps
    obtain ⟨_, _, _⟩ := memcpy_u8_pure (n := ($bs).length) (dst := $outPtr) (src := $srcBuf)
      $hmax $houtBnd $hbndSrc
    sym_call (liftSubSymOk $parentId $subAtom $startOff ($hmem_ok .full $bs))
    have $hcsM:ident := ‹CalleeSavedPreserved _ _›))

/-- Total physical-memory & slot-cost upper bound covering both `Synthetic/Bug06` and
`Synthetic/Bug07` promoted-session `message_decrypt_prekey` closures. -/
theorem mdp_promoted_budgets {sd : ProtoSessionData} {ctLen serLen : Nat}
    (hct_le : ctLen ≤ serLen + 4096)
    (hclone_p : amortizedSessionClonePhysCost sd ≤ 33554432)
    (hclone_s : amortizedSessionCloneSlotsCost sd ≤ 16384) :
    (mallocPhysCost 24 + cliStoresSpqrOps.sessPollPhys + mallocPhysCost 32 + cliStoresSpqrOps.pollPhys) +
    (mallocPhysCost 33 + synOpkProtocolOps.callPhys + SMALL_POOL_ENTRY_PHYS +
      amortizedSessionClonePhysCost sd) +
    tryDecryptPhysCost synOpkProtocolOps ctLen +
    (synOpkProtocolOps.callPhys + mallocPhysCost 17 + mallocPhysCost 32 +
      cliStoresSpqrOps.pollPhys + mallocPhysCost 32 + cliStoresSpqrOps.sessPollPhys) ≤
      handshakeDecPrekeyPhys synOpkProtocolOps cliStoresSpqrOps serLen ∧
    (mallocSlotsCost 24 + cliStoresSpqrOps.sessPollSlots + mallocSlotsCost 32 + cliStoresSpqrOps.pollSlots) +
    (mallocSlotsCost 33 + synOpkProtocolOps.callSlots + SMALL_POOL_ENTRY_SLOTS +
      amortizedSessionCloneSlotsCost sd) +
    tryDecryptSlotsCost synOpkProtocolOps ctLen +
    (synOpkProtocolOps.callSlots + mallocSlotsCost 17 + mallocSlotsCost 32 +
      cliStoresSpqrOps.pollSlots + mallocSlotsCost 32 + cliStoresSpqrOps.sessPollSlots) ≤
      handshakeDecPrekeySlots synOpkProtocolOps cliStoresSpqrOps serLen := by
  constructor
  · unfold handshakeDecPrekeyPhys
    obtain ⟨_, _, hm24, hm32, hm33⟩ := mdp_small_malloc_phys
    have hm17 := mallocPhysCost_le_linear 17
    have htd_p := tryDecryptPhysCost_le_linear synOpkProtocolOps ctLen
    have hsp_p : SMALL_POOL_ENTRY_PHYS = 295168 := rfl
    omega
  · unfold handshakeDecPrekeySlots
    have hm17 := mallocSlotsCost_le_const 17
    have hm24 := mallocSlotsCost_le_const 24
    have hm32 := mallocSlotsCost_le_const 32
    have hm33 := mallocSlotsCost_le_const 33
    have htd_s := tryDecryptSlotsCost_le_const synOpkProtocolOps ctLen
    have hsp_s : SMALL_POOL_ENTRY_SLOTS = 112 := rfl
    omega

end BugInjection.Proofs.Computational.SynOpk.PromotedMdpKit
