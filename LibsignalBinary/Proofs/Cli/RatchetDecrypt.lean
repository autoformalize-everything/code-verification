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
public import LibsignalBinary.Proofs.Cli.HrmSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetTryDecrypt0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetDecrypt1 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Common.AtomSepHoareBase
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Cli.Coins
import LibsignalBinary.Proofs.Cli.ExtDepsTypes
import LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout
import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs
import LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom
import LibsignalBinary.Proofs.Cli.SmallClonePool1
import LibsignalBinary.Proofs.Cli.RatchetClone0
import LibsignalBinary.Proofs.Cli.RatchetEncrypt1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt2
import LibsignalBinary.Proofs.Cli.RatchetEncrypt3
import LibsignalBinary.Proofs.Cli.RatchetEncrypt4
import LibsignalBinary.Proofs.Cli.RatchetDecrypt3a
import LibsignalBinary.Proofs.Cli.RatchetDecrypt3
import LibsignalBinary.Proofs.Cli.RatchetDecrypt4a
import GeneratedLean.CliAtoms

/-!
# `libsignal_cli_ratchet::decrypt_signal` End-to-End Proof (`Cli.RatchetDecrypt`)

Proves `ratchet_decrypt_signal_of_try_ok` establishing `HrmSpecs.ratchetDecryptSignalSpec`
over `decryptSignalAtom` (`ratchetDecryptSignalSym`) for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048

public section

namespace LibsignalBinary.Proofs.Cli.RatchetDecrypt

open Arm64
open Arm64.Process (ProcessOutcome)
open LibsignalBinary.Proofs.Runtime.Defs (openatCap)
open AtomSep (AbiCallOk CalleeSavedPreserved Dfrac Entails MachineRegs Reaches SepPersistent
  SepProp StackBelow emp emp_sepConj fdCredit fsEntries ptsTo ptsToU128 ptsToU32 ptsToU64 ptsToU8
  ptsToUninit ptsTo_append pure_sepConj_elim_left regsOwn sepConj_assoc
  sepConj_emp sepConj_mono_left sepConj_mono_right sepExists_elim sepExists_intro sepImp_intro)
open AtomSep.ObjLink (LinkPlacement)
open CryptoGames.LibsignalSession (ShaCompress SignalMessage)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open LibsignalBinary.Proofs.Common.AtomSepHoareBase (UninitSegments listNatSum ptsToUninit_eq_segments)
open LibsignalBinary.Proofs.Protocol.DefsLayout (OptSessionStructureOwn ProtocolAddressOwn
  RustVecU8Own RustVecU8SliceOwn RustVecVecU8Own SessionRecordRawOwn SessionStructureOwn
  SignalMessageOwn SignalProtocolErrorAnyOwn resultOkNeg2Word vecNoneNicheWord)
open LibsignalBinary.Proofs.Cli.Coins (CoinsState)
open LibsignalBinary.Proofs.Cli.HrmSpecs (CliHrmModelOps DirChanges HrmEval
  ratchetDecryptSignalSpec)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliRatchetDecryptLoadedCtx CliHrmPlacement
  ratchetDecryptSignalSym)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (CliAddressOwn CliAddressRef DirOwn
  PollReadyVecResultOwn addressTextBytes CliHwStorageInv)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliExtProtocol CliProtocolModelOps)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (BoxedFuture24AddrOwn DirValidRead
  DynFutureVtableLoaded LoadSessionPollResultOwn dirGetOpt evalLoadSession identitiesDirBytes
  identityStoreVtAtom loadSessionFutVtAtom sessionStoreVtAtom sessionsDirBytes)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs (boxed24AddrTraitSpec
  boxed24AddrTraitSpec_frameX16 boxed24AddrTraitSpec_frameX30 loadSessionPollSpec
  loadSessionSpec)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliExtStoresSpqr CliStoresSpqrOps)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (shiftAtomPl
  shiftAtomPl_atomAddr_ne shiftAtomPl_atomAddr_self)
open LibsignalBinary.Proofs.Cli.SmallClonePool1 (POOL_PHYS_POT_MAX POOL_PHYS_RESERVE
  POOL_SLOTS_RESERVE POOL_SLOTS_WARMUP SMALL_POOL_ENTRY_PHYS SMALL_POOL_ENTRY_SLOTS)
open LibsignalBinary.Proofs.Cli.RatchetDefs (decryptSignalAtom mallocPhysCost_le_linear
  mallocSlotsCost_le_const ratchetDecSignalDom ratchetDecSignalEval ratchetPhys ratchetSlots
  ratchetStack tryDecryptWithStateAtom)
open LibsignalBinary.Proofs.Cli.RatchetClone0 (ite_true_of max_malloc_req_lt_pow63 pure_eq_emp
  reaches_pure_4th)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (IsVecCapWord reaches_blr_call
  relocHead_sessionStructure relocHead_speAny split_ptsTo_word64)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt2 (reaches_forget_ptsTo_len reaches_forget_u64
  reaches_forget_u8)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt3 (reaches_apply_sub readSlice_zero_leBytes128_pair
  word128OfBytesLE_leBytes128_pair_0 word128OfBytesLE_leBytes128_pair_16)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt4 (cliAddressOwn_as_ref reaches_clean_ctx
  reaches_pers_extract)
open LibsignalBinary.Proofs.Cli.RatchetTryDecrypt0 (tryDecryptPhysCost tryDecryptSlotsCost
  tryDecryptStackNeed tryDecryptWithStateSpec)
open LibsignalBinary.Proofs.Cli.RatchetDecrypt1 (DecArgSlots DecSavedRegs DecWakerCtx
  RatchetSmallPool SimdV10To15Eq readSlice16_leBytes64_pair
  reaches_exit_decSub reaches_with_decSub sepImp_mp_swap simdV10To15Eq_refl simdV10To15Eq_step
  simdV10To15Eq_upd split_ptsTo_word32 word64_leBytes64_pair_0 word64_leBytes64_pair_8)
open LibsignalBinary.Proofs.Cli.RatchetDecrypt3a (DecExitPost Words36At decSub_ret_eq
  dec_exit_at_2344 dec_ubfm_lsr8_word32 evalBfiW32 evalBfiW32_ubfm_lsr8 ptsTo_40_eq_u32_words36
  ptsTo_eq_words36 reaches_forget_words36 vt_slot_load_session)
open LibsignalBinary.Proofs.Cli.RatchetDecrypt3 (decArgSlots_u64)
open LibsignalBinary.Proofs.Cli.RatchetDecrypt4a (DecSignalPost decSignalPost_err decWin0000Atom
  decWin0000Atom_ok dec_load_copy_and_drop_from_0090 dec_loaded_some_from_013c
  dec_session_not_found_at_0298 ratchetDecAfterTryEval ratchetDecLoadedEval
  split_u64_zero_u32_pair)
open LibsignalBinary.Generated.Cli (cst8Atom lanon_003f00a79e91920624d59726495b7b90_51Atom
  lanon_0e93aae8a0e82aa84a1b3de7af9ca450_8Atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_8AtomId)

attribute [local simp]
  readSlice_zero_leBytes128_pair word128OfBytesLE_leBytes128_pair_0 word128OfBytesLE_leBytes128_pair_16
  readSlice16_leBytes64_pair word64_leBytes64_pair_0 word64_leBytes64_pair_8
  boxed24AddrTraitSpec_frameX16 boxed24AddrTraitSpec_frameX30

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

section
attribute [local irreducible] DecHighUninit RustVecU8Own SessionStructureOwn
  SignalMessageOwn ProtocolAddressOwn CliAddressOwn CliAddressRef DirOwn CoinsState
  CliHwStorageInv SignalProtocolErrorAnyOwn PollReadyVecResultOwn DecSignalPost

set_option maxHeartbeats 400000 in
private theorem dec_prologue_to_0090 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps} {abortPre : SepProp}
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    {rb0 : MachineRegs} {rem physAvail slotsAvail : Nat}
    {sretPtr smPtr remotePtr localPtr sessPtr idPtr : BitVec 64}
    {dqR dqFs : Dfrac} {entries : FsPath → Option FsEntry}
    {rName : List (BitVec 8)} {rDev : BitVec 8} {chSess : DirChanges}
    {Frame : SepProp} {post : BitVec 64 → SepProp}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliRatchetDecryptLoadedCtx pl)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3856 ≤ rb0.sp.toNat)
    (hrem : max (32 + m.mallocStackNeed) sops.pollStack ≤ rem) (hrName_le : rName.length ≤ 8180)
    (hdvr_sess : DirValidRead entries sessionsDirBytes chSess (addressTextBytes rName rDev))
    (hdeser_sess : ∀ bs, dirGetOpt entries sessionsDirBytes chSess (addressTextBytes rName rDev) = some bs → bs ≠ [] → sops.sessDeserBounded bs)
    (hpa : mallocPhysCost 24 + sops.sessPollPhys ≤ physAvail) (hsa : mallocSlotsCost 24 + sops.sessPollSlots ≤ slotsAvail)
    (hk : ∀ (futPtr : BitVec 64) (rOut : MachineRegs) (paL saL : Nat),
      physAvail - mallocPhysCost 24 - sops.sessPollPhys ≤ paL → slotsAvail - mallocSlotsCost 24 - sops.sessPollSlots ≤ saL →
      rOut.sp = rb0.sp - 3856#64 → rOut.x19 = (rb0.sp - 3856#64) + 0x610#64 → rOut.x27 = sretPtr → SimdV10To15Eq rb0 rOut →
      let spF := rb0.sp - 3856#64
      Reaches onExit (pl.atomAddr decryptSignalAtom.id + 0x0090#64)
        (ctx ∗ regsOwn rOut ∗ StackBelow spF rem ∗ ptsToUninit spF 0xc0 ∗
          DecArgSlots spF pl smPtr remotePtr localPtr sessPtr idPtr ∗ ptsToUninit (spF + 0x140#64) 0x1b0 ∗
          ptsToU64 (spF + 0x2f0#64) .full futPtr ∗ ptsToU64 (spF + 0x2f8#64) .full (pl.atomAddr loadSessionFutVtAtom.id) ∗
          DecWakerCtx spF pl ∗ ptsToUninit (spF + 0x318#64) 8 ∗ ptsToUninit (spF + 0x320#64) 0x2f0 ∗
          LoadSessionPollResultOwn m.Block (spF + 0x610#64) (evalLoadSession sops.sessDec entries chSess rName rDev) ∗
          DecHighUninit spF ∗ DecSavedRegs (spF + 0xea0#64) rb0 ∗
          BoxedFuture24AddrOwn m.Block futPtr sessPtr remotePtr 1#8 ∗
          DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
          CliAddressRef m.Block remotePtr dqR rName rDev ∗
          (CliAddressRef m.Block remotePtr dqR rName rDev -∗ CliAddressOwn m.Block remotePtr dqR rName rDev) ∗
          openatCap ∗ fsEntries dqFs entries ∗ m.Heap paL saL ∗ Frame) post) :
    Reaches onExit (pl.atomAddr decryptSignalAtom.id)
      (ctx ∗ regsOwn { rb0 with
          x0 := smPtr, x1 := remotePtr, x2 := localPtr, x3 := sessPtr,
          x4 := pl.atomAddr sessionStoreVtAtom.id, x5 := idPtr, x6 := pl.atomAddr identityStoreVtAtom.id, x8 := sretPtr } ∗
        StackBelow rb0.sp (3856 + rem) ∗ CliAddressOwn m.Block remotePtr dqR rName rDev ∗
        DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
        openatCap ∗ fsEntries dqFs entries ∗ m.Heap physAvail slotsAvail ∗ Frame) post := by
  let spF := rb0.sp - 3856#64
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have _ := hrem
  sym_stack_alloc 3856
  refine reaches_apply_sub (Entails.of_eq (dec_stack_init_split rb0 spF rfl hf_le)) (by dsimp only [spF]; sep_frame; exact Entails.rfl) ?_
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
    (hs.load_session_ok sessPtr remotePtr physAvail slotsAvail) hspF_al
    (by dsimp only [rCallL]; exact decSub_ret_eq pl decWin0000Atom 0x0000 0x0074 0x0074)
    (by dsimp only [loadSessionSpec, boxed24AddrTraitSpec]; omega)
    (by dsimp only [loadSessionSpec, boxed24AddrTraitSpec]
        rw [show rCallL.sp = spF from rfl, pure_eq_emp ⟨rfl, rfl, by omega, by omega⟩, emp_sepConj]; sep_frame; exact Entails.rfl)
    fun rRetL1 hcsL1 => ?_
  rw [show rCallL.sp = spF from rfl]; dsimp only [loadSessionSpec, boxed24AddrTraitSpec]; sym_open_inv as ⟨hvtL⟩
  refine reaches_pers_extract hs.vt_load_session ?_; dsimp only [DynFutureVtableLoaded]; sym_open_inv as ⟨_⟩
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
    (hs.poll_load_session_ok (spF + 0x610#64) rRetL1.x0 sessPtr remotePtr .full dqR dqFs
      entries chSess rName rDev (physAvail - mallocPhysCost 24) (slotsAvail - mallocSlotsCost 24))
    hspF_al (by dsimp only [rPollL]; exact decSub_ret_eq pl decWin0000Atom 0x0000 0x0090 0x0090)
    (by dsimp only [loadSessionPollSpec]; omega)
    (by dsimp only [loadSessionPollSpec]
        rw [show rPollL.sp = spF from rfl, pure_eq_emp ⟨rfl, rfl, hs610_al, hs610_368, hrName_le, hdvr_sess, hdeser_sess, by omega, by omega⟩, emp_sepConj]
        sep_frame; exact Entails.rfl)
    fun rRetL2 hcsL2 => ?_
  rw [show rPollL.sp = spF from rfl]; dsimp only [loadSessionPollSpec]; sym_open_inv as ⟨paL, saL, hpaL, hsaL⟩
  have l2_sp := hcsL2.sp_eq; have l2_19 := hcsL2.x19_eq; have l2_27 := hcsL2.x27_eq
  dsimp only [rPollL, rCallL] at l1_27 l2_sp l2_19 l2_27
  have hs_l2 := simdV10To15Eq_step (simdV10To15Eq_upd (simdV10To15Eq_step (simdV10To15Eq_upd (simdV10To15Eq_refl rb0)) hcsL1)) hcsL2
  exact Reaches.mono_pre (by dsimp only [DecSavedRegs, DecArgSlots, DecWakerCtx, ptsToU64, spF]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm)
    (hk rRetL1.x0 rRetL2 paL saL hpaL hsaL l2_sp l2_19 (l2_27.trans l1_27) hs_l2)

set_option maxHeartbeats 400000 in
/-- End-to-end AAPCS64 contract for `libsignal_cli_ratchet::decrypt_signal`, parameterized by
`try_decrypt_with_state<Coins>` (`tryDecryptWithStateSpec`) and `RatchetSmallPool`. -/
theorem ratchet_decrypt_signal_of_try_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (hpool : RatchetSmallPool onExit pl ctx m)
    (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) (hops : CliHrmModelOps)
    (abortEnv : SepProp) {abortPre : SepProp}
    (sretPtr smPtr remotePtr localPtr sessPtr idPtr nextPtr : BitVec 64)
    (dqSm dqR dqL dqFs dqTape : Dfrac) (entries : FsPath → Option FsEntry)
    (sm : SignalMessage) (smAddrs : Option (List (BitVec 8)))
    (rName : List (BitVec 8)) (rDev : BitVec 8) (lName : List (BitVec 8)) (lDev : BitVec 8)
    (chIdOwn chIdPeers chSess : DirChanges) (tape : List (BitVec 8))
    (physAvail slotsAvail : Nat)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliRatchetDecryptLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hproto : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (habort : ∀ curEntries, abortEnv ∗ fsEntries .full curEntries ⊢ abortPre := by intro curEntries; exact sepExists_intro (fun c => abortEnv ∗ fsEntries .full c) curEntries)
    (htry : ∀ sretP stateP senderP receiverP smP nextP dS dR dSm dTp sd0 sm0 smA mT sT sNm sDv rNm rDv tp pA sA,
      AbiCallOk onExit (pl.atomAddr tryDecryptWithStateAtom.id) ctx
        (tryDecryptWithStateSpec m F K pops abortPre sretP stateP senderP receiverP smP nextP
          dS dR dSm dTp sd0 sm0 smA mT sT sNm sDv rNm rDv tp pA sA))
    (hdom : hops.decSignalDom = ratchetDecSignalDom F K pops sops := by rfl)
    (heval : hops.decSignalEval = ratchetDecSignalEval F K pops sops := by rfl)
    (hphys : ratchetPhys pops sops sm.serialized.length ≤ hops.hrmPhys sm.serialized.length := by omega)
    (hslots : ratchetSlots pops sops sm.serialized.length ≤ hops.hrmSlots sm.serialized.length := by omega)
    (hstack : ratchetStack m.mallocStackNeed m.freeStackNeed pops sops ≤ hops.hrmStack := by omega) :
    AbiCallOk onExit (pl.symAddr ratchetDecryptSignalSym) ctx
      (ratchetDecryptSignalSpec m hops abortEnv
        sretPtr smPtr remotePtr localPtr sessPtr idPtr nextPtr
        dqSm dqR dqL dqFs dqTape entries sm smAddrs rName rDev lName lDev
        chIdOwn chIdPeers chSess tape physAvail slotsAvail) := by
  rw [hpl.sym_decrypt_signal]; apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  dsimp only [ratchetDecryptSignalSpec]; rw [hdom, heval]
  refine reaches_pure_4th fun ⟨hx8, hx0, hx1, hx2, hx3, hx4, hx5, hx6,
    hsret_ne, hsret_al, hsret_48, hsm_ne, hsm_al, hrem_ne, hrem_al,
    hloc_ne, hloc_al, hsess_ne, hsess_al, hid_ne, hid_al, hid_80,
    hsm_addrs, hpanic_fs, hdom_ok, hpa_in, hsa_in⟩ => ?_
  have _ := hsret_ne; have _ := hsess_ne; have _ := hsess_al; have _ := hid_ne; have _ := hid_al
  obtain ⟨hrName_le, hlName_le, hr_sid, hl_sid, hsm_ser8, hsm_ser58, hsm_pq, hsm_ct_max, hsm_ct_ser,
    hdvr_sess, hdvr_id, hch_peers, hch_sess, hdeser_sess, hload_dom⟩ := hdom_ok
  have _ := hlName_le
  apply Reaches.assert_pure (φ := hops.hrmStack ≤ rb0.sp.toNat) (by dsimp only [StackBelow]; sep_frame)
  intro hsp_ge_hrm
  have hstk_base : ratchetStack m.mallocStackNeed m.freeStackNeed pops sops ≤ hops.hrmStack := hstack
  dsimp only [ratchetStack] at hstk_base
  have hf_le : 3856 ≤ rb0.sp.toNat := by omega
  let rem := hops.hrmStack - 3856
  have hrem_eq : hops.hrmStack = 3856 + rem := by omega
  let spF := rb0.sp - 3856#64
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have hf_bnd : spF.toNat + 3856 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hs158_344 : (spF + 0x158#64).toNat + 344 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have _ : (rb0.sp - 0x70#64).toNat % 16 = 0 := by bv_omega
  have hpa_rat : ratchetPhys pops sops sm.serialized.length ≤ physAvail := Nat.le_trans hphys hpa_in
  have hsa_rat : ratchetSlots pops sops sm.serialized.length ≤ slotsAvail := Nat.le_trans hslots hsa_in
  simp only [ratchetPhys, ratchetSlots, show ∀ x y : Nat, x.max y = max x y from fun _ _ => rfl] at hphys hpa_rat hslots hsa_rat
  have hmaxP := Nat.le_max_right (sops.otrPhys sm.serialized.length)
    (pops.consumeMkPhys + pops.spqrRecvPhys + 7 * pops.callPhys + 5500000 + sm.serialized.length)
  have hmaxS := Nat.le_max_right (sops.otrSlots sm.serialized.length)
    (pops.consumeMkSlots + pops.spqrRecvSlots + 7 * pops.callSlots + 320)
  have hpc24 := mallocPhysCost_le_linear 24; have hsc24 := mallocSlotsCost_le_const 24
  have hpc33 := mallocPhysCost_le_linear 33; have hsc33 := mallocSlotsCost_le_const 33
  have hpc32 := mallocPhysCost_le_linear 32; have hsc32 := mallocSlotsCost_le_const 32
  have hpc23 := mallocPhysCost_le_linear 23; have hsc23 := mallocSlotsCost_le_const 23
  have hpc17 := mallocPhysCost_le_linear 17; have hsc17 := mallocSlotsCost_le_const 17
  have hpcCt := mallocPhysCost_le_linear sm.ciphertext.length; have hscCt := mallocSlotsCost_le_const sm.ciphertext.length
  have hpcNm := mallocPhysCost_le_linear rName.length; have hscNm := mallocSlotsCost_le_const rName.length
  let paOrig := physAvail - hops.hrmPhys sm.serialized.length
  let saOrig := slotsAvail - hops.hrmSlots sm.serialized.length
  generalize hres_def : ratchetDecSignalEval F K pops sops entries sm rName rDev lName lDev chIdOwn chIdPeers chSess tape = res
  let Out := DecSignalPost m sretPtr smPtr remotePtr localPtr sessPtr idPtr dqSm dqR dqL dqFs dqTape entries sm smAddrs rName rDev lName lDev paOrig saOrig res
  have hr0_eq : regsOwn rb0 = regsOwn ({ rb0 with
      x0 := smPtr, x1 := remotePtr, x2 := localPtr, x3 := sessPtr,
      x4 := pl.atomAddr sessionStoreVtAtom.id, x5 := idPtr, x6 := pl.atomAddr identityStoreVtAtom.id, x8 := sretPtr }) := by
    congr 1; cases rb0; dsimp only at hx0 hx1 hx2 hx3 hx4 hx5 hx6 hx8 ⊢; rw [hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx8]
  suffices h : Reaches onExit (pl.atomAddr decryptSignalAtom.id)
      (ctx ∗ regsOwn { rb0 with
          x0 := smPtr, x1 := remotePtr, x2 := localPtr, x3 := sessPtr,
          x4 := pl.atomAddr sessionStoreVtAtom.id, x5 := idPtr, x6 := pl.atomAddr identityStoreVtAtom.id, x8 := sretPtr } ∗
        StackBelow rb0.sp (3856 + rem) ∗ ptsToUninit sretPtr 48 ∗
        SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗
        CliAddressOwn m.Block remotePtr dqR rName rDev ∗ CliAddressOwn m.Block localPtr dqL lName lDev ∗
        DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗
        DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
        DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
        CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗ openatCap ∗
        fsEntries dqFs entries ∗ m.Heap physAvail slotsAvail ∗ (if res.isPanic then abortEnv else emp))
      (DecExitPost rb0 rem Out) by
    refine Eq.mp ?_ h; congr 1
    · congr 1; rw [← hr0_eq, ← hrem_eq]
    · funext pc'; dsimp only [DecExitPost, Out, paOrig, saOrig]; rw [show rem + 3856 = hops.hrmStack by omega]; unfold DecSignalPost; rfl
  refine Reaches.mono_pre (by sep_perm)
    (dec_prologue_to_0090 m hs (rb0 := rb0) (rem := rem) (physAvail := physAvail) (slotsAvail := slotsAvail)
      (sretPtr := sretPtr) (smPtr := smPtr) (remotePtr := remotePtr) (localPtr := localPtr)
      (sessPtr := sessPtr) (idPtr := idPtr) (dqR := dqR) (dqFs := dqFs) (entries := entries)
      (rName := rName) (rDev := rDev) (chSess := chSess)
      (Frame := ptsToUninit sretPtr 48 ∗ SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗
        CliAddressOwn m.Block localPtr dqL lName lDev ∗ DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗
        DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
        CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗ (if res.isPanic then abortEnv else emp))
      hpl hctx hsp0 hf_le (by omega) hrName_le hdvr_sess hdeser_sess (by omega) (by omega)
      fun futPtr rRetL2 paL saL hpaL hsaL l2_sp l2_19 l2_27 hs_l2 => ?_)
  dsimp only
  cases hload : evalLoadSession sops.sessDec entries chSess rName rDev with
  | none =>
    have hres_err : res = .err := by rw [← hres_def]; dsimp only [ratchetDecSignalEval]; rw [hload]
    dsimp only [Out]; rw [hres_err]; simp only [show HrmEval.err.isPanic = false from rfl, Bool.false_eq_true, ↓reduceIte, sepConj_emp]
    sep_rw [sepImp_mp_swap (CliAddressRef m.Block remotePtr dqR rName rDev) (CliAddressOwn m.Block remotePtr dqR rName rDev)]
    dsimp only [LoadSessionPollResultOwn]; sym_open_inv as ⟨tail312, _, htl312⟩
    sep_rw [relocHead_speAny m.Block ((spF + 0x610#64) + 8#64) sretPtr hsret_48]; sym_open_inv as ⟨wSpe, bs40, hwSpe, hl40⟩
    have h620_sp : ptsTo (((spF + 0x610#64) + 8#64) + 8#64) .full bs40 =
        (ptsToU32 (spF + 0x620#64) .full (word32OfBytesLE bs40 0) ∗ Words36At (spF + 0x624#64) (bs40.drop 4)) := by
      simpa only [BitVec.add_assoc, BitVec.reduceAdd] using ptsTo_40_eq_u32_words36 (spF + 0x620#64) hl40
    rw [h620_sp]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    refine Reaches.mono_pre (by dsimp only [spF]; sep_perm)
      (dec_load_copy_and_drop_from_0090 m hs (rb0 := rb0) (rb := rRetL2) (spF := spF)
        (futPtr := futPtr) (sessPtr := sessPtr) (remotePtr := remotePtr) (sretPtr := sretPtr)
        (w610 := resultOkNeg2Word) (w618 := wSpe) (w620 := word32OfBytesLE bs40 0)
        (rem := rem) (pa := paL) (sa := saL) (mid36 := bs40.drop 4) (tail312 := tail312)
        (Frame := ptsToUninit sretPtr 48 ∗ ptsToUninit spF 0xc0 ∗ DecArgSlots spF pl smPtr remotePtr localPtr sessPtr idPtr ∗
          ptsToUninit (spF + 0x140#64) 0x1b0 ∗ DecWakerCtx spF pl ∗ ptsToUninit (spF + 0x318#64) 8 ∗
          DecHighUninit spF ∗ DecSavedRegs (spF + 0xea0#64) rb0 ∗
          ((ptsToU64 sretPtr .full wSpe ∗ ptsTo (sretPtr + 8#64) .full bs40) -∗ SignalProtocolErrorAnyOwn m.Block sretPtr .full) ∗
          SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗
          CliAddressOwn m.Block remotePtr dqR rName rDev ∗ CliAddressOwn m.Block localPtr dqL lName lDev ∗
          DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗
          DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
          DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
          CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗ openatCap ∗ fsEntries dqFs entries)
        hpl hctx hm hspF_al hf_bnd (by omega) (by decide) (by simp [hl40]) htl312 l2_sp l2_19 l2_27 hs_l2
        fun r13c q_sp q_20 q_21 _ q_25 q_27 hsD => ?_)
    split_seg (spF + 0x4a4#64) [0xfc, 16, 16, 4, 0x4c]
    dsimp only [Words36At]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    refine reaches_with_decSub decWin0000Atom 0x0000 0x013c hpl hctx decWin0000Atom_ok rfl fun hsub3 _ => ?_
    have _ := hsub3
    have hr13c : r13c = { r13c with sp := spF, x20 := resultOkNeg2Word, x21 := (word32OfBytesLE bs40 0).zeroExtend 64, x25 := wSpe, x27 := sretPtr } := by
      cases r13c; dsimp only at q_sp q_20 q_21 q_25 q_27 ⊢; rw [q_sp, q_20, q_21, q_25, q_27]
    rw [hr13c]; sym_steps 1; sym_branch _hneg2; sym_steps 8
    exit_dec_sub pl ctx 0x2344#64; sym_bind_regs rExit
    refine reaches_forget_ptsTo_len (spF + 0x348#64) 312 htl312 (by sep_frame; exact Entails.rfl)
      (reaches_forget_words36 (spF + 0x480#64) (bs := bs40.drop 4) (by simp [hl40])
        (by dsimp only [Words36At, ptsToU32, ptsToU128]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_)
    rw [decHighUninit_eq]
    merge_seg (spF + 0x140#64) [0x1b0, 16]
    merge_seg (spF + 0x320#64) [0x28, 312, 36, 0xfc]
    merge_seg (spF + 0x5c4#64) [0x4c, 368, 0x720]
    have hbfi : evalBfiW32 rExit.x21 rExit.x20 = word32OfBytesLE bs40 0 := by
      refine evalBfiW32_ubfm_lsr8 (word32OfBytesLE bs40 0) rfl ?_
      dsimp only [rExit]; rw [show (BitfieldOp.UBFM == BitfieldOp.UBFM) = true from rfl, ite_true_of rfl]
      exact dec_ubfm_lsr8_word32 (word32OfBytesLE bs40 0)
    exact Reaches.mono_pre (by dsimp only [DecSavedRegs, DecArgSlots, DecWakerCtx, Words36At, ptsToU32, ptsToU128, spF]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm)
      (dec_exit_at_2344 (rb := rExit) (smPtr := smPtr) (remotePtr := remotePtr) (localPtr := localPtr)
        (sessPtr := sessPtr) (idPtr := idPtr) (bs40 := bs40)
        (Frame := ((ptsToU64 sretPtr .full wSpe ∗ ptsTo (sretPtr + 8#64) .full bs40) -∗ SignalProtocolErrorAnyOwn m.Block sretPtr .full) ∗
          SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗
          CliAddressOwn m.Block remotePtr dqR rName rDev ∗ CliAddressOwn m.Block localPtr dqL lName lDev ∗
          DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗
          DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
          DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
          CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗ openatCap ∗ fsEntries dqFs entries ∗ m.Heap paL saL)
        hpl hctx hsp0 hf_le hsret_al hsret_48 hl40 rfl rfl hwSpe.2 hbfi (simdV10To15Eq_upd hsD)
        (by rw [show rExit.x25 = wSpe from rfl]
            let rest := SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗
              CliAddressOwn m.Block remotePtr dqR rName rDev ∗ CliAddressOwn m.Block localPtr dqL lName lDev ∗
              DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗
              DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
              DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
              CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗ openatCap ∗ fsEntries dqFs entries ∗ m.Heap paL saL
            refine Entails.trans (by dsimp only [rest]; sep_perm : _ ⊢
              ((ptsToU64 sretPtr .full wSpe ∗ ptsTo (sretPtr + 8#64) .full bs40) ∗
                ((ptsToU64 sretPtr .full wSpe ∗ ptsTo (sretPtr + 8#64) .full bs40) -∗ SignalProtocolErrorAnyOwn m.Block sretPtr .full)) ∗ rest) ?_
            have hw := decSignalPost_err (m := m) (sretPtr := sretPtr) (smPtr := smPtr) (remotePtr := remotePtr)
              (localPtr := localPtr) (sessPtr := sessPtr) (idPtr := idPtr) (np' := nextPtr)
              (dqSm := dqSm) (dqR := dqR) (dqL := dqL) (dqFs := dqFs) (dqTape := dqTape)
              (entries := entries) (sm := sm) (smAddrs := smAddrs) (rName := rName) (rDev := rDev)
              (lName := lName) (lDev := lDev) (c1 := chIdOwn) (c2 := chIdPeers) (c3 := chSess)
              (tp' := tape) (paOrig := paOrig) (saOrig := saOrig) (pa := paL) (sa := saL) (res := .err)
              rfl (by dsimp only [paOrig]; omega) (by dsimp only [saOrig]; omega)
            unfold PollReadyVecResultOwn at hw
            exact Entails.trans (sepConj_mono_left rest (sepImp_mp_swap _ _)) (Entails.trans (by dsimp only [rest]; sep_perm) hw)))
  | some optRec =>
    cases optRec with
    | none =>
      have hres_err : res = .err := by rw [← hres_def]; dsimp only [ratchetDecSignalEval]; rw [hload]
      dsimp only [Out]; rw [hres_err]; simp only [show HrmEval.err.isPanic = false from rfl, Bool.false_eq_true, ↓reduceIte, sepConj_emp]
      dsimp only [LoadSessionPollResultOwn]; sym_open_inv as ⟨tail360, _, htl360⟩
      have h618_sp : ptsTo ((spF + 0x610#64) + 8#64) .full tail360 =
          (ptsToU64 (spF + 0x618#64) .full (word64OfBytesLE tail360 0) ∗
            ptsToU32 (spF + 0x620#64) .full (word32OfBytesLE (tail360.drop 8) 0) ∗
            Words36At (spF + 0x624#64) ((tail360.drop 12).take 36) ∗ ptsTo (spF + 0x648#64) .full (tail360.drop 48)) := by
        rw [split_ptsTo_word64 ((spF + 0x610#64) + 8#64) (n := 352) htl360,
            split_ptsTo_word32 (((spF + 0x610#64) + 8#64) + 8#64) (n := 348) (by simp [htl360])]
        simp only [List.drop_drop, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]
        conv_lhs => rw [(List.take_append_drop 36 (tail360.drop 12)).symm]
        rw [ptsTo_append (addr := spF + 1572#64) (dq := .full) (by simp [htl360]),
            show ((tail360.drop 12).take 36).length = 36 by simp [htl360],
            ptsTo_eq_words36 (spF + 1572#64) (by simp [htl360]), List.drop_drop]
        simp only [Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]
      rw [h618_sp]
      refine Reaches.mono_pre (by dsimp only [spF]; sep_perm)
        (dec_load_copy_and_drop_from_0090 m hs (rb0 := rb0) (rb := rRetL2) (spF := spF)
          (futPtr := futPtr) (sessPtr := sessPtr) (remotePtr := remotePtr) (sretPtr := sretPtr)
          (w610 := vecNoneNicheWord) (w618 := word64OfBytesLE tail360 0) (w620 := word32OfBytesLE (tail360.drop 8) 0)
          (rem := rem) (pa := paL) (sa := saL) (mid36 := (tail360.drop 12).take 36) (tail312 := tail360.drop 48)
          (Frame := ptsToUninit sretPtr 48 ∗ ptsToUninit spF 0xc0 ∗ DecArgSlots spF pl smPtr remotePtr localPtr sessPtr idPtr ∗
            ptsToUninit (spF + 0x140#64) 0x1b0 ∗ DecWakerCtx spF pl ∗ ptsToUninit (spF + 0x318#64) 8 ∗
            DecHighUninit spF ∗ DecSavedRegs (spF + 0xea0#64) rb0 ∗
            CliAddressRef m.Block remotePtr dqR rName rDev ∗
            (CliAddressRef m.Block remotePtr dqR rName rDev -∗ CliAddressOwn m.Block remotePtr dqR rName rDev) ∗
            SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗ CliAddressOwn m.Block localPtr dqL lName lDev ∗
            DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗
            DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
            DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
            CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗ openatCap ∗ fsEntries dqFs entries)
          hpl hctx hm hspF_al hf_bnd (by omega) (by decide) (by simp [htl360]) (by simp [htl360]) l2_sp l2_19 l2_27 hs_l2
          fun r13c q_sp q_20 _ q_23 _ q_27 hsD => ?_)
      refine reaches_forget_ptsTo_len (spF + 0x348#64) 312 (bs := tail360.drop 48) (by simp [htl360]) (by sep_frame; exact Entails.rfl)
        (reaches_forget_words36 (spF + 0x480#64) (bs := (tail360.drop 12).take 36) (by simp [htl360]) (by sep_frame; exact Entails.rfl) ?_)
      rw [decHighUninit_eq]
      merge_seg (spF + 0x140#64) [0x1b0, 16]
      merge_seg (spF + 0x320#64) [0x28, 312, 36, 0x16c, 368, 0x720]
      refine reaches_apply_sub (Entails.of_eq (decArgSlots_u64 spF pl smPtr remotePtr localPtr sessPtr idPtr)) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_with_decSub decWin0000Atom 0x0000 0x013c hpl hctx decWin0000Atom_ok rfl fun hsub3 _ => ?_
      have _ := hsub3
      have hr13c : r13c = { r13c with sp := spF, x20 := vecNoneNicheWord, x23 := spF + 0x610#64, x27 := sretPtr } := by
        cases r13c; dsimp only at q_sp q_20 q_23 q_27 ⊢; rw [q_sp, q_20, q_23, q_27]
      rw [hr13c]; sym_steps 1; sym_branch _hne2; sym_steps 2; sym_branch _heq1
      exit_dec_sub pl ctx 0x0298#64; sym_bind_regs r0298
      refine reaches_apply_sub (Entails.of_eq (decArgSlots_u64 spF pl smPtr remotePtr localPtr sessPtr idPtr).symm)
        (by dsimp only [ptsToU64]; simp only [sepConj_assoc]; sep_frame; exact Entails.rfl) ?_
      exact Reaches.mono_pre (by dsimp only [DecSavedRegs, DecWakerCtx, spF]; sep_perm)
        (dec_session_not_found_at_0298 m hs (rb := r0298) (pa := paL) (sa := saL)
          (smPtr := smPtr) (remotePtr := remotePtr) (localPtr := localPtr) (sessPtr := sessPtr) (idPtr := idPtr)
          (dqR := dqR) (rName := rName) (rDev := rDev)
          (Frame := (CliAddressRef m.Block remotePtr dqR rName rDev -∗ CliAddressOwn m.Block remotePtr dqR rName rDev) ∗
            SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗ CliAddressOwn m.Block localPtr dqL lName lDev ∗
            DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗
            DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
            DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
            CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗ openatCap ∗ fsEntries dqFs entries)
          hpl hctx hm hsp0 hf_le (by omega) hsret_al hsret_48 hrem_ne hrem_al hrName_le (by omega) (by omega) rfl rfl rfl rfl (simdV10To15Eq_upd hsD)
          fun pa' sa' hpa' hsa' => by
            let rest := PollReadyVecResultOwn m.Block sretPtr none ∗ SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗
              CliAddressOwn m.Block localPtr dqL lName lDev ∗ DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗
              DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
              DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
              CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗ openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa' sa'
            refine Entails.trans (by dsimp only [rest]; sep_perm : _ ⊢
              (CliAddressRef m.Block remotePtr dqR rName rDev ∗
                (CliAddressRef m.Block remotePtr dqR rName rDev -∗ CliAddressOwn m.Block remotePtr dqR rName rDev)) ∗ rest) ?_
            exact Entails.trans (sepConj_mono_left rest (sepImp_mp_swap _ _))
              (Entails.trans (by dsimp only [rest]; sep_perm)
                (decSignalPost_err (c1 := chIdOwn) (c2 := chIdPeers) (c3 := chSess) (np' := nextPtr) (tp' := tape) (pa := pa') (sa := sa') rfl
                  (by dsimp only [paOrig]; omega) (by dsimp only [saOrig]; omega))))
    | some pair =>
      rcases pair with ⟨prev, curr⟩
      obtain ⟨hprev_nil, hcurr_dom⟩ := hload_dom prev curr hload
      subst hprev_nil
      have hres_ld : res = ratchetDecLoadedEval F K pops sops entries sm rName rDev lName lDev chIdOwn chIdPeers chSess tape curr := by
        rw [← hres_def]; dsimp only [ratchetDecSignalEval, ratchetDecLoadedEval, ratchetDecAfterTryEval]
        rw [hload]; cases curr <;> rfl
      sep_rw [sepImp_mp_swap (CliAddressRef m.Block remotePtr dqR rName rDev) (CliAddressOwn m.Block remotePtr dqR rName rDev)]
      dsimp only [LoadSessionPollResultOwn, SessionRecordRawOwn, RustVecVecU8Own, RustVecU8SliceOwn]
      sym_open_inv as ⟨prevCap, prevBuf, _, _, _, hpv_lt, hpv_24, hpv_ne, hpv_al, hpv_bnd⟩
      simp only [List.length_nil, Nat.sub_zero, Nat.mul_zero, BitVec.add_zero, ↓reduceIte, emp_sepConj]
      have hrel_opt : OptSessionStructureOwn m.Block ((spF + 0x610#64) + 0x18#64) .full curr ⊢
          ∃ₛ (wOpt0 : BitVec 64) (bs336 : List (BitVec 8)),
            ⌜(match curr with | none => wOpt0 = vecNoneNicheWord | some _ => IsVecCapWord wOpt0) ∧ bs336.length = 336⌝ ∗
            ptsToU64 (spF + 0x628#64) .full wOpt0 ∗ ptsTo (spF + 0x630#64) .full bs336 ∗
            ((ptsToU64 (spF + 0x158#64) .full wOpt0 ∗ ptsTo (spF + 0x160#64) .full bs336) -∗
              OptSessionStructureOwn m.Block (spF + 0x158#64) .full curr) := by
        rw [show (spF + 0x610#64) + 0x18#64 = spF + 0x628#64 by bv_omega]
        cases curr with
        | none =>
          dsimp only [OptSessionStructureOwn]; refine sepExists_elim fun tail336 => pure_sepConj_elim_left fun ⟨_, htl⟩ => ?_
          rw [show (spF + 0x628#64) + 8#64 = spF + 0x630#64 by bv_omega]
          refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) ?_
          refine Entails.trans ?_ (sepExists_intro _ vecNoneNicheWord); refine Entails.trans ?_ (sepExists_intro _ tail336)
          rw [pure_eq_emp ⟨rfl, htl⟩, emp_sepConj, sepConj_assoc]
          refine sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_))
          rw [emp_sepConj, show spF + 0x160#64 = (spF + 0x158#64) + 8#64 by bv_omega]
          refine Entails.trans ?_ (sepExists_intro _ tail336); rw [pure_eq_emp ⟨hs158_344, htl⟩, emp_sepConj]; exact Entails.rfl
        | some sd =>
          dsimp only [OptSessionStructureOwn]
          simpa only [BitVec.add_assoc, BitVec.reduceAdd] using relocHead_sessionStructure m.Block sd (spF + 0x628#64) (spF + 0x158#64) hs158_344
      sep_rw [hrel_opt]; sym_open_inv as ⟨wOpt0, bs336, hwOpt, hl336⟩
      let bs348 := leBytes32 0#32 ++ leBytes64 wOpt0 ++ bs336
      have hl348 : bs348.length = 348 := by dsimp only [bs348]; simp [hl336]
      have h620_pack : (ptsToU64 ((spF + 0x610#64) + 16#64) .full 0#64 ∗ ptsToU64 (spF + 0x628#64) .full wOpt0 ∗ ptsTo (spF + 0x630#64) .full bs336) =
          (ptsToU32 (spF + 0x620#64) .full 0#32 ∗ Words36At (spF + 0x624#64) (bs348.take 36) ∗ ptsTo (spF + 0x648#64) .full (bs348.drop 36)) := by
        rw [show (spF + 0x610#64) + 16#64 = spF + 0x620#64 by bv_omega, split_u64_zero_u32_pair (spF + 0x620#64)]
        simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]; congr 1; dsimp only [ptsToU32, ptsToU64]
        have ha1 := (ptsTo_append (addr := spF + 1576#64) (dq := .full) (bs1 := leBytes64 wOpt0) (bs2 := bs336) (by simp [hl336])).symm
        simp only [show (leBytes64 wOpt0).length = 8 by simp, BitVec.add_assoc, BitVec.reduceAdd] at ha1
        have ha2 := (ptsTo_append (addr := spF + 1572#64) (dq := .full) (bs1 := leBytes32 0#32) (bs2 := leBytes64 wOpt0 ++ bs336) (by simp [hl336])).symm
        simp only [show (leBytes32 0#32).length = 4 by simp, BitVec.add_assoc, BitVec.reduceAdd] at ha2
        rw [ha1, ha2, ← List.append_assoc]; change ptsTo (spF + 1572#64) .full bs348 = _
        conv_lhs => rw [(List.take_append_drop 36 bs348).symm]
        rw [ptsTo_append (addr := spF + 1572#64) (dq := .full) (by simp [hl348]),
            show (bs348.take 36).length = 36 by simp [hl348], ptsTo_eq_words36 (spF + 1572#64) (by simp [hl348])]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
      refine reaches_apply_sub (Entails.of_eq h620_pack) (by simp only [sepConj_assoc]; sep_frame; exact Entails.rfl) ?_
      have hpv_ne3 : BitVec.ofNat 64 prevCap ≠ (-3#64 : BitVec 64) := by
        intro h; have ht := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), show (-3#64 : BitVec 64).toNat = 2 ^ 64 - 3 by decide] at ht; omega
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      refine Reaches.mono_pre (by dsimp only [spF]; sep_perm)
        (dec_load_copy_and_drop_from_0090 m hs (rb0 := rb0) (rb := rRetL2) (spF := spF)
          (futPtr := futPtr) (sessPtr := sessPtr) (remotePtr := remotePtr) (sretPtr := sretPtr)
          (w610 := BitVec.ofNat 64 prevCap) (w618 := prevBuf) (w620 := 0#32)
          (rem := rem) (pa := paL) (sa := saL) (mid36 := bs348.take 36) (tail312 := bs348.drop 36)
          (Frame := ptsToUninit sretPtr 48 ∗ ptsToUninit spF 0xc0 ∗
            DecArgSlots spF pl smPtr remotePtr localPtr sessPtr idPtr ∗
            ptsToUninit (spF + 0x140#64) 0x1b0 ∗ DecWakerCtx spF pl ∗ ptsToUninit (spF + 0x318#64) 8 ∗
            DecHighUninit spF ∗ DecSavedRegs (spF + 0xea0#64) rb0 ∗
            (if prevCap = 0 then emp else ptsToUninit prevBuf (24 * prevCap) ∗ m.Block prevBuf (24 * prevCap)) ∗
            ((ptsToU64 (spF + 0x158#64) .full wOpt0 ∗ ptsTo (spF + 0x160#64) .full bs336) -∗ OptSessionStructureOwn m.Block (spF + 0x158#64) .full curr) ∗
            SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗
            CliAddressOwn m.Block remotePtr dqR rName rDev ∗ CliAddressOwn m.Block localPtr dqL lName lDev ∗
            DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗
            DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
            DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
            CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗ openatCap ∗
            fsEntries dqFs entries ∗ (if res.isPanic then abortEnv else emp))
          hpl hctx hm hspF_al hf_bnd (by omega) hpv_ne3 (by simp [hl348]) (by simp [hl348]) l2_sp l2_19 l2_27 hs_l2
          fun r13c q_sp q_20 q_21 q_23 q_25 q_27 hsD => ?_)
      rw [decHighUninit_eq]
      merge_seg (spF + 0x140#64) [0x1b0, 16]
      merge_seg (spF + 0x610#64) [368, 0x720]
      dsimp only [Out]; rw [hres_ld]
      exact Reaches.mono_pre (by dsimp only [DecSavedRegs, DecArgSlots, DecWakerCtx, Words36At, bs348, spF]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm)
        (dec_loaded_some_from_013c m hpool hproto hs habort htry (rb := r13c) (pa := paL) (sa := saL)
          (paOrig := paOrig) (saOrig := saOrig) (prevCap := prevCap) (sretPtr := sretPtr)
          (smPtr := smPtr) (remotePtr := remotePtr) (localPtr := localPtr) (sessPtr := sessPtr)
          (idPtr := idPtr) (nextPtr := nextPtr) (prevBuf := prevBuf) (wOpt0 := wOpt0)
          (dqSm := dqSm) (dqR := dqR) (dqL := dqL) (dqFs := dqFs) (dqTape := dqTape)
          (entries := entries) (sm := sm) (smAddrs := smAddrs) (rName := rName) (rDev := rDev)
          (lName := lName) (lDev := lDev) (chIdOwn := chIdOwn) (chIdPeers := chIdPeers)
          (chSess := chSess) (tape := tape) (bs336 := bs336) (curr := curr)
          hpl hctx hm hsp0 hf_le (by dsimp only [tryDecryptStackNeed]; omega) hsret_al hsret_48
          hsm_ne hsm_al hsm_addrs hrem_ne hrem_al hloc_ne hloc_al hid_80 hrName_le hdvr_id hch_peers hch_sess
          hpv_lt hpv_24 hpv_ne hpv_al hpv_bnd hl336 (by cases curr <;> exact hwOpt)
          (fun sd hsd => by
            obtain ⟨h1, h2, h3, hpred, hset, hser, h4⟩ := hcurr_dom sd hsd
            exact ⟨h1, h2, h3, hser, ⟨Nat.lt_of_le_of_lt h1.1 max_malloc_req_lt_pow63,
              Nat.lt_of_le_of_lt h1.2.1 max_malloc_req_lt_pow63, by omega, hr_sid, hl_sid,
              hsm_ser8, hsm_ser58, hsm_pq, hsm_ct_max, fun sS tr htr => (h4 sS tr htr).2.2⟩,
              hpred, hset, fun sS tr htr => ⟨(h4 sS tr htr).1, (h4 sS tr htr).2.1⟩⟩)
          (fun hp => hpanic_fs (by rw [hres_def, hres_ld]; exact hp))
          (by dsimp only [tryDecryptPhysCost, SMALL_POOL_ENTRY_PHYS, POOL_PHYS_POT_MAX, POOL_PHYS_RESERVE]; omega)
          (by dsimp only [tryDecryptSlotsCost, SMALL_POOL_ENTRY_SLOTS, POOL_SLOTS_WARMUP, POOL_SLOTS_RESERVE]; omega)
          (by dsimp only [paOrig, tryDecryptPhysCost, SMALL_POOL_ENTRY_PHYS, POOL_PHYS_POT_MAX, POOL_PHYS_RESERVE]; omega)
          (by dsimp only [saOrig, tryDecryptSlotsCost, SMALL_POOL_ENTRY_SLOTS, POOL_SLOTS_WARMUP, POOL_SLOTS_RESERVE]; omega)
          q_sp q_20 q_21 q_23 q_25 q_27 hsD)

end

end LibsignalBinary.Proofs.Cli.RatchetDecrypt
