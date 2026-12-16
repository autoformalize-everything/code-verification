/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Cli.HrmSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainRunDefs
public import LibsignalBinary.Proofs.Cli.MainRunEpilogue1 -- proof-setup: allow-public-import
import VerifiedLibraries.MuslRust
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Cli.ExtDepsPlacement
import LibsignalBinary.Proofs.Cli.ParseDefs
import LibsignalBinary.Proofs.Cli.ParseConcat2
import LibsignalBinary.Proofs.Cli.StoresDrop1
import LibsignalBinary.Proofs.Cli.StoresDropSpe
import LibsignalBinary.Proofs.Cli.StoresDropRec
import LibsignalBinary.Proofs.Cli.MainRunReloc2
import LibsignalBinary.Proofs.Cli.MainRunReloc3
import LibsignalBinary.Proofs.Cli.MainRunBundleLeaves
import LibsignalBinary.Proofs.Cli.MainRunEpilogue

/-!
# `libsignal_cli::run` `Call::Send` Arm (`Cli.MainRunSend`)

Verifies `Call::Send` (`+0x04b8..+0x2c84`) of `libsignal_cli::run` (`cliRunAtom`) in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
public section
namespace LibsignalBinary.Proofs.Cli.MainRunSend

open Arm64
open Arm64.Process (ProcessOutcome)
open LibsignalBinary.Proofs.Runtime.Defs (openatCap)
open AtomSep (AbiCallOk SepProp SepPersistent CalleeSavedPreserved Dfrac Qp Entails Reaches ReachesAt
  MachineRegs regsOwn StackBelow emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToU128 ptsToUninit
  ptsTo_nil ptsTo_append ptsToUninit_add fdCredit fsEntries sepExists_intro sepExists_elim
  sepConj_assoc pure_sepConj_elim_left pure_sepConj_intro_left)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.MuslRust (memcpyAtom)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ)
open CryptoGames.LibsignalSession (SignalMessage)
open CryptoGames.LibsignalSessionApi (PreKeySignalMessage)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord speTagBaseWord PublicKeyAt
  IdentityKeyAt RustBoxSliceOwn OptBoxSliceOwn RustVecU8Own SignalMessageOwn)
open LibsignalBinary.Proofs.Cli.Coins (CoinsState)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliMainCoreLoadedCtx ratchetEncryptSym)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (CliAddressOwn OptPreKeyIdAt OptKyberPayloadOwn
  PreKeySignalMessageOwn CiphertextMessageVal CiphertextMessageOwn PollReadyCiphertextResultOwn
  StoresState StoresOwn CliCallOwn CliRunResultOwn CliHwStorageInv
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps)
open LibsignalBinary.Proofs.Cli.HrmSpecs (CliAllPlacement CliAllLoadedCtx cliAllLoadedCtx_to_mainCore
  cliAllLoadedCtx_to_parse cliAllLoadedCtx_to_storesDrop CliHrmModelOps CliHrmContracts
  ratchetEncryptSpec_frameX16 ratchetEncryptSpec_frameX30 cliRunAtom)
open LibsignalBinary.Proofs.Cli.ParseConcat2 (optAllocPhysCost optAllocSlotsCost
  cliSliceConcat2Spec_frameX16 cliSliceConcat2Spec_frameX30 cli_slice_concat2_atom_ok)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  dealloc_no_refund_in_runtime_ctx reaches_bind_framed reaches_forget_ptsTo reaches_merge_uninit ofNat64_eq_zero_iff)
open LibsignalBinary.Proofs.Cli.StoresDropSpe (dropGlueSpeAnySpec_frameX16 dropGlueSpeAnySpec_frameX30 cli_drop_glue_spe_any_atom_ok)
open LibsignalBinary.Proofs.Cli.StoresDropRec (dropGluePreKeySignalMessageSpec_frameX16
  dropGluePreKeySignalMessageSpec_frameX30 cli_drop_glue_pre_key_signal_message_atom_ok)
open LibsignalBinary.Proofs.Cli.MainRunDefs (resolveOwnAddress? cmSerializedLen encodeSendWire
  cliRunDom cliRunEval cliRunPhys cliRunSlots optAllocSlotsCost_le_32 optAllocPhysCost_le_bound VecU8Tail)
open LibsignalBinary.Proofs.Cli.MainRunReloc2 (CliAddrDetached cliAddr_borrow_half reaches_cliAddr_unborrow_raw
  cliAddr_detach_qpair cliAddr_reattach_qpair reaches_open_cliAddr_raw storesOwn_split3 storesOwn_unsplit3)
open LibsignalBinary.Proofs.Cli.MainRunReloc3 (leBytes64_readSlice0 ptsTo_join_slice64 ptsTo_join_slice128 cmOwn_detach cmOwn_reattach)
open LibsignalBinary.Proofs.Cli.MainRunBundleLeaves (reaches_drop_ro reaches_mat_uninit aligned_off_props)
open LibsignalBinary.Proofs.Cli.MainRunEpilogue1 (RunSimdSaved runSimdSaved_step RunSpecPost RunPassthroughFrame
  pack_runSpecPost_err pack_runSpecPost_ok reaches_pack_err_sret RawHeapBuf rawHeapBuf_zero reaches_raw_ne_zero
  reaches_open_vec_raw reaches_open_boxSlice_raw run_err_cleanup_0ba8_at run_err_cleanup_0b8c_at)
open LibsignalBinary.Proofs.Cli.MainRunEpilogue (run_ok_cleanup_0f64_at)
attribute [local irreducible] CliHwStorageInv

attribute [local simp] freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  dropGlueSpeAnySpec_frameX16 dropGlueSpeAnySpec_frameX30 dropGluePreKeySignalMessageSpec_frameX16
  dropGluePreKeySignalMessageSpec_frameX30 cliSliceConcat2Spec_frameX16 cliSliceConcat2Spec_frameX30
  ratchetEncryptSpec_frameX16 ratchetEncryptSpec_frameX30

/-! ## 1. BitVec, Stack-Frame, & Block-Copy Helpers -/

private theorem readSlice0_8_word64 {bs : List (BitVec 8)} (h8 : 8 ≤ bs.length) : word64OfBytesLE (AtomSep.Pure.readSlice bs 0 8) 0 = word64OfBytesLE bs 0 := by
  have h1 := leBytes64_readSlice0 (bs := bs) (off := 0) (by omega); have h2 := AtomSep.Pure.leBytes64_word64OfBytesLE (xs := bs) (off := 0) (by omega)
  simpa only [AtomSep.Pure.word64OfBytesLE_leBytes64] using congrArg (fun xs => word64OfBytesLE xs 0) (h1.trans h2.symm)

private theorem sp_off_props {base : BitVec 64} (off sz : Nat) (hnz : base ≠ 0#64) (hal : base.toNat % 16 = 0) (hbnd : base.toNat + 10736 ≤ 2 ^ 64)
    (hoff : off % 8 = 0) (hsz : 0 < sz) (hle : off + sz ≤ 10736) :
    (base + BitVec.ofNat 64 off) ≠ 0#64 ∧ (base + BitVec.ofNat 64 off).toNat % 8 = 0 ∧ (base + BitVec.ofNat 64 off).toNat + sz ≤ 2 ^ 64 :=
  aligned_off_props (by omega) hoff hsz (by omega) (Or.inl hnz)

private theorem cm_w0_ne_err {cm : CiphertextMessageVal} {w0 : BitVec 64}
    (htag : match cm with | .signal _ _ => w0 = speTagBaseWord | .preKey _ _ => ∃ cap : Nat, cap < 2 ^ 63 ∧ w0 = BitVec.ofNat 64 cap) :
    w0 + 2#64 ≠ 0#64 ∧ w0 + 1#64 ≠ 0#64 := by
  cases cm with
  | signal _ _ => subst htag; decide
  | preKey _ _ => rcases htag with ⟨cap, hc, rfl⟩; refine ⟨?_, ?_⟩ <;> bv_omega

private theorem cap_msb_false {cap : Nat} (hc : cap < 2 ^ 63) : (BitVec.ofNat 64 cap).msb = false := by
  rw [BitVec.msb_eq_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact decide_eq_false (by omega)

private theorem pksmOwn_eq_drop (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (pm : PreKeySignalMessage) (ia : Option (List (BitVec 8))) :
    PreKeySignalMessageOwn block ptr .full pm ia = LibsignalBinary.Proofs.Cli.StoresDrop1.PreKeySignalMessageOwn block ptr .full pm ia := rfl

private theorem concat_req_le_max {n cmLen : Nat} (hn : n < 2 ^ 30) (hcm : cmLen ≤ n + 65536) :
    1 + cmLen ≤ MAX_MALLOC_REQ := by unfold MAX_MALLOC_REQ; omega

private theorem cliAddr_reattach_stp (block : BitVec 64 → Nat → SepProp) {dst : BitVec 64} {name : List (BitVec 8)} {dev : BitVec 8} {q0 q1 : BitVec 128}
    (hdst : dst.toNat + 32 ≤ 2 ^ 64) : (ptsTo dst .full (leBytes128 q0 ++ leBytes128 q1) ∗ CliAddrDetached block name dev q0 q1) ⊢ CliAddressOwn block dst .full name dev := by
  rw [ptsTo_append (addr := dst) (by simp)]
  simpa only [ptsToU128, AtomSep.length_leBytes128, sepConj_assoc] using cliAddr_reattach_qpair block (dst := dst) (name := name) (dev := dev) (q0 := q0) (q1 := q1) hdst

private theorem open_boxSlice_keep (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (bs : List (BitVec 8)) :
    RustBoxSliceOwn block ptr .full bs ⊢ ∃ₛ serPtr : BitVec 64,
      ⌜ptr.toNat + 16 ≤ 2 ^ 64 ∧ bs.length < 2 ^ 63 ∧ serPtr ≠ 0#64 ∧ serPtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗
      ptsToU64 ptr .full serPtr ∗ ptsToU64 (ptr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
      ptsTo serPtr .full bs ∗ (if bs.length = 0 then emp else block serPtr bs.length) := by
  unfold RustBoxSliceOwn; apply sepExists_elim; intro serPtr; refine Entails.trans ?_ (sepExists_intro _ serPtr)
  apply pure_sepConj_elim_left; rintro ⟨hh, hl, hne, hb⟩; refine pure_sepConj_intro_left ⟨hh, hl, hne, hb⟩ ?_
  by_cases hz : bs.length = 0
  · rw [List.eq_nil_of_length_eq_zero hz]; simp only [List.length_nil, ↓reduceIte, ptsTo_nil]; sep_cancel
  · simp only [hz, ↓reduceIte]; sep_cancel

private theorem reaches_merge_uninit2 {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P R : SepProp} {post : BitVec 64 → SepProp}
    (a b : BitVec 64) (m n : Nat) (h : m + n ≤ 2 ^ 64) (hb : a + BitVec.ofNat 64 m = b)
    (hperm : P ⊢ (ptsToUninit a m ∗ ptsToUninit b n) ∗ R) (hk : Reaches onExit pc (ptsToUninit a (m + n) ∗ R) post) : Reaches onExit pc P post := by
  subst hb; exact reaches_merge_uninit a m n h hperm hk

private theorem reaches_forget_u64_2 {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P R : SepProp} {post : BitVec 64 → SepProp}
    (p w0 w1 : BitVec 64) (hperm : P ⊢ (ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit p 16 ∗ R) post) : Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_; dsimp only [ptsToU64]
  refine reaches_forget_ptsTo p 8 (by sep_frame; exact Entails.rfl) rfl ?_; refine reaches_forget_ptsTo (p + 8#64) 8 (by sep_frame; exact Entails.rfl) rfl ?_
  exact reaches_merge_uninit p 8 8 (by decide) (by sep_perm) hk

private theorem reaches_forget_u64_3 {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P R : SepProp} {post : BitVec 64 → SepProp}
    (p w0 w1 w2 : BitVec 64) (hperm : P ⊢ (ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1 ∗ ptsToU64 (p + 16#64) .full w2) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit p 24 ∗ R) post) : Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_; dsimp only [ptsToU64]
  refine reaches_forget_ptsTo p 8 (by sep_frame; exact Entails.rfl) rfl ?_; refine reaches_forget_ptsTo (p + 8#64) 8 (by sep_frame; exact Entails.rfl) rfl ?_
  refine reaches_merge_uninit p 8 8 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_ptsTo (p + 16#64) 8 (by sep_frame; exact Entails.rfl) rfl ?_
  exact reaches_merge_uninit p 16 8 (by decide) (by sep_perm) hk

private theorem reaches_box_to_raw {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P R : SepProp} {post : BitVec 64 → SepProp}
    (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (bs : List (BitVec 8)) (hne : ptr ≠ 0#64)
    (hperm : P ⊢ (ptsTo ptr .full bs ∗ (if bs.length = 0 then emp else block ptr bs.length)) ∗ R)
    (hk : Reaches onExit pc (RawHeapBuf block bs.length ptr ∗ R) post) : Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_; dsimp only [RawHeapBuf] at hk ⊢; by_cases hz : bs.length = 0
  · rw [List.eq_nil_of_length_eq_zero hz] at hk ⊢; simp only [List.length_nil, ↓reduceIte, ptsTo_nil] at hk ⊢; exact Reaches.mono_pre (by sep_cancel) hk
  · simp only [hz, ↓reduceIte] at hk ⊢; refine reaches_forget_ptsTo ptr bs.length (by sep_frame; exact Entails.rfl) rfl (Reaches.mono_pre ?_ hk)
    rw [sepConj_assoc]; exact pure_sepConj_intro_left hne (by sep_cancel)

private theorem reaches_reclaim_call56 {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P R : SepProp} {post : BitVec 64 → SepProp}
    (callPtr tag : BitVec 64) (q0 q1 : BitVec 128) {tail16 : List (BitVec 8)} (htail : tail16.length = 16)
    (hperm : P ⊢ (ptsToU64 callPtr .full tag ∗ ptsToU128 (callPtr + 8#64) .full q0 ∗ ptsToU128 (callPtr + 24#64) .full q1 ∗ ptsTo (callPtr + 40#64) .full tail16) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit callPtr 56 ∗ R) post) : Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_; dsimp only [ptsToU64, ptsToU128]
  refine reaches_forget_ptsTo callPtr 8 (by sep_frame; exact Entails.rfl) rfl ?_; refine reaches_forget_ptsTo (callPtr + 8#64) 16 (by sep_frame; exact Entails.rfl) rfl ?_
  refine reaches_merge_uninit callPtr 8 16 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_ptsTo (callPtr + 24#64) 16 (by sep_frame; exact Entails.rfl) rfl ?_
  refine reaches_merge_uninit callPtr 24 16 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_ptsTo (callPtr + 40#64) 16 (by sep_frame; exact Entails.rfl) htail ?_
  exact reaches_merge_uninit callPtr 40 16 (by decide) (by sep_perm) hk

private theorem reaches_open_cm_signal {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P R : SepProp} {post : BitVec 64 → SepProp}
    (block : BitVec 64 → Nat → SepProp) (cmPtr : BitVec 64) (sm : SignalMessage) (addrs : Option (List (BitVec 8)))
    (hperm : P ⊢ CiphertextMessageOwn block cmPtr .full (.signal sm addrs) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit cmPtr 8 ∗ RustVecU8Own block (cmPtr + 8#64) .full sm.pqRatchet ∗ RustBoxSliceOwn block (cmPtr + 0x20#64) .full sm.ciphertext ∗
      RustBoxSliceOwn block (cmPtr + 0x30#64) .full sm.serialized ∗ ptsToUninit (cmPtr + 0x40#64) 32 ∗ OptBoxSliceOwn block (cmPtr + 0x60#64) .full addrs ∗ ptsToUninit (cmPtr + 0x70#64) 136 ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_; dsimp only [CiphertextMessageOwn, SignalMessageOwn]
  rw [AtomSep.sepExists_sepConj_left]; apply Reaches.exists_left; intro tail120; rw [sepConj_assoc]; apply Reaches.pure_left; rintro ⟨_, htail120⟩
  simp only [sepConj_assoc, AtomSep.sepExists_sepConj_left, AtomSep.sepExists_sepConj_right]; apply Reaches.exists_left; intro pad7
  apply Reaches.assert_pure (φ := pad7.length = 7 ∧ (cmPtr + 0x40#64).toNat + 32 ≤ 2 ^ 64)
    (by dsimp only [PublicKeyAt]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_cancel; omega)
  rintro ⟨hpad7, _⟩; dsimp only [PublicKeyAt, ptsToU64, ptsToU32, ptsToU8]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_forget_ptsTo cmPtr 8 (by sep_frame; exact Entails.rfl) rfl ?_; refine reaches_forget_ptsTo (cmPtr + 0x40#64) 32 (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_ptsTo (cmPtr + 0x70#64) 4 (by sep_frame; exact Entails.rfl) rfl ?_; refine reaches_forget_ptsTo (cmPtr + 0x74#64) 4 (by sep_frame; exact Entails.rfl) rfl ?_
  refine reaches_merge_uninit (cmPtr + 0x70#64) 4 4 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo (cmPtr + 0x78#64) 1 (by sep_frame; exact Entails.rfl) rfl ?_; refine reaches_merge_uninit (cmPtr + 0x70#64) 8 1 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo (cmPtr + 0x79#64) 7 (by sep_frame; exact Entails.rfl) hpad7 ?_; refine reaches_merge_uninit (cmPtr + 0x70#64) 9 7 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo (cmPtr + 0x80#64) 120 (by sep_frame; exact Entails.rfl) htail120 ?_
  exact reaches_merge_uninit (cmPtr + 0x70#64) 16 120 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) (Reaches.mono_pre (by sep_perm) hk)

private theorem reaches_reclaim_concat_args {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P R : SepProp} {post : BitVec 64 → SepProp}
    (spF tagByte : BitVec 64) {b0 : BitVec 8} (w0 w1 w2 w3 : BitVec 64)
    (hperm : P ⊢ (ptsTo tagByte .full [b0] ∗ ptsToU64 (spF + 0x4d0#64) .full w0 ∗ ptsToU64 (spF + 0x4d8#64) .full w1 ∗ ptsToU64 (spF + 0x4e0#64) .full w2 ∗ ptsToU64 (spF + 0x4e8#64) .full w3 ∗ ptsToUninit (spF + 0x4f0#64) 312) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit tagByte 1 ∗ ptsToUninit (spF + 0x4d0#64) 344 ∗ R) post) : Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_; refine reaches_forget_ptsTo tagByte 1 (by sep_frame; exact Entails.rfl) rfl ?_
  refine reaches_forget_u64_2 (spF + 0x4d0#64) w0 w1 (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64_2 (spF + 0x4e0#64) w2 w3 (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x4d0#64) 16 16 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  exact reaches_merge_uninit (spF + 0x4d0#64) 32 312 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) (Reaches.mono_pre (by sep_perm) hk)

private theorem join_copied_248 {dst : BitVec 64} {bs : List (BitVec 8)}
    (hdst : dst.toNat + 248 ≤ 2 ^ 64) (hlen : bs.length = 248) :
    (ptsToU64 dst .full (word64OfBytesLE (AtomSep.Pure.readSlice bs 0 8) 0) ∗
      ptsToU128 (dst + 0x08#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 8 16) 0) ∗ ptsToU128 (dst + 0x18#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 24 16) 0) ∗
      ptsToU128 (dst + 0x28#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 40 16) 0) ∗ ptsToU128 (dst + 0x38#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 56 16) 0) ∗
      ptsToU128 (dst + 0x48#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 72 16) 0) ∗ ptsToU128 (dst + 0x58#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 88 16) 0) ∗
      ptsToU128 (dst + 0x68#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 104 16) 0) ∗ ptsToU128 (dst + 0x78#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 120 16) 0) ∗
      ptsToU128 (dst + 0x88#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 136 16) 0) ∗ ptsToU128 (dst + 0x98#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 152 16) 0) ∗
      ptsToU128 (dst + 0xa8#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 168 16) 0) ∗ ptsToU128 (dst + 0xb8#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 184 16) 0) ∗
      ptsToU128 (dst + 0xc8#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 200 16) 0) ∗ ptsToU128 (dst + 0xd8#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 216 16) 0) ∗
      ptsToU128 (dst + 0xe8#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 232 16) 0)) = ptsTo dst .full bs := by
  have h0 : ptsToU64 dst .full (word64OfBytesLE (AtomSep.Pure.readSlice bs 0 8) 0) = ptsTo dst .full (bs.take 8) := by
    simpa [ptsTo_nil, AtomSep.emp_sepConj] using ptsTo_join_slice64 (dst := dst) (bs := bs) (off := 0) (by omega) (by omega)
  rw [h0]
  iterate 14 (rw [← sepConj_assoc, ptsTo_join_slice128 (dst := dst) (bs := bs) (by omega) (by omega)]; dsimp only [Nat.reduceAdd])
  rw [ptsTo_join_slice128 (dst := dst) (bs := bs) (off := 232) (by omega) (by omega), List.take_of_length_le (by omega)]

private def SendFrameGap (spF : BitVec 64) : SepProp :=
  ptsToUninit (spF + 12#64) (0x1d0 - 12) ∗ ptsToUninit (spF + 0x1e0#64) 0x28 ∗ ptsToUninit (spF + 0x220#64) 0x80 ∗
  ptsToUninit (spF + 0x2a1#64) 0x7f ∗ ptsToUninit (spF + 0x340#64) 0x190 ∗ ptsToUninit (spF + 0x628#64) 0x1128 ∗
  ptsToUninit (spF + 0x1848#64) 0xb68 ∗ ptsToUninit (spF + 0x23d0#64) 1568

private theorem carve_send_frame (spF : BitVec 64) :
    (ptsToUninit spF 0x1d0 ∗ ptsToUninit (spF + 0x1e0#64) (10736 - 0x1e0)) ⊢
      ptsToUninit spF 8 ∗ ptsToUninit (spF + 8#64) 4 ∗ ptsToUninit (spF + 0x208#64) 24 ∗ ptsToUninit (spF + 0x2a0#64) 1 ∗
      ptsToUninit (spF + 0x320#64) 32 ∗ ptsToUninit (spF + 0x4d0#64) 248 ∗ ptsToUninit (spF + 0x5c8#64) 96 ∗
      ptsToUninit (spF + 0x1750#64) 248 ∗ ptsToUninit (spF + 0x23b0#64) 8 ∗ ptsToUninit (spF + 0x23b8#64) 8 ∗
      ptsToUninit (spF + 0x23c0#64) 16 ∗ SendFrameGap spF := by
  unfold SendFrameGap
  rw [ptsToUninit_add (addr := spF) (m := 12) (n := 0x1d0 - 12) (by decide), ptsToUninit_add (addr := spF) (m := 8) (n := 4) (by decide),
      ptsToUninit_add (addr := spF + 0x1e0#64) (m := 0x28) (n := 10736 - 0x208) (by decide)]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [ptsToUninit_add (addr := spF + 0x208#64) (m := 24) (n := 10736 - 0x220) (by decide), ptsToUninit_add (m := 0x80) (n := 10736 - 0x2a0) (by decide),
      ptsToUninit_add (m := 1) (n := 10736 - 0x2a1) (by decide), ptsToUninit_add (m := 0x7f) (n := 10736 - 0x320) (by decide),
      ptsToUninit_add (m := 32) (n := 10736 - 0x340) (by decide), ptsToUninit_add (m := 0x190) (n := 10736 - 0x4d0) (by decide),
      ptsToUninit_add (m := 344) (n := 10736 - 0x628) (by decide), ptsToUninit_add (m := 0x1128) (n := 10736 - 0x1750) (by decide),
      ptsToUninit_add (m := 248) (n := 10736 - 0x1848) (by decide), ptsToUninit_add (m := 0xb68) (n := 10736 - 0x23b0) (by decide),
      ptsToUninit_add (m := 32) (n := 1568) (by decide)]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [ptsToUninit_add (addr := spF + 0x4d0#64) (m := 248) (n := 96) (by decide), ptsToUninit_add (addr := spF + 0x23b0#64) (m := 16) (n := 16) (by decide),
      ptsToUninit_add (addr := spF + 0x23b0#64) (m := 8) (n := 8) (by decide)]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm

private theorem reaches_merge_send_frame {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P R : SepProp} {post : BitVec 64 → SepProp} (spF w0 w1 : BitVec 64)
    (hperm : P ⊢ (ptsToUninit spF 12 ∗ ptsToUninit (spF + 0x1d0#64) 16 ∗ ptsToUninit (spF + 0x208#64) 24 ∗ ptsToUninit (spF + 0x2a0#64) 1 ∗
      ptsToU64 (spF + 0x320#64) .full w0 ∗ ptsToU64 (spF + 0x328#64) .full w1 ∗ ptsToUninit (spF + 0x330#64) 16 ∗ ptsToUninit (spF + 0x4d0#64) 344 ∗
      ptsToUninit (spF + 0x1750#64) 248 ∗ ptsToUninit (spF + 0x23b0#64) 32 ∗ SendFrameGap spF) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit spF 10736 ∗ R) post) : Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_; dsimp only [SendFrameGap]
  refine reaches_forget_u64_2 (spF + 0x320#64) w0 w1 (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x320#64) 16 16 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 12 (0x1d0 - 12) (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit spF 0x1d0 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x1e0 0x28 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit spF 0x208 24 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x220 0x80 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit spF 0x2a0 1 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x2a1 0x7f (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit spF 0x320 32 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x340 0x190 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit spF 0x4d0 344 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x628 0x1128 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit spF 0x1750 248 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x1848 0xb68 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit spF 0x23b0 32 (by decide) (by sep_frame; exact Entails.rfl) ?_
  dsimp only [Nat.reduceAdd]; refine reaches_merge_uninit spF 0x23d0 1568 (by decide) (by sep_frame; exact Entails.rfl) ?_; dsimp only [Nat.reduceAdd]; exact hk

/-! ## 2. `me = none` Early-Exit Arm (`+0x04b8..+0x2c84`) -/

/-- `Call::Send` when `resolveOwnAddress? entries st.identityOwn = none` (`rb.x21 = -1#64`). -/
theorem run_send_none_04b8_at {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (ops : CliProtocolModelOps) (hops : CliHrmModelOps) (rb0 rb : MachineRegs)
    (spF sretPtr callPtr storesPtr inputPtr nextPtr : BitVec 64) (dqIn dqFs dqTape : Dfrac)
    (entries : FsPath → Option FsEntry) (rName : List (BitVec 8)) (rDev : BitVec 8)
    (st : StoresState) (input tape : List (BitVec 8)) (paCur saCur physAvail slotsAvail remCap : Nat)
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp_al : spF.toNat % 16 = 0) (hsp_bnd : spF.toNat + 10736 ≤ 2 ^ 64)
    (hsret : sretPtr.toNat + 344 ≤ 2 ^ 64) (hstack : 96 + m.freeStackNeed ≤ remCap)
    (hme : resolveOwnAddress? entries st.identityOwn = none)
    (hpa : physAvail - cliRunPhys ops hops input.length ≤ paCur) (hsa : slotsAvail - cliRunSlots ops hops input.length ≤ saCur)
    (hsp : rb.sp = spF) (hx19 : rb.x19 = storesPtr) (hx20 : rb.x20 = sretPtr)
    (hx21 : rb.x21 = vecNoneNicheWord) (hx25 : rb.x25 = callPtr) (hsimd : RunSimdSaved rb0 rb) :
    ReachesAt onExit (pl.atomAddr cliRunAtom.id + 0x04b8#64) (pl.atomAddr cliRunAtom.id + 0x2c84#64)
      (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb ∗ StackBelow spF remCap ∗
        ptsToUninit spF 10736 ∗ ptsToUninit sretPtr 344 ∗ CliCallOwn m.Block callPtr .full (.send rName rDev) ∗
        StoresOwn pl m.Block storesPtr .full st ∗ ptsTo inputPtr dqIn input ∗
        CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗ openatCap ∗ fsEntries dqFs entries ∗ m.Heap paCur saCur)
      (∃ₛ rb1 : MachineRegs, ⌜rb1.sp = spF ∧ RunSimdSaved rb0 rb1⌝ ∗
        CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb1 ∗ StackBelow spF remCap ∗ ptsToUninit spF 10736 ∗
        RunSpecPost m sretPtr callPtr storesPtr inputPtr dqIn dqFs dqTape entries input
          (physAvail - cliRunPhys ops hops input.length) (slotsAvail - cliRunSlots ops hops input.length)
          (cliRunEval hops entries (.send rName rDev) st input tape)) := by
  unfold ReachesAt
  have h320_bnd : (spF + 0x320#64).toNat + 32 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, show (0x320#64 : BitVec 64).toNat = 0x320 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  have hrb : rb = { rb with sp := spF, x19 := storesPtr, x20 := sretPtr, x21 := vecNoneNicheWord, x25 := callPtr } := by
    cases rb; dsimp only at hsp hx19 hx20 hx21 hx25; rw [hsp, hx19, hx20, hx21, hx25]
  rw [hrb]; dsimp only [CliCallOwn]; sym_open_inv as ⟨tail16, _, htail16⟩
  sep_rw [cliAddr_detach_qpair m.Block (callPtr + 8#64) rName rDev]; sym_open_inv as ⟨q0, q1, _, _⟩
  rw [ptsToUninit_add (addr := spF) (m := 0x320) (n := 10736 - 0x320) (by decide),
      ptsToUninit_add (addr := spF + 0x320#64) (m := 32) (n := 10736 - 0x340) (by decide), ptsToUninit_add (addr := sretPtr) (m := 8) (n := 336) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]; sym_steps to 0x04c8
  refine reaches_reclaim_call56 callPtr (speTagBaseWord + 2#64) q0 q1 htail16 (by sep_frame; exact Entails.rfl) ?_
  sep_rw [cliAddr_reattach_stp m.Block (dst := spF + 0x320#64) (name := rName) (dev := rDev) (q0 := q0) (q1 := q1) h320_bnd]
  refine reaches_open_cliAddr_raw m.Block (spF + 0x320#64) rName rDev (by sep_frame; exact Entails.rfl) fun pCap pPtr hp63 _ => ?_
  simp only [BitVec.add_assoc, BitVec.reduceAdd]; sym_steps to 0x085c
  refine reaches_pack_err_sret pl m.Block sretPtr hsret (by sep_frame; exact Entails.rfl) ?_; sym_step; sym_bind_regs rbE
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
    (run_err_cleanup_0ba8_at m rb0 rbE spF storesPtr pPtr pCap st paCur saCur remCap
      hpl.storesDrop (cliAllLoadedCtx_to_storesDrop hctx) hrt hm hsp_al hsp_bnd hstack hp63 rfl rfl hsimd) ?_
  sym_open_inv as ⟨rb1, hsp1, hsimd1⟩; refine reaches_drop_ro ctx (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64_2 (spF + 0x320#64) (BitVec.ofNat 64 pCap) pPtr (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x320#64) 16 16 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x320#64) 32 (10736 - 0x340) (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x320 (10736 - 0x320) (by decide) (by sep_frame; exact Entails.rfl) ?_
  rw [show cliRunEval hops entries (.send rName rDev) st input tape = .err by simp [cliRunEval, hme]]
  have hpack := pack_runSpecPost_err m (sretPtr := sretPtr) (callPtr := callPtr) (storesPtr := storesPtr)
    (inputPtr := inputPtr) (np' := nextPtr) (dqIn := dqIn) (dqFs := dqFs) (dqTape := dqTape) (entries := entries) (input := input) (tp' := tape) hpa hsa
  dsimp only [RunPassthroughFrame] at hpack; refine Reaches.mono_pre (by sep_rw [hpack]; exact Entails.rfl) ?_; sym_pack_post [rb1]

/-! ## 3. `CiphertextMessage::SignalMessage` (`+0x05c4`) & `PreKeySignalMessage` (`+0x0ed0`) -/

private def SigKeep (spF storesPtr sretPtr : BitVec 64) (lCap : Nat)
    (serPtr : BitVec 64) (serLen : Nat) (lPtr : BitVec 64) (rb0 r : MachineRegs) : Prop :=
  r.sp = spF ∧ r.x19 = storesPtr ∧ r.x20 = sretPtr ∧ r.x21 = BitVec.ofNat 64 lCap ∧
  r.x23 = serPtr ∧ r.x24 = BitVec.ofNat 64 serLen ∧ r.x28 = lPtr ∧ RunSimdSaved rb0 r

private abbrev SendSerPre {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} (ctx : SepProp) (m : MallocngIface onExit pl) (rb : MachineRegs)
    (spF sretPtr storesPtr lPtr pPtr : BitVec 64) (lCap pCap : Nat) (st' : StoresState) (cm : CiphertextMessageVal) (pa sa remCap : Nat) : SepProp :=
  ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ CodeAtomLoaded memcpyAtom pl ∗ regsOwn rb ∗ StackBelow spF remCap ∗
    ptsToUninit (spF + 0x208#64) 24 ∗ ptsToUninit (spF + 0x2a0#64) 1 ∗ ptsToU64 (spF + 0x320#64) .full (BitVec.ofNat 64 pCap) ∗ ptsToU64 (spF + 0x328#64) .full pPtr ∗
    ptsToUninit (spF + 0x4d0#64) 344 ∗ CiphertextMessageOwn m.Block (spF + 0x1750#64) .full cm ∗ RawHeapBuf m.Block lCap lPtr ∗ RawHeapBuf m.Block pCap pPtr ∗
    ptsToUninit sretPtr 344 ∗ StoresOwn pl m.Block storesPtr .full st' ∗ m.Heap pa sa

private abbrev SendSerPost {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} (m : MallocngIface onExit pl) (rb0 : MachineRegs)
    (spF sretPtr storesPtr pPtr : BitVec 64) (pCap : Nat) (st' : StoresState) (cm : CiphertextMessageVal) (pa sa remCap : Nat) : SepProp :=
  ∃ₛ rb1 : MachineRegs, ⌜rb1.sp = spF ∧ RunSimdSaved rb0 rb1⌝ ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb1 ∗ StackBelow spF remCap ∗
    ptsToUninit (spF + 0x208#64) 24 ∗ ptsToUninit (spF + 0x2a0#64) 1 ∗ ptsToU64 (spF + 0x320#64) .full (BitVec.ofNat 64 pCap) ∗ ptsToU64 (spF + 0x328#64) .full pPtr ∗
    ptsToUninit (spF + 0x4d0#64) 344 ∗ ptsToUninit (spF + 0x1750#64) 248 ∗ CliRunResultOwn pl m.Block sretPtr (some (st', encodeSendWire cm)) ∗
    ptsToUninit storesPtr 320 ∗ m.Heap (pa - optAllocPhysCost (1 + cmSerializedLen cm)) (sa - optAllocSlotsCost (1 + cmSerializedLen cm))

private theorem concat_bounds {spF : BitVec 64} (hsp_al : spF.toNat % 16 = 0) (hsp_bnd : spF.toNat + 10736 ≤ 2 ^ 64) :
    (spF + 0x208#64).toNat + 24 ≤ 2 ^ 64 ∧ (spF + 0x4d0#64).toNat + 32 ≤ 2 ^ 64 ∧ (spF + 0x2a0#64).toNat + 1 ≤ 2 ^ 64 := by
  have hsp8 : spF.toNat % 8 = 0 := by omega
  refine ⟨(aligned_off_props (base := spF) (off := 0x208) (sz := 24) hsp8 (by decide) (by decide) (by omega) (Or.inr (by decide))).2.2,
    (aligned_off_props (base := spF) (off := 0x4d0) (sz := 32) hsp8 (by decide) (by decide) (by omega) (Or.inr (by decide))).2.2, ?_⟩
  rw [BitVec.toNat_add, show (0x2a0#64 : BitVec 64).toNat = 0x2a0 from rfl, Nat.mod_eq_of_lt (by omega)]; omega

set_option maxHeartbeats 400000 in
private theorem run_send_signal_05c4_at {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (rb0 rb : MachineRegs) (spF sretPtr storesPtr lPtr pPtr : BitVec 64) (lCap pCap : Nat)
    (st' : StoresState) (sm : SignalMessage) (addrs : Option (List (BitVec 8))) (pa sa remCap : Nat)
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp_al : spF.toNat % 16 = 0) (hsp_bnd : spF.toNat + 10736 ≤ 2 ^ 64)
    (hsret : sretPtr.toNat + 344 ≤ 2 ^ 64) (hstores : storesPtr.toNat + 320 ≤ 2 ^ 64)
    (hstack_c : 96 + m.mallocStackNeed ≤ remCap) (hfree : m.freeStackNeed ≤ remCap)
    (hl63 : lCap < 2 ^ 63) (hp63 : pCap < 2 ^ 63) (hreq : 1 + sm.serialized.length ≤ MAX_MALLOC_REQ)
    (hphys_c : optAllocPhysCost (1 + sm.serialized.length) ≤ pa) (hslots_c : optAllocSlotsCost (1 + sm.serialized.length) ≤ sa)
    (hsp : rb.sp = spF) (hx19 : rb.x19 = storesPtr) (hx20 : rb.x20 = sretPtr)
    (hx21 : rb.x21 = BitVec.ofNat 64 lCap) (hx28 : rb.x28 = lPtr) (hsimd : RunSimdSaved rb0 rb) :
    ReachesAt onExit (pl.atomAddr cliRunAtom.id + 0x05c4#64) (pl.atomAddr cliRunAtom.id + 0x2c84#64)
      (SendSerPre ctx m rb spF sretPtr storesPtr lPtr pPtr lCap pCap st' (.signal sm addrs) pa sa remCap)
      (SendSerPost m rb0 spF sretPtr storesPtr pPtr pCap st' (.signal sm addrs) pa sa remCap) := by
  unfold ReachesAt; dsimp only [SendSerPre, SendSerPost, cmSerializedLen]; have hpl_d := hpl.storesDrop
  have v05f8 := hpl.hrm.no_veneers cliRunAtom.id 0x05f8; have v060c := hpl.hrm.no_veneers cliRunAtom.id 0x060c
  have v0620 := hpl.hrm.no_veneers cliRunAtom.id 0x0620; have v0638 := hpl.hrm.no_veneers cliRunAtom.id 0x0638
  have v0f60 := hpl.hrm.no_veneers cliRunAtom.id 0x0f60
  have hrb : rb = { rb with sp := spF, x19 := storesPtr, x20 := sretPtr, x21 := BitVec.ofNat 64 lCap, x28 := lPtr } := by
    cases rb; dsimp only at hsp hx19 hx20 hx21 hx28; rw [hsp, hx19, hx20, hx21, hx28]
  rw [hrb]; refine reaches_open_cm_signal m.Block (spF + 0x1750#64) sm addrs (by sep_frame; exact Entails.rfl) ?_
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_open_vec_raw m.Block (spF + 0x1758#64) sm.pqRatchet (by sep_frame; exact Entails.rfl) fun pqCap pqPtr _ _ _ _ _ => ?_
  refine reaches_open_boxSlice_raw m.Block (spF + 0x1770#64) sm.ciphertext (by sep_frame; exact Entails.rfl) fun ctPtr _ _ _ _ => ?_
  sep_rw [open_boxSlice_keep m.Block (spF + 0x1780#64) sm.serialized]; sym_open_inv as ⟨serPtr, _, _, hser_ne, hser_bnd⟩
  refine reaches_mat_uninit (spF + 0x2a0#64) 1 (by sep_frame; exact Entails.rfl) fun tagPad htagPad => ?_
  rcases List.length_eq_one_iff.mp htagPad with ⟨tagB0, rfl⟩
  rw [ptsToUninit_add (addr := spF + 0x4d0#64) (m := 32) (n := 312) (by decide), ptsToUninit_add (addr := spF + 0x4d0#64) (m := 16) (n := 16) (by decide),
      ptsToUninit_add (addr := spF + 0x4d0#64) (m := 8) (n := 8) (by decide), ptsToUninit_add (addr := (spF + 0x4d0#64) + 16#64) (m := 8) (n := 8) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]; sym_steps to 0x05f8
  rcases concat_bounds hsp_al hsp_bnd with ⟨b208, b4d0, h2a0_1⟩
  have hpure_cc : (spF + 0x208#64).toNat + 24 ≤ 2 ^ 64 ∧ (spF + 0x4d0#64).toNat + 32 ≤ 2 ^ 64 ∧
      (spF + 0x2a0#64).toNat + ([2#8] : List (BitVec 8)).length ≤ 2 ^ 64 ∧ serPtr.toNat + sm.serialized.length ≤ 2 ^ 64 ∧
      ([2#8] : List (BitVec 8)).length + sm.serialized.length ≤ MAX_MALLOC_REQ ∧
      optAllocPhysCost (([2#8] : List (BitVec 8)).length + sm.serialized.length) ≤ pa ∧
      optAllocSlotsCost (([2#8] : List (BitVec 8)).length + sm.serialized.length) ≤ sa := ⟨b208, b4d0, h2a0_1, hser_bnd, hreq, hphys_c, hslots_c⟩
  sym_call (cli_slice_concat2_atom_ok m (spF + 0x208#64) (spF + 0x4d0#64) (spF + 0x2a0#64) serPtr
    .full .full .full [2#8] sm.serialized pa sa hpl.parse (cliAllLoadedCtx_to_parse hctx) hrt hm)
  have hcs_cc := ‹CalleeSavedPreserved _ _›; sym_bind_regs rbC; have hsimd_cc : RunSimdSaved rb0 rbC := runSimdSaved_step hcs_cc hsimd
  refine reaches_reclaim_concat_args spF (spF + 0x2a0#64) (spF + 0x2a0#64) 1#64 serPtr (BitVec.ofNat 64 sm.serialized.length) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64_2 (spF + 0x1780#64) serPtr (BitVec.ofNat 64 sm.serialized.length) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_box_to_raw m.Block serPtr sm.serialized hser_ne (by sep_frame; exact Entails.rfl) ?_
  let pa1 := pa - optAllocPhysCost (1 + sm.serialized.length); let sa1 := sa - optAllocSlotsCost (1 + sm.serialized.length)
  have h1 : ReachesAt onExit (pl.atomAddr cliRunAtom.id + 0x05fc#64) (pl.atomAddr cliRunAtom.id + 0x0610#64)
      (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rbC ∗ StackBelow spF remCap ∗
        ptsToU64 (spF + 0x1770#64) .full ctPtr ∗ ptsToU64 (spF + 0x1778#64) .full (BitVec.ofNat 64 sm.ciphertext.length) ∗
        RawHeapBuf m.Block sm.ciphertext.length ctPtr ∗ m.Heap pa1 sa1)
      (∃ₛ r1 : MachineRegs, ⌜SigKeep spF storesPtr sretPtr lCap serPtr sm.serialized.length lPtr rb0 r1⌝ ∗
        ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn r1 ∗ StackBelow spF remCap ∗ ptsToUninit (spF + 0x1770#64) 16 ∗ m.Heap pa1 sa1) := by
    unfold ReachesAt; sym_steps to 0x0600; sym_branch hcbzCt
    · rw [(ofNat64_eq_zero_iff (by omega)).mp hcbzCt, rawHeapBuf_zero]
      refine reaches_forget_u64_2 (spF + 0x1770#64) ctPtr 0#64 (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      sym_bind_regs r1; have hk1 : SigKeep spF storesPtr sretPtr lCap serPtr sm.serialized.length lPtr rb0 r1 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hsimd_cc⟩
      sym_pack_post [r1]
    · have hnz : sm.ciphertext.length ≠ 0 := fun h0 => by rw [h0] at hcbzCt; simp at hcbzCt
      refine reaches_raw_ne_zero m.Block ctPtr hnz (by sep_frame; exact Entails.rfl) fun _ => ?_
      sym_steps to 0x060c; sym_call (dealloc_no_refund_in_runtime_ctx m ctPtr sm.ciphertext.length pa1 sa1 hpl_d hrt hm)
      have hcs1 := ‹CalleeSavedPreserved _ _›; sym_bind_regs r1
      have hk1 : SigKeep spF storesPtr sretPtr lCap serPtr sm.serialized.length lPtr rb0 r1 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, runSimdSaved_step hcs1 hsimd_cc⟩
      refine reaches_forget_u64_2 (spF + 0x1770#64) ctPtr (BitVec.ofNat 64 sm.ciphertext.length) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      sym_pack_post [r1]
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl) h1 ?_
  sym_open_inv as ⟨r1, hk1⟩; rcases hk1 with ⟨hsp1, hx19_1, hx20_1, hx21_1, hx23_1, hx24_1, hx28_1, hsimd1⟩
  have h2 : ReachesAt onExit (pl.atomAddr cliRunAtom.id + 0x0610#64) (pl.atomAddr cliRunAtom.id + 0x0624#64)
      (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn r1 ∗ StackBelow spF remCap ∗
        ptsToU64 (spF + 0x1758#64) .full (BitVec.ofNat 64 pqCap) ∗ ptsToU64 (spF + 0x1760#64) .full pqPtr ∗
        ptsToU64 (spF + 0x1768#64) .full (BitVec.ofNat 64 sm.pqRatchet.length) ∗ RawHeapBuf m.Block pqCap pqPtr ∗ m.Heap pa1 sa1)
      (∃ₛ r2 : MachineRegs, ⌜SigKeep spF storesPtr sretPtr lCap serPtr sm.serialized.length lPtr rb0 r2⌝ ∗
        ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn r2 ∗ StackBelow spF remCap ∗ ptsToUninit (spF + 0x1758#64) 24 ∗ m.Heap pa1 sa1) := by
    unfold ReachesAt
    have hr1 : r1 = { r1 with sp := spF, x19 := storesPtr, x20 := sretPtr, x21 := BitVec.ofNat 64 lCap,
                              x23 := serPtr, x24 := BitVec.ofNat 64 sm.serialized.length, x28 := lPtr } := by
      cases r1; dsimp only at hsp1 hx19_1 hx20_1 hx21_1 hx23_1 hx24_1 hx28_1; rw [hsp1, hx19_1, hx20_1, hx21_1, hx23_1, hx24_1, hx28_1]
    rw [hr1]; sym_steps to 0x0614; sym_branch hcbzPq
    · have hz : pqCap = 0 := (ofNat64_eq_zero_iff (by omega)).mp hcbzPq; subst hz; rw [rawHeapBuf_zero]
      refine reaches_forget_u64_3 (spF + 0x1758#64) 0#64 pqPtr (BitVec.ofNat 64 sm.pqRatchet.length) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      sym_bind_regs r2; have hk2 : SigKeep spF storesPtr sretPtr lCap serPtr sm.serialized.length lPtr rb0 r2 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hsimd1⟩
      sym_pack_post [r2]
    · have hnz : pqCap ≠ 0 := fun h0 => by subst h0; simp at hcbzPq
      refine reaches_raw_ne_zero m.Block pqPtr hnz (by sep_frame; exact Entails.rfl) fun _ => ?_
      sym_steps to 0x0620; sym_call (dealloc_no_refund_in_runtime_ctx m pqPtr pqCap pa1 sa1 hpl_d hrt hm)
      have hcs2 := ‹CalleeSavedPreserved _ _›; sym_bind_regs r2
      have hk2 : SigKeep spF storesPtr sretPtr lCap serPtr sm.serialized.length lPtr rb0 r2 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, runSimdSaved_step hcs2 hsimd1⟩
      refine reaches_forget_u64_3 (spF + 0x1758#64) (BitVec.ofNat 64 pqCap) pqPtr (BitVec.ofNat 64 sm.pqRatchet.length) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      sym_pack_post [r2]
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl) h2 ?_
  sym_open_inv as ⟨r2, hk2⟩; rcases hk2 with ⟨hsp2, hx19_2, hx20_2, hx21_2, hx23_2, hx24_2, hx28_2, hsimd2⟩
  have h3 : ReachesAt onExit (pl.atomAddr cliRunAtom.id + 0x0624#64) (pl.atomAddr cliRunAtom.id + 0x063c#64)
      (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn r2 ∗ StackBelow spF remCap ∗ OptBoxSliceOwn m.Block (spF + 0x17b0#64) .full addrs ∗ m.Heap pa1 sa1)
      (∃ₛ r3 : MachineRegs, ⌜SigKeep spF storesPtr sretPtr lCap serPtr sm.serialized.length lPtr rb0 r3⌝ ∗
        ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn r3 ∗ StackBelow spF remCap ∗ ptsToUninit (spF + 0x17b0#64) 16 ∗ m.Heap pa1 sa1) := by
    unfold ReachesAt
    have hr2 : r2 = { r2 with sp := spF, x19 := storesPtr, x20 := sretPtr, x21 := BitVec.ofNat 64 lCap,
                              x23 := serPtr, x24 := BitVec.ofNat 64 sm.serialized.length, x28 := lPtr } := by
      cases r2; dsimp only at hsp2 hx19_2 hx20_2 hx21_2 hx23_2 hx24_2 hx28_2; rw [hsp2, hx19_2, hx20_2, hx21_2, hx23_2, hx24_2, hx28_2]
    rw [hr2]; cases addrs with
    | none =>
      dsimp only [OptBoxSliceOwn]; sym_open_inv as ⟨tail8, _, htail8⟩
      simp only [BitVec.add_assoc, BitVec.reduceAdd]; sym_steps to 0x063c; dsimp only [ptsToU64]
      refine reaches_forget_ptsTo (spF + 0x17b0#64) 8 (by sep_frame; exact Entails.rfl) rfl ?_
      refine reaches_forget_ptsTo (spF + 0x17b8#64) 8 (by sep_frame; exact Entails.rfl) htail8 ?_
      refine reaches_merge_uninit (spF + 0x17b0#64) 8 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      sym_bind_regs r3; have hk3 : SigKeep spF storesPtr sretPtr lCap serPtr sm.serialized.length lPtr rb0 r3 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hsimd2⟩
      sym_pack_post [r3]
    | some aBs =>
      dsimp only [OptBoxSliceOwn]
      refine reaches_open_boxSlice_raw m.Block (spF + 0x17b0#64) aBs (by sep_frame; exact Entails.rfl) fun aPtr _ _ ha_ne _ => ?_
      simp only [BitVec.add_assoc, BitVec.reduceAdd]; sym_steps to 0x0628; sym_branch hcbzA0
      · exfalso; exact ha_ne (beq_iff_eq.mp hcbzA0)
      · sym_steps to 0x0630; sym_branch hcbzA1
        · rw [(ofNat64_eq_zero_iff (by omega)).mp hcbzA1, rawHeapBuf_zero]
          refine reaches_forget_u64_2 (spF + 0x17b0#64) aPtr 0#64 (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
          sym_bind_regs r3; have hk3 : SigKeep spF storesPtr sretPtr lCap serPtr sm.serialized.length lPtr rb0 r3 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hsimd2⟩
          sym_pack_post [r3]
        · have hnz : aBs.length ≠ 0 := fun h0 => by rw [h0] at hcbzA1; simp at hcbzA1
          refine reaches_raw_ne_zero m.Block aPtr hnz (by sep_frame; exact Entails.rfl) fun _ => ?_
          sym_steps to 0x0638; sym_call (dealloc_no_refund_in_runtime_ctx m aPtr aBs.length pa1 sa1 hpl_d hrt hm)
          have hcs3 := ‹CalleeSavedPreserved _ _›; sym_bind_regs r3
          have hk3 : SigKeep spF storesPtr sretPtr lCap serPtr sm.serialized.length lPtr rb0 r3 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, runSimdSaved_step hcs3 hsimd2⟩
          refine reaches_forget_u64_2 (spF + 0x17b0#64) aPtr (BitVec.ofNat 64 aBs.length) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
          sym_pack_post [r3]
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl) h3 ?_
  sym_open_inv as ⟨r3, hk3⟩; rcases hk3 with ⟨hsp3, hx19_3, hx20_3, hx21_3, hx23_3, hx24_3, hx28_3, hsimd3⟩
  refine reaches_merge_uninit (spF + 0x1750#64) 8 24 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x1750#64) 32 16 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x1750#64) 48 16 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x1750#64) 64 32 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x1750#64) 96 16 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x1750#64) 112 136 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  have hr3 : r3 = { r3 with sp := spF, x19 := storesPtr, x20 := sretPtr, x21 := BitVec.ofNat 64 lCap,
                            x23 := serPtr, x24 := BitVec.ofNat 64 sm.serialized.length, x28 := lPtr } := by
    cases r3; dsimp only at hsp3 hx19_3 hx20_3 hx21_3 hx23_3 hx24_3 hx28_3; rw [hsp3, hx19_3, hx20_3, hx21_3, hx23_3, hx24_3, hx28_3]
  rw [hr3]; sym_branch hcbzSer
  · have hraw0 : RawHeapBuf m.Block sm.serialized.length serPtr = emp := by
      rw [(ofNat64_eq_zero_iff (by omega)).mp hcbzSer, rawHeapBuf_zero]
    rw [hraw0]; sym_bind_regs r4
    exact reaches_bind_framed (by sep_frame; exact Entails.rfl)
      (run_ok_cleanup_0f64_at m rb0 r4 spF sretPtr storesPtr lPtr pPtr lCap pCap
        st' ([2#8] ++ sm.serialized) pa1 sa1 remCap hpl.hrm hpl_d hrt hm hsp_al hsp_bnd hsret hstores
        hfree hl63 hp63 rfl rfl rfl rfl rfl hsimd3)
      (by sym_open_inv as ⟨rb1, h1, h2⟩; dsimp only [encodeSendWire, List.singleton_append]; sym_pack_post [rb1])
  · have hnz : sm.serialized.length ≠ 0 := fun h0 => by rw [h0] at hcbzSer; simp at hcbzSer
    refine reaches_raw_ne_zero m.Block serPtr hnz (by sep_frame; exact Entails.rfl) fun _ => ?_
    sym_steps to 0x0f60; sym_call (dealloc_no_refund_in_runtime_ctx m serPtr sm.serialized.length pa1 sa1 hpl_d hrt hm)
    have hcs4 := ‹CalleeSavedPreserved _ _›; sym_bind_regs r4
    exact reaches_bind_framed (by sep_frame; exact Entails.rfl)
      (run_ok_cleanup_0f64_at m rb0 r4 spF sretPtr storesPtr lPtr pPtr lCap pCap
        st' ([2#8] ++ sm.serialized) pa1 sa1 remCap hpl.hrm hpl_d hrt hm hsp_al hsp_bnd hsret hstores
        hfree hl63 hp63 rfl rfl rfl rfl rfl (runSimdSaved_step hcs4 hsimd3))
      (by sym_open_inv as ⟨rb1, h1, h2⟩; dsimp only [encodeSendWire, List.singleton_append]; sym_pack_post [rb1])

set_option maxHeartbeats 400000 in
private theorem run_send_prekey_0ed0_at {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (rb0 rb : MachineRegs) (spF sretPtr storesPtr lPtr pPtr : BitVec 64) (lCap pCap : Nat) (st' : StoresState) (pm : PreKeySignalMessage) (innerAddrs : Option (List (BitVec 8))) (pa sa remCap : Nat)
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp_al : spF.toNat % 16 = 0) (hsp_bnd : spF.toNat + 10736 ≤ 2 ^ 64) (hsret : sretPtr.toNat + 344 ≤ 2 ^ 64) (hstores : storesPtr.toNat + 320 ≤ 2 ^ 64)
    (hstack_c : 96 + m.mallocStackNeed ≤ remCap) (hstack_d : 32 + m.freeStackNeed ≤ remCap) (hl63 : lCap < 2 ^ 63) (hp63 : pCap < 2 ^ 63)
    (hreq : 1 + pm.serialized.length ≤ MAX_MALLOC_REQ) (hphys_c : optAllocPhysCost (1 + pm.serialized.length) ≤ pa) (hslots_c : optAllocSlotsCost (1 + pm.serialized.length) ≤ sa)
    (hsp : rb.sp = spF) (hx19 : rb.x19 = storesPtr) (hx20 : rb.x20 = sretPtr) (hx21 : rb.x21 = BitVec.ofNat 64 lCap) (hx28 : rb.x28 = lPtr) (hsimd : RunSimdSaved rb0 rb) :
    ReachesAt onExit (pl.atomAddr cliRunAtom.id + 0x0ed0#64) (pl.atomAddr cliRunAtom.id + 0x2c84#64)
      (SendSerPre ctx m rb spF sretPtr storesPtr lPtr pPtr lCap pCap st' (.preKey pm innerAddrs) pa sa remCap)
      (SendSerPost m rb0 spF sretPtr storesPtr pPtr pCap st' (.preKey pm innerAddrs) pa sa remCap) := by
  unfold ReachesAt; dsimp only [SendSerPre, SendSerPost, CiphertextMessageOwn, PreKeySignalMessageOwn, cmSerializedLen]
  have v0f04 := hpl.hrm.no_veneers cliRunAtom.id 0x0f04; have v0f10 := hpl.hrm.no_veneers cliRunAtom.id 0x0f10
  have hrb : rb = { rb with sp := spF, x19 := storesPtr, x20 := sretPtr, x21 := BitVec.ofNat 64 lCap, x28 := lPtr } := by
    cases rb; dsimp only at hsp hx19 hx20 hx21 hx28; rw [hsp, hx19, hx20, hx21, hx28]
  rw [hrb]; sym_open_inv as ⟨pad7, h1750_bnd, hpad7⟩; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sep_rw [open_boxSlice_keep m.Block (spF + 0x17d0#64) pm.serialized]; sym_open_inv as ⟨serPtr, h17d0_16, hser63, hser_ne, hser_bnd⟩
  refine reaches_mat_uninit (spF + 0x2a0#64) 1 (by sep_frame; exact Entails.rfl) fun tagPad htagPad => ?_
  rcases List.length_eq_one_iff.mp htagPad with ⟨tagB0, rfl⟩
  rw [ptsToUninit_add (addr := spF + 0x4d0#64) (m := 32) (n := 312) (by decide), ptsToUninit_add (addr := spF + 0x4d0#64) (m := 16) (n := 16) (by decide),
      ptsToUninit_add (addr := spF + 0x4d0#64) (m := 8) (n := 8) (by decide), ptsToUninit_add (addr := (spF + 0x4d0#64) + 16#64) (m := 8) (n := 8) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]; sym_steps to 0x0f04; rcases concat_bounds hsp_al hsp_bnd with ⟨b208, b4d0, h2a0_1⟩
  have hpure_cc : (spF + 0x208#64).toNat + 24 ≤ 2 ^ 64 ∧ (spF + 0x4d0#64).toNat + 32 ≤ 2 ^ 64 ∧
      (spF + 0x2a0#64).toNat + ([3#8] : List (BitVec 8)).length ≤ 2 ^ 64 ∧ serPtr.toNat + pm.serialized.length ≤ 2 ^ 64 ∧
      ([3#8] : List (BitVec 8)).length + pm.serialized.length ≤ MAX_MALLOC_REQ ∧ optAllocPhysCost (([3#8] : List (BitVec 8)).length + pm.serialized.length) ≤ pa ∧
      optAllocSlotsCost (([3#8] : List (BitVec 8)).length + pm.serialized.length) ≤ sa := ⟨b208, b4d0, h2a0_1, hser_bnd, hreq, hphys_c, hslots_c⟩
  sym_call (cli_slice_concat2_atom_ok m (spF + 0x208#64) (spF + 0x4d0#64) (spF + 0x2a0#64) serPtr .full .full .full [3#8] pm.serialized pa sa hpl.parse (cliAllLoadedCtx_to_parse hctx) hrt hm)
  have hcs_cc := ‹CalleeSavedPreserved _ _›; sym_bind_regs rbC; have hsimd_cc : RunSimdSaved rb0 rbC := runSimdSaved_step hcs_cc hsimd
  refine reaches_reclaim_concat_args spF (spF + 0x2a0#64) (spF + 0x2a0#64) 1#64 serPtr (BitVec.ofNat 64 pm.serialized.length) (by sep_frame; exact Entails.rfl) ?_
  have hclose_pksm :
      (SignalMessageOwn m.Block (spF + 0x1750#64) .full pm.message innerAddrs ∗ OptPreKeyIdAt (spF + 0x17c8#64) .full pm.preKeyId ∗
        ptsToU64 (spF + 0x17d0#64) .full serPtr ∗ ptsToU64 (spF + 0x17d8#64) .full (BitVec.ofNat 64 pm.serialized.length) ∗
        ptsTo serPtr .full pm.serialized ∗ (if pm.serialized.length = 0 then emp else m.Block serPtr pm.serialized.length) ∗
        OptKyberPayloadOwn m.Block (spF + 0x17e0#64) .full pm.kyberPayload ∗ PublicKeyAt (spF + 0x17f8#64) .full pm.baseKey ∗
        IdentityKeyAt (spF + 0x1818#64) .full pm.identityKey ∗ ptsToU32 (spF + 0x1838#64) .full pm.registrationId ∗
        ptsToU32 (spF + 0x183c#64) .full pm.signedPreKeyId ∗ ptsToU8 (spF + 0x1840#64) .full pm.messageVersion ∗ ptsTo (spF + 0x1841#64) .full pad7) ⊢
      LibsignalBinary.Proofs.Cli.StoresDrop1.PreKeySignalMessageOwn m.Block (spF + 0x1750#64) .full pm innerAddrs := by
    rw [← pksmOwn_eq_drop]
    have hclose_ser : (ptsToU64 (spF + 0x17d0#64) .full serPtr ∗ ptsToU64 (spF + 0x17d8#64) .full (BitVec.ofNat 64 pm.serialized.length) ∗
        ptsTo serPtr .full pm.serialized ∗ (if pm.serialized.length = 0 then emp else m.Block serPtr pm.serialized.length)) ⊢
        RustBoxSliceOwn m.Block (spF + 0x17d0#64) .full pm.serialized := by
      unfold RustBoxSliceOwn; refine Entails.trans ?_ (sepExists_intro _ serPtr)
      refine pure_sepConj_intro_left ⟨h17d0_16, hser63, hser_ne, hser_bnd⟩ ?_; simp only [BitVec.add_assoc, BitVec.reduceAdd]
      by_cases hz : pm.serialized.length = 0 <;> simp only [hz, ↓reduceIte] <;> sep_cancel
    unfold PreKeySignalMessageOwn; refine Entails.trans ?_ (sepExists_intro _ pad7)
    refine pure_sepConj_intro_left ⟨h1750_bnd, hpad7⟩ ?_; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_rw [hclose_ser]; sep_cancel
  sep_rw [hclose_pksm]
  let pa1 := pa - optAllocPhysCost (1 + pm.serialized.length); let sa1 := sa - optAllocSlotsCost (1 + pm.serialized.length)
  sym_steps to 0x0f10
  sym_call (cli_drop_glue_pre_key_signal_message_atom_ok m (spF + 0x1750#64) pm innerAddrs pa1 sa1 hpl.storesDrop (cliAllLoadedCtx_to_storesDrop hctx) hrt hm)
  have hcs_d := ‹CalleeSavedPreserved _ _›; sym_step; sym_bind_regs rbD
  exact reaches_bind_framed (by sep_frame; exact Entails.rfl)
    (run_ok_cleanup_0f64_at m rb0 rbD spF sretPtr storesPtr lPtr pPtr lCap pCap
      st' ([3#8] ++ pm.serialized) pa1 sa1 remCap hpl.hrm hpl.storesDrop hrt hm hsp_al hsp_bnd hsret hstores
      (by omega) hl63 hp63 rfl rfl rfl rfl rfl (runSimdSaved_step hcs_d hsimd_cc))
    (by sym_open_inv as ⟨rb1, h1, h2⟩; dsimp only [encodeSendWire, List.singleton_append]; sym_pack_post [rb1])

/-! ## 4. Live `me = some (lName, lDev)` `Call::Send` Arm (`+0x04b8..+0x2c84`) -/

set_option maxHeartbeats 400000 in
private theorem run_reloc_cm_051c_at {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (block : BitVec 64 → Nat → SepProp) (rb0 rb : MachineRegs) (spF storesPtr sretPtr lPtr : BitVec 64)
    (lCap remCap : Nat) (cm : CiphertextMessageVal) (hsp_al : spF.toNat % 16 = 0) (h1750_bnd : (spF + 0x1750#64).toNat + 248 ≤ 2 ^ 64)
    (hsp : rb.sp = spF) (hx19 : rb.x19 = storesPtr) (hx20 : rb.x20 = sretPtr) (hx21 : rb.x21 = BitVec.ofNat 64 lCap)
    (hx22 : rb.x22 = spF + 0x4d0#64) (hx26 : rb.x26 = spF + 0x4d0#64) (hx27 : rb.x27 = spF + 0x1750#64) (hx28 : rb.x28 = lPtr)
    (hsimd : RunSimdSaved rb0 rb) :
    ReachesAt onExit (pl.atomAddr cliRunAtom.id + 0x051c#64)
      (pl.atomAddr cliRunAtom.id + match cm with | .signal _ _ => 0x05c4#64 | .preKey _ _ => 0x0ed0#64)
      (CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb ∗ StackBelow spF remCap ∗
        CiphertextMessageOwn block (spF + 0x4d0#64) .full cm ∗ ptsToUninit (spF + 0x1750#64) 248)
      (∃ₛ rbC : MachineRegs, ⌜rbC.sp = spF ∧ rbC.x19 = storesPtr ∧ rbC.x20 = sretPtr ∧ rbC.x21 = BitVec.ofNat 64 lCap ∧ rbC.x28 = lPtr ∧ RunSimdSaved rb0 rbC⌝ ∗
        CodeAtomLoaded cliRunAtom pl ∗ regsOwn rbC ∗ StackBelow spF remCap ∗
        ptsToUninit (spF + 0x4d0#64) 248 ∗ CiphertextMessageOwn block (spF + 0x1750#64) .full cm) := by
  unfold ReachesAt
  have hrb : rb = { rb with sp := spF, x19 := storesPtr, x20 := sretPtr, x21 := BitVec.ofNat 64 lCap,
                            x22 := spF + 0x4d0#64, x26 := spF + 0x4d0#64, x27 := spF + 0x1750#64, x28 := lPtr } := by
    cases rb; dsimp only at hsp hx19 hx20 hx21 hx22 hx26 hx27 hx28; rw [hsp, hx19, hx20, hx21, hx22, hx26, hx27, hx28]
  rw [hrb]; sep_rw [cmOwn_detach block (spF + 0x4d0#64) cm]; sym_open_inv as ⟨bs248, _, hbs248, hcm_tag⟩
  rw [ptsToUninit_add (addr := spF + 0x1750#64) (m := 8) (n := 240) (by decide), ptsToUninit_add (m := 16) (n := 224) (by decide),
      ptsToUninit_add (m := 16) (n := 208) (by decide), ptsToUninit_add (m := 16) (n := 192) (by decide), ptsToUninit_add (m := 16) (n := 176) (by decide),
      ptsToUninit_add (m := 16) (n := 160) (by decide), ptsToUninit_add (m := 16) (n := 144) (by decide), ptsToUninit_add (m := 16) (n := 128) (by decide),
      ptsToUninit_add (m := 16) (n := 112) (by decide), ptsToUninit_add (m := 16) (n := 96) (by decide), ptsToUninit_add (m := 16) (n := 80) (by decide),
      ptsToUninit_add (m := 16) (n := 64) (by decide), ptsToUninit_add (m := 16) (n := 48) (by decide), ptsToUninit_add (m := 16) (n := 32) (by decide),
      ptsToUninit_add (m := 16) (n := 16) (by decide)]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hw0 := readSlice0_8_word64 (bs := bs248) (by clear * - hbs248; omega); have hne_err := cm_w0_ne_err (cm := cm) hcm_tag
  sym_steps to 0x0524; sym_branch hb1
  · exfalso; rw [hw0] at hb1; exact hne_err.1 (beq_iff_eq.mp hb1)
  · sym_steps to 0x052c; sym_branch hb2
    · exfalso; rw [hw0] at hb2; exact hne_err.2 (beq_iff_eq.mp hb2)
    · sym_steps to 0x05bc
      refine reaches_forget_ptsTo (spF + 0x4d0#64) 248 (by sep_frame; exact Entails.rfl) hbs248 ?_
      have hjoin := join_copied_248 h1750_bnd hbs248; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hjoin
      refine Reaches.mono_pre (P' := ptsTo (spF + 0x1750#64) .full bs248 ∗ _)
        (by rw [← hjoin]; dsimp (config := { failIfUnchanged := false }) only [ptsToU64, ptsToU128]; sep_frame; exact Entails.rfl) ?_
      sep_rw [cmOwn_reattach block (dst := spF + 0x1750#64) (cm := cm) (bs248 := bs248) h1750_bnd]
      cases cm with
      | signal sm addrs =>
        sym_branch hb3
        · exfalso; rw [hw0, hcm_tag] at hb3; revert hb3; decide
        · sym_branch hb4
          · exfalso; rw [hw0, hcm_tag] at hb4; revert hb4; decide
          · sym_bind_regs rbC; sym_pack_post [rbC]
      | preKey pm innerAddrs =>
        rcases hcm_tag with ⟨cmCap, hcmCap63, hcm_w0⟩; have hmsb := cap_msb_false hcmCap63
        sym_branch hb3
        · exfalso; rw [hw0, hcm_w0, hmsb] at hb3; simp only [Bool.false_eq_true, ↓reduceIte] at hb3; revert hb3; decide
        · sym_branch hb4
          · sym_bind_regs rbC; sym_pack_post [rbC]
          · exfalso; rw [hw0, hcm_w0, hmsb] at hb4; simp only [Bool.false_eq_true, ↓reduceIte] at hb4; revert hb4; decide

set_option maxHeartbeats 400000 in
private theorem run_send_post_enc_051c_at {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (ops : CliProtocolModelOps) (hops : CliHrmModelOps)
    (rb0 rbE : MachineRegs) (spF sretPtr callPtr storesPtr inputPtr nextPtr lPtr : BitVec 64)
    (lCap : Nat) (padMe7 : List (BitVec 8)) (dqIn dqFs dqTape : Dfrac) (entries : FsPath → Option FsEntry)
    (rName : List (BitVec 8)) (rDev : BitVec 8) (lName : List (BitVec 8)) (lDev : BitVec 8)
    (st : StoresState) (input tape : List (BitVec 8)) (paCur saCur physAvail slotsAvail remCap : Nat)
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp_al : spF.toNat % 16 = 0) (hsp_bnd : spF.toNat + 10736 ≤ 2 ^ 64) (h1750_bnd : (spF + 0x1750#64).toNat + 248 ≤ 2 ^ 64)
    (hsret : sretPtr.toNat + 344 ≤ 2 ^ 64) (hstores : storesPtr.toNat + 320 ≤ 2 ^ 64)
    (hin_lt : input.length < 2 ^ 30) (hl63 : lCap < 2 ^ 63) (hstack : 96 + m.mallocStackNeed + m.freeStackNeed ≤ remCap)
    (hme : resolveOwnAddress? entries st.identityOwn = some (lName, lDev))
    (henc_len : ∀ cm c1 c2 c3, hops.encEval entries input rName rDev lName lDev st.identityOwn st.identityPeers st.sessions tape = .ok (cm, c1, c2, c3) → cmSerializedLen cm ≤ input.length + 65536)
    (hpa_in : hops.hrmPhys input.length + (1200000 + (input.length + 65537)) ≤ paCur) (hsa_in : hops.hrmSlots input.length + 32 ≤ saCur)
    (hpa_fl : physAvail - cliRunPhys ops hops input.length ≤ paCur - hops.hrmPhys input.length - (1200000 + (input.length + 65537)))
    (hsa_fl : slotsAvail - cliRunSlots ops hops input.length ≤ saCur - hops.hrmSlots input.length - 32)
    (hsp : rbE.sp = spF) (hx19 : rbE.x19 = storesPtr) (hx20 : rbE.x20 = sretPtr) (hx21 : rbE.x21 = BitVec.ofNat 64 lCap)
    (hx22 : rbE.x22 = spF + 0x4d0#64) (hx26 : rbE.x26 = spF + 0x4d0#64) (hx27 : rbE.x27 = spF + 0x1750#64) (hx28 : rbE.x28 = lPtr)
    (hsimd_enc : RunSimdSaved rb0 rbE) :
    Reaches onExit (pl.atomAddr cliRunAtom.id + 0x051c#64)
      (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rbE ∗ StackBelow spF remCap ∗
        (HrmSpecs.ratchetEncryptSpec m hops emp (spF + 0x4d0#64) inputPtr (spF + 0x320#64) (spF + 0x23b0#64)
          (storesPtr + 240#64) storesPtr nextPtr dqIn .full (.own Qp.half) dqFs dqTape .full
          entries input rName rDev lName lDev st.identityOwn st.identityPeers st.sessions tape paCur saCur).post { rbE with sp := spF } rbE ∗
        ptsToUninit (spF + 0x1d0#64) 16 ∗ ptsToUninit (spF + 0x208#64) 24 ∗ ptsToUninit (spF + 0x2a0#64) 1 ∗
        ptsToUninit (spF + 0x5c8#64) 96 ∗ ptsToUninit (spF + 0x1750#64) 248 ∗
        LibsignalBinary.Proofs.Cli.MainRunReloc2.CliAddrHalfWitness m.Block (spF + 0x23b0#64) lCap lPtr lName lDev padMe7 ∗
        SendFrameGap spF ∗ ptsToUninit callPtr 56 ∗ ptsToUninit sretPtr 344 ∗
        LibsignalBinary.Proofs.Cli.MainRunReloc2.StoresRest5 pl m.Block storesPtr st)
      (fun pc' => ⌜pc' = pl.atomAddr cliRunAtom.id + 0x2c84#64⌝ ∗ ∃ₛ rb1 : MachineRegs, ⌜rb1.sp = spF ∧ RunSimdSaved rb0 rb1⌝ ∗
        CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb1 ∗ StackBelow spF remCap ∗ ptsToUninit spF 10736 ∗
        RunSpecPost m sretPtr callPtr storesPtr inputPtr dqIn dqFs dqTape entries input
          (physAvail - cliRunPhys ops hops input.length) (slotsAvail - cliRunSlots ops hops input.length)
          (cliRunEval hops entries (.send rName rDev) st input tape)) := by
  have v0b88 := hpl.hrm.no_veneers cliRunAtom.id 0x0b88
  have hctx_mc : ctx ⊢ CodeAtomLoaded memcpyAtom pl := Entails.trans (cliAllLoadedCtx_to_mainCore hctx) (by unfold CliMainCoreLoadedCtx; sep_cancel)
  have hrbE : rbE = { rbE with sp := spF, x19 := storesPtr, x20 := sretPtr, x21 := BitVec.ofNat 64 lCap, x22 := spF + 0x4d0#64, x26 := spF + 0x4d0#64, x27 := spF + 0x1750#64, x28 := lPtr } := by
    cases rbE; dsimp only at hsp hx19 hx20 hx21 hx22 hx26 hx27 hx28; rw [hsp, hx19, hx20, hx21, hx22, hx26, hx27, hx28]
  dsimp only [HrmSpecs.ratchetEncryptSpec]
  cases henc : hops.encEval entries input rName rDev lName lDev st.identityOwn st.identityPeers st.sessions tape with
  | panic => dsimp only; exact Reaches.assert_pure (φ := False) (by sep_cancel) False.elim
  | err =>
    rw [hrbE]; dsimp only; sym_open_inv as ⟨paE, saE, c1, c2, c3, np', tp', hpaE, hsaE⟩; dsimp only [PollReadyCiphertextResultOwn]; sym_open_inv as ⟨tail192, _, htail192⟩
    refine reaches_forget_ptsTo spF 8 (by dsimp (config := { failIfUnchanged := false }) only [ptsToU64]; sep_frame; exact Entails.rfl) rfl ?_
    refine reaches_forget_ptsTo (spF + 8#64) 4 (by dsimp (config := { failIfUnchanged := false }) only [ptsToU32]; sep_frame; exact Entails.rfl) rfl ?_
    refine reaches_merge_uninit spF 8 4 (by decide) (by sep_frame; exact Entails.rfl) ?_; sep_rw [storesOwn_unsplit3 pl m.Block storesPtr st c1 c2 c3]
    refine reaches_cliAddr_unborrow_raw m.Block (spF + 0x23b0#64) lCap lPtr lName lDev padMe7 (by sep_frame; exact Entails.rfl) ?_
    refine reaches_open_cliAddr_raw m.Block (spF + 0x320#64) rName rDev (by sep_frame; exact Entails.rfl) fun pCap pPtr hp63 _ => ?_
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; sym_steps to 0x0b88; have hstk_sp : 32 + m.freeStackNeed ≤ remCap := by clear * - hstack; omega
    sym_call (cli_drop_glue_spe_any_atom_ok m (spF + 0x4d8#64) paE saE hpl.storesDrop (cliAllLoadedCtx_to_storesDrop hctx) hrt hm)
    have hcs_sp := ‹CalleeSavedPreserved _ _›; sym_bind_regs rbS
    refine reaches_forget_ptsTo (spF + 0x4d0#64) 8 (by dsimp (config := { failIfUnchanged := false }) only [ptsToU64]; sep_frame; exact Entails.rfl) rfl ?_
    refine reaches_merge_uninit2 (spF + 0x4d0#64) (spF + 0x4d8#64) 8 48 (by decide) (by bv_omega) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo (spF + 0x508#64) 192 (by sep_frame; exact Entails.rfl) htail192 ?_
    refine reaches_merge_uninit2 (spF + 0x4d0#64) (spF + 0x508#64) 56 192 (by decide) (by bv_omega) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit2 (spF + 0x4d0#64) (spF + 0x5c8#64) 248 96 (by decide) (by bv_omega) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_bind_framed (by sep_frame; exact Entails.rfl) (run_err_cleanup_0b8c_at m rb0 rbS spF sretPtr storesPtr lPtr pPtr lCap pCap
      { st with identityOwn := c1, identityPeers := c2, sessions := c3 } paE saE remCap hpl.storesDrop (cliAllLoadedCtx_to_storesDrop hctx) hrt hm
      hsp_al hsp_bnd hsret (by clear * - hstack; omega) hl63 hp63 rfl rfl rfl rfl rfl (runSimdSaved_step hcs_sp hsimd_enc)) ?_
    sym_open_inv as ⟨rb1, hsp1, hsimd1⟩; refine reaches_merge_send_frame spF (BitVec.ofNat 64 pCap) pPtr (by sep_frame; exact Entails.rfl) ?_
    rw [show cliRunEval hops entries (.send rName rDev) st input tape = .err by simp [cliRunEval, hme, henc]]
    have hpack := pack_runSpecPost_err m (sretPtr := sretPtr) (callPtr := callPtr) (storesPtr := storesPtr) (inputPtr := inputPtr) (np' := np')
      (dqIn := dqIn) (dqFs := dqFs) (dqTape := dqTape) (entries := entries) (input := input) (tp' := tp')
      (physFloor := physAvail - cliRunPhys ops hops input.length) (slotsFloor := slotsAvail - cliRunSlots ops hops input.length) (pa := paE) (sa := saE)
      (by clear * - hpa_fl hpaE; omega) (by clear * - hsa_fl hsaE; omega)
    dsimp only [RunPassthroughFrame] at hpack; refine Reaches.mono_pre (by sep_rw [hpack]; exact Entails.rfl) ?_; sym_pack_post [rb1]
  | ok val =>
    rcases val with ⟨cm, c1, c2, c3⟩; dsimp only; sym_open_inv as ⟨paO, saO, np', tp', hpaO, hsaO⟩; dsimp only [PollReadyCiphertextResultOwn]
    refine reaches_forget_ptsTo spF 8 (by dsimp (config := { failIfUnchanged := false }) only [ptsToU64]; sep_frame; exact Entails.rfl) rfl ?_
    refine reaches_forget_ptsTo (spF + 8#64) 4 (by dsimp (config := { failIfUnchanged := false }) only [ptsToU32]; sep_frame; exact Entails.rfl) rfl ?_
    refine reaches_merge_uninit spF 8 4 (by decide) (by sep_frame; exact Entails.rfl) ?_; sep_rw [storesOwn_unsplit3 pl m.Block storesPtr st c1 c2 c3]; sep_rw [hctx_mc]
    have hcm_len : cmSerializedLen cm ≤ input.length + 65536 := henc_len cm c1 c2 c3 henc
    have hcp := optAllocPhysCost_le_bound (req := 1 + cmSerializedLen cm) (bound := input.length + 65537) (by clear * - hcm_len; omega)
    have hcs := optAllocSlotsCost_le_32 (1 + cmSerializedLen cm)
    refine reaches_cliAddr_unborrow_raw m.Block (spF + 0x23b0#64) lCap lPtr lName lDev padMe7 (by sep_frame; exact Entails.rfl) ?_
    refine reaches_open_cliAddr_raw m.Block (spF + 0x320#64) rName rDev (by sep_frame; exact Entails.rfl) fun pCap pPtr hp63 _ => ?_
    refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
      (run_reloc_cm_051c_at m.Block rb0 rbE spF storesPtr sretPtr lPtr lCap remCap cm hsp_al h1750_bnd hsp hx19 hx20 hx21 hx22 hx26 hx27 hx28 hsimd_enc) ?_
    sym_open_inv as ⟨rbC, hspC, hx19C, hx20C, hx21C, hx28C, hsimdC⟩
    refine reaches_merge_uninit2 (spF + 0x4d0#64) (spF + 0x5c8#64) 248 96 (by decide) (by bv_omega) (by sep_frame; exact Entails.rfl) ?_
    let st' : StoresState := { st with identityOwn := c1, identityPeers := c2, sessions := c3 }
    have hfin : Reaches onExit (pl.atomAddr cliRunAtom.id + 0x2c84#64) (SendSerPost m rb0 spF sretPtr storesPtr pPtr pCap st' cm paO saO remCap ∗
        ptsToUninit spF 12 ∗ ptsToUninit (spF + 0x1d0#64) 16 ∗ ptsToUninit (spF + 0x330#64) 16 ∗ ptsToUninit (spF + 0x23b0#64) 32 ∗ SendFrameGap spF ∗
        RunPassthroughFrame pl callPtr inputPtr np' dqIn dqFs dqTape entries input tp')
        (fun pc' => ⌜pc' = pl.atomAddr cliRunAtom.id + 0x2c84#64⌝ ∗ ∃ₛ rb1 : MachineRegs, ⌜rb1.sp = spF ∧ RunSimdSaved rb0 rb1⌝ ∗
          CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb1 ∗ StackBelow spF remCap ∗ ptsToUninit spF 10736 ∗
          RunSpecPost m sretPtr callPtr storesPtr inputPtr dqIn dqFs dqTape entries input (physAvail - cliRunPhys ops hops input.length)
            (slotsAvail - cliRunSlots ops hops input.length) (cliRunEval hops entries (.send rName rDev) st input tape)) := by
      dsimp only [SendSerPost]; sym_open_inv as ⟨rb1, hsp1, hsimd1⟩; refine reaches_merge_send_frame spF (BitVec.ofNat 64 pCap) pPtr (by sep_frame; exact Entails.rfl) ?_
      rw [show cliRunEval hops entries (.send rName rDev) st input tape = .ok (st', encodeSendWire cm) by simp [cliRunEval, hme, henc, st']]
      have hpack := pack_runSpecPost_ok m (sretPtr := sretPtr) (callPtr := callPtr) (storesPtr := storesPtr) (inputPtr := inputPtr) (np' := np')
        (dqIn := dqIn) (dqFs := dqFs) (dqTape := dqTape) (entries := entries) (st' := st') (input := input) (out := encodeSendWire cm) (tp' := tp')
        (physFloor := physAvail - cliRunPhys ops hops input.length) (slotsFloor := slotsAvail - cliRunSlots ops hops input.length)
        (pa := paO - optAllocPhysCost (1 + cmSerializedLen cm)) (sa := saO - optAllocSlotsCost (1 + cmSerializedLen cm))
        (by clear * - hpa_fl hpaO hcp; omega) (by clear * - hsa_fl hsaO hcs; omega)
      refine Reaches.mono_pre (by sep_rw [hpack]; exact Entails.rfl) ?_; sym_pack_post [rb1]
    cases cm with
    | signal sm addrs =>
      dsimp only [cmSerializedLen] at hcp hcs
      exact reaches_bind_framed (by dsimp only [SendSerPre, RunPassthroughFrame]; sep_perm)
        (run_send_signal_05c4_at (ctx := ctx) m rb0 rbC spF sretPtr storesPtr lPtr pPtr lCap pCap st' sm addrs paO saO remCap hpl hctx hrt hm
          hsp_al hsp_bnd hsret hstores (by clear * - hstack; omega) (by clear * - hstack; omega) hl63 hp63 (concat_req_le_max hin_lt hcm_len)
          (by clear * - hpaO hpa_in hcp; omega) (by clear * - hsaO hsa_in hcs; omega) hspC hx19C hx20C hx21C hx28C hsimdC) hfin
    | preKey pm innerAddrs =>
      dsimp only [cmSerializedLen] at hcp hcs
      exact reaches_bind_framed (by dsimp only [SendSerPre, RunPassthroughFrame]; sep_perm)
        (run_send_prekey_0ed0_at (ctx := ctx) m rb0 rbC spF sretPtr storesPtr lPtr pPtr lCap pCap st' pm innerAddrs paO saO remCap hpl hctx hrt hm
          hsp_al hsp_bnd hsret hstores (by clear * - hstack; omega) (by clear * - hstack; omega) hl63 hp63 (concat_req_le_max hin_lt hcm_len)
          (by clear * - hpaO hpa_in hcp; omega) (by clear * - hsaO hsa_in hcs; omega) hspC hx19C hx20C hx21C hx28C hsimdC) hfin

set_option maxHeartbeats 400000 in
theorem run_send_some_04b8_of_enc_at {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx abortEnv : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (ops : CliProtocolModelOps) (hops : CliHrmModelOps)
    (henc : ∀ sr pp rp lp sp ip np dp dr dl df dt dsp ent pt rn rd ln ld c1 c2 c3 tp pa sa,
      AbiCallOk onExit (pl.symAddr ratchetEncryptSym) ctx
        (HrmSpecs.ratchetEncryptSpec m hops abortEnv sr pp rp lp sp ip np dp dr dl df dt dsp
          ent pt rn rd ln ld c1 c2 c3 tp pa sa))
    (rb0 rb : MachineRegs) (spF sretPtr callPtr storesPtr inputPtr nextPtr lPtr : BitVec 64)
    (lCap : Nat) (qTail : BitVec 128) (padMe7 : List (BitVec 8)) (dqIn dqFs dqTape : Dfrac) (entries : FsPath → Option FsEntry)
    (rName : List (BitVec 8)) (rDev : BitVec 8) (lName : List (BitVec 8)) (lDev : BitVec 8)
    (st : StoresState) (input tape : List (BitVec 8)) (paCur saCur physAvail slotsAvail remCap : Nat)
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp_nz : spF ≠ 0#64) (hsp_al : spF.toNat % 16 = 0) (hsp_bnd : spF.toNat + 10736 ≤ 2 ^ 64)
    (_hsret_nz : sretPtr ≠ 0#64) (_hsret_al : sretPtr.toNat % 8 = 0) (hsret : sretPtr.toNat + 344 ≤ 2 ^ 64)
    (hstores_nz : storesPtr ≠ 0#64) (hstores_al : storesPtr.toNat % 8 = 0) (hstores : storesPtr.toNat + 320 ≤ 2 ^ 64)
    (hin_bnd : inputPtr.toNat + input.length ≤ 2 ^ 64) (hin_lt : input.length < 2 ^ 30)
    (hpadMe7 : padMe7.length = 7) (hl_le : lName.length ≤ lCap) (hl63 : lCap < 2 ^ 63) (hl_ne : lPtr ≠ 0#64) (hl_bnd : lPtr.toNat + lCap ≤ 2 ^ 64)
    (hqTail : leBytes128 qTail = leBytes64 (BitVec.ofNat 64 lName.length) ++ (lDev :: padMe7))
    (hstack : 96 + m.mallocStackNeed + m.freeStackNeed + hops.hrmStack ≤ remCap)
    (hme : resolveOwnAddress? entries st.identityOwn = some (lName, lDev)) (hdom : cliRunDom hops entries (.send rName rDev) st input tape)
    (hdqFs : (cliRunEval hops entries (.send rName rDev) st input tape).isPanic = true → dqFs = .full)
    (hpa_in : hops.hrmPhys input.length + (1200000 + (input.length + 65537)) ≤ paCur) (hsa_in : hops.hrmSlots input.length + 32 ≤ saCur)
    (hpa_fl : physAvail - cliRunPhys ops hops input.length ≤ paCur - hops.hrmPhys input.length - (1200000 + (input.length + 65537)))
    (hsa_fl : slotsAvail - cliRunSlots ops hops input.length ≤ saCur - hops.hrmSlots input.length - 32)
    (hsp : rb.sp = spF) (hx19 : rb.x19 = storesPtr) (hx20 : rb.x20 = sretPtr) (hx21 : rb.x21 = BitVec.ofNat 64 lCap)
    (hx23 : rb.x23 = inputPtr) (hx24 : rb.x24 = BitVec.ofNat 64 input.length) (hx25 : rb.x25 = callPtr)
    (hx26 : rb.x26 = spF + 0x4d0#64) (hx27 : rb.x27 = spF + 0x1750#64) (hx28 : rb.x28 = lPtr) (hsimd : RunSimdSaved rb0 rb) :
    ReachesAt onExit (pl.atomAddr cliRunAtom.id + 0x04b8#64) (pl.atomAddr cliRunAtom.id + 0x2c84#64)
      (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb ∗ StackBelow spF remCap ∗ ptsToUninit spF 0x1d0 ∗
        ptsToU128 (spF + 0x1d0#64) .full qTail ∗ ptsToUninit (spF + 0x1e0#64) (10736 - 0x1e0) ∗
        ptsTo lPtr .full lName ∗ VecU8Tail m.Block lCap lPtr .full lName ∗ ptsToUninit sretPtr 344 ∗
        CliCallOwn m.Block callPtr .full (.send rName rDev) ∗ StoresOwn pl m.Block storesPtr .full st ∗
        ptsTo inputPtr dqIn input ∗ CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗ openatCap ∗
        fsEntries dqFs entries ∗ m.Heap paCur saCur ∗ (if (cliRunEval hops entries (.send rName rDev) st input tape).isPanic then abortEnv else emp))
      (∃ₛ rb1 : MachineRegs, ⌜rb1.sp = spF ∧ RunSimdSaved rb0 rb1⌝ ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb1 ∗
        StackBelow spF remCap ∗ ptsToUninit spF 10736 ∗ RunSpecPost m sretPtr callPtr storesPtr inputPtr dqIn dqFs dqTape entries input
          (physAvail - cliRunPhys ops hops input.length) (slotsAvail - cliRunSlots ops hops input.length)
          (cliRunEval hops entries (.send rName rDev) st input tape)) := by
  rcases sp_off_props 0x4d0 248 hsp_nz hsp_al hsp_bnd (by decide) (by decide) (by decide) with ⟨h4d0_nz, h4d0_al, h4d0_bnd⟩
  rcases sp_off_props 0x320 32 hsp_nz hsp_al hsp_bnd (by decide) (by decide) (by decide) with ⟨h320_nz, h320_al, h320_bnd⟩
  rcases sp_off_props 0x23b0 32 hsp_nz hsp_al hsp_bnd (by decide) (by decide) (by decide) with ⟨h23b0_nz, h23b0_al, h23b0_bnd⟩
  rcases sp_off_props 0x1750 248 hsp_nz hsp_al hsp_bnd (by decide) (by decide) (by decide) with ⟨_, _, h1750_bnd⟩
  rcases aligned_off_props (base := storesPtr) (off := 240) (sz := 40) hstores_al (by decide) (by decide) (by clear * - hstores; omega) (Or.inl hstores_nz) with ⟨hsess_nz, hsess_al, _⟩
  have hstores80 : storesPtr.toNat + 80 ≤ 2 ^ 64 := by clear * - hstores; omega
  have hpa_need : hops.hrmPhys input.length ≤ paCur := by clear * - hpa_in; omega
  have hsa_need : hops.hrmSlots input.length ≤ saCur := by clear * - hsa_in; omega
  have hstk_enc : hops.hrmStack ≤ remCap := by clear * - hstack; omega
  unfold ReachesAt; have v0518 := hpl.hrm.no_veneers cliRunAtom.id 0x0518
  rcases hdom with ⟨_, hdom_send⟩; simp only [hme] at hdom_send; rcases hdom_send with ⟨henc_dom, henc_len⟩
  have hpanic_eq : (cliRunEval hops entries (.send rName rDev) st input tape).isPanic =
      (hops.encEval entries input rName rDev lName lDev st.identityOwn st.identityPeers st.sessions tape).isPanic := by
    simp only [cliRunEval, hme]; rcases hops.encEval entries input rName rDev lName lDev st.identityOwn st.identityPeers st.sessions tape with _ | _ | ⟨_, _, _, _⟩ <;> rfl
  have hdqFs_enc : (hops.encEval entries input rName rDev lName lDev st.identityOwn st.identityPeers st.sessions tape).isPanic = true → dqFs = .full := hpanic_eq ▸ hdqFs
  rw [hpanic_eq]; have hrb : rb = { rb with sp := spF, x19 := storesPtr, x20 := sretPtr, x21 := BitVec.ofNat 64 lCap, x23 := inputPtr, x24 := BitVec.ofNat 64 input.length, x25 := callPtr, x26 := spF + 0x4d0#64, x27 := spF + 0x1750#64, x28 := lPtr } := by
    cases rb; dsimp only at hsp hx19 hx20 hx21 hx23 hx24 hx25 hx26 hx27 hx28; rw [hsp, hx19, hx20, hx21, hx23, hx24, hx25, hx26, hx27, hx28]
  rw [hrb]; dsimp only [CliCallOwn]; sym_open_inv as ⟨tail16, _, htail16⟩; sep_rw [cliAddr_detach_qpair m.Block (callPtr + 8#64) rName rDev]
  sym_open_inv as ⟨q0, q1, _, _⟩; sep_rw [carve_send_frame spF]; have hl_ne_neg1 : BitVec.ofNat 64 lCap + 1#64 ≠ 0#64 := by bv_omega
  sym_steps to 0x04c8; sym_branch hme_eq
  · exfalso; exact hl_ne_neg1 (beq_iff_eq.mp hme_eq)
  · refine reaches_reclaim_call56 callPtr (speTagBaseWord + 2#64) q0 q1 htail16 (by sep_frame; exact Entails.rfl) ?_
    sep_rw [cliAddr_reattach_stp m.Block (dst := spF + 0x320#64) (name := rName) (dev := rDev) (q0 := q0) (q1 := q1) h320_bnd]; sym_steps to 0x0518
    refine reaches_forget_ptsTo (spF + 0x1d0#64) 16 (by dsimp only [ptsToU128]; sep_frame; exact Entails.rfl) rfl ?_
    have hbor_me := cliAddr_borrow_half m.Block (ptr := spF + 0x23b0#64) (lPtr := lPtr) (lCap := lCap) (qTail := qTail) (lName := lName) (lDev := lDev) (pad7 := padMe7) h23b0_bnd hpadMe7 hl_le hl63 hl_ne hl_bnd hqTail
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hbor_me; sep_rw [hbor_me]; sep_rw [storesOwn_split3 pl m.Block storesPtr st]
    sym_call (henc (spF + 0x4d0#64) inputPtr (spF + 0x320#64) (spF + 0x23b0#64) (storesPtr + 240#64) storesPtr nextPtr dqIn .full (.own Qp.half) dqFs dqTape .full entries input rName rDev lName lDev st.identityOwn st.identityPeers st.sessions tape paCur saCur)
    have hcs_enc := ‹CalleeSavedPreserved _ _›; sym_bind_regs rbE
    refine Reaches.mono_pre ?_ (run_send_post_enc_051c_at (ctx := ctx) m ops hops rb0 rbE spF sretPtr callPtr storesPtr inputPtr nextPtr lPtr lCap padMe7 dqIn dqFs dqTape entries rName rDev lName lDev st input tape paCur saCur physAvail slotsAvail remCap hpl hctx hrt hm hsp_al hsp_bnd h1750_bnd hsret hstores hin_lt hl63 (by clear * - hstack; omega) hme henc_len hpa_in hsa_in hpa_fl hsa_fl rfl rfl rfl rfl rfl rfl rfl rfl (runSimdSaved_step hcs_enc hsimd))
    dsimp (config := { failIfUnchanged := false }) only [HrmSpecs.ratchetEncryptSpec]; sep_perm

theorem run_send_some_04b8_at {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx abortEnv : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (ops : CliProtocolModelOps) (hops : CliHrmModelOps) (hrm : CliHrmContracts onExit pl ctx m hops abortEnv)
    (rb0 rb : MachineRegs) (spF sretPtr callPtr storesPtr inputPtr nextPtr lPtr : BitVec 64)
    (lCap : Nat) (qTail : BitVec 128) (padMe7 : List (BitVec 8)) (dqIn dqFs dqTape : Dfrac) (entries : FsPath → Option FsEntry)
    (rName : List (BitVec 8)) (rDev : BitVec 8) (lName : List (BitVec 8)) (lDev : BitVec 8)
    (st : StoresState) (input tape : List (BitVec 8)) (paCur saCur physAvail slotsAvail remCap : Nat)
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp_nz : spF ≠ 0#64) (hsp_al : spF.toNat % 16 = 0) (hsp_bnd : spF.toNat + 10736 ≤ 2 ^ 64)
    (hsret_nz : sretPtr ≠ 0#64) (hsret_al : sretPtr.toNat % 8 = 0) (hsret : sretPtr.toNat + 344 ≤ 2 ^ 64)
    (hstores_nz : storesPtr ≠ 0#64) (hstores_al : storesPtr.toNat % 8 = 0) (hstores : storesPtr.toNat + 320 ≤ 2 ^ 64)
    (hin_bnd : inputPtr.toNat + input.length ≤ 2 ^ 64) (hin_lt : input.length < 2 ^ 30)
    (hpadMe7 : padMe7.length = 7) (hl_le : lName.length ≤ lCap) (hl63 : lCap < 2 ^ 63) (hl_ne : lPtr ≠ 0#64) (hl_bnd : lPtr.toNat + lCap ≤ 2 ^ 64)
    (hqTail : leBytes128 qTail = leBytes64 (BitVec.ofNat 64 lName.length) ++ (lDev :: padMe7))
    (hstack : 96 + m.mallocStackNeed + m.freeStackNeed + hops.hrmStack ≤ remCap)
    (hme : resolveOwnAddress? entries st.identityOwn = some (lName, lDev)) (hdom : cliRunDom hops entries (.send rName rDev) st input tape)
    (hdqFs : (cliRunEval hops entries (.send rName rDev) st input tape).isPanic = true → dqFs = .full)
    (hpa_in : hops.hrmPhys input.length + (1200000 + (input.length + 65537)) ≤ paCur) (hsa_in : hops.hrmSlots input.length + 32 ≤ saCur)
    (hpa_fl : physAvail - cliRunPhys ops hops input.length ≤ paCur - hops.hrmPhys input.length - (1200000 + (input.length + 65537)))
    (hsa_fl : slotsAvail - cliRunSlots ops hops input.length ≤ saCur - hops.hrmSlots input.length - 32)
    (hsp : rb.sp = spF) (hx19 : rb.x19 = storesPtr) (hx20 : rb.x20 = sretPtr) (hx21 : rb.x21 = BitVec.ofNat 64 lCap)
    (hx23 : rb.x23 = inputPtr) (hx24 : rb.x24 = BitVec.ofNat 64 input.length) (hx25 : rb.x25 = callPtr)
    (hx26 : rb.x26 = spF + 0x4d0#64) (hx27 : rb.x27 = spF + 0x1750#64) (hx28 : rb.x28 = lPtr) (hsimd : RunSimdSaved rb0 rb) :
    ReachesAt onExit (pl.atomAddr cliRunAtom.id + 0x04b8#64) (pl.atomAddr cliRunAtom.id + 0x2c84#64)
      (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb ∗ StackBelow spF remCap ∗ ptsToUninit spF 0x1d0 ∗
        ptsToU128 (spF + 0x1d0#64) .full qTail ∗ ptsToUninit (spF + 0x1e0#64) (10736 - 0x1e0) ∗
        ptsTo lPtr .full lName ∗ VecU8Tail m.Block lCap lPtr .full lName ∗ ptsToUninit sretPtr 344 ∗
        CliCallOwn m.Block callPtr .full (.send rName rDev) ∗ StoresOwn pl m.Block storesPtr .full st ∗
        ptsTo inputPtr dqIn input ∗ CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗ openatCap ∗
        fsEntries dqFs entries ∗ m.Heap paCur saCur ∗ (if (cliRunEval hops entries (.send rName rDev) st input tape).isPanic then abortEnv else emp))
      (∃ₛ rb1 : MachineRegs, ⌜rb1.sp = spF ∧ RunSimdSaved rb0 rb1⌝ ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb1 ∗
        StackBelow spF remCap ∗ ptsToUninit spF 10736 ∗ RunSpecPost m sretPtr callPtr storesPtr inputPtr dqIn dqFs dqTape entries input
          (physAvail - cliRunPhys ops hops input.length) (slotsAvail - cliRunSlots ops hops input.length)
          (cliRunEval hops entries (.send rName rDev) st input tape)) :=
  run_send_some_04b8_of_enc_at m ops hops hrm.encrypt_ok rb0 rb spF sretPtr callPtr storesPtr inputPtr nextPtr lPtr
    lCap qTail padMe7 dqIn dqFs dqTape entries rName rDev lName lDev st input tape paCur saCur physAvail slotsAvail remCap
    hpl hctx hrt hm hsp_nz hsp_al hsp_bnd hsret_nz hsret_al hsret hstores_nz hstores_al hstores hin_bnd hin_lt
    hpadMe7 hl_le hl63 hl_ne hl_bnd hqTail hstack hme hdom hdqFs hpa_in hsa_in hpa_fl hsa_fl
    hsp hx19 hx20 hx21 hx23 hx24 hx25 hx26 hx27 hx28 hsimd

end LibsignalBinary.Proofs.Cli.MainRunSend
