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
import LibsignalBinary.Proofs.Cli.HrmSpecs
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainRunDefs
public import LibsignalBinary.Proofs.Cli.MainRunEpilogue1 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol1
import LibsignalBinary.Proofs.Cli.StoresDrop1
import LibsignalBinary.Proofs.Cli.StoresDropSpe
import LibsignalBinary.Proofs.Cli.StoresDropRec
import LibsignalBinary.Proofs.Cli.MainRunReloc
import LibsignalBinary.Proofs.Cli.MainRunReloc2
import LibsignalBinary.Proofs.Cli.MainRunReloc3
import LibsignalBinary.Proofs.Cli.MainRunBundleLeaves
import LibsignalBinary.Proofs.Cli.MainRunEpilogue
import LibsignalBinary.Proofs.Cli.MainRunRecv1

/-!
# `libsignal_cli::run` `Call::Recv` Top-Level Dispatcher & Arms (`Cli.MainRunRecv`)

Verifies the `wireWhisper` (`2#8 :: body`), `wirePrekey` (`3#8 :: body`), and empty / invalid
wire-tag error exits (`+0x07a4..+0x2c84`) of `libsignal_cli::run` (`cliRunAtom`) in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.MainRunRecv

open Arm64
open Arm64.Process (ProcessOutcome)
open LibsignalBinary.Proofs.Runtime.Defs (openatCap)
open AtomSep (SepProp SepPersistent CalleeSavedPreserved Dfrac Qp Entails Reaches ReachesAt
  MachineRegs regsOwn StackBelow emp ptsTo ptsToU64 ptsToU128 ptsToUninit
  ptsTo_nil ptsTo_append ptsToUninit_add fdCredit fsEntries sepConj_assoc)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.LibsignalSession (ShaCompress SignalMessage)
open CryptoGames.LibsignalSessionApi (PreKeySignalMessage)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.SignalSession.Cli.RunProofs.Pksm (pksmParse)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (speTagBaseWord SignalMessageOwn
  SignalMessageResultOwn SignalProtocolErrorAnyOwn)
open LibsignalBinary.Proofs.Cli.Coins (CoinsState)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (CliAddressOwn PreKeySignalMessageOwn
  PreKeySignalMessageOptOwn StoresState StoresOwn CliCallOwn CliHwStorageInv)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (sessionStoreVtAtom identityStoreVtAtom
  preKeyStoreVtAtom signedPreKeyStoreVtAtom kyberPreKeyStoreVtAtom)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 (signalMessageTryFromSpec_frameX16
  signalMessageTryFromSpec_frameX30 pksmTryFromSpec_frameX16 pksmTryFromSpec_frameX30)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps CliExtProtocol)
open LibsignalBinary.Proofs.Cli.HrmSpecs (CliAllPlacement CliAllLoadedCtx cliAllLoadedCtx_to_storesDrop
  CliHrmModelOps CliHrmContracts ratchetDecryptSignalSpec_frameX16 ratchetDecryptSignalSpec_frameX30
  handshakeDecryptPrekeySpec_frameX16 handshakeDecryptPrekeySpec_frameX30 cliRunAtom)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (reaches_bind_framed reaches_forget_ptsTo reaches_merge_uninit)
open LibsignalBinary.Proofs.Cli.StoresDropSpe (dropGlueSpeAnySpec_frameX16
  dropGlueSpeAnySpec_frameX30 cli_drop_glue_spe_any_atom_ok)
open LibsignalBinary.Proofs.Cli.StoresDropRec (dropGlueSignalMessageSpec_frameX16
  dropGlueSignalMessageSpec_frameX30 cli_drop_glue_signal_message_atom_ok
  dropGluePreKeySignalMessageSpec_frameX16 dropGluePreKeySignalMessageSpec_frameX30
  cli_drop_glue_pre_key_signal_message_atom_ok)
open LibsignalBinary.Proofs.Cli.MainRunDefs (resolveOwnAddress? cliRunDomWith cliRunEvalWith
  cliRunPhys cliRunSlots pksmParse_serialized_len
  speOwn_to_any VecU8Tail)
open LibsignalBinary.Proofs.Cli.MainRunReloc (speAnyOwn_detach6 speAnyOwn_reattach6)
open LibsignalBinary.Proofs.Cli.MainRunReloc2 (cliAddr_detach_qpair cliAddr_borrow_half
  reaches_cliAddr_unborrow_raw reaches_open_cliAddr_raw storesOwn_split3 storesOwn_unsplit3
  storesOwn_split7 storesOwn_unsplit7)
open LibsignalBinary.Proofs.Cli.MainRunReloc3 (leBytes64_readSlice0 ptsTo_join_slice64
  ptsTo_join_slice128 smOwn_detach smOwn_reattach pksmOwn_detach pksmOwn_reattach)
open LibsignalBinary.Proofs.Cli.MainRunBundleLeaves (aligned_off_props)
open LibsignalBinary.Proofs.Cli.MainRunEpilogue1 (RunSimdSaved runSimdSaved_step
  RunSpecPost RunPassthroughFrame pack_runSpecPost_err pack_runSpecPost_ok reaches_vecTail_to_raw)
open LibsignalBinary.Proofs.Cli.MainRunEpilogue (run_err_cleanup_0fec_at)
open LibsignalBinary.Proofs.Cli.MainRunRecv1 (ptsToU64_pair_u128 cliAddr_reattach_stp
  reaches_forget_u64_2 reaches_reclaim_call56 run_recv_post_decrypt_0d94_at)

attribute [local irreducible] CliHwStorageInv

attribute [local simp]
  dropGlueSpeAnySpec_frameX16 dropGlueSpeAnySpec_frameX30
  dropGlueSignalMessageSpec_frameX16 dropGlueSignalMessageSpec_frameX30
  dropGluePreKeySignalMessageSpec_frameX16 dropGluePreKeySignalMessageSpec_frameX30
  signalMessageTryFromSpec_frameX16 signalMessageTryFromSpec_frameX30
  pksmTryFromSpec_frameX16 pksmTryFromSpec_frameX30
  ratchetDecryptSignalSpec_frameX16 ratchetDecryptSignalSpec_frameX30
  handshakeDecryptPrekeySpec_frameX16 handshakeDecryptPrekeySpec_frameX30

/-! ## 1. Shared Slice, Stack-Alignment, Frame-Merge, & Cleanup Helpers -/

private theorem pksmOwn_eq_drop (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (pm : PreKeySignalMessage) (ia : Option (List (BitVec 8))) :
    PreKeySignalMessageOwn block ptr .full pm ia =
      LibsignalBinary.Proofs.Cli.StoresDrop1.PreKeySignalMessageOwn block ptr .full pm ia := rfl

private theorem readSlice0_8_word64 {bs : List (BitVec 8)} (h8 : 8 ≤ bs.length) :
    word64OfBytesLE (AtomSep.Pure.readSlice bs 0 8) 0 = word64OfBytesLE bs 0 := by
  have h1 := leBytes64_readSlice0 (bs := bs) (off := 0) (by omega)
  have h2 := AtomSep.Pure.leBytes64_word64OfBytesLE (xs := bs) (off := 0) (by omega)
  simpa only [AtomSep.Pure.word64OfBytesLE_leBytes64] using congrArg (fun xs => word64OfBytesLE xs 0) (h1.trans h2.symm)

private theorem sp_off_props {base : BitVec 64} (off sz : Nat)
    (hnz : base ≠ 0#64) (hal : base.toNat % 16 = 0) (hbnd : base.toNat + 10736 ≤ 2 ^ 64)
    (hoff : off % 8 = 0) (hsz : 0 < sz) (hle : off + sz ≤ 10736) :
    (base + BitVec.ofNat 64 off) ≠ 0#64 ∧ (base + BitVec.ofNat 64 off).toNat % 8 = 0 ∧
      (base + BitVec.ofNat 64 off).toNat + sz ≤ 2 ^ 64 :=
  aligned_off_props (by omega) hoff hsz (by omega) (Or.inl hnz)

private theorem reaches_merge_uninit2 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp} (a b : BitVec 64) (m n : Nat)
    (h : m + n ≤ 2 ^ 64) (hb : a + BitVec.ofNat 64 m = b)
    (hperm : P ⊢ (ptsToUninit a m ∗ ptsToUninit b n) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit a (m + n) ∗ R) post) : Reaches onExit pc P post := by
  subst hb; exact reaches_merge_uninit a m n h hperm hk

local macro "forget_m" base:term:max ptr:term:max m:term:max n:term:max : tactic =>
  `(tactic| refine reaches_forget_ptsTo $ptr $n (by sep_frame; exact Entails.rfl) rfl
    (reaches_merge_uninit2 $base $ptr $m $n (by decide) (by bv_omega) (by sep_frame; exact Entails.rfl) ?_))

local macro "merge_u" base:term:max m:term:max n:term:max : tactic =>
  `(tactic| refine reaches_merge_uninit $base $m $n (by decide) (by sep_frame; exact Entails.rfl) ?_)

@[local simp] private theorem word128_readSlice_pair0 (a b : BitVec 128) :
    word128OfBytesLE (AtomSep.Pure.readSlice (leBytes128 a ++ leBytes128 b) 0 16) 0 = a := by
  have h : AtomSep.Pure.readSlice (leBytes128 a ++ leBytes128 b) 0 16 = leBytes128 a := by
    unfold AtomSep.Pure.readSlice; dsimp only [List.drop]; exact List.take_left' (AtomSep.length_leBytes128 a)
  rw [h, AtomSep.Pure.word128OfBytesLE_leBytes128]

@[local simp] private theorem word128_readSlice_pair16 (a b : BitVec 128) :
    word128OfBytesLE (AtomSep.Pure.readSlice (leBytes128 a ++ leBytes128 b) 16 16) 0 = b := by
  have h : AtomSep.Pure.readSlice (leBytes128 a ++ leBytes128 b) 16 16 = leBytes128 b := by
    unfold AtomSep.Pure.readSlice
    rw [List.drop_left' (AtomSep.length_leBytes128 a), List.take_of_length_le (Nat.le_of_eq (AtomSep.length_leBytes128 b))]
  rw [h, AtomSep.Pure.word128OfBytesLE_leBytes128]

private theorem readSlice_drop (bs : List (BitVec 8)) (d k m : Nat) :
    AtomSep.Pure.readSlice (bs.drop d) k m = AtomSep.Pure.readSlice bs (d + k) m := by
  unfold AtomSep.Pure.readSlice; rw [List.drop_drop]

private theorem join_copied_120 {dst : BitVec 64} {bs : List (BitVec 8)}
    (hdst : dst.toNat + 120 ≤ 2 ^ 64) (hlen : bs.length = 120) :
    (ptsToU64 dst .full (word64OfBytesLE (AtomSep.Pure.readSlice bs 0 8) 0) ∗
      ptsToU128 (dst + 0x08#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 8 16) 0) ∗
      ptsToU128 (dst + 0x18#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 24 16) 0) ∗
      ptsToU128 (dst + 0x28#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 40 16) 0) ∗
      ptsToU128 (dst + 0x38#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 56 16) 0) ∗
      ptsToU128 (dst + 0x48#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 72 16) 0) ∗
      ptsToU128 (dst + 0x58#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 88 16) 0) ∗
      ptsToU128 (dst + 0x68#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 104 16) 0)) =
      ptsTo dst .full bs := by
  have h0 : ptsToU64 dst .full (word64OfBytesLE (AtomSep.Pure.readSlice bs 0 8) 0) = ptsTo dst .full (bs.take 8) := by
    simpa [ptsTo_nil, AtomSep.emp_sepConj] using ptsTo_join_slice64 (dst := dst) (bs := bs) (off := 0) (by omega) (by omega)
  rw [h0]
  iterate 6 (rw [← sepConj_assoc, ptsTo_join_slice128 (dst := dst) (bs := bs) (by omega) (by omega)]; dsimp only [Nat.reduceAdd])
  rw [ptsTo_join_slice128 (dst := dst) (bs := bs) (off := 104) (by omega) (by omega), List.take_of_length_le (by omega)]

private theorem join_copied_200 {dst : BitVec 64} {tl : List (BitVec 8)}
    (hdst : dst.toNat + 200 ≤ 2 ^ 64) (hlen : tl.length = 200) :
    (ptsToU64 dst .full (word64OfBytesLE (AtomSep.Pure.readSlice tl 0 8) 0) ∗
      ptsToU128 (dst + 0x08#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice tl 8 16) 0) ∗ ptsToU128 (dst + 0x18#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice tl 24 16) 0) ∗
      ptsToU128 (dst + 0x28#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice tl 40 16) 0) ∗ ptsToU128 (dst + 0x38#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice tl 56 16) 0) ∗
      ptsToU128 (dst + 0x48#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice tl 72 16) 0) ∗ ptsToU128 (dst + 0x58#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice tl 88 16) 0) ∗
      ptsToU128 (dst + 0x68#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice tl 104 16) 0) ∗ ptsToU128 (dst + 0x78#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice tl 120 16) 0) ∗
      ptsToU128 (dst + 0x88#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice tl 136 16) 0) ∗ ptsToU128 (dst + 0x98#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice tl 152 16) 0) ∗
      ptsToU128 (dst + 0xa8#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice tl 168 16) 0) ∗ ptsToU128 (dst + 0xb8#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice tl 184 16) 0)) =
      ptsTo dst .full tl := by
  have h0 : ptsToU64 dst .full (word64OfBytesLE (AtomSep.Pure.readSlice tl 0 8) 0) = ptsTo dst .full (tl.take 8) := by
    simpa [ptsTo_nil, AtomSep.emp_sepConj] using ptsTo_join_slice64 (dst := dst) (bs := tl) (off := 0) (by omega) (by omega)
  rw [h0]
  iterate 11 (rw [← sepConj_assoc, ptsTo_join_slice128 (dst := dst) (bs := tl) (by omega) (by omega)]; dsimp only [Nat.reduceAdd])
  rw [ptsTo_join_slice128 (dst := dst) (bs := tl) (off := 184) (by omega) (by omega), List.take_of_length_le (by omega)]

private theorem join_copied_248_pksm {dst : BitVec 64} {bs : List (BitVec 8)}
    (hdst : dst.toNat + 248 ≤ 2 ^ 64) (hlen : bs.length = 248) :
    (ptsToU64 dst .full (word64OfBytesLE (AtomSep.Pure.readSlice bs 0 8) 0) ∗ ptsToU64 (dst + 0x08#64) .full (word64OfBytesLE (AtomSep.Pure.readSlice bs 8 8) 0) ∗
      ptsToU128 (dst + 0x10#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 16 16) 0) ∗ ptsToU128 (dst + 0x20#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 32 16) 0) ∗
      ptsToU128 (dst + 0x30#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 48 16) 0) ∗ ptsToU128 (dst + 0x40#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 64 16) 0) ∗
      ptsToU128 (dst + 0x50#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 80 16) 0) ∗ ptsToU128 (dst + 0x60#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 96 16) 0) ∗
      ptsToU128 (dst + 0x70#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 112 16) 0) ∗ ptsToU128 (dst + 0x80#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 128 16) 0) ∗
      ptsToU128 (dst + 0x90#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 144 16) 0) ∗ ptsToU128 (dst + 0xa0#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 160 16) 0) ∗
      ptsToU128 (dst + 0xb0#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 176 16) 0) ∗ ptsToU128 (dst + 0xc0#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 192 16) 0) ∗
      ptsToU128 (dst + 0xd0#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 208 16) 0) ∗ ptsToU128 (dst + 0xe0#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 224 16) 0) ∗
      ptsToU64 (dst + 0xf0#64) .full (word64OfBytesLE (AtomSep.Pure.readSlice bs 240 8) 0)) =
      ptsTo dst .full bs := by
  have h0 : ptsToU64 dst .full (word64OfBytesLE (AtomSep.Pure.readSlice bs 0 8) 0) = ptsTo dst .full (bs.take 8) := by
    simpa [ptsTo_nil, AtomSep.emp_sepConj] using ptsTo_join_slice64 (dst := dst) (bs := bs) (off := 0) (by omega) (by omega)
  rw [h0, ← sepConj_assoc, ptsTo_join_slice64 (dst := dst) (bs := bs) (off := 8) (by omega) (by omega)]; dsimp only [Nat.reduceAdd]
  iterate 14 (rw [← sepConj_assoc, ptsTo_join_slice128 (dst := dst) (bs := bs) (by omega) (by omega)]; dsimp only [Nat.reduceAdd])
  rw [ptsTo_join_slice64 (dst := dst) (bs := bs) (off := 240) (by omega) (by omega), List.take_of_length_le (by omega)]

private theorem join_stackArgs_40 (spF a b c d e : BitVec 64) (_hsp40 : spF.toNat + 40 ≤ 2 ^ 64) :
    (ptsTo spF .full (leBytes64 a) ∗ ptsTo (spF + 8#64) .full (leBytes64 b ++ leBytes64 c) ∗
      ptsTo (spF + 0x18#64) .full (leBytes64 d ++ leBytes64 e)) =
      ptsTo spF .full (leBytes64 a ++ leBytes64 b ++ leBytes64 c ++ leBytes64 d ++ leBytes64 e) := by
  symm
  have h1 : spF + BitVec.ofNat 64 (leBytes64 a ++ leBytes64 b ++ leBytes64 c).length = spF + 0x18#64 := by
    simp only [List.length_append, AtomSep.length_leBytes64]
  have h2 : spF + BitVec.ofNat 64 (leBytes64 a).length = spF + 8#64 := by simp only [AtomSep.length_leBytes64]
  rw [show leBytes64 a ++ leBytes64 b ++ leBytes64 c ++ leBytes64 d ++ leBytes64 e =
    (leBytes64 a ++ leBytes64 b ++ leBytes64 c) ++ (leBytes64 d ++ leBytes64 e) by simp [List.append_assoc],
    ptsTo_append (addr := spF) (by simp only [List.length_append, AtomSep.length_leBytes64]; omega), h1,
    show leBytes64 a ++ leBytes64 b ++ leBytes64 c = leBytes64 a ++ (leBytes64 b ++ leBytes64 c) by simp [List.append_assoc],
    ptsTo_append (addr := spF) (by simp only [List.length_append, AtomSep.length_leBytes64]; omega), h2, sepConj_assoc]

private theorem reaches_reclaim_q3 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp} (p : BitVec 64) (q0 q1 q2 : BitVec 128)
    (hperm : P ⊢ (ptsTo p .full (leBytes128 q0) ∗ ptsTo (p + 16#64) .full (leBytes128 q1) ∗
      ptsTo (p + 32#64) .full (leBytes128 q2)) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit p 48 ∗ R) post) : Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_
  refine reaches_forget_ptsTo p 16 (by sep_frame; exact Entails.rfl) rfl ?_
  forget_m p (p + 16#64) 16 16
  refine reaches_forget_ptsTo (p + 32#64) 16 (by sep_frame; exact Entails.rfl) rfl ?_
  exact reaches_merge_uninit2 p (p + 32#64) 32 16 (by decide) (by bv_omega) (by sep_perm) hk

private theorem reaches_reclaim_q7 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp} (p : BitVec 64) (q0 q1 q2 q3 q4 q5 q6 : BitVec 128)
    (hperm : P ⊢ (ptsTo p .full (leBytes128 q0) ∗ ptsTo (p + 0x10#64) .full (leBytes128 q1) ∗
      ptsTo (p + 0x20#64) .full (leBytes128 q2) ∗ ptsTo (p + 0x30#64) .full (leBytes128 q3) ∗
      ptsTo (p + 0x40#64) .full (leBytes128 q4) ∗ ptsTo (p + 0x50#64) .full (leBytes128 q5) ∗
      ptsTo (p + 0x60#64) .full (leBytes128 q6)) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit p 112 ∗ R) post) : Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_
  refine reaches_forget_ptsTo p 16 (by sep_frame; exact Entails.rfl) rfl ?_
  forget_m p (p + 0x10#64) 16 16; forget_m p (p + 0x20#64) 32 16; forget_m p (p + 0x30#64) 48 16
  forget_m p (p + 0x40#64) 64 16; forget_m p (p + 0x50#64) 80 16
  refine reaches_forget_ptsTo (p + 0x60#64) 16 (by sep_frame; exact Entails.rfl) rfl ?_
  exact reaches_merge_uninit2 p (p + 0x60#64) 96 16 (by decide) (by bv_omega) (by sep_perm) hk

private abbrev ScratchSlotsC1 (spF : BitVec 64) (bs : List (BitVec 8)) : SepProp :=
  let tl := bs.drop 48
  ptsTo (spF + 0x3f0#64) .full (leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice tl 96 16) 0) ++ leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice tl 112 16) 0)) ∗
  ptsTo (spF + 0x410#64) .full (leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice tl 128 16) 0)) ∗ ptsTo (spF + 0x430#64) .full (leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice tl 160 16) 0)) ∗
  ptsTo (spF + 0x450#64) .full (leBytes64 (word64OfBytesLE (AtomSep.Pure.readSlice tl 192 8) 0)) ∗ ptsTo (spF + 0x460#64) .full (leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice tl 16 16) 0)) ∗
  ptsTo (spF + 0x470#64) .full (leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice tl 32 16) 0)) ∗ ptsTo (spF + 0x480#64) .full (leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice tl 48 16) 0)) ∗
  ptsTo (spF + 0x4a0#64) .full (leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice bs 16 16) 0)) ∗ ptsTo (spF + 0x4b0#64) .full (leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice bs 32 16) 0)) ∗
  ptsTo (spF + 0x4c0#64) .full (leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice tl 0 16) 0))

private abbrev ScratchSlotsC2 (spF : BitVec 64) (bs : List (BitVec 8)) : SepProp :=
  let tl := bs.drop 48
  ptsTo (spF + 0x3e0#64) .full (leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice tl 80 16) 0)) ∗
  ptsTo (spF + 0x420#64) .full (leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice tl 144 16) 0)) ∗
  ptsTo (spF + 0x440#64) .full (leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice tl 176 16) 0)) ∗
  ptsTo (spF + 0x490#64) .full (leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice tl 64 16) 0))

private abbrev ScratchSlots3e0 (spF : BitVec 64) (bs : List (BitVec 8)) : SepProp :=
  ScratchSlotsC1 spF bs ∗ ScratchSlotsC2 spF bs ∗ ptsToUninit (spF + 0x458#64) 8

private theorem reaches_reclaim_3e0 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp} (spF : BitVec 64) (bs : List (BitVec 8))
    (hperm : P ⊢ ScratchSlots3e0 spF bs ∗ R)
    (hk : Reaches onExit pc (ptsToUninit (spF + 0x3e0#64) 240 ∗ R) post) : Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_; dsimp only [ScratchSlots3e0, ScratchSlotsC1, ScratchSlotsC2]
  refine reaches_forget_ptsTo (spF + 0x3e0#64) 16 (by sep_frame; exact Entails.rfl) rfl ?_
  refine reaches_forget_ptsTo (spF + 0x3f0#64) 32 (by sep_frame; exact Entails.rfl) (by simp)
    (reaches_merge_uninit2 (spF + 0x3e0#64) (spF + 0x3f0#64) 16 32 (by decide) (by bv_omega) (by sep_frame; exact Entails.rfl) ?_)
  forget_m (spF + 0x3e0#64) (spF + 0x410#64) 48 16; forget_m (spF + 0x3e0#64) (spF + 0x420#64) 64 16
  forget_m (spF + 0x3e0#64) (spF + 0x430#64) 80 16; forget_m (spF + 0x3e0#64) (spF + 0x440#64) 96 16
  forget_m (spF + 0x3e0#64) (spF + 0x450#64) 112 8
  refine reaches_merge_uninit2 (spF + 0x3e0#64) (spF + 0x458#64) 120 8 (by decide) (by bv_omega) (by sep_frame; exact Entails.rfl) ?_
  forget_m (spF + 0x3e0#64) (spF + 0x460#64) 128 16; forget_m (spF + 0x3e0#64) (spF + 0x470#64) 144 16
  forget_m (spF + 0x3e0#64) (spF + 0x480#64) 160 16; forget_m (spF + 0x3e0#64) (spF + 0x490#64) 176 16
  forget_m (spF + 0x3e0#64) (spF + 0x4a0#64) 192 16; forget_m (spF + 0x3e0#64) (spF + 0x4b0#64) 208 16
  refine reaches_forget_ptsTo (spF + 0x4c0#64) 16 (by sep_frame; exact Entails.rfl) rfl ?_
  exact reaches_merge_uninit2 (spF + 0x3e0#64) (spF + 0x4c0#64) 224 16 (by decide) (by bv_omega) (by sep_perm) hk

/-- Unified post-decrypt finisher at `+0x0d94..+0x2c84` for both `err` (`out = none`) and `ok`
(`out = some pt`) across `wireWhisper` and `wirePrekey` arms. -/
private theorem run_recv_finish_0d94_at {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (rb0 rbDr : MachineRegs) (spF sretPtr callPtr storesPtr inputPtr np' lPtr pPtr : BitVec 64)
    (lCap pCap : Nat) (dqIn dqFs dqTape : Dfrac) (entries : FsPath → Option FsEntry)
    (st' : StoresState) (input tp' : List (BitVec 8)) (out : Option (List (BitVec 8)))
    (pa sa physFloor slotsFloor remCap : Nat)
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp_al : spF.toNat % 16 = 0) (hsp_bnd : spF.toNat + 10736 ≤ 2 ^ 64)
    (hsret : sretPtr.toNat + 344 ≤ 2 ^ 64) (hstores : storesPtr.toNat + 320 ≤ 2 ^ 64)
    (hstack : 96 + m.freeStackNeed ≤ remCap) (hl63 : lCap < 2 ^ 63) (hp63 : pCap < 2 ^ 63)
    (hpa : physFloor ≤ pa) (hsa : slotsFloor ≤ sa)
    (hsp : rbDr.sp = spF) (hx19 : rbDr.x19 = storesPtr) (hx20 : rbDr.x20 = sretPtr)
    (hx21 : rbDr.x21 = BitVec.ofNat 64 lCap) (hx26 : rbDr.x26 = spF + 0x4d0#64) (hx28 : rbDr.x28 = lPtr)
    (hsimd : RunSimdSaved rb0 rbDr) :
    ReachesAt onExit (pl.atomAddr cliRunAtom.id + 0x0d94#64) (pl.atomAddr cliRunAtom.id + 0x2c84#64)
      (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rbDr ∗ StackBelow spF remCap ∗
        ptsToUninit (spF + 0x208#64) 24 ∗
        ptsToU64 (spF + 0x220#64) .full (BitVec.ofNat 64 pCap) ∗
        ptsToU64 (spF + 0x228#64) .full pPtr ∗ ptsToUninit (spF + 0x230#64) 16 ∗
        ptsToUninit (spF + 0x260#64) 32 ∗
        ExtDepsTypes.PollReadyVecResultOwn m.Block (spF + 0x320#64) out ∗
        ptsToUninit (spF + 0x380#64) 16 ∗ ptsToUninit (spF + 0x4d0#64) 344 ∗
        MainRunEpilogue1.RawHeapBuf m.Block lCap lPtr ∗ MainRunEpilogue1.RawHeapBuf m.Block pCap pPtr ∗
        ptsToUninit callPtr 56 ∗ ptsToUninit sretPtr 344 ∗
        StoresOwn pl m.Block storesPtr .full st' ∗ ptsTo inputPtr dqIn input ∗
        CoinsState pl dqTape np' tp' ∗ CliHwStorageInv pl ∗ openatCap ∗
        fsEntries dqFs entries ∗ m.Heap pa sa)
      (∃ₛ rb1 : MachineRegs, ⌜rb1.sp = spF ∧ RunSimdSaved rb0 rb1⌝ ∗
        CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb1 ∗ StackBelow spF remCap ∗
        ptsToUninit (spF + 0x208#64) 24 ∗ ptsToUninit (spF + 0x220#64) 32 ∗
        ptsToUninit (spF + 0x260#64) 32 ∗ ptsToUninit (spF + 0x320#64) 48 ∗
        ptsToUninit (spF + 0x380#64) 16 ∗ ptsToUninit (spF + 0x4d0#64) 344 ∗
        RunSpecPost m sretPtr callPtr storesPtr inputPtr dqIn dqFs dqTape entries input
          physFloor slotsFloor (match out with | none => .err | some pt => .ok (st', pt))) := by
  unfold ReachesAt
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
    (run_recv_post_decrypt_0d94_at (ctx := ctx) m rb0 rbDr spF sretPtr storesPtr lPtr pPtr lCap pCap
      st' out pa sa remCap hpl hctx hrt hm hsp_al hsp_bnd hsret hstores hstack hl63 hp63
      hsp hx19 hx20 hx21 hx26 hx28 hsimd) ?_
  sym_open_inv as ⟨rb1, hsp1, hsimd1⟩
  refine reaches_forget_u64_2 (spF + 0x220#64) (BitVec.ofNat 64 pCap) pPtr
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit2 (spF + 0x220#64) (spF + 0x230#64) 16 16 (by decide) (by bv_omega)
    (by sep_frame; exact Entails.rfl) ?_
  cases out with
  | none =>
    have hpack := pack_runSpecPost_err m (sretPtr := sretPtr) (callPtr := callPtr) (storesPtr := storesPtr)
      (inputPtr := inputPtr) (np' := np') (dqIn := dqIn) (dqFs := dqFs) (dqTape := dqTape)
      (entries := entries) (input := input) (tp' := tp') (physFloor := physFloor) (slotsFloor := slotsFloor)
      (pa := pa) (sa := sa) hpa hsa
    dsimp only [RunPassthroughFrame, Option.map] at hpack ⊢
    refine Reaches.mono_pre (by sep_rw [hpack]; exact Entails.rfl) ?_; sym_pack_post [rb1]
  | some pt =>
    have hpack := pack_runSpecPost_ok m (sretPtr := sretPtr) (callPtr := callPtr) (storesPtr := storesPtr)
      (inputPtr := inputPtr) (np' := np') (dqIn := dqIn) (dqFs := dqFs) (dqTape := dqTape)
      (entries := entries) (st' := st') (input := input) (out := pt) (tp' := tp')
      (physFloor := physFloor) (slotsFloor := slotsFloor) (pa := pa) (sa := sa) hpa hsa
    dsimp only [RunPassthroughFrame, Option.map] at hpack ⊢
    refine Reaches.mono_pre (by sep_rw [hpack]; exact Entails.rfl) ?_; sym_pack_post [rb1]

/-- Unified `+0x0fec` error-cleanup & `RunSpecPost .err` finisher shared by all `Call::Recv`
error paths (empty/bad tag, `SignalMessage::try_from` error, `pksmParse = none`). -/
private theorem run_recv_err_0fec_at {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (rb0 rE : MachineRegs) (spF sretPtr callPtr storesPtr inputPtr nextPtr lPtr pPtr : BitVec 64)
    (lCap pCap : Nat) (dqIn dqFs dqTape : Dfrac) (entries : FsPath → Option FsEntry)
    (st : StoresState) (input tape : List (BitVec 8))
    (pa sa physFloor slotsFloor remCap : Nat)
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp_al : spF.toNat % 16 = 0) (hsp_bnd : spF.toNat + 10736 ≤ 2 ^ 64)
    (hsret : sretPtr.toNat + 344 ≤ 2 ^ 64) (hstack : 96 + m.freeStackNeed ≤ remCap)
    (hl63 : lCap < 2 ^ 63) (hp63 : pCap < 2 ^ 63)
    (hpa : physFloor ≤ pa) (hsa : slotsFloor ≤ sa)
    (hsp : rE.sp = spF) (hx19 : rE.x19 = storesPtr) (hx20 : rE.x20 = sretPtr)
    (hx21 : rE.x21 = BitVec.ofNat 64 lCap) (hx28 : rE.x28 = lPtr)
    (hsimd : RunSimdSaved rb0 rE) :
    ReachesAt onExit (pl.atomAddr cliRunAtom.id + 0x0fec#64) (pl.atomAddr cliRunAtom.id + 0x2c84#64)
      (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rE ∗ StackBelow spF remCap ∗
        ptsToUninit (spF + 0x208#64) 24 ∗
        ptsToU64 (spF + 0x220#64) .full (BitVec.ofNat 64 pCap) ∗
        ptsToU64 (spF + 0x228#64) .full pPtr ∗ ptsToUninit (spF + 0x230#64) 16 ∗
        ptsToUninit (spF + 0x380#64) 16 ∗
        MainRunEpilogue1.RawHeapBuf m.Block lCap lPtr ∗ MainRunEpilogue1.RawHeapBuf m.Block pCap pPtr ∗
        ptsToUninit callPtr 56 ∗ ptsToUninit sretPtr 344 ∗
        StoresOwn pl m.Block storesPtr .full st ∗ ptsTo inputPtr dqIn input ∗
        CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗ openatCap ∗
        fsEntries dqFs entries ∗ m.Heap pa sa)
      (∃ₛ rb1 : MachineRegs, ⌜rb1.sp = spF ∧ RunSimdSaved rb0 rb1⌝ ∗
        CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb1 ∗ StackBelow spF remCap ∗
        ptsToUninit (spF + 0x208#64) 24 ∗ ptsToUninit (spF + 0x220#64) 32 ∗
        ptsToUninit (spF + 0x380#64) 16 ∗
        RunSpecPost m sretPtr callPtr storesPtr inputPtr dqIn dqFs dqTape entries input
          physFloor slotsFloor .err) := by
  unfold ReachesAt
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
    (run_err_cleanup_0fec_at m rb0 rE spF sretPtr storesPtr lPtr pPtr lCap pCap
      st pa sa remCap hpl.storesDrop (cliAllLoadedCtx_to_storesDrop hctx) hrt hm
      hsp_al hsp_bnd hsret hstack hl63 hp63 hsp hx19 hx20 hx21 hx28 hsimd) ?_
  sym_open_inv as ⟨rb1, hsp1, hsimd1⟩
  refine reaches_forget_u64_2 (spF + 0x220#64) (BitVec.ofNat 64 pCap) pPtr
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit2 (spF + 0x220#64) (spF + 0x230#64) 16 16 (by decide) (by bv_omega)
    (by sep_frame; exact Entails.rfl) ?_
  have hpack := pack_runSpecPost_err m (sretPtr := sretPtr) (callPtr := callPtr) (storesPtr := storesPtr)
    (inputPtr := inputPtr) (np' := nextPtr) (dqIn := dqIn) (dqFs := dqFs) (dqTape := dqTape)
    (entries := entries) (input := input) (tp' := tape) (physFloor := physFloor) (slotsFloor := slotsFloor)
    (pa := pa) (sa := sa) hpa hsa
  dsimp only [RunPassthroughFrame] at hpack
  refine Reaches.mono_pre (by sep_rw [hpack]; exact Entails.rfl) ?_; sym_pack_post [rb1]

/-- Forgets the `spF + 0x260` local-address header, converts `lPtr` tail to `RawHeapBuf`, and
opens `CliAddressOwn` at `spF + 0x220` before an error cleanup jump. -/
private theorem reaches_prep_recv_err {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp}
    (block : BitVec 64 → Nat → SepProp) (spF lPtr : BitVec 64) (lCap : Nat) (qTail : BitVec 128)
    (lName rName : List (BitVec 8)) (rDev : BitVec 8)
    (hl_le : lName.length ≤ lCap) (hl_ne : lPtr ≠ 0#64) (hl_bnd : lPtr.toNat + lCap ≤ 2 ^ 64)
    (hperm : P ⊢ (ptsToU64 (spF + 0x260#64) .full (BitVec.ofNat 64 lCap) ∗
      ptsToU64 (spF + 0x268#64) .full lPtr ∗ ptsToU128 (spF + 0x270#64) .full qTail ∗
      ptsTo lPtr .full lName ∗ VecU8Tail block lCap lPtr .full lName ∗
      CliAddressOwn block (spF + 0x220#64) .full rName rDev) ∗ R)
    (hk : ∀ pCap pPtr, pCap < 2 ^ 63 →
      Reaches onExit pc
        (ptsToUninit (spF + 0x260#64) 32 ∗ MainRunEpilogue1.RawHeapBuf block lCap lPtr ∗
          ptsToU64 (spF + 0x220#64) .full (BitVec.ofNat 64 pCap) ∗
          ptsToU64 (spF + 0x228#64) .full pPtr ∗ ptsToUninit (spF + 0x230#64) 16 ∗
          MainRunEpilogue1.RawHeapBuf block pCap pPtr ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_
  refine reaches_forget_u64_2 (spF + 0x260#64) (BitVec.ofNat 64 lCap) lPtr
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo (spF + 0x270#64) 16 (by sep_frame; exact Entails.rfl) rfl ?_
  refine reaches_merge_uninit2 (spF + 0x260#64) (spF + 0x270#64) 16 16 (by decide) (by bv_omega)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_vecTail_to_raw block lCap lPtr lName hl_le hl_ne hl_bnd (by sep_frame; exact Entails.rfl) ?_
  refine reaches_open_cliAddr_raw block (spF + 0x220#64) rName rDev (by sep_frame; exact Entails.rfl) fun pCap pPtr hp63 _ => ?_
  exact Reaches.mono_pre (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm) (hk pCap pPtr hp63)

/-! ## 2. `wireWhisper` (`2#8 :: body`) Relocation & Decrypt Arm (`+0x07e0..+0x2c84`) -/

private abbrev SmScratch460 (spF : BitVec 64) (bs : List (BitVec 8)) : SepProp :=
  ptsTo (spF + 0x460#64) .full (leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice bs 56 16) 0)) ∗
  ptsTo (spF + 0x470#64) .full (leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice bs 72 16) 0)) ∗
  ptsTo (spF + 0x480#64) .full (leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice bs 88 16) 0)) ∗
  ptsTo (spF + 0x490#64) .full (leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice bs 104 16) 0)) ∗
  ptsTo (spF + 0x4a0#64) .full (leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice bs 8 16) 0)) ∗
  ptsTo (spF + 0x4b0#64) .full (leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice bs 24 16) 0)) ∗
  ptsTo (spF + 0x4c0#64) .full (leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice bs 40 16) 0))

set_option maxHeartbeats 400000 in
private theorem run_reloc_sm_a_07f0_at {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb0 rb : MachineRegs) (spF storesPtr sretPtr lPtr : BitVec 64)
    (lCap pqCap remCap : Nat) (bs120 : List (BitVec 8))
    (hsp_al : spF.toNat % 16 = 0) (hbs120 : bs120.length = 120) (hpq63 : pqCap < 2 ^ 63)
    (hw0_pq : word64OfBytesLE bs120 0 = BitVec.ofNat 64 pqCap)
    (hsp : rb.sp = spF) (hx19 : rb.x19 = storesPtr) (hx20 : rb.x20 = sretPtr)
    (hx21 : rb.x21 = BitVec.ofNat 64 lCap) (hx26 : rb.x26 = spF + 0x4d0#64) (hx28 : rb.x28 = lPtr)
    (hsimd : RunSimdSaved rb0 rb) :
    ReachesAt onExit (pl.atomAddr cliRunAtom.id + 0x07f0#64) (pl.atomAddr cliRunAtom.id + 0x0d24#64)
      (CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb ∗ StackBelow spF remCap ∗
        ptsToUninit (spF + 0x460#64) 112 ∗ ptsTo (spF + 0x4d0#64) .full bs120 ∗
        ptsToUninit (spF + 0x23b0#64) 48)
      (∃ₛ rbA : MachineRegs,
        ⌜rbA.x8 = word64OfBytesLE (AtomSep.Pure.readSlice bs120 0 8) 0 ∧
          rbA.sp = spF ∧ rbA.x19 = storesPtr ∧ rbA.x20 = sretPtr ∧
          rbA.x21 = BitVec.ofNat 64 lCap ∧ rbA.x26 = spF + 0x4d0#64 ∧ rbA.x28 = lPtr ∧
          RunSimdSaved rb0 rbA⌝ ∗
        CodeAtomLoaded cliRunAtom pl ∗ regsOwn rbA ∗ StackBelow spF remCap ∗
        SmScratch460 spF bs120 ∗ ptsToUninit (spF + 0x4d0#64) 120 ∗
        ptsToUninit (spF + 0x23b0#64) 48) := by
  unfold ReachesAt
  have hrb : rb = { rb with sp := spF, x19 := storesPtr, x20 := sretPtr,
                            x21 := BitVec.ofNat 64 lCap, x26 := spF + 0x4d0#64, x28 := lPtr } := by
    cases rb; dsimp only at hsp hx19 hx20 hx21 hx26 hx28; rw [hsp, hx19, hx20, hx21, hx26, hx28]
  rw [hrb]
  have hw0 := (readSlice0_8_word64 (bs := bs120) (by clear * - hbs120; omega)).trans hw0_pq
  have hpq_ne_neg1 : BitVec.ofNat 64 pqCap + 1#64 ≠ 0#64 := by bv_omega
  rw [ptsToUninit_add (addr := spF + 0x23b0#64) (m := 16) (n := 32) (by decide),
      ptsToUninit_add (m := 16) (n := 16) (by decide),
      ptsToUninit_add (addr := spF + 0x460#64) (m := 16) (n := 96) (by decide),
      ptsToUninit_add (m := 16) (n := 80) (by decide), ptsToUninit_add (m := 16) (n := 64) (by decide),
      ptsToUninit_add (m := 16) (n := 48) (by decide), ptsToUninit_add (m := 16) (n := 32) (by decide),
      ptsToUninit_add (m := 16) (n := 16) (by decide)]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_steps to 0x0810; sym_branch hb_err
  · exfalso; rw [hw0] at hb_err; exact hpq_ne_neg1 (beq_iff_eq.mp hb_err)
  · sym_steps to 0x0d24
    refine reaches_forget_ptsTo (spF + 0x4d0#64) 120 (by sep_frame; exact Entails.rfl) hbs120 ?_
    refine reaches_reclaim_q3 (spF + 0x23b0#64) _ _ _ (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    sym_bind_regs rbA; dsimp only [SmScratch460]; sym_pack_post [rbA]

set_option maxHeartbeats 400000 in
private theorem run_reloc_sm_b_0d24_at {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb0 rbA : MachineRegs) (spF storesPtr sretPtr lPtr : BitVec 64)
    (lCap remCap : Nat) (bs120 : List (BitVec 8))
    (hsp_al : spF.toNat % 16 = 0) (h4d0_120 : (spF + 0x4d0#64).toNat + 120 ≤ 2 ^ 64) (hbs120 : bs120.length = 120)
    (hx8 : rbA.x8 = word64OfBytesLE (AtomSep.Pure.readSlice bs120 0 8) 0)
    (hsp : rbA.sp = spF) (hx19 : rbA.x19 = storesPtr) (hx20 : rbA.x20 = sretPtr)
    (hx21 : rbA.x21 = BitVec.ofNat 64 lCap) (hx26 : rbA.x26 = spF + 0x4d0#64) (hx28 : rbA.x28 = lPtr)
    (hsimd : RunSimdSaved rb0 rbA) :
    ReachesAt onExit (pl.atomAddr cliRunAtom.id + 0x0d24#64) (pl.atomAddr cliRunAtom.id + 0x0d88#64)
      (CodeAtomLoaded cliRunAtom pl ∗ regsOwn rbA ∗ StackBelow spF remCap ∗
        SmScratch460 spF bs120 ∗ ptsToUninit (spF + 0x4d0#64) 120)
      (∃ₛ rbC : MachineRegs,
        ⌜rbC.x8 = spF + 0x320#64 ∧ rbC.x0 = spF + 0x4d0#64 ∧ rbC.x1 = spF + 0x220#64 ∧
          rbC.x2 = spF + 0x260#64 ∧ rbC.x3 = storesPtr + 240#64 ∧
          rbC.x4 = pl.atomAddr sessionStoreVtAtom.id ∧ rbC.x5 = storesPtr ∧
          rbC.x6 = pl.atomAddr identityStoreVtAtom.id ∧
          rbC.sp = spF ∧ rbC.x19 = storesPtr ∧ rbC.x20 = sretPtr ∧
          rbC.x21 = BitVec.ofNat 64 lCap ∧ rbC.x26 = spF + 0x4d0#64 ∧ rbC.x28 = lPtr ∧
          RunSimdSaved rb0 rbC⌝ ∗
        CodeAtomLoaded cliRunAtom pl ∗ regsOwn rbC ∗ StackBelow spF remCap ∗
        ptsToUninit (spF + 0x460#64) 112 ∗ ptsTo (spF + 0x4d0#64) .full bs120) := by
  unfold ReachesAt; dsimp only [SmScratch460]
  have hrbA : rbA = { rbA with x8 := word64OfBytesLE (AtomSep.Pure.readSlice bs120 0 8) 0,
                               sp := spF, x19 := storesPtr, x20 := sretPtr,
                               x21 := BitVec.ofNat 64 lCap, x26 := spF + 0x4d0#64, x28 := lPtr } := by
    cases rbA; dsimp only at hx8 hsp hx19 hx20 hx21 hx26 hx28; rw [hx8, hsp, hx19, hx20, hx21, hx26, hx28]
  rw [hrbA, ptsToUninit_add (addr := spF + 0x4d0#64) (m := 8) (n := 112) (by decide),
      ptsToUninit_add (m := 16) (n := 96) (by decide), ptsToUninit_add (m := 16) (n := 80) (by decide),
      ptsToUninit_add (m := 16) (n := 64) (by decide), ptsToUninit_add (m := 16) (n := 48) (by decide),
      ptsToUninit_add (m := 16) (n := 32) (by decide), ptsToUninit_add (m := 16) (n := 16) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]; sym_steps to 0x0d88
  have hjoin := join_copied_120 h4d0_120 hbs120; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hjoin
  refine Reaches.mono_pre (P' := ptsTo (spF + 0x4d0#64) .full bs120 ∗ _)
    (by rw [← hjoin]; dsimp (config := { failIfUnchanged := false }) only [ptsToU64, ptsToU128]; sep_frame; exact Entails.rfl) ?_
  refine reaches_reclaim_q7 (spF + 0x460#64) _ _ _ _ _ _ _ (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  sym_bind_regs rbC; sym_pack_post [rbC]

set_option maxHeartbeats 400000 in
private theorem run_recv_signal_ok_07f0_at {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx abortEnv : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (ops : CliProtocolModelOps) (hops : CliHrmModelOps) (hrm : CliHrmContracts onExit pl ctx m hops abortEnv)
    (rb0 rb : MachineRegs) (spF sretPtr callPtr storesPtr inputPtr nextPtr lPtr : BitVec 64)
    (lCap : Nat) (qTail : BitVec 128) (padMe7 : List (BitVec 8))
    (dqIn dqFs dqTape : Dfrac) (entries : FsPath → Option FsEntry)
    (rName : List (BitVec 8)) (rDev : BitVec 8) (lName : List (BitVec 8)) (lDev : BitVec 8)
    (st : StoresState) (body tape : List (BitVec 8))
    (sm : SignalMessage) (smAddrs : Option (List (BitVec 8)))
    (paT saT physFloor slotsFloor remCap : Nat)
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp_nz : spF ≠ 0#64) (hsp_al : spF.toNat % 16 = 0) (hsp_bnd : spF.toNat + 10736 ≤ 2 ^ 64)
    (hsret : sretPtr.toNat + 344 ≤ 2 ^ 64)
    (hstores_nz : storesPtr ≠ 0#64) (hstores_al : storesPtr.toNat % 8 = 0) (hstores : storesPtr.toNat + 320 ≤ 2 ^ 64)
    (hpadMe7 : padMe7.length = 7) (hl_le : lName.length ≤ lCap) (hl63 : lCap < 2 ^ 63)
    (hl_ne : lPtr ≠ 0#64) (hl_bnd : lPtr.toNat + lCap ≤ 2 ^ 64)
    (hqTail : leBytes128 qTail = leBytes64 (BitVec.ofNat 64 lName.length) ++ (lDev :: padMe7))
    (hstack : 96 + m.freeStackNeed + hops.hrmStack ≤ remCap)
    (hme : resolveOwnAddress? entries st.identityOwn = some (lName, lDev))
    (htry : ops.signalMsgTryFromEval body = .ok sm)
    (hsm_addrs : smAddrs = sm.addresses)
    (hdqFs : (cliRunEvalWith ops hops entries (.recv rName rDev) st (2#8 :: body) tape).isPanic = true → dqFs = .full)
    (hdec_dom : hops.decSignalDom entries sm rName rDev lName lDev st.identityOwn st.identityPeers st.sessions tape)
    (hpa_need : hops.hrmPhys sm.serialized.length ≤ paT) (hsa_need : hops.hrmSlots sm.serialized.length ≤ saT)
    (hpa_fl : physFloor ≤ paT - hops.hrmPhys sm.serialized.length) (hsa_fl : slotsFloor ≤ saT - hops.hrmSlots sm.serialized.length)
    (hsp : rb.sp = spF) (hx19 : rb.x19 = storesPtr) (hx20 : rb.x20 = sretPtr)
    (hx21 : rb.x21 = BitVec.ofNat 64 lCap) (hx26 : rb.x26 = spF + 0x4d0#64) (hx28 : rb.x28 = lPtr)
    (hsimd : RunSimdSaved rb0 rb) :
    ReachesAt onExit (pl.atomAddr cliRunAtom.id + 0x07f0#64) (pl.atomAddr cliRunAtom.id + 0x2c84#64)
      (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb ∗ StackBelow spF remCap ∗ ptsToUninit (spF + 0x208#64) 24 ∗
        CliAddressOwn m.Block (spF + 0x220#64) .full rName rDev ∗ ptsToU64 (spF + 0x260#64) .full (BitVec.ofNat 64 lCap) ∗
        ptsToU64 (spF + 0x268#64) .full lPtr ∗ ptsToU128 (spF + 0x270#64) .full qTail ∗
        ptsTo lPtr .full lName ∗ VecU8Tail m.Block lCap lPtr .full lName ∗
        ptsToUninit (spF + 0x320#64) 48 ∗ ptsToUninit (spF + 0x380#64) 16 ∗ ptsToUninit (spF + 0x460#64) 112 ∗
        SignalMessageOwn m.Block (spF + 0x4d0#64) .full sm smAddrs ∗
        ptsToUninit (spF + 0x548#64) 224 ∗ ptsToUninit (spF + 0x23b0#64) 48 ∗
        ptsToUninit callPtr 56 ∗ ptsToUninit sretPtr 344 ∗ StoresOwn pl m.Block storesPtr .full st ∗
        ptsTo inputPtr dqIn (2#8 :: body) ∗ CoinsState pl dqTape nextPtr tape ∗
        CliHwStorageInv pl ∗ openatCap ∗ fsEntries dqFs entries ∗ m.Heap paT saT ∗
        (if (cliRunEvalWith ops hops entries (.recv rName rDev) st (2#8 :: body) tape).isPanic then abortEnv else emp))
      (∃ₛ rb1 : MachineRegs, ⌜rb1.sp = spF ∧ RunSimdSaved rb0 rb1⌝ ∗
        CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb1 ∗ StackBelow spF remCap ∗
        ptsToUninit (spF + 0x208#64) 24 ∗ ptsToUninit (spF + 0x220#64) 32 ∗
        ptsToUninit (spF + 0x260#64) 32 ∗ ptsToUninit (spF + 0x320#64) 48 ∗
        ptsToUninit (spF + 0x380#64) 16 ∗ ptsToUninit (spF + 0x460#64) 112 ∗
        ptsToUninit (spF + 0x4d0#64) 344 ∗ ptsToUninit (spF + 0x23b0#64) 48 ∗
        RunSpecPost m sretPtr callPtr storesPtr inputPtr dqIn dqFs dqTape entries (2#8 :: body)
          physFloor slotsFloor (cliRunEvalWith ops hops entries (.recv rName rDev) st (2#8 :: body) tape)) := by
  rcases sp_off_props 0x320 48 hsp_nz hsp_al hsp_bnd (by decide) (by decide) (by decide) with ⟨h320_nz, h320_al, h320_bnd⟩
  rcases sp_off_props 0x4d0 120 hsp_nz hsp_al hsp_bnd (by decide) (by decide) (by decide) with ⟨h4d0_nz, h4d0_al, h4d0_120⟩
  rcases sp_off_props 0x220 32 hsp_nz hsp_al hsp_bnd (by decide) (by decide) (by decide) with ⟨h220_nz, h220_al, _⟩
  rcases sp_off_props 0x260 32 hsp_nz hsp_al hsp_bnd (by decide) (by decide) (by decide) with ⟨h260_nz, h260_al, h260_bnd⟩
  rcases aligned_off_props (base := storesPtr) (off := 240) (sz := 40) hstores_al (by decide) (by decide)
    (by clear * - hstores; omega) (Or.inl hstores_nz) with ⟨hsess_nz, hsess_al, _⟩
  have hstores80 : storesPtr.toNat + 80 ≤ 2 ^ 64 := by clear * - hstores; omega
  have hstk_dec : hops.hrmStack ≤ remCap := by clear * - hstack; omega
  have hstk_drop : 32 + m.freeStackNeed ≤ remCap := by clear * - hstack; omega
  unfold ReachesAt; have v0d88 := hpl.hrm.no_veneers cliRunAtom.id 0x0d88; have v0d90 := hpl.storesDrop.no_veneers cliRunAtom.id 0x0d90
  have hpanic_eq : (cliRunEvalWith ops hops entries (.recv rName rDev) st (2#8 :: body) tape).isPanic =
      (hops.decSignalEval entries sm rName rDev lName lDev st.identityOwn st.identityPeers st.sessions tape).isPanic := by
    simp only [cliRunEvalWith, hme, htry]; cases hops.decSignalEval entries sm rName rDev lName lDev st.identityOwn st.identityPeers st.sessions tape <;> rfl
  have hdqFs_dec : (hops.decSignalEval entries sm rName rDev lName lDev st.identityOwn st.identityPeers st.sessions tape).isPanic = true → dqFs = .full := hpanic_eq ▸ hdqFs
  rw [hpanic_eq]; sep_rw [smOwn_detach m.Block (spF + 0x4d0#64) sm smAddrs]; sym_open_inv as ⟨pqCap, bs120, _, hbs120, hpq63, hw0_pq⟩
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
    (run_reloc_sm_a_07f0_at rb0 rb spF storesPtr sretPtr lPtr lCap pqCap remCap bs120 hsp_al hbs120 hpq63 hw0_pq hsp hx19 hx20 hx21 hx26 hx28 hsimd) ?_
  sym_open_inv as ⟨rbA, hx8A, hspA, hx19A, hx20A, hx21A, hx26A, hx28A, hsimdA⟩
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
    (run_reloc_sm_b_0d24_at rb0 rbA spF storesPtr sretPtr lPtr lCap remCap bs120 hsp_al h4d0_120 hbs120 hx8A hspA hx19A hx20A hx21A hx26A hx28A hsimdA) ?_
  sym_open_inv as ⟨rbC, hx8C, hx0C, hx1C, hx2C, hx3C, hx4C, hx5C, hx6C, hspC, hx19C, hx20C, hx21C, hx26C, hx28C, hsimdC⟩
  sep_rw [smOwn_reattach m.Block (dst := spF + 0x4d0#64) (sm := sm) (addrs := smAddrs) (bs120 := bs120) h4d0_120]
  have hrbC : rbC = { rbC with x8 := spF + 0x320#64, x0 := spF + 0x4d0#64, x1 := spF + 0x220#64, x2 := spF + 0x260#64,
                               x3 := storesPtr + 240#64, x4 := pl.atomAddr sessionStoreVtAtom.id, x5 := storesPtr,
                               x6 := pl.atomAddr identityStoreVtAtom.id, sp := spF, x19 := storesPtr, x20 := sretPtr,
                               x21 := BitVec.ofNat 64 lCap, x26 := spF + 0x4d0#64, x28 := lPtr } := by
    cases rbC; dsimp only at hx8C hx0C hx1C hx2C hx3C hx4C hx5C hx6C hspC hx19C hx20C hx21C hx26C hx28C
    rw [hx8C, hx0C, hx1C, hx2C, hx3C, hx4C, hx5C, hx6C, hspC, hx19C, hx20C, hx21C, hx26C, hx28C]
  rw [hrbC]
  have hbor_me := cliAddr_borrow_half m.Block (ptr := spF + 0x260#64) (lPtr := lPtr)
    (lCap := lCap) (qTail := qTail) (lName := lName) (lDev := lDev) (pad7 := padMe7) h260_bnd hpadMe7 hl_le hl63 hl_ne hl_bnd hqTail
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hbor_me; sep_rw [hbor_me]
  sep_rw [storesOwn_split3 pl m.Block storesPtr st]
  have hcall_dec := hrm.decrypt_signal_ok (spF + 0x320#64) (spF + 0x4d0#64) (spF + 0x220#64) (spF + 0x260#64)
    (storesPtr + 240#64) storesPtr nextPtr .full .full (.own Qp.half) dqFs dqTape
    entries sm smAddrs rName rDev lName lDev st.identityOwn st.identityPeers st.sessions tape paT saT
  sym_call hcall_dec
  have hcs_dec := ‹CalleeSavedPreserved _ _›; sym_bind_regs rbD; have hsimd_dec : RunSimdSaved rb0 rbD := runSimdSaved_step hcs_dec hsimdC
  cases hdec : hops.decSignalEval entries sm rName rDev lName lDev st.identityOwn st.identityPeers st.sessions tape with
  | panic => dsimp only; exact Reaches.assert_pure (φ := False) (by sep_cancel) False.elim
  | err =>
    dsimp only; sym_open_inv as ⟨paE, saE, c1, c2, c3, np', tp', hpaE, hsaE⟩
    sep_rw [storesOwn_unsplit3 pl m.Block storesPtr st c1 c2 c3]
    refine reaches_cliAddr_unborrow_raw m.Block (spF + 0x260#64) lCap lPtr lName lDev padMe7 (by sep_frame; exact Entails.rfl) ?_
    refine reaches_open_cliAddr_raw m.Block (spF + 0x220#64) rName rDev (by sep_frame; exact Entails.rfl) fun pCap pPtr hp63 _ => ?_
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; sym_steps to 0x0d90
    sym_call (cli_drop_glue_signal_message_atom_ok m (spF + 0x4d0#64) sm smAddrs paE saE hpl.storesDrop (cliAllLoadedCtx_to_storesDrop hctx) hrt hm)
    have hcs_dr := ‹CalleeSavedPreserved _ _›; sym_bind_regs rbDr
    refine reaches_merge_uninit2 (spF + 0x4d0#64) (spF + 0x548#64) 120 224 (by decide) (by bv_omega) (by sep_frame; exact Entails.rfl) ?_
    rw [show cliRunEvalWith ops hops entries (.recv rName rDev) st (2#8 :: body) tape = .err by simp [cliRunEvalWith, hme, htry, hdec]]
    exact reaches_bind_framed (by sep_frame; exact Entails.rfl)
      (run_recv_finish_0d94_at (ctx := ctx) m rb0 rbDr spF sretPtr callPtr storesPtr inputPtr np' lPtr pPtr lCap pCap
        dqIn dqFs dqTape entries { st with identityOwn := c1, identityPeers := c2, sessions := c3 } (2#8 :: body) tp' none
        paE saE physFloor slotsFloor remCap hpl hctx hrt hm hsp_al hsp_bnd hsret hstores
        (by clear * - hstack; omega) hl63 hp63 (by clear * - hpa_fl hpaE; omega) (by clear * - hsa_fl hsaE; omega)
        rfl rfl rfl rfl rfl rfl (runSimdSaved_step hcs_dr hsimd_dec))
      (by sym_open_inv as ⟨rb1, hsp1, hsimd1⟩; sym_pack_post [rb1])
  | ok val =>
    rcases val with ⟨pt, c1, c2, c3⟩; dsimp only; sym_open_inv as ⟨paO, saO, np', tp', hpaO, hsaO⟩
    sep_rw [storesOwn_unsplit3 pl m.Block storesPtr st c1 c2 c3]
    refine reaches_cliAddr_unborrow_raw m.Block (spF + 0x260#64) lCap lPtr lName lDev padMe7 (by sep_frame; exact Entails.rfl) ?_
    refine reaches_open_cliAddr_raw m.Block (spF + 0x220#64) rName rDev (by sep_frame; exact Entails.rfl) fun pCap pPtr hp63 _ => ?_
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; sym_steps to 0x0d90
    sym_call (cli_drop_glue_signal_message_atom_ok m (spF + 0x4d0#64) sm smAddrs paO saO hpl.storesDrop (cliAllLoadedCtx_to_storesDrop hctx) hrt hm)
    have hcs_dr := ‹CalleeSavedPreserved _ _›; sym_bind_regs rbDr
    refine reaches_merge_uninit2 (spF + 0x4d0#64) (spF + 0x548#64) 120 224 (by decide) (by bv_omega) (by sep_frame; exact Entails.rfl) ?_
    let st' : StoresState := { st with identityOwn := c1, identityPeers := c2, sessions := c3 }
    rw [show cliRunEvalWith ops hops entries (.recv rName rDev) st (2#8 :: body) tape = .ok (st', pt) by simp [cliRunEvalWith, hme, htry, hdec, st']]
    exact reaches_bind_framed (by sep_frame; exact Entails.rfl)
      (run_recv_finish_0d94_at (ctx := ctx) m rb0 rbDr spF sretPtr callPtr storesPtr inputPtr np' lPtr pPtr lCap pCap
        dqIn dqFs dqTape entries st' (2#8 :: body) tp' (some pt)
        paO saO physFloor slotsFloor remCap hpl hctx hrt hm hsp_al hsp_bnd hsret hstores
        (by clear * - hstack; omega) hl63 hp63 (by clear * - hpa_fl hpaO; omega) (by clear * - hsa_fl hsaO; omega)
        rfl rfl rfl rfl rfl rfl (runSimdSaved_step hcs_dr hsimd_dec))
      (by sym_open_inv as ⟨rb1, hsp1, hsimd1⟩; sym_pack_post [rb1])

set_option maxHeartbeats 400000 in
private theorem run_recv_signal_07e0_at {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx abortEnv abortPre : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    {F : ShaCompress} {K : MlKem} (ops : CliProtocolModelOps) (hops : CliHrmModelOps)
    (ext : CliExtProtocol onExit pl ctx m F K ops abortPre) (hrm : CliHrmContracts onExit pl ctx m hops abortEnv)
    (rb0 rb : MachineRegs) (spF sretPtr callPtr storesPtr inputPtr nextPtr lPtr : BitVec 64)
    (lCap : Nat) (qTail : BitVec 128) (padMe7 : List (BitVec 8))
    (dqIn dqFs dqTape : Dfrac) (entries : FsPath → Option FsEntry)
    (rName : List (BitVec 8)) (rDev : BitVec 8) (lName : List (BitVec 8)) (lDev : BitVec 8)
    (st : StoresState) (body tape : List (BitVec 8)) (paCur saCur physFloor slotsFloor remCap : Nat)
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp_nz : spF ≠ 0#64) (hsp_al : spF.toNat % 16 = 0) (hsp_bnd : spF.toNat + 10736 ≤ 2 ^ 64) (hsret : sretPtr.toNat + 344 ≤ 2 ^ 64)
    (hstores_nz : storesPtr ≠ 0#64) (hstores_al : storesPtr.toNat % 8 = 0) (hstores : storesPtr.toNat + 320 ≤ 2 ^ 64)
    (hin_bnd : inputPtr.toNat + (2#8 :: body).length ≤ 2 ^ 64) (hin_lt : (2#8 :: body).length < 2 ^ 30) (hbody_cap : body.length ≤ 2097152)
    (hpadMe7 : padMe7.length = 7) (hl_le : lName.length ≤ lCap) (hl63 : lCap < 2 ^ 63) (hl_ne : lPtr ≠ 0#64) (hl_bnd : lPtr.toNat + lCap ≤ 2 ^ 64)
    (hqTail : leBytes128 qTail = leBytes64 (BitVec.ofNat 64 lName.length) ++ (lDev :: padMe7))
    (hstack : 96 + m.freeStackNeed + ops.callStack + hops.hrmStack ≤ remCap)
    (hme : resolveOwnAddress? entries st.identityOwn = some (lName, lDev))
    (hdom : cliRunDomWith ops hops entries (.recv rName rDev) st (2#8 :: body) tape)
    (hdqFs : (cliRunEvalWith ops hops entries (.recv rName rDev) st (2#8 :: body) tape).isPanic = true → dqFs = .full)
    (hpa_in : ops.tryFromPhys + hops.hrmPhys body.length ≤ paCur) (hsa_in : ops.tryFromSlots + hops.hrmSlots body.length ≤ saCur)
    (hpa_fl : physFloor ≤ paCur - ops.tryFromPhys - hops.hrmPhys body.length) (hsa_fl : slotsFloor ≤ saCur - ops.tryFromSlots - hops.hrmSlots body.length)
    (hsp : rb.sp = spF) (hx19 : rb.x19 = storesPtr) (hx20 : rb.x20 = sretPtr) (hx21 : rb.x21 = BitVec.ofNat 64 lCap)
    (hx23 : rb.x23 = inputPtr) (hx24 : rb.x24 = BitVec.ofNat 64 (body.length + 1)) (hx26 : rb.x26 = spF + 0x4d0#64) (hx28 : rb.x28 = lPtr)
    (hsimd : RunSimdSaved rb0 rb) :
    ReachesAt onExit (pl.atomAddr cliRunAtom.id + 0x07e0#64) (pl.atomAddr cliRunAtom.id + 0x2c84#64)
      (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb ∗ StackBelow spF remCap ∗ ptsToUninit (spF + 0x208#64) 24 ∗
        CliAddressOwn m.Block (spF + 0x220#64) .full rName rDev ∗ ptsToU64 (spF + 0x260#64) .full (BitVec.ofNat 64 lCap) ∗
        ptsToU64 (spF + 0x268#64) .full lPtr ∗ ptsToU128 (spF + 0x270#64) .full qTail ∗ ptsTo lPtr .full lName ∗ VecU8Tail m.Block lCap lPtr .full lName ∗
        ptsToUninit (spF + 0x320#64) 48 ∗ ptsToUninit (spF + 0x380#64) 16 ∗ ptsToUninit (spF + 0x460#64) 112 ∗ ptsToUninit (spF + 0x4d0#64) 344 ∗
        ptsToUninit (spF + 0x23b0#64) 48 ∗ ptsToUninit callPtr 56 ∗ ptsToUninit sretPtr 344 ∗ StoresOwn pl m.Block storesPtr .full st ∗
        ptsTo inputPtr dqIn (2#8 :: body) ∗ CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗ openatCap ∗ fsEntries dqFs entries ∗ m.Heap paCur saCur ∗
        (if (cliRunEvalWith ops hops entries (.recv rName rDev) st (2#8 :: body) tape).isPanic then abortEnv else emp))
      (∃ₛ rb1 : MachineRegs, ⌜rb1.sp = spF ∧ RunSimdSaved rb0 rb1⌝ ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb1 ∗ StackBelow spF remCap ∗
        ptsToUninit (spF + 0x208#64) 24 ∗ ptsToUninit (spF + 0x220#64) 32 ∗ ptsToUninit (spF + 0x260#64) 32 ∗ ptsToUninit (spF + 0x320#64) 48 ∗
        ptsToUninit (spF + 0x380#64) 16 ∗ ptsToUninit (spF + 0x460#64) 112 ∗ ptsToUninit (spF + 0x4d0#64) 344 ∗ ptsToUninit (spF + 0x23b0#64) 48 ∗
        RunSpecPost m sretPtr callPtr storesPtr inputPtr dqIn dqFs dqTape entries (2#8 :: body) physFloor slotsFloor
          (cliRunEvalWith ops hops entries (.recv rName rDev) st (2#8 :: body) tape)) := by
  rcases sp_off_props 0x4d0 120 hsp_nz hsp_al hsp_bnd (by decide) (by decide) (by decide) with ⟨_, h4d0_al, h4d0_120⟩
  rcases sp_off_props 0x23b0 48 hsp_nz hsp_al hsp_bnd (by decide) (by decide) (by decide) with ⟨_, _, h23b0_48⟩
  have hbody_lt32 : body.length < 2 ^ 32 := by clear * - hin_lt; simp only [List.length_cons] at hin_lt; omega
  have hbody_bnd : (inputPtr + 1#64).toNat + body.length ≤ 2 ^ 64 := by clear * - hin_bnd; simp only [List.length_cons] at hin_bnd; bv_omega
  have hpa_tf : ops.tryFromPhys ≤ paCur := by clear * - hpa_in; omega
  have hsa_tf : ops.tryFromSlots ≤ saCur := by clear * - hsa_in; omega
  have hstk_tf : ops.callStack ≤ remCap := by clear * - hstack; omega
  have hsub1 : BitVec.ofNat 64 (body.length + 1) - 1#64 = BitVec.ofNat 64 body.length := by clear * - hbody_lt32; bv_omega
  unfold ReachesAt; have v07ec := hpl.hrm.no_veneers cliRunAtom.id 0x07ec; have v0fe8 := hpl.storesDrop.no_veneers cliRunAtom.id 0x0fe8
  have hrb : rb = { rb with sp := spF, x19 := storesPtr, x20 := sretPtr, x21 := BitVec.ofNat 64 lCap, x23 := inputPtr,
                            x24 := BitVec.ofNat 64 (body.length + 1), x26 := spF + 0x4d0#64, x28 := lPtr } := by
    cases rb; dsimp only at hsp hx19 hx20 hx21 hx23 hx24 hx26 hx28; rw [hsp, hx19, hx20, hx21, hx23, hx24, hx26, hx28]
  rw [hrb, ptsToUninit_add (addr := spF + 0x4d0#64) (m := 120) (n := 224) (by decide)]
  have hin_split : ptsTo inputPtr dqIn (2#8 :: body) = (ptsTo inputPtr dqIn [2#8] ∗ ptsTo (inputPtr + 1#64) dqIn body) := by
    simpa using ptsTo_append (addr := inputPtr) (dq := dqIn) (bs1 := [2#8]) (bs2 := body) (by clear * - hbody_lt32; simp; omega)
  rw [hin_split]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sym_steps to 0x07ec; rw [hsub1]
  rcases hdom with ⟨_, hdom_recv⟩; simp only [hme] at hdom_recv
  rcases hdom_recv with ⟨hdom_tf, hdom_dec⟩
  sym_call (ext.signal_msg_try_from_ok (spF + 0x4d0#64) (inputPtr + 1#64) dqIn body paCur saCur hdom_tf)
  have hcs_tf := ‹CalleeSavedPreserved _ _›; sym_bind_regs rbT; have hsimd_tf : RunSimdSaved rb0 rbT := runSimdSaved_step hcs_tf hsimd
  sym_open_inv as ⟨paT, saT, hpaT, hsaT⟩; sep_rw [Entails.of_eq hin_split.symm]
  cases htry : ops.signalMsgTryFromEval body with
  | error err =>
    rw [show cliRunEvalWith ops hops entries (.recv rName rDev) st (2#8 :: body) tape = .err by simp [cliRunEvalWith, hme, htry]]
    dsimp only [HrmSpecs.HrmEval.isPanic, ↓reduceIte, SignalMessageResultOwn]
    sym_open_inv as ⟨tail64, _, htail64⟩; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    sep_rw [speOwn_to_any m.Block (spF + 0x4d8#64) .full err]
    sep_rw [speAnyOwn_detach6 m.Block (spF + 0x4d8#64)]; sym_open_inv as ⟨w0, w1, w2, w3, w4, w5, _, _, _⟩
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    have hq01 := ptsToU64_pair_u128 (spF + 0x4d8#64) w0 w1; have hq23 := ptsToU64_pair_u128 (spF + 0x4e8#64) w2 w3
    have hq45 := ptsToU64_pair_u128 (spF + 0x4f8#64) w4 w5; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hq01 hq23 hq45
    sep_rw [Entails.of_eq hq01]; sep_rw [Entails.of_eq hq23]; sep_rw [Entails.of_eq hq45]
    rw [ptsToUninit_add (addr := spF + 0x23b0#64) (m := 16) (n := 32) (by decide), ptsToUninit_add (m := 16) (n := 16) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; sym_steps to 0x0fe8
    have hd01 := (ptsToU64_pair_u128 (spF + 0x23b0#64) w0 w1).symm; have hd23 := (ptsToU64_pair_u128 (spF + 0x23c0#64) w2 w3).symm
    have hd45 := (ptsToU64_pair_u128 (spF + 0x23d0#64) w4 w5).symm; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hd01 hd23 hd45
    sep_rw [Entails.of_eq hd01]; sep_rw [Entails.of_eq hd23]; sep_rw [Entails.of_eq hd45]
    have hre := speAnyOwn_reattach6 m.Block (dst := spF + 0x23b0#64) (w0 := w0) (w1 := w1) (w2 := w2) (w3 := w3) (w4 := w4) (w5 := w5) h23b0_48
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hre; sep_rw [hre]
    refine reaches_forget_ptsTo (spF + 0x4d0#64) 8 (by dsimp (config := { failIfUnchanged := false }) only [ptsToU64]; sep_frame; exact Entails.rfl) rfl ?_
    refine reaches_reclaim_q3 (spF + 0x4d8#64) _ _ _ (by dsimp (config := { failIfUnchanged := false }) only [ptsToU128]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit2 (spF + 0x4d0#64) (spF + 0x4d8#64) 8 48 (by decide) (by bv_omega) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo (spF + 0x508#64) 64 (by sep_frame; exact Entails.rfl) htail64
      (reaches_merge_uninit2 (spF + 0x4d0#64) (spF + 0x508#64) 56 64 (by decide) (by bv_omega) (by sep_frame; exact Entails.rfl) ?_)
    refine reaches_merge_uninit2 (spF + 0x4d0#64) (spF + 0x548#64) 120 224 (by decide) (by bv_omega) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_prep_recv_err m.Block spF lPtr lCap qTail lName rName rDev hl_le hl_ne hl_bnd (by sep_frame; exact Entails.rfl) fun pCap pPtr hp63 => ?_
    have hstk_sp : 32 + m.freeStackNeed ≤ remCap := by clear * - hstack; omega
    sym_call (cli_drop_glue_spe_any_atom_ok m (spF + 0x23b0#64) paT saT hpl.storesDrop (cliAllLoadedCtx_to_storesDrop hctx) hrt hm)
    have hcs_sp := ‹CalleeSavedPreserved _ _›; sym_bind_regs rbS
    exact reaches_bind_framed (by sep_frame; exact Entails.rfl)
      (run_recv_err_0fec_at (ctx := ctx) m rb0 rbS spF sretPtr callPtr storesPtr inputPtr nextPtr lPtr pPtr lCap pCap
        dqIn dqFs dqTape entries st (2#8 :: body) tape paT saT physFloor slotsFloor remCap
        hpl hctx hrt hm hsp_al hsp_bnd hsret (by clear * - hstack; omega) hl63 hp63
        (by clear * - hpa_fl hpaT; omega) (by clear * - hsa_fl hsaT; omega) rfl rfl rfl rfl rfl (runSimdSaved_step hcs_sp hsimd_tf))
      (by sym_open_inv as ⟨rb1, hsp1, hsimd1⟩; sym_pack_post [rb1])
  | ok sm =>
    have hser_len : sm.serialized.length = body.length := ops.signalMsgTryFrom_ser_len body sm hdom_tf htry
    exact reaches_bind_framed (by dsimp only; sep_frame; exact Entails.rfl)
      (run_recv_signal_ok_07f0_at (ctx := ctx) m ops hops hrm rb0 rbT spF sretPtr callPtr storesPtr inputPtr nextPtr lPtr
        lCap qTail padMe7 dqIn dqFs dqTape entries rName rDev lName lDev st body tape sm sm.addresses
        paT saT physFloor slotsFloor remCap hpl hctx hrt hm hsp_nz hsp_al hsp_bnd hsret
        hstores_nz hstores_al hstores hpadMe7 hl_le hl63 hl_ne hl_bnd hqTail
        (by clear * - hstack; omega) hme htry rfl hdqFs (hdom_dec sm htry)
        (by rw [hser_len]; clear * - hpa_in hpaT; omega) (by rw [hser_len]; clear * - hsa_in hsaT; omega)
        (by rw [hser_len]; clear * - hpa_fl hpaT; omega) (by rw [hser_len]; clear * - hsa_fl hsaT; omega)
        rfl rfl rfl rfl rfl rfl hsimd_tf)
      (by sym_open_inv as ⟨rb1, hsp1, hsimd1⟩; sym_pack_post [rb1])

/-! ## 3. `wirePrekey` (`3#8 :: body`) Relocation & Decrypt Arm (`+0x0984..+0x2c84`) -/

set_option maxHeartbeats 400000 in
private theorem run_reloc_pksm_a_0994_at {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb0 rb : MachineRegs) (spF storesPtr sretPtr lPtr : BitVec 64)
    (lCap pqCap remCap : Nat) (bs248 : List (BitVec 8))
    (hsp_al : spF.toNat % 16 = 0) (h1770_bnd : (spF + 0x1770#64).toNat + 200 ≤ 2 ^ 64)
    (hbs248 : bs248.length = 248) (hpq63 : pqCap < 2 ^ 63)
    (hw0_pq : word64OfBytesLE bs248 0 = BitVec.ofNat 64 pqCap)
    (hsp : rb.sp = spF) (hx19 : rb.x19 = storesPtr) (hx20 : rb.x20 = sretPtr)
    (hx21 : rb.x21 = BitVec.ofNat 64 lCap) (hx26 : rb.x26 = spF + 0x4d0#64)
    (hx27 : rb.x27 = spF + 0x1750#64) (hx28 : rb.x28 = lPtr) (hsimd : RunSimdSaved rb0 rb) :
    ReachesAt onExit (pl.atomAddr cliRunAtom.id + 0x0994#64) (pl.atomAddr cliRunAtom.id + 0x0a24#64)
      (CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb ∗ StackBelow spF remCap ∗
        ptsToUninit (spF + 0x2a0#64) 40 ∗ ptsTo (spF + 0x4d0#64) .full bs248 ∗
        ptsToUninit (spF + 0x1770#64) 200)
      (∃ₛ r1 : MachineRegs,
        ⌜r1.x8 = word64OfBytesLE (AtomSep.Pure.readSlice bs248 8 8) 0 ∧
          r1.x9 = word64OfBytesLE (AtomSep.Pure.readSlice bs248 0 8) 0 ∧
          r1.simd.v0 = word128OfBytesLE (AtomSep.Pure.readSlice bs248 16 16) 0 ∧
          r1.simd.v1 = word128OfBytesLE (AtomSep.Pure.readSlice bs248 32 16) 0 ∧
          r1.sp = spF ∧ r1.x19 = storesPtr ∧ r1.x20 = sretPtr ∧
          r1.x21 = BitVec.ofNat 64 lCap ∧ r1.x26 = spF + 0x4d0#64 ∧ r1.x28 = lPtr ∧
          RunSimdSaved rb0 r1⌝ ∗
        CodeAtomLoaded cliRunAtom pl ∗ regsOwn r1 ∗ StackBelow spF remCap ∗
        ptsToUninit (spF + 0x2a0#64) 40 ∗ ptsToUninit (spF + 0x4d0#64) 248 ∗
        ptsTo (spF + 0x1770#64) .full (bs248.drop 48)) := by
  unfold ReachesAt
  have hrb : rb = { rb with sp := spF, x19 := storesPtr, x20 := sretPtr, x21 := BitVec.ofNat 64 lCap,
                            x26 := spF + 0x4d0#64, x27 := spF + 0x1750#64, x28 := lPtr } := by
    cases rb; dsimp only at hsp hx19 hx20 hx21 hx26 hx27 hx28; rw [hsp, hx19, hx20, hx21, hx26, hx27, hx28]
  rw [hrb]
  have hw0 := (readSlice0_8_word64 (bs := bs248) (by clear * - hbs248; omega)).trans hw0_pq
  have hpq_ne_neg1 : BitVec.ofNat 64 pqCap + 1#64 ≠ 0#64 := by bv_omega
  rw [ptsToUninit_add (addr := spF + 0x1770#64) (m := 8) (n := 192) (by decide),
      ptsToUninit_add (m := 16) (n := 176) (by decide), ptsToUninit_add (m := 16) (n := 160) (by decide),
      ptsToUninit_add (m := 16) (n := 144) (by decide), ptsToUninit_add (m := 16) (n := 128) (by decide),
      ptsToUninit_add (m := 16) (n := 112) (by decide), ptsToUninit_add (m := 16) (n := 96) (by decide),
      ptsToUninit_add (m := 16) (n := 80) (by decide), ptsToUninit_add (m := 16) (n := 64) (by decide),
      ptsToUninit_add (m := 16) (n := 48) (by decide), ptsToUninit_add (m := 16) (n := 32) (by decide),
      ptsToUninit_add (m := 16) (n := 16) (by decide),
      ptsToUninit_add (addr := spF + 0x2a0#64) (m := 32) (n := 8) (by decide)]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_steps to 0x09b4; sym_branch hb_err
  · exfalso; rw [hw0] at hb_err; exact hpq_ne_neg1 (beq_iff_eq.mp hb_err)
  · sym_steps to 0x0a24
    refine reaches_forget_ptsTo (spF + 0x4d0#64) 248 (by sep_frame; exact Entails.rfl) hbs248 ?_
    refine reaches_forget_ptsTo (spF + 0x2a0#64) 32 (by sep_frame; exact Entails.rfl) (by simp) ?_
    forget_m (spF + 0x2a0#64) (spF + 0x2c0#64) 32 8
    have hjoin := join_copied_200 (dst := spF + 0x1770#64) (tl := bs248.drop 48) h1770_bnd (by simp [hbs248])
    simp only [readSlice_drop, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd] at hjoin
    refine Reaches.mono_pre (P' := ptsTo (spF + 0x1770#64) .full (bs248.drop 48) ∗ _)
      (by rw [← hjoin]; dsimp (config := { failIfUnchanged := false }) only [ptsToU64, ptsToU128]; sep_frame; exact Entails.rfl) ?_
    sym_bind_regs r1; sym_pack_post [r1]

set_option maxHeartbeats 400000 in
private theorem run_reloc_pksm_b_0a24_at {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb0 r1 : MachineRegs) (spF storesPtr sretPtr lPtr : BitVec 64)
    (lCap pqCap remCap : Nat) (bs248 : List (BitVec 8))
    (hsp_al : spF.toNat % 16 = 0) (hbs248 : bs248.length = 248) (hpq63 : pqCap < 2 ^ 63)
    (hw0_pq : word64OfBytesLE bs248 0 = BitVec.ofNat 64 pqCap)
    (hx8 : r1.x8 = word64OfBytesLE (AtomSep.Pure.readSlice bs248 8 8) 0)
    (hx9 : r1.x9 = word64OfBytesLE (AtomSep.Pure.readSlice bs248 0 8) 0)
    (hv0 : r1.simd.v0 = word128OfBytesLE (AtomSep.Pure.readSlice bs248 16 16) 0)
    (hv1 : r1.simd.v1 = word128OfBytesLE (AtomSep.Pure.readSlice bs248 32 16) 0)
    (hsp : r1.sp = spF) (hx19 : r1.x19 = storesPtr) (hx20 : r1.x20 = sretPtr)
    (hx21 : r1.x21 = BitVec.ofNat 64 lCap) (hx26 : r1.x26 = spF + 0x4d0#64) (hx28 : r1.x28 = lPtr)
    (hsimd : RunSimdSaved rb0 r1) :
    ReachesAt onExit (pl.atomAddr cliRunAtom.id + 0x0a24#64) (pl.atomAddr cliRunAtom.id + 0x0aa0#64)
      (CodeAtomLoaded cliRunAtom pl ∗ regsOwn r1 ∗ StackBelow spF remCap ∗
        ptsToUninit (spF + 0x3e0#64) 240 ∗ ptsToUninit (spF + 0x1750#64) 32 ∗
        ptsTo (spF + 0x1770#64) .full (bs248.drop 48))
      (∃ₛ r2 : MachineRegs,
        ⌜r2.x8 = word64OfBytesLE (AtomSep.Pure.readSlice bs248 8 8) 0 ∧
          r2.x9 = word64OfBytesLE (AtomSep.Pure.readSlice bs248 0 8) 0 ∧
          r2.sp = spF ∧ r2.x19 = storesPtr ∧ r2.x20 = sretPtr ∧
          r2.x21 = BitVec.ofNat 64 lCap ∧ r2.x26 = spF + 0x4d0#64 ∧ r2.x28 = lPtr ∧
          RunSimdSaved rb0 r2⌝ ∗
        CodeAtomLoaded cliRunAtom pl ∗ regsOwn r2 ∗ StackBelow spF remCap ∗
        ScratchSlots3e0 spF bs248 ∗ ptsToUninit (spF + 0x1750#64) 232) := by
  unfold ReachesAt
  have hr1 : r1 = { r1 with x8 := word64OfBytesLE (AtomSep.Pure.readSlice bs248 8 8) 0,
                            x9 := word64OfBytesLE (AtomSep.Pure.readSlice bs248 0 8) 0,
                            sp := spF, x19 := storesPtr, x20 := sretPtr, x21 := BitVec.ofNat 64 lCap,
                            x26 := spF + 0x4d0#64, x28 := lPtr,
                            simd := { r1.simd with v0 := word128OfBytesLE (AtomSep.Pure.readSlice bs248 16 16) 0,
                                                   v1 := word128OfBytesLE (AtomSep.Pure.readSlice bs248 32 16) 0 } } := by
    have hs : r1.simd = { r1.simd with v0 := word128OfBytesLE (AtomSep.Pure.readSlice bs248 16 16) 0,
                                       v1 := word128OfBytesLE (AtomSep.Pure.readSlice bs248 32 16) 0 } := by
      revert hv0 hv1; cases r1.simd; intro hv0 hv1; dsimp only at hv0 hv1 ⊢; rw [hv0, hv1]
    cases r1; dsimp only at hx8 hx9 hs hsp hx19 hx20 hx21 hx26 hx28 ⊢
    rw [hx8, hx9, hsp, hx19, hx20, hx21, hx26, hx28, ← hs]
  rw [hr1]
  have hw0 := (readSlice0_8_word64 (bs := bs248) (by clear * - hbs248; omega)).trans hw0_pq
  have hpq_ne_neg1 : BitVec.ofNat 64 pqCap + 1#64 ≠ 0#64 := by bv_omega
  rw [ptsToUninit_add (addr := spF + 0x1750#64) (m := 16) (n := 16) (by decide),
      ptsToUninit_add (addr := spF + 0x3e0#64) (m := 16) (n := 224) (by decide),
      ptsToUninit_add (m := 32) (n := 192) (by decide), ptsToUninit_add (m := 16) (n := 176) (by decide),
      ptsToUninit_add (m := 16) (n := 160) (by decide), ptsToUninit_add (m := 16) (n := 144) (by decide),
      ptsToUninit_add (m := 16) (n := 128) (by decide), ptsToUninit_add (m := 8) (n := 120) (by decide),
      ptsToUninit_add (m := 8) (n := 112) (by decide), ptsToUninit_add (m := 16) (n := 96) (by decide),
      ptsToUninit_add (m := 16) (n := 80) (by decide), ptsToUninit_add (m := 16) (n := 64) (by decide),
      ptsToUninit_add (m := 16) (n := 48) (by decide), ptsToUninit_add (m := 16) (n := 32) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [ptsToUninit_add (addr := spF + 0x4b0#64) (m := 16) (n := 16) (by decide)]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_steps to 0x0a9c; sym_branch hb_err
  · exfalso; rw [hw0] at hb_err; exact hpq_ne_neg1 (beq_iff_eq.mp hb_err)
  · refine reaches_forget_ptsTo (spF + 0x1750#64) 16 (by sep_frame; exact Entails.rfl) rfl ?_
    forget_m (spF + 0x1750#64) (spF + 0x1760#64) 16 16
    refine reaches_forget_ptsTo (spF + 0x1770#64) 200 (by sep_frame; exact Entails.rfl) (by simp [hbs248])
      (reaches_merge_uninit2 (spF + 0x1750#64) (spF + 0x1770#64) 32 200 (by decide) (by bv_omega) (by sep_frame; exact Entails.rfl) ?_)
    sym_bind_regs r2; dsimp only [ScratchSlots3e0, ScratchSlotsC1, ScratchSlotsC2]; sym_pack_post [r2]

set_option maxHeartbeats 400000 in
private theorem run_reloc_pksm_c1_0aa0_at {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb0 r2 : MachineRegs) (spF storesPtr sretPtr lPtr : BitVec 64) (lCap remCap : Nat) (bs248 : List (BitVec 8))
    (hsp_al : spF.toNat % 16 = 0) (hx8 : r2.x8 = word64OfBytesLE (AtomSep.Pure.readSlice bs248 8 8) 0)
    (hx9 : r2.x9 = word64OfBytesLE (AtomSep.Pure.readSlice bs248 0 8) 0) (hsp : r2.sp = spF)
    (hx19 : r2.x19 = storesPtr) (hx20 : r2.x20 = sretPtr) (hx21 : r2.x21 = BitVec.ofNat 64 lCap)
    (hx26 : r2.x26 = spF + 0x4d0#64) (hx28 : r2.x28 = lPtr) (hsimd : RunSimdSaved rb0 r2) :
    ReachesAt onExit (pl.atomAddr cliRunAtom.id + 0x0aa0#64) (pl.atomAddr cliRunAtom.id + 0x0b08#64)
      (CodeAtomLoaded cliRunAtom pl ∗ regsOwn r2 ∗ StackBelow spF remCap ∗ ScratchSlotsC1 spF bs248 ∗
        ptsToUninit (spF + 0x4d0#64) 48 ∗ ptsToUninit (spF + 0x510#64) 32 ∗ ptsToUninit (spF + 0x580#64) 16)
      (∃ₛ rM : MachineRegs,
        ⌜rM.x4 = pl.atomAddr sessionStoreVtAtom.id ∧ rM.x6 = pl.atomAddr identityStoreVtAtom.id ∧
          rM.x8 = word64OfBytesLE (AtomSep.Pure.readSlice bs248 240 8) 0 ∧ rM.x9 = storesPtr + 120#64 ∧
          rM.x10 = pl.atomAddr kyberPreKeyStoreVtAtom.id ∧ rM.x11 = pl.atomAddr preKeyStoreVtAtom.id ∧
          rM.simd.v0 = word128OfBytesLE (AtomSep.Pure.readSlice bs248 96 16) 0 ∧ rM.simd.v1 = word128OfBytesLE (AtomSep.Pure.readSlice bs248 144 16) 0 ∧
          rM.simd.v2 = word128OfBytesLE (AtomSep.Pure.readSlice bs248 48 16) 0 ∧ rM.simd.v3 = word128OfBytesLE (AtomSep.Pure.readSlice bs248 160 16) 0 ∧
          rM.simd.v4 = word128OfBytesLE (AtomSep.Pure.readSlice bs248 208 16) 0 ∧ rM.sp = spF ∧ rM.x19 = storesPtr ∧ rM.x20 = sretPtr ∧
          rM.x21 = BitVec.ofNat 64 lCap ∧ rM.x26 = spF + 0x4d0#64 ∧ rM.x28 = lPtr ∧ RunSimdSaved rb0 rM⌝ ∗
        CodeAtomLoaded cliRunAtom pl ∗ regsOwn rM ∗ StackBelow spF remCap ∗ ScratchSlotsC1 spF bs248 ∗
        ptsToU64 (spF + 0x4d0#64) .full (word64OfBytesLE (AtomSep.Pure.readSlice bs248 0 8) 0) ∗ ptsToU64 (spF + 0x4d8#64) .full (word64OfBytesLE (AtomSep.Pure.readSlice bs248 8 8) 0) ∗
        ptsToU128 (spF + 0x4e0#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs248 16 16) 0) ∗ ptsToU128 (spF + 0x4f0#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs248 32 16) 0) ∗
        ptsToU128 (spF + 0x510#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs248 64 16) 0) ∗ ptsToU128 (spF + 0x520#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs248 80 16) 0) ∗
        ptsToU128 (spF + 0x580#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs248 176 16) 0)) := by
  unfold ReachesAt; dsimp only [ScratchSlotsC1]
  have hr2 : r2 = { r2 with x8 := word64OfBytesLE (AtomSep.Pure.readSlice bs248 8 8) 0, x9 := word64OfBytesLE (AtomSep.Pure.readSlice bs248 0 8) 0,
                            sp := spF, x19 := storesPtr, x20 := sretPtr, x21 := BitVec.ofNat 64 lCap, x26 := spF + 0x4d0#64, x28 := lPtr } := by
    cases r2; dsimp only at hx8 hx9 hsp hx19 hx20 hx21 hx26 hx28; rw [hx8, hx9, hsp, hx19, hx20, hx21, hx26, hx28]
  rw [hr2, ptsToUninit_add (addr := spF + 0x4d0#64) (m := 8) (n := 40) (by decide), ptsToUninit_add (m := 8) (n := 32) (by decide),
      ptsToUninit_add (m := 16) (n := 16) (by decide), ptsToUninit_add (addr := spF + 0x510#64) (m := 16) (n := 16) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]; sym_steps to 0x0b08; simp only [readSlice_drop, Nat.reduceAdd]
  dsimp only [ptsToU64, ptsToU128]; sym_bind_regs rM; sym_pack_post [rM]

set_option maxHeartbeats 400000 in
private theorem run_reloc_pksm_c2_0b08_at {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb0 rM : MachineRegs) (spF storesPtr sretPtr lPtr : BitVec 64) (lCap remCap : Nat) (bs248 : List (BitVec 8))
    (hsp_al : spF.toNat % 16 = 0) (hsp40 : spF.toNat + 40 ≤ 2 ^ 64)
    (hx4 : rM.x4 = pl.atomAddr sessionStoreVtAtom.id) (hx6 : rM.x6 = pl.atomAddr identityStoreVtAtom.id)
    (hx8 : rM.x8 = word64OfBytesLE (AtomSep.Pure.readSlice bs248 240 8) 0) (hx9 : rM.x9 = storesPtr + 120#64)
    (hx10 : rM.x10 = pl.atomAddr kyberPreKeyStoreVtAtom.id) (hx11 : rM.x11 = pl.atomAddr preKeyStoreVtAtom.id)
    (hv0 : rM.simd.v0 = word128OfBytesLE (AtomSep.Pure.readSlice bs248 96 16) 0) (hv1 : rM.simd.v1 = word128OfBytesLE (AtomSep.Pure.readSlice bs248 144 16) 0)
    (hv2 : rM.simd.v2 = word128OfBytesLE (AtomSep.Pure.readSlice bs248 48 16) 0) (hv3 : rM.simd.v3 = word128OfBytesLE (AtomSep.Pure.readSlice bs248 160 16) 0)
    (hv4 : rM.simd.v4 = word128OfBytesLE (AtomSep.Pure.readSlice bs248 208 16) 0) (hsp : rM.sp = spF) (hx19 : rM.x19 = storesPtr)
    (hx20 : rM.x20 = sretPtr) (hx21 : rM.x21 = BitVec.ofNat 64 lCap) (hx26 : rM.x26 = spF + 0x4d0#64) (hx28 : rM.x28 = lPtr) (hsimd : RunSimdSaved rb0 rM) :
    let stackArgs := leBytes64 (pl.atomAddr preKeyStoreVtAtom.id) ++ leBytes64 (storesPtr + 80#64) ++
      leBytes64 (pl.atomAddr signedPreKeyStoreVtAtom.id) ++ leBytes64 (storesPtr + 120#64) ++ leBytes64 (pl.atomAddr kyberPreKeyStoreVtAtom.id)
    ReachesAt onExit (pl.atomAddr cliRunAtom.id + 0x0b08#64) (pl.atomAddr cliRunAtom.id + 0x0b74#64)
      (CodeAtomLoaded cliRunAtom pl ∗ regsOwn rM ∗ StackBelow spF remCap ∗ ScratchSlotsC2 spF bs248 ∗
        ptsToUninit spF 40 ∗ ptsToUninit (spF + 0x500#64) 16 ∗ ptsToUninit (spF + 0x530#64) 80 ∗ ptsToUninit (spF + 0x590#64) 56)
      (∃ₛ r3 : MachineRegs,
        ⌜r3.x8 = spF + 0x320#64 ∧ r3.x0 = spF + 0x4d0#64 ∧ r3.x1 = spF + 0x220#64 ∧ r3.x2 = spF + 0x260#64 ∧ r3.x3 = storesPtr + 240#64 ∧
          r3.x4 = pl.atomAddr sessionStoreVtAtom.id ∧ r3.x5 = storesPtr ∧ r3.x6 = pl.atomAddr identityStoreVtAtom.id ∧ r3.x7 = storesPtr + 200#64 ∧
          r3.sp = spF ∧ r3.x19 = storesPtr ∧ r3.x20 = sretPtr ∧ r3.x21 = BitVec.ofNat 64 lCap ∧ r3.x26 = spF + 0x4d0#64 ∧ r3.x28 = lPtr ∧ RunSimdSaved rb0 r3⌝ ∗
        CodeAtomLoaded cliRunAtom pl ∗ regsOwn r3 ∗ StackBelow spF remCap ∗ ptsTo spF .full stackArgs ∗ ScratchSlotsC2 spF bs248 ∗
        ptsToU128 (spF + 0x500#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs248 48 16) 0) ∗ ptsToU128 (spF + 0x530#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs248 96 16) 0) ∗
        ptsToU128 (spF + 0x540#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs248 112 16) 0) ∗ ptsToU128 (spF + 0x550#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs248 128 16) 0) ∗
        ptsToU128 (spF + 0x560#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs248 144 16) 0) ∗ ptsToU128 (spF + 0x570#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs248 160 16) 0) ∗
        ptsToU128 (spF + 0x590#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs248 192 16) 0) ∗ ptsToU128 (spF + 0x5a0#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs248 208 16) 0) ∗
        ptsToU128 (spF + 0x5b0#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs248 224 16) 0) ∗ ptsToU64 (spF + 0x5c0#64) .full (word64OfBytesLE (AtomSep.Pure.readSlice bs248 240 8) 0)) := by
  intro stackArgs; unfold ReachesAt; dsimp only [ScratchSlotsC2]
  have hs : rM.simd = { rM.simd with v0 := word128OfBytesLE (AtomSep.Pure.readSlice bs248 96 16) 0, v1 := word128OfBytesLE (AtomSep.Pure.readSlice bs248 144 16) 0,
                                     v2 := word128OfBytesLE (AtomSep.Pure.readSlice bs248 48 16) 0, v3 := word128OfBytesLE (AtomSep.Pure.readSlice bs248 160 16) 0,
                                     v4 := word128OfBytesLE (AtomSep.Pure.readSlice bs248 208 16) 0 } := by
    revert hv0 hv1 hv2 hv3 hv4; cases rM.simd; intro hv0 hv1 hv2 hv3 hv4; dsimp only at hv0 hv1 hv2 hv3 hv4 ⊢; rw [hv0, hv1, hv2, hv3, hv4]
  have hrM : rM = { rM with x4 := pl.atomAddr sessionStoreVtAtom.id, x6 := pl.atomAddr identityStoreVtAtom.id, x8 := word64OfBytesLE (AtomSep.Pure.readSlice bs248 240 8) 0,
                            x9 := storesPtr + 120#64, x10 := pl.atomAddr kyberPreKeyStoreVtAtom.id, x11 := pl.atomAddr preKeyStoreVtAtom.id,
                            sp := spF, x19 := storesPtr, x20 := sretPtr, x21 := BitVec.ofNat 64 lCap, x26 := spF + 0x4d0#64, x28 := lPtr,
                            simd := { rM.simd with v0 := word128OfBytesLE (AtomSep.Pure.readSlice bs248 96 16) 0, v1 := word128OfBytesLE (AtomSep.Pure.readSlice bs248 144 16) 0,
                                                   v2 := word128OfBytesLE (AtomSep.Pure.readSlice bs248 48 16) 0, v3 := word128OfBytesLE (AtomSep.Pure.readSlice bs248 160 16) 0,
                                                   v4 := word128OfBytesLE (AtomSep.Pure.readSlice bs248 208 16) 0 } } := by
    cases rM; dsimp only at hx4 hx6 hx8 hx9 hx10 hx11 hs hsp hx19 hx20 hx21 hx26 hx28 ⊢; rw [hx4, hx6, hx8, hx9, hx10, hx11, hsp, hx19, hx20, hx21, hx26, hx28, ← hs]
  rw [hrM, ptsToUninit_add (addr := spF) (m := 8) (n := 32) (by decide), ptsToUninit_add (addr := spF + 8#64) (m := 16) (n := 16) (by decide),
      ptsToUninit_add (addr := spF + 0x530#64) (m := 16) (n := 64) (by decide), ptsToUninit_add (m := 16) (n := 48) (by decide),
      ptsToUninit_add (m := 16) (n := 32) (by decide), ptsToUninit_add (m := 16) (n := 16) (by decide),
      ptsToUninit_add (addr := spF + 0x590#64) (m := 16) (n := 40) (by decide), ptsToUninit_add (m := 16) (n := 24) (by decide), ptsToUninit_add (m := 16) (n := 8) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]; sym_steps to 0x0b74; simp only [readSlice_drop, Nat.reduceAdd]
  have hsa := join_stackArgs_40 spF (pl.atomAddr preKeyStoreVtAtom.id) (storesPtr + 80#64)
    (pl.atomAddr signedPreKeyStoreVtAtom.id) (storesPtr + 120#64) (pl.atomAddr kyberPreKeyStoreVtAtom.id) hsp40
  refine Reaches.mono_pre (P' := ptsTo spF .full stackArgs ∗ _) (by dsimp only [stackArgs]; rw [← hsa]; sep_frame; exact Entails.rfl) ?_
  dsimp only [ptsToU64, ptsToU128]; sym_bind_regs r3; sym_pack_post [r3]

set_option maxHeartbeats 400000 in
private theorem run_reloc_pksm_c_0aa0_at {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb0 r2 : MachineRegs) (spF storesPtr sretPtr lPtr : BitVec 64) (lCap remCap : Nat) (bs248 : List (BitVec 8))
    (hsp_al : spF.toNat % 16 = 0) (hsp40 : spF.toNat + 40 ≤ 2 ^ 64) (h4d0_248 : (spF + 0x4d0#64).toNat + 248 ≤ 2 ^ 64) (hbs248 : bs248.length = 248)
    (hx8 : r2.x8 = word64OfBytesLE (AtomSep.Pure.readSlice bs248 8 8) 0) (hx9 : r2.x9 = word64OfBytesLE (AtomSep.Pure.readSlice bs248 0 8) 0)
    (hsp : r2.sp = spF) (hx19 : r2.x19 = storesPtr) (hx20 : r2.x20 = sretPtr) (hx21 : r2.x21 = BitVec.ofNat 64 lCap)
    (hx26 : r2.x26 = spF + 0x4d0#64) (hx28 : r2.x28 = lPtr) (hsimd : RunSimdSaved rb0 r2) :
    let stackArgs := leBytes64 (pl.atomAddr preKeyStoreVtAtom.id) ++ leBytes64 (storesPtr + 80#64) ++
      leBytes64 (pl.atomAddr signedPreKeyStoreVtAtom.id) ++ leBytes64 (storesPtr + 120#64) ++ leBytes64 (pl.atomAddr kyberPreKeyStoreVtAtom.id)
    ReachesAt onExit (pl.atomAddr cliRunAtom.id + 0x0aa0#64) (pl.atomAddr cliRunAtom.id + 0x0b74#64)
      (CodeAtomLoaded cliRunAtom pl ∗ regsOwn r2 ∗ StackBelow spF remCap ∗ ptsToUninit spF 40 ∗ ScratchSlots3e0 spF bs248 ∗ ptsToUninit (spF + 0x4d0#64) 248)
      (∃ₛ r3 : MachineRegs,
        ⌜r3.x8 = spF + 0x320#64 ∧ r3.x0 = spF + 0x4d0#64 ∧ r3.x1 = spF + 0x220#64 ∧ r3.x2 = spF + 0x260#64 ∧ r3.x3 = storesPtr + 240#64 ∧
          r3.x4 = pl.atomAddr sessionStoreVtAtom.id ∧ r3.x5 = storesPtr ∧ r3.x6 = pl.atomAddr identityStoreVtAtom.id ∧ r3.x7 = storesPtr + 200#64 ∧
          r3.sp = spF ∧ r3.x19 = storesPtr ∧ r3.x20 = sretPtr ∧ r3.x21 = BitVec.ofNat 64 lCap ∧ r3.x26 = spF + 0x4d0#64 ∧ r3.x28 = lPtr ∧ RunSimdSaved rb0 r3⌝ ∗
        CodeAtomLoaded cliRunAtom pl ∗ regsOwn r3 ∗ StackBelow spF remCap ∗ ptsTo spF .full stackArgs ∗ ptsToUninit (spF + 0x3e0#64) 240 ∗ ptsTo (spF + 0x4d0#64) .full bs248) := by
  intro stackArgs; unfold ReachesAt; dsimp only [ScratchSlots3e0]
  rw [ptsToUninit_add (addr := spF + 0x4d0#64) (m := 48) (n := 200) (by decide), ptsToUninit_add (m := 16) (n := 184) (by decide),
      ptsToUninit_add (m := 32) (n := 152) (by decide), ptsToUninit_add (m := 80) (n := 72) (by decide), ptsToUninit_add (m := 16) (n := 56) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
    (run_reloc_pksm_c1_0aa0_at rb0 r2 spF storesPtr sretPtr lPtr lCap remCap bs248 hsp_al hx8 hx9 hsp hx19 hx20 hx21 hx26 hx28 hsimd) ?_
  sym_open_inv as ⟨rM, hx4M, hx6M, hx8M, hx9M, hx10M, hx11M, hv0M, hv1M, hv2M, hv3M, hv4M, hspM, hx19M, hx20M, hx21M, hx26M, hx28M, hsimdM⟩
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
    (run_reloc_pksm_c2_0b08_at rb0 rM spF storesPtr sretPtr lPtr lCap remCap bs248 hsp_al hsp40 hx4M hx6M hx8M hx9M hx10M hx11M hv0M hv1M hv2M hv3M hv4M hspM hx19M hx20M hx21M hx26M hx28M hsimdM) ?_
  sym_open_inv as ⟨r3, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩
  have hjoin := join_copied_248_pksm (dst := spF + 0x4d0#64) (bs := bs248) h4d0_248 hbs248; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hjoin
  refine Reaches.mono_pre (P' := ptsTo (spF + 0x4d0#64) .full bs248 ∗ _)
    (by rw [← hjoin]; dsimp (config := { failIfUnchanged := false }) only [ptsToU64, ptsToU128]; sep_frame; exact Entails.rfl) ?_
  refine reaches_reclaim_3e0 spF bs248 (by dsimp only [ScratchSlots3e0]; sep_frame; exact Entails.rfl) ?_; sym_pack_post [r3]

set_option maxHeartbeats 400000 in
private theorem run_reloc_pksm_err_0994_at {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (block : BitVec 64 → Nat → SepProp) (rb0 rb : MachineRegs) (spF storesPtr sretPtr lPtr : BitVec 64)
    (lCap remCap : Nat) (hsp_al : spF.toNat % 16 = 0) (h4d0_48 : (spF + 0x4d0#64).toNat + 48 ≤ 2 ^ 64)
    (hsp : rb.sp = spF) (hx19 : rb.x19 = storesPtr) (hx20 : rb.x20 = sretPtr)
    (hx21 : rb.x21 = BitVec.ofNat 64 lCap) (hx26 : rb.x26 = spF + 0x4d0#64) (hx28 : rb.x28 = lPtr) (hsimd : RunSimdSaved rb0 rb) :
    ReachesAt onExit (pl.atomAddr cliRunAtom.id + 0x0994#64) (pl.atomAddr cliRunAtom.id + 0x0fe8#64)
      (CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb ∗ StackBelow spF remCap ∗ ptsToUninit (spF + 0x2a0#64) 40 ∗
        PreKeySignalMessageOptOwn block (spF + 0x4d0#64) none ∗ ptsToUninit (spF + 0x5c8#64) 96)
      (∃ₛ rbE : MachineRegs,
        ⌜rbE.x0 = spF + 0x4d0#64 ∧ rbE.sp = spF ∧ rbE.x19 = storesPtr ∧ rbE.x20 = sretPtr ∧ rbE.x21 = BitVec.ofNat 64 lCap ∧ rbE.x28 = lPtr ∧ RunSimdSaved rb0 rbE⌝ ∗
        CodeAtomLoaded cliRunAtom pl ∗ regsOwn rbE ∗ StackBelow spF remCap ∗ ptsToUninit (spF + 0x2a0#64) 40 ∗
        SignalProtocolErrorAnyOwn block (spF + 0x4d0#64) .full ∗ ptsToUninit (spF + 0x500#64) 296) := by
  unfold ReachesAt
  have hrb : rb = { rb with sp := spF, x19 := storesPtr, x20 := sretPtr, x21 := BitVec.ofNat 64 lCap, x26 := spF + 0x4d0#64, x28 := lPtr } := by
    cases rb; dsimp only at hsp hx19 hx20 hx21 hx26 hx28; rw [hsp, hx19, hx20, hx21, hx26, hx28]
  rw [hrb]; dsimp only [PreKeySignalMessageOptOwn]; sym_open_inv as ⟨tail192, _, htail192⟩; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sep_rw [speAnyOwn_detach6 block (spF + 0x4d8#64)]; sym_open_inv as ⟨w0, w1, w2, w3, w4, w5, _, _, _⟩; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hq12 := ptsToU64_pair_u128 (spF + 0x4e0#64) w1 w2; have hq34 := ptsToU64_pair_u128 (spF + 0x4f0#64) w3 w4
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hq12 hq34; sep_rw [Entails.of_eq hq12]; sep_rw [Entails.of_eq hq34]
  rw [ptsToUninit_add (addr := spF + 0x2a0#64) (m := 32) (n := 8) (by decide)]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sym_steps to 0x0eb8
  refine reaches_forget_ptsTo (spF + 0x4d0#64) 8 (by sep_frame; exact Entails.rfl) rfl ?_
  forget_m (spF + 0x4d0#64) (spF + 0x4d8#64) 8 8; forget_m (spF + 0x4d0#64) (spF + 0x4e0#64) 16 16
  forget_m (spF + 0x4d0#64) (spF + 0x4f0#64) 32 16; forget_m (spF + 0x4d0#64) (spF + 0x500#64) 48 8
  rw [ptsToUninit_add (addr := spF + 0x4d0#64) (m := 8) (n := 48) (by decide), ptsToUninit_add (m := 16) (n := 32) (by decide),
      ptsToUninit_add (m := 16) (n := 16) (by decide)]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [ptsToUninit_add (addr := spF + 0x4f8#64) (m := 8) (n := 8) (by decide)]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_steps to 0x0fe8
  have hd12 := (ptsToU64_pair_u128 (spF + 0x4d8#64) w1 w2).symm; have hd34 := (ptsToU64_pair_u128 (spF + 0x4e8#64) w3 w4).symm
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hd12 hd34; sep_rw [Entails.of_eq hd12]; sep_rw [Entails.of_eq hd34]
  have hre := speAnyOwn_reattach6 block (dst := spF + 0x4d0#64) (w0 := w0) (w1 := w1) (w2 := w2) (w3 := w3) (w4 := w4) (w5 := w5) h4d0_48
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hre; sep_rw [hre]
  refine reaches_forget_ptsTo (spF + 0x2a0#64) 32 (by sep_frame; exact Entails.rfl) (by simp) ?_
  forget_m (spF + 0x2a0#64) (spF + 0x2c0#64) 32 8
  refine reaches_forget_ptsTo (spF + 0x508#64) 192 (by sep_frame; exact Entails.rfl) htail192
    (reaches_merge_uninit2 (spF + 0x500#64) (spF + 0x508#64) 8 192 (by decide) (by bv_omega) (by sep_frame; exact Entails.rfl) ?_)
  refine reaches_merge_uninit2 (spF + 0x500#64) (spF + 0x5c8#64) 200 96 (by decide) (by bv_omega) (by sep_frame; exact Entails.rfl) ?_
  sym_bind_regs rbE; sym_pack_post [rbE]

set_option maxHeartbeats 400000 in
private theorem run_recv_prekey_ok_0994_at {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx abortEnv : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (ops : CliProtocolModelOps) (hops : CliHrmModelOps) (hrm : CliHrmContracts onExit pl ctx m hops abortEnv)
    (rb0 rb : MachineRegs) (spF sretPtr callPtr storesPtr inputPtr nextPtr lPtr : BitVec 64) (lCap : Nat) (qTail : BitVec 128) (padMe7 : List (BitVec 8))
    (dqIn dqFs dqTape : Dfrac) (entries : FsPath → Option FsEntry) (rName : List (BitVec 8)) (rDev : BitVec 8) (lName : List (BitVec 8)) (lDev : BitVec 8)
    (st : StoresState) (body tape : List (BitVec 8)) (pm : PreKeySignalMessage) (innerAddrs : Option (List (BitVec 8))) (paT saT physFloor slotsFloor remCap : Nat)
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp_nz : spF ≠ 0#64) (hsp_al : spF.toNat % 16 = 0) (hsp_bnd : spF.toNat + 10736 ≤ 2 ^ 64) (hsret : sretPtr.toNat + 344 ≤ 2 ^ 64)
    (hstores_nz : storesPtr ≠ 0#64) (hstores_al : storesPtr.toNat % 8 = 0) (hstores : storesPtr.toNat + 320 ≤ 2 ^ 64)
    (hpadMe7 : padMe7.length = 7) (hl_le : lName.length ≤ lCap) (hl63 : lCap < 2 ^ 63) (hl_ne : lPtr ≠ 0#64) (hl_bnd : lPtr.toNat + lCap ≤ 2 ^ 64)
    (hqTail : leBytes128 qTail = leBytes64 (BitVec.ofNat 64 lName.length) ++ (lDev :: padMe7)) (hstack : 96 + m.freeStackNeed + hops.hrmStack ≤ remCap)
    (hme : resolveOwnAddress? entries st.identityOwn = some (lName, lDev)) (hparse : pksmParse body = some pm) (hpm_addrs : innerAddrs = pm.message.addresses)
    (hdqFs : (cliRunEvalWith ops hops entries (.recv rName rDev) st (3#8 :: body) tape).isPanic = true → dqFs = .full)
    (hdec_dom : hops.decPrekeyDom entries pm rName rDev lName lDev st.identityOwn st.identityPeers st.signed st.kyberOneTime st.kyberLastResort st.oneTime st.sessions tape)
    (hpa_need : hops.hrmPhys pm.serialized.length ≤ paT) (hsa_need : hops.hrmSlots pm.serialized.length ≤ saT)
    (hpa_fl : physFloor ≤ paT - hops.hrmPhys pm.serialized.length) (hsa_fl : slotsFloor ≤ saT - hops.hrmSlots pm.serialized.length)
    (hsp : rb.sp = spF) (hx19 : rb.x19 = storesPtr) (hx20 : rb.x20 = sretPtr) (hx21 : rb.x21 = BitVec.ofNat 64 lCap)
    (hx26 : rb.x26 = spF + 0x4d0#64) (hx27 : rb.x27 = spF + 0x1750#64) (hx28 : rb.x28 = lPtr) (hsimd : RunSimdSaved rb0 rb) :
    ReachesAt onExit (pl.atomAddr cliRunAtom.id + 0x0994#64) (pl.atomAddr cliRunAtom.id + 0x2c84#64)
      (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb ∗ StackBelow spF remCap ∗ ptsToUninit spF 40 ∗ ptsToUninit (spF + 0x208#64) 24 ∗
        CliAddressOwn m.Block (spF + 0x220#64) .full rName rDev ∗ ptsToU64 (spF + 0x260#64) .full (BitVec.ofNat 64 lCap) ∗
        ptsToU64 (spF + 0x268#64) .full lPtr ∗ ptsToU128 (spF + 0x270#64) .full qTail ∗ ptsTo lPtr .full lName ∗ VecU8Tail m.Block lCap lPtr .full lName ∗
        ptsToUninit (spF + 0x2a0#64) 40 ∗ ptsToUninit (spF + 0x320#64) 48 ∗ ptsToUninit (spF + 0x380#64) 16 ∗ ptsToUninit (spF + 0x3e0#64) 240 ∗
        PreKeySignalMessageOwn m.Block (spF + 0x4d0#64) .full pm innerAddrs ∗ ptsToUninit (spF + 0x5c8#64) 96 ∗ ptsToUninit (spF + 0x1750#64) 232 ∗
        ptsToUninit callPtr 56 ∗ ptsToUninit sretPtr 344 ∗ StoresOwn pl m.Block storesPtr .full st ∗ ptsTo inputPtr dqIn (3#8 :: body) ∗
        CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗ openatCap ∗ fsEntries dqFs entries ∗ m.Heap paT saT ∗
        (if (cliRunEvalWith ops hops entries (.recv rName rDev) st (3#8 :: body) tape).isPanic then abortEnv else emp))
      (∃ₛ rb1 : MachineRegs, ⌜rb1.sp = spF ∧ RunSimdSaved rb0 rb1⌝ ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb1 ∗ StackBelow spF remCap ∗
        ptsToUninit spF 40 ∗ ptsToUninit (spF + 0x208#64) 24 ∗ ptsToUninit (spF + 0x220#64) 32 ∗ ptsToUninit (spF + 0x260#64) 32 ∗
        ptsToUninit (spF + 0x2a0#64) 40 ∗ ptsToUninit (spF + 0x320#64) 48 ∗ ptsToUninit (spF + 0x380#64) 16 ∗ ptsToUninit (spF + 0x3e0#64) 240 ∗
        ptsToUninit (spF + 0x4d0#64) 344 ∗ ptsToUninit (spF + 0x1750#64) 232 ∗
        RunSpecPost m sretPtr callPtr storesPtr inputPtr dqIn dqFs dqTape entries (3#8 :: body) physFloor slotsFloor
          (cliRunEvalWith ops hops entries (.recv rName rDev) st (3#8 :: body) tape)) := by
  rcases sp_off_props 0x320 48 hsp_nz hsp_al hsp_bnd (by decide) (by decide) (by decide) with ⟨h320_nz, h320_al, h320_bnd⟩
  rcases sp_off_props 0x4d0 248 hsp_nz hsp_al hsp_bnd (by decide) (by decide) (by decide) with ⟨h4d0_nz, h4d0_al, h4d0_248⟩
  rcases sp_off_props 0x220 32 hsp_nz hsp_al hsp_bnd (by decide) (by decide) (by decide) with ⟨h220_nz, h220_al, _⟩
  rcases sp_off_props 0x260 32 hsp_nz hsp_al hsp_bnd (by decide) (by decide) (by decide) with ⟨h260_nz, h260_al, h260_bnd⟩
  rcases sp_off_props 0x1770 200 hsp_nz hsp_al hsp_bnd (by decide) (by decide) (by decide) with ⟨_, _, h1770_bnd⟩
  rcases aligned_off_props (base := storesPtr) (off := 80) (sz := 40) hstores_al (by decide) (by decide) (by clear * - hstores; omega) (Or.inl hstores_nz) with ⟨hspk_nz, hspk_al, _⟩
  rcases aligned_off_props (base := storesPtr) (off := 120) (sz := 80) hstores_al (by decide) (by decide) (by clear * - hstores; omega) (Or.inl hstores_nz) with ⟨hkpk_nz, hkpk_al, hkpk80⟩
  rcases aligned_off_props (base := storesPtr) (off := 200) (sz := 40) hstores_al (by decide) (by decide) (by clear * - hstores; omega) (Or.inl hstores_nz) with ⟨hopk_nz, hopk_al, _⟩
  rcases aligned_off_props (base := storesPtr) (off := 240) (sz := 40) hstores_al (by decide) (by decide) (by clear * - hstores; omega) (Or.inl hstores_nz) with ⟨hsess_nz, hsess_al, _⟩
  have hstores80 : storesPtr.toNat + 80 ≤ 2 ^ 64 := by clear * - hstores; omega
  have hsp40 : spF.toNat + 40 ≤ 2 ^ 64 := by clear * - hsp_bnd; omega
  have hstk_dec : hops.hrmStack ≤ remCap := by clear * - hstack; omega
  have hstk_drop : 32 + m.freeStackNeed ≤ remCap := by clear * - hstack; omega
  unfold ReachesAt; have v0b74 := hpl.hrm.no_veneers cliRunAtom.id 0x0b74; have v0b7c := hpl.storesDrop.no_veneers cliRunAtom.id 0x0b7c
  have hpanic_eq : (cliRunEvalWith ops hops entries (.recv rName rDev) st (3#8 :: body) tape).isPanic =
      (hops.decPrekeyEval entries pm rName rDev lName lDev st.identityOwn st.identityPeers st.signed st.kyberOneTime st.kyberLastResort st.oneTime st.sessions tape).isPanic := by
    simp only [cliRunEvalWith, hme, hparse]
    cases hops.decPrekeyEval entries pm rName rDev lName lDev st.identityOwn st.identityPeers st.signed st.kyberOneTime st.kyberLastResort st.oneTime st.sessions tape <;> rfl
  have hdqFs_dec : (hops.decPrekeyEval entries pm rName rDev lName lDev st.identityOwn st.identityPeers st.signed st.kyberOneTime st.kyberLastResort st.oneTime st.sessions tape).isPanic = true → dqFs = .full := hpanic_eq ▸ hdqFs
  rw [hpanic_eq]; sep_rw [pksmOwn_detach m.Block (spF + 0x4d0#64) pm innerAddrs]; sym_open_inv as ⟨pqCap, bs248, _, hbs248, hpq63, hw0_pq⟩
  rw [ptsToUninit_add (addr := spF + 0x1750#64) (m := 32) (n := 200) (by decide)]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
    (run_reloc_pksm_a_0994_at rb0 rb spF storesPtr sretPtr lPtr lCap pqCap remCap bs248 hsp_al h1770_bnd hbs248 hpq63 hw0_pq hsp hx19 hx20 hx21 hx26 hx27 hx28 hsimd) ?_
  sym_open_inv as ⟨r1, hx8_1, hx9_1, hv0_1, hv1_1, hsp_1, hx19_1, hx20_1, hx21_1, hx26_1, hx28_1, hsimd_1⟩
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
    (run_reloc_pksm_b_0a24_at rb0 r1 spF storesPtr sretPtr lPtr lCap pqCap remCap bs248 hsp_al hbs248 hpq63 hw0_pq hx8_1 hx9_1 hv0_1 hv1_1 hsp_1 hx19_1 hx20_1 hx21_1 hx26_1 hx28_1 hsimd_1) ?_
  sym_open_inv as ⟨r2, hx8_2, hx9_2, hsp_2, hx19_2, hx20_2, hx21_2, hx26_2, hx28_2, hsimd_2⟩
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
    (run_reloc_pksm_c_0aa0_at rb0 r2 spF storesPtr sretPtr lPtr lCap remCap bs248 hsp_al hsp40 h4d0_248 hbs248 hx8_2 hx9_2 hsp_2 hx19_2 hx20_2 hx21_2 hx26_2 hx28_2 hsimd_2) ?_
  sym_open_inv as ⟨r3, hx8_3, hx0_3, hx1_3, hx2_3, hx3_3, hx4_3, hx5_3, hx6_3, hx7_3, hsp_3, hx19_3, hx20_3, hx21_3, hx26_3, hx28_3, hsimd_3⟩
  sep_rw [pksmOwn_reattach m.Block (dst := spF + 0x4d0#64) (pm := pm) (innerAddrs := innerAddrs) (bs248 := bs248) h4d0_248]
  have hr3 : r3 = { r3 with x8 := spF + 0x320#64, x0 := spF + 0x4d0#64, x1 := spF + 0x220#64, x2 := spF + 0x260#64, x3 := storesPtr + 240#64,
                            x4 := pl.atomAddr sessionStoreVtAtom.id, x5 := storesPtr, x6 := pl.atomAddr identityStoreVtAtom.id, x7 := storesPtr + 200#64,
                            sp := spF, x19 := storesPtr, x20 := sretPtr, x21 := BitVec.ofNat 64 lCap, x26 := spF + 0x4d0#64, x28 := lPtr } := by
    cases r3; dsimp only at hx8_3 hx0_3 hx1_3 hx2_3 hx3_3 hx4_3 hx5_3 hx6_3 hx7_3 hsp_3 hx19_3 hx20_3 hx21_3 hx26_3 hx28_3
    rw [hx8_3, hx0_3, hx1_3, hx2_3, hx3_3, hx4_3, hx5_3, hx6_3, hx7_3, hsp_3, hx19_3, hx20_3, hx21_3, hx26_3, hx28_3]
  rw [hr3]
  have hbor_me := cliAddr_borrow_half m.Block (ptr := spF + 0x260#64) (lPtr := lPtr)
    (lCap := lCap) (qTail := qTail) (lName := lName) (lDev := lDev) (pad7 := padMe7) h260_bnd hpadMe7 hl_le hl63 hl_ne hl_bnd hqTail
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hbor_me; sep_rw [hbor_me]
  sep_rw [storesOwn_split7 pl m.Block storesPtr st]
  have hcall_dec := hrm.decrypt_prekey_ok (spF + 0x320#64) (spF + 0x4d0#64) (spF + 0x220#64) (spF + 0x260#64)
    (storesPtr + 240#64) storesPtr (storesPtr + 200#64) (storesPtr + 80#64) (storesPtr + 120#64) nextPtr
    .full .full (.own Qp.half) .full dqFs dqTape .full entries pm innerAddrs rName rDev lName lDev
    st.identityOwn st.identityPeers st.signed st.kyberOneTime st.kyberLastResort st.oneTime st.sessions tape paT saT
  sym_call hcall_dec
  have hcs_dec := ‹CalleeSavedPreserved _ _›; sym_bind_regs rbD; have hsimd_dec : RunSimdSaved rb0 rbD := runSimdSaved_step hcs_dec hsimd_3
  cases hdec : hops.decPrekeyEval entries pm rName rDev lName lDev st.identityOwn st.identityPeers
      st.signed st.kyberOneTime st.kyberLastResort st.oneTime st.sessions tape with
  | panic => dsimp only; exact Reaches.assert_pure (φ := False) (by sep_cancel) False.elim
  | err =>
    dsimp only; sym_open_inv as ⟨paE, saE, c1, c2, c4, c5, c6, c7, np', tp', hpaE, hsaE⟩
    refine reaches_forget_ptsTo spF 40 (by sep_frame; exact Entails.rfl) (by simp) ?_
    sep_rw [storesOwn_unsplit7 pl m.Block storesPtr st c1 c2 c4 c5 c6 c7]
    refine reaches_cliAddr_unborrow_raw m.Block (spF + 0x260#64) lCap lPtr lName lDev padMe7 (by sep_frame; exact Entails.rfl) ?_
    refine reaches_open_cliAddr_raw m.Block (spF + 0x220#64) rName rDev (by sep_frame; exact Entails.rfl) fun pCap pPtr hp63 _ => ?_
    rw [pksmOwn_eq_drop]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sym_steps to 0x0b7c
    sym_call (cli_drop_glue_pre_key_signal_message_atom_ok m (spF + 0x4d0#64) pm innerAddrs paE saE hpl.storesDrop (cliAllLoadedCtx_to_storesDrop hctx) hrt hm)
    have hcs_dr := ‹CalleeSavedPreserved _ _›; sym_step; sym_bind_regs rbDr
    refine reaches_merge_uninit2 (spF + 0x4d0#64) (spF + 0x5c8#64) 248 96 (by decide) (by bv_omega) (by sep_frame; exact Entails.rfl) ?_
    rw [show cliRunEvalWith ops hops entries (.recv rName rDev) st (3#8 :: body) tape = .err by simp [cliRunEvalWith, hme, hparse, hdec]]
    exact reaches_bind_framed (by sep_frame; exact Entails.rfl)
      (run_recv_finish_0d94_at (ctx := ctx) m rb0 rbDr spF sretPtr callPtr storesPtr inputPtr np' lPtr pPtr lCap pCap
        dqIn dqFs dqTape entries { st with identityOwn := c1, identityPeers := c2, kyberOneTime := c4, kyberLastResort := c5, oneTime := c6, sessions := c7 }
        (3#8 :: body) tp' none paE saE physFloor slotsFloor remCap hpl hctx hrt hm hsp_al hsp_bnd hsret hstores
        (by clear * - hstack; omega) hl63 hp63 (by clear * - hpa_fl hpaE; omega) (by clear * - hsa_fl hsaE; omega)
        rfl rfl rfl rfl rfl rfl (runSimdSaved_step hcs_dr hsimd_dec))
      (by sym_open_inv as ⟨rb1, hsp1, hsimd1⟩; sym_pack_post [rb1])
  | ok val =>
    rcases val with ⟨pt, c1, c2, c4, c5, c6, c7⟩; dsimp only; sym_open_inv as ⟨paO, saO, np', tp', hpaO, hsaO⟩
    refine reaches_forget_ptsTo spF 40 (by sep_frame; exact Entails.rfl) (by simp) ?_
    sep_rw [storesOwn_unsplit7 pl m.Block storesPtr st c1 c2 c4 c5 c6 c7]
    refine reaches_cliAddr_unborrow_raw m.Block (spF + 0x260#64) lCap lPtr lName lDev padMe7 (by sep_frame; exact Entails.rfl) ?_
    refine reaches_open_cliAddr_raw m.Block (spF + 0x220#64) rName rDev (by sep_frame; exact Entails.rfl) fun pCap pPtr hp63 _ => ?_
    rw [pksmOwn_eq_drop]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sym_steps to 0x0b7c
    sym_call (cli_drop_glue_pre_key_signal_message_atom_ok m (spF + 0x4d0#64) pm innerAddrs paO saO hpl.storesDrop (cliAllLoadedCtx_to_storesDrop hctx) hrt hm)
    have hcs_dr := ‹CalleeSavedPreserved _ _›; sym_step; sym_bind_regs rbDr
    refine reaches_merge_uninit2 (spF + 0x4d0#64) (spF + 0x5c8#64) 248 96 (by decide) (by bv_omega) (by sep_frame; exact Entails.rfl) ?_
    let st' : StoresState := { st with identityOwn := c1, identityPeers := c2, kyberOneTime := c4, kyberLastResort := c5, oneTime := c6, sessions := c7 }
    rw [show cliRunEvalWith ops hops entries (.recv rName rDev) st (3#8 :: body) tape = .ok (st', pt) by simp [cliRunEvalWith, hme, hparse, hdec, st']]
    exact reaches_bind_framed (by sep_frame; exact Entails.rfl)
      (run_recv_finish_0d94_at (ctx := ctx) m rb0 rbDr spF sretPtr callPtr storesPtr inputPtr np' lPtr pPtr lCap pCap
        dqIn dqFs dqTape entries st' (3#8 :: body) tp' (some pt) paO saO physFloor slotsFloor remCap
        hpl hctx hrt hm hsp_al hsp_bnd hsret hstores
        (by clear * - hstack; omega) hl63 hp63 (by clear * - hpa_fl hpaO; omega) (by clear * - hsa_fl hsaO; omega)
        rfl rfl rfl rfl rfl rfl (runSimdSaved_step hcs_dr hsimd_dec))
      (by sym_open_inv as ⟨rb1, hsp1, hsimd1⟩; sym_pack_post [rb1])

set_option maxHeartbeats 400000 in
private theorem run_recv_prekey_0984_at {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx abortEnv abortPre : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    {F : ShaCompress} {K : MlKem} (ops : CliProtocolModelOps) (hops : CliHrmModelOps)
    (ext : CliExtProtocol onExit pl ctx m F K ops abortPre) (hrm : CliHrmContracts onExit pl ctx m hops abortEnv)
    (rb0 rb : MachineRegs) (spF sretPtr callPtr storesPtr inputPtr nextPtr lPtr : BitVec 64) (lCap : Nat) (qTail : BitVec 128) (padMe7 : List (BitVec 8))
    (dqIn dqFs dqTape : Dfrac) (entries : FsPath → Option FsEntry) (rName : List (BitVec 8)) (rDev : BitVec 8) (lName : List (BitVec 8)) (lDev : BitVec 8)
    (st : StoresState) (body tape : List (BitVec 8)) (paCur saCur physFloor slotsFloor remCap : Nat)
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp_nz : spF ≠ 0#64) (hsp_al : spF.toNat % 16 = 0) (hsp_bnd : spF.toNat + 10736 ≤ 2 ^ 64) (hsret : sretPtr.toNat + 344 ≤ 2 ^ 64)
    (hstores_nz : storesPtr ≠ 0#64) (hstores_al : storesPtr.toNat % 8 = 0) (hstores : storesPtr.toNat + 320 ≤ 2 ^ 64)
    (hin_bnd : inputPtr.toNat + (3#8 :: body).length ≤ 2 ^ 64) (hin_lt : (3#8 :: body).length < 2 ^ 30) (hbody_cap : body.length ≤ 2097152)
    (hpadMe7 : padMe7.length = 7) (hl_le : lName.length ≤ lCap) (hl63 : lCap < 2 ^ 63) (hl_ne : lPtr ≠ 0#64) (hl_bnd : lPtr.toNat + lCap ≤ 2 ^ 64)
    (hqTail : leBytes128 qTail = leBytes64 (BitVec.ofNat 64 lName.length) ++ (lDev :: padMe7))
    (hstack : 96 + m.freeStackNeed + ops.callStack + hops.hrmStack ≤ remCap)
    (hme : resolveOwnAddress? entries st.identityOwn = some (lName, lDev)) (hdom : cliRunDomWith ops hops entries (.recv rName rDev) st (3#8 :: body) tape)
    (hdqFs : (cliRunEvalWith ops hops entries (.recv rName rDev) st (3#8 :: body) tape).isPanic = true → dqFs = .full)
    (hpa_in : ops.tryFromPhys + hops.hrmPhys body.length ≤ paCur) (hsa_in : ops.tryFromSlots + hops.hrmSlots body.length ≤ saCur)
    (hpa_fl : physFloor ≤ paCur - ops.tryFromPhys - hops.hrmPhys body.length) (hsa_fl : slotsFloor ≤ saCur - ops.tryFromSlots - hops.hrmSlots body.length)
    (hsp : rb.sp = spF) (hx19 : rb.x19 = storesPtr) (hx20 : rb.x20 = sretPtr) (hx21 : rb.x21 = BitVec.ofNat 64 lCap)
    (hx23 : rb.x23 = inputPtr) (hx24 : rb.x24 = BitVec.ofNat 64 (body.length + 1))
    (hx26 : rb.x26 = spF + 0x4d0#64) (hx27 : rb.x27 = spF + 0x1750#64) (hx28 : rb.x28 = lPtr) (hsimd : RunSimdSaved rb0 rb) :
    ReachesAt onExit (pl.atomAddr cliRunAtom.id + 0x0984#64) (pl.atomAddr cliRunAtom.id + 0x2c84#64)
      (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb ∗ StackBelow spF remCap ∗ ptsToUninit spF 40 ∗ ptsToUninit (spF + 0x208#64) 24 ∗
        CliAddressOwn m.Block (spF + 0x220#64) .full rName rDev ∗ ptsToU64 (spF + 0x260#64) .full (BitVec.ofNat 64 lCap) ∗
        ptsToU64 (spF + 0x268#64) .full lPtr ∗ ptsToU128 (spF + 0x270#64) .full qTail ∗ ptsTo lPtr .full lName ∗ VecU8Tail m.Block lCap lPtr .full lName ∗
        ptsToUninit (spF + 0x2a0#64) 40 ∗ ptsToUninit (spF + 0x320#64) 48 ∗ ptsToUninit (spF + 0x380#64) 16 ∗ ptsToUninit (spF + 0x3e0#64) 240 ∗
        ptsToUninit (spF + 0x4d0#64) 344 ∗ ptsToUninit (spF + 0x1750#64) 232 ∗ ptsToUninit callPtr 56 ∗ ptsToUninit sretPtr 344 ∗
        StoresOwn pl m.Block storesPtr .full st ∗ ptsTo inputPtr dqIn (3#8 :: body) ∗ CoinsState pl dqTape nextPtr tape ∗
        CliHwStorageInv pl ∗ openatCap ∗ fsEntries dqFs entries ∗ m.Heap paCur saCur ∗
        (if (cliRunEvalWith ops hops entries (.recv rName rDev) st (3#8 :: body) tape).isPanic then abortEnv else emp))
      (∃ₛ rb1 : MachineRegs, ⌜rb1.sp = spF ∧ RunSimdSaved rb0 rb1⌝ ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb1 ∗ StackBelow spF remCap ∗
        ptsToUninit spF 40 ∗ ptsToUninit (spF + 0x208#64) 24 ∗ ptsToUninit (spF + 0x220#64) 32 ∗ ptsToUninit (spF + 0x260#64) 32 ∗
        ptsToUninit (spF + 0x2a0#64) 40 ∗ ptsToUninit (spF + 0x320#64) 48 ∗ ptsToUninit (spF + 0x380#64) 16 ∗ ptsToUninit (spF + 0x3e0#64) 240 ∗
        ptsToUninit (spF + 0x4d0#64) 344 ∗ ptsToUninit (spF + 0x1750#64) 232 ∗
        RunSpecPost m sretPtr callPtr storesPtr inputPtr dqIn dqFs dqTape entries (3#8 :: body) physFloor slotsFloor
          (cliRunEvalWith ops hops entries (.recv rName rDev) st (3#8 :: body) tape)) := by
  rcases sp_off_props 0x4d0 248 hsp_nz hsp_al hsp_bnd (by decide) (by decide) (by decide) with ⟨_, h4d0_al, h4d0_248⟩
  have h4d0_48 : (spF + 0x4d0#64).toNat + 48 ≤ 2 ^ 64 := by clear * - h4d0_248; omega
  have hbody_lt32 : body.length < 2 ^ 32 := by clear * - hin_lt; simp only [List.length_cons] at hin_lt; omega
  have hbody_bnd : (inputPtr + 1#64).toNat + body.length ≤ 2 ^ 64 := by clear * - hin_bnd; simp only [List.length_cons] at hin_bnd; bv_omega
  have hpa_tf : ops.tryFromPhys ≤ paCur := by clear * - hpa_in; omega
  have hsa_tf : ops.tryFromSlots ≤ saCur := by clear * - hsa_in; omega
  have hstk_tf : ops.callStack ≤ remCap := by clear * - hstack; omega
  have hsub1 : BitVec.ofNat 64 (body.length + 1) - 1#64 = BitVec.ofNat 64 body.length := by clear * - hbody_lt32; bv_omega
  unfold ReachesAt; have v0990 := hpl.hrm.no_veneers cliRunAtom.id 0x0990; have v0fe8 := hpl.storesDrop.no_veneers cliRunAtom.id 0x0fe8
  have hrb : rb = { rb with sp := spF, x19 := storesPtr, x20 := sretPtr, x21 := BitVec.ofNat 64 lCap, x23 := inputPtr,
                            x24 := BitVec.ofNat 64 (body.length + 1), x26 := spF + 0x4d0#64, x27 := spF + 0x1750#64, x28 := lPtr } := by
    cases rb; dsimp only at hsp hx19 hx20 hx21 hx23 hx24 hx26 hx27 hx28; rw [hsp, hx19, hx20, hx21, hx23, hx24, hx26, hx27, hx28]
  rw [hrb, ptsToUninit_add (addr := spF + 0x4d0#64) (m := 248) (n := 96) (by decide)]
  have hin_split : ptsTo inputPtr dqIn (3#8 :: body) = (ptsTo inputPtr dqIn [3#8] ∗ ptsTo (inputPtr + 1#64) dqIn body) := by
    simpa using ptsTo_append (addr := inputPtr) (dq := dqIn) (bs1 := [3#8]) (bs2 := body) (by clear * - hbody_lt32; simp; omega)
  rw [hin_split]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sym_steps to 0x0990; rw [hsub1]
  rcases hdom with ⟨_, hdom_recv⟩; simp only [hme] at hdom_recv
  rcases hdom_recv with ⟨hallow_pksm, hdom_dec⟩
  sym_call (ext.pksm_try_from_ok hallow_pksm (spF + 0x4d0#64) (inputPtr + 1#64) dqIn body paCur saCur)
  have hcs_tf := ‹CalleeSavedPreserved _ _›; sym_bind_regs rbT; have hsimd_tf : RunSimdSaved rb0 rbT := runSimdSaved_step hcs_tf hsimd
  sym_open_inv as ⟨paT, saT, hpaT, hsaT⟩; sep_rw [Entails.of_eq hin_split.symm]
  cases hparse : pksmParse body with
  | none =>
    rw [show cliRunEvalWith ops hops entries (.recv rName rDev) st (3#8 :: body) tape = .err by simp [cliRunEvalWith, hme, hparse]]
    dsimp only [HrmSpecs.HrmEval.isPanic, ↓reduceIte]
    refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
      (run_reloc_pksm_err_0994_at m.Block rb0 rbT spF storesPtr sretPtr lPtr lCap remCap hsp_al h4d0_48 rfl rfl rfl rfl rfl rfl hsimd_tf) ?_
    sym_open_inv as ⟨rbE, hx0E, hspE, hx19E, hx20E, hx21E, hx28E, hsimdE⟩
    have hrbE : rbE = { rbE with x0 := spF + 0x4d0#64, sp := spF, x19 := storesPtr, x20 := sretPtr, x21 := BitVec.ofNat 64 lCap, x28 := lPtr } := by
      cases rbE; dsimp only at hx0E hspE hx19E hx20E hx21E hx28E; rw [hx0E, hspE, hx19E, hx20E, hx21E, hx28E]
    rw [hrbE]
    refine reaches_prep_recv_err m.Block spF lPtr lCap qTail lName rName rDev hl_le hl_ne hl_bnd (by sep_frame; exact Entails.rfl) fun pCap pPtr hp63 => ?_
    have hstk_sp : 32 + m.freeStackNeed ≤ remCap := by clear * - hstack; omega
    sym_call (cli_drop_glue_spe_any_atom_ok m (spF + 0x4d0#64) paT saT hpl.storesDrop (cliAllLoadedCtx_to_storesDrop hctx) hrt hm)
    have hcs_sp := ‹CalleeSavedPreserved _ _›; sym_bind_regs rbS
    refine reaches_merge_uninit2 (spF + 0x4d0#64) (spF + 0x500#64) 48 296 (by decide) (by bv_omega) (by sep_frame; exact Entails.rfl) ?_
    exact reaches_bind_framed (by sep_frame; exact Entails.rfl)
      (run_recv_err_0fec_at (ctx := ctx) m rb0 rbS spF sretPtr callPtr storesPtr inputPtr nextPtr lPtr pPtr lCap pCap
        dqIn dqFs dqTape entries st (3#8 :: body) tape paT saT physFloor slotsFloor remCap
        hpl hctx hrt hm hsp_al hsp_bnd hsret (by clear * - hstack; omega) hl63 hp63
        (by clear * - hpa_fl hpaT; omega) (by clear * - hsa_fl hsaT; omega) rfl rfl rfl rfl rfl (runSimdSaved_step hcs_sp hsimdE))
      (by sym_open_inv as ⟨rb1, hsp1, hsimd1⟩; sym_pack_post [rb1])
  | some pm =>
    have hser_len : pm.serialized.length = body.length := pksmParse_serialized_len hparse
    dsimp only [PreKeySignalMessageOptOwn]
    exact reaches_bind_framed (by sep_frame; exact Entails.rfl)
      (run_recv_prekey_ok_0994_at (ctx := ctx) m ops hops hrm rb0 rbT spF sretPtr callPtr storesPtr inputPtr nextPtr lPtr
        lCap qTail padMe7 dqIn dqFs dqTape entries rName rDev lName lDev st body tape pm pm.message.addresses
        paT saT physFloor slotsFloor remCap hpl hctx hrt hm hsp_nz hsp_al hsp_bnd hsret
        hstores_nz hstores_al hstores hpadMe7 hl_le hl63 hl_ne hl_bnd hqTail
        (by clear * - hstack; omega) hme hparse rfl hdqFs (hdom_dec pm hparse)
        (by rw [hser_len]; clear * - hpa_in hpaT; omega) (by rw [hser_len]; clear * - hsa_in hsaT; omega)
        (by rw [hser_len]; clear * - hpa_fl hpaT; omega) (by rw [hser_len]; clear * - hsa_fl hsaT; omega)
        rfl rfl rfl rfl rfl rfl rfl hsimd_tf)
      (by sym_open_inv as ⟨rb1, hsp1, hsimd1⟩; sym_pack_post [rb1])

/-! ## 4. `Call::Recv` Stack-Frame Carve, Merge, & Top-Level Dispatcher (`+0x07a4..+0x2c84`) -/

private def RecvFrameGap (spF : BitVec 64) : SepProp :=
  ptsToUninit (spF + 40#64) (0x1d0 - 40) ∗ ptsToUninit (spF + 0x1e0#64) 0x28 ∗
  ptsToUninit (spF + 0x240#64) 0x20 ∗ ptsToUninit (spF + 0x280#64) 0x20 ∗
  ptsToUninit (spF + 0x2c8#64) 0x58 ∗ ptsToUninit (spF + 0x350#64) 0x30 ∗
  ptsToUninit (spF + 0x390#64) 0x50 ∗ ptsToUninit (spF + 0x628#64) 0x1128 ∗
  ptsToUninit (spF + 0x1838#64) 0xb78 ∗ ptsToUninit (spF + 0x23e0#64) 1552

private theorem carve_recv_frame (spF : BitVec 64) :
    (ptsToUninit spF 0x1d0 ∗ ptsToUninit (spF + 0x1e0#64) (10736 - 0x1e0)) ⊢
      ptsToUninit spF 40 ∗ ptsToUninit (spF + 0x208#64) 24 ∗ ptsToUninit (spF + 0x220#64) 32 ∗
      ptsToUninit (spF + 0x260#64) 8 ∗ ptsToUninit (spF + 0x268#64) 8 ∗ ptsToUninit (spF + 0x270#64) 16 ∗
      ptsToUninit (spF + 0x2a0#64) 40 ∗ ptsToUninit (spF + 0x320#64) 48 ∗ ptsToUninit (spF + 0x380#64) 16 ∗
      ptsToUninit (spF + 0x3e0#64) 128 ∗ ptsToUninit (spF + 0x460#64) 112 ∗ ptsToUninit (spF + 0x4d0#64) 344 ∗
      ptsToUninit (spF + 0x1750#64) 232 ∗ ptsToUninit (spF + 0x23b0#64) 48 ∗ RecvFrameGap spF := by
  unfold RecvFrameGap
  rw [ptsToUninit_add (addr := spF) (m := 40) (n := 0x1d0 - 40) (by decide),
      ptsToUninit_add (addr := spF + 0x1e0#64) (m := 0x28) (n := 10736 - 0x208) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [ptsToUninit_add (addr := spF + 0x208#64) (m := 24) (n := 10736 - 0x220) (by decide),
      ptsToUninit_add (m := 32) (n := 10736 - 0x240) (by decide), ptsToUninit_add (m := 0x20) (n := 10736 - 0x260) (by decide),
      ptsToUninit_add (m := 32) (n := 10736 - 0x280) (by decide), ptsToUninit_add (m := 0x20) (n := 10736 - 0x2a0) (by decide),
      ptsToUninit_add (m := 40) (n := 10736 - 0x2c8) (by decide), ptsToUninit_add (m := 0x58) (n := 10736 - 0x320) (by decide),
      ptsToUninit_add (m := 48) (n := 10736 - 0x350) (by decide), ptsToUninit_add (m := 0x30) (n := 10736 - 0x380) (by decide),
      ptsToUninit_add (m := 16) (n := 10736 - 0x390) (by decide), ptsToUninit_add (m := 0x50) (n := 10736 - 0x3e0) (by decide),
      ptsToUninit_add (m := 128) (n := 10736 - 0x460) (by decide), ptsToUninit_add (m := 112) (n := 10736 - 0x4d0) (by decide),
      ptsToUninit_add (m := 344) (n := 10736 - 0x628) (by decide), ptsToUninit_add (m := 0x1128) (n := 10736 - 0x1750) (by decide),
      ptsToUninit_add (m := 232) (n := 10736 - 0x1838) (by decide), ptsToUninit_add (m := 0xb78) (n := 10736 - 0x23b0) (by decide),
      ptsToUninit_add (m := 48) (n := 1552) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [ptsToUninit_add (addr := spF + 0x260#64) (m := 16) (n := 16) (by decide),
      ptsToUninit_add (addr := spF + 0x260#64) (m := 8) (n := 8) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm

private theorem reaches_merge_recv_frame {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp} (spF : BitVec 64)
    (hperm : P ⊢ (ptsToUninit spF 40 ∗ ptsToUninit (spF + 0x1d0#64) 16 ∗
      ptsToUninit (spF + 0x208#64) 24 ∗ ptsToUninit (spF + 0x220#64) 32 ∗
      ptsToUninit (spF + 0x260#64) 32 ∗ ptsToUninit (spF + 0x2a0#64) 40 ∗
      ptsToUninit (spF + 0x320#64) 48 ∗ ptsToUninit (spF + 0x380#64) 16 ∗
      ptsToUninit (spF + 0x3e0#64) 240 ∗ ptsToUninit (spF + 0x4d0#64) 344 ∗
      ptsToUninit (spF + 0x1750#64) 232 ∗ ptsToUninit (spF + 0x23b0#64) 48 ∗ RecvFrameGap spF) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit spF 10736 ∗ R) post) : Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_; dsimp only [RecvFrameGap]
  merge_u spF 40 (0x1d0 - 40); merge_u spF 0x1d0 16; merge_u spF 0x1e0 0x28; merge_u spF 0x208 24
  merge_u spF 0x220 32; merge_u spF 0x240 0x20; merge_u spF 0x260 32; merge_u spF 0x280 0x20
  merge_u spF 0x2a0 40; merge_u spF 0x2c8 0x58; merge_u spF 0x320 48; merge_u spF 0x350 0x30
  merge_u spF 0x380 16; merge_u spF 0x390 0x50; merge_u spF 0x3e0 240; merge_u spF 0x4d0 344
  merge_u spF 0x628 0x1128; merge_u spF 0x1750 232; merge_u spF 0x1838 0xb78
  dsimp only [Nat.reduceAdd]; merge_u spF 0x23b0 48
  dsimp only [Nat.reduceAdd]; merge_u spF 0x23e0 1552
  dsimp only [Nat.reduceAdd]; exact hk

private theorem run_recv_setup_07a4_at {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (block : BitVec 64 → Nat → SepProp) (rb0 rb : MachineRegs)
    (spF sretPtr callPtr storesPtr inputPtr lPtr : BitVec 64)
    (lCap inLen remCap : Nat) (qTail : BitVec 128) (rName : List (BitVec 8)) (rDev : BitVec 8)
    (hsp_al : spF.toNat % 16 = 0) (h220_bnd : (spF + 0x220#64).toNat + 32 ≤ 2 ^ 64) (hl63 : lCap < 2 ^ 63)
    (hsp : rb.sp = spF) (hx19 : rb.x19 = storesPtr) (hx20 : rb.x20 = sretPtr)
    (hx21 : rb.x21 = BitVec.ofNat 64 lCap) (hx23 : rb.x23 = inputPtr)
    (hx24 : rb.x24 = BitVec.ofNat 64 inLen) (hx25 : rb.x25 = callPtr)
    (hx26 : rb.x26 = spF + 0x4d0#64) (hx27 : rb.x27 = spF + 0x1750#64) (hx28 : rb.x28 = lPtr)
    (hsimd : RunSimdSaved rb0 rb) :
    ReachesAt onExit (pl.atomAddr cliRunAtom.id + 0x07a4#64) (pl.atomAddr cliRunAtom.id + 0x07c8#64)
      (CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb ∗ StackBelow spF remCap ∗
        ptsToU128 (spF + 0x1d0#64) .full qTail ∗ ptsToUninit (spF + 0x220#64) 32 ∗
        ptsToUninit (spF + 0x260#64) 8 ∗ ptsToUninit (spF + 0x268#64) 8 ∗
        ptsToUninit (spF + 0x270#64) 16 ∗ CliCallOwn block callPtr .full (.recv rName rDev))
      (∃ₛ rbS : MachineRegs,
        ⌜rbS.sp = spF ∧ rbS.x19 = storesPtr ∧ rbS.x20 = sretPtr ∧
          rbS.x21 = BitVec.ofNat 64 lCap ∧ rbS.x23 = inputPtr ∧
          rbS.x24 = BitVec.ofNat 64 inLen ∧ rbS.x26 = spF + 0x4d0#64 ∧
          rbS.x27 = spF + 0x1750#64 ∧ rbS.x28 = lPtr ∧ RunSimdSaved rb0 rbS⌝ ∗
        CodeAtomLoaded cliRunAtom pl ∗ regsOwn rbS ∗ StackBelow spF remCap ∗
        ptsToUninit (spF + 0x1d0#64) 16 ∗ CliAddressOwn block (spF + 0x220#64) .full rName rDev ∗
        ptsToU64 (spF + 0x260#64) .full (BitVec.ofNat 64 lCap) ∗
        ptsToU64 (spF + 0x268#64) .full lPtr ∗
        ptsToU128 (spF + 0x270#64) .full qTail ∗ ptsToUninit callPtr 56) := by
  unfold ReachesAt
  have hrb : rb = { rb with sp := spF, x19 := storesPtr, x20 := sretPtr, x21 := BitVec.ofNat 64 lCap,
                            x23 := inputPtr, x24 := BitVec.ofNat 64 inLen, x25 := callPtr,
                            x26 := spF + 0x4d0#64, x27 := spF + 0x1750#64, x28 := lPtr } := by
    cases rb; dsimp only at hsp hx19 hx20 hx21 hx23 hx24 hx25 hx26 hx27 hx28
    rw [hsp, hx19, hx20, hx21, hx23, hx24, hx25, hx26, hx27, hx28]
  rw [hrb]; dsimp only [CliCallOwn]; sym_open_inv as ⟨tail16, _, htail16⟩
  sep_rw [cliAddr_detach_qpair block (callPtr + 8#64) rName rDev]; sym_open_inv as ⟨q0, q1, _, _⟩
  have hl_ne_neg1 : BitVec.ofNat 64 lCap + 1#64 ≠ 0#64 := by bv_omega
  sym_steps to 0x07b4; sym_branch hme_eq
  · exfalso; exact hl_ne_neg1 (beq_iff_eq.mp hme_eq)
  · refine reaches_reclaim_call56 callPtr (speTagBaseWord + 3#64) q0 q1 htail16 (by sep_frame; exact Entails.rfl) ?_
    sep_rw [cliAddr_reattach_stp block (dst := spF + 0x220#64) (name := rName) (dev := rDev) (q0 := q0) (q1 := q1) h220_bnd]
    sym_steps to 0x07c8
    refine reaches_forget_ptsTo (spF + 0x1d0#64) 16 (by sep_frame; exact Entails.rfl) rfl ?_
    dsimp only [ptsToU64, ptsToU128]; sym_bind_regs rbS; sym_pack_post [rbS]

set_option maxHeartbeats 400000 in
theorem run_recv_some_07a4_at {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx abortEnv abortPre : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    {F : ShaCompress} {K : MlKem} (ops : CliProtocolModelOps) (hops : CliHrmModelOps)
    (ext : CliExtProtocol onExit pl ctx m F K ops abortPre) (hrm : CliHrmContracts onExit pl ctx m hops abortEnv)
    (rb0 rb : MachineRegs) (spF sretPtr callPtr storesPtr inputPtr nextPtr lPtr : BitVec 64)
    (lCap : Nat) (qTail : BitVec 128) (padMe7 : List (BitVec 8))
    (dqIn dqFs dqTape : Dfrac) (entries : FsPath → Option FsEntry)
    (rName : List (BitVec 8)) (rDev : BitVec 8) (lName : List (BitVec 8)) (lDev : BitVec 8)
    (st : StoresState) (input tape : List (BitVec 8))
    (paCur saCur physAvail slotsAvail remCap : Nat)
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp_nz : spF ≠ 0#64) (hsp_al : spF.toNat % 16 = 0) (hsp_bnd : spF.toNat + 10736 ≤ 2 ^ 64)
    (_hsret_nz : sretPtr ≠ 0#64) (_hsret_al : sretPtr.toNat % 8 = 0) (hsret : sretPtr.toNat + 344 ≤ 2 ^ 64)
    (hstores_nz : storesPtr ≠ 0#64) (hstores_al : storesPtr.toNat % 8 = 0) (hstores : storesPtr.toNat + 320 ≤ 2 ^ 64)
    (hin_bnd : inputPtr.toNat + input.length ≤ 2 ^ 64) (hin_lt : input.length < 2 ^ 30)
    (hin_cap : input.length ≤ 2097152)
    (hpadMe7 : padMe7.length = 7) (hl_le : lName.length ≤ lCap) (hl63 : lCap < 2 ^ 63)
    (hl_ne : lPtr ≠ 0#64) (hl_bnd : lPtr.toNat + lCap ≤ 2 ^ 64)
    (hqTail : leBytes128 qTail = leBytes64 (BitVec.ofNat 64 lName.length) ++ (lDev :: padMe7))
    (hstack : 96 + m.freeStackNeed + ops.callStack + hops.hrmStack ≤ remCap)
    (hme : resolveOwnAddress? entries st.identityOwn = some (lName, lDev))
    (hdom : cliRunDomWith ops hops entries (.recv rName rDev) st input tape)
    (hdqFs : (cliRunEvalWith ops hops entries (.recv rName rDev) st input tape).isPanic = true → dqFs = .full)
    (hpa_in : ops.tryFromPhys + hops.hrmPhys (input.length - 1) ≤ paCur)
    (hsa_in : ops.tryFromSlots + hops.hrmSlots (input.length - 1) ≤ saCur)
    (hpa_fl : physAvail - cliRunPhys ops hops input.length ≤ paCur - ops.tryFromPhys - hops.hrmPhys (input.length - 1))
    (hsa_fl : slotsAvail - cliRunSlots ops hops input.length ≤ saCur - ops.tryFromSlots - hops.hrmSlots (input.length - 1))
    (hsp : rb.sp = spF) (hx19 : rb.x19 = storesPtr) (hx20 : rb.x20 = sretPtr)
    (hx21 : rb.x21 = BitVec.ofNat 64 lCap) (hx23 : rb.x23 = inputPtr)
    (hx24 : rb.x24 = BitVec.ofNat 64 input.length) (hx25 : rb.x25 = callPtr)
    (hx26 : rb.x26 = spF + 0x4d0#64) (hx27 : rb.x27 = spF + 0x1750#64) (hx28 : rb.x28 = lPtr)
    (hsimd : RunSimdSaved rb0 rb) :
    ReachesAt onExit (pl.atomAddr cliRunAtom.id + 0x07a4#64) (pl.atomAddr cliRunAtom.id + 0x2c84#64)
      (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb ∗ StackBelow spF remCap ∗
        ptsToUninit spF 0x1d0 ∗ ptsToU128 (spF + 0x1d0#64) .full qTail ∗
        ptsToUninit (spF + 0x1e0#64) (10736 - 0x1e0) ∗
        ptsTo lPtr .full lName ∗ VecU8Tail m.Block lCap lPtr .full lName ∗
        ptsToUninit sretPtr 344 ∗ CliCallOwn m.Block callPtr .full (.recv rName rDev) ∗
        StoresOwn pl m.Block storesPtr .full st ∗ ptsTo inputPtr dqIn input ∗
        CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗ openatCap ∗
        fsEntries dqFs entries ∗ m.Heap paCur saCur ∗
        (if (cliRunEvalWith ops hops entries (.recv rName rDev) st input tape).isPanic then abortEnv else emp))
      (∃ₛ rb1 : MachineRegs, ⌜rb1.sp = spF ∧ RunSimdSaved rb0 rb1⌝ ∗
        CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb1 ∗ StackBelow spF remCap ∗ ptsToUninit spF 10736 ∗
        RunSpecPost m sretPtr callPtr storesPtr inputPtr dqIn dqFs dqTape entries input
          (physAvail - cliRunPhys ops hops input.length)
          (slotsAvail - cliRunSlots ops hops input.length)
          (cliRunEvalWith ops hops entries (.recv rName rDev) st input tape)) := by
  unfold ReachesAt
  have h220_bnd : (spF + 0x220#64).toNat + 32 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, show (0x220#64 : BitVec 64).toNat = 0x220 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  sep_rw [carve_recv_frame spF]
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
    (run_recv_setup_07a4_at m.Block rb0 rb spF sretPtr callPtr storesPtr inputPtr lPtr
      lCap input.length remCap qTail rName rDev hsp_al h220_bnd hl63
      hsp hx19 hx20 hx21 hx23 hx24 hx25 hx26 hx27 hx28 hsimd) ?_
  sym_open_inv as ⟨rbS, hspS, hx19S, hx20S, hx21S, hx23S, hx24S, hx26S, hx27S, hx28S, hsimdS⟩
  have hrbS : rbS = { rbS with sp := spF, x19 := storesPtr, x20 := sretPtr, x21 := BitVec.ofNat 64 lCap,
                               x23 := inputPtr, x24 := BitVec.ofNat 64 input.length,
                               x26 := spF + 0x4d0#64, x27 := spF + 0x1750#64, x28 := lPtr } := by
    cases rbS; dsimp only at hspS hx19S hx20S hx21S hx23S hx24S hx26S hx27S hx28S
    rw [hspS, hx19S, hx20S, hx21S, hx23S, hx24S, hx26S, hx27S, hx28S]
  rw [hrbS]
  have herr_0fec : ∀ (rE : MachineRegs),
      rE.sp = spF → rE.x19 = storesPtr → rE.x20 = sretPtr →
      rE.x21 = BitVec.ofNat 64 lCap → rE.x28 = lPtr → RunSimdSaved rb0 rE →
      cliRunEvalWith ops hops entries (.recv rName rDev) st input tape = .err →
      Reaches onExit (pl.atomAddr cliRunAtom.id + 0x0fec#64)
        (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rE ∗ StackBelow spF remCap ∗
          ptsToUninit spF 40 ∗ ptsToUninit (spF + 0x1d0#64) 16 ∗ ptsToUninit (spF + 0x208#64) 24 ∗
          CliAddressOwn m.Block (spF + 0x220#64) .full rName rDev ∗
          ptsToU64 (spF + 0x260#64) .full (BitVec.ofNat 64 lCap) ∗ ptsToU64 (spF + 0x268#64) .full lPtr ∗
          ptsToU128 (spF + 0x270#64) .full qTail ∗ ptsTo lPtr .full lName ∗ VecU8Tail m.Block lCap lPtr .full lName ∗
          ptsToUninit (spF + 0x2a0#64) 40 ∗ ptsToUninit (spF + 0x320#64) 48 ∗ ptsToUninit (spF + 0x380#64) 16 ∗
          ptsToUninit (spF + 0x3e0#64) 128 ∗ ptsToUninit (spF + 0x460#64) 112 ∗ ptsToUninit (spF + 0x4d0#64) 344 ∗
          ptsToUninit (spF + 0x1750#64) 232 ∗ ptsToUninit (spF + 0x23b0#64) 48 ∗ RecvFrameGap spF ∗
          ptsToUninit callPtr 56 ∗ ptsToUninit sretPtr 344 ∗ StoresOwn pl m.Block storesPtr .full st ∗
          ptsTo inputPtr dqIn input ∗ CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗ openatCap ∗
          fsEntries dqFs entries ∗ m.Heap paCur saCur)
        (fun pc' => ⌜pc' = pl.atomAddr cliRunAtom.id + 0x2c84#64⌝ ∗
          ∃ₛ rb1 : MachineRegs, ⌜rb1.sp = spF ∧ RunSimdSaved rb0 rb1⌝ ∗
          CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb1 ∗ StackBelow spF remCap ∗ ptsToUninit spF 10736 ∗
          RunSpecPost m sretPtr callPtr storesPtr inputPtr dqIn dqFs dqTape entries input
            (physAvail - cliRunPhys ops hops input.length) (slotsAvail - cliRunSlots ops hops input.length)
            (cliRunEvalWith ops hops entries (.recv rName rDev) st input tape)) := by
    intro rE h1 h2 h3 h4 h5 hs hev
    refine reaches_merge_uninit2 (spF + 0x3e0#64) (spF + 0x460#64) 128 112 (by decide) (by bv_omega) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_prep_recv_err m.Block spF lPtr lCap qTail lName rName rDev hl_le hl_ne hl_bnd (by sep_frame; exact Entails.rfl) fun pCap pPtr hp63 => ?_
    rw [hev]
    refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
      (run_recv_err_0fec_at (ctx := ctx) m rb0 rE spF sretPtr callPtr storesPtr inputPtr nextPtr lPtr pPtr lCap pCap
        dqIn dqFs dqTape entries st input tape paCur saCur
        (physAvail - cliRunPhys ops hops input.length) (slotsAvail - cliRunSlots ops hops input.length) remCap
        hpl hctx hrt hm hsp_al hsp_bnd hsret (by clear * - hstack; omega) hl63 hp63
        (by clear * - hpa_fl; omega) (by clear * - hsa_fl; omega) h1 h2 h3 h4 h5 hs) ?_
    sym_open_inv as ⟨rb1, hsp1, hsimd1⟩
    refine reaches_merge_recv_frame spF (by sep_frame; exact Entails.rfl) ?_; sym_pack_post [rb1]
  cases input with
  | nil =>
    have hev0 : cliRunEvalWith ops hops entries (.recv rName rDev) st [] tape = .err := by simp [cliRunEvalWith, hme]
    rw [show (if (cliRunEvalWith ops hops entries (.recv rName rDev) st [] tape).isPanic then abortEnv else emp) = emp by rw [hev0]; rfl]
    sym_step; sym_bind_regs rE
    refine Reaches.mono_pre ?_ (herr_0fec rE rfl rfl rfl rfl rfl hsimdS hev0); sep_perm
  | cons b0 body =>
    have hlen_ne : BitVec.ofNat 64 (b0 :: body).length ≠ 0#64 := by
      simp only [List.length_cons] at hin_lt ⊢; clear * - hin_lt; bv_omega
    have hin_split : ptsTo inputPtr dqIn (b0 :: body) = (ptsTo inputPtr dqIn [b0] ∗ ptsTo (inputPtr + 1#64) dqIn body) := by
      simpa using ptsTo_append (addr := inputPtr) (dq := dqIn) (bs1 := [b0]) (bs2 := body) (by clear * - hin_lt; simp at hin_lt ⊢; omega)
    sym_branch hcbz
    · exfalso; exact hlen_ne (beq_iff_eq.mp hcbz)
    · rw [hin_split]; sym_steps to 0x07d4; sep_rw [Entails.of_eq hin_split.symm]
      sym_branch hb3
      · have hb0_3 : b0 = 3#8 := by have h := beq_iff_eq.mp hb3; clear * - h; bv_omega
        subst hb0_3
        refine reaches_merge_uninit2 (spF + 0x3e0#64) (spF + 0x460#64) 128 112 (by decide) (by bv_omega) (by sep_frame; exact Entails.rfl) ?_
        sym_bind_regs rPk
        refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
          (run_recv_prekey_0984_at (ctx := ctx) m ops hops ext hrm rb0 rPk
            spF sretPtr callPtr storesPtr inputPtr nextPtr lPtr lCap qTail padMe7
            dqIn dqFs dqTape entries rName rDev lName lDev st body tape paCur saCur
            (physAvail - cliRunPhys ops hops (3#8 :: body).length) (slotsAvail - cliRunSlots ops hops (3#8 :: body).length) remCap
            hpl hctx hrt hm hsp_nz hsp_al hsp_bnd hsret hstores_nz hstores_al hstores
            hin_bnd hin_lt (by clear * - hin_cap; simp at hin_cap; omega) hpadMe7 hl_le hl63 hl_ne hl_bnd hqTail hstack hme hdom hdqFs
            (by simpa using hpa_in) (by simpa using hsa_in) (by simpa using hpa_fl) (by simpa using hsa_fl)
            rfl rfl rfl rfl rfl rfl rfl rfl rfl hsimdS) ?_
        sym_open_inv as ⟨rb1, hsp1, hsimd1⟩
        refine reaches_merge_recv_frame spF (by sep_frame; exact Entails.rfl) ?_; sym_pack_post [rb1]
      · have hb0_ne3 : b0 ≠ 3#8 := by intro h; subst h; revert hb3; decide
        sym_step; sym_branch hb2
        · have hb0_ne2 : b0 ≠ 2#8 := by intro h; subst h; revert hb2; decide
          have hev_bad : cliRunEvalWith ops hops entries (.recv rName rDev) st (b0 :: body) tape = .err := by
            simp [cliRunEvalWith, hme, hb0_ne2, hb0_ne3]
          rw [show (if (cliRunEvalWith ops hops entries (.recv rName rDev) st (b0 :: body) tape).isPanic then abortEnv else emp) = emp by rw [hev_bad]; rfl]
          sym_bind_regs rE
          refine Reaches.mono_pre ?_ (herr_0fec rE rfl rfl rfl rfl rfl hsimdS hev_bad); sep_perm
        · have hb0_2 : b0 = 2#8 := by have h := bne_eq_false_iff_eq.mp hb2; clear * - h; bv_omega
          subst hb0_2; sym_bind_regs rSig
          refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
            (run_recv_signal_07e0_at (ctx := ctx) m ops hops ext hrm rb0 rSig
              spF sretPtr callPtr storesPtr inputPtr nextPtr lPtr lCap qTail padMe7
              dqIn dqFs dqTape entries rName rDev lName lDev st body tape paCur saCur
              (physAvail - cliRunPhys ops hops (2#8 :: body).length) (slotsAvail - cliRunSlots ops hops (2#8 :: body).length) remCap
              hpl hctx hrt hm hsp_nz hsp_al hsp_bnd hsret hstores_nz hstores_al hstores
              hin_bnd hin_lt (by clear * - hin_cap; simp at hin_cap; omega) hpadMe7 hl_le hl63 hl_ne hl_bnd hqTail hstack hme hdom hdqFs
              (by simpa using hpa_in) (by simpa using hsa_in) (by simpa using hpa_fl) (by simpa using hsa_fl)
              rfl rfl rfl rfl rfl rfl rfl rfl hsimdS) ?_
          sym_open_inv as ⟨rb1, hsp1, hsimd1⟩
          refine reaches_merge_uninit2 (spF + 0x3e0#64) (spF + 0x460#64) 128 112 (by decide) (by bv_omega) (by sep_frame; exact Entails.rfl) ?_
          refine reaches_merge_recv_frame spF (by sep_frame; exact Entails.rfl) ?_; sym_pack_post [rb1]

end LibsignalBinary.Proofs.Cli.MainRunRecv
