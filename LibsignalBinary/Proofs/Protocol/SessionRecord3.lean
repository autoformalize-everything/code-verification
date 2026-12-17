/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.MuslRust
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionRecord1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionRecord2 -- proof-setup: allow-public-import
import ProofLib.ABI.V2
import ProofLib.IPM
import ProofLib.VDec.V2
import GeneratedLean.ProtocolAtoms
import GeneratedLean.VDec.ProtoRecPromoteStateDecomp
import GeneratedLean.VDec.ProtoRecPromoteOldDecomp
import LibsignalBinary.Proofs.Protocol.DropGlue
import LibsignalBinary.Proofs.Protocol.ProtoVDecCommon
import LibsignalBinary.Proofs.Protocol.SessionClone0
import LibsignalBinary.Proofs.Protocol.SessionMutators1
import LibsignalBinary.Proofs.Protocol.SessionRecord2c
import LibsignalBinary.Proofs.Protocol.VDecV2Base

/-!
# `SessionRecord::promote_state` (`P090`) & `SessionRecord::promote_old_session` (`P075`) (`Protocol.SessionRecord3`)

Proves reusable `Vec<Vec<u8>>` element-erasure helpers (`slice_open_for_erase`,
`slice_close_after_erase`) and `0-sorry` ProofLib V2 `AbiCallOk` contracts (`_atom_ok` and
`_sym_ok`) for `P090` `SessionRecord::promote_state` and `P075`
`SessionRecord::promote_old_session`, with `AbiSpec`s `rfl`-identical to `Cli.ExtDepsProtocol2`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.SessionRecord3

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk Dfrac SepProp SepPersistent Entails
  emp ptsTo ptsToU64 ptsToUninit CodeAtomLoaded affine_elim
  ptsTo_append ptsToUninit_add ptsTo_uninit_of_full sepConj_assoc
)
open AtomSep.ObjLink (LinkPlacement)
open AtomSep.ABI.V2 (
  CallSpec CallSig RegLoc AbiVal FnSpecAt AtomVeneersLoaded
  atomVeneersLoaded_of_noVeneers fnSpecAt_of_abiCallOk_conseq abiCallOk_of_fnSpecAt_conseq
)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.MuslRust (memcpyUninitSpec memmoveInBufSpec)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.DropGlue (freeBlockNoRefundSpec)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPlacementCore ProtocolAllocDropCtx ProtocolSessionCoreCtx
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord RustVecU8Own RustVecU8SliceOwn RustVecVecU8Own
  ProtoSessionData SessionStructureOwn OptSessionStructureOwn SessionRecordRawOwn
)
open LibsignalBinary.Proofs.Protocol.ProtoVDecCommon (
  forget_u64 forget_ptsTo forget_vec_buf u_join
)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (
  ofNat64_toNat ofNat64_eq_zero_iff ofNat64_add_one_ne_zero reloc_sessionStructure memcpy_in_rt
)
open LibsignalBinary.Proofs.Protocol.VDecV2Base (g0 g1 g2 g3)
open LibsignalBinary.Proofs.Protocol.SessionMutators1 (
  dealloc_no_refund_in_runtime_ctx ofNat64_sub_one
)
open LibsignalBinary.Proofs.Protocol.SessionRecord1 (
  sessionRecordPromoteStateSym sessionRecordPromoteOldSessionSym
  promoteStateAtom promoteOldSessionAtom promotePrev promoteOldPrev
  ProtocolSessionRecordCodecs
  reloc_vecU8Slice rustVecU8SliceOwn_append rustVecU8SliceOwn_split_at writeSlice_erase_24
)
open LibsignalBinary.Proofs.Protocol.SessionRecord2 (
  ArchiveCurrBounded archiveCurrPhys archiveCurrSlots archiveStackNeed
  archiveCurrentStateInnerSpec mul24_madd_eq mul24_shl_eq
)
open LibsignalBinary.Proofs.Protocol.SessionRecord2c (archive_current_state_inner_atom_ok)
open LibsignalBinary.Generated.Protocol (
  rNvMs5_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_13SessionRecord27archive_current_state_innerAtomId
)
open VDec.V2 (CallCfg wpBlock)
open GeneratedLean.VDec.ProtoRecPromoteStateDecomp (
  protoRecPromoteStateMachCFG protoRecPromoteStateHints protoRecPromoteStateIR
  protoRecPromoteState_decompiled
)
open GeneratedLean.VDec.ProtoRecPromoteOldDecomp (
  protoRecPromoteOldMachCFG protoRecPromoteOldHints protoRecPromoteOldIR
  protoRecPromoteOld_decompiled
)

/-! ## 1. Shared `Vec<Vec<u8>>` Element-Erasure Helpers (Reused by `P075` & `P062`) -/

theorem add_mvn_eq_sub {len idx : Nat} (_hlen63 : len < 2 ^ 63) (hidx : idx < len) :
    BitVec.ofNat 64 len + ~~~(BitVec.ofNat 64 idx) = BitVec.ofNat 64 (len - 1 - idx) := by
  have heq : BitVec.ofNat 64 idx + BitVec.ofNat 64 (len - 1 - idx) + 1#64 = BitVec.ofNat 64 len := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  generalize BitVec.ofNat 64 len = x, BitVec.ofNat 64 idx = y,
    BitVec.ofNat 64 (len - 1 - idx) = z at heq ⊢
  bv_omega

/-- Splits `RustVecU8SliceOwn block bufPtr .full vs` at `idx < vs.length` for `Vec::remove(idx)`. -/
theorem slice_open_for_erase (block : BitVec 64 → Nat → SepProp)
    (vs : List (List (BitVec 8))) {idx : Nat} (hidx : idx < vs.length)
    (bufPtr : BitVec 64) (h24_lt : 24 * vs.length < 2 ^ 63)
    (hbnd : bufPtr.toNat + 24 * vs.length ≤ 2 ^ 64) :
    let elemPtr := bufPtr + BitVec.ofNat 64 (24 * idx)
    RustVecU8SliceOwn block bufPtr .full vs ⊢
      ∃ₛ eCap : Nat, ∃ₛ eBuf : BitVec 64, ∃ₛ tailRaw : List (BitVec 8),
        ⌜elemPtr.toNat + 24 ≤ 2 ^ 64 ∧
          vs[idx].length ≤ eCap ∧ eCap < 2 ^ 63 ∧
          eBuf ≠ 0#64 ∧ eBuf.toNat + eCap ≤ 2 ^ 64 ∧
          tailRaw.length = 24 * (vs.length - 1 - idx)⌝ ∗
        ptsToU64 elemPtr .full (BitVec.ofNat 64 eCap) ∗
        ptsToU64 (elemPtr + 8#64) .full eBuf ∗
        ptsToU64 (elemPtr + 16#64) .full (BitVec.ofNat 64 vs[idx].length) ∗
        ptsTo (elemPtr + 24#64) .full tailRaw ∗
        (if eCap = 0 then emp
         else ptsTo eBuf .full vs[idx] ∗
           ptsToUninit (eBuf + BitVec.ofNat 64 vs[idx].length) (eCap - vs[idx].length) ∗
           block eBuf eCap) ∗
        (ptsTo elemPtr .full tailRaw -∗
          RustVecU8SliceOwn block bufPtr .full (vs.eraseIdx idx)) := by
  intro elemPtr
  rw [rustVecU8SliceOwn_split_at block .full vs hidx bufPtr (by omega)]
  have hdrop_len : (vs.drop (idx + 1)).length = vs.length - 1 - idx := by rw [List.length_drop]; omega
  have hdst_tail : elemPtr.toNat + 24 * (vs.drop (idx + 1)).length ≤ 2 ^ 64 := by
    dsimp only [elemPtr]
    rw [hdrop_len, BitVec.toNat_add, ofNat64_toNat (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hp24_eq : bufPtr + BitVec.ofNat 64 (24 * (idx + 1)) = elemPtr + 24#64 := by
    dsimp only [elemPtr]; rw [BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have herase_eq : RustVecU8SliceOwn block bufPtr .full (vs.eraseIdx idx) =
      (RustVecU8SliceOwn block bufPtr .full (vs.take idx) ∗
        RustVecU8SliceOwn block elemPtr .full (vs.drop (idx + 1))) := by
    have htl : (vs.take idx).length = idx := List.length_take_of_le (Nat.le_of_lt hidx)
    rw [List.eraseIdx_eq_take_drop_succ,
      rustVecU8SliceOwn_append block .full (vs.take idx) (vs.drop (idx + 1)) bufPtr (by rw [htl]; omega), htl]
  have hrel := reloc_vecU8Slice block .full (vs.drop (idx + 1))
    (bufPtr + BitVec.ofNat 64 (24 * (idx + 1))) elemPtr hdst_tail
  dsimp only at hrel; rw [hp24_eq, hdrop_len] at hrel; rw [hp24_eq]
  iStart as [htake [helem hdrop]]
  iDestruct (hrel) with [hdrop] as ⟨%tailRaw, %htailLen, htailMem, htailBack⟩
  dsimp only [RustVecU8Own]; simp only [↓reduceIte]
  iDestruct helem as ⟨%eCap, %eBuf, %hePure, heCap, heBuf, heLen, heRest⟩
  iExists eCap, eBuf, tailRaw
  iSplit; · exact ⟨hePure.1, hePure.2.1, hePure.2.2.1, hePure.2.2.2.1, hePure.2.2.2.2, htailLen⟩
  iSplitL [heCap]; · iExact heCap
  iSplitL [heBuf]; · iExact heBuf
  iSplitL [heLen]; · iExact heLen
  iSplitL [htailMem]; · iExact htailMem
  iSplitL [heRest]; · iExact heRest
  iIntros hnewTail; rw [herase_eq]; iSplitL [htake]; · iExact htake
  iApply htailBack; iExact hnewTail

/-- Joins the `24`-byte header at `elemPtr` with `tailRaw` into a single `ptsTo` buffer. -/
theorem hdr24_join_tail (elemPtr w0 w1 w2 : BitVec 64) (tailRaw : List (BitVec 8))
    (hbnd : 24 + tailRaw.length ≤ 2 ^ 64) :
    (ptsToU64 elemPtr .full w0 ∗ ptsToU64 (elemPtr + 8#64) .full w1 ∗
      ptsToU64 (elemPtr + 16#64) .full w2 ∗ ptsTo (elemPtr + 24#64) .full tailRaw) =
    ptsTo elemPtr .full ((leBytes64 w0 ++ leBytes64 w1 ++ leBytes64 w2) ++ tailRaw) := by
  dsimp only [ptsToU64]
  rw [ptsTo_append (by simp; omega), ptsTo_append (by simp), ptsTo_append (by simp)]
  simp only [AtomSep.length_leBytes64, List.length_append, Nat.reduceAdd, sepConj_assoc]

/-- Reassembles `RustVecU8SliceOwn` + updated trailing `ptsToUninit` after `memmove`. -/
theorem slice_close_after_erase (block : BitVec 64 → Nat → SepProp)
    (vs : List (List (BitVec 8))) {idx cap : Nat} (hidx : idx < vs.length) (hle : vs.length ≤ cap)
    (bufPtr : BitVec 64) (h24c : 24 * cap < 2 ^ 63) (hbnd : bufPtr.toNat + 24 * cap ≤ 2 ^ 64)
    (hdr24 tailRaw : List (BitVec 8)) (hhdr : hdr24.length = 24)
    (htail : tailRaw.length = 24 * (vs.length - 1 - idx)) :
    let elemPtr := bufPtr + BitVec.ofNat 64 (24 * idx)
    (ptsTo elemPtr .full
        (AtomSep.Pure.writeSlice (hdr24 ++ tailRaw) 0
          (AtomSep.Pure.readSlice (hdr24 ++ tailRaw) 24 tailRaw.length)) ∗
      (ptsTo elemPtr .full tailRaw -∗
        RustVecU8SliceOwn block bufPtr .full (vs.eraseIdx idx)) ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 (24 * vs.length)) (24 * (cap - vs.length))) ⊢
    |==> (RustVecU8SliceOwn block bufPtr .full (vs.eraseIdx idx) ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 (24 * (vs.eraseIdx idx).length))
        (24 * (cap - (vs.eraseIdx idx).length))) := by
  intro elemPtr
  obtain ⟨rem24, hrem24, hws⟩ := writeSlice_erase_24 (tailRaw := tailRaw) hhdr
  rw [hws, ptsTo_append (addr := elemPtr) (dq := .full) (bs1 := tailRaw) (bs2 := rem24) (by omega)]
  have herase_len : (vs.eraseIdx idx).length = vs.length - 1 := List.length_eraseIdx_of_lt hidx
  have hp_rem : elemPtr + BitVec.ofNat 64 tailRaw.length =
      bufPtr + BitVec.ofNat 64 (24 * (vs.eraseIdx idx).length) := by
    dsimp only [elemPtr]; rw [htail, herase_len, BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hp_end : (bufPtr + BitVec.ofNat 64 (24 * (vs.eraseIdx idx).length)) + BitVec.ofNat 64 24 =
      bufPtr + BitVec.ofNat 64 (24 * vs.length) := by
    rw [herase_len, BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [hp_rem]
  iStart as [[htail hrem] [hwand huninitTail]]
  iApplyWand hwand htail as hslice
  iMod (forget_ptsTo hrem24) with [hrem] as hremU
  iModIntro; iSplitL [hslice]; · iExact hslice
  rw [← hp_end, show 24 * (cap - (vs.eraseIdx idx).length) = 24 + 24 * (cap - vs.length) by rw [herase_len]; omega,
    ptsToUninit_add (m := 24) (n := 24 * (cap - vs.length)) (by omega)]
  iFrame

/-! ## 2. Shared V2 Helpers & `P090` `SessionRecord::promote_state` (`17` Instructions) -/

private def memcpyCallSpec (bs : List (BitVec 8)) : CallSpec :=
  .fn3 (stackNeed := 0)
    (pre := fun dst src n =>
      ⌜bs.length = n.toNat ∧ dst.toNat + n.toNat ≤ 2 ^ 64 ∧ src.toNat + n.toNat ≤ 2 ^ 64⌝ ∗
      ptsToUninit dst n.toNat ∗ ptsTo src .full bs)
    (post := fun dst src _ ret => ptsTo dst .full bs ∗ ptsTo src .full bs ∗ ⌜ret = dst⌝)

set_option hygiene false in
local macro "p075_call" tgt:term:max argL:term:max retL:term:max spec:term:max hok:term:max hst:term:max : tactic => `(tactic| (
  have hcall_tmp : ctx ⊢ FnSpecAt onExit ($tgt) (CallSpec.ofAbiSpec { argLocs := $argL, retLocs := $retL } ($spec)) :=
    fnSpecAt_of_abiCallOk_conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ _ => Entails.rfl) ($hok)
  iDestruct (hcall_tmp) with [#hctx] as #hcal_tmp
  wp_call (CallSpec.ofAbiSpec { argLocs := $argL, retLocs := $retL } ($spec))
  · exact decide_eq_true ($hst)
  dsimp only [CallSpec.ofAbiSpec, CallSig.regsOfVals,
    g1, g3, g0, AtomSep.ABI.V2.writeGpr8, RegLoc.write, AbiVal.as64]))

-- Shared tail for `promote_state` (B0 -> B2) and `promote_old_session` (B4 -> B6):
-- `archive_current_state_inner -> niche EQ check -> forget -> reloc -> tailCall memcpy`.
set_option hygiene false in
local macro "wp_archive_and_promote_tail" prevArg:term:max prevOut:term:max : tactic => `(tactic| {
  wp_steps
  p075_call (pl.atomAddr rNvMs5_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_13SessionRecord27archive_current_state_innerAtomId)
    g1 g1 (archiveCurrentStateInnerSpec m recPtr $prevArg curr physAvail slotsAvail)
    (archive_current_state_inner_atom_ok m codecs hmemmove recPtr $prevArg curr physAvail slotsAvail
      hrec_nz hrec_al hpl halloc hsess hrt hm) (Nat.le_refl _)
  dsimp only [archiveCurrentStateInnerSpec]
  iSplitL [hrec hheap]
  · iSplit; · exact ⟨rfl, hbnd_curr, by omega, by omega⟩
    iFrame
  iIntros %_archRet ⟨%pa1, %sa1, %harchOut, hrec, hheap⟩
  obtain ⟨_, hpa1, hsa1⟩ := harchOut
  dsimp only [SessionRecordRawOwn, OptSessionStructureOwn, ptsToU64]
  iDestruct hrec as [%hrec368 [hprevVec ⟨%tail336, %htailPure, htag, htailMem⟩]]
  obtain ⟨hrec24_344, htail336⟩ := htailPure
  wp_steps; wp_branch heq; swap; · exfalso; revert heq; decide
  rw [show recPtr + BitVec.ofNat 64 (24 + 8) = (recPtr + 24#64) + 8#64 by bv_omega]
  iMod (forget_u64 _ _) with [htag] as htagU
  iMod (forget_ptsTo htail336) with [htailMem] as htailU
  iDestruct (u_join (recPtr + 24#64) 8 336) with [htagU htailU] as hdstU
  iDestruct (show SessionStructureOwn m.Block srcStatePtr .full newSd ⊢
      ⌜srcStatePtr.toNat + 344 ≤ 2 ^ 64⌝ ∗ SessionStructureOwn m.Block srcStatePtr .full newSd by
    dsimp only [SessionStructureOwn]; iStart as [%h r]; iSplit; · exact h
    iSplit; · exact h
    iExact r) with [hsrc] as [%hsrc344 hsrc]
  iDestruct (reloc_sessionStructure m.Block .full newSd srcStatePtr (recPtr + 24#64) hrec24_344)
    with [hsrc] as ⟨%raw, %hraw344, hsrcRaw, hrelocBack⟩
  have hmcV2 : ctx ⊢ FnSpecAt onExit (pl.symAddr "memcpy") (memcpyCallSpec raw) :=
    fnSpecAt_of_abiCallOk_conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
      (memcpy_in_rt .full raw hpl hrt)
  iDestruct (hmcV2) with [#hctx] as #hmcCall
  wp_steps; wp_tail_call (memcpyCallSpec raw)
  dsimp only [memcpyCallSpec, CallSpec.fn3, CallSpec.a64, CallSpec.listGetD, AbiVal.as64,
    protoRecPromoteStateIR, protoRecPromoteOldIR]
  iSplitL [hsrcRaw hdstU]
  · iSplit; · exact ⟨by change raw.length = 344; exact hraw344, by bv_omega, by bv_omega⟩
    change AtomSep.IPM.EnvsEntails _ _ (ptsToUninit (recPtr + 24#64) 344 ∗ ptsTo srcStatePtr .full raw)
    iFrame
  rw [AtomSep.emp_sepConj]
  iIntros %rv [hdstRaw [hsrcRaw %_hmcRet]]
  iApplyWand hrelocBack hdstRaw as hnewCurr
  iMod (forget_ptsTo hraw344) with [hsrcRaw] as hsrcU
  iModIntro; try rw [AtomSep.sepConj_emp]
  iExists pa1, sa1; iSplit; · exact ⟨by omega, by omega⟩
  change AtomSep.IPM.EnvsEntails _ _ (SessionRecordRawOwn m.Block recPtr .full ($prevOut) (some newSd) ∗
    ptsToUninit srcStatePtr 344 ∗ m.Heap pa1 sa1)
  iSplitR [hsrcU hheap]; swap; · iFrame
  dsimp only [SessionRecordRawOwn, OptSessionStructureOwn]; iSplit; · exact hrec368
  iFrame
})

/-- `SessionRecord::promote_state(recPtr @ x0, srcStatePtr @ x1)` (`rfl`-identical to
`Cli.ExtDepsProtocol2.sessionRecordPromoteStateSpec`). -/
@[expose] def sessionRecordPromoteStateSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (promotePrev : List (List (BitVec 8)) → Option ProtoSessionData → List (List (BitVec 8)))
    (recPtr srcStatePtr : BitVec 64)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData) (newSd : ProtoSessionData)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = recPtr ∧ rb.x1 = srcStatePtr ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    SessionRecordRawOwn block recPtr .full prev curr ∗
    SessionStructureOwn block srcStatePtr .full newSd ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ pa sa : Nat,
      ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
      SessionRecordRawOwn block recPtr .full (promotePrev prev curr) (some newSd) ∗
      ptsToUninit srcStatePtr 344 ∗
      heap pa sa

#derive_abi_frames sessionRecordPromoteStateSpec

private theorem promoteState_noGot : protoRecPromoteStateMachCFG.gotTargets = [] := by decide +kernel
private theorem promoteState_entry0 : protoRecPromoteStateMachCFG.entryOff = 0 := by decide +kernel
private theorem promoteState_chkShape :
    VDec.V2.checkFnCallSpecShape protoRecPromoteStateMachCFG protoRecPromoteStateHints protoRecPromoteStateIR
      g2 g1 = true := by decide +kernel
private theorem promoteState_strong : VDec.V2.allSigsStrong protoRecPromoteStateMachCFG.symSigs = true := by decide +kernel

section PromoteStateExports
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
  (codecs : ProtocolSessionRecordCodecs onExit pl ctx m)
  (hmemmove : ∀ (base : BitVec 64) (bufBs : List (BitVec 8)) (dstOff srcOff : Nat),
    AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveInBufSpec base bufBs dstOff srcOff))
  (recPtr srcStatePtr : BitVec 64)
  (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData) (newSd : ProtoSessionData)
  (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
  (hrec_nz : recPtr ≠ 0#64) (hrec_al : recPtr.toNat % 8 = 0)
  (hbnd_curr : ArchiveCurrBounded curr)
  (hpn : archiveCurrPhys curr ≤ physNeed) (hsl : archiveCurrSlots curr ≤ slotsNeed)
  (hsn : 32 + archiveStackNeed m ≤ stackNeed)
  (hpl : ProtocolPlacementCore pl) (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
  (hsess : ctx ⊢ ProtocolSessionCoreCtx pl)
  (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
include codecs hmemmove hrec_nz hrec_al hbnd_curr hpn hsl hsn hpl halloc hsess hrt hm

theorem session_record_promote_state_atom_ok :
    AbiCallOk onExit (pl.atomAddr promoteStateAtom.id) ctx
      (sessionRecordPromoteStateSpec m.Heap m.Block promotePrev recPtr srcStatePtr
        prev curr newSd physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  have hcode : ctx ⊢ CodeAtomLoaded promoteStateAtom pl :=
    Entails.trans hsess (by unfold ProtocolSessionCoreCtx; sep_cancel)
  have hven : ctx ⊢ AtomVeneersLoaded promoteStateAtom pl :=
    Entails.trans (affine_elim ctx) (atomVeneersLoaded_of_noVeneers (hpl.no_veneers _))
  let callSpec : CallSpec := CallSpec.ofAbiSpec { argLocs := g2, retLocs := g1 }
    (sessionRecordPromoteStateSpec m.Heap m.Block promotePrev recPtr srcStatePtr
      prev curr newSd physAvail slotsAvail physNeed slotsNeed (32 + archiveStackNeed m))
  refine abiCallOk_of_fnSpecAt_conseq (spec := callSpec) hsn (fun _ => Entails.rfl) (fun _ _ _ => Entails.rfl) ?_
  refine VDec.V2.liftFn_sound_decompiled_withMaxCalleeStack promoteStateAtom protoRecPromoteStateMachCFG
    protoRecPromoteStateHints protoRecPromoteStateIR callSpec (archiveStackNeed m)
    hcode hven protoRecPromoteState_decompiled ?_ rfl
    promoteState_noGot promoteState_entry0
    (by simp [VDec.Lift.FrameLayout.allAllocasNonNull, protoRecPromoteStateHints])
    promoteState_chkShape promoteState_strong
  v2_start as [#hctx hpre]
  dsimp only [callSpec, CallSpec.ofAbiSpec, sessionRecordPromoteStateSpec, CallSig.regsOfVals,
    g2, RegLoc.write, AtomSep.ABI.V2.writeGpr8, AbiVal.as64, VDec.V2.abiValsOfVals, VDec.V2.abiValOfVal, List.map]
  iDestruct hpre as [%hpure [hrec [hsrc hheap]]]
  obtain ⟨hx0, hx1, hpa_in, hsa_in⟩ := hpure; subst a0 a1
  wp_archive_and_promote_tail prev (promotePrev prev curr)

theorem session_record_promote_state_sym_ok :
    AbiCallOk onExit (pl.symAddr sessionRecordPromoteStateSym) ctx
      (sessionRecordPromoteStateSpec m.Heap m.Block promotePrev recPtr srcStatePtr
        prev curr newSd physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  unfold sessionRecordPromoteStateSym; rw [hpl.sym_30]
  exact session_record_promote_state_atom_ok m codecs hmemmove recPtr srcStatePtr
    prev curr newSd physAvail slotsAvail physNeed slotsNeed stackNeed
    hrec_nz hrec_al hbnd_curr hpn hsl hsn hpl halloc hsess hrt hm

end PromoteStateExports

/-! ## 3. `P075` `SessionRecord::promote_old_session` (`50` Instructions) -/

/-- `SessionRecord::promote_old_session(recPtr @ x0, idx @ x1, srcStatePtr @ x2)` (`rfl`-identical
to the canonical 3-arg `Cli.ExtDepsProtocol2.sessionRecordPromoteOldSessionSpec`). -/
@[expose] def sessionRecordPromoteOldSessionSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (promoteOldPrev : List (List (BitVec 8)) → Option ProtoSessionData → Nat → List (List (BitVec 8)))
    (recPtr srcStatePtr : BitVec 64)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (idx : Nat) (newSd : ProtoSessionData)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = recPtr ∧ rb.x1 = BitVec.ofNat 64 idx ∧ rb.x2 = srcStatePtr ∧
      idx < prev.length ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    SessionRecordRawOwn block recPtr .full prev curr ∗
    SessionStructureOwn block srcStatePtr .full newSd ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ pa sa : Nat,
      ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
      SessionRecordRawOwn block recPtr .full (promoteOldPrev prev curr idx) (some newSd) ∗
      ptsToUninit srcStatePtr 344 ∗
      heap pa sa

#derive_abi_frames sessionRecordPromoteOldSessionSpec

private theorem promoteOld_noGot : protoRecPromoteOldMachCFG.gotTargets = [] := by decide +kernel
private theorem promoteOld_entry0 : protoRecPromoteOldMachCFG.entryOff = 0 := by decide +kernel
private theorem promoteOld_chkShape :
    VDec.V2.checkFnCallSpecShape protoRecPromoteOldMachCFG protoRecPromoteOldHints protoRecPromoteOldIR
      g3 g1 = true := by decide +kernel
private theorem promoteOld_strong : VDec.V2.allSigsStrong protoRecPromoteOldMachCFG.symSigs = true := by decide +kernel

private theorem promote_old_b4 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (codecs : ProtocolSessionRecordCodecs onExit pl ctx m)
    (hmemmove : ∀ (base : BitVec 64) (bufBs : List (BitVec 8)) (dstOff srcOff : Nat),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveInBufSpec base bufBs dstOff srcOff))
    (recPtr srcStatePtr : BitVec 64) (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (idx : Nat) (newSd : ProtoSessionData) (physAvail slotsAvail physNeed slotsNeed : Nat)
    (hrec_nz : recPtr ≠ 0#64) (hrec_al : recPtr.toNat % 8 = 0)
    (hbnd_curr : ArchiveCurrBounded curr)
    (hpn : archiveCurrPhys curr ≤ physNeed) (hsl : archiveCurrSlots curr ≤ slotsNeed)
    (hpa_in : physNeed ≤ physAvail) (hsa_in : slotsNeed ≤ slotsAvail)
    (hpl : ProtocolPlacementCore pl) (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hsess : ctx ⊢ ProtocolSessionCoreCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    {allocaBase : Nat → BitVec 64} {tailPost : List VDec.IR.Val → SepProp} :
    (□ ctx ∗ (SessionRecordRawOwn m.Block recPtr .full (prev.eraseIdx idx) curr ∗
      SessionStructureOwn m.Block srcStatePtr .full newSd ∗ m.Heap physAvail slotsAvail)) ⊢
    wpBlock onExit (CallCfg.ofFn pl protoRecPromoteOldMachCFG protoRecPromoteOldHints (archiveStackNeed m) .sysv)
      protoRecPromoteOldIR allocaBase
      (fun _ => (∃ₛ pa sa : Nat, ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
        SessionRecordRawOwn m.Block recPtr .full (promoteOldPrev prev curr idx) (some newSd) ∗
        ptsToUninit srcStatePtr 344 ∗ m.Heap pa sa) ∗ emp)
      4 [.i64 recPtr, .i64 srcStatePtr] tailPost := by
  iStart as [#hctx [hrec [hsrc hheap]]]
  wp_archive_and_promote_tail (prev.eraseIdx idx) (promoteOldPrev prev curr idx)

section PromoteOldExports
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
  (codecs : ProtocolSessionRecordCodecs onExit pl ctx m)
  (hmemmove : ∀ (base : BitVec 64) (bufBs : List (BitVec 8)) (dstOff srcOff : Nat),
    AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveInBufSpec base bufBs dstOff srcOff))
  (recPtr srcStatePtr : BitVec 64)
  (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
  (idx : Nat) (newSd : ProtoSessionData)
  (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
  (hrec_nz : recPtr ≠ 0#64) (hrec_al : recPtr.toNat % 8 = 0)
  (hbnd_curr : ArchiveCurrBounded curr)
  (hpn : archiveCurrPhys curr ≤ physNeed) (hsl : archiveCurrSlots curr ≤ slotsNeed)
  (hsn : 64 + archiveStackNeed m ≤ stackNeed)
  (hpl : ProtocolPlacementCore pl) (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
  (hsess : ctx ⊢ ProtocolSessionCoreCtx pl)
  (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
include codecs hmemmove hrec_nz hrec_al hbnd_curr hpn hsl hsn hpl halloc hsess hrt hm

theorem session_record_promote_old_session_atom_ok :
    AbiCallOk onExit (pl.atomAddr promoteOldSessionAtom.id) ctx
      (sessionRecordPromoteOldSessionSpec m.Heap m.Block promoteOldPrev recPtr srcStatePtr
        prev curr idx newSd physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  have hcode : ctx ⊢ CodeAtomLoaded promoteOldSessionAtom pl :=
    Entails.trans hsess (by unfold ProtocolSessionCoreCtx; sep_cancel)
  have hven : ctx ⊢ AtomVeneersLoaded promoteOldSessionAtom pl :=
    Entails.trans (affine_elim ctx) (atomVeneersLoaded_of_noVeneers (hpl.no_veneers _))
  have hst_free : m.freeStackNeed ≤ archiveStackNeed m :=
    Nat.le_trans (by omega : m.freeStackNeed ≤ 128 + m.freeStackNeed)
      (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_add_left _ 464)))
  let callSpec : CallSpec := CallSpec.ofAbiSpec { argLocs := g3, retLocs := g1 }
    (sessionRecordPromoteOldSessionSpec m.Heap m.Block promoteOldPrev recPtr srcStatePtr
      prev curr idx newSd physAvail slotsAvail physNeed slotsNeed (64 + archiveStackNeed m))
  refine abiCallOk_of_fnSpecAt_conseq (spec := callSpec) hsn (fun _ => Entails.rfl) (fun _ _ _ => Entails.rfl) ?_
  refine VDec.V2.liftFn_sound_decompiled_withMaxCalleeStack promoteOldSessionAtom protoRecPromoteOldMachCFG
    protoRecPromoteOldHints protoRecPromoteOldIR callSpec (archiveStackNeed m)
    hcode hven protoRecPromoteOld_decompiled ?_ rfl
    promoteOld_noGot promoteOld_entry0
    (by simp [VDec.Lift.FrameLayout.allAllocasNonNull, protoRecPromoteOldHints])
    promoteOld_chkShape promoteOld_strong
  v2_start as [#hctx hpre]
  dsimp only [callSpec, CallSpec.ofAbiSpec, sessionRecordPromoteOldSessionSpec, CallSig.regsOfVals,
    g3, RegLoc.write, AtomSep.ABI.V2.writeGpr8, AbiVal.as64, VDec.V2.abiValsOfVals, VDec.V2.abiValOfVal, List.map]
  iDestruct hpre as [%hpure [hrec [hsrc hheap]]]
  obtain ⟨hx0, hx1, hx2, hidx, hpa_in, hsa_in⟩ := hpure; subst a0 a1 a2
  dsimp only [SessionRecordRawOwn, RustVecVecU8Own, ptsToU64]
  iDestruct hrec as [%hrec368 [⟨%cap, %bufPtr, %hvecPure, hcap, hbuf, hlen, hvecRest⟩ hcurr]]
  obtain ⟨hhdr24, hle, hc63, h24c, hne, hal, hbnd⟩ := hvecPure
  have hcap_ne0 : cap ≠ 0 := by omega
  simp only [hcap_ne0, ↓reduceIte]
  iDestruct hvecRest as [hslice [huninitTail hblock]]
  wp_steps; wp_branch hbhs; · exfalso; revert hbhs; simp; omega
  have hopen := slice_open_for_erase m.Block prev hidx bufPtr (by omega) (by omega)
  dsimp only at hopen
  iDestruct (hopen) with [hslice] as ⟨%eCap, %eBuf, %tailRaw, %hePure, heCap, heBuf, heLen, htailRaw, heRest, heraseBack⟩
  obtain ⟨he24, heLe, he63, heNe, heBnd, htail_len⟩ := hePure
  let hdr24 := leBytes64 (BitVec.ofNat 64 eCap) ++ leBytes64 eBuf ++ leBytes64 (BitVec.ofNat 64 prev[idx].length)
  have hhdr_len : hdr24.length = 24 := by simp [hdr24]
  have hshl := mul24_shl_eq (n := prev.length - 1 - idx) (by omega)
  dsimp only [ptsToU64]; wp_steps
  rw [show BitVec.zeroExtend 64 24#32 = BitVec.zeroExtend 64 (BitVec.truncate 32 24#64) from rfl,
      mul24_madd_eq bufPtr (by omega)]
  generalize helemEq : bufPtr + BitVec.ofNat 64 (24 * idx) = elemPtr
  rw [show bufPtr + BitVec.ofNat 64 (24 * idx + 8) = elemPtr + 8#64 by rw [← helemEq]; bv_omega,
      show bufPtr + BitVec.ofNat 64 (24 * idx + 16) = elemPtr + 16#64 by rw [← helemEq]; bv_omega,
      show bufPtr + BitVec.ofNat 64 (24 * idx + 24) = elemPtr + 24#64 by rw [← helemEq]; bv_omega]
  wp_steps
  have hjoin := hdr24_join_tail elemPtr (BitVec.ofNat 64 eCap) eBuf (BitVec.ofNat 64 prev[idx].length) tailRaw (by omega)
  dsimp only [ptsToU64] at hjoin
  iDestruct (Entails.of_eq hjoin) with [heCap heBuf heLen htailRaw] as hbufAll
  rw [add_mvn_eq_sub (by omega) hidx]
  have hcall_mm : ctx ⊢ FnSpecAt onExit _ (CallSpec.ofAbiSpec { argLocs := g3, retLocs := g1 } (memmoveInBufSpec elemPtr (hdr24 ++ tailRaw) 0 24)) :=
    fnSpecAt_of_abiCallOk_conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ _ => Entails.rfl) (hmemmove elemPtr (hdr24 ++ tailRaw) 0 24)
  iDestruct (hcall_mm) with [#hctx] as #hcal_mm
  wp_call (CallSpec.ofAbiSpec { argLocs := g3, retLocs := g1 } (memmoveInBufSpec elemPtr (hdr24 ++ tailRaw) 0 24))
  dsimp only [CallSpec.ofAbiSpec, CallSig.regsOfVals, g1, g3, AtomSep.ABI.V2.writeGpr8, RegLoc.write, AbiVal.as64, memmoveInBufSpec]
  iSplitL [hbufAll]
  · iSplit
    · rw [hshl, List.length_append, hhdr_len, htail_len]
      exact ⟨(BitVec.add_zero _).symm, rfl, by omega, by omega, by omega, by rw [← helemEq]; bv_omega⟩
    iExact hbufAll
  iIntros %_mmRet [hbufMoved %_hmm]
  rw [hshl, ← htail_len]
  have hclose := slice_close_after_erase m.Block prev hidx hle bufPtr h24c hbnd hdr24 tailRaw hhdr_len htail_len
  dsimp only at hclose; rw [helemEq] at hclose
  iMod (hclose) with [hbufMoved heraseBack huninitTail] as [hslice' huninitTail']
  wp_steps
  have herase_len : (prev.eraseIdx idx).length = prev.length - 1 := List.length_eraseIdx_of_lt hidx
  rw [ofNat64_sub_one (by omega) (by omega), ← herase_len]
  wp_branch he0
  on_goal 1 =>
    have h0 : eCap = 0 := (ofNat64_eq_zero_iff (by omega)).mp he0
    subst h0; simp only [↓reduceIte]; iClear heRest
  on_goal 2 =>
    have hne0 : eCap ≠ 0 := fun h0 => by subst h0; simp at he0
    simp only [hne0, ↓reduceIte]; iDestruct heRest as [heBs [heUninit heBlk]]
    wp_steps; wp_branch hcmn
    · exfalso; simp at hcmn; have := ofNat64_add_one_ne_zero he63; rw [hcmn] at this; cases this
    iMod (forget_vec_buf eBuf prev[idx] eCap heLe heBnd) with [heBs heUninit] as heU
    wp_steps
    p075_call _ g3 g0 (freeBlockNoRefundSpec m.Heap m.Block eBuf eCap physAvail slotsAvail m.freeStackNeed)
      (dealloc_no_refund_in_runtime_ctx m eBuf eCap physAvail slotsAvail hpl hrt hm) hst_free
    dsimp only [freeBlockNoRefundSpec]
    iSplitL [heU heBlk hheap]
    · iSplit; · exact ⟨rfl, heNe⟩
      iFrame
    iIntros hheap; wp_steps; wp_jump
  all_goals
    iApply (promote_old_b4 m codecs hmemmove recPtr srcStatePtr prev curr idx newSd
      physAvail slotsAvail physNeed slotsNeed hrec_nz hrec_al hbnd_curr hpn hsl hpa_in hsa_in hpl halloc hsess hrt hm)
    iSplitL []; · iExact #hctx
    iSplitR [hsrc hheap]; swap; · iFrame
    dsimp only [SessionRecordRawOwn, RustVecVecU8Own, ptsToU64]
    iSplit; · exact hrec368
    iSplitR [hcurr]; swap; · iExact hcurr
    iExists cap, bufPtr; simp only [hcap_ne0, ↓reduceIte]
    iSplit; · exact ⟨hhdr24, by omega, hc63, h24c, hne, hal, hbnd⟩
    iFrame

theorem session_record_promote_old_session_sym_ok :
    AbiCallOk onExit (pl.symAddr sessionRecordPromoteOldSessionSym) ctx
      (sessionRecordPromoteOldSessionSpec m.Heap m.Block promoteOldPrev recPtr srcStatePtr
        prev curr idx newSd physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  unfold sessionRecordPromoteOldSessionSym; rw [hpl.sym_32]
  exact session_record_promote_old_session_atom_ok m codecs hmemmove recPtr srcStatePtr
    prev curr idx newSd physAvail slotsAvail physNeed slotsNeed stackNeed
    hrec_nz hrec_al hbnd_curr hpn hsl hsn hpl halloc hsess hrt hm

end PromoteOldExports

end LibsignalBinary.Proofs.Protocol.SessionRecord3
