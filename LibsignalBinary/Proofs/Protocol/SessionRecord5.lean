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
public import LibsignalBinary.Proofs.Protocol.Placement2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionRecord1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionRecord5a -- proof-setup: allow-public-import
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
import ProofLib.ABI.V2
import ProofLib.IPM
import ProofLib.VDec.V2
import GeneratedLean.VDec.SessionRecordPromoteDecomp
import LibsignalBinary.Proofs.Protocol.DropGlue
import LibsignalBinary.Proofs.Protocol.SessionClone0
import LibsignalBinary.Proofs.Protocol.SessionMutators1
import LibsignalBinary.Proofs.Protocol.SessionMerge1a
import LibsignalBinary.Proofs.Protocol.SessionMerge2a
import LibsignalBinary.Proofs.Protocol.SessionRecord2
import LibsignalBinary.Proofs.Protocol.SessionRecord2c
import LibsignalBinary.Proofs.Protocol.SessionRecord3
import LibsignalBinary.Proofs.Protocol.SessionRecord4a
import LibsignalBinary.Proofs.Protocol.SessionRecord4
import LibsignalBinary.Proofs.Protocol.CodecsWireMsg4a
import LibsignalBinary.Proofs.Protocol.VDecV2Base
import LibsignalBinary.Proofs.Protocol.ProtoVDecCommon

/-!
# `SessionRecord::promote_matching_session` VDec V2 Contract (`P062`, `Protocol.SessionRecord5`)

Proves the `0-sorry` top-level contracts `session_record_promote_matching_atom_ok` and
`session_record_promote_matching_sym_ok` (`201` insns, `AbiSpec` `100%` `rfl`-identical to
`Cli.ExtDepsProtocol2.sessionRecordPromoteMatchingSpec`) via `ProofLib.VDec.V2`
(`GeneratedLean.VDec.SessionRecordPromoteDecomp`) for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

namespace LibsignalBinary.Proofs.Protocol.SessionRecord5

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk Dfrac SepProp SepPersistent Entails
  emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit CodeAtomLoaded
  ptsTo_append conditionHolds_NE_subPState
)
open AtomSep.ObjLink (LinkPlacement)
open AtomSep.ABI.V2 (
  CallSpec CallSig RegLoc AbiVal AtomVeneersLoaded
  atomVeneersLoaded_of_noVeneers abiCallOk_of_fnSpecAt_conseq
)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.MuslRust (memcpyUninitSpec memmoveInBufSpec)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPlacementCore ProtocolAllocDropCtx ProtocolSessionCoreCtx ProtocolMergedRoCtx
  subtleBlackBoxHpkeSym
)
open LibsignalBinary.Proofs.Protocol.Placement2 (ProtocolFmtAndErrRoCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord RustVecU8Own RustVecU8SliceOwn RustVecVecU8Own VecProtoChainOwn
  OptProtoChainOwn OptPendingPreKeyOwn OptPendingKyberOwn
  ProtoSessionData SessionStructureOwn OptSessionStructureOwn SessionRecordRawOwn
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf (subtleBlackBoxU8Spec)
open LibsignalBinary.Proofs.Protocol.DropGlue (
  freeBlockNoRefundSpec dropGlueSessionStructureSpec drop_glue_session_structure_atom_ok
)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (
  pack_rustVecU8Src ptsToU64_pair_eq memcpy_in_rt
  ofNat64_add_one_ne_zero reloc_ptsTo reloc_pair
)
open LibsignalBinary.Proofs.Protocol.SessionMutators1 (
  dealloc_no_refund_in_runtime_ctx ofNat64_sub_one
)
open LibsignalBinary.Proofs.Protocol.SessionMerge1a (decodeSessionStructureAt)
open LibsignalBinary.Proofs.Protocol.SessionMerge2a (ofNat64_eq_zero_iff)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg4a (list_beq_symm)
open LibsignalBinary.Proofs.Protocol.SessionRecord1 (
  sessionRecordPromoteMatchingSym promoteMatchingSessionAtom PromoteMatchingResultOwn
  effectiveSessionVersion sessionMatches promoteOldPrev promoteMatchingLoop promoteMatch
  ProtocolSessionRecordCodecs rustVecU8SliceOwn_append
)
open LibsignalBinary.Proofs.Protocol.SessionRecord2 (
  archiveCurrPhys archiveCurrSlots archiveStackNeed
  archiveCurrentStateInnerSpec mul24_madd_eq mul24_shl_eq
)
open LibsignalBinary.Proofs.Protocol.SessionRecord2c (
  SessionTail320Own reloc_sessionTail320 sessionStructure_eq_head_tail320
  archive_current_state_inner_atom_ok
)
open LibsignalBinary.Proofs.Protocol.SessionRecord3 (
  add_mvn_eq_sub slice_open_for_erase hdr24_join_tail slice_close_after_erase
)
open LibsignalBinary.Proofs.Protocol.SessionRecord4a (
  prevIterNoneWord PrevIterNextOutOwn prevNextStackNeed prevNextSubStack_bounds
  PrevNextBounded prevNextPhys prevNextSlots previousSessionStatesNextSpec
)
open LibsignalBinary.Proofs.Protocol.SessionRecord4 (previous_session_states_next_atom_ok)
open LibsignalBinary.Proofs.Protocol.SessionRecord5a (
  PromoteMatchingBounded promoteMatchLoopPhys promoteMatchLoopSlots
  promoteMatchSubStack promoteMatchStackNeed sessionRecordPromoteMatchingSpec
)
open LibsignalBinary.Generated.Protocol (lanon_c518ed943afc4d1f65a73b0e5cb56628_169Atom)
open LibsignalBinary.Proofs.Protocol.VDecV2Base (g0 g1 g2 g3 gs4 v2Cfg)
open LibsignalBinary.Proofs.Protocol.ProtoVDecCommon (
  forget_ptsTo forget_u64 forget_vec_hdr forget_vec_buf ipm_grab unpack_vec_u8
  ofNat64_add_one bv64_eq_of_not_ne bv64_ge_of_cs
)
open VDec.IR (AllocaId Val)
open VDec.Lift (FrameLayout)
open VDec.V2 (CallCfg wpBlock)
open GeneratedLean.VDec.SessionRecordPromoteDecomp (
  sessionRecordPromoteMachCFG sessionRecordPromoteHints sessionRecordPromoteIR
  sessionRecordPromote_decompiled
)

/-! ## 1. ProofLib V2 Infrastructure, Pure Helpers, & Factored Context -/

private abbrev p062Cfg (pl : LinkPlacement) (mcs : Nat) : CallCfg :=
  v2Cfg pl sessionRecordPromoteMachCFG sessionRecordPromoteHints mcs

set_option hygiene false in
local macro "v2_call_c" mcs:term:max sym:num aLocs:ident rLocs:ident abi:term:max hok:term:max
    " stack " hst:tactic : tactic => `(tactic|
  v2_call_abi sessionRecordPromoteMachCFG sessionRecordPromoteHints $mcs $sym $aLocs $rLocs $abi $hok stack $hst)

set_option hygiene false in
local macro "p062_memcpy" bs:ident hlen:term:max dst:term:max src:term:max
    hdst:tactic hsrc:tactic hd:ident hs:ident hdo:ident : tactic => `(tactic| (
  v2_call_c c.mcs 2 g3 g1 (memcpyUninitSpec .full $bs) (memcpy_in_rt .full $bs c.hpl c.hrt)
    stack (exact Nat.zero_le _)
  dsimp only [memcpyUninitSpec]
  iSplitL [$hd $hs]
  · iSplit
    · exact ⟨by change ($bs).length = _; exact $hlen, by $hdst:tactic, by $hsrc:tactic⟩
    change AtomSep.IPM.EnvsEntails _ _ (ptsToUninit $dst _ ∗ ptsTo $src .full $bs)
    iFrame
  iIntros %_mc [$hdo:ident [$hs:ident %_hmc]]))

private def P062SessionTailRest (block : BitVec 64 → Nat → SepProp)
    (q : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData) : SepProp :=
  RustVecU8Own block q dq sd.remoteIdentityPublic ∗
  RustVecU8Own block (q + 0x18#64) dq sd.rootKey ∗
  VecProtoChainOwn block (q + 0x30#64) dq sd.receiverChains ∗
  RustVecU8Own block (q + 0x60#64) dq sd.pqRatchetState ∗
  OptProtoChainOwn block (q + 0x78#64) dq sd.senderChain ∗
  OptPendingPreKeyOwn block (q + 0xe0#64) dq sd.pendingPreKey ∗
  OptPendingKyberOwn block (q + 0x110#64) dq sd.pendingKyberPreKey ∗
  ptsToU32 (q + 0x134#64) dq sd.previousCounter ∗
  ptsToU32 (q + 0x138#64) dq sd.remoteRegistrationId ∗
  ptsToU32 (q + 0x13c#64) dq sd.localRegistrationId

private theorem sessionTail320_focus_abk_ver (block : BitVec 64 → Nat → SepProp)
    (q : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData) :
    SessionTail320Own block q dq sd =
      (RustVecU8Own block (q + 0x48#64) dq sd.aliceBaseKey ∗
        ptsToU32 (q + 0x130#64) dq sd.sessionVersion ∗
        P062SessionTailRest block q dq sd) := by
  dsimp only [SessionTail320Own, P062SessionTailRest]; sep_perm

set_option hygiene false in
local macro "p062_call_bb" rvar:ident hrvar:ident : tactic => `(tactic| (
  v2_call_c c.mcs 0 g1 g1 subtleBlackBoxU8Spec c.hbb stack (dsimp only [subtleBlackBoxU8Spec]; exact c.bb_le)
  dsimp only [subtleBlackBoxU8Spec]; iSplitL []; · iPureIntro
  iIntros %$rvar %$hrvar; wp_steps))

private theorem p062_noGot : sessionRecordPromoteMachCFG.gotTargets = [] := by decide +kernel
private theorem p062_entry0 : sessionRecordPromoteMachCFG.entryOff = 0 := by decide +kernel
private theorem p062_allocas : sessionRecordPromoteIR.allocas = [1032] := by decide +kernel
private theorem p062_entry : sessionRecordPromoteIR.entry = 0 := by decide +kernel
private theorem p062_chkShape :
    VDec.V2.checkFnCallSpecShape sessionRecordPromoteMachCFG sessionRecordPromoteHints sessionRecordPromoteIR
      gs4 g0 = true := by decide +kernel

private theorem ofNat64_add_two_ne_zero {n : Nat} (hn : n < 2 ^ 63) :
    (BitVec.ofNat 64 n + 2#64 == 0#64) = false := by
  rw [beq_eq_false_iff_ne]; intro heq
  have hto := congrArg BitVec.toNat heq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, show (2#64 : BitVec 64).toNat = 2 from rfl,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hto; simp at hto

private theorem effVer_ne_eq {sd : ProtoSessionData} {ver : Nat} {b : Bool}
    (h : ConditionHolds .NE (AtomSep.subPState
      (if ConditionHolds .EQ (AtomSep.subPState sd.sessionVersion 0#32) = true then 2#32 else sd.sessionVersion)
      (BitVec.ofNat 32 ver)) = b) :
    (effectiveSessionVersion sd == BitVec.ofNat 32 ver) = !b := by
  unfold effectiveSessionVersion
  simp only [AtomSep.conditionHolds_NE_subPState, AtomSep.conditionHolds_EQ_subPState] at h
  by_cases hsv : sd.sessionVersion = 0#32 <;> subst h <;> simp [hsv, bne]

private theorem tr32_zext64_tr32_ofNat (n : Nat) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 n))) =
      BitVec.ofNat 32 n := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]

private theorem ct_step_acc_bv (acc : Bool) (a b : BitVec 8) :
    (BitVec.zeroExtend 64
      (BitVec.truncate 32
        (BitVec.zeroExtend 64
          (BitVec.truncate 8
            (BitVec.zeroExtend 64
              (if ConditionHolds .NE (AtomSep.subPState (BitVec.zeroExtend 32 a) (BitVec.zeroExtend 32 b)) = true
               then 0#32 else 0#32 + 1#32)))) &&&
        BitVec.truncate 32 (if acc then 1#64 else 0#64))) =
      (if (acc && (a == b)) then 1#64 else 0#64) := by
  rw [conditionHolds_NE_subPState]
  by_cases h : a = b
  · subst h; cases acc <;> simp
  · have hne : BitVec.zeroExtend 32 a ≠ BitVec.zeroExtend 32 b := fun heq =>
      h (by simpa using congrArg (BitVec.truncate 8) heq)
    simp only [bne_iff_ne.mpr hne, beq_false_of_ne h, ↓reduceIte, Bool.and_false]
    cases acc <;> decide

private theorem split_sret16 (sretPtr : BitVec 64) :
    ptsToUninit sretPtr 16 ⊢
      ptsToUninit sretPtr 8 ∗ ptsToUninit (sretPtr + 8#64) 1 ∗ ptsToUninit (sretPtr + 9#64) 7 :=
  Entails.of_eq (by close_uninit_split :
    (ptsToUninit sretPtr 8 ∗ ptsToUninit (sretPtr + 8#64) 1 ∗ ptsToUninit (sretPtr + 9#64) 7) =
      ptsToUninit sretPtr 16).symm

private theorem split_344 (a : BitVec 64) :
    ptsToUninit (a + 344#64) 336 ⊢
      ptsToUninit (a + 344#64) 320 ∗ ptsToUninit (a + 664#64) 16 :=
  Entails.of_eq (by close_uninit_split :
    (ptsToUninit (a + 344#64) 320 ∗ ptsToUninit (a + 664#64) 16) = ptsToUninit (a + 344#64) 336).symm

private theorem join_344 (a : BitVec 64) :
    (ptsToUninit (a + 344#64) 320 ∗ ptsToUninit (a + 664#64) 16) ⊢
      ptsToUninit (a + 344#64) 336 :=
  Entails.of_eq (by close_uninit_split)

private theorem p062_pack_vec (blk : BitVec 64 → Nat → SepProp) (p buf : BitVec 64)
    (cap : Nat) (bs : List (BitVec 8))
    (hp : p.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ cap ∧ cap < 2 ^ 63 ∧ buf ≠ 0#64 ∧ buf.toNat + cap ≤ 2 ^ 64) :
    (ptsTo p .full (leBytes64 (BitVec.ofNat 64 cap)) ∗ ptsTo (p + 8#64) .full (leBytes64 buf) ∗
      ptsTo (p + 16#64) .full (leBytes64 (BitVec.ofNat 64 bs.length)) ∗
      if cap = 0 then emp
      else ptsTo buf .full bs ∗ ptsToUninit (buf + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ blk buf cap) ⊢
      RustVecU8Own blk p .full bs := by
  simpa only [↓reduceIte, ptsToU64] using pack_rustVecU8Src (block := blk) (ptr := p) (bufPtr := buf) (dq := .full) hp

private theorem p062_pack_ss680 (blk : BitVec 64 → Nat → SepProp) (a sBuf : BitVec 64)
    (sCap : Nat) (sd : ProtoSessionData)
    (hs344 : (a + 680#64).toNat + 344 ≤ 2 ^ 64) (hs24 : (a + 680#64).toNat + 24 ≤ 2 ^ 64)
    (hsLe : sd.localIdentityPublic.length ≤ sCap) (hs63 : sCap < 2 ^ 63)
    (hsNe : sBuf ≠ 0#64) (hsBnd : sBuf.toNat + sCap ≤ 2 ^ 64) :
    (ptsTo (a + 680#64) .full (leBytes64 (BitVec.ofNat 64 sCap)) ∗
      ptsTo (a + 688#64) .full (leBytes64 sBuf) ∗
      ptsTo (a + 696#64) .full (leBytes64 (BitVec.ofNat 64 sd.localIdentityPublic.length)) ∗
      (if sCap = 0 then emp
       else ptsTo sBuf .full sd.localIdentityPublic ∗
         ptsToUninit (sBuf + BitVec.ofNat 64 sd.localIdentityPublic.length) (sCap - sd.localIdentityPublic.length) ∗
         blk sBuf sCap) ∗
      RustVecU8Own blk ((a + 704#64) + 0x48#64) .full sd.aliceBaseKey ∗
      ptsTo (a + 1008#64) .full (leBytes32 sd.sessionVersion) ∗
      P062SessionTailRest blk (a + 704#64) .full sd) ⊢
    SessionStructureOwn blk (a + 680#64) .full sd := by
  have htail_focus := sessionTail320_focus_abk_ver blk (a + 704#64) .full sd
  iStart as [x0 [x1 [x2 [x3 [x4 [x5 x6]]]]]]
  rw [sessionStructure_eq_head_tail320, show (a + 680#64) + 0x18#64 = a + 704#64 by bv_omega,
      htail_focus, show (a + 704#64) + 0x130#64 = a + 1008#64 by bv_omega]
  iSplit; · exact hs344
  iSplitR [x4 x5 x6]; swap; · dsimp only [ptsToU32]; iFrame
  iApply (p062_pack_vec blk (a + 680#64) sBuf sCap sd.localIdentityPublic ⟨hs24, hsLe, hs63, hsNe, hsBnd⟩)
  simp only [BitVec.add_assoc, BitVec.reduceAdd]; iFrame

private def P062StepOut (block : BitVec 64 → Nat → SepProp) (ab0 headWord : BitVec 64) :
    Option ProtoSessionData → SepProp
  | none =>
    ⌜headWord = vecNoneNicheWord⌝ ∗ PrevIterNextOutOwn block (ab0 + 680#64) (some none)
  | some sd =>
    ∃ₛ sCap : Nat, ∃ₛ sBuf : BitVec 64,
      ⌜headWord = BitVec.ofNat 64 sCap ∧
        (ab0 + 680#64).toNat + 344 ≤ 2 ^ 64 ∧ (ab0 + 680#64).toNat + 24 ≤ 2 ^ 64 ∧
        sd.localIdentityPublic.length ≤ sCap ∧ sCap < 2 ^ 63 ∧
        sBuf ≠ 0#64 ∧ sBuf.toNat + sCap ≤ 2 ^ 64⌝ ∗
      ptsTo (ab0 + 680#64) .full (leBytes64 (BitVec.ofNat 64 sCap)) ∗
      ptsTo (ab0 + 688#64) .full (leBytes64 sBuf) ∗
      ptsTo (ab0 + 696#64) .full (leBytes64 (BitVec.ofNat 64 sd.localIdentityPublic.length)) ∗
      (if sCap = 0 then emp
       else ptsTo sBuf .full sd.localIdentityPublic ∗
         ptsToUninit (sBuf + BitVec.ofNat 64 sd.localIdentityPublic.length)
           (sCap - sd.localIdentityPublic.length) ∗ block sBuf sCap) ∗
      SessionTail320Own block (ab0 + 704#64) .full sd

private theorem p062_prevNext_to_stepOut (block : BitVec 64 → Nat → SepProp)
    (ab0 : BitVec 64) (raw : List (BitVec 8)) :
    PrevIterNextOutOwn block (ab0 + 680#64) (some (decodeSessionStructureAt 100 raw)) ⊢
      ∃ₛ headWord : BitVec 64, ⌜(headWord + 2#64 == 0#64) = false⌝ ∗
        ptsTo (ab0 + 680#64) .full (leBytes64 headWord) ∗
        (ptsTo (ab0 + 680#64) .full (leBytes64 headWord) -∗
          P062StepOut block ab0 headWord (decodeSessionStructureAt 100 raw)) := by
  cases hdec : decodeSessionStructureAt 100 raw with
  | none =>
    dsimp only [PrevIterNextOutOwn, P062StepOut, ptsToU64]
    iStart as ⟨%sPtr, %sBs, %tail320, %hsPure, h680, h688, h696, h704, hstr⟩
    iExists vecNoneNicheWord; iSplit; · decide
    iSplitL [h680]; · iExact h680
    iIntros h680; iSplit; · rfl
    iExists sPtr, sBs, tail320; iSplit; · exact hsPure
    iFrame
  | some sd =>
    dsimp only [PrevIterNextOutOwn, P062StepOut]
    iStart as h680Out
    iDestruct (Entails.of_eq (sessionStructure_eq_head_tail320 block (ab0 + 680#64) .full sd))
      with [h680Out] as [%hs344 [hli htail]]
    iDestruct (unpack_vec_u8 block (ab0 + 680#64) sd.localIdentityPublic)
      with [hli] as ⟨%sCap, %sBuf, %hsPure, h680, h688, h696, hsRest⟩
    obtain ⟨hs24, hsLe, hs63, hsNe, hsBnd⟩ := hsPure
    iExists (BitVec.ofNat 64 sCap); iSplit; · exact ofNat64_add_two_ne_zero hs63
    iSplitL [h680]; · iExact h680
    iIntros h680
    iExists sCap, sBuf; iSplit; · exact ⟨rfl, hs344, hs24, hsLe, hs63, hsNe, hsBnd⟩
    rw [show (ab0 + 680#64) + 8#64 = ab0 + 688#64 by bv_omega,
        show (ab0 + 680#64) + 16#64 = ab0 + 696#64 by bv_omega,
        show (ab0 + 680#64) + 0x18#64 = ab0 + 704#64 by bv_omega]; iFrame

private structure P062Ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) where
  codecs : ProtocolSessionRecordCodecs onExit pl ctx m
  hmemmove : ∀ (base : BitVec 64) (bufBs : List (BitVec 8)) (dstOff srcOff : Nat),
    AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveInBufSpec base bufBs dstOff srcOff)
  hbb : AbiCallOk onExit (pl.symAddr subtleBlackBoxHpkeSym) ctx subtleBlackBoxU8Spec
  hpl : ProtocolPlacementCore pl
  halloc : ctx ⊢ ProtocolAllocDropCtx pl
  hsess : ctx ⊢ ProtocolSessionCoreCtx pl
  hro : ctx ⊢ ProtocolMergedRoCtx pl
  hfmt : ctx ⊢ ProtocolFmtAndErrRoCtx pl
  hrt : ctx ⊢ RuntimeLoadedCtx pl
  hm : ctx ⊢ m.Ctx
  allocaBase : AllocaId → BitVec 64
  sretPtr : BitVec 64
  recPtr : BitVec 64
  bkPtr : BitVec 64
  dqBk : Dfrac
  prev : List (List (BitVec 8))
  curr : Option ProtoSessionData
  ver : Nat
  bkBs : List (BitVec 8)
  pa : Nat
  sa : Nat
  pn : Nat
  sln : Nat
  sn : Nat
  hrec_nz : recPtr ≠ 0#64
  hrec_al : recPtr.toNat % 8 = 0
  hrec368 : recPtr.toNat + 368 ≤ 2 ^ 64
  hsret16 : sretPtr.toNat + 16 ≤ 2 ^ 64
  hbk63 : bkBs.length < 2 ^ 63
  hbk_bnd : bkPtr.toNat + bkBs.length ≤ 2 ^ 64
  hab0 : (allocaBase 0).toNat + 1032 ≤ 2 ^ 64
  hbnd_all : PromoteMatchingBounded prev curr
  hpn : promoteMatchLoopPhys curr prev ≤ pn
  hsln : promoteMatchLoopSlots curr prev ≤ sln
  hsn : promoteMatchStackNeed m ≤ sn
  h169_nz : pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_169Atom.id ≠ 0#64

private structure P062PrevBuf {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (c : P062Ctx (ctx := ctx) m) where
  bufPtr : BitVec 64
  pCap : Nat
  hhdr24 : c.recPtr.toNat + 24 ≤ 2 ^ 64
  hpLe : c.prev.length ≤ pCap
  hp63 : pCap < 2 ^ 63
  hp24c : 24 * pCap < 2 ^ 63
  hpNe : bufPtr ≠ 0#64
  hpAl : bufPtr.toNat % 8 = 0
  hpBnd : bufPtr.toNat + 24 * pCap ≤ 2 ^ 64

private structure P062HeadVec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (c : P062Ctx (ctx := ctx) m) (sd : ProtoSessionData) where
  sBuf : BitVec 64
  sCap : Nat
  hs344 : (c.allocaBase 0 + 680#64).toNat + 344 ≤ 2 ^ 64
  hs24 : (c.allocaBase 0 + 680#64).toNat + 24 ≤ 2 ^ 64
  hsLe : sd.localIdentityPublic.length ≤ sCap
  hs63 : sCap < 2 ^ 63
  hsNe : sBuf ≠ 0#64
  hsBnd : sBuf.toNat + sCap ≤ 2 ^ 64

section P062Proofs1
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
  (c : P062Ctx (ctx := ctx) m)

private abbrev P062Ctx.mcs : Nat := c.sn - 1184

private abbrev P062Ctx.resOwn : SepProp :=
  match promoteMatch c.prev c.curr c.ver c.bkBs with
  | some (matched, prev', curr') =>
    PromoteMatchingResultOwn c.sretPtr (some matched) ∗
    SessionRecordRawOwn m.Block c.recPtr .full prev' curr'
  | none =>
    ∃ₛ prev' : List (List (BitVec 8)), ∃ₛ curr' : Option ProtoSessionData,
      PromoteMatchingResultOwn c.sretPtr none ∗
      SessionRecordRawOwn m.Block c.recPtr .full prev' curr'

private def P062Ctx.tailPost : List Val → SepProp := fun _ =>
  ∃ₛ pa' sa' : Nat, ⌜c.pa - c.pn ≤ pa' ∧ c.sa - c.sln ≤ sa'⌝ ∗
    c.resOwn ∗ ptsTo c.bkPtr c.dqBk c.bkBs ∗ m.Heap pa' sa'

private def P062Ctx.retPost : List Val → SepProp := fun rv =>
  c.tailPost rv ∗ (ptsToUninit (c.allocaBase 0) 1032 ∗ emp)

private abbrev P062Ctx.wp (blk : Nat) (args : List Val) : SepProp :=
  wpBlock onExit (p062Cfg pl c.mcs) sessionRecordPromoteIR c.allocaBase c.retPost blk args c.tailPost

private abbrev P062Ctx.b15Args (pb : P062PrevBuf c) : List Val :=
  [.i64 c.sretPtr, .i64 2#64, .i64 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 c.ver))),
   .i64 (BitVec.ofNat 64 c.bkBs.length), .i64 (BitVec.ofNat 64 c.prev.length),
   .i64 c.bkPtr, .i64 pb.bufPtr, .i64 c.recPtr, .i64 (c.recPtr + 0x18#64)]

private abbrev P062Ctx.iterStk (pb : P062PrevBuf c) (idx idxW : Nat) : SepProp :=
  ptsTo (c.allocaBase 0) .full (leBytes64 (pb.bufPtr + BitVec.ofNat 64 (24 * (idx + 1)))) ∗
  ptsTo (c.allocaBase 0 + 8#64) .full (leBytes64 (pb.bufPtr + BitVec.ofNat 64 (24 * c.prev.length))) ∗
  ptsTo (c.allocaBase 0 + 16#64) .full (leBytes64 (BitVec.ofNat 64 idxW)) ∗
  ptsToUninit (c.allocaBase 0 + 24#64) 320 ∗
  ptsToUninit (c.allocaBase 0 + 344#64) 336

private abbrev P062Ctx.headMem (sd : ProtoSessionData) (hv : P062HeadVec c sd) : SepProp :=
  ptsTo (c.allocaBase 0 + 680#64) .full (leBytes64 (BitVec.ofNat 64 hv.sCap)) ∗
  ptsTo (c.allocaBase 0 + 688#64) .full (leBytes64 hv.sBuf) ∗
  ptsTo (c.allocaBase 0 + 696#64) .full (leBytes64 (BitVec.ofNat 64 sd.localIdentityPublic.length)) ∗
  (if hv.sCap = 0 then emp
   else ptsTo hv.sBuf .full sd.localIdentityPublic ∗
     ptsToUninit (hv.sBuf + BitVec.ofNat 64 sd.localIdentityPublic.length)
       (hv.sCap - sd.localIdentityPublic.length) ∗ m.Block hv.sBuf hv.sCap)

private abbrev P062Ctx.recTail (pb : P062PrevBuf c) (idx : Nat)
    (rem : List (List (BitVec 8))) (pa sa : Nat) : SepProp :=
  ptsTo c.recPtr .full (leBytes64 (BitVec.ofNat 64 pb.pCap)) ∗
  ptsTo (c.recPtr + 8#64) .full (leBytes64 pb.bufPtr) ∗
  ptsTo (c.recPtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 c.prev.length)) ∗
  (if pb.pCap = 0 then emp
   else RustVecU8SliceOwn m.Block pb.bufPtr .full (c.prev.take (idx + 1)) ∗
     RustVecU8SliceOwn m.Block (pb.bufPtr + BitVec.ofNat 64 (24 * (idx + 1))) .full rem ∗
     ptsToUninit (pb.bufPtr + BitVec.ofNat 64 (24 * c.prev.length)) (24 * (pb.pCap - c.prev.length)) ∗
     m.Block pb.bufPtr (24 * pb.pCap)) ∗
  OptSessionStructureOwn m.Block (c.recPtr + 0x18#64) .full c.curr ∗
  ptsToUninit c.sretPtr 16 ∗ m.Heap pa sa

private abbrev P062Ctx.cont15 (pb : P062PrevBuf c) (idx paCur saCur : Nat)
    (raw : List (BitVec 8)) (rem : List (List (BitVec 8))) : Prop :=
  ∀ sd : ProtoSessionData, decodeSessionStructureAt 100 raw = some sd →
    sessionMatches c.ver c.bkBs sd = false →
    (□ ctx ∗ (c.iterStk pb idx (idx + 1) ∗
      SessionStructureOwn m.Block (c.allocaBase 0 + 680#64) .full sd ∗
      ptsToUninit (c.allocaBase 0 + 1024#64) 8 ∗
      c.recTail pb idx rem paCur saCur ∗ ptsTo c.bkPtr c.dqBk c.bkBs)) ⊢
    c.wp 15 (c.b15Args pb)

private theorem P062Ctx.prev_le : prevNextStackNeed m ≤ c.mcs :=
  Nat.le_trans (Nat.le_max_left (prevNextStackNeed m) (archiveStackNeed m))
    (show promoteMatchSubStack m ≤ c.mcs by have := c.hsn; unfold promoteMatchStackNeed at this; dsimp only [P062Ctx.mcs]; omega)
private theorem P062Ctx.arch_le : archiveStackNeed m ≤ c.mcs :=
  Nat.le_trans (Nat.le_max_right (prevNextStackNeed m) (archiveStackNeed m))
    (show promoteMatchSubStack m ≤ c.mcs by have := c.hsn; unfold promoteMatchStackNeed at this; dsimp only [P062Ctx.mcs]; omega)

private theorem P062Ctx.drop_ss_le : 128 + m.freeStackNeed ≤ c.mcs := by
  have h1 := c.prev_le; have h2 := (prevNextSubStack_bounds m).2.2.2.1; unfold prevNextStackNeed at h1; omega

private theorem P062Ctx.free_le : m.freeStackNeed ≤ c.mcs := by have := c.drop_ss_le; omega
private theorem P062Ctx.bb_le : 16 ≤ c.mcs := by have h1 := c.prev_le; unfold prevNextStackNeed at h1; omega

private theorem p062_pack_rec_gen (pb : P062PrevBuf c) (prev' : List (List (BitVec 8)))
    (hle' : prev'.length ≤ pb.pCap) :
    (ptsTo c.recPtr .full (leBytes64 (BitVec.ofNat 64 pb.pCap)) ∗
      ptsTo (c.recPtr + 8#64) .full (leBytes64 pb.bufPtr) ∗
      ptsTo (c.recPtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 prev'.length)) ∗
      (if pb.pCap = 0 then emp
       else RustVecU8SliceOwn m.Block pb.bufPtr .full prev' ∗
         ptsToUninit (pb.bufPtr + BitVec.ofNat 64 (24 * prev'.length)) (24 * (pb.pCap - prev'.length)) ∗
         m.Block pb.bufPtr (24 * pb.pCap)) ∗
      OptSessionStructureOwn m.Block (c.recPtr + 0x18#64) .full c.curr) ⊢
      SessionRecordRawOwn m.Block c.recPtr .full prev' c.curr := by
  iStart as [r0 [r1 [r2 [r3 r4]]]]
  dsimp only [SessionRecordRawOwn, RustVecVecU8Own, ptsToU64]
  iSplit; · exact c.hrec368
  iSplitR [r4]; swap; · iExact r4
  iExists pb.pCap, pb.bufPtr; simp only [↓reduceIte]
  iSplit; · exact ⟨pb.hhdr24, hle', pb.hp63, pb.hp24c, pb.hpNe, pb.hpAl, pb.hpBnd⟩
  iFrame

private theorem p062_pack_rec (pb : P062PrevBuf c) (prev' : List (List (BitVec 8)))
    (hle' : prev'.length ≤ pb.pCap) (hne0 : pb.pCap ≠ 0) :
    (ptsTo c.recPtr .full (leBytes64 (BitVec.ofNat 64 pb.pCap)) ∗
      ptsTo (c.recPtr + 8#64) .full (leBytes64 pb.bufPtr) ∗
      ptsTo (c.recPtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 prev'.length)) ∗
      RustVecU8SliceOwn m.Block pb.bufPtr .full prev' ∗
      ptsToUninit (pb.bufPtr + BitVec.ofNat 64 (24 * prev'.length)) (24 * (pb.pCap - prev'.length)) ∗
      m.Block pb.bufPtr (24 * pb.pCap) ∗
      OptSessionStructureOwn m.Block (c.recPtr + 0x18#64) .full c.curr) ⊢
      SessionRecordRawOwn m.Block c.recPtr .full prev' c.curr := by
  have h := p062_pack_rec_gen c pb prev' hle'
  simpa only [hne0, ↓reduceIte, AtomSep.sepConj_assoc] using h

private theorem p062_join_prev (pb : P062PrevBuf c) (idx : Nat) (rem : List (List (BitVec 8)))
    (hprev_eq : c.prev = c.prev.take (idx + 1) ++ rem) (hidx : idx < c.prev.length) :
    (RustVecU8SliceOwn m.Block pb.bufPtr .full (c.prev.take (idx + 1)) ∗
      RustVecU8SliceOwn m.Block (pb.bufPtr + BitVec.ofNat 64 (24 * (idx + 1))) .full rem) ⊢
      RustVecU8SliceOwn m.Block pb.bufPtr .full c.prev := by
  have htake_len : (c.prev.take (idx + 1)).length = idx + 1 := List.length_take_of_le (by omega)
  have ha := rustVecU8SliceOwn_append m.Block .full (c.prev.take (idx + 1)) rem pb.bufPtr
    (by have := pb.hpLe; have := pb.hp24c; rw [htake_len]; omega)
  rw [htake_len, ← hprev_eq] at ha; exact Entails.of_eq ha.symm

/-! ## 2. Unified Constant-Time Byte-Slice Loop (`B5` and `B22`) -/

set_option hygiene false in
local macro "p062_ct_step" isPrevLit:term:max extraTerm:term:max : tactic => `(tactic| (
  dsimp only [P062Ctx.wp, List.cons_append, List.nil_append] at hk ⊢
  iStart as [#hctx [hA [hB hR]]]
  iDestruct (Entails.of_eq hspA) with [hA] as [ha hA']
  iDestruct (Entails.of_eq hspB) with [hB] as [hb hB']
  wp_steps
  p062_call_bb r0 hr0
  have hr0' : BitVec.zeroExtend 64 (BitVec.truncate 32 r0 &&& BitVec.truncate 32 (if acc then 1#64 else 0#64)) =
      (if (acc && (a == b)) then 1#64 else 0#64) := by rw [hr0]; exact ct_step_acc_bv acc a b
  wp_branch hnz
  · rcases xs' with _ | ⟨a2, xs''⟩
    · exfalso; simp at hnz
    · have hsub : BitVec.ofNat 64 (a :: a2 :: xs'').length - 1#64 = BitVec.ofNat 64 (a2 :: xs'').length := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
      rw [hsub, hr0']
      iApply (p062_ct_loop $isPrevLit $extraTerm rfl (ptsTo pBk c.dqBk [a] ∗ ptsTo pAbk .full [b] ∗ R)
        (a2 :: xs'') ys' (pBk + 1#64) (pAbk + 1#64) (acc && (a == b))
        (List.cons_ne_nil _ _) hlen' (by simp at hlt64 ⊢; omega) (by simp at hbndA ⊢; bv_omega) (by simp at hbndB hlen ⊢; bv_omega) ?_)
      · iFrame
      · have hbeq : ((a :: a2 :: xs'') == (b :: ys')) = ((a == b) && ((a2 :: xs'') == ys')) := rfl
        rw [Bool.and_assoc, ← hbeq]; dsimp only [P062Ctx.wp]
        iStart as [#hctx [hA' [hB' [ha [hb hR]]]]]; iApply (hk); rw [hspA, hspB]; iFrame
  · rcases xs' with _ | ⟨a2, xs''⟩
    · have hysNil : ys' = [] := List.eq_nil_of_length_eq_zero hlen'; subst hysNil
      have hbeq : (([a] : List (BitVec 8)) == [b]) = (a == b) := by
        change ((a == b) && (([] : List (BitVec 8)) == [])) = (a == b); simp
      rw [hr0', ← hbeq]; iApply (hk); rw [hspA, hspB]; iFrame
    · exfalso; simp only [AtomSep.conditionHolds_NE_subPState, bne_eq_false_iff_eq] at hnz
      have hto := congrArg BitVec.toNat hnz
      simp [BitVec.toNat_ofNat] at hto; rw [Nat.mod_eq_of_lt (by simp at hlt64; omega)] at hto; omega))

private theorem p062_ct_loop (isPrev : Bool)
    (extra : List Val)
    (hExtra : extra.length = if isPrev then 11 else 6) (R : SepProp) :
    ∀ (xs ys : List (BitVec 8)) (pBk pAbk : BitVec 64) (acc : Bool),
      xs ≠ [] → ys.length = xs.length → xs.length < 2 ^ 64 →
      pBk.toNat + xs.length ≤ 2 ^ 64 → pAbk.toNat + ys.length ≤ 2 ^ 64 →
      ((□ ctx ∗ (ptsTo pBk c.dqBk xs ∗ ptsTo pAbk .full ys ∗ R)) ⊢
        c.wp (if isPrev then 23 else 6) (.i64 (if (acc && (xs == ys)) then 1#64 else 0#64) :: extra)) →
      (□ ctx ∗ (ptsTo pBk c.dqBk xs ∗ ptsTo pAbk .full ys ∗ R)) ⊢
      c.wp (if isPrev then 22 else 5)
        ([.i64 pBk, .i64 pAbk, .i64 (BitVec.ofNat 64 xs.length), .i64 (if acc then 1#64 else 0#64)] ++ extra)
  | [], _, _, _, _, hne => absurd rfl hne
  | a :: xs', ys, pBk, pAbk, acc, _ => by
    intro hlen hlt64 hbndA hbndB hk
    rcases ys with _ | ⟨b, ys'⟩; · simp at hlen
    have hlen' : ys'.length = xs'.length := by simp at hlen; omega
    have hspA : ptsTo pBk c.dqBk (a :: xs') = (ptsTo pBk c.dqBk [a] ∗ ptsTo (pBk + 1#64) c.dqBk xs') := by
      change ptsTo pBk c.dqBk ([a] ++ xs') = _; rw [ptsTo_append (by simp at hlt64 ⊢; omega), List.length_singleton]
    have hspB : ptsTo pAbk .full (b :: ys') = (ptsTo pAbk .full [b] ∗ ptsTo (pAbk + 1#64) .full ys') := by
      change ptsTo pAbk .full ([b] ++ ys') = _; rw [ptsTo_append (by simp at hlt64 hlen ⊢; omega), List.length_singleton]
    cases isPrev with
    | false =>
      rcases extra with _ | ⟨e0, _ | ⟨e1, _ | ⟨e2, _ | ⟨e3, _ | ⟨e4, _ | ⟨e5, _ | _⟩⟩⟩⟩⟩⟩ <;> simp at hExtra
      p062_ct_step false [e0, e1, e2, e3, e4, e5]
    | true =>
      rcases extra with _ | ⟨e0, _ | ⟨e1, _ | ⟨e2, _ | ⟨e3, _ | ⟨e4, _ | ⟨e5, _ | ⟨e6, _ | ⟨e7, _ | ⟨e8, _ | ⟨e9, _ | ⟨e10, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at hExtra
      p062_ct_step true [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10]

/-! ## 3. Shared Return (`B32`), Exhausted (`B12`), Match-Promotion (`B25..B31`), & Loop (`B15..B24`) -/

private theorem p062_return_32 (paCur saCur : Nat)
    (hpa : c.pa - c.pn ≤ paCur) (hsa : c.sa - c.sln ≤ saCur) :
    (□ ctx ∗ (c.resOwn ∗ ptsTo c.bkPtr c.dqBk c.bkBs ∗ m.Heap paCur saCur ∗
      ptsToUninit (c.allocaBase 0) 1032)) ⊢
    c.wp 32 [] := by
  dsimp only [P062Ctx.wp]
  iStart as [#hctx [hres [hbk [hheap hab0]]]]
  wp_ret
  dsimp only [P062Ctx.retPost, P062Ctx.tailPost]
  iSplitR [hab0]
  · iExists paCur, saCur; iSplit; · exact ⟨hpa, hsa⟩
    iFrame
  · iSplitR []; swap; · iPureIntro
    iExact hab0

private theorem p062_ret_bool (b : Bool) (prev' : List (List (BitVec 8))) (curr' : Option ProtoSessionData)
    (paCur saCur : Nat) (hpa : c.pa - c.pn ≤ paCur) (hsa : c.sa - c.sln ≤ saCur)
    (hpm : promoteMatch c.prev c.curr c.ver c.bkBs = some (b, prev', curr')) :
    ((□ ctx ∗ (ptsTo c.sretPtr .full (leBytes64 0#64) ∗
      ptsTo (c.sretPtr + 8#64) .full [if b then 1#8 else 0#8] ∗
      ptsToUninit (c.sretPtr + 9#64) 7 ∗
      ptsTo c.bkPtr c.dqBk c.bkBs ∗ m.Heap paCur saCur ∗ ptsToUninit (c.allocaBase 0) 1032)) ∗
      SessionRecordRawOwn m.Block c.recPtr .full prev' curr') ⊢
    c.wp 32 [] := by
  iStart as [[#hctx [hs0 [hs8 [hs9 [hbk [hheap hab0]]]]]] hrec]
  iMaterialize hs9 as ⟨%pad7, %hpad7, hs9Mem⟩
  iApply (p062_return_32 c paCur saCur hpa hsa)
  dsimp only [P062Ctx.resOwn]; rw [hpm]; dsimp only [PromoteMatchingResultOwn, ptsToU64, ptsToU8]
  iSplitL []; · iExact #hctx
  iSplitR [hbk hheap hab0]; swap; · iFrame
  iSplitR [hrec]; swap; · iExact hrec
  iExists pad7; iSplit; · exact ⟨c.hsret16, hpad7⟩
  iFrame

private theorem p062_exhausted_12 (paCur saCur : Nat)
    (hpa : c.pa - c.pn ≤ paCur) (hsa : c.sa - c.sln ≤ saCur)
    (hpm : promoteMatch c.prev c.curr c.ver c.bkBs = some (false, c.prev, c.curr)) :
    (□ ctx ∗ (ptsToUninit c.sretPtr 16 ∗ SessionRecordRawOwn m.Block c.recPtr .full c.prev c.curr ∗
      ptsTo c.bkPtr c.dqBk c.bkBs ∗ m.Heap paCur saCur ∗ ptsToUninit (c.allocaBase 0) 1032)) ⊢
    c.wp 12 [.i64 c.sretPtr] := by
  dsimp only [P062Ctx.wp]; iStart as [#hctx [hsret [hrec [hbk [hheap hab0]]]]]
  iDestruct (split_sret16 c.sretPtr) with [hsret] as [hs0 [hs8 hs9]]
  wp_steps; wp_jump; iApply (p062_ret_bool c false c.prev c.curr paCur saCur hpa hsa hpm); iFrame

private theorem p062_join_ab0_1032 (a : BitVec 64) :
    (ptsToUninit a 24 ∗ ptsToUninit (a + 24#64) 320 ∗ ptsToUninit (a + 344#64) 336 ∗
      ptsToUninit (a + 680#64) 8 ∗ ptsToUninit (a + 688#64) 336 ∗ ptsToUninit (a + 1024#64) 8) ⊢
    ptsToUninit a 1032 :=
  Entails.of_eq (by close_uninit_split)

set_option hygiene false in
local macro "p062_rejoin_iter_ab0" : tactic => `(tactic| (
  iMod (forget_vec_hdr (c.allocaBase 0) _ _ _) with [ha0 ha8 ha16] as u0_24
  iMod (forget_u64 _ _) with [h680] as u680
  rw [show c.allocaBase 0 + BitVec.ofNat 64 (680 + 8) = c.allocaBase 0 + 688#64 by bv_omega]
  iDestruct (p062_join_ab0_1032 (c.allocaBase 0)) with [u0_24 ha24 ha344 u680 h688U ha1024] as hab0))

set_option hygiene false in
local macro "p062_call_prev_next" bufPtrV:term:max remV:term:max paV:term:max saV:term:max : tactic => `(tactic| (
  v2_call_c c.mcs 6 g2 g1 (previousSessionStatesNextSpec m (c.allocaBase 0 + 680#64) (c.allocaBase 0) $bufPtrV .full $remV $paV $saV)
    (previous_session_states_next_atom_ok m c.codecs (c.allocaBase 0 + 680#64) (c.allocaBase 0) $bufPtrV .full $remV $paV $saV
      c.h169_nz c.hpl c.halloc c.hsess c.hro c.hfmt c.hrt c.hm)
    stack (dsimp only [previousSessionStatesNextSpec]; exact c.prev_le)
  dsimp only [previousSessionStatesNextSpec]))

set_option hygiene false in
local macro "p062_step16_copy2" : tactic => `(tactic| (
  wp_steps
  iDestruct (Entails.rfl) with [ha0 ha8 ha16 ha24 ha664_16 h680 h688 h696 ha1024 hpCap hpBuf hpLen hpRest hcurr hsret hbk hheap hExtra] as hfr1
  p062_memcpy tail320 htail320 (c.allocaBase 0 + 344#64) (c.allocaBase 0 + 704#64) (have := c.hab0; bv_omega) (have := c.hab0; bv_omega) ha344_320 h704 ha344Mem
  iDestruct hfr1 as [ha0 ha8 ha16 ha24 ha664_16 h680 h688 h696 ha1024 hpCap hpBuf hpLen hpRest hcurr hsret hbk hheap hExtra]
  wp_steps
  wp_branch hidx_ovf; · exfalso; rw [AtomSep.conditionHolds_EQ_addPState, ofNat64_add_one_ne_zero hidx63] at hidx_ovf; cases hidx_ovf
  wp_steps
  iDestruct (Entails.rfl) with [ha0 ha8 ha16 ha664_16 h680 h688 h696 h704 ha1024 hpCap hpBuf hpLen hpRest hcurr hsret hbk hheap hExtra] as hfr2
  p062_memcpy tail320 htail320 (c.allocaBase 0 + 24#64) (c.allocaBase 0 + 344#64) (have := c.hab0; bv_omega) (have := c.hab0; bv_omega) ha24 ha344Mem ha24Mem
  iDestruct hfr2 as [ha0 ha8 ha16 ha664_16 h680 h688 h696 h704 ha1024 hpCap hpBuf hpLen hpRest hcurr hsret hbk hheap hExtra]
  wp_steps))

private structure P062Step (pb : P062PrevBuf c) where
  paCur : Nat
  saCur : Nat
  idx : Nat
  raw : List (BitVec 8)
  rem : List (List (BitVec 8))
  hprev_eq : c.prev = c.prev.take (idx + 1) ++ rem
  hidx : idx < c.prev.length
  hpa_arch : archiveCurrPhys c.curr ≤ paCur
  hsa_arch : archiveCurrSlots c.curr ≤ saCur
  hpa_out : c.pa - c.pn ≤ paCur - archiveCurrPhys c.curr
  hsa_out : c.sa - c.sln ≤ saCur - archiveCurrSlots c.curr
  hpm : promoteMatch c.prev c.curr c.ver c.bkBs = promoteMatchingLoop c.prev c.curr c.ver c.bkBs idx (raw :: rem)

private theorem p062_promote_b29 {pb : P062PrevBuf c} (st : P062Step c pb)
    (sd : ProtoSessionData) (hv : P062HeadVec c sd) (raw336 : List (BitVec 8))
    (hraw336 : raw336.length = 8 + 8 + 320)
    (hpm : promoteMatch c.prev c.curr c.ver c.bkBs =
      some (true, promoteOldPrev c.prev c.curr st.idx, some sd)) :
    (□ ctx ∗ (ptsTo (c.allocaBase 0) .full (leBytes64 (pb.bufPtr + BitVec.ofNat 64 (24 * (st.idx + 1)))) ∗
      ptsTo (c.allocaBase 0 + 8#64) .full (leBytes64 (pb.bufPtr + BitVec.ofNat 64 (24 * c.prev.length))) ∗
      ptsTo (c.allocaBase 0 + 16#64) .full (leBytes64 (BitVec.ofNat 64 (st.idx + 1))) ∗
      ptsToUninit (c.allocaBase 0 + 24#64) 320 ∗ ptsTo (c.allocaBase 0 + 344#64) .full raw336 ∗
      ptsTo (c.allocaBase 0 + 680#64) .full (leBytes64 (BitVec.ofNat 64 hv.sCap)) ∗
      ptsToUninit (c.allocaBase 0 + 688#64) 336 ∗ ptsToUninit (c.allocaBase 0 + 1024#64) 8 ∗
      (if hv.sCap = 0 then emp
       else ptsTo hv.sBuf .full sd.localIdentityPublic ∗
         ptsToUninit (hv.sBuf + BitVec.ofNat 64 sd.localIdentityPublic.length)
           (hv.sCap - sd.localIdentityPublic.length) ∗ m.Block hv.sBuf hv.sCap) ∗
      (ptsTo (c.recPtr + 32#64) .full raw336 -∗
        (ptsTo (c.recPtr + 32#64) .full
            (leBytes64 hv.sBuf ++ leBytes64 (BitVec.ofNat 64 sd.localIdentityPublic.length)) ∗
          SessionTail320Own m.Block (c.recPtr + 48#64) .full sd)) ∗
      SessionRecordRawOwn m.Block c.recPtr .full (c.prev.eraseIdx st.idx) c.curr ∗
      ptsToUninit c.sretPtr 16 ∗ ptsTo c.bkPtr c.dqBk c.bkBs ∗ m.Heap st.paCur st.saCur)) ⊢
    c.wp 29 [.i64 c.recPtr, .i64 (BitVec.ofNat 64 hv.sCap), .i64 c.sretPtr, .i64 (c.recPtr + 0x18#64)] := by
  dsimp only [P062Ctx.wp]
  iStart as [#hctx [ha0 [ha8 [ha16 [ha24 [ha344Mem [ha680 [ha688U [ha1024 [hsRest [hrelBack [hrecEr [hsret [hbk hheap]]]]]]]]]]]]]]
  iDestruct (Entails.rfl) with [ha0 ha8 ha16 ha24 ha344Mem ha680 ha688U ha1024 hsRest hrelBack hsret hbk] as hfr3
  wp_steps
  v2_call_c c.mcs 5 g1 g1 (archiveCurrentStateInnerSpec m c.recPtr (c.prev.eraseIdx st.idx) c.curr st.paCur st.saCur)
    (archive_current_state_inner_atom_ok m c.codecs c.hmemmove c.recPtr (c.prev.eraseIdx st.idx) c.curr st.paCur st.saCur
      c.hrec_nz c.hrec_al c.hpl c.halloc c.hsess c.hrt c.hm)
    stack (dsimp only [archiveCurrentStateInnerSpec]; exact c.arch_le)
  dsimp only [archiveCurrentStateInnerSpec]
  iSplitL [hrecEr hheap]
  · iSplit; · exact ⟨rfl, c.hbnd_all.1, st.hpa_arch, st.hsa_arch⟩
    iFrame
  iIntros %_rarch ⟨%pa1, %sa1, %haPure, hrecArch, hheap⟩
  obtain ⟨_, hpa1, hsa1⟩ := haPure
  dsimp only [SessionRecordRawOwn, OptSessionStructureOwn, ptsToU64]
  iDestruct hrecArch as [%_h368 [hprevVec ⟨%tail336, %htPure, hrecTag, hrecTail⟩]]
  wp_steps
  wp_branch hnone; swap; · exfalso; simp [vecNoneNicheWord] at hnone
  iDestruct hfr3 as [ha0 ha8 ha16 ha24 ha344Mem ha680 ha688U ha1024 hsRest hrelBack hsret hbk]
  iMod (forget_ptsTo htPure.2) with [hrecTail] as hrecTailU
  rw [show c.recPtr + BitVec.ofNat 64 (24 + 8) = c.recPtr + 32#64 by bv_omega]
  wp_steps
  iDestruct (Entails.rfl) with [ha0 ha8 ha16 ha24 ha680 ha688U ha1024 hsRest hrelBack hprevVec hrecTag hsret hbk hheap] as hfr4
  p062_memcpy raw336 hraw336 (c.recPtr + 32#64) (c.allocaBase 0 + 344#64)
    (have := c.hrec368; bv_omega) (have := c.hab0; bv_omega) hrecTailU ha344Mem hrecTailMem
  iDestruct hfr4 as [ha0 ha8 ha16 ha24 ha680 ha688U ha1024 hsRest hrelBack hprevVec hrecTag hsret hbk hheap]
  iDestruct (split_sret16 c.sretPtr) with [hsret] as [hs0 [hs8 hs9]]
  wp_steps; wp_jump
  iMod (forget_vec_hdr (c.allocaBase 0) _ _ _) with [ha0 ha8 ha16] as u0_24
  iMod (forget_ptsTo hraw336) with [ha344Mem] as u344
  iMod (forget_u64 _ _) with [ha680] as u680
  iDestruct (p062_join_ab0_1032 (c.allocaBase 0)) with [u0_24 ha24 u344 u680 ha688U ha1024] as hab0
  iApplyWand hrelBack hrecTailMem as hrelOut; iDestruct hrelOut as [hrecPair hrecTail320]
  iDestruct (Entails.of_eq (ptsToU64_pair_eq (c.recPtr + 32#64) hv.sBuf
      (BitVec.ofNat 64 sd.localIdentityPublic.length)).symm) with [hrecPair] as [hliBuf hliLen]
  dsimp only [ptsToU64]
  rw [show c.recPtr + 32#64 = (c.recPtr + 0x18#64) + 8#64 by bv_omega,
      show ((c.recPtr + 0x18#64) + 8#64) + 8#64 = (c.recPtr + 0x18#64) + 16#64 by bv_omega]
  iDestruct (p062_pack_vec m.Block (c.recPtr + 0x18#64) hv.sBuf hv.sCap sd.localIdentityPublic
      ⟨by have := c.hrec368; bv_omega, hv.hsLe, hv.hs63, hv.hsNe, hv.hsBnd⟩)
    with [hrecTag hliBuf hliLen hsRest] as hliOwn
  iApply (p062_ret_bool c true (promoteOldPrev c.prev c.curr st.idx) (some sd) pa1 sa1
    (by have := st.hpa_out; omega) (by have := st.hsa_out; omega) hpm)
  iSplitR [hprevVec hliOwn hrecTail320]; · iFrame
  dsimp only [SessionRecordRawOwn, OptSessionStructureOwn]
  rw [sessionStructure_eq_head_tail320, show (c.recPtr + 0x18#64) + 0x18#64 = c.recPtr + 48#64 by bv_omega]
  iSplit; · exact c.hrec368
  iSplitL [hprevVec]; · unfold promoteOldPrev; iExact hprevVec
  iSplit; · have := c.hrec368; bv_omega
  iFrame

private theorem p062_promote_match_25 {pb : P062PrevBuf c} (st : P062Step c pb)
    (sd : ProtoSessionData) (hv : P062HeadVec c sd)
    (hpm : promoteMatch c.prev c.curr c.ver c.bkBs =
      some (true, promoteOldPrev c.prev c.curr st.idx, some sd)) :
    (□ ctx ∗ (c.iterStk pb st.idx (st.idx + 1) ∗
      c.headMem sd hv ∗ SessionTail320Own m.Block (c.allocaBase 0 + 704#64) .full sd ∗
      ptsToUninit (c.allocaBase 0 + 1024#64) 8 ∗
      ptsTo c.recPtr .full (leBytes64 (BitVec.ofNat 64 pb.pCap)) ∗
      ptsTo (c.recPtr + 8#64) .full (leBytes64 pb.bufPtr) ∗
      ptsTo (c.recPtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 c.prev.length)) ∗
      RustVecU8SliceOwn m.Block pb.bufPtr .full c.prev ∗
      ptsToUninit (pb.bufPtr + BitVec.ofNat 64 (24 * c.prev.length)) (24 * (pb.pCap - c.prev.length)) ∗
      m.Block pb.bufPtr (24 * pb.pCap) ∗
      OptSessionStructureOwn m.Block (c.recPtr + 0x18#64) .full c.curr ∗
      ptsToUninit c.sretPtr 16 ∗ ptsTo c.bkPtr c.dqBk c.bkBs ∗ m.Heap st.paCur st.saCur)) ⊢
    c.wp 25 [.i64 (BitVec.ofNat 64 c.prev.length), .i64 (BitVec.ofNat 64 st.idx),
        .i64 pb.bufPtr, .i64 c.recPtr, .i64 (BitVec.ofNat 64 hv.sCap), .i64 c.sretPtr, .i64 (c.recPtr + 0x18#64)] := by
  have hp_cap_ne0 : pb.pCap ≠ 0 := by have := pb.hpLe; have := st.hidx; omega
  have hp24 := pb.hp24c; have hpLe := pb.hpLe; have hp63 := pb.hp63; have hpBnd := pb.hpBnd; have hidx := st.hidx
  dsimp only [P062Ctx.wp, P062Ctx.iterStk, P062Ctx.headMem]
  iStart as [#hctx [[ha0 [ha8 [ha16 [ha24 ha344]]]] [[ha680 [ha688 [ha696 hsRest]]] [hsTail [ha1024 [hpCap [hpBuf [hpLen [hslice [hpU [hpBlk [hcurr [hsret [hbk hheap]]]]]]]]]]]]]]
  have hrel336 := reloc_pair
    (reloc_ptsTo .full (leBytes64 hv.sBuf ++ leBytes64 (BitVec.ofNat 64 sd.localIdentityPublic.length)))
    (reloc_sessionTail320 m.Block .full sd) (c.allocaBase 0 + 688#64) (c.recPtr + 32#64)
    (by have := c.hrec368; simp only [List.length_append, AtomSep.Pure.leBytes64_length]; bv_omega)
  simp only [List.length_append, AtomSep.Pure.leBytes64_length, BitVec.add_assoc] at hrel336
  have hp688 := ptsToU64_pair_eq (c.allocaBase 0 + 688#64) hv.sBuf (BitVec.ofNat 64 sd.localIdentityPublic.length)
  simp only [ptsToU64, BitVec.add_assoc, BitVec.reduceAdd] at hp688
  iDestruct (Entails.of_eq hp688) with [ha688 ha696] as hpair688
  iDestruct (hrel336) with [hpair688 hsTail] as ⟨%raw336, %hraw336, hsrc336, hrelBack⟩
  iDestruct (Entails.rfl) with [ha0 ha8 ha16 ha24 ha680 hsRest ha1024 hpCap hpBuf hpLen hslice hpU hpBlk hcurr hsret hbk hheap hrelBack] as hfr1
  wp_steps
  p062_memcpy raw336 hraw336 (c.allocaBase 0 + 344#64) (c.allocaBase 0 + 688#64)
    (have := c.hab0; bv_omega) (have := c.hab0; bv_omega) ha344 hsrc336 ha344Mem
  wp_steps
  wp_branch hcs
  · exfalso; have := bv64_ge_of_cs (by omega) hcs
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; omega
  iDestruct hfr1 as [ha0 ha8 ha16 ha24 ha680 hsRest ha1024 hpCap hpBuf hpLen hslice hpU hpBlk hcurr hsret hbk hheap hrelBack]
  have hshl_bv : ((BitVec.ofNat 64 (c.prev.length - 1 - st.idx) +
      BitVec.ofNat 64 (c.prev.length - 1 - st.idx) <<< 1) <<< 3) =
      BitVec.ofNat 64 (24 * (c.prev.length - 1 - st.idx)) :=
    BitVec.eq_of_toNat_eq (by rw [mul24_shl_eq (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
  have hopen := slice_open_for_erase m.Block c.prev hidx pb.bufPtr (by omega) (by omega)
  dsimp only at hopen
  iDestruct (hopen) with [hslice] as ⟨%eCap, %eBuf, %tailRaw, %hePure, heCap, heBuf, heLen, htailRaw, heRest, heraseBack⟩
  obtain ⟨_, heLe, he63, heNe, heBnd, htailLen⟩ := hePure
  dsimp only [ptsToU64]
  generalize helemEq : pb.bufPtr + BitVec.ofNat 64 (24 * st.idx) = elemPtr
  wp_steps
  rw [show pb.bufPtr + BitVec.ofNat 64 st.idx * BitVec.zeroExtend 64 24#32 = pb.bufPtr + BitVec.ofNat 64 (24 * st.idx) from
    mul24_madd_eq pb.bufPtr (n := st.idx) (by omega), helemEq, add_mvn_eq_sub (by omega) hidx, hshl_bv]; wp_steps
  iDestruct (Entails.of_eq (hdr24_join_tail elemPtr (BitVec.ofNat 64 eCap) eBuf
      (BitVec.ofNat 64 c.prev[st.idx].length) tailRaw (by rw [htailLen]; omega)))
    with [heCap heBuf heLen htailRaw] as hbufMove
  iDestruct (Entails.rfl) with [ha0 ha8 ha16 ha24 ha344Mem ha680 hsrc336 hsRest ha1024 hpCap hpBuf hpLen heRest heraseBack hpU hpBlk hcurr hsret hbk hheap hrelBack] as hfr2
  v2_call_c c.mcs 3 g3 g1
    (memmoveInBufSpec elemPtr ((leBytes64 (BitVec.ofNat 64 eCap) ++ leBytes64 eBuf ++
      leBytes64 (BitVec.ofNat 64 c.prev[st.idx].length)) ++ tailRaw) 0 24)
    (c.hmemmove elemPtr _ 0 24) stack (exact Nat.zero_le _)
  dsimp only [memmoveInBufSpec]
  have hlen_mm : (BitVec.ofNat 64 (24 * (c.prev.length - 1 - st.idx))).toNat = 24 * (c.prev.length - 1 - st.idx) := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  iSplitL [hbufMove]
  · iSplit
    · exact ⟨by simp, rfl, by simp [htailLen, hlen_mm]; omega, by simp [htailLen, hlen_mm]; omega,
        by simp [hlen_mm]; omega, by simp [htailLen]; rw [← helemEq]; bv_omega⟩
    iExact hbufMove
  iIntros %_mm [hbufMoved %_hmm]
  iDestruct hfr2 as [ha0 ha8 ha16 ha24 ha344Mem ha680 hsrc336 hsRest ha1024 hpCap hpBuf hpLen heRest heraseBack hpU hpBlk hcurr hsret hbk hheap hrelBack]
  rw [hlen_mm, ← htailLen]
  have hclose := slice_close_after_erase m.Block c.prev hidx hpLe pb.bufPtr hp24 hpBnd
    (leBytes64 (BitVec.ofNat 64 eCap) ++ leBytes64 eBuf ++ leBytes64 (BitVec.ofNat 64 c.prev[st.idx].length))
    tailRaw (by simp) htailLen
  dsimp only at hclose; rw [helemEq] at hclose
  iMod (hclose) with [hbufMoved heraseBack hpU] as [hsliceEr hpUEr]
  wp_steps
  rw [ofNat64_sub_one (by omega) (by omega), ← List.length_eraseIdx_of_lt hidx]
  iMod (forget_ptsTo hraw336) with [hsrc336] as ha688U
  iDestruct (p062_pack_rec c pb (c.prev.eraseIdx st.idx) (by rw [List.length_eraseIdx_of_lt hidx]; omega) hp_cap_ne0)
    with [hpCap hpBuf hpLen hsliceEr hpUEr hpBlk hcurr] as hrecEr
  wp_branch he0
  on_goal 1 =>
    have hcap0 : eCap = 0 := (ofNat64_eq_zero_iff (by omega)).mp he0
    subst hcap0; simp only [↓reduceIte]; iClear heRest
  on_goal 2 =>
    have hcap_ne0 : eCap ≠ 0 := fun h0 => by subst h0; simp at he0
    simp only [hcap_ne0, ↓reduceIte]; iDestruct heRest as [heBs [heU heBlk]]
    wp_steps
    wp_branch hcmn; · exfalso; rw [AtomSep.conditionHolds_EQ_addPState, ofNat64_add_one_ne_zero he63] at hcmn; cases hcmn
    iMod (forget_vec_buf eBuf c.prev[st.idx] eCap heLe heBnd) with [heBs heU] as heBufU
    iDestruct (Entails.rfl) with [ha0 ha8 ha16 ha24 ha344Mem ha680 ha688U ha1024 hsRest hrelBack hrecEr hsret hbk] as hfr5
    wp_steps
    v2_call_c c.mcs 1 g3 g0 (freeBlockNoRefundSpec m.Heap m.Block eBuf eCap st.paCur st.saCur m.freeStackNeed)
      (dealloc_no_refund_in_runtime_ctx m eBuf eCap st.paCur st.saCur c.hpl c.hrt c.hm)
      stack (dsimp only [freeBlockNoRefundSpec]; exact c.free_le)
    dsimp only [freeBlockNoRefundSpec]
    iSplitL [heBufU heBlk hheap]
    · iSplit; · exact ⟨rfl, heNe⟩
      iFrame
    iIntros hheap; wp_jump
    iDestruct hfr5 as [ha0 ha8 ha16 ha24 ha344Mem ha680 ha688U ha1024 hsRest hrelBack hrecEr hsret hbk]
  all_goals
    iApply (p062_promote_b29 c st sd hv raw336 hraw336 hpm); iFrame

private theorem p062_iter_step_14 {pb : P062PrevBuf c} (st : P062Step c pb) (sd : ProtoSessionData)
    (hv : P062HeadVec c sd) (matched : Bool) (hdec : decodeSessionStructureAt 100 st.raw = some sd)
    (hv_t : (effectiveSessionVersion sd == BitVec.ofNat 32 c.ver) = true)
    (hmatch : (sd.aliceBaseKey == c.bkBs) = matched)
    (h15 : c.cont15 pb st.idx st.paCur st.saCur st.raw st.rem) :
    (□ ctx ∗ (c.iterStk pb st.idx (st.idx + 1) ∗ c.headMem sd hv ∗
      RustVecU8Own m.Block ((c.allocaBase 0 + 704#64) + 0x48#64) .full sd.aliceBaseKey ∗
      ptsTo (c.allocaBase 0 + 1008#64) .full (leBytes32 sd.sessionVersion) ∗
      P062SessionTailRest m.Block (c.allocaBase 0 + 704#64) .full sd ∗
      ptsToUninit (c.allocaBase 0 + 1024#64) 8 ∗
      c.recTail pb st.idx st.rem st.paCur st.saCur ∗ ptsTo c.bkPtr c.dqBk c.bkBs)) ⊢
    c.wp 14 [.i64 (if matched then 1#64 else 0#64), .i64 (BitVec.ofNat 64 c.prev.length),
        .i64 (BitVec.ofNat 64 st.idx), .i64 pb.bufPtr, .i64 c.recPtr, .i64 c.sretPtr,
        .i64 (BitVec.ofNat 64 hv.sCap), .i64 (c.recPtr + 0x18#64), .i64 2#64,
        .i64 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 c.ver))),
        .i64 (BitVec.ofNat 64 c.bkBs.length), .i64 c.bkPtr] := by
  have hp_cap_ne0 : pb.pCap ≠ 0 := by have := pb.hpLe; have := st.hidx; omega
  have htail_focus := sessionTail320_focus_abk_ver m.Block (c.allocaBase 0 + 704#64) .full sd
  dsimp only [P062Ctx.wp, P062Ctx.iterStk, P062Ctx.headMem, P062Ctx.recTail]
  iStart as [#hctx [[ha0 [ha8 [ha16 [ha24 ha344]]]] [[h680 [h688 [h696 hsRest]]] [habk [hver [htailRest [ha1024 [[hpCap [hpBuf [hpLen [hpRest [hcurr [hsret hheap]]]]]] hbk]]]]]]]]
  wp_steps
  p062_call_bb rbb hrbb
  wp_branch hnz
  · have hm_t : matched = true := by
      cases matched with | true => rfl | false => exfalso; rw [hrbb] at hnz; revert hnz; decide
    subst hm_t
    have hsm_t : sessionMatches c.ver c.bkBs sd = true := by dsimp only [sessionMatches]; rw [hv_t, hmatch]; rfl
    have hpm_t : promoteMatch c.prev c.curr c.ver c.bkBs =
        some (true, promoteOldPrev c.prev c.curr st.idx, some sd) := by
      rw [st.hpm]; dsimp only [promoteMatchingLoop]; rw [hdec]; dsimp only; rw [hsm_t]; rfl
    rw [show c.allocaBase 0 + BitVec.ofNat 64 (704 + 72) = (c.allocaBase 0 + 704#64) + 0x48#64 by bv_omega]
    iApply (ipm_grab (P := SessionTail320Own m.Block (c.allocaBase 0 + 704#64) .full sd))
    iSplitR [ha0 ha8 ha16 ha24 ha344 h680 h688 h696 hsRest ha1024 hpCap hpBuf hpLen hpRest hcurr hsret hbk hheap]
    · rw [htail_focus, show (c.allocaBase 0 + 704#64) + 0x130#64 = c.allocaBase 0 + 1008#64 by bv_omega]
      dsimp only [ptsToU32]; iFrame
    iIntros hsTail
    simp only [hp_cap_ne0, ↓reduceIte]; iDestruct hpRest as [hsl1 [hsl2 [hpU hpBlk]]]
    iDestruct (p062_join_prev c pb st.idx st.rem st.hprev_eq st.hidx) with [hsl1 hsl2] as hsliceAll
    iApply (p062_promote_match_25 c st sd hv hpm_t)
    dsimp only [P062Ctx.iterStk, P062Ctx.headMem]; iFrame
  · have hm_f : matched = false := by
      cases matched with | false => rfl | true => exfalso; rw [hrbb] at hnz; revert hnz; decide
    subst hm_f
    have hsm_f : sessionMatches c.ver c.bkBs sd = false := by dsimp only [sessionMatches]; rw [hv_t, hmatch]; rfl
    rw [show c.allocaBase 0 + BitVec.ofNat 64 (704 + 72) = (c.allocaBase 0 + 704#64) + 0x48#64 by bv_omega]
    iDestruct (p062_pack_ss680 m.Block (c.allocaBase 0) hv.sBuf hv.sCap sd hv.hs344 hv.hs24 hv.hsLe hv.hs63 hv.hsNe hv.hsBnd)
      with [h680 h688 h696 hsRest habk hver htailRest] as hsd
    iApply (h15 sd hdec hsm_f); dsimp only [P062Ctx.iterStk, P062Ctx.recTail]; iFrame

set_option hygiene false in
local macro "p062_abk_cmp_body" abkPtr:term:max abk8:term:max abk16:term:max isPrev:ident
    extra:term:max frRest:term:max onNe:tactic onEmpty:tactic onDone:tactic : tactic => `(tactic| (
  iDestruct (unpack_vec_u8 m.Block ($abkPtr) sd.aliceBaseKey)
    with [habk] as ⟨%aCap, %aBuf, %haPure, haCap, haBuf, haLen, haRest⟩
  obtain ⟨ha24, haLe, ha63, haNe, haBnd⟩ := haPure
  have hpack_abk := p062_pack_vec m.Block ($abkPtr) aBuf aCap sd.aliceBaseKey ⟨ha24, haLe, ha63, haNe, haBnd⟩
  rw [show ($abkPtr) + 8#64 = $abk8 by bv_omega, show ($abkPtr) + 16#64 = $abk16 by bv_omega] at hpack_abk ⊢
  wp_steps
  wp_branch hlen_ne
  · have hneq : sd.aliceBaseKey.length ≠ c.bkBs.length := fun heq => by simp [heq] at hlen_ne
    have hbf : (sd.aliceBaseKey == c.bkBs) = false := beq_false_of_ne fun h => hneq (congrArg List.length h)
    iDestruct (hpack_abk) with [haCap haBuf haLen haRest] as habk
    $onNe
  · have hlen_eq : sd.aliceBaseKey.length = c.bkBs.length :=
      (bv64_eq_of_not_ne (by have := c.hbk63; omega) (by omega) hlen_ne).symm
    wp_branch hlen0
    · have hb0 : c.bkBs.length = 0 := (ofNat64_eq_zero_iff (by have := c.hbk63; omega)).mp hlen0
      have hbt : (sd.aliceBaseKey == c.bkBs) = true := by
        rw [List.eq_nil_of_length_eq_zero (by omega : sd.aliceBaseKey.length = 0), List.eq_nil_of_length_eq_zero hb0]; rfl
      iDestruct (hpack_abk) with [haCap haBuf haLen haRest] as habk
      $onEmpty
    · have hpos : 0 < c.bkBs.length := by by_contra h0; simp [show c.bkBs.length = 0 by omega] at hlen0
      have haCap_ne0 : aCap ≠ 0 := by omega
      simp only [haCap_ne0, ↓reduceIte]; iDestruct haRest as [haBs [haU haBlk]]
      wp_steps; wp_jump
      let fr : SepProp :=
        ($frRest) ∗ ptsTo ($abkPtr) .full (leBytes64 (BitVec.ofNat 64 aCap)) ∗
        ptsTo ($abk8) .full (leBytes64 aBuf) ∗
        ptsTo ($abk16) .full (leBytes64 (BitVec.ofNat 64 sd.aliceBaseKey.length)) ∗
        ptsToUninit (aBuf + BitVec.ofNat 64 sd.aliceBaseKey.length) (aCap - sd.aliceBaseKey.length) ∗ m.Block aBuf aCap
      iApply (p062_ct_loop c $isPrev ($extra) rfl fr
        c.bkBs sd.aliceBaseKey c.bkPtr aBuf true (List.ne_nil_of_length_pos hpos) hlen_eq
        (by have := c.hbk63; omega) c.hbk_bnd (by omega) ?_)
      · dsimp only [fr]; iFrame
      · dsimp only [fr, P062Ctx.wp]
        iStart as [#hctx [hbk [haBs [hfrRest [haCap [haBuf [haLen [haU haBlk]]]]]]]]
        wp_jump; rw [Bool.true_and, list_beq_symm]
        simp only [haCap_ne0, ↓reduceIte] at hpack_abk
        iDestruct (hpack_abk) with [haCap haBuf haLen haBs haU haBlk] as habk
        $onDone))

private theorem p062_iter_step_19 {pb : P062PrevBuf c} (st : P062Step c pb) (sd : ProtoSessionData)
    (hv : P062HeadVec c sd) (hdec : decodeSessionStructureAt 100 st.raw = some sd)
    (hv_t : (effectiveSessionVersion sd == BitVec.ofNat 32 c.ver) = true)
    (h15 : c.cont15 pb st.idx st.paCur st.saCur st.raw st.rem) :
    (□ ctx ∗ (c.iterStk pb st.idx (st.idx + 1) ∗ c.headMem sd hv ∗
      RustVecU8Own m.Block (c.allocaBase 0 + 776#64) .full sd.aliceBaseKey ∗
      ptsTo (c.allocaBase 0 + 1008#64) .full (leBytes32 sd.sessionVersion) ∗
      P062SessionTailRest m.Block (c.allocaBase 0 + 704#64) .full sd ∗
      ptsToUninit (c.allocaBase 0 + 1024#64) 8 ∗
      c.recTail pb st.idx st.rem st.paCur st.saCur ∗ ptsTo c.bkPtr c.dqBk c.bkBs)) ⊢
    c.wp 19 [.i64 (BitVec.ofNat 64 c.bkBs.length), .i64 (BitVec.ofNat 64 c.prev.length),
        .i64 (BitVec.ofNat 64 st.idx), .i64 c.bkPtr, .i64 pb.bufPtr, .i64 c.recPtr, .i64 c.sretPtr,
        .i64 (BitVec.ofNat 64 hv.sCap), .i64 (c.recPtr + 0x18#64), .i64 2#64,
        .i64 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 c.ver)))] := by
  dsimp only [P062Ctx.wp]
  iStart as [#hctx [hstk [hhead [habk [hver [htailRest [ha1024 [hrecTail hbk]]]]]]]]
  p062_abk_cmp_body (c.allocaBase 0 + 776#64) (c.allocaBase 0 + 784#64) (c.allocaBase 0 + 792#64) true
    [.i64 (BitVec.ofNat 64 c.prev.length), .i64 (BitVec.ofNat 64 st.idx), .i64 pb.bufPtr, .i64 c.recPtr, .i64 c.sretPtr,
     .i64 (BitVec.ofNat 64 hv.sCap), .i64 (c.recPtr + 0x18#64), .i64 2#64,
     .i64 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 c.ver))),
     .i64 (BitVec.ofNat 64 c.bkBs.length), .i64 c.bkPtr]
    (c.iterStk pb st.idx (st.idx + 1) ∗ c.headMem sd hv ∗
      ptsTo (c.allocaBase 0 + 1008#64) .full (leBytes32 sd.sessionVersion) ∗
      P062SessionTailRest m.Block (c.allocaBase 0 + 704#64) .full sd ∗
      ptsToUninit (c.allocaBase 0 + 1024#64) 8 ∗ c.recTail pb st.idx st.rem st.paCur st.saCur)
    (rw [hlen_ne]; iApply (p062_iter_step_14 c st sd hv false hdec hv_t hbf h15)
     rw [show (c.allocaBase 0 + 704#64) + 0x48#64 = c.allocaBase 0 + 776#64 by bv_omega]; iFrame)
    (rw [hlen_ne]; iApply (p062_iter_step_14 c st sd hv true hdec hv_t hbt h15)
     rw [show (c.allocaBase 0 + 704#64) + 0x48#64 = c.allocaBase 0 + 776#64 by bv_omega]; iFrame)
    (iDestruct hfrRest as [hstk [hhead [hver [htailRest [ha1024 hrecTail]]]]]
     iApply (p062_iter_step_14 c st sd hv (sd.aliceBaseKey == c.bkBs) hdec hv_t rfl h15)
     rw [show (c.allocaBase 0 + 704#64) + 0x48#64 = c.allocaBase 0 + 776#64 by bv_omega]; iFrame)

private theorem p062_iter_step_16_none {pb : P062PrevBuf c} (st : P062Step c pb) (headWord : BitVec 64)
    (hpa_base : c.pa - c.pn ≤ st.paCur) (hsa_base : c.sa - c.sln ≤ st.saCur)
    (hdec : decodeSessionStructureAt 100 st.raw = none) :
    (□ ctx ∗ (c.iterStk pb st.idx st.idx ∗
      P062StepOut m.Block (c.allocaBase 0) headWord none ∗
      ptsToUninit (c.allocaBase 0 + 1024#64) 8 ∗
      c.recTail pb st.idx st.rem st.paCur st.saCur ∗ ptsTo c.bkPtr c.dqBk c.bkBs)) ⊢
    c.wp 16 (.i64 headWord :: c.b15Args pb) := by
  rcases st with ⟨paCur, saCur, idx, raw, rem, hprev_eq, hidx, _, _, _, _, hpm⟩
  have hp_cap_ne0 : pb.pCap ≠ 0 := by have := pb.hpLe; omega
  have hidx63 : idx < 2 ^ 63 := by have := pb.hpLe; have := pb.hp63; omega
  dsimp only [P062Ctx.wp, P062Ctx.iterStk, P062Ctx.recTail, P062Ctx.b15Args]
  iStart as [#hctx [[ha0 [ha8 [ha16 [ha24 ha344]]]] [hstep [ha1024 [[hpCap [hpBuf [hpLen [hpRest [hcurr [hsret hheap]]]]]] hbk]]]]]
  iDestruct (split_344 (c.allocaBase 0)) with [ha344] as [ha344_320 ha664_16]
  dsimp only [P062StepOut, PrevIterNextOutOwn, ptsToU64]
  iDestruct hstep as [%hhead ⟨%sPtr, %sBs, %tail320, %hsPure, h680, h688, h696, h704, hstr⟩]
  subst hhead; obtain ⟨hsnz, hslt63, hsbnd, htail320⟩ := hsPure
  rw [show (c.allocaBase 0 + 680#64) + 8#64 = c.allocaBase 0 + 688#64 by bv_omega,
      show (c.allocaBase 0 + 680#64) + 16#64 = c.allocaBase 0 + 696#64 by bv_omega,
      show (c.allocaBase 0 + 680#64) + 24#64 = c.allocaBase 0 + 704#64 by bv_omega]
  iDestruct (Entails.rfl) with [hstr] as hExtra
  p062_step16_copy2
  iDestruct hExtra as hstr
  wp_branch hnone; swap; · exfalso; simp [vecNoneNicheWord] at hnone
  wp_steps; wp_jump
  iMod (forget_ptsTo htail320) with [ha24Mem] as u24; iMod (forget_ptsTo htail320) with [ha344Mem] as u344
  rw [show c.allocaBase 0 + 688#64 = (c.allocaBase 0 + 680#64) + 8#64 by bv_omega,
      show c.allocaBase 0 + 696#64 = (c.allocaBase 0 + 680#64) + 16#64 by bv_omega]
  iMod (forget_vec_hdr (c.allocaBase 0 + 680#64) _ _ _) with [h680 h688 h696] as u680_24
  iMod (forget_ptsTo htail320) with [h704] as u704
  iDestruct (join_344 (c.allocaBase 0)) with [u344 ha664_16] as u344_336
  iMod (forget_vec_hdr (c.allocaBase 0) _ _ _) with [ha0 ha8 ha16] as u0_24
  iDestruct (Entails.of_eq (by close_uninit_split :
    (ptsToUninit (c.allocaBase 0) 24 ∗ ptsToUninit (c.allocaBase 0 + 24#64) 320 ∗
      ptsToUninit (c.allocaBase 0 + 344#64) 336 ∗ ptsToUninit (c.allocaBase 0 + 680#64) 24 ∗
      ptsToUninit (c.allocaBase 0 + 704#64) 320 ∗ ptsToUninit (c.allocaBase 0 + 1024#64) 8) =
    ptsToUninit (c.allocaBase 0) 1032)) with [u0_24 u24 u344_336 u680_24 u704 ha1024] as hab0
  simp only [hp_cap_ne0, ↓reduceIte]; iDestruct hpRest as [hsl1 [hsl2 [hpU hpBlk]]]
  iDestruct (p062_join_prev c pb idx rem hprev_eq hidx) with [hsl1 hsl2] as hsliceAll
  iDestruct (p062_pack_rec c pb c.prev pb.hpLe hp_cap_ne0)
    with [hpCap hpBuf hpLen hsliceAll hpU hpBlk hcurr] as hrec
  iApply (p062_return_32 c paCur saCur hpa_base hsa_base)
  dsimp only [P062Ctx.resOwn]
  rw [show promoteMatch c.prev c.curr c.ver c.bkBs = none by rw [hpm]; dsimp only [promoteMatchingLoop]; rw [hdec]]
  dsimp only; iSplitL []; · iExact #hctx
  iSplitR [hbk hheap hab0]; swap; · iFrame
  iExists c.prev, c.curr; iSplitR [hrec]; swap; · iExact hrec
  dsimp only [PromoteMatchingResultOwn, ptsToU64]
  iExists sPtr, sBs; iSplit; · exact ⟨c.hsret16, hsnz, hslt63, hsbnd⟩
  iFrame

private theorem p062_iter_step_16 {pb : P062PrevBuf c} (st : P062Step c pb) (headWord : BitVec 64)
    (hpa_base : c.pa - c.pn ≤ st.paCur) (hsa_base : c.sa - c.sln ≤ st.saCur)
    (h15 : c.cont15 pb st.idx st.paCur st.saCur st.raw st.rem) :
    (□ ctx ∗ (c.iterStk pb st.idx st.idx ∗
      P062StepOut m.Block (c.allocaBase 0) headWord (decodeSessionStructureAt 100 st.raw) ∗
      ptsToUninit (c.allocaBase 0 + 1024#64) 8 ∗
      c.recTail pb st.idx st.rem st.paCur st.saCur ∗ ptsTo c.bkPtr c.dqBk c.bkBs)) ⊢
    c.wp 16 (.i64 headWord :: c.b15Args pb) := by
  have hidx63 : st.idx < 2 ^ 63 := by have := pb.hpLe; have := pb.hp63; have := st.hidx; omega
  cases hdec : decodeSessionStructureAt 100 st.raw with
  | none => exact p062_iter_step_16_none c st headWord hpa_base hsa_base hdec
  | some sd =>
    dsimp only [P062Ctx.wp, P062Ctx.iterStk, P062Ctx.recTail, P062Ctx.b15Args]
    iStart as [#hctx [[ha0 [ha8 [ha16 [ha24 ha344]]]] [hstep [ha1024 [[hpCap [hpBuf [hpLen [hpRest [hcurr [hsret hheap]]]]]] hbk]]]]]
    iDestruct (split_344 (c.allocaBase 0)) with [ha344] as [ha344_320 ha664_16]
    dsimp only [P062StepOut]
    iDestruct hstep as ⟨%sCap, %sBuf, %hsPure, h680, h688, h696, hsRest, hsTail⟩
    obtain ⟨hhead, hs344, hs24, hsLe, hs63, hsNe, hsBnd⟩ := hsPure; subst hhead
    let hv : P062HeadVec c sd := ⟨sBuf, sCap, hs344, hs24, hsLe, hs63, hsNe, hsBnd⟩
    iDestruct (reloc_sessionTail320 m.Block .full sd (c.allocaBase 0 + 704#64) (c.allocaBase 0 + 704#64) (by have := c.hab0; bv_omega))
      with [hsTail] as ⟨%tail320, %htail320, h704, htailBack⟩
    iDestruct (Entails.rfl) with [hsRest htailBack] as hExtra
    p062_step16_copy2
    iDestruct hExtra as [hsRest htailBack]
    wp_branch hnone; · exfalso; rw [AtomSep.conditionHolds_EQ_addPState, ofNat64_add_one_ne_zero hs63] at hnone; cases hnone
    iMod (forget_ptsTo htail320) with [h704] as h704U
    wp_steps
    iDestruct (Entails.rfl) with [ha0 ha8 ha16 ha1024 hpCap hpBuf hpLen hpRest hcurr hsret hbk hheap] as hfrOuter
    iDestruct (Entails.rfl) with [ha344Mem ha664_16 h680 h688 h696 hsRest htailBack] as hfr3
    p062_memcpy tail320 htail320 (c.allocaBase 0 + 704#64) (c.allocaBase 0 + 24#64) (have := c.hab0; bv_omega) (have := c.hab0; bv_omega) h704U ha24Mem h704Mem
    iDestruct hfr3 as [ha344Mem ha664_16 h680 h688 h696 hsRest htailBack]
    iMod (forget_ptsTo htail320) with [ha24Mem] as ha24U
    iMod (forget_ptsTo htail320) with [ha344Mem] as ha344_320
    iDestruct (join_344 (c.allocaBase 0)) with [ha344_320 ha664_16] as ha344U
    iApplyWand htailBack h704Mem as hsTail
    have htail_focus := sessionTail320_focus_abk_ver m.Block (c.allocaBase 0 + 704#64) .full sd
    iDestruct (Entails.of_eq htail_focus) with [hsTail] as [habk [hver htailRest]]
    dsimp only [ptsToU32]
    rw [show (c.allocaBase 0 + 704#64) + 0x130#64 = c.allocaBase 0 + 1008#64 by bv_omega,
        ofNat64_add_one (by omega)]
    wp_steps
    iDestruct hfrOuter as [ha0 ha8 ha16 ha1024 hpCap hpBuf hpLen hpRest hcurr hsret hbk hheap]
    rw [tr32_zext64_tr32_ofNat]
    wp_branch hver_ne
    · have hsm_f : sessionMatches c.ver c.bkBs sd = false := by
        dsimp only [sessionMatches]; rw [effVer_ne_eq hver_ne]; rfl
      rw [show c.allocaBase 0 + BitVec.ofNat 64 (704 + 72) = (c.allocaBase 0 + 704#64) + 0x48#64 by bv_omega]
      iDestruct (p062_pack_ss680 m.Block (c.allocaBase 0) sBuf sCap sd hs344 hs24 hsLe hs63 hsNe hsBnd)
        with [h680 h688 h696 hsRest habk hver htailRest] as hsd
      iApply (h15 sd hdec hsm_f); dsimp only [P062Ctx.iterStk, P062Ctx.recTail]; iFrame
    · rw [show c.allocaBase 0 + BitVec.ofNat 64 (704 + 72) = c.allocaBase 0 + 776#64 by bv_omega]
      iApply (p062_iter_step_19 c st sd hv hdec (effVer_ne_eq hver_ne) h15)
      dsimp only [hv, P062Ctx.iterStk, P062Ctx.headMem, P062Ctx.recTail]; iFrame

set_option hygiene false in
local macro "p062_b15_advance" remV:term:max : tactic => `(tactic| (
  have hp_cap_ne0 : pb.pCap ≠ 0 := by have := pb.hpLe; omega
  have htake_len : (c.prev.take (idx + 1)).length = idx + 1 := List.length_take_of_le (by omega)
  have hlen_rem : c.prev.length = (idx + 1) + ($remV).length := by
    have := congrArg List.length hprev_eq; rw [List.length_append, htake_len] at this; exact this
  have hmax_pL := Nat.le_max_left (archiveCurrPhys c.curr) (promoteMatchLoopPhys c.curr $remV)
  have hmax_pR := Nat.le_max_right (archiveCurrPhys c.curr) (promoteMatchLoopPhys c.curr $remV)
  have hmax_sL := Nat.le_max_left (archiveCurrSlots c.curr) (promoteMatchLoopSlots c.curr $remV)
  have hmax_sR := Nat.le_max_right (archiveCurrSlots c.curr) (promoteMatchLoopSlots c.curr $remV)
  refine p062_iter_step_16 c
    ⟨paCur, saCur, idx, raw, $remV, hprev_eq, hidx,
      Nat.le_trans hmax_pL hpa_in, Nat.le_trans hmax_sL hsa_in,
      Nat.le_trans hpa_out (Nat.sub_le_sub_left hmax_pL paCur),
      Nat.le_trans hsa_out (Nat.sub_le_sub_left hmax_sL saCur), hpm⟩
    headWord (by dsimp only; omega) (by dsimp only; omega) fun sd hdec hsm_f => ?_
  have hpm_rem : promoteMatch c.prev c.curr c.ver c.bkBs =
      promoteMatchingLoop c.prev c.curr c.ver c.bkBs (idx + 1) $remV := by
    rw [hpm]; dsimp only [promoteMatchingLoop]; rw [hdec]; dsimp only; rw [hsm_f]; rfl
  dsimp only [P062Ctx.wp, P062Ctx.iterStk, P062Ctx.recTail, P062Ctx.b15Args]
  iStart as [#hctx [[ha0 [ha8 [ha16 [ha24 ha344]]]] [hsd [ha1024 [[hpCap [hpBuf [hpLen [hpRest [hcurr [hsret hheap]]]]]] hbk]]]]]
  simp only [hp_cap_ne0, ↓reduceIte]; iDestruct hpRest as [hsl1 [hsl2 [hpU hpBlk]]]
  iDestruct (Entails.rfl) with [ha0 ha8 ha16 ha24 ha344 ha1024 hpCap hpBuf hpLen hsl1 hsl2 hpU hpBlk hcurr hsret hbk] as hfr1
  wp_steps
  v2_call_c c.mcs 4 g1 g0 (dropGlueSessionStructureSpec m.Heap m.Block (c.allocaBase 0 + 680#64) sd paCur saCur m.freeStackNeed)
    (drop_glue_session_structure_atom_ok m (c.allocaBase 0 + 680#64) sd paCur saCur c.hpl c.halloc c.hrt c.hm)
    stack (dsimp only [dropGlueSessionStructureSpec]; exact c.drop_ss_le)
  dsimp only [dropGlueSessionStructureSpec]
  iSplitL [hsd hheap]
  · iSplit; · rfl
    iFrame
  iIntros [ha680U hheap]
  iDestruct hfr1 as [ha0 ha8 ha16 ha24 ha344 ha1024 hpCap hpBuf hpLen hsl1 hsl2 hpU hpBlk hcurr hsret hbk]
  have hend_eq : (pb.bufPtr + BitVec.ofNat 64 (24 * (idx + 1))) + BitVec.ofNat 64 (24 * ($remV).length) =
      pb.bufPtr + BitVec.ofNat 64 (24 * c.prev.length) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 24 * (idx + 1) + 24 * ($remV).length = 24 * c.prev.length by omega]
  have hcur_bnd : (pb.bufPtr + BitVec.ofNat 64 (24 * (idx + 1))).toNat + 24 * ($remV).length ≤ 2 ^ 64 := by
    by_cases hrem0 : ($remV).length = 0
    · rw [hrem0]; simp only [Nat.mul_zero, Nat.add_zero]; exact Nat.le_of_lt (BitVec.isLt _)
    · have := pb.hpLe; have := pb.hpBnd; have hle_cap : 24 * (idx + 1) + 24 * ($remV).length ≤ 24 * pb.pCap := by omega
      bv_omega
  have hpnb : PrevNextBounded ($remV) := by
    rcases hremEq : ($remV) with _ | ⟨r', rs'⟩
    · trivial
    · exact c.hbnd_all.2 r' (by rw [hprev_eq, hremEq]; simp)
  have hpa_rem : promoteMatchLoopPhys c.curr ($remV) ≤ paCur := Nat.le_trans hmax_pR hpa_in
  have hsa_rem : promoteMatchLoopSlots c.curr ($remV) ≤ saCur := Nat.le_trans hmax_sR hsa_in
  have hpn_rem : prevNextPhys ($remV) ≤ paCur := by
    rcases hremEq : ($remV) with _ | ⟨r', rs'⟩
    · exact Nat.zero_le _
    · rw [hremEq] at hpa_rem; dsimp only [prevNextPhys, promoteMatchLoopPhys] at hpa_rem ⊢; omega
  have hsn_rem : prevNextSlots ($remV) ≤ saCur := by
    rcases hremEq : ($remV) with _ | ⟨r', rs'⟩
    · exact Nat.zero_le _
    · rw [hremEq] at hsa_rem; dsimp only [prevNextSlots, promoteMatchLoopSlots] at hsa_rem ⊢; omega
  iDestruct (Entails.rfl) with [ha16 ha24 ha344 ha1024 hpCap hpBuf hpLen hsl1 hpU hpBlk hcurr hsret hbk] as hfr2
  wp_steps
  p062_call_prev_next (pb.bufPtr + BitVec.ofNat 64 (24 * (idx + 1))) ($remV) paCur saCur
  iSplitL [ha680U ha0 ha8 hsl2 hheap]
  · iSplit
    · exact ⟨rfl, rfl, by have := c.hab0; bv_omega, by have := c.hab0; omega,
        by have := pb.hpLe; have := pb.hp24c; omega, hcur_bnd, hpnb, hpn_rem, hsn_rem⟩
    dsimp only [ptsToU64]; rw [hend_eq]; iFrame
  iIntros %_rnext ⟨%paN, %saN, %hnextPure, h680Out, ha0, ha8, hslOut, hheap⟩
  obtain ⟨hpaN, hsaN⟩ := hnextPure
  iDestruct hfr2 as [ha16 ha24 ha344 ha1024 hpCap hpBuf hpLen hsl1 hpU hpBlk hcurr hsret hbk]
  dsimp only [ptsToU64]; rw [hend_eq]))

private theorem p062_iter_loop (pb : P062PrevBuf c) (rem : List (List (BitVec 8))) :
    ∀ (raw : List (BitVec 8)) (idx paCur saCur : Nat) (headWord : BitVec 64),
      c.prev = c.prev.take (idx + 1) ++ rem → idx < c.prev.length →
      Nat.max (archiveCurrPhys c.curr) (promoteMatchLoopPhys c.curr rem) ≤ paCur →
      Nat.max (archiveCurrSlots c.curr) (promoteMatchLoopSlots c.curr rem) ≤ saCur →
      c.pa - c.pn ≤ paCur - Nat.max (archiveCurrPhys c.curr) (promoteMatchLoopPhys c.curr rem) →
      c.sa - c.sln ≤ saCur - Nat.max (archiveCurrSlots c.curr) (promoteMatchLoopSlots c.curr rem) →
      promoteMatch c.prev c.curr c.ver c.bkBs = promoteMatchingLoop c.prev c.curr c.ver c.bkBs idx (raw :: rem) →
      (□ ctx ∗ (c.iterStk pb idx idx ∗
        P062StepOut m.Block (c.allocaBase 0) headWord (decodeSessionStructureAt 100 raw) ∗
        ptsToUninit (c.allocaBase 0 + 1024#64) 8 ∗
        c.recTail pb idx rem paCur saCur ∗ ptsTo c.bkPtr c.dqBk c.bkBs)) ⊢
      c.wp 16 (.i64 headWord :: c.b15Args pb) := by
  induction rem with
  | nil =>
    intro raw idx paCur saCur headWord hprev_eq hidx hpa_in hsa_in hpa_out hsa_out hpm
    p062_b15_advance ([] : List (List (BitVec 8)))
    dsimp only [PrevIterNextOutOwn, ptsToU64, RustVecU8SliceOwn]
    iDestruct h680Out as [h680 h688U]; iClear hslOut
    wp_steps
    wp_branch heq2; swap; · exfalso; simp [prevIterNoneWord] at heq2
    p062_rejoin_iter_ab0
    have htake_all : c.prev.take (idx + 1) = c.prev := by conv_rhs => rw [hprev_eq]; simp
    rw [htake_all]
    iDestruct (p062_pack_rec c pb c.prev pb.hpLe hp_cap_ne0)
      with [hpCap hpBuf hpLen hsl1 hpU hpBlk hcurr] as hrec
    iApply (p062_exhausted_12 c paN saN (by dsimp only [prevNextPhys] at hpaN; omega)
      (by dsimp only [prevNextSlots] at hsaN; omega) hpm_rem); iFrame
  | cons rawNext remNext ih =>
    intro raw idx paCur saCur headWord hprev_eq hidx hpa_in hsa_in hpa_out hsa_out hpm
    p062_b15_advance (rawNext :: remNext)
    dsimp only [RustVecU8SliceOwn]; iDestruct hslOut as [hrawVec hslRem]
    have hnext_ptr : (pb.bufPtr + BitVec.ofNat 64 (24 * (idx + 1))) + 24#64 = pb.bufPtr + BitVec.ofNat 64 (24 * (idx + 2)) := by
      rw [BitVec.add_assoc, show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl,
          ← BitVec.ofNat_add, show 24 * (idx + 1) + 24 = 24 * (idx + 2) by omega]
    have htake_next : c.prev.take (idx + 2) = c.prev.take (idx + 1) ++ [rawNext] := by
      have hlt : idx + 1 < c.prev.length := by simp at hlen_rem; omega
      rw [List.take_succ_eq_append_getElem hlt]
      have hget : c.prev[idx + 1] =
          (c.prev.take (idx + 1) ++ rawNext :: remNext)[idx + 1]'(by rw [← hprev_eq]; exact hlt) := by congr 1
      rw [hget, List.getElem_append_right (by rw [htake_len])]; simp [htake_len]
    have hprev_next : c.prev = c.prev.take (idx + 2) ++ remNext := by rw [htake_next, List.append_assoc]; exact hprev_eq
    rw [hnext_ptr]
    iDestruct (show (RustVecU8SliceOwn m.Block pb.bufPtr .full (c.prev.take (idx + 1)) ∗
        RustVecU8Own m.Block (pb.bufPtr + BitVec.ofNat 64 (24 * (idx + 1))) .full rawNext) ⊢
        RustVecU8SliceOwn m.Block pb.bufPtr .full (c.prev.take (idx + 2)) by
      have ha := rustVecU8SliceOwn_append m.Block .full (c.prev.take (idx + 1)) [rawNext] pb.bufPtr
        (by have := pb.hpLe; have := pb.hp24c; rw [htake_len]; omega)
      rw [htake_len, ← htake_next] at ha; dsimp only [RustVecU8SliceOwn] at ha
      rw [AtomSep.sepConj_emp] at ha; exact Entails.of_eq ha.symm) with [hsl1 hrawVec] as hslNext
    iDestruct (p062_prevNext_to_stepOut m.Block (c.allocaBase 0) rawNext)
      with [h680Out] as ⟨%headWordN, %hne2N, h680, hstepBack⟩
    wp_steps
    wp_branch heq2; · exfalso; rw [AtomSep.conditionHolds_EQ_addPState, hne2N] at heq2; cases heq2
    iApplyWand hstepBack h680 as hstepN
    dsimp only [promoteMatchLoopPhys, promoteMatchLoopSlots, prevNextPhys, prevNextSlots] at hpa_rem hsa_rem hpa_out hsa_out hpaN hsaN
    have hmP : Nat.max (archiveCurrPhys c.curr) (SessionRecord1.prevSessionDecodePhys rawNext +
        Nat.max (archiveCurrPhys c.curr) (promoteMatchLoopPhys c.curr remNext)) = _ :=
      Nat.max_eq_right (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_add_left _ _))
    have hmS : Nat.max (archiveCurrSlots c.curr) (SessionRecord1.prevSessionDecodeSlots rawNext +
        Nat.max (archiveCurrSlots c.curr) (promoteMatchLoopSlots c.curr remNext)) = _ :=
      Nat.max_eq_right (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_add_left _ _))
    rw [hmP] at hpa_out; rw [hmS] at hsa_out
    iApply (ih rawNext (idx + 1) paN saN headWordN hprev_next (by simp at hlen_rem; omega)
      (by omega) (by omega) (by omega) (by omega) hpm_rem)
    dsimp only [P062Ctx.iterStk, P062Ctx.recTail]; simp only [hp_cap_ne0, ↓reduceIte]; iFrame

/-! ## 4. Entry Dispatch (`B0`, `B11`) & Top-Level Atom/Symbol Contracts (`P062`) -/

private theorem p062_start_iter_11 (hpa_in : c.pn ≤ c.pa) (hsa_in : c.sln ≤ c.sa)
    (hpm_loop : promoteMatch c.prev c.curr c.ver c.bkBs = promoteMatchingLoop c.prev c.curr c.ver c.bkBs 0 c.prev) :
    (□ ctx ∗ (ptsToUninit c.sretPtr 16 ∗ RustVecVecU8Own m.Block c.recPtr .full c.prev ∗
      OptSessionStructureOwn m.Block (c.recPtr + 0x18#64) .full c.curr ∗
      ptsTo c.bkPtr c.dqBk c.bkBs ∗ m.Heap c.pa c.sa ∗ ptsToUninit (c.allocaBase 0) 1032)) ⊢
    c.wp 11 [.i64 c.recPtr, .i64 c.sretPtr, .i64 (c.recPtr + 0x18#64),
        .i64 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 c.ver))),
        .i64 (BitVec.ofNat 64 c.bkBs.length), .i64 c.bkPtr] := by
  dsimp only [P062Ctx.wp]
  iStart as [#hctx [hsret [hprevVec [hcurr [hbk [hheap hab0Mem]]]]]]
  dsimp only [RustVecVecU8Own, ptsToU64]; simp only [↓reduceIte]
  iDestruct hprevVec as ⟨%pCap, %bufPtr, %hpPure, hpCap, hpBuf, hpLen, hpRest⟩
  obtain ⟨hhdr24, hpLe, hp63, hp24c, hpNe, hpAl, hpBnd⟩ := hpPure
  let pb : P062PrevBuf c := ⟨bufPtr, pCap, hhdr24, hpLe, hp63, hp24c, hpNe, hpAl, hpBnd⟩
  iDestruct (Entails.of_eq (by close_uninit_split :
    (ptsToUninit (c.allocaBase 0) 16 ∗ ptsToUninit (c.allocaBase 0 + 16#64) 8 ∗
      ptsToUninit (c.allocaBase 0 + 24#64) 320 ∗ ptsToUninit (c.allocaBase 0 + 344#64) 336 ∗
      ptsToUninit (c.allocaBase 0 + 680#64) 344 ∗ ptsToUninit (c.allocaBase 0 + 1024#64) 8) =
      ptsToUninit (c.allocaBase 0) 1032).symm)
    with [hab0Mem] as [ha0_16 [ha16 [ha24 [ha344 [ha680 ha1024]]]]]
  wp_steps
  rw [show c.recPtr + 16#64 = (c.recPtr + 8#64) + 8#64 by bv_omega]
  generalize hrec8Eq : c.recPtr + 8#64 = rec8
  wp_steps; subst hrec8Eq
  have hmadd : bufPtr + BitVec.ofNat 64 c.prev.length * BitVec.zeroExtend 64 24#32 = bufPtr + BitVec.ofNat 64 (24 * c.prev.length) :=
    mul24_madd_eq bufPtr (n := c.prev.length) (by omega)
  rw [show (c.recPtr + 8#64) + 8#64 = c.recPtr + 16#64 by bv_omega, hmadd]
  iApply (ipm_grab (P := ptsTo (c.allocaBase 0) .full (leBytes64 bufPtr) ∗
      ptsTo (c.allocaBase 0 + 8#64) .full (leBytes64 (bufPtr + BitVec.ofNat 64 (24 * c.prev.length)))))
  iFrame; iIntros [ha0 ha8]
  cases hprev : c.prev with
  | nil =>
    have hbuf0 : bufPtr.toNat + 24 * ([] : List (List (BitVec 8))).length ≤ 2 ^ 64 := by simp; exact Nat.le_of_lt bufPtr.isLt
    iDestruct (Entails.rfl) with [ha16 ha24 ha344 ha1024 hpCap hpBuf hpLen hpRest hcurr hsret hbk] as hfr
    p062_call_prev_next bufPtr [] c.pa c.sa
    iSplitL [ha680 ha0 ha8 hheap]
    · iSplit; · exact ⟨rfl, rfl, by have := c.hab0; bv_omega, by have := c.hab0; omega, by decide, hbuf0, trivial, Nat.zero_le _, Nat.zero_le _⟩
      dsimp only [ptsToU64, RustVecU8SliceOwn]; simp only [List.length_nil, Nat.mul_zero, BitVec.add_zero]; iFrame
    iIntros %_rn ⟨%paN, %saN, %hnp, h680Out, ha0, ha8, hslOut, hheap⟩
    iDestruct hfr as [ha16 ha24 ha344 ha1024 hpCap hpBuf hpLen hpRest hcurr hsret hbk]
    dsimp only [PrevIterNextOutOwn, ptsToU64, RustVecU8SliceOwn]; iDestruct h680Out as [h680 h688U]; iClear hslOut
    wp_steps; wp_branch hne2; · exfalso; simp [prevIterNoneWord] at hne2
    p062_rejoin_iter_ab0
    iDestruct (p062_pack_rec_gen c pb [] (by rw [hprev] at hpLe; exact hpLe)) with [hpCap hpBuf hpLen hpRest hcurr] as hrec
    rw [← hprev]
    iApply (p062_exhausted_12 c paN saN (by dsimp only [prevNextPhys] at hnp; omega)
      (by dsimp only [prevNextSlots] at hnp; omega) (by rw [hpm_loop, hprev]; rfl)); iFrame
  | cons raw0 rem0 =>
    have h1p := c.hpn; have h1s := c.hsln; rw [hprev] at h1p h1s
    have hp_cap_ne0 : pCap ≠ 0 := by rw [hprev] at hpLe; simp at hpLe; omega
    simp only [hp_cap_ne0, ↓reduceIte]; iDestruct hpRest as [hslice [hpU hpBlk]]
    iDestruct (Entails.rfl) with [ha16 ha24 ha344 ha1024 hpCap hpBuf hpLen hpU hpBlk hcurr hsret hbk] as hfr
    p062_call_prev_next bufPtr (raw0 :: rem0) c.pa c.sa
    iSplitL [ha680 ha0 ha8 hslice hheap]
    · iSplit
      · exact ⟨rfl, rfl, by have := c.hab0; bv_omega, by have := c.hab0; omega,
          by rw [hprev] at hpLe; omega, by rw [hprev] at hpLe; omega,
          by have h1 := c.hbnd_all.2; rw [hprev] at h1; exact h1 raw0 (by simp),
          by dsimp only [prevNextPhys, promoteMatchLoopPhys] at h1p ⊢; omega,
          by dsimp only [prevNextSlots, promoteMatchLoopSlots] at h1s ⊢; omega⟩
      dsimp only [ptsToU64]; iFrame
    iIntros %_rn ⟨%paN, %saN, %hnp, h680Out, ha0, ha8, hslOut, hheap⟩
    obtain ⟨hpaN, hsaN⟩ := hnp
    iDestruct hfr as [ha16 ha24 ha344 ha1024 hpCap hpBuf hpLen hpU hpBlk hcurr hsret hbk]
    dsimp only [ptsToU64, RustVecU8SliceOwn]; iDestruct hslOut as [hraw0Vec hslRem0]
    iDestruct (show RustVecU8Own m.Block bufPtr .full raw0 ⊢ RustVecU8SliceOwn m.Block bufPtr .full (c.prev.take 1) by
      rw [hprev]; dsimp only [List.take, RustVecU8SliceOwn]; rw [AtomSep.sepConj_emp]; exact Entails.rfl) with [hraw0Vec] as hsl1
    dsimp only [promoteMatchLoopPhys, promoteMatchLoopSlots, prevNextPhys, prevNextSlots] at h1p h1s hpaN hsaN
    rw [show (raw0 :: rem0).length = c.prev.length by rw [hprev]]
    iDestruct (p062_prevNext_to_stepOut m.Block (c.allocaBase 0) raw0) with [h680Out] as ⟨%headWord0, %hne20, h680, hstepBack⟩
    wp_steps; wp_branch hne2
    · wp_steps; wp_jump; iApplyWand hstepBack h680 as hstep0
      iApply (p062_iter_loop c pb rem0 raw0 0 paN saN headWord0 (by rw [hprev]; rfl) (by rw [hprev]; simp)
        (by omega) (by omega) (by omega) (by omega) (by rw [← hprev]; exact hpm_loop))
      dsimp only [pb, P062Ctx.iterStk, P062Ctx.recTail]; simp only [hp_cap_ne0, ↓reduceIte]; iFrame
    · exfalso; simp only [AtomSep.conditionHolds_NE_addPState, bne_eq_false_iff_eq] at hne2; rw [hne2] at hne20; cases hne20

private theorem p062_curr_some_b0 (sd : ProtoSessionData)
    (hcurr_eq : c.curr = some sd) (hpa_in : c.pn ≤ c.pa) (hsa_in : c.sln ≤ c.sa) :
    (□ ctx ∗ (ptsToUninit c.sretPtr 16 ∗ RustVecVecU8Own m.Block c.recPtr .full c.prev ∗
      OptSessionStructureOwn m.Block (c.recPtr + 0x18#64) .full (some sd) ∗
      ptsTo c.bkPtr c.dqBk c.bkBs ∗ m.Heap c.pa c.sa ∗ ptsToUninit (c.allocaBase 0) 1032)) ⊢
    c.wp 0 [.i64 c.sretPtr, .i64 c.recPtr, .i64 (BitVec.ofNat 64 c.ver), .i64 c.bkPtr,
         .i64 (BitVec.ofNat 64 c.bkBs.length)] := by
  dsimp only [P062Ctx.wp]
  iStart as [#hctx [hsret [hprevVec [hcurr [hbk [hheap hab0Mem]]]]]]
  dsimp only [OptSessionStructureOwn]
  iDestruct (Entails.of_eq (sessionStructure_eq_head_tail320 m.Block (c.recPtr + 0x18#64) .full sd))
    with [hcurr] as [%hc344 [hcli hctail]]
  iDestruct (unpack_vec_u8 m.Block (c.recPtr + 0x18#64) sd.localIdentityPublic)
    with [hcli] as ⟨%cCap, %cBuf, %hcPure, hcCap, hcBuf, hcLen, hcRest⟩
  obtain ⟨hc24, hcLe, hc63, hcNe, hcBnd⟩ := hcPure
  wp_steps
  wp_branch heq1; · exfalso; rw [AtomSep.conditionHolds_EQ_addPState, ofNat64_add_one_ne_zero hc63] at heq1; cases heq1
  rw [show c.recPtr + BitVec.ofNat 64 (24 + 8) = (c.recPtr + 0x18#64) + 8#64 by bv_omega,
      show c.recPtr + BitVec.ofNat 64 (24 + 16) = (c.recPtr + 0x18#64) + 16#64 by bv_omega,
      show c.recPtr + BitVec.ofNat 64 (24 + 24) = (c.recPtr + 0x18#64) + 0x18#64 by bv_omega]
  iDestruct (p062_pack_vec m.Block (c.recPtr + 0x18#64) cBuf cCap sd.localIdentityPublic ⟨hc24, hcLe, hc63, hcNe, hcBnd⟩)
    with [hcCap hcBuf hcLen hcRest] as hcli
  have htail_focus := sessionTail320_focus_abk_ver m.Block ((c.recPtr + 0x18#64) + 0x18#64) .full sd
  iDestruct (Entails.of_eq htail_focus) with [hctail] as [habk [hver htailRest]]
  dsimp only [ptsToU32]
  rw [show ((c.recPtr + 0x18#64) + 0x18#64) + 0x130#64 = c.recPtr + 0x160#64 by bv_omega]
  have hpack_curr : (RustVecU8Own m.Block (c.recPtr + 0x18#64) .full sd.localIdentityPublic ∗
      RustVecU8Own m.Block (c.recPtr + 0x78#64) .full sd.aliceBaseKey ∗
      ptsTo (c.recPtr + 0x160#64) .full (leBytes32 sd.sessionVersion) ∗
      P062SessionTailRest m.Block (c.recPtr + BitVec.ofNat 64 (24 + 24)) .full sd) ⊢
      OptSessionStructureOwn m.Block (c.recPtr + 0x18#64) .full c.curr := by
    rw [show c.recPtr + BitVec.ofNat 64 (24 + 24) = (c.recPtr + 0x18#64) + 0x18#64 by bv_omega,
        show c.recPtr + 0x78#64 = ((c.recPtr + 0x18#64) + 0x18#64) + 0x48#64 by bv_omega, hcurr_eq]
    iStart as [x0 [x1 [x2 x3]]]; dsimp only [OptSessionStructureOwn]
    rw [sessionStructure_eq_head_tail320, htail_focus, show ((c.recPtr + 0x18#64) + 0x18#64) + 0x130#64 = c.recPtr + 0x160#64 by bv_omega]
    iSplit; · exact hc344
    dsimp only [ptsToU32]; iFrame
  wp_steps; rw [tr32_zext64_tr32_ofNat, show c.recPtr + BitVec.ofNat 64 (24 + 24 + 72) = c.recPtr + 0x78#64 by bv_omega]
  wp_branch hver_ne
  · have hsm_f : sessionMatches c.ver c.bkBs sd = false := by dsimp only [sessionMatches]; rw [effVer_ne_eq hver_ne]; rfl
    iDestruct (hpack_curr) with [hcli habk hver htailRest] as hcurr
    iApply (p062_start_iter_11 c hpa_in hsa_in (by rw [hcurr_eq]; dsimp only [promoteMatch]; rw [hsm_f]; rfl)); iFrame
  · have hv_t := effVer_ne_eq hver_ne
    let baseS : SepProp :=
      □ ctx ∗ (ptsToUninit c.sretPtr 16 ∗ RustVecVecU8Own m.Block c.recPtr .full c.prev ∗
        OptSessionStructureOwn m.Block (c.recPtr + 0x18#64) .full c.curr ∗
        ptsTo c.bkPtr c.dqBk c.bkBs ∗ m.Heap c.pa c.sa ∗ ptsToUninit (c.allocaBase 0) 1032)
    have h9 : sessionMatches c.ver c.bkBs sd = true → baseS ⊢ c.wp 9 [.i64 c.sretPtr] := fun hsm_t => by
      dsimp only [baseS, P062Ctx.wp]; iStart as [#hctx [hsret [hprevVec [hcurr [hbk [hheap hab0Mem]]]]]]
      iDestruct (split_sret16 c.sretPtr) with [hsret] as [hs0 [hs8 hs9]]
      wp_steps; wp_jump
      rw [show BitVec.truncate 8 (1#32 : BitVec 32) = 1#8 from rfl]
      iApply (p062_ret_bool c true c.prev c.curr c.pa c.sa (Nat.sub_le _ _) (Nat.sub_le _ _)
        (by rw [hcurr_eq]; dsimp only [promoteMatch]; rw [hsm_t]; rfl))
      iSplitR [hprevVec hcurr]; · iFrame
      dsimp only [SessionRecordRawOwn]; iSplit; · exact c.hrec368
      iFrame
    have h8 : ∀ (matched : Bool), (sd.aliceBaseKey == c.bkBs) = matched →
        baseS ⊢ c.wp 8 [.i64 (if matched then 1#64 else 0#64), .i64 c.recPtr, .i64 c.sretPtr, .i64 (c.recPtr + 0x18#64),
          .i64 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 c.ver))),
          .i64 (BitVec.ofNat 64 c.bkBs.length), .i64 c.bkPtr] := fun matched hmatch => by
      dsimp only [baseS, P062Ctx.wp]; iStart as [#hctx [hsret [hprevVec [hcurr [hbk [hheap hab0Mem]]]]]]
      wp_steps; p062_call_bb rbb hrbb; wp_branch hz
      · cases matched with
        | true => exfalso; rw [hrbb] at hz; simp at hz
        | false =>
          have hsm_f : sessionMatches c.ver c.bkBs sd = false := by dsimp only [sessionMatches]; rw [hv_t, hmatch]; rfl
          iApply (p062_start_iter_11 c hpa_in hsa_in (by rw [hcurr_eq]; dsimp only [promoteMatch]; rw [hsm_f]; rfl))
          iFrame
      · cases matched with
        | false => exfalso; rw [hrbb] at hz; simp at hz
        | true => iApply (h9 (by dsimp only [sessionMatches]; rw [hv_t, hmatch]; rfl)); dsimp only [baseS]; iFrame
    p062_abk_cmp_body (c.recPtr + 0x78#64) (c.recPtr + 0x80#64) (c.recPtr + 0x88#64) false
      [.i64 c.recPtr, .i64 c.sretPtr, .i64 (c.recPtr + 0x18#64),
       .i64 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 c.ver))),
       .i64 (BitVec.ofNat 64 c.bkBs.length), .i64 c.bkPtr]
      ((ptsToUninit c.sretPtr 16 ∗ RustVecVecU8Own m.Block c.recPtr .full c.prev ∗
        m.Heap c.pa c.sa ∗ ptsToUninit (c.allocaBase 0) 1032) ∗
       (RustVecU8Own m.Block (c.recPtr + 0x18#64) .full sd.localIdentityPublic ∗
        ptsTo (c.recPtr + 0x160#64) .full (leBytes32 sd.sessionVersion) ∗
        P062SessionTailRest m.Block (c.recPtr + BitVec.ofNat 64 (24 + 24)) .full sd))
      (iDestruct (hpack_curr) with [hcli habk hver htailRest] as hcurr
       wp_steps; wp_jump; iApply (h8 false hbf); dsimp only [baseS]; iFrame)
      (iDestruct (hpack_curr) with [hcli habk hver htailRest] as hcurr
       wp_steps; p062_call_bb rbb hrbb
       wp_branch hnz; · iApply (h9 (by dsimp only [sessionMatches]; rw [hv_t, hbt]; rfl)); dsimp only [baseS]; iFrame
       · exfalso; rw [hrbb] at hnz; simp at hnz)
      (iDestruct hfrRest as [[hsret [hprevVec [hheap hab0Mem]]] [hcli [hver htailRest]]]
       iDestruct (hpack_curr) with [hcli habk hver htailRest] as hcurr
       iApply (h8 (sd.aliceBaseKey == c.bkBs) rfl); dsimp only [baseS]; iFrame)

end P062Proofs1

public section

section PromoteMatchingExports
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
  (codecs : ProtocolSessionRecordCodecs onExit pl ctx m)
  (hmemmove : ∀ (base : BitVec 64) (bufBs : List (BitVec 8)) (dstOff srcOff : Nat),
    AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveInBufSpec base bufBs dstOff srcOff))
  (hbb : AbiCallOk onExit (pl.symAddr subtleBlackBoxHpkeSym) ctx subtleBlackBoxU8Spec)
  (sretPtr recPtr bkPtr : BitVec 64) (dqBk : Dfrac)
  (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
  (ver : Nat) (bkBs : List (BitVec 8))
  (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
  (hrec_nz : recPtr ≠ 0#64) (hrec_al : recPtr.toNat % 8 = 0)
  (hbnd_all : PromoteMatchingBounded prev curr)
  (hpn : promoteMatchLoopPhys curr prev ≤ physNeed)
  (hsln : promoteMatchLoopSlots curr prev ≤ slotsNeed)
  (hsn : promoteMatchStackNeed m ≤ stackNeed)
include codecs hmemmove hbb hrec_nz hrec_al hbnd_all hpn hsln hsn

theorem session_record_promote_matching_atom_ok
    (h169_nz : pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_169Atom.id ≠ 0#64 := by decide)
    (hpl : ProtocolPlacementCore pl)
    (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hsess : ctx ⊢ ProtocolSessionCoreCtx pl)
    (hro : ctx ⊢ ProtocolMergedRoCtx pl)
    (hfmt : ctx ⊢ ProtocolFmtAndErrRoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr promoteMatchingSessionAtom.id) ctx
      (sessionRecordPromoteMatchingSpec m.Heap m.Block promoteMatch sretPtr recPtr bkPtr dqBk
        prev curr ver bkBs physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  have hcode : ctx ⊢ CodeAtomLoaded promoteMatchingSessionAtom pl :=
    Entails.trans hsess (by unfold ProtocolSessionCoreCtx; sep_cancel)
  have hven : ctx ⊢ AtomVeneersLoaded promoteMatchingSessionAtom pl :=
    Entails.trans (AtomSep.affine_elim ctx)
      (atomVeneersLoaded_of_noVeneers (fun off => hpl.no_veneers promoteMatchingSessionAtom.id off))
  have hmcs_ge : promoteMatchSubStack m ≤ stackNeed - 1184 := by unfold promoteMatchStackNeed at hsn; omega
  have hprev_le : prevNextStackNeed m ≤ stackNeed - 1184 := Nat.le_trans (Nat.le_max_left _ _) hmcs_ge
  have hmcs_pos : 0 < stackNeed - 1184 := by unfold prevNextStackNeed at hprev_le; omega
  let callSpec : CallSpec := CallSpec.ofAbiSpec { argLocs := gs4, retLocs := g0 }
    (sessionRecordPromoteMatchingSpec m.Heap m.Block promoteMatch sretPtr recPtr bkPtr dqBk
      prev curr ver bkBs physAvail slotsAvail physNeed slotsNeed stackNeed)
  refine abiCallOk_of_fnSpecAt_conseq (spec := callSpec) (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ _ => Entails.rfl) ?_
  refine VDec.V2.liftFn_sound_decompiled_withMaxCalleeStack
    promoteMatchingSessionAtom sessionRecordPromoteMachCFG sessionRecordPromoteHints sessionRecordPromoteIR
    callSpec (stackNeed - 1184) hcode hven sessionRecordPromote_decompiled ?_
    (hstack := by dsimp only [callSpec, CallSpec.ofAbiSpec, sessionRecordPromoteMatchingSpec, sessionRecordPromoteHints]; unfold promoteMatchStackNeed at hsn; omega)
    (hnoGot := p062_noGot) (hentry0 := p062_entry0)
    (hnonnull := FrameLayout.allAllocasNonNull_withMaxCalleeStack _ hmcs_pos)
    (hchkShape := p062_chkShape) (hstrong := by decide +kernel)
  intro allocaBase args hab hmatch
  dsimp only [VDec.V2.ArgsMatchSig, VDec.V2.ArgsMatchLocs, callSpec, CallSpec.ofAbiSpec, gs4] at hmatch
  rcases args with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, _ | _⟩⟩⟩⟩⟩ <;>
    try (first | exact False.elim hmatch | exact False.elim hmatch.2 | exact False.elim hmatch.2.2 |
      exact False.elim hmatch.2.2.2 | exact False.elim hmatch.2.2.2.2 | exact False.elim hmatch.2.2.2.2.2)
  cases v0 with | i64 a0 => _ | _ => exact False.elim hmatch.1
  cases v1 with | i64 a1 => _ | _ => exact False.elim hmatch.2.1
  cases v2 with | i64 a2 => _ | _ => exact False.elim hmatch.2.2.1
  cases v3 with | i64 a3 => _ | _ => exact False.elim hmatch.2.2.2.1
  cases v4 with | i64 a4 => _ | _ => exact False.elim hmatch.2.2.2.2.1
  clear hmatch; rw [p062_allocas] at hab; rw [p062_allocas, p062_entry]
  dsimp only [VDec.IR.allocasUninit, callSpec, CallSpec.ofAbiSpec, sessionRecordPromoteMatchingSpec,
    CallSig.regsOfVals, gs4, RegLoc.write, AtomSep.ABI.V2.writeGpr8, AbiVal.as64,
    VDec.V2.abiValsOfVals, VDec.V2.abiValOfVal, List.map]
  iStart as [#hctx [[%hpre [hsret [hrec [hbk hheap]]]] [hab0Mem hemp]]]; iClear hemp
  have hab0 : (allocaBase 0).toNat + 1032 ≤ 2 ^ 64 := Nat.le_trans (hab 0 1032 rfl).2 (by decide)
  obtain ⟨hx8, hx0, hx1, hx2, hx3, _hver63, hbk63, _hsret_al, hsret16, hbk_bnd, hpa_in, hsa_in⟩ := hpre
  subst a0 a1 a2 a3 a4; dsimp only [SessionRecordRawOwn]; iDestruct hrec as [%hrec368 [hprevVec hcurr]]
  let c : P062Ctx (ctx := ctx) m :=
    { codecs, hmemmove, hbb, hpl, halloc, hsess, hro, hfmt, hrt, hm, allocaBase,
      sretPtr, recPtr, bkPtr, dqBk, prev, curr, ver, bkBs,
      pa := physAvail, sa := slotsAvail, pn := physNeed, sln := slotsNeed, sn := stackNeed,
      hrec_nz, hrec_al, hrec368, hsret16, hbk63, hbk_bnd, hab0, hbnd_all, hpn, hsln, hsn, h169_nz }
  cases curr with
  | none =>
    dsimp only [OptSessionStructureOwn, ptsToU64]
    iDestruct hcurr as ⟨%tail336, %htPure, htag, htail⟩
    wp_steps
    wp_branch heq1; swap; · exfalso; simp [vecNoneNicheWord] at heq1
    rw [show recPtr + BitVec.ofNat 64 (24 + 8) = (recPtr + 0x18#64) + 8#64 by bv_omega]
    iDestruct (show (ptsTo (recPtr + 0x18#64) .full (leBytes64 vecNoneNicheWord) ∗
        ptsTo ((recPtr + 0x18#64) + 8#64) .full tail336) ⊢
        OptSessionStructureOwn m.Block (recPtr + 0x18#64) .full none by
      dsimp only [OptSessionStructureOwn, ptsToU64]; iStart as [x0 x1]; iExists tail336; iSplit; · exact htPure
      iFrame) with [htag htail] as hcurr
    iApply (p062_start_iter_11 c hpa_in hsa_in rfl); iFrame
  | some sd =>
    iApply (p062_curr_some_b0 c sd rfl hpa_in hsa_in); iFrame

theorem session_record_promote_matching_sym_ok
    (h169_nz : pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_169Atom.id ≠ 0#64 := by decide)
    (hpl : ProtocolPlacementCore pl)
    (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hsess : ctx ⊢ ProtocolSessionCoreCtx pl)
    (hro : ctx ⊢ ProtocolMergedRoCtx pl)
    (hfmt : ctx ⊢ ProtocolFmtAndErrRoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.symAddr sessionRecordPromoteMatchingSym) ctx
      (sessionRecordPromoteMatchingSpec m.Heap m.Block promoteMatch sretPtr recPtr bkPtr dqBk
        prev curr ver bkBs physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  unfold sessionRecordPromoteMatchingSym; rw [hpl.sym_33]
  exact session_record_promote_matching_atom_ok m codecs hmemmove hbb sretPtr recPtr bkPtr dqBk
    prev curr ver bkBs physAvail slotsAvail physNeed slotsNeed stackNeed
    hrec_nz hrec_al hbnd_all hpn hsln hsn h169_nz hpl halloc hsess hro hfmt hrt hm

end PromoteMatchingExports

end

end LibsignalBinary.Proofs.Protocol.SessionRecord5
