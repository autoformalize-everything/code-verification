/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64
public import ProofLib
public import ProofLib.ABI.V2
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Model
public import LibsignalBinary.Proofs.Cli.SpqrSendPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendDefs
public import LibsignalBinary.Proofs.Cli.SpqrSendOwn -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendDropBase
import ProofLib.IPM
import ProofLib.VDec.V2
import LibsignalBinary.Proofs.Cli.VDecIpmBase
import LibsignalBinary.Proofs.Cli.VDecIpmTactics
import LibsignalBinary.Proofs.Protocol.DefsLayout
import GeneratedLean.VDec.CliSpqrDropOptPbCt1SentDecomp
import GeneratedLean.VDec.CliSpqrDropPbChainDecomp
import GeneratedLean.VDec.CliSpqrDropOptPbPolyEncDecomp

/-!
# `libsignal_cli_ratchet` Protobuf SPQR Drop Glues (`Cli.SpqrSendDropPb`)

Verifies `drop_opt_pb_ct1_sent_fixed_ok`, `drop_pb_chain_fixed_ok`, and
`drop_opt_pb_poly_encoder_fixed_ok` for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.SpqrSendDropPb

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk SepProp SepPersistent Entails emp ptsTo ptsToU32 ptsToU64 ptsToUninit
  ptsTo_uninit_of_full
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open AtomSep.ABI.V2 (CallSpec CallSig)
open AtomSep.IPM (ptsToU64_to_uninit ptsToU32_to_uninit ptsToUninit_merge ptsToUninit_merge_at)
open VDec.Lift (FrameLayout)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoVerification.LibsignalSpqrV1 (
  ChainEpochPB ChainPB PolynomialEncoder V1State pbToProtoPolyEncoder
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord RustVecU8SliceOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendPlacement (
  dropOptPbCt1SentAtom dropPbChainAtom dropOptPbPolyEncoderAtom
  CliSpqrSendPlacement CliSpqrSendLoadedCtx
)
open LibsignalBinary.Proofs.Cli.SpqrSendDefs (
  SpqrByteVecOwn SpqrByteVecSliceOwn SpqrNestedByteVecOwn ProtoAuthenticatorOwn ProtoPolyEncoderOwn
  EpochDirectionPBOwn OptEpochDirectionPBOwn ChainEpochPBOwn ChainEpochPBSliceOwn
  OptChainParamsPBOwn ChainPBOwn
)
open LibsignalBinary.Proofs.Cli.SpqrSendOwn (
  OptProtoAuthenticatorOwn PolynomialEncoderPBOwn OptPolyEncoderPBOwn
  UnchunkedCt1SentPBOwn OptUnchunkedCt1SentPBOwn
)
open LibsignalBinary.Proofs.Cli.SpqrSendDropBase (
  DeallocOk freeBlockNoRefundCallSpec dealloc_no_refund_fnSpecAt
  dropGlueFixedSpec dropGlueCallSpec atomVeneers_of_placement
  DropSlotReady DropSliceReady byteVecOwn_to_dropSlotReady byteVecSliceOwn_to_dropSliceReady
  ipm_cut_step dropSlotReady_open dropSliceReady_cons vecHdr24_to_uninit vecHdr24_to_uninit_off
  pair_u32_pad4_to_uninit8 niche_to_uninit cap_ofNat64_eq_zero_iff cap_add1_ne_zero ofNat64_sub_one
  bv_cap_mul24 bv_cap_mul112
)
open GeneratedLean.VDec.CliSpqrDropOptPbCt1SentDecomp (
  cliSpqrDropOptPbCt1SentMachCFG cliSpqrDropOptPbCt1SentHints
  cliSpqrDropOptPbCt1SentIR cliSpqrDropOptPbCt1Sent_decompiled
)
open GeneratedLean.VDec.CliSpqrDropPbChainDecomp (
  cliSpqrDropPbChainMachCFG cliSpqrDropPbChainHints
  cliSpqrDropPbChainIR cliSpqrDropPbChain_decompiled
)
open GeneratedLean.VDec.CliSpqrDropOptPbPolyEncDecomp (
  cliSpqrDropOptPbPolyEncMachCFG cliSpqrDropOptPbPolyEncHints
  cliSpqrDropOptPbPolyEncIR cliSpqrDropOptPbPolyEnc_decompiled
)

/-! ## 1. Shared Reclamation Helpers & Local Slot Macros -/

private theorem optChainParams_to_uninit12 (p : BitVec 64)
    (opt : Option CryptoVerification.LibsignalSpqrV1.ChainParamsPB) :
    OptChainParamsPBOwn p .full opt ⊢ |==> ptsToUninit p 12 := by
  cases opt with
  | none =>
    iStart as h; dsimp only [OptChainParamsPBOwn]
    iDestruct h as ⟨%tail, [%hp [h0 h1]]⟩; rcases hp with ⟨_, hl⟩
    have h1' := ptsTo_uninit_of_full (p + 4#64) tail; rw [hl] at h1'
    iMod (h1') with [h1] as hu1
    iReclaimMerge [h0 hu1] as hu; iModIntro; iExact hu
  | some q =>
    iStart as h; dsimp only [OptChainParamsPBOwn]
    iDestruct h as [%_hp [h0 [h1 h2]]]
    iReclaimMerge [h0 h1 h2] as hu12; iModIntro; iExact hu12

private theorem chainPb_tail32_to_uninit (p : BitVec 64) (ep0 ep1 : BitVec 64)
    (opt : Option CryptoVerification.LibsignalSpqrV1.ChainParamsPB) (dir : BitVec 32) :
    (ptsToU64 p .full ep0 ∗ ptsToU64 (p + 8#64) .full ep1 ∗
      OptChainParamsPBOwn (p + 16#64) .full opt ∗ ptsToU32 (p + 28#64) .full dir) ⊢
      |==> ptsToUninit p 32 := by
  iStart as [h0 [h1 [h2 h3]]]
  iMod (optChainParams_to_uninit12 (p + 16#64) opt) with [h2] as hu2
  iReclaimMerge [h0 h1 hu2 h3] as hu32; iModIntro; iExact hu32

set_option hygiene false in
local macro "wp_drop_slot_off " hslot:ident "," basePtr:term "," off:num "," huOut:ipat ","
    joinGoal:term : tactic =>
  `(tactic| (
    wp_drop_slot_gen $hslot, 1, cap_s, ($basePtr + BitVec.ofNat 64 $off), $huOut, $joinGoal,
      (try (simp only [Nat.reduceAdd]; wp_steps)),
      (try (simp only [Nat.reduceAdd]; wp_steps)),
      (try simp only [Nat.reduceAdd]
       iMod (vecHdr24_to_uninit_off $basePtr $off 0#64 buf_s len_s) with [hcap hbuf hlen] as hu_s),
      (try simp only [Nat.reduceAdd]
       iMod (vecHdr24_to_uninit_off $basePtr $off (BitVec.ofNat 64 cap_s) buf_s len_s)
         with [hcap hbuf hlen] as hu_s)))

/-! ## 2. `drop_in_place<Option<pqrpb::v1_state::unchunked::Ct1Sent>>` (`dropOptPbCt1SentAtom`) -/

set_option hygiene false in
local macro "ct1WP " bid:term:max args:term:max : term =>
  `(VDec.V2.wpBlock onExit
      (VDec.V2.CallCfg.ofFn pl cliSpqrDropOptPbCt1SentMachCFG
        cliSpqrDropOptPbCt1SentHints deallocSN)
      cliSpqrDropOptPbCt1SentIR allocaBase
      (fun _ => (ptsToUninit ptr 128 ∗ m.Heap physAvail slotsAvail) ∗ emp)
      $bid $args (fun _ => ptsToUninit ptr 128 ∗ m.Heap physAvail slotsAvail))

private theorem elemPtr_step_bnd (p : BitVec 64) (step k : Nat)
    (h : p.toNat + (k + 1) * step ≤ 2 ^ 64) :
    (p + BitVec.ofNat 64 step).toNat + k * step ≤ 2 ^ 64 := by
  rw [Nat.add_mul, Nat.one_mul] at h
  by_cases hlt : p.toNat + step < 2 ^ 64
  · rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  · have hks : k * step = 0 := by omega
    rw [hks, Nat.add_zero]
    exact Nat.le_of_lt (p + BitVec.ofNat 64 step).isLt

private theorem subPState_eq_one_contra {n : Nat} (hge : 2 ≤ n) (hlt : n < 2 ^ 63)
    (heq : ConditionHolds .EQ (AtomSep.subPState (BitVec.ofNat 64 n) 1#64) = true) : False := by
  simp only [AtomSep.conditionHolds_EQ_subPState, beq_iff_eq] at heq
  have hnat := congrArg BitVec.toNat heq; simp only [BitVec.toNat_ofNat] at hnat
  rw [Nat.mod_eq_of_lt (by omega)] at hnat; omega

private theorem cap_add1_eq_contra {cap : Nat} (hcap : cap < 2 ^ 63)
    (heq : ConditionHolds .EQ (AtomSep.addPState (BitVec.ofNat 64 cap) 1#64) = true) : False := by
  simp only [AtomSep.conditionHolds_EQ_addPState, beq_iff_eq] at heq
  exact cap_add1_ne_zero hcap heq

set_option hygiene false in
local macro "wp_cut_finish_slot " slotPtr:term "," nextGoal:term "," "[" hyps:ident* "]" ","
    out:ipat "," prepTac:tactic "," sz:term "," cap:ident "," buf:ident "," hcap:ident ","
    rwStep:tactic "," hdr0:tactic "," hdr1:tactic : tactic =>
  `(tactic| (
    iApply (ipm_cut_step ((ptsToUninit $slotPtr 24 ∗ m.Heap physAvail slotsAvail) -∗ $nextGoal) _)
    iSplitL [$hyps*]
    · iIntros hk_slot; $prepTac
      wp_finish_slot $sz, $cap, $buf, $hcap, $rwStep, $hdr0, $hdr1
    iIntros [$out hheap]))

set_option hygiene false in
local macro "wp_drop_slice_cut " elemSz:term "," bufAddr:term "," lenAddr:term ","
    capV:ident "," bufV:ident "," listExpr:term "," hbuf:ident "," hlen:ident "," hbufOwn:ident ","
    hle:ident "," outAll:ipat "," joinGoal:term "," nilSimp:tactic "," rwPre:tactic ","
    consBody:tactic : tactic =>
  `(tactic| (
    iApply (ipm_cut_step (((ptsToU64 $bufAddr .full $bufV ∗
        ptsToU64 $lenAddr .full (BitVec.ofNat 64 ($listExpr).length) ∗
        (if $capV = 0 then emp else ptsToUninit $bufV ($capV * $elemSz) ∗ m.Block $bufV ($capV * $elemSz)) ∗
        m.Heap physAvail slotsAvail) -∗ $joinGoal)) _)
    iSplitL [$hbuf $hlen $hbufOwn hheap]
    · iIntros hk_ns
      wp_steps; $rwPre; wp_steps; wp_branch hlen_z
      · cases hlst : $listExpr with
        | nil =>
          by_cases hc : $capV = 0
          · subst hc; simp only [↓reduceIte]; iApply hk_ns; iFrame!
          · (simp only [hc, ↓reduceIte, List.length_nil, Nat.zero_mul, Nat.sub_zero, BitVec.add_zero])
            $nilSimp
            iDestruct $hbufOwn as [hemp [hbu hblk]]; iClear hemp; iApply hk_ns; iFrame!
        | cons x0 xs =>
          exfalso; rw [hlst] at hlen_z $hle
          have := (cap_ofNat64_eq_zero_iff
            (by simp only [List.length_cons] at $hle ⊢; omega)).mp hlen_z
          simp at this
      · cases hlst : $listExpr with
        | nil => exfalso; rw [hlst] at hlen_z; simp at hlen_z
        | cons x0 xs =>
          have hll : (x0 :: xs).length ≤ $capV := by rw [← hlst]; exact $hle
          have hc : $capV ≠ 0 := by simp at hll; omega
          simp only [hc, ↓reduceIte]
          iDestruct $hbufOwn as [hsl [hrem hblk]]
          $consBody
          iDestruct (ptsToUninit_merge (addr := $bufV) (m := (xs.length + 1) * $elemSz)
            (n := ($capV - (xs.length + 1)) * $elemSz)) with [huUsed hrem] as huAll
          rw [show (xs.length + 1) * $elemSz + ($capV - (xs.length + 1)) * $elemSz = $capV * $elemSz
            by simp at hll; omega]
          (try dsimp only [VDec.V2.CallCfg.ofFn]); iApply hk_ns; iFrame!
    iIntros [$hbuf:ident [$hlen:ident [$outAll hheap]]]))

/-- Fixed-budget `AbiCallOk` contract for `drop_glue<Option<pqrpb::unchunked::Ct1Sent>>` (`0x80` B). -/
theorem drop_opt_pb_ct1_sent_fixed_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (ptr : BitVec 64)
    (opt : Option V1State.Unchunked.Ct1Sent) (physAvail slotsAvail deallocSN : Nat)
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (hdealloc : DeallocOk pl ctx m deallocSN) :
    AbiCallOk onExit (pl.atomAddr dropOptPbCt1SentAtom.id) ctx
      (dropGlueFixedSpec m.Heap ptr 0x80
        (OptUnchunkedCt1SentPBOwn m.Block ptr .full opt) physAvail slotsAvail (32 + deallocSN)) := by
  wp_drop_glue_start dropOptPbCt1SentAtom, cliSpqrDropOptPbCt1SentMachCFG,
    cliSpqrDropOptPbCt1SentHints, cliSpqrDropOptPbCt1SentIR, 0x80,
    (OptUnchunkedCt1SentPBOwn m.Block ptr .full opt), (32 + deallocSN), deallocSN,
    cliSpqrDropOptPbCt1Sent_decompiled
  cases opt with
  | none =>
    wp_drop_opt_none hown, OptUnchunkedCt1SentPBOwn, ptr, 0x80, 120, skip, (wp_steps; wp_ret)
  | some u =>
    dsimp only [OptUnchunkedCt1SentPBOwn, UnchunkedCt1SentPBOwn]
    iDestruct hown as [%_hbnd128 [hhdr [hes [hct1 [hauth hep]]]]]
    iMod (byteVecOwn_to_dropSlotReady m ptr u.hdr) with [hhdr] as hs0
    iMod (byteVecOwn_to_dropSlotReady m (ptr + 0x18#64) u.es) with [hes] as hs1
    iMod (byteVecOwn_to_dropSlotReady m (ptr + 0x30#64) u.ct1) with [hct1] as hs2
    iMod (ptsToU64_to_uninit (ptr + 0x78#64) u.epoch) with [hep] as hep8
    iDestruct (dropSlotReady_open m.Block 1 ptr) with [hs0] as
      ⟨%cap0, %buf0, %len0, [%hp0 [hcap0 [hbuf0 [hlen0 htail0]]]]⟩
    rcases hp0 with ⟨_h24_0, hcap0_63, _hr0, hne0⟩
    dsimp only [ptsToU64]; wp_steps; wp_branch heq0
    · exact False.elim (cap_add1_eq_contra hcap0_63 heq0)
    · iApply (ipm_cut_step ((ptsToUninit (ptr + 0x48#64) 48 ∗ m.Heap physAvail slotsAvail) -∗
        ct1WP 6 [.i64 (BitVec.ofNat 64 cap0), .i64 ptr]) _)
      iSplitL [hauth hheap]
      · iIntros hk_auth
        cases u.auth with
        | none =>
          wp_drop_opt_none hauth, OptProtoAuthenticatorOwn, (ptr + 0x48#64), 48, 40, skip,
            (iApply hk_auth; iFrame!)
        | some auth =>
          dsimp only [OptProtoAuthenticatorOwn, ProtoAuthenticatorOwn]
          iDestruct hauth as [%_ha48 [hrk hmk]]
          iMod (byteVecOwn_to_dropSlotReady m (ptr + 0x48#64) auth.rootKey) with [hrk] as hsRk
          rw [show (ptr + 0x48#64) + 24#64 = ptr + 0x60#64 by bv_omega]
          iMod (byteVecOwn_to_dropSlotReady m (ptr + 0x60#64) auth.macKey) with [hmk] as hsMk
          iDestruct (dropSlotReady_open m.Block 1 (ptr + 0x48#64)) with [hsRk] as
            ⟨%capA, %bufA, %lenA, [%hpA [hcap [hbuf [hlen htail]]]]⟩
          rcases hpA with ⟨_h24A, hcapA, _hrA, hneA⟩
          dsimp only [ptsToU64]; wp_steps; wp_branch haeq
          · exact False.elim (cap_add1_eq_contra hcapA haeq)
          · wp_cut_finish_slot (ptr + 0x48#64), (ct1WP 4 [.i64 ptr, .i64 (BitVec.ofNat 64 cap0)]),
              [hcap hbuf hlen htail hheap], huRk, wp_steps, capA, capA, bufA, hcapA,
              (try (simp only [Nat.reduceAdd]; wp_steps)),
              (try simp only [Nat.reduceAdd]
               iMod (vecHdr24_to_uninit_off ptr 72 0#64 bufA lenA) with [hcap hbuf hlen] as hu_s),
              (try simp only [Nat.reduceAdd]
               iMod (vecHdr24_to_uninit_off ptr 72 (BitVec.ofNat 64 capA) bufA lenA) with [hcap hbuf hlen] as hu_s)
            wp_drop_slot_off hsMk, ptr, 96, huMk, (ct1WP 6 [.i64 (BitVec.ofNat 64 cap0), .i64 ptr])
            iMergeU [huRk huMk] as huA
            (try dsimp only [VDec.V2.CallCfg.ofFn]); iApply hk_auth; iFrame!
      iIntros [huAuth hheap]
      wp_cut_finish_slot ptr, (ct1WP 8 [.i64 ptr]), [hcap0 hbuf0 hlen0 htail0 hheap], hu0,
        (iRename hcap0 to hcap; iRename hbuf0 to hbuf; iRename hlen0 to hlen; iRename htail0 to htail; wp_steps),
        cap0, cap0, buf0, hcap0_63, skip,
        (iMod (vecHdr24_to_uninit ptr 0#64 buf0 len0) with [hcap hbuf hlen] as hu_s),
        (iMod (vecHdr24_to_uninit ptr (BitVec.ofNat 64 cap0) buf0 len0) with [hcap hbuf hlen] as hu_s)
      wp_drop_slot_off hs1, ptr, 24, hu1, (ct1WP 10 [.i64 ptr])
      wp_drop_last_slot hs2, 1, (ptr + 0x30#64), cap_l, skip,
        (try simp only [Nat.reduceAdd]
         iMod (vecHdr24_to_uninit_off ptr 48 0#64 buf_l len_l) with [hcap hbuf hlen] as hu2),
        (iMod (vecHdr24_to_uninit_off ptr 48 (BitVec.ofNat 64 cap_l) buf_l len_l)
           with [hcap hbuf hlen] as hu2),
        (iMergeU [hu0 hu1 hu2 huAuth hep8] as hu128),
        cliSpqrDropOptPbCt1SentHints, cliSpqrDropOptPbCt1SentIR

/-! ## 3. `drop_in_place<pqrpb::Chain>` (`dropPbChainAtom`) -/

set_option hygiene false in
local macro "chainWP " bid:term:max args:term:max : term =>
  `(VDec.V2.wpBlock onExit
      (VDec.V2.CallCfg.ofFn pl cliSpqrDropPbChainMachCFG cliSpqrDropPbChainHints deallocSN)
      cliSpqrDropPbChainIR ab post $bid $args tailPost)

set_option hygiene false in
local macro "chWPLoc " bid:term:max args:term:max : term =>
  `(VDec.V2.wpBlock onExit
      (VDec.V2.CallCfg.ofFn pl cliSpqrDropPbChainMachCFG cliSpqrDropPbChainHints deallocSN)
      cliSpqrDropPbChainIR allocaBase
      (fun _ => (ptsToUninit ptr 80 ∗ m.Heap physAvail slotsAvail) ∗ emp)
      $bid $args (fun _ => ptsToUninit ptr 80 ∗ m.Heap physAvail slotsAvail))

set_option hygiene false in
local macro "wp_drop_opt_dir " hdir:ident "," dirVal:term "," dirPtr:term "," huOut:ipat ","
    slot1Bid:num "," nextGoal:term "," rwNone:tactic "," rwSlot0:tactic ","
    hdr0Tac:tactic "," hdr1Tac:tactic "," slot2Tac:tactic : tactic =>
  `(tactic| (
    iApply (ipm_cut_step ((ptsToUninit $dirPtr 56 ∗ m.Heap physAvail slotsAvail) -∗ $nextGoal) _)
    iSplitL [$hdir hheap]
    · iIntros hk_dir
      generalize $dirVal = _dirVal
      cases _dirVal with
      | none =>
        wp_drop_opt_none $hdir, OptEpochDirectionPBOwn, $dirPtr, 56, 48, $rwNone,
          (iApply hk_dir; iFrame!)
      | some dd =>
        dsimp only [OptEpochDirectionPBOwn, EpochDirectionPBOwn]
        iDestruct $hdir as ⟨%dpad, [%hdp [hnext [hprev [hctr hdpadP]]]]⟩
        rcases hdp with ⟨_, hdpad⟩
        have hd8 := pair_u32_pad4_to_uninit8 ($dirPtr + 0x30#64) dd.ctr dpad hdpad
        rw [show ($dirPtr + 0x30#64) + 4#64 = $dirPtr + 0x34#64 by bv_omega] at hd8
        iMod (hd8) with [hctr hdpadP] as hu8
        iMod (byteVecOwn_to_dropSlotReady m $dirPtr dd.next) with [hnext] as hsD0
        iMod (byteVecOwn_to_dropSlotReady m ($dirPtr + 0x18#64) dd.prev) with [hprev] as hsD1
        iDestruct (dropSlotReady_open m.Block 1 $dirPtr) with [hsD0] as
          ⟨%capD0, %bufD0, %lenD0, [%hpD0 [hcap [hbuf [hlen htail]]]]⟩
        rcases hpD0 with ⟨_h24D0, hcapD0, _hrD0, hneD0⟩
        dsimp only [ptsToU64]; wp_steps; $rwNone; wp_branch hdeq
        · exact False.elim (cap_add1_eq_contra hcapD0 hdeq)
        · wp_cut_finish_slot $dirPtr,
            (chainWP $slot1Bid [.i64 (elemPtr + 0x38#64), .i64 lenWord, .i64 selfPtr, .i64 bufPtr]),
            [hcap hbuf hlen htail hheap], huD0, wp_steps, capD0, capD0, bufD0, hcapD0,
            $rwSlot0, $hdr0Tac, $hdr1Tac
          $slot2Tac
          iMergeU [huD0 huD1 hu8] as hu56
          (try dsimp only [VDec.V2.CallCfg.ofFn]); iApply hk_dir; iFrame!
    iIntros [$huOut hheap]))

private theorem drop_pb_chain_iter {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (physAvail slotsAvail deallocSN : Nat)
    (hdealloc : DeallocOk pl ctx m deallocSN)
    (ab : VDec.IR.AllocaId → BitVec 64) (post tailPost : List VDec.IR.Val → SepProp)
    (e : ChainEpochPB) (elemPtr lenWord selfPtr bufPtr : BitVec 64) :
    (ctx ∗ ChainEpochPBOwn m.Block elemPtr .full e ∗ m.Heap physAvail slotsAvail ∗
      ((ptsToUninit elemPtr 112 ∗ m.Heap physAvail slotsAvail) -∗
        chainWP 2 [.i64 lenWord, .i64 (elemPtr + 0x38#64), .i64 selfPtr, .i64 bufPtr])) ⊢
    chainWP 3 [.i64 (elemPtr + 0x38#64), .i64 lenWord, .i64 selfPtr, .i64 bufPtr] := by
  have h0 : BitVec.ofNat 64 (56 + 18446744073709551560) = 0#64 := by decide
  have h8 : BitVec.ofNat 64 (56 + 18446744073709551568) = 8#64 := by decide
  have h24 : BitVec.ofNat 64 (56 + 18446744073709551584) = 24#64 := by decide
  have h32 : BitVec.ofNat 64 (56 + 18446744073709551592) = 32#64 := by decide
  iStart as [#hctx [hce [hheap hk]]]
  dsimp only [ChainEpochPBOwn]
  iDestruct hce as [%_hbnd [hsend hrecv]]
  wp_drop_opt_dir hsend, e.send, elemPtr, huSend, 6,
    (chainWP 8 [.i64 (elemPtr + 0x38#64), .i64 lenWord, .i64 selfPtr, .i64 bufPtr]),
    (simp only [h0, BitVec.add_zero]; wp_steps), (simp only [h8]; wp_steps),
    (iMod (vecHdr24_to_uninit elemPtr 0#64 bufD0 lenD0) with [hcap hbuf hlen] as hu_s),
    (iMod (vecHdr24_to_uninit elemPtr (BitVec.ofNat 64 capD0) bufD0 lenD0) with [hcap hbuf hlen] as hu_s),
    (wp_drop_slot_gen hsD1, 1, cap_s, (elemPtr + 0x18#64), huD1,
      (chainWP 8 [.i64 (elemPtr + 0x38#64), .i64 lenWord, .i64 selfPtr, .i64 bufPtr]),
      (simp only [h24]; wp_steps), (simp only [h32, Nat.reduceAdd]; wp_steps),
      (simp only [Nat.reduceAdd]
       iMod (vecHdr24_to_uninit_off elemPtr 24 0#64 buf_s len_s) with [hcap hbuf hlen] as hu_s),
      (iMod (vecHdr24_to_uninit_off elemPtr 24 (BitVec.ofNat 64 cap_s) buf_s len_s)
         with [hcap hbuf hlen] as hu_s))
  wp_drop_opt_dir hrecv, e.recv, (elemPtr + 0x38#64), huRecv, 11,
    (chainWP 2 [.i64 lenWord, .i64 (elemPtr + 0x38#64), .i64 selfPtr, .i64 bufPtr]),
    skip, (try (simp only [Nat.reduceAdd]; wp_steps)),
    (try simp only [Nat.reduceAdd]
     iMod (vecHdr24_to_uninit_off elemPtr 56 0#64 bufD0 lenD0) with [hcap hbuf hlen] as hu_s),
    (try simp only [Nat.reduceAdd]
     iMod (vecHdr24_to_uninit_off elemPtr 56 (BitVec.ofNat 64 capD0) bufD0 lenD0)
       with [hcap hbuf hlen] as hu_s),
    (simp only [Nat.reduceAdd]
     wp_drop_slot_off hsD1, elemPtr, 80, huD1,
       (chainWP 2 [.i64 lenWord, .i64 (elemPtr + 0x38#64), .i64 selfPtr, .i64 bufPtr]))
  iMergeU [huSend huRecv] as hu112
  iApply hk; iFrame!

private theorem drop_pb_chain_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (physAvail slotsAvail deallocSN : Nat)
    (hdealloc : DeallocOk pl ctx m deallocSN)
    (ab : VDec.IR.AllocaId → BitVec 64) (post tailPost : List VDec.IR.Val → SepProp)
    (selfPtr bufPtr : BitVec 64) :
    ∀ (rest : List ChainEpochPB) (e : ChainEpochPB) (elemPtr : BitVec 64),
      (e :: rest).length < 2 ^ 63 → elemPtr.toNat + (e :: rest).length * 112 ≤ 2 ^ 64 →
      (ctx ∗ ChainEpochPBOwn m.Block elemPtr .full e ∗
        ChainEpochPBSliceOwn m.Block (elemPtr + 0x70#64) .full rest ∗ m.Heap physAvail slotsAvail ∗
        ((ptsToUninit elemPtr ((e :: rest).length * 112) ∗ m.Heap physAvail slotsAvail) -∗
          chainWP 13 [.i64 selfPtr, .i64 bufPtr])) ⊢
      chainWP 3
        [.i64 (elemPtr + 0x38#64), .i64 (BitVec.ofNat 64 (e :: rest).length),
         .i64 selfPtr, .i64 bufPtr] := by
  intro rest; induction rest with
  | nil =>
    intro e elemPtr _ _
    iStart as [#hctx [hce [hrest [hheap hk]]]]
    iClear hrest
    iApply (drop_pb_chain_iter m physAvail slotsAvail deallocSN hdealloc ab post tailPost
      e elemPtr 1#64 selfPtr bufPtr)
    iFrame!; iIntros [hu112 hheap]
    wp_steps; wp_branch heq
    · iApply hk; iFrame!
    · exfalso; simp only [AtomSep.conditionHolds_EQ_subPState] at heq; simp at heq
  | cons e2 rest2 ih =>
    intro e elemPtr hlen hbnd
    iStart as [#hctx [hce [hrest [hheap hk]]]]
    iApply (drop_pb_chain_iter m physAvail slotsAvail deallocSN hdealloc ab post tailPost e elemPtr
      (BitVec.ofNat 64 (e :: e2 :: rest2).length) selfPtr bufPtr)
    iFrame!; iIntros [hu112 hheap]
    wp_steps; wp_branch heq
    · exact False.elim (subPState_eq_one_contra (by simp) hlen heq)
    · have hnext_bd := elemPtr_step_bnd elemPtr 112 (e2 :: rest2).length (by simp at hbnd ⊢; omega)
      have hsub : BitVec.ofNat 64 (e :: e2 :: rest2).length - 1#64 =
          BitVec.ofNat 64 (e2 :: rest2).length := by
        simpa [List.length_cons] using ofNat64_sub_one (n := (e :: e2 :: rest2).length)
          (by simp) (by omega)
      rw [hsub,
          show elemPtr + BitVec.ofNat 64 (56 + 112) = (elemPtr + 0x70#64) + 0x38#64 by bv_omega]
      dsimp only [ChainEpochPBSliceOwn]
      iDestruct hrest as [hce2 hrest2]
      iApply (ih e2 (elemPtr + 0x70#64) (by simp at hlen ⊢; omega) hnext_bd)
      iFrame!; iIntros [huRest hheap']
      iDestruct (ptsToUninit_merge (addr := elemPtr) (m := 112) (n := (e2 :: rest2).length * 112))
        with [hu112 huRest] as huAll
      rw [show 112 + (e2 :: rest2).length * 112 = (e :: e2 :: rest2).length * 112 by simp; omega]
      (try dsimp only [VDec.V2.CallCfg.ofFn]); iApply hk; iFrame!

/-- Fixed-budget `AbiCallOk` contract for `drop_glue<pqrpb::Chain>` (`0x50` B). -/
theorem drop_pb_chain_fixed_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (ptr : BitVec 64)
    (pb : ChainPB) (physAvail slotsAvail deallocSN : Nat)
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (hdealloc : DeallocOk pl ctx m deallocSN) :
    AbiCallOk onExit (pl.atomAddr dropPbChainAtom.id) ctx
      (dropGlueFixedSpec m.Heap ptr 0x50 (ChainPBOwn m.Block ptr .full pb)
        physAvail slotsAvail (48 + deallocSN)) := by
  wp_drop_glue_start dropPbChainAtom, cliSpqrDropPbChainMachCFG, cliSpqrDropPbChainHints,
    cliSpqrDropPbChainIR, 0x50, (ChainPBOwn m.Block ptr .full pb), (48 + deallocSN), deallocSN,
    cliSpqrDropPbChain_decompiled
  dsimp only [ChainPBOwn]
  iDestruct hown as ⟨%cap, %bufPtr, [%hp [hcap [hbuf [hlen [hlinksBuf [hnr [hep0 [hep1 [hpar hdir]]]]]]]]]⟩
  rcases hp with ⟨_h80, hlen_le, hcap112, hbufNe, _hal, hbufBd⟩
  have htail := chainPb_tail32_to_uninit (ptr + 0x30#64)
    pb.currentEpoch pb.sendEpoch pb.params pb.direction
  rw [show (ptr + 0x30#64) + 8#64 = ptr + 0x38#64 by bv_omega,
      show (ptr + 0x30#64) + 16#64 = ptr + 0x40#64 by bv_omega,
      show (ptr + 0x30#64) + 28#64 = ptr + 0x4c#64 by bv_omega] at htail
  iMod (htail) with [hep0 hep1 hpar hdir] as huTail32
  iMod (byteVecOwn_to_dropSlotReady m (ptr + 0x18#64) pb.nextRoot) with [hnr] as hsNr
  dsimp only [ptsToU64]
  wp_drop_slice_cut 112, (ptr + 8#64), (ptr + 0x10#64), cap, bufPtr, pb.links,
    hbuf, hlen, hlinksBuf, hlen_le, hbufAll, (chWPLoc 13 [.i64 ptr, .i64 bufPtr]),
    (simp only [ChainEpochPBSliceOwn]),
    (rw [show ptr + 0x10#64 = (ptr + 8#64) + 8#64 by bv_omega]; wp_steps
     rw [show BitVec.ofNat 64 (8 + 8) = 0x10#64 from rfl]),
    (dsimp only [ChainEpochPBSliceOwn]; iDestruct hsl as [hce hrest]; wp_steps; wp_jump
     iApply (drop_pb_chain_loop m physAvail slotsAvail deallocSN hdealloc allocaBase _ _
       ptr bufPtr xs x0 bufPtr (by omega) (by omega))
     iFrame!; iIntros [huUsed hheap])
  wp_cut_finish_slot ptr, (chWPLoc 15 [.i64 ptr]), [hcap hbuf hlen hbufAll hheap], hu0,
    (dsimp only [ptsToU64]; wp_steps; iRename hbufAll to htail; have hcap63 : cap < 2 ^ 63 := by omega),
    (cap * 112), cap, bufPtr, hcap63, (rw [bv_cap_mul112 hcap112]),
    (iMod (vecHdr24_to_uninit ptr 0#64 bufPtr (BitVec.ofNat 64 pb.links.length)) with [hcap hbuf hlen] as hu24),
    (iMod (vecHdr24_to_uninit ptr (BitVec.ofNat 64 cap) bufPtr (BitVec.ofNat 64 pb.links.length)) with [hcap hbuf hlen] as hu24)
  wp_drop_last_slot hsNr, 1, (ptr + 0x18#64), cap_l, skip,
    (try simp only [Nat.reduceAdd]
     iMod (vecHdr24_to_uninit_off ptr 24 0#64 buf_l len_l) with [hcap hbuf hlen] as hu1),
    (iMod (vecHdr24_to_uninit_off ptr 24 (BitVec.ofNat 64 cap_l) buf_l len_l)
       with [hcap hbuf hlen] as hu1),
    (iMergeU [hu0 hu1 huTail32] as hu80),
    cliSpqrDropPbChainHints, cliSpqrDropPbChainIR

/-! ## 4. `drop_in_place<Option<pqrpb::PolynomialEncoder>>` (`dropOptPbPolyEncoderAtom`) -/

set_option hygiene false in
local macro "peWP " bid:term:max args:term:max : term =>
  `(VDec.V2.wpBlock onExit
      (VDec.V2.CallCfg.ofFn pl cliSpqrDropOptPbPolyEncMachCFG cliSpqrDropOptPbPolyEncHints deallocSN)
      cliSpqrDropOptPbPolyEncIR ab post $bid $args tailPost)

set_option hygiene false in
local macro "peWPLoc " bid:term:max args:term:max : term =>
  `(VDec.V2.wpBlock onExit
      (VDec.V2.CallCfg.ofFn pl cliSpqrDropOptPbPolyEncMachCFG cliSpqrDropOptPbPolyEncHints deallocSN)
      cliSpqrDropOptPbPolyEncIR allocaBase
      (fun _ => (ptsToUninit ptr 56 ∗ m.Heap physAvail slotsAvail) ∗ emp)
      $bid $args (fun _ => ptsToUninit ptr 56 ∗ m.Heap physAvail slotsAvail))

set_option hygiene false in
local macro "wp_nested_vec_loop " latchBid:num "," l0Args:term "," l1Args:term : tactic =>
  `(tactic| (
    have h0 : BitVec.ofNat 64 (8 + 18446744073709551608) = 0#64 := by decide
    intro n; induction n with
    | zero =>
      intro elemPtr _ _
      iStart as [#hctx [hslice [hheap hk]]]
      iDestruct (dropSliceReady_cons m.Block 1 elemPtr 0) with [hslice] as [hslot hnil]
      iClear hnil
      wp_drop_slot_gen hslot, 1, cap_s, elemPtr, hu0, (peWP $latchBid $l0Args),
        (simp only [h0, BitVec.add_zero]; wp_steps), skip,
        (iMod (vecHdr24_to_uninit elemPtr 0#64 buf_s len_s) with [hcap hbuf hlen] as hu_s),
        (iMod (vecHdr24_to_uninit elemPtr (BitVec.ofNat 64 cap_s) buf_s len_s)
           with [hcap hbuf hlen] as hu_s)
      wp_steps; wp_branch heq
      · iApply hk; iFrame!
      · exfalso; simp only [AtomSep.conditionHolds_EQ_subPState] at heq; simp at heq
    | succ k ih =>
      intro elemPtr hlen hbnd
      iStart as [#hctx [hslice [hheap hk]]]
      iDestruct (dropSliceReady_cons m.Block 1 elemPtr (k + 1)) with [hslice] as [hslot hrest]
      wp_drop_slot_gen hslot, 1, cap_s, elemPtr, hu0, (peWP $latchBid $l1Args),
        (simp only [h0, BitVec.add_zero]; wp_steps), skip,
        (iMod (vecHdr24_to_uninit elemPtr 0#64 buf_s len_s) with [hcap hbuf hlen] as hu_s),
        (iMod (vecHdr24_to_uninit elemPtr (BitVec.ofNat 64 cap_s) buf_s len_s)
           with [hcap hbuf hlen] as hu_s)
      wp_steps; wp_branch heq
      · exact False.elim (subPState_eq_one_contra (by omega) hlen heq)
      · have hnext_bd := elemPtr_step_bnd elemPtr 24 (k + 1) hbnd
        rw [ofNat64_sub_one (n := k + 2) (by omega) (by omega),
            show elemPtr + BitVec.ofNat 64 (8 + 24) = (elemPtr + 24#64) + 8#64 by bv_omega]
        iApply (ih (elemPtr + 24#64) (by omega) hnext_bd)
        iFrame!; iIntros [huRest hheap']
        iDestruct (ptsToUninit_merge (addr := elemPtr) (m := 24) (n := (k + 1) * 24))
          with [hu0 huRest] as huAll
        rw [show 24 + (k + 1) * 24 = (k + 2) * 24 by omega]
        (try dsimp only [VDec.V2.CallCfg.ofFn]); iApply hk; iFrame!))

private theorem drop_poly_enc_pts_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (physAvail slotsAvail deallocSN : Nat)
    (hdealloc : DeallocOk pl ctx m deallocSN)
    (ab : VDec.IR.AllocaId → BitVec 64) (post tailPost : List VDec.IR.Val → SepProp)
    (cap0 buf0 selfPtr : BitVec 64) :
    ∀ (n : Nat) (elemPtr : BitVec 64),
      n + 1 < 2 ^ 63 → elemPtr.toNat + (n + 1) * 24 ≤ 2 ^ 64 →
      (ctx ∗ DropSliceReady m.Block 1 elemPtr (n + 1) ∗ m.Heap physAvail slotsAvail ∗
        ((ptsToUninit elemPtr ((n + 1) * 24) ∗ m.Heap physAvail slotsAvail) -∗
          peWP 6 [.i64 cap0, .i64 selfPtr, .i64 buf0])) ⊢
      peWP 4
        [.i64 (elemPtr + 8#64), .i64 (BitVec.ofNat 64 (n + 1)),
         .i64 cap0, .i64 selfPtr, .i64 buf0] := by
  wp_nested_vec_loop 3,
    [.i64 1#64, .i64 (elemPtr + 8#64), .i64 cap0, .i64 selfPtr, .i64 buf0],
    [.i64 (BitVec.ofNat 64 (k + 2)), .i64 (elemPtr + 8#64), .i64 cap0, .i64 selfPtr, .i64 buf0]

private theorem drop_poly_enc_polys_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (physAvail slotsAvail deallocSN : Nat)
    (hdealloc : DeallocOk pl ctx m deallocSN)
    (ab : VDec.IR.AllocaId → BitVec 64) (post tailPost : List VDec.IR.Val → SepProp)
    (buf1 selfPtr : BitVec 64) :
    ∀ (n : Nat) (elemPtr : BitVec 64),
      n + 1 < 2 ^ 63 → elemPtr.toNat + (n + 1) * 24 ≤ 2 ^ 64 →
      (ctx ∗ DropSliceReady m.Block 1 elemPtr (n + 1) ∗ m.Heap physAvail slotsAvail ∗
        ((ptsToUninit elemPtr ((n + 1) * 24) ∗ m.Heap physAvail slotsAvail) -∗
          peWP 13 [.i64 selfPtr, .i64 buf1])) ⊢
      peWP 11
        [.i64 (elemPtr + 8#64), .i64 (BitVec.ofNat 64 (n + 1)), .i64 selfPtr, .i64 buf1] := by
  wp_nested_vec_loop 10,
    [.i64 1#64, .i64 (elemPtr + 8#64), .i64 selfPtr, .i64 buf1],
    [.i64 (BitVec.ofNat 64 (k + 2)), .i64 (elemPtr + 8#64), .i64 selfPtr, .i64 buf1]

set_option hygiene false in
local macro "wp_drop_nested_slice " bufAddr:term "," lenAddr:term "," capV:ident "," bufV:ident ","
    listExpr:term "," hbuf:ident "," hlen:ident "," hbufOwn:ident "," hle:ident ","
    outAll:ipat "," joinBid:num "," joinArgs:term "," rwPre:tactic "," loopApp:tactic : tactic =>
  `(tactic| wp_drop_slice_cut 24, $bufAddr, $lenAddr, $capV, $bufV, $listExpr,
      $hbuf, $hlen, $hbufOwn, $hle, $outAll, (peWPLoc $joinBid $joinArgs),
      (simp only [SpqrByteVecSliceOwn, RustVecU8SliceOwn]), $rwPre,
      (iMod (byteVecSliceOwn_to_dropSliceReady m $bufV (x0 :: xs)) with [hsl] as hdrop
       wp_steps; wp_jump; $loopApp; dsimp only [List.length_cons]; iFrame!; iIntros [huUsed hheap]))

/-- Fixed-budget `AbiCallOk` contract for `drop_glue<Option<pqrpb::PolynomialEncoder>>` (`0x38` B). -/
theorem drop_opt_pb_poly_encoder_fixed_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (ptr : BitVec 64)
    (opt : Option PolynomialEncoder) (physAvail slotsAvail deallocSN : Nat)
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (hdealloc : DeallocOk pl ctx m deallocSN) :
    AbiCallOk onExit (pl.atomAddr dropOptPbPolyEncoderAtom.id) ctx
      (dropGlueFixedSpec m.Heap ptr 0x38
        (OptPolyEncoderPBOwn m.Block ptr .full opt) physAvail slotsAvail (64 + deallocSN)) := by
  wp_drop_glue_start dropOptPbPolyEncoderAtom, cliSpqrDropOptPbPolyEncMachCFG,
    cliSpqrDropOptPbPolyEncHints, cliSpqrDropOptPbPolyEncIR, 0x38,
    (OptPolyEncoderPBOwn m.Block ptr .full opt), (64 + deallocSN), deallocSN,
    cliSpqrDropOptPbPolyEnc_decompiled
  cases opt with
  | none =>
    wp_drop_opt_none hown, OptPolyEncoderPBOwn, ptr, 0x38, 48, skip, (wp_steps; wp_ret)
  | some pb =>
    dsimp only [OptPolyEncoderPBOwn, PolynomialEncoderPBOwn, ProtoPolyEncoderOwn]
    iDestruct hown as ⟨%pad, [%hp56 [hpts [hpolys [hidx hpadP]]]]⟩
    rcases hp56 with ⟨_h56, hpad⟩
    dsimp only [SpqrNestedByteVecOwn]
    iDestruct hpts as ⟨%cap0, %buf0, [%hp0 [hcap0 [hbuf0 [hlen0 hptsBuf]]]]⟩
    rcases hp0 with ⟨_, hle0, hc24_0, hne0, _, hbd0⟩
    iDestruct hpolys as ⟨%cap1, %buf1, [%hp1 [hcap1 [hbuf1 [hlen1 hpolysBuf]]]]⟩
    rcases hp1 with ⟨_, hle1, hc24_1, hne1, _, hbd1⟩
    have hidx8 := pair_u32_pad4_to_uninit8 (ptr + 0x30#64) (pbToProtoPolyEncoder pb).idx pad hpad
    rw [show (ptr + 0x30#64) + 4#64 = ptr + 0x34#64 by bv_omega] at hidx8
    iMod (hidx8) with [hidx hpadP] as huIdx8
    dsimp only [ptsToU64]; wp_steps; wp_branch heq0
    · exact False.elim (cap_add1_eq_contra (by omega) heq0)
    · wp_drop_nested_slice (ptr + 8#64), (ptr + 16#64), cap0, buf0,
        (pbToProtoPolyEncoder pb).pts, hbuf0, hlen0, hptsBuf, hle0, hptsAll,
        6, [.i64 (BitVec.ofNat 64 cap0), .i64 ptr, .i64 buf0],
        (rw [show ptr + 16#64 = (ptr + 8#64) + 8#64 by bv_omega]; wp_steps
         rw [show BitVec.ofNat 64 (8 + 8) = 16#64 from rfl]),
        (iApply (drop_poly_enc_pts_loop m physAvail slotsAvail deallocSN hdealloc allocaBase _ _
          (BitVec.ofNat 64 cap0) buf0 ptr xs.length buf0
          (by simp at hll; omega) (by simp at hll; omega)))
      wp_cut_finish_slot ptr, (peWPLoc 8 [.i64 ptr]), [hcap0 hbuf0 hlen0 hptsAll hheap], hu0,
        (wp_steps; iRename hcap0 to hcap; iRename hbuf0 to hbuf; iRename hlen0 to hlen
         iRename hptsAll to htail; have hc0_63 : cap0 < 2 ^ 63 := by omega),
        (cap0 * 24), cap0, buf0, hc0_63, (rw [bv_cap_mul24 hc24_0]),
        (iMod (vecHdr24_to_uninit ptr 0#64 buf0 (BitVec.ofNat 64 (pbToProtoPolyEncoder pb).pts.length))
           with [hcap hbuf hlen] as hu0),
        (iMod (vecHdr24_to_uninit ptr (BitVec.ofNat 64 cap0) buf0
           (BitVec.ofNat 64 (pbToProtoPolyEncoder pb).pts.length)) with [hcap hbuf hlen] as hu0)
      wp_drop_nested_slice (ptr + 0x18#64 + 8#64), (ptr + 0x18#64 + 16#64), cap1, buf1,
        (pbToProtoPolyEncoder pb).polys, hbuf1, hlen1, hpolysBuf, hle1, hpolysAll,
        13, [.i64 ptr, .i64 buf1],
        (rw [show ptr + BitVec.ofNat 64 (24 + 8) = ptr + 32#64 by bv_omega,
             show ptr + BitVec.ofNat 64 (24 + 16) = (ptr + 32#64) + 8#64 by bv_omega]),
        (iApply (drop_poly_enc_polys_loop m physAvail slotsAvail deallocSN hdealloc allocaBase _ _
          buf1 ptr xs.length buf1 (by simp at hll; omega) (by simp at hll; omega)))
      wp_steps; wp_branch hcbz1
      · rcases (cap_ofNat64_eq_zero_iff (by omega)).mp hcbz1 with rfl
        try simp only [BitVec.ofNat_add, ← BitVec.add_assoc]
        iMod (vecHdr24_to_uninit (ptr + 0x18#64) 0#64 buf1
          (BitVec.ofNat 64 (pbToProtoPolyEncoder pb).polys.length)) with [hcap1 hbuf1 hlen1] as hu1
        iClear hpolysAll
        iMergeU [hu0 hu1 huIdx8] as hu56
        wp_steps; wp_ret
      · have hc1 : cap1 ≠ 0 := by rintro rfl; simp at hcbz1
        simp only [hc1, ↓reduceIte]
        iDestruct hpolysAll as [hbu hblk]
        wp_steps; rw [bv_cap_mul24 hc24_1]
        try simp only [BitVec.ofNat_add, ← BitVec.add_assoc]
        iMod (vecHdr24_to_uninit (ptr + 0x18#64) (BitVec.ofNat 64 cap1) buf1
          (BitVec.ofNat 64 (pbToProtoPolyEncoder pb).polys.length)) with [hcap1 hbuf1 hlen1] as hu1
        iMergeU [hu0 hu1 huIdx8] as hu56
        wp_dealloc_tail buf1, (cap1 * 24), cliSpqrDropOptPbPolyEncHints, cliSpqrDropOptPbPolyEncIR

end LibsignalBinary.Proofs.Cli.SpqrSendDropPb
