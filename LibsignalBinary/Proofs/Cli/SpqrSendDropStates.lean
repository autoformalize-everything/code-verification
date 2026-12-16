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
public import LibsignalBinary.Proofs.Cli.SpqrSendOwn -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendDropBase
import ProofLib.IPM
import ProofLib.VDec.V2
import LibsignalBinary.Proofs.Cli.VDecIpmBase
import LibsignalBinary.Proofs.Cli.VDecIpmTactics
import LibsignalBinary.Proofs.Cli.SpqrSendDefs
import LibsignalBinary.Proofs.Cli.SpqrSendDropLeaf
import LibsignalBinary.Proofs.Cli.SpqrSendDropPoly
import GeneratedLean.VDec.CliSpqrDropStatesDecomp

/-!
# `libsignal_cli_ratchet` `States` Drop Glue (`Cli.SpqrSendDropStates`)

Proves `drop_states_fixed_ok` (`dropStatesAtom`, dispatching over `dropStatesJtAtom` across
all 11 `States` variants) in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.SpqrSendDropStates

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk SepProp SepPersistent Entails emp ptsTo ptsToU64 ptsToUninit ptsTo_uninit_of_full
)
open AtomSep.ObjLink (
  LinkPlacement CodeAtomLoaded RODataAtomLoaded roDataAtomLoaded_realizes_bytes realizeRODataBytes
)
open AtomSep.ABI.V2 (CallSpec CallSig FnSpecAt fnSpecAt_of_abiCallOk)
open AtomSep.IPM (ptsToU64_to_uninit)
open VDec.Lift (FrameLayout)
open CryptoGames.LibsignalSession (ShaCompress)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoVerification.LibsignalSpqrV1 (
  PolyEncoder PolyDecoder States spqrPolyApi spqrAuthApi
)
open CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt (Ct1Sent)
open LibsignalBinary.Generated.Cli (
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtCs9vWyNfiRYgx_4spqr8encoding10polynomial11PolyDecoderECsc0EQJte0mPO_21libsignal_cli_ratchetAtomId
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtCs9vWyNfiRYgx_4spqr8encoding10polynomial11PolyEncoderECsc0EQJte0mPO_21libsignal_cli_ratchetAtomId
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtNtCs9vWyNfiRYgx_4spqr2v19unchunked7send_ct7Ct1SentECsc0EQJte0mPO_21libsignal_cli_ratchetAtomId
)
open LibsignalBinary.Proofs.Cli.SpqrSendPlacement (
  dropStatesAtom dropStatesJtAtom dropPolyDecoderAtom dropPolyEncoderAtom dropUnchunkedCt1SentAtom
  CliSpqrSendPlacement CliSpqrSendLoadedCtx
)
open LibsignalBinary.Proofs.Cli.SpqrSendDefs (
  SpqrByteVecOwn AuthenticatorOwn PolyEncoderOwn PolyDecoderOwn
)
open LibsignalBinary.Proofs.Cli.SpqrSendOwn (
  PolyEncoderTag64Own UnchunkedKeysUnsampledOwn UnchunkedHeaderSentOwn
  UnchunkedEkSentOwn UnchunkedEkSentCt1ReceivedOwn UnchunkedNoHeaderReceivedOwn
  UnchunkedHeaderReceivedOwn UnchunkedCt1SentOwn UnchunkedCt1SentEkReceivedOwn
  UnchunkedCt2SentOwn ChunkedHeaderSentOwn ChunkedCt1ReceivedOwn
  ChunkedEkSentCt1ReceivedOwn ChunkedEkReceivedCt1SampledOwn ChunkedCt2SampledOwn StatesOwn
)
open LibsignalBinary.Proofs.Cli.SpqrSendDropBase (
  DeallocOk freeBlockNoRefundCallSpec dealloc_no_refund_fnSpecAt
  dropGlueFixedSpec dropGlueCallSpec atomVeneers_of_placement
  byteVecOwn_to_dropSlotReady ipm_cut_step dropSlotReady_open
  vecHdr24_to_uninit_off cap_ofNat64_eq_zero_iff
)
open LibsignalBinary.Proofs.Cli.SpqrSendDropLeaf (drop_unchunked_ct1_sent_fixed_ok)
open LibsignalBinary.Proofs.Cli.SpqrSendDropPoly (
  drop_poly_decoder_fixed_ok drop_poly_encoder_fixed_ok drop_poly_encoder_tag64_fixed_ok
)
open GeneratedLean.VDec.CliSpqrDropStatesDecomp (
  cliSpqrDropStatesMachCFG cliSpqrDropStatesHints cliSpqrDropStatesIR cliSpqrDropStates_decompiled
)

/-! ## 1. Callee `FnSpecAt` Bridges, Jump-Table Helpers, & Shared Macros -/

private abbrev polyEncDropId :=
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtCs9vWyNfiRYgx_4spqr8encoding10polynomial11PolyEncoderECsc0EQJte0mPO_21libsignal_cli_ratchetAtomId

private abbrev polyDecDropId :=
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtCs9vWyNfiRYgx_4spqr8encoding10polynomial11PolyDecoderECsc0EQJte0mPO_21libsignal_cli_ratchetAtomId

private abbrev ucCt1DropId :=
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtNtCs9vWyNfiRYgx_4spqr2v19unchunked7send_ct7Ct1SentECsc0EQJte0mPO_21libsignal_cli_ratchetAtomId

private theorem drop_fnSpecAt_add0 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {aid : AtomSep.ObjLink.AtomId}
    (aid' : AtomSep.ObjLink.AtomId)
    {heap : Nat → Nat → SepProp} {ptr : BitVec 64} {sz : Nat} {ownP : SepProp} {pa sa sn : Nat}
    (h : AbiCallOk onExit (pl.atomAddr aid) ctx (dropGlueFixedSpec heap ptr sz ownP pa sa sn))
    (haid : aid = aid' := by rfl) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr aid' + 0#64) (dropGlueCallSpec heap ptr sz ownP pa sa sn) := by
  subst haid; rw [BitVec.add_zero]; exact fnSpecAt_of_abiCallOk h

private theorem jt_byte_at {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) (k : Nat) (b : BitVec 8)
    (hk : k < dropStatesJtAtom.bytes.length) (hb : dropStatesJtAtom.bytes[k] = b) :
    ctx ⊢ ptsTo (pl.atomAddr dropStatesJtAtom.id + BitVec.ofNat 64 k) .discarded [b] := by
  have hro : ctx ⊢ RODataAtomLoaded dropStatesJtAtom pl :=
    Entails.trans hctx (by unfold CliSpqrSendLoadedCtx; sep_cancel)
  have hbytes : ctx ⊢ ptsTo (pl.atomAddr dropStatesJtAtom.id) .discarded dropStatesJtAtom.bytes :=
    Entails.trans hro (roDataAtomLoaded_realizes_bytes dropStatesJtAtom pl (by decide))
  have hlen10 : dropStatesJtAtom.bytes.length = 10 := rfl
  have hsplit : dropStatesJtAtom.bytes =
      dropStatesJtAtom.bytes.take k ++ ([b] ++ dropStatesJtAtom.bytes.drop (k + 1)) := by
    rw [← hb]; simp
  refine Entails.trans hbytes ?_
  rw [hsplit, AtomSep.ptsTo_append (by simp [hlen10]; omega),
      AtomSep.ptsTo_append (by simp [hlen10]; omega),
      List.length_take_of_le (Nat.le_of_lt hk)]
  change (ptsTo (pl.atomAddr dropStatesJtAtom.id) .discarded _ ∗
    ptsTo (pl.atomAddr dropStatesJtAtom.id + BitVec.ofNat 64 k) .discarded [b] ∗ _) ⊢
    ptsTo (pl.atomAddr dropStatesJtAtom.id + BitVec.ofNat 64 k) .discarded [b]
  iStart as [_ [hbk _]]; iExact hbk

private theorem polyEncoderTag64_peek (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (enc : PolyEncoder) :
    PolyEncoderTag64Own block p .full enc ⊢
      ∃ₛ tag : BitVec 64, ⌜tag = 0#64 ∨ tag = 1#64⌝ ∗
        ptsToU64 p .full tag ∗ (ptsToU64 p .full tag -∗ PolyEncoderTag64Own block p .full enc) := by
  iStart as h
  dsimp only [PolyEncoderTag64Own]
  iDestruct h as ⟨%pad1, [%hp [hidx [hpad hbody]]]⟩
  cases hs : enc.s with
  | points pts =>
    dsimp only; iDestruct hbody as [%h16 [htag hpts]]
    iExists 0#64; iFrame!; iIntros htag'; iExists pad1; iFrame!
  | polys polys =>
    dsimp only; iDestruct hbody as [%h16 [htag hpolys]]
    iExists 1#64; iFrame!; iIntros htag'; iExists pad1; iFrame!

set_option hygiene false in
local macro "stWP " bid:term:max : term =>
  `(VDec.V2.wpBlock onExit
      (VDec.V2.CallCfg.ofFn pl cliSpqrDropStatesMachCFG cliSpqrDropStatesHints (32 + deallocSN))
      cliSpqrDropStatesIR ab
      (fun _ => (ptsToUninit ptr 0x3a0 ∗ m.Heap physAvail slotsAvail) ∗ emp)
      $bid [.i64 ptr] (fun _ => ptsToUninit ptr 0x3a0 ∗ m.Heap physAvail slotsAvail))

set_option hygiene false in
local macro "wp_states_slot " hv:ident "," vVal:term "," off:num "," nextBid:num ","
    huOut:ipat "," callPre:tactic : tactic =>
  `(tactic| (
    iRename $hv to hv_cur
    iMod (byteVecOwn_to_dropSlotReady m (ptr + BitVec.ofNat 64 $off) $vVal)
      with [hv_cur] as hslot_cur
    wp_drop_slot_gen hslot_cur, 1, cap_s, (ptr + BitVec.ofNat 64 $off), $huOut,
      (stWP $nextBid), skip,
      (try simp only [Nat.reduceAdd]; $callPre),
      (try simp only [Nat.reduceAdd]
       iMod (vecHdr24_to_uninit_off ptr $off 0#64 buf_s len_s) with [hcap hbuf hlen] as hu_s),
      (try simp only [Nat.reduceAdd]
       iMod (vecHdr24_to_uninit_off ptr $off (BitVec.ofNat 64 cap_s) buf_s len_s)
         with [hcap hbuf hlen] as hu_s)))

set_option hygiene false in
local macro "wp_call_glue " aidId:ident "," okTerm:term "," argPtr:term "," sz:term ","
    ownPred:term "," hArg:ident "," huOut:ipat : tactic =>
  `(tactic| (
    iDestruct (drop_fnSpecAt_add0 $aidId $okTerm) with [#hctx] as #hglueSpec
    wp_call (dropGlueCallSpec m.Heap $argPtr $sz $ownPred physAvail slotsAvail (32 + deallocSN))
    dsimp only [dropGlueCallSpec, CallSpec.fn1_void, CallSpec.a64, CallSpec.listGetD,
      AtomSep.ABI.V2.AbiVal.as64]
    iSplitL [$hArg hheap]
    · iFrame!
    iIntros [$huOut hheap]; iClear hglueSpec))

set_option hygiene false in
local macro "wp_tail_glue " aidId:ident "," okTerm:term "," argPtr:term "," sz:term ","
    ownPred:term "," hArg:ident "," huOut:ipat : tactic =>
  `(tactic| (
    iDestruct (drop_fnSpecAt_add0 $aidId $okTerm) with [#hctx] as #hglueSpec
    wp_tail_call (dropGlueCallSpec m.Heap $argPtr $sz $ownPred physAvail slotsAvail (32 + deallocSN))
    · dsimp only [dropGlueCallSpec, CallSpec.fn1_void, CallSig.c, cliSpqrDropStatesHints]; omega
    dsimp only [dropGlueCallSpec, CallSpec.fn1_void, CallSpec.a64, CallSpec.listGetD,
      AtomSep.ABI.V2.AbiVal.as64, cliSpqrDropStatesIR]
    iSplitL [$hArg hheap]
    · iFrame!
    iSplitL []
    · iFrame!
    iIntros %_rv [$huOut hheap]))

set_option hygiene false in
local macro "wp_call_enc " argPtr:term "," enc:term "," hArg:ident "," huOut:ipat : tactic =>
  `(tactic| wp_call_glue polyEncDropId,
      (drop_poly_encoder_fixed_ok m $argPtr $enc physAvail slotsAvail deallocSN hpl hctx hdealloc),
      $argPtr, 0x190, (PolyEncoderOwn m.Block $argPtr .full $enc), $hArg, $huOut)

set_option hygiene false in
local macro "wp_tail_enc " argPtr:term "," enc:term "," hArg:ident "," huOut:ipat : tactic =>
  `(tactic| wp_tail_glue polyEncDropId,
      (drop_poly_encoder_fixed_ok m $argPtr $enc physAvail slotsAvail deallocSN hpl hctx hdealloc),
      $argPtr, 0x190, (PolyEncoderOwn m.Block $argPtr .full $enc), $hArg, $huOut)

set_option hygiene false in
local macro "wp_tail_dec " argPtr:term "," dec:term "," hArg:ident "," huOut:ipat : tactic =>
  `(tactic| wp_tail_glue polyDecDropId,
      (drop_poly_decoder_fixed_ok m $argPtr $dec physAvail slotsAvail deallocSN hpl hctx hdealloc),
      $argPtr, 0x190, (PolyDecoderOwn m.Block $argPtr .full $dec), $hArg, $huOut)

set_option hygiene false in
local macro "wp_call_uc " argPtr:term "," u:term "," hArg:ident "," huOut:ipat : tactic =>
  `(tactic| wp_call_glue ucCt1DropId,
      (drop_unchunked_ct1_sent_fixed_ok m $argPtr $u physAvail slotsAvail deallocSN hpl hctx hdealloc),
      $argPtr, 0x80, (UnchunkedCt1SentOwn m.Block $argPtr .full $u), $hArg, $huOut)

/-! ## 2. Per-Arm Continuation Helpers -/

section Helpers

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
variable (m : MallocngIface onExit pl) (ptr : BitVec 64) (physAvail slotsAvail deallocSN : Nat)
variable (ab : VDec.IR.AllocaId → BitVec 64)
variable (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
variable (hdealloc : DeallocOk pl ctx m deallocSN)
include hpl hctx hdealloc

private abbrev bvAt (off : Nat) (v : List (BitVec 8)) : SepProp :=
  SpqrByteVecOwn m.Block (ptr + BitVec.ofNat 64 off) .full v

private theorem finish_b2_enc4 (enc : PolyEncoder) (v0 v1 v2 v3 : List (BitVec 8)) (epoch : BitVec 64) :
    (ctx ∗ ptsToUninit ptr 8 ∗ PolyEncoderOwn m.Block (ptr + 8#64) .full enc ∗
      bvAt m ptr 0x198 v0 ∗ bvAt m ptr 0x1b0 v1 ∗ bvAt m ptr 0x1c8 v2 ∗ bvAt m ptr 0x1e0 v3 ∗
      ptsToU64 (ptr + 0x1f8#64) .full epoch ∗ ptsToUninit (ptr + 0x200#64) 416 ∗ m.Heap physAvail slotsAvail) ⊢
    stWP 2 := by
  iStart as [#hctx [huTag [henc [hv0 [hv1 [hv2 [hv3 [hep [huTail hheap]]]]]]]]]
  wp_states_slot hv0, v0, 0x198, 4, hu0, skip
  wp_states_slot hv1, v1, 0x1b0, 6, hu1, skip
  wp_states_slot hv2, v2, 0x1c8, 8, hu2, skip
  wp_states_slot hv3, v3, 0x1e0, 59, hu3, (wp_jump; wp_steps)
  wp_steps; wp_tail_enc (ptr + 8#64), enc, henc, huEnc
  iReclaimMerge [huTag huEnc hu0 hu1 hu2 hu3 hep huTail] as hall; iModIntro; iFrame!

private theorem finish_b24_hdr_sent (enc : PolyEncoder) (dec : PolyDecoder)
    (v0 v1 v2 : List (BitVec 8)) (epoch : BitVec 64) :
    (ctx ∗ ptsToUninit ptr 8 ∗ PolyEncoderOwn m.Block (ptr + 8#64) .full enc ∗
      bvAt m ptr 0x198 v0 ∗ bvAt m ptr 0x1b0 v1 ∗ bvAt m ptr 0x1c8 v2 ∗
      ptsToU64 (ptr + 0x1e0#64) .full epoch ∗ PolyDecoderOwn m.Block (ptr + 0x1e8#64) .full dec ∗
      ptsToUninit (ptr + 0x378#64) 40 ∗ m.Heap physAvail slotsAvail) ⊢ stWP 24 := by
  iStart as [#hctx [huTag [henc [hv0 [hv1 [hv2 [hep [hdec [huTail hheap]]]]]]]]]
  wp_states_slot hv0, v0, 0x198, 26, hu0, skip
  wp_states_slot hv1, v1, 0x1b0, 28, hu1, skip
  wp_states_slot hv2, v2, 0x1c8, 30, hu2, skip
  wp_steps; wp_call_enc (ptr + 8#64), enc, henc, huEnc
  wp_steps; wp_tail_dec (ptr + 0x1e8#64), dec, hdec, huDec
  iReclaimMerge [huTag huEnc hu0 hu1 hu2 hep huDec huTail] as hall; iModIntro; iFrame!

private theorem finish_b10_ek_sent_ct1 (dec : PolyDecoder) (v0 v1 v2 v3 : List (BitVec 8)) (epoch : BitVec 64) :
    (ctx ∗ ptsToUninit ptr 8 ∗ bvAt m ptr 8 v0 ∗ bvAt m ptr 0x20 v1 ∗ bvAt m ptr 0x38 v2 ∗
      bvAt m ptr 0x50 v3 ∗ ptsToU64 (ptr + 0x68#64) .full epoch ∗
      PolyDecoderOwn m.Block (ptr + 0x70#64) .full dec ∗ ptsToUninit (ptr + 0x200#64) 416 ∗
      m.Heap physAvail slotsAvail) ⊢ stWP 10 := by
  iStart as [#hctx [huTag [hv0 [hv1 [hv2 [hv3 [hep [hdec [huTail hheap]]]]]]]]]
  wp_states_slot hv0, v0, 0x8, 12, hu0, skip
  wp_states_slot hv1, v1, 0x20, 14, hu1, skip
  wp_states_slot hv2, v2, 0x38, 16, hu2, skip
  wp_states_slot hv3, v3, 0x50, 18, hu3, skip
  wp_steps; wp_tail_dec (ptr + 0x70#64), dec, hdec, huDec
  iReclaimMerge [huTag hu0 hu1 hu2 hu3 hep huDec huTail] as hall; iModIntro; iFrame!

private theorem finish_b32_no_hdr_recv (dec : PolyDecoder) (v0 v1 : List (BitVec 8)) (epoch : BitVec 64) :
    (ctx ∗ ptsToUninit ptr 8 ∗ bvAt m ptr 8 v0 ∗ bvAt m ptr 0x20 v1 ∗
      ptsToU64 (ptr + 0x38#64) .full epoch ∗ PolyDecoderOwn m.Block (ptr + 0x40#64) .full dec ∗
      ptsToUninit (ptr + 0x1d0#64) 464 ∗ m.Heap physAvail slotsAvail) ⊢ stWP 32 := by
  iStart as [#hctx [huTag [hv0 [hv1 [hep [hdec [huTail hheap]]]]]]]
  wp_states_slot hv0, v0, 0x8, 34, hu0, skip
  wp_states_slot hv1, v1, 0x20, 36, hu1, skip
  wp_steps; wp_tail_dec (ptr + 0x40#64), dec, hdec, huDec
  iReclaimMerge [huTag hu0 hu1 hep huDec huTail] as hall; iModIntro; iFrame!

private theorem finish_b37_hdr_recv (dec : PolyDecoder) (v0 v1 v2 : List (BitVec 8)) (epoch : BitVec 64) :
    (ctx ∗ ptsToUninit ptr 8 ∗ bvAt m ptr 8 v0 ∗ bvAt m ptr 0x20 v1 ∗ bvAt m ptr 0x38 v2 ∗
      ptsToU64 (ptr + 0x50#64) .full epoch ∗ PolyDecoderOwn m.Block (ptr + 0x58#64) .full dec ∗
      ptsToUninit (ptr + 0x1e8#64) 440 ∗ m.Heap physAvail slotsAvail) ⊢ stWP 37 := by
  iStart as [#hctx [huTag [hv0 [hv1 [hv2 [hep [hdec [huTail hheap]]]]]]]]
  wp_states_slot hv0, v0, 0x8, 39, hu0, skip
  wp_states_slot hv1, v1, 0x20, 41, hu1, skip
  wp_states_slot hv2, v2, 0x38, 43, hu2, skip
  wp_steps; wp_tail_dec (ptr + 0x58#64), dec, hdec, huDec
  iReclaimMerge [huTag hu0 hu1 hu2 hep huDec huTail] as hall; iModIntro; iFrame!

private theorem finish_b44_ct2_sampled (enc : PolyEncoder) (v0 v1 : List (BitVec 8)) (epoch : BitVec 64) :
    (ctx ∗ ptsToUninit ptr 8 ∗ PolyEncoderOwn m.Block (ptr + 8#64) .full enc ∗
      bvAt m ptr 0x198 v0 ∗ bvAt m ptr 0x1b0 v1 ∗ ptsToU64 (ptr + 0x1c8#64) .full epoch ∗
      ptsToUninit (ptr + 0x1d0#64) 464 ∗ m.Heap physAvail slotsAvail) ⊢ stWP 44 := by
  iStart as [#hctx [huTag [henc [hv0 [hv1 [hep [huTail hheap]]]]]]]
  wp_states_slot hv0, v0, 0x198, 46, hu0, skip
  wp_states_slot hv1, v1, 0x1b0, 59, hu1, (wp_jump; wp_steps)
  wp_steps; wp_tail_enc (ptr + 8#64), enc, henc, huEnc
  iReclaimMerge [huTag huEnc hu0 hu1 hep huTail] as hall; iModIntro; iFrame!

private theorem finish_b48_ek_recv_ct1 (enc : PolyEncoder) (v0 v1 v2 v3 v4 : List (BitVec 8)) (epoch : BitVec 64) :
    (ctx ∗ ptsToUninit ptr 8 ∗ PolyEncoderOwn m.Block (ptr + 8#64) .full enc ∗
      bvAt m ptr 0x198 v0 ∗ bvAt m ptr 0x1b0 v1 ∗ bvAt m ptr 0x1c8 v2 ∗ bvAt m ptr 0x1e0 v3 ∗
      bvAt m ptr 0x1f8 v4 ∗ ptsToU64 (ptr + 0x210#64) .full epoch ∗ ptsToUninit (ptr + 0x218#64) 392 ∗
      m.Heap physAvail slotsAvail) ⊢ stWP 48 := by
  iStart as [#hctx [huTag [henc [hv0 [hv1 [hv2 [hv3 [hv4 [hep [huTail hheap]]]]]]]]]]
  wp_states_slot hv0, v0, 0x198, 50, hu0, skip
  wp_states_slot hv1, v1, 0x1b0, 52, hu1, skip
  wp_states_slot hv2, v2, 0x1c8, 54, hu2, skip
  wp_states_slot hv3, v3, 0x1e0, 56, hu3, skip
  wp_states_slot hv4, v4, 0x1f8, 59, hu4, (wp_jump; wp_steps)
  wp_steps; wp_tail_enc (ptr + 8#64), enc, henc, huEnc
  iReclaimMerge [huTag huEnc hu0 hu1 hu2 hu3 hu4 hep huTail] as hall; iModIntro; iFrame!

end Helpers

/-! ## 3. Jump-Table Dispatch & `drop_states_fixed_ok` -/

private theorem wpSwitchG_of_find {onJump : VDec.IR.BlockId → List VDec.IR.Val → SepProp}
    {env : List VDec.IR.Val} {v : BitVec 64} {tgt : VDec.IR.BlockId} {args : List Nat}
    (cases : List (BitVec 64 × VDec.IR.BlockId × List Nat))
    (hfind : cases.find? (fun c => c.1 == v) = some (v, tgt, args)) :
    onJump tgt (VDec.IR.envGetList env args) ⊢ VDec.V2.wpSwitchG onJump env v cases := by
  induction cases with
  | nil => simp at hfind
  | cons hd tl ih =>
    rcases hd with ⟨k, t, a⟩
    dsimp only [VDec.V2.wpSwitchG, List.find?] at hfind ⊢
    by_cases hvk : v = k
    · subst hvk
      simp only [beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hfind
      rcases hfind with ⟨_, rfl, rfl⟩
      iStart as h; iSplit
      · iIntros %_h; iExact h
      · iIntros %hne; exfalso; exact hne rfl
    · have hne : (k == v) = false := beq_eq_false_iff_ne.mpr (Ne.symm hvk)
      rw [hne] at hfind
      iStart as h; iSplit
      · iIntros %heq; exfalso; exact hvk heq
      · iIntros %_h; iApply (ih hfind); iExact h

private theorem dispatch_b0_b1_jt {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (ab : VDec.IR.AllocaId → BitVec 64) (retPost tailPost : List VDec.IR.Val → SepProp)
    (deallocSN : Nat) (ptr tag : BitVec 64) (idx : Nat) (b : BitVec 8) (tgtBid : VDec.IR.BlockId)
    (hidx_eq : (if Arm64.ConditionHolds Arm64.CondCode.HI (AtomSep.subPState tag 1#64) = true
        then tag - 2#64 else BitVec.zeroExtend 64 7#32) = BitVec.ofNat 64 idx)
    (hhi_false : Arm64.ConditionHolds Arm64.CondCode.HI
      (AtomSep.subPState (BitVec.ofNat 64 idx) 9#64) = false)
    (hk : idx < dropStatesJtAtom.bytes.length) (hb : dropStatesJtAtom.bytes[idx] = b)
    (hfind : [(0x31#64, 20, [4]), (0x0#64, 2, [4]), (0x3d#64, 24, [4]), (0x13#64, 10, [4]),
              (0x5a#64, 32, [4]), (0x68#64, 37, [4]), (0x52#64, 31, [4]), (0x84#64, 48, [4]),
              (0x2b#64, 19, [4])].find? (fun c => c.1 == BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b))
             = some (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b), tgtBid, [4])) :
    (ctx ∗ ptsToU64 ptr .full tag ∗
      (ptsToU64 ptr .full tag -∗
        VDec.V2.wpBlock onExit
          (VDec.V2.CallCfg.ofFn pl cliSpqrDropStatesMachCFG cliSpqrDropStatesHints (32 + deallocSN))
          cliSpqrDropStatesIR ab retPost tgtBid [.i64 ptr] tailPost)) ⊢
    VDec.V2.wpBlock onExit
      (VDec.V2.CallCfg.ofFn pl cliSpqrDropStatesMachCFG cliSpqrDropStatesHints (32 + deallocSN))
      cliSpqrDropStatesIR ab retPost 0 [.i64 ptr] tailPost := by
  iStart as [#hctx [htag hk_tgt]]
  dsimp only [ptsToU64]
  wp_steps; rw [hidx_eq]; wp_branch hhi
  · exfalso; rw [hhi_false] at hhi; cases hhi
  · iDestruct (jt_byte_at hctx idx b hk hb) with [#hctx] as #hjt
    wp_steps
    rw [show cliSpqrDropStatesMachCFG.symSigs[4]? =
      some (.atom dropStatesJtAtom.id 0, 0, 0) from rfl]
    dsimp only; rw [BitVec.add_zero]; wp_steps
    refine VDec.V2.wpTermG_switch_step (A := VDec.V2.arm64V2Arch) ?_
    dsimp only [GeneratedLean.VDec.CliSpqrDropStatesDecomp.cliSpqrDropStates_ir_1, VDec.IR.envGet,
      List.getD, List.getElem?_cons_zero, Option.getD, VDec.IR.Val.as64]
    refine AtomSep.IPM.EnvsEntails.conseq_goal (wpSwitchG_of_find _ hfind) ?_
    dsimp only [VDec.IR.envGetList, VDec.IR.envGet, List.map, List.getD,
      List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD]
    iClear hjt; iApply hk_tgt; iExact htag

set_option hygiene false in
local macro "wp_dispatch_jt " tagVal:term "," idx:num "," byteVal:term "," tgtBid:num : tactic =>
  `(tactic| (
    iApply (dispatch_b0_b1_jt hctx allocaBase _ _ deallocSN ptr $tagVal $idx $byteVal $tgtBid
      (by decide) (by decide) (by decide) (by decide) (by decide))
    iFrame!
    iIntros htag))

set_option hygiene false in
local macro "wp_reclaim_tag_tail " tagVal:term "," tailOff:term : tactic =>
  `(tactic| (
    iMod (ptsToU64_to_uninit ptr $tagVal) with [htag] as huTag
    have htf := ptsTo_uninit_of_full (ptr + $tailOff) tail; rw [htlen] at htf
    iMod (htf) with [htail] as huTail))

/-- Fixed-budget `AbiCallOk` contract for `drop_glue<spqr::v1::chunked::states::States>` (`0x3a0` B). -/
theorem drop_states_fixed_ok {F : ShaCompress} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (ptr : BitVec 64)
    (st : States spqrPolyApi (spqrAuthApi F)) (physAvail slotsAvail deallocSN : Nat)
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (hdealloc : DeallocOk pl ctx m deallocSN) :
    AbiCallOk onExit (pl.atomAddr dropStatesAtom.id) ctx
      (dropGlueFixedSpec m.Heap ptr 0x3a0
        (StatesOwn m.Block ptr .full st) physAvail slotsAvail (64 + deallocSN)) := by
  wp_drop_glue_start dropStatesAtom, cliSpqrDropStatesMachCFG, cliSpqrDropStatesHints,
    cliSpqrDropStatesIR, 0x3a0, (StatesOwn m.Block ptr .full st), (64 + deallocSN),
    (32 + deallocSN), cliSpqrDropStates_decompiled
  let ab := allocaBase
  cases st with
  | keysUnsampled s =>
    dsimp only [StatesOwn, UnchunkedKeysUnsampledOwn, AuthenticatorOwn]
    iDestruct hown as ⟨%tail, [%hp [htag [[%_huc [[%_h48 [hrk hmk]] hep]] htail]]]⟩
    rcases hp with ⟨_, htlen⟩
    wp_dispatch_jt 2#64, 0, 0x31#8, 20
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    wp_reclaim_tag_tail 2#64, 0x40#64
    wp_states_slot hrk, s.uc.auth.rootKey, 0x8, 22, hu0, skip
    iMod (byteVecOwn_to_dropSlotReady m (ptr + 0x20#64) s.uc.auth.macKey) with [hmk] as hsMk
    wp_drop_last_slot hsMk, 1, (ptr + 0x20#64), cap_l, (try simp only [Nat.reduceAdd]),
      (try simp only [Nat.reduceAdd]
       iMod (vecHdr24_to_uninit_off ptr 0x20 0#64 buf_l len_l) with [hcap hbuf hlen] as hu1),
      (try simp only [Nat.reduceAdd]
       iMod (vecHdr24_to_uninit_off ptr 0x20 (BitVec.ofNat 64 cap_l) buf_l len_l)
         with [hcap hbuf hlen] as hu1),
      (iReclaimMerge [huTag hu0 hu1 hep huTail] as hall),
      cliSpqrDropStatesHints, cliSpqrDropStatesIR
  | keysSampled s =>
    dsimp only [StatesOwn, UnchunkedHeaderSentOwn, AuthenticatorOwn]
    iDestruct hown as ⟨%tail, [%hp [htag [henc [[%_huc [[%_ha [hrk hmk]] [hek [hdk hep]]]] htail]]]]⟩
    rcases hp with ⟨_, htlen⟩
    wp_dispatch_jt 3#64, 1, 0x00#8, 2; wp_reclaim_tag_tail 3#64, 0x200#64
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    iApply (finish_b2_enc4 m ptr physAvail slotsAvail deallocSN ab hpl hctx hdealloc
      s.sending_hdr s.uc.auth.rootKey s.uc.auth.macKey s.uc.ek s.uc.dk s.uc.epoch); iFrame!
  | headerSent s =>
    dsimp only [StatesOwn, ChunkedHeaderSentOwn, UnchunkedEkSentOwn, AuthenticatorOwn]
    iDestruct hown as ⟨%tail, [%hp [htag [[%_hch [henc [[%_huc [[%_ha [hrk hmk]] [hdk hep]]] hdec]]] htail]]]⟩
    rcases hp with ⟨_, htlen⟩
    wp_dispatch_jt 4#64, 2, 0x3d#8, 24; wp_reclaim_tag_tail 4#64, 0x378#64
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    iApply (finish_b24_hdr_sent m ptr physAvail slotsAvail deallocSN ab hpl hctx hdealloc
      s.sending_ek s.receiving_ct1 s.uc.auth.rootKey s.uc.auth.macKey s.uc.dk s.uc.epoch); iFrame!
  | ct1Received s =>
    dsimp only [StatesOwn, ChunkedCt1ReceivedOwn, UnchunkedEkSentCt1ReceivedOwn, AuthenticatorOwn]
    iDestruct hown as ⟨%tail, [%hp [htag [[%_hch [henc [%_huc [[%_ha [hrk hmk]] [hdk [hct1 hep]]]]]] htail]]]⟩
    rcases hp with ⟨_, htlen⟩
    wp_dispatch_jt 5#64, 3, 0x00#8, 2; wp_reclaim_tag_tail 5#64, 0x200#64
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    iApply (finish_b2_enc4 m ptr physAvail slotsAvail deallocSN ab hpl hctx hdealloc
      s.sending_ek s.uc.auth.rootKey s.uc.auth.macKey s.uc.dk s.uc.ct1 s.uc.epoch); iFrame!
  | ekSentCt1Received s =>
    dsimp only [StatesOwn, ChunkedEkSentCt1ReceivedOwn, UnchunkedEkSentCt1ReceivedOwn, AuthenticatorOwn]
    iDestruct hown as ⟨%tail, [%hp [htag [[%_hch [[%_huc [[%_ha [hrk hmk]] [hdk [hct1 hep]]]] hdec]] htail]]]⟩
    rcases hp with ⟨_, htlen⟩
    wp_dispatch_jt 6#64, 4, 0x13#8, 10; wp_reclaim_tag_tail 6#64, 0x200#64
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    iApply (finish_b10_ek_sent_ct1 m ptr physAvail slotsAvail deallocSN ab hpl hctx hdealloc
      s.receiving_ct2 s.uc.auth.rootKey s.uc.auth.macKey s.uc.dk s.uc.ct1 s.uc.epoch); iFrame!
  | noHeaderReceived s =>
    dsimp only [StatesOwn, UnchunkedNoHeaderReceivedOwn, AuthenticatorOwn]
    iDestruct hown as ⟨%tail, [%hp [htag [[%_huc [[%_ha [hrk hmk]] hep]] [hdec htail]]]]⟩
    rcases hp with ⟨_, htlen⟩
    wp_dispatch_jt 7#64, 5, 0x5a#8, 32; wp_reclaim_tag_tail 7#64, 0x1d0#64
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    iApply (finish_b32_no_hdr_recv m ptr physAvail slotsAvail deallocSN ab hpl hctx hdealloc
      s.receiving_hdr s.uc.auth.rootKey s.uc.auth.macKey s.uc.epoch); iFrame!
  | headerReceived s =>
    dsimp only [StatesOwn, UnchunkedHeaderReceivedOwn, AuthenticatorOwn]
    iDestruct hown as ⟨%tail, [%hp [htag [[%_huc [[%_ha [hrk hmk]] [hhdr hep]]] [hdec htail]]]]⟩
    rcases hp with ⟨_, htlen⟩
    wp_dispatch_jt 8#64, 6, 0x68#8, 37; wp_reclaim_tag_tail 8#64, 0x1e8#64
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    iApply (finish_b37_hdr_recv m ptr physAvail slotsAvail deallocSN ab hpl hctx hdealloc
      s.receiving_ek s.uc.auth.rootKey s.uc.auth.macKey s.uc.hdr s.uc.epoch); iFrame!
  | ct1Sampled s =>
    dsimp only [StatesOwn]
    iDestruct hown as [%_hbnd [henc [huc hdec]]]
    iApply (ipm_cut_step ((PolyEncoderTag64Own m.Block ptr .full s.sending_ct1) -∗ stWP 31) _)
    iSplitL [henc]
    · iIntros hk31
      iDestruct (polyEncoderTag64_peek m.Block ptr s.sending_ct1)
        with [henc] as ⟨%tag, [%htag [htagP hrepack]]⟩
      rcases htag with rfl | rfl
      · iApply (dispatch_b0_b1_jt hctx allocaBase _ _ deallocSN ptr 0#64 7 0x52#8 31
          (by decide) (by decide) (by decide) (by decide) (by decide))
        iFrame!; iIntros htagP'
        (try dsimp only [VDec.V2.CallCfg.ofFn]); iApply hk31; iApply hrepack; iExact htagP'
      · iApply (dispatch_b0_b1_jt hctx allocaBase _ _ deallocSN ptr 1#64 7 0x52#8 31
          (by decide) (by decide) (by decide) (by decide) (by decide))
        iFrame!; iIntros htagP'
        (try dsimp only [VDec.V2.CallCfg.ofFn]); iApply hk31; iApply hrepack; iExact htagP'
    iIntros henc; wp_steps
    wp_call_uc (ptr + 0x190#64), s.uc, huc, huUc
    wp_steps
    wp_call_glue polyEncDropId,
      (drop_poly_encoder_tag64_fixed_ok m ptr s.sending_ct1
        physAvail slotsAvail deallocSN hpl hctx hdealloc), ptr, 0x190,
      (PolyEncoderTag64Own m.Block ptr .full s.sending_ct1), henc, huEnc
    wp_steps; wp_tail_dec (ptr + 0x210#64), s.receiving_ek, hdec, huDec
    iMergeU [huEnc huUc huDec] as hall; iModIntro; iFrame!
  | ekReceivedCt1Sampled s =>
    dsimp only [StatesOwn, ChunkedEkReceivedCt1SampledOwn, UnchunkedCt1SentEkReceivedOwn,
      AuthenticatorOwn]
    iDestruct hown as ⟨%tail, [%hp [htag [[%_hch [henc [%_huc [[%_ha [hrk hmk]] [hes [hek [hct1 hep]]]]]]] htail]]]⟩
    rcases hp with ⟨_, htlen⟩
    wp_dispatch_jt 10#64, 8, 0x84#8, 48; wp_reclaim_tag_tail 10#64, 0x218#64
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    iApply (finish_b48_ek_recv_ct1 m ptr physAvail slotsAvail deallocSN ab hpl hctx hdealloc
      s.sending_ct1 s.uc.auth.rootKey s.uc.auth.macKey s.uc.es s.uc.ek s.uc.ct1 s.uc.epoch); iFrame!
  | ct1Acknowledged s =>
    dsimp only [StatesOwn]
    iDestruct hown as ⟨%tail, [%hp [htag [huc [hdec htail]]]]⟩
    rcases hp with ⟨_, htlen⟩
    wp_dispatch_jt 11#64, 9, 0x2b#8, 19; wp_reclaim_tag_tail 11#64, 0x218#64
    wp_steps; wp_call_uc (ptr + 8#64), s.uc, huc, huUc
    wp_steps; wp_tail_dec (ptr + 0x88#64), s.receiving_ek, hdec, huDec
    iMergeU [huTag huUc huDec huTail] as hall; iModIntro; iFrame!
  | ct2Sampled s =>
    dsimp only [StatesOwn, ChunkedCt2SampledOwn, UnchunkedCt2SentOwn, AuthenticatorOwn]
    iDestruct hown as ⟨%tail, [%hp [htag [[%_hch [henc [%_huc [[%_ha [hrk hmk]] hep]]]] htail]]]⟩
    rcases hp with ⟨_, htlen⟩
    dsimp only [ptsToU64]
    have hidx12 : (if Arm64.ConditionHolds Arm64.CondCode.HI (AtomSep.subPState 12#64 1#64) = true
        then 12#64 - 2#64 else BitVec.zeroExtend 64 7#32) = 10#64 := by decide
    wp_steps
    refine AtomSep.IPM.EnvsEntails.conseq_goal (by rw [hidx12]; exact Entails.rfl) ?_
    wp_branch hhi
    · wp_reclaim_tag_tail 12#64, 0x1d0#64
      rw [show BitVec.ofNat 64 (8 + 400) = 0x198#64 from rfl,
          show BitVec.ofNat 64 (8 + 400 + 24) = 0x1b0#64 from rfl,
          show BitVec.ofNat 64 (8 + 400 + 48) = 0x1c8#64 from rfl]
      iApply (finish_b44_ct2_sampled m ptr physAvail slotsAvail deallocSN ab hpl hctx hdealloc
        s.sending_ct2 s.uc.auth.rootKey s.uc.auth.macKey s.uc.epoch)
      dsimp only [bvAt, ptsToU64]; iFrame!
    · exfalso; revert hhi; decide

end LibsignalBinary.Proofs.Cli.SpqrSendDropStates
