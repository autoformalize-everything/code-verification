/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64 -- proof-setup: allow-public-import
public import ProofLib -- proof-setup: allow-public-import
public import ProofLib.VDec -- proof-setup: allow-public-import
public import VerifiedLibraries.Mallocng -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Model -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Gf16Accel -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.SpqrV1Sync.SendTotal.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendOwn -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendExtDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendCutPoints -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendRelocStates -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendVDecBase -- proof-setup: allow-public-import
import VerifiedLibraries.MuslRust
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Cli.SpqrSendExtSpqrSpecs
import LibsignalBinary.Proofs.Cli.SpqrSendPureBridge
import LibsignalBinary.Proofs.Cli.SpqrSendReloc
import GeneratedLean.VDec.CliSpqrSendDecomp

/-!
# VDec Non-KEM `States::send` Arms (`B15..B22`, `B33..B36`, `B48..B49`) (`Cli.SpqrSendVDecArmsSimple`)

Proves all 9 non-KEM `States::send` arms in `GeneratedLean.VDec.CliSpqrSendDecomp.cliSpqrSendIR`
parametrically over any CPS continuation at `B50`, so each arm proof serves both the normal
(`spqr_send_coins_ok`) and panic (`spqr_send_coins_panic`) paths without duplication.
Also exports the shared join blocks `b33_ct1_sampled_join_ok` and `b48_keys_sampled_join_ok`
for `SpqrSendVDecArmKU` and `SpqrSendVDecArmHR`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.SpqrSendVDecArmsSimple

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp Dfrac Entails emp ptsTo ptsToU16 ptsToU64 ptsToUninit
  sepConj_mono_left sepExists_intro pure_sepConj_intro_left pure_sepConj_elim_left
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  MlKem Chunk PolyEncoder PolyDecoder Message States spqrPolyApi spqrAuthApi
)
open CryptoVerification.SpqrV1Sync.SendTotal (BOkTight)
open LibsignalBinary.Proofs.Spqr.Gf16Accel (SpqrOnceStorageInv)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord)
open LibsignalBinary.Proofs.Cli.SpqrSendDefs (ChunkOwn PolyEncoderOwn PolyDecoderOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendOwn (
  PolyEncoderTag64Own UnchunkedHeaderSentOwn UnchunkedEkSentOwn
  UnchunkedEkSentCt1ReceivedOwn UnchunkedNoHeaderReceivedOwn
  UnchunkedCt1SentOwn UnchunkedCt1SentEkReceivedOwn UnchunkedCt2SentOwn
  ChunkedHeaderSentOwn ChunkedCt1ReceivedOwn
  ChunkedEkReceivedCt1SampledOwn ChunkedCt2SampledOwn
  ChunkedEkSentCt1ReceivedOwn StatesOwn
)
open LibsignalBinary.Proofs.Cli.SpqrSendExtSpqrSpecs (sendChunkSingleSpec sendChunkBraidSpec)
open LibsignalBinary.Proofs.Cli.SpqrSendExtDeps (
  CliSpqrSendBudgets NextChunkExtraPre NextChunkExtraPost
)
open LibsignalBinary.Proofs.Cli.SpqrSendCutPoints (
  MsgSlotAt0c00 OptEsSlotAt0c00 sendChunkBraidTag64Spec
)
open LibsignalBinary.Proofs.Cli.SpqrSendPureBridge (
  bokTight_encWF_keysSampled bokTight_encWF_headerSent bokTight_encWF_ct1Received
  bokTight_encWF_ct1Sampled bokTight_encWF_ekReceivedCt1Sampled bokTight_encWF_ct2Sampled
)
open LibsignalBinary.Proofs.Cli.SpqrSendReloc (Relocatable relocatable_polyEncoderOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendRelocStates (
  statesTagWord StatesBodyOwn relocatable_statesBodyOwn statesOwn_iff_tag_and_body
  relocatable_unchunkedHeaderSentOwn relocatable_unchunkedEkSentOwn
  relocatable_unchunkedEkSentCt1ReceivedOwn relocatable_unchunkedCt1SentOwn
  relocatable_unchunkedCt1SentEkReceivedOwn relocatable_unchunkedCt2SentOwn
  relocatable_chunkedHeaderSentOwn relocatable_chunkedCt1ReceivedOwn
  relocatable_chunkedEkReceivedCt1SampledOwn relocatable_chunkedCt2SampledOwn
)
open LibsignalBinary.Proofs.Cli.SpqrSendVDecBase (
  cliSpqrSendCallees ptsTo_split2 ptsTo_join2 q16_roundtrip chunk_idx_ext
  ncExtraPre_intro optEs_none_intro
)
open GeneratedLean.VDec.CliSpqrSendDecomp (cliSpqrSendIR)
open VDec.IR (AllocaId IRReaches Val)

/-! ## 1. Shared Chunk, MsgSlot, & Join Helpers (`B33..B34`, `B48..B49`) -/

theorem chunkOwn_split16 (ptr : BitVec 64) (c : Chunk) :
    ChunkOwn ptr .full c ⊢ ∃ₛ (c0 c1 : List (BitVec 8)),
      ⌜c0.length = 16 ∧ c1.length = 16 ∧ c.data.toList = c0 ++ c1⌝ ∗
      ptsTo ptr .full c0 ∗ ptsTo (ptr + 16#64) .full c1 ∗ ptsToU16 (ptr + 32#64) .full c.index := by
  unfold ChunkOwn; apply pure_sepConj_elim_left; intro hbnd
  have h32 : c.data.toList.length = 32 := c.data.toList_length
  have hsp := ptsTo_split2 ptr c.data.toList 16 16 h32 (by omega)
  refine Entails.trans ?_ (sepExists_intro _ (c.data.toList.take 16))
  refine Entails.trans ?_ (sepExists_intro _ (c.data.toList.drop 16))
  rw [hsp]; sep_cancel
  exact ⟨by simp [h32], by simp [h32], (List.take_append_drop 16 c.data.toList).symm⟩

theorem chunkOwn_split16_at (ptr a0 a1 a2 : BitVec 64) (c : Chunk)
    (h0 : ptr = a0) (h1 : ptr + 16#64 = a1) (h2 : ptr + 32#64 = a2) :
    ChunkOwn ptr .full c ⊢ ∃ₛ (c0 c1 : List (BitVec 8)),
      ⌜c0.length = 16 ∧ c1.length = 16 ∧ c.data.toList = c0 ++ c1⌝ ∗
      ptsTo a0 .full c0 ∗ ptsTo a1 .full c1 ∗ ptsToU16 a2 .full c.index := by
  subst h0; subst h1; subst h2; exact chunkOwn_split16 ptr c

theorem chunkOwn_pack16 (dst : BitVec 64) (c : Chunk) (c0 c1 : List (BitVec 8))
    (hdst : dst.toNat + 0x22 ≤ 2 ^ 64) (hc0 : c0.length = 16) (hc1 : c1.length = 16)
    (hcat : c.data.toList = c0 ++ c1) :
    (ptsTo dst .full c0 ∗ ptsTo (dst + 16#64) .full c1 ∗ ptsToU16 (dst + 32#64) .full c.index) ⊢
      ChunkOwn dst .full c := by
  unfold ChunkOwn
  have hj := ptsTo_join2 dst (dst + 16#64) c0 c1 16 16 rfl hc0 hc1 (by omega)
  rw [← hcat] at hj; sep_rw [hj]; exact pure_sepConj_intro_left hdst Entails.rfl

private theorem ct1Sampled_cmn1_false {F : ShaCompress}
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Sampled spqrPolyApi (spqrAuthApi F)) :
    ((statesTagWord (.ct1Sampled s) + 1#64) == 0#64) = false := by
  rcases s with ⟨_, ⟨_, _ | _⟩, _⟩ <;> simp only [statesTagWord] <;> decide

/-- Pack `ChunkOwn (ab0 + 0x550) ∗ ptsToUninit (ab0 + 0x550 + 34) 4 ⊢ MsgSlotAt0c00 ...`. -/
local macro "pack_msg_chunk" ab:ident chunk:ident ep:term "," tag:term "," payload:term : tactic =>
  `(tactic| (
    have hmsg : (ChunkOwn ($ab 0 + 0x550#64) .full $chunk ∗ ptsToUninit ($ab 0 + 0x550#64 + 34#64) 4) ⊢
        MsgSlotAt0c00 ($ab 0) $ep $tag { epoch := $ep, payload := $payload } := by
      rw [show $ab 0 + 0x550#64 + 34#64 = $ab 0 + 0x572#64 by bv_omega]
      dsimp only [MsgSlotAt0c00]
      exact pure_sepConj_intro_left rfl (pure_sepConj_intro_left rfl Entails.rfl)
    ir_sep_rw [hmsg]
  ))

section ArmsSimple

variable {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
  (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (B : CliSpqrSendBudgets)
  (abortPre : SepProp) (callocStack : Nat) (ab : AllocaId → BitVec 64) (retQ : List Val → SepProp)

local macro "spqrIR" bid:term "," args:term "," pre:term : term =>
  `(IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ
      $bid $args $pre)

local macro "ArmSlotPre" r:term : term =>
  `(ptsToUninit (ab 0 + 0x550#64) 38 ∗ ptsToUninit (ab 0 + 0x580#64) 16 ∗
    ptsToUninit (ab 0 + 0x590#64) 0x398 ∗ $r)

set_option hygiene false in
local macro "ArmB50Post" ep:term "," mTag:term "," payload:term "," st':term "," rest:term : term =>
  `(MsgSlotAt0c00 (ab 0) $ep $mTag { epoch := $ep, payload := $payload } ∗
    OptEsSlotAt0c00 m.Block (ab 0) vecNoneNicheWord x27 none ∗
    StatesBodyOwn m.Block (ab 0 + 0x590#64) .full $st' ∗
    ptsToUninit (ab 0 + 0x950#64) 0x3a0 ∗ $rest)

/-- Shared `B49 -> B50` trampoline (`esCap = -1#64`). -/
theorem b49_to_b50_ok (epoch msgTag stTag sretPtr x27 : BitVec 64) (P : SepProp)
    (hk : spqrIR 50, [.i64 epoch, .i64 msgTag, .i64 stTag, .i64 sretPtr,
      .i64 vecNoneNicheWord, .i64 x27], P) :
    spqrIR 49, [.i64 epoch, .i64 msgTag, .i64 stTag, .i64 sretPtr, .i64 x27], P := by
  ir_enter; exact hk

/-- Shared `B48 -> B49 -> B50` join for `KeysSampled` (`msgTag = 1`, `stTag = 3`), used by both
`B20` (`KeysSampled`) and `B47` (`KeysUnsampled`). -/
theorem b48_keys_sampled_join_ok (epoch sretPtr x27 : BitVec 64) (P : SepProp)
    (hk : spqrIR 50, [.i64 epoch, .i64 1#64, .i64 3#64, .i64 sretPtr,
      .i64 vecNoneNicheWord, .i64 x27], P) :
    spqrIR 48, [.i64 epoch, .i64 sretPtr, .i64 x27], P := by
  ir_enter
  exact b49_to_b50_ok pl m F K B abortPre callocStack ab retQ epoch 1#64 3#64 sretPtr x27 P hk

/-- Shared `B33 -> B34 -> B50` join for `Ct1Sampled` (`msgTag = 5`, `stTag ≠ -1`), used by both
`B19` (`Ct1Sampled`) and `B32` (`HeaderReceived`). -/
theorem b33_ct1_sampled_join_ok (stTag sretPtr dropCap epoch esCap esPtr : BitVec 64)
    (htag : (stTag + 1#64 == 0#64) = false) (P : SepProp)
    (hk : spqrIR 50, [.i64 epoch, .i64 5#64, .i64 stTag, .i64 sretPtr, .i64 esCap, .i64 esPtr], P) :
    spqrIR 33, [.i64 stTag, .i64 sretPtr, .i64 dropCap, .i64 epoch, .i64 esCap, .i64 esPtr], P := by
  ir_enter; ir_branch_bv hbr
  · exfalso; rw [htag] at hbr; cases hbr
  · ir_enter; exact hk

/-! ## 2. Pure-Copy Arms (`B15` `ekSentCt1Received`, `B16` `ct1Acknowledged`, `B21` `noHeaderReceived`) -/

/-- Shared `B22 -> B49 -> B50` copy for `ct1Acknowledged` and `noHeaderReceived` (`msgTag = 0`). -/
private theorem b22_copy_to_b50 (st : States spqrPolyApi (spqrAuthApi F))
    (epoch sretPtr : BitVec 64)
    (h590 : (ab 0 + 0x590#64).toNat + 0x398 ≤ 2 ^ 64)
    (h950 : (ab 0 + 0x950#64).toNat + 0x3a0 ≤ 2 ^ 64) (R : SepProp)
    (hk : ∀ x27 : BitVec 64,
      spqrIR 50, [.i64 epoch, .i64 0#64, .i64 (statesTagWord st), .i64 sretPtr,
        .i64 vecNoneNicheWord, .i64 x27],
        (StatesBodyOwn m.Block (ab 0 + 0x590#64) .full st ∗
         ptsToUninit (ab 0 + 0x958#64) 0x398 ∗ R)) :
    spqrIR 22, [.i64 epoch, .i64 (statesTagWord st), .i64 sretPtr],
      (StatesBodyOwn m.Block (ab 0 + 0x958#64) .full st ∗
       ptsToUninit (ab 0 + 0x590#64) 0x398 ∗ R) := by
  have h958 : (ab 0 + 0x958#64).toNat + 0x398 ≤ 2 ^ 64 := by bv_omega
  ir_sep_rw [relocatable_statesBodyOwn m.Block st (ab 0 + 0x958#64) h958]
  ir_exists bs; ir_exists H; ir_pure_left ⟨hbs_len, hrec⟩
  ir_enter
  ir_call (memcpyUninitSpec .full bs)
  · ir_steps; ir_undef x27
    ir_sep_rw [hrec (ab 0 + 0x590#64) h590]
    ir_alloca_reclaim (ab 0 + 0x958#64), 0x398
    exact b49_to_b50_ok pl m F K B abortPre callocStack ab retQ epoch 0#64 (statesTagWord st)
      sretPtr x27 _ (VDec.IR.IRReaches.conseq (by sep_perm) (hk x27))
  · exact ⟨.full, bs, rfl⟩

-- Finish `B16`/`B21` after `StatesBodyOwn` is packed at `ab 0 + 0x958#64`.
set_option hygiene false in
local macro "prove_b22_arm" ucOwn:ident "," epOff:term "," epAbs:term "," dOff0:term "," dOff1:term ","
    tOff0:term "," tOff1:term "," bodyPre:term "," stExpr:term "," epExpr:term : tactic =>
  `(tactic| (
    dsimp only [StatesOwn, $ucOwn:ident]
    ir_exists tail; ir_pure_left ⟨_, htail⟩; ir_pure_left hbd_uc
    have ha0 : ab 0 + 0x950#64 + 8#64 = ab 0 + 0x958#64 := by bv_omega
    have ha1 : ab 0 + 0x958#64 + $epOff = ab 0 + $epAbs := by bv_omega
    have ha2 : ab 0 + 0x950#64 + $dOff0 = ab 0 + 0x958#64 + $dOff1 := by bv_omega
    have ha3 : ab 0 + 0x950#64 + $tOff0 = ab 0 + 0x958#64 + $tOff1 := by bv_omega
    rw [ha0] at hbd_uc ⊢; rw [ha1, ha2, ha3]
    ir_enter; ir_steps
    have hpackBody : ($bodyPre) ⊢ StatesBodyOwn m.Block (ab 0 + 0x958#64) .full $stExpr := by
      dsimp only [StatesBodyOwn, $ucOwn:ident]; rw [ha1]
      refine Entails.trans ?_ (sepExists_intro _ tail)
      refine pure_sepConj_intro_left ⟨by bv_omega, htail⟩ ?_
      exact Entails.trans (by sep_perm) (sepConj_mono_left _ (pure_sepConj_intro_left hbd_uc Entails.rfl))
    ir_sep_rw [hpackBody]
    ir_alloca_reclaim (ab 0 + 0x950#64), 8
    refine VDec.IR.IRReaches.conseq (by sep_perm)
      (b22_copy_to_b50 pl m F K B abortPre callocStack ab retQ $stExpr $epExpr sretPtr h590 h950 _ ?_)
    intro x27
    ir_alloca_reclaim (ab 0 + 0x950#64), 0x3a0, [8, 0x398]
    ir_sep_rw [optEs_none_intro m.Block (ab 0) x27]
    have hmsg : ptsToUninit (ab 0 + 0x550#64) 38 ⊢
        MsgSlotAt0c00 (ab 0) $epExpr 0#64 { epoch := $epExpr, payload := .none } := by
      dsimp only [MsgSlotAt0c00]; exact pure_sepConj_intro_left rfl (pure_sepConj_intro_left rfl Entails.rfl)
    ir_sep_rw [hmsg]
    exact VDec.IR.IRReaches.conseq (by sep_perm) (hk x27)
  ))

/-- Arm 1 (`B15`): `States::EkSentCt1Received` (`msg = { epoch, payload := .ct1Ack ... }`, `msgTag = 4`). -/
theorem b15_arm_ekSentCt1Received_ok
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.EkSentCt1Received spqrPolyApi (spqrAuthApi F))
    (sretPtr : BitVec 64)
    (h590 : (ab 0 + 0x590#64).toNat + 0x398 ≤ 2 ^ 64)
    (h950 : (ab 0 + 0x950#64).toNat + 0x3a0 ≤ 2 ^ 64) (R : SepProp)
    (hk : ∀ x27 : BitVec 64,
      spqrIR 50, [.i64 s.uc.epoch, .i64 4#64, .i64 (statesTagWord (.ekSentCt1Received s)),
        .i64 sretPtr, .i64 vecNoneNicheWord, .i64 x27],
        (ArmB50Post s.uc.epoch, 4#64, .ct1Ack true, (.ekSentCt1Received s), R)) :
    spqrIR 15, [.i64 (statesTagWord (.ekSentCt1Received s)), .i64 sretPtr],
      (ArmSlotPre (StatesOwn m.Block (ab 0 + 0x950#64) .full (.ekSentCt1Received s) ∗ R)) := by
  dsimp only [StatesOwn, ChunkedEkSentCt1ReceivedOwn, UnchunkedEkSentCt1ReceivedOwn]
  ir_exists tail; ir_pure_left ⟨_, htail⟩; ir_pure_left hbd_ch; ir_pure_left hbd_uc
  have ha0 : ab 0 + 0x950#64 + 8#64 = ab 0 + 0x958#64 := by bv_omega
  have ha1 : ab 0 + 0x958#64 + 0x60#64 = ab 0 + 0x9b8#64 := by bv_omega
  have ha2 : ab 0 + 0x950#64 + 0x200#64 = ab 0 + 0x958#64 + 0x1f8#64 := by bv_omega
  rw [ha0] at hbd_ch hbd_uc ⊢; rw [ha1, ha2]
  ir_enter; ir_steps
  have hpackBody : (SpqrSendDefs.AuthenticatorOwn m.Block (ab 0 + 0x958#64) .full s.uc.auth ∗
      SpqrSendDefs.SpqrByteVecOwn m.Block (ab 0 + 0x958#64 + 0x30#64) .full s.uc.dk ∗
      SpqrSendDefs.SpqrByteVecOwn m.Block (ab 0 + 0x958#64 + 0x48#64) .full s.uc.ct1 ∗
      ptsToU64 (ab 0 + 0x9b8#64) .full s.uc.epoch ∗
      PolyDecoderOwn m.Block (ab 0 + 0x958#64 + 0x68#64) .full s.receiving_ct2 ∗
      ptsTo (ab 0 + 0x958#64 + 0x1f8#64) .full tail) ⊢
      StatesBodyOwn m.Block (ab 0 + 0x958#64) .full (.ekSentCt1Received s) := by
    dsimp only [StatesBodyOwn, ChunkedEkSentCt1ReceivedOwn, UnchunkedEkSentCt1ReceivedOwn]; rw [ha1]
    refine Entails.trans ?_ (sepExists_intro _ tail)
    refine pure_sepConj_intro_left ⟨by bv_omega, htail⟩ ?_
    exact Entails.trans (by sep_perm) (sepConj_mono_left _ (pure_sepConj_intro_left hbd_ch
      (sepConj_mono_left _ (pure_sepConj_intro_left hbd_uc Entails.rfl))))
  ir_sep_rw [hpackBody]
  ir_sep_rw [relocatable_statesBodyOwn m.Block (.ekSentCt1Received s) (ab 0 + 0x958#64) (by bv_omega)]
  ir_exists bs; ir_exists H; ir_pure_left ⟨hbs_len, hrec⟩
  ir_call (memcpyUninitSpec .full bs)
  · ir_steps; ir_undef x27
    ir_sep_rw [hrec (ab 0 + 0x590#64) h590]
    ir_alloca_reclaim (ab 0 + 0x950#64), 0x3a0, [8, 0x398]
    ir_sep_rw [optEs_none_intro m.Block (ab 0) x27]
    have hmsg : ptsToUninit (ab 0 + 0x550#64) 38 ⊢
        MsgSlotAt0c00 (ab 0) s.uc.epoch 4#64 { epoch := s.uc.epoch, payload := .ct1Ack true } := by
      dsimp only [MsgSlotAt0c00]; exact pure_sepConj_intro_left rfl (pure_sepConj_intro_left rfl Entails.rfl)
    ir_sep_rw [hmsg]
    exact b49_to_b50_ok pl m F K B abortPre callocStack ab retQ s.uc.epoch 4#64
      (statesTagWord (.ekSentCt1Received s)) sretPtr x27 _
      (VDec.IR.IRReaches.conseq (by sep_perm) (hk x27))
  · exact ⟨.full, bs, rfl⟩
  · exact ⟨by rw [hbs_len]; decide, by bv_omega, by bv_omega⟩

/-- Arm 2 (`B16`): `States::Ct1Acknowledged` (`msg = { epoch, payload := .none }`, `msgTag = 0`). -/
theorem b16_arm_ct1Acknowledged_ok
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Acknowledged spqrPolyApi (spqrAuthApi F))
    (sretPtr : BitVec 64)
    (h590 : (ab 0 + 0x590#64).toNat + 0x398 ≤ 2 ^ 64)
    (h950 : (ab 0 + 0x950#64).toNat + 0x3a0 ≤ 2 ^ 64) (R : SepProp)
    (hk : ∀ x27 : BitVec 64,
      spqrIR 50, [.i64 s.uc.epoch, .i64 0#64, .i64 (statesTagWord (.ct1Acknowledged s)),
        .i64 sretPtr, .i64 vecNoneNicheWord, .i64 x27],
        (ArmB50Post s.uc.epoch, 0#64, .none, (.ct1Acknowledged s), R)) :
    spqrIR 16, [.i64 (statesTagWord (.ct1Acknowledged s)), .i64 sretPtr],
      (ArmSlotPre (StatesOwn m.Block (ab 0 + 0x950#64) .full (.ct1Acknowledged s) ∗ R)) := by
  prove_b22_arm UnchunkedCt1SentOwn, 0x78#64, 0x9d0#64, 0x88#64, 0x80#64, 0x218#64, 0x210#64,
    (SpqrSendDefs.AuthenticatorOwn m.Block (ab 0 + 0x958#64) .full s.uc.auth ∗
     SpqrSendDefs.SpqrByteVecOwn m.Block (ab 0 + 0x958#64 + 0x30#64) .full s.uc.hdr ∗
     SpqrSendDefs.SpqrByteVecOwn m.Block (ab 0 + 0x958#64 + 0x48#64) .full s.uc.es ∗
     SpqrSendDefs.SpqrByteVecOwn m.Block (ab 0 + 0x958#64 + 0x60#64) .full s.uc.ct1 ∗
     ptsToU64 (ab 0 + 0x9d0#64) .full s.uc.epoch ∗
     PolyDecoderOwn m.Block (ab 0 + 0x958#64 + 0x80#64) .full s.receiving_ek ∗
     ptsTo (ab 0 + 0x958#64 + 0x210#64) .full tail), (.ct1Acknowledged s), s.uc.epoch

/-- Arm 3 (`B21`): `States::NoHeaderReceived` (`msg = { epoch, payload := .none }`, `msgTag = 0`). -/
theorem b21_arm_noHeaderReceived_ok
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.NoHeaderReceived spqrPolyApi (spqrAuthApi F))
    (sretPtr : BitVec 64)
    (h590 : (ab 0 + 0x590#64).toNat + 0x398 ≤ 2 ^ 64)
    (h950 : (ab 0 + 0x950#64).toNat + 0x3a0 ≤ 2 ^ 64) (R : SepProp)
    (hk : ∀ x27 : BitVec 64,
      spqrIR 50, [.i64 s.uc.epoch, .i64 0#64, .i64 (statesTagWord (.noHeaderReceived s)),
        .i64 sretPtr, .i64 vecNoneNicheWord, .i64 x27],
        (ArmB50Post s.uc.epoch, 0#64, .none, (.noHeaderReceived s), R)) :
    spqrIR 21, [.i64 (statesTagWord (.noHeaderReceived s)), .i64 sretPtr],
      (ArmSlotPre (StatesOwn m.Block (ab 0 + 0x950#64) .full (.noHeaderReceived s) ∗ R)) := by
  prove_b22_arm UnchunkedNoHeaderReceivedOwn, 0x30#64, 0x988#64, 0x40#64, 0x38#64, 0x1d0#64, 0x1c8#64,
    (SpqrSendDefs.AuthenticatorOwn m.Block (ab 0 + 0x958#64) .full s.uc.auth ∗
     ptsToU64 (ab 0 + 0x988#64) .full s.uc.epoch ∗
     PolyDecoderOwn m.Block (ab 0 + 0x958#64 + 0x38#64) .full s.receiving_hdr ∗
     ptsTo (ab 0 + 0x958#64 + 0x1c8#64) .full tail), (.noHeaderReceived s), s.uc.epoch

/-! ## 3. Encoder-Chunk Arms (`B20`, `B17`, `B18`, `B19`, `B36`, `B35`) -/

set_option hygiene false in
local macro "ArmEncTail" sz:term "," paV:ident "," saV:ident "," r:term : term =>
  `(ptsToUninit (ab 0 + 0x1260#64) ($sz + 0x22) ∗ SpqrOnceStorageInv pl ∗ m.Heap $paV $saV ∗ $r)

set_option hygiene false in
local macro "step_chunk_to_msg" chunk:ident x27:ident "," sz:term "," cOff:term "," cIdx:term ","
    joined32:ident "," ep:term "," msgTag:term "," payload:term : tactic => do
  let joinT ← if joined32.getId == `true then
      `(tactic| ir_sep_rw [ptsTo_join2 (ab 0 + $cOff) (ab 0 + $cOff + 16#64) c0 c1 16 16 rfl hc0 hc1 (by bv_omega)])
    else `(tactic| skip)
  let rwT ← if joined32.getId == `true then
      `(tactic| rw [List.take_left' hc0, List.drop_left' hc0, q16_roundtrip hc0, q16_roundtrip hc1, chunk_idx_ext])
    else `(tactic| rw [q16_roundtrip hc0, q16_roundtrip hc1, chunk_idx_ext])
  `(tactic| (
    ir_sep_rw [chunkOwn_split16_at (ab 0 + 0x1260#64 + BitVec.ofNat 64 $sz)
      (ab 0 + $cOff) (ab 0 + $cOff + 16#64) (ab 0 + $cIdx) $chunk
      (by bv_omega) (by bv_omega) (by bv_omega)]
    ir_exists c0; ir_exists c1; ir_pure_left ⟨hc0, hc1, hcat⟩
    $joinT
    ir_alloca_split (ab 0 + 0x550#64), [16, 16, 2, 4]
    ir_steps; ir_undef $x27
    $rwT
    ir_sep_rw [chunkOwn_pack16 (ab 0 + 0x550#64) $chunk c0 c1 (by omega) hc0 hc1 hcat]
    pack_msg_chunk ab $chunk $ep, $msgTag, $payload
  ))

-- Shared post-`sendChunk*` memcpy, chunk transfer, padding, and alloca reclamation for
-- non-tag64 encoder arms (`B20`, `B17`, `B18`, `B36`, `B35`).
set_option hygiene false in
local macro "step_enc_arm_tail" chunk:ident h590:ident x27:ident ","
    sz:term "," pad:term "," cOff:term "," cIdx:term ","
    joined32:ident "," ep:term "," msgTag:term "," payload:term ","
    bodyOwn:term "," stExpr:term "," cont:tacticSeq : tactic => do
  let reclT ← if joined32.getId == `true then
      `(tactic| ir_alloca_reclaim (ab 0 + 0x1260#64), ($sz + 0x22), [$sz, 32, 2])
    else `(tactic| ir_alloca_reclaim (ab 0 + 0x1260#64), ($sz + 0x22), [$sz, 16, 16, 2])
  `(tactic| (
    ir_exists bs; ir_exists H; ir_pure_left ⟨hbs_len, hrec⟩
    ir_alloca_split (ab 0 + 0x590#64), [$sz, $pad]
    ir_steps
    ir_call (memcpyUninitSpec .full bs)
    · step_chunk_to_msg $chunk $x27, $sz, $cOff, $cIdx, $joined32, $ep, $msgTag, $payload
      ir_sep_rw [hrec (ab 0 + 0x590#64) (by omega)]
      ir_materialize_uninit (ab 0 + 0x590#64 + BitVec.ofNat 64 $sz), padB, hpadB
      have hbody : ($bodyOwn ∗ ptsTo (ab 0 + 0x590#64 + BitVec.ofNat 64 $sz) .full padB) ⊢
          StatesBodyOwn m.Block (ab 0 + 0x590#64) .full $stExpr := by
        dsimp only [StatesBodyOwn]
        refine Entails.trans ?_ (sepExists_intro _ padB)
        exact pure_sepConj_intro_left ⟨$h590, hpadB⟩ (by sep_perm)
      ir_sep_rw [hbody]
      ir_sep_rw [Entails.refl (ptsToUninit (ab 0 + 0x958#64) $sz)]
      ir_alloca_reclaim (ab 0 + 0x950#64), 0x3a0, [8, $sz, $pad]
      $reclT
      ir_sep_rw [optEs_none_intro m.Block (ab 0) $x27]
      ($cont)
    · exact ⟨.full, bs, rfl⟩
    · exact ⟨by rw [hbs_len]; decide, by bv_omega, by bv_omega⟩
  ))

set_option hygiene false in
local macro "prove_enc_single_arm" hasWrap:ident "," chOwn:ident "," ucOwn:ident ","
    epOff:term "," epAbs:term "," ucPre:term "," ucSz:term "," encFld:term ","
    s'Expr:term "," relCh:ident "," relUc:ident "," wfLem:ident ","
    sz:term "," pad:term "," cOff:term "," cIdx:term "," joined32:ident ","
    mTag:term "," payload:term "," stExpr:term "," cont:tacticSeq : tactic => do
  let unpackT ← if hasWrap.getId == `true then
      `(tactic| (
        dsimp only [StatesOwn, $chOwn:ident, $ucOwn:ident]
        ir_exists tail; ir_pure_left ⟨_, htail⟩; ir_pure_left hbd_ch; ir_pure_left hbd_uc
        have hpe_addr : ab 0 + 0x950#64 + 8#64 = ab 0 + 0x958#64 := by bv_omega
        have ha_ep : ab 0 + 0x958#64 + 0x190#64 + $epOff = ab 0 + $epAbs := by bv_omega
        rw [hpe_addr] at hbd_ch hbd_uc ⊢; rw [ha_ep]))
    else
      `(tactic| (
        dsimp only [StatesOwn, $ucOwn:ident]
        ir_exists tail; ir_pure_left ⟨_, htail⟩; ir_pure_left hbd_uc
        have hpe_addr : ab 0 + 0x950#64 + 8#64 = ab 0 + 0x958#64 := by bv_omega
        have huc_addr : ab 0 + 0x950#64 + 0x198#64 = ab 0 + 0x958#64 + 0x190#64 := by bv_omega
        have ha_ep : ab 0 + 0x958#64 + 0x190#64 + $epOff = ab 0 + $epAbs := by bv_omega
        rw [huc_addr] at hbd_uc ⊢; rw [hpe_addr, ha_ep]))
  let relocT ← if hasWrap.getId == `true then
      `(tactic| (
        have hch_pack : (PolyEncoderOwn m.Block (ab 0 + 0x1260#64) .full enc' ∗
            $ucOwn m.Block (ab 0 + 0x1260#64 + 0x190#64) .full s.uc) ⊢
            $chOwn m.Block (ab 0 + 0x1260#64) .full s' :=
          pure_sepConj_intro_left (by omega) Entails.rfl
        ir_sep_rw [hch_pack]
        ir_sep_rw [$relCh m.Block s' (ab 0 + 0x1260#64) (by omega)]))
    else
      `(tactic| (
        have hrel := (Relocatable.seq (relocatable_polyEncoderOwn m.Block enc')
          ($relUc m.Block s.uc)) (ab 0 + 0x1260#64) (by omega)
        dsimp only [] at hrel; ir_sep_rw [hrel]))
  let bodyT ← if hasWrap.getId == `true then
      `(term| $chOwn m.Block (ab 0 + 0x590#64) .full s')
    else
      `(term| PolyEncoderOwn m.Block (ab 0 + 0x590#64) .full enc' ∗
        $ucOwn m.Block (ab 0 + 0x590#64 + 0x190#64) .full s.uc)
  `(tactic| (
    $unpackT
    ir_enter; ir_steps
    have huc : ($ucPre) ⊢ $ucOwn m.Block (ab 0 + 0x958#64 + 0x190#64) .full s.uc := by
      unfold $ucOwn; rw [ha_ep]; exact pure_sepConj_intro_left hbd_uc Entails.rfl
    ir_sep_rw [huc]; ir_sep_rw [ncExtraPre_intro pl m.Heap B hpa hsa]
    ir_call (VDec.Lift.abiCallSpecSret 1 0 (sendChunkSingleSpec m.Block $ucSz 64
      (fun p => $ucOwn m.Block p .full s.uc)
      (ab 0 + 0x958#64) (ab 0 + 0x1260#64) $encFld enc' chunk
      (NextChunkExtraPre pl m.Heap B pa sa) (NextChunkExtraPost pl m.Heap B pa sa) B.nextChunkStack))
    · dsimp only [NextChunkExtraPost]
      ir_exists pa'; ir_exists sa'; ir_pure_left ⟨hpa', hsa'⟩
      let s' := $s'Expr
      $relocT
      step_enc_arm_tail chunk h590 x27, $sz, $pad, $cOff, $cIdx, $joined32,
        s.uc.epoch, $mTag, $payload, ($bodyT), $stExpr, ($cont)
    · exact ⟨fun p => $ucOwn m.Block p .full s.uc, ab 0 + 0x958#64, ab 0 + 0x1260#64,
        $encFld, enc', chunk, pa, sa, $relUc m.Block s.uc, $wfLem hbok, hnc, rfl⟩
    · exact ⟨rfl, rfl, by bv_omega, by bv_omega, by bv_omega, by bv_omega, by bv_omega, by bv_omega⟩
  ))

/-- Arm 4 (`B20`): `States::KeysSampled` (`#23` `send_hdr_chunk`, `msgTag = 1`, `stTag = 3`). -/
theorem b20_arm_keysSampled_ok
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysSampled spqrPolyApi (spqrAuthApi F))
    (enc' : PolyEncoder) (chunk : Chunk)
    (hbok : BOkTight (.keysSampled s))
    (hnc : PolyEncoder.nextChunk s.sending_hdr = .ok (enc', chunk))
    (pa sa : Nat) (hpa : B.nextChunkPhys ≤ pa) (hsa : B.nextChunkSlots ≤ sa)
    (sretPtr : BitVec 64)
    (hab_al : (ab 0).toNat % 16 = 0) (hab_bnd : (ab 0).toNat + 0x1db0 ≤ 2 ^ 64)
    (h550 : (ab 0 + 0x550#64).toNat + 38 ≤ 2 ^ 64)
    (h590 : (ab 0 + 0x590#64).toNat + 0x398 ≤ 2 ^ 64)
    (h1260 : (ab 0 + 0x1260#64).toNat + (0x1f8 + 0x22) ≤ 2 ^ 64) (R : SepProp)
    (hk : ∀ (pa' sa' : Nat) (x27 : BitVec 64),
      pa - B.nextChunkPhys ≤ pa' → sa - B.nextChunkSlots ≤ sa' →
      let s' : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysSampled spqrPolyApi (spqrAuthApi F) :=
        { uc := s.uc, sending_hdr := enc' }
      spqrIR 50, [.i64 s.uc.epoch, .i64 1#64, .i64 3#64, .i64 sretPtr, .i64 vecNoneNicheWord, .i64 x27],
        (ArmB50Post s.uc.epoch, 1#64, .hdr chunk, (.keysSampled s'), (ArmEncTail 0x1f8, pa', sa', R))) :
    spqrIR 20, [.i64 sretPtr],
      (ArmSlotPre (StatesOwn m.Block (ab 0 + 0x950#64) .full (.keysSampled s) ∗ ArmEncTail 0x1f8, pa, sa, R)) := by
  prove_enc_single_arm false, UnchunkedHeaderSentOwn, UnchunkedHeaderSentOwn, 0x60#64, 0xb48#64,
    (SpqrSendDefs.AuthenticatorOwn m.Block (ab 0 + 0x958#64 + 0x190#64) .full s.uc.auth ∗
     SpqrSendDefs.SpqrByteVecOwn m.Block (ab 0 + 0x958#64 + 0x190#64 + 0x30#64) .full s.uc.ek ∗
     SpqrSendDefs.SpqrByteVecOwn m.Block (ab 0 + 0x958#64 + 0x190#64 + 0x48#64) .full s.uc.dk ∗
     ptsToU64 (ab 0 + 0xb48#64) .full s.uc.epoch), 0x68, s.sending_hdr,
    ({ uc := s.uc, sending_hdr := enc' } : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysSampled spqrPolyApi (spqrAuthApi F)),
    relocatable_unchunkedHeaderSentOwn, relocatable_unchunkedHeaderSentOwn,
    bokTight_encWF_keysSampled, 0x1f8, 0x1a0, 5208#64, 0x1478#64, true, 1#64, .hdr chunk, (.keysSampled s'),
    (exact b48_keys_sampled_join_ok pl m F K B abortPre callocStack ab retQ s.uc.epoch sretPtr x27 _
      (VDec.IR.IRReaches.conseq (by sep_perm) (hk pa' sa' x27 hpa' hsa')))

/-- Arm 5 (`B17`): `States::HeaderSent` (`#12` `send_ek_chunk`, `msgTag = 2`, `stTag = 4`). -/
theorem b17_arm_headerSent_ok
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.HeaderSent spqrPolyApi (spqrAuthApi F))
    (enc' : PolyEncoder) (chunk : Chunk)
    (hbok : BOkTight (.headerSent s))
    (hnc : PolyEncoder.nextChunk s.sending_ek = .ok (enc', chunk))
    (pa sa : Nat) (hpa : B.nextChunkPhys ≤ pa) (hsa : B.nextChunkSlots ≤ sa)
    (sretPtr : BitVec 64)
    (hab_al : (ab 0).toNat % 16 = 0) (hab_bnd : (ab 0).toNat + 0x1db0 ≤ 2 ^ 64)
    (h550 : (ab 0 + 0x550#64).toNat + 38 ≤ 2 ^ 64)
    (h590 : (ab 0 + 0x590#64).toNat + 0x398 ≤ 2 ^ 64)
    (h1260 : (ab 0 + 0x1260#64).toNat + (0x370 + 0x22) ≤ 2 ^ 64) (R : SepProp)
    (hk : ∀ (pa' sa' : Nat) (x27 : BitVec 64),
      pa - B.nextChunkPhys ≤ pa' → sa - B.nextChunkSlots ≤ sa' →
      let s' : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.HeaderSent spqrPolyApi (spqrAuthApi F) :=
        { uc := s.uc, sending_ek := enc', receiving_ct1 := s.receiving_ct1 }
      spqrIR 50, [.i64 s.uc.epoch, .i64 2#64, .i64 4#64, .i64 sretPtr, .i64 vecNoneNicheWord, .i64 x27],
        (ArmB50Post s.uc.epoch, 2#64, .ek chunk, (.headerSent s'), (ArmEncTail 0x370, pa', sa', R))) :
    spqrIR 17, [.i64 sretPtr],
      (ArmSlotPre (StatesOwn m.Block (ab 0 + 0x950#64) .full (.headerSent s) ∗ ArmEncTail 0x370, pa, sa, R)) := by
  dsimp only [StatesOwn, ChunkedHeaderSentOwn, UnchunkedEkSentOwn]
  ir_exists tail; ir_pure_left ⟨_, htail⟩; ir_pure_left hbd_ch; ir_pure_left hbd_uc
  have hpe_addr : ab 0 + 0x950#64 + 8#64 = ab 0 + 0x958#64 := by bv_omega
  have ha_ep : ab 0 + 0x958#64 + 0x190#64 + 0x48#64 = ab 0 + 0xb30#64 := by bv_omega
  have hdec_addr : ab 0 + 0x958#64 + 0x1e0#64 = ab 0 + 0x958#64 + BitVec.ofNat 64 (0x190 + 0x50) := rfl
  rw [hpe_addr] at hbd_ch hbd_uc ⊢; rw [ha_ep, hdec_addr]
  ir_enter; ir_steps
  have huc : (SpqrSendDefs.AuthenticatorOwn m.Block (ab 0 + 0x958#64 + 0x190#64) .full s.uc.auth ∗
      SpqrSendDefs.SpqrByteVecOwn m.Block (ab 0 + 0x958#64 + 0x190#64 + 0x30#64) .full s.uc.dk ∗
      ptsToU64 (ab 0 + 0xb30#64) .full s.uc.epoch) ⊢
      UnchunkedEkSentOwn m.Block (ab 0 + 0x958#64 + 0x190#64) .full s.uc := by
    unfold UnchunkedEkSentOwn; rw [ha_ep]; exact pure_sepConj_intro_left hbd_uc Entails.rfl
  ir_sep_rw [huc]; ir_sep_rw [ncExtraPre_intro pl m.Heap B hpa hsa]
  ir_call (VDec.Lift.abiCallSpecSret 1 0 (sendChunkBraidSpec m.Block 0x50 64
    (fun p => UnchunkedEkSentOwn m.Block p .full s.uc)
    (ab 0 + 0x958#64) (ab 0 + 0x1260#64) s.sending_ek enc' s.receiving_ct1 chunk
    (NextChunkExtraPre pl m.Heap B pa sa) (NextChunkExtraPost pl m.Heap B pa sa) B.nextChunkStack))
  · dsimp only [NextChunkExtraPost]
    ir_exists pa'; ir_exists sa'; ir_pure_left ⟨hpa', hsa'⟩
    let s' : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.HeaderSent spqrPolyApi (spqrAuthApi F) :=
      { uc := s.uc, sending_ek := enc', receiving_ct1 := s.receiving_ct1 }
    have hch_pack : (PolyEncoderOwn m.Block (ab 0 + 0x1260#64) .full enc' ∗
        UnchunkedEkSentOwn m.Block (ab 0 + 0x1260#64 + 0x190#64) .full s.uc ∗
        PolyDecoderOwn m.Block (ab 0 + 0x1260#64 + 0x1e0#64) .full s.receiving_ct1) ⊢
        ChunkedHeaderSentOwn m.Block (ab 0 + 0x1260#64) .full s' :=
      pure_sepConj_intro_left (by omega) Entails.rfl
    ir_sep_rw [hch_pack]
    ir_sep_rw [relocatable_chunkedHeaderSentOwn m.Block s' (ab 0 + 0x1260#64) (by omega)]
    step_enc_arm_tail chunk h590 x27, 0x370, 0x28, 0x15d0#64, 0x15f0#64, false,
      s.uc.epoch, 2#64, .ek chunk, (ChunkedHeaderSentOwn m.Block (ab 0 + 0x590#64) .full s'),
      (.headerSent s'), (exact VDec.IR.IRReaches.conseq (by sep_perm) (hk pa' sa' x27 hpa' hsa'))
  · exact ⟨fun p => UnchunkedEkSentOwn m.Block p .full s.uc, ab 0 + 0x958#64, ab 0 + 0x1260#64,
      s.sending_ek, enc', s.receiving_ct1, chunk, pa, sa, relocatable_unchunkedEkSentOwn m.Block s.uc,
      bokTight_encWF_headerSent hbok, hnc, rfl⟩
  · exact ⟨rfl, rfl, by bv_omega, by bv_omega, by bv_omega, by bv_omega, by bv_omega, by bv_omega⟩

/-- Arm 6 (`B18`): `States::Ct1Received` (`#16` `send_ek_chunk`, `msgTag = 3`, `stTag = 5`). -/
theorem b18_arm_ct1Received_ok
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.Ct1Received spqrPolyApi (spqrAuthApi F))
    (enc' : PolyEncoder) (chunk : Chunk)
    (hbok : BOkTight (.ct1Received s))
    (hnc : PolyEncoder.nextChunk s.sending_ek = .ok (enc', chunk))
    (pa sa : Nat) (hpa : B.nextChunkPhys ≤ pa) (hsa : B.nextChunkSlots ≤ sa)
    (sretPtr : BitVec 64)
    (hab_al : (ab 0).toNat % 16 = 0) (hab_bnd : (ab 0).toNat + 0x1db0 ≤ 2 ^ 64)
    (h550 : (ab 0 + 0x550#64).toNat + 38 ≤ 2 ^ 64)
    (h590 : (ab 0 + 0x590#64).toNat + 0x398 ≤ 2 ^ 64)
    (h1260 : (ab 0 + 0x1260#64).toNat + (0x1f8 + 0x22) ≤ 2 ^ 64) (R : SepProp)
    (hk : ∀ (pa' sa' : Nat) (x27 : BitVec 64),
      pa - B.nextChunkPhys ≤ pa' → sa - B.nextChunkSlots ≤ sa' →
      let s' : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.Ct1Received spqrPolyApi (spqrAuthApi F) :=
        { uc := s.uc, sending_ek := enc' }
      spqrIR 50, [.i64 s.uc.epoch, .i64 3#64, .i64 5#64, .i64 sretPtr, .i64 vecNoneNicheWord, .i64 x27],
        (ArmB50Post s.uc.epoch, 3#64, .ekCt1Ack chunk, (.ct1Received s'), (ArmEncTail 0x1f8, pa', sa', R))) :
    spqrIR 18, [.i64 sretPtr],
      (ArmSlotPre (StatesOwn m.Block (ab 0 + 0x950#64) .full (.ct1Received s) ∗ ArmEncTail 0x1f8, pa, sa, R)) := by
  prove_enc_single_arm true, ChunkedCt1ReceivedOwn, UnchunkedEkSentCt1ReceivedOwn, 0x60#64, 0xb48#64,
    (SpqrSendDefs.AuthenticatorOwn m.Block (ab 0 + 0x958#64 + 0x190#64) .full s.uc.auth ∗
     SpqrSendDefs.SpqrByteVecOwn m.Block (ab 0 + 0x958#64 + 0x190#64 + 0x30#64) .full s.uc.dk ∗
     SpqrSendDefs.SpqrByteVecOwn m.Block (ab 0 + 0x958#64 + 0x190#64 + 0x48#64) .full s.uc.ct1 ∗
     ptsToU64 (ab 0 + 0xb48#64) .full s.uc.epoch), 0x68, s.sending_ek,
    ({ uc := s.uc, sending_ek := enc' } : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.Ct1Received spqrPolyApi (spqrAuthApi F)),
    relocatable_chunkedCt1ReceivedOwn, relocatable_unchunkedEkSentCt1ReceivedOwn,
    bokTight_encWF_ct1Received, 0x1f8, 0x1a0, 5208#64, 0x1478#64, true, 3#64, .ekCt1Ack chunk, (.ct1Received s'),
    (exact VDec.IR.IRReaches.conseq (by sep_perm) (hk pa' sa' x27 hpa' hsa'))

/-- Arm 7 (`B19`): `States::Ct1Sampled` (`#11` `send_ct1_chunk`, `msgTag = 5`, `stTag = 0/1`). -/
theorem b19_arm_ct1Sampled_ok
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Sampled spqrPolyApi (spqrAuthApi F))
    (enc' : PolyEncoder) (chunk : Chunk)
    (hbok : BOkTight (.ct1Sampled s))
    (hnc : PolyEncoder.nextChunk s.sending_ct1 = .ok (enc', chunk))
    (pa sa : Nat) (hpa : B.nextChunkPhys ≤ pa) (hsa : B.nextChunkSlots ≤ sa)
    (sretPtr dropCap : BitVec 64)
    (hab_al : (ab 0).toNat % 16 = 0) (hab_bnd : (ab 0).toNat + 0x1db0 ≤ 2 ^ 64)
    (h550 : (ab 0 + 0x550#64).toNat + 38 ≤ 2 ^ 64)
    (h590 : (ab 0 + 0x590#64).toNat + 0x398 ≤ 2 ^ 64)
    (h1260 : (ab 0 + 0x1260#64).toNat + (0x3a0 + 0x22) ≤ 2 ^ 64) (R : SepProp)
    (hk : ∀ (pa' sa' : Nat) (x27 : BitVec 64),
      pa - B.nextChunkPhys ≤ pa' → sa - B.nextChunkSlots ≤ sa' →
      let s' : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Sampled spqrPolyApi (spqrAuthApi F) :=
        { uc := s.uc, sending_ct1 := enc', receiving_ek := s.receiving_ek }
      spqrIR 50, [.i64 s.uc.epoch, .i64 5#64, .i64 (statesTagWord (.ct1Sampled s')),
        .i64 sretPtr, .i64 vecNoneNicheWord, .i64 x27],
        (ArmB50Post s.uc.epoch, 5#64, .ct1 chunk, (.ct1Sampled s'), (ArmEncTail 0x3a0, pa', sa', R))) :
    spqrIR 19, [.i64 sretPtr, .i64 dropCap],
      (ArmSlotPre (StatesOwn m.Block (ab 0 + 0x950#64) .full (.ct1Sampled s) ∗ ArmEncTail 0x3a0, pa, sa, R)) := by
  dsimp only [StatesOwn, UnchunkedCt1SentOwn]
  ir_pure_left hbd_ch; ir_pure_left hbd_uc
  have ha_ep : ab 0 + 0x950#64 + 0x190#64 + 0x78#64 = ab 0 + 0xb58#64 := by bv_omega
  have hdec_addr : ab 0 + 0x950#64 + 0x210#64 = ab 0 + 0x950#64 + BitVec.ofNat 64 (0x190 + 0x80) := rfl
  rw [ha_ep, hdec_addr]
  ir_enter; ir_steps
  have huc : (SpqrSendDefs.AuthenticatorOwn m.Block (ab 0 + 0x950#64 + 0x190#64) .full s.uc.auth ∗
      SpqrSendDefs.SpqrByteVecOwn m.Block (ab 0 + 0x950#64 + 0x190#64 + 0x30#64) .full s.uc.hdr ∗
      SpqrSendDefs.SpqrByteVecOwn m.Block (ab 0 + 0x950#64 + 0x190#64 + 0x48#64) .full s.uc.es ∗
      SpqrSendDefs.SpqrByteVecOwn m.Block (ab 0 + 0x950#64 + 0x190#64 + 0x60#64) .full s.uc.ct1 ∗
      ptsToU64 (ab 0 + 0xb58#64) .full s.uc.epoch) ⊢
      UnchunkedCt1SentOwn m.Block (ab 0 + 0x950#64 + 0x190#64) .full s.uc := by
    unfold UnchunkedCt1SentOwn; rw [ha_ep]; exact pure_sepConj_intro_left hbd_uc Entails.rfl
  ir_sep_rw [huc]; ir_sep_rw [ncExtraPre_intro pl m.Heap B hpa hsa]
  ir_call (VDec.Lift.abiCallSpecSret 1 0 (sendChunkBraidTag64Spec m.Block 0x80 64
    (fun p => UnchunkedCt1SentOwn m.Block p .full s.uc)
    (ab 0 + 0x950#64) (ab 0 + 0x1260#64) s.sending_ct1 enc' s.receiving_ek chunk
    (NextChunkExtraPre pl m.Heap B pa sa) (NextChunkExtraPost pl m.Heap B pa sa) B.nextChunkStack))
  · dsimp only [NextChunkExtraPost]
    ir_exists pa'; ir_exists sa'; ir_pure_left ⟨hpa', hsa'⟩
    let s' : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Sampled spqrPolyApi (spqrAuthApi F) :=
      { uc := s.uc, sending_ct1 := enc', receiving_ek := s.receiving_ek }
    have hst_pack : (PolyEncoderTag64Own m.Block (ab 0 + 0x1260#64) .full enc' ∗
        UnchunkedCt1SentOwn m.Block (ab 0 + 0x1260#64 + 0x190#64) .full s.uc ∗
        PolyDecoderOwn m.Block (ab 0 + 0x1260#64 + 0x210#64) .full s.receiving_ek) ⊢
        StatesOwn m.Block (ab 0 + 0x1260#64) .full (.ct1Sampled s') := by
      dsimp only [StatesOwn]; exact pure_sepConj_intro_left (by omega) Entails.rfl
    ir_sep_rw [hst_pack, (statesOwn_iff_tag_and_body m.Block (ab 0 + 0x1260#64) .full (.ct1Sampled s') (by omega)).1,
      show StatesBodyOwn m.Block (ab 0 + 0x1260#64 + 8#64) .full (.ct1Sampled s') ⊢
        StatesBodyOwn m.Block (ab 0 + 4712#64) .full (.ct1Sampled s') from by
        rw [show ab 0 + 0x1260#64 + 8#64 = ab 0 + 4712#64 by bv_omega]; exact Entails.rfl]
    ir_steps
    ir_sep_rw [relocatable_statesBodyOwn m.Block (.ct1Sampled s') (ab 0 + 4712#64) (by bv_omega)]
    ir_exists bs; ir_exists H; ir_pure_left ⟨hbs_len, hrec⟩
    ir_call (memcpyUninitSpec .full bs)
    · step_chunk_to_msg chunk x27, 0x3a0, 0x1600#64, 0x1620#64, false, s.uc.epoch, 5#64, .ct1 chunk
      ir_sep_rw [hrec (ab 0 + 0x590#64) h590]
      ir_alloca_reclaim (ab 0 + 0x1260#64), (0x3a0 + 0x22), [8, 0x398, 16, 16, 2]
      ir_sep_rw [optEs_none_intro m.Block (ab 0) x27]
      exact b33_ct1_sampled_join_ok pl m F K B abortPre callocStack ab retQ
        (statesTagWord (.ct1Sampled s')) sretPtr dropCap s.uc.epoch vecNoneNicheWord x27
        (ct1Sampled_cmn1_false s') _
        (VDec.IR.IRReaches.conseq (by sep_perm) (hk pa' sa' x27 hpa' hsa'))
    · exact ⟨.full, bs, rfl⟩
    · exact ⟨by rw [hbs_len]; decide, by bv_omega, by bv_omega⟩
  · exact ⟨fun p => UnchunkedCt1SentOwn m.Block p .full s.uc, ab 0 + 0x950#64, ab 0 + 0x1260#64,
      s.sending_ct1, enc', s.receiving_ek, chunk, pa, sa, relocatable_unchunkedCt1SentOwn m.Block s.uc,
      bokTight_encWF_ct1Sampled hbok, hnc, rfl⟩
  · exact ⟨rfl, rfl, by bv_omega, by bv_omega, by bv_omega, by bv_omega, by bv_omega, by bv_omega⟩

/-- Arm 8 (`B36`): `States::EkReceivedCt1Sampled` (`#15` `send_ct1_chunk`, `msgTag = 5`, `stTag = 0xa`). -/
theorem b36_arm_ekReceivedCt1Sampled_ok
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.EkReceivedCt1Sampled spqrPolyApi (spqrAuthApi F))
    (enc' : PolyEncoder) (chunk : Chunk)
    (hbok : BOkTight (.ekReceivedCt1Sampled s))
    (hnc : PolyEncoder.nextChunk s.sending_ct1 = .ok (enc', chunk))
    (pa sa : Nat) (hpa : B.nextChunkPhys ≤ pa) (hsa : B.nextChunkSlots ≤ sa)
    (sretPtr : BitVec 64)
    (hab_al : (ab 0).toNat % 16 = 0) (hab_bnd : (ab 0).toNat + 0x1db0 ≤ 2 ^ 64)
    (h550 : (ab 0 + 0x550#64).toNat + 38 ≤ 2 ^ 64)
    (h590 : (ab 0 + 0x590#64).toNat + 0x398 ≤ 2 ^ 64)
    (h1260 : (ab 0 + 0x1260#64).toNat + (0x210 + 0x22) ≤ 2 ^ 64) (R : SepProp)
    (hk : ∀ (pa' sa' : Nat) (x27 : BitVec 64),
      pa - B.nextChunkPhys ≤ pa' → sa - B.nextChunkSlots ≤ sa' →
      let s' : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.EkReceivedCt1Sampled spqrPolyApi (spqrAuthApi F) :=
        { uc := s.uc, sending_ct1 := enc' }
      spqrIR 50, [.i64 s.uc.epoch, .i64 5#64, .i64 0xa#64, .i64 sretPtr, .i64 vecNoneNicheWord, .i64 x27],
        (ArmB50Post s.uc.epoch, 5#64, .ct1 chunk, (.ekReceivedCt1Sampled s'), (ArmEncTail 0x210, pa', sa', R))) :
    spqrIR 36, [.i64 sretPtr],
      (ArmSlotPre (StatesOwn m.Block (ab 0 + 0x950#64) .full (.ekReceivedCt1Sampled s) ∗ ArmEncTail 0x210, pa, sa, R)) := by
  prove_enc_single_arm true, ChunkedEkReceivedCt1SampledOwn, UnchunkedCt1SentEkReceivedOwn, 0x78#64, 0xb60#64,
    (SpqrSendDefs.AuthenticatorOwn m.Block (ab 0 + 0x958#64 + 0x190#64) .full s.uc.auth ∗
     SpqrSendDefs.SpqrByteVecOwn m.Block (ab 0 + 0x958#64 + 0x190#64 + 0x30#64) .full s.uc.es ∗
     SpqrSendDefs.SpqrByteVecOwn m.Block (ab 0 + 0x958#64 + 0x190#64 + 0x48#64) .full s.uc.ek ∗
     SpqrSendDefs.SpqrByteVecOwn m.Block (ab 0 + 0x958#64 + 0x190#64 + 0x60#64) .full s.uc.ct1 ∗
     ptsToU64 (ab 0 + 0xb60#64) .full s.uc.epoch), 0x80, s.sending_ct1,
    ({ uc := s.uc, sending_ct1 := enc' } : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.EkReceivedCt1Sampled spqrPolyApi (spqrAuthApi F)),
    relocatable_chunkedEkReceivedCt1SampledOwn, relocatable_unchunkedCt1SentEkReceivedOwn,
    bokTight_encWF_ekReceivedCt1Sampled, 0x210, 0x188, 0x1470#64, 0x1490#64, false, 5#64, .ct1 chunk, (.ekReceivedCt1Sampled s'),
    (exact VDec.IR.IRReaches.conseq (by sep_perm) (hk pa' sa' x27 hpa' hsa'))

/-- Arm 9 (`B35`): `States::Ct2Sampled` (`#18` `send_ct2_chunk`, `msgTag = 6`, `stTag = 0xc`). -/
theorem b35_arm_ct2Sampled_ok
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct2Sampled spqrPolyApi (spqrAuthApi F))
    (enc' : PolyEncoder) (chunk : Chunk)
    (hbok : BOkTight (.ct2Sampled s))
    (hnc : PolyEncoder.nextChunk s.sending_ct2 = .ok (enc', chunk))
    (pa sa : Nat) (hpa : B.nextChunkPhys ≤ pa) (hsa : B.nextChunkSlots ≤ sa)
    (sretPtr : BitVec 64)
    (hab_al : (ab 0).toNat % 16 = 0) (hab_bnd : (ab 0).toNat + 0x1db0 ≤ 2 ^ 64)
    (h550 : (ab 0 + 0x550#64).toNat + 38 ≤ 2 ^ 64)
    (h590 : (ab 0 + 0x590#64).toNat + 0x398 ≤ 2 ^ 64)
    (h1260 : (ab 0 + 0x1260#64).toNat + (0x1c8 + 0x22) ≤ 2 ^ 64) (R : SepProp)
    (hk : ∀ (pa' sa' : Nat) (x27 : BitVec 64),
      pa - B.nextChunkPhys ≤ pa' → sa - B.nextChunkSlots ≤ sa' →
      let s' : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct2Sampled spqrPolyApi (spqrAuthApi F) :=
        { uc := s.uc, sending_ct2 := enc' }
      spqrIR 50, [.i64 s.uc.epoch, .i64 6#64, .i64 0xc#64, .i64 sretPtr, .i64 vecNoneNicheWord, .i64 x27],
        (ArmB50Post s.uc.epoch, 6#64, .ct2 chunk, (.ct2Sampled s'), (ArmEncTail 0x1c8, pa', sa', R))) :
    spqrIR 35, [.i64 sretPtr],
      (ArmSlotPre (StatesOwn m.Block (ab 0 + 0x950#64) .full (.ct2Sampled s) ∗ ArmEncTail 0x1c8, pa, sa, R)) := by
  prove_enc_single_arm true, ChunkedCt2SampledOwn, UnchunkedCt2SentOwn, 0x30#64, 0xb18#64,
    (SpqrSendDefs.AuthenticatorOwn m.Block (ab 0 + 0x958#64 + 0x190#64) .full s.uc.auth ∗
     ptsToU64 (ab 0 + 0xb18#64) .full s.uc.epoch), 0x38, s.sending_ct2,
    ({ uc := s.uc, sending_ct2 := enc' } : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct2Sampled spqrPolyApi (spqrAuthApi F)),
    relocatable_chunkedCt2SampledOwn, relocatable_unchunkedCt2SentOwn,
    bokTight_encWF_ct2Sampled, 0x1c8, 0x1d0, 5160#64, 0x1448#64, true, 6#64, .ct2 chunk, (.ct2Sampled s'),
    (exact VDec.IR.IRReaches.conseq (by sep_perm) (hk pa' sa' x27 hpa' hsa'))

end ArmsSimple

end LibsignalBinary.Proofs.Cli.SpqrSendVDecArmsSimple
