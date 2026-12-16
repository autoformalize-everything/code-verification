/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import ProofLib.Arm64.V4.Upper
public import VerifiedLibraries.RustStd.Proofs.CcTable
public import VerifiedLibraries.RustStd.Proofs.Io.StdoutInit
public import VerifiedLibraries.RustStd.Proofs.Io.StdoutRefBufV4
import VerifiedLibraries.RustStd.Proofs.Io.StdoutV4Helpers

/-!
# V4 WP Proofs for `<&Stdout as Write>::{write_all, flush}`
(`VerifiedLibraries.RustStd.Proofs.Io.StdoutRefBufWpV4`)

Proves `wpFnTerm` contracts over `stdoutRefWriteAll_l2` and `stdoutRefFlush_l2`
from `StdoutRefBufV4`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open ProofLib.V4 ProofLib.Arm64.V4 VerifiedLibraries.Mallocng VerifiedLibraries.MuslRust

private theorem refWriteAll_ab0_align8 {ab : AllocaId → BitVec 64}
    (hLayout : FrameChunksAbLayout 96 stdoutRefWriteAllChunks ab) :
    (ab 0 + 8#64).toNat % 8 = 0 := by
  rcases hLayout with ⟨sp0, hsp0_al, rfl⟩
  change (sp0 + ProofLib.V4.L1.intToBv64 (-96) + 8#64).toNat % 8 = 0
  rw [show ProofLib.V4.L1.intToBv64 (-96) = BitVec.ofNat 64 (2 ^ 64 - 96) by decide,
    BitVec.add_assoc, BitVec.toNat_add]
  have hc : (BitVec.ofNat 64 (2 ^ 64 - 96) + 8#64).toNat = 2 ^ 64 - 88 := by decide
  rw [hc]; omega

private theorem reclaim_slot16_ref (s v : BitVec 64) :
    (ptsToUninit s 8 ∗ ptsTo (s + 8#64) .full (leBytes64 v)) ⊢ |==> ptsToUninit s 16 := by
  refine Entails.trans (sepConj_mono_right _ (ptsTo_uninit_of_full _ _)) (Entails.trans (bupd_frame_l _ _) ?_)
  rw [length_leBytes64, ← ptsToUninit_add (by decide : 8 + 8 ≤ 2 ^ 64)]
  exact bupd_mono Entails.rfl

private theorem stdoutPayloadReady_unpack_v4 {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (bufBytes : List (BitVec 8)) :
    StdoutPayloadReady pl m bufBytes ⊢
      ∃ₛ bufPtr : BitVec 64,
        ⌜stdoutGlobalAddr pl ≠ 0#64 ∧ (stdoutGlobalAddr pl).toNat % 8 = 0 ∧
          (stdoutGlobalAddr pl).toNat + 64 ≤ 2 ^ 48 ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat % 16 = 0 ∧
          bufPtr.toNat + Pure.STDOUT_BUF_CAP ≤ USER_VA_LIMIT ∧
          bufPtr.toNat + Pure.STDOUT_BUF_CAP ≤ 2 ^ 64 ∧
          Pure.LineWriterBufInv Pure.STDOUT_BUF_CAP bufBytes⌝ ∗
        ptsToU64 (stdoutGlobalAddr pl) .full 0#64 ∗
        ptsToU32 (stdoutGlobalAddr pl + 8#64) .full 0#32 ∗
        ptsToU32 (stdoutGlobalAddr pl + 12#64) .full 0#32 ∗
        ptsToU64 (stdoutGlobalAddr pl + 16#64) .full 0#64 ∗
        bufWriterStdoutFields (stdoutGlobalAddr pl + 24#64) 1024#64 bufPtr bufBytes.length ∗
        bufWriterStdoutBuf 1024#64 bufPtr bufBytes ∗
        ptsTo (stdoutGlobalAddr pl + 49#64) .full (List.replicate 7 0#8) ∗
        m.Block bufPtr Pure.STDOUT_BUF_CAP := by
  dsimp only [StdoutPayloadReady, StdoutLineWriterReady]
  apply pure_sepConj_elim_left; rintro ⟨h1, h2, h3⟩
  simp only [sepExists_sepConj_right]
  apply sepExists_mono; intro bufPtr
  simp only [← sepConj_assoc]
  refine Entails.trans (by sep_perm : _ ⊢
    ⌜bufPtr ≠ 0#64 ∧ bufPtr.toNat % 16 = 0 ∧ bufPtr.toNat + Pure.STDOUT_BUF_CAP ≤ USER_VA_LIMIT ∧
      bufPtr.toNat + Pure.STDOUT_BUF_CAP ≤ 2 ^ 64 ∧ Pure.LineWriterBufInv Pure.STDOUT_BUF_CAP bufBytes⌝ ∗
    ptsToU64 (stdoutGlobalAddr pl) .full 0#64 ∗ ptsToU32 (stdoutGlobalAddr pl + 8#64) .full 0#32 ∗
    ptsToU32 (stdoutGlobalAddr pl + 12#64) .full 0#32 ∗ ptsToU64 (stdoutGlobalAddr pl + 16#64) .full 0#64 ∗
    bufWriterStdoutFields (stdoutGlobalAddr pl + 24#64) 1024#64 bufPtr bufBytes.length ∗
    bufWriterStdoutBuf 1024#64 bufPtr bufBytes ∗
    ptsTo (stdoutGlobalAddr pl + 49#64) .full (List.replicate 7 0#8) ∗
    m.Block bufPtr Pure.STDOUT_BUF_CAP) ?_
  apply pure_sepConj_elim_left; rintro ⟨b1, b2, b3, b4, b5⟩
  simp only [sepConj_assoc]
  exact pure_sepConj_intro_left ⟨h1, h2, h3, b1, b2, b3, b4, b5⟩ Entails.rfl

private theorem stdoutPayloadReady_pack_v4 {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (bufPtr : BitVec 64) (bufBytes : List (BitVec 8))
    (h1 : stdoutGlobalAddr pl ≠ 0#64) (h2 : (stdoutGlobalAddr pl).toNat % 8 = 0)
    (h3 : (stdoutGlobalAddr pl).toNat + 64 ≤ 2 ^ 48) (b1 : bufPtr ≠ 0#64) (b2 : bufPtr.toNat % 16 = 0)
    (b3 : bufPtr.toNat + Pure.STDOUT_BUF_CAP ≤ USER_VA_LIMIT)
    (b4 : bufPtr.toNat + Pure.STDOUT_BUF_CAP ≤ 2 ^ 64)
    (b5 : Pure.LineWriterBufInv Pure.STDOUT_BUF_CAP bufBytes) :
    (ptsToU64 (stdoutGlobalAddr pl) .full 0#64 ∗
      ptsToU32 (stdoutGlobalAddr pl + 8#64) .full 0#32 ∗
      ptsToU32 (stdoutGlobalAddr pl + 12#64) .full 0#32 ∗
      ptsToU64 (stdoutGlobalAddr pl + 16#64) .full 0#64 ∗
      bufWriterStdoutFields (stdoutGlobalAddr pl + 24#64) 1024#64 bufPtr bufBytes.length ∗
      bufWriterStdoutBuf 1024#64 bufPtr bufBytes ∗
      ptsTo (stdoutGlobalAddr pl + 49#64) .full (List.replicate 7 0#8) ∗
      m.Block bufPtr Pure.STDOUT_BUF_CAP) ⊢ StdoutPayloadReady pl m bufBytes := by
  dsimp only [StdoutPayloadReady, StdoutLineWriterReady]
  simp only [sepExists_sepConj_right]
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  have hp1 : (⌜stdoutGlobalAddr pl ≠ 0#64 ∧ (stdoutGlobalAddr pl).toNat % 8 = 0 ∧
      (stdoutGlobalAddr pl).toNat + 64 ≤ 2 ^ 48⌝ : SepProp) = emp := by simp [h1, h2, h3]
  have hp2 : (⌜bufPtr ≠ 0#64 ∧ bufPtr.toNat % 16 = 0 ∧
      bufPtr.toNat + Pure.STDOUT_BUF_CAP ≤ USER_VA_LIMIT ∧
      bufPtr.toNat + Pure.STDOUT_BUF_CAP ≤ 2 ^ 64 ∧
      Pure.LineWriterBufInv Pure.STDOUT_BUF_CAP bufBytes⌝ : SepProp) = emp := by
    simp [b1, b2, b3, b4, b5]
  rw [hp1, hp2]; sep_cancel

/-! ## 1. `<&Stdout as Write>::write_all` -/

public theorem stdoutRefWriteAll_wp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl)
    (selfRefPtr stdoutStructPtr strPtr tp tlsOff tid : BitVec 64)
    (dqRef dqStd dqTid dqLse dq : Dfrac) (lseFlag : BitVec 8)
    (bs outBytes : List (BitVec 8))
    {envCtx : Arm64EnvCtx} {ab : AllocaId → BitVec 64}
    (hLayout : FrameChunksAbLayout 96 stdoutRefWriteAllChunks ab)
    (hTls : envCtx.symAddr 0 = tlsOff)
    {casSpec swpSpec : V4CallSpec SepProp}
    {waSpec : BitVec 64 → BitVec 64 → V4CallSpec SepProp}
    (hCas : envCtx.calls 1 ccId_outlineAtomic3 casSpec)
    (hCasPre :
      (⌜(stdoutGlobalAddr pl + 8#64).toNat % 4 = 0⌝ ∗
        ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
        ptsToU32 (stdoutGlobalAddr pl + 8#64) .full 0#32) ⊢
      casSpec.pre [.int .w64 0#64, .int .w64 1#64, .int .w64 (stdoutGlobalAddr pl + 8#64)])
    (hCasPost : ∀ rets,
      casSpec.post [.int .w64 0#64, .int .w64 1#64, .int .w64 (stdoutGlobalAddr pl + 8#64)] rets ⊢
      ⌜rets = [.int .w64 0#64]⌝ ∗
        ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
        ptsToU32 (stdoutGlobalAddr pl + 8#64) .full 1#32)
    (hWa : ∀ lockPtr bufPtr, lockPtr.toNat % 8 = 0 → bufPtr.toNat + 1024 ≤ 2 ^ 64 →
      envCtx.calls 2 (ccId_gpr 3 1) (waSpec lockPtr bufPtr))
    (hWaPre : ∀ lockPtr bufPtr, lockPtr.toNat % 8 = 0 → bufPtr.toNat + 1024 ≤ 2 ^ 64 →
      (⌜(stdoutGlobalAddr pl).toNat % 8 = 0 ∧ (stdoutGlobalAddr pl).toNat + 64 ≤ 2 ^ 64 ∧
        strPtr.toNat + bs.length ≤ 2 ^ 64 ∧ bs.length < syscallErrThreshold.toNat⌝ ∗
        ptsToU64 lockPtr .full (stdoutGlobalAddr pl) ∗
        ptsToU64 (stdoutGlobalAddr pl + 16#64) .full 0#64 ∗
        bufWriterStdoutFields (stdoutGlobalAddr pl + 24#64) 1024#64 bufPtr 0 ∗
        bufWriterStdoutBuf 1024#64 bufPtr [] ∗
        ptsTo strPtr dq bs ∗ stdoutStream outBytes) ⊢
      (waSpec lockPtr bufPtr).pre
        [.int .w64 lockPtr, .int .w64 strPtr, .int .w64 (BitVec.ofNat 64 bs.length)])
    (hWaPost : ∀ lockPtr bufPtr rets, lockPtr.toNat % 8 = 0 → bufPtr.toNat + 1024 ≤ 2 ^ 64 →
      (waSpec lockPtr bufPtr).post
        [.int .w64 lockPtr, .int .w64 strPtr, .int .w64 (BitVec.ofNat 64 bs.length)] rets ⊢
      ⌜rets = [.int .w64 0#64]⌝ ∗
        ptsToU64 lockPtr .full (stdoutGlobalAddr pl) ∗ ptsTo strPtr dq bs ∗
        ∃ₛ (flushed bufAfter : List (BitVec 8)),
          ⌜flushed ++ bufAfter = bs ∧ Pure.LineWriterBufInv 1024 bufAfter⌝ ∗
          ptsToU64 (stdoutGlobalAddr pl + 16#64) .full 0#64 ∗
          bufWriterStdoutFields (stdoutGlobalAddr pl + 24#64) 1024#64 bufPtr bufAfter.length ∗
          bufWriterStdoutBuf 1024#64 bufPtr bufAfter ∗
          stdoutStream (outBytes ++ flushed))
    (hSwp : envCtx.calls 3 ccId_outlineAtomic2 swpSpec)
    (hSwpPre :
      (⌜(stdoutGlobalAddr pl + 8#64).toNat % 4 = 0⌝ ∗
        ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
        ptsToU32 (stdoutGlobalAddr pl + 8#64) .full 1#32) ⊢
      swpSpec.pre [.int .w64 0#64, .int .w64 (stdoutGlobalAddr pl + 8#64)])
    (hSwpPost : ∀ rets,
      swpSpec.post [.int .w64 0#64, .int .w64 (stdoutGlobalAddr pl + 8#64)] rets ⊢
      ⌜rets = [.int .w64 1#64]⌝ ∗
        ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
        ptsToU32 (stdoutGlobalAddr pl + 8#64) .full 0#32) :
    ((⌜selfRefPtr.toNat % 8 = 0 ∧ stdoutStructPtr.toNat % 8 = 0 ∧ tid ≠ 0#64 ∧
        (tp + tlsOff).toNat % 8 = 0 ∧ strPtr.toNat + bs.length ≤ 2 ^ 64 ∧
        bs.length < syscallErrThreshold.toNat⌝ ∗
      ptsToU64 selfRefPtr dqRef stdoutStructPtr ∗
      ptsToU64 stdoutStructPtr dqStd (stdoutGlobalAddr pl) ∗
      ptsToU64 (tp + tlsOff) dqTid tid ∗
      ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
      ptsTo strPtr dq bs ∗ StdoutInstanceReady pl m [] ∗ stdoutStream outBytes) ∗
      allocaRes stdoutRefWriteAll_l2.allocas ab) ⊢
    wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } stdoutRefWriteAll_l2 ab
      (fun rets => |==> (allocaRes stdoutRefWriteAll_l2.allocas ab ∗
        ⌜rets = [.int .w64 0#64]⌝ ∗
        ptsToU64 selfRefPtr dqRef stdoutStructPtr ∗
        ptsToU64 stdoutStructPtr dqStd (stdoutGlobalAddr pl) ∗
        ptsToU64 (tp + tlsOff) dqTid tid ∗
        ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
        ptsTo strPtr dq bs ∗
        ∃ₛ (flushed bufAfter : List (BitVec 8)), ⌜flushed ++ bufAfter = bs⌝ ∗
          StdoutInstanceReady pl m bufAfter ∗ stdoutStream (outBytes ++ flushed)))
      (fun _ => ⌜False⌝) (fun out _ => onExit out)
      [.int .w64 selfRefPtr, .int .w64 strPtr, .int .w64 (BitVec.ofNat 64 bs.length)] := by
  let S := stdoutGlobalAddr pl
  dsimp only [allocaRes, allocaResAux, stdoutRefWriteAll_l2, StdoutInstanceReady]
  rw [sepConj_emp, sepConj_assoc]
  apply pure_sepConj_elim_left
  rintro ⟨_, _, htid_ne0, _, hstr_bnd, hbs_err⟩
  refine Entails.trans (by sep_perm : _ ⊢ ⌜(ab 0).toNat + 16 ≤ 2 ^ 64⌝ ∗
    (StdoutPayloadReady pl m [] ∗ ptsToUninit (ab 0) 16 ∗
      ptsToU64 selfRefPtr dqRef stdoutStructPtr ∗ ptsToU64 stdoutStructPtr dqStd S ∗
      ptsToU64 (tp + tlsOff) dqTid tid ∗
      ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
      ptsTo strPtr dq bs ∗ ptsToU32 (S + 56#64) .full 0#32 ∗ ptsTo (S + 60#64) .full (List.replicate 4 0#8) ∗ stdoutStream outBytes)) ?_
  apply pure_sepConj_elim_left; intro hab_lt
  refine Entails.trans (sepConj_mono_left _ (stdoutPayloadReady_unpack_v4 pl m [])) ?_
  rw [sepExists_sepConj_left]
  apply sepExists_elim; intro bufPtr
  simp only [sepConj_assoc]
  apply pure_sepConj_elim_left
  rintro ⟨hS_ne, hS_al, hS_bnd48, hbuf_ne, hbuf_al, hbuf_va, hbuf_64, _⟩
  have hS_bnd64 : S.toNat + 64 ≤ 2 ^ 64 := by dsimp only [S]; omega
  have hS8_al : (S + 8#64).toNat % 4 = 0 := by
    have hlt : S.toNat + 8 < 2 ^ 64 := by omega
    have hal : S.toNat % 8 = 0 := hS_al
    rw [BitVec.toNat_add, show (8#64 : BitVec 64).toNat = 8 from rfl,
      Nat.mod_eq_of_lt hlt]; omega
  have hlk_al := refWriteAll_ab0_align8 hLayout
  have hbuf_1024 : bufPtr.toNat + 1024 ≤ 2 ^ 64 := hbuf_64
  -- Block 0: load selfRef, stdoutStruct, TLS tid, branch tid == 0 (false → blk 1)
  apply StdoutV4.wpFnTerm_unfold_blk rfl
  dsimp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
  refine StdoutV4.wp_load_step (addr := selfRefPtr) (dq := dqRef) (bs := leBytes64 stdoutStructPtr)
    (v := .int .w64 stdoutStructPtr)
    (F := ptsToU64 S .full 0#64 ∗ ptsToU32 (S + 8#64) .full 0#32 ∗
      ptsToU32 (S + 12#64) .full 0#32 ∗ ptsToU64 (S + 16#64) .full 0#64 ∗
      bufWriterStdoutFields (S + 24#64) 1024#64 bufPtr 0 ∗
      bufWriterStdoutBuf 1024#64 bufPtr [] ∗
      ptsTo (S + 49#64) .full (List.replicate 7 0#8) ∗ m.Block bufPtr Pure.STDOUT_BUF_CAP ∗
      ptsToUninit (ab 0) 16 ∗ ptsToU64 stdoutStructPtr dqStd S ∗
      ptsToU64 (tp + tlsOff) dqTid tid ∗
      ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
      ptsTo strPtr dq bs ∗ ptsToU32 (S + 56#64) .full 0#32 ∗ ptsTo (S + 60#64) .full (List.replicate 4 0#8) ∗ stdoutStream outBytes)
    rfl (by simp [leBytes64]) (StdoutV4.decodeLE_w64_leBytes64 stdoutStructPtr)
    (by dsimp only [ptsToU64]; sep_perm) ?_
  apply StdoutV4.wp_pure_const
  refine StdoutV4.wp_pure_bin rfl rfl (res := BitVec.ofNat 64 bs.length) (by simp [evalBinOp]) ?_
  apply StdoutV4.wp_pure_const
  refine StdoutV4.wp_pure_bin rfl rfl (res := strPtr) (by simp [evalBinOp]) ?_
  refine StdoutV4.wp_load_step (addr := stdoutStructPtr) (dq := dqStd) (bs := leBytes64 S)
    (v := .int .w64 S)
    (F := ptsToU64 selfRefPtr dqRef stdoutStructPtr ∗ ptsToU64 S .full 0#64 ∗
      ptsToU32 (S + 8#64) .full 0#32 ∗ ptsToU32 (S + 12#64) .full 0#32 ∗
      ptsToU64 (S + 16#64) .full 0#64 ∗
      bufWriterStdoutFields (S + 24#64) 1024#64 bufPtr 0 ∗
      bufWriterStdoutBuf 1024#64 bufPtr [] ∗
      ptsTo (S + 49#64) .full (List.replicate 7 0#8) ∗ m.Block bufPtr Pure.STDOUT_BUF_CAP ∗
      ptsToUninit (ab 0) 16 ∗ ptsToU64 (tp + tlsOff) dqTid tid ∗
      ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
      ptsTo strPtr dq bs ∗ ptsToU32 (S + 56#64) .full 0#32 ∗ ptsTo (S + 60#64) .full (List.replicate 4 0#8) ∗ stdoutStream outBytes)
    rfl (by simp [leBytes64]) (StdoutV4.decodeLE_w64_leBytes64 S)
    (by dsimp only [ptsToU64]; sep_perm) ?_
  apply StdoutV4.wp_pure_symAddr (res := tlsOff)
    (by rw [hTls, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero])
  apply StdoutV4.wp_pure_tlsBase
  refine StdoutV4.wp_pure_bin rfl rfl (res := tp + tlsOff) rfl ?_
  refine StdoutV4.wp_load_step (addr := tp + tlsOff) (dq := dqTid) (bs := leBytes64 tid)
    (v := .int .w64 tid)
    (F := ptsToU64 stdoutStructPtr dqStd S ∗ ptsToU64 selfRefPtr dqRef stdoutStructPtr ∗
      ptsToU64 S .full 0#64 ∗ ptsToU32 (S + 8#64) .full 0#32 ∗
      ptsToU32 (S + 12#64) .full 0#32 ∗ ptsToU64 (S + 16#64) .full 0#64 ∗
      bufWriterStdoutFields (S + 24#64) 1024#64 bufPtr 0 ∗
      bufWriterStdoutBuf 1024#64 bufPtr [] ∗
      ptsTo (S + 49#64) .full (List.replicate 7 0#8) ∗ m.Block bufPtr Pure.STDOUT_BUF_CAP ∗
      ptsToUninit (ab 0) 16 ∗
      ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
      ptsTo strPtr dq bs ∗ ptsToU32 (S + 56#64) .full 0#32 ∗ ptsTo (S + 60#64) .full (List.replicate 4 0#8) ∗ stdoutStream outBytes)
    rfl (by simp [leBytes64]) (StdoutV4.decodeLE_w64_leBytes64 tid)
    (by dsimp only [ptsToU64]; sep_perm) ?_
  apply StdoutV4.wp_pure_const
  refine StdoutV4.wp_pure_cmp rfl rfl (res := false)
    (by simp [evalCmpPred, htid_ne0]) ?_
  refine StdoutV4.wp_condBr_false_step rfl rfl ?_
  -- Block 1: load owner S (0#64), compare tid != 0#64 (true → blk 4)
  apply StdoutV4.wpBlockTerm_unfold_blk rfl
  dsimp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
  refine StdoutV4.wp_load_step (addr := S) (dq := .full) (bs := leBytes64 0#64)
    (v := .int .w64 0#64)
    (F := ptsToU64 (tp + tlsOff) dqTid tid ∗ ptsToU64 stdoutStructPtr dqStd S ∗
      ptsToU64 selfRefPtr dqRef stdoutStructPtr ∗ ptsToU32 (S + 8#64) .full 0#32 ∗
      ptsToU32 (S + 12#64) .full 0#32 ∗ ptsToU64 (S + 16#64) .full 0#64 ∗
      bufWriterStdoutFields (S + 24#64) 1024#64 bufPtr 0 ∗
      bufWriterStdoutBuf 1024#64 bufPtr [] ∗
      ptsTo (S + 49#64) .full (List.replicate 7 0#8) ∗ m.Block bufPtr Pure.STDOUT_BUF_CAP ∗
      ptsToUninit (ab 0) 16 ∗
      ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
      ptsTo strPtr dq bs ∗ ptsToU32 (S + 56#64) .full 0#32 ∗ ptsTo (S + 60#64) .full (List.replicate 4 0#8) ∗ stdoutStream outBytes)
    rfl (by simp [leBytes64]) (StdoutV4.decodeLE_w64_leBytes64 0#64)
    (by dsimp only [ptsToU64]; sep_perm) ?_
  refine StdoutV4.wp_pure_cmp rfl rfl (res := true)
    (by simp [evalCmpPred, htid_ne0]) ?_
  refine StdoutV4.wp_condBr_true_step rfl rfl ?_
  -- Block 4: CAS4(0, 1, S+8) → 0#64, branch != 0 (false → blk 5)
  apply StdoutV4.wpBlockTerm_unfold_blk rfl
  dsimp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
  apply StdoutV4.wp_pure_const
  refine StdoutV4.wp_pure_bin rfl rfl (res := S + 8#64) rfl ?_
  apply StdoutV4.wp_pure_const; apply StdoutV4.wp_pure_const
  apply StdoutV4.wp_pure_const; apply StdoutV4.wp_pure_const
  apply StdoutV4.wp_pure_const; apply StdoutV4.wp_pure_const
  apply StdoutV4.wp_pure_const; apply StdoutV4.wp_pure_const
  refine StdoutV4.wp_call_step (spec := casSpec)
    (argVals := [.int .w64 0#64, .int .w64 1#64, .int .w64 (S + 8#64)])
    (F := ptsToU64 S .full 0#64 ∗ ptsToU64 (tp + tlsOff) dqTid tid ∗
      ptsToU64 stdoutStructPtr dqStd S ∗ ptsToU64 selfRefPtr dqRef stdoutStructPtr ∗
      ptsToU32 (S + 12#64) .full 0#32 ∗ ptsToU64 (S + 16#64) .full 0#64 ∗
      bufWriterStdoutFields (S + 24#64) 1024#64 bufPtr 0 ∗
      bufWriterStdoutBuf 1024#64 bufPtr [] ∗
      ptsTo (S + 49#64) .full (List.replicate 7 0#8) ∗ m.Block bufPtr Pure.STDOUT_BUF_CAP ∗
      ptsToUninit (ab 0) 16 ∗ ptsTo strPtr dq bs ∗
      ptsToU32 (S + 56#64) .full 0#32 ∗ ptsTo (S + 60#64) .full (List.replicate 4 0#8) ∗ stdoutStream outBytes)
    rfl hCas
    (Entails.trans (by
        refine StdoutV4.sepConj_pure_intro_l hS8_al ?_
        dsimp only [ptsToU64]; sep_perm)
      (sepConj_mono_left _ hCasPre))
    (fun retsCas => ?_)
  refine Entails.trans (sepConj_mono_left _ (hCasPost retsCas)) ?_
  apply StdoutV4.sepConj_pure_elim_l; intro hretsCas; subst hretsCas
  refine StdoutV4.wp_pure_trunc rfl ?_
  apply StdoutV4.wp_pure_const
  refine StdoutV4.wp_pure_cmp rfl rfl (res := false) (by decide) ?_
  refine StdoutV4.wp_condBr_false_step rfl rfl ?_
  -- Block 5: store owner=tid, count=1, [ab 0+8]=S, call StdoutLock::write_all, decr count 1→0
  apply StdoutV4.wpBlockTerm_unfold_blk rfl
  dsimp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
  refine StdoutV4.wp_store_full_step (addr := S) (oldBs := leBytes64 0#64) (newBs := leBytes64 tid)
    (F := ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
      ptsToU32 (S + 8#64) .full 1#32 ∗ ptsToU64 (tp + tlsOff) dqTid tid ∗
      ptsToU64 stdoutStructPtr dqStd S ∗ ptsToU64 selfRefPtr dqRef stdoutStructPtr ∗
      ptsToU32 (S + 12#64) .full 0#32 ∗ ptsToU64 (S + 16#64) .full 0#64 ∗
      bufWriterStdoutFields (S + 24#64) 1024#64 bufPtr 0 ∗
      bufWriterStdoutBuf 1024#64 bufPtr [] ∗
      ptsTo (S + 49#64) .full (List.replicate 7 0#8) ∗ m.Block bufPtr Pure.STDOUT_BUF_CAP ∗
      ptsToUninit (ab 0) 16 ∗ ptsTo strPtr dq bs ∗
      ptsToU32 (S + 56#64) .full 0#32 ∗ ptsTo (S + 60#64) .full (List.replicate 4 0#8) ∗ stdoutStream outBytes)
    rfl (by simp [leBytes64]) rfl (by dsimp only [ptsToU64]; sep_perm) ?_
  apply StdoutV4.wp_pure_const
  refine StdoutV4.wp_pure_bin rfl rfl (res := S + 12#64) rfl ?_
  refine StdoutV4.wp_pure_trunc rfl ?_
  refine StdoutV4.wp_store_full_step (addr := S + 12#64) (oldBs := leBytes32 0#32) (newBs := leBytes32 1#32)
    (F := ptsToU64 S .full tid ∗
      ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
      ptsToU32 (S + 8#64) .full 1#32 ∗ ptsToU64 (tp + tlsOff) dqTid tid ∗
      ptsToU64 stdoutStructPtr dqStd S ∗ ptsToU64 selfRefPtr dqRef stdoutStructPtr ∗
      ptsToU64 (S + 16#64) .full 0#64 ∗
      bufWriterStdoutFields (S + 24#64) 1024#64 bufPtr 0 ∗
      bufWriterStdoutBuf 1024#64 bufPtr [] ∗
      ptsTo (S + 49#64) .full (List.replicate 7 0#8) ∗ m.Block bufPtr Pure.STDOUT_BUF_CAP ∗
      ptsToUninit (ab 0) 16 ∗ ptsTo strPtr dq bs ∗
      ptsToU32 (S + 56#64) .full 0#32 ∗ ptsTo (S + 60#64) .full (List.replicate 4 0#8) ∗ stdoutStream outBytes)
    rfl (by simp [leBytes32]) rfl (by dsimp only [ptsToU32, ptsToU64]; sep_perm) ?_
  apply StdoutV4.wp_pure_allocaAddr (res := ab 0 + 8#64) rfl
  refine StdoutV4.wp_store_uninit_step (addr := ab 0 + 8#64) (newBs := leBytes64 S)
    (F := ptsToUninit (ab 0) 8 ∗ ptsToU32 (S + 12#64) .full 1#32 ∗ ptsToU64 S .full tid ∗
      ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
      ptsToU32 (S + 8#64) .full 1#32 ∗ ptsToU64 (tp + tlsOff) dqTid tid ∗
      ptsToU64 stdoutStructPtr dqStd S ∗ ptsToU64 selfRefPtr dqRef stdoutStructPtr ∗
      ptsToU64 (S + 16#64) .full 0#64 ∗
      bufWriterStdoutFields (S + 24#64) 1024#64 bufPtr 0 ∗
      bufWriterStdoutBuf 1024#64 bufPtr [] ∗
      ptsTo (S + 49#64) .full (List.replicate 7 0#8) ∗ m.Block bufPtr Pure.STDOUT_BUF_CAP ∗
      ptsTo strPtr dq bs ∗ ptsToU32 (S + 56#64) .full 0#32 ∗ ptsTo (S + 60#64) .full (List.replicate 4 0#8) ∗ stdoutStream outBytes)
    rfl rfl (by rw [show (16 : Nat) = 8 + 8 from rfl, ptsToUninit_add (by decide)]; dsimp only [ptsToU32]; sep_perm) ?_
  apply StdoutV4.wp_pure_allocaAddr (res := ab 0 + 8#64) rfl
  apply StdoutV4.wp_pure_const
  refine StdoutV4.wp_pure_bin rfl rfl (res := strPtr) (by simp [evalBinOp]) ?_
  apply StdoutV4.wp_pure_const
  refine StdoutV4.wp_pure_bin rfl rfl (res := BitVec.ofNat 64 bs.length) (by simp [evalBinOp]) ?_
  refine StdoutV4.wp_call_step (spec := waSpec (ab 0 + 8#64) bufPtr)
    (argVals := [.int .w64 (ab 0 + 8#64), .int .w64 strPtr, .int .w64 (BitVec.ofNat 64 bs.length)])
    (F := ptsToUninit (ab 0) 8 ∗ ptsToU32 (S + 12#64) .full 1#32 ∗ ptsToU64 S .full tid ∗
      ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
      ptsToU32 (S + 8#64) .full 1#32 ∗ ptsToU64 (tp + tlsOff) dqTid tid ∗
      ptsToU64 stdoutStructPtr dqStd S ∗ ptsToU64 selfRefPtr dqRef stdoutStructPtr ∗
      ptsTo (S + 49#64) .full (List.replicate 7 0#8) ∗ m.Block bufPtr Pure.STDOUT_BUF_CAP ∗
      ptsToU32 (S + 56#64) .full 0#32 ∗ ptsTo (S + 60#64) .full (List.replicate 4 0#8))
    rfl (hWa (ab 0 + 8#64) bufPtr hlk_al hbuf_1024)
    (Entails.trans (by
        refine StdoutV4.sepConj_pure_intro_l ⟨hS_al, hS_bnd64, hstr_bnd, hbs_err⟩ ?_
        dsimp only [ptsToU64]; sep_perm)
      (sepConj_mono_left _ (hWaPre (ab 0 + 8#64) bufPtr hlk_al hbuf_1024)))
    (fun retsWa => ?_)
  refine Entails.trans (sepConj_mono_left _ (hWaPost (ab 0 + 8#64) bufPtr retsWa hlk_al hbuf_1024)) ?_
  apply StdoutV4.sepConj_pure_elim_l; intro hretsWa; subst hretsWa
  refine Entails.trans (by sep_perm : _ ⊢
    (∃ₛ (flushed bufAfter : List (BitVec 8)),
      ⌜flushed ++ bufAfter = bs ∧ Pure.LineWriterBufInv 1024 bufAfter⌝ ∗
      ptsToU64 (S + 16#64) .full 0#64 ∗
      bufWriterStdoutFields (S + 24#64) 1024#64 bufPtr bufAfter.length ∗
      bufWriterStdoutBuf 1024#64 bufPtr bufAfter ∗
      stdoutStream (outBytes ++ flushed)) ∗
    (ptsToU64 (ab 0 + 8#64) .full S ∗ ptsTo strPtr dq bs ∗ ptsToUninit (ab 0) 8 ∗
      ptsToU32 (S + 12#64) .full 1#32 ∗ ptsToU64 S .full tid ∗
      ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
      ptsToU32 (S + 8#64) .full 1#32 ∗ ptsToU64 (tp + tlsOff) dqTid tid ∗
      ptsToU64 stdoutStructPtr dqStd S ∗ ptsToU64 selfRefPtr dqRef stdoutStructPtr ∗
      ptsTo (S + 49#64) .full (List.replicate 7 0#8) ∗ m.Block bufPtr Pure.STDOUT_BUF_CAP ∗
      ptsToU32 (S + 56#64) .full 0#32 ∗ ptsTo (S + 60#64) .full (List.replicate 4 0#8))) ?_
  rw [sepExists_sepConj_left]; apply sepExists_elim; intro flushed
  rw [sepExists_sepConj_left]; apply sepExists_elim; intro bufAfter
  simp only [sepConj_assoc]
  apply pure_sepConj_elim_left; rintro ⟨hfb, hinvAfter⟩
  apply StdoutV4.wp_pure_const
  refine StdoutV4.wp_pure_bin rfl rfl (res := S + 12#64) rfl ?_
  refine StdoutV4.wp_load_step (addr := S + 12#64) (dq := .full) (bs := leBytes32 1#32)
    (v := .int .w32 1#32)
    (F := ptsToU64 (S + 16#64) .full 0#64 ∗
      bufWriterStdoutFields (S + 24#64) 1024#64 bufPtr bufAfter.length ∗
      bufWriterStdoutBuf 1024#64 bufPtr bufAfter ∗ stdoutStream (outBytes ++ flushed) ∗
      ptsToU64 (ab 0 + 8#64) .full S ∗ ptsTo strPtr dq bs ∗ ptsToUninit (ab 0) 8 ∗
      ptsToU64 S .full tid ∗ ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
      ptsToU32 (S + 8#64) .full 1#32 ∗ ptsToU64 (tp + tlsOff) dqTid tid ∗
      ptsToU64 stdoutStructPtr dqStd S ∗ ptsToU64 selfRefPtr dqRef stdoutStructPtr ∗
      ptsTo (S + 49#64) .full (List.replicate 7 0#8) ∗ m.Block bufPtr Pure.STDOUT_BUF_CAP ∗
      ptsToU32 (S + 56#64) .full 0#32 ∗ ptsTo (S + 60#64) .full (List.replicate 4 0#8))
    rfl (by simp [leBytes32]) (StdoutV4.decodeLE_w32_leBytes32 1#32)
    (by dsimp only [ptsToU32]; sep_perm) ?_
  apply StdoutV4.wp_pure_const
  refine StdoutV4.wp_pure_bin rfl rfl (res := 0#32) (by decide) ?_
  apply StdoutV4.wp_pure_const
  refine StdoutV4.wp_pure_bin rfl rfl (res := S + 12#64) rfl ?_
  refine StdoutV4.wp_store_full_step (addr := S + 12#64) (oldBs := leBytes32 1#32) (newBs := leBytes32 0#32)
    (F := ptsToU64 (S + 16#64) .full 0#64 ∗
      bufWriterStdoutFields (S + 24#64) 1024#64 bufPtr bufAfter.length ∗
      bufWriterStdoutBuf 1024#64 bufPtr bufAfter ∗ stdoutStream (outBytes ++ flushed) ∗
      ptsToU64 (ab 0 + 8#64) .full S ∗ ptsTo strPtr dq bs ∗ ptsToUninit (ab 0) 8 ∗
      ptsToU64 S .full tid ∗ ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
      ptsToU32 (S + 8#64) .full 1#32 ∗ ptsToU64 (tp + tlsOff) dqTid tid ∗
      ptsToU64 stdoutStructPtr dqStd S ∗ ptsToU64 selfRefPtr dqRef stdoutStructPtr ∗
      ptsTo (S + 49#64) .full (List.replicate 7 0#8) ∗ m.Block bufPtr Pure.STDOUT_BUF_CAP ∗
      ptsToU32 (S + 56#64) .full 0#32 ∗ ptsTo (S + 60#64) .full (List.replicate 4 0#8))
    rfl (by simp [leBytes32]) rfl (by sep_perm) ?_
  refine StdoutV4.wp_pure_cmp rfl rfl (res := false) (by decide) ?_
  refine StdoutV4.wp_condBr_false_step rfl rfl ?_
  -- Block 6: clear owner=0, SWP4(0, S+8) → 1#64, branch == 2 (false → blk 7)
  apply StdoutV4.wpBlockTerm_unfold_blk rfl
  dsimp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
  apply StdoutV4.wp_pure_const
  refine StdoutV4.wp_pure_bin rfl rfl (res := S + 8#64) rfl ?_
  apply StdoutV4.wp_pure_const
  refine StdoutV4.wp_pure_bin rfl rfl (res := 0#64) (by decide) ?_
  apply StdoutV4.wp_pure_const; apply StdoutV4.wp_pure_const
  apply StdoutV4.wp_pure_const; apply StdoutV4.wp_pure_const
  apply StdoutV4.wp_pure_const
  refine StdoutV4.wp_store_full_step (addr := S) (oldBs := leBytes64 tid) (newBs := leBytes64 0#64)
    (F := ptsToU32 (S + 12#64) .full 0#32 ∗ ptsToU64 (S + 16#64) .full 0#64 ∗
      bufWriterStdoutFields (S + 24#64) 1024#64 bufPtr bufAfter.length ∗
      bufWriterStdoutBuf 1024#64 bufPtr bufAfter ∗ stdoutStream (outBytes ++ flushed) ∗
      ptsToU64 (ab 0 + 8#64) .full S ∗ ptsTo strPtr dq bs ∗ ptsToUninit (ab 0) 8 ∗
      ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
      ptsToU32 (S + 8#64) .full 1#32 ∗ ptsToU64 (tp + tlsOff) dqTid tid ∗
      ptsToU64 stdoutStructPtr dqStd S ∗ ptsToU64 selfRefPtr dqRef stdoutStructPtr ∗
      ptsTo (S + 49#64) .full (List.replicate 7 0#8) ∗ m.Block bufPtr Pure.STDOUT_BUF_CAP ∗
      ptsToU32 (S + 56#64) .full 0#32 ∗ ptsTo (S + 60#64) .full (List.replicate 4 0#8))
    rfl (by simp [leBytes64]) rfl (by dsimp only [ptsToU32, ptsToU64]; sep_perm) ?_
  refine StdoutV4.wp_call_step (spec := swpSpec)
    (argVals := [.int .w64 0#64, .int .w64 (S + 8#64)])
    (F := ptsToU64 S .full 0#64 ∗ ptsToU32 (S + 12#64) .full 0#32 ∗
      ptsToU64 (S + 16#64) .full 0#64 ∗
      bufWriterStdoutFields (S + 24#64) 1024#64 bufPtr bufAfter.length ∗
      bufWriterStdoutBuf 1024#64 bufPtr bufAfter ∗ stdoutStream (outBytes ++ flushed) ∗
      ptsToU64 (ab 0 + 8#64) .full S ∗ ptsTo strPtr dq bs ∗ ptsToUninit (ab 0) 8 ∗
      ptsToU64 (tp + tlsOff) dqTid tid ∗ ptsToU64 stdoutStructPtr dqStd S ∗
      ptsToU64 selfRefPtr dqRef stdoutStructPtr ∗
      ptsTo (S + 49#64) .full (List.replicate 7 0#8) ∗ m.Block bufPtr Pure.STDOUT_BUF_CAP ∗
      ptsToU32 (S + 56#64) .full 0#32 ∗ ptsTo (S + 60#64) .full (List.replicate 4 0#8))
    rfl hSwp
    (Entails.trans (by
        refine StdoutV4.sepConj_pure_intro_l hS8_al ?_
        dsimp only [ptsToU64]; sep_perm)
      (sepConj_mono_left _ hSwpPre))
    (fun retsSwp => ?_)
  refine Entails.trans (sepConj_mono_left _ (hSwpPost retsSwp)) ?_
  apply StdoutV4.sepConj_pure_elim_l; intro hretsSwp; subst hretsSwp
  refine StdoutV4.wp_pure_trunc rfl ?_
  apply StdoutV4.wp_pure_const
  refine StdoutV4.wp_pure_bin rfl rfl (res := 0#64) (by decide) ?_
  apply StdoutV4.wp_pure_const
  refine StdoutV4.wp_pure_cmp rfl rfl (res := false) (by decide) ?_
  refine StdoutV4.wp_condBr_false_step rfl rfl ?_
  -- Block 7: ret [0#64], pack StdoutPayloadReady + reclaim 16B alloca
  apply StdoutV4.wpBlockTerm_unfold_blk rfl
  dsimp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
  refine StdoutV4.wp_ret_step (retVals := [.int .w64 0#64]) rfl ?_
  have hpack := stdoutPayloadReady_pack_v4 pl m bufPtr bufAfter
    hS_ne hS_al hS_bnd48 hbuf_ne hbuf_al hbuf_va hbuf_64 hinvAfter
  have hrec := reclaim_slot16_ref (ab 0) S
  refine Entails.trans (by dsimp only [ptsToU64]; sep_perm : _ ⊢
    (ptsToUninit (ab 0) 8 ∗ ptsTo (ab 0 + 8#64) .full (leBytes64 S)) ∗
    ptsToU64 selfRefPtr dqRef stdoutStructPtr ∗ ptsToU64 stdoutStructPtr dqStd S ∗
    ptsToU64 (tp + tlsOff) dqTid tid ∗
    ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
    ptsTo strPtr dq bs ∗
    (ptsToU64 S .full 0#64 ∗ ptsToU32 (S + 8#64) .full 0#32 ∗
      ptsToU32 (S + 12#64) .full 0#32 ∗ ptsToU64 (S + 16#64) .full 0#64 ∗
      bufWriterStdoutFields (S + 24#64) 1024#64 bufPtr bufAfter.length ∗
      bufWriterStdoutBuf 1024#64 bufPtr bufAfter ∗
      ptsTo (S + 49#64) .full (List.replicate 7 0#8) ∗ m.Block bufPtr Pure.STDOUT_BUF_CAP) ∗
    ptsToU32 (S + 56#64) .full 0#32 ∗ ptsTo (S + 60#64) .full (List.replicate 4 0#8) ∗
    stdoutStream (outBytes ++ flushed)) ?_
  refine Entails.trans (sepConj_mono_left _ hrec) (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_))
  refine pure_sepConj_intro_left hab_lt (sepConj_mono_right _ (pure_sepConj_intro_left rfl ?_))
  refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (sepConj_mono_right _ (sepConj_mono_right _ ?_))))
  refine Entails.trans ?_ (sepExists_intro _ flushed)
  refine Entails.trans ?_ (sepExists_intro _ bufAfter)
  exact pure_sepConj_intro_left hfb (sepConj_mono_left _ hpack)

/-! ## 2. `<&Stdout as Write>::flush` -/

public theorem stdoutRefFlush_wp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl)
    (selfRefPtr stdoutStructPtr tp tlsOff tid : BitVec 64)
    (dqRef dqStd dqTid dqLse : Dfrac) (lseFlag : BitVec 8)
    (bufBytes outBytes : List (BitVec 8))
    {envCtx : Arm64EnvCtx} {ab : AllocaId → BitVec 64}
    (hTls : envCtx.symAddr 0 = tlsOff)
    {casSpec swpSpec : V4CallSpec SepProp}
    {flSpec : BitVec 64 → V4CallSpec SepProp}
    (hCas : envCtx.calls 1 ccId_outlineAtomic3 casSpec)
    (hCasPre :
      (⌜(stdoutGlobalAddr pl + 8#64).toNat % 4 = 0⌝ ∗
        ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
        ptsToU32 (stdoutGlobalAddr pl + 8#64) .full 0#32) ⊢
      casSpec.pre [.int .w64 0#64, .int .w64 1#64, .int .w64 (stdoutGlobalAddr pl + 8#64)])
    (hCasPost : ∀ rets,
      casSpec.post [.int .w64 0#64, .int .w64 1#64, .int .w64 (stdoutGlobalAddr pl + 8#64)] rets ⊢
      ⌜rets = [.int .w64 0#64]⌝ ∗
        ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
        ptsToU32 (stdoutGlobalAddr pl + 8#64) .full 1#32)
    (hFl : ∀ bufPtr, bufBytes.length ≤ 1024 → bufPtr.toNat + 1024 ≤ 2 ^ 64 →
      envCtx.calls 2 (ccId_gpr 1 1) (flSpec bufPtr))
    (hFlPre : ∀ bufPtr, bufBytes.length ≤ 1024 → bufPtr.toNat + 1024 ≤ 2 ^ 64 →
      (⌜(stdoutGlobalAddr pl + 24#64).toNat % 8 = 0 ∧
        (stdoutGlobalAddr pl + 24#64).toNat + 24 ≤ 2 ^ 64⌝ ∗
        bufWriterStdoutFields (stdoutGlobalAddr pl + 24#64) 1024#64 bufPtr bufBytes.length ∗
        bufWriterStdoutBuf 1024#64 bufPtr bufBytes ∗ stdoutStream outBytes) ⊢
      (flSpec bufPtr).pre [.int .w64 (stdoutGlobalAddr pl + 24#64)])
    (hFlPost : ∀ bufPtr rets, bufBytes.length ≤ 1024 → bufPtr.toNat + 1024 ≤ 2 ^ 64 →
      (flSpec bufPtr).post [.int .w64 (stdoutGlobalAddr pl + 24#64)] rets ⊢
      ⌜rets = [.int .w64 0#64]⌝ ∗
        bufWriterStdoutFields (stdoutGlobalAddr pl + 24#64) 1024#64 bufPtr 0 ∗
        bufWriterStdoutBuf 1024#64 bufPtr [] ∗ stdoutStream (outBytes ++ bufBytes))
    (hSwp : envCtx.calls 3 ccId_outlineAtomic2 swpSpec)
    (hSwpPre :
      (⌜(stdoutGlobalAddr pl + 8#64).toNat % 4 = 0⌝ ∗
        ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
        ptsToU32 (stdoutGlobalAddr pl + 8#64) .full 1#32) ⊢
      swpSpec.pre [.int .w64 0#64, .int .w64 (stdoutGlobalAddr pl + 8#64)])
    (hSwpPost : ∀ rets,
      swpSpec.post [.int .w64 0#64, .int .w64 (stdoutGlobalAddr pl + 8#64)] rets ⊢
      ⌜rets = [.int .w64 1#64]⌝ ∗
        ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
        ptsToU32 (stdoutGlobalAddr pl + 8#64) .full 0#32) :
    ((⌜selfRefPtr.toNat % 8 = 0 ∧ stdoutStructPtr.toNat % 8 = 0 ∧ tid ≠ 0#64 ∧
        (tp + tlsOff).toNat % 8 = 0⌝ ∗
      ptsToU64 selfRefPtr dqRef stdoutStructPtr ∗
      ptsToU64 stdoutStructPtr dqStd (stdoutGlobalAddr pl) ∗
      ptsToU64 (tp + tlsOff) dqTid tid ∗
      ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
      StdoutInstanceReady pl m bufBytes ∗ stdoutStream outBytes) ∗
      allocaRes stdoutRefFlush_l2.allocas ab) ⊢
    wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } stdoutRefFlush_l2 ab
      (fun rets => |==> (allocaRes stdoutRefFlush_l2.allocas ab ∗
        ⌜rets = [.int .w64 0#64]⌝ ∗
        ptsToU64 selfRefPtr dqRef stdoutStructPtr ∗
        ptsToU64 stdoutStructPtr dqStd (stdoutGlobalAddr pl) ∗
        ptsToU64 (tp + tlsOff) dqTid tid ∗
        ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
        StdoutInstanceReady pl m [] ∗ stdoutStream (outBytes ++ bufBytes)))
      (fun _ => ⌜False⌝) (fun out _ => onExit out)
      [.int .w64 selfRefPtr] := by
  let S := stdoutGlobalAddr pl
  dsimp only [allocaRes, allocaResAux, stdoutRefFlush_l2, StdoutInstanceReady]
  rw [sepConj_emp]
  apply pure_sepConj_elim_left
  rintro ⟨_, _, htid_ne0, _⟩
  refine Entails.trans (by sep_perm : _ ⊢
    StdoutPayloadReady pl m bufBytes ∗
      ptsToU64 selfRefPtr dqRef stdoutStructPtr ∗ ptsToU64 stdoutStructPtr dqStd S ∗
      ptsToU64 (tp + tlsOff) dqTid tid ∗
      ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
      ptsToU32 (S + 56#64) .full 0#32 ∗ ptsTo (S + 60#64) .full (List.replicate 4 0#8) ∗ stdoutStream outBytes) ?_
  refine Entails.trans (sepConj_mono_left _ (stdoutPayloadReady_unpack_v4 pl m bufBytes)) ?_
  rw [sepExists_sepConj_left]
  apply sepExists_elim; intro bufPtr
  simp only [sepConj_assoc]
  apply pure_sepConj_elim_left
  rintro ⟨hS_ne, hS_al, hS_bnd48, hbuf_ne, hbuf_al, hbuf_va, hbuf_64, hbuf_inv⟩
  have hS_bnd64 : S.toNat + 64 ≤ 2 ^ 64 := by dsimp only [S]; omega
  have hS8_al : (S + 8#64).toNat % 4 = 0 := by
    have hlt : S.toNat + 8 < 2 ^ 64 := by omega
    have hal : S.toNat % 8 = 0 := hS_al
    rw [BitVec.toNat_add, show (8#64 : BitVec 64).toNat = 8 from rfl,
      Nat.mod_eq_of_lt hlt]; omega
  have hS24_al : (S + 24#64).toNat % 8 = 0 := by
    have hlt : S.toNat + 24 < 2 ^ 64 := by omega
    have hal : S.toNat % 8 = 0 := hS_al
    rw [BitVec.toNat_add, show (24#64 : BitVec 64).toNat = 24 from rfl,
      Nat.mod_eq_of_lt hlt]; omega
  have hS24_bnd : (S + 24#64).toNat + 24 ≤ 2 ^ 64 := by
    have hlt : S.toNat + 24 < 2 ^ 64 := by omega
    rw [BitVec.toNat_add, show (24#64 : BitVec 64).toNat = 24 from rfl,
      Nat.mod_eq_of_lt hlt]; omega
  have hlen_le : bufBytes.length ≤ 1024 := hbuf_inv.1
  have hbuf_1024 : bufPtr.toNat + 1024 ≤ 2 ^ 64 := hbuf_64
  -- Block 0: load selfRef, stdoutStruct, TLS tid, branch tid == 0 (false → blk 1)
  apply StdoutV4.wpFnTerm_unfold_blk rfl
  dsimp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
  refine StdoutV4.wp_load_step (addr := selfRefPtr) (dq := dqRef) (bs := leBytes64 stdoutStructPtr)
    (v := .int .w64 stdoutStructPtr)
    (F := ptsToU64 S .full 0#64 ∗ ptsToU32 (S + 8#64) .full 0#32 ∗
      ptsToU32 (S + 12#64) .full 0#32 ∗ ptsToU64 (S + 16#64) .full 0#64 ∗
      bufWriterStdoutFields (S + 24#64) 1024#64 bufPtr bufBytes.length ∗
      bufWriterStdoutBuf 1024#64 bufPtr bufBytes ∗
      ptsTo (S + 49#64) .full (List.replicate 7 0#8) ∗ m.Block bufPtr Pure.STDOUT_BUF_CAP ∗
      ptsToU64 stdoutStructPtr dqStd S ∗ ptsToU64 (tp + tlsOff) dqTid tid ∗
      ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
      ptsToU32 (S + 56#64) .full 0#32 ∗ ptsTo (S + 60#64) .full (List.replicate 4 0#8) ∗ stdoutStream outBytes)
    rfl (by simp [leBytes64]) (StdoutV4.decodeLE_w64_leBytes64 stdoutStructPtr)
    (by dsimp only [ptsToU64]; sep_perm) ?_
  refine StdoutV4.wp_load_step (addr := stdoutStructPtr) (dq := dqStd) (bs := leBytes64 S)
    (v := .int .w64 S)
    (F := ptsToU64 selfRefPtr dqRef stdoutStructPtr ∗ ptsToU64 S .full 0#64 ∗
      ptsToU32 (S + 8#64) .full 0#32 ∗ ptsToU32 (S + 12#64) .full 0#32 ∗
      ptsToU64 (S + 16#64) .full 0#64 ∗
      bufWriterStdoutFields (S + 24#64) 1024#64 bufPtr bufBytes.length ∗
      bufWriterStdoutBuf 1024#64 bufPtr bufBytes ∗
      ptsTo (S + 49#64) .full (List.replicate 7 0#8) ∗ m.Block bufPtr Pure.STDOUT_BUF_CAP ∗
      ptsToU64 (tp + tlsOff) dqTid tid ∗
      ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
      ptsToU32 (S + 56#64) .full 0#32 ∗ ptsTo (S + 60#64) .full (List.replicate 4 0#8) ∗ stdoutStream outBytes)
    rfl (by simp [leBytes64]) (StdoutV4.decodeLE_w64_leBytes64 S)
    (by dsimp only [ptsToU64]; sep_perm) ?_
  apply StdoutV4.wp_pure_symAddr (res := tlsOff)
    (by rw [hTls, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero])
  apply StdoutV4.wp_pure_tlsBase
  refine StdoutV4.wp_pure_bin rfl rfl (res := tp + tlsOff) rfl ?_
  refine StdoutV4.wp_load_step (addr := tp + tlsOff) (dq := dqTid) (bs := leBytes64 tid)
    (v := .int .w64 tid)
    (F := ptsToU64 stdoutStructPtr dqStd S ∗ ptsToU64 selfRefPtr dqRef stdoutStructPtr ∗
      ptsToU64 S .full 0#64 ∗ ptsToU32 (S + 8#64) .full 0#32 ∗
      ptsToU32 (S + 12#64) .full 0#32 ∗ ptsToU64 (S + 16#64) .full 0#64 ∗
      bufWriterStdoutFields (S + 24#64) 1024#64 bufPtr bufBytes.length ∗
      bufWriterStdoutBuf 1024#64 bufPtr bufBytes ∗
      ptsTo (S + 49#64) .full (List.replicate 7 0#8) ∗ m.Block bufPtr Pure.STDOUT_BUF_CAP ∗
      ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
      ptsToU32 (S + 56#64) .full 0#32 ∗ ptsTo (S + 60#64) .full (List.replicate 4 0#8) ∗ stdoutStream outBytes)
    rfl (by simp [leBytes64]) (StdoutV4.decodeLE_w64_leBytes64 tid)
    (by dsimp only [ptsToU64]; sep_perm) ?_
  apply StdoutV4.wp_pure_const
  refine StdoutV4.wp_pure_cmp rfl rfl (res := false)
    (by simp [evalCmpPred, htid_ne0]) ?_
  refine StdoutV4.wp_condBr_false_step rfl rfl ?_
  -- Block 1: load owner S (0#64), compare tid != 0#64 (true → blk 4)
  apply StdoutV4.wpBlockTerm_unfold_blk rfl
  dsimp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
  refine StdoutV4.wp_load_step (addr := S) (dq := .full) (bs := leBytes64 0#64)
    (v := .int .w64 0#64)
    (F := ptsToU64 (tp + tlsOff) dqTid tid ∗ ptsToU64 stdoutStructPtr dqStd S ∗
      ptsToU64 selfRefPtr dqRef stdoutStructPtr ∗ ptsToU32 (S + 8#64) .full 0#32 ∗
      ptsToU32 (S + 12#64) .full 0#32 ∗ ptsToU64 (S + 16#64) .full 0#64 ∗
      bufWriterStdoutFields (S + 24#64) 1024#64 bufPtr bufBytes.length ∗
      bufWriterStdoutBuf 1024#64 bufPtr bufBytes ∗
      ptsTo (S + 49#64) .full (List.replicate 7 0#8) ∗ m.Block bufPtr Pure.STDOUT_BUF_CAP ∗
      ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
      ptsToU32 (S + 56#64) .full 0#32 ∗ ptsTo (S + 60#64) .full (List.replicate 4 0#8) ∗ stdoutStream outBytes)
    rfl (by simp [leBytes64]) (StdoutV4.decodeLE_w64_leBytes64 0#64)
    (by dsimp only [ptsToU64]; sep_perm) ?_
  refine StdoutV4.wp_pure_cmp rfl rfl (res := true)
    (by simp [evalCmpPred, htid_ne0]) ?_
  refine StdoutV4.wp_condBr_true_step rfl rfl ?_
  -- Block 4: CAS4(0, 1, S+8) → 0#64, branch != 0 (false → blk 5)
  apply StdoutV4.wpBlockTerm_unfold_blk rfl
  dsimp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
  apply StdoutV4.wp_pure_const
  refine StdoutV4.wp_pure_bin rfl rfl (res := S + 8#64) rfl ?_
  apply StdoutV4.wp_pure_const; apply StdoutV4.wp_pure_const
  apply StdoutV4.wp_pure_const; apply StdoutV4.wp_pure_const
  apply StdoutV4.wp_pure_const; apply StdoutV4.wp_pure_const
  apply StdoutV4.wp_pure_const; apply StdoutV4.wp_pure_const
  refine StdoutV4.wp_call_step (spec := casSpec)
    (argVals := [.int .w64 0#64, .int .w64 1#64, .int .w64 (S + 8#64)])
    (F := ptsToU64 S .full 0#64 ∗ ptsToU64 (tp + tlsOff) dqTid tid ∗
      ptsToU64 stdoutStructPtr dqStd S ∗ ptsToU64 selfRefPtr dqRef stdoutStructPtr ∗
      ptsToU32 (S + 12#64) .full 0#32 ∗ ptsToU64 (S + 16#64) .full 0#64 ∗
      bufWriterStdoutFields (S + 24#64) 1024#64 bufPtr bufBytes.length ∗
      bufWriterStdoutBuf 1024#64 bufPtr bufBytes ∗
      ptsTo (S + 49#64) .full (List.replicate 7 0#8) ∗ m.Block bufPtr Pure.STDOUT_BUF_CAP ∗
      ptsToU32 (S + 56#64) .full 0#32 ∗ ptsTo (S + 60#64) .full (List.replicate 4 0#8) ∗ stdoutStream outBytes)
    rfl hCas
    (Entails.trans (by
        refine StdoutV4.sepConj_pure_intro_l hS8_al ?_
        dsimp only [ptsToU64]; sep_perm)
      (sepConj_mono_left _ hCasPre))
    (fun retsCas => ?_)
  refine Entails.trans (sepConj_mono_left _ (hCasPost retsCas)) ?_
  apply StdoutV4.sepConj_pure_elim_l; intro hretsCas; subst hretsCas
  refine StdoutV4.wp_pure_trunc rfl ?_
  apply StdoutV4.wp_pure_const
  refine StdoutV4.wp_pure_cmp rfl rfl (res := false) (by decide) ?_
  refine StdoutV4.wp_condBr_false_step rfl rfl ?_
  -- Block 5: store owner=tid, count=1, check borrow flag [S+16] == 0 (false != 0 → blk 6)
  apply StdoutV4.wpBlockTerm_unfold_blk rfl
  dsimp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
  refine StdoutV4.wp_store_full_step (addr := S) (oldBs := leBytes64 0#64) (newBs := leBytes64 tid)
    (F := ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
      ptsToU32 (S + 8#64) .full 1#32 ∗ ptsToU64 (tp + tlsOff) dqTid tid ∗
      ptsToU64 stdoutStructPtr dqStd S ∗ ptsToU64 selfRefPtr dqRef stdoutStructPtr ∗
      ptsToU32 (S + 12#64) .full 0#32 ∗ ptsToU64 (S + 16#64) .full 0#64 ∗
      bufWriterStdoutFields (S + 24#64) 1024#64 bufPtr bufBytes.length ∗
      bufWriterStdoutBuf 1024#64 bufPtr bufBytes ∗
      ptsTo (S + 49#64) .full (List.replicate 7 0#8) ∗ m.Block bufPtr Pure.STDOUT_BUF_CAP ∗
      ptsToU32 (S + 56#64) .full 0#32 ∗ ptsTo (S + 60#64) .full (List.replicate 4 0#8) ∗ stdoutStream outBytes)
    rfl (by simp [leBytes64]) rfl (by dsimp only [ptsToU64]; sep_perm) ?_
  apply StdoutV4.wp_pure_const
  refine StdoutV4.wp_pure_bin rfl rfl (res := S + 12#64) rfl ?_
  refine StdoutV4.wp_pure_trunc rfl ?_
  refine StdoutV4.wp_store_full_step (addr := S + 12#64) (oldBs := leBytes32 0#32) (newBs := leBytes32 1#32)
    (F := ptsToU64 S .full tid ∗
      ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
      ptsToU32 (S + 8#64) .full 1#32 ∗ ptsToU64 (tp + tlsOff) dqTid tid ∗
      ptsToU64 stdoutStructPtr dqStd S ∗ ptsToU64 selfRefPtr dqRef stdoutStructPtr ∗
      ptsToU64 (S + 16#64) .full 0#64 ∗
      bufWriterStdoutFields (S + 24#64) 1024#64 bufPtr bufBytes.length ∗
      bufWriterStdoutBuf 1024#64 bufPtr bufBytes ∗
      ptsTo (S + 49#64) .full (List.replicate 7 0#8) ∗ m.Block bufPtr Pure.STDOUT_BUF_CAP ∗
      ptsToU32 (S + 56#64) .full 0#32 ∗ ptsTo (S + 60#64) .full (List.replicate 4 0#8) ∗ stdoutStream outBytes)
    rfl (by simp [leBytes32]) rfl (by dsimp only [ptsToU32, ptsToU64]; sep_perm) ?_
  apply StdoutV4.wp_pure_const
  refine StdoutV4.wp_pure_bin rfl rfl (res := S + 16#64) rfl ?_
  refine StdoutV4.wp_load_step (addr := S + 16#64) (dq := .full) (bs := leBytes64 0#64)
    (v := .int .w64 0#64)
    (F := ptsToU32 (S + 12#64) .full 1#32 ∗ ptsToU64 S .full tid ∗
      ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
      ptsToU32 (S + 8#64) .full 1#32 ∗ ptsToU64 (tp + tlsOff) dqTid tid ∗
      ptsToU64 stdoutStructPtr dqStd S ∗ ptsToU64 selfRefPtr dqRef stdoutStructPtr ∗
      bufWriterStdoutFields (S + 24#64) 1024#64 bufPtr bufBytes.length ∗
      bufWriterStdoutBuf 1024#64 bufPtr bufBytes ∗
      ptsTo (S + 49#64) .full (List.replicate 7 0#8) ∗ m.Block bufPtr Pure.STDOUT_BUF_CAP ∗
      ptsToU32 (S + 56#64) .full 0#32 ∗ ptsTo (S + 60#64) .full (List.replicate 4 0#8) ∗ stdoutStream outBytes)
    rfl (by simp [leBytes64]) (StdoutV4.decodeLE_w64_leBytes64 0#64)
    (by dsimp only [ptsToU32, ptsToU64]; sep_perm) ?_
  apply StdoutV4.wp_pure_const
  refine StdoutV4.wp_pure_cmp rfl rfl (res := false) (by decide) ?_
  refine StdoutV4.wp_condBr_false_step rfl rfl ?_
  -- Block 6: borrow_mut (-1), call flush_buf(S+24), restore borrow=0 & count=0, branch eq (true → blk 8)
  apply StdoutV4.wpBlockTerm_unfold_blk rfl
  dsimp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
  apply StdoutV4.wp_pure_const
  apply StdoutV4.wp_pure_const
  refine StdoutV4.wp_pure_bin rfl rfl (res := S + 16#64) rfl ?_
  refine StdoutV4.wp_store_full_step (addr := S + 16#64) (oldBs := leBytes64 0#64)
    (newBs := leBytes64 0xffffffffffffffff#64)
    (F := ptsToU32 (S + 12#64) .full 1#32 ∗ ptsToU64 S .full tid ∗
      ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
      ptsToU32 (S + 8#64) .full 1#32 ∗ ptsToU64 (tp + tlsOff) dqTid tid ∗
      ptsToU64 stdoutStructPtr dqStd S ∗ ptsToU64 selfRefPtr dqRef stdoutStructPtr ∗
      bufWriterStdoutFields (S + 24#64) 1024#64 bufPtr bufBytes.length ∗
      bufWriterStdoutBuf 1024#64 bufPtr bufBytes ∗
      ptsTo (S + 49#64) .full (List.replicate 7 0#8) ∗ m.Block bufPtr Pure.STDOUT_BUF_CAP ∗
      ptsToU32 (S + 56#64) .full 0#32 ∗ ptsTo (S + 60#64) .full (List.replicate 4 0#8) ∗ stdoutStream outBytes)
    rfl (by simp [leBytes64]) rfl (by sep_perm) ?_
  apply StdoutV4.wp_pure_const
  refine StdoutV4.wp_pure_bin rfl rfl (res := S + 24#64) rfl ?_
  refine StdoutV4.wp_call_step (spec := flSpec bufPtr)
    (argVals := [.int .w64 (S + 24#64)])
    (F := ptsToU64 (S + 16#64) .full 0xffffffffffffffff#64 ∗
      ptsToU32 (S + 12#64) .full 1#32 ∗ ptsToU64 S .full tid ∗
      ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
      ptsToU32 (S + 8#64) .full 1#32 ∗ ptsToU64 (tp + tlsOff) dqTid tid ∗
      ptsToU64 stdoutStructPtr dqStd S ∗ ptsToU64 selfRefPtr dqRef stdoutStructPtr ∗
      ptsTo (S + 49#64) .full (List.replicate 7 0#8) ∗ m.Block bufPtr Pure.STDOUT_BUF_CAP ∗
      ptsToU32 (S + 56#64) .full 0#32 ∗ ptsTo (S + 60#64) .full (List.replicate 4 0#8))
    rfl (hFl bufPtr hlen_le hbuf_1024)
    (Entails.trans (by
        refine StdoutV4.sepConj_pure_intro_l ⟨hS24_al, hS24_bnd⟩ ?_
        dsimp only [ptsToU64]; sep_perm)
      (sepConj_mono_left _ (hFlPre bufPtr hlen_le hbuf_1024)))
    (fun retsFl => ?_)
  refine Entails.trans (sepConj_mono_left _ (hFlPost bufPtr retsFl hlen_le hbuf_1024)) ?_
  apply StdoutV4.sepConj_pure_elim_l; intro hretsFl; subst hretsFl
  apply StdoutV4.wp_pure_const
  refine StdoutV4.wp_pure_bin rfl rfl (res := S + 16#64) rfl ?_
  refine StdoutV4.wp_load_step (addr := S + 16#64) (dq := .full)
    (bs := leBytes64 0xffffffffffffffff#64) (v := .int .w64 0xffffffffffffffff#64)
    (F := bufWriterStdoutFields (S + 24#64) 1024#64 bufPtr 0 ∗
      bufWriterStdoutBuf 1024#64 bufPtr [] ∗ stdoutStream (outBytes ++ bufBytes) ∗
      ptsToU32 (S + 12#64) .full 1#32 ∗ ptsToU64 S .full tid ∗
      ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
      ptsToU32 (S + 8#64) .full 1#32 ∗ ptsToU64 (tp + tlsOff) dqTid tid ∗
      ptsToU64 stdoutStructPtr dqStd S ∗ ptsToU64 selfRefPtr dqRef stdoutStructPtr ∗
      ptsTo (S + 49#64) .full (List.replicate 7 0#8) ∗ m.Block bufPtr Pure.STDOUT_BUF_CAP ∗
      ptsToU32 (S + 56#64) .full 0#32 ∗ ptsTo (S + 60#64) .full (List.replicate 4 0#8))
    rfl (by simp [leBytes64]) (StdoutV4.decodeLE_w64_leBytes64 0xffffffffffffffff#64)
    (by dsimp only [ptsToU64]; sep_perm) ?_
  apply StdoutV4.wp_pure_const
  refine StdoutV4.wp_pure_bin rfl rfl (res := S + 12#64) rfl ?_
  refine StdoutV4.wp_load_step (addr := S + 12#64) (dq := .full) (bs := leBytes32 1#32)
    (v := .int .w32 1#32)
    (F := ptsToU64 (S + 16#64) .full 0xffffffffffffffff#64 ∗
      bufWriterStdoutFields (S + 24#64) 1024#64 bufPtr 0 ∗
      bufWriterStdoutBuf 1024#64 bufPtr [] ∗ stdoutStream (outBytes ++ bufBytes) ∗
      ptsToU64 S .full tid ∗ ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
      ptsToU32 (S + 8#64) .full 1#32 ∗ ptsToU64 (tp + tlsOff) dqTid tid ∗
      ptsToU64 stdoutStructPtr dqStd S ∗ ptsToU64 selfRefPtr dqRef stdoutStructPtr ∗
      ptsTo (S + 49#64) .full (List.replicate 7 0#8) ∗ m.Block bufPtr Pure.STDOUT_BUF_CAP ∗
      ptsToU32 (S + 56#64) .full 0#32 ∗ ptsTo (S + 60#64) .full (List.replicate 4 0#8))
    rfl (by simp [leBytes32]) (StdoutV4.decodeLE_w32_leBytes32 1#32)
    (by dsimp only [ptsToU32, ptsToU64]; sep_perm) ?_
  apply StdoutV4.wp_pure_const
  refine StdoutV4.wp_pure_bin rfl rfl (res := 0#64) (by decide) ?_
  apply StdoutV4.wp_pure_const
  refine StdoutV4.wp_pure_bin rfl rfl (res := 0#32) (by decide) ?_
  refine StdoutV4.wp_pure_cmp rfl rfl (res := true) (by decide) ?_
  apply StdoutV4.wp_pure_const
  refine StdoutV4.wp_pure_bin rfl rfl (res := S + 16#64) rfl ?_
  refine StdoutV4.wp_store_full_step (addr := S + 16#64)
    (oldBs := leBytes64 0xffffffffffffffff#64) (newBs := leBytes64 0#64)
    (F := ptsToU32 (S + 12#64) .full 1#32 ∗
      bufWriterStdoutFields (S + 24#64) 1024#64 bufPtr 0 ∗
      bufWriterStdoutBuf 1024#64 bufPtr [] ∗ stdoutStream (outBytes ++ bufBytes) ∗
      ptsToU64 S .full tid ∗ ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
      ptsToU32 (S + 8#64) .full 1#32 ∗ ptsToU64 (tp + tlsOff) dqTid tid ∗
      ptsToU64 stdoutStructPtr dqStd S ∗ ptsToU64 selfRefPtr dqRef stdoutStructPtr ∗
      ptsTo (S + 49#64) .full (List.replicate 7 0#8) ∗ m.Block bufPtr Pure.STDOUT_BUF_CAP ∗
      ptsToU32 (S + 56#64) .full 0#32 ∗ ptsTo (S + 60#64) .full (List.replicate 4 0#8))
    rfl (by simp [leBytes64]) rfl (by dsimp only [ptsToU32, ptsToU64]; sep_perm) ?_
  apply StdoutV4.wp_pure_const
  refine StdoutV4.wp_pure_bin rfl rfl (res := S + 12#64) rfl ?_
  refine StdoutV4.wp_store_full_step (addr := S + 12#64)
    (oldBs := leBytes32 1#32) (newBs := leBytes32 0#32)
    (F := ptsToU64 (S + 16#64) .full 0#64 ∗
      bufWriterStdoutFields (S + 24#64) 1024#64 bufPtr 0 ∗
      bufWriterStdoutBuf 1024#64 bufPtr [] ∗ stdoutStream (outBytes ++ bufBytes) ∗
      ptsToU64 S .full tid ∗ ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
      ptsToU32 (S + 8#64) .full 1#32 ∗ ptsToU64 (tp + tlsOff) dqTid tid ∗
      ptsToU64 stdoutStructPtr dqStd S ∗ ptsToU64 selfRefPtr dqRef stdoutStructPtr ∗
      ptsTo (S + 49#64) .full (List.replicate 7 0#8) ∗ m.Block bufPtr Pure.STDOUT_BUF_CAP ∗
      ptsToU32 (S + 56#64) .full 0#32 ∗ ptsTo (S + 60#64) .full (List.replicate 4 0#8))
    rfl (by simp [leBytes32]) rfl (by dsimp only [ptsToU32, ptsToU64]; sep_perm) ?_
  refine StdoutV4.wp_condBr_true_step rfl rfl ?_
  -- Block 8: clear owner=0, SWP4(0, S+8) → 1#64, branch != 2 (true → blk 7)
  apply StdoutV4.wpBlockTerm_unfold_blk rfl
  dsimp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
  apply StdoutV4.wp_pure_const
  refine StdoutV4.wp_pure_bin rfl rfl (res := S + 8#64) rfl ?_
  apply StdoutV4.wp_pure_const
  refine StdoutV4.wp_pure_bin rfl rfl (res := 0#64) (by decide) ?_
  apply StdoutV4.wp_pure_const; apply StdoutV4.wp_pure_const
  apply StdoutV4.wp_pure_const; apply StdoutV4.wp_pure_const
  apply StdoutV4.wp_pure_const
  refine StdoutV4.wp_store_full_step (addr := S) (oldBs := leBytes64 tid) (newBs := leBytes64 0#64)
    (F := ptsToU32 (S + 12#64) .full 0#32 ∗ ptsToU64 (S + 16#64) .full 0#64 ∗
      bufWriterStdoutFields (S + 24#64) 1024#64 bufPtr 0 ∗
      bufWriterStdoutBuf 1024#64 bufPtr [] ∗ stdoutStream (outBytes ++ bufBytes) ∗
      ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
      ptsToU32 (S + 8#64) .full 1#32 ∗ ptsToU64 (tp + tlsOff) dqTid tid ∗
      ptsToU64 stdoutStructPtr dqStd S ∗ ptsToU64 selfRefPtr dqRef stdoutStructPtr ∗
      ptsTo (S + 49#64) .full (List.replicate 7 0#8) ∗ m.Block bufPtr Pure.STDOUT_BUF_CAP ∗
      ptsToU32 (S + 56#64) .full 0#32 ∗ ptsTo (S + 60#64) .full (List.replicate 4 0#8))
    rfl (by simp [leBytes64]) rfl (by dsimp only [ptsToU32, ptsToU64]; sep_perm) ?_
  refine StdoutV4.wp_call_step (spec := swpSpec)
    (argVals := [.int .w64 0#64, .int .w64 (S + 8#64)])
    (F := ptsToU64 S .full 0#64 ∗ ptsToU32 (S + 12#64) .full 0#32 ∗
      ptsToU64 (S + 16#64) .full 0#64 ∗
      bufWriterStdoutFields (S + 24#64) 1024#64 bufPtr 0 ∗
      bufWriterStdoutBuf 1024#64 bufPtr [] ∗ stdoutStream (outBytes ++ bufBytes) ∗
      ptsToU64 (tp + tlsOff) dqTid tid ∗ ptsToU64 stdoutStructPtr dqStd S ∗
      ptsToU64 selfRefPtr dqRef stdoutStructPtr ∗
      ptsTo (S + 49#64) .full (List.replicate 7 0#8) ∗ m.Block bufPtr Pure.STDOUT_BUF_CAP ∗
      ptsToU32 (S + 56#64) .full 0#32 ∗ ptsTo (S + 60#64) .full (List.replicate 4 0#8))
    rfl hSwp
    (Entails.trans (by
        refine StdoutV4.sepConj_pure_intro_l hS8_al ?_
        dsimp only [ptsToU64]; sep_perm)
      (sepConj_mono_left _ hSwpPre))
    (fun retsSwp => ?_)
  refine Entails.trans (sepConj_mono_left _ (hSwpPost retsSwp)) ?_
  apply StdoutV4.sepConj_pure_elim_l; intro hretsSwp; subst hretsSwp
  refine StdoutV4.wp_pure_trunc rfl ?_
  apply StdoutV4.wp_pure_const
  refine StdoutV4.wp_pure_bin rfl rfl (res := 0#64) (by decide) ?_
  apply StdoutV4.wp_pure_const
  refine StdoutV4.wp_pure_cmp rfl rfl (res := true) (by decide) ?_
  refine StdoutV4.wp_condBr_true_step rfl rfl ?_
  -- Block 7: ret [0#64], pack StdoutPayloadReady pl m []
  apply StdoutV4.wpBlockTerm_unfold_blk rfl
  dsimp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
  refine StdoutV4.wp_ret_step (retVals := [.int .w64 0#64]) rfl ?_
  have hpack := stdoutPayloadReady_pack_v4 pl m bufPtr []
    hS_ne hS_al hS_bnd48 hbuf_ne hbuf_al hbuf_va hbuf_64 (Pure.LineWriterBufInv_init _)
  refine Entails.trans ?_ (bupd_intro _)
  rw [emp_sepConj]
  refine pure_sepConj_intro_left rfl ?_
  refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (sepConj_mono_right _ (sepConj_mono_left _ hpack)))))
  sep_perm

end VerifiedLibraries.RustStd
