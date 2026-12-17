/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V4.Upper
public import VerifiedLibraries.RustStd.Proofs.CcTable
public import VerifiedLibraries.RustStd.Proofs.Io.StdoutInit
public import VerifiedLibraries.RustStd.Proofs.Io.StdoutBufV4
import VerifiedLibraries.RustStd.Proofs.Io.StdoutV4Helpers

/-!
# V4 `wpFnTerm` Proofs for `StdoutBufBase` / `StdoutBuf` Atoms (`Io.StdoutBufWpV4`)

Proves erased-mode V4 `wpFnTerm` contracts for the four remaining V4-certified atoms in `StdoutBufV4`:
- `stdoutFast_l2` (`stdout_ready_atom_ok`)
- `stdoutWriteAllCold_l2` (`buf_writer_write_all_cold_empty_atom_ok`)
- `stdoutWriteAll_l2` (`stdout_write_all_atom_ok`)
- `stdoutFlush_l2` (`stdout_flush_atom_ok`)
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open ProofLib.V4 ProofLib.Arm64.V4 VerifiedLibraries.Mallocng VerifiedLibraries.MuslRust

private theorem align4_and3_zero_buf {p : BitVec 64} (h : p.toNat % 4 = 0) :
    p &&& 3#64 = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, show (3#64 : BitVec 64).toNat = 3 from rfl,
    show (0#64 : BitVec 64).toNat = 0 from rfl]
  have hmod : p.toNat &&& 3 = p.toNat % 4 := by
    change p.toNat &&& (2 ^ 2 - 1) = p.toNat % 2 ^ 2
    exact Nat.and_two_pow_sub_one_eq_mod p.toNat 2
  omega

private theorem wrapper_ab0_align8 {ab : AllocaId → BitVec 64}
    (hLayout : FrameChunksAbLayout 32 stdoutWrapperChunks ab) :
    (ab 0 + 8#64).toNat % 8 = 0 := by
  rcases hLayout with ⟨sp0, hsp0_al, rfl⟩
  change (sp0 + ProofLib.V4.L1.intToBv64 (-32) + 8#64).toNat % 8 = 0
  rw [show ProofLib.V4.L1.intToBv64 (-32) = BitVec.ofNat 64 (2 ^ 64 - 32) by decide,
    BitVec.add_assoc, BitVec.toNat_add]
  have hc : (BitVec.ofNat 64 (2 ^ 64 - 32) + 8#64).toNat = 2 ^ 64 - 24 := by decide
  rw [hc]; omega

private theorem reclaim_slot16 (s v : BitVec 64) :
    (ptsToUninit s 8 ∗ ptsTo (s + 8#64) .full (leBytes64 v)) ⊢ |==> ptsToUninit s 16 := by
  refine Entails.trans (sepConj_mono_right _ (ptsTo_uninit_of_full _ _)) (Entails.trans (bupd_frame_l _ _) ?_)
  rw [length_leBytes64, ← ptsToUninit_add (by decide : 8 + 8 ≤ 2 ^ 64)]
  exact bupd_mono Entails.rfl

public theorem stdoutFast_wp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (bufBytes : List (BitVec 8))
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    (hSym : envCtx.symAddr 0 = stdoutGlobalAddr pl) :
    StdoutInstanceReady pl m bufBytes ⊢
    wpFnTerm arm64V4Arch .erased envCtx cfg stdoutFast_l2 ab
      (fun rets => |==> (⌜rets = [.int .w64 (stdoutGlobalAddr pl)]⌝ ∗
        StdoutInstanceReady pl m bufBytes))
      (fun _ => ⌜False⌝) (fun out _ => onExit out) [] := by
  dsimp only [StdoutInstanceReady, StdoutPayloadReady]
  rw [sepConj_assoc]
  apply pure_sepConj_elim_left; rintro ⟨hbase_ne, hbase_al, hbase_bnd⟩
  have honce_al := stdoutGlobal_once_align hbase_al hbase_bnd
  apply StdoutV4.wpFnTerm_unfold_blk rfl
  dsimp only [List.reverse_nil]
  apply StdoutV4.wp_pure_symAddr (res := stdoutGlobalAddr pl + 56#64) (by simp [hSym])
  apply StdoutV4.wp_pure_const
  apply StdoutV4.wp_pure_and rfl rfl
  apply StdoutV4.wp_pure_const
  refine StdoutV4.wp_pure_cmp rfl rfl (res := true)
    (by simp [ProofLib.V4.evalCmpPred, align4_and3_zero_buf honce_al]) ?_
  apply StdoutV4.wp_assert_step rfl
  refine StdoutV4.wp_loadAtm_step (addr := stdoutGlobalAddr pl + 56#64) (dq := .full)
    (bs := leBytes32 0#32)
    (F := ptsToU64 (stdoutGlobalAddr pl) .full 0#64 ∗
      ptsToU32 (stdoutGlobalAddr pl + 8#64) .full 0#32 ∗
      ptsToU32 (stdoutGlobalAddr pl + 12#64) .full 0#32 ∗
      ptsToU64 (stdoutGlobalAddr pl + 16#64) .full 0#64 ∗
      StdoutLineWriterReady pl m bufBytes ∗
      ptsTo (stdoutGlobalAddr pl + 60#64) .full (List.replicate 4 0#8))
    rfl (by simp) (StdoutV4.decodeLE_w32_leBytes32 0#32) (by dsimp only [ptsToU32]; sep_perm) ?_
  apply StdoutV4.wp_pure_const
  refine StdoutV4.wp_pure_cmp rfl rfl (res := false) (by decide) ?_
  refine StdoutV4.wp_condBr_false_step rfl rfl ?_
  apply StdoutV4.wpBlockTerm_unfold_blk rfl
  dsimp only [List.reverse_nil]
  apply StdoutV4.wp_pure_symAddr (res := stdoutGlobalAddr pl) (by simp [hSym])
  refine StdoutV4.wp_ret_step (retVals := [.int .w64 (stdoutGlobalAddr pl)]) rfl ?_
  refine Entails.trans ?_ (bupd_intro _)
  refine pure_sepConj_intro_left rfl ?_
  dsimp only [ptsToU32]
  sep_cancel

private theorem stdoutWriteAllCold_blk4_wp {onExit : ProcessOutcome → Prop}
    (bwPtr cap bufPtr strPtr : BitVec 64) (dq : Dfrac) (bs outBytes : List (BitVec 8))
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {uwSpec : V4CallSpec SepProp}
    (hge : cap.toNat ≤ bs.length) (herr : bs.length < syscallErrThreshold.toNat)
    (hstr_bnd : strPtr.toNat + bs.length ≤ 2 ^ 64)
    (hUw : envCtx.calls 2 (ccId_gpr 2 1) uwSpec)
    (hUwPre :
      (⌜strPtr.toNat + bs.length ≤ 2 ^ 64 ∧ bs.length < syscallErrThreshold.toNat⌝ ∗
        ptsTo strPtr dq bs ∗ stdoutStream outBytes) ⊢
      uwSpec.pre [.int .w64 strPtr, .int .w64 (BitVec.ofNat 64 bs.length)])
    (hUwPost : ∀ rets,
      uwSpec.post [.int .w64 strPtr, .int .w64 (BitVec.ofNat 64 bs.length)] rets ⊢
      ⌜rets = [.int .w64 0#64]⌝ ∗ ptsTo strPtr dq bs ∗ stdoutStream (outBytes ++ bs)) :
    (bufWriterStdoutFields bwPtr cap bufPtr 0 ∗ ptsToUninit bufPtr cap.toNat ∗
      ptsTo strPtr dq bs ∗ stdoutStream outBytes) ⊢
    wpBlockTerm arm64V4Arch .erased envCtx cfg stdoutWriteAllCold_l2 ab
      (fun rets => |==> (⌜rets = [.int .w64 0#64]⌝ ∗
        bufWriterStdoutFields bwPtr cap bufPtr 0 ∗ ptsToUninit bufPtr cap.toNat ∗
        ptsTo strPtr dq bs ∗ stdoutStream (outBytes ++ bs)))
      (fun _ => ⌜False⌝) (fun out _ => onExit out) 4
      [.int .w64 strPtr, .int .w64 cap, .int .w64 bwPtr, .int .w64 (BitVec.ofNat 64 bs.length)] := by
  have hbs_lt : bs.length < 2 ^ 64 := by
    have : syscallErrThreshold.toNat < 2 ^ 64 := by decide
    omega
  have hbs_uge : decide (cap ≤ BitVec.ofNat 64 bs.length) = true := by
    simp only [decide_eq_true_eq, BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbs_lt]
    exact hge
  -- Block 4: uge(bs.length, cap) = true → Block 6
  apply StdoutV4.wpBlockTerm_unfold_blk rfl
  dsimp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
  refine StdoutV4.wp_pure_cmp rfl rfl (res := true)
    (by
      change decide (cap.toNat ≤ (BitVec.ofNat 64 bs.length).toNat) = true
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbs_lt]
      exact decide_eq_true hge) ?_
  refine StdoutV4.wp_condBr_true_step rfl rfl ?_
  -- Block 6: store panicked=1 at bwPtr+24, call unixStdoutWriteAll, ret=0 → Block 10
  apply StdoutV4.wpBlockTerm_unfold_blk rfl
  dsimp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
  apply StdoutV4.wp_pure_const
  apply StdoutV4.wp_pure_const
  apply StdoutV4.wp_pure_const
  apply StdoutV4.wp_pure_or_zero_l rfl rfl
  apply StdoutV4.wp_pure_const
  apply StdoutV4.wp_pure_or_zero_l rfl rfl
  apply StdoutV4.wp_pure_const
  apply StdoutV4.wp_pure_add rfl rfl
  apply StdoutV4.wp_pure_const
  refine StdoutV4.wp_store_full_step (addr := bwPtr + 24#64) (oldBs := [0#8]) (newBs := [1#8])
    (F := ptsToU64 bwPtr .full cap ∗ ptsToU64 (bwPtr + 8#64) .full bufPtr ∗
      ptsToU64 (bwPtr + 16#64) .full (BitVec.ofNat 64 0) ∗
      ptsToUninit bufPtr cap.toNat ∗ ptsTo strPtr dq bs ∗ stdoutStream outBytes)
    rfl rfl rfl (by dsimp only [bufWriterStdoutFields, ptsToU8]; sep_perm) ?_
  refine StdoutV4.wp_call_step (spec := uwSpec)
    (argVals := [.int .w64 strPtr, .int .w64 (BitVec.ofNat 64 bs.length)])
    (F := ptsTo (bwPtr + 24#64) .full [1#8] ∗
      ptsToU64 bwPtr .full cap ∗ ptsToU64 (bwPtr + 8#64) .full bufPtr ∗
      ptsToU64 (bwPtr + 16#64) .full (BitVec.ofNat 64 0) ∗
      ptsToUninit bufPtr cap.toNat)
    rfl hUw
    (Entails.trans (by refine StdoutV4.sepConj_pure_intro_l ⟨hstr_bnd, herr⟩ ?_; sep_perm)
      (sepConj_mono_left _ hUwPre))
    (fun rets0 => ?_)
  refine Entails.trans (sepConj_mono_left _ (hUwPost rets0)) ?_
  apply StdoutV4.sepConj_pure_elim_l; intro hrets0; subst hrets0
  apply StdoutV4.wp_pure_const
  refine StdoutV4.wp_pure_cmp rfl rfl (res := true) (by decide) ?_
  refine StdoutV4.wp_condBr_true_step rfl rfl ?_
  -- Block 10: store panicked=0 at bwPtr+24, return [0#64]
  apply StdoutV4.wpBlockTerm_unfold_blk rfl
  dsimp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
  apply StdoutV4.wp_pure_const
  apply StdoutV4.wp_pure_add rfl rfl
  apply StdoutV4.wp_pure_const
  refine StdoutV4.wp_store_full_step (addr := bwPtr + 24#64) (oldBs := [1#8]) (newBs := [0#8])
    (F := ptsTo strPtr dq bs ∗ stdoutStream (outBytes ++ bs) ∗
      ptsToU64 bwPtr .full cap ∗ ptsToU64 (bwPtr + 8#64) .full bufPtr ∗
      ptsToU64 (bwPtr + 16#64) .full (BitVec.ofNat 64 0) ∗
      ptsToUninit bufPtr cap.toNat)
    rfl rfl rfl (by sep_perm) ?_
  refine StdoutV4.wp_ret_step (retVals := [.int .w64 0#64]) rfl ?_
  refine Entails.trans ?_ (bupd_intro _)
  refine pure_sepConj_intro_left rfl ?_
  dsimp only [bufWriterStdoutFields, ptsToU8]
  sep_perm

public theorem stdoutWriteAllCold_wp {onExit : ProcessOutcome → Prop}
    (bwPtr cap bufPtr strPtr : BitVec 64) (dq : Dfrac) (bs outBytes : List (BitVec 8))
    (hcap_err : cap.toNat < syscallErrThreshold.toNat)
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {flushSpec uwSpec : V4CallSpec SepProp}
    (hFlush : envCtx.calls 0 (ccId_gpr 1 1) flushSpec)
    (hFlushPre :
      (⌜bwPtr.toNat % 8 = 0 ∧ bwPtr.toNat + 25 ≤ 2 ^ 64 ∧
        bufPtr.toNat + cap.toNat ≤ 2 ^ 64 ∧ cap.toNat < syscallErrThreshold.toNat⌝ ∗
        bufWriterStdoutFields bwPtr cap bufPtr 0 ∗ bufWriterStdoutBuf cap bufPtr [] ∗
        stdoutStream outBytes) ⊢
      flushSpec.pre [.int .w64 bwPtr])
    (hFlushPost : ∀ rets,
      flushSpec.post [.int .w64 bwPtr] rets ⊢
      ⌜rets = [.int .w64 0#64]⌝ ∗
        bufWriterStdoutFields bwPtr cap bufPtr 0 ∗ bufWriterStdoutBuf cap bufPtr [] ∗
        stdoutStream outBytes)
    (hUw : envCtx.calls 2 (ccId_gpr 2 1) uwSpec)
    (hUwPre :
      (⌜strPtr.toNat + bs.length ≤ 2 ^ 64 ∧ bs.length < syscallErrThreshold.toNat⌝ ∗
        ptsTo strPtr dq bs ∗ stdoutStream outBytes) ⊢
      uwSpec.pre [.int .w64 strPtr, .int .w64 (BitVec.ofNat 64 bs.length)])
    (hUwPost : ∀ rets,
      uwSpec.post [.int .w64 strPtr, .int .w64 (BitVec.ofNat 64 bs.length)] rets ⊢
      ⌜rets = [.int .w64 0#64]⌝ ∗ ptsTo strPtr dq bs ∗ stdoutStream (outBytes ++ bs)) :
    (⌜bwPtr.toNat % 8 = 0 ∧ bwPtr.toNat + 25 ≤ 2 ^ 64 ∧
      cap.toNat ≤ bs.length ∧ bs.length < syscallErrThreshold.toNat ∧
      strPtr.toNat + bs.length ≤ 2 ^ 64 ∧ bufPtr.toNat + cap.toNat ≤ 2 ^ 64⌝ ∗
      bufWriterStdoutFields bwPtr cap bufPtr 0 ∗ ptsToUninit bufPtr cap.toNat ∗
      ptsTo strPtr dq bs ∗ stdoutStream outBytes) ⊢
    wpFnTerm arm64V4Arch .erased envCtx cfg stdoutWriteAllCold_l2 ab
      (fun rets => |==> (⌜rets = [.int .w64 0#64]⌝ ∗
        bufWriterStdoutFields bwPtr cap bufPtr 0 ∗ ptsToUninit bufPtr cap.toNat ∗
        ptsTo strPtr dq bs ∗ stdoutStream (outBytes ++ bs)))
      (fun _ => ⌜False⌝) (fun out _ => onExit out)
      [.int .w64 bwPtr, .int .w64 strPtr, .int .w64 (BitVec.ofNat 64 bs.length)] := by
  apply pure_sepConj_elim_left
  rintro ⟨hbw_al, hbw_bnd, hge, herr, hstr_bnd, hbuf_bnd⟩
  have hbuf_nil : ptsToUninit bufPtr cap.toNat = bufWriterStdoutBuf cap bufPtr [] := by
    dsimp only [bufWriterStdoutBuf]; simp [ptsTo_nil]
  -- Block 0: load cap, load len=0, compare ule(bs.length, cap - 0)
  apply StdoutV4.wpFnTerm_unfold_blk rfl
  dsimp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
  refine StdoutV4.wp_load_step (addr := bwPtr) (dq := .full) (bs := leBytes64 cap)
    (F := ptsToU64 (bwPtr + 8#64) .full bufPtr ∗
      ptsToU64 (bwPtr + 16#64) .full (BitVec.ofNat 64 0) ∗
      ptsToU8 (bwPtr + 24#64) .full 0#8 ∗
      ptsToUninit bufPtr cap.toNat ∗ ptsTo strPtr dq bs ∗ stdoutStream outBytes)
    rfl (by simp) (StdoutV4.decodeLE_w64_leBytes64 cap)
    (by dsimp only [bufWriterStdoutFields, ptsToU64]; sep_perm) ?_
  apply StdoutV4.wp_pure_const
  apply StdoutV4.wp_pure_add rfl rfl
  refine StdoutV4.wp_load_step (addr := bwPtr + 16#64) (dq := .full) (bs := leBytes64 0#64)
    (F := ptsTo bwPtr .full (leBytes64 cap) ∗
      ptsToU64 (bwPtr + 8#64) .full bufPtr ∗
      ptsToU8 (bwPtr + 24#64) .full 0#8 ∗
      ptsToUninit bufPtr cap.toNat ∗ ptsTo strPtr dq bs ∗ stdoutStream outBytes)
    rfl (by simp) (StdoutV4.decodeLE_w64_leBytes64 0#64)
    (by dsimp only [ptsToU64]; sep_perm) ?_
  apply StdoutV4.wp_pure_const
  apply StdoutV4.wp_pure_or_zero_l rfl rfl
  apply StdoutV4.wp_pure_const
  apply StdoutV4.wp_pure_or_zero_l rfl rfl
  apply StdoutV4.wp_pure_sub rfl rfl
  by_cases hcmp : evalCmpPred .ule .w64 (BitVec.ofNat 64 bs.length) (cap - 0#64) = true
  · refine StdoutV4.wp_pure_cmp rfl rfl (res := true) hcmp ?_
    refine StdoutV4.wp_condBr_true_step rfl rfl ?_
    refine Entails.trans ?_ (stdoutWriteAllCold_blk4_wp bwPtr cap bufPtr strPtr dq bs outBytes
      hge herr hstr_bnd hUw hUwPre hUwPost)
    dsimp only [bufWriterStdoutFields, ptsToU64]; sep_perm
  · have hcmpF : evalCmpPred .ule .w64 (BitVec.ofNat 64 bs.length) (cap - 0#64) = false := by
      cases h : evalCmpPred .ule .w64 (BitVec.ofNat 64 bs.length) (cap - 0#64)
      · rfl
      · exact absurd h hcmp
    refine StdoutV4.wp_pure_cmp rfl rfl (res := false) hcmpF ?_
    refine StdoutV4.wp_condBr_false_step rfl rfl ?_
    -- Block 1: call flush_buf(bwPtr) → Block 3 → Block 4
    apply StdoutV4.wpBlockTerm_unfold_blk rfl
    dsimp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
    apply StdoutV4.wp_pure_const
    apply StdoutV4.wp_pure_or_zero_l rfl rfl
    apply StdoutV4.wp_pure_const
    apply StdoutV4.wp_pure_or_zero_l rfl rfl
    refine StdoutV4.wp_call_step (spec := flushSpec) (argVals := [.int .w64 bwPtr])
      (F := ptsTo strPtr dq bs)
      rfl hFlush
      (Entails.trans (by
          refine StdoutV4.sepConj_pure_intro_l ⟨hbw_al, hbw_bnd, hbuf_bnd, hcap_err⟩ ?_
          rw [← hbuf_nil]; dsimp only [bufWriterStdoutFields, ptsToU64]; sep_perm)
        (sepConj_mono_left _ hFlushPre))
      (fun rets0 => ?_)
    refine Entails.trans (sepConj_mono_left _ (hFlushPost rets0)) ?_
    apply StdoutV4.sepConj_pure_elim_l; intro hrets0; subst hrets0
    apply StdoutV4.wp_pure_const
    refine StdoutV4.wp_pure_cmp rfl rfl (res := true) (by decide) ?_
    refine StdoutV4.wp_condBr_true_step rfl rfl ?_
    -- Block 3: load cap, jump to Block 4
    apply StdoutV4.wpBlockTerm_unfold_blk rfl
    dsimp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
    refine StdoutV4.wp_load_step (addr := bwPtr) (dq := .full) (bs := leBytes64 cap)
      (F := ptsToU64 (bwPtr + 8#64) .full bufPtr ∗
        ptsToU64 (bwPtr + 16#64) .full (BitVec.ofNat 64 0) ∗
        ptsToU8 (bwPtr + 24#64) .full 0#8 ∗
        bufWriterStdoutBuf cap bufPtr [] ∗ stdoutStream outBytes ∗ ptsTo strPtr dq bs)
      rfl (by simp) (StdoutV4.decodeLE_w64_leBytes64 cap)
      (by dsimp only [bufWriterStdoutFields, ptsToU64]; sep_perm) ?_
    apply StdoutV4.wp_pure_const
    apply StdoutV4.wp_pure_or_zero_l rfl rfl
    refine StdoutV4.wp_br_step rfl ?_
    refine Entails.trans ?_ (stdoutWriteAllCold_blk4_wp bwPtr cap bufPtr strPtr dq bs outBytes
      hge herr hstr_bnd hUw hUwPre hUwPost)
    rw [← hbuf_nil]; dsimp only [bufWriterStdoutFields, ptsToU64]; sep_perm

public theorem stdoutWriteAll_wp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl)
    (stdoutStructPtr strPtr tp tlsOff tid : BitVec 64) (dqStd dqTp dqTid dqLse dq : Dfrac)
    (lseFlag : BitVec 8) (bs outBytes : List (BitVec 8))
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    (hLayout : FrameChunksAbLayout 32 stdoutWrapperChunks ab)
    {refSpec : BitVec 64 → V4CallSpec SepProp}
    (hRef : ∀ selfRefPtr, selfRefPtr.toNat % 8 = 0 →
      envCtx.calls 0 (ccId_gpr 3 1) (refSpec selfRefPtr))
    (hRefPre : ∀ selfRefPtr, selfRefPtr.toNat % 8 = 0 →
      (⌜stdoutStructPtr.toNat % 8 = 0 ∧ tid ≠ 0#64 ∧
        (tp + tlsOff).toNat % 8 = 0 ∧
        strPtr.toNat + bs.length ≤ 2 ^ 64 ∧ bs.length < syscallErrThreshold.toNat⌝ ∗
        ptsToU64 selfRefPtr .full stdoutStructPtr ∗
        ptsToU64 stdoutStructPtr dqStd (stdoutGlobalAddr pl) ∗
        tpidrOwn dqTp tp ∗ ptsToU64 (tp + tlsOff) dqTid tid ∗
        ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
        ptsTo strPtr dq bs ∗ StdoutInstanceReady pl m [] ∗ stdoutStream outBytes) ⊢
      (refSpec selfRefPtr).pre [.int .w64 selfRefPtr, .int .w64 strPtr, .int .w64 (BitVec.ofNat 64 bs.length)])
    (hRefPost : ∀ selfRefPtr rets, selfRefPtr.toNat % 8 = 0 →
      (refSpec selfRefPtr).post [.int .w64 selfRefPtr, .int .w64 strPtr, .int .w64 (BitVec.ofNat 64 bs.length)] rets ⊢
      ⌜rets = [.int .w64 0#64]⌝ ∗
        ptsToU64 selfRefPtr .full stdoutStructPtr ∗
        ptsToU64 stdoutStructPtr dqStd (stdoutGlobalAddr pl) ∗
        tpidrOwn dqTp tp ∗ ptsToU64 (tp + tlsOff) dqTid tid ∗
        ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
        ptsTo strPtr dq bs ∗
        ∃ₛ (flushed bufAfter : List (BitVec 8)), ⌜flushed ++ bufAfter = bs⌝ ∗
          StdoutInstanceReady pl m bufAfter ∗ stdoutStream (outBytes ++ flushed)) :
    ((⌜stdoutStructPtr.toNat % 8 = 0 ∧ tid ≠ 0#64 ∧
      (tp + tlsOff).toNat % 8 = 0 ∧
      strPtr.toNat + bs.length ≤ 2 ^ 64 ∧ bs.length < syscallErrThreshold.toNat⌝ ∗
      ptsToU64 stdoutStructPtr dqStd (stdoutGlobalAddr pl) ∗ tpidrOwn dqTp tp ∗
      ptsToU64 (tp + tlsOff) dqTid tid ∗
      ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
      ptsTo strPtr dq bs ∗ StdoutInstanceReady pl m [] ∗ stdoutStream outBytes) ∗
      allocaRes stdoutWriteAll_l2.allocas ab) ⊢
    wpFnTerm arm64V4Arch .erased envCtx cfg stdoutWriteAll_l2 ab
      (fun rets => |==> (allocaRes stdoutWriteAll_l2.allocas ab ∗
        ⌜rets = [.int .w64 0#64]⌝ ∗
        ptsToU64 stdoutStructPtr dqStd (stdoutGlobalAddr pl) ∗ tpidrOwn dqTp tp ∗
        ptsToU64 (tp + tlsOff) dqTid tid ∗
        ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
        ptsTo strPtr dq bs ∗
        ∃ₛ (flushed bufAfter : List (BitVec 8)), ⌜flushed ++ bufAfter = bs⌝ ∗
          StdoutInstanceReady pl m bufAfter ∗ stdoutStream (outBytes ++ flushed)))
      (fun _ => ⌜False⌝) (fun out _ => onExit out)
      [.int .w64 stdoutStructPtr, .int .w64 strPtr, .int .w64 (BitVec.ofNat 64 bs.length)] := by
  dsimp only [allocaRes, allocaResAux, stdoutWriteAll_l2]
  rw [sepConj_emp, sepConj_assoc]
  apply pure_sepConj_elim_left; rintro ⟨hstr_al, htid_ne0, htls_al, hstr_bnd, hbs_err⟩
  refine Entails.trans (by sep_perm : _ ⊢ ⌜(ab 0).toNat + 16 ≤ 2 ^ 64⌝ ∗
    (ptsToUninit (ab 0) 16 ∗ ptsToU64 stdoutStructPtr dqStd (stdoutGlobalAddr pl) ∗
      tpidrOwn dqTp tp ∗ ptsToU64 (tp + tlsOff) dqTid tid ∗
      ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
      ptsTo strPtr dq bs ∗ StdoutInstanceReady pl m [] ∗ stdoutStream outBytes)) ?_
  apply pure_sepConj_elim_left; intro hab_lt
  have hslot_al := wrapper_ab0_align8 hLayout
  apply StdoutV4.wpFnTerm_unfold_blk rfl
  dsimp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
  apply StdoutV4.wp_pure_allocaAddr (res := ab 0 + 16#64) rfl
  apply StdoutV4.wp_pure_allocaAddr (res := ab 0 + 8#64) rfl
  refine StdoutV4.wp_store_uninit_step (addr := ab 0 + 8#64) (newBs := leBytes64 stdoutStructPtr)
    (F := ptsToUninit (ab 0) 8 ∗ ptsToU64 stdoutStructPtr dqStd (stdoutGlobalAddr pl) ∗
      tpidrOwn dqTp tp ∗ ptsToU64 (tp + tlsOff) dqTid tid ∗
      ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
      ptsTo strPtr dq bs ∗ StdoutInstanceReady pl m [] ∗ stdoutStream outBytes)
    rfl rfl
    (by rw [show (16 : Nat) = 8 + 8 from rfl, ptsToUninit_add (by decide)]; sep_perm) ?_
  apply StdoutV4.wp_pure_allocaAddr (res := ab 0 + 8#64) rfl
  refine StdoutV4.wp_call_step (spec := refSpec (ab 0 + 8#64))
    (argVals := [.int .w64 (ab 0 + 8#64), .int .w64 strPtr, .int .w64 (BitVec.ofNat 64 bs.length)])
    (F := ptsToUninit (ab 0) 8)
    rfl (hRef (ab 0 + 8#64) hslot_al)
    (Entails.trans (by
        refine StdoutV4.sepConj_pure_intro_l ⟨hstr_al, htid_ne0, htls_al, hstr_bnd, hbs_err⟩ ?_
        dsimp only [ptsToU64]; sep_perm)
      (sepConj_mono_left _ (hRefPre (ab 0 + 8#64) hslot_al)))
    (fun rets0 => ?_)
  refine Entails.trans (sepConj_mono_left _ (hRefPost (ab 0 + 8#64) rets0 hslot_al)) ?_
  apply StdoutV4.sepConj_pure_elim_l; intro hrets0; subst hrets0
  refine StdoutV4.wp_ret_step (retVals := [.int .w64 0#64]) rfl ?_
  have hrec := reclaim_slot16 (ab 0) stdoutStructPtr
  refine Entails.trans ?_ (bupd_mono (by
    refine sepConj_mono (pure_sepConj_intro_left hab_lt Entails.rfl)
      (pure_sepConj_intro_left rfl Entails.rfl)))
  refine Entails.trans ?_ (bupd_frame_r _ _)
  refine Entails.trans ?_ (sepConj_mono_left _ hrec)
  dsimp only [ptsToU64]; sep_perm

public theorem stdoutFlush_wp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl)
    (stdoutStructPtr tp tlsOff tid : BitVec 64) (dqStd dqTp dqTid dqLse : Dfrac)
    (lseFlag : BitVec 8) (bufBytes outBytes : List (BitVec 8))
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    (hLayout : FrameChunksAbLayout 32 stdoutWrapperChunks ab)
    {refSpec : BitVec 64 → V4CallSpec SepProp}
    (hRef : ∀ selfRefPtr, selfRefPtr.toNat % 8 = 0 →
      envCtx.calls 0 (ccId_gpr 1 1) (refSpec selfRefPtr))
    (hRefPre : ∀ selfRefPtr, selfRefPtr.toNat % 8 = 0 →
      (⌜stdoutStructPtr.toNat % 8 = 0 ∧ tid ≠ 0#64 ∧
        (tp + tlsOff).toNat % 8 = 0⌝ ∗
        ptsToU64 selfRefPtr .full stdoutStructPtr ∗
        ptsToU64 stdoutStructPtr dqStd (stdoutGlobalAddr pl) ∗
        tpidrOwn dqTp tp ∗ ptsToU64 (tp + tlsOff) dqTid tid ∗
        ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
        StdoutInstanceReady pl m bufBytes ∗ stdoutStream outBytes) ⊢
      (refSpec selfRefPtr).pre [.int .w64 selfRefPtr])
    (hRefPost : ∀ selfRefPtr rets, selfRefPtr.toNat % 8 = 0 →
      (refSpec selfRefPtr).post [.int .w64 selfRefPtr] rets ⊢
      ⌜rets = [.int .w64 0#64]⌝ ∗
        ptsToU64 selfRefPtr .full stdoutStructPtr ∗
        ptsToU64 stdoutStructPtr dqStd (stdoutGlobalAddr pl) ∗
        tpidrOwn dqTp tp ∗ ptsToU64 (tp + tlsOff) dqTid tid ∗
        ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
        StdoutInstanceReady pl m [] ∗ stdoutStream (outBytes ++ bufBytes)) :
    ((⌜stdoutStructPtr.toNat % 8 = 0 ∧ tid ≠ 0#64 ∧
      (tp + tlsOff).toNat % 8 = 0⌝ ∗
      ptsToU64 stdoutStructPtr dqStd (stdoutGlobalAddr pl) ∗ tpidrOwn dqTp tp ∗
      ptsToU64 (tp + tlsOff) dqTid tid ∗
      ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
      StdoutInstanceReady pl m bufBytes ∗ stdoutStream outBytes) ∗
      allocaRes stdoutFlush_l2.allocas ab) ⊢
    wpFnTerm arm64V4Arch .erased envCtx cfg stdoutFlush_l2 ab
      (fun rets => |==> (allocaRes stdoutFlush_l2.allocas ab ∗
        ⌜rets = [.int .w64 0#64]⌝ ∗
        ptsToU64 stdoutStructPtr dqStd (stdoutGlobalAddr pl) ∗ tpidrOwn dqTp tp ∗
        ptsToU64 (tp + tlsOff) dqTid tid ∗
        ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
        StdoutInstanceReady pl m [] ∗ stdoutStream (outBytes ++ bufBytes)))
      (fun _ => ⌜False⌝) (fun out _ => onExit out)
      [.int .w64 stdoutStructPtr] := by
  dsimp only [allocaRes, allocaResAux, stdoutFlush_l2]
  rw [sepConj_emp, sepConj_assoc]
  apply pure_sepConj_elim_left; rintro ⟨hstr_al, htid_ne0, htls_al⟩
  refine Entails.trans (by sep_perm : _ ⊢ ⌜(ab 0).toNat + 16 ≤ 2 ^ 64⌝ ∗
    (ptsToUninit (ab 0) 16 ∗ ptsToU64 stdoutStructPtr dqStd (stdoutGlobalAddr pl) ∗
      tpidrOwn dqTp tp ∗ ptsToU64 (tp + tlsOff) dqTid tid ∗
      ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
      StdoutInstanceReady pl m bufBytes ∗ stdoutStream outBytes)) ?_
  apply pure_sepConj_elim_left; intro hab_lt
  have hslot_al := wrapper_ab0_align8 hLayout
  apply StdoutV4.wpFnTerm_unfold_blk rfl
  dsimp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
  apply StdoutV4.wp_pure_allocaAddr (res := ab 0 + 16#64) rfl
  apply StdoutV4.wp_pure_allocaAddr (res := ab 0 + 8#64) rfl
  refine StdoutV4.wp_store_uninit_step (addr := ab 0 + 8#64) (newBs := leBytes64 stdoutStructPtr)
    (F := ptsToUninit (ab 0) 8 ∗ ptsToU64 stdoutStructPtr dqStd (stdoutGlobalAddr pl) ∗
      tpidrOwn dqTp tp ∗ ptsToU64 (tp + tlsOff) dqTid tid ∗
      ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
      StdoutInstanceReady pl m bufBytes ∗ stdoutStream outBytes)
    rfl rfl
    (by rw [show (16 : Nat) = 8 + 8 from rfl, ptsToUninit_add (by decide)]; sep_perm) ?_
  apply StdoutV4.wp_pure_allocaAddr (res := ab 0 + 8#64) rfl
  refine StdoutV4.wp_call_step (spec := refSpec (ab 0 + 8#64))
    (argVals := [.int .w64 (ab 0 + 8#64)])
    (F := ptsToUninit (ab 0) 8)
    rfl (hRef (ab 0 + 8#64) hslot_al)
    (Entails.trans (by
        refine StdoutV4.sepConj_pure_intro_l ⟨hstr_al, htid_ne0, htls_al⟩ ?_
        dsimp only [ptsToU64]; sep_perm)
      (sepConj_mono_left _ (hRefPre (ab 0 + 8#64) hslot_al)))
    (fun rets0 => ?_)
  refine Entails.trans (sepConj_mono_left _ (hRefPost (ab 0 + 8#64) rets0 hslot_al)) ?_
  apply StdoutV4.sepConj_pure_elim_l; intro hrets0; subst hrets0
  refine StdoutV4.wp_ret_step (retVals := [.int .w64 0#64]) rfl ?_
  have hrec := reclaim_slot16 (ab 0) stdoutStructPtr
  refine Entails.trans ?_ (bupd_mono (by
    refine sepConj_mono (pure_sepConj_intro_left hab_lt Entails.rfl)
      (pure_sepConj_intro_left rfl Entails.rfl)))
  refine Entails.trans ?_ (bupd_frame_r _ _)
  refine Entails.trans ?_ (sepConj_mono_left _ hrec)
  dsimp only [ptsToU64]; sep_perm

end VerifiedLibraries.RustStd
