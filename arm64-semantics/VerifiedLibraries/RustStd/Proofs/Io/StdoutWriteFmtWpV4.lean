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
public import VerifiedLibraries.RustStd.Proofs.Io.StdoutWriteFmtV4
import VerifiedLibraries.RustStd.Proofs.Io.StdoutV4Helpers

/-!
# V4 WP Proofs for `print_to_buffer_if_capture_used` & `<&Stdout as Write>::write_fmt`
(`VerifiedLibraries.RustStd.Proofs.Io.StdoutWriteFmtWpV4`)

Proves `wpFnTerm` contracts over `printToBufferIfCaptureUsed_l2` and `stdoutWriteFmt_l2`
from `StdoutWriteFmtV4`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open ProofLib.V4 ProofLib.Arm64.V4

private theorem bv64_page_add_lo12 (a : BitVec 64) :
    (a &&& 0xfffffffffffff000#64) + (a &&& 0x0000000000000fff#64) = a := by
  have hmask : ∀ i : Fin 64, (0xfffffffffffff000#64 : BitVec 64).getLsbD i.val = decide (12 ≤ i.val) := by
    decide
  have hhi_eq : a &&& 0xfffffffffffff000#64 = (a >>> 12) <<< 12 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
      hmask ⟨i, hi⟩, hi, decide_true, Bool.true_and]
    by_cases h12 : 12 ≤ i
    · have hsub : 12 + (i - 12) = i := by omega
      have hlt : ¬ i < 12 := by omega
      simp [h12, hlt, hsub]
    · have hlt : i < 12 := by omega
      simp [h12, hlt]
  have hhi : (a &&& 0xfffffffffffff000#64).toNat = (a.toNat / 4096) * 4096 := by
    rw [hhi_eq, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight]
    have ha := a.isLt
    rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
    exact Nat.mod_eq_of_lt (by omega)
  have hlo : (a &&& 0x0000000000000fff#64).toNat = a.toNat % 4096 := by
    rw [BitVec.toNat_and, show (0x0000000000000fff#64 : BitVec 64).toNat = 2 ^ 12 - 1 from rfl]
    exact Nat.and_two_pow_sub_one_eq_mod a.toNat 12
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, hhi, hlo]
  have ha := a.isLt
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

private theorem writeFmt_ab0_slots {ab : AllocaId → BitVec 64}
    (hLayout : FrameChunksAbLayout 128 stdoutWriteFmtChunks ab) :
    (ab 0).toNat % 8 = 0 ∧
    (ab 0 + 8#64).toNat % 8 = 0 ∧
    (ab 0 + 16#64).toNat % 8 = 0 ∧
    (ab 0 + 24#64).toNat % 8 = 0 ∧
    (ab 0 + 8#64) + 8#64 = ab 0 + 16#64 ∧
    (ab 0 + 16#64) + 8#64 = ab 0 + 24#64 := by
  rcases hLayout with ⟨sp0, hsp0_al, rfl⟩
  have h128 : ProofLib.V4.L1.intToBv64 (-128) = BitVec.ofNat 64 (2 ^ 64 - 128) := by decide
  change (sp0 + ProofLib.V4.L1.intToBv64 (-128)).toNat % 8 = 0 ∧
    (sp0 + ProofLib.V4.L1.intToBv64 (-128) + 8#64).toNat % 8 = 0 ∧
    (sp0 + ProofLib.V4.L1.intToBv64 (-128) + 16#64).toNat % 8 = 0 ∧
    (sp0 + ProofLib.V4.L1.intToBv64 (-128) + 24#64).toNat % 8 = 0 ∧
    (sp0 + ProofLib.V4.L1.intToBv64 (-128) + 8#64) + 8#64 = sp0 + ProofLib.V4.L1.intToBv64 (-128) + 16#64 ∧
    (sp0 + ProofLib.V4.L1.intToBv64 (-128) + 16#64) + 8#64 = sp0 + ProofLib.V4.L1.intToBv64 (-128) + 24#64
  rw [h128]
  have h0 : (sp0 + BitVec.ofNat 64 (2 ^ 64 - 128)).toNat % 8 = 0 := by
    rw [BitVec.toNat_add, show (BitVec.ofNat 64 (2 ^ 64 - 128)).toNat = 2 ^ 64 - 128 by decide]; omega
  have h8 : (sp0 + BitVec.ofNat 64 (2 ^ 64 - 128) + 8#64).toNat % 8 = 0 := by
    rw [BitVec.add_assoc, BitVec.toNat_add,
      show (BitVec.ofNat 64 (2 ^ 64 - 128) + 8#64).toNat = 2 ^ 64 - 120 by decide]; omega
  have h16 : (sp0 + BitVec.ofNat 64 (2 ^ 64 - 128) + 16#64).toNat % 8 = 0 := by
    rw [BitVec.add_assoc, BitVec.toNat_add,
      show (BitVec.ofNat 64 (2 ^ 64 - 128) + 16#64).toNat = 2 ^ 64 - 112 by decide]; omega
  have h24 : (sp0 + BitVec.ofNat 64 (2 ^ 64 - 128) + 24#64).toNat % 8 = 0 := by
    rw [BitVec.add_assoc, BitVec.toNat_add,
      show (BitVec.ofNat 64 (2 ^ 64 - 128) + 24#64).toNat = 2 ^ 64 - 104 by decide]; omega
  refine ⟨h0, h8, h16, h24, ?_, ?_⟩ <;> simp only [BitVec.add_assoc] <;> rfl

private theorem split_uninit48 (base : BitVec 64) :
    ptsToUninit base 48 =
      (ptsToUninit base 8 ∗ ptsToUninit (base + 8#64) 8 ∗ ptsToUninit (base + 16#64) 8 ∗
        ptsToUninit (base + 24#64) 8 ∗ ptsToUninit (base + 32#64) 16) := by
  have h1 : ptsToUninit base 48 = (ptsToUninit base 8 ∗ ptsToUninit (base + 8#64) 40) := by
    rw [show (48 : Nat) = 8 + 40 from rfl, ptsToUninit_add (by decide)]
  have h2 : ptsToUninit (base + 8#64) 40 =
      (ptsToUninit (base + 8#64) 8 ∗ ptsToUninit (base + 16#64) 32) := by
    rw [show (40 : Nat) = 8 + 32 from rfl, ptsToUninit_add (by decide), BitVec.add_assoc]; rfl
  have h3 : ptsToUninit (base + 16#64) 32 =
      (ptsToUninit (base + 16#64) 8 ∗ ptsToUninit (base + 24#64) 24) := by
    rw [show (32 : Nat) = 8 + 24 from rfl, ptsToUninit_add (by decide), BitVec.add_assoc]; rfl
  have h4 : ptsToUninit (base + 24#64) 24 =
      (ptsToUninit (base + 24#64) 8 ∗ ptsToUninit (base + 32#64) 16) := by
    rw [show (24 : Nat) = 8 + 16 from rfl, ptsToUninit_add (by decide), BitVec.add_assoc]; rfl
  rw [h1, h2, h3, h4]

private theorem reclaim_uninit48 (base v1 v2 v3 : BitVec 64) :
    (ptsToUninit base 8 ∗ ptsToU64 (base + 8#64) .full v1 ∗
      ptsToU64 (base + 16#64) .full v2 ∗ ptsToU64 (base + 24#64) .full v3 ∗
      ptsToUninit (base + 32#64) 16) ⊢ |==> ptsToUninit base 48 := by
  have hu1 : ptsToU64 (base + 8#64) .full v1 ⊢ |==> ptsToUninit (base + 8#64) 8 := by
    simpa [ptsToU64, length_leBytes64] using ptsTo_uninit_of_full (base + 8#64) (leBytes64 v1)
  have hu2 : ptsToU64 (base + 16#64) .full v2 ⊢ |==> ptsToUninit (base + 16#64) 8 := by
    simpa [ptsToU64, length_leBytes64] using ptsTo_uninit_of_full (base + 16#64) (leBytes64 v2)
  have hu3 : ptsToU64 (base + 24#64) .full v3 ⊢ |==> ptsToUninit (base + 24#64) 8 := by
    simpa [ptsToU64, length_leBytes64] using ptsTo_uninit_of_full (base + 24#64) (leBytes64 v3)
  rw [split_uninit48 base]
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono hu1 (sepConj_mono hu2 (sepConj_mono_left _ hu3)))) ?_
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (bupd_frame_r _ _)))) ?_
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (bupd_sepConj _ _))) ?_
  refine Entails.trans (sepConj_mono_right _ (bupd_sepConj _ _)) ?_
  exact bupd_frame_l _ _

/-! ## 1. `print_to_buffer_if_capture_used` (`OUTPUT_CAPTURE_USED = 0#8`) -/

public theorem printToBufferIfCaptureUsed_wp {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (dqCap : Dfrac)
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    (hData : envCtx.symAddr 0 =
      pl.atomAddr rNvNtNtCsiKaSbYLw9fL_3std2io5stdio19OUTPUT_CAPTURE_USED_0AtomId) :
    (ptsToU8 (pl.atomAddr rNvNtNtCsiKaSbYLw9fL_3std2io5stdio19OUTPUT_CAPTURE_USED_0AtomId) dqCap 0#8 ∗
      allocaRes printToBufferIfCaptureUsed_l2.allocas ab) ⊢
    wpFnTerm arm64V4Arch .erased envCtx cfg printToBufferIfCaptureUsed_l2 ab
      (fun rets => |==> (allocaRes printToBufferIfCaptureUsed_l2.allocas ab ∗
        ⌜rets = [.int .w64 0#64]⌝ ∗
        ptsToU8 (pl.atomAddr rNvNtNtCsiKaSbYLw9fL_3std2io5stdio19OUTPUT_CAPTURE_USED_0AtomId) dqCap 0#8))
      (fun _ => ⌜False⌝) (fun out _ => onExit out) [] := by
  let capAddr := pl.atomAddr rNvNtNtCsiKaSbYLw9fL_3std2io5stdio19OUTPUT_CAPTURE_USED_0AtomId
  dsimp only [allocaRes, allocaResAux, printToBufferIfCaptureUsed_l2]
  rw [sepConj_emp]
  apply StdoutV4.wpFnTerm_unfold_blk rfl
  dsimp only [List.reverse_nil]
  apply StdoutV4.wp_pure_symAddr (res := capAddr) (by rw [hData, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero])
  apply StdoutV4.wp_pure_const
  refine StdoutV4.wp_pure_bin rfl rfl (res := capAddr &&& 0xfffffffffffff000#64) rfl ?_
  apply StdoutV4.wp_pure_symAddr (res := capAddr) (by rw [hData, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero])
  apply StdoutV4.wp_pure_const
  refine StdoutV4.wp_pure_bin rfl rfl (res := capAddr &&& 0x0000000000000fff#64) rfl ?_
  refine StdoutV4.wp_pure_bin rfl rfl (res := capAddr) (by simp [evalBinOp, bv64_page_add_lo12]) ?_
  refine StdoutV4.wp_load_step (addr := capAddr) (dq := dqCap) (bs := [0#8]) (v := .int .w8 0#8) (F := emp)
    rfl (by simp) (StdoutV4.decodeLE_w8_singleton 0#8) (by dsimp only [ptsToU8]; rw [sepConj_emp]; exact Entails.rfl) ?_
  refine StdoutV4.wp_pure_zext rfl ?_
  apply StdoutV4.wp_pure_const
  refine StdoutV4.wp_pure_cmp rfl rfl (res := true) (by decide) ?_
  refine StdoutV4.wp_condBr_true_step rfl rfl ?_
  -- Block 2: return 0#64
  apply StdoutV4.wpBlockTerm_unfold_blk rfl
  dsimp only [List.reverse_nil]
  apply StdoutV4.wp_pure_const
  refine StdoutV4.wp_ret_step (retVals := [.int .w64 0#64]) rfl ?_
  refine Entails.trans ?_ (bupd_intro _)
  rw [emp_sepConj, emp_sepConj]
  exact pure_sepConj_intro_left rfl Entails.rfl

/-! ## 2. `<&Stdout as Write>::write_fmt` -/

public theorem stdoutWriteFmt_wp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (selfRefPtr stdoutStructPtr templatePtr argsPtr tp tlsOff tid : BitVec 64)
    (dqRef dqStd dqTid dqLse : Dfrac) (lseFlag : BitVec 8)
    (fmtPre fmtPost : SepProp)
    {envCtx : Arm64EnvCtx} {ab : AllocaId → BitVec 64}
    (hLayout : FrameChunksAbLayout 128 stdoutWriteFmtChunks ab)
    (hTls : envCtx.symAddr 0 = tlsOff)
    (hVtab : envCtx.symAddr 1 = pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_54AtomId)
    {casSpec swpSpec : V4CallSpec SepProp}
    {fwSpec : BitVec 64 → BitVec 64 → V4CallSpec SepProp}
    (hCas : envCtx.calls 2 ccId_outlineAtomic3 casSpec)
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
    (hFw : ∀ adapterPtr lockPtr, adapterPtr = lockPtr + 8#64 →
      adapterPtr.toNat % 8 = 0 → lockPtr.toNat % 8 = 0 →
      envCtx.calls 3 (ccId_gpr 4 1) (fwSpec adapterPtr lockPtr))
    (hFwPre : ∀ adapterPtr lockPtr, adapterPtr = lockPtr + 8#64 →
      adapterPtr.toNat % 8 = 0 → lockPtr.toNat % 8 = 0 →
      (ptsToU64 lockPtr .full (stdoutGlobalAddr pl) ∗
        ptsToU64 adapterPtr .full lockPtr ∗
        ptsToU64 (adapterPtr + 8#64) .full 0#64 ∗ fmtPre) ⊢
      (fwSpec adapterPtr lockPtr).pre
        [.int .w64 adapterPtr,
         .int .w64 (pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_54AtomId),
         .int .w64 templatePtr, .int .w64 argsPtr])
    (hFwPost : ∀ adapterPtr lockPtr rets, adapterPtr = lockPtr + 8#64 →
      adapterPtr.toNat % 8 = 0 → lockPtr.toNat % 8 = 0 →
      (fwSpec adapterPtr lockPtr).post
        [.int .w64 adapterPtr,
         .int .w64 (pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_54AtomId),
         .int .w64 templatePtr, .int .w64 argsPtr] rets ⊢
      (∃ₛ r0 : BitVec 64, ⌜rets = [.int .w64 r0] ∧ r0.truncate 32 = 0#32⌝) ∗
        ptsToU64 lockPtr .full (stdoutGlobalAddr pl) ∗
        ptsToU64 adapterPtr .full lockPtr ∗
        ptsToU64 (adapterPtr + 8#64) .full 0#64 ∗ fmtPost)
    (hSwp : envCtx.calls 4 ccId_outlineAtomic2 swpSpec)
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
        (tp + tlsOff).toNat % 8 = 0 ∧ (stdoutGlobalAddr pl).toNat % 8 = 0 ∧
        (stdoutGlobalAddr pl).toNat + 64 ≤ 2 ^ 64⌝ ∗
      ptsToU64 selfRefPtr dqRef stdoutStructPtr ∗
      ptsToU64 stdoutStructPtr dqStd (stdoutGlobalAddr pl) ∗
      ptsToU64 (tp + tlsOff) dqTid tid ∗
      ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
      ptsToU64 (stdoutGlobalAddr pl) .full 0#64 ∗
      ptsToU32 (stdoutGlobalAddr pl + 8#64) .full 0#32 ∗
      ptsToU32 (stdoutGlobalAddr pl + 12#64) .full 0#32 ∗ fmtPre) ∗
      allocaRes stdoutWriteFmt_l2.allocas ab) ⊢
    wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } stdoutWriteFmt_l2 ab
      (fun rets => |==> (allocaRes stdoutWriteFmt_l2.allocas ab ∗
        ⌜rets = [.int .w64 0#64]⌝ ∗
        ptsToU64 selfRefPtr dqRef stdoutStructPtr ∗
        ptsToU64 stdoutStructPtr dqStd (stdoutGlobalAddr pl) ∗
        ptsToU64 (tp + tlsOff) dqTid tid ∗
        ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
        ptsToU64 (stdoutGlobalAddr pl) .full 0#64 ∗
        ptsToU32 (stdoutGlobalAddr pl + 8#64) .full 0#32 ∗
        ptsToU32 (stdoutGlobalAddr pl + 12#64) .full 0#32 ∗ fmtPost))
      (fun _ => ⌜False⌝) (fun out _ => onExit out)
      [.int .w64 selfRefPtr, .int .w64 templatePtr, .int .w64 argsPtr] := by
  let S := stdoutGlobalAddr pl
  let vtabAddr := pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_54AtomId
  dsimp only [allocaRes, allocaResAux, stdoutWriteFmt_l2]
  rw [sepConj_emp, sepConj_assoc]
  apply pure_sepConj_elim_left
  rintro ⟨_, _, htid_ne0, _, hS_al, hS_bnd⟩
  refine Entails.trans (by sep_perm : _ ⊢ ⌜(ab 0).toNat + 48 ≤ 2 ^ 64⌝ ∗
    (ptsToUninit (ab 0) 48 ∗
      ptsToU64 selfRefPtr dqRef stdoutStructPtr ∗ ptsToU64 stdoutStructPtr dqStd S ∗
      ptsToU64 (tp + tlsOff) dqTid tid ∗
      ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
      ptsToU64 S .full 0#64 ∗ ptsToU32 (S + 8#64) .full 0#32 ∗
      ptsToU32 (S + 12#64) .full 0#32 ∗ fmtPre)) ?_
  apply pure_sepConj_elim_left; intro hab_lt
  obtain ⟨_, hlk_al, had_al, _, hlk8_eq, had8_eq⟩ := writeFmt_ab0_slots hLayout
  have hS8_al : (S + 8#64).toNat % 4 = 0 := by
    have hlt : S.toNat + 8 < 2 ^ 64 := by dsimp only [S]; omega
    have hal : S.toNat % 8 = 0 := hS_al
    rw [BitVec.toNat_add, show (8#64 : BitVec 64).toNat = 8 from rfl,
      Nat.mod_eq_of_lt hlt]; omega
  -- Block 0: load selfRef, stdoutStruct, TLS tid, branch tid == 0 (false → blk 1)
  apply StdoutV4.wpFnTerm_unfold_blk rfl
  dsimp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
  refine StdoutV4.wp_load_step (addr := selfRefPtr) (dq := dqRef) (bs := leBytes64 stdoutStructPtr)
    (v := .int .w64 stdoutStructPtr)
    (F := ptsToUninit (ab 0) 48 ∗ ptsToU64 stdoutStructPtr dqStd S ∗
      ptsToU64 (tp + tlsOff) dqTid tid ∗
      ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
      ptsToU64 S .full 0#64 ∗ ptsToU32 (S + 8#64) .full 0#32 ∗
      ptsToU32 (S + 12#64) .full 0#32 ∗ fmtPre)
    rfl (by simp [leBytes64]) (StdoutV4.decodeLE_w64_leBytes64 stdoutStructPtr)
    (by dsimp only [ptsToU64]; sep_perm) ?_
  apply StdoutV4.wp_pure_const
  refine StdoutV4.wp_pure_bin rfl rfl (res := argsPtr) (by simp [evalBinOp]) ?_
  apply StdoutV4.wp_pure_const
  refine StdoutV4.wp_pure_bin rfl rfl (res := templatePtr) (by simp [evalBinOp]) ?_
  refine StdoutV4.wp_load_step (addr := stdoutStructPtr) (dq := dqStd) (bs := leBytes64 S)
    (v := .int .w64 S)
    (F := ptsToU64 selfRefPtr dqRef stdoutStructPtr ∗ ptsToUninit (ab 0) 48 ∗
      ptsToU64 (tp + tlsOff) dqTid tid ∗
      ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
      ptsToU64 S .full 0#64 ∗ ptsToU32 (S + 8#64) .full 0#32 ∗
      ptsToU32 (S + 12#64) .full 0#32 ∗ fmtPre)
    rfl (by simp [leBytes64]) (StdoutV4.decodeLE_w64_leBytes64 S)
    (by dsimp only [ptsToU64]; sep_perm) ?_
  apply StdoutV4.wp_pure_symAddr (res := tlsOff)
    (by rw [hTls, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero])
  apply StdoutV4.wp_pure_tlsBase
  refine StdoutV4.wp_pure_bin rfl rfl (res := tp + tlsOff) rfl ?_
  refine StdoutV4.wp_load_step (addr := tp + tlsOff) (dq := dqTid) (bs := leBytes64 tid)
    (v := .int .w64 tid)
    (F := ptsToU64 stdoutStructPtr dqStd S ∗ ptsToU64 selfRefPtr dqRef stdoutStructPtr ∗
      ptsToUninit (ab 0) 48 ∗
      ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
      ptsToU64 S .full 0#64 ∗ ptsToU32 (S + 8#64) .full 0#32 ∗
      ptsToU32 (S + 12#64) .full 0#32 ∗ fmtPre)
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
      ptsToU64 selfRefPtr dqRef stdoutStructPtr ∗ ptsToUninit (ab 0) 48 ∗
      ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
      ptsToU32 (S + 8#64) .full 0#32 ∗ ptsToU32 (S + 12#64) .full 0#32 ∗ fmtPre)
    rfl (by simp [leBytes64]) (StdoutV4.decodeLE_w64_leBytes64 0#64)
    (by dsimp only [ptsToU64]; sep_perm) ?_
  refine StdoutV4.wp_pure_cmp rfl rfl (res := true)
    (by simp [evalCmpPred, htid_ne0]) ?_
  refine StdoutV4.wp_condBr_true_step rfl rfl ?_
  -- Block 4: CAS4(0, 1, S + 8) → returns 0#64, branch != 0 (false → blk 5)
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
      ptsToUninit (ab 0) 48 ∗ ptsToU32 (S + 12#64) .full 0#32 ∗ fmtPre)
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
  -- Block 5: store owner=tid, count=1, init stack slots [ab 0+8..32), call core::fmt::write, check err==0
  apply StdoutV4.wpBlockTerm_unfold_blk rfl
  dsimp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
  refine StdoutV4.wp_store_full_step (addr := S) (oldBs := leBytes64 0#64) (newBs := leBytes64 tid)
    (F := ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
      ptsToU32 (S + 8#64) .full 1#32 ∗ ptsToU64 (tp + tlsOff) dqTid tid ∗
      ptsToU64 stdoutStructPtr dqStd S ∗ ptsToU64 selfRefPtr dqRef stdoutStructPtr ∗
      ptsToUninit (ab 0) 48 ∗ ptsToU32 (S + 12#64) .full 0#32 ∗ fmtPre)
    rfl (by simp [leBytes64]) rfl (by dsimp only [ptsToU64]; sep_perm) ?_
  apply StdoutV4.wp_pure_const
  refine StdoutV4.wp_pure_bin rfl rfl (res := S + 12#64) rfl ?_
  refine StdoutV4.wp_pure_trunc rfl ?_
  refine StdoutV4.wp_store_full_step (addr := S + 12#64) (oldBs := leBytes32 0#32) (newBs := leBytes32 1#32)
    (F := ptsToU64 S .full tid ∗
      ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
      ptsToU32 (S + 8#64) .full 1#32 ∗ ptsToU64 (tp + tlsOff) dqTid tid ∗
      ptsToU64 stdoutStructPtr dqStd S ∗ ptsToU64 selfRefPtr dqRef stdoutStructPtr ∗
      ptsToUninit (ab 0) 48 ∗ fmtPre)
    rfl (by simp [leBytes32]) rfl (by dsimp only [ptsToU32, ptsToU64]; sep_perm) ?_
  apply StdoutV4.wp_pure_allocaAddr (res := ab 0 + 8#64) rfl
  apply StdoutV4.wp_pure_allocaAddr (res := ab 0 + 24#64) rfl
  apply StdoutV4.wp_pure_const
  refine StdoutV4.wp_store_uninit_step (addr := ab 0 + 24#64) (newBs := leBytes64 0#64)
    (F := ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 8 ∗ ptsToUninit (ab 0 + 16#64) 8 ∗
      ptsToUninit (ab 0 + 32#64) 16 ∗ ptsToU32 (S + 12#64) .full 1#32 ∗
      ptsToU64 S .full tid ∗ ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
      ptsToU32 (S + 8#64) .full 1#32 ∗ ptsToU64 (tp + tlsOff) dqTid tid ∗
      ptsToU64 stdoutStructPtr dqStd S ∗ ptsToU64 selfRefPtr dqRef stdoutStructPtr ∗ fmtPre)
    rfl rfl (by rw [split_uninit48 (ab 0)]; dsimp only [ptsToU32]; sep_perm) ?_
  apply StdoutV4.wp_pure_allocaAddr (res := ab 0 + 8#64) rfl
  refine StdoutV4.wp_store_uninit_step (addr := ab 0 + 8#64) (newBs := leBytes64 S)
    (F := ptsToU64 (ab 0 + 24#64) .full 0#64 ∗ ptsToUninit (ab 0) 8 ∗
      ptsToUninit (ab 0 + 16#64) 8 ∗ ptsToUninit (ab 0 + 32#64) 16 ∗
      ptsToU32 (S + 12#64) .full 1#32 ∗ ptsToU64 S .full tid ∗
      ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
      ptsToU32 (S + 8#64) .full 1#32 ∗ ptsToU64 (tp + tlsOff) dqTid tid ∗
      ptsToU64 stdoutStructPtr dqStd S ∗ ptsToU64 selfRefPtr dqRef stdoutStructPtr ∗ fmtPre)
    rfl rfl (by dsimp only [ptsToU64]; sep_perm) ?_
  apply StdoutV4.wp_pure_const
  refine StdoutV4.wp_pure_bin rfl rfl (res := ab 0 + 16#64) (by simp [evalBinOp, hlk8_eq]) ?_
  refine StdoutV4.wp_store_uninit_step (addr := ab 0 + 16#64) (newBs := leBytes64 (ab 0 + 8#64))
    (F := ptsToU64 (ab 0 + 8#64) .full S ∗ ptsToU64 (ab 0 + 24#64) .full 0#64 ∗
      ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 32#64) 16 ∗
      ptsToU32 (S + 12#64) .full 1#32 ∗ ptsToU64 S .full tid ∗
      ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
      ptsToU32 (S + 8#64) .full 1#32 ∗ ptsToU64 (tp + tlsOff) dqTid tid ∗
      ptsToU64 stdoutStructPtr dqStd S ∗ ptsToU64 selfRefPtr dqRef stdoutStructPtr ∗ fmtPre)
    rfl rfl (by dsimp only [ptsToU64]; sep_perm) ?_
  apply StdoutV4.wp_pure_symAddr (res := vtabAddr)
    (by rw [hVtab, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero])
  apply StdoutV4.wp_pure_allocaAddr (res := ab 0 + 16#64) rfl
  apply StdoutV4.wp_pure_const
  refine StdoutV4.wp_pure_bin rfl rfl (res := templatePtr) (by simp [evalBinOp]) ?_
  apply StdoutV4.wp_pure_const
  refine StdoutV4.wp_pure_bin rfl rfl (res := argsPtr) (by simp [evalBinOp]) ?_
  refine StdoutV4.wp_call_step (spec := fwSpec (ab 0 + 16#64) (ab 0 + 8#64))
    (argVals := [.int .w64 (ab 0 + 16#64), .int .w64 vtabAddr, .int .w64 templatePtr, .int .w64 argsPtr])
    (F := ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 32#64) 16 ∗
      ptsToU32 (S + 12#64) .full 1#32 ∗ ptsToU64 S .full tid ∗
      ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
      ptsToU32 (S + 8#64) .full 1#32 ∗ ptsToU64 (tp + tlsOff) dqTid tid ∗
      ptsToU64 stdoutStructPtr dqStd S ∗ ptsToU64 selfRefPtr dqRef stdoutStructPtr)
    rfl (hFw (ab 0 + 16#64) (ab 0 + 8#64) (by simp only [BitVec.add_assoc]; rfl) had_al hlk_al)
    (Entails.trans (by rw [had8_eq]; dsimp only [ptsToU64]; sep_perm)
      (sepConj_mono_left _ (hFwPre (ab 0 + 16#64) (ab 0 + 8#64) (by simp only [BitVec.add_assoc]; rfl) had_al hlk_al)))
    (fun retsFw => ?_)
  refine Entails.trans (sepConj_mono_left _ (hFwPost (ab 0 + 16#64) (ab 0 + 8#64) retsFw (by simp only [BitVec.add_assoc]; rfl) had_al hlk_al)) ?_
  refine Entails.trans (by simp only [sepConj_assoc, sepExists_sepConj_left]; exact Entails.rfl) ?_
  apply sepExists_elim; intro r0
  apply pure_sepConj_elim_left; rintro ⟨hretsFw, hr0_tr⟩; subst hretsFw
  apply StdoutV4.wp_pure_allocaAddr (res := ab 0 + 24#64) rfl
  refine StdoutV4.wp_load_step (addr := ab 0 + 24#64) (dq := .full) (bs := leBytes64 0#64)
    (v := .int .w64 0#64)
    (F := ptsToU64 (ab 0 + 8#64) .full S ∗ ptsToU64 (ab 0 + 16#64) .full (ab 0 + 8#64) ∗
      fmtPost ∗ ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 32#64) 16 ∗
      ptsToU32 (S + 12#64) .full 1#32 ∗ ptsToU64 S .full tid ∗
      ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
      ptsToU32 (S + 8#64) .full 1#32 ∗ ptsToU64 (tp + tlsOff) dqTid tid ∗
      ptsToU64 stdoutStructPtr dqStd S ∗ ptsToU64 selfRefPtr dqRef stdoutStructPtr)
    rfl (by simp [leBytes64]) (StdoutV4.decodeLE_w64_leBytes64 0#64)
    (by rw [had8_eq]; dsimp only [ptsToU64]; sep_perm) ?_
  refine StdoutV4.wp_pure_trunc rfl ?_
  apply StdoutV4.wp_pure_const
  refine StdoutV4.wp_pure_cmp rfl rfl (res := true) (by simp [evalCmpPred, hr0_tr]) ?_
  refine StdoutV4.wp_condBr_true_step rfl rfl ?_
  -- Block 7: check err == 0 (true → blk 9)
  apply StdoutV4.wpBlockTerm_unfold_blk rfl
  dsimp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
  apply StdoutV4.wp_pure_const
  refine StdoutV4.wp_pure_cmp rfl rfl (res := true) (by decide) ?_
  refine StdoutV4.wp_condBr_true_step rfl rfl ?_
  -- Block 9: reload S from [ab 0 + 8], decrement count 1 → 0, branch != 0 (false → blk 10)
  apply StdoutV4.wpBlockTerm_unfold_blk rfl
  dsimp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
  apply StdoutV4.wp_pure_allocaAddr (res := ab 0 + 8#64) rfl
  refine StdoutV4.wp_load_step (addr := ab 0 + 8#64) (dq := .full) (bs := leBytes64 S)
    (v := .int .w64 S)
    (F := ptsToU64 (ab 0 + 24#64) .full 0#64 ∗ ptsToU64 (ab 0 + 16#64) .full (ab 0 + 8#64) ∗
      fmtPost ∗ ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 32#64) 16 ∗
      ptsToU32 (S + 12#64) .full 1#32 ∗ ptsToU64 S .full tid ∗
      ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
      ptsToU32 (S + 8#64) .full 1#32 ∗ ptsToU64 (tp + tlsOff) dqTid tid ∗
      ptsToU64 stdoutStructPtr dqStd S ∗ ptsToU64 selfRefPtr dqRef stdoutStructPtr)
    rfl (by simp [leBytes64]) (StdoutV4.decodeLE_w64_leBytes64 S)
    (by dsimp only [ptsToU64]; sep_perm) ?_
  apply StdoutV4.wp_pure_const
  refine StdoutV4.wp_pure_bin rfl rfl (res := S + 12#64) rfl ?_
  refine StdoutV4.wp_load_step (addr := S + 12#64) (dq := .full) (bs := leBytes32 1#32)
    (v := .int .w32 1#32)
    (F := ptsToU64 (ab 0 + 8#64) .full S ∗ ptsToU64 (ab 0 + 24#64) .full 0#64 ∗
      ptsToU64 (ab 0 + 16#64) .full (ab 0 + 8#64) ∗ fmtPost ∗
      ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 32#64) 16 ∗ ptsToU64 S .full tid ∗
      ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
      ptsToU32 (S + 8#64) .full 1#32 ∗ ptsToU64 (tp + tlsOff) dqTid tid ∗
      ptsToU64 stdoutStructPtr dqStd S ∗ ptsToU64 selfRefPtr dqRef stdoutStructPtr)
    rfl (by simp [leBytes32]) (StdoutV4.decodeLE_w32_leBytes32 1#32)
    (by dsimp only [ptsToU32, ptsToU64]; sep_perm) ?_
  apply StdoutV4.wp_pure_const
  refine StdoutV4.wp_pure_bin rfl rfl (res := 0#32) (by decide) ?_
  apply StdoutV4.wp_pure_const
  refine StdoutV4.wp_pure_bin rfl rfl (res := S + 12#64) rfl ?_
  refine StdoutV4.wp_store_full_step (addr := S + 12#64) (oldBs := leBytes32 1#32) (newBs := leBytes32 0#32)
    (F := ptsToU64 (ab 0 + 8#64) .full S ∗ ptsToU64 (ab 0 + 24#64) .full 0#64 ∗
      ptsToU64 (ab 0 + 16#64) .full (ab 0 + 8#64) ∗ fmtPost ∗
      ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 32#64) 16 ∗ ptsToU64 S .full tid ∗
      ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
      ptsToU32 (S + 8#64) .full 1#32 ∗ ptsToU64 (tp + tlsOff) dqTid tid ∗
      ptsToU64 stdoutStructPtr dqStd S ∗ ptsToU64 selfRefPtr dqRef stdoutStructPtr)
    rfl (by simp [leBytes32]) rfl (by sep_perm) ?_
  refine StdoutV4.wp_pure_cmp rfl rfl (res := false) (by decide) ?_
  refine StdoutV4.wp_condBr_false_step rfl rfl ?_
  -- Block 10: clear owner=0, SWP4(0, S+8) → returns 1#64, branch == 2 (false → blk 11)
  apply StdoutV4.wpBlockTerm_unfold_blk rfl
  dsimp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
  apply StdoutV4.wp_pure_const
  refine StdoutV4.wp_pure_bin rfl rfl (res := S + 8#64) rfl ?_
  apply StdoutV4.wp_pure_const; apply StdoutV4.wp_pure_const
  apply StdoutV4.wp_pure_const; apply StdoutV4.wp_pure_const
  apply StdoutV4.wp_pure_const
  refine StdoutV4.wp_store_full_step (addr := S) (oldBs := leBytes64 tid) (newBs := leBytes64 0#64)
    (F := ptsToU32 (S + 12#64) .full 0#32 ∗ ptsToU64 (ab 0 + 8#64) .full S ∗
      ptsToU64 (ab 0 + 24#64) .full 0#64 ∗ ptsToU64 (ab 0 + 16#64) .full (ab 0 + 8#64) ∗
      fmtPost ∗ ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 32#64) 16 ∗
      ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
      ptsToU32 (S + 8#64) .full 1#32 ∗ ptsToU64 (tp + tlsOff) dqTid tid ∗
      ptsToU64 stdoutStructPtr dqStd S ∗ ptsToU64 selfRefPtr dqRef stdoutStructPtr)
    rfl (by simp [leBytes64]) rfl (by dsimp only [ptsToU32, ptsToU64]; sep_perm) ?_
  refine StdoutV4.wp_call_step (spec := swpSpec)
    (argVals := [.int .w64 0#64, .int .w64 (S + 8#64)])
    (F := ptsToU64 S .full 0#64 ∗ ptsToU32 (S + 12#64) .full 0#32 ∗
      ptsToU64 (ab 0 + 8#64) .full S ∗ ptsToU64 (ab 0 + 24#64) .full 0#64 ∗
      ptsToU64 (ab 0 + 16#64) .full (ab 0 + 8#64) ∗ fmtPost ∗
      ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 32#64) 16 ∗
      ptsToU64 (tp + tlsOff) dqTid tid ∗ ptsToU64 stdoutStructPtr dqStd S ∗
      ptsToU64 selfRefPtr dqRef stdoutStructPtr)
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
  refine StdoutV4.wp_pure_cmp rfl rfl (res := false) (by decide) ?_
  refine StdoutV4.wp_condBr_false_step rfl rfl ?_
  -- Block 11: return 0#64 and reclaim 48-byte alloca
  apply StdoutV4.wpBlockTerm_unfold_blk rfl
  dsimp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
  apply StdoutV4.wp_pure_const
  refine StdoutV4.wp_pure_bin rfl rfl (res := 0#64) (by decide) ?_
  refine StdoutV4.wp_ret_step (retVals := [.int .w64 0#64]) rfl ?_
  have hrec := reclaim_uninit48 (ab 0) S (ab 0 + 8#64) 0#64
  refine Entails.trans ?_ (bupd_mono (by
    refine sepConj_mono (pure_sepConj_intro_left hab_lt Entails.rfl)
      (pure_sepConj_intro_left rfl Entails.rfl)))
  refine Entails.trans ?_ (bupd_frame_r _ _)
  refine Entails.trans ?_ (sepConj_mono_left _ hrec)
  sep_perm

end VerifiedLibraries.RustStd
