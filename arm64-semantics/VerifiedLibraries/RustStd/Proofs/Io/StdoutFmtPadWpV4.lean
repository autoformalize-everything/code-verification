/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V4.Upper
public import VerifiedLibraries.RustStd.Proofs.CcTable
public import VerifiedLibraries.RustStd.Proofs.Fmt.FmtWrite
public import VerifiedLibraries.RustStd.Proofs.Io.StdoutFmtPadV4
import VerifiedLibraries.RustStd.Proofs.Io.StdoutV4Helpers

/-!
# V4 `wpFnTerm` Proof for `Formatter::pad_integral` (`Io.StdoutFmtPadWpV4`)

Proves the erased-mode V4 `wpFnTerm` contract for `padIntegral_l2`, covering the non-negative,
unpadded, no-sign-plus, no-alternate fast path targeting `Adapter<StdoutLock>`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open ProofLib.V4 ProofLib.Arm64.V4

private theorem flags_and_21_trunc32 {flags : BitVec 32}
    (h21 : flags &&& 0x200000#32 = 0#32) :
    (flags.zeroExtend 64 &&& 0x200000#64).truncate 32 = 0#32 := by
  have htr : (flags.zeroExtend 64 &&& 0x200000#64).truncate 32 = flags &&& 0x200000#32 := by
    rw [BitVec.zeroExtend_eq_setWidth, BitVec.truncate_eq_setWidth]
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
  rw [htr, h21]

private theorem flags_and_23_zero {flags : BitVec 32}
    (h23 : flags &&& 0x800000#32 = 0#32) :
    flags.zeroExtend 64 &&& 0x800000#64 = 0#64 := by
  have hbit : flags.getLsbD 23 = false := by
    have h := congrArg (fun bv : BitVec 32 => bv.getLsbD 23) h23
    simpa using h
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  by_cases h23i : i = 23
  · subst h23i; simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, BitVec.zeroExtend_eq_setWidth,
      BitVec.getLsbD_setWidth, show (23 : Nat) < 64 by decide, decide_true, Bool.true_and, hbit,
      Bool.false_and]
  · simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
    have hconst : (0x800000#64 : BitVec 64).getLsbD i = false := by
      rw [BitVec.getLsbD, BitVec.toNat_ofNat]
      change Nat.testBit 8388608 i = false
      rw [show (8388608 : Nat) = 2 ^ 23 by decide, Nat.testBit_two_pow]
      exact decide_eq_false (Ne.symm h23i)
    rw [hconst, Bool.and_false]

private theorem split_formatterBytes_fields (fmtPtr dataPtr vtabPtr : BitVec 64)
    (dq : Dfrac) (flags : BitVec 32) (width prec : BitVec 16) :
    ptsTo fmtPtr dq (formatterBytes dataPtr vtabPtr flags width prec) =
      (ptsTo fmtPtr dq (leBytes64 dataPtr) ∗
       ptsTo (fmtPtr + 8#64) dq (leBytes64 vtabPtr) ∗
       ptsTo (fmtPtr + 16#64) dq (leBytes32 flags) ∗
       ptsTo (fmtPtr + 20#64) dq (leBytes16 width) ∗
       ptsTo (fmtPtr + 22#64) dq (leBytes16 prec)) := by
  unfold formatterBytes
  rw [ptsTo_append (by simp), ptsTo_append (by simp),
      ptsTo_append (by simp), ptsTo_append (by simp)]
  simp only [length_leBytes64, length_leBytes32, length_leBytes16, BitVec.add_assoc]
  rw [show (8#64 : BitVec 64) + 8#64 = 16#64 from rfl,
      show (8#64 : BitVec 64) + (8#64 + 4#64) = 20#64 from rfl,
      show (8#64 : BitVec 64) + (8#64 + (4#64 + 2#64)) = 22#64 from rfl]

public theorem padIntegral_stdout_wp {onExit : ProcessOutcome → Prop}
    (fmtPtr adapterPtr vtabPtr writeStrFn : BitVec 64) (fdq : Dfrac)
    (flags : BitVec 32) (prec : BitVec 16)
    (x1 x2 digitsPtr digitsLen : BitVec 64)
    (P_in P_out : SepProp)
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {wpSpec wsSpec : V4CallSpec SepProp}
    (hx1 : x1.truncate 32 = 1#32)
    (hf21 : flags &&& 0x200000#32 = 0#32)
    (hf23 : flags &&& 0x800000#32 = 0#32)
    (hWpCall : envCtx.calls 0 (ccId_gpr 5 1) wpSpec)
    (hWpPre : emp ⊢ wpSpec.pre
      [.int .w64 adapterPtr, .int .w64 vtabPtr,
       .int .w64 0xffffffff#64, .int .w64 0#64, .int .w64 0#64])
    (hWpPost : ∀ rets,
      wpSpec.post
        [.int .w64 adapterPtr, .int .w64 vtabPtr,
         .int .w64 0xffffffff#64, .int .w64 0#64, .int .w64 0#64] rets ⊢
      ⌜rets = [.int .w64 0#64]⌝)
    (hWsCall : envCtx.callsInd writeStrFn (ccId_gpr 3 1) wsSpec)
    (hWsPre : P_in ⊢ wsSpec.pre [.int .w64 adapterPtr, .int .w64 digitsPtr, .int .w64 digitsLen])
    (hWsPost : ∀ rets,
      wsSpec.post [.int .w64 adapterPtr, .int .w64 digitsPtr, .int .w64 digitsLen] rets ⊢
      ⌜rets = [.int .w64 0#64]⌝ ∗ P_out) :
    (ptsTo (vtabPtr + 24#64) .discarded (leBytes64 writeStrFn) ∗
      ptsTo fmtPtr fdq (formatterBytes adapterPtr vtabPtr flags 0#16 prec) ∗
      P_in) ⊢
    wpFnTerm arm64V4Arch .erased envCtx cfg stdoutFmtPadIntegral_l2 ab
      (fun _ => ⌜False⌝)
      (fun rets => |==> (
        ⌜rets = [.int .w64 0#64]⌝ ∗
        ptsTo fmtPtr fdq (formatterBytes adapterPtr vtabPtr flags 0#16 prec) ∗
        P_out))
      (fun out _ => onExit out)
      [.int .w64 fmtPtr, .int .w64 x1, .int .w64 x2, .int .w64 0#64,
       .int .w64 digitsPtr, .int .w64 digitsLen] := by
  refine Entails.trans (by
    rw [split_formatterBytes_fields fmtPtr adapterPtr vtabPtr fdq flags 0#16 prec]
    exact Entails.rfl) ?_
  -- Block 0: load flags at fmtPtr+16, evaluate sign/minWidth, bit 23 clear → Block 1
  apply StdoutV4.wpFnTerm_unfold_blk rfl
  dsimp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
  apply StdoutV4.wp_pure_const
  apply StdoutV4.wp_pure_add rfl rfl
  refine StdoutV4.wp_load_step (addr := fmtPtr + 16#64) (dq := fdq) (bs := leBytes32 flags)
    (F := ptsTo (vtabPtr + 24#64) .discarded (leBytes64 writeStrFn) ∗
      ptsTo fmtPtr fdq (leBytes64 adapterPtr) ∗
      ptsTo (fmtPtr + 8#64) fdq (leBytes64 vtabPtr) ∗
      ptsTo (fmtPtr + 20#64) fdq (leBytes16 0#16) ∗
      ptsTo (fmtPtr + 22#64) fdq (leBytes16 prec) ∗
      P_in)
    rfl (by simp) (StdoutV4.decodeLE_w32_leBytes32 flags) (by sep_perm) ?_
  apply StdoutV4.wp_pure_zext rfl
  apply StdoutV4.wp_pure_const
  apply StdoutV4.wp_pure_const
  apply StdoutV4.wp_pure_or_zero_l rfl rfl
  apply StdoutV4.wp_pure_const
  apply StdoutV4.wp_pure_or_zero_l rfl rfl
  apply StdoutV4.wp_pure_const
  apply StdoutV4.wp_pure_or_zero_l rfl rfl
  apply StdoutV4.wp_pure_const
  apply StdoutV4.wp_pure_or_zero_l rfl rfl
  apply StdoutV4.wp_pure_const
  apply StdoutV4.wp_pure_and rfl rfl
  apply StdoutV4.wp_pure_const
  refine StdoutV4.wp_pure_bin rfl rfl (res := flags.zeroExtend 64 >>> 0x15#64) rfl ?_
  apply StdoutV4.wp_pure_const
  apply StdoutV4.wp_pure_and rfl rfl
  apply StdoutV4.wp_pure_trunc rfl
  apply StdoutV4.wp_pure_const
  apply StdoutV4.wp_pure_const
  refine StdoutV4.wp_pure_cmp rfl rfl (res := false)
    (by simp [ProofLib.V4.evalCmpPred, flags_and_21_trunc32 hf21]) ?_
  apply StdoutV4.wp_pure_const
  refine StdoutV4.wp_pure_select_false rfl rfl rfl ?_
  apply StdoutV4.wp_pure_trunc rfl
  apply StdoutV4.wp_pure_const
  refine StdoutV4.wp_pure_cmp rfl rfl (res := true)
    (by simp [ProofLib.V4.evalCmpPred, hx1]) ?_
  apply StdoutV4.wp_pure_const
  refine StdoutV4.wp_pure_select_true rfl rfl rfl ?_
  refine StdoutV4.wp_pure_cmp rfl rfl (res := true)
    (by simp [ProofLib.V4.evalCmpPred, hx1]) ?_
  refine StdoutV4.wp_pure_select_true rfl rfl rfl ?_
  apply StdoutV4.wp_pure_zext rfl
  apply StdoutV4.wp_pure_add rfl rfl
  apply StdoutV4.wp_pure_const
  apply StdoutV4.wp_pure_and rfl rfl
  apply StdoutV4.wp_pure_const
  refine StdoutV4.wp_pure_cmp rfl rfl (res := false)
    (by simp [ProofLib.V4.evalCmpPred, flags_and_23_zero hf23]) ?_
  refine StdoutV4.wp_condBr_false_step rfl rfl ?_
  -- Block 1: load width = 0#16 at fmtPtr+20, minWidth < 0 = false → Block 2
  apply StdoutV4.wpBlockTerm_unfold_blk rfl
  dsimp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
  apply StdoutV4.wp_pure_const
  apply StdoutV4.wp_pure_const
  apply StdoutV4.wp_pure_add rfl rfl
  refine StdoutV4.wp_load_step (addr := fmtPtr + 20#64) (dq := fdq) (bs := leBytes16 0#16)
    (F := ptsTo (fmtPtr + 16#64) fdq (leBytes32 flags) ∗
      ptsTo (vtabPtr + 24#64) .discarded (leBytes64 writeStrFn) ∗
      ptsTo fmtPtr fdq (leBytes64 adapterPtr) ∗
      ptsTo (fmtPtr + 8#64) fdq (leBytes64 vtabPtr) ∗
      ptsTo (fmtPtr + 22#64) fdq (leBytes16 prec) ∗
      P_in)
    rfl (by simp) (StdoutV4.decodeLE_w16_leBytes16 0#16) (by sep_perm) ?_
  apply StdoutV4.wp_pure_zext rfl
  refine StdoutV4.wp_pure_cmp rfl rfl (res := false)
    (by change decide (_ < (BitVec.zeroExtend 64 0#16).toNat) = false; simp) ?_
  refine StdoutV4.wp_condBr_false_step rfl rfl ?_
  -- Block 2: load adapterPtr & vtabPtr, call write_prefix → ret 0 → Block 3
  apply StdoutV4.wpBlockTerm_unfold_blk rfl
  dsimp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
  refine StdoutV4.wp_load_step (addr := fmtPtr) (dq := fdq) (bs := leBytes64 adapterPtr)
    (F := ptsTo (fmtPtr + 20#64) fdq (leBytes16 0#16) ∗
      ptsTo (fmtPtr + 16#64) fdq (leBytes32 flags) ∗
      ptsTo (vtabPtr + 24#64) .discarded (leBytes64 writeStrFn) ∗
      ptsTo (fmtPtr + 8#64) fdq (leBytes64 vtabPtr) ∗
      ptsTo (fmtPtr + 22#64) fdq (leBytes16 prec) ∗
      P_in)
    rfl (by simp) (StdoutV4.decodeLE_w64_leBytes64 adapterPtr) (by sep_perm) ?_
  apply StdoutV4.wp_pure_const
  apply StdoutV4.wp_pure_add rfl rfl
  refine StdoutV4.wp_load_step (addr := fmtPtr + 8#64) (dq := fdq) (bs := leBytes64 vtabPtr)
    (F := ptsTo fmtPtr fdq (leBytes64 adapterPtr) ∗
      ptsTo (fmtPtr + 20#64) fdq (leBytes16 0#16) ∗
      ptsTo (fmtPtr + 16#64) fdq (leBytes32 flags) ∗
      ptsTo (vtabPtr + 24#64) .discarded (leBytes64 writeStrFn) ∗
      ptsTo (fmtPtr + 22#64) fdq (leBytes16 prec) ∗
      P_in)
    rfl (by simp) (StdoutV4.decodeLE_w64_leBytes64 vtabPtr) (by sep_perm) ?_
  apply StdoutV4.wp_pure_const
  apply StdoutV4.wp_pure_trunc rfl
  apply StdoutV4.wp_pure_or_zero_l rfl rfl
  apply StdoutV4.wp_pure_zext rfl
  apply StdoutV4.wp_pure_const
  apply StdoutV4.wp_pure_or_zero_l rfl rfl
  apply StdoutV4.wp_pure_const
  apply StdoutV4.wp_pure_or_zero_l rfl rfl
  apply StdoutV4.wp_pure_const
  apply StdoutV4.wp_pure_or_zero_l rfl rfl
  apply StdoutV4.wp_pure_const
  apply StdoutV4.wp_pure_or_zero_l rfl rfl
  refine StdoutV4.wp_call_step (spec := wpSpec)
    (argVals := [.int .w64 adapterPtr, .int .w64 vtabPtr,
      .int .w64 0xffffffff#64, .int .w64 0#64, .int .w64 0#64])
    (F := ptsTo (fmtPtr + 8#64) fdq (leBytes64 vtabPtr) ∗
      ptsTo fmtPtr fdq (leBytes64 adapterPtr) ∗
      ptsTo (fmtPtr + 20#64) fdq (leBytes16 0#16) ∗
      ptsTo (fmtPtr + 16#64) fdq (leBytes32 flags) ∗
      ptsTo (vtabPtr + 24#64) .discarded (leBytes64 writeStrFn) ∗
      ptsTo (fmtPtr + 22#64) fdq (leBytes16 prec) ∗
      P_in)
    (by
      simp only [ProofLib.V4.envGetList, List.map, ProofLib.V4.envGet]
      rfl) hWpCall
    (Entails.trans (by rw [emp_sepConj]; sep_perm : _ ⊢ emp ∗ _) (sepConj_mono_left _ hWpPre))
    (fun rets0 => ?_)
  refine Entails.trans (sepConj_mono_left _ (hWpPost rets0)) ?_
  apply pure_sepConj_elim_left; intro hrets0; subst hrets0
  apply StdoutV4.wp_pure_const
  apply StdoutV4.wp_pure_and rfl rfl
  apply StdoutV4.wp_pure_const
  refine StdoutV4.wp_pure_cmp rfl rfl (res := false) (by decide) ?_
  refine StdoutV4.wp_condBr_false_step rfl rfl ?_
  -- Block 3: load writeStrFn from vtabPtr+24, tailCallInd writeStrFn [adapterPtr, digitsPtr, digitsLen]
  apply StdoutV4.wpBlockTerm_unfold_blk rfl
  dsimp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
  apply StdoutV4.wp_pure_const
  apply StdoutV4.wp_pure_add rfl rfl
  refine StdoutV4.wp_load_step (addr := vtabPtr + 24#64) (dq := .discarded) (bs := leBytes64 writeStrFn)
    (F := ptsTo (fmtPtr + 8#64) fdq (leBytes64 vtabPtr) ∗
      ptsTo fmtPtr fdq (leBytes64 adapterPtr) ∗
      ptsTo (fmtPtr + 20#64) fdq (leBytes16 0#16) ∗
      ptsTo (fmtPtr + 16#64) fdq (leBytes32 flags) ∗
      ptsTo (fmtPtr + 22#64) fdq (leBytes16 prec) ∗
      P_in)
    rfl (by simp) (StdoutV4.decodeLE_w64_leBytes64 writeStrFn) (by sep_perm) ?_
  apply StdoutV4.wp_pure_const
  apply StdoutV4.wp_pure_or_zero_l rfl rfl
  apply StdoutV4.wp_pure_const
  apply StdoutV4.wp_pure_or_zero_l rfl rfl
  apply StdoutV4.wp_pure_const
  apply StdoutV4.wp_pure_or_zero_l rfl rfl
  refine StdoutV4.wp_tailCallInd_step (fnPtr := writeStrFn) (spec := wsSpec)
    (argVals := [.int .w64 adapterPtr, .int .w64 digitsPtr, .int .w64 digitsLen])
    (F := ptsTo (vtabPtr + 24#64) .discarded (leBytes64 writeStrFn) ∗
      ptsTo (fmtPtr + 8#64) fdq (leBytes64 vtabPtr) ∗
      ptsTo fmtPtr fdq (leBytes64 adapterPtr) ∗
      ptsTo (fmtPtr + 20#64) fdq (leBytes16 0#16) ∗
      ptsTo (fmtPtr + 16#64) fdq (leBytes32 flags) ∗
      ptsTo (fmtPtr + 22#64) fdq (leBytes16 prec))
    rfl rfl hWsCall
    (Entails.trans (by sep_perm) (sepConj_mono_left _ hWsPre))
    (fun rets => by
      refine Entails.trans (sepConj_mono_left _ (hWsPost rets)) ?_
      apply StdoutV4.sepConj_pure_elim_l; intro hrets; subst hrets
      refine Entails.trans ?_ (bupd_intro _)
      refine pure_sepConj_intro_left rfl ?_
      rw [split_formatterBytes_fields fmtPtr adapterPtr vtabPtr fdq flags 0#16 prec]
      sep_cancel)

end VerifiedLibraries.RustStd
