/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V4.Upper
public import VerifiedLibraries.RustStd.Proofs.CcTable
public import VerifiedLibraries.RustStd.Proofs.Io.StdoutLockBase
public import VerifiedLibraries.RustStd.Proofs.Io.StdoutAdapterV4
import VerifiedLibraries.RustStd.Proofs.Io.StdoutV4Helpers

/-!
# V4 `wpFnTerm` Proofs for `Adapter<StdoutLock>` Atoms (`Io.StdoutAdapterWpV4`)

Proves erased-mode V4 `wpFnTerm` contracts for all three V4-certified atoms in `StdoutAdapterV4`:
- `adapterWriteStr_l2`
- `adapterWriteChar_l2`
- `adapterWriteFmt_l2`
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open ProofLib.V4 ProofLib.Arm64.V4 VerifiedLibraries.MuslRust

private theorem split_uninit32_12_4_16 (s : BitVec 64) :
    ptsToUninit s 32 =
      (ptsToUninit s 12 ∗ ptsToUninit (s + 12#64) 4 ∗ ptsToUninit (s + 16#64) 16) := by
  have h1 : ptsToUninit s 32 = (ptsToUninit s 12 ∗ ptsToUninit (s + 12#64) 20) :=
    ptsToUninit_add (addr := s) (m := 12) (n := 20) (by decide)
  have h2 : ptsToUninit (s + 12#64) 20 = (ptsToUninit (s + 12#64) 4 ∗ ptsToUninit (s + 16#64) 16) := by
    have h := ptsToUninit_add (addr := s + 12#64) (m := 4) (n := 16) (by decide)
    rwa [show (s + 12#64) + 4#64 = s + 16#64 by rw [BitVec.add_assoc]; rfl] at h
  rw [h1, h2]

private theorem split_leBytes32_zero_1_3 (p : BitVec 64) :
    ptsTo p .full (leBytes32 0#32) =
      (ptsTo p .full [0#8] ∗ ptsTo (p + 1#64) .full [0#8, 0#8, 0#8]) := by
  have h := ptsTo_append (addr := p) (dq := .full) (bs1 := [0#8]) (bs2 := [0#8, 0#8, 0#8]) (by decide)
  have hz : leBytes32 0#32 = [0#8] ++ [0#8, 0#8, 0#8] := by decide
  rw [hz]; exact h

private theorem reclaim_char32 (s : BitVec 64) (b : BitVec 8) :
    (ptsToUninit s 12 ∗ ptsTo (s + 12#64) .full [b] ∗
      ptsTo (s + 12#64 + 1#64) .full [0#8, 0#8, 0#8] ∗ ptsToUninit (s + 16#64) 16) ⊢
    |==> ptsToUninit s 32 := by
  have h4 : (ptsTo (s + 12#64) .full [b] ∗ ptsTo (s + 12#64 + 1#64) .full [0#8, 0#8, 0#8]) ⊢
      |==> ptsToUninit (s + 12#64) 4 := by
    have hm := (ptsTo_append (addr := s + 12#64) (dq := .full) (bs1 := [b]) (bs2 := [0#8, 0#8, 0#8]) (by simp)).symm
    refine Entails.trans (Entails.of_eq hm) ?_
    exact ptsTo_uninit_of_full (s + 12#64) ([b] ++ [0#8, 0#8, 0#8])
  rw [split_uninit32_12_4_16 s]
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsTo (s + 12#64) .full [b] ∗ ptsTo (s + 12#64 + 1#64) .full [0#8, 0#8, 0#8]) ∗
      (ptsToUninit s 12 ∗ ptsToUninit (s + 16#64) 16)) ?_
  refine Entails.trans (sepConj_mono_left _ h4) ?_
  refine Entails.trans (bupd_frame_r _ _) ?_
  exact bupd_mono (by sep_perm)

public theorem adapterWriteStr_wp {onExit : ProcessOutcome → Prop}
    (adapterPtr : BitVec 64) (adq : Dfrac) (lockPtr : BitVec 64) (ldq : Dfrac)
    (reentrantPtr cap bufPtr strPtr : BitVec 64) (dq : Dfrac)
    (bs bufBytes outBytes : List (BitVec 8))
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {waSpec : V4CallSpec SepProp}
    (hWa : envCtx.calls 0 (ccId_gpr 3 1) waSpec)
    (hWaPre :
      (⌜lockPtr.toNat % 8 = 0 ∧ reentrantPtr.toNat % 8 = 0 ∧
        reentrantPtr.toNat + 56 ≤ 2 ^ 64 ∧ bufPtr.toNat + cap.toNat ≤ 2 ^ 64 ∧
        strPtr.toNat + bs.length ≤ 2 ^ 64 ∧ cap.toNat < syscallErrThreshold.toNat ∧
        bufBytes.length + bs.length < cap.toNat⌝ ∗
        ptsToU64 lockPtr ldq reentrantPtr ∗ ptsTo strPtr dq bs ∗
        stdoutRefCellWriter reentrantPtr cap bufPtr bufBytes ∗ stdoutStream outBytes) ⊢
      waSpec.pre [.int .w64 lockPtr, .int .w64 strPtr, .int .w64 (BitVec.ofNat 64 bs.length)])
    (hWaPost : ∀ rets,
      waSpec.post [.int .w64 lockPtr, .int .w64 strPtr, .int .w64 (BitVec.ofNat 64 bs.length)] rets ⊢
      let res := Pure.lineWriterStep outBytes bufBytes bs
      ⌜rets = [.int .w64 0#64]⌝ ∗
        ptsToU64 lockPtr ldq reentrantPtr ∗ ptsTo strPtr dq bs ∗
        stdoutRefCellWriter reentrantPtr cap bufPtr res.2 ∗ stdoutStream res.1) :
    ((⌜adapterPtr.toNat % 8 = 0 ∧ lockPtr.toNat % 8 = 0 ∧ reentrantPtr.toNat % 8 = 0 ∧
      reentrantPtr.toNat + 56 ≤ 2 ^ 64 ∧ bufPtr.toNat + cap.toNat ≤ 2 ^ 64 ∧
      strPtr.toNat + bs.length ≤ 2 ^ 64 ∧ cap.toNat < syscallErrThreshold.toNat ∧
      bufBytes.length + bs.length < cap.toNat⌝ ∗
      ptsToU64 adapterPtr adq lockPtr ∗ ptsToU64 lockPtr ldq reentrantPtr ∗
      ptsTo strPtr dq bs ∗ stdoutRefCellWriter reentrantPtr cap bufPtr bufBytes ∗
      stdoutStream outBytes) ∗
      allocaRes adapterWriteStr_l2.allocas ab) ⊢
    wpFnTerm arm64V4Arch .erased envCtx cfg adapterWriteStr_l2 ab
      (fun rets => |==> (allocaRes adapterWriteStr_l2.allocas ab ∗
        let res := Pure.lineWriterStep outBytes bufBytes bs
        ⌜rets = [.int .w64 0#64]⌝ ∗
        ptsToU64 adapterPtr adq lockPtr ∗ ptsToU64 lockPtr ldq reentrantPtr ∗
        ptsTo strPtr dq bs ∗ stdoutRefCellWriter reentrantPtr cap bufPtr res.2 ∗
        stdoutStream res.1))
      (fun _ => ⌜False⌝) (fun out _ => onExit out)
      [.int .w64 adapterPtr, .int .w64 strPtr, .int .w64 (BitVec.ofNat 64 bs.length)] := by
  dsimp only [allocaRes, allocaResAux, adapterWriteStr_l2]
  rw [sepConj_emp, sepConj_assoc]
  apply pure_sepConj_elim_left
  rintro ⟨_, hlock_al, hr_al, hr_bnd, hbuf_bnd, hstr_bnd, hcap_err, hfit⟩
  -- Block 0: load lockPtr from adapterPtr, call stdoutLockWriteAll, test ret == 0 → true → Block 2
  apply StdoutV4.wpFnTerm_unfold_blk rfl
  dsimp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
  apply StdoutV4.wp_pure_allocaAddr (res := ab 0 + 16#64) rfl
  apply StdoutV4.wp_pure_const
  apply StdoutV4.wp_pure_or_zero_l rfl rfl
  refine StdoutV4.wp_load_step (addr := adapterPtr) (dq := adq) (bs := leBytes64 lockPtr)
    (F := ptsToU64 lockPtr ldq reentrantPtr ∗ ptsTo strPtr dq bs ∗
      stdoutRefCellWriter reentrantPtr cap bufPtr bufBytes ∗ stdoutStream outBytes ∗
      (⌜(ab 0).toNat + 16 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 16))
    rfl (by simp) (StdoutV4.decodeLE_w64_leBytes64 lockPtr) (by dsimp only [ptsToU64]; sep_perm) ?_
  refine StdoutV4.wp_call_step (spec := waSpec)
    (argVals := [.int .w64 lockPtr, .int .w64 strPtr, .int .w64 (BitVec.ofNat 64 bs.length)])
    (F := ptsTo adapterPtr adq (leBytes64 lockPtr) ∗
      (⌜(ab 0).toNat + 16 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 16))
    rfl hWa
    (Entails.trans (by
        refine StdoutV4.sepConj_pure_intro_l
          ⟨hlock_al, hr_al, hr_bnd, hbuf_bnd, hstr_bnd, hcap_err, hfit⟩ ?_
        sep_perm)
      (sepConj_mono_left _ hWaPre))
    (fun rets0 => ?_)
  refine Entails.trans (sepConj_mono_left _ (hWaPost rets0)) ?_
  apply StdoutV4.sepConj_pure_elim_l; intro hrets0; subst hrets0
  apply StdoutV4.wp_pure_const
  apply StdoutV4.wp_pure_or_zero_l rfl rfl
  apply StdoutV4.wp_pure_const
  refine StdoutV4.wp_pure_cmp rfl rfl (res := true) (by decide) ?_
  refine StdoutV4.wp_condBr_true_step rfl rfl ?_
  -- Block 2: select 0#32 when 0#64 == 0#64 → ret [0#64]
  apply StdoutV4.wpBlockTerm_unfold_blk rfl
  dsimp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
  apply StdoutV4.wp_pure_const
  refine StdoutV4.wp_pure_cmp rfl rfl (res := true) (by decide) ?_
  apply StdoutV4.wp_pure_const
  apply StdoutV4.wp_pure_const
  refine StdoutV4.wp_pure_select_true rfl rfl rfl ?_
  apply StdoutV4.wp_pure_zext rfl
  refine StdoutV4.wp_ret_step (retVals := [.int .w64 0#64])
    (by simp [ProofLib.V4.envGetList, ProofLib.V4.envGet]) ?_
  refine Entails.trans ?_ (bupd_intro _)
  dsimp only [ptsToU64]
  refine Entails.trans (by sep_perm : _ ⊢
    (⌜(ab 0).toNat + 16 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 16) ∗
    (ptsTo adapterPtr adq (leBytes64 lockPtr) ∗ ptsTo lockPtr ldq (leBytes64 reentrantPtr) ∗
      ptsTo strPtr dq bs ∗ stdoutRefCellWriter reentrantPtr cap bufPtr (Pure.lineWriterStep outBytes bufBytes bs).2 ∗
      stdoutStream (Pure.lineWriterStep outBytes bufBytes bs).1)) ?_
  refine sepConj_mono Entails.rfl (pure_sepConj_intro_left rfl Entails.rfl)

public theorem adapterWriteChar_wp {onExit : ProcessOutcome → Prop}
    (adapterPtr : BitVec 64) (adq : Dfrac) (lockPtr : BitVec 64) (ldq : Dfrac)
    (reentrantPtr cap bufPtr : BitVec 64) (cVal : BitVec 64) (c : BitVec 32)
    (bufBytes outBytes : List (BitVec 8))
    (hc_eq : cVal.truncate 32 = c) (hc_ascii : c.toNat < 0x80)
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {waSpec : BitVec 64 → V4CallSpec SepProp}
    (hWa : ∀ scratchPtr, envCtx.calls 0 (ccId_gpr 3 1) (waSpec scratchPtr))
    (hWaPre : ∀ scratchPtr,
      (⌜lockPtr.toNat % 8 = 0 ∧ reentrantPtr.toNat % 8 = 0 ∧
        reentrantPtr.toNat + 56 ≤ 2 ^ 64 ∧ bufPtr.toNat + cap.toNat ≤ 2 ^ 64 ∧
        scratchPtr.toNat + 1 ≤ 2 ^ 64 ∧ cap.toNat < syscallErrThreshold.toNat ∧
        bufBytes.length + 1 < cap.toNat⌝ ∗
        ptsToU64 lockPtr ldq reentrantPtr ∗ ptsTo scratchPtr .full [c.truncate 8] ∗
        stdoutRefCellWriter reentrantPtr cap bufPtr bufBytes ∗ stdoutStream outBytes) ⊢
      (waSpec scratchPtr).pre [.int .w64 lockPtr, .int .w64 scratchPtr, .int .w64 1#64])
    (hWaPost : ∀ scratchPtr rets,
      (waSpec scratchPtr).post [.int .w64 lockPtr, .int .w64 scratchPtr, .int .w64 1#64] rets ⊢
      let res := Pure.lineWriterStep outBytes bufBytes [c.truncate 8]
      ⌜rets = [.int .w64 0#64]⌝ ∗
        ptsToU64 lockPtr ldq reentrantPtr ∗ ptsTo scratchPtr .full [c.truncate 8] ∗
        stdoutRefCellWriter reentrantPtr cap bufPtr res.2 ∗ stdoutStream res.1) :
    ((⌜adapterPtr.toNat % 8 = 0 ∧ lockPtr.toNat % 8 = 0 ∧ reentrantPtr.toNat % 8 = 0 ∧
      reentrantPtr.toNat + 56 ≤ 2 ^ 64 ∧ bufPtr.toNat + cap.toNat ≤ 2 ^ 64 ∧
      cap.toNat < syscallErrThreshold.toNat ∧ bufBytes.length + 1 < cap.toNat⌝ ∗
      ptsToU64 adapterPtr adq lockPtr ∗ ptsToU64 lockPtr ldq reentrantPtr ∗
      stdoutRefCellWriter reentrantPtr cap bufPtr bufBytes ∗ stdoutStream outBytes) ∗
      allocaRes adapterWriteChar_l2.allocas ab) ⊢
    wpFnTerm arm64V4Arch .erased envCtx cfg adapterWriteChar_l2 ab
      (fun rets => |==> (allocaRes adapterWriteChar_l2.allocas ab ∗
        let res := Pure.lineWriterStep outBytes bufBytes (Pure.encodeUtf8Char c)
        ⌜rets = [.int .w64 0#64]⌝ ∗
        ptsToU64 adapterPtr adq lockPtr ∗ ptsToU64 lockPtr ldq reentrantPtr ∗
        stdoutRefCellWriter reentrantPtr cap bufPtr res.2 ∗ stdoutStream res.1))
      (fun _ => ⌜False⌝) (fun out _ => onExit out)
      [.int .w64 adapterPtr, .int .w64 cVal] := by
  dsimp only [allocaRes, allocaResAux, adapterWriteChar_l2]
  rw [sepConj_emp, sepConj_assoc]
  apply pure_sepConj_elim_left
  rintro ⟨_, hlock_al, hr_al, hr_bnd, hbuf_bnd, hcap_err, hfit⟩
  refine Entails.trans (by sep_perm : _ ⊢ ⌜(ab 0).toNat + 32 ≤ 2 ^ 64⌝ ∗
    (ptsToUninit (ab 0) 32 ∗ ptsToU64 adapterPtr adq lockPtr ∗
      ptsToU64 lockPtr ldq reentrantPtr ∗
      stdoutRefCellWriter reentrantPtr cap bufPtr bufBytes ∗ stdoutStream outBytes)) ?_
  apply pure_sepConj_elim_left; intro hab_lt
  have hscr_bnd : (ab 0 + 12#64).toNat + 1 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, show (12#64 : BitVec 64).toNat = 12 from rfl,
      Nat.mod_eq_of_lt (by omega)]; omega
  have htrunc8 : cVal.truncate 8 = c.truncate 8 := by
    rw [← hc_eq]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth]
    omega
  have hutf8 : Pure.encodeUtf8Char c = [c.truncate 8] := by
    unfold Pure.encodeUtf8Char
    simp [hc_ascii]
  -- Block 0: test uge(c, 0x80) = false, store 0#32 at ab 0 + 12 → Block 1
  apply StdoutV4.wpFnTerm_unfold_blk rfl
  dsimp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
  apply StdoutV4.wp_pure_const
  apply StdoutV4.wp_pure_or_zero_l rfl rfl
  apply StdoutV4.wp_pure_trunc rfl
  apply StdoutV4.wp_pure_const
  refine StdoutV4.wp_pure_cmp rfl rfl (res := false)
    (by
      change decide ((0x80#32 : BitVec 32).toNat ≤ (BitVec.truncate 32 cVal).toNat) = false
      rw [hc_eq]; exact decide_eq_false (by change ¬ (0x80 ≤ c.toNat); omega)) ?_
  apply StdoutV4.wp_pure_allocaAddr (res := ab 0 + 12#64) rfl
  apply StdoutV4.wp_pure_const
  refine StdoutV4.wp_store_uninit_step (addr := ab 0 + 12#64) (newBs := leBytes32 0#32)
    (F := ptsToUninit (ab 0) 12 ∗ ptsToUninit (ab 0 + 16#64) 16 ∗
      ptsToU64 adapterPtr adq lockPtr ∗ ptsToU64 lockPtr ldq reentrantPtr ∗
      stdoutRefCellWriter reentrantPtr cap bufPtr bufBytes ∗ stdoutStream outBytes)
    rfl rfl (by rw [split_uninit32_12_4_16 (ab 0)]; sep_perm) ?_
  refine StdoutV4.wp_condBr_false_step rfl rfl ?_
  -- Block 1: store c.truncate 8 at ab 0 + 12, load lockPtr, call stdoutLockWriteAll → Block 2 → Block 4
  apply StdoutV4.wpBlockTerm_unfold_blk rfl
  dsimp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
  apply StdoutV4.wp_pure_allocaAddr (res := ab 0 + 12#64) rfl
  apply StdoutV4.wp_pure_trunc rfl
  refine StdoutV4.wp_store_full_step (addr := ab 0 + 12#64) (oldBs := [0#8]) (newBs := [c.truncate 8])
    (F := ptsTo (ab 0 + 12#64 + 1#64) .full [0#8, 0#8, 0#8] ∗
      ptsToUninit (ab 0) 12 ∗ ptsToUninit (ab 0 + 16#64) 16 ∗
      ptsToU64 adapterPtr adq lockPtr ∗ ptsToU64 lockPtr ldq reentrantPtr ∗
      stdoutRefCellWriter reentrantPtr cap bufPtr bufBytes ∗ stdoutStream outBytes)
    rfl rfl (by simp [ProofLib.V4.envGet, StdoutV4.encodeLE_w8, htrunc8])
    (by rw [split_leBytes32_zero_1_3 (ab 0 + 12#64)]; sep_perm) ?_
  apply StdoutV4.wp_pure_const
  apply StdoutV4.wp_pure_const
  refine StdoutV4.wp_load_step (addr := adapterPtr) (dq := adq) (bs := leBytes64 lockPtr)
    (F := ptsTo (ab 0 + 12#64) .full [c.truncate 8] ∗
      ptsTo (ab 0 + 12#64 + 1#64) .full [0#8, 0#8, 0#8] ∗
      ptsToUninit (ab 0) 12 ∗ ptsToUninit (ab 0 + 16#64) 16 ∗
      ptsToU64 lockPtr ldq reentrantPtr ∗
      stdoutRefCellWriter reentrantPtr cap bufPtr bufBytes ∗ stdoutStream outBytes)
    rfl (by simp) (StdoutV4.decodeLE_w64_leBytes64 lockPtr) (by dsimp only [ptsToU64]; sep_perm) ?_
  apply StdoutV4.wp_pure_allocaAddr (res := ab 0 + 12#64) rfl
  refine StdoutV4.wp_call_step (spec := waSpec (ab 0 + 12#64))
    (argVals := [.int .w64 lockPtr, .int .w64 (ab 0 + 12#64), .int .w64 1#64])
    (F := ptsTo adapterPtr adq (leBytes64 lockPtr) ∗
      ptsTo (ab 0 + 12#64 + 1#64) .full [0#8, 0#8, 0#8] ∗
      ptsToUninit (ab 0) 12 ∗ ptsToUninit (ab 0 + 16#64) 16)
    rfl (hWa (ab 0 + 12#64))
    (Entails.trans (by
        refine StdoutV4.sepConj_pure_intro_l
          ⟨hlock_al, hr_al, hr_bnd, hbuf_bnd, hscr_bnd, hcap_err, hfit⟩ ?_
        sep_perm)
      (sepConj_mono_left _ (hWaPre (ab 0 + 12#64))))
    (fun rets0 => ?_)
  refine Entails.trans (sepConj_mono_left _ (hWaPost (ab 0 + 12#64) rets0)) ?_
  apply StdoutV4.sepConj_pure_elim_l; intro hrets0; subst hrets0
  apply StdoutV4.wp_pure_const
  apply StdoutV4.wp_pure_or_zero_l rfl rfl
  apply StdoutV4.wp_pure_const
  refine StdoutV4.wp_pure_cmp rfl rfl (res := false) (by decide) ?_
  refine StdoutV4.wp_condBr_false_step rfl rfl ?_
  -- Block 2 → Block 4 → ret [0#64]
  apply StdoutV4.wpBlockTerm_unfold_blk rfl
  dsimp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
  refine StdoutV4.wp_br_step rfl ?_
  apply StdoutV4.wpBlockTerm_unfold_blk rfl
  dsimp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
  apply StdoutV4.wp_pure_const
  refine StdoutV4.wp_pure_cmp rfl rfl (res := true) (by decide) ?_
  apply StdoutV4.wp_pure_const
  apply StdoutV4.wp_pure_const
  refine StdoutV4.wp_pure_select_true rfl rfl rfl ?_
  apply StdoutV4.wp_pure_zext rfl
  refine StdoutV4.wp_ret_step (retVals := [.int .w64 0#64])
    (by simp [ProofLib.V4.envGetList, ProofLib.V4.envGet]) ?_
  have hrec := reclaim_char32 (ab 0) (c.truncate 8)
  rw [hutf8]
  refine Entails.trans ?_ (bupd_mono (by
    refine sepConj_mono (pure_sepConj_intro_left hab_lt Entails.rfl)
      (pure_sepConj_intro_left rfl Entails.rfl)))
  refine Entails.trans ?_ (bupd_frame_r _ _)
  refine Entails.trans ?_ (sepConj_mono_left _ hrec)
  dsimp only [ptsToU64]; sep_perm

public theorem adapterWriteFmt_wp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (adapterPtr templatePtr argsPtr : BitVec 64) (P Q : SepProp) (expectedRet : BitVec 32)
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {fmtSpec : V4CallSpec SepProp}
    (hSymVt : envCtx.symAddr 1 = pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_54AtomId)
    (hFmt : envCtx.calls 0 (ccId_gpr 4 1) fmtSpec)
    (hFmtPre : P ⊢ fmtSpec.pre
      [.int .w64 adapterPtr,
       .int .w64 (pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_54AtomId),
       .int .w64 templatePtr, .int .w64 argsPtr])
    (hFmtPost : ∀ rets,
      fmtSpec.post
        [.int .w64 adapterPtr,
         .int .w64 (pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_54AtomId),
         .int .w64 templatePtr, .int .w64 argsPtr] rets ⊢
      ∃ₛ r : BitVec 64, ⌜rets = [.int .w64 r] ∧ r.truncate 32 = expectedRet⌝ ∗ Q) :
    P ⊢
    wpFnTerm arm64V4Arch .erased envCtx cfg adapterWriteFmt_l2 ab
      (fun _ => ⌜False⌝)
      (fun rets => |==> (∃ₛ r : BitVec 64, ⌜rets = [.int .w64 r] ∧ r.truncate 32 = expectedRet⌝ ∗ Q))
      (fun out _ => onExit out)
      [.int .w64 adapterPtr, .int .w64 templatePtr, .int .w64 argsPtr] := by
  apply StdoutV4.wpFnTerm_unfold_blk rfl
  dsimp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
  apply StdoutV4.wp_pure_const
  apply StdoutV4.wp_pure_or_zero_l rfl rfl
  apply StdoutV4.wp_pure_const
  apply StdoutV4.wp_pure_or_zero_l rfl rfl
  apply StdoutV4.wp_pure_symAddr
    (res := pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_54AtomId) (by simp [hSymVt])
  refine StdoutV4.wp_tailCall_step (spec := fmtSpec)
    (argVals := [.int .w64 adapterPtr,
      .int .w64 (pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_54AtomId),
      .int .w64 templatePtr, .int .w64 argsPtr])
    (F := emp) rfl hFmt
    (Entails.trans hFmtPre (by rw [sepConj_emp]; exact Entails.rfl))
    (fun rets => by
      rw [sepConj_emp]
      exact Entails.trans (hFmtPost rets) (bupd_intro _))

end VerifiedLibraries.RustStd
