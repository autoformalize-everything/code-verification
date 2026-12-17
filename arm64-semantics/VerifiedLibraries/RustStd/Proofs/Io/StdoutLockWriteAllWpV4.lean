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
public import VerifiedLibraries.RustStd.Proofs.Io.StdoutLockWriteAllV4
import VerifiedLibraries.RustStd.Proofs.Io.StdoutV4Helpers

/-!
# V4 `wpFnTerm` Proofs for `<StdoutLock as Write>::write_all` (`Io.StdoutLockWriteAllWpV4`)

Proves both erased-mode V4 `wpFnTerm` contracts over `lockWriteAll_l2`:
1. `lockWriteAll_bounded_wp` — bounded contract (`bufBytes.length + bs.length < cap.toNat`,
   matching `stdoutLockWriteAllSpec` in `StdoutLock.lean`).
2. `lockWriteAll_fromEmpty_wp` — unbounded-from-empty contract (`cap = 1024`, `bufBytes = []`,
   arbitrary `bs.length < syscallErrThreshold`, matching `stdoutLockWriteAllFromEmptySpec` in
   `StdoutBufBase.lean`).
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open ProofLib.V4 ProofLib.Arm64.V4 VerifiedLibraries.MuslRust

private theorem bv_ofNat_lt {n : Nat} (h : n < 2 ^ 64) :
    (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

private theorem uge_false_of_lt {a b : BitVec 64} (h : a.toNat < b.toNat) :
    evalCmpPred .uge .w64 a b = false := by
  change decide (b.toNat ≤ a.toNat) = false
  exact decide_eq_false (by omega)

private theorem uge_true_of_le {a b : BitVec 64} (h : b.toNat ≤ a.toNat) :
    evalCmpPred .uge .w64 a b = true := by
  change decide (b.toNat ≤ a.toNat) = true
  exact decide_eq_true h

private theorem ptsTo_buf_split_last (bufPtr : BitVec 64) (bufBytes : List (BitVec 8))
    (hpos : 0 < bufBytes.length) (hbnd : bufBytes.length ≤ 2 ^ 64) :
    ptsTo bufPtr .full bufBytes =
      (ptsTo bufPtr .full (bufBytes.take (bufBytes.length - 1)) ∗
        ptsTo (bufPtr + BitVec.ofNat 64 (bufBytes.length - 1)) .full
          [bufBytes[bufBytes.length - 1]' (by omega)]) := by
  have hsplit : bufBytes =
      bufBytes.take (bufBytes.length - 1) ++ [bufBytes[bufBytes.length - 1]' (by omega)] := by
    have hdrop : bufBytes.drop (bufBytes.length - 1) = [bufBytes[bufBytes.length - 1]' (by omega)] := by
      have hlen : (bufBytes.drop (bufBytes.length - 1)).length = 1 := by
        rw [List.length_drop]; omega
      cases hd : bufBytes.drop (bufBytes.length - 1) with
      | nil => simp [hd] at hlen
      | cons x xs =>
        simp [hd] at hlen
        subst hlen
        have hx : x = bufBytes[bufBytes.length - 1]' (by omega) := by
          have h0 : (bufBytes.drop (bufBytes.length - 1))[0]? = some x := by simp [hd]
          rw [List.getElem?_drop, Nat.add_zero, List.getElem?_eq_getElem (by omega)] at h0
          exact Option.some.inj h0.symm
        rw [hx]
    rw [← hdrop, List.take_append_drop]
  have hlen_t : (bufBytes.take (bufBytes.length - 1)).length = bufBytes.length - 1 := by
    rw [List.length_take]; omega
  conv => lhs; rw [hsplit]
  rw [ptsTo_append (by rw [hlen_t, List.length_singleton]; omega), hlen_t]

private theorem bufWriterStdoutBuf_append_memcpy (cap bufPtr : BitVec 64)
    (bufBytes addBytes : List (BitVec 8)) (hfit : bufBytes.length + addBytes.length ≤ cap.toNat) :
    bufWriterStdoutBuf cap bufPtr bufBytes =
      (ptsTo bufPtr .full bufBytes ∗
       ptsToUninit (bufPtr + BitVec.ofNat 64 bufBytes.length) addBytes.length ∗
       ptsToUninit (bufPtr + BitVec.ofNat 64 (bufBytes.length + addBytes.length))
         (cap.toNat - (bufBytes.length + addBytes.length))) := by
  dsimp only [bufWriterStdoutBuf]
  have hcap_lt : cap.toNat < 2 ^ 64 := cap.isLt
  have hsub : cap.toNat - bufBytes.length =
      addBytes.length + (cap.toNat - (bufBytes.length + addBytes.length)) := by omega
  rw [hsub, ptsToUninit_add (by omega), BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem bufWriterStdoutBuf_repack (cap bufPtr : BitVec 64)
    (bufBytes addBytes : List (BitVec 8)) (hfit : bufBytes.length + addBytes.length ≤ cap.toNat) :
    (ptsTo bufPtr .full bufBytes ∗
     ptsTo (bufPtr + BitVec.ofNat 64 bufBytes.length) .full addBytes ∗
     ptsToUninit (bufPtr + BitVec.ofNat 64 (bufBytes.length + addBytes.length))
       (cap.toNat - (bufBytes.length + addBytes.length))) =
    bufWriterStdoutBuf cap bufPtr (bufBytes ++ addBytes) := by
  dsimp only [bufWriterStdoutBuf]
  have hcap_lt : cap.toNat < 2 ^ 64 := cap.isLt
  rw [ptsTo_append (by omega), List.length_append, sepConj_assoc]

/-! ## 1. Shared Join-Block WP Lemmas -/

private theorem lwa_blk21_wp {onExit : ProcessOutcome → Prop}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {fn : V4Fn} {Post : List Val → SepProp} (reentrantPtr : BitVec 64) (Rest : SepProp)
    (hPost : (ptsToU64 (reentrantPtr + 0x10#64) .full 0#64 ∗ Rest) ⊢ Post [.int .w64 0#64])
    (b21 : BlockId := 21)
    (h21 : fn.blocks[b21]? = lockWriteAll_l2.blocks[21]? := by rfl) :
    (ptsToU64 (reentrantPtr + 0x10#64) .full 0xffffffffffffffff#64 ∗ Rest) ⊢
    wpBlockTerm arm64V4Arch .erased envCtx cfg fn ab Post
      (fun _ => ⌜False⌝) (fun out _ => onExit out) b21
      [.int .w64 0#64, .int .w64 reentrantPtr] := by
  apply StdoutV4.wpBlockTerm_unfold_blk h21
  dsimp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
  apply StdoutV4.wp_pure_const
  apply StdoutV4.wp_pure_add rfl rfl
  refine StdoutV4.wp_load_step (addr := reentrantPtr + 0x10#64) (dq := .full)
    (bs := leBytes64 0xffffffffffffffff#64) (F := Rest)
    rfl (by simp) (StdoutV4.decodeLE_w64_leBytes64 0xffffffffffffffff#64)
    (by dsimp only [ptsToU64]; sep_perm) ?_
  apply StdoutV4.wp_pure_const
  apply StdoutV4.wp_pure_add rfl rfl
  apply StdoutV4.wp_pure_const
  apply StdoutV4.wp_pure_add rfl rfl
  refine StdoutV4.wp_store_full_step (addr := reentrantPtr + 0x10#64)
    (oldBs := leBytes64 0xffffffffffffffff#64) (newBs := leBytes64 0#64) (F := Rest)
    rfl (by simp)
    (by
      change Val.encodeLE .w64 (.int .w64 (0xffffffffffffffff#64 + 1#64)) = leBytes64 0#64
      rw [show (0xffffffffffffffff#64 : BitVec 64) + 1#64 = 0#64 by decide]; rfl)
    (by sep_perm) ?_
  refine StdoutV4.wp_ret_step (retVals := [.int .w64 0#64]) rfl ?_
  refine Entails.trans ?_ hPost
  dsimp only [ptsToU64]; sep_perm

private theorem lwa_blk20_wp {onExit : ProcessOutcome → Prop}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {fn : V4Fn} {Post : List Val → SepProp} (reentrantPtr oldLen newLen : BitVec 64) (Rest : SepProp)
    (hPost : (ptsToU64 (reentrantPtr + 0x10#64) .full 0#64 ∗
        ptsToU64 (reentrantPtr + 0x28#64) .full newLen ∗ Rest) ⊢ Post [.int .w64 0#64])
    (b20 : BlockId := 20) (b21 : BlockId := 21)
    (h20 : fn.blocks[b20]? = some { (lockWriteAll_l2.blocks[20]!) with
      term := match lockWriteAll_l2.blocks[20]!.term with | .br _ args => .br b21 args | t => t } := by rfl)
    (h21 : fn.blocks[b21]? = lockWriteAll_l2.blocks[21]? := by rfl) :
    (ptsToU64 (reentrantPtr + 0x10#64) .full 0xffffffffffffffff#64 ∗
      ptsToU64 (reentrantPtr + 0x28#64) .full oldLen ∗ Rest) ⊢
    wpBlockTerm arm64V4Arch .erased envCtx cfg fn ab Post
      (fun _ => ⌜False⌝) (fun out _ => onExit out) b20
      [.int .w64 newLen, .int .w64 reentrantPtr] := by
  apply StdoutV4.wpBlockTerm_unfold_blk h20
  dsimp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
  apply StdoutV4.wp_pure_const
  apply StdoutV4.wp_pure_const
  apply StdoutV4.wp_pure_add rfl rfl
  refine StdoutV4.wp_store_full_step (addr := reentrantPtr + 0x28#64)
    (oldBs := leBytes64 oldLen) (newBs := leBytes64 newLen)
    (F := ptsToU64 (reentrantPtr + 0x10#64) .full 0xffffffffffffffff#64 ∗ Rest)
    rfl (by simp) rfl (by dsimp only [ptsToU64]; sep_perm) ?_
  refine StdoutV4.wp_br_step rfl ?_
  refine Entails.trans ?_ (lwa_blk21_wp reentrantPtr
    (ptsToU64 (reentrantPtr + 0x28#64) .full newLen ∗ Rest) hPost b21 h21)
  dsimp only [ptsToU64]; sep_perm

private theorem lwa_blk23_wp {onExit : ProcessOutcome → Prop}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {Post : List Val → SepProp}
    (reentrantPtr cap bufPtr sPtr : BitVec 64) (dq : Dfrac) (s outBytes : List (BitVec 8))
    (Rest : SepProp)
    {wacSpec : V4CallSpec SepProp}
    (hWac : envCtx.calls 4 (ccId_gpr 3 1) wacSpec)
    (hWacPre :
      (bufWriterStdoutFields (reentrantPtr + 0x18#64) cap bufPtr 0 ∗
        ptsToUninit bufPtr cap.toNat ∗ ptsTo sPtr dq s ∗ stdoutStream outBytes) ⊢
      wacSpec.pre [.int .w64 (reentrantPtr + 0x18#64), .int .w64 sPtr,
        .int .w64 (BitVec.ofNat 64 s.length)])
    (hWacPost : ∀ rets,
      wacSpec.post [.int .w64 (reentrantPtr + 0x18#64), .int .w64 sPtr,
        .int .w64 (BitVec.ofNat 64 s.length)] rets ⊢
      ⌜rets = [.int .w64 0#64]⌝ ∗
        bufWriterStdoutFields (reentrantPtr + 0x18#64) cap bufPtr 0 ∗
        ptsToUninit bufPtr cap.toNat ∗ ptsTo sPtr dq s ∗ stdoutStream (outBytes ++ s))
    (hPost : (ptsToU64 (reentrantPtr + 0x10#64) .full 0#64 ∗
        bufWriterStdoutFields (reentrantPtr + 0x18#64) cap bufPtr 0 ∗
        ptsToUninit bufPtr cap.toNat ∗ ptsTo sPtr dq s ∗ stdoutStream (outBytes ++ s) ∗ Rest) ⊢
      Post [.int .w64 0#64]) :
    (ptsToU64 (reentrantPtr + 0x10#64) .full 0xffffffffffffffff#64 ∗
      bufWriterStdoutFields (reentrantPtr + 0x18#64) cap bufPtr 0 ∗
      ptsToUninit bufPtr cap.toNat ∗ ptsTo sPtr dq s ∗ stdoutStream outBytes ∗ Rest) ⊢
    wpBlockTerm arm64V4Arch .erased envCtx cfg lockWriteAllFromEmpty_l2 ab Post
      (fun _ => ⌜False⌝) (fun out _ => onExit out) 18
      [.int .w64 (BitVec.ofNat 64 s.length), .int .w64 sPtr, .int .w64 reentrantPtr] := by
  apply StdoutV4.wpBlockTerm_unfold_mk rfl
  apply StdoutV4.wp_pure_const
  apply StdoutV4.wp_pure_add rfl rfl
  apply StdoutV4.wp_pure_const
  apply StdoutV4.wp_pure_or_zero_l rfl rfl
  apply StdoutV4.wp_pure_const
  apply StdoutV4.wp_pure_or_zero_l rfl rfl
  refine StdoutV4.wp_call_step (spec := wacSpec)
    (argVals := [.int .w64 (reentrantPtr + 0x18#64), .int .w64 sPtr,
      .int .w64 (BitVec.ofNat 64 s.length)])
    (F := ptsToU64 (reentrantPtr + 0x10#64) .full 0xffffffffffffffff#64 ∗ Rest)
    rfl hWac
    (Entails.trans (by sep_perm) (sepConj_mono_left _ hWacPre))
    (fun rets => ?_)
  refine Entails.trans (sepConj_mono_left _ (hWacPost rets)) ?_
  apply StdoutV4.sepConj_pure_elim_l; intro hrets; subst hrets
  refine StdoutV4.wp_br_step rfl ?_
  refine Entails.trans ?_ (lwa_blk21_wp reentrantPtr
    (bufWriterStdoutFields (reentrantPtr + 0x18#64) cap bufPtr 0 ∗
      ptsToUninit bufPtr cap.toNat ∗ ptsTo sPtr dq s ∗ stdoutStream (outBytes ++ s) ∗ Rest)
    hPost (b21 := 16))
  sep_perm

private theorem lwa_blk18_fit_wp {onExit : ProcessOutcome → Prop}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {fn : V4Fn} {Post : List Val → SepProp}
    (reentrantPtr cap bufPtr strPtr : BitVec 64) (dq : Dfrac)
    (pre suf outFlushed : List (BitVec 8)) (Rest : SepProp)
    (hsuf_fit : suf.length < cap.toNat)
    {mcSpec : V4CallSpec SepProp}
    (hMc : envCtx.calls 1 (ccId_gpr 3 1) mcSpec)
    (hMcPre :
      (ptsToUninit bufPtr suf.length ∗ ptsTo (strPtr + BitVec.ofNat 64 pre.length) dq suf) ⊢
      mcSpec.pre [.int .w64 bufPtr, .int .w64 (strPtr + BitVec.ofNat 64 pre.length),
        .int .w64 (BitVec.ofNat 64 suf.length)])
    (hMcPost : ∀ rets,
      mcSpec.post [.int .w64 bufPtr, .int .w64 (strPtr + BitVec.ofNat 64 pre.length),
        .int .w64 (BitVec.ofNat 64 suf.length)] rets ⊢
      ⌜rets = [.int .w64 bufPtr]⌝ ∗
        ptsTo bufPtr .full suf ∗ ptsTo (strPtr + BitVec.ofNat 64 pre.length) dq suf)
    (hPost : (stdoutRefCellWriter reentrantPtr cap bufPtr suf ∗
        ptsTo (strPtr + BitVec.ofNat 64 pre.length) dq suf ∗
        stdoutStream outFlushed ∗ Rest) ⊢ Post [.int .w64 0#64])
    {t23Args : List VarId}
    (b18 : BlockId := 18) (b19 : BlockId := 19) (b20 : BlockId := 20)
    (b21 : BlockId := 21) (b23 : BlockId := 23)
    (h18 : fn.blocks[b18]? = some { (lockWriteAll_l2.blocks[18]!) with term := .condBr 0 b23 t23Args b19 [12, 2, 9, 3] } := by rfl)
    (h19 : fn.blocks[b19]? = some { (lockWriteAll_l2.blocks[19]!) with
      term := match lockWriteAll_l2.blocks[19]!.term with | .br _ args => .br b20 args | t => t } := by rfl)
    (h20 : fn.blocks[b20]? = some { (lockWriteAll_l2.blocks[20]!) with
      term := match lockWriteAll_l2.blocks[20]!.term with | .br _ args => .br b21 args | t => t } := by rfl)
    (h21 : fn.blocks[b21]? = lockWriteAll_l2.blocks[21]? := by rfl) :
    (ptsToU64 (reentrantPtr + 0x10#64) .full 0xffffffffffffffff#64 ∗
      bufWriterStdoutFields (reentrantPtr + 0x18#64) cap bufPtr 0 ∗
      bufWriterStdoutBuf cap bufPtr [] ∗
      ptsTo (strPtr + BitVec.ofNat 64 pre.length) dq suf ∗
      stdoutStream outFlushed ∗ Rest) ⊢
    wpBlockTerm arm64V4Arch .erased envCtx cfg fn ab Post
      (fun _ => ⌜False⌝) (fun out _ => onExit out) b18
      [.int .w64 (BitVec.ofNat 64 suf.length), .int .w64 strPtr,
       .int .w64 (BitVec.ofNat 64 pre.length), .int .w64 reentrantPtr] := by
  have hcap_lt : cap.toNat < 2 ^ 64 := cap.isLt
  have hsuf_lt : suf.length < 2 ^ 64 := by omega
  -- Block 18: load cap, load len=0, test uge(suf.length, cap - 0) = false → Block 19
  apply StdoutV4.wpBlockTerm_unfold_blk h18
  dsimp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
  apply StdoutV4.wp_pure_const
  apply StdoutV4.wp_pure_add rfl rfl
  refine StdoutV4.wp_load_step (addr := reentrantPtr + 0x18#64) (dq := .full) (bs := leBytes64 cap)
    (F := ptsToU64 (reentrantPtr + 0x10#64) .full 0xffffffffffffffff#64 ∗
      ptsToU64 (reentrantPtr + 0x20#64) .full bufPtr ∗
      ptsToU64 (reentrantPtr + 0x28#64) .full (BitVec.ofNat 64 0) ∗
      ptsToU8 (reentrantPtr + 0x30#64) .full 0#8 ∗
      bufWriterStdoutBuf cap bufPtr [] ∗
      ptsTo (strPtr + BitVec.ofNat 64 pre.length) dq suf ∗ stdoutStream outFlushed ∗ Rest)
    rfl (by simp) (StdoutV4.decodeLE_w64_leBytes64 cap)
    (by dsimp only [bufWriterStdoutFields, ptsToU64]; simp only [stdout_rl_off_20, stdout_rl_off_28, stdout_rl_off_30]; sep_perm) ?_
  apply StdoutV4.wp_pure_const
  apply StdoutV4.wp_pure_add rfl rfl
  refine StdoutV4.wp_load_step (addr := reentrantPtr + 0x28#64) (dq := .full) (bs := leBytes64 0#64)
    (F := ptsTo (reentrantPtr + 0x18#64) .full (leBytes64 cap) ∗
      ptsToU64 (reentrantPtr + 0x10#64) .full 0xffffffffffffffff#64 ∗
      ptsToU64 (reentrantPtr + 0x20#64) .full bufPtr ∗
      ptsToU8 (reentrantPtr + 0x30#64) .full 0#8 ∗
      bufWriterStdoutBuf cap bufPtr [] ∗
      ptsTo (strPtr + BitVec.ofNat 64 pre.length) dq suf ∗ stdoutStream outFlushed ∗ Rest)
    rfl (by simp) (StdoutV4.decodeLE_w64_leBytes64 0#64) (by dsimp only [ptsToU64]; sep_perm) ?_
  apply StdoutV4.wp_pure_add rfl rfl
  apply StdoutV4.wp_pure_sub rfl rfl
  refine StdoutV4.wp_pure_cmp rfl rfl (res := false)
    (uge_false_of_lt (by rw [BitVec.sub_zero, bv_ofNat_lt hsuf_lt]; exact hsuf_fit)) ?_
  refine StdoutV4.wp_condBr_false_step rfl rfl ?_
  -- Block 19: load bufPtr, call memcpy(bufPtr + 0, strPtr + pre.length, suf.length) → Block 20
  apply StdoutV4.wpBlockTerm_unfold_blk h19
  dsimp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
  apply StdoutV4.wp_pure_const
  apply StdoutV4.wp_pure_add rfl rfl
  refine StdoutV4.wp_load_step (addr := reentrantPtr + 0x20#64) (dq := .full) (bs := leBytes64 bufPtr)
    (F := ptsTo (reentrantPtr + 0x28#64) .full (leBytes64 0#64) ∗
      ptsTo (reentrantPtr + 0x18#64) .full (leBytes64 cap) ∗
      ptsToU64 (reentrantPtr + 0x10#64) .full 0xffffffffffffffff#64 ∗
      ptsToU8 (reentrantPtr + 0x30#64) .full 0#8 ∗
      bufWriterStdoutBuf cap bufPtr [] ∗
      ptsTo (strPtr + BitVec.ofNat 64 pre.length) dq suf ∗ stdoutStream outFlushed ∗ Rest)
    rfl (by simp) (StdoutV4.decodeLE_w64_leBytes64 bufPtr) (by dsimp only [ptsToU64]; sep_perm) ?_
  apply StdoutV4.wp_pure_const
  apply StdoutV4.wp_pure_or_zero_l rfl rfl
  apply StdoutV4.wp_pure_const
  apply StdoutV4.wp_pure_or_zero_l rfl rfl
  apply StdoutV4.wp_pure_add rfl rfl
  refine StdoutV4.wp_call_step (spec := mcSpec)
    (argVals := [.int .w64 bufPtr, .int .w64 (strPtr + BitVec.ofNat 64 pre.length),
      .int .w64 (BitVec.ofNat 64 suf.length)])
    (F := ptsTo (reentrantPtr + 0x20#64) .full (leBytes64 bufPtr) ∗
      ptsTo (reentrantPtr + 0x28#64) .full (leBytes64 0#64) ∗
      ptsTo (reentrantPtr + 0x18#64) .full (leBytes64 cap) ∗
      ptsToU64 (reentrantPtr + 0x10#64) .full 0xffffffffffffffff#64 ∗
      ptsToU8 (reentrantPtr + 0x30#64) .full 0#8 ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 suf.length) (cap.toNat - suf.length) ∗
      stdoutStream outFlushed ∗ Rest)
    (by simp [ProofLib.V4.envGetList, ProofLib.V4.envGet, BitVec.add_zero]) hMc
    (Entails.trans (by
        have hsp := bufWriterStdoutBuf_append_memcpy cap bufPtr [] suf (by simp; omega)
        simp only [List.length_nil, Nat.zero_add, ptsTo_nil, emp_sepConj, BitVec.add_zero] at hsp
        rw [hsp]; sep_perm)
      (sepConj_mono_left _ hMcPre))
    (fun rets => ?_)
  refine Entails.trans (sepConj_mono_left _ (hMcPost rets)) ?_
  apply StdoutV4.sepConj_pure_elim_l; intro hrets; subst hrets
  apply StdoutV4.wp_pure_add rfl rfl
  refine StdoutV4.wp_br_step
    (argVals := [.int .w64 (BitVec.ofNat 64 suf.length), .int .w64 reentrantPtr])
    (by simp [ProofLib.V4.envGetList, ProofLib.V4.envGet, BitVec.zero_add]) ?_
  refine Entails.trans ?_ (lwa_blk20_wp reentrantPtr 0#64 (BitVec.ofNat 64 suf.length)
    (ptsTo (reentrantPtr + 0x20#64) .full (leBytes64 bufPtr) ∗
      ptsTo (reentrantPtr + 0x18#64) .full (leBytes64 cap) ∗
      ptsToU8 (reentrantPtr + 0x30#64) .full 0#8 ∗
      ptsTo bufPtr .full suf ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 suf.length) (cap.toNat - suf.length) ∗
      ptsTo (strPtr + BitVec.ofNat 64 pre.length) dq suf ∗
      stdoutStream outFlushed ∗ Rest) ?_ b20 b21 h20 h21)
  · dsimp only [ptsToU64]; sep_perm
  · refine Entails.trans ?_ hPost
    dsimp only [stdoutRefCellWriter, bufWriterStdoutFields, bufWriterStdoutBuf, ptsToU64]
    simp only [stdout_rl_off_20, stdout_rl_off_28, stdout_rl_off_30]
    sep_perm

private theorem lwa_blk12_fit_wp {onExit : ProcessOutcome → Prop}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {fn : V4Fn} {Post : List Val → SepProp}
    (reentrantPtr cap bufPtr strPtr : BitVec 64) (dq : Dfrac)
    (bs bufBytes outBytes : List (BitVec 8)) (Rest : SepProp)
    (hfit : bufBytes.length + bs.length < cap.toNat)
    {mcSpec : V4CallSpec SepProp}
    (hMc : envCtx.calls 1 (ccId_gpr 3 1) mcSpec)
    (hMcPre :
      (ptsToUninit (bufPtr + BitVec.ofNat 64 bufBytes.length) bs.length ∗ ptsTo strPtr dq bs) ⊢
      mcSpec.pre [.int .w64 (bufPtr + BitVec.ofNat 64 bufBytes.length),
        .int .w64 strPtr, .int .w64 (BitVec.ofNat 64 bs.length)])
    (hMcPost : ∀ rets,
      mcSpec.post [.int .w64 (bufPtr + BitVec.ofNat 64 bufBytes.length),
        .int .w64 strPtr, .int .w64 (BitVec.ofNat 64 bs.length)] rets ⊢
      ⌜rets = [.int .w64 (bufPtr + BitVec.ofNat 64 bufBytes.length)]⌝ ∗
        ptsTo (bufPtr + BitVec.ofNat 64 bufBytes.length) .full bs ∗ ptsTo strPtr dq bs)
    (hPost : (stdoutRefCellWriter reentrantPtr cap bufPtr (bufBytes ++ bs) ∗
        ptsTo strPtr dq bs ∗ stdoutStream outBytes ∗ Rest) ⊢ Post [.int .w64 0#64])
    {t23Args : List VarId}
    (b12 : BlockId := 12) (b13 : BlockId := 13) (b20 : BlockId := 20)
    (b21 : BlockId := 21) (b23 : BlockId := 23)
    (h12 : fn.blocks[b12]? = some { (lockWriteAll_l2.blocks[12]!) with term := .condBr 0 b23 t23Args b13 [8, 7, 6, 5] } := by rfl)
    (h13 : fn.blocks[b13]? = some { (lockWriteAll_l2.blocks[13]!) with
      term := match lockWriteAll_l2.blocks[13]!.term with | .br _ args => .br b20 args | t => t } := by rfl)
    (h20 : fn.blocks[b20]? = some { (lockWriteAll_l2.blocks[20]!) with
      term := match lockWriteAll_l2.blocks[20]!.term with | .br _ args => .br b21 args | t => t } := by rfl)
    (h21 : fn.blocks[b21]? = lockWriteAll_l2.blocks[21]? := by rfl) :
    (ptsToU64 (reentrantPtr + 0x10#64) .full 0xffffffffffffffff#64 ∗
      bufWriterStdoutFields (reentrantPtr + 0x18#64) cap bufPtr bufBytes.length ∗
      bufWriterStdoutBuf cap bufPtr bufBytes ∗
      ptsTo strPtr dq bs ∗ stdoutStream outBytes ∗ Rest) ⊢
    wpBlockTerm arm64V4Arch .erased envCtx cfg fn ab Post
      (fun _ => ⌜False⌝) (fun out _ => onExit out) b12
      [.int .w64 (BitVec.ofNat 64 bs.length), .int .w64 strPtr,
       .int .w64 (BitVec.ofNat 64 bufBytes.length), .int .w64 reentrantPtr] := by
  have hcap_lt : cap.toNat < 2 ^ 64 := cap.isLt
  have hbuf_lt : bufBytes.length < 2 ^ 64 := by omega
  have hbs_lt : bs.length < 2 ^ 64 := by omega
  have hsub_cap : (cap - BitVec.ofNat 64 bufBytes.length).toNat = cap.toNat - bufBytes.length := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [bv_ofNat_lt hbuf_lt]; omega)),
      bv_ofNat_lt hbuf_lt]
  -- Block 12: load cap, test uge(bs.length, cap - bufLen) = false → Block 13
  apply StdoutV4.wpBlockTerm_unfold_blk h12
  dsimp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
  apply StdoutV4.wp_pure_const
  apply StdoutV4.wp_pure_add rfl rfl
  refine StdoutV4.wp_load_step (addr := reentrantPtr + 0x18#64) (dq := .full) (bs := leBytes64 cap)
    (F := ptsToU64 (reentrantPtr + 0x10#64) .full 0xffffffffffffffff#64 ∗
      ptsToU64 (reentrantPtr + 0x20#64) .full bufPtr ∗
      ptsToU64 (reentrantPtr + 0x28#64) .full (BitVec.ofNat 64 bufBytes.length) ∗
      ptsToU8 (reentrantPtr + 0x30#64) .full 0#8 ∗
      bufWriterStdoutBuf cap bufPtr bufBytes ∗
      ptsTo strPtr dq bs ∗ stdoutStream outBytes ∗ Rest)
    rfl (by simp) (StdoutV4.decodeLE_w64_leBytes64 cap)
    (by dsimp only [bufWriterStdoutFields, ptsToU64]; simp only [stdout_rl_off_20, stdout_rl_off_28, stdout_rl_off_30]; sep_perm) ?_
  apply StdoutV4.wp_pure_sub rfl rfl
  refine StdoutV4.wp_pure_cmp rfl rfl (res := false)
    (uge_false_of_lt (by rw [hsub_cap, bv_ofNat_lt hbs_lt]; omega)) ?_
  refine StdoutV4.wp_condBr_false_step rfl rfl ?_
  -- Block 13: load bufPtr, call memcpy(bufPtr + bufLen, strPtr, bs.length) → Block 20
  apply StdoutV4.wpBlockTerm_unfold_blk h13
  dsimp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
  apply StdoutV4.wp_pure_const
  apply StdoutV4.wp_pure_add rfl rfl
  refine StdoutV4.wp_load_step (addr := reentrantPtr + 0x20#64) (dq := .full) (bs := leBytes64 bufPtr)
    (F := ptsTo (reentrantPtr + 0x18#64) .full (leBytes64 cap) ∗
      ptsToU64 (reentrantPtr + 0x10#64) .full 0xffffffffffffffff#64 ∗
      ptsToU64 (reentrantPtr + 0x28#64) .full (BitVec.ofNat 64 bufBytes.length) ∗
      ptsToU8 (reentrantPtr + 0x30#64) .full 0#8 ∗
      bufWriterStdoutBuf cap bufPtr bufBytes ∗
      ptsTo strPtr dq bs ∗ stdoutStream outBytes ∗ Rest)
    rfl (by simp) (StdoutV4.decodeLE_w64_leBytes64 bufPtr) (by dsimp only [ptsToU64]; sep_perm) ?_
  apply StdoutV4.wp_pure_const
  apply StdoutV4.wp_pure_or_zero_l rfl rfl
  apply StdoutV4.wp_pure_const
  apply StdoutV4.wp_pure_or_zero_l rfl rfl
  apply StdoutV4.wp_pure_add rfl rfl
  refine StdoutV4.wp_call_step (spec := mcSpec)
    (argVals := [.int .w64 (bufPtr + BitVec.ofNat 64 bufBytes.length),
      .int .w64 strPtr, .int .w64 (BitVec.ofNat 64 bs.length)])
    (F := ptsTo (reentrantPtr + 0x20#64) .full (leBytes64 bufPtr) ∗
      ptsTo (reentrantPtr + 0x18#64) .full (leBytes64 cap) ∗
      ptsToU64 (reentrantPtr + 0x10#64) .full 0xffffffffffffffff#64 ∗
      ptsToU64 (reentrantPtr + 0x28#64) .full (BitVec.ofNat 64 bufBytes.length) ∗
      ptsToU8 (reentrantPtr + 0x30#64) .full 0#8 ∗
      ptsTo bufPtr .full bufBytes ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 (bufBytes.length + bs.length))
        (cap.toNat - (bufBytes.length + bs.length)) ∗
      stdoutStream outBytes ∗ Rest)
    rfl hMc
    (Entails.trans (by rw [bufWriterStdoutBuf_append_memcpy cap bufPtr bufBytes bs (by omega)]; sep_perm)
      (sepConj_mono_left _ hMcPre))
    (fun rets => ?_)
  refine Entails.trans (sepConj_mono_left _ (hMcPost rets)) ?_
  apply StdoutV4.sepConj_pure_elim_l; intro hrets; subst hrets
  apply StdoutV4.wp_pure_add rfl rfl
  have hlen_add : BitVec.ofNat 64 bufBytes.length + BitVec.ofNat 64 bs.length =
      BitVec.ofNat 64 (bufBytes ++ bs).length := by
    rw [List.length_append, ← BitVec.ofNat_add]
  refine StdoutV4.wp_br_step
    (argVals := [.int .w64 (BitVec.ofNat 64 (bufBytes ++ bs).length), .int .w64 reentrantPtr])
    (by simp [ProofLib.V4.envGetList, ProofLib.V4.envGet, hlen_add]) ?_
  refine Entails.trans ?_ (lwa_blk20_wp reentrantPtr (BitVec.ofNat 64 bufBytes.length)
    (BitVec.ofNat 64 (bufBytes ++ bs).length)
    (ptsTo (reentrantPtr + 0x20#64) .full (leBytes64 bufPtr) ∗
      ptsTo (reentrantPtr + 0x18#64) .full (leBytes64 cap) ∗
      ptsToU8 (reentrantPtr + 0x30#64) .full 0#8 ∗
      ptsTo bufPtr .full bufBytes ∗
      ptsTo (bufPtr + BitVec.ofNat 64 bufBytes.length) .full bs ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 (bufBytes.length + bs.length))
        (cap.toNat - (bufBytes.length + bs.length)) ∗
      ptsTo strPtr dq bs ∗ stdoutStream outBytes ∗ Rest) ?_ b20 b21 h20 h21)
  · dsimp only [ptsToU64]; sep_perm
  · refine Entails.trans ?_ hPost
    dsimp only [stdoutRefCellWriter, bufWriterStdoutFields, ptsToU64]
    simp only [stdout_rl_off_20, stdout_rl_off_28, stdout_rl_off_30]
    rw [← bufWriterStdoutBuf_repack cap bufPtr bufBytes bs (by omega)]
    sep_perm

/-! ## 2. Bounded `<StdoutLock as Write>::write_all` V4 WP Proof -/

public theorem lockWriteAll_bounded_wp {onExit : ProcessOutcome → Prop}
    (lockPtr : BitVec 64) (ldq : Dfrac)
    (reentrantPtr cap bufPtr strPtr : BitVec 64) (dq : Dfrac)
    (bs bufBytes outBytes : List (BitVec 8))
    (hinv : Pure.LineWriterBufInv cap.toNat bufBytes)
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {mrSpec : V4CallSpec SepProp}
    {mcSpec : BitVec 64 → BitVec 64 → List (BitVec 8) → V4CallSpec SepProp}
    {flSpec : List (BitVec 8) → V4CallSpec SepProp}
    {uwSpec : List (BitVec 8) → V4CallSpec SepProp}
    (hMr : envCtx.calls 0 (ccId_gpr 3 2) mrSpec)
    (hMrPre : ptsTo strPtr dq bs ⊢
      mrSpec.pre [.int .w64 0x0a#64, .int .w64 strPtr, .int .w64 (BitVec.ofNat 64 bs.length)])
    (hMrPost : ∀ rets,
      mrSpec.post [.int .w64 0x0a#64, .int .w64 strPtr, .int .w64 (BitVec.ofNat 64 bs.length)] rets ⊢
      (match Pure.findLastByte bs 0x0a#8 with
       | none => ∃ₛ r1 : BitVec 64, ⌜rets = [.int .w64 0#64, .int .w64 r1]⌝
       | some idx => ⌜rets = [.int .w64 1#64, .int .w64 (BitVec.ofNat 64 idx)]⌝) ∗
        ptsTo strPtr dq bs)
    (hMc : ∀ dst src s, envCtx.calls 1 (ccId_gpr 3 1) (mcSpec dst src s))
    (hMcPre : ∀ dst src s,
      (ptsToUninit dst s.length ∗ ptsTo src dq s) ⊢
      (mcSpec dst src s).pre [.int .w64 dst, .int .w64 src, .int .w64 (BitVec.ofNat 64 s.length)])
    (hMcPost : ∀ dst src s rets,
      (mcSpec dst src s).post [.int .w64 dst, .int .w64 src, .int .w64 (BitVec.ofNat 64 s.length)] rets ⊢
      ⌜rets = [.int .w64 dst]⌝ ∗ ptsTo dst .full s ∗ ptsTo src dq s)
    (hFl : ∀ b, envCtx.calls 2 (ccId_gpr 1 1) (flSpec b))
    (hFlPre : ∀ b, b.length ≤ cap.toNat →
      (bufWriterStdoutFields (reentrantPtr + 0x18#64) cap bufPtr b.length ∗
        bufWriterStdoutBuf cap bufPtr b ∗ stdoutStream outBytes) ⊢
      (flSpec b).pre [.int .w64 (reentrantPtr + 0x18#64)])
    (hFlPost : ∀ b rets,
      (flSpec b).post [.int .w64 (reentrantPtr + 0x18#64)] rets ⊢
      ⌜rets = [.int .w64 0#64]⌝ ∗
        bufWriterStdoutFields (reentrantPtr + 0x18#64) cap bufPtr 0 ∗
        bufWriterStdoutBuf cap bufPtr [] ∗ stdoutStream (outBytes ++ b))
    (hUw : ∀ s, envCtx.calls 3 (ccId_gpr 2 1) (uwSpec s))
    (hUwPre : ∀ s, s.length < syscallErrThreshold.toNat →
      (ptsTo strPtr dq s ∗ stdoutStream outBytes) ⊢
      (uwSpec s).pre [.int .w64 strPtr, .int .w64 (BitVec.ofNat 64 s.length)])
    (hUwPost : ∀ s rets,
      (uwSpec s).post [.int .w64 strPtr, .int .w64 (BitVec.ofNat 64 s.length)] rets ⊢
      ⌜rets = [.int .w64 0#64]⌝ ∗ ptsTo strPtr dq s ∗ stdoutStream (outBytes ++ s)) :
    (⌜lockPtr.toNat % 8 = 0 ∧ reentrantPtr.toNat % 8 = 0 ∧
      reentrantPtr.toNat + 56 ≤ 2 ^ 64 ∧ bufPtr.toNat + cap.toNat ≤ 2 ^ 64 ∧
      strPtr.toNat + bs.length ≤ 2 ^ 64 ∧ cap.toNat < syscallErrThreshold.toNat ∧
      bufBytes.length + bs.length < cap.toNat⌝ ∗
      ptsToU64 lockPtr ldq reentrantPtr ∗ ptsTo strPtr dq bs ∗
      stdoutRefCellWriter reentrantPtr cap bufPtr bufBytes ∗ stdoutStream outBytes) ⊢
    wpFnTerm arm64V4Arch .erased envCtx cfg lockWriteAllBounded_l2 ab
      (fun rets => |==> (
        let res := Pure.lineWriterStep outBytes bufBytes bs
        ⌜rets = [.int .w64 0#64]⌝ ∗
        ptsToU64 lockPtr ldq reentrantPtr ∗ ptsTo strPtr dq bs ∗
        stdoutRefCellWriter reentrantPtr cap bufPtr res.2 ∗ stdoutStream res.1))
      (fun _ => ⌜False⌝) (fun out _ => onExit out)
      [.int .w64 lockPtr, .int .w64 strPtr, .int .w64 (BitVec.ofNat 64 bs.length)] := by
  apply pure_sepConj_elim_left
  rintro ⟨_, _, _, _, _, _, hfit⟩
  have hcap_lt : cap.toNat < 2 ^ 64 := cap.isLt
  have hbuf_lt : bufBytes.length < 2 ^ 64 := by omega
  have hbs_lt : bs.length < 2 ^ 64 := by omega
  -- Block 0: load reentrantPtr, load borrow = 0, test ne 0 = false → Block 1
  apply StdoutV4.wpFnTerm_unfold_mk rfl
  refine StdoutV4.wp_load_step (addr := lockPtr) (dq := ldq) (bs := leBytes64 reentrantPtr)
    (F := ptsTo strPtr dq bs ∗ stdoutRefCellWriter reentrantPtr cap bufPtr bufBytes ∗ stdoutStream outBytes)
    rfl (by simp) (StdoutV4.decodeLE_w64_leBytes64 reentrantPtr) (by dsimp only [ptsToU64]; sep_perm) ?_
  apply StdoutV4.wp_pure_const
  apply StdoutV4.wp_pure_add rfl rfl
  refine StdoutV4.wp_load_step (addr := reentrantPtr + 0x10#64) (dq := .full) (bs := leBytes64 0#64)
    (F := ptsTo lockPtr ldq (leBytes64 reentrantPtr) ∗ ptsTo strPtr dq bs ∗
      bufWriterStdoutFields (reentrantPtr + 0x18#64) cap bufPtr bufBytes.length ∗
      bufWriterStdoutBuf cap bufPtr bufBytes ∗ stdoutStream outBytes)
    rfl (by simp) (StdoutV4.decodeLE_w64_leBytes64 0#64)
    (by dsimp only [stdoutRefCellWriter, ptsToU64]; sep_perm) ?_
  apply StdoutV4.wp_pure_const
  refine StdoutV4.wp_pure_cmp rfl rfl (res := false) (by decide) ?_
  refine StdoutV4.wp_condBr_false_step rfl rfl ?_
  -- Block 1: store borrow = -1, call memrchr(0x0a, strPtr, bs.length)
  apply StdoutV4.wpBlockTerm_unfold_mk rfl
  apply StdoutV4.wp_pure_const
  apply StdoutV4.wp_pure_or_zero_l rfl rfl
  apply StdoutV4.wp_pure_const
  apply StdoutV4.wp_pure_or_zero_l rfl rfl
  apply StdoutV4.wp_pure_const
  apply StdoutV4.wp_pure_const
  apply StdoutV4.wp_pure_add rfl rfl
  refine StdoutV4.wp_store_full_step (addr := reentrantPtr + 0x10#64)
    (oldBs := leBytes64 0#64) (newBs := leBytes64 0xffffffffffffffff#64)
    (F := ptsTo lockPtr ldq (leBytes64 reentrantPtr) ∗ ptsTo strPtr dq bs ∗
      bufWriterStdoutFields (reentrantPtr + 0x18#64) cap bufPtr bufBytes.length ∗
      bufWriterStdoutBuf cap bufPtr bufBytes ∗ stdoutStream outBytes)
    rfl (by simp) rfl (by sep_perm) ?_
  apply StdoutV4.wp_pure_const
  apply StdoutV4.wp_pure_const
  refine StdoutV4.wp_call_step (spec := mrSpec)
    (argVals := [.int .w64 0x0a#64, .int .w64 strPtr, .int .w64 (BitVec.ofNat 64 bs.length)])
    (F := ptsTo (reentrantPtr + 0x10#64) .full (leBytes64 0xffffffffffffffff#64) ∗
      ptsTo lockPtr ldq (leBytes64 reentrantPtr) ∗
      bufWriterStdoutFields (reentrantPtr + 0x18#64) cap bufPtr bufBytes.length ∗
      bufWriterStdoutBuf cap bufPtr bufBytes ∗ stdoutStream outBytes)
    rfl hMr
    (Entails.trans (by sep_perm) (sepConj_mono_left _ hMrPre))
    (fun retsMr => ?_)
  refine Entails.trans (sepConj_mono_left _ (hMrPost retsMr)) ?_
  cases hflb : Pure.findLastByte bs 0x0a#8 with
  | none =>
    change ((∃ₛ r1 : BitVec 64, ⌜retsMr = [.int .w64 0#64, .int .w64 r1]⌝) ∗ _) ∗ _ ⊢ _
    rw [sepConj_assoc, sepExists_sepConj_left]
    apply sepExists_elim; intro r1
    apply pure_sepConj_elim_left; intro hretsMr; subst hretsMr
    apply StdoutV4.wp_pure_const
    refine StdoutV4.wp_pure_cmp rfl rfl (res := true) (by decide) ?_
    refine StdoutV4.wp_condBr_true_step rfl rfl ?_
    -- Block 8: load bufLen, if 0 → Block 12, else Block 9 → Block 12
    apply StdoutV4.wpBlockTerm_unfold_mk rfl
    apply StdoutV4.wp_pure_const
    apply StdoutV4.wp_pure_add rfl rfl
    refine StdoutV4.wp_load_step (addr := reentrantPtr + 0x28#64) (dq := .full)
      (bs := leBytes64 (BitVec.ofNat 64 bufBytes.length))
      (F := ptsTo strPtr dq bs ∗
        ptsTo (reentrantPtr + 0x10#64) .full (leBytes64 0xffffffffffffffff#64) ∗
        ptsTo lockPtr ldq (leBytes64 reentrantPtr) ∗
        ptsToU64 (reentrantPtr + 0x18#64) .full cap ∗
        ptsToU64 (reentrantPtr + 0x20#64) .full bufPtr ∗
        ptsToU8 (reentrantPtr + 0x30#64) .full 0#8 ∗
        bufWriterStdoutBuf cap bufPtr bufBytes ∗ stdoutStream outBytes)
      rfl (by simp) (StdoutV4.decodeLE_w64_leBytes64 (BitVec.ofNat 64 bufBytes.length))
      (by dsimp only [bufWriterStdoutFields, ptsToU64]; simp only [stdout_rl_off_20, stdout_rl_off_28, stdout_rl_off_30]; sep_perm) ?_
    apply StdoutV4.wp_pure_const
    have hstep : Pure.lineWriterStep outBytes bufBytes bs = (outBytes, bufBytes ++ bs) :=
      Pure.lineWriterStep_of_none hflb
    have hBlk12 :
        (ptsTo (reentrantPtr + 0x28#64) .full (leBytes64 (BitVec.ofNat 64 bufBytes.length)) ∗
          ptsTo strPtr dq bs ∗
          ptsTo (reentrantPtr + 0x10#64) .full (leBytes64 0xffffffffffffffff#64) ∗
          ptsTo lockPtr ldq (leBytes64 reentrantPtr) ∗
          ptsToU64 (reentrantPtr + 0x18#64) .full cap ∗
          ptsToU64 (reentrantPtr + 0x20#64) .full bufPtr ∗
          ptsToU8 (reentrantPtr + 0x30#64) .full 0#8 ∗
          bufWriterStdoutBuf cap bufPtr bufBytes ∗ stdoutStream outBytes) ⊢
        wpBlockTerm arm64V4Arch .erased envCtx cfg lockWriteAllBounded_l2 ab
          (fun rets => |==> (let res := Pure.lineWriterStep outBytes bufBytes bs
            ⌜rets = [.int .w64 0#64]⌝ ∗ ptsToU64 lockPtr ldq reentrantPtr ∗ ptsTo strPtr dq bs ∗
            stdoutRefCellWriter reentrantPtr cap bufPtr res.2 ∗ stdoutStream res.1))
          (fun _ => ⌜False⌝) (fun out _ => onExit out) 10
          [.int .w64 (BitVec.ofNat 64 bs.length), .int .w64 strPtr,
           .int .w64 (BitVec.ofNat 64 bufBytes.length), .int .w64 reentrantPtr] := by
      refine Entails.trans ?_ (lwa_blk12_fit_wp reentrantPtr cap bufPtr strPtr dq bs bufBytes outBytes
        (ptsToU64 lockPtr ldq reentrantPtr) hfit
        (hMc (bufPtr + BitVec.ofNat 64 bufBytes.length) strPtr bs)
        (hMcPre (bufPtr + BitVec.ofNat 64 bufBytes.length) strPtr bs)
        (hMcPost (bufPtr + BitVec.ofNat 64 bufBytes.length) strPtr bs)
        (by
          rw [hstep]
          refine Entails.trans ?_ (bupd_intro _)
          refine pure_sepConj_intro_left rfl ?_; sep_perm)
        (b12 := 10) (b13 := 11) (b20 := 18) (b21 := 19) (b23 := 21))
      dsimp only [bufWriterStdoutFields, ptsToU64]
      simp only [stdout_rl_off_20, stdout_rl_off_28, stdout_rl_off_30]; sep_perm
    by_cases hlen0 : bufBytes.length = 0
    · refine StdoutV4.wp_pure_cmp rfl rfl (res := true)
        (by simp [ProofLib.V4.evalCmpPred, hlen0]) ?_
      refine StdoutV4.wp_condBr_true_step rfl rfl ?_
      exact Entails.trans (by sep_perm) hBlk12
    · have hpos : 0 < bufBytes.length := Nat.pos_of_ne_zero hlen0
      have hne0 : BitVec.ofNat 64 bufBytes.length ≠ 0#64 := by
        intro h; have := congrArg BitVec.toNat h; rw [bv_ofNat_lt hbuf_lt] at this; exact hlen0 this
      refine StdoutV4.wp_pure_cmp rfl rfl (res := false)
        (by simp [ProofLib.V4.evalCmpPred, hne0]) ?_
      refine StdoutV4.wp_condBr_false_step rfl rfl ?_
      -- Block 9: load last byte of bufBytes, ne 0x0a = true (by LineWriterBufInv) → Block 12
      apply StdoutV4.wpBlockTerm_unfold_mk rfl
      apply StdoutV4.wp_pure_const
      apply StdoutV4.wp_pure_add rfl rfl
      refine StdoutV4.wp_load_step (addr := reentrantPtr + 0x20#64) (dq := .full) (bs := leBytes64 bufPtr)
        (F := ptsTo (reentrantPtr + 0x28#64) .full (leBytes64 (BitVec.ofNat 64 bufBytes.length)) ∗
          ptsTo strPtr dq bs ∗
          ptsTo (reentrantPtr + 0x10#64) .full (leBytes64 0xffffffffffffffff#64) ∗
          ptsTo lockPtr ldq (leBytes64 reentrantPtr) ∗
          ptsToU64 (reentrantPtr + 0x18#64) .full cap ∗
          ptsToU8 (reentrantPtr + 0x30#64) .full 0#8 ∗
          bufWriterStdoutBuf cap bufPtr bufBytes ∗ stdoutStream outBytes)
        rfl (by simp) (StdoutV4.decodeLE_w64_leBytes64 bufPtr) (by dsimp only [ptsToU64]; sep_perm) ?_
      apply StdoutV4.wp_pure_add rfl rfl
      apply StdoutV4.wp_pure_const
      apply StdoutV4.wp_pure_add rfl rfl
      have hlast_addr : bufPtr + BitVec.ofNat 64 bufBytes.length + 0xffffffffffffffff#64 =
          bufPtr + BitVec.ofNat 64 (bufBytes.length - 1) := by
        rw [BitVec.add_assoc bufPtr]
        apply congrArg (bufPtr + ·)
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, bv_ofNat_lt (n := bufBytes.length) hbuf_lt,
          bv_ofNat_lt (n := bufBytes.length - 1) (by omega)]
        have hff : (0xffffffffffffffff#64 : BitVec 64).toNat = 2 ^ 64 - 1 := by decide
        rw [hff]
        have hsum : bufBytes.length + (2 ^ 64 - 1) = (bufBytes.length - 1) + 2 ^ 64 := by omega
        rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      let lastB := bufBytes[bufBytes.length - 1]' (by omega)
      have hlast_ne : lastB ≠ 0x0a#8 := Pure.LineWriterBufInv_last_ne_newline hinv hpos
      refine StdoutV4.wp_load_step (addr := bufPtr + BitVec.ofNat 64 (bufBytes.length - 1))
        (dq := .full) (bs := [lastB])
        (F := ptsTo (reentrantPtr + 0x20#64) .full (leBytes64 bufPtr) ∗
          ptsTo (reentrantPtr + 0x28#64) .full (leBytes64 (BitVec.ofNat 64 bufBytes.length)) ∗
          ptsTo strPtr dq bs ∗
          ptsTo (reentrantPtr + 0x10#64) .full (leBytes64 0xffffffffffffffff#64) ∗
          ptsTo lockPtr ldq (leBytes64 reentrantPtr) ∗
          ptsToU64 (reentrantPtr + 0x18#64) .full cap ∗
          ptsToU8 (reentrantPtr + 0x30#64) .full 0#8 ∗
          ptsTo bufPtr .full (bufBytes.take (bufBytes.length - 1)) ∗
          ptsToUninit (bufPtr + BitVec.ofNat 64 bufBytes.length) (cap.toNat - bufBytes.length) ∗
          stdoutStream outBytes)
        (by simp [ProofLib.V4.envGet, hlast_addr]) rfl (StdoutV4.decodeLE_w8_singleton lastB)
        (by dsimp only [bufWriterStdoutBuf]; rw [ptsTo_buf_split_last bufPtr bufBytes hpos (by omega)]; sep_perm) ?_
      apply StdoutV4.wp_pure_zext rfl
      apply StdoutV4.wp_pure_const
      have hlast_zext_ne : lastB.zeroExtend 32 ≠ 0x0a#32 := by
        intro h; apply hlast_ne; apply BitVec.eq_of_toNat_eq
        have ht := congrArg BitVec.toNat h
        rw [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth] at ht
        change lastB.toNat % 2 ^ 32 = 10 at ht
        have hlt : lastB.toNat < 256 := lastB.isLt
        rw [Nat.mod_eq_of_lt (by omega)] at ht; exact ht
      refine StdoutV4.wp_pure_cmp rfl rfl (res := true)
        (by simp [ProofLib.V4.evalCmpPred, hlast_zext_ne]) ?_
      refine StdoutV4.wp_condBr_true_step rfl rfl ?_
      refine Entails.trans ?_ hBlk12
      dsimp only [bufWriterStdoutBuf, ptsToU64]
      rw [ptsTo_buf_split_last bufPtr bufBytes hpos (by omega)]
      sep_perm
  | some idx =>
    apply StdoutV4.sepConj_pure_elim_l; intro hretsMr; subst hretsMr
    have hidx_lt : idx < bs.length := (Pure.findLastByte_some_props hflb).1
    have hidx_64 : idx < 2 ^ 64 := by omega
    have hhead_len : (bs.take (idx + 1)).length = idx + 1 := by rw [List.length_take]; omega
    have htail_len : (bs.drop (idx + 1)).length = bs.length - (idx + 1) := by rw [List.length_drop]
    have hstr_split : ptsTo strPtr dq bs =
        (ptsTo strPtr dq (bs.take (idx + 1)) ∗
          ptsTo (strPtr + BitVec.ofNat 64 (idx + 1)) dq (bs.drop (idx + 1))) := by
      have h := ptsTo_append (addr := strPtr) (dq := dq)
        (bs1 := bs.take (idx + 1)) (bs2 := bs.drop (idx + 1)) (by rw [hhead_len, htail_len]; omega)
      rw [List.take_append_drop, hhead_len] at h; exact h
    have hidx_add1 : BitVec.ofNat 64 idx + 1#64 = BitVec.ofNat 64 (idx + 1) := by
      rw [← BitVec.ofNat_add]
    have htail_sub : BitVec.ofNat 64 bs.length - BitVec.ofNat 64 (idx + 1) =
        BitVec.ofNat 64 (bs.drop (idx + 1)).length := by
      rw [htail_len]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [bv_ofNat_lt hbs_lt, bv_ofNat_lt (by omega)]; omega)),
        bv_ofNat_lt hbs_lt, bv_ofNat_lt (by omega), bv_ofNat_lt (by omega)]
    have hstep : Pure.lineWriterStep outBytes bufBytes bs =
        (outBytes ++ (bufBytes ++ bs.take (idx + 1)), bs.drop (idx + 1)) :=
      Pure.lineWriterStep_of_some hflb
    apply StdoutV4.wp_pure_const
    refine StdoutV4.wp_pure_cmp rfl rfl (res := false) (by decide) ?_
    refine StdoutV4.wp_condBr_false_step rfl rfl ?_
    -- Block 2: compute headLen = idx + 1, tailLen = bs.length - headLen, ult(bs.length, headLen) = false → Block 3
    apply StdoutV4.wpBlockTerm_unfold_mk rfl
    apply StdoutV4.wp_pure_const
    apply StdoutV4.wp_pure_add rfl rfl
    apply StdoutV4.wp_pure_sub rfl rfl
    refine StdoutV4.wp_pure_cmp rfl rfl (res := false)
      (by
        change decide ((BitVec.ofNat 64 bs.length).toNat < (BitVec.ofNat 64 idx + 1#64).toNat) = false
        rw [hidx_add1, bv_ofNat_lt hbs_lt, bv_ofNat_lt (by omega)]
        exact decide_eq_false (by omega)) ?_
    refine StdoutV4.wp_condBr_false_step rfl
      (argVals := [.int .w64 (BitVec.ofNat 64 (bs.drop (idx + 1)).length),
        .int .w64 strPtr, .int .w64 (BitVec.ofNat 64 (idx + 1)), .int .w64 reentrantPtr])
      (by simp [ProofLib.V4.envGetList, ProofLib.V4.envGet, hidx_add1, htail_sub]) ?_
    -- Block 3: load bufLen, branch bufLen == 0 (Block 14) vs != 0 (Block 4)
    apply StdoutV4.wpBlockTerm_unfold_mk rfl
    apply StdoutV4.wp_pure_const
    apply StdoutV4.wp_pure_add rfl rfl
    refine StdoutV4.wp_load_step (addr := reentrantPtr + 0x28#64) (dq := .full)
      (bs := leBytes64 (BitVec.ofNat 64 bufBytes.length))
      (F := ptsTo strPtr dq bs ∗
        ptsTo (reentrantPtr + 0x10#64) .full (leBytes64 0xffffffffffffffff#64) ∗
        ptsTo lockPtr ldq (leBytes64 reentrantPtr) ∗
        ptsToU64 (reentrantPtr + 0x18#64) .full cap ∗
        ptsToU64 (reentrantPtr + 0x20#64) .full bufPtr ∗
        ptsToU8 (reentrantPtr + 0x30#64) .full 0#8 ∗
        bufWriterStdoutBuf cap bufPtr bufBytes ∗ stdoutStream outBytes)
      rfl (by simp) (StdoutV4.decodeLE_w64_leBytes64 (BitVec.ofNat 64 bufBytes.length))
      (by dsimp only [bufWriterStdoutFields, ptsToU64]; simp only [stdout_rl_off_20, stdout_rl_off_28, stdout_rl_off_30]; sep_perm) ?_
    apply StdoutV4.wp_pure_const
    by_cases hlen0 : bufBytes.length = 0
    · have hbuf_nil : bufBytes = [] := List.eq_nil_of_length_eq_zero hlen0
      subst hbuf_nil
      refine StdoutV4.wp_pure_cmp rfl rfl (res := true) (by decide) ?_
      refine StdoutV4.wp_condBr_true_step rfl rfl ?_
      -- Block 14: call unixStdoutWriteAll(strPtr, idx + 1) → Block 18
      apply StdoutV4.wpBlockTerm_unfold_mk rfl
      apply StdoutV4.wp_pure_const
      apply StdoutV4.wp_pure_or_zero_l rfl rfl
      apply StdoutV4.wp_pure_const
      apply StdoutV4.wp_pure_or_zero_l rfl rfl
      refine StdoutV4.wp_call_step (spec := uwSpec (bs.take (idx + 1)))
        (argVals := [.int .w64 strPtr, .int .w64 (BitVec.ofNat 64 (bs.take (idx + 1)).length)])
        (F := ptsTo (strPtr + BitVec.ofNat 64 (idx + 1)) dq (bs.drop (idx + 1)) ∗
          ptsTo (reentrantPtr + 0x28#64) .full (leBytes64 0#64) ∗
          ptsTo (reentrantPtr + 0x10#64) .full (leBytes64 0xffffffffffffffff#64) ∗
          ptsTo lockPtr ldq (leBytes64 reentrantPtr) ∗
          ptsToU64 (reentrantPtr + 0x18#64) .full cap ∗
          ptsToU64 (reentrantPtr + 0x20#64) .full bufPtr ∗
          ptsToU8 (reentrantPtr + 0x30#64) .full 0#8 ∗
          bufWriterStdoutBuf cap bufPtr [])
        (by simp [ProofLib.V4.envGetList, ProofLib.V4.envGet, hhead_len])
        (hUw (bs.take (idx + 1)))
        (Entails.trans (by rw [hstr_split]; sep_perm)
          (sepConj_mono_left _ (hUwPre (bs.take (idx + 1)) (by rw [hhead_len]; omega))))
        (fun retsUw => ?_)
      refine Entails.trans (sepConj_mono_left _ (hUwPost (bs.take (idx + 1)) retsUw)) ?_
      apply StdoutV4.sepConj_pure_elim_l; intro hretsUw; subst hretsUw
      apply StdoutV4.wp_pure_const
      refine StdoutV4.wp_pure_cmp rfl rfl (res := true) (by decide) ?_
      refine StdoutV4.wp_condBr_true_step rfl rfl ?_
      have h18 := lwa_blk18_fit_wp (onExit := onExit) (envCtx := envCtx) (cfg := cfg) (ab := ab)
        (fn := lockWriteAllBounded_l2)
        (Post := fun rets => |==> (let res := Pure.lineWriterStep outBytes [] bs
          ⌜rets = [.int .w64 0#64]⌝ ∗ ptsToU64 lockPtr ldq reentrantPtr ∗ ptsTo strPtr dq bs ∗
          stdoutRefCellWriter reentrantPtr cap bufPtr res.2 ∗ stdoutStream res.1))
        reentrantPtr cap bufPtr strPtr dq (bs.take (idx + 1)) (bs.drop (idx + 1))
        (outBytes ++ bs.take (idx + 1))
        (ptsTo lockPtr ldq (leBytes64 reentrantPtr) ∗ ptsTo strPtr dq (bs.take (idx + 1)))
        (by rw [htail_len]; omega)
        (hMc bufPtr (strPtr + BitVec.ofNat 64 (idx + 1)) (bs.drop (idx + 1)))
        (by rw [hhead_len]; exact hMcPre bufPtr (strPtr + BitVec.ofNat 64 (idx + 1)) (bs.drop (idx + 1)))
        (by intro r; rw [hhead_len]; exact hMcPost bufPtr (strPtr + BitVec.ofNat 64 (idx + 1)) (bs.drop (idx + 1)) r)
        (by
          rw [hstep, List.nil_append, hhead_len]
          refine Entails.trans ?_ (bupd_intro _)
          refine pure_sepConj_intro_left rfl ?_
          rw [hstr_split]; dsimp only [ptsToU64]; sep_perm)
        (b18 := 16) (b19 := 17) (b20 := 18) (b21 := 19) (b23 := 21)
      rw [hhead_len] at h18
      refine Entails.trans ?_ h18
      dsimp only [bufWriterStdoutFields, ptsToU64]
      simp only [stdout_rl_off_20, stdout_rl_off_28, stdout_rl_off_30]; sep_perm
    · have hne0 : BitVec.ofNat 64 bufBytes.length ≠ 0#64 := by
        intro h; have := congrArg BitVec.toNat h; rw [bv_ofNat_lt hbuf_lt] at this; exact hlen0 this
      refine StdoutV4.wp_pure_cmp rfl rfl (res := false)
        (by simp [ProofLib.V4.evalCmpPred, hne0]) ?_
      refine StdoutV4.wp_condBr_false_step rfl rfl ?_
      -- Block 4: load cap, uge(idx + 1, cap - bufBytes.length) = false → Block 5
      apply StdoutV4.wpBlockTerm_unfold_mk rfl
      apply StdoutV4.wp_pure_const
      apply StdoutV4.wp_pure_add rfl rfl
      refine StdoutV4.wp_load_step (addr := reentrantPtr + 0x18#64) (dq := .full) (bs := leBytes64 cap)
        (F := ptsTo (reentrantPtr + 0x28#64) .full (leBytes64 (BitVec.ofNat 64 bufBytes.length)) ∗
          ptsTo strPtr dq bs ∗
          ptsTo (reentrantPtr + 0x10#64) .full (leBytes64 0xffffffffffffffff#64) ∗
          ptsTo lockPtr ldq (leBytes64 reentrantPtr) ∗
          ptsToU64 (reentrantPtr + 0x20#64) .full bufPtr ∗
          ptsToU8 (reentrantPtr + 0x30#64) .full 0#8 ∗
          bufWriterStdoutBuf cap bufPtr bufBytes ∗ stdoutStream outBytes)
        rfl (by simp) (StdoutV4.decodeLE_w64_leBytes64 cap) (by dsimp only [ptsToU64]; sep_perm) ?_
      apply StdoutV4.wp_pure_sub rfl rfl
      have hsub_cap : (cap - BitVec.ofNat 64 bufBytes.length).toNat = cap.toNat - bufBytes.length := by
        rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [bv_ofNat_lt hbuf_lt]; omega)),
          bv_ofNat_lt hbuf_lt]
      refine StdoutV4.wp_pure_cmp rfl rfl (res := false)
        (uge_false_of_lt (by rw [hsub_cap, bv_ofNat_lt (by omega)]; omega)) ?_
      refine StdoutV4.wp_condBr_false_step rfl rfl ?_
      -- Block 5: load bufPtr, memcpy head into bufPtr + bufBytes.length, store newLen → Block 6
      apply StdoutV4.wpBlockTerm_unfold_mk rfl
      apply StdoutV4.wp_pure_const
      apply StdoutV4.wp_pure_add rfl rfl
      refine StdoutV4.wp_load_step (addr := reentrantPtr + 0x20#64) (dq := .full) (bs := leBytes64 bufPtr)
        (F := ptsTo (reentrantPtr + 0x18#64) .full (leBytes64 cap) ∗
          ptsTo (reentrantPtr + 0x28#64) .full (leBytes64 (BitVec.ofNat 64 bufBytes.length)) ∗
          ptsTo strPtr dq bs ∗
          ptsTo (reentrantPtr + 0x10#64) .full (leBytes64 0xffffffffffffffff#64) ∗
          ptsTo lockPtr ldq (leBytes64 reentrantPtr) ∗
          ptsToU8 (reentrantPtr + 0x30#64) .full 0#8 ∗
          bufWriterStdoutBuf cap bufPtr bufBytes ∗ stdoutStream outBytes)
        rfl (by simp) (StdoutV4.decodeLE_w64_leBytes64 bufPtr) (by dsimp only [ptsToU64]; sep_perm) ?_
      apply StdoutV4.wp_pure_const
      apply StdoutV4.wp_pure_or_zero_l rfl rfl
      apply StdoutV4.wp_pure_const
      apply StdoutV4.wp_pure_or_zero_l rfl rfl
      apply StdoutV4.wp_pure_add rfl rfl
      refine StdoutV4.wp_call_step
        (spec := mcSpec (bufPtr + BitVec.ofNat 64 bufBytes.length) strPtr (bs.take (idx + 1)))
        (argVals := [.int .w64 (bufPtr + BitVec.ofNat 64 bufBytes.length),
          .int .w64 strPtr, .int .w64 (BitVec.ofNat 64 (bs.take (idx + 1)).length)])
        (F := ptsTo (strPtr + BitVec.ofNat 64 (idx + 1)) dq (bs.drop (idx + 1)) ∗
          ptsTo (reentrantPtr + 0x20#64) .full (leBytes64 bufPtr) ∗
          ptsTo (reentrantPtr + 0x18#64) .full (leBytes64 cap) ∗
          ptsTo (reentrantPtr + 0x28#64) .full (leBytes64 (BitVec.ofNat 64 bufBytes.length)) ∗
          ptsTo (reentrantPtr + 0x10#64) .full (leBytes64 0xffffffffffffffff#64) ∗
          ptsTo lockPtr ldq (leBytes64 reentrantPtr) ∗
          ptsToU8 (reentrantPtr + 0x30#64) .full 0#8 ∗
          ptsTo bufPtr .full bufBytes ∗
          ptsToUninit (bufPtr + BitVec.ofNat 64 (bufBytes.length + (bs.take (idx + 1)).length))
            (cap.toNat - (bufBytes.length + (bs.take (idx + 1)).length)) ∗
          stdoutStream outBytes)
        (by simp [ProofLib.V4.envGetList, ProofLib.V4.envGet, hhead_len])
        (hMc (bufPtr + BitVec.ofNat 64 bufBytes.length) strPtr (bs.take (idx + 1)))
        (Entails.trans (by
            rw [hstr_split, bufWriterStdoutBuf_append_memcpy cap bufPtr bufBytes (bs.take (idx + 1))
              (by rw [hhead_len]; omega)]
            sep_perm)
          (sepConj_mono_left _ (hMcPre (bufPtr + BitVec.ofNat 64 bufBytes.length) strPtr (bs.take (idx + 1)))))
        (fun retsMc => ?_)
      refine Entails.trans (sepConj_mono_left _
        (hMcPost (bufPtr + BitVec.ofNat 64 bufBytes.length) strPtr (bs.take (idx + 1)) retsMc)) ?_
      apply StdoutV4.sepConj_pure_elim_l; intro hretsMc; subst hretsMc
      apply StdoutV4.wp_pure_add rfl rfl
      apply StdoutV4.wp_pure_const
      apply StdoutV4.wp_pure_add rfl rfl
      have hbuf_head_len : BitVec.ofNat 64 bufBytes.length + BitVec.ofNat 64 (idx + 1) =
          BitVec.ofNat 64 (bufBytes ++ bs.take (idx + 1)).length := by
        rw [List.length_append, hhead_len, ← BitVec.ofNat_add]
      refine StdoutV4.wp_store_full_step (addr := reentrantPtr + 0x28#64)
        (oldBs := leBytes64 (BitVec.ofNat 64 bufBytes.length))
        (newBs := leBytes64 (BitVec.ofNat 64 (bufBytes ++ bs.take (idx + 1)).length))
        (F := ptsTo (bufPtr + BitVec.ofNat 64 bufBytes.length) .full (bs.take (idx + 1)) ∗
          ptsTo strPtr dq (bs.take (idx + 1)) ∗
          ptsTo (strPtr + BitVec.ofNat 64 (idx + 1)) dq (bs.drop (idx + 1)) ∗
          ptsTo (reentrantPtr + 0x20#64) .full (leBytes64 bufPtr) ∗
          ptsTo (reentrantPtr + 0x18#64) .full (leBytes64 cap) ∗
          ptsTo (reentrantPtr + 0x10#64) .full (leBytes64 0xffffffffffffffff#64) ∗
          ptsTo lockPtr ldq (leBytes64 reentrantPtr) ∗
          ptsToU8 (reentrantPtr + 0x30#64) .full 0#8 ∗
          ptsTo bufPtr .full bufBytes ∗
          ptsToUninit (bufPtr + BitVec.ofNat 64 (bufBytes.length + (bs.take (idx + 1)).length))
            (cap.toNat - (bufBytes.length + (bs.take (idx + 1)).length)) ∗
          stdoutStream outBytes)
        rfl (by simp)
        (by simp [ProofLib.V4.envGet, StdoutV4.encodeLE_w64, hbuf_head_len])
        (by sep_perm) ?_
      -- Merged into block 5: call flush_buf → Block 6 → Block 16
      apply StdoutV4.wp_pure_const
      apply StdoutV4.wp_pure_add rfl rfl
      refine StdoutV4.wp_call_step (spec := flSpec (bufBytes ++ bs.take (idx + 1)))
        (argVals := [.int .w64 (reentrantPtr + 0x18#64)])
        (F := ptsTo strPtr dq (bs.take (idx + 1)) ∗
          ptsTo (strPtr + BitVec.ofNat 64 (idx + 1)) dq (bs.drop (idx + 1)) ∗
          ptsTo (reentrantPtr + 0x10#64) .full (leBytes64 0xffffffffffffffff#64) ∗
          ptsTo lockPtr ldq (leBytes64 reentrantPtr))
        rfl (hFl (bufBytes ++ bs.take (idx + 1)))
        (Entails.trans (by
            dsimp only [bufWriterStdoutFields, ptsToU64]
            simp only [stdout_rl_off_20, stdout_rl_off_28, stdout_rl_off_30]
            rw [← bufWriterStdoutBuf_repack cap bufPtr bufBytes (bs.take (idx + 1)) (by rw [hhead_len]; omega)]
            sep_perm)
          (sepConj_mono_left _ (hFlPre (bufBytes ++ bs.take (idx + 1)) (by rw [List.length_append, hhead_len]; omega))))
        (fun retsFl => ?_)
      refine Entails.trans (sepConj_mono_left _ (hFlPost (bufBytes ++ bs.take (idx + 1)) retsFl)) ?_
      apply StdoutV4.sepConj_pure_elim_l; intro hretsFl; subst hretsFl
      apply StdoutV4.wp_pure_const
      refine StdoutV4.wp_pure_cmp rfl rfl (res := false) (by decide) ?_
      refine StdoutV4.wp_condBr_false_step rfl rfl ?_
      -- Block 7 → Block 18
      apply StdoutV4.wpBlockTerm_unfold_mk rfl
      refine StdoutV4.wp_br_step rfl ?_
      have h18 := lwa_blk18_fit_wp (onExit := onExit) (envCtx := envCtx) (cfg := cfg) (ab := ab)
        (fn := lockWriteAllBounded_l2)
        (Post := fun rets => |==> (let res := Pure.lineWriterStep outBytes bufBytes bs
          ⌜rets = [.int .w64 0#64]⌝ ∗ ptsToU64 lockPtr ldq reentrantPtr ∗ ptsTo strPtr dq bs ∗
          stdoutRefCellWriter reentrantPtr cap bufPtr res.2 ∗ stdoutStream res.1))
        reentrantPtr cap bufPtr strPtr dq (bs.take (idx + 1)) (bs.drop (idx + 1))
        (outBytes ++ (bufBytes ++ bs.take (idx + 1)))
        (ptsTo lockPtr ldq (leBytes64 reentrantPtr) ∗ ptsTo strPtr dq (bs.take (idx + 1)))
        (by rw [htail_len]; omega)
        (hMc bufPtr (strPtr + BitVec.ofNat 64 (idx + 1)) (bs.drop (idx + 1)))
        (by rw [hhead_len]; exact hMcPre bufPtr (strPtr + BitVec.ofNat 64 (idx + 1)) (bs.drop (idx + 1)))
        (by intro r; rw [hhead_len]; exact hMcPost bufPtr (strPtr + BitVec.ofNat 64 (idx + 1)) (bs.drop (idx + 1)) r)
        (by
          rw [hstep, hhead_len]
          refine Entails.trans ?_ (bupd_intro _)
          refine pure_sepConj_intro_left rfl ?_
          rw [hstr_split]; dsimp only [ptsToU64]; sep_perm)
        (b18 := 16) (b19 := 17) (b20 := 18) (b21 := 19) (b23 := 21)
      rw [hhead_len] at h18
      refine Entails.trans ?_ h18
      dsimp only [ptsToU64]; sep_perm

/-! ## 3. Unbounded-From-Empty `<StdoutLock as Write>::write_all` V4 WP Proof -/

public theorem lockWriteAll_fromEmpty_wp {onExit : ProcessOutcome → Prop}
    (lockPtr : BitVec 64) (ldq : Dfrac)
    (reentrantPtr bufPtr strPtr : BitVec 64) (dq : Dfrac)
    (bs outBytes : List (BitVec 8))
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {mrSpec : V4CallSpec SepProp}
    {mcSpec : BitVec 64 → BitVec 64 → List (BitVec 8) → V4CallSpec SepProp}
    {uwSpec : List (BitVec 8) → V4CallSpec SepProp}
    {wacSpec : BitVec 64 → List (BitVec 8) → List (BitVec 8) → V4CallSpec SepProp}
    (hMr : envCtx.calls 0 (ccId_gpr 3 2) mrSpec)
    (hMrPre : ptsTo strPtr dq bs ⊢
      mrSpec.pre [.int .w64 0x0a#64, .int .w64 strPtr, .int .w64 (BitVec.ofNat 64 bs.length)])
    (hMrPost : ∀ rets,
      mrSpec.post [.int .w64 0x0a#64, .int .w64 strPtr, .int .w64 (BitVec.ofNat 64 bs.length)] rets ⊢
      (match Pure.findLastByte bs 0x0a#8 with
       | none => ∃ₛ r1 : BitVec 64, ⌜rets = [.int .w64 0#64, .int .w64 r1]⌝
       | some idx => ⌜rets = [.int .w64 1#64, .int .w64 (BitVec.ofNat 64 idx)]⌝) ∗
        ptsTo strPtr dq bs)
    (hMc : ∀ dst src s, envCtx.calls 1 (ccId_gpr 3 1) (mcSpec dst src s))
    (hMcPre : ∀ dst src s,
      (ptsToUninit dst s.length ∗ ptsTo src dq s) ⊢
      (mcSpec dst src s).pre [.int .w64 dst, .int .w64 src, .int .w64 (BitVec.ofNat 64 s.length)])
    (hMcPost : ∀ dst src s rets,
      (mcSpec dst src s).post [.int .w64 dst, .int .w64 src, .int .w64 (BitVec.ofNat 64 s.length)] rets ⊢
      ⌜rets = [.int .w64 dst]⌝ ∗ ptsTo dst .full s ∗ ptsTo src dq s)
    (hUw : ∀ s, envCtx.calls 3 (ccId_gpr 2 1) (uwSpec s))
    (hUwPre : ∀ s, s.length < syscallErrThreshold.toNat →
      (ptsTo strPtr dq s ∗ stdoutStream outBytes) ⊢
      (uwSpec s).pre [.int .w64 strPtr, .int .w64 (BitVec.ofNat 64 s.length)])
    (hUwPost : ∀ s rets,
      (uwSpec s).post [.int .w64 strPtr, .int .w64 (BitVec.ofNat 64 s.length)] rets ⊢
      ⌜rets = [.int .w64 0#64]⌝ ∗ ptsTo strPtr dq s ∗ stdoutStream (outBytes ++ s))
    (hWac : ∀ sPtr s pre, envCtx.calls 4 (ccId_gpr 3 1) (wacSpec sPtr s pre))
    (hWacPre : ∀ sPtr s pre, 1024 ≤ s.length → s.length < syscallErrThreshold.toNat →
      (bufWriterStdoutFields (reentrantPtr + 0x18#64) 1024#64 bufPtr 0 ∗
        ptsToUninit bufPtr 1024 ∗ ptsTo sPtr dq s ∗ stdoutStream (outBytes ++ pre)) ⊢
      (wacSpec sPtr s pre).pre [.int .w64 (reentrantPtr + 0x18#64), .int .w64 sPtr,
        .int .w64 (BitVec.ofNat 64 s.length)])
    (hWacPost : ∀ sPtr s pre rets,
      (wacSpec sPtr s pre).post [.int .w64 (reentrantPtr + 0x18#64), .int .w64 sPtr,
        .int .w64 (BitVec.ofNat 64 s.length)] rets ⊢
      ⌜rets = [.int .w64 0#64]⌝ ∗
        bufWriterStdoutFields (reentrantPtr + 0x18#64) 1024#64 bufPtr 0 ∗
        ptsToUninit bufPtr 1024 ∗ ptsTo sPtr dq s ∗ stdoutStream ((outBytes ++ pre) ++ s)) :
    (⌜lockPtr.toNat % 8 = 0 ∧ reentrantPtr.toNat % 8 = 0 ∧ reentrantPtr.toNat + 56 ≤ 2 ^ 64 ∧
      bufPtr.toNat + 1024 ≤ 2 ^ 64 ∧ strPtr.toNat + bs.length ≤ 2 ^ 64 ∧
      bs.length < syscallErrThreshold.toNat⌝ ∗
      ptsToU64 lockPtr ldq reentrantPtr ∗ ptsTo strPtr dq bs ∗
      stdoutRefCellWriter reentrantPtr 1024#64 bufPtr [] ∗ stdoutStream outBytes) ⊢
    wpFnTerm arm64V4Arch .erased envCtx cfg lockWriteAllFromEmpty_l2 ab
      (fun rets => |==> (⌜rets = [.int .w64 0#64]⌝ ∗
        ptsToU64 lockPtr ldq reentrantPtr ∗ ptsTo strPtr dq bs ∗
        ∃ₛ (flushed bufAfter : List (BitVec 8)),
          ⌜flushed ++ bufAfter = bs ∧ Pure.LineWriterBufInv 1024 bufAfter⌝ ∗
          stdoutRefCellWriter reentrantPtr 1024#64 bufPtr bufAfter ∗
          stdoutStream (outBytes ++ flushed)))
      (fun _ => ⌜False⌝) (fun out _ => onExit out)
      [.int .w64 lockPtr, .int .w64 strPtr, .int .w64 (BitVec.ofNat 64 bs.length)] := by
  apply pure_sepConj_elim_left
  rintro ⟨_, _, _, _, _, hbs_err⟩
  have hbs_lt : bs.length < 2 ^ 64 := by
    have : syscallErrThreshold.toNat < 2 ^ 64 := by decide
    omega
  -- Block 0 → Block 1 → memrchr
  apply StdoutV4.wpFnTerm_unfold_mk rfl
  refine StdoutV4.wp_load_step (addr := lockPtr) (dq := ldq) (bs := leBytes64 reentrantPtr)
    (F := ptsTo strPtr dq bs ∗ stdoutRefCellWriter reentrantPtr 1024#64 bufPtr [] ∗ stdoutStream outBytes)
    rfl (by simp) (StdoutV4.decodeLE_w64_leBytes64 reentrantPtr) (by dsimp only [ptsToU64]; sep_perm) ?_
  apply StdoutV4.wp_pure_const
  apply StdoutV4.wp_pure_add rfl rfl
  refine StdoutV4.wp_load_step (addr := reentrantPtr + 0x10#64) (dq := .full) (bs := leBytes64 0#64)
    (F := ptsTo lockPtr ldq (leBytes64 reentrantPtr) ∗ ptsTo strPtr dq bs ∗
      bufWriterStdoutFields (reentrantPtr + 0x18#64) 1024#64 bufPtr 0 ∗
      bufWriterStdoutBuf 1024#64 bufPtr [] ∗ stdoutStream outBytes)
    rfl (by simp) (StdoutV4.decodeLE_w64_leBytes64 0#64)
    (by dsimp only [stdoutRefCellWriter, ptsToU64, List.length_nil]; sep_perm) ?_
  apply StdoutV4.wp_pure_const
  refine StdoutV4.wp_pure_cmp rfl rfl (res := false) (by decide) ?_
  refine StdoutV4.wp_condBr_false_step rfl rfl ?_
  apply StdoutV4.wpBlockTerm_unfold_mk rfl
  apply StdoutV4.wp_pure_const
  apply StdoutV4.wp_pure_or_zero_l rfl rfl
  apply StdoutV4.wp_pure_const
  apply StdoutV4.wp_pure_or_zero_l rfl rfl
  apply StdoutV4.wp_pure_const
  apply StdoutV4.wp_pure_const
  apply StdoutV4.wp_pure_add rfl rfl
  refine StdoutV4.wp_store_full_step (addr := reentrantPtr + 0x10#64)
    (oldBs := leBytes64 0#64) (newBs := leBytes64 0xffffffffffffffff#64)
    (F := ptsTo lockPtr ldq (leBytes64 reentrantPtr) ∗ ptsTo strPtr dq bs ∗
      bufWriterStdoutFields (reentrantPtr + 0x18#64) 1024#64 bufPtr 0 ∗
      bufWriterStdoutBuf 1024#64 bufPtr [] ∗ stdoutStream outBytes)
    rfl (by simp) rfl (by sep_perm) ?_
  apply StdoutV4.wp_pure_const
  apply StdoutV4.wp_pure_const
  refine StdoutV4.wp_call_step (spec := mrSpec)
    (argVals := [.int .w64 0x0a#64, .int .w64 strPtr, .int .w64 (BitVec.ofNat 64 bs.length)])
    (F := ptsTo (reentrantPtr + 0x10#64) .full (leBytes64 0xffffffffffffffff#64) ∗
      ptsTo lockPtr ldq (leBytes64 reentrantPtr) ∗
      bufWriterStdoutFields (reentrantPtr + 0x18#64) 1024#64 bufPtr 0 ∗
      bufWriterStdoutBuf 1024#64 bufPtr [] ∗ stdoutStream outBytes)
    rfl hMr
    (Entails.trans (by sep_perm) (sepConj_mono_left _ hMrPre))
    (fun retsMr => ?_)
  refine Entails.trans (sepConj_mono_left _ (hMrPost retsMr)) ?_
  cases hflb : Pure.findLastByte bs 0x0a#8 with
  | none =>
    change ((∃ₛ r1 : BitVec 64, ⌜retsMr = [.int .w64 0#64, .int .w64 r1]⌝) ∗ _) ∗ _ ⊢ _
    rw [sepConj_assoc, sepExists_sepConj_left]
    apply sepExists_elim; intro r1
    apply pure_sepConj_elim_left; intro hretsMr; subst hretsMr
    apply StdoutV4.wp_pure_const
    refine StdoutV4.wp_pure_cmp rfl rfl (res := true) (by decide) ?_
    refine StdoutV4.wp_condBr_true_step rfl rfl ?_
    -- Block 8: bufLen = 0 → Block 12
    apply StdoutV4.wpBlockTerm_unfold_mk rfl
    apply StdoutV4.wp_pure_const
    apply StdoutV4.wp_pure_add rfl rfl
    refine StdoutV4.wp_load_step (addr := reentrantPtr + 0x28#64) (dq := .full) (bs := leBytes64 0#64)
      (F := ptsTo strPtr dq bs ∗
        ptsTo (reentrantPtr + 0x10#64) .full (leBytes64 0xffffffffffffffff#64) ∗
        ptsTo lockPtr ldq (leBytes64 reentrantPtr) ∗
        ptsToU64 (reentrantPtr + 0x18#64) .full 1024#64 ∗
        ptsToU64 (reentrantPtr + 0x20#64) .full bufPtr ∗
        ptsToU8 (reentrantPtr + 0x30#64) .full 0#8 ∗
        bufWriterStdoutBuf 1024#64 bufPtr [] ∗ stdoutStream outBytes)
      rfl (by simp) (StdoutV4.decodeLE_w64_leBytes64 0#64)
      (by dsimp only [bufWriterStdoutFields, ptsToU64]; simp only [stdout_rl_off_20, stdout_rl_off_28, stdout_rl_off_30]; sep_perm) ?_
    apply StdoutV4.wp_pure_const
    refine StdoutV4.wp_pure_cmp rfl rfl (res := true) (by decide) ?_
    refine StdoutV4.wp_condBr_true_step rfl rfl ?_
    by_cases hlt1024 : bs.length < 1024
    · have hinv_bs : Pure.LineWriterBufInv 1024 bs := by
        have h := Pure.lineWriterStep_preserves_inv (cap := 1024) (outBytes := outBytes) (bufBytes := [])
          (bs := bs) (Pure.LineWriterBufInv_init 1024) (by simp; omega)
        rwa [Pure.lineWriterStep_of_none hflb, List.nil_append] at h
      have h12 := lwa_blk12_fit_wp (onExit := onExit) (envCtx := envCtx) (cfg := cfg) (ab := ab)
        (fn := lockWriteAllFromEmpty_l2)
        (Post := fun rets => |==> (⌜rets = [.int .w64 0#64]⌝ ∗
          ptsToU64 lockPtr ldq reentrantPtr ∗ ptsTo strPtr dq bs ∗
          ∃ₛ (flushed bufAfter : List (BitVec 8)),
            ⌜flushed ++ bufAfter = bs ∧ Pure.LineWriterBufInv 1024 bufAfter⌝ ∗
            stdoutRefCellWriter reentrantPtr 1024#64 bufPtr bufAfter ∗
            stdoutStream (outBytes ++ flushed)))
        reentrantPtr 1024#64 bufPtr strPtr dq bs [] outBytes
        (ptsToU64 lockPtr ldq reentrantPtr) (by simp; exact hlt1024)
        (hMc bufPtr strPtr bs)
        (by simpa [BitVec.add_zero] using hMcPre bufPtr strPtr bs)
        (by intro r; simpa [BitVec.add_zero] using hMcPost bufPtr strPtr bs r)
        (by
          refine Entails.trans ?_ (bupd_intro _)
          refine pure_sepConj_intro_left rfl ?_
          refine Entails.trans (by rw [List.nil_append, List.append_nil]; sep_perm : _ ⊢
            ptsToU64 lockPtr ldq reentrantPtr ∗ ptsTo strPtr dq bs ∗
            (stdoutRefCellWriter reentrantPtr 1024#64 bufPtr bs ∗ stdoutStream (outBytes ++ []))) ?_
          refine sepConj_mono_right _ (sepConj_mono_right _ ?_)
          refine Entails.trans ?_ (sepExists_intro _ [])
          refine Entails.trans ?_ (sepExists_intro _ bs)
          refine pure_sepConj_intro_left ⟨rfl, hinv_bs⟩ Entails.rfl)
        (b12 := 7) (b13 := 8) (b20 := 15) (b21 := 16) (b23 := 18)
      refine Entails.trans ?_ h12
      dsimp only [bufWriterStdoutFields, ptsToU64]
      simp only [stdout_rl_off_20, stdout_rl_off_28, stdout_rl_off_30]; sep_perm
    · have hge1024 : 1024 ≤ bs.length := by omega
      -- Block 12: uge(bs.length, 1024) = true → Block 23 (write_all_cold)
      apply StdoutV4.wpBlockTerm_unfold_mk rfl
      apply StdoutV4.wp_pure_const
      apply StdoutV4.wp_pure_add rfl rfl
      refine StdoutV4.wp_load_step (addr := reentrantPtr + 0x18#64) (dq := .full) (bs := leBytes64 1024#64)
        (F := ptsTo (reentrantPtr + 0x28#64) .full (leBytes64 0#64) ∗ ptsTo strPtr dq bs ∗
          ptsTo (reentrantPtr + 0x10#64) .full (leBytes64 0xffffffffffffffff#64) ∗
          ptsTo lockPtr ldq (leBytes64 reentrantPtr) ∗
          ptsToU64 (reentrantPtr + 0x20#64) .full bufPtr ∗
          ptsToU8 (reentrantPtr + 0x30#64) .full 0#8 ∗
          bufWriterStdoutBuf 1024#64 bufPtr [] ∗ stdoutStream outBytes)
        rfl (by simp) (StdoutV4.decodeLE_w64_leBytes64 1024#64) (by dsimp only [ptsToU64]; sep_perm) ?_
      apply StdoutV4.wp_pure_sub rfl rfl
      refine StdoutV4.wp_pure_cmp rfl rfl (res := true)
        (uge_true_of_le (by rw [BitVec.sub_zero, bv_ofNat_lt hbs_lt]; exact hge1024)) ?_
      refine StdoutV4.wp_condBr_true_step rfl rfl ?_
      refine Entails.trans ?_ (lwa_blk23_wp reentrantPtr 1024#64 bufPtr strPtr dq bs outBytes
        (ptsToU64 lockPtr ldq reentrantPtr)
        (hWac strPtr bs []) (by simpa [List.append_nil] using hWacPre strPtr bs [] hge1024 hbs_err)
        (by intro rets; simpa [List.append_nil] using hWacPost strPtr bs [] rets)
        (by
          refine Entails.trans ?_ (bupd_intro _)
          refine pure_sepConj_intro_left rfl ?_
          refine Entails.trans (by sep_perm : _ ⊢
            ptsToU64 lockPtr ldq reentrantPtr ∗ ptsTo strPtr dq bs ∗
            (ptsToU64 (reentrantPtr + 0x10#64) .full 0#64 ∗
              bufWriterStdoutFields (reentrantPtr + 0x18#64) 1024#64 bufPtr 0 ∗
              ptsToUninit bufPtr 1024 ∗ stdoutStream (outBytes ++ bs))) ?_
          refine sepConj_mono_right _ (sepConj_mono_right _ ?_)
          refine Entails.trans ?_ (sepExists_intro _ bs)
          refine Entails.trans ?_ (sepExists_intro _ [])
          refine pure_sepConj_intro_left ⟨List.append_nil bs, Pure.LineWriterBufInv_init 1024⟩ ?_
          dsimp only [stdoutRefCellWriter, bufWriterStdoutBuf, List.length_nil]
          simp only [ptsTo_nil, emp_sepConj, BitVec.add_zero]
          rw [show (1024#64 : BitVec 64).toNat - 0 = 1024 from rfl]; sep_perm))
      dsimp only [bufWriterStdoutFields, bufWriterStdoutBuf, ptsToU64, List.length_nil]
      simp only [stdout_rl_off_20, stdout_rl_off_28, stdout_rl_off_30, ptsTo_nil, emp_sepConj, BitVec.add_zero]
      rw [show (1024#64 : BitVec 64).toNat - 0 = 1024 from rfl]; sep_perm
  | some idx =>
    apply StdoutV4.sepConj_pure_elim_l; intro hretsMr; subst hretsMr
    have hidx_lt : idx < bs.length := (Pure.findLastByte_some_props hflb).1
    have hhead_len : (bs.take (idx + 1)).length = idx + 1 := by rw [List.length_take]; omega
    have htail_len : (bs.drop (idx + 1)).length = bs.length - (idx + 1) := by rw [List.length_drop]
    have hstr_split : ptsTo strPtr dq bs =
        (ptsTo strPtr dq (bs.take (idx + 1)) ∗
          ptsTo (strPtr + BitVec.ofNat 64 (idx + 1)) dq (bs.drop (idx + 1))) := by
      have h := ptsTo_append (addr := strPtr) (dq := dq)
        (bs1 := bs.take (idx + 1)) (bs2 := bs.drop (idx + 1)) (by rw [hhead_len, htail_len]; omega)
      rw [List.take_append_drop, hhead_len] at h; exact h
    have hidx_add1 : BitVec.ofNat 64 idx + 1#64 = BitVec.ofNat 64 (idx + 1) := by
      rw [← BitVec.ofNat_add]
    have htail_sub : BitVec.ofNat 64 bs.length - BitVec.ofNat 64 (idx + 1) =
        BitVec.ofNat 64 (bs.drop (idx + 1)).length := by
      rw [htail_len]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [bv_ofNat_lt hbs_lt, bv_ofNat_lt (by omega)]; omega)),
        bv_ofNat_lt hbs_lt, bv_ofNat_lt (by omega), bv_ofNat_lt (by omega)]
    apply StdoutV4.wp_pure_const
    refine StdoutV4.wp_pure_cmp rfl rfl (res := false) (by decide) ?_
    refine StdoutV4.wp_condBr_false_step rfl rfl ?_
    -- Block 2 → Block 3 (bufLen = 0) → Block 14 (unixStdoutWriteAll head) → Block 18
    apply StdoutV4.wpBlockTerm_unfold_mk rfl
    apply StdoutV4.wp_pure_const
    apply StdoutV4.wp_pure_add rfl rfl
    apply StdoutV4.wp_pure_sub rfl rfl
    refine StdoutV4.wp_pure_cmp rfl rfl (res := false)
      (by
        change decide ((BitVec.ofNat 64 bs.length).toNat < (BitVec.ofNat 64 idx + 1#64).toNat) = false
        rw [hidx_add1, bv_ofNat_lt hbs_lt, bv_ofNat_lt (by omega)]
        exact decide_eq_false (by omega)) ?_
    refine StdoutV4.wp_condBr_false_step rfl
      (argVals := [.int .w64 (BitVec.ofNat 64 (bs.drop (idx + 1)).length),
        .int .w64 strPtr, .int .w64 (BitVec.ofNat 64 (idx + 1)), .int .w64 reentrantPtr])
      (by simp [ProofLib.V4.envGetList, ProofLib.V4.envGet, hidx_add1, htail_sub]) ?_
    apply StdoutV4.wpBlockTerm_unfold_mk rfl
    apply StdoutV4.wp_pure_const
    apply StdoutV4.wp_pure_add rfl rfl
    refine StdoutV4.wp_load_step (addr := reentrantPtr + 0x28#64) (dq := .full) (bs := leBytes64 0#64)
      (F := ptsTo strPtr dq bs ∗
        ptsTo (reentrantPtr + 0x10#64) .full (leBytes64 0xffffffffffffffff#64) ∗
        ptsTo lockPtr ldq (leBytes64 reentrantPtr) ∗
        ptsToU64 (reentrantPtr + 0x18#64) .full 1024#64 ∗
        ptsToU64 (reentrantPtr + 0x20#64) .full bufPtr ∗
        ptsToU8 (reentrantPtr + 0x30#64) .full 0#8 ∗
        bufWriterStdoutBuf 1024#64 bufPtr [] ∗ stdoutStream outBytes)
      rfl (by simp) (StdoutV4.decodeLE_w64_leBytes64 0#64)
      (by dsimp only [bufWriterStdoutFields, ptsToU64]; simp only [stdout_rl_off_20, stdout_rl_off_28, stdout_rl_off_30]; sep_perm) ?_
    apply StdoutV4.wp_pure_const
    refine StdoutV4.wp_pure_cmp rfl rfl (res := true) (by decide) ?_
    refine StdoutV4.wp_condBr_true_step rfl rfl ?_
    apply StdoutV4.wpBlockTerm_unfold_mk rfl
    apply StdoutV4.wp_pure_const
    apply StdoutV4.wp_pure_or_zero_l rfl rfl
    apply StdoutV4.wp_pure_const
    apply StdoutV4.wp_pure_or_zero_l rfl rfl
    refine StdoutV4.wp_call_step (spec := uwSpec (bs.take (idx + 1)))
      (argVals := [.int .w64 strPtr, .int .w64 (BitVec.ofNat 64 (bs.take (idx + 1)).length)])
      (F := ptsTo (strPtr + BitVec.ofNat 64 (idx + 1)) dq (bs.drop (idx + 1)) ∗
        ptsTo (reentrantPtr + 0x28#64) .full (leBytes64 0#64) ∗
        ptsTo (reentrantPtr + 0x10#64) .full (leBytes64 0xffffffffffffffff#64) ∗
        ptsTo lockPtr ldq (leBytes64 reentrantPtr) ∗
        ptsToU64 (reentrantPtr + 0x18#64) .full 1024#64 ∗
        ptsToU64 (reentrantPtr + 0x20#64) .full bufPtr ∗
        ptsToU8 (reentrantPtr + 0x30#64) .full 0#8 ∗
        bufWriterStdoutBuf 1024#64 bufPtr [])
      (by simp [ProofLib.V4.envGetList, ProofLib.V4.envGet, hhead_len])
      (hUw (bs.take (idx + 1)))
      (Entails.trans (by rw [hstr_split]; sep_perm)
        (sepConj_mono_left _ (hUwPre (bs.take (idx + 1)) (by rw [hhead_len]; omega))))
      (fun retsUw => ?_)
    refine Entails.trans (sepConj_mono_left _ (hUwPost (bs.take (idx + 1)) retsUw)) ?_
    apply StdoutV4.sepConj_pure_elim_l; intro hretsUw; subst hretsUw
    apply StdoutV4.wp_pure_const
    refine StdoutV4.wp_pure_cmp rfl rfl (res := true) (by decide) ?_
    refine StdoutV4.wp_condBr_true_step rfl rfl ?_
    by_cases htail_lt : (bs.drop (idx + 1)).length < 1024
    · have hinv_suf : Pure.LineWriterBufInv 1024 (bs.drop (idx + 1)) := by
        have h := Pure.lineWriterStep_preserves_inv (cap := 1024) (outBytes := outBytes) (bufBytes := [])
          (bs := bs.drop (idx + 1)) (Pure.LineWriterBufInv_init 1024) (by simp; omega)
        have hno_nl : Pure.findLastByte (bs.drop (idx + 1)) 0x0a#8 = none := by
          have ⟨_, _, hnone⟩ := Pure.findLastByte_some_props hflb
          apply Pure.findLastByteUpTo_eq_none_of_forall_ne
          intro b hb
          rw [List.mem_iff_getElem] at hb
          rcases hb with ⟨j, hj, rfl⟩
          rw [List.getElem_drop]
          exact hnone (idx + 1 + j) (by rw [List.length_drop] at hj; omega) (by omega)
        rwa [Pure.lineWriterStep_of_none hno_nl, List.nil_append] at h
      have h18 := lwa_blk18_fit_wp (onExit := onExit) (envCtx := envCtx) (cfg := cfg) (ab := ab)
        (fn := lockWriteAllFromEmpty_l2)
        (Post := fun rets => |==> (⌜rets = [.int .w64 0#64]⌝ ∗
          ptsToU64 lockPtr ldq reentrantPtr ∗ ptsTo strPtr dq bs ∗
          ∃ₛ (flushed bufAfter : List (BitVec 8)),
            ⌜flushed ++ bufAfter = bs ∧ Pure.LineWriterBufInv 1024 bufAfter⌝ ∗
            stdoutRefCellWriter reentrantPtr 1024#64 bufPtr bufAfter ∗
            stdoutStream (outBytes ++ flushed)))
        reentrantPtr 1024#64 bufPtr strPtr dq (bs.take (idx + 1)) (bs.drop (idx + 1))
        (outBytes ++ bs.take (idx + 1))
        (ptsTo lockPtr ldq (leBytes64 reentrantPtr) ∗ ptsTo strPtr dq (bs.take (idx + 1)))
        htail_lt
        (hMc bufPtr (strPtr + BitVec.ofNat 64 (idx + 1)) (bs.drop (idx + 1)))
        (by rw [hhead_len]; exact hMcPre bufPtr (strPtr + BitVec.ofNat 64 (idx + 1)) (bs.drop (idx + 1)))
        (by intro r; rw [hhead_len]; exact hMcPost bufPtr (strPtr + BitVec.ofNat 64 (idx + 1)) (bs.drop (idx + 1)) r)
        (by
          rw [hhead_len]
          refine Entails.trans ?_ (bupd_intro _)
          refine pure_sepConj_intro_left rfl ?_
          refine Entails.trans (by rw [hstr_split]; dsimp only [ptsToU64]; sep_perm : _ ⊢
            ptsToU64 lockPtr ldq reentrantPtr ∗ ptsTo strPtr dq bs ∗
            (stdoutRefCellWriter reentrantPtr 1024#64 bufPtr (bs.drop (idx + 1)) ∗
              stdoutStream (outBytes ++ bs.take (idx + 1)))) ?_
          refine sepConj_mono_right _ (sepConj_mono_right _ ?_)
          refine Entails.trans ?_ (sepExists_intro _ (bs.take (idx + 1)))
          refine Entails.trans ?_ (sepExists_intro _ (bs.drop (idx + 1)))
          exact pure_sepConj_intro_left ⟨List.take_append_drop _ _, hinv_suf⟩ Entails.rfl)
        (b18 := 13) (b19 := 14) (b20 := 15) (b21 := 16) (b23 := 18)
      rw [hhead_len] at h18
      refine Entails.trans ?_ h18
      dsimp only [bufWriterStdoutFields, ptsToU64]
      simp only [stdout_rl_off_20, stdout_rl_off_28, stdout_rl_off_30]; sep_perm
    · have htail_ge : 1024 ≤ (bs.drop (idx + 1)).length := by omega
      have htail_err : (bs.drop (idx + 1)).length < syscallErrThreshold.toNat := by rw [htail_len]; omega
      -- Block 18: uge(tailLen, 1024) = true → Block 23 (write_all_cold on tail)
      apply StdoutV4.wpBlockTerm_unfold_mk rfl
      apply StdoutV4.wp_pure_const
      apply StdoutV4.wp_pure_add rfl rfl
      refine StdoutV4.wp_load_step (addr := reentrantPtr + 0x18#64) (dq := .full) (bs := leBytes64 1024#64)
        (F := ptsTo strPtr dq (bs.take (idx + 1)) ∗
          stdoutStream (outBytes ++ bs.take (idx + 1)) ∗
          ptsTo (strPtr + BitVec.ofNat 64 (idx + 1)) dq (bs.drop (idx + 1)) ∗
          ptsTo (reentrantPtr + 0x28#64) .full (leBytes64 0#64) ∗
          ptsTo (reentrantPtr + 0x10#64) .full (leBytes64 0xffffffffffffffff#64) ∗
          ptsTo lockPtr ldq (leBytes64 reentrantPtr) ∗
          ptsToU64 (reentrantPtr + 0x20#64) .full bufPtr ∗
          ptsToU8 (reentrantPtr + 0x30#64) .full 0#8 ∗
          bufWriterStdoutBuf 1024#64 bufPtr [])
        rfl (by simp) (StdoutV4.decodeLE_w64_leBytes64 1024#64) (by dsimp only [ptsToU64]; sep_perm) ?_
      apply StdoutV4.wp_pure_const
      apply StdoutV4.wp_pure_add rfl rfl
      refine StdoutV4.wp_load_step (addr := reentrantPtr + 0x28#64) (dq := .full) (bs := leBytes64 0#64)
        (F := ptsTo (reentrantPtr + 0x18#64) .full (leBytes64 1024#64) ∗
          ptsTo strPtr dq (bs.take (idx + 1)) ∗
          stdoutStream (outBytes ++ bs.take (idx + 1)) ∗
          ptsTo (strPtr + BitVec.ofNat 64 (idx + 1)) dq (bs.drop (idx + 1)) ∗
          ptsTo (reentrantPtr + 0x10#64) .full (leBytes64 0xffffffffffffffff#64) ∗
          ptsTo lockPtr ldq (leBytes64 reentrantPtr) ∗
          ptsToU64 (reentrantPtr + 0x20#64) .full bufPtr ∗
          ptsToU8 (reentrantPtr + 0x30#64) .full 0#8 ∗
          bufWriterStdoutBuf 1024#64 bufPtr [])
        rfl (by simp) (StdoutV4.decodeLE_w64_leBytes64 0#64) (by sep_perm) ?_
      apply StdoutV4.wp_pure_add rfl rfl
      apply StdoutV4.wp_pure_sub rfl rfl
      refine StdoutV4.wp_pure_cmp rfl rfl (res := true)
        (uge_true_of_le (by
          rw [BitVec.sub_zero, bv_ofNat_lt (n := (bs.drop (idx + 1)).length) (by rw [htail_len]; omega)]
          exact htail_ge)) ?_
      refine StdoutV4.wp_condBr_true_step rfl rfl ?_
      refine Entails.trans ?_ (lwa_blk23_wp reentrantPtr 1024#64 bufPtr
        (strPtr + BitVec.ofNat 64 (idx + 1)) dq (bs.drop (idx + 1)) (outBytes ++ bs.take (idx + 1))
        (ptsToU64 lockPtr ldq reentrantPtr ∗ ptsTo strPtr dq (bs.take (idx + 1)))
        (hWac (strPtr + BitVec.ofNat 64 (idx + 1)) (bs.drop (idx + 1)) (bs.take (idx + 1)))
        (hWacPre (strPtr + BitVec.ofNat 64 (idx + 1)) (bs.drop (idx + 1)) (bs.take (idx + 1)) htail_ge htail_err)
        (hWacPost (strPtr + BitVec.ofNat 64 (idx + 1)) (bs.drop (idx + 1)) (bs.take (idx + 1)))
        (by
          refine Entails.trans ?_ (bupd_intro _)
          refine pure_sepConj_intro_left rfl ?_
          have hout_eq : outBytes ++ bs.take (idx + 1) ++ bs.drop (idx + 1) = outBytes ++ bs := by
            rw [List.append_assoc, List.take_append_drop]
          rw [hout_eq]
          refine Entails.trans (by rw [hstr_split]; sep_perm : _ ⊢
            ptsToU64 lockPtr ldq reentrantPtr ∗ ptsTo strPtr dq bs ∗
            (ptsToU64 (reentrantPtr + 0x10#64) .full 0#64 ∗
              bufWriterStdoutFields (reentrantPtr + 0x18#64) 1024#64 bufPtr 0 ∗
              ptsToUninit bufPtr 1024 ∗ stdoutStream (outBytes ++ bs))) ?_
          refine sepConj_mono_right _ (sepConj_mono_right _ ?_)
          refine Entails.trans ?_ (sepExists_intro _ bs)
          refine Entails.trans ?_ (sepExists_intro _ [])
          refine pure_sepConj_intro_left ⟨List.append_nil bs, Pure.LineWriterBufInv_init 1024⟩ ?_
          dsimp only [stdoutRefCellWriter, bufWriterStdoutBuf, List.length_nil]
          simp only [ptsTo_nil, emp_sepConj, BitVec.add_zero]
          rw [show (1024#64 : BitVec 64).toNat - 0 = 1024 from rfl]; sep_perm))
      dsimp only [bufWriterStdoutFields, bufWriterStdoutBuf, ptsToU64, List.length_nil]
      simp only [stdout_rl_off_20, stdout_rl_off_28, stdout_rl_off_30, ptsTo_nil, emp_sepConj, BitVec.add_zero]
      rw [show (1024#64 : BitVec 64).toNat - 0 = 1024 from rfl]; sep_perm

end VerifiedLibraries.RustStd
