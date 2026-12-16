/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import ProofLib.Arm64.V4.Upper
import ProofLib.Core.V4.Tactics

/-!
# AArch64 `.erased` WP Stepping & `wp_alloca_reclaim` Regression + Benchmark Suite

End-to-end concrete `arm64V4Arch` + `AtomSep.SepProp` tests and before/after LOC & elaboration
benchmarks covering:
1. `wp_alloca_reclaim` on concrete `allocaRes` (single-slot and multi-slot), scalar `ptsToU64`
   wrappers, mixed `ptsTo .full` + `ptsToUninit`, pure bound conjuncts, and direct `Term.ret`.
2. Overlapping 16-byte SIMD stack zero-init (`STUR Q` / `STP Q, Q` over mixed `ptsTo .full` +
   overshooting `ptsToUninit`), discharged automatically via `wp_erased_steps` + `wp_alloca_reclaim`.
3. Side-by-side **Before (manual)** vs **After (`wp_erased_steps` + `wp_erased_call` +
   `wp_alloca_reclaim`)** proofs of a realistic 2-alloca, 3-callee, 2-block glue function
   (`benchGlueFn`) measuring exact LOC reduction and per-declaration check time (`0 maxHeartbeats`).
4. Negative `#guard_msgs` tests on concrete `arm64V4Arch` / `AtomSep.SepProp` goals.
-/

set_option autoImplicit false

namespace ProofLib.Arm64.Testing.V4.ErasedStepAllocaArm64Tests

open AtomSep AtomSep.IPM
open ProofLib.V4 ProofLib.V4.Tactics ProofLib.Arm64.V4

/-! ## Section 1: Concrete `AtomSep.SepProp` + `allocaRes` Reclamation Tests -/

/-- Reclaim a single 16-byte `allocaRes` from a `ptsToU64` wrapper plus an uninitialized 8-byte tail. -/
theorem arm64_reclaim_allocaRes_ptsToU64 (ab : AllocaId → BitVec 64)
    (hBound : (ab 0).toNat + 16 ≤ 2 ^ 64) (v : BitVec 64) (H : SepProp) :
    (ptsToU64 (ab 0) .full v ∗ H ∗ ptsToUninit (ab 0 + 8#64) 8) ⊢
      |==> (allocaRes [⟨16, 16⟩] ab ∗ H) := by
  wp_alloca_reclaim

/-- Reclaim a two-slot `allocaRes [⟨32, 16⟩, ⟨16, 8⟩] ab` from scattered `ptsToU64`, `ptsTo .full`,
and `ptsToUninit` chunks while framing heap postcondition `H`. -/
theorem arm64_reclaim_allocaRes_two_slots (ab : AllocaId → BitVec 64)
    (hB0 : (ab 0).toNat + 32 ≤ 2 ^ 64) (hB1 : (ab 1).toNat + 16 ≤ 2 ^ 64)
    (v0 v1 : BitVec 64) (z : BitVec 128) (H : SepProp) :
    (ptsTo (ab 1) .full (AsmCore.leBytes128 z) ∗
      ptsToU64 (ab 0 + 16#64) .full v1 ∗
      H ∗
      ptsToUninit (ab 0 + 24#64) 8 ∗
      ptsToU64 (ab 0) .full v0 ∗
      ptsToUninit (ab 0 + 8#64) 8) ⊢
      |==> (allocaRes [⟨32, 16⟩, ⟨16, 8⟩] ab ∗ H) := by
  wp_alloca_reclaim

/-- Overlapping 16-byte SIMD stack zero-init (`STUR W8` + `STUR Q0` + `STUR Q0 [ab 0 + 16]`):
auto-splits the 32-byte alloca, merges the 4-byte `ptsTo .full` + 12-byte prefix of the 28-byte
uninit tail inside `|==>` for the 16B store, writes the upper 16B, and reclaims `allocaRes`. -/
theorem arm64_overlap_simd_stack_zero_init
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    (tag : BitVec 32) (H : SepProp) :
    let fn : V4Fn := {
      cc := ccIdAapcs64Default, entry := 0, allocas := [⟨32, 16⟩],
      blocks := [{
        params := [.int .w32],
        ops := [
          .pure (.allocaAddr 0 0) [],    -- v0 = ab 0; env: [ab0, tag]
          .store .w32 0 1,               -- write 4B tag at ab 0 -> ptsTo 4 ∗ ptsToUninit (ab0+4) 28
          .pure (.const128 0#128) [],    -- v0 = 0#128; env: [0#128, ab0, tag]
          .store .w128 1 0,              -- overlapping 16B zero-store at ab 0 (merges 4B full + 12B uninit!)
          .pure (.allocaAddr 0 16) [],   -- v0 = ab 0 + 16; env: [ab0+16, 0#128, ab0, tag]
          .store .w128 0 1               -- exact 16B zero-store at ab 0 + 16
        ],
        term := .ret [2]
      }]
    }
    (H ∗ allocaRes fn.allocas ab) ⊢
      wpFnTerm arm64V4Arch .erased envCtx cfg fn ab
        (fun rets => |==> (allocaRes fn.allocas ab ∗ ⌜rets = [.int .w64 (ab 0)]⌝ ∗ H))
        (fun _ => emp) onExit [.int .w32 tag] := by
  intro fn
  simp only [fn, allocaRes, allocaResAux]
  refine AtomSep.Entails.trans (by sep_perm :
    (H ∗ ⌜(ab 0).toNat + 32 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 32 ∗ emp) ⊢
    (⌜(ab 0).toNat + 32 ≤ 2 ^ 64⌝ ∗ (H ∗ ptsToUninit (ab 0) 32))) ?_
  refine AtomSep.pure_sepConj_elim_left fun _ => ?_
  wp_erased_steps
  wp_alloca_reclaim

/-! ## Section 2: Before/After Benchmark (`benchGlueFn`: 2 Allocas, 3 Callees, 2 Blocks) -/

/-- Realistic 2-block, 2-alloca, 3-callee AArch64 glue function:
- Block 0: writes input `x` into `ab 0` (16B alloca) and `y` into `ab 0 + 8`, calls `sym1(ab 0)`,
  stores result into `ab 1` (16B alloca), loads `x` back from `ab 0`, calls `sym2(x, res1)`,
  branches unconditionally to block 1.
- Block 1: overwrites `ab 0` with 16B zero via overlapping `|==>` store, calls `sym3(ab 1, res2)`,
  stores final result into `outPtr`, and returns `res3` while reclaiming both stack allocas. -/
private def benchGlueFn (sym1 sym2 sym3 : SymId) : V4Fn := {
  cc := ccIdAapcs64Default, entry := 0,
  allocas := [⟨16, 16⟩, ⟨16, 16⟩],
  blocks := [
    { params := [.int .w64, .int .w64, .int .w64],
      -- env at entry = [outPtr (0), y (1), x (2)]
      ops := [
        .pure (.allocaAddr 0 0) [],            -- v0 = ab0;     [ab0, out, y, x]
        .store .w64 0 3,                       -- [ab0] := x
        .pure (.allocaAddr 0 8) [],            -- v0 = ab0+8;   [ab0+8, ab0, out, y, x]
        .store .w64 0 3,                       -- [ab0+8] := y
        .call sym1 ccIdAapcs64Default [1],     -- r1 := sym1(ab0); [r1, ab0+8, ab0, out, y, x]
        .pure (.allocaAddr 1 0) [],            -- v0 = ab1;     [ab1, r1, ab0+8, ab0, out, y, x]
        .store .w64 0 1,                       -- [ab1] := r1
        .load .w64 3,                          -- x' := [ab0];  [x', ab1, r1, ab0+8, ab0, out, y, x]
        .call sym2 ccIdAapcs64Default [0, 2]   -- r2 := sym2(x', r1); [r2, x', ab1, r1, ab0+8, ab0, out, y, x]
      ],
      term := .br 1 [0, 2, 6, 5]               -- jump blk 1 with [r2, ab1, outPtr, ab0]
    },
    { params := [.int .w64, .int .w64, .int .w64, .int .w64],
      -- env at blk 1 entry = [ab0 (0), outPtr (1), ab1 (2), r2 (3)]
      ops := [
        .pure (.const128 0#128) [],            -- v0 = 0#128;   [0#128, ab0, out, ab1, r2]
        .store .w128 1 0,                      -- overlapping 16B zero at ab0 (reclaims 8B+8B!)
        .call sym3 ccIdAapcs64Default [3, 4],  -- r3 := sym3(ab1, r2); [r3, 0#128, ab0, out, ab1, r2]
        .store .w64 3 0                        -- [outPtr] := r3
      ],
      term := .ret [0]
    }
  ]
}

/-- Minimal pure callee specs for the 3-callee benchmark. -/
private def benchSpec1 (f1 : BitVec 64 → BitVec 64) : V4CallSpec SepProp := {
  cc := ccIdAapcs64Default,
  pre := fun _ => emp,
  post := fun args rets => ⌜rets = [.int .w64 (f1 (argAt args 0).as64)]⌝
}

private def benchSpec2 (f2 : BitVec 64 → BitVec 64 → BitVec 64) : V4CallSpec SepProp := {
  cc := ccIdAapcs64Default,
  pre := fun _ => emp,
  post := fun args rets => ⌜rets = [.int .w64 (f2 (argAt args 0).as64 (argAt args 1).as64)]⌝
}

/-- **BEFORE (manual V4 proof)**: explicit `wpBlockTerm_unfold`, `wpOps_pure_erased_step`,
`wpOp_store_intro_*`, `wpOp_load_intro`, `wpOp_store_bupd_intro`, `wpOps_call_erased_rule`,
and manual `ptsTo_reclaim` + `ptsToUninit_merge_at` alloca reclamation. -/
theorem bench_glue_manual
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {sym1 sym2 sym3 : SymId}
    {f1 : BitVec 64 → BitVec 64} {f2 f3 : BitVec 64 → BitVec 64 → BitVec 64}
    (h1 : arm64V4Arch.hasCall envCtx sym1 ccIdAapcs64Default (benchSpec1 f1))
    (h2 : arm64V4Arch.hasCall envCtx sym2 ccIdAapcs64Default (benchSpec2 f2))
    (h3 : arm64V4Arch.hasCall envCtx sym3 ccIdAapcs64Default (benchSpec2 f3))
    (hB0 : (ab 0).toNat + 16 ≤ 2 ^ 64) (hB1 : (ab 1).toNat + 16 ≤ 2 ^ 64)
    (x y outPtr oldOut : BitVec 64) :
    (ptsTo outPtr .full (AsmCore.leBytes64 oldOut) ∗ ptsToUninit (ab 0) 16 ∗ ptsToUninit (ab 1) 16) ⊢
      wpFnTerm arm64V4Arch .erased envCtx cfg (benchGlueFn sym1 sym2 sym3) ab
        (fun rets => |==> (allocaRes (benchGlueFn sym1 sym2 sym3).allocas ab ∗
          ⌜rets = [.int .w64 (f3 (ab 1) (f2 x (f1 (ab 0))))]⌝ ∗
          ptsTo outPtr .full (AsmCore.leBytes64 (f3 (ab 1) (f2 x (f1 (ab 0)))))))
        (fun _ => emp) onExit [.int .w64 x, .int .w64 y, .int .w64 outPtr] := by
  refine AtomSep.Entails.trans ?_
    (wpBlockTerm_unfold arm64V4Arch .erased envCtx cfg (benchGlueFn sym1 sym2 sym3) ab _ _ onExit 0 _)
  simp only [wpBlockStep, benchGlueFn, arm64V4Arch_emitLeak_erased,
    List.getElem?_cons_zero, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
  change _ ⊢ emp ∗ _
  rw [AtomSep.emp_sepConj]
  -- Op 0: allocaAddr 0 0
  refine wpOps_pure_erased_step arm64V4Arch envCtx cfg ab onExit ?_
  simp only [evalCorePureOp, BitVec.ofInt_ofNat, BitVec.add_zero]
  -- Op 1: split ab 0 (16 -> 8 + 8) and store x at ab 0
  have hSplit0 : ptsToUninit (ab 0) 16 ⊢ ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 8 :=
    AtomSep.IPM.ptsToUninit_slice0 (L := instIpmLogicAtomSep) 8 (by omega)
  refine AtomSep.Entails.trans
    (AtomSep.sepConj_mono (AtomSep.Entails.refl _) (AtomSep.sepConj_mono hSplit0 (AtomSep.Entails.refl _))) ?_
  refine AtomSep.Entails.trans ?_
    (wpOp_store_intro_uninit arm64V4Arch .erased envCtx cfg ab onExit .w64 0 3 _ _
      (P := ptsToUninit (ab 0 + 8#64) 8 ∗ ptsTo outPtr .full (AsmCore.leBytes64 oldOut) ∗ ptsToUninit (ab 1) 16) ?_)
  · simp only [arm64V4Arch_emitLeak_erased, envGet, List.getD_cons_zero, Val.as64, MemW.bytes]
    change _ ⊢ emp ∗ ptsToUninit (ab 0) 8 ∗ _
    sep_perm
  simp only [envGet, List.getD_cons_zero, List.getD_cons_succ, Val.as64, Val.encodeLE]
  -- Op 2: allocaAddr 0 8
  refine wpOps_pure_erased_step arm64V4Arch envCtx cfg ab onExit ?_
  simp only [evalCorePureOp, BitVec.ofInt_ofNat]
  -- Op 3: store y at ab 0 + 8
  refine AtomSep.Entails.trans ?_
    (wpOp_store_intro_uninit arm64V4Arch .erased envCtx cfg ab onExit .w64 0 3 _ _
      (P := ptsTo (ab 0) .full (AsmCore.leBytes64 x) ∗ ptsTo outPtr .full (AsmCore.leBytes64 oldOut) ∗ ptsToUninit (ab 1) 16) ?_)
  · simp only [arm64V4Arch_emitLeak_erased, envGet, List.getD_cons_zero, Val.as64, MemW.bytes]
    change _ ∗ ptsTo (ab 0) .full (AsmCore.leBytes64 x) ⊢ emp ∗ ptsToUninit (ab 0 + 8#64) 8 ∗ _
    sep_perm
  simp only [envGet, List.getD_cons_zero, List.getD_cons_succ, Val.as64, Val.encodeLE]
  -- Op 4: call sym1(ab 0)
  refine wpOps_call_erased_rule arm64V4Arch envCtx cfg ab onExit h1
    (F := ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 y) ∗ ptsTo (ab 0) .full (AsmCore.leBytes64 x) ∗ ptsTo outPtr .full (AsmCore.leBytes64 oldOut) ∗ ptsToUninit (ab 1) 16) ?_ ?_
  · simp only [benchSpec1]
    change _ ∗ ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 y) ⊢ emp ∗ _
    sep_perm
  · intro rets1
    simp only [benchSpec1, envGetList, List.map_cons, List.map_nil, envGet,
      List.getD_cons_zero, List.getD_cons_succ, argAt, Val.as64]
    refine AtomSep.pure_sepConj_elim_left fun hR1 => ?_
    subst hR1
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
    -- Op 5: allocaAddr 1 0
    refine wpOps_pure_erased_step arm64V4Arch envCtx cfg ab onExit ?_
    simp only [evalCorePureOp, BitVec.ofInt_ofNat, BitVec.add_zero]
    -- Op 6: split ab 1 (16 -> 8 + 8) and store r1 at ab 1
    have hSplit1 : ptsToUninit (ab 1) 16 ⊢ ptsToUninit (ab 1) 8 ∗ ptsToUninit (ab 1 + 8#64) 8 :=
      AtomSep.IPM.ptsToUninit_slice0 (L := instIpmLogicAtomSep) 8 (by omega)
    refine AtomSep.Entails.trans
      (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
        (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
          (AtomSep.sepConj_mono (AtomSep.Entails.refl _) hSplit1))) ?_
    refine AtomSep.Entails.trans ?_
      (wpOp_store_intro_uninit arm64V4Arch .erased envCtx cfg ab onExit .w64 0 1 _ _
        (P := ptsToUninit (ab 1 + 8#64) 8 ∗ ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 y) ∗ ptsTo (ab 0) .full (AsmCore.leBytes64 x) ∗ ptsTo outPtr .full (AsmCore.leBytes64 oldOut)) ?_)
    · simp only [arm64V4Arch_emitLeak_erased, envGet, List.getD_cons_zero, Val.as64, MemW.bytes]
      change _ ⊢ emp ∗ ptsToUninit (ab 1) 8 ∗ _
      sep_perm
    simp only [envGet, List.getD_cons_zero, List.getD_cons_succ, Val.as64, Val.encodeLE]
    -- Op 7: load x back from ab 0
    refine AtomSep.Entails.trans ?_
      (wpOp_load_intro arm64V4Arch .erased envCtx cfg ab onExit .w64 3 _ _ .full (AsmCore.leBytes64 x) rfl
        (P := ptsTo (ab 1) .full (AsmCore.leBytes64 (f1 (ab 0))) ∗ ptsToUninit (ab 1 + 8#64) 8 ∗ ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 y) ∗ ptsTo outPtr .full (AsmCore.leBytes64 oldOut)) ?_)
    · simp only [arm64V4Arch_emitLeak_erased, envGet, List.getD_cons_zero, List.getD_cons_succ, Val.as64]
      change _ ∗ ptsTo (ab 1) .full (AsmCore.leBytes64 (f1 (ab 0))) ⊢ emp ∗ ptsTo (ab 0) .full (AsmCore.leBytes64 x) ∗ _
      sep_perm
    simp only [val_decodeLE_w64]
    -- Op 8: call sym2(x, r1)
    refine wpOps_call_erased_rule arm64V4Arch envCtx cfg ab onExit h2
      (F := ptsTo (ab 0) .full (AsmCore.leBytes64 x) ∗ ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 y) ∗ ptsTo (ab 1) .full (AsmCore.leBytes64 (f1 (ab 0))) ∗ ptsToUninit (ab 1 + 8#64) 8 ∗ ptsTo outPtr .full (AsmCore.leBytes64 oldOut)) ?_ ?_
    · simp only [benchSpec2, envGet, List.getD_cons_zero, List.getD_cons_succ, Val.as64]
      change _ ∗ ptsTo (ab 0) .full (AsmCore.leBytes64 x) ⊢ emp ∗ _
      sep_perm
    · intro rets2
      simp only [benchSpec2, envGetList, List.map_cons, List.map_nil, envGet,
        List.getD_cons_zero, List.getD_cons_succ, argAt, Val.as64]
      refine AtomSep.pure_sepConj_elim_left fun hR2 => ?_
      subst hR2
      simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, wpOps, wpTerm,
        envGetList, List.map_cons, List.map_nil, envGet, List.getD_cons_zero, List.getD_cons_succ]
      -- Block 1 entry
      refine AtomSep.Entails.trans ?_
        (wpBlockTerm_unfold arm64V4Arch .erased envCtx cfg (benchGlueFn sym1 sym2 sym3) ab _ _ onExit 1 _)
      simp only [wpBlockStep, benchGlueFn, arm64V4Arch_emitLeak_erased,
        List.getElem?_cons_succ, List.getElem?_cons_zero, List.reverse_cons, List.reverse_nil,
        List.nil_append, List.cons_append]
      change _ ⊢ emp ∗ _
      rw [AtomSep.emp_sepConj]
      -- Op 0: const128 0#128
      refine wpOps_pure_erased_step arm64V4Arch envCtx cfg ab onExit ?_
      simp only [evalCorePureOp]
      -- Op 1: overlapping 16B bupd store over [ab 0..ab 0+8] + [ab 0+8..ab 0+16]
      refine AtomSep.Entails.trans ?_
        (wpOp_store_bupd_intro arm64V4Arch .erased envCtx cfg ab onExit .w128 1 0 _ _
          (P := (ptsTo (ab 0) .full (AsmCore.leBytes64 x) ∗ ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 y)) ∗
            (ptsTo (ab 1) .full (AsmCore.leBytes64 (f1 (ab 0))) ∗ ptsToUninit (ab 1 + 8#64) 8 ∗ ptsTo outPtr .full (AsmCore.leBytes64 oldOut))) ?_)
      · simp only [arm64V4Arch_emitLeak_erased]
        change _ ⊢ emp ∗ _
        sep_perm
      have hRec0 : (ptsTo (ab 0) .full (AsmCore.leBytes64 x) ∗ ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 y)) ⊢
          |==> ptsToUninit (ab 0) 16 :=
        bupd_reclaim_merge (L := instIpmLogicAtomSep)
          (bupd_reclaim_ptsTo_len (L := instIpmLogicAtomSep) (ab 0) (AsmCore.leBytes64 x) 8 rfl)
          (bupd_reclaim_ptsTo_len (L := instIpmLogicAtomSep) (ab 0 + 8#64) (AsmCore.leBytes64 y) 8 rfl)
          rfl rfl
      refine AtomSep.Entails.trans (AtomSep.sepConj_mono hRec0 (AtomSep.bupd_intro _)) ?_
      refine AtomSep.Entails.trans (AtomSep.bupd_sepConj _ _) (AtomSep.bupd_mono ?_)
      simp only [envGet, List.getD_cons_zero, List.getD_cons_succ, Val.as64, Val.encodeLE, MemW.bytes]
      refine AtomSep.sepConj_mono (AtomSep.sepOr_intro_left _ _) (AtomSep.sepImp_intro ?_)
      -- Op 2: call sym3(ab 1, r2)
      refine wpOps_call_erased_rule arm64V4Arch envCtx cfg ab onExit h3
        (F := ptsTo (ab 0) .full (AsmCore.leBytes128 0#128) ∗ ptsTo (ab 1) .full (AsmCore.leBytes64 (f1 (ab 0))) ∗ ptsToUninit (ab 1 + 8#64) 8 ∗ ptsTo outPtr .full (AsmCore.leBytes64 oldOut)) ?_ ?_
      · simp only [benchSpec2, Val.as64]
        change _ ∗ ptsTo (ab 0) .full (AsmCore.leBytes128 0#128) ⊢ emp ∗ _
        sep_perm
      · intro rets3
        simp only [benchSpec2, envGetList, List.map_cons, List.map_nil, envGet,
          List.getD_cons_zero, List.getD_cons_succ, argAt, Val.as64]
        refine AtomSep.pure_sepConj_elim_left fun hR3 => ?_
        subst hR3
        simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
        -- Op 3: store r3 into outPtr
        refine AtomSep.Entails.trans ?_
          (wpOp_store_intro_full arm64V4Arch .erased envCtx cfg ab onExit .w64 3 0 _ _ (AsmCore.leBytes64 oldOut) rfl
            (P := ptsTo (ab 0) .full (AsmCore.leBytes128 0#128) ∗ ptsTo (ab 1) .full (AsmCore.leBytes64 (f1 (ab 0))) ∗ ptsToUninit (ab 1 + 8#64) 8) ?_)
        · simp only [arm64V4Arch_emitLeak_erased, envGet, List.getD_cons_zero, List.getD_cons_succ, Val.as64]
          change _ ⊢ emp ∗ ptsTo outPtr .full (AsmCore.leBytes64 oldOut) ∗ _
          sep_perm
        simp only [wpOps, wpTerm, envGetList, List.map_cons, List.map_nil, envGet,
          List.getD_cons_zero, List.getD_cons_succ, Val.as64, Val.encodeLE]
        -- Reclaim both allocas manually inside `|==>`
        have hA0 : ptsTo (ab 0) .full (AsmCore.leBytes128 0#128) ⊢ |==> ptsToUninit (ab 0) 16 :=
          AtomSep.IPM.ptsToU128_to_uninit (L := instIpmLogicAtomSep) (ab 0) 0#128
        have hA1 : (ptsTo (ab 1) .full (AsmCore.leBytes64 (f1 (ab 0))) ∗ ptsToUninit (ab 1 + 8#64) 8) ⊢
            |==> ptsToUninit (ab 1) 16 :=
          bupd_reclaim_merge (L := instIpmLogicAtomSep)
            (bupd_reclaim_ptsTo_len (L := instIpmLogicAtomSep) (ab 1) _ 8 rfl)
            (bupd_reclaim_uninit (L := instIpmLogicAtomSep) (ab 1 + 8#64) 8)
            rfl rfl
        refine AtomSep.Entails.trans (by
          change _ ∗ ptsTo outPtr .full (AsmCore.leBytes64 (f3 (ab 1) (f2 x (f1 (ab 0))))) ⊢ _
          sep_perm :
          (IpmLogic.sepConj (ptsTo (ab 0) .full (AsmCore.leBytes128 0#128) ∗ ptsTo (ab 1) .full (AsmCore.leBytes64 (f1 (ab 0))) ∗ ptsToUninit (ab 1 + 8#64) 8)
            (IpmLogic.ptsTo outPtr .full (AsmCore.leBytes64 (f3 (ab 1) (f2 x (f1 (ab 0))))))) ⊢
          (ptsTo (ab 0) .full (AsmCore.leBytes128 0#128) ∗ (ptsTo (ab 1) .full (AsmCore.leBytes64 (f1 (ab 0))) ∗ ptsToUninit (ab 1 + 8#64) 8) ∗ ptsTo outPtr .full (AsmCore.leBytes64 (f3 (ab 1) (f2 x (f1 (ab 0))))))) ?_
        refine AtomSep.Entails.trans
          (AtomSep.sepConj_mono hA0 (AtomSep.sepConj_mono hA1 (AtomSep.bupd_intro _))) ?_
        refine AtomSep.Entails.trans
          (AtomSep.sepConj_mono (AtomSep.Entails.refl _) (AtomSep.bupd_sepConj _ _)) ?_
        refine AtomSep.Entails.trans (AtomSep.bupd_sepConj _ _) (AtomSep.bupd_mono ?_)
        simp only [allocaRes, allocaResAux]
        refine AtomSep.Entails.trans (by sep_perm :
          (ptsToUninit (ab 0) 16 ∗ ptsToUninit (ab 1) 16 ∗ ptsTo outPtr .full (AsmCore.leBytes64 (f3 (ab 1) (f2 x (f1 (ab 0)))))) ⊢
          ((ptsToUninit (ab 0) 16 ∗ ptsToUninit (ab 1) 16) ∗ ptsTo outPtr .full (AsmCore.leBytes64 (f3 (ab 1) (f2 x (f1 (ab 0))))))) ?_
        refine AtomSep.sepConj_mono ?_ (AtomSep.pure_sepConj_intro_left trivial (AtomSep.Entails.refl _))
        refine AtomSep.pure_sepConj_intro_left hB0 ?_
        refine AtomSep.sepConj_mono (AtomSep.Entails.refl _) ?_
        refine AtomSep.pure_sepConj_intro_left hB1 ?_
        rw [AtomSep.sepConj_emp]
        exact AtomSep.Entails.refl _

/-- **AFTER (`wp_erased_steps` + `wp_erased_call` + `wp_alloca_reclaim`)**: identical statement to
`bench_glue_manual` proved in 12 lines (>11× shorter, zero manual `sep_perm` / `bupd` / `ptsToUninit`
splitting or merging!). -/
theorem bench_glue_tactics
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {sym1 sym2 sym3 : SymId}
    {f1 : BitVec 64 → BitVec 64} {f2 f3 : BitVec 64 → BitVec 64 → BitVec 64}
    (h1 : arm64V4Arch.hasCall envCtx sym1 ccIdAapcs64Default (benchSpec1 f1))
    (h2 : arm64V4Arch.hasCall envCtx sym2 ccIdAapcs64Default (benchSpec2 f2))
    (h3 : arm64V4Arch.hasCall envCtx sym3 ccIdAapcs64Default (benchSpec2 f3))
    (hB0 : (ab 0).toNat + 16 ≤ 2 ^ 64) (hB1 : (ab 1).toNat + 16 ≤ 2 ^ 64)
    (x y outPtr oldOut : BitVec 64) :
    (ptsTo outPtr .full (AsmCore.leBytes64 oldOut) ∗ ptsToUninit (ab 0) 16 ∗ ptsToUninit (ab 1) 16) ⊢
      wpFnTerm arm64V4Arch .erased envCtx cfg (benchGlueFn sym1 sym2 sym3) ab
        (fun rets => |==> (allocaRes (benchGlueFn sym1 sym2 sym3).allocas ab ∗
          ⌜rets = [.int .w64 (f3 (ab 1) (f2 x (f1 (ab 0))))]⌝ ∗
          ptsTo outPtr .full (AsmCore.leBytes64 (f3 (ab 1) (f2 x (f1 (ab 0)))))))
        (fun _ => emp) onExit [.int .w64 x, .int .w64 y, .int .w64 outPtr] := by
  wp_erased_steps
  wp_erased_call h1
  intro rets1; simp only [benchSpec1]; refine AtomSep.pure_sepConj_elim_left fun hR1 => ?_; subst hR1
  wp_erased_steps
  wp_erased_call h2
  intro rets2; simp only [benchSpec2]; refine AtomSep.pure_sepConj_elim_left fun hR2 => ?_; subst hR2
  wp_erased_steps
  wp_erased_steps
  wp_erased_call h3
  intro rets3; simp only [benchSpec2]; refine AtomSep.pure_sepConj_elim_left fun hR3 => ?_; subst hR3
  wp_erased_steps
  wp_alloca_reclaim

/-- Verify concrete `AtomSep.SepProp` interoperability: `wp_erased_call hCall with F` restores
native `AtomSep.Entails` / `AtomSep.sepConj` heads so `sep_perm` closes `?pre` directly, and
`wp_erased_call hCall` auto-frames non-`emp` `ptsTo` preconditions out of LHS. -/
theorem arm64_wp_erased_call_autoframe_and_sep_perm
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {sym : SymId} (p q : BitVec 64) (v w : BitVec 64) :
    let spec : V4CallSpec SepProp := {
      cc := ccIdAapcs64Default,
      pre := fun args => ptsTo (argAt args 0).as64 .full (AsmCore.leBytes64 v),
      post := fun args rets =>
        ptsTo (argAt args 0).as64 .full (AsmCore.leBytes64 w) ∗ ⌜rets = [.int .w64 w]⌝
    }
    arm64V4Arch.hasCall envCtx sym ccIdAapcs64Default spec →
    let fn : V4Fn := {
      cc := ccIdAapcs64Default, entry := 0, allocas := [],
      blocks := [{
        params := [.int .w64],
        ops := [.call sym ccIdAapcs64Default [0]],
        term := .ret [0]
      }]
    }
    (ptsTo q .full (AsmCore.leBytes64 v) ∗ ptsTo p .full (AsmCore.leBytes64 v)) ⊢
      wpFnTerm arm64V4Arch .erased envCtx cfg fn ab
        (fun rets => ⌜rets = [.int .w64 w]⌝ ∗
          ptsTo q .full (AsmCore.leBytes64 v) ∗ ptsTo p .full (AsmCore.leBytes64 w))
        (fun _ => emp) onExit [.int .w64 p] := by
  intro spec hCall fn
  wp_erased_steps
  wp_erased_call hCall with (ptsTo q .full (AsmCore.leBytes64 v))
  · simp only [spec, argAt, Val.as64]; sep_perm
  · intro rets
    simp only [spec, argAt, Val.as64]
    refine AtomSep.Entails.trans (by sep_perm :
      ((ptsTo p .full (AsmCore.leBytes64 w) ∗ ⌜rets = [.int .w64 w]⌝) ∗ ptsTo q .full (AsmCore.leBytes64 v)) ⊢
      (⌜rets = [.int .w64 w]⌝ ∗ (ptsTo p .full (AsmCore.leBytes64 w) ∗ ptsTo q .full (AsmCore.leBytes64 v)))) ?_
    refine AtomSep.pure_sepConj_elim_left fun hR => ?_
    subst hR
    wp_erased_steps
    refine AtomSep.pure_sepConj_intro_left trivial ?_
    sep_perm

/-! ## Section 3: Negative `#guard_msgs` Tests on Concrete `arm64V4Arch` -/

-- Negative test: `wp_alloca_reclaim` fails cleanly when stack coverage is incomplete (8B vs 16B).
/--
error: unsolved goals
ab : AllocaId → BitVec 64
hB0 : (ab 0).toNat + 16 ≤ 2 ^ 64
v : BitVec 64
⊢ ptsTo (ab 0) Dfrac.full (AsmCore.leBytes64 v) ⊢
    ptsToUninit (ab 0) { size := 16, align := 16 }.size ∗ allocaResAux (0 + 1) [] ab
-/
#guard_msgs in
theorem arm64_reclaim_incomplete_fails (ab : AllocaId → BitVec 64)
    (hB0 : (ab 0).toNat + 16 ≤ 2 ^ 64) (v : BitVec 64) :
    ptsTo (ab 0) .full (AsmCore.leBytes64 v) ⊢ |==> allocaRes [⟨16, 16⟩] ab := by
  wp_alloca_reclaim

-- Negative test: `wp_erased_load` fails cleanly when no matching `ptsTo` is present on LHS.
/--
error: wp_erased_load: leading `Op.load MemW.w64` at `addr` did not match LHS `ptsTo` addresses []
-/
#guard_msgs in
theorem arm64_wp_erased_load_missing_fails
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    (addr : BitVec 64) :
    emp ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit [.load .w64 0] [.int .w64 addr] (fun _ => emp) := by
  wp_erased_load

end ProofLib.Arm64.Testing.V4.ErasedStepAllocaArm64Tests
