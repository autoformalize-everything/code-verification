/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import ProofLib.Core.V4
import ProofLib.Core.Testing.V4.CiscFixture

/-!
# ProofLib V4 Kraken-Inspired Automation Regression Suite (`KrakenAutomationTests`)

Unit and integration tests covering all five clean-room ProofLib V4 automation additions
whose high-level designs were adopted from Kraken (`AeneasVerif/kraken`):
1. **Flat CFG invariant tables + `v4_cfg_cases`**: `wpFnTerm_of_cfgTable{,_blocks,_wf,_sep}`,
   `regionLiftTerm_of_cfgTable_blocks`, cutpoint-only tables, and nested-loop `Prod.Lex` ranks.
2. **Pointer-cached `Sym.Simp` state folding (`v4_state_simp`)**: `MemState`/`WorldState`/`FdTable`
   self-overwrites, `BitVec` offset right-association, `@[v4_state_simp_rule]`, and 24-step
   stacked-state folding stress test.
3. **Shallow `.erased` basic-block VCGen (`v4_vcgen`)**: automatic `Op.load`/`Op.store` stepping
   over `Shallow.interp`/`Shallow.interpWorld` + pure-prefix chunking + `condBr` splitting +
   `v4_state_simp` + CFG-table `hJump` dispatch.
4. **Closed-first, fuel-bounded separation-logic cancellation (`v4_frame` / `v4_call_with`)**:
   ground clauses cancel before metavariables without unfolding opaque predicates (`Shallow.interp`,
   `FlatSlab.interp`, `uninitRegionState`).
5. **Ghost-update `tailrec_loop`**: `regionLiftTerm_tailrec_loop` suffix-fold loop without
   accumulator threading.
-/

set_option autoImplicit false

namespace ProofLib.Core.Testing.V4.KrakenAutomationTests

open AtomSep AtomSep.IPM
open ProofLib.V4 ProofLib.V4.Shallow ProofLib.V4.Tactics
open ProofLib.Core.Testing.V4.CiscFixture

section

variable {Prop_ : Type} [L : IpmLogic Prop_]

/-! ## 1. Pointer-Cached `Sym.Simp` State Folding (`v4_state_simp`) -/

/-- Self-overwrite folding for `MemState`, `WorldState`, `FdTable`, and `BitVec` pointer offsets. -/
theorem test_state_simp_self_fold_and_bv_offsets
    (st : MemState) (w : WorldState Nat) (tbl : FdTable) (p : BitVec 64)
    (bs₁ bs₂ bs₃ : Bytes) (s₁ s₂ : FdStream) :
    (((st.writeOrigin 0 bs₁).writeOrigin 0 bs₂).writeOrigin 1 bs₃).readOrigin 0 = bs₂ ∧
    (((w.withMem st).withMem (st.writeOrigin 0 bs₁)).withUser 42).user = 42 ∧
    (((tbl.openFd 3#32 s₁).openFd 3#32 s₂) 3#32) = some s₂ ∧
    ((((p + 8#64) + 16#64) + 8#64) - 32#64) = p := by
  v4_state_simp

/-- 24-step stacked `MemState` + `WorldState` + `FdTable` folding stress test verifying
    linear pointer-cached normalization without unfolding `interp` or `wp*`. -/
theorem test_state_simp_24_stacked_updates
    (st0 : MemState) (tbl0 : FdTable) (bsA bsB bsC : Bytes) (s : FdStream)
    (hLen : st0.origins.length = 4) :
    let st1 := (st0.writeOrigin 0 bsA).writeOrigin 0 bsB
    let st2 := ((st1.writeOrigin 1 bsC).writeOrigin 0 bsA).writeOrigin 0 bsB
    let st3 := ((st2.writeOrigin 1 bsA).writeOrigin 0 bsC).writeOrigin 0 bsB
    let st4 := ((st3.writeOrigin 1 bsB).writeOrigin 0 bsA).writeOrigin 0 bsB
    let st5 := (st4.free 2).writeOrigin 0 bsB
    let st6 := (st5.alloc ⟨.mut, ⟨0x1000#64, 8⟩⟩ bsC).1
    let tbl1 := (((tbl0.openFd 5#32 s).writeFd 5#32 bsA).1.seekFd 5#32 4).closeFd 5#32
    let w : WorldState FdTable := (WorldState.mk st0 tbl0).withMem st6 |>.withUser tbl1
    w.mem.readOrigin 0 = bsB ∧
    w.mem.readOrigin 3 = st0.readOrigin 3 ∧
    w.user 1#32 = tbl0 1#32 := by
  dsimp only []
  v4_state_simp [hLen]

/-- `v4_state_simp` simplifies hypotheses (`at h`) and wildcard (`at *`) cleanly. -/
theorem test_state_simp_at_hyp_and_star
    (st : MemState) (bs₁ bs₂ bs₃ : Bytes)
    (h : ((st.writeOrigin 0 bs₁).writeOrigin 0 bs₂).readOrigin 0 = bs₃) :
    bs₂ = bs₃ := by
  v4_state_simp at h
  exact h

/-- Custom user rewrite tagged with `@[v4_state_simp_rule]` is picked up automatically. -/
private def customOffset (x : BitVec 64) : BitVec 64 := x + 16#64

@[v4_state_simp_rule]
private theorem customOffset_eq (x : BitVec 64) : customOffset x = x + 16#64 := rfl

theorem test_state_simp_custom_attr (p : BitVec 64) :
    customOffset (customOffset p) = p + 32#64 := by
  v4_state_simp

/-! ## 2. Closed-First, Fuel-Bounded Separation-Logic Cancellation (`v4_frame` / `v4_call_with`) -/

/-- Closed atoms (`Shallow.interp st`, `FlatSlab.interp slab`) cancel FIRST before open
    metavariable `?F`, binding `?F` to the exact leftover atom `Q` without unfolding `interp`. -/
theorem test_closed_first_mvar_cancellation
    (st : MemState) (slab : FlatSlab) (Q : Prop_) :
    ∃ F : Prop_,
      L.Entails
        (L.sepConj (Shallow.interp (L := L) st) (L.sepConj Q (FlatSlab.interp (L := L) slab)))
        (L.sepConj F (L.sepConj (FlatSlab.interp (L := L) slab) (Shallow.interp (L := L) st))) := by
  refine ⟨?F, ?_⟩
  rotate_left
  v4_frame

/-- `v4_call_with` extracts the exact frame across a 3-atom `sepConj` tree using closed-first
    fuel-bounded matching without unfolding `Shallow.interp` or `FlatSlab.interp`. -/
theorem test_v4_call_with_nested_sep_frame
    (envCtx : (ciscArch L).EnvCtx) (cfg : (ciscArch L).CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect CiscDivW) → Prop)
    (st : MemState) (slab : FlatSlab) (spec : V4CallSpec Prop_)
    (hCall : (ciscArch L).hasCall envCtx 7 0 spec)
    (k : List Val → Prop_)
    (hCont : ∀ rets, L.Entails
      (L.sepConj (spec.post [] rets) (L.sepConj (Shallow.interp (L := L) st) (FlatSlab.interp (L := L) slab)))
      (k (rets.reverse ++ []))) :
    L.Entails
      (L.sepConj (Shallow.interp (L := L) st) (L.sepConj (spec.pre []) (FlatSlab.interp (L := L) slab)))
      (wpOps (ciscArch L) .erased envCtx cfg ab onExit [.call 7 0 []] [] k) := by
  v4_call_with hCall
  · v4_frame
  · intro rets; exact hCont rets

/-! ## 3. Flat CFG Invariant Tables (`wpFnTerm_of_cfgTable*`) + `v4_cfg_cases` + `v4_vcgen` -/

/-- Two-exit countdown loop `V4Fn` (`params := [cnt, bad]`): returns `0` if `cnt` reaches `0`,
    or returns `1` immediately if `cnt == bad`. -/
private def cfgTwoExitLoopFn : V4Fn where
  cc := 1; entry := 0
  blocks :=
    [ { params := [.int .w64, .int .w64]
        ops := [.pure (.const .w64 0#64) [], .pure (.cmp .eq .w64) [2, 0]]
        term := .condBr 0 2 [] 1 [3, 2] },
      { params := [.int .w64, .int .w64]
        ops := [.pure (.cmp .eq .w64) [1, 0], .pure (.const .w64 1#64) [], .pure (.bin .sub .w64) [3, 0]]
        term := .condBr 2 3 [] 0 [0, 3] },
      { params := [], ops := [.pure (.const .w64 0#64) []], term := .ret [0] },
      { params := [], ops := [.pure (.const .w64 1#64) []], term := .ret [0] } ]

theorem test_cfg_table_two_exit_loop
    (envCtx : (ciscArch L).EnvCtx) (cfg : (ciscArch L).CallCfg) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → Prop_)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect CiscDivW) → Prop)
    (n0 bad0 : BitVec 64) (w0 : WorldState Unit) (F0 : Prop_)
    (hDone : ∀ (w : WorldState Unit) (F : Prop_),
      L.Entails (L.sepConj (interpWorld (L := L) (ShallowState.unit (L := L)) w) F) (post [.int .w64 0#64]))
    (hAbort : ∀ (w : WorldState Unit) (F : Prop_),
      L.Entails (L.sepConj (interpWorld (L := L) (ShallowState.unit (L := L)) w) F) (post [.int .w64 1#64])) :
    L.Entails
      (L.sepConj (interpWorld (L := L) (ShallowState.unit (L := L)) w0) F0)
      (wpFnTerm (ciscArch L) .erased envCtx cfg cfgTwoExitLoopFn ab post tailPost onExit
        [.int .w64 n0, .int .w64 bad0]) := by
  let T : BlockId → List Val → WorldState Unit → Prop := fun b args _ =>
    match b with
    | 0 => ∃ n bad : BitVec 64, args = [.int .w64 n, .int .w64 bad]
    | 1 => ∃ n bad : BitVec 64, args = [.int .w64 n, .int .w64 bad] ∧ n ≠ 0#64
    | 2 => args = []
    | 3 => args = []
    | _ => False
  let μ : BlockId → List Val → WorldState Unit → Nat := fun b args _ =>
    match b, args with
    | 0, [.int .w64 n, _] => 2 * n.toNat + 2
    | 1, [.int .w64 n, _] => 2 * n.toNat + 1
    | _, _ => 0
  refine wpFnTerm_of_cfgTable_blocks (A := ciscArch L) [0, 1, 2, 3] T μ ?_ (by decide)
    ⟨n0, bad0, rfl⟩
  v4_cfg_cases
  · -- block 0: loop header
    rcases hInv with ⟨n, bad, rfl⟩
    v4_vcgen
    · simp [μ] at hMeas ⊢; omega
    · have hNe : n ≠ 0#64 := by intro h; subst h; simp at hCond
      exact ⟨n, bad, rfl, hNe⟩
    · simp [μ] at hMeas ⊢; omega
  · -- block 1: loop body
    rcases hInv with ⟨n, bad, rfl, hNe⟩
    v4_vcgen
    · simp [μ] at hMeas ⊢; omega
    · exact ⟨n - 1#64, bad, rfl⟩
    · simp only [μ] at hMeas ⊢
      have hPos : 0 < n.toNat := by
        cases h0 : n.toNat with
        | zero => exact absurd (BitVec.eq_of_toNat_eq h0) hNe
        | succ _ => omega
      have hSub : (n - 1#64).toNat = n.toNat - 1 := by
        rw [BitVec.toNat_sub_of_le (by show (1#64).toNat ≤ n.toNat; change 1 ≤ n.toNat; omega)]
        rfl
      omega
  · -- block 2: normal exit
    subst hInv; v4_vcgen; exact hDone w F
  · -- block 3: early abort exit
    subst hInv; v4_vcgen; exact hAbort w F

/-- Cutpoint-only flat CFG table test: skips intermediate straight-line block `1` by only
    listing cutpoints `[0, 2]` (block `0` jumps into `1` which steps straight into `2`!). -/
private def cfgCutpointFn : V4Fn where
  cc := 1; entry := 0
  blocks :=
    [ { params := [.int .w64]
        ops := [.pure (.const .w64 1#64) [], .pure (.bin .add .w64) [1, 0]]
        term := .br 1 [0] },
      { params := [.int .w64]
        ops := [.pure (.const .w64 2#64) [], .pure (.bin .add .w64) [1, 0]]
        term := .br 2 [0] },
      { params := [.int .w64]
        ops := []
        term := .ret [0] } ]

theorem test_cfg_table_cutpoints
    (envCtx : (ciscArch L).EnvCtx) (cfg : (ciscArch L).CallCfg) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → Prop_)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect CiscDivW) → Prop)
    (x0 : BitVec 64) (w0 : WorldState Unit) (F0 : Prop_)
    (hPost : ∀ (w : WorldState Unit) (F : Prop_),
      L.Entails (L.sepConj (interpWorld (L := L) (ShallowState.unit (L := L)) w) F)
        (post [.int .w64 (x0 + 3#64)])) :
    L.Entails
      (L.sepConj (interpWorld (L := L) (ShallowState.unit (L := L)) w0) F0)
      (wpFnTerm (ciscArch L) .erased envCtx cfg cfgCutpointFn ab post tailPost onExit
        [.int .w64 x0]) := by
  let T : BlockId → List Val → WorldState Unit → Prop := fun b args _ =>
    match b with
    | 0 => args = [.int .w64 x0]
    | 2 => args = [.int .w64 (x0 + 3#64)]
    | _ => False
  let μ : BlockId → List Val → WorldState Unit → Nat := fun b _ _ =>
    if b == 0 then 1 else 0
  refine wpFnTerm_of_cfgTable_blocks (A := ciscArch L) [0, 2] T μ ?_ (by decide) rfl
  v4_cfg_cases
  · -- Cutpoint 0 steps straight through unlisted intermediate block 1 into cutpoint 2 in ONE `v4_vcgen`!
    subst hInv
    v4_vcgen
    simp [μ] at hMeas ⊢; omega
  · subst hInv; v4_vcgen; exact hPost w F

/-- Nested-loop lexicographic `Prod.Lex` well-founded CFG table test (`wpFnTerm_of_cfgTable_wf`). -/
private def cfgNestedLoopFn : V4Fn where
  cc := 1; entry := 0
  blocks :=
    [ -- block 0: outer loop header (i, innerInit)
      { params := [.int .w64, .int .w64]
        ops := [.pure (.const .w64 0#64) [], .pure (.cmp .eq .w64) [2, 0]]
        term := .condBr 0 2 [] 1 [3, 2, 2] },
      -- block 1: inner loop header (i, innerInit, j); env = [j, ji, i]
      -- ops push: 0#64 (idx 0), j == 0 (idx 0), 1#64 (idx 0), i - 1 (idx 0), j - 1 (idx 0)
      -- after 5 pushes: [j-1 (0), i-1 (1), 1 (2), j==0 (3), 0 (4), j (5), ji (6), i (7)]
      { params := [.int .w64, .int .w64, .int .w64]
        ops := [.pure (.const .w64 0#64) [], .pure (.cmp .eq .w64) [1, 0],
                .pure (.const .w64 1#64) [], .pure (.bin .sub .w64) [5, 0],
                .pure (.bin .sub .w64) [4, 1]]
        term := .condBr 3 0 [1, 6] 1 [7, 6, 0] },
      -- block 2: exit returning 0
      { params := [], ops := [.pure (.const .w64 0#64) []], term := .ret [0] } ]

theorem test_cfg_table_wf_nested_lex
    (envCtx : (ciscArch L).EnvCtx) (cfg : (ciscArch L).CallCfg) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → Prop_)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect CiscDivW) → Prop)
    (i0 j0 : BitVec 64) (w0 : WorldState Unit) (F0 : Prop_)
    (hDone : ∀ (w : WorldState Unit) (F : Prop_),
      L.Entails (L.sepConj (interpWorld (L := L) (ShallowState.unit (L := L)) w) F) (post [.int .w64 0#64])) :
    L.Entails
      (L.sepConj (interpWorld (L := L) (ShallowState.unit (L := L)) w0) F0)
      (wpFnTerm (ciscArch L) .erased envCtx cfg cfgNestedLoopFn ab post tailPost onExit
        [.int .w64 i0, .int .w64 j0]) := by
  let T : BlockId → List Val → WorldState Unit → Prop := fun b args _ =>
    match b with
    | 0 => ∃ i ji : BitVec 64, args = [.int .w64 i, .int .w64 ji]
    | 1 => ∃ i ji j : BitVec 64, args = [.int .w64 i, .int .w64 ji, .int .w64 j] ∧ i ≠ 0#64
    | 2 => args = []
    | _ => False
  let rank : BlockId → List Val → WorldState Unit → Nat × Nat := fun b args _ =>
    match b, args with
    | 0, [.int .w64 i, ji] => (i.toNat, ji.as64.toNat + 1)
    | 1, [.int .w64 i, _, .int .w64 j] => (i.toNat, j.toNat)
    | _, _ => (0, 0)
  have hWf : WellFounded (Prod.Lex (· < ·) (· < ·)) :=
    (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf
  refine wpFnTerm_of_cfgTable_wf (A := ciscArch L) hWf T rank ?_ ⟨i0, j0, rfl⟩
  v4_cfg_cases [0, 1, 2]
  · -- block 0: outer header
    rcases hInv with ⟨i, ji, rfl⟩
    v4_vcgen
    · have hEq : i = 0#64 := by simpa [Val.asBool] using hCond
      subst hEq
      simp [rank] at hMeas ⊢; subst hMeas; exact Prod.Lex.right _ (by omega)
    · have hNe : i ≠ 0#64 := by intro h; subst h; simp at hCond
      exact ⟨i, ji, ji, rfl, hNe⟩
    · simp [rank] at hMeas ⊢; subst hMeas; exact Prod.Lex.right _ (by omega)
  · -- block 1: inner loop
    rcases hInv with ⟨i, ji, j, rfl, hNeI⟩
    v4_vcgen
    · exact ⟨i - 1#64, ji, rfl⟩
    · simp only [rank] at hMeas ⊢; subst hMeas
      have hPosI : 0 < i.toNat := by
        cases h0 : i.toNat with
        | zero => exact absurd (BitVec.eq_of_toNat_eq h0) hNeI
        | succ _ => omega
      have hSubI : (i - 1#64).toNat = i.toNat - 1 := by
        rw [BitVec.toNat_sub_of_le (by show (1#64).toNat ≤ i.toNat; change 1 ≤ i.toNat; omega)]; rfl
      exact Prod.Lex.left _ _ (by omega)
    · exact ⟨i, ji, j - 1#64, rfl, hNeI⟩
    · have hNeJ : j ≠ 0#64 := by intro h; subst h; simp at hCond
      simp only [rank] at hMeas ⊢; subst hMeas
      have hPosJ : 0 < j.toNat := by
        cases h0 : j.toNat with
        | zero => exact absurd (BitVec.eq_of_toNat_eq h0) hNeJ
        | succ _ => omega
      have hSubJ : (j - 1#64).toNat = j.toNat - 1 := by
        rw [BitVec.toNat_sub_of_le (by show (1#64).toNat ≤ j.toNat; change 1 ≤ j.toNat; omega)]; rfl
      exact Prod.Lex.right _ (by omega)
  · -- block 2: exit
    subst hInv; v4_vcgen; exact hDone w F
  · -- other blocks: `T b = False`
    rename_i b hNotMem _ _ _ _ hInv _ _
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hNotMem
    dsimp only [T] at hInv
    match b, hNotMem, hInv with
    | 0, ⟨h0, _⟩, _ => exact absurd rfl h0
    | 1, ⟨_, h1, _⟩, _ => exact absurd rfl h1
    | 2, ⟨_, _, h2⟩, _ => exact absurd rfl h2
    | _ + 3, _, hFalse => exact False.elim hFalse

/-! ## 4. Shallow Auto-Load & Auto-Store in `v4_vcgen` -/

/-- Shallow function that loads a 64-bit word from `srcPtr` (origin 0), adds 1, stores it into
    `dstPtr` (origin 1), and returns the incremented value. Proved in ONE `v4_vcgen` call! -/
private def shallowLoadIncStoreFn : V4Fn where
  cc := 1; entry := 0
  blocks :=
    [ { params := [.int .w64, .int .w64]
        ops :=
          [ .load .w64 1,
            .pure (.const .w64 1#64) [],
            .pure (.bin .add .w64) [1, 0],
            .store .w64 3 0 ]
        term := .ret [0] } ]

theorem test_vcgen_shallow_auto_load_store
    (envCtx : (ciscArch L).EnvCtx) (cfg : (ciscArch L).CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect CiscDivW) → Prop)
    (srcPtr dstPtr : BitVec 64) (st : MemState) (F : Prop_)
    (sSrc sDst : Slice)
    (hResSrc : Resolves st.origins srcPtr 8 sSrc)
    (hResDst : Resolves st.origins dstPtr 8 sDst)
    (hWrDst : Writable st.origins sDst)
    (hWs : st.WellSized)
    (hDisj : sSrc.origin ≠ sDst.origin) :
    let v := (st.loadVal .w64 sSrc).as64 + 1#64
    let st' := st.storeVal .w64 sDst (.int .w64 v)
    L.Entails (L.sepConj (Shallow.interp (L := L) st) F)
      (wpFnTerm (ciscArch L) .erased envCtx cfg shallowLoadIncStoreFn ab
        (fun rs => L.sepConj (L.pure (rs = [.int .w64 v] ∧ st'.readSlice sSrc = st.readSlice sSrc))
          (L.sepConj (Shallow.interp (L := L) st') F))
        (fun _ => L.emp) onExit [.int .w64 srcPtr, .int .w64 dstPtr]) := by
  intro v st'
  -- Single `v4_vcgen` call enters block 0, auto-steps Shallow `Op.load`, pure add,
  -- auto-steps Shallow `Op.store`, and steps `Term.ret`!
  v4_vcgen [hResSrc, hResDst, hWrDst, hWs]
  refine L.entails_trans (L.entails_of_eq (L.sepConj_emp _).symm) ?_
  rw [L.sepConj_comm]
  refine L.sepConj_mono (L.pure_intro ⟨rfl, ?_⟩) L.entails_rfl
  dsimp only [st']
  v4_state_simp

/-! ## 5. Ghost-Update `tailrec_loop` (`regionLiftTerm_tailrec_loop`) -/

/-- Simple countdown loop returning `acc + sum(0..n)` via `regionLiftTerm_tailrec_loop` using
    ghost state `g : BitVec 64` (remaining count) and one-step suffix-update lifting instead of
    manual accumulator threading. -/
private def tailrecSumFn : V4Fn where
  cc := 1; entry := 0
  blocks :=
    [ -- block 0: loop header (n, acc)
      { params := [.int .w64, .int .w64]
        ops := [.pure (.const .w64 0#64) [], .pure (.cmp .eq .w64) [2, 0],
                .pure (.bin .add .w64) [2, 3],
                .pure (.const .w64 1#64) [], .pure (.bin .sub .w64) [5, 0]]
        term := .condBr 3 1 [5] 0 [0, 2] },
      -- block 1: exit returning final acc
      { params := [.int .w64], ops := [], term := .ret [0] } ]

private def bvSum : Nat → BitVec 64
  | 0 => 0#64
  | n + 1 => bvSum n + BitVec.ofNat 64 (n + 1)

theorem test_tailrec_loop_suffix_update
    (envCtx : (ciscArch L).EnvCtx) (cfg : (ciscArch L).CallCfg) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → Prop_)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect CiscDivW) → Prop)
    (n0 : BitVec 64) :
    let rv : RegionView := { entry := 0, bodyBlocks := [0], exits := [1] }
    RegionLiftTerm (ciscArch L) .erased envCtx cfg tailrecSumFn ab post tailPost onExit
      (ShallowState.unit (L := L)) rv
      (fun args _ => ∃ acc : BitVec 64, args = [.int .w64 n0, .int .w64 acc])
      (fun b args _ => b = 1 ∧ ∃ acc : BitVec 64, args = [.int .w64 (acc + bvSum n0.toNat)]) := by
  intro rv
  -- Ghost `g = (n, acc)` tracks the suffix starting point; `onExitLoop g` states the exact
  -- final exit value `acc + bvSum n.toNat` directly!
  let inv : (BitVec 64 × BitVec 64) → List Val → WorldState Unit → Prop :=
    fun g args _ => args = [.int .w64 g.1, .int .w64 g.2]
  let μ : (BitVec 64 × BitVec 64) → List Val → WorldState Unit → Nat :=
    fun g _ _ => g.1.toNat
  let onExitLoop : (BitVec 64 × BitVec 64) → RegionPost Unit :=
    fun g b args _ => b = 1 ∧ args = [.int .w64 (g.2 + bvSum g.1.toNat)]
  have hLoop : ∀ acc0 : BitVec 64,
      RegionLiftTerm (ciscArch L) .erased envCtx cfg tailrecSumFn ab post tailPost onExit
        (ShallowState.unit (L := L)) rv (inv (n0, acc0)) (onExitLoop (n0, acc0)) := fun acc0 => by
    refine regionLiftTerm_tailrec_loop inv μ onExitLoop (fun g m => ?_) (n0, acc0)
    intro args w F ⟨hInv, hMeas⟩ hExit
    rcases g with ⟨n, acc⟩
    dsimp only [inv, μ] at hInv hMeas
    subst hInv
    v4_vcgen
    · -- Exit branch: `n = 0#64`
      have hZero : n = 0#64 := by simpa [Val.asBool] using hCond
      subst hZero
      exact Or.inr ⟨by simp [rv], rfl, by simp [bvSum]⟩
    · -- Back-edge branch: ghost updates `(n, acc) ↦ (n - 1, acc + n)` with 1-step suffix lift!
      have hNe : n ≠ 0#64 := by intro h; subst h; simp at hCond
      have hPos : 0 < n.toNat := by
        cases h0 : n.toNat with
        | zero => exact absurd (BitVec.eq_of_toNat_eq h0) hNe
        | succ _ => omega
      have hSub : (n - 1#64).toNat = n.toNat - 1 := by
        rw [BitVec.toNat_sub_of_le (by show (1#64).toNat ≤ n.toNat; change 1 ≤ n.toNat; omega)]
        rfl
      refine Or.inl ⟨rfl, (n - 1#64, acc + n), rfl, by simp [μ]; omega, ?_⟩
      intro eb ea ew _ ⟨hB, hArgs⟩
      refine ⟨hB, ?_⟩
      rw [hArgs]
      have hSumStep : acc + n + bvSum (n - 1#64).toNat = acc + bvSum n.toNat := by
        cases hN : n.toNat with
        | zero => omega
        | succ k =>
          have hSubK : (n - 1#64).toNat = k := by omega
          rw [hSubK, bvSum]
          have hOfNat : BitVec.ofNat 64 (k + 1) = n := by
            apply BitVec.eq_of_toNat_eq
            have hLt : k + 1 < 2 ^ 64 := by have := n.isLt; omega
            rw [BitVec.toNat_ofNat, hN, Nat.mod_eq_of_lt hLt]
          rw [hOfNat, BitVec.add_assoc, BitVec.add_comm n (bvSum k)]
      rw [hSumStep]
  intro args w F ⟨acc0, hArgs⟩ hExit
  exact hLoop acc0 args w F hArgs fun eb ea ew hMem ⟨hB, hA⟩ =>
    hExit eb ea ew hMem ⟨hB, acc0, hA⟩

/-! ## 6. Tactic Edge-Case Regression Tests -/

/-- Regression test: when Phase 1 leaves `B ∗ C ⊢ ?F` (multi-atom `lhs` against bare `?F`),
    `v4_frame` must bind `?F := B ∗ C` directly rather than splitting `B` against `?F` and
    dropping `C` via `affine_elim`. -/
theorem test_v4_frame_multi_atom_mvar_no_drop (A B C : Prop_) :
    ∃ F : Prop_, L.Entails (L.sepConj A (L.sepConj B C)) (L.sepConj A F) ∧ F = L.sepConj B C := by
  refine ⟨?F, ?_, ?_⟩
  case refine_1 => v4_frame
  case refine_2 => rfl

/-- Regression test: bare `v4_cfg_cases` (with NO explicit `[...]` block list) on
    `wpFnTerm_of_cfgTable` must infer `fn.blocks.length` (field 3), NOT `fn.allocas.length`
    (field 2), splitting into `case block_0`, `case block_1`, `case block_2`. -/
theorem test_cfg_cases_auto_infer_blocks_on_wpFnTerm
    (envCtx : (ciscArch L).EnvCtx) (cfg : (ciscArch L).CallCfg) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → Prop_)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect CiscDivW) → Prop)
    (x0 : BitVec 64) (w0 : WorldState Unit) (F0 : Prop_)
    (hPost : ∀ (w : WorldState Unit) (F : Prop_),
      L.Entails (L.sepConj (interpWorld (L := L) (ShallowState.unit (L := L)) w) F)
        (post [.int .w64 (x0 + 3#64)])) :
    L.Entails (L.sepConj (interpWorld (L := L) (ShallowState.unit (L := L)) w0) F0)
      (wpFnTerm (ciscArch L) .erased envCtx cfg cfgCutpointFn ab post tailPost onExit
        [.int .w64 x0]) := by
  let T : BlockId → List Val → WorldState Unit → Prop := fun b args _ =>
    match b with
    | 0 => args = [.int .w64 x0]
    | 1 => args = [.int .w64 (x0 + 1#64)]
    | 2 => args = [.int .w64 (x0 + 3#64)]
    | _ => False
  let μ : BlockId → List Val → WorldState Unit → Nat := fun b _ _ =>
    match b with
    | 0 => 2
    | 1 => 1
    | 2 => 0
    | _ => 0
  refine wpFnTerm_of_cfgTable (A := ciscArch L) T μ ?_ rfl
  v4_cfg_cases
  case block_0 =>
    subst hInv
    v4_vcgen
    simp [μ] at hMeas ⊢; omega
  case block_1 =>
    subst hInv
    v4_vcgen
    simp [μ] at hMeas ⊢; omega
  case block_2 =>
    subst hInv
    v4_vcgen
    exact hPost w F
  case other =>
    rename_i b hNot _ _ _ _ hInv _ _
    dsimp only [T] at hInv
    split at hInv <;> simp_all

/-- Two consecutive Shallow `Op.store`s in one block: the second store's `WellSized`,
    `Writable`, and `Resolves` obligations over `st.storeVal ...` require `v4_frame` inside
    `v4_vcgen`'s `closeSide` helper (regression test for goal-stack preservation). -/
private def shallowDoubleStoreFn : V4Fn where
  cc := 1; entry := 0
  blocks :=
    [ { params := [.int .w64, .int .w64]
        ops :=
          [ .pure (.const .w64 11#64) [],
            .store .w64 2 0,
            .pure (.const .w64 22#64) [],
            .store .w64 2 0 ]
        term := .ret [0] } ]

theorem test_vcgen_multi_store_closeSide_v4_frame
    (envCtx : (ciscArch L).EnvCtx) (cfg : (ciscArch L).CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect CiscDivW) → Prop)
    (st : MemState) (F : Prop_) (p1 p2 : BitVec 64) (s1 s2 : Slice)
    (hRes1 : Resolves st.origins p1 8 s1)
    (hRes2 : Resolves st.origins p2 8 s2)
    (hWr1 : Writable st.origins s1)
    (hWr2 : Writable st.origins s2)
    (hWs : st.WellSized) :
    let st1 := st.storeVal .w64 s1 (.int .w64 11#64)
    let st2 := st1.storeVal .w64 s2 (.int .w64 22#64)
    L.Entails (L.sepConj (Shallow.interp (L := L) st) F)
      (wpFnTerm (ciscArch L) .erased envCtx cfg shallowDoubleStoreFn ab
        (fun rs => L.sepConj (L.pure (rs = [.int .w64 22#64]))
          (L.sepConj (Shallow.interp (L := L) st2) F))
        (fun _ => L.emp) onExit [.int .w64 p1, .int .w64 p2]) := by
  intro st1 st2
  -- Both stores are stepped automatically in a single `v4_vcgen` call, with `v4_frame`
  -- discharging `Resolves`/`Writable`/`WellSized` on `st1` for the second store!
  v4_vcgen [hRes1, hRes2, hWr1, hWr2, hWs]
  refine L.entails_trans (L.entails_of_eq (L.sepConj_emp _).symm) ?_
  rw [L.sepConj_comm]
  exact L.sepConj_mono (L.pure_intro trivial) L.entails_rfl

/-- Regression test: on a non-`cfgTable` `wpBlockTerm` goal with a self-loop back-edge and no
    `hJump` in context, `v4_vcgen` steps the current block once and stops cleanly at the target
    `wpBlockTerm` jump without unrolling 64 times. -/
private def selfLoopFn : V4Fn where
  cc := 1; entry := 0
  blocks :=
    [ { params := [.int .w64]
        ops := [.pure (.const .w64 1#64) [], .pure (.bin .add .w64) [1, 0]]
        term := .br 0 [0] } ]

theorem test_vcgen_stops_cleanly_on_unmatched_loop_backedge
    (envCtx : (ciscArch L).EnvCtx) (cfg : (ciscArch L).CallCfg) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → Prop_)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect CiscDivW) → Prop)
    (P : Prop_) (x : BitVec 64)
    (hNext : L.Entails P
      (wpBlockTerm (ciscArch L) .erased envCtx cfg selfLoopFn ab post tailPost onExit
        0 [.int .w64 (x + 1#64)])) :
    L.Entails P
      (wpBlockTerm (ciscArch L) .erased envCtx cfg selfLoopFn ab post tailPost onExit
        0 [.int .w64 x]) := by
  v4_vcgen
  exact hNext

/-! ## 7. Negative Regression Tests (`#guard_msgs`) -/

/-- error: v4_cfg_cases: expected goal `∀ (b : BlockId), ...` from `*_of_cfgTable*` or `regionLiftTerm_of_cfgTable*` -/
#guard_msgs in
example (P : Prop) : P := by
  v4_cfg_cases

/-- error: v4_vcgen: no VCGen step applies on current goal -/
#guard_msgs in
example (P : Prop) : P := by
  v4_vcgen

end

end ProofLib.Core.Testing.V4.KrakenAutomationTests
