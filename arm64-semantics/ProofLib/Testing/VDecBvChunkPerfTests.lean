/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import Lean
import ProofLib
import ProofLib.VDec.V2
meta import Lean
meta import ProofLib
meta import ProofLib.VDec.V2

/-!
# Regression & Performance Tests for VDec V2 `dsimpIrGoal`, Side-Goal Solving, `bv_solve`, & `slice_atom_bytes%`

Covers:
1. **Cached trigger-gated `dsimpIrGoal`**: crowded 35-leaf (`15 FnSpecAt` + `20 ptsTo`) `wp_steps`
   benchmark (both non-triggered and triggered blocks) plus functional checks that `bv_ofInt_*`,
   `bv_add_ofNat_*`, `bv_trunc8_zext64`, `word64OfBytesLE_leBytes64`, `BitVec.or_zero`, and
   `BitVec.reduceOfInt` still normalize cleanly.
2. **Hardened `solvePureSideGoal` & `wp_step`**:
   - Universally quantified `List.length` hypotheses in context (no loose-bvar panic in
     `hasListConsOrNilM`).
   - Projection-chain defining equalities (`st.pos = p + 1`, `p + 1 < inBytes.length`) behind
     high-frequency hub FVars in a 60+ hypothesis context.
   - Clean `wp_step` failure recovery inside a `·` bullet (no `unknown goal` corruption).
3. **Extended `bv_solve` Tier 1b & spatial-only full-pure fallback**:
   - `let`-bound `BitVec 8` declarations (`let b := bs[i]`), mixed `let`/value hypotheses,
     direct byte-indexing subterms, `let`-aliased wider `BitVec`s, and inline `let` targets
     closing via `Tier 1b (bv8 decide)`.
   - Full-pure-context fallback stripping `EnvsEntails`/`FnSpecAt`/`wpBlock`/`SepProp` hypotheses
     while retaining `> 32` pure `Prop` hypotheses.
4. **Chunked `slice_atom_bytes%` at default `maxRecDepth`**:
   - 1,032-byte slice (5 × 256-byte chunks) and 40,000-byte slice (balanced nested `List.flatten`
     with `> 128` chunks) elaborating and typechecking at default `maxRecDepth`, plus nested
     re-slicing and definitional equality checks.
-/

set_option autoImplicit false

namespace AtomSep.Testing.VDecBvChunkPerf

open Lean Meta Elab Tactic
open Arm64 Arm64.Obj Arm64.Process AtomSep AtomSep.ABI.V2 AtomSep.IPM AtomSep.ObjLink
open VDec.IR VDec.V2

/-! ## 1. Cached Trigger-Gated `dsimpIrGoal` Benchmark & Normalization Checks -/

private opaque HelperPre : BitVec 64 → List AbiVal → SepProp
private opaque HelperPost : BitVec 64 → List AbiVal → List AbiVal → SepProp

private def mkHelperSpec (id : Nat) : CallSpec where
  sig := { argLocs := [.x 0, .x 1], retLocs := [.x 0] }
  pre := fun args => HelperPre (BitVec.ofNat 64 id) args
  post := fun args rets => HelperPost (BitVec.ofNat 64 id) args rets

private def crowdedPers (onExit : ProcessOutcome → Prop) (base : BitVec 64) : SepProp :=
  □ FnSpecAt onExit (base + 0x100#64) (mkHelperSpec 0) ∗
  □ FnSpecAt onExit (base + 0x200#64) (mkHelperSpec 1) ∗
  □ FnSpecAt onExit (base + 0x300#64) (mkHelperSpec 2) ∗
  □ FnSpecAt onExit (base + 0x400#64) (mkHelperSpec 3) ∗
  □ FnSpecAt onExit (base + 0x500#64) (mkHelperSpec 4) ∗
  □ FnSpecAt onExit (base + 0x600#64) (mkHelperSpec 5) ∗
  □ FnSpecAt onExit (base + 0x700#64) (mkHelperSpec 6) ∗
  □ FnSpecAt onExit (base + 0x800#64) (mkHelperSpec 7) ∗
  □ FnSpecAt onExit (base + 0x900#64) (mkHelperSpec 8) ∗
  □ FnSpecAt onExit (base + 0xa00#64) (mkHelperSpec 9) ∗
  □ FnSpecAt onExit (base + 0xb00#64) (mkHelperSpec 10) ∗
  □ FnSpecAt onExit (base + 0xc00#64) (mkHelperSpec 11) ∗
  □ FnSpecAt onExit (base + 0xd00#64) (mkHelperSpec 12) ∗
  □ FnSpecAt onExit (base + 0xe00#64) (mkHelperSpec 13) ∗
  □ FnSpecAt onExit (base + 0xf00#64) (mkHelperSpec 14)

private def crowdedHeap (p : BitVec 64) (v0 v1 v2 v3 : BitVec 64) (bs : List (BitVec 8)) : SepProp :=
  ptsToU64 (p + 8#64) .full v0 ∗
  ptsToU64 (p + 16#64) .full v1 ∗
  ptsToU64 (p + 24#64) .full v2 ∗
  ptsToU64 (p + 32#64) .full v3 ∗
  ptsToU64 (p + 40#64) .full v0 ∗
  ptsToU64 (p + 48#64) .full v1 ∗
  ptsToU64 (p + 56#64) .full v2 ∗
  ptsToU64 (p + 64#64) .full v3 ∗
  ptsToU64 (p + 72#64) .full v0 ∗
  ptsToU64 (p + 80#64) .full v1 ∗
  ptsToU64 (p + 88#64) .full v2 ∗
  ptsToU64 (p + 96#64) .full v3 ∗
  ptsToU64 (p + 104#64) .full v0 ∗
  ptsToU64 (p + 112#64) .full v1 ∗
  ptsToU64 (p + 120#64) .full v2 ∗
  ptsToU64 (p + 128#64) .full v3 ∗
  ptsTo (p + 136#64) .full bs ∗
  ptsTo (p + 168#64) .full bs ∗
  ptsTo (p + 200#64) .full bs ∗
  ptsTo (p + 232#64) .full bs

private def twentyStepAddFn : IRFn := {
  name := "widget_20_add_steps"
  entry := 0
  params := [.i64, .i64]
  retTys := [.i64]
  allocas := []
  blocks := [
    { params := [.i64, .i64]
      ops := [
        .pure (.const64 1#64) [], .pure .add64 [1, 0],
        .pure (.const64 2#64) [], .pure .add64 [1, 0],
        .pure (.const64 3#64) [], .pure .add64 [1, 0],
        .pure (.const64 4#64) [], .pure .add64 [1, 0],
        .pure (.const64 5#64) [], .pure .add64 [1, 0],
        .pure (.const64 6#64) [], .pure .add64 [1, 0],
        .pure (.const64 7#64) [], .pure .add64 [1, 0],
        .pure (.const64 8#64) [], .pure .add64 [1, 0],
        .pure (.const64 9#64) [], .pure .add64 [1, 0],
        .pure (.const64 10#64) [], .pure .add64 [1, 0]
      ]
      term := .ret [0] }
  ]
}

private def twentyStepNoTrigFn : IRFn := {
  name := "widget_20_notrig_steps"
  entry := 0
  params := [.i64, .i64]
  retTys := [.i64]
  allocas := []
  blocks := [
    { params := [.i64, .i64]
      ops := [
        .pure (.const64 1#64) [], .pure .xor64 [1, 0],
        .pure (.const64 2#64) [], .pure .xor64 [1, 0],
        .pure (.const64 3#64) [], .pure .xor64 [1, 0],
        .pure (.const64 4#64) [], .pure .xor64 [1, 0],
        .pure (.const64 5#64) [], .pure .xor64 [1, 0],
        .pure (.const64 6#64) [], .pure .xor64 [1, 0],
        .pure (.const64 7#64) [], .pure .xor64 [1, 0],
        .pure (.const64 8#64) [], .pure .xor64 [1, 0],
        .pure (.const64 9#64) [], .pure .xor64 [1, 0],
        .pure (.const64 10#64) [], .pure .xor64 [1, 0]
      ]
      term := .ret [0] }
  ]
}

set_option maxHeartbeats 150000 in
theorem bench_crowded_20_add_steps
    (onExit : ProcessOutcome → Prop) (cfg : CallCfg) (ab : AllocaId → BitVec 64)
    (base p v0 v1 v2 v3 a b : BitVec 64) (bs : List (BitVec 8)) :
    (crowdedPers onExit base ∗ crowdedHeap p v0 v1 v2 v3 bs) ⊢
      wpBlock onExit cfg twentyStepAddFn ab
        (fun rv => crowdedHeap p v0 v1 v2 v3 bs ∗ ⌜rv = [.i64 (b + 55#64)]⌝)
        0 [.i64 a, .i64 b] := by
  dsimp only [crowdedPers, crowdedHeap]
  ipm enter
  wp_steps
  wp_ret

set_option maxHeartbeats 150000 in
theorem bench_crowded_20_notrig_steps
    (onExit : ProcessOutcome → Prop) (cfg : CallCfg) (ab : AllocaId → BitVec 64)
    (base p v0 v1 v2 v3 a b : BitVec 64) (bs : List (BitVec 8)) :
    (crowdedPers onExit base ∗ crowdedHeap p v0 v1 v2 v3 bs) ⊢
      wpBlock onExit cfg twentyStepNoTrigFn ab
        (fun rv => crowdedHeap p v0 v1 v2 v3 bs ∗ ⌜rv.length = 1⌝)
        0 [.i64 a, .i64 b] := by
  dsimp only [crowdedPers, crowdedHeap]
  ipm enter
  wp_steps
  wp_ret

/-- Verify cached `dsimpIrGoal` still triggers `bv_add_ofNat_zero`, `bv_trunc8_zext64`,
    `word64OfBytesLE_leBytes64`, `BitVec.or_zero`, and `BitVec.reduceOfInt`. -/
private def simpRulesCheckFn : IRFn := {
  name := "widget_simp_rules"
  entry := 0
  params := [.i64, .i64]
  retTys := [.i64]
  allocas := []
  blocks := [
    { params := [.i64, .i64]
      ops := [
        .pure (.const64 0#64) [],
        .pure .add64 [1, 0],
        .pure .or64 [0, 1],
        .load .X64 false true 0
      ]
      term := .ret [0] }
  ]
}

theorem test_dsimpIrGoal_preserves_simp_rules
    (onExit : ProcessOutcome → Prop) (cfg : CallCfg) (ab : AllocaId → BitVec 64)
    (a p val : BitVec 64) (b8 : BitVec 8) :
    (ptsTo p .full (AsmCore.leBytes64 val) ∗
      ⌜(b8.zeroExtend 64).truncate 8 = b8 ∧ BitVec.ofInt 64 (-1) = 0xffffffffffffffff#64⌝) ⊢
      wpBlock onExit cfg simpRulesCheckFn ab
        (fun rv => ptsTo p .full (AsmCore.leBytes64 val) ∗ ⌜rv = [.i64 val]⌝)
        0 [.i64 a, .i64 p] := by
  ipm enter as [hp, hpure]
  wp_steps
  wp_ret

/-- Verify `dsimpIrGoal` simplifies `+ 0#64` inside `FnSpecAt`'s entry address while still
    skipping its `CallSpec` payload, so `wp_call` auto-frames `FnSpecAt` against `Δp`. -/
private def callZeroOffFn : IRFn := {
  name := "widget_call_zero_off"
  entry := 0
  params := [.i64, .i64]
  retTys := [.i64]
  allocas := []
  blocks := [
    { params := [.i64, .i64]
      ops := [.call 0 [1, 0] 1]
      term := .ret [0] }
  ]
}

theorem test_dsimpIrGoal_simplifies_fnSpecAt_entry_addr
    (onExit : ProcessOutcome → Prop) (ab : AllocaId → BitVec 64)
    (calleeAddr a b : BitVec 64) :
    (□ FnSpecAt onExit calleeAddr (mkHelperSpec 0) ∗ HelperPre 0#64 [.gpr a, .gpr b]) ⊢
      wpBlock onExit
        { symAddr := fun _ => calleeAddr + 0#64
          symSig? := fun _ => none
          maxCalleeStack := 64
          maxTailStack := 64
          sretSyms := []
          retCount := 1 }
        callZeroOffFn ab
        (fun rv => ∃ₛ r : BitVec 64, ⌜rv = [.i64 r]⌝ ∗ HelperPost 0#64 [.gpr a, .gpr b] [.gpr r])
        0 [.i64 a, .i64 b] := by
  ipm enter as [pers hfn, hpre]
  wp_block
  wp_call (mkHelperSpec 0)
  dsimp only [mkHelperSpec]
  ipm frame [hpre]
  ipm intro r0, hpost
  wp_steps
  wp_ret
  ipm goal exists r0
  ipm frame!

/-- Verify `wp_ret_raw` still reduces reflexive equalities (`0#64 = 0#64`) in returned
    postconditions to `True` (so downstream `exact trivial` succeeds). -/
private def retZeroFn : IRFn := {
  name := "widget_ret_zero"
  entry := 0
  params := []
  retTys := [.i64]
  allocas := []
  blocks := [
    { params := []
      ops := [.pure (.const64 0#64) []]
      term := .ret [0] }
  ]
}

theorem test_wp_ret_raw_simplifies_eq_self
    (onExit : ProcessOutcome → Prop) (cfg : CallCfg) (ab : AllocaId → BitVec 64) :
    emp ⊢ wpBlock onExit cfg retZeroFn ab
      (fun rv => ⌜(match rv with | [.i64 v] => v = 0#64 | _ => False)⌝) 0 [] := by
  ipm enter
  wp_steps
  wp_ret_raw
  ipm goal pure
  exact trivial

/-! ## 2. `solvePureSideGoal` Loose-BVar Safety, Hub-Projection Pruning, & `wp_step` Recovery -/

private structure ParserState where
  pos : Nat
  lim : Nat

/-- Run `solvePureSideGoal` inside a crowded context containing:
    - universally quantified `List.length` hypotheses (exercises loose bvars in `hasListConsOrNilM`),
    - high-frequency hub FVars (`inBytes` and `st` each mentioned > 15 times),
    - a late projection defining equality `st.pos = p2 + 1` and bound `p2 + 1 < inBytes.length`. -/
private meta def runSideGoalHubAndLooseBVarTest : MetaM Unit := do
  let bv8 := mkApp (mkConst ``BitVec) (mkNatLit 8)
  let listBv8 := mkApp (mkConst ``List [Level.zero]) bv8
  let natTy := mkConst ``Nat
  let stTy := mkConst ``ParserState
  withLocalDeclD `inBytes listBv8 fun inBytes =>
  withLocalDeclD `st stTy fun st =>
  withLocalDeclD `p2 natTy fun p2 => do
    -- Quantified hyp whose binder body contains `List.length #0` (loose bvar!).
    let qHyp1Ty ← withLocalDeclD `xs listBv8 fun xs => do
      let body ← mkArrow (← mkAppM ``LT.lt #[← mkAppM ``List.length #[xs], mkNatLit 100])
        (mkConst ``True)
      mkForallFVars #[xs] body
    let qHyp2Ty ← withLocalDeclD `xs listBv8 fun xs => do
      let body ← mkEq (← mkAppM ``List.length #[xs]) (← mkAppM ``List.length #[xs])
      mkForallFVars #[xs] body
    withLocalDeclD `hq1 qHyp1Ty fun _ =>
    withLocalDeclD `hq2 qHyp2Ty fun _ => do
      -- Add 25 dummy pure hyps mentioning BOTH `inBytes` and `st` so both exceed the hub cap (12),
      -- plus 30 extra unrelated pure hyps earlier in `lctx`.
      let rec addNoise (i : Nat) (k : MetaM Unit) : MetaM Unit := do
        match i with
        | 0 => k
        | n + 1 =>
          let hTy ←
            if n < 25 then
              mkAppM ``LE.le #[mkNatLit 0,
                ← mkAppM ``HAdd.hAdd #[← mkAppM ``List.length #[inBytes],
                  ← mkAppM ``HAdd.hAdd #[mkApp (mkConst ``ParserState.lim) st, mkNatLit n]]]
            else
              mkAppM ``LE.le #[mkNatLit 0, mkNatLit (n + 1)]
          withLocalDeclD (Name.mkSimple s!"hNoise{n}") hTy fun _ => addNoise n k
      addNoise 55 do
        -- Late defining projection equality and upper bound (at the end of `lctx`).
        let p2Plus1 ← mkAppM ``HAdd.hAdd #[p2, mkNatLit 1]
        let hPosTy ← mkEq (mkApp (mkConst ``ParserState.pos) st) p2Plus1
        let hLtTy ← mkAppM ``LT.lt #[p2Plus1, ← mkAppM ``List.length #[inBytes]]
        withLocalDeclD `hExtPos hPosTy fun _ =>
        withLocalDeclD `hlt7 hLtTy fun _ => do
          let dropE ← mkAppM ``List.drop #[mkApp (mkConst ``ParserState.pos) st, inBytes]
          let takeE ← mkAppM ``List.take #[mkNatLit 1, dropE]
          let goalOk ← mkEq (← mkAppM ``List.length #[takeE]) (mkNatLit 1)
          let goalFail ← mkEq (← mkAppM ``List.length #[inBytes]) (mkNatLit 777)
          let m ← mkFreshExprMVar (mkConst ``True)
          -- Must succeed via projection equality + bound even though `inBytes` and `st` are hubs.
          let resOk? ← Term.TermElabM.run'
            ((VDec.V2.Tactics.solvePureSideGoal goalOk).run
              { elaborator := `hubTest } |>.run' { goals := [m.mvarId!] })
          match resOk? with
          | some prf =>
            if !(← isDefEq (← inferType prf) goalOk) then
              throwError "hub_proj_test: proof type mismatch"
          | none =>
            throwError "hub_proj_test: failed to prove `((inBytes.drop st.pos).take 1).length = 1`"
          -- Failing query reaches Stage 6 `goalOrHypsHaveListConsNil` with quantified `List.length #0`
          -- hyps in `lctx`; must return `none` cleanly with zero loose-bvar panic!
          let resFail? ← Term.TermElabM.run'
            ((VDec.V2.Tactics.solvePureSideGoal goalFail).run
              { elaborator := `looseBVarTest } |>.run' { goals := [m.mvarId!] })
          if resFail?.isSome then
            throwError "loose_bvar_test: unexpectedly proved false goal"

run_meta runSideGoalHubAndLooseBVarTest

/-- Negative test: a failing `wp_step` inside a `·` bullet on an unnormalized IPM goal must
    restore tactic state cleanly and never emit `unknown goal`. -/
private def missingLoadFn : IRFn := {
  name := "widget_missing_load"
  entry := 0
  params := [.i64]
  retTys := [.i64]
  allocas := []
  blocks := [
    { params := [.i64]
      ops := [.load .X64 false true 0]
      term := .ret [0] }
  ]
}

/-- error: wp_step: could not step operation -/
#guard_msgs (substring := true) in
theorem test_wp_step_fail_clean_in_bullet
    (onExit : ProcessOutcome → Prop) (cfg : CallCfg) (ab : AllocaId → BitVec 64)
    (p : BitVec 64) :
    (emp ∗ emp) ⊢ wpBlock onExit cfg missingLoadFn ab (fun _ => emp) 0 [.i64 p] := by
  ipm enter
  wp_block
  · wp_step

/-! ## 3. `bv_solve` Tier 1b `let`-Bound `BitVec 8` & Spatial-Only Full-Pure Fallback -/

/-- info: [bv_solve] closed by Tier 1b (bv8 decide) -/
#guard_msgs (substring := true) in
set_option proofLib.bv.trace true in
theorem test_bv8_let_bound_fvar
    (onExit : ProcessOutcome → Prop) (base : BitVec 64)
    (inBytes : List (BitVec 8)) (pos : Nat) (hbound : pos + 1 < inBytes.length)
    (_hsp : crowdedPers onExit base ⊢ emp) :
    let ns : BitVec 8 := inBytes[pos + 1]
    (ns - 65#8 ≤ 25#8) → ns ≠ 48#8 := by
  intro ns halpha
  bv_solve

/-- info: [bv_solve] closed by Tier 1b (bv8 decide) -/
#guard_msgs (substring := true) in
set_option proofLib.bv.trace true in
theorem test_bv8_inline_let_target
    (inBytes : List (BitVec 8)) (pos : Nat) (hbound : pos + 1 < inBytes.length) :
    let ns : BitVec 8 := inBytes[pos + 1]
    (ns - 97#8 ≤ 25#8) → ns ≠ 65#8 := by
  bv_solve

/-- info: [bv_solve] closed by Tier 1b (bv8 decide) -/
#guard_msgs (substring := true) in
set_option proofLib.bv.trace true in
theorem test_bv8_mixed_let_and_value_hyp
    (inBytes : List (BitVec 8)) (pos : Nat) (hbound : pos + 1 < inBytes.length)
    (hbr : (inBytes[pos + 1] == 65#8) = false)
    (hrange : inBytes[pos + 1] - 65#8 ≤ 25#8) :
    let ns : BitVec 8 := inBytes[pos + 1]
    ns - 66#8 ≤ 24#8 := by
  intro ns
  bv_solve

/-- info: [bv_solve] closed by Tier 1b (bv8 decide) -/
#guard_msgs (substring := true) in
set_option proofLib.bv.trace true in
theorem test_bv8_direct_indexing_subterm
    (inBytes : List (BitVec 8)) (pos : Nat) (hbound : pos + 1 < inBytes.length)
    (hbr : ((inBytes[pos + 1]).zeroExtend 64 == 65#64) = false)
    (hrange : inBytes[pos + 1] - 65#8 ≤ 25#8) :
    inBytes[pos + 1] ≠ 65#8 := by
  bv_solve

/-- info: [bv_solve] closed by Tier 1b (bv8 decide) -/
#guard_msgs (substring := true) in
set_option proofLib.bv.trace true in
theorem test_bv8_wider_let_alias
    (inBytes : List (BitVec 8)) (pos : Nat) (hbound : pos + 1 < inBytes.length) :
    let ns : BitVec 8 := inBytes[pos + 1]
    let d : BitVec 64 := ns.zeroExtend 64
    (d == 65#64) = false → d ≠ 65#64 := by
  intro ns d hne
  bv_solve

/-- Verify `pruneSpatialOnlyContext` strips `EnvsEntails`/`FnSpecAt`/`wpBlock`/`SepProp`
    hypotheses while keeping all `> 40` pure `Prop` hypotheses intact. -/
private meta def runSpatialOnlyFallbackTest : MetaM Unit := do
  let bv64 := mkApp (mkConst ``BitVec) (mkNatLit 64)
  let onExitTy ← mkArrow (mkConst ``ProcessOutcome) (mkSort Level.zero)
  let cfgTy := mkConst ``VDec.V2.CallCfg
  let abTy ← mkArrow (mkConst ``Nat) bv64
  withLocalDeclD `onExit onExitTy fun onExit =>
  withLocalDeclD `cfg cfgTy fun cfg =>
  withLocalDeclD `ab abTy fun ab =>
  withLocalDeclD `base bv64 fun base =>
  withLocalDeclD `x bv64 fun x =>
  withLocalDeclD `y bv64 fun y => do
    -- Add 5 spatial/VDec hypotheses + 40 unrelated pure hypotheses + 1 needed pure hypothesis.
    let sp1Ty ← mkAppM ``AtomSep.Entails #[mkApp2 (mkConst ``crowdedPers) onExit base, mkConst ``AtomSep.emp]
    let sp2Ty ← mkAppM ``AtomSep.IPM.EnvsEntails
      #[mkApp (mkConst ``AtomSep.IPM.Env.empty) (mkConst ``AtomSep.SepProp),
        mkApp (mkConst ``AtomSep.IPM.Env.empty) (mkConst ``AtomSep.SepProp),
        mkApp3 (mkConst ``AtomSep.ABI.V2.FnSpecAt) onExit base (mkApp (mkConst ``mkHelperSpec) (mkNatLit 0))]
    let sp3Ty ← mkAppM ``AtomSep.Entails
      #[mkConst ``AtomSep.emp,
        mkAppN (mkConst ``VDec.V2.wpBlock)
          #[onExit, cfg, mkConst ``twentyStepNoTrigFn, ab,
            ← withLocalDeclD `rv (mkApp (mkConst ``List [Level.zero]) (mkConst ``VDec.IR.Val)) fun _ =>
              mkLambdaFVars #[] (mkConst ``AtomSep.emp),
            mkNatLit 0, mkApp (mkConst ``List.nil [Level.zero]) (mkConst ``VDec.IR.Val),
            ← withLocalDeclD `rv (mkApp (mkConst ``List [Level.zero]) (mkConst ``VDec.IR.Val)) fun _ =>
              mkLambdaFVars #[] (mkConst ``AtomSep.emp)]]
    withLocalDeclD `hsp1 sp1Ty fun _ =>
    withLocalDeclD `hsp2 sp2Ty fun _ =>
    withLocalDeclD `hsp3 sp3Ty fun _ => do
      let rec addPure (i : Nat) (k : MetaM Unit) : MetaM Unit := do
        match i with
        | 0 => k
        | n + 1 =>
          let ty ← mkAppM ``LE.le #[mkNatLit 0, mkNatLit (n + 1)]
          withLocalDeclD (Name.mkSimple s!"hp{n}") ty fun _ => addPure n k
      addPure 40 do
        let hxyTy ← mkEq x y
        withLocalDeclD `hxy hxyTy fun _ => do
          let goalTy ← mkEq (← mkAppM ``HAdd.hAdd #[x, mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit 1)])
                            (← mkAppM ``HAdd.hAdd #[y, mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit 1)])
          let m ← mkFreshExprMVar goalTy
          let mPruned ← AtomSep.BV.Addr.pruneSpatialOnlyContext m.mvarId!
          mPruned.withContext do
            let lctx ← getLCtx
            let mut pureCount : Nat := 0
            for d in lctx do
              if d.isImplementationDetail then continue
              if d.userName == `hsp1 || d.userName == `hsp2 || d.userName == `hsp3 then
                throwError "pruneSpatialOnlyContext failed to strip spatial hyp {d.userName}"
              if ← isProp d.type then
                pureCount := pureCount + 1
            if pureCount < 41 then
              throwError "pruneSpatialOnlyContext dropped pure hyps: kept only {pureCount}"

run_meta runSpatialOnlyFallbackTest

/-! ## 4. Chunked `slice_atom_bytes%` at Default `maxRecDepth` -/

private def mkPatternBytes (n : Nat) : List (BitVec 8) :=
  (List.range n).map fun i => BitVec.ofNat 8 (i % 251)

private abbrev srcBytes1032 : List (BitVec 8) := mkPatternBytes 1032

-- Default `maxRecDepth` (NO `set_option maxRecDepth` override!).
private def sliced1032 : List (BitVec 8) := slice_atom_bytes% srcBytes1032 0 1032

private theorem sliced1032_length : sliced1032.length = 1032 := by decide +kernel
private theorem sliced1032_spot_first : sliced1032[0]? = some 0#8 := by decide +kernel
private theorem sliced1032_spot_mid : sliced1032[512]? = some (BitVec.ofNat 8 (512 % 251)) := by
  decide +kernel
private theorem sliced1032_spot_last : sliced1032[1031]? = some (BitVec.ofNat 8 (1031 % 251)) := by
  decide +kernel

-- Definitional equality between chunked (`> 128`-byte) `toChunkedListExpr` and flat `toListExpr`.
private meta def checkChunkedDefEq : MetaM Unit := do
  let bs := ByteArray.mk ((Array.range 160).map fun i => (i % 251).toUInt8)
  let chunked := AtomSep.ObjLink.SliceAtomBytesImpl.toChunkedListExpr bs
  let flat := AsmCore.IncludeBytes.toListExpr bs
  if !(← isDefEq chunked flat) then
    throwError "toChunkedListExpr 160 bytes is not definitionally equal to IncludeBytes.toListExpr"

run_meta checkChunkedDefEq

-- Multi-page slice (`4,096` bytes = 32 chunks) + large slice (`40,000` bytes, `> 32` chunks
-- exercising balanced nested `List.flatten` grouping) + nested `slice_atom_bytes%` streaming over
-- `List.flatten` at default `maxRecDepth`.
private def mkChunk256 (k : Nat) : List (BitVec 8) :=
  (List.range 256).map fun i => BitVec.ofNat 8 ((k * 256 + i) % 251)

private abbrev srcBytes4096 : List (BitVec 8) :=
  List.flatten ((List.range 16).map mkChunk256)

private def sliced4096 : List (BitVec 8) := slice_atom_bytes% srcBytes4096 0 4096
private theorem sliced4096_length : sliced4096.length = 4096 := by decide +kernel

private abbrev srcBytes40000 : List (BitVec 8) :=
  List.flatten ((List.range 157).map mkChunk256)

private noncomputable def sliced40000 : List (BitVec 8) := slice_atom_bytes% srcBytes40000 0 40000

private theorem sliced40000_length : sliced40000.length = 40000 := by decide +kernel

-- Re-slicing a 1,032-byte range directly out of the 40,000-byte chunked `List.flatten` term.
private def resliced1032 : List (BitVec 8) := slice_atom_bytes% sliced40000 1000 1032

private theorem resliced1032_length : resliced1032.length = 1032 := by decide +kernel
private theorem resliced1032_spot :
    resliced1032[0]? = some (BitVec.ofNat 8 (1000 % 251)) := by decide +kernel

end AtomSep.Testing.VDecBvChunkPerf
