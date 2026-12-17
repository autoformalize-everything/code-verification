/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
meta import Lean

/-!
# Performance & Regression Tests for `bv_solve` / `bv_addr` Fast-`rfl` and Spatial Pruning

Covers:
1. Non-ground `BitVec 64` affine equalities (`b + 232#64 + 32#64 = b + 264#64`) closing in Tier 0b
   (`tryCloseBvAffineEq?`) in `< 1 ms` without triggering default-transparency `rfl` unfolding
   of `BitVec.add` / `Nat.mod` / `Nat.rec`.
2. Non-affine `BitVec.ofNat` equalities under elevated `maxRecDepth` (`2000000`) closing cleanly
   without burning time across failed bare `rfl` calls in `bv_solve` or `bv_addr`.
3. Multi-chunk `ptsToUninit` splitting (`272` bytes) with pointer-offset rewrites closing in
   `< 50 ms` total.
4. `tryFastRfl?` positive coverage (closed ground `BitVec`, syntactic/reducible `BitVec`,
   universally quantified affine `BitVec`, and non-`BitVec` definitional equality) plus fast
   negative `#guard_msgs` failure on false `BitVec` equalities under `maxRecDepth 2000000`.
5. `hasSpatialDisqualifyingConst` filtering of `AtomSep.Entails`, `AtomSep.sepConj`,
   `AtomSep.bupd`, `VDec.IR.*`, and `VDec.Lift.*` hypotheses during `pruneRelevantBvContext`.
-/

set_option autoImplicit false

public section

namespace AtomSep.Testing.BvSolveRflPerf

open AtomSep

/-! ## 1. Tier 0b Reflective Affine Equality & `maxRecDepth` Stress Tests -/

/-- info: [bv_solve] closed by Tier 0b (bv_affine) -/
#guard_msgs (substring := true) in
set_option proofLib.bv.trace true in
theorem t1_affine_bv_solve (b : BitVec 64) :
    b + 232#64 + 32#64 = b + 264#64 := by
  bv_solve

/-- info: [bv_solve] closed by Tier 0b (bv_affine) -/
#guard_msgs (substring := true) in
set_option proofLib.bv.trace true in
theorem t1_affine_forall_bv_solve :
    ∀ b : BitVec 64, b - 16#64 + 48#64 = b + 32#64 := by
  bv_solve

set_option maxRecDepth 2000000 in
theorem t2_ofNat_dec_bv_solve (k : Nat) (hk : 1 ≤ k) (hk_hi : k < 2 ^ 62) :
    BitVec.ofNat 64 k + 0xffffffffffffffff#64 = BitVec.ofNat 64 (k - 1) := by
  bv_solve

set_option maxRecDepth 2000000 in
theorem t2_ofNat_dec_bv_addr (k : Nat) (hk : 1 ≤ k) (hk_hi : k < 2 ^ 62) :
    BitVec.ofNat 64 k + 0xffffffffffffffff#64 = BitVec.ofNat 64 (k - 1) := by
  bv_addr

/-! ## 2. Multi-Chunk `ptsToUninit` Split Pattern (`split_uninit_272`) -/

theorem split_uninit_272_pattern (b : BitVec 64) :
    ptsToUninit b 272 ⊢
      (ptsToUninit b 32 ∗
       ptsToUninit (b + 32#64) 32 ∗
       ptsToUninit (b + 64#64) 32 ∗
       ptsToUninit (b + 96#64) 32 ∗
       ptsToUninit (b + 128#64) 32 ∗
       ptsToUninit (b + 160#64) 32 ∗
       ptsToUninit (b + 192#64) 40 ∗
       ptsToUninit (b + 232#64) 40) := by
  have _h1 : b + 32#64 + 32#64 = b + 64#64 := by bv_solve
  have _h2 : b + 64#64 + 32#64 = b + 96#64 := by bv_solve
  have _h3 : b + 96#64 + 32#64 = b + 128#64 := by bv_solve
  have _h4 : b + 128#64 + 32#64 = b + 160#64 := by bv_solve
  have _h5 : b + 160#64 + 32#64 = b + 192#64 := by bv_solve
  have _h6 : b + 192#64 + 40#64 = b + 232#64 := by bv_solve
  have _h7 : b + 232#64 + 40#64 = b + 272#64 := by bv_solve
  stack_frame split b [32, 32, 32, 32, 32, 32, 40, 40]
  sep_perm

/-! ## 3. `tryFastRfl?` Positive & Negative Coverage -/

/-- info: [bv_solve] closed by Tier 0 (ground) -/
#guard_msgs (substring := true) in
set_option proofLib.bv.trace true in
theorem test_fast_rfl_ground_bv :
    (232#64 : BitVec 64) + 32#64 = 264#64 := by
  bv_solve

/-- info: [bv_solve] closed by Tier 0 (ground) -/
#guard_msgs (substring := true) in
set_option proofLib.bv.trace true in
theorem test_fast_rfl_syntactic_bv (b : BitVec 64) :
    b + 232#64 = b + 232#64 := by
  bv_solve

/-- info: [bv_solve] closed by Tier 0 (ground) -/
#guard_msgs (substring := true) in
set_option proofLib.bv.trace true in
theorem test_fast_rfl_reducible_let (b : BitVec 64) :
    (let y := b + 1#64; y) = b + 1#64 := by
  bv_solve

@[expose] def widgetNatId (n : Nat) : Nat := n

/-- info: [bv_solve] closed by Tier 0 (ground) -/
#guard_msgs (substring := true) in
set_option proofLib.bv.trace true in
theorem test_fast_rfl_non_bv_def (n : Nat) :
    widgetNatId n = n := by
  bv_solve

@[expose] def WIDGET_MASK : BitVec 64 := 0x8080808080808080#64

/-- Closed constant `def` inside a symbolic `BitVec` expression (e.g. after `bv_norm` reduces
    `truncate 64 (zeroExtend 128 0x8080...#64)` to `0x8080...#64` while RHS uses `WIDGET_MASK`). -/
theorem test_fast_rfl_const_def_in_symbolic_bv (x : BitVec 128) :
    BitVec.truncate 64 (x ||| BitVec.zeroExtend 128 0x8080808080808080#64) =
      x.truncate 64 ||| WIDGET_MASK := by
  bv_solve

@[expose] def widgetOrMask (x : BitVec 64) : BitVec 64 := x ||| WIDGET_MASK

/-- info: [bv_solve] closed by Tier 0 (ground) -/
#guard_msgs (substring := true) in
set_option proofLib.bv.trace true in
theorem test_fast_rfl_user_bv_def (x : BitVec 64) :
    widgetOrMask x = x ||| 0x8080808080808080#64 := by
  bv_solve

/-- info: [bv_solve] closed by Tier 0 (ground) -/
#guard_msgs (substring := true) in
set_option proofLib.bv.trace true in
theorem test_fast_rfl_unfolded_evalBitfield (bits : BitVec 64) :
    Arm64.evalBitfield .W64 .UBFM 0#64 bits 63 51 = (bits &&& 0xfffffffffffff#64) <<< 1 := by
  unfold Arm64.evalBitfield
  bv_solve

-- Negative `#guard_msgs` test: false non-ground `BitVec 64` equality under `maxRecDepth 2000000`
-- fails fast without hanging in default-transparency `rfl`.
/-- error: bv_solve: all kernel tiers (0–6) failed to close the goal -/
#guard_msgs in
set_option maxRecDepth 2000000 in
example (k : Nat) (hk : 1 ≤ k) (hk_hi : k < 2 ^ 62) :
    BitVec.ofNat 64 k + 0xfffffffffffffffe#64 = BitVec.ofNat 64 (k - 1) := by
  bv_solve

/-- error: bv_addr: failed to close goal -/
#guard_msgs (substring := true) in
set_option maxRecDepth 2000000 in
example (k : Nat) (hk : 1 ≤ k) (hk_hi : k < 2 ^ 62) :
    BitVec.ofNat 64 k + 0xfffffffffffffffe#64 = BitVec.ofNat 64 (k - 1) := by
  bv_addr

/-! ## 4. Spatial Disqualifier Coverage (`AtomSep.Entails`, `sepConj`, `bupd`, `VDec.IR`, `VDec.Lift`) -/

def WidgetOwn (p : BitVec 64) (n : Nat) : SepProp :=
  ptsToUninit p n

/-- Even when `WidgetOwn` hides `AtomSep.SepProp`, hypotheses containing `Entails` (`⊢`),
    `sepConj` (`∗`), `bupd` (`|==>`), `VDec.IR.*`, or `VDec.Lift.*` are disqualified by
    `hasSpatialDisqualifyingConst` and dropped by `pruneRelevantBvContext`. -/
theorem test_spatial_disqualifiers_pruned
    (p : BitVec 64) (k : Nat) (hk : 1 ≤ k) (hk_hi : k < 2 ^ 62)
    (_hEnt : WidgetOwn p k ⊢ WidgetOwn (p + 8#64) k)
    (_hSep : WidgetOwn p k ⊢ |==> (WidgetOwn p k ∗ WidgetOwn (p + 16#64) k)) :
    BitVec.ofNat 64 k + 0xffffffffffffffff#64 = BitVec.ofNat 64 (k - 1) := by
  run_tac do
    let g ← Lean.Elab.Tactic.getMainGoal
    g.withContext do
      let lctx ← Lean.getLCtx
      for name in #[`_hEnt, `_hSep] do
        let some decl := lctx.findFromUserName? name
          | throwError "missing hypothesis {name}"
        unless AtomSep.BV.Addr.hasSpatialDisqualifyingConst decl.type do
          throwError "expected hasSpatialDisqualifyingConst = true for {name}"
      for nm in #[`AtomSep.Entails, `AtomSep.sepConj, `AtomSep.bupd,
                  `VDec.IR.State, `VDec.Lift.FnCert] do
        unless AtomSep.BV.Addr.hasSpatialDisqualifyingConst (Lean.mkConst nm) do
          throwError "expected hasSpatialDisqualifyingConst = true for {nm}"
      let some declK := lctx.findFromUserName? `hk
        | throwError "missing hypothesis hk"
      if AtomSep.BV.Addr.hasSpatialDisqualifyingConst declK.type then
        throwError "expected hasSpatialDisqualifyingConst = false for hk"
  bv_solve

/-! ## 4b. Disjoint-OR Shift & Bitwise Mask Fallthrough Performance Regressions -/

/-- info: [bv_solve] closed by Tier 1c (disjoint-OR bv_omega) -/
#guard_msgs (substring := true) in
set_option proofLib.bv.trace true in
theorem test_tag_lo_shl8_mask (n : Nat) (ty : BitVec 64) (hty : ty < 8#64) :
    ((((BitVec.ofNat 64 n <<< 8) ||| ty).truncate 32) &&& 0x7#32) = ty.truncate 32 := by
  bv_solve

/-- info: [bv_solve] closed by Tier 1c (disjoint-OR bv_omega) -/
#guard_msgs (substring := true) in
set_option proofLib.bv.trace true in
theorem test_tag_shr8_disjoint_or (n : Nat) (hn : n < 2 ^ 56) (ty : BitVec 64)
    (hty : ty < 256#64) :
    (((BitVec.ofNat 64 n <<< 8) ||| ty) >>> 8) = BitVec.ofNat 64 n := by
  have hbv : BitVec.ofNat 64 n < BitVec.ofNat 64 (2 ^ 56) := by
    rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; exact hn
  bv_solve

/-- Disjoint shifted OR truncated to the low byte. -/
theorem test_tag_b0_shl8_trunc (n : Nat) (ty : BitVec 64) :
    (((BitVec.ofNat 64 n <<< 8) ||| ty).truncate 8) = ty.truncate 8 := by
  bv_solve

-- Non-power-of-two mask over a shifted OR skips futile `bv_arith` / redundant `grind`
-- passes and falls through cleanly to Tier 5 (`bv_kernel`).
/-- info: [bv_solve] closed by Tier 5 (bv_kernel) -/
#guard_msgs (substring := true) in
set_option proofLib.bv.trace true in
theorem test_tag_nonmask_and_kernel_fallthrough (n : Nat) (ty : BitVec 64) :
    ((((BitVec.ofNat 64 n <<< 8) ||| ty).truncate 32) &&& 0x5#32) = (ty.truncate 32 &&& 0x5#32) := by
  bv_solve

/-- Wrapper-projected list lookup containing `0#64 ||| x` and sibling bitwise entries must
    still close cleanly via Tier 3b `grind` within the capped heartbeat budget. -/
theorem test_wrapper_list_or_zero_proj (ctx a2 : BitVec 64) :
    (match ([some (0#64 ||| ctx), some (a2 &&& 0xffffffffffffff00#64)][0]?.getD (some 0#64)) with
     | some v => v
     | none => 0#64) = ctx := by
  bv_solve

-- Mixed bitwise + non-bitblastable `Nat` goal: Tier 4 defers bitwise goals past Tier 5
-- (`bv_kernel`), Tiers 5 and 6 fail on the uninterpreted `Nat` function, and the post-Tier-6
-- deferred Tier 4 fallback closes it cleanly via `bvDisjointOrCore` + `bv_arith`.
/-- info: [bv_solve] closed by Tier 4 (post-SAT pruned hybrid) -/
#guard_msgs (substring := true) in
set_option proofLib.bv.trace true in
theorem test_post_tier6_mixed_nat_bitwise_fallback (f : Nat → Nat) (n : Nat) (x y : BitVec 64)
    (hx : x.toNat = f n) (hy : y.toNat < 2 ^ 50) :
    ((x &&& 0x7#64) ||| (y <<< 3)).toNat = f n % 8 + y.toNat * 8 := by
  bv_solve

-- Mixed `ConditionHolds` + `subPState` + disjoint bitwise OR over an uninterpreted `Nat` function:
-- closed cleanly by the post-Tier-6 deferred Tier 4 fallback after Tiers 5 and 6 fail.
/-- info: [bv_solve] closed by Tier 4 (post-SAT pruned hybrid) -/
#guard_msgs (substring := true) in
set_option proofLib.bv.trace true in
theorem test_post_tier6_cond_subpstate_bitwise_fallback (f : Nat → Nat) (n : Nat)
    (x y : BitVec 64) (hx : x.toNat = f n) (hy : y.toNat < 2 ^ 50) :
    Arm64.ConditionHolds .CC
      (AtomSep.subPState ((x &&& 0x7#64) ||| (y <<< 3))
        (BitVec.ofNat 64 (f n % 8 + y.toNat * 8 + 1))) = true := by
  bv_solve

-- Full-pure post-Tier-6 fallback: when a needed `Nat` bound sits beyond `pruneRelevantBvContext`'s
-- transitive cone, pruning drops it, Tiers 5 and 6 fail, and the post-Tier-6 full-pure Tier 4
-- fallback closes the goal cleanly.
/-- info: [bv_solve] closed by Tier 4 (post-SAT full pure hybrid) -/
#guard_msgs (substring := true) in
set_option proofLib.bv.trace true in
theorem test_post_tier6_full_pure_bitwise_fallback (f : Nat → Nat) (n : Nat)
    (x y : BitVec 64) (k1 k2 k3 k4 k5 k6 k7 k8 k9 : Nat)
    (hk9 : k9 < 2 ^ 50)
    (h9 : k8 ≤ k9) (h8 : k7 ≤ k8) (h7 : k6 ≤ k7) (h6 : k5 ≤ k6) (h5 : k4 ≤ k5)
    (h4 : k3 ≤ k4) (h3 : k2 ≤ k3) (h2 : k1 ≤ k2) (h1 : y.toNat ≤ k1)
    (hx : x.toNat = f n) :
    ((x &&& 0x7#64) ||| (y <<< 3)).toNat = f n % 8 + y.toNat * 8 := by
  bv_solve

-- Negative `#guard_msgs` test: false mixed bitwise goal still fails cleanly after post-Tier-6 fallback.
/-- error: bv_solve: all kernel tiers (0–6) failed to close the goal -/
#guard_msgs in
example (f : Nat → Nat) (n : Nat) :
    (BitVec.ofNat 64 (f n) &&& 0x7#64) = BitVec.ofNat 64 (f n % 16) := by
  bv_solve

/-! ## 5. Axiom Hygiene Checks -/

/--
info: 'AtomSep.Testing.BvSolveRflPerf.t1_affine_bv_solve' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms t1_affine_bv_solve

/--
info: 'AtomSep.Testing.BvSolveRflPerf.t2_ofNat_dec_bv_solve' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms t2_ofNat_dec_bv_solve

/--
info: 'AtomSep.Testing.BvSolveRflPerf.split_uninit_272_pattern' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms split_uninit_272_pattern

/--
info: 'AtomSep.Testing.BvSolveRflPerf.test_tag_lo_shl8_mask' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms test_tag_lo_shl8_mask

/--
info: 'AtomSep.Testing.BvSolveRflPerf.test_tag_shr8_disjoint_or' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms test_tag_shr8_disjoint_or

/--
info: 'AtomSep.Testing.BvSolveRflPerf.test_tag_nonmask_and_kernel_fallthrough' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms test_tag_nonmask_and_kernel_fallthrough

/--
info: 'AtomSep.Testing.BvSolveRflPerf.test_post_tier6_mixed_nat_bitwise_fallback' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms test_post_tier6_mixed_nat_bitwise_fallback

/--
info: 'AtomSep.Testing.BvSolveRflPerf.test_post_tier6_cond_subpstate_bitwise_fallback' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms test_post_tier6_cond_subpstate_bitwise_fallback

/--
info: 'AtomSep.Testing.BvSolveRflPerf.test_post_tier6_full_pure_bitwise_fallback' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms test_post_tier6_full_pure_bitwise_fallback

end AtomSep.Testing.BvSolveRflPerf

end
