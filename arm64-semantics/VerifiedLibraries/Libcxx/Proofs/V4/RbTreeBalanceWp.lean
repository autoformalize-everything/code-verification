/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V4.Upper
public import VerifiedLibraries.Libcxx.Proofs.Containers.RbPtrTreeAt
public import VerifiedLibraries.Libcxx.Generated.TreeBalanceAfterInsertDecomp

import ProofLib.Core.V4.Tactics
import ProofLib.Sep.Tactics
import VerifiedLibraries.Libcxx.Proofs.ShallowHelpers
import VerifiedLibraries.Libcxx.Proofs.V4.RbTreeWpHelpers

/-!
# ProofLib V4 `wpFnTerm` Proof for `std::__1::__tree_balance_after_insert`

Verifies `treeBalanceAfterInsert_l2` (`TreeBalanceAfterInsertDecomp.lean`) parametrically over an arbitrary node
payload predicate `pay : BitVec 64 → α → SepProp`, starting from an uninitialized color byte
`[xPtr + 24]` and proving full red-black invariant restoration (`RbBalPost`):
- Right-rotation epilogue (`block27_wp`, `block25_wp`) and left-rotation epilogue
  (`block35_wp`, `block33_wp`).
- Inner LR/RL double-rotation prefixes (`block14_wp`, `block13_wp`, `block17_wp`, `block11_wp`).
- Upward recoloring back-edge (`block2_wp`) and main loop (`block3_wp`, strong induction on
  zipper length).
- Entry theorem `treeBalanceAfterInsert_wpFnTerm`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Libcxx

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.L1 ProofLib.V4.Tactics ProofLib.Arm64.V4
open VerifiedLibraries.Libcxx.Generated.TreeBalanceAfterInsertDecomp

/-! ## 1. Pure & Spatial Helpers -/

private theorem opMapVars_store (f : VarId → VarId) (w : MemW) (a v : VarId) :
    L2.opMapVars f (.store w a v) = .store w (f a) (f v) := rfl

private theorem stepOp_store (st : List L2.Fact) (w : MemW) (a v : VarId) :
    L2.Fact.stepOp st (.store w a v) = st := rfl

private theorem resolveAlias_nil (v : VarId) :
    L2.Fact.resolveAlias [] v = v := rfl

local macro "wp_norm_l2" : tactic => `(tactic| (
  try (
    repeat first
      | rw [opMapVars_store]
      | rw [stepOp_store]
      | rw [resolveAlias_nil]
      | rw [List.getD_cons_zero]
      | rw [List.getD_cons_succ]
      | rw [List.getD_nil]
      | rw [ProofLib.V4.Tactics.val_encodeLE_w64]
      | rw [ProofLib.V4.Tactics.val_encodeLE_w8]
      | rw [ProofLib.V4.Tactics.val_decodeLE_w64]
      | rw [ProofLib.V4.Tactics.val_decodeLE_w8]
      | rw [ProofLib.V4.Tactics.val_as64_int64]
      | rw [Val.asInt_int]
      | rw [dite_true])))

local macro "wp_blk_steps" : tactic => `(tactic| (
  wp_erased_steps
  wp_norm_l2
  try wp_erased_steps
  try ((conv => rhs; arg 8; whnf); wp_erased_term)
  wp_norm_l2
))

section Helpers

variable {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
  {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}

private abbrev balPost {α : Type} (pay : BitVec 64 → α → SepProp)
    (endNode : BitVec 64) (refTree : Pure.RbPtrTree α) : List Val → SepProp :=
  fun _ => |==> RbBalPost pay endNode refTree

private abbrev balWp {α : Type} (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64)
    (onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (pay : BitVec 64 → α → SepProp) (endNode : BitVec 64) (refTree : Pure.RbPtrTree α)
    (blkId : BlockId) (args : List Val) : SepProp :=
  wpBlockTerm arm64V4Arch .erased envCtx cfg treeBalanceAfterInsert_l2 ab
    (balPost pay endNode refTree) (balPost pay endNode refTree) onExit blkId args

private theorem rbBalPost_bupd_intro {α : Type} {pay : BitVec 64 → α → SepProp}
    {endNode : BitVec 64} {refTree newTree : Pure.RbPtrTree α}
    (hEnt : newTree.toEntries = refTree.toEntries)
    (hInv : newTree.RbInv)
    (hAllNe : refTree.AllPtrsNe endNode) :
    (ptsTo endNode .full (Arm64.leBytes64 newTree.rootPtr) ∗
      RbPtrTreeOwn pay endNode newTree) ⊢
      |==> RbBalPost pay endNode refTree := by
  refine Entails.trans ?_ (bupd_intro _)
  refine Entails.trans ?_ (sepExists_intro _ newTree)
  exact pure_sepConj_intro_left ⟨hEnt, hInv, Pure.RbPtrTree.allPtrsNe_of_toEntries_eq hEnt.symm hAllNe⟩
    (Entails.refl _)

private theorem block39_wp {α : Type} {pay : BitVec 64 → α → SepProp}
    {endNode : BitVec 64} {refTree : Pure.RbPtrTree α} :
    (|==> RbBalPost pay endNode refTree) ⊢
      balWp envCtx cfg ab onExit pay endNode refTree 39 [] := by
  refine wpBlockTerm_step_eq (hBlk := rfl) ?_
  exact wpOps_ret (Entails.refl _)

private theorem entails_ne_tree_root {α : Type} (pay : BitVec 64 → α → SepProp)
    {p par w : BitVec 64} {t : Pure.RbPtrTree α} {P Q : SepProp}
    (hp : p ≠ 0#64)
    (hcarve : P ⊢ ptsTo p .full (Arm64.leBytes64 w) ∗ RbPtrTreeOwn pay par t)
    (hk : p ≠ t.rootPtr → P ⊢ Q) : P ⊢ Q := by
  cases t with
  | empty => exact hk hp
  | node n b a l r => exact entails_ne_node_root hcarve hk

private theorem entails_rbNodePay_addrWf {α : Type} (pay : BitVec 64 → α → SepProp)
    (n : BitVec 64) (a : α) {P Q : SepProp}
    (hcarve : P ⊢ RbNodePay pay n a)
    (hk : Pure.RbNodeAddrWf n → P ⊢ Q) : P ⊢ Q := by
  refine Entails.trans (assert_pure_left (Entails.trans hcarve (sepConj_elim_left _ _))) ?_
  exact pure_sepConj_elim_left hk

private theorem rbZipperRootPtr_ne_self_of_cons {α : Type} (pay : BitVec 64 → α → SepProp)
    (endNode p : BitVec 64) (s : Pure.RbPtrStep α) (rest : List (Pure.RbPtrStep α))
    {w : BitVec 64} {P Q : SepProp}
    (hcarve : P ⊢ ptsTo p .full (Arm64.leBytes64 w) ∗ RbPtrZipperOwn pay endNode p (s :: rest))
    (hk : p ≠ Pure.rbZipperRootPtr p (s :: rest) → P ⊢ Q) : P ⊢ Q :=
  entails_ne_zipper_rootPtr hcarve (fun _ hne => hk hne)

private theorem rbPlugZipper_rbInv_black {α : Type} {rest : List (Pure.RbPtrStep α)}
    {t : Pure.RbPtrTree α} {bh : Nat}
    (hb : t.isBlackRoot = true) (hcwf : t.ColorWf) (hbh : t.blackHeight? = some bh)
    (hrcwf : Pure.RbZipperColorWf rest) (hrbh : Pure.RbZipperBh rest bh) :
    (Pure.rbPlugZipper rest t).RbInv :=
  Pure.rbPlugZipper_rbInv hcwf hbh hrcwf hrbh (by cases rest <;> simp [Pure.RbZipperCompat, hb])

private theorem eval_isBlack_test (b : Bool) :
    (((if b then 1#8 else 0#8).zeroExtend 64 &&& 1#64) != 0#64) = b := by
  cases b <;> decide

private theorem eval_cmp_eq_self (x : BitVec 64) : (x == x) = true := by
  simp

private theorem eval_cmp_eq_false_of_ne {x y : BitVec 64} (h : x ≠ y) :
    (x == y) = false := by
  simp [h]

private theorem eval_cmp_ne_self (x : BitVec 64) : (x != x) = false := by
  simp

private theorem eval_cmp_ne_true_of_ne {x y : BitVec 64} (h : x ≠ y) :
    (x != y) = true := by
  simp [h]

private theorem bv64_zero_or (x : BitVec 64) : 0#64 ||| x = x := by simp
private theorem nodePtr_left {α : Type} (p : BitVec 64) (b : Bool) (d : α) (r : Pure.RbPtrTree α) :
    (Pure.RbPtrStep.left p b d r).nodePtr = p := rfl
private theorem nodePtr_right {α : Type} (p : BitVec 64) (b : Bool) (d : α) (l : Pure.RbPtrTree α) :
    (Pure.RbPtrStep.right p b d l).nodePtr = p := rfl

/-! ## 2. Right-Rotation Epilogue (Blocks 25..30) -/

/-- Blocks 27 → (28 | 29) → 30 → `ret`: links rotated `top` into `g`'s parent (`endNode` or
    `rest`), attaches `g` as `top`'s right child, and closes `RbBalPost`. -/
private theorem block27_wp {α : Type} {pay : BitVec 64 → α → SepProp}
    {endNode g top : BitVec 64} {gData topData : α}
    {topL topR gR : Pure.RbPtrTree α} {rest : List (Pure.RbPtrStep α)} {bh : Nat}
    {refTree : Pure.RbPtrTree α}
    (htopL_cwf : topL.ColorWf) (htopR_cwf : topR.ColorWf) (hgR_cwf : gR.ColorWf)
    (htopR_b : topR.isBlackRoot = true) (hgR_b : gR.isBlackRoot = true)
    (htopL_bh : topL.blackHeight? = some bh) (htopR_bh : topR.blackHeight? = some bh)
    (hgR_bh : gR.blackHeight? = some bh)
    (hrest_cwf : Pure.RbZipperColorWf rest) (hrest_bh : Pure.RbZipperBh rest (bh + 1))
    (hEnt : (Pure.rbPlugZipper rest
      (.node top true topData topL (.node g false gData topR gR))).toEntries = refTree.toEntries)
    (hAllNe : refTree.AllPtrsNe endNode) :
    (ptsTo endNode .full (Arm64.leBytes64 (Pure.rbZipperRootPtr g rest)) ∗
      RbPtrZipperOwn pay endNode g rest ∗
      RbNodeFieldsOwn pay g topR.rootPtr gR.rootPtr (Pure.rbZipperPar endNode rest) false gData ∗
      RbPtrTreeOwn pay g topR ∗
      RbPtrTreeOwn pay g gR ∗
      RbNodeFieldsOwn pay top topL.rootPtr topR.rootPtr g true topData ∗
      RbPtrTreeOwn pay top topL) ⊢
      balWp envCtx cfg ab onExit pay endNode refTree 27 [.int .w64 g, .int .w64 top] := by
  have hNewInv : (Pure.rbPlugZipper rest
      (.node top true topData topL (.node g false gData topR gR))).RbInv := by
    have hgCwf : (Pure.RbPtrTree.node g false gData topR gR).ColorWf :=
      ⟨fun _ => ⟨htopR_b, hgR_b⟩, htopR_cwf, hgR_cwf⟩
    have hgBh := Pure.RbPtrTree.blackHeight?_node_of_eq (n := g) (a := gData) false htopR_bh hgR_bh
    have htCwf : (Pure.RbPtrTree.node top true topData topL
        (.node g false gData topR gR)).ColorWf :=
      ⟨fun h => absurd h (by decide), htopL_cwf, hgCwf⟩
    have htBh := Pure.RbPtrTree.blackHeight?_node_of_eq (n := top) (a := topData) true htopL_bh hgBh
    exact rbPlugZipper_rbInv_black rfl htCwf htBh hrest_cwf hrest_bh
  have hBlk30 :
      (ptsTo endNode .full (Arm64.leBytes64 (Pure.rbZipperRootPtr top rest)) ∗
        RbPtrZipperOwn pay endNode top rest ∗
        RbNodeFieldsOwn pay g topR.rootPtr gR.rootPtr (Pure.rbZipperPar endNode rest) false gData ∗
        RbPtrTreeOwn pay g topR ∗
        RbPtrTreeOwn pay g gR ∗
        RbNodeFieldsOwn pay top topL.rootPtr topR.rootPtr (Pure.rbZipperPar endNode rest) true topData ∗
        RbPtrTreeOwn pay top topL) ⊢
        balWp envCtx cfg ab onExit pay endNode refTree 30 [.int .w64 g, .int .w64 top] := by
    refine wpBlockTerm_step_eq (hBlk := rfl) ?_
    dsimp only [RbNodeFieldsOwn]
    wp_blk_steps
    refine Entails.trans ?_ (rbBalPost_bupd_intro (newTree := Pure.rbPlugZipper rest
      (.node top true topData topL (.node g false gData topR gR))) hEnt hNewInv hAllNe)
    rw [Pure.rbPlugZipper_rootPtr, rbPtrZipperOwn_plug_eq]
    dsimp only [Pure.RbPtrTree.rootPtr, RbPtrTreeOwn, RbNodeFieldsOwn]
    sep_perm
  cases rest with
  | nil =>
    dsimp only [Pure.rbZipperRootPtr, Pure.rbZipperPar, RbPtrZipperOwn] at hBlk30 ⊢
    refine wpBlockTerm_step_eq (hBlk := rfl) ?_
    dsimp only [RbNodeFieldsOwn]
    wp_blk_steps
    simp only [eval_cmp_eq_self, ↓reduceIte]
    refine wpBlockTerm_step_eq (hBlk := rfl) ?_
    wp_blk_steps
    refine Entails.trans ?_ hBlk30
    dsimp only [RbNodeFieldsOwn]; sep_perm
  | cons s rest' =>
    cases s with
    | left gg ggB ggD ggR =>
      dsimp only [Pure.rbZipperRootPtr, Pure.rbZipperPar, Pure.RbPtrStep.nodePtr,
        RbPtrZipperOwn, RbPtrStepOwn] at hBlk30 ⊢
      refine wpBlockTerm_step_eq (hBlk := rfl) ?_
      dsimp only [RbNodeFieldsOwn]
      wp_blk_steps
      simp only [eval_cmp_eq_self, ↓reduceIte]
      refine wpBlockTerm_step_eq (hBlk := rfl) ?_
      wp_blk_steps
      refine Entails.trans ?_ hBlk30
      dsimp only [RbNodeFieldsOwn]; sep_perm
    | right gg ggB ggD ggL =>
      dsimp only [Pure.rbZipperRootPtr, Pure.rbZipperPar, Pure.RbPtrStep.nodePtr,
        RbPtrZipperOwn, RbPtrStepOwn] at hBlk30 ⊢
      dsimp only [RbNodeFieldsOwn]
      refine entails_rbNodePay_addrWf pay g gData (by sep_perm) fun ⟨hgNe0, _, _⟩ => ?_
      refine entails_ne_tree_root pay hgNe0 (par := gg) (t := ggL) (w := topR.rootPtr)
        (by sep_perm) fun hgNeGgL => ?_
      refine wpBlockTerm_step_eq (hBlk := rfl) ?_
      wp_blk_steps
      simp only [eval_cmp_eq_false_of_ne hgNeGgL, Bool.false_eq_true, ↓reduceIte]
      refine wpBlockTerm_step_eq (hBlk := rfl) ?_
      wp_blk_steps
      refine Entails.trans ?_ hBlk30
      dsimp only [RbNodeFieldsOwn]; sep_perm

/-- Blocks 25 → (26 | 27): colors `top` black and `g` red, swings `topR` under `g.__left_`,
    reparents `topR` if non-empty, and finishes via `block27_wp`. -/
private theorem block25_wp {α : Type} {pay : BitVec 64 → α → SepProp}
    {endNode g top : BitVec 64} {gData topData : α}
    {topL topR gR : Pure.RbPtrTree α} {rest : List (Pure.RbPtrStep α)} {bh : Nat}
    {refTree : Pure.RbPtrTree α}
    (htopL_cwf : topL.ColorWf) (htopR_cwf : topR.ColorWf) (hgR_cwf : gR.ColorWf)
    (htopR_b : topR.isBlackRoot = true) (hgR_b : gR.isBlackRoot = true)
    (htopL_bh : topL.blackHeight? = some bh) (htopR_bh : topR.blackHeight? = some bh)
    (hgR_bh : gR.blackHeight? = some bh)
    (hrest_cwf : Pure.RbZipperColorWf rest) (hrest_bh : Pure.RbZipperBh rest (bh + 1))
    (hEnt : (Pure.rbPlugZipper rest
      (.node top true topData topL (.node g false gData topR gR))).toEntries = refTree.toEntries)
    (hAllNe : refTree.AllPtrsNe endNode) :
    (ptsTo endNode .full (Arm64.leBytes64 (Pure.rbZipperRootPtr g rest)) ∗
      RbPtrZipperOwn pay endNode g rest ∗
      RbNodeFieldsOwn pay g top gR.rootPtr (Pure.rbZipperPar endNode rest) true gData ∗
      RbPtrTreeOwn pay g gR ∗
      RbNodeFieldsOwn pay top topL.rootPtr topR.rootPtr g false topData ∗
      RbPtrTreeOwn pay top topL ∗
      RbPtrTreeOwn pay top topR) ⊢
      balWp envCtx cfg ab onExit pay endNode refTree 25
        [.int .w64 top, .int .w64 g, .int .w64 top] := by
  have h27 := block27_wp (envCtx := envCtx) (cfg := cfg) (ab := ab) (onExit := onExit)
    (pay := pay) (endNode := endNode) (g := g) (top := top) (gData := gData) (topData := topData)
    (topL := topL) (topR := topR) (gR := gR) (rest := rest) (bh := bh) (refTree := refTree)
    htopL_cwf htopR_cwf hgR_cwf htopR_b hgR_b htopL_bh htopR_bh hgR_bh hrest_cwf hrest_bh hEnt hAllNe
  refine wpBlockTerm_step_eq (hBlk := rfl) ?_
  dsimp only [RbNodeFieldsOwn]
  wp_blk_steps
  cases topR with
  | empty =>
    simp only [Pure.RbPtrTree.rootPtr, eval_cmp_eq_self, ↓reduceIte]
    refine Entails.trans ?_ h27
    dsimp only [Pure.RbPtrTree.rootPtr, RbNodeFieldsOwn, RbPtrTreeOwn]
    simp only [Bool.false_eq_true, ↓reduceIte]; sep_perm
  | node rn rb rd rl rr =>
    dsimp only [Pure.RbPtrTree.rootPtr, RbPtrTreeOwn, RbNodeFieldsOwn] at h27 ⊢
    refine entails_rbNodePay_addrWf pay rn rd (by sep_perm) fun ⟨hrn, _, _⟩ => ?_
    simp only [eval_cmp_eq_false_of_ne hrn, Bool.false_eq_true, ↓reduceIte]
    refine wpBlockTerm_step_eq (hBlk := rfl) ?_
    wp_blk_steps
    refine Entails.trans ?_ h27
    simp only [Bool.false_eq_true, ↓reduceIte]; sep_perm

/-! ## 3. Left-Rotation Epilogue (Blocks 33..38 → 39) -/

/-- Blocks 35 → (36 | 37) → 38 → 39: links rotated `top` into `g`'s parent (`endNode` or `rest`),
    attaches `g` as `top`'s left child, and closes `RbBalPost`. -/
private theorem block35_wp {α : Type} {pay : BitVec 64 → α → SepProp}
    {endNode g top : BitVec 64} {gData topData : α}
    {gL topL topR : Pure.RbPtrTree α} {rest : List (Pure.RbPtrStep α)} {bh : Nat}
    {refTree : Pure.RbPtrTree α}
    (hgL_cwf : gL.ColorWf) (htopL_cwf : topL.ColorWf) (htopR_cwf : topR.ColorWf)
    (hgL_b : gL.isBlackRoot = true) (htopL_b : topL.isBlackRoot = true)
    (hgL_bh : gL.blackHeight? = some bh) (htopL_bh : topL.blackHeight? = some bh)
    (htopR_bh : topR.blackHeight? = some bh)
    (hrest_cwf : Pure.RbZipperColorWf rest) (hrest_bh : Pure.RbZipperBh rest (bh + 1))
    (hEnt : (Pure.rbPlugZipper rest
      (.node top true topData (.node g false gData gL topL) topR)).toEntries = refTree.toEntries)
    (hAllNe : refTree.AllPtrsNe endNode) :
    (ptsTo endNode .full (Arm64.leBytes64 (Pure.rbZipperRootPtr g rest)) ∗
      RbPtrZipperOwn pay endNode g rest ∗
      RbNodeFieldsOwn pay g gL.rootPtr topL.rootPtr (Pure.rbZipperPar endNode rest) false gData ∗
      RbPtrTreeOwn pay g gL ∗
      RbPtrTreeOwn pay g topL ∗
      RbNodeFieldsOwn pay top topL.rootPtr topR.rootPtr g true topData ∗
      RbPtrTreeOwn pay top topR) ⊢
      balWp envCtx cfg ab onExit pay endNode refTree 35 [.int .w64 top, .int .w64 g] := by
  have hNewInv : (Pure.rbPlugZipper rest
      (.node top true topData (.node g false gData gL topL) topR)).RbInv := by
    have hgCwf : (Pure.RbPtrTree.node g false gData gL topL).ColorWf :=
      ⟨fun _ => ⟨hgL_b, htopL_b⟩, hgL_cwf, htopL_cwf⟩
    have hgBh := Pure.RbPtrTree.blackHeight?_node_of_eq (n := g) (a := gData) false hgL_bh htopL_bh
    have htCwf : (Pure.RbPtrTree.node top true topData
        (.node g false gData gL topL) topR).ColorWf :=
      ⟨fun h => absurd h (by decide), hgCwf, htopR_cwf⟩
    have htBh := Pure.RbPtrTree.blackHeight?_node_of_eq (n := top) (a := topData) true hgBh htopR_bh
    exact rbPlugZipper_rbInv_black rfl htCwf htBh hrest_cwf hrest_bh
  have hBlk38 :
      (ptsTo endNode .full (Arm64.leBytes64 (Pure.rbZipperRootPtr top rest)) ∗
        RbPtrZipperOwn pay endNode top rest ∗
        RbNodeFieldsOwn pay g gL.rootPtr topL.rootPtr (Pure.rbZipperPar endNode rest) false gData ∗
        RbPtrTreeOwn pay g gL ∗
        RbPtrTreeOwn pay g topL ∗
        RbNodeFieldsOwn pay top topL.rootPtr topR.rootPtr (Pure.rbZipperPar endNode rest) true topData ∗
        RbPtrTreeOwn pay top topR) ⊢
        balWp envCtx cfg ab onExit pay endNode refTree 38 [.int .w64 top, .int .w64 g] := by
    refine wpBlockTerm_step_eq (hBlk := rfl) ?_
    dsimp only [RbNodeFieldsOwn]
    wp_blk_steps
    refine Entails.trans ?_ block39_wp
    refine Entails.trans ?_ (rbBalPost_bupd_intro (newTree := Pure.rbPlugZipper rest
      (.node top true topData (.node g false gData gL topL) topR)) hEnt hNewInv hAllNe)
    rw [Pure.rbPlugZipper_rootPtr, rbPtrZipperOwn_plug_eq]
    dsimp only [Pure.RbPtrTree.rootPtr, RbPtrTreeOwn, RbNodeFieldsOwn]
    sep_perm
  cases rest with
  | nil =>
    dsimp only [Pure.rbZipperRootPtr, Pure.rbZipperPar, RbPtrZipperOwn] at hBlk38 ⊢
    refine wpBlockTerm_step_eq (hBlk := rfl) ?_
    dsimp only [RbNodeFieldsOwn]
    wp_blk_steps
    simp only [eval_cmp_eq_self, ↓reduceIte]
    refine wpBlockTerm_step_eq (hBlk := rfl) ?_
    wp_blk_steps
    refine Entails.trans ?_ hBlk38
    dsimp only [RbNodeFieldsOwn]; sep_perm
  | cons s rest' =>
    cases s with
    | left gg ggB ggD ggR =>
      dsimp only [Pure.rbZipperRootPtr, Pure.rbZipperPar, Pure.RbPtrStep.nodePtr,
        RbPtrZipperOwn, RbPtrStepOwn] at hBlk38 ⊢
      refine wpBlockTerm_step_eq (hBlk := rfl) ?_
      dsimp only [RbNodeFieldsOwn]
      wp_blk_steps
      simp only [eval_cmp_eq_self, ↓reduceIte]
      refine wpBlockTerm_step_eq (hBlk := rfl) ?_
      wp_blk_steps
      refine Entails.trans ?_ hBlk38
      dsimp only [RbNodeFieldsOwn]; sep_perm
    | right gg ggB ggD ggL =>
      dsimp only [Pure.rbZipperRootPtr, Pure.rbZipperPar, Pure.RbPtrStep.nodePtr,
        RbPtrZipperOwn, RbPtrStepOwn] at hBlk38 ⊢
      dsimp only [RbNodeFieldsOwn]
      refine entails_rbNodePay_addrWf pay g gData (by sep_perm) fun ⟨hgNe0, _, _⟩ => ?_
      refine entails_ne_tree_root pay hgNe0 (par := gg) (t := ggL) (w := gL.rootPtr)
        (by sep_perm) fun hgNeGgL => ?_
      refine wpBlockTerm_step_eq (hBlk := rfl) ?_
      wp_blk_steps
      simp only [eval_cmp_eq_false_of_ne hgNeGgL, Bool.false_eq_true, ↓reduceIte]
      refine wpBlockTerm_step_eq (hBlk := rfl) ?_
      wp_blk_steps
      refine Entails.trans ?_ hBlk38
      dsimp only [RbNodeFieldsOwn]; sep_perm

/-- Blocks 33 → (34 | 35): colors `top` black and `g` red, swings `topL` under `g.__right_`,
    reparents `topL` if non-empty, and finishes via `block35_wp`. -/
private theorem block33_wp {α : Type} {pay : BitVec 64 → α → SepProp}
    {endNode g top : BitVec 64} {gData topData : α}
    {gL topL topR : Pure.RbPtrTree α} {rest : List (Pure.RbPtrStep α)} {bh : Nat}
    {refTree : Pure.RbPtrTree α}
    (hgL_cwf : gL.ColorWf) (htopL_cwf : topL.ColorWf) (htopR_cwf : topR.ColorWf)
    (hgL_b : gL.isBlackRoot = true) (htopL_b : topL.isBlackRoot = true)
    (hgL_bh : gL.blackHeight? = some bh) (htopL_bh : topL.blackHeight? = some bh)
    (htopR_bh : topR.blackHeight? = some bh)
    (hrest_cwf : Pure.RbZipperColorWf rest) (hrest_bh : Pure.RbZipperBh rest (bh + 1))
    (hEnt : (Pure.rbPlugZipper rest
      (.node top true topData (.node g false gData gL topL) topR)).toEntries = refTree.toEntries)
    (hAllNe : refTree.AllPtrsNe endNode) :
    (ptsTo endNode .full (Arm64.leBytes64 (Pure.rbZipperRootPtr g rest)) ∗
      RbPtrZipperOwn pay endNode g rest ∗
      RbNodeFieldsOwn pay g gL.rootPtr top (Pure.rbZipperPar endNode rest) true gData ∗
      RbPtrTreeOwn pay g gL ∗
      RbNodeFieldsOwn pay top topL.rootPtr topR.rootPtr g false topData ∗
      RbPtrTreeOwn pay top topL ∗
      RbPtrTreeOwn pay top topR) ⊢
      balWp envCtx cfg ab onExit pay endNode refTree 33 [.int .w64 g, .int .w64 top] := by
  have h35 := block35_wp (envCtx := envCtx) (cfg := cfg) (ab := ab) (onExit := onExit)
    (pay := pay) (endNode := endNode) (g := g) (top := top) (gData := gData) (topData := topData)
    (gL := gL) (topL := topL) (topR := topR) (rest := rest) (bh := bh) (refTree := refTree)
    hgL_cwf htopL_cwf htopR_cwf hgL_b htopL_b hgL_bh htopL_bh htopR_bh hrest_cwf hrest_bh hEnt hAllNe
  refine wpBlockTerm_step_eq (hBlk := rfl) ?_
  dsimp only [RbNodeFieldsOwn]
  wp_blk_steps
  cases topL with
  | empty =>
    simp only [Pure.RbPtrTree.rootPtr, eval_cmp_eq_self, ↓reduceIte]
    refine Entails.trans ?_ h35
    dsimp only [Pure.RbPtrTree.rootPtr, RbNodeFieldsOwn, RbPtrTreeOwn]
    simp only [Bool.false_eq_true, ↓reduceIte]; sep_perm
  | node ln lb ld ll lr =>
    dsimp only [Pure.RbPtrTree.rootPtr, RbPtrTreeOwn, RbNodeFieldsOwn] at h35 ⊢
    refine entails_rbNodePay_addrWf pay ln ld (by sep_perm) fun ⟨hln, _, _⟩ => ?_
    simp only [eval_cmp_eq_false_of_ne hln, Bool.false_eq_true, ↓reduceIte]
    refine wpBlockTerm_step_eq (hBlk := rfl) ?_
    wp_blk_steps
    refine Entails.trans ?_ h35
    simp only [Bool.false_eq_true, ↓reduceIte]; sep_perm

/-! ## 4. Double-Rotation Prefixes & Black-Uncle Dispatches (Blocks 11..24, 32) -/

/-- Blocks 14 → (22 | 15) → 23 → 24 → 25: LR inner left-rotation at `p`, feeding `block25_wp`. -/
private theorem block14_wp {α : Type} {pay : BitVec 64 → α → SepProp}
    {endNode g p xPtr : BitVec 64} {gData pData xData : α}
    {pL xl xr gR : Pure.RbPtrTree α} {rest : List (Pure.RbPtrStep α)} {bh : Nat}
    {refTree : Pure.RbPtrTree α}
    (hpL_b : pL.isBlackRoot = true) (hxl_b : xl.isBlackRoot = true)
    (hxr_b : xr.isBlackRoot = true) (hgR_b : gR.isBlackRoot = true)
    (hpL_cwf : pL.ColorWf) (hxl_cwf : xl.ColorWf) (hxr_cwf : xr.ColorWf) (hgR_cwf : gR.ColorWf)
    (hpL_bh : pL.blackHeight? = some bh) (hxl_bh : xl.blackHeight? = some bh)
    (hxr_bh : xr.blackHeight? = some bh) (hgR_bh : gR.blackHeight? = some bh)
    (hrest_cwf : Pure.RbZipperColorWf rest) (hrest_bh : Pure.RbZipperBh rest (bh + 1))
    (hEnt : (Pure.rbPlugZipper
      (.right p false pData pL :: .left g true gData gR :: rest)
      (.node xPtr false xData xl xr)).toEntries = refTree.toEntries)
    (hAllNe : refTree.AllPtrsNe endNode) :
    (ptsTo endNode .full (Arm64.leBytes64 (Pure.rbZipperRootPtr g rest)) ∗
      RbPtrZipperOwn pay endNode g rest ∗
      RbNodeFieldsOwn pay g p gR.rootPtr (Pure.rbZipperPar endNode rest) true gData ∗
      RbPtrTreeOwn pay g gR ∗
      RbNodeFieldsOwn pay p pL.rootPtr xPtr g false pData ∗
      RbPtrTreeOwn pay p pL ∗
      RbNodeFieldsOwn pay xPtr xl.rootPtr xr.rootPtr p false xData ∗
      RbPtrTreeOwn pay xPtr xl ∗
      RbPtrTreeOwn pay xPtr xr) ⊢
      balWp envCtx cfg ab onExit pay endNode refTree 14 [.int .w64 p, .int .w64 g] := by
  have hRotEnt : (Pure.rbPlugZipper rest
      (.node xPtr true xData (.node p false pData pL xl) (.node g false gData xr gR))).toEntries =
      refTree.toEntries := by
    rw [← hEnt]; refine Pure.rbPlugZipper_toEntries_congr rest ?_
    simp [Pure.RbPtrStep.plug, List.append_assoc]
  have hpCwf : (Pure.RbPtrTree.node p false pData pL xl).ColorWf :=
    ⟨fun _ => ⟨hpL_b, hxl_b⟩, hpL_cwf, hxl_cwf⟩
  have hpBh := Pure.RbPtrTree.blackHeight?_node_of_eq (n := p) (a := pData) false hpL_bh hxl_bh
  have h25 := block25_wp (envCtx := envCtx) (cfg := cfg) (ab := ab) (onExit := onExit)
    (pay := pay) (endNode := endNode) (g := g) (top := xPtr) (gData := gData) (topData := xData)
    (topL := .node p false pData pL xl) (topR := xr) (gR := gR) (rest := rest) (bh := bh)
    (refTree := refTree) hpCwf hxr_cwf hgR_cwf hxr_b hgR_b hpBh hxr_bh hgR_bh
    hrest_cwf hrest_bh hRotEnt hAllNe
  have hBlk23 :
      (ptsTo endNode .full (Arm64.leBytes64 (Pure.rbZipperRootPtr g rest)) ∗
        RbPtrZipperOwn pay endNode g rest ∗
        RbNodeFieldsOwn pay g p gR.rootPtr (Pure.rbZipperPar endNode rest) true gData ∗
        RbPtrTreeOwn pay g gR ∗
        RbNodeFieldsOwn pay p pL.rootPtr xl.rootPtr g false pData ∗
        RbPtrTreeOwn pay p pL ∗
        RbPtrTreeOwn pay p xl ∗
        RbNodeFieldsOwn pay xPtr xl.rootPtr xr.rootPtr g false xData ∗
        RbPtrTreeOwn pay xPtr xr) ⊢
        balWp envCtx cfg ab onExit pay endNode refTree 23
          [.int .w64 xPtr, .int .w64 p, .int .w64 g] := by
    refine wpBlockTerm_step_eq (hBlk := rfl) ?_
    dsimp only [RbNodeFieldsOwn]
    wp_blk_steps
    refine wpBlockTerm_step_eq (hBlk := rfl) ?_
    wp_blk_steps
    refine Entails.trans ?_ h25
    dsimp only [Pure.RbPtrTree.rootPtr, RbPtrTreeOwn, RbNodeFieldsOwn]; sep_perm
  refine wpBlockTerm_step_eq (hBlk := rfl) ?_
  dsimp only [RbNodeFieldsOwn]
  wp_blk_steps
  cases xl with
  | empty =>
    simp only [Pure.RbPtrTree.rootPtr, eval_cmp_eq_self, ↓reduceIte]
    refine wpBlockTerm_step_eq (hBlk := rfl) ?_
    wp_blk_steps
    refine Entails.trans ?_ hBlk23
    dsimp only [Pure.RbPtrTree.rootPtr, RbNodeFieldsOwn, RbPtrTreeOwn]; sep_perm
  | node ln lb ld ll lr =>
    dsimp only [Pure.RbPtrTree.rootPtr, RbPtrTreeOwn, RbNodeFieldsOwn] at hBlk23 ⊢
    refine entails_rbNodePay_addrWf pay ln ld (by sep_perm) fun ⟨hln, _, _⟩ => ?_
    simp only [eval_cmp_eq_false_of_ne hln, Bool.false_eq_true, ↓reduceIte]
    refine wpBlockTerm_step_eq (hBlk := rfl) ?_
    wp_blk_steps
    simp only [eval_cmp_eq_self, ↓reduceIte]
    exact Entails.trans (by sep_perm) hBlk23

/-- Block 13: left-parent black-uncle dispatch (LL via block 21 → 25, LR via block 14). -/
private theorem block13_wp {α : Type} {pay : BitVec 64 → α → SepProp}
    {endNode g xPtr : BitVec 64} {gData xData : α}
    {xl xr gR : Pure.RbPtrTree α} {s1 : Pure.RbPtrStep α} {rest : List (Pure.RbPtrStep α)}
    {bh : Nat} {refTree : Pure.RbPtrTree α}
    (hs1_r : s1.isBlack = false) (hs1_sib_b : s1.sib.isBlackRoot = true)
    (hs1_sib_cwf : s1.sib.ColorWf) (hs1_sib_bh : s1.sib.blackHeight? = some bh)
    (hxl_b : xl.isBlackRoot = true) (hxr_b : xr.isBlackRoot = true)
    (hxl_cwf : xl.ColorWf) (hxr_cwf : xr.ColorWf)
    (hxl_bh : xl.blackHeight? = some bh) (hxr_bh : xr.blackHeight? = some bh)
    (hgR_b : gR.isBlackRoot = true) (hgR_cwf : gR.ColorWf) (hgR_bh : gR.blackHeight? = some bh)
    (hrest_cwf : Pure.RbZipperColorWf rest) (hrest_bh : Pure.RbZipperBh rest (bh + 1))
    (hEnt : (Pure.rbPlugZipper (s1 :: .left g true gData gR :: rest)
      (.node xPtr false xData xl xr)).toEntries = refTree.toEntries)
    (hAllNe : refTree.AllPtrsNe endNode) :
    (ptsTo endNode .full (Arm64.leBytes64 (Pure.rbZipperRootPtr g rest)) ∗
      RbPtrZipperOwn pay endNode g rest ∗
      RbNodeFieldsOwn pay g s1.nodePtr gR.rootPtr (Pure.rbZipperPar endNode rest) true gData ∗
      RbPtrTreeOwn pay g gR ∗
      RbPtrStepOwn pay g xPtr s1 ∗
      RbNodeFieldsOwn pay xPtr xl.rootPtr xr.rootPtr s1.nodePtr false xData ∗
      RbPtrTreeOwn pay xPtr xl ∗
      RbPtrTreeOwn pay xPtr xr) ⊢
      balWp envCtx cfg ab onExit pay endNode refTree 13
        [.int .w64 xPtr, .int .w64 s1.nodePtr, .int .w64 g, .int .w64 s1.nodePtr] := by
  cases s1 with
  | left p pB pData pR =>
    dsimp only [Pure.RbPtrStep.isBlack, Pure.RbPtrStep.sib, Pure.RbPtrStep.nodePtr]
      at hs1_r hs1_sib_b hs1_sib_cwf hs1_sib_bh ⊢
    subst hs1_r
    have hRotEnt : (Pure.rbPlugZipper rest
        (.node p true pData (.node xPtr false xData xl xr) (.node g false gData pR gR))).toEntries =
        refTree.toEntries := by
      rw [← hEnt]; refine Pure.rbPlugZipper_toEntries_congr rest ?_
      simp [Pure.RbPtrStep.plug, List.append_assoc]
    have hxCwf : (Pure.RbPtrTree.node xPtr false xData xl xr).ColorWf :=
      ⟨fun _ => ⟨hxl_b, hxr_b⟩, hxl_cwf, hxr_cwf⟩
    have hxBh := Pure.RbPtrTree.blackHeight?_node_of_eq (n := xPtr) (a := xData) false hxl_bh hxr_bh
    have h25 := block25_wp (envCtx := envCtx) (cfg := cfg) (ab := ab) (onExit := onExit)
      (pay := pay) (endNode := endNode) (g := g) (top := p) (gData := gData) (topData := pData)
      (topL := .node xPtr false xData xl xr) (topR := pR) (gR := gR) (rest := rest) (bh := bh)
      (refTree := refTree) hxCwf hs1_sib_cwf hgR_cwf hs1_sib_b hgR_b hxBh hs1_sib_bh hgR_bh
      hrest_cwf hrest_bh hRotEnt hAllNe
    refine wpBlockTerm_step_eq (hBlk := rfl) ?_
    dsimp only [RbPtrStepOwn, RbNodeFieldsOwn]
    wp_blk_steps
    simp only [eval_cmp_eq_self, ↓reduceIte]
    refine wpBlockTerm_step_eq (hBlk := rfl) ?_
    wp_blk_steps
    rw [bv64_zero_or]
    refine Entails.trans ?_ h25
    dsimp only [Pure.RbPtrTree.rootPtr, RbPtrTreeOwn, RbNodeFieldsOwn]; sep_perm
  | right p pB pData pL =>
    dsimp only [Pure.RbPtrStep.isBlack, Pure.RbPtrStep.sib, Pure.RbPtrStep.nodePtr]
      at hs1_r hs1_sib_b hs1_sib_cwf hs1_sib_bh ⊢
    subst hs1_r
    dsimp only [RbPtrStepOwn, RbNodeFieldsOwn]
    refine entails_rbNodePay_addrWf pay xPtr xData (by sep_perm) fun ⟨hxNe0, _, _⟩ => ?_
    refine entails_ne_tree_root pay hxNe0 (par := p) (t := pL) (w := xl.rootPtr)
      (by sep_perm) fun hxNePL => ?_
    refine wpBlockTerm_step_eq (hBlk := rfl) ?_
    wp_blk_steps
    simp only [eval_cmp_eq_false_of_ne hxNePL, Bool.false_eq_true, ↓reduceIte]
    refine Entails.trans ?_ (block14_wp hs1_sib_b hxl_b hxr_b hgR_b hs1_sib_cwf hxl_cwf hxr_cwf
      hgR_cwf hs1_sib_bh hxl_bh hxr_bh hgR_bh hrest_cwf hrest_bh hEnt hAllNe)
    dsimp only [RbNodeFieldsOwn]; sep_perm

/-- Blocks 17 → (19 | 18 → 19) → 20 → 32 → 33: RL inner right-rotation at `p`, feeding
    `block33_wp`. -/
private theorem block17_wp {α : Type} {pay : BitVec 64 → α → SepProp}
    {endNode g p xPtr : BitVec 64} {gData pData xData : α}
    {gL xl xr pR : Pure.RbPtrTree α} {rest : List (Pure.RbPtrStep α)} {bh : Nat}
    {refTree : Pure.RbPtrTree α}
    (hgL_b : gL.isBlackRoot = true) (hxl_b : xl.isBlackRoot = true)
    (hxr_b : xr.isBlackRoot = true) (hpR_b : pR.isBlackRoot = true)
    (hgL_cwf : gL.ColorWf) (hxl_cwf : xl.ColorWf) (hxr_cwf : xr.ColorWf) (hpR_cwf : pR.ColorWf)
    (hgL_bh : gL.blackHeight? = some bh) (hxl_bh : xl.blackHeight? = some bh)
    (hxr_bh : xr.blackHeight? = some bh) (hpR_bh : pR.blackHeight? = some bh)
    (hrest_cwf : Pure.RbZipperColorWf rest) (hrest_bh : Pure.RbZipperBh rest (bh + 1))
    (hEnt : (Pure.rbPlugZipper
      (.left p false pData pR :: .right g true gData gL :: rest)
      (.node xPtr false xData xl xr)).toEntries = refTree.toEntries)
    (hAllNe : refTree.AllPtrsNe endNode) :
    (ptsTo endNode .full (Arm64.leBytes64 (Pure.rbZipperRootPtr g rest)) ∗
      RbPtrZipperOwn pay endNode g rest ∗
      RbNodeFieldsOwn pay g gL.rootPtr p (Pure.rbZipperPar endNode rest) true gData ∗
      RbPtrTreeOwn pay g gL ∗
      RbNodeFieldsOwn pay p xPtr pR.rootPtr g false pData ∗
      RbPtrTreeOwn pay p pR ∗
      RbNodeFieldsOwn pay xPtr xl.rootPtr xr.rootPtr p false xData ∗
      RbPtrTreeOwn pay xPtr xl ∗
      RbPtrTreeOwn pay xPtr xr) ⊢
      balWp envCtx cfg ab onExit pay endNode refTree 17
        [.int .w64 p, .int .w64 g, .int .w64 xPtr] := by
  have hRotEnt : (Pure.rbPlugZipper rest
      (.node xPtr true xData (.node g false gData gL xl) (.node p false pData xr pR))).toEntries =
      refTree.toEntries := by
    rw [← hEnt]; refine Pure.rbPlugZipper_toEntries_congr rest ?_
    simp [Pure.RbPtrStep.plug, List.append_assoc]
  have hpCwf : (Pure.RbPtrTree.node p false pData xr pR).ColorWf :=
    ⟨fun _ => ⟨hxr_b, hpR_b⟩, hxr_cwf, hpR_cwf⟩
  have hpBh := Pure.RbPtrTree.blackHeight?_node_of_eq (n := p) (a := pData) false hxr_bh hpR_bh
  have h33 := block33_wp (envCtx := envCtx) (cfg := cfg) (ab := ab) (onExit := onExit)
    (pay := pay) (endNode := endNode) (g := g) (top := xPtr) (gData := gData) (topData := xData)
    (gL := gL) (topL := xl) (topR := .node p false pData xr pR) (rest := rest) (bh := bh)
    (refTree := refTree) hgL_cwf hxl_cwf hpCwf hgL_b hxl_b hgL_bh hxl_bh hpBh
    hrest_cwf hrest_bh hRotEnt hAllNe
  have hBlk19 :
      (ptsTo endNode .full (Arm64.leBytes64 (Pure.rbZipperRootPtr g rest)) ∗
        RbPtrZipperOwn pay endNode g rest ∗
        RbNodeFieldsOwn pay g gL.rootPtr p (Pure.rbZipperPar endNode rest) true gData ∗
        RbPtrTreeOwn pay g gL ∗
        RbNodeFieldsOwn pay p xr.rootPtr pR.rootPtr g false pData ∗
        RbPtrTreeOwn pay p xr ∗
        RbPtrTreeOwn pay p pR ∗
        RbNodeFieldsOwn pay xPtr xl.rootPtr xr.rootPtr p false xData ∗
        RbPtrTreeOwn pay xPtr xl) ⊢
        balWp envCtx cfg ab onExit pay endNode refTree 19
          [.int .w64 p, .int .w64 g, .int .w64 xPtr] := by
    dsimp only [RbNodeFieldsOwn]
    refine entails_rbNodePay_addrWf pay p pData (by sep_perm) fun ⟨hpNe0, _, _⟩ => ?_
    refine entails_ne_tree_root pay hpNe0 (par := g) (t := gL) (w := xr.rootPtr)
      (by sep_perm) fun hpNeGL => ?_
    refine wpBlockTerm_step_eq (hBlk := rfl) ?_
    wp_blk_steps
    simp only [eval_cmp_eq_false_of_ne hpNeGL, Bool.false_eq_true, ↓reduceIte]
    refine wpBlockTerm_step_eq (hBlk := rfl) ?_
    wp_blk_steps
    refine wpBlockTerm_step_eq (hBlk := rfl) ?_
    wp_blk_steps
    refine Entails.trans ?_ h33
    dsimp only [Pure.RbPtrTree.rootPtr, RbPtrTreeOwn, RbNodeFieldsOwn]; sep_perm
  refine wpBlockTerm_step_eq (hBlk := rfl) ?_
  dsimp only [RbNodeFieldsOwn]
  wp_blk_steps
  cases xr with
  | empty =>
    simp only [Pure.RbPtrTree.rootPtr, eval_cmp_eq_self, ↓reduceIte]
    refine Entails.trans ?_ hBlk19
    dsimp only [Pure.RbPtrTree.rootPtr, RbNodeFieldsOwn, RbPtrTreeOwn]; sep_perm
  | node rn rb rd rl rr =>
    dsimp only [Pure.RbPtrTree.rootPtr, RbPtrTreeOwn, RbNodeFieldsOwn] at hBlk19 ⊢
    refine entails_rbNodePay_addrWf pay rn rd (by sep_perm) fun ⟨hrn, _, _⟩ => ?_
    simp only [eval_cmp_eq_false_of_ne hrn, Bool.false_eq_true, ↓reduceIte]
    refine wpBlockTerm_step_eq (hBlk := rfl) ?_
    wp_blk_steps
    exact Entails.trans (by sep_perm) hBlk19

/-- Block 11: right-parent black-uncle dispatch (RL via block 17, RR via block 12 → 33). -/
private theorem block11_wp {α : Type} {pay : BitVec 64 → α → SepProp}
    {endNode g xPtr : BitVec 64} {gData xData : α}
    {xl xr gL : Pure.RbPtrTree α} {s1 : Pure.RbPtrStep α} {rest : List (Pure.RbPtrStep α)}
    {bh : Nat} {refTree : Pure.RbPtrTree α}
    (hs1_r : s1.isBlack = false) (hs1_sib_b : s1.sib.isBlackRoot = true)
    (hs1_sib_cwf : s1.sib.ColorWf) (hs1_sib_bh : s1.sib.blackHeight? = some bh)
    (hxl_b : xl.isBlackRoot = true) (hxr_b : xr.isBlackRoot = true)
    (hxl_cwf : xl.ColorWf) (hxr_cwf : xr.ColorWf)
    (hxl_bh : xl.blackHeight? = some bh) (hxr_bh : xr.blackHeight? = some bh)
    (hgL_b : gL.isBlackRoot = true) (hgL_cwf : gL.ColorWf) (hgL_bh : gL.blackHeight? = some bh)
    (hrest_cwf : Pure.RbZipperColorWf rest) (hrest_bh : Pure.RbZipperBh rest (bh + 1))
    (hEnt : (Pure.rbPlugZipper (s1 :: .right g true gData gL :: rest)
      (.node xPtr false xData xl xr)).toEntries = refTree.toEntries)
    (hAllNe : refTree.AllPtrsNe endNode) :
    (ptsTo endNode .full (Arm64.leBytes64 (Pure.rbZipperRootPtr g rest)) ∗
      RbPtrZipperOwn pay endNode g rest ∗
      RbNodeFieldsOwn pay g gL.rootPtr s1.nodePtr (Pure.rbZipperPar endNode rest) true gData ∗
      RbPtrTreeOwn pay g gL ∗
      RbPtrStepOwn pay g xPtr s1 ∗
      RbNodeFieldsOwn pay xPtr xl.rootPtr xr.rootPtr s1.nodePtr false xData ∗
      RbPtrTreeOwn pay xPtr xl ∗
      RbPtrTreeOwn pay xPtr xr) ⊢
      balWp envCtx cfg ab onExit pay endNode refTree 11
        [.int .w64 xPtr, .int .w64 s1.nodePtr, .int .w64 g] := by
  cases s1 with
  | left p pB pData pR =>
    dsimp only [Pure.RbPtrStep.isBlack, Pure.RbPtrStep.sib, Pure.RbPtrStep.nodePtr]
      at hs1_r hs1_sib_b hs1_sib_cwf hs1_sib_bh ⊢
    subst hs1_r
    refine wpBlockTerm_step_eq (hBlk := rfl) ?_
    dsimp only [RbPtrStepOwn, RbNodeFieldsOwn]
    wp_blk_steps
    simp only [eval_cmp_eq_self, ↓reduceIte]
    refine Entails.trans ?_ (block17_wp hgL_b hxl_b hxr_b hs1_sib_b hgL_cwf hxl_cwf hxr_cwf
      hs1_sib_cwf hgL_bh hxl_bh hxr_bh hs1_sib_bh hrest_cwf hrest_bh hEnt hAllNe)
    dsimp only [RbNodeFieldsOwn]; sep_perm
  | right p pB pData pL =>
    dsimp only [Pure.RbPtrStep.isBlack, Pure.RbPtrStep.sib, Pure.RbPtrStep.nodePtr]
      at hs1_r hs1_sib_b hs1_sib_cwf hs1_sib_bh ⊢
    subst hs1_r
    have hRotEnt : (Pure.rbPlugZipper rest
        (.node p true pData (.node g false gData gL pL) (.node xPtr false xData xl xr))).toEntries =
        refTree.toEntries := by
      rw [← hEnt]; refine Pure.rbPlugZipper_toEntries_congr rest ?_
      simp [Pure.RbPtrStep.plug, List.append_assoc]
    have hxCwf : (Pure.RbPtrTree.node xPtr false xData xl xr).ColorWf :=
      ⟨fun _ => ⟨hxl_b, hxr_b⟩, hxl_cwf, hxr_cwf⟩
    have hxBh := Pure.RbPtrTree.blackHeight?_node_of_eq (n := xPtr) (a := xData) false hxl_bh hxr_bh
    have h33 := block33_wp (envCtx := envCtx) (cfg := cfg) (ab := ab) (onExit := onExit)
      (pay := pay) (endNode := endNode) (g := g) (top := p) (gData := gData) (topData := pData)
      (gL := gL) (topL := pL) (topR := .node xPtr false xData xl xr) (rest := rest) (bh := bh)
      (refTree := refTree) hgL_cwf hs1_sib_cwf hxCwf hgL_b hs1_sib_b hgL_bh hs1_sib_bh hxBh
      hrest_cwf hrest_bh hRotEnt hAllNe
    dsimp only [RbPtrStepOwn, RbNodeFieldsOwn]
    refine entails_rbNodePay_addrWf pay xPtr xData (by sep_perm) fun ⟨hxNe0, _, _⟩ => ?_
    refine entails_ne_tree_root pay hxNe0 (par := p) (t := pL) (w := xl.rootPtr)
      (by sep_perm) fun hxNePL => ?_
    refine wpBlockTerm_step_eq (hBlk := rfl) ?_
    wp_blk_steps
    simp only [eval_cmp_eq_false_of_ne hxNePL, Bool.false_eq_true, ↓reduceIte]
    refine wpBlockTerm_step_eq (hBlk := rfl) ?_
    wp_blk_steps
    rw [bv64_zero_or]
    refine Entails.trans ?_ h33
    dsimp only [Pure.RbPtrTree.rootPtr, RbPtrTreeOwn, RbNodeFieldsOwn]; sep_perm

/-! ## 5. Upward Recoloring Back-Edge (Block 2) & Main Loop (Block 3) -/

/-- Block 2 back-edge check after upward recoloring: exits via block 39 when `g` is the root
    (`rest = []`), or re-enters block 3 on `s3 :: rest3` via the induction continuation `hRec`. -/
private theorem block2_wp {α : Type} {pay : BitVec 64 → α → SepProp}
    {endNode g : BitVec 64} {gData : α} {gL gR : Pure.RbPtrTree α}
    {rest : List (Pure.RbPtrStep α)} {bh : Nat} {refTree : Pure.RbPtrTree α}
    (hgL_cwf : gL.ColorWf) (hgR_cwf : gR.ColorWf)
    (hgL_bh : gL.blackHeight? = some bh) (hgR_bh : gR.blackHeight? = some bh)
    (hEnt : (Pure.rbPlugZipper rest (.node g rest.isEmpty gData gL gR)).toEntries = refTree.toEntries)
    (hAllNe : refTree.AllPtrsNe endNode)
    (hRec : ∀ s3 rest3, rest = s3 :: rest3 →
      (ptsTo endNode .full (Arm64.leBytes64 (Pure.rbZipperRootPtr g (s3 :: rest3))) ∗
        RbPtrZipperOwn pay endNode g (s3 :: rest3) ∗
        RbNodeFieldsOwn pay g gL.rootPtr gR.rootPtr s3.nodePtr false gData ∗
        RbPtrTreeOwn pay g gL ∗
        RbPtrTreeOwn pay g gR) ⊢
        balWp envCtx cfg ab onExit pay endNode refTree 3
          [.int .w64 (Pure.rbZipperRootPtr g (s3 :: rest3)), .int .w64 g, .int .w64 1#64]) :
    (ptsTo endNode .full (Arm64.leBytes64 (Pure.rbZipperRootPtr g rest)) ∗
      RbPtrZipperOwn pay endNode g rest ∗
      RbNodeFieldsOwn pay g gL.rootPtr gR.rootPtr (Pure.rbZipperPar endNode rest) rest.isEmpty gData ∗
      RbPtrTreeOwn pay g gL ∗
      RbPtrTreeOwn pay g gR) ⊢
      balWp envCtx cfg ab onExit pay endNode refTree 2
        [.int .w64 (Pure.rbZipperRootPtr g rest), .int .w64 1#64, .int .w64 g] := by
  cases rest with
  | nil =>
    dsimp only [List.isEmpty, Pure.rbZipperRootPtr, Pure.rbZipperPar, RbPtrZipperOwn] at hEnt ⊢
    refine wpBlockTerm_step_eq (hBlk := rfl) ?_
    wp_blk_steps
    simp only [eval_cmp_eq_self, ↓reduceIte]
    refine Entails.trans ?_ block39_wp
    have hgInv : (Pure.RbPtrTree.node g true gData gL gR).RbInv :=
      ⟨rfl, ⟨fun h => absurd h (by decide), hgL_cwf, hgR_cwf⟩, by
        simp [Pure.RbPtrTree.blackHeight?_node_of_eq true hgL_bh hgR_bh]⟩
    refine Entails.trans ?_ (rbBalPost_bupd_intro hEnt hgInv hAllNe)
    dsimp only [Pure.rbPlugZipper, Pure.RbPtrTree.rootPtr, RbPtrTreeOwn]; sep_perm
  | cons s3 rest3 =>
    dsimp only [List.isEmpty, Pure.rbZipperPar]
    refine rbZipperRootPtr_ne_self_of_cons pay endNode g s3 rest3 (w := gL.rootPtr)
      (by dsimp only [RbNodeFieldsOwn]; sep_perm) fun hgNeRoot => ?_
    refine wpBlockTerm_step_eq (hBlk := rfl) ?_
    wp_blk_steps
    simp only [eval_cmp_eq_false_of_ne hgNeRoot, Bool.false_eq_true, ↓reduceIte, bv64_zero_or]
    exact hRec s3 rest3 rfl

private def rbStepMakeBlack {α : Type} : Pure.RbPtrStep α → Pure.RbPtrStep α
  | .left p _ d r => .left p true d r
  | .right p _ d l => .right p true d l

private theorem rbStepMakeBlack_plug_props {α : Type} (s1 : Pure.RbPtrStep α)
    {xPtr : BitVec 64} {xData : α} {xl xr : Pure.RbPtrTree α} {bh : Nat}
    (hxl_b : xl.isBlackRoot = true) (hxr_b : xr.isBlackRoot = true)
    (hxl_cwf : xl.ColorWf) (hxr_cwf : xr.ColorWf)
    (hxl_bh : xl.blackHeight? = some bh) (hxr_bh : xr.blackHeight? = some bh)
    (hsib_cwf : s1.sib.ColorWf) (hsib_bh : s1.sib.blackHeight? = some bh) :
    let t := (rbStepMakeBlack s1).plug (.node xPtr false xData xl xr)
    t.rootPtr = s1.nodePtr ∧ t.isBlackRoot = true ∧ t.ColorWf ∧
    t.blackHeight? = some (bh + 1) ∧
    t.toEntries = (s1.plug (.node xPtr false xData xl xr)).toEntries := by
  have hxCwf : (Pure.RbPtrTree.node xPtr false xData xl xr).ColorWf :=
    ⟨fun _ => ⟨hxl_b, hxr_b⟩, hxl_cwf, hxr_cwf⟩
  have hxBh := Pure.RbPtrTree.blackHeight?_node_of_eq (n := xPtr) (a := xData) false hxl_bh hxr_bh
  cases s1 with
  | left p b d r =>
    dsimp only [rbStepMakeBlack, Pure.RbPtrStep.plug, Pure.RbPtrStep.nodePtr, Pure.RbPtrStep.sib]
      at hsib_cwf hsib_bh ⊢
    exact ⟨rfl, rfl, ⟨fun h => absurd h (by decide), hxCwf, hsib_cwf⟩,
      Pure.RbPtrTree.blackHeight?_node_of_eq true hxBh hsib_bh, rfl⟩
  | right p b d l =>
    dsimp only [rbStepMakeBlack, Pure.RbPtrStep.plug, Pure.RbPtrStep.nodePtr, Pure.RbPtrStep.sib]
      at hsib_cwf hsib_bh ⊢
    exact ⟨rfl, rfl, ⟨fun h => absurd h (by decide), hsib_cwf, hxCwf⟩,
      Pure.RbPtrTree.blackHeight?_node_of_eq true hsib_bh hxBh, rfl⟩

private theorem rbStepMakeBlack_own {α : Type} (pay : BitVec 64 → α → SepProp)
    (g xPtr : BitVec 64) (s1 : Pure.RbPtrStep α) (xData : α) (xl xr : Pure.RbPtrTree α) :
    (RbNodeFieldsOwn pay s1.nodePtr (s1.lPtr xPtr) (s1.rPtr xPtr) g true s1.data ∗
      RbPtrTreeOwn pay s1.nodePtr s1.sib ∗
      RbNodeFieldsOwn pay xPtr xl.rootPtr xr.rootPtr s1.nodePtr false xData ∗
      RbPtrTreeOwn pay xPtr xl ∗
      RbPtrTreeOwn pay xPtr xr) ⊢
      RbPtrTreeOwn pay g ((rbStepMakeBlack s1).plug (.node xPtr false xData xl xr)) := by
  cases s1 <;>
    dsimp only [rbStepMakeBlack, Pure.RbPtrStep.plug, Pure.RbPtrStep.nodePtr,
      Pure.RbPtrStep.lPtr, Pure.RbPtrStep.rPtr, Pure.RbPtrStep.data, Pure.RbPtrStep.sib,
      RbPtrTreeOwn, Pure.RbPtrTree.rootPtr] <;>
    sep_perm

/-- Main loop at block 3 (`while (x != root && !x.__parent_.__is_black_)`), proved by strong
    induction on the non-empty upward zipper length `(s1 :: rest1).length`. -/
private theorem block3_wp {α : Type} {pay : BitVec 64 → α → SepProp}
    {endNode : BitVec 64} {refTree : Pure.RbPtrTree α} :
    ∀ (n : Nat) (s1 : Pure.RbPtrStep α) (rest1 : List (Pure.RbPtrStep α))
      (xPtr : BitVec 64) (xData : α) (xl xr : Pure.RbPtrTree α) (bh : Nat),
      (s1 :: rest1).length = n →
      xl.isBlackRoot = true → xr.isBlackRoot = true →
      xl.ColorWf → xr.ColorWf →
      xl.blackHeight? = some bh → xr.blackHeight? = some bh →
      Pure.RbZipperColorWf (s1 :: rest1) →
      Pure.RbZipperBh (s1 :: rest1) bh →
      (Pure.rbPlugZipper (s1 :: rest1) (.node xPtr false xData xl xr)).toEntries = refTree.toEntries →
      refTree.AllPtrsNe endNode →
      (ptsTo endNode .full (Arm64.leBytes64 (Pure.rbZipperRootPtr xPtr (s1 :: rest1))) ∗
        RbPtrZipperOwn pay endNode xPtr (s1 :: rest1) ∗
        RbNodeFieldsOwn pay xPtr xl.rootPtr xr.rootPtr s1.nodePtr false xData ∗
        RbPtrTreeOwn pay xPtr xl ∗
        RbPtrTreeOwn pay xPtr xr) ⊢
        balWp envCtx cfg ab onExit pay endNode refTree 3
          [.int .w64 (Pure.rbZipperRootPtr xPtr (s1 :: rest1)), .int .w64 xPtr, .int .w64 1#64] := by
  intro n
  refine Nat.strongRecOn n fun n ih => ?_
  intro s1 rest1 xPtr xData xl xr bh hLen hxl_b hxr_b hxl_cwf hxr_cwf hxl_bh hxr_bh
    hz_cwf hz_bh hEnt hAllNe
  dsimp only [RbPtrZipperOwn]
  rw [rbPtrStepOwn_eq_fields]
  refine wpBlockTerm_step_eq (hBlk := rfl) ?_
  dsimp only [RbNodeFieldsOwn]
  wp_blk_steps
  rw [eval_isBlack_test]
  cases hs1b : s1.isBlack with
  | true =>
    simp only [↓reduceIte]
    refine Entails.trans ?_ block39_wp
    have hxCwf : (Pure.RbPtrTree.node xPtr false xData xl xr).ColorWf :=
      ⟨fun _ => ⟨hxl_b, hxr_b⟩, hxl_cwf, hxr_cwf⟩
    have hxBh := Pure.RbPtrTree.blackHeight?_node_of_eq (n := xPtr) (a := xData) false hxl_bh hxr_bh
    have hCompat : Pure.RbZipperCompat (s1 :: rest1) false := by
      intro hF; rw [hs1b] at hF; exact absurd hF (by decide)
    have hInv := Pure.rbPlugZipper_rbInv hxCwf hxBh hz_cwf hz_bh hCompat
    refine Entails.trans ?_ (rbBalPost_bupd_intro hEnt hInv hAllNe)
    rw [Pure.rbPlugZipper_rootPtr, rbPtrZipperOwn_plug_eq]
    dsimp only [Pure.RbPtrTree.rootPtr, Pure.rbZipperPar, RbPtrZipperOwn, RbPtrTreeOwn]
    rw [rbPtrStepOwn_eq_fields]
    dsimp only [RbNodeFieldsOwn]; rw [hs1b]; sep_perm
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases rest1 with
    | nil =>
      have hB := Pure.rbZipperColorWf_head_root_black hz_cwf
      rw [hs1b] at hB; exact absurd hB (by decide)
    | cons s2 rest2 =>
      have ⟨hs1_sib_b, hs2_b⟩ := Pure.rbZipperColorWf_head_red_parent_black hz_cwf hs1b
      have hs1_sib_cwf := Pure.rbZipperColorWf_head_sib hz_cwf
      have hz2_cwf := Pure.rbZipperColorWf_tail hz_cwf
      have hs2_sib_cwf := Pure.rbZipperColorWf_head_sib hz2_cwf
      have hrest2_cwf := Pure.rbZipperColorWf_tail hz2_cwf
      obtain ⟨hs1_sib_bh, hz2_bh⟩ := hz_bh
      rw [hs1b] at hz2_bh
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hz2_bh
      obtain ⟨hs2_sib_bh, hrest2_bh⟩ := hz2_bh
      rw [hs2_b] at hrest2_bh
      simp only [↓reduceIte] at hrest2_bh
      dsimp only [Pure.rbZipperPar, Pure.rbZipperRootPtr, RbPtrZipperOwn]
      cases s2 with
      | left g gB gData gR =>
        dsimp only [Pure.RbPtrStep.isBlack, Pure.RbPtrStep.sib] at hs2_b hs2_sib_cwf hs2_sib_bh
        subst hs2_b
        simp only [nodePtr_left]
        dsimp only [RbPtrStepOwn, RbNodeFieldsOwn]
        -- Block 4 → Block 8 (left-parent case).
        refine wpBlockTerm_step_eq (hBlk := rfl) ?_
        wp_blk_steps
        simp only [eval_cmp_eq_self, ↓reduceIte]
        refine wpBlockTerm_step_eq (hBlk := rfl) ?_
        wp_blk_steps
        cases gR with
        | empty =>
          simp only [Pure.RbPtrTree.rootPtr, eval_cmp_eq_self, ↓reduceIte]
          refine Entails.trans ?_ (block13_wp hs1b hs1_sib_b hs1_sib_cwf hs1_sib_bh
            hxl_b hxr_b hxl_cwf hxr_cwf hxl_bh hxr_bh rfl hs2_sib_cwf hs2_sib_bh
            hrest2_cwf hrest2_bh hEnt hAllNe)
          rw [rbPtrStepOwn_eq_fields]
          dsimp only [Pure.RbPtrTree.rootPtr, RbNodeFieldsOwn]; rw [hs1b]; sep_perm
        | node yPtr yB yData yL yR =>
          dsimp only [Pure.RbPtrTree.rootPtr, RbPtrTreeOwn, RbNodeFieldsOwn]
          refine entails_rbNodePay_addrWf pay yPtr yData (by sep_perm) fun ⟨hyNe0, _, _⟩ => ?_
          simp only [eval_cmp_eq_false_of_ne hyNe0, Bool.false_eq_true, ↓reduceIte]
          -- Block 9: check uncle color.
          refine wpBlockTerm_step_eq (hBlk := rfl) ?_
          wp_blk_steps
          rw [eval_isBlack_test]
          cases yB with
          | true =>
            simp only [↓reduceIte]
            refine Entails.trans ?_ (block13_wp (gR := .node yPtr true yData yL yR)
              hs1b hs1_sib_b hs1_sib_cwf hs1_sib_bh hxl_b hxr_b hxl_cwf hxr_cwf
              hxl_bh hxr_bh rfl hs2_sib_cwf hs2_sib_bh hrest2_cwf hrest2_bh hEnt hAllNe)
            rw [rbPtrStepOwn_eq_fields]
            dsimp only [Pure.RbPtrTree.rootPtr, RbPtrTreeOwn, RbNodeFieldsOwn]
            rw [hs1b]; sep_perm
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            -- Block 10: recolor `p`, `g`, `y` → Block 2.
            obtain ⟨hpRoot, hpB, hpCwf, hpBh, hpEnt⟩ := rbStepMakeBlack_plug_props s1
              (xPtr := xPtr) (xData := xData)
              hxl_b hxr_b hxl_cwf hxr_cwf hxl_bh hxr_bh hs1_sib_cwf hs1_sib_bh
            have ⟨_, hyL_cwf, hyR_cwf⟩ := hs2_sib_cwf
            obtain ⟨ybc, hyL_bh, hyR_bh, hySum⟩ := Pure.rbPtrTree_blackHeight?_node_inv hs2_sib_bh
            have hybcEq : bh = ybc := by simpa using hySum
            subst hybcEq
            have hyBlkCwf : (Pure.RbPtrTree.node yPtr true yData yL yR).ColorWf :=
              ⟨fun h => absurd h (by decide), hyL_cwf, hyR_cwf⟩
            have hyBlkBh := Pure.RbPtrTree.blackHeight?_node_of_eq (n := yPtr) (a := yData)
              true hyL_bh hyR_bh
            have hRecEnt : (Pure.rbPlugZipper rest2
                (.node g rest2.isEmpty gData
                  ((rbStepMakeBlack s1).plug (.node xPtr false xData xl xr))
                  (.node yPtr true yData yL yR))).toEntries = refTree.toEntries := by
              rw [← hEnt]; refine Pure.rbPlugZipper_toEntries_congr rest2 ?_
              change (_ : Pure.RbPtrTree α).toEntries =
                (Pure.RbPtrTree.node g true gData (s1.plug (.node xPtr false xData xl xr))
                  (.node yPtr false yData yL yR)).toEntries
              simp only [Pure.RbPtrTree.toEntries_node, hpEnt]
            have hBlk2 := block2_wp (envCtx := envCtx) (cfg := cfg) (ab := ab) (onExit := onExit)
              (pay := pay) (endNode := endNode) (g := g) (gData := gData)
              (gL := (rbStepMakeBlack s1).plug (.node xPtr false xData xl xr))
              (gR := .node yPtr true yData yL yR) (rest := rest2) (bh := bh + 1) (refTree := refTree)
              hpCwf hyBlkCwf hpBh hyBlkBh hRecEnt hAllNe
              (fun s3 rest3 hEq => by
                subst hEq
                exact ih (s3 :: rest3).length (by simp [← hLen]) s3 rest3 g gData
                  ((rbStepMakeBlack s1).plug (.node xPtr false xData xl xr))
                  (.node yPtr true yData yL yR) (bh + 1) rfl hpB rfl hpCwf hyBlkCwf
                  hpBh hyBlkBh hrest2_cwf hrest2_bh hRecEnt hAllNe)
            cases rest2 with
            | nil =>
              dsimp only [List.isEmpty, Pure.rbZipperRootPtr, Pure.rbZipperPar, RbPtrZipperOwn]
                at hBlk2 ⊢
              refine wpBlockTerm_step_eq (hBlk := rfl) ?_
              wp_blk_steps
              simp only [eval_cmp_ne_self]
              refine Entails.trans ?_ hBlk2
              rw [hpRoot]
              refine Entails.trans (Q := (ptsTo endNode .full (Arm64.leBytes64 g) ∗
                  RbNodeFieldsOwn pay g s1.nodePtr yPtr endNode true gData ∗
                  RbPtrTreeOwn pay g (.node yPtr true yData yL yR)) ∗
                  (RbNodeFieldsOwn pay s1.nodePtr (s1.lPtr xPtr) (s1.rPtr xPtr) g true s1.data ∗
                    RbPtrTreeOwn pay s1.nodePtr s1.sib ∗
                    RbNodeFieldsOwn pay xPtr xl.rootPtr xr.rootPtr s1.nodePtr false xData ∗
                    RbPtrTreeOwn pay xPtr xl ∗ RbPtrTreeOwn pay xPtr xr)) ?_ ?_
              · dsimp only [Pure.RbPtrTree.rootPtr, RbPtrTreeOwn, RbNodeFieldsOwn]
                simp only [Bool.false_eq_true, ↓reduceIte]; sep_perm
              · exact Entails.trans (sepConj_mono_right _ (rbStepMakeBlack_own pay g xPtr s1 xData xl xr))
                  (by sep_perm)
            | cons s3 rest3 =>
              dsimp only [List.isEmpty, Pure.rbZipperPar] at hBlk2 ⊢
              refine rbZipperRootPtr_ne_self_of_cons pay endNode g s3 rest3 (w := s1.nodePtr)
                (by sep_perm) fun hgNeRoot => ?_
              refine wpBlockTerm_step_eq (hBlk := rfl) ?_
              wp_blk_steps
              simp only [eval_cmp_ne_true_of_ne hgNeRoot]
              refine Entails.trans ?_ hBlk2
              rw [hpRoot]
              refine Entails.trans (Q :=
                  (ptsTo endNode .full (Arm64.leBytes64 (Pure.rbZipperRootPtr g (s3 :: rest3))) ∗
                    RbPtrZipperOwn pay endNode g (s3 :: rest3) ∗
                    RbNodeFieldsOwn pay g s1.nodePtr yPtr s3.nodePtr false gData ∗
                    RbPtrTreeOwn pay g (.node yPtr true yData yL yR)) ∗
                  (RbNodeFieldsOwn pay s1.nodePtr (s1.lPtr xPtr) (s1.rPtr xPtr) g true s1.data ∗
                    RbPtrTreeOwn pay s1.nodePtr s1.sib ∗
                    RbNodeFieldsOwn pay xPtr xl.rootPtr xr.rootPtr s1.nodePtr false xData ∗
                    RbPtrTreeOwn pay xPtr xl ∗ RbPtrTreeOwn pay xPtr xr)) ?_ ?_
              · dsimp only [Pure.RbPtrTree.rootPtr, RbPtrTreeOwn, RbNodeFieldsOwn]
                simp only [Bool.false_eq_true, ↓reduceIte]; sep_perm
              · exact Entails.trans (sepConj_mono_right _ (rbStepMakeBlack_own pay g xPtr s1 xData xl xr))
                  (by sep_perm)
      | right g gB gData gL =>
        dsimp only [Pure.RbPtrStep.isBlack, Pure.RbPtrStep.sib] at hs2_b hs2_sib_cwf hs2_sib_bh
        subst hs2_b
        simp only [nodePtr_right]
        dsimp only [RbPtrStepOwn, RbNodeFieldsOwn]
        refine entails_rbNodePay_addrWf pay s1.nodePtr s1.data (by sep_perm) fun ⟨hpNe0, _, _⟩ => ?_
        refine entails_ne_tree_root pay hpNe0 (par := g) (t := gL) (w := s1.lPtr xPtr)
          (by sep_perm) fun hpNeGL => ?_
        -- Block 4 → Block 5 (right-parent case).
        refine wpBlockTerm_step_eq (hBlk := rfl) ?_
        wp_blk_steps
        simp only [eval_cmp_eq_false_of_ne hpNeGL, Bool.false_eq_true, ↓reduceIte]
        refine wpBlockTerm_step_eq (hBlk := rfl) ?_
        wp_blk_steps
        cases gL with
        | empty =>
          simp only [Pure.RbPtrTree.rootPtr, eval_cmp_eq_self, ↓reduceIte]
          refine Entails.trans ?_ (block11_wp hs1b hs1_sib_b hs1_sib_cwf hs1_sib_bh
            hxl_b hxr_b hxl_cwf hxr_cwf hxl_bh hxr_bh rfl hs2_sib_cwf hs2_sib_bh
            hrest2_cwf hrest2_bh hEnt hAllNe)
          rw [rbPtrStepOwn_eq_fields]
          dsimp only [Pure.RbPtrTree.rootPtr, RbNodeFieldsOwn]; rw [hs1b]; sep_perm
        | node yPtr yB yData yL yR =>
          dsimp only [Pure.RbPtrTree.rootPtr, RbPtrTreeOwn, RbNodeFieldsOwn]
          refine entails_rbNodePay_addrWf pay yPtr yData (by sep_perm) fun ⟨hyNe0, _, _⟩ => ?_
          simp only [eval_cmp_eq_false_of_ne hyNe0, Bool.false_eq_true, ↓reduceIte]
          -- Block 6: check uncle color.
          refine wpBlockTerm_step_eq (hBlk := rfl) ?_
          wp_blk_steps
          rw [eval_isBlack_test]
          cases yB with
          | true =>
            simp only [↓reduceIte]
            refine Entails.trans ?_ (block11_wp (gL := .node yPtr true yData yL yR)
              hs1b hs1_sib_b hs1_sib_cwf hs1_sib_bh hxl_b hxr_b hxl_cwf hxr_cwf
              hxl_bh hxr_bh rfl hs2_sib_cwf hs2_sib_bh hrest2_cwf hrest2_bh hEnt hAllNe)
            rw [rbPtrStepOwn_eq_fields]
            dsimp only [Pure.RbPtrTree.rootPtr, RbPtrTreeOwn, RbNodeFieldsOwn]
            rw [hs1b]; sep_perm
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            -- Block 7: recolor `p`, `g`, `y` → Block 2.
            obtain ⟨hpRoot, hpB, hpCwf, hpBh, hpEnt⟩ := rbStepMakeBlack_plug_props s1
              (xPtr := xPtr) (xData := xData)
              hxl_b hxr_b hxl_cwf hxr_cwf hxl_bh hxr_bh hs1_sib_cwf hs1_sib_bh
            have ⟨_, hyL_cwf, hyR_cwf⟩ := hs2_sib_cwf
            obtain ⟨ybc, hyL_bh, hyR_bh, hySum⟩ := Pure.rbPtrTree_blackHeight?_node_inv hs2_sib_bh
            have hybcEq : bh = ybc := by simpa using hySum
            subst hybcEq
            have hyBlkCwf : (Pure.RbPtrTree.node yPtr true yData yL yR).ColorWf :=
              ⟨fun h => absurd h (by decide), hyL_cwf, hyR_cwf⟩
            have hyBlkBh := Pure.RbPtrTree.blackHeight?_node_of_eq (n := yPtr) (a := yData)
              true hyL_bh hyR_bh
            have hRecEnt : (Pure.rbPlugZipper rest2
                (.node g rest2.isEmpty gData
                  (.node yPtr true yData yL yR)
                  ((rbStepMakeBlack s1).plug (.node xPtr false xData xl xr)))).toEntries =
                refTree.toEntries := by
              rw [← hEnt]; refine Pure.rbPlugZipper_toEntries_congr rest2 ?_
              change (_ : Pure.RbPtrTree α).toEntries =
                (Pure.RbPtrTree.node g true gData (.node yPtr false yData yL yR)
                  (s1.plug (.node xPtr false xData xl xr))).toEntries
              simp only [Pure.RbPtrTree.toEntries_node, hpEnt]
            have hBlk2 := block2_wp (envCtx := envCtx) (cfg := cfg) (ab := ab) (onExit := onExit)
              (pay := pay) (endNode := endNode) (g := g) (gData := gData)
              (gL := .node yPtr true yData yL yR)
              (gR := (rbStepMakeBlack s1).plug (.node xPtr false xData xl xr))
              (rest := rest2) (bh := bh + 1) (refTree := refTree)
              hyBlkCwf hpCwf hyBlkBh hpBh hRecEnt hAllNe
              (fun s3 rest3 hEq => by
                subst hEq
                exact ih (s3 :: rest3).length (by simp [← hLen]) s3 rest3 g gData
                  (.node yPtr true yData yL yR)
                  ((rbStepMakeBlack s1).plug (.node xPtr false xData xl xr))
                  (bh + 1) rfl rfl hpB hyBlkCwf hpCwf
                  hyBlkBh hpBh hrest2_cwf hrest2_bh hRecEnt hAllNe)
            cases rest2 with
            | nil =>
              dsimp only [List.isEmpty, Pure.rbZipperRootPtr, Pure.rbZipperPar, RbPtrZipperOwn]
                at hBlk2 ⊢
              refine wpBlockTerm_step_eq (hBlk := rfl) ?_
              wp_blk_steps
              simp only [eval_cmp_ne_self]
              refine Entails.trans ?_ hBlk2
              rw [hpRoot]
              refine Entails.trans (Q := (ptsTo endNode .full (Arm64.leBytes64 g) ∗
                  RbNodeFieldsOwn pay g yPtr s1.nodePtr endNode true gData ∗
                  RbPtrTreeOwn pay g (.node yPtr true yData yL yR)) ∗
                  (RbNodeFieldsOwn pay s1.nodePtr (s1.lPtr xPtr) (s1.rPtr xPtr) g true s1.data ∗
                    RbPtrTreeOwn pay s1.nodePtr s1.sib ∗
                    RbNodeFieldsOwn pay xPtr xl.rootPtr xr.rootPtr s1.nodePtr false xData ∗
                    RbPtrTreeOwn pay xPtr xl ∗ RbPtrTreeOwn pay xPtr xr)) ?_ ?_
              · dsimp only [Pure.RbPtrTree.rootPtr, RbPtrTreeOwn, RbNodeFieldsOwn]
                simp only [Bool.false_eq_true, ↓reduceIte]; sep_perm
              · exact Entails.trans (sepConj_mono_right _ (rbStepMakeBlack_own pay g xPtr s1 xData xl xr))
                  (by sep_perm)
            | cons s3 rest3 =>
              dsimp only [List.isEmpty, Pure.rbZipperPar] at hBlk2 ⊢
              refine rbZipperRootPtr_ne_self_of_cons pay endNode g s3 rest3 (w := yPtr)
                (by sep_perm) fun hgNeRoot => ?_
              refine wpBlockTerm_step_eq (hBlk := rfl) ?_
              wp_blk_steps
              simp only [eval_cmp_ne_true_of_ne hgNeRoot]
              refine Entails.trans ?_ hBlk2
              rw [hpRoot]
              refine Entails.trans (Q :=
                  (ptsTo endNode .full (Arm64.leBytes64 (Pure.rbZipperRootPtr g (s3 :: rest3))) ∗
                    RbPtrZipperOwn pay endNode g (s3 :: rest3) ∗
                    RbNodeFieldsOwn pay g yPtr s1.nodePtr s3.nodePtr false gData ∗
                    RbPtrTreeOwn pay g (.node yPtr true yData yL yR)) ∗
                  (RbNodeFieldsOwn pay s1.nodePtr (s1.lPtr xPtr) (s1.rPtr xPtr) g true s1.data ∗
                    RbPtrTreeOwn pay s1.nodePtr s1.sib ∗
                    RbNodeFieldsOwn pay xPtr xl.rootPtr xr.rootPtr s1.nodePtr false xData ∗
                    RbPtrTreeOwn pay xPtr xl ∗ RbPtrTreeOwn pay xPtr xr)) ?_ ?_
              · dsimp only [Pure.RbPtrTree.rootPtr, RbPtrTreeOwn, RbNodeFieldsOwn]
                simp only [Bool.false_eq_true, ↓reduceIte]; sep_perm
              · exact Entails.trans (sepConj_mono_right _ (rbStepMakeBlack_own pay g xPtr s1 xData xl xr))
                  (by sep_perm)

end Helpers

/-! ## 6. Entry Theorem (`treeBalanceAfterInsert_wpFnTerm`) -/

public section

/-- ProofLib V4 `.erased` `wpFnTerm` verification of `treeBalanceAfterInsert_l2`
    (`std::__1::__tree_balance_after_insert<__tree_node_base<void*>*>`), parametric over
    arbitrary payload predicate `pay : BitVec 64 → α → SepProp`, accepting an uninitialized
    color byte `[xPtr + 24]`. -/
theorem treeBalanceAfterInsert_wpFnTerm {α : Type}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    (pay : BitVec 64 → α → SepProp)
    (endNode xPtr : BitVec 64) (xData : α) (xl xr : Pure.RbPtrTree α)
    (zctx : List (Pure.RbPtrStep α)) (bh : Nat)
    (hend : Pure.RbEndNodeWf endNode)
    (hxl_b : xl.isBlackRoot = true) (hxr_b : xr.isBlackRoot = true)
    (hxl_cwf : xl.ColorWf) (hxr_cwf : xr.ColorWf)
    (hxl_bh : xl.blackHeight? = some bh) (hxr_bh : xr.blackHeight? = some bh)
    (hz_cwf : Pure.RbZipperColorWf zctx) (hz_bh : Pure.RbZipperBh zctx bh)
    (hallNe : (Pure.rbPlugZipper zctx (.node xPtr false xData xl xr)).AllPtrsNe endNode) :
    (let refTree := Pure.rbPlugZipper zctx (.node xPtr false xData xl xr)
     ptsTo endNode .full (Arm64.leBytes64 refTree.rootPtr) ∗
     RbPtrZipperOwn pay endNode xPtr zctx ∗
     ptsTo xPtr .full (Arm64.leBytes64 xl.rootPtr) ∗
     ptsTo (xPtr + 8#64) .full (Arm64.leBytes64 xr.rootPtr) ∗
     ptsTo (xPtr + 16#64) .full (Arm64.leBytes64 (Pure.rbZipperPar endNode zctx)) ∗
     ptsToUninit (xPtr + 24#64) 1 ∗
     RbNodePay pay xPtr xData ∗
     RbPtrTreeOwn pay xPtr xl ∗
     RbPtrTreeOwn pay xPtr xr) ⊢
    wpFnTerm arm64V4Arch .erased envCtx cfg treeBalanceAfterInsert_l2 ab
      (fun _ => |==> RbBalPost pay endNode (Pure.rbPlugZipper zctx (.node xPtr false xData xl xr)))
      (fun _ => |==> RbBalPost pay endNode (Pure.rbPlugZipper zctx (.node xPtr false xData xl xr)))
      onExit
      [.int .w64 (Pure.rbPlugZipper zctx (.node xPtr false xData xl xr)).rootPtr, .int .w64 xPtr] := by
  have _ := hend
  dsimp only
  change _ ⊢ balWp envCtx cfg ab onExit pay endNode
    (Pure.rbPlugZipper zctx (.node xPtr false xData xl xr)) 0
    [.int .w64 (Pure.rbPlugZipper zctx (.node xPtr false xData xl xr)).rootPtr, .int .w64 xPtr]
  rw [Pure.rbPlugZipper_rootPtr, Pure.RbPtrTree.rootPtr_node]
  cases zctx with
  | nil =>
    dsimp only [Pure.rbZipperRootPtr, Pure.rbZipperPar, RbPtrZipperOwn]
    refine wpBlockTerm_step_eq (hBlk := rfl) ?_
    wp_blk_steps
    simp only [eval_cmp_eq_self, eval_cmp_ne_self, ↓reduceIte]
    refine Entails.trans ?_ block39_wp
    have hxInv : (Pure.RbPtrTree.node xPtr true xData xl xr).RbInv :=
      ⟨rfl, ⟨fun h => absurd h (by decide), hxl_cwf, hxr_cwf⟩, by
        simp [Pure.RbPtrTree.blackHeight?_node_of_eq true hxl_bh hxr_bh]⟩
    refine Entails.trans ?_ (rbBalPost_bupd_intro (newTree := .node xPtr true xData xl xr)
      rfl hxInv hallNe)
    dsimp only [Pure.RbPtrTree.rootPtr, RbPtrTreeOwn, RbNodeFieldsOwn]
    simp only [↓reduceIte]; sep_perm
  | cons s1 rest1 =>
    dsimp only [Pure.rbZipperPar]
    refine rbZipperRootPtr_ne_self_of_cons pay endNode xPtr s1 rest1 (w := xl.rootPtr)
      (by sep_perm) fun hxNeRoot => ?_
    refine wpBlockTerm_step_eq (hBlk := rfl) ?_
    wp_blk_steps
    simp only [eval_cmp_eq_false_of_ne hxNeRoot, eval_cmp_ne_true_of_ne hxNeRoot,
      Bool.false_eq_true, ↓reduceIte]
    refine wpBlockTerm_step_eq (hBlk := rfl) ?_
    wp_blk_steps
    refine Entails.trans ?_ (block3_wp (s1 :: rest1).length s1 rest1 xPtr xData xl xr bh rfl
      hxl_b hxr_b hxl_cwf hxr_cwf hxl_bh hxr_bh hz_cwf hz_bh rfl hallNe)
    dsimp only [RbNodeFieldsOwn]
    simp only [Bool.false_eq_true, ↓reduceIte]; sep_perm

end -- public section

end VerifiedLibraries.Libcxx
