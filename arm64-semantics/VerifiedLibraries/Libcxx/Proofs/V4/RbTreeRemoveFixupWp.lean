/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V4.Upper
public import VerifiedLibraries.Libcxx.Proofs.Containers.RbPtrTreeAt
public import VerifiedLibraries.Libcxx.Generated.TreeRemoveDecomp

import ProofLib.Core.V4.Tactics
import ProofLib.Sep.Tactics
import VerifiedLibraries.Libcxx.Proofs.ShallowHelpers
import VerifiedLibraries.Libcxx.Proofs.V4.RbTreeWpHelpers
import VerifiedLibraries.Libcxx.Proofs.V4.RbTreeRemoveRotWp

/-!
# ProofLib V4 Body Proof for `std::__1::__tree_remove` Phase 2 Double-Black Fixup

Verifies blocks 22..54 of `treeRemove_l2` (the upward double-black rebalancing loop in LLVM
`libc++` `std::__1::__tree_remove`), reusing the terminal Case 3/4 rotation proofs in
`VerifiedLibraries.Libcxx.Proofs.V4.RbTreeRemoveRotWp`:
- `treeRemove_fixup_blk24_wp`: main loop invariant proved by structural induction on the upward
  zipper tail `rest`.
- `treeRemove_fixup_blk22_wp`: entry wrapper loading loop constants `1#64` and `8#64` before
  branching to block 24.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Libcxx

open Arm64 Arm64.Process AtomSep ProofLib.V4 ProofLib.V4.Tactics ProofLib.Arm64.V4
open VerifiedLibraries.Libcxx.Generated.TreeRemoveDecomp
open VerifiedLibraries.Libcxx.Pure

private theorem opMapVars_store (f : VarId → VarId) (w : MemW) (a v : VarId) :
    L2.opMapVars f (.store w a v) = .store w (f a) (f v) := rfl

private theorem stepOp_store (st : List L2.Fact) (w : MemW) (a v : VarId) :
    L2.Fact.stepOp st (.store w a v) = st := rfl

private theorem resolveAlias_nil (v : VarId) :
    L2.Fact.resolveAlias [] v = v := rfl

private theorem zext32_8 : BitVec.zeroExtend W.w64.bits 8#32 = 8#64 := rfl

private theorem zext32_1 : BitVec.zeroExtend W.w64.bits 1#32 = 1#64 := rfl

private theorem select_int64_ty (c : Bool) (a b : BitVec 64) :
    (if (if c = true then Val.int W.w64 a else Val.int W.w64 b).ty = Ty.int W.w64 then
      if c = true then Val.int W.w64 a else Val.int W.w64 b
    else Val.default (Ty.int W.w64)) = Val.int W.w64 (if c = true then a else b) := by
  cases c <;> rfl

private theorem on_wpOps {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {P : SepProp} {ops : List Op} {env : List Val} {k : List Val → SepProp}
    (h : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit ops env k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit ops env k := h

private theorem on_wpTerm {envCtx : Arm64EnvCtx}
    {P : SepProp} {blkId : BlockId} {jump : BlockId → List Val → SepProp}
    {post tailPost : List Val → SepProp} {t : Term} {env : List Val}
    (h : P ⊢ wpTerm arm64V4Arch .erased envCtx blkId jump post tailPost t env) :
    P ⊢ wpTerm arm64V4Arch .erased envCtx blkId jump post tailPost t env := h

local macro "wp_norm_l2" : tactic => `(tactic| (
  try (
    (first | rw [opMapVars_store] | rw [stepOp_store] | rw [resolveAlias_nil])
    repeat first
      | rw [opMapVars_store]
      | rw [stepOp_store]
      | rw [resolveAlias_nil]
      | rw [List.getD_cons_zero]
      | rw [List.getD_cons_succ]
      | rw [ProofLib.V4.Tactics.val_encodeLE_w64]
      | rw [ProofLib.V4.Tactics.val_encodeLE_w8]
      | rw [ProofLib.V4.Tactics.val_decodeLE_w64]
      | rw [ProofLib.V4.Tactics.val_decodeLE_w8]
      | rw [ProofLib.V4.Tactics.val_as64_int64]
      | rw [Val.asInt_int]
      | rw [dite_true])))

/-- Normalize the goal head to concrete `AtomSep.Entails` before running `wp_erased_steps`. -/
local macro "v4_steps" : tactic => `(tactic| (
  refine Entails.trans (Entails.refl _) ?_
  wp_erased_steps
  try ((with_reducible apply on_wpOps); wp_norm_l2; wp_erased_steps)
  try ((with_reducible apply on_wpTerm); (conv => rhs; arg 8; whnf); wp_erased_term)
  wp_norm_l2
))

private theorem entails_ite_true {P Q₁ Q₂ : SepProp} {c : Prop} [Decidable c]
    (hc : c) (h : P ⊢ Q₁) : P ⊢ (if c then Q₁ else Q₂) := by
  rw [ite_eq_left hc]; exact h

private theorem entails_ite_false {P Q₁ Q₂ : SepProp} {c : Prop} [Decidable c]
    (hc : ¬ c) (h : P ⊢ Q₂) : P ⊢ (if c then Q₁ else Q₂) := by
  rw [ite_eq_right hc]; exact h

/-- Reduce a ground decidable `if c then A else B` on the RHS to `A`. -/
local macro "v4_if_true" : tactic =>
  `(tactic| (refine entails_ite_true ?_ ?_; · decide))

/-- Reduce a ground decidable `if c then A else B` on the RHS to `B`. -/
local macro "v4_if_false" : tactic =>
  `(tactic| (refine entails_ite_false ?_ ?_; · decide))

/-- Unfold red-black ownership wrappers on an entailment goal and close by `sep_perm`. -/
local macro "rb_perm" : tactic =>
  `(tactic| (dsimp only [RbPtrZipperOwn, RbPtrStepOwn, RbPtrStep.nodePtr, RbPtrTreeOwn,
      RbNodeFieldsOwn, rbZipperRootPtr, rbZipperPar, RbPtrTree.rootPtr]; sep_perm))

/-! ## 1. Pure & Spatial Helpers -/

private theorem evalCmpPred_eq64_true (a : BitVec 64) :
    (a == a) = true :=
  beq_self_eq_true a

private theorem evalCmpPred_eq64_false {a b : BitVec 64} (h : a ≠ b) :
    ¬ ((a == b) = true) := by
  simp [h]

private theorem evalCmpPred_ne64_true {a b : BitVec 64} (h : a ≠ b) :
    (a != b) = true := by
  simp [h]

private theorem evalCmpPred_ne64_false (a : BitVec 64) :
    ¬ ((a != a) = true) := by
  simp

private theorem rbZipperCompat_true {α : Type} (rest : List (RbPtrStep α)) :
    RbZipperCompat rest true := by
  cases rest with
  | nil => rfl
  | cons _ _ => intro _; rfl

private theorem entails_ne_zero_of_fields {α : Type} {pay : BitVec 64 → α → SepProp}
    {n lPtr rPtr parPtr : BitVec 64} {isBlack : Bool} {a : α} {P R Q : SepProp}
    (hperm : P = RbNodeFieldsOwn pay n lPtr rPtr parPtr isBlack a ∗ R)
    (hk : n ≠ 0#64 → P ⊢ Q) : P ⊢ Q := by
  rw [hperm]
  exact rbNodeFieldsOwn_addrWf fun hwf => hperm ▸ hk hwf.1

private theorem entails_ne_tree_root {α : Type} {pay : BitVec 64 → α → SepProp}
    {n lPtr rPtr parPtr tPar : BitVec 64} {isBlack : Bool} {a : α} {t : RbPtrTree α}
    {P R Q : SepProp}
    (hperm : P = RbNodeFieldsOwn pay n lPtr rPtr parPtr isBlack a ∗ RbPtrTreeOwn pay tPar t ∗ R)
    (hk : n ≠ t.rootPtr → P ⊢ Q) : P ⊢ Q := by
  cases t with
  | empty =>
      rw [hperm]
      exact rbNodeFieldsOwn_addrWf fun hwf => hperm ▸ hk hwf.1
  | node m mb ma ml mr =>
      refine entails_ne_node_root (pay := pay) (par := tPar) (n := m) (b := mb) (a := ma)
        (l := ml) (r := mr) (p := n) (w := lPtr) ?_ hk
      rw [hperm]
      exact sepConj_mono rbNodeFieldsOwn_ptsTo8 (sepConj_elim_left _ R)

private theorem entails_ne_tree_root_of_ptsTo {α : Type} {pay : BitVec 64 → α → SepProp}
    {n w tPar : BitVec 64} {a : α} {t : RbPtrTree α} {P R Q : SepProp}
    (hperm : P = ptsTo n .full (leBytes64 w) ∗ RbNodePay pay n a ∗ RbPtrTreeOwn pay tPar t ∗ R)
    (hk : n ≠ t.rootPtr → P ⊢ Q) : P ⊢ Q := by
  cases t with
  | empty =>
      rw [hperm]
      refine Entails.trans
        (by sep_perm : _ ⊢ RbNodePay pay n a ∗
          (ptsTo n .full (leBytes64 w) ∗ RbPtrTreeOwn pay tPar .empty ∗ R)) ?_
      exact entails_rbNodeAddrWf fun hwf => Entails.trans (by sep_perm) (hperm ▸ hk hwf.1)
  | node m mb ma ml mr =>
      refine entails_ne_node_root (pay := pay) (par := tPar) (n := m) (b := mb) (a := ma)
        (l := ml) (r := mr) (p := n) (w := w) ?_ hk
      rw [hperm]
      sep_perm

private theorem entails_ne_zipper_root {α : Type} {pay : BitVec 64 → α → SepProp}
    {p lPtr rPtr parPtr endNode holePtr : BitVec 64} {isBlack : Bool} {a : α}
    {s2 : RbPtrStep α} {rest2 : List (RbPtrStep α)} {P Q : SepProp}
    (hcarve : P ⊢ RbNodeFieldsOwn pay p lPtr rPtr parPtr isBlack a ∗
      RbPtrZipperOwn pay endNode holePtr (s2 :: rest2))
    (hk : ∀ h' : BitVec 64, p ≠ rbZipperRootPtr h' (s2 :: rest2) → P ⊢ Q) : P ⊢ Q :=
  entails_ne_zipper_rootPtr (pay := pay) (endNode := endNode) (holePtr := holePtr)
    (s1 := s2) (rest := rest2) (p := p) (w := lPtr)
    (Entails.trans hcarve (sepConj_mono rbNodeFieldsOwn_ptsTo8 (Entails.refl _))) hk

private theorem rbZipperColorWf_parent_black_of_red_sib {α : Type}
    {pB : Bool} {w : RbPtrTree α} {rest : List (RbPtrStep α)}
    {s : RbPtrStep α} (hsB : s.isBlack = pB) (hsSib : s.sib = w)
    (hZCwf : RbZipperColorWf (s :: rest)) (hWRed : w.isBlackRoot = false) :
    pB = true := by
  cases rest with
  | nil =>
      have h := rbZipperColorWf_head_root_black hZCwf
      rw [hsB] at h; exact h
  | cons s2 rest2 =>
      cases hp : pB with
      | true => rfl
      | false =>
          rw [← hsB] at hp
          have ⟨hw, _⟩ := rbZipperColorWf_head_red_parent_black hZCwf hp
          rw [hsSib, hWRed] at hw
          exact absurd hw (by decide)

private theorem rbBlackSib_red_recolor {α : Type} {wPtr : BitVec 64} {wD : α}
    {wL wR : RbPtrTree α} {bh : Nat}
    (hwCwf : (RbPtrTree.node wPtr true wD wL wR).ColorWf)
    (hwBh : (RbPtrTree.node wPtr true wD wL wR).blackHeight? = some (bh + 1))
    (hLB : wL.isBlackRoot = true) (hRB : wR.isBlackRoot = true) :
    (RbPtrTree.node wPtr false wD wL wR).ColorWf ∧
    (RbPtrTree.node wPtr false wD wL wR).blackHeight? = some bh := by
  have ⟨_, hwLCwf, hwRCwf⟩ := hwCwf
  obtain ⟨wbc, hwLBh, hwRBh, hwbcEq⟩ := rbPtrTree_blackHeight?_node_inv hwBh
  have hwbc : wbc = bh := by simp only [ite_true] at hwbcEq; omega
  rw [hwbc] at hwLBh hwRBh
  exact ⟨⟨fun _ => ⟨hLB, hRB⟩, hwLCwf, hwRCwf⟩, RbPtrTree.blackHeight?_node_of_eq false hwLBh hwRBh⟩

section FixupHelpers

variable {α : Type} {pay : BitVec 64 → α → SepProp}
  {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
  {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
  {post tailPost : List Val → SepProp}

/-! ## 2. Shared Terminal Coloring (Block 52) & Upward Step (Block 23) -/

/-- Block 52 (`+0x238`): colors node `p` black (`1#8` at `p + 24`) and returns `[]`,
    closing `RbRemTreePost pay endNode remEntries ∗ R`. -/
private theorem treeRemove_blk52_wp
    {endNode p : BitVec 64} {pB : Bool} {pD : α} {lSub rSub : RbPtrTree α}
    {rest : List (RbPtrStep α)} {remEntries : List (BitVec 64 × α)} {bh : Nat} {R : SepProp}
    (hEntries : (rbPlugZipper rest (.node p true pD lSub rSub)).toEntries = remEntries)
    (hAllNe : ∀ e ∈ remEntries, e.1 ≠ endNode)
    (hLCwf : lSub.ColorWf) (hRCwf : rSub.ColorWf)
    (hLBh : lSub.blackHeight? = some bh) (hRBh : rSub.blackHeight? = some bh)
    (hZCwf : RbZipperColorWf rest) (hZBh : RbZipperBh rest (bh + 1))
    (hRet : (RbRemTreePost pay endNode remEntries ∗ R) ⊢ post []) :
    (ptsTo endNode .full (leBytes64 (rbZipperRootPtr p rest)) ∗
      RbPtrZipperOwn pay endNode p rest ∗
      RbNodeFieldsOwn pay p lSub.rootPtr rSub.rootPtr (rbZipperPar endNode rest) pB pD ∗
      RbPtrTreeOwn pay p lSub ∗ RbPtrTreeOwn pay p rSub ∗ R) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg treeRemove_l2 ab post tailPost onExit
        52 [.int .w64 p] := by
  dsimp only [RbNodeFieldsOwn]
  v4_steps
  let newSub : RbPtrTree α := .node p true pD lSub rSub
  let newTree : RbPtrTree α := rbPlugZipper rest newSub
  have hSubCwf : newSub.ColorWf := ⟨fun h => Bool.noConfusion h, hLCwf, hRCwf⟩
  have hSubBh : newSub.blackHeight? = some (bh + 1) :=
    RbPtrTree.blackHeight?_node_of_eq true hLBh hRBh
  have hRbInv : newTree.RbInv :=
    rbPlugZipper_rbInv hSubCwf hSubBh hZCwf hZBh (rbZipperCompat_true rest)
  have hNe : newTree.AllPtrsNe endNode :=
    RbPtrTree.allPtrsNe_of_subset hEntries hAllNe
  have hRoot : newTree.rootPtr = rbZipperRootPtr p rest :=
    rbPlugZipper_rootPtr rest newSub
  refine Entails.trans ?_ hRet
  dsimp only [RbRemTreePost]
  refine Entails.trans ?_ (sepConj_mono (sepExists_intro _ newTree) (Entails.refl R))
  rw [hRoot, rbPtrZipperOwn_plug_eq pay endNode rest newSub,
    rbPtrTreeOwn_node_eq pay (rbZipperPar endNode rest) p true pD lSub rSub]
  dsimp only [newSub, RbPtrTree.rootPtr, RbNodeFieldsOwn]
  sep_frame

/-- Block 23 (`+0xdc`): loads `s2.sib.rootPtr` from parent `s2.nodePtr` (`+8` if left child,
    `+0` if right child) and branches to block 24. -/
private theorem treeRemove_stepUp_blk23_wp
    {endNode p : BitVec 64} {pD : α} {lSub rSub : RbPtrTree α}
    {s2 : RbPtrStep α} {rest2 : List (RbPtrStep α)} {R : SepProp}
    (hBlk24 :
      (ptsTo endNode .full (leBytes64 (rbZipperRootPtr p (s2 :: rest2))) ∗
        RbPtrZipperOwn pay endNode p (s2 :: rest2) ∗
        RbPtrTreeOwn pay s2.nodePtr (.node p true pD lSub rSub) ∗ R) ⊢
        wpBlockTerm arm64V4Arch .erased envCtx cfg treeRemove_l2 ab post tailPost onExit
          24 [.int .w64 (rbZipperRootPtr p (s2 :: rest2)),
              .int .w64 8#64, .int .w64 1#64, .int .w64 s2.sib.rootPtr]) :
    (ptsTo endNode .full (leBytes64 (rbZipperRootPtr p (s2 :: rest2))) ∗
      RbPtrZipperOwn pay endNode p (s2 :: rest2) ∗
      RbNodeFieldsOwn pay p lSub.rootPtr rSub.rootPtr s2.nodePtr true pD ∗
      RbPtrTreeOwn pay p lSub ∗ RbPtrTreeOwn pay p rSub ∗ R) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg treeRemove_l2 ab post tailPost onExit
        23 [.int .w64 (rbZipperRootPtr p (s2 :: rest2)),
            .int .w64 8#64, .int .w64 1#64, .int .w64 p] := by
  cases s2 with
  | left gp gpB gpD gpR =>
      dsimp only [RbPtrZipperOwn, RbPtrStepOwn, RbPtrStep.nodePtr, RbPtrStep.sib,
        RbNodeFieldsOwn] at hBlk24 ⊢
      v4_steps
      simp only [beq_self_eq_true, ↓reduceIte]
      v4_steps
      refine Entails.trans ?_ hBlk24
      rw [rbPtrTreeOwn_node_eq]; dsimp only [RbNodeFieldsOwn]; sep_perm
  | right gp gpB gpD gpL =>
      dsimp only [RbPtrZipperOwn, RbPtrStepOwn, RbPtrStep.nodePtr, RbPtrStep.sib] at hBlk24 ⊢
      refine entails_ne_tree_root (pay := pay) (n := p) (lPtr := lSub.rootPtr)
        (rPtr := rSub.rootPtr) (parPtr := gp) (isBlack := true) (a := pD)
        (tPar := gp) (t := gpL) (by sep_perm) fun hne => ?_
      dsimp only [RbNodeFieldsOwn]
      v4_steps
      have hne_b : (p == gpL.rootPtr) = false := beq_false_of_ne hne
      simp only [hne_b, Bool.false_eq_true, ↓reduceIte, BitVec.add_zero]
      refine Entails.trans
        (Entails.of_eq (by sep_perm : _ = ptsTo gp .full (leBytes64 gpL.rootPtr) ∗ _))
        (wpOps_load_u64_le (addr := gp) (v := gpL.rootPtr) rfl ?_)
      v4_steps
      refine Entails.trans ?_ hBlk24
      rw [rbPtrTreeOwn_node_eq]; dsimp only [RbNodeFieldsOwn]; sep_perm

/-! ## 3. Left-Side Double-Black Fixup (Blocks 26..29, 35..43) -/

/-- Left-side fixup with a BLACK right sibling `w` (blocks 37..43). -/
private theorem treeRemove_fixupL_blackW_blk37_wp
    {endNode p wPtr : BitVec 64} {pB : Bool} {pD wD : α}
    {cur wL wR : RbPtrTree α} {rest : List (RbPtrStep α)}
    {remEntries : List (BitVec 64 × α)} {bh : Nat} {R : SepProp}
    (hEntries : (rbPlugZipper (.left p pB pD (.node wPtr true wD wL wR) :: rest) cur).toEntries =
      remEntries)
    (hAllNe : ∀ e ∈ remEntries, e.1 ≠ endNode)
    (hCurCwf : cur.ColorWf) (hCurBh : cur.blackHeight? = some bh)
    (hZCwf : RbZipperColorWf (.left p pB pD (.node wPtr true wD wL wR) :: rest))
    (hZBh : RbZipperBh (.left p pB pD (.node wPtr true wD wL wR) :: rest) (bh + 1))
    (hRet : (RbRemTreePost pay endNode remEntries ∗ R) ⊢ post [])
    (hStepUp : ∀ (s2 : RbPtrStep α) (rest2 : List (RbPtrStep α)),
      rest = s2 :: rest2 → pB = true →
      wL.isBlackRoot = true → wR.isBlackRoot = true →
      (ptsTo endNode .full (leBytes64 (rbZipperRootPtr p (s2 :: rest2))) ∗
        RbPtrZipperOwn pay endNode p (s2 :: rest2) ∗
        RbNodeFieldsOwn pay p cur.rootPtr wPtr s2.nodePtr true pD ∗
        RbPtrTreeOwn pay p cur ∗
        RbPtrTreeOwn pay p (.node wPtr false wD wL wR) ∗ R) ⊢
        wpBlockTerm arm64V4Arch .erased envCtx cfg treeRemove_l2 ab post tailPost onExit
          23 [.int .w64 (rbZipperRootPtr p (s2 :: rest2)),
              .int .w64 8#64, .int .w64 1#64, .int .w64 p]) :
    (ptsTo endNode .full
        (leBytes64 (rbZipperRootPtr cur.rootPtr (.left p pB pD (.node wPtr true wD wL wR) :: rest))) ∗
      RbPtrZipperOwn pay endNode cur.rootPtr (.left p pB pD (.node wPtr true wD wL wR) :: rest) ∗
      RbPtrTreeOwn pay p cur ∗ R) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg treeRemove_l2 ab post tailPost onExit
        37 [.int .w64 (rbZipperRootPtr cur.rootPtr (.left p pB pD (.node wPtr true wD wL wR) :: rest)),
            .int .w64 8#64, .int .w64 1#64, .int .w64 wPtr] := by
  have hBlk41 : wL.isBlackRoot = true → wR.isBlackRoot = true →
      (ptsTo endNode .full
          (leBytes64 (rbZipperRootPtr cur.rootPtr (.left p pB pD (.node wPtr true wD wL wR) :: rest))) ∗
        RbPtrZipperOwn pay endNode cur.rootPtr (.left p pB pD (.node wPtr true wD wL wR) :: rest) ∗
        RbPtrTreeOwn pay p cur ∗ R) ⊢
        wpBlockTerm arm64V4Arch .erased envCtx cfg treeRemove_l2 ab post tailPost onExit
          41 [.int .w64 (rbZipperRootPtr cur.rootPtr (.left p pB pD (.node wPtr true wD wL wR) :: rest)),
              .int .w64 8#64, .int .w64 1#64, .int .w64 wPtr] := by
    intro hLB hRB
    have ⟨hwRedCwf, hwRedBh⟩ :=
      rbBlackSib_red_recolor (rbZipperColorWf_head_sib hZCwf) hZBh.1 hLB hRB
    have hEntries' : (rbPlugZipper rest (.node p true pD cur (.node wPtr false wD wL wR))).toEntries =
        remEntries := by
      rw [← hEntries]; apply rbPlugZipper_toEntries_congr; simp [RbPtrStep.plug]
    cases rest with
    | nil =>
        dsimp only [RbPtrZipperOwn, RbPtrStepOwn, RbPtrStep.nodePtr, RbPtrTreeOwn, RbNodeFieldsOwn,
          rbZipperRootPtr, rbZipperPar]
        v4_steps
        rw [ite_eq_left (evalCmpPred_eq64_true p)]
        refine Entails.trans ?_
          (treeRemove_blk52_wp (pay := pay) (pB := pB) (lSub := cur)
            (rSub := .node wPtr false wD wL wR) (rest := []) (bh := bh)
            hEntries' hAllNe hCurCwf hwRedCwf hCurBh hwRedBh trivial trivial hRet)
        rb_perm
    | cons s2 rest2 =>
        rw [RbPtrZipperOwn]
        dsimp only [RbPtrStepOwn, RbPtrStep.nodePtr, rbZipperRootPtr, RbPtrTree.rootPtr]
        refine entails_ne_zipper_root (pay := pay) (p := p) (lPtr := cur.rootPtr) (rPtr := wPtr)
          (parPtr := rbZipperPar endNode (s2 :: rest2)) (isBlack := pB) (a := pD)
          (endNode := endNode) (holePtr := p) (s2 := s2) (rest2 := rest2)
          (by sep_perm) fun _ hne => ?_
        dsimp only [RbPtrTreeOwn, RbNodeFieldsOwn]
        v4_steps
        have hne' : p ≠ rbZipperRootPtr s2.nodePtr rest2 := by simpa [rbZipperRootPtr] using hne
        dsimp only [RbPtrStep.nodePtr] at hne'
        rw [ite_eq_right (evalCmpPred_eq64_false hne')]
        v4_steps
        cases pB with
        | false =>
            v4_if_false
            v4_steps
            refine Entails.trans ?_
              (treeRemove_blk52_wp (pay := pay) (pB := false) (lSub := cur)
                (rSub := .node wPtr false wD wL wR) (rest := s2 :: rest2) (bh := bh)
                hEntries' hAllNe hCurCwf hwRedCwf hCurBh hwRedBh
                (rbZipperColorWf_tail hZCwf) hZBh.2 hRet)
            dsimp only [RbPtrTreeOwn, RbNodeFieldsOwn, RbPtrTree.rootPtr, rbZipperRootPtr,
              RbPtrStep.nodePtr]; sep_perm
        | true =>
            v4_if_true
            refine Entails.trans ?_ (hStepUp s2 rest2 rfl rfl hLB hRB)
            dsimp only [RbPtrTreeOwn, RbNodeFieldsOwn, RbPtrTree.rootPtr, rbZipperPar,
              rbZipperRootPtr, RbPtrStep.nodePtr]; sep_perm
  have hBlk39 : wL.isBlackRoot = true →
      (ptsTo endNode .full
          (leBytes64 (rbZipperRootPtr cur.rootPtr (.left p pB pD (.node wPtr true wD wL wR) :: rest))) ∗
        RbPtrZipperOwn pay endNode cur.rootPtr (.left p pB pD (.node wPtr true wD wL wR) :: rest) ∗
        RbPtrTreeOwn pay p cur ∗ R) ⊢
        wpBlockTerm arm64V4Arch .erased envCtx cfg treeRemove_l2 ab post tailPost onExit
          39 [.int .w64 (rbZipperRootPtr cur.rootPtr (.left p pB pD (.node wPtr true wD wL wR) :: rest)),
              .int .w64 8#64, .int .w64 1#64, .int .w64 wPtr, .int .w64 wL.rootPtr] := by
    intro hLB
    cases wR with
    | empty =>
        dsimp only [RbPtrZipperOwn, RbPtrStepOwn, RbPtrTreeOwn, RbNodeFieldsOwn, RbPtrTree.rootPtr]
        v4_steps; v4_if_true
        refine Entails.trans ?_ (hBlk41 hLB rfl); rb_perm
    | node rPtr rB rD rl rr =>
        dsimp only [RbPtrZipperOwn, RbPtrStepOwn, RbPtrTreeOwn]
        refine entails_ne_zero_of_fields (pay := pay) (n := rPtr) (lPtr := rl.rootPtr)
          (rPtr := rr.rootPtr) (parPtr := wPtr) (isBlack := rB) (a := rD) (by sep_perm)
          fun hrNe0 => ?_
        dsimp only [RbNodeFieldsOwn, RbPtrTree.rootPtr]
        v4_steps
        rw [ite_eq_right (evalCmpPred_eq64_false hrNe0)]
        v4_steps
        cases rB with
        | false =>
            v4_if_true
            refine Entails.trans ?_
              (treeRemove_case34L_blk56_wp (pay := pay) (lPtr := wL.rootPtr)
                (hCase3 := fun h => Bool.noConfusion h)
                hEntries hAllNe hCurCwf hCurBh hZCwf hZBh hRet)
            rb_perm
        | true =>
            v4_if_false
            refine Entails.trans ?_ (hBlk41 hLB rfl); rb_perm
  cases wL with
  | empty =>
      dsimp only [RbPtrZipperOwn, RbPtrStepOwn, RbPtrTreeOwn, RbNodeFieldsOwn, RbPtrTree.rootPtr]
      v4_steps; v4_if_true
      refine Entails.trans ?_ (hBlk39 rfl); rb_perm
  | node lPtr lB lD ll lr =>
      dsimp only [RbPtrZipperOwn, RbPtrStepOwn, RbPtrTreeOwn]
      refine entails_ne_zero_of_fields (pay := pay) (n := lPtr) (lPtr := ll.rootPtr)
        (rPtr := lr.rootPtr) (parPtr := wPtr) (isBlack := lB) (a := lD) (by sep_perm)
        fun hlNe0 => ?_
      dsimp only [RbNodeFieldsOwn, RbPtrTree.rootPtr]
      v4_steps
      rw [ite_eq_right (evalCmpPred_eq64_false hlNe0)]
      v4_steps
      cases lB with
      | false =>
          v4_if_true
          refine Entails.trans ?_
            (treeRemove_case34L_blk55_wp (pay := pay)
              hEntries hAllNe hCurCwf hCurBh hZCwf hZBh hRet)
          rb_perm
      | true =>
          v4_if_false
          refine Entails.trans ?_ (hBlk39 rfl); rb_perm

/-- Block 36 (`+0x154`): completes left-rotation of `p` under RED sibling `wPtr`, updating `root`
    via `select`, and transitions to `treeRemove_fixupL_blackW_blk37_wp` with black sibling `wlPtr`. -/
private theorem treeRemove_blk36_wp
    {endNode p wPtr wlPtr oldRoot : BitVec 64} {pD wD wlD : α}
    {cur wR wll wlr : RbPtrTree α} {rest : List (RbPtrStep α)}
    {remEntries : List (BitVec 64 × α)} {bh : Nat} {R : SepProp}
    (hEntries' : (rbPlugZipper
      (.left p false pD (.node wlPtr true wlD wll wlr) :: .left wPtr true wD wR :: rest)
      cur).toEntries = remEntries)
    (hAllNe : ∀ e ∈ remEntries, e.1 ≠ endNode)
    (hCurCwf : cur.ColorWf) (hCurBh : cur.blackHeight? = some bh)
    (hZCwf' : RbZipperColorWf
      (.left p false pD (.node wlPtr true wlD wll wlr) :: .left wPtr true wD wR :: rest))
    (hZBh' : RbZipperBh
      (.left p false pD (.node wlPtr true wlD wll wlr) :: .left wPtr true wD wR :: rest) (bh + 1))
    (hRet : (RbRemTreePost pay endNode remEntries ∗ R) ⊢ post [])
    (hSel : (if oldRoot == p then wPtr else oldRoot) = rbZipperRootPtr wPtr rest) :
    (ptsTo endNode .full (leBytes64 (rbZipperRootPtr wPtr rest)) ∗
      RbPtrZipperOwn pay endNode wPtr rest ∗
      RbNodeFieldsOwn pay wPtr wlPtr wR.rootPtr (rbZipperPar endNode rest) true wD ∗
      RbPtrTreeOwn pay wPtr wR ∗
      RbNodeFieldsOwn pay p cur.rootPtr wlPtr (rbZipperPar endNode rest) false pD ∗
      RbPtrTreeOwn pay p cur ∗
      RbNodeFieldsOwn pay wlPtr wll.rootPtr wlr.rootPtr p true wlD ∗
      RbPtrTreeOwn pay wlPtr wll ∗ RbPtrTreeOwn pay wlPtr wlr ∗ R) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg treeRemove_l2 ab post tailPost onExit
        36 [.int .w64 oldRoot, .int .w64 8#64, .int .w64 1#64, .int .w64 wPtr,
            .int .w64 p, .int .w64 wPtr] := by
  dsimp only [RbNodeFieldsOwn]; v4_steps
  rw [select_int64_ty, hSel]
  refine Entails.trans ?_
    (treeRemove_fixupL_blackW_blk37_wp (pay := pay)
      (rest := .left wPtr true wD wR :: rest) (bh := bh)
      hEntries' hAllNe hCurCwf hCurBh hZCwf' hZBh' hRet
      (fun _ _ _ h => Bool.noConfusion h))
  rb_perm

private theorem treeRemove_fixupL_redW_blk26_cons_wp
    {endNode p wPtr wlPtr : BitVec 64} {pD wD wlD : α}
    {cur wR wll wlr : RbPtrTree α} {s2 : RbPtrStep α} {rest2 : List (RbPtrStep α)}
    {remEntries : List (BitVec 64 × α)} {bh : Nat} {R : SepProp}
    (hEntries' : (rbPlugZipper
      (.left p false pD (.node wlPtr true wlD wll wlr) :: .left wPtr true wD wR :: s2 :: rest2)
      cur).toEntries = remEntries)
    (hAllNe : ∀ e ∈ remEntries, e.1 ≠ endNode)
    (hCurCwf : cur.ColorWf) (hCurBh : cur.blackHeight? = some bh)
    (hZCwf' : RbZipperColorWf
      (.left p false pD (.node wlPtr true wlD wll wlr) :: .left wPtr true wD wR :: s2 :: rest2))
    (hZBh' : RbZipperBh
      (.left p false pD (.node wlPtr true wlD wll wlr) :: .left wPtr true wD wR :: s2 :: rest2)
      (bh + 1))
    (hRet : (RbRemTreePost pay endNode remEntries ∗ R) ⊢ post [])
    (hwlNe0 : wlPtr ≠ 0#64) :
    (ptsTo endNode .full
        (leBytes64 (rbZipperRootPtr cur.rootPtr
          (.left p true pD (.node wPtr false wD (.node wlPtr true wlD wll wlr) wR) :: s2 :: rest2))) ∗
      ((RbNodeFieldsOwn pay p cur.rootPtr wPtr (rbZipperPar endNode (s2 :: rest2)) true pD ∗
          (RbNodeFieldsOwn pay wPtr wlPtr wR.rootPtr p false wD ∗
            (RbNodeFieldsOwn pay wlPtr wll.rootPtr wlr.rootPtr wPtr true wlD ∗
              RbPtrTreeOwn pay wlPtr wll ∗ RbPtrTreeOwn pay wlPtr wlr) ∗
            RbPtrTreeOwn pay wPtr wR)) ∗
        RbPtrZipperOwn pay endNode p (s2 :: rest2)) ∗
      RbPtrTreeOwn pay p cur ∗ R) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg treeRemove_l2 ab post tailPost onExit
        26 [.int .w64 (rbZipperRootPtr cur.rootPtr
              (.left p true pD (.node wPtr false wD (.node wlPtr true wlD wll wlr) wR) :: s2 :: rest2)),
            .int .w64 8#64, .int .w64 1#64, .int .w64 wPtr, .int .w64 p] := by
  have hBlk36 := fun (oldRoot : BitVec 64)
      (hSel : (if oldRoot == p then wPtr else oldRoot) = rbZipperRootPtr wPtr (s2 :: rest2)) =>
    treeRemove_blk36_wp (pay := pay) (envCtx := envCtx) (cfg := cfg) (ab := ab)
      (onExit := onExit) (post := post) (tailPost := tailPost)
      hEntries' hAllNe hCurCwf hCurBh hZCwf' hZBh' hRet hSel
  refine entails_ne_zipper_root (pay := pay) (p := p) (lPtr := cur.rootPtr) (rPtr := wPtr)
    (parPtr := rbZipperPar endNode (s2 :: rest2)) (isBlack := true) (a := pD)
    (endNode := endNode) (holePtr := p) (s2 := s2) (rest2 := rest2)
    (by sep_perm) fun _ hpNeRoot => ?_
  have hRootEq : rbZipperRootPtr cur.rootPtr
      (.left p true pD (.node wPtr false wD (.node wlPtr true wlD wll wlr) wR) :: s2 :: rest2) =
      rbZipperRootPtr wPtr (s2 :: rest2) := rfl
  have hpNe' : (rbZipperRootPtr wPtr (s2 :: rest2) == p) = false :=
    beq_false_of_ne (Ne.symm (by simpa [rbZipperRootPtr] using hpNeRoot))
  have hSel : (if rbZipperRootPtr wPtr (s2 :: rest2) == p then wPtr
      else rbZipperRootPtr wPtr (s2 :: rest2)) = rbZipperRootPtr wPtr (s2 :: rest2) := by
    simp [hpNe']
  rw [hRootEq]
  dsimp only [RbNodeFieldsOwn]
  v4_steps; rw [ite_eq_right (evalCmpPred_eq64_false hwlNe0)]; v4_steps
  cases s2 with
  | left gp gpB gpD gpR =>
      dsimp only [RbPtrZipperOwn, RbPtrStepOwn, RbPtrStep.nodePtr, RbNodeFieldsOwn,
        rbZipperPar]
      v4_steps; rw [ite_eq_left (evalCmpPred_eq64_true p)]; v4_steps
      refine Entails.trans ?_ (hBlk36 (rbZipperRootPtr wPtr (.left gp gpB gpD gpR :: rest2)) hSel)
      dsimp only [RbPtrZipperOwn, RbPtrStepOwn, RbPtrStep.nodePtr, RbNodeFieldsOwn,
        rbZipperPar]; sep_perm
  | right gp gpB gpD gpL =>
      rw [RbPtrZipperOwn]
      dsimp only [RbPtrStepOwn, RbPtrStep.nodePtr, rbZipperPar]
      refine entails_ne_tree_root_of_ptsTo (pay := pay) (n := p) (w := cur.rootPtr)
        (tPar := gp) (a := pD) (t := gpL) (by sep_perm) fun hpNeGpL => ?_
      dsimp only [RbNodeFieldsOwn]
      v4_steps; rw [ite_eq_right (evalCmpPred_eq64_false hpNeGpL)]; v4_steps
      refine Entails.trans ?_ (hBlk36 (rbZipperRootPtr wPtr (.right gp gpB gpD gpL :: rest2)) hSel)
      rw [RbPtrZipperOwn]
      dsimp only [RbPtrStepOwn, RbPtrStep.nodePtr, RbNodeFieldsOwn, rbZipperPar]; sep_perm

/-- Case 1L (blocks 26..29, 35, 36): RED right sibling `w`. Left-rotates `p` and jumps to block 37
    with `pB' = false` (discharging `hStepUp` vacuously). -/
private theorem treeRemove_fixupL_redW_blk26_wp
    {endNode p wPtr : BitVec 64} {pB : Bool} {pD wD : α}
    {cur wL wR : RbPtrTree α} {rest : List (RbPtrStep α)}
    {remEntries : List (BitVec 64 × α)} {bh : Nat} {R : SepProp}
    (hEntries : (rbPlugZipper (.left p pB pD (.node wPtr false wD wL wR) :: rest) cur).toEntries =
      remEntries)
    (hAllNe : ∀ e ∈ remEntries, e.1 ≠ endNode)
    (hCurCwf : cur.ColorWf) (hCurBh : cur.blackHeight? = some bh)
    (hZCwf : RbZipperColorWf (.left p pB pD (.node wPtr false wD wL wR) :: rest))
    (hZBh : RbZipperBh (.left p pB pD (.node wPtr false wD wL wR) :: rest) (bh + 1))
    (hRet : (RbRemTreePost pay endNode remEntries ∗ R) ⊢ post []) :
    (ptsTo endNode .full
        (leBytes64 (rbZipperRootPtr cur.rootPtr (.left p pB pD (.node wPtr false wD wL wR) :: rest))) ∗
      RbPtrZipperOwn pay endNode cur.rootPtr (.left p pB pD (.node wPtr false wD wL wR) :: rest) ∗
      RbPtrTreeOwn pay p cur ∗ R) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg treeRemove_l2 ab post tailPost onExit
        26 [.int .w64 (rbZipperRootPtr cur.rootPtr (.left p pB pD (.node wPtr false wD wL wR) :: rest)),
            .int .w64 8#64, .int .w64 1#64, .int .w64 wPtr, .int .w64 p] := by
  have hpB : pB = true := rbZipperColorWf_parent_black_of_red_sib rfl rfl hZCwf rfl
  subst hpB
  have ⟨hwRed, hwLCwf, hwRCwf⟩ := rbZipperColorWf_head_sib hZCwf
  have ⟨hwLBlack, _⟩ := hwRed rfl
  obtain ⟨wbc, hwLBh, hwRBh, hwbcEq⟩ := rbPtrTree_blackHeight?_node_inv hZBh.1
  have hwbc : wbc = bh + 1 := by simp only [Bool.false_eq_true, ite_false, Nat.add_zero] at hwbcEq; omega
  rw [hwbc] at hwLBh hwRBh
  have hwLNe : wL ≠ .empty := rbPtrTree_ne_empty_of_bh_succ hwLBh
  cases wL with
  | empty => exact absurd rfl hwLNe
  | node wlPtr wlB wlD wll wlr =>
      dsimp only [RbPtrTree.isBlackRoot] at hwLBlack
      subst hwLBlack
      let z' : List (RbPtrStep α) :=
        .left p false pD (.node wlPtr true wlD wll wlr) :: .left wPtr true wD wR :: rest
      have hEntries' : (rbPlugZipper z' cur).toEntries = remEntries := by
        rw [← hEntries]; dsimp only [z', rbPlugZipper]
        apply rbPlugZipper_toEntries_congr; simp [RbPtrStep.plug, RbPtrTree.toEntries, List.append_assoc]
      have hZCwf' : RbZipperColorWf z' := by
        dsimp only [z', RbZipperColorWf, RbPtrStep.sib, RbPtrStep.isBlack, RbPtrTree.isBlackRoot]
        refine ⟨hwLCwf, fun _ => ⟨rfl, rfl⟩, ?_⟩
        cases rest with
        | nil => exact ⟨rfl, hwRCwf⟩
        | cons _ _ => exact ⟨hwRCwf, fun h => Bool.noConfusion h, rbZipperColorWf_tail hZCwf⟩
      have hZBh' : RbZipperBh z' (bh + 1) := ⟨hwLBh, hwRBh, hZBh.2⟩
      have hBlk36 := fun (oldRoot : BitVec 64)
          (hSel : (if oldRoot == p then wPtr else oldRoot) = rbZipperRootPtr wPtr rest) =>
        treeRemove_blk36_wp (pay := pay) (envCtx := envCtx) (cfg := cfg) (ab := ab)
          (onExit := onExit) (post := post) (tailPost := tailPost)
          hEntries' hAllNe hCurCwf hCurBh hZCwf' hZBh' hRet hSel
      rw [RbPtrZipperOwn]
      dsimp only [RbPtrStepOwn, RbPtrStep.nodePtr, RbPtrTreeOwn, RbPtrTree.rootPtr]
      refine entails_ne_zero_of_fields (pay := pay) (n := wlPtr) (lPtr := wll.rootPtr)
        (rPtr := wlr.rootPtr) (parPtr := wPtr) (isBlack := true) (a := wlD) (by sep_perm)
        fun hwlNe0 => ?_
      cases rest with
      | nil =>
          dsimp only [RbPtrZipperOwn, RbNodeFieldsOwn, rbZipperRootPtr, rbZipperPar,
            RbPtrStep.nodePtr]
          v4_steps; rw [ite_eq_right (evalCmpPred_eq64_false hwlNe0)]
          v4_steps; v4_steps; rw [ite_eq_left (evalCmpPred_eq64_true p)]; v4_steps
          refine Entails.trans ?_ (hBlk36 p (by simp [rbZipperRootPtr])); rb_perm
      | cons s2 rest2 =>
          exact treeRemove_fixupL_redW_blk26_cons_wp
            hEntries' hAllNe hCurCwf hCurBh hZCwf' hZBh' hRet hwlNe0

/-! ## 4. Right-Side Double-Black Fixup (Blocks 31..34, 44..51) -/

/-- Right-side fixup with a BLACK left sibling `w` (blocks 46..51). -/
private theorem treeRemove_fixupR_blackW_blk46_wp
    {endNode p wPtr : BitVec 64} {pB : Bool} {pD wD : α}
    {cur wL wR : RbPtrTree α} {rest : List (RbPtrStep α)}
    {remEntries : List (BitVec 64 × α)} {bh : Nat} {R : SepProp}
    (hEntries : (rbPlugZipper (.right p pB pD (.node wPtr true wD wL wR) :: rest) cur).toEntries =
      remEntries)
    (hAllNe : ∀ e ∈ remEntries, e.1 ≠ endNode)
    (hCurCwf : cur.ColorWf) (hCurBh : cur.blackHeight? = some bh)
    (hZCwf : RbZipperColorWf (.right p pB pD (.node wPtr true wD wL wR) :: rest))
    (hZBh : RbZipperBh (.right p pB pD (.node wPtr true wD wL wR) :: rest) (bh + 1))
    (hRet : (RbRemTreePost pay endNode remEntries ∗ R) ⊢ post [])
    (hStepUp : ∀ (s2 : RbPtrStep α) (rest2 : List (RbPtrStep α)),
      rest = s2 :: rest2 → pB = true →
      wL.isBlackRoot = true → wR.isBlackRoot = true →
      (ptsTo endNode .full (leBytes64 (rbZipperRootPtr p (s2 :: rest2))) ∗
        RbPtrZipperOwn pay endNode p (s2 :: rest2) ∗
        RbNodeFieldsOwn pay p wPtr cur.rootPtr s2.nodePtr true pD ∗
        RbPtrTreeOwn pay p (.node wPtr false wD wL wR) ∗
        RbPtrTreeOwn pay p cur ∗ R) ⊢
        wpBlockTerm arm64V4Arch .erased envCtx cfg treeRemove_l2 ab post tailPost onExit
          23 [.int .w64 (rbZipperRootPtr p (s2 :: rest2)),
              .int .w64 8#64, .int .w64 1#64, .int .w64 p]) :
    (ptsTo endNode .full
        (leBytes64 (rbZipperRootPtr cur.rootPtr (.right p pB pD (.node wPtr true wD wL wR) :: rest))) ∗
      RbPtrZipperOwn pay endNode cur.rootPtr (.right p pB pD (.node wPtr true wD wL wR) :: rest) ∗
      RbPtrTreeOwn pay p cur ∗ R) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg treeRemove_l2 ab post tailPost onExit
        46 [.int .w64 (rbZipperRootPtr cur.rootPtr (.right p pB pD (.node wPtr true wD wL wR) :: rest)),
            .int .w64 8#64, .int .w64 1#64, .int .w64 wPtr] := by
  have hBlk50 : wL.isBlackRoot = true → wR.isBlackRoot = true →
      (ptsTo endNode .full
          (leBytes64 (rbZipperRootPtr cur.rootPtr (.right p pB pD (.node wPtr true wD wL wR) :: rest))) ∗
        RbPtrZipperOwn pay endNode cur.rootPtr (.right p pB pD (.node wPtr true wD wL wR) :: rest) ∗
        RbPtrTreeOwn pay p cur ∗ R) ⊢
        wpBlockTerm arm64V4Arch .erased envCtx cfg treeRemove_l2 ab post tailPost onExit
          50 [.int .w64 (rbZipperRootPtr cur.rootPtr (.right p pB pD (.node wPtr true wD wL wR) :: rest)),
              .int .w64 8#64, .int .w64 1#64, .int .w64 wPtr] := by
    intro hLB hRB
    have ⟨hwRedCwf, hwRedBh⟩ :=
      rbBlackSib_red_recolor (rbZipperColorWf_head_sib hZCwf) hZBh.1 hLB hRB
    have hEntries' : (rbPlugZipper rest (.node p true pD (.node wPtr false wD wL wR) cur)).toEntries =
        remEntries := by
      rw [← hEntries]; apply rbPlugZipper_toEntries_congr; simp [RbPtrStep.plug]
    cases pB with
    | false =>
        rw [RbPtrZipperOwn]
        dsimp only [RbPtrStepOwn, RbPtrStep.nodePtr, RbPtrTreeOwn, RbNodeFieldsOwn,
          rbZipperRootPtr, RbPtrTree.rootPtr]
        v4_steps; v4_if_true
        refine Entails.trans ?_
          (treeRemove_blk52_wp (pay := pay) (pB := false)
            (lSub := .node wPtr false wD wL wR) (rSub := cur) (rest := rest) (bh := bh)
            hEntries' hAllNe hwRedCwf hCurCwf hwRedBh hCurBh
            (rbZipperColorWf_tail hZCwf) hZBh.2 hRet)
        dsimp only [RbPtrTreeOwn, RbNodeFieldsOwn, RbPtrTree.rootPtr]; sep_perm
    | true =>
        cases rest with
        | nil =>
            dsimp only [RbPtrZipperOwn, RbPtrStepOwn, RbPtrStep.nodePtr, RbPtrTreeOwn,
              RbNodeFieldsOwn, rbZipperRootPtr, rbZipperPar]
            v4_steps; v4_if_false
            v4_steps; refine entails_ite_false (by simp [L2.cmpPredInvert]) ?_
            refine Entails.trans ?_
              (treeRemove_blk52_wp (pay := pay) (pB := true)
                (lSub := .node wPtr false wD wL wR) (rSub := cur) (rest := []) (bh := bh)
                hEntries' hAllNe hwRedCwf hCurCwf hwRedBh hCurBh trivial trivial hRet)
            rb_perm
        | cons s2 rest2 =>
            rw [RbPtrZipperOwn]
            dsimp only [RbPtrStepOwn, RbPtrStep.nodePtr, rbZipperRootPtr, RbPtrTree.rootPtr]
            refine entails_ne_zipper_root (pay := pay) (p := p) (lPtr := wPtr) (rPtr := cur.rootPtr)
              (parPtr := rbZipperPar endNode (s2 :: rest2)) (isBlack := true) (a := pD)
              (endNode := endNode) (holePtr := p) (s2 := s2) (rest2 := rest2)
              (by sep_perm) fun _ hne => ?_
            dsimp only [RbPtrTreeOwn, RbNodeFieldsOwn]
            v4_steps; v4_if_false
            v4_steps
            have hne' : p ≠ rbZipperRootPtr s2.nodePtr rest2 := by simpa [rbZipperRootPtr] using hne
            dsimp only [RbPtrStep.nodePtr] at hne'
            refine entails_ite_true (by simp [L2.cmpPredInvert, hne']) ?_
            refine Entails.trans ?_ (hStepUp s2 rest2 rfl rfl hLB hRB)
            dsimp only [RbPtrTreeOwn, RbNodeFieldsOwn, RbPtrTree.rootPtr, rbZipperPar,
              rbZipperRootPtr, RbPtrStep.nodePtr]; sep_perm
  have hBlk48 : wL.isBlackRoot = true →
      (ptsTo endNode .full
          (leBytes64 (rbZipperRootPtr cur.rootPtr (.right p pB pD (.node wPtr true wD wL wR) :: rest))) ∗
        RbPtrZipperOwn pay endNode cur.rootPtr (.right p pB pD (.node wPtr true wD wL wR) :: rest) ∗
        RbPtrTreeOwn pay p cur ∗ R) ⊢
        wpBlockTerm arm64V4Arch .erased envCtx cfg treeRemove_l2 ab post tailPost onExit
          48 [.int .w64 (rbZipperRootPtr cur.rootPtr (.right p pB pD (.node wPtr true wD wL wR) :: rest)),
              .int .w64 8#64, .int .w64 1#64, .int .w64 wPtr, .int .w64 wL.rootPtr] := by
    intro hLB
    cases wR with
    | empty =>
        dsimp only [RbPtrZipperOwn, RbPtrStepOwn, RbPtrTreeOwn, RbNodeFieldsOwn, RbPtrTree.rootPtr]
        v4_steps; v4_if_true
        refine Entails.trans ?_ (hBlk50 hLB rfl); rb_perm
    | node rPtr rB rD rl rr =>
        dsimp only [RbPtrZipperOwn, RbPtrStepOwn, RbPtrTreeOwn]
        refine entails_ne_zero_of_fields (pay := pay) (n := rPtr) (lPtr := rl.rootPtr)
          (rPtr := rr.rootPtr) (parPtr := wPtr) (isBlack := rB) (a := rD) (by sep_perm)
          fun hrNe0 => ?_
        dsimp only [RbNodeFieldsOwn, RbPtrTree.rootPtr]
        v4_steps
        rw [ite_eq_right (evalCmpPred_eq64_false hrNe0)]
        v4_steps
        cases rB with
        | false =>
            v4_if_true
            refine Entails.trans ?_
              (treeRemove_case34R_blk62_wp (pay := pay)
                hEntries hAllNe hCurCwf hCurBh hZCwf hZBh hRet)
            rb_perm
        | true =>
            v4_if_false
            refine Entails.trans ?_ (hBlk50 hLB rfl); rb_perm
  cases wL with
  | empty =>
      dsimp only [RbPtrZipperOwn, RbPtrStepOwn, RbPtrTreeOwn, RbNodeFieldsOwn, RbPtrTree.rootPtr]
      v4_steps; v4_if_true
      refine Entails.trans ?_ (hBlk48 rfl); rb_perm
  | node lPtr lB lD ll lr =>
      dsimp only [RbPtrZipperOwn, RbPtrStepOwn, RbPtrTreeOwn]
      refine entails_ne_zero_of_fields (pay := pay) (n := lPtr) (lPtr := ll.rootPtr)
        (rPtr := lr.rootPtr) (parPtr := wPtr) (isBlack := lB) (a := lD) (by sep_perm)
        fun hlNe0 => ?_
      dsimp only [RbNodeFieldsOwn, RbPtrTree.rootPtr]
      v4_steps
      rw [ite_eq_right (evalCmpPred_eq64_false hlNe0)]
      v4_steps
      cases lB with
      | false =>
          v4_if_true
          refine Entails.trans ?_
            (treeRemove_case34R_blk69_wp (pay := pay)
              hEntries hAllNe hCurCwf hCurBh hZCwf hZBh hRet)
          rb_perm
      | true =>
          v4_if_false
          refine Entails.trans ?_ (hBlk48 rfl); rb_perm

/-- Block 45 (`+0x1dc`): completes right-rotation of `p` under RED sibling `wPtr`, updating `root`
    via `select`, and transitions to `treeRemove_fixupR_blackW_blk46_wp` with black sibling `wrPtr`. -/
private theorem treeRemove_blk45_wp
    {endNode p wPtr wrPtr oldRoot : BitVec 64} {pD wD wrD : α}
    {cur wL wrl wrr : RbPtrTree α} {rest : List (RbPtrStep α)}
    {remEntries : List (BitVec 64 × α)} {bh : Nat} {R : SepProp}
    (hEntries' : (rbPlugZipper
      (.right p false pD (.node wrPtr true wrD wrl wrr) :: .right wPtr true wD wL :: rest)
      cur).toEntries = remEntries)
    (hAllNe : ∀ e ∈ remEntries, e.1 ≠ endNode)
    (hCurCwf : cur.ColorWf) (hCurBh : cur.blackHeight? = some bh)
    (hZCwf' : RbZipperColorWf
      (.right p false pD (.node wrPtr true wrD wrl wrr) :: .right wPtr true wD wL :: rest))
    (hZBh' : RbZipperBh
      (.right p false pD (.node wrPtr true wrD wrl wrr) :: .right wPtr true wD wL :: rest) (bh + 1))
    (hRet : (RbRemTreePost pay endNode remEntries ∗ R) ⊢ post [])
    (hSel : (if oldRoot == p then wPtr else oldRoot) = rbZipperRootPtr wPtr rest) :
    (ptsTo endNode .full (leBytes64 (rbZipperRootPtr wPtr rest)) ∗
      RbPtrZipperOwn pay endNode wPtr rest ∗
      RbNodeFieldsOwn pay wPtr wL.rootPtr wrPtr (rbZipperPar endNode rest) true wD ∗
      RbPtrTreeOwn pay wPtr wL ∗
      RbNodeFieldsOwn pay p wrPtr cur.rootPtr (rbZipperPar endNode rest) false pD ∗
      RbPtrTreeOwn pay p cur ∗
      RbNodeFieldsOwn pay wrPtr wrl.rootPtr wrr.rootPtr p true wrD ∗
      RbPtrTreeOwn pay wrPtr wrl ∗ RbPtrTreeOwn pay wrPtr wrr ∗ R) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg treeRemove_l2 ab post tailPost onExit
        45 [.int .w64 oldRoot, .int .w64 8#64, .int .w64 1#64, .int .w64 wPtr,
            .int .w64 p, .int .w64 wPtr] := by
  dsimp only [RbNodeFieldsOwn]; v4_steps
  rw [hSel]
  refine Entails.trans ?_
    (treeRemove_fixupR_blackW_blk46_wp (pay := pay)
      (rest := .right wPtr true wD wL :: rest) (bh := bh)
      hEntries' hAllNe hCurCwf hCurBh hZCwf' hZBh' hRet
      (fun _ _ _ h => Bool.noConfusion h))
  rb_perm

private theorem treeRemove_fixupR_redW_blk31_cons_wp
    {endNode p wPtr wrPtr : BitVec 64} {pD wD wrD : α}
    {cur wL wrl wrr : RbPtrTree α} {s2 : RbPtrStep α} {rest2 : List (RbPtrStep α)}
    {remEntries : List (BitVec 64 × α)} {bh : Nat} {R : SepProp}
    (hEntries' : (rbPlugZipper
      (.right p false pD (.node wrPtr true wrD wrl wrr) :: .right wPtr true wD wL :: s2 :: rest2)
      cur).toEntries = remEntries)
    (hAllNe : ∀ e ∈ remEntries, e.1 ≠ endNode)
    (hCurCwf : cur.ColorWf) (hCurBh : cur.blackHeight? = some bh)
    (hZCwf' : RbZipperColorWf
      (.right p false pD (.node wrPtr true wrD wrl wrr) :: .right wPtr true wD wL :: s2 :: rest2))
    (hZBh' : RbZipperBh
      (.right p false pD (.node wrPtr true wrD wrl wrr) :: .right wPtr true wD wL :: s2 :: rest2)
      (bh + 1))
    (hRet : (RbRemTreePost pay endNode remEntries ∗ R) ⊢ post [])
    (hwrNe0 : wrPtr ≠ 0#64) :
    (ptsTo endNode .full
        (leBytes64 (rbZipperRootPtr cur.rootPtr
          (.right p true pD (.node wPtr false wD wL (.node wrPtr true wrD wrl wrr)) :: s2 :: rest2))) ∗
      ((RbNodeFieldsOwn pay p wPtr cur.rootPtr (rbZipperPar endNode (s2 :: rest2)) true pD ∗
          (RbNodeFieldsOwn pay wPtr wL.rootPtr wrPtr p false wD ∗
            RbPtrTreeOwn pay wPtr wL ∗
            (RbNodeFieldsOwn pay wrPtr wrl.rootPtr wrr.rootPtr wPtr true wrD ∗
              RbPtrTreeOwn pay wrPtr wrl ∗ RbPtrTreeOwn pay wrPtr wrr))) ∗
        RbPtrZipperOwn pay endNode p (s2 :: rest2)) ∗
      RbPtrTreeOwn pay p cur ∗ R) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg treeRemove_l2 ab post tailPost onExit
        31 [.int .w64 (rbZipperRootPtr cur.rootPtr
              (.right p true pD (.node wPtr false wD wL (.node wrPtr true wrD wrl wrr)) :: s2 :: rest2)),
            .int .w64 8#64, .int .w64 1#64, .int .w64 wPtr, .int .w64 p, .int .w64 wPtr] := by
  have hBlk45 := fun (oldRoot : BitVec 64)
      (hSel : (if oldRoot == p then wPtr else oldRoot) = rbZipperRootPtr wPtr (s2 :: rest2)) =>
    treeRemove_blk45_wp (pay := pay) (envCtx := envCtx) (cfg := cfg) (ab := ab)
      (onExit := onExit) (post := post) (tailPost := tailPost)
      hEntries' hAllNe hCurCwf hCurBh hZCwf' hZBh' hRet hSel
  refine entails_ne_zipper_root (pay := pay) (p := p) (lPtr := wPtr) (rPtr := cur.rootPtr)
    (parPtr := rbZipperPar endNode (s2 :: rest2)) (isBlack := true) (a := pD)
    (endNode := endNode) (holePtr := p) (s2 := s2) (rest2 := rest2)
    (by sep_perm) fun _ hpNeRoot => ?_
  have hRootEq : rbZipperRootPtr cur.rootPtr
      (.right p true pD (.node wPtr false wD wL (.node wrPtr true wrD wrl wrr)) :: s2 :: rest2) =
      rbZipperRootPtr wPtr (s2 :: rest2) := rfl
  have hpNe' : (rbZipperRootPtr wPtr (s2 :: rest2) == p) = false :=
    beq_false_of_ne (Ne.symm (by simpa [rbZipperRootPtr] using hpNeRoot))
  have hSel : (if rbZipperRootPtr wPtr (s2 :: rest2) == p then wPtr
      else rbZipperRootPtr wPtr (s2 :: rest2)) = rbZipperRootPtr wPtr (s2 :: rest2) := by
    simp [hpNe']
  rw [hRootEq]
  dsimp only [RbNodeFieldsOwn]
  v4_steps; rw [ite_eq_right (evalCmpPred_eq64_false hwrNe0)]; v4_steps
  cases s2 with
  | left gp gpB gpD gpR =>
      dsimp only [RbPtrZipperOwn, RbPtrStepOwn, RbPtrStep.nodePtr, RbNodeFieldsOwn,
        rbZipperPar]
      v4_steps; rw [ite_eq_left (evalCmpPred_eq64_true p)]; v4_steps
      refine Entails.trans ?_ (hBlk45 (rbZipperRootPtr wPtr (.left gp gpB gpD gpR :: rest2)) hSel)
      dsimp only [RbPtrZipperOwn, RbPtrStepOwn, RbPtrStep.nodePtr, RbNodeFieldsOwn,
        rbZipperPar]; sep_perm
  | right gp gpB gpD gpL =>
      rw [RbPtrZipperOwn]
      dsimp only [RbPtrStepOwn, RbPtrStep.nodePtr, rbZipperPar]
      refine entails_ne_tree_root_of_ptsTo (pay := pay) (n := p) (w := wrPtr)
        (tPar := gp) (a := pD) (t := gpL) (by sep_perm) fun hpNeGpL => ?_
      dsimp only [RbNodeFieldsOwn]
      v4_steps; rw [ite_eq_right (evalCmpPred_eq64_false hpNeGpL)]; v4_steps
      refine Entails.trans ?_ (hBlk45 (rbZipperRootPtr wPtr (.right gp gpB gpD gpL :: rest2)) hSel)
      rw [RbPtrZipperOwn]
      dsimp only [RbPtrStepOwn, RbPtrStep.nodePtr, RbNodeFieldsOwn, rbZipperPar]; sep_perm

/-- Case 1R (blocks 31..34, 44, 45): RED left sibling `w`. Right-rotates `p` and jumps to block 46
    with `pB' = false` (discharging `hStepUp` vacuously). -/
private theorem treeRemove_fixupR_redW_blk31_wp
    {endNode p wPtr : BitVec 64} {pB : Bool} {pD wD : α}
    {cur wL wR : RbPtrTree α} {rest : List (RbPtrStep α)}
    {remEntries : List (BitVec 64 × α)} {bh : Nat} {R : SepProp}
    (hEntries : (rbPlugZipper (.right p pB pD (.node wPtr false wD wL wR) :: rest) cur).toEntries =
      remEntries)
    (hAllNe : ∀ e ∈ remEntries, e.1 ≠ endNode)
    (hCurCwf : cur.ColorWf) (hCurBh : cur.blackHeight? = some bh)
    (hZCwf : RbZipperColorWf (.right p pB pD (.node wPtr false wD wL wR) :: rest))
    (hZBh : RbZipperBh (.right p pB pD (.node wPtr false wD wL wR) :: rest) (bh + 1))
    (hRet : (RbRemTreePost pay endNode remEntries ∗ R) ⊢ post []) :
    (ptsTo endNode .full
        (leBytes64 (rbZipperRootPtr cur.rootPtr (.right p pB pD (.node wPtr false wD wL wR) :: rest))) ∗
      RbPtrZipperOwn pay endNode cur.rootPtr (.right p pB pD (.node wPtr false wD wL wR) :: rest) ∗
      RbPtrTreeOwn pay p cur ∗ R) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg treeRemove_l2 ab post tailPost onExit
        31 [.int .w64 (rbZipperRootPtr cur.rootPtr (.right p pB pD (.node wPtr false wD wL wR) :: rest)),
            .int .w64 8#64, .int .w64 1#64, .int .w64 wPtr, .int .w64 p, .int .w64 wPtr] := by
  have hpB : pB = true := rbZipperColorWf_parent_black_of_red_sib rfl rfl hZCwf rfl
  subst hpB
  have ⟨hwRed, hwLCwf, hwRCwf⟩ := rbZipperColorWf_head_sib hZCwf
  have ⟨_, hwRBlack⟩ := hwRed rfl
  obtain ⟨wbc, hwLBh, hwRBh, hwbcEq⟩ := rbPtrTree_blackHeight?_node_inv hZBh.1
  have hwbc : wbc = bh + 1 := by simp only [Bool.false_eq_true, ite_false, Nat.add_zero] at hwbcEq; omega
  rw [hwbc] at hwLBh hwRBh
  have hwRNe : wR ≠ .empty := rbPtrTree_ne_empty_of_bh_succ hwRBh
  cases wR with
  | empty => exact absurd rfl hwRNe
  | node wrPtr wrB wrD wrl wrr =>
      dsimp only [RbPtrTree.isBlackRoot] at hwRBlack
      subst hwRBlack
      let z' : List (RbPtrStep α) :=
        .right p false pD (.node wrPtr true wrD wrl wrr) :: .right wPtr true wD wL :: rest
      have hEntries' : (rbPlugZipper z' cur).toEntries = remEntries := by
        rw [← hEntries]; dsimp only [z', rbPlugZipper]
        apply rbPlugZipper_toEntries_congr; simp [RbPtrStep.plug, RbPtrTree.toEntries, List.append_assoc]
      have hZCwf' : RbZipperColorWf z' := by
        dsimp only [z', RbZipperColorWf, RbPtrStep.sib, RbPtrStep.isBlack, RbPtrTree.isBlackRoot]
        refine ⟨hwRCwf, fun _ => ⟨rfl, rfl⟩, ?_⟩
        cases rest with
        | nil => exact ⟨rfl, hwLCwf⟩
        | cons _ _ => exact ⟨hwLCwf, fun h => Bool.noConfusion h, rbZipperColorWf_tail hZCwf⟩
      have hZBh' : RbZipperBh z' (bh + 1) := ⟨hwRBh, hwLBh, hZBh.2⟩
      have hBlk45 := fun (oldRoot : BitVec 64)
          (hSel : (if oldRoot == p then wPtr else oldRoot) = rbZipperRootPtr wPtr rest) =>
        treeRemove_blk45_wp (pay := pay) (envCtx := envCtx) (cfg := cfg) (ab := ab)
          (onExit := onExit) (post := post) (tailPost := tailPost)
          hEntries' hAllNe hCurCwf hCurBh hZCwf' hZBh' hRet hSel
      rw [RbPtrZipperOwn]
      dsimp only [RbPtrStepOwn, RbPtrStep.nodePtr, RbPtrTreeOwn, RbPtrTree.rootPtr]
      refine entails_ne_zero_of_fields (pay := pay) (n := wrPtr) (lPtr := wrl.rootPtr)
        (rPtr := wrr.rootPtr) (parPtr := wPtr) (isBlack := true) (a := wrD) (by sep_perm)
        fun hwrNe0 => ?_
      cases rest with
      | nil =>
          dsimp only [RbPtrZipperOwn, RbNodeFieldsOwn, rbZipperRootPtr, rbZipperPar,
            RbPtrStep.nodePtr]
          v4_steps; rw [ite_eq_right (evalCmpPred_eq64_false hwrNe0)]
          v4_steps; v4_steps; rw [ite_eq_left (evalCmpPred_eq64_true p)]; v4_steps
          refine Entails.trans ?_ (hBlk45 p (by simp [rbZipperRootPtr])); rb_perm
      | cons s2 rest2 =>
          exact treeRemove_fixupR_redW_blk31_cons_wp
            hEntries' hAllNe hCurCwf hCurBh hZCwf' hZBh' hRet hwrNe0

/-! ## 5. Single Iteration of Block 24 & Exported Loop Theorems -/

/-- One iteration of block 24 (`+0xf0`), parameterized by a continuation `hUp` invoked only when
    Case 2L/2R propagates the double-black deficit up into `rest = s2 :: rest2`. -/
private theorem treeRemove_fixup_blk24_step
    {endNode : BitVec 64} {remEntries : List (BitVec 64 × α)} {R : SepProp}
    (rest : List (RbPtrStep α)) (s : RbPtrStep α) (cur : RbPtrTree α) (bh : Nat)
    (hEntries : (rbPlugZipper (s :: rest) cur).toEntries = remEntries)
    (hAllNe : ∀ e ∈ remEntries, e.1 ≠ endNode)
    (hCurCwf : cur.ColorWf) (hCurBh : cur.blackHeight? = some bh)
    (hZCwf : RbZipperColorWf (s :: rest))
    (hZBh : RbZipperBh (s :: rest) (bh + 1))
    (hRet : (RbRemTreePost pay endNode remEntries ∗ R) ⊢ post [])
    (hUp : ∀ (s2 : RbPtrStep α) (rest2 : List (RbPtrStep α)) (cur' : RbPtrTree α),
      rest = s2 :: rest2 →
      (rbPlugZipper (s2 :: rest2) cur').toEntries = remEntries →
      cur'.isBlackRoot = true →
      cur'.ColorWf → cur'.blackHeight? = some (bh + 1) →
      RbZipperColorWf (s2 :: rest2) → RbZipperBh (s2 :: rest2) ((bh + 1) + 1) →
      (ptsTo endNode .full (leBytes64 (rbZipperRootPtr cur'.rootPtr (s2 :: rest2))) ∗
        RbPtrZipperOwn pay endNode cur'.rootPtr (s2 :: rest2) ∗
        RbPtrTreeOwn pay s2.nodePtr cur' ∗ R) ⊢
        wpBlockTerm arm64V4Arch .erased envCtx cfg treeRemove_l2 ab post tailPost onExit
          24 [.int .w64 (rbZipperRootPtr cur'.rootPtr (s2 :: rest2)),
              .int .w64 8#64, .int .w64 1#64, .int .w64 s2.sib.rootPtr]) :
    (ptsTo endNode .full (leBytes64 (rbZipperRootPtr cur.rootPtr (s :: rest))) ∗
      RbPtrZipperOwn pay endNode cur.rootPtr (s :: rest) ∗
      RbPtrTreeOwn pay s.nodePtr cur ∗ R) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg treeRemove_l2 ab post tailPost onExit
        24 [.int .w64 (rbZipperRootPtr cur.rootPtr (s :: rest)),
            .int .w64 8#64, .int .w64 1#64, .int .w64 s.sib.rootPtr] := by
  have hwNe : s.sib ≠ .empty := rbPtrTree_ne_empty_of_bh_succ hZBh.1
  cases s with
  | left p pB pD w =>
      cases w with
      | empty => exact absurd rfl hwNe
      | node wPtr wB wD wL wR =>
          rw [RbPtrZipperOwn]
          dsimp only [RbPtrStepOwn, RbPtrStep.nodePtr, RbPtrStep.sib, RbPtrTreeOwn,
            RbPtrTree.rootPtr]
          refine entails_ne_tree_root (pay := pay) (n := wPtr) (lPtr := wL.rootPtr)
            (rPtr := wR.rootPtr) (parPtr := p) (isBlack := wB) (a := wD)
            (tPar := p) (t := cur) (by sep_perm) fun hwNeCur => ?_
          dsimp only [RbNodeFieldsOwn]
          v4_steps
          dsimp only [RbPtrTree.rootPtr] at hwNeCur
          rw [ite_eq_right (evalCmpPred_eq64_false hwNeCur)]
          v4_steps
          cases wB with
          | true =>
              v4_if_true
              refine Entails.trans ?_
                (treeRemove_fixupL_blackW_blk37_wp (pay := pay) (rest := rest) (bh := bh)
                  hEntries hAllNe hCurCwf hCurBh hZCwf hZBh hRet ?_)
              · rw [RbPtrZipperOwn]
                dsimp only [RbPtrStepOwn, RbPtrStep.nodePtr, RbPtrTreeOwn, RbNodeFieldsOwn,
                  RbPtrTree.rootPtr]; sep_perm
              · intro s2 rest2 hRest hpB hLB hRB
                subst hRest; subst hpB
                have ⟨hwRedCwf, hwRedBh⟩ :=
                  rbBlackSib_red_recolor (rbZipperColorWf_head_sib hZCwf) hZBh.1 hLB hRB
                let cur' : RbPtrTree α := .node p true pD cur (.node wPtr false wD wL wR)
                have hEntries' : (rbPlugZipper (s2 :: rest2) cur').toEntries = remEntries := by
                  rw [← hEntries]; apply rbPlugZipper_toEntries_congr; simp [cur', RbPtrStep.plug]
                exact treeRemove_stepUp_blk23_wp (pay := pay)
                  (hUp s2 rest2 cur' rfl hEntries' rfl
                    ⟨fun h => Bool.noConfusion h, hCurCwf, hwRedCwf⟩
                    (RbPtrTree.blackHeight?_node_of_eq true hCurBh hwRedBh)
                    (rbZipperColorWf_tail hZCwf) hZBh.2)
          | false =>
              v4_if_false
              refine Entails.trans ?_
                (treeRemove_fixupL_redW_blk26_wp (pay := pay) (rest := rest) (bh := bh)
                  hEntries hAllNe hCurCwf hCurBh hZCwf hZBh hRet)
              rw [RbPtrZipperOwn]
              dsimp only [RbPtrStepOwn, RbPtrStep.nodePtr, RbPtrTreeOwn, RbNodeFieldsOwn,
                RbPtrTree.rootPtr]; sep_perm
  | right p pB pD w =>
      cases w with
      | empty => exact absurd rfl hwNe
      | node wPtr wB wD wL wR =>
          rw [RbPtrZipperOwn]
          dsimp only [RbPtrStepOwn, RbPtrStep.nodePtr, RbPtrStep.sib, RbPtrTreeOwn,
            RbNodeFieldsOwn, RbPtrTree.rootPtr]
          v4_steps
          rw [ite_eq_left (evalCmpPred_eq64_true wPtr)]
          v4_steps
          cases wB with
          | true =>
              v4_if_true
              refine Entails.trans ?_
                (treeRemove_fixupR_blackW_blk46_wp (pay := pay) (rest := rest) (bh := bh)
                  hEntries hAllNe hCurCwf hCurBh hZCwf hZBh hRet ?_)
              · rw [RbPtrZipperOwn]
                dsimp only [RbPtrStepOwn, RbPtrStep.nodePtr, RbPtrTreeOwn, RbNodeFieldsOwn,
                  RbPtrTree.rootPtr]; sep_perm
              · intro s2 rest2 hRest hpB hLB hRB
                subst hRest; subst hpB
                have ⟨hwRedCwf, hwRedBh⟩ :=
                  rbBlackSib_red_recolor (rbZipperColorWf_head_sib hZCwf) hZBh.1 hLB hRB
                let cur' : RbPtrTree α := .node p true pD (.node wPtr false wD wL wR) cur
                have hEntries' : (rbPlugZipper (s2 :: rest2) cur').toEntries = remEntries := by
                  rw [← hEntries]; apply rbPlugZipper_toEntries_congr; simp [cur', RbPtrStep.plug]
                exact treeRemove_stepUp_blk23_wp (pay := pay)
                  (hUp s2 rest2 cur' rfl hEntries' rfl
                    ⟨fun h => Bool.noConfusion h, hwRedCwf, hCurCwf⟩
                    (RbPtrTree.blackHeight?_node_of_eq true hwRedBh hCurBh)
                    (rbZipperColorWf_tail hZCwf) hZBh.2)
          | false =>
              v4_if_false
              refine Entails.trans ?_
                (treeRemove_fixupR_redW_blk31_wp (pay := pay) (rest := rest) (bh := bh)
                  hEntries hAllNe hCurCwf hCurBh hZCwf hZBh hRet)
              rw [RbPtrZipperOwn]
              dsimp only [RbPtrStepOwn, RbPtrStep.nodePtr, RbPtrTreeOwn, RbNodeFieldsOwn,
                RbPtrTree.rootPtr]; sep_perm

end FixupHelpers

public section

/-- Block 24 (`+0xf0`) double-black upward fixup loop invariant of `treeRemove_l2`, proved by
    structural induction on the upward zipper tail `rest`. -/
theorem treeRemove_fixup_blk24_wp {α : Type} {pay : BitVec 64 → α → SepProp}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {post tailPost : List Val → SepProp}
    {endNode : BitVec 64} {remEntries : List (BitVec 64 × α)} {R : SepProp}
    (rest : List (Pure.RbPtrStep α)) (s : Pure.RbPtrStep α) (cur : Pure.RbPtrTree α) (bh : Nat)
    (hEntries : (Pure.rbPlugZipper (s :: rest) cur).toEntries = remEntries)
    (hAllNe : ∀ e ∈ remEntries, e.1 ≠ endNode)
    (hCurBlack : cur.isBlackRoot = true)
    (hCurCwf : cur.ColorWf) (hCurBh : cur.blackHeight? = some bh)
    (hZCwf : Pure.RbZipperColorWf (s :: rest))
    (hZBh : Pure.RbZipperBh (s :: rest) (bh + 1))
    (hRet : (RbRemTreePost pay endNode remEntries ∗ R) ⊢ post []) :
    (ptsTo endNode .full (Arm64.leBytes64 (Pure.rbZipperRootPtr cur.rootPtr (s :: rest))) ∗
      RbPtrZipperOwn pay endNode cur.rootPtr (s :: rest) ∗
      RbPtrTreeOwn pay s.nodePtr cur ∗ R) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg treeRemove_l2 ab post tailPost onExit
        24 [.int .w64 (Pure.rbZipperRootPtr cur.rootPtr (s :: rest)),
            .int .w64 8#64, .int .w64 1#64, .int .w64 s.sib.rootPtr] := by
  induction rest generalizing s cur bh with
  | nil =>
      exact treeRemove_fixup_blk24_step [] s cur bh hEntries hAllNe hCurCwf hCurBh hZCwf hZBh hRet
        (fun _ _ _ h => nomatch h)
  | cons s2 rest2 ih =>
      refine treeRemove_fixup_blk24_step (s2 :: rest2) s cur bh hEntries hAllNe hCurCwf hCurBh
        hZCwf hZBh hRet fun s2' rest2' cur' hCons hEntries' hCur'Black hCur'Cwf hCur'Bh hZCwf' hZBh' => ?_
      injection hCons with hs2 hrest2
      subst hs2; subst hrest2
      exact ih s2 cur' (bh + 1) hEntries' hCur'Black hCur'Cwf hCur'Bh hZCwf' hZBh'

/-- Block 22 (`+0xd0`) entry wrapper for the Phase 2 double-black fixup loop: loads loop constants
    `1#64` and `8#64` and branches to block 24 (`treeRemove_fixup_blk24_wp`). -/
theorem treeRemove_fixup_blk22_wp {α : Type} {pay : BitVec 64 → α → SepProp}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {post tailPost : List Val → SepProp}
    {endNode : BitVec 64} {remEntries : List (BitVec 64 × α)} {R : SepProp}
    (rest : List (Pure.RbPtrStep α)) (s : Pure.RbPtrStep α) (cur : Pure.RbPtrTree α) (bh : Nat)
    (hEntries : (Pure.rbPlugZipper (s :: rest) cur).toEntries = remEntries)
    (hAllNe : ∀ e ∈ remEntries, e.1 ≠ endNode)
    (hCurBlack : cur.isBlackRoot = true)
    (hCurCwf : cur.ColorWf) (hCurBh : cur.blackHeight? = some bh)
    (hZCwf : Pure.RbZipperColorWf (s :: rest))
    (hZBh : Pure.RbZipperBh (s :: rest) (bh + 1))
    (hRet : (RbRemTreePost pay endNode remEntries ∗ R) ⊢ post []) :
    (ptsTo endNode .full (Arm64.leBytes64 (Pure.rbZipperRootPtr cur.rootPtr (s :: rest))) ∗
      RbPtrZipperOwn pay endNode cur.rootPtr (s :: rest) ∗
      RbPtrTreeOwn pay s.nodePtr cur ∗ R) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg treeRemove_l2 ab post tailPost onExit
        22 [.int .w64 (Pure.rbZipperRootPtr cur.rootPtr (s :: rest)),
            .int .w64 s.sib.rootPtr] := by
  v4_steps
  rw [zext32_8, zext32_1]
  exact treeRemove_fixup_blk24_wp rest s cur bh hEntries hAllNe hCurBlack hCurCwf hCurBh
    hZCwf hZBh hRet

end

end VerifiedLibraries.Libcxx
