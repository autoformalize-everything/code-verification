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

/-!
# ProofLib V4 Terminal Rotation Epilogues for `std::__1::__tree_remove` (`blocks 55..85`)

Verifies the acyclic Phase 2 Case 3 / Case 4 rotation epilogues (blocks `55..85`) of
`treeRemove_l2` (`VerifiedLibraries.Libcxx.Generated.TreeRemoveDecomp`) over arbitrary node payload
predicates `pay : BitVec 64 → α → SepProp` and arbitrary framed resources `R`:
- `treeRemove_case4L_blk72_wp` (blocks `72..77`): Case 4L left-rotation of `p`
- `treeRemove_case4R_blk80_wp` (blocks `80..85`): Case 4R right-rotation of `p`
- `treeRemove_case34L_blk56_wp` (blocks `56..61, 71..77`): Case 3L/4L dispatch with non-empty right nephew
- `treeRemove_case34L_blk55_wp` (blocks `55..61, 71..77`): Case 3L/4L dispatch with RED left nephew
- `treeRemove_case34R_blk69_wp` (blocks `69, 80..85`): Case 4R direct bridge
- `treeRemove_case34R_blk62_wp` (blocks `62..67, 69, 78..85`): Case 3R/4R dispatch with RED right nephew
-/

set_option autoImplicit false

namespace VerifiedLibraries.Libcxx

open Arm64 Arm64.Process AtomSep
open ProofLib.V4 ProofLib.V4.L1 ProofLib.V4.Tactics ProofLib.Arm64.V4
open VerifiedLibraries.Libcxx.Generated.TreeRemoveDecomp
open VerifiedLibraries.Libcxx.Pure

/-! ## 1. Local Stepping Macros & Pure Invariant Helpers -/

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

local macro "unfold_rb" : tactic => `(tactic|
  dsimp only [RbPtrZipperOwn, RbPtrStepOwn, RbPtrTreeOwn, RbPtrStep.nodePtr, RbPtrTree.rootPtr])

private theorem eval_cmp_eq_self (x : BitVec 64) : (x == x) = true := by simp

private theorem eval_cmp_eq_false_of_ne {x y : BitVec 64} (h : x ≠ y) :
    (x == y) = false := by simp [h]

private theorem entails_ite_true {P A B : SepProp} {c : Prop} [Decidable c]
    (hc : c) (h : P ⊢ A) : P ⊢ (if c then A else B) := by
  rw [ite_eq_left hc]; exact h

private theorem entails_ite_false {P A B : SepProp} {c : Prop} [Decidable c]
    (hc : ¬ c) (h : P ⊢ B) : P ⊢ (if c then A else B) := by
  rw [ite_eq_right hc]; exact h

section LocalHelpers

variable {α : Type} {pay : BitVec 64 → α → SepProp}
  {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
  {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}

/-- Extract `p ≠ t.rootPtr` from a node header disjoint from a subtree `t`. -/
private theorem entails_ne_tree_root {p lPtr rPtr parPtr : BitVec 64} {isBlack : Bool} {a : α}
    {tPar : BitVec 64} {t : RbPtrTree α} {R Q : SepProp}
    (hk : p ≠ t.rootPtr →
      (RbNodeFieldsOwn pay p lPtr rPtr parPtr isBlack a ∗ RbPtrTreeOwn pay tPar t ∗ R) ⊢ Q) :
    (RbNodeFieldsOwn pay p lPtr rPtr parPtr isBlack a ∗ RbPtrTreeOwn pay tPar t ∗ R) ⊢ Q := by
  cases t with
  | empty => exact rbNodeFieldsOwn_addrWf fun hwf => hk hwf.1
  | node n b d l r =>
    refine entails_ne_node_root (pay := pay) (p := p) (par := tPar) (w := lPtr)
      (n := n) (b := b) (a := d) (l := l) (r := r) ?_ hk
    refine Entails.trans (Q := (RbNodeFieldsOwn pay p lPtr rPtr parPtr isBlack a ∗
        RbPtrTreeOwn pay tPar (.node n b d l r)) ∗ R) (by sep_perm) ?_
    exact Entails.trans (sepConj_elim_left _ R) (sepConj_mono rbNodeFieldsOwn_ptsTo8 (Entails.refl _))

/-- Pack a plugged upward zipper into `RbRemTreePost pay endNode remEntries ∗ R`. -/
private theorem rbRemTreePost_of_zipper {endNode : BitVec 64} {remEntries : List (BitVec 64 × α)}
    {rest : List (RbPtrStep α)} {sub : RbPtrTree α} {bh : Nat} {R : SepProp}
    (hEntries : (rbPlugZipper rest sub).toEntries = remEntries)
    (hAllNe : ∀ e ∈ remEntries, e.1 ≠ endNode)
    (hcwf : sub.ColorWf) (hbh : sub.blackHeight? = some bh)
    (hz_cwf : RbZipperColorWf rest) (hz_bh : RbZipperBh rest bh)
    (hcompat : RbZipperCompat rest sub.isBlackRoot) :
    (ptsTo endNode .full (leBytes64 (rbZipperRootPtr sub.rootPtr rest)) ∗
      RbPtrZipperOwn pay endNode sub.rootPtr rest ∗
      RbPtrTreeOwn pay (rbZipperPar endNode rest) sub ∗ R) ⊢
      (RbRemTreePost pay endNode remEntries ∗ R) := by
  let newTree := rbPlugZipper rest sub
  have hRoot : newTree.rootPtr = rbZipperRootPtr sub.rootPtr rest := rbPlugZipper_rootPtr rest sub
  have hOwn : RbPtrTreeOwn pay endNode newTree =
      (RbPtrZipperOwn pay endNode sub.rootPtr rest ∗
        RbPtrTreeOwn pay (rbZipperPar endNode rest) sub) :=
    rbPtrZipperOwn_plug_eq pay endNode rest sub
  refine Entails.trans (Q := (ptsTo endNode .full (leBytes64 newTree.rootPtr) ∗
      RbPtrTreeOwn pay endNode newTree) ∗ R) (by rw [hRoot, hOwn]; sep_perm) ?_
  refine sepConj_mono_left R (Entails.trans ?_ (sepExists_intro _ newTree))
  exact pure_sepConj_intro_left
    ⟨hEntries, rbPlugZipper_rbInv hcwf hbh hz_cwf hz_bh hcompat,
      RbPtrTree.allPtrsNe_of_subset hEntries hAllNe⟩ (Entails.refl _)

/-- Bundled pure fixup-loop invariants at a zipper focus `zctx` with double-black child `cur`. -/
private abbrev FixupInv {α : Type} (endNode : BitVec 64) (remEntries : List (BitVec 64 × α))
    (zctx : List (RbPtrStep α)) (cur : RbPtrTree α) (bh : Nat) : Prop :=
  (rbPlugZipper zctx cur).toEntries = remEntries ∧
  (∀ e ∈ remEntries, e.1 ≠ endNode) ∧
  cur.ColorWf ∧ cur.blackHeight? = some bh ∧
  RbZipperColorWf zctx ∧ RbZipperBh zctx (bh + 1)

private theorem fixupInv_nonvacuous :
    ∃ (endNode : BitVec 64) (remEntries : List (BitVec 64 × Unit))
      (zctx : List (RbPtrStep Unit)) (cur : RbPtrTree Unit) (bh : Nat),
      FixupInv endNode remEntries zctx cur bh := by
  let zctx : List (RbPtrStep Unit) :=
    [.left 0x100#64 true () (.node 0x200#64 true () .empty .empty)]
  refine ⟨0x80#64, [(0x100#64, ()), (0x200#64, ())], zctx, .empty, 0,
    rfl, ?_, trivial, rfl, ⟨rfl, fun h => absurd h (by decide), trivial, trivial⟩, rfl, trivial⟩
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl <;> decide

private theorem case4L_post_inv {endNode p wPtr rPtr : BitVec 64} {pB : Bool} {pD wD rD : α}
    {cur wL rl rr : RbPtrTree α} {rest : List (RbPtrStep α)}
    {remEntries : List (BitVec 64 × α)} {bh : Nat}
    (hInv : FixupInv endNode remEntries
      (.left p pB pD (.node wPtr true wD wL (.node rPtr false rD rl rr)) :: rest) cur bh) :
    let newSub : RbPtrTree α :=
      .node wPtr pB wD (.node p true pD cur wL) (.node rPtr true rD rl rr)
    (rbPlugZipper rest newSub).toEntries = remEntries ∧ newSub.ColorWf ∧
    newSub.blackHeight? = some ((bh + 1) + if pB then 1 else 0) ∧
    RbZipperColorWf rest ∧ RbZipperBh rest ((bh + 1) + if pB then 1 else 0) ∧
    RbZipperCompat rest newSub.isBlackRoot := by
  obtain ⟨hEntries, _, hCurCwf, hCurBh, hZCwf, hwBh, hRestBh⟩ := hInv
  have ⟨hwLCwf, _, hrlCwf, hrrCwf⟩ := (rbZipperColorWf_head_sib hZCwf).2
  obtain ⟨bc, hwLBh, hrBh, hsum1⟩ := rbPtrTree_blackHeight?_node_inv hwBh
  have hbc : bc = bh := by simp at hsum1; omega
  subst bc
  obtain ⟨bc2, hrlBh, hrrBh, hsum2⟩ := rbPtrTree_blackHeight?_node_inv hrBh
  have hbc2 : bc2 = bh := by simp at hsum2; omega
  subst bc2
  refine ⟨?_,
    ⟨fun _ => ⟨rfl, rfl⟩, ⟨fun h => absurd h (by decide), hCurCwf, hwLCwf⟩,
      ⟨fun h => absurd h (by decide), hrlCwf, hrrCwf⟩⟩,
    RbPtrTree.blackHeight?_node_of_eq pB
      (RbPtrTree.blackHeight?_node_of_eq true hCurBh hwLBh)
      (RbPtrTree.blackHeight?_node_of_eq true hrlBh hrrBh),
    rbZipperColorWf_tail hZCwf, hRestBh, rbZipperCompat_of_cons hZCwf⟩
  rw [← hEntries]; dsimp only [rbPlugZipper, RbPtrStep.plug]
  exact rbPlugZipper_toEntries_congr rest (by simp [List.append_assoc])

private theorem case4R_post_inv {endNode p wPtr lPtr : BitVec 64} {pB : Bool} {pD wD lD : α}
    {cur ll lr wR : RbPtrTree α} {rest : List (RbPtrStep α)}
    {remEntries : List (BitVec 64 × α)} {bh : Nat}
    (hInv : FixupInv endNode remEntries
      (.right p pB pD (.node wPtr true wD (.node lPtr false lD ll lr) wR) :: rest) cur bh) :
    let newSub : RbPtrTree α :=
      .node wPtr pB wD (.node lPtr true lD ll lr) (.node p true pD wR cur)
    (rbPlugZipper rest newSub).toEntries = remEntries ∧ newSub.ColorWf ∧
    newSub.blackHeight? = some ((bh + 1) + if pB then 1 else 0) ∧
    RbZipperColorWf rest ∧ RbZipperBh rest ((bh + 1) + if pB then 1 else 0) ∧
    RbZipperCompat rest newSub.isBlackRoot := by
  obtain ⟨hEntries, _, hCurCwf, hCurBh, hZCwf, hwBh, hRestBh⟩ := hInv
  have ⟨⟨_, hllCwf, hlrCwf⟩, hwRCwf⟩ := (rbZipperColorWf_head_sib hZCwf).2
  obtain ⟨bc, hlBh, hwRBh, hsum1⟩ := rbPtrTree_blackHeight?_node_inv hwBh
  have hbc : bc = bh := by simp at hsum1; omega
  subst bc
  obtain ⟨bc2, hllBh, hlrBh, hsum2⟩ := rbPtrTree_blackHeight?_node_inv hlBh
  have hbc2 : bc2 = bh := by simp at hsum2; omega
  subst bc2
  refine ⟨?_,
    ⟨fun _ => ⟨rfl, rfl⟩, ⟨fun h => absurd h (by decide), hllCwf, hlrCwf⟩,
      ⟨fun h => absurd h (by decide), hwRCwf, hCurCwf⟩⟩,
    RbPtrTree.blackHeight?_node_of_eq pB
      (RbPtrTree.blackHeight?_node_of_eq true hllBh hlrBh)
      (RbPtrTree.blackHeight?_node_of_eq true hwRBh hCurBh),
    rbZipperColorWf_tail hZCwf, hRestBh, rbZipperCompat_of_cons hZCwf⟩
  rw [← hEntries]; dsimp only [rbPlugZipper, RbPtrStep.plug]
  exact rbPlugZipper_toEntries_congr rest (by simp [List.append_assoc])

private theorem case3L_zipper_inv {endNode p wPtr lPtr : BitVec 64} {pB : Bool} {pD wD lD : α}
    {ll lr wR cur : RbPtrTree α} {rest : List (RbPtrStep α)}
    {remEntries : List (BitVec 64 × α)} {bh : Nat}
    (hwRBlack : wR.isBlackRoot = true)
    (hInv : FixupInv endNode remEntries
      (.left p pB pD (.node wPtr true wD (.node lPtr false lD ll lr) wR) :: rest) cur bh) :
    FixupInv endNode remEntries
      (.left p pB pD (.node lPtr true lD ll (.node wPtr false wD lr wR)) :: rest) cur bh := by
  obtain ⟨hEntries, hAllNe, hCurCwf, hCurBh, hZCwf, hwBh, hRestBh⟩ := hInv
  have ⟨⟨hlRed, hllCwf, hlrCwf⟩, hwRCwf⟩ := (rbZipperColorWf_head_sib hZCwf).2
  have hw'Cwf : (RbPtrTree.node lPtr true lD ll (.node wPtr false wD lr wR)).ColorWf :=
    ⟨fun h => absurd h (by decide), hllCwf, ⟨fun _ => ⟨(hlRed rfl).2, hwRBlack⟩, hlrCwf, hwRCwf⟩⟩
  have hZCwf' : RbZipperColorWf
      (.left p pB pD (.node lPtr true lD ll (.node wPtr false wD lr wR)) :: rest) := by
    cases rest with
    | nil => exact ⟨hZCwf.1, hw'Cwf⟩
    | cons _ _ => exact ⟨hw'Cwf, fun hp => ⟨rfl, (hZCwf.2.1 hp).2⟩, hZCwf.2.2⟩
  obtain ⟨bc, hlBh, hwRBh, hsum1⟩ := rbPtrTree_blackHeight?_node_inv hwBh
  have hbc : bc = bh := by simp at hsum1; omega
  subst bc
  obtain ⟨bc2, hllBh, hlrBh, hsum2⟩ := rbPtrTree_blackHeight?_node_inv hlBh
  have hbc2 : bc2 = bh := by simp at hsum2; omega
  subst bc2
  refine ⟨?_, hAllNe, hCurCwf, hCurBh, hZCwf',
    RbPtrTree.blackHeight?_node_of_eq true hllBh
      (by simpa using RbPtrTree.blackHeight?_node_of_eq false hlrBh hwRBh), hRestBh⟩
  rw [← hEntries]; dsimp only [rbPlugZipper, RbPtrStep.plug]
  exact rbPlugZipper_toEntries_congr rest (by simp [List.append_assoc])

private theorem case3R_zipper_inv {endNode p wPtr rPtr : BitVec 64} {pB : Bool} {pD wD rD : α}
    {wL rl rr cur : RbPtrTree α} {rest : List (RbPtrStep α)}
    {remEntries : List (BitVec 64 × α)} {bh : Nat}
    (hwLBlack : wL.isBlackRoot = true)
    (hInv : FixupInv endNode remEntries
      (.right p pB pD (.node wPtr true wD wL (.node rPtr false rD rl rr)) :: rest) cur bh) :
    FixupInv endNode remEntries
      (.right p pB pD (.node rPtr true rD (.node wPtr false wD wL rl) rr) :: rest) cur bh := by
  obtain ⟨hEntries, hAllNe, hCurCwf, hCurBh, hZCwf, hwBh, hRestBh⟩ := hInv
  have ⟨hwLCwf, hrRed, hrlCwf, hrrCwf⟩ := (rbZipperColorWf_head_sib hZCwf).2
  have hw'Cwf : (RbPtrTree.node rPtr true rD (.node wPtr false wD wL rl) rr).ColorWf :=
    ⟨fun h => absurd h (by decide), ⟨fun _ => ⟨hwLBlack, (hrRed rfl).1⟩, hwLCwf, hrlCwf⟩, hrrCwf⟩
  have hZCwf' : RbZipperColorWf
      (.right p pB pD (.node rPtr true rD (.node wPtr false wD wL rl) rr) :: rest) := by
    cases rest with
    | nil => exact ⟨hZCwf.1, hw'Cwf⟩
    | cons _ _ => exact ⟨hw'Cwf, fun hp => ⟨rfl, (hZCwf.2.1 hp).2⟩, hZCwf.2.2⟩
  obtain ⟨bc, hwLBh, hrBh, hsum1⟩ := rbPtrTree_blackHeight?_node_inv hwBh
  have hbc : bc = bh := by simp at hsum1; omega
  subst bc
  obtain ⟨bc2, hrlBh, hrrBh, hsum2⟩ := rbPtrTree_blackHeight?_node_inv hrBh
  have hbc2 : bc2 = bh := by simp at hsum2; omega
  subst bc2
  refine ⟨?_, hAllNe, hCurCwf, hCurBh, hZCwf',
    RbPtrTree.blackHeight?_node_of_eq true
      (by simpa using RbPtrTree.blackHeight?_node_of_eq false hwLBh hrlBh) hrrBh, hRestBh⟩
  rw [← hEntries]; dsimp only [rbPlugZipper, RbPtrStep.plug]
  exact rbPlugZipper_toEntries_congr rest (by simp [List.append_assoc])

end LocalHelpers

/-! ## 2. Parent-Relink Rotation Tails (`blocks 74..77` and `blocks 82..85`) -/

section RotTails

variable {α : Type} {pay : BitVec 64 → α → SepProp}
  {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
  {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
  {post tailPost : List Val → SepProp}

private theorem treeRemove_blk77_wp {p w pL pR pPar wL wR wPar : BitVec 64}
    {pB wB : Bool} {pD wD : α} {R : SepProp}
    (hDone : (RbNodeFieldsOwn pay w p wR wPar wB wD ∗
      RbNodeFieldsOwn pay p pL pR w pB pD ∗ R) ⊢ post []) :
    (RbNodeFieldsOwn pay w wL wR wPar wB wD ∗
      RbNodeFieldsOwn pay p pL pR pPar pB pD ∗ R) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg treeRemove_l2 ab post tailPost onExit
        77 [.int .w64 w, .int .w64 p] := by
  refine wpBlockTerm_step_eq (hBlk := rfl) ?_
  dsimp only [RbNodeFieldsOwn]
  wp_blk_steps
  exact Entails.trans (by dsimp only [RbNodeFieldsOwn]; sep_perm) hDone

private theorem treeRemove_blk74_wp {endNode p w pL pR wL wR wPar : BitVec 64}
    {pB wB : Bool} {pD wD : α} {rest : List (RbPtrStep α)} {R : SepProp}
    (hDone : (ptsTo endNode .full (leBytes64 (rbZipperRootPtr w rest)) ∗
      RbPtrZipperOwn pay endNode w rest ∗
      RbNodeFieldsOwn pay w p wR (rbZipperPar endNode rest) wB wD ∗
      RbNodeFieldsOwn pay p pL pR w pB pD ∗ R) ⊢ post []) :
    (ptsTo endNode .full (leBytes64 (rbZipperRootPtr p rest)) ∗
      RbPtrZipperOwn pay endNode p rest ∗
      RbNodeFieldsOwn pay p pL pR (rbZipperPar endNode rest) pB pD ∗
      RbNodeFieldsOwn pay w wL wR wPar wB wD ∗ R) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg treeRemove_l2 ab post tailPost onExit
        74 [.int .w64 w, .int .w64 p] := by
  have h77 := treeRemove_blk77_wp (envCtx := envCtx) (cfg := cfg) (ab := ab) (onExit := onExit)
    (post := post) (tailPost := tailPost) (pay := pay) (p := p) (w := w) (pL := pL) (pR := pR)
    (pPar := rbZipperPar endNode rest) (wL := wL) (wR := wR) (wPar := rbZipperPar endNode rest)
    (pB := pB) (wB := wB) (pD := pD) (wD := wD)
    (R := ptsTo endNode .full (leBytes64 (rbZipperRootPtr w rest)) ∗
      RbPtrZipperOwn pay endNode w rest ∗ R)
    (Entails.trans (by sep_perm) hDone)
  cases rest with
  | nil =>
    dsimp only [rbZipperRootPtr, rbZipperPar, RbPtrZipperOwn] at h77 ⊢
    refine wpBlockTerm_step_eq (hBlk := rfl) ?_
    dsimp only [RbNodeFieldsOwn]
    wp_blk_steps
    simp only [eval_cmp_eq_self, ↓reduceIte]
    refine wpBlockTerm_step_eq (hBlk := rfl) ?_
    wp_blk_steps
    refine Entails.trans ?_ h77
    dsimp only [RbNodeFieldsOwn]; sep_perm
  | cons s rest2 =>
    cases s with
    | left gp gb gd gr =>
      dsimp only [rbZipperRootPtr, rbZipperPar, RbPtrZipperOwn, RbPtrStepOwn, RbPtrStep.nodePtr] at h77 ⊢
      refine wpBlockTerm_step_eq (hBlk := rfl) ?_
      dsimp only [RbNodeFieldsOwn]
      wp_blk_steps
      simp only [eval_cmp_eq_self, ↓reduceIte]
      refine wpBlockTerm_step_eq (hBlk := rfl) ?_
      wp_blk_steps
      refine Entails.trans ?_ h77
      dsimp only [RbNodeFieldsOwn]; sep_perm
    | right gp gb gd gl =>
      dsimp only [rbZipperRootPtr, rbZipperPar, RbPtrZipperOwn, RbPtrStepOwn, RbPtrStep.nodePtr] at h77 ⊢
      refine Entails.trans (by sep_perm) (entails_ne_tree_root (pay := pay)
        (p := p) (lPtr := pL) (rPtr := pR) (parPtr := gp) (isBlack := pB) (a := pD)
        (t := gl) (tPar := gp) fun hNe => ?_)
      refine wpBlockTerm_step_eq (hBlk := rfl) ?_
      dsimp only [RbNodeFieldsOwn]
      wp_blk_steps
      simp only [eval_cmp_eq_false_of_ne hNe, Bool.false_eq_true, ↓reduceIte]
      refine wpBlockTerm_step_eq (hBlk := rfl) ?_
      wp_blk_steps
      refine Entails.trans ?_ h77
      dsimp only [RbNodeFieldsOwn]; sep_perm

private theorem treeRemove_blk85_wp {p w pL pR pPar wL wR wPar : BitVec 64}
    {pB wB : Bool} {pD wD : α} {R : SepProp}
    (hDone : (RbNodeFieldsOwn pay w wL p wPar wB wD ∗
      RbNodeFieldsOwn pay p pL pR w pB pD ∗ R) ⊢ post []) :
    (RbNodeFieldsOwn pay w wL wR wPar wB wD ∗
      RbNodeFieldsOwn pay p pL pR pPar pB pD ∗ R) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg treeRemove_l2 ab post tailPost onExit
        85 [.int .w64 w, .int .w64 p] := by
  refine wpBlockTerm_step_eq (hBlk := rfl) ?_
  dsimp only [RbNodeFieldsOwn]
  wp_blk_steps
  exact Entails.trans (by dsimp only [RbNodeFieldsOwn]; sep_perm) hDone

private theorem treeRemove_blk82_wp {endNode p w pL pR wL wR wPar : BitVec 64}
    {pB wB : Bool} {pD wD : α} {rest : List (RbPtrStep α)} {R : SepProp}
    (hDone : (ptsTo endNode .full (leBytes64 (rbZipperRootPtr w rest)) ∗
      RbPtrZipperOwn pay endNode w rest ∗
      RbNodeFieldsOwn pay w wL p (rbZipperPar endNode rest) wB wD ∗
      RbNodeFieldsOwn pay p pL pR w pB pD ∗ R) ⊢ post []) :
    (ptsTo endNode .full (leBytes64 (rbZipperRootPtr p rest)) ∗
      RbPtrZipperOwn pay endNode p rest ∗
      RbNodeFieldsOwn pay p pL pR (rbZipperPar endNode rest) pB pD ∗
      RbNodeFieldsOwn pay w wL wR wPar wB wD ∗ R) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg treeRemove_l2 ab post tailPost onExit
        82 [.int .w64 w, .int .w64 p] := by
  have h85 := treeRemove_blk85_wp (envCtx := envCtx) (cfg := cfg) (ab := ab) (onExit := onExit)
    (post := post) (tailPost := tailPost) (pay := pay) (p := p) (w := w) (pL := pL) (pR := pR)
    (pPar := rbZipperPar endNode rest) (wL := wL) (wR := wR) (wPar := rbZipperPar endNode rest)
    (pB := pB) (wB := wB) (pD := pD) (wD := wD)
    (R := ptsTo endNode .full (leBytes64 (rbZipperRootPtr w rest)) ∗
      RbPtrZipperOwn pay endNode w rest ∗ R)
    (Entails.trans (by sep_perm) hDone)
  cases rest with
  | nil =>
    dsimp only [rbZipperRootPtr, rbZipperPar, RbPtrZipperOwn] at h85 ⊢
    refine wpBlockTerm_step_eq (hBlk := rfl) ?_
    dsimp only [RbNodeFieldsOwn]
    wp_blk_steps
    simp only [eval_cmp_eq_self, ↓reduceIte]
    refine wpBlockTerm_step_eq (hBlk := rfl) ?_
    wp_blk_steps
    refine Entails.trans ?_ h85
    dsimp only [RbNodeFieldsOwn]; sep_perm
  | cons s rest2 =>
    cases s with
    | left gp gb gd gr =>
      dsimp only [rbZipperRootPtr, rbZipperPar, RbPtrZipperOwn, RbPtrStepOwn, RbPtrStep.nodePtr] at h85 ⊢
      refine wpBlockTerm_step_eq (hBlk := rfl) ?_
      dsimp only [RbNodeFieldsOwn]
      wp_blk_steps
      simp only [eval_cmp_eq_self, ↓reduceIte]
      refine wpBlockTerm_step_eq (hBlk := rfl) ?_
      wp_blk_steps
      refine Entails.trans ?_ h85
      dsimp only [RbNodeFieldsOwn]; sep_perm
    | right gp gb gd gl =>
      dsimp only [rbZipperRootPtr, rbZipperPar, RbPtrZipperOwn, RbPtrStepOwn, RbPtrStep.nodePtr] at h85 ⊢
      refine Entails.trans (by sep_perm) (entails_ne_tree_root (pay := pay)
        (p := p) (lPtr := pL) (rPtr := pR) (parPtr := gp) (isBlack := pB) (a := pD)
        (t := gl) (tPar := gp) fun hNe => ?_)
      refine wpBlockTerm_step_eq (hBlk := rfl) ?_
      dsimp only [RbNodeFieldsOwn]
      wp_blk_steps
      simp only [eval_cmp_eq_false_of_ne hNe, Bool.false_eq_true, ↓reduceIte]
      refine wpBlockTerm_step_eq (hBlk := rfl) ?_
      wp_blk_steps
      refine Entails.trans ?_ h85
      dsimp only [RbNodeFieldsOwn]; sep_perm

end RotTails

/-! ## 3. Exported Case 4L (`block 72`) & Case 4R (`block 80`) Seam Theorems -/

public section

variable {α : Type} {pay : BitVec 64 → α → SepProp}
  {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
  {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
  {post tailPost : List Val → SepProp}

/-- Case 4L (`block 72`, `+0x308`): `cur` is left child of `p`, black sibling `wPtr` has RED
    right nephew `rPtr`. Copies `p`'s color to `w`, colors `p` and `r` black, left-rotates `p`,
    and returns `[]` establishing `RbRemTreePost pay endNode remEntries ∗ R`. -/
theorem treeRemove_case4L_blk72_wp {endNode p wPtr rPtr : BitVec 64} {pB : Bool} {pD wD rD : α}
    {cur wL rl rr : RbPtrTree α} {rest : List (RbPtrStep α)}
    {remEntries : List (BitVec 64 × α)} {bh : Nat} {R : SepProp}
    (hEntries : (rbPlugZipper
      (.left p pB pD (.node wPtr true wD wL (.node rPtr false rD rl rr)) :: rest) cur).toEntries =
      remEntries)
    (hAllNe : ∀ e ∈ remEntries, e.1 ≠ endNode)
    (hCurCwf : cur.ColorWf) (hCurBh : cur.blackHeight? = some bh)
    (hZCwf : RbZipperColorWf
      (.left p pB pD (.node wPtr true wD wL (.node rPtr false rD rl rr)) :: rest))
    (hZBh : RbZipperBh
      (.left p pB pD (.node wPtr true wD wL (.node rPtr false rD rl rr)) :: rest) (bh + 1))
    (hRet : (RbRemTreePost pay endNode remEntries ∗ R) ⊢ post []) :
    (ptsTo endNode .full (leBytes64 (rbZipperRootPtr cur.rootPtr
        (.left p pB pD (.node wPtr true wD wL (.node rPtr false rD rl rr)) :: rest))) ∗
      RbPtrZipperOwn pay endNode cur.rootPtr
        (.left p pB pD (.node wPtr true wD wL (.node rPtr false rD rl rr)) :: rest) ∗
      RbPtrTreeOwn pay p cur ∗ R) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg treeRemove_l2 ab post tailPost onExit
        72 [.int .w64 wPtr, .int .w64 rPtr] := by
  obtain ⟨hNewEnt, hNewCwf, hNewBh, hRestCwf, hRestBh, hCompat⟩ :=
    case4L_post_inv ⟨hEntries, hAllNe, hCurCwf, hCurBh, hZCwf, hZBh⟩
  have hFinish :
      (ptsTo endNode .full (leBytes64 (rbZipperRootPtr wPtr rest)) ∗
        RbPtrZipperOwn pay endNode wPtr rest ∗
        RbNodeFieldsOwn pay wPtr p rPtr (rbZipperPar endNode rest) pB wD ∗
        RbNodeFieldsOwn pay p cur.rootPtr wL.rootPtr wPtr true pD ∗
        RbNodeFieldsOwn pay rPtr rl.rootPtr rr.rootPtr wPtr true rD ∗
        RbPtrTreeOwn pay p cur ∗ RbPtrTreeOwn pay p wL ∗
        RbPtrTreeOwn pay rPtr rl ∗ RbPtrTreeOwn pay rPtr rr ∗ R) ⊢ post [] := by
    refine Entails.trans ?_ (Entails.trans (rbRemTreePost_of_zipper
      (sub := .node wPtr pB wD (.node p true pD cur wL) (.node rPtr true rD rl rr))
      hNewEnt hAllNe hNewCwf hNewBh hRestCwf hRestBh hCompat) hRet)
    dsimp only [RbPtrTreeOwn, RbPtrTree.rootPtr]; sep_perm
  unfold_rb
  refine wpBlockTerm_step_eq (hBlk := rfl) ?_
  dsimp only [RbNodeFieldsOwn]
  wp_blk_steps
  cases wL with
  | empty =>
    simp only [eval_cmp_eq_self, ↓reduceIte]
    refine Entails.trans ?_ (treeRemove_blk74_wp (wL := 0#64) (wPar := p) hFinish)
    dsimp only [RbPtrTreeOwn, RbPtrTree.rootPtr, RbNodeFieldsOwn]; sep_perm
  | node wlPtr wlB wlD wll wlr =>
    dsimp only [RbPtrTreeOwn, RbPtrTree.rootPtr] at hFinish ⊢
    refine Entails.trans (by sep_perm) (rbNodeFieldsOwn_addrWf (pay := pay)
      (n := wlPtr) (lPtr := wll.rootPtr) (rPtr := wlr.rootPtr) (parPtr := wPtr)
      (isBlack := wlB) (a := wlD) fun hwlWf => ?_)
    have hwlNe := hwlWf.1
    simp only [eval_cmp_eq_false_of_ne hwlNe, Bool.false_eq_true, ↓reduceIte]
    refine wpBlockTerm_step_eq (hBlk := rfl) ?_
    dsimp only [RbNodeFieldsOwn]
    wp_blk_steps
    refine Entails.trans ?_ (treeRemove_blk74_wp (wL := wlPtr) (wPar := p) hFinish)
    dsimp only [RbNodeFieldsOwn]; sep_perm

/-- Case 4R (`block 80`, `+0x370`): `cur` is right child of `p`, black sibling `wPtr` has RED
    left nephew `lPtr`. Copies `p`'s color to `w`, colors `p` and `l` black, right-rotates `p`,
    and returns `[]` establishing `RbRemTreePost pay endNode remEntries ∗ R`. -/
theorem treeRemove_case4R_blk80_wp {endNode p wPtr lPtr : BitVec 64} {pB : Bool} {pD wD lD : α}
    {cur ll lr wR : RbPtrTree α} {rest : List (RbPtrStep α)}
    {remEntries : List (BitVec 64 × α)} {bh : Nat} {R : SepProp}
    (hEntries : (rbPlugZipper
      (.right p pB pD (.node wPtr true wD (.node lPtr false lD ll lr) wR) :: rest) cur).toEntries =
      remEntries)
    (hAllNe : ∀ e ∈ remEntries, e.1 ≠ endNode)
    (hCurCwf : cur.ColorWf) (hCurBh : cur.blackHeight? = some bh)
    (hZCwf : RbZipperColorWf
      (.right p pB pD (.node wPtr true wD (.node lPtr false lD ll lr) wR) :: rest))
    (hZBh : RbZipperBh
      (.right p pB pD (.node wPtr true wD (.node lPtr false lD ll lr) wR) :: rest) (bh + 1))
    (hRet : (RbRemTreePost pay endNode remEntries ∗ R) ⊢ post []) :
    (ptsTo endNode .full (leBytes64 (rbZipperRootPtr cur.rootPtr
        (.right p pB pD (.node wPtr true wD (.node lPtr false lD ll lr) wR) :: rest))) ∗
      RbPtrZipperOwn pay endNode cur.rootPtr
        (.right p pB pD (.node wPtr true wD (.node lPtr false lD ll lr) wR) :: rest) ∗
      RbPtrTreeOwn pay p cur ∗ R) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg treeRemove_l2 ab post tailPost onExit
        80 [.int .w64 wPtr, .int .w64 lPtr] := by
  obtain ⟨hNewEnt, hNewCwf, hNewBh, hRestCwf, hRestBh, hCompat⟩ :=
    case4R_post_inv ⟨hEntries, hAllNe, hCurCwf, hCurBh, hZCwf, hZBh⟩
  have hFinish :
      (ptsTo endNode .full (leBytes64 (rbZipperRootPtr wPtr rest)) ∗
        RbPtrZipperOwn pay endNode wPtr rest ∗
        RbNodeFieldsOwn pay wPtr lPtr p (rbZipperPar endNode rest) pB wD ∗
        RbNodeFieldsOwn pay p wR.rootPtr cur.rootPtr wPtr true pD ∗
        RbNodeFieldsOwn pay lPtr ll.rootPtr lr.rootPtr wPtr true lD ∗
        RbPtrTreeOwn pay p cur ∗ RbPtrTreeOwn pay p wR ∗
        RbPtrTreeOwn pay lPtr ll ∗ RbPtrTreeOwn pay lPtr lr ∗ R) ⊢ post [] := by
    refine Entails.trans ?_ (Entails.trans (rbRemTreePost_of_zipper
      (sub := .node wPtr pB wD (.node lPtr true lD ll lr) (.node p true pD wR cur))
      hNewEnt hAllNe hNewCwf hNewBh hRestCwf hRestBh hCompat) hRet)
    dsimp only [RbPtrTreeOwn, RbPtrTree.rootPtr]; sep_perm
  unfold_rb
  refine wpBlockTerm_step_eq (hBlk := rfl) ?_
  dsimp only [RbNodeFieldsOwn]
  wp_blk_steps
  cases wR with
  | empty =>
    simp only [eval_cmp_eq_self, ↓reduceIte]
    refine Entails.trans ?_ (treeRemove_blk82_wp (wR := 0#64) (wPar := p) hFinish)
    dsimp only [RbPtrTreeOwn, RbPtrTree.rootPtr, RbNodeFieldsOwn]; sep_perm
  | node wrPtr wrB wrD wrl wrr =>
    dsimp only [RbPtrTreeOwn, RbPtrTree.rootPtr] at hFinish ⊢
    refine Entails.trans (by sep_perm) (rbNodeFieldsOwn_addrWf (pay := pay)
      (n := wrPtr) (lPtr := wrl.rootPtr) (rPtr := wrr.rootPtr) (parPtr := wPtr)
      (isBlack := wrB) (a := wrD) fun hwrWf => ?_)
    have hwrNe := hwrWf.1
    simp only [eval_cmp_eq_false_of_ne hwrNe, Bool.false_eq_true, ↓reduceIte]
    refine wpBlockTerm_step_eq (hBlk := rfl) ?_
    dsimp only [RbNodeFieldsOwn]
    wp_blk_steps
    refine Entails.trans ?_ (treeRemove_blk82_wp (wR := wrPtr) (wPar := p) hFinish)
    dsimp only [RbNodeFieldsOwn]; sep_perm

end -- public section

/-! ## 4. Private Case 3L (`block 57`) & Case 3R (`block 65`) Right/Left Rotation Helpers -/

section Case3Helpers

variable {α : Type} {pay : BitVec 64 → α → SepProp}
  {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
  {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
  {post tailPost : List Val → SepProp}

private theorem treeRemove_blk59_wp {endNode p wPtr lPtr : BitVec 64} {pB : Bool} {pD wD lD : α}
    {cur ll lr wR : RbPtrTree α} {rest : List (RbPtrStep α)}
    {remEntries : List (BitVec 64 × α)} {bh : Nat} {R : SepProp}
    (hwRBlack : wR.isBlackRoot = true)
    (hInv : FixupInv endNode remEntries
      (.left p pB pD (.node wPtr true wD (.node lPtr false lD ll lr) wR) :: rest) cur bh)
    (hRet : (RbRemTreePost pay endNode remEntries ∗ R) ⊢ post []) :
    (ptsTo endNode .full (leBytes64 (rbZipperRootPtr p rest)) ∗
      RbPtrZipperOwn pay endNode p rest ∗
      RbNodeFieldsOwn pay p cur.rootPtr wPtr (rbZipperPar endNode rest) pB pD ∗
      RbNodeFieldsOwn pay wPtr lr.rootPtr wR.rootPtr p false wD ∗
      RbNodeFieldsOwn pay lPtr ll.rootPtr lr.rootPtr wPtr true lD ∗
      RbPtrTreeOwn pay p cur ∗ RbPtrTreeOwn pay lPtr ll ∗
      RbPtrTreeOwn pay wPtr lr ∗ RbPtrTreeOwn pay wPtr wR ∗ R) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg treeRemove_l2 ab post tailPost onExit
        59 [.int .w64 wPtr, .int .w64 lPtr] := by
  obtain ⟨hEnt', hAllNe, hCurCwf, hCurBh, hZCwf', hZBh'⟩ := case3L_zipper_inv hwRBlack hInv
  refine Entails.trans (by sep_perm) (entails_ne_tree_root (pay := pay)
    (p := wPtr) (lPtr := lr.rootPtr) (rPtr := wR.rootPtr) (parPtr := p) (isBlack := false)
    (a := wD) (t := cur) (tPar := p) fun hNe => ?_)
  refine wpBlockTerm_step_eq (hBlk := rfl) ?_
  dsimp only [RbNodeFieldsOwn]
  wp_blk_steps
  simp only [eval_cmp_eq_false_of_ne hNe, Bool.false_eq_true, ↓reduceIte]
  refine wpBlockTerm_step_eq (hBlk := rfl) ?_
  wp_blk_steps
  refine wpBlockTerm_step_eq (hBlk := rfl) ?_
  wp_blk_steps
  rw [BitVec.zero_or]
  refine Entails.trans ?_ (treeRemove_case4L_blk72_wp hEnt' hAllNe hCurCwf hCurBh hZCwf' hZBh' hRet)
  unfold_rb; dsimp only [RbNodeFieldsOwn]; sep_perm

private theorem treeRemove_case3L_blk57_wp {endNode p wPtr lPtr : BitVec 64} {pB : Bool} {pD wD lD : α}
    {cur ll lr wR : RbPtrTree α} {rest : List (RbPtrStep α)}
    {remEntries : List (BitVec 64 × α)} {bh : Nat} {R : SepProp}
    (hwRBlack : wR.isBlackRoot = true)
    (hInv : FixupInv endNode remEntries
      (.left p pB pD (.node wPtr true wD (.node lPtr false lD ll lr) wR) :: rest) cur bh)
    (hRet : (RbRemTreePost pay endNode remEntries ∗ R) ⊢ post []) :
    (ptsTo endNode .full (leBytes64 (rbZipperRootPtr cur.rootPtr
        (.left p pB pD (.node wPtr true wD (.node lPtr false lD ll lr) wR) :: rest))) ∗
      RbPtrZipperOwn pay endNode cur.rootPtr
        (.left p pB pD (.node wPtr true wD (.node lPtr false lD ll lr) wR) :: rest) ∗
      RbPtrTreeOwn pay p cur ∗ R) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg treeRemove_l2 ab post tailPost onExit
        57 [.int .w64 wPtr, .int .w64 lPtr] := by
  unfold_rb
  refine wpBlockTerm_step_eq (hBlk := rfl) ?_
  dsimp only [RbNodeFieldsOwn]
  wp_blk_steps
  cases lr with
  | empty =>
    simp only [eval_cmp_eq_self, ↓reduceIte]
    refine Entails.trans ?_ (treeRemove_blk59_wp hwRBlack hInv hRet)
    dsimp only [RbPtrTreeOwn, RbPtrTree.rootPtr, RbNodeFieldsOwn]; sep_perm
  | node lrPtr lrB lrD lrl lrr =>
    dsimp only [RbPtrTreeOwn, RbPtrTree.rootPtr]
    refine Entails.trans (by sep_perm) (rbNodeFieldsOwn_addrWf (pay := pay)
      (n := lrPtr) (lPtr := lrl.rootPtr) (rPtr := lrr.rootPtr) (parPtr := lPtr)
      (isBlack := lrB) (a := lrD) fun hlrWf => ?_)
    have hlrNe := hlrWf.1
    simp only [eval_cmp_eq_false_of_ne hlrNe, Bool.false_eq_true, ↓reduceIte]
    refine wpBlockTerm_step_eq (hBlk := rfl) ?_
    dsimp only [RbNodeFieldsOwn]
    wp_blk_steps
    refine Entails.trans ?_ (treeRemove_blk59_wp (lr := .node lrPtr lrB lrD lrl lrr) hwRBlack hInv hRet)
    dsimp only [RbPtrTreeOwn, RbPtrTree.rootPtr, RbNodeFieldsOwn]; sep_perm

private theorem treeRemove_blk67_wp {endNode p wPtr rPtr : BitVec 64} {pB : Bool} {pD wD rD : α}
    {cur wL rl rr : RbPtrTree α} {rest : List (RbPtrStep α)}
    {remEntries : List (BitVec 64 × α)} {bh : Nat} {R : SepProp}
    (hwLBlack : wL.isBlackRoot = true)
    (hInv : FixupInv endNode remEntries
      (.right p pB pD (.node wPtr true wD wL (.node rPtr false rD rl rr)) :: rest) cur bh)
    (hRet : (RbRemTreePost pay endNode remEntries ∗ R) ⊢ post []) :
    (ptsTo endNode .full (leBytes64 (rbZipperRootPtr p rest)) ∗
      RbPtrZipperOwn pay endNode p rest ∗
      RbNodeFieldsOwn pay p wPtr cur.rootPtr (rbZipperPar endNode rest) pB pD ∗
      RbNodeFieldsOwn pay wPtr wL.rootPtr rl.rootPtr p false wD ∗
      RbNodeFieldsOwn pay rPtr rl.rootPtr rr.rootPtr wPtr true rD ∗
      RbPtrTreeOwn pay p cur ∗ RbPtrTreeOwn pay wPtr wL ∗
      RbPtrTreeOwn pay wPtr rl ∗ RbPtrTreeOwn pay rPtr rr ∗ R) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg treeRemove_l2 ab post tailPost onExit
        67 [.int .w64 wPtr, .int .w64 rPtr] := by
  obtain ⟨hEnt', hAllNe, hCurCwf, hCurBh, hZCwf', hZBh'⟩ := case3R_zipper_inv hwLBlack hInv
  refine wpBlockTerm_step_eq (hBlk := rfl) ?_
  dsimp only [RbNodeFieldsOwn]
  wp_blk_steps
  simp only [eval_cmp_eq_self, ↓reduceIte]
  refine wpBlockTerm_step_eq (hBlk := rfl) ?_
  wp_blk_steps
  refine wpBlockTerm_step_eq (hBlk := rfl) ?_
  wp_blk_steps
  rw [BitVec.zero_or]
  refine Entails.trans ?_ (treeRemove_case4R_blk80_wp hEnt' hAllNe hCurCwf hCurBh hZCwf' hZBh' hRet)
  unfold_rb; dsimp only [RbNodeFieldsOwn]; sep_perm

private theorem treeRemove_case3R_blk65_wp {endNode p wPtr rPtr : BitVec 64} {pB : Bool} {pD wD rD : α}
    {cur wL rl rr : RbPtrTree α} {rest : List (RbPtrStep α)}
    {remEntries : List (BitVec 64 × α)} {bh : Nat} {R : SepProp}
    (hwLBlack : wL.isBlackRoot = true)
    (hInv : FixupInv endNode remEntries
      (.right p pB pD (.node wPtr true wD wL (.node rPtr false rD rl rr)) :: rest) cur bh)
    (hRet : (RbRemTreePost pay endNode remEntries ∗ R) ⊢ post []) :
    (ptsTo endNode .full (leBytes64 (rbZipperRootPtr cur.rootPtr
        (.right p pB pD (.node wPtr true wD wL (.node rPtr false rD rl rr)) :: rest))) ∗
      RbPtrZipperOwn pay endNode cur.rootPtr
        (.right p pB pD (.node wPtr true wD wL (.node rPtr false rD rl rr)) :: rest) ∗
      RbPtrTreeOwn pay p cur ∗ R) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg treeRemove_l2 ab post tailPost onExit
        65 [.int .w64 wPtr, .int .w64 rPtr] := by
  unfold_rb
  refine wpBlockTerm_step_eq (hBlk := rfl) ?_
  dsimp only [RbNodeFieldsOwn]
  wp_blk_steps
  cases rl with
  | empty =>
    simp only [eval_cmp_eq_self, ↓reduceIte]
    refine Entails.trans ?_ (treeRemove_blk67_wp hwLBlack hInv hRet)
    dsimp only [RbPtrTreeOwn, RbPtrTree.rootPtr, RbNodeFieldsOwn]; sep_perm
  | node rlPtr rlB rlD rll rlr =>
    dsimp only [RbPtrTreeOwn, RbPtrTree.rootPtr]
    refine Entails.trans (by sep_perm) (rbNodeFieldsOwn_addrWf (pay := pay)
      (n := rlPtr) (lPtr := rll.rootPtr) (rPtr := rlr.rootPtr) (parPtr := rPtr)
      (isBlack := rlB) (a := rlD) fun hrlWf => ?_)
    have hrlNe := hrlWf.1
    simp only [eval_cmp_eq_false_of_ne hrlNe, Bool.false_eq_true, ↓reduceIte]
    refine wpBlockTerm_step_eq (hBlk := rfl) ?_
    dsimp only [RbNodeFieldsOwn]
    wp_blk_steps
    refine Entails.trans ?_ (treeRemove_blk67_wp (rl := .node rlPtr rlB rlD rll rlr) hwLBlack hInv hRet)
    dsimp only [RbPtrTreeOwn, RbPtrTree.rootPtr, RbNodeFieldsOwn]; sep_perm

end Case3Helpers

/-! ## 5. Exported Case 3/4 Dispatch Seam Theorems (`blocks 56, 55, 69, 62`) -/

public section

variable {α : Type} {pay : BitVec 64 → α → SepProp}
  {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
  {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
  {post tailPost : List Val → SepProp}

/-- Case 3L/4L dispatch (`block 56`, `+0x258`): `cur` is left child of `p`, black sibling `wPtr`
    has non-empty right nephew `rPtr` (arbitrary color `rB`). If `rB = false` (RED), jumps via
    block 61 to Case 4L (block 72); if `rB = true` (BLACK), requires `wL = .node lPtr false ...`
    via `hCase3` and runs Case 3L (block 57) -> Case 4L (block 72). -/
theorem treeRemove_case34L_blk56_wp {endNode p wPtr lPtr rPtr : BitVec 64} {pB rB : Bool}
    {pD wD rD : α} {cur wL rl rr : RbPtrTree α} {rest : List (RbPtrStep α)}
    {remEntries : List (BitVec 64 × α)} {bh : Nat} {R : SepProp}
    (hCase3 : rB = true → ∃ lD ll lr, wL = .node lPtr false lD ll lr)
    (hEntries : (rbPlugZipper
      (.left p pB pD (.node wPtr true wD wL (.node rPtr rB rD rl rr)) :: rest) cur).toEntries =
      remEntries)
    (hAllNe : ∀ e ∈ remEntries, e.1 ≠ endNode)
    (hCurCwf : cur.ColorWf) (hCurBh : cur.blackHeight? = some bh)
    (hZCwf : RbZipperColorWf
      (.left p pB pD (.node wPtr true wD wL (.node rPtr rB rD rl rr)) :: rest))
    (hZBh : RbZipperBh
      (.left p pB pD (.node wPtr true wD wL (.node rPtr rB rD rl rr)) :: rest) (bh + 1))
    (hRet : (RbRemTreePost pay endNode remEntries ∗ R) ⊢ post []) :
    (ptsTo endNode .full (leBytes64 (rbZipperRootPtr cur.rootPtr
        (.left p pB pD (.node wPtr true wD wL (.node rPtr rB rD rl rr)) :: rest))) ∗
      RbPtrZipperOwn pay endNode cur.rootPtr
        (.left p pB pD (.node wPtr true wD wL (.node rPtr rB rD rl rr)) :: rest) ∗
      RbPtrTreeOwn pay p cur ∗ R) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg treeRemove_l2 ab post tailPost onExit
        56 [.int .w64 wPtr, .int .w64 lPtr, .int .w64 rPtr] := by
  unfold_rb
  refine wpBlockTerm_step_eq (hBlk := rfl) ?_
  dsimp only [RbNodeFieldsOwn]
  wp_blk_steps
  cases rB with
  | false =>
    refine entails_ite_true (by decide) ?_
    refine wpBlockTerm_step_eq (hBlk := rfl) ?_
    wp_blk_steps
    rw [BitVec.zero_or]
    refine Entails.trans ?_
      (treeRemove_case4L_blk72_wp hEntries hAllNe hCurCwf hCurBh hZCwf hZBh hRet)
    unfold_rb; dsimp only [RbNodeFieldsOwn]; sep_perm
  | true =>
    obtain ⟨lD, ll, lr, hwL⟩ := hCase3 rfl; subst hwL
    refine entails_ite_false (by decide) ?_
    refine Entails.trans ?_
      (treeRemove_case3L_blk57_wp rfl ⟨hEntries, hAllNe, hCurCwf, hCurBh, hZCwf, hZBh⟩ hRet)
    unfold_rb; dsimp only [RbNodeFieldsOwn]; sep_perm

/-- Case 3L/4L dispatch (`block 55`, `+0x250`): `cur` is left child of `p`, black sibling `wPtr`
    has RED left nephew `lPtr` and arbitrary right nephew `wR`. Branches on `wR = .empty`
    (block 57 Case 3L) vs non-empty `wR` (block 56 Case 3L/4L). -/
theorem treeRemove_case34L_blk55_wp {endNode p wPtr lPtr : BitVec 64} {pB : Bool} {pD wD lD : α}
    {cur ll lr wR : RbPtrTree α} {rest : List (RbPtrStep α)}
    {remEntries : List (BitVec 64 × α)} {bh : Nat} {R : SepProp}
    (hEntries : (rbPlugZipper
      (.left p pB pD (.node wPtr true wD (.node lPtr false lD ll lr) wR) :: rest) cur).toEntries =
      remEntries)
    (hAllNe : ∀ e ∈ remEntries, e.1 ≠ endNode)
    (hCurCwf : cur.ColorWf) (hCurBh : cur.blackHeight? = some bh)
    (hZCwf : RbZipperColorWf
      (.left p pB pD (.node wPtr true wD (.node lPtr false lD ll lr) wR) :: rest))
    (hZBh : RbZipperBh
      (.left p pB pD (.node wPtr true wD (.node lPtr false lD ll lr) wR) :: rest) (bh + 1))
    (hRet : (RbRemTreePost pay endNode remEntries ∗ R) ⊢ post []) :
    (ptsTo endNode .full (leBytes64 (rbZipperRootPtr cur.rootPtr
        (.left p pB pD (.node wPtr true wD (.node lPtr false lD ll lr) wR) :: rest))) ∗
      RbPtrZipperOwn pay endNode cur.rootPtr
        (.left p pB pD (.node wPtr true wD (.node lPtr false lD ll lr) wR) :: rest) ∗
      RbPtrTreeOwn pay p cur ∗ R) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg treeRemove_l2 ab post tailPost onExit
        55 [.int .w64 wPtr, .int .w64 lPtr] := by
  unfold_rb
  refine wpBlockTerm_step_eq (hBlk := rfl) ?_
  dsimp only [RbNodeFieldsOwn]
  wp_blk_steps
  cases wR with
  | empty =>
    simp only [eval_cmp_eq_self, ↓reduceIte]
    refine Entails.trans ?_
      (treeRemove_case3L_blk57_wp rfl ⟨hEntries, hAllNe, hCurCwf, hCurBh, hZCwf, hZBh⟩ hRet)
    unfold_rb; dsimp only [RbNodeFieldsOwn]; sep_perm
  | node rPtr rB rD rl rr =>
    dsimp only [RbPtrTreeOwn, RbPtrTree.rootPtr]
    refine Entails.trans (by sep_perm) (rbNodeFieldsOwn_addrWf (pay := pay)
      (n := rPtr) (lPtr := rl.rootPtr) (rPtr := rr.rootPtr) (parPtr := wPtr)
      (isBlack := rB) (a := rD) fun hrWf => ?_)
    have hrNe := hrWf.1
    simp only [eval_cmp_eq_false_of_ne hrNe, Bool.false_eq_true, ↓reduceIte]
    refine Entails.trans ?_
      (treeRemove_case34L_blk56_wp (fun _ => ⟨lD, ll, lr, rfl⟩)
        hEntries hAllNe hCurCwf hCurBh hZCwf hZBh hRet)
    unfold_rb; dsimp only [RbNodeFieldsOwn]; sep_perm

/-- Case 4R direct bridge (`block 69`, `+0x2f0`): `cur` is right child of `p`, black sibling `wPtr`
    has RED left nephew `lPtr`. Normalizes `wPtr` and enters Case 4R at block 80. -/
theorem treeRemove_case34R_blk69_wp {endNode p wPtr lPtr : BitVec 64} {pB : Bool} {pD wD lD : α}
    {cur ll lr wR : RbPtrTree α} {rest : List (RbPtrStep α)}
    {remEntries : List (BitVec 64 × α)} {bh : Nat} {R : SepProp}
    (hEntries : (rbPlugZipper
      (.right p pB pD (.node wPtr true wD (.node lPtr false lD ll lr) wR) :: rest) cur).toEntries =
      remEntries)
    (hAllNe : ∀ e ∈ remEntries, e.1 ≠ endNode)
    (hCurCwf : cur.ColorWf) (hCurBh : cur.blackHeight? = some bh)
    (hZCwf : RbZipperColorWf
      (.right p pB pD (.node wPtr true wD (.node lPtr false lD ll lr) wR) :: rest))
    (hZBh : RbZipperBh
      (.right p pB pD (.node wPtr true wD (.node lPtr false lD ll lr) wR) :: rest) (bh + 1))
    (hRet : (RbRemTreePost pay endNode remEntries ∗ R) ⊢ post []) :
    (ptsTo endNode .full (leBytes64 (rbZipperRootPtr cur.rootPtr
        (.right p pB pD (.node wPtr true wD (.node lPtr false lD ll lr) wR) :: rest))) ∗
      RbPtrZipperOwn pay endNode cur.rootPtr
        (.right p pB pD (.node wPtr true wD (.node lPtr false lD ll lr) wR) :: rest) ∗
      RbPtrTreeOwn pay p cur ∗ R) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg treeRemove_l2 ab post tailPost onExit
        69 [.int .w64 wPtr, .int .w64 lPtr] := by
  refine wpBlockTerm_step_eq (hBlk := rfl) ?_
  wp_blk_steps
  rw [BitVec.zero_or]
  exact treeRemove_case4R_blk80_wp hEntries hAllNe hCurCwf hCurBh hZCwf hZBh hRet

/-- Case 3R/4R dispatch (`block 62`, `+0x2a4`): `cur` is right child of `p`, black sibling `wPtr`
    has RED right nephew `rPtr` and arbitrary left nephew `wL`. Branches on `wL = .empty`
    (block 65 Case 3R), RED `wL` (blocks `63 -> 69 -> 80` Case 4R), or BLACK `wL`
    (blocks `63 -> 64 -> 65` Case 3R -> Case 4R). -/
theorem treeRemove_case34R_blk62_wp {endNode p wPtr rPtr : BitVec 64} {pB : Bool} {pD wD rD : α}
    {cur wL rl rr : RbPtrTree α} {rest : List (RbPtrStep α)}
    {remEntries : List (BitVec 64 × α)} {bh : Nat} {R : SepProp}
    (hEntries : (rbPlugZipper
      (.right p pB pD (.node wPtr true wD wL (.node rPtr false rD rl rr)) :: rest) cur).toEntries =
      remEntries)
    (hAllNe : ∀ e ∈ remEntries, e.1 ≠ endNode)
    (hCurCwf : cur.ColorWf) (hCurBh : cur.blackHeight? = some bh)
    (hZCwf : RbZipperColorWf
      (.right p pB pD (.node wPtr true wD wL (.node rPtr false rD rl rr)) :: rest))
    (hZBh : RbZipperBh
      (.right p pB pD (.node wPtr true wD wL (.node rPtr false rD rl rr)) :: rest) (bh + 1))
    (hRet : (RbRemTreePost pay endNode remEntries ∗ R) ⊢ post []) :
    (ptsTo endNode .full (leBytes64 (rbZipperRootPtr cur.rootPtr
        (.right p pB pD (.node wPtr true wD wL (.node rPtr false rD rl rr)) :: rest))) ∗
      RbPtrZipperOwn pay endNode cur.rootPtr
        (.right p pB pD (.node wPtr true wD wL (.node rPtr false rD rl rr)) :: rest) ∗
      RbPtrTreeOwn pay p cur ∗ R) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg treeRemove_l2 ab post tailPost onExit
        62 [.int .w64 wPtr, .int .w64 rPtr, .int .w64 wL.rootPtr] := by
  refine wpBlockTerm_step_eq (hBlk := rfl) ?_
  wp_blk_steps
  cases wL with
  | empty =>
    simp only [RbPtrTree.rootPtr, eval_cmp_eq_self, ↓reduceIte]
    exact treeRemove_case3R_blk65_wp rfl ⟨hEntries, hAllNe, hCurCwf, hCurBh, hZCwf, hZBh⟩ hRet
  | node lPtr lB lD ll lr =>
    unfold_rb
    refine Entails.trans (by sep_perm) (rbNodeFieldsOwn_addrWf (pay := pay)
      (n := lPtr) (lPtr := ll.rootPtr) (rPtr := lr.rootPtr) (parPtr := wPtr)
      (isBlack := lB) (a := lD) fun hlWf => ?_)
    have hlNe := hlWf.1
    simp only [eval_cmp_eq_false_of_ne hlNe, Bool.false_eq_true, ↓reduceIte]
    refine wpBlockTerm_step_eq (hBlk := rfl) ?_
    dsimp only [RbNodeFieldsOwn]
    wp_blk_steps
    cases lB with
    | false =>
      refine entails_ite_true (by decide) ?_
      refine Entails.trans ?_
        (treeRemove_case34R_blk69_wp hEntries hAllNe hCurCwf hCurBh hZCwf hZBh hRet)
      unfold_rb; dsimp only [RbNodeFieldsOwn]; sep_perm
    | true =>
      refine entails_ite_false (by decide) ?_
      refine wpBlockTerm_step_eq (hBlk := rfl) ?_
      wp_blk_steps
      refine Entails.trans ?_
        (treeRemove_case3R_blk65_wp rfl ⟨hEntries, hAllNe, hCurCwf, hCurBh, hZCwf, hZBh⟩ hRet)
      unfold_rb; dsimp only [RbNodeFieldsOwn]; sep_perm

end -- public section

end VerifiedLibraries.Libcxx
