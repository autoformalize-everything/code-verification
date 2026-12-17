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
import VerifiedLibraries.Libcxx.Proofs.V4.RbTreeRemoveFixupWp

/-!
# ProofLib V4 `.erased` WP Verification of `std::__1::__tree_remove`

Proves `treeRemove_wpFnTerm` against `treeRemove_l2` (`TreeRemoveDecomp`), covering Phase 1
(`__tree_min` left descent, node splicing, successor move, and post-splice dispatch across
blocks 0..21 and 53..54) and delegating Phase 2 double-black upward fixup at block 22 to
`treeRemove_fixup_blk22_wp` (`RbTreeRemoveFixupWp`).
-/

set_option autoImplicit false

namespace VerifiedLibraries.Libcxx

open Arm64 Arm64.Process AtomSep ProofLib.V4 ProofLib.Arm64.V4
open ProofLib.V4.Tactics
open VerifiedLibraries.Libcxx.Generated.TreeRemoveDecomp
open VerifiedLibraries.Libcxx.Pure

/-! ## 1. Pure & Spatial Helpers -/

private theorem zext_bool_byte (b : Bool) :
    (if b then (1#8 : BitVec 8) else 0#8).zeroExtend 64 = if b then 1#64 else 0#64 := by
  cases b <;> decide

private theorem opMapVars_store (f : VarId → VarId) (w : MemW) (a v : VarId) :
    L2.opMapVars f (.store w a v) = .store w (f a) (f v) := rfl

private theorem stepOp_store (st : List L2.Fact) (w : MemW) (a v : VarId) :
    L2.Fact.stepOp st (.store w a v) = st := rfl

private theorem resolveAlias_nil (v : VarId) :
    L2.Fact.resolveAlias [] v = v := rfl

private theorem zext32_0 : BitVec.zeroExtend W.w64.bits 0#32 = 0#64 := rfl

private theorem zext32_1 : BitVec.zeroExtend W.w64.bits 1#32 = 1#64 := rfl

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

private theorem select_int64_ty (c : Bool) (a b : BitVec 64) :
    (if (if c = true then Val.int W.w64 a else Val.int W.w64 b).ty = Ty.int W.w64 then
      if c = true then Val.int W.w64 a else Val.int W.w64 b
    else Val.default (Ty.int W.w64)) = Val.int W.w64 (if c = true then a else b) := by
  cases c <;> rfl

private theorem entails_ite_bool_split {P A B : SepProp} {b : Bool}
    (hTrue : b = true → P ⊢ A) (hFalse : b = false → P ⊢ B) :
    P ⊢ (if b = true then A else B) := by
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact hFalse rfl
  · simp only [↓reduceIte]; exact hTrue rfl

local macro "wp_norm_l2" : tactic => `(tactic| (
  try (
    (first | rw [opMapVars_store] | rw [stepOp_store] | rw [resolveAlias_nil] | rw [select_int64_ty])
    repeat first
      | rw [opMapVars_store]
      | rw [stepOp_store]
      | rw [resolveAlias_nil]
      | rw [select_int64_ty]
      | rw [List.getD_cons_zero]
      | rw [List.getD_cons_succ]
      | rw [ProofLib.V4.Tactics.val_encodeLE_w64]
      | rw [ProofLib.V4.Tactics.val_encodeLE_w8]
      | rw [ProofLib.V4.Tactics.val_decodeLE_w64]
      | rw [ProofLib.V4.Tactics.val_decodeLE_w8]
      | rw [ProofLib.V4.Tactics.val_as64_int64]
      | rw [Val.asInt_int]
      | rw [dite_true])))

local macro "v4_blk_step" : tactic =>
  `(tactic| (
    refine wpBlockTerm_step_eq rfl ?_
    wp_erased_steps
    try ((with_reducible apply on_wpOps); wp_norm_l2; wp_erased_steps)
    try ((with_reducible apply on_wpTerm); (conv => rhs; arg 8; whnf); wp_erased_term)
    wp_norm_l2
    try (repeat first | rw [BitVec.zero_or] | rw [zext_bool_byte] | rw [zext32_0] | rw [zext32_1])))

local macro "v4_blk_br" : tactic => `(tactic| v4_blk_step)

local macro "v4_blk_ret" : tactic => `(tactic| v4_blk_step)

local macro "v4_blk_cond" : tactic =>
  `(tactic| (
    v4_blk_step
    refine entails_ite_bool_split ?_ ?_))

section RemoveHelpers

private theorem entails_pure_of {φ : Prop} {P Q : SepProp}
    (hp : P ⊢ ⌜φ⌝) (hk : φ → P ⊢ Q) : P ⊢ Q :=
  Entails.trans (sepAnd_intro hp (Entails.refl P))
    (by
      rw [pers_and_eq_sepConj]
      exact sepImp_elim (pure_elim fun hφ =>
        sepImp_intro (Entails.trans (by sep_perm) (hk hφ))))

private theorem rbPtrZipperOwn_cons_eq {α : Type}
    (pay : BitVec 64 → α → SepProp) (endNode holePtr : BitVec 64)
    (s : RbPtrStep α) (rest : List (RbPtrStep α)) :
    RbPtrZipperOwn pay endNode holePtr (s :: rest) =
      (RbPtrStepOwn pay (rbZipperPar endNode rest) holePtr s ∗
        RbPtrZipperOwn pay endNode s.nodePtr rest) := rfl

private theorem rbPlugEntries_mem_mono {α : Type} :
    ∀ (zctx : List (RbPtrStep α)) {m1 m2 : List (BitVec 64 × α)},
      (∀ e, e ∈ m1 → e ∈ m2) →
      ∀ e, e ∈ rbPlugEntries zctx m1 → e ∈ rbPlugEntries zctx m2
  | [], _, _, hsub, e, he => hsub e he
  | .left p _ pD r :: rest, m1, m2, hsub, e, he =>
      rbPlugEntries_mem_mono rest (fun x hx => by
        simp only [List.mem_append, List.mem_singleton] at hx ⊢
        rcases hx with ((h | h) | h)
        · exact Or.inl (Or.inl (hsub x h))
        · exact Or.inl (Or.inr h)
        · exact Or.inr h) e he
  | .right p _ pD l :: rest, m1, m2, hsub, e, he =>
      rbPlugEntries_mem_mono rest (fun x hx => by
        simp only [List.mem_append, List.mem_singleton] at hx ⊢
        rcases hx with ((h | h) | h)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr (hsub x h)) e he

private theorem remEntries_allNe {α : Type}
    {endNode z : BitVec 64} {zB : Bool} {zData : α}
    {zl zr : RbPtrTree α} {zctx : List (RbPtrStep α)}
    (hallNe : (rbPlugZipper zctx (.node z zB zData zl zr)).AllPtrsNe endNode) :
    ∀ e ∈ rbPlugEntries zctx (zl.toEntries ++ zr.toEntries), e.1 ≠ endNode := by
  have hall := (RbPtrTree.allPtrsNe_iff_toEntries endNode _).mp hallNe
  rw [rbPlugZipper_toEntries_eq] at hall
  intro e he
  apply hall e
  refine rbPlugEntries_mem_mono zctx (fun x hx => ?_) e he
  simp only [RbPtrTree.toEntries, List.mem_append, List.mem_singleton] at hx ⊢
  rcases hx with h | h
  · exact Or.inl (Or.inl h)
  · exact Or.inr h

private theorem rbZipperCompat_true {α : Type} :
    ∀ (zctx : List (RbPtrStep α)), RbZipperCompat zctx true
  | [] => rfl
  | _ :: _ => fun _ => rfl

private theorem rbZipper_step_down_right {α : Type}
    {n : BitVec 64} {b : Bool} {a : α} {l r : RbPtrTree α}
    {zctx : List (RbPtrStep α)} {bh : Nat}
    (hcwf : (RbPtrTree.node n b a l r).ColorWf)
    (hbh : (RbPtrTree.node n b a l r).blackHeight? = some bh)
    (hz_cwf : RbZipperColorWf zctx)
    (hz_bh : RbZipperBh zctx bh)
    (hcompat : RbZipperCompat zctx b) :
    ∃ bc, l.blackHeight? = some bc ∧ r.blackHeight? = some bc ∧
      bh = bc + (if b then 1 else 0) ∧ r.ColorWf ∧
      RbZipperColorWf (.right n b a l :: zctx) ∧
      RbZipperBh (.right n b a l :: zctx) bc ∧
      RbZipperCompat (.right n b a l :: zctx) r.isBlackRoot := by
  rcases rbPtrTree_blackHeight?_node_inv hbh with ⟨bc, hlbh, hrbh, hbeq⟩
  rcases hcwf with ⟨hred, hlcwf, hrcwf⟩
  refine ⟨bc, hlbh, hrbh, hbeq, hrcwf, ?_, ?_, ?_⟩
  · cases zctx with
    | nil => exact ⟨hcompat, hlcwf⟩
    | cons s2 rest =>
        refine ⟨hlcwf, fun hb => ?_, hz_cwf⟩
        refine ⟨(hred hb).1, ?_⟩
        cases hs2 : s2.isBlack
        · exfalso; exact Bool.false_ne_true (hb ▸ hcompat hs2)
        · rfl
  · exact ⟨hlbh, hbeq ▸ hz_bh⟩
  · intro hb; exact (hred hb).2

private theorem rbZipper_step_down_left {α : Type}
    {n : BitVec 64} {b : Bool} {a : α} {l r : RbPtrTree α}
    {zctx : List (RbPtrStep α)} {bh : Nat}
    (hcwf : (RbPtrTree.node n b a l r).ColorWf)
    (hbh : (RbPtrTree.node n b a l r).blackHeight? = some bh)
    (hz_cwf : RbZipperColorWf zctx)
    (hz_bh : RbZipperBh zctx bh)
    (hcompat : RbZipperCompat zctx b) :
    ∃ bc, l.blackHeight? = some bc ∧ r.blackHeight? = some bc ∧
      bh = bc + (if b then 1 else 0) ∧ l.ColorWf ∧
      RbZipperColorWf (.left n b a r :: zctx) ∧
      RbZipperBh (.left n b a r :: zctx) bc ∧
      RbZipperCompat (.left n b a r :: zctx) l.isBlackRoot := by
  rcases rbPtrTree_blackHeight?_node_inv hbh with ⟨bc, hlbh, hrbh, hbeq⟩
  rcases hcwf with ⟨hred, hlcwf, hrcwf⟩
  refine ⟨bc, hlbh, hrbh, hbeq, hlcwf, ?_, ?_, ?_⟩
  · cases zctx with
    | nil => exact ⟨hcompat, hrcwf⟩
    | cons s2 rest =>
        refine ⟨hrcwf, fun hb => ?_, hz_cwf⟩
        refine ⟨(hred hb).2, ?_⟩
        cases hs2 : s2.isBlack
        · exfalso; exact Bool.false_ne_true (hb ▸ hcompat hs2)
        · rfl
  · exact ⟨hrbh, hbeq ▸ hz_bh⟩
  · intro hb; exact (hred hb).1

private theorem rbZipperColorWf_replace_step {α : Type}
    (s1 s2 : RbPtrStep α) (zctx : List (RbPtrStep α))
    (hb : s2.isBlack = s1.isBlack) (hsib : s2.sib = s1.sib) :
    ∀ (yctx : List (RbPtrStep α)),
      RbZipperColorWf (yctx ++ s1 :: zctx) →
      RbZipperColorWf (yctx ++ s2 :: zctx)
  | [], h => by
      cases zctx with
      | nil =>
          dsimp only [List.nil_append, RbZipperColorWf] at h ⊢
          rw [hb, hsib]; exact h
      | cons sz zrest =>
          dsimp only [List.nil_append, RbZipperColorWf] at h ⊢
          rw [hb, hsib]; exact h
  | [sy], h => by
      dsimp only [List.cons_append, List.nil_append, RbZipperColorWf] at h ⊢
      refine ⟨h.1, fun hsy => ?_, rbZipperColorWf_replace_step s1 s2 zctx hb hsib [] h.2.2⟩
      rw [hb]; exact h.2.1 hsy
  | sy1 :: sy2 :: yrest, h => by
      dsimp only [List.cons_append, RbZipperColorWf] at h ⊢
      exact ⟨h.1, h.2.1, rbZipperColorWf_replace_step s1 s2 zctx hb hsib (sy2 :: yrest) h.2.2⟩

private theorem rbZipperBh_replace_step {α : Type}
    (s1 s2 : RbPtrStep α) (zctx : List (RbPtrStep α))
    (hb : s2.isBlack = s1.isBlack) (hsib : s2.sib = s1.sib) :
    ∀ (yctx : List (RbPtrStep α)) (bh : Nat),
      RbZipperBh (yctx ++ s1 :: zctx) bh →
      RbZipperBh (yctx ++ s2 :: zctx) bh
  | [], _, h => by
      dsimp only [List.nil_append, RbZipperBh] at h ⊢
      rw [hb, hsib]; exact h
  | sy :: yrest, bh, h => by
      dsimp only [List.cons_append, RbZipperBh] at h ⊢
      exact ⟨h.1, rbZipperBh_replace_step s1 s2 zctx hb hsib yrest _ h.2⟩

private theorem rbZipperPar_append_cons {α : Type}
    (endNode : BitVec 64) (s : RbPtrStep α) (zctx : List (RbPtrStep α)) :
    ∀ (yctx : List (RbPtrStep α)),
      rbZipperPar endNode (yctx ++ s :: zctx) = rbZipperPar s.nodePtr yctx
  | [] => rfl
  | _ :: _ => rfl

private theorem rbZipperRootPtr_append_cons {α : Type}
    (s : RbPtrStep α) (zctx : List (RbPtrStep α)) :
    ∀ (yctx : List (RbPtrStep α)) (holePtr : BitVec 64),
      rbZipperRootPtr holePtr (yctx ++ s :: zctx) = rbZipperRootPtr s.nodePtr zctx
  | [], _ => rfl
  | sy :: yrest, _ => rbZipperRootPtr_append_cons s zctx yrest sy.nodePtr

private theorem rbPtrZipperOwn_append_cons {α : Type}
    (pay : BitVec 64 → α → SepProp) (endNode : BitVec 64)
    (s : RbPtrStep α) (zctx : List (RbPtrStep α)) :
    ∀ (yctx : List (RbPtrStep α)) (holePtr : BitVec 64),
      RbPtrZipperOwn pay endNode holePtr (yctx ++ s :: zctx) =
      (RbPtrZipperOwn pay s.nodePtr holePtr yctx ∗
        RbPtrZipperOwn pay endNode (rbZipperRootPtr holePtr yctx) (s :: zctx))
  | [], holePtr => by
      dsimp only [List.nil_append, rbZipperRootPtr]
      rw [show RbPtrZipperOwn pay s.nodePtr holePtr [] = emp from rfl]
      apply Entails.antisymm <;> sep_perm
  | sy :: yrest, holePtr => by
      dsimp only [List.cons_append, rbZipperRootPtr]
      rw [rbPtrZipperOwn_cons_eq pay endNode holePtr sy (yrest ++ s :: zctx),
          rbPtrZipperOwn_cons_eq pay s.nodePtr holePtr sy yrest,
          rbZipperPar_append_cons,
          rbPtrZipperOwn_append_cons pay endNode s zctx yrest sy.nodePtr]
      apply Entails.antisymm <;> sep_perm

private theorem rbPtrZipperOwn_focus_root_par {α : Type}
    (pay : BitVec 64 → α → SepProp) :
    ∀ (rest : List (RbPtrStep α)) (sy : RbPtrStep α) (holePtr : BitVec 64),
      ∃ F : SepProp, ∀ par : BitVec 64,
        RbPtrZipperOwn pay par holePtr (sy :: rest) =
        (ptsTo (rbZipperRootPtr holePtr (sy :: rest) + 16#64) .full (Arm64.leBytes64 par) ∗ F)
  | [], sy, holePtr => by
      refine ⟨ptsTo sy.nodePtr .full (Arm64.leBytes64 (sy.lPtr holePtr)) ∗
        ptsTo (sy.nodePtr + 8#64) .full (Arm64.leBytes64 (sy.rPtr holePtr)) ∗
        ptsTo (sy.nodePtr + 24#64) .full [if sy.isBlack then 1#8 else 0#8] ∗
        RbNodePay pay sy.nodePtr sy.data ∗ RbPtrTreeOwn pay sy.nodePtr sy.sib, fun par => ?_⟩
      dsimp only [RbPtrZipperOwn, rbZipperPar, rbZipperRootPtr]
      rw [rbPtrStepOwn_eq_fields]
      dsimp only [RbNodeFieldsOwn]
      apply Entails.antisymm <;> sep_perm
  | s2 :: rest2, sy, holePtr => by
      obtain ⟨F', hF'⟩ := rbPtrZipperOwn_focus_root_par pay rest2 s2 sy.nodePtr
      refine ⟨RbPtrStepOwn pay s2.nodePtr holePtr sy ∗ F', fun par => ?_⟩
      rw [rbPtrZipperOwn_cons_eq pay par holePtr sy (s2 :: rest2)]
      dsimp only [rbZipperPar, rbZipperRootPtr]
      rw [hF' par]
      dsimp only [rbZipperRootPtr]
      apply Entails.antisymm <;> sep_perm

private theorem rbNodeFieldsOwn_ne_zero {α : Type}
    {pay : BitVec 64 → α → SepProp} {n l r par : BitVec 64} {b : Bool} {a : α} :
    RbNodeFieldsOwn pay n l r par b a ⊢ ⌜n ≠ 0#64⌝ :=
  Entails.trans (by sep_perm : RbNodeFieldsOwn pay n l r par b a ⊢
      RbNodeFieldsOwn pay n l r par b a ∗ emp)
    (rbNodeFieldsOwn_addrWf fun hwf => Entails.trans (affine_elim _) (pure_intro hwf.1))

private theorem rbPtrTreeOwn_node_ne_zero {α : Type}
    {pay : BitVec 64 → α → SepProp} {par n : BitVec 64} {b : Bool} {a : α}
    {l r : RbPtrTree α} :
    RbPtrTreeOwn pay par (.node n b a l r) ⊢ ⌜n ≠ 0#64⌝ := by
  rw [rbPtrTreeOwn_node_eq]
  exact Entails.trans (sepConj_elim_left _ _) rbNodeFieldsOwn_ne_zero

private theorem rbPtrZipperOwn_cons_root_ne_zero {α : Type}
    {pay : BitVec 64 → α → SepProp} {endNode : BitVec 64} :
    ∀ (rest : List (RbPtrStep α)) (s : RbPtrStep α) (holePtr : BitVec 64),
      RbPtrZipperOwn pay endNode holePtr (s :: rest) ⊢
        ⌜rbZipperRootPtr holePtr (s :: rest) ≠ 0#64⌝
  | [], s, holePtr => by
      rw [rbPtrZipperOwn_cons_eq, rbPtrStepOwn_eq_fields]
      dsimp only [rbZipperRootPtr]
      exact Entails.trans (sepConj_elim_left _ _)
        (Entails.trans (sepConj_elim_left _ _) rbNodeFieldsOwn_ne_zero)
  | s2 :: rest2, s, holePtr => by
      rw [rbPtrZipperOwn_cons_eq]
      dsimp only [rbZipperRootPtr]
      exact Entails.trans (sepConj_elim_right _ _)
        (rbPtrZipperOwn_cons_root_ne_zero rest2 s2 s.nodePtr)

private theorem rbRemTreePost_of_zipper {α : Type}
    {pay : BitVec 64 → α → SepProp} {endNode : BitVec 64}
    {remEntries : List (BitVec 64 × α)} {R : SepProp}
    (zctx : List (RbPtrStep α)) (cur : RbPtrTree α) (bh : Nat)
    (hEntries : (rbPlugZipper zctx cur).toEntries = remEntries)
    (hAllNe : ∀ e ∈ remEntries, e.1 ≠ endNode)
    (hCurCwf : cur.ColorWf) (hCurBh : cur.blackHeight? = some bh)
    (hZCwf : RbZipperColorWf zctx) (hZBh : RbZipperBh zctx bh)
    (hCompat : RbZipperCompat zctx cur.isBlackRoot) :
    (ptsTo endNode .full (Arm64.leBytes64 (rbZipperRootPtr cur.rootPtr zctx)) ∗
      RbPtrZipperOwn pay endNode cur.rootPtr zctx ∗
      RbPtrTreeOwn pay (rbZipperPar endNode zctx) cur ∗ R) ⊢
    (RbRemTreePost pay endNode remEntries ∗ R) := by
  let t := rbPlugZipper zctx cur
  have hRbInv : t.RbInv := rbPlugZipper_rbInv hCurCwf hCurBh hZCwf hZBh hCompat
  have hNe : t.AllPtrsNe endNode := RbPtrTree.allPtrsNe_of_subset hEntries hAllNe
  have hRoot : t.rootPtr = rbZipperRootPtr cur.rootPtr zctx := rbPlugZipper_rootPtr zctx cur
  have hOwn : RbPtrTreeOwn pay endNode t =
      (RbPtrZipperOwn pay endNode cur.rootPtr zctx ∗
        RbPtrTreeOwn pay (rbZipperPar endNode zctx) cur) :=
    rbPtrZipperOwn_plug_eq pay endNode zctx cur
  have hBase :
      (ptsTo endNode .full (Arm64.leBytes64 (rbZipperRootPtr cur.rootPtr zctx)) ∗
        RbPtrZipperOwn pay endNode cur.rootPtr zctx ∗
        RbPtrTreeOwn pay (rbZipperPar endNode zctx) cur) ⊢
      RbRemTreePost pay endNode remEntries := by
    dsimp only [RbRemTreePost]
    refine Entails.trans ?_ (sepExists_intro _ t)
    refine Entails.trans (by sep_perm : _ ⊢
      emp ∗ (ptsTo endNode .full (Arm64.leBytes64 (rbZipperRootPtr cur.rootPtr zctx)) ∗
        RbPtrZipperOwn pay endNode cur.rootPtr zctx ∗
        RbPtrTreeOwn pay (rbZipperPar endNode zctx) cur)) ?_
    refine Entails.trans
      (sepConj_mono (pure_intro (And.intro hEntries (And.intro hRbInv hNe))) (Entails.refl _)) ?_
    rw [hRoot, hOwn]
    sep_perm
  exact Entails.trans (by sep_perm) (sepConj_mono hBase (Entails.refl R))

/-! ## 2. Post-Splice Dispatch (Blocks 19, 20, 21, 53, 54 → 22) -/

private theorem treeRemove_dispatch_blk19_wp {α : Type}
    {pay : BitVec 64 → α → SepProp}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {post tailPost : List Val → SepProp}
    {endNode : BitVec 64} {remEntries : List (BitVec 64 × α)} {R : SepProp}
    (zctx : List (RbPtrStep α)) (cur : RbPtrTree α) (yB : Bool)
    (wPtr xIsNull : BitVec 64)
    (hEntries : (rbPlugZipper zctx cur).toEntries = remEntries)
    (hAllNe : ∀ e ∈ remEntries, e.1 ≠ endNode)
    (hCurCwf : cur.ColorWf) (hCurBh : cur.blackHeight? = some 0)
    (hRedNull : yB = false → cur.isBlackRoot = true)
    (hZCwf : RbZipperColorWf zctx)
    (hZBh : RbZipperBh zctx (if yB then 1 else 0))
    (hW : ∀ s rest, zctx = s :: rest → wPtr = s.sib.rootPtr)
    (hXNull : (cur = .empty → xIsNull = 1#64) ∧ (cur ≠ .empty → xIsNull = 0#64))
    (hRet : (RbRemTreePost pay endNode remEntries ∗ R) ⊢ post []) :
    (ptsTo endNode .full (Arm64.leBytes64 (rbZipperRootPtr cur.rootPtr zctx)) ∗
      RbPtrZipperOwn pay endNode cur.rootPtr zctx ∗
      RbPtrTreeOwn pay (rbZipperPar endNode zctx) cur ∗ R) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg treeRemove_l2 ab post tailPost onExit
        19 [.int .w64 (rbZipperRootPtr cur.rootPtr zctx), .int .w64 cur.rootPtr,
            .int .w64 wPtr, .int .w64 xIsNull,
            .int .w64 (if yB then 1#64 else 0#64)] := by
  cases cur with
  | empty =>
      have hx1 : xIsNull = 1#64 := hXNull.1 rfl
      subst hx1
      cases zctx with
      | nil =>
          dsimp only [rbZipperRootPtr, RbPtrTree.rootPtr]
          v4_blk_cond
          · intro _
            v4_blk_ret
            exact Entails.trans
              (rbRemTreePost_of_zipper [] .empty 0 hEntries hAllNe trivial rfl trivial trivial rfl)
              hRet
          · intro hf; exact absurd hf (by decide)
      | cons s rest =>
          have hw : wPtr = s.sib.rootPtr := hW s rest rfl
          subst hw
          refine entails_pure_of
            (Entails.trans (sepConj_elim_right _ _)
              (Entails.trans (sepConj_elim_left _ _)
                (rbPtrZipperOwn_cons_root_ne_zero rest s 0#64))) fun hne => ?_
          dsimp only [RbPtrTree.rootPtr]
          v4_blk_cond
          · intro ht; exact absurd (beq_iff_eq.mp ht) hne
          · intro _
            cases yB with
            | false =>
                v4_blk_cond
                · intro _
                  v4_blk_ret
                  exact Entails.trans
                    (rbRemTreePost_of_zipper (s :: rest) .empty 0 hEntries hAllNe
                      trivial rfl hZCwf hZBh (rbZipperCompat_true _))
                    hRet
                · intro hf; simp at hf
            | true =>
                v4_blk_cond
                · intro ht; exact absurd ht (by decide)
                · intro _
                  v4_blk_step
                  exact treeRemove_fixup_blk22_wp rest s .empty 0 hEntries hAllNe
                    rfl trivial rfl hZCwf hZBh hRet
  | node xn xb xd xl xr =>
      rcases rbPtrTree_of_bh_zero hCurCwf hCurBh with h | ⟨xn', xd', hEq⟩
      · exact nomatch h
      injection hEq with hxn hxb hxd hxl hxr
      subst hxb; subst hxl; subst hxr
      have hyB : yB = true := by
        cases yB with
        | true => rfl
        | false => exact absurd (hRedNull rfl) (by simp)
      subst hyB
      have hx0 : xIsNull = 0#64 := hXNull.2 (by simp)
      subst hx0
      have hRootNe :
          (ptsTo endNode .full (Arm64.leBytes64 (rbZipperRootPtr xn zctx)) ∗
            RbPtrZipperOwn pay endNode xn zctx ∗
            RbPtrTreeOwn pay (rbZipperPar endNode zctx) (.node xn false xd .empty .empty) ∗ R) ⊢
          ⌜rbZipperRootPtr xn zctx ≠ 0#64⌝ := by
        cases zctx with
        | nil =>
            exact Entails.trans (sepConj_elim_right _ _)
              (Entails.trans (sepConj_elim_right _ _)
                (Entails.trans (sepConj_elim_left _ _) rbPtrTreeOwn_node_ne_zero))
        | cons s rest =>
            exact Entails.trans (sepConj_elim_right _ _)
              (Entails.trans (sepConj_elim_left _ _)
                (rbPtrZipperOwn_cons_root_ne_zero rest s xn))
      refine entails_pure_of hRootNe fun hne => ?_
      dsimp only [RbPtrTree.rootPtr]
      v4_blk_cond
      · intro ht; exact absurd (beq_iff_eq.mp ht) hne
      · intro _
        v4_blk_cond
        · intro ht; exact absurd ht (by decide)
        · intro _
          v4_blk_step
          -- Block 53: paint xn black ([xn + 24] := 1#8) → Block 54 → ret []
          dsimp only [RbPtrTreeOwn, RbNodeFieldsOwn]
          v4_blk_br
          v4_blk_ret
          have hEntries' :
              (rbPlugZipper zctx (.node xn true xd .empty .empty)).toEntries = remEntries := by
            rw [rbPlugZipper_toEntries_eq]
            rw [rbPlugZipper_toEntries_eq] at hEntries
            exact hEntries
          have hPost := rbRemTreePost_of_zipper (pay := pay) (R := R)
            zctx (.node xn true xd .empty .empty) 1
            hEntries' hAllNe ⟨fun h => absurd h (by decide), trivial, trivial⟩ rfl
            hZCwf hZBh (rbZipperCompat_true zctx)
          refine Entails.trans ?_ (Entails.trans hPost hRet)
          dsimp only [RbPtrTreeOwn, RbNodeFieldsOwn, RbPtrTree.rootPtr]
          sep_perm

/-! ## 3. Blocks 7..12 When `y = z` (At Least One Empty Child) -/

private theorem treeRemove_splice_eq_blk7_wp {α : Type}
    {pay : BitVec 64 → α → SepProp}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {post tailPost : List Val → SepProp}
    {endNode z : BitVec 64} {zB : Bool} {zData : α}
    {zL zR xIsNull : BitVec 64} {x : RbPtrTree α}
    {zctx : List (RbPtrStep α)} {remEntries : List (BitVec 64 × α)}
    (hEntries : (rbPlugZipper zctx x).toEntries = remEntries)
    (hAllNe : ∀ e ∈ remEntries, e.1 ≠ endNode)
    (hXCwf : x.ColorWf) (hXBh : x.blackHeight? = some 0)
    (hRedNull : zB = false → x.isBlackRoot = true)
    (hZCwf : RbZipperColorWf zctx)
    (hZBh : RbZipperBh zctx (if zB then 1 else 0))
    (hXNull : (x = .empty → xIsNull = 1#64) ∧ (x ≠ .empty → xIsNull = 0#64))
    (hRet : (RbRemTreePost pay endNode remEntries ∗ RbUnlinkedNodeOwn pay z zData) ⊢ post []) :
    (ptsTo endNode .full (Arm64.leBytes64 (rbZipperRootPtr z zctx)) ∗
      RbPtrZipperOwn pay endNode z zctx ∗
      RbNodeFieldsOwn pay z zL zR (rbZipperPar endNode zctx) zB zData ∗
      RbPtrTreeOwn pay (rbZipperPar endNode zctx) x) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg treeRemove_l2 ab post tailPost onExit
        7 [.int .w64 (rbZipperRootPtr z zctx), .int .w64 z,
           .int .w64 z, .int .w64 x.rootPtr, .int .w64 xIsNull,
           .int .w64 (rbZipperPar endNode zctx)] := by
  cases zctx with
  | nil =>
      dsimp only [rbZipperRootPtr, rbZipperPar, RbPtrZipperOwn, RbNodeFieldsOwn]
      v4_blk_cond
      · intro _
        v4_blk_step
        v4_blk_br
        v4_blk_step
        refine Entails.trans ?_
          (treeRemove_dispatch_blk19_wp [] x zB 0#64 xIsNull
            hEntries hAllNe hXCwf hXBh hRedNull hZCwf hZBh
            (fun _ _ h => nomatch h) hXNull hRet)
        refine Entails.trans ?_ (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
          (rbUnlinkedNodeOwn_intro pay z zL zR endNode zB zData))))
        dsimp only [rbZipperRootPtr, rbZipperPar, RbPtrZipperOwn, RbNodeFieldsOwn]
        sep_perm
      · intro hf; simp at hf
  | cons s rest =>
      cases s with
      | left p pB pD pR =>
          refine entails_ne_zipper_rootPtr (p := z) (w := zL)
            (s1 := .left p pB pD pR) (rest := rest)
            (Entails.trans (sepConj_elim_right _ _)
              (Entails.trans
                (sepConj_mono (Entails.refl _) (Entails.trans (sepConj_elim_left _ _) rbNodeFieldsOwn_ptsTo8))
                (by rw [sepConj_comm]; exact Entails.refl _)))
            fun _ hne => ?_
          dsimp only [rbZipperRootPtr, rbZipperPar, RbPtrStep.nodePtr]
          rw [rbPtrZipperOwn_cons_eq]
          dsimp only [RbPtrStepOwn, RbNodeFieldsOwn, RbPtrStep.nodePtr]
          v4_blk_cond
          · intro _
            v4_blk_cond
            · intro ht; exact absurd (beq_iff_eq.mp ht) hne
            · intro _
              v4_blk_br
              v4_blk_step
              refine Entails.trans ?_
                (treeRemove_dispatch_blk19_wp (.left p pB pD pR :: rest) x zB pR.rootPtr xIsNull
                  hEntries hAllNe hXCwf hXBh hRedNull hZCwf hZBh
                  (fun s' rest' h => by injection h with hs; subst hs; rfl) hXNull hRet)
              refine Entails.trans ?_ (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
                (rbUnlinkedNodeOwn_intro pay z zL zR p zB zData))))
              dsimp only [rbZipperRootPtr, rbZipperPar]
              rw [rbPtrZipperOwn_cons_eq]
              dsimp only [RbPtrStepOwn, RbNodeFieldsOwn]
              sep_perm
          · intro hf; simp at hf
      | right p pB pD pL =>
          have hne_pl :
              (ptsTo endNode .full (Arm64.leBytes64 (rbZipperRootPtr p rest)) ∗
                RbPtrZipperOwn pay endNode z (.right p pB pD pL :: rest) ∗
                RbNodeFieldsOwn pay z zL zR p zB zData ∗
                RbPtrTreeOwn pay p x) ⊢ ⌜z ≠ pL.rootPtr⌝ := by
            cases pL with
            | empty =>
                exact Entails.trans (sepConj_elim_right _ _)
                  (Entails.trans (sepConj_elim_right _ _)
                    (Entails.trans (sepConj_elim_left _ _) rbNodeFieldsOwn_ne_zero))
            | node ln lb ld ll lr =>
                refine entails_ne_node_root (pay := pay) (p := z) (w := zL) (par := p)
                  (n := ln) (b := lb) (a := ld) (l := ll) (r := lr) ?_
                  fun hne => Entails.trans (affine_elim _) (pure_intro hne)
                refine Entails.trans (sepConj_elim_right _ _) ?_
                rw [rbPtrZipperOwn_cons_eq]
                dsimp only [RbPtrStepOwn]
                exact Entails.trans
                  (sepConj_mono
                    (Entails.trans (sepConj_elim_left _ _) (sepConj_elim_right _ _))
                    (Entails.trans (sepConj_elim_left _ _) rbNodeFieldsOwn_ptsTo8))
                  (by sep_perm)
          refine entails_pure_of hne_pl fun hne => ?_
          dsimp only [rbZipperRootPtr, rbZipperPar, RbPtrStep.nodePtr]
          rw [rbPtrZipperOwn_cons_eq]
          dsimp only [RbPtrStepOwn, RbNodeFieldsOwn, RbPtrStep.nodePtr]
          v4_blk_cond
          · intro ht; exact absurd (beq_iff_eq.mp ht) hne
          · intro _
            v4_blk_br
            v4_blk_cond
            · intro _
              refine Entails.trans ?_
                (treeRemove_dispatch_blk19_wp (.right p pB pD pL :: rest) x zB pL.rootPtr xIsNull
                  hEntries hAllNe hXCwf hXBh hRedNull hZCwf hZBh
                  (fun s' rest' h => by injection h with hs; subst hs; rfl) hXNull hRet)
              refine Entails.trans ?_ (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
                (rbUnlinkedNodeOwn_intro pay z zL zR p zB zData))))
              dsimp only [rbZipperRootPtr, rbZipperPar]
              rw [rbPtrZipperOwn_cons_eq]
              dsimp only [RbPtrStepOwn, RbNodeFieldsOwn]
              sep_perm
            · intro hf; simp at hf

/-! ## 4. Blocks 13..18 When `y ≠ z` (Splice `y` Into `z`'s Position) -/

private theorem treeRemove_move_y_blk18_wp {α : Type}
    {pay : BitVec 64 → α → SepProp}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {post tailPost : List Val → SepProp}
    {endNode z y : BitVec 64} {zB yB : Bool} {zData yData : α}
    {zlN : BitVec 64} {zlB : Bool} {zlD : α} {zlL zlR yr : RbPtrTree α}
    {wPtr xIsNull : BitVec 64}
    {yctx zctx : List (RbPtrStep α)} {remEntries : List (BitVec 64 × α)}
    (hEntries : (rbPlugZipper (yctx ++ .right y zB yData (.node zlN zlB zlD zlL zlR) :: zctx) yr).toEntries = remEntries)
    (hAllNe : ∀ e ∈ remEntries, e.1 ≠ endNode)
    (hYrCwf : yr.ColorWf) (hYrBh : yr.blackHeight? = some 0)
    (hRedNull : yB = false → yr.isBlackRoot = true)
    (hZCwf : RbZipperColorWf (yctx ++ .right y zB yData (.node zlN zlB zlD zlL zlR) :: zctx))
    (hZBh : RbZipperBh (yctx ++ .right y zB yData (.node zlN zlB zlD zlL zlR) :: zctx) (if yB then 1 else 0))
    (hW : ∀ s rest, yctx ++ .right y zB yData (.node zlN zlB zlD zlL zlR) :: zctx = s :: rest →
      wPtr = s.sib.rootPtr)
    (hXNull : (yr = .empty → xIsNull = 1#64) ∧ (yr ≠ .empty → xIsNull = 0#64))
    (hRet : (RbRemTreePost pay endNode remEntries ∗ RbUnlinkedNodeOwn pay z zData) ⊢ post []) :
    (let zl := RbPtrTree.node zlN zlB zlD zlL zlR
     let zRPtr := rbZipperRootPtr yr.rootPtr yctx
     ptsTo endNode .full (Arm64.leBytes64 (rbZipperRootPtr y zctx)) ∗
     RbPtrZipperOwn pay endNode y zctx ∗
     RbNodeFieldsOwn pay z zlN zRPtr (rbZipperPar endNode zctx) zB zData ∗
     RbPtrTreeOwn pay y zl ∗
     RbNodeFieldsOwn pay y zlN zRPtr (rbZipperPar endNode zctx) yB yData ∗
     RbPtrZipperOwn pay y yr.rootPtr yctx ∗
     RbPtrTreeOwn pay (rbZipperPar y yctx) yr) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg treeRemove_l2 ab post tailPost onExit
        18 [.int .w64 (rbZipperRootPtr z zctx), .int .w64 z, .int .w64 y,
            .int .w64 yr.rootPtr, .int .w64 wPtr, .int .w64 xIsNull,
            .int .w64 (if yB then 1#64 else 0#64)] := by
  dsimp only
  let zl := RbPtrTree.node zlN zlB zlD zlL zlR
  let zRPtr := rbZipperRootPtr yr.rootPtr yctx
  let sNew := RbPtrStep.right y zB yData zl
  have hSel :
      (ptsTo endNode .full (Arm64.leBytes64 (rbZipperRootPtr y zctx)) ∗
        RbPtrZipperOwn pay endNode y zctx ∗
        RbNodeFieldsOwn pay z zlN zRPtr (rbZipperPar endNode zctx) zB zData ∗
        RbPtrTreeOwn pay y zl ∗
        RbNodeFieldsOwn pay y zlN zRPtr (rbZipperPar endNode zctx) yB yData ∗
        RbPtrZipperOwn pay y yr.rootPtr yctx ∗
        RbPtrTreeOwn pay (rbZipperPar y yctx) yr) ⊢
      ⌜(if rbZipperRootPtr z zctx == z then y else rbZipperRootPtr z zctx) =
          rbZipperRootPtr y zctx⌝ := by
    cases zctx with
    | nil =>
        exact Entails.trans (affine_elim _) (pure_intro (by simp [rbZipperRootPtr]))
    | cons sz zrest =>
        refine entails_ne_zipper_rootPtr (p := z) (w := zlN) (s1 := sz) (rest := zrest)
          (Entails.trans (sepConj_elim_right _ _)
            (Entails.trans
              (sepConj_mono (Entails.refl _) (Entails.trans (sepConj_elim_left _ _) rbNodeFieldsOwn_ptsTo8))
              (by rw [sepConj_comm]; exact Entails.refl _)))
          fun _ hne => ?_
        have hne' : rbZipperRootPtr z (sz :: zrest) ≠ z := Ne.symm hne
        have hEq : (if rbZipperRootPtr z (sz :: zrest) == z then y
            else rbZipperRootPtr z (sz :: zrest)) = rbZipperRootPtr y (sz :: zrest) := by
          rw [beq_false_of_ne hne']; rfl
        exact Entails.trans (affine_elim _) (pure_intro hEq)
  refine entails_pure_of hSel fun hSelEq => ?_
  dsimp only [RbNodeFieldsOwn]
  v4_blk_br
  have hCont :
      (ptsTo (y + 24#64) .full [if zB then 1#8 else 0#8] ∗
        ptsTo endNode .full (Arm64.leBytes64 (rbZipperRootPtr y zctx)) ∗
        RbPtrZipperOwn pay endNode y zctx ∗
        (ptsTo z .full (Arm64.leBytes64 zlN) ∗
          ptsTo (z + 8#64) .full (Arm64.leBytes64 (rbZipperRootPtr yr.rootPtr yctx)) ∗
          ptsTo (z + 16#64) .full (Arm64.leBytes64 (rbZipperPar endNode zctx)) ∗
          ptsTo (z + 24#64) .full [if zB then 1#8 else 0#8] ∗ RbNodePay pay z zData) ∗
        RbPtrTreeOwn pay y zl ∗
        (ptsTo y .full (Arm64.leBytes64 zlN) ∗
          ptsTo (y + 8#64) .full (Arm64.leBytes64 (rbZipperRootPtr yr.rootPtr yctx)) ∗
          ptsTo (y + 16#64) .full (Arm64.leBytes64 (rbZipperPar endNode zctx)) ∗ RbNodePay pay y yData) ∗
        RbPtrZipperOwn pay y yr.rootPtr yctx ∗
        RbPtrTreeOwn pay (rbZipperPar y yctx) yr) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg treeRemove_l2 ab post tailPost onExit
        19 [.int .w64 (rbZipperRootPtr y zctx), .int .w64 yr.rootPtr,
            .int .w64 wPtr, .int .w64 xIsNull,
            .int .w64 (if yB then 1#64 else 0#64)] := by
    have hRootEq : rbZipperRootPtr yr.rootPtr (yctx ++ sNew :: zctx) = rbZipperRootPtr y zctx :=
      rbZipperRootPtr_append_cons sNew zctx yctx yr.rootPtr
    have hParEq : rbZipperPar endNode (yctx ++ sNew :: zctx) = rbZipperPar y yctx :=
      rbZipperPar_append_cons endNode sNew zctx yctx
    refine Entails.trans ?_
      (hRootEq ▸ treeRemove_dispatch_blk19_wp (yctx ++ sNew :: zctx) yr yB wPtr xIsNull
        hEntries hAllNe hYrCwf hYrBh hRedNull hZCwf hZBh hW hXNull hRet)
    rw [hParEq, rbPtrZipperOwn_append_cons]
    refine Entails.trans ?_ (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
      (rbUnlinkedNodeOwn_intro pay z zlN zRPtr (rbZipperPar endNode zctx) zB zData))))
    rw [rbPtrZipperOwn_cons_eq pay endNode (rbZipperRootPtr yr.rootPtr yctx) sNew zctx]
    dsimp only [sNew, RbPtrStepOwn, RbNodeFieldsOwn, RbPtrStep.nodePtr, zl, zRPtr,
      RbPtrTree.rootPtr]
    sep_perm
  rcases Bool.eq_false_or_eq_true (rbZipperRootPtr z zctx == z) with hcz | hcz
  · simp only [hcz, ↓reduceIte] at hSelEq ⊢
    rw [show Val.int W.w64 y = Val.int W.w64 (rbZipperRootPtr y zctx) from
      congrArg (Val.int W.w64) hSelEq]
    exact hCont
  · simp only [hcz, Bool.false_eq_true, ↓reduceIte] at hSelEq ⊢
    rw [show Val.int W.w64 (rbZipperRootPtr z zctx) = Val.int W.w64 (rbZipperRootPtr y zctx) from
      congrArg (Val.int W.w64) hSelEq]
    exact hCont

private theorem treeRemove_move_y_blk16_wp {α : Type}
    {pay : BitVec 64 → α → SepProp}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {post tailPost : List Val → SepProp}
    {endNode z y : BitVec 64} {zB yB : Bool} {zData yData : α}
    {zlN : BitVec 64} {zlB : Bool} {zlD : α} {zlL zlR yr : RbPtrTree α}
    {yL yR wPtr xIsNull : BitVec 64}
    {yctx zctx : List (RbPtrStep α)} {remEntries : List (BitVec 64 × α)}
    (hEntries : (rbPlugZipper (yctx ++ .right y zB yData (.node zlN zlB zlD zlL zlR) :: zctx) yr).toEntries = remEntries)
    (hAllNe : ∀ e ∈ remEntries, e.1 ≠ endNode)
    (hYrCwf : yr.ColorWf) (hYrBh : yr.blackHeight? = some 0)
    (hRedNull : yB = false → yr.isBlackRoot = true)
    (hZCwf : RbZipperColorWf (yctx ++ .right y zB yData (.node zlN zlB zlD zlL zlR) :: zctx))
    (hZBh : RbZipperBh (yctx ++ .right y zB yData (.node zlN zlB zlD zlL zlR) :: zctx) (if yB then 1 else 0))
    (hW : ∀ s rest, yctx ++ .right y zB yData (.node zlN zlB zlD zlL zlR) :: zctx = s :: rest →
      wPtr = s.sib.rootPtr)
    (hXNull : (yr = .empty → xIsNull = 1#64) ∧ (yr ≠ .empty → xIsNull = 0#64))
    (hRet : (RbRemTreePost pay endNode remEntries ∗ RbUnlinkedNodeOwn pay z zData) ⊢ post []) :
    (let zl := RbPtrTree.node zlN zlB zlD zlL zlR
     let zRPtr := rbZipperRootPtr yr.rootPtr yctx
     ptsTo endNode .full (Arm64.leBytes64 (rbZipperRootPtr y zctx)) ∗
     RbPtrZipperOwn pay endNode y zctx ∗
     RbNodeFieldsOwn pay z zlN zRPtr (rbZipperPar endNode zctx) zB zData ∗
     RbPtrTreeOwn pay z zl ∗
     RbNodeFieldsOwn pay y yL yR (rbZipperPar endNode zctx) yB yData ∗
     RbPtrZipperOwn pay z yr.rootPtr yctx ∗
     RbPtrTreeOwn pay (rbZipperPar z yctx) yr) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg treeRemove_l2 ab post tailPost onExit
        16 [.int .w64 (rbZipperRootPtr z zctx), .int .w64 z, .int .w64 y,
            .int .w64 yr.rootPtr, .int .w64 wPtr, .int .w64 xIsNull,
            .int .w64 (if yB then 1#64 else 0#64)] := by
  dsimp only
  cases yctx with
  | nil =>
      cases yr with
      | empty =>
          dsimp only [rbZipperRootPtr, RbPtrTree.rootPtr, rbZipperPar,
            RbPtrZipperOwn, RbPtrTreeOwn, RbNodeFieldsOwn]
          v4_blk_cond
          · intro _
            refine Entails.trans ?_
              (treeRemove_move_y_blk18_wp (yctx := []) (zctx := zctx)
                hEntries hAllNe hYrCwf hYrBh hRedNull hZCwf hZBh hW hXNull hRet)
            dsimp only [rbZipperRootPtr, RbPtrTree.rootPtr, rbZipperPar,
              RbPtrZipperOwn, RbPtrTreeOwn, RbNodeFieldsOwn]
            sep_perm
          · intro hf; exact absurd hf (by decide)
      | node rN rB rD rL rR =>
          refine entails_pure_of
            (Entails.trans (sepConj_elim_right _ _)
              (Entails.trans (sepConj_elim_right _ _)
                (Entails.trans (sepConj_elim_right _ _)
                  (Entails.trans (sepConj_elim_right _ _)
                    (Entails.trans (sepConj_elim_right _ _)
                      (Entails.trans (sepConj_elim_right _ _) rbPtrTreeOwn_node_ne_zero))))))
            fun hne => ?_
          dsimp only [rbZipperRootPtr, RbPtrTree.rootPtr, rbZipperPar,
            RbPtrZipperOwn, RbPtrTreeOwn, RbNodeFieldsOwn]
          v4_blk_cond
          · intro ht; exact absurd (beq_iff_eq.mp ht) hne
          · intro _
            v4_blk_br
            refine Entails.trans ?_
              (treeRemove_move_y_blk18_wp (yctx := []) (zctx := zctx)
                hEntries hAllNe hYrCwf hYrBh hRedNull hZCwf hZBh hW hXNull hRet)
            dsimp only [rbZipperRootPtr, RbPtrTree.rootPtr, rbZipperPar,
              RbPtrZipperOwn, RbPtrTreeOwn, RbNodeFieldsOwn]
            sep_perm
  | cons sy yrest =>
      refine entails_pure_of
        (Entails.trans (sepConj_elim_right _ _)
          (Entails.trans (sepConj_elim_right _ _)
            (Entails.trans (sepConj_elim_right _ _)
              (Entails.trans (sepConj_elim_right _ _)
                (Entails.trans (sepConj_elim_right _ _)
                  (Entails.trans (sepConj_elim_left _ _)
                    (rbPtrZipperOwn_cons_root_ne_zero yrest sy yr.rootPtr)))))))
        fun hne => ?_
      obtain ⟨F, hF⟩ := rbPtrZipperOwn_focus_root_par pay yrest sy yr.rootPtr
      rw [hF z]
      dsimp only [rbZipperPar, RbPtrTreeOwn, RbNodeFieldsOwn]
      v4_blk_cond
      · intro ht; exact absurd (beq_iff_eq.mp ht) hne
      · intro _
        v4_blk_br
        refine Entails.trans ?_
          (treeRemove_move_y_blk18_wp (yctx := sy :: yrest) (zctx := zctx)
            hEntries hAllNe hYrCwf hYrBh hRedNull hZCwf hZBh hW hXNull hRet)
        rw [hF y]
        dsimp only [rbZipperPar, RbPtrTreeOwn, RbNodeFieldsOwn]
        sep_perm

private theorem treeRemove_move_y_blk13_wp {α : Type}
    {pay : BitVec 64 → α → SepProp}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {post tailPost : List Val → SepProp}
    {endNode z y : BitVec 64} {zB yB : Bool} {zData yData : α}
    {zlN : BitVec 64} {zlB : Bool} {zlD : α} {zlL zlR yr : RbPtrTree α}
    {yL yR yP wPtr xIsNull : BitVec 64}
    {yctx zctx : List (RbPtrStep α)} {remEntries : List (BitVec 64 × α)}
    (hEntries : (rbPlugZipper (yctx ++ .right y zB yData (.node zlN zlB zlD zlL zlR) :: zctx) yr).toEntries = remEntries)
    (hAllNe : ∀ e ∈ remEntries, e.1 ≠ endNode)
    (hYrCwf : yr.ColorWf) (hYrBh : yr.blackHeight? = some 0)
    (hRedNull : yB = false → yr.isBlackRoot = true)
    (hZCwf : RbZipperColorWf (yctx ++ .right y zB yData (.node zlN zlB zlD zlL zlR) :: zctx))
    (hZBh : RbZipperBh (yctx ++ .right y zB yData (.node zlN zlB zlD zlL zlR) :: zctx) (if yB then 1 else 0))
    (hW : ∀ s rest, yctx ++ .right y zB yData (.node zlN zlB zlD zlL zlR) :: zctx = s :: rest →
      wPtr = s.sib.rootPtr)
    (hXNull : (yr = .empty → xIsNull = 1#64) ∧ (yr ≠ .empty → xIsNull = 0#64))
    (hRet : (RbRemTreePost pay endNode remEntries ∗ RbUnlinkedNodeOwn pay z zData) ⊢ post []) :
    (let zl := RbPtrTree.node zlN zlB zlD zlL zlR
     let zRPtr := rbZipperRootPtr yr.rootPtr yctx
     ptsTo endNode .full (Arm64.leBytes64 (rbZipperRootPtr z zctx)) ∗
     RbPtrZipperOwn pay endNode z zctx ∗
     RbNodeFieldsOwn pay z zlN zRPtr (rbZipperPar endNode zctx) zB zData ∗
     RbPtrTreeOwn pay z zl ∗
     RbNodeFieldsOwn pay y yL yR yP yB yData ∗
     RbPtrZipperOwn pay z yr.rootPtr yctx ∗
     RbPtrTreeOwn pay (rbZipperPar z yctx) yr) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg treeRemove_l2 ab post tailPost onExit
        13 [.int .w64 (rbZipperRootPtr z zctx), .int .w64 z, .int .w64 y,
            .int .w64 yr.rootPtr, .int .w64 wPtr, .int .w64 xIsNull,
            .int .w64 (if yB then 1#64 else 0#64)] := by
  dsimp only
  cases zctx with
  | nil =>
      dsimp only [rbZipperRootPtr, rbZipperPar, RbPtrZipperOwn, RbNodeFieldsOwn]
      v4_blk_cond
      · intro _
        v4_blk_br
        refine Entails.trans ?_
          (treeRemove_move_y_blk16_wp (yctx := yctx) (zctx := []) (yL := yL) (yR := yR)
            hEntries hAllNe hYrCwf hYrBh hRedNull hZCwf hZBh hW hXNull hRet)
        dsimp only [rbZipperRootPtr, rbZipperPar, RbPtrZipperOwn, RbNodeFieldsOwn]
        sep_perm
      · intro hf; simp at hf
  | cons sz zrest =>
      cases sz with
      | left p pB pD pR =>
          dsimp only [rbZipperRootPtr, rbZipperPar, RbPtrStep.nodePtr]
          rw [rbPtrZipperOwn_cons_eq]
          dsimp only [RbPtrStepOwn, RbNodeFieldsOwn, RbPtrStep.nodePtr]
          v4_blk_cond
          · intro _
            v4_blk_br
            refine Entails.trans ?_
              (treeRemove_move_y_blk16_wp (yctx := yctx) (zctx := .left p pB pD pR :: zrest)
                (yL := yL) (yR := yR)
                hEntries hAllNe hYrCwf hYrBh hRedNull hZCwf hZBh hW hXNull hRet)
            dsimp only [rbZipperRootPtr, rbZipperPar, RbPtrStep.nodePtr]
            rw [rbPtrZipperOwn_cons_eq]
            dsimp only [RbPtrStepOwn, RbNodeFieldsOwn, RbPtrStep.nodePtr]
            sep_perm
          · intro hf; simp at hf
      | right p pB pD pL =>
          have hne_pl :
              (ptsTo endNode .full (Arm64.leBytes64 (rbZipperRootPtr p zrest)) ∗
                RbPtrZipperOwn pay endNode z (.right p pB pD pL :: zrest) ∗
                RbNodeFieldsOwn pay z zlN (rbZipperRootPtr yr.rootPtr yctx) p zB zData ∗
                RbPtrTreeOwn pay z (.node zlN zlB zlD zlL zlR) ∗
                RbNodeFieldsOwn pay y yL yR yP yB yData ∗
                RbPtrZipperOwn pay z yr.rootPtr yctx ∗
                RbPtrTreeOwn pay (rbZipperPar z yctx) yr) ⊢ ⌜z ≠ pL.rootPtr⌝ := by
            cases pL with
            | empty =>
                exact Entails.trans (sepConj_elim_right _ _)
                  (Entails.trans (sepConj_elim_right _ _)
                    (Entails.trans (sepConj_elim_left _ _) rbNodeFieldsOwn_ne_zero))
            | node ln lb ld ll lr =>
                refine entails_ne_node_root (pay := pay) (p := z) (w := zlN) (par := p)
                  (n := ln) (b := lb) (a := ld) (l := ll) (r := lr) ?_
                  fun hne => Entails.trans (affine_elim _) (pure_intro hne)
                refine Entails.trans (sepConj_elim_right _ _) ?_
                rw [rbPtrZipperOwn_cons_eq]
                dsimp only [RbPtrStepOwn]
                exact Entails.trans
                  (sepConj_mono
                    (Entails.trans (sepConj_elim_left _ _) (sepConj_elim_right _ _))
                    (Entails.trans (sepConj_elim_left _ _) rbNodeFieldsOwn_ptsTo8))
                  (by rw [sepConj_comm]; exact Entails.refl _)
          refine entails_pure_of hne_pl fun hne => ?_
          dsimp only [rbZipperRootPtr, rbZipperPar, RbPtrStep.nodePtr]
          rw [rbPtrZipperOwn_cons_eq]
          dsimp only [RbPtrStepOwn, RbNodeFieldsOwn, RbPtrStep.nodePtr]
          v4_blk_cond
          · intro ht; exact absurd (beq_iff_eq.mp ht) hne
          · intro _
            v4_blk_br
            refine Entails.trans ?_
              (treeRemove_move_y_blk16_wp (yctx := yctx) (zctx := .right p pB pD pL :: zrest)
                (yL := yL) (yR := yR)
                hEntries hAllNe hYrCwf hYrBh hRedNull hZCwf hZBh hW hXNull hRet)
            dsimp only [rbZipperRootPtr, rbZipperPar, RbPtrStep.nodePtr]
            rw [rbPtrZipperOwn_cons_eq]
            dsimp only [RbPtrStepOwn, RbNodeFieldsOwn, RbPtrStep.nodePtr]
            sep_perm

/-! ## 5. Blocks 3..12 When `y ≠ z` & Block 2 (`__tree_min` Descent) -/

private theorem treeRemove_splice_ne_blk3_wp {α : Type}
    {pay : BitVec 64 → α → SepProp}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {post tailPost : List Val → SepProp}
    {endNode z y : BitVec 64} {zB yB : Bool} {zData yData : α}
    {zlN : BitVec 64} {zlB : Bool} {zlD : α} {zlL zlR yr : RbPtrTree α}
    {yctx zctx : List (RbPtrStep α)} {bhY : Nat}
    {remEntries : List (BitVec 64 × α)}
    (hAllLeft : RbZipperAllLeft yctx)
    (hEntries : rbPlugEntries zctx ((RbPtrTree.node zlN zlB zlD zlL zlR).toEntries ++
      (rbPlugZipper yctx (.node y yB yData .empty yr)).toEntries) = remEntries)
    (hAllNe : ∀ e ∈ remEntries, e.1 ≠ endNode)
    (hYCwf : (RbPtrTree.node y yB yData .empty yr).ColorWf)
    (hYBh : (RbPtrTree.node y yB yData .empty yr).blackHeight? = some bhY)
    (hFullCwf : RbZipperColorWf (yctx ++ .right z zB zData (.node zlN zlB zlD zlL zlR) :: zctx))
    (hFullBh : RbZipperBh (yctx ++ .right z zB zData (.node zlN zlB zlD zlL zlR) :: zctx) bhY)
    (hRet : (RbRemTreePost pay endNode remEntries ∗ RbUnlinkedNodeOwn pay z zData) ⊢ post []) :
    (let zl := RbPtrTree.node zlN zlB zlD zlL zlR
     let sZ := RbPtrStep.right z zB zData zl
     ptsTo endNode .full (Arm64.leBytes64 (rbZipperRootPtr z zctx)) ∗
     RbPtrZipperOwn pay endNode y (yctx ++ sZ :: zctx) ∗
     RbPtrTreeOwn pay (rbZipperPar endNode (yctx ++ sZ :: zctx))
       (.node y yB yData .empty yr)) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg treeRemove_l2 ab post tailPost onExit
        3 [.int .w64 (rbZipperRootPtr z zctx), .int .w64 z, .int .w64 y] := by
  dsimp only
  let zl := RbPtrTree.node zlN zlB zlD zlL zlR
  let sZ := RbPtrStep.right z zB zData zl
  let sNew := RbPtrStep.right y zB yData zl
  rcases rbPtrTree_blackHeight?_node_inv hYBh with ⟨bc, hEmptyBh, hYrBh, hBhYEq⟩
  dsimp only [RbPtrTree.blackHeight?] at hEmptyBh
  injection hEmptyBh with hbc; subst hbc
  simp only [Nat.zero_add] at hBhYEq; subst hBhYEq
  rcases hYCwf with ⟨hYRed, _, hYrCwf⟩
  have hRedNull : yB = false → yr.isBlackRoot = true := fun h => (hYRed h).2
  have hNewCwf : RbZipperColorWf (yctx ++ sNew :: zctx) :=
    rbZipperColorWf_replace_step sZ sNew zctx rfl rfl yctx hFullCwf
  have hNewBh : RbZipperBh (yctx ++ sNew :: zctx) (if yB then 1 else 0) :=
    rbZipperBh_replace_step sZ sNew zctx rfl rfl yctx _ hFullBh
  have hNewEntries : (rbPlugZipper (yctx ++ sNew :: zctx) yr).toEntries = remEntries := by
    rw [rbPlugZipper_toEntries_eq, rbPlugEntries_append]
    dsimp only [sNew, rbPlugEntries]
    rw [rbPlugZipper_toEntries_eq] at hEntries
    have hLeft := rbPlugEntries_allLeft_cons yctx hAllLeft (y, yData) yr.toEntries
    have hYEnt : (RbPtrTree.node y yB yData .empty yr).toEntries = (y, yData) :: yr.toEntries := by
      simp [RbPtrTree.toEntries]
    rw [hYEnt, hLeft] at hEntries
    rw [List.append_assoc, List.singleton_append]
    exact hEntries
  -- Continuation at block 7 (shared between yr = .empty and yr = .node)
  have hBlk7 : ∀ (xIsNull : BitVec 64),
      ((yr = .empty → xIsNull = 1#64) ∧ (yr ≠ .empty → xIsNull = 0#64)) →
      (ptsTo endNode .full (Arm64.leBytes64 (rbZipperRootPtr z zctx)) ∗
        RbPtrZipperOwn pay endNode y (yctx ++ sZ :: zctx) ∗
        RbNodeFieldsOwn pay y 0#64 yr.rootPtr (rbZipperPar z yctx) yB yData ∗
        RbPtrTreeOwn pay (rbZipperPar z yctx) yr) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg treeRemove_l2 ab post tailPost onExit
        7 [.int .w64 (rbZipperRootPtr z zctx), .int .w64 z,
           .int .w64 y, .int .w64 yr.rootPtr, .int .w64 xIsNull,
           .int .w64 (rbZipperPar z yctx)] := by
    intro xIsNull hXNull
    cases yctx with
    | nil =>
        have hne_yz :
            (ptsTo endNode .full (Arm64.leBytes64 (rbZipperRootPtr z zctx)) ∗
              RbPtrZipperOwn pay endNode y ([] ++ sZ :: zctx) ∗
              RbNodeFieldsOwn pay y 0#64 yr.rootPtr z yB yData ∗
              RbPtrTreeOwn pay z yr) ⊢ ⌜y ≠ zlN ∧ y ≠ z⌝ := by
          refine entails_ne_node_root (pay := pay) (p := y) (w := 0#64) (par := z)
            (n := zlN) (b := zlB) (a := zlD) (l := zlL) (r := zlR) ?_ fun hne1 => ?_
          · refine Entails.trans (sepConj_elim_right _ _) ?_
            dsimp only [List.nil_append]
            rw [rbPtrZipperOwn_cons_eq]
            dsimp only [sZ, zl, RbPtrStepOwn]
            exact Entails.trans
              (sepConj_mono
                (Entails.trans (sepConj_elim_left _ _) (sepConj_elim_right _ _))
                (Entails.trans (sepConj_elim_left _ _) rbNodeFieldsOwn_ptsTo8))
              (by sep_perm)
          · refine entails_ptsTo_full_ne (p1 := y) (p2 := z)
              (bs1 := Arm64.leBytes64 0#64) (bs2 := Arm64.leBytes64 zlN)
              (by simp [Arm64.leBytes64]) (by simp [Arm64.leBytes64]) ?_ fun hne2 =>
                Entails.trans (affine_elim _) (pure_intro ⟨hne1, hne2⟩)
            refine Entails.trans (sepConj_elim_right _ _) ?_
            dsimp only [List.nil_append]
            rw [rbPtrZipperOwn_cons_eq]
            dsimp only [sZ, zl, RbPtrStepOwn]
            exact Entails.trans
              (sepConj_mono
                (Entails.trans (sepConj_elim_left _ _)
                  (Entails.trans (sepConj_elim_left _ _) rbNodeFieldsOwn_ptsTo8))
                (Entails.trans (sepConj_elim_left _ _) rbNodeFieldsOwn_ptsTo8))
              (by sep_perm)
        refine entails_pure_of hne_yz fun ⟨hne1, hne2⟩ => ?_
        dsimp only [List.nil_append, rbZipperPar]
        rw [rbPtrZipperOwn_cons_eq]
        dsimp only [RbPtrStepOwn, RbNodeFieldsOwn, sZ, zl, RbPtrTree.rootPtr]
        v4_blk_cond
        · intro ht; exact absurd (beq_iff_eq.mp ht) hne1
        · intro _
          v4_blk_br
          v4_blk_cond
          · intro ht; exact absurd (beq_iff_eq.mp ht) hne2
          · intro _
            refine Entails.trans ?_
              (treeRemove_move_y_blk13_wp (yctx := []) (zctx := zctx)
                (yL := 0#64) (yR := yr.rootPtr) (yP := z) (wPtr := zlN) (xIsNull := xIsNull)
                hNewEntries hAllNe hYrCwf hYrBh hRedNull hNewCwf hNewBh
                (fun s' rest' h => by injection h with hs; subst hs; rfl) hXNull hRet)
            dsimp only [rbZipperRootPtr, rbZipperPar, RbPtrZipperOwn, RbNodeFieldsOwn, zl]
            sep_perm
    | cons sy yrest =>
        cases sy with
        | right _ _ _ _ => exact absurd hAllLeft False.elim
        | left yp ypB ypD ySib =>
            have hne_all :
                (ptsTo endNode .full (Arm64.leBytes64 (rbZipperRootPtr z zctx)) ∗
                  RbPtrZipperOwn pay endNode y ((.left yp ypB ypD ySib :: yrest) ++ sZ :: zctx) ∗
                  RbNodeFieldsOwn pay y 0#64 yr.rootPtr yp yB yData ∗
                  RbPtrTreeOwn pay yp yr) ⊢ ⌜y ≠ rbZipperRootPtr z zctx ∧ y ≠ z⌝ := by
              refine entails_ne_zipper_rootPtr (p := y) (w := 0#64)
                (s1 := .left yp ypB ypD ySib) (rest := yrest ++ sZ :: zctx)
                (Entails.trans (sepConj_elim_right _ _)
                  (Entails.trans
                    (sepConj_mono (Entails.refl _) (Entails.trans (sepConj_elim_left _ _) rbNodeFieldsOwn_ptsTo8))
                    (by rw [sepConj_comm]; exact Entails.refl _)))
                fun _ hne1 => ?_
              have hne1' : y ≠ rbZipperRootPtr z zctx := by
                dsimp only [rbZipperRootPtr] at hne1
                rw [rbZipperRootPtr_append_cons] at hne1
                exact hne1
              refine entails_ptsTo_full_ne (p1 := y) (p2 := z)
                (bs1 := Arm64.leBytes64 0#64) (bs2 := Arm64.leBytes64 zlN)
                (by simp [Arm64.leBytes64]) (by simp [Arm64.leBytes64]) ?_ fun hne2 =>
                  Entails.trans (affine_elim _) (pure_intro ⟨hne1', hne2⟩)
              refine Entails.trans (sepConj_elim_right _ _) ?_
              rw [rbPtrZipperOwn_append_cons,
                  rbPtrZipperOwn_cons_eq pay endNode _ sZ zctx]
              dsimp only [sZ, zl, RbPtrStepOwn]
              exact Entails.trans
                (sepConj_mono
                  (Entails.trans (sepConj_elim_right _ _)
                    (Entails.trans (sepConj_elim_left _ _)
                      (Entails.trans (sepConj_elim_left _ _) rbNodeFieldsOwn_ptsTo8)))
                  (Entails.trans (sepConj_elim_left _ _) rbNodeFieldsOwn_ptsTo8))
                (by sep_perm)
            refine entails_pure_of hne_all fun ⟨hne1, hne2⟩ => ?_
            rw [rbPtrZipperOwn_append_cons,
                rbPtrZipperOwn_cons_eq pay sZ.nodePtr y (.left yp ypB ypD ySib) yrest,
                rbPtrZipperOwn_cons_eq pay endNode _ sZ zctx]
            dsimp only [rbZipperPar, RbPtrStepOwn, RbNodeFieldsOwn, sZ, zl, RbPtrTree.rootPtr]
            v4_blk_cond
            · intro _
              v4_blk_cond
              · intro ht; exact absurd (beq_iff_eq.mp ht) hne1
              · intro _
                v4_blk_br
                v4_blk_cond
                · intro ht; exact absurd (beq_iff_eq.mp ht) hne2
                · intro _
                  refine Entails.trans ?_
                    (treeRemove_move_y_blk13_wp
                      (yctx := .left yp ypB ypD ySib :: yrest) (zctx := zctx)
                      (yL := 0#64) (yR := yr.rootPtr) (yP := yp) (wPtr := ySib.rootPtr)
                      (xIsNull := xIsNull)
                      hNewEntries hAllNe hYrCwf hYrBh hRedNull hNewCwf hNewBh
                      (fun s' rest' h => by injection h with hs; subst hs; rfl) hXNull hRet)
                  have hZrEq : rbZipperRootPtr y (.left yp ypB ypD ySib :: yrest) =
                      rbZipperRootPtr yr.rootPtr (.left yp ypB ypD ySib :: yrest) :=
                    rbZipperRootPtr_cons_eq y yr.rootPtr (.left yp ypB ypD ySib) yrest
                  rw [hZrEq, rbPtrZipperOwn_cons_eq pay z yr.rootPtr (.left yp ypB ypD ySib) yrest]
                  dsimp only [rbZipperPar, RbPtrStepOwn, RbNodeFieldsOwn, zl]
                  sep_perm
            · intro hf; simp at hf
  -- Execute block 3 + block 4/6 depending on yr
  rw [rbZipperPar_append_cons]
  cases yr with
  | empty =>
      dsimp only [RbPtrTreeOwn, RbNodeFieldsOwn, RbPtrTree.rootPtr]
      v4_blk_cond
      · intro ht; exact absurd ht (by decide)
      · intro _
        v4_blk_br
        refine Entails.trans ?_ (hBlk7 1#64 ⟨fun _ => rfl, fun h => absurd rfl h⟩)
        dsimp only [RbPtrTreeOwn, RbNodeFieldsOwn, RbPtrTree.rootPtr]
        sep_perm
  | node rN rB rD rL rR =>
      refine entails_pure_of
        (Entails.trans (sepConj_elim_right _ _)
          (Entails.trans (sepConj_elim_right _ _)
            (by rw [rbPtrTreeOwn_node_eq]
                exact Entails.trans (sepConj_elim_right _ _)
                  (Entails.trans (sepConj_elim_right _ _) rbPtrTreeOwn_node_ne_zero))))
        fun hne => ?_
      dsimp only [RbPtrTreeOwn, RbNodeFieldsOwn, RbPtrTree.rootPtr]
      v4_blk_cond
      · intro _
        v4_blk_br
        refine Entails.trans ?_ (hBlk7 0#64 ⟨(fun h => nomatch h), fun _ => rfl⟩)
        dsimp only [RbPtrTreeOwn, RbNodeFieldsOwn, RbPtrTree.rootPtr]
        sep_perm
      · intro hf; simp [bne_iff_ne.mpr hne] at hf

private theorem treeRemove_min_blk2_wp {α : Type}
    {pay : BitVec 64 → α → SepProp}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {post tailPost : List Val → SepProp}
    {endNode z : BitVec 64} {zB : Bool} {zData : α}
    {zlN : BitVec 64} {zlB : Bool} {zlD : α} {zlL zlR : RbPtrTree α}
    {zctx : List (RbPtrStep α)} {remEntries : List (BitVec 64 × α)}
    (cur : RbPtrTree α) :
    ∀ {yn : BitVec 64} {yB : Bool} {yD : α} {yl yr : RbPtrTree α}
      (yctx : List (RbPtrStep α)) (bhCur : Nat),
      cur = .node yn yB yD yl yr →
      RbZipperAllLeft yctx →
      rbPlugEntries zctx ((RbPtrTree.node zlN zlB zlD zlL zlR).toEntries ++
        (rbPlugZipper yctx cur).toEntries) = remEntries →
      (∀ e ∈ remEntries, e.1 ≠ endNode) →
      cur.ColorWf →
      cur.blackHeight? = some bhCur →
      RbZipperColorWf (yctx ++ .right z zB zData (.node zlN zlB zlD zlL zlR) :: zctx) →
      RbZipperBh (yctx ++ .right z zB zData (.node zlN zlB zlD zlL zlR) :: zctx) bhCur →
      RbZipperCompat (yctx ++ .right z zB zData (.node zlN zlB zlD zlL zlR) :: zctx) cur.isBlackRoot →
      ((RbRemTreePost pay endNode remEntries ∗ RbUnlinkedNodeOwn pay z zData) ⊢ post []) →
      (let zl := RbPtrTree.node zlN zlB zlD zlL zlR
       let sZ := RbPtrStep.right z zB zData zl
       ptsTo endNode .full (Arm64.leBytes64 (rbZipperRootPtr z zctx)) ∗
       RbPtrZipperOwn pay endNode yn (yctx ++ sZ :: zctx) ∗
       RbPtrTreeOwn pay (rbZipperPar endNode (yctx ++ sZ :: zctx)) cur) ⊢
        wpBlockTerm arm64V4Arch .erased envCtx cfg treeRemove_l2 ab post tailPost onExit
          2 [.int .w64 (rbZipperRootPtr z zctx), .int .w64 z, .int .w64 yn] := by
  induction cur with
  | empty => intro _ _ _ _ _ _ _ h; exact nomatch h
  | node cn cB cD cl cr ihl _ =>
      intro yn yB yD yl yr yctx bhCur hEq hAllLeft hEntries hAllNe hCwf hBh hZCwf hZBh hCompat hRet
      injection hEq with hyn hyB hyD hyl hyr
      subst hyn; subst hyB; subst hyD; subst hyl; subst hyr
      cases cl with
      | empty =>
          dsimp only [RbPtrTreeOwn, RbNodeFieldsOwn, RbPtrTree.rootPtr]
          v4_blk_cond
          · intro ht; exact absurd ht (by decide)
          · intro _
            refine Entails.trans ?_
              (treeRemove_splice_ne_blk3_wp hAllLeft hEntries hAllNe hCwf hBh hZCwf hZBh hRet)
            dsimp only [RbPtrTreeOwn, RbNodeFieldsOwn, RbPtrTree.rootPtr]
            sep_perm
      | node ln lB lD ll lr =>
          rcases rbZipper_step_down_left hCwf hBh hZCwf hZBh hCompat with
            ⟨bc, hlBh, _, _, hlCwf, hLCwf, hLBh, hLCompat⟩
          refine entails_pure_of
            (Entails.trans (sepConj_elim_right _ _)
              (Entails.trans (sepConj_elim_right _ _)
                (by rw [rbPtrTreeOwn_node_eq]
                    exact Entails.trans (sepConj_elim_right _ _)
                      (Entails.trans (sepConj_elim_left _ _) rbPtrTreeOwn_node_ne_zero))))
            fun hne => ?_
          dsimp only [RbPtrTreeOwn, RbNodeFieldsOwn, RbPtrTree.rootPtr]
          v4_blk_cond
          · intro _
            refine Entails.trans ?_
              (ihl (.left cn cB cD cr :: yctx) bc rfl hAllLeft hEntries hAllNe
                hlCwf hlBh hLCwf hLBh hLCompat hRet)
            dsimp only [List.cons_append, rbZipperPar]
            rw [rbPtrZipperOwn_cons_eq pay endNode ln (.left cn cB cD cr)
              (yctx ++ RbPtrStep.right z zB zData (RbPtrTree.node zlN zlB zlD zlL zlR) :: zctx)]
            dsimp only [RbPtrStepOwn, RbPtrTreeOwn, RbNodeFieldsOwn, RbPtrTree.rootPtr]
            sep_perm
          · intro hf; simp [bne_iff_ne.mpr hne] at hf

end RemoveHelpers

/-! ## 6. Exported Top-Level Theorem (`treeRemove_wpFnTerm`) -/

public section

/-- ProofLib V4 `.erased` `wpFnTerm` verification of `treeRemove_l2`
    (`std::__1::__tree_remove<__tree_node_base<void*>*>`), parametric over
    arbitrary payload predicate `pay : BitVec 64 → α → SepProp` and any focused node `z`. -/
theorem treeRemove_wpFnTerm {α : Type}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    (pay : BitVec 64 → α → SepProp)
    (endNode z : BitVec 64) (zB : Bool) (zData : α)
    (zl zr : Pure.RbPtrTree α) (zctx : List (Pure.RbPtrStep α)) (bhZ : Nat)
    (hend : Pure.RbEndNodeWf endNode)
    (hz_cwf : (Pure.RbPtrTree.node z zB zData zl zr).ColorWf)
    (hz_bh : (Pure.RbPtrTree.node z zB zData zl zr).blackHeight? = some bhZ)
    (hzctx_cwf : Pure.RbZipperColorWf zctx)
    (hzctx_bh : Pure.RbZipperBh zctx bhZ)
    (hz_compat : Pure.RbZipperCompat zctx zB)
    (hallNe : (Pure.rbPlugZipper zctx (.node z zB zData zl zr)).AllPtrsNe endNode) :
    let zNode := Pure.RbPtrTree.node z zB zData zl zr
    let refTree := Pure.rbPlugZipper zctx zNode
    let remEntries := Pure.rbPlugEntries zctx (zl.toEntries ++ zr.toEntries)
    (ptsTo endNode .full (Arm64.leBytes64 refTree.rootPtr) ∗
     RbPtrZipperOwn pay endNode z zctx ∗
     RbPtrTreeOwn pay (Pure.rbZipperPar endNode zctx) zNode) ⊢
    wpFnTerm arm64V4Arch .erased envCtx cfg treeRemove_l2 ab
      (fun _ => |==> RbRemPost pay endNode z zData remEntries)
      (fun _ => |==> RbRemPost pay endNode z zData remEntries)
      onExit
      [.int .w64 (Pure.rbPlugZipper zctx (.node z zB zData zl zr)).rootPtr, .int .w64 z] := by
  let _ := hend
  dsimp only [wpFnTerm]
  rw [show treeRemove_l2.entry = 0 from rfl, rbPlugZipper_rootPtr]
  dsimp only [RbPtrTree.rootPtr]
  have hAllNe : ∀ e ∈ rbPlugEntries zctx (zl.toEntries ++ zr.toEntries), e.1 ≠ endNode :=
    remEntries_allNe hallNe
  have hRet :
      (RbRemTreePost pay endNode (rbPlugEntries zctx (zl.toEntries ++ zr.toEntries)) ∗
        RbUnlinkedNodeOwn pay z zData) ⊢
      (|==> RbRemPost pay endNode z zData (rbPlugEntries zctx (zl.toEntries ++ zr.toEntries))) :=
    Entails.trans (by unfold RbRemPost; sep_perm) (bupd_intro _)
  cases zl with
  | empty =>
      rcases rbPtrTree_blackHeight?_node_inv hz_bh with ⟨bc, hEmptyBh, hZrBh, hBhZEq⟩
      dsimp only [RbPtrTree.blackHeight?] at hEmptyBh
      injection hEmptyBh with hbc; subst hbc
      simp only [Nat.zero_add] at hBhZEq; subst hBhZEq
      rcases hz_cwf with ⟨hZRed, _, hZrCwf⟩
      have hRedNull : zB = false → zr.isBlackRoot = true := fun h => (hZRed h).2
      have hEnt : (rbPlugZipper zctx zr).toEntries =
          rbPlugEntries zctx (RbPtrTree.empty.toEntries ++ zr.toEntries) := by
        rw [rbPlugZipper_toEntries_eq]; rfl
      cases zr with
      | empty =>
          dsimp only [RbPtrTreeOwn, RbNodeFieldsOwn, RbPtrTree.rootPtr]
          v4_blk_cond
          · intro _
            v4_blk_cond
            · intro ht; exact absurd ht (by decide)
            · intro _
              v4_blk_br
              refine Entails.trans ?_
                (treeRemove_splice_eq_blk7_wp (zL := 0#64) (zR := 0#64) (x := .empty)
                  (xIsNull := 1#64) hEnt hAllNe hZrCwf hZrBh hRedNull hzctx_cwf hzctx_bh
                  ⟨fun _ => rfl, fun h => absurd rfl h⟩ hRet)
              dsimp only [RbPtrTreeOwn, RbNodeFieldsOwn, RbPtrTree.rootPtr]
              sep_perm
          · intro hf; exact absurd hf (by decide)
      | node rN rB rD rL rR =>
          refine entails_pure_of
            (Entails.trans (sepConj_elim_right _ _)
              (Entails.trans (sepConj_elim_right _ _)
                (by rw [rbPtrTreeOwn_node_eq]
                    exact Entails.trans (sepConj_elim_right _ _)
                      (Entails.trans (sepConj_elim_right _ _) rbPtrTreeOwn_node_ne_zero))))
            fun hne => ?_
          dsimp only [RbPtrTreeOwn, RbNodeFieldsOwn, RbPtrTree.rootPtr]
          v4_blk_cond
          · intro _
            v4_blk_cond
            · intro _
              v4_blk_br
              refine Entails.trans ?_
                (treeRemove_splice_eq_blk7_wp (zL := 0#64) (zR := rN) (x := .node rN rB rD rL rR)
                  (xIsNull := 0#64) hEnt hAllNe hZrCwf hZrBh hRedNull hzctx_cwf hzctx_bh
                  ⟨(fun h => nomatch h), fun _ => rfl⟩ hRet)
              dsimp only [RbPtrTreeOwn, RbNodeFieldsOwn, RbPtrTree.rootPtr]
              sep_perm
            · intro hf; simp [bne_iff_ne.mpr hne] at hf
          · intro hf; exact absurd hf (by decide)
  | node zlN zlB zlD zlL zlR =>
      refine entails_pure_of
        (Entails.trans (sepConj_elim_right _ _)
          (Entails.trans (sepConj_elim_right _ _)
            (by rw [rbPtrTreeOwn_node_eq]
                exact Entails.trans (sepConj_elim_right _ _)
                  (Entails.trans (sepConj_elim_left _ _) rbPtrTreeOwn_node_ne_zero))))
        fun hneL => ?_
      cases zr with
      | empty =>
          rcases rbPtrTree_blackHeight?_node_inv hz_bh with ⟨bc, hZlBh, hEmptyBh, hBhZEq⟩
          dsimp only [RbPtrTree.blackHeight?] at hEmptyBh
          injection hEmptyBh with hbc; subst hbc
          simp only [Nat.zero_add] at hBhZEq; subst hBhZEq
          rcases hz_cwf with ⟨hZRed, hZlCwf, _⟩
          have hRedNull : zB = false → (RbPtrTree.node zlN zlB zlD zlL zlR).isBlackRoot = true :=
            fun h => (hZRed h).1
          have hEnt : (rbPlugZipper zctx (.node zlN zlB zlD zlL zlR)).toEntries =
              rbPlugEntries zctx ((RbPtrTree.node zlN zlB zlD zlL zlR).toEntries ++
                RbPtrTree.empty.toEntries) := by
            rw [rbPlugZipper_toEntries_eq]; simp [RbPtrTree.toEntries]
          dsimp only [RbPtrTreeOwn, RbNodeFieldsOwn, RbPtrTree.rootPtr]
          v4_blk_cond
          · intro ht; exact absurd (beq_iff_eq.mp ht) hneL
          · intro _
            v4_blk_cond
            · intro _
              v4_blk_br
              v4_blk_br
              refine Entails.trans ?_
                (treeRemove_splice_eq_blk7_wp (zL := zlN) (zR := 0#64)
                  (x := .node zlN zlB zlD zlL zlR) (xIsNull := 0#64)
                  hEnt hAllNe hZlCwf hZlBh hRedNull hzctx_cwf hzctx_bh
                  ⟨(fun h => nomatch h), fun _ => rfl⟩ hRet)
              dsimp only [RbPtrTreeOwn, RbNodeFieldsOwn, RbPtrTree.rootPtr]
              sep_perm
            · intro hf; exact absurd hf (by decide)
      | node zrN zrB zrD zrL zrR =>
          rcases rbZipper_step_down_right hz_cwf hz_bh hzctx_cwf hzctx_bh hz_compat with
            ⟨bc, _, hZrBh, _, hZrCwf, hRCwf, hRBh, hRCompat⟩
          refine entails_pure_of
            (Entails.trans (sepConj_elim_right _ _)
              (Entails.trans (sepConj_elim_right _ _)
                (by rw [rbPtrTreeOwn_node_eq]
                    exact Entails.trans (sepConj_elim_right _ _)
                      (Entails.trans (sepConj_elim_right _ _) rbPtrTreeOwn_node_ne_zero))))
            fun hneR => ?_
          dsimp only [RbPtrTreeOwn, RbNodeFieldsOwn, RbPtrTree.rootPtr]
          v4_blk_cond
          · intro ht; exact absurd (beq_iff_eq.mp ht) hneL
          · intro _
            v4_blk_cond
            · intro ht; exact absurd (beq_iff_eq.mp ht) hneR
            · intro _
              refine Entails.trans ?_
                (treeRemove_min_blk2_wp (zlN := zlN) (zlB := zlB) (zlD := zlD)
                  (zlL := zlL) (zlR := zlR) (zctx := zctx) (.node zrN zrB zrD zrL zrR)
                  [] bc rfl trivial rfl hAllNe hZrCwf hZrBh hRCwf hRBh hRCompat hRet)
              dsimp only [List.nil_append, rbZipperPar]
              rw [rbPtrZipperOwn_cons_eq pay endNode zrN
                (RbPtrStep.right z zB zData (RbPtrTree.node zlN zlB zlD zlL zlR)) zctx]
              dsimp only [RbPtrStepOwn, RbPtrTreeOwn, RbNodeFieldsOwn, RbPtrTree.rootPtr]
              sep_perm

end

end VerifiedLibraries.Libcxx
