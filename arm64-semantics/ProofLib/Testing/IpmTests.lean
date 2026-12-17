/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import ProofLib.IPM

/-!
# Deterministic Iris Proof Mode Regression & Scaling Tests (`ProofLib.Testing.IpmTests`)

Covers:
1. Intro/destruct patterns (`pure x`, `pers h`, `h`, `[h1, h2]`, `⟨pure x, pure h, h2⟩`, `(h1 | h2)`, `mod h`, `_`).
2. Connectives (`ipm goal exists`, `ipm goal split`, `ipm goal left`/`right`, `ipm goal pure`, `ipm goal exact`, `ipm goal assumption`).
3. Modalities (`ipm update`, `ipm update intro` on `|==>`, `ptsToUninit`, `ExecAt`, `WpAt`).
4. Byte-slice focusing (`ptsTo_slice*` + closing wand `ipm goal apply hyp`) and `SpatialPlanner` sub-slice framing (`ipm frame!`).
5. `O(n log n)` 60-atom deterministic framing scaling under tight heartbeats.
6. Negative `#guard_msgs` tests verifying clean error messages.
-/

set_option autoImplicit false

namespace AtomSep.Testing.IpmTests

open Arm64 Arm64.Process AtomSep AtomSep.IPM

/-- 1. Existentials, pure facts, persistent atoms, and deterministic `ipm frame!`. -/
theorem test_exists_pure_pers_frame (P Q R : SepProp) [SepPersistent R] :
    ((∃ₛ n : Nat, ⌜n = 42⌝ ∗ P ∗ R) ∗ Q) ⊢
      (R ∗ ∃ₛ m : Nat, ⌜m + 1 = 43⌝ ∗ Q ∗ P ∗ R) := by
  ipm intro [⟨pure n, pure hn, hp, pers hr⟩, hq]
  ipm frame
  ipm goal exists n
  ipm frame!

/-- 2. Disjunction elimination & introduction. -/
theorem test_disj (P Q R : SepProp) :
    ((P ∨ₛ Q) ∗ R) ⊢ ((R ∗ Q) ∨ₛ (R ∗ P)) := by
  ipm intro [(hp | hq), hr]
  · ipm goal right; ipm frame
  · ipm goal left; ipm frame

/-- 3. Wand introduction, specialization, and application. -/
theorem test_wand_forall (P : Nat → SepProp) (Q : SepProp) :
    ((∀ₛ n : Nat, P n -∗ Q) ∗ P 7) ⊢ Q := by
  ipm intro [hw, hp]
  ipm have hw from hyp hw with [val 7]
  ipm goal apply hyp hw
  ipm goal exact hp

/-- 4. Persistent hypothesis duplication across `ipm goal split left` / `right`. -/
theorem test_pers_split (C P Q : SepProp) [SepPersistent C] :
    (C ∗ P ∗ Q) ⊢ ((C ∗ P) ∗ (C ∗ Q)) := by
  ipm intro [pers hc, hp, hq]
  ipm goal split left [hp]
  · ipm frame
  · ipm frame

/-- 5. Basic update modality (`|==>`) elimination via `mod` pattern on both `|==>` and `WpAt` goals. -/
theorem test_bupd_and_wpat (onExit : ProcessOutcome → Prop) (pc : BitVec 64)
    (P Q : SepProp) (post : BitVec 64 → SepProp)
    (hstep : (P ∗ Q) ⊢ WpAt onExit pc post) :
    ((|==> P) ∗ Q) ⊢ WpAt onExit pc post := by
  ipm intro [mod hp, hq]
  ipm goal apply by hstep
  ipm frame

/-- 6. External view-shift lemma (`ipm update ... by ptsTo_persist ...`) inside `|==>`. -/
theorem test_imod_external (addr : BitVec 64) (bs : List (BitVec 8)) (R : SepProp) :
    (ptsTo addr .full bs ∗ R) ⊢ |==> (ptsTo addr .discarded bs ∗ R) := by
  ipm intro [hbuf, hr]
  ipm update pers hro by ptsTo_persist addr .full bs
  ipm update intro
  ipm frame

/-- 7. `ipm update` on `ptsToUninit` under `WpAt` (`Reaches`). -/
theorem test_materialize_reaches (onExit : ProcessOutcome → Prop) (pc addr : BitVec 64)
    (P : SepProp) (post : BitVec 64 → SepProp)
    (h : ∀ bs : List (BitVec 8), bs.length = 8 → (ptsTo addr .full bs ∗ P) ⊢ WpAt onExit pc post) :
    Reaches onExit pc (ptsToUninit addr 8 ∗ P) post := by
  ipm intro [hu, hp]
  ipm update exists bs, [pure hlen, hbuf] from hyp hu
  ipm goal apply by h bs hlen
  ipm frame

/-- 8. Byte-slice `ptsTo_slice` + closing wand restoration (no manual `ptsTo_append` arithmetic!). -/
theorem test_ifocus_zipper (base : BitVec 64) (bs bsNew : List (BitVec 8))
    (hlen : 8 ≤ bs.length) (hlenNew : bsNew.length = 4)
    (hupd : ptsTo (base + 2#64) .full ((bs.drop 2).take 4) ⊢ ptsTo (base + 2#64) .full bsNew) :
    ptsTo base .full bs ⊢
      ptsTo base .full (bs.take 2 ++ bsNew ++ bs.drop 6) := by
  ipm intro hbuf
  ipm have [hsub, hback] consuming hbuf by ptsTo_slice 2 4
  ipm have hsub' by hupd
  ipm have hback from hyp hback with [val bsNew]
  ipm goal apply hyp hback
  ipm goal split
  · exact hlenNew
  · ipm goal exact hsub'

/-- 9. `ipm frame!` with `SpatialPlanner` sub-slice carving. -/
theorem test_iframe_bang_subslice (base : BitVec 64) (bs : List (BitVec 8)) (hlen : bs.length = 16) :
    ptsTo base .full bs ⊢
      ptsTo (base + 4#64) .full ((bs.drop 4).take 8) ∗
      ptsTo base .full (bs.take 4) ∗
      ptsTo (base + 12#64) .full (bs.drop 12) := by
  ipm intro hbuf
  ipm frame!

/-- 10. 60-atom deterministic `O(n log n)` framing scaling test under tight heartbeats! -/
private def atomChain (f : Nat → SepProp) : Nat → SepProp
  | 0 => emp
  | n + 1 => f n ∗ atomChain f n

private def atomChainRev (f : Nat → SepProp) : Nat → SepProp
  | 0 => emp
  | n + 1 => atomChainRev f n ∗ f n

set_option maxHeartbeats 200000 in
theorem test_60_atom_scaling (f : Nat → SepProp) :
    atomChain f 60 ⊢ atomChainRev f 60 := by
  dsimp only [atomChain, atomChainRev]
  ipm enter
  ipm frame

-- 11. Negative `#guard_msgs` test: missing spatial hypothesis gives a clear error.
/-- error: IPM exact: hypothesis `missing` not found -/
#guard_msgs in
theorem test_neg_missing_hyp (P : SepProp) : P ⊢ P := by
  ipm intro hp
  ipm goal exact missing

-- 12. Negative `#guard_msgs` test: non-persistent hypothesis cannot be introduced into `pers`.
/--
error: IPM: hypothesis `H` of type `P` is not `□ _` and has no `SepPersistent` instance
-/
#guard_msgs in
theorem test_neg_non_pers (P : SepProp) : P ⊢ P := by
  ipm intro pers hp

/-- 13. Offset-0 `ptsTo_slice0`, `ptsTo_slice_ro`, wand specialization, `borrowing`, `ipm goal exact`, and `ipm ctx unfold` re-splitting. -/
private def bundledPers (P Q : SepProp) : SepProp := □ P ∗ □ Q

theorem test_ifocus_zero_and_iapplywand (base : BitVec 64) (bs bsNew : List (BitVec 8))
    (hlen : 4 ≤ bs.length) (hlenNew : bsNew.length = 4)
    (hupd : ptsTo base .full (bs.take 4) ⊢ ptsTo base .full bsNew) :
    ptsTo base .full bs ⊢ ptsTo base .full (bsNew ++ bs.drop 4) := by
  ipm intro hbuf
  ipm have [hpre, hback] consuming hbuf by ptsTo_slice0 4
  ipm have hpre' by hupd
  ipm have hback from hyp hback with [val bsNew]
  ipm goal apply hyp hback
  ipm goal split
  · exact hlenNew
  · ipm goal exact hpre'

theorem test_ifocusro_and_wand (base : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (hlen : 6 ≤ bs.length) :
    ptsTo base dq bs ⊢ ptsTo base dq bs := by
  ipm intro hbuf
  ipm have [hsub, hback] consuming hbuf by ptsTo_slice_ro 2 4
  ipm have hbuf' from hyp hback with [hyp hsub]
  ipm goal exact hbuf'

theorem test_ipure_nonconsuming (base : BitVec 64) (bs : List (BitVec 8)) :
    ptsTo base .full bs ⊢ (⌜bs.length ≤ 2 ^ 64⌝ ∗ ptsTo base .full bs) := by
  ipm intro hbuf
  ipm have pure hlen borrowing hbuf by ptsTo_length_le base .full bs
  ipm goal split left []
  · ipm goal pure; exact hlen
  · ipm goal exact hbuf

theorem test_iunfold_resplits_pers (P Q : SepProp) :
    □ bundledPers P Q ⊢ (Q ∗ P) := by
  ipm intro pers h
  ipm ctx unfold [bundledPers]
  ipm ctx norm
  ipm frame

theorem test_iexact_pers_hash (P : SepProp) :
    □ P ⊢ P := by
  ipm intro pers hp
  ipm goal exact hp

/-- 14. Wave 3.1 IPM polish: `ipm enter as`, `with [proof hp]`, persistent `borrowing`,
    multi-atom `ipm update ... consuming [h1, h2]`, and deferred `borrowing` elaboration. -/
theorem test_istart_as_pat (P Q : SepProp) :
    (P ∗ Q) ⊢ (Q ∗ P) := by
  ipm enter as [hp, hq]
  ipm frame

theorem test_ispecialize_pure_wand (base : BitVec 64) (bs bsNew : List (BitVec 8))
    (hlen : 4 ≤ bs.length) (hlenNew : bsNew.length = 4)
    (hupd : ptsTo base .full (bs.take 4) ⊢ ptsTo base .full bsNew) :
    ptsTo base .full bs ⊢ ptsTo base .full (bsNew ++ bs.drop 4) := by
  ipm enter as hbuf
  ipm have [hpre, hback] consuming hbuf by ptsTo_slice0 4
  ipm have hpre' by hupd
  ipm have hback from hyp hback with [val bsNew]
  ipm have hback from hyp hback with [proof hlenNew]
  ipm have hbuf' from hyp hback with [hyp hpre']
  ipm goal exact hbuf'

theorem test_ifocusro_pers (base : BitVec 64) (bs : List (BitVec 8)) (hlen : 6 ≤ bs.length) :
    □ ptsTo base .discarded bs ⊢
      (ptsTo (base + 2#64) .discarded ((bs.drop 2).take 4) ∗
       ptsTo base .discarded (bs.take 2)) := by
  ipm enter as pers hro
  ipm have pers hsub1 borrowing hro by ptsTo_slice_ro_pers 2 4
  ipm have pers hsub0 borrowing hro by ptsTo_slice_ro0_pers 2
  ipm frame

theorem test_imod_multi_atom (P1 P2 Q R : SepProp) (hvs : (P1 ∗ P2) ⊢ |==> Q) :
    (R ∗ P1 ∗ P2) ⊢ |==> (Q ∗ R) := by
  ipm enter as [hr, hp1, hp2]
  ipm update hq consuming [hp1, hp2] by hvs
  ipm update intro
  ipm frame

theorem test_ipure_deferred_elab (base : BitVec 64) (bs : List (BitVec 8)) :
    ptsTo base .full bs ⊢ (⌜bs.length ≤ 2 ^ 64⌝ ∗ ptsTo base .full bs) := by
  ipm enter as hbuf
  ipm have pure hlen borrowing hbuf by ptsTo_length_le _ _ _
  ipm goal split left []
  · ipm goal pure; exact hlen
  · ipm goal exact hbuf

/-- error: IPM specialize: `hp` is not `⌜φ⌝ -∗ R`, got `P` -/
#guard_msgs in
example (P : SepProp) (h : True) : P ⊢ P := by
  ipm enter as hp
  ipm have hp from hyp hp with [proof h]

/-- 15. Wave 3.2 IPM polish: `ptsTo_cons_eq`, and `ipm goal apply by (lem ... ?_)`. -/
theorem test_ptsTo_byte_ro_zero_and_cons (base : BitVec 64) (b : BitVec 8) (rest : List (BitVec 8))
    (hlen : rest.length + 1 ≤ 2 ^ 64) :
    ptsTo base .discarded (b :: rest) ⊢
      (ptsTo base .discarded [b] ∗ ptsTo (base + 1#64) .discarded rest) := by
  ipm enter as hbuf
  ipm have [hb, hrest] by EnvsEntails.ptsTo_cons_eq base .discarded b rest hlen
  ipm frame

theorem test_iapply_with_hole (P Q : SepProp) (h : ∀ (_ : True), P ⊢ Q) :
    P ⊢ Q := by
  ipm enter as hp
  ipm goal apply by h ?_
  · ipm goal exact hp
  · trivial

/-- Regression: `combine` must emit concrete `AtomSep.sepConj` (`∗`) rather than an unreduced
    `IpmLogic.sepConj` projection, so downstream `ipm have ... by` and `ipm goal exact` match directly. -/
theorem test_icombine_idestruct_iexact (P1 P2 Q : SepProp) (hlem : (P1 ∗ P2) ⊢ Q) :
    (P1 ∗ P2) ⊢ Q := by
  ipm enter as [h1, h2]
  ipm have h12 := combine [h1, h2]
  ipm have hq by hlem
  ipm goal exact hq

theorem test_icombine_iexact_direct (P1 P2 : SepProp) :
    (P1 ∗ P2) ⊢ (P1 ∗ P2) := by
  ipm enter as [h1, h2]
  ipm have h12 := combine [h1, h2]
  ipm goal exact h12

/-- Regression: `ipm exit` exits IPM mode so plain Lean rewrites (`rw [pers_emp, emp_sepConj]`)
    close the resulting entailment directly. -/
theorem test_istop_rw_emp_sepConj (P : SepProp) :
    P ⊢ P := by
  ipm enter as hp
  ipm exit
  rw [AtomSep.pers_emp, AtomSep.emp_sepConj]
  exact AtomSep.Entails.rfl

/-! ## 16. IPM Ergonomic Upgrades & Compression Tactics -/

/-- 16a. `ipm frame` / `ipm frame!` right-leaf persistent matching (plain & boxed). -/
theorem test_iframe_right_leaf_pers (P Q R : SepProp) [SepPersistent R] :
    (R ∗ P ∗ Q) ⊢ ((P ∗ R) ∗ (Q ∗ □ R)) := by
  ipm intro [pers hr, hp, hq]
  ipm goal split left [hp]
  · ipm frame
  · ipm frame

theorem test_iframe_right_leaf_pers_residual (P Q R : SepProp) (h : P ⊢ Q) :
    (□ R ∗ P) ⊢ (Q ∗ R) := by
  ipm intro [pers hr, hp]
  ipm frame
  ipm goal apply by h
  ipm goal exact hp

/-- 16b. `trySolvePureGoal` auto-discharges `List.length` arithmetic for `ptsTo_slice` / `ptsTo_slice_ro`. -/
theorem test_ifocus_list_length_auto (base : BitVec 64) (bs1 bs2 : List (BitVec 8))
    (h1 : bs1.length = 4) (h2 : bs2.length = 4) :
    ptsTo base .full (bs1 ++ bs2) ⊢ ptsTo base .full (bs1 ++ bs2) := by
  ipm intro hbuf
  ipm have [hsub, hback] consuming hbuf by ptsTo_slice_ro 2 6
  ipm have hbuf' from hyp hback with [hyp hsub]
  ipm goal exact hbuf'

theorem test_ifocus_replicate_length_auto (base : BitVec 64) :
    ptsTo base .full (List.replicate 16 0#8) ⊢ ptsTo base .full (List.replicate 16 0#8) := by
  ipm intro hbuf
  ipm have [hsub, hback] consuming hbuf by ptsTo_slice_ro 4 8
  ipm have hbuf' from hyp hback with [hyp hsub]
  ipm goal exact hbuf'

/-- 16c. `ipm have ... with [...]` with spatial/persistent wand args, multi-arg chains, and unparenthesized apps. -/
theorem test_ispecialize_multi_arg_zipper (base : BitVec 64) (bs bsNew : List (BitVec 8))
    (hlen : 4 ≤ bs.length) (hlenNew : bsNew.length = 4)
    (hupd : ptsTo base .full (bs.take 4) ⊢ ptsTo base .full bsNew) :
    ptsTo base .full bs ⊢ ptsTo base .full (bsNew ++ bs.drop 4) := by
  ipm enter as hbuf
  ipm have [hpre, hback] consuming hbuf by ptsTo_slice0 4
  ipm have hpre' by hupd
  ipm have hback from hyp hback with [val bsNew, proof hlenNew, hyp hpre']
  ipm goal exact hback

theorem test_ispecialize_pers_multi_arg (P : Nat → SepProp) (R Q : SepProp) [SepPersistent R]
    (h5 : 5 < 10) :
    (□ (∀ₛ n : Nat, ⌜n < 10⌝ -∗ R -∗ P n -∗ Q) ∗ R ∗ P 5) ⊢ Q := by
  ipm intro [pers hw, pers hr, hp]
  ipm have hw from hyp hw with [val 5, proof h5, pers hr, hyp hp]
  ipm goal assumption

theorem test_ispecialize_unparenthesized_app (P : BitVec 8 → SepProp) (d : Nat) :
    (∀ₛ b : BitVec 8, P b) ⊢ P (((BitVec.ofNat 64 d).truncate 32 ||| 0x30#32).truncate 8) := by
  ipm intro hw
  ipm have hw from hyp hw with [val (((BitVec.ofNat 64 d).truncate 32 ||| 0x30#32).truncate 8)]
  ipm goal exact hw

/-- error: IPM specialize: argument hypothesis `missing` not found -/
#guard_msgs in
example (P Q : SepProp) : (P -∗ Q) ⊢ Q := by
  ipm intro hw
  ipm have hw from hyp hw with [hyp missing]

/-- 16d. Wand specialization on persistent wands (reusable with both spatial and persistent args). -/
theorem test_iapplywand_persistent (P Q R : SepProp) :
    (□ (P -∗ Q) ∗ □ (R -∗ P) ∗ □ R ∗ P) ⊢ (Q ∗ Q) := by
  ipm intro [pers hw1, pers hw2, pers hr, hp]
  ipm have hp2 from hyp hw2 with [pers hr]
  ipm have hq1 from hyp hw1 with [hyp hp]
  ipm have hq2 from hyp hw1 with [hyp hp2]
  ipm frame

/-- error: IPM specialize: hypothesis `missing` not found -/
#guard_msgs in
example (P : SepProp) : P ⊢ P := by
  ipm intro hp
  ipm have hq from hyp missing with [hyp hp]

/-- 16e. `ipm goal apply hyp h` automatically instantiates leading `∀ₛ` quantifiers. -/
theorem test_iapply_forall_inst (P Q : Nat → SepProp) :
    ((∀ₛ n : Nat, P n -∗ Q n) ∗ P 9) ⊢ Q 9 := by
  ipm intro [hw, hp]
  ipm goal apply hyp hw
  ipm goal exact hp

theorem test_iapply_forall_exact (P : Nat → SepProp) :
    (∀ₛ n : Nat, P n) ⊢ P 42 := by
  ipm intro hw
  ipm goal apply hyp hw

theorem test_iapply_forall_unify_later (P : Nat → SepProp) (Q : SepProp) :
    (□ (∀ₛ n : Nat, P n -∗ Q) ∗ P 7) ⊢ Q := by
  ipm intro [pers hw, hp]
  ipm goal apply hyp hw
  ipm goal exact hp

/-- 16f. `ipm ctx rename` on persistent and spatial hypotheses. -/
theorem test_irename_persistent (P Q : SepProp) :
    (□ P ∗ Q) ⊢ (P ∗ Q) := by
  ipm intro [pers hp, hq]
  ipm ctx rename hp to hp1
  ipm ctx rename hp1 to hp2
  ipm ctx rename hq to hq1
  ipm goal split right [hq1]
  · ipm goal exact hp2
  · ipm goal exact hq1

/-- error: IPM rename: hypothesis `missing` not found -/
#guard_msgs in
example (P : SepProp) : P ⊢ P := by
  ipm intro hp
  ipm ctx rename missing to hp2

/-- 16g. `ipm goal split` on persistent-left (`□ P ∗ Q` and `[SepPersistent R]`) and persistent-right. -/
theorem test_isplit_persistent_left_right (P Q R : SepProp) [SepPersistent R] :
    (□ P ∗ R ∗ Q) ⊢ ((□ P ∗ (R ∗ Q)) ∧ₛ (Q ∗ □ P)) := by
  ipm intro [pers hp, pers hr, hq]
  ipm goal split
  · ipm goal split
    · ipm update intro; ipm goal exact hp
    · ipm goal split
      · ipm goal exact hr
      · ipm goal exact hq
  · ipm goal split
    · ipm goal exact hq
    · ipm update intro; ipm goal exact hp

/-- error: IPM split: for spatial `Q1 ∗ Q2`, specify which hypotheses go left or right -/
#guard_msgs in
example (P Q : SepProp) : (P ∗ Q) ⊢ (P ∗ Q) := by
  ipm intro [hp, hq]
  ipm goal split

/-- 16h. N-ary `combine` (2, 3, and 4 spatial hypotheses right-folded). -/
theorem test_icombine_nary (A B C D : SepProp) :
    (A ∗ B ∗ C ∗ D) ⊢ (A ∗ B ∗ C ∗ D) := by
  ipm intro [ha, hb, hc, hd]
  ipm have hall := combine [ha, hb, hc, hd]
  ipm goal exact hall

/-- 16i. `ipm have ... consuming` and `ipm update ... consuming` pulling from both `Δp` and `Δs`. -/
theorem test_idestruct_with_multi_and_pers (P1 P2 Q : SepProp)
    (hlem : (P1 ∗ P2) ⊢ Q) :
    (□ P1 ∗ P2) ⊢ (Q ∗ P1) := by
  ipm intro [pers hp1, hp2]
  ipm have hq consuming [hp1, hp2] by hlem
  ipm frame

theorem test_imod_with_pers (P1 P2 Q : SepProp)
    (hvs : (P1 ∗ P2) ⊢ |==> Q) :
    (□ P1 ∗ P2) ⊢ |==> (Q ∗ P1) := by
  ipm intro [pers hp1, hp2]
  ipm update hq consuming [hp1, hp2] by hvs
  ipm update intro
  ipm frame

/-- error: IPM: lemma premise `Q` does not match hypothesis `P1 ∗ P2` -/
#guard_msgs in
example (P1 P2 Q : SepProp) (hlem : Q ⊢ P1) : (P1 ∗ P2) ⊢ P1 := by
  ipm intro [h1, h2]
  ipm have hq consuming [h1, h2] by hlem

-- 16j. `ptsTo_slice0` `.full` check and `ptsToUninit_slice` support.
/--
error: IPM: lemma premise `IpmLogic.ptsTo base Dfrac.full bs` does not match hypothesis `ptsTo base Dfrac.discarded bs`
-/
#guard_msgs in
example (base : BitVec 64) (bs : List (BitVec 8)) (h : 4 ≤ bs.length) :
    ptsTo base .discarded bs ⊢ emp := by
  ipm intro hbuf
  ipm have [hsub, hback] consuming hbuf by ptsTo_slice0 4 (base := base) (bs := bs)

theorem test_ifocus_uninit (base : BitVec 64) :
    ptsToUninit base 32 ⊢ ptsToUninit base 32 := by
  ipm intro hu
  ipm have [hsub, hback] consuming hu by ptsToUninit_slice 8 16
  ipm have hu1 from hyp hback with [hyp hsub]
  ipm have [hpre, hback2] consuming hu1 by ptsToUninit_slice 0 8
  ipm have hu2 from hyp hback2 with [hyp hpre]
  ipm goal exact hu2

theorem test_imod_uninit_lemmas (base : BitVec 64) (v1 : BitVec 64) (bs : List (BitVec 8)) :
    (ptsToU64 base .full v1 ∗ ptsTo (base + 8#64) .full bs) ⊢
      |==> ptsToUninit base (8 + bs.length) := by
  ipm intro [h1, h2]
  ipm update hu1 consuming h1 by EnvsEntails.ptsToU64_uninit_of_full base v1
  ipm update hu2 consuming h2 by ptsTo_uninit_of_full (base + 8#64) bs
  ipm have hall consuming [hu1, hu2] by
    EnvsEntails.ptsToUninit_merge_entails (a1 := base) (a2 := base + 8#64)
      (n1 := 8) (n2 := bs.length) (outCap := 8 + bs.length) rfl rfl
  ipm update intro
  ipm goal exact hall

end AtomSep.Testing.IpmTests
