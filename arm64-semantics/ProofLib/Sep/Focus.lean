/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Pure.Bytes
public import ProofLib.Logic.Hoare
public import ProofLib.Sep.Tactics
public import ProofLib.Sep.FocusCore
import ProofLib.IPM.Arm64
public meta import Lean
public meta import ProofLib.Pure.Bytes
public meta import ProofLib.Logic.Hoare
public meta import ProofLib.Sep.Tactics
public meta import ProofLib.Sep.FocusCore

/-!
# Struct Byte-Slice Zipper & AC Wand Reframing for AArch64 (`ProofLib.Sep.Focus`)

- **Layer / Role**: Untrusted AArch64 separation-logic backend (`ProofLib:Proof`).
- **Purpose**: Specializes the architecture-neutral byte-slice focusing/unfocusing combinators and
  magic-wand reframing helpers from `ProofLib.Sep.FocusCore` to `AtomSep.SepProp` and registers
  `carbonFocusOps` so `ptsTo_focus`, `ptsTo_unfocus`, and `reframe_wand_ac` dispatch over AArch64
  `Reaches` and `Entails` goals.
-/

public section

namespace AtomSep

/-! ## Spatial Byte-Slice Zipper & Closing Rest Predicates -/

/-- Spatial byte-slice zipper over `[base, base + preBs.length + len + sufBs.length)` focused at
    `[base + off, base + off + len)` holding `midBs`: combines the prefix `preBs` at `base`,
    the focused slice `midBs` at `base + off`, and the suffix `sufBs` at `base + (off + len)`. -/
def PtsToZipper (base : BitVec 64) (dq : Dfrac) (preBs sufBs : List (BitVec 8))
    (off len : Nat) (midBs : List (BitVec 8)) : SepProp :=
  PtsToZipperG base dq preBs sufBs off len midBs

/-- Closing spatial rest left behind when focusing `[base + off, base + off + len)` out of
    `ptsTo base dq fullBs`: holds the prefix `[base, base + off)`, the suffix
    `[base + off + len, base + fullBs.length)`, and the slice/address-space bounds needed
    for side-condition-free recombination. -/
def PtsToFocusedRest (base : BitVec 64) (dq : Dfrac) (fullBs : List (BitVec 8))
    (off len : Nat) : SepProp :=
  PtsToFocusedRestG base dq fullBs off len

/-- Read-only `.discarded` `PtsToZipper` is persistent (`SepPersistent`). -/
instance instSepPersistentPtsToZipper (base : BitVec 64) (preBs sufBs : List (BitVec 8))
    (off len : Nat) (midBs : List (BitVec 8)) :
    SepPersistent (PtsToZipper base .discarded preBs sufBs off len midBs) :=
  (instIsPersistentPtsToZipperG base preBs sufBs off len midBs).persistent

/-- Read-only `.discarded` `PtsToFocusedRest` closing context is persistent (`SepPersistent`). -/
instance instSepPersistentPtsToFocusedRest (base : BitVec 64) (fullBs : List (BitVec 8))
    (off len : Nat) :
    SepPersistent (PtsToFocusedRest base .discarded fullBs off len) :=
  (instIsPersistentPtsToFocusedRestG base fullBs off len).persistent

/-- Collapse a spatial byte-slice zipper `PtsToZipper` into a single contiguous `ptsTo` assertion. -/
theorem PtsToZipper_to_ptsTo {base : BitVec 64} {dq : Dfrac} {preBs sufBs : List (BitVec 8)}
    {off len : Nat} {midBs : List (BitVec 8)} :
    PtsToZipper base dq preBs sufBs off len midBs ⊢
      ptsTo base dq (preBs ++ midBs ++ sufBs) :=
  PtsToZipperG_to_ptsTo

/-- Equate a well-sized `PtsToZipper` with the contiguous `ptsTo` over `preBs ++ midBs ++ sufBs`. -/
theorem PtsToZipper_eq_ptsTo {base : BitVec 64} {dq : Dfrac} {preBs sufBs : List (BitVec 8)}
    {off len : Nat} {midBs : List (BitVec 8)}
    (hpre : preBs.length = off) (hmid : midBs.length = len) :
    PtsToZipper base dq preBs sufBs off len midBs =
      ptsTo base dq (preBs ++ midBs ++ sufBs) :=
  PtsToZipperG_eq_ptsTo hpre hmid

/-- Split a contiguous `ptsTo base dq fullBs` into a `PtsToZipper` focused at byte window `[off, off + len)`. -/
theorem PtsToZipper_of_ptsTo {base : BitVec 64} {dq : Dfrac} {fullBs : List (BitVec 8)}
    {off len : Nat} (hbnd : off + len ≤ fullBs.length) :
    ptsTo base dq fullBs =
      PtsToZipper base dq (fullBs.take off) (fullBs.drop (off + len)) off len
        (AtomSep.Pure.readSlice fullBs off len) :=
  PtsToZipperG_of_ptsTo hbnd

/-! ## Core Focus & Unfocus Equations (`ptsTo_focus_eq`, `ptsTo_unfocus_*`) -/

/-- Focus byte slice `[base + off, base + off + len)` out of `ptsTo base dq fullBs` for ANY
    permission `dq : Dfrac` without requiring a separate `fullBs.length ≤ 2 ^ 64` assumption. -/
theorem ptsTo_focus_eq {base addr : BitVec 64} {dq : Dfrac} {fullBs : List (BitVec 8)}
    {off len : Nat} (haddr : addr = base + BitVec.ofNat 64 off)
    (hbnd : off + len ≤ fullBs.length) :
    ptsTo base dq fullBs =
      (ptsTo addr dq (AtomSep.Pure.readSlice fullBs off len) ∗
       PtsToFocusedRest base dq fullBs off len) :=
  ptsToG_focus_eq haddr hbnd

/-- Focus byte window `[addr, addr + len)` out of `ptsTo`, rewriting `readSlice fullBs off len` to `sliceBs`. -/
theorem ptsTo_focus_eq_simplified {base addr : BitVec 64} {dq : Dfrac}
    {fullBs sliceBs : List (BitVec 8)} {off len : Nat}
    (haddr : addr = base + BitVec.ofNat 64 off)
    (hbnd : off + len ≤ fullBs.length)
    (hslice : AtomSep.Pure.readSlice fullBs off len = sliceBs) :
    ptsTo base dq fullBs =
      (ptsTo addr dq sliceBs ∗ PtsToFocusedRest base dq fullBs off len) :=
  ptsToG_focus_eq_simplified haddr hbnd hslice

/-- Recombine a read-only / unmodified focused slice with `PtsToFocusedRest` for ANY `dq : Dfrac`. -/
theorem ptsTo_unfocus_ro {base addr : BitVec 64} {dq : Dfrac}
    {fullBs sliceBs : List (BitVec 8)} {off len : Nat}
    (haddr : addr = base + BitVec.ofNat 64 off)
    (hslice : sliceBs = AtomSep.Pure.readSlice fullBs off len) :
    (ptsTo addr dq sliceBs ∗ PtsToFocusedRest base dq fullBs off len) ⊢
      ptsTo base dq fullBs :=
  ptsToG_unfocus_ro haddr hslice

/-- Recombine a modified `patch` (`patch.length = len`) with `PtsToFocusedRest` into
    `ptsTo base dq outBs` where `writeSlice fullBs off patch = outBs`. -/
theorem ptsTo_unfocus_write {base addr : BitVec 64} {dq : Dfrac}
    {fullBs patch outBs : List (BitVec 8)} {off len : Nat}
    (haddr : addr = base + BitVec.ofNat 64 off)
    (hlen : patch.length = len)
    (hout : AtomSep.Pure.writeSlice fullBs off patch = outBs) :
    (ptsTo addr dq patch ∗ PtsToFocusedRest base dq fullBs off len) ⊢
      ptsTo base dq outBs :=
  ptsToG_unfocus_write haddr hlen hout

/-! ## Wand-Based Slice Focusing Lemmas (`ptsTo_focus_ro`, `ptsTo_focus_rw`, `ptsTo_focus_slice`) -/

/-- Focus `[addr, addr + len)` for read-only inspection under ANY permission `dq : Dfrac`
    (including `.discarded` and fractional permissions), returning a magic-wand closer back to
    `ptsTo base dq fullBs`. -/
theorem ptsTo_focus_ro {base addr : BitVec 64} {dq : Dfrac} {fullBs : List (BitVec 8)}
    {off len : Nat} (haddr : addr = base + BitVec.ofNat 64 off)
    (hbnd : off + len ≤ fullBs.length) :
    ptsTo base dq fullBs ⊢
      ptsTo addr dq (AtomSep.Pure.readSlice fullBs off len) ∗
      (ptsTo addr dq (AtomSep.Pure.readSlice fullBs off len) -∗ ptsTo base dq fullBs) :=
  ptsToG_focus_ro haddr hbnd

/-- Focus `[addr, addr + len)` for exclusive read/write access (`dq = .full`), returning a
    length-indexed magic-wand closer that writes any `len`-byte `patch` into `fullBs`. -/
theorem ptsTo_focus_rw {base addr : BitVec 64} {fullBs : List (BitVec 8)}
    {off len : Nat} (haddr : addr = base + BitVec.ofNat 64 off)
    (hbnd : off + len ≤ fullBs.length) :
    ptsTo base .full fullBs ⊢
      ptsTo addr .full (AtomSep.Pure.readSlice fullBs off len) ∗
      (∀ₛ patch, ⌜patch.length = len⌝ -∗
        ptsTo addr .full patch -∗ ptsTo base .full (AtomSep.Pure.writeSlice fullBs off patch)) :=
  ptsToG_focus_rw haddr hbnd

/-- Combined slice focusing lemma parameterized by arbitrary `dq : Dfrac`: yields the focused
    slice at `dq` plus a magic-wand closer updating `fullBs` when `patch.length = len ∧ dq = .full`. -/
theorem ptsTo_focus_slice {base addr : BitVec 64} {dq : Dfrac} {fullBs : List (BitVec 8)}
    {off len : Nat} (haddr : addr = base + BitVec.ofNat 64 off)
    (hbnd : off + len ≤ fullBs.length) :
    ptsTo base dq fullBs ⊢
      ptsTo addr dq (AtomSep.Pure.readSlice fullBs off len) ∗
      (∀ₛ patch, ⌜patch.length = len ∧ dq = .full⌝ -∗
        ptsTo addr .full patch -∗ ptsTo base .full (AtomSep.Pure.writeSlice fullBs off patch)) :=
  ptsToG_focus_slice haddr hbnd

/-! ## Magic-Wand Elimination & Monotonicity Helpers (`reframe_wand_ac`) -/

/-- Eliminate a magic wand (`-∗` / `sepImp`) producing a basic update `|==> B` given premise `A`. -/
theorem sepImp_bupd_mp (A B : SepProp) :
    ((A -∗ |==> B) ∗ A) ⊢ |==> B :=
  sepImpG_bupd_mp A B

/-- Eliminate a pure-guarded magic wand (`⌜φ⌝ -∗ A -∗ B` / `sepImp`) given `hφ : φ` and `A`. -/
theorem sepImp_pure_mp {φ : Prop} {A B : SepProp} (hφ : φ) :
    ((⌜φ⌝ -∗ A -∗ B) ∗ A) ⊢ B :=
  sepImpG_pure_mp hφ

/-- Eliminate a pure-guarded magic wand (`⌜φ⌝ -∗ A -∗ |==> B`) producing a basic update given `hφ : φ` and `A`. -/
theorem sepImp_pure_bupd_mp {φ : Prop} {A B : SepProp} (hφ : φ) :
    ((⌜φ⌝ -∗ A -∗ |==> B) ∗ A) ⊢ |==> B :=
  sepImpG_pure_bupd_mp hφ

/-- Monotonicity of magic wand (`-∗` / `sepImp`): contravariant in the premise and covariant in the conclusion. -/
theorem focus_sepImp_mono {P1 P2 Q1 Q2 : SepProp} (hP : P2 ⊢ P1) (hQ : Q1 ⊢ Q2) :
    (P1 -∗ Q1) ⊢ (P2 -∗ Q2) :=
  focus_sepImpG_mono hP hQ

end AtomSep

end

/-! ## AArch64 `FocusOps` Registration & Compatibility Wrappers -/

@[expose] public meta section

namespace AtomSep.FocusImpl

open Lean Meta

/-- Direct zero-overhead `FocusOps` backend for AArch64 `AtomSep.SepProp`. -/
def carbonFocusOps : FocusOps := {
  propTy := ``AtomSep.SepProp
  ipmInst? := none
  sepImp := ``AtomSep.sepImp
  sepForall := ``AtomSep.sepForall
  sepForallIsPoly := true
  sepConjMonoLeft := ``AtomSep.sepConj_mono_left
  empSepConj := ``AtomSep.emp_sepConj
  ptsToFocusedRest := ``AtomSep.PtsToFocusedRest
  ptsToFocusEqSimplified := ``AtomSep.ptsTo_focus_eq_simplified
  ptsToUnfocusRo := ``AtomSep.ptsTo_unfocus_ro
  ptsToUnfocusWrite := ``AtomSep.ptsTo_unfocus_write
  sepImpMp := ``AtomSep.sepImp_mp
  sepImpBupdMp := ``AtomSep.sepImp_bupd_mp
  sepImpPureMp := ``AtomSep.sepImp_pure_mp
  sepImpPureBupdMp := ``AtomSep.sepImp_pure_bupd_mp
  sepForallElim := ``AtomSep.sepForall_elim
  sepForallMono := ``AtomSep.sepForall_mono
  focusSepImpMono := ``AtomSep.focus_sepImp_mono
}

run_meta registerFocusOps carbonFocusOps

/-- Extract spatial precondition `P` from AArch64 `Reaches`, `Entails`, or `SepProp` equality. -/
def getGoalSpatialPre? (goalTy : Expr) : Option Expr :=
  getGoalSpatialPreOps? goalTy carbonSepOps

/-- AArch64 default wrapper around `tryElimWandAtomInGoalOps?`. -/
def tryElimWandAtomInGoal? (mvarId : MVarId) (wandAtom : Expr) :
    MetaM (Option (List MVarId)) :=
  tryElimWandAtomInGoalOps? mvarId wandAtom carbonSepOps carbonFocusOps

/-- AArch64 default wrapper around `tryProveWandPermGoalOps?`. -/
def tryProveWandPermGoal? (mvarId : MVarId) (fuel : Nat := 8) : MetaM Bool :=
  tryProveWandPermGoalOps? mvarId carbonSepOps carbonFocusOps fuel

end AtomSep.FocusImpl

end

/-! ## Self-Contained Smoke Tests (`private`) -/

section SmokeTests

open AtomSep

private theorem test_focus_unfocus_ro_discarded (base : BitVec 64)
    (w0 w1 w2 : BitVec 64) (frame : SepProp) :
    (frame ∗ ptsTo base .discarded
      (AsmCore.leBytes64 w0 ++ (AsmCore.leBytes64 w1 ++ AsmCore.leBytes64 w2))) ⊢
    (ptsTo base .discarded
      (AsmCore.leBytes64 w0 ++ (AsmCore.leBytes64 w1 ++ AsmCore.leBytes64 w2)) ∗ frame) := by
  ptsTo_focus base 8 8
  ptsTo_unfocus base
  sep_perm

private theorem test_focus_unfocus_rw_chunk_entails (base : BitVec 64)
    (w0 w1 w1' w2 : BitVec 64) (frame : SepProp) :
    (frame ∗ ptsTo base .full
      (AsmCore.leBytes64 w0 ++ (AsmCore.leBytes64 w1 ++ AsmCore.leBytes64 w2))) ⊢
    ((ptsTo (base + 8#64) .full (AsmCore.leBytes64 w1) -∗
      ptsTo (base + 8#64) .full (AsmCore.leBytes64 w1')) -∗
     (ptsTo base .full
      (AsmCore.leBytes64 w0 ++ (AsmCore.leBytes64 w1' ++ AsmCore.leBytes64 w2)) ∗ frame)) := by
  apply sepImp_intro
  ptsTo_focus (base + 8#64) 8
  reframe_wand_ac
  ptsTo_unfocus
  sep_perm

private theorem test_focus_reaches_goal (onExit : Arm64.Process.ProcessOutcome → Prop)
    (pc base : BitVec 64) (w0 w1 : BitVec 64) (frame : SepProp) (post : BitVec 64 → SepProp)
    (h : Reaches onExit pc
      (ptsTo (base + 8#64) .full (AsmCore.leBytes64 w1) ∗
       PtsToFocusedRest base .full (AsmCore.leBytes64 w0 ++ AsmCore.leBytes64 w1) 8 8 ∗
       frame) post) :
    Reaches onExit pc
      (frame ∗ ptsTo base .full (AsmCore.leBytes64 w0 ++ AsmCore.leBytes64 w1)) post := by
  ptsTo_focus base 8 8
  refine Reaches.mono_pre ?_ h
  sep_perm

private theorem test_reframe_wand_ac_forall (base : BitVec 64) (w0 w1 w1' : BitVec 64)
    (P Q : SepProp) :
    (P ∗ ptsTo base .full (AsmCore.leBytes64 w0 ++ AsmCore.leBytes64 w1) ∗
     (ptsTo (base + 8#64) .full (AsmCore.leBytes64 w1) -∗
      ptsToU64 (base + 8#64) .full w1' ∗ Q)) ⊢
    (P ∗ Q ∗ ptsTo base .full (AsmCore.leBytes64 w0 ++ AsmCore.leBytes64 w1')) := by
  reframe_wand_ac (ptsTo_focus_rw (addr := base + 8#64) (off := 8) (len := 8) rfl)
  have hread : AtomSep.Pure.readSlice (AsmCore.leBytes64 w0 ++ AsmCore.leBytes64 w1) 8 8 =
      AsmCore.leBytes64 w1 := by
    rw [focus_readSlice_append_right (off := 8) (Nat.le_of_eq (AtomSep.Pure.leBytes64_length w0)),
        AtomSep.Pure.leBytes64_length]
    exact focus_readSlice_zero_exact (AtomSep.Pure.leBytes64_length w1)
  rw [hread]
  reframe_wand_ac
  reframe_wand_ac
  have hws : AtomSep.Pure.writeSlice (AsmCore.leBytes64 w0 ++ AsmCore.leBytes64 w1) 8
      (AsmCore.leBytes64 w1') = AsmCore.leBytes64 w0 ++ AsmCore.leBytes64 w1' := by
    rw [focus_writeSlice_append_right (off := 8) (Nat.le_of_eq (AtomSep.Pure.leBytes64_length w0)),
        AtomSep.Pure.leBytes64_length]
    rw [writeSlice_zero_exact (by simp [AtomSep.Pure.leBytes64_length])]
  rw [hws]
  sep_perm

private theorem test_reframe_wand_ac_under_forall (A B C : BitVec 64 → SepProp) :
    (∀ₛ x, (A x ∗ B x) -∗ C x) ⊢ (∀ₛ x, (B x ∗ A x) -∗ C x) := by
  reframe_wand_ac

end SmokeTests
