/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Sep.TacticsCore
public import ProofLib.Sep.Arm64
public meta import ProofLib.Sep.TacticsCore
public meta import ProofLib.Sep.Arm64

/-!
# Reflected Spatial Tactics Umbrella for AArch64 (`ProofLib.Sep.Tactics`)

- **Layer / Role**: Untrusted separation-logic proof automation (`ProofLib:Proof`).
- **Purpose**: Re-exports the architecture-neutral reflection engine (`ProofLib.Sep.TacticsCore`)
  together with the AArch64 `AtomSep.SepProp` registration and combinators (`ProofLib.Sep.Arm64`)
  so all existing AArch64 callers continue to work unchanged. Architecture-neutral and non-ARM64
  backends should import `ProofLib.Sep.TacticsCore` directly.
-/

/-! ## Quick Smoke Tests -/

section SmokeTests

namespace AtomSep

-- 1a. `sep_perm` equality on 7 shuffled atoms with nested trees and `emp` units:
private example (P1 P2 P3 P4 P5 P6 P7 : SepProp) :
    (((P1 ∗ emp) ∗ (P2 ∗ P3)) ∗ (P4 ∗ (emp ∗ P5) ∗ P6) ∗ P7) =
      (P6 ∗ (P3 ∗ P1) ∗ P7 ∗ (P5 ∗ P2) ∗ P4) := by
  sep_perm

-- 1b. `sep_perm` entailment on 7 atoms with persistent duplication + affine drop:
private example (pc : BitVec 64) (w : BitVec 32) (P1 P2 P3 P4 P5 : SepProp) :
    (P1 ∗ codeWordAt pc w ∗ P2 ∗ P3 ∗ P4 ∗ P5) ⊢
      (P4 ∗ codeWordAt pc w ∗ P2 ∗ codeWordAt pc w ∗ P1) := by
  sep_perm

-- 2. `sep_cancel` with persistent `codeWordAt` duplication + pure `⌜φ⌝` extraction + `|==>`:
private example (pc : BitVec 64) (w : BitVec 32) (rb : MachineRegs)
    (a : BitVec 64) (v : BitVec 64) (n : Nat) :
    (regsOwn rb ∗ ⌜n < 10⌝ ∗ codeWordAt pc w ∗ ptsToU64 a .full v ∗ ⌜a = 0x1000#64⌝) ⊢
      (codeWordAt pc w ∗ ⌜n < 20⌝ ∗ codeWordAt pc w ∗ ptsToU64 0x1000#64 .full v ∗ ⌜n = n⌝) := by
  sep_cancel
  · omega
  · subst ‹a = 0x1000#64›
    sep_cancel

private example (pc : BitVec 64) (w : BitVec 32) (P Q : SepProp) (x : Nat) :
    (⌜x = 7⌝ ∗ P ∗ codeWordAt pc w ∗ Q) ⊢
      |==> (codeWordAt pc w ∗ ⌜x = 7⌝ ∗ P ∗ codeWordAt pc w) := by
  sep_cancel

-- 3a. `sep_frame` on plain entailment with `StackBelow` shrinking:
private example (sp : BitVec 64) (cap need : Nat) (P Q : SepProp) :
    (Q ∗ ⌜need + 32 ≤ cap⌝ ∗ StackBelow sp cap ∗ P) ⊢ (P ∗ StackBelow sp need ∗ Q) := by
  sep_frame

-- 3b. `sep_frame` under `|==>` with `StackBelow` shrinking, `ptsTo_persist`, and `ptsTo_uninit_of_full`:
private example (sp a1 a2 : BitVec 64) (cap need : Nat) (q : Qp) (bs1 : List (BitVec 8))
    (v2 : BitVec 64) (P : SepProp) :
    (⌜need + 16 ≤ cap⌝ ∗ StackBelow sp cap ∗ ptsTo a1 (.own q) bs1 ∗ ptsToU64 a2 .full v2 ∗ P) ⊢
      |==> (ptsTo a1 .discarded bs1 ∗ StackBelow sp need ∗ ptsToUninit a2 8 ∗ P) := by
  sep_frame

-- 4. `sep_rw` deep inside a 6-atom conjunction (`=`, `←` symmetry, `⊢` persistent dup, and `|==>`):
private example (a : BitVec 64) (v : BitVec 64) (γ1 γ2 : GName) (bs1 bs2 : List (BitVec 8))
    (P1 P2 P3 : SepProp) :
    (P1 ∗ ghostAgreeBytes γ1 bs1 ∗ P2 ∗ ptsToU64 a .full v ∗ ghostExclNat γ2 10 ∗
      P3 ∗ ghostAgreeBytes γ1 bs2) ⊢
      |==> (⌜bs1 = bs2⌝ ∗ ghostAgreeBytes γ1 bs1 ∗ ghostAgreeBytes γ1 bs2 ∗
            ghostExclNat γ2 99 ∗ ptsToU64 a .discarded v ∗ P3 ∗ P1) := by
  sep_rw [ptsToU64_split32, ← ptsToU64_split32, ghostAgreeBytes_agree, ghostExclNat_update γ2 10 99]
  sep_frame

-- 5a. `sep_frame` sub-slice carving on `ptsTo`: prefix `[0, len)` preserving suffix in frame:
private example (base : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (len : Nat) (P : SepProp) :
    (⌜len ≤ bs.length⌝ ∗ ptsTo base dq bs ∗ P) ⊢
      (ptsTo base dq (bs.take len) ∗ ptsTo (base + BitVec.ofNat 64 len) dq (bs.drop len) ∗ P) := by
  sep_frame

-- 5b. `sep_frame` sub-slice carving on `ptsTo`: suffix `[off, bs.length)` preserving prefix in frame:
private example (base : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (off : Nat) (P : SepProp) :
    (⌜off ≤ bs.length⌝ ∗ P ∗ ptsTo base dq bs) ⊢
      (ptsTo (base + BitVec.ofNat 64 off) dq (bs.drop off) ∗ P ∗ ptsTo base dq (bs.take off)) := by
  sep_frame

-- 5c. `sep_frame` sub-slice carving on `ptsTo`: interior `[off, off + len)` preserving prefix & suffix:
private example (base : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (off len : Nat) (P : SepProp) :
    (⌜off + len ≤ bs.length⌝ ∗ ptsTo base dq bs ∗ P) ⊢
      (ptsTo (base + BitVec.ofNat 64 off) dq ((bs.drop off).take len) ∗
       ptsTo base dq (bs.take off) ∗
       ptsTo (base + BitVec.ofNat 64 (off + len)) dq (bs.drop (off + len)) ∗ P) := by
  sep_frame

-- 5d. `sep_frame` sub-slice carving on `ptsToUninit`: prefix, suffix, and interior `[off, off + len)`:
private example (base : BitVec 64) (cap : Nat) (P : SepProp) :
    (⌜64 ≤ cap⌝ ∗ ptsToUninit base cap ∗ P) ⊢
      (ptsToUninit base 64 ∗ ptsToUninit (base + 64#64) (cap - 64) ∗ P) := by
  sep_frame

private example (base : BitVec 64) (P : SepProp) :
    (ptsToUninit base 256 ∗ P) ⊢
      (ptsToUninit (base + 192#64) 64 ∗ ptsToUninit base 192 ∗ P) := by
  sep_frame

private example (base : BitVec 64) (off len cap : Nat) (P : SepProp) :
    (⌜off + len ≤ cap⌝ ∗ ⌜1 ≤ off⌝ ∗ ptsToUninit base cap ∗ P) ⊢
      (ptsToUninit (base + BitVec.ofNat 64 off) len ∗
       ptsToUninit base off ∗
       ptsToUninit (base + BitVec.ofNat 64 (off + len)) (cap - (off + len)) ∗ P) := by
  sep_frame

-- 5e. `sep_frame` under `|==>` carving `.discarded` sub-slice and `ptsTo .full ⊢ |==> ptsToUninit` sub-slice:
private example (base : BitVec 64) (bs : List (BitVec 8)) (P : SepProp) :
    (⌜64 ≤ bs.length⌝ ∗ ptsTo base .full bs ∗ P) ⊢
      |==> (ptsToUninit base 64 ∗ ptsTo (base + 64#64) .full (bs.drop 64) ∗ P) := by
  sep_frame

private example (base : BitVec 64) (q : Qp) (bs : List (BitVec 8)) (P : SepProp) :
    (⌜48 ≤ bs.length⌝ ∗ ptsTo base (.own q) bs ∗ P) ⊢
      |==> (ptsTo (base + 16#64) .discarded ((bs.drop 16).take 32) ∗
            ptsTo base (.own q) (bs.take 16) ∗
            ptsTo (base + 48#64) (.own q) (bs.drop 48) ∗ P) := by
  sep_frame

-- 6. `Nat.max` / `Nat.min` bounds in `sep_frame` (`A9`) and `withMainContext` after `intro` (`A8`):
private example (sp : BitVec 64) (ub : Nat) (P : SepProp) :
    (StackBelow sp (Nat.max 16 ub) ∗ P) ⊢ (StackBelow sp 16 ∗ P) := by
  sep_frame

private example (sp : BitVec 64) (ub : Nat) (P : SepProp) :
    (StackBelow sp (Nat.max 16 ub) ∗ P) ⊢ (StackBelow sp ub ∗ P) := by
  sep_frame

private example (a : BitVec 64) (P : SepProp) :
    ∀ (γ : GName) (n : Nat),
      (ghostExclNat γ n ∗ P ∗ ptsToU64 a .full 0#64) ⊢
        |==> (ghostExclNat γ (n + 1) ∗ P ∗ ptsToU64 a .full 0#64) := by
  intro γ n
  sep_rw [ghostExclNat_update γ n (n + 1)]
  sep_frame

-- 7. Bounded `BitVec` & `readSlice`/`writeSlice` side closers + Pass C.5 same-head congruence:
private example (base idx v : BitVec 64) (P : SepProp) :
    (P ∗ ptsToU64 (base + (idx <<< 2) + 4#64) .full v) ⊢
      (ptsToU64 (base + BitVec.ofNat 64 (idx.toNat * 4 + 4)) .full v ∗ P) := by
  sep_frame!

private example (base : BitVec 64) (w0 w1 w1' : BitVec 64) (P : SepProp) :
    (P ∗ ptsTo base .full
      (AtomSep.Pure.writeSlice (AsmCore.leBytes64 w0 ++ AsmCore.leBytes64 w1) 8 (AsmCore.leBytes64 w1'))) ⊢
      (ptsTo base .full (AsmCore.leBytes64 w0 ++ AsmCore.leBytes64 w1') ∗ P) := by
  sep_frame!

private example (base : BitVec 64) (bs : List (BitVec 8)) (off : Nat) (v : BitVec 64)
    (P : SepProp) (h : off + 8 ≤ bs.length) :
    (P ∗ ptsTo base .full
      (AtomSep.Pure.readSlice (AtomSep.Pure.writeSlice bs off (AsmCore.leBytes64 v)) off 8)) ⊢
      (ptsToU64 base .full v ∗ P) := by
  sep_frame!

private def smokeUserSlotPred (_addr : BitVec 64) (_bs : List (BitVec 8)) (_n : Nat) : SepProp :=
  emp

private example (base idx w0 w1 : BitVec 64) (n : Nat) (P : SepProp) :
    (P ∗ smokeUserSlotPred (base + (idx <<< 3))
      (AtomSep.Pure.readSlice (AsmCore.leBytes64 w0 ++ AsmCore.leBytes64 w1) 8 8) (n + 2)) ⊢
      (smokeUserSlotPred (base + BitVec.ofNat 64 (idx.toNat * 8)) (AsmCore.leBytes64 w1) (2 + n) ∗ P) := by
  sep_frame!

-- Bounded `bv_omega`-style Stage 2 with a BitVec hypothesis in context:
private example (base addr idx v : BitVec 64) (P : SepProp)
    (haddr : addr = base + (idx <<< 2)) :
    (P ∗ ptsToU64 (addr + 4#64) .full v) ⊢
      (ptsToU64 (base + BitVec.ofNat 64 (idx.toNat * 4 + 4)) .full v ∗ P) := by
  sep_frame!

-- 8. Multi-logic `SepOpsNames` dispatch test (non-Carbon separation logic via `SepAlgebra`):
private structure ToySep where
  val : Prop

private def toyEmp : ToySep := ⟨True⟩
private def toyPure (φ : Prop) : ToySep := ⟨φ⟩
private def toyConj (P Q : ToySep) : ToySep := ⟨P.val ∧ Q.val⟩
private structure toyEntails (P Q : ToySep) : Prop where
  holds : P.val → Q.val
private def toyBupd (P : ToySep) : ToySep := P
private class ToyPers (P : ToySep) : Prop where
  isPers : True := trivial

private theorem toySep_ext {P Q : ToySep} (h : P.val ↔ Q.val) : P = Q := by
  cases P; cases Q; congr; exact propext h

private def toySepAlgebra : SepAlgebra where
  Prop_ := ToySep
  Entails := toyEntails
  emp := toyEmp
  pure := toyPure
  sepConj := toyConj
  bupd := toyBupd
  Persistent := ToyPers
  entails_refl := fun _ => ⟨fun h => h⟩
  entails_trans := fun h1 h2 => ⟨fun h => h2.holds (h1.holds h)⟩
  entails_antisymm := fun h1 h2 => toySep_ext ⟨h1.holds, h2.holds⟩
  sepConj_assoc := fun _ _ _ => toySep_ext and_assoc
  sepConj_comm := fun _ _ => toySep_ext and_comm
  emp_sepConj := fun _ => toySep_ext ⟨fun ⟨_, h⟩ => h, fun h => ⟨trivial, h⟩⟩
  sepConj_mono := fun h1 h2 => ⟨fun ⟨hp, hq⟩ => ⟨h1.holds hp, h2.holds hq⟩⟩
  sepConj_elim_left := fun _ _ => ⟨fun ⟨hp, _⟩ => hp⟩
  pure_true := rfl
  pure_false_elim := fun _ _ => ⟨fun ⟨hf, _⟩ => False.elim hf⟩
  pure_sepConj_elim_left := fun h => ⟨fun ⟨hφ, hp⟩ => (h hφ).holds hp⟩
  pure_sepConj_intro_left := fun hφ h => ⟨fun hp => ⟨hφ, h.holds hp⟩⟩
  pers_dup_left := fun _ _ _ => toySep_ext ⟨fun ⟨hc, hp⟩ => ⟨hc, hc, hp⟩, fun ⟨hc, _, hp⟩ => ⟨hc, hp⟩⟩
  bupd_intro := fun _ => ⟨fun h => h⟩
  bupd_mono := fun h => ⟨fun hp => h.holds hp⟩
  bupd_idemp := fun _ => ⟨fun h => h⟩
  bupd_frame_r := fun _ _ => ⟨fun h => h⟩

private def toyReaches (_onExit : Nat) (_pc : BitVec 64) (P : ToySep) (_post : ToySep) : Prop :=
  P.val → True

private theorem toyReaches_mono_pre (onExit : Nat) (pc : BitVec 64) (P Q post : ToySep)
    (_h : toyEntails P Q) (_hr : toyReaches onExit pc Q post) : toyReaches onExit pc P post :=
  fun _ => trivial

private theorem toyReaches_bupd_left (onExit : Nat) (pc : BitVec 64) (P Q post : ToySep)
    (_h : toyEntails P (toyBupd Q)) (_hr : toyReaches onExit pc Q post) :
    toyReaches onExit pc P post :=
  fun _ => trivial

private theorem toyStepRule (A B : ToySep) (h : toyEntails A B) : toyEntails A B := h
private theorem toyBupdRule (A B : ToySep) (h : toyEntails A (toyBupd B)) :
    toyEntails A (toyBupd B) := h

meta section ToySepSmokeTest
open Lean Meta in
run_meta do
  let toyOps := SepOpsNames.ofAlgebra
    ``toySepAlgebra ``ToySep ``toyEmp ``toyConj ``toyEntails ``toyPure ``toyBupd ``ToyPers
    (reaches? := some ``toyReaches)
    (reachesMonoPre? := some ``toyReaches_mono_pre)
    (reachesBupdLeft? := some ``toyReaches_bupd_left)
  let savedEnv ← getEnv
  try
    registerSepOps toyOps
    withLocalDeclD `A (mkConst ``ToySep) fun a =>
    withLocalDeclD `B (mkConst ``ToySep) fun b =>
    withLocalDeclD `C (mkConst ``ToySep) fun c =>
    withLocalDeclD `hAB (mkApp2 (mkConst ``toyEntails) a b) fun hAB =>
    withLocalDeclD `hBU (mkApp2 (mkConst ``toyEntails) b (mkApp (mkConst ``toyBupd) c)) fun hBU => do
      -- 1. `sep_perm` on `Eq`
      let gEq ← mkFreshExprSyntheticOpaqueMVar
        (← mkEq (mkApp2 (mkConst ``toyConj) a (mkApp2 (mkConst ``toyConj) b c))
                (mkApp2 (mkConst ``toyConj) c (mkApp2 (mkConst ``toyConj) a b)))
      sepPermCore gEq.mvarId!
      check (← instantiateMVars gEq)
      -- 2. `sep_perm` on `Entails` (dropping affine atom `b`)
      let gEnt ← mkFreshExprSyntheticOpaqueMVar
        (mkApp2 (mkConst ``toyEntails)
          (mkApp2 (mkConst ``toyConj) a (mkApp2 (mkConst ``toyConj) b c))
          (mkApp2 (mkConst ``toyConj) c a))
      sepPermCore gEnt.mvarId!
      check (← instantiateMVars gEnt)
      -- 3. `sep_cancel` / `sep_frame` with pure extraction & pure goal splitting
      let phi := mkConst ``True
      let gCan ← mkFreshExprSyntheticOpaqueMVar
        (mkApp2 (mkConst ``toyEntails)
          (mkApp2 (mkConst ``toyConj) (mkApp (mkConst ``toyPure) phi) (mkApp2 (mkConst ``toyConj) a b))
          (mkApp2 (mkConst ``toyConj) b (mkApp (mkConst ``toyPure) phi)))
      let remCan ← sepCancelCore gCan.mvarId!
      if !remCan.isEmpty then
        throwError "ToySep sep_cancel left {remCan.length} residual goal(s)"
      check (← instantiateMVars gCan)
      -- 4. `sep_frame` under `|==>`
      let gFrm ← mkFreshExprSyntheticOpaqueMVar
        (mkApp2 (mkConst ``toyEntails)
          (mkApp2 (mkConst ``toyConj) a b)
          (mkApp (mkConst ``toyBupd) (mkApp2 (mkConst ``toyConj) b a)))
      let remFrm ← sepFrameCore gFrm.mvarId!
      if !remFrm.isEmpty then
        throwError "ToySep sep_frame left {remFrm.length} residual goal(s)"
      check (← instantiateMVars gFrm)
      -- 5. `sep_rw` / `sep_apply` on `Entails` & `toyReaches` (including `|==>` update)
      let gRw ← mkFreshExprSyntheticOpaqueMVar
        (mkApp2 (mkConst ``toyEntails)
          (mkApp2 (mkConst ``toyConj) c a)
          (mkApp (mkConst ``toyBupd) (mkApp2 (mkConst ``toyConj) c c)))
      let rem1 ← sepRwStepCore gRw.mvarId! (mkApp3 (mkConst ``toyStepRule) a b hAB)
      let [g1] := rem1 | throwError "ToySep sep_rw step 1 expected 1 goal"
      let rem2 ← sepRwStepCore g1 (mkApp3 (mkConst ``toyBupdRule) b c hBU)
      let [g2] := rem2 | throwError "ToySep sep_rw step 2 expected 1 goal"
      let rem3 ← sepFrameCore g2
      if !rem3.isEmpty then
        throwError "ToySep sep_rw + sep_frame left {rem3.length} residual goal(s)"
      check (← instantiateMVars gRw)
      let gReach ← mkFreshExprSyntheticOpaqueMVar
        (mkApp4 (mkConst ``toyReaches) (mkNatLit 0) (mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit 0))
          (mkApp2 (mkConst ``toyConj) a b) c)
      let remR ← sepRwStepCore gReach.mvarId! (mkApp3 (mkConst ``toyBupdRule) b c hBU)
      if remR.length != 1 then
        throwError "ToySep sep_rw on toyReaches expected 1 goal, got {remR.length}"
  finally
    setEnv savedEnv
end ToySepSmokeTest

end AtomSep

end SmokeTests
