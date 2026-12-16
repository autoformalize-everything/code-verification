/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.CodeSizeCompile  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.MacroExtDet  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.MacroWord.LoopV  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Touched.Basic  -- proof-setup: allow-public-import
import ProofLib.Solvers
meta import ProofLib.Solvers

/-!
# Unified 4-in-1 Deterministic Word-RAM Block Judgment (`DetBT4`)

Untrusted, proof-only, `std3`-axiom-clean foundation bundling `BlockAt`, `DetB` with
`TouchedBelow`, `SmallP`, and `QFree` into a single compositional judgment `DetBT4` (and
existential `DetBT4Ex`), with control-flow block constructors (`iteBlk`, `whileBlk`, `forBlk`),
reflective `SmallP`/`QFree` checkers, frame helpers, and sequential/branch/loop/param rules.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.RamSymExec.DetBT4

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMData RAMInstr RAMCond Fits)
open _root_.ReductionDsl (Sig Ty)
open Computational.Proofs.WordRAM.RamLib.Run (InR obind_pure_some)
open Computational.Proofs.WordRAM.RamLib.Spec (CodeSpec BlockSpec BlockAt)
open Computational.Proofs.WordRAM.RamLib.Instr (goto goto_pc condHolds spec_branch)
open Computational.Proofs.WordRAM.RamLib.Control (jumpAfter)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs Repr)
open Computational.Proofs.WordRAM.Compile.Prims (execs SafeAll Repr_stable)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (SmallF SmallP smallP_append)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (DetB det_of det_straight det_seq det_vac
  det_ite_true det_ite_false det_loop loopG isQuery QFree NoQ noQ_of_block)
open Computational.Proofs.WordRAM.Compile.MacroWord.LoopV (loopT loopT_zero loopT_succ det_loopV)
open Computational.Proofs.WordRAM.Compile.Touched.Basic (TouchedBelow isSimple isSimpleAll
  InstrsTouchedBelow execs_touchedBelow BlockTouched BlockExitsTouched
  blockTouched_of_det blockExitsTouched_of_det touchedBelow_of_det)

/-! ## §1. Control-Flow Block Constructors and `BlockAt` Algebra -/

section ControlBlocks

variable {r : Nat}

/-- Structured `if cnd then blkT else blkE` block at offset `o`. -/
@[expose] def iteBlk (cnd : RAMCond r) (blkE blkT : List (RAMInstr r)) (o : Nat) :
    List (RAMInstr r) :=
  .branch cnd (o + blkE.length + 2) ::
    (blkE ++ (.jump (o + (blkE.length + 2 + blkT.length)) :: blkT))

/-- Structured `while ¬ cnd do body` block at offset `o`. -/
@[expose] def whileBlk (cnd : RAMCond r) (body : List (RAMInstr r)) (o : Nat) :
    List (RAMInstr r) :=
  .branch cnd (o + body.length + 2) :: (body ++ [.jump o])

/-- Structured counted `for` loop block at offset `o` (same layout as `whileBlk`). -/
abbrev forBlk (cnd : RAMCond r) (body : List (RAMInstr r)) (o : Nat) : List (RAMInstr r) :=
  whileBlk cnd body o

@[simp] theorem iteBlk_length (cnd : RAMCond r) (blkE blkT : List (RAMInstr r)) (o : Nat) :
    (iteBlk cnd blkE blkT o).length = blkE.length + 2 + blkT.length := by
  simp only [iteBlk, List.length_cons, List.length_append]; bound_solve

@[simp] theorem whileBlk_length (cnd : RAMCond r) (body : List (RAMInstr r)) (o : Nat) :
    (whileBlk cnd body o).length = body.length + 2 := by
  simp only [whileBlk, List.length_cons, List.length_append, List.length_nil]

@[simp] theorem forBlk_length (cnd : RAMCond r) (body : List (RAMInstr r)) (o : Nat) :
    (forBlk cnd body o).length = body.length + 2 :=
  whileBlk_length cnd body o

variable {p : RAMProgram r}

private theorem blockAt_nil (o : Nat) : BlockAt p o [] := fun _ hi => by simp at hi

theorem blockAt_eq_off {o o' : Nat} {blk : List (RAMInstr r)}
    (h : BlockAt p o blk) (ho : o = o' := by omega) : BlockAt p o' blk :=
  ho ▸ h

theorem blockAt_split {o oB : Nat} {a b : List (RAMInstr r)}
    (h : BlockAt p o (a ++ b)) (ho : o + a.length = oB := by simp; try omega) :
    BlockAt p o a ∧ BlockAt p oB b :=
  ⟨h.left, ho ▸ h.right⟩

theorem blockAt_split3 {o : Nat} {a b c : List (RAMInstr r)}
    (h : BlockAt p o (a ++ b ++ c)) :
    BlockAt p o a ∧ BlockAt p (o + a.length) b ∧ BlockAt p (o + a.length + b.length) c := by
  have hc := h.right; simp only [List.length_append] at hc
  exact ⟨h.left.left, h.left.right, by simpa [Nat.add_assoc] using hc⟩

private theorem blockAt_cons {o : Nat} {i : RAMInstr r} {rest : List (RAMInstr r)}
    (h : BlockAt p o (i :: rest)) : p[o]? = some i ∧ BlockAt p (o + 1) rest :=
  have h' : BlockAt p o ([i] ++ rest) := h
  ⟨h'.left.singleton, h'.right⟩

private theorem blockAt_join {o : Nat} {a b : List (RAMInstr r)}
    (ha : BlockAt p o a) (hb : BlockAt p (o + a.length) b) : BlockAt p o (a ++ b) := by
  intro i hi
  rw [List.length_append] at hi
  by_cases h1 : i < a.length
  · rw [List.getElem?_append_left h1]; exact ha i h1
  · rw [List.getElem?_append_right (by bound_solve),
      show o + i = o + a.length + (i - a.length) by bound_solve]
    exact hb (i - a.length) (by bound_solve)

theorem blockAt_iteBlk_parts {o : Nat} {cnd : RAMCond r} {blkE blkT : List (RAMInstr r)}
    (hb : BlockAt p o (iteBlk cnd blkE blkT o)) :
    p[o]? = some (.branch cnd (o + blkE.length + 2)) ∧
      BlockAt p (o + 1) blkE ∧
      p[o + 1 + blkE.length]? = some (.jump (o + (blkE.length + 2 + blkT.length))) ∧
      BlockAt p (o + blkE.length + 2) blkT := by
  obtain ⟨hbr, hrest⟩ := blockAt_cons hb
  obtain ⟨hj, hT⟩ := blockAt_cons
    (hrest.right : BlockAt p (o + 1 + blkE.length)
      (.jump (o + (blkE.length + 2 + blkT.length)) :: blkT))
  exact ⟨hbr, hrest.left, hj, blockAt_eq_off hT (by bound_solve)⟩

theorem blockAt_whileBlk_parts {o : Nat} {cnd : RAMCond r} {body : List (RAMInstr r)}
    (hb : BlockAt p o (whileBlk cnd body o)) :
    p[o]? = some (.branch cnd (o + body.length + 2)) ∧
      BlockAt p (o + 1) body ∧ p[o + 1 + body.length]? = some (.jump o) := by
  obtain ⟨hbr, hrest⟩ := blockAt_cons hb
  exact ⟨hbr, hrest.left, hrest.right.singleton⟩

theorem blockAt_forBlk_parts {o : Nat} {cnd : RAMCond r} {body : List (RAMInstr r)}
    (hb : BlockAt p o (forBlk cnd body o)) :
    p[o]? = some (.branch cnd (o + body.length + 2)) ∧
      BlockAt p (o + 1) body ∧ p[o + 1 + body.length]? = some (.jump o) :=
  blockAt_whileBlk_parts hb

end ControlBlocks

/-! ## §2. Reflective `SmallP` and `QFree` Checkers & Structural Rules -/

section SmallPAndQFree

/-- Largest non-register immediate, jump target, or macro id in a single instruction. -/
@[expose] def maxField : RAMInstr numRegs → Nat
  | .const _ v => v
  | .jump t | .branch _ t => t
  | .macro m _ _ _ _ => m
  | _ => 0

/-- Largest non-register immediate, jump target, or macro id across a block. -/
@[expose] def maxFields : List (RAMInstr numRegs) → Nat
  | [] => 0
  | i :: xs => max (maxField i) (maxFields xs)

@[simp] theorem maxFields_nil : maxFields [] = 0 := rfl

@[simp] theorem maxFields_cons (i : RAMInstr numRegs) (xs : List (RAMInstr numRegs)) :
    maxFields (i :: xs) = max (maxField i) (maxFields xs) := rfl

@[simp] theorem maxFields_append (xs ys : List (RAMInstr numRegs)) :
    maxFields (xs ++ ys) = max (maxFields xs) (maxFields ys) := by
  induction xs with
  | nil => simp [maxFields]
  | cons i xs ih => simp only [List.cons_append, maxFields_cons, ih, Nat.max_assoc]

theorem smallF_of_maxField_le {N : Nat} {i : RAMInstr numRegs} (h : maxField i ≤ N) :
    SmallF N i := by
  cases i <;> simp only [SmallF, maxField] at h ⊢ <;> trivial

theorem smallP_of_maxFields_le {N : Nat} :
    ∀ {xs : List (RAMInstr numRegs)}, maxFields xs ≤ N → SmallP N xs
  | [], _ => trivial
  | _ :: _, h => by
    simp only [maxFields, Nat.max_le] at h
    exact ⟨smallF_of_maxField_le h.1, smallP_of_maxFields_le h.2⟩

theorem smallP_of_maxFields_trans {N K : Nat} {xs : List (RAMInstr numRegs)}
    (hK : maxFields xs ≤ K) (hKN : K ≤ N) : SmallP N xs :=
  smallP_of_maxFields_le (le_trans hK hKN)

theorem smallP_mono {N M : Nat} (hNM : N ≤ M) :
    ∀ {xs : List (RAMInstr numRegs)}, SmallP N xs → SmallP M xs
  | [], _ => trivial
  | i :: _, ⟨h1, h2⟩ =>
    ⟨by cases i <;> simp only [SmallF] at h1 ⊢ <;> first | trivial | bound_solve,
      smallP_mono hNM h2⟩

theorem smallP_iteBlk {N o : Nat} (cnd : RAMCond numRegs) {blkE blkT : List (RAMInstr numRegs)}
    (hE : SmallP N blkE) (hT : SmallP N blkT) (ho : o + (blkE.length + 2 + blkT.length) ≤ N) :
    SmallP N (iteBlk cnd blkE blkT o) := by
  simp only [iteBlk, SmallP, SmallF, smallP_append]
  exact ⟨by bound_solve, hE, by bound_solve, hT⟩

theorem smallP_whileBlk {N o : Nat} (cnd : RAMCond numRegs) {body : List (RAMInstr numRegs)}
    (hB : SmallP N body) (ho : o + (body.length + 2) ≤ N) :
    SmallP N (whileBlk cnd body o) := by
  simp only [whileBlk, SmallP, SmallF, smallP_append]
  exact ⟨by bound_solve, hB, by bound_solve, trivial⟩

/-- Decidable Boolean recognizer for `QFree`. -/
@[expose] def qfreeCheck {r : Nat} : List (RAMInstr r) → Bool
  | [] => true
  | i :: xs => !isQuery i && qfreeCheck xs

@[simp] theorem qfreeCheck_nil {r : Nat} : qfreeCheck ([] : List (RAMInstr r)) = true := rfl

@[simp] theorem qfreeCheck_cons {r : Nat} (i : RAMInstr r) (xs : List (RAMInstr r)) :
    qfreeCheck (i :: xs) = (!isQuery i && qfreeCheck xs) := rfl

@[simp] theorem qfreeCheck_append {r : Nat} (xs ys : List (RAMInstr r)) :
    qfreeCheck (xs ++ ys) = (qfreeCheck xs && qfreeCheck ys) := by
  induction xs with
  | nil => simp [qfreeCheck]
  | cons i xs ih => simp only [List.cons_append, qfreeCheck_cons, ih, Bool.and_assoc]

theorem qfree_of_check {r : Nat} : ∀ {xs : List (RAMInstr r)}, qfreeCheck xs = true → QFree xs
  | [], _ => QFree.nil
  | _ :: _, h => by
    simp only [qfreeCheck, Bool.and_eq_true, Bool.not_eq_true'] at h
    exact QFree.cons h.1 (qfree_of_check h.2)

theorem qfree_of_isSimpleAll {r : Nat} :
    ∀ {xs : List (RAMInstr r)}, isSimpleAll xs = true → QFree xs
  | [], _ => QFree.nil
  | i :: _, h => by
    simp only [isSimpleAll, Bool.and_eq_true] at h
    exact QFree.cons (by cases i <;> simp [isSimple, isQuery] at h ⊢) (qfree_of_isSimpleAll h.2)

theorem qfree_iteBlk {r : Nat} (cnd : RAMCond r) {blkE blkT : List (RAMInstr r)} (o : Nat)
    (hE : QFree blkE) (hT : QFree blkT) : QFree (iteBlk cnd blkE blkT o) :=
  QFree.cons rfl (QFree.append hE (QFree.cons rfl hT))

theorem qfree_whileBlk {r : Nat} (cnd : RAMCond r) {body : List (RAMInstr r)} (o : Nat)
    (hB : QFree body) : QFree (whileBlk cnd body o) :=
  QFree.cons rfl (QFree.append hB (QFree.cons rfl QFree.nil))

end SmallPAndQFree

/-! ## §3. `Fits`, `RAMData`, `Function.update`, and `Repr` Frame Helpers -/

section FrameHelpers

theorem fits_mono {w a b : Nat} (h : Fits w b) (hab : a ≤ b) : Fits w a :=
  Nat.lt_of_le_of_lt hab h

theorem fits_zero {w : Nat} : Fits w 0 := Nat.two_pow_pos w

theorem fits_one {w : Nat} (hw : 1 ≤ w) : Fits w 1 := by unfold Fits; bound_solve

theorem fits_pow {w k c : Nat} (hw : k ≤ w) (hc : c < 2 ^ k) : Fits w c :=
  Nat.lt_of_lt_of_le hc (by bound_solve)

theorem fits64 {w c : Nat} (hw : 64 ≤ w) (hc : c < 2 ^ 64) : Fits w c := fits_pow hw hc

theorem fits_two_pow_sub_one {w : Nat} : Fits w (2 ^ w - 1) :=
  Nat.sub_lt (Nat.two_pow_pos w) Nat.one_pos

theorem fits_sub {w a b : Nat} (h : Fits w a) : Fits w (a - b) := fits_mono h (Nat.sub_le a b)
theorem fits_div {w a b : Nat} (h : Fits w a) : Fits w (a / b) := fits_mono h (Nat.div_le_self a b)
theorem fits_mod {w a b : Nat} (h : Fits w a) : Fits w (a % b) := fits_mono h (Nat.mod_le a b)
theorem fits_shiftRight {w a b : Nat} (h : Fits w a) : Fits w (a >>> b) :=
  fits_mono h (Nat.shiftRight_le a b)
theorem fits_and_left {w a b : Nat} (h : Fits w a) : Fits w (a &&& b) :=
  fits_mono h (Nat.and_le_left (n := a) (m := b))
theorem fits_and_right {w a b : Nat} (h : Fits w b) : Fits w (a &&& b) :=
  fits_mono h (Nat.and_le_right (n := a) (m := b))

theorem ramData_mk_regs {r : Nat} (regs : Fin r → Nat) (mem : Nat → Nat) :
    (RAMData.mk regs mem).regs = regs := rfl
theorem ramData_mk_mem {r : Nat} (regs : Fin r → Nat) (mem : Nat → Nat) :
    (RAMData.mk regs mem).mem = mem := rfl
theorem set_regs {r : Nat} (d : RAMData r) (i : Fin r) (v : Nat) :
    (d.set i v).regs = Function.update d.regs i v := rfl
theorem set_mem {r : Nat} (d : RAMData r) (i : Fin r) (v : Nat) :
    (d.set i v).mem = d.mem := rfl

theorem upd_self_eq {α : Type} [DecidableEq α] {β : Type} {f g : α → β} {a : α}
    {v w0 : β} (hg : g = Function.update f a v) (hv : v = w0) : g a = w0 := by
  rw [hg, Function.update_self, hv]

theorem upd_ne_eq {α : Type} [DecidableEq α] {β : Type} {f g : α → β} {a z : α}
    {v w0 : β} (hg : g = Function.update f a v) (hne : z ≠ a) (hz : f z = w0) : g z = w0 := by
  rw [hg, Function.update_of_ne hne, hz]

theorem repr_upd_outside {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {hb hp_cur a v : Nat} {m m' : Nat → Nat} (hm : m' = Function.update m a v)
    (hout : a < hb ∨ hp_cur ≤ a) (t : Ty S) (val : t.denote) (ptr : Nat)
    (hR : Repr w enc hb hp_cur m t val ptr) : Repr w enc hb hp_cur m' t val ptr :=
  Repr_stable w enc (fun _ _ _ => by rw [hm, Function.update_of_ne (by omega)]) t val ptr hR

theorem repr_congr_val {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {hb hp_cur : Nat} {m : Nat → Nat} (t : Ty S) {v1 v2 : t.denote} (hv : v1 = v2) (ptr : Nat)
    (hR : Repr w enc hb hp_cur m t v1 ptr) : Repr w enc hb hp_cur m t v2 ptr :=
  hv ▸ hR

end FrameHelpers

/-! ## §4. The 4-in-1 Judgment `DetBT4`, `DetBT4Ex`, Projections, and Structural Rules -/

section DetBT4Def

set_option linter.dupNamespace false

variable {ι : Type} {spec : OracleSpec ι}
  [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]

/-- **4-in-1 deterministic Word-RAM block judgment**: bundles `BlockAt`, `DetB` with
`TouchedBelow (B c)`, `SmallP N blk`, and `QFree blk`. -/
structure DetBT4 (w : Nat) (M : RAMMacros) (p : RAMProgram numRegs)
    (o : Nat) (blk : List (RAMInstr numRegs)) (N : Nat)
    (Pre : RAMCfg numRegs → Prop) (g : RAMCfg numRegs → RAMCfg numRegs)
    (Q : RAMCfg numRegs → RAMCfg numRegs → Prop) (t : Nat) (B : RAMCfg numRegs → Nat) : Prop where
  blockAt : BlockAt p o blk
  det : DetB (spec := spec) w M p o blk.length Pre g
    (fun c c' => Q c c' ∧ TouchedBelow (B c) c c') t
  small : SmallP N blk
  qfree : QFree blk

/-- Existential exit-function wrapper around `DetBT4`. -/
abbrev DetBT4Ex (w : Nat) (M : RAMMacros) (p : RAMProgram numRegs)
    (o : Nat) (blk : List (RAMInstr numRegs)) (N : Nat)
    (Pre : RAMCfg numRegs → Prop) (Q : RAMCfg numRegs → RAMCfg numRegs → Prop)
    (t : Nat) (B : RAMCfg numRegs → Nat) : Prop :=
  ∃ g, DetBT4 (spec := spec) w M p o blk N Pre g Q t B

variable {w : Nat} {M : RAMMacros} {p : RAMProgram numRegs}
  {o N t : Nat} {blk : List (RAMInstr numRegs)}
  {Pre : RAMCfg numRegs → Prop} {g : RAMCfg numRegs → RAMCfg numRegs}
  {Q : RAMCfg numRegs → RAMCfg numRegs → Prop} {B : RAMCfg numRegs → Nat}

theorem DetBT4.toDetB (h : DetBT4 (spec := spec) w M p o blk N Pre g Q t B) :
    DetB (spec := spec) w M p o blk.length Pre g Q t :=
  h.det.mono' (fun _ hc => hc) (fun _ _ _ hq => hq.1) le_rfl

theorem DetBT4.toBlockSpec (h : DetBT4 (spec := spec) w M p o blk N Pre g Q t B) :
    BlockSpec (spec := spec) w M p o blk.length Pre
      (fun c c' => c' = g c ∧ Q c c') t (fun c => pure (some (g c))) :=
  h.toDetB

theorem DetBT4.touched (h : DetBT4 (spec := spec) w M p o blk N Pre g Q t B)
    {c : RAMCfg numRegs} (hpc : c.pc = o) (hc : Pre c) : TouchedBelow (B c) c (g c) :=
  (h.det.facts hpc hc).2.1.2

theorem DetBT4.toBlockExitsTouched (h : DetBT4 (spec := spec) w M p o blk N Pre g Q t B) :
    BlockExitsTouched (spec := spec) w M p o blk.length Pre B :=
  blockExitsTouched_of_det h.det (fun _ hpc hc => h.touched hpc hc)

theorem DetBT4.toBlockTouched (h : DetBT4 (spec := spec) w M p o blk N Pre g Q t B) :
    BlockTouched (spec := spec) w M p o blk.length Pre B :=
  blockTouched_of_det h.det (fun _ hpc hc => h.touched hpc hc)

theorem DetBT4.toSmallP (h : DetBT4 (spec := spec) w M p o blk N Pre g Q t B) : SmallP N blk :=
  h.small

theorem DetBT4.toQFree (h : DetBT4 (spec := spec) w M p o blk N Pre g Q t B) : QFree blk :=
  h.qfree

theorem DetBT4.toNoQ (h : DetBT4 (spec := spec) w M p o blk N Pre g Q t B) :
    NoQ p o (o + blk.length) :=
  noQ_of_block h.blockAt h.qfree

theorem DetBT4.queries (h : DetBT4 (spec := spec) w M p o blk N Pre g Q t B)
    {c : RAMCfg numRegs} (hpc : c.pc = o) (hc : Pre c) : (g c).queries = c.queries :=
  h.det.queries h.toNoQ hpc hc

theorem DetBT4.facts (h : DetBT4 (spec := spec) w M p o blk N Pre g Q t B)
    {c : RAMCfg numRegs} (hpc : c.pc = o) (hc : Pre c) :
    (g c).pc = o + blk.length ∧ Q c (g c) ∧ TouchedBelow (B c) c (g c) ∧
      (g c).time ≤ c.time + t ∧ (g c).queries = c.queries := by
  obtain ⟨hpc', ⟨hq, htch⟩, htime⟩ := h.det.facts hpc hc
  exact ⟨hpc', hq, htch, htime, h.queries hpc hc⟩

theorem DetBT4.toEx (h : DetBT4 (spec := spec) w M p o blk N Pre g Q t B) :
    DetBT4Ex (spec := spec) w M p o blk N Pre Q t B :=
  ⟨g, h⟩

theorem DetBT4Ex.toDetB (h : DetBT4Ex (spec := spec) w M p o blk N Pre Q t B) :
    ∃ g, DetB (spec := spec) w M p o blk.length Pre g Q t :=
  let ⟨g, hg⟩ := h; ⟨g, hg.toDetB⟩

theorem DetBT4Ex.toBlockExitsTouched (h : DetBT4Ex (spec := spec) w M p o blk N Pre Q t B) :
    BlockExitsTouched (spec := spec) w M p o blk.length Pre B :=
  let ⟨_, hg⟩ := h; hg.toBlockExitsTouched

theorem DetBT4Ex.toBlockTouched (h : DetBT4Ex (spec := spec) w M p o blk N Pre Q t B) :
    BlockTouched (spec := spec) w M p o blk.length Pre B :=
  let ⟨_, hg⟩ := h; hg.toBlockTouched

theorem DetBT4Ex.toSmallP (h : DetBT4Ex (spec := spec) w M p o blk N Pre Q t B) : SmallP N blk :=
  let ⟨_, hg⟩ := h; hg.small

theorem DetBT4Ex.toQFree (h : DetBT4Ex (spec := spec) w M p o blk N Pre Q t B) : QFree blk :=
  let ⟨_, hg⟩ := h; hg.qfree

theorem DetBT4.mono {N' t' : Nat} {Pre' : RAMCfg numRegs → Prop}
    {Q' : RAMCfg numRegs → RAMCfg numRegs → Prop} {B' : RAMCfg numRegs → Nat}
    (h : DetBT4 (spec := spec) w M p o blk N Pre g Q t B)
    (hPre : ∀ c, Pre' c → Pre c)
    (hQ : ∀ c, c.pc = o → Pre' c → Q c (g c) → Q' c (g c))
    (ht : t ≤ t') (hB : ∀ c, c.pc = o → Pre' c → B c ≤ B' c) (hN : N ≤ N') :
    DetBT4 (spec := spec) w M p o blk N' Pre' g Q' t' B' where
  blockAt := h.blockAt
  det := h.det.mono' hPre
    (fun c hpc hc ⟨hq, htb⟩ => ⟨hQ c hpc hc hq, htb.mono (hB c hpc hc)⟩) ht
  small := smallP_mono hN h.small
  qfree := h.qfree

theorem DetBT4.mono' {t' : Nat} {Pre' : RAMCfg numRegs → Prop}
    {Q' : RAMCfg numRegs → RAMCfg numRegs → Prop}
    (h : DetBT4 (spec := spec) w M p o blk N Pre g Q t B)
    (hPre : ∀ c, Pre' c → Pre c)
    (hQ : ∀ c, c.pc = o → Pre' c → Q c (g c) → Q' c (g c)) (ht : t ≤ t') :
    DetBT4 (spec := spec) w M p o blk N Pre' g Q' t' B :=
  h.mono hPre hQ ht (fun _ _ _ => le_rfl) le_rfl

theorem DetBT4.mono_N {N' : Nat} (h : DetBT4 (spec := spec) w M p o blk N Pre g Q t B)
    (hN : N ≤ N') : DetBT4 (spec := spec) w M p o blk N' Pre g Q t B :=
  h.mono (fun _ hc => hc) (fun _ _ _ hq => hq) le_rfl (fun _ _ _ => le_rfl) hN

theorem DetBT4.mono_t {t' : Nat} (h : DetBT4 (spec := spec) w M p o blk N Pre g Q t B)
    (ht : t ≤ t') : DetBT4 (spec := spec) w M p o blk N Pre g Q t' B :=
  h.mono (fun _ hc => hc) (fun _ _ _ hq => hq) ht (fun _ _ _ => le_rfl) le_rfl

theorem DetBT4.congr_g {g' : RAMCfg numRegs → RAMCfg numRegs}
    (h : DetBT4 (spec := spec) w M p o blk N Pre g Q t B)
    (hg : ∀ c, c.pc = o → Pre c → g c = g' c) :
    DetBT4 (spec := spec) w M p o blk N Pre g' Q t B where
  blockAt := h.blockAt
  det := h.det.congr_g hg
  small := h.small
  qfree := h.qfree

theorem DetBT4.eq_blk {blk' : List (RAMInstr numRegs)}
    (h : DetBT4 (spec := spec) w M p o blk N Pre g Q t B) (heq : blk = blk') :
    DetBT4 (spec := spec) w M p o blk' N Pre g Q t B :=
  heq ▸ h

theorem DetBT4Ex.mono {N' t' : Nat} {Pre' : RAMCfg numRegs → Prop}
    {Q' : RAMCfg numRegs → RAMCfg numRegs → Prop} {B' : RAMCfg numRegs → Nat}
    (h : DetBT4Ex (spec := spec) w M p o blk N Pre Q t B)
    (hPre : ∀ c, Pre' c → Pre c)
    (hQ : ∀ c c', c.pc = o → Pre' c → Q c c' → Q' c c')
    (ht : t ≤ t') (hB : ∀ c, c.pc = o → Pre' c → B c ≤ B' c) (hN : N ≤ N') :
    DetBT4Ex (spec := spec) w M p o blk N' Pre' Q' t' B' :=
  let ⟨g, hg⟩ := h
  ⟨g, hg.mono hPre (fun c hpc hc hq => hQ c (g c) hpc hc hq) ht hB hN⟩

theorem DetBT4Ex.eq_blk {blk' : List (RAMInstr numRegs)}
    (h : DetBT4Ex (spec := spec) w M p o blk N Pre Q t B) (heq : blk = blk') :
    DetBT4Ex (spec := spec) w M p o blk' N Pre Q t B :=
  heq ▸ h

theorem detBT4_of_detB (hb : BlockAt p o blk)
    (hD : DetB (spec := spec) w M p o blk.length Pre g Q t)
    (hT : BlockTouched (spec := spec) w M p o blk.length Pre B)
    (hS : SmallP N blk) (hQ : QFree blk) :
    DetBT4 (spec := spec) w M p o blk N Pre g Q t B where
  blockAt := hb
  det := hD.mono' (fun _ hc => hc)
    (fun _ hpc hc hq => ⟨hq, touchedBelow_of_det hD hT hpc hc⟩) le_rfl
  small := hS
  qfree := hQ

theorem detBT4_of_detB_touched (hb : BlockAt p o blk)
    (hD : DetB (spec := spec) w M p o blk.length Pre g Q t)
    (hT : ∀ c, c.pc = o → Pre c → TouchedBelow (B c) c (g c))
    (hS : SmallP N blk) (hQ : QFree blk) :
    DetBT4 (spec := spec) w M p o blk N Pre g Q t B where
  blockAt := hb
  det := hD.mono' (fun _ hc => hc) (fun c hpc hc hq => ⟨hq, hT c hpc hc⟩) le_rfl
  small := hS
  qfree := hQ

end DetBT4Def

/-! ## §5. Compositional `DetBT4` Rules -/

section Combinators

variable {ι : Type} {spec : OracleSpec ι}
  [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
  {w : Nat} {M : RAMMacros} {p : RAMProgram numRegs}

theorem detBT4_nil (o N : Nat) (Pre : RAMCfg numRegs → Prop) (B : RAMCfg numRegs → Nat) :
    DetBT4 (spec := spec) w M p o [] N Pre id (fun c c' => c' = c) 0 B where
  blockAt := blockAt_nil o
  det := (det_straight (spec := spec) (w := w) (M := M) (p := p) [] o (blockAt_nil o)).mono'
    (fun _ _ => trivial) (fun c _ _ _ => ⟨rfl, TouchedBelow.refl (B c) c⟩) le_rfl
  small := trivial
  qfree := QFree.nil

theorem detBT4Ex_vac {o N t : Nat} {blk : List (RAMInstr numRegs)}
    {Pre : RAMCfg numRegs → Prop} {Q : RAMCfg numRegs → RAMCfg numRegs → Prop}
    {B : RAMCfg numRegs → Nat}
    (hb : BlockAt p o blk) (hS : SmallP N blk) (hQ : QFree blk)
    (hF : ∀ c, Pre c → False) :
    DetBT4Ex (spec := spec) w M p o blk N Pre Q t B :=
  ⟨id, ⟨hb, (det_vac o blk.length t id (fun _ _ => False)).mono'
    hF (fun _ _ hc _ => (hF _ hc).elim) le_rfl, hS, hQ⟩⟩

theorem detBT4_straight (is : List (RAMInstr numRegs)) (o N : Nat)
    {Pre : RAMCfg numRegs → Prop} {B : RAMCfg numRegs → Nat}
    (hb : BlockAt p o is) (hsafe : ∀ c, Pre c → SafeAll w is c)
    (htch : ∀ c, Pre c → InstrsTouchedBelow (B c) is c)
    (hS : SmallP N is) (hQ : QFree is) :
    DetBT4 (spec := spec) w M p o is N Pre (execs is) (fun _ _ => True) is.length B where
  blockAt := hb
  det := (det_straight (spec := spec) (w := w) (M := M) (p := p) is o hb).mono'
    hsafe (fun c _ hc _ => ⟨trivial, execs_touchedBelow (htch c hc)⟩) le_rfl
  small := hS
  qfree := hQ

theorem detBT4_straight_reflective (is : List (RAMInstr numRegs)) (o N : Nat)
    {Pre : RAMCfg numRegs → Prop} {Q : RAMCfg numRegs → RAMCfg numRegs → Prop}
    {B : RAMCfg numRegs → Nat}
    (hb : BlockAt p o is) (hsim : isSimpleAll is = true) (hmax : maxFields is ≤ N)
    (hsafe : ∀ c, Pre c → SafeAll w is c) (htch : ∀ c, Pre c → InstrsTouchedBelow (B c) is c)
    (hQ : ∀ c, c.pc = o → Pre c → Q c (execs is c)) :
    DetBT4 (spec := spec) w M p o is N Pre (execs is) Q is.length B :=
  (detBT4_straight is o N hb hsafe htch (smallP_of_maxFields_le hmax)
    (qfree_of_isSimpleAll hsim)).mono' (fun _ hc => hc) (fun c hpc hc _ => hQ c hpc hc) le_rfl

theorem detBT4_seq {o N tA tB : Nat} {blkA blkB : List (RAMInstr numRegs)}
    {PreA PreB : RAMCfg numRegs → Prop} {gA gB : RAMCfg numRegs → RAMCfg numRegs}
    {QA QB : RAMCfg numRegs → RAMCfg numRegs → Prop} {BA BB B : RAMCfg numRegs → Nat}
    (hA : DetBT4 (spec := spec) w M p o blkA N PreA gA QA tA BA)
    (hB : DetBT4 (spec := spec) w M p (o + blkA.length) blkB N PreB gB QB tB BB)
    (hmid : ∀ c, c.pc = o → PreA c → QA c (gA c) → PreB (gA c))
    (hBA : ∀ c, c.pc = o → PreA c → BA c ≤ B c)
    (hBB : ∀ c, c.pc = o → PreA c → QA c (gA c) → BB (gA c) ≤ B c) :
    DetBT4 (spec := spec) w M p o (blkA ++ blkB) N PreA (fun c => gB (gA c))
      (fun c c'' => QA c (gA c) ∧ QB (gA c) c'') (tA + tB) B where
  blockAt := blockAt_join hA.blockAt hB.blockAt
  det := by
    have hseq := det_seq hA.det hB.det (fun c hpc hc hq => hmid c hpc hc hq.1)
    rw [List.length_append]
    exact hseq.mono' (fun _ hc => hc)
      (fun c hpc hc ⟨⟨hqa, hta⟩, ⟨hqb, htb⟩⟩ =>
        ⟨⟨hqa, hqb⟩, (hta.mono (hBA c hpc hc)).trans (htb.mono (hBB c hpc hc hqa))⟩) le_rfl
  small := smallP_append.mpr ⟨hA.small, hB.small⟩
  qfree := QFree.append hA.qfree hB.qfree

theorem detBT4_seq_post {o N tA tB t : Nat} {blkA blkB : List (RAMInstr numRegs)}
    {PreA PreB : RAMCfg numRegs → Prop} {gA gB : RAMCfg numRegs → RAMCfg numRegs}
    {QA QB Q : RAMCfg numRegs → RAMCfg numRegs → Prop} {BA BB B : RAMCfg numRegs → Nat}
    (hA : DetBT4 (spec := spec) w M p o blkA N PreA gA QA tA BA)
    (hB : DetBT4 (spec := spec) w M p (o + blkA.length) blkB N PreB gB QB tB BB)
    (hmid : ∀ c, c.pc = o → PreA c → QA c (gA c) → PreB (gA c))
    (hBA : ∀ c, c.pc = o → PreA c → BA c ≤ B c)
    (hBB : ∀ c, c.pc = o → PreA c → QA c (gA c) → BB (gA c) ≤ B c)
    (hQ : ∀ c, c.pc = o → PreA c → QA c (gA c) → QB (gA c) (gB (gA c)) → Q c (gB (gA c)))
    (ht : tA + tB ≤ t := by omega) :
    DetBT4 (spec := spec) w M p o (blkA ++ blkB) N PreA (fun c => gB (gA c)) Q t B :=
  (detBT4_seq hA hB hmid hBA hBB).mono' (fun _ hc => hc)
    (fun c hpc hc ⟨hqa, hqb⟩ => hQ c hpc hc hqa hqb) ht

theorem detBT4Ex_seq {o oB N tA tB t : Nat} {blkA blkB : List (RAMInstr numRegs)}
    {Pre Mid Post : RAMCfg numRegs → Prop} {BA BB B : RAMCfg numRegs → Nat}
    (hA : DetBT4Ex (spec := spec) w M p o blkA N Pre (fun _ c' => Mid c') tA BA)
    (hB : DetBT4Ex (spec := spec) w M p oB blkB N Mid (fun _ c'' => Post c'') tB BB)
    (ho : o + blkA.length = oB := by simp; try omega)
    (hBA : ∀ c, c.pc = o → Pre c → BA c ≤ B c)
    (hBB : ∀ c c', c.pc = o → Pre c → Mid c' → BB c' ≤ B c)
    (ht : tA + tB ≤ t := by omega) :
    DetBT4Ex (spec := spec) w M p o (blkA ++ blkB) N Pre (fun _ c'' => Post c'') t B := by
  subst ho; obtain ⟨gA, hgA⟩ := hA; obtain ⟨gB, hgB⟩ := hB
  exact ⟨_, (detBT4_seq hgA hgB (fun _ _ _ hm => hm) hBA
    (fun c hpc hc hm => hBB c (gA c) hpc hc hm)).mono'
    (fun _ hc => hc) (fun _ _ _ h => h.2) ht⟩

theorem detBT4_seq3 {o N tA tB tC : Nat} {blkA blkB blkC : List (RAMInstr numRegs)}
    {PreA PreB PreC : RAMCfg numRegs → Prop} {gA gB gC : RAMCfg numRegs → RAMCfg numRegs}
    {QA QB QC : RAMCfg numRegs → RAMCfg numRegs → Prop} {BA BB BC B : RAMCfg numRegs → Nat}
    (hA : DetBT4 (spec := spec) w M p o blkA N PreA gA QA tA BA)
    (hB : DetBT4 (spec := spec) w M p (o + blkA.length) blkB N PreB gB QB tB BB)
    (hC : DetBT4 (spec := spec) w M p (o + blkA.length + blkB.length) blkC N PreC gC QC tC BC)
    (hAB : ∀ c, c.pc = o → PreA c → QA c (gA c) → PreB (gA c))
    (hBC : ∀ c, c.pc = o → PreA c → QA c (gA c) → QB (gA c) (gB (gA c)) → PreC (gB (gA c)))
    (hBA : ∀ c, c.pc = o → PreA c → BA c ≤ B c)
    (hBB : ∀ c, c.pc = o → PreA c → QA c (gA c) → BB (gA c) ≤ B c)
    (hBCt : ∀ c, c.pc = o → PreA c → QA c (gA c) → QB (gA c) (gB (gA c)) →
      BC (gB (gA c)) ≤ B c) :
    DetBT4 (spec := spec) w M p o (blkA ++ blkB ++ blkC) N PreA (fun c => gC (gB (gA c)))
      (fun c c''' => (QA c (gA c) ∧ QB (gA c) (gB (gA c))) ∧ QC (gB (gA c)) c''')
      (tA + tB + tC) B :=
  detBT4_seq (detBT4_seq hA hB hAB hBA hBB)
    (by simpa [List.length_append, Nat.add_assoc] using hC)
    (fun c hpc hc ⟨hqa, hqb⟩ => hBC c hpc hc hqa hqb)
    (fun _ _ _ => le_rfl)
    (fun c hpc hc ⟨hqa, hqb⟩ => hBCt c hpc hc hqa hqb)

theorem detBT4_ite_true {o N tT : Nat} (cnd : RAMCond numRegs)
    {blkE blkT : List (RAMInstr numRegs)} {Pre PreT : RAMCfg numRegs → Prop}
    {gT : RAMCfg numRegs → RAMCfg numRegs} {QT : RAMCfg numRegs → RAMCfg numRegs → Prop}
    {BT B : RAMCfg numRegs → Nat}
    (hb : BlockAt p o (iteBlk cnd blkE blkT o)) (hE_small : SmallP N blkE) (hE_qfree : QFree blkE)
    (hT : DetBT4 (spec := spec) w M p (o + blkE.length + 2) blkT N PreT gT QT tT BT)
    (hoN : o + (blkE.length + 2 + blkT.length) ≤ N)
    (hcnd : ∀ c, c.pc = o → Pre c → condHolds c cnd = true)
    (hPT : ∀ c, c.pc = o → Pre c → PreT (goto c (o + blkE.length + 2)))
    (hBT : ∀ c, c.pc = o → Pre c → BT (goto c (o + blkE.length + 2)) ≤ B c) :
    DetBT4 (spec := spec) w M p o (iteBlk cnd blkE blkT o) N Pre
      (fun c => gT (goto c (o + blkE.length + 2)))
      (fun c c' => QT (goto c (o + blkE.length + 2)) c') (tT + 2) B where
  blockAt := hb
  det := by
    obtain ⟨hbr, -, hj, -⟩ := blockAt_iteBlk_parts hb
    rw [iteBlk_length]
    exact (det_ite_true cnd hbr hj hT.det hcnd hPT).mono' (fun _ hc => hc)
      (fun c hpc hc ⟨hqt, htt⟩ =>
        ⟨hqt, (TouchedBelow.goto_left.mp htt).mono (hBT c hpc hc)⟩) le_rfl
  small := smallP_iteBlk cnd hE_small hT.small hoN
  qfree := qfree_iteBlk cnd o hE_qfree hT.qfree

theorem detBT4_ite_false {o N tE : Nat} (cnd : RAMCond numRegs)
    {blkE blkT : List (RAMInstr numRegs)} {Pre PreE : RAMCfg numRegs → Prop}
    {gE : RAMCfg numRegs → RAMCfg numRegs} {QE : RAMCfg numRegs → RAMCfg numRegs → Prop}
    {BE B : RAMCfg numRegs → Nat}
    (hb : BlockAt p o (iteBlk cnd blkE blkT o))
    (hE : DetBT4 (spec := spec) w M p (o + 1) blkE N PreE gE QE tE BE)
    (hT_small : SmallP N blkT) (hT_qfree : QFree blkT)
    (hoN : o + (blkE.length + 2 + blkT.length) ≤ N)
    (hcnd : ∀ c, c.pc = o → Pre c → condHolds c cnd = false)
    (hPE : ∀ c, c.pc = o → Pre c → PreE (goto c (o + 1)))
    (hBE : ∀ c, c.pc = o → Pre c → BE (goto c (o + 1)) ≤ B c) :
    DetBT4 (spec := spec) w M p o (iteBlk cnd blkE blkT o) N Pre
      (fun c => goto (gE (goto c (o + 1))) (o + (blkE.length + 2 + blkT.length)))
      (fun c _ => QE (goto c (o + 1)) (gE (goto c (o + 1)))) (tE + 2) B where
  blockAt := hb
  det := by
    obtain ⟨hbr, -, hj, -⟩ := blockAt_iteBlk_parts hb
    rw [iteBlk_length]
    exact (det_ite_false cnd hbr hj hE.det hcnd hPE).mono' (fun _ hc => hc)
      (fun c hpc hc ⟨hqe, hte⟩ =>
        ⟨hqe, (TouchedBelow.goto_right.mpr (TouchedBelow.goto_left.mp hte)).mono
          (hBE c hpc hc)⟩) le_rfl
  small := smallP_iteBlk cnd hE.small hT_small hoN
  qfree := qfree_iteBlk cnd o hE.qfree hT_qfree

theorem detBT4_loopDone {o N : Nat} (cnd : RAMCond numRegs) {body : List (RAMInstr numRegs)}
    (Pre : RAMCfg numRegs → Prop) (B : RAMCfg numRegs → Nat)
    (hb : BlockAt p o (whileBlk cnd body o))
    (hB_small : SmallP N body) (hB_qfree : QFree body)
    (hoN : o + (body.length + 2) ≤ N)
    (hPreGoto : ∀ c pc', Pre c → Pre (goto c pc'))
    (hcnd : ∀ c, c.pc = o → Pre c → condHolds c cnd = true) :
    DetBT4 (spec := spec) w M p o (whileBlk cnd body o) N Pre
      (fun c => goto c (o + body.length + 2)) (fun _ c' => Pre c') 1 B where
  blockAt := hb
  det := by
    obtain ⟨hbr, -, -⟩ := blockAt_whileBlk_parts hb
    rw [whileBlk_length]
    refine det_of ?_
    have h0 := (spec_branch (spec := spec) (w := w) (M := M) (o := o) cnd (o + body.length + 2)
      hbr (by bound_solve)).mono (Pre' := fun c => c.pc = o ∧ Pre c) (fun _ h => h.1)
      (fun _ _ _ h => h) le_rfl
    have h1 := CodeSpec.widen (lo := o) (hi := o + (body.length + 2)) ⟨le_rfl, by bound_solve⟩ h0
      fun c _ ⟨hc, hp0⟩ h => by rw [h, hcnd c hc hp0]; simp only [ite_true, goto_pc, InR]; bound_solve
    exact (h1.mono (fun _ h => h) (by
      rintro c _ ⟨hc, hp0⟩ rfl; rw [hcnd c hc hp0]
      exact ⟨by simp; bound_solve, hPreGoto c _ hp0, TouchedBelow.goto_self (B c) c _⟩) le_rfl).congr_f
      fun c ⟨hc, hp0⟩ => by simp [hcnd c hc hp0]
  small := smallP_whileBlk cnd hB_small hoN
  qfree := qfree_whileBlk cnd o hB_qfree

theorem detBT4_loopStep {o N t1 t2 : Nat} (cnd : RAMCond numRegs)
    {body : List (RAMInstr numRegs)} (Pre Mid Post : RAMCfg numRegs → Prop)
    {g1 g2 : RAMCfg numRegs → RAMCfg numRegs} {B1 B2 B : RAMCfg numRegs → Nat}
    (hb : BlockAt p o (whileBlk cnd body o)) (hoN : o + (body.length + 2) ≤ N)
    (hPreGoto : ∀ c pc', Pre c → Pre (goto c pc'))
    (hMidGoto : ∀ c pc', Mid c → Mid (goto c pc'))
    (hcnd : ∀ c, c.pc = o → Pre c → condHolds c cnd = false)
    (hBody : DetBT4 (spec := spec) w M p (o + 1) body N Pre g1 (fun _ c1 => Mid c1) t1 B1)
    (hRest : DetBT4 (spec := spec) w M p o (whileBlk cnd body o) N Mid g2
      (fun _ c2 => Post c2) t2 B2)
    (hB1 : ∀ c, c.pc = o → Pre c → B1 (goto c (o + 1)) ≤ B c)
    (hB2 : ∀ c, c.pc = o → Pre c → B2 (goto (g1 (goto c (o + 1))) o) ≤ B c) :
    DetBT4 (spec := spec) w M p o (whileBlk cnd body o) N Pre
      (fun c => g2 (goto (g1 (goto c (o + 1))) o)) (fun _ c2 => Post c2) (t1 + 2 + t2) B where
  blockAt := hb
  det := by
    obtain ⟨hbr, -, hj⟩ := blockAt_whileBlk_parts hb
    rw [whileBlk_length]
    refine det_of ?_
    have hBJ := jumpAfter (hBody.det : BlockSpec (spec := spec) w M p (o + 1) body.length Pre
      (fun c0 c1 => c1 = g1 c0 ∧ Mid c1 ∧ TouchedBelow (B1 c0) c0 c1) t1
      (fun c => pure (some (g1 c)))) hj (by simp only [InR]; bound_solve)
    have hR0 := hRest.det; rw [whileBlk_length] at hR0
    have hC := CodeSpec.seq' (lo := o) (hi := o + (body.length + 2))
      ⟨by bound_solve, by bound_solve⟩ hBJ
      (hR0.mono (fun _ h => h) (fun _ _ _ h => And.intro h.1 h.2.2) le_rfl)
      fun _ _ _ h => by obtain ⟨h1, c1, ⟨_, hm, -⟩, rfl⟩ := h; exact ⟨h1, hMidGoto c1 o hm⟩
    have hA := (spec_branch (spec := spec) (w := w) (M := M) (o := o) cnd (o + body.length + 2)
      hbr (by bound_solve)).mono (Pre' := fun c => c.pc = o ∧ Pre c) (fun _ h => h.1)
      (fun _ _ _ h => h) le_rfl
    refine ((CodeSpec.seq' ⟨le_rfl, by bound_solve⟩ hA hC ?_).congr_f ?_).mono (fun _ h => h) ?_
      (by bound_solve)
    · rintro c _ ⟨hc, hp0⟩ rfl; rw [hcnd c hc hp0]; exact ⟨by simp, hPreGoto c _ hp0⟩
    · rintro c ⟨hc, hp0⟩; simp [hcnd c hc hp0, obind_pure_some]
    · rintro c c2 ⟨hpc, hp0⟩ ⟨_, rfl, _, ⟨_, _, ⟨rfl, _, ht1⟩, rfl⟩, hpc2, hpost, ht2⟩
      rw [hcnd c hpc hp0] at ht1 ht2
      simp only [Bool.false_eq_true, ite_false] at ht1 ht2
      exact ⟨hpc2, hpost, (TouchedBelow.goto_right.mpr
        ((TouchedBelow.goto_left.mp ht1).mono (hB1 c hpc hp0))).trans
        (ht2.mono (hB2 c hpc hp0))⟩
  small := smallP_whileBlk cnd hBody.small hoN
  qfree := qfree_whileBlk cnd o hBody.qfree

private theorem loopG_touchedBelow {o lb : Nat} {gB : RAMCfg numRegs → RAMCfg numRegs}
    (Inv : Nat → RAMCfg numRegs → Prop) (B : RAMCfg numRegs → Nat)
    (hInvGoto : ∀ k c pc', Inv k c → Inv k (goto c pc'))
    (hBgoto : ∀ c pc', B (goto c pc') = B c)
    (hStep : ∀ k c, Inv (k + 1) c →
      Inv k (gB (goto c (o + 1))) ∧ TouchedBelow (B c) (goto c (o + 1)) (gB (goto c (o + 1))) ∧
        B (gB (goto c (o + 1))) ≤ B c) :
    ∀ K c, Inv K c → TouchedBelow (B c) c (loopG o (o + lb + 2) gB K c)
  | 0, c, _ => TouchedBelow.goto_self (B c) c _
  | k + 1, c, hc => by
    obtain ⟨hInv', ht1, hB'⟩ := hStep k c hc
    have hRec := loopG_touchedBelow (lb := lb) Inv B hInvGoto hBgoto hStep k
      (goto (gB (goto c (o + 1))) o) (hInvGoto k _ o hInv')
    rw [hBgoto] at hRec
    exact (TouchedBelow.goto_right.mpr (TouchedBelow.goto_left.mp ht1)).trans (hRec.mono hB')

private theorem detBT4_forV {o N : Nat} (tB : Nat → Nat) (cnd : RAMCond numRegs)
    {body : List (RAMInstr numRegs)} (Inv : Nat → RAMCfg numRegs → Prop)
    {gB : RAMCfg numRegs → RAMCfg numRegs} (B : RAMCfg numRegs → Nat)
    (hb : BlockAt p o (forBlk cnd body o)) (hB_small : SmallP N body) (hB_qfree : QFree body)
    (hoN : o + (body.length + 2) ≤ N)
    (hInv : ∀ k c pc', Inv k c → Inv k (goto c pc'))
    (hBgoto : ∀ c pc', B (goto c pc') = B c)
    (hcnd0 : ∀ c, c.pc = o → Inv 0 c → condHolds c cnd = true)
    (hcndS : ∀ k c, c.pc = o → Inv (k + 1) c → condHolds c cnd = false)
    (hBody : ∀ k, DetBT4 (spec := spec) w M p (o + 1) body N (Inv (k + 1)) gB
      (fun _ c' => Inv k c') (tB k) B)
    (hBmono : ∀ k c, Inv (k + 1) c → B (gB (goto c (o + 1))) ≤ B c) (K : Nat) :
    DetBT4 (spec := spec) w M p o (forBlk cnd body o) N (Inv K)
      (loopG o (o + body.length + 2) gB K) (fun _ c' => Inv 0 c') (loopT tB K) B where
  blockAt := hb
  det := by
    obtain ⟨hbr, -, hj⟩ := blockAt_forBlk_parts hb
    rw [forBlk_length]
    refine (det_loopV (spec := spec) (w := w) (M := M) (p := p) tB cnd Inv hbr hj hInv hcnd0
      hcndS (fun k => (hBody k).toDetB) K).mono' (fun _ hc => hc) (fun c _ hc h0 => ⟨h0, ?_⟩) le_rfl
    refine loopG_touchedBelow Inv B hInv hBgoto (fun k c' hc' => ?_) K c hc
    have hf := (hBody k).facts (c := goto c' (o + 1)) (by simp) (hInv (k + 1) c' (o + 1) hc')
    rw [hBgoto] at hf
    exact ⟨hf.2.1, hf.2.2.1, hBmono k c' hc'⟩
  small := smallP_whileBlk cnd hB_small hoN
  qfree := qfree_whileBlk cnd o hB_qfree

private theorem loopT_const (tB K : Nat) : loopT (fun _ => tB) K = K * (tB + 2) + 1 := by
  induction K with
  | zero => simp [loopT_zero]
  | succ k ih => rw [loopT_succ, ih]; nat_ring

theorem detBT4_for {o N tB : Nat} (cnd : RAMCond numRegs) {body : List (RAMInstr numRegs)}
    (Inv : Nat → RAMCfg numRegs → Prop) {gB : RAMCfg numRegs → RAMCfg numRegs}
    (B : RAMCfg numRegs → Nat)
    (hb : BlockAt p o (forBlk cnd body o)) (hB_small : SmallP N body) (hB_qfree : QFree body)
    (hoN : o + (body.length + 2) ≤ N)
    (hInv : ∀ k c pc', Inv k c → Inv k (goto c pc'))
    (hBgoto : ∀ c pc', B (goto c pc') = B c)
    (hcnd0 : ∀ c, c.pc = o → Inv 0 c → condHolds c cnd = true)
    (hcndS : ∀ k c, c.pc = o → Inv (k + 1) c → condHolds c cnd = false)
    (hBody : ∀ k, DetBT4 (spec := spec) w M p (o + 1) body N (Inv (k + 1)) gB
      (fun _ c' => Inv k c') tB B)
    (hBmono : ∀ k c, Inv (k + 1) c → B (gB (goto c (o + 1))) ≤ B c) (K : Nat) :
    DetBT4 (spec := spec) w M p o (forBlk cnd body o) N (Inv K)
      (loopG o (o + body.length + 2) gB K) (fun _ c' => Inv 0 c') (K * (tB + 2) + 1) B :=
  (detBT4_forV (fun _ => tB) cnd Inv B hb hB_small hB_qfree hoN hInv hBgoto hcnd0 hcndS hBody
    hBmono K).mono_t (loopT_const tB K).le

theorem detBT4_forK {o N : Nat} (tB : Nat → Nat) (cnd : RAMCond numRegs)
    {body : List (RAMInstr numRegs)} (Inv : Nat → RAMCfg numRegs → Prop)
    (κ : RAMCfg numRegs → Nat) (B : RAMCfg numRegs → Nat)
    (hb : BlockAt p o (forBlk cnd body o)) (hB_small : SmallP N body) (hB_qfree : QFree body)
    (hoN : o + (body.length + 2) ≤ N)
    (hInv : ∀ k c pc', Inv k c → Inv k (goto c pc'))
    (hBgoto : ∀ c pc', B (goto c pc') = B c)
    (hcnd0 : ∀ c, c.pc = o → Inv 0 c → condHolds c cnd = true)
    (hcndS : ∀ k c, c.pc = o → Inv (k + 1) c → condHolds c cnd = false)
    (hκ : ∀ k c, Inv (k + 1) c → κ c = k + 1)
    (hBody : ∀ k, DetBT4Ex (spec := spec) w M p (o + 1) body N (Inv (k + 1))
      (fun c c' => Inv k c' ∧ B c' ≤ B c) (tB k) B) (K : Nat) :
    DetBT4Ex (spec := spec) w M p o (forBlk cnd body o) N (Inv K)
      (fun _ c' => Inv 0 c') (loopT tB K) B := by
  classical
  choose G hG using hBody
  refine ⟨_, detBT4_forV tB cnd Inv (gB := fun c => G (κ c - 1) c) B hb hB_small hB_qfree hoN
    hInv hBgoto hcnd0 hcndS ?_ ?_ K⟩
  · exact fun k => ((hG k).congr_g (fun c _ hc => by rw [hκ k c hc]; rfl)).mono'
      (fun _ hc => hc) (fun _ _ _ hq => hq.1) le_rfl
  · intro k c hc
    have hInv1 := hInv (k + 1) c (o + 1) hc
    have hle := ((hG k).facts (c := goto c (o + 1)) (by simp) hInv1).2.1.2
    rw [hκ k (goto c (o + 1)) hInv1]; rwa [hBgoto] at hle

theorem detBT4_for_ex {o N tB : Nat} (cnd : RAMCond numRegs)
    {body : List (RAMInstr numRegs)} (Inv : Nat → RAMCfg numRegs → Prop)
    (B : RAMCfg numRegs → Nat)
    (hb : BlockAt p o (forBlk cnd body o)) (hB_small : SmallP N body) (hB_qfree : QFree body)
    (hoN : o + (body.length + 2) ≤ N)
    (hInv : ∀ k c pc', Inv k c → Inv k (goto c pc'))
    (hBgoto : ∀ c pc', B (goto c pc') = B c)
    (hcnd0 : ∀ c, c.pc = o → Inv 0 c → condHolds c cnd = true)
    (hcndS : ∀ k c, c.pc = o → Inv (k + 1) c → condHolds c cnd = false)
    (hBody : ∀ k, DetBT4Ex (spec := spec) w M p (o + 1) body N (Inv (k + 1))
      (fun c c' => Inv k c' ∧ B c' ≤ B c) tB B) (K : Nat) :
    DetBT4Ex (spec := spec) w M p o (forBlk cnd body o) N (Inv K)
      (fun _ c' => Inv 0 c') (K * (tB + 2) + 1) B := by
  induction K with
  | zero =>
    exact ⟨_, (detBT4_loopDone cnd (Inv 0) B hb hB_small hB_qfree hoN (hInv 0) hcnd0).mono_t
      (by bound_solve)⟩
  | succ k ih =>
    obtain ⟨gB, hgB⟩ := hBody k; obtain ⟨gR, hgR⟩ := ih
    refine ⟨_, (detBT4_loopStep cnd (Inv (k + 1)) (Inv k) (Inv 0) hb hoN (hInv (k + 1)) (hInv k)
      (hcndS k) (hgB.mono' (fun _ hc => hc) (fun _ _ _ hq => hq.1) le_rfl) hgR
      (fun _ _ _ => by rw [hBgoto]) fun c _ hc => ?_).mono_t
      (show tB + 2 + (k * (tB + 2) + 1) = (k + 1) * (tB + 2) + 1 by nat_ring).le⟩
    have hf := hgB.facts (c := goto c (o + 1)) (by simp) (hInv (k + 1) c (o + 1) hc)
    simpa [hBgoto] using hf.2.1.2

theorem detBT4_param {α : Type} {o N t : Nat} {blk : List (RAMInstr numRegs)}
    (Pre : RAMCfg numRegs → Prop) (φ : RAMCfg numRegs → α)
    (Pa : α → RAMCfg numRegs → Prop) (Q : RAMCfg numRegs → RAMCfg numRegs → Prop)
    (B : RAMCfg numRegs → Nat)
    (hb : BlockAt p o blk) (hS : SmallP N blk) (hQ : QFree blk)
    (hPa : ∀ c, Pre c → Pa (φ c) c)
    (h : ∀ a : α, DetBT4Ex (spec := spec) w M p o blk N (Pa a) Q t B) :
    DetBT4Ex (spec := spec) w M p o blk N Pre Q t B := by
  classical
  choose G hG using h
  exact ⟨fun c => G (φ c) c,
    ⟨hb, { run := fun c ⟨hpc, hc⟩ T hT => (hG (φ c)).det.run c ⟨hpc, hPa c hc⟩ T hT
           post := fun c ⟨hpc, hc⟩ c' hc' => (hG (φ c)).det.post c ⟨hpc, hPa c hc⟩ c' hc' },
      hS, hQ⟩⟩

theorem detBT4_param_wit {α : Type} {o N t : Nat} {blk : List (RAMInstr numRegs)}
    {Pre : RAMCfg numRegs → Prop} {Q : RAMCfg numRegs → RAMCfg numRegs → Prop}
    {B : RAMCfg numRegs → Nat}
    (hb : BlockAt p o blk) (hS : SmallP N blk) (hQ : QFree blk)
    (param : RAMCfg numRegs → α)
    (h : ∀ v : α, (∃ c, Pre c ∧ param c = v) →
      DetBT4Ex (spec := spec) w M p o blk N (fun c => Pre c ∧ param c = v) Q t B) :
    DetBT4Ex (spec := spec) w M p o blk N Pre Q t B :=
  detBT4_param Pre param (fun v c => Pre c ∧ param c = v) Q B hb hS hQ (fun _ hc => ⟨hc, rfl⟩)
    fun v => by
      classical
      by_cases hv : ∃ c, Pre c ∧ param c = v
      · exact h v hv
      · exact detBT4Ex_vac hb hS hQ fun c hc => hv ⟨c, hc⟩

end Combinators

end Computational.Proofs.WordRAM.Compile.RamSymExec.DetBT4
