/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public meta import Lean -- shake: keep
public import Computational.Proofs.WordRAM.Compile.RamSymExec.DetBT4  -- proof-setup: allow-public-import
import ProofLib.Solvers
meta import ProofLib.Solvers

/-!
# Verified Reflective Word-RAM Symbolic Evaluator & `ram_symexec` Tactic (`SymExec`)

Untrusted, proof-only, `std3`-axiom-clean reflective symbolic execution engine for native
Word-RAM programs (`RAMInstr`), layered on `DetBT4`, with standalone syntactic frame checkers
(`NoStore`, `AvoidRegs`, `OnlyWrites`) and proof-producing tactics (`ram_fits`, `ram_smallp`,
`ram_qfree`, `ram_frame`, `ram_symexec`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.RamSymExec.SymExec

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMData RAMInstr RAMBinOp Fits)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs Safe SafeAll)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (QFree)
open Computational.Proofs.WordRAM.Compile.Touched.Basic (isSimple isSimpleAll
  InstrTouchedBelow InstrsTouchedBelow)
open Computational.Proofs.WordRAM.Compile.RamSymExec.DetBT4 (DetBT4 maxFields
  smallP_of_maxFields_le qfree_of_isSimpleAll detBT4_straight)

/-! ## §1. Symbolic Expressions, Memory, and Constant/Offset Canonicalization -/

section SymExprMem

mutual
  /-- Deeply embedded symbolic Word-RAM expression over initial configuration data. -/
  inductive SymExpr (r : Nat) where
    | const (v : Nat)
    | initReg (i : Fin r)
    | bin (op : RAMBinOp) (lhs rhs : SymExpr r)
    | load (m : SymMem r) (addr : SymExpr r)

  /-- Deeply embedded symbolic Word-RAM memory (chronological store log atop initial memory). -/
  inductive SymMem (r : Nat) where
    | init
    | store (base : SymMem r) (addr val : SymExpr r)
end

mutual
  @[expose] def SymExpr.eval {r : Nat} (d : RAMData r) : SymExpr r → Nat
    | .const v => v
    | .initReg i => d.regs i
    | .bin op lhs rhs => op.eval (lhs.eval d) (rhs.eval d)
    | .load m addr => m.eval d (addr.eval d)

  @[expose] def SymMem.eval {r : Nat} (d : RAMData r) : SymMem r → Nat → Nat
    | .init => d.mem
    | .store base addr val => Function.update (base.eval d) (addr.eval d) (val.eval d)
end

mutual
  @[expose] def SymExpr.beq {r : Nat} : SymExpr r → SymExpr r → Bool
    | .const v₁, .const v₂ => v₁ == v₂
    | .initReg i₁, .initReg i₂ => i₁ == i₂
    | .bin op₁ l₁ r₁, .bin op₂ l₂ r₂ => op₁ == op₂ && l₁.beq l₂ && r₁.beq r₂
    | .load m₁ a₁, .load m₂ a₂ => m₁.beq m₂ && a₁.beq a₂
    | _, _ => false

  @[expose] def SymMem.beq {r : Nat} : SymMem r → SymMem r → Bool
    | .init, .init => true
    | .store b₁ a₁ v₁, .store b₂ a₂ v₂ => b₁.beq b₂ && a₁.beq a₂ && v₁.beq v₂
    | _, _ => false
end

mutual
  theorem SymExpr.eq_of_beq {r : Nat} : ∀ {e₁ e₂ : SymExpr r}, e₁.beq e₂ = true → e₁ = e₂
    | .const _, .const _, h => by simp [SymExpr.beq] at h; rw [h]
    | .initReg _, .initReg _, h => by simp [SymExpr.beq] at h; rw [h]
    | .bin _ _ _, .bin _ _ _, h => by
      simp only [SymExpr.beq, Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1.1, SymExpr.eq_of_beq h.1.2, SymExpr.eq_of_beq h.2]
    | .load _ _, .load _ _, h => by
      simp only [SymExpr.beq, Bool.and_eq_true] at h
      rw [SymMem.eq_of_beq h.1, SymExpr.eq_of_beq h.2]
    | .const _, .initReg _, h | .const _, .bin _ _ _, h | .const _, .load _ _, h
    | .initReg _, .const _, h | .initReg _, .bin _ _ _, h | .initReg _, .load _ _, h
    | .bin _ _ _, .const _, h | .bin _ _ _, .initReg _, h | .bin _ _ _, .load _ _, h
    | .load _ _, .const _, h | .load _ _, .initReg _, h | .load _ _, .bin _ _ _, h => by
      simp [SymExpr.beq] at h

  theorem SymMem.eq_of_beq {r : Nat} : ∀ {m₁ m₂ : SymMem r}, m₁.beq m₂ = true → m₁ = m₂
    | .init, .init, _ => rfl
    | .store _ _ _, .store _ _ _, h => by
      simp only [SymMem.beq, Bool.and_eq_true] at h
      rw [SymMem.eq_of_beq h.1.1, SymExpr.eq_of_beq h.1.2, SymExpr.eq_of_beq h.2]
    | .init, .store _ _ _, h | .store _ _ _, .init, h => by simp [SymMem.beq] at h
end

/-- Constructor-driven binary simplification (constant folding + affine offset canonicalization). -/
@[expose] def mkBin {r : Nat} (op : RAMBinOp) (e₁ e₂ : SymExpr r) : SymExpr r :=
  match op, e₁, e₂ with
  | op, .const a, .const b => .const (op.eval a b)
  | .add, .bin .add x (.const k₁), .const k₂ => .bin .add x (.const (k₁ + k₂))
  | .add, .const k₁, .bin .add x (.const k₂) => .bin .add x (.const (k₁ + k₂))
  | .add, .const k, x => .bin .add x (.const k)
  | op, x, y => .bin op x y

private theorem mkBin_eval {r : Nat} (d : RAMData r) (op : RAMBinOp) (e₁ e₂ : SymExpr r) :
    (mkBin op e₁ e₂).eval d = op.eval (e₁.eval d) (e₂.eval d) := by
  fun_cases mkBin op e₁ e₂ <;> simp only [SymExpr.eval, RAMBinOp.eval] <;> bound_solve

end SymExprMem

/-! ## §2. Sparse Symbolic Register File, `SymState`, `symExecStraight`, & Soundness -/

section StraightEvaluator

variable {r : Nat}

/-- Sparse symbolic register file storing only overwritten registers. -/
abbrev SymRegs (r : Nat) := List (Fin r × SymExpr r)

@[expose] def SymRegs.get : SymRegs r → Fin r → SymExpr r
  | [], i => .initReg i
  | (j, v) :: rest, i => if i = j then v else SymRegs.get rest i

@[expose] def SymRegs.set : SymRegs r → Fin r → SymExpr r → SymRegs r
  | [], i, v => [(i, v)]
  | (j, w) :: rest, i, v => if i = j then (i, v) :: rest else (j, w) :: SymRegs.set rest i v

@[expose] def SymRegs.eval (regs : SymRegs r) (d : RAMData r) (i : Fin r) : Nat :=
  (SymRegs.get regs i).eval d

@[expose] def SymRegs.hasReg : SymRegs r → Fin r → Bool
  | [], _ => false
  | (j, _) :: rest, i => (i == j) || SymRegs.hasReg rest i

@[simp] theorem SymRegs.get_nil (i : Fin r) : SymRegs.get ([] : SymRegs r) i = .initReg i := rfl

@[simp] theorem SymRegs.eval_nil (d : RAMData r) : SymRegs.eval ([] : SymRegs r) d = d.regs := by
  funext _; rfl

private theorem SymRegs.get_set_self (regs : SymRegs r) (i : Fin r) (v : SymExpr r) :
    SymRegs.get (SymRegs.set regs i v) i = v := by
  induction regs with
  | nil => simp [SymRegs.set, SymRegs.get]
  | cons p rest ih =>
    rcases p with ⟨j, _⟩; unfold SymRegs.set
    by_cases h : i = j <;> simp [h, SymRegs.get, ih]

private theorem SymRegs.get_set_ne (regs : SymRegs r) {i k : Fin r} (hne : k ≠ i) (v : SymExpr r) :
    SymRegs.get (SymRegs.set regs i v) k = SymRegs.get regs k := by
  induction regs with
  | nil => simp [SymRegs.set, SymRegs.get, hne]
  | cons p rest ih =>
    rcases p with ⟨j, _⟩; unfold SymRegs.set
    by_cases hij : i = j
    · subst hij; simp [SymRegs.get, hne]
    · simp only [hij, ite_false, SymRegs.get]
      by_cases hkj : k = j <;> simp [hkj, ih]

theorem SymRegs.eval_set (regs : SymRegs r) (d : RAMData r) (i : Fin r) (v : SymExpr r) :
    SymRegs.eval (SymRegs.set regs i v) d = Function.update (SymRegs.eval regs d) i (v.eval d) := by
  funext k; by_cases h : k = i
  · subst h; simp [SymRegs.eval, SymRegs.get_set_self]
  · simp [SymRegs.eval, SymRegs.get_set_ne regs h, Function.update_of_ne h]

private theorem SymRegs.get_of_not_hasReg : ∀ (regs : SymRegs r) (i : Fin r),
    SymRegs.hasReg regs i = false → SymRegs.get regs i = .initReg i
  | [], _, _ => rfl
  | (_, _) :: rest, i, h => by
    simp only [SymRegs.hasReg, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h
    simp only [SymRegs.get, h.1, ite_false]
    exact SymRegs.get_of_not_hasReg rest i h.2

theorem SymRegs.eval_of_not_hasReg (regs : SymRegs r) (d : RAMData r) (i : Fin r)
    (h : SymRegs.hasReg regs i = false) : SymRegs.eval regs d i = d.regs i := by
  simp [SymRegs.eval, SymRegs.get_of_not_hasReg regs i h, SymExpr.eval]

/-- Symbolic state produced by straight-line Word-RAM symbolic execution. -/
structure SymState (r : Nat) where
  regs : SymRegs r
  mem : SymMem r
  safeObls : List (SymExpr r)
  touchObls : List (SymExpr r)
  steps : Nat

@[expose] def SymState.init (r : Nat) : SymState r := ⟨[], .init, [], [], 0⟩

@[expose] def SymState.MatchesData (st : SymState r) (d0 cur : RAMData r) : Prop :=
  cur.regs = SymRegs.eval st.regs d0 ∧ cur.mem = st.mem.eval d0

theorem SymState.matchesData_init (d0 : RAMData r) : (SymState.init r).MatchesData d0 d0 :=
  ⟨by simp [SymState.init], rfl⟩

@[expose] def SafeAllObls (w : Nat) (d : RAMData r) : List (SymExpr r) → Prop
  | [] => True
  | e :: es => Fits w (e.eval d) ∧ SafeAllObls w d es

@[expose] def TouchAllObls (B : Nat) (d : RAMData r) : List (SymExpr r) → Prop
  | [] => True
  | e :: es => e.eval d < B ∧ TouchAllObls B d es

theorem safeAllObls_iff (w : Nat) (d : RAMData r) (es : List (SymExpr r)) :
    SafeAllObls w d es ↔ ∀ e ∈ es, Fits w (e.eval d) := by
  induction es with
  | nil => simp [SafeAllObls]
  | cons _ _ ih => simp only [SafeAllObls, ih, List.mem_cons, forall_eq_or_imp]

theorem touchAllObls_iff (B : Nat) (d : RAMData r) (es : List (SymExpr r)) :
    TouchAllObls B d es ↔ ∀ e ∈ es, e.eval d < B := by
  induction es with
  | nil => simp [TouchAllObls]
  | cons _ _ ih => simp only [TouchAllObls, ih, List.mem_cons, forall_eq_or_imp]

/-- Symbolically execute one simple Word-RAM instruction (`O(k)` kernel term size). -/
@[expose] def symExecInstr (i : RAMInstr r) : SymState r → Option (SymState r)
  | ⟨regs, mem, safeObls, touchObls, steps⟩ =>
    match i with
    | .const d v =>
      some ⟨SymRegs.set regs d (.const v), mem, .const v :: safeObls, touchObls, steps + 1⟩
    | .copy d s =>
      some ⟨SymRegs.set regs d (SymRegs.get regs s), mem, safeObls, touchObls, steps + 1⟩
    | .bin f d a b =>
      let res := mkBin f (SymRegs.get regs a) (SymRegs.get regs b)
      some ⟨SymRegs.set regs d res, mem, res :: safeObls, touchObls, steps + 1⟩
    | .load d a =>
      let addr := SymRegs.get regs a
      some ⟨SymRegs.set regs d (.load mem addr), mem, safeObls, addr :: touchObls, steps + 1⟩
    | .store a s =>
      let addr := SymRegs.get regs a
      some ⟨regs, .store mem addr (SymRegs.get regs s), safeObls, addr :: touchObls, steps + 1⟩
    | _ => none

/-- Verified straight-line Word-RAM symbolic evaluator. -/
@[expose] def symExecStraight : List (RAMInstr r) → SymState r → Option (SymState r)
  | [], st => some st
  | i :: is, st =>
    match symExecInstr i st with
    | none => none
    | some st' => symExecStraight is st'

private theorem symExecInstr_sound {i : RAMInstr r} {st st' : SymState r}
    (h : symExecInstr i st = some st') :
    isSimple i = true ∧ st'.steps = st.steps + 1 ∧
    (∀ e ∈ st.safeObls, e ∈ st'.safeObls) ∧ (∀ e ∈ st.touchObls, e ∈ st'.touchObls) ∧
    (∀ (d0 : RAMData r) (c : RAMCfg r), st.MatchesData d0 c.data →
      st'.MatchesData d0 (exec i c).data ∧
      (∀ w, (∀ e ∈ st'.safeObls, Fits w (e.eval d0)) → Safe w i c) ∧
      (∀ B, (∀ e ∈ st'.touchObls, e.eval d0 < B) → InstrTouchedBelow B i c)) := by
  rcases st with ⟨regs, mem, safeObls, touchObls, steps⟩
  cases i with
  | const d v =>
    simp only [symExecInstr, Option.some.injEq] at h; subst h
    refine ⟨rfl, rfl, fun _ => List.mem_cons_of_mem _, fun _ he => he,
      fun _ _ ⟨hr, hm⟩ => ⟨⟨by simp [exec, RAMData.set, SymRegs.eval_set, hr, SymExpr.eval], hm⟩,
        fun _ hw => hw _ (List.mem_cons_self ..), fun _ _ => trivial⟩⟩
  | copy d s =>
    simp only [symExecInstr, Option.some.injEq] at h; subst h
    refine ⟨rfl, rfl, fun _ he => he, fun _ he => he,
      fun _ _ ⟨hr, hm⟩ => ⟨⟨by simp [exec, RAMData.set, SymRegs.eval_set, hr, SymRegs.eval], hm⟩,
        fun _ _ => trivial, fun _ _ => trivial⟩⟩
  | bin f d a b =>
    simp only [symExecInstr, Option.some.injEq] at h; subst h
    refine ⟨rfl, rfl, fun _ => List.mem_cons_of_mem _, fun _ he => he,
      fun _ _ ⟨hr, hm⟩ => ⟨⟨by simp [exec, RAMData.set, SymRegs.eval_set, hr, mkBin_eval,
        SymRegs.eval], hm⟩, fun _ hw => by
          simpa only [Safe, hr, mkBin_eval, SymRegs.eval] using hw _ (List.mem_cons_self ..),
        fun _ _ => trivial⟩⟩
  | load d a =>
    simp only [symExecInstr, Option.some.injEq] at h; subst h
    refine ⟨rfl, rfl, fun _ he => he, fun _ => List.mem_cons_of_mem _,
      fun _ _ ⟨hr, hm⟩ => ⟨⟨by simp [exec, RAMData.set, SymRegs.eval_set, hr, hm, SymExpr.eval,
        SymRegs.eval], hm⟩, fun _ _ => trivial, fun _ hB => by
          simpa only [InstrTouchedBelow, hr, SymRegs.eval] using hB _ (List.mem_cons_self ..)⟩⟩
  | store a s =>
    simp only [symExecInstr, Option.some.injEq] at h; subst h
    refine ⟨rfl, rfl, fun _ he => he, fun _ => List.mem_cons_of_mem _,
      fun _ _ ⟨hr, hm⟩ => ⟨⟨hr, by simp [exec, SymMem.eval, hr, hm, SymRegs.eval]⟩,
        fun _ _ => trivial, fun _ hB => by
          simpa only [InstrTouchedBelow, hr, SymRegs.eval] using hB _ (List.mem_cons_self ..)⟩⟩
  | jump _ | branch _ _ | rand _ _ | query _ _ _ _ | «macro» _ _ _ _ _ | halt _ _ =>
    simp [symExecInstr] at h

private theorem symExecStraight_sound :
    ∀ (is : List (RAMInstr r)) (st0 st1 : SymState r), symExecStraight is st0 = some st1 →
      isSimpleAll is = true ∧ st1.steps = st0.steps + is.length ∧
      (∀ e ∈ st0.safeObls, e ∈ st1.safeObls) ∧ (∀ e ∈ st0.touchObls, e ∈ st1.touchObls) ∧
      (∀ (d0 : RAMData r) (c : RAMCfg r), st0.MatchesData d0 c.data →
        st1.MatchesData d0 (execs is c).data ∧
        (∀ w, SafeAllObls w d0 st1.safeObls → SafeAll w is c) ∧
        (∀ B, TouchAllObls B d0 st1.touchObls → InstrsTouchedBelow B is c))
  | [], st0, st1, h => by
    simp only [symExecStraight, Option.some.injEq] at h; subst h
    exact ⟨rfl, rfl, fun _ he => he, fun _ he => he,
      fun _ _ hm => ⟨hm, fun _ _ => trivial, fun _ _ => trivial⟩⟩
  | i :: is, st0, st1, h => by
    simp only [symExecStraight] at h
    cases hi : symExecInstr i st0 with
    | none => simp [hi] at h
    | some stMid =>
      rw [hi] at h
      obtain ⟨hsim1, hst1, hs1, ht1, hsem1⟩ := symExecInstr_sound hi
      obtain ⟨hsim2, hst2, hs2, ht2, hsem2⟩ := symExecStraight_sound is stMid st1 h
      refine ⟨by simp [isSimpleAll, hsim1, hsim2], by simp [hst2, hst1]; bound_solve,
        fun e he => hs2 e (hs1 e he), fun e he => ht2 e (ht1 e he), fun d0 c hm => ?_⟩
      obtain ⟨hmMid, hsafe1, htouch1⟩ := hsem1 d0 c hm
      obtain ⟨hmEnd, hsafe2, htouch2⟩ := hsem2 d0 (exec i c) hmMid
      exact ⟨hmEnd,
        fun w hOb => ⟨hsafe1 w fun e he => (safeAllObls_iff w d0 _).mp hOb e (hs2 e he),
          hsafe2 w hOb⟩,
        fun B hOb => ⟨htouch1 B fun e he => (touchAllObls_iff B d0 _).mp hOb e (ht2 e he),
          htouch2 B hOb⟩⟩

theorem symExecStraight_init_sound {is : List (RAMInstr r)} {st : SymState r}
    (h : symExecStraight is (SymState.init r) = some st) :
    isSimpleAll is = true ∧ QFree is ∧ st.steps = is.length ∧
    (∀ c : RAMCfg r,
      (execs is c).data.regs = SymRegs.eval st.regs c.data ∧
      (execs is c).data.mem = st.mem.eval c.data ∧
      (∀ w, SafeAllObls w c.data st.safeObls → SafeAll w is c) ∧
      (∀ B, TouchAllObls B c.data st.touchObls → InstrsTouchedBelow B is c)) := by
  obtain ⟨hsim, hsteps, -, -, hsem⟩ := symExecStraight_sound is (SymState.init r) st h
  refine ⟨hsim, qfree_of_isSimpleAll hsim, by simpa [SymState.init] using hsteps, fun c => ?_⟩
  obtain ⟨⟨hr, hm⟩, hs, ht⟩ := hsem c.data c (SymState.matchesData_init c.data)
  exact ⟨hr, hm, hs, ht⟩

theorem symExecStraight_detBT4 {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w N t : Nat} {M : RAMMacros} {p : RAMProgram numRegs} {o : Nat}
    (is : List (RAMInstr numRegs)) {st : SymState numRegs}
    {Pre : RAMCfg numRegs → Prop} {Q : RAMCfg numRegs → RAMCfg numRegs → Prop}
    {B : RAMCfg numRegs → Nat}
    (hb : BlockAt p o is) (hrun : symExecStraight is (SymState.init numRegs) = some st)
    (hmax : maxFields is ≤ N) (ht : is.length ≤ t)
    (hsafe : ∀ c, Pre c → SafeAllObls w c.data st.safeObls)
    (htch : ∀ c, Pre c → TouchAllObls (B c) c.data st.touchObls)
    (hQ : ∀ c, c.pc = o → Pre c →
      (execs is c).data.regs = SymRegs.eval st.regs c.data →
      (execs is c).data.mem = st.mem.eval c.data → Q c (execs is c)) :
    DetBT4 (spec := spec) w M p o is N Pre (execs is) Q t B := by
  obtain ⟨-, hqf, -, hsem⟩ := symExecStraight_init_sound hrun
  exact (detBT4_straight is o N hb
    (fun c hc => (hsem c).2.2.1 w (hsafe c hc))
    (fun c hc => (hsem c).2.2.2 (B c) (htch c hc))
    (smallP_of_maxFields_le hmax) hqf).mono' (fun _ hc => hc)
    (fun c hpc hc _ => hQ c hpc hc (hsem c).1 (hsem c).2.1) ht

end StraightEvaluator

/-! ## §3. Standalone Syntactic Frame Checkers -/

section FrameSolver

variable {r : Nat}

@[expose] def writesReg : RAMInstr r → Option (Fin r)
  | .const d _ | .copy d _ | .bin _ d _ _ | .load d _ => some d
  | _ => none

@[expose] def isStore : RAMInstr r → Bool
  | .store _ _ => true
  | _ => false

@[expose] def NoStore : List (RAMInstr r) → Bool
  | [] => true
  | i :: is => !isStore i && NoStore is

@[expose] def AvoidRegs (avoid : List (Fin r)) : List (RAMInstr r) → Bool
  | [] => true
  | i :: is => (match writesReg i with | some d => !avoid.contains d | none => true) &&
      AvoidRegs avoid is

@[expose] def OnlyWrites (allowed : List (Fin r)) : List (RAMInstr r) → Bool
  | [] => true
  | i :: is => (match writesReg i with | some d => allowed.contains d | none => true) &&
      OnlyWrites allowed is

theorem exec_noStore (i : RAMInstr r) (c : RAMCfg r) (hs : isStore i = false) :
    (exec i c).data.mem = c.data.mem := by
  cases i <;> first | rfl | (simp [isStore] at hs)

theorem execs_noStore : ∀ (is : List (RAMInstr r)) (c : RAMCfg r),
    NoStore is = true → (execs is c).data.mem = c.data.mem
  | [], _, _ => rfl
  | i :: is, c, h => by
    simp only [NoStore, Bool.and_eq_true, Bool.not_eq_true'] at h
    exact (execs_noStore is (exec i c) h.2).trans (exec_noStore i c h.1)

theorem exec_avoidRegs (avoid : List (Fin r)) (i : RAMInstr r) (c : RAMCfg r)
    (hw : (match writesReg i with | some d => !avoid.contains d | none => true) = true) :
    ∀ x ∈ avoid, (exec i c).data.regs x = c.data.regs x := by
  cases i with
  | const d _ | copy d _ | bin _ d _ _ | load d _ =>
    simp only [writesReg, Bool.not_eq_true'] at hw
    intro x hx
    have hne : x ≠ d := fun e => by subst e; simp_all
    simp [exec, RAMData.set, Function.update_of_ne hne]
  | _ => intro _ _; rfl

theorem execs_avoidRegs (avoid : List (Fin r)) :
    ∀ (is : List (RAMInstr r)) (c : RAMCfg r), AvoidRegs avoid is = true →
      ∀ x ∈ avoid, (execs is c).data.regs x = c.data.regs x
  | [], _, _, _, _ => rfl
  | i :: is, c, h, x, hx => by
    simp only [AvoidRegs, Bool.and_eq_true] at h
    exact (execs_avoidRegs avoid is (exec i c) h.2 x hx).trans (exec_avoidRegs avoid i c h.1 x hx)

theorem execs_avoidReg (x : Fin r) (is : List (RAMInstr r)) (c : RAMCfg r)
    (h : AvoidRegs [x] is = true) : (execs is c).data.regs x = c.data.regs x :=
  execs_avoidRegs [x] is c h x (List.mem_singleton_self x)

theorem exec_onlyWrites (allowed : List (Fin r)) (i : RAMInstr r) (c : RAMCfg r)
    (hw : (match writesReg i with | some d => allowed.contains d | none => true) = true) :
    ∀ x, x ∉ allowed → (exec i c).data.regs x = c.data.regs x := by
  cases i with
  | const d _ | copy d _ | bin _ d _ _ | load d _ =>
    simp only [writesReg, List.contains_eq_mem, decide_eq_true_eq] at hw
    intro x hx
    have hne : x ≠ d := fun e => hx (e ▸ hw)
    simp [exec, RAMData.set, Function.update_of_ne hne]
  | _ => intro _ _; rfl

theorem execs_onlyWrites (allowed : List (Fin r)) :
    ∀ (is : List (RAMInstr r)) (c : RAMCfg r), OnlyWrites allowed is = true →
      ∀ (x : Fin r), x ∉ allowed → (execs is c).data.regs x = c.data.regs x
  | [], _, _, _, _ => rfl
  | i :: is, c, h, x, hx => by
    simp only [OnlyWrites, Bool.and_eq_true] at h
    exact (execs_onlyWrites allowed is (exec i c) h.2 x hx).trans
      (exec_onlyWrites allowed i c h.1 x hx)

end FrameSolver

theorem sym_ite_pos {α : Type*} {p : Prop} [Decidable p] {a b : α} (h : p) :
    (if p then a else b) = a := by simp [h]

theorem sym_ite_neg {α : Type*} {p : Prop} [Decidable p] {a b : α} (h : ¬ p) :
    (if p then a else b) = b := by simp [h]

/-! ## §4. Proof-Producing Tactics (`ram_fits`, `ram_smallp`, `ram_qfree`, `ram_frame`, `ram_symexec`) -/

section Tactics

open Lean Elab Tactic Meta

meta def tryClose (g : MVarId) (tac : TSyntax `tactic) : TacticM Bool := do
  let s ← saveState
  let errCnt := do return (← Core.getMessageLog).toList.filter (·.severity == .error) |>.length
  let n0 ← errCnt
  try
    let gs ← withoutRecover <| Term.withoutErrToSorry <| Tactic.run g (evalTactic tac)
    if gs.isEmpty && !(← instantiateMVars (mkMVar g)).hasSorry && (← errCnt) == n0 then return true
    s.restore; return false
  catch _ => s.restore; return false

private meta partial def splitHypAnds (g : MVarId) : MetaM MVarId := g.withContext do
  for d in (← getLCtx) do
    if d.isImplementationDetail then continue
    if (← whnfR (← instantiateMVars d.type)).isAppOfArity ``And 2 then
      let gs ← g.cases d.fvarId
      if h : gs.size = 1 then return ← splitHypAnds gs[0].mvarId else return g
  return g

private meta partial def splitGoalAnds (g : MVarId) : MetaM (List MVarId) := g.withContext do
  let t ← whnfR (← instantiateMVars (← g.getType))
  if t.isAppOfArity ``And 2 then
    let (a, b) := (t.getArg! 0, t.getArg! 1)
    let (ga, gb) := (← mkFreshExprSyntheticOpaqueMVar a, ← mkFreshExprSyntheticOpaqueMVar b)
    g.assign (mkApp4 (mkConst ``And.intro) a b ga gb)
    return (← splitGoalAnds ga.mvarId!) ++ (← splitGoalAnds gb.mvarId!)
  else if t.isConstOf ``True then g.assign (mkConst ``True.intro); return []
  else return [g]

syntax (name := ramFits) "ram_fits" : tactic

@[tactic ramFits] meta def evalRamFits : Tactic := fun _ => do
  let g ← getMainGoal
  g.withContext do
    if ← tryClose g (← `(tactic| assumption)) then replaceMainGoal []; return
    let baseTacs : List (TSyntax `tactic) := [
      ← `(tactic| exact DetBT4.fits_zero),
      ← `(tactic| exact DetBT4.fits_one (by omega)),
      ← `(tactic| exact DetBT4.fits_two_pow_sub_one),
      ← `(tactic| exact DetBT4.fits64 (by assumption) (by decide)),
      ← `(tactic| exact DetBT4.fits64 (by omega) (by omega)),
      ← `(tactic| exact DetBT4.fits_pow (by assumption) (by decide)),
      ← `(tactic| exact DetBT4.fits_pow (by assumption) (by omega)),
      ← `(tactic| exact DetBT4.fits_mono Nat.lt_two_pow_self (by omega)),
      ← `(tactic| exact DetBT4.fits_mono DetBT4.fits_two_pow_sub_one (by omega)),
      ← `(tactic| (unfold MainSecurity.Fits; omega))]
    for t in baseTacs do
      if ← tryClose g t then replaceMainGoal []; return
    for d in (← getLCtx) do
      if d.isImplementationDetail then continue
      if (← whnfR (← instantiateMVars d.type)).isAppOfArity ``MainSecurity.Fits 2 then
        let h ← Term.exprToSyntax d.toExpr
        for t in [
          ← `(tactic| exact DetBT4.fits_mono $h (by omega)),
          ← `(tactic| exact DetBT4.fits_sub $h), ← `(tactic| exact DetBT4.fits_div $h),
          ← `(tactic| exact DetBT4.fits_mod $h), ← `(tactic| exact DetBT4.fits_shiftRight $h),
          ← `(tactic| exact DetBT4.fits_and_left $h),
          ← `(tactic| exact DetBT4.fits_and_right $h)] do
          if ← tryClose g t then replaceMainGoal []; return
    throwError "ram_fits: could not close{indentExpr (← g.getType)}"

abbrev SimpArgStx :=
  TSyntax [`Lean.Parser.Tactic.simpStar, `Lean.Parser.Tactic.simpErase,
    `Lean.Parser.Tactic.simpLemma]

meta def mkSimpArgs (terms : Array Term) (names : Array Name) : MacroM (Array SimpArgStx) := do
  let mut out : Array SimpArgStx := #[]
  for t in terms do out := out.push ⟨(← `(Lean.Parser.Tactic.simpLemma| $t:term)).raw⟩
  for nm in names do
    let id := mkIdent nm
    out := out.push ⟨(← `(Lean.Parser.Tactic.simpLemma| $id:ident)).raw⟩
  return out

syntax (name := ramSmallP) "ram_smallp" (" [" term,* "]")? : tactic

@[tactic ramSmallP] meta def evalRamSmallP : Tactic := fun stx => Lean.Elab.Tactic.focus do
  let extra : Array Term := if stx[1].isNone then #[] else stx[1][1].getSepArgs.map (⟨·⟩)
  let allArgs ← liftMacroM <| mkSimpArgs extra #[
    ``DetBT4.iteBlk, ``DetBT4.whileBlk, ``DetBT4.forBlk, ``DetBT4.maxFields,
    ``DetBT4.maxFields_append, ``DetBT4.maxField, ``List.cons_append, ``List.nil_append,
    ``List.append_assoc, ``List.length_append, ``List.length_cons, ``List.length_nil,
    ``Nat.max_le, ``Nat.zero_le, ``true_and, ``and_true]
  let g ← getMainGoal
  if (← g.withContext do whnfR (← instantiateMVars (← g.getType))).isAppOfArity
      ``Computational.Proofs.WordRAM.Compile.CodeSizeCompile.SmallP 2 then
    evalTactic (← `(tactic| refine DetBT4.smallP_of_maxFields_le ?_))
  evalTactic (← `(tactic| (try simp only [$allArgs,*]; try omega)))

syntax (name := ramQFree) "ram_qfree" (" [" term,* "]")? : tactic

@[tactic ramQFree] meta def evalRamQFree : Tactic := fun stx => Lean.Elab.Tactic.focus do
  let extra : Array Term := if stx[1].isNone then #[] else stx[1][1].getSepArgs.map (⟨·⟩)
  let allArgs ← liftMacroM <| mkSimpArgs extra #[
    ``DetBT4.iteBlk, ``DetBT4.whileBlk, ``DetBT4.forBlk, ``DetBT4.qfreeCheck,
    ``DetBT4.qfreeCheck_append, ``Computational.Proofs.WordRAM.Compile.MacroExtDet.isQuery,
    ``List.cons_append, ``List.nil_append, ``List.append_assoc,
    ``Bool.not_false, ``Bool.true_and, ``Bool.and_true]
  evalTactic (← `(tactic|
    (refine DetBT4.qfree_of_check ?_; try simp only [$allArgs,*]; first | done | rfl | decide)))

syntax (name := ramFrame) "ram_frame" : tactic

@[tactic ramFrame] meta def evalRamFrame : Tactic := fun _ => do
  let g ← getMainGoal
  let closed ← g.withContext do
    for t in [
      ← `(tactic| first | rfl | assumption | omega),
      ← `(tactic| exact execs_noStore _ _ (by first | rfl | decide)),
      ← `(tactic| exact execs_avoidReg _ _ _ (by first | rfl | decide)),
      ← `(tactic| (simp only [Function.update_self]; first | rfl | assumption | omega)),
      ← `(tactic|
        (simp (discharger := first | assumption | omega) only [Function.update_of_ne];
         first | rfl | assumption | omega))] do
      if ← tryClose g t then return true
    return false
  if closed then replaceMainGoal []
  else throwError "ram_frame: could not close{indentExpr (← g.getType)}"

syntax (name := ramSymExec)
  "ram_symexec" (" using " term:max)? (" [" term,* "]")? (" unfolding" " [" ident,* "]")? : tactic

private meta def symEvalNames : Array Name := #[
  ``SafeAllObls, ``TouchAllObls, ``SymRegs.eval, ``SymRegs.get, ``SymRegs.set,
  ``SymMem.eval, ``SymExpr.eval, ``mkBin, ``MainSecurity.RAMBinOp.eval,
  ``Computational.Proofs.WordRAM.Compile.Prims.execs_pc,
  ``Computational.Proofs.WordRAM.Compile.Prims.execs_time,
  ``Computational.Proofs.WordRAM.Compile.Prims.execs_queries,
  ``Computational.Proofs.WordRAM.Compile.Prims.exec_queries,
  ``DetBT4.ramData_mk_regs, ``DetBT4.ramData_mk_mem, ``DetBT4.set_regs, ``DetBT4.set_mem,
  ``Function.update_self, ``Function.update_apply, ``ite_true, ``ite_false, ``true_and, ``and_true]

private meta def findBlockAtHyp (g : MVarId) : MetaM (Option Expr) := g.withContext do
  for d in (← getLCtx) do
    if !d.isImplementationDetail &&
        (← whnfR (← instantiateMVars d.type)).isAppOf ``Computational.Proofs.WordRAM.RamLib.Spec.BlockAt then
      return some d.toExpr
  return none

@[tactic ramSymExec] meta def evalRamSymExec : Tactic := fun stx => Lean.Elab.Tactic.focus do
  let hbOpt : Option Term := if stx[1].isNone then none else some ⟨stx[1][1]⟩
  let blkTerms : Array Term := if stx[2].isNone then #[] else stx[2][1].getSepArgs.map (⟨·⟩)
  let unfIdents : Array Ident := if stx[3].isNone then #[] else stx[3][2].getSepArgs.map (⟨·⟩)
  let g0 ← getMainGoal
  if (← g0.withContext do whnfR (← instantiateMVars (← g0.getType))).isAppOfArity ``Exists 2 then
    evalTactic (← `(tactic| refine ⟨_, ?_⟩))
  let g1 ← getMainGoal
  let hbTerm : Term ← match hbOpt with
    | some t => pure t
    | none => match ← findBlockAtHyp g1 with
      | some e => g1.withContext do Term.exprToSyntax e
      | none => throwError "ram_symexec: no `BlockAt` hypothesis found (pass `using hb`)"
  let runSimpArgs ← liftMacroM <| mkSimpArgs blkTerms #[
    ``List.cons_append, ``List.nil_append, ``List.append_assoc,
    ``symExecStraight, ``symExecInstr, ``SymState.init, ``SymRegs.set, ``SymRegs.get, ``mkBin,
    ``MainSecurity.RAMBinOp.eval, ``ite_true, ``ite_false,
    ``sym_ite_neg, ``sym_ite_pos, ``Bool.false_eq_true, ``Bool.true_eq_false, ``beq_self_eq_true]
  let timeSimpArgs ← liftMacroM <| mkSimpArgs blkTerms
    #[``List.length_append, ``List.length_cons, ``List.length_nil]
  let evalArgs ← liftMacroM <| mkSimpArgs #[] symEvalNames
  let condArgs ← liftMacroM <| mkSimpArgs #[] #[``sym_ite_neg, ``sym_ite_pos, ``Function.update_of_ne]
  let mut unfArgs : Array SimpArgStx := #[]
  for id in unfIdents do unfArgs := unfArgs.push ⟨(← `(Lean.Parser.Tactic.simpLemma| $id:ident)).raw⟩
  let (cId, hcId, hpcId, hregsId, hmemId) :=
    (mkIdent `c, mkIdent `hc, mkIdent `hpc, mkIdent `hregs, mkIdent `hmem)
  evalTactic (← `(tactic|
    refine symExecStraight_detBT4 _ $hbTerm
      (by (try simp +decide (discharger :=
            (first | assumption | (apply Ne.symm; assumption) | (apply Eq.symm; assumption)))
            only [$runSimpArgs,*]); rfl)
      ?_ ?_ (fun $cId $hcId => ?_) (fun $cId $hcId => ?_)
      (fun $cId $hpcId $hcId $hregsId $hmemId => ?_)))
  let [gMax, gTime, gSafe, gTouch, gPost] ← getGoals
    | throwError "ram_symexec: unexpected subgoal count"
  let mut rem : List MVarId := []
  if !(← tryClose gMax (← `(tactic| ram_smallp [$blkTerms,*]))) then rem := rem ++ [gMax]
  if !(← tryClose gTime (← `(tactic|
      ((try simp only [$timeSimpArgs,*]); first | exact Nat.le_refl _ | omega)))) then
    rem := rem ++ [gTime]
  let prepGoal (g : MVarId) : TacticM MVarId := do
    let mut cur := g
    if !unfArgs.isEmpty then
      let s ← saveState
      try
        match ← withoutRecover <| Term.withoutErrToSorry <|
            Tactic.run cur (evalTactic (← `(tactic| simp only [$unfArgs,*] at *))) with
        | [g'] => cur := g' | _ => s.restore
      catch _ => s.restore
    splitHypAnds cur
  let normCore ← `(tactic|
    ((try simp +decide only [$evalArgs,*]);
     (try simp (discharger :=
       (first | assumption | (apply Ne.symm; assumption) | (apply Eq.symm; assumption) | omega))
       only [$condArgs,*]);
     (try simp +decide only [$evalArgs,*]); (try simp only [Function.update_self])))
  let runObls (g : MVarId) (closeTac : TSyntax `tactic) : TacticM (List MVarId) := do
    let g ← prepGoal g
    let gs ← match ← withoutRecover <| Term.withoutErrToSorry <|
        Tactic.run g (evalTactic (← `(tactic| ((try dsimp only); $normCore)))) with
      | [] => pure [] | gs => gs.flatMapM fun gj => splitGoalAnds gj
    let mut out : List MVarId := []
    for gi in gs do if !(← tryClose gi closeTac) then out := out ++ [gi]
    return out
  rem := rem ++ (← runObls gSafe (← `(tactic| first | ram_fits | assumption | omega)))
  rem := rem ++ (← runObls gTouch (← `(tactic| first | assumption | omega)))
  let gPost ← prepGoal gPost
  let postPrep ← `(tactic| ((try dsimp only); (try simp only [$hregsId:term, $hmemId:term]); $normCore))
  let mut postGs : List MVarId := []
  for gi in ← splitGoalAnds gPost do
    let gs ← match ← withoutRecover <| Term.withoutErrToSorry <|
        Tactic.run gi (evalTactic postPrep) with
      | [] => pure [] | gs => gs.flatMapM fun gj => splitGoalAnds gj
    postGs := postGs ++ gs
  let postClose ← `(tactic|
    first
      | done | rfl | assumption | omega | ram_fits | ram_frame
      | ((try unfold Computational.Proofs.WordRAM.Compile.Prims.AgreeOn); intros;
         (try simp (discharger :=
           first | assumption | (apply Ne.symm; assumption) | (apply Eq.symm; assumption) | omega)
           only [$condArgs,*]);
         $normCore; first | done | rfl | assumption | omega))
  for gi in postGs do if !(← tryClose gi postClose) then rem := rem ++ [gi]
  setGoals rem

end Tactics

end Computational.Proofs.WordRAM.Compile.RamSymExec.SymExec
