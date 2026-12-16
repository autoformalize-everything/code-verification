/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64.Trusted.Linux.Effects

/-!
# Full-ISA `nonDitDataVals` Completeness Proofs (`ProofLib.Testing.Effects.NonDitSoundness`)

Mechanically verifies that `Arm64.instEffects` and `Arm64.nonDitDataVals` capture every register,
SIMD register, `SP`, `PState`, `FPSR`, `DIT`, `TPIDR_EL0`, and memory operand read by
`Arm64.execInstPure` whenever an instruction executes without `FEAT_DIT` coverage
(`s.dit = false ∨ isDitCovered inst = false`).

Specifically, whenever two running states `s₁, s₂` agree on `(pc, dit, exclFails)` and memory
permissions (`SameMemPerms`), execute `inst` without `FEAT_DIT` coverage, and satisfy
`ctTraceEquiv (instEffects s₁ s₁' inst) (instEffects s₂ s₂' inst)`, every architectural output
modified by `execInstPure` agrees (`NonDitOutAgree s₁ s₂ s₁' s₂'`).

Also includes silent/discarded-read witness theorems (confirming `ADD XZR`, `MRS XZR`, `PRFM`,
spuriously failing `STXR`, mismatching `CAS`, and `LDR XZR` still expose their read operands)
and concrete counterexamples for boundary cases.
-/

set_option autoImplicit false

public section

namespace ProofLib.Testing.Effects.NonDitSoundness

open Arm64

/-! ## 1. Memory-Permission Equivalence & Output-Agreement Relation -/

/-- Two memories have identical per-byte permissions and `metaReadable` flags. -/
@[expose] def SameMemPerms (m₁ m₂ : Memory) : Prop :=
  (∀ a, m₁.perm a = m₂.perm a) ∧ (∀ a, m₁.metaReadable a = m₂.metaReadable a)

/-- Address `a` lies in the wrapping `n`-byte span `[ea, ea + n)`. -/
private def InSpan (ea : BitVec 64) (n : Nat) (a : BitVec 64) : Prop :=
  ∃ i : Nat, i < n ∧ a = ea + BitVec.ofNat 64 i

/-- Output-agreement relation for non-DIT single-step execution: every architectural output
    modified by `s₁ → s₁'` and `s₂ → s₂'` agrees between the two executions.
    - `pc`, `dit`, `exclFails` agree unconditionally.
    - `status` agrees unless both runs fault with `.Exception _` (so
      `s₁'.status = .Running ↔ s₂'.status = .Running` holds unconditionally, and
      `s₁'.status = .Running → s₁'.status = s₂'.status`).
    - `sp`, `pstate`, `tpidrEl0`, every GPR `regs.read r`, every SIMD register `readVReg128 v`,
      and every memory byte `mem.read8 a` is either unmodified in both runs or equal in both
      post-states.
    - `fpsr` is either overwritten to an equal 32-bit value or bitwise-ORed with an identical
      sticky-flag mask (implying per-bit agreement on every bit `i : Fin 32`, and whole-register
      equality whenever `s₁.fpsr = s₂.fpsr`). -/
structure NonDitOutAgree (s₁ s₂ s₁' s₂' : State) : Prop where
  pc : s₁'.pc = s₂'.pc
  status : s₁'.status = s₂'.status ∨
    (∃ m₁ m₂, s₁'.status = .Exception m₁ ∧ s₂'.status = .Exception m₂)
  dit : s₁'.dit = s₂'.dit
  exclFails : s₁'.exclFails = s₂'.exclFails
  sp : (s₁'.sp = s₁.sp ∧ s₂'.sp = s₂.sp) ∨ s₁'.sp = s₂'.sp
  pstate : (s₁'.pstate = s₁.pstate ∧ s₂'.pstate = s₂.pstate) ∨ s₁'.pstate = s₂'.pstate
  fpsr : (∃ mask : BitVec 32, s₁'.fpsr = s₁.fpsr ||| mask ∧ s₂'.fpsr = s₂.fpsr ||| mask) ∨
    s₁'.fpsr = s₂'.fpsr
  tpidrEl0 : (s₁'.tpidrEl0 = s₁.tpidrEl0 ∧ s₂'.tpidrEl0 = s₂.tpidrEl0) ∨
    s₁'.tpidrEl0 = s₂'.tpidrEl0
  regs : ∀ r : BitVec 5,
    (s₁'.regs.read r = s₁.regs.read r ∧ s₂'.regs.read r = s₂.regs.read r) ∨
    s₁'.regs.read r = s₂'.regs.read r
  vregs : ∀ v : VReg,
    (s₁'.readVReg128 v = s₁.readVReg128 v ∧ s₂'.readVReg128 v = s₂.readVReg128 v) ∨
    s₁'.readVReg128 v = s₂'.readVReg128 v
  mem : ∀ a : BitVec 64,
    (s₁'.mem.read8 a = s₁.mem.read8 a ∧ s₂'.mem.read8 a = s₂.mem.read8 a) ∨
    s₁'.mem.read8 a = s₂'.mem.read8 a

/-- `NonDitOutAgree` guarantees `s₁'.status = .Running ↔ s₂'.status = .Running`. -/
theorem NonDitOutAgree.status_running_iff {s₁ s₂ s₁' s₂' : State}
    (h : NonDitOutAgree s₁ s₂ s₁' s₂') :
    s₁'.status = .Running ↔ s₂'.status = .Running := by
  rcases h.status with hst | ⟨m₁, m₂, h1, h2⟩
  · rw [hst]
  · simp [h1, h2]

/-- If `s₁'` remains `.Running`, `NonDitOutAgree` yields exact `s₁'.status = s₂'.status`. -/
theorem NonDitOutAgree.status_eq_of_running {s₁ s₂ s₁' s₂' : State}
    (h : NonDitOutAgree s₁ s₂ s₁' s₂') (hr : s₁'.status = .Running) :
    s₁'.status = s₂'.status := by
  rw [hr, (h.status_running_iff.mp hr)]

/-- Per-bit `FPSR` agreement derived from `NonDitOutAgree.fpsr`. -/
theorem NonDitOutAgree.fpsrBit {s₁ s₂ s₁' s₂' : State}
    (h : NonDitOutAgree s₁ s₂ s₁' s₂') (i : Fin 32) :
    (s₁'.fpsr.getLsbD i.val = s₁.fpsr.getLsbD i.val ∧
     s₂'.fpsr.getLsbD i.val = s₂.fpsr.getLsbD i.val) ∨
    s₁'.fpsr.getLsbD i.val = s₂'.fpsr.getLsbD i.val := by
  rcases h.fpsr with ⟨mask, h1, h2⟩ | heq
  · rw [h1, h2, BitVec.getLsbD_or, BitVec.getLsbD_or]
    cases hm : mask.getLsbD i.val
    · left; exact ⟨by rw [Bool.or_false], by rw [Bool.or_false]⟩
    · right; rw [Bool.or_true, Bool.or_true]
  · right; rw [heq]

/-- Whole-register `FPSR` agreement whenever `s₁.fpsr = s₂.fpsr`. -/
theorem NonDitOutAgree.fpsr_eq_of_eq {s₁ s₂ s₁' s₂' : State}
    (h : NonDitOutAgree s₁ s₂ s₁' s₂') (hf : s₁.fpsr = s₂.fpsr) :
    s₁'.fpsr = s₂'.fpsr := by
  rcases h.fpsr with ⟨mask, h1, h2⟩ | heq
  · rw [h1, h2, hf]
  · exact heq

/-- `NonDitOutAgree` lifted to `CpuState.readReg64` for every `r : Reg`. -/
theorem NonDitOutAgree.readReg64 {s₁ s₂ s₁' s₂' : State}
    (h : NonDitOutAgree s₁ s₂ s₁' s₂') (r : Reg) :
    (s₁'.readReg64 r = s₁.readReg64 r ∧ s₂'.readReg64 r = s₂.readReg64 r) ∨
    s₁'.readReg64 r = s₂'.readReg64 r := by
  cases r with
  | gpr idx =>
    dsimp only [CpuState.readReg64]
    split
    · exact Or.inr rfl
    · exact h.regs idx
  | sp => exact h.sp
  | xzr => exact Or.inr rfl

/-- `NonDitOutAgree` lifted to `CpuState.readReg` at any width `w`. -/
theorem NonDitOutAgree.readReg {s₁ s₂ s₁' s₂' : State}
    (h : NonDitOutAgree s₁ s₂ s₁' s₂') (w : RegWidth) (r : Reg) :
    (s₁'.readReg w r = s₁.readReg w r ∧ s₂'.readReg w r = s₂.readReg w r) ∨
    s₁'.readReg w r = s₂'.readReg w r := by
  rcases h.readReg64 r with ⟨h1, h2⟩ | heq
  · left; cases w <;> simp [CpuState.readReg, CpuState.readReg32, h1, h2]
  · right; cases w <;> simp [CpuState.readReg, CpuState.readReg32, heq]

private theorem outAgree_refl {s₁ s₂ : State}
    (hpc : s₁.pc = s₂.pc) (hst : s₁.status = s₂.status)
    (hdit : s₁.dit = s₂.dit) (hexcl : s₁.exclFails = s₂.exclFails) :
    NonDitOutAgree s₁ s₂ s₁ s₂ where
  pc := hpc
  status := Or.inl hst
  dit := hdit
  exclFails := hexcl
  sp := Or.inl ⟨rfl, rfl⟩
  pstate := Or.inl ⟨rfl, rfl⟩
  fpsr := Or.inl ⟨0#32, by simp, by simp⟩
  tpidrEl0 := Or.inl ⟨rfl, rfl⟩
  regs _ := Or.inl ⟨rfl, rfl⟩
  vregs _ := Or.inl ⟨rfl, rfl⟩
  mem _ := Or.inl ⟨rfl, rfl⟩

private theorem outAgree_advancePC {s₁ s₂ t₁ t₂ : State}
    (h : NonDitOutAgree s₁ s₂ t₁ t₂) :
    NonDitOutAgree s₁ s₂ t₁.advancePC t₂.advancePC :=
  { h with pc := congrArg (· + 4#64) h.pc }

private theorem outAgree_setPC {s₁ s₂ t₁ t₂ : State} {p₁ p₂ : BitVec 64}
    (h : NonDitOutAgree s₁ s₂ t₁ t₂) (hp : p₁ = p₂) :
    NonDitOutAgree s₁ s₂ (t₁.setPC p₁) (t₂.setPC p₂) :=
  { h with pc := hp }

private theorem outAgree_setStatus {s₁ s₂ t₁ t₂ : State} {st₁ st₂ : ExecStatus}
    (h : NonDitOutAgree s₁ s₂ t₁ t₂) (hst : st₁ = st₂) :
    NonDitOutAgree s₁ s₂ (t₁.setStatus st₁) (t₂.setStatus st₂) :=
  { h with status := Or.inl hst }

private theorem outAgree_setStatus_exc {s₁ s₂ t₁ t₂ : State} (m₁ m₂ : String)
    (h : NonDitOutAgree s₁ s₂ t₁ t₂) :
    NonDitOutAgree s₁ s₂ (t₁.setStatus (.Exception m₁)) (t₂.setStatus (.Exception m₂)) :=
  { h with status := Or.inr ⟨m₁, m₂, rfl, rfl⟩ }

private theorem outAgree_setDit {s₁ s₂ t₁ t₂ : State} {d₁ d₂ : Bool}
    (h : NonDitOutAgree s₁ s₂ t₁ t₂) (hd : d₁ = d₂) :
    NonDitOutAgree s₁ s₂ (t₁.setDit d₁) (t₂.setDit d₂) :=
  { h with dit := hd }

private theorem outAgree_stepExclOracle {s₁ s₂ t₁ t₂ : State}
    (h : NonDitOutAgree s₁ s₂ t₁ t₂) :
    NonDitOutAgree s₁ s₂ t₁.stepExclOracle t₂.stepExclOracle :=
  { h with exclFails := congrArg List.tail h.exclFails }

private theorem outAgree_setPState {s₁ s₂ t₁ t₂ : State} {ps₁ ps₂ : PState}
    (h : NonDitOutAgree s₁ s₂ t₁ t₂) (hps : ps₁ = ps₂) :
    NonDitOutAgree s₁ s₂ (t₁.setPState ps₁) (t₂.setPState ps₂) :=
  { h with pstate := Or.inr hps }

private theorem outAgree_optPState {s₁ s₂ t₁ t₂ : State} {o : Option PState}
    (h : NonDitOutAgree s₁ s₂ t₁ t₂) :
    NonDitOutAgree s₁ s₂
      (match o with | some ps => t₁.setPState ps | none => t₁)
      (match o with | some ps => t₂.setPState ps | none => t₂) := by
  cases o with
  | none => exact h
  | some ps => exact outAgree_setPState h rfl

private theorem outAgree_setFpsr {s₁ s₂ t₁ t₂ : State} {f₁ f₂ : BitVec 32}
    (h : NonDitOutAgree s₁ s₂ t₁ t₂) (hf : f₁ = f₂) :
    NonDitOutAgree s₁ s₂ (t₁.setFpsr f₁) (t₂.setFpsr f₂) :=
  { h with fpsr := Or.inr hf }

private theorem outAgree_orFpsr {s₁ s₂ t₁ t₂ : State} {f₁ f₂ : BitVec 32}
    (h : NonDitOutAgree s₁ s₂ t₁ t₂) (hf : f₁ = f₂) :
    NonDitOutAgree s₁ s₂ (t₁.orFpsr f₁) (t₂.orFpsr f₂) := by
  refine { h with fpsr := ?_ }
  subst hf
  rcases h.fpsr with ⟨mask, h1, h2⟩ | heq
  · left; refine ⟨mask ||| f₁, ?_, ?_⟩
    · simp only [CpuState.orFpsr, h1, BitVec.or_assoc]
    · simp only [CpuState.orFpsr, h2, BitVec.or_assoc]
  · right; simp only [CpuState.orFpsr, heq]

private theorem outAgree_setTpidr {s₁ s₂ t₁ t₂ : State} {v₁ v₂ : BitVec 64}
    (h : NonDitOutAgree s₁ s₂ t₁ t₂) (hv : v₁ = v₂) :
    NonDitOutAgree s₁ s₂ { t₁ with tpidrEl0 := v₁ } { t₂ with tpidrEl0 := v₂ } :=
  { h with tpidrEl0 := Or.inr hv }

private theorem outAgree_writeReg64 {s₁ s₂ t₁ t₂ : State} {r : Reg} {v₁ v₂ : BitVec 64}
    (h : NonDitOutAgree s₁ s₂ t₁ t₂) (hv : v₁ = v₂) :
    NonDitOutAgree s₁ s₂ (t₁.writeReg64 r v₁) (t₂.writeReg64 r v₂) := by
  cases r with
  | gpr idx =>
    dsimp only [CpuState.writeReg64]
    by_cases h31 : idx == 31#5
    · simp only [h31, ↓reduceIte]; exact h
    · simp only [h31, Bool.false_eq_true, ↓reduceIte]
      refine { h with regs := fun r' => ?_ }
      by_cases heq : r' = idx
      · right; simp [RegFile.read, RegFile.write, heq, hv]
      · simp only [RegFile.read, RegFile.write, heq, ↓reduceIte]; exact h.regs r'
  | sp =>
    exact { h with sp := Or.inr hv }
  | xzr =>
    exact h

private theorem outAgree_writeReg32 {s₁ s₂ t₁ t₂ : State} {r : Reg} {v₁ v₂ : BitVec 32}
    (h : NonDitOutAgree s₁ s₂ t₁ t₂) (hv : v₁ = v₂) :
    NonDitOutAgree s₁ s₂ (t₁.writeReg32 r v₁) (t₂.writeReg32 r v₂) :=
  outAgree_writeReg64 h (congrArg (BitVec.zeroExtend 64) hv)

private theorem outAgree_writeReg {s₁ s₂ t₁ t₂ : State} {w : RegWidth} {r : Reg}
    {v₁ v₂ : BitVec 64} (h : NonDitOutAgree s₁ s₂ t₁ t₂) (hv : v₁ = v₂) :
    NonDitOutAgree s₁ s₂ (t₁.writeReg w r v₁) (t₂.writeReg w r v₂) := by
  cases w
  · exact outAgree_writeReg64 h (by rw [hv])
  · exact outAgree_writeReg64 h hv

private theorem outAgree_writeVReg128 {s₁ s₂ t₁ t₂ : State} {vd : VReg} {v₁ v₂ : BitVec 128}
    (h : NonDitOutAgree s₁ s₂ t₁ t₂) (hv : v₁ = v₂) :
    NonDitOutAgree s₁ s₂ (t₁.writeVReg128 vd v₁) (t₂.writeVReg128 vd v₂) := by
  refine { h with vregs := fun v => ?_ }
  by_cases heq : v = vd
  · right; simp [CpuState.readVReg128, CpuState.writeVReg128, VRegFile.read, VRegFile.write, heq, hv]
  · simp only [CpuState.readVReg128, CpuState.writeVReg128, VRegFile.read, VRegFile.write,
      heq, ↓reduceIte]
    exact h.vregs v

private theorem outAgree_writeVReg64 {s₁ s₂ t₁ t₂ : State} {vd : VReg} {v₁ v₂ : BitVec 64}
    (h : NonDitOutAgree s₁ s₂ t₁ t₂) (hv : v₁ = v₂) :
    NonDitOutAgree s₁ s₂ (t₁.writeVReg64 vd v₁) (t₂.writeVReg64 vd v₂) :=
  outAgree_writeVReg128 h (congrArg (BitVec.zeroExtend 128) hv)

private theorem outAgree_writeVReg32 {s₁ s₂ t₁ t₂ : State} {vd : VReg} {v₁ v₂ : BitVec 32}
    (h : NonDitOutAgree s₁ s₂ t₁ t₂) (hv : v₁ = v₂) :
    NonDitOutAgree s₁ s₂ (t₁.writeVReg32 vd v₁) (t₂.writeVReg32 vd v₂) :=
  outAgree_writeVReg128 h (congrArg (BitVec.zeroExtend 128) hv)

private theorem outAgree_applySimdResult {s₁ s₂ t₁ t₂ : State} {rd : VReg}
    {r₁ r₂ : Except String (BitVec 128)}
    (h : NonDitOutAgree s₁ s₂ t₁ t₂) (hr : r₁ = r₂) :
    NonDitOutAgree s₁ s₂ (applySimdResult t₁ rd r₁) (applySimdResult t₂ rd r₂) := by
  subst hr; cases r₁ with
  | ok v => exact outAgree_advancePC (outAgree_writeVReg128 h rfl)
  | error msg => exact outAgree_setStatus h rfl

private theorem outAgree_applySimdSatResult {s₁ s₂ t₁ t₂ : State} {rd : VReg}
    {r₁ r₂ : Except String (BitVec 128)} {fl₁ fl₂ : Option (BitVec 32)}
    (h : NonDitOutAgree s₁ s₂ t₁ t₂) (hr : r₁ = r₂) (hfl : fl₁ = fl₂) :
    NonDitOutAgree s₁ s₂ (applySimdSatResult t₁ rd r₁ fl₁) (applySimdSatResult t₂ rd r₂ fl₂) := by
  subst hr; subst hfl
  cases r₁ with
  | error msg => exact outAgree_setStatus h rfl
  | ok v =>
    cases fl₁ with
    | none => exact outAgree_advancePC (outAgree_writeVReg128 h rfl)
    | some fl => exact outAgree_advancePC (outAgree_orFpsr (outAgree_writeVReg128 h rfl) rfl)

private theorem outAgree_setMem {s₁ s₂ t₁ t₂ : State} {m₁ m₂ : Memory}
    (h : NonDitOutAgree s₁ s₂ t₁ t₂)
    (hm : ∀ a, (m₁.read8 a = s₁.mem.read8 a ∧ m₂.read8 a = s₂.mem.read8 a) ∨
      m₁.read8 a = m₂.read8 a) :
    NonDitOutAgree s₁ s₂ (t₁.setMem m₁) (t₂.setMem m₂) :=
  { h with mem := hm }

private theorem writeReg64_mem (s : State) (r : Reg) (v : BitVec 64) :
    (s.writeReg64 r v).mem = s.mem := by
  cases r <;> rfl

private theorem outAgree_optWb {s₁ s₂ t₁ t₂ : State}
    {wb : Option (Reg × BitVec 64)}
    (h : NonDitOutAgree s₁ s₂ t₁ t₂) :
    NonDitOutAgree s₁ s₂
      (match wb with | some (base, newBase) => t₁.writeReg64 base newBase | none => t₁)
      (match wb with | some (base, newBase) => t₂.writeReg64 base newBase | none => t₂) := by
  cases wb with
  | none => exact h
  | some p => exact outAgree_writeReg64 h rfl

private theorem outAgree_ite {s₁ s₂ t₁ t₂ e₁ e₂ : State} (c : Bool)
    (ht : c = true → NonDitOutAgree s₁ s₂ t₁ t₂)
    (he : c = false → NonDitOutAgree s₁ s₂ e₁ e₂) :
    NonDitOutAgree s₁ s₂ (if c then t₁ else e₁) (if c then t₂ else e₂) := by
  cases c
  · exact he rfl
  · exact ht rfl

/-! ## 2. Inverting `ctTraceEquiv` on Non-DIT `instEffects` -/

private theorem ctTrace?_cons {e : Effect} {es : List Effect} :
    ctTrace? (e :: es) =
      match ctEffect? e, ctTrace? es with
      | some e', some es' => some (e' :: es')
      | _, _ => none := by
  simp only [ctTrace?, List.mapM_cons]
  cases ctEffect? e <;> cases List.mapM ctEffect? es <;> rfl

private theorem ctTrace?_eq_some_self {tr : List Effect}
    (hnoVar : Effect.varTime ∉ tr)
    (hnoSys : ∀ ev, Effect.syscall ev ∉ tr) :
    ctTrace? tr = some tr := by
  induction tr with
  | nil => rfl
  | cons e es ih =>
    have hev : e ≠ Effect.varTime := fun h => hnoVar (h ▸ List.Mem.head _)
    have hes : ∀ ev, e ≠ Effect.syscall ev := fun ev h => hnoSys ev (h ▸ List.Mem.head _)
    have he : ctEffect? e = some e := by
      cases e with
      | varTime => exact absurd rfl hev
      | syscall ev => exact absurd rfl (hes ev)
      | _ => rfl
    have ih' := ih (fun hm => hnoVar (List.Mem.tail _ hm))
      (fun ev hm => hnoSys ev (List.Mem.tail _ hm))
    rw [ctTrace?_cons, he, ih']

private theorem not_mem_varTime_of_ctTrace?_some {tr t : List Effect}
    (h : ctTrace? tr = some t) : Effect.varTime ∉ tr := by
  induction tr generalizing t with
  | nil => intro hm; cases hm
  | cons e es ih =>
    rw [ctTrace?_cons] at h
    intro hm
    cases hm with
    | head => simp [ctEffect?] at h
    | tail _ hmem =>
      cases he : ctEffect? e <;> rw [he] at h
      · cases h
      · cases hes : ctTrace? es <;> rw [hes] at h
        · cases h
        · exact ih hes hmem

private theorem ctTrace?_some_eq_self_of_noSyscall {tr t : List Effect}
    (h : ctTrace? tr = some t)
    (hnoSys : ∀ ev, Effect.syscall ev ∉ tr) : t = tr := by
  have hnoVar := not_mem_varTime_of_ctTrace?_some h
  have hself := ctTrace?_eq_some_self hnoVar hnoSys
  exact Option.some.inj (h.symm.trans hself)

private theorem instEffectsBase_no_nonDit_no_syscall (s : State) (inst : Instr) :
    (∀ vs, Effect.nonDit vs ∉ instEffectsBase s (execInstPure inst s) inst) ∧
    (∀ ev, Effect.syscall ev ∉ instEffectsBase s (execInstPure inst s) inst) := by
  cases inst with
  | system isHalt imm =>
    dsimp only [instEffectsBase, execInstPure]
    by_cases h : (!isHalt && imm == 0#16) = true
    · simp only [h, ↓reduceIte]
      have hih : isHalt = false := by
        cases isHalt <;> simp at h ⊢
      simp only [hih, Bool.false_eq_true, ↓reduceIte, linuxSvcEffects, CpuState.setStatus]
      constructor <;> intro _ hm <;> simp at hm
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
      constructor <;> intro _ hm <;> simp at hm
  | _ =>
    dsimp only [instEffectsBase]
    constructor <;> intro _ hm <;>
      repeat (first | split at hm | simp at hm | cases hm)

/-- Core inversion lemma for non-DIT `ctTraceEquiv`: when `s₁.dit = s₂.dit` and
    `s₁.dit = false ∨ isDitCovered inst = false`, `ctTraceEquiv` on `instEffects` forces:
    1. `.varTime ∉ instEffectsBase s₁ s₁' inst`,
    2. exact equality of `instEffectsBase`, and
    3. exact equality of `nonDitDataVals`. -/
private theorem nonDit_ctTraceEquiv_elim {s₁ s₂ : State} {inst : Instr}
    (hditEq : s₁.dit = s₂.dit)
    (hnoDit : s₁.dit = false ∨ isDitCovered inst = false)
    (hct : ctTraceEquiv
      (instEffects s₁ (execInstPure inst s₁) inst)
      (instEffects s₂ (execInstPure inst s₂) inst)) :
    Effect.varTime ∉ instEffectsBase s₁ (execInstPure inst s₁) inst ∧
    instEffectsBase s₁ (execInstPure inst s₁) inst =
      instEffectsBase s₂ (execInstPure inst s₂) inst ∧
    nonDitDataVals s₁ (execInstPure inst s₁) inst (instEffectsBase s₁ (execInstPure inst s₁) inst) =
      nonDitDataVals s₂ (execInstPure inst s₂) inst (instEffectsBase s₂ (execInstPure inst s₂) inst) := by
  have hcond₁ : (s₁.dit && isDitCovered inst) = false := by
    rcases hnoDit with h | h <;> simp [h]
  have hcond₂ : (s₂.dit && isDitCovered inst) = false := by
    rw [← hditEq]; exact hcond₁
  have hns₁ := (instEffectsBase_no_nonDit_no_syscall s₁ inst).2
  have hns₂ := (instEffectsBase_no_nonDit_no_syscall s₂ inst).2
  have hnd₁ := (instEffectsBase_no_nonDit_no_syscall s₁ inst).1
  have hnd₂ := (instEffectsBase_no_nonDit_no_syscall s₂ inst).1
  have hnoSys₁ : ∀ ev, Effect.syscall ev ∉ instEffects s₁ (execInstPure inst s₁) inst := by
    intro ev hm
    simp only [instEffects, hcond₁, Bool.false_eq_true, ↓reduceIte] at hm
    generalize hgv : nonDitDataVals s₁ (execInstPure inst s₁) inst
      (instEffectsBase s₁ (execInstPure inst s₁) inst) = v₁ at hm
    cases v₁ with
    | nil => exact hns₁ ev hm
    | cons x xs =>
      simp only [List.mem_append, List.mem_singleton] at hm
      rcases hm with hm | hm
      · exact hns₁ ev hm
      · cases hm
  have hnoSys₂ : ∀ ev, Effect.syscall ev ∉ instEffects s₂ (execInstPure inst s₂) inst := by
    intro ev hm
    simp only [instEffects, hcond₂, Bool.false_eq_true, ↓reduceIte] at hm
    generalize hgv : nonDitDataVals s₂ (execInstPure inst s₂) inst
      (instEffectsBase s₂ (execInstPure inst s₂) inst) = v₂ at hm
    cases v₂ with
    | nil => exact hns₂ ev hm
    | cons x xs =>
      simp only [List.mem_append, List.mem_singleton] at hm
      rcases hm with hm | hm
      · exact hns₂ ev hm
      · cases hm
  rcases hct with ⟨t, ht₁, ht₂⟩
  have heq₁ := ctTrace?_some_eq_self_of_noSyscall ht₁ hnoSys₁
  have heq₂ := ctTrace?_some_eq_self_of_noSyscall ht₂ hnoSys₂
  have hnoVarEff := not_mem_varTime_of_ctTrace?_some ht₁
  have htr : instEffects s₁ (execInstPure inst s₁) inst =
      instEffects s₂ (execInstPure inst s₂) inst := heq₁.symm.trans heq₂
  simp only [instEffects, hcond₁, hcond₂, Bool.false_eq_true, ↓reduceIte] at htr hnoVarEff
  have hnoVar : Effect.varTime ∉ instEffectsBase s₁ (execInstPure inst s₁) inst := by
    intro hm; apply hnoVarEff
    generalize hgv : nonDitDataVals s₁ (execInstPure inst s₁) inst
      (instEffectsBase s₁ (execInstPure inst s₁) inst) = v₁
    cases v₁ with
    | nil => exact hm
    | cons x xs => exact List.mem_append_left _ hm
  refine ⟨hnoVar, ?_⟩
  generalize hb₁ : instEffectsBase s₁ (execInstPure inst s₁) inst = b₁ at htr hnd₁ ⊢
  generalize hb₂ : instEffectsBase s₂ (execInstPure inst s₂) inst = b₂ at htr hnd₂ ⊢
  generalize hv₁ : nonDitDataVals s₁ (execInstPure inst s₁) inst b₁ = v₁ at htr ⊢
  generalize hv₂ : nonDitDataVals s₂ (execInstPure inst s₂) inst b₂ = v₂ at htr ⊢
  cases v₁ <;> cases v₂
  · exact ⟨htr, rfl⟩
  · rename_i y ys
    have hm : Effect.nonDit (y :: ys) ∈ b₁ := by
      change b₁ = b₂ ++ [Effect.nonDit (y :: ys)] at htr
      rw [htr]; exact List.mem_append_right _ (List.Mem.head _)
    exact absurd hm (hnd₁ _)
  · rename_i x xs
    have hm : Effect.nonDit (x :: xs) ∈ b₂ := by
      change b₁ ++ [Effect.nonDit (x :: xs)] = b₂ at htr
      rw [← htr]; exact List.mem_append_right _ (List.Mem.head _)
    exact absurd hm (hnd₂ _)
  · rename_i x xs y ys
    change b₁ ++ [Effect.nonDit (x :: xs)] = b₂ ++ [Effect.nonDit (y :: ys)] at htr
    have hlen : [Effect.nonDit (x :: xs)].length = [Effect.nonDit (y :: ys)].length := rfl
    have ⟨hb, hlast⟩ := List.append_inj' htr hlen
    have hv : x :: xs = y :: ys := by
      have := (List.cons.inj hlast).1
      injection this
    exact ⟨hb, hv⟩

/-! ## 3. Operand-Extraction, Byte-Packing, & Memory-Span Lemmas -/

private theorem pstateBits_getLsbD (ps : PState) :
    (pstateBits ps).getLsbD 3 = ps.n ∧
    (pstateBits ps).getLsbD 2 = ps.z ∧
    (pstateBits ps).getLsbD 1 = ps.c ∧
    (pstateBits ps).getLsbD 0 = ps.v := by
  cases ps with
  | mk n z c v =>
    cases n <;> cases z <;> cases c <;> cases v <;> decide

private theorem pstateBits_inj {ps₁ ps₂ : PState} (h : pstateBits ps₁ = pstateBits ps₂) :
    ps₁ = ps₂ := by
  have h₁ := pstateBits_getLsbD ps₁
  have h₂ := pstateBits_getLsbD ps₂
  apply PState.ext
  · rw [← h₁.1, h, h₂.1]
  · rw [← h₁.2.1, h, h₂.2.1]
  · rw [← h₁.2.2.1, h, h₂.2.2.1]
  · rw [← h₁.2.2.2, h, h₂.2.2.2]

private theorem vregWords_length (s : State) (v : VReg) : (vregWords s v).length = 2 := rfl

private theorem vregWords_inj {s₁ s₂ : State} {v : VReg}
    (h : vregWords s₁ v = vregWords s₂ v) :
    s₁.readVReg128 v = s₂.readVReg128 v := by
  dsimp only [vregWords] at h
  have hlo : (s₁.vregs.read v).truncate 64 = (s₂.vregs.read v).truncate 64 := (List.cons.inj h).1
  have hhi : ((s₁.vregs.read v) >>> 64).truncate 64 = ((s₂.vregs.read v) >>> 64).truncate 64 :=
    (List.cons.inj (List.cons.inj h).2).1
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  change (s₁.vregs.read v).getLsbD i = (s₂.vregs.read v).getLsbD i
  by_cases hlt : i < 64
  · have := congrArg (·.getLsbD i) hlo
    simpa [BitVec.truncate, BitVec.getLsbD_setWidth, hlt] using this
  · have hge : i - 64 < 64 := by omega
    have := congrArg (·.getLsbD (i - 64)) hhi
    simp only [BitVec.truncate, BitVec.getLsbD_setWidth, hge, decide_true, Bool.true_and,
      BitVec.getLsbD_ushiftRight] at this
    have hadd : 64 + (i - 64) = i := by omega
    simpa [hadd] using this

private theorem readReg_W32_inj {s₁ s₂ : State} {r : Reg}
    (h : s₁.readReg .W32 r = s₂.readReg .W32 r) :
    s₁.readReg32 r = s₂.readReg32 r := by
  have := congrArg (BitVec.truncate 32) h
  simpa [CpuState.readReg] using this

private theorem zeroExtend32_inj {x y : BitVec 32}
    (h : x.zeroExtend 64 = y.zeroExtend 64) : x = y := by
  have := congrArg (BitVec.truncate 32) h
  simpa using this

private theorem list_range_vregWords_length (s : State) (vt : VReg) (k : Nat) :
    ((List.range k).flatMap fun i => vregWords s (vt + BitVec.ofNat 5 i)).length = 2 * k := by
  have aux : ∀ l : List Nat, (l.flatMap fun i => vregWords s (vt + BitVec.ofNat 5 i)).length =
      2 * l.length := by
    intro l; induction l with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.flatMap_cons, List.length_append, vregWords_length, ih, List.length_cons]
      omega
  rw [aux, List.length_range]

private theorem list_flatMap_vregWords_inj {s₁ s₂ : State} {vt : VReg} {l : List Nat}
    (h : (l.flatMap fun i => vregWords s₁ (vt + BitVec.ofNat 5 i)) =
         (l.flatMap fun i => vregWords s₂ (vt + BitVec.ofNat 5 i))) :
    ∀ i ∈ l, s₁.readVReg128 (vt + BitVec.ofNat 5 i) = s₂.readVReg128 (vt + BitVec.ofNat 5 i) := by
  induction l with
  | nil => intro _ hm; cases hm
  | cons x xs ih =>
    simp only [List.flatMap_cons] at h
    have ⟨hhead, htail⟩ := List.append_inj h (by simp [vregWords_length])
    intro i hm
    cases hm with
    | head => exact vregWords_inj hhead
    | tail _ hmem => exact ih htail i hmem

private theorem list_range_vregWords_inj {s₁ s₂ : State} {vt : VReg} {k : Nat}
    (h : ((List.range k).flatMap fun i => vregWords s₁ (vt + BitVec.ofNat 5 i)) =
         ((List.range k).flatMap fun i => vregWords s₂ (vt + BitVec.ofNat 5 i))) :
    ∀ i, i < k → s₁.readVReg128 (vt + BitVec.ofNat 5 i) = s₂.readVReg128 (vt + BitVec.ofNat 5 i) :=
  fun i hi => list_flatMap_vregWords_inj h i (List.mem_range.mpr hi)

/-- Single little-endian 64-bit word packer matching `packBytesLE`. -/
private def packChunkLE (bs : List (BitVec 8)) : BitVec 64 :=
  bs.foldr (fun (byte : BitVec 8) (acc : BitVec 64) =>
    (acc <<< 8) ||| byte.zeroExtend 64) 0#64

private theorem packChunkLE_high_false (bs : List (BitVec 8)) (k : Nat)
    (hk : 8 * bs.length ≤ k) : (packChunkLE bs).getLsbD k = false := by
  induction bs generalizing k with
  | nil => simp [packChunkLE]
  | cons b rest ih =>
    simp only [packChunkLE, List.foldr_cons, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
      BitVec.zeroExtend, BitVec.getLsbD_setWidth]
    have hlt8 : ¬ (k < 8) := by simp at hk; omega
    have hzero : b.getLsbD k = false := BitVec.getLsbD_of_ge b k (by omega)
    simp only [hzero, Bool.and_false, Bool.or_false]
    by_cases h64 : k < 64
    · simp only [h64, decide_true, Bool.true_and, hlt8, decide_false, Bool.not_false]
      exact ih (k - 8) (by simp at hk; omega)
    · simp [h64]

private theorem packChunkLE_cons_truncate (b : BitVec 8) (rest : List (BitVec 8)) :
    (packChunkLE (b :: rest)).truncate 8 = b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [packChunkLE, List.foldr_cons, BitVec.truncate, BitVec.zeroExtend,
    BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and,
    BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
  have h64 : i < 64 := by omega
  simp [h64, hi]

private theorem packChunkLE_cons_shr8 (b : BitVec 8) (rest : List (BitVec 8))
    (hlen : rest.length ≤ 7) :
    (packChunkLE (b :: rest)) >>> 8 = packChunkLE rest := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [packChunkLE, List.foldr_cons, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or,
    BitVec.getLsbD_shiftLeft, BitVec.zeroExtend, BitVec.getLsbD_setWidth]
  have hzero : b.getLsbD (8 + i) = false := BitVec.getLsbD_of_ge b (8 + i) (by omega)
  simp only [hzero, Bool.and_false, Bool.or_false]
  by_cases hlt : 8 + i < 64
  · have hsub : 8 + i - 8 = i := by omega
    simp [hlt, hsub]
  · simp only [hlt, decide_false, Bool.false_and]
    exact (packChunkLE_high_false rest i (by omega)).symm

private theorem packChunkLE_inj {bs₁ bs₂ : List (BitVec 8)}
    (hlen : bs₁.length = bs₂.length) (hbound : bs₁.length ≤ 8)
    (heq : packChunkLE bs₁ = packChunkLE bs₂) : bs₁ = bs₂ := by
  induction bs₁ generalizing bs₂ with
  | nil =>
    cases bs₂ with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons b₁ r₁ ih =>
    cases bs₂ with
    | nil => simp at hlen
    | cons b₂ r₂ =>
      have hb : b₁ = b₂ := by
        have := congrArg (BitVec.truncate 8) heq
        simpa [packChunkLE_cons_truncate] using this
      have hr : packChunkLE r₁ = packChunkLE r₂ := by
        have := congrArg (fun x : BitVec 64 => x >>> 8) heq
        have h1 : r₁.length ≤ 7 := by simp at hbound; omega
        have h2 : r₂.length ≤ 7 := by simp at hlen hbound; omega
        simpa [packChunkLE_cons_shr8 b₁ r₁ h1, packChunkLE_cons_shr8 b₂ r₂ h2] using this
      have hrl : r₁.length = r₂.length := by simp at hlen; omega
      rw [hb, ih hrl (by simp at hbound; omega) hr]

private theorem packBytesLE_length (bs : List (BitVec 8)) :
    (packBytesLE bs).length = (bs.length + 7) / 8 := by
  match bs with
  | [] => simp [packBytesLE]
  | b :: rest =>
    rw [packBytesLE, List.length_cons, packBytesLE_length (rest.drop 7),
      List.length_drop, List.length_cons]
    omega
termination_by bs.length
decreasing_by
  simp [List.length_drop]; omega

private theorem packBytesLE_inj {bs₁ bs₂ : List (BitVec 8)}
    (hlen : bs₁.length = bs₂.length) (heq : packBytesLE bs₁ = packBytesLE bs₂) :
    bs₁ = bs₂ := by
  match bs₁, bs₂ with
  | [], [] => rfl
  | [], _ :: _ => simp at hlen
  | _ :: _, [] => simp at hlen
  | b₁ :: r₁, b₂ :: r₂ =>
    rw [packBytesLE, packBytesLE] at heq
    have hhead : packChunkLE (b₁ :: r₁.take 7) = packChunkLE (b₂ :: r₂.take 7) :=
      (List.cons.inj heq).1
    have htail : packBytesLE (r₁.drop 7) = packBytesLE (r₂.drop 7) :=
      (List.cons.inj heq).2
    have hrlen : r₁.length = r₂.length := by simp at hlen; omega
    have hchunk : b₁ :: r₁.take 7 = b₂ :: r₂.take 7 :=
      packChunkLE_inj (by simp [List.length_take, hrlen])
        (by simp [List.length_take]; omega) hhead
    have hb : b₁ = b₂ := (List.cons.inj hchunk).1
    have htake : r₁.take 7 = r₂.take 7 := (List.cons.inj hchunk).2
    have hdrop : r₁.drop 7 = r₂.drop 7 :=
      packBytesLE_inj (by simp [List.length_drop, hrlen]) htail
    rw [hb, ← List.take_append_drop 7 r₁, ← List.take_append_drop 7 r₂, htake, hdrop]
termination_by bs₁.length
decreasing_by
  simp [List.length_drop]; omega

private theorem readBytes_length (m : Memory) (ea : BitVec 64) (n : Nat) :
    (m.readBytes ea n).length = n := by
  induction n generalizing ea with
  | zero => rfl
  | succ k ih => simp [Mem.readBytes, ih]

private theorem read8_eq_of_readBytes_eq {m₁ m₂ : Memory} {ea : BitVec 64} {n : Nat}
    (h : m₁.readBytes ea n = m₂.readBytes ea n) :
    ∀ a, InSpan ea n a → m₁.read8 a = m₂.read8 a := by
  induction n generalizing ea with
  | zero => rintro a ⟨i, hi, _⟩; omega
  | succ k ih =>
    simp only [Mem.readBytes] at h
    have ⟨h0, hrest⟩ := List.cons.inj h
    rintro a ⟨i, hi, rfl⟩
    cases i with
    | zero => simpa using h0
    | succ j =>
      have hstep : ea + BitVec.ofNat 64 (j + 1) = (ea + 1#64) + BitVec.ofNat 64 j := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        simp [Nat.add_comm]
      rw [hstep]
      exact ih hrest _ ⟨j, by omega, rfl⟩

private def effectMemWords (s s' : State) : Effect → List (BitVec 64)
  | .memRead ea n => if n > 0 then packBytesLE (s.mem.readBytes ea n) else []
  | .memWrite ea n => if n > 0 then packBytesLE (s'.mem.readBytes ea n) else []
  | _ => []

private theorem effectMemWords_length_eq (s₁ s₁' s₂ s₂' : State) (e : Effect) :
    (effectMemWords s₁ s₁' e).length = (effectMemWords s₂ s₂' e).length := by
  cases e <;> simp only [effectMemWords] <;>
    split <;> simp [packBytesLE_length, readBytes_length]

private theorem memDataWords_eq_flatMap (s s' : State) (effs : List Effect) :
    memDataWords s s' effs = effs.flatMap (effectMemWords s s') := rfl

private theorem memDataWords_elim {s₁ s₁' s₂ s₂' : State} {effs : List Effect}
    (h : memDataWords s₁ s₁' effs = memDataWords s₂ s₂' effs) :
    (∀ ea n, Effect.memRead ea n ∈ effs → ∀ a, InSpan ea n a → s₁.mem.read8 a = s₂.mem.read8 a) ∧
    (∀ ea n, Effect.memWrite ea n ∈ effs → ∀ a, InSpan ea n a → s₁'.mem.read8 a = s₂'.mem.read8 a) := by
  induction effs with
  | nil => constructor <;> intro _ _ hm <;> cases hm
  | cons e es ih =>
    simp only [memDataWords_eq_flatMap, List.flatMap_cons] at h
    have ⟨he, hes⟩ := List.append_inj h (effectMemWords_length_eq s₁ s₁' s₂ s₂' e)
    have ⟨ihR, ihW⟩ := ih hes
    constructor
    · intro ea n hm a hspan
      cases hm with
      | head =>
        rcases hspan with ⟨i, hi, rfl⟩
        have hn : n > 0 := by omega
        simp only [effectMemWords, hn, ↓reduceIte] at he
        have hrb := packBytesLE_inj (by simp [readBytes_length]) he
        exact read8_eq_of_readBytes_eq hrb _ ⟨i, hi, rfl⟩
      | tail _ hmem => exact ihR ea n hmem a hspan
    · intro ea n hm a hspan
      cases hm with
      | head =>
        rcases hspan with ⟨i, hi, rfl⟩
        have hn : n > 0 := by omega
        simp only [effectMemWords, hn, ↓reduceIte] at he
        have hrb := packBytesLE_inj (by simp [readBytes_length]) he
        exact read8_eq_of_readBytes_eq hrb _ ⟨i, hi, rfl⟩
      | tail _ hmem => exact ihW ea n hmem a hspan

private theorem inSpan_mono {ea a : BitVec 64} {m n : Nat} (hle : m ≤ n)
    (h : InSpan ea m a) : InSpan ea n a := by
  rcases h with ⟨i, hi, rfl⟩; exact ⟨i, by omega, rfl⟩

private theorem inSpan_shift {ea a : BitVec 64} {off m n : Nat} (hle : off + m ≤ n)
    (h : InSpan (ea + BitVec.ofNat 64 off) m a) : InSpan ea n a := by
  rcases h with ⟨i, hi, rfl⟩
  exact ⟨off + i, by omega, by rw [BitVec.add_assoc, ← BitVec.ofNat_add]⟩

private theorem ne_of_not_inSpan {ea a : BitVec 64} {n i : Nat} (hi : i < n)
    (h : ¬ InSpan ea n a) : a ≠ ea + BitVec.ofNat 64 i :=
  fun heq => h ⟨i, hi, heq⟩

private theorem ne_base_of_not_inSpan {ea a : BitVec 64} {n : Nat} (hn : 0 < n)
    (h : ¬ InSpan ea n a) : a ≠ ea :=
  fun heq => h ⟨0, hn, by simpa using heq⟩

private theorem write8_read8_ne (m : Memory) (ea a : BitVec 64) (v : BitVec 8)
    (hne : a ≠ ea) : (m.write8 ea v).read8 a = m.read8 a := by
  simp [Mem.read8, Mem.write8, hne]

private theorem write16_read8_outside (m : Memory) (ea a : BitVec 64) (v : BitVec 16)
    (h : ¬ InSpan ea 2 a) : (m.write16 ea v).read8 a = m.read8 a := by
  simp only [Mem.write16]
  rw [write8_read8_ne _ _ _ _ (ne_of_not_inSpan (i := 1) (by omega) h),
      write8_read8_ne _ _ _ _ (ne_of_not_inSpan (i := 0) (by omega) h)]

private theorem write32_read8_outside (m : Memory) (ea a : BitVec 64) (v : BitVec 32)
    (h : ¬ InSpan ea 4 a) : (m.write32 ea v).read8 a = m.read8 a := by
  simp only [Mem.write32]
  rw [write8_read8_ne _ _ _ _ (ne_of_not_inSpan (i := 3) (by omega) h),
      write8_read8_ne _ _ _ _ (ne_of_not_inSpan (i := 2) (by omega) h),
      write8_read8_ne _ _ _ _ (ne_of_not_inSpan (i := 1) (by omega) h),
      write8_read8_ne _ _ _ _ (ne_of_not_inSpan (i := 0) (by omega) h)]

private theorem write64_read8_outside (m : Memory) (ea a : BitVec 64) (v : BitVec 64)
    (h : ¬ InSpan ea 8 a) : (m.write64 ea v).read8 a = m.read8 a := by
  simp only [Mem.write64]
  rw [write8_read8_ne _ _ _ _ (ne_of_not_inSpan (i := 7) (by omega) h),
      write8_read8_ne _ _ _ _ (ne_of_not_inSpan (i := 6) (by omega) h),
      write8_read8_ne _ _ _ _ (ne_of_not_inSpan (i := 5) (by omega) h),
      write8_read8_ne _ _ _ _ (ne_of_not_inSpan (i := 4) (by omega) h),
      write8_read8_ne _ _ _ _ (ne_of_not_inSpan (i := 3) (by omega) h),
      write8_read8_ne _ _ _ _ (ne_of_not_inSpan (i := 2) (by omega) h),
      write8_read8_ne _ _ _ _ (ne_of_not_inSpan (i := 1) (by omega) h),
      write8_read8_ne _ _ _ _ (ne_of_not_inSpan (i := 0) (by omega) h)]

private theorem write128_read8_outside (m : Memory) (ea a : BitVec 64) (v : BitVec 128)
    (h : ¬ InSpan ea 16 a) : (m.write128 ea v).read8 a = m.read8 a := by
  simp only [Mem.write128]
  rw [write64_read8_outside _ _ _ _ (fun hs => h (inSpan_shift (off := 8) (by omega) hs)),
      write64_read8_outside _ _ _ _ (fun hs => h (inSpan_mono (by omega) hs))]

private theorem writeSized_read8_outside (m : Memory) (sz : MemWidth) (ea a : BitVec 64)
    (v : BitVec 64) (h : ¬ InSpan ea sz.bytes a) :
    (m.writeSized sz ea v).read8 a = m.read8 a := by
  cases sz with
  | B8 => exact write8_read8_ne _ _ _ _ (ne_base_of_not_inSpan (by decide) h)
  | H16 => exact write16_read8_outside _ _ _ _ h
  | W32 => exact write32_read8_outside _ _ _ _ h
  | X64 => exact write64_read8_outside _ _ _ _ h

private theorem writeSimdSized_read8_outside (m : Memory) (sz : SimdMemSize) (ea a : BitVec 64)
    (v : BitVec 128) (h : ¬ InSpan ea sz.bytes a) :
    (m.writeSimdSized sz ea v).read8 a = m.read8 a := by
  cases sz with
  | B8 => exact write8_read8_ne _ _ _ _ (ne_base_of_not_inSpan (by decide) h)
  | H16 => exact write16_read8_outside _ _ _ _ h
  | S32 => exact write32_read8_outside _ _ _ _ h
  | D64 => exact write64_read8_outside _ _ _ _ h
  | Q128 => exact write128_read8_outside _ _ _ _ h

private theorem simdStoreRegs_read8_outside (sz : SimdMemSize) (rd : BitVec 5 → BitVec 128)
    (k : Nat) (vt : BitVec 5) (ea a : BitVec 64) (m : Memory)
    (h : ¬ InSpan ea (k * sz.bytes) a) :
    (simdStoreRegs sz rd k vt ea m).read8 a = m.read8 a := by
  induction k generalizing vt ea m with
  | zero => rfl
  | succ k ih =>
    simp only [simdStoreRegs]
    have hmul : sz.bytes + k * sz.bytes ≤ (k + 1) * sz.bytes := by
      rw [Nat.succ_mul]; omega
    rw [ih _ _ _ (fun hs => h (inSpan_shift hmul hs))]
    exact writeSimdSized_read8_outside _ _ _ _ _ (fun hs => h (inSpan_mono (by omega) hs))

private theorem mem_agree_of_write_span (m₁ m₂ : Memory) {m₁' m₂' : Memory} {ea : BitVec 64} {n : Nat}
    (hin : ∀ a, InSpan ea n a → m₁'.read8 a = m₂'.read8 a)
    (hout₁ : ∀ a, ¬ InSpan ea n a → m₁'.read8 a = m₁.read8 a)
    (hout₂ : ∀ a, ¬ InSpan ea n a → m₂'.read8 a = m₂.read8 a) :
    ∀ a, (m₁'.read8 a = m₁.read8 a ∧ m₂'.read8 a = m₂.read8 a) ∨ m₁'.read8 a = m₂'.read8 a := by
  intro a
  by_cases h : InSpan ea n a
  · exact Or.inr (hin a h)
  · exact Or.inl ⟨hout₁ a h, hout₂ a h⟩

private theorem mem_agree_of_write_span2 (m₁ m₂ : Memory) {m₁' m₂' : Memory}
    {ea₁ ea₂ : BitVec 64} {n₁ n₂ : Nat}
    (hin₁ : ∀ a, InSpan ea₁ n₁ a → m₁'.read8 a = m₂'.read8 a)
    (hin₂ : ∀ a, InSpan ea₂ n₂ a → m₁'.read8 a = m₂'.read8 a)
    (hout₁ : ∀ a, ¬ InSpan ea₁ n₁ a → ¬ InSpan ea₂ n₂ a → m₁'.read8 a = m₁.read8 a)
    (hout₂ : ∀ a, ¬ InSpan ea₁ n₁ a → ¬ InSpan ea₂ n₂ a → m₂'.read8 a = m₂.read8 a) :
    ∀ a, (m₁'.read8 a = m₁.read8 a ∧ m₂'.read8 a = m₂.read8 a) ∨ m₁'.read8 a = m₂'.read8 a := by
  intro a
  by_cases h₁ : InSpan ea₁ n₁ a
  · exact Or.inr (hin₁ a h₁)
  · by_cases h₂ : InSpan ea₂ n₂ a
    · exact Or.inr (hin₂ a h₂)
    · exact Or.inl ⟨hout₁ a h₁ h₂, hout₂ a h₁ h₂⟩

private theorem read16_eq_of_span {m₁ m₂ : Memory} {ea : BitVec 64}
    (h : ∀ a, InSpan ea 2 a → m₁.read8 a = m₂.read8 a) :
    m₁.read16 ea = m₂.read16 ea := by
  simp only [Mem.read16]
  rw [h _ ⟨0, by omega, rfl⟩, h _ ⟨1, by omega, rfl⟩]

private theorem read32_eq_of_span {m₁ m₂ : Memory} {ea : BitVec 64}
    (h : ∀ a, InSpan ea 4 a → m₁.read8 a = m₂.read8 a) :
    m₁.read32 ea = m₂.read32 ea := by
  simp only [Mem.read32]
  rw [h _ ⟨0, by omega, rfl⟩, h _ ⟨1, by omega, rfl⟩,
      h _ ⟨2, by omega, rfl⟩, h _ ⟨3, by omega, rfl⟩]

private theorem read64_eq_of_span {m₁ m₂ : Memory} {ea : BitVec 64}
    (h : ∀ a, InSpan ea 8 a → m₁.read8 a = m₂.read8 a) :
    m₁.read64 ea = m₂.read64 ea := by
  simp only [Mem.read64]
  rw [h _ ⟨0, by omega, rfl⟩, h _ ⟨1, by omega, rfl⟩,
      h _ ⟨2, by omega, rfl⟩, h _ ⟨3, by omega, rfl⟩,
      h _ ⟨4, by omega, rfl⟩, h _ ⟨5, by omega, rfl⟩,
      h _ ⟨6, by omega, rfl⟩, h _ ⟨7, by omega, rfl⟩]

private theorem read128_eq_of_span {m₁ m₂ : Memory} {ea : BitVec 64}
    (h : ∀ a, InSpan ea 16 a → m₁.read8 a = m₂.read8 a) :
    m₁.read128 ea = m₂.read128 ea := by
  simp only [Mem.read128]
  rw [read64_eq_of_span (fun a ⟨i, hi, ha⟩ => h a ⟨i, by omega, ha⟩),
      read64_eq_of_span (fun a ⟨i, hi, ha⟩ => h a ⟨8 + i, by omega, by
        rw [ha, BitVec.add_assoc, ← BitVec.ofNat_add]⟩)]

private theorem readSized_eq_of_span {m₁ m₂ : Memory} (sz : MemWidth) (signed : Bool)
    {ea : BitVec 64} (h : ∀ a, InSpan ea sz.bytes a → m₁.read8 a = m₂.read8 a) :
    m₁.readSized sz signed ea = m₂.readSized sz signed ea := by
  cases sz with
  | B8 =>
    simp only [Mem.readSized]
    rw [h ea ⟨0, by decide, by simp⟩]
  | H16 =>
    simp only [Mem.readSized]
    rw [read16_eq_of_span h]
  | W32 =>
    simp only [Mem.readSized]
    rw [read32_eq_of_span h]
  | X64 =>
    simp only [Mem.readSized]
    exact read64_eq_of_span h

private theorem readSimdSized_eq_of_span {m₁ m₂ : Memory} (sz : SimdMemSize)
    {ea : BitVec 64} (h : ∀ a, InSpan ea sz.bytes a → m₁.read8 a = m₂.read8 a) :
    m₁.readSimdSized sz ea = m₂.readSimdSized sz ea := by
  cases sz with
  | B8 =>
    simp only [Mem.readSimdSized]
    rw [h ea ⟨0, by decide, by simp⟩]
  | H16 =>
    simp only [Mem.readSimdSized]
    rw [read16_eq_of_span h]
  | S32 =>
    simp only [Mem.readSimdSized]
    rw [read32_eq_of_span h]
  | D64 =>
    simp only [Mem.readSimdSized]
    rw [read64_eq_of_span h]
  | Q128 =>
    simp only [Mem.readSimdSized]
    exact read128_eq_of_span h

private theorem span_shift {ea : BitVec 64} {off m n : Nat} (hle : off + m ≤ n)
    {P : BitVec 64 → Prop} (h : ∀ a, InSpan ea n a → P a) :
    ∀ a, InSpan (ea + BitVec.ofNat 64 off) m a → P a := by
  rintro a ⟨i, hi, rfl⟩
  apply h _ ⟨off + i, by omega, ?_⟩
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem span_mono {ea : BitVec 64} {m n : Nat} (hle : m ≤ n)
    {P : BitVec 64 → Prop} (h : ∀ a, InSpan ea n a → P a) :
    ∀ a, InSpan ea m a → P a :=
  fun a ⟨i, hi, ha⟩ => h a ⟨i, by omega, ha⟩

private theorem simdLoadRegs_outAgree {s₁ s₂ : State} (sz : SimdMemSize)
    (k : Nat) (vt : VReg) (ea : BitVec 64) {t₁ t₂ : State}
    (ht : NonDitOutAgree s₁ s₂ t₁ t₂)
    (hag : ∀ a, InSpan ea (k * sz.bytes) a → s₁.mem.read8 a = s₂.mem.read8 a) :
    NonDitOutAgree s₁ s₂ (simdLoadRegs sz s₁.mem k vt ea t₁) (simdLoadRegs sz s₂.mem k vt ea t₂) := by
  induction k generalizing vt ea t₁ t₂ with
  | zero => exact ht
  | succ n ih =>
    simp only [simdLoadRegs]
    have h0 : s₁.mem.readSimdSized sz ea = s₂.mem.readSimdSized sz ea :=
      readSimdSized_eq_of_span sz (span_mono (by rw [Nat.succ_mul]; omega) hag)
    have hrest : ∀ a, InSpan (ea + BitVec.ofNat 64 sz.bytes) (n * sz.bytes) a →
        s₁.mem.read8 a = s₂.mem.read8 a :=
      span_shift (by rw [Nat.succ_mul]; omega) hag
    exact ih (vt + 1#5) (ea + BitVec.ofNat 64 sz.bytes) (outAgree_writeVReg128 ht h0) hrest

private theorem evalAddrMode_wb_eq {s₁ s₂ : State} {addr : AddrMode}
    (hea : (evalAddrMode s₁ addr).1 = (evalAddrMode s₂ addr).1) :
    (evalAddrMode s₁ addr).2 = (evalAddrMode s₂ addr).2 := by
  cases addr with
  | Offset _ _ | UnscaledOffset _ _ | RegOffset _ _ _ _ => rfl
  | PreIndex base off =>
    simp only [evalAddrMode] at hea ⊢
    rw [hea]
  | PostIndex base off =>
    simp only [evalAddrMode] at hea ⊢
    rw [hea]

private theorem addrModeDataVals_length_eq (s₁ s₂ : State) (addr : AddrMode) :
    (addrModeDataVals s₁ addr).length = (addrModeDataVals s₂ addr).length := by
  cases addr <;> rfl

private theorem postIdxRegVals_length_eq (s₁ s₂ : State) (postIdx : Bool) (rm : VReg) :
    (postIdxRegVals s₁ postIdx rm).length = (postIdxRegVals s₂ postIdx rm).length := by
  dsimp only [postIdxRegVals]; split <;> rfl

private theorem postIdxRegVals_inc_eq {s₁ s₂ : State} {postIdx : Bool} {rm : VReg}
    {immStep : BitVec 64}
    (hpost : postIdx = true)
    (h : postIdxRegVals s₁ postIdx rm = postIdxRegVals s₂ postIdx rm) :
    (if rm == 31#5 then immStep else s₁.readReg64 (Reg.fromZRBits rm)) =
    (if rm == 31#5 then immStep else s₂.readReg64 (Reg.fromZRBits rm)) := by
  by_cases h31 : rm == 31#5
  · simp [h31]
  · simp only [h31, Bool.false_eq_true, ↓reduceIte]
    have hne : (rm != 31#5) = true := by simp [bne, h31]
    simp only [postIdxRegVals, hpost, hne, Bool.and_self, ↓reduceIte] at h
    exact (List.cons.inj h).1

private theorem allPerm_eq_of_samePerms {m₁ m₂ : Memory} (hperm : SameMemPerms m₁ m₂)
    (p : Option Perm → Bool) (ea : BitVec 64) (n : Nat) :
    m₁.allPerm p ea n = m₂.allPerm p ea n := by
  induction n generalizing ea with
  | zero => rfl
  | succ k ih => simp [Mem.allPerm, hperm.1 ea, ih]

private theorem allMetaReadable_eq_of_samePerms {m₁ m₂ : Memory} (hperm : SameMemPerms m₁ m₂)
    (ea : BitVec 64) (n : Nat) :
    m₁.allMetaReadable ea n = m₂.allMetaReadable ea n := by
  induction n generalizing ea with
  | zero => rfl
  | succ k ih => simp [Mem.allMetaReadable, hperm.2 ea, ih]

private theorem canRead_eq_of_samePerms {m₁ m₂ : Memory} (hperm : SameMemPerms m₁ m₂)
    (ea : BitVec 64) (n : Nat) :
    m₁.canRead ea n = m₂.canRead ea n := by
  simp [Mem.canRead, allPerm_eq_of_samePerms hperm, allMetaReadable_eq_of_samePerms hperm]

private theorem canWrite_eq_of_samePerms {m₁ m₂ : Memory} (hperm : SameMemPerms m₁ m₂)
    (ea : BitVec 64) (n : Nat) :
    m₁.canWrite ea n = m₂.canWrite ea n :=
  allPerm_eq_of_samePerms hperm _ ea n

private theorem extendVal_eq_of_readReg {s₁ s₂ : State} {w : RegWidth} {rm : Reg}
    {ext : ExtendType} {amount : Nat}
    (h : s₁.readReg w rm = s₂.readReg w rm) :
    extendVal w (s₁.readReg64 rm) ext amount = extendVal w (s₂.readReg64 rm) ext amount := by
  cases w with
  | W64 => exact congrArg (fun v => extendVal .W64 v ext amount) h
  | W32 =>
    have h32 : (s₁.readReg64 rm).truncate 32 = (s₂.readReg64 rm).truncate 32 :=
      readReg_W32_inj h
    have htrunc : ∀ (x y : BitVec 64), x.truncate 32 = y.truncate 32 →
        (x <<< amount).truncate 32 = (y <<< amount).truncate 32 := by
      intro x y hxy
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [BitVec.truncate, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and,
        BitVec.getLsbD_shiftLeft, show i < 64 by omega]
      by_cases hlt : i < amount
      · simp [hlt]
      · simp only [hlt, decide_false, Bool.not_false, Bool.true_and]
        have hi' : i - amount < 32 := by omega
        have := congrArg (·.getLsbD (i - amount)) hxy
        simpa [BitVec.truncate, BitVec.getLsbD_setWidth, hi'] using this
    have h8 : (s₁.readReg64 rm).truncate 8 = (s₂.readReg64 rm).truncate 8 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      have := congrArg (·.getLsbD i) h32
      simpa [BitVec.truncate, BitVec.getLsbD_setWidth, hi, show i < 32 by omega] using this
    have h16 : (s₁.readReg64 rm).truncate 16 = (s₂.readReg64 rm).truncate 16 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      have := congrArg (·.getLsbD i) h32
      simpa [BitVec.truncate, BitVec.getLsbD_setWidth, hi, show i < 32 by omega] using this
    cases ext <;> simp only [extendVal]
    · rw [h8]
    · rw [h16]
    · rw [h32]
    · rw [htrunc _ _ h32]
    · rw [h8]
    · rw [h16]
    · rw [h32]
    · rw [htrunc _ _ h32]

private theorem evalBitfield_indep_dst {w : RegWidth} {op : BitfieldOp}
    (hop : op ≠ .BFM) (dst₁ dst₂ src : BitVec 64) (immr imms : Nat) :
    evalBitfield w op dst₁ src immr imms = evalBitfield w op dst₂ src immr imms := by
  cases op with
  | BFM => exact absurd rfl hop
  | SBFM => simp only [evalBitfield]
  | UBFM => simp only [evalBitfield]

private theorem evalSimdModImmExt_indep_vd {q op : Bool} {immb : BitVec 3}
    {opc : BitVec 5} {rn : VReg}
    (ho2 : opc.getLsbD 0 = false)
    (hnotRmw : ((opc.extractLsb' 1 4 &&& 0b1001#4) == 0b0001#4 ||
                (opc.extractLsb' 1 4 &&& 0b1101#4) == 0b1001#4) = false)
    (vd₁ vd₂ : BitVec 128) :
    evalSimdModImmExt q op immb opc rn vd₁ = evalSimdModImmExt q op immb opc rn vd₂ := by
  simp only [evalSimdModImmExt, ho2, Bool.false_eq_true, ↓reduceIte]
  simp only [hnotRmw, Bool.and_false, Bool.false_eq_true, ↓reduceIte]

private theorem reverseBits_foldl_getLsbD (v : BitVec 64) (l : List Nat) (acc : BitVec 64)
    (k : Nat) (hk : k < 64) (hl : ∀ i ∈ l, i < 64) :
    (l.foldl (fun acc i => if v.getLsbD i then acc ||| (BitVec.ofNat 64 1 <<< (63 - i)) else acc)
      acc).getLsbD k = (acc.getLsbD k || (decide (63 - k ∈ l) && v.getLsbD (63 - k))) := by
  induction l generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons]
    have hx : x < 64 := hl x (List.Mem.head _)
    have hxs : ∀ i ∈ xs, i < 64 := fun i hi => hl i (List.Mem.tail _ hi)
    rw [ih _ hxs]
    by_cases hxk : x = 63 - k
    · subst hxk
      have hbit : (BitVec.ofNat 64 1 <<< (63 - (63 - k))).getLsbD k = true := by
        have heq : 63 - (63 - k) = k := by omega
        rw [heq]; simp [hk]
      cases hv : v.getLsbD (63 - k) <;> simp [hbit, BitVec.getLsbD_or]
    · have hbit : (BitVec.ofNat 64 1 <<< (63 - x)).getLsbD k = false := by
        simp only [BitVec.getLsbD_shiftLeft, hk, decide_true, Bool.true_and]
        by_cases hlt : k < 63 - x
        · simp [hlt]
        · simp only [hlt, decide_false, Bool.not_false, Bool.true_and, BitVec.getLsbD_ofNat]
          cases hm : k - (63 - x) with
          | zero => omega
          | succ m => simp [Nat.testBit_succ]
      have hne : 63 - k ≠ x := fun h => hxk h.symm
      cases hv : v.getLsbD x <;> simp [hbit, hne, BitVec.getLsbD_or]

private theorem reverseBits_eq_foldl (v : BitVec 64) :
    reverseBits v =
      (List.range' 0 64 1).foldl
        (fun acc i => if v.getLsbD i then acc ||| (BitVec.ofNat 64 1 <<< (63 - i)) else acc)
        0#64 := by
  have aux : ∀ (l : List Nat) (acc : BitVec 64),
      (do
        let s ← forIn l acc fun i s =>
          if v.getLsbD i then pure (ForInStep.yield (s ||| (BitVec.ofNat 64 1 <<< (63 - i))))
          else pure (ForInStep.yield s)
        pure s : Id (BitVec 64)).run =
      l.foldl (fun acc i => if v.getLsbD i then acc ||| (BitVec.ofNat 64 1 <<< (63 - i)) else acc)
        acc := by
    intro l
    induction l with
    | nil => intro acc; rfl
    | cons x xs ih =>
      intro acc
      cases hx : v.getLsbD x <;>
        simp only [List.forIn_cons, hx, ↓reduceIte, Bool.false_eq_true, List.foldl_cons] <;>
        exact ih _
  dsimp only [reverseBits]
  simp only [Std.Legacy.Range.forIn_eq_forIn_range']
  exact aux (List.range' 0 64 1) 0#64

private theorem reverseBits_shr_eq_of_truncate32 {x y : BitVec 64} {sz : Nat}
    (hsz : sz ≤ 32) (h32 : x.truncate 32 = y.truncate 32) :
    (reverseBits x) >>> (64 - sz) = (reverseBits y) >>> (64 - sz) := by
  have hget : ∀ (v : BitVec 64) (k : Nat), k < 64 →
      (reverseBits v).getLsbD k = v.getLsbD (63 - k) := by
    intro v k hk
    rw [reverseBits_eq_foldl]
    have hl : ∀ i ∈ List.range' 0 64 1, i < 64 := by
      intro i hi; rw [List.mem_range'] at hi; omega
    rw [reverseBits_foldl_getLsbD v _ 0#64 k hk hl]
    have hmem : 63 - k ∈ List.range' 0 64 1 := by
      rw [List.mem_range']; exact ⟨63 - k, by omega, by omega⟩
    simp [hmem]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_ushiftRight]
  by_cases hlt : 64 - sz + i < 64
  · rw [hget x _ hlt, hget y _ hlt]
    have hidx : 63 - (64 - sz + i) < 32 := by omega
    have := congrArg (·.getLsbD (63 - (64 - sz + i))) h32
    simpa [BitVec.truncate, BitVec.getLsbD_setWidth, hidx] using this
  · rw [BitVec.getLsbD_of_ge _ _ (by omega), BitVec.getLsbD_of_ge _ _ (by omega)]

private theorem evalCrc32_eq_of_readReg {s₁ s₂ : State} {c : Bool} {sz : MemWidth} {rn rm : Reg}
    (hrn : s₁.readReg .W32 rn = s₂.readReg .W32 rn)
    (hrm : s₁.readReg (match sz with | .X64 => .W64 | _ => .W32) rm =
           s₂.readReg (match sz with | .X64 => .W64 | _ => .W32) rm) :
    evalCrc32 c sz (s₁.readReg32 rn) (s₁.readReg64 rm) =
    evalCrc32 c sz (s₂.readReg32 rn) (s₂.readReg64 rm) := by
  have hrn32 := readReg_W32_inj hrn
  cases sz with
  | X64 =>
    simp only [CpuState.readReg] at hrm
    rw [hrn32, hrm]
  | B8 =>
    have hrm32 := readReg_W32_inj hrm
    simp only [evalCrc32, MemWidth.bytes]
    rw [hrn32, reverseBits_shr_eq_of_truncate32 (by omega) hrm32]
  | H16 =>
    have hrm32 := readReg_W32_inj hrm
    simp only [evalCrc32, MemWidth.bytes]
    rw [hrn32, reverseBits_shr_eq_of_truncate32 (by omega) hrm32]
  | W32 =>
    have hrm32 := readReg_W32_inj hrm
    simp only [evalCrc32, MemWidth.bytes]
    rw [hrn32, reverseBits_shr_eq_of_truncate32 (by omega) hrm32]

private theorem pstateBits_shl28_eq (ps : PState) :
    let b (x : Bool) (i : Nat) : BitVec 64 := if x then 1#64 <<< i else 0#64
    (b ps.n 31 ||| b ps.z 30 ||| b ps.c 29 ||| b ps.v 28) = pstateBits ps <<< 28 := by
  cases ps with
  | mk n z c v =>
    cases n <;> cases z <;> cases c <;> cases v <;> decide

private theorem memAgree_write8 {m₁ m₂ k₁ k₂ : Memory} {ea : BitVec 64} {v₁ v₂ : BitVec 8}
    (h : ∀ a, (k₁.read8 a = m₁.read8 a ∧ k₂.read8 a = m₂.read8 a) ∨ k₁.read8 a = k₂.read8 a)
    (hv : v₁ = v₂) :
    ∀ a, ((k₁.write8 ea v₁).read8 a = m₁.read8 a ∧ (k₂.write8 ea v₂).read8 a = m₂.read8 a) ∨
      (k₁.write8 ea v₁).read8 a = (k₂.write8 ea v₂).read8 a := by
  intro a
  by_cases heq : a = ea
  · right; simp [Mem.read8, Mem.write8, heq, hv]
  · rw [write8_read8_ne _ _ _ _ heq, write8_read8_ne _ _ _ _ heq]; exact h a

private theorem memAgree_write64 {m₁ m₂ k₁ k₂ : Memory} {ea : BitVec 64} {v : BitVec 64}
    (h : ∀ a, (k₁.read8 a = m₁.read8 a ∧ k₂.read8 a = m₂.read8 a) ∨ k₁.read8 a = k₂.read8 a) :
    ∀ a, ((k₁.write64 ea v).read8 a = m₁.read8 a ∧ (k₂.write64 ea v).read8 a = m₂.read8 a) ∨
      (k₁.write64 ea v).read8 a = (k₂.write64 ea v).read8 a := by
  simp only [Mem.write64]
  exact memAgree_write8 (memAgree_write8 (memAgree_write8 (memAgree_write8
    (memAgree_write8 (memAgree_write8 (memAgree_write8 (memAgree_write8
      h rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl

private theorem memAgree_write128 {m₁ m₂ k₁ k₂ : Memory} {ea : BitVec 64} {v : BitVec 128}
    (h : ∀ a, (k₁.read8 a = m₁.read8 a ∧ k₂.read8 a = m₂.read8 a) ∨ k₁.read8 a = k₂.read8 a) :
    ∀ a, ((k₁.write128 ea v).read8 a = m₁.read8 a ∧ (k₂.write128 ea v).read8 a = m₂.read8 a) ∨
      (k₁.write128 ea v).read8 a = (k₂.write128 ea v).read8 a := by
  simp only [Mem.write128]
  exact memAgree_write64 (memAgree_write64 h)

/-! ## 4. Per-Family Non-DIT Soundness Lemmas -/

/-! ### 4.1 Data-Processing (Immediate & Register) -/

private theorem nonDit_dataProc3 {s₁ s₂ : State}
    (w : RegWidth) (op : DataProc3Op) (rd rn rm ra : Reg)
    (hrefl : NonDitOutAgree s₁ s₂ s₁ s₂)
    (hvals : nonDitDataVals s₁ (execInstPure (.dataProc3 w op rd rn rm ra) s₁)
               (.dataProc3 w op rd rn rm ra) [] =
             nonDitDataVals s₂ (execInstPure (.dataProc3 w op rd rn rm ra) s₂)
               (.dataProc3 w op rd rn rm ra) []) :
    NonDitOutAgree s₁ s₂
      (execInstPure (.dataProc3 w op rd rn rm ra) s₁)
      (execInstPure (.dataProc3 w op rd rn rm ra) s₂) := by
  dsimp only [execInstPure, execDataProc3]
  cases op with
  | MADD =>
    dsimp only [nonDitDataVals] at hvals
    have hrn := (List.cons.inj hvals).1
    have hrm := (List.cons.inj (List.cons.inj hvals).2).1
    have hra := (List.cons.inj (List.cons.inj (List.cons.inj hvals).2).2).1
    cases w with
    | W32 =>
      rw [readReg_W32_inj hrn, readReg_W32_inj hrm, readReg_W32_inj hra]
      exact outAgree_advancePC (outAgree_writeReg hrefl rfl)
    | W64 =>
      simp only [CpuState.readReg] at hrn hrm hra
      rw [hrn, hrm, hra]
      exact outAgree_advancePC (outAgree_writeReg hrefl rfl)
  | MSUB =>
    dsimp only [nonDitDataVals] at hvals
    have hrn := (List.cons.inj hvals).1
    have hrm := (List.cons.inj (List.cons.inj hvals).2).1
    have hra := (List.cons.inj (List.cons.inj (List.cons.inj hvals).2).2).1
    cases w with
    | W32 =>
      rw [readReg_W32_inj hrn, readReg_W32_inj hrm, readReg_W32_inj hra]
      exact outAgree_advancePC (outAgree_writeReg hrefl rfl)
    | W64 =>
      simp only [CpuState.readReg] at hrn hrm hra
      rw [hrn, hrm, hra]
      exact outAgree_advancePC (outAgree_writeReg hrefl rfl)
  | SMADDL =>
    dsimp only [nonDitDataVals] at hvals
    have hrn := readReg_W32_inj (List.cons.inj hvals).1
    have hrm := readReg_W32_inj (List.cons.inj (List.cons.inj hvals).2).1
    have hra := (List.cons.inj (List.cons.inj (List.cons.inj hvals).2).2).1
    rw [hrn, hrm, hra]
    exact outAgree_advancePC (outAgree_writeReg hrefl rfl)
  | SMSUBL =>
    dsimp only [nonDitDataVals] at hvals
    have hrn := readReg_W32_inj (List.cons.inj hvals).1
    have hrm := readReg_W32_inj (List.cons.inj (List.cons.inj hvals).2).1
    have hra := (List.cons.inj (List.cons.inj (List.cons.inj hvals).2).2).1
    rw [hrn, hrm, hra]
    exact outAgree_advancePC (outAgree_writeReg hrefl rfl)
  | UMADDL =>
    dsimp only [nonDitDataVals] at hvals
    have hrn := readReg_W32_inj (List.cons.inj hvals).1
    have hrm := readReg_W32_inj (List.cons.inj (List.cons.inj hvals).2).1
    have hra := (List.cons.inj (List.cons.inj (List.cons.inj hvals).2).2).1
    rw [hrn, hrm, hra]
    exact outAgree_advancePC (outAgree_writeReg hrefl rfl)
  | UMSUBL =>
    dsimp only [nonDitDataVals] at hvals
    have hrn := readReg_W32_inj (List.cons.inj hvals).1
    have hrm := readReg_W32_inj (List.cons.inj (List.cons.inj hvals).2).1
    have hra := (List.cons.inj (List.cons.inj (List.cons.inj hvals).2).2).1
    rw [hrn, hrm, hra]
    exact outAgree_advancePC (outAgree_writeReg hrefl rfl)
  | SMULH =>
    dsimp only [nonDitDataVals] at hvals
    have hrn := (List.cons.inj hvals).1
    have hrm := (List.cons.inj (List.cons.inj hvals).2).1
    rw [hrn, hrm]
    exact outAgree_advancePC (outAgree_writeReg hrefl rfl)
  | UMULH =>
    dsimp only [nonDitDataVals] at hvals
    have hrn := (List.cons.inj hvals).1
    have hrm := (List.cons.inj (List.cons.inj hvals).2).1
    rw [hrn, hrm]
    exact outAgree_advancePC (outAgree_writeReg hrefl rfl)

/-! ### 4.2 Branches, System, `sysReg`, `dcZva`, & `fmovGprVec` -/

private theorem nonDit_sysReg {s₁ s₂ : State}
    (isRead : Bool) (sysreg : BitVec 15) (rt : Reg)
    (hrefl : NonDitOutAgree s₁ s₂ s₁ s₂)
    (hnoVar : Effect.varTime ∉ instEffectsBase s₁ (execInstPure (.sysReg isRead sysreg rt) s₁)
               (.sysReg isRead sysreg rt))
    (hvals : nonDitDataVals s₁ (execInstPure (.sysReg isRead sysreg rt) s₁)
               (.sysReg isRead sysreg rt)
               (instEffectsBase s₁ (execInstPure (.sysReg isRead sysreg rt) s₁)
                 (.sysReg isRead sysreg rt)) =
             nonDitDataVals s₂ (execInstPure (.sysReg isRead sysreg rt) s₂)
               (.sysReg isRead sysreg rt)
               (instEffectsBase s₂ (execInstPure (.sysReg isRead sysreg rt) s₂)
                 (.sysReg isRead sysreg rt))) :
    NonDitOutAgree s₁ s₂
      (execInstPure (.sysReg isRead sysreg rt) s₁)
      (execInstPure (.sysReg isRead sysreg rt) s₂) := by
  dsimp only [instEffectsBase] at hnoVar
  dsimp only [nonDitDataVals] at hvals
  dsimp only [execInstPure]
  cases isRead with
  | true =>
    have hsome : (sysRegReadVal? s₁ sysreg).isSome = true := by
      cases hs : (sysRegReadVal? s₁ sysreg).isSome
      · simp [hs] at hnoVar
      · rfl
    dsimp only [sysRegReadVal?] at hsome hvals
    by_cases h1 : sysreg == 0x5e82#15
    · simp only [h1, ↓reduceIte] at hvals ⊢
      exact outAgree_advancePC (outAgree_writeReg64 hrefl (List.cons.inj hvals).1)
    · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hsome hvals ⊢
      by_cases h2 : sysreg == 0x5a10#15
      · simp only [h2, ↓reduceIte] at hvals ⊢
        rw [pstateBits_shl28_eq s₁.pstate, pstateBits_shl28_eq s₂.pstate]
        exact outAgree_advancePC (outAgree_writeReg64 hrefl (List.cons.inj hvals).1)
      · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hsome hvals ⊢
        by_cases h3 : sysreg == 0x5a20#15
        · simp only [h3, ↓reduceIte]
          exact outAgree_advancePC (outAgree_writeReg64 hrefl rfl)
        · simp only [h3, Bool.false_eq_true, ↓reduceIte] at hsome hvals ⊢
          by_cases h4 : sysreg == 0x5a21#15
          · simp only [h4, ↓reduceIte] at hvals ⊢
            exact outAgree_advancePC (outAgree_writeReg64 hrefl (List.cons.inj hvals).1)
          · simp only [h4, Bool.false_eq_true, ↓reduceIte] at hsome hvals ⊢
            by_cases h5 : sysreg == 0x5807#15
            · simp only [h5, ↓reduceIte]
              exact outAgree_advancePC (outAgree_writeReg64 hrefl rfl)
            · simp only [h5, Bool.false_eq_true, ↓reduceIte] at hsome hvals ⊢
              by_cases h6 : sysreg == 0x5a15#15
              · simp only [h6, ↓reduceIte] at hvals ⊢
                exact outAgree_advancePC (outAgree_writeReg64 hrefl (List.cons.inj hvals).1)
              · simp [h6] at hsome
  | false =>
    have hok₁ : (sysRegWriteKnown sysreg && !(sysreg == 0x5a20#15 && s₁.readReg64 rt != 0#64)) = true := by
      cases hk : (sysRegWriteKnown sysreg && !(sysreg == 0x5a20#15 && s₁.readReg64 rt != 0#64))
      · simp only [Bool.false_eq_true, ↓reduceIte, hk] at hnoVar
        exact absurd (List.Mem.head _) hnoVar
      · rfl
    have hknown : sysRegWriteKnown sysreg = true := (Bool.and_eq_true _ _ ▸ hok₁).1
    simp only [hok₁, ↓reduceIte] at hvals
    cases hok₂ : (sysRegWriteKnown sysreg && !(sysreg == 0x5a20#15 && s₂.readReg64 rt != 0#64))
    · simp only [hok₂, Bool.false_eq_true, ↓reduceIte] at hvals
      cases hvals
    · simp only [hok₂, ↓reduceIte] at hvals
      have hrt : s₁.readReg64 rt = s₂.readReg64 rt := (List.cons.inj hvals).1
      dsimp only [sysRegWriteKnown] at hknown
      by_cases h1 : sysreg == 0x5e82#15
      · simp only [h1, ↓reduceIte]
        exact outAgree_advancePC (outAgree_setTpidr hrefl hrt)
      · simp only [h1, Bool.false_eq_true, ↓reduceIte, Bool.false_or] at hknown ⊢
        by_cases h2 : sysreg == 0x5a10#15
        · simp only [h2, ↓reduceIte]
          exact outAgree_advancePC (outAgree_setPState hrefl (by rw [hrt]))
        · simp only [h2, Bool.false_eq_true, ↓reduceIte, Bool.false_or] at hknown ⊢
          by_cases h3 : sysreg == 0x5a20#15
          · simp only [h3, ↓reduceIte, hrt]
            split
            · exact outAgree_advancePC hrefl
            · exact outAgree_setStatus hrefl rfl
          · simp only [h3, Bool.false_eq_true, ↓reduceIte, Bool.false_or] at hknown ⊢
            by_cases h4 : sysreg == 0x5a21#15
            · simp only [h4, ↓reduceIte]
              exact outAgree_advancePC (outAgree_setFpsr hrefl (by rw [hrt]))
            · simp only [h4, Bool.false_eq_true, ↓reduceIte, Bool.false_or] at hknown ⊢
              have h5 : (sysreg == 0x5807#15) = false := by
                have h6 : sysreg = 0x5a15#15 := beq_iff_eq.mp hknown
                subst h6; decide
              simp only [h5, hknown, Bool.false_eq_true, ↓reduceIte]
              exact outAgree_advancePC (outAgree_setDit hrefl (by rw [hrt]))

private theorem nonDit_dcZva {s₁ s₂ : State} (rt : Reg)
    (hperm : SameMemPerms s₁.mem s₂.mem)
    (hrefl : NonDitOutAgree s₁ s₂ s₁ s₂)
    (hvals : nonDitDataVals s₁ (execInstPure (.dcZva rt) s₁) (.dcZva rt)
               (instEffectsBase s₁ (execInstPure (.dcZva rt) s₁) (.dcZva rt)) =
             nonDitDataVals s₂ (execInstPure (.dcZva rt) s₂) (.dcZva rt)
               (instEffectsBase s₂ (execInstPure (.dcZva rt) s₂) (.dcZva rt))) :
    NonDitOutAgree s₁ s₂ (execInstPure (.dcZva rt) s₁) (execInstPure (.dcZva rt) s₂) := by
  dsimp only [nonDitDataVals] at hvals
  have hrt : s₁.readReg64 rt = s₂.readReg64 rt := (List.cons.inj hvals).1
  dsimp only [execInstPure]
  rw [hrt, canWrite_eq_of_samePerms hperm]
  split
  · exact outAgree_setStatus hrefl rfl
  · simp only [simdStoreRegs, Mem.writeSimdSized]
    exact outAgree_advancePC (outAgree_setMem hrefl
      (memAgree_write128 (memAgree_write128 (memAgree_write128 (memAgree_write128
        (fun _ => Or.inl ⟨rfl, rfl⟩))))))

private theorem nonDit_fmovGprVec {s₁ s₂ : State}
    (sf : Bool) (ftype rmode : BitVec 2) (opcode : BitVec 3) (rn rd : VReg)
    (hrefl : NonDitOutAgree s₁ s₂ s₁ s₂)
    (hnoVar : Effect.varTime ∉ instEffectsBase s₁
                (execInstPure (.fmovGprVec sf ftype rmode opcode rn rd) s₁)
                (.fmovGprVec sf ftype rmode opcode rn rd))
    (hvals : nonDitDataVals s₁
               (execInstPure (.fmovGprVec sf ftype rmode opcode rn rd) s₁)
               (.fmovGprVec sf ftype rmode opcode rn rd)
               (instEffectsBase s₁
                 (execInstPure (.fmovGprVec sf ftype rmode opcode rn rd) s₁)
                 (.fmovGprVec sf ftype rmode opcode rn rd)) =
             nonDitDataVals s₂
               (execInstPure (.fmovGprVec sf ftype rmode opcode rn rd) s₂)
               (.fmovGprVec sf ftype rmode opcode rn rd)
               (instEffectsBase s₂
                 (execInstPure (.fmovGprVec sf ftype rmode opcode rn rd) s₂)
                 (.fmovGprVec sf ftype rmode opcode rn rd))) :
    NonDitOutAgree s₁ s₂
      (execInstPure (.fmovGprVec sf ftype rmode opcode rn rd) s₁)
      (execInstPure (.fmovGprVec sf ftype rmode opcode rn rd) s₂) := by
  dsimp only [instEffectsBase] at hnoVar
  have hbw : fmovGprVecIsBitwise sf ftype rmode opcode = true := by
    cases hb : fmovGprVecIsBitwise sf ftype rmode opcode
    · simp [hb] at hnoVar
    · rfl
  dsimp only [fmovGprVecIsBitwise] at hbw
  dsimp only [nonDitDataVals] at hvals
  dsimp only [execInstPure]
  by_cases hop6 : opcode == 0b110#3
  · simp only [hop6, ↓reduceIte] at hvals ⊢
    by_cases hc1 : (!sf && ftype == 0b00#2 && rmode == 0b00#2) = true
    · simp only [hc1, ↓reduceIte] at hvals ⊢
      exact outAgree_advancePC (outAgree_writeReg32 hrefl (zeroExtend32_inj (List.cons.inj hvals).1))
    · simp only [hc1, Bool.false_eq_true, ↓reduceIte] at hvals ⊢
      by_cases hc2 : (sf && ftype == 0b01#2 && rmode == 0b00#2) = true
      · simp only [hc2, ↓reduceIte] at hvals ⊢
        exact outAgree_advancePC (outAgree_writeReg64 hrefl (List.cons.inj hvals).1)
      · simp only [hc2, Bool.false_eq_true, ↓reduceIte] at hvals ⊢
        have hc3 : (sf && ftype == 0b10#2 && rmode == 0b01#2) = true := by
          simp only [hop6, Bool.true_or, Bool.true_and, hc1, hc2, Bool.false_or] at hbw
          exact hbw
        simp only [hc3, ↓reduceIte] at hvals ⊢
        exact outAgree_advancePC (outAgree_writeReg64 hrefl (List.cons.inj hvals).1)
  · have hop7 : opcode == 0b111#3 := by
      simp only [hop6, Bool.false_or, Bool.and_eq_true] at hbw
      exact hbw.1
    simp only [hop6, hop7, Bool.false_eq_true, ↓reduceIte] at hvals ⊢
    by_cases hc1 : (!sf && ftype == 0b00#2 && rmode == 0b00#2) = true
    · simp only [hc1, ↓reduceIte] at hvals ⊢
      exact outAgree_advancePC (outAgree_writeVReg32 hrefl (zeroExtend32_inj (List.cons.inj hvals).1))
    · simp only [hc1, Bool.false_eq_true, ↓reduceIte] at hvals ⊢
      by_cases hc2 : (sf && ftype == 0b01#2 && rmode == 0b00#2) = true
      · simp only [hc2, ↓reduceIte] at hvals ⊢
        exact outAgree_advancePC (outAgree_writeVReg64 hrefl (List.cons.inj hvals).1)
      · simp only [hc2, Bool.false_eq_true, ↓reduceIte] at hvals ⊢
        have hc3 : (sf && ftype == 0b10#2 && rmode == 0b01#2) = true := by
          simp only [hop7, Bool.or_true, Bool.true_and, hc1, hc2, Bool.false_or] at hbw
          exact hbw
        simp only [hc3, ↓reduceIte] at hvals ⊢
        have hlo := (List.cons.inj hvals).1
        have hhi := (List.cons.inj (List.cons.inj hvals).2).1
        exact outAgree_advancePC (outAgree_writeVReg128 hrefl (by rw [hlo, hhi]))

/-! ### 4.3 General-Purpose Loads, Stores, Atomics, & Exclusives -/

private theorem nonDit_ldr {s₁ s₂ : State}
    (w : RegWidth) (sz : MemWidth) (signed : Bool) (rt : Reg) (addr : AddrMode)
    (hrefl : NonDitOutAgree s₁ s₂ s₁ s₂)
    (hbase : instEffectsBase s₁ (execInstPure (.ldr w sz signed rt addr) s₁) (.ldr w sz signed rt addr) =
             instEffectsBase s₂ (execInstPure (.ldr w sz signed rt addr) s₂) (.ldr w sz signed rt addr))
    (hvals : nonDitDataVals s₁ (execInstPure (.ldr w sz signed rt addr) s₁) (.ldr w sz signed rt addr)
               (instEffectsBase s₁ (execInstPure (.ldr w sz signed rt addr) s₁) (.ldr w sz signed rt addr)) =
             nonDitDataVals s₂ (execInstPure (.ldr w sz signed rt addr) s₂) (.ldr w sz signed rt addr)
               (instEffectsBase s₂ (execInstPure (.ldr w sz signed rt addr) s₂) (.ldr w sz signed rt addr))) :
    NonDitOutAgree s₁ s₂
      (execInstPure (.ldr w sz signed rt addr) s₁)
      (execInstPure (.ldr w sz signed rt addr) s₂) := by
  dsimp only [instEffectsBase] at hbase hvals
  dsimp only [nonDitDataVals] at hvals
  dsimp only [execInstPure, execLdr]
  cases hsp₁ : checkAddrSPAligned s₁ addr <;> cases hsp₂ : checkAddrSPAligned s₂ addr <;>
    simp only [hsp₁, hsp₂, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbase hvals ⊢
  · exact outAgree_setStatus_exc _ _ hrefl
  · cases hcr₂ : s₂.mem.canRead (evalAddrMode s₂ addr).1 sz.bytes <;>
      simp only [hcr₂, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbase ⊢
    · exact outAgree_setStatus_exc _ _ hrefl
    · cases hbase
  · cases hcr₁ : s₁.mem.canRead (evalAddrMode s₁ addr).1 sz.bytes <;>
      simp only [hcr₁, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbase ⊢
    · exact outAgree_setStatus_exc _ _ hrefl
    · cases hbase
  · cases hcr₁ : s₁.mem.canRead (evalAddrMode s₁ addr).1 sz.bytes <;>
      cases hcr₂ : s₂.mem.canRead (evalAddrMode s₂ addr).1 sz.bytes <;>
      simp only [hcr₁, hcr₂, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbase hvals ⊢
    · exact outAgree_setStatus_exc _ _ hrefl
    · cases hbase
    · cases hbase
    · have hea : (evalAddrMode s₁ addr).1 = (evalAddrMode s₂ addr).1 := by
        have := (List.cons.inj hbase).1; injection this
      have hwb := evalAddrMode_wb_eq hea
      have hmw := (List.append_inj hvals (addrModeDataVals_length_eq s₁ s₂ addr)).2
      rw [← hea] at hmw
      have hspan := (memDataWords_elim hmw).1 _ _ (List.Mem.head _)
      have hval : s₁.mem.readSized sz signed (evalAddrMode s₁ addr).1 =
          s₂.mem.readSized sz signed (evalAddrMode s₂ addr).1 := by
        rw [← hea]; exact readSized_eq_of_span sz signed hspan
      rw [← hwb]
      exact outAgree_advancePC (outAgree_writeReg (outAgree_optWb hrefl) hval)

private theorem nonDit_str {s₁ s₂ : State}
    (sz : MemWidth) (rt : Reg) (addr : AddrMode)
    (hrefl : NonDitOutAgree s₁ s₂ s₁ s₂)
    (hbase : instEffectsBase s₁ (execInstPure (.str sz rt addr) s₁) (.str sz rt addr) =
             instEffectsBase s₂ (execInstPure (.str sz rt addr) s₂) (.str sz rt addr))
    (hvals : nonDitDataVals s₁ (execInstPure (.str sz rt addr) s₁) (.str sz rt addr)
               (instEffectsBase s₁ (execInstPure (.str sz rt addr) s₁) (.str sz rt addr)) =
             nonDitDataVals s₂ (execInstPure (.str sz rt addr) s₂) (.str sz rt addr)
               (instEffectsBase s₂ (execInstPure (.str sz rt addr) s₂) (.str sz rt addr))) :
    NonDitOutAgree s₁ s₂
      (execInstPure (.str sz rt addr) s₁)
      (execInstPure (.str sz rt addr) s₂) := by
  dsimp only [instEffectsBase] at hbase hvals
  dsimp only [nonDitDataVals] at hvals
  dsimp only [execInstPure, execStr]
  cases hsp₁ : checkAddrSPAligned s₁ addr <;> cases hsp₂ : checkAddrSPAligned s₂ addr <;>
    simp only [hsp₁, hsp₂, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbase hvals ⊢
  · exact outAgree_setStatus_exc _ _ hrefl
  · cases hcw₂ : s₂.mem.canWrite (evalAddrMode s₂ addr).1 sz.bytes <;>
      simp only [hcw₂, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbase ⊢
    · exact outAgree_setStatus_exc _ _ hrefl
    · cases hbase
  · cases hcw₁ : s₁.mem.canWrite (evalAddrMode s₁ addr).1 sz.bytes <;>
      simp only [hcw₁, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbase ⊢
    · exact outAgree_setStatus_exc _ _ hrefl
    · cases hbase
  · cases hcw₁ : s₁.mem.canWrite (evalAddrMode s₁ addr).1 sz.bytes <;>
      cases hcw₂ : s₂.mem.canWrite (evalAddrMode s₂ addr).1 sz.bytes <;>
      simp only [hcw₁, hcw₂, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbase hvals ⊢
    · exact outAgree_setStatus_exc _ _ hrefl
    · cases hbase
    · cases hbase
    · have hea : (evalAddrMode s₁ addr).1 = (evalAddrMode s₂ addr).1 := by
        have := (List.cons.inj hbase).1; injection this
      have hwb := evalAddrMode_wb_eq hea
      have hmw := (List.append_inj hvals (addrModeDataVals_length_eq s₁ s₂ addr)).2
      rw [← hea] at hmw
      have hspan := (memDataWords_elim hmw).2 _ _ (List.Mem.head _)
      have hmem₁ : (execInstPure (.str sz rt addr) s₁).mem =
          s₁.mem.writeSized sz (evalAddrMode s₁ addr).1 (s₁.readReg64 rt) := by
        simp only [execInstPure, execStr, hsp₁, hcw₁, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        cases (evalAddrMode s₁ addr).2 <;> rfl
      have hmem₂ : (execInstPure (.str sz rt addr) s₂).mem =
          s₂.mem.writeSized sz (evalAddrMode s₂ addr).1 (s₂.readReg64 rt) := by
        simp only [execInstPure, execStr, hsp₂, hcw₂, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        cases (evalAddrMode s₂ addr).2 <;> rfl
      rw [hmem₁, hmem₂] at hspan
      have hm := mem_agree_of_write_span s₁.mem s₂.mem hspan
        (fun a hn => writeSized_read8_outside _ _ _ _ _ hn)
        (fun a hn => writeSized_read8_outside _ _ _ _ _ (by rw [← hea]; exact hn))
      rw [← hwb]
      exact outAgree_advancePC (outAgree_optWb (outAgree_setMem hrefl hm))

private theorem nonDit_execLdp {s₁ s₂ : State}
    (w : RegWidth) (signed : Bool) (rt1 rt2 : Reg) (addr : AddrMode)
    (hrefl : NonDitOutAgree s₁ s₂ s₁ s₂)
    (hbase :
      (if !checkAddrSPAligned s₁ addr then []
       else let ea := (evalAddrMode s₁ addr).1; let sz := pairMemWidth w signed
            let step := BitVec.ofNat 64 sz.bytes
            if s₁.mem.canRead ea sz.bytes && s₁.mem.canRead (ea + step) sz.bytes then
              [Effect.memRead ea sz.bytes, Effect.memRead (ea + step) sz.bytes] else []) =
      (if !checkAddrSPAligned s₂ addr then []
       else let ea := (evalAddrMode s₂ addr).1; let sz := pairMemWidth w signed
            let step := BitVec.ofNat 64 sz.bytes
            if s₂.mem.canRead ea sz.bytes && s₂.mem.canRead (ea + step) sz.bytes then
              [Effect.memRead ea sz.bytes, Effect.memRead (ea + step) sz.bytes] else []))
    (hmw : ∀ ea₁ ea₂,
      checkAddrSPAligned s₁ addr = true → checkAddrSPAligned s₂ addr = true →
      ea₁ = (evalAddrMode s₁ addr).1 → ea₂ = (evalAddrMode s₂ addr).1 →
      let sz := pairMemWidth w signed; let step := BitVec.ofNat 64 sz.bytes
      s₁.mem.canRead ea₁ sz.bytes = true → s₁.mem.canRead (ea₁ + step) sz.bytes = true →
      s₂.mem.canRead ea₂ sz.bytes = true → s₂.mem.canRead (ea₂ + step) sz.bytes = true →
      memDataWords s₁ (execLdp w signed rt1 rt2 addr s₁)
        [Effect.memRead ea₁ sz.bytes, Effect.memRead (ea₁ + step) sz.bytes] =
      memDataWords s₂ (execLdp w signed rt1 rt2 addr s₂)
        [Effect.memRead ea₂ sz.bytes, Effect.memRead (ea₂ + step) sz.bytes]) :
    NonDitOutAgree s₁ s₂ (execLdp w signed rt1 rt2 addr s₁) (execLdp w signed rt1 rt2 addr s₂) := by
  cases signed <;> cases w <;> (
    dsimp only [execLdp, pairMemWidth, MemWidth.bytes] at hbase hmw ⊢
    cases hsp₁ : checkAddrSPAligned s₁ addr <;> cases hsp₂ : checkAddrSPAligned s₂ addr <;>
      simp only [hsp₁, hsp₂, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbase ⊢
    · exact outAgree_setStatus_exc _ _ hrefl
    · cases hcr₂ : (s₂.mem.canRead (evalAddrMode s₂ addr).1 _ &&
          s₂.mem.canRead ((evalAddrMode s₂ addr).1 + _) _) <;>
        simp only [hcr₂, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbase ⊢
      · exact outAgree_setStatus_exc _ _ hrefl
      · cases hbase
    · cases hcr₁ : (s₁.mem.canRead (evalAddrMode s₁ addr).1 _ &&
          s₁.mem.canRead ((evalAddrMode s₁ addr).1 + _) _) <;>
        simp only [hcr₁, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbase ⊢
      · exact outAgree_setStatus_exc _ _ hrefl
      · cases hbase
    · cases hcr₁ : (s₁.mem.canRead (evalAddrMode s₁ addr).1 _ &&
          s₁.mem.canRead ((evalAddrMode s₁ addr).1 + _) _) <;>
        cases hcr₂ : (s₂.mem.canRead (evalAddrMode s₂ addr).1 _ &&
          s₂.mem.canRead ((evalAddrMode s₂ addr).1 + _) _) <;>
        simp only [hcr₁, hcr₂, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbase ⊢
      · exact outAgree_setStatus_exc _ _ hrefl
      · cases hbase
      · cases hbase
      · have hea : (evalAddrMode s₁ addr).1 = (evalAddrMode s₂ addr).1 := by
          have := (List.cons.inj hbase).1; injection this
        have hwb := evalAddrMode_wb_eq hea
        have ⟨hr1a, hr1b⟩ := Bool.and_eq_true _ _ |>.mp hcr₁
        have ⟨hr2a, hr2b⟩ := Bool.and_eq_true _ _ |>.mp hcr₂
        have hm := hmw _ _ hsp₁ hsp₂ rfl rfl hr1a hr1b hr2a hr2b
        rw [← hea] at hm
        have hspan1 := (memDataWords_elim hm).1 _ _ (List.Mem.head _)
        have hspan2 := (memDataWords_elim hm).1 _ _ (List.Mem.tail _ (List.Mem.head _))
        rw [← hwb]
        exact outAgree_advancePC
          (outAgree_writeReg
            (outAgree_writeReg (outAgree_optWb hrefl)
              (by rw [← hea]; exact readSized_eq_of_span _ _ hspan1))
            (by rw [← hea]; exact readSized_eq_of_span _ _ hspan2)))

private theorem execStp_mem_eq (w : RegWidth) (rt1 rt2 : Reg) (addr : AddrMode) (s : State)
    (hsp : checkAddrSPAligned s addr = true)
    (hcw : (s.mem.canWrite (evalAddrMode s addr).1 (pairMemWidth w false).bytes &&
            s.mem.canWrite ((evalAddrMode s addr).1 + BitVec.ofNat 64 (pairMemWidth w false).bytes)
              (pairMemWidth w false).bytes) = true) :
    (execStp w rt1 rt2 addr s).mem =
      (s.mem.writeSized (pairMemWidth w false) (evalAddrMode s addr).1 (s.readReg64 rt1)).writeSized
        (pairMemWidth w false)
        ((evalAddrMode s addr).1 + BitVec.ofNat 64 (pairMemWidth w false).bytes) (s.readReg64 rt2) := by
  cases w <;> (
    dsimp only [execStp, pairMemWidth, MemWidth.bytes] at hcw ⊢
    simp only [Bool.false_eq_true, ↓reduceIte] at hcw
    simp only [hsp, hcw, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases (evalAddrMode s addr).2 <;> rfl)

private theorem nonDit_execStp {s₁ s₂ : State}
    (w : RegWidth) (rt1 rt2 : Reg) (addr : AddrMode)
    (hrefl : NonDitOutAgree s₁ s₂ s₁ s₂)
    (hbase :
      (if !checkAddrSPAligned s₁ addr then []
       else let ea := (evalAddrMode s₁ addr).1; let sz := pairMemWidth w false
            let step := BitVec.ofNat 64 sz.bytes
            if s₁.mem.canWrite ea sz.bytes && s₁.mem.canWrite (ea + step) sz.bytes then
              [Effect.memWrite ea sz.bytes, Effect.memWrite (ea + step) sz.bytes] else []) =
      (if !checkAddrSPAligned s₂ addr then []
       else let ea := (evalAddrMode s₂ addr).1; let sz := pairMemWidth w false
            let step := BitVec.ofNat 64 sz.bytes
            if s₂.mem.canWrite ea sz.bytes && s₂.mem.canWrite (ea + step) sz.bytes then
              [Effect.memWrite ea sz.bytes, Effect.memWrite (ea + step) sz.bytes] else []))
    (hmw : ∀ ea₁ ea₂,
      checkAddrSPAligned s₁ addr = true → checkAddrSPAligned s₂ addr = true →
      ea₁ = (evalAddrMode s₁ addr).1 → ea₂ = (evalAddrMode s₂ addr).1 →
      let sz := pairMemWidth w false; let step := BitVec.ofNat 64 sz.bytes
      s₁.mem.canWrite ea₁ sz.bytes = true → s₁.mem.canWrite (ea₁ + step) sz.bytes = true →
      s₂.mem.canWrite ea₂ sz.bytes = true → s₂.mem.canWrite (ea₂ + step) sz.bytes = true →
      memDataWords s₁ (execStp w rt1 rt2 addr s₁)
        [Effect.memWrite ea₁ sz.bytes, Effect.memWrite (ea₁ + step) sz.bytes] =
      memDataWords s₂ (execStp w rt1 rt2 addr s₂)
        [Effect.memWrite ea₂ sz.bytes, Effect.memWrite (ea₂ + step) sz.bytes]) :
    NonDitOutAgree s₁ s₂ (execStp w rt1 rt2 addr s₁) (execStp w rt1 rt2 addr s₂) := by
  have hmemEq₁ := execStp_mem_eq w rt1 rt2 addr s₁
  have hmemEq₂ := execStp_mem_eq w rt1 rt2 addr s₂
  cases w <;> (
    dsimp only [execStp, pairMemWidth, MemWidth.bytes] at hbase hmw hmemEq₁ hmemEq₂ ⊢
    simp only [Bool.false_eq_true, ↓reduceIte] at hmemEq₁ hmemEq₂
    cases hsp₁ : checkAddrSPAligned s₁ addr <;> cases hsp₂ : checkAddrSPAligned s₂ addr <;>
      simp only [hsp₁, hsp₂, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbase ⊢
    · exact outAgree_setStatus_exc _ _ hrefl
    · cases hcw₂ : (s₂.mem.canWrite (evalAddrMode s₂ addr).1 _ &&
          s₂.mem.canWrite ((evalAddrMode s₂ addr).1 + _) _) <;>
        simp only [hcw₂, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbase ⊢
      · exact outAgree_setStatus_exc _ _ hrefl
      · cases hbase
    · cases hcw₁ : (s₁.mem.canWrite (evalAddrMode s₁ addr).1 _ &&
          s₁.mem.canWrite ((evalAddrMode s₁ addr).1 + _) _) <;>
        simp only [hcw₁, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbase ⊢
      · exact outAgree_setStatus_exc _ _ hrefl
      · cases hbase
    · cases hcw₁ : (s₁.mem.canWrite (evalAddrMode s₁ addr).1 _ &&
          s₁.mem.canWrite ((evalAddrMode s₁ addr).1 + _) _) <;>
        cases hcw₂ : (s₂.mem.canWrite (evalAddrMode s₂ addr).1 _ &&
          s₂.mem.canWrite ((evalAddrMode s₂ addr).1 + _) _) <;>
        simp only [hcw₁, hcw₂, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbase ⊢
      · exact outAgree_setStatus_exc _ _ hrefl
      · cases hbase
      · cases hbase
      · have hea : (evalAddrMode s₁ addr).1 = (evalAddrMode s₂ addr).1 := by
          have := (List.cons.inj hbase).1; injection this
        have hwb := evalAddrMode_wb_eq hea
        have ⟨hw1a, hw1b⟩ := Bool.and_eq_true _ _ |>.mp hcw₁
        have ⟨hw2a, hw2b⟩ := Bool.and_eq_true _ _ |>.mp hcw₂
        have hm := hmw _ _ hsp₁ hsp₂ rfl rfl hw1a hw1b hw2a hw2b
        rw [← hea] at hm
        have hspan1 := (memDataWords_elim hm).2 _ _ (List.Mem.head _)
        have hspan2 := (memDataWords_elim hm).2 _ _ (List.Mem.tail _ (List.Mem.head _))
        have hmem₁ := hmemEq₁ hsp₁ hcw₁
        have hmem₂ := hmemEq₂ hsp₂ hcw₂
        rw [← hea] at hmem₂
        rw [hmem₁, hmem₂] at hspan1 hspan2
        have hmAgree := mem_agree_of_write_span2 s₁.mem s₂.mem hspan1 hspan2
          (fun a hn1 hn2 => by
            rw [writeSized_read8_outside _ _ _ _ _ hn2, writeSized_read8_outside _ _ _ _ _ hn1])
          (fun a hn1 hn2 => by
            rw [writeSized_read8_outside _ _ _ _ _ hn2, writeSized_read8_outside _ _ _ _ _ hn1])
        rw [← hwb, ← hea]
        exact outAgree_advancePC (outAgree_optWb (outAgree_setMem hrefl hmAgree)))

private theorem nonDit_ldnp {s₁ s₂ : State}
    (sz : MemWidth) (rn rt rt2 : Reg) (offset : BitVec 64)
    (hrefl : NonDitOutAgree s₁ s₂ s₁ s₂)
    (hbase : instEffectsBase s₁ (execInstPure (.ldnp sz rn rt rt2 offset) s₁) (.ldnp sz rn rt rt2 offset) =
             instEffectsBase s₂ (execInstPure (.ldnp sz rn rt rt2 offset) s₂) (.ldnp sz rn rt rt2 offset))
    (hvals : nonDitDataVals s₁ (execInstPure (.ldnp sz rn rt rt2 offset) s₁) (.ldnp sz rn rt rt2 offset)
               (instEffectsBase s₁ (execInstPure (.ldnp sz rn rt rt2 offset) s₁) (.ldnp sz rn rt rt2 offset)) =
             nonDitDataVals s₂ (execInstPure (.ldnp sz rn rt rt2 offset) s₂) (.ldnp sz rn rt rt2 offset)
               (instEffectsBase s₂ (execInstPure (.ldnp sz rn rt rt2 offset) s₂) (.ldnp sz rn rt rt2 offset))) :
    NonDitOutAgree s₁ s₂
      (execInstPure (.ldnp sz rn rt rt2 offset) s₁)
      (execInstPure (.ldnp sz rn rt rt2 offset) s₂) := by
  cases sz <;> (
    dsimp only [instEffectsBase] at hbase hvals
    dsimp only [nonDitDataVals] at hvals
    dsimp only [execInstPure]
    exact nonDit_execLdp _ false rt rt2 (.Offset rn offset)
      hrefl hbase (fun ea₁ ea₂ hsp₁ hsp₂ hea₁ hea₂ hr1a hr1b hr2a hr2b => by
        simp only [hsp₁, hsp₂, ← hea₁, ← hea₂, hr1a, hr1b, hr2a, hr2b, Bool.not_true,
          Bool.false_eq_true, Bool.and_self, ↓reduceIte] at hvals
        exact hvals))

private theorem nonDit_stnp {s₁ s₂ : State}
    (sz : MemWidth) (rn rt rt2 : Reg) (offset : BitVec 64)
    (hrefl : NonDitOutAgree s₁ s₂ s₁ s₂)
    (hbase : instEffectsBase s₁ (execInstPure (.stnp sz rn rt rt2 offset) s₁) (.stnp sz rn rt rt2 offset) =
             instEffectsBase s₂ (execInstPure (.stnp sz rn rt rt2 offset) s₂) (.stnp sz rn rt rt2 offset))
    (hvals : nonDitDataVals s₁ (execInstPure (.stnp sz rn rt rt2 offset) s₁) (.stnp sz rn rt rt2 offset)
               (instEffectsBase s₁ (execInstPure (.stnp sz rn rt rt2 offset) s₁) (.stnp sz rn rt rt2 offset)) =
             nonDitDataVals s₂ (execInstPure (.stnp sz rn rt rt2 offset) s₂) (.stnp sz rn rt rt2 offset)
               (instEffectsBase s₂ (execInstPure (.stnp sz rn rt rt2 offset) s₂) (.stnp sz rn rt rt2 offset))) :
    NonDitOutAgree s₁ s₂
      (execInstPure (.stnp sz rn rt rt2 offset) s₁)
      (execInstPure (.stnp sz rn rt rt2 offset) s₂) := by
  cases sz <;> (
    dsimp only [instEffectsBase] at hbase hvals
    dsimp only [nonDitDataVals] at hvals
    dsimp only [execInstPure]
    exact nonDit_execStp _ rt rt2 (.Offset rn offset)
      hrefl hbase (fun ea₁ ea₂ hsp₁ hsp₂ hea₁ hea₂ hw1a hw1b hw2a hw2b => by
        simp only [hsp₁, hsp₂, ← hea₁, ← hea₂, hw1a, hw1b, hw2a, hw2b, Bool.not_true,
          Bool.false_eq_true, Bool.and_self, ↓reduceIte] at hvals
        exact hvals))

private theorem nonDit_ldarStlr {s₁ s₂ : State}
    (sz : MemWidth) (isLoad : Bool) (rn rt : Reg)
    (hrefl : NonDitOutAgree s₁ s₂ s₁ s₂)
    (hbase : instEffectsBase s₁ (execInstPure (.ldarStlr sz isLoad rn rt) s₁) (.ldarStlr sz isLoad rn rt) =
             instEffectsBase s₂ (execInstPure (.ldarStlr sz isLoad rn rt) s₂) (.ldarStlr sz isLoad rn rt))
    (hvals : nonDitDataVals s₁ (execInstPure (.ldarStlr sz isLoad rn rt) s₁) (.ldarStlr sz isLoad rn rt)
               (instEffectsBase s₁ (execInstPure (.ldarStlr sz isLoad rn rt) s₁) (.ldarStlr sz isLoad rn rt)) =
             nonDitDataVals s₂ (execInstPure (.ldarStlr sz isLoad rn rt) s₂) (.ldarStlr sz isLoad rn rt)
               (instEffectsBase s₂ (execInstPure (.ldarStlr sz isLoad rn rt) s₂) (.ldarStlr sz isLoad rn rt))) :
    NonDitOutAgree s₁ s₂
      (execInstPure (.ldarStlr sz isLoad rn rt) s₁)
      (execInstPure (.ldarStlr sz isLoad rn rt) s₂) := by
  dsimp only [instEffectsBase] at hbase hvals
  dsimp only [nonDitDataVals] at hvals
  dsimp only [execInstPure]
  cases hsp₁ : checkRegSPAligned s₁ rn <;> cases hsp₂ : checkRegSPAligned s₂ rn <;>
    simp only [hsp₁, hsp₂, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbase hvals ⊢
  · exact outAgree_setStatus_exc _ _ hrefl
  · cases hal₂ : sz.isAligned (s₂.readReg64 rn) <;>
      simp only [hal₂, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbase ⊢
    · exact outAgree_setStatus_exc _ _ hrefl
    · cases isLoad
      · cases hcw₂ : s₂.mem.canWrite (s₂.readReg64 rn) sz.bytes <;>
          simp only [hcw₂, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbase ⊢
        · exact outAgree_setStatus_exc _ _ hrefl
        · cases hbase
      · cases hcr₂ : s₂.mem.canRead (s₂.readReg64 rn) sz.bytes <;>
          simp only [hcr₂, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbase ⊢
        · exact outAgree_setStatus_exc _ _ hrefl
        · cases hbase
  · cases hal₁ : sz.isAligned (s₁.readReg64 rn) <;>
      simp only [hal₁, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbase ⊢
    · exact outAgree_setStatus_exc _ _ hrefl
    · cases isLoad
      · cases hcw₁ : s₁.mem.canWrite (s₁.readReg64 rn) sz.bytes <;>
          simp only [hcw₁, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbase ⊢
        · exact outAgree_setStatus_exc _ _ hrefl
        · cases hbase
      · cases hcr₁ : s₁.mem.canRead (s₁.readReg64 rn) sz.bytes <;>
          simp only [hcr₁, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbase ⊢
        · exact outAgree_setStatus_exc _ _ hrefl
        · cases hbase
  · cases hal₁ : sz.isAligned (s₁.readReg64 rn) <;> cases hal₂ : sz.isAligned (s₂.readReg64 rn) <;>
      simp only [hal₁, hal₂, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbase hvals ⊢
    · exact outAgree_setStatus_exc _ _ hrefl
    · cases isLoad
      · cases hcw₂ : s₂.mem.canWrite (s₂.readReg64 rn) sz.bytes <;>
          simp only [hcw₂, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbase ⊢
        · exact outAgree_setStatus_exc _ _ hrefl
        · cases hbase
      · cases hcr₂ : s₂.mem.canRead (s₂.readReg64 rn) sz.bytes <;>
          simp only [hcr₂, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbase ⊢
        · exact outAgree_setStatus_exc _ _ hrefl
        · cases hbase
    · cases isLoad
      · cases hcw₁ : s₁.mem.canWrite (s₁.readReg64 rn) sz.bytes <;>
          simp only [hcw₁, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbase ⊢
        · exact outAgree_setStatus_exc _ _ hrefl
        · cases hbase
      · cases hcr₁ : s₁.mem.canRead (s₁.readReg64 rn) sz.bytes <;>
          simp only [hcr₁, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbase ⊢
        · exact outAgree_setStatus_exc _ _ hrefl
        · cases hbase
    · cases isLoad <;> simp only [Bool.false_eq_true, ↓reduceIte] at hbase hvals ⊢
      · cases hcw₁ : s₁.mem.canWrite (s₁.readReg64 rn) sz.bytes <;>
          cases hcw₂ : s₂.mem.canWrite (s₂.readReg64 rn) sz.bytes <;>
          simp only [hcw₁, hcw₂, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbase hvals ⊢
        · exact outAgree_setStatus_exc _ _ hrefl
        · cases hbase
        · cases hbase
        · have hea : s₁.readReg64 rn = s₂.readReg64 rn := by
            have := (List.cons.inj hbase).1; injection this
          rw [← hea] at hvals
          have hspan := (memDataWords_elim hvals).2 _ _ (List.Mem.head _)
          have hmem₁ : (execInstPure (.ldarStlr sz false rn rt) s₁).mem =
              s₁.mem.writeSized sz (s₁.readReg64 rn) (s₁.readReg64 rt) := by
            simp [execInstPure, hsp₁, hal₁, hcw₁, CpuState.advancePC, CpuState.setMem]
          have hmem₂ : (execInstPure (.ldarStlr sz false rn rt) s₂).mem =
              s₂.mem.writeSized sz (s₂.readReg64 rn) (s₂.readReg64 rt) := by
            simp [execInstPure, hsp₂, hal₂, hcw₂, CpuState.advancePC, CpuState.setMem]
          rw [hmem₁, hmem₂] at hspan
          have hm := mem_agree_of_write_span s₁.mem s₂.mem hspan
            (fun a hn => writeSized_read8_outside _ _ _ _ _ hn)
            (fun a hn => writeSized_read8_outside _ _ _ _ _ (by rw [← hea]; exact hn))
          exact outAgree_advancePC (outAgree_setMem hrefl hm)
      · cases hcr₁ : s₁.mem.canRead (s₁.readReg64 rn) sz.bytes <;>
          cases hcr₂ : s₂.mem.canRead (s₂.readReg64 rn) sz.bytes <;>
          simp only [hcr₁, hcr₂, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbase hvals ⊢
        · exact outAgree_setStatus_exc _ _ hrefl
        · cases hbase
        · cases hbase
        · have hea : s₁.readReg64 rn = s₂.readReg64 rn := by
            have := (List.cons.inj hbase).1; injection this
          rw [← hea] at hvals
          have hspan := (memDataWords_elim hvals).1 _ _ (List.Mem.head _)
          have hval : s₁.mem.readSized sz false (s₁.readReg64 rn) =
              s₂.mem.readSized sz false (s₂.readReg64 rn) := by
            rw [← hea]; exact readSized_eq_of_span sz false hspan
          exact outAgree_advancePC (outAgree_writeReg hrefl hval)

private theorem nonDit_alignedLoad {s₁ s₂ : State}
    (sz : MemWidth) (rn rt : Reg) (inst : Instr)
    (hrefl : NonDitOutAgree s₁ s₂ s₁ s₂)
    (hexec : ∀ s : State, execInstPure inst s =
      if !checkRegSPAligned s rn then s.setStatus (.Exception "SP alignment fault")
      else let ea := s.readReg64 rn
        if !sz.isAligned ea then s.setStatus (.Exception "alignment fault")
        else if !s.mem.canRead ea sz.bytes then s.setStatus (.Exception "permission fault")
        else (s.writeReg (match sz with | .X64 => .W64 | _ => .W32) rt (s.mem.readSized sz false ea)).advancePC)
    (hbase :
      (if !checkRegSPAligned s₁ rn then []
       else let ea := s₁.readReg64 rn; if sz.isAligned ea && s₁.mem.canRead ea sz.bytes then [Effect.memRead ea sz.bytes] else []) =
      (if !checkRegSPAligned s₂ rn then []
       else let ea := s₂.readReg64 rn; if sz.isAligned ea && s₂.mem.canRead ea sz.bytes then [Effect.memRead ea sz.bytes] else []))
    (hvals :
      memDataWords s₁ (execInstPure inst s₁)
        (if !checkRegSPAligned s₁ rn then []
         else let ea := s₁.readReg64 rn; if sz.isAligned ea && s₁.mem.canRead ea sz.bytes then [Effect.memRead ea sz.bytes] else []) =
      memDataWords s₂ (execInstPure inst s₂)
        (if !checkRegSPAligned s₂ rn then []
         else let ea := s₂.readReg64 rn; if sz.isAligned ea && s₂.mem.canRead ea sz.bytes then [Effect.memRead ea sz.bytes] else [])) :
    NonDitOutAgree s₁ s₂ (execInstPure inst s₁) (execInstPure inst s₂) := by
  rw [hexec s₁, hexec s₂]
  cases hsp₁ : checkRegSPAligned s₁ rn <;> cases hsp₂ : checkRegSPAligned s₂ rn <;>
    simp only [hsp₁, hsp₂, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbase hvals ⊢
  · exact outAgree_setStatus_exc _ _ hrefl
  · cases hok₂ : (sz.isAligned (s₂.readReg64 rn) && s₂.mem.canRead (s₂.readReg64 rn) sz.bytes) <;>
      simp only [hok₂, Bool.false_eq_true, ↓reduceIte] at hbase
    · cases hal₂ : sz.isAligned (s₂.readReg64 rn) <;> simp [hal₂] at hok₂ ⊢
      · exact outAgree_setStatus_exc _ _ hrefl
      · simp [hok₂]; exact outAgree_setStatus_exc _ _ hrefl
    · cases hbase
  · cases hok₁ : (sz.isAligned (s₁.readReg64 rn) && s₁.mem.canRead (s₁.readReg64 rn) sz.bytes) <;>
      simp only [hok₁, Bool.false_eq_true, ↓reduceIte] at hbase
    · cases hal₁ : sz.isAligned (s₁.readReg64 rn) <;> simp [hal₁] at hok₁ ⊢
      · exact outAgree_setStatus_exc _ _ hrefl
      · simp [hok₁]; exact outAgree_setStatus_exc _ _ hrefl
    · cases hbase
  · cases hok₁ : (sz.isAligned (s₁.readReg64 rn) && s₁.mem.canRead (s₁.readReg64 rn) sz.bytes) <;>
      cases hok₂ : (sz.isAligned (s₂.readReg64 rn) && s₂.mem.canRead (s₂.readReg64 rn) sz.bytes) <;>
      simp only [hok₁, hok₂, Bool.false_eq_true, ↓reduceIte] at hbase hvals
    · cases hal₁ : sz.isAligned (s₁.readReg64 rn) <;> cases hal₂ : sz.isAligned (s₂.readReg64 rn) <;>
        simp [hal₁, hal₂] at hok₁ hok₂ ⊢
      · exact outAgree_setStatus_exc _ _ hrefl
      · simp [hok₂]; exact outAgree_setStatus_exc _ _ hrefl
      · simp [hok₁]; exact outAgree_setStatus_exc _ _ hrefl
      · simp [hok₁, hok₂]; exact outAgree_setStatus_exc _ _ hrefl
    · cases hbase
    · cases hbase
    · have ⟨hal₁, hcr₁⟩ := Bool.and_eq_true _ _ |>.mp hok₁
      have ⟨hal₂, hcr₂⟩ := Bool.and_eq_true _ _ |>.mp hok₂
      simp only [hal₁, hal₂, hcr₁, hcr₂, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hea : s₁.readReg64 rn = s₂.readReg64 rn := by
        have := (List.cons.inj hbase).1; injection this
      rw [← hea] at hvals
      have hspan := (memDataWords_elim hvals).1 _ _ (List.Mem.head _)
      have hval : s₁.mem.readSized sz false (s₁.readReg64 rn) =
          s₂.mem.readSized sz false (s₂.readReg64 rn) := by
        rw [← hea]; exact readSized_eq_of_span sz false hspan
      exact outAgree_advancePC (outAgree_writeReg hrefl hval)

private theorem nonDit_stxr {s₁ s₂ : State}
    (sz : MemWidth) (rel : Bool) (rs rn rt : Reg)
    (hrefl : NonDitOutAgree s₁ s₂ s₁ s₂)
    (hbase : instEffectsBase s₁ (execInstPure (.stxr sz rel rs rn rt) s₁) (.stxr sz rel rs rn rt) =
             instEffectsBase s₂ (execInstPure (.stxr sz rel rs rn rt) s₂) (.stxr sz rel rs rn rt))
    (hvals : nonDitDataVals s₁ (execInstPure (.stxr sz rel rs rn rt) s₁) (.stxr sz rel rs rn rt)
               (instEffectsBase s₁ (execInstPure (.stxr sz rel rs rn rt) s₁) (.stxr sz rel rs rn rt)) =
             nonDitDataVals s₂ (execInstPure (.stxr sz rel rs rn rt) s₂) (.stxr sz rel rs rn rt)
               (instEffectsBase s₂ (execInstPure (.stxr sz rel rs rn rt) s₂) (.stxr sz rel rs rn rt))) :
    NonDitOutAgree s₁ s₂
      (execInstPure (.stxr sz rel rs rn rt) s₁)
      (execInstPure (.stxr sz rel rs rn rt) s₂) := by
  dsimp only [instEffectsBase] at hbase hvals
  dsimp only [nonDitDataVals] at hvals
  have hrt : s₁.readReg64 rt = s₂.readReg64 rt := (List.cons.inj hvals).1
  have hmw := (List.cons.inj hvals).2
  dsimp only [execInstPure]
  cases hsp₁ : checkRegSPAligned s₁ rn <;> cases hsp₂ : checkRegSPAligned s₂ rn <;>
    simp only [hsp₁, hsp₂, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbase hmw ⊢
  · exact outAgree_setStatus_exc _ _ hrefl
  · cases hok₂ : (sz.isAligned (s₂.readReg64 rn) && s₂.mem.canWrite (s₂.readReg64 rn) sz.bytes) <;>
      simp only [hok₂, Bool.false_eq_true, ↓reduceIte] at hbase
    · cases hal₂ : sz.isAligned (s₂.readReg64 rn) <;> simp [hal₂] at hok₂ ⊢
      · exact outAgree_setStatus_exc _ _ hrefl
      · simp [hok₂]; exact outAgree_setStatus_exc _ _ hrefl
    · cases hbase
  · cases hok₁ : (sz.isAligned (s₁.readReg64 rn) && s₁.mem.canWrite (s₁.readReg64 rn) sz.bytes) <;>
      simp only [hok₁, Bool.false_eq_true, ↓reduceIte] at hbase
    · cases hal₁ : sz.isAligned (s₁.readReg64 rn) <;> simp [hal₁] at hok₁ ⊢
      · exact outAgree_setStatus_exc _ _ hrefl
      · simp [hok₁]; exact outAgree_setStatus_exc _ _ hrefl
    · cases hbase
  · cases hok₁ : (sz.isAligned (s₁.readReg64 rn) && s₁.mem.canWrite (s₁.readReg64 rn) sz.bytes) <;>
      cases hok₂ : (sz.isAligned (s₂.readReg64 rn) && s₂.mem.canWrite (s₂.readReg64 rn) sz.bytes) <;>
      simp only [hok₁, hok₂, Bool.false_eq_true, ↓reduceIte] at hbase hmw
    · cases hal₁ : sz.isAligned (s₁.readReg64 rn) <;> cases hal₂ : sz.isAligned (s₂.readReg64 rn) <;>
        simp [hal₁, hal₂] at hok₁ hok₂ ⊢
      · exact outAgree_setStatus_exc _ _ hrefl
      · simp [hok₂]; exact outAgree_setStatus_exc _ _ hrefl
      · simp [hok₁]; exact outAgree_setStatus_exc _ _ hrefl
      · simp [hok₁, hok₂]; exact outAgree_setStatus_exc _ _ hrefl
    · cases hbase
    · cases hbase
    · have ⟨hal₁, hcw₁⟩ := Bool.and_eq_true _ _ |>.mp hok₁
      have ⟨hal₂, hcw₂⟩ := Bool.and_eq_true _ _ |>.mp hok₂
      simp only [hal₁, hal₂, hcw₁, hcw₂, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hea : s₁.readReg64 rn = s₂.readReg64 rn := by
        have := (List.cons.inj hbase).1; injection this
      have hex : s₁.exclWillFail = s₂.exclWillFail := by
        simp [CpuState.exclWillFail, hrefl.exclFails]
      cases hf : s₁.exclWillFail
      · have hf₂ : s₂.exclWillFail = false := by rw [← hex]; exact hf
        simp only [hf, hf₂, Bool.false_eq_true, ↓reduceIte] at hmw ⊢
        rw [← hea] at hmw
        have hspan := (memDataWords_elim hmw).2 _ _ (List.Mem.head _)
        have hmem₁ : (execInstPure (.stxr sz rel rs rn rt) s₁).mem =
            s₁.mem.writeSized sz (s₁.readReg64 rn) (s₁.readReg64 rt) := by
          simp [execInstPure, hsp₁, hal₁, hcw₁, hf, CpuState.advancePC, CpuState.writeReg,
            CpuState.writeReg64, CpuState.setMem, CpuState.stepExclOracle]
        have hmem₂ : (execInstPure (.stxr sz rel rs rn rt) s₂).mem =
            s₂.mem.writeSized sz (s₂.readReg64 rn) (s₂.readReg64 rt) := by
          simp [execInstPure, hsp₂, hal₂, hcw₂, hf₂, CpuState.advancePC, CpuState.writeReg,
            CpuState.writeReg64, CpuState.setMem, CpuState.stepExclOracle]
        rw [hmem₁, hmem₂] at hspan
        have hm := mem_agree_of_write_span s₁.mem s₂.mem hspan
          (fun a hn => writeSized_read8_outside _ _ _ _ _ hn)
          (fun a hn => writeSized_read8_outside _ _ _ _ _ (by rw [← hea]; exact hn))
        exact outAgree_advancePC (outAgree_writeReg
          (outAgree_setMem (outAgree_stepExclOracle hrefl) hm) rfl)
      · have hf₂ : s₂.exclWillFail = true := by rw [← hex]; exact hf
        simp only [hf₂, ↓reduceIte]
        exact outAgree_advancePC (outAgree_writeReg (outAgree_stepExclOracle hrefl) rfl)

private theorem nonDit_ldxp {s₁ s₂ : State}
    (sz : MemWidth) (acq : Bool) (rn rt rt2 : Reg)
    (hrefl : NonDitOutAgree s₁ s₂ s₁ s₂)
    (hbase : instEffectsBase s₁ (execInstPure (.ldxp sz acq rn rt rt2) s₁) (.ldxp sz acq rn rt rt2) =
             instEffectsBase s₂ (execInstPure (.ldxp sz acq rn rt rt2) s₂) (.ldxp sz acq rn rt rt2))
    (hvals : nonDitDataVals s₁ (execInstPure (.ldxp sz acq rn rt rt2) s₁) (.ldxp sz acq rn rt rt2)
               (instEffectsBase s₁ (execInstPure (.ldxp sz acq rn rt rt2) s₁) (.ldxp sz acq rn rt rt2)) =
             nonDitDataVals s₂ (execInstPure (.ldxp sz acq rn rt rt2) s₂) (.ldxp sz acq rn rt rt2)
               (instEffectsBase s₂ (execInstPure (.ldxp sz acq rn rt rt2) s₂) (.ldxp sz acq rn rt rt2))) :
    NonDitOutAgree s₁ s₂
      (execInstPure (.ldxp sz acq rn rt rt2) s₁)
      (execInstPure (.ldxp sz acq rn rt rt2) s₂) := by
  dsimp only [instEffectsBase] at hbase hvals
  dsimp only [nonDitDataVals] at hvals
  dsimp only [execInstPure]
  cases hsp₁ : checkRegSPAligned s₁ rn <;> cases hsp₂ : checkRegSPAligned s₂ rn <;>
    simp only [hsp₁, hsp₂, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbase hvals ⊢
  · exact outAgree_setStatus_exc _ _ hrefl
  · cases hok₂ : (((s₂.readReg64 rn &&& (BitVec.ofNat 64 sz.bytes + BitVec.ofNat 64 sz.bytes - 1#64)) == 0#64) &&
        s₂.mem.canRead (s₂.readReg64 rn) (2 * sz.bytes)) <;>
      simp only [hok₂, Bool.false_eq_true, ↓reduceIte] at hbase
    · cases hal₂ : ((s₂.readReg64 rn &&& (BitVec.ofNat 64 sz.bytes + BitVec.ofNat 64 sz.bytes - 1#64)) == 0#64) <;>
        simp [bne, hal₂] at hok₂ ⊢
      · exact outAgree_setStatus_exc _ _ hrefl
      · simp [hok₂]; exact outAgree_setStatus_exc _ _ hrefl
    · cases hbase
  · cases hok₁ : (((s₁.readReg64 rn &&& (BitVec.ofNat 64 sz.bytes + BitVec.ofNat 64 sz.bytes - 1#64)) == 0#64) &&
        s₁.mem.canRead (s₁.readReg64 rn) (2 * sz.bytes)) <;>
      simp only [hok₁, Bool.false_eq_true, ↓reduceIte] at hbase
    · cases hal₁ : ((s₁.readReg64 rn &&& (BitVec.ofNat 64 sz.bytes + BitVec.ofNat 64 sz.bytes - 1#64)) == 0#64) <;>
        simp [bne, hal₁] at hok₁ ⊢
      · exact outAgree_setStatus_exc _ _ hrefl
      · simp [hok₁]; exact outAgree_setStatus_exc _ _ hrefl
    · cases hbase
  · cases hok₁ : (((s₁.readReg64 rn &&& (BitVec.ofNat 64 sz.bytes + BitVec.ofNat 64 sz.bytes - 1#64)) == 0#64) &&
        s₁.mem.canRead (s₁.readReg64 rn) (2 * sz.bytes)) <;>
      cases hok₂ : (((s₂.readReg64 rn &&& (BitVec.ofNat 64 sz.bytes + BitVec.ofNat 64 sz.bytes - 1#64)) == 0#64) &&
        s₂.mem.canRead (s₂.readReg64 rn) (2 * sz.bytes)) <;>
      simp only [hok₁, hok₂, Bool.false_eq_true, ↓reduceIte] at hbase hvals
    · cases hal₁ : ((s₁.readReg64 rn &&& (BitVec.ofNat 64 sz.bytes + BitVec.ofNat 64 sz.bytes - 1#64)) == 0#64) <;>
        cases hal₂ : ((s₂.readReg64 rn &&& (BitVec.ofNat 64 sz.bytes + BitVec.ofNat 64 sz.bytes - 1#64)) == 0#64) <;>
        simp [bne, hal₁, hal₂] at hok₁ hok₂ ⊢
      · exact outAgree_setStatus_exc _ _ hrefl
      · simp [hok₂]; exact outAgree_setStatus_exc _ _ hrefl
      · simp [hok₁]; exact outAgree_setStatus_exc _ _ hrefl
      · simp [hok₁, hok₂]; exact outAgree_setStatus_exc _ _ hrefl
    · cases hbase
    · cases hbase
    · have ⟨hal₁, hcr₁⟩ := Bool.and_eq_true _ _ |>.mp hok₁
      have ⟨hal₂, hcr₂⟩ := Bool.and_eq_true _ _ |>.mp hok₂
      simp only [bne, hal₁, hal₂, hcr₁, hcr₂, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hea : s₁.readReg64 rn = s₂.readReg64 rn := by
        have := (List.cons.inj hbase).1; injection this
      rw [← hea] at hvals
      have hspan1 := (memDataWords_elim hvals).1 _ _ (List.Mem.head _)
      have hspan2 := (memDataWords_elim hvals).1 _ _ (List.Mem.tail _ (List.Mem.head _))
      have hv1 : s₁.mem.readSized sz false (s₁.readReg64 rn) =
          s₂.mem.readSized sz false (s₂.readReg64 rn) := by
        rw [← hea]; exact readSized_eq_of_span sz false hspan1
      have hv2 : s₁.mem.readSized sz false (s₁.readReg64 rn + BitVec.ofNat 64 sz.bytes) =
          s₂.mem.readSized sz false (s₂.readReg64 rn + BitVec.ofNat 64 sz.bytes) := by
        rw [← hea]; exact readSized_eq_of_span sz false hspan2
      exact outAgree_advancePC (outAgree_writeReg (outAgree_writeReg hrefl hv1) hv2)

private theorem nonDit_stxp {s₁ s₂ : State}
    (sz : MemWidth) (rel : Bool) (rs rn rt rt2 : Reg)
    (hrefl : NonDitOutAgree s₁ s₂ s₁ s₂)
    (hbase : instEffectsBase s₁ (execInstPure (.stxp sz rel rs rn rt rt2) s₁) (.stxp sz rel rs rn rt rt2) =
             instEffectsBase s₂ (execInstPure (.stxp sz rel rs rn rt rt2) s₂) (.stxp sz rel rs rn rt rt2))
    (hvals : nonDitDataVals s₁ (execInstPure (.stxp sz rel rs rn rt rt2) s₁) (.stxp sz rel rs rn rt rt2)
               (instEffectsBase s₁ (execInstPure (.stxp sz rel rs rn rt rt2) s₁) (.stxp sz rel rs rn rt rt2)) =
             nonDitDataVals s₂ (execInstPure (.stxp sz rel rs rn rt rt2) s₂) (.stxp sz rel rs rn rt rt2)
               (instEffectsBase s₂ (execInstPure (.stxp sz rel rs rn rt rt2) s₂) (.stxp sz rel rs rn rt rt2))) :
    NonDitOutAgree s₁ s₂
      (execInstPure (.stxp sz rel rs rn rt rt2) s₁)
      (execInstPure (.stxp sz rel rs rn rt rt2) s₂) := by
  dsimp only [instEffectsBase] at hbase hvals
  dsimp only [nonDitDataVals] at hvals
  have hmw := (List.cons.inj (List.cons.inj hvals).2).2
  dsimp only [execInstPure]
  cases hsp₁ : checkRegSPAligned s₁ rn <;> cases hsp₂ : checkRegSPAligned s₂ rn <;>
    simp only [hsp₁, hsp₂, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbase hmw ⊢
  · exact outAgree_setStatus_exc _ _ hrefl
  · cases hok₂ : (((s₂.readReg64 rn &&& (BitVec.ofNat 64 sz.bytes + BitVec.ofNat 64 sz.bytes - 1#64)) == 0#64) &&
        s₂.mem.canWrite (s₂.readReg64 rn) (2 * sz.bytes)) <;>
      simp only [hok₂, Bool.false_eq_true, ↓reduceIte] at hbase
    · cases hal₂ : ((s₂.readReg64 rn &&& (BitVec.ofNat 64 sz.bytes + BitVec.ofNat 64 sz.bytes - 1#64)) == 0#64) <;>
        simp [bne, hal₂] at hok₂ ⊢
      · exact outAgree_setStatus_exc _ _ hrefl
      · simp [hok₂]; exact outAgree_setStatus_exc _ _ hrefl
    · cases hbase
  · cases hok₁ : (((s₁.readReg64 rn &&& (BitVec.ofNat 64 sz.bytes + BitVec.ofNat 64 sz.bytes - 1#64)) == 0#64) &&
        s₁.mem.canWrite (s₁.readReg64 rn) (2 * sz.bytes)) <;>
      simp only [hok₁, Bool.false_eq_true, ↓reduceIte] at hbase
    · cases hal₁ : ((s₁.readReg64 rn &&& (BitVec.ofNat 64 sz.bytes + BitVec.ofNat 64 sz.bytes - 1#64)) == 0#64) <;>
        simp [bne, hal₁] at hok₁ ⊢
      · exact outAgree_setStatus_exc _ _ hrefl
      · simp [hok₁]; exact outAgree_setStatus_exc _ _ hrefl
    · cases hbase
  · cases hok₁ : (((s₁.readReg64 rn &&& (BitVec.ofNat 64 sz.bytes + BitVec.ofNat 64 sz.bytes - 1#64)) == 0#64) &&
        s₁.mem.canWrite (s₁.readReg64 rn) (2 * sz.bytes)) <;>
      cases hok₂ : (((s₂.readReg64 rn &&& (BitVec.ofNat 64 sz.bytes + BitVec.ofNat 64 sz.bytes - 1#64)) == 0#64) &&
        s₂.mem.canWrite (s₂.readReg64 rn) (2 * sz.bytes)) <;>
      simp only [hok₁, hok₂, Bool.false_eq_true, ↓reduceIte] at hbase hmw
    · cases hal₁ : ((s₁.readReg64 rn &&& (BitVec.ofNat 64 sz.bytes + BitVec.ofNat 64 sz.bytes - 1#64)) == 0#64) <;>
        cases hal₂ : ((s₂.readReg64 rn &&& (BitVec.ofNat 64 sz.bytes + BitVec.ofNat 64 sz.bytes - 1#64)) == 0#64) <;>
        simp [bne, hal₁, hal₂] at hok₁ hok₂ ⊢
      · exact outAgree_setStatus_exc _ _ hrefl
      · simp [hok₂]; exact outAgree_setStatus_exc _ _ hrefl
      · simp [hok₁]; exact outAgree_setStatus_exc _ _ hrefl
      · simp [hok₁, hok₂]; exact outAgree_setStatus_exc _ _ hrefl
    · cases hbase
    · cases hbase
    · have ⟨hal₁, hcw₁⟩ := Bool.and_eq_true _ _ |>.mp hok₁
      have ⟨hal₂, hcw₂⟩ := Bool.and_eq_true _ _ |>.mp hok₂
      simp only [bne, hal₁, hal₂, hcw₁, hcw₂, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hea : s₁.readReg64 rn = s₂.readReg64 rn := by
        have := (List.cons.inj hbase).1; injection this
      have hex : s₁.exclWillFail = s₂.exclWillFail := by
        simp [CpuState.exclWillFail, hrefl.exclFails]
      cases hf : s₁.exclWillFail
      · have hf₂ : s₂.exclWillFail = false := by rw [← hex]; exact hf
        simp only [hf, hf₂, Bool.false_eq_true, ↓reduceIte] at hmw ⊢
        rw [← hea] at hmw
        have hspan1 := (memDataWords_elim hmw).2 _ _ (List.Mem.head _)
        have hspan2 := (memDataWords_elim hmw).2 _ _ (List.Mem.tail _ (List.Mem.head _))
        have hmem₁ : (execInstPure (.stxp sz rel rs rn rt rt2) s₁).mem =
            (s₁.mem.writeSized sz (s₁.readReg64 rn) (s₁.readReg64 rt)).writeSized sz
              (s₁.readReg64 rn + BitVec.ofNat 64 sz.bytes) (s₁.readReg64 rt2) := by
          simp [execInstPure, hsp₁, bne, hal₁, hcw₁, hf, CpuState.advancePC, CpuState.writeReg,
            CpuState.writeReg64, CpuState.setMem, CpuState.stepExclOracle]
        have hmem₂ : (execInstPure (.stxp sz rel rs rn rt rt2) s₂).mem =
            (s₂.mem.writeSized sz (s₂.readReg64 rn) (s₂.readReg64 rt)).writeSized sz
              (s₂.readReg64 rn + BitVec.ofNat 64 sz.bytes) (s₂.readReg64 rt2) := by
          simp [execInstPure, hsp₂, bne, hal₂, hcw₂, hf₂, CpuState.advancePC, CpuState.writeReg,
            CpuState.writeReg64, CpuState.setMem, CpuState.stepExclOracle]
        rw [hmem₁, hmem₂] at hspan1 hspan2
        have hm := mem_agree_of_write_span2 s₁.mem s₂.mem hspan1 hspan2
          (fun a hn1 hn2 => by
            rw [writeSized_read8_outside _ _ _ _ _ hn2, writeSized_read8_outside _ _ _ _ _ hn1])
          (fun a hn1 hn2 => by
            rw [writeSized_read8_outside _ _ _ _ _ (by rw [← hea]; exact hn2),
                writeSized_read8_outside _ _ _ _ _ (by rw [← hea]; exact hn1)])
        exact outAgree_advancePC (outAgree_writeReg
          (outAgree_setMem (outAgree_stepExclOracle hrefl) hm) rfl)
      · have hf₂ : s₂.exclWillFail = true := by rw [← hex]; exact hf
        simp only [hf₂, ↓reduceIte]
        exact outAgree_advancePC (outAgree_writeReg (outAgree_stepExclOracle hrefl) rfl)

private theorem cas_mem_eq (sz : MemWidth) (acq rel : Bool) (rs rn rt : Reg) (s : State)
    (hsp : checkRegSPAligned s rn = true)
    (hal : sz.isAligned (s.readReg64 rn) = true)
    (hcrw : (s.mem.canRead (s.readReg64 rn) sz.bytes && s.mem.canWrite (s.readReg64 rn) sz.bytes) = true)
    (hc : (s.mem.readSized sz false (s.readReg64 rn) ==
      (match sz with
       | .B8 => ((s.readReg64 rs).truncate 8).zeroExtend 64
       | .H16 => ((s.readReg64 rs).truncate 16).zeroExtend 64
       | .W32 => ((s.readReg64 rs).truncate 32).zeroExtend 64
       | .X64 => s.readReg64 rs)) = true) :
    (execInstPure (.cas sz acq rel rs rn rt) s).mem =
      s.mem.writeSized sz (s.readReg64 rn) (s.readReg64 rt) := by
  cases sz <;> (
    dsimp only [execInstPure] at hc ⊢
    rw [hsp, hal, hcrw]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [hc]; rfl)

private theorem nonDit_cas {s₁ s₂ : State}
    (sz : MemWidth) (acq rel : Bool) (rs rn rt : Reg)
    (hrefl : NonDitOutAgree s₁ s₂ s₁ s₂)
    (hbase : instEffectsBase s₁ (execInstPure (.cas sz acq rel rs rn rt) s₁) (.cas sz acq rel rs rn rt) =
             instEffectsBase s₂ (execInstPure (.cas sz acq rel rs rn rt) s₂) (.cas sz acq rel rs rn rt))
    (hvals : nonDitDataVals s₁ (execInstPure (.cas sz acq rel rs rn rt) s₁) (.cas sz acq rel rs rn rt)
               (instEffectsBase s₁ (execInstPure (.cas sz acq rel rs rn rt) s₁) (.cas sz acq rel rs rn rt)) =
             nonDitDataVals s₂ (execInstPure (.cas sz acq rel rs rn rt) s₂) (.cas sz acq rel rs rn rt)
               (instEffectsBase s₂ (execInstPure (.cas sz acq rel rs rn rt) s₂) (.cas sz acq rel rs rn rt))) :
    NonDitOutAgree s₁ s₂
      (execInstPure (.cas sz acq rel rs rn rt) s₁)
      (execInstPure (.cas sz acq rel rs rn rt) s₂) := by
  dsimp only [instEffectsBase] at hbase hvals
  dsimp only [nonDitDataVals] at hvals
  have hmw := (List.cons.inj (List.cons.inj hvals).2).2
  dsimp only [execInstPure]
  have hnil : ∀ (ea : BitVec 64) (c : Bool),
      [] ≠ (if c = true then [Effect.memRead ea sz.bytes, Effect.memWrite ea sz.bytes]
        else [Effect.memRead ea sz.bytes]) := by
    intro ea c h; cases c <;> simp at h
  cases hsp₁ : checkRegSPAligned s₁ rn <;> cases hsp₂ : checkRegSPAligned s₂ rn <;>
    simp only [hsp₁, hsp₂, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbase hmw ⊢
  · exact outAgree_setStatus_exc _ _ hrefl
  · cases hal₂ : sz.isAligned (s₂.readReg64 rn) <;>
      simp only [hal₂, Bool.not_false, Bool.not_true, Bool.false_eq_true, Bool.false_and,
        Bool.true_and, ↓reduceIte] at hbase ⊢
    · exact outAgree_setStatus_exc _ _ hrefl
    · cases hcrw₂ : (s₂.mem.canRead (s₂.readReg64 rn) sz.bytes && s₂.mem.canWrite (s₂.readReg64 rn) sz.bytes) <;>
        simp only [hcrw₂, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbase ⊢
      · exact outAgree_setStatus_exc _ _ hrefl
      · exact absurd hbase (hnil _ _)
  · cases hal₁ : sz.isAligned (s₁.readReg64 rn) <;>
      simp only [hal₁, Bool.not_false, Bool.not_true, Bool.false_eq_true, Bool.false_and,
        Bool.true_and, ↓reduceIte] at hbase ⊢
    · exact outAgree_setStatus_exc _ _ hrefl
    · cases hcrw₁ : (s₁.mem.canRead (s₁.readReg64 rn) sz.bytes && s₁.mem.canWrite (s₁.readReg64 rn) sz.bytes) <;>
        simp only [hcrw₁, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbase ⊢
      · exact outAgree_setStatus_exc _ _ hrefl
      · exact absurd hbase.symm (hnil _ _)
  · cases hal₁ : sz.isAligned (s₁.readReg64 rn) <;> cases hal₂ : sz.isAligned (s₂.readReg64 rn) <;>
      simp only [hal₁, hal₂, Bool.not_false, Bool.not_true, Bool.false_eq_true, Bool.false_and,
        Bool.true_and, ↓reduceIte] at hbase hmw ⊢
    · exact outAgree_setStatus_exc _ _ hrefl
    · cases hcrw₂ : (s₂.mem.canRead (s₂.readReg64 rn) sz.bytes && s₂.mem.canWrite (s₂.readReg64 rn) sz.bytes) <;>
        simp only [hcrw₂, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbase ⊢
      · exact outAgree_setStatus_exc _ _ hrefl
      · exact absurd hbase (hnil _ _)
    · cases hcrw₁ : (s₁.mem.canRead (s₁.readReg64 rn) sz.bytes && s₁.mem.canWrite (s₁.readReg64 rn) sz.bytes) <;>
        simp only [hcrw₁, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbase ⊢
      · exact outAgree_setStatus_exc _ _ hrefl
      · exact absurd hbase.symm (hnil _ _)
    · cases hcrw₁ : (s₁.mem.canRead (s₁.readReg64 rn) sz.bytes && s₁.mem.canWrite (s₁.readReg64 rn) sz.bytes) <;>
        cases hcrw₂ : (s₂.mem.canRead (s₂.readReg64 rn) sz.bytes && s₂.mem.canWrite (s₂.readReg64 rn) sz.bytes) <;>
        simp only [hcrw₁, hcrw₂, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbase hmw ⊢
      · exact outAgree_setStatus_exc _ _ hrefl
      · exact absurd hbase (hnil _ _)
      · exact absurd hbase.symm (hnil _ _)
      · have hmemEq₁ := cas_mem_eq sz acq rel rs rn rt s₁ hsp₁ hal₁ hcrw₁
        have hmemEq₂ := cas_mem_eq sz acq rel rs rn rt s₂ hsp₂ hal₂ hcrw₂
        cases sz <;> (
          dsimp only [MemWidth.bytes] at hbase hmw hmemEq₁ hmemEq₂ ⊢
          cases hc₁ : (s₁.mem.readSized _ false (s₁.readReg64 rn) == _) <;>
            cases hc₂ : (s₂.mem.readSized _ false (s₂.readReg64 rn) == _) <;>
            simp only [hc₁, hc₂, Bool.false_eq_true, ↓reduceIte] at hbase hmw ⊢
          · have hea : s₁.readReg64 rn = s₂.readReg64 rn := by
              have := (List.cons.inj hbase).1; injection this
            rw [← hea] at hmw
            have hspanR := (memDataWords_elim hmw).1 _ _ (List.Mem.head _)
            exact outAgree_advancePC (outAgree_writeReg hrefl
              (by rw [← hea]; exact readSized_eq_of_span _ false hspanR))
          · simp at hbase
          · simp at hbase
          · have hea : s₁.readReg64 rn = s₂.readReg64 rn := by
              have := (List.cons.inj hbase).1; injection this
            rw [← hea] at hmw
            have hspanR := (memDataWords_elim hmw).1 _ _ (List.Mem.head _)
            have hspanW := (memDataWords_elim hmw).2 _ _ (List.Mem.tail _ (List.Mem.head _))
            have hmem₁ := hmemEq₁ hc₁
            have hmem₂ := hmemEq₂ hc₂
            rw [hmem₁, hmem₂] at hspanW
            have hm := mem_agree_of_write_span s₁.mem s₂.mem hspanW
              (fun a hn => writeSized_read8_outside _ _ _ _ _ hn)
              (fun a hn => writeSized_read8_outside _ _ _ _ _ (by rw [← hea]; exact hn))
            exact outAgree_advancePC (outAgree_writeReg (outAgree_setMem hrefl hm)
              (by rw [← hea]; exact readSized_eq_of_span _ false hspanR)))

private theorem casp_mem_eq (sz : MemWidth) (acq rel : Bool) (rs rs2 rn rt rt2 : Reg) (s : State)
    (hsp : checkRegSPAligned s rn = true)
    (hal : ((s.readReg64 rn &&& (BitVec.ofNat 64 sz.bytes + BitVec.ofNat 64 sz.bytes - 1#64)) == 0#64) = true)
    (hcrw : (s.mem.canRead (s.readReg64 rn) (2 * sz.bytes) && s.mem.canWrite (s.readReg64 rn) (2 * sz.bytes)) = true)
    (hc : ((s.mem.readSized sz false (s.readReg64 rn) ==
              s.readReg (match sz with | .X64 => .W64 | _ => .W32) rs) &&
           (s.mem.readSized sz false (s.readReg64 rn + BitVec.ofNat 64 sz.bytes) ==
              s.readReg (match sz with | .X64 => .W64 | _ => .W32) rs2)) = true) :
    (execInstPure (.casp sz acq rel rs rs2 rn rt rt2) s).mem =
      (s.mem.writeSized sz (s.readReg64 rn) (s.readReg64 rt)).writeSized sz
        (s.readReg64 rn + BitVec.ofNat 64 sz.bytes) (s.readReg64 rt2) := by
  cases sz <;> (
    dsimp only [execInstPure, bne] at hc ⊢
    simp only [hsp, hal, hcrw, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [hc]; rfl)

private theorem nonDit_casp {s₁ s₂ : State}
    (sz : MemWidth) (acq rel : Bool) (rs rs2 rn rt rt2 : Reg)
    (hrefl : NonDitOutAgree s₁ s₂ s₁ s₂)
    (hbase : instEffectsBase s₁ (execInstPure (.casp sz acq rel rs rs2 rn rt rt2) s₁)
               (.casp sz acq rel rs rs2 rn rt rt2) =
             instEffectsBase s₂ (execInstPure (.casp sz acq rel rs rs2 rn rt rt2) s₂)
               (.casp sz acq rel rs rs2 rn rt rt2))
    (hvals : nonDitDataVals s₁ (execInstPure (.casp sz acq rel rs rs2 rn rt rt2) s₁)
               (.casp sz acq rel rs rs2 rn rt rt2)
               (instEffectsBase s₁ (execInstPure (.casp sz acq rel rs rs2 rn rt rt2) s₁)
                 (.casp sz acq rel rs rs2 rn rt rt2)) =
             nonDitDataVals s₂ (execInstPure (.casp sz acq rel rs rs2 rn rt rt2) s₂)
               (.casp sz acq rel rs rs2 rn rt rt2)
               (instEffectsBase s₂ (execInstPure (.casp sz acq rel rs rs2 rn rt rt2) s₂)
                 (.casp sz acq rel rs rs2 rn rt rt2))) :
    NonDitOutAgree s₁ s₂
      (execInstPure (.casp sz acq rel rs rs2 rn rt rt2) s₁)
      (execInstPure (.casp sz acq rel rs rs2 rn rt rt2) s₂) := by
  dsimp only [instEffectsBase] at hbase hvals
  dsimp only [nonDitDataVals] at hvals
  have hmw := (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj hvals).2).2).2).2
  dsimp only [execInstPure]
  let w : RegWidth := match sz with | .X64 => .W64 | _ => .W32
  let step : BitVec 64 := BitVec.ofNat 64 sz.bytes
  have hnil : ∀ (ea : BitVec 64) (c : Bool),
      [] ≠ (if c = true then
        [Effect.memRead ea sz.bytes, Effect.memRead (ea + step) sz.bytes] ++
          [Effect.memWrite ea sz.bytes, Effect.memWrite (ea + step) sz.bytes]
        else [Effect.memRead ea sz.bytes, Effect.memRead (ea + step) sz.bytes]) := by
    intro ea c h; cases c <;> simp at h
  cases hsp₁ : checkRegSPAligned s₁ rn <;> cases hsp₂ : checkRegSPAligned s₂ rn <;>
    simp only [hsp₁, hsp₂, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbase hmw ⊢
  · exact outAgree_setStatus_exc _ _ hrefl
  · cases hal₂ : ((s₂.readReg64 rn &&& (step + step - 1#64)) == 0#64) <;>
      simp only [step, bne, hal₂, Bool.not_false, Bool.not_true, Bool.false_eq_true,
        Bool.false_and, Bool.true_and, ↓reduceIte] at hbase ⊢
    · exact outAgree_setStatus_exc _ _ hrefl
    · cases hcrw₂ : (s₂.mem.canRead (s₂.readReg64 rn) (2 * sz.bytes) &&
          s₂.mem.canWrite (s₂.readReg64 rn) (2 * sz.bytes)) <;>
        simp only [hcrw₂, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbase ⊢
      · exact outAgree_setStatus_exc _ _ hrefl
      · exact absurd hbase (hnil _ _)
  · cases hal₁ : ((s₁.readReg64 rn &&& (step + step - 1#64)) == 0#64) <;>
      simp only [step, bne, hal₁, Bool.not_false, Bool.not_true, Bool.false_eq_true,
        Bool.false_and, Bool.true_and, ↓reduceIte] at hbase ⊢
    · exact outAgree_setStatus_exc _ _ hrefl
    · cases hcrw₁ : (s₁.mem.canRead (s₁.readReg64 rn) (2 * sz.bytes) &&
          s₁.mem.canWrite (s₁.readReg64 rn) (2 * sz.bytes)) <;>
        simp only [hcrw₁, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbase ⊢
      · exact outAgree_setStatus_exc _ _ hrefl
      · exact absurd hbase.symm (hnil _ _)
  · cases hal₁ : ((s₁.readReg64 rn &&& (step + step - 1#64)) == 0#64) <;>
      cases hal₂ : ((s₂.readReg64 rn &&& (step + step - 1#64)) == 0#64) <;>
      simp only [step, bne, hal₁, hal₂, Bool.not_false, Bool.not_true, Bool.false_eq_true,
        Bool.false_and, Bool.true_and, ↓reduceIte] at hbase hmw ⊢
    · exact outAgree_setStatus_exc _ _ hrefl
    · cases hcrw₂ : (s₂.mem.canRead (s₂.readReg64 rn) (2 * sz.bytes) &&
          s₂.mem.canWrite (s₂.readReg64 rn) (2 * sz.bytes)) <;>
        simp only [hcrw₂, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbase ⊢
      · exact outAgree_setStatus_exc _ _ hrefl
      · exact absurd hbase (hnil _ _)
    · cases hcrw₁ : (s₁.mem.canRead (s₁.readReg64 rn) (2 * sz.bytes) &&
          s₁.mem.canWrite (s₁.readReg64 rn) (2 * sz.bytes)) <;>
        simp only [hcrw₁, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbase ⊢
      · exact outAgree_setStatus_exc _ _ hrefl
      · exact absurd hbase.symm (hnil _ _)
    · cases hcrw₁ : (s₁.mem.canRead (s₁.readReg64 rn) (2 * sz.bytes) &&
          s₁.mem.canWrite (s₁.readReg64 rn) (2 * sz.bytes)) <;>
        cases hcrw₂ : (s₂.mem.canRead (s₂.readReg64 rn) (2 * sz.bytes) &&
          s₂.mem.canWrite (s₂.readReg64 rn) (2 * sz.bytes)) <;>
        simp only [hcrw₁, hcrw₂, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbase hmw ⊢
      · exact outAgree_setStatus_exc _ _ hrefl
      · exact absurd hbase (hnil _ _)
      · exact absurd hbase.symm (hnil _ _)
      · have hmemEq₁ := casp_mem_eq sz acq rel rs rs2 rn rt rt2 s₁ hsp₁ hal₁ hcrw₁
        have hmemEq₂ := casp_mem_eq sz acq rel rs rs2 rn rt rt2 s₂ hsp₂ hal₂ hcrw₂
        cases sz <;> (
          dsimp only [w, step] at hbase hmw hmemEq₁ hmemEq₂ ⊢
          cases hc₁ : ((s₁.mem.readSized _ false (s₁.readReg64 rn) == _) &&
                       (s₁.mem.readSized _ false (s₁.readReg64 rn + _) == _)) <;>
            cases hc₂ : ((s₂.mem.readSized _ false (s₂.readReg64 rn) == _) &&
                         (s₂.mem.readSized _ false (s₂.readReg64 rn + _) == _)) <;>
            simp only [hc₁, hc₂, Bool.false_eq_true, ↓reduceIte] at hbase hmw ⊢
          · have hea : s₁.readReg64 rn = s₂.readReg64 rn := by
              have := (List.cons.inj hbase).1; injection this
            rw [← hea] at hmw
            have hR1 := (memDataWords_elim hmw).1 _ _ (List.Mem.head _)
            have hR2 := (memDataWords_elim hmw).1 _ _ (List.Mem.tail _ (List.Mem.head _))
            exact outAgree_advancePC (outAgree_writeReg
              (outAgree_writeReg hrefl (by rw [← hea]; exact readSized_eq_of_span _ false hR1))
              (by rw [← hea]; exact readSized_eq_of_span _ false hR2))
          · simp at hbase
          · simp at hbase
          · have hea : s₁.readReg64 rn = s₂.readReg64 rn := by
              have := (List.cons.inj hbase).1; injection this
            rw [← hea] at hmw
            have hR1 := (memDataWords_elim hmw).1 _ _ (List.Mem.head _)
            have hR2 := (memDataWords_elim hmw).1 _ _ (List.Mem.tail _ (List.Mem.head _))
            have hW1 := (memDataWords_elim hmw).2 _ _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
            have hW2 := (memDataWords_elim hmw).2 _ _
              (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
            have hmem₁ := hmemEq₁ hc₁
            have hmem₂ := hmemEq₂ hc₂
            rw [hmem₁, hmem₂] at hW1 hW2
            have hm := mem_agree_of_write_span2 s₁.mem s₂.mem hW1 hW2
              (fun a hn1 hn2 => by
                rw [writeSized_read8_outside _ _ _ _ _ hn2, writeSized_read8_outside _ _ _ _ _ hn1])
              (fun a hn1 hn2 => by
                rw [writeSized_read8_outside _ _ _ _ _ (by rw [← hea]; exact hn2),
                    writeSized_read8_outside _ _ _ _ _ (by rw [← hea]; exact hn1)])
            exact outAgree_advancePC (outAgree_writeReg (outAgree_writeReg
              (outAgree_setMem hrefl hm)
              (by rw [← hea]; exact readSized_eq_of_span _ false hR1))
              (by rw [← hea]; exact readSized_eq_of_span _ false hR2)))

private theorem nonDit_atomicRmw {s₁ s₂ : State}
    (op : AtomicOp) (sz : MemWidth) (acq rel : Bool) (rs rn rt : Reg)
    (hrefl : NonDitOutAgree s₁ s₂ s₁ s₂)
    (hbase : instEffectsBase s₁ (execInstPure (.atomicRmw op sz acq rel rs rn rt) s₁)
               (.atomicRmw op sz acq rel rs rn rt) =
             instEffectsBase s₂ (execInstPure (.atomicRmw op sz acq rel rs rn rt) s₂)
               (.atomicRmw op sz acq rel rs rn rt))
    (hvals : nonDitDataVals s₁ (execInstPure (.atomicRmw op sz acq rel rs rn rt) s₁)
               (.atomicRmw op sz acq rel rs rn rt)
               (instEffectsBase s₁ (execInstPure (.atomicRmw op sz acq rel rs rn rt) s₁)
                 (.atomicRmw op sz acq rel rs rn rt)) =
             nonDitDataVals s₂ (execInstPure (.atomicRmw op sz acq rel rs rn rt) s₂)
               (.atomicRmw op sz acq rel rs rn rt)
               (instEffectsBase s₂ (execInstPure (.atomicRmw op sz acq rel rs rn rt) s₂)
                 (.atomicRmw op sz acq rel rs rn rt))) :
    NonDitOutAgree s₁ s₂
      (execInstPure (.atomicRmw op sz acq rel rs rn rt) s₁)
      (execInstPure (.atomicRmw op sz acq rel rs rn rt) s₂) := by
  dsimp only [instEffectsBase] at hbase hvals
  dsimp only [nonDitDataVals] at hvals
  have hmw := (List.cons.inj hvals).2
  dsimp only [execInstPure]
  cases hsp₁ : checkRegSPAligned s₁ rn <;> cases hsp₂ : checkRegSPAligned s₂ rn <;>
    simp only [hsp₁, hsp₂, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbase hmw ⊢
  · exact outAgree_setStatus_exc _ _ hrefl
  · cases hal₂ : sz.isAligned (s₂.readReg64 rn) <;>
      simp only [hal₂, Bool.not_false, Bool.not_true, Bool.false_eq_true, Bool.false_and,
        Bool.true_and, ↓reduceIte] at hbase ⊢
    · exact outAgree_setStatus_exc _ _ hrefl
    · cases hcrw₂ : (s₂.mem.canRead (s₂.readReg64 rn) sz.bytes && s₂.mem.canWrite (s₂.readReg64 rn) sz.bytes) <;>
        simp only [hcrw₂, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbase ⊢
      · exact outAgree_setStatus_exc _ _ hrefl
      · cases hbase
  · cases hal₁ : sz.isAligned (s₁.readReg64 rn) <;>
      simp only [hal₁, Bool.not_false, Bool.not_true, Bool.false_eq_true, Bool.false_and,
        Bool.true_and, ↓reduceIte] at hbase ⊢
    · exact outAgree_setStatus_exc _ _ hrefl
    · cases hcrw₁ : (s₁.mem.canRead (s₁.readReg64 rn) sz.bytes && s₁.mem.canWrite (s₁.readReg64 rn) sz.bytes) <;>
        simp only [hcrw₁, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbase ⊢
      · exact outAgree_setStatus_exc _ _ hrefl
      · cases hbase
  · cases hal₁ : sz.isAligned (s₁.readReg64 rn) <;> cases hal₂ : sz.isAligned (s₂.readReg64 rn) <;>
      simp only [hal₁, hal₂, Bool.not_false, Bool.not_true, Bool.false_eq_true, Bool.false_and,
        Bool.true_and, ↓reduceIte] at hbase hmw ⊢
    · exact outAgree_setStatus_exc _ _ hrefl
    · cases hcrw₂ : (s₂.mem.canRead (s₂.readReg64 rn) sz.bytes && s₂.mem.canWrite (s₂.readReg64 rn) sz.bytes) <;>
        simp only [hcrw₂, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbase ⊢
      · exact outAgree_setStatus_exc _ _ hrefl
      · cases hbase
    · cases hcrw₁ : (s₁.mem.canRead (s₁.readReg64 rn) sz.bytes && s₁.mem.canWrite (s₁.readReg64 rn) sz.bytes) <;>
        simp only [hcrw₁, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbase ⊢
      · exact outAgree_setStatus_exc _ _ hrefl
      · cases hbase
    · cases hcrw₁ : (s₁.mem.canRead (s₁.readReg64 rn) sz.bytes && s₁.mem.canWrite (s₁.readReg64 rn) sz.bytes) <;>
        cases hcrw₂ : (s₂.mem.canRead (s₂.readReg64 rn) sz.bytes && s₂.mem.canWrite (s₂.readReg64 rn) sz.bytes) <;>
        simp only [hcrw₁, hcrw₂, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbase hmw ⊢
      · exact outAgree_setStatus_exc _ _ hrefl
      · cases hbase
      · cases hbase
      · have hea : s₁.readReg64 rn = s₂.readReg64 rn := by
          have := (List.cons.inj hbase).1; injection this
        rw [← hea] at hmw
        have hR := (memDataWords_elim hmw).1 _ _ (List.Mem.head _)
        have hW := (memDataWords_elim hmw).2 _ _ (List.Mem.tail _ (List.Mem.head _))
        have hold : s₁.mem.readSized sz false (s₁.readReg64 rn) =
            s₂.mem.readSized sz false (s₂.readReg64 rn) := by
          rw [← hea]; exact readSized_eq_of_span sz false hR
        have hmem₁ : (execInstPure (.atomicRmw op sz acq rel rs rn rt) s₁).mem =
            s₁.mem.writeSized sz (s₁.readReg64 rn)
              (evalAtomicOp op sz (s₁.mem.readSized sz false (s₁.readReg64 rn)) (s₁.readReg64 rs)) := by
          simp [execInstPure, hsp₁, hal₁, hcrw₁, CpuState.advancePC,
            CpuState.writeReg, CpuState.writeReg64, CpuState.setMem]
        have hmem₂ : (execInstPure (.atomicRmw op sz acq rel rs rn rt) s₂).mem =
            s₂.mem.writeSized sz (s₂.readReg64 rn)
              (evalAtomicOp op sz (s₂.mem.readSized sz false (s₂.readReg64 rn)) (s₂.readReg64 rs)) := by
          simp [execInstPure, hsp₂, hal₂, hcrw₂, CpuState.advancePC,
            CpuState.writeReg, CpuState.writeReg64, CpuState.setMem]
        rw [hmem₁, hmem₂] at hW
        have hm := mem_agree_of_write_span s₁.mem s₂.mem hW
          (fun a hn => writeSized_read8_outside _ _ _ _ _ hn)
          (fun a hn => writeSized_read8_outside _ _ _ _ _ (by rw [← hea]; exact hn))
        exact outAgree_advancePC (outAgree_writeReg (outAgree_setMem hrefl hm) hold)

private theorem nonDit_ldapurStlur {s₁ s₂ : State}
    (sz : MemWidth) (opc : BitVec 2) (rn rt : Reg) (offset : BitVec 64)
    (hrefl : NonDitOutAgree s₁ s₂ s₁ s₂)
    (hbase : instEffectsBase s₁ (execInstPure (.ldapurStlur sz opc rn rt offset) s₁)
               (.ldapurStlur sz opc rn rt offset) =
             instEffectsBase s₂ (execInstPure (.ldapurStlur sz opc rn rt offset) s₂)
               (.ldapurStlur sz opc rn rt offset))
    (hvals : nonDitDataVals s₁ (execInstPure (.ldapurStlur sz opc rn rt offset) s₁)
               (.ldapurStlur sz opc rn rt offset)
               (instEffectsBase s₁ (execInstPure (.ldapurStlur sz opc rn rt offset) s₁)
                 (.ldapurStlur sz opc rn rt offset)) =
             nonDitDataVals s₂ (execInstPure (.ldapurStlur sz opc rn rt offset) s₂)
               (.ldapurStlur sz opc rn rt offset)
               (instEffectsBase s₂ (execInstPure (.ldapurStlur sz opc rn rt offset) s₂)
                 (.ldapurStlur sz opc rn rt offset))) :
    NonDitOutAgree s₁ s₂
      (execInstPure (.ldapurStlur sz opc rn rt offset) s₁)
      (execInstPure (.ldapurStlur sz opc rn rt offset) s₂) := by
  dsimp only [instEffectsBase] at hbase hvals
  dsimp only [nonDitDataVals] at hvals
  dsimp only [execInstPure]
  cases hsp₁ : checkRegSPAligned s₁ rn <;> cases hsp₂ : checkRegSPAligned s₂ rn <;>
    simp only [hsp₁, hsp₂, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbase hvals ⊢
  · exact outAgree_setStatus_exc _ _ hrefl
  · cases hal₂ : sz.isAligned (s₂.readReg64 rn + offset) <;>
      simp only [hal₂, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbase ⊢
    · exact outAgree_setStatus_exc _ _ hrefl
    · cases hopc : (opc == 0#2) <;> simp only [hopc, Bool.false_eq_true, ↓reduceIte] at hbase ⊢
      · cases hcr₂ : s₂.mem.canRead (s₂.readReg64 rn + offset) sz.bytes <;>
          simp only [hcr₂, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbase ⊢
        · exact outAgree_setStatus_exc _ _ hrefl
        · cases hbase
      · cases hcw₂ : s₂.mem.canWrite (s₂.readReg64 rn + offset) sz.bytes <;>
          simp only [hcw₂, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbase ⊢
        · exact outAgree_setStatus_exc _ _ hrefl
        · cases hbase
  · cases hal₁ : sz.isAligned (s₁.readReg64 rn + offset) <;>
      simp only [hal₁, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbase ⊢
    · exact outAgree_setStatus_exc _ _ hrefl
    · cases hopc : (opc == 0#2) <;> simp only [hopc, Bool.false_eq_true, ↓reduceIte] at hbase ⊢
      · cases hcr₁ : s₁.mem.canRead (s₁.readReg64 rn + offset) sz.bytes <;>
          simp only [hcr₁, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbase ⊢
        · exact outAgree_setStatus_exc _ _ hrefl
        · cases hbase
      · cases hcw₁ : s₁.mem.canWrite (s₁.readReg64 rn + offset) sz.bytes <;>
          simp only [hcw₁, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbase ⊢
        · exact outAgree_setStatus_exc _ _ hrefl
        · cases hbase
  · cases hal₁ : sz.isAligned (s₁.readReg64 rn + offset) <;>
      cases hal₂ : sz.isAligned (s₂.readReg64 rn + offset) <;>
      simp only [hal₁, hal₂, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbase hvals ⊢
    · exact outAgree_setStatus_exc _ _ hrefl
    · cases hopc : (opc == 0#2) <;> simp only [hopc, Bool.false_eq_true, ↓reduceIte] at hbase ⊢
      · cases hcr₂ : s₂.mem.canRead (s₂.readReg64 rn + offset) sz.bytes <;>
          simp only [hcr₂, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbase ⊢
        · exact outAgree_setStatus_exc _ _ hrefl
        · cases hbase
      · cases hcw₂ : s₂.mem.canWrite (s₂.readReg64 rn + offset) sz.bytes <;>
          simp only [hcw₂, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbase ⊢
        · exact outAgree_setStatus_exc _ _ hrefl
        · cases hbase
    · cases hopc : (opc == 0#2) <;> simp only [hopc, Bool.false_eq_true, ↓reduceIte] at hbase ⊢
      · cases hcr₁ : s₁.mem.canRead (s₁.readReg64 rn + offset) sz.bytes <;>
          simp only [hcr₁, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbase ⊢
        · exact outAgree_setStatus_exc _ _ hrefl
        · cases hbase
      · cases hcw₁ : s₁.mem.canWrite (s₁.readReg64 rn + offset) sz.bytes <;>
          simp only [hcw₁, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbase ⊢
        · exact outAgree_setStatus_exc _ _ hrefl
        · cases hbase
    · cases hopc : (opc == 0#2) <;> simp only [hopc, Bool.false_eq_true, ↓reduceIte] at hbase hvals ⊢
      · cases hcr₁ : s₁.mem.canRead (s₁.readReg64 rn + offset) sz.bytes <;>
          cases hcr₂ : s₂.mem.canRead (s₂.readReg64 rn + offset) sz.bytes <;>
          simp only [hcr₁, hcr₂, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbase hvals ⊢
        · exact outAgree_setStatus_exc _ _ hrefl
        · cases hbase
        · cases hbase
        · have hea : s₁.readReg64 rn + offset = s₂.readReg64 rn + offset := by
            have := (List.cons.inj hbase).1; injection this
          rw [← hea] at hvals
          have hspan := (memDataWords_elim hvals).1 _ _ (List.Mem.head _)
          have hvalF : s₁.mem.readSized sz false (s₁.readReg64 rn + offset) =
              s₂.mem.readSized sz false (s₂.readReg64 rn + offset) := by
            rw [← hea]; exact readSized_eq_of_span sz false hspan
          have hvalT : s₁.mem.readSized sz true (s₁.readReg64 rn + offset) =
              s₂.mem.readSized sz true (s₂.readReg64 rn + offset) := by
            rw [← hea]; exact readSized_eq_of_span sz true hspan
          split
          · exact outAgree_advancePC (outAgree_writeReg hrefl hvalF)
          · split
            · exact outAgree_advancePC (outAgree_writeReg hrefl hvalT)
            · exact outAgree_advancePC (outAgree_writeReg hrefl hvalT)
      · cases hcw₁ : s₁.mem.canWrite (s₁.readReg64 rn + offset) sz.bytes <;>
          cases hcw₂ : s₂.mem.canWrite (s₂.readReg64 rn + offset) sz.bytes <;>
          simp only [hcw₁, hcw₂, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbase hvals ⊢
        · exact outAgree_setStatus_exc _ _ hrefl
        · cases hbase
        · cases hbase
        · have hea : s₁.readReg64 rn + offset = s₂.readReg64 rn + offset := by
            have := (List.cons.inj hbase).1; injection this
          rw [← hea] at hvals
          have hspan := (memDataWords_elim hvals).2 _ _ (List.Mem.head _)
          have hmem₁ : (execInstPure (.ldapurStlur sz opc rn rt offset) s₁).mem =
              s₁.mem.writeSized sz (s₁.readReg64 rn + offset) (s₁.readReg64 rt) := by
            simp [execInstPure, hsp₁, hal₁, hopc, hcw₁, CpuState.advancePC, CpuState.setMem]
          have hmem₂ : (execInstPure (.ldapurStlur sz opc rn rt offset) s₂).mem =
              s₂.mem.writeSized sz (s₂.readReg64 rn + offset) (s₂.readReg64 rt) := by
            simp [execInstPure, hsp₂, hal₂, hopc, hcw₂, CpuState.advancePC, CpuState.setMem]
          rw [hmem₁, hmem₂] at hspan
          have hm := mem_agree_of_write_span s₁.mem s₂.mem hspan
            (fun a hn => writeSized_read8_outside _ _ _ _ _ hn)
            (fun a hn => writeSized_read8_outside _ _ _ _ _ (by rw [← hea]; exact hn))
          exact outAgree_advancePC (outAgree_setMem hrefl hm)

/-! ### 4.4 SIMD/FP Loads & Stores -/

private theorem nonDit_ldrSimd {s₁ s₂ : State}
    (sz : SimdMemSize) (vt : VReg) (addr : AddrMode)
    (hrefl : NonDitOutAgree s₁ s₂ s₁ s₂)
    (hbase : instEffectsBase s₁ (execInstPure (.ldrSimd sz vt addr) s₁) (.ldrSimd sz vt addr) =
             instEffectsBase s₂ (execInstPure (.ldrSimd sz vt addr) s₂) (.ldrSimd sz vt addr))
    (hvals : nonDitDataVals s₁ (execInstPure (.ldrSimd sz vt addr) s₁) (.ldrSimd sz vt addr)
               (instEffectsBase s₁ (execInstPure (.ldrSimd sz vt addr) s₁) (.ldrSimd sz vt addr)) =
             nonDitDataVals s₂ (execInstPure (.ldrSimd sz vt addr) s₂) (.ldrSimd sz vt addr)
               (instEffectsBase s₂ (execInstPure (.ldrSimd sz vt addr) s₂) (.ldrSimd sz vt addr))) :
    NonDitOutAgree s₁ s₂
      (execInstPure (.ldrSimd sz vt addr) s₁)
      (execInstPure (.ldrSimd sz vt addr) s₂) := by
  dsimp only [instEffectsBase] at hbase hvals
  dsimp only [nonDitDataVals] at hvals
  dsimp only [execInstPure]
  cases hsp₁ : checkAddrSPAligned s₁ addr <;> cases hsp₂ : checkAddrSPAligned s₂ addr <;>
    simp only [hsp₁, hsp₂, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbase hvals ⊢
  · exact outAgree_setStatus_exc _ _ hrefl
  · cases hcr₂ : s₂.mem.canRead (evalAddrMode s₂ addr).1 sz.bytes <;>
      simp only [hcr₂, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbase ⊢
    · exact outAgree_setStatus_exc _ _ hrefl
    · cases hbase
  · cases hcr₁ : s₁.mem.canRead (evalAddrMode s₁ addr).1 sz.bytes <;>
      simp only [hcr₁, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbase ⊢
    · exact outAgree_setStatus_exc _ _ hrefl
    · cases hbase
  · cases hcr₁ : s₁.mem.canRead (evalAddrMode s₁ addr).1 sz.bytes <;>
      cases hcr₂ : s₂.mem.canRead (evalAddrMode s₂ addr).1 sz.bytes <;>
      simp only [hcr₁, hcr₂, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbase hvals ⊢
    · exact outAgree_setStatus_exc _ _ hrefl
    · cases hbase
    · cases hbase
    · have hea : (evalAddrMode s₁ addr).1 = (evalAddrMode s₂ addr).1 := by
        have := (List.cons.inj hbase).1; injection this
      have hwb := evalAddrMode_wb_eq hea
      have hmw := (List.append_inj hvals (addrModeDataVals_length_eq s₁ s₂ addr)).2
      rw [← hea] at hmw
      have hspan := (memDataWords_elim hmw).1 _ _ (List.Mem.head _)
      have hval : s₁.mem.readSimdSized sz (evalAddrMode s₁ addr).1 =
          s₂.mem.readSimdSized sz (evalAddrMode s₂ addr).1 := by
        rw [← hea]; exact readSimdSized_eq_of_span sz hspan
      rw [← hwb]
      exact outAgree_advancePC (outAgree_writeVReg128 (outAgree_optWb hrefl) hval)

private theorem nonDit_strSimd {s₁ s₂ : State}
    (sz : SimdMemSize) (vt : VReg) (addr : AddrMode)
    (hrefl : NonDitOutAgree s₁ s₂ s₁ s₂)
    (hbase : instEffectsBase s₁ (execInstPure (.strSimd sz vt addr) s₁) (.strSimd sz vt addr) =
             instEffectsBase s₂ (execInstPure (.strSimd sz vt addr) s₂) (.strSimd sz vt addr))
    (hvals : nonDitDataVals s₁ (execInstPure (.strSimd sz vt addr) s₁) (.strSimd sz vt addr)
               (instEffectsBase s₁ (execInstPure (.strSimd sz vt addr) s₁) (.strSimd sz vt addr)) =
             nonDitDataVals s₂ (execInstPure (.strSimd sz vt addr) s₂) (.strSimd sz vt addr)
               (instEffectsBase s₂ (execInstPure (.strSimd sz vt addr) s₂) (.strSimd sz vt addr))) :
    NonDitOutAgree s₁ s₂
      (execInstPure (.strSimd sz vt addr) s₁)
      (execInstPure (.strSimd sz vt addr) s₂) := by
  dsimp only [instEffectsBase] at hbase hvals
  dsimp only [nonDitDataVals] at hvals
  dsimp only [execInstPure]
  cases hsp₁ : checkAddrSPAligned s₁ addr <;> cases hsp₂ : checkAddrSPAligned s₂ addr <;>
    simp only [hsp₁, hsp₂, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbase hvals ⊢
  · exact outAgree_setStatus_exc _ _ hrefl
  · cases hcw₂ : s₂.mem.canWrite (evalAddrMode s₂ addr).1 sz.bytes <;>
      simp only [hcw₂, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbase ⊢
    · exact outAgree_setStatus_exc _ _ hrefl
    · cases hbase
  · cases hcw₁ : s₁.mem.canWrite (evalAddrMode s₁ addr).1 sz.bytes <;>
      simp only [hcw₁, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbase ⊢
    · exact outAgree_setStatus_exc _ _ hrefl
    · cases hbase
  · cases hcw₁ : s₁.mem.canWrite (evalAddrMode s₁ addr).1 sz.bytes <;>
      cases hcw₂ : s₂.mem.canWrite (evalAddrMode s₂ addr).1 sz.bytes <;>
      simp only [hcw₁, hcw₂, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbase hvals ⊢
    · exact outAgree_setStatus_exc _ _ hrefl
    · cases hbase
    · cases hbase
    · have hea : (evalAddrMode s₁ addr).1 = (evalAddrMode s₂ addr).1 := by
        have := (List.cons.inj hbase).1; injection this
      have hwb := evalAddrMode_wb_eq hea
      have hmw := (List.append_inj hvals (addrModeDataVals_length_eq s₁ s₂ addr)).2
      rw [← hea] at hmw
      have hspan := (memDataWords_elim hmw).2 _ _ (List.Mem.head _)
      have hmem₁ : (execInstPure (.strSimd sz vt addr) s₁).mem =
          s₁.mem.writeSimdSized sz (evalAddrMode s₁ addr).1 (s₁.readVReg128 vt) := by
        simp only [execInstPure, hsp₁, hcw₁, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        cases (evalAddrMode s₁ addr).2 <;> rfl
      have hmem₂ : (execInstPure (.strSimd sz vt addr) s₂).mem =
          s₂.mem.writeSimdSized sz (evalAddrMode s₂ addr).1 (s₂.readVReg128 vt) := by
        simp only [execInstPure, hsp₂, hcw₂, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        cases (evalAddrMode s₂ addr).2 <;> rfl
      rw [hmem₁, hmem₂] at hspan
      have hm := mem_agree_of_write_span s₁.mem s₂.mem hspan
        (fun a hn => writeSimdSized_read8_outside _ _ _ _ _ hn)
        (fun a hn => writeSimdSized_read8_outside _ _ _ _ _ (by rw [← hea]; exact hn))
      rw [← hwb]
      exact outAgree_advancePC (outAgree_optWb (outAgree_setMem hrefl hm))

private theorem nonDit_ldpSimd {s₁ s₂ : State}
    (sz : SimdMemSize) (vt1 vt2 : VReg) (addr : AddrMode)
    (hrefl : NonDitOutAgree s₁ s₂ s₁ s₂)
    (hbase : instEffectsBase s₁ (execInstPure (.ldpSimd sz vt1 vt2 addr) s₁) (.ldpSimd sz vt1 vt2 addr) =
             instEffectsBase s₂ (execInstPure (.ldpSimd sz vt1 vt2 addr) s₂) (.ldpSimd sz vt1 vt2 addr))
    (hvals : nonDitDataVals s₁ (execInstPure (.ldpSimd sz vt1 vt2 addr) s₁) (.ldpSimd sz vt1 vt2 addr)
               (instEffectsBase s₁ (execInstPure (.ldpSimd sz vt1 vt2 addr) s₁) (.ldpSimd sz vt1 vt2 addr)) =
             nonDitDataVals s₂ (execInstPure (.ldpSimd sz vt1 vt2 addr) s₂) (.ldpSimd sz vt1 vt2 addr)
               (instEffectsBase s₂ (execInstPure (.ldpSimd sz vt1 vt2 addr) s₂) (.ldpSimd sz vt1 vt2 addr))) :
    NonDitOutAgree s₁ s₂
      (execInstPure (.ldpSimd sz vt1 vt2 addr) s₁)
      (execInstPure (.ldpSimd sz vt1 vt2 addr) s₂) := by
  cases sz <;> (
    dsimp only [instEffectsBase, SimdMemSize.bytes] at hbase hvals
    dsimp only [nonDitDataVals] at hvals
    dsimp only [execInstPure, SimdMemSize.bytes]
    cases hsp₁ : checkAddrSPAligned s₁ addr <;> cases hsp₂ : checkAddrSPAligned s₂ addr <;>
      simp only [hsp₁, hsp₂, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbase hvals ⊢
    · exact outAgree_setStatus_exc _ _ hrefl
    · cases hcr₂ : (s₂.mem.canRead (evalAddrMode s₂ addr).1 _ &&
          s₂.mem.canRead ((evalAddrMode s₂ addr).1 + _) _) <;>
        simp only [hcr₂, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbase ⊢
      · exact outAgree_setStatus_exc _ _ hrefl
      · cases hbase
    · cases hcr₁ : (s₁.mem.canRead (evalAddrMode s₁ addr).1 _ &&
          s₁.mem.canRead ((evalAddrMode s₁ addr).1 + _) _) <;>
        simp only [hcr₁, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbase ⊢
      · exact outAgree_setStatus_exc _ _ hrefl
      · cases hbase
    · cases hcr₁ : (s₁.mem.canRead (evalAddrMode s₁ addr).1 _ &&
          s₁.mem.canRead ((evalAddrMode s₁ addr).1 + _) _) <;>
        cases hcr₂ : (s₂.mem.canRead (evalAddrMode s₂ addr).1 _ &&
          s₂.mem.canRead ((evalAddrMode s₂ addr).1 + _) _) <;>
        simp only [hcr₁, hcr₂, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbase hvals ⊢
      · exact outAgree_setStatus_exc _ _ hrefl
      · cases hbase
      · cases hbase
      · have hea : (evalAddrMode s₁ addr).1 = (evalAddrMode s₂ addr).1 := by
          have := (List.cons.inj hbase).1; injection this
        have hwb := evalAddrMode_wb_eq hea
        have hmw := (List.append_inj hvals (addrModeDataVals_length_eq s₁ s₂ addr)).2
        rw [← hea] at hmw
        have hspan1 := (memDataWords_elim hmw).1 _ _ (List.Mem.head _)
        have hspan2 := (memDataWords_elim hmw).1 _ _ (List.Mem.tail _ (List.Mem.head _))
        rw [← hwb]
        exact outAgree_advancePC
          (outAgree_writeVReg128
            (outAgree_writeVReg128 (outAgree_optWb hrefl)
              (by rw [← hea]; exact readSimdSized_eq_of_span _ hspan1))
            (by rw [← hea]; exact readSimdSized_eq_of_span _ hspan2)))

private theorem stpSimd_mem_eq (sz : SimdMemSize) (vt1 vt2 : VReg) (addr : AddrMode) (s : State)
    (hsp : checkAddrSPAligned s addr = true)
    (hcw : (s.mem.canWrite (evalAddrMode s addr).1 sz.bytes &&
            s.mem.canWrite ((evalAddrMode s addr).1 + BitVec.ofNat 64 sz.bytes) sz.bytes) = true) :
    (execInstPure (.stpSimd sz vt1 vt2 addr) s).mem =
      (s.mem.writeSimdSized sz (evalAddrMode s addr).1 (s.readVReg128 vt1)).writeSimdSized
        sz ((evalAddrMode s addr).1 + BitVec.ofNat 64 sz.bytes) (s.readVReg128 vt2) := by
  cases sz <;> (
    dsimp only [execInstPure, SimdMemSize.bytes] at hcw ⊢
    simp only [hsp, hcw, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases (evalAddrMode s addr).2 <;> rfl)

private theorem nonDit_stpSimd {s₁ s₂ : State}
    (sz : SimdMemSize) (vt1 vt2 : VReg) (addr : AddrMode)
    (hrefl : NonDitOutAgree s₁ s₂ s₁ s₂)
    (hbase : instEffectsBase s₁ (execInstPure (.stpSimd sz vt1 vt2 addr) s₁) (.stpSimd sz vt1 vt2 addr) =
             instEffectsBase s₂ (execInstPure (.stpSimd sz vt1 vt2 addr) s₂) (.stpSimd sz vt1 vt2 addr))
    (hvals : nonDitDataVals s₁ (execInstPure (.stpSimd sz vt1 vt2 addr) s₁) (.stpSimd sz vt1 vt2 addr)
               (instEffectsBase s₁ (execInstPure (.stpSimd sz vt1 vt2 addr) s₁) (.stpSimd sz vt1 vt2 addr)) =
             nonDitDataVals s₂ (execInstPure (.stpSimd sz vt1 vt2 addr) s₂) (.stpSimd sz vt1 vt2 addr)
               (instEffectsBase s₂ (execInstPure (.stpSimd sz vt1 vt2 addr) s₂) (.stpSimd sz vt1 vt2 addr))) :
    NonDitOutAgree s₁ s₂
      (execInstPure (.stpSimd sz vt1 vt2 addr) s₁)
      (execInstPure (.stpSimd sz vt1 vt2 addr) s₂) := by
  have hmemEq₁ := stpSimd_mem_eq sz vt1 vt2 addr s₁
  have hmemEq₂ := stpSimd_mem_eq sz vt1 vt2 addr s₂
  cases sz <;> (
    dsimp only [instEffectsBase, SimdMemSize.bytes] at hbase hvals hmemEq₁ hmemEq₂
    dsimp only [nonDitDataVals] at hvals
    dsimp only [execInstPure, SimdMemSize.bytes]
    cases hsp₁ : checkAddrSPAligned s₁ addr <;> cases hsp₂ : checkAddrSPAligned s₂ addr <;>
      simp only [hsp₁, hsp₂, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbase hvals ⊢
    · exact outAgree_setStatus_exc _ _ hrefl
    · cases hcw₂ : (s₂.mem.canWrite (evalAddrMode s₂ addr).1 _ &&
          s₂.mem.canWrite ((evalAddrMode s₂ addr).1 + _) _) <;>
        simp only [hcw₂, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbase ⊢
      · exact outAgree_setStatus_exc _ _ hrefl
      · cases hbase
    · cases hcw₁ : (s₁.mem.canWrite (evalAddrMode s₁ addr).1 _ &&
          s₁.mem.canWrite ((evalAddrMode s₁ addr).1 + _) _) <;>
        simp only [hcw₁, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbase ⊢
      · exact outAgree_setStatus_exc _ _ hrefl
      · cases hbase
    · cases hcw₁ : (s₁.mem.canWrite (evalAddrMode s₁ addr).1 _ &&
          s₁.mem.canWrite ((evalAddrMode s₁ addr).1 + _) _) <;>
        cases hcw₂ : (s₂.mem.canWrite (evalAddrMode s₂ addr).1 _ &&
          s₂.mem.canWrite ((evalAddrMode s₂ addr).1 + _) _) <;>
        simp only [hcw₁, hcw₂, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbase hvals ⊢
      · exact outAgree_setStatus_exc _ _ hrefl
      · cases hbase
      · cases hbase
      · have hea : (evalAddrMode s₁ addr).1 = (evalAddrMode s₂ addr).1 := by
          have := (List.cons.inj hbase).1; injection this
        have hwb := evalAddrMode_wb_eq hea
        have hmw := (List.append_inj hvals (addrModeDataVals_length_eq s₁ s₂ addr)).2
        rw [← hea] at hmw
        have hspan1 := (memDataWords_elim hmw).2 _ _ (List.Mem.head _)
        have hspan2 := (memDataWords_elim hmw).2 _ _ (List.Mem.tail _ (List.Mem.head _))
        have hmem₁ := hmemEq₁ hsp₁ hcw₁
        have hmem₂ := hmemEq₂ hsp₂ hcw₂
        rw [hmem₁, hmem₂] at hspan1 hspan2
        have hm := mem_agree_of_write_span2 s₁.mem s₂.mem hspan1 hspan2
          (fun a hn1 hn2 => by
            rw [writeSimdSized_read8_outside _ _ _ _ _ hn2, writeSimdSized_read8_outside _ _ _ _ _ hn1])
          (fun a hn1 hn2 => by
            rw [writeSimdSized_read8_outside _ _ _ _ _ (by rw [← hea]; exact hn2),
                writeSimdSized_read8_outside _ _ _ _ _ (by rw [← hea]; exact hn1)])
        rw [← hwb]
        exact outAgree_advancePC (outAgree_optWb (outAgree_setMem hrefl hm)))

private theorem nonDit_ldnpSimd {s₁ s₂ : State}
    (sz : SimdMemSize) (vt1 vt2 : VReg) (rn : Reg) (offset : BitVec 64)
    (hrefl : NonDitOutAgree s₁ s₂ s₁ s₂)
    (hbase : instEffectsBase s₁ (execInstPure (.ldnpSimd sz vt1 vt2 rn offset) s₁) (.ldnpSimd sz vt1 vt2 rn offset) =
             instEffectsBase s₂ (execInstPure (.ldnpSimd sz vt1 vt2 rn offset) s₂) (.ldnpSimd sz vt1 vt2 rn offset))
    (hvals : nonDitDataVals s₁ (execInstPure (.ldnpSimd sz vt1 vt2 rn offset) s₁) (.ldnpSimd sz vt1 vt2 rn offset)
               (instEffectsBase s₁ (execInstPure (.ldnpSimd sz vt1 vt2 rn offset) s₁) (.ldnpSimd sz vt1 vt2 rn offset)) =
             nonDitDataVals s₂ (execInstPure (.ldnpSimd sz vt1 vt2 rn offset) s₂) (.ldnpSimd sz vt1 vt2 rn offset)
               (instEffectsBase s₂ (execInstPure (.ldnpSimd sz vt1 vt2 rn offset) s₂) (.ldnpSimd sz vt1 vt2 rn offset))) :
    NonDitOutAgree s₁ s₂
      (execInstPure (.ldnpSimd sz vt1 vt2 rn offset) s₁)
      (execInstPure (.ldnpSimd sz vt1 vt2 rn offset) s₂) := by
  dsimp only [instEffectsBase] at hbase hvals
  dsimp only [nonDitDataVals] at hvals
  dsimp only [execInstPure]
  cases hsp₁ : checkRegSPAligned s₁ rn <;> cases hsp₂ : checkRegSPAligned s₂ rn <;>
    simp only [hsp₁, hsp₂, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbase hvals ⊢
  · exact outAgree_setStatus_exc _ _ hrefl
  · cases hcr₂ : (s₂.mem.canRead (s₂.readReg64 rn + offset) sz.bytes &&
        s₂.mem.canRead (s₂.readReg64 rn + offset + BitVec.ofNat 64 sz.bytes) sz.bytes) <;>
      simp only [hcr₂, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbase ⊢
    · exact outAgree_setStatus_exc _ _ hrefl
    · cases hbase
  · cases hcr₁ : (s₁.mem.canRead (s₁.readReg64 rn + offset) sz.bytes &&
        s₁.mem.canRead (s₁.readReg64 rn + offset + BitVec.ofNat 64 sz.bytes) sz.bytes) <;>
      simp only [hcr₁, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbase ⊢
    · exact outAgree_setStatus_exc _ _ hrefl
    · cases hbase
  · cases hcr₁ : (s₁.mem.canRead (s₁.readReg64 rn + offset) sz.bytes &&
        s₁.mem.canRead (s₁.readReg64 rn + offset + BitVec.ofNat 64 sz.bytes) sz.bytes) <;>
      cases hcr₂ : (s₂.mem.canRead (s₂.readReg64 rn + offset) sz.bytes &&
        s₂.mem.canRead (s₂.readReg64 rn + offset + BitVec.ofNat 64 sz.bytes) sz.bytes) <;>
      simp only [hcr₁, hcr₂, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbase hvals ⊢
    · exact outAgree_setStatus_exc _ _ hrefl
    · cases hbase
    · cases hbase
    · have hea : s₁.readReg64 rn + offset = s₂.readReg64 rn + offset := by
        have := (List.cons.inj hbase).1; injection this
      rw [← hea] at hvals
      have hspan1 := (memDataWords_elim hvals).1 _ _ (List.Mem.head _)
      have hspan2 := (memDataWords_elim hvals).1 _ _ (List.Mem.tail _ (List.Mem.head _))
      have hv1 : s₁.mem.readSimdSized sz (s₁.readReg64 rn + offset) =
          s₂.mem.readSimdSized sz (s₂.readReg64 rn + offset) := by
        rw [← hea]; exact readSimdSized_eq_of_span sz hspan1
      have hv2 : s₁.mem.readSimdSized sz (s₁.readReg64 rn + offset + BitVec.ofNat 64 sz.bytes) =
          s₂.mem.readSimdSized sz (s₂.readReg64 rn + offset + BitVec.ofNat 64 sz.bytes) := by
        rw [← hea]; exact readSimdSized_eq_of_span sz hspan2
      exact outAgree_advancePC (outAgree_writeVReg128 (outAgree_writeVReg128 hrefl hv1) hv2)

private theorem nonDit_stnpSimd {s₁ s₂ : State}
    (sz : SimdMemSize) (vt1 vt2 : VReg) (rn : Reg) (offset : BitVec 64)
    (hrefl : NonDitOutAgree s₁ s₂ s₁ s₂)
    (hbase : instEffectsBase s₁ (execInstPure (.stnpSimd sz vt1 vt2 rn offset) s₁) (.stnpSimd sz vt1 vt2 rn offset) =
             instEffectsBase s₂ (execInstPure (.stnpSimd sz vt1 vt2 rn offset) s₂) (.stnpSimd sz vt1 vt2 rn offset))
    (hvals : nonDitDataVals s₁ (execInstPure (.stnpSimd sz vt1 vt2 rn offset) s₁) (.stnpSimd sz vt1 vt2 rn offset)
               (instEffectsBase s₁ (execInstPure (.stnpSimd sz vt1 vt2 rn offset) s₁) (.stnpSimd sz vt1 vt2 rn offset)) =
             nonDitDataVals s₂ (execInstPure (.stnpSimd sz vt1 vt2 rn offset) s₂) (.stnpSimd sz vt1 vt2 rn offset)
               (instEffectsBase s₂ (execInstPure (.stnpSimd sz vt1 vt2 rn offset) s₂) (.stnpSimd sz vt1 vt2 rn offset))) :
    NonDitOutAgree s₁ s₂
      (execInstPure (.stnpSimd sz vt1 vt2 rn offset) s₁)
      (execInstPure (.stnpSimd sz vt1 vt2 rn offset) s₂) := by
  dsimp only [instEffectsBase] at hbase hvals
  dsimp only [nonDitDataVals] at hvals
  dsimp only [execInstPure]
  cases hsp₁ : checkRegSPAligned s₁ rn <;> cases hsp₂ : checkRegSPAligned s₂ rn <;>
    simp only [hsp₁, hsp₂, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbase hvals ⊢
  · exact outAgree_setStatus_exc _ _ hrefl
  · cases hcw₂ : (s₂.mem.canWrite (s₂.readReg64 rn + offset) sz.bytes &&
        s₂.mem.canWrite (s₂.readReg64 rn + offset + BitVec.ofNat 64 sz.bytes) sz.bytes) <;>
      simp only [hcw₂, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbase ⊢
    · exact outAgree_setStatus_exc _ _ hrefl
    · cases hbase
  · cases hcw₁ : (s₁.mem.canWrite (s₁.readReg64 rn + offset) sz.bytes &&
        s₁.mem.canWrite (s₁.readReg64 rn + offset + BitVec.ofNat 64 sz.bytes) sz.bytes) <;>
      simp only [hcw₁, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbase ⊢
    · exact outAgree_setStatus_exc _ _ hrefl
    · cases hbase
  · cases hcw₁ : (s₁.mem.canWrite (s₁.readReg64 rn + offset) sz.bytes &&
        s₁.mem.canWrite (s₁.readReg64 rn + offset + BitVec.ofNat 64 sz.bytes) sz.bytes) <;>
      cases hcw₂ : (s₂.mem.canWrite (s₂.readReg64 rn + offset) sz.bytes &&
        s₂.mem.canWrite (s₂.readReg64 rn + offset + BitVec.ofNat 64 sz.bytes) sz.bytes) <;>
      simp only [hcw₁, hcw₂, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbase hvals ⊢
    · exact outAgree_setStatus_exc _ _ hrefl
    · cases hbase
    · cases hbase
    · have hea : s₁.readReg64 rn + offset = s₂.readReg64 rn + offset := by
        have := (List.cons.inj hbase).1; injection this
      rw [← hea] at hvals
      have hspan1 := (memDataWords_elim hvals).2 _ _ (List.Mem.head _)
      have hspan2 := (memDataWords_elim hvals).2 _ _ (List.Mem.tail _ (List.Mem.head _))
      have hmem₁ : (execInstPure (.stnpSimd sz vt1 vt2 rn offset) s₁).mem =
          (s₁.mem.writeSimdSized sz (s₁.readReg64 rn + offset) (s₁.readVReg128 vt1)).writeSimdSized
            sz (s₁.readReg64 rn + offset + BitVec.ofNat 64 sz.bytes) (s₁.readVReg128 vt2) := by
        simp [execInstPure, hsp₁, hcw₁, CpuState.advancePC, CpuState.setMem]
      have hmem₂ : (execInstPure (.stnpSimd sz vt1 vt2 rn offset) s₂).mem =
          (s₂.mem.writeSimdSized sz (s₂.readReg64 rn + offset) (s₂.readVReg128 vt1)).writeSimdSized
            sz (s₂.readReg64 rn + offset + BitVec.ofNat 64 sz.bytes) (s₂.readVReg128 vt2) := by
        simp [execInstPure, hsp₂, hcw₂, CpuState.advancePC, CpuState.setMem]
      rw [hmem₁, hmem₂] at hspan1 hspan2
      have hm := mem_agree_of_write_span2 s₁.mem s₂.mem hspan1 hspan2
        (fun a hn1 hn2 => by
          rw [writeSimdSized_read8_outside _ _ _ _ _ hn2, writeSimdSized_read8_outside _ _ _ _ _ hn1])
        (fun a hn1 hn2 => by
          rw [writeSimdSized_read8_outside _ _ _ _ _ (by rw [← hea]; exact hn2),
              writeSimdSized_read8_outside _ _ _ _ _ (by rw [← hea]; exact hn1)])
      exact outAgree_advancePC (outAgree_setMem hrefl hm)

private theorem nonDit_st1SinglePost {s₁ s₂ : State}
    (q : Bool) (rm : VReg) (opcode : BitVec 3) (sBit : Bool) (size : BitVec 2) (rn : Reg) (vt : VReg)
    (hrefl : NonDitOutAgree s₁ s₂ s₁ s₂)
    (hbase : instEffectsBase s₁ (execInstPure (.st1SinglePost q rm opcode sBit size rn vt) s₁)
               (.st1SinglePost q rm opcode sBit size rn vt) =
             instEffectsBase s₂ (execInstPure (.st1SinglePost q rm opcode sBit size rn vt) s₂)
               (.st1SinglePost q rm opcode sBit size rn vt))
    (hvals : nonDitDataVals s₁ (execInstPure (.st1SinglePost q rm opcode sBit size rn vt) s₁)
               (.st1SinglePost q rm opcode sBit size rn vt)
               (instEffectsBase s₁ (execInstPure (.st1SinglePost q rm opcode sBit size rn vt) s₁)
                 (.st1SinglePost q rm opcode sBit size rn vt)) =
             nonDitDataVals s₂ (execInstPure (.st1SinglePost q rm opcode sBit size rn vt) s₂)
               (.st1SinglePost q rm opcode sBit size rn vt)
               (instEffectsBase s₂ (execInstPure (.st1SinglePost q rm opcode sBit size rn vt) s₂)
                 (.st1SinglePost q rm opcode sBit size rn vt))) :
    NonDitOutAgree s₁ s₂
      (execInstPure (.st1SinglePost q rm opcode sBit size rn vt) s₁)
      (execInstPure (.st1SinglePost q rm opcode sBit size rn vt) s₂) := by
  dsimp only [instEffectsBase] at hbase hvals
  dsimp only [nonDitDataVals] at hvals
  have ⟨hpost, hmw⟩ := List.append_inj hvals (postIdxRegVals_length_eq s₁ s₂ true rm)
  dsimp only [execInstPure]
  cases hv : validSimdLdSt1Single opcode sBit size
  · have hv' : ((opcode == 0b000#3) ||
        (opcode == 0b010#3 && (size.extractLsb' 0 1) == 0#1) ||
        (opcode == 0b100#3 && (size == 0b00#2 || (size == 0b01#2 && !sBit)))) = false := hv
    simp only [hv', Bool.not_false, ↓reduceIte]
    exact outAgree_setStatus hrefl rfl
  · have hv' : ((opcode == 0b000#3) ||
        (opcode == 0b010#3 && (size.extractLsb' 0 1) == 0#1) ||
        (opcode == 0b100#3 && (size == 0b00#2 || (size == 0b01#2 && !sBit)))) = true := hv
    simp only [hv, hv', Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at hbase hmw ⊢
    cases hsp₁ : checkRegSPAligned s₁ rn <;> cases hsp₂ : checkRegSPAligned s₂ rn <;>
      simp only [hsp₁, hsp₂, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbase hmw ⊢
    · exact outAgree_setStatus_exc _ _ hrefl
    · cases hcw₂ : s₂.mem.canWrite (s₂.readReg64 rn) (simdSingleWidth opcode size).bytes
      · simp only [simdSingleWidth, MemWidth.bytes] at hcw₂
        by_cases h0 : opcode.extractLsb' 1 2 == 0#2
        · simp only [h0, ↓reduceIte] at hcw₂ ⊢
          simp only [hcw₂, Bool.not_false, ↓reduceIte]; exact outAgree_setStatus_exc _ _ hrefl
        · by_cases h1 : opcode.extractLsb' 1 2 == 1#2
          · simp only [h0, h1, Bool.false_eq_true, ↓reduceIte] at hcw₂ ⊢
            simp only [hcw₂, Bool.not_false, ↓reduceIte]; exact outAgree_setStatus_exc _ _ hrefl
          · by_cases h2 : size.extractLsb' 0 1 == 0#1
            · simp only [h0, h1, h2, Bool.false_eq_true, ↓reduceIte] at hcw₂ ⊢
              simp only [hcw₂, Bool.not_false, ↓reduceIte]; exact outAgree_setStatus_exc _ _ hrefl
            · simp only [h0, h1, h2, Bool.false_eq_true, ↓reduceIte] at hcw₂ ⊢
              simp only [hcw₂, Bool.not_false, ↓reduceIte]; exact outAgree_setStatus_exc _ _ hrefl
      · simp only [hcw₂, ↓reduceIte] at hbase; cases hbase
    · cases hcw₁ : s₁.mem.canWrite (s₁.readReg64 rn) (simdSingleWidth opcode size).bytes
      · simp only [simdSingleWidth, MemWidth.bytes] at hcw₁
        by_cases h0 : opcode.extractLsb' 1 2 == 0#2
        · simp only [h0, ↓reduceIte] at hcw₁ ⊢
          simp only [hcw₁, Bool.not_false, ↓reduceIte]; exact outAgree_setStatus_exc _ _ hrefl
        · by_cases h1 : opcode.extractLsb' 1 2 == 1#2
          · simp only [h0, h1, Bool.false_eq_true, ↓reduceIte] at hcw₁ ⊢
            simp only [hcw₁, Bool.not_false, ↓reduceIte]; exact outAgree_setStatus_exc _ _ hrefl
          · by_cases h2 : size.extractLsb' 0 1 == 0#1
            · simp only [h0, h1, h2, Bool.false_eq_true, ↓reduceIte] at hcw₁ ⊢
              simp only [hcw₁, Bool.not_false, ↓reduceIte]; exact outAgree_setStatus_exc _ _ hrefl
            · simp only [h0, h1, h2, Bool.false_eq_true, ↓reduceIte] at hcw₁ ⊢
              simp only [hcw₁, Bool.not_false, ↓reduceIte]; exact outAgree_setStatus_exc _ _ hrefl
      · simp only [hcw₁, ↓reduceIte] at hbase; cases hbase
    · cases hcw₁ : s₁.mem.canWrite (s₁.readReg64 rn) (simdSingleWidth opcode size).bytes <;>
        cases hcw₂ : s₂.mem.canWrite (s₂.readReg64 rn) (simdSingleWidth opcode size).bytes
      · simp only [simdSingleWidth, MemWidth.bytes] at hcw₁ hcw₂
        by_cases h0 : opcode.extractLsb' 1 2 == 0#2
        · simp only [h0, ↓reduceIte] at hcw₁ hcw₂ ⊢
          simp only [hcw₁, hcw₂, Bool.not_false, ↓reduceIte]; exact outAgree_setStatus_exc _ _ hrefl
        · by_cases h1 : opcode.extractLsb' 1 2 == 1#2
          · simp only [h0, h1, Bool.false_eq_true, ↓reduceIte] at hcw₁ hcw₂ ⊢
            simp only [hcw₁, hcw₂, Bool.not_false, ↓reduceIte]; exact outAgree_setStatus_exc _ _ hrefl
          · by_cases h2 : size.extractLsb' 0 1 == 0#1
            · simp only [h0, h1, h2, Bool.false_eq_true, ↓reduceIte] at hcw₁ hcw₂ ⊢
              simp only [hcw₁, hcw₂, Bool.not_false, ↓reduceIte]; exact outAgree_setStatus_exc _ _ hrefl
            · simp only [h0, h1, h2, Bool.false_eq_true, ↓reduceIte] at hcw₁ hcw₂ ⊢
              simp only [hcw₁, hcw₂, Bool.not_false, ↓reduceIte]; exact outAgree_setStatus_exc _ _ hrefl
      · simp only [hcw₁, hcw₂, Bool.false_eq_true, ↓reduceIte] at hbase; cases hbase
      · simp only [hcw₁, hcw₂, Bool.false_eq_true, ↓reduceIte] at hbase; cases hbase
      · simp only [hcw₁, hcw₂, ↓reduceIte] at hbase hmw
        have hea : s₁.readReg64 rn = s₂.readReg64 rn := by
          have := (List.cons.inj hbase).1; injection this
        rw [← hea] at hmw
        have hspan := (memDataWords_elim hmw).2 _ _ (List.Mem.head _)
        simp only [simdSingleWidth, MemWidth.bytes] at hcw₁ hcw₂ hspan
        by_cases h0 : opcode.extractLsb' 1 2 == 0#2
        · simp only [h0, ↓reduceIte] at hcw₁ hcw₂ hspan ⊢
          simp only [hcw₁, hcw₂, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have hinc := postIdxRegVals_inc_eq (immStep := 1#64) rfl hpost
          refine outAgree_advancePC (outAgree_writeReg64 (outAgree_setMem hrefl ?_) (by rw [hea, hinc]))
          refine mem_agree_of_write_span s₁.mem s₂.mem (ea := s₁.readReg64 rn) (n := 1) (fun a ha => ?_)
            (fun a hn => write8_read8_ne _ _ _ _ (ne_base_of_not_inSpan (n := 1) (by omega) hn))
            (fun a hn => write8_read8_ne _ _ _ _ (ne_base_of_not_inSpan (n := 1) (by omega) (by rw [← hea]; exact hn)))
          have h := hspan a ha
          simp only [execInstPure, hv', hsp₁, hsp₂, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
          simpa only [h0, hcw₁, hcw₂, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            CpuState.advancePC, writeReg64_mem, CpuState.setMem] using h
        · by_cases h1 : opcode.extractLsb' 1 2 == 1#2
          · simp only [h0, h1, Bool.false_eq_true, ↓reduceIte] at hcw₁ hcw₂ hspan ⊢
            simp only [hcw₁, hcw₂, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            have hinc := postIdxRegVals_inc_eq (immStep := 2#64) rfl hpost
            refine outAgree_advancePC (outAgree_writeReg64 (outAgree_setMem hrefl ?_) (by rw [hea, hinc]))
            refine mem_agree_of_write_span s₁.mem s₂.mem (ea := s₁.readReg64 rn) (n := 2) (fun a ha => ?_)
              (fun a hn => write16_read8_outside _ _ _ _ hn)
              (fun a hn => write16_read8_outside _ _ _ _ (by rw [← hea]; exact hn))
            have h := hspan a ha
            simp only [execInstPure, hv', hsp₁, hsp₂, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
            simpa only [h0, h1, hcw₁, hcw₂, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
              CpuState.advancePC, writeReg64_mem, CpuState.setMem] using h
          · by_cases h2 : size.extractLsb' 0 1 == 0#1
            · simp only [h0, h1, h2, Bool.false_eq_true, ↓reduceIte] at hcw₁ hcw₂ hspan ⊢
              simp only [hcw₁, hcw₂, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              have hinc := postIdxRegVals_inc_eq (immStep := 4#64) rfl hpost
              refine outAgree_advancePC (outAgree_writeReg64 (outAgree_setMem hrefl ?_) (by rw [hea, hinc]))
              refine mem_agree_of_write_span s₁.mem s₂.mem (ea := s₁.readReg64 rn) (n := 4) (fun a ha => ?_)
                (fun a hn => write32_read8_outside _ _ _ _ hn)
                (fun a hn => write32_read8_outside _ _ _ _ (by rw [← hea]; exact hn))
              have h := hspan a ha
              simp only [execInstPure, hv', hsp₁, hsp₂, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
              simpa only [h0, h1, h2, hcw₁, hcw₂, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                CpuState.advancePC, writeReg64_mem, CpuState.setMem] using h
            · simp only [h0, h1, h2, Bool.false_eq_true, ↓reduceIte] at hcw₁ hcw₂ hspan ⊢
              simp only [hcw₁, hcw₂, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              have hinc := postIdxRegVals_inc_eq (immStep := 8#64) rfl hpost
              refine outAgree_advancePC (outAgree_writeReg64 (outAgree_setMem hrefl ?_) (by rw [hea, hinc]))
              refine mem_agree_of_write_span s₁.mem s₂.mem (ea := s₁.readReg64 rn) (n := 8) (fun a ha => ?_)
                (fun a hn => write64_read8_outside _ _ _ _ hn)
                (fun a hn => write64_read8_outside _ _ _ _ (by rw [← hea]; exact hn))
              have h := hspan a ha
              simp only [execInstPure, hv', hsp₁, hsp₂, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
              simpa only [h0, h1, h2, hcw₁, hcw₂, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                CpuState.advancePC, writeReg64_mem, CpuState.setMem] using h

private theorem nonDit_simdLdSt1Single {s₁ s₂ : State}
    (isLoad q postIdx : Bool) (rm : VReg) (opcode : BitVec 3) (sBit : Bool) (size : BitVec 2)
    (rn : Reg) (vt : VReg)
    (hrefl : NonDitOutAgree s₁ s₂ s₁ s₂)
    (hbase : instEffectsBase s₁
               (execInstPure (.simdLdSt1Single isLoad q postIdx rm opcode sBit size rn vt) s₁)
               (.simdLdSt1Single isLoad q postIdx rm opcode sBit size rn vt) =
             instEffectsBase s₂
               (execInstPure (.simdLdSt1Single isLoad q postIdx rm opcode sBit size rn vt) s₂)
               (.simdLdSt1Single isLoad q postIdx rm opcode sBit size rn vt))
    (hvals : nonDitDataVals s₁
               (execInstPure (.simdLdSt1Single isLoad q postIdx rm opcode sBit size rn vt) s₁)
               (.simdLdSt1Single isLoad q postIdx rm opcode sBit size rn vt)
               (instEffectsBase s₁
                 (execInstPure (.simdLdSt1Single isLoad q postIdx rm opcode sBit size rn vt) s₁)
                 (.simdLdSt1Single isLoad q postIdx rm opcode sBit size rn vt)) =
             nonDitDataVals s₂
               (execInstPure (.simdLdSt1Single isLoad q postIdx rm opcode sBit size rn vt) s₂)
               (.simdLdSt1Single isLoad q postIdx rm opcode sBit size rn vt)
               (instEffectsBase s₂
                 (execInstPure (.simdLdSt1Single isLoad q postIdx rm opcode sBit size rn vt) s₂)
                 (.simdLdSt1Single isLoad q postIdx rm opcode sBit size rn vt))) :
    NonDitOutAgree s₁ s₂
      (execInstPure (.simdLdSt1Single isLoad q postIdx rm opcode sBit size rn vt) s₁)
      (execInstPure (.simdLdSt1Single isLoad q postIdx rm opcode sBit size rn vt) s₂) := by
  dsimp only [instEffectsBase] at hbase hvals
  dsimp only [nonDitDataVals] at hvals
  have ⟨hpre, hmw⟩ := List.append_inj hvals (by
    cases isLoad <;> simp only [↓reduceIte, Bool.false_eq_true, List.append_nil,
      List.length_append, vregWords_length, postIdxRegVals_length_eq s₁ s₂ postIdx rm])
  have ⟨hpost, hvtOpt⟩ := List.append_inj hpre (postIdxRegVals_length_eq s₁ s₂ postIdx rm)
  dsimp only [execInstPure]
  cases hv : validSimdLdSt1Single opcode sBit size
  · simp only [Bool.not_false, ↓reduceIte]
    exact outAgree_setStatus hrefl rfl
  · simp only [hv, Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at hbase hmw ⊢
    cases hsp₁ : checkRegSPAligned s₁ rn <;> cases hsp₂ : checkRegSPAligned s₂ rn <;>
      simp only [hsp₁, hsp₂, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbase hmw ⊢
    · exact outAgree_setStatus_exc _ _ hrefl
    · cases isLoad
      · cases hcw₂ : s₂.mem.canWrite (s₂.readReg64 rn) (simdSingleWidth opcode size).bytes
        · simp only [simdSingleWidth] at hcw₂
          simp only [hcw₂, Bool.not_false, ↓reduceIte]; exact outAgree_setStatus_exc _ _ hrefl
        · simp only [hcw₂, ↓reduceIte] at hbase; cases hbase
      · cases hcr₂ : s₂.mem.canRead (s₂.readReg64 rn) (simdSingleWidth opcode size).bytes
        · simp only [simdSingleWidth] at hcr₂
          simp only [hcr₂, Bool.not_false, ↓reduceIte]; exact outAgree_setStatus_exc _ _ hrefl
        · simp only [hcr₂, ↓reduceIte] at hbase; cases hbase
    · cases isLoad
      · cases hcw₁ : s₁.mem.canWrite (s₁.readReg64 rn) (simdSingleWidth opcode size).bytes
        · simp only [simdSingleWidth] at hcw₁
          simp only [hcw₁, Bool.not_false, ↓reduceIte]; exact outAgree_setStatus_exc _ _ hrefl
        · simp only [hcw₁, ↓reduceIte] at hbase; cases hbase
      · cases hcr₁ : s₁.mem.canRead (s₁.readReg64 rn) (simdSingleWidth opcode size).bytes
        · simp only [simdSingleWidth] at hcr₁
          simp only [hcr₁, Bool.not_false, ↓reduceIte]; exact outAgree_setStatus_exc _ _ hrefl
        · simp only [hcr₁, ↓reduceIte] at hbase; cases hbase
    · cases isLoad
      · simp only [Bool.false_eq_true, ↓reduceIte] at hbase hmw ⊢
        cases hcw₁ : s₁.mem.canWrite (s₁.readReg64 rn) (simdSingleWidth opcode size).bytes <;>
          cases hcw₂ : s₂.mem.canWrite (s₂.readReg64 rn) (simdSingleWidth opcode size).bytes
        · simp only [simdSingleWidth] at hcw₁ hcw₂
          simp only [hcw₁, hcw₂, Bool.not_false, ↓reduceIte]; exact outAgree_setStatus_exc _ _ hrefl
        · simp only [hcw₁, hcw₂, Bool.false_eq_true, ↓reduceIte] at hbase; cases hbase
        · simp only [hcw₁, hcw₂, Bool.false_eq_true, ↓reduceIte] at hbase; cases hbase
        · simp only [hcw₁, hcw₂, ↓reduceIte] at hbase hmw
          have hea : s₁.readReg64 rn = s₂.readReg64 rn := by
            have := (List.cons.inj hbase).1; injection this
          rw [← hea] at hmw
          have hspan := (memDataWords_elim hmw).2 _ _ (List.Mem.head _)
          simp only [simdSingleWidth] at hcw₁ hcw₂ hspan ⊢
          simp only [hcw₁, hcw₂, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          cases hp : postIdx
          · refine outAgree_advancePC (outAgree_setMem hrefl ?_)
            refine mem_agree_of_write_span s₁.mem s₂.mem (ea := s₁.readReg64 rn)
              (n := (if (opcode.extractLsb' 1 2 == 0#2) = true then MemWidth.B8
                else if (opcode.extractLsb' 1 2 == 1#2) = true then MemWidth.H16
                else if (size.extractLsb' 0 1 == 0#1) = true then MemWidth.W32 else MemWidth.X64).bytes)
              (fun a ha => ?_)
              (fun a hn => writeSized_read8_outside _ _ _ _ _ hn)
              (fun a hn => writeSized_read8_outside _ _ _ _ _ (by rw [← hea]; exact hn))
            have h := hspan a ha
            simp only [execInstPure, hv, hsp₁, hsp₂, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
            simpa only [hcw₁, hcw₂, hp, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
              CpuState.advancePC, CpuState.setMem] using h
          · have hinc := postIdxRegVals_inc_eq (immStep := BitVec.ofNat 64 (simdSingleWidth opcode size).bytes) hp hpost
            simp only [simdSingleWidth] at hinc
            refine outAgree_advancePC (outAgree_writeReg64 (outAgree_setMem hrefl ?_) (by rw [hea, hinc]))
            refine mem_agree_of_write_span s₁.mem s₂.mem (ea := s₁.readReg64 rn)
              (n := (if (opcode.extractLsb' 1 2 == 0#2) = true then MemWidth.B8
                else if (opcode.extractLsb' 1 2 == 1#2) = true then MemWidth.H16
                else if (size.extractLsb' 0 1 == 0#1) = true then MemWidth.W32 else MemWidth.X64).bytes)
              (fun a ha => ?_)
              (fun a hn => writeSized_read8_outside _ _ _ _ _ hn)
              (fun a hn => writeSized_read8_outside _ _ _ _ _ (by rw [← hea]; exact hn))
            have h := hspan a ha
            simp only [execInstPure, hv, hsp₁, hsp₂, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
            simpa only [hcw₁, hcw₂, hp, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
              CpuState.advancePC, writeReg64_mem, CpuState.setMem] using h
      · simp only [↓reduceIte] at hbase hmw hvtOpt ⊢
        have hvtEq := vregWords_inj hvtOpt
        cases hcr₁ : s₁.mem.canRead (s₁.readReg64 rn) (simdSingleWidth opcode size).bytes <;>
          cases hcr₂ : s₂.mem.canRead (s₂.readReg64 rn) (simdSingleWidth opcode size).bytes
        · simp only [simdSingleWidth] at hcr₁ hcr₂
          simp only [hcr₁, hcr₂, Bool.not_false, ↓reduceIte]; exact outAgree_setStatus_exc _ _ hrefl
        · simp only [hcr₁, hcr₂, Bool.false_eq_true, ↓reduceIte] at hbase; cases hbase
        · simp only [hcr₁, hcr₂, Bool.false_eq_true, ↓reduceIte] at hbase; cases hbase
        · simp only [hcr₁, hcr₂, ↓reduceIte] at hbase hmw
          have hea : s₁.readReg64 rn = s₂.readReg64 rn := by
            have := (List.cons.inj hbase).1; injection this
          rw [← hea] at hmw
          have hspan := (memDataWords_elim hmw).1 _ _ (List.Mem.head _)
          have helem : s₁.mem.readSized (simdSingleWidth opcode size) false (s₁.readReg64 rn) =
              s₂.mem.readSized (simdSingleWidth opcode size) false (s₂.readReg64 rn) := by
            rw [← hea]; exact readSized_eq_of_span _ false hspan
          simp only [simdSingleWidth] at hcr₁ hcr₂ helem ⊢
          simp only [hcr₁, hcr₂, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          cases hp : postIdx
          · exact outAgree_advancePC (outAgree_writeVReg128 hrefl (by rw [hvtEq, helem]))
          · have hinc := postIdxRegVals_inc_eq (immStep := BitVec.ofNat 64 (simdSingleWidth opcode size).bytes) hp hpost
            simp only [simdSingleWidth] at hinc
            exact outAgree_advancePC (outAgree_writeReg64 (outAgree_writeVReg128 hrefl (by rw [hvtEq, helem])) (by rw [hea, hinc]))

private theorem nonDit_simdLdStSingle {s₁ s₂ : State}
    (isLoad q postIdx : Bool) (selem : Nat) (rm : VReg) (scale : BitVec 2)
    (sBit : Bool) (size : BitVec 2) (rn : Reg) (vt : VReg)
    (hrefl : NonDitOutAgree s₁ s₂ s₁ s₂)
    (hbase : instEffectsBase s₁
               (execInstPure (.simdLdStSingle isLoad q postIdx selem rm scale sBit size rn vt) s₁)
               (.simdLdStSingle isLoad q postIdx selem rm scale sBit size rn vt) =
             instEffectsBase s₂
               (execInstPure (.simdLdStSingle isLoad q postIdx selem rm scale sBit size rn vt) s₂)
               (.simdLdStSingle isLoad q postIdx selem rm scale sBit size rn vt))
    (hvals : nonDitDataVals s₁
               (execInstPure (.simdLdStSingle isLoad q postIdx selem rm scale sBit size rn vt) s₁)
               (.simdLdStSingle isLoad q postIdx selem rm scale sBit size rn vt)
               (instEffectsBase s₁
                 (execInstPure (.simdLdStSingle isLoad q postIdx selem rm scale sBit size rn vt) s₁)
                 (.simdLdStSingle isLoad q postIdx selem rm scale sBit size rn vt)) =
             nonDitDataVals s₂
               (execInstPure (.simdLdStSingle isLoad q postIdx selem rm scale sBit size rn vt) s₂)
               (.simdLdStSingle isLoad q postIdx selem rm scale sBit size rn vt)
               (instEffectsBase s₂
                 (execInstPure (.simdLdStSingle isLoad q postIdx selem rm scale sBit size rn vt) s₂)
                 (.simdLdStSingle isLoad q postIdx selem rm scale sBit size rn vt))) :
    NonDitOutAgree s₁ s₂
      (execInstPure (.simdLdStSingle isLoad q postIdx selem rm scale sBit size rn vt) s₁)
      (execInstPure (.simdLdStSingle isLoad q postIdx selem rm scale sBit size rn vt) s₂) := by
  dsimp only [instEffectsBase] at hbase hvals
  dsimp only [nonDitDataVals] at hvals
  have ⟨hpre, hmw⟩ := List.append_inj hvals (by
    cases isLoad <;> simp only [↓reduceIte, Bool.false_eq_true, List.append_nil,
      List.length_append, list_range_vregWords_length, postIdxRegVals_length_eq s₁ s₂ postIdx rm])
  have ⟨hpost, hvtsOpt⟩ := List.append_inj hpre (postIdxRegVals_length_eq s₁ s₂ postIdx rm)
  dsimp only [execInstPure]
  cases hv : (validSimdLdStSingle scale sBit size && (selem == 2 || selem == 3 || selem == 4))
  · have hv' : (!validSimdLdStSingle scale sBit size || !(selem == 2 || selem == 3 || selem == 4)) = true := by
      cases h1 : validSimdLdStSingle scale sBit size <;>
        cases h2 : (selem == 2 || selem == 3 || selem == 4) <;> simp [h1, h2] at hv ⊢
    simp only [hv', ↓reduceIte]
    exact outAgree_setStatus hrefl rfl
  · have ⟨hv1, hv2⟩ := Bool.and_eq_true _ _ |>.mp hv
    simp only [hv1, hv2, Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at hbase hmw ⊢
    have hse : selem = 2 ∨ selem = 3 ∨ selem = 4 := by
      simp only [Bool.or_eq_true, beq_iff_eq] at hv2
      rcases hv2 with (rfl | rfl) | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    cases hsp₁ : checkRegSPAligned s₁ rn <;> cases hsp₂ : checkRegSPAligned s₂ rn <;>
      simp only [hsp₁, hsp₂, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbase hmw ⊢
    · exact outAgree_setStatus_exc _ _ hrefl
    · cases isLoad
      · cases hcw₂ : s₂.mem.canWrite (s₂.readReg64 rn) (selem * (simdLdStSingleWidth scale size).bytes) <;>
          simp only [hcw₂, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbase ⊢
        · exact outAgree_setStatus_exc _ _ hrefl
        · cases hbase
      · cases hcr₂ : s₂.mem.canRead (s₂.readReg64 rn) (selem * (simdLdStSingleWidth scale size).bytes) <;>
          simp only [hcr₂, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbase ⊢
        · exact outAgree_setStatus_exc _ _ hrefl
        · cases hbase
    · cases isLoad
      · cases hcw₁ : s₁.mem.canWrite (s₁.readReg64 rn) (selem * (simdLdStSingleWidth scale size).bytes) <;>
          simp only [hcw₁, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbase ⊢
        · exact outAgree_setStatus_exc _ _ hrefl
        · cases hbase
      · cases hcr₁ : s₁.mem.canRead (s₁.readReg64 rn) (selem * (simdLdStSingleWidth scale size).bytes) <;>
          simp only [hcr₁, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbase ⊢
        · exact outAgree_setStatus_exc _ _ hrefl
        · cases hbase
    · cases isLoad
      · simp only [Bool.false_eq_true, ↓reduceIte] at hbase hmw ⊢
        cases hcw₁ : s₁.mem.canWrite (s₁.readReg64 rn) (selem * (simdLdStSingleWidth scale size).bytes) <;>
          cases hcw₂ : s₂.mem.canWrite (s₂.readReg64 rn) (selem * (simdLdStSingleWidth scale size).bytes) <;>
          simp only [hcw₁, hcw₂, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbase hmw ⊢
        · exact outAgree_setStatus_exc _ _ hrefl
        · cases hbase
        · cases hbase
        · have hea : s₁.readReg64 rn = s₂.readReg64 rn := by
            have := (List.cons.inj hbase).1; injection this
          rw [← hea] at hmw
          have hspan := (memDataWords_elim hmw).2 _ _ (List.Mem.head _)
          have hsh2 : ∀ (ea : BitVec 64) (k : Nat),
              ea + BitVec.ofNat 64 k + BitVec.ofNat 64 k = ea + BitVec.ofNat 64 (2 * k) := by
            intro ea k; rw [BitVec.add_assoc, ← BitVec.ofNat_add, show k + k = 2 * k by omega]
          have hsh3 : ∀ (ea : BitVec 64) (k : Nat),
              ea + BitVec.ofNat 64 k + BitVec.ofNat 64 k + BitVec.ofNat 64 k = ea + BitVec.ofNat 64 (3 * k) := by
            intro ea k
            rw [BitVec.add_assoc ea, ← BitVec.ofNat_add, BitVec.add_assoc ea, ← BitVec.ofNat_add,
                show k + k + k = 3 * k by omega]
          have hfinish : ∀ {m₁ m₂ : Memory},
              (∀ a, (m₁.read8 a = s₁.mem.read8 a ∧ m₂.read8 a = s₂.mem.read8 a) ∨ m₁.read8 a = m₂.read8 a) →
              NonDitOutAgree s₁ s₂
                (if postIdx = true then ((s₁.setMem m₁).writeReg64 rn (s₁.readReg64 rn +
                    if rm == 31#5 then BitVec.ofNat 64 (selem * (simdLdStSingleWidth scale size).bytes)
                    else s₁.readReg64 (Reg.fromZRBits rm))).advancePC
                  else (s₁.setMem m₁).advancePC)
                (if postIdx = true then ((s₂.setMem m₂).writeReg64 rn (s₂.readReg64 rn +
                    if rm == 31#5 then BitVec.ofNat 64 (selem * (simdLdStSingleWidth scale size).bytes)
                    else s₂.readReg64 (Reg.fromZRBits rm))).advancePC
                  else (s₂.setMem m₂).advancePC) := by
            intro m₁ m₂ hm
            cases hp : postIdx
            · exact outAgree_advancePC (outAgree_setMem hrefl hm)
            · have hinc := postIdxRegVals_inc_eq
                (immStep := BitVec.ofNat 64 (selem * (simdLdStSingleWidth scale size).bytes)) hp hpost
              exact outAgree_advancePC (outAgree_writeReg64 (outAgree_setMem hrefl hm) (by rw [hea, hinc]))
          rcases hse with rfl | rfl | rfl
          · refine hfinish (mem_agree_of_write_span s₁.mem s₂.mem
              (ea := s₁.readReg64 rn) (n := 2 * (simdLdStSingleWidth scale size).bytes) (fun a ha => ?_)
              (fun a hn => by
                simp only [show ¬(2 ≥ 4) by omega, show ¬(2 ≥ 3) by omega, ↓reduceIte]
                rw [writeSized_read8_outside _ _ _ _ _ (fun hs => hn (inSpan_shift (m := (simdLdStSingleWidth scale size).bytes) (by omega) hs)),
                    writeSized_read8_outside _ _ _ _ _ (fun hs => hn (inSpan_mono (m := (simdLdStSingleWidth scale size).bytes) (by omega) hs))])
              (fun a hn => by
                simp only [show ¬(2 ≥ 4) by omega, show ¬(2 ≥ 3) by omega, ↓reduceIte]
                rw [hea] at hn
                rw [writeSized_read8_outside _ _ _ _ _ (fun hs => hn (inSpan_shift (m := (simdLdStSingleWidth scale size).bytes) (by omega) hs)),
                    writeSized_read8_outside _ _ _ _ _ (fun hs => hn (inSpan_mono (m := (simdLdStSingleWidth scale size).bytes) (by omega) hs))]))
            have h := hspan a ha
            simp only [execInstPure, hv1, hv2, hsp₁, hsp₂, hcw₁, hcw₂, Bool.not_true,
              Bool.false_or, Bool.false_eq_true, ↓reduceIte] at h
            cases postIdx <;> simpa only [Bool.false_eq_true, ↓reduceIte,
              CpuState.advancePC, writeReg64_mem, CpuState.setMem] using h
          · refine hfinish (mem_agree_of_write_span s₁.mem s₂.mem
              (ea := s₁.readReg64 rn) (n := 3 * (simdLdStSingleWidth scale size).bytes) (fun a ha => ?_)
              (fun a hn => by
                simp only [show ¬(3 ≥ 4) by omega, show (3 ≥ 3) by omega, ↓reduceIte]
                rw [writeSized_read8_outside _ _ _ _ _ (fun hs => hn (inSpan_shift (off := 2 * (simdLdStSingleWidth scale size).bytes) (m := (simdLdStSingleWidth scale size).bytes) (by omega) (by rw [← hsh2]; exact hs))),
                    writeSized_read8_outside _ _ _ _ _ (fun hs => hn (inSpan_shift (m := (simdLdStSingleWidth scale size).bytes) (by omega) hs)),
                    writeSized_read8_outside _ _ _ _ _ (fun hs => hn (inSpan_mono (m := (simdLdStSingleWidth scale size).bytes) (by omega) hs))])
              (fun a hn => by
                simp only [show ¬(3 ≥ 4) by omega, show (3 ≥ 3) by omega, ↓reduceIte]
                rw [hea] at hn
                rw [writeSized_read8_outside _ _ _ _ _ (fun hs => hn (inSpan_shift (off := 2 * (simdLdStSingleWidth scale size).bytes) (m := (simdLdStSingleWidth scale size).bytes) (by omega) (by rw [← hsh2]; exact hs))),
                    writeSized_read8_outside _ _ _ _ _ (fun hs => hn (inSpan_shift (m := (simdLdStSingleWidth scale size).bytes) (by omega) hs)),
                    writeSized_read8_outside _ _ _ _ _ (fun hs => hn (inSpan_mono (m := (simdLdStSingleWidth scale size).bytes) (by omega) hs))]))
            have h := hspan a ha
            simp only [execInstPure, hv1, hv2, hsp₁, hsp₂, hcw₁, hcw₂, Bool.not_true,
              Bool.false_or, Bool.false_eq_true, ↓reduceIte] at h
            cases postIdx <;> simpa only [Bool.false_eq_true, ↓reduceIte,
              CpuState.advancePC, writeReg64_mem, CpuState.setMem] using h
          · refine hfinish (mem_agree_of_write_span s₁.mem s₂.mem
              (ea := s₁.readReg64 rn) (n := 4 * (simdLdStSingleWidth scale size).bytes) (fun a ha => ?_)
              (fun a hn => by
                simp only [show (4 ≥ 4) by omega, show (4 ≥ 3) by omega, ↓reduceIte]
                rw [writeSized_read8_outside _ _ _ _ _ (fun hs => hn (inSpan_shift (off := 3 * (simdLdStSingleWidth scale size).bytes) (m := (simdLdStSingleWidth scale size).bytes) (by omega) (by rw [← hsh3]; exact hs))),
                    writeSized_read8_outside _ _ _ _ _ (fun hs => hn (inSpan_shift (off := 2 * (simdLdStSingleWidth scale size).bytes) (m := (simdLdStSingleWidth scale size).bytes) (by omega) (by rw [← hsh2]; exact hs))),
                    writeSized_read8_outside _ _ _ _ _ (fun hs => hn (inSpan_shift (m := (simdLdStSingleWidth scale size).bytes) (by omega) hs)),
                    writeSized_read8_outside _ _ _ _ _ (fun hs => hn (inSpan_mono (m := (simdLdStSingleWidth scale size).bytes) (by omega) hs))])
              (fun a hn => by
                simp only [show (4 ≥ 4) by omega, show (4 ≥ 3) by omega, ↓reduceIte]
                rw [hea] at hn
                rw [writeSized_read8_outside _ _ _ _ _ (fun hs => hn (inSpan_shift (off := 3 * (simdLdStSingleWidth scale size).bytes) (m := (simdLdStSingleWidth scale size).bytes) (by omega) (by rw [← hsh3]; exact hs))),
                    writeSized_read8_outside _ _ _ _ _ (fun hs => hn (inSpan_shift (off := 2 * (simdLdStSingleWidth scale size).bytes) (m := (simdLdStSingleWidth scale size).bytes) (by omega) (by rw [← hsh2]; exact hs))),
                    writeSized_read8_outside _ _ _ _ _ (fun hs => hn (inSpan_shift (m := (simdLdStSingleWidth scale size).bytes) (by omega) hs)),
                    writeSized_read8_outside _ _ _ _ _ (fun hs => hn (inSpan_mono (m := (simdLdStSingleWidth scale size).bytes) (by omega) hs))]))
            have h := hspan a ha
            simp only [execInstPure, hv1, hv2, hsp₁, hsp₂, hcw₁, hcw₂, Bool.not_true,
              Bool.false_or, Bool.false_eq_true, ↓reduceIte] at h
            cases postIdx <;> simpa only [Bool.false_eq_true, ↓reduceIte,
              CpuState.advancePC, writeReg64_mem, CpuState.setMem] using h
      · simp only [↓reduceIte] at hbase hmw hvtsOpt ⊢
        have hvti := list_range_vregWords_inj hvtsOpt
        cases hcr₁ : s₁.mem.canRead (s₁.readReg64 rn) (selem * (simdLdStSingleWidth scale size).bytes) <;>
          cases hcr₂ : s₂.mem.canRead (s₂.readReg64 rn) (selem * (simdLdStSingleWidth scale size).bytes) <;>
          simp only [hcr₁, hcr₂, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbase hmw ⊢
        · exact outAgree_setStatus_exc _ _ hrefl
        · cases hbase
        · cases hbase
        · have hea : s₁.readReg64 rn = s₂.readReg64 rn := by
            have := (List.cons.inj hbase).1; injection this
          rw [← hea] at hmw
          have hspan := (memDataWords_elim hmw).1 _ _ (List.Mem.head _)
          have hsh2 : ∀ (ea : BitVec 64) (k : Nat),
              ea + BitVec.ofNat 64 k + BitVec.ofNat 64 k = ea + BitVec.ofNat 64 (2 * k) := by
            intro ea k; rw [BitVec.add_assoc, ← BitVec.ofNat_add, show k + k = 2 * k by omega]
          have hsh3 : ∀ (ea : BitVec 64) (k : Nat),
              ea + BitVec.ofNat 64 k + BitVec.ofNat 64 k + BitVec.ofNat 64 k = ea + BitVec.ofNat 64 (3 * k) := by
            intro ea k
            rw [BitVec.add_assoc ea, ← BitVec.ofNat_add, BitVec.add_assoc ea, ← BitVec.ofNat_add,
                show k + k + k = 3 * k by omega]
          have hfinish : ∀ {t₁ t₂ : State}, NonDitOutAgree s₁ s₂ t₁ t₂ →
              NonDitOutAgree s₁ s₂
                (if postIdx = true then (t₁.writeReg64 rn (s₁.readReg64 rn +
                    if rm == 31#5 then BitVec.ofNat 64 (selem * (simdLdStSingleWidth scale size).bytes)
                    else s₁.readReg64 (Reg.fromZRBits rm))).advancePC
                  else t₁.advancePC)
                (if postIdx = true then (t₂.writeReg64 rn (s₂.readReg64 rn +
                    if rm == 31#5 then BitVec.ofNat 64 (selem * (simdLdStSingleWidth scale size).bytes)
                    else s₂.readReg64 (Reg.fromZRBits rm))).advancePC
                  else t₂.advancePC) := by
            intro t₁ t₂ ht
            cases hp : postIdx
            · exact outAgree_advancePC ht
            · have hinc := postIdxRegVals_inc_eq
                (immStep := BitVec.ofNat 64 (selem * (simdLdStSingleWidth scale size).bytes)) hp hpost
              exact outAgree_advancePC (outAgree_writeReg64 ht (by rw [hea, hinc]))
          rcases hse with rfl | rfl | rfl
          · have hv0 : s₁.readVReg128 vt = s₂.readVReg128 vt := by simpa using hvti 0 (by omega)
            have hv1 : s₁.readVReg128 (vt + 1#5) = s₂.readVReg128 (vt + 1#5) := hvti 1 (by omega)
            have he0 : s₁.mem.readSized (simdLdStSingleWidth scale size) false (s₁.readReg64 rn) =
                s₂.mem.readSized (simdLdStSingleWidth scale size) false (s₂.readReg64 rn) := by
              rw [← hea]; exact readSized_eq_of_span _ false (span_mono (by omega) hspan)
            have he1 : s₁.mem.readSized (simdLdStSingleWidth scale size) false
                (s₁.readReg64 rn + BitVec.ofNat 64 (simdLdStSingleWidth scale size).bytes) =
                s₂.mem.readSized (simdLdStSingleWidth scale size) false
                (s₂.readReg64 rn + BitVec.ofNat 64 (simdLdStSingleWidth scale size).bytes) := by
              rw [← hea]; exact readSized_eq_of_span _ false (span_shift (by omega) hspan)
            exact hfinish (outAgree_writeVReg128 (outAgree_writeVReg128 hrefl (by rw [hv0, he0])) (by rw [hv1, he1]))
          · have hv0 : s₁.readVReg128 vt = s₂.readVReg128 vt := by simpa using hvti 0 (by omega)
            have hv1 : s₁.readVReg128 (vt + 1#5) = s₂.readVReg128 (vt + 1#5) := hvti 1 (by omega)
            have hv2 : s₁.readVReg128 (vt + 2#5) = s₂.readVReg128 (vt + 2#5) := hvti 2 (by omega)
            have he0 : s₁.mem.readSized (simdLdStSingleWidth scale size) false (s₁.readReg64 rn) =
                s₂.mem.readSized (simdLdStSingleWidth scale size) false (s₂.readReg64 rn) := by
              rw [← hea]; exact readSized_eq_of_span _ false (span_mono (by omega) hspan)
            have he1 : s₁.mem.readSized (simdLdStSingleWidth scale size) false
                (s₁.readReg64 rn + BitVec.ofNat 64 (simdLdStSingleWidth scale size).bytes) =
                s₂.mem.readSized (simdLdStSingleWidth scale size) false
                (s₂.readReg64 rn + BitVec.ofNat 64 (simdLdStSingleWidth scale size).bytes) := by
              rw [← hea]; exact readSized_eq_of_span _ false (span_shift (by omega) hspan)
            have he2 : s₁.mem.readSized (simdLdStSingleWidth scale size) false
                (s₁.readReg64 rn + BitVec.ofNat 64 (simdLdStSingleWidth scale size).bytes +
                  BitVec.ofNat 64 (simdLdStSingleWidth scale size).bytes) =
                s₂.mem.readSized (simdLdStSingleWidth scale size) false
                (s₂.readReg64 rn + BitVec.ofNat 64 (simdLdStSingleWidth scale size).bytes +
                  BitVec.ofNat 64 (simdLdStSingleWidth scale size).bytes) := by
              rw [← hea, hsh2]; exact readSized_eq_of_span _ false (span_shift (by omega) hspan)
            exact hfinish (outAgree_writeVReg128 (outAgree_writeVReg128 (outAgree_writeVReg128 hrefl
              (by rw [hv0, he0])) (by rw [hv1, he1])) (by rw [hv2, he2]))
          · have hv0 : s₁.readVReg128 vt = s₂.readVReg128 vt := by simpa using hvti 0 (by omega)
            have hv1 : s₁.readVReg128 (vt + 1#5) = s₂.readVReg128 (vt + 1#5) := hvti 1 (by omega)
            have hv2 : s₁.readVReg128 (vt + 2#5) = s₂.readVReg128 (vt + 2#5) := hvti 2 (by omega)
            have hv3 : s₁.readVReg128 (vt + 3#5) = s₂.readVReg128 (vt + 3#5) := hvti 3 (by omega)
            have he0 : s₁.mem.readSized (simdLdStSingleWidth scale size) false (s₁.readReg64 rn) =
                s₂.mem.readSized (simdLdStSingleWidth scale size) false (s₂.readReg64 rn) := by
              rw [← hea]; exact readSized_eq_of_span _ false (span_mono (by omega) hspan)
            have he1 : s₁.mem.readSized (simdLdStSingleWidth scale size) false
                (s₁.readReg64 rn + BitVec.ofNat 64 (simdLdStSingleWidth scale size).bytes) =
                s₂.mem.readSized (simdLdStSingleWidth scale size) false
                (s₂.readReg64 rn + BitVec.ofNat 64 (simdLdStSingleWidth scale size).bytes) := by
              rw [← hea]; exact readSized_eq_of_span _ false (span_shift (by omega) hspan)
            have he2 : s₁.mem.readSized (simdLdStSingleWidth scale size) false
                (s₁.readReg64 rn + BitVec.ofNat 64 (simdLdStSingleWidth scale size).bytes +
                  BitVec.ofNat 64 (simdLdStSingleWidth scale size).bytes) =
                s₂.mem.readSized (simdLdStSingleWidth scale size) false
                (s₂.readReg64 rn + BitVec.ofNat 64 (simdLdStSingleWidth scale size).bytes +
                  BitVec.ofNat 64 (simdLdStSingleWidth scale size).bytes) := by
              rw [← hea, hsh2]; exact readSized_eq_of_span _ false (span_shift (by omega) hspan)
            have he3 : s₁.mem.readSized (simdLdStSingleWidth scale size) false
                (s₁.readReg64 rn + BitVec.ofNat 64 (simdLdStSingleWidth scale size).bytes +
                  BitVec.ofNat 64 (simdLdStSingleWidth scale size).bytes +
                  BitVec.ofNat 64 (simdLdStSingleWidth scale size).bytes) =
                s₂.mem.readSized (simdLdStSingleWidth scale size) false
                (s₂.readReg64 rn + BitVec.ofNat 64 (simdLdStSingleWidth scale size).bytes +
                  BitVec.ofNat 64 (simdLdStSingleWidth scale size).bytes +
                  BitVec.ofNat 64 (simdLdStSingleWidth scale size).bytes) := by
              rw [← hea, hsh3]; exact readSized_eq_of_span _ false (span_shift (by omega) hspan)
            exact hfinish (outAgree_writeVReg128 (outAgree_writeVReg128 (outAgree_writeVReg128
              (outAgree_writeVReg128 hrefl (by rw [hv0, he0])) (by rw [hv1, he1]))
              (by rw [hv2, he2])) (by rw [hv3, he3]))

private theorem nonDit_simdLdSt1Multi {s₁ s₂ : State}
    (isLoad q : Bool) (size : BitVec 2) (nregs : Nat) (rn : Reg) (postIdx : Bool) (rm vt : VReg)
    (hrefl : NonDitOutAgree s₁ s₂ s₁ s₂)
    (hbase : instEffectsBase s₁
               (execInstPure (.simdLdSt1Multi isLoad q size nregs rn postIdx rm vt) s₁)
               (.simdLdSt1Multi isLoad q size nregs rn postIdx rm vt) =
             instEffectsBase s₂
               (execInstPure (.simdLdSt1Multi isLoad q size nregs rn postIdx rm vt) s₂)
               (.simdLdSt1Multi isLoad q size nregs rn postIdx rm vt))
    (hvals : nonDitDataVals s₁
               (execInstPure (.simdLdSt1Multi isLoad q size nregs rn postIdx rm vt) s₁)
               (.simdLdSt1Multi isLoad q size nregs rn postIdx rm vt)
               (instEffectsBase s₁
                 (execInstPure (.simdLdSt1Multi isLoad q size nregs rn postIdx rm vt) s₁)
                 (.simdLdSt1Multi isLoad q size nregs rn postIdx rm vt)) =
             nonDitDataVals s₂
               (execInstPure (.simdLdSt1Multi isLoad q size nregs rn postIdx rm vt) s₂)
               (.simdLdSt1Multi isLoad q size nregs rn postIdx rm vt)
               (instEffectsBase s₂
                 (execInstPure (.simdLdSt1Multi isLoad q size nregs rn postIdx rm vt) s₂)
                 (.simdLdSt1Multi isLoad q size nregs rn postIdx rm vt))) :
    NonDitOutAgree s₁ s₂
      (execInstPure (.simdLdSt1Multi isLoad q size nregs rn postIdx rm vt) s₁)
      (execInstPure (.simdLdSt1Multi isLoad q size nregs rn postIdx rm vt) s₂) := by
  dsimp only [instEffectsBase] at hbase hvals
  dsimp only [nonDitDataVals] at hvals
  have ⟨hpost, hmw⟩ := List.append_inj hvals (postIdxRegVals_length_eq s₁ s₂ postIdx rm)
  dsimp only [execInstPure]
  cases hsp₁ : checkRegSPAligned s₁ rn <;> cases hsp₂ : checkRegSPAligned s₂ rn <;>
    simp only [hsp₁, hsp₂, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbase hmw ⊢
  · exact outAgree_setStatus_exc _ _ hrefl
  · cases isLoad
    · cases hcw₂ : s₂.mem.canWrite (s₂.readReg64 rn) (nregs * (SimdMemSize.ofQ q).bytes) <;>
        simp only [hcw₂, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbase ⊢
      · exact outAgree_setStatus_exc _ _ hrefl
      · cases hbase
    · cases hcr₂ : s₂.mem.canRead (s₂.readReg64 rn) (nregs * (SimdMemSize.ofQ q).bytes) <;>
        simp only [hcr₂, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbase ⊢
      · exact outAgree_setStatus_exc _ _ hrefl
      · cases hbase
  · cases isLoad
    · cases hcw₁ : s₁.mem.canWrite (s₁.readReg64 rn) (nregs * (SimdMemSize.ofQ q).bytes) <;>
        simp only [hcw₁, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbase ⊢
      · exact outAgree_setStatus_exc _ _ hrefl
      · cases hbase
    · cases hcr₁ : s₁.mem.canRead (s₁.readReg64 rn) (nregs * (SimdMemSize.ofQ q).bytes) <;>
        simp only [hcr₁, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbase ⊢
      · exact outAgree_setStatus_exc _ _ hrefl
      · cases hbase
  · cases isLoad
    · cases hcw₁ : s₁.mem.canWrite (s₁.readReg64 rn) (nregs * (SimdMemSize.ofQ q).bytes) <;>
        cases hcw₂ : s₂.mem.canWrite (s₂.readReg64 rn) (nregs * (SimdMemSize.ofQ q).bytes) <;>
        simp only [hcw₁, hcw₂, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbase hmw ⊢
      · exact outAgree_setStatus_exc _ _ hrefl
      · cases hbase
      · cases hbase
      · have hea : s₁.readReg64 rn = s₂.readReg64 rn := by
          have := (List.cons.inj hbase).1; injection this
        rw [← hea] at hmw
        have hspan := (memDataWords_elim hmw).2 _ _ (List.Mem.head _)
        have hmem₁ : (execInstPure (.simdLdSt1Multi false q size nregs rn postIdx rm vt) s₁).mem =
            simdStoreRegs (SimdMemSize.ofQ q) s₁.readVReg128 nregs vt (s₁.readReg64 rn) s₁.mem := by
          simp only [execInstPure, hsp₁, hcw₁, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          cases postIdx <;> rfl
        have hmem₂ : (execInstPure (.simdLdSt1Multi false q size nregs rn postIdx rm vt) s₂).mem =
            simdStoreRegs (SimdMemSize.ofQ q) s₂.readVReg128 nregs vt (s₂.readReg64 rn) s₂.mem := by
          simp only [execInstPure, hsp₂, hcw₂, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          cases postIdx <;> rfl
        rw [hmem₁, hmem₂] at hspan
        have hm := mem_agree_of_write_span s₁.mem s₂.mem hspan
          (fun a hn => simdStoreRegs_read8_outside _ _ _ _ _ _ _ hn)
          (fun a hn => simdStoreRegs_read8_outside _ _ _ _ _ _ _ (by rw [← hea]; exact hn))
        cases hp : postIdx
        · exact outAgree_advancePC (outAgree_setMem hrefl hm)
        · have hinc := postIdxRegVals_inc_eq (immStep := BitVec.ofNat 64 (nregs * (SimdMemSize.ofQ q).bytes)) hp hpost
          exact outAgree_advancePC (outAgree_writeReg64 (outAgree_setMem hrefl hm) (by rw [hea, hinc]))
    · cases hcr₁ : s₁.mem.canRead (s₁.readReg64 rn) (nregs * (SimdMemSize.ofQ q).bytes) <;>
        cases hcr₂ : s₂.mem.canRead (s₂.readReg64 rn) (nregs * (SimdMemSize.ofQ q).bytes) <;>
        simp only [hcr₁, hcr₂, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbase hmw ⊢
      · exact outAgree_setStatus_exc _ _ hrefl
      · cases hbase
      · cases hbase
      · have hea : s₁.readReg64 rn = s₂.readReg64 rn := by
          have := (List.cons.inj hbase).1; injection this
        rw [← hea] at hmw
        have hspan := (memDataWords_elim hmw).1 _ _ (List.Mem.head _)
        have hld : NonDitOutAgree s₁ s₂
            (simdLoadRegs (SimdMemSize.ofQ q) s₁.mem nregs vt (s₁.readReg64 rn) s₁)
            (simdLoadRegs (SimdMemSize.ofQ q) s₂.mem nregs vt (s₂.readReg64 rn) s₂) := by
          rw [← hea]; exact simdLoadRegs_outAgree _ nregs vt _ hrefl hspan
        cases hp : postIdx
        · exact outAgree_advancePC hld
        · have hinc := postIdxRegVals_inc_eq (immStep := BitVec.ofNat 64 (nregs * (SimdMemSize.ofQ q).bytes)) hp hpost
          exact outAgree_advancePC (outAgree_writeReg64 hld (by rw [hea, hinc]))

private theorem nonDit_simdLdStMulti {s₁ s₂ : State}
    (isLoad q : Bool) (size : BitVec 2) (selem : Nat) (rn : Reg) (postIdx : Bool) (rm vt : VReg)
    (hrefl : NonDitOutAgree s₁ s₂ s₁ s₂)
    (hbase : instEffectsBase s₁
               (execInstPure (.simdLdStMulti isLoad q size selem rn postIdx rm vt) s₁)
               (.simdLdStMulti isLoad q size selem rn postIdx rm vt) =
             instEffectsBase s₂
               (execInstPure (.simdLdStMulti isLoad q size selem rn postIdx rm vt) s₂)
               (.simdLdStMulti isLoad q size selem rn postIdx rm vt))
    (hvals : nonDitDataVals s₁
               (execInstPure (.simdLdStMulti isLoad q size selem rn postIdx rm vt) s₁)
               (.simdLdStMulti isLoad q size selem rn postIdx rm vt)
               (instEffectsBase s₁
                 (execInstPure (.simdLdStMulti isLoad q size selem rn postIdx rm vt) s₁)
                 (.simdLdStMulti isLoad q size selem rn postIdx rm vt)) =
             nonDitDataVals s₂
               (execInstPure (.simdLdStMulti isLoad q size selem rn postIdx rm vt) s₂)
               (.simdLdStMulti isLoad q size selem rn postIdx rm vt)
               (instEffectsBase s₂
                 (execInstPure (.simdLdStMulti isLoad q size selem rn postIdx rm vt) s₂)
                 (.simdLdStMulti isLoad q size selem rn postIdx rm vt))) :
    NonDitOutAgree s₁ s₂
      (execInstPure (.simdLdStMulti isLoad q size selem rn postIdx rm vt) s₁)
      (execInstPure (.simdLdStMulti isLoad q size selem rn postIdx rm vt) s₂) := by
  dsimp only [instEffectsBase] at hbase hvals
  dsimp only [nonDitDataVals] at hvals
  have ⟨hpost, hmw⟩ := List.append_inj hvals (postIdxRegVals_length_eq s₁ s₂ postIdx rm)
  dsimp only [execInstPure]
  cases hv : ((size == 3#2 && !q) || !(selem == 2 || selem == 3 || selem == 4))
  · have hse : selem = 2 ∨ selem = 3 ∨ selem = 4 := by
      have h2 : (selem == 2 || selem == 3 || selem == 4) = true := by
        cases h1 : (size == 3#2 && !q) <;> cases h3 : (selem == 2 || selem == 3 || selem == 4) <;>
          simp [h1, h3] at hv ⊢
      simp only [Bool.or_eq_true, beq_iff_eq] at h2
      rcases h2 with (rfl | rfl) | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    simp only [hv, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at hbase hmw ⊢
    cases hsp₁ : checkRegSPAligned s₁ rn <;> cases hsp₂ : checkRegSPAligned s₂ rn <;>
      simp only [hsp₁, hsp₂, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbase hmw ⊢
    · exact outAgree_setStatus_exc _ _ hrefl
    · cases isLoad
      · cases hcw₂ : s₂.mem.canWrite (s₂.readReg64 rn) (selem * (SimdMemSize.ofQ q).bytes) <;>
          simp only [hcw₂, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbase ⊢
        · exact outAgree_setStatus_exc _ _ hrefl
        · cases hbase
      · cases hcr₂ : s₂.mem.canRead (s₂.readReg64 rn) (selem * (SimdMemSize.ofQ q).bytes) <;>
          simp only [hcr₂, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbase ⊢
        · exact outAgree_setStatus_exc _ _ hrefl
        · cases hbase
    · cases isLoad
      · cases hcw₁ : s₁.mem.canWrite (s₁.readReg64 rn) (selem * (SimdMemSize.ofQ q).bytes) <;>
          simp only [hcw₁, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbase ⊢
        · exact outAgree_setStatus_exc _ _ hrefl
        · cases hbase
      · cases hcr₁ : s₁.mem.canRead (s₁.readReg64 rn) (selem * (SimdMemSize.ofQ q).bytes) <;>
          simp only [hcr₁, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbase ⊢
        · exact outAgree_setStatus_exc _ _ hrefl
        · cases hbase
    · cases isLoad
      · cases hcw₁ : s₁.mem.canWrite (s₁.readReg64 rn) (selem * (SimdMemSize.ofQ q).bytes) <;>
          cases hcw₂ : s₂.mem.canWrite (s₂.readReg64 rn) (selem * (SimdMemSize.ofQ q).bytes) <;>
          simp only [hcw₁, hcw₂, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbase hmw ⊢
        · exact outAgree_setStatus_exc _ _ hrefl
        · cases hbase
        · cases hbase
        · have hea : s₁.readReg64 rn = s₂.readReg64 rn := by
            have := (List.cons.inj hbase).1; injection this
          rw [← hea] at hmw
          have hspan := (memDataWords_elim hmw).2 _ _ (List.Mem.head _)
          have hmem₁ : (execInstPure (.simdLdStMulti false q size selem rn postIdx rm vt) s₁).mem =
              simdStoreRegs (SimdMemSize.ofQ q) (simdInterleaveChunk q size selem vt s₁.readVReg128) selem vt (s₁.readReg64 rn) s₁.mem := by
            simp only [execInstPure, hv, hsp₁, hcw₁, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            cases postIdx <;> rfl
          have hmem₂ : (execInstPure (.simdLdStMulti false q size selem rn postIdx rm vt) s₂).mem =
              simdStoreRegs (SimdMemSize.ofQ q) (simdInterleaveChunk q size selem vt s₂.readVReg128) selem vt (s₂.readReg64 rn) s₂.mem := by
            simp only [execInstPure, hv, hsp₂, hcw₂, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            cases postIdx <;> rfl
          rw [hmem₁, hmem₂] at hspan
          have hm := mem_agree_of_write_span s₁.mem s₂.mem hspan
            (fun a hn => simdStoreRegs_read8_outside _ _ _ _ _ _ _ hn)
            (fun a hn => simdStoreRegs_read8_outside _ _ _ _ _ _ _ (by rw [← hea]; exact hn))
          cases hp : postIdx
          · exact outAgree_advancePC (outAgree_setMem hrefl hm)
          · have hinc := postIdxRegVals_inc_eq (immStep := BitVec.ofNat 64 (selem * (SimdMemSize.ofQ q).bytes)) hp hpost
            exact outAgree_advancePC (outAgree_writeReg64 (outAgree_setMem hrefl hm) (by rw [hea, hinc]))
      · cases hcr₁ : s₁.mem.canRead (s₁.readReg64 rn) (selem * (SimdMemSize.ofQ q).bytes) <;>
          cases hcr₂ : s₂.mem.canRead (s₂.readReg64 rn) (selem * (SimdMemSize.ofQ q).bytes) <;>
          simp only [hcr₁, hcr₂, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbase hmw ⊢
        · exact outAgree_setStatus_exc _ _ hrefl
        · cases hbase
        · cases hbase
        · have hea : s₁.readReg64 rn = s₂.readReg64 rn := by
            have := (List.cons.inj hbase).1; injection this
          rw [← hea] at hmw
          have hspan := (memDataWords_elim hmw).1 _ _ (List.Mem.head _)
          have hsh2 : ∀ (ea : BitVec 64) (k : Nat),
              ea + BitVec.ofNat 64 k + BitVec.ofNat 64 k = ea + BitVec.ofNat 64 (2 * k) := by
            intro ea k; rw [BitVec.add_assoc, ← BitVec.ofNat_add, show k + k = 2 * k by omega]
          have hsh3 : ∀ (ea : BitVec 64) (k : Nat),
              ea + BitVec.ofNat 64 k + BitVec.ofNat 64 k + BitVec.ofNat 64 k = ea + BitVec.ofNat 64 (3 * k) := by
            intro ea k
            rw [BitVec.add_assoc ea, ← BitVec.ofNat_add, BitVec.add_assoc ea, ← BitVec.ofNat_add,
                show k + k + k = 3 * k by omega]
          have hfinish : ∀ {t₁ t₂ : State}, NonDitOutAgree s₁ s₂ t₁ t₂ →
              NonDitOutAgree s₁ s₂
                (if postIdx = true then (t₁.writeReg64 rn (s₁.readReg64 rn +
                    if rm == 31#5 then BitVec.ofNat 64 (selem * (SimdMemSize.ofQ q).bytes)
                    else s₁.readReg64 (Reg.fromZRBits rm))).advancePC
                  else t₁.advancePC)
                (if postIdx = true then (t₂.writeReg64 rn (s₂.readReg64 rn +
                    if rm == 31#5 then BitVec.ofNat 64 (selem * (SimdMemSize.ofQ q).bytes)
                    else s₂.readReg64 (Reg.fromZRBits rm))).advancePC
                  else t₂.advancePC) := by
            intro t₁ t₂ ht
            cases hp : postIdx
            · exact outAgree_advancePC ht
            · have hinc := postIdxRegVals_inc_eq (immStep := BitVec.ofNat 64 (selem * (SimdMemSize.ofQ q).bytes)) hp hpost
              exact outAgree_advancePC (outAgree_writeReg64 ht (by rw [hea, hinc]))
          rcases hse with rfl | rfl | rfl
          · have hc0 : s₁.mem.readSimdSized (SimdMemSize.ofQ q) (s₁.readReg64 rn) =
                s₂.mem.readSimdSized (SimdMemSize.ofQ q) (s₂.readReg64 rn) := by
              rw [← hea]; exact readSimdSized_eq_of_span _ (span_mono (by omega) hspan)
            have hc1 : s₁.mem.readSimdSized (SimdMemSize.ofQ q)
                (s₁.readReg64 rn + BitVec.ofNat 64 (SimdMemSize.ofQ q).bytes) =
                s₂.mem.readSimdSized (SimdMemSize.ofQ q)
                (s₂.readReg64 rn + BitVec.ofNat 64 (SimdMemSize.ofQ q).bytes) := by
              rw [← hea]; exact readSimdSized_eq_of_span _ (span_shift (by omega) hspan)
            exact hfinish (outAgree_writeVReg128 (outAgree_writeVReg128 hrefl (by simp [hc0, hc1])) (by simp [hc0, hc1]))
          · have hc0 : s₁.mem.readSimdSized (SimdMemSize.ofQ q) (s₁.readReg64 rn) =
                s₂.mem.readSimdSized (SimdMemSize.ofQ q) (s₂.readReg64 rn) := by
              rw [← hea]; exact readSimdSized_eq_of_span _ (span_mono (by omega) hspan)
            have hc1 : s₁.mem.readSimdSized (SimdMemSize.ofQ q)
                (s₁.readReg64 rn + BitVec.ofNat 64 (SimdMemSize.ofQ q).bytes) =
                s₂.mem.readSimdSized (SimdMemSize.ofQ q)
                (s₂.readReg64 rn + BitVec.ofNat 64 (SimdMemSize.ofQ q).bytes) := by
              rw [← hea]; exact readSimdSized_eq_of_span _ (span_shift (by omega) hspan)
            have hc2 : s₁.mem.readSimdSized (SimdMemSize.ofQ q)
                (s₁.readReg64 rn + BitVec.ofNat 64 (SimdMemSize.ofQ q).bytes +
                  BitVec.ofNat 64 (SimdMemSize.ofQ q).bytes) =
                s₂.mem.readSimdSized (SimdMemSize.ofQ q)
                (s₂.readReg64 rn + BitVec.ofNat 64 (SimdMemSize.ofQ q).bytes +
                  BitVec.ofNat 64 (SimdMemSize.ofQ q).bytes) := by
              rw [← hea, hsh2]; exact readSimdSized_eq_of_span _ (span_shift (by omega) hspan)
            exact hfinish (outAgree_writeVReg128 (outAgree_writeVReg128 (outAgree_writeVReg128 hrefl
              (by simp [hc0, hc1, hc2])) (by simp [hc0, hc1, hc2])) (by simp [hc0, hc1, hc2]))
          · have hc0 : s₁.mem.readSimdSized (SimdMemSize.ofQ q) (s₁.readReg64 rn) =
                s₂.mem.readSimdSized (SimdMemSize.ofQ q) (s₂.readReg64 rn) := by
              rw [← hea]; exact readSimdSized_eq_of_span _ (span_mono (by omega) hspan)
            have hc1 : s₁.mem.readSimdSized (SimdMemSize.ofQ q)
                (s₁.readReg64 rn + BitVec.ofNat 64 (SimdMemSize.ofQ q).bytes) =
                s₂.mem.readSimdSized (SimdMemSize.ofQ q)
                (s₂.readReg64 rn + BitVec.ofNat 64 (SimdMemSize.ofQ q).bytes) := by
              rw [← hea]; exact readSimdSized_eq_of_span _ (span_shift (by omega) hspan)
            have hc2 : s₁.mem.readSimdSized (SimdMemSize.ofQ q)
                (s₁.readReg64 rn + BitVec.ofNat 64 (SimdMemSize.ofQ q).bytes +
                  BitVec.ofNat 64 (SimdMemSize.ofQ q).bytes) =
                s₂.mem.readSimdSized (SimdMemSize.ofQ q)
                (s₂.readReg64 rn + BitVec.ofNat 64 (SimdMemSize.ofQ q).bytes +
                  BitVec.ofNat 64 (SimdMemSize.ofQ q).bytes) := by
              rw [← hea, hsh2]; exact readSimdSized_eq_of_span _ (span_shift (by omega) hspan)
            have hc3 : s₁.mem.readSimdSized (SimdMemSize.ofQ q)
                (s₁.readReg64 rn + BitVec.ofNat 64 (SimdMemSize.ofQ q).bytes +
                  BitVec.ofNat 64 (SimdMemSize.ofQ q).bytes +
                  BitVec.ofNat 64 (SimdMemSize.ofQ q).bytes) =
                s₂.mem.readSimdSized (SimdMemSize.ofQ q)
                (s₂.readReg64 rn + BitVec.ofNat 64 (SimdMemSize.ofQ q).bytes +
                  BitVec.ofNat 64 (SimdMemSize.ofQ q).bytes +
                  BitVec.ofNat 64 (SimdMemSize.ofQ q).bytes) := by
              rw [← hea, hsh3]; exact readSimdSized_eq_of_span _ (span_shift (by omega) hspan)
            exact hfinish (outAgree_writeVReg128 (outAgree_writeVReg128 (outAgree_writeVReg128
              (outAgree_writeVReg128 hrefl (by rw [hc0, hc1, hc2, hc3])) (by rw [hc0, hc1, hc2, hc3]))
              (by rw [hc0, hc1, hc2, hc3])) (by rw [hc0, hc1, hc2, hc3]))
  · simp only [↓reduceIte]
    exact outAgree_setStatus hrefl rfl

private theorem nonDit_simdLd1r {s₁ s₂ : State}
    (q : Bool) (size : BitVec 2) (rn : Reg) (postIdx : Bool) (rm vt : VReg)
    (hrefl : NonDitOutAgree s₁ s₂ s₁ s₂)
    (hbase : instEffectsBase s₁ (execInstPure (.simdLd1r q size rn postIdx rm vt) s₁) (.simdLd1r q size rn postIdx rm vt) =
             instEffectsBase s₂ (execInstPure (.simdLd1r q size rn postIdx rm vt) s₂) (.simdLd1r q size rn postIdx rm vt))
    (hvals : nonDitDataVals s₁ (execInstPure (.simdLd1r q size rn postIdx rm vt) s₁) (.simdLd1r q size rn postIdx rm vt)
               (instEffectsBase s₁ (execInstPure (.simdLd1r q size rn postIdx rm vt) s₁) (.simdLd1r q size rn postIdx rm vt)) =
             nonDitDataVals s₂ (execInstPure (.simdLd1r q size rn postIdx rm vt) s₂) (.simdLd1r q size rn postIdx rm vt)
               (instEffectsBase s₂ (execInstPure (.simdLd1r q size rn postIdx rm vt) s₂) (.simdLd1r q size rn postIdx rm vt))) :
    NonDitOutAgree s₁ s₂
      (execInstPure (.simdLd1r q size rn postIdx rm vt) s₁)
      (execInstPure (.simdLd1r q size rn postIdx rm vt) s₂) := by
  dsimp only [instEffectsBase] at hbase hvals
  dsimp only [nonDitDataVals] at hvals
  have ⟨hpost, hmw⟩ := List.append_inj hvals (postIdxRegVals_length_eq s₁ s₂ postIdx rm)
  dsimp only [execInstPure]
  cases hsp₁ : checkRegSPAligned s₁ rn <;> cases hsp₂ : checkRegSPAligned s₂ rn <;>
    simp only [hsp₁, hsp₂, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbase hmw ⊢
  · exact outAgree_setStatus_exc _ _ hrefl
  · cases hcr₂ : s₂.mem.canRead (s₂.readReg64 rn) (MemWidth.ofBits size).bytes <;>
      simp only [hcr₂, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbase ⊢
    · exact outAgree_setStatus_exc _ _ hrefl
    · cases hbase
  · cases hcr₁ : s₁.mem.canRead (s₁.readReg64 rn) (MemWidth.ofBits size).bytes <;>
      simp only [hcr₁, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbase ⊢
    · exact outAgree_setStatus_exc _ _ hrefl
    · cases hbase
  · cases hcr₁ : s₁.mem.canRead (s₁.readReg64 rn) (MemWidth.ofBits size).bytes <;>
      cases hcr₂ : s₂.mem.canRead (s₂.readReg64 rn) (MemWidth.ofBits size).bytes <;>
      simp only [hcr₁, hcr₂, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbase hmw ⊢
    · exact outAgree_setStatus_exc _ _ hrefl
    · cases hbase
    · cases hbase
    · have hea : s₁.readReg64 rn = s₂.readReg64 rn := by
        have := (List.cons.inj hbase).1; injection this
      rw [← hea] at hmw
      have hspan := (memDataWords_elim hmw).1 _ _ (List.Mem.head _)
      have helem : s₁.mem.readSized (MemWidth.ofBits size) false (s₁.readReg64 rn) =
          s₂.mem.readSized (MemWidth.ofBits size) false (s₂.readReg64 rn) := by
        rw [← hea]; exact readSized_eq_of_span _ false hspan
      cases hp : postIdx
      · exact outAgree_advancePC (outAgree_writeVReg128 hrefl (by rw [helem]))
      · have hinc := postIdxRegVals_inc_eq (immStep := BitVec.ofNat 64 (MemWidth.ofBits size).bytes) hp hpost
        exact outAgree_advancePC (outAgree_writeReg64
          (outAgree_writeVReg128 hrefl (by rw [helem])) (by rw [hea, hinc]))

private theorem nonDit_simdLd2r {s₁ s₂ : State}
    (q : Bool) (size : BitVec 2) (rn : Reg) (postIdx : Bool) (rm vt : VReg)
    (hrefl : NonDitOutAgree s₁ s₂ s₁ s₂)
    (hbase : instEffectsBase s₁ (execInstPure (.simdLd2r q size rn postIdx rm vt) s₁) (.simdLd2r q size rn postIdx rm vt) =
             instEffectsBase s₂ (execInstPure (.simdLd2r q size rn postIdx rm vt) s₂) (.simdLd2r q size rn postIdx rm vt))
    (hvals : nonDitDataVals s₁ (execInstPure (.simdLd2r q size rn postIdx rm vt) s₁) (.simdLd2r q size rn postIdx rm vt)
               (instEffectsBase s₁ (execInstPure (.simdLd2r q size rn postIdx rm vt) s₁) (.simdLd2r q size rn postIdx rm vt)) =
             nonDitDataVals s₂ (execInstPure (.simdLd2r q size rn postIdx rm vt) s₂) (.simdLd2r q size rn postIdx rm vt)
               (instEffectsBase s₂ (execInstPure (.simdLd2r q size rn postIdx rm vt) s₂) (.simdLd2r q size rn postIdx rm vt))) :
    NonDitOutAgree s₁ s₂
      (execInstPure (.simdLd2r q size rn postIdx rm vt) s₁)
      (execInstPure (.simdLd2r q size rn postIdx rm vt) s₂) := by
  dsimp only [instEffectsBase] at hbase hvals
  dsimp only [nonDitDataVals] at hvals
  have ⟨hpost, hmw⟩ := List.append_inj hvals (postIdxRegVals_length_eq s₁ s₂ postIdx rm)
  dsimp only [execInstPure]
  cases hsp₁ : checkRegSPAligned s₁ rn <;> cases hsp₂ : checkRegSPAligned s₂ rn <;>
    simp only [hsp₁, hsp₂, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbase hmw ⊢
  · exact outAgree_setStatus_exc _ _ hrefl
  · cases hcr₂ : s₂.mem.canRead (s₂.readReg64 rn) (2 * (MemWidth.ofBits size).bytes) <;>
      simp only [hcr₂, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbase ⊢
    · exact outAgree_setStatus_exc _ _ hrefl
    · cases hbase
  · cases hcr₁ : s₁.mem.canRead (s₁.readReg64 rn) (2 * (MemWidth.ofBits size).bytes) <;>
      simp only [hcr₁, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbase ⊢
    · exact outAgree_setStatus_exc _ _ hrefl
    · cases hbase
  · cases hcr₁ : s₁.mem.canRead (s₁.readReg64 rn) (2 * (MemWidth.ofBits size).bytes) <;>
      cases hcr₂ : s₂.mem.canRead (s₂.readReg64 rn) (2 * (MemWidth.ofBits size).bytes) <;>
      simp only [hcr₁, hcr₂, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbase hmw ⊢
    · exact outAgree_setStatus_exc _ _ hrefl
    · cases hbase
    · cases hbase
    · have hea : s₁.readReg64 rn = s₂.readReg64 rn := by
        have := (List.cons.inj hbase).1; injection this
      rw [← hea] at hmw
      have hspan := (memDataWords_elim hmw).1 _ _ (List.Mem.head _)
      have hspan0 : ∀ a, InSpan (s₁.readReg64 rn + 0#64) (MemWidth.ofBits size).bytes a →
          s₁.mem.read8 a = s₂.mem.read8 a := by
        simpa [BitVec.add_zero] using span_mono (m := (MemWidth.ofBits size).bytes) (by omega) hspan
      have he0 : s₁.mem.readSized (MemWidth.ofBits size) false (s₁.readReg64 rn + 0#64) =
          s₂.mem.readSized (MemWidth.ofBits size) false (s₂.readReg64 rn + 0#64) := by
        rw [← hea]; exact readSized_eq_of_span _ false hspan0
      have he1 : s₁.mem.readSized (MemWidth.ofBits size) false (s₁.readReg64 rn + BitVec.ofNat 64 (MemWidth.ofBits size).bytes) =
          s₂.mem.readSized (MemWidth.ofBits size) false (s₂.readReg64 rn + BitVec.ofNat 64 (MemWidth.ofBits size).bytes) := by
        rw [← hea]; exact readSized_eq_of_span _ false (span_shift (by omega) hspan)
      cases hp : postIdx
      · exact outAgree_advancePC (outAgree_writeVReg128 (outAgree_writeVReg128 hrefl (by rw [he0])) (by rw [he1]))
      · have hinc := postIdxRegVals_inc_eq (immStep := BitVec.ofNat 64 (2 * (MemWidth.ofBits size).bytes)) hp hpost
        exact outAgree_advancePC (outAgree_writeReg64
          (outAgree_writeVReg128 (outAgree_writeVReg128 hrefl (by rw [he0])) (by rw [he1])) (by rw [hea, hinc]))

private theorem nonDit_simdLd3r {s₁ s₂ : State}
    (q : Bool) (size : BitVec 2) (rn : Reg) (postIdx : Bool) (rm vt : VReg)
    (hrefl : NonDitOutAgree s₁ s₂ s₁ s₂)
    (hbase : instEffectsBase s₁ (execInstPure (.simdLd3r q size rn postIdx rm vt) s₁) (.simdLd3r q size rn postIdx rm vt) =
             instEffectsBase s₂ (execInstPure (.simdLd3r q size rn postIdx rm vt) s₂) (.simdLd3r q size rn postIdx rm vt))
    (hvals : nonDitDataVals s₁ (execInstPure (.simdLd3r q size rn postIdx rm vt) s₁) (.simdLd3r q size rn postIdx rm vt)
               (instEffectsBase s₁ (execInstPure (.simdLd3r q size rn postIdx rm vt) s₁) (.simdLd3r q size rn postIdx rm vt)) =
             nonDitDataVals s₂ (execInstPure (.simdLd3r q size rn postIdx rm vt) s₂) (.simdLd3r q size rn postIdx rm vt)
               (instEffectsBase s₂ (execInstPure (.simdLd3r q size rn postIdx rm vt) s₂) (.simdLd3r q size rn postIdx rm vt))) :
    NonDitOutAgree s₁ s₂
      (execInstPure (.simdLd3r q size rn postIdx rm vt) s₁)
      (execInstPure (.simdLd3r q size rn postIdx rm vt) s₂) := by
  dsimp only [instEffectsBase] at hbase hvals
  dsimp only [nonDitDataVals] at hvals
  have ⟨hpost, hmw⟩ := List.append_inj hvals (postIdxRegVals_length_eq s₁ s₂ postIdx rm)
  dsimp only [execInstPure]
  cases hsp₁ : checkRegSPAligned s₁ rn <;> cases hsp₂ : checkRegSPAligned s₂ rn <;>
    simp only [hsp₁, hsp₂, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbase hmw ⊢
  · exact outAgree_setStatus_exc _ _ hrefl
  · cases hcr₂ : s₂.mem.canRead (s₂.readReg64 rn) (3 * (MemWidth.ofBits size).bytes) <;>
      simp only [hcr₂, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbase ⊢
    · exact outAgree_setStatus_exc _ _ hrefl
    · cases hbase
  · cases hcr₁ : s₁.mem.canRead (s₁.readReg64 rn) (3 * (MemWidth.ofBits size).bytes) <;>
      simp only [hcr₁, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbase ⊢
    · exact outAgree_setStatus_exc _ _ hrefl
    · cases hbase
  · cases hcr₁ : s₁.mem.canRead (s₁.readReg64 rn) (3 * (MemWidth.ofBits size).bytes) <;>
      cases hcr₂ : s₂.mem.canRead (s₂.readReg64 rn) (3 * (MemWidth.ofBits size).bytes) <;>
      simp only [hcr₁, hcr₂, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbase hmw ⊢
    · exact outAgree_setStatus_exc _ _ hrefl
    · cases hbase
    · cases hbase
    · have hea : s₁.readReg64 rn = s₂.readReg64 rn := by
        have := (List.cons.inj hbase).1; injection this
      rw [← hea] at hmw
      have hspan := (memDataWords_elim hmw).1 _ _ (List.Mem.head _)
      let step := BitVec.ofNat 64 (MemWidth.ofBits size).bytes
      have hsh2 : s₁.readReg64 rn + (step + step) = s₁.readReg64 rn + BitVec.ofNat 64 (2 * (MemWidth.ofBits size).bytes) := by
        dsimp only [step]
        rw [← BitVec.ofNat_add, show (MemWidth.ofBits size).bytes + (MemWidth.ofBits size).bytes = 2 * (MemWidth.ofBits size).bytes by omega]
      have hspan0 : ∀ a, InSpan (s₁.readReg64 rn + 0#64) (MemWidth.ofBits size).bytes a →
          s₁.mem.read8 a = s₂.mem.read8 a := by
        simpa [BitVec.add_zero] using span_mono (m := (MemWidth.ofBits size).bytes) (by omega) hspan
      have he0 : s₁.mem.readSized (MemWidth.ofBits size) false (s₁.readReg64 rn + 0#64) =
          s₂.mem.readSized (MemWidth.ofBits size) false (s₂.readReg64 rn + 0#64) := by
        rw [← hea]; exact readSized_eq_of_span _ false hspan0
      have he1 : s₁.mem.readSized (MemWidth.ofBits size) false (s₁.readReg64 rn + step) =
          s₂.mem.readSized (MemWidth.ofBits size) false (s₂.readReg64 rn + step) := by
        rw [← hea]; exact readSized_eq_of_span _ false (span_shift (by omega) hspan)
      have he2 : s₁.mem.readSized (MemWidth.ofBits size) false (s₁.readReg64 rn + (step + step)) =
          s₂.mem.readSized (MemWidth.ofBits size) false (s₂.readReg64 rn + (step + step)) := by
        rw [← hea, hsh2]; exact readSized_eq_of_span _ false (span_shift (by omega) hspan)
      cases hp : postIdx
      · exact outAgree_advancePC (outAgree_writeVReg128 (outAgree_writeVReg128
          (outAgree_writeVReg128 hrefl (by rw [he0])) (by rw [he1])) (by rw [he2]))
      · have hinc := postIdxRegVals_inc_eq (immStep := BitVec.ofNat 64 (3 * (MemWidth.ofBits size).bytes)) hp hpost
        exact outAgree_advancePC (outAgree_writeReg64
          (outAgree_writeVReg128 (outAgree_writeVReg128
            (outAgree_writeVReg128 hrefl (by rw [he0])) (by rw [he1])) (by rw [he2])) (by rw [hea, hinc]))

private theorem nonDit_simdLd4r {s₁ s₂ : State}
    (q : Bool) (size : BitVec 2) (rn : Reg) (postIdx : Bool) (rm vt : VReg)
    (hrefl : NonDitOutAgree s₁ s₂ s₁ s₂)
    (hbase : instEffectsBase s₁ (execInstPure (.simdLd4r q size rn postIdx rm vt) s₁) (.simdLd4r q size rn postIdx rm vt) =
             instEffectsBase s₂ (execInstPure (.simdLd4r q size rn postIdx rm vt) s₂) (.simdLd4r q size rn postIdx rm vt))
    (hvals : nonDitDataVals s₁ (execInstPure (.simdLd4r q size rn postIdx rm vt) s₁) (.simdLd4r q size rn postIdx rm vt)
               (instEffectsBase s₁ (execInstPure (.simdLd4r q size rn postIdx rm vt) s₁) (.simdLd4r q size rn postIdx rm vt)) =
             nonDitDataVals s₂ (execInstPure (.simdLd4r q size rn postIdx rm vt) s₂) (.simdLd4r q size rn postIdx rm vt)
               (instEffectsBase s₂ (execInstPure (.simdLd4r q size rn postIdx rm vt) s₂) (.simdLd4r q size rn postIdx rm vt))) :
    NonDitOutAgree s₁ s₂
      (execInstPure (.simdLd4r q size rn postIdx rm vt) s₁)
      (execInstPure (.simdLd4r q size rn postIdx rm vt) s₂) := by
  dsimp only [instEffectsBase] at hbase hvals
  dsimp only [nonDitDataVals] at hvals
  have ⟨hpost, hmw⟩ := List.append_inj hvals (postIdxRegVals_length_eq s₁ s₂ postIdx rm)
  dsimp only [execInstPure]
  cases hsp₁ : checkRegSPAligned s₁ rn <;> cases hsp₂ : checkRegSPAligned s₂ rn <;>
    simp only [hsp₁, hsp₂, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbase hmw ⊢
  · exact outAgree_setStatus_exc _ _ hrefl
  · cases hcr₂ : s₂.mem.canRead (s₂.readReg64 rn) (4 * (MemWidth.ofBits size).bytes) <;>
      simp only [hcr₂, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbase ⊢
    · exact outAgree_setStatus_exc _ _ hrefl
    · cases hbase
  · cases hcr₁ : s₁.mem.canRead (s₁.readReg64 rn) (4 * (MemWidth.ofBits size).bytes) <;>
      simp only [hcr₁, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbase ⊢
    · exact outAgree_setStatus_exc _ _ hrefl
    · cases hbase
  · cases hcr₁ : s₁.mem.canRead (s₁.readReg64 rn) (4 * (MemWidth.ofBits size).bytes) <;>
      cases hcr₂ : s₂.mem.canRead (s₂.readReg64 rn) (4 * (MemWidth.ofBits size).bytes) <;>
      simp only [hcr₁, hcr₂, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbase hmw ⊢
    · exact outAgree_setStatus_exc _ _ hrefl
    · cases hbase
    · cases hbase
    · have hea : s₁.readReg64 rn = s₂.readReg64 rn := by
        have := (List.cons.inj hbase).1; injection this
      rw [← hea] at hmw
      have hspan := (memDataWords_elim hmw).1 _ _ (List.Mem.head _)
      let step := BitVec.ofNat 64 (MemWidth.ofBits size).bytes
      have hsh2 : s₁.readReg64 rn + (step + step) = s₁.readReg64 rn + BitVec.ofNat 64 (2 * (MemWidth.ofBits size).bytes) := by
        dsimp only [step]
        rw [← BitVec.ofNat_add, show (MemWidth.ofBits size).bytes + (MemWidth.ofBits size).bytes = 2 * (MemWidth.ofBits size).bytes by omega]
      have hsh3 : s₁.readReg64 rn + (step + step + step) = s₁.readReg64 rn + BitVec.ofNat 64 (3 * (MemWidth.ofBits size).bytes) := by
        dsimp only [step]
        rw [← BitVec.ofNat_add, ← BitVec.ofNat_add,
            show (MemWidth.ofBits size).bytes + (MemWidth.ofBits size).bytes + (MemWidth.ofBits size).bytes =
              3 * (MemWidth.ofBits size).bytes by omega]
      have hspan0 : ∀ a, InSpan (s₁.readReg64 rn + 0#64) (MemWidth.ofBits size).bytes a →
          s₁.mem.read8 a = s₂.mem.read8 a := by
        simpa [BitVec.add_zero] using span_mono (m := (MemWidth.ofBits size).bytes) (by omega) hspan
      have he0 : s₁.mem.readSized (MemWidth.ofBits size) false (s₁.readReg64 rn + 0#64) =
          s₂.mem.readSized (MemWidth.ofBits size) false (s₂.readReg64 rn + 0#64) := by
        rw [← hea]; exact readSized_eq_of_span _ false hspan0
      have he1 : s₁.mem.readSized (MemWidth.ofBits size) false (s₁.readReg64 rn + step) =
          s₂.mem.readSized (MemWidth.ofBits size) false (s₂.readReg64 rn + step) := by
        rw [← hea]; exact readSized_eq_of_span _ false (span_shift (by omega) hspan)
      have he2 : s₁.mem.readSized (MemWidth.ofBits size) false (s₁.readReg64 rn + (step + step)) =
          s₂.mem.readSized (MemWidth.ofBits size) false (s₂.readReg64 rn + (step + step)) := by
        rw [← hea, hsh2]; exact readSized_eq_of_span _ false (span_shift (by omega) hspan)
      have he3 : s₁.mem.readSized (MemWidth.ofBits size) false (s₁.readReg64 rn + (step + step + step)) =
          s₂.mem.readSized (MemWidth.ofBits size) false (s₂.readReg64 rn + (step + step + step)) := by
        rw [← hea, hsh3]; exact readSized_eq_of_span _ false (span_shift (by omega) hspan)
      cases hp : postIdx
      · exact outAgree_advancePC (outAgree_writeVReg128 (outAgree_writeVReg128 (outAgree_writeVReg128
          (outAgree_writeVReg128 hrefl (by rw [he0])) (by rw [he1])) (by rw [he2])) (by rw [he3]))
      · have hinc := postIdxRegVals_inc_eq (immStep := BitVec.ofNat 64 (4 * (MemWidth.ofBits size).bytes)) hp hpost
        exact outAgree_advancePC (outAgree_writeReg64
          (outAgree_writeVReg128 (outAgree_writeVReg128 (outAgree_writeVReg128
            (outAgree_writeVReg128 hrefl (by rw [he0])) (by rw [he1])) (by rw [he2])) (by rw [he3])) (by rw [hea, hinc]))

/-! ### 4.5 AdvSIMD & Cryptographic Data-Processing -/

private theorem nonDit_simdImmShift {s₁ s₂ : State}
    (q op : Bool) (immh : BitVec 4) (immb : BitVec 3) (opc : BitVec 5) (rn rd : VReg)
    (hrefl : NonDitOutAgree s₁ s₂ s₁ s₂)
    (hnoVar : Effect.varTime ∉ instEffectsBase s₁
                (execInstPure (.simdImmShift q op immh immb opc rn rd) s₁)
                (.simdImmShift q op immh immb opc rn rd))
    (hvals : nonDitDataVals s₁
               (execInstPure (.simdImmShift q op immh immb opc rn rd) s₁)
               (.simdImmShift q op immh immb opc rn rd)
               (instEffectsBase s₁
                 (execInstPure (.simdImmShift q op immh immb opc rn rd) s₁)
                 (.simdImmShift q op immh immb opc rn rd)) =
             nonDitDataVals s₂
               (execInstPure (.simdImmShift q op immh immb opc rn rd) s₂)
               (.simdImmShift q op immh immb opc rn rd)
               (instEffectsBase s₂
                 (execInstPure (.simdImmShift q op immh immb opc rn rd) s₂)
                 (.simdImmShift q op immh immb opc rn rd))) :
    NonDitOutAgree s₁ s₂
      (execInstPure (.simdImmShift q op immh immb opc rn rd) s₁)
      (execInstPure (.simdImmShift q op immh immb opc rn rd) s₂) := by
  dsimp only [instEffectsBase] at hnoVar
  have hnotVT : (simdImmShiftOpTiming q op immh opc == .varTime) = false := by
    cases ht : (simdImmShiftOpTiming q op immh opc == .varTime)
    · rfl
    · simp [ht] at hnoVar
  dsimp only [nonDitDataVals] at hvals
  simp only [hnotVT, Bool.false_eq_true, ↓reduceIte] at hvals
  dsimp only [execInstPure]
  cases himm : (immh == 0#4)
  · simp only [himm, Bool.false_eq_true, ↓reduceIte] at hvals ⊢
    have ⟨hrnW, hrdW⟩ := List.append_inj hvals (by simp [vregWords_length])
    have hrn := vregWords_inj hrnW
    have hrd := vregWords_inj hrdW
    refine outAgree_ite _ (fun _ => outAgree_advancePC (outAgree_writeVReg128 hrefl (by simp only [hrn]))) (fun _ =>
      outAgree_ite _ (fun _ => outAgree_advancePC (outAgree_writeVReg128 hrefl (by simp only [hrn]))) (fun _ =>
      outAgree_ite _ (fun _ => outAgree_advancePC (outAgree_writeVReg128 hrefl (by simp only [hrn]))) (fun _ =>
      outAgree_ite _ (fun _ => outAgree_advancePC (outAgree_writeVReg128 hrefl (by simp only [hrn, hrd]))) (fun _ =>
        outAgree_applySimdSatResult hrefl (by simp only [hrn, hrd]) (by simp only [hrn])))))
  · simp only [himm, ↓reduceIte] at hvals ⊢
    have ho2 : opc.getLsbD 0 = false := by
      have ht : simdImmShiftOpTiming q op immh opc ≠ .varTime := by
        intro heq; rw [heq] at hnotVT; exact Bool.noConfusion hnotVT
      dsimp only [simdImmShiftOpTiming] at ht
      simp only [himm, ↓reduceIte] at ht
      have h0 : opc[0] = false := by
        cases h : opc[0]
        · rfl
        · simp [h] at ht
      exact (by decide : ∀ x : BitVec 5, x[0] = false → x.getLsbD 0 = false) opc h0
    simp only [ho2, Bool.false_eq_true, ↓reduceIte]
    cases hrmw : ((opc.extractLsb' 1 4 &&& 0b1001#4) == 0b0001#4 ||
                  (opc.extractLsb' 1 4 &&& 0b1101#4) == 0b1001#4)
    · refine outAgree_ite _ (fun _ => outAgree_advancePC (outAgree_writeVReg128 hrefl rfl)) (fun _ =>
        outAgree_ite _ (fun _ => outAgree_advancePC (outAgree_writeVReg128 hrefl rfl)) (fun _ =>
        outAgree_ite _ (fun _ => outAgree_advancePC (outAgree_writeVReg128 hrefl rfl)) (fun _ =>
        outAgree_ite _ (fun _ => outAgree_advancePC (outAgree_writeVReg128 hrefl rfl)) (fun _ =>
          outAgree_applySimdResult hrefl (evalSimdModImmExt_indep_vd ho2 hrmw _ _)))))
    · simp only [hrmw, ↓reduceIte] at hvals
      have hrd := vregWords_inj hvals
      refine outAgree_ite _ (fun _ => outAgree_advancePC (outAgree_writeVReg128 hrefl rfl)) (fun _ =>
        outAgree_ite _ (fun _ => outAgree_advancePC (outAgree_writeVReg128 hrefl rfl)) (fun _ =>
        outAgree_ite _ (fun _ => outAgree_advancePC (outAgree_writeVReg128 hrefl rfl)) (fun _ =>
        outAgree_ite _ (fun _ => outAgree_advancePC (outAgree_writeVReg128 hrefl rfl)) (fun _ =>
          outAgree_applySimdResult hrefl (by rw [hrd])))))

private theorem nonDit_simdInsDup {s₁ s₂ : State}
    (q op : Bool) (imm5 : BitVec 5) (imm4 : BitVec 4) (rn rd : VReg)
    (hrefl : NonDitOutAgree s₁ s₂ s₁ s₂)
    (hnoVar : Effect.varTime ∉ instEffectsBase s₁
                (execInstPure (.simdInsDup q op imm5 imm4 rn rd) s₁)
                (.simdInsDup q op imm5 imm4 rn rd))
    (hvals : nonDitDataVals s₁ (execInstPure (.simdInsDup q op imm5 imm4 rn rd) s₁)
               (.simdInsDup q op imm5 imm4 rn rd)
               (instEffectsBase s₁ (execInstPure (.simdInsDup q op imm5 imm4 rn rd) s₁)
                 (.simdInsDup q op imm5 imm4 rn rd)) =
             nonDitDataVals s₂ (execInstPure (.simdInsDup q op imm5 imm4 rn rd) s₂)
               (.simdInsDup q op imm5 imm4 rn rd)
               (instEffectsBase s₂ (execInstPure (.simdInsDup q op imm5 imm4 rn rd) s₂)
                 (.simdInsDup q op imm5 imm4 rn rd))) :
    NonDitOutAgree s₁ s₂
      (execInstPure (.simdInsDup q op imm5 imm4 rn rd) s₁)
      (execInstPure (.simdInsDup q op imm5 imm4 rn rd) s₂) := by
  dsimp only [instEffectsBase] at hnoVar
  have hv : simdInsDupIsValid q op imm5 imm4 = true := by
    cases h : simdInsDupIsValid q op imm5 imm4
    · simp [h] at hnoVar
    · rfl
  dsimp only [nonDitDataVals] at hvals
  simp only [hv, ↓reduceIte] at hvals
  have hlenPre : (if !op then [s₁.readReg64 (Reg.fromZRBits rn)] else []).length =
      (if !op then [s₂.readReg64 (Reg.fromZRBits rn)] else []).length := by
    cases op <;> rfl
  have ⟨hleft, hrdW⟩ := List.append_inj hvals (by
    simp only [List.length_append, hlenPre, vregWords_length])
  have ⟨hpre, hrnW⟩ := List.append_inj hleft hlenPre
  have hrn := vregWords_inj hrnW
  have hrd := vregWords_inj hrdW
  dsimp only [execInstPure]
  refine outAgree_ite _ (fun _ => outAgree_setStatus hrefl rfl) (fun _ =>
    outAgree_ite _ (fun hc => by
      have hop : op = false := by cases op <;> simp at hc ⊢
      simp only [hop, Bool.not_false, ↓reduceIte] at hpre
      have hgpr := (List.cons.inj hpre).1
      exact outAgree_advancePC (outAgree_writeVReg128 hrefl (by simp only [hgpr]))) (fun _ =>
    outAgree_ite _ (fun _ => outAgree_advancePC (outAgree_writeVReg128 hrefl (by simp only [hrn]))) (fun _ =>
    outAgree_ite _ (fun hc => by
      have hop : op = false := by cases op <;> simp at hc ⊢
      simp only [hop, Bool.not_false, ↓reduceIte] at hpre
      have hgpr := (List.cons.inj hpre).1
      exact outAgree_advancePC (outAgree_writeVReg128 hrefl (by simp only [hgpr, hrd]))) (fun _ =>
    outAgree_ite _ (fun _ => outAgree_advancePC (outAgree_writeReg hrefl (by simp only [hrn]))) (fun _ =>
    outAgree_ite _ (fun _ => outAgree_advancePC (outAgree_writeReg hrefl (by simp only [hrn]))) (fun _ =>
    outAgree_ite _ (fun _ => outAgree_advancePC (outAgree_writeVReg128 hrefl (by simp only [hrn, hrd]))) (fun _ =>
      outAgree_setStatus hrefl rfl)))))))

private theorem nonDit_simdThreeSame {s₁ s₂ : State}
    (q u : Bool) (size : BitVec 2) (rm : VReg) (opcode : BitVec 5) (rn rd : VReg)
    (hrefl : NonDitOutAgree s₁ s₂ s₁ s₂)
    (hnoVar : Effect.varTime ∉ instEffectsBase s₁
                (execInstPure (.simdThreeSame q u size rm opcode rn rd) s₁)
                (.simdThreeSame q u size rm opcode rn rd))
    (hvals : nonDitDataVals s₁
               (execInstPure (.simdThreeSame q u size rm opcode rn rd) s₁)
               (.simdThreeSame q u size rm opcode rn rd)
               (instEffectsBase s₁
                 (execInstPure (.simdThreeSame q u size rm opcode rn rd) s₁)
                 (.simdThreeSame q u size rm opcode rn rd)) =
             nonDitDataVals s₂
               (execInstPure (.simdThreeSame q u size rm opcode rn rd) s₂)
               (.simdThreeSame q u size rm opcode rn rd)
               (instEffectsBase s₂
                 (execInstPure (.simdThreeSame q u size rm opcode rn rd) s₂)
                 (.simdThreeSame q u size rm opcode rn rd))) :
    NonDitOutAgree s₁ s₂
      (execInstPure (.simdThreeSame q u size rm opcode rn rd) s₁)
      (execInstPure (.simdThreeSame q u size rm opcode rn rd) s₂) := by
  dsimp only [instEffectsBase] at hnoVar
  have hnotVT : (simdThreeSameOpTiming q u size opcode == .varTime) = false := by
    cases ht : (simdThreeSameOpTiming q u size opcode == .varTime)
    · rfl
    · simp [ht] at hnoVar
  dsimp only [nonDitDataVals] at hvals
  simp only [hnotVT, Bool.false_eq_true, ↓reduceIte] at hvals
  have ⟨hleft, hrdW⟩ := List.append_inj hvals (by simp [List.length_append, vregWords_length])
  have ⟨hrnW, hrmW⟩ := List.append_inj hleft (by simp [vregWords_length])
  have hrn := vregWords_inj hrnW
  have hrm := vregWords_inj hrmW
  have hrd := vregWords_inj hrdW
  dsimp only [execInstPure]
  refine outAgree_ite _ (fun _ => by
    cases u <;> cases size with
    | ofFin idx =>
      match idx with
      | ⟨0, _⟩ => exact outAgree_advancePC (outAgree_writeVReg128 hrefl (by simp only [hrn, hrm]))
      | ⟨1, _⟩ => exact outAgree_advancePC (outAgree_writeVReg128 hrefl (by simp only [hrn, hrm, hrd]))
      | ⟨2, _⟩ =>
        first
        | exact outAgree_advancePC (outAgree_writeVReg128 hrefl (by simp only [hrn, hrm]))
        | exact outAgree_applySimdSatResult hrefl (by simp only [hrn, hrm, hrd]) (by simp only [hrn, hrm])
      | ⟨3, _⟩ =>
        first
        | exact outAgree_advancePC (outAgree_writeVReg128 hrefl (by simp only [hrn, hrm]))
        | exact outAgree_applySimdSatResult hrefl (by simp only [hrn, hrm, hrd]) (by simp only [hrn, hrm])) (fun _ =>
    outAgree_ite _ (fun _ => outAgree_applySimdSatResult hrefl (by simp only [hrn, hrm, hrd]) (by simp only [hrn, hrm])) (fun _ =>
    outAgree_ite _ (fun _ => outAgree_advancePC (outAgree_writeVReg128 hrefl (by simp only [hrn, hrm]))) (fun _ =>
    outAgree_ite _ (fun _ => outAgree_advancePC (outAgree_writeVReg128 hrefl (by simp only [hrn, hrm]))) (fun _ =>
    outAgree_ite _ (fun _ => outAgree_advancePC (outAgree_writeVReg128 hrefl (by simp only [hrn, hrm]))) (fun _ =>
    outAgree_ite _ (fun _ => outAgree_advancePC (outAgree_writeVReg128 hrefl (by simp only [hrn, hrm]))) (fun _ =>
    outAgree_ite _ (fun _ => outAgree_advancePC (outAgree_writeVReg128 hrefl (by simp only [hrn, hrm]))) (fun _ =>
    outAgree_ite _ (fun _ => outAgree_advancePC (outAgree_writeVReg128 hrefl (by simp only [hrn, hrm]))) (fun _ =>
      outAgree_applySimdSatResult hrefl (by simp only [hrn, hrm, hrd]) (by simp only [hrn, hrm])))))))))

private theorem nonDit_simdTwoRegMisc {s₁ s₂ : State}
    (q u : Bool) (size : BitVec 2) (opcode : BitVec 5) (rn rd : VReg)
    (hrefl : NonDitOutAgree s₁ s₂ s₁ s₂)
    (hnoVar : Effect.varTime ∉ instEffectsBase s₁
                (execInstPure (.simdTwoRegMisc q u size opcode rn rd) s₁)
                (.simdTwoRegMisc q u size opcode rn rd))
    (hvals : nonDitDataVals s₁
               (execInstPure (.simdTwoRegMisc q u size opcode rn rd) s₁)
               (.simdTwoRegMisc q u size opcode rn rd)
               (instEffectsBase s₁
                 (execInstPure (.simdTwoRegMisc q u size opcode rn rd) s₁)
                 (.simdTwoRegMisc q u size opcode rn rd)) =
             nonDitDataVals s₂
               (execInstPure (.simdTwoRegMisc q u size opcode rn rd) s₂)
               (.simdTwoRegMisc q u size opcode rn rd)
               (instEffectsBase s₂
                 (execInstPure (.simdTwoRegMisc q u size opcode rn rd) s₂)
                 (.simdTwoRegMisc q u size opcode rn rd))) :
    NonDitOutAgree s₁ s₂
      (execInstPure (.simdTwoRegMisc q u size opcode rn rd) s₁)
      (execInstPure (.simdTwoRegMisc q u size opcode rn rd) s₂) := by
  dsimp only [instEffectsBase] at hnoVar
  have hnotVT : (simdTwoRegMiscOpTiming q u size opcode == .varTime) = false := by
    cases ht : (simdTwoRegMiscOpTiming q u size opcode == .varTime)
    · rfl
    · simp [ht] at hnoVar
  dsimp only [nonDitDataVals] at hvals
  simp only [hnotVT, Bool.false_eq_true, ↓reduceIte] at hvals
  have ⟨hrnW, hrdW⟩ := List.append_inj hvals (by simp [vregWords_length])
  have hrn := vregWords_inj hrnW
  have hrd := vregWords_inj hrdW
  dsimp only [execInstPure]
  repeat (first
    | exact outAgree_advancePC (outAgree_writeVReg128 hrefl (by simp only [hrn]))
    | exact outAgree_applySimdSatResult hrefl (by simp only [hrn, hrd]) (by simp only [hrn, hrd])
    | refine outAgree_ite _ (fun _ => ?_) (fun _ => ?_))

private theorem nonDit_simdAcrossLanes {s₁ s₂ : State}
    (q u : Bool) (size : BitVec 2) (opcode : BitVec 5) (rn rd : VReg)
    (hrefl : NonDitOutAgree s₁ s₂ s₁ s₂)
    (hnoVar : Effect.varTime ∉ instEffectsBase s₁
                (execInstPure (.simdAcrossLanes q u size opcode rn rd) s₁)
                (.simdAcrossLanes q u size opcode rn rd))
    (hvals : nonDitDataVals s₁
               (execInstPure (.simdAcrossLanes q u size opcode rn rd) s₁)
               (.simdAcrossLanes q u size opcode rn rd)
               (instEffectsBase s₁
                 (execInstPure (.simdAcrossLanes q u size opcode rn rd) s₁)
                 (.simdAcrossLanes q u size opcode rn rd)) =
             nonDitDataVals s₂
               (execInstPure (.simdAcrossLanes q u size opcode rn rd) s₂)
               (.simdAcrossLanes q u size opcode rn rd)
               (instEffectsBase s₂
                 (execInstPure (.simdAcrossLanes q u size opcode rn rd) s₂)
                 (.simdAcrossLanes q u size opcode rn rd))) :
    NonDitOutAgree s₁ s₂
      (execInstPure (.simdAcrossLanes q u size opcode rn rd) s₁)
      (execInstPure (.simdAcrossLanes q u size opcode rn rd) s₂) := by
  dsimp only [instEffectsBase] at hnoVar
  have hnotVT : (simdAcrossLanesOpTiming q u size opcode == .varTime) = false := by
    cases ht : (simdAcrossLanesOpTiming q u size opcode == .varTime)
    · rfl
    · simp [ht] at hnoVar
  dsimp only [nonDitDataVals] at hvals
  simp only [hnotVT, Bool.false_eq_true, ↓reduceIte] at hvals
  have hrn := vregWords_inj hvals
  dsimp only [execInstPure]
  repeat (first
    | exact outAgree_advancePC (outAgree_writeVReg128 hrefl (by simp only [hrn]))
    | exact outAgree_setStatus hrefl rfl
    | refine outAgree_ite _ (fun _ => ?_) (fun _ => ?_))

private theorem nonDit_simdTbl {s₁ s₂ : State}
    (q : Bool) (rm : VReg) (len : BitVec 2) (isTbx : Bool) (rn rd : VReg)
    (hrefl : NonDitOutAgree s₁ s₂ s₁ s₂)
    (hvals : nonDitDataVals s₁ (execInstPure (.simdTbl q rm len isTbx rn rd) s₁)
               (.simdTbl q rm len isTbx rn rd) [] =
             nonDitDataVals s₂ (execInstPure (.simdTbl q rm len isTbx rn rd) s₂)
               (.simdTbl q rm len isTbx rn rd) []) :
    NonDitOutAgree s₁ s₂
      (execInstPure (.simdTbl q rm len isTbx rn rd) s₁)
      (execInstPure (.simdTbl q rm len isTbx rn rd) s₂) := by
  dsimp only [nonDitDataVals] at hvals
  have hlenTbx : (if isTbx then vregWords s₁ rd else []).length =
      (if isTbx then vregWords s₂ rd else []).length := by cases isTbx <;> simp [vregWords_length]
  have ⟨hleft, htblW⟩ := List.append_inj hvals (by
    simp only [List.length_append, vregWords_length, hlenTbx])
  have ⟨hrmW, htbxW⟩ := List.append_inj hleft (by simp [vregWords_length])
  have hrm := vregWords_inj hrmW
  have htbl := list_range_vregWords_inj htblW
  dsimp only [execInstPure]
  refine outAgree_advancePC (outAgree_writeVReg128 hrefl ?_)
  congr 1; congr 1; congr 1; funext i acc
  rw [hrm]
  by_cases hlt : (((s₂.readVReg128 rm >>> (i * 8)) &&& 0xff#128).toNat < 16 * (len.toNat + 1))
  · simp only [hlt, ↓reduceIte]
    have hdiv : ((s₂.readVReg128 rm >>> (i * 8)) &&& 0xff#128).toNat / 16 < len.toNat + 1 := by omega
    rw [htbl _ hdiv]
  · simp only [hlt, ↓reduceIte]
    cases isTbx
    · rfl
    · simp only [↓reduceIte] at htbxW ⊢
      rw [vregWords_inj htbxW]

private theorem nonDit_simdElem {s₁ s₂ : State} (op : SimdElemInstr)
    (hrefl : NonDitOutAgree s₁ s₂ s₁ s₂)
    (hnoVar : Effect.varTime ∉ instEffectsBase s₁ (execInstPure (.simdElem op) s₁) (.simdElem op))
    (hvals : nonDitDataVals s₁ (execInstPure (.simdElem op) s₁) (.simdElem op)
               (instEffectsBase s₁ (execInstPure (.simdElem op) s₁) (.simdElem op)) =
             nonDitDataVals s₂ (execInstPure (.simdElem op) s₂) (.simdElem op)
               (instEffectsBase s₂ (execInstPure (.simdElem op) s₂) (.simdElem op))) :
    NonDitOutAgree s₁ s₂ (execInstPure (.simdElem op) s₁) (execInstPure (.simdElem op) s₂) := by
  cases op with
  | fp _ _ _ _ _ _ _ _ =>
    dsimp only [instEffectsBase, simdElemOpTiming] at hnoVar
    exact absurd (List.Mem.head _) hnoVar
  | int scalar q iop is32 index rm rn rd =>
    dsimp only [nonDitDataVals] at hvals
    have ⟨hleft, hrdW⟩ := List.append_inj hvals (by simp [List.length_append, vregWords_length])
    have ⟨hrnW, hrmW⟩ := List.append_inj hleft (by simp [vregWords_length])
    have hrn := vregWords_inj hrnW
    have hrm := vregWords_inj hrmW
    have hrd := vregWords_inj hrdW
    dsimp only [execInstPure, SimdElemInstr.regs]
    exact outAgree_applySimdSatResult hrefl (by rw [hrn, hrm, hrd]) (by rw [hrn, hrm, hrd])
  | dot q unsigned index rm rn rd =>
    dsimp only [nonDitDataVals] at hvals
    have ⟨hleft, hrdW⟩ := List.append_inj hvals (by simp [List.length_append, vregWords_length])
    have ⟨hrnW, hrmW⟩ := List.append_inj hleft (by simp [vregWords_length])
    have hrn := vregWords_inj hrnW
    have hrm := vregWords_inj hrmW
    have hrd := vregWords_inj hrdW
    dsimp only [execInstPure, SimdElemInstr.regs]
    exact outAgree_applySimdSatResult hrefl (by rw [hrn, hrm, hrd]) (by rw [hrn, hrm, hrd])

private theorem nonDit_simdScalar {s₁ s₂ : State} (op : SimdScalarInstr)
    (hrefl : NonDitOutAgree s₁ s₂ s₁ s₂)
    (hnoVar : Effect.varTime ∉ instEffectsBase s₁ (execInstPure (.simdScalar op) s₁) (.simdScalar op))
    (hvals : nonDitDataVals s₁ (execInstPure (.simdScalar op) s₁) (.simdScalar op)
               (instEffectsBase s₁ (execInstPure (.simdScalar op) s₁) (.simdScalar op)) =
             nonDitDataVals s₂ (execInstPure (.simdScalar op) s₂) (.simdScalar op)
               (instEffectsBase s₂ (execInstPure (.simdScalar op) s₂) (.simdScalar op))) :
    NonDitOutAgree s₁ s₂ (execInstPure (.simdScalar op) s₁) (execInstPure (.simdScalar op) s₂) := by
  dsimp only [instEffectsBase] at hnoVar
  have hnotVT : (simdScalarOpTiming op == .varTime) = false := by
    cases ht : (simdScalarOpTiming op == .varTime)
    · rfl
    · simp [ht] at hnoVar
  dsimp only [nonDitDataVals] at hvals
  simp only [hnotVT, Bool.false_eq_true, ↓reduceIte] at hvals
  cases op with
  | pairwise _ _ _ _ =>
    dsimp only [simdScalarOpTiming] at hnotVT
    exact Bool.noConfusion hnotVT
  | shiftImm u immh immb opcode rn rd =>
    have ⟨hrnW, hrdW⟩ := List.append_inj hvals (by simp [vregWords_length])
    have hrn := vregWords_inj hrnW
    have hrd := vregWords_inj hrdW
    dsimp only [execInstPure, SimdScalarInstr.regs, evalSimdScalar]
    exact outAgree_applySimdSatResult hrefl (by rw [hrn, hrd]) (by rw [hrn, hrd])
  | twoRegMisc u size opcode rn rd =>
    have ⟨hrnW, hrdW⟩ := List.append_inj hvals (by simp [vregWords_length])
    have hrn := vregWords_inj hrnW
    have hrd := vregWords_inj hrdW
    dsimp only [execInstPure, SimdScalarInstr.regs, evalSimdScalar]
    exact outAgree_applySimdSatResult hrefl (by rw [hrn, hrd]) (by rw [hrn, hrd])
  | threeSame u size rm opcode rn rd =>
    have ⟨hleft, hrdW⟩ := List.append_inj hvals (by simp [List.length_append, vregWords_length])
    have ⟨hrnW, hrmW⟩ := List.append_inj hleft (by simp [vregWords_length])
    have hrn := vregWords_inj hrnW
    have hrm := vregWords_inj hrmW
    have hrd := vregWords_inj hrdW
    dsimp only [execInstPure, SimdScalarInstr.regs, evalSimdScalar]
    exact outAgree_applySimdSatResult hrefl (by rw [hrn, hrm, hrd]) (by rw [hrn, hrm, hrd])
  | threeDiff size rm opcode rn rd =>
    have ⟨hleft, hrdW⟩ := List.append_inj hvals (by simp [List.length_append, vregWords_length])
    have ⟨hrnW, hrmW⟩ := List.append_inj hleft (by simp [vregWords_length])
    have hrn := vregWords_inj hrnW
    have hrm := vregWords_inj hrmW
    have hrd := vregWords_inj hrdW
    dsimp only [execInstPure, SimdScalarInstr.regs, evalSimdScalar]
    exact outAgree_applySimdSatResult hrefl (by rw [hrn, hrm, hrd]) (by rw [hrn, hrm, hrd])

/-! ## 5. Full-ISA Non-DIT Completeness Theorems -/

/-- **Unconditional Full-ISA `nonDitDataVals` Completeness Theorem** over every `inst : Instr`
    (all 104 constructors of `Arm64.Instr`). -/
theorem execInstPure_nonDit_sound
    (inst : Instr) (s₁ s₂ : State)
    (hrun₁ : s₁.status = .Running) (hrun₂ : s₂.status = .Running)
    (hpc : s₁.pc = s₂.pc) (hdit : s₁.dit = s₂.dit) (hexcl : s₁.exclFails = s₂.exclFails)
    (hperm : SameMemPerms s₁.mem s₂.mem)
    (hnoDit : s₁.dit = false ∨ isDitCovered inst = false)
    (hct : ctTraceEquiv
      (instEffects s₁ (execInstPure inst s₁) inst)
      (instEffects s₂ (execInstPure inst s₂) inst)) :
    NonDitOutAgree s₁ s₂ (execInstPure inst s₁) (execInstPure inst s₂) := by
  have hrefl : NonDitOutAgree s₁ s₂ s₁ s₂ :=
    outAgree_refl hpc (hrun₁.trans hrun₂.symm) hdit hexcl
  have ⟨hnoVar, hbase, hvals⟩ := nonDit_ctTraceEquiv_elim hdit hnoDit hct
  cases inst with
  -- Data processing (immediate)
  | adr page rd offset =>
    dsimp only [execInstPure]
    exact outAgree_advancePC (outAgree_writeReg64 hrefl (by rw [hpc]))
  | addSubImm w op rd rn imm12 shift12 =>
    dsimp only [nonDitDataVals] at hvals
    have hrn := (List.cons.inj hvals).1
    dsimp only [execInstPure, execAddSubImm]
    rw [hrn]
    exact outAgree_advancePC (outAgree_optPState (outAgree_writeReg hrefl rfl))
  | logicalImm w op rd rn mask =>
    dsimp only [nonDitDataVals] at hvals
    have hrn := (List.cons.inj hvals).1
    dsimp only [execInstPure, execLogicalImm]
    have hl : evalLogical w op (s₁.readReg w rn) mask s₁.pstate =
        evalLogical w op (s₂.readReg w rn) mask s₂.pstate := by
      rw [hrn]; cases w <;> rfl
    rw [hl]
    exact outAgree_advancePC (outAgree_optPState (outAgree_writeReg hrefl rfl))
  | moveWide w op rd imm16 hw =>
    dsimp only [nonDitDataVals] at hvals
    dsimp only [execInstPure, execMoveWide]
    cases op with
    | MOVZ => exact outAgree_advancePC (outAgree_writeReg hrefl rfl)
    | MOVN => exact outAgree_advancePC (outAgree_writeReg hrefl rfl)
    | MOVK =>
      have hrd : s₁.readReg w rd = s₂.readReg w rd := by
        change [s₁.readReg w rd] = [s₂.readReg w rd] at hvals
        exact (List.cons.inj hvals).1
      exact outAgree_advancePC (outAgree_writeReg hrefl (by rw [hrd]))
  | bitfield w op rd rn immr imms =>
    dsimp only [nonDitDataVals] at hvals
    dsimp only [execInstPure, execBitfield]
    cases op with
    | BFM =>
      have hbfm : [s₁.readReg w rn, s₁.readReg w rd] = [s₂.readReg w rn, s₂.readReg w rd] := hvals
      have hrn := (List.cons.inj hbfm).1
      have hrd := (List.cons.inj (List.cons.inj hbfm).2).1
      exact outAgree_advancePC (outAgree_writeReg hrefl (by rw [hrn, hrd]))
    | SBFM =>
      have hsbfm : [s₁.readReg w rn] = [s₂.readReg w rn] := hvals
      have hrn := (List.cons.inj hsbfm).1
      rw [hrn, evalBitfield_indep_dst (by decide) (s₁.readReg w rd) (s₂.readReg w rd)]
      exact outAgree_advancePC (outAgree_writeReg hrefl rfl)
    | UBFM =>
      have hubfm : [s₁.readReg w rn] = [s₂.readReg w rn] := hvals
      have hrn := (List.cons.inj hubfm).1
      rw [hrn, evalBitfield_indep_dst (by decide) (s₁.readReg w rd) (s₂.readReg w rd)]
      exact outAgree_advancePC (outAgree_writeReg hrefl rfl)
  | extr w rd rn rm lsb =>
    dsimp only [nonDitDataVals] at hvals
    have hrn := (List.cons.inj hvals).1
    have hrm := (List.cons.inj (List.cons.inj hvals).2).1
    dsimp only [execInstPure]
    cases w with
    | W32 =>
      rw [readReg_W32_inj hrn, readReg_W32_inj hrm]
      exact outAgree_advancePC (outAgree_writeReg hrefl rfl)
    | W64 =>
      simp only [CpuState.readReg] at hrn hrm
      rw [hrn, hrm]
      exact outAgree_advancePC (outAgree_writeReg hrefl rfl)

  -- Branches, exception generation, and system instructions
  | b offset =>
    dsimp only [execInstPure]
    exact outAgree_setPC hrefl (by rw [hpc])
  | bl offset =>
    dsimp only [execInstPure]
    exact outAgree_setPC (outAgree_writeReg64 hrefl (by rw [hpc])) (by rw [hpc])
  | bCond cond offset =>
    dsimp only [nonDitDataVals] at hvals
    have hps := pstateBits_inj (List.cons.inj hvals).1
    dsimp only [execInstPure]
    rw [hps]
    split
    · exact outAgree_setPC hrefl (by rw [hpc])
    · exact outAgree_advancePC hrefl
  | cbz w isNonZero rt offset =>
    dsimp only [nonDitDataVals] at hvals
    have hrt := (List.cons.inj hvals).1
    dsimp only [execInstPure]
    rw [hrt]
    cases isNonZero <;> (
      refine outAgree_ite _ (fun _ => outAgree_setPC hrefl (by rw [hpc]))
        (fun _ => outAgree_advancePC hrefl))
  | tbz w isNonZero rt bitPos offset =>
    dsimp only [nonDitDataVals] at hvals
    have hrt := (List.cons.inj hvals).1
    dsimp only [execInstPure]
    rw [hrt]
    cases isNonZero <;> (
      refine outAgree_ite _ (fun _ => outAgree_setPC hrefl (by rw [hpc]))
        (fun _ => outAgree_advancePC hrefl))
  | br rn =>
    dsimp only [nonDitDataVals] at hvals
    exact outAgree_setPC hrefl (List.cons.inj hvals).1
  | blr rn =>
    dsimp only [nonDitDataVals] at hvals
    exact outAgree_setPC (outAgree_writeReg64 hrefl (by rw [hpc])) (List.cons.inj hvals).1
  | ret rn =>
    dsimp only [nonDitDataVals] at hvals
    exact outAgree_setPC hrefl (List.cons.inj hvals).1
  | nop =>
    exact outAgree_advancePC hrefl
  | hint _ =>
    exact outAgree_advancePC hrefl
  | barrier _ _ =>
    exact outAgree_advancePC hrefl
  | sysReg isRead sysreg rt =>
    exact nonDit_sysReg isRead sysreg rt hrefl hnoVar hvals
  | msrDitImm imm4 =>
    dsimp only [execInstPure]
    exact outAgree_advancePC (outAgree_setDit hrefl rfl)
  | dcZva rt =>
    exact nonDit_dcZva rt hperm hrefl hvals
  | system isHalt imm =>
    cases isHalt with
    | true =>
      dsimp only [execInstPure]
      simp only [↓reduceIte]
      refine outAgree_ite _ (fun _ => outAgree_setStatus hrefl rfl)
        (fun _ => outAgree_setStatus hrefl rfl)
    | false =>
      dsimp only [instEffectsBase, execInstPure] at hnoVar ⊢
      by_cases himm : imm == 0#16
      · simp only [Bool.not_false, himm, Bool.and_self, ↓reduceIte, linuxSvcEffects,
          CpuState.setStatus] at hnoVar
        exact absurd (List.Mem.head _) hnoVar
      · exact outAgree_setStatus hrefl rfl
  | udf _ =>
    dsimp only [execInstPure]
    exact outAgree_setStatus hrefl rfl

  -- Data processing (register)
  | logicalShift w op rd rn rm shift amount =>
    dsimp only [nonDitDataVals] at hvals
    have hrn := (List.cons.inj hvals).1
    have hrm := (List.cons.inj (List.cons.inj hvals).2).1
    dsimp only [execInstPure, execLogicalShift]
    have hl : evalLogical w op (s₁.readReg w rn) (shiftVal w (s₁.readReg w rm) shift amount) s₁.pstate =
        evalLogical w op (s₂.readReg w rn) (shiftVal w (s₂.readReg w rm) shift amount) s₂.pstate := by
      rw [hrn, hrm]; cases w <;> rfl
    rw [hl]
    exact outAgree_advancePC (outAgree_optPState (outAgree_writeReg hrefl rfl))
  | addSubShift w op rd rn rm shift amount =>
    dsimp only [nonDitDataVals] at hvals
    have hrn := (List.cons.inj hvals).1
    have hrm := (List.cons.inj (List.cons.inj hvals).2).1
    dsimp only [execInstPure, execAddSubShift]
    rw [hrn, hrm]
    exact outAgree_advancePC (outAgree_optPState (outAgree_writeReg hrefl rfl))
  | addSubExt w op rd rn rm ext amount =>
    dsimp only [nonDitDataVals] at hvals
    have hrn := (List.cons.inj hvals).1
    have hrm := (List.cons.inj (List.cons.inj hvals).2).1
    dsimp only [execInstPure, execAddSubExt]
    rw [hrn, extendVal_eq_of_readReg hrm]
    exact outAgree_advancePC (outAgree_optPState (outAgree_writeReg hrefl rfl))
  | addSubCarry w op rd rn rm =>
    dsimp only [nonDitDataVals] at hvals
    have hrn := (List.cons.inj hvals).1
    have hrm := (List.cons.inj (List.cons.inj hvals).2).1
    have hps := pstateBits_inj (List.cons.inj (List.cons.inj (List.cons.inj hvals).2).2).1
    dsimp only [execInstPure, execAddSubCarry]
    rw [hrn, hrm, hps]
    exact outAgree_advancePC (outAgree_optPState (outAgree_writeReg hrefl rfl))
  | condCompareReg w isSub rn rm nzcv cond =>
    dsimp only [nonDitDataVals] at hvals
    have hrn := (List.cons.inj hvals).1
    have hrm := (List.cons.inj (List.cons.inj hvals).2).1
    have hps := pstateBits_inj (List.cons.inj (List.cons.inj (List.cons.inj hvals).2).2).1
    dsimp only [execInstPure, execCondCompare]
    rw [hrn, hrm, hps]
    refine outAgree_ite _ (fun _ => outAgree_advancePC (outAgree_optPState hrefl))
      (fun _ => outAgree_advancePC (outAgree_setPState hrefl rfl))
  | condCompareImm w isSub rn imm5 nzcv cond =>
    dsimp only [nonDitDataVals] at hvals
    have hrn := (List.cons.inj hvals).1
    have hps := pstateBits_inj (List.cons.inj (List.cons.inj hvals).2).1
    dsimp only [execInstPure, execCondCompare]
    rw [hrn, hps]
    refine outAgree_ite _ (fun _ => outAgree_advancePC (outAgree_optPState hrefl))
      (fun _ => outAgree_advancePC (outAgree_setPState hrefl rfl))
  | condSelect w op rd rn rm cond =>
    dsimp only [nonDitDataVals] at hvals
    have hrn := (List.cons.inj hvals).1
    have hrm := (List.cons.inj (List.cons.inj hvals).2).1
    have hps := pstateBits_inj (List.cons.inj (List.cons.inj (List.cons.inj hvals).2).2).1
    dsimp only [execInstPure, execCondSelect]
    rw [hrn, hrm, hps]
    exact outAgree_advancePC (outAgree_writeReg hrefl rfl)
  | dataProc1 w op rd rn =>
    dsimp only [nonDitDataVals] at hvals
    have hrn := (List.cons.inj hvals).1
    dsimp only [execInstPure, execDataProc1]
    rw [hrn]
    exact outAgree_advancePC (outAgree_writeReg hrefl rfl)
  | dataProc2 w op rd rn rm =>
    dsimp only [execInstPure, execDataProc2]
    cases op with
    | UDIV =>
      dsimp only [instEffectsBase] at hbase
      have hdiv := (List.cons.inj hbase).1
      injection hdiv with _ _ hrn hrm
      rw [hrn, hrm]
      exact outAgree_advancePC (outAgree_writeReg hrefl rfl)
    | SDIV =>
      dsimp only [instEffectsBase] at hbase
      have hdiv := (List.cons.inj hbase).1
      injection hdiv with _ _ hrn hrm
      rw [hrn, hrm]
      exact outAgree_advancePC (outAgree_writeReg hrefl rfl)
    | LSLV | LSRV | ASRV | RORV =>
      dsimp only [nonDitDataVals] at hvals
      have hrn := (List.cons.inj hvals).1
      have hrm := (List.cons.inj (List.cons.inj hvals).2).1
      rw [hrn, hrm]
      exact outAgree_advancePC (outAgree_writeReg hrefl rfl)
  | dataProc3 w op rd rn rm ra =>
    exact nonDit_dataProc3 w op rd rn rm ra hrefl hvals
  | crc32 c sz rd rn rm =>
    dsimp only [nonDitDataVals] at hvals
    have hrn := (List.cons.inj hvals).1
    have hrm := (List.cons.inj (List.cons.inj hvals).2).1
    dsimp only [execInstPure]
    exact outAgree_advancePC (outAgree_writeReg32 hrefl (evalCrc32_eq_of_readReg hrn hrm))

  -- Loads and stores (general-purpose)
  | ldr w sz signed rt addr =>
    exact nonDit_ldr w sz signed rt addr hrefl hbase hvals
  | ldrLit w signed rt offset =>
    dsimp only [instEffectsBase] at hbase hvals
    dsimp only [nonDitDataVals] at hvals
    dsimp only [execInstPure, execLdrLit]
    rw [← hpc, ← canRead_eq_of_samePerms hperm] at hbase hvals ⊢
    cases hcr : s₁.mem.canRead (s₁.pc + offset) (if signed then MemWidth.W32 else (w : MemWidth)).bytes <;>
      simp only [hcr, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hvals ⊢
    · exact outAgree_setStatus hrefl rfl
    · have hspan := (memDataWords_elim hvals).1 _ _ (List.Mem.head _)
      exact outAgree_advancePC (outAgree_writeReg hrefl (readSized_eq_of_span _ signed hspan))
  | str sz rt addr =>
    exact nonDit_str sz rt addr hrefl hbase hvals
  | ldp w signed rt1 rt2 addr =>
    dsimp only [instEffectsBase] at hbase hvals
    dsimp only [nonDitDataVals] at hvals
    exact nonDit_execLdp w signed rt1 rt2 addr hrefl hbase (fun ea₁ ea₂ hsp₁ hsp₂ hea₁ hea₂ hr1a hr1b hr2a hr2b => by
      have hmw := (List.append_inj hvals (addrModeDataVals_length_eq s₁ s₂ addr)).2
      simp only [hsp₁, hsp₂, ← hea₁, ← hea₂, hr1a, hr1b, hr2a, hr2b, Bool.not_true,
        Bool.false_eq_true, Bool.and_self, ↓reduceIte] at hmw
      exact hmw)
  | stp w rt1 rt2 addr =>
    dsimp only [instEffectsBase] at hbase hvals
    dsimp only [nonDitDataVals] at hvals
    exact nonDit_execStp w rt1 rt2 addr hrefl hbase (fun ea₁ ea₂ hsp₁ hsp₂ hea₁ hea₂ hw1a hw1b hw2a hw2b => by
      have hmw := (List.append_inj hvals (addrModeDataVals_length_eq s₁ s₂ addr)).2
      simp only [hsp₁, hsp₂, ← hea₁, ← hea₂, hw1a, hw1b, hw2a, hw2b, Bool.not_true,
        Bool.false_eq_true, Bool.and_self, ↓reduceIte] at hmw
      exact hmw)
  | ldnp sz rn rt rt2 offset =>
    exact nonDit_ldnp sz rn rt rt2 offset hrefl hbase hvals
  | stnp sz rn rt rt2 offset =>
    exact nonDit_stnp sz rn rt rt2 offset hrefl hbase hvals

  -- Atomics, exclusives, ordered loads/stores, and prefetch
  | ldarStlr sz isLoad rn rt =>
    exact nonDit_ldarStlr sz isLoad rn rt hrefl hbase hvals
  | ldxr sz acq rn rt =>
    exact nonDit_alignedLoad sz rn rt (.ldxr sz acq rn rt) hrefl (fun _ => rfl) hbase hvals
  | stxr sz rel rs rn rt =>
    exact nonDit_stxr sz rel rs rn rt hrefl hbase hvals
  | ldxp sz acq rn rt rt2 =>
    exact nonDit_ldxp sz acq rn rt rt2 hrefl hbase hvals
  | stxp sz rel rs rn rt rt2 =>
    exact nonDit_stxp sz rel rs rn rt rt2 hrefl hbase hvals
  | cas sz acq rel rs rn rt =>
    exact nonDit_cas sz acq rel rs rn rt hrefl hbase hvals
  | casp sz acq rel rs rs2 rn rt rt2 =>
    exact nonDit_casp sz acq rel rs rs2 rn rt rt2 hrefl hbase hvals
  | atomicRmw op sz acq rel rs rn rt =>
    exact nonDit_atomicRmw op sz acq rel rs rn rt hrefl hbase hvals
  | ldapr sz rn rt =>
    exact nonDit_alignedLoad sz rn rt (.ldapr sz rn rt) hrefl (fun _ => rfl) hbase hvals
  | ldapurStlur sz opc rn rt offset =>
    exact nonDit_ldapurStlur sz opc rn rt offset hrefl hbase hvals
  | prfm _ _ =>
    exact outAgree_advancePC hrefl
  | prfmLit _ _ =>
    exact outAgree_advancePC hrefl

  -- SIMD/FP loads & stores
  | ldrSimd sz vt addr =>
    exact nonDit_ldrSimd sz vt addr hrefl hbase hvals
  | strSimd sz vt addr =>
    exact nonDit_strSimd sz vt addr hrefl hbase hvals
  | ldrSimdLit sz vt offset =>
    dsimp only [instEffectsBase] at hbase hvals
    dsimp only [nonDitDataVals] at hvals
    dsimp only [execInstPure]
    rw [← hpc, ← canRead_eq_of_samePerms hperm] at hbase hvals ⊢
    cases hcr : s₁.mem.canRead (s₁.pc + offset) sz.bytes <;>
      simp only [hcr, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hvals ⊢
    · exact outAgree_setStatus hrefl rfl
    · have hspan := (memDataWords_elim hvals).1 _ _ (List.Mem.head _)
      exact outAgree_advancePC (outAgree_writeVReg128 hrefl (readSimdSized_eq_of_span sz hspan))
  | ldpSimd sz vt1 vt2 addr =>
    exact nonDit_ldpSimd sz vt1 vt2 addr hrefl hbase hvals
  | stpSimd sz vt1 vt2 addr =>
    exact nonDit_stpSimd sz vt1 vt2 addr hrefl hbase hvals
  | ldnpSimd sz vt1 vt2 rn offset =>
    exact nonDit_ldnpSimd sz vt1 vt2 rn offset hrefl hbase hvals
  | stnpSimd sz vt1 vt2 rn offset =>
    exact nonDit_stnpSimd sz vt1 vt2 rn offset hrefl hbase hvals
  | st1SinglePost q rm opcode sBit size rn vt =>
    exact nonDit_st1SinglePost q rm opcode sBit size rn vt hrefl hbase hvals
  | simdLdSt1Single isLoad q postIdx rm opcode sBit size rn vt =>
    exact nonDit_simdLdSt1Single isLoad q postIdx rm opcode sBit size rn vt hrefl hbase hvals
  | simdLdStSingle isLoad q postIdx selem rm scale sBit size rn vt =>
    exact nonDit_simdLdStSingle isLoad q postIdx selem rm scale sBit size rn vt hrefl hbase hvals
  | simdLdSt1Multi isLoad q size nregs rn postIdx rm vt =>
    exact nonDit_simdLdSt1Multi isLoad q size nregs rn postIdx rm vt hrefl hbase hvals
  | simdLdStMulti isLoad q size selem rn postIdx rm vt =>
    exact nonDit_simdLdStMulti isLoad q size selem rn postIdx rm vt hrefl hbase hvals
  | simdLd1r q size rn postIdx rm vt =>
    exact nonDit_simdLd1r q size rn postIdx rm vt hrefl hbase hvals
  | simdLd2r q size rn postIdx rm vt =>
    exact nonDit_simdLd2r q size rn postIdx rm vt hrefl hbase hvals
  | simdLd3r q size rn postIdx rm vt =>
    exact nonDit_simdLd3r q size rn postIdx rm vt hrefl hbase hvals
  | simdLd4r q size rn postIdx rm vt =>
    exact nonDit_simdLd4r q size rn postIdx rm vt hrefl hbase hvals

  -- Scalar floating-point (`.varTime` except bitwise `fmovGprVec`)
  | fmovGprVec sf ftype rmode opcode rn rd =>
    exact nonDit_fmovGprVec sf ftype rmode opcode rn rd hrefl hnoVar hvals
  | fpDataProc1 _ _ _ _ =>
    dsimp only [instEffectsBase] at hnoVar; exact absurd (List.Mem.head _) hnoVar
  | fpDataProc2 _ _ _ _ _ =>
    dsimp only [instEffectsBase] at hnoVar; exact absurd (List.Mem.head _) hnoVar
  | fpCompare _ _ _ _ _ =>
    dsimp only [instEffectsBase] at hnoVar; exact absurd (List.Mem.head _) hnoVar
  | fpImm _ _ _ =>
    dsimp only [instEffectsBase] at hnoVar; exact absurd (List.Mem.head _) hnoVar
  | fpCondCompare _ _ _ _ _ _ =>
    dsimp only [instEffectsBase] at hnoVar; exact absurd (List.Mem.head _) hnoVar
  | fpCondSelect _ _ _ _ _ =>
    dsimp only [instEffectsBase] at hnoVar; exact absurd (List.Mem.head _) hnoVar
  | fpDataProc3 _ _ _ _ _ _ _ =>
    dsimp only [instEffectsBase] at hnoVar; exact absurd (List.Mem.head _) hnoVar
  | fpFixedConv _ _ _ _ _ _ _ =>
    dsimp only [instEffectsBase] at hnoVar; exact absurd (List.Mem.head _) hnoVar
  | simdFabdScalar _ _ _ _ =>
    dsimp only [instEffectsBase] at hnoVar; exact absurd (List.Mem.head _) hnoVar
  | simdIntToFpScalar _ _ _ _ =>
    dsimp only [instEffectsBase] at hnoVar; exact absurd (List.Mem.head _) hnoVar
  | simdFpToIntScalar _ _ _ _ =>
    dsimp only [instEffectsBase] at hnoVar; exact absurd (List.Mem.head _) hnoVar
  | simdFmulElem2s _ _ _ _ =>
    dsimp only [instEffectsBase] at hnoVar; exact absurd (List.Mem.head _) hnoVar
  | simdFaddpScalar _ _ _ =>
    dsimp only [instEffectsBase] at hnoVar; exact absurd (List.Mem.head _) hnoVar

  -- AdvSIMD & cryptographic data-processing
  | simdImmShift q op immh immb opc rn rd =>
    exact nonDit_simdImmShift q op immh immb opc rn rd hrefl hnoVar hvals
  | simdInsDup q op imm5 imm4 rn rd =>
    exact nonDit_simdInsDup q op imm5 imm4 rn rd hrefl hnoVar hvals
  | simdThreeSame q u size rm opcode rn rd =>
    exact nonDit_simdThreeSame q u size rm opcode rn rd hrefl hnoVar hvals
  | simdTwoRegMisc q u size opcode rn rd =>
    exact nonDit_simdTwoRegMisc q u size opcode rn rd hrefl hnoVar hvals
  | simdAcrossLanes q u size opcode rn rd =>
    exact nonDit_simdAcrossLanes q u size opcode rn rd hrefl hnoVar hvals
  | simdPermute q size rm opcode rn rd =>
    dsimp only [instEffectsBase] at hnoVar
    have hv : simdPermuteIsValid q size opcode = true := by
      cases h : simdPermuteIsValid q size opcode
      · simp [h] at hnoVar
      · rfl
    dsimp only [nonDitDataVals] at hvals
    simp only [hv, ↓reduceIte] at hvals
    have ⟨hrnW, hrmW⟩ := List.append_inj hvals (by simp [vregWords_length])
    have hrn := vregWords_inj hrnW
    have hrm := vregWords_inj hrmW
    dsimp only [execInstPure]
    split
    · exact outAgree_advancePC (outAgree_writeVReg128 hrefl (by rw [hrn, hrm]))
    · split
      · exact outAgree_advancePC (outAgree_writeVReg128 hrefl (by rw [hrn, hrm]))
      · exact outAgree_setStatus hrefl rfl
  | simdExt q rm imm4 rn rd =>
    dsimp only [instEffectsBase] at hnoVar
    have hv : simdExtIsValid q imm4 = true := by
      cases h : simdExtIsValid q imm4
      · simp [h] at hnoVar
      · rfl
    dsimp only [nonDitDataVals] at hvals
    simp only [hv, ↓reduceIte] at hvals
    have ⟨hrnW, hrmW⟩ := List.append_inj hvals (by simp [vregWords_length])
    have hrn := vregWords_inj hrnW
    have hrm := vregWords_inj hrmW
    dsimp only [execInstPure]
    split
    · exact outAgree_setStatus hrefl rfl
    · split
      · exact outAgree_advancePC (outAgree_writeVReg128 hrefl (by rw [hrn, hrm]))
      · exact outAgree_advancePC (outAgree_writeVReg64 hrefl (by rw [hrn, hrm]))
  | simdTbl q rm len isTbx rn rd =>
    exact nonDit_simdTbl q rm len isTbx rn rd hrefl hvals
  | simdAddpScalar rn rd =>
    dsimp only [nonDitDataVals] at hvals
    have hrn := vregWords_inj hvals
    dsimp only [execInstPure]
    exact outAgree_advancePC (outAgree_writeVReg64 hrefl (by rw [hrn]))
  | simdDupScalar imm5 rn rd =>
    dsimp only [nonDitDataVals] at hvals
    have hrn := vregWords_inj hvals
    dsimp only [execInstPure]
    split
    · exact outAgree_setStatus hrefl rfl
    · exact outAgree_advancePC (outAgree_writeVReg128 hrefl (by rw [hrn]))
  | simdShlScalar shift rn rd =>
    dsimp only [nonDitDataVals] at hvals
    have hrn := vregWords_inj hvals
    dsimp only [execInstPure]
    exact outAgree_advancePC (outAgree_writeVReg64 hrefl (by
      simp only [CpuState.readVReg64, hrn]))
  | simdPmull q is64 rm rn rd =>
    dsimp only [nonDitDataVals] at hvals
    have ⟨hrnW, hrmW⟩ := List.append_inj hvals (by simp [vregWords_length])
    have hrn := vregWords_inj hrnW
    have hrm := vregWords_inj hrmW
    dsimp only [execInstPure]
    exact outAgree_advancePC (outAgree_writeVReg128 hrefl (by rw [hrn, hrm]))
  | simdThreeDiff q u size rm opcode rn rd =>
    dsimp only [instEffectsBase] at hnoVar
    have hnotVT : (simdThreeDiffOpTiming size opcode == .varTime) = false := by
      cases ht : (simdThreeDiffOpTiming size opcode == .varTime)
      · rfl
      · simp [ht] at hnoVar
    dsimp only [nonDitDataVals] at hvals
    simp only [hnotVT, Bool.false_eq_true, ↓reduceIte] at hvals
    have ⟨hleft, hrdW⟩ := List.append_inj hvals (by simp [List.length_append, vregWords_length])
    have ⟨hrnW, hrmW⟩ := List.append_inj hleft (by simp [vregWords_length])
    have hrn := vregWords_inj hrnW
    have hrm := vregWords_inj hrmW
    have hrd := vregWords_inj hrdW
    dsimp only [execInstPure]
    refine outAgree_ite _ (fun _ => outAgree_setStatus hrefl rfl)
      (fun _ => outAgree_advancePC (outAgree_writeVReg128 hrefl (by rw [hrn, hrm, hrd])))
  | aes op vd vn =>
    dsimp only [nonDitDataVals] at hvals
    have ⟨hvdW, hvnW⟩ := List.append_inj hvals (by simp [vregWords_length])
    have hvd := vregWords_inj hvdW
    have hvn := vregWords_inj hvnW
    dsimp only [execInstPure]
    exact outAgree_advancePC (outAgree_writeVReg128 hrefl (by rw [hvd, hvn]))
  | cryptoSha2Reg opcode rn rd =>
    dsimp only [nonDitDataVals] at hvals
    have ⟨hrdW, hrnW⟩ := List.append_inj hvals (by simp [vregWords_length])
    have hrd := vregWords_inj hrdW
    have hrn := vregWords_inj hrnW
    dsimp only [execInstPure]
    exact outAgree_applySimdResult hrefl (by rw [hrd, hrn])
  | cryptoSha3Reg opcode rm rn rd =>
    dsimp only [nonDitDataVals] at hvals
    have ⟨hleft, hrmW⟩ := List.append_inj hvals (by simp [List.length_append, vregWords_length])
    have ⟨hrdW, hrnW⟩ := List.append_inj hleft (by simp [vregWords_length])
    have hrd := vregWords_inj hrdW
    have hrn := vregWords_inj hrnW
    have hrm := vregWords_inj hrmW
    dsimp only [execInstPure]
    exact outAgree_applySimdResult hrefl (by rw [hrd, hrn, hrm])
  | cryptoSha512Reg2 rn rd =>
    dsimp only [nonDitDataVals] at hvals
    have ⟨hrdW, hrnW⟩ := List.append_inj hvals (by simp [vregWords_length])
    have hrd := vregWords_inj hrdW
    have hrn := vregWords_inj hrnW
    dsimp only [execInstPure]
    exact outAgree_advancePC (outAgree_writeVReg128 hrefl (by rw [hrd, hrn]))
  | cryptoSha512Reg3 opcode rm rn rd =>
    dsimp only [nonDitDataVals] at hvals
    have ⟨hleft, hrmW⟩ := List.append_inj hvals (by simp [List.length_append, vregWords_length])
    have ⟨hrdW, hrnW⟩ := List.append_inj hleft (by simp [vregWords_length])
    have hrd := vregWords_inj hrdW
    have hrn := vregWords_inj hrnW
    have hrm := vregWords_inj hrmW
    dsimp only [execInstPure]
    exact outAgree_advancePC (outAgree_writeVReg128 hrefl (by rw [hrd, hrn, hrm]))
  | cryptoSha3FourReg isBcax rm ra rn rd =>
    dsimp only [nonDitDataVals] at hvals
    have ⟨hleft, hraW⟩ := List.append_inj hvals (by simp [List.length_append, vregWords_length])
    have ⟨hrnW, hrmW⟩ := List.append_inj hleft (by simp [vregWords_length])
    have hrn := vregWords_inj hrnW
    have hrm := vregWords_inj hrmW
    have hra := vregWords_inj hraW
    dsimp only [execInstPure]
    exact outAgree_advancePC (outAgree_writeVReg128 hrefl (by rw [hrn, hrm, hra]))
  | cryptoXar rm imm6 rn rd =>
    dsimp only [nonDitDataVals] at hvals
    have ⟨hrnW, hrmW⟩ := List.append_inj hvals (by simp [vregWords_length])
    have hrn := vregWords_inj hrnW
    have hrm := vregWords_inj hrmW
    dsimp only [execInstPure]
    exact outAgree_advancePC (outAgree_writeVReg128 hrefl (by rw [hrn, hrm]))
  | simdElem op =>
    exact nonDit_simdElem op hrefl hnoVar hvals
  | simdScalar op =>
    exact nonDit_simdScalar op hrefl hnoVar hvals
  | sve op =>
    exfalso; apply hnoVar
    cases op <;> (dsimp only [instEffectsBase]; repeat (first | simp | split))

/-- Unconditional non-faulting corollary (`s₁'.status = .Running`) exposing exact `status`
    agreement, per-bit `FPSR` agreement (plus whole-register agreement when `s₁.fpsr = s₂.fpsr`),
    and every architectural output field explicitly. -/
theorem execInstPure_nonDit_sound_running
    (inst : Instr) (s₁ s₂ : State)
    (hrun₁ : s₁.status = .Running) (hrun₂ : s₂.status = .Running)
    (hpc : s₁.pc = s₂.pc) (hdit : s₁.dit = s₂.dit) (hexcl : s₁.exclFails = s₂.exclFails)
    (hperm : SameMemPerms s₁.mem s₂.mem)
    (hnoDit : s₁.dit = false ∨ isDitCovered inst = false)
    (hct : ctTraceEquiv
      (instEffects s₁ (execInstPure inst s₁) inst)
      (instEffects s₂ (execInstPure inst s₂) inst))
    (hpost₁ : (execInstPure inst s₁).status = .Running) :
    let s₁' := execInstPure inst s₁
    let s₂' := execInstPure inst s₂
    s₁'.pc = s₂'.pc ∧
    s₁'.status = s₂'.status ∧
    s₁'.dit = s₂'.dit ∧
    ((s₁'.sp = s₁.sp ∧ s₂'.sp = s₂.sp) ∨ s₁'.sp = s₂'.sp) ∧
    ((s₁'.pstate = s₁.pstate ∧ s₂'.pstate = s₂.pstate) ∨ s₁'.pstate = s₂'.pstate) ∧
    (∀ i : Fin 32,
      (s₁'.fpsr.getLsbD i.val = s₁.fpsr.getLsbD i.val ∧
       s₂'.fpsr.getLsbD i.val = s₂.fpsr.getLsbD i.val) ∨
      s₁'.fpsr.getLsbD i.val = s₂'.fpsr.getLsbD i.val) ∧
    (s₁.fpsr = s₂.fpsr → s₁'.fpsr = s₂'.fpsr) ∧
    ((s₁'.tpidrEl0 = s₁.tpidrEl0 ∧ s₂'.tpidrEl0 = s₂.tpidrEl0) ∨ s₁'.tpidrEl0 = s₂'.tpidrEl0) ∧
    (∀ r : BitVec 5,
      (s₁'.regs.read r = s₁.regs.read r ∧ s₂'.regs.read r = s₂.regs.read r) ∨
      s₁'.regs.read r = s₂'.regs.read r) ∧
    (∀ v : VReg,
      (s₁'.readVReg128 v = s₁.readVReg128 v ∧ s₂'.readVReg128 v = s₂.readVReg128 v) ∨
      s₁'.readVReg128 v = s₂'.readVReg128 v) ∧
    (∀ a : BitVec 64,
      (s₁'.mem.read8 a = s₁.mem.read8 a ∧ s₂'.mem.read8 a = s₂.mem.read8 a) ∨
      s₁'.mem.read8 a = s₂'.mem.read8 a) := by
  have h := execInstPure_nonDit_sound inst s₁ s₂ hrun₁ hrun₂ hpc hdit hexcl hperm hnoDit hct
  exact ⟨h.pc, h.status_eq_of_running hpost₁, h.dit, h.sp, h.pstate, h.fpsrBit,
    h.fpsr_eq_of_eq, h.tpidrEl0, h.regs, h.vregs, h.mem⟩

/-! ## 6. Silent/Discarded-Read Witnesses & Concrete Counterexamples -/

/-- Discarded-result ALU read witness: `ADD XZR, Xn, Xm` under `PSTATE.DIT = 0` forces both
    source operands to agree even though writing to `XZR` leaves every architectural register
    unchanged. -/
theorem add_xzr_nonDit_forces_operands (w : RegWidth) (rn rm : Reg) (s₁ s₂ : State)
    (hdit₁ : s₁.dit = false) (hdit₂ : s₂.dit = false)
    (hct : ctTraceEquiv
      (instEffects s₁ (execInstPure (.addSubShift w .ADD .xzr rn rm .LSL 0) s₁)
        (.addSubShift w .ADD .xzr rn rm .LSL 0))
      (instEffects s₂ (execInstPure (.addSubShift w .ADD .xzr rn rm .LSL 0) s₂)
        (.addSubShift w .ADD .xzr rn rm .LSL 0))) :
    s₁.readReg w rn = s₂.readReg w rn ∧ s₁.readReg w rm = s₂.readReg w rm := by
  have ⟨_, _, hvals⟩ := nonDit_ctTraceEquiv_elim (hdit₁.trans hdit₂.symm) (Or.inl hdit₁) hct
  dsimp only [nonDitDataVals] at hvals
  exact ⟨(List.cons.inj hvals).1, (List.cons.inj (List.cons.inj hvals).2).1⟩

/-- Discarded-result `MRS XZR, <sysreg>` witness: even with `PSTATE.DIT = 1` (since `MRS` is not
    DIT-covered) and destination `XZR`, `ctTraceEquiv` forces the read system register value to
    agree across both states. -/
theorem mrs_xzr_nonDit_forces_sysreg (sysreg : BitVec 15) (s₁ s₂ : State)
    (hdit : s₁.dit = s₂.dit)
    (hct : ctTraceEquiv
      (instEffects s₁ (execInstPure (.sysReg true sysreg .xzr) s₁) (.sysReg true sysreg .xzr))
      (instEffects s₂ (execInstPure (.sysReg true sysreg .xzr) s₂) (.sysReg true sysreg .xzr))) :
    sysRegReadVal? s₁ sysreg = sysRegReadVal? s₂ sysreg := by
  have ⟨hnoVar, _, hvals⟩ := nonDit_ctTraceEquiv_elim hdit (Or.inr rfl) hct
  dsimp only [instEffectsBase] at hnoVar
  dsimp only [nonDitDataVals] at hvals
  cases h₁ : sysRegReadVal? s₁ sysreg with
  | none => simp [h₁] at hnoVar
  | some v₁ =>
    cases h₂ : sysRegReadVal? s₂ sysreg with
    | none => simp [h₁, h₂] at hvals
    | some v₂ =>
      simp only [h₁, h₂] at hvals
      rw [(List.cons.inj hvals).1]

/-- Prefetch (`PRFM`) silent-read witness: despite having no architectural register or memory
    effect, `PRFM` under `PSTATE.DIT = 0` forces equal effective address and (for `RegOffset`)
    equal `base` and `index` registers individually. -/
theorem prfm_regOffset_nonDit_forces_operands (prfop : BitVec 5) (base index : Reg)
    (ext : ExtendType) (amt : Nat) (s₁ s₂ : State)
    (hdit₁ : s₁.dit = false) (hdit₂ : s₂.dit = false)
    (hct : ctTraceEquiv
      (instEffects s₁ (execInstPure (.prfm prfop (.RegOffset base index ext amt)) s₁)
        (.prfm prfop (.RegOffset base index ext amt)))
      (instEffects s₂ (execInstPure (.prfm prfop (.RegOffset base index ext amt)) s₂)
        (.prfm prfop (.RegOffset base index ext amt)))) :
    s₁.readReg64 base = s₂.readReg64 base ∧ s₁.readReg64 index = s₂.readReg64 index := by
  have ⟨_, _, hvals⟩ := nonDit_ctTraceEquiv_elim (hdit₁.trans hdit₂.symm) (Or.inl hdit₁) hct
  dsimp only [nonDitDataVals, addrModeDataVals] at hvals
  exact ⟨(List.cons.inj hvals).1, (List.cons.inj (List.cons.inj hvals).2).1⟩

/-- Spurious-failure `STXR` silent-read witness: even when `exclWillFail = true` (no memory
    bytes written), `STXR` under `PSTATE.DIT = 0` still exposes `rt`. -/
theorem stxr_fail_nonDit_forces_rt (sz : MemWidth) (rel : Bool) (rs rn rt : Reg) (s₁ s₂ : State)
    (hdit₁ : s₁.dit = false) (hdit₂ : s₂.dit = false)
    (hct : ctTraceEquiv
      (instEffects s₁ (execInstPure (.stxr sz rel rs rn rt) s₁) (.stxr sz rel rs rn rt))
      (instEffects s₂ (execInstPure (.stxr sz rel rs rn rt) s₂) (.stxr sz rel rs rn rt))) :
    s₁.readReg64 rt = s₂.readReg64 rt := by
  have ⟨_, _, hvals⟩ := nonDit_ctTraceEquiv_elim (hdit₁.trans hdit₂.symm) (Or.inl hdit₁) hct
  dsimp only [nonDitDataVals] at hvals
  exact (List.cons.inj hvals).1

/-- Mismatching `CAS` silent-read witness: even at `PSTATE.DIT = 1` (not DIT-covered) and when
    the compare fails (no write performed), `CAS` still forces both `rs` and `rt` to agree. -/
theorem cas_nonDit_forces_operands (sz : MemWidth) (acq rel : Bool) (rs rn rt : Reg) (s₁ s₂ : State)
    (hdit : s₁.dit = s₂.dit)
    (hct : ctTraceEquiv
      (instEffects s₁ (execInstPure (.cas sz acq rel rs rn rt) s₁) (.cas sz acq rel rs rn rt))
      (instEffects s₂ (execInstPure (.cas sz acq rel rs rn rt) s₂) (.cas sz acq rel rs rn rt))) :
    s₁.readReg64 rs = s₂.readReg64 rs ∧ s₁.readReg64 rt = s₂.readReg64 rt := by
  have ⟨_, _, hvals⟩ := nonDit_ctTraceEquiv_elim hdit (Or.inr rfl) hct
  dsimp only [nonDitDataVals] at hvals
  exact ⟨(List.cons.inj hvals).1, (List.cons.inj (List.cons.inj hvals).2).1⟩

/-- Discarded-result `LDR XZR, [Xn]` witness: when non-faulting under `PSTATE.DIT = 0`, loading
    into `XZR` still forces the loaded memory bytes to agree. -/
theorem ldr_xzr_nonDit_forces_mem (w : RegWidth) (sz : MemWidth) (signed : Bool) (rn : Reg)
    (s₁ s₂ : State)
    (hdit₁ : s₁.dit = false) (hdit₂ : s₂.dit = false)
    (hsp₁ : checkRegSPAligned s₁ rn = true) (hcr₁ : s₁.mem.canRead (s₁.readReg64 rn) sz.bytes = true)
    (hct : ctTraceEquiv
      (instEffects s₁ (execInstPure (.ldr w sz signed .xzr (.Offset rn 0#64)) s₁)
        (.ldr w sz signed .xzr (.Offset rn 0#64)))
      (instEffects s₂ (execInstPure (.ldr w sz signed .xzr (.Offset rn 0#64)) s₂)
        (.ldr w sz signed .xzr (.Offset rn 0#64)))) :
    s₁.readReg64 rn = s₂.readReg64 rn ∧
    s₁.mem.readSized sz signed (s₁.readReg64 rn) = s₂.mem.readSized sz signed (s₂.readReg64 rn) := by
  have ⟨_, hbase, hvals⟩ := nonDit_ctTraceEquiv_elim (hdit₁.trans hdit₂.symm) (Or.inl hdit₁) hct
  dsimp only [instEffectsBase, checkAddrSPAligned, AddrMode.baseReg, evalAddrMode] at hbase hvals
  dsimp only [nonDitDataVals, addrModeDataVals] at hvals
  simp only [BitVec.add_zero, hsp₁, hcr₁, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    List.nil_append] at hbase hvals
  cases hsp₂ : checkRegSPAligned s₂ rn
  · simp [hsp₂] at hbase
  · simp only [hsp₂, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbase hvals
    cases hcr₂ : s₂.mem.canRead (s₂.readReg64 rn) sz.bytes
    · simp [hcr₂] at hbase
    · simp only [hcr₂, ↓reduceIte] at hbase hvals
      have hea : s₁.readReg64 rn = s₂.readReg64 rn := by
        have := (List.cons.inj hbase).1; injection this
      rw [← hea] at hvals
      have hspan := (memDataWords_elim hvals).1 _ _ (List.Mem.head _)
      exact ⟨hea, by rw [← hea]; exact readSized_eq_of_span sz signed hspan⟩

/-- High-32-bit operand exposure witness: `.dataProc3 .W32 .UMULH` exposes full 64-bit `rn`/`rm` in
    `nonDitDataVals`, distinguishing states that differ only in bits `[63:32]`. -/
theorem dataProc3_w32_umulh_exposes_hi32 :
    let inst := Instr.dataProc3 .W32 .UMULH .x0 .x1 .x2 .xzr
    let s₁ : State := (({ os := {} } : State).writeReg64 .x1 0x0000_0001_0000_0000#64).writeReg64
      .x2 0x0000_0001_0000_0000#64
    let s₂ : State := ({ os := {} } : State)
    ¬ ctTraceEquiv (instEffects s₁ (execInstPure inst s₁) inst)
        (instEffects s₂ (execInstPure inst s₂) inst) := by
  intro inst s₁ s₂ ⟨tr, h1, h2⟩
  have h1' : tr = [.nonDit [0x0000_0001_0000_0000#64, 0x0000_0001_0000_0000#64]] := by
    have : ctTrace? (instEffects s₁ (execInstPure inst s₁) inst) =
      some [.nonDit [0x0000_0001_0000_0000#64, 0x0000_0001_0000_0000#64]] := by decide
    rw [this] at h1; exact Option.some.inj h1.symm
  have h2' : tr = [.nonDit [0#64, 0#64]] := by
    have : ctTrace? (instEffects s₂ (execInstPure inst s₂) inst) =
      some [.nonDit [0#64, 0#64]] := by decide
    rw [this] at h2; exact Option.some.inj h2.symm
  exact absurd (h1'.symm.trans h2') (by decide)

/-- High-32-bit operand exposure witness (signed variant): `.dataProc3 .W32 .SMULH` likewise exposes
    full 64-bit `rn`/`rm` in `nonDitDataVals`. -/
theorem dataProc3_w32_smulh_exposes_hi32 :
    let inst := Instr.dataProc3 .W32 .SMULH .x0 .x1 .x2 .xzr
    let s₁ : State := (({ os := {} } : State).writeReg64 .x1 0x0000_0001_0000_0000#64).writeReg64
      .x2 0x0000_0001_0000_0000#64
    let s₂ : State := ({ os := {} } : State)
    ¬ ctTraceEquiv (instEffects s₁ (execInstPure inst s₁) inst)
        (instEffects s₂ (execInstPure inst s₂) inst) := by
  intro inst s₁ s₂ ⟨tr, h1, h2⟩
  have h1' : tr = [.nonDit [0x0000_0001_0000_0000#64, 0x0000_0001_0000_0000#64]] := by
    have : ctTrace? (instEffects s₁ (execInstPure inst s₁) inst) =
      some [.nonDit [0x0000_0001_0000_0000#64, 0x0000_0001_0000_0000#64]] := by decide
    rw [this] at h1; exact Option.some.inj h1.symm
  have h2' : tr = [.nonDit [0#64, 0#64]] := by
    have : ctTrace? (instEffects s₂ (execInstPure inst s₂) inst) =
      some [.nonDit [0#64, 0#64]] := by decide
    rw [this] at h2; exact Option.some.inj h2.symm
  exact absurd (h1'.symm.trans h2') (by decide)

/-- **Faulting-status boundary counterexample**: on `LDAR X0, [X1]`, a misaligned address
    (`"alignment fault"`) and an aligned unmapped address (`"permission fault"`) both emit `[]`
    (hence satisfy `ctTraceEquiv`), even with identical `SP`, yielding distinct `.Exception`
    messages. Non-faulting runs (`s₁'.status = .Running`) cannot diverge (`status_eq_of_running`). -/
theorem ldar_fault_status_counterexample :
    let inst := Instr.ldarStlr .X64 true .x1 .x0
    let s₁ : State := ({ os := {} } : State).writeReg64 .x1 0x1001#64
    let s₂ : State := ({ os := {} } : State).writeReg64 .x1 0x1000#64
    s₁.status = .Running ∧ s₂.status = .Running ∧ s₁.sp = s₂.sp ∧
    s₁.pc = s₂.pc ∧ s₁.dit = false ∧ s₂.dit = false ∧ s₁.exclFails = s₂.exclFails ∧
    SameMemPerms s₁.mem s₂.mem ∧
    ctTraceEquiv (instEffects s₁ (execInstPure inst s₁) inst)
      (instEffects s₂ (execInstPure inst s₂) inst) ∧
    (execInstPure inst s₁).status ≠ (execInstPure inst s₂).status := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨fun _ => rfl, fun _ => rfl⟩,
    ⟨[], by decide, by decide⟩, by decide⟩

/-- **SP-alignment vs permission-fault boundary counterexample**: on `LDR X0, [SP]`, an unaligned
    `SP` (`"SP alignment fault"`) and an aligned unmapped `SP` (`"permission fault"`) both emit
    `[]`, yielding distinct `.Exception` messages. -/
theorem ldr_sp_fault_status_counterexample :
    let inst := Instr.ldr .W64 .X64 false .x0 (.Offset .sp 0#64)
    let s₁ : State := { os := {}, sp := 0x1001#64 }
    let s₂ : State := { os := {}, sp := 0x1000#64 }
    s₁.status = .Running ∧ s₂.status = .Running ∧
    s₁.pc = s₂.pc ∧ s₁.dit = false ∧ s₂.dit = false ∧ s₁.exclFails = s₂.exclFails ∧
    SameMemPerms s₁.mem s₂.mem ∧
    ctTraceEquiv (instEffects s₁ (execInstPure inst s₁) inst)
      (instEffects s₂ (execInstPure inst s₂) inst) ∧
    (execInstPure inst s₁).status ≠ (execInstPure inst s₂).status := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ⟨fun _ => rfl, fun _ => rfl⟩,
    ⟨[], by decide, by decide⟩, by decide⟩

/-- **Sticky-bit `FPSR.QC` granularity witness**: saturating `SQADD V2.8B, V0.8B, V1.8B` only
    sets bit 27 (`FPSR.QC`) via `orFpsr fpsrQC` without reading other `FPSR` bits. If `s₁.fpsr`
    and `s₂.fpsr` differ in a non-`QC` bit (e.g. `IOC`), whole-word
    `(s₁'.fpsr = s₁.fpsr ∧ s₂'.fpsr = s₂.fpsr) ∨ s₁'.fpsr = s₂'.fpsr` fails even though per-bit
    `NonDitOutAgree.fpsrBit` holds unconditionally. -/
theorem sqadd_fpsr_nonqc_counterexample :
    let inst := Instr.simdThreeSame false false 0b00#2 1#5 0b00001#5 0#5 2#5
    let s₁ : State := (({ os := {}, fpsr := 0#32 } : State).writeVReg128 0#5 0x7f#128).writeVReg128 1#5 1#128
    let s₂ : State := (({ os := {}, fpsr := 1#32 } : State).writeVReg128 0#5 0x7f#128).writeVReg128 1#5 1#128
    s₁.status = .Running ∧ s₂.status = .Running ∧
    s₁.pc = s₂.pc ∧ s₁.dit = false ∧ s₂.dit = false ∧ s₁.exclFails = s₂.exclFails ∧
    SameMemPerms s₁.mem s₂.mem ∧
    ctTraceEquiv (instEffects s₁ (execInstPure inst s₁) inst)
      (instEffects s₂ (execInstPure inst s₂) inst) ∧
    ¬ (((execInstPure inst s₁).fpsr = s₁.fpsr ∧ (execInstPure inst s₂).fpsr = s₂.fpsr) ∨
       (execInstPure inst s₁).fpsr = (execInstPure inst s₂).fpsr) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ⟨fun _ => rfl, fun _ => rfl⟩,
    ⟨[.nonDit [0x7f#64, 0#64, 1#64, 0#64, 0#64, 0#64]], by decide, by decide⟩, by decide⟩

end ProofLib.Testing.Effects.NonDitSoundness

end
