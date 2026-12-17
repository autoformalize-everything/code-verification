/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64
public import ProofLib.Core.FastExec.Data
public import ProofLib.Core.FastExec.FastFs
public import ProofLib.Core.FastExec.FastMem
public import ProofLib.Core.FastExec.PartialOverlay
public import ProofLib.Arm64.FastExec.DecCache
public import ProofLib.Arm64.FastExec.HoareHookBridge

/-!
# AArch64 Concrete & Partial Fast-Execution State (`ProofLib.Arm64.FastExec.State`)

- **Layer / Role**: AArch64 fast-execution state layer (`ProofLibFastExecArm64`, `Role::Proof`).
- **Purpose & Key Exports**:
  1. **`canonPState` & `Arm64FastState`**:
     Closure-free concrete AArch64 + Linux process state backed by `R32`, `FastMem`, `FastFs`, and
     `DecCache`, with exact `toOsState`/`toState` reconstruction, WHNF forcing (`force`,
     `canonPState`), register/flag/OS mutators, and `toState` correspondence theorems.
  2. **`Arm64PartialFastState` & `Agrees`**:
     Unified concrete + relocatable-`mmap` + byte-granular partial state layering `RegTag`,
     `VRegTag`, `PartialMemTags`, poison flags, and `MmapRegion` tracking over `Arm64FastState`,
     together with extensional agreement `Agrees ρ ps s`, concrete fallback projection
     (`isPureConcrete`, `Agrees.of_isPureConcrete`), placement-map extension (`Agrees.of_env_eq`),
     and register/PC/SP/flag/cache update preservation lemmas.
  3. **Partial Memory Accessors & Bulk Byte Transfers**:
     `resolveAddr` / `resolvePtr`, checked partial loads/stores (`readMemPartial{1,2,4,8,16}`,
     `writeMemPartial{1,2,4,8,16}`), and concrete byte-range readers/writers
     (`readBytesConcrete?`, `writeBytesConcrete?`), each proved sound and invariant-preserving
     (`PermSound`, `NoLazyFree`, `DecCache.Inv`, `UserVaMappedMem`, `Agrees`) in one theorem.
  4. **General Hoare-Hook Return Transition (`applyHookReturn` & `applyHookReturn_agrees`)**:
     Poisons AAPCS64 caller-saved registers/flags, applies explicit return register writes, marks
     uninitialized shadow ranges in `O(ranges.length)`, writes concrete output slices, advances `pc`,
     and proves full `Agrees` preservation against `HoareHookBridge` postconditions.
-/

set_option autoImplicit false

public section

namespace ProofLib.Arm64.FastExec

open ProofLib.Core.FastExec

/-! ## 1. WHNF Canonicalizers, `R32` Helpers, & `Arm64FastState` -/

/-- Canonicalize the 4 condition flags of `Arm64.PState` to one of 16 ground WHNF constructors so
    flag thunks never accumulate during kernel reduction. -/
@[expose] def canonPState : Arm64.PState → Arm64.PState
  | ⟨false, false, false, false⟩ => ⟨false, false, false, false⟩
  | ⟨false, false, false, true⟩  => ⟨false, false, false, true⟩
  | ⟨false, false, true,  false⟩ => ⟨false, false, true,  false⟩
  | ⟨false, false, true,  true⟩  => ⟨false, false, true,  true⟩
  | ⟨false, true,  false, false⟩ => ⟨false, true,  false, false⟩
  | ⟨false, true,  false, true⟩  => ⟨false, true,  false, true⟩
  | ⟨false, true,  true,  false⟩ => ⟨false, true,  true,  false⟩
  | ⟨false, true,  true,  true⟩  => ⟨false, true,  true,  true⟩
  | ⟨true,  false, false, false⟩ => ⟨true,  false, false, false⟩
  | ⟨true,  false, false, true⟩  => ⟨true,  false, false, true⟩
  | ⟨true,  false, true,  false⟩ => ⟨true,  false, true,  false⟩
  | ⟨true,  false, true,  true⟩  => ⟨true,  false, true,  true⟩
  | ⟨true,  true,  false, false⟩ => ⟨true,  true,  false, false⟩
  | ⟨true,  true,  false, true⟩  => ⟨true,  true,  false, true⟩
  | ⟨true,  true,  true,  false⟩ => ⟨true,  true,  true,  false⟩
  | ⟨true,  true,  true,  true⟩  => ⟨true,  true,  true,  true⟩

@[simp] theorem canonPState_eq (p : Arm64.PState) : canonPState p = p := by
  rcases p with ⟨n, z, c, v⟩
  cases n <;> cases z <;> cases c <;> cases v <;> rfl

/-- Force `p : Arm64.PState` to canonical WHNF before invoking continuation `k`. -/
@[expose, inline] def forcePState {α : Type} (p : Arm64.PState) (k : Arm64.PState → α) : α :=
  forceBool p.n fun n => forceBool p.z fun z => forceBool p.c fun c => forceBool p.v fun v =>
    k ⟨n, z, c, v⟩

@[simp] theorem forcePState_eq {α : Type} (p : Arm64.PState) (k : Arm64.PState → α) :
    forcePState p k = k p := by
  rcases p with ⟨n, z, c, v⟩
  simp only [forcePState, forceBool_eq]

/-- Force `st : AsmCore.ExecStatus` to WHNF before invoking continuation `k`. -/
@[expose, inline] def forceExecStatus {α : Type} :
    AsmCore.ExecStatus → (AsmCore.ExecStatus → α) → α
  | .Running, k => k .Running
  | .Halted, k => k .Halted
  | .Exited c, k => forceBv64 c fun c' => k (.Exited c')
  | .Signaled s, k => forceBv s fun s' => k (.Signaled s')
  | .Panicked, k => k .Panicked
  | .OutOfMemory, k => k .OutOfMemory
  | .Exception msg, k => k (.Exception msg)

@[simp] theorem forceExecStatus_eq {α : Type} (st : AsmCore.ExecStatus)
    (k : AsmCore.ExecStatus → α) : forceExecStatus st k = k st := by
  cases st <;> simp [forceExecStatus]

/-- Check whether every entry in `R2 α` satisfies `p`. -/
@[expose, inline] def r2All {α : Type} (p : α → Bool) (t : R2 α) : Bool :=
  p t.b0 && p t.b1

/-- Check whether every entry in `R4 α` satisfies `p`. -/
@[expose, inline] def r4All {α : Type} (p : α → Bool) (t : R4 α) : Bool :=
  r2All p t.b0 && r2All p t.b1

/-- Check whether every entry in `R8 α` satisfies `p`. -/
@[expose, inline] def r8All {α : Type} (p : α → Bool) (t : R8 α) : Bool :=
  r4All p t.b0 && r4All p t.b1

/-- Check whether every entry in `R16 α` satisfies `p`. -/
@[expose, inline] def r16All {α : Type} (p : α → Bool) (t : R16 α) : Bool :=
  r8All p t.b0 && r8All p t.b1

/-- Check whether every entry in `R32 α` satisfies `p`. -/
@[expose] def r32All {α : Type} (p : α → Bool) (t : R32 α) : Bool :=
  r16All p t.b0 && r16All p t.b1

private theorem r2All_iff {α : Type} (p : α → Bool) (t : R2 α) :
    r2All p t = true ↔ ∀ b, p (t.get b) = true := by
  rcases t with ⟨a0, a1⟩
  simp only [r2All, R2.get, Bool.and_eq_true]
  constructor
  · rintro ⟨h0, h1⟩ b; cases b <;> assumption
  · intro h; exact ⟨h false, h true⟩

private theorem r4All_iff {α : Type} (p : α → Bool) (t : R4 α) :
    r4All p t = true ↔ ∀ b1 b0, p (t.get b1 b0) = true := by
  rcases t with ⟨a0, a1⟩
  simp only [r4All, R4.get, Bool.and_eq_true, r2All_iff]
  constructor
  · rintro ⟨h0, h1⟩ b1 b0
    cases b1 with
    | false => exact h0 b0
    | true => exact h1 b0
  · intro h; exact ⟨fun b0 => h false b0, fun b0 => h true b0⟩

private theorem r8All_iff {α : Type} (p : α → Bool) (t : R8 α) :
    r8All p t = true ↔ ∀ b2 b1 b0, p (t.get b2 b1 b0) = true := by
  rcases t with ⟨a0, a1⟩
  simp only [r8All, R8.get, Bool.and_eq_true, r4All_iff]
  constructor
  · rintro ⟨h0, h1⟩ b2 b1 b0
    cases b2 with
    | false => exact h0 b1 b0
    | true => exact h1 b1 b0
  · intro h; exact ⟨fun b1 b0 => h false b1 b0, fun b1 b0 => h true b1 b0⟩

private theorem r16All_iff {α : Type} (p : α → Bool) (t : R16 α) :
    r16All p t = true ↔ ∀ b3 b2 b1 b0, p (t.get b3 b2 b1 b0) = true := by
  rcases t with ⟨a0, a1⟩
  simp only [r16All, R16.get, Bool.and_eq_true, r8All_iff]
  constructor
  · rintro ⟨h0, h1⟩ b3 b2 b1 b0
    cases b3 with
    | false => exact h0 b2 b1 b0
    | true => exact h1 b2 b1 b0
  · intro h; exact ⟨fun b2 b1 b0 => h false b2 b1 b0, fun b2 b1 b0 => h true b2 b1 b0⟩

private def bv5OfBools (b4 b3 b2 b1 b0 : Bool) : BitVec 5 :=
  BitVec.ofNat 5
    ((if b4 then 16 else 0) + (if b3 then 8 else 0) + (if b2 then 4 else 0) +
      (if b1 then 2 else 0) + (if b0 then 1 else 0))

private theorem getLsbD_bv5OfBools (b4 b3 b2 b1 b0 : Bool) :
    (bv5OfBools b4 b3 b2 b1 b0).getLsbD 4 = b4 ∧
    (bv5OfBools b4 b3 b2 b1 b0).getLsbD 3 = b3 ∧
    (bv5OfBools b4 b3 b2 b1 b0).getLsbD 2 = b2 ∧
    (bv5OfBools b4 b3 b2 b1 b0).getLsbD 1 = b1 ∧
    (bv5OfBools b4 b3 b2 b1 b0).getLsbD 0 = b0 := by
  cases b4 <;> cases b3 <;> cases b2 <;> cases b1 <;> cases b0 <;> decide

theorem r32All_iff {α : Type} (p : α → Bool) (t : R32 α) :
    r32All p t = true ↔ ∀ i : BitVec 5, p (t.get i) = true := by
  rcases t with ⟨a0, a1⟩
  simp only [r32All, R32.get, Bool.and_eq_true, r16All_iff]
  constructor
  · rintro ⟨h0, h1⟩ i
    cases hi4 : i.getLsbD 4
    · exact h0 (i.getLsbD 3) (i.getLsbD 2) (i.getLsbD 1) (i.getLsbD 0)
    · exact h1 (i.getLsbD 3) (i.getLsbD 2) (i.getLsbD 1) (i.getLsbD 0)
  · intro h
    refine ⟨fun b3 b2 b1 b0 => ?_, fun b3 b2 b1 b0 => ?_⟩
    · have hb := getLsbD_bv5OfBools false b3 b2 b1 b0
      have hi := h (bv5OfBools false b3 b2 b1 b0)
      rw [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2] at hi
      exact hi
    · have hb := getLsbD_bv5OfBools true b3 b2 b1 b0
      have hi := h (bv5OfBools true b3 b2 b1 b0)
      rw [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2] at hi
      exact hi

/-- Look up signal disposition `sig` in a closure-free association list, defaulting to `SIG_DFL`. -/
@[expose] def sigActionLookup (sig : BitVec 32) :
    List (BitVec 32 × AsmCore.SigAction) → AsmCore.SigAction
  | [] => {}
  | (k, v) :: rest => cond (sig == k) v (sigActionLookup sig rest)

/-- Update signal disposition `sig` in a closure-free association list. -/
@[expose] def sigActionSet (sig : BitVec 32) (act : AsmCore.SigAction) :
    List (BitVec 32 × AsmCore.SigAction) → List (BitVec 32 × AsmCore.SigAction)
  | [] => [(sig, act)]
  | (k, v) :: rest => cond (sig == k) ((sig, act) :: rest) ((k, v) :: sigActionSet sig act rest)

theorem sigActionLookup_set (sig q : BitVec 32) (act : AsmCore.SigAction)
    (xs : List (BitVec 32 × AsmCore.SigAction)) :
    sigActionLookup q (sigActionSet sig act xs) =
      if q == sig then act else sigActionLookup q xs := by
  induction xs with
  | nil =>
    simp only [sigActionSet, sigActionLookup]
    cases (q == sig) <;> rfl
  | cons kv rest ih =>
    rcases kv with ⟨k, v⟩
    simp only [sigActionSet]
    by_cases hsk : sig = k
    · subst hsk
      simp only [beq_self_eq_true, Bool.cond_true, sigActionLookup]
      cases (q == sig) <;> rfl
    · have hskb : (sig == k) = false := beq_eq_false_iff_ne.mpr hsk
      simp only [hskb, Bool.cond_false, sigActionLookup, ih]
      by_cases hqk : q = k
      · subst hqk
        have hqs : (q == sig) = false := beq_eq_false_iff_ne.mpr (Ne.symm hsk)
        simp [hqs]
      · have hqkb : (q == k) = false := beq_eq_false_iff_ne.mpr hqk
        simp [hqkb]

/-- Closure-free concrete AArch64 + Linux process state backed by `R32`, `FastMem`, `FastFs`, and
    `DecCache`. Reconstructs `Arm64.State` exactly via `toState`. -/
structure Arm64FastState where
  regs         : R32 (BitVec 64) := R32.const 0#64
  vregs        : R32 (BitVec 128) := R32.const 0#128
  sp           : BitVec 64 := 0#64
  pc           : BitVec 64 := 0#64
  pstate       : Arm64.PState := Arm64.PState.zero
  fpsr         : BitVec 32 := 0#32
  tpidrEl0     : BitVec 64 := 0#64
  dit          : Bool := false
  exclFails    : List Bool := []
  status       : AsmCore.ExecStatus := .Running
  mem          : FastMem := FastMem.empty
  fs           : FastFs := FastFs.empty
  decCache     : DecCache := DecCache.empty
  brkStart     : BitVec 64 := 0#64
  brk          : BitVec 64 := 0#64
  physMemAvail : Nat := 0
  trace        : List AsmCore.TraceEvent := []
  sigActions   : List (BitVec 32 × AsmCore.SigAction) := []
  sigAltStack  : AsmCore.SigAltStack := {}
  sigMask      : BitVec 64 := 0#64
  sigPending   : BitVec 64 := 0#64
  trackCt      : Bool := false
  ctTrace?     : Option (List Arm64.Effect) := some []

namespace Arm64FastState

/-- Read the recorded kernel signal disposition for signal `sig`. -/
@[expose, inline] def getSigAction (s : Arm64FastState) (sig : BitVec 32) : AsmCore.SigAction :=
  sigActionLookup sig s.sigActions

/-- Update the recorded kernel signal disposition for signal `sig`. -/
@[expose] def setSigAction (s : Arm64FastState) (sig : BitVec 32) (act : AsmCore.SigAction) :
    Arm64FastState :=
  forceListSpine (sigActionSet sig act s.sigActions) fun sa' => { s with sigActions := sa' }

/-- Exact reconstruction of `AsmCore.LinuxOsState`. -/
@[expose] def toOsState (s : Arm64FastState) : AsmCore.LinuxOsState :=
  { brkStart     := s.brkStart
    brk          := s.brk
    fs           := s.fs.toFsState
    trace        := s.trace
    sigActions   := fun sig => s.getSigAction sig
    sigAltStack  := s.sigAltStack
    sigMask      := s.sigMask
    sigPending   := s.sigPending
    physMemAvail := s.physMemAvail }

/-- Exact reconstruction of `Arm64.State`. -/
@[expose] def toState (s : Arm64FastState) : Arm64.State :=
  { regs      := ⟨fun i => s.regs.get i⟩
    vregs     := ⟨fun i => s.vregs.get i⟩
    sp        := s.sp
    pc        := s.pc
    pstate    := s.pstate
    mem       := s.mem.toMem
    tpidrEl0  := s.tpidrEl0
    fpsr      := s.fpsr
    dit       := s.dit
    exclFails := s.exclFails
    status    := s.status
    os        := s.toOsState }

/-- Read a 64-bit register (`X0..X30`, `SP`, or `XZR`). -/
@[expose] def readReg64 (s : Arm64FastState) : Arm64.Reg → BitVec 64
  | .gpr idx => cond (idx == 31#5) 0#64 (s.regs.get idx)
  | .sp      => s.sp
  | .xzr     => 0#64

/-- Write a 64-bit register (`X0..X30`, `SP`, or `XZR`), forcing updated values to WHNF. -/
@[expose] def writeReg64 (s : Arm64FastState) : Arm64.Reg → BitVec 64 → Arm64FastState
  | .gpr idx, val =>
    cond (idx == 31#5) s
      (forceBv64 val fun v' =>
        forceR32 (s.regs.set idx v') fun r' => { s with regs := r' })
  | .sp, val =>
    forceBv64 val fun v' => { s with sp := v' }
  | .xzr, _ => s

/-- Read the low 32 bits of a register (`W0..W30`, `WSP`, or `WZR`). -/
@[expose, inline] def readReg32 (s : Arm64FastState) (r : Arm64.Reg) : BitVec 32 :=
  (s.readReg64 r).truncate 32

/-- Write a 32-bit value zero-extended to 64 bits. -/
@[expose, inline] def writeReg32 (s : Arm64FastState) (r : Arm64.Reg) (val : BitVec 32) :
    Arm64FastState :=
  s.writeReg64 r (val.zeroExtend 64)

/-- Read a register at architectural width `w`. -/
@[expose] def readReg (s : Arm64FastState) : Arm64.Width → Arm64.Reg → BitVec 64
  | .W32, r => (s.readReg32 r).zeroExtend 64
  | .W64, r => s.readReg64 r

/-- Write a register at architectural width `w`. -/
@[expose] def writeReg (s : Arm64FastState) : Arm64.Width → Arm64.Reg → BitVec 64 → Arm64FastState
  | .W32, r, val => s.writeReg64 r ((val.truncate 32).zeroExtend 64)
  | .W64, r, val => s.writeReg64 r val

/-- Read a 128-bit SIMD/FP register (`V0..V31`). -/
@[expose, inline] def readVReg (s : Arm64FastState) (idx : BitVec 5) : BitVec 128 :=
  s.vregs.get idx

/-- Write a 128-bit SIMD/FP register (`V0..V31`), forcing updated values to WHNF. -/
@[expose] def writeVReg (s : Arm64FastState) (idx : BitVec 5) (val : BitVec 128) :
    Arm64FastState :=
  forceBv128 val fun v' =>
    forceR32 (s.vregs.set idx v') fun vr' => { s with vregs := vr' }

/-- Read the low 64 bits (`D0..D31`) of SIMD/FP register `idx`. -/
@[expose, inline] def readVReg64 (s : Arm64FastState) (idx : BitVec 5) : BitVec 64 :=
  (s.readVReg idx).truncate 64

/-- Write a 64-bit value zero-extended to 128 bits (`D0..D31`). -/
@[expose, inline] def writeVReg64 (s : Arm64FastState) (idx : BitVec 5) (val : BitVec 64) :
    Arm64FastState :=
  s.writeVReg idx (val.zeroExtend 128)

/-- Read the low 32 bits (`S0..S31`) of SIMD/FP register `idx`. -/
@[expose, inline] def readVReg32 (s : Arm64FastState) (idx : BitVec 5) : BitVec 32 :=
  (s.readVReg idx).truncate 32

/-- Write a 32-bit value zero-extended to 128 bits (`S0..S31`). -/
@[expose, inline] def writeVReg32 (s : Arm64FastState) (idx : BitVec 5) (val : BitVec 32) :
    Arm64FastState :=
  s.writeVReg idx (val.zeroExtend 128)

/-- Update `pc`, forcing to WHNF. -/
@[expose, inline] def withPc (s : Arm64FastState) (newPc : BitVec 64) : Arm64FastState :=
  forceBv64 newPc fun p => { s with pc := p }

/-- Advance `pc` by 4 bytes. -/
@[expose, inline] def advancePc (s : Arm64FastState) : Arm64FastState :=
  s.withPc (s.pc + 4#64)

/-- Update `sp`, forcing to WHNF. -/
@[expose, inline] def withSp (s : Arm64FastState) (newSp : BitVec 64) : Arm64FastState :=
  forceBv64 newSp fun sp' => { s with sp := sp' }

/-- Update `pstate`, canonicalizing all 4 condition flags to ground WHNF. -/
@[expose, inline] def withPState (s : Arm64FastState) (p : Arm64.PState) : Arm64FastState :=
  forcePState p fun p' => { s with pstate := p' }

/-- Update `fpsr`, forcing to WHNF. -/
@[expose, inline] def withFpsr (s : Arm64FastState) (f : BitVec 32) : Arm64FastState :=
  forceBv32 f fun f' => { s with fpsr := f' }

/-- Accumulate exception/saturation flags into `fpsr`. -/
@[expose, inline] def orFpsr (s : Arm64FastState) (flags : BitVec 32) : Arm64FastState :=
  s.withFpsr (s.fpsr ||| flags)

/-- Update `dit`, forcing to WHNF. -/
@[expose, inline] def withDit (s : Arm64FastState) (d : Bool) : Arm64FastState :=
  forceBool d fun d' => { s with dit := d' }

/-- Update `status`, forcing to WHNF. -/
@[expose, inline] def withStatus (s : Arm64FastState) (st : AsmCore.ExecStatus) : Arm64FastState :=
  forceExecStatus st fun st' => { s with status := st' }

/-- Update `mem`. -/
@[expose, inline] def withMem (s : Arm64FastState) (m : FastMem) : Arm64FastState :=
  { s with mem := m }

/-- Update `fs`, forcing the `FastFs` wrapper to WHNF. -/
@[expose, inline] def withFs (s : Arm64FastState) (newFs : FastFs) : Arm64FastState :=
  newFs.withForced fun fs' => { s with fs := fs' }

/-- Update `decCache`, forcing the root octal node to WHNF. -/
@[expose, inline] def withDecCache (s : Arm64FastState) (dc : DecCache) : Arm64FastState :=
  dc.force fun dc' => { s with decCache := dc' }

/-- Update `brk`, forcing to WHNF. -/
@[expose, inline] def withBrk (s : Arm64FastState) (newBrk : BitVec 64) : Arm64FastState :=
  forceBv64 newBrk fun b' => { s with brk := b' }

/-- Update `physMemAvail`, forcing to WHNF. -/
@[expose, inline] def withPhysMemAvail (s : Arm64FastState) (n : Nat) : Arm64FastState :=
  forceNat n fun n' => { s with physMemAvail := n' }

/-- Append trace events, forcing the trace list spine to WHNF. -/
@[expose] def appendTrace (s : Arm64FastState) (evs : List AsmCore.TraceEvent) : Arm64FastState :=
  forceListSpine (s.trace ++ evs) fun tr' => { s with trace := tr' }

/-- Update `sigAltStack`. -/
@[expose, inline] def withSigAltStack (s : Arm64FastState) (sas : AsmCore.SigAltStack) :
    Arm64FastState :=
  { s with sigAltStack := sas }

/-- Update `sigMask`, forcing to WHNF. -/
@[expose, inline] def withSigMask (s : Arm64FastState) (m : BitVec 64) : Arm64FastState :=
  forceBv64 m fun m' => { s with sigMask := m' }

/-- Update `sigPending`, forcing to WHNF. -/
@[expose, inline] def withSigPending (s : Arm64FastState) (p : BitVec 64) : Arm64FastState :=
  forceBv64 p fun p' => { s with sigPending := p' }

/-- Update `exclFails`. -/
@[expose, inline] def withExclFails (s : Arm64FastState) (ex : List Bool) : Arm64FastState :=
  forceList ex fun ex' => { s with exclFails := ex' }

/-- Update `ctTrace?`. -/
@[expose, inline] def withCtTrace? (s : Arm64FastState) (tr? : Option (List Arm64.Effect)) :
    Arm64FastState :=
  forceOption tr? fun t' => { s with ctTrace? := t' }

/-- Force hot fields of `Arm64FastState` to WHNF before passing the state to continuation `k`. -/
@[expose] def force {α : Type} (s : Arm64FastState) (k : Arm64FastState → α) : α :=
  Arm64FastState.casesOn (motive := fun _ => α) s
    fun regs vregs sp pc pstate fpsr tpidrEl0 dit exclFails status mem fs decCache
        brkStart brk physMemAvail trace sigActions sigAltStack sigMask sigPending
        trackCt ctTrace? =>
      forceR32 regs fun regs =>
      forceR32 vregs fun vregs =>
      forceBv64 sp fun sp =>
      forceBv64 pc fun pc =>
      forcePState pstate fun pstate =>
      forceBv32 fpsr fun fpsr =>
      forceBv64 tpidrEl0 fun tpidrEl0 =>
      forceBool dit fun dit =>
      forceExecStatus status fun status =>
      fs.withForced fun fs =>
      decCache.force fun decCache =>
      forceBv64 brk fun brk =>
      forceNat physMemAvail fun physMemAvail =>
        k ⟨regs, vregs, sp, pc, pstate, fpsr, tpidrEl0, dit, exclFails, status, mem, fs, decCache,
           brkStart, brk, physMemAvail, trace, sigActions, sigAltStack, sigMask, sigPending,
           trackCt, ctTrace?⟩

@[simp] theorem force_eq {α : Type} (s : Arm64FastState) (k : Arm64FastState → α) :
    s.force k = k s := by
  cases s
  simp only [force, forceR32_eq, forceBv64_eq, forcePState_eq, forceBv32_eq, forceBool_eq,
    forceExecStatus_eq, FastFs.withForced_eq, DecCache.force_eq, forceNat_eq]

theorem readReg64_toState (s : Arm64FastState) (r : Arm64.Reg) :
    s.toState.readReg64 r = s.readReg64 r := by
  cases r with
  | gpr idx =>
    simp only [Arm64.CpuState.readReg64, readReg64, toState, Arm64.RegFile.read]
    cases (idx == 31#5) <;> rfl
  | sp => rfl
  | xzr => rfl

theorem readReg32_toState (s : Arm64FastState) (r : Arm64.Reg) :
    s.toState.readReg32 r = s.readReg32 r := by
  simp only [Arm64.CpuState.readReg32, readReg32, readReg64_toState]

theorem readReg_toState (s : Arm64FastState) (w : Arm64.Width) (r : Arm64.Reg) :
    s.toState.readReg w r = s.readReg w r := by
  cases w <;> simp [Arm64.CpuState.readReg, readReg, readReg32_toState, readReg64_toState]

theorem readVReg_toState (s : Arm64FastState) (idx : BitVec 5) :
    s.toState.readVReg128 idx = s.readVReg idx := rfl

theorem toState_writeReg64 (s : Arm64FastState) (r : Arm64.Reg) (v : BitVec 64) :
    (s.writeReg64 r v).toState = s.toState.writeReg64 r v := by
  cases r with
  | gpr idx =>
    by_cases h31 : idx = 31#5
    · subst h31; simp [writeReg64, Arm64.CpuState.writeReg64]
    · have hb : (idx == 31#5) = false := beq_eq_false_iff_ne.mpr h31
      simp only [writeReg64, hb, Bool.cond_false, forceBv64_eq, forceR32_eq,
        Arm64.CpuState.writeReg64, Bool.false_eq_true, ↓reduceIte, toState]
      congr 1
      ext i
      simp [Arm64.RegFile.write, R32.get_set]
  | sp =>
    simp [writeReg64, Arm64.CpuState.writeReg64, toState, toOsState, getSigAction]
  | xzr =>
    simp [writeReg64, Arm64.CpuState.writeReg64]

theorem toState_writeReg32 (s : Arm64FastState) (r : Arm64.Reg) (v : BitVec 32) :
    (s.writeReg32 r v).toState = s.toState.writeReg32 r v :=
  toState_writeReg64 s r (v.zeroExtend 64)

theorem toState_writeReg (s : Arm64FastState) (w : Arm64.Width) (r : Arm64.Reg) (v : BitVec 64) :
    (s.writeReg w r v).toState = s.toState.writeReg w r v := by
  cases w <;> exact toState_writeReg64 s r _

private theorem sveState_empty_clearZHigh (idx : BitVec 5) :
    Arm64.SveState.empty.clearZHigh idx = Arm64.SveState.empty := by
  apply Arm64.SveState.ext <;> try rfl
  apply Arm64.ZHighFile.ext
  funext i
  by_cases hi : i = idx <;> simp [Arm64.SveState.empty, Arm64.SveState.clearZHigh,
    Arm64.ZHighFile.empty, Arm64.ZHighFile.write, hi]

theorem toState_writeVReg (s : Arm64FastState) (idx : BitVec 5) (v : BitVec 128) :
    (s.writeVReg idx v).toState = s.toState.writeVReg128 idx v := by
  simp only [writeVReg, forceBv128_eq, forceR32_eq, Arm64.CpuState.writeVReg128, toState,
    sveState_empty_clearZHigh]
  congr 1
  ext i
  simp [Arm64.VRegFile.write, R32.get_set]

theorem toState_withPc (s : Arm64FastState) (p : BitVec 64) :
    (s.withPc p).toState = s.toState.setPC p := by
  simp [withPc, Arm64.CpuState.setPC, toState, toOsState, getSigAction]

theorem toState_advancePc (s : Arm64FastState) :
    s.advancePc.toState = s.toState.advancePC :=
  toState_withPc s (s.pc + 4#64)

theorem toState_withSp (s : Arm64FastState) (sp' : BitVec 64) :
    (s.withSp sp').toState = { s.toState with sp := sp' } := by
  simp [withSp, toState, toOsState, getSigAction]

theorem toState_withPState (s : Arm64FastState) (p : Arm64.PState) :
    (s.withPState p).toState = s.toState.setPState p := by
  simp [withPState, Arm64.CpuState.setPState, toState, toOsState, getSigAction]

theorem toState_withFpsr (s : Arm64FastState) (f : BitVec 32) :
    (s.withFpsr f).toState = s.toState.setFpsr f := by
  simp [withFpsr, Arm64.CpuState.setFpsr, toState, toOsState, getSigAction]

theorem toState_withDit (s : Arm64FastState) (d : Bool) :
    (s.withDit d).toState = s.toState.setDit d := by
  simp [withDit, Arm64.CpuState.setDit, toState, toOsState, getSigAction]

theorem toState_withStatus (s : Arm64FastState) (st : AsmCore.ExecStatus) :
    (s.withStatus st).toState = s.toState.setStatus st := by
  simp [withStatus, Arm64.CpuState.setStatus, toState, toOsState, getSigAction]

theorem toState_withMem (s : Arm64FastState) (m : FastMem) :
    (s.withMem m).toState = s.toState.setMem m.toMem := rfl

theorem toState_withFs (s : Arm64FastState) (newFs : FastFs) :
    (s.withFs newFs).toState = s.toState.setFs newFs.toFsState := by
  simp [withFs, Arm64.CpuState.setFs, toState, toOsState, getSigAction]

theorem toState_withBrk (s : Arm64FastState) (b : BitVec 64) :
    (s.withBrk b).toState = s.toState.setBrk b := by
  simp [withBrk, Arm64.CpuState.setBrk, toState, toOsState, getSigAction]

theorem toState_withPhysMemAvail (s : Arm64FastState) (n : Nat) :
    (s.withPhysMemAvail n).toState = s.toState.setPhysMemAvail n := by
  simp [withPhysMemAvail, Arm64.CpuState.setPhysMemAvail, toState, toOsState, getSigAction]

theorem toState_appendTrace (s : Arm64FastState) (evs : List AsmCore.TraceEvent) :
    (s.appendTrace evs).toState = s.toState.appendTrace evs := by
  simp [appendTrace, Arm64.CpuState.appendTrace, toState, toOsState, getSigAction]

theorem toState_setSigAction (s : Arm64FastState) (sig : BitVec 32) (act : AsmCore.SigAction) :
    (s.setSigAction sig act).toState = s.toState.setSigAction sig act := by
  simp only [setSigAction, forceListSpine_eq, Arm64.CpuState.setSigAction, toState, toOsState]
  congr 1
  apply AsmCore.LinuxOsState.ext <;> try rfl
  funext q
  simp only [getSigAction, sigActionLookup_set]

end Arm64FastState

/-! ## 2. `Arm64PartialFastState`, Accessors, & Semantic Agreement (`Agrees`) -/

/-- Unified concrete + relocatable-`mmap` + byte-granular partial AArch64 execution state.
    Layers sparse provenance overlays (`gprTags`, `vregTags`, `pstatePoison`, `fpsrPoison`,
    `ditPoison`, `memTags`), a relocatable `mmap` table (`mmaps`, `nextMmapId`, `staticLoEnd`,
    `staticHiStart`), and optional guarded static memory ranges (`guardedStatic`) over
    `Arm64FastState`. -/
structure Arm64PartialFastState where
  fs            : Arm64FastState
  gprTags       : R32 RegTag := initRegTags
  vregTags      : R32 VRegTag := initVRegTags
  pstatePoison  : Bool := false
  fpsrPoison    : Bool := false
  ditPoison     : Bool := false
  memTags       : PartialMemTags := PartialMemTags.empty
  mmaps         : List MmapRegion := []
  nextMmapId    : Nat := 0
  staticLoEnd   : Nat := 0
  staticHiStart : Nat := 0
  guardedStatic : List (BitVec 64 × Nat) := []

/-- Returns `true` iff `[addr, addr + len)` overlaps any guarded static range in `gs`.
    Short-circuits to `false` in $O(1)$ when `gs = []`. -/
@[expose] def overlapsGuarded (gs : List (BitVec 64 × Nat)) (addr : BitVec 64) (len : Nat) :
    Bool :=
  match gs with
  | [] => false
  | _ =>
    gs.any fun (gAddr, gLen) =>
      decide (addr.toNat < gAddr.toNat + gLen ∧ gAddr.toNat < addr.toNat + len)

@[simp] theorem overlapsGuarded_nil (addr : BitVec 64) (len : Nat) :
    overlapsGuarded [] addr len = false := rfl

theorem overlapsGuarded_false_disjoint {gs : List (BitVec 64 × Nat)} {base : BitVec 64}
    {len : Nat} (h : overlapsGuarded gs base len = false) :
    ∀ p ∈ gs, ∀ a : BitVec 64,
      p.1.toNat ≤ a.toNat ∧ a.toNat < p.1.toNat + p.2 →
      ¬ (base.toNat ≤ a.toNat ∧ a.toNat < base.toNat + len) := by
  intro p hp a ha hba
  cases gs with
  | nil => cases hp
  | cons hd tl =>
    unfold overlapsGuarded at h
    have hnone := List.any_eq_false.mp h p hp
    simp only [decide_eq_true_eq] at hnone
    omega

theorem overlapsGuarded_false_not_inAddrRange {gs : List (BitVec 64 × Nat)} {base : BitVec 64}
    {len : Nat} (h : overlapsGuarded gs base len = false)
    (hbase : base.toNat + len ≤ 2 ^ 64) :
    ∀ p ∈ gs, p.1.toNat + p.2 ≤ 2 ^ 64 → ∀ a : BitVec 64,
      inAddrRange p.1 p.2 a = true → inAddrRange base len a = false := by
  intro p hp hwrap a ha
  have hpa := (inAddrRange_iff_bounds hwrap).mp ha
  have hdisj := overlapsGuarded_false_disjoint h p hp a hpa
  rw [Bool.eq_false_iff, ne_eq, inAddrRange_iff_bounds hbase]
  exact hdisj

/-- Proposition asserting that every byte in every guarded static range in `gs` has identical
    architectural memory cells in `m1` and `m2`. -/
@[expose] def GuardedPreserved (gs : List (BitVec 64 × Nat)) (m1 m2 : AsmCore.Memory) : Prop :=
  ∀ p ∈ gs, ∀ a : BitVec 64, inAddrRange p.1 p.2 a = true → m2.cells a = m1.cells a

theorem GuardedPreserved.refl (gs : List (BitVec 64 × Nat)) (m : AsmCore.Memory) :
    GuardedPreserved gs m m :=
  fun _ _ _ _ => rfl

theorem GuardedPreserved.trans {gs : List (BitVec 64 × Nat)} {m1 m2 m3 : AsmCore.Memory}
    (h12 : GuardedPreserved gs m1 m2) (h23 : GuardedPreserved gs m2 m3) :
    GuardedPreserved gs m1 m3 :=
  fun p hp a ha => (h23 p hp a ha).trans (h12 p hp a ha)

theorem GuardedPreserved.nil (m1 m2 : AsmCore.Memory) : GuardedPreserved [] m1 m2 :=
  fun _ hp => nomatch hp

theorem GuardedPreserved.of_eq {gs : List (BitVec 64 × Nat)} {m1 m2 : AsmCore.Memory}
    (h : m2 = m1) : GuardedPreserved gs m1 m2 := by
  subst h; exact GuardedPreserved.refl gs m2

/-- Side invariant asserting that every guarded static range `(addr, len) ∈ ps.guardedStatic`
    lies within `[0, USER_VA_LIMIT)` and every byte in range is mapped in `ps.fs.mem`.
    Via `Agrees.relDisjointStatic`, this guarantees active relocatable `mmap` regions never
    collide with guarded static bytes. -/
@[expose] def GuardedStaticMapped (ps : Arm64PartialFastState) : Prop :=
  ∀ p ∈ ps.guardedStatic,
    p.1.toNat + p.2 ≤ Arm64.USER_VA_LIMIT ∧
    ∀ a : BitVec 64, inAddrRange p.1 p.2 a = true → (ps.fs.mem.perm a).mapped = true

theorem guardedStaticMapped_nil {ps : Arm64PartialFastState} (h : ps.guardedStatic = []) :
    GuardedStaticMapped ps := by
  intro p hp; rw [h] at hp; cases hp

theorem guardedStaticMapped_of_same_perm {ps1 ps2 : Arm64PartialFastState}
    (hgs : ps2.guardedStatic = ps1.guardedStatic)
    (hperm : ∀ a : BitVec 64, a.toNat < Arm64.USER_VA_LIMIT →
      (ps1.fs.mem.perm a).mapped = true → (ps2.fs.mem.perm a).mapped = true)
    (h : GuardedStaticMapped ps1) : GuardedStaticMapped ps2 := by
  intro p hp
  rw [hgs] at hp
  obtain ⟨hlim, hmap⟩ := h p hp
  have hwrap : p.1.toNat + p.2 ≤ 2 ^ 64 := by unfold Arm64.USER_VA_LIMIT at hlim; omega
  refine ⟨hlim, fun a ha => ?_⟩
  have hbounds := (inAddrRange_iff_bounds hwrap).mp ha
  exact hperm a (by omega) (hmap a ha)

theorem guardedStaticMapped_of_mapped_preserved {ps1 ps2 : Arm64PartialFastState}
    (hgs : ps2.guardedStatic = ps1.guardedStatic)
    (hperm : ∀ p ∈ ps1.guardedStatic, ∀ a : BitVec 64, inAddrRange p.1 p.2 a = true →
      (ps1.fs.mem.perm a).mapped = true → (ps2.fs.mem.perm a).mapped = true)
    (h : GuardedStaticMapped ps1) : GuardedStaticMapped ps2 := by
  intro p hp
  rw [hgs] at hp
  obtain ⟨hlim, hmap⟩ := h p hp
  exact ⟨hlim, fun a ha => hperm p hp a ha (hmap a ha)⟩

/-- Computable checker for `GuardedStaticMapped ps` using `FastMem.fastAllMapped`. -/
@[expose] def checkGuardedStaticMapped (ps : Arm64PartialFastState) : Bool :=
  ps.guardedStatic.all fun (base, len) =>
    decide (base.toNat + len ≤ Arm64.USER_VA_LIMIT) && ps.fs.mem.fastAllMapped base len

namespace Arm64PartialFastState

/-- Lift a concrete `Arm64FastState` into a zero-overlay `Arm64PartialFastState` with static gap
    bounds `[staticLoEnd, staticHiStart)`. -/
@[expose] def ofConcrete (fs : Arm64FastState) (staticLoEnd staticHiStart : Nat) :
    Arm64PartialFastState :=
  { fs := fs, staticLoEnd := staticLoEnd, staticHiStart := staticHiStart }

/-- `O(1)` check that no dynamic `mmap` regions, memory tags, or flag poisons are active. -/
@[expose, inline] def isMemFlagsConcrete (ps : Arm64PartialFastState) : Bool :=
  ps.mmaps.isEmpty && ps.memTags.isEmpty && !ps.pstatePoison && !ps.fpsrPoison && !ps.ditPoison

/-- Fast check that every register, flag, memory byte, and `mmap` slot is concrete (enabling
    direct concrete fallback execution on `ps.fs.toState`). -/
@[expose, inline] def isPureConcrete (ps : Arm64PartialFastState) : Bool :=
  ps.mmaps.isEmpty && ps.memTags.isEmpty && !ps.pstatePoison && !ps.fpsrPoison && !ps.ditPoison &&
    r32All RegTag.isConc ps.gprTags && r32All VRegTag.isConc ps.vregTags

@[simp] theorem isPureConcrete_ofConcrete (fs : Arm64FastState) (lo hi : Nat) :
    (ofConcrete fs lo hi).isPureConcrete = true := rfl

/-- Force hot fields of `Arm64PartialFastState` to WHNF before invoking continuation `k`. -/
@[expose] def force {α : Type} (ps : Arm64PartialFastState) (k : Arm64PartialFastState → α) : α :=
  Arm64PartialFastState.casesOn (motive := fun _ => α) ps
    fun fs gprTags vregTags pstatePoison fpsrPoison ditPoison memTags mmaps nextMmapId
        staticLoEnd staticHiStart guardedStatic =>
      fs.force fun fs =>
      forceR32 gprTags fun gprTags =>
      forceR32 vregTags fun vregTags =>
      forceBool pstatePoison fun pstatePoison =>
      forceBool fpsrPoison fun fpsrPoison =>
      forceBool ditPoison fun ditPoison =>
      memTags.force fun memTags =>
      forceNat nextMmapId fun nextMmapId =>
        k ⟨fs, gprTags, vregTags, pstatePoison, fpsrPoison, ditPoison, memTags, mmaps, nextMmapId,
           staticLoEnd, staticHiStart, guardedStatic⟩

@[simp] theorem force_eq {α : Type} (ps : Arm64PartialFastState)
    (k : Arm64PartialFastState → α) : ps.force k = k ps := by
  cases ps
  simp only [force, Arm64FastState.force_eq, forceR32_eq, forceBool_eq, PartialMemTags.force_eq,
    forceNat_eq]

/-- Read the `RegTag` of register `r` (`SP` and `XZR` are always `.conc`). -/
@[expose] def getGprTag (ps : Arm64PartialFastState) : Arm64.Reg → RegTag
  | .gpr idx => cond (idx == 31#5) .conc (ps.gprTags.get idx)
  | .sp      => .conc
  | .xzr     => .conc

/-- Read the `VRegTag` of SIMD/FP register `i`. -/
@[expose, inline] def getVRegTag (ps : Arm64PartialFastState) (i : BitVec 5) : VRegTag :=
  ps.vregTags.get i

/-- Update a 64-bit register and its `RegTag` (`SP` updates only `fs.sp`; `XZR` is a no-op). -/
@[expose] def setReg64 (ps : Arm64PartialFastState) :
    Arm64.Reg → BitVec 64 → RegTag → Arm64PartialFastState
  | .gpr idx, val, tag =>
    cond (idx == 31#5) ps
      (tag.force fun tag' =>
        forceR32 (ps.gprTags.set idx tag') fun gt' =>
          { ps with fs := ps.fs.writeReg64 (.gpr idx) val, gprTags := gt' })
  | .sp, val, _ => { ps with fs := ps.fs.withSp val }
  | .xzr, _, _ => ps

/-- Update a 64-bit register with a concrete value (`.conc` tag). -/
@[expose, inline] def setReg64Conc (ps : Arm64PartialFastState) (r : Arm64.Reg)
    (val : BitVec 64) : Arm64PartialFastState :=
  ps.setReg64 r val .conc

/-- Update a 32-bit register (zero-extended to 64 bits) with truncated `RegTag`. -/
@[expose, inline] def setReg32 (ps : Arm64PartialFastState) (r : Arm64.Reg)
    (val : BitVec 32) (tag : RegTag) : Arm64PartialFastState :=
  ps.setReg64 r (val.zeroExtend 64) tag.trunc32

/-- Update a 128-bit SIMD/FP register and its `VRegTag`. -/
@[expose] def setVReg (ps : Arm64PartialFastState) (i : BitVec 5) (val : BitVec 128)
    (tag : VRegTag) : Arm64PartialFastState :=
  tag.force fun tag' =>
    forceR32 (ps.vregTags.set i tag') fun vt' =>
      { ps with fs := ps.fs.writeVReg i val, vregTags := vt' }

/-- Set concrete `pstate` and clear `pstatePoison`. -/
@[expose, inline] def setPState (ps : Arm64PartialFastState) (p : Arm64.PState) :
    Arm64PartialFastState :=
  { ps with fs := ps.fs.withPState p, pstatePoison := false }

/-- Mark `pstate` as unknown/poisoned. -/
@[expose, inline] def poisonPState (ps : Arm64PartialFastState) : Arm64PartialFastState :=
  { ps with pstatePoison := true }

/-- Set concrete `fpsr` and clear `fpsrPoison`. -/
@[expose, inline] def setFpsr (ps : Arm64PartialFastState) (f : BitVec 32) :
    Arm64PartialFastState :=
  { ps with fs := ps.fs.withFpsr f, fpsrPoison := false }

/-- Mark `fpsr` as unknown/poisoned. -/
@[expose, inline] def poisonFpsr (ps : Arm64PartialFastState) : Arm64PartialFastState :=
  { ps with fpsrPoison := true }

/-- Set `pc`. -/
@[expose, inline] def setPc (ps : Arm64PartialFastState) (newPc : BitVec 64) :
    Arm64PartialFastState :=
  { ps with fs := ps.fs.withPc newPc }

/-- Advance `pc` by 4 bytes. -/
@[expose, inline] def advancePc (ps : Arm64PartialFastState) : Arm64PartialFastState :=
  ps.setPc (ps.fs.pc + 4#64)

/-- Set `sp` (always concrete). -/
@[expose, inline] def setSp (ps : Arm64PartialFastState) (newSp : BitVec 64) :
    Arm64PartialFastState :=
  { ps with fs := ps.fs.withSp newSp }

/-- Set concrete `PSTATE.DIT` and clear `ditPoison`. -/
@[expose, inline] def setDit (ps : Arm64PartialFastState) (d : Bool) : Arm64PartialFastState :=
  { ps with fs := ps.fs.withDit d, ditPoison := false }

/-- Mark `PSTATE.DIT` as unknown/poisoned. -/
@[expose, inline] def poisonDit (ps : Arm64PartialFastState) : Arm64PartialFastState :=
  { ps with ditPoison := true }

/-- Set execution status. -/
@[expose, inline] def setStatus (ps : Arm64PartialFastState) (st : AsmCore.ExecStatus) :
    Arm64PartialFastState :=
  { ps with fs := ps.fs.withStatus st }

/-- Update the frozen instruction decode cache. -/
@[expose, inline] def setDecCache (ps : Arm64PartialFastState) (dc : DecCache) :
    Arm64PartialFastState :=
  { ps with fs := ps.fs.withDecCache dc }

/-- Update the list of guarded static address ranges `[addr, addr + len)` that normal execution
    steps and static VMA operations must not overwrite or unmap. -/
@[expose, inline] def withGuardedStatic (ps : Arm64PartialFastState)
    (gs : List (BitVec 64 × Nat)) : Arm64PartialFastState :=
  { ps with guardedStatic := gs }

/-- Check whether `ra` is a static address overlapping `ps.guardedStatic` for `len` bytes.
    Short-circuits to `false` in $O(1)$ when `ps.guardedStatic = []`. -/
@[expose, inline] def resolvedOverlapsGuarded (ps : Arm64PartialFastState)
    (ra : ResolvedAddr) (len : Nat) : Bool :=
  match ps.guardedStatic with
  | [] => false
  | _ => ra.isStatic && overlapsGuarded ps.guardedStatic ra.shadowEa len

@[simp] theorem setReg64_guardedStatic (ps : Arm64PartialFastState) (r : Arm64.Reg)
    (val : BitVec 64) (tag : RegTag) :
    (ps.setReg64 r val tag).guardedStatic = ps.guardedStatic := by
  cases r with
  | gpr idx =>
    simp only [setReg64, RegTag.force_eq, forceR32_eq]
    cases (idx == 31#5) <;> rfl
  | sp | xzr => rfl

@[simp] theorem setReg64_fs_mem (ps : Arm64PartialFastState) (r : Arm64.Reg)
    (val : BitVec 64) (tag : RegTag) :
    (ps.setReg64 r val tag).fs.mem = ps.fs.mem := by
  cases r with
  | gpr idx =>
    simp only [setReg64, RegTag.force_eq, forceR32_eq, Arm64FastState.writeReg64, forceBv64_eq]
    cases (idx == 31#5) <;> rfl
  | sp => simp [setReg64, Arm64FastState.withSp]
  | xzr => rfl

@[simp] theorem setReg64Conc_guardedStatic (ps : Arm64PartialFastState) (r : Arm64.Reg)
    (val : BitVec 64) : (ps.setReg64Conc r val).guardedStatic = ps.guardedStatic :=
  setReg64_guardedStatic ps r val .conc

@[simp] theorem setReg64Conc_fs_mem (ps : Arm64PartialFastState) (r : Arm64.Reg)
    (val : BitVec 64) : (ps.setReg64Conc r val).fs.mem = ps.fs.mem :=
  setReg64_fs_mem ps r val .conc

@[simp] theorem setReg32_guardedStatic (ps : Arm64PartialFastState) (r : Arm64.Reg)
    (val : BitVec 32) (tag : RegTag) :
    (ps.setReg32 r val tag).guardedStatic = ps.guardedStatic :=
  setReg64_guardedStatic ps r (val.zeroExtend 64) tag.trunc32

@[simp] theorem setReg32_fs_mem (ps : Arm64PartialFastState) (r : Arm64.Reg)
    (val : BitVec 32) (tag : RegTag) :
    (ps.setReg32 r val tag).fs.mem = ps.fs.mem :=
  setReg64_fs_mem ps r (val.zeroExtend 64) tag.trunc32

@[simp] theorem setVReg_guardedStatic (ps : Arm64PartialFastState) (i : BitVec 5)
    (val : BitVec 128) (tag : VRegTag) :
    (ps.setVReg i val tag).guardedStatic = ps.guardedStatic := by
  simp [setVReg]

@[simp] theorem setVReg_fs_mem (ps : Arm64PartialFastState) (i : BitVec 5)
    (val : BitVec 128) (tag : VRegTag) :
    (ps.setVReg i val tag).fs.mem = ps.fs.mem := by
  simp [setVReg, Arm64FastState.writeVReg]

@[simp] theorem setPState_guardedStatic (ps : Arm64PartialFastState) (p : Arm64.PState) :
    (ps.setPState p).guardedStatic = ps.guardedStatic := rfl

@[simp] theorem setPState_fs_mem (ps : Arm64PartialFastState) (p : Arm64.PState) :
    (ps.setPState p).fs.mem = ps.fs.mem := by
  simp [setPState, Arm64FastState.withPState]

@[simp] theorem poisonPState_guardedStatic (ps : Arm64PartialFastState) :
    ps.poisonPState.guardedStatic = ps.guardedStatic := rfl

@[simp] theorem poisonPState_fs_mem (ps : Arm64PartialFastState) :
    ps.poisonPState.fs.mem = ps.fs.mem := rfl

@[simp] theorem setFpsr_guardedStatic (ps : Arm64PartialFastState) (f : BitVec 32) :
    (ps.setFpsr f).guardedStatic = ps.guardedStatic := rfl

@[simp] theorem setFpsr_fs_mem (ps : Arm64PartialFastState) (f : BitVec 32) :
    (ps.setFpsr f).fs.mem = ps.fs.mem := by
  simp [setFpsr, Arm64FastState.withFpsr]

@[simp] theorem poisonFpsr_guardedStatic (ps : Arm64PartialFastState) :
    ps.poisonFpsr.guardedStatic = ps.guardedStatic := rfl

@[simp] theorem poisonFpsr_fs_mem (ps : Arm64PartialFastState) :
    ps.poisonFpsr.fs.mem = ps.fs.mem := rfl

@[simp] theorem setPc_guardedStatic (ps : Arm64PartialFastState) (newPc : BitVec 64) :
    (ps.setPc newPc).guardedStatic = ps.guardedStatic := rfl

@[simp] theorem setPc_fs_mem (ps : Arm64PartialFastState) (newPc : BitVec 64) :
    (ps.setPc newPc).fs.mem = ps.fs.mem := by
  simp [setPc, Arm64FastState.withPc]

@[simp] theorem advancePc_guardedStatic (ps : Arm64PartialFastState) :
    ps.advancePc.guardedStatic = ps.guardedStatic := rfl

@[simp] theorem advancePc_fs_mem (ps : Arm64PartialFastState) :
    ps.advancePc.fs.mem = ps.fs.mem := by
  simp [advancePc]

@[simp] theorem setSp_guardedStatic (ps : Arm64PartialFastState) (newSp : BitVec 64) :
    (ps.setSp newSp).guardedStatic = ps.guardedStatic := rfl

@[simp] theorem setSp_fs_mem (ps : Arm64PartialFastState) (newSp : BitVec 64) :
    (ps.setSp newSp).fs.mem = ps.fs.mem := by
  simp [setSp, Arm64FastState.withSp]

@[simp] theorem setDit_guardedStatic (ps : Arm64PartialFastState) (d : Bool) :
    (ps.setDit d).guardedStatic = ps.guardedStatic := rfl

@[simp] theorem setDit_fs_mem (ps : Arm64PartialFastState) (d : Bool) :
    (ps.setDit d).fs.mem = ps.fs.mem := by
  simp [setDit, Arm64FastState.withDit]

@[simp] theorem poisonDit_guardedStatic (ps : Arm64PartialFastState) :
    ps.poisonDit.guardedStatic = ps.guardedStatic := rfl

@[simp] theorem poisonDit_fs_mem (ps : Arm64PartialFastState) :
    ps.poisonDit.fs.mem = ps.fs.mem := rfl

@[simp] theorem setStatus_guardedStatic (ps : Arm64PartialFastState) (st : AsmCore.ExecStatus) :
    (ps.setStatus st).guardedStatic = ps.guardedStatic := rfl

@[simp] theorem setStatus_fs_mem (ps : Arm64PartialFastState) (st : AsmCore.ExecStatus) :
    (ps.setStatus st).fs.mem = ps.fs.mem := by
  simp [setStatus, Arm64FastState.withStatus]

@[simp] theorem setDecCache_guardedStatic (ps : Arm64PartialFastState) (dc : DecCache) :
    (ps.setDecCache dc).guardedStatic = ps.guardedStatic := rfl

@[simp] theorem setDecCache_fs_mem (ps : Arm64PartialFastState) (dc : DecCache) :
    (ps.setDecCache dc).fs.mem = ps.fs.mem := by
  simp [setDecCache, Arm64FastState.withDecCache]

@[simp] theorem withGuardedStatic_guardedStatic (ps : Arm64PartialFastState)
    (gs : List (BitVec 64 × Nat)) :
    (ps.withGuardedStatic gs).guardedStatic = gs := rfl

@[simp] theorem withGuardedStatic_fs (ps : Arm64PartialFastState)
    (gs : List (BitVec 64 × Nat)) :
    (ps.withGuardedStatic gs).fs = ps.fs := rfl

/-- Extensional semantic agreement between partial state `ps` and architectural state `s` under
    relocatable `mmap` placement map `ρ : Nat → BitVec 64`. -/
structure Agrees (ρ : Nat → BitVec 64) (ps : Arm64PartialFastState) (s : Arm64.State) : Prop where
  status            : s.status = ps.fs.status
  pc                : s.pc = ps.fs.pc
  sp                : s.sp = ps.fs.sp
  tpidrEl0          : s.tpidrEl0 = ps.fs.tpidrEl0
  dit               : ps.ditPoison = false → s.dit = ps.fs.dit
  exclFails         : s.exclFails = ps.fs.exclFails
  pstate            : ps.pstatePoison = false → s.pstate = ps.fs.pstate
  fpsr              : ps.fpsrPoison = false → s.fpsr = ps.fs.fpsr
  gprs              : ∀ i : BitVec 5, i ≠ 31#5 →
                        (ps.gprTags.get i).agrees ρ (ps.fs.regs.get i) (s.regs.read i)
  vregs             : ∀ i : BitVec 5,
                        (ps.vregTags.get i).agrees ρ (ps.fs.vregs.get i) (s.vregs.read i)
  fs                : ps.fs.fs.Agrees s.os.fs
  brkStart          : s.os.brkStart = ps.fs.brkStart
  brk               : s.os.brk = ps.fs.brk
  physMemAvail      : s.os.physMemAvail = ps.fs.physMemAvail
  trace             : s.os.trace = ps.fs.trace
  sigActions        : ∀ sig : BitVec 32, s.os.sigActions sig = ps.fs.getSigAction sig
  sigAltStack       : s.os.sigAltStack = ps.fs.sigAltStack
  sigMask           : s.os.sigMask = ps.fs.sigMask
  sigPending        : s.os.sigPending = ps.fs.sigPending
  sigInv            : AtomSep.SigStateInvState s
  userVa            : AtomSep.UserVaMappedMem s.mem
  mmapsWf           : MmapsWellFormed ps.mmaps
  placementOk       : MmapPlacementOk Arm64.USER_VA_LIMIT ps.staticLoEnd ps.staticHiStart ps.mmaps ρ
  mmapIdsLt         : ∀ r ∈ ps.mmaps, r.id < ps.nextMmapId
  nextMmapIdLe      : ps.nextMmapId ≤ MAX_MMAP_REGIONS
  gprTagsIdsLt      : ∀ i : BitVec 5, i ≠ 31#5 → (ps.gprTags.get i).idsLt ps.nextMmapId
  vregTagsIdsLt     : ∀ i : BitVec 5, (ps.vregTags.get i).idsLt ps.nextMmapId
  memTagsIdsLt      : ps.memTags.idsLt ps.nextMmapId
  staticMem         : ∀ a : BitVec 64, a.toNat < Arm64.USER_VA_LIMIT →
                        (∀ r ∈ ps.mmaps, ¬ InActiveMmap ρ r a) →
                        s.mem.perm a = ps.fs.mem.perm a ∧
                        s.mem.vmMeta a = ps.fs.mem.vmMeta a ∧
                        ((ps.fs.mem.perm a).mapped = true →
                          (ps.memTags.get a).agrees ρ (ps.fs.mem.read8 a) (s.mem.read8 a))
  mmapMem           : ∀ r ∈ ps.mmaps, r.active = true → ∀ off < r.len,
                        let sa := r.shadowBase + BitVec.ofNat 64 off
                        let ra := ρ r.id + BitVec.ofNat 64 off
                        s.mem.perm ra = ps.fs.mem.perm sa ∧
                        s.mem.vmMeta ra = ps.fs.mem.vmMeta sa ∧
                        (ps.memTags.get sa).agrees ρ (ps.fs.mem.read8 sa) (s.mem.read8 ra)
  relDisjointStatic : ∀ r ∈ ps.mmaps, r.active = true → ∀ off < r.len,
                        ps.fs.mem.perm (ρ r.id + BitVec.ofNat 64 off) = none
  shadowMapped      : ∀ r ∈ ps.mmaps, r.active = true → ∀ off < r.len,
                        (ps.fs.mem.perm (r.shadowBase + BitVec.ofNat 64 off)).mapped = true
  gapUnmapped       : ∀ a : BitVec 64, ps.staticLoEnd ≤ a.toNat → a.toNat < ps.staticHiStart →
                        (∀ r ∈ ps.mmaps, ¬ InActiveMmap ρ r a) → s.mem.cells a = none
  shadowGapUnmapped : ∀ a : BitVec 64, ps.staticLoEnd ≤ a.toNat → a.toNat < ps.staticHiStart →
                        ps.fs.mem.perm a = none
  shadowFresh       : ∀ a : BitVec 64,
                        SHADOW_MMAP_BASE + ps.nextMmapId * SHADOW_MMAP_STRIDE ≤ a.toNat →
                        ps.fs.mem.perm a = none
  permSound         : ps.fs.mem.PermSound
  noLazyFree        : ps.fs.mem.NoLazyFree
  decCacheInv       : ps.fs.decCache.Inv s.mem
  brkBounds         : ps.fs.brkStart.toNat ≤ ps.fs.brk.toNat ∧
                        ps.fs.brk.toNat ≤ ps.staticLoEnd

/-- `Arm64PartialFastState.Agrees` is invariant under updates to `s.sve`. -/
theorem Agrees.setSve {ρ : Nat → BitVec 64} {ps : Arm64PartialFastState} {s : Arm64.State}
    (h : ps.Agrees ρ s) (sve' : Arm64.SveState) :
    ps.Agrees ρ { s with sve := sve' } :=
  { h with }

/-! ### `idsLt` Preservation Helpers for Tags -/

theorem ByteTag8.idsLt_trunc32 {n : Nat} {bs : ByteTag8} (h : bs.idsLt n) :
    bs.trunc32.idsLt n := by
  intro j hj
  rw [ByteTag8.get_trunc32 bs hj]
  split
  · exact h j hj
  · trivial

theorem RegTag.idsLt_toByteTag8 {n : Nat} {t : RegTag} (h : t.idsLt n) :
    t.toByteTag8.idsLt n := by
  cases t with
  | conc => intro j _; simp [RegTag.toByteTag8, ByteTag.idsLt]
  | unknown => intro j _; simp [RegTag.toByteTag8, ByteTag.idsLt]
  | relPtr id off =>
    intro j hj
    simp only [RegTag.toByteTag8, ByteTag8.get_ofRelPtr _ _ hj, ByteTag.idsLt]
    exact h
  | negRelPtr _ _ => intro j _; simp [RegTag.toByteTag8, ByteTag.idsLt]
  | bytes bs => exact h

theorem RegTag.idsLt_ofByteTag8 {n : Nat} {bs : ByteTag8} (h : bs.idsLt n) :
    (RegTag.ofByteTag8 bs).idsLt n := by
  unfold RegTag.ofByteTag8
  split
  · trivial
  · split
    · trivial
    · cases has : bs.asRelPtr? with
      | none => exact h
      | some p =>
        rcases p with ⟨id, off⟩
        have hrel := (ByteTag8.asRelPtr?_iff bs id off).mp has
        have h0 := h 0 (by omega)
        rw [hrel, ByteTag8.get_ofRelPtr id off (by omega)] at h0
        exact h0

theorem RegTag.idsLt_trunc32 {n : Nat} {t : RegTag} (h : t.idsLt n) :
    t.trunc32.idsLt n := by
  cases t with
  | conc => trivial
  | unknown => exact ByteTag8.idsLt_trunc32 (fun j _ => by simp [ByteTag.idsLt])
  | relPtr id off =>
    exact ByteTag8.idsLt_trunc32 (RegTag.idsLt_toByteTag8 h)
  | negRelPtr _ _ => exact ByteTag8.idsLt_trunc32 (fun j _ => by simp [ByteTag.idsLt])
  | bytes bs =>
    exact RegTag.idsLt_ofByteTag8 (ByteTag8.idsLt_trunc32 h)

theorem RegTag.idsLt_byteTag {n : Nat} {t : RegTag} (h : t.idsLt n) {j : Nat} (hj : j < 8) :
    (t.byteTag j).idsLt n :=
  RegTag.idsLt_toByteTag8 h j hj

theorem VRegTag.idsLt_ofByteTag8s {n : Nat} {lo hi : ByteTag8}
    (hlo : lo.idsLt n) (hhi : hi.idsLt n) :
    (VRegTag.ofByteTag8s lo hi).idsLt n := by
  unfold VRegTag.idsLt
  rw [VRegTag.lo8_ofByteTag8s, VRegTag.hi8_ofByteTag8s]
  exact ⟨hlo, hhi⟩

theorem VRegTag.idsLt_poisonHi64 {n : Nat} {t : VRegTag} (h : t.idsLt n) :
    t.poisonHi64.idsLt n := by
  cases t with
  | conc =>
    exact ⟨fun j _ => by simp [VRegTag.poisonHi64, VRegTag.lo8, ByteTag.idsLt],
           fun j _ => by simp [VRegTag.poisonHi64, VRegTag.hi8, ByteTag.idsLt]⟩
  | hiUnknown =>
    exact ⟨fun j _ => by simp [VRegTag.poisonHi64, VRegTag.lo8, ByteTag.idsLt],
           fun j _ => by simp [VRegTag.poisonHi64, VRegTag.hi8, ByteTag.idsLt]⟩
  | unknown =>
    exact ⟨fun j _ => by simp [VRegTag.poisonHi64, VRegTag.lo8, ByteTag.idsLt],
           fun j _ => by simp [VRegTag.poisonHi64, VRegTag.hi8, ByteTag.idsLt]⟩
  | bytes lo hi =>
    exact VRegTag.idsLt_ofByteTag8s h.1 (fun j _ => by simp [ByteTag.idsLt])

theorem PartialMemTags.idsLt_get1 {n : Nat} {mt : PartialMemTags} (h : mt.idsLt n) (a : BitVec 64) :
    (mt.get1 a).idsLt n := by
  intro j hj
  rw [PartialMemTags.get_get1 mt a hj]
  split
  · exact h a
  · trivial

theorem PartialMemTags.idsLt_get2 {n : Nat} {mt : PartialMemTags} (h : mt.idsLt n) (a : BitVec 64) :
    (mt.get2 a).idsLt n := by
  intro j hj
  rw [PartialMemTags.get_get2 mt a hj]
  split
  · exact h (a + BitVec.ofNat 64 j)
  · trivial

theorem PartialMemTags.idsLt_get4 {n : Nat} {mt : PartialMemTags} (h : mt.idsLt n) (a : BitVec 64) :
    (mt.get4 a).idsLt n := by
  intro j hj
  rw [PartialMemTags.get_get4 mt a hj]
  split
  · exact h (a + BitVec.ofNat 64 j)
  · trivial

theorem PartialMemTags.idsLt_get8 {n : Nat} {mt : PartialMemTags} (h : mt.idsLt n) (a : BitVec 64) :
    (mt.get8 a).idsLt n := by
  intro j hj
  rw [PartialMemTags.get_get8 mt a hj]
  exact h (a + BitVec.ofNat 64 j)

theorem PartialMemTags.idsLt_getReg1 {n : Nat} {mt : PartialMemTags} (h : mt.idsLt n)
    (a : BitVec 64) : (mt.getReg1 a).idsLt n := by
  unfold PartialMemTags.getReg1
  split
  · trivial
  · exact RegTag.idsLt_ofByteTag8 (PartialMemTags.idsLt_get1 h a)

theorem PartialMemTags.idsLt_getReg2 {n : Nat} {mt : PartialMemTags} (h : mt.idsLt n)
    (a : BitVec 64) : (mt.getReg2 a).idsLt n := by
  unfold PartialMemTags.getReg2
  split
  · trivial
  · exact RegTag.idsLt_ofByteTag8 (PartialMemTags.idsLt_get2 h a)

theorem PartialMemTags.idsLt_getReg4 {n : Nat} {mt : PartialMemTags} (h : mt.idsLt n)
    (a : BitVec 64) : (mt.getReg4 a).idsLt n := by
  unfold PartialMemTags.getReg4
  split
  · trivial
  · exact RegTag.idsLt_ofByteTag8 (PartialMemTags.idsLt_get4 h a)

theorem PartialMemTags.idsLt_getReg8 {n : Nat} {mt : PartialMemTags} (h : mt.idsLt n)
    (a : BitVec 64) : (mt.getReg8 a).idsLt n := by
  unfold PartialMemTags.getReg8
  split
  · trivial
  · exact RegTag.idsLt_ofByteTag8 (PartialMemTags.idsLt_get8 h a)

theorem PartialMemTags.idsLt_get16 {n : Nat} {mt : PartialMemTags} (h : mt.idsLt n)
    (a : BitVec 64) : (mt.get16 a).idsLt n := by
  unfold PartialMemTags.get16
  split
  · exact ⟨fun j _ => by simp [VRegTag.lo8, ByteTag.idsLt],
           fun j _ => by simp [VRegTag.hi8, ByteTag.idsLt]⟩
  · exact VRegTag.idsLt_ofByteTag8s
      (PartialMemTags.idsLt_get8 h a) (PartialMemTags.idsLt_get8 h (a + 8#64))

theorem PartialMemTags.idsLt_markUninitRanges {n : Nat} {mt : PartialMemTags}
    (ranges : List (BitVec 64 × Nat)) (h : mt.idsLt n) :
    (mt.markUninitRanges ranges).idsLt n := by
  induction ranges generalizing mt with
  | nil => exact h
  | cons r rest ih =>
    exact ih (PartialMemTags.idsLt_markUninitRange r.1 r.2 h)

theorem PartialMemTags.idsLt_clearRanges {n : Nat} {mt : PartialMemTags}
    (ranges : List (BitVec 64 × Nat)) (h : mt.idsLt n) :
    (mt.clearRanges ranges).idsLt n := by
  induction ranges generalizing mt with
  | nil => exact h
  | cons r rest ih =>
    exact ih (PartialMemTags.idsLt_clearRange r.1 r.2 h)

/-! ### Derived `Agrees` Properties & Register/Flag Update Lemmas -/

private theorem isLazyFree_eq_of_vmMeta_eq {m1 m2 : AsmCore.Memory} {a1 a2 : BitVec 64}
    (h : m1.vmMeta a1 = m2.vmMeta a2) : m1.isLazyFree a1 = m2.isLazyFree a2 := by
  unfold AsmCore.Mem.isLazyFree
  unfold AsmCore.Mem.vmMeta at h
  cases hc1 : m1.cells a1 <;> cases hc2 : m2.cells a2
  · rfl
  · rename_i cb2; rcases cb2 with ⟨_ | ⟨p2, v2⟩, b2⟩ <;> simp [hc1, hc2] at h ⊢
  · rename_i cb1; rcases cb1 with ⟨_ | ⟨p1, v1⟩, b1⟩ <;> simp [hc1, hc2] at h ⊢
  · rename_i cb1 cb2
    rcases cb1 with ⟨_ | ⟨p1, v1⟩, b1⟩ <;> rcases cb2 with ⟨_ | ⟨p2, v2⟩, b2⟩ <;>
      simp [hc1, hc2] at h ⊢
    rw [h]

private theorem metaReadable_eq_of_vmMeta_eq {m1 m2 : AsmCore.Memory} {a1 a2 : BitVec 64}
    (h : m1.vmMeta a1 = m2.vmMeta a2) : m1.metaReadable a1 = m2.metaReadable a2 := by
  unfold AsmCore.Mem.metaReadable
  unfold AsmCore.Mem.vmMeta at h
  cases hc1 : m1.cells a1 <;> cases hc2 : m2.cells a2
  · rfl
  · rename_i cb2; rcases cb2 with ⟨_ | ⟨p2, v2⟩, b2⟩ <;> simp [hc1, hc2] at h ⊢
  · rename_i cb1; rcases cb1 with ⟨_ | ⟨p1, v1⟩, b1⟩ <;> simp [hc1, hc2] at h ⊢
  · rename_i cb1 cb2
    rcases cb1 with ⟨_ | ⟨p1, v1⟩, b1⟩ <;> rcases cb2 with ⟨_ | ⟨p2, v2⟩, b2⟩ <;>
      simp [hc1, hc2] at h ⊢
    rw [h]

private theorem bv64_add_sub_toNat {b a : BitVec 64} (hle : b.toNat ≤ a.toNat) :
    b + BitVec.ofNat 64 (a.toNat - b.toNat) = a := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  have hlt : a.toNat - b.toNat < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt hlt, Nat.add_sub_of_le hle, Nat.mod_eq_of_lt a.isLt]

private theorem bv64_add_sub_cancel_left (a b : BitVec 64) : (a + b) - a = b := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_add]
  omega

private theorem bv64_add_sub_cancel_right (a b : BitVec 64) : a + (b - a) = b := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub]
  omega

/-- `Agrees` implies every byte in the architectural memory `s.mem` has `isLazyFree = false`. -/
theorem Agrees.actual_isLazyFree_false {ρ : Nat → BitVec 64} {ps : Arm64PartialFastState}
    {s : Arm64.State} (h : ps.Agrees ρ s) (a : BitVec 64) : s.mem.isLazyFree a = false := by
  by_cases hva : a.toNat < Arm64.USER_VA_LIMIT
  · by_cases hin : ∃ r ∈ ps.mmaps, InActiveMmap ρ r a
    · rcases hin with ⟨r, hr, hact, hlo, hhi⟩
      have hoff : a.toNat - (ρ r.id).toNat < r.len := by omega
      have hvm := (h.mmapMem r hr hact (a.toNat - (ρ r.id).toNat) hoff).2.1
      rw [bv64_add_sub_toNat hlo, FastMem.vmMeta_eq] at hvm
      rw [isLazyFree_eq_of_vmMeta_eq hvm]
      exact h.noLazyFree _
    · have hno : ∀ r ∈ ps.mmaps, ¬ InActiveMmap ρ r a := fun r hr hia => hin ⟨r, hr, hia⟩
      have hvm := (h.staticMem a hva hno).2.1
      rw [FastMem.vmMeta_eq] at hvm
      rw [isLazyFree_eq_of_vmMeta_eq hvm]
      exact h.noLazyFree a
  · unfold AsmCore.Mem.isLazyFree
    cases hc : s.mem.cells a with
    | none => rfl
    | some cb =>
      rcases cb with ⟨_ | ⟨p, v⟩, b⟩
      · rfl
      · exfalso
        have hmap : (s.mem.perm a).mapped = true := by simp [AsmCore.Mem.perm, hc]
        exact hva (h.userVa a hmap)

theorem Agrees.readReg64_agrees {ρ : Nat → BitVec 64} {ps : Arm64PartialFastState}
    {s : Arm64.State} (h : ps.Agrees ρ s) (r : Arm64.Reg) :
    (ps.getGprTag r).agrees ρ (ps.fs.readReg64 r) (s.readReg64 r) := by
  cases r with
  | gpr idx =>
    by_cases h31 : idx = 31#5
    · subst h31; simp [getGprTag, Arm64FastState.readReg64, Arm64.CpuState.readReg64, RegTag.agrees]
    · have hb : (idx == 31#5) = false := beq_eq_false_iff_ne.mpr h31
      simp only [getGprTag, Arm64FastState.readReg64, Arm64.CpuState.readReg64, hb,
        Bool.cond_false, Bool.false_eq_true, ↓reduceIte]
      exact h.gprs idx h31
  | sp => exact h.sp
  | xzr => rfl

theorem Agrees.readReg64_eq_of_conc {ρ : Nat → BitVec 64} {ps : Arm64PartialFastState}
    {s : Arm64.State} (h : ps.Agrees ρ s) {r : Arm64.Reg} (hc : ps.getGprTag r = .conc) :
    s.readReg64 r = ps.fs.readReg64 r := by
  have hag := h.readReg64_agrees r
  rw [hc] at hag
  exact hag

theorem Agrees.readReg64_idsLt {ρ : Nat → BitVec 64} {ps : Arm64PartialFastState}
    {s : Arm64.State} (h : ps.Agrees ρ s) (r : Arm64.Reg) :
    (ps.getGprTag r).idsLt ps.nextMmapId := by
  cases r with
  | gpr idx =>
    by_cases h31 : idx = 31#5
    · subst h31; simp [getGprTag, RegTag.idsLt]
    · have hb : (idx == 31#5) = false := beq_eq_false_iff_ne.mpr h31
      simp only [getGprTag, hb, Bool.cond_false]
      exact h.gprTagsIdsLt idx h31
  | sp | xzr => trivial

theorem Agrees.readVReg_agrees {ρ : Nat → BitVec 64} {ps : Arm64PartialFastState}
    {s : Arm64.State} (h : ps.Agrees ρ s) (i : BitVec 5) :
    (ps.getVRegTag i).agrees ρ (ps.fs.readVReg i) (s.readVReg128 i) :=
  h.vregs i

theorem Agrees.readVReg_eq_of_conc {ρ : Nat → BitVec 64} {ps : Arm64PartialFastState}
    {s : Arm64.State} (h : ps.Agrees ρ s) {i : BitVec 5} (hc : ps.getVRegTag i = .conc) :
    s.readVReg128 i = ps.fs.readVReg i := by
  have hag := h.readVReg_agrees i
  rw [hc] at hag
  exact hag

/-- Transport `Agrees` across a placement map `ρ'` agreeing with `ρ` on all allocated IDs
    `id < ps.nextMmapId` (used when allocating a fresh `mmap` region at `ps.nextMmapId`). -/
theorem Agrees.of_env_eq {ρ ρ' : Nat → BitVec 64} {ps : Arm64PartialFastState} {s : Arm64.State}
    (h : ps.Agrees ρ s) (henv : ∀ id < ps.nextMmapId, ρ' id = ρ id) :
    ps.Agrees ρ' s := by
  have hin_iff : ∀ r ∈ ps.mmaps, ∀ a, InActiveMmap ρ' r a ↔ InActiveMmap ρ r a := by
    intro r hr a
    have heq : ρ' r.id = ρ r.id := henv r.id (h.mmapIdsLt r hr)
    simp [InActiveMmap, heq]
  refine
    { status := h.status
      pc := h.pc
      sp := h.sp
      tpidrEl0 := h.tpidrEl0
      dit := h.dit
      exclFails := h.exclFails
      pstate := h.pstate
      fpsr := h.fpsr
      gprs := fun i hi => RegTag.agrees_of_env_eq (h.gprTagsIdsLt i hi) henv (h.gprs i hi)
      vregs := fun i => VRegTag.agrees_of_env_eq (h.vregTagsIdsLt i) henv (h.vregs i)
      fs := h.fs
      brkStart := h.brkStart
      brk := h.brk
      physMemAvail := h.physMemAvail
      trace := h.trace
      sigActions := h.sigActions
      sigAltStack := h.sigAltStack
      sigMask := h.sigMask
      sigPending := h.sigPending
      sigInv := h.sigInv
      userVa := h.userVa
      mmapsWf := h.mmapsWf
      placementOk := ?_
      mmapIdsLt := h.mmapIdsLt
      nextMmapIdLe := h.nextMmapIdLe
      gprTagsIdsLt := h.gprTagsIdsLt
      vregTagsIdsLt := h.vregTagsIdsLt
      memTagsIdsLt := h.memTagsIdsLt
      staticMem := ?_
      mmapMem := ?_
      relDisjointStatic := fun r hr hact off hoff => by
        rw [henv r.id (h.mmapIdsLt r hr)]
        exact h.relDisjointStatic r hr hact off hoff
      shadowMapped := h.shadowMapped
      gapUnmapped := fun a hlo hhi hno =>
        h.gapUnmapped a hlo hhi (fun r hr hia => hno r hr ((hin_iff r hr a).mpr hia))
      shadowGapUnmapped := h.shadowGapUnmapped
      shadowFresh := h.shadowFresh
      permSound := h.permSound
      noLazyFree := h.noLazyFree
      decCacheInv := h.decCacheInv
      brkBounds := h.brkBounds }
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h.placementOk
    refine ⟨h1, h2, h3, h4, ?_, ?_⟩
    · intro r hr hact
      rw [henv r.id (h.mmapIdsLt r hr)]
      exact h5 r hr hact
    · intro r1 hr1 r2 hr2 ha1 ha2 hne
      rw [henv r1.id (h.mmapIdsLt r1 hr1), henv r2.id (h.mmapIdsLt r2 hr2)]
      exact h6 r1 hr1 r2 hr2 ha1 ha2 hne
  · intro a hva hno
    obtain ⟨hp, hv, hb⟩ :=
      h.staticMem a hva (fun r hr hia => hno r hr ((hin_iff r hr a).mpr hia))
    exact ⟨hp, hv, fun hm => ByteTag.agrees_of_env_eq (h.memTagsIdsLt a) henv (hb hm)⟩
  · intro r hr hact off hoff
    have heq : ρ' r.id = ρ r.id := henv r.id (h.mmapIdsLt r hr)
    obtain ⟨hp, hv, hb⟩ := h.mmapMem r hr hact off hoff
    refine ⟨by rwa [heq], by rwa [heq], ?_⟩
    rw [heq]
    exact ByteTag.agrees_of_env_eq (h.memTagsIdsLt _) henv hb

/-- When `ps.isPureConcrete = true`, every architectural register, flag, and user-VA memory byte
    of `s` agrees concretely with `ps.fs` (justifying direct concrete fallback execution). -/
theorem Agrees.of_isPureConcrete {ρ : Nat → BitVec 64} {ps : Arm64PartialFastState}
    {s : Arm64.State} (h : ps.Agrees ρ s) (hpure : ps.isPureConcrete = true) :
    (∀ r : Arm64.Reg, s.readReg64 r = ps.fs.readReg64 r) ∧
    (∀ i : BitVec 5, s.readVReg128 i = ps.fs.readVReg i) ∧
    s.pstate = ps.fs.pstate ∧
    s.fpsr = ps.fs.fpsr ∧
    s.dit = ps.fs.dit ∧
    (∀ a : BitVec 64, a.toNat < Arm64.USER_VA_LIMIT →
      s.mem.perm a = ps.fs.mem.perm a ∧
      s.mem.vmMeta a = ps.fs.mem.vmMeta a ∧
      ((ps.fs.mem.perm a).mapped = true → s.mem.read8 a = ps.fs.mem.read8 a)) := by
  simp only [isPureConcrete, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_iff] at hpure
  obtain ⟨⟨⟨⟨⟨⟨hmmaps, hmt⟩, hps⟩, hfp⟩, hdit⟩, hgprs⟩, hvregs⟩ := hpure
  have hg_all := (r32All_iff RegTag.isConc ps.gprTags).mp hgprs
  have hv_all := (r32All_iff VRegTag.isConc ps.vregTags).mp hvregs
  refine ⟨?_, ?_, h.pstate hps, h.fpsr hfp, h.dit hdit, ?_⟩
  · intro r
    apply h.readReg64_eq_of_conc
    cases r with
    | gpr idx =>
      by_cases h31 : idx = 31#5
      · subst h31; rfl
      · have hb : (idx == 31#5) = false := beq_eq_false_iff_ne.mpr h31
        simp only [getGprTag, hb, Bool.cond_false]
        have hi := hg_all idx
        cases htag : ps.gprTags.get idx <;> simp [htag, RegTag.isConc] at hi ⊢
    | sp | xzr => rfl
  · intro i
    apply h.readVReg_eq_of_conc
    have hi := hv_all i
    cases htag : ps.vregTags.get i <;> simp [getVRegTag, htag, VRegTag.isConc] at hi ⊢
  · intro a hva
    have hno : ∀ r ∈ ps.mmaps, ¬ InActiveMmap ρ r a := by rw [hmmaps]; intro _ hr; cases hr
    obtain ⟨hp, hv, hb⟩ := h.staticMem a hva hno
    exact ⟨hp, hv, fun hm => by
      have hbt := hb hm
      rwa [PartialMemTags.get_of_isEmpty hmt a] at hbt⟩

/-- Construct `Agrees` for `ofConcrete fs lo hi` from a concrete state `s` matching `fs`. -/
theorem agrees_ofConcrete {ρ : Nat → BitVec 64} {fs : Arm64FastState} {s : Arm64.State}
    {lo hi : Nat}
    (hstatus : s.status = fs.status)
    (hpc : s.pc = fs.pc)
    (hsp : s.sp = fs.sp)
    (htp : s.tpidrEl0 = fs.tpidrEl0)
    (hdit : s.dit = fs.dit)
    (hexcl : s.exclFails = fs.exclFails)
    (hpstate : s.pstate = fs.pstate)
    (hfpsr : s.fpsr = fs.fpsr)
    (hgprs : ∀ i : BitVec 5, i ≠ 31#5 → s.regs.read i = fs.regs.get i)
    (hvregs : ∀ i : BitVec 5, s.vregs.read i = fs.vregs.get i)
    (hfs : fs.fs.Agrees s.os.fs)
    (hbrkStart : s.os.brkStart = fs.brkStart)
    (hbrk : s.os.brk = fs.brk)
    (hphys : s.os.physMemAvail = fs.physMemAvail)
    (htrace : s.os.trace = fs.trace)
    (hsigAct : ∀ sig, s.os.sigActions sig = fs.getSigAction sig)
    (hsigAlt : s.os.sigAltStack = fs.sigAltStack)
    (hsigMask : s.os.sigMask = fs.sigMask)
    (hsigPend : s.os.sigPending = fs.sigPending)
    (hsigInv : AtomSep.SigStateInvState s)
    (hva : AtomSep.UserVaMappedMem s.mem)
    (hmem : fs.mem.Agrees s.mem)
    (hmin : AsmCore.MMAP_MIN_ADDR ≤ lo)
    (hlo : lo ≤ hi)
    (hhi : hi ≤ Arm64.USER_VA_LIMIT)
    (hgap : ∀ a : BitVec 64, lo ≤ a.toNat → a.toNat < hi → s.mem.cells a = none)
    (hpermSound : fs.mem.PermSound)
    (hnoLazy : fs.mem.NoLazyFree)
    (hdc : fs.decCache.Inv s.mem)
    (hbrkBounds : fs.brkStart.toNat ≤ fs.brk.toNat ∧ fs.brk.toNat ≤ lo) :
    (ofConcrete fs lo hi).Agrees ρ s := by
  have htoMem : fs.mem.toMem = s.mem := FastMem.toMem_eq_of_agrees hmem
  refine
    { status := hstatus
      pc := hpc
      sp := hsp
      tpidrEl0 := htp
      dit := fun _ => hdit
      exclFails := hexcl
      pstate := fun _ => hpstate
      fpsr := fun _ => hfpsr
      gprs := fun i hi' => by
        change (initRegTags.get i).agrees ρ (fs.regs.get i) (s.regs.read i)
        simpa [initRegTags, RegTag.agrees] using hgprs i hi'
      vregs := fun i => by
        change (initVRegTags.get i).agrees ρ (fs.vregs.get i) (s.vregs.read i)
        simpa [initVRegTags, VRegTag.agrees] using hvregs i
      fs := hfs
      brkStart := hbrkStart
      brk := hbrk
      physMemAvail := hphys
      trace := htrace
      sigActions := hsigAct
      sigAltStack := hsigAlt
      sigMask := hsigMask
      sigPending := hsigPend
      sigInv := hsigInv
      userVa := hva
      mmapsWf := ⟨(fun _ hm => nomatch hm), List.Pairwise.nil⟩
      placementOk := MmapPlacementOk.empty hmin hlo hhi (by unfold Arm64.USER_VA_LIMIT; omega) ρ
      mmapIdsLt := fun _ hm => nomatch hm
      nextMmapIdLe := Nat.zero_le _
      gprTagsIdsLt := fun i _ => by simp [ofConcrete, initRegTags, RegTag.idsLt]
      vregTagsIdsLt := fun i => by simp [ofConcrete, initVRegTags, VRegTag.idsLt, VRegTag.lo8,
        VRegTag.hi8, ByteTag8.idsLt, ByteTag.idsLt]
      memTagsIdsLt := PartialMemTags.idsLt_empty 0
      staticMem := fun a _ _ => by
        simp only [ofConcrete, FastMem.perm_eq, FastMem.vmMeta_eq, FastMem.read8_eq, htoMem,
          PartialMemTags.get_empty, ByteTag.agrees, implies_true, and_self]
      mmapMem := fun _ hm => nomatch hm
      relDisjointStatic := fun _ hm => nomatch hm
      shadowMapped := fun _ hm => nomatch hm
      gapUnmapped := fun a h1 h2 _ => hgap a h1 h2
      shadowGapUnmapped := fun a h1 h2 => by
        simp only [ofConcrete, FastMem.perm_eq, htoMem, AsmCore.Mem.perm, hgap a h1 h2]
      shadowFresh := fun a ha => by
        simp only [ofConcrete, FastMem.perm_eq, htoMem]
        cases hp : s.mem.perm a with
        | none => rfl
        | some p =>
          exfalso
          have hlt := hva a (by simp [hp])
          unfold Arm64.USER_VA_LIMIT SHADOW_MMAP_BASE at *
          omega
      permSound := hpermSound
      noLazyFree := hnoLazy
      decCacheInv := hdc
      brkBounds := hbrkBounds }

theorem setReg64_agrees {ρ : Nat → BitVec 64} {ps : Arm64PartialFastState} {s : Arm64.State}
    (h : ps.Agrees ρ s) (r : Arm64.Reg) {val aval : BitVec 64} {tag : RegTag}
    (htag : tag.agrees ρ val aval) (hids : tag.idsLt ps.nextMmapId)
    (hsp : r = .sp → tag = .conc) :
    (ps.setReg64 r val tag).Agrees ρ (s.writeReg64 r aval) := by
  cases r with
  | gpr idx =>
    by_cases h31 : idx = 31#5
    · subst h31
      simpa [setReg64, Arm64.CpuState.writeReg64] using h
    · have hb : (idx == 31#5) = false := beq_eq_false_iff_ne.mpr h31
      simp only [setReg64, hb, Bool.cond_false, RegTag.force_eq, forceR32_eq,
        Arm64FastState.writeReg64, forceBv64_eq, Arm64.CpuState.writeReg64, Bool.false_eq_true,
        ↓reduceIte]
      refine { h with gprs := fun i hi => ?_, gprTagsIdsLt := fun i hi => ?_ }
      · by_cases heq : i = idx
        · subst heq
          simp [R32.get_set_eq, Arm64.RegFile.read, Arm64.RegFile.write, htag]
        · simp only [R32.get_set_ne ps.gprTags heq, R32.get_set_ne ps.fs.regs heq,
            Arm64.RegFile.read, Arm64.RegFile.write, heq, ↓reduceIte]
          exact h.gprs i hi
      · by_cases heq : i = idx
        · subst heq; simp [R32.get_set_eq, hids]
        · simp [R32.get_set_ne ps.gprTags heq, h.gprTagsIdsLt i hi]
  | sp =>
    have hconc := hsp rfl
    rw [hconc] at htag
    simp only [setReg64, Arm64FastState.withSp, forceBv64_eq, Arm64.CpuState.writeReg64]
    exact { h with sp := htag }
  | xzr =>
    simpa [setReg64, Arm64.CpuState.writeReg64] using h

theorem setReg64Conc_agrees {ρ : Nat → BitVec 64} {ps : Arm64PartialFastState} {s : Arm64.State}
    (h : ps.Agrees ρ s) (r : Arm64.Reg) (val : BitVec 64) :
    (ps.setReg64Conc r val).Agrees ρ (s.writeReg64 r val) :=
  setReg64_agrees h r (tag := .conc) rfl trivial (fun _ => rfl)

theorem setReg32_agrees {ρ : Nat → BitVec 64} {ps : Arm64PartialFastState} {s : Arm64.State}
    (h : ps.Agrees ρ s) (r : Arm64.Reg) {val aval : BitVec 64} {tag : RegTag}
    (htag : tag.agrees ρ val aval) (hids : tag.idsLt ps.nextMmapId)
    (hsp : r = .sp → tag = .conc) :
    (ps.setReg32 r (val.truncate 32) tag).Agrees ρ (s.writeReg32 r (aval.truncate 32)) := by
  unfold setReg32 Arm64.CpuState.writeReg32
  exact setReg64_agrees h r (RegTag.agrees_trunc32_zeroExtend htag) (RegTag.idsLt_trunc32 hids)
    (fun h' => by rw [hsp h']; rfl)

theorem setVReg_agrees {ρ : Nat → BitVec 64} {ps : Arm64PartialFastState} {s : Arm64.State}
    (h : ps.Agrees ρ s) (i : BitVec 5) {val aval : BitVec 128} {tag : VRegTag}
    (htag : tag.agrees ρ val aval) (hids : tag.idsLt ps.nextMmapId) :
    (ps.setVReg i val tag).Agrees ρ (s.writeVReg128 i aval) := by
  simp only [setVReg, VRegTag.force_eq, forceR32_eq, Arm64FastState.writeVReg, forceBv128_eq,
    Arm64.CpuState.writeVReg128]
  refine { h with vregs := ?_, vregTagsIdsLt := ?_ }
  · intro j
    by_cases heq : j = i
    · subst heq; simp [R32.get_set_eq, Arm64.VRegFile.read, Arm64.VRegFile.write, htag]
    · simp only [R32.get_set_ne ps.vregTags heq, R32.get_set_ne ps.fs.vregs heq,
        Arm64.VRegFile.read, Arm64.VRegFile.write, heq, ↓reduceIte]
      exact h.vregs j
  · intro j
    by_cases heq : j = i
    · subst heq; simp [R32.get_set_eq, hids]
    · simp [R32.get_set_ne ps.vregTags heq, h.vregTagsIdsLt j]

theorem setPState_agrees {ρ : Nat → BitVec 64} {ps : Arm64PartialFastState} {s : Arm64.State}
    (h : ps.Agrees ρ s) (p : Arm64.PState) :
    (ps.setPState p).Agrees ρ (s.setPState p) := by
  simp only [setPState, Arm64FastState.withPState, forcePState_eq, Arm64.CpuState.setPState]
  exact { h with pstate := fun _ => rfl }

theorem poisonPState_agrees {ρ : Nat → BitVec 64} {ps : Arm64PartialFastState} {s : Arm64.State}
    (h : ps.Agrees ρ s) (p' : Arm64.PState) :
    ps.poisonPState.Agrees ρ (s.setPState p') :=
  { h with pstate := fun hc => Bool.noConfusion hc }

theorem setFpsr_agrees {ρ : Nat → BitVec 64} {ps : Arm64PartialFastState} {s : Arm64.State}
    (h : ps.Agrees ρ s) (f : BitVec 32) :
    (ps.setFpsr f).Agrees ρ (s.setFpsr f) := by
  simp only [setFpsr, Arm64FastState.withFpsr, forceBv32_eq, Arm64.CpuState.setFpsr]
  exact { h with fpsr := fun _ => rfl }

theorem poisonFpsr_agrees {ρ : Nat → BitVec 64} {ps : Arm64PartialFastState} {s : Arm64.State}
    (h : ps.Agrees ρ s) (f' : BitVec 32) :
    ps.poisonFpsr.Agrees ρ (s.setFpsr f') :=
  { h with fpsr := fun hc => Bool.noConfusion hc }

theorem setPc_agrees {ρ : Nat → BitVec 64} {ps : Arm64PartialFastState} {s : Arm64.State}
    (h : ps.Agrees ρ s) (newPc : BitVec 64) :
    (ps.setPc newPc).Agrees ρ (s.setPC newPc) := by
  simp only [setPc, Arm64FastState.withPc, forceBv64_eq, Arm64.CpuState.setPC]
  exact { h with pc := rfl }

theorem advancePc_agrees {ρ : Nat → BitVec 64} {ps : Arm64PartialFastState} {s : Arm64.State}
    (h : ps.Agrees ρ s) :
    ps.advancePc.Agrees ρ s.advancePC := by
  simpa [advancePc, Arm64.CpuState.advancePC, Arm64.CpuState.setPC, h.pc]
    using setPc_agrees h (ps.fs.pc + 4#64)

theorem setSp_agrees {ρ : Nat → BitVec 64} {ps : Arm64PartialFastState} {s : Arm64.State}
    (h : ps.Agrees ρ s) (newSp : BitVec 64) :
    (ps.setSp newSp).Agrees ρ { s with sp := newSp } := by
  simp only [setSp, Arm64FastState.withSp, forceBv64_eq]
  exact { h with sp := rfl }

theorem setDit_agrees {ρ : Nat → BitVec 64} {ps : Arm64PartialFastState} {s : Arm64.State}
    (h : ps.Agrees ρ s) (d : Bool) :
    (ps.setDit d).Agrees ρ (s.setDit d) := by
  simp only [setDit, Arm64FastState.withDit, forceBool_eq, Arm64.CpuState.setDit]
  exact { h with dit := fun _ => rfl }

theorem poisonDit_agrees {ρ : Nat → BitVec 64} {ps : Arm64PartialFastState} {s : Arm64.State}
    (h : ps.Agrees ρ s) (d' : Bool) :
    ps.poisonDit.Agrees ρ (s.setDit d') := by
  simp only [poisonDit, Arm64.CpuState.setDit]
  exact { h with dit := fun hc => Bool.noConfusion hc }

theorem setStatus_agrees {ρ : Nat → BitVec 64} {ps : Arm64PartialFastState} {s : Arm64.State}
    (h : ps.Agrees ρ s) (st : AsmCore.ExecStatus) :
    (ps.setStatus st).Agrees ρ (s.setStatus st) := by
  simp only [setStatus, Arm64FastState.withStatus, forceExecStatus_eq, Arm64.CpuState.setStatus]
  exact { h with status := rfl }

theorem setDecCache_agrees {ρ : Nat → BitVec 64} {ps : Arm64PartialFastState} {s : Arm64.State}
    (h : ps.Agrees ρ s) {dc : DecCache} (hdc : dc.Inv s.mem) :
    (ps.setDecCache dc).Agrees ρ s := by
  simp only [setDecCache, Arm64FastState.withDecCache, DecCache.force_eq]
  exact { h with decCacheInv := hdc }

theorem agrees_withGuardedStatic {ρ : Nat → BitVec 64} {ps : Arm64PartialFastState}
    {s : Arm64.State} (h : ps.Agrees ρ s) (gs : List (BitVec 64 × Nat)) :
    (ps.withGuardedStatic gs).Agrees ρ s :=
  { h with status := h.status }

theorem guardedStaticMapped_withGuardedStatic_cons {ps : Arm64PartialFastState}
    {addr : BitVec 64} {len : Nat}
    (hgm : GuardedStaticMapped ps)
    (hlim : addr.toNat + len ≤ Arm64.USER_VA_LIMIT)
    (hmap : ∀ a : BitVec 64, inAddrRange addr len a = true → (ps.fs.mem.perm a).mapped = true) :
    GuardedStaticMapped (ps.withGuardedStatic ((addr, len) :: ps.guardedStatic)) := by
  intro p hp
  simp only [withGuardedStatic_guardedStatic, List.mem_cons] at hp
  rcases hp with rfl | hmem
  · exact ⟨hlim, hmap⟩
  · exact hgm p hmem

theorem checkGuardedStaticMapped_sound {ps : Arm64PartialFastState}
    (hps : ps.fs.mem.PermSound)
    (hchk : checkGuardedStaticMapped ps = true) :
    GuardedStaticMapped ps := by
  unfold checkGuardedStaticMapped at hchk
  rw [List.all_eq_true] at hchk
  intro p hp
  have h1 := hchk p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
  obtain ⟨hlim, hall⟩ := h1
  rw [FastMem.fastAllMapped_eq hps] at hall
  have hwrap : p.1.toNat + p.2 ≤ 2 ^ 64 := by unfold Arm64.USER_VA_LIMIT at hlim; omega
  refine ⟨hlim, fun a ha => ?_⟩
  have hbounds := (inAddrRange_iff_bounds hwrap).mp ha
  have hk : a.toNat - p.1.toNat < p.2 := by omega
  have ha_eq : p.1 + BitVec.ofNat 64 (a.toNat - p.1.toNat) = a := bv64_add_sub_toNat hbounds.1
  have hm : ∀ (m : AsmCore.Memory) (b : BitVec 64) (n : Nat),
      m.allPerm (·.mapped) b n = true → ∀ k < n, (m.perm (b + BitVec.ofNat 64 k)).mapped = true := by
    intro m b n h'
    induction n generalizing b with
    | zero => intro _ hk'; exact absurd hk' (Nat.not_lt_zero _)
    | succ n ih =>
      simp only [AsmCore.Mem.allPerm, Bool.and_eq_true] at h'
      intro k hk'
      cases k with
      | zero => simpa using h'.1
      | succ k' =>
        have hstep : b + BitVec.ofNat 64 (k' + 1) = (b + 1#64) + BitVec.ofNat 64 k' := by
          rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        rw [hstep]
        exact ih (b + 1#64) h'.2 k' (Nat.lt_of_succ_lt_succ hk')
  have hres := hm ps.fs.mem.toMem p.1 p.2 hall (a.toNat - p.1.toNat) hk
  rw [ha_eq, ← FastMem.perm_eq] at hres
  exact hres

/-! ## 3. Address Resolution & Partial Memory Accessors -/

/-- Well-formedness and bounds validity of a `ResolvedAddr` for a `len`-byte access on `ps`. -/
@[expose] def ResolvedAddrValid (ps : Arm64PartialFastState) (len : Nat) : ResolvedAddr → Prop
  | .static a => a.toNat < Arm64.USER_VA_LIMIT ∧ a.toNat + len ≤ Arm64.USER_VA_LIMIT
  | .rel id off sa =>
    sa = shadowBaseOfId id + off ∧
    ∃ r, lookupMmapRegion ps.mmaps id = some r ∧ r.active = true ∧ off.toNat + len ≤ r.len

/-- Resolve `(addr, tag)` directly into a `.static` or active `.rel` `ResolvedAddr` for `len` bytes. -/
@[expose, inline] def resolvePtr (ps : Arm64PartialFastState) (addr : BitVec 64) (tag : RegTag)
    (len : Nat) : Option ResolvedAddr :=
  resolveTaggedPtr Arm64.USER_VA_LIMIT ps.mmaps addr len tag

/-- Resolve `base + disp` from `(baseVal, baseTag)` into a `.static` or active `.rel`
    `ResolvedAddr` for a `len`-byte memory access. -/
@[expose] def resolveAddr (ps : Arm64PartialFastState) (baseVal : BitVec 64) (baseTag : RegTag)
    (disp : BitVec 64) (len : Nat) : Option ResolvedAddr :=
  resolveTaggedPtr Arm64.USER_VA_LIMIT ps.mmaps (baseVal + disp) len (baseTag.addOff disp)

private theorem resolvedAddrValid_of_resolveTaggedPtr {ps : Arm64PartialFastState}
    {shadowVal : BitVec 64} {len : Nat} {tag : RegTag} {ra : ResolvedAddr}
    (hres : resolveTaggedPtr Arm64.USER_VA_LIMIT ps.mmaps shadowVal len tag = some ra) :
    ps.ResolvedAddrValid len ra := by
  cases tag with
  | conc =>
    simp only [resolveTaggedPtr] at hres
    split at hres
    · rename_i hcond
      cases hres
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      exact hcond
    · cases hres
  | relPtr id off =>
    simp only [resolveTaggedPtr] at hres
    cases hlu : lookupMmapRegion ps.mmaps id with
    | none => rw [hlu] at hres; cases hres
    | some r =>
      rw [hlu] at hres
      simp only [resolveTaggedRelOpt] at hres
      split at hres
      · rename_i hcond
        cases hres
        simp only [MmapRegion.containsOff, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
        exact ⟨hcond.2, r, hlu, hcond.1.1, hcond.1.2⟩
      · cases hres
  | unknown => cases hres
  | negRelPtr _ _ => cases hres
  | bytes _ => cases hres

theorem resolvePtr_sound {ρ : Nat → BitVec 64} {ps : Arm64PartialFastState}
    {addr actualAddr : BitVec 64} {tag : RegTag} {len : Nat} {ra : ResolvedAddr}
    (hres : ps.resolvePtr addr tag len = some ra)
    (hag : tag.agrees ρ addr actualAddr) :
    ra.shadowEa = addr ∧
    ra.realEa ρ = actualAddr ∧
    ps.ResolvedAddrValid len ra := by
  obtain ⟨hsh, hre, _⟩ := resolveTaggedPtr_sound hres hag
  exact ⟨hsh, hre, resolvedAddrValid_of_resolveTaggedPtr hres⟩

theorem resolveAddr_sound {ρ : Nat → BitVec 64} {ps : Arm64PartialFastState}
    {baseVal actualBase disp : BitVec 64} {baseTag : RegTag} {len : Nat} {ra : ResolvedAddr}
    (hres : ps.resolveAddr baseVal baseTag disp len = some ra)
    (hag : baseTag.agrees ρ baseVal actualBase) :
    ra.shadowEa = baseVal + disp ∧
    ra.realEa ρ = actualBase + disp ∧
    ps.ResolvedAddrValid len ra :=
  resolvePtr_sound hres (RegTag.agrees_addOff hag)

/-! ### Core Static / Relocatable Memory Bridge Lemmas -/

private theorem userVaLimit_le_shadowBase : Arm64.USER_VA_LIMIT ≤ SHADOW_MMAP_BASE := by
  unfold Arm64.USER_VA_LIMIT SHADOW_MMAP_BASE; omega

private theorem bv64_add_ofNat_toNat_of_lt {a : BitVec 64} {k : Nat} (h : a.toNat + k < 2 ^ 64) :
    (a + BitVec.ofNat 64 k).toNat = a.toNat + k := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  have hk : k < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt h]

private theorem bv64_add_add_ofNat (a b : BitVec 64) (k : Nat) :
    (a + b) + BitVec.ofNat 64 k = a + BitVec.ofNat 64 (b.toNat + k) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem not_inActiveMmap_of_shadow_mapped {ρ : Nat → BitVec 64}
    {ps : Arm64PartialFastState} {s : Arm64.State} (h : ps.Agrees ρ s)
    {a : BitVec 64} (hmap : (ps.fs.mem.perm a).mapped = true) :
    ∀ r ∈ ps.mmaps, ¬ InActiveMmap ρ r a := by
  intro r hr ⟨hact, hlo, hhi⟩
  have hoff : a.toNat - (ρ r.id).toNat < r.len := by omega
  have hnone := h.relDisjointStatic r hr hact (a.toNat - (ρ r.id).toNat) hoff
  rw [bv64_add_sub_toNat hlo] at hnone
  rw [hnone] at hmap
  cases hmap

private theorem allPerm_iff_forall {m : AsmCore.Memory} {p : Option AsmCore.Perm → Bool}
    {a : BitVec 64} :
    ∀ {n : Nat}, m.allPerm p a n = true ↔ ∀ k < n, p (m.perm (a + BitVec.ofNat 64 k)) = true
  | 0 => ⟨fun _ _ hk => absurd hk (Nat.not_lt_zero _), fun _ => rfl⟩
  | n + 1 => by
    simp only [AsmCore.Mem.allPerm, Bool.and_eq_true, allPerm_iff_forall]
    constructor
    · rintro ⟨h0, hrest⟩ k hk
      cases k with
      | zero => simpa using h0
      | succ k' =>
        have hstep : a + BitVec.ofNat 64 (k' + 1) = (a + 1#64) + BitVec.ofNat 64 k' := by
          rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        rw [hstep]
        exact hrest k' (Nat.lt_of_succ_lt_succ hk)
    · intro hall
      refine ⟨by simpa using hall 0 (Nat.zero_lt_succ n), fun k hk => ?_⟩
      have hstep : (a + 1#64) + BitVec.ofNat 64 k = a + BitVec.ofNat 64 (k + 1) := by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rw [hstep]
      exact hall (k + 1) (Nat.succ_lt_succ hk)

private theorem allMetaReadable_iff_forall {m : AsmCore.Memory} {a : BitVec 64} :
    ∀ {n : Nat}, m.allMetaReadable a n = true ↔
      ∀ k < n, m.metaReadable (a + BitVec.ofNat 64 k) = true
  | 0 => ⟨fun _ _ hk => absurd hk (Nat.not_lt_zero _), fun _ => rfl⟩
  | n + 1 => by
    simp only [AsmCore.Mem.allMetaReadable, Bool.and_eq_true, allMetaReadable_iff_forall]
    constructor
    · rintro ⟨h0, hrest⟩ k hk
      cases k with
      | zero => simpa using h0
      | succ k' =>
        have hstep : a + BitVec.ofNat 64 (k' + 1) = (a + 1#64) + BitVec.ofNat 64 k' := by
          rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        rw [hstep]
        exact hrest k' (Nat.lt_of_succ_lt_succ hk)
    · intro hall
      refine ⟨by simpa using hall 0 (Nat.zero_lt_succ n), fun k hk => ?_⟩
      have hstep : (a + 1#64) + BitVec.ofNat 64 k = a + BitVec.ofNat 64 (k + 1) := by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rw [hstep]
      exact hall (k + 1) (Nat.succ_lt_succ hk)

private theorem mapped_of_perm_r {p : Option AsmCore.Perm} (h : p.r = true) : p.mapped = true := by
  cases p with
  | none => cases h
  | some _ => rfl

private theorem mapped_of_perm_w {p : Option AsmCore.Perm} (h : p.w = true) : p.mapped = true := by
  cases p with
  | none => cases h
  | some _ => rfl

/-- Pointwise shadow-to-real memory agreement across all `k < len` bytes of a valid `ResolvedAddr`
    whenever static accesses are mapped in `ps.fs.mem`. -/
theorem Agrees.resolvedAddr_mem_agrees {ρ : Nat → BitVec 64} {ps : Arm64PartialFastState}
    {s : Arm64.State} (h : ps.Agrees ρ s) {len : Nat} {ra : ResolvedAddr}
    (hval : ps.ResolvedAddrValid len ra)
    (hmap : ra.isStatic = true → ∀ k < len, (ps.fs.mem.perm (ra.shadowEa + BitVec.ofNat 64 k)).mapped = true) :
    ∀ k < len,
      s.mem.perm (ra.realEa ρ + BitVec.ofNat 64 k) =
        ps.fs.mem.perm (ra.shadowEa + BitVec.ofNat 64 k) ∧
      s.mem.vmMeta (ra.realEa ρ + BitVec.ofNat 64 k) =
        ps.fs.mem.vmMeta (ra.shadowEa + BitVec.ofNat 64 k) ∧
      (ps.memTags.get (ra.shadowEa + BitVec.ofNat 64 k)).agrees ρ
        (ps.fs.mem.read8 (ra.shadowEa + BitVec.ofNat 64 k))
        (s.mem.read8 (ra.realEa ρ + BitVec.ofNat 64 k)) := by
  cases ra with
  | static a =>
    intro k hk
    have hbound : a.toNat + len ≤ Arm64.USER_VA_LIMIT := hval.2
    have hlt64 : a.toNat + k < 2 ^ 64 := by unfold Arm64.USER_VA_LIMIT at hbound; omega
    have hltVa : (a + BitVec.ofNat 64 k).toNat < Arm64.USER_VA_LIMIT := by
      rw [bv64_add_ofNat_toNat_of_lt hlt64]; omega
    have hmap_k := hmap rfl k hk
    have hno := not_inActiveMmap_of_shadow_mapped h hmap_k
    obtain ⟨hp, hv, hb⟩ := h.staticMem (a + BitVec.ofNat 64 k) hltVa hno
    exact ⟨hp, hv, hb hmap_k⟩
  | rel id off sa =>
    rcases hval with ⟨rfl, r, hlu, hact, hbound⟩
    obtain ⟨hmem, hid⟩ := lookupMmapRegion_mem hlu
    subst hid
    intro k hk
    have hoff : off.toNat + k < r.len := by omega
    have hcell := h.mmapMem r hmem hact (off.toNat + k) hoff
    simpa only [ResolvedAddr.shadowEa, ResolvedAddr.realEa, MmapRegion.shadowBase,
      bv64_add_add_ofNat] using hcell

theorem Agrees.resolvedAddr_canRead {ρ : Nat → BitVec 64} {ps : Arm64PartialFastState}
    {s : Arm64.State} (h : ps.Agrees ρ s) {len : Nat} {ra : ResolvedAddr}
    (hval : ps.ResolvedAddrValid len ra)
    (hcr : ps.fs.mem.fastCanRead ra.shadowEa len = true) :
    s.mem.canRead (ra.realEa ρ) len = true ∧
    ∀ k < len,
      (ps.memTags.get (ra.shadowEa + BitVec.ofNat 64 k)).agrees ρ
        (ps.fs.mem.toMem.read8 (ra.shadowEa + BitVec.ofNat 64 k))
        (s.mem.read8 (ra.realEa ρ + BitVec.ofNat 64 k)) := by
  rw [FastMem.fastCanRead_eq h.permSound h.noLazyFree] at hcr
  simp only [AsmCore.Mem.canRead, Bool.and_eq_true, allPerm_iff_forall,
    allMetaReadable_iff_forall] at hcr ⊢
  have hmap : ra.isStatic = true → ∀ k < len,
      (ps.fs.mem.perm (ra.shadowEa + BitVec.ofNat 64 k)).mapped = true := by
    intro _ k hk
    rw [FastMem.perm_eq]
    exact mapped_of_perm_r (hcr.1 k hk)
  have hpt := h.resolvedAddr_mem_agrees hval hmap
  refine ⟨⟨fun k hk => ?_, fun k hk => ?_⟩, fun k hk => ?_⟩
  · rw [(hpt k hk).1, FastMem.perm_eq]; exact hcr.1 k hk
  · have hvm : s.mem.vmMeta (ra.realEa ρ + BitVec.ofNat 64 k) =
        ps.fs.mem.toMem.vmMeta (ra.shadowEa + BitVec.ofNat 64 k) :=
      (hpt k hk).2.1.trans (FastMem.vmMeta_eq ps.fs.mem _)
    rw [metaReadable_eq_of_vmMeta_eq hvm]
    exact hcr.2 k hk
  · rw [← FastMem.read8_eq]; exact (hpt k hk).2.2

theorem Agrees.resolvedAddr_canWrite {ρ : Nat → BitVec 64} {ps : Arm64PartialFastState}
    {s : Arm64.State} (h : ps.Agrees ρ s) {len : Nat} {ra : ResolvedAddr}
    (hval : ps.ResolvedAddrValid len ra)
    (hcw : ps.fs.mem.fastCanWrite ra.shadowEa len = true) :
    s.mem.canWrite (ra.realEa ρ) len = true := by
  rw [FastMem.fastCanWrite_eq h.permSound] at hcw
  simp only [AsmCore.Mem.canWrite, allPerm_iff_forall] at hcw ⊢
  have hmap : ra.isStatic = true → ∀ k < len,
      (ps.fs.mem.perm (ra.shadowEa + BitVec.ofNat 64 k)).mapped = true := by
    intro _ k hk
    rw [FastMem.perm_eq]
    exact mapped_of_perm_w ((Bool.and_eq_true _ _).mp (hcw k hk)).1
  have hpt := h.resolvedAddr_mem_agrees hval hmap
  intro k hk
  rw [(hpt k hk).1, FastMem.perm_eq]
  exact hcw k hk

/-! ### Checked Partial Memory Loads (`readMemPartial{1,2,4,8,16}`) -/

/-- Checked 1-byte partial memory load from a resolved address. -/
@[expose] def readMemPartial1 (ps : Arm64PartialFastState) (ra : ResolvedAddr) :
    Option (BitVec 8 × RegTag) :=
  let sa := ra.shadowEa
  if ps.fs.mem.fastCanRead sa 1 then
    some (ps.fs.mem.read8 sa, ps.memTags.getReg1 sa)
  else none

/-- Checked 2-byte little-endian partial memory load from a resolved address. -/
@[expose] def readMemPartial2 (ps : Arm64PartialFastState) (ra : ResolvedAddr) :
    Option (BitVec 16 × RegTag) :=
  let sa := ra.shadowEa
  if ps.fs.mem.fastCanRead sa 2 then
    some (ps.fs.mem.read16 sa, ps.memTags.getReg2 sa)
  else none

/-- Checked 4-byte little-endian partial memory load from a resolved address. -/
@[expose] def readMemPartial4 (ps : Arm64PartialFastState) (ra : ResolvedAddr) :
    Option (BitVec 32 × RegTag) :=
  let sa := ra.shadowEa
  if ps.fs.mem.fastCanRead sa 4 then
    some (ps.fs.mem.read32 sa, ps.memTags.getReg4 sa)
  else none

/-- Checked 8-byte little-endian partial memory load from a resolved address (automatically
    recovering `.relPtr` tags for intact spilled pointers). -/
@[expose] def readMemPartial8 (ps : Arm64PartialFastState) (ra : ResolvedAddr) :
    Option (BitVec 64 × RegTag) :=
  let sa := ra.shadowEa
  if ps.fs.mem.fastCanRead sa 8 then
    some (ps.fs.mem.read64 sa, ps.memTags.getReg8 sa)
  else none

/-- Checked 16-byte little-endian partial vector load from a resolved address. -/
@[expose] def readMemPartial16 (ps : Arm64PartialFastState) (ra : ResolvedAddr) :
    Option (BitVec 128 × VRegTag) :=
  let sa := ra.shadowEa
  if ps.fs.mem.fastCanRead sa 16 then
    some (ps.fs.mem.read128 sa, ps.memTags.get16 sa)
  else none

private theorem getReg1_agrees_of_get1 {ρ : Nat → BitVec 64} {mt : PartialMemTags}
    {sa : BitVec 64} {c a : BitVec 64} (h : (mt.get1 sa).agrees ρ c a) :
    (mt.getReg1 sa).agrees ρ c a := by
  unfold PartialMemTags.getReg1
  split
  · rename_i hemp
    have h1 : mt.get1 sa = ByteTag8.conc := by simp [PartialMemTags.get1, hemp]
    rw [h1, ByteTag8.agrees_conc_iff] at h
    exact h
  · exact (RegTag.agrees_ofByteTag8_iff ρ c a (mt.get1 sa)).mpr h

private theorem getReg2_agrees_of_get2 {ρ : Nat → BitVec 64} {mt : PartialMemTags}
    {sa : BitVec 64} {c a : BitVec 64} (h : (mt.get2 sa).agrees ρ c a) :
    (mt.getReg2 sa).agrees ρ c a := by
  unfold PartialMemTags.getReg2
  split
  · rename_i hemp
    have h2 : mt.get2 sa = ByteTag8.conc := by simp [PartialMemTags.get2, hemp]
    rw [h2, ByteTag8.agrees_conc_iff] at h
    exact h
  · exact (RegTag.agrees_ofByteTag8_iff ρ c a (mt.get2 sa)).mpr h

private theorem getReg4_agrees_of_get4 {ρ : Nat → BitVec 64} {mt : PartialMemTags}
    {sa : BitVec 64} {c a : BitVec 64} (h : (mt.get4 sa).agrees ρ c a) :
    (mt.getReg4 sa).agrees ρ c a := by
  unfold PartialMemTags.getReg4
  split
  · rename_i hemp
    have h4 : mt.get4 sa = ByteTag8.conc := by simp [PartialMemTags.get4, hemp]
    rw [h4, ByteTag8.agrees_conc_iff] at h
    exact h
  · exact (RegTag.agrees_ofByteTag8_iff ρ c a (mt.get4 sa)).mpr h

theorem readMemPartial1_sound {ρ : Nat → BitVec 64} {ps : Arm64PartialFastState} {s : Arm64.State}
    (h : ps.Agrees ρ s) {ra : ResolvedAddr} (hval : ps.ResolvedAddrValid 1 ra)
    {v : BitVec 8} {t : RegTag} (hr : ps.readMemPartial1 ra = some (v, t)) :
    s.mem.canRead (ra.realEa ρ) 1 = true ∧
    t.agrees ρ (v.zeroExtend 64) ((s.mem.read8 (ra.realEa ρ)).zeroExtend 64) ∧
    t.idsLt ps.nextMmapId := by
  unfold readMemPartial1 at hr
  dsimp only at hr
  split at hr
  · rename_i hcr
    injection hr with hp
    injection hp with hv ht
    subst hv; subst ht
    obtain ⟨hscr, hbytes⟩ := h.resolvedAddr_canRead hval hcr
    have h0 : (ps.memTags.get ra.shadowEa).agrees ρ
        (ps.fs.mem.toMem.read8 ra.shadowEa) (s.mem.read8 (ra.realEa ρ)) := by
      simpa using hbytes 0 (by omega)
    rw [FastMem.read8_eq]
    exact ⟨hscr, getReg1_agrees_of_get1 (PartialMemTags.read1_agrees h0),
      PartialMemTags.idsLt_getReg1 h.memTagsIdsLt ra.shadowEa⟩
  · cases hr

theorem readMemPartial2_sound {ρ : Nat → BitVec 64} {ps : Arm64PartialFastState} {s : Arm64.State}
    (h : ps.Agrees ρ s) {ra : ResolvedAddr} (hval : ps.ResolvedAddrValid 2 ra)
    {v : BitVec 16} {t : RegTag} (hr : ps.readMemPartial2 ra = some (v, t)) :
    s.mem.canRead (ra.realEa ρ) 2 = true ∧
    t.agrees ρ (v.zeroExtend 64) ((s.mem.read16 (ra.realEa ρ)).zeroExtend 64) ∧
    t.idsLt ps.nextMmapId := by
  unfold readMemPartial2 at hr
  dsimp only at hr
  split at hr
  · rename_i hcr
    injection hr with hp
    injection hp with hv ht
    subst hv; subst ht
    obtain ⟨hscr, hbytes⟩ := h.resolvedAddr_canRead hval hcr
    rw [FastMem.read16_eq]
    exact ⟨hscr, getReg2_agrees_of_get2 (PartialMemTags.read2_agrees hbytes),
      PartialMemTags.idsLt_getReg2 h.memTagsIdsLt ra.shadowEa⟩
  · cases hr

theorem readMemPartial4_sound {ρ : Nat → BitVec 64} {ps : Arm64PartialFastState} {s : Arm64.State}
    (h : ps.Agrees ρ s) {ra : ResolvedAddr} (hval : ps.ResolvedAddrValid 4 ra)
    {v : BitVec 32} {t : RegTag} (hr : ps.readMemPartial4 ra = some (v, t)) :
    s.mem.canRead (ra.realEa ρ) 4 = true ∧
    t.agrees ρ (v.zeroExtend 64) ((s.mem.read32 (ra.realEa ρ)).zeroExtend 64) ∧
    t.idsLt ps.nextMmapId := by
  unfold readMemPartial4 at hr
  dsimp only at hr
  split at hr
  · rename_i hcr
    injection hr with hp
    injection hp with hv ht
    subst hv; subst ht
    obtain ⟨hscr, hbytes⟩ := h.resolvedAddr_canRead hval hcr
    rw [FastMem.read32_eq]
    exact ⟨hscr, getReg4_agrees_of_get4 (PartialMemTags.read4_agrees hbytes),
      PartialMemTags.idsLt_getReg4 h.memTagsIdsLt ra.shadowEa⟩
  · cases hr

theorem readMemPartial8_sound {ρ : Nat → BitVec 64} {ps : Arm64PartialFastState} {s : Arm64.State}
    (h : ps.Agrees ρ s) {ra : ResolvedAddr} (hval : ps.ResolvedAddrValid 8 ra)
    {v : BitVec 64} {t : RegTag} (hr : ps.readMemPartial8 ra = some (v, t)) :
    s.mem.canRead (ra.realEa ρ) 8 = true ∧
    t.agrees ρ v (s.mem.read64 (ra.realEa ρ)) ∧
    t.idsLt ps.nextMmapId := by
  unfold readMemPartial8 at hr
  dsimp only at hr
  split at hr
  · rename_i hcr
    injection hr with hp
    injection hp with hv ht
    subst hv; subst ht
    obtain ⟨hscr, hbytes⟩ := h.resolvedAddr_canRead hval hcr
    rw [FastMem.read64_eq]
    exact ⟨hscr, PartialMemTags.readReg8_agrees hbytes,
      PartialMemTags.idsLt_getReg8 h.memTagsIdsLt ra.shadowEa⟩
  · cases hr

theorem readMemPartial16_sound {ρ : Nat → BitVec 64} {ps : Arm64PartialFastState} {s : Arm64.State}
    (h : ps.Agrees ρ s) {ra : ResolvedAddr} (hval : ps.ResolvedAddrValid 16 ra)
    {v : BitVec 128} {vt : VRegTag} (hr : ps.readMemPartial16 ra = some (v, vt)) :
    s.mem.canRead (ra.realEa ρ) 16 = true ∧
    vt.agrees ρ v (s.mem.read128 (ra.realEa ρ)) ∧
    vt.idsLt ps.nextMmapId := by
  unfold readMemPartial16 at hr
  dsimp only at hr
  split at hr
  · rename_i hcr
    injection hr with hp
    injection hp with hv ht
    subst hv; subst ht
    obtain ⟨hscr, hbytes⟩ := h.resolvedAddr_canRead hval hcr
    rw [FastMem.read128_eq]
    exact ⟨hscr, PartialMemTags.read16_agrees hbytes,
      PartialMemTags.idsLt_get16 h.memTagsIdsLt ra.shadowEa⟩
  · cases hr

/-! ### Checked Partial Memory Stores (`writeMemPartial{1,2,4,8,16}`) -/

/-- Checked 1-byte partial memory store to a resolved address. -/
@[expose] def writeMemPartial1 (ps : Arm64PartialFastState) (ra : ResolvedAddr)
    (val : BitVec 8) (tag : ByteTag) : Option Arm64PartialFastState :=
  let sa := ra.shadowEa
  if !ps.resolvedOverlapsGuarded ra 1 && ps.fs.mem.fastCanWrite sa 1 then
    let fm' := ps.fs.mem.write8 sa val
    let mt' := ps.memTags.set sa tag
    some (mt'.force fun mt'' => { ps with fs := ps.fs.withMem fm', memTags := mt'' })
  else none

/-- Checked 2-byte little-endian partial memory store to a resolved address. -/
@[expose] def writeMemPartial2 (ps : Arm64PartialFastState) (ra : ResolvedAddr)
    (val : BitVec 16) (tag : RegTag) : Option Arm64PartialFastState :=
  let sa := ra.shadowEa
  if !ps.resolvedOverlapsGuarded ra 2 && ps.fs.mem.fastCanWrite sa 2 then
    let fm' := ps.fs.mem.write16 sa val
    let mt' := ps.memTags.set2 sa tag.toByteTag8
    some (mt'.force fun mt'' => { ps with fs := ps.fs.withMem fm', memTags := mt'' })
  else none

/-- Checked 4-byte little-endian partial memory store to a resolved address. -/
@[expose] def writeMemPartial4 (ps : Arm64PartialFastState) (ra : ResolvedAddr)
    (val : BitVec 32) (tag : RegTag) : Option Arm64PartialFastState :=
  let sa := ra.shadowEa
  if !ps.resolvedOverlapsGuarded ra 4 && ps.fs.mem.fastCanWrite sa 4 then
    let fm' := ps.fs.mem.write32 sa val
    let mt' := ps.memTags.set4 sa tag.toByteTag8
    some (mt'.force fun mt'' => { ps with fs := ps.fs.withMem fm', memTags := mt'' })
  else none

/-- Checked 8-byte little-endian partial memory store to a resolved address. -/
@[expose] def writeMemPartial8 (ps : Arm64PartialFastState) (ra : ResolvedAddr)
    (val : BitVec 64) (tag : RegTag) : Option Arm64PartialFastState :=
  let sa := ra.shadowEa
  if !ps.resolvedOverlapsGuarded ra 8 && ps.fs.mem.fastCanWrite sa 8 then
    let fm' := ps.fs.mem.write64 sa val
    let mt' := ps.memTags.set8 sa tag.toByteTag8
    some (mt'.force fun mt'' => { ps with fs := ps.fs.withMem fm', memTags := mt'' })
  else none

/-- Checked 16-byte little-endian partial vector store to a resolved address. -/
@[expose] def writeMemPartial16 (ps : Arm64PartialFastState) (ra : ResolvedAddr)
    (val : BitVec 128) (vt : VRegTag) : Option Arm64PartialFastState :=
  let sa := ra.shadowEa
  if !ps.resolvedOverlapsGuarded ra 16 && ps.fs.mem.fastCanWrite sa 16 then
    let fm' := ps.fs.mem.write128 sa val
    let mt' := ps.memTags.set16 sa vt
    some (mt'.force fun mt'' => { ps with fs := ps.fs.withMem fm', memTags := mt'' })
  else none

private theorem mem_write8_perm (m : AsmCore.Memory) (a0 a : BitVec 64) (v : BitVec 8) :
    (m.write8 a0 v).perm a = m.perm a := by
  unfold AsmCore.Mem.perm AsmCore.Mem.write8
  dsimp only
  by_cases ha : a = a0
  · subst ha
    simp only [↓reduceIte]
    cases m.cells a with
    | none => rfl
    | some cb => rcases cb with ⟨_ | ⟨p, vm⟩, b⟩ <;> rfl
  · simp only [ha, ↓reduceIte]

private theorem mem_write8_vmMeta_of_noLazyFree {m : AsmCore.Memory}
    (hnlf : ∀ x, m.isLazyFree x = false) (a0 a : BitVec 64) (v : BitVec 8) :
    (m.write8 a0 v).vmMeta a = m.vmMeta a := by
  unfold AsmCore.Mem.vmMeta AsmCore.Mem.write8
  dsimp only
  by_cases ha : a = a0
  · subst ha
    simp only [↓reduceIte]
    have hl := hnlf a
    unfold AsmCore.Mem.isLazyFree at hl
    cases hc : m.cells a with
    | none => rfl
    | some cb =>
      rcases cb with ⟨_ | ⟨p, vm⟩, b⟩
      · rfl
      · rw [hc] at hl; dsimp only at hl
        rcases vm with ⟨lf, an⟩
        dsimp only at hl
        subst hl
        rfl
  · simp only [ha, ↓reduceIte]

private theorem mem_write8_cells_ne (m : AsmCore.Memory) {a0 a : BitVec 64} (hne : a ≠ a0)
    (v : BitVec 8) : (m.write8 a0 v).cells a = m.cells a := by
  simp [AsmCore.Mem.write8, hne]

private theorem mem_write16_perm (m : AsmCore.Memory) (a0 a : BitVec 64) (v : BitVec 16) :
    (m.write16 a0 v).perm a = m.perm a := by
  simp [AsmCore.Mem.write16, mem_write8_perm]

private theorem mem_write32_perm (m : AsmCore.Memory) (a0 a : BitVec 64) (v : BitVec 32) :
    (m.write32 a0 v).perm a = m.perm a := by
  simp [AsmCore.Mem.write32, mem_write8_perm]

private theorem mem_write64_perm (m : AsmCore.Memory) (a0 a : BitVec 64) (v : BitVec 64) :
    (m.write64 a0 v).perm a = m.perm a := by
  simp [AsmCore.Mem.write64, mem_write8_perm]

private theorem mem_write128_perm (m : AsmCore.Memory) (a0 a : BitVec 64) (v : BitVec 128) :
    (m.write128 a0 v).perm a = m.perm a := by
  simp [AsmCore.Mem.write128, mem_write64_perm]

private theorem mem_write8_isLazyFree {m : AsmCore.Memory}
    (hnlf : ∀ x, m.isLazyFree x = false) (a0 : BitVec 64) (v : BitVec 8) (a : BitVec 64) :
    (m.write8 a0 v).isLazyFree a = false := by
  rw [isLazyFree_eq_of_vmMeta_eq (mem_write8_vmMeta_of_noLazyFree hnlf a0 a v)]
  exact hnlf a

private theorem mem_write16_vmMeta_of_noLazyFree {m : AsmCore.Memory}
    (hnlf : ∀ x, m.isLazyFree x = false) (a0 a : BitVec 64) (v : BitVec 16) :
    (m.write16 a0 v).vmMeta a = m.vmMeta a := by
  unfold AsmCore.Mem.write16
  dsimp only
  rw [mem_write8_vmMeta_of_noLazyFree (mem_write8_isLazyFree hnlf _ _),
    mem_write8_vmMeta_of_noLazyFree hnlf]

private theorem mem_write32_vmMeta_of_noLazyFree {m : AsmCore.Memory}
    (hnlf : ∀ x, m.isLazyFree x = false) (a0 a : BitVec 64) (v : BitVec 32) :
    (m.write32 a0 v).vmMeta a = m.vmMeta a := by
  unfold AsmCore.Mem.write32
  dsimp only
  have h1 := mem_write8_isLazyFree hnlf (a0 + 0#64) (v.extractLsb' 0 8)
  have h2 := mem_write8_isLazyFree h1 (a0 + 1#64) (v.extractLsb' 8 8)
  have h3 := mem_write8_isLazyFree h2 (a0 + 2#64) (v.extractLsb' 16 8)
  rw [mem_write8_vmMeta_of_noLazyFree h3, mem_write8_vmMeta_of_noLazyFree h2,
    mem_write8_vmMeta_of_noLazyFree h1, mem_write8_vmMeta_of_noLazyFree hnlf]

private theorem mem_write64_vmMeta_of_noLazyFree {m : AsmCore.Memory}
    (hnlf : ∀ x, m.isLazyFree x = false) (a0 a : BitVec 64) (v : BitVec 64) :
    (m.write64 a0 v).vmMeta a = m.vmMeta a := by
  unfold AsmCore.Mem.write64
  dsimp only
  have h1 := mem_write8_isLazyFree hnlf (a0 + 0#64) (v.extractLsb' 0 8)
  have h2 := mem_write8_isLazyFree h1 (a0 + 1#64) (v.extractLsb' 8 8)
  have h3 := mem_write8_isLazyFree h2 (a0 + 2#64) (v.extractLsb' 16 8)
  have h4 := mem_write8_isLazyFree h3 (a0 + 3#64) (v.extractLsb' 24 8)
  have h5 := mem_write8_isLazyFree h4 (a0 + 4#64) (v.extractLsb' 32 8)
  have h6 := mem_write8_isLazyFree h5 (a0 + 5#64) (v.extractLsb' 40 8)
  have h7 := mem_write8_isLazyFree h6 (a0 + 6#64) (v.extractLsb' 48 8)
  rw [mem_write8_vmMeta_of_noLazyFree h7, mem_write8_vmMeta_of_noLazyFree h6,
    mem_write8_vmMeta_of_noLazyFree h5, mem_write8_vmMeta_of_noLazyFree h4,
    mem_write8_vmMeta_of_noLazyFree h3, mem_write8_vmMeta_of_noLazyFree h2,
    mem_write8_vmMeta_of_noLazyFree h1, mem_write8_vmMeta_of_noLazyFree hnlf]

private theorem mem_write128_vmMeta_of_noLazyFree {m : AsmCore.Memory}
    (hnlf : ∀ x, m.isLazyFree x = false) (a0 a : BitVec 64) (v : BitVec 128) :
    (m.write128 a0 v).vmMeta a = m.vmMeta a := by
  unfold AsmCore.Mem.write128
  have hlo : ∀ x, (m.write64 a0 (v.extractLsb' 0 64)).isLazyFree x = false := fun x => by
    rw [isLazyFree_eq_of_vmMeta_eq (mem_write64_vmMeta_of_noLazyFree hnlf a0 x _)]
    exact hnlf x
  rw [mem_write64_vmMeta_of_noLazyFree hlo, mem_write64_vmMeta_of_noLazyFree hnlf]

private theorem mem_write16_cells_out (m : AsmCore.Memory) {a0 a : BitVec 64} (v : BitVec 16)
    (hout : ∀ i < 2, a ≠ a0 + BitVec.ofNat 64 i) : (m.write16 a0 v).cells a = m.cells a := by
  unfold AsmCore.Mem.write16
  rw [mem_write8_cells_ne _ (hout 1 (by omega)), mem_write8_cells_ne _ (hout 0 (by omega))]

private theorem mem_write32_cells_out (m : AsmCore.Memory) {a0 a : BitVec 64} (v : BitVec 32)
    (hout : ∀ i < 4, a ≠ a0 + BitVec.ofNat 64 i) : (m.write32 a0 v).cells a = m.cells a := by
  unfold AsmCore.Mem.write32
  rw [mem_write8_cells_ne _ (hout 3 (by omega)), mem_write8_cells_ne _ (hout 2 (by omega)),
    mem_write8_cells_ne _ (hout 1 (by omega)), mem_write8_cells_ne _ (hout 0 (by omega))]

private theorem mem_write64_cells_out (m : AsmCore.Memory) {a0 a : BitVec 64} (v : BitVec 64)
    (hout : ∀ i < 8, a ≠ a0 + BitVec.ofNat 64 i) : (m.write64 a0 v).cells a = m.cells a := by
  unfold AsmCore.Mem.write64
  rw [mem_write8_cells_ne _ (hout 7 (by omega)), mem_write8_cells_ne _ (hout 6 (by omega)),
    mem_write8_cells_ne _ (hout 5 (by omega)), mem_write8_cells_ne _ (hout 4 (by omega)),
    mem_write8_cells_ne _ (hout 3 (by omega)), mem_write8_cells_ne _ (hout 2 (by omega)),
    mem_write8_cells_ne _ (hout 1 (by omega)), mem_write8_cells_ne _ (hout 0 (by omega))]

private theorem mem_write128_cells_out (m : AsmCore.Memory) {a0 a : BitVec 64} (v : BitVec 128)
    (hout : ∀ i < 16, a ≠ a0 + BitVec.ofNat 64 i) : (m.write128 a0 v).cells a = m.cells a := by
  unfold AsmCore.Mem.write128
  rw [mem_write64_cells_out _ _ (fun i hi => by
    have hstep : (a0 + 8#64) + BitVec.ofNat 64 i = a0 + BitVec.ofNat 64 (8 + i) := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [hstep]; exact hout (8 + i) (by omega)),
    mem_write64_cells_out _ _ (fun i hi => hout i (by omega))]

/-- Unified disjointness / alignment lemma between a `len`-byte write at valid `ra` and any
    `(sa', ra')` byte pair in `ps.Agrees ρ s`. -/
private theorem resolvedAddr_write_cases {ρ : Nat → BitVec 64} {ps : Arm64PartialFastState}
    {s : Arm64.State} (h : ps.Agrees ρ s) {len : Nat} {ra : ResolvedAddr}
    (hval : ps.ResolvedAddrValid len ra)
    (hmap : ra.isStatic = true → ∀ i < len, (ps.fs.mem.perm (ra.shadowEa + BitVec.ofNat 64 i)).mapped = true) :
    (∀ a : BitVec 64, a.toNat < Arm64.USER_VA_LIMIT → (∀ r ∈ ps.mmaps, ¬ InActiveMmap ρ r a) →
      (∃ i < len, a = ra.shadowEa + BitVec.ofNat 64 i ∧ a = ra.realEa ρ + BitVec.ofNat 64 i) ∨
      (∀ i < len, a ≠ ra.shadowEa + BitVec.ofNat 64 i ∧ a ≠ ra.realEa ρ + BitVec.ofNat 64 i)) ∧
    (∀ r ∈ ps.mmaps, r.active = true → ∀ off < r.len,
      let sa' := r.shadowBase + BitVec.ofNat 64 off
      let ra' := ρ r.id + BitVec.ofNat 64 off
      (∃ i < len, sa' = ra.shadowEa + BitVec.ofNat 64 i ∧ ra' = ra.realEa ρ + BitVec.ofNat 64 i) ∨
      (∀ i < len, sa' ≠ ra.shadowEa + BitVec.ofNat 64 i ∧ ra' ≠ ra.realEa ρ + BitVec.ofNat 64 i)) := by
  cases ra with
  | static base =>
    constructor
    · intro a hva _
      by_cases hin : ∃ i < len, a = base + BitVec.ofNat 64 i
      · rcases hin with ⟨i, hi, rfl⟩
        exact Or.inl ⟨i, hi, rfl, rfl⟩
      · exact Or.inr fun i hi =>
          ⟨fun heq => hin ⟨i, hi, heq⟩, fun heq => hin ⟨i, hi, heq⟩⟩
    · intro r hr hact off hoff
      right
      intro i hi
      have hrb := h.placementOk.2.2.2.2.1 r hr hact
      have hrv := h.mmapsWf.1 r hr
      have hbound := hval.2
      have hlt64 : base.toNat + i < 2 ^ 64 := by
        unfold Arm64.USER_VA_LIMIT at *; omega
      have hbase_lt : (base + BitVec.ofNat 64 i).toNat < Arm64.USER_VA_LIMIT := by
        rw [bv64_add_ofNat_toNat_of_lt hlt64]; omega
      constructor
      · intro heq
        have hge := shadowBaseOfId_add_ge_userVaLimit userVaLimit_le_shadowBase hrv.1
          (Nat.le_trans (Nat.le_of_lt hoff) hrv.2.2.2)
        have htn := congrArg BitVec.toNat heq
        dsimp only [MmapRegion.shadowBase, ResolvedAddr.shadowEa] at htn
        omega
      · intro heq
        have hmap_i := hmap rfl i hi
        have hno := not_inActiveMmap_of_shadow_mapped h hmap_i r hr
        apply hno
        dsimp only [ResolvedAddr.shadowEa, ResolvedAddr.realEa] at heq ⊢
        refine ⟨hact, ?_, ?_⟩
        · rw [← heq, MmapPlacementOk.realAdd_toNat_of_lt h.placementOk hr hact hoff]; omega
        · rw [← heq, MmapPlacementOk.realAdd_toNat_of_lt h.placementOk hr hact hoff]; omega
  | rel id off sa =>
    rcases hval with ⟨rfl, r0, hlu0, hact0, hbound0⟩
    obtain ⟨hr0_mem, hr0_id⟩ := lookupMmapRegion_mem hlu0
    subst hr0_id
    have hr0_v := h.mmapsWf.1 r0 hr0_mem
    constructor
    · intro a hva hno
      right
      intro i hi
      have hoff_i : off.toNat + i < r0.len := by omega
      constructor
      · intro heq
        have hge := shadowBaseOfId_add_ge_userVaLimit userVaLimit_le_shadowBase hr0_v.1
          (Nat.le_trans (Nat.le_of_lt hoff_i) hr0_v.2.2.2)
        have htn := congrArg BitVec.toNat heq
        dsimp only [ResolvedAddr.shadowEa] at htn
        rw [bv64_add_add_ofNat] at htn
        omega
      · intro heq
        apply hno r0 hr0_mem
        refine ⟨hact0, ?_, ?_⟩
        · rw [heq, ResolvedAddr.realEa, bv64_add_add_ofNat,
            MmapPlacementOk.realAdd_toNat_of_lt h.placementOk hr0_mem hact0 hoff_i]; omega
        · rw [heq, ResolvedAddr.realEa, bv64_add_add_ofNat,
            MmapPlacementOk.realAdd_toNat_of_lt h.placementOk hr0_mem hact0 hoff_i]; omega
    · intro r hr hact off' hoff'
      have hr_v := h.mmapsWf.1 r hr
      by_cases hid_eq : r.id = r0.id
      · have hr_eq : r = r0 := by
          have hlu1 := lookupMmapRegion_of_mem_pairwise h.mmapsWf.2 hr
          rw [hid_eq, hlu0] at hlu1
          exact Option.some.inj hlu1.symm
        subst hr_eq
        by_cases hin : off.toNat ≤ off' ∧ off' < off.toNat + len
        · left
          refine ⟨off' - off.toNat, by omega, ?_, ?_⟩
          · simp only [ResolvedAddr.shadowEa, MmapRegion.shadowBase, bv64_add_add_ofNat,
              Nat.add_sub_of_le hin.1]
          · simp only [ResolvedAddr.realEa, bv64_add_add_ofNat, Nat.add_sub_of_le hin.1]
        · right
          intro i hi
          have hoff_i : off.toNat + i < r.len := by omega
          have hne_off : off' ≠ off.toNat + i := by omega
          constructor
          · intro heq
            have htn := congrArg BitVec.toNat heq
            dsimp only [MmapRegion.shadowBase, ResolvedAddr.shadowEa] at htn
            rw [bv64_add_add_ofNat, shadowBaseOfId_add_toNat hr_v.1 (Nat.le_trans (Nat.le_of_lt hoff') hr_v.2.2.2),
              shadowBaseOfId_add_toNat hr_v.1 (Nat.le_trans (Nat.le_of_lt hoff_i) hr_v.2.2.2)] at htn
            omega
          · intro heq
            have htn := congrArg BitVec.toNat heq
            dsimp only [ResolvedAddr.realEa] at htn
            rw [bv64_add_add_ofNat,
              MmapPlacementOk.realAdd_toNat_of_lt h.placementOk hr hact hoff',
              MmapPlacementOk.realAdd_toNat_of_lt h.placementOk hr hact hoff_i] at htn
            omega
      · right
        intro i hi
        have hoff_i : off.toNat + i < r0.len := by omega
        constructor
        · dsimp only [MmapRegion.shadowBase, ResolvedAddr.shadowEa]
          rw [bv64_add_add_ofNat]
          exact shadowBaseOfId_add_ne hr_v.1 hr0_v.1
            (Nat.le_trans (Nat.le_of_lt hoff') hr_v.2.2.2)
            (Nat.le_trans (Nat.le_of_lt hoff_i) hr0_v.2.2.2) hid_eq
        · intro heq
          have htn := congrArg BitVec.toNat heq
          dsimp only [ResolvedAddr.realEa] at htn
          rw [bv64_add_add_ofNat,
            MmapPlacementOk.realAdd_toNat_of_lt h.placementOk hr hact hoff',
            MmapPlacementOk.realAdd_toNat_of_lt h.placementOk hr0_mem hact0 hoff_i] at htn
          rcases h.placementOk.2.2.2.2.2 r hr r0 hr0_mem hact hact0 hid_eq with hle | hle <;> omega

/-- General `Agrees` preservation skeleton for any `len`-byte write preserving `perm`, `vmMeta`,
    `KeepsFrozen`, `PermSound`, `NoLazyFree`, `idsLt`, and pointwise byte agreement. -/
private theorem agrees_of_mem_write {ρ : Nat → BitVec 64} {ps : Arm64PartialFastState}
    {s : Arm64.State} (h : ps.Agrees ρ s) {len : Nat} {ra : ResolvedAddr}
    {fm' : FastMem} {m' : AsmCore.Memory} {mt' : PartialMemTags}
    (hval : ps.ResolvedAddrValid len ra)
    (hmap : ra.isStatic = true → ∀ i < len, (ps.fs.mem.perm (ra.shadowEa + BitVec.ofNat 64 i)).mapped = true)
    (hperm_sh : ∀ a, fm'.perm a = ps.fs.mem.perm a)
    (hvm_sh : ∀ a, fm'.vmMeta a = ps.fs.mem.vmMeta a)
    (hperm_re : ∀ a, m'.perm a = s.mem.perm a)
    (hvm_re : ∀ a, m'.vmMeta a = s.mem.vmMeta a)
    (hcells_out : ∀ a, (∀ i < len, a ≠ ra.realEa ρ + BitVec.ofNat 64 i) → m'.cells a = s.mem.cells a)
    (hkf : s.mem.KeepsFrozen m')
    (hps : fm'.PermSound)
    (hnlf : fm'.NoLazyFree)
    (hids : mt'.idsLt ps.nextMmapId)
    (hat : ∀ i < len,
      (mt'.get (ra.shadowEa + BitVec.ofNat 64 i)).agrees ρ
        (fm'.read8 (ra.shadowEa + BitVec.ofNat 64 i))
        (m'.read8 (ra.realEa ρ + BitVec.ofNat 64 i)))
    (hout : ∀ sa' ra',
      (∀ i < len, sa' ≠ ra.shadowEa + BitVec.ofNat 64 i) →
      (∀ i < len, ra' ≠ ra.realEa ρ + BitVec.ofNat 64 i) →
      (ps.memTags.get sa').agrees ρ (ps.fs.mem.read8 sa') (s.mem.read8 ra') →
      (mt'.get sa').agrees ρ (fm'.read8 sa') (m'.read8 ra')) :
    ({ ps with fs := ps.fs.withMem fm', memTags := mt' }).Agrees ρ (s.setMem m') := by
  obtain ⟨hstatic_cases, hmmap_cases⟩ := resolvedAddr_write_cases h hval hmap
  dsimp only [Arm64.CpuState.setMem, Arm64FastState.withMem]
  refine
    { status := h.status
      pc := h.pc
      sp := h.sp
      tpidrEl0 := h.tpidrEl0
      dit := h.dit
      exclFails := h.exclFails
      pstate := h.pstate
      fpsr := h.fpsr
      gprs := h.gprs
      vregs := h.vregs
      fs := h.fs
      brkStart := h.brkStart
      brk := h.brk
      physMemAvail := h.physMemAvail
      trace := h.trace
      sigActions := h.sigActions
      sigAltStack := h.sigAltStack
      sigMask := h.sigMask
      sigPending := h.sigPending
      sigInv := h.sigInv
      userVa := fun a hm => h.userVa a (by dsimp only at hm; rwa [hperm_re a] at hm)
      mmapsWf := h.mmapsWf
      placementOk := h.placementOk
      mmapIdsLt := h.mmapIdsLt
      nextMmapIdLe := h.nextMmapIdLe
      gprTagsIdsLt := h.gprTagsIdsLt
      vregTagsIdsLt := h.vregTagsIdsLt
      memTagsIdsLt := hids
      staticMem := ?_
      mmapMem := ?_
      relDisjointStatic := fun r hr hact off hoff => by
        dsimp only; rw [hperm_sh _]; exact h.relDisjointStatic r hr hact off hoff
      shadowMapped := fun r hr hact off hoff => by
        dsimp only; rw [hperm_sh _]; exact h.shadowMapped r hr hact off hoff
      gapUnmapped := ?_
      shadowGapUnmapped := fun a hlo hhi => by
        dsimp only; rw [hperm_sh a]; exact h.shadowGapUnmapped a hlo hhi
      shadowFresh := fun a hfr => by
        dsimp only; rw [hperm_sh a]; exact h.shadowFresh a hfr
      permSound := hps
      noLazyFree := hnlf
      decCacheInv := DecCache.inv_of_keepsFrozen hkf h.decCacheInv
      brkBounds := h.brkBounds }
  · intro a hva hno
    dsimp only
    obtain ⟨hp, hv, hb⟩ := h.staticMem a hva hno
    refine ⟨by rw [hperm_re, hperm_sh, hp], by rw [hvm_re, hvm_sh, hv], fun hm => ?_⟩
    rcases hstatic_cases a hva hno with ⟨i, hi, hsa, hra⟩ | hne
    · have h_at := hat i hi
      rwa [← hsa, ← hra] at h_at
    · exact hout a a (fun i hi => (hne i hi).1) (fun i hi => (hne i hi).2)
        (hb (by rwa [hperm_sh] at hm))
  · intro r hr hact off hoff
    dsimp only
    obtain ⟨hp, hv, hb⟩ := h.mmapMem r hr hact off hoff
    refine ⟨by rw [hperm_re, hperm_sh, hp], by rw [hvm_re, hvm_sh, hv], ?_⟩
    rcases hmmap_cases r hr hact off hoff with ⟨i, hi, hsa, hra⟩ | hne
    · rw [hsa, hra]; exact hat i hi
    · exact hout _ _ (fun i hi => (hne i hi).1) (fun i hi => (hne i hi).2) hb
  · intro a hlo hhi hno
    dsimp only
    have hva : a.toNat < Arm64.USER_VA_LIMIT := Nat.lt_of_lt_of_le hhi h.placementOk.2.2.1
    rcases hstatic_cases a hva hno with ⟨i, hi, hsa, _⟩ | hne
    · exfalso
      cases ra with
      | static base =>
        have hmi := hmap rfl i hi
        rw [← hsa, h.shadowGapUnmapped a hlo hhi] at hmi
        cases hmi
      | rel id off sa =>
        rcases hval with ⟨rfl, r0, hlu0, _, hbound0⟩
        obtain ⟨hr0_mem, hr0_id⟩ := lookupMmapRegion_mem hlu0
        subst hr0_id
        have hr0_v := h.mmapsWf.1 r0 hr0_mem
        have hge := shadowBaseOfId_add_ge_userVaLimit userVaLimit_le_shadowBase hr0_v.1
          (Nat.le_trans (Nat.le_of_lt (show off.toNat + i < r0.len by omega)) hr0_v.2.2.2)
        have htn := congrArg BitVec.toNat hsa
        dsimp only [ResolvedAddr.shadowEa] at htn
        rw [bv64_add_add_ofNat] at htn
        omega
    · rw [hcells_out a (fun i hi => (hne i hi).2)]
      exact h.gapUnmapped a hlo hhi hno

private theorem fastCanWrite_mapped {fm : FastMem} (hs : fm.PermSound) {a : BitVec 64} {len : Nat}
    (hcw : fm.fastCanWrite a len = true) :
    ∀ i < len, (fm.perm (a + BitVec.ofNat 64 i)).mapped = true := by
  rw [FastMem.fastCanWrite_eq hs] at hcw
  simp only [AsmCore.Mem.canWrite, allPerm_iff_forall] at hcw
  intro i hi
  rw [FastMem.perm_eq]
  exact mapped_of_perm_w ((Bool.and_eq_true _ _).mp (hcw i hi)).1

private theorem resolvedOverlapsGuarded_false_disjoint {ρ : Nat → BitVec 64}
    {ps : Arm64PartialFastState} {s : Arm64.State} (h : ps.Agrees ρ s)
    {len : Nat} {ra : ResolvedAddr}
    (hval : ps.ResolvedAddrValid len ra)
    (hng : ps.resolvedOverlapsGuarded ra len = false)
    (hgm : GuardedStaticMapped ps) :
    ∀ p ∈ ps.guardedStatic, ∀ a : BitVec 64, inAddrRange p.1 p.2 a = true →
      ∀ i < len, a ≠ ra.realEa ρ + BitVec.ofNat 64 i := by
  intro p hp a ha i hi heq
  obtain ⟨hplim, hpmap⟩ := hgm p hp
  cases ra with
  | static base =>
    have hno : overlapsGuarded ps.guardedStatic base len = false := by
      unfold resolvedOverlapsGuarded at hng
      cases hgs : ps.guardedStatic with
      | nil => rfl
      | cons hd tl =>
        rw [hgs] at hng
        simpa [ResolvedAddr.isStatic, ResolvedAddr.shadowEa] using hng
    have hpwrap : p.1.toNat + p.2 ≤ 2 ^ 64 := by unfold Arm64.USER_VA_LIMIT at hplim; omega
    have hpa := (inAddrRange_iff_bounds hpwrap).mp ha
    have hdisj := overlapsGuarded_false_disjoint hno p hp a hpa
    have hblim : base.toNat + len ≤ Arm64.USER_VA_LIMIT := hval.2
    have hlt64 : base.toNat + i < 2 ^ 64 := by unfold Arm64.USER_VA_LIMIT at hblim; omega
    have htn : a.toNat = base.toNat + i := by
      rw [heq, ResolvedAddr.realEa, bv64_add_ofNat_toNat_of_lt hlt64]
    exact hdisj ⟨by omega, by omega⟩
  | rel id off sa =>
    rcases hval with ⟨_, r, hlu, hact, hbound⟩
    obtain ⟨hrmem, hrid⟩ := lookupMmapRegion_mem hlu
    subst hrid
    have hmap_a := hpmap a ha
    have hnone := h.relDisjointStatic r hrmem hact (off.toNat + i) (by omega)
    have ha_eq : ρ r.id + BitVec.ofNat 64 (off.toNat + i) = a := by
      rw [heq, ResolvedAddr.realEa, bv64_add_add_ofNat]
    rw [← ha_eq, hnone] at hmap_a
    cases hmap_a

theorem writeMemPartial1_sound {ρ : Nat → BitVec 64} {ps ps' : Arm64PartialFastState}
    {s : Arm64.State} (h : ps.Agrees ρ s) {ra : ResolvedAddr}
    (hval : ps.ResolvedAddrValid 1 ra) {val aval : BitVec 8} {tag : ByteTag}
    (htag : tag.agrees ρ val aval) (hids : tag.idsLt ps.nextMmapId)
    (hw : ps.writeMemPartial1 ra val tag = some ps') :
    s.mem.canWrite (ra.realEa ρ) 1 = true ∧
    s.mem.KeepsFrozen (s.mem.write8 (ra.realEa ρ) aval) ∧
    ps'.Agrees ρ (s.setMem (s.mem.write8 (ra.realEa ρ) aval)) := by
  unfold writeMemPartial1 at hw
  dsimp only at hw
  split at hw
  · rename_i hcond
    obtain ⟨_, hcw⟩ := Bool.and_eq_true _ _ |>.mp hcond
    injection hw with hps'
    subst hps'
    simp only [PartialMemTags.force_eq]
    have hscw := h.resolvedAddr_canWrite hval hcw
    have hkf := keepsFrozen_write8_of_canWrite aval hscw
    refine ⟨hscw, hkf, ?_⟩
    refine agrees_of_mem_write h hval
      (fun _ => fastCanWrite_mapped h.permSound hcw)
      (fun a => by simp [FastMem.perm_eq, FastMem.toMem_write8, mem_write8_perm])
      (fun a => by simp [FastMem.vmMeta_eq, FastMem.toMem_write8,
        mem_write8_vmMeta_of_noLazyFree h.noLazyFree])
      (fun a => mem_write8_perm s.mem _ a aval)
      (fun a => mem_write8_vmMeta_of_noLazyFree h.actual_isLazyFree_false _ a aval)
      (fun a hout => mem_write8_cells_ne s.mem (by simpa using hout 0 (by omega)) aval)
      hkf (FastMem.permSound_write8 h.permSound _ _)
      (FastMem.noLazyFree_write8 h.noLazyFree _ _)
      (PartialMemTags.idsLt_set h.memTagsIdsLt hids)
      (fun i hi => by
        have hi0 : i = 0 := by omega
        subst hi0
        simpa only [BitVec.add_zero, FastMem.read8_eq, FastMem.toMem_write8]
          using PartialMemTags.write1_agrees_at (mt := ps.memTags)
            (shadowMem := ps.fs.mem.toMem) (actualMem := s.mem) htag)
      (fun sa' ra' hsa hra hold => by
        simp only [FastMem.read8_eq, FastMem.toMem_write8] at hold ⊢
        exact PartialMemTags.write1_agrees_out (by simpa using hsa 0 (by omega))
          (by simpa using hra 0 (by omega)) hold)
  · cases hw

theorem writeMemPartial1_guarded {ρ : Nat → BitVec 64} {ps ps' : Arm64PartialFastState}
    {s : Arm64.State} (h : ps.Agrees ρ s) {ra : ResolvedAddr}
    (hval : ps.ResolvedAddrValid 1 ra) {val aval : BitVec 8} {tag : ByteTag}
    (hw : ps.writeMemPartial1 ra val tag = some ps') :
    ps'.guardedStatic = ps.guardedStatic ∧
    (∀ a, ps'.fs.mem.perm a = ps.fs.mem.perm a) ∧
    (GuardedStaticMapped ps →
      GuardedPreserved ps.guardedStatic s.mem (s.mem.write8 (ra.realEa ρ) aval)) := by
  unfold writeMemPartial1 at hw
  dsimp only at hw
  split at hw
  · rename_i hcond
    obtain ⟨hng_b, _⟩ := Bool.and_eq_true _ _ |>.mp hcond
    have hng : ps.resolvedOverlapsGuarded ra 1 = false := by
      cases hb : ps.resolvedOverlapsGuarded ra 1 <;> simp [hb] at hng_b ⊢
    injection hw with hps'
    subst hps'
    rw [PartialMemTags.force_eq]
    refine ⟨rfl, fun a => by simp [Arm64FastState.withMem, FastMem.perm_eq, FastMem.toMem_write8,
      mem_write8_perm], fun hgm p hp a ha => ?_⟩
    have hdisj := resolvedOverlapsGuarded_false_disjoint h hval hng hgm p hp a ha 0 (by omega)
    exact mem_write8_cells_ne s.mem (by simpa using hdisj) aval
  · cases hw

theorem writeMemPartial2_sound {ρ : Nat → BitVec 64} {ps ps' : Arm64PartialFastState}
    {s : Arm64.State} (h : ps.Agrees ρ s) {ra : ResolvedAddr}
    (hval : ps.ResolvedAddrValid 2 ra) {sv av : BitVec 64} {tag : RegTag}
    (htag : tag.agrees ρ sv av) (hids : tag.idsLt ps.nextMmapId)
    (hw : ps.writeMemPartial2 ra (sv.truncate 16) tag = some ps') :
    s.mem.canWrite (ra.realEa ρ) 2 = true ∧
    s.mem.KeepsFrozen (s.mem.write16 (ra.realEa ρ) (av.truncate 16)) ∧
    ps'.Agrees ρ (s.setMem (s.mem.write16 (ra.realEa ρ) (av.truncate 16))) := by
  unfold writeMemPartial2 at hw
  dsimp only at hw
  split at hw
  · rename_i hcond
    obtain ⟨_, hcw⟩ := Bool.and_eq_true _ _ |>.mp hcond
    injection hw with hps'
    subst hps'
    simp only [PartialMemTags.force_eq]
    have hscw := h.resolvedAddr_canWrite hval hcw
    have hkf := keepsFrozen_write16_of_canWrite (av.truncate 16) hscw
    have hbs := RegTag.agrees_toByteTag8 htag
    refine ⟨hscw, hkf, ?_⟩
    refine agrees_of_mem_write h hval
      (fun _ => fastCanWrite_mapped h.permSound hcw)
      (fun a => by simp [FastMem.perm_eq, FastMem.toMem_write16, mem_write16_perm])
      (fun a => by simp [FastMem.vmMeta_eq, FastMem.toMem_write16,
        mem_write16_vmMeta_of_noLazyFree h.noLazyFree])
      (fun a => mem_write16_perm s.mem _ a _)
      (fun a => mem_write16_vmMeta_of_noLazyFree h.actual_isLazyFree_false _ a _)
      (fun a hout => mem_write16_cells_out s.mem _ hout)
      hkf (FastMem.permSound_write16 h.permSound _ _)
      (FastMem.noLazyFree_write16 h.noLazyFree _ _)
      (PartialMemTags.idsLt_set2 h.memTagsIdsLt (RegTag.idsLt_toByteTag8 hids))
      (fun i hi => by
        simp only [FastMem.read8_eq, FastMem.toMem_write16]
        exact PartialMemTags.write2_agrees_at hbs hi)
      (fun sa' ra' hsa hra hold => by
        simp only [FastMem.read8_eq, FastMem.toMem_write16] at hold ⊢
        exact PartialMemTags.write2_agrees_out hsa hra hold)
  · cases hw

theorem writeMemPartial2_guarded {ρ : Nat → BitVec 64} {ps ps' : Arm64PartialFastState}
    {s : Arm64.State} (h : ps.Agrees ρ s) {ra : ResolvedAddr}
    (hval : ps.ResolvedAddrValid 2 ra) {val aval : BitVec 16} {tag : RegTag}
    (hw : ps.writeMemPartial2 ra val tag = some ps') :
    ps'.guardedStatic = ps.guardedStatic ∧
    (∀ a, ps'.fs.mem.perm a = ps.fs.mem.perm a) ∧
    (GuardedStaticMapped ps →
      GuardedPreserved ps.guardedStatic s.mem (s.mem.write16 (ra.realEa ρ) aval)) := by
  unfold writeMemPartial2 at hw
  dsimp only at hw
  split at hw
  · rename_i hcond
    obtain ⟨hng_b, _⟩ := Bool.and_eq_true _ _ |>.mp hcond
    have hng : ps.resolvedOverlapsGuarded ra 2 = false := by
      cases hb : ps.resolvedOverlapsGuarded ra 2 <;> simp [hb] at hng_b ⊢
    injection hw with hps'
    subst hps'
    rw [PartialMemTags.force_eq]
    refine ⟨rfl, fun a => by simp [Arm64FastState.withMem, FastMem.perm_eq, FastMem.toMem_write16,
      mem_write16_perm], fun hgm p hp a ha => ?_⟩
    exact mem_write16_cells_out s.mem aval
      (resolvedOverlapsGuarded_false_disjoint h hval hng hgm p hp a ha)
  · cases hw

theorem writeMemPartial4_sound {ρ : Nat → BitVec 64} {ps ps' : Arm64PartialFastState}
    {s : Arm64.State} (h : ps.Agrees ρ s) {ra : ResolvedAddr}
    (hval : ps.ResolvedAddrValid 4 ra) {sv av : BitVec 64} {tag : RegTag}
    (htag : tag.agrees ρ sv av) (hids : tag.idsLt ps.nextMmapId)
    (hw : ps.writeMemPartial4 ra (sv.truncate 32) tag = some ps') :
    s.mem.canWrite (ra.realEa ρ) 4 = true ∧
    s.mem.KeepsFrozen (s.mem.write32 (ra.realEa ρ) (av.truncate 32)) ∧
    ps'.Agrees ρ (s.setMem (s.mem.write32 (ra.realEa ρ) (av.truncate 32))) := by
  unfold writeMemPartial4 at hw
  dsimp only at hw
  split at hw
  · rename_i hcond
    obtain ⟨_, hcw⟩ := Bool.and_eq_true _ _ |>.mp hcond
    injection hw with hps'
    subst hps'
    simp only [PartialMemTags.force_eq]
    have hscw := h.resolvedAddr_canWrite hval hcw
    have hkf := keepsFrozen_write32_of_canWrite (av.truncate 32) hscw
    have hbs := RegTag.agrees_toByteTag8 htag
    refine ⟨hscw, hkf, ?_⟩
    refine agrees_of_mem_write h hval
      (fun _ => fastCanWrite_mapped h.permSound hcw)
      (fun a => by simp [FastMem.perm_eq, FastMem.toMem_write32, mem_write32_perm])
      (fun a => by simp [FastMem.vmMeta_eq, FastMem.toMem_write32,
        mem_write32_vmMeta_of_noLazyFree h.noLazyFree])
      (fun a => mem_write32_perm s.mem _ a _)
      (fun a => mem_write32_vmMeta_of_noLazyFree h.actual_isLazyFree_false _ a _)
      (fun a hout => mem_write32_cells_out s.mem _ hout)
      hkf (FastMem.permSound_write32 h.permSound _ _)
      (FastMem.noLazyFree_write32 h.noLazyFree _ _)
      (PartialMemTags.idsLt_set4 h.memTagsIdsLt (RegTag.idsLt_toByteTag8 hids))
      (fun i hi => by
        simp only [FastMem.read8_eq, FastMem.toMem_write32]
        exact PartialMemTags.write4_agrees_at hbs hi)
      (fun sa' ra' hsa hra hold => by
        simp only [FastMem.read8_eq, FastMem.toMem_write32] at hold ⊢
        exact PartialMemTags.write4_agrees_out hsa hra hold)
  · cases hw

theorem writeMemPartial4_guarded {ρ : Nat → BitVec 64} {ps ps' : Arm64PartialFastState}
    {s : Arm64.State} (h : ps.Agrees ρ s) {ra : ResolvedAddr}
    (hval : ps.ResolvedAddrValid 4 ra) {val aval : BitVec 32} {tag : RegTag}
    (hw : ps.writeMemPartial4 ra val tag = some ps') :
    ps'.guardedStatic = ps.guardedStatic ∧
    (∀ a, ps'.fs.mem.perm a = ps.fs.mem.perm a) ∧
    (GuardedStaticMapped ps →
      GuardedPreserved ps.guardedStatic s.mem (s.mem.write32 (ra.realEa ρ) aval)) := by
  unfold writeMemPartial4 at hw
  dsimp only at hw
  split at hw
  · rename_i hcond
    obtain ⟨hng_b, _⟩ := Bool.and_eq_true _ _ |>.mp hcond
    have hng : ps.resolvedOverlapsGuarded ra 4 = false := by
      cases hb : ps.resolvedOverlapsGuarded ra 4 <;> simp [hb] at hng_b ⊢
    injection hw with hps'
    subst hps'
    rw [PartialMemTags.force_eq]
    refine ⟨rfl, fun a => by simp [Arm64FastState.withMem, FastMem.perm_eq, FastMem.toMem_write32,
      mem_write32_perm], fun hgm p hp a ha => ?_⟩
    exact mem_write32_cells_out s.mem aval
      (resolvedOverlapsGuarded_false_disjoint h hval hng hgm p hp a ha)
  · cases hw

theorem writeMemPartial8_sound {ρ : Nat → BitVec 64} {ps ps' : Arm64PartialFastState}
    {s : Arm64.State} (h : ps.Agrees ρ s) {ra : ResolvedAddr}
    (hval : ps.ResolvedAddrValid 8 ra) {sv av : BitVec 64} {tag : RegTag}
    (htag : tag.agrees ρ sv av) (hids : tag.idsLt ps.nextMmapId)
    (hw : ps.writeMemPartial8 ra sv tag = some ps') :
    s.mem.canWrite (ra.realEa ρ) 8 = true ∧
    s.mem.KeepsFrozen (s.mem.write64 (ra.realEa ρ) av) ∧
    ps'.Agrees ρ (s.setMem (s.mem.write64 (ra.realEa ρ) av)) := by
  unfold writeMemPartial8 at hw
  dsimp only at hw
  split at hw
  · rename_i hcond
    obtain ⟨_, hcw⟩ := Bool.and_eq_true _ _ |>.mp hcond
    injection hw with hps'
    subst hps'
    simp only [PartialMemTags.force_eq]
    have hscw := h.resolvedAddr_canWrite hval hcw
    have hkf := keepsFrozen_write64_of_canWrite av hscw
    have hbs := RegTag.agrees_toByteTag8 htag
    refine ⟨hscw, hkf, ?_⟩
    refine agrees_of_mem_write h hval
      (fun _ => fastCanWrite_mapped h.permSound hcw)
      (fun a => by simp [FastMem.perm_eq, FastMem.toMem_write64, mem_write64_perm])
      (fun a => by simp [FastMem.vmMeta_eq, FastMem.toMem_write64,
        mem_write64_vmMeta_of_noLazyFree h.noLazyFree])
      (fun a => mem_write64_perm s.mem _ a _)
      (fun a => mem_write64_vmMeta_of_noLazyFree h.actual_isLazyFree_false _ a _)
      (fun a hout => mem_write64_cells_out s.mem _ hout)
      hkf (FastMem.permSound_write64 h.permSound _ _)
      (FastMem.noLazyFree_write64 h.noLazyFree _ _)
      (PartialMemTags.idsLt_set8 h.memTagsIdsLt (RegTag.idsLt_toByteTag8 hids))
      (fun i hi => by
        simp only [FastMem.read8_eq, FastMem.toMem_write64]
        exact PartialMemTags.write8_agrees_at hbs hi)
      (fun sa' ra' hsa hra hold => by
        simp only [FastMem.read8_eq, FastMem.toMem_write64] at hold ⊢
        exact PartialMemTags.write8_agrees_out hsa hra hold)
  · cases hw

theorem writeMemPartial8_guarded {ρ : Nat → BitVec 64} {ps ps' : Arm64PartialFastState}
    {s : Arm64.State} (h : ps.Agrees ρ s) {ra : ResolvedAddr}
    (hval : ps.ResolvedAddrValid 8 ra) {sv av : BitVec 64} {tag : RegTag}
    (hw : ps.writeMemPartial8 ra sv tag = some ps') :
    ps'.guardedStatic = ps.guardedStatic ∧
    (∀ a, ps'.fs.mem.perm a = ps.fs.mem.perm a) ∧
    (GuardedStaticMapped ps →
      GuardedPreserved ps.guardedStatic s.mem (s.mem.write64 (ra.realEa ρ) av)) := by
  unfold writeMemPartial8 at hw
  dsimp only at hw
  split at hw
  · rename_i hcond
    obtain ⟨hng_b, _⟩ := Bool.and_eq_true _ _ |>.mp hcond
    have hng : ps.resolvedOverlapsGuarded ra 8 = false := by
      cases hb : ps.resolvedOverlapsGuarded ra 8 <;> simp [hb] at hng_b ⊢
    injection hw with hps'
    subst hps'
    rw [PartialMemTags.force_eq]
    refine ⟨rfl, fun a => by simp [Arm64FastState.withMem, FastMem.perm_eq, FastMem.toMem_write64,
      mem_write64_perm], fun hgm p hp a ha => ?_⟩
    exact mem_write64_cells_out s.mem av
      (resolvedOverlapsGuarded_false_disjoint h hval hng hgm p hp a ha)
  · cases hw

theorem writeMemPartial16_sound {ρ : Nat → BitVec 64} {ps ps' : Arm64PartialFastState}
    {s : Arm64.State} (h : ps.Agrees ρ s) {ra : ResolvedAddr}
    (hval : ps.ResolvedAddrValid 16 ra) {sv av : BitVec 128} {vt : VRegTag}
    (hvt : vt.agrees ρ sv av) (hids : vt.idsLt ps.nextMmapId)
    (hw : ps.writeMemPartial16 ra sv vt = some ps') :
    s.mem.canWrite (ra.realEa ρ) 16 = true ∧
    s.mem.KeepsFrozen (s.mem.write128 (ra.realEa ρ) av) ∧
    ps'.Agrees ρ (s.setMem (s.mem.write128 (ra.realEa ρ) av)) := by
  unfold writeMemPartial16 at hw
  dsimp only at hw
  split at hw
  · rename_i hcond
    obtain ⟨_, hcw⟩ := Bool.and_eq_true _ _ |>.mp hcond
    injection hw with hps'
    subst hps'
    simp only [PartialMemTags.force_eq]
    have hscw := h.resolvedAddr_canWrite hval hcw
    have hkf := keepsFrozen_write128_of_canWrite av hscw
    refine ⟨hscw, hkf, ?_⟩
    refine agrees_of_mem_write h hval
      (fun _ => fastCanWrite_mapped h.permSound hcw)
      (fun a => by simp [FastMem.perm_eq, FastMem.toMem_write128, mem_write128_perm])
      (fun a => by simp [FastMem.vmMeta_eq, FastMem.toMem_write128,
        mem_write128_vmMeta_of_noLazyFree h.noLazyFree])
      (fun a => mem_write128_perm s.mem _ a _)
      (fun a => mem_write128_vmMeta_of_noLazyFree h.actual_isLazyFree_false _ a _)
      (fun a hout => mem_write128_cells_out s.mem _ hout)
      hkf (FastMem.permSound_write128 h.permSound _ _)
      (FastMem.noLazyFree_write128 h.noLazyFree _ _)
      (PartialMemTags.idsLt_set16 h.memTagsIdsLt hids)
      (fun i hi => by
        simp only [FastMem.read8_eq, FastMem.toMem_write128]
        exact PartialMemTags.write16_agrees_at hvt hi)
      (fun sa' ra' hsa hra hold => by
        simp only [FastMem.read8_eq, FastMem.toMem_write128] at hold ⊢
        exact PartialMemTags.write16_agrees_out hsa hra hold)
  · cases hw

theorem writeMemPartial16_guarded {ρ : Nat → BitVec 64} {ps ps' : Arm64PartialFastState}
    {s : Arm64.State} (h : ps.Agrees ρ s) {ra : ResolvedAddr}
    (hval : ps.ResolvedAddrValid 16 ra) {sv av : BitVec 128} {vt : VRegTag}
    (hw : ps.writeMemPartial16 ra sv vt = some ps') :
    ps'.guardedStatic = ps.guardedStatic ∧
    (∀ a, ps'.fs.mem.perm a = ps.fs.mem.perm a) ∧
    (GuardedStaticMapped ps →
      GuardedPreserved ps.guardedStatic s.mem (s.mem.write128 (ra.realEa ρ) av)) := by
  unfold writeMemPartial16 at hw
  dsimp only at hw
  split at hw
  · rename_i hcond
    obtain ⟨hng_b, _⟩ := Bool.and_eq_true _ _ |>.mp hcond
    have hng : ps.resolvedOverlapsGuarded ra 16 = false := by
      cases hb : ps.resolvedOverlapsGuarded ra 16 <;> simp [hb] at hng_b ⊢
    injection hw with hps'
    subst hps'
    rw [PartialMemTags.force_eq]
    refine ⟨rfl, fun a => by simp [Arm64FastState.withMem, FastMem.perm_eq, FastMem.toMem_write128,
      mem_write128_perm], fun hgm p hp a ha => ?_⟩
    exact mem_write128_cells_out s.mem av
      (resolvedOverlapsGuarded_false_disjoint h hval hng hgm p hp a ha)
  · cases hw

/-! ### Concrete Contiguous Byte-Range Readers & Writers -/

/-- Read `len` concrete bytes from a static or relocatable `.relPtr` address, failing (`none`)
    if out-of-bounds, unreadable, or containing any non-`.conc` byte tag. -/
@[expose] def readBytesConcrete? (ps : Arm64PartialFastState) (addr : BitVec 64) (tag : RegTag)
    (len : Nat) : Option (List (BitVec 8)) :=
  Option.casesOn (motive := fun _ => Option (List (BitVec 8)))
    (ps.resolvePtr addr tag len)
    none fun ra =>
      let sa := ra.shadowEa
      if ps.fs.mem.fastCanRead sa len && ps.memTags.isRangeAllConc sa len then
        some (ps.fs.mem.readBytes sa len)
      else none

/-- Write concrete bytes `bs` to a static or relocatable `.relPtr` address, clearing their tags to
    `.conc` in `O(1)` via `PartialMemTags.clearRange`. -/
@[expose] def writeBytesConcrete? (ps : Arm64PartialFastState) (addr : BitVec 64) (tag : RegTag)
    (bs : List (BitVec 8)) : Option Arm64PartialFastState :=
  Option.casesOn (motive := fun _ => Option Arm64PartialFastState)
    (ps.resolvePtr addr tag bs.length)
    none fun ra =>
      let sa := ra.shadowEa
      if !ps.resolvedOverlapsGuarded ra bs.length && ps.fs.mem.fastCanWrite sa bs.length then
        let fm' := ps.fs.mem.writeBytes sa bs
        let mt' := ps.memTags.clearRange sa bs.length
        some (mt'.force fun mt'' => { ps with fs := ps.fs.withMem fm', memTags := mt'' })
      else none

private theorem readBytes_eq_of_bytes {m1 m2 : AsmCore.Memory} :
    ∀ (n : Nat) (a1 a2 : BitVec 64),
      (∀ k < n, m1.read8 (a1 + BitVec.ofNat 64 k) = m2.read8 (a2 + BitVec.ofNat 64 k)) →
      m1.readBytes a1 n = m2.readBytes a2 n
  | 0, _, _, _ => rfl
  | n + 1, a1, a2, h => by
    simp only [AsmCore.Mem.readBytes]
    congr 1
    · simpa using h 0 (Nat.zero_lt_succ n)
    · apply readBytes_eq_of_bytes n (a1 + 1#64) (a2 + 1#64)
      intro k hk
      have hstep1 : (a1 + 1#64) + BitVec.ofNat 64 k = a1 + BitVec.ofNat 64 (k + 1) := by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have hstep2 : (a2 + 1#64) + BitVec.ofNat 64 k = a2 + BitVec.ofNat 64 (k + 1) := by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rw [hstep1, hstep2]
      exact h (k + 1) (Nat.succ_lt_succ hk)

theorem readBytesConcrete?_sound {ρ : Nat → BitVec 64} {ps : Arm64PartialFastState}
    {s : Arm64.State} (h : ps.Agrees ρ s) {addr actualAddr : BitVec 64} {tag : RegTag}
    {len : Nat} {bs : List (BitVec 8)}
    (htag : tag.agrees ρ addr actualAddr)
    (hr : ps.readBytesConcrete? addr tag len = some bs) :
    s.mem.canRead actualAddr len = true ∧ s.mem.readBytes actualAddr len = bs := by
  unfold readBytesConcrete? at hr
  cases hres : ps.resolvePtr addr tag len with
  | none => rw [hres] at hr; cases hr
  | some ra =>
    rw [hres] at hr
    dsimp only at hr
    split at hr
    · rename_i hcond
      injection hr with hbs
      subst hbs
      simp only [Bool.and_eq_true] at hcond
      obtain ⟨hsh, hre, hval⟩ := resolvePtr_sound hres htag
      obtain ⟨hscr, hbytes⟩ := h.resolvedAddr_canRead hval hcond.1
      have hallConc := PartialMemTags.isRangeAllConc_sound hcond.2
      rw [hre] at hscr
      refine ⟨hscr, ?_⟩
      rw [FastMem.readBytes_eq]
      apply readBytes_eq_of_bytes len actualAddr ra.shadowEa
      intro k hk
      have hbk := hbytes k hk
      rw [hallConc k hk, hre] at hbk
      exact hbk
    · cases hr

private theorem mem_writeBytes_perm (m : AsmCore.Memory) (base a : BitVec 64)
    (bs : List (BitVec 8)) : (m.writeBytes base bs).perm a = m.perm a := by
  induction bs generalizing m base with
  | nil => rfl
  | cons b rest ih =>
    simp only [AsmCore.Mem.writeBytes, ih, mem_write8_perm]

private theorem mem_writeBytes_vmMeta_of_noLazyFree {m : AsmCore.Memory}
    (hnlf : ∀ x, m.isLazyFree x = false) (base a : BitVec 64) (bs : List (BitVec 8)) :
    (m.writeBytes base bs).vmMeta a = m.vmMeta a := by
  induction bs generalizing m base with
  | nil => rfl
  | cons b rest ih =>
    simp only [AsmCore.Mem.writeBytes]
    rw [ih (mem_write8_isLazyFree hnlf base b), mem_write8_vmMeta_of_noLazyFree hnlf]

private theorem mem_writeBytes_cells_out (m : AsmCore.Memory) :
    ∀ (bs : List (BitVec 8)) (base a : BitVec 64),
      (∀ i < bs.length, a ≠ base + BitVec.ofNat 64 i) →
      (m.writeBytes base bs).cells a = m.cells a
  | [], _, _, _ => rfl
  | b :: rest, base, a, hout => by
    simp only [AsmCore.Mem.writeBytes]
    rw [mem_writeBytes_cells_out _ rest (base + 1#64) a (fun i hi => by
      have hstep : (base + 1#64) + BitVec.ofNat 64 i = base + BitVec.ofNat 64 (i + 1) := by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rw [hstep]
      exact hout (i + 1) (Nat.succ_lt_succ hi))]
    exact mem_write8_cells_ne m (by simpa using hout 0 (Nat.zero_lt_succ _)) b

private theorem mem_writeBytes_read8_out (m : AsmCore.Memory) (bs : List (BitVec 8))
    {base a : BitVec 64} (hout : ∀ i < bs.length, a ≠ base + BitVec.ofNat 64 i) :
    (m.writeBytes base bs).read8 a = m.read8 a := by
  unfold AsmCore.Mem.read8
  rw [mem_writeBytes_cells_out m bs base a hout]

private theorem mem_writeBytes_read8_at (m : AsmCore.Memory) :
    ∀ (bs : List (BitVec 8)) (base : BitVec 64) (i : Nat),
      bs.length ≤ 2 ^ 64 →
      (hi : i < bs.length) →
      (m.writeBytes base bs).read8 (base + BitVec.ofNat 64 i) = bs[i]
  | [], _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | b :: rest, base, 0, hlen, _ => by
    simp only [AsmCore.Mem.writeBytes, BitVec.add_zero, List.getElem_cons_zero]
    rw [mem_writeBytes_read8_out _ rest (fun j hj heq => by
      have hstep : (base + 1#64) + BitVec.ofNat 64 j = base + BitVec.ofNat 64 (j + 1) := by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rw [hstep] at heq
      have hsub := congrArg (· - base) heq
      rw [BitVec.sub_self, bv64_add_sub_cancel_left] at hsub
      have htn := congrArg BitVec.toNat hsub
      simp only [BitVec.toNat_ofNat, Nat.zero_mod] at htn
      have hlt : j + 1 < 2 ^ 64 := by simp at hlen; omega
      rw [Nat.mod_eq_of_lt hlt] at htn
      omega)]
    simp [AsmCore.Mem.read8, AsmCore.Mem.write8]
  | b :: rest, base, i + 1, hlen, hi => by
    simp only [AsmCore.Mem.writeBytes, List.getElem_cons_succ]
    have hstep : base + BitVec.ofNat 64 (i + 1) = (base + 1#64) + BitVec.ofNat 64 i := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [hstep]
    exact mem_writeBytes_read8_at _ rest (base + 1#64) i (by simp at hlen; omega)
      (Nat.lt_of_succ_lt_succ hi)

private theorem readBytes_getElem {m : AsmCore.Memory} :
    ∀ (n : Nat) (base : BitVec 64) {i : Nat} (hi : i < n),
      (m.readBytes base n)[i]'(by
        have hlen : ∀ k a, (m.readBytes a k).length = k := by
          intro k; induction k with
          | zero => intro _; rfl
          | succ k ih => intro a; simp [AsmCore.Mem.readBytes, ih]
        rw [hlen]; exact hi) = m.read8 (base + BitVec.ofNat 64 i)
  | 0, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | n + 1, base, 0, _ => by simp [AsmCore.Mem.readBytes]
  | n + 1, base, i + 1, hi => by
    simp only [AsmCore.Mem.readBytes, List.getElem_cons_succ]
    rw [readBytes_getElem n (base + 1#64) (Nat.lt_of_succ_lt_succ hi)]
    congr 1
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

private theorem read8_of_readBytes_eq {m : AsmCore.Memory} {base : BitVec 64}
    {bs : List (BitVec 8)} (h : m.readBytes base bs.length = bs) {i : Nat} (hi : i < bs.length) :
    m.read8 (base + BitVec.ofNat 64 i) = bs[i] := by
  have hget := readBytes_getElem (m := m) bs.length base hi
  rw [← hget]
  congr 1

private theorem resolvedAddr_len_le_2pow64 {ps : Arm64PartialFastState} {len : Nat}
    {ra : ResolvedAddr} (hmwf : MmapsWellFormed ps.mmaps)
    (hval : ps.ResolvedAddrValid len ra) : len ≤ 2 ^ 64 := by
  cases ra with
  | static a =>
    have := hval.2; unfold Arm64.USER_VA_LIMIT at *; omega
  | rel id off sa =>
    rcases hval with ⟨_, r, hlu, _, hbound⟩
    have hv := (hmwf.1 r (lookupMmapRegion_mem hlu).1).2.2.2
    unfold MAX_MMAP_LEN at hv; omega

theorem writeBytesConcrete?_sound {ρ : Nat → BitVec 64} {ps ps' : Arm64PartialFastState}
    {s : Arm64.State} (h : ps.Agrees ρ s) {addr actualAddr : BitVec 64} {tag : RegTag}
    {bs : List (BitVec 8)}
    (htag : tag.agrees ρ addr actualAddr)
    (hw : ps.writeBytesConcrete? addr tag bs = some ps') :
    s.mem.canWrite actualAddr bs.length = true ∧
    s.mem.KeepsFrozen (s.mem.writeBytes actualAddr bs) ∧
    ps'.Agrees ρ (s.setMem (s.mem.writeBytes actualAddr bs)) := by
  unfold writeBytesConcrete? at hw
  cases hres : ps.resolvePtr addr tag bs.length with
  | none => rw [hres] at hw; cases hw
  | some ra =>
    rw [hres] at hw
    dsimp only at hw
    split at hw
    · rename_i hcond
      obtain ⟨_, hcw⟩ := Bool.and_eq_true _ _ |>.mp hcond
      injection hw with hps'
      subst hps'
      simp only [PartialMemTags.force_eq]
      obtain ⟨hsh, hre, hval⟩ := resolvePtr_sound hres htag
      have hscw := h.resolvedAddr_canWrite hval hcw
      have hkf := keepsFrozen_writeBytes_of_canWrite bs hscw
      have hlen64 := resolvedAddr_len_le_2pow64 h.mmapsWf hval
      rw [← hre]
      refine ⟨hscw, hkf, ?_⟩
      refine agrees_of_mem_write h hval
        (fun _ => fastCanWrite_mapped h.permSound hcw)
        (fun a => by simp [FastMem.perm_eq, FastMem.toMem_writeBytes, mem_writeBytes_perm])
        (fun a => by simp [FastMem.vmMeta_eq, FastMem.toMem_writeBytes,
          mem_writeBytes_vmMeta_of_noLazyFree h.noLazyFree])
        (fun a => mem_writeBytes_perm s.mem _ a bs)
        (fun a => mem_writeBytes_vmMeta_of_noLazyFree h.actual_isLazyFree_false _ a bs)
        (fun a hout => mem_writeBytes_cells_out s.mem bs _ a hout)
        hkf (FastMem.permSound_writeBytes h.permSound _ bs)
        (FastMem.noLazyFree_writeBytes h.noLazyFree _ bs)
        (PartialMemTags.idsLt_clearRange ra.shadowEa bs.length h.memTagsIdsLt)
        (fun i hi => by
          rw [PartialMemTags.get_clearRange, inAddrRange_add_ofNat hlen64 hi]
          simp only [↓reduceIte, ByteTag.agrees, FastMem.read8_eq, FastMem.toMem_writeBytes]
          rw [mem_writeBytes_read8_at _ bs _ i hlen64 hi,
            mem_writeBytes_read8_at _ bs _ i hlen64 hi])
        (fun sa' ra' hsa hra hold => by
          have hnotin : inAddrRange ra.shadowEa bs.length sa' = false := by
            rw [Bool.eq_false_iff, ne_eq, inAddrRange_iff]
            intro hlt
            apply hsa (sa' - ra.shadowEa).toNat hlt
            rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, bv64_add_sub_cancel_right]
          rw [PartialMemTags.get_clearRange, hnotin]
          simp only [Bool.false_eq_true, ↓reduceIte, FastMem.read8_eq, FastMem.toMem_writeBytes] at hold ⊢
          rw [mem_writeBytes_read8_out _ bs hsa, mem_writeBytes_read8_out _ bs hra]
          exact hold)
    · cases hw

theorem writeBytesConcrete?_guarded {ρ : Nat → BitVec 64} {ps ps' : Arm64PartialFastState}
    {s : Arm64.State} (h : ps.Agrees ρ s) {addr actualAddr : BitVec 64} {tag : RegTag}
    {bs : List (BitVec 8)}
    (htag : tag.agrees ρ addr actualAddr)
    (hw : ps.writeBytesConcrete? addr tag bs = some ps') :
    ps'.guardedStatic = ps.guardedStatic ∧
    (∀ a, ps'.fs.mem.perm a = ps.fs.mem.perm a) ∧
    (GuardedStaticMapped ps →
      GuardedPreserved ps.guardedStatic s.mem (s.mem.writeBytes actualAddr bs)) := by
  unfold writeBytesConcrete? at hw
  cases hres : ps.resolvePtr addr tag bs.length with
  | none => rw [hres] at hw; cases hw
  | some ra =>
    rw [hres] at hw
    dsimp only at hw
    split at hw
    · rename_i hcond
      obtain ⟨hng_b, _⟩ := Bool.and_eq_true _ _ |>.mp hcond
      have hng : ps.resolvedOverlapsGuarded ra bs.length = false := by
        cases hb : ps.resolvedOverlapsGuarded ra bs.length <;> simp [hb] at hng_b ⊢
      injection hw with hps'
      subst hps'
      rw [PartialMemTags.force_eq]
      obtain ⟨_, hre, hval⟩ := resolvePtr_sound hres htag
      refine ⟨rfl, fun a => by simp [Arm64FastState.withMem, FastMem.perm_eq, FastMem.toMem_writeBytes,
        mem_writeBytes_perm], fun hgm p hp a ha => ?_⟩
      rw [← hre]
      exact mem_writeBytes_cells_out s.mem bs (ra.realEa ρ) a
        (resolvedOverlapsGuarded_false_disjoint h hval hng hgm p hp a ha)
    · cases hw

/-! ## 4. General Hoare-Hook Return Transition (`applyHookReturn` & `applyHookReturn_agrees`) -/

/-- A concrete memory slice written by a Hoare-hook postcondition at shadow address `shadowAddr`. -/
structure HookMemWrite where
  shadowAddr : BitVec 64
  bytes      : List (BitVec 8)
  deriving Repr, Inhabited

/-- A return register write produced by a Hoare-hook postcondition (supporting concrete,
    32-bit zero-extended, `.relPtr`, or mixed byte-granular `RegTag`s). -/
structure HookRegWrite where
  reg : BitVec 5
  val : BitVec 64
  tag : RegTag
  deriving Repr, Inhabited

@[expose] section
deriving instance DecidableEq for HookMemWrite, HookRegWrite
end

/-- Poison AAPCS64 caller-saved GPRs (`X0..X18`, `X30`) in `O(1)` tree updates while preserving
    callee-saved GPR tags (`X19..X29`) and `XZR` (`31#5 ↦ .conc`). -/
@[expose] def poisonCallerSavedGprs (t : R32 RegTag) : R32 RegTag :=
  let u2 : R2 RegTag := ⟨.unknown, .unknown⟩
  let u4 : R4 RegTag := ⟨u2, u2⟩
  let u8 : R8 RegTag := ⟨u4, u4⟩
  let u16 : R16 RegTag := ⟨u8, u8⟩
  let hiLo : R8 RegTag := ⟨⟨u2, ⟨.unknown, t.b1.b0.b0.b1.b1⟩⟩, t.b1.b0.b1⟩
  let hiHi : R8 RegTag := ⟨t.b1.b1.b0, ⟨t.b1.b1.b1.b0, ⟨.unknown, .conc⟩⟩⟩
  ⟨u16, ⟨hiLo, hiHi⟩⟩

/-- Poison the high 64 bits of each of 8 SIMD register tags (`V8..V15`). -/
@[expose] def poisonR8Hi64 (t : R8 VRegTag) : R8 VRegTag :=
  ⟨⟨⟨t.b0.b0.b0.poisonHi64, t.b0.b0.b1.poisonHi64⟩,
    ⟨t.b0.b1.b0.poisonHi64, t.b0.b1.b1.poisonHi64⟩⟩,
   ⟨⟨t.b1.b0.b0.poisonHi64, t.b1.b0.b1.poisonHi64⟩,
    ⟨t.b1.b1.b0.poisonHi64, t.b1.b1.b1.poisonHi64⟩⟩⟩

/-- Poison AAPCS64 caller-saved SIMD/FP registers (`V0..V7`, `V16..V31` → `.unknown`;
    `V8..V15` → `.poisonHi64`, collapsing `.conc` to `.hiUnknown`). -/
@[expose] def poisonCallerSavedVRegs (t : R32 VRegTag) : R32 VRegTag :=
  let u2 : R2 VRegTag := ⟨.unknown, .unknown⟩
  let u4 : R4 VRegTag := ⟨u2, u2⟩
  let u8 : R8 VRegTag := ⟨u4, u4⟩
  let u16 : R16 VRegTag := ⟨u8, u8⟩
  ⟨⟨u8, poisonR8Hi64 t.b0.b1⟩, u16⟩

/-- Apply explicit return register writes from a Hoare-hook postcondition. -/
@[expose] def applyHookRegWrites (ps : Arm64PartialFastState) :
    List HookRegWrite → Arm64PartialFastState
  | [] => ps
  | w :: rest =>
    applyHookRegWrites (ps.setReg64 (.gpr w.reg) w.val w.tag) rest

/-- Apply explicit concrete memory writes from a Hoare-hook postcondition (`fs.mem.writeBytes` +
    `memTags.clearRange`). -/
@[expose] def applyHookMemWrites (ps : Arm64PartialFastState) :
    List HookMemWrite → Arm64PartialFastState
  | [] => ps
  | w :: rest =>
    let fm' := ps.fs.mem.writeBytes w.shadowAddr w.bytes
    let mt' := ps.memTags.clearRange w.shadowAddr w.bytes.length
    applyHookMemWrites
      (mt'.force fun mt'' => { ps with fs := ps.fs.withMem fm', memTags := mt'' }) rest

/-- Apply a general AAPCS64 Hoare-hook postcondition to `ps`:
    1. Poisons caller-saved GPRs (`X0..X18`, `X30`), SIMD registers (`V0..V7`, `V16..V31`, and high
       64 bits of `V8..V15`), `pstate`, `fpsr`, and `dit`.
    2. Applies explicit `regWrites` (supporting arbitrary `RegTag`s).
    3. Stamps `uninitShadowRanges` with `.unknown` in `O(uninitShadowRanges.length)`.
    4. Applies concrete `memWrites` (`writeBytes` + `clearRange`).
    5. Sets `pc := nextPc`. -/
@[expose] def applyHookReturn (ps : Arm64PartialFastState) (nextPc : BitVec 64)
    (regWrites : List HookRegWrite) (memWrites : List HookMemWrite)
    (uninitShadowRanges : List (BitVec 64 × Nat)) : Arm64PartialFastState :=
  let g1 := poisonCallerSavedGprs ps.gprTags
  let v1 := poisonCallerSavedVRegs ps.vregTags
  let mt1 := ps.memTags.markUninitRanges uninitShadowRanges
  let ps1 : Arm64PartialFastState :=
    mt1.force fun mt' =>
      { ps with
        fs := ps.fs.withPc nextPc
        gprTags := g1
        vregTags := v1
        pstatePoison := true
        fpsrPoison := true
        ditPoison := true
        memTags := mt' }
  let ps2 := applyHookRegWrites ps1 regWrites
  applyHookMemWrites ps2 memWrites

/-- Shadow-to-real byte correspondence under `mmap` placement `ρ`: either `sa = ra` is a static
    user VA outside active `mmap` regions, or `(sa, ra)` are matching offsets inside an active
    `mmap` region. -/
@[expose] def ShadowMapsTo (ρ : Nat → BitVec 64) (ps : Arm64PartialFastState)
    (sa ra : BitVec 64) : Prop :=
  (sa = ra ∧ ra.toNat < Arm64.USER_VA_LIMIT ∧ ∀ r ∈ ps.mmaps, ¬ InActiveMmap ρ r ra) ∨
  (∃ r ∈ ps.mmaps, r.active = true ∧ ∃ off < r.len,
    sa = r.shadowBase + BitVec.ofNat 64 off ∧ ra = ρ r.id + BitVec.ofNat 64 off)

private theorem bv5_cases_32 (P : BitVec 5 → Prop)
    (h0 : P 0#5) (h1 : P 1#5) (h2 : P 2#5) (h3 : P 3#5)
    (h4 : P 4#5) (h5 : P 5#5) (h6 : P 6#5) (h7 : P 7#5)
    (h8 : P 8#5) (h9 : P 9#5) (h10 : P 10#5) (h11 : P 11#5)
    (h12 : P 12#5) (h13 : P 13#5) (h14 : P 14#5) (h15 : P 15#5)
    (h16 : P 16#5) (h17 : P 17#5) (h18 : P 18#5) (h19 : P 19#5)
    (h20 : P 20#5) (h21 : P 21#5) (h22 : P 22#5) (h23 : P 23#5)
    (h24 : P 24#5) (h25 : P 25#5) (h26 : P 26#5) (h27 : P 27#5)
    (h28 : P 28#5) (h29 : P 29#5) (h30 : P 30#5) (h31 : P 31#5) :
    ∀ i : BitVec 5, P i := by
  intro i
  have hi : i = BitVec.ofNat 5 i.toNat := by
    apply BitVec.eq_of_toNat_eq; simp
  rw [hi]
  have hlt := i.isLt
  match h : i.toNat, hlt with
  | 0, _ => exact h0 | 1, _ => exact h1 | 2, _ => exact h2 | 3, _ => exact h3
  | 4, _ => exact h4 | 5, _ => exact h5 | 6, _ => exact h6 | 7, _ => exact h7
  | 8, _ => exact h8 | 9, _ => exact h9 | 10, _ => exact h10 | 11, _ => exact h11
  | 12, _ => exact h12 | 13, _ => exact h13 | 14, _ => exact h14 | 15, _ => exact h15
  | 16, _ => exact h16 | 17, _ => exact h17 | 18, _ => exact h18 | 19, _ => exact h19
  | 20, _ => exact h20 | 21, _ => exact h21 | 22, _ => exact h22 | 23, _ => exact h23
  | 24, _ => exact h24 | 25, _ => exact h25 | 26, _ => exact h26 | 27, _ => exact h27
  | 28, _ => exact h28 | 29, _ => exact h29 | 30, _ => exact h30 | 31, _ => exact h31
  | n + 32, hlt => omega

theorem get_poisonCallerSavedGprs (t : R32 RegTag) (i : BitVec 5) :
    (poisonCallerSavedGprs t).get i =
      if 19 ≤ i.toNat ∧ i.toNat ≤ 29 then t.get i
      else if i = 31#5 then .conc
      else .unknown := by
  revert i
  refine bv5_cases_32 _
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem get_poisonCallerSavedVRegs (t : R32 VRegTag) (i : BitVec 5) :
    (poisonCallerSavedVRegs t).get i =
      if 8 ≤ i.toNat ∧ i.toNat ≤ 15 then (t.get i).poisonHi64
      else .unknown := by
  revert i
  refine bv5_cases_32 _
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

private theorem calleeSaved_gpr_eq {s0 sf : Arm64.State}
    (hcs : AtomSep.CalleeSavedPreserved (AtomSep.MachineRegs.ofState s0)
      (AtomSep.MachineRegs.ofState sf))
    {i : BitVec 5} (hlo : 19 ≤ i.toNat) (hhi : i.toNat ≤ 29) :
    sf.regs.read i = s0.regs.read i := by
  have hi : i = BitVec.ofNat 5 i.toNat := by
    apply BitVec.eq_of_toNat_eq; simp
  rw [hi]
  have hcases : i.toNat = 19 ∨ i.toNat = 20 ∨ i.toNat = 21 ∨ i.toNat = 22 ∨ i.toNat = 23 ∨
      i.toNat = 24 ∨ i.toNat = 25 ∨ i.toNat = 26 ∨ i.toNat = 27 ∨ i.toNat = 28 ∨
      i.toNat = 29 := by omega
  rcases hcases with h | h | h | h | h | h | h | h | h | h | h
  · rw [h]; exact hcs.x19_eq
  · rw [h]; exact hcs.x20_eq
  · rw [h]; exact hcs.x21_eq
  · rw [h]; exact hcs.x22_eq
  · rw [h]; exact hcs.x23_eq
  · rw [h]; exact hcs.x24_eq
  · rw [h]; exact hcs.x25_eq
  · rw [h]; exact hcs.x26_eq
  · rw [h]; exact hcs.x27_eq
  · rw [h]; exact hcs.x28_eq
  · rw [h]; exact hcs.x29_eq

private theorem extractLsb'_0_64_eq_truncate (x : BitVec 128) :
    x.extractLsb' 0 64 = x.truncate 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.truncate, hi]

private theorem calleeSaved_vreg_lo_eq {s0 sf : Arm64.State}
    (hcs : AtomSep.CalleeSavedPreserved (AtomSep.MachineRegs.ofState s0)
      (AtomSep.MachineRegs.ofState sf))
    {i : BitVec 5} (hlo : 8 ≤ i.toNat) (hhi : i.toNat ≤ 15) :
    (sf.vregs.read i).extractLsb' 0 64 = (s0.vregs.read i).extractLsb' 0 64 := by
  rw [extractLsb'_0_64_eq_truncate, extractLsb'_0_64_eq_truncate]
  have hi : i = BitVec.ofNat 5 i.toNat := by
    apply BitVec.eq_of_toNat_eq; simp
  rw [hi]
  have hcases : i.toNat = 8 ∨ i.toNat = 9 ∨ i.toNat = 10 ∨ i.toNat = 11 ∨
      i.toNat = 12 ∨ i.toNat = 13 ∨ i.toNat = 14 ∨ i.toNat = 15 := by omega
  rcases hcases with h | h | h | h | h | h | h | h
  · rw [h]; exact hcs.d8_eq
  · rw [h]; exact hcs.d9_eq
  · rw [h]; exact hcs.d10_eq
  · rw [h]; exact hcs.d11_eq
  · rw [h]; exact hcs.d12_eq
  · rw [h]; exact hcs.d13_eq
  · rw [h]; exact hcs.d14_eq
  · rw [h]; exact hcs.d15_eq

private theorem applyHookRegWrites_preserves {ρ : Nat → BitVec 64} {sf : Arm64.State}
    (ws : List HookRegWrite) :
    ∀ (ps : Arm64PartialFastState),
      (∀ i : BitVec 5, i ≠ 31#5 →
        (ps.gprTags.get i).agrees ρ (ps.fs.regs.get i) (sf.regs.read i) ∧
        (ps.gprTags.get i).idsLt ps.nextMmapId) →
      (∀ w ∈ ws, w.reg ≠ 31#5 →
        w.tag.agrees ρ w.val (sf.regs.read w.reg) ∧ w.tag.idsLt ps.nextMmapId) →
      ∃ regs' gprTags',
        applyHookRegWrites ps ws =
          { ps with fs := { ps.fs with regs := regs' }, gprTags := gprTags' } ∧
        ∀ i : BitVec 5, i ≠ 31#5 →
          (gprTags'.get i).agrees ρ (regs'.get i) (sf.regs.read i) ∧
          (gprTags'.get i).idsLt ps.nextMmapId := by
  induction ws with
  | nil =>
    intro ps hcur _
    exact ⟨ps.fs.regs, ps.gprTags, rfl, hcur⟩
  | cons w rest ih =>
    intro ps hcur hws
    dsimp only [applyHookRegWrites]
    rcases w with ⟨reg, val, tag⟩
    have hw := hws ⟨reg, val, tag⟩ (List.mem_cons_self ..)
    have hrest_base : ∀ w' ∈ rest, w'.reg ≠ 31#5 →
        w'.tag.agrees ρ w'.val (sf.regs.read w'.reg) ∧ w'.tag.idsLt ps.nextMmapId :=
      fun w' hw' hne => hws w' (List.mem_cons_of_mem _ hw') hne
    by_cases h31 : reg = 31#5
    · subst h31
      simp only [setReg64, beq_self_eq_true, Bool.cond_true]
      exact ih ps hcur hrest_base
    · have hb : (reg == 31#5) = false := beq_eq_false_iff_ne.mpr h31
      simp only [setReg64, hb, Bool.cond_false, RegTag.force_eq, forceR32_eq,
        Arm64FastState.writeReg64, forceBv64_eq]
      let ps1 : Arm64PartialFastState :=
        { ps with fs := { ps.fs with regs := ps.fs.regs.set reg val },
                  gprTags := ps.gprTags.set reg tag }
      have hcur1 : ∀ i : BitVec 5, i ≠ 31#5 →
          (ps1.gprTags.get i).agrees ρ (ps1.fs.regs.get i) (sf.regs.read i) ∧
          (ps1.gprTags.get i).idsLt ps1.nextMmapId := by
        intro i hi
        dsimp only [ps1]
        by_cases heq : i = reg
        · subst heq; simp only [R32.get_set_eq]; exact hw h31
        · simp only [R32.get_set_ne ps.gprTags heq, R32.get_set_ne ps.fs.regs heq]
          exact hcur i hi
      obtain ⟨regs', gprTags', heq1, hg1⟩ := ih ps1 hcur1 hrest_base
      exact ⟨regs', gprTags', heq1, hg1⟩

/-- Shadow-to-real uniqueness: if `ShadowMapsTo ρ ps sa ra` and `raW` is a valid resolved write
    covering `sa = raW.shadowEa + k`, then `ra = raW.realEa ρ + k`. -/
private theorem shadowMapsTo_eq_realEa {ρ : Nat → BitVec 64} {ps : Arm64PartialFastState}
    {s0 : Arm64.State} (h0 : ps.Agrees ρ s0) {len : Nat} {raW : ResolvedAddr}
    (hval : ps.ResolvedAddrValid len raW)
    (hmap : raW.isStatic = true → ∀ k < len,
      (ps.fs.mem.perm (raW.shadowEa + BitVec.ofNat 64 k)).mapped = true)
    {sa ra : BitVec 64} (hsm : ShadowMapsTo ρ ps sa ra)
    {k : Nat} (hk : k < len) (hsa : sa = raW.shadowEa + BitVec.ofNat 64 k) :
    ra = raW.realEa ρ + BitVec.ofNat 64 k := by
  obtain ⟨hstatic_cases, hmmap_cases⟩ := resolvedAddr_write_cases h0 hval hmap
  rcases hsm with ⟨rfl, hva, hno⟩ | ⟨r, hr, hact, off, hoff, rfl, rfl⟩
  · rcases hstatic_cases sa hva hno with ⟨i, hi, hsa', hra'⟩ | hne
    · have hlen64 := resolvedAddr_len_le_2pow64 h0.mmapsWf hval
      have heq_ik : i = k := by
        have hsub := congrArg (· - raW.shadowEa) (hsa'.symm.trans hsa)
        rw [bv64_add_sub_cancel_left, bv64_add_sub_cancel_left] at hsub
        have htn := congrArg BitVec.toNat hsub
        simp only [BitVec.toNat_ofNat] at htn
        rw [Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)] at htn
        exact htn
      subst heq_ik
      exact hra'
    · exact absurd hsa (hne k hk).1
  · rcases hmmap_cases r hr hact off hoff with ⟨i, hi, hsa', hra'⟩ | hne
    · have hlen64 := resolvedAddr_len_le_2pow64 h0.mmapsWf hval
      have heq_ik : i = k := by
        have hsub := congrArg (· - raW.shadowEa) (hsa'.symm.trans hsa)
        rw [bv64_add_sub_cancel_left, bv64_add_sub_cancel_left] at hsub
        have htn := congrArg BitVec.toNat hsub
        simp only [BitVec.toNat_ofNat] at htn
        rw [Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)] at htn
        exact htn
      subst heq_ik
      exact hra'
    · exact absurd hsa (hne k hk).1

private theorem applyHookMemWrites_preserves {ρ : Nat → BitVec 64}
    {ps0 : Arm64PartialFastState} {s0 sf : Arm64.State}
    (h0 : ps0.Agrees ρ s0)
    (ws : List HookMemWrite)
    (hws : ∀ w ∈ ws, ∃ raW : ResolvedAddr,
      raW.shadowEa = w.shadowAddr ∧
      ps0.ResolvedAddrValid w.bytes.length raW ∧
      (raW.isStatic = true →
        ∀ k < w.bytes.length, (ps0.fs.mem.perm (w.shadowAddr + BitVec.ofNat 64 k)).mapped = true) ∧
      sf.mem.readBytes (raW.realEa ρ) w.bytes.length = w.bytes) :
    ∀ (ps : Arm64PartialFastState),
      ps.mmaps = ps0.mmaps →
      ps.nextMmapId = ps0.nextMmapId →
      (∀ a, ps.fs.mem.perm a = ps0.fs.mem.perm a) →
      ps.fs.mem.PermSound →
      ps.fs.mem.NoLazyFree →
      ps.memTags.idsLt ps0.nextMmapId →
      (∀ sa ra : BitVec 64, ShadowMapsTo ρ ps0 sa ra →
        (ps0.fs.mem.perm sa).mapped = true →
        ws.any (fun w => inAddrRange w.shadowAddr w.bytes.length sa) = false →
        (ps.memTags.get sa).agrees ρ (ps.fs.mem.read8 sa) (sf.mem.read8 ra)) →
      ∃ fm' mt',
        applyHookMemWrites ps ws =
          { ps with fs := { ps.fs with mem := fm' }, memTags := mt' } ∧
        (∀ a, fm'.perm a = ps.fs.mem.perm a) ∧
        (∀ a, fm'.vmMeta a = ps.fs.mem.vmMeta a) ∧
        fm'.PermSound ∧
        fm'.NoLazyFree ∧
        mt'.idsLt ps0.nextMmapId ∧
        (∀ sa ra : BitVec 64, ShadowMapsTo ρ ps0 sa ra →
          (ps0.fs.mem.perm sa).mapped = true →
          (mt'.get sa).agrees ρ (fm'.read8 sa) (sf.mem.read8 ra)) := by
  induction ws with
  | nil =>
    intro ps _ _ _ hps hnlf hids hag
    exact ⟨ps.fs.mem, ps.memTags, rfl, fun _ => rfl, fun _ => rfl, hps, hnlf, hids,
      fun sa ra hsm hmap => hag sa ra hsm hmap rfl⟩
  | cons w rest ih =>
    intro ps hmmaps hnid hperm0 hps hnlf hids hag
    dsimp only [applyHookMemWrites]
    simp only [PartialMemTags.force_eq]
    obtain ⟨raW, hshW, hvalW, hmapW, hrbW⟩ := hws w (List.mem_cons_self ..)
    have hlen64 := resolvedAddr_len_le_2pow64 h0.mmapsWf hvalW
    have hrest_ws : ∀ w' ∈ rest, ∃ raW' : ResolvedAddr,
        raW'.shadowEa = w'.shadowAddr ∧
        ps0.ResolvedAddrValid w'.bytes.length raW' ∧
        (raW'.isStatic = true →
          ∀ k < w'.bytes.length, (ps0.fs.mem.perm (w'.shadowAddr + BitVec.ofNat 64 k)).mapped = true) ∧
        sf.mem.readBytes (raW'.realEa ρ) w'.bytes.length = w'.bytes :=
      fun w' hw' => hws w' (List.mem_cons_of_mem _ hw')
    have hperm_step : ∀ a, (ps.fs.mem.writeBytes w.shadowAddr w.bytes).perm a = ps.fs.mem.perm a :=
      fun a => by simp [FastMem.perm_eq, FastMem.toMem_writeBytes, mem_writeBytes_perm]
    have hvm_step : ∀ a, (ps.fs.mem.writeBytes w.shadowAddr w.bytes).vmMeta a = ps.fs.mem.vmMeta a :=
      fun a => by
        simp [FastMem.vmMeta_eq, FastMem.toMem_writeBytes,
          mem_writeBytes_vmMeta_of_noLazyFree hnlf]
    let psNext : Arm64PartialFastState :=
      { ps with fs := ps.fs.withMem (ps.fs.mem.writeBytes w.shadowAddr w.bytes),
                memTags := ps.memTags.clearRange w.shadowAddr w.bytes.length }
    have hag_step : ∀ sa ra : BitVec 64, ShadowMapsTo ρ ps0 sa ra →
        (ps0.fs.mem.perm sa).mapped = true →
        rest.any (fun w' => inAddrRange w'.shadowAddr w'.bytes.length sa) = false →
        (psNext.memTags.get sa).agrees ρ (psNext.fs.mem.read8 sa) (sf.mem.read8 ra) := by
      intro sa ra hsm hmap_sa hnotrest
      dsimp only [psNext, Arm64FastState.withMem]
      rw [PartialMemTags.get_clearRange]
      cases hin : inAddrRange w.shadowAddr w.bytes.length sa with
      | true =>
        simp only [↓reduceIte, ByteTag.agrees, FastMem.read8_eq, FastMem.toMem_writeBytes]
        have hk : (sa - w.shadowAddr).toNat < w.bytes.length := (inAddrRange_iff ..).mp hin
        have hsa_eq : sa = w.shadowAddr + BitVec.ofNat 64 (sa - w.shadowAddr).toNat := by
          rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, bv64_add_sub_cancel_right]
        have hra_eq := shadowMapsTo_eq_realEa h0 hvalW
          (fun hs k hk' => by rw [hshW]; exact hmapW hs k hk') hsm hk (by rwa [hshW])
        rw [hsa_eq, mem_writeBytes_read8_at _ w.bytes w.shadowAddr _ hlen64 hk,
          hra_eq, read8_of_readBytes_eq hrbW hk]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, FastMem.read8_eq, FastMem.toMem_writeBytes]
        have hout : ∀ i < w.bytes.length, sa ≠ w.shadowAddr + BitVec.ofNat 64 i := by
          intro i hi heq
          rw [heq, inAddrRange_add_ofNat hlen64 hi] at hin
          cases hin
        rw [mem_writeBytes_read8_out _ w.bytes hout, ← FastMem.read8_eq]
        exact hag sa ra hsm hmap_sa (by simp [List.any_cons, hin, hnotrest])
    obtain ⟨fm', mt', heq', fperm, fvm, fps, fnlf, fids, fag⟩ :=
      ih hrest_ws psNext hmmaps hnid (fun a => (hperm_step a).trans (hperm0 a))
        (FastMem.permSound_writeBytes hps _ _)
        (FastMem.noLazyFree_writeBytes hnlf _ _)
        (PartialMemTags.idsLt_clearRange w.shadowAddr w.bytes.length hids)
        hag_step
    exact ⟨fm', mt', heq', fun a => (fperm a).trans (hperm_step a),
      fun a => (fvm a).trans (hvm_step a), fps, fnlf, fids, fag⟩

/-- Soundness of `applyHookReturn`: given `ps.Agrees ρ s0` and a post-call state `sf` satisfying
    the AAPCS64 + `HoareHookBridge` postcondition, concludes
    `(applyHookReturn ps nextPc regWrites memWrites uninitShadowRanges).Agrees ρ sf`. -/
theorem applyHookReturn_agrees {ρ : Nat → BitVec 64} {ps : Arm64PartialFastState}
    {s0 sf : Arm64.State} {nextPc : BitVec 64}
    {regWrites : List HookRegWrite} {memWrites : List HookMemWrite}
    {uninitShadowRanges : List (BitVec 64 × Nat)}
    (h0 : ps.Agrees ρ s0)
    (hstatus : sf.status = s0.status)
    (hpc : sf.pc = nextPc)
    (hcs : AtomSep.CalleeSavedPreserved (AtomSep.MachineRegs.ofState s0)
      (AtomSep.MachineRegs.ofState sf))
    (htp : sf.tpidrEl0 = s0.tpidrEl0)
    (hexcl : sf.exclFails = s0.exclFails)
    (hos : sf.os = s0.os)
    (hkf : s0.mem.KeepsFrozen sf.mem)
    (hperm : ∀ a, sf.mem.perm a = s0.mem.perm a)
    (hvm : ∀ a, sf.mem.vmMeta a = s0.mem.vmMeta a)
    (hva : AtomSep.UserVaMappedMem sf.mem)
    (hsig : AtomSep.SigStateInvState sf)
    (hgap : ∀ a : BitVec 64, ps.staticLoEnd ≤ a.toNat → a.toNat < ps.staticHiStart →
      (∀ r ∈ ps.mmaps, ¬ InActiveMmap ρ r a) → sf.mem.cells a = none)
    (hreg_writes : ∀ w ∈ regWrites, w.reg ≠ 31#5 →
      w.tag.agrees ρ w.val (sf.regs.read w.reg) ∧ w.tag.idsLt ps.nextMmapId)
    (hmem_writes : ∀ w ∈ memWrites, ∃ raW : ResolvedAddr,
      raW.shadowEa = w.shadowAddr ∧
      ps.ResolvedAddrValid w.bytes.length raW ∧
      (raW.isStatic = true →
        ∀ k < w.bytes.length, (ps.fs.mem.perm (w.shadowAddr + BitVec.ofNat 64 k)).mapped = true) ∧
      sf.mem.readBytes (raW.realEa ρ) w.bytes.length = w.bytes)
    (hmem_unchanged : ∀ sa ra : BitVec 64, ShadowMapsTo ρ ps sa ra →
      uninitShadowRanges.any (fun r => inAddrRange r.1 r.2 sa) = false →
      memWrites.any (fun w => inAddrRange w.shadowAddr w.bytes.length sa) = false →
      sf.mem.read8 ra = s0.mem.read8 ra) :
    (ps.applyHookReturn nextPc regWrites memWrites uninitShadowRanges).Agrees ρ sf := by
  unfold applyHookReturn
  simp only [PartialMemTags.force_eq, Arm64FastState.withPc, forceBv64_eq]
  let ps1 : Arm64PartialFastState :=
    { ps with
      fs := { ps.fs with pc := nextPc }
      gprTags := poisonCallerSavedGprs ps.gprTags
      vregTags := poisonCallerSavedVRegs ps.vregTags
      pstatePoison := true
      fpsrPoison := true
      ditPoison := true
      memTags := ps.memTags.markUninitRanges uninitShadowRanges }
  have hps1_gprs : ∀ i : BitVec 5, i ≠ 31#5 →
      (ps1.gprTags.get i).agrees ρ (ps1.fs.regs.get i) (sf.regs.read i) ∧
      (ps1.gprTags.get i).idsLt ps1.nextMmapId := by
    intro i hi
    dsimp only [ps1]
    rw [get_poisonCallerSavedGprs]
    split
    · rename_i hcs_rng
      rw [calleeSaved_gpr_eq hcs hcs_rng.1 hcs_rng.2]
      exact ⟨h0.gprs i hi, h0.gprTagsIdsLt i hi⟩
    · simp only [RegTag.agrees, RegTag.idsLt, and_self]
  have hps1_vregs : ∀ i : BitVec 5,
      (ps1.vregTags.get i).agrees ρ (ps1.fs.vregs.get i) (sf.vregs.read i) ∧
      (ps1.vregTags.get i).idsLt ps1.nextMmapId := by
    intro i
    dsimp only [ps1]
    rw [get_poisonCallerSavedVRegs]
    split
    · rename_i hcs_rng
      exact ⟨VRegTag.agrees_poisonHi64 (h0.vregs i) (calleeSaved_vreg_lo_eq hcs hcs_rng.1 hcs_rng.2),
        VRegTag.idsLt_poisonHi64 (h0.vregTagsIdsLt i)⟩
    · exact ⟨trivial, ⟨fun j _ => by simp [VRegTag.lo8, ByteTag.idsLt],
                       fun j _ => by simp [VRegTag.hi8, ByteTag.idsLt]⟩⟩
  have hps1_mem : ∀ sa ra : BitVec 64, ShadowMapsTo ρ ps sa ra →
      (ps.fs.mem.perm sa).mapped = true →
      memWrites.any (fun w => inAddrRange w.shadowAddr w.bytes.length sa) = false →
      (ps1.memTags.get sa).agrees ρ (ps1.fs.mem.read8 sa) (sf.mem.read8 ra) := by
    intro sa ra hsm hmap_sa hnotw
    dsimp only [ps1]
    rw [PartialMemTags.get_markUninitRanges]
    cases hun : uninitShadowRanges.any (fun r => inAddrRange r.1 r.2 sa) with
    | true => trivial
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hmem_unchanged sa ra hsm hun hnotw]
      rcases hsm with ⟨rfl, hva_sa, hno_sa⟩ | ⟨r, hr, hact, off, hoff, rfl, rfl⟩
      · exact (h0.staticMem sa hva_sa hno_sa).2.2 hmap_sa
      · exact (h0.mmapMem r hr hact off hoff).2.2
  obtain ⟨regs', gprTags', hps2_eq, rgprs⟩ :=
    applyHookRegWrites_preserves regWrites ps1 hps1_gprs hreg_writes
  rw [show applyHookRegWrites ps1 regWrites =
        { ps1 with fs := { ps1.fs with regs := regs' }, gprTags := gprTags' } from hps2_eq]
  obtain ⟨fm', mt', hps3_eq, mperm, mvm, mps, mnlf, mids, mag⟩ :=
    applyHookMemWrites_preserves h0 memWrites hmem_writes
      { ps1 with fs := { ps1.fs with regs := regs' }, gprTags := gprTags' }
      rfl rfl (fun _ => rfl) h0.permSound h0.noLazyFree
      (PartialMemTags.idsLt_markUninitRanges uninitShadowRanges h0.memTagsIdsLt) hps1_mem
  rw [hps3_eq]
  refine
    { status := hstatus.trans h0.status
      pc := hpc
      sp := hcs.sp_eq.trans h0.sp
      tpidrEl0 := htp.trans h0.tpidrEl0
      dit := fun hc => Bool.noConfusion hc
      exclFails := hexcl.trans h0.exclFails
      pstate := fun hc => Bool.noConfusion hc
      fpsr := fun hc => Bool.noConfusion hc
      gprs := fun i hi => (rgprs i hi).1
      vregs := fun i => (hps1_vregs i).1
      fs := by rw [hos]; exact h0.fs
      brkStart := by rw [hos]; exact h0.brkStart
      brk := by rw [hos]; exact h0.brk
      physMemAvail := by rw [hos]; exact h0.physMemAvail
      trace := by rw [hos]; exact h0.trace
      sigActions := fun sig => by rw [hos]; exact h0.sigActions sig
      sigAltStack := by rw [hos]; exact h0.sigAltStack
      sigMask := by rw [hos]; exact h0.sigMask
      sigPending := by rw [hos]; exact h0.sigPending
      sigInv := hsig
      userVa := hva
      mmapsWf := h0.mmapsWf
      placementOk := h0.placementOk
      mmapIdsLt := h0.mmapIdsLt
      nextMmapIdLe := h0.nextMmapIdLe
      gprTagsIdsLt := fun i hi => (rgprs i hi).2
      vregTagsIdsLt := fun i => (hps1_vregs i).2
      memTagsIdsLt := mids
      staticMem := fun a hva_a hno => by
        obtain ⟨hp0, hv0, _⟩ := h0.staticMem a hva_a hno
        exact ⟨by dsimp only; rw [hperm a, hp0, mperm a],
               by dsimp only; rw [hvm a, hv0, mvm a],
               fun hm => mag a a (Or.inl ⟨rfl, hva_a, hno⟩) (by dsimp only at hm; rwa [mperm a] at hm)⟩
      mmapMem := fun r hr hact off hoff => by
        obtain ⟨hp0, hv0, _⟩ := h0.mmapMem r hr hact off hoff
        exact ⟨by dsimp only; rw [hperm _, hp0, mperm _],
               by dsimp only; rw [hvm _, hv0, mvm _],
               mag _ _ (Or.inr ⟨r, hr, hact, off, hoff, rfl, rfl⟩)
                 (h0.shadowMapped r hr hact off hoff)⟩
      relDisjointStatic := fun r hr hact off hoff => by
        dsimp only; rw [mperm _]; exact h0.relDisjointStatic r hr hact off hoff
      shadowMapped := fun r hr hact off hoff => by
        dsimp only; rw [mperm _]; exact h0.shadowMapped r hr hact off hoff
      gapUnmapped := hgap
      shadowGapUnmapped := fun a hlo hhi => by
        dsimp only; rw [mperm a]; exact h0.shadowGapUnmapped a hlo hhi
      shadowFresh := fun a hfr => by
        dsimp only; rw [mperm a]; exact h0.shadowFresh a hfr
      permSound := mps
      noLazyFree := mnlf
      decCacheInv := DecCache.inv_of_keepsFrozen hkf h0.decCacheInv
      brkBounds := h0.brkBounds }

/-- Convenience specialization of `applyHookReturn_agrees` directly consuming
    `HoareHookBridge.MaskedPostRel`. -/
theorem applyHookReturn_agrees_of_maskedPostRel {ρ : Nat → BitVec 64}
    {ps : Arm64PartialFastState} {keepDom writableDom : BitVec 64 → Bool}
    {s0 sf sf_sub : Arm64.State} {nextPc : BitVec 64}
    {regWrites : List HookRegWrite} {memWrites : List HookMemWrite}
    {uninitShadowRanges : List (BitVec 64 × Nat)}
    (h0 : ps.Agrees ρ s0)
    (hrel : MaskedPostRel keepDom writableDom s0 sf sf_sub)
    (hstatus : sf.status = s0.status)
    (hpc : sf.pc = nextPc)
    (hcs : AtomSep.CalleeSavedPreserved (AtomSep.MachineRegs.ofState s0)
      (AtomSep.MachineRegs.ofState sf))
    (htp : sf.tpidrEl0 = s0.tpidrEl0)
    (hexcl_nil : ps.fs.exclFails = [])
    (hgap_nw : ∀ a : BitVec 64, ps.staticLoEnd ≤ a.toNat → a.toNat < ps.staticHiStart →
      (∀ r ∈ ps.mmaps, ¬ InActiveMmap ρ r a) → writableDom a = false)
    (hreg_writes : ∀ w ∈ regWrites, w.reg ≠ 31#5 →
      w.tag.agrees ρ w.val (sf.regs.read w.reg) ∧ w.tag.idsLt ps.nextMmapId)
    (hmem_writes : ∀ w ∈ memWrites, ∃ raW : ResolvedAddr,
      raW.shadowEa = w.shadowAddr ∧
      ps.ResolvedAddrValid w.bytes.length raW ∧
      (raW.isStatic = true →
        ∀ k < w.bytes.length, (ps.fs.mem.perm (w.shadowAddr + BitVec.ofNat 64 k)).mapped = true) ∧
      sf.mem.readBytes (raW.realEa ρ) w.bytes.length = w.bytes)
    (hmem_outside : ∀ sa ra : BitVec 64, ShadowMapsTo ρ ps sa ra →
      uninitShadowRanges.any (fun r => inAddrRange r.1 r.2 sa) = false →
      memWrites.any (fun w => inAddrRange w.shadowAddr w.bytes.length sa) = false →
      writableDom ra = false) :
    (ps.applyHookReturn nextPc regWrites memWrites uninitShadowRanges).Agrees ρ sf :=
  applyHookReturn_agrees h0 hstatus hpc hcs htp
    (hrel.exclFails_eq_of_nil (h0.exclFails.trans hexcl_nil))
    hrel.os_eq hrel.keeps_frozen hrel.mem_perm
    (fun a => hrel.vmMeta_eq_of_not_lazyFree (h0.actual_isLazyFree_false a))
    (hrel.userVaMapped h0.userVa)
    (hrel.sigStateInv h0.sigInv)
    (fun a hlo hhi hno => by
      rw [hrel.mem_outside a (hgap_nw a hlo hhi hno)]
      exact h0.gapUnmapped a hlo hhi hno)
    hreg_writes hmem_writes
    (fun sa ra hsm hun hmw => by
      simp only [AsmCore.Mem.read8, hrel.mem_outside ra (hmem_outside sa ra hsm hun hmw)])

private theorem applyHookRegWrites_guardedStatic (ws : List HookRegWrite) :
    ∀ (ps : Arm64PartialFastState),
      (applyHookRegWrites ps ws).guardedStatic = ps.guardedStatic ∧
      (applyHookRegWrites ps ws).fs.mem = ps.fs.mem := by
  induction ws with
  | nil => intro ps; exact ⟨rfl, rfl⟩
  | cons w rest ih =>
    intro ps
    obtain ⟨h1, h2⟩ := ih (ps.setReg64 (.gpr w.reg) w.val w.tag)
    simp only [applyHookRegWrites, h1, h2, setReg64_guardedStatic, setReg64_fs_mem, and_self]

private theorem applyHookMemWrites_guardedStatic (ws : List HookMemWrite) :
    ∀ (ps : Arm64PartialFastState),
      (applyHookMemWrites ps ws).guardedStatic = ps.guardedStatic ∧
      ∀ a, (applyHookMemWrites ps ws).fs.mem.perm a = ps.fs.mem.perm a := by
  induction ws with
  | nil => intro ps; exact ⟨rfl, fun _ => rfl⟩
  | cons w rest ih =>
    intro ps
    dsimp only [applyHookMemWrites]
    simp only [PartialMemTags.force_eq]
    obtain ⟨h1, h2⟩ := ih ({ ps with
      fs := ps.fs.withMem (ps.fs.mem.writeBytes w.shadowAddr w.bytes)
      memTags := ps.memTags.clearRange w.shadowAddr w.bytes.length })
    refine ⟨h1, fun a => (h2 a).trans ?_⟩
    simp [Arm64FastState.withMem, FastMem.perm_eq, FastMem.toMem_writeBytes, mem_writeBytes_perm]

theorem applyHookReturn_guardedStatic (ps : Arm64PartialFastState) (nextPc : BitVec 64)
    (regWrites : List HookRegWrite) (memWrites : List HookMemWrite)
    (uninitShadowRanges : List (BitVec 64 × Nat)) :
    (ps.applyHookReturn nextPc regWrites memWrites uninitShadowRanges).guardedStatic =
      ps.guardedStatic := by
  unfold applyHookReturn
  simp only [PartialMemTags.force_eq]
  rw [(applyHookMemWrites_guardedStatic memWrites _).1,
      (applyHookRegWrites_guardedStatic regWrites _).1]

theorem applyHookReturn_perm_eq (ps : Arm64PartialFastState) (nextPc : BitVec 64)
    (regWrites : List HookRegWrite) (memWrites : List HookMemWrite)
    (uninitShadowRanges : List (BitVec 64 × Nat)) (a : BitVec 64) :
    (ps.applyHookReturn nextPc regWrites memWrites uninitShadowRanges).fs.mem.perm a =
      ps.fs.mem.perm a := by
  unfold applyHookReturn
  simp only [PartialMemTags.force_eq]
  rw [(applyHookMemWrites_guardedStatic memWrites _).2 a,
      (applyHookRegWrites_guardedStatic regWrites _).2]
  simp [Arm64FastState.withPc]

theorem applyHookReturn_guardedStaticMapped {ps : Arm64PartialFastState} (nextPc : BitVec 64)
    (regWrites : List HookRegWrite) (memWrites : List HookMemWrite)
    (uninitShadowRanges : List (BitVec 64 × Nat))
    (hgm : GuardedStaticMapped ps) :
    GuardedStaticMapped (ps.applyHookReturn nextPc regWrites memWrites uninitShadowRanges) :=
  guardedStaticMapped_of_same_perm
    (applyHookReturn_guardedStatic ps nextPc regWrites memWrites uninitShadowRanges)
    (fun a _ hm => by rw [applyHookReturn_perm_eq]; exact hm)
    hgm

end Arm64PartialFastState

theorem agrees_withGuardedStatic {ρ : Nat → BitVec 64} {ps : Arm64PartialFastState}
    {s : Arm64.State} (h : ps.Agrees ρ s) (gs : List (BitVec 64 × Nat)) :
    (ps.withGuardedStatic gs).Agrees ρ s :=
  Arm64PartialFastState.agrees_withGuardedStatic h gs

theorem guardedStaticMapped_withGuardedStatic_cons {ps : Arm64PartialFastState}
    {addr : BitVec 64} {len : Nat}
    (hgm : GuardedStaticMapped ps)
    (hlim : addr.toNat + len ≤ Arm64.USER_VA_LIMIT)
    (hmap : ∀ a : BitVec 64, inAddrRange addr len a = true → (ps.fs.mem.perm a).mapped = true) :
    GuardedStaticMapped (ps.withGuardedStatic ((addr, len) :: ps.guardedStatic)) :=
  Arm64PartialFastState.guardedStaticMapped_withGuardedStatic_cons hgm hlim hmap

theorem checkGuardedStaticMapped_sound {ps : Arm64PartialFastState}
    (hps : ps.fs.mem.PermSound)
    (hchk : checkGuardedStaticMapped ps = true) :
    GuardedStaticMapped ps :=
  Arm64PartialFastState.checkGuardedStaticMapped_sound hps hchk

end ProofLib.Arm64.FastExec
