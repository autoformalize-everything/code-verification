/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64.Trusted.ISA.State
public import Arm64.Trusted.ISA.Syntax
public import ProofLib.BV.Regs
public import ProofLib.Core.V4.Core.IR

/-!
# AArch64 Architectural Locations & State Projections (`ProofLib.Arm64.V4.Arm64Loc`)

- **Layer / Role**: AArch64 ProofLib V4 backend (`prooflib-arm64`, `Role::Proof`, `0 TCB`).
- **Scope**: Tracked AArch64 architectural state locations (`X0..X30`, `SP`, `V0..V31`, and
  exploded `Bool` PSTATE flags `FlagN`/`FlagZ`/`FlagC`/`FlagV`), static SSA type map (`Ty`),
  `Arm64.CpuState` and `AtomSep.MachineRegs` read/write projections, and roundtrip/frame
  preservation lemmas matching `tools/vdec/vdec-arm64/src/loc.rs`.
-/

open _root_.Arm64
open ProofLib.V4

namespace ProofLib.Arm64.V4

public section

/-- Tracked AArch64 architectural state locations for ProofLib V4.
    Zero packed flags aggregate: PSTATE condition bits live as four independent `Ty.bool`
    locations (`flagN`, `flagZ`, `flagC`, `flagV`). -/
inductive Arm64Loc where
  /-- General-purpose 64-bit register `x0..x30` (excluding `xzr`/`sp`). -/
  | x (n : Fin 31)
  /-- Stack pointer `sp`. -/
  | sp
  /-- 128-bit FP/SIMD vector register `v0..v31`. -/
  | v (n : Fin 32)
  /-- Exploded PSTATE negative flag (`N : Bool`). -/
  | flagN
  /-- Exploded PSTATE zero flag (`Z : Bool`). -/
  | flagZ
  /-- Exploded PSTATE carry flag (`C : Bool`). -/
  | flagC
  /-- Exploded PSTATE overflow flag (`V : Bool`). -/
  | flagV
  deriving Repr, Inhabited

@[expose] section
deriving instance DecidableEq, BEq for Arm64Loc
end

namespace Arm64Loc

/-- Construct general-purpose register location `x_n` for `n < 31`. -/
abbrev gpr (n : Nat) (h : n < 31 := by omega) : Arm64Loc :=
  .x ⟨n, h⟩

/-- Construct vector register location `v_n` for `n < 32`. -/
abbrev vreg (n : Nat) (h : n < 32 := by omega) : Arm64Loc :=
  .v ⟨n, h⟩

abbrev x0 : Arm64Loc := .x ⟨0, by omega⟩
abbrev x1 : Arm64Loc := .x ⟨1, by omega⟩
abbrev x2 : Arm64Loc := .x ⟨2, by omega⟩
abbrev x3 : Arm64Loc := .x ⟨3, by omega⟩
abbrev x4 : Arm64Loc := .x ⟨4, by omega⟩
abbrev x5 : Arm64Loc := .x ⟨5, by omega⟩
abbrev x6 : Arm64Loc := .x ⟨6, by omega⟩
abbrev x7 : Arm64Loc := .x ⟨7, by omega⟩
abbrev x8 : Arm64Loc := .x ⟨8, by omega⟩
abbrev x9 : Arm64Loc := .x ⟨9, by omega⟩
abbrev x10 : Arm64Loc := .x ⟨10, by omega⟩
abbrev x11 : Arm64Loc := .x ⟨11, by omega⟩
abbrev x12 : Arm64Loc := .x ⟨12, by omega⟩
abbrev x13 : Arm64Loc := .x ⟨13, by omega⟩
abbrev x14 : Arm64Loc := .x ⟨14, by omega⟩
abbrev x15 : Arm64Loc := .x ⟨15, by omega⟩
abbrev x16 : Arm64Loc := .x ⟨16, by omega⟩
abbrev x17 : Arm64Loc := .x ⟨17, by omega⟩
abbrev x18 : Arm64Loc := .x ⟨18, by omega⟩
abbrev x19 : Arm64Loc := .x ⟨19, by omega⟩
abbrev x20 : Arm64Loc := .x ⟨20, by omega⟩
abbrev x21 : Arm64Loc := .x ⟨21, by omega⟩
abbrev x22 : Arm64Loc := .x ⟨22, by omega⟩
abbrev x23 : Arm64Loc := .x ⟨23, by omega⟩
abbrev x24 : Arm64Loc := .x ⟨24, by omega⟩
abbrev x25 : Arm64Loc := .x ⟨25, by omega⟩
abbrev x26 : Arm64Loc := .x ⟨26, by omega⟩
abbrev x27 : Arm64Loc := .x ⟨27, by omega⟩
abbrev x28 : Arm64Loc := .x ⟨28, by omega⟩
abbrev x29 : Arm64Loc := .x ⟨29, by omega⟩
abbrev x30 : Arm64Loc := .x ⟨30, by omega⟩

abbrev v0 : Arm64Loc := .v ⟨0, by omega⟩
abbrev v1 : Arm64Loc := .v ⟨1, by omega⟩
abbrev v2 : Arm64Loc := .v ⟨2, by omega⟩
abbrev v3 : Arm64Loc := .v ⟨3, by omega⟩
abbrev v4 : Arm64Loc := .v ⟨4, by omega⟩
abbrev v5 : Arm64Loc := .v ⟨5, by omega⟩
abbrev v6 : Arm64Loc := .v ⟨6, by omega⟩
abbrev v7 : Arm64Loc := .v ⟨7, by omega⟩
abbrev v8 : Arm64Loc := .v ⟨8, by omega⟩
abbrev v9 : Arm64Loc := .v ⟨9, by omega⟩
abbrev v10 : Arm64Loc := .v ⟨10, by omega⟩
abbrev v11 : Arm64Loc := .v ⟨11, by omega⟩
abbrev v12 : Arm64Loc := .v ⟨12, by omega⟩
abbrev v13 : Arm64Loc := .v ⟨13, by omega⟩
abbrev v14 : Arm64Loc := .v ⟨14, by omega⟩
abbrev v15 : Arm64Loc := .v ⟨15, by omega⟩
abbrev v16 : Arm64Loc := .v ⟨16, by omega⟩
abbrev v17 : Arm64Loc := .v ⟨17, by omega⟩
abbrev v18 : Arm64Loc := .v ⟨18, by omega⟩
abbrev v19 : Arm64Loc := .v ⟨19, by omega⟩
abbrev v20 : Arm64Loc := .v ⟨20, by omega⟩
abbrev v21 : Arm64Loc := .v ⟨21, by omega⟩
abbrev v22 : Arm64Loc := .v ⟨22, by omega⟩
abbrev v23 : Arm64Loc := .v ⟨23, by omega⟩
abbrev v24 : Arm64Loc := .v ⟨24, by omega⟩
abbrev v25 : Arm64Loc := .v ⟨25, by omega⟩
abbrev v26 : Arm64Loc := .v ⟨26, by omega⟩
abbrev v27 : Arm64Loc := .v ⟨27, by omega⟩
abbrev v28 : Arm64Loc := .v ⟨28, by omega⟩
abbrev v29 : Arm64Loc := .v ⟨29, by omega⟩
abbrev v30 : Arm64Loc := .v ⟨30, by omega⟩
abbrev v31 : Arm64Loc := .v ⟨31, by omega⟩

/-- Static V4 SSA type of an architectural AArch64 location. -/
@[expose, reducible] def ty : Arm64Loc → Ty
  | .x _ | .sp => .int .w64
  | .v _ => .v128
  | .flagN | .flagZ | .flagC | .flagV => .bool

/-- Canonical Lean identifier matching `tools/vdec/vdec-arm64/src/loc.rs` (`lean_name`). -/
@[expose] def leanName : Arm64Loc → String
  | .x n => s!"x{n.val}"
  | .v n => s!"v{n.val}"
  | .sp => "sp"
  | .flagN => "flagN"
  | .flagZ => "flagZ"
  | .flagC => "flagC"
  | .flagV => "flagV"

/-- Convert a decoded `Arm64.Reg` to an `Arm64Loc` (`none` for `xzr` or invalid GPR `31`). -/
@[expose] def ofReg? : Reg → Option Arm64Loc
  | .gpr idx =>
      if h : idx.toNat < 31 then some (.x ⟨idx.toNat, h⟩) else none
  | .sp => some .sp
  | .xzr => none

/-- Convert an `Arm64.VReg` (`BitVec 5`) to an `Arm64Loc`. -/
@[expose] def ofVReg (idx : VReg) : Arm64Loc :=
  .v ⟨idx.toNat, idx.isLt⟩

/-- Convert an `Arm64Loc` back to an `Arm64.Reg` when it is a GPR or `sp`. -/
@[expose] def toReg? : Arm64Loc → Option Reg
  | .x n => some (.gpr (BitVec.ofNat 5 n.val))
  | .sp => some .sp
  | _ => none

/-- Convert an `Arm64Loc` back to an `Arm64.VReg` when it is a vector register. -/
@[expose] def toVReg? : Arm64Loc → Option VReg
  | .v n => some (BitVec.ofNat 5 n.val)
  | _ => none

/-- All four exploded PSTATE flag locations. -/
@[expose] def allFlags : List Arm64Loc :=
  [.flagN, .flagZ, .flagC, .flagV]

/-- All 68 architectural locations tracked by ProofLib V4 (`x0..x30`, `v0..v31`, `sp`, NZCV),
    in the exact order of `tools/vdec/vdec-arm64/src/loc.rs` (`all_tracked`). -/
@[expose] def allTracked : List Arm64Loc :=
  (List.finRange 31).map Arm64Loc.x ++
    (List.finRange 32).map Arm64Loc.v ++
    [.sp] ++
    allFlags

/-- Standard AAPCS64 callee-preserved locations (`x19..x29`, `v8..v15`, `sp`),
    matching `tools/vdec/vdec-arm64/src/loc.rs` (`aapcs64_preserved`). -/
@[expose] def aapcs64Preserved : List Arm64Loc :=
  [x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29,
   v8, v9, v10, v11, v12, v13, v14, v15, .sp]

/-- Eligibility predicate for pure-only `IsaIslandSpec` operands/outputs:
    allows GPRs (`x0..x30`), vector registers (`v0..v31`), and exploded NZCV flags,
    while excluding the stack pointer `sp` (system/control state `{pc, dit, tpidr_el0, fpsr}`
    is not even in `Arm64Loc`). -/
@[expose] def isEligibleIslandLoc : Arm64Loc → Bool
  | .sp => false
  | _ => true

/-- Eligibility predicate over a list of `Arm64Loc`s for `IsaIslandSpec.eligibleLocs`. -/
@[expose] def eligibleIslandLocs (locs : List Arm64Loc) : Bool :=
  locs.all isEligibleIslandLoc

/-- Read one architectural location from `Arm64.CpuState` into a V4 `Val`. -/
@[expose] def readLoc {OsExt VmExt : Type} (s : CpuState OsExt VmExt) : Arm64Loc → Val
  | .x n => .int .w64 (s.regs.read (BitVec.ofNat 5 n.val))
  | .sp => .int .w64 s.sp
  | .v n => .v128 (s.vregs.read (BitVec.ofNat 5 n.val))
  | .flagN => .bool s.pstate.n
  | .flagZ => .bool s.pstate.z
  | .flagC => .bool s.pstate.c
  | .flagV => .bool s.pstate.v

/-- Write one V4 `Val` into an architectural location of `Arm64.CpuState`. -/
@[expose] def writeLoc {OsExt VmExt : Type} (s : CpuState OsExt VmExt)
    (loc : Arm64Loc) (v : Val) : CpuState OsExt VmExt :=
  match loc with
  | .x n => { s with regs := s.regs.write (BitVec.ofNat 5 n.val) v.as64 }
  | .sp => { s with sp := v.as64 }
  | .v n => s.writeVReg128 (BitVec.ofNat 5 n.val) v.as128
  | .flagN => { s with pstate := { s.pstate with n := v.asBool } }
  | .flagZ => { s with pstate := { s.pstate with z := v.asBool } }
  | .flagC => { s with pstate := { s.pstate with c := v.asBool } }
  | .flagV => { s with pstate := { s.pstate with v := v.asBool } }

/-- Write an ordered list of `(loc, val)` updates into `Arm64.CpuState`. -/
@[expose] def writeLocs {OsExt VmExt : Type} (s : CpuState OsExt VmExt)
    (updates : List (Arm64Loc × Val)) : CpuState OsExt VmExt :=
  updates.foldl (fun st (loc, val) => writeLoc st loc val) s

/-- Read one architectural location from `AtomSep.MachineRegs` into a V4 `Val`. -/
@[expose] def readMachineRegs (rb : AtomSep.MachineRegs) : Arm64Loc → Val
  | .x n => .int .w64 (rb.readGpr (BitVec.ofNat 5 n.val))
  | .sp => .int .w64 rb.sp
  | .v n => .v128 (rb.readVReg128 (BitVec.ofNat 5 n.val))
  | .flagN => .bool rb.pstate.n
  | .flagZ => .bool rb.pstate.z
  | .flagC => .bool rb.pstate.c
  | .flagV => .bool rb.pstate.v

/-- Write one V4 `Val` into an architectural location of `AtomSep.MachineRegs`. -/
@[expose] def writeMachineRegs (rb : AtomSep.MachineRegs)
    (loc : Arm64Loc) (v : Val) : AtomSep.MachineRegs :=
  match loc with
  | .x n => rb.writeGpr (BitVec.ofNat 5 n.val) v.as64
  | .sp => { rb with sp := v.as64 }
  | .v n => rb.writeVReg128 (BitVec.ofNat 5 n.val) v.as128
  | .flagN => { rb with pstate := { rb.pstate with n := v.asBool } }
  | .flagZ => { rb with pstate := { rb.pstate with z := v.asBool } }
  | .flagC => { rb with pstate := { rb.pstate with c := v.asBool } }
  | .flagV => { rb with pstate := { rb.pstate with v := v.asBool } }

/-- Write an ordered list of `(loc, val)` updates into `AtomSep.MachineRegs`. -/
@[expose] def writeMachineRegsList (rb : AtomSep.MachineRegs)
    (updates : List (Arm64Loc × Val)) : AtomSep.MachineRegs :=
  updates.foldl (fun st (loc, val) => writeMachineRegs st loc val) rb

/-! ## Algebraic & Preservation Lemmas -/

theorem allTracked_length : allTracked.length = 68 := by
  decide

theorem aapcs64Preserved_length : aapcs64Preserved.length = 20 := by
  decide

theorem ofReg?_toReg? (loc : Arm64Loc) {r : Reg} (h : loc.toReg? = some r) :
    ofReg? r = some loc := by
  cases loc with
  | x n =>
    simp [toReg?] at h
    subst h
    have hlt : (BitVec.ofNat 5 n.val).toNat < 31 := by
      simp [BitVec.toNat_ofNat]
      omega
    simp only [ofReg?, hlt, ↓reduceDIte]
    congr 2
    ext
    simp only [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  | sp =>
    simp [toReg?] at h
    subst h
    rfl
  | v _ | flagN | flagZ | flagC | flagV =>
    simp [toReg?] at h

theorem ofVReg_toVReg? (n : Fin 32) :
    ofVReg (BitVec.ofNat 5 n.val) = .v n := by
  simp only [ofVReg, BitVec.toNat_ofNat]
  congr 1
  ext
  exact Nat.mod_eq_of_lt n.isLt

theorem readLoc_ty {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (loc : Arm64Loc) :
    (readLoc s loc).ty = loc.ty := by
  cases loc <;> rfl

private theorem ofNat5_eq_iff_fin31 {a b : Fin 31} :
    BitVec.ofNat 5 a.val = BitVec.ofNat 5 b.val ↔ a = b := by
  constructor
  · intro h
    have hnat := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat] at hnat
    have ha : a.val % 32 = a.val := Nat.mod_eq_of_lt (by omega)
    have hb : b.val % 32 = b.val := Nat.mod_eq_of_lt (by omega)
    rw [ha, hb] at hnat
    exact Fin.ext hnat
  · intro h
    subst h
    rfl

private theorem ofNat5_eq_iff_fin32 {a b : Fin 32} :
    BitVec.ofNat 5 a.val = BitVec.ofNat 5 b.val ↔ a = b := by
  constructor
  · intro h
    have hnat := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat] at hnat
    have ha : a.val % 32 = a.val := Nat.mod_eq_of_lt a.isLt
    have hb : b.val % 32 = b.val := Nat.mod_eq_of_lt b.isLt
    rw [ha, hb] at hnat
    exact Fin.ext hnat
  · intro h
    subst h
    rfl

theorem readLoc_writeLoc_same {OsExt VmExt : Type} (s : CpuState OsExt VmExt)
    (loc : Arm64Loc) (v : Val) (hty : v.ty = loc.ty) :
    readLoc (writeLoc s loc v) loc = v := by
  cases loc <;> cases v <;> simp only [ty, Val.ty] at hty <;> try cases hty
  all_goals simp [writeLoc, readLoc, CpuState.writeVReg128, RegFile.read, RegFile.write,
    VRegFile.read, VRegFile.write, Val.as64, Val.as128, Val.asBool]

theorem readLoc_writeLoc_other {OsExt VmExt : Type} (s : CpuState OsExt VmExt)
    {loc₁ loc₂ : Arm64Loc} (hne : loc₁ ≠ loc₂) (v : Val) :
    readLoc (writeLoc s loc₁ v) loc₂ = readLoc s loc₂ := by
  cases loc₁ <;> cases loc₂ <;> simp only [writeLoc, readLoc, CpuState.writeVReg128,
    RegFile.read, RegFile.write, VRegFile.read, VRegFile.write]
  · rename_i a b
    have hne' : b ≠ a := fun h => hne (congrArg Arm64Loc.x h.symm)
    have hbv : BitVec.ofNat 5 b.val ≠ BitVec.ofNat 5 a.val := fun h =>
      hne' (ofNat5_eq_iff_fin31.mp h)
    simp only [hbv, ↓reduceIte]
  · exact absurd rfl hne
  · rename_i a b
    have hne' : b ≠ a := fun h => hne (congrArg Arm64Loc.v h.symm)
    have hbv : BitVec.ofNat 5 b.val ≠ BitVec.ofNat 5 a.val := fun h =>
      hne' (ofNat5_eq_iff_fin32.mp h)
    simp only [hbv, ↓reduceIte]
  · exact absurd rfl hne
  · exact absurd rfl hne
  · exact absurd rfl hne
  · exact absurd rfl hne

theorem writeLoc_preserves_pc {OsExt VmExt : Type} (s : CpuState OsExt VmExt)
    (loc : Arm64Loc) (v : Val) : (writeLoc s loc v).pc = s.pc := by
  cases loc <;> rfl

theorem writeLoc_preserves_dit {OsExt VmExt : Type} (s : CpuState OsExt VmExt)
    (loc : Arm64Loc) (v : Val) : (writeLoc s loc v).dit = s.dit := by
  cases loc <;> rfl

theorem writeLoc_preserves_tpidrEl0 {OsExt VmExt : Type} (s : CpuState OsExt VmExt)
    (loc : Arm64Loc) (v : Val) : (writeLoc s loc v).tpidrEl0 = s.tpidrEl0 := by
  cases loc <;> rfl

theorem writeLoc_preserves_mem {OsExt VmExt : Type} (s : CpuState OsExt VmExt)
    (loc : Arm64Loc) (v : Val) : (writeLoc s loc v).mem = s.mem := by
  cases loc <;> rfl

theorem writeLoc_preserves_status {OsExt VmExt : Type} (s : CpuState OsExt VmExt)
    (loc : Arm64Loc) (v : Val) : (writeLoc s loc v).status = s.status := by
  cases loc <;> rfl

theorem writeLoc_preserves_fpsr {OsExt VmExt : Type} (s : CpuState OsExt VmExt)
    (loc : Arm64Loc) (v : Val) : (writeLoc s loc v).fpsr = s.fpsr := by
  cases loc <;> rfl

theorem writeLoc_preserves_os {OsExt VmExt : Type} (s : CpuState OsExt VmExt)
    (loc : Arm64Loc) (v : Val) : (writeLoc s loc v).os = s.os := by
  cases loc <;> rfl

theorem writeLocs_nil {OsExt VmExt : Type} (s : CpuState OsExt VmExt) :
    writeLocs s [] = s := rfl

theorem writeLocs_cons {OsExt VmExt : Type} (s : CpuState OsExt VmExt)
    (loc : Arm64Loc) (v : Val) (rest : List (Arm64Loc × Val)) :
    writeLocs s ((loc, v) :: rest) = writeLocs (writeLoc s loc v) rest := rfl

theorem writeLocs_preserves_pc {OsExt VmExt : Type} (s : CpuState OsExt VmExt)
    (updates : List (Arm64Loc × Val)) : (writeLocs s updates).pc = s.pc := by
  induction updates generalizing s with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨loc, val⟩
    simpa [writeLocs_cons, writeLoc_preserves_pc] using ih (writeLoc s loc val)

theorem writeLocs_preserves_dit {OsExt VmExt : Type} (s : CpuState OsExt VmExt)
    (updates : List (Arm64Loc × Val)) : (writeLocs s updates).dit = s.dit := by
  induction updates generalizing s with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨loc, val⟩
    simpa [writeLocs_cons, writeLoc_preserves_dit] using ih (writeLoc s loc val)

theorem writeLocs_preserves_tpidrEl0 {OsExt VmExt : Type} (s : CpuState OsExt VmExt)
    (updates : List (Arm64Loc × Val)) : (writeLocs s updates).tpidrEl0 = s.tpidrEl0 := by
  induction updates generalizing s with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨loc, val⟩
    simpa [writeLocs_cons, writeLoc_preserves_tpidrEl0] using ih (writeLoc s loc val)

theorem writeLocs_preserves_mem {OsExt VmExt : Type} (s : CpuState OsExt VmExt)
    (updates : List (Arm64Loc × Val)) : (writeLocs s updates).mem = s.mem := by
  induction updates generalizing s with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨loc, val⟩
    simpa [writeLocs_cons, writeLoc_preserves_mem] using ih (writeLoc s loc val)

theorem writeLocs_preserves_status {OsExt VmExt : Type} (s : CpuState OsExt VmExt)
    (updates : List (Arm64Loc × Val)) : (writeLocs s updates).status = s.status := by
  induction updates generalizing s with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨loc, val⟩
    simpa [writeLocs_cons, writeLoc_preserves_status] using ih (writeLoc s loc val)

/-- Reading a GPR `x_n` via `readLoc` agrees with `CpuState.readReg64 (.gpr ...)`. -/
theorem readLoc_x_eq_readReg64 {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (n : Fin 31) :
    readLoc s (.x n) = .int .w64 (s.readReg64 (.gpr (BitVec.ofNat 5 n.val))) := by
  have hne : BitVec.ofNat 5 n.val ≠ 31#5 := by
    intro h
    have hnat := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat] at hnat
    omega
  simp [readLoc, CpuState.readReg64, hne]

/-- Reading `sp` via `readLoc` agrees with `CpuState.readReg64 .sp`. -/
theorem readLoc_sp_eq_readReg64 {OsExt VmExt : Type} (s : CpuState OsExt VmExt) :
    readLoc s .sp = .int .w64 (s.readReg64 .sp) := rfl

/-- Reading a vector register `v_n` via `readLoc` agrees with `CpuState.readVReg128`. -/
theorem readLoc_v_eq_readVReg128 {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (n : Fin 32) :
    readLoc s (.v n) = .v128 (s.readVReg128 (BitVec.ofNat 5 n.val)) := rfl

/-- Reading from `MachineRegs.ofState s` agrees with `readLoc s` for every `Arm64Loc`. -/
theorem readMachineRegs_ofState {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (loc : Arm64Loc) :
    readMachineRegs (AtomSep.MachineRegs.ofState s) loc = readLoc s loc := by
  cases loc with
  | x n =>
    rcases n with ⟨k, hk⟩
    have hmod : (BitVec.ofNat 5 k).toNat = k := by
      simp [BitVec.toNat_ofNat]
      omega
    simp only [readMachineRegs, readLoc, AtomSep.MachineRegs.readGpr, hmod]
    match k, hk with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _
    | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ | 16, _ | 17, _ | 18, _ | 19, _
    | 20, _ | 21, _ | 22, _ | 23, _ | 24, _ | 25, _ | 26, _ | 27, _ | 28, _ | 29, _
    | 30, _ => rfl
    | k + 31, hk => omega
  | sp => rfl
  | v n =>
    simp [readMachineRegs, readLoc, AtomSep.MachineRegs.readVReg128_ofState, CpuState.readVReg128]
  | flagN | flagZ | flagC | flagV => rfl

/-- Static type of `readMachineRegs rb loc` always matches `loc.ty`. -/
theorem readMachineRegs_ty (rb : AtomSep.MachineRegs) (loc : Arm64Loc) :
    (readMachineRegs rb loc).ty = loc.ty := by
  cases loc <;> rfl

end Arm64Loc

end

end ProofLib.Arm64.V4
