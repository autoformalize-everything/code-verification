/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V4.Arm64Abi
public import ProofLib.ABI.V2

/-!
# Shared AAPCS64 `CallConv` Table (`VerifiedLibraries.RustStd.Proofs.CcTable`)

Immutable calling-convention descriptors (`cc{0..8}_{0..4}`, `ccSret{0..8}`, `ccF64_*`,
`ccOutlineAtomic{1..3}`, `ccOutlined72`), `rustStdCallConvTable`, and `@[simp]`
`callConvToCallSig?_*` reductions shared by `v4_mode = "synth"` generated certificates
(`VerifiedLibraries/RustStd/Generated/**`) and `ShallowHelpers` (`Role::Proof`, `0 TCB`).
Kept separate from `ShallowHelpers` so edits to proof helpers never invalidate generated
certificate shards.
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process
open AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.L1 ProofLib.Arm64.V4

public section

/-! ## 1. Standard AAPCS64 GPR Calling Conventions (`cc{0..8}_{0..4}`) -/

@[expose] def cc0_0 : CallConv Arm64Loc := aapcs64CallConv 0 0 0 0 false
@[expose] def cc0_1 : CallConv Arm64Loc := aapcs64CallConv 0 1 0 0 false
@[expose] def cc0_2 : CallConv Arm64Loc := aapcs64CallConv 0 2 0 0 false
@[expose] def cc0_3 : CallConv Arm64Loc := aapcs64CallConv 0 3 0 0 false
@[expose] def cc0_4 : CallConv Arm64Loc := aapcs64CallConv 0 4 0 0 false

@[expose] def cc1_0 : CallConv Arm64Loc := aapcs64CallConv 1 0 0 0 false
@[expose] def cc1_1 : CallConv Arm64Loc := aapcs64CallConv 1 1 0 0 false
@[expose] def cc1_2 : CallConv Arm64Loc := aapcs64CallConv 1 2 0 0 false
@[expose] def cc1_3 : CallConv Arm64Loc := aapcs64CallConv 1 3 0 0 false
@[expose] def cc1_4 : CallConv Arm64Loc := aapcs64CallConv 1 4 0 0 false

@[expose] def cc2_0 : CallConv Arm64Loc := aapcs64CallConv 2 0 0 0 false
@[expose] def cc2_1 : CallConv Arm64Loc := aapcs64CallConv 2 1 0 0 false
@[expose] def cc2_2 : CallConv Arm64Loc := aapcs64CallConv 2 2 0 0 false
@[expose] def cc2_3 : CallConv Arm64Loc := aapcs64CallConv 2 3 0 0 false
@[expose] def cc2_4 : CallConv Arm64Loc := aapcs64CallConv 2 4 0 0 false

@[expose] def cc3_0 : CallConv Arm64Loc := aapcs64CallConv 3 0 0 0 false
@[expose] def cc3_1 : CallConv Arm64Loc := aapcs64CallConv 3 1 0 0 false
@[expose] def cc3_2 : CallConv Arm64Loc := aapcs64CallConv 3 2 0 0 false
@[expose] def cc3_3 : CallConv Arm64Loc := aapcs64CallConv 3 3 0 0 false
@[expose] def cc3_4 : CallConv Arm64Loc := aapcs64CallConv 3 4 0 0 false

@[expose] def cc4_0 : CallConv Arm64Loc := aapcs64CallConv 4 0 0 0 false
@[expose] def cc4_1 : CallConv Arm64Loc := aapcs64CallConv 4 1 0 0 false
@[expose] def cc4_2 : CallConv Arm64Loc := aapcs64CallConv 4 2 0 0 false
@[expose] def cc4_3 : CallConv Arm64Loc := aapcs64CallConv 4 3 0 0 false
@[expose] def cc4_4 : CallConv Arm64Loc := aapcs64CallConv 4 4 0 0 false

@[expose] def cc5_0 : CallConv Arm64Loc := aapcs64CallConv 5 0 0 0 false
@[expose] def cc5_1 : CallConv Arm64Loc := aapcs64CallConv 5 1 0 0 false
@[expose] def cc5_2 : CallConv Arm64Loc := aapcs64CallConv 5 2 0 0 false
@[expose] def cc5_3 : CallConv Arm64Loc := aapcs64CallConv 5 3 0 0 false
@[expose] def cc5_4 : CallConv Arm64Loc := aapcs64CallConv 5 4 0 0 false

@[expose] def cc6_0 : CallConv Arm64Loc := aapcs64CallConv 6 0 0 0 false
@[expose] def cc6_1 : CallConv Arm64Loc := aapcs64CallConv 6 1 0 0 false
@[expose] def cc6_2 : CallConv Arm64Loc := aapcs64CallConv 6 2 0 0 false
@[expose] def cc6_3 : CallConv Arm64Loc := aapcs64CallConv 6 3 0 0 false
@[expose] def cc6_4 : CallConv Arm64Loc := aapcs64CallConv 6 4 0 0 false

@[expose] def cc7_0 : CallConv Arm64Loc := aapcs64CallConv 7 0 0 0 false
@[expose] def cc7_1 : CallConv Arm64Loc := aapcs64CallConv 7 1 0 0 false
@[expose] def cc7_2 : CallConv Arm64Loc := aapcs64CallConv 7 2 0 0 false
@[expose] def cc7_3 : CallConv Arm64Loc := aapcs64CallConv 7 3 0 0 false
@[expose] def cc7_4 : CallConv Arm64Loc := aapcs64CallConv 7 4 0 0 false

@[expose] def cc8_0 : CallConv Arm64Loc := aapcs64CallConv 8 0 0 0 false
@[expose] def cc8_1 : CallConv Arm64Loc := aapcs64CallConv 8 1 0 0 false
@[expose] def cc8_2 : CallConv Arm64Loc := aapcs64CallConv 8 2 0 0 false
@[expose] def cc8_3 : CallConv Arm64Loc := aapcs64CallConv 8 3 0 0 false
@[expose] def cc8_4 : CallConv Arm64Loc := aapcs64CallConv 8 4 0 0 false

/-! ## 2. Indirect Struct-Return (`sret`), Float/SIMD, & Outline-Atomic Conventions -/

@[expose] def ccSret0 : CallConv Arm64Loc := aapcs64Sret 0
@[expose] def ccSret1 : CallConv Arm64Loc := aapcs64Sret 1
@[expose] def ccSret2 : CallConv Arm64Loc := aapcs64Sret 2
@[expose] def ccSret3 : CallConv Arm64Loc := aapcs64Sret 3
@[expose] def ccSret4 : CallConv Arm64Loc := aapcs64Sret 4
@[expose] def ccSret5 : CallConv Arm64Loc := aapcs64Sret 5
@[expose] def ccSret6 : CallConv Arm64Loc := aapcs64Sret 6
@[expose] def ccSret7 : CallConv Arm64Loc := aapcs64Sret 7
@[expose] def ccSret8 : CallConv Arm64Loc := aapcs64Sret 8

/-- `v0 → v0` (unary float/SIMD function). -/
@[expose] def ccF64_1_1 : CallConv Arm64Loc := aapcs64CallConv 0 0 1 1 false
/-- `(v0, v1) → v0` (binary float/SIMD function). -/
@[expose] def ccF64_2_1 : CallConv Arm64Loc := aapcs64CallConv 0 0 2 1 false
/-- `v0 → x0` (float/SIMD argument returning 1 GPR). -/
@[expose] def ccF64_1_gpr1 : CallConv Arm64Loc := aapcs64CallConv 0 1 1 0 false
/-- `x0 → v0` (1 GPR argument returning float/SIMD). -/
@[expose] def ccF64_gpr1_1 : CallConv Arm64Loc := aapcs64CallConv 1 0 0 1 false
/-- `(x0, x1) → v0` (2 GPR arguments returning float/SIMD). -/
@[expose] def ccF64_gpr2_1 : CallConv Arm64Loc := aapcs64CallConv 2 0 0 1 false
/-- `(x0, x1) → (x0, v0)` (2 GPR arguments returning `Result<f64, _>`). -/
@[expose] def ccF64_gpr2_1v1 : CallConv Arm64Loc := aapcs64CallConv 2 1 0 1 false
/-- `(x0, v0) → x0` (1 GPR + 1 float argument returning 1 GPR). -/
@[expose] def ccF64_gpr1v1_1 : CallConv Arm64Loc := aapcs64CallConv 1 1 1 0 false
/-- `(x0, v0) → (x0, x1)` (1 GPR + 1 float argument returning 2 GPRs). -/
@[expose] def ccF64_gpr1v1_2 : CallConv Arm64Loc := aapcs64CallConv 1 2 1 0 false
/-- `(x0, x1, v0) → x0` (2 GPRs + 1 float argument returning 1 GPR). -/
@[expose] def ccF64_gpr2v1_1 : CallConv Arm64Loc := aapcs64CallConv 2 1 1 0 false
/-- `(x0, x1, v0) → (x0, x1)` (2 GPRs + 1 float argument returning 2 GPRs). -/
@[expose] def ccF64_gpr2v1_2 : CallConv Arm64Loc := aapcs64CallConv 2 2 1 0 false
/-- `(x0, x1, x2, v0) → x0` (3 GPRs + 1 float argument returning 1 GPR). -/
@[expose] def ccF64_gpr3v1_1 : CallConv Arm64Loc := aapcs64CallConv 3 1 1 0 false
/-- `(x0, x8, v0) → []` (1 GPR + `sret` + 1 float argument). -/
@[expose] def ccF64_sret1v1 : CallConv Arm64Loc := aapcs64Sret 1 1
/-- `(x0, x1, x8, v0) → []` (2 GPRs + `sret` + 1 float argument). -/
@[expose] def ccF64_sret2v1 : CallConv Arm64Loc := aapcs64Sret 2 1

/-- Exact `CallSig` matching `aapcs64Sret gprArgs vArgs` (`x0.., x8, v0..` → `[]`). -/
@[expose] def aapcs64SretVecCallSig (gprArgs vArgs : Nat) (stackNeed : Nat := 0)
    (flavor : AbiFlavor := .sysv) : CallSig where
  argLocs := RegLoc.gprs gprArgs ++ [.sret] ++ RegLoc.simds vArgs
  retLocs := []
  stackNeed := stackNeed
  flavor := flavor

/-- Outline atomic helper convention for 1-arg helpers (`x0 → x0`, preserves `x1..x29, v0..v31, sp`). -/
@[expose] def ccOutlineAtomic1 : CallConv Arm64Loc := outlineAtomicCallConv 1
/-- Outline atomic helper convention for 2-arg helpers (`x0, x1 → x0`, preserves `x2..x29, v0..v31, sp`). -/
@[expose] def ccOutlineAtomic2 : CallConv Arm64Loc := outlineAtomicCallConv 2
/-- Outline atomic helper convention for 3-arg helpers (`x0, x1, x2 → x0`, preserves `x3..x29, v0..v31, sp`). -/
@[expose] def ccOutlineAtomic3 : CallConv Arm64Loc := outlineAtomicCallConv 3

/-! ## 3. Shared `CallConvId` Constants & `rustStdCallConvTable` -/

/-- Canonical `CallConvId` for `cc{m}_{n}` (`m ∈ 0..8`, `n ∈ 0..4`): `m * 5 + n` (`0..44`). -/
@[expose] def ccId_gpr (m n : Nat) : CallConvId := m * 5 + n
/-- Canonical `CallConvId` for `ccSret{m}` (`m ∈ 0..8`): `50 + m` (`50..58`). -/
@[expose] def ccId_sret (m : Nat) : CallConvId := 50 + m

@[expose] def ccId_f64_1_1 : CallConvId := 60
@[expose] def ccId_f64_2_1 : CallConvId := 61
@[expose] def ccId_f64_1_gpr1 : CallConvId := 62
@[expose] def ccId_f64_gpr1_1 : CallConvId := 63
@[expose] def ccId_f64_gpr2_1 : CallConvId := 64
@[expose] def ccId_f64_gpr2_1v1 : CallConvId := 65
@[expose] def ccId_f64_gpr1v1_1 : CallConvId := 66
@[expose] def ccId_f64_gpr1v1_2 : CallConvId := 67
@[expose] def ccId_f64_gpr2v1_1 : CallConvId := 68
@[expose] def ccId_f64_gpr2v1_2 : CallConvId := 69
@[expose] def ccId_f64_gpr3v1_1 : CallConvId := 70
@[expose] def ccId_f64_sret1v1 : CallConvId := 71
@[expose] def ccId_f64_sret2v1 : CallConvId := 72

@[expose] def ccId_outlineAtomic1 : CallConvId := 80
@[expose] def ccId_outlineAtomic2 : CallConvId := 81
@[expose] def ccId_outlineAtomic3 : CallConvId := 82

/-- Custom calling convention for `OUTLINED_FUNCTION_72` (`adrp + add` panic-location helper). -/
@[expose] def ccOutlined72 : CallConv Arm64Loc :=
  mkArm64CallConv
    [.x 0, .x 1, .x 2, .x 3, .x 5, .x 6, .x 7, .x 8, .x 9, .x 10, .x 11, .x 12, .x 13, .x 14, .x 15, .x 17, .x 18]
    [.x 0, .x 1, .x 2, .x 3, .x 4, .x 5, .x 6, .x 7, .x 8, .x 9, .x 10, .x 11, .x 12, .x 13, .x 14, .x 15, .x 17, .x 18]
    Arm64Loc.aapcs64Preserved

@[expose] def ccId_outlined72 : CallConvId := 100

/-- Shared V4 `CallConvTable` covering all standard `RustStd` GPR, `sret`, float/SIMD, and
    outline-atomic calling conventions. -/
@[expose] def rustStdCallConvTable : CallConvTable Arm64Loc where
  lookup
    | 0  => some cc0_0 | 1  => some cc0_1 | 2  => some cc0_2 | 3  => some cc0_3 | 4  => some cc0_4
    | 5  => some cc1_0 | 6  => some cc1_1 | 7  => some cc1_2 | 8  => some cc1_3 | 9  => some cc1_4
    | 10 => some cc2_0 | 11 => some cc2_1 | 12 => some cc2_2 | 13 => some cc2_3 | 14 => some cc2_4
    | 15 => some cc3_0 | 16 => some cc3_1 | 17 => some cc3_2 | 18 => some cc3_3 | 19 => some cc3_4
    | 20 => some cc4_0 | 21 => some cc4_1 | 22 => some cc4_2 | 23 => some cc4_3 | 24 => some cc4_4
    | 25 => some cc5_0 | 26 => some cc5_1 | 27 => some cc5_2 | 28 => some cc5_3 | 29 => some cc5_4
    | 30 => some cc6_0 | 31 => some cc6_1 | 32 => some cc6_2 | 33 => some cc6_3 | 34 => some cc6_4
    | 35 => some cc7_0 | 36 => some cc7_1 | 37 => some cc7_2 | 38 => some cc7_3 | 39 => some cc7_4
    | 40 => some cc8_0 | 41 => some cc8_1 | 42 => some cc8_2 | 43 => some cc8_3 | 44 => some cc8_4
    | 50 => some ccSret0 | 51 => some ccSret1 | 52 => some ccSret2 | 53 => some ccSret3
    | 54 => some ccSret4 | 55 => some ccSret5 | 56 => some ccSret6 | 57 => some ccSret7
    | 58 => some ccSret8
    | 60 => some ccF64_1_1      | 61 => some ccF64_2_1      | 62 => some ccF64_1_gpr1
    | 63 => some ccF64_gpr1_1   | 64 => some ccF64_gpr2_1   | 65 => some ccF64_gpr2_1v1
    | 66 => some ccF64_gpr1v1_1 | 67 => some ccF64_gpr1v1_2 | 68 => some ccF64_gpr2v1_1
    | 69 => some ccF64_gpr2v1_2 | 70 => some ccF64_gpr3v1_1 | 71 => some ccF64_sret1v1
    | 72 => some ccF64_sret2v1
    | 80 => some ccOutlineAtomic1 | 81 => some ccOutlineAtomic2 | 82 => some ccOutlineAtomic3
    | 100 => some ccOutlined72
    | _  => none

/-! ## 4. `@[simp]` `callConvToCallSig?_*` Reductions -/

@[simp] theorem callConvToCallSig?_cc0_0 (stackNeed : Nat := 0) (flavor : AbiFlavor := .sysv) :
    callConvToCallSig? cc0_0 stackNeed flavor = some (CallSig.c 0 0 stackNeed flavor) := rfl
@[simp] theorem callConvToCallSig?_cc0_1 (stackNeed : Nat := 0) (flavor : AbiFlavor := .sysv) :
    callConvToCallSig? cc0_1 stackNeed flavor = some (CallSig.c 0 1 stackNeed flavor) := rfl
@[simp] theorem callConvToCallSig?_cc0_2 (stackNeed : Nat := 0) (flavor : AbiFlavor := .sysv) :
    callConvToCallSig? cc0_2 stackNeed flavor = some (CallSig.c 0 2 stackNeed flavor) := rfl
@[simp] theorem callConvToCallSig?_cc0_3 (stackNeed : Nat := 0) (flavor : AbiFlavor := .sysv) :
    callConvToCallSig? cc0_3 stackNeed flavor = some (CallSig.c 0 3 stackNeed flavor) := rfl
@[simp] theorem callConvToCallSig?_cc0_4 (stackNeed : Nat := 0) (flavor : AbiFlavor := .sysv) :
    callConvToCallSig? cc0_4 stackNeed flavor = some (CallSig.c 0 4 stackNeed flavor) := rfl

@[simp] theorem callConvToCallSig?_cc1_0 (stackNeed : Nat := 0) (flavor : AbiFlavor := .sysv) :
    callConvToCallSig? cc1_0 stackNeed flavor = some (CallSig.c 1 0 stackNeed flavor) := rfl
@[simp] theorem callConvToCallSig?_cc1_1 (stackNeed : Nat := 0) (flavor : AbiFlavor := .sysv) :
    callConvToCallSig? cc1_1 stackNeed flavor = some (CallSig.c 1 1 stackNeed flavor) := rfl
@[simp] theorem callConvToCallSig?_cc1_2 (stackNeed : Nat := 0) (flavor : AbiFlavor := .sysv) :
    callConvToCallSig? cc1_2 stackNeed flavor = some (CallSig.c 1 2 stackNeed flavor) := rfl
@[simp] theorem callConvToCallSig?_cc1_3 (stackNeed : Nat := 0) (flavor : AbiFlavor := .sysv) :
    callConvToCallSig? cc1_3 stackNeed flavor = some (CallSig.c 1 3 stackNeed flavor) := rfl
@[simp] theorem callConvToCallSig?_cc1_4 (stackNeed : Nat := 0) (flavor : AbiFlavor := .sysv) :
    callConvToCallSig? cc1_4 stackNeed flavor = some (CallSig.c 1 4 stackNeed flavor) := rfl

@[simp] theorem callConvToCallSig?_cc2_0 (stackNeed : Nat := 0) (flavor : AbiFlavor := .sysv) :
    callConvToCallSig? cc2_0 stackNeed flavor = some (CallSig.c 2 0 stackNeed flavor) := rfl
@[simp] theorem callConvToCallSig?_cc2_1 (stackNeed : Nat := 0) (flavor : AbiFlavor := .sysv) :
    callConvToCallSig? cc2_1 stackNeed flavor = some (CallSig.c 2 1 stackNeed flavor) := rfl
@[simp] theorem callConvToCallSig?_cc2_2 (stackNeed : Nat := 0) (flavor : AbiFlavor := .sysv) :
    callConvToCallSig? cc2_2 stackNeed flavor = some (CallSig.c 2 2 stackNeed flavor) := rfl
@[simp] theorem callConvToCallSig?_cc2_3 (stackNeed : Nat := 0) (flavor : AbiFlavor := .sysv) :
    callConvToCallSig? cc2_3 stackNeed flavor = some (CallSig.c 2 3 stackNeed flavor) := rfl
@[simp] theorem callConvToCallSig?_cc2_4 (stackNeed : Nat := 0) (flavor : AbiFlavor := .sysv) :
    callConvToCallSig? cc2_4 stackNeed flavor = some (CallSig.c 2 4 stackNeed flavor) := rfl

@[simp] theorem callConvToCallSig?_cc3_0 (stackNeed : Nat := 0) (flavor : AbiFlavor := .sysv) :
    callConvToCallSig? cc3_0 stackNeed flavor = some (CallSig.c 3 0 stackNeed flavor) := rfl
@[simp] theorem callConvToCallSig?_cc3_1 (stackNeed : Nat := 0) (flavor : AbiFlavor := .sysv) :
    callConvToCallSig? cc3_1 stackNeed flavor = some (CallSig.c 3 1 stackNeed flavor) := rfl
@[simp] theorem callConvToCallSig?_cc3_2 (stackNeed : Nat := 0) (flavor : AbiFlavor := .sysv) :
    callConvToCallSig? cc3_2 stackNeed flavor = some (CallSig.c 3 2 stackNeed flavor) := rfl
@[simp] theorem callConvToCallSig?_cc3_3 (stackNeed : Nat := 0) (flavor : AbiFlavor := .sysv) :
    callConvToCallSig? cc3_3 stackNeed flavor = some (CallSig.c 3 3 stackNeed flavor) := rfl
@[simp] theorem callConvToCallSig?_cc3_4 (stackNeed : Nat := 0) (flavor : AbiFlavor := .sysv) :
    callConvToCallSig? cc3_4 stackNeed flavor = some (CallSig.c 3 4 stackNeed flavor) := rfl

@[simp] theorem callConvToCallSig?_cc4_0 (stackNeed : Nat := 0) (flavor : AbiFlavor := .sysv) :
    callConvToCallSig? cc4_0 stackNeed flavor = some (CallSig.c 4 0 stackNeed flavor) := rfl
@[simp] theorem callConvToCallSig?_cc4_1 (stackNeed : Nat := 0) (flavor : AbiFlavor := .sysv) :
    callConvToCallSig? cc4_1 stackNeed flavor = some (CallSig.c 4 1 stackNeed flavor) := rfl
@[simp] theorem callConvToCallSig?_cc4_2 (stackNeed : Nat := 0) (flavor : AbiFlavor := .sysv) :
    callConvToCallSig? cc4_2 stackNeed flavor = some (CallSig.c 4 2 stackNeed flavor) := rfl
@[simp] theorem callConvToCallSig?_cc4_3 (stackNeed : Nat := 0) (flavor : AbiFlavor := .sysv) :
    callConvToCallSig? cc4_3 stackNeed flavor = some (CallSig.c 4 3 stackNeed flavor) := rfl
@[simp] theorem callConvToCallSig?_cc4_4 (stackNeed : Nat := 0) (flavor : AbiFlavor := .sysv) :
    callConvToCallSig? cc4_4 stackNeed flavor = some (CallSig.c 4 4 stackNeed flavor) := rfl

@[simp] theorem callConvToCallSig?_cc5_0 (stackNeed : Nat := 0) (flavor : AbiFlavor := .sysv) :
    callConvToCallSig? cc5_0 stackNeed flavor = some (CallSig.c 5 0 stackNeed flavor) := rfl
@[simp] theorem callConvToCallSig?_cc5_1 (stackNeed : Nat := 0) (flavor : AbiFlavor := .sysv) :
    callConvToCallSig? cc5_1 stackNeed flavor = some (CallSig.c 5 1 stackNeed flavor) := rfl
@[simp] theorem callConvToCallSig?_cc5_2 (stackNeed : Nat := 0) (flavor : AbiFlavor := .sysv) :
    callConvToCallSig? cc5_2 stackNeed flavor = some (CallSig.c 5 2 stackNeed flavor) := rfl
@[simp] theorem callConvToCallSig?_cc5_3 (stackNeed : Nat := 0) (flavor : AbiFlavor := .sysv) :
    callConvToCallSig? cc5_3 stackNeed flavor = some (CallSig.c 5 3 stackNeed flavor) := rfl
@[simp] theorem callConvToCallSig?_cc5_4 (stackNeed : Nat := 0) (flavor : AbiFlavor := .sysv) :
    callConvToCallSig? cc5_4 stackNeed flavor = some (CallSig.c 5 4 stackNeed flavor) := rfl

@[simp] theorem callConvToCallSig?_cc6_0 (stackNeed : Nat := 0) (flavor : AbiFlavor := .sysv) :
    callConvToCallSig? cc6_0 stackNeed flavor = some (CallSig.c 6 0 stackNeed flavor) := rfl
@[simp] theorem callConvToCallSig?_cc6_1 (stackNeed : Nat := 0) (flavor : AbiFlavor := .sysv) :
    callConvToCallSig? cc6_1 stackNeed flavor = some (CallSig.c 6 1 stackNeed flavor) := rfl
@[simp] theorem callConvToCallSig?_cc6_2 (stackNeed : Nat := 0) (flavor : AbiFlavor := .sysv) :
    callConvToCallSig? cc6_2 stackNeed flavor = some (CallSig.c 6 2 stackNeed flavor) := rfl
@[simp] theorem callConvToCallSig?_cc6_3 (stackNeed : Nat := 0) (flavor : AbiFlavor := .sysv) :
    callConvToCallSig? cc6_3 stackNeed flavor = some (CallSig.c 6 3 stackNeed flavor) := rfl
@[simp] theorem callConvToCallSig?_cc6_4 (stackNeed : Nat := 0) (flavor : AbiFlavor := .sysv) :
    callConvToCallSig? cc6_4 stackNeed flavor = some (CallSig.c 6 4 stackNeed flavor) := rfl

@[simp] theorem callConvToCallSig?_cc7_0 (stackNeed : Nat := 0) (flavor : AbiFlavor := .sysv) :
    callConvToCallSig? cc7_0 stackNeed flavor = some (CallSig.c 7 0 stackNeed flavor) := rfl
@[simp] theorem callConvToCallSig?_cc7_1 (stackNeed : Nat := 0) (flavor : AbiFlavor := .sysv) :
    callConvToCallSig? cc7_1 stackNeed flavor = some (CallSig.c 7 1 stackNeed flavor) := rfl
@[simp] theorem callConvToCallSig?_cc7_2 (stackNeed : Nat := 0) (flavor : AbiFlavor := .sysv) :
    callConvToCallSig? cc7_2 stackNeed flavor = some (CallSig.c 7 2 stackNeed flavor) := rfl
@[simp] theorem callConvToCallSig?_cc7_3 (stackNeed : Nat := 0) (flavor : AbiFlavor := .sysv) :
    callConvToCallSig? cc7_3 stackNeed flavor = some (CallSig.c 7 3 stackNeed flavor) := rfl
@[simp] theorem callConvToCallSig?_cc7_4 (stackNeed : Nat := 0) (flavor : AbiFlavor := .sysv) :
    callConvToCallSig? cc7_4 stackNeed flavor = some (CallSig.c 7 4 stackNeed flavor) := rfl

@[simp] theorem callConvToCallSig?_cc8_0 (stackNeed : Nat := 0) (flavor : AbiFlavor := .sysv) :
    callConvToCallSig? cc8_0 stackNeed flavor = some (CallSig.c 8 0 stackNeed flavor) := rfl
@[simp] theorem callConvToCallSig?_cc8_1 (stackNeed : Nat := 0) (flavor : AbiFlavor := .sysv) :
    callConvToCallSig? cc8_1 stackNeed flavor = some (CallSig.c 8 1 stackNeed flavor) := rfl
@[simp] theorem callConvToCallSig?_cc8_2 (stackNeed : Nat := 0) (flavor : AbiFlavor := .sysv) :
    callConvToCallSig? cc8_2 stackNeed flavor = some (CallSig.c 8 2 stackNeed flavor) := rfl
@[simp] theorem callConvToCallSig?_cc8_3 (stackNeed : Nat := 0) (flavor : AbiFlavor := .sysv) :
    callConvToCallSig? cc8_3 stackNeed flavor = some (CallSig.c 8 3 stackNeed flavor) := rfl
@[simp] theorem callConvToCallSig?_cc8_4 (stackNeed : Nat := 0) (flavor : AbiFlavor := .sysv) :
    callConvToCallSig? cc8_4 stackNeed flavor = some (CallSig.c 8 4 stackNeed flavor) := rfl

@[simp] theorem callConvToCallSig?_ccSret0 (stackNeed : Nat := 0) (flavor : AbiFlavor := .sysv) :
    callConvToCallSig? ccSret0 stackNeed flavor = some (aapcs64SretCallSig 0 stackNeed flavor) := rfl
@[simp] theorem callConvToCallSig?_ccSret1 (stackNeed : Nat := 0) (flavor : AbiFlavor := .sysv) :
    callConvToCallSig? ccSret1 stackNeed flavor = some (aapcs64SretCallSig 1 stackNeed flavor) := rfl
@[simp] theorem callConvToCallSig?_ccSret2 (stackNeed : Nat := 0) (flavor : AbiFlavor := .sysv) :
    callConvToCallSig? ccSret2 stackNeed flavor = some (aapcs64SretCallSig 2 stackNeed flavor) := rfl
@[simp] theorem callConvToCallSig?_ccSret3 (stackNeed : Nat := 0) (flavor : AbiFlavor := .sysv) :
    callConvToCallSig? ccSret3 stackNeed flavor = some (aapcs64SretCallSig 3 stackNeed flavor) := rfl
@[simp] theorem callConvToCallSig?_ccSret4 (stackNeed : Nat := 0) (flavor : AbiFlavor := .sysv) :
    callConvToCallSig? ccSret4 stackNeed flavor = some (aapcs64SretCallSig 4 stackNeed flavor) := rfl
@[simp] theorem callConvToCallSig?_ccSret5 (stackNeed : Nat := 0) (flavor : AbiFlavor := .sysv) :
    callConvToCallSig? ccSret5 stackNeed flavor = some (aapcs64SretCallSig 5 stackNeed flavor) := rfl
@[simp] theorem callConvToCallSig?_ccSret6 (stackNeed : Nat := 0) (flavor : AbiFlavor := .sysv) :
    callConvToCallSig? ccSret6 stackNeed flavor = some (aapcs64SretCallSig 6 stackNeed flavor) := rfl
@[simp] theorem callConvToCallSig?_ccSret7 (stackNeed : Nat := 0) (flavor : AbiFlavor := .sysv) :
    callConvToCallSig? ccSret7 stackNeed flavor = some (aapcs64SretCallSig 7 stackNeed flavor) := rfl
@[simp] theorem callConvToCallSig?_ccSret8 (stackNeed : Nat := 0) (flavor : AbiFlavor := .sysv) :
    callConvToCallSig? ccSret8 stackNeed flavor = some (aapcs64SretCallSig 8 stackNeed flavor) := rfl

@[simp] theorem callConvToCallSig?_ccF64_1_1 (stackNeed : Nat := 0) (flavor : AbiFlavor := .sysv) :
    callConvToCallSig? ccF64_1_1 stackNeed flavor = some (CallSig.mixed 0 1 0 1 stackNeed flavor) := rfl
@[simp] theorem callConvToCallSig?_ccF64_2_1 (stackNeed : Nat := 0) (flavor : AbiFlavor := .sysv) :
    callConvToCallSig? ccF64_2_1 stackNeed flavor = some (CallSig.mixed 0 2 0 1 stackNeed flavor) := rfl
@[simp] theorem callConvToCallSig?_ccF64_1_gpr1 (stackNeed : Nat := 0) (flavor : AbiFlavor := .sysv) :
    callConvToCallSig? ccF64_1_gpr1 stackNeed flavor = some (CallSig.mixed 0 1 1 0 stackNeed flavor) := rfl
@[simp] theorem callConvToCallSig?_ccF64_gpr1_1 (stackNeed : Nat := 0) (flavor : AbiFlavor := .sysv) :
    callConvToCallSig? ccF64_gpr1_1 stackNeed flavor = some (CallSig.mixed 1 0 0 1 stackNeed flavor) := rfl
@[simp] theorem callConvToCallSig?_ccF64_gpr2_1 (stackNeed : Nat := 0) (flavor : AbiFlavor := .sysv) :
    callConvToCallSig? ccF64_gpr2_1 stackNeed flavor = some (CallSig.mixed 2 0 0 1 stackNeed flavor) := rfl
@[simp] theorem callConvToCallSig?_ccF64_gpr2_1v1 (stackNeed : Nat := 0) (flavor : AbiFlavor := .sysv) :
    callConvToCallSig? ccF64_gpr2_1v1 stackNeed flavor = some (CallSig.mixed 2 0 1 1 stackNeed flavor) := rfl
@[simp] theorem callConvToCallSig?_ccF64_gpr1v1_1 (stackNeed : Nat := 0) (flavor : AbiFlavor := .sysv) :
    callConvToCallSig? ccF64_gpr1v1_1 stackNeed flavor = some (CallSig.mixed 1 1 1 0 stackNeed flavor) := rfl
@[simp] theorem callConvToCallSig?_ccF64_gpr1v1_2 (stackNeed : Nat := 0) (flavor : AbiFlavor := .sysv) :
    callConvToCallSig? ccF64_gpr1v1_2 stackNeed flavor = some (CallSig.mixed 1 1 2 0 stackNeed flavor) := rfl
@[simp] theorem callConvToCallSig?_ccF64_gpr2v1_1 (stackNeed : Nat := 0) (flavor : AbiFlavor := .sysv) :
    callConvToCallSig? ccF64_gpr2v1_1 stackNeed flavor = some (CallSig.mixed 2 1 1 0 stackNeed flavor) := rfl
@[simp] theorem callConvToCallSig?_ccF64_gpr2v1_2 (stackNeed : Nat := 0) (flavor : AbiFlavor := .sysv) :
    callConvToCallSig? ccF64_gpr2v1_2 stackNeed flavor = some (CallSig.mixed 2 1 2 0 stackNeed flavor) := rfl
@[simp] theorem callConvToCallSig?_ccF64_gpr3v1_1 (stackNeed : Nat := 0) (flavor : AbiFlavor := .sysv) :
    callConvToCallSig? ccF64_gpr3v1_1 stackNeed flavor = some (CallSig.mixed 3 1 1 0 stackNeed flavor) := rfl
@[simp] theorem callConvToCallSig?_ccF64_sret1v1 (stackNeed : Nat := 0) (flavor : AbiFlavor := .sysv) :
    callConvToCallSig? ccF64_sret1v1 stackNeed flavor = some (aapcs64SretVecCallSig 1 1 stackNeed flavor) := rfl
@[simp] theorem callConvToCallSig?_ccF64_sret2v1 (stackNeed : Nat := 0) (flavor : AbiFlavor := .sysv) :
    callConvToCallSig? ccF64_sret2v1 stackNeed flavor = some (aapcs64SretVecCallSig 2 1 stackNeed flavor) := rfl

@[simp] theorem callConvToCallSig?_ccOutlineAtomic1 (stackNeed : Nat := 0) (flavor : AbiFlavor := .sysv) :
    callConvToCallSig? ccOutlineAtomic1 stackNeed flavor = some (CallSig.c 1 1 stackNeed flavor) := rfl
@[simp] theorem callConvToCallSig?_ccOutlineAtomic2 (stackNeed : Nat := 0) (flavor : AbiFlavor := .sysv) :
    callConvToCallSig? ccOutlineAtomic2 stackNeed flavor = some (CallSig.c 2 1 stackNeed flavor) := rfl
@[simp] theorem callConvToCallSig?_ccOutlineAtomic3 (stackNeed : Nat := 0) (flavor : AbiFlavor := .sysv) :
    callConvToCallSig? ccOutlineAtomic3 stackNeed flavor = some (CallSig.c 3 1 stackNeed flavor) := rfl

end -- public section

end VerifiedLibraries.RustStd
