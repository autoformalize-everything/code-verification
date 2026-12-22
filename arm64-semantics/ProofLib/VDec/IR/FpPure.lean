/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64.Trusted.ISA.Eval
public import ProofLib.VDec.IR.Syntax
public meta import Lean.Elab.Tactic

/-!
# Scalar Floating-Point Pure Operators (`VDec.IR.FpPure`)

These total bitvector evaluators call the trusted Arm64 floating-point definitions directly.
V2 accepts only single and double precision. In particular, the trusted decoder accepts
`fpDataProc2` with `ftype = 3`, but the evaluator raises an exception for it.
-/

public section

set_option autoImplicit false

namespace VDec.IR

open Arm64

/-- Modeled single/double-precision forms of `fpDataProc1`. -/
@[expose] def validFpDataProc1 (ftype : BitVec 2) (opcode : BitVec 6) : Bool :=
  if ftype == 0b00#2 then
    opcode == 0b000000#6 || opcode == 0b000001#6 || opcode == 0b000010#6 ||
      opcode == 0b000011#6 || opcode == 0b000101#6 || opcode == 0b001000#6 ||
      opcode == 0b001001#6 || opcode == 0b001010#6 || opcode == 0b001011#6 ||
      opcode == 0b001100#6 || opcode == 0b001110#6 || opcode == 0b001111#6
  else if ftype == 0b01#2 then
    opcode == 0b000000#6 || opcode == 0b000001#6 || opcode == 0b000010#6 ||
      opcode == 0b000011#6 || opcode == 0b000100#6 || opcode == 0b001000#6 ||
      opcode == 0b001001#6 || opcode == 0b001010#6 || opcode == 0b001011#6 ||
      opcode == 0b001100#6 || opcode == 0b001110#6 || opcode == 0b001111#6
  else false

/-- Value semantics of a valid single/double-precision `fpDataProc1` form. -/
@[expose] def evalFpDataProc1Val (ftype : BitVec 2) (opcode : BitVec 6)
    (vn : BitVec 128) : BitVec 128 :=
  if ftype == 0b00#2 && opcode == 0b000101#6 then
    (evalFpCvt32To64 (vn.truncate 32)).zeroExtend 128
  else if ftype == 0b01#2 && opcode == 0b000100#6 then
    (evalFpCvt64To32 (vn.truncate 64)).zeroExtend 128
  else if opcode == 0b000000#6 then
    if ftype == 0b00#2 then (vn.truncate 32).zeroExtend 128
    else (vn.truncate 64).zeroExtend 128
  else if ftype == 0b00#2 then
    (evalFp1Op32 opcode (vn.truncate 32)).zeroExtend 128
  else
    (evalFp1Op64 opcode (vn.truncate 64)).zeroExtend 128

/-- FPSR flags accumulated by a valid `fpDataProc1` form. -/
@[expose] def evalFpDataProc1Flags (ftype : BitVec 2) (opcode : BitVec 6)
    (vn : BitVec 128) : BitVec 32 :=
  if ftype == 0b00#2 && opcode == 0b000101#6 then
    evalFpCvt32To64Flags (vn.truncate 32)
  else if ftype == 0b01#2 && opcode == 0b000100#6 then
    evalFpCvt64To32Flags (vn.truncate 64)
  else if opcode == 0b000000#6 || opcode == 0b000001#6 || opcode == 0b000010#6 then
    0#32
  else if ftype == 0b00#2 then
    evalFp1OpFlags32 opcode (vn.truncate 32)
  else
    evalFp1OpFlags64 opcode (vn.truncate 64)

/-- Modeled single/double-precision forms of `fpDataProc2`. -/
@[expose] def validFpDataProc2 (ftype : BitVec 2) (opcode : BitVec 4) : Bool :=
  (ftype == 0b00#2 || ftype == 0b01#2) && opcode <= 0b1000#4

/-- Value semantics of a valid single/double-precision `fpDataProc2` form. -/
@[expose] def evalFpDataProc2Val (ftype : BitVec 2) (opcode : BitVec 4)
    (vn vm : BitVec 128) : BitVec 128 :=
  if ftype == 0b00#2 then
    (evalFp2Op32 opcode (vn.truncate 32) (vm.truncate 32)).zeroExtend 128
  else
    (evalFp2Op64 opcode (vn.truncate 64) (vm.truncate 64)).zeroExtend 128

/-- FPSR flags accumulated by a valid `fpDataProc2` form. -/
@[expose] def evalFpDataProc2Flags (ftype : BitVec 2) (opcode : BitVec 4)
    (vn vm : BitVec 128) : BitVec 32 :=
  if ftype == 0b00#2 then
    evalFp2OpFlags32 opcode (vn.truncate 32) (vm.truncate 32)
  else
    evalFp2OpFlags64 opcode (vn.truncate 64) (vm.truncate 64)

/-- Value semantics of scalar `SCVTF`/`UCVTF` from a 32- or 64-bit integer. -/
@[expose] def evalIntToFpVal (src64 dst64 unsigned : Bool) (fbits : Nat) (x : BitVec 64) : BitVec 128 :=
  if dst64 then
    (if src64 then evalFixedToFp64_64 unsigned fbits x
      else evalFixedToFp64_32 unsigned fbits (x.truncate 32)).zeroExtend 128
  else
    (if src64 then evalFixedToFp32_64 unsigned fbits x
      else evalFixedToFp32_32 unsigned fbits (x.truncate 32)).zeroExtend 128

/-- FPSR flags accumulated by scalar `SCVTF`/`UCVTF`. -/
@[expose] def evalIntToFpFlags (src64 dst64 unsigned : Bool) (fbits : Nat) (x : BitVec 64) : BitVec 32 :=
  if dst64 then
    if src64 then evalFixedToFpFlags64_64 unsigned fbits x
    else evalFixedToFpFlags64_32 unsigned fbits (x.truncate 32)
  else
    if src64 then evalFixedToFpFlags32_64 unsigned fbits x
    else evalFixedToFpFlags32_32 unsigned fbits (x.truncate 32)

/-- The indexed multiply ignores the old destination, so no accumulator is needed. -/
@[expose] def evalFmulElem (is64 : Bool) (index : BitVec 3) (vn vm : BitVec 128) :
    BitVec 128 × BitVec 32 :=
  evalSimdElemFp true true .fmul (if is64 then .d else .s) index 0#128 vn vm

instance arm64FpSemantics : FpSemantics where
  intToFp := evalIntToFpVal
  fmulElem := fun is64 index vn vm => (evalFmulElem is64 index vn vm).1
  fpDataProc1 := evalFpDataProc1Val
  fpDataProc2 := evalFpDataProc2Val

open _root_.Lean _root_.Lean.Meta _root_.Lean.Elab.Tactic in
/-- Evaluate a LowIR pure operation with Arm64 semantics. Keep the four-argument
    interface used by proofs and tactics that construct applications directly. -/
@[expose, reducible] def evalPureOp :
    (symAddr : SymId → BitVec 64) → (allocaBase : AllocaId → BitVec 64) →
    PureOp → List Val → Val := by
  -- Expose the shared matcher directly so unfolding just evalPureOp still selects a case.
  run_tac
    let evaluator := mkApp (mkConst ``evalPureOpWith) (mkConst ``arm64FpSemantics)
    let some body ← delta? evaluator (· == ``evalPureOpWith)
      | throwError "expected evalPureOpWith to have an unfoldable body"
    (← getMainGoal).assign body

end VDec.IR

end
