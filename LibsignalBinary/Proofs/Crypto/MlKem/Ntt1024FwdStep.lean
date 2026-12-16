/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Crypto.MlKem.SimdStep -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Simd -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024SimdExt -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdMem -- proof-setup: allow-public-import
public meta import Lean
public meta import ProofLib
public meta import LibsignalBinary.Proofs.Crypto.MlKem.SimdEval -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.SimdStep -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Simd -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024SimdExt -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Step -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdMem -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdMemStep -- proof-setup: allow-public-import

/-!
# Fast Sub-Atom AdvSIMD Stepper (`Ntt1024FwdStep`)

`MetaM` tactic `sym_ntt_seg` stepping pure AdvSIMD instructions in `O(1)` via `step_seg_pure`
with `OfNat`/`BitVec.ofNat` literal recognition (`evalNatOpt?`) and automatic `(CodeAtomLoaded,
regsOwn)` head realignment after fallback memory/GP steps (`LibsignalBinary`).
-/

set_option autoImplicit false

public meta section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdStep

open Lean Meta Elab Tactic
open Arm64
open AtomSep (SepProp sepConj Reaches regsOwn MachineRegs SimdRegs)
open AtomSep.ObjLink (CodeAtomLoaded)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (lane16 lane32 lane64 dup8x16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps (
  simdAdd8h simdSub8h simdMul8h simdMla8h simdSqdmulh8h simdSqdmulh4s
  simdSshr8h simdUshr8h simdSshl8h simdUshl8h
  simdCmhs8h simdCmeqZero8h simdCmltZero8h simdTbl16b simdExt16b
  simdTrn1_8h simdTrn2_8h simdTrn1_4s simdTrn2_4s
  simdUzp1_8h simdUzp2_8h simdZip1_8h simdZip2_8h
  simdSmull4s simdSmlal4s
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.Common (simdAddv8h)
open LibsignalBinary.Proofs.Crypto.MlKem.SimdEval (
  simdAdd2d simdShl2d simdUsra2d simdXtn4h simdShrn4h16
)
open LibsignalBinary.Proofs.Crypto.MlKem.SimdStep (stepSingleMlkemInstr)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (
  subAtom step_seg_pure
  simdAdd4s simdShl4s simdUshr4s simdRev64_4s simdUzp1_4s simdZip1_2d simdZip2_2d
  dup4x32 dup2x64 simdIns16 simdIns32 simdIns64 simdTbl2_16b
  simdAddhn4h simdAddhn2_8h simdUmlal4s simdBsl16b simdBit16b simdFneg2d sqdmulhSatFlags
  evalPure_simdAdd8h evalPure_simdSub8h evalPure_simdAdd4s evalPure_simdAdd2d
  evalPure_simdMul8h evalPure_simdMla8h evalPure_simdSqdmulh8h evalPure_simdSqdmulh4s
  evalPure_simdAnd16b evalPure_simdBic16b evalPure_simdMov16b evalPure_simdOrr16b
  evalPure_simdEor16b evalPure_simdBsl16b evalPure_simdBit16b
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Simd (
  evalPure_simdUshl8h evalPure_simdSshl8h
  evalPure_simdSshr8h_1 evalPure_simdSshr8h_11 evalPure_simdUshr8h
  evalPure_simdShl4s evalPure_simdUshr4s evalPure_simdShl2d evalPure_simdUsra2d
  evalPure_simdCmhs8h evalPure_simdCmeqZero8h evalPure_simdCmltZero8h
  evalPure_simdFneg2d evalPure_simdRev64_4s
  evalPure_simdXtn4h evalPure_simdShrn4h_16 evalPure_simdAddv8h
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Step (
  extractBoolLit? mkRbVHelper mkRbGHelper readZr64Helper
  evalImmModFast? latchSegRegsAndFpsr
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024SimdExt (
  evalPure_simdExt16b_8 evalPure_simdTbl16b evalPure_simdTbl2_16b
  evalPure_simdTrn1_8h evalPure_simdTrn2_8h evalPure_simdTrn1_4s evalPure_simdTrn2_4s
  evalPure_simdUzp1_8h evalPure_simdUzp2_8h evalPure_simdUzp1_4s
  evalPure_simdZip1_8h evalPure_simdZip2_8h evalPure_simdZip1_2d evalPure_simdZip2_2d
  evalPure_simdSmull4s evalPure_simdSmlal4s evalPure_simdUmlal4s
  evalPure_simdAddhn4h evalPure_simdAddhn2_8h
  evalPure_dup8h evalPure_dup4s evalPure_dup2d_d0 evalPure_dup2d_d1 evalPure_dupScalar_d1
  evalPure_ins_h evalPure_ins_d1_d0 evalPure_ins_d1_d1 evalPure_ins_s1_s1 evalPure_ins_s3_s3
  evalPure_umov_w_h evalPure_umov_x_d1
  evalPure_fmov_s_w evalPure_fmov_w_s evalPure_fmov_x_d
)

def evalNatOpt? (e : Expr) : Option Nat :=
  let c := e.cleanupAnnotations
  match c.rawNatLit? with
  | some n => some n
  | none => c.nat?

def evalGroundBv? (e : Expr) : Option (Nat × Nat) :=
  let c := e.cleanupAnnotations
  if c.isAppOfArity ``BitVec.ofNat 2 then
    match evalNatOpt? (c.getArg! 0), evalNatOpt? (c.getArg! 1) with
    | some w, some v => some (w, v % (2 ^ w))
    | _, _ => none
  else if c.isAppOfArity ``OfNat.ofNat 3 then
    let ty := (c.getArg! 0).cleanupAnnotations
    if ty.isAppOfArity ``BitVec 1 then
      match evalNatOpt? (ty.getArg! 0), evalNatOpt? (c.getArg! 1) with
      | some w, some v => some (w, v % (2 ^ w))
      | _, _ => none
    else none
  else if c.isAppOfArity ``BitVec.ofFin 2 then
    let finE := (c.getArg! 1).cleanupAnnotations
    if finE.isAppOfArity ``Fin.mk 3 then
      match evalNatOpt? (c.getArg! 0), evalNatOpt? (finE.getArg! 1) with
      | some w, some v => some (w, v % (2 ^ w))
      | _, _ => none
    else none
  else none

def extractVRegIdx? (e : Expr) : Option Nat := do
  let (_, idx) ← evalGroundBv? e
  guard (idx < 32)
  return idx

def extractPcOff? (pc : Expr) : MetaM (Option Nat) := do
  let pcC := pc.cleanupAnnotations
  if pcC.isAppOfArity ``HAdd.hAdd 6 then
    if let some (64, off) := evalGroundBv? (pcC.getArg! 5) then
      return some off
  if pcC.isAppOfArity ``AtomSep.ObjLink.LinkPlacement.atomAddr 2 then
    return some 0
  if let some (_, _, off, _) ← AtomSep.SymExecImpl.parseAtomPc? pc then
    return some off
  return none

def evalThreeSameFast? (pcCanon ic rbExpr : Expr) (f34 sv32 : Array Expr) :
    MetaM (Option (Expr × Expr)) := do
  let some true := extractBoolLit? (ic.getArg! 0) | return none
  let some u := extractBoolLit? (ic.getArg! 1) | return none
  let some (2, sz) := evalGroundBv? (ic.getArg! 2) | return none
  let rm := ic.getArg! 3
  let rn := ic.getArg! 5
  let rd := ic.getArg! 6
  let some rmIdx := extractVRegIdx? rm | return none
  let some (5, opc) := evalGroundBv? (ic.getArg! 4) | return none
  let some rnIdx := extractVRegIdx? rn | return none
  let some rdIdx := extractVRegIdx? rd | return none
  let vn := sv32[rnIdx]!; let vm := sv32[rmIdx]!; let vd := sv32[rdIdx]!
  let mkRbV := mkRbVHelper f34 sv32
  let bin? : Option (Name × Name) :=
    if !u && sz == 1 && opc == 16 then some (``simdAdd8h, ``evalPure_simdAdd8h)
    else if u && sz == 1 && opc == 16 then some (``simdSub8h, ``evalPure_simdSub8h)
    else if !u && sz == 2 && opc == 16 then some (``simdAdd4s, ``evalPure_simdAdd4s)
    else if !u && sz == 3 && opc == 16 then some (``simdAdd2d, ``evalPure_simdAdd2d)
    else if !u && sz == 1 && opc == 19 then some (``simdMul8h, ``evalPure_simdMul8h)
    else if u && sz == 1 && opc == 8 then some (``simdUshl8h, ``evalPure_simdUshl8h)
    else if !u && sz == 1 && opc == 8 then some (``simdSshl8h, ``evalPure_simdSshl8h)
    else if u && sz == 1 && opc == 7 then some (``simdCmhs8h, ``evalPure_simdCmhs8h)
    else none
  if let some (opNm, thmNm) := bin? then
    return some (mkRbV rdIdx (mkApp2 (mkConst opNm) vn vm),
      mkAppN (mkConst thmNm) #[pcCanon, rm, rn, rd, rbExpr])
  else if !u && sz == 1 && opc == 18 then
    return some (mkRbV rdIdx (mkApp3 (mkConst ``simdMla8h) vd vn vm),
      mkAppN (mkConst ``evalPure_simdMla8h) #[pcCanon, rm, rn, rd, rbExpr])
  else if !u && (sz == 1 || sz == 2) && opc == 22 then
    let (opNm, szBv, thmNm) := if sz == 1
      then (``simdSqdmulh8h, 1#2, ``evalPure_simdSqdmulh8h)
      else (``simdSqdmulh4s, 2#2, ``evalPure_simdSqdmulh4s)
    let newFpsr ← mkAppM ``HOr.hOr #[f34[33]!, mkApp3 (mkConst ``sqdmulhSatFlags) (toExpr szBv) vn vm]
    let rb' := AtomSep.SymExecImpl.mkMachineRegsMk (f34.set! 33 newFpsr)
      (AtomSep.SymExecImpl.mkSimdRegsMk (sv32.set! rdIdx (mkApp2 (mkConst opNm) vn vm)))
    return some (rb', mkAppN (mkConst thmNm) #[pcCanon, rm, rn, rd, rbExpr])
  else if !u && sz == 0 && opc == 3 then
    return some (mkRbV rdIdx (← mkAppM ``HAnd.hAnd #[vn, vm]),
      mkAppN (mkConst ``evalPure_simdAnd16b) #[pcCanon, rm, rn, rd, rbExpr])
  else if !u && sz == 1 && opc == 3 then
    return some (mkRbV rdIdx (← mkAppM ``HAnd.hAnd #[vn, ← mkAppM ``Complement.complement #[vm]]),
      mkAppN (mkConst ``evalPure_simdBic16b) #[pcCanon, rm, rn, rd, rbExpr])
  else if !u && sz == 2 && opc == 3 then
    if rnIdx == rmIdx then
      return some (mkRbV rdIdx vn, mkAppN (mkConst ``evalPure_simdMov16b) #[pcCanon, rn, rd, rbExpr])
    else
      return some (mkRbV rdIdx (← mkAppM ``HOr.hOr #[vn, vm]),
        mkAppN (mkConst ``evalPure_simdOrr16b) #[pcCanon, rm, rn, rd, rbExpr])
  else if u && sz == 0 && opc == 3 then
    return some (mkRbV rdIdx (← mkAppM ``HXor.hXor #[vn, vm]),
      mkAppN (mkConst ``evalPure_simdEor16b) #[pcCanon, rm, rn, rd, rbExpr])
  else if u && sz == 1 && opc == 3 then
    return some (mkRbV rdIdx (mkApp3 (mkConst ``simdBsl16b) vd vn vm),
      mkAppN (mkConst ``evalPure_simdBsl16b) #[pcCanon, rm, rn, rd, rbExpr])
  else if u && sz == 2 && opc == 3 then
    return some (mkRbV rdIdx (mkApp3 (mkConst ``simdBit16b) vd vn vm),
      mkAppN (mkConst ``evalPure_simdBit16b) #[pcCanon, rm, rn, rd, rbExpr])
  else return none

def evalImmShiftFast? (pcCanon ic rbExpr : Expr) (f34 sv32 : Array Expr) :
    MetaM (Option (Expr × Expr)) := do
  let some q := extractBoolLit? (ic.getArg! 0) | return none
  let opE := ic.getArg! 1
  let immhE := ic.getArg! 2
  let immbE := ic.getArg! 3
  let opcE := ic.getArg! 4
  let rn := ic.getArg! 5
  let rd := ic.getArg! 6
  let some op := extractBoolLit? opE | return none
  let some (4, immh) := evalGroundBv? immhE | return none
  let some (3, immb) := evalGroundBv? immbE | return none
  let some (5, opc) := evalGroundBv? opcE | return none
  let some rnIdx := extractVRegIdx? rn | return none
  let some rdIdx := extractVRegIdx? rd | return none
  let vn := sv32[rnIdx]!; let vd := sv32[rdIdx]!; let mkRbV := mkRbVHelper f34 sv32
  if !q then
    if !op && immh == 2 && immb == 0 && opc == 16 then
      return some (mkRbV rdIdx (mkApp (mkConst ``simdShrn4h16) vn),
        mkAppN (mkConst ``evalPure_simdShrn4h_16) #[pcCanon, rn, rd, rbExpr])
    else return none
  else if immh == 0 then
    evalImmModFast? pcCanon opE immbE rn rd rbExpr op immb opc rnIdx rdIdx f34 sv32
  else
    let immhb := (immh <<< 3) ||| immb
    let appToNat ← mkAppM ``BitVec.toNat #[← mkAppM ``BitVec.append #[immhE, immbE]]
    if !op && immh == 3 && immb == 7 && opc == 0 then
      return some (mkRbV rdIdx (mkApp2 (mkConst ``simdSshr8h) vn (mkNatLit 1)),
        mkAppN (mkConst ``evalPure_simdSshr8h_1) #[pcCanon, rn, rd, rbExpr])
    else if !op && immh == 2 && immb == 5 && opc == 0 then
      return some (mkRbV rdIdx (mkApp2 (mkConst ``simdSshr8h) vn (mkNatLit 11)),
        mkAppN (mkConst ``evalPure_simdSshr8h_11) #[pcCanon, rn, rd, rbExpr])
    else if op && (immh == 2 || immh == 3) && opc == 0 then
      let shLit := mkNatLit (32 - immhb)
      let h16 ← mkDecideProof (← mkAppM ``LE.le #[mkNatLit 16, appToNat])
      let h32 ← mkDecideProof (← mkAppM ``LT.lt #[appToNat, mkNatLit 32])
      let hsh ← mkExpectedTypeHint (← mkEqRefl shLit) (← mkEq (← mkAppM ``HSub.hSub #[mkNatLit 32, appToNat]) shLit)
      return some (mkRbV rdIdx (mkApp2 (mkConst ``simdUshr8h) vn shLit),
        mkAppN (mkConst ``evalPure_simdUshr8h) #[pcCanon, immhE, immbE, rn, rd, rbExpr, shLit, h16, h32, hsh])
    else if (!op && immh ≥ 4 && immh < 8 && opc == 10) || (op && immh ≥ 4 && immh < 8 && opc == 0) then
      let (shLit, lhsSub, opNm, thmNm) ← if !op then
        Pure.pure (mkNatLit (immhb - 32), ← mkAppM ``HSub.hSub #[appToNat, mkNatLit 32], ``simdShl4s, ``evalPure_simdShl4s)
      else
        Pure.pure (mkNatLit (64 - immhb), ← mkAppM ``HSub.hSub #[mkNatLit 64, appToNat], ``simdUshr4s, ``evalPure_simdUshr4s)
      let h32 ← mkDecideProof (← mkAppM ``LE.le #[mkNatLit 32, appToNat])
      let h64 ← mkDecideProof (← mkAppM ``LT.lt #[appToNat, mkNatLit 64])
      let hsh ← mkExpectedTypeHint (← mkEqRefl shLit) (← mkEq lhsSub shLit)
      return some (mkRbV rdIdx (mkApp2 (mkConst opNm) vn shLit),
        mkAppN (mkConst thmNm) #[pcCanon, immhE, immbE, rn, rd, rbExpr, shLit, h32, h64, hsh])
    else if !op && immh ≥ 8 && opc == 10 then
      let shLit := mkNatLit (immhb - 64)
      let hhi ← mkDecideProof (← mkEq (← mkAppM ``BitVec.getLsbD #[immhE, mkNatLit 3]) (toExpr true))
      let hsh ← mkExpectedTypeHint (← mkEqRefl shLit) (← mkEq (← mkAppM ``HSub.hSub #[appToNat, mkNatLit 64]) shLit)
      return some (mkRbV rdIdx (mkApp2 (mkConst ``simdShl2d) vn shLit),
        mkAppN (mkConst ``evalPure_simdShl2d) #[pcCanon, immhE, immbE, rn, rd, rbExpr, shLit, hhi, hsh])
    else if op && immh ≥ 8 && opc == 2 then
      let shLit := mkNatLit (128 - immhb)
      let hhi ← mkDecideProof (← mkEq (← mkAppM ``BitVec.getLsbD #[immhE, mkNatLit 3]) (toExpr true))
      let hsh ← mkExpectedTypeHint (← mkEqRefl shLit) (← mkEq (← mkAppM ``HSub.hSub #[mkNatLit 128, appToNat]) shLit)
      return some (mkRbV rdIdx (mkApp3 (mkConst ``simdUsra2d) vd vn shLit),
        mkAppN (mkConst ``evalPure_simdUsra2d) #[pcCanon, immhE, immbE, rn, rd, rbExpr, shLit, hhi, hsh])
    else return none

def evalMiscAndPermFast? (pcCanon ic rbExpr : Expr) (f34 sv32 : Array Expr) :
    MetaM (Option (Expr × Expr)) := do
  let mkRbV := mkRbVHelper f34 sv32
  if ic.isAppOfArity ``Arm64.Instr.simdTwoRegMisc 6 then
    let some q := extractBoolLit? (ic.getArg! 0) | return none
    let some u := extractBoolLit? (ic.getArg! 1) | return none
    let some (2, sz) := evalGroundBv? (ic.getArg! 2) | return none
    let some (5, opc) := evalGroundBv? (ic.getArg! 3) | return none
    let some rnIdx := extractVRegIdx? (ic.getArg! 4) | return none
    let some rdIdx := extractVRegIdx? (ic.getArg! 5) | return none
    let vn := sv32[rnIdx]!
    let misc? : Option (Name × Name) :=
      if q && !u && sz == 1 && opc == 9 then some (``simdCmeqZero8h, ``evalPure_simdCmeqZero8h)
      else if q && !u && sz == 1 && opc == 10 then some (``simdCmltZero8h, ``evalPure_simdCmltZero8h)
      else if q && !u && sz == 2 && opc == 0 then some (``simdRev64_4s, ``evalPure_simdRev64_4s)
      else if q && u && sz == 3 && opc == 15 then some (``simdFneg2d, ``evalPure_simdFneg2d)
      else if !q && !u && sz == 1 && opc == 18 then some (``simdXtn4h, ``evalPure_simdXtn4h)
      else none
    match misc? with
    | some (opNm, thmNm) =>
      return some (mkRbV rdIdx (mkApp (mkConst opNm) vn),
        mkAppN (mkConst thmNm) #[pcCanon, ic.getArg! 4, ic.getArg! 5, rbExpr])
    | none => return none
  else if ic.isAppOfArity ``Arm64.Instr.simdAcrossLanes 6 then
    let some true := extractBoolLit? (ic.getArg! 0) | return none
    let some false := extractBoolLit? (ic.getArg! 1) | return none
    let some (2, 1) := evalGroundBv? (ic.getArg! 2) | return none
    let some (5, 27) := evalGroundBv? (ic.getArg! 3) | return none
    let some rnIdx := extractVRegIdx? (ic.getArg! 4) | return none
    let some rdIdx := extractVRegIdx? (ic.getArg! 5) | return none
    let res := mkApp3 (mkConst ``BitVec.zeroExtend) (mkNatLit 16) (mkNatLit 128)
      (mkApp (mkConst ``simdAddv8h) sv32[rnIdx]!)
    return some (mkRbV rdIdx res,
      mkAppN (mkConst ``evalPure_simdAddv8h) #[pcCanon, ic.getArg! 4, ic.getArg! 5, rbExpr])
  else if ic.isAppOfArity ``Arm64.Instr.simdExt 5 then
    let some true := extractBoolLit? (ic.getArg! 0) | return none
    let some rmIdx := extractVRegIdx? (ic.getArg! 1) | return none
    let some (4, 8) := evalGroundBv? (ic.getArg! 2) | return none
    let some rnIdx := extractVRegIdx? (ic.getArg! 3) | return none
    let some rdIdx := extractVRegIdx? (ic.getArg! 4) | return none
    return some (mkRbV rdIdx (mkApp3 (mkConst ``simdExt16b) sv32[rnIdx]! sv32[rmIdx]! (mkNatLit 8)),
      mkAppN (mkConst ``evalPure_simdExt16b_8)
        #[pcCanon, ic.getArg! 1, ic.getArg! 3, ic.getArg! 4, rbExpr])
  else if ic.isAppOfArity ``Arm64.Instr.simdTbl 6 then
    let some true := extractBoolLit? (ic.getArg! 0) | return none
    let some rmIdx := extractVRegIdx? (ic.getArg! 1) | return none
    let some (2, lenVal) := evalGroundBv? (ic.getArg! 2) | return none
    let some false := extractBoolLit? (ic.getArg! 3) | return none
    let some rnIdx := extractVRegIdx? (ic.getArg! 4) | return none
    let some rdIdx := extractVRegIdx? (ic.getArg! 5) | return none
    if lenVal == 0 then
      return some (mkRbV rdIdx (mkApp2 (mkConst ``simdTbl16b) sv32[rnIdx]! sv32[rmIdx]!),
        mkAppN (mkConst ``evalPure_simdTbl16b)
          #[pcCanon, ic.getArg! 1, ic.getArg! 4, ic.getArg! 5, rbExpr])
    else if lenVal == 1 then
      let rn1Idx := (rnIdx + 1) % 32
      return some (mkRbV rdIdx (mkApp3 (mkConst ``simdTbl2_16b) sv32[rnIdx]! sv32[rn1Idx]! sv32[rmIdx]!),
        mkAppN (mkConst ``evalPure_simdTbl2_16b)
          #[pcCanon, ic.getArg! 1, ic.getArg! 4, ic.getArg! 5, rbExpr])
    else return none
  else if ic.isAppOfArity ``Arm64.Instr.simdPermute 6 then
    let some true := extractBoolLit? (ic.getArg! 0) | return none
    let some (2, sz) := evalGroundBv? (ic.getArg! 1) | return none
    let rm := ic.getArg! 2
    let rn := ic.getArg! 4
    let rd := ic.getArg! 5
    let some rmIdx := extractVRegIdx? rm | return none
    let some (3, opc) := evalGroundBv? (ic.getArg! 3) | return none
    let some rnIdx := extractVRegIdx? rn | return none
    let some rdIdx := extractVRegIdx? rd | return none
    let vn := sv32[rnIdx]!; let vm := sv32[rmIdx]!
    let matchPerm? : Option (Name × Name) :=
      if sz == 1 && opc == 2 then some (``simdTrn1_8h, ``evalPure_simdTrn1_8h)
      else if sz == 1 && opc == 6 then some (``simdTrn2_8h, ``evalPure_simdTrn2_8h)
      else if sz == 2 && opc == 2 then some (``simdTrn1_4s, ``evalPure_simdTrn1_4s)
      else if sz == 2 && opc == 6 then some (``simdTrn2_4s, ``evalPure_simdTrn2_4s)
      else if sz == 1 && opc == 1 then some (``simdUzp1_8h, ``evalPure_simdUzp1_8h)
      else if sz == 1 && opc == 5 then some (``simdUzp2_8h, ``evalPure_simdUzp2_8h)
      else if sz == 2 && opc == 1 then some (``simdUzp1_4s, ``evalPure_simdUzp1_4s)
      else if sz == 1 && opc == 3 then some (``simdZip1_8h, ``evalPure_simdZip1_8h)
      else if sz == 1 && opc == 7 then some (``simdZip2_8h, ``evalPure_simdZip2_8h)
      else if sz == 3 && opc == 3 then some (``simdZip1_2d, ``evalPure_simdZip1_2d)
      else if sz == 3 && opc == 7 then some (``simdZip2_2d, ``evalPure_simdZip2_2d)
      else none
    match matchPerm? with
    | some (opNm, thmNm) =>
      return some (mkRbV rdIdx (mkApp2 (mkConst opNm) vn vm),
        mkAppN (mkConst thmNm) #[pcCanon, rm, rn, rd, rbExpr])
    | none => return none
  else if ic.isAppOfArity ``Arm64.Instr.simdThreeDiff 7 then
    let qE := ic.getArg! 0
    let some q := extractBoolLit? qE | return none
    let some u := extractBoolLit? (ic.getArg! 1) | return none
    let some (2, 1) := evalGroundBv? (ic.getArg! 2) | return none
    let rm := ic.getArg! 3
    let some rmIdx := extractVRegIdx? rm | return none
    let some (4, opc) := evalGroundBv? (ic.getArg! 4) | return none
    let rn := ic.getArg! 5
    let some rnIdx := extractVRegIdx? rn | return none
    let rd := ic.getArg! 6
    let some rdIdx := extractVRegIdx? rd | return none
    let vn := sv32[rnIdx]!; let vm := sv32[rmIdx]!; let vd := sv32[rdIdx]!
    if !u && opc == 12 then
      return some (mkRbV rdIdx (mkApp3 (mkConst ``simdSmull4s) qE vn vm),
        mkAppN (mkConst ``evalPure_simdSmull4s) #[pcCanon, qE, rm, rn, rd, rbExpr])
    else if !u && opc == 8 then
      return some (mkRbV rdIdx (mkApp4 (mkConst ``simdSmlal4s) qE vd vn vm),
        mkAppN (mkConst ``evalPure_simdSmlal4s) #[pcCanon, qE, rm, rn, rd, rbExpr])
    else if u && opc == 8 then
      return some (mkRbV rdIdx (mkApp4 (mkConst ``simdUmlal4s) qE vd vn vm),
        mkAppN (mkConst ``evalPure_simdUmlal4s) #[pcCanon, qE, rm, rn, rd, rbExpr])
    else if !u && opc == 4 then
      if !q then
        return some (mkRbV rdIdx (mkApp2 (mkConst ``simdAddhn4h) vn vm),
          mkAppN (mkConst ``evalPure_simdAddhn4h) #[pcCanon, rm, rn, rd, rbExpr])
      else
        return some (mkRbV rdIdx (mkApp3 (mkConst ``simdAddhn2_8h) vd vn vm),
          mkAppN (mkConst ``evalPure_simdAddhn2_8h) #[pcCanon, rm, rn, rd, rbExpr])
    else return none
  else return none

def evalInsDupFast? (pcCanon ic rbExpr : Expr) (f34 sv32 : Array Expr) :
    MetaM (Option (Expr × Expr)) := do
  let mkRbV := mkRbVHelper f34 sv32; let mkRbG := mkRbGHelper rbExpr f34 sv32
  let readZr64 := readZr64Helper f34
  if ic.isAppOfArity ``Arm64.Instr.simdDupScalar 3 then
    let some (5, 24) := evalGroundBv? (ic.getArg! 0) | return none
    let some rnIdx := extractVRegIdx? (ic.getArg! 1) | return none
    let some rdIdx := extractVRegIdx? (ic.getArg! 2) | return none
    let fin1 ← mkAppOptM ``OfNat.ofNat #[mkApp (mkConst ``Fin) (mkNatLit 2), mkNatLit 1, none]
    let z128 := mkApp3 (mkConst ``BitVec.zeroExtend) (mkNatLit 64) (mkNatLit 128)
      (mkApp2 (mkConst ``lane64) sv32[rnIdx]! fin1)
    return some (mkRbV rdIdx z128,
      mkAppN (mkConst ``evalPure_dupScalar_d1) #[pcCanon, ic.getArg! 1, ic.getArg! 2, rbExpr])
  else if ic.isAppOfArity ``Arm64.Instr.simdInsDup 6 then
    let some q := extractBoolLit? (ic.getArg! 0) | return none
    let some op := extractBoolLit? (ic.getArg! 1) | return none
    let imm5E := ic.getArg! 2
    let rn := ic.getArg! 4
    let rd := ic.getArg! 5
    let some (5, imm5) := evalGroundBv? imm5E | return none
    let some (4, imm4) := evalGroundBv? (ic.getArg! 3) | return none
    let some rnIdx := extractVRegIdx? rn | return none
    let some rdIdx := extractVRegIdx? rd | return none
    let vn := sv32[rnIdx]!; let vd := sv32[rdIdx]!
    if q && !op && imm5 == 2 && imm4 == 1 then
      let tr16 := mkApp3 (mkConst ``BitVec.truncate) (mkNatLit 64) (mkNatLit 16) (readZr64 rnIdx)
      return some (mkRbV rdIdx (mkApp (mkConst ``dup8x16) tr16),
        mkAppN (mkConst ``evalPure_dup8h) #[pcCanon, rn, rd, rbExpr])
    else if q && !op && imm5 == 4 && imm4 == 1 then
      let tr32 := mkApp3 (mkConst ``BitVec.truncate) (mkNatLit 64) (mkNatLit 32) (readZr64 rnIdx)
      return some (mkRbV rdIdx (mkApp (mkConst ``dup4x32) tr32),
        mkAppN (mkConst ``evalPure_dup4s) #[pcCanon, rn, rd, rbExpr])
    else if q && !op && (imm5 == 8 || imm5 == 24) && imm4 == 0 then
      let (idxLit, thmNm) := if imm5 == 8 then (0, ``evalPure_dup2d_d0) else (1, ``evalPure_dup2d_d1)
      let finC ← mkAppOptM ``OfNat.ofNat #[mkApp (mkConst ``Fin) (mkNatLit 2), mkNatLit idxLit, none]
      return some (mkRbV rdIdx (mkApp (mkConst ``dup2x64) (mkApp2 (mkConst ``lane64) vn finC)),
        mkAppN (mkConst thmNm) #[pcCanon, rn, rd, rbExpr])
    else if q && !op && imm4 == 3 && imm5 % 4 == 2 then
      let dstIdx := imm5 / 4
      let hlt ← mkDecideProof (← mkAppM ``LT.lt #[mkNatLit dstIdx, mkNatLit 8])
      let cFin := mkApp3 (mkConst ``Fin.mk) (mkNatLit 8) (mkNatLit dstIdx) hlt
      let rhsImm := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 5)
        (← mkAppM ``HAdd.hAdd #[← mkAppM ``HMul.hMul #[mkNatLit 4, mkApp2 (mkConst ``Fin.val) (mkNatLit 8) cFin], mkNatLit 2])
      let himm ← mkExpectedTypeHint (← mkEqRefl imm5E) (← mkEq imm5E rhsImm)
      let tr16 := mkApp3 (mkConst ``BitVec.truncate) (mkNatLit 64) (mkNatLit 16) (readZr64 rnIdx)
      return some (mkRbV rdIdx (mkApp3 (mkConst ``simdIns16) vd (mkNatLit dstIdx) tr16),
        mkAppN (mkConst ``evalPure_ins_h) #[pcCanon, imm5E, rn, rd, rbExpr, cFin, himm])
    else if q && op && imm5 == 24 && imm4 == 0 then
      return some (mkRbV rdIdx (mkApp2 (mkConst ``simdZip1_2d) vd vn),
        mkAppN (mkConst ``evalPure_ins_d1_d0) #[pcCanon, rn, rd, rbExpr])
    else if q && op && imm5 == 24 && imm4 == 8 then
      let fin1 ← mkAppOptM ``OfNat.ofNat #[mkApp (mkConst ``Fin) (mkNatLit 2), mkNatLit 1, none]
      return some (mkRbV rdIdx (mkApp3 (mkConst ``simdIns64) vd (mkNatLit 1) (mkApp2 (mkConst ``lane64) vn fin1)),
        mkAppN (mkConst ``evalPure_ins_d1_d1) #[pcCanon, rn, rd, rbExpr])
    else if q && op && ((imm5 == 12 && imm4 == 4) || (imm5 == 28 && imm4 == 12)) then
      let (idxLit, thmNm) := if imm5 == 12 then (1, ``evalPure_ins_s1_s1) else (3, ``evalPure_ins_s3_s3)
      let finC ← mkAppOptM ``OfNat.ofNat #[mkApp (mkConst ``Fin) (mkNatLit 4), mkNatLit idxLit, none]
      return some (mkRbV rdIdx (mkApp3 (mkConst ``simdIns32) vd (mkNatLit idxLit) (mkApp2 (mkConst ``lane32) vn finC)),
        mkAppN (mkConst thmNm) #[pcCanon, rn, rd, rbExpr])
    else if !q && !op && imm4 == 7 && imm5 % 4 == 2 then
      let srcIdx := imm5 / 4
      let hlt ← mkDecideProof (← mkAppM ``LT.lt #[mkNatLit srcIdx, mkNatLit 8])
      let cFin := mkApp3 (mkConst ``Fin.mk) (mkNatLit 8) (mkNatLit srcIdx) hlt
      let rhsImm := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 5)
        (← mkAppM ``HAdd.hAdd #[← mkAppM ``HMul.hMul #[mkNatLit 4, mkApp2 (mkConst ``Fin.val) (mkNatLit 8) cFin], mkNatLit 2])
      let himm ← mkExpectedTypeHint (← mkEqRefl imm5E) (← mkEq imm5E rhsImm)
      let z64 := mkApp3 (mkConst ``BitVec.zeroExtend) (mkNatLit 16) (mkNatLit 64)
        (mkApp2 (mkConst ``lane16) vn cFin)
      return some (mkRbG rdIdx z64, mkAppN (mkConst ``evalPure_umov_w_h) #[pcCanon, imm5E, rn, rd, rbExpr, cFin, himm])
    else if q && !op && imm5 == 24 && imm4 == 7 then
      let fin1 ← mkAppOptM ``OfNat.ofNat #[mkApp (mkConst ``Fin) (mkNatLit 2), mkNatLit 1, none]
      return some (mkRbG rdIdx (mkApp2 (mkConst ``lane64) vn fin1),
        mkAppN (mkConst ``evalPure_umov_x_d1) #[pcCanon, rn, rd, rbExpr])
    else return none
  else if ic.isAppOfArity ``Arm64.Instr.fmovGprVec 6 then
    let some sf := extractBoolLit? (ic.getArg! 0) | return none
    let some (2, ftype) := evalGroundBv? (ic.getArg! 1) | return none
    let some (2, 0) := evalGroundBv? (ic.getArg! 2) | return none
    let some (3, opc) := evalGroundBv? (ic.getArg! 3) | return none
    let rn := ic.getArg! 4
    let rd := ic.getArg! 5
    let some rnIdx := extractVRegIdx? rn | return none
    let some rdIdx := extractVRegIdx? rd | return none
    if !sf && ftype == 0 && opc == 7 then
      let z128 := mkApp3 (mkConst ``BitVec.zeroExtend) (mkNatLit 32) (mkNatLit 128)
        (mkApp3 (mkConst ``BitVec.truncate) (mkNatLit 64) (mkNatLit 32) (readZr64 rnIdx))
      return some (mkRbV rdIdx z128, mkAppN (mkConst ``evalPure_fmov_s_w) #[pcCanon, rn, rd, rbExpr])
    else if !sf && ftype == 0 && opc == 6 then
      let z64 := mkApp3 (mkConst ``BitVec.zeroExtend) (mkNatLit 32) (mkNatLit 64)
        (mkApp3 (mkConst ``BitVec.truncate) (mkNatLit 128) (mkNatLit 32) sv32[rnIdx]!)
      return some (mkRbG rdIdx z64, mkAppN (mkConst ``evalPure_fmov_w_s) #[pcCanon, rn, rd, rbExpr])
    else if sf && ftype == 1 && opc == 6 then
      let fin0 ← mkAppOptM ``OfNat.ofNat #[mkApp (mkConst ``Fin) (mkNatLit 2), mkNatLit 0, none]
      return some (mkRbG rdIdx (mkApp2 (mkConst ``lane64) sv32[rnIdx]! fin0),
        mkAppN (mkConst ``evalPure_fmov_x_d) #[pcCanon, rn, rd, rbExpr])
    else return none
  else return none

def extractGprIdx? (e : Expr) : Option (Option Nat) :=
  let c := e.cleanupAnnotations
  if c.isConstOf ``Arm64.Reg.xzr then some none
  else if c.isConstOf ``Arm64.Reg.sp then some (some 31)
  else if c.isAppOfArity ``Arm64.Reg.gpr 1 then
    match evalGroundBv? (c.getArg! 0) with
    | some (_, idx) => if idx < 31 then some (some idx) else none
    | none => none
  else none

def mkPureRefl? (pcCanon instExpr rbExpr rbNext : Expr) : MetaM (Option (Expr × Expr)) := do
  try
    let nextPc ← mkAppM ``HAdd.hAdd #[pcCanon, AtomSep.SymExecImpl.mkBv64OfNat 4]
    let pairTy := mkApp2 (mkConst ``Prod [0, 0]) AtomSep.SymExecImpl.bv64Type (mkConst ``MachineRegs)
    let rhs := mkApp2 (mkConst ``Option.some [0]) pairTy
      (mkApp4 (mkConst ``Prod.mk [0, 0]) AtomSep.SymExecImpl.bv64Type (mkConst ``MachineRegs) nextPc rbNext)
    let lhs := mkApp3 (mkConst ``AtomSep.evalPureInstr?) pcCanon instExpr rbExpr
    let hEval ← mkExpectedTypeHint (← mkEqRefl rhs) (← mkEq lhs rhs)
    return some (rbNext, hEval)
  catch _ => return none

def evalFastGprPure? (pcCanon instExpr ic rbExpr : Expr) (f34 sv32 : Array Expr) :
    MetaM (Option (Expr × Expr)) := do
  if let some res ← Ntt1024FwdMemStep.evalFastSymGpr? pcCanon instExpr ic rbExpr f34 sv32 then
    return some res
  let mkRbG := mkRbGHelper rbExpr f34 sv32
  if ic.isAppOfArity ``Arm64.Instr.addSubImm 6 then
    let wC := (ic.getArg! 0).cleanupAnnotations
    let opC := (ic.getArg! 1).cleanupAnnotations
    let some rdOpt := extractGprIdx? (ic.getArg! 2) | return none
    let some (some rnIdx) := extractGprIdx? (ic.getArg! 3) | return none
    let some (12, imm12) := evalGroundBv? (ic.getArg! 4) | return none
    let some sh := extractBoolLit? (ic.getArg! 5) | return none
    let some (64, v) ← Ntt1024FwdMemStep.evalGroundBvM? f34[rnIdx]! | return none
    let imm := if sh then imm12 <<< 12 else imm12
    if opC.isConstOf ``Arm64.AddSubOp.SUBS && rdOpt.isNone then
      let pst :=
        if wC.isConstOf ``Arm64.RegWidth.W32 then
          (AtomSep.AddWithCarry (BitVec.ofNat 32 v) (~~~BitVec.ofNat 32 imm) true).2
        else
          (AtomSep.AddWithCarry (BitVec.ofNat 64 v) (~~~BitVec.ofNat 64 imm) true).2
      let pstE := mkApp4 (mkConst ``Arm64.PState.mk)
        (toExpr pst.n) (toExpr pst.z) (toExpr pst.c) (toExpr pst.v)
      let rbNext := AtomSep.SymExecImpl.mkMachineRegsMk (f34.set! 32 pstE)
        (AtomSep.SymExecImpl.mkSimdRegsMk sv32)
      return (← mkPureRefl? pcCanon instExpr rbExpr rbNext)
    return none
  else if ic.isAppOfArity ``Arm64.Instr.addSubShift 7 then
    let wC := (ic.getArg! 0).cleanupAnnotations
    let opC := (ic.getArg! 1).cleanupAnnotations
    let some (some dIdx) := extractGprIdx? (ic.getArg! 2) | return none
    let some rnOpt := extractGprIdx? (ic.getArg! 3) | return none
    let some (some mIdx) := extractGprIdx? (ic.getArg! 4) | return none
    let shC := (ic.getArg! 5).cleanupAnnotations
    let some amt := evalNatOpt? (ic.getArg! 6) | return none
    if wC.isConstOf ``Arm64.RegWidth.W32 && opC.isConstOf ``Arm64.AddSubOp.SUB &&
       rnOpt.isNone && shC.isConstOf ``Arm64.ShiftType.LSL && amt == 0 then
      let some (64, v) ← Ntt1024FwdMemStep.evalGroundBvM? f34[mIdx]! | return none
      let neg32 := (0#32 - BitVec.ofNat 32 v).toNat
      return (← mkPureRefl? pcCanon instExpr rbExpr (mkRbG dIdx (AtomSep.SymExecImpl.mkBv64OfNat neg32)))
    else return none
  else return none

def evalFastNttPure? (pcCanon : Expr) (instExpr : Expr) (rbExpr : Expr)
    (f34 sv32 : Array Expr) : MetaM (Option (Expr × Expr)) := do
  let ic := instExpr.cleanupAnnotations
  if ic.isAppOfArity ``Arm64.Instr.simdThreeSame 7 then
    evalThreeSameFast? pcCanon ic rbExpr f34 sv32
  else if ic.isAppOfArity ``Arm64.Instr.simdImmShift 7 then
    evalImmShiftFast? pcCanon ic rbExpr f34 sv32
  else if ic.isAppOfArity ``Arm64.Instr.simdDupScalar 3 ||
          ic.isAppOfArity ``Arm64.Instr.simdInsDup 6 ||
          ic.isAppOfArity ``Arm64.Instr.fmovGprVec 6 then
    evalInsDupFast? pcCanon ic rbExpr f34 sv32
  else if ic.isAppOfArity ``Arm64.Instr.addSubImm 6 ||
          ic.isAppOfArity ``Arm64.Instr.addSubShift 7 ||
          ic.isAppOfArity ``Arm64.Instr.logicalShift 7 ||
          ic.isAppOfArity ``Arm64.Instr.logicalImm 5 ||
          ic.isAppOfArity ``Arm64.Instr.moveWide 5 then
    evalFastGprPure? pcCanon instExpr ic rbExpr f34 sv32
  else
    evalMiscAndPermFast? pcCanon ic rbExpr f34 sv32

def extractConstAtomBytes (atomNm : Name) : MetaM (Expr × Array UInt8) := do
  let mut nm := atomNm
  for _ in [0 : 8] do
    let some (.const nm' _) := (← getConstInfo nm).value? | break
    nm := nm'
  let some val := (← getConstInfo nm).value? | throwError "extractConstAtomBytes: `{nm}` has no value"
  let valC := val.cleanupAnnotations
  let mut bytesExpr :=
    if valC.isAppOfArity ``subAtom 2 then valC.getArg! 1 else valC.getArg! 3
  while bytesExpr.cleanupAnnotations.isConst do
    let some bval := (← getConstInfo bytesExpr.cleanupAnnotations.constName!).value? | break
    bytesExpr := bval
  let mut work : Array Expr := #[bytesExpr]
  let mut arr : Array UInt8 := #[]
  while !work.isEmpty do
    let cur := work.back!.cleanupAnnotations
    work := work.pop
    if cur.isConst then
      if let some bval := (← getConstInfo cur.constName!).value? then
        work := work.push bval
        continue
    if cur.isAppOfArity ``List.nil 1 then
      continue
    if cur.isAppOfArity ``List.cons 3 then
      let hd := cur.getArg! 1
      let some (_, bVal) := evalGroundBv? hd
        | throwError "extractConstAtomBytes: non-literal byte in `{atomNm}`"
      arr := arr.push bVal.toUInt8
      work := work.push (cur.getArg! 2)
      continue
    if cur.isAppOfArity ``List.flatten 2 then
      let mut outer := cur.getArg! 1
      let mut chunks : Array Expr := #[]
      while outer.cleanupAnnotations.isAppOfArity ``List.cons 3 do
        let c := outer.cleanupAnnotations
        chunks := chunks.push (c.getArg! 1)
        outer := c.getArg! 2
      for i in [:chunks.size] do
        work := work.push chunks[chunks.size - 1 - i]!
      continue
    if cur.isAppOfArity ``HAppend.hAppend 6 || cur.isAppOfArity ``Append.append 4 ||
       cur.isAppOfArity ``List.append 3 then
      work := work.push (cur.getArg! (cur.getAppNumArgs - 1))
      work := work.push (cur.getArg! (cur.getAppNumArgs - 2))
      continue
  return (mkConst atomNm, arr)

def realignFastGoal (mvarId : MVarId) (atomConst : Expr) : MetaM MVarId := do
  mvarId.withContext do
    let goalTy := (← instantiateMVars (← mvarId.getType)).cleanupAnnotations
    unless goalTy.isAppOfArity ``Reaches 4 do return mvarId
    let onExit := goalTy.getArg! 0
    let pc := goalTy.getArg! 1
    let P := goalTy.getArg! 2
    let post := goalTy.getArg! 3
    let pC := P.cleanupAnnotations
    if pC.isAppOfArity ``sepConj 2 then
      let a0 := (pC.getArg! 0).cleanupAnnotations
      let r1 := (pC.getArg! 1).cleanupAnnotations
      if a0.isAppOfArity ``CodeAtomLoaded 2 && a0.getArg! 0 == atomConst &&
         r1.isAppOfArity ``sepConj 2 && (r1.getArg! 0).cleanupAnnotations.isAppOfArity ``regsOwn 1 then
        return mvarId
    let flat ← AtomSep.flattenSepConj P
    let mut codeIdx? : Option Nat := none
    let mut regsIdx? : Option Nat := none
    for idx in [0 : flat.atoms.size] do
      let a := flat.atoms[idx]!.cleanupAnnotations
      if codeIdx?.isNone && a.isAppOfArity ``CodeAtomLoaded 2 && a.getArg! 0 == atomConst then
        codeIdx? := some idx
      else if regsIdx?.isNone && a.isAppOfArity ``regsOwn 1 then
        regsIdx? := some idx
    let some cIdx := codeIdx? | return mvarId
    let some rIdx := regsIdx? | return mvarId
    let (g', _) ← AtomSep.SymExecImpl.rearrangeReachesGoal mvarId onExit pc pc none P post
      #[flat.atoms[cIdx]!, flat.atoms[rIdx]!] flat.atoms #[cIdx, rIdx]
    return g'

def tryFastStepMVar? (subGoal : MVarId) (onExit midPost : Expr)
    (atomConst atomBytesExpr segLenExpr : Expr) (rawBytes : Array UInt8)
    (hlenPrf hnorelPrf halPrf : Expr)
    (decCacheRef : IO.Ref (Std.HashMap UInt32 (Option (Expr × Expr))))
    (pc P : Expr) : MetaM (Option MVarId) := do
  let segLen := rawBytes.size
  let pcC := pc.cleanupAnnotations
  let pC := P.cleanupAnnotations
  let (_baseExpr, curOff, mkNextPc) ←
    if pcC.isAppOfArity ``HAdd.hAdd 6 then
      let some (64, off) := evalGroundBv? (pcC.getArg! 5) | return none
      let b := pcC.getArg! 4
      Pure.pure (b, off, fun o => mkApp2 pcC.appFn!.appFn! b (AtomSep.SymExecImpl.mkBv64OfNat o))
    else if pcC.isAppOfArity ``AtomSep.ObjLink.LinkPlacement.atomAddr 2 then
      let fn ← mkAppOptM ``HAdd.hAdd #[AtomSep.SymExecImpl.bv64Type, AtomSep.SymExecImpl.bv64Type,
        AtomSep.SymExecImpl.bv64Type, none]
      Pure.pure (pcC, 0, fun o => mkApp2 fn pcC (AtomSep.SymExecImpl.mkBv64OfNat o))
    else return none
  unless pC.isAppOfArity ``sepConj 2 do return none
  let ctxExpr := pC.getArg! 0
  let rest1 := (pC.getArg! 1).cleanupAnnotations
  unless curOff + 4 ≤ segLen &&
         ctxExpr.cleanupAnnotations.isAppOfArity ``CodeAtomLoaded 2 &&
         ctxExpr.cleanupAnnotations.getArg! 0 == atomConst &&
         rest1.isAppOfArity ``sepConj 2 &&
         (rest1.getArg! 0).cleanupAnnotations.isAppOfArity ``regsOwn 1 do return none
  let plExpr := ctxExpr.cleanupAnnotations.getArg! 1
  let rbC := (rest1.getArg! 0).cleanupAnnotations.getArg! 0 |>.cleanupAnnotations
  let rTail := rest1.getArg! 1
  unless rbC.isAppOfArity ``MachineRegs.mk 35 &&
         (rbC.getArg! 34).cleanupAnnotations.isAppOfArity ``SimdRegs.mk 32 do return none
  let (f34, sv32) := AtomSep.SymExecImpl.extractMachineRegsFields rbC
  let wU32 : UInt32 :=
    rawBytes[curOff]!.toUInt32 ||| (rawBytes[curOff + 1]!.toUInt32 <<< 8) |||
    (rawBytes[curOff + 2]!.toUInt32 <<< 16) ||| (rawBytes[curOff + 3]!.toUInt32 <<< 24)
  let decCache ← decCacheRef.get
  let decOpt ← match decCache[wU32]? with
    | some cached => Pure.pure cached
    | none =>
      let wLit := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 32) (mkNatLit wU32.toNat)
      let decCall := mkApp (mkConst ``Arm64.decode) wLit
      let decW ← whnf decCall
      let res ← if decW.isAppOfArity ``Option.some 2 then
        let ie ← AtomSep.SymExecImpl.preReduceConcreteRegs (decW.getArg! 1)
        let someInst := mkApp2 (mkConst ``Option.some [0]) (mkConst ``Arm64.Instr) ie
        let hd ← mkExpectedTypeHint (← mkEqRefl someInst) (← mkEq decCall someInst)
        Pure.pure (some (ie, hd))
      else Pure.pure none
      decCacheRef.modify (·.insert wU32 res)
      Pure.pure res
  let some (instExpr, hDecLit) := decOpt | return none
  let pcCanon := mkNextPc curOff
  let some (rbNext, hEval) ← subGoal.withContext (evalFastNttPure? pcCanon instExpr rbC f34 sv32)
    | return (← Ntt1024FwdMemStep.tryFastMemOrBranchStep? subGoal onExit midPost
        atomConst atomBytesExpr segLenExpr rawBytes hlenPrf hnorelPrf halPrf
        plExpr ctxExpr rbC rTail f34 sv32 curOff wU32 instExpr hDecLit mkNextPc)
  subGoal.withContext do
    let offLit := mkNatLit curOff
    let off4Lit := mkNatLit (curOff + 4)
    let wLit := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 32) (mkNatLit wU32.toNat)
    let w0Expr := mkApp2 (mkConst ``Arm64.word32OfBytesLE) atomBytesExpr offLit
    let hw ← mkExpectedTypeHint (← mkEqRefl wLit) (← mkEq w0Expr wLit)
    let hoffAl ← mkDecideProof (← mkEq (← mkAppM ``HMod.hMod #[offLit, mkNatLit 4]) (mkNatLit 0))
    let hoffBnd ← mkDecideProof (← mkAppM ``LE.le #[← mkAppM ``HAdd.hAdd #[offLit, mkNatLit 4], segLenExpr])
    let hoff4 ← mkEqRefl off4Lit
    let nextPc := mkNextPc (curOff + 4)
    let nextPre := mkApp2 (mkConst ``sepConj) ctxExpr
      (mkApp2 (mkConst ``sepConj) (mkApp (mkConst ``regsOwn) rbNext) rTail)
    let nextMVar ← mkFreshExprSyntheticOpaqueMVar
      (mkApp4 (mkConst ``Reaches) onExit nextPc nextPre midPost) (← subGoal.getTag)
    let stepPrf := mkAppN (mkConst ``step_seg_pure)
      #[onExit, rTail, atomConst, plExpr, segLenExpr, offLit, off4Lit, wLit,
        instExpr, rbC, rbNext, midPost, hlenPrf, hnorelPrf, halPrf, hoffAl, hoffBnd, hoff4,
        hw, hDecLit, hEval, nextMVar]
    subGoal.assign stepPrf
    return some nextMVar.mvarId!

def runNttSegChunk (mvarId0 : MVarId) (atomConst atomBytesExpr segLenExpr : Expr)
    (rawBytes : Array UInt8) (hlenPrf hnorelPrf halPrf : Expr)
    (decCacheRef : IO.Ref (Std.HashMap UInt32 (Option (Expr × Expr))))
    (stopOff maxSteps : Nat) (isFirstChunk : Bool) : MetaM (MVarId × Nat × Bool) := do
  let curGoal ← AtomSep.SymExecImpl.normGoalRegsInPlace (← realignFastGoal mvarId0 atomConst)
    (etaBareFVar := false)
  curGoal.withContext do
    let goalTy := (← instantiateMVars (← curGoal.getType)).cleanupAnnotations
    unless goalTy.isAppOfArity ``Reaches 4 do
      throwError "sym_ntt_seg: expected `Reaches` goal"
    let onExit := goalTy.getArg! 0
    let pc0 := goalTy.getArg! 1
    let P0 := goalTy.getArg! 2
    let post := goalTy.getArg! 3
    if !isFirstChunk then
      if let some off0 ← extractPcOff? pc0 then
        if off0 == stopOff then return (curGoal, 0, true)
    let mPcNext ← mkFreshExprMVar AtomSep.SymExecImpl.bv64Type
    let mPNext ← mkFreshExprMVar (mkConst ``SepProp)
    let midPost := Expr.lam `pc' AtomSep.SymExecImpl.bv64Type
      (mkApp2 (mkConst ``sepConj)
        (mkApp (mkConst ``AtomSep.pure)
          (mkApp3 (mkConst ``Eq [Level.one]) AtomSep.SymExecImpl.bv64Type (.bvar 0) mPcNext))
        mPNext)
      .default
    let rawChunkTy := mkApp4 (mkConst ``Reaches) onExit pc0 P0 midPost
    let mChunk ← mkFreshExprSyntheticOpaqueMVar rawChunkTy
    let mut subGoal := mChunk.mvarId!
    let mut stepsDone := 0
    let mut reachedStop := false
    while stepsDone < maxSteps do
      let ty := (← instantiateMVars (← subGoal.getType)).cleanupAnnotations
      let pc := ty.getArg! 1
      let P := ty.getArg! 2
      if let some curOffCheck ← subGoal.withContext (extractPcOff? pc) then
        if curOffCheck == stopOff && (!isFirstChunk || stepsDone > 0) then
          reachedStop := true
          break
      match ← tryFastStepMVar? subGoal onExit midPost atomConst atomBytesExpr segLenExpr
                rawBytes hlenPrf hnorelPrf halPrf decCacheRef pc P with
      | some nextSub => subGoal := nextSub
      | none =>
        subGoal ← stepSingleMlkemInstr subGoal
        subGoal ← realignFastGoal subGoal atomConst
      stepsDone := stepsDone + 1
    subGoal ← AtomSep.SymExecImpl.finishStepCont subGoal (AtomSep.SymExecImpl.mkBv64OfNat 0) 0
      (normPcAndRegs := false) (reassocPre := true)
    subGoal ← AtomSep.SymExecImpl.normGoalRegsInPlace (← realignFastGoal subGoal atomConst)
      (etaBareFVar := false)
    let (pcEnd, PEnd, endHit) ← subGoal.withContext do
      let endTy := (← instantiateMVars (← subGoal.getType)).cleanupAnnotations
      let pcE := endTy.getArg! 1; let pE := endTy.getArg! 2
      let hit ← match ← extractPcOff? pcE with
        | some curOffCheck => Pure.pure (curOffCheck == stopOff)
        | none => Pure.pure false
      unless (← isDefEq mPcNext pcE) && (← isDefEq mPNext pE) do
        throwError "sym_ntt_seg: failed unifying chunk boundary state"
      subGoal.assign (mkApp3 (mkConst ``Reaches.refl) onExit pcE pE)
      Pure.pure (← instantiateMVars pcE, ← instantiateMVars pE, hit)
    if endHit then reachedStop := true
    let chunkPrf ← instantiateMVars mChunk; let chunkTy ← instantiateMVars rawChunkTy
    let nextGoalTy := mkApp4 (mkConst ``Reaches) onExit pcEnd PEnd post
    let mNext ← mkFreshExprSyntheticOpaqueMVar nextGoalTy
    let cutBody := mkAppN (mkConst ``AtomSep.Reaches.cut_at)
      #[onExit, pc0, pcEnd, P0, PEnd, post, .bvar 0, mNext]
    curGoal.assign (mkApp (Expr.lam `_hChunk chunkTy cutBody .default) chunkPrf)
    let latchedNext ← latchSegRegsAndFpsr mNext.mvarId!
    return (latchedNext, stepsDone, reachedStop)

def symNttSegCore (mvarId0 : MVarId) (atomNm : Name)
    (hlenPrf hnorelPrf halPrf : Expr) (stopOff : Nat) (chunkSize : Nat := 64) : MetaM MVarId :=
  AtomSep.SymExecImpl.withStepperRecDepth <| AtomSep.SymExecImpl.withDeepSliceMode do
    let (atomConst, rawBytes) ← extractConstAtomBytes atomNm
    let segLenExpr := mkNatLit rawBytes.size
    let atomBytesExpr := mkApp (mkConst ``AtomSep.ObjLink.CodeAtom.bytes) atomConst
    let decCacheRef ← IO.mkRef ({} : Std.HashMap UInt32 (Option (Expr × Expr)))
    let mut curGoal ← AtomSep.SymExecImpl.normGoalRegsInPlace (← realignFastGoal mvarId0 atomConst)
      (etaBareFVar := false)
    for chunkIdx in [0 : 96] do
      let (nextGoal, stepsInChunk, reachedStop) ←
        runNttSegChunk curGoal atomConst atomBytesExpr segLenExpr rawBytes
          hlenPrf hnorelPrf halPrf decCacheRef stopOff chunkSize (chunkIdx == 0)
      curGoal := nextGoal
      if reachedStop || stepsInChunk == 0 then break
    return curGoal

elab "sym_ntt_seg" ppSpace atomId:ident ppSpace hlenId:ident ppSpace hnorelId:ident
    ppSpace halId:ident ppSpace "to" ppSpace stopStx:num : tactic =>
  withMainContext do
    let g ← getMainGoal
    let atomNm ← resolveGlobalConstNoOverload atomId
    let hlen := mkConst (← resolveGlobalConstNoOverload hlenId)
    let hnorel := mkConst (← resolveGlobalConstNoOverload hnorelId)
    let hal := mkConst (← resolveGlobalConstNoOverload halId)
    let g' ← symNttSegCore g atomNm hlen hnorel hal stopStx.getNat
    replaceMainGoal [g']

end LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdStep
