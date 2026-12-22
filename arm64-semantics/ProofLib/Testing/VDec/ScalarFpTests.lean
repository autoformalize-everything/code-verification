/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import ProofLib.VDec.Extract.Pure
import ProofLib.VDec.IR.Tactics
import ProofLib.VDec.Lift.FnCert
import ProofLib.VDec.V2.Tactics
meta import Lean

/-! Kernel-checked scalar FP and stack-address fixtures for the V2 lifter. -/

set_option autoImplicit false

namespace VDec.Testing.ScalarFp

open Arm64 Arm64.Process AtomSep AtomSep.IPM AtomSep.ObjLink
open VDec.IR VDec.Lift VDec.V2

open Lean Meta in
-- Downstream proof tactics build this application without typeclass elaboration
-- and simplify it using the evaluator's public name.
run_cmd Elab.Command.liftTermElabM do
  let symAddr ← Elab.Term.elabTerm (← `(fun _ : SymId => 0#64)) none
  let allocaBase ← Elab.Term.elabTerm (← `(fun _ : AllocaId => 0#64)) none
  let op ← Elab.Term.elabTerm (← `(PureOp.const32 7#32)) none
  let args := mkApp (mkConst ``List.nil [0]) (mkConst ``Val)
  let raw := mkApp4 (mkConst ``VDec.IR.evalPureOp) symAddr allocaBase op args
  unless ← isDefEq (← inferType raw) (mkConst ``Val) do
    throwError "expected a well-typed four-argument evalPureOp application"
  let thms ← ({} : SimpTheorems).addDeclToUnfold ``VDec.IR.evalPureOp
  let ctx ← Simp.mkContext (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
  let (result, _) ← Meta.simp raw ctx #[]
  let (reduced, _) ← Meta.dsimp raw ctx
  let expected ← Elab.Term.elabTerm (← `(Val.i32 7#32)) none
  for value in [result.expr, reduced] do
    unless value.isAppOfArity ``Val.i32 1 && (← isDefEq value expected) do
      throwError "expected evalPureOp to simplify to Val.i32 7#32, got {value}"

private theorem ir_pure_const32 (callees : CalleeEnv) (ab : AllocaId → BitVec 64) :
    VDec.IR.wpOps callees ab [.pure (.const32 7#32) []] [] emp
      (fun env _ => envGet env 0 = .i32 7#32) := by
  ir_pure
  rfl

private theorem ir_steps_intToFp (callees : CalleeEnv) (ab : AllocaId → BitVec 64)
    (x : BitVec 64) :
    VDec.IR.wpOps callees ab [.pure (.intToFp false true true false 0) [0]] [.i64 x] emp
      (fun env _ => envGet env 0 = .v128 (evalIntToFpVal true true false 0 x)) := by
  ir_steps
  rfl

private def inputs (args : List (Loc × Ty)) : FnBlockInHint :=
  { spOff := 0, ssaLocs := args
    symLocs := CalleeReg.all.map fun c => (.gpr c.toIdx, .savedCallee c) }

/-- Check the actual words against an independently specified LowIR block. -/
private def certifies (words : List (BitVec 32)) (hints : FnHints) (ops : List Op) : Bool :=
  let atom : CodeAtom :=
    { id := { unit := "scalar_fp_test", idx := 0 }, debugName := ".text.fixture"
      bytes := (words ++ [0xd65f03c0#32]).flatMap AsmCore.leBytes32, relocs := [] }
  match words.mapM Arm64.decode with
  | none => false
  | some insts =>
    let cfg : FnMachCFG :=
      { entry := 0
        blocks := [{ startOff := 0, insts := insts.map (fun i => { inst := i })
                     term := some { inst := .ret (.gpr 30#5) } }] }
    let params := hints.blockIns.head!.ssaLocs.map Prod.snd
    let fn : IRFn :=
      { entry := 0, params, retTys := retTysOfHints hints, allocas := hints.layout.allocaSizes
        blocks := [{ params, ops, term := .ret [0] }] }
    checkFnDecompiled atom cfg hints fn

private def fpHints (args : List (Loc × Ty)) : FnHints :=
  { layout := { frameSize := 0, maxCalleeStack := 0, regions := [] }
    blockIns := [inputs args], retVRegs := [0#5] }

private def vecHints := fpHints [(.vreg 0#5, .v128), (.vreg 1#5, .v128)]

-- Both W and X sources, both signs and both destination widths. Check the W
-- truncation and the scale separately from the FP operation itself.
private def gprConv (word : BitVec 32) (src64 dst64 unsigned : Bool) (fbits : Nat) : Bool :=
  let pre := if src64 then [] else [Op.pure .trunc64to32 [0]]
  certifies [word] (fpHints [(.gpr 0#5, .i64)])
    (pre ++ [.pure (.intToFp false src64 dst64 unsigned fbits) [0]])

private theorem gpr_conversions :
    (gprConv 0x1e220000#32 false false false 0 &&
     gprConv 0x1e230000#32 false false true 0 &&
     gprConv 0x1e620000#32 false true false 0 &&
     gprConv 0x1e630000#32 false true true 0 &&
     gprConv 0x9e220000#32 true false false 0 &&
     gprConv 0x9e230000#32 true false true 0 &&
     gprConv 0x9e620000#32 true true false 0 &&
     gprConv 0x9e630000#32 true true true 0) = true := by decide +kernel

private theorem fixed_conversions :
    (gprConv 0x1e02fc00#32 false false false 1 &&
     gprConv 0x1e038000#32 false false true 32 &&
     gprConv 0x1e428000#32 false true false 32 &&
     gprConv 0x1e43e000#32 false true true 8 &&
     gprConv 0x9e020000#32 true false false 64 &&
     gprConv 0x9e03fc00#32 true false true 1 &&
     gprConv 0x9e42e000#32 true true false 8 &&
     gprConv 0x9e430000#32 true true true 64) = true := by decide +kernel

-- mov x1, sp in a frameless function. Only W operands truncate the address.
private theorem stack_address_conversions :
    (let conv (word : BitVec 32) (src64 dst64 unsigned : Bool) (fbits : Nat) :=
       let pre := if src64 then [] else [Op.pure .trunc64to32 [0]]
       certifies [0x910003e1#32, word] (fpHints [])
         ([.pure (.entrySp64 0 0) []] ++ pre ++ [.pure (.intToFp false src64 dst64 unsigned fbits) [0]])
     conv 0x9e620020#32 true true false 0 &&
     conv 0x9e030020#32 true false true 64 &&
     conv 0x1e620020#32 false true false 0 &&
     conv 0x1e038020#32 false false true 32) = true := by decide +kernel

-- XZR is a defined source even though it has no entry in the register map.
private theorem zero_register_conversion :
    certifies [0x9e6203e0#32] (fpHints [])
      [.pure (.const64 0#64) [], .pure (.intToFp false true true false 0) [0]] = true := by
  decide +kernel

private theorem reject_missing_source :
    (let lay := (fpHints []).layout
     match initFnBlockState lay (inputs []) with
     | none => false
     | some (st, _) => (liftFnGprToFp lay st true true false 0 9#5 0#5).isNone) = true := by
  decide +kernel

private def vecConv (word : BitVec 32) (is64 unsigned : Bool) (fbits : Nat) : Bool :=
  certifies [word] vecHints [.pure (.intToFp true is64 is64 unsigned fbits) [0]]

private theorem vector_conversions :
    (vecConv 0x5e21d820#32 false false 0 && vecConv 0x7e21d820#32 false true 0 &&
     vecConv 0x5e61d820#32 true false 0 && vecConv 0x7e61d820#32 true true 0 &&
     vecConv 0x5f3fe420#32 false false 1 && vecConv 0x7f20e420#32 false true 32 &&
     vecConv 0x5f40e420#32 true false 64 && vecConv 0x7f78e420#32 true true 8) = true := by
  decide +kernel

private def mulLane (word : BitVec 32) (is64 : Bool) (lane : BitVec 3) : Bool :=
  certifies [word] vecHints [.pure (.fmulElem is64 lane) [1, 0]]

private theorem indexed_multiply :
    (mulLane 0x5f819000#32 false 0#3 && mulLane 0x5fa19000#32 false 1#3 &&
     mulLane 0x5f819800#32 false 2#3 && mulLane 0x5fa19800#32 false 3#3 &&
     mulLane 0x5fc19000#32 true 0#3 && mulLane 0x5fc19800#32 true 1#3) = true := by
  decide +kernel

private def unary (ftype : BitVec 2) (op : BitVec 6) : Bool :=
  let word := 0x1e204020#32 ||| (ftype.zeroExtend 32 <<< 22) ||| (op.zeroExtend 32 <<< 15)
  certifies [word] vecHints [.pure (.fpDataProc1 ftype op) [0]]

private theorem unary_fp :
    (unary 0#2 5#6 && unary 1#2 4#6 &&
     [0#6, 1#6, 2#6, 3#6, 8#6, 9#6, 10#6, 11#6, 12#6, 14#6, 15#6].all
       (fun op => unary 0#2 op && unary 1#2 op)) = true := by decide +kernel

private def binary (ftype : BitVec 2) (op : BitVec 4) : Bool :=
  let word := 0x1e210800#32 ||| (ftype.zeroExtend 32 <<< 22) ||| (op.zeroExtend 32 <<< 12)
  certifies [word] vecHints [.pure (.fpDataProc2 ftype op) [1, 0]]

private theorem binary_fp :
    (List.range 9).all (fun op =>
      binary 0#2 (BitVec.ofNat 4 op) && binary 1#2 (BitVec.ofNat 4 op)) = true := by
  decide +kernel

private theorem reject_half :
    (List.range 4).all (fun op =>
      match Arm64.decode (0x1ee10800#32 ||| (BitVec.ofNat 32 op <<< 12)) with
      | none => false
      | some inst =>
        let cfg : FnMachCFG :=
          { entry := 0
            blocks := [{ startOff := 0, insts := [{ inst }]
                         term := some { inst := .ret (.gpr 30#5) } }] }
        (liftFn cfg vecHints).isNone) = true := by decide +kernel

-- Save d8, compute a new d8, spill and reload the result via [sp], then restore d8.
private theorem spill_and_restore :
    certifies [0xd10043ff#32, 0xfd0007e8#32, 0x1e612808#32, 0xfd0003e8#32,
               0xfd4003e0#32, 0xfd4007e8#32, 0x910043ff#32]
      { vecHints with layout := { frameSize := 16, maxCalleeStack := 0,
                                  regions := [.alloca 0 0 8, .slot 0 8 8] } }
      [.pure (.fpDataProc2 1#2 2#4) [1, 0], .pure (.allocaAddr 0 0) [],
       .storeD 0 1, .pure (.allocaAddr 0 0) [], .loadD 0] = true := by decide +kernel

-- stp d8, d9, [sp, #-16]!; <scalar op writing d8>; fmov d0, d8;
-- ldp d8, d9, [sp], #16; ret. The operand comes from the still-preserved D lane.
private def savedDReadCertifies (word : BitVec 32) (op : PureOp) (args : List Nat) : Bool :=
  certifies [0x6dbf27e8#32, word, 0x1e604100#32, 0x6cc127e8#32]
    { (fpHints [(.vreg 0#5, .v128)]) with
      layout := { frameSize := 16, maxCalleeStack := 0, regions := [.slot 0 0 8, .slot 1 8 8] } }
    [.undef64, .undef64, .pure .fmovDFrom64 [1], .pure .fmovHiDFrom64 [0, 1],
     .pure op args, .pure (.fpDataProc1 1#2 0#6) [0]]

private theorem saved_d_scalar_reads :
    (savedDReadCertifies 0x1e602908#32 (.fpDataProc2 1#2 2#4) [0, 4] &&
     savedDReadCertifies 0x1e692808#32 (.fpDataProc2 1#2 2#4) [4, 0] &&
     savedDReadCertifies 0x1e22c108#32 (.fpDataProc1 0#2 5#6) [0] &&
     savedDReadCertifies 0x5e61d908#32 (.intToFp true true true false 0) [0] &&
     savedDReadCertifies 0x7f78e508#32 (.intToFp true true true true 8) [0] &&
     savedDReadCertifies 0x5fc89008#32 (.fmulElem true 0#3) [4, 0]) = true := by decide +kernel

private theorem saved_d_read_requires_preserved_lane :
    (let lay := (fpHints []).layout
     match initFnBlockState lay (inputs []) with
     | none => false
     | some (st, _) =>
       (st.readFpVreg 8#5 false).isNone && (st.readFpVreg 16#5 true).isNone &&
       ({ st with dSaved := 0xfe#8 }.readFpVreg 8#5 true).isNone) = true := by decide +kernel

private def stackHints (args : List (Loc × Ty)) : FnHints :=
  { layout := { frameSize := 16, maxCalleeStack := 0, regions := [.alloca 0 0 16] }
    blockIns := [inputs args], retRegs := [(.gpr 0#5, .i64)] }

-- A low-word load from the private d8 save leaves the slot available for restoration.
private theorem saved_d_low_word :
    certifies [0xd10043ff#32, 0xfd0003e8#32, 0xb94003e0#32, 0xfd4003e8#32, 0x910043ff#32]
      { stackHints [] with layout := { frameSize := 16, maxCalleeStack := 0,
                                       regions := [.slot 0 0 8, .pad 8 8] } }
      [.undef64, .pure .trunc64to32 [0], .pure .zext32to64 [0]] = true := by decide +kernel

-- sub sp, sp, #16; add w0, wsp, #1; add x0, x0, #1; add sp, sp, #16
private theorem wsp_low_word :
    certifies [0xd10043ff#32, 0x110007e0#32, 0x91000400#32, 0x910043ff#32] (stackHints [])
      [.pure (.allocaAddr 0 0) [], .pure .trunc64to32 [0], .pure (.const32 1#32) [],
       .pure .add32 [1, 0], .pure .zext32to64 [0], .pure (.const64 1#64) [],
       .pure .add64 [1, 0]] = true := by decide +kernel

-- mov x1, sp; eor w0, w1, w0; add x0, x0, #1 inside the same frame.
private theorem stack_xor :
    certifies [0xd10043ff#32, 0x910003e1#32, 0x4a000020#32, 0x91000400#32, 0x910043ff#32]
      (stackHints [(.gpr 0#5, .i64)])
      [.pure (.allocaAddr 0 0) [], .pure .trunc64to32 [0], .pure .trunc64to32 [2],
       .pure .xor32 [1, 0], .pure .zext32to64 [0], .pure (.const64 1#64) [],
       .pure .add64 [1, 0]] = true := by decide +kernel

-- add w0, wsp, #1; ret, with no frame.
private theorem frameless_wsp :
    certifies [0x110007e0#32]
      { stackHints [] with layout := { frameSize := 0, maxCalleeStack := 0, regions := [] } }
      [.pure (.entrySp64 0 0) [], .pure .trunc64to32 [0], .pure (.const32 1#32) [], .pure .add32 [1, 0],
       .pure .zext32to64 [0]] = true := by decide +kernel

-- add/sub x1, sp, #16; sub w0, w1, w0; ret, with no frame.
private theorem stack_word_outside_frame :
    (let hints := { stackHints [(.gpr 0#5, .i64)] with
                     layout := { frameSize := 0, maxCalleeStack := 0, regions := [] } }
     let ops (off : Int) := [Op.pure (.entrySp64 0 off) [], .pure .trunc64to32 [0],
       .pure .trunc64to32 [2], .pure .sub32 [1, 0], .pure .zext32to64 [0]]
     certifies [0x910043e1#32, 0x4b000020#32] hints (ops 16) &&
     certifies [0xd10043e1#32, 0x4b000020#32] hints (ops (-16))) = true := by decide +kernel

-- Register-offset arithmetic can read SP itself or a stack address in a GPR.
private theorem stack_word_after_register_offset :
    (let layout : FrameLayout := { frameSize := 0, maxCalleeStack := 0, regions := [] }
     let lowWord : List Op := [.pure .trunc64to32 [0], .pure (.const32 1#32) [],
       .pure .add32 [1, 0], .pure .zext32to64 [0]]
     -- add x1, sp, x0; add w0, w1, #1
     certifies [0x8b2063e1#32, 0x11000420#32] { stackHints [(.gpr 0#5, .i64)] with layout }
       ([.pure (.entrySp64 0 0) [], .pure .add64 [0, 1]] ++ lowWord) &&
     -- mov x1, sp; sub x1, x1, x1, lsl #2; add w0, w1, #1
     certifies [0x910003e1#32, 0xcb010821#32, 0x11000420#32] { stackHints [] with layout }
       ([.pure (.entrySp64 0 0) [], .pure (.entrySp64 0 0) [], .pure (.shl64Imm 2) [0],
         .pure .sub64 [2, 0]] ++ lowWord) &&
     -- add x1, sp, #16; sub x1, sp, x1, sxtx #1; add w0, w1, #1
     certifies [0x910043e1#32, 0xcb21e7e1#32, 0x11000420#32] { stackHints [] with layout }
       ([.pure (.entrySp64 0 0) [], .pure (.entrySp64 0 16) [], .pure (.shl64Imm 1) [0],
         .pure .sub64 [2, 0]] ++ lowWord)) = true := by decide +kernel

private def framelessStackWord : List Op :=
  [.pure (.entrySp64 0 0) [], .pure .trunc64to32 [0], .pure .zext32to64 [0]]

-- mov x1, sp; DUP or INS from W1 (byte, halfword, or word).
private def stackWordSimd (word : BitVec 32) (q : Bool) (imm5 : BitVec 5)
    (insert : Bool) : Bool :=
  let args := if insert then [(.vreg 0#5, .v128)] else []
  let imm4 : BitVec 4 := if insert then 3#4 else 1#4
  let operands := if insert then [0, 3] else [0]
  certifies [0x910003e1#32, word] (fpHints args)
    (framelessStackWord ++ [.pure (.simdInsDup q false imm5 imm4) operands])

private theorem stack_word_simd :
    (stackWordSimd 0x4e010c20#32 true 1#5 false &&
     stackWordSimd 0x0e020c20#32 false 2#5 false &&
     stackWordSimd 0x4e040c20#32 true 4#5 false &&
     stackWordSimd 0x4e1f1c20#32 true 31#5 true &&
     stackWordSimd 0x4e1e1c20#32 true 30#5 true &&
     stackWordSimd 0x4e1c1c20#32 true 28#5 true) = true := by decide +kernel

-- mov x8, sp; and{s} x0, x8, #0xffffffff with no alloca. The ANDS case
-- then uses ADD to put the i64 return value at the head of the environment.
private theorem stack_word_logical_mask :
    (let hints := { stackHints [] with layout := { frameSize := 0, maxCalleeStack := 0, regions := [] } }
     let ops := framelessStackWord ++ [.pure (.const64 0xffffffff#64) [], .pure .and64 [1, 0]]
     certifies [0x910003e8#32, 0x92407d00#32] hints ops &&
     certifies [0x910003e8#32, 0xf2407d00#32, 0x91000400#32] hints
       (ops ++ [.pure .andFlags64 [2, 1], .pure (.const64 1#64) [], .pure .add64 [2, 0]])) = true := by
  decide +kernel

-- Frameless extensions, extracts, insertions and the optimized LSL alias.
private def stackWordBitfield (word : BitVec 32) (op : PureOp) : Bool :=
  let merge := match op with | .bfm64 .. => true | _ => false
  let args := if merge then [(.gpr 0#5, .i64)] else []
  let hints : FnHints :=
    { layout := { frameSize := 0, maxCalleeStack := 0, regions := [] }
      blockIns := [inputs args], retRegs := [(.gpr 0#5, .i64)] }
  let operands := if merge then [3, 0] else [0]
  certifies [0x910003e1#32, word] hints (framelessStackWord ++ [.pure op operands])

private theorem stack_word_bitfield :
    (stackWordBitfield 0x93401c20#32 (.sbfm64 0 7) &&
     stackWordBitfield 0x93403c20#32 (.sbfm64 0 15) &&
     stackWordBitfield 0x93407c20#32 (.sbfm64 0 31) &&
     stackWordBitfield 0xd3407c20#32 (.ubfm64 0 31) &&
     stackWordBitfield 0xd3497c20#32 (.ubfm64 9 31) &&
     stackWordBitfield 0x93745020#32 (.sbfm64 52 20) &&
     stackWordBitfield 0xd3607c20#32 (.shl64Imm 32) &&
     stackWordBitfield 0xb3745420#32 (.bfm64 52 21) &&
     stackWordBitfield 0xb3417c20#32 (.bfm64 1 31)) = true := by decide +kernel

-- mov x1, sp; add x0, x0, w1, <extend> #<shift>.
private def stackWordExtend (word : BitVec 32) (ext : PureOp) (shift : Nat) : Bool :=
  let hints : FnHints :=
    { layout := { frameSize := 0, maxCalleeStack := 0, regions := [] }
      blockIns := [inputs [(.gpr 0#5, .i64)]], retRegs := [(.gpr 0#5, .i64)] }
  let ops := framelessStackWord ++ [.pure ext [0]] ++
    (if shift == 0 then [] else [.pure (.shl64Imm shift) [0]])
  certifies [0x910003e1#32, word] hints (ops ++ [.pure .add64 [ops.length, 0]])

private theorem stack_word_extend :
    (stackWordExtend 0x8b210000#32 .zext8to64 0 &&
     stackWordExtend 0x8b212400#32 .zext16to64 1 &&
     stackWordExtend 0x8b218800#32 .sext8to64 2 &&
     stackWordExtend 0x8b21b000#32 .sext16to64 4) = true := by decide +kernel

-- WSP addresses the private d8 save. The restore still consumes the private slot.
private theorem saved_d_wsp :
    certifies [0xd10043ff#32, 0xfd0003e8#32, 0x110007e0#32, 0xfd4003e8#32, 0x910043ff#32]
      { stackHints [] with layout := { frameSize := 16, maxCalleeStack := 0,
                                       regions := [.slot 0 0 8, .pad 8 8] } }
      [.pure (.entrySp64 0 (-16)) [], .pure .trunc64to32 [0], .pure (.const32 1#32) [], .pure .add32 [1, 0],
       .pure .zext32to64 [0]] = true := by decide +kernel

-- mov x1, sp; str w1, [sp, #8]; ldr w0, [sp, #8], using only a private word slot.
private theorem stack_word_store :
    certifies [0xd10043ff#32, 0x910003e1#32, 0xb9000be1#32, 0xb9400be0#32, 0x910043ff#32]
      { stackHints [] with layout := { frameSize := 16, maxCalleeStack := 0,
                                       regions := [.pad 0 8, .slot 0 8 8] } }
      [.pure (.entrySp64 0 (-16)) [], .pure .trunc64to32 [0], .pure .zext32to64 [0]] = true := by decide +kernel

-- Spill X1 before reading its low word with LDR W0. The slot holds either
-- the symbolic entry SP or the zero-extended result of ADD W1, WSP, #1.
private theorem stack_word_reload :
    (let hints := { stackHints [] with layout := { frameSize := 16, maxCalleeStack := 0,
                                                   regions := [.pad 0 8, .slot 0 8 8] } }
     let spill := [0xd10043ff#32, 0xf90007e1#32, 0xb9400be0#32, 0x910043ff#32]
     let computed : List Op :=
       [.pure (.entrySp64 0 0) [], .pure .trunc64to32 [0], .pure (.const32 1#32) [],
        .pure .add32 [1, 0], .pure .zext32to64 [0], .pure .trunc64to32 [0], .pure .zext32to64 [0]]
     certifies (0x910003e1#32 :: spill) hints framelessStackWord &&
     certifies (0x110007e1#32 :: spill) hints computed &&
     -- LDUR W0 followed by LDR X1 and ADD X0, X0, X1 still sees the full spill.
     certifies [0x110007e1#32, 0xd10043ff#32, 0xf90007e1#32, 0xb84083e0#32,
                0xf94007e1#32, 0x8b010000#32, 0x910043ff#32] hints
       (computed ++ [.pure .add64 [0, 2]])) = true := by decide +kernel

-- mov x1, sp; cbz w1, +12 (or tbz w1, #3, +12), then restore SP in each successor.
private def stackWordBranchCertifies (branch : BitVec 32) (cond : Cond) (ops : List Op) :
    Bool := Id.run do
  let words := [0xd10043ff#32, 0x910003e1#32, branch, 0x910043ff#32,
                0xd65f03c0#32, 0x910043ff#32, 0xd65f03c0#32]
  let atom : CodeAtom :=
    { id := { unit := "scalar_fp_test", idx := 0 }, debugName := ".text.fixture"
      bytes := words.flatMap AsmCore.leBytes32, relocs := [] }
  let some [subSp, movSp, cbz, addSp, ret, _, _] := words.mapM Arm64.decode | return false
  let cfg : FnMachCFG :=
    { entry := 0
      blocks := [{ startOff := 0, insts := [{ inst := subSp }, { inst := movSp }]
                   term := some { inst := cbz } },
                 { startOff := 12, insts := [{ inst := addSp }], term := some { inst := ret } },
                 { startOff := 20, insts := [{ inst := addSp }], term := some { inst := ret } }] }
  let entry := inputs []
  let exit := { entry with spOff := -16 }
  let hints : FnHints :=
    { layout := { frameSize := 16, maxCalleeStack := 0, regions := [.pad 0 16] }
      blockIns := [entry, exit, exit] }
  let retBlock : BasicBlock := { params := [], ops := [], term := .ret [] }
  let fn : IRFn :=
    { entry := 0, params := [], retTys := [], allocas := []
      blocks := [{ params := [], ops, term := .condBr cond 2 [] 1 [] }, retBlock, retBlock] }
  return checkFnDecompiled atom cfg hints fn

private theorem stack_word_branch :
    (stackWordBranchCertifies 0x34000061#32 (.eqZero32 0) [.pure (.entrySp64 0 (-16)) [], .pure .trunc64to32 [0]] &&
     stackWordBranchCertifies 0x36180061#32 (.bitZero64 0 3)
       [.pure (.entrySp64 0 (-16)) [], .pure .trunc64to32 [0], .pure .zext32to64 [0]]) = true := by decide +kernel

-- mov x1, sp; cbz w0, +8; add w1, w1, #1; sub w0, w1, w0; ret
-- The join takes X1 at full width on both paths. Only the fallthrough writes W1.
private def stackWordJoinCertifies : Bool := Id.run do
  let words := [0x910003e1#32, 0x34000040#32, 0x11000421#32, 0x4b000020#32, 0xd65f03c0#32]
  let atom : CodeAtom :=
    { id := { unit := "scalar_fp_test", idx := 0 }, debugName := ".text.fixture"
      bytes := words.flatMap AsmCore.leBytes32, relocs := [] }
  let some [movSp, cbz, add, sub, ret] := words.mapM Arm64.decode | return false
  let cfg : FnMachCFG :=
    { blocks := [{ startOff := 0, insts := [{ inst := movSp }], term := some { inst := cbz } },
                 { startOff := 8, insts := [{ inst := add }] },
                 { startOff := 12, insts := [{ inst := sub }], term := some { inst := ret } }] }
  let entry := inputs [(.gpr 0#5, .i64)]
  let fallthrough := { entry with symLocs := (.gpr 1#5, .entrySp 0) :: entry.symLocs }
  let join := inputs [(.gpr 1#5, .i64), (.gpr 0#5, .i64)]
  let hints : FnHints :=
    { layout := { frameSize := 0, maxCalleeStack := 0, regions := [] }
      blockIns := [entry, fallthrough, join], retRegs := [(.gpr 0#5, .i64)] }
  let fn : IRFn :=
    { entry := 0, params := [.i64], retTys := [.i64], allocas := []
      blocks := [
        { params := [.i64], ops := [.pure .trunc64to32 [0], .pure (.entrySp64 0 0) []]
          term := .condBr (.eqZero32 1) 2 [0, 2] 1 [2] },
        { params := [.i64]
          ops := [.pure (.entrySp64 0 0) [], .pure .trunc64to32 [0], .pure (.const32 1#32) [],
                  .pure .add32 [1, 0], .pure .zext32to64 [0]]
          term := .jump 2 [0, 5] },
        { params := [.i64, .i64]
          ops := [.pure .trunc64to32 [1], .pure .trunc64to32 [1], .pure .sub32 [1, 0],
                  .pure .zext32to64 [0]]
          term := .ret [0] }] }
  return checkFnDecompiled atom cfg hints fn

private theorem stack_word_join : stackWordJoinCertifies = true := by decide +kernel

-- Store the entry SP as data with both pre- and post-indexed addressing.
-- The two stores access the alloca at SP - 16 and bracket a low-word reload.
private theorem stack_spill_writeback :
    certifies [0x910003e1#32, 0xf81f0fe1#32, 0xb94003e0#32, 0xf80107e1#32]
      { stackHints [] with layout := { frameSize := 16, maxCalleeStack := 0,
                                       regions := [.alloca 0 0 8, .pad 8 8] } }
      [.pure (.allocaAddr 0 0) [], .pure (.entrySp64 1 0) [], .store .X64 1 0,
       .pure (.allocaAddr 0 0) [], .load .W32 false false 0,
       .pure (.allocaAddr 0 0) [], .pure (.entrySp64 1 0) [], .store .X64 1 0,
       .pure .zext32to64 [2]] = true := by decide +kernel

-- Spill the entry SP, conditionally overwrite the slot with X1 or W1 after
-- adding one to W1, then load W0. A word store retains the original high bytes.
private def stackSpillJoinCertifies (wordStore : Bool) : Bool := Id.run do
  let store := if wordStore then 0xb90003e1#32 else 0xf90003e1#32
  let words := [0x910003e1#32, 0xd10043ff#32, 0xf90003e1#32, 0x34000060#32,
                0x11000421#32, store, 0xb94003e0#32, 0x910043ff#32, 0xd65f03c0#32]
  let atom : CodeAtom :=
    { id := { unit := "scalar_fp_test", idx := 0 }, debugName := ".text.fixture"
      bytes := words.flatMap AsmCore.leBytes32, relocs := [] }
  let some [movSp, sub, spill, cbz, add, overwrite, load, restore, ret] := words.mapM Arm64.decode
    | return false
  let cfg : FnMachCFG :=
    { blocks := [
        { startOff := 0, insts := [{ inst := movSp }, { inst := sub }, { inst := spill }]
          term := some { inst := cbz } },
        { startOff := 16, insts := [{ inst := add }, { inst := overwrite }] },
        { startOff := 24, insts := [{ inst := load }, { inst := restore }]
          term := some { inst := ret } }] }
  let region := if wordStore then FrameRegion.alloca 0 0 8 else FrameRegion.slot 0 0 8
  let entry := inputs [(.gpr 0#5, .i64)]
  let fallthrough :=
    { inputs [] with spOff := -16, symLocs := (.gpr 1#5, .entrySp 0) :: entry.symLocs }
  let join := { inputs (if wordStore then [] else [(.slot 0, .i64)]) with spOff := -16 }
  let hints : FnHints :=
    { layout := { frameSize := 16, maxCalleeStack := 0, regions := [region, .pad 8 8] }
      blockIns := [entry, fallthrough, join], retRegs := [(.gpr 0#5, .i64)] }
  let value := Op.pure (.entrySp64 (if wordStore then 1 else 0) 0) []
  let addr := Op.pure (.allocaAddr 0 0) []
  let incr := [value, .pure .trunc64to32 [0], .pure (.const32 1#32) [], .pure .add32 [1, 0]]
  let blocks : List BasicBlock := if wordStore then [
      { params := [.i64], ops := [addr, value, .store .X64 1 0, .pure .trunc64to32 [2]]
        term := .condBr (.eqZero32 0) 2 [] 1 [] },
      { params := [], ops := incr ++ [addr, .store .W32 0 1], term := .jump 2 [] },
      { params := [], ops := [addr, .load .W32 false false 0, .pure .zext32to64 [0]]
        term := .ret [0] }]
    else [
      { params := [.i64], ops := [.pure .trunc64to32 [0], value]
        term := .condBr (.eqZero32 1) 2 [0] 1 [] },
      { params := [], ops := incr ++ [.pure .zext32to64 [0]], term := .jump 2 [0] },
      { params := [.i64], ops := [.pure .trunc64to32 [0], .pure .zext32to64 [0]]
        term := .ret [0] }]
  let fn : IRFn :=
    { entry := 0, params := [.i64], retTys := [.i64], allocas := hints.layout.allocaSizes, blocks }
  return checkFnDecompiled atom cfg hints fn

private theorem stack_spill_join :
    (stackSpillJoinCertifies false && stackSpillJoinCertifies true) = true := by decide +kernel

-- The tag selects whether the call observes a double. One predecessor
-- passes the conversion and the other passes an undefined vector.
private def variadicJoinCertifies : Bool := Id.run do
  let words := [0xa9bf7bfd#32, 0x34000080#32, 0x1e620000#32, 0xd2800020#32,
                0x14000002#32, 0xd2800000#32, 0x94000000#32, 0xa8c17bfd#32, 0xd65f03c0#32]
  let target : TargetRef := .sym "variadic_log" false
  let atom : CodeAtom :=
    { id := { unit := "scalar_fp_test", idx := 0 }, debugName := ".text.fixture"
      bytes := words.flatMap AsmCore.leBytes32
      relocs := [{ offset := 24, kind := .call26, target, addend := 0 }] }
  let some [save, cbz, conv, one, br, zero, call, restore, ret] := words.mapM Arm64.decode
    | return false
  let cfg : FnMachCFG :=
    { symSigs := [(target, 1, 1)], symSimdSigs := [(0, 1, 0)]
      blocks := [
        { startOff := 0, insts := [{ inst := save }], term := some { inst := cbz } },
        { startOff := 8, insts := [{ inst := conv }, { inst := one }], term := some { inst := br } },
        { startOff := 20, insts := [{ inst := zero }] },
        { startOff := 24
          insts := [{ inst := call, reloc := .call26 0 target 1 1 0#8 0 1 0 }, { inst := restore }]
          term := some { inst := ret } }] }
  let x0 : Loc × Ty := (.gpr 0#5, .i64)
  let v0 : Loc × Ty := (.vreg 0#5, .v128)
  let entry := inputs [x0]
  let saved := entry.symLocs.filter (fun p => p.1 != .gpr 29#5 && p.1 != .gpr 30#5)
  let framed :=
    { entry with spOff := -16
                 symLocs := saved ++ [(.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30)] }
  let hints : FnHints :=
    { layout := { frameSize := 16, maxCalleeStack := 0, regions := [.slot 0 0 8, .slot 1 8 8] }
      blockIns := [entry, framed, { framed with ssaLocs := [] }, { framed with ssaLocs := [x0, v0] }]
      retRegs := [(.gpr 0#5, .i64)] }
  let fn : IRFn :=
    { entry := 0, params := [.i64], retTys := [.i64], allocas := []
      blocks := [
        { params := [.i64], ops := [.pure .trunc64to32 [0]]
          term := .condBr (.eqZero32 0) 2 [] 1 [1] },
        { params := [.i64]
          ops := [.pure .trunc64to32 [0], .pure (.intToFp false false true false 0) [0],
                  .pure (.const64 1#64) []]
          term := .jump 3 [0, 1] },
        { params := [], ops := [.pure (.const64 0#64) [], .undef64, .undef64,
                                 .pure .fmovDFrom64 [1], .pure .fmovHiDFrom64 [0, 1]]
          term := .jump 3 [4, 0] },
        { params := [.i64, .v128], ops := [.call 0 [1, 0] 1], term := .ret [0] }] }
  return checkFnDecompiled atom cfg hints fn

private theorem variadic_fp_join : variadicJoinCertifies = true := by decide +kernel

-- Exercise the same fast proof path as --emit-pure. The first conversion
-- widens an i32 payload and the second takes the low word of a SIMD value.
open VDec.Extract in
private theorem extract_conversions (symAddr : SymId → BitVec 64) (x : BitVec 64) :
    (evalPureOps symAddr []
      [.pure .trunc64to32 [0], .pure (.intToFp false false false false 0) [0],
       .pure (.intToFp true false false true 8) [0], .pure .fmov32FromS [0],
       .pure .zext32to64 [0]] [.i64 x]).bind (fun env => some (envGetList env [0])) =
    some [.i64 (let w := x.truncate 32
                let s := evalIntToFpVal false false false 0 (w.zeroExtend 64)
                let t := evalIntToFpVal false false true 8 (s.truncate 64)
                (t.truncate 32).zeroExtend 64)] := by
  ir_pure_blk_ops
  ir_pure_blk_ret

private theorem fp_steps (onExit : ProcessOutcome → Prop) (cfg : CallCfg)
    (ab : AllocaId → BitVec 64) (x : BitVec 64) (y : BitVec 128) :
    emp ⊢ VDec.V2.wpOps onExit cfg ab
      [.pure (.intToFp false true false true 8) [0], .pure (.fpDataProc1 0#2 5#6) [0],
       .pure (.fmulElem true 1#3) [0, 3], .pure (.fpDataProc2 1#2 1#4) [0, 1]]
      [.i64 x, .v128 y] (fun env =>
        let d := evalFpDataProc1Val 0#2 5#6 (evalIntToFpVal true false true 8 x)
        ⌜env.head? = some (.v128 (evalFpDataProc2Val 1#2 1#4 (evalFmulElem true 1#3 d y).1 d))⌝) := by
  ipm enter
  wp_step
  wp_steps
  ipm goal pure
  rfl

private theorem stack_word_steps (onExit : ProcessOutcome → Prop) (cfg : CallCfg)
    (ab : AllocaId → BitVec 64) :
    emp ⊢ VDec.V2.wpOps onExit cfg ab
      [.pure (.entrySp64 1 (-16)) [], .pure .trunc64to32 [0], .pure .zext32to64 [0]] []
      (fun env => ⌜env.head? = some (.i64 (((ab 1 + BitVec.ofInt 64 (-16)).truncate 32).zeroExtend 64))⌝) := by
  ipm enter
  wp_step
  wp_steps
  ipm goal pure
  rfl

end VDec.Testing.ScalarFp
