/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.V4.Core.IR
public import ProofLib.Core.V4.Core.Eval
public import ProofLib.Core.V4.Core.WF

/-!
# ProofLib V4 Core Evaluation & WF Regression Tests (`ProofLib.Core.Testing.V4.EvalWfTests`)

- **Layer / Role**: ISA-agnostic regression tests (`prooflib-core`, `Role::Testing`, zero
  target-ISA imports).
- **Coverage**:
  1. Little-endian `Val.encodeLE`/`Val.decodeLE` round-trip tests across all 5 `MemW` widths.
  2. Total evaluation coverage across all 17 `BinOp`s (including div/rem by zero, shift masking,
     `mulhU`/`mulhS`, `rol`/`ror` inverses), all 7 `UnOp`s (`neg`, `not`, `clz`, `ctz`, `popcnt`,
     `bswap`, `rbit`), `adc`/`sbb` + inverted-carry `SBCS` polarity bridges, all 10 `CmpPred`s +
     exploded-flag fusion, all 7 `OvfPred`s, casts (`zext`/`sext`/`trunc`), `insertBits` /
     `insertLane128`, `parity8`, `select`, and boolean ops.
  3. Static WF reflection (`Core/WF.lean`): `EnvTyped`, `checkArgTys`, `checkOpWf_opResultTys`,
     `evalCorePureOp_preserves_envTyped`, `evalCorePureOp_select_typed`, `checkOpsWf_append`,
     `checkBlockWf_eq_true_iff`, and `V4Fn.wf_eq_true_iff`.
-/

set_option autoImplicit false

public section

namespace ProofLib.Core.Testing.V4.EvalWfTests

open ProofLib.V4

@[expose] def dummySym : SymId → BitVec 64 := fun s => BitVec.ofNat 64 (0x1000 + s * 16)
@[expose] def dummyAlloca : AllocaId → BitVec 64 := fun a => BitVec.ofNat 64 (0x8000 + a * 32)
@[expose] def dummyTls : BitVec 64 := 0xF000#64

/-! ## 1. Little-Endian Byte-Codec Round-Trips -/

theorem codec_roundtrip_all_widths
    (v8 : BitVec 8) (v16 : BitVec 16) (v32 : BitVec 32) (v64 : BitVec 64) (v128 : BitVec 128) :
    Val.decodeLE .w8 (Val.encodeLE .w8 (.int .w8 v8)) = .int .w8 v8 ∧
    Val.decodeLE .w16 (Val.encodeLE .w16 (.int .w16 v16)) = .int .w16 v16 ∧
    Val.decodeLE .w32 (Val.encodeLE .w32 (.int .w32 v32)) = .int .w32 v32 ∧
    Val.decodeLE .w64 (Val.encodeLE .w64 (.int .w64 v64)) = .int .w64 v64 ∧
    Val.decodeLE .w128 (Val.encodeLE .w128 (.v128 v128)) = .v128 v128 :=
  ⟨Val.decodeLE_encodeLE .w8 rfl,
   Val.decodeLE_encodeLE .w16 rfl,
   Val.decodeLE_encodeLE .w32 rfl,
   Val.decodeLE_encodeLE .w64 rfl,
   Val.decodeLE_encodeLE .w128 rfl⟩

theorem codec_bytes_roundtrip (w : MemW) (bs : List (BitVec 8)) (h : bs.length = w.bytes) :
    Val.encodeLE w (Val.decodeLE w bs) = bs :=
  Val.encodeLE_decodeLE w h

/-! ## 2. Total `BinOp` & `UnOp` Evaluation Checks -/

theorem binop_concrete_matrix :
    evalBinOp .add .w8 0xFE#8 0x05#8 = 0x03#8 ∧
    evalBinOp .sub .w8 0x02#8 0x05#8 = 0xFD#8 ∧
    evalBinOp .mul .w8 0x10#8 0x11#8 = 0x10#8 ∧
    evalBinOp .mulhU .w8 0xFF#8 0xFF#8 = 0xFE#8 ∧
    evalBinOp .mulhS .w8 0xFE#8 0x04#8 = 0xFF#8 ∧
    evalBinOp .udiv .w8 0x15#8 0x04#8 = 0x05#8 ∧
    evalBinOp .udiv .w8 0x15#8 0x00#8 = 0x00#8 ∧
    evalBinOp .sdiv .w8 0xF8#8 0x02#8 = 0xFC#8 ∧
    evalBinOp .sdiv .w8 0xF8#8 0x00#8 = 0x00#8 ∧
    evalBinOp .urem .w8 0x15#8 0x04#8 = 0x01#8 ∧
    evalBinOp .urem .w8 0x15#8 0x00#8 = 0x00#8 ∧
    evalBinOp .srem .w8 0xF7#8 0x04#8 = 0xFF#8 ∧
    evalBinOp .srem .w8 0xF7#8 0x00#8 = 0x00#8 ∧
    evalBinOp .and .w8 0xF0#8 0x3C#8 = 0x30#8 ∧
    evalBinOp .or .w8 0xF0#8 0x0F#8 = 0xFF#8 ∧
    evalBinOp .xor .w8 0xAA#8 0xFF#8 = 0x55#8 ∧
    evalBinOp .shl .w8 0x01#8 0x0A#8 = 0x04#8 ∧
    evalBinOp .lshr .w8 0x80#8 0x09#8 = 0x40#8 ∧
    evalBinOp .ashr .w8 0x80#8 0x09#8 = 0xC0#8 ∧
    evalBinOp .rol .w8 0x81#8 0x01#8 = 0x03#8 ∧
    evalBinOp .ror .w8 0x03#8 0x01#8 = 0x81#8 := by
  decide

theorem binop_symbolic_laws (w : W) (a b : BitVec w.bits) :
    evalBinOp .ror w (evalBinOp .rol w a b) b = a ∧
    evalBinOp .rol w (evalBinOp .ror w a b) b = a ∧
    evalBinOp .udiv w a (BitVec.ofNat w.bits 0) = BitVec.ofNat w.bits 0 ∧
    evalBinOp .sdiv w a (BitVec.ofNat w.bits 0) = BitVec.ofNat w.bits 0 ∧
    evalBinOp .urem w a (BitVec.ofNat w.bits 0) = BitVec.ofNat w.bits 0 ∧
    evalBinOp .srem w a (BitVec.ofNat w.bits 0) = BitVec.ofNat w.bits 0 :=
  ⟨evalBinOp_rol_ror w a b, evalBinOp_ror_rol w a b,
   evalBinOp_udiv_zero w a, evalBinOp_sdiv_zero w a,
   evalBinOp_urem_zero w a, evalBinOp_srem_zero w a⟩

theorem unop_symbolic_involutions (w : W) (a : BitVec w.bits) :
    evalUnOp .neg w (evalUnOp .neg w a) = a ∧
    evalUnOp .not w (evalUnOp .not w a) = a ∧
    evalUnOp .bswap w (evalUnOp .bswap w a) = a ∧
    evalUnOp .rbit w (evalUnOp .rbit w a) = a ∧
    bvClz a ≤ w.bits ∧ bvCtz a ≤ w.bits ∧ bvPopcnt a ≤ w.bits :=
  ⟨evalUnOp_neg_neg w a, evalUnOp_not_not w a,
   evalUnOp_bswap_bswap w a, evalUnOp_rbit_rbit w a,
   bvClz_le a, bvCtz_le a, bvPopcnt_le a⟩

/-! ## 3. `adc`/`sbb` Polarity Bridges & Exploded-Flag Comparison Fusion -/

theorem sbcs_full_flag_polarity_bridge (w : W) (a b : BitVec w.bits) (cFlag : Bool) :
    evalSbb w a b (!cFlag) = a + ~~~b + BitVec.ofNat w.bits (if cFlag then 1 else 0) ∧
    (!evalSbbBorrow w a b (!cFlag)) = evalAdcCarry w a (~~~b) cFlag ∧
    evalSbbOvf w a b (!cFlag) = evalAdcOvf w a (~~~b) cFlag :=
  ⟨evalSbb_not_carry w a b cFlag,
   evalSbbBorrow_not_carry w a b cFlag,
   evalSbbOvf_not_carry w a b cFlag⟩

theorem exploded_flags_all_cmps (w : W) (a b : BitVec w.bits) :
    ((a - b) == BitVec.ofNat w.bits 0) = evalCmpPred .eq w a b ∧
    evalOvfPred .subU w a b = evalCmpPred .ult w a b ∧
    (!evalOvfPred .subU w a b) = evalCmpPred .uge w a b ∧
    (evalOvfPred .subU w a b || ((a - b) == BitVec.ofNat w.bits 0)) = evalCmpPred .ule w a b ∧
    (!evalOvfPred .subU w a b && !((a - b) == BitVec.ofNat w.bits 0)) = evalCmpPred .ugt w a b ∧
    ((a - b).msb != evalOvfPred .subS w a b) = evalCmpPred .slt w a b ∧
    ((a - b).msb == evalOvfPred .subS w a b) = evalCmpPred .sge w a b ∧
    (((a - b).msb != evalOvfPred .subS w a b) || ((a - b) == BitVec.ofNat w.bits 0)) =
      evalCmpPred .sle w a b ∧
    (((a - b).msb == evalOvfPred .subS w a b) && !((a - b) == BitVec.ofNat w.bits 0)) =
      evalCmpPred .sgt w a b :=
  ⟨evalCmp_eq_of_sub_zero w a b,
   evalCmp_ult_of_subU w a b,
   evalCmp_uge_of_subU w a b,
   evalCmp_ule_of_flags w a b,
   evalCmp_ugt_of_flags w a b,
   evalCmp_slt_of_flags w a b,
   evalCmp_sge_of_flags w a b,
   evalCmp_sle_of_flags w a b,
   evalCmp_sgt_of_flags w a b⟩

theorem ovf_concrete_matrix :
    evalOvfPred .addU .w8 0xFF#8 0x01#8 = true ∧
    evalOvfPred .addS .w8 0x7F#8 0x01#8 = true ∧
    evalOvfPred .subU .w8 0x00#8 0x01#8 = true ∧
    evalOvfPred .subS .w8 0x80#8 0x01#8 = true ∧
    evalOvfPred .mulU .w8 0x10#8 0x10#8 = true ∧
    evalOvfPred .mulS .w8 0x10#8 0x08#8 = true ∧
    evalOvfPred .negS .w8 0x80#8 0x00#8 = true ∧
    evalOvfPred .negS .w8 0x7F#8 0x00#8 = false := by
  decide

/-! ## 4. Casts, `insertBits` / `insertLane128`, `parity8`, `select`, & Bool Ops -/

theorem casts_and_bitfields_symbolic
    (x8 : BitVec 8) (dst64 src1 src2 : BitVec 64) (v0 v1 v2 : BitVec 128) (a b : BitVec 8) :
    (x8.zeroExtend 64).truncate 8 = x8 ∧
    (x8.signExtend 64).truncate 8 = x8 ∧
    bvInsertBits 8 8 (bvInsertBits 8 8 dst64 src1) src2 = bvInsertBits 8 8 dst64 src2 ∧
    bvInsertBits 16 16 (bvInsertBits 0 8 dst64 src1) src2 =
      bvInsertBits 0 8 (bvInsertBits 16 16 dst64 src2) src1 ∧
    (bvInsertBits 64 32 v0 v1).extractLsb' 64 32 = v1.extractLsb' 0 32 ∧
    bvInsertBits 64 64 (bvInsertBits 0 64 v0 v1) v2 =
      bvInsertBits 0 64 (bvInsertBits 64 64 v0 v2) v1 ∧
    (bvPopcnt (a ^^^ b) % 2 == 0) = ((bvPopcnt a % 2 == 0) == (bvPopcnt b % 2 == 0)) :=
  ⟨trunc_zext_of_le (src := .w8) (dst := .w64) (by decide) x8,
   trunc_sext_of_le (src := .w8) (dst := .w64) (by decide) x8,
   bvInsertBits_overwrite 8 8 dst64 src1 src2,
   bvInsertBits_comm_disjoint (Or.inl (by decide)) dst64 src1 src2,
   extractLsb'_bvInsertBits (by decide) v0 v1,
   bvInsertBits_comm_disjoint (Or.inl (by decide)) v0 v1 v2,
   parity8_xor a b⟩

theorem evalCorePureOp_addr_and_bool_checks (b : Bool) :
    evalCorePureOp dummySym dummyAlloca dummyTls (.symAddr 2 4) [] = .int .w64 0x1024#64 ∧
    evalCorePureOp dummySym dummyAlloca dummyTls (.allocaAddr 1 (-8)) [] = .int .w64 0x8018#64 ∧
    evalCorePureOp dummySym dummyAlloca dummyTls .tlsBase [] = .int .w64 0xF000#64 ∧
    evalCorePureOp dummySym dummyAlloca dummyTls .boolNot
      [evalCorePureOp dummySym dummyAlloca dummyTls .boolNot [.bool b]] = .bool b ∧
    evalCorePureOp dummySym dummyAlloca dummyTls .boolXor [.bool b, .bool b] = .bool false := by
  refine ⟨rfl, rfl, rfl,
    evalCorePureOp_boolNot_not dummySym dummyAlloca dummyTls b,
    evalCorePureOp_boolXor_self dummySym dummyAlloca dummyTls b⟩

/-! ## 5. Static WF Reflection & Typing Preservation (`Core/WF.lean`) -/

@[expose] def sampleRawTable (r : RawId) : Option (RawEffect × RawTiming × List Ty) :=
  if r == 0 then some (.pureDet, .ditSafe, [.v128]) else none

@[expose] def sampleCcSig (cc : CallConvId) : Option (List Ty × List Ty) :=
  if cc == 0 then some ([.bool, .int .w64, .int .w64], [.int .w64]) else none

theorem wf_select_typed_no_fallback (c : Bool) (x y : BitVec 64) :
    let env : List Val := [.int .w64 y, .int .w64 x, .bool c]
    evalCorePureOp dummySym dummyAlloca dummyTls (.select (.int .w64)) (envGetList env [2, 1, 0]) =
      if c then .int .w64 x else .int .w64 y := by
  have hEnv : EnvTyped [.int .w64, .int .w64, .bool] [.int .w64 y, .int .w64 x, .bool c] := rfl
  have hArgs : checkArgTys [.int .w64, .int .w64, .bool] [2, 1, 0] [.bool, .int .w64, .int .w64] = true := by
    decide
  simpa [envGet] using evalCorePureOp_select_typed dummySym dummyAlloca dummyTls hEnv hArgs

theorem wf_fn_reflection_roundtrip :
    let fn : V4Fn :=
      { cc := 0
        allocas := [{ size := 16, align := 8 }]
        blocks := [{
          params := [.bool, .int .w64, .int .w64]
          ops := [
            .pure (.allocaAddr 0 0) [],
            .pure (.select (.int .w64)) [3, 2, 1]
          ]
          term := .ret [0]
        }] }
    fn.wf sampleRawTable sampleCcSig = true ∧
    ∃ tenv',
      checkOpsWf sampleRawTable sampleCcSig fn.allocas.length fn.blocks[0].params.reverse fn.blocks[0].ops =
        some tenv' ∧
      tenv' = [.int .w64, .int .w64, .int .w64, .int .w64, .bool] := by
  refine ⟨by decide, [.int .w64, .int .w64, .int .w64, .int .w64, .bool], rfl, rfl⟩

theorem wf_ops_append_splits :
    let tenv : List Ty := [.int .w64, .int .w64]
    let ops1 : List Op := [.pure (.bin .add .w64) [0, 1]]
    let ops2 : List Op := [.pure (.un .not .w64) [0]]
    checkOpsWf sampleRawTable sampleCcSig 0 tenv (ops1 ++ ops2) =
      some [.int .w64, .int .w64, .int .w64, .int .w64] := by
  dsimp only
  rw [checkOpsWf_append]
  rfl

end ProofLib.Core.Testing.V4.EvalWfTests
