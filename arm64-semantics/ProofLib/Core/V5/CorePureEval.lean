/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public meta import Lean
public import ProofLib.Core.V4.Core.Eval

/-!
# Shared Kernel-Safe `CorePureOp` Evaluator, `V4EvalBase` MetaM Spine, & BV/Flag Algebra

- **Layer / Role**: ISA-agnostic verification core (`prooflib-core`, `Role::Proof`, ZERO `Arm64`
  imports, ZERO TCB edits).
- **Exports**:
  1. **Environment, `Val`, & `normStoreVal` lemmas**: `envGet_*`, `envGetList_*`, `val_as64_int`,
     `val_asBool_bool`, `normStoreVal`, and `normStoreVal_{w8,w16,w32,w64,w128}`.
  2. **Complete parametric `evalCorePureOp_*` rewrite lemmas**: covering every `CorePureOp`
     constructor (including explicit `.cmp .{eq,ne,ult,ule,ugt,uge,slt,sle,sgt,sge}` lemmas so
     `> 2^32` `BitVec 64` literals NEVER trigger kernel reduction or `mkEqRefl` blowup).
  3. **Canonical Pointer, Bitfield, Cast, & AArch64 Exploded-Flag Algebra**: affine offset folding
     (including negative `BitVec.ofInt 64` offsets), ADRP+ADD page cancellation (`bv64_page_add_off`),
     `bv_trunc_zext_*`, `cmp_{sub_eq_zero,hi,ls,lt_signed,...}_iff`, and `ite_{true,false}_branch`.
  4. **Shared `V4EvalBase` MetaM Spine & `evalCorePureOpSafe` (`evalV5PureDefEq`)**:
     single kernel-safe proof-producing pure-op evaluator shared across both ProofLib V5 tiers.
-/

set_option autoImplicit false

public section

namespace ProofLib.Core.V5

open ProofLib.V4

/-! ## 1. Environment, `Val`, & `normStoreVal` Convenience Lemmas -/

theorem envGet_zero (v : Val) (env : List Val) : envGet (v :: env) 0 = v := rfl
theorem envGet_succ (v : Val) (env : List Val) (n : Nat) : envGet (v :: env) (n + 1) = envGet env n := rfl
theorem envGet_append_nil (env : List Val) (n : Nat) : envGet ([] ++ env) n = envGet env n := rfl
theorem envGet_append_cons_zero (v : Val) (xs env : List Val) : envGet ((v :: xs) ++ env) 0 = v := rfl
theorem envGet_append_cons_succ (v : Val) (xs env : List Val) (n : Nat) :
    envGet ((v :: xs) ++ env) (n + 1) = envGet (xs ++ env) n := rfl
theorem envGetList_nil (env : List Val) : envGetList env [] = [] := rfl
theorem envGetList_cons (env : List Val) (v : VarId) (vs : List VarId) :
    envGetList env (v :: vs) = envGet env v :: envGetList env vs := rfl

theorem val_as64_int (x : BitVec 64) : (Val.int .w64 x).as64 = x := rfl
theorem val_asBool_bool (b : Bool) : (Val.bool b).asBool = b := rfl
theorem envGet_zero_asBool (b : Bool) (rest : List Val) : (envGet (.bool b :: rest) 0).asBool = b := rfl

/-- Normalize a stored value `v` to exact width `w`. -/
@[expose] def normStoreVal (w : MemW) (v : Val) : Val :=
  Val.decodeLE w (Val.encodeLE w v)

theorem normStoreVal_ty (w : MemW) (v : Val) : (normStoreVal w v).ty = w.toTy :=
  Val.decodeLE_ty w (Val.encodeLE w v)
theorem encodeLE_normStoreVal (w : MemW) (v : Val) :
    Val.encodeLE w (normStoreVal w v) = Val.encodeLE w v :=
  Val.encodeLE_decodeLE w (Val.encodeLE_length w v)
theorem normStoreVal_w8 (x : BitVec 8) : normStoreVal .w8 (.int .w8 x) = .int .w8 x :=
  Val.decodeLE_encodeLE .w8 (v := .int .w8 x) rfl
theorem normStoreVal_w16 (x : BitVec 16) : normStoreVal .w16 (.int .w16 x) = .int .w16 x :=
  Val.decodeLE_encodeLE .w16 (v := .int .w16 x) rfl
theorem normStoreVal_w32 (x : BitVec 32) : normStoreVal .w32 (.int .w32 x) = .int .w32 x :=
  Val.decodeLE_encodeLE .w32 (v := .int .w32 x) rfl
theorem normStoreVal_w64 (x : BitVec 64) : normStoreVal .w64 (.int .w64 x) = .int .w64 x :=
  Val.decodeLE_encodeLE .w64 (v := .int .w64 x) rfl
theorem normStoreVal_w128 (x : BitVec 128) : normStoreVal .w128 (.v128 x) = .v128 x :=
  Val.decodeLE_encodeLE .w128 (v := .v128 x) rfl

/-! ## 2. Complete Parametric `evalCorePureOp_*` Rewrite Lemmas -/

section CorePureLemmas

variable (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64)

theorem evalCorePureOp_const (w : W) (v : BitVec w.bits) :
    evalCorePureOp symAddr ab tls (.const w v) [] = .int w v := rfl
theorem evalCorePureOp_const128 (v : BitVec 128) :
    evalCorePureOp symAddr ab tls (.const128 v) [] = .v128 v := rfl
theorem evalCorePureOp_constBool (b : Bool) :
    evalCorePureOp symAddr ab tls (.constBool b) [] = .bool b := rfl
theorem evalCorePureOp_tlsBase :
    evalCorePureOp symAddr ab tls .tlsBase [] = .int .w64 tls := rfl

theorem evalCorePureOp_allocaAddr (slot : AllocaId) (off : Int) :
    evalCorePureOp symAddr ab tls (.allocaAddr slot off) [] = .int .w64 (ab slot + BitVec.ofInt 64 off) := rfl
theorem evalCorePureOp_allocaAddr_zero (slot : AllocaId) :
    evalCorePureOp symAddr ab tls (.allocaAddr slot 0) [] = .int .w64 (ab slot) := by simp [evalCorePureOp]
theorem evalCorePureOp_allocaAddr_ofNat (slot : AllocaId) (n : Nat) :
    evalCorePureOp symAddr ab tls (.allocaAddr slot (Int.ofNat n)) [] = .int .w64 (ab slot + BitVec.ofNat 64 n) := by
  simp [evalCorePureOp]

theorem evalCorePureOp_symAddr (sym : SymId) (addend : Int) :
    evalCorePureOp symAddr ab tls (.symAddr sym addend) [] = .int .w64 (symAddr sym + BitVec.ofInt 64 addend) := rfl
theorem evalCorePureOp_symAddr_zero (sym : SymId) :
    evalCorePureOp symAddr ab tls (.symAddr sym 0) [] = .int .w64 (symAddr sym) := by simp [evalCorePureOp]
theorem evalCorePureOp_symAddr_ofNat (sym : SymId) (n : Nat) :
    evalCorePureOp symAddr ab tls (.symAddr sym (Int.ofNat n)) [] = .int .w64 (symAddr sym + BitVec.ofNat 64 n) := by
  simp [evalCorePureOp]

theorem evalCorePureOp_bin (bop : BinOp) (w : W) (a b : BitVec w.bits) :
    evalCorePureOp symAddr ab tls (.bin bop w) [.int w a, .int w b] = .int w (evalBinOp bop w a b) := by cases w <;> rfl
theorem evalCorePureOp_bin_add (w : W) (a b : BitVec w.bits) :
    evalCorePureOp symAddr ab tls (.bin .add w) [.int w a, .int w b] = .int w (a + b) := by cases w <;> rfl
theorem evalCorePureOp_bin_sub (w : W) (a b : BitVec w.bits) :
    evalCorePureOp symAddr ab tls (.bin .sub w) [.int w a, .int w b] = .int w (a - b) := by cases w <;> rfl
theorem evalCorePureOp_bin_mul (w : W) (a b : BitVec w.bits) :
    evalCorePureOp symAddr ab tls (.bin .mul w) [.int w a, .int w b] = .int w (a * b) := by cases w <;> rfl
theorem evalCorePureOp_bin_and (w : W) (a b : BitVec w.bits) :
    evalCorePureOp symAddr ab tls (.bin .and w) [.int w a, .int w b] = .int w (a &&& b) := by cases w <;> rfl
theorem evalCorePureOp_bin_or (w : W) (a b : BitVec w.bits) :
    evalCorePureOp symAddr ab tls (.bin .or w) [.int w a, .int w b] = .int w (a ||| b) := by cases w <;> rfl
theorem evalCorePureOp_bin_xor (w : W) (a b : BitVec w.bits) :
    evalCorePureOp symAddr ab tls (.bin .xor w) [.int w a, .int w b] = .int w (a ^^^ b) := by cases w <;> rfl
theorem evalCorePureOp_bin_shl (w : W) (a b : BitVec w.bits) :
    evalCorePureOp symAddr ab tls (.bin .shl w) [.int w a, .int w b] = .int w (a <<< (b.toNat % w.bits)) := by cases w <;> rfl
theorem evalCorePureOp_bin_lshr (w : W) (a b : BitVec w.bits) :
    evalCorePureOp symAddr ab tls (.bin .lshr w) [.int w a, .int w b] = .int w (a >>> (b.toNat % w.bits)) := by cases w <;> rfl
theorem evalCorePureOp_bin_ashr (w : W) (a b : BitVec w.bits) :
    evalCorePureOp symAddr ab tls (.bin .ashr w) [.int w a, .int w b] = .int w (BitVec.sshiftRight a (b.toNat % w.bits)) := by
  cases w <;> rfl
theorem evalCorePureOp_bin_rol (w : W) (a b : BitVec w.bits) :
    evalCorePureOp symAddr ab tls (.bin .rol w) [.int w a, .int w b] = .int w (BitVec.rotateLeft a (b.toNat % w.bits)) := by
  cases w <;> rfl
theorem evalCorePureOp_bin_ror (w : W) (a b : BitVec w.bits) :
    evalCorePureOp symAddr ab tls (.bin .ror w) [.int w a, .int w b] = .int w (BitVec.rotateRight a (b.toNat % w.bits)) := by
  cases w <;> rfl

theorem evalCorePureOp_un (uop : UnOp) (w : W) (a : BitVec w.bits) :
    evalCorePureOp symAddr ab tls (.un uop w) [.int w a] = .int w (evalUnOp uop w a) := by cases w <;> rfl
theorem evalCorePureOp_un_neg (w : W) (a : BitVec w.bits) :
    evalCorePureOp symAddr ab tls (.un .neg w) [.int w a] = .int w (-a) := by cases w <;> rfl
theorem evalCorePureOp_un_not (w : W) (a : BitVec w.bits) :
    evalCorePureOp symAddr ab tls (.un .not w) [.int w a] = .int w (~~~a) := by cases w <;> rfl
theorem evalCorePureOp_un_clz (w : W) (a : BitVec w.bits) :
    evalCorePureOp symAddr ab tls (.un .clz w) [.int w a] = .int w (BitVec.ofNat w.bits (bvClz a)) := by cases w <;> rfl
theorem evalCorePureOp_un_ctz (w : W) (a : BitVec w.bits) :
    evalCorePureOp symAddr ab tls (.un .ctz w) [.int w a] = .int w (BitVec.ofNat w.bits (bvCtz a)) := by cases w <;> rfl
theorem evalCorePureOp_un_popcnt (w : W) (a : BitVec w.bits) :
    evalCorePureOp symAddr ab tls (.un .popcnt w) [.int w a] = .int w (BitVec.ofNat w.bits (bvPopcnt a)) := by cases w <;> rfl
theorem evalCorePureOp_un_bswap (w : W) (a : BitVec w.bits) :
    evalCorePureOp symAddr ab tls (.un .bswap w) [.int w a] = .int w (bvBswap w a) := by cases w <;> rfl
theorem evalCorePureOp_un_rbit (w : W) (a : BitVec w.bits) :
    evalCorePureOp symAddr ab tls (.un .rbit w) [.int w a] = .int w (bvRbit a) := by cases w <;> rfl

theorem evalCorePureOp_adc (w : W) (a b : BitVec w.bits) (c : Bool) :
    evalCorePureOp symAddr ab tls (.adc w) [.int w a, .int w b, .bool c] = .int w (evalAdc w a b c) := by cases w <;> rfl
theorem evalCorePureOp_adcCarry (w : W) (a b : BitVec w.bits) (c : Bool) :
    evalCorePureOp symAddr ab tls (.adcCarry w) [.int w a, .int w b, .bool c] = .bool (evalAdcCarry w a b c) := by cases w <;> rfl
theorem evalCorePureOp_adcOvf (w : W) (a b : BitVec w.bits) (c : Bool) :
    evalCorePureOp symAddr ab tls (.adcOvf w) [.int w a, .int w b, .bool c] = .bool (evalAdcOvf w a b c) := by cases w <;> rfl
theorem evalCorePureOp_sbb (w : W) (a b : BitVec w.bits) (bIn : Bool) :
    evalCorePureOp symAddr ab tls (.sbb w) [.int w a, .int w b, .bool bIn] = .int w (evalSbb w a b bIn) := by cases w <;> rfl
theorem evalCorePureOp_sbbBorrow (w : W) (a b : BitVec w.bits) (bIn : Bool) :
    evalCorePureOp symAddr ab tls (.sbbBorrow w) [.int w a, .int w b, .bool bIn] = .bool (evalSbbBorrow w a b bIn) := by
  cases w <;> rfl
theorem evalCorePureOp_sbbOvf (w : W) (a b : BitVec w.bits) (bIn : Bool) :
    evalCorePureOp symAddr ab tls (.sbbOvf w) [.int w a, .int w b, .bool bIn] = .bool (evalSbbOvf w a b bIn) := by
  cases w <;> rfl

-- Explicit `.cmp` lemmas (ZERO `mkEqRefl` on `> 2^32` BitVec literals!)
theorem evalCorePureOp_cmp (p : CmpPred) (w : W) (a b : BitVec w.bits) :
    evalCorePureOp symAddr ab tls (.cmp p w) [.int w a, .int w b] = .bool (evalCmpPred p w a b) := by cases w <;> rfl
theorem evalCorePureOp_cmp_eq (w : W) (a b : BitVec w.bits) :
    evalCorePureOp symAddr ab tls (.cmp .eq w) [.int w a, .int w b] = .bool (a == b) := by cases w <;> rfl
theorem evalCorePureOp_cmp_ne (w : W) (a b : BitVec w.bits) :
    evalCorePureOp symAddr ab tls (.cmp .ne w) [.int w a, .int w b] = .bool (a != b) := by cases w <;> rfl
theorem evalCorePureOp_cmp_ult (w : W) (a b : BitVec w.bits) :
    evalCorePureOp symAddr ab tls (.cmp .ult w) [.int w a, .int w b] = .bool (a.ult b) := by cases w <;> rfl
theorem evalCorePureOp_cmp_ule (w : W) (a b : BitVec w.bits) :
    evalCorePureOp symAddr ab tls (.cmp .ule w) [.int w a, .int w b] = .bool (a.ule b) := by cases w <;> rfl
theorem evalCorePureOp_cmp_ugt (w : W) (a b : BitVec w.bits) :
    evalCorePureOp symAddr ab tls (.cmp .ugt w) [.int w a, .int w b] = .bool (b.ult a) := by cases w <;> rfl
theorem evalCorePureOp_cmp_uge (w : W) (a b : BitVec w.bits) :
    evalCorePureOp symAddr ab tls (.cmp .uge w) [.int w a, .int w b] = .bool (b.ule a) := by cases w <;> rfl
theorem evalCorePureOp_cmp_slt (w : W) (a b : BitVec w.bits) :
    evalCorePureOp symAddr ab tls (.cmp .slt w) [.int w a, .int w b] = .bool (a.slt b) := by cases w <;> rfl
theorem evalCorePureOp_cmp_sle (w : W) (a b : BitVec w.bits) :
    evalCorePureOp symAddr ab tls (.cmp .sle w) [.int w a, .int w b] = .bool (a.sle b) := by cases w <;> rfl
theorem evalCorePureOp_cmp_sgt (w : W) (a b : BitVec w.bits) :
    evalCorePureOp symAddr ab tls (.cmp .sgt w) [.int w a, .int w b] = .bool (b.slt a) := by cases w <;> rfl
theorem evalCorePureOp_cmp_sge (w : W) (a b : BitVec w.bits) :
    evalCorePureOp symAddr ab tls (.cmp .sge w) [.int w a, .int w b] = .bool (b.sle a) := by cases w <;> rfl

theorem evalCorePureOp_ovf (p : OvfPred) (w : W) (a b : BitVec w.bits) :
    evalCorePureOp symAddr ab tls (.ovf p w) [.int w a, .int w b] = .bool (evalOvfPred p w a b) := by cases w <;> rfl
theorem evalCorePureOp_ovf_negS (w : W) (a : BitVec w.bits) :
    evalCorePureOp symAddr ab tls (.ovf .negS w) [.int w a] = .bool (evalOvfPred .negS w a (BitVec.ofNat w.bits 0)) := by
  cases w <;> rfl

theorem evalCorePureOp_zext (src dst : W) (a : BitVec src.bits) :
    evalCorePureOp symAddr ab tls (.zext src dst) [.int src a] = .int dst (a.zeroExtend dst.bits) := by cases src <;> rfl
theorem evalCorePureOp_sext (src dst : W) (a : BitVec src.bits) :
    evalCorePureOp symAddr ab tls (.sext src dst) [.int src a] = .int dst (a.signExtend dst.bits) := by cases src <;> rfl
theorem evalCorePureOp_trunc (src dst : W) (a : BitVec src.bits) :
    evalCorePureOp symAddr ab tls (.trunc src dst) [.int src a] = .int dst (a.truncate dst.bits) := by cases src <;> rfl

theorem evalCorePureOp_insertBits (w : W) (lo width : Nat) (a b : BitVec w.bits) :
    evalCorePureOp symAddr ab tls (.insertBits w lo width) [.int w a, .int w b] = .int w (bvInsertBits lo width a b) := by
  cases w <;> rfl
theorem evalCorePureOp_insertLane128 (lo width : Nat) (a b : BitVec 128) :
    evalCorePureOp symAddr ab tls (.insertLane128 lo width) [.v128 a, .v128 b] = .v128 (bvInsertBits lo width a b) := rfl
theorem evalCorePureOp_parity8 (a : BitVec 8) :
    evalCorePureOp symAddr ab tls .parity8 [.int .w8 a] = .bool (bvPopcnt a % 2 == 0) := rfl

theorem evalCorePureOp_boolNot (a : Bool) : evalCorePureOp symAddr ab tls .boolNot [.bool a] = .bool (!a) := rfl
theorem evalCorePureOp_boolNot_true : evalCorePureOp symAddr ab tls .boolNot [.bool true] = .bool false := rfl
theorem evalCorePureOp_boolNot_false : evalCorePureOp symAddr ab tls .boolNot [.bool false] = .bool true := rfl
theorem evalCorePureOp_boolAnd (a b : Bool) : evalCorePureOp symAddr ab tls .boolAnd [.bool a, .bool b] = .bool (a && b) := rfl
theorem evalCorePureOp_boolAnd_true_left (b : Bool) : evalCorePureOp symAddr ab tls .boolAnd [.bool true, .bool b] = .bool b := rfl
theorem evalCorePureOp_boolAnd_false_left (b : Bool) : evalCorePureOp symAddr ab tls .boolAnd [.bool false, .bool b] = .bool false := rfl
theorem evalCorePureOp_boolAnd_true_right (a : Bool) : evalCorePureOp symAddr ab tls .boolAnd [.bool a, .bool true] = .bool a := by cases a <;> rfl
theorem evalCorePureOp_boolAnd_false_right (a : Bool) : evalCorePureOp symAddr ab tls .boolAnd [.bool a, .bool false] = .bool false := by cases a <;> rfl
theorem evalCorePureOp_boolOr (a b : Bool) : evalCorePureOp symAddr ab tls .boolOr [.bool a, .bool b] = .bool (a || b) := rfl
theorem evalCorePureOp_boolOr_true_left (b : Bool) : evalCorePureOp symAddr ab tls .boolOr [.bool true, .bool b] = .bool true := rfl
theorem evalCorePureOp_boolOr_false_left (b : Bool) : evalCorePureOp symAddr ab tls .boolOr [.bool false, .bool b] = .bool b := rfl
theorem evalCorePureOp_boolOr_true_right (a : Bool) : evalCorePureOp symAddr ab tls .boolOr [.bool a, .bool true] = .bool true := by cases a <;> rfl
theorem evalCorePureOp_boolOr_false_right (a : Bool) : evalCorePureOp symAddr ab tls .boolOr [.bool a, .bool false] = .bool a := by cases a <;> rfl
theorem evalCorePureOp_boolXor (a b : Bool) : evalCorePureOp symAddr ab tls .boolXor [.bool a, .bool b] = .bool (a != b) := rfl
theorem evalCorePureOp_boolXor_false_left (b : Bool) : evalCorePureOp symAddr ab tls .boolXor [.bool false, .bool b] = .bool b := by cases b <;> rfl
theorem evalCorePureOp_boolXor_true_left (b : Bool) : evalCorePureOp symAddr ab tls .boolXor [.bool true, .bool b] = .bool (!b) := by cases b <;> rfl

-- Select push-inside lemmas
theorem evalCorePureOp_select_int (w : W) (c : Bool) (a b : BitVec w.bits) :
    evalCorePureOp symAddr ab tls (.select (.int w)) [.bool c, .int w a, .int w b] = .int w (if c then a else b) :=
  ProofLib.V4.evalCorePureOp_select_int symAddr ab tls w c a b
theorem evalCorePureOp_select_int_true (w : W) (a b : BitVec w.bits) :
    evalCorePureOp symAddr ab tls (.select (.int w)) [.bool true, .int w a, .int w b] = .int w a :=
  ProofLib.V4.evalCorePureOp_select_true symAddr ab tls (.int w) rfl
theorem evalCorePureOp_select_int_false (w : W) (a b : BitVec w.bits) :
    evalCorePureOp symAddr ab tls (.select (.int w)) [.bool false, .int w a, .int w b] = .int w b :=
  ProofLib.V4.evalCorePureOp_select_false symAddr ab tls (.int w) rfl
theorem evalCorePureOp_select_bool (c a b : Bool) :
    evalCorePureOp symAddr ab tls (.select .bool) [.bool c, .bool a, .bool b] = .bool (if c then a else b) :=
  ProofLib.V4.evalCorePureOp_select_bool symAddr ab tls c a b
theorem evalCorePureOp_select_bool_true (a b : Bool) :
    evalCorePureOp symAddr ab tls (.select .bool) [.bool true, .bool a, .bool b] = .bool a :=
  ProofLib.V4.evalCorePureOp_select_true symAddr ab tls .bool rfl
theorem evalCorePureOp_select_bool_false (a b : Bool) :
    evalCorePureOp symAddr ab tls (.select .bool) [.bool false, .bool a, .bool b] = .bool b :=
  ProofLib.V4.evalCorePureOp_select_false symAddr ab tls .bool rfl
theorem evalCorePureOp_select_v128 (c : Bool) (a b : BitVec 128) :
    evalCorePureOp symAddr ab tls (.select .v128) [.bool c, .v128 a, .v128 b] = .v128 (if c then a else b) :=
  ProofLib.V4.evalCorePureOp_select_v128 symAddr ab tls c a b
theorem evalCorePureOp_select_v128_true (a b : BitVec 128) :
    evalCorePureOp symAddr ab tls (.select .v128) [.bool true, .v128 a, .v128 b] = .v128 a :=
  ProofLib.V4.evalCorePureOp_select_true symAddr ab tls .v128 rfl
theorem evalCorePureOp_select_v128_false (a b : BitVec 128) :
    evalCorePureOp symAddr ab tls (.select .v128) [.bool false, .v128 a, .v128 b] = .v128 b :=
  ProofLib.V4.evalCorePureOp_select_false symAddr ab tls .v128 rfl

end CorePureLemmas

/-! ## 3. Canonical Pointer-Offset, Bitfield, Cast, & AArch64 Exploded-Flag Algebra -/

@[simp] theorem bv_zero_or {n : Nat} (x : BitVec n) : (0#n) ||| x = x := by ext i; simp
@[simp] theorem bv_or_zero {n : Nat} (x : BitVec n) : x ||| (0#n) = x := by ext i; simp
@[simp] theorem bv_zero_and {n : Nat} (x : BitVec n) : (0#n) &&& x = 0#n := by ext i; simp
@[simp] theorem bv_and_zero {n : Nat} (x : BitVec n) : x &&& (0#n) = 0#n := by ext i; simp
@[simp] theorem bv_zero_xor {n : Nat} (x : BitVec n) : (0#n) ^^^ x = x := by ext i; simp
@[simp] theorem bv_xor_zero {n : Nat} (x : BitVec n) : x ^^^ (0#n) = x := by ext i; simp
@[simp] theorem bv_add_zero {n : Nat} (x : BitVec n) : x + 0#n = x := BitVec.add_zero x
@[simp] theorem bv_sub_zero {n : Nat} (x : BitVec n) : x - 0#n = x := BitVec.sub_zero x
@[simp] theorem bv_add_ofInt_zero {n : Nat} (x : BitVec n) : x + BitVec.ofInt n 0 = x := by simp
@[simp] theorem bv_ofInt_zero_add {n : Nat} (x : BitVec n) : BitVec.ofInt n 0 + x = x := by simp
@[simp] theorem bv_sub_ofInt_zero {n : Nat} (x : BitVec n) : x - BitVec.ofInt n 0 = x := by simp

theorem bv_and_ofNat_eq {n : Nat} (ka kb val : Nat)
    (h : ((ka % 2 ^ n) &&& (kb % 2 ^ n)) = val % 2 ^ n) :
    BitVec.ofNat n ka &&& BitVec.ofNat n kb = BitVec.ofNat n val := by
  apply BitVec.eq_of_toNat_eq
  simpa only [BitVec.toNat_and, BitVec.toNat_ofNat] using h

theorem bv_or_ofNat_eq {n : Nat} (ka kb val : Nat)
    (h : ((ka % 2 ^ n) ||| (kb % 2 ^ n)) = val % 2 ^ n) :
    BitVec.ofNat n ka ||| BitVec.ofNat n kb = BitVec.ofNat n val := by
  apply BitVec.eq_of_toNat_eq
  simpa only [BitVec.toNat_or, BitVec.toNat_ofNat] using h

theorem bv_xor_ofNat_eq {n : Nat} (ka kb val : Nat)
    (h : ((ka % 2 ^ n) ^^^ (kb % 2 ^ n)) = val % 2 ^ n) :
    BitVec.ofNat n ka ^^^ BitVec.ofNat n kb = BitVec.ofNat n val := by
  apply BitVec.eq_of_toNat_eq
  simpa only [BitVec.toNat_xor, BitVec.toNat_ofNat] using h

theorem bvInsertBits_ofNat_eq {n : Nat} (lo width ka kb val : Nat)
    (h : (((ka % 2 ^ n) &&& (2 ^ n - 1 - (((2 ^ width - 1) % 2 ^ n) <<< lo) % 2 ^ n)) |||
          ((((kb % 2 ^ n) &&& ((2 ^ width - 1) % 2 ^ n)) <<< lo) % 2 ^ n)) = val % 2 ^ n) :
    ProofLib.V4.bvInsertBits lo width (BitVec.ofNat n ka) (BitVec.ofNat n kb) = BitVec.ofNat n val := by
  apply BitVec.eq_of_toNat_eq
  simpa only [ProofLib.V4.bvInsertBits, BitVec.toNat_or, BitVec.toNat_and, BitVec.toNat_not,
    BitVec.toNat_shiftLeft, BitVec.toNat_ofNat] using h

theorem bv_add_add_const {n : Nat} (x c₁ c₂ : BitVec n) : (x + c₁) + c₂ = x + (c₁ + c₂) := BitVec.add_assoc x c₁ c₂
theorem bv_add_sub_const {n : Nat} (x c₁ c₂ : BitVec n) : (x + c₁) - c₂ = x + (c₁ - c₂) := by
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, ← BitVec.sub_eq_add_neg]
theorem bv_sub_add_const {n : Nat} (x c₁ c₂ : BitVec n) : (x - c₁) + c₂ = x + (c₂ - c₁) := by
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_comm (-c₁) c₂, ← BitVec.sub_eq_add_neg]
theorem bv_sub_sub_const {n : Nat} (x c₁ c₂ : BitVec n) : (x - c₁) - c₂ = x - (c₁ + c₂) := by
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc,
      ← BitVec.sub_eq_add_neg, ← BitVec.neg_add, ← BitVec.sub_eq_add_neg]

-- Negative `BitVec.ofInt` offset folding (zero kernel `2^64` reduction)
theorem bv_add_ofInt_neg_add_cancel {n : Nat} (base : BitVec n) (k : Nat) :
    (base + BitVec.ofInt n (-(k : Int))) + BitVec.ofNat n k = base := by
  rw [BitVec.add_assoc, ← BitVec.ofInt_natCast, ← BitVec.ofInt_add, show -(k : Int) + k = 0 by omega]
  exact BitVec.add_zero base

theorem bv_add_ofInt_neg_add_ge {n : Nat} (base : BitVec n) {k m : Nat} (h : k ≤ m) :
    (base + BitVec.ofInt n (-(k : Int))) + BitVec.ofNat n m = base + BitVec.ofNat n (m - k) := by
  rw [BitVec.add_assoc, ← BitVec.ofInt_natCast (n := m), ← BitVec.ofInt_add, ← BitVec.ofInt_natCast]
  congr 2; omega

theorem bv_add_ofInt_neg_add_lt {n : Nat} (base : BitVec n) {k m : Nat} (h : m ≤ k) :
    (base + BitVec.ofInt n (-(k : Int))) + BitVec.ofNat n m =
      base + BitVec.ofInt n (-((k - m : Nat) : Int)) := by
  rw [BitVec.add_assoc, ← BitVec.ofInt_natCast (n := m), ← BitVec.ofInt_add]
  congr 2; omega

theorem bv_add_ofInt_neg_sub {n : Nat} (base : BitVec n) (k m : Nat) :
    (base + BitVec.ofInt n (-(k : Int))) - BitVec.ofNat n m =
      base + BitVec.ofInt n (-((k + m : Nat) : Int)) := by
  rw [bv_add_sub_const, BitVec.sub_eq_add_neg, ← BitVec.ofInt_natCast (n := m),
      ← BitVec.ofInt_neg, ← BitVec.ofInt_add]
  congr 2; omega

-- Two's-complement negative constant folding for FP-relative offsets (e.g. `(ab 0 + 48#64) + (-20#64)`).
theorem bv_add_add_twos_neg_cancel {n : Nat} (base : BitVec n) {a kRaw : Nat}
    (h : a + kRaw = 2 ^ n) :
    (base + BitVec.ofNat n a) + BitVec.ofNat n kRaw = base := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, h]
  have hZero : BitVec.ofNat n (2 ^ n) = 0#n := by
    apply BitVec.eq_of_toNat_eq; simp
  rw [hZero, BitVec.add_zero]

theorem bv_add_add_twos_neg_ge {n : Nat} (base : BitVec n) {a kRaw negK : Nat}
    (hLe : negK ≤ a) (hMod : kRaw + negK = 2 ^ n) :
    (base + BitVec.ofNat n a) + BitVec.ofNat n kRaw = base + BitVec.ofNat n (a - negK) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  congr 1; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat]
  rw [show a + kRaw = (a - negK) + 2 ^ n by omega, Nat.add_mod_right]

theorem bv_add_add_twos_neg_lt {n : Nat} (base : BitVec n) {a kRaw negK : Nat}
    (hLe : a ≤ negK) (hMod : kRaw + negK = 2 ^ n) :
    (base + BitVec.ofNat n a) + BitVec.ofNat n kRaw =
      base + BitVec.ofInt n (-((negK - a : Nat) : Int)) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofInt_natCast]
  congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofInt, BitVec.toNat_ofInt]
  have hZ : ((a + kRaw : Nat) : Int) = -((negK - a : Nat) : Int) + (2 ^ n : Nat) := by omega
  rw [hZ, Int.add_emod_right]

theorem bv_add_add_ofInt_neg_cancel {n : Nat} (base : BitVec n) (k : Nat) :
    (base + BitVec.ofNat n k) + BitVec.ofInt n (-(k : Int)) = base := by
  rw [BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat n k), ← BitVec.add_assoc]
  exact bv_add_ofInt_neg_add_cancel base k

theorem bv_add_add_ofInt_neg_ge {n : Nat} (base : BitVec n) {a negK : Nat} (hLe : negK ≤ a) :
    (base + BitVec.ofNat n a) + BitVec.ofInt n (-(negK : Int)) =
      base + BitVec.ofNat n (a - negK) := by
  rw [BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat n a), ← BitVec.add_assoc]
  exact bv_add_ofInt_neg_add_ge base hLe

theorem bv_add_add_ofInt_neg_lt {n : Nat} (base : BitVec n) {a negK : Nat} (hLe : a ≤ negK) :
    (base + BitVec.ofNat n a) + BitVec.ofInt n (-(negK : Int)) =
      base + BitVec.ofInt n (-((negK - a : Nat) : Int)) := by
  rw [BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat n a), ← BitVec.add_assoc]
  exact bv_add_ofInt_neg_add_lt base hLe

theorem bv_add_ofInt_neg_add_twos_neg {n : Nat} (base : BitVec n) {k kRaw negK : Nat}
    (hMod : kRaw + negK = 2 ^ n) :
    (base + BitVec.ofInt n (-(k : Int))) + BitVec.ofNat n kRaw =
      base + BitVec.ofInt n (-((k + negK : Nat) : Int)) := by
  rw [BitVec.add_assoc, ← BitVec.ofInt_natCast (n := kRaw), ← BitVec.ofInt_add]
  congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofInt, BitVec.toNat_ofInt]
  have hEq : (-(k : Int) + (kRaw : Int)) % (2 ^ n : Nat) =
      (-((k + negK : Nat) : Int)) % (2 ^ n : Nat) := by
    have hZ : -(k : Int) + (kRaw : Int) = -((k + negK : Nat) : Int) + (2 ^ n : Nat) := by omega
    rw [hZ, Int.add_emod_right]
  rw [hEq]

theorem bv_add_sub_ge {n : Nat} (base : BitVec n) {a b : Nat} (hLe : b ≤ a) :
    (base + BitVec.ofNat n a) - BitVec.ofNat n b = base + BitVec.ofNat n (a - b) := by
  rw [bv_add_sub_const, BitVec.sub_eq_add_neg, ← BitVec.ofInt_natCast (n := a),
      ← BitVec.ofInt_natCast (n := b), ← BitVec.ofInt_neg, ← BitVec.ofInt_add,
      ← BitVec.ofInt_natCast (n := a - b)]
  congr 2; omega

/-- ADRP + ADD page-offset cancellation: `(a &&& ~~~4095#64) + (a &&& 4095#64) = a`. -/
theorem bv64_page_add_off (a : BitVec 64) : (a &&& ~~~4095#64) + (a &&& 4095#64) = a := by
  generalize (4095#64 : BitVec 64) = m
  rw [BitVec.add_eq_or_of_and_eq_zero]
  · ext i hi; simp only [BitVec.getElem_or, BitVec.getElem_and, BitVec.getElem_not]
    cases m[i] <;> cases a[i] <;> rfl
  · ext i hi; simp only [BitVec.getElem_and, BitVec.getElem_not, BitVec.getElem_zero]
    cases m[i] <;> cases a[i] <;> rfl

@[simp] theorem bv_trunc_zext_self {m n : Nat} (h : m ≤ n) (x : BitVec m) :
    BitVec.truncate m (BitVec.zeroExtend n x) = x := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth]
  have hLt : x.toNat < 2 ^ n := Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by omega) h)
  rw [Nat.mod_eq_of_lt hLt, Nat.mod_eq_of_lt x.isLt]

@[simp] theorem bv32_trunc_zext64 (x : BitVec 32) : BitVec.truncate 32 (BitVec.zeroExtend 64 x) = x :=
  bv_trunc_zext_self (by omega) x
@[simp] theorem bv16_trunc_zext64 (x : BitVec 16) : BitVec.truncate 16 (BitVec.zeroExtend 64 x) = x :=
  bv_trunc_zext_self (by omega) x
@[simp] theorem bv8_trunc_zext64 (x : BitVec 8) : BitVec.truncate 8 (BitVec.zeroExtend 64 x) = x :=
  bv_trunc_zext_self (by omega) x
@[simp] theorem bv8_trunc_zext32 (x : BitVec 8) : BitVec.truncate 8 (BitVec.zeroExtend 32 x) = x :=
  bv_trunc_zext_self (by omega) x

/-! ### Canonical AArch64 Exploded-Flag Idioms -/

theorem bv_sub_eq_zero_iff {n : Nat} (a b : BitVec n) : a - b = 0 ↔ a = b :=
  ⟨fun h => by simpa [BitVec.sub_add_cancel] using congrArg (· + b) h, fun h => by subst h; simp⟩

theorem cmp_sub_eq_zero_iff {n : Nat} (a b : BitVec n) : ((a - b) == 0) = true ↔ a = b := by
  simp only [beq_iff_eq, bv_sub_eq_zero_iff]

theorem cmp_hi_iff {n : Nat} (a b : BitVec n) :
    (b.ule a && !((a - b) == 0)) = true ↔ b.toNat < a.toNat := by
  simp only [Bool.and_eq_true, Bool.not_eq_true', BitVec.ule, decide_eq_true_eq,
    beq_eq_false_iff_ne, ne_eq, bv_sub_eq_zero_iff]
  exact ⟨fun ⟨hle, hne⟩ => by have : a.toNat ≠ b.toNat := fun h => hne (BitVec.eq_of_toNat_eq h); omega,
         fun hlt => ⟨by omega, fun h => by subst h; omega⟩⟩

theorem cmp_ls_iff {n : Nat} (a b : BitVec n) :
    (!b.ule a || ((a - b) == 0)) = true ↔ a.toNat ≤ b.toNat := by
  simp only [Bool.or_eq_true, Bool.not_eq_true', BitVec.ule, decide_eq_false_iff_not,
    beq_iff_eq, bv_sub_eq_zero_iff]
  exact ⟨fun h => h.elim (by omega) (fun he => by subst he; omega),
         fun h => if he : a.toNat = b.toNat then Or.inr (BitVec.eq_of_toNat_eq he) else Or.inl (by omega)⟩

theorem cmp_lt_signed_iff (w : W) (a b : BitVec w.bits) :
    ((a - b).slt 0 != evalOvfPred .subS w a b) = true ↔ a.toInt < b.toInt := by
  have hSlt : (a - b).slt 0 = (a - b).msb := by
    simp only [BitVec.slt, BitVec.toInt_eq_msb_cond]
    cases (a - b).msb
    · simp; omega
    · simp; have := (a - b).isLt; omega
  rw [hSlt, evalCmp_slt_of_flags]
  simp [evalCmpPred, BitVec.slt]

theorem cmp_ge_signed_iff (w : W) (a b : BitVec w.bits) :
    (!((a - b).slt 0 != evalOvfPred .subS w a b)) = true ↔ b.toInt ≤ a.toInt := by
  have h := cmp_lt_signed_iff w a b
  cases hCond : ((a - b).slt 0 != evalOvfPred .subS w a b) <;> simp_all <;> omega

theorem cmp_gt_signed_iff (w : W) (a b : BitVec w.bits) :
    (!((a - b) == 0) && !((a - b).slt 0 != evalOvfPred .subS w a b)) = true ↔ b.toInt < a.toInt := by
  rw [Bool.and_eq_true, Bool.not_eq_true', cmp_ge_signed_iff, beq_eq_false_iff_ne, ne_eq, bv_sub_eq_zero_iff]
  exact ⟨fun ⟨hne, hge⟩ => by have : a.toInt ≠ b.toInt := fun h => hne (BitVec.eq_of_toInt_eq h); omega,
         fun hlt => ⟨fun h => by subst h; omega, by omega⟩⟩

theorem cmp_le_signed_iff (w : W) (a b : BitVec w.bits) :
    (((a - b) == 0) || ((a - b).slt 0 != evalOvfPred .subS w a b)) = true ↔ a.toInt ≤ b.toInt := by
  rw [Bool.or_eq_true, cmp_sub_eq_zero_iff, cmp_lt_signed_iff]
  exact ⟨fun h => h.elim (fun he => by subst he; omega) (by omega),
         fun h => if he : a.toInt = b.toInt then Or.inl (BitVec.eq_of_toInt_eq he) else Or.inr (by omega)⟩

theorem ite_true_branch {α : Type} {c : Bool} {t f : α} (h : c = true) : (if c = true then t else f) = t := by simp [h]
theorem ite_false_branch {α : Type} {c : Bool} {t f : α} (h : c = false) : (if c = true then t else f) = f := by simp [h]

/-! ## 4. Shared `V4EvalBase` MetaM Spine & Kernel-Safe `evalCorePureOpSafe` -/

meta section

open Lean Meta

def matchApp? (e : Expr) (nm : Name) (arity : Nat) : Option (Array Expr) :=
  let e := e.consumeMData
  if e.getAppFn.isConstOf nm && e.getAppNumArgs == arity then some e.getAppArgs else none

/-- Bounded `.default`-transparency `whnf` (never unfolds `@[irreducible]` definitions). -/
def whnfDefault (e : Expr) : MetaM Expr :=
  withTransparency .default <| whnf e

partial def evalNatLit? (e : Expr) (fuel : Nat := 16) : MetaM (Option Nat) := do
  if fuel == 0 then return none
  let e := e.consumeMData
  if let .lit (.natVal n) := e then return some n
  if let some n ← getNatValue? e then return some n
  for e' in [← whnfR e, ← whnfDefault e] do
    if let .lit (.natVal n) := e' then return some n
    if e'.isConstOf ``Nat.zero then return some 0
    if let some a := matchApp? e' ``Nat.succ 1 then return (← evalNatLit? a[0]! (fuel - 1)).map (· + 1)
    if let some a := matchApp? e' ``OfNat.ofNat 3 then return ← evalNatLit? a[1]! (fuel - 1)
  return none

partial def extractIntLit? (e : Expr) : MetaM (Option Int) := do
  let e' := e.consumeMData
  if let some a := matchApp? e' ``Int.ofNat 1 then return (← evalNatLit? a[0]!).map Int.ofNat
  if let some a := matchApp? e' ``Int.negSucc 1 then return (← evalNatLit? a[0]!).map Int.negSucc
  if let some a := matchApp? e' ``OfNat.ofNat 3 then return (← evalNatLit? a[1]!).map Int.ofNat
  if let some a := matchApp? e' ``Neg.neg 3 then return (← extractIntLit? a[2]!).map (-·)
  return none

def extractBvLit? (e : Expr) : MetaM (Option (Nat × Nat)) := do
  let e' := e.consumeMData
  if let some a := matchApp? e' ``OfNat.ofNat 3 then
    if let some bva := matchApp? (← whnfDefault a[0]!) ``BitVec 1 then
      if let (some n, some k) := (← evalNatLit? bva[0]!, ← evalNatLit? a[1]!) then return some (n, k % (2 ^ n))
  if let some a := matchApp? e' ``BitVec.ofNat 2 then
    if let (some n, some k) := (← evalNatLit? a[0]!, ← evalNatLit? a[1]!) then return some (n, k % (2 ^ n))
  if let some a := matchApp? e' ``BitVec.ofInt 2 then
    if let (some n, some k) := (← evalNatLit? a[0]!, ← extractIntLit? a[1]!) then
      let m : Int := Int.ofNat (2 ^ n)
      return some (n, (((k % m) + m) % m).toNat)
  return none

partial def unpackListPrefix (e : Expr) : MetaM (List Expr × Option Expr) := do
  let mut e' ← whnfR e
  let fnName := e'.getAppFn.constName?
  if fnName == some ``HAppend.hAppend || fnName == some ``List.append || fnName == some ``List.reverse then
    e' ← whnfDefault e'
  if e'.isAppOfArity ``List.nil 1 then return ([], none)
  if e'.isAppOfArity ``List.cons 3 then
    let (tl, rest?) ← unpackListPrefix e'.getAppArgs[2]!
    return (e'.getAppArgs[1]! :: tl, rest?)
  return ([], some e)

def packListPrefix (elemTy : Expr) (elems : List Expr) (tail? : Option Expr) : Expr :=
  elems.foldr (fun hd acc => mkApp3 (mkConst ``List.cons [Level.zero]) elemTy hd acc)
    (tail?.getD (mkApp (mkConst ``List.nil [Level.zero]) elemTy))

partial def unpackNatList? (e : Expr) : MetaM (Option (List Nat)) := do
  let e' ← whnfR e
  if e'.isAppOfArity ``List.nil 1 then return some []
  if e'.isAppOfArity ``List.cons 3 then
    let some n ← evalNatLit? e'.getAppArgs[1]! | return none
    return (← unpackNatList? e'.getAppArgs[2]!).map (n :: ·)
  return none

def lookupEnvVal (curElems : List Expr) (curEnvExpr : Expr) (idx : Nat) : Expr :=
  (curElems[idx]?).getD (mkApp2 (mkConst ``ProofLib.V4.envGet) curEnvExpr (mkNatLit idx))

partial def evalEnvGetPf (envExpr idxExpr : Expr) (fuel : Nat := 256) : MetaM (Expr × Expr) := do
  let raw := mkApp2 (mkConst ``ProofLib.V4.envGet) envExpr idxExpr
  let reflPf := mkApp2 (mkConst ``Eq.refl [Level.succ Level.zero]) (mkConst ``ProofLib.V4.Val) raw
  let some idx ← evalNatLit? idxExpr | return (raw, reflPf)
  let rec go (e : Expr) (i f : Nat) : MetaM (Option (Expr × Expr)) := do
    if f == 0 then return none
    let stepNext (nextEnv : Expr) (i' : Nat) (step : Expr) : MetaM (Option (Expr × Expr)) := do
      match ← go nextEnv i' (f - 1) with
      | some (res, pf) => return some (res, ← mkAppM ``Eq.trans #[step, pf])
      | none => return some (mkApp2 (mkConst ``ProofLib.V4.envGet) nextEnv (mkNatLit i'), step)
    let e ← whnfR e
    if let some a := matchApp? e ``List.cons 3 then
      if i == 0 then return some (a[1]!, mkApp2 (mkConst ``envGet_zero) a[1]! a[2]!)
      let some (res, pf) ← go a[2]! (i - 1) (f - 1) | return none
      return some (res, ← mkAppM ``Eq.trans #[mkApp3 (mkConst ``envGet_succ) a[1]! a[2]! (mkNatLit (i - 1)), pf])
    if let some a := matchApp? e ``HAppend.hAppend 6 then
      let (lhs, rhs) := (← whnfR a[4]!, a[5]!)
      if (matchApp? lhs ``List.nil 1).isSome then
        return ← stepNext rhs i (mkApp2 (mkConst ``envGet_append_nil) rhs (mkNatLit i))
      if let some la := matchApp? lhs ``List.cons 3 then
        if i == 0 then return some (la[1]!, mkApp3 (mkConst ``envGet_append_cons_zero) la[1]! la[2]! rhs)
        let nextEnv ← mkAppM ``HAppend.hAppend #[la[2]!, rhs]
        return ← stepNext nextEnv (i - 1) (mkApp4 (mkConst ``envGet_append_cons_succ) la[1]! la[2]! rhs (mkNatLit (i - 1)))
    return none
  return (← go envExpr idx fuel).getD (raw, reflPf)

partial def evalEnvGetListPf (envExpr argVarsExpr : Expr) (fuel : Nat := 64) : MetaM (Expr × Expr) := do
  let raw := mkApp2 (mkConst ``ProofLib.V4.envGetList) envExpr argVarsExpr
  let reflPf := mkApp2 (mkConst ``Eq.refl [Level.succ Level.zero])
    (mkApp (mkConst ``List [Level.zero]) (mkConst ``ProofLib.V4.Val)) raw
  if fuel == 0 then return (raw, reflPf)
  let vs ← whnfR argVarsExpr
  if (matchApp? vs ``List.nil 1).isSome then
    return (mkApp (mkConst ``List.nil [Level.zero]) (mkConst ``ProofLib.V4.Val), mkApp (mkConst ``envGetList_nil) envExpr)
  if let some a := matchApp? vs ``List.cons 3 then
    let (vVal, vPf) ← evalEnvGetPf envExpr a[1]!
    let (restVals, restPf) ← evalEnvGetListPf envExpr a[2]! (fuel - 1)
    let consFn := mkApp (mkConst ``List.cons [Level.zero]) (mkConst ``ProofLib.V4.Val)
    let cong ← mkAppM ``congr #[← mkAppM ``congrArg #[consFn, vPf], restPf]
    return (mkApp2 consFn vVal restVals, ← mkAppM ``Eq.trans #[mkApp3 (mkConst ``envGetList_cons) envExpr a[1]! a[2]!, cong])
  return (raw, reflPf)

def extractWBits? (w : Expr) : MetaM (Option Nat) := do
  match (← whnfDefault w).getAppFn.constName? with
  | some ``ProofLib.V4.W.w8 => return some 8
  | some ``ProofLib.V4.W.w16 => return some 16
  | some ``ProofLib.V4.W.w32 => return some 32
  | some ``ProofLib.V4.W.w64 => return some 64
  | _ => return none

def evalNormStoreValSafe (w v : Expr) : MetaM (Expr × Expr) := do
  let (w', v') := (← whnfR w, ← whnfR v)
  match w'.getAppFn.constName? with
  | some ``ProofLib.V4.MemW.w128 =>
      if v'.isAppOfArity ``ProofLib.V4.Val.v128 1 then
        return (v', mkApp (mkConst ``normStoreVal_w128) v'.getAppArgs[0]!)
  | some nm =>
      let spec? := match nm with
        | ``ProofLib.V4.MemW.w8 => some (``ProofLib.V4.W.w8, ``normStoreVal_w8)
        | ``ProofLib.V4.MemW.w16 => some (``ProofLib.V4.W.w16, ``normStoreVal_w16)
        | ``ProofLib.V4.MemW.w32 => some (``ProofLib.V4.W.w32, ``normStoreVal_w32)
        | ``ProofLib.V4.MemW.w64 => some (``ProofLib.V4.W.w64, ``normStoreVal_w64)
        | _ => none
      if let some (wName, lem) := spec? then
        if v'.isAppOfArity ``ProofLib.V4.Val.int 2 then
          if ← withTransparency .reducible <| isDefEq v'.getAppArgs[0]! (mkConst wName) then
            return (v', mkApp (mkConst lem) v'.getAppArgs[1]!)
  | none => pure ()
  let raw := mkApp2 (mkConst ``normStoreVal) w v
  return (raw, ← mkEqRefl raw)

private def isSmallLit (k : Nat) : Bool := k < 2 ^ 32
private def isTinyBitLit (k : Nat) : Bool := k < 2 ^ 16
private def mkValInt (w x : Expr) : Expr := mkApp2 (mkConst ``ProofLib.V4.Val.int) w x
private def mkValBool (b : Expr) : Expr := mkApp (mkConst ``ProofLib.V4.Val.bool) b
private def mkPurePf (ctx : Array Expr) (lem : Name) (args : Array Expr := #[]) : Expr :=
  mkAppN (mkConst lem) (ctx ++ args)
private def mkBvLitOfW (_w : Expr) (nBits val : Nat) : Expr :=
  mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit nBits) (mkNatLit (val % (2 ^ nBits)))
private def mkNegOfInt (wBits : Expr) (k : Nat) : MetaM Expr := do
  return mkApp2 (mkConst ``BitVec.ofInt) wBits (← mkAppM ``Neg.neg #[mkApp (mkConst ``Int.ofNat) (mkNatLit k)])

private def tryFoldBvLit (w res pf0 : Expr) (nBits val : Nat) : MetaM (Option (Expr × Expr)) := do
  let lit := mkBvLitOfW w nBits val
  if ← isDefEq res lit then return some (mkValInt w lit, pf0) else return none

private def tryLiftBvEq (w res pf0 target hEq : Expr) : MetaM (Option (Expr × Expr)) := do
  if ← isDefEq (← inferType hEq) (← mkEq res target) then
    return some (mkValInt w target, ← mkEqTrans pf0 (← mkCongrArg (mkApp (mkConst ``ProofLib.V4.Val.int) w) hEq))
  return none

private def tryFoldBoolPair (a b res pf0 : Expr) : MetaM (Expr × Expr) := do
  if let (some (_, ka), some (_, kb)) := (← extractBvLit? a, ← extractBvLit? b) then
    if isSmallLit ka && isSmallLit kb then
      let red ← whnfDefault res
      if red.isConstOf ``Bool.true || red.isConstOf ``Bool.false then return (mkValBool red, pf0)
  return (mkValBool res, pf0)

private def mkBoolIte (ty c a b : Expr) : Expr :=
  mkApp5 (mkConst ``ite [Level.succ Level.zero]) ty
    (mkApp3 (mkConst ``Eq [Level.succ Level.zero]) (mkConst ``Bool) c (mkConst ``Bool.true))
    (mkApp2 (mkConst ``instDecidableEqBool) c (mkConst ``Bool.true)) a b

private def extractIntVal? (v w : Expr) : MetaM (Option Expr) := do
  if let some a := matchApp? (← whnfR v) ``ProofLib.V4.Val.int 2 then
    if ← withTransparency .reducible <| isDefEq a[0]! w then return some a[1]!
  return none

private def extractBoolVal? (v : Expr) : MetaM (Option Expr) := do
  return (matchApp? (← whnfR v) ``ProofLib.V4.Val.bool 1).map (·[0]!)

private def extractV128Val? (v : Expr) : MetaM (Option Expr) := do
  return (matchApp? (← whnfR v) ``ProofLib.V4.Val.v128 1).map (·[0]!)

private def matchNegOfIntAffine? (e : Expr) : MetaM (Option (Expr × Nat)) := do
  if let some a := matchApp? e.consumeMData ``HAdd.hAdd 6 then
    if let some oa := matchApp? a[5]!.consumeMData ``BitVec.ofInt 2 then
      if let some k ← extractIntLit? oa[1]! then
        if k < 0 then return some (a[4]!, (-k).toNat)
  return none

private def matchSmallAffineBv? (e : Expr) : MetaM (Option (Bool × Expr × Expr × Nat × Nat)) := do
  for (opNm, isAdd) in [(``HAdd.hAdd, true), (``HSub.hSub, false)] do
    if let some a := matchApp? e.consumeMData opNm 6 then
      if let some (n, k) ← extractBvLit? a[5]! then
        if isSmallLit k then return some (isAdd, a[4]!, a[5]!, n, k)
  return none

private def evalBaseOffAddr (ctx : Array Expr) (baseExpr keyExpr offExpr : Expr)
    (lemZero lemNat lemGen : Name) : MetaM (Expr × Expr) := do
  let w64 := mkConst ``ProofLib.V4.W.w64
  if let some k ← extractIntLit? offExpr then
    if k == 0 then
      if ← withTransparency .default <| isDefEq offExpr (mkApp (mkConst ``Int.ofNat) (mkNatLit 0)) then
        return (mkValInt w64 baseExpr, mkPurePf ctx lemZero #[keyExpr])
    else if k > 0 then
      let nLit := mkNatLit k.toNat
      if ← withTransparency .default <| isDefEq offExpr (mkApp (mkConst ``Int.ofNat) nLit) then
        let addr ← mkAppM ``HAdd.hAdd #[baseExpr, mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) nLit]
        return (mkValInt w64 addr, mkPurePf ctx lemNat #[keyExpr, nLit])
  let addr ← mkAppM ``HAdd.hAdd #[baseExpr, mkApp2 (mkConst ``BitVec.ofInt) (mkNatLit 64) offExpr]
  return (mkValInt w64 addr, mkPurePf ctx lemGen #[keyExpr, offExpr])

private def evalAddSubOpSafe (isSub : Bool) (ctx : Array Expr) (w a b : Expr) (nBits : Nat) :
    MetaM (Expr × Expr) := do
  let wBits := mkNatLit nBits
  let res ← mkAppM (if isSub then ``HSub.hSub else ``HAdd.hAdd) #[a, b]
  let pf0 := mkPurePf ctx (if isSub then ``evalCorePureOp_bin_sub else ``evalCorePureOp_bin_add) #[w, a, b]
  let (litA?, litB?) := (← extractBvLit? a, ← extractBvLit? b)
  if let (some (_, ka), some (_, kb)) := (litA?, litB?) then
    if isSmallLit ka && isSmallLit kb && (!isSub || nBits ≤ 32 || kb ≤ ka) then
      if let some hit ← tryFoldBvLit w res pf0 nBits (if isSub then ka + (2 ^ nBits) - kb else ka + kb) then return hit
  if let some (_, 0) := litB? then
    if let some hit ← tryLiftBvEq w res pf0 a (mkApp2 (mkConst (if isSub then ``bv_sub_zero else ``bv_add_zero)) wBits a) then return hit
    if let some hit ← tryLiftBvEq w res pf0 a (mkApp2 (mkConst (if isSub then ``bv_sub_ofInt_zero else ``bv_add_ofInt_zero)) wBits a) then return hit
  if !isSub then
    if let some (_, 0) := litA? then
      if let some hit ← tryLiftBvEq w res pf0 b (mkApp2 (mkConst ``BitVec.zero_add) wBits b) then return hit
      if let some hit ← tryLiftBvEq w res pf0 b (mkApp2 (mkConst ``bv_ofInt_zero_add) wBits b) then return hit
  if let some (_, kb) := litB? then
    if isSmallLit kb then
      if let some (base, kNeg) ← matchNegOfIntAffine? a then
        if isSmallLit kNeg then
          if isSub then
            let hStep := mkApp4 (mkConst ``bv_add_ofInt_neg_sub) wBits base (mkNatLit kNeg) (mkNatLit kb)
            if let some hit ← tryLiftBvEq w res pf0 (← mkAppM ``HAdd.hAdd #[base, ← mkNegOfInt wBits (kNeg + kb)]) hStep then return hit
          else if kNeg == kb then
            if let some hit ← tryLiftBvEq w res pf0 base (mkApp3 (mkConst ``bv_add_ofInt_neg_add_cancel) wBits base (mkNatLit kNeg)) then return hit
          else if kNeg < kb then
            let hLe ← mkDecideProof (← mkAppM ``LE.le #[mkNatLit kNeg, mkNatLit kb])
            let hStep := mkApp5 (mkConst ``bv_add_ofInt_neg_add_ge) wBits base (mkNatLit kNeg) (mkNatLit kb) hLe
            if let some hit ← tryLiftBvEq w res pf0 (← mkAppM ``HAdd.hAdd #[base, mkBvLitOfW w nBits (kb - kNeg)]) hStep then return hit
          else
            let hLe ← mkDecideProof (← mkAppM ``LE.le #[mkNatLit kb, mkNatLit kNeg])
            let hStep := mkApp5 (mkConst ``bv_add_ofInt_neg_add_lt) wBits base (mkNatLit kNeg) (mkNatLit kb) hLe
            if let some hit ← tryLiftBvEq w res pf0 (← mkAppM ``HAdd.hAdd #[base, ← mkNegOfInt wBits (kNeg - kb)]) hStep then return hit
      if let some (isAdd, base, c1, _, kc1) ← matchSmallAffineBv? a then
        let (assocLem, cVal, foldSub) := match isSub, isAdd with
          | false, true  => (``bv_add_add_const, (kc1 + kb) % (2 ^ nBits), false)
          | false, false => (``bv_sub_add_const, (kb + (2 ^ nBits) - kc1) % (2 ^ nBits), false)
          | true,  true  => (``bv_add_sub_const, (kc1 + (2 ^ nBits) - kb) % (2 ^ nBits), false)
          | true,  false => (``bv_sub_sub_const, (kc1 + kb) % (2 ^ nBits), true)
        let hAssoc := mkApp4 (mkConst assocLem) wBits base c1 b
        if cVal == 0 then
          let hStep ← mkEqTrans hAssoc (mkApp2 (mkConst (if foldSub then ``bv_sub_zero else ``bv_add_zero)) wBits base)
          if let some hit ← tryLiftBvEq w res pf0 base hStep then return hit
        else if isSmallLit cVal then
          let folded ← mkAppM (if foldSub then ``HSub.hSub else ``HAdd.hAdd) #[base, mkBvLitOfW w nBits cVal]
          if let some hit ← tryLiftBvEq w res pf0 folded hAssoc then return hit
    else if !isSub && kb < 2 ^ nBits && isSmallLit (2 ^ nBits - kb) then
      let kNeg := 2 ^ nBits - kb
      let isNegOfInt : Bool ← do
        if let some oa := matchApp? b.consumeMData ``BitVec.ofInt 2 then
          if let some kInt ← extractIntLit? oa[1]! then pure (kInt == -(Int.ofNat kNeg)) else pure false
        else pure false
      if let some (true, base, _, _, kc1) ← matchSmallAffineBv? a then
        if isNegOfInt then
          if kc1 == kNeg then
            let hStep := mkApp3 (mkConst ``bv_add_add_ofInt_neg_cancel) wBits base (mkNatLit kNeg)
            if let some hit ← tryLiftBvEq w res pf0 base hStep then return hit
          else if kNeg < kc1 then
            let hLe ← mkDecideProof (← mkAppM ``LE.le #[mkNatLit kNeg, mkNatLit kc1])
            let hStep := mkApp5 (mkConst ``bv_add_add_ofInt_neg_ge) wBits base (mkNatLit kc1) (mkNatLit kNeg) hLe
            if let some hit ← tryLiftBvEq w res pf0 (← mkAppM ``HAdd.hAdd #[base, mkBvLitOfW w nBits (kc1 - kNeg)]) hStep then return hit
          else
            let hLe ← mkDecideProof (← mkAppM ``LE.le #[mkNatLit kc1, mkNatLit kNeg])
            let hStep := mkApp5 (mkConst ``bv_add_add_ofInt_neg_lt) wBits base (mkNatLit kc1) (mkNatLit kNeg) hLe
            if let some hit ← tryLiftBvEq w res pf0 (← mkAppM ``HAdd.hAdd #[base, ← mkNegOfInt wBits (kNeg - kc1)]) hStep then return hit
        else
          let hMod := mkApp2 (mkConst ``Eq.refl [Level.succ Level.zero]) (mkConst ``Nat) (mkNatLit (2 ^ nBits))
          if kc1 == kNeg then
            let hStep := mkApp5 (mkConst ``bv_add_add_twos_neg_cancel) wBits base (mkNatLit kc1) (mkNatLit kb) hMod
            if let some hit ← tryLiftBvEq w res pf0 base hStep then return hit
          else if kNeg < kc1 then
            let hLe ← mkDecideProof (← mkAppM ``LE.le #[mkNatLit kNeg, mkNatLit kc1])
            let hStep := mkAppN (mkConst ``bv_add_add_twos_neg_ge) #[wBits, base, mkNatLit kc1, mkNatLit kb, mkNatLit kNeg, hLe, hMod]
            if let some hit ← tryLiftBvEq w res pf0 (← mkAppM ``HAdd.hAdd #[base, mkBvLitOfW w nBits (kc1 - kNeg)]) hStep then return hit
          else
            let hLe ← mkDecideProof (← mkAppM ``LE.le #[mkNatLit kc1, mkNatLit kNeg])
            let hStep := mkAppN (mkConst ``bv_add_add_twos_neg_lt) #[wBits, base, mkNatLit kc1, mkNatLit kb, mkNatLit kNeg, hLe, hMod]
            if let some hit ← tryLiftBvEq w res pf0 (← mkAppM ``HAdd.hAdd #[base, ← mkNegOfInt wBits (kNeg - kc1)]) hStep then return hit
      if !isNegOfInt then
        if let some (base, kA) ← matchNegOfIntAffine? a then
          if isSmallLit kA then
            let hMod := mkApp2 (mkConst ``Eq.refl [Level.succ Level.zero]) (mkConst ``Nat) (mkNatLit (2 ^ nBits))
            let hStep := mkAppN (mkConst ``bv_add_ofInt_neg_add_twos_neg) #[wBits, base, mkNatLit kA, mkNatLit kb, mkNatLit kNeg, hMod]
            if let some hit ← tryLiftBvEq w res pf0 (← mkAppM ``HAdd.hAdd #[base, ← mkNegOfInt wBits (kA + kNeg)]) hStep then return hit
  if !isSub && nBits == 64 then
    if let (some aa, some ba) := (matchApp? a.consumeMData ``HAnd.hAnd 6, matchApp? b.consumeMData ``HAnd.hAnd 6) then
      if let (some (64, m1), some (64, m2)) := (← extractBvLit? aa[5]!, ← extractBvLit? ba[5]!) then
        if m1 == 2 ^ 64 - 4096 && m2 == 4095 then
          if ← withTransparency .reducible <| isDefEq aa[4]! ba[4]! then
            if let some hit ← tryLiftBvEq w res pf0 aa[4]! (mkApp (mkConst ``bv64_page_add_off) aa[4]!) then return hit
  return (mkValInt w res, pf0)

private def evalShiftOpSafe (ctx : Array Expr) (w a b : Expr) (nBits : Nat)
    (lem : Name) (mkOp : Expr → Expr → MetaM Expr) (fold? : Option (Nat → Nat → Nat) := none) :
    MetaM (Expr × Expr) := do
  let wBits := mkNatLit nBits
  let pf0 := mkPurePf ctx lem #[w, a, b]
  if let some (_, kb) ← extractBvLit? b then
    if isSmallLit kb then
      let s := kb % nBits
      let resLit ← mkOp a (mkNatLit s)
      if nBits ≤ 32 then
        if let (some f, some (_, ka)) := (fold?, ← extractBvLit? a) then
          if isTinyBitLit ka then
            if let some hit ← tryFoldBvLit w resLit pf0 nBits (f ka s) then return hit
      return (mkValInt w resLit, pf0)
  return (mkValInt w (← mkOp a (← mkAppM ``HMod.hMod #[mkApp2 (mkConst ``BitVec.toNat) wBits b, wBits])), pf0)

private def evalSimpleBinOp (ctx : Array Expr) (w a b : Expr) (nBits : Nat)
    (opNm lem : Name) (allow64 : Bool) (fold : Nat → Nat → Nat) : MetaM (Expr × Expr) := do
  let wBits := mkNatLit nBits
  let (res, pf0) := (← mkAppM opNm #[a, b], mkPurePf ctx lem #[w, a, b])
  let (litA?, litB?) := (← extractBvLit? a, ← extractBvLit? b)
  if let (some (_, ka), some (_, kb)) := (litA?, litB?) then
    if opNm == ``HAnd.hAnd || opNm == ``HOr.hOr || opNm == ``HXor.hXor then
      let val := (fold ka kb) % (2 ^ nBits)
      let lit := mkBvLitOfW w nBits val
      let bvLem := if opNm == ``HAnd.hAnd then ``bv_and_ofNat_eq
        else if opNm == ``HOr.hOr then ``bv_or_ofNat_eq
        else ``bv_xor_ofNat_eq
      let hEq := mkApp5 (mkConst bvLem) wBits (mkNatLit ka) (mkNatLit kb) (mkNatLit val)
        (mkApp2 (mkConst ``Eq.refl [Level.succ Level.zero]) (mkConst ``Nat) (mkNatLit val))
      if let some hit ← tryLiftBvEq w res pf0 lit hEq then return hit
    else if allow64 || nBits ≤ 32 then
      if (if allow64 then isSmallLit ka && isSmallLit kb else isTinyBitLit ka && isTinyBitLit kb) then
        if let some hit ← tryFoldBvLit w res pf0 nBits (fold ka kb) then return hit
  if opNm == ``HOr.hOr then
    if let some (_, 0) := litA? then
      if let some hit ← tryLiftBvEq w res pf0 b (mkApp2 (mkConst ``bv_zero_or) wBits b) then return hit
    if let some (_, 0) := litB? then
      if let some hit ← tryLiftBvEq w res pf0 a (mkApp2 (mkConst ``bv_or_zero) wBits a) then return hit
  if opNm == ``HAnd.hAnd then
    let z := mkBvLitOfW w nBits 0
    if let some (_, 0) := litA? then
      if let some hit ← tryLiftBvEq w res pf0 z (mkApp2 (mkConst ``bv_zero_and) wBits b) then return hit
    if let some (_, 0) := litB? then
      if let some hit ← tryLiftBvEq w res pf0 z (mkApp2 (mkConst ``bv_and_zero) wBits a) then return hit
  if opNm == ``HXor.hXor then
    if let some (_, 0) := litA? then
      if let some hit ← tryLiftBvEq w res pf0 b (mkApp2 (mkConst ``bv_zero_xor) wBits b) then return hit
    if let some (_, 0) := litB? then
      if let some hit ← tryLiftBvEq w res pf0 a (mkApp2 (mkConst ``bv_xor_zero) wBits a) then return hit
  return (mkValInt w res, pf0)

private def evalBinOpSafe (ctx : Array Expr) (bop w a b : Expr) (nBits : Nat) : MetaM (Expr × Expr) := do
  let wBits := mkNatLit nBits
  match (← whnfR bop).getAppFn.constName? with
  | some ``ProofLib.V4.BinOp.add => evalAddSubOpSafe false ctx w a b nBits
  | some ``ProofLib.V4.BinOp.sub => evalAddSubOpSafe true ctx w a b nBits
  | some ``ProofLib.V4.BinOp.mul => evalSimpleBinOp ctx w a b nBits ``HMul.hMul ``evalCorePureOp_bin_mul true (· * ·)
  | some ``ProofLib.V4.BinOp.and => evalSimpleBinOp ctx w a b nBits ``HAnd.hAnd ``evalCorePureOp_bin_and false (· &&& ·)
  | some ``ProofLib.V4.BinOp.or  => evalSimpleBinOp ctx w a b nBits ``HOr.hOr ``evalCorePureOp_bin_or false (· ||| ·)
  | some ``ProofLib.V4.BinOp.xor => evalSimpleBinOp ctx w a b nBits ``HXor.hXor ``evalCorePureOp_bin_xor false (· ^^^ ·)
  | some ``ProofLib.V4.BinOp.shl =>
      evalShiftOpSafe ctx w a b nBits ``evalCorePureOp_bin_shl
        (fun x s => mkAppM ``HShiftLeft.hShiftLeft #[x, s]) (some fun ka s => (ka <<< s) % (2 ^ nBits))
  | some ``ProofLib.V4.BinOp.lshr =>
      evalShiftOpSafe ctx w a b nBits ``evalCorePureOp_bin_lshr
        (fun x s => mkAppM ``HShiftRight.hShiftRight #[x, s]) (some fun ka s => ka >>> s)
  | some ``ProofLib.V4.BinOp.ashr =>
      evalShiftOpSafe ctx w a b nBits ``evalCorePureOp_bin_ashr (fun x s => pure (mkApp3 (mkConst ``BitVec.sshiftRight) wBits x s))
  | some ``ProofLib.V4.BinOp.rol =>
      evalShiftOpSafe ctx w a b nBits ``evalCorePureOp_bin_rol (fun x s => pure (mkApp3 (mkConst ``BitVec.rotateLeft) wBits x s))
  | some ``ProofLib.V4.BinOp.ror =>
      evalShiftOpSafe ctx w a b nBits ``evalCorePureOp_bin_ror (fun x s => pure (mkApp3 (mkConst ``BitVec.rotateRight) wBits x s))
        (some fun ka s => ((ka >>> s) ||| ((ka <<< (nBits - s)) &&& (2 ^ nBits - 1))) % (2 ^ nBits))
  | _ => return (mkValInt w (mkApp4 (mkConst ``ProofLib.V4.evalBinOp) bop w a b), mkPurePf ctx ``evalCorePureOp_bin #[bop, w, a, b])

private def evalCmpOpSafe (ctx : Array Expr) (p w a b : Expr) : MetaM (Expr × Expr) := do
  let spec? : Option (Name × Name × Bool) := match (← whnfR p).getAppFn.constName? with
    | some ``ProofLib.V4.CmpPred.eq  => some (``BEq.beq, ``evalCorePureOp_cmp_eq, false)
    | some ``ProofLib.V4.CmpPred.ne  => some (``bne, ``evalCorePureOp_cmp_ne, false)
    | some ``ProofLib.V4.CmpPred.ult => some (``BitVec.ult, ``evalCorePureOp_cmp_ult, false)
    | some ``ProofLib.V4.CmpPred.ule => some (``BitVec.ule, ``evalCorePureOp_cmp_ule, false)
    | some ``ProofLib.V4.CmpPred.ugt => some (``BitVec.ult, ``evalCorePureOp_cmp_ugt, true)
    | some ``ProofLib.V4.CmpPred.uge => some (``BitVec.ule, ``evalCorePureOp_cmp_uge, true)
    | some ``ProofLib.V4.CmpPred.slt => some (``BitVec.slt, ``evalCorePureOp_cmp_slt, false)
    | some ``ProofLib.V4.CmpPred.sle => some (``BitVec.sle, ``evalCorePureOp_cmp_sle, false)
    | some ``ProofLib.V4.CmpPred.sgt => some (``BitVec.slt, ``evalCorePureOp_cmp_sgt, true)
    | some ``ProofLib.V4.CmpPred.sge => some (``BitVec.sle, ``evalCorePureOp_cmp_sge, true)
    | _ => none
  let (res, pf0) ← match spec? with
    | some (opNm, lem, swap) => pure (← mkAppM opNm (if swap then #[b, a] else #[a, b]), mkPurePf ctx lem #[w, a, b])
    | none => pure (mkApp4 (mkConst ``ProofLib.V4.evalCmpPred) p w a b, mkPurePf ctx ``evalCorePureOp_cmp #[p, w, a, b])
  tryFoldBoolPair a b res pf0

private def evalUnOpSafe (ctx : Array Expr) (uop w a : Expr) (nBits : Nat) : MetaM (Expr × Expr) := do
  let wBits := mkNatLit nBits
  let mkNatUn (fnNm lem : Name) : MetaM (Expr × Expr) :=
    return (mkValInt w (mkApp2 (mkConst ``BitVec.ofNat) wBits (mkApp2 (mkConst fnNm) wBits a)), mkPurePf ctx lem #[w, a])
  match (← whnfR uop).getAppFn.constName? with
  | some ``ProofLib.V4.UnOp.neg =>
      let (res, pf0) := (← mkAppM ``Neg.neg #[a], mkPurePf ctx ``evalCorePureOp_un_neg #[w, a])
      if let some (_, ka) ← extractBvLit? a then
        if isSmallLit ka && nBits ≤ 32 then
          if let some hit ← tryFoldBvLit w res pf0 nBits ((2 ^ nBits - ka) % (2 ^ nBits)) then return hit
      return (mkValInt w res, pf0)
  | some ``ProofLib.V4.UnOp.not =>
      let (res, pf0) := (← mkAppM ``Complement.complement #[a], mkPurePf ctx ``evalCorePureOp_un_not #[w, a])
      if let some (_, ka) ← extractBvLit? a then
        if isTinyBitLit ka && nBits ≤ 32 then
          if let some hit ← tryFoldBvLit w res pf0 nBits ((2 ^ nBits - 1) - ka) then return hit
      return (mkValInt w res, pf0)
  | some ``ProofLib.V4.UnOp.clz    => mkNatUn ``ProofLib.V4.bvClz ``evalCorePureOp_un_clz
  | some ``ProofLib.V4.UnOp.ctz    => mkNatUn ``ProofLib.V4.bvCtz ``evalCorePureOp_un_ctz
  | some ``ProofLib.V4.UnOp.popcnt => mkNatUn ``ProofLib.V4.bvPopcnt ``evalCorePureOp_un_popcnt
  | some ``ProofLib.V4.UnOp.bswap  => return (mkValInt w (mkApp2 (mkConst ``ProofLib.V4.bvBswap) w a), mkPurePf ctx ``evalCorePureOp_un_bswap #[w, a])
  | some ``ProofLib.V4.UnOp.rbit   => return (mkValInt w (mkApp2 (mkConst ``ProofLib.V4.bvRbit) wBits a), mkPurePf ctx ``evalCorePureOp_un_rbit #[w, a])
  | _ => return (mkValInt w (mkApp3 (mkConst ``ProofLib.V4.evalUnOp) uop w a), mkPurePf ctx ``evalCorePureOp_un #[uop, w, a])

private def evalSelectBranch (ctx pfx : Array Expr) (c a b ty : Expr) (wrap : Expr → Expr)
    (lemT lemF lemG : Name) : Expr × Expr :=
  let cW := c.consumeMData
  if cW.isConstOf ``Bool.true then (wrap a, mkPurePf ctx lemT (pfx ++ #[a, b]))
  else if cW.isConstOf ``Bool.false then (wrap b, mkPurePf ctx lemF (pfx ++ #[a, b]))
  else (wrap (mkBoolIte ty c a b), mkPurePf ctx lemG (pfx ++ #[c, a, b]))

private def evalBoolBinOp (ctx : Array Expr) (b0 b1 : Expr)
    (absorb : Bool) (opNm lemAbsL lemIdL lemAbsR lemIdR lemGen : Name) : Expr × Expr :=
  let (absNm, idNm) := if absorb then (``Bool.true, ``Bool.false) else (``Bool.false, ``Bool.true)
  let absVal := mkValBool (mkConst absNm)
  if b0.consumeMData.isConstOf absNm then (absVal, mkPurePf ctx lemAbsL #[b1])
  else if b0.consumeMData.isConstOf idNm  then (mkValBool b1, mkPurePf ctx lemIdL #[b1])
  else if b1.consumeMData.isConstOf absNm then (absVal, mkPurePf ctx lemAbsR #[b0])
  else if b1.consumeMData.isConstOf idNm  then (mkValBool b0, mkPurePf ctx lemIdR #[b0])
  else (mkValBool (mkApp2 (mkConst opNm) b0 b1), mkPurePf ctx lemGen #[b0, b1])

private def evalCorePureOpSafe? (symAddr ab tlsBase : Expr) (pop' : Expr) (argVals : List Expr) :
    MetaM (Option (Expr × Expr)) := do
  let ctx := #[symAddr, ab, tlsBase]
  match pop'.getAppFn.constName?, pop'.getAppArgs, argVals with
  | some ``ProofLib.V4.CorePureOp.const, #[w, v], [] => return some (mkValInt w v, mkPurePf ctx ``evalCorePureOp_const #[w, v])
  | some ``ProofLib.V4.CorePureOp.const128, #[v], [] => return some (mkApp (mkConst ``ProofLib.V4.Val.v128) v, mkPurePf ctx ``evalCorePureOp_const128 #[v])
  | some ``ProofLib.V4.CorePureOp.constBool, #[b], [] => return some (mkValBool b, mkPurePf ctx ``evalCorePureOp_constBool #[b])
  | some ``ProofLib.V4.CorePureOp.tlsBase, #[], [] => return some (mkValInt (mkConst ``ProofLib.V4.W.w64) tlsBase, mkPurePf ctx ``evalCorePureOp_tlsBase)
  | some ``ProofLib.V4.CorePureOp.allocaAddr, #[slot, off], [] =>
      return some (← evalBaseOffAddr ctx (mkApp ab slot) slot off ``evalCorePureOp_allocaAddr_zero ``evalCorePureOp_allocaAddr_ofNat ``evalCorePureOp_allocaAddr)
  | some ``ProofLib.V4.CorePureOp.symAddr, #[sym, off], [] =>
      return some (← evalBaseOffAddr ctx (mkApp symAddr sym) sym off ``evalCorePureOp_symAddr_zero ``evalCorePureOp_symAddr_ofNat ``evalCorePureOp_symAddr)
  | some ``ProofLib.V4.CorePureOp.bin, #[bop, w], [va, vb] =>
      if let (some nBits, some a, some b) := (← extractWBits? w, ← extractIntVal? va w, ← extractIntVal? vb w) then
        return some (← evalBinOpSafe ctx bop w a b nBits)
  | some ``ProofLib.V4.CorePureOp.un, #[uop, w], [va] =>
      if let (some nBits, some a) := (← extractWBits? w, ← extractIntVal? va w) then
        return some (← evalUnOpSafe ctx uop w a nBits)
  | some ``ProofLib.V4.CorePureOp.cmp, #[p, w], [va, vb] =>
      if let (some _, some a, some b) := (← extractWBits? w, ← extractIntVal? va w, ← extractIntVal? vb w) then
        return some (← evalCmpOpSafe ctx p w a b)
  | some ``ProofLib.V4.CorePureOp.ovf, #[p, w], [va, vb] =>
      if let (some _, some a, some b) := (← extractWBits? w, ← extractIntVal? va w, ← extractIntVal? vb w) then
        return some (← tryFoldBoolPair a b (mkApp4 (mkConst ``ProofLib.V4.evalOvfPred) p w a b) (mkPurePf ctx ``evalCorePureOp_ovf #[p, w, a, b]))
  | some ``ProofLib.V4.CorePureOp.ovf, #[p, w], [va] =>
      if let some nBits ← extractWBits? w then
        if (← whnfR p).isConstOf ``ProofLib.V4.OvfPred.negS then
          if let some a ← extractIntVal? va w then
            let z := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit nBits) (mkNatLit 0)
            return some (mkValBool (mkApp4 (mkConst ``ProofLib.V4.evalOvfPred) p w a z), mkPurePf ctx ``evalCorePureOp_ovf_negS #[w, a])
  | some nm, #[src, dst], [va] =>
      if let (some srcBits, some dstBits, some a) := (← extractWBits? src, ← extractWBits? dst, ← extractIntVal? va src) then
        let (srcBitsE, dstBitsE) := (mkNatLit srcBits, mkNatLit dstBits)
        match nm with
        | ``ProofLib.V4.CorePureOp.zext =>
            let (res, pf0) := (mkApp3 (mkConst ``BitVec.zeroExtend) srcBitsE dstBitsE a, mkPurePf ctx ``evalCorePureOp_zext #[src, dst, a])
            if let some (_, ka) ← extractBvLit? a then
              if isSmallLit ka then if let some hit ← tryFoldBvLit dst res pf0 dstBits ka then return some hit
            return some (mkValInt dst res, pf0)
        | ``ProofLib.V4.CorePureOp.sext =>
            return some (mkValInt dst (mkApp3 (mkConst ``BitVec.signExtend) srcBitsE dstBitsE a), mkPurePf ctx ``evalCorePureOp_sext #[src, dst, a])
        | ``ProofLib.V4.CorePureOp.trunc =>
            let (res, pf0) := (mkApp3 (mkConst ``BitVec.truncate) srcBitsE dstBitsE a, mkPurePf ctx ``evalCorePureOp_trunc #[src, dst, a])
            if dstBits ≤ srcBits then
              if let some za := matchApp? a.consumeMData ``BitVec.zeroExtend 3 then
                if ← isDefEq za[0]! dstBitsE then
                  let hLe ← mkDecideProof (← mkAppM ``LE.le #[dstBitsE, srcBitsE])
                  if let some hit ← tryLiftBvEq dst res pf0 za[2]! (mkApp4 (mkConst ``bv_trunc_zext_self) dstBitsE srcBitsE hLe za[2]!) then
                    return some hit
            if let some (_, ka) ← extractBvLit? a then
              if isSmallLit ka then if let some hit ← tryFoldBvLit dst res pf0 dstBits ka then return some hit
            return some (mkValInt dst res, pf0)
        | _ => pure ()
  | some ``ProofLib.V4.CorePureOp.insertBits, #[w, lo, width], [va, vb] =>
      if let (some nBits, some a, some b) := (← extractWBits? w, ← extractIntVal? va w, ← extractIntVal? vb w) then
        let wBits := mkNatLit nBits
        let res := mkApp5 (mkConst ``ProofLib.V4.bvInsertBits) wBits lo width a b
        let pf0 := mkPurePf ctx ``evalCorePureOp_insertBits #[w, lo, width, a, b]
        if let (some (_, ka), some (_, kb), some loN, some wN) :=
            (← extractBvLit? a, ← extractBvLit? b, ← evalNatLit? lo, ← evalNatLit? width) then
          let modN := 2 ^ nBits
          let lowMask := (2 ^ wN - 1) % modN
          let mask := (lowMask <<< loN) % modN
          let val := (((ka % modN) &&& (modN - 1 - mask)) ||| ((((kb % modN) &&& lowMask) <<< loN) % modN)) % modN
          let lit := mkBvLitOfW w nBits val
          let hEq := mkAppN (mkConst ``bvInsertBits_ofNat_eq)
            #[wBits, mkNatLit loN, mkNatLit wN, mkNatLit ka, mkNatLit kb, mkNatLit val,
              mkApp2 (mkConst ``Eq.refl [Level.succ Level.zero]) (mkConst ``Nat) (mkNatLit val)]
          if let some hit ← tryLiftBvEq w res pf0 lit hEq then return some hit
        return some (mkValInt w res, pf0)
  | some ``ProofLib.V4.CorePureOp.insertLane128, #[lo, width], [va, vb] =>
      if let (some a, some b) := (← extractV128Val? va, ← extractV128Val? vb) then
        return some (mkApp (mkConst ``ProofLib.V4.Val.v128) (mkApp5 (mkConst ``ProofLib.V4.bvInsertBits) (mkNatLit 128) lo width a b),
          mkPurePf ctx ``evalCorePureOp_insertLane128 #[lo, width, a, b])
  | some ``ProofLib.V4.CorePureOp.parity8, #[], [va] =>
      if let some a ← extractIntVal? va (mkConst ``ProofLib.V4.W.w8) then
        let res ← mkAppM ``BEq.beq #[← mkAppM ``HMod.hMod #[← mkAppM ``ProofLib.V4.bvPopcnt #[a], mkNatLit 2], mkNatLit 0]
        return some (mkValBool res, mkPurePf ctx ``evalCorePureOp_parity8 #[a])
  | some nm, #[w], [va, vb, vc] =>
      let carry? := match nm with
        | ``ProofLib.V4.CorePureOp.adc       => some (``ProofLib.V4.evalAdc, ``evalCorePureOp_adc, true)
        | ``ProofLib.V4.CorePureOp.adcCarry  => some (``ProofLib.V4.evalAdcCarry, ``evalCorePureOp_adcCarry, false)
        | ``ProofLib.V4.CorePureOp.adcOvf    => some (``ProofLib.V4.evalAdcOvf, ``evalCorePureOp_adcOvf, false)
        | ``ProofLib.V4.CorePureOp.sbb       => some (``ProofLib.V4.evalSbb, ``evalCorePureOp_sbb, true)
        | ``ProofLib.V4.CorePureOp.sbbBorrow => some (``ProofLib.V4.evalSbbBorrow, ``evalCorePureOp_sbbBorrow, false)
        | ``ProofLib.V4.CorePureOp.sbbOvf    => some (``ProofLib.V4.evalSbbOvf, ``evalCorePureOp_sbbOvf, false)
        | _ => none
      if let some (evalFn, lem, isInt) := carry? then
        if let (some _, some a, some b, some c) := (← extractWBits? w, ← extractIntVal? va w, ← extractIntVal? vb w, ← extractBoolVal? vc) then
          let res := mkApp4 (mkConst evalFn) w a b c
          return some (if isInt then mkValInt w res else mkValBool res, mkPurePf ctx lem #[w, a, b, c])
      if nm == ``ProofLib.V4.CorePureOp.select then
        if let some c ← extractBoolVal? va then
          let ty' ← whnfR w
          if let some wa := matchApp? ty' ``ProofLib.V4.Ty.int 1 then
            let wi := wa[0]!
            if let (some a, some b) := (← extractIntVal? vb wi, ← extractIntVal? vc wi) then
              let wiBits := match ← extractWBits? wi with | some n => mkNatLit n | none => mkApp (mkConst ``ProofLib.V4.W.bits) wi
              return some (evalSelectBranch ctx #[wi] c a b (mkApp (mkConst ``BitVec) wiBits)
                (mkValInt wi) ``evalCorePureOp_select_int_true ``evalCorePureOp_select_int_false ``evalCorePureOp_select_int)
          else if ty'.isConstOf ``ProofLib.V4.Ty.bool then
            if let (some a, some b) := (← extractBoolVal? vb, ← extractBoolVal? vc) then
              return some (evalSelectBranch ctx #[] c a b (mkConst ``Bool) mkValBool
                ``evalCorePureOp_select_bool_true ``evalCorePureOp_select_bool_false ``evalCorePureOp_select_bool)
          else if ty'.isConstOf ``ProofLib.V4.Ty.v128 then
            if let (some a, some b) := (← extractV128Val? vb, ← extractV128Val? vc) then
              return some (evalSelectBranch ctx #[] c a b (mkApp (mkConst ``BitVec) (mkNatLit 128))
                (mkApp (mkConst ``ProofLib.V4.Val.v128)) ``evalCorePureOp_select_v128_true ``evalCorePureOp_select_v128_false ``evalCorePureOp_select_v128)
  | some ``ProofLib.V4.CorePureOp.boolNot, #[], [v0] =>
      if let some b0 ← extractBoolVal? v0 then
        if b0.consumeMData.isConstOf ``Bool.true then return some (mkValBool (mkConst ``Bool.false), mkPurePf ctx ``evalCorePureOp_boolNot_true)
        if b0.consumeMData.isConstOf ``Bool.false then return some (mkValBool (mkConst ``Bool.true), mkPurePf ctx ``evalCorePureOp_boolNot_false)
        return some (mkValBool (mkApp (mkConst ``not) b0), mkPurePf ctx ``evalCorePureOp_boolNot #[b0])
  | some nm, #[], [v0, v1] =>
      if let (some b0, some b1) := (← extractBoolVal? v0, ← extractBoolVal? v1) then
        match nm with
        | ``ProofLib.V4.CorePureOp.boolAnd =>
            return some (evalBoolBinOp ctx b0 b1 false ``and ``evalCorePureOp_boolAnd_false_left ``evalCorePureOp_boolAnd_true_left
              ``evalCorePureOp_boolAnd_false_right ``evalCorePureOp_boolAnd_true_right ``evalCorePureOp_boolAnd)
        | ``ProofLib.V4.CorePureOp.boolOr =>
            return some (evalBoolBinOp ctx b0 b1 true ``or ``evalCorePureOp_boolOr_true_left ``evalCorePureOp_boolOr_false_left
              ``evalCorePureOp_boolOr_true_right ``evalCorePureOp_boolOr_false_right ``evalCorePureOp_boolOr)
        | ``ProofLib.V4.CorePureOp.boolXor =>
            if b0.consumeMData.isConstOf ``Bool.false then return some (mkValBool b1, mkPurePf ctx ``evalCorePureOp_boolXor_false_left #[b1])
            if b0.consumeMData.isConstOf ``Bool.true then return some (mkValBool (mkApp (mkConst ``not) b1), mkPurePf ctx ``evalCorePureOp_boolXor_true_left #[b1])
            return some (mkValBool (← mkAppM ``bne #[b0, b1]), mkPurePf ctx ``evalCorePureOp_boolXor #[b0, b1])
        | _ => pure ()
  | _, _, _ => pure ()
  return none

/-- **Kernel-Safe Shared Pure-Op Evaluator (`evalCorePureOpSafe`)**:
    Returns `(newVal, pf : evalCorePureOp symAddr ab tlsBase pop argVals = newVal)` using
    parametric `evalCorePureOp_*` theorems while keeping `> 2^32` `BitVec 64` literals opaque
    to kernel WHNF. -/
def evalCorePureOpSafe (symAddr ab tlsBase pop : Expr) (argVals : List Expr) :
    MetaM (Expr × Expr) := do
  if let some res ← evalCorePureOpSafe? symAddr ab tlsBase (← whnfR pop) argVals then return res
  let raw := mkApp5 (mkConst ``ProofLib.V4.evalCorePureOp) symAddr ab tlsBase pop
    (packListPrefix (mkConst ``ProofLib.V4.Val) argVals none)
  return (raw, ← mkEqRefl raw)

/-- Alias for `evalCorePureOpSafe` matching ProofLib V5 naming conventions. -/
abbrev evalV5PureDefEq := evalCorePureOpSafe

end

end ProofLib.Core.V5
