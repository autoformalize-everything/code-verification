/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import AsmCore.Pure.Bytes

/-!
# ProofLib V4 Clean-Slate Core IR (`ProofLib.Core.V4.Core.IR`)

- **Layer / Role**: ISA-agnostic verification core (`prooflib-core`, `Role::Proof`, zero `Arm64`
  and zero target-ISA imports).
- **Contract Version**: `4.0.0` (frozen clean-slate V4 core IR).
- **Design**:
  1. **Closed width enums (`W`, `MemW`)**: eliminate illegal integer/memory widths by construction;
     byte/halfword values (`w8`/`w16`) are first-class alongside `w32`/`w64` and `v128`.
  2. **Exploded `bool` flags & fixed-polarity carry**: zero `Val.flags` or ISA flag-struct type.
     Live condition flags explode into `Ty.bool` SSA values; core `adc`/`sbb` fix one carry/borrow
     polarity (architectures with inverted borrow polarity insert one `boolNot` at Layer 1).
  3. **Total `CorePureOp` + `Op.assert`**: every pure operator is total across all bit-patterns;
     architectural fault preconditions (division by zero, quotient overflow, alignment checks)
     lower explicitly to `Op.assert`.
  4. **Pure-only table-driven `Op.isaRaw`**: `isaRaw` carries only a `RawId` and argument indices;
     its `(RawEffect × RawTiming × List Ty)` metadata lives exclusively in the per-ISA table so
     constant-time timing safety (`ditSafe | leakInputs | varTime`) is checked uniformly.
  5. **Clean-slate memory & control ops**: LL/SC `storeExcl` (returning `bool`), whitelisted
     ISA-neutral `Op.syscall` + `CorePureOp.tlsBase`, flat block-argument CFG (`V4Fn`),
     `Term.switch` (default unreachable), and unified `Term.unreachable`.
-/

set_option autoImplicit false

public section

namespace ProofLib.V4

open AsmCore

/-- Frozen contract version stamp for the ProofLib V4 core IR and WP interfaces. -/
@[expose] def v4ContractVersion : String := "4.0.0"

/-! ## 1. Interned Identifiers -/

/-- Basic block index into `V4Fn.blocks`. -/
abbrev BlockId := Nat

/-- Interned symbol table identifier. -/
abbrev SymId := Nat

/-- Local escaped stack-allocation slot identifier. -/
abbrev AllocaId := Nat

/-- De Bruijn SSA variable index (`0` = most recently defined value in the current block). -/
abbrev VarId := Nat

/-- Interned pure-island opcode identifier resolved via an ISA's `RawId` table. -/
abbrev RawId := Nat

/-- Interned calling-convention identifier resolved via an ISA's `CallConvTable`. -/
abbrev CallConvId := Nat

/-! ## 2. Closed Widths, Types, and Values -/

/-- Closed scalar integer bit-widths (`8`, `16`, `32`, `64`). -/
inductive W where
  | w8
  | w16
  | w32
  | w64
  deriving Repr, Inhabited

@[expose] section
deriving instance DecidableEq for W
end

instance : BEq W where
  beq
    | .w8, .w8 => true
    | .w16, .w16 => true
    | .w32, .w32 => true
    | .w64, .w64 => true
    | _, _ => false

namespace W

/-- Bit-width of a scalar integer width `w`. -/
@[expose, reducible] def bits : W → Nat
  | .w8 => 8
  | .w16 => 16
  | .w32 => 32
  | .w64 => 64

/-- Byte-width of a scalar integer width `w`. -/
@[expose, reducible] def bytes : W → Nat
  | .w8 => 1
  | .w16 => 2
  | .w32 => 4
  | .w64 => 8

theorem bits_pos (w : W) : 0 < w.bits := by
  cases w <;> decide

theorem bytes_mul_eight (w : W) : w.bytes * 8 = w.bits := by
  cases w <;> rfl

end W

/-- Closed memory-access widths (`1`, `2`, `4`, `8`, `16` bytes). -/
inductive MemW where
  | w8
  | w16
  | w32
  | w64
  | w128
  deriving Repr, Inhabited

@[expose] section
deriving instance DecidableEq for MemW
end

instance : BEq MemW where
  beq
    | .w8, .w8 => true
    | .w16, .w16 => true
    | .w32, .w32 => true
    | .w64, .w64 => true
    | .w128, .w128 => true
    | _, _ => false

namespace MemW

/-- Byte-width of a memory access `w`. -/
@[expose, reducible] def bytes : MemW → Nat
  | .w8 => 1
  | .w16 => 2
  | .w32 => 4
  | .w64 => 8
  | .w128 => 16

/-- Bit-width of a memory access `w`. -/
@[expose, reducible] def bits : MemW → Nat
  | .w8 => 8
  | .w16 => 16
  | .w32 => 32
  | .w64 => 64
  | .w128 => 128

theorem bytes_pos (w : MemW) : 0 < w.bytes := by
  cases w <;> decide

end MemW

/-- SSA value types: closed scalar integers, 128-bit vectors, and exploded boolean flags. -/
inductive Ty where
  | int (w : W)
  | v128
  | bool
  deriving Repr, Inhabited

@[expose] section
deriving instance DecidableEq for Ty
end

instance : BEq Ty where
  beq
    | .int w1, .int w2 => w1 == w2
    | .v128, .v128 => true
    | .bool, .bool => true
    | _, _ => false

/-- Value type produced or consumed by a memory access of width `w`. -/
@[expose, reducible] def MemW.toTy : MemW → Ty
  | .w8 => .int .w8
  | .w16 => .int .w16
  | .w32 => .int .w32
  | .w64 => .int .w64
  | .w128 => .v128

/-- Runtime SSA values (zero packed flags value; live condition bits are `.bool`). -/
inductive Val where
  | int (w : W) (v : BitVec w.bits)
  | v128 (v : BitVec 128)
  | bool (b : Bool)
  deriving Repr

@[expose] section
deriving instance DecidableEq for Val
end

instance : Inhabited Val := ⟨.int .w64 0#64⟩

namespace Val

/-- Static type tag of a runtime value. -/
@[expose, reducible] def ty : Val → Ty
  | .int w _ => .int w
  | .v128 _ => .v128
  | .bool _ => .bool

/-- Canonical zero/false default value for type `ty`. -/
@[expose, reducible] def default : Ty → Val
  | .int w => .int w (BitVec.ofNat w.bits 0)
  | .v128 => .v128 0#128
  | .bool => .bool false

theorem default_ty (ty : Ty) : (Val.default ty).ty = ty := by
  cases ty <;> rfl

/-- Extract an integer of width `w` (defaulting to `0` on width or tag mismatch). -/
@[expose] def asInt (w : W) : Val → BitVec w.bits
  | .int w' v =>
      if h : w' = w then h ▸ v else BitVec.ofNat w.bits 0
  | .v128 v =>
      match w with
      | .w8 => 0#8
      | .w16 => 0#16
      | .w32 => 0#32
      | .w64 => v.truncate 64
  | _ => BitVec.ofNat w.bits 0

/-- Extract a 64-bit integer value (low 64 bits for `.v128`, `0#64` on mismatch). -/
@[expose, reducible] def as64 : Val → BitVec 64
  | .int .w64 v => v
  | .v128 v => v.truncate 64
  | _ => 0#64

/-- Extract a 128-bit vector value (`0#128` on mismatch). -/
@[expose, reducible] def as128 : Val → BitVec 128
  | .v128 v => v
  | _ => 0#128

/-- Extract a boolean value (`false` on mismatch). -/
@[expose, reducible] def asBool : Val → Bool
  | .bool b => b
  | _ => false

theorem asInt_int (w : W) (v : BitVec w.bits) : Val.asInt w (.int w v) = v := by
  simp [Val.asInt]

/-- Encode `v` as `w.bytes` little-endian bytes for a memory store of width `w`. -/
@[expose] def encodeLE (w : MemW) (v : Val) : List (BitVec 8) :=
  match w with
  | .w8 => [v.asInt .w8]
  | .w16 => AsmCore.leBytes16 (v.asInt .w16)
  | .w32 => AsmCore.leBytes32 (v.asInt .w32)
  | .w64 => AsmCore.leBytes64 v.as64
  | .w128 => AsmCore.leBytes128 v.as128

/-- Decode `w.bytes` little-endian bytes into a value of type `w.toTy`. -/
@[expose] def decodeLE (w : MemW) (bs : List (BitVec 8)) : Val :=
  match w with
  | .w8 => .int .w8 (bs.getD 0 0#8)
  | .w16 => .int .w16 (AsmCore.word16OfBytesLE bs 0)
  | .w32 => .int .w32 (AsmCore.word32OfBytesLE bs 0)
  | .w64 => .int .w64 (AsmCore.word64OfBytesLE bs 0)
  | .w128 => .v128 (AsmCore.word128OfBytesLE bs 0)

theorem encodeLE_length (w : MemW) (v : Val) : (encodeLE w v).length = w.bytes := by
  cases w <;> cases v <;> simp [encodeLE, AsmCore.leBytes16, AsmCore.leBytes32, AsmCore.leBytes64,
    AsmCore.leBytes128, MemW.bytes]

theorem decodeLE_ty (w : MemW) (bs : List (BitVec 8)) : (decodeLE w bs).ty = w.toTy := by
  cases w <;> rfl

end Val

/-! ## 3. Total Core Pure Operators -/

/-- Total binary integer operators. Division/remainder are total (`0` on zero divisor); machine
    trap preconditions lower explicitly to `Op.assert`. -/
inductive BinOp where
  | add
  | sub
  | mul
  | mulhU
  | mulhS
  | udiv
  | sdiv
  | urem
  | srem
  | and
  | or
  | xor
  | shl
  | lshr
  | ashr
  | rol
  | ror
  deriving Repr, Inhabited

@[expose] section
deriving instance DecidableEq, BEq for BinOp
end

namespace BinOp

/-- Whether `op` is a variable-latency integer division/remainder emitting `.divOp` in traced mode. -/
@[expose, reducible] def isDiv : BinOp → Bool
  | .udiv | .sdiv | .urem | .srem => true
  | _ => false

/-- Whether a division/remainder `op` is signed. -/
@[expose, reducible] def isSignedDiv : BinOp → Bool
  | .sdiv | .srem => true
  | _ => false

end BinOp

/-- Total unary integer operators. -/
inductive UnOp where
  | neg
  | not
  | clz
  | ctz
  | popcnt
  | bswap
  | rbit
  deriving Repr, Inhabited

/-- Scalar integer comparison predicates producing `Ty.bool`. -/
inductive CmpPred where
  | eq
  | ne
  | ult
  | ule
  | ugt
  | uge
  | slt
  | sle
  | sgt
  | sge
  deriving Repr, Inhabited

/-- Arithmetic overflow / carry / borrow predicates producing `Ty.bool`. -/
inductive OvfPred where
  | addU
  | addS
  | subU
  | subS
  | mulU
  | mulS
  | negS
  deriving Repr, Inhabited

@[expose] section
deriving instance DecidableEq, BEq for UnOp, CmpPred, OvfPred
end

/-- Total core pure operators (`evalCorePureOp` is defined on all inputs with zero side effects). -/
inductive CorePureOp where
  | const (w : W) (v : BitVec w.bits)
  | const128 (v : BitVec 128)
  | constBool (b : Bool)
  | symAddr (sym : SymId) (addend : Int)
  | allocaAddr (slot : AllocaId) (off : Int)
  | tlsBase
  | bin (op : BinOp) (w : W)
  | un (op : UnOp) (w : W)
  /-- Add with `Bool` carry-in: `a + b + (if c then 1 else 0)`. -/
  | adc (w : W)
  /-- Unsigned carry-out of `a + b + (if c then 1 else 0)`. -/
  | adcCarry (w : W)
  /-- Signed overflow of `a + b + (if c then 1 else 0)`. -/
  | adcOvf (w : W)
  /-- Subtract with `Bool` borrow-in: `a - b - (if bIn then 1 else 0)`. -/
  | sbb (w : W)
  /-- Unsigned borrow-out (`a.toNat < b.toNat + bIn`) of `a - b - bIn`. -/
  | sbbBorrow (w : W)
  /-- Signed overflow of `a - b - (if bIn then 1 else 0)`. -/
  | sbbOvf (w : W)
  | cmp (p : CmpPred) (w : W)
  | ovf (p : OvfPred) (w : W)
  | zext (src dst : W)
  | sext (src dst : W)
  | trunc (src dst : W)
  /-- Replace bits `[lo, lo + width)` of a width-`w` integer with the low `width` bits of the
      second operand (`static WF` enforces `lo + width ≤ w.bits`). -/
  | insertBits (w : W) (lo width : Nat)
  /-- Replace bits `[lo, lo + width)` of a 128-bit vector (`static WF` enforces `lo + width ≤ 128`). -/
  | insertLane128 (lo width : Nat)
  /-- Low-byte even parity (`true` iff the number of set bits in `b : BitVec 8` is even). -/
  | parity8
  /-- Branchless conditional select (zero control-flow leakage in constant-time mode). -/
  | select (ty : Ty)
  | boolNot
  | boolAnd
  | boolOr
  | boolXor
  deriving Repr

@[expose] section
deriving instance DecidableEq for CorePureOp
end

/-! ## 4. Bit-Level Helpers & Total Pure Evaluator -/

/-- Count leading zeros of an `n`-bit vector. -/
@[expose] def bvClz {n : Nat} (v : BitVec n) : Nat :=
  let rec go : Nat → Nat
    | 0 => n
    | k + 1 => if v.getLsbD k then n - 1 - k else go k
  go n

/-- Count trailing zeros of an `n`-bit vector. -/
@[expose] def bvCtz {n : Nat} (v : BitVec n) : Nat :=
  let rec go (i : Nat) : Nat → Nat
    | 0 => n
    | fuel + 1 => if v.getLsbD i then i else go (i + 1) fuel
  go 0 n

/-- Population count (number of set bits) of an `n`-bit vector. -/
@[expose] def bvPopcnt {n : Nat} (v : BitVec n) : Nat :=
  (List.range n).foldl (fun acc i => if v.getLsbD i then acc + 1 else acc) 0

/-- Reverse all `n` bits of `v`. -/
@[expose] def bvRbit {n : Nat} (v : BitVec n) : BitVec n :=
  let rec go (i : Nat) (acc : BitVec n) : BitVec n :=
    match i with
    | 0 => acc
    | k + 1 =>
        let acc' := if v.getLsbD k then acc ||| (BitVec.ofNat n 1 <<< (n - 1 - k)) else acc
        go k acc'
  go n (BitVec.ofNat n 0)

/-- Reverse byte order of a width-`w` scalar integer. -/
@[expose] def bvBswap (w : W) (v : BitVec w.bits) : BitVec w.bits :=
  match w with
  | .w8 => v
  | .w16 => (v.extractLsb' 0 8) ++ (v.extractLsb' 8 8)
  | .w32 =>
      (v.extractLsb' 0 8) ++ (v.extractLsb' 8 8) ++
      (v.extractLsb' 16 8) ++ (v.extractLsb' 24 8)
  | .w64 =>
      (v.extractLsb' 0 8) ++ (v.extractLsb' 8 8) ++
      (v.extractLsb' 16 8) ++ (v.extractLsb' 24 8) ++
      (v.extractLsb' 32 8) ++ (v.extractLsb' 40 8) ++
      (v.extractLsb' 48 8) ++ (v.extractLsb' 56 8)

/-- Bitfield insertion: overwrite bits `[lo, lo + width)` of `dst` with the low `width` bits of
    `src`, preserving all other bits of `dst`. -/
@[expose] def bvInsertBits {n : Nat} (lo width : Nat) (dst src : BitVec n) : BitVec n :=
  let lowMask : BitVec n := BitVec.ofNat n (2 ^ width - 1)
  let mask : BitVec n := lowMask <<< lo
  (dst &&& ~~~mask) ||| ((src &&& lowMask) <<< lo)

/-- Total binary evaluation at width `w`. Shift and rotate counts are masked modulo `w.bits`. -/
@[expose] def evalBinOp (op : BinOp) (w : W) (a b : BitVec w.bits) : BitVec w.bits :=
  let sh := b.toNat % w.bits
  match op with
  | .add => a + b
  | .sub => a - b
  | .mul => a * b
  | .mulhU => BitVec.ofNat w.bits ((a.toNat * b.toNat) / (2 ^ w.bits))
  | .mulhS => BitVec.ofInt w.bits ((a.toInt * b.toInt) / (2 ^ w.bits))
  | .udiv => if b.toNat == 0 then BitVec.ofNat w.bits 0 else a / b
  | .sdiv => if b.toInt == 0 then BitVec.ofNat w.bits 0 else BitVec.sdiv a b
  | .urem => if b.toNat == 0 then BitVec.ofNat w.bits 0 else a % b
  | .srem => if b.toInt == 0 then BitVec.ofNat w.bits 0 else BitVec.srem a b
  | .and => a &&& b
  | .or => a ||| b
  | .xor => a ^^^ b
  | .shl => a <<< sh
  | .lshr => a >>> sh
  | .ashr => BitVec.sshiftRight a sh
  | .rol => BitVec.rotateLeft a sh
  | .ror => BitVec.rotateRight a sh

/-- Total unary evaluation at width `w`. -/
@[expose] def evalUnOp (op : UnOp) (w : W) (a : BitVec w.bits) : BitVec w.bits :=
  match op with
  | .neg => -a
  | .not => ~~~a
  | .clz => BitVec.ofNat w.bits (bvClz a)
  | .ctz => BitVec.ofNat w.bits (bvCtz a)
  | .popcnt => BitVec.ofNat w.bits (bvPopcnt a)
  | .bswap => bvBswap w a
  | .rbit => bvRbit a

/-- Scalar comparison evaluation at width `w`. -/
@[expose] def evalCmpPred (p : CmpPred) (w : W) (a b : BitVec w.bits) : Bool :=
  match p with
  | .eq => a == b
  | .ne => a != b
  | .ult => a.ult b
  | .ule => a.ule b
  | .ugt => b.ult a
  | .uge => b.ule a
  | .slt => a.slt b
  | .sle => a.sle b
  | .sgt => b.slt a
  | .sge => b.sle a

/-- Arithmetic overflow / carry / borrow predicate evaluation at width `w`. -/
@[expose] def evalOvfPred (p : OvfPred) (w : W) (a b : BitVec w.bits) : Bool :=
  let half : Int := (2 ^ (w.bits - 1) : Nat)
  match p with
  | .addU => decide (2 ^ w.bits ≤ a.toNat + b.toNat)
  | .addS =>
      let s := a.toInt + b.toInt
      decide (s < -half ∨ half ≤ s)
  | .subU => decide (a.toNat < b.toNat)
  | .subS =>
      let d := a.toInt - b.toInt
      decide (d < -half ∨ half ≤ d)
  | .mulU => decide (2 ^ w.bits ≤ a.toNat * b.toNat)
  | .mulS =>
      let m := a.toInt * b.toInt
      decide (m < -half ∨ half ≤ m)
  | .negS => decide (a.toInt = -half)

/-- Add with fixed-polarity `Bool` carry-in (`c = true` adds `1`). -/
@[expose] def evalAdc (w : W) (a b : BitVec w.bits) (c : Bool) : BitVec w.bits :=
  a + b + BitVec.ofNat w.bits (if c then 1 else 0)

/-- Unsigned carry-out of `evalAdc`. -/
@[expose] def evalAdcCarry (w : W) (a b : BitVec w.bits) (c : Bool) : Bool :=
  decide (2 ^ w.bits ≤ a.toNat + b.toNat + (if c then 1 else 0))

/-- Signed overflow of `evalAdc`. -/
@[expose] def evalAdcOvf (w : W) (a b : BitVec w.bits) (c : Bool) : Bool :=
  let half : Int := (2 ^ (w.bits - 1) : Nat)
  let s : Int := a.toInt + b.toInt + (if c then 1 else 0)
  decide (s < -half ∨ half ≤ s)

/-- Subtract with fixed-polarity `Bool` borrow-in (`bIn = true` subtracts `1`). -/
@[expose] def evalSbb (w : W) (a b : BitVec w.bits) (bIn : Bool) : BitVec w.bits :=
  a - b - BitVec.ofNat w.bits (if bIn then 1 else 0)

/-- Unsigned borrow-out (`a < b + bIn`) of `evalSbb`. -/
@[expose] def evalSbbBorrow (w : W) (a b : BitVec w.bits) (bIn : Bool) : Bool :=
  decide (a.toNat < b.toNat + (if bIn then 1 else 0))

/-- Signed overflow of `evalSbb`. -/
@[expose] def evalSbbOvf (w : W) (a b : BitVec w.bits) (bIn : Bool) : Bool :=
  let half : Int := (2 ^ (w.bits - 1) : Nat)
  let d : Int := a.toInt - b.toInt - (if bIn then 1 else 0)
  decide (d < -half ∨ half ≤ d)

/-- Static `(argTys, retTy)` signature of a `CorePureOp`. -/
@[expose] def CorePureOp.sig : CorePureOp → List Ty × Ty
  | .const w _ => ([], .int w)
  | .const128 _ => ([], .v128)
  | .constBool _ => ([], .bool)
  | .symAddr _ _ => ([], .int .w64)
  | .allocaAddr _ _ => ([], .int .w64)
  | .tlsBase => ([], .int .w64)
  | .bin _ w => ([.int w, .int w], .int w)
  | .un _ w => ([.int w], .int w)
  | .adc w => ([.int w, .int w, .bool], .int w)
  | .adcCarry w => ([.int w, .int w, .bool], .bool)
  | .adcOvf w => ([.int w, .int w, .bool], .bool)
  | .sbb w => ([.int w, .int w, .bool], .int w)
  | .sbbBorrow w => ([.int w, .int w, .bool], .bool)
  | .sbbOvf w => ([.int w, .int w, .bool], .bool)
  | .cmp _ w => ([.int w, .int w], .bool)
  | .ovf .negS w => ([.int w], .bool)
  | .ovf _ w => ([.int w, .int w], .bool)
  | .zext src dst => ([.int src], .int dst)
  | .sext src dst => ([.int src], .int dst)
  | .trunc src dst => ([.int src], .int dst)
  | .insertBits w _ _ => ([.int w, .int w], .int w)
  | .insertLane128 _ _ => ([.v128, .v128], .v128)
  | .parity8 => ([.int .w8], .bool)
  | .select ty => ([.bool, ty, ty], ty)
  | .boolNot => ([.bool], .bool)
  | .boolAnd => ([.bool, .bool], .bool)
  | .boolOr => ([.bool, .bool], .bool)
  | .boolXor => ([.bool, .bool], .bool)

/-- Static well-formedness of a `CorePureOp` (checks `insertBits` / `insertLane128` ranges and
    widening/narrowing direction on casts). -/
@[expose] def CorePureOp.wf : CorePureOp → Bool
  | .insertBits w lo width => decide (lo + width ≤ w.bits)
  | .insertLane128 lo width => decide (lo + width ≤ 128)
  | .zext src dst => decide (src.bits ≤ dst.bits)
  | .sext src dst => decide (src.bits ≤ dst.bits)
  | .trunc src dst => decide (dst.bits ≤ src.bits)
  | _ => true

/-- Static well-formedness of a `CorePureOp` inside a function with `numAllocas` stack slots
    (additionally enforces `slot < numAllocas` on `CorePureOp.allocaAddr`). -/
@[expose] def CorePureOp.wfIn (numAllocas : Nat) : CorePureOp → Bool
  | .allocaAddr slot _ => decide (slot < numAllocas)
  | pop => pop.wf

/-- Look up argument `i` from `args`, returning `Val.default` if out of bounds. -/
@[expose, reducible] def argAt (args : List Val) (i : Nat) : Val :=
  args.getD i (.int .w64 0#64)

/-- Total evaluator for `CorePureOp`. -/
@[expose] def evalCorePureOp
    (symAddr : SymId → BitVec 64)
    (allocaAddr : AllocaId → BitVec 64)
    (tlsBaseVal : BitVec 64)
    (op : CorePureOp) (args : List Val) : Val :=
  match op with
  | .const w v => .int w v
  | .const128 v => .v128 v
  | .constBool b => .bool b
  | .symAddr sym addend => .int .w64 (symAddr sym + BitVec.ofInt 64 addend)
  | .allocaAddr slot off => .int .w64 (allocaAddr slot + BitVec.ofInt 64 off)
  | .tlsBase => .int .w64 tlsBaseVal
  | .bin bop w =>
      .int w (evalBinOp bop w ((argAt args 0).asInt w) ((argAt args 1).asInt w))
  | .un uop w =>
      .int w (evalUnOp uop w ((argAt args 0).asInt w))
  | .adc w =>
      .int w (evalAdc w ((argAt args 0).asInt w) ((argAt args 1).asInt w) (argAt args 2).asBool)
  | .adcCarry w =>
      .bool (evalAdcCarry w ((argAt args 0).asInt w) ((argAt args 1).asInt w) (argAt args 2).asBool)
  | .adcOvf w =>
      .bool (evalAdcOvf w ((argAt args 0).asInt w) ((argAt args 1).asInt w) (argAt args 2).asBool)
  | .sbb w =>
      .int w (evalSbb w ((argAt args 0).asInt w) ((argAt args 1).asInt w) (argAt args 2).asBool)
  | .sbbBorrow w =>
      .bool (evalSbbBorrow w ((argAt args 0).asInt w) ((argAt args 1).asInt w) (argAt args 2).asBool)
  | .sbbOvf w =>
      .bool (evalSbbOvf w ((argAt args 0).asInt w) ((argAt args 1).asInt w) (argAt args 2).asBool)
  | .cmp p w =>
      .bool (evalCmpPred p w ((argAt args 0).asInt w) ((argAt args 1).asInt w))
  | .ovf p w =>
      .bool (evalOvfPred p w ((argAt args 0).asInt w) ((argAt args 1).asInt w))
  | .zext src dst =>
      .int dst (((argAt args 0).asInt src).zeroExtend dst.bits)
  | .sext src dst =>
      .int dst (((argAt args 0).asInt src).signExtend dst.bits)
  | .trunc src dst =>
      .int dst (((argAt args 0).asInt src).truncate dst.bits)
  | .insertBits w lo width =>
      .int w (bvInsertBits lo width ((argAt args 0).asInt w) ((argAt args 1).asInt w))
  | .insertLane128 lo width =>
      .v128 (bvInsertBits lo width (argAt args 0).as128 (argAt args 1).as128)
  | .parity8 =>
      .bool (bvPopcnt ((argAt args 0).asInt .w8) % 2 == 0)
  | .select ty =>
      let chosen := if (argAt args 0).asBool then argAt args 1 else argAt args 2
      if chosen.ty = ty then chosen else Val.default ty
  | .boolNot => .bool (!(argAt args 0).asBool)
  | .boolAnd => .bool ((argAt args 0).asBool && (argAt args 1).asBool)
  | .boolOr => .bool ((argAt args 0).asBool || (argAt args 1).asBool)
  | .boolXor => .bool ((argAt args 0).asBool != (argAt args 1).asBool)

/-- `evalCorePureOp` always returns a value matching `op.sig.2`. -/
theorem evalCorePureOp_ty
    (symAddr : SymId → BitVec 64)
    (allocaAddr : AllocaId → BitVec 64)
    (tlsBaseVal : BitVec 64)
    (op : CorePureOp) (args : List Val) :
    (evalCorePureOp symAddr allocaAddr tlsBaseVal op args).ty = op.sig.2 := by
  cases op with
  | ovf p w => cases p <;> rfl
  | select ty =>
      simp only [evalCorePureOp, CorePureOp.sig]
      split <;> split <;> first | assumption | exact Val.default_ty ty
  | _ => rfl

/-! ## 5. Verified Carry-Polarity & Partial-Register Algebraic Lemmas -/

/-- Polarity bridge for architectures whose subtract-with-borrow uses an inverted carry flag
    (`cFlag = true` means no borrow, i.e., `borrowIn = !cFlag`). -/
theorem evalSbb_not_carry (w : W) (a b : BitVec w.bits) (cFlag : Bool) :
    evalSbb w a b (!cFlag) = a + ~~~b + BitVec.ofNat w.bits (if cFlag then 1 else 0) := by
  unfold evalSbb
  apply BitVec.eq_of_toNat_eq
  have ha : a.toNat < 2 ^ w.bits := a.isLt
  have hb : b.toNat < 2 ^ w.bits := b.isLt
  cases cFlag <;> cases w <;>
    simp only [W.bits, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_not, BitVec.toNat_ofNat] at ha hb ⊢ <;>
    omega

/-- Generic low-`k`-bit insertion followed by truncation to `k` recovers the inserted bits. -/
theorem trunc_bvInsertBits_low {k : Nat} (hk : k ≤ 64) (base : BitVec 64) (x : BitVec k) :
    (bvInsertBits 0 k base (x.zeroExtend 64)).truncate k = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hi64 : i < 64 := Nat.lt_of_lt_of_le hi hk
  have hmask : (BitVec.ofNat 64 (2 ^ k - 1)).getLsbD i = true := by
    rw [BitVec.getLsbD_ofNat]
    simp only [hi64, decide_true, Bool.true_and, Nat.testBit_two_pow_sub_one, hi]
  unfold bvInsertBits
  simp only [BitVec.truncate_eq_setWidth,
    BitVec.getLsbD_setWidth, BitVec.shiftLeft_zero, BitVec.getLsbD_or,
    BitVec.getLsbD_and, BitVec.getLsbD_not, hi, hi64, hmask, decide_true,
    Bool.true_and, Bool.not_true, Bool.and_false, Bool.false_or, Bool.and_true]

/-- Low-byte insertion followed by truncation to `w8` recovers the inserted byte. -/
theorem trunc_w8_insertBits_low8 (base : BitVec 64) (b : BitVec 8) :
    (bvInsertBits 0 8 base (b.zeroExtend 64)).truncate 8 = b :=
  trunc_bvInsertBits_low (by decide) base b

/-- Low-byte insertion followed by truncation and zero-extension back to `w64` folds away `base`. -/
theorem zext_trunc_insertBits_low8 (base : BitVec 64) (b : BitVec 8) :
    ((bvInsertBits 0 8 base (b.zeroExtend 64)).truncate 8).zeroExtend 64 = b.zeroExtend 64 := by
  rw [trunc_w8_insertBits_low8]

/-- Low-16-bit insertion followed by truncation to `w16` recovers the inserted halfword. -/
theorem trunc_w16_insertBits_low16 (base : BitVec 64) (h : BitVec 16) :
    (bvInsertBits 0 16 base (h.zeroExtend 64)).truncate 16 = h :=
  trunc_bvInsertBits_low (by decide) base h

/-- Low-32-bit insertion followed by truncation to `w32` recovers the inserted word. -/
theorem trunc_w32_insertBits_low32 (base : BitVec 64) (v : BitVec 32) :
    (bvInsertBits 0 32 base (v.zeroExtend 64)).truncate 32 = v :=
  trunc_bvInsertBits_low (by decide) base v

/-! ## 6. Pure Island Classification, Atomics, Whitelisted Syscalls, & Operations -/

/-- Functional effect class of a pure `isaRaw` island (memory islands are absent from V4.0). -/
inductive RawEffect where
  /-- Deterministic pure function of its explicit SSA arguments. -/
  | pureDet
  /-- Pure relation admitting nondeterministic/undefined output bits on its explicit arguments. -/
  | pureUndef
  deriving Repr, Inhabited

@[expose] section
deriving instance DecidableEq for RawEffect
end

instance : BEq RawEffect where
  beq
    | .pureDet, .pureDet => true
    | .pureUndef, .pureUndef => true
    | _, _ => false

/-- Constant-time timing classification owned by the ISA's `RawId` table. -/
inductive RawTiming where
  /-- Data-independent timing under hardware DIT/DOITM (e.g. crypto & integer SIMD). -/
  | ditSafe
  /-- Timing depends on explicit operand values (emits `LeakEvent.rawInputs` in traced mode). -/
  | leakInputs
  /-- Variable/unmodeled timing (fails closed in traced CT mode; usable when `LeakModel.erased`). -/
  | varTime
  deriving Repr, Inhabited

@[expose] section
deriving instance DecidableEq for RawTiming
end

instance : BEq RawTiming where
  beq
    | .ditSafe, .ditSafe => true
    | .leakInputs, .leakInputs => true
    | .varTime, .varTime => true
    | _, _ => false

/-- Memory ordering for atomic operations. -/
inductive AtomOrd where
  | relaxed
  | acquire
  | release
  | acqRel
  | seqCst
  deriving Repr, Inhabited

/-- Atomic read-modify-write operation kind. -/
inductive RmwOp where
  | xchg
  | add
  | sub
  | and
  | or
  | xor
  | umax
  | umin
  | smax
  | smin
  deriving Repr, Inhabited

@[expose] section
deriving instance DecidableEq, BEq for AtomOrd, RmwOp
end

/-- ISA-neutral Linux syscall whitelist for `Op.syscall`.
    Strictly excludes syscalls that invalidate Layer-1 frame, thread, or TLS invariants
    (`clone`, `vfork`, `execve`, `rt_sigreturn`, `arch_prctl`). -/
inductive SyscallId where
  | read
  | write
  | pread64
  | readv
  | writev
  | openat
  | close
  | lseek
  | fstat
  | ppoll
  | brk
  | mmap
  | munmap
  | mprotect
  | mremap
  | madvise
  | clockGettime
  | getrandom
  | getpid
  | gettid
  | setTidAddress
  | futex
  | schedGetaffinity
  | rtSigaction
  | rtSigprocmask
  | sigaltstack
  | exit
  | exitGroup
  deriving Repr, Inhabited

@[expose] section
deriving instance DecidableEq, BEq for SyscallId
end

namespace SyscallId

/-- Whether the syscall terminates the process (`onExit` continuation) rather than returning. -/
@[expose, reducible] def isExiting : SyscallId → Bool
  | .exit | .exitGroup => true
  | _ => false

end SyscallId

/-- Clean-slate V4 IR operations (no `memCopy`/`memFill`, no memory-effect `isaRaw`). -/
inductive Op where
  /-- Total pure SSA computation pushing 1 result. -/
  | pure (op : CorePureOp) (args : List VarId)
  /-- Demonic nondeterministic value of type `ty` (untracked reads, undefined flags, killed regs). -/
  | undef (ty : Ty)
  /-- Explicit proof obligation (`⌜cond = true⌝ ∗ K`): lowers div-by-0, overflow, and alignment
      fault preconditions cleanly out of pure ops (pushes 0 results). -/
  | assert (cond : VarId)
  /-- Plain little-endian memory load pushing 1 value of type `w.toTy`. -/
  | load (w : MemW) (addr : VarId)
  /-- Plain little-endian memory store pushing 0 results. -/
  | store (w : MemW) (addr val : VarId)
  /-- Atomic load pushing 1 value of type `w.toTy`. -/
  | loadAtm (w : MemW) (ord : AtomOrd) (addr : VarId)
  /-- Atomic store pushing 0 results. -/
  | storeAtm (w : MemW) (ord : AtomOrd) (addr val : VarId)
  /-- Atomic read-modify-write pushing the previous value (`w.toTy`). -/
  | rmwAtm (op : RmwOp) (w : MemW) (ord : AtomOrd) (addr val : VarId)
  /-- Atomic compare-and-swap pushing the observed prior value (`w.toTy`). -/
  | casAtm (w : MemW) (ordSucc ordFail : AtomOrd) (addr expected desired : VarId)
  /-- LL/SC status-returning exclusive store pushing `Ty.bool` (`true` = committed, `false` = failed). -/
  | storeExcl (w : MemW) (ord : AtomOrd) (addr val : VarId)
  /-- Direct symbol call governed by calling convention `cc` (subsumes `sret` via `cc`). -/
  | call (sym : SymId) (cc : CallConvId) (args : List VarId)
  /-- Indirect function-pointer call governed by calling convention `cc`. -/
  | callInd (target : VarId) (cc : CallConvId) (args : List VarId)
  /-- Whitelisted Linux syscall taking `nr` + 6 scalar args and pushing 1 `i64` result (or exiting). -/
  | syscall (nr : VarId) (args : List VarId)
  /-- Pure-only ISA-specific island; `(RawEffect × RawTiming × List Ty)` comes from the ISA table. -/
  | isaRaw (id : RawId) (args : List VarId)
  deriving Repr

/-! ## 7. Terminators, Flat CFG Blocks, & Function Structure -/

/-- Basic-block terminators (unified `unreachable` merges trap instructions; `switch` defaults to
    `unreachable` when `defaultTarget = none`). -/
inductive Term where
  | br (target : BlockId) (args : List VarId)
  | condBr (cond : VarId)
      (thenBlk : BlockId) (thenArgs : List VarId)
      (elseBlk : BlockId) (elseArgs : List VarId)
  | switch (scrut : VarId) (arms : List (BlockId × List VarId))
      (defaultTarget : Option (BlockId × List VarId) := none)
  | ret (vals : List VarId)
  | tailCall (sym : SymId) (cc : CallConvId) (args : List VarId)
  | tailCallInd (target : VarId) (cc : CallConvId) (args : List VarId)
  | unreachable
  deriving Repr, Inhabited

/-- Static stack-allocation slot descriptor in a V4 function frame. -/
structure AllocaSlot where
  size : Nat
  align : Nat := 8
  deriving Repr, Inhabited

/-- One basic block in a flat block-argument SSA CFG. -/
structure V4Block where
  params : List Ty
  ops : List Op
  term : Term
  deriving Repr, Inhabited

/-- Flat block-argument V4 function (non-mutual AST keeping elaboration fast and RSS low). -/
structure V4Fn where
  cc : CallConvId
  entry : BlockId := 0
  allocas : List AllocaSlot := []
  blocks : List V4Block
  deriving Repr, Inhabited

@[expose] section
deriving instance DecidableEq for Op, Term, AllocaSlot, V4Block, V4Fn
end

/-! ## 8. Environment Helpers & Static Well-Formedness Checker -/

/-- De Bruijn lookup into an SSA value environment (`0` = head). -/
@[expose, reducible] def envGet (env : List Val) (v : VarId) : Val :=
  env.getD v (.int .w64 0#64)

/-- Map De Bruijn variable indices to values from `env`. -/
@[expose, reducible] def envGetList (env : List Val) (vs : List VarId) : List Val :=
  vs.map (envGet env)

/-- Type-level De Bruijn lookup into a static type environment. -/
@[expose, reducible] def tyEnvGet? (tenv : List Ty) (v : VarId) : Option Ty :=
  tenv[v]?

/-- Result types pushed onto the SSA stack by one `Op`, given the ISA's `rawTable` and
    calling-convention return-type lookup `ccRetTys`. -/
@[expose] def opResultTys
    (rawTable : RawId → Option (RawEffect × RawTiming × List Ty))
    (ccRetTys : CallConvId → Option (List Ty))
    (op : Op) : Option (List Ty) :=
  match op with
  | .pure pop _ => some [pop.sig.2]
  | .undef ty => some [ty]
  | .assert _ => some []
  | .load w _ => some [w.toTy]
  | .store _ _ _ => some []
  | .loadAtm w _ _ => some [w.toTy]
  | .storeAtm _ _ _ _ => some []
  | .rmwAtm _ w _ _ _ => some [w.toTy]
  | .casAtm w _ _ _ _ _ => some [w.toTy]
  | .storeExcl _ _ _ _ => some [.bool]
  | .call _ cc _ => ccRetTys cc
  | .callInd _ cc _ => ccRetTys cc
  | .syscall _ _ => some [.int .w64]
  | .isaRaw id _ => (rawTable id).map fun (_, _, retTys) => retTys

/-- Check that every index in `vs` has the expected type in `tenv`. -/
@[expose] def checkArgTys (tenv : List Ty) (vs : List VarId) (expected : List Ty) : Bool :=
  vs.length == expected.length &&
    (vs.zip expected).all fun (v, ty) => tyEnvGet? tenv v == some ty

/-- Check that a variable `v` in `tenv` has exact type `ty`. -/
@[expose] def checkVarTy (tenv : List Ty) (v : VarId) (ty : Ty) : Bool :=
  tyEnvGet? tenv v == some ty

/-- Check that every variable in `vs` is in scope in `tenv`. -/
@[expose] def checkVarsInScope (tenv : List Ty) (vs : List VarId) : Bool :=
  vs.all fun v => decide (v < tenv.length)

/-- Static type & well-formedness check for a single `Op`, returning the updated `tenv`.
    Enforces `slot < numAllocas` on `CorePureOp.allocaAddr`. -/
@[expose] def checkOpWf
    (rawTable : RawId → Option (RawEffect × RawTiming × List Ty))
    (ccSig : CallConvId → Option (List Ty × List Ty))
    (numAllocas : Nat) (tenv : List Ty) (op : Op) : Option (List Ty) :=
  match op with
  | .pure pop args =>
      if pop.wfIn numAllocas && checkArgTys tenv args pop.sig.1 then
        some (pop.sig.2 :: tenv)
      else none
  | .undef ty => some (ty :: tenv)
  | .assert cond =>
      if checkVarTy tenv cond .bool then some tenv else none
  | .load w addr =>
      if checkVarTy tenv addr (.int .w64) then some (w.toTy :: tenv) else none
  | .store w addr val =>
      if checkVarTy tenv addr (.int .w64) && checkVarTy tenv val w.toTy then some tenv else none
  | .loadAtm w _ addr =>
      if checkVarTy tenv addr (.int .w64) then some (w.toTy :: tenv) else none
  | .storeAtm w _ addr val =>
      if checkVarTy tenv addr (.int .w64) && checkVarTy tenv val w.toTy then some tenv else none
  | .rmwAtm _ w _ addr val =>
      if checkVarTy tenv addr (.int .w64) && checkVarTy tenv val w.toTy then
        some (w.toTy :: tenv)
      else none
  | .casAtm w _ _ addr expected desired =>
      if checkVarTy tenv addr (.int .w64) &&
          checkVarTy tenv expected w.toTy &&
          checkVarTy tenv desired w.toTy then
        some (w.toTy :: tenv)
      else none
  | .storeExcl w _ addr val =>
      if checkVarTy tenv addr (.int .w64) && checkVarTy tenv val w.toTy then
        some (.bool :: tenv)
      else none
  | .call _ cc args =>
      match ccSig cc with
      | some (argTys, retTys) =>
          if checkArgTys tenv args argTys then some (retTys.reverse ++ tenv) else none
      | none => none
  | .callInd target cc args =>
      match ccSig cc with
      | some (argTys, retTys) =>
          if checkVarTy tenv target (.int .w64) && checkArgTys tenv args argTys then
            some (retTys.reverse ++ tenv)
          else none
      | none => none
  | .syscall nr args =>
      if checkVarTy tenv nr (.int .w64) &&
          checkArgTys tenv args (List.replicate 6 (.int .w64)) then
        some (.int .w64 :: tenv)
      else none
  | .isaRaw id args =>
      match rawTable id with
      | some (_, _, retTys) =>
          if checkVarsInScope tenv args then some (retTys.reverse ++ tenv) else none
      | none => none

/-- Check a jump target `(blkId, args)` against `blocks`. -/
@[expose] def checkJumpTarget (blocks : List V4Block) (tenv : List Ty)
    (target : BlockId) (args : List VarId) : Bool :=
  match blocks[target]? with
  | some blk => checkArgTys tenv args blk.params
  | none => false

/-- Static well-formedness check for a terminator. -/
@[expose] def checkTermWf
    (blocks : List V4Block)
    (ccSig : CallConvId → Option (List Ty × List Ty))
    (fnRetTys : List Ty) (tenv : List Ty) (t : Term) : Bool :=
  match t with
  | .br tgt args => checkJumpTarget blocks tenv tgt args
  | .condBr cond tBlk tArgs eBlk eArgs =>
      checkVarTy tenv cond .bool &&
        checkJumpTarget blocks tenv tBlk tArgs &&
        checkJumpTarget blocks tenv eBlk eArgs
  | .switch scrut arms defTgt =>
      let scrutOk :=
        match tyEnvGet? tenv scrut with
        | some (.int _) => true
        | _ => false
      let armsOk := arms.all fun (tgt, args) => checkJumpTarget blocks tenv tgt args
      let defOk :=
        match defTgt with
        | none => true
        | some (tgt, args) => checkJumpTarget blocks tenv tgt args
      scrutOk && armsOk && defOk
  | .ret vals => checkArgTys tenv vals fnRetTys
  | .tailCall _ cc args =>
      match ccSig cc with
      | some (argTys, retTys) => retTys == fnRetTys && checkArgTys tenv args argTys
      | none => false
  | .tailCallInd target cc args =>
      match ccSig cc with
      | some (argTys, retTys) =>
          retTys == fnRetTys &&
            checkVarTy tenv target (.int .w64) &&
            checkArgTys tenv args argTys
      | none => false
  | .unreachable => true

/-- Static well-formedness check for one basic block. -/
@[expose] def checkBlockWf
    (rawTable : RawId → Option (RawEffect × RawTiming × List Ty))
    (ccSig : CallConvId → Option (List Ty × List Ty))
    (numAllocas : Nat) (blocks : List V4Block) (fnRetTys : List Ty) (blk : V4Block) : Bool :=
  let rec go (tenv : List Ty) : List Op → Bool
    | [] => checkTermWf blocks ccSig fnRetTys tenv blk.term
    | op :: rest =>
        match checkOpWf rawTable ccSig numAllocas tenv op with
        | some tenv' => go tenv' rest
        | none => false
  go blk.params.reverse blk.ops

/-- Static well-formedness check for a whole `V4Fn`: entry block matches calling-convention
    argument types, every block typechecks against `rawTable` and `ccSig` (including
    `slot < fn.allocas.length` on `allocaAddr`), and every `alloca` slot has positive alignment
    (`0 < align`). -/
@[expose] def V4Fn.wf
    (rawTable : RawId → Option (RawEffect × RawTiming × List Ty))
    (ccSig : CallConvId → Option (List Ty × List Ty))
    (fn : V4Fn) : Bool :=
  match ccSig fn.cc, fn.blocks[fn.entry]? with
  | some (entryArgTys, fnRetTys), some entryBlk =>
      entryBlk.params == entryArgTys &&
        fn.allocas.all (fun a => decide (0 < a.align)) &&
        fn.blocks.all (checkBlockWf rawTable ccSig fn.allocas.length fn.blocks fnRetTys)
  | _, _ => false

end ProofLib.V4
