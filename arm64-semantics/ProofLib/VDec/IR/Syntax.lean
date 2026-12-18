/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import AsmCore.Pure.Bytes
public import ProofLib.BV.FlagsCore
public import ProofLib.VDec.IR.SimdPure

/-!
# Low-Level Typed Block-Argument SSA IR (`VDec.IR.Syntax`)

- **Layer / Role**: Untrusted verification infrastructure (`Role::Proof`, `0` TCB edits).
- **Design**:
  - Typed block-argument SSA CFG (`i32`, `i64`, `v128`, `flags`); `i8`/`i16` live strictly in
    memory access widths and explicit casts.
  - Sequential De Bruijn value indexing (`0` = most recently defined value in the current block)
    so shallow-over-deep WP evaluation reduces lookups definitionally (`rfl`) with zero `env.get` /
    `Env.set` simplification overhead.
  - Pure operators mirror the trusted Arm64 / `ProofLib` evaluators directly so the Layer-1
    verified lifter performs zero algebraic normalization.
-/

public section

set_option autoImplicit false

namespace VDec.IR

open AsmCore AtomSep

/-- Block identifier (index into `IRFn.blocks`). -/
abbrev BlockId := Nat

/-- Symbol table index (interned to `Nat` so `decide +kernel` avoids `String` equality). -/
abbrev SymId := Nat

/-- Local escaped `alloca` slot index. -/
abbrev AllocaId := Nat

/-- De Bruijn SSA variable index (`0` = most recently defined value in the current block). -/
abbrev VarId := Nat

/-- Register-level value types in `LowIR`. -/
inductive Ty where
  | i32
  | i64
  | v128
  | flags
  deriving Repr, Inhabited

/-- Runtime value carried in the pure SSA environment. -/
inductive Val where
  | i32 (v : BitVec 32)
  | i64 (v : BitVec 64)
  | v128 (v : BitVec 128)
  | flags (ps : PState)
  deriving Repr

instance : Inhabited Val := ⟨.i64 0#64⟩

/-- Extract a 64-bit value (defaulting to `0#64` on type mismatch). -/
@[expose, reducible] def Val.as64 : Val → BitVec 64
  | .i64 v => v
  | .i32 v => v.zeroExtend 64
  | _ => 0#64

/-- Extract a 32-bit value (defaulting to `0#32` on type mismatch). -/
@[expose, reducible] def Val.as32 : Val → BitVec 32
  | .i32 v => v
  | .i64 v => v.truncate 32
  | _ => 0#32

/-- Extract a 128-bit vector value (defaulting to `0#128` on type mismatch). -/
@[expose, reducible] def Val.as128 : Val → BitVec 128
  | .v128 v => v
  | _ => 0#128

/-- Extract processor `NZCV` flags (defaulting to all-false on type mismatch). -/
@[expose, reducible] def Val.asFlags : Val → PState
  | .flags ps => ps
  | _ => { n := false, z := false, c := false, v := false }

/-- Pure SIMD 8-byte lane-wise equality (`CMEQ Vd.8B, Vn.8B, Vm.8B`). -/
@[expose] def evalCmeq8b (vn vm : BitVec 128) : BitVec 128 :=
  AsmCore.zipSimdLanes false 8 vn vm (fun a b => if a == b then 0xff#128 else 0#128)

/-- Pure SIMD 8-byte lane-wise `< 0` signed compare (`CMLT Vd.8B, Vn.8B, #0`). -/
@[expose] def evalCmltZero8b (vn : BitVec 128) : BitVec 128 :=
  AsmCore.mapSimdLanes false 8 vn (fun a => if a.getLsbD 7 then 0xff#128 else 0#128)

/-- Pure SIMD 8-byte unsigned max across lanes (`UMAXV Bd, Vn.8B`). -/
@[expose] def evalUmaxv8bAux : Nat → BitVec 128 → BitVec 128 → BitVec 128
  | 0, _, cur => cur
  | i + 1, vn, cur =>
      let lane := (vn >>> (i * 8)) &&& 0xff#128
      evalUmaxv8bAux i vn (if BitVec.ult cur lane then lane else cur)

/-- Pure SIMD 8-byte unsigned max across lanes (`UMAXV Bd, Vn.8B`). -/
@[expose] def evalUmaxv8b (vn : BitVec 128) : BitVec 128 :=
  evalUmaxv8bAux 8 vn 0#128

/-- Pure SIMD 8-byte duplicate from GPR low byte (`DUP Vd.8B, Wn`). -/
@[expose] def evalDup8bAux : Nat → BitVec 128 → BitVec 128 → BitVec 128
  | 0, _, acc => acc
  | i + 1, b, acc => evalDup8bAux i b (acc ||| (b <<< (i * 8)))

/-- Pure SIMD 8-byte duplicate from GPR low byte (`DUP Vd.8B, Wn`). -/
@[expose] def evalDup8b (w : BitVec 32) : BitVec 128 :=
  evalDup8bAux 8 ((w.truncate 8).zeroExtend 128) 0#128

/-- Helper: count trailing zero bits of `x` starting from bit `acc` over `k` remaining bits. -/
@[expose] def evalCtzAux {w : Nat} (x : BitVec w) : Nat → Nat → Nat
  | 0, acc => acc
  | k + 1, acc => if x.getLsbD acc then acc else evalCtzAux x k (acc + 1)

/-- Count trailing zero bits of a 32-bit word (`32` when `x = 0`). -/
@[expose] def evalCtz32 (x : BitVec 32) : BitVec 32 :=
  BitVec.ofNat 32 (evalCtzAux x 32 0)

/-- Count trailing zero bits of a 64-bit word (`64` when `x = 0`). -/
@[expose] def evalCtz64 (x : BitVec 64) : BitVec 64 :=
  BitVec.ofNat 64 (evalCtzAux x 64 0)

/-- Helper: count set bits in the low `i` bits of `x`. -/
@[expose] def evalPopcntAux {w : Nat} (x : BitVec w) : Nat → Nat → Nat
  | 0, acc => acc
  | i + 1, acc => evalPopcntAux x i (if x.getLsbD i then acc + 1 else acc)

/-- Population count of a 32-bit word. -/
@[expose] def evalPopcnt32 (x : BitVec 32) : BitVec 32 :=
  BitVec.ofNat 32 (evalPopcntAux x 32 0)

/-- Population count of a 64-bit word. -/
@[expose] def evalPopcnt64 (x : BitVec 64) : BitVec 64 :=
  BitVec.ofNat 64 (evalPopcntAux x 64 0)

/-- Low-byte even parity bit (`1#32` when `x` has an even number of set bits, `0#32` otherwise). -/
@[expose] def evalParity8 (x : BitVec 8) : BitVec 32 :=
  if evalPopcntAux x 8 0 % 2 == 0 then 1#32 else 0#32

/-- Helper: 16-lane byte-wise equality (`PCMPEQB`). -/
@[expose] def evalSsePcmpeqbAux (a b : BitVec 128) : Nat → BitVec 128 → BitVec 128
  | 0, acc => acc
  | i + 1, acc =>
      let la := (a >>> (i * 8)) &&& 0xff#128
      let lb := (b >>> (i * 8)) &&& 0xff#128
      let acc' := if la == lb then acc ||| (0xff#128 <<< (i * 8)) else acc
      evalSsePcmpeqbAux a b i acc'

/-- 128-bit 16-byte lane-wise equality (`PCMPEQB`): `0xff` per equal byte, `0x00` otherwise. -/
@[expose] def evalSsePcmpeqb (a b : BitVec 128) : BitVec 128 :=
  evalSsePcmpeqbAux a b 16 0#128

/-- Helper: extract MSB of each byte lane into a 16-bit mask (`PMOVMSKB`). -/
@[expose] def evalSsePmovmskbAux (a : BitVec 128) : Nat → BitVec 32 → BitVec 32
  | 0, acc => acc
  | i + 1, acc =>
      let acc' := if a.getLsbD (i * 8 + 7) then acc ||| (1#32 <<< i) else acc
      evalSsePmovmskbAux a i acc'

/-- Extract the MSB of each of the 16 byte lanes of `a` into the low 16 bits of a 32-bit word. -/
@[expose] def evalSsePmovmskb (a : BitVec 128) : BitVec 32 :=
  evalSsePmovmskbAux a 16 0#32

/-- Helper: shuffle 4 32-bit lanes according to 2-bit selectors in `imm` (`PSHUFD`). -/
@[expose] def evalSsePshufdAux (a : BitVec 128) (imm : BitVec 8) : Nat → BitVec 128 → BitVec 128
  | 0, acc => acc
  | i + 1, acc =>
      let sel := ((imm >>> (i * 2)) &&& 3#8).toNat
      let lane := (a >>> (sel * 32)) &&& 0xffffffff#128
      evalSsePshufdAux a imm i (acc ||| (lane <<< (i * 32)))

/-- Shuffle the 4 32-bit lanes of `a` according to the 8-bit immediate `imm` (`PSHUFD`). -/
@[expose] def evalSsePshufd (a : BitVec 128) (imm : BitVec 8) : BitVec 128 :=
  evalSsePshufdAux a imm 4 0#128

/-- 128-bit bitwise op tagged by `0=AND`, `1=OR`, `2=XOR`, `3=ANDN ((~~~a) &&& b)`. -/
@[expose] def evalSseBitwise128 (tag : BitVec 2) (a b : BitVec 128) : BitVec 128 :=
  match tag with
  | 0#2 => a &&& b
  | 1#2 => a ||| b
  | 2#2 => a ^^^ b
  | _   => (~~~a) &&& b

/-- Pure `LowIR` operators backed directly by trusted Arm64 / `ProofLib` operations. -/
inductive PureOp where
  -- Constants & addresses
  | const32 (v : BitVec 32)
  | const64 (v : BitVec 64)
  | const128 (v : BitVec 128)
  | symAddr (sym : SymId) (addend : Int)
  | allocaAddr (slot : AllocaId) (offset : Int)
  -- 64-bit integer ALU
  | add64 | sub64 | mul64 | udiv64 | sdiv64
  | and64 | or64 | xor64 | bic64 | orn64 | eon64
  | shl64 | lsr64 | asr64 | ror64
  | shl64Imm (n : Nat) | lsr64Imm (n : Nat) | asr64Imm (n : Nat)
  | rbit64 | clz64 | cls64 | neg64 | not64
  | rev64 | rev16_64 | rev32_64
  -- 32-bit integer ALU
  | add32 | sub32 | mul32 | udiv32 | sdiv32
  | and32 | or32 | xor32 | bic32 | orn32 | eon32
  | shl32 | lsr32 | asr32 | ror32
  | shl32Imm (n : Nat) | lsr32Imm (n : Nat) | asr32Imm (n : Nat)
  | rbit32 | clz32 | cls32 | neg32 | not32
  | rev32 | rev16_32
  -- 3-source multiply-accumulate & high multiply
  | madd64 | msub64 | madd32 | msub32
  | umaddl | umsubl | smaddl | smsubl
  | umulh | smulh
  -- General bitfield & extract
  | ubfm64 (immr imms : Nat) | ubfm32 (immr imms : Nat)
  | sbfm64 (immr imms : Nat) | sbfm32 (immr imms : Nat)
  | bfm64 (immr imms : Nat) | bfm32 (immr imms : Nat)
  | extr64 (lsb : Nat) | extr32 (lsb : Nat)
  -- Width conversions
  | zext32to64 | sext32to64 | trunc64to32
  | zext8to32 | zext16to32 | sext8to32 | sext16to32
  | zext8to64 | zext16to64 | sext8to64 | sext16to64
  -- Flag producers (`NZCV`)
  | subFlags64 | subFlags32 | addFlags64 | addFlags32 | andFlags64 | andFlags32
  -- Carry-chain ALU & flag producers (`ADC`/`ADCS`/`SBC`/`SBCS`/`NGC`/`NGCS`)
  | adc64 | adc32 | sbc64 | sbc32
  | adcFlags64 | adcFlags32 | sbcFlags64 | sbcFlags32
  -- Flag consumers (`CSEL`/`CSINC`/`CSINV`/`CSNEG`/`CCMP`/`CCMN`)
  | csel64 (cond : CondCode) | csel32 (cond : CondCode)
  | csinc64 (cond : CondCode) | csinc32 (cond : CondCode)
  | csinv64 (cond : CondCode) | csinv32 (cond : CondCode)
  | csneg64 (cond : CondCode) | csneg32 (cond : CondCode)
  | ccmp64 (cond : CondCode) (nzcv : BitVec 4)
  | ccmp32 (cond : CondCode) (nzcv : BitVec 4)
  | ccmn64 (cond : CondCode) (nzcv : BitVec 4)
  | ccmn32 (cond : CondCode) (nzcv : BitVec 4)
  -- SIMD / NEON pure ops
  | dup8b | cmeq8b | cmltZero8b | umaxv8b
  | fmov64FromD | fmov32FromS | fmovDFrom64
  | fmovSFrom32 | fmov64FromHiD | fmovHiDFrom64
  | simdThreeSame (q u : Bool) (size : BitVec 2) (opc : BitVec 5)
  | simdTwoRegMisc (q u : Bool) (size : BitVec 2) (opc : BitVec 5)
  | simdImmShift (q op : Bool) (immh : BitVec 4) (immb : BitVec 3) (opc : BitVec 5)
  | simdModImmRmw (q op : Bool) (immb : BitVec 3) (opc : BitVec 5) (rn : BitVec 5)
  | simdInsDup (q op : Bool) (imm5 : BitVec 5) (imm4 : BitVec 4)
  | simdAcrossLanes (q u : Bool) (size : BitVec 2) (opc : BitVec 5)
  | simdPermute (q : Bool) (size : BitVec 2) (opc : BitVec 3)
  | simdExt (q : Bool) (imm4 : BitVec 4)
  | simdTbl (q : Bool) (len : BitVec 2) (isTbx : Bool)
  | simdThreeDiff (q u : Bool) (size : BitVec 2) (opc : BitVec 4)
  | simdDupScalar (imm5 : BitVec 5)
  | simdAddpScalar
  | simdShlScalar (shift : BitVec 6)
  | simdPmull (q is64 : Bool)
  | simdReplicate (q : Bool) (w : MemWidth)
  | simdSetLane (esize idx : Nat)
  | simdGetLane (esize idx : Nat)
  | simdDeinterleave (q : Bool) (size : BitVec 2) (selem sIdx : Nat)
  | simdInterleave (q : Bool) (size : BitVec 2) (selem k : Nat)
  | simdLd4rLane (q : Bool) (size : BitVec 2) (s : Nat)
  | simdPackSingle (w : MemWidth) (idx : Nat)
  | simdSetLaneFromChunk (w : MemWidth) (idx s : Nat)
  -- Sub-word & extended integer ALU / flags / 128-bit SSE2 pure ops
  | add8 | add16 | sub8 | sub16
  | subFlags8 | subFlags16 | addFlags8 | addFlags16 | andFlags8 | andFlags16
  | urem32 | urem64 | srem32 | srem64
  | rol32 | rol64
  | ctz32 | ctz64 | popcnt32 | popcnt64 | parity8
  | ssePcmpeqb | ssePmovmskb | ssePshufd (imm : BitVec 8) | sseBitwise128 (op : BitVec 2)
  deriving Repr

/-- Alias for `AsmCore.AtomicOp` used by `Op.atomicRmw`. -/
abbrev AtomicRmwOp := AsmCore.AtomicOp

/-- Straight-line operation in a `LowIR` basic block.
    Every non-store operation pushes its result(s) onto the front of the De Bruijn environment. -/
inductive Op where
  | pure (op : PureOp) (args : List Nat)
  | undef64
  | load (w : MemWidth) (signed : Bool) (out64 : Bool) (addr : Nat)
  | loadPair64 (addr : Nat)
  | loadD (addr : Nat)
  | loadQ (addr : Nat)
  | loadPairQ (addr : Nat)
  | loadVecN (q : Bool) (n : Nat) (addr : Nat)
  | store (w : MemWidth) (addr : Nat) (val : Nat)
  | storePair64 (addr : Nat) (val1 : Nat) (val2 : Nat)
  | storeD (addr : Nat) (val : Nat)
  | storeQ (addr : Nat) (val : Nat)
  | storePairQ (addr : Nat) (val1 : Nat) (val2 : Nat)
  | storeVecN (q : Bool) (addr : Nat) (vals : List Nat)
  | loadAtomic (w : MemWidth) (out64 : Bool) (addr : Nat)
  | storeAtomic (w : MemWidth) (addr : Nat) (val : Nat)
  | atomicRmw (op : AtomicRmwOp) (w : MemWidth) (out64 : Bool) (addr : Nat) (val : Nat)
  | cas (w : MemWidth) (out64 : Bool) (addr : Nat) (cmp : Nat) (newVal : Nat)
  | stxr (w : MemWidth) (addr : Nat) (val : Nat)
  | call (sym : SymId) (args : List Nat) (retCount : Nat) (vretCount : Nat := 0)
  | callIndirect (target : VarId) (args : List VarId) (retCount : Nat) (isSret : Bool := false)
      (vargCount : Nat := 0) (vretCount : Nat := 0)
  deriving Repr

/-- Branch condition evaluated over De Bruijn variable indices. -/
inductive Cond where
  | flags (cond : CondCode) (fIdx : Nat)
  | eqZero64 (vIdx : Nat)
  | neZero64 (vIdx : Nat)
  | eqZero32 (vIdx : Nat)
  | neZero32 (vIdx : Nat)
  | bitZero64 (vIdx : Nat) (bit : Nat)
  | bitOne64 (vIdx : Nat) (bit : Nat)
  | bitZero32 (vIdx : Nat) (bit : Nat)
  | bitOne32 (vIdx : Nat) (bit : Nat)
  deriving Repr

/-- Basic-block terminator. -/
inductive Term where
  | jump (target : BlockId) (args : List Nat)
  | condBr (c : Cond) (tTarget : BlockId) (tArgs : List Nat) (fTarget : BlockId) (fArgs : List Nat)
  | ret (vals : List Nat)
  | tailCall (sym : SymId) (args : List Nat)
  | callNoRet (sym : SymId) (args : List Nat)
  | tailCallIndirect (target : VarId) (args : List VarId) (vargCount : Nat := 0) (vretCount : Nat := 0)
  | switch (scrut : Nat) (cases : List (BitVec 64 × BlockId × List Nat))
  | unreachable
  deriving Repr

/-- Single `LowIR` basic block with explicit block parameter types, operations, and terminator. -/
structure BasicBlock where
  params : List Ty := []
  ops : List Op := []
  term : Term
  deriving Repr

/-- Complete `LowIR` function definition. -/
structure IRFn where
  name : String := ""
  entry : BlockId := 0
  params : List Ty := []
  retTys : List Ty := []
  allocas : List Nat := []
  blocks : List BasicBlock := []
  deriving Repr

@[expose] section
deriving instance DecidableEq for Ty, Val, PureOp, Op, Cond, Term, BasicBlock, IRFn
end

/-! ## Fast Structural `BEq` & `LawfulBEq` for `LowIR` AST Types

Avoids `instBEqOfDecidableEq`, `LinearOrderPackage.toBEq`, and `List.brecOn` during
kernel reduction (`decide +kernel`) of per-block `liftFnBlockFast ... == some ir` checks. -/

/-- Fast kernel-reducible `Bool` equality (avoids `instBEqOfDecidableEq`). -/
@[expose, inline] def boolBeq : Bool → Bool → Bool
  | true, true => true
  | false, false => true
  | _, _ => false

/-- Fast kernel-reducible `BitVec` equality via primitive `Nat.beq`. -/
@[expose, inline] def bvBeq {w : Nat} (a b : BitVec w) : Bool :=
  Nat.beq a.toFin.val b.toFin.val

/-- Fast kernel-reducible `Int` equality via primitive `Nat.beq`. -/
@[expose, inline] def intBeq : Int → Int → Bool
  | .ofNat m, .ofNat n => Nat.beq m n
  | .negSucc m, .negSucc n => Nat.beq m n
  | _, _ => false

/-- Fast kernel-reducible `List Nat` equality via structural recursion (zero `Decidable`). -/
@[expose] def listNatBeq : List Nat → List Nat → Bool
  | [], [] => true
  | x :: xs, y :: ys =>
      match Nat.beq x y with
      | true => listNatBeq xs ys
      | false => false
  | _, _ => false

/-- Fast kernel-reducible generic `List` equality via structural recursion. -/
@[expose] def listBeq {α : Type _} (eq : α → α → Bool) : List α → List α → Bool
  | [], [] => true
  | x :: xs, y :: ys =>
      match eq x y with
      | true => listBeq eq xs ys
      | false => false
  | _, _ => false

private theorem boolBeq_refl (a : Bool) : boolBeq a a = true := by cases a <;> rfl
private theorem eq_of_boolBeq {a b : Bool} (h : boolBeq a b = true) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

private theorem bvBeq_refl {w : Nat} (a : BitVec w) : bvBeq a a = true := Nat.beq_refl _
private theorem eq_of_bvBeq {w : Nat} {a b : BitVec w} (h : bvBeq a b = true) : a = b :=
  BitVec.eq_of_toFin_eq (Fin.ext (Nat.eq_of_beq_eq_true h))

private theorem intBeq_refl (a : Int) : intBeq a a = true := by
  cases a <;> exact Nat.beq_refl _
private theorem eq_of_intBeq {a b : Int} (h : intBeq a b = true) : a = b := by
  cases a <;> cases b
  · exact congrArg Int.ofNat (Nat.eq_of_beq_eq_true h)
  · cases h
  · cases h
  · exact congrArg Int.negSucc (Nat.eq_of_beq_eq_true h)

private theorem listNatBeq_refl : ∀ xs : List Nat, listNatBeq xs xs = true
  | [] => rfl
  | x :: xs => by
      simp [listNatBeq, Nat.beq_refl, listNatBeq_refl xs]

private theorem eq_of_listNatBeq : ∀ {xs ys : List Nat}, listNatBeq xs ys = true → xs = ys
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | x :: xs, y :: ys, h => by
      unfold listNatBeq at h
      cases hxy : Nat.beq x y
      · simp [hxy] at h
      · simp [hxy] at h
        rw [Nat.eq_of_beq_eq_true hxy, eq_of_listNatBeq h]

private theorem listBeq_refl {α : Type _} {eq : α → α → Bool}
    (hrefl : ∀ a, eq a a = true) : ∀ xs : List α, listBeq eq xs xs = true
  | [] => rfl
  | x :: xs => by
      simp [listBeq, hrefl x, listBeq_refl hrefl xs]

private theorem eq_of_listBeq {α : Type _} {eq : α → α → Bool}
    (heq : ∀ {a b}, eq a b = true → a = b) :
    ∀ {xs ys : List α}, listBeq eq xs ys = true → xs = ys
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | x :: xs, y :: ys, h => by
      unfold listBeq at h
      cases hxy : eq x y
      · simp [hxy] at h
      · simp [hxy] at h
        rw [heq hxy, eq_of_listBeq heq h]

private theorem memWidth_eq_of_ctorIdx {a b : MemWidth} (h : Nat.beq a.ctorIdx b.ctorIdx = true) :
    a = b := by
  have := Nat.eq_of_beq_eq_true h
  cases a <;> cases b <;> first | rfl | cases this

private theorem condCode_eq_of_ctorIdx {a b : CondCode} (h : Nat.beq a.ctorIdx b.ctorIdx = true) :
    a = b := by
  have := Nat.eq_of_beq_eq_true h
  cases a <;> cases b <;> first | rfl | cases this

private theorem atomicOp_eq_of_ctorIdx {a b : AtomicRmwOp} (h : Nat.beq a.ctorIdx b.ctorIdx = true) :
    a = b := by
  have := Nat.eq_of_beq_eq_true h
  cases a <;> cases b <;> first | rfl | cases this

@[expose, inline] def Ty.beq (a b : Ty) : Bool :=
  Nat.beq a.ctorIdx b.ctorIdx

instance instBEqTy : BEq Ty := ⟨Ty.beq⟩

instance instLawfulBEqTy : LawfulBEq Ty where
  rfl {a} := Nat.beq_refl a.ctorIdx
  eq_of_beq {a b} h := by
    have := Nat.eq_of_beq_eq_true h
    cases a <;> cases b <;> first | rfl | cases this

@[expose] def Val.beq : Val → Val → Bool
  | .i32 a, .i32 b => bvBeq a b
  | .i64 a, .i64 b => bvBeq a b
  | .v128 a, .v128 b => bvBeq a b
  | .flags a, .flags b =>
      boolBeq a.n b.n && boolBeq a.z b.z && boolBeq a.c b.c && boolBeq a.v b.v
  | _, _ => false

instance instBEqVal : BEq Val := ⟨Val.beq⟩

instance instLawfulBEqVal : LawfulBEq Val where
  rfl {a} := by
    cases a with
    | i32 v | i64 v | v128 v => exact bvBeq_refl v
    | flags ps =>
        simp [BEq.beq, Val.beq, boolBeq_refl]
  eq_of_beq {a b} h := by
    cases a <;> cases b <;> simp only [BEq.beq, Val.beq] at h
    all_goals try cases h
    · exact congrArg Val.i32 (eq_of_bvBeq h)
    · exact congrArg Val.i64 (eq_of_bvBeq h)
    · exact congrArg Val.v128 (eq_of_bvBeq h)
    · rename_i pa pb
      cases pa; cases pb
      simp only [Bool.and_eq_true] at h
      rcases h with ⟨⟨⟨hn, hz⟩, hc⟩, hv⟩
      rw [eq_of_boolBeq hn, eq_of_boolBeq hz, eq_of_boolBeq hc, eq_of_boolBeq hv]

/-! Closed-branch per-constructor payload comparators for `PureOp.beq`.
    Keeping `b` out of scope of the outer `PureOp.casesOn` avoids substituting `b`
    across all ~165 branches on every kernel `PureOp.beq` reduction. -/
namespace PureOpBeqAux

@[expose] def eqConst32 (x : BitVec 32) : PureOp → Bool | .const32 y => bvBeq x y | _ => false
@[expose] def eqConst64 (x : BitVec 64) : PureOp → Bool | .const64 y => bvBeq x y | _ => false
@[expose] def eqConst128 (x : BitVec 128) : PureOp → Bool | .const128 y => bvBeq x y | _ => false
@[expose] def eqSymAddr (s1 : SymId) (o1 : Int) : PureOp → Bool
  | .symAddr s2 o2 => Nat.beq s1 s2 && intBeq o1 o2 | _ => false
@[expose] def eqAllocaAddr (s1 : AllocaId) (o1 : Int) : PureOp → Bool
  | .allocaAddr s2 o2 => Nat.beq s1 s2 && intBeq o1 o2 | _ => false
@[expose] def eqShl64Imm (n1 : Nat) : PureOp → Bool | .shl64Imm n2 => Nat.beq n1 n2 | _ => false
@[expose] def eqLsr64Imm (n1 : Nat) : PureOp → Bool | .lsr64Imm n2 => Nat.beq n1 n2 | _ => false
@[expose] def eqAsr64Imm (n1 : Nat) : PureOp → Bool | .asr64Imm n2 => Nat.beq n1 n2 | _ => false
@[expose] def eqShl32Imm (n1 : Nat) : PureOp → Bool | .shl32Imm n2 => Nat.beq n1 n2 | _ => false
@[expose] def eqLsr32Imm (n1 : Nat) : PureOp → Bool | .lsr32Imm n2 => Nat.beq n1 n2 | _ => false
@[expose] def eqAsr32Imm (n1 : Nat) : PureOp → Bool | .asr32Imm n2 => Nat.beq n1 n2 | _ => false
@[expose] def eqUbfm64 (r1 s1 : Nat) : PureOp → Bool | .ubfm64 r2 s2 => Nat.beq r1 r2 && Nat.beq s1 s2 | _ => false
@[expose] def eqUbfm32 (r1 s1 : Nat) : PureOp → Bool | .ubfm32 r2 s2 => Nat.beq r1 r2 && Nat.beq s1 s2 | _ => false
@[expose] def eqSbfm64 (r1 s1 : Nat) : PureOp → Bool | .sbfm64 r2 s2 => Nat.beq r1 r2 && Nat.beq s1 s2 | _ => false
@[expose] def eqSbfm32 (r1 s1 : Nat) : PureOp → Bool | .sbfm32 r2 s2 => Nat.beq r1 r2 && Nat.beq s1 s2 | _ => false
@[expose] def eqBfm64 (r1 s1 : Nat) : PureOp → Bool | .bfm64 r2 s2 => Nat.beq r1 r2 && Nat.beq s1 s2 | _ => false
@[expose] def eqBfm32 (r1 s1 : Nat) : PureOp → Bool | .bfm32 r2 s2 => Nat.beq r1 r2 && Nat.beq s1 s2 | _ => false
@[expose] def eqExtr64 (l1 : Nat) : PureOp → Bool | .extr64 l2 => Nat.beq l1 l2 | _ => false
@[expose] def eqExtr32 (l1 : Nat) : PureOp → Bool | .extr32 l2 => Nat.beq l1 l2 | _ => false
@[expose] def eqCsel64 (c1 : CondCode) : PureOp → Bool | .csel64 c2 => Nat.beq c1.ctorIdx c2.ctorIdx | _ => false
@[expose] def eqCsel32 (c1 : CondCode) : PureOp → Bool | .csel32 c2 => Nat.beq c1.ctorIdx c2.ctorIdx | _ => false
@[expose] def eqCsinc64 (c1 : CondCode) : PureOp → Bool | .csinc64 c2 => Nat.beq c1.ctorIdx c2.ctorIdx | _ => false
@[expose] def eqCsinc32 (c1 : CondCode) : PureOp → Bool | .csinc32 c2 => Nat.beq c1.ctorIdx c2.ctorIdx | _ => false
@[expose] def eqCsinv64 (c1 : CondCode) : PureOp → Bool | .csinv64 c2 => Nat.beq c1.ctorIdx c2.ctorIdx | _ => false
@[expose] def eqCsinv32 (c1 : CondCode) : PureOp → Bool | .csinv32 c2 => Nat.beq c1.ctorIdx c2.ctorIdx | _ => false
@[expose] def eqCsneg64 (c1 : CondCode) : PureOp → Bool | .csneg64 c2 => Nat.beq c1.ctorIdx c2.ctorIdx | _ => false
@[expose] def eqCsneg32 (c1 : CondCode) : PureOp → Bool | .csneg32 c2 => Nat.beq c1.ctorIdx c2.ctorIdx | _ => false
@[expose] def eqCcmp64 (c1 : CondCode) (f1 : BitVec 4) : PureOp → Bool
  | .ccmp64 c2 f2 => Nat.beq c1.ctorIdx c2.ctorIdx && bvBeq f1 f2 | _ => false
@[expose] def eqCcmp32 (c1 : CondCode) (f1 : BitVec 4) : PureOp → Bool
  | .ccmp32 c2 f2 => Nat.beq c1.ctorIdx c2.ctorIdx && bvBeq f1 f2 | _ => false
@[expose] def eqCcmn64 (c1 : CondCode) (f1 : BitVec 4) : PureOp → Bool
  | .ccmn64 c2 f2 => Nat.beq c1.ctorIdx c2.ctorIdx && bvBeq f1 f2 | _ => false
@[expose] def eqCcmn32 (c1 : CondCode) (f1 : BitVec 4) : PureOp → Bool
  | .ccmn32 c2 f2 => Nat.beq c1.ctorIdx c2.ctorIdx && bvBeq f1 f2 | _ => false
@[expose] def eqSimdThreeSame (q1 u1 : Bool) (s1 : BitVec 2) (o1 : BitVec 5) : PureOp → Bool
  | .simdThreeSame q2 u2 s2 o2 => boolBeq q1 q2 && boolBeq u1 u2 && bvBeq s1 s2 && bvBeq o1 o2 | _ => false
@[expose] def eqSimdTwoRegMisc (q1 u1 : Bool) (s1 : BitVec 2) (o1 : BitVec 5) : PureOp → Bool
  | .simdTwoRegMisc q2 u2 s2 o2 => boolBeq q1 q2 && boolBeq u1 u2 && bvBeq s1 s2 && bvBeq o1 o2 | _ => false
@[expose] def eqSimdImmShift (q1 op1 : Bool) (h1 : BitVec 4) (b1 : BitVec 3) (o1 : BitVec 5) : PureOp → Bool
  | .simdImmShift q2 op2 h2 b2 o2 =>
      boolBeq q1 q2 && boolBeq op1 op2 && bvBeq h1 h2 && bvBeq b1 b2 && bvBeq o1 o2
  | _ => false
@[expose] def eqSimdModImmRmw (q1 op1 : Bool) (b1 : BitVec 3) (o1 r1 : BitVec 5) : PureOp → Bool
  | .simdModImmRmw q2 op2 b2 o2 r2 =>
      boolBeq q1 q2 && boolBeq op1 op2 && bvBeq b1 b2 && bvBeq o1 o2 && bvBeq r1 r2
  | _ => false
@[expose] def eqSimdInsDup (q1 op1 : Bool) (i51 : BitVec 5) (i41 : BitVec 4) : PureOp → Bool
  | .simdInsDup q2 op2 i52 i42 =>
      boolBeq q1 q2 && boolBeq op1 op2 && bvBeq i51 i52 && bvBeq i41 i42
  | _ => false
@[expose] def eqSimdAcrossLanes (q1 u1 : Bool) (s1 : BitVec 2) (o1 : BitVec 5) : PureOp → Bool
  | .simdAcrossLanes q2 u2 s2 o2 => boolBeq q1 q2 && boolBeq u1 u2 && bvBeq s1 s2 && bvBeq o1 o2 | _ => false
@[expose] def eqSimdPermute (q1 : Bool) (s1 : BitVec 2) (o1 : BitVec 3) : PureOp → Bool
  | .simdPermute q2 s2 o2 => boolBeq q1 q2 && bvBeq s1 s2 && bvBeq o1 o2 | _ => false
@[expose] def eqSimdExt (q1 : Bool) (i1 : BitVec 4) : PureOp → Bool
  | .simdExt q2 i2 => boolBeq q1 q2 && bvBeq i1 i2 | _ => false
@[expose] def eqSimdTbl (q1 : Bool) (l1 : BitVec 2) (t1 : Bool) : PureOp → Bool
  | .simdTbl q2 l2 t2 => boolBeq q1 q2 && bvBeq l1 l2 && boolBeq t1 t2 | _ => false
@[expose] def eqSimdThreeDiff (q1 u1 : Bool) (s1 : BitVec 2) (o1 : BitVec 4) : PureOp → Bool
  | .simdThreeDiff q2 u2 s2 o2 => boolBeq q1 q2 && boolBeq u1 u2 && bvBeq s1 s2 && bvBeq o1 o2 | _ => false
@[expose] def eqSimdDupScalar (i1 : BitVec 5) : PureOp → Bool | .simdDupScalar i2 => bvBeq i1 i2 | _ => false
@[expose] def eqSimdShlScalar (s1 : BitVec 6) : PureOp → Bool | .simdShlScalar s2 => bvBeq s1 s2 | _ => false
@[expose] def eqSimdPmull (q1 f1 : Bool) : PureOp → Bool
  | .simdPmull q2 f2 => boolBeq q1 q2 && boolBeq f1 f2 | _ => false
@[expose] def eqSimdReplicate (q1 : Bool) (w1 : MemWidth) : PureOp → Bool
  | .simdReplicate q2 w2 => boolBeq q1 q2 && Nat.beq w1.ctorIdx w2.ctorIdx | _ => false
@[expose] def eqSimdSetLane (e1 i1 : Nat) : PureOp → Bool
  | .simdSetLane e2 i2 => Nat.beq e1 e2 && Nat.beq i1 i2 | _ => false
@[expose] def eqSimdGetLane (e1 i1 : Nat) : PureOp → Bool
  | .simdGetLane e2 i2 => Nat.beq e1 e2 && Nat.beq i1 i2 | _ => false
@[expose] def eqSimdDeinterleave (q1 : Bool) (s1 : BitVec 2) (e1 i1 : Nat) : PureOp → Bool
  | .simdDeinterleave q2 s2 e2 i2 => boolBeq q1 q2 && bvBeq s1 s2 && Nat.beq e1 e2 && Nat.beq i1 i2 | _ => false
@[expose] def eqSimdInterleave (q1 : Bool) (s1 : BitVec 2) (e1 k1 : Nat) : PureOp → Bool
  | .simdInterleave q2 s2 e2 k2 => boolBeq q1 q2 && bvBeq s1 s2 && Nat.beq e1 e2 && Nat.beq k1 k2 | _ => false
@[expose] def eqSimdLd4rLane (q1 : Bool) (s1 : BitVec 2) (i1 : Nat) : PureOp → Bool
  | .simdLd4rLane q2 s2 i2 => boolBeq q1 q2 && bvBeq s1 s2 && Nat.beq i1 i2 | _ => false
@[expose] def eqSimdPackSingle (w1 : MemWidth) (i1 : Nat) : PureOp → Bool
  | .simdPackSingle w2 i2 => Nat.beq w1.ctorIdx w2.ctorIdx && Nat.beq i1 i2 | _ => false
@[expose] def eqSimdSetLaneFromChunk (w1 : MemWidth) (i1 s1 : Nat) : PureOp → Bool
  | .simdSetLaneFromChunk w2 i2 s2 => Nat.beq w1.ctorIdx w2.ctorIdx && Nat.beq i1 i2 && Nat.beq s1 s2 | _ => false
@[expose] def eqSsePshufd (i1 : BitVec 8) : PureOp → Bool | .ssePshufd i2 => bvBeq i1 i2 | _ => false
@[expose] def eqSseBitwise128 (o1 : BitVec 2) : PureOp → Bool | .sseBitwise128 o2 => bvBeq o1 o2 | _ => false
@[expose] def eqTrue : PureOp → Bool := fun _ => true

@[expose] def beqSame : PureOp → PureOp → Bool
  | .const32 x => eqConst32 x
  | .const64 x => eqConst64 x
  | .const128 x => eqConst128 x
  | .symAddr s o => eqSymAddr s o
  | .allocaAddr s o => eqAllocaAddr s o
  | .shl64Imm n => eqShl64Imm n
  | .lsr64Imm n => eqLsr64Imm n
  | .asr64Imm n => eqAsr64Imm n
  | .shl32Imm n => eqShl32Imm n
  | .lsr32Imm n => eqLsr32Imm n
  | .asr32Imm n => eqAsr32Imm n
  | .ubfm64 r s => eqUbfm64 r s
  | .ubfm32 r s => eqUbfm32 r s
  | .sbfm64 r s => eqSbfm64 r s
  | .sbfm32 r s => eqSbfm32 r s
  | .bfm64 r s => eqBfm64 r s
  | .bfm32 r s => eqBfm32 r s
  | .extr64 l => eqExtr64 l
  | .extr32 l => eqExtr32 l
  | .csel64 c => eqCsel64 c
  | .csel32 c => eqCsel32 c
  | .csinc64 c => eqCsinc64 c
  | .csinc32 c => eqCsinc32 c
  | .csinv64 c => eqCsinv64 c
  | .csinv32 c => eqCsinv32 c
  | .csneg64 c => eqCsneg64 c
  | .csneg32 c => eqCsneg32 c
  | .ccmp64 c f => eqCcmp64 c f
  | .ccmp32 c f => eqCcmp32 c f
  | .ccmn64 c f => eqCcmn64 c f
  | .ccmn32 c f => eqCcmn32 c f
  | .simdThreeSame q u s o => eqSimdThreeSame q u s o
  | .simdTwoRegMisc q u s o => eqSimdTwoRegMisc q u s o
  | .simdImmShift q op h b o => eqSimdImmShift q op h b o
  | .simdModImmRmw q op b o r => eqSimdModImmRmw q op b o r
  | .simdInsDup q op i5 i4 => eqSimdInsDup q op i5 i4
  | .simdAcrossLanes q u s o => eqSimdAcrossLanes q u s o
  | .simdPermute q s o => eqSimdPermute q s o
  | .simdExt q i => eqSimdExt q i
  | .simdTbl q l t => eqSimdTbl q l t
  | .simdThreeDiff q u s o => eqSimdThreeDiff q u s o
  | .simdDupScalar i => eqSimdDupScalar i
  | .simdShlScalar s => eqSimdShlScalar s
  | .simdPmull q f => eqSimdPmull q f
  | .simdReplicate q w => eqSimdReplicate q w
  | .simdSetLane e i => eqSimdSetLane e i
  | .simdGetLane e i => eqSimdGetLane e i
  | .simdDeinterleave q s e i => eqSimdDeinterleave q s e i
  | .simdInterleave q s e k => eqSimdInterleave q s e k
  | .simdLd4rLane q s i => eqSimdLd4rLane q s i
  | .simdPackSingle w i => eqSimdPackSingle w i
  | .simdSetLaneFromChunk w i s => eqSimdSetLaneFromChunk w i s
  | .ssePshufd i => eqSsePshufd i
  | .sseBitwise128 o => eqSseBitwise128 o
  | _ => eqTrue

end PureOpBeqAux

@[expose] def PureOp.beq (a b : PureOp) : Bool :=
  match Nat.beq a.ctorIdx b.ctorIdx with
  | true => PureOpBeqAux.beqSame a b
  | false => false

private def PureOp.allNullary : List PureOp := [
  .add64, .sub64, .mul64, .udiv64, .sdiv64,
  .and64, .or64, .xor64, .bic64, .orn64, .eon64,
  .shl64, .lsr64, .asr64, .ror64,
  .rbit64, .clz64, .cls64, .neg64, .not64,
  .rev64, .rev16_64, .rev32_64,
  .add32, .sub32, .mul32, .udiv32, .sdiv32,
  .and32, .or32, .xor32, .bic32, .orn32, .eon32,
  .shl32, .lsr32, .asr32, .ror32,
  .rbit32, .clz32, .cls32, .neg32, .not32,
  .rev32, .rev16_32,
  .madd64, .msub64, .madd32, .msub32,
  .umaddl, .umsubl, .smaddl, .smsubl,
  .umulh, .smulh,
  .zext32to64, .sext32to64, .trunc64to32,
  .zext8to32, .zext16to32, .sext8to32, .sext16to32,
  .zext8to64, .zext16to64, .sext8to64, .sext16to64,
  .subFlags64, .subFlags32, .addFlags64, .addFlags32, .andFlags64, .andFlags32,
  .adc64, .adc32, .sbc64, .sbc32,
  .adcFlags64, .adcFlags32, .sbcFlags64, .sbcFlags32,
  .dup8b, .cmeq8b, .cmltZero8b, .umaxv8b,
  .fmov64FromD, .fmov32FromS, .fmovDFrom64,
  .fmovSFrom32, .fmov64FromHiD, .fmovHiDFrom64,
  .simdAddpScalar,
  .add8, .add16, .sub8, .sub16,
  .subFlags8, .subFlags16, .addFlags8, .addFlags16, .andFlags8, .andFlags16,
  .urem32, .urem64, .srem32, .srem64,
  .rol32, .rol64,
  .ctz32, .ctz64, .popcnt32, .popcnt64, .parity8,
  .ssePcmpeqb, .ssePmovmskb
]

private def PureOp.byNullaryIdx (n : Nat) : Option PureOp :=
  PureOp.allNullary.find? (fun c => Nat.beq c.ctorIdx n)

private theorem PureOp.eq_of_byNullaryIdx (b x : PureOp)
    (h : PureOp.byNullaryIdx b.ctorIdx = some x) : b = x := by
  cases b <;> (simp only [PureOp.ctorIdx, PureOp.byNullaryIdx, PureOp.allNullary, List.find?] at h; try cases h)
  all_goals rfl

instance instBEqPureOp : BEq PureOp := ⟨PureOp.beq⟩

instance instLawfulBEqPureOp : LawfulBEq PureOp where
  rfl {a} := by
    cases a <;>
      simp [BEq.beq, PureOp.beq, PureOpBeqAux.beqSame,
        PureOpBeqAux.eqConst32, PureOpBeqAux.eqConst64, PureOpBeqAux.eqConst128,
        PureOpBeqAux.eqSymAddr, PureOpBeqAux.eqAllocaAddr,
        PureOpBeqAux.eqShl64Imm, PureOpBeqAux.eqLsr64Imm, PureOpBeqAux.eqAsr64Imm,
        PureOpBeqAux.eqShl32Imm, PureOpBeqAux.eqLsr32Imm, PureOpBeqAux.eqAsr32Imm,
        PureOpBeqAux.eqUbfm64, PureOpBeqAux.eqUbfm32, PureOpBeqAux.eqSbfm64, PureOpBeqAux.eqSbfm32,
        PureOpBeqAux.eqBfm64, PureOpBeqAux.eqBfm32, PureOpBeqAux.eqExtr64, PureOpBeqAux.eqExtr32,
        PureOpBeqAux.eqCsel64, PureOpBeqAux.eqCsel32, PureOpBeqAux.eqCsinc64, PureOpBeqAux.eqCsinc32,
        PureOpBeqAux.eqCsinv64, PureOpBeqAux.eqCsinv32, PureOpBeqAux.eqCsneg64, PureOpBeqAux.eqCsneg32,
        PureOpBeqAux.eqCcmp64, PureOpBeqAux.eqCcmp32, PureOpBeqAux.eqCcmn64, PureOpBeqAux.eqCcmn32,
        PureOpBeqAux.eqSimdThreeSame, PureOpBeqAux.eqSimdTwoRegMisc, PureOpBeqAux.eqSimdImmShift,
        PureOpBeqAux.eqSimdModImmRmw, PureOpBeqAux.eqSimdInsDup, PureOpBeqAux.eqSimdAcrossLanes,
        PureOpBeqAux.eqSimdPermute, PureOpBeqAux.eqSimdExt, PureOpBeqAux.eqSimdTbl,
        PureOpBeqAux.eqSimdThreeDiff, PureOpBeqAux.eqSimdDupScalar, PureOpBeqAux.eqSimdShlScalar,
        PureOpBeqAux.eqSimdPmull, PureOpBeqAux.eqSimdReplicate, PureOpBeqAux.eqSimdSetLane,
        PureOpBeqAux.eqSimdGetLane, PureOpBeqAux.eqSimdDeinterleave, PureOpBeqAux.eqSimdInterleave,
        PureOpBeqAux.eqSimdLd4rLane, PureOpBeqAux.eqSimdPackSingle, PureOpBeqAux.eqSimdSetLaneFromChunk,
        PureOpBeqAux.eqSsePshufd, PureOpBeqAux.eqSseBitwise128, PureOpBeqAux.eqTrue,
        Nat.beq_refl, bvBeq_refl, boolBeq_refl, intBeq_refl]
  eq_of_beq {a b} h := by
    change PureOp.beq a b = true at h
    unfold PureOp.beq at h
    split at h
    · rename_i hidx
      have hidxEq : a.ctorIdx = b.ctorIdx := Nat.eq_of_beq_eq_true hidx
      cases a
      all_goals
        dsimp only [PureOpBeqAux.beqSame] at h
        first
        | (exact (PureOp.eq_of_byNullaryIdx b _ (by rw [← hidxEq]; rfl)).symm)
        | (dsimp only [
            PureOpBeqAux.eqConst32, PureOpBeqAux.eqConst64, PureOpBeqAux.eqConst128,
            PureOpBeqAux.eqSymAddr, PureOpBeqAux.eqAllocaAddr,
            PureOpBeqAux.eqShl64Imm, PureOpBeqAux.eqLsr64Imm, PureOpBeqAux.eqAsr64Imm,
            PureOpBeqAux.eqShl32Imm, PureOpBeqAux.eqLsr32Imm, PureOpBeqAux.eqAsr32Imm,
            PureOpBeqAux.eqUbfm64, PureOpBeqAux.eqUbfm32, PureOpBeqAux.eqSbfm64, PureOpBeqAux.eqSbfm32,
            PureOpBeqAux.eqBfm64, PureOpBeqAux.eqBfm32, PureOpBeqAux.eqExtr64, PureOpBeqAux.eqExtr32,
            PureOpBeqAux.eqCsel64, PureOpBeqAux.eqCsel32, PureOpBeqAux.eqCsinc64, PureOpBeqAux.eqCsinc32,
            PureOpBeqAux.eqCsinv64, PureOpBeqAux.eqCsinv32, PureOpBeqAux.eqCsneg64, PureOpBeqAux.eqCsneg32,
            PureOpBeqAux.eqCcmp64, PureOpBeqAux.eqCcmp32, PureOpBeqAux.eqCcmn64, PureOpBeqAux.eqCcmn32,
            PureOpBeqAux.eqSimdThreeSame, PureOpBeqAux.eqSimdTwoRegMisc, PureOpBeqAux.eqSimdImmShift,
            PureOpBeqAux.eqSimdModImmRmw, PureOpBeqAux.eqSimdInsDup, PureOpBeqAux.eqSimdAcrossLanes,
            PureOpBeqAux.eqSimdPermute, PureOpBeqAux.eqSimdExt, PureOpBeqAux.eqSimdTbl,
            PureOpBeqAux.eqSimdThreeDiff, PureOpBeqAux.eqSimdDupScalar, PureOpBeqAux.eqSimdShlScalar,
            PureOpBeqAux.eqSimdPmull, PureOpBeqAux.eqSimdReplicate, PureOpBeqAux.eqSimdSetLane,
            PureOpBeqAux.eqSimdGetLane, PureOpBeqAux.eqSimdDeinterleave, PureOpBeqAux.eqSimdInterleave,
            PureOpBeqAux.eqSimdLd4rLane, PureOpBeqAux.eqSimdPackSingle, PureOpBeqAux.eqSimdSetLaneFromChunk,
            PureOpBeqAux.eqSsePshufd, PureOpBeqAux.eqSseBitwise128] at h
           split at h
           · try simp only [Bool.and_eq_true] at h
             try (rcases h with ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩)
             try (rcases h with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩)
             try (rcases h with ⟨⟨h1, h2⟩, h3⟩)
             try (rcases h with ⟨h1, h2⟩)
             congr 1 <;>
               first
               | exact Nat.eq_of_beq_eq_true ‹_›
               | exact eq_of_bvBeq ‹_›
               | exact eq_of_boolBeq ‹_›
               | exact eq_of_intBeq ‹_›
               | exact condCode_eq_of_ctorIdx ‹_›
               | exact memWidth_eq_of_ctorIdx ‹_›
           · cases h)
    · cases h

namespace OpBeqAux

@[expose] def eqPure (op1 : PureOp) (args1 : List Nat) : Op → Bool
  | .pure op2 args2 => PureOp.beq op1 op2 && listNatBeq args1 args2 | _ => false
@[expose] def eqUndef64 : Op → Bool | .undef64 => true | _ => false
@[expose] def eqLoad (w1 : MemWidth) (s1 o1 : Bool) (a1 : Nat) : Op → Bool
  | .load w2 s2 o2 a2 => Nat.beq w1.ctorIdx w2.ctorIdx && boolBeq s1 s2 && boolBeq o1 o2 && Nat.beq a1 a2 | _ => false
@[expose] def eqLoadPair64 (a1 : Nat) : Op → Bool | .loadPair64 a2 => Nat.beq a1 a2 | _ => false
@[expose] def eqLoadD (a1 : Nat) : Op → Bool | .loadD a2 => Nat.beq a1 a2 | _ => false
@[expose] def eqLoadQ (a1 : Nat) : Op → Bool | .loadQ a2 => Nat.beq a1 a2 | _ => false
@[expose] def eqLoadPairQ (a1 : Nat) : Op → Bool | .loadPairQ a2 => Nat.beq a1 a2 | _ => false
@[expose] def eqLoadVecN (q1 : Bool) (n1 a1 : Nat) : Op → Bool
  | .loadVecN q2 n2 a2 => boolBeq q1 q2 && Nat.beq n1 n2 && Nat.beq a1 a2 | _ => false
@[expose] def eqStore (w1 : MemWidth) (a1 v1 : Nat) : Op → Bool
  | .store w2 a2 v2 => Nat.beq w1.ctorIdx w2.ctorIdx && Nat.beq a1 a2 && Nat.beq v1 v2 | _ => false
@[expose] def eqStorePair64 (a1 v1 w1 : Nat) : Op → Bool
  | .storePair64 a2 v2 w2 => Nat.beq a1 a2 && Nat.beq v1 v2 && Nat.beq w1 w2 | _ => false
@[expose] def eqStoreD (a1 v1 : Nat) : Op → Bool | .storeD a2 v2 => Nat.beq a1 a2 && Nat.beq v1 v2 | _ => false
@[expose] def eqStoreQ (a1 v1 : Nat) : Op → Bool | .storeQ a2 v2 => Nat.beq a1 a2 && Nat.beq v1 v2 | _ => false
@[expose] def eqStorePairQ (a1 v1 w1 : Nat) : Op → Bool
  | .storePairQ a2 v2 w2 => Nat.beq a1 a2 && Nat.beq v1 v2 && Nat.beq w1 w2 | _ => false
@[expose] def eqStoreVecN (q1 : Bool) (a1 : Nat) (vs1 : List Nat) : Op → Bool
  | .storeVecN q2 a2 vs2 => boolBeq q1 q2 && Nat.beq a1 a2 && listNatBeq vs1 vs2 | _ => false
@[expose] def eqLoadAtomic (w1 : MemWidth) (o1 : Bool) (a1 : Nat) : Op → Bool
  | .loadAtomic w2 o2 a2 => Nat.beq w1.ctorIdx w2.ctorIdx && boolBeq o1 o2 && Nat.beq a1 a2 | _ => false
@[expose] def eqStoreAtomic (w1 : MemWidth) (a1 v1 : Nat) : Op → Bool
  | .storeAtomic w2 a2 v2 => Nat.beq w1.ctorIdx w2.ctorIdx && Nat.beq a1 a2 && Nat.beq v1 v2 | _ => false
@[expose] def eqAtomicRmw (op1 : AtomicRmwOp) (w1 : MemWidth) (o1 : Bool) (a1 v1 : Nat) : Op → Bool
  | .atomicRmw op2 w2 o2 a2 v2 =>
      Nat.beq op1.ctorIdx op2.ctorIdx && Nat.beq w1.ctorIdx w2.ctorIdx &&
      boolBeq o1 o2 && Nat.beq a1 a2 && Nat.beq v1 v2
  | _ => false
@[expose] def eqCas (w1 : MemWidth) (o1 : Bool) (a1 c1 n1 : Nat) : Op → Bool
  | .cas w2 o2 a2 c2 n2 =>
      Nat.beq w1.ctorIdx w2.ctorIdx && boolBeq o1 o2 && Nat.beq a1 a2 && Nat.beq c1 c2 && Nat.beq n1 n2
  | _ => false
@[expose] def eqStxr (w1 : MemWidth) (a1 v1 : Nat) : Op → Bool
  | .stxr w2 a2 v2 => Nat.beq w1.ctorIdx w2.ctorIdx && Nat.beq a1 a2 && Nat.beq v1 v2 | _ => false
@[expose] def eqCall (s1 : SymId) (args1 : List Nat) (rc1 vrc1 : Nat) : Op → Bool
  | .call s2 args2 rc2 vrc2 =>
      Nat.beq s1 s2 && listNatBeq args1 args2 && Nat.beq rc1 rc2 && Nat.beq vrc1 vrc2
  | _ => false
@[expose] def eqCallIndirect (t1 : Nat) (args1 : List Nat) (rc1 : Nat) (sr1 : Bool) (vac1 vrc1 : Nat) : Op → Bool
  | .callIndirect t2 args2 rc2 sr2 vac2 vrc2 =>
      Nat.beq t1 t2 && listNatBeq args1 args2 && Nat.beq rc1 rc2 &&
      boolBeq sr1 sr2 && Nat.beq vac1 vac2 && Nat.beq vrc1 vrc2
  | _ => false

end OpBeqAux

@[expose] def Op.beq : Op → Op → Bool
  | .pure op1 args1 => OpBeqAux.eqPure op1 args1
  | .undef64 => OpBeqAux.eqUndef64
  | .load w1 s1 o1 a1 => OpBeqAux.eqLoad w1 s1 o1 a1
  | .loadPair64 a1 => OpBeqAux.eqLoadPair64 a1
  | .loadD a1 => OpBeqAux.eqLoadD a1
  | .loadQ a1 => OpBeqAux.eqLoadQ a1
  | .loadPairQ a1 => OpBeqAux.eqLoadPairQ a1
  | .loadVecN q1 n1 a1 => OpBeqAux.eqLoadVecN q1 n1 a1
  | .store w1 a1 v1 => OpBeqAux.eqStore w1 a1 v1
  | .storePair64 a1 v1 w1 => OpBeqAux.eqStorePair64 a1 v1 w1
  | .storeD a1 v1 => OpBeqAux.eqStoreD a1 v1
  | .storeQ a1 v1 => OpBeqAux.eqStoreQ a1 v1
  | .storePairQ a1 v1 w1 => OpBeqAux.eqStorePairQ a1 v1 w1
  | .storeVecN q1 a1 vs1 => OpBeqAux.eqStoreVecN q1 a1 vs1
  | .loadAtomic w1 o1 a1 => OpBeqAux.eqLoadAtomic w1 o1 a1
  | .storeAtomic w1 a1 v1 => OpBeqAux.eqStoreAtomic w1 a1 v1
  | .atomicRmw op1 w1 o1 a1 v1 => OpBeqAux.eqAtomicRmw op1 w1 o1 a1 v1
  | .cas w1 o1 a1 c1 n1 => OpBeqAux.eqCas w1 o1 a1 c1 n1
  | .stxr w1 a1 v1 => OpBeqAux.eqStxr w1 a1 v1
  | .call s1 args1 rc1 vrc1 => OpBeqAux.eqCall s1 args1 rc1 vrc1
  | .callIndirect t1 args1 rc1 sr1 vac1 vrc1 => OpBeqAux.eqCallIndirect t1 args1 rc1 sr1 vac1 vrc1

instance instBEqOp : BEq Op := ⟨Op.beq⟩

instance instLawfulBEqOp : LawfulBEq Op where
  rfl {a} := by
    cases a <;>
      simp [BEq.beq, Op.beq,
        OpBeqAux.eqPure, OpBeqAux.eqUndef64, OpBeqAux.eqLoad, OpBeqAux.eqLoadPair64,
        OpBeqAux.eqLoadD, OpBeqAux.eqLoadQ, OpBeqAux.eqLoadPairQ, OpBeqAux.eqLoadVecN,
        OpBeqAux.eqStore, OpBeqAux.eqStorePair64, OpBeqAux.eqStoreD, OpBeqAux.eqStoreQ,
        OpBeqAux.eqStorePairQ, OpBeqAux.eqStoreVecN, OpBeqAux.eqLoadAtomic, OpBeqAux.eqStoreAtomic,
        OpBeqAux.eqAtomicRmw, OpBeqAux.eqCas, OpBeqAux.eqStxr, OpBeqAux.eqCall, OpBeqAux.eqCallIndirect,
        Nat.beq_refl, boolBeq_refl, listNatBeq_refl,
        show ∀ x : PureOp, PureOp.beq x x = true from fun x => beq_self_eq_true x]
  eq_of_beq {a b} h := by
    change Op.beq a b = true at h
    cases a <;> cases b <;>
      dsimp only [Op.beq,
        OpBeqAux.eqPure, OpBeqAux.eqUndef64, OpBeqAux.eqLoad, OpBeqAux.eqLoadPair64,
        OpBeqAux.eqLoadD, OpBeqAux.eqLoadQ, OpBeqAux.eqLoadPairQ, OpBeqAux.eqLoadVecN,
        OpBeqAux.eqStore, OpBeqAux.eqStorePair64, OpBeqAux.eqStoreD, OpBeqAux.eqStoreQ,
        OpBeqAux.eqStorePairQ, OpBeqAux.eqStoreVecN, OpBeqAux.eqLoadAtomic, OpBeqAux.eqStoreAtomic,
        OpBeqAux.eqAtomicRmw, OpBeqAux.eqCas, OpBeqAux.eqStxr, OpBeqAux.eqCall, OpBeqAux.eqCallIndirect] at h
    all_goals try cases h
    all_goals try rfl
    all_goals
      try simp only [Bool.and_eq_true] at h
      try (rcases h with ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩)
      try (rcases h with ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩)
      try (rcases h with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩)
      try (rcases h with ⟨⟨h1, h2⟩, h3⟩)
      try (rcases h with ⟨h1, h2⟩)
      congr 1 <;>
        first
        | exact Nat.eq_of_beq_eq_true ‹_›
        | exact eq_of_boolBeq ‹_›
        | exact eq_of_listNatBeq ‹_›
        | exact memWidth_eq_of_ctorIdx ‹_›
        | exact atomicOp_eq_of_ctorIdx ‹_›
        | exact eq_of_beq (α := PureOp) ‹_›

@[expose] def Cond.beq (a b : Cond) : Bool :=
  match a with
  | .flags c1 f1 => match b with | .flags c2 f2 => Nat.beq c1.ctorIdx c2.ctorIdx && Nat.beq f1 f2 | _ => false
  | .eqZero64 v1 => match b with | .eqZero64 v2 => Nat.beq v1 v2 | _ => false
  | .neZero64 v1 => match b with | .neZero64 v2 => Nat.beq v1 v2 | _ => false
  | .eqZero32 v1 => match b with | .eqZero32 v2 => Nat.beq v1 v2 | _ => false
  | .neZero32 v1 => match b with | .neZero32 v2 => Nat.beq v1 v2 | _ => false
  | .bitZero64 v1 k1 => match b with | .bitZero64 v2 k2 => Nat.beq v1 v2 && Nat.beq k1 k2 | _ => false
  | .bitOne64 v1 k1 => match b with | .bitOne64 v2 k2 => Nat.beq v1 v2 && Nat.beq k1 k2 | _ => false
  | .bitZero32 v1 k1 => match b with | .bitZero32 v2 k2 => Nat.beq v1 v2 && Nat.beq k1 k2 | _ => false
  | .bitOne32 v1 k1 => match b with | .bitOne32 v2 k2 => Nat.beq v1 v2 && Nat.beq k1 k2 | _ => false

instance instBEqCond : BEq Cond := ⟨Cond.beq⟩

instance instLawfulBEqCond : LawfulBEq Cond where
  rfl {a} := by cases a <;> simp [BEq.beq, Cond.beq, Nat.beq_refl]
  eq_of_beq {a b} h := by
    change Cond.beq a b = true at h
    cases a <;> (dsimp only [Cond.beq] at h; split at h)
    all_goals try cases h
    all_goals
      try simp only [Bool.and_eq_true] at h
      try (rcases h with ⟨h1, h2⟩)
      congr 1 <;>
        first
        | exact Nat.eq_of_beq_eq_true ‹_›
        | exact condCode_eq_of_ctorIdx ‹_›

@[expose] def switchCaseBeq (a b : BitVec 64 × BlockId × List Nat) : Bool :=
  bvBeq a.1 b.1 && Nat.beq a.2.1 b.2.1 && listNatBeq a.2.2 b.2.2

private theorem switchCaseBeq_refl (a : BitVec 64 × BlockId × List Nat) :
    switchCaseBeq a a = true := by
  simp [switchCaseBeq, bvBeq_refl, Nat.beq_refl, listNatBeq_refl]

private theorem eq_of_switchCaseBeq {a b : BitVec 64 × BlockId × List Nat}
    (h : switchCaseBeq a b = true) : a = b := by
  rcases a with ⟨k1, t1, as1⟩
  rcases b with ⟨k2, t2, as2⟩
  simp only [switchCaseBeq, Bool.and_eq_true] at h
  rcases h with ⟨⟨hk, ht⟩, has⟩
  rw [eq_of_bvBeq hk, Nat.eq_of_beq_eq_true ht, eq_of_listNatBeq has]

namespace TermBeqAux

@[expose] def eqJump (t1 : BlockId) (as1 : List Nat) : Term → Bool
  | .jump t2 as2 => Nat.beq t1 t2 && listNatBeq as1 as2 | _ => false
@[expose] def eqCondBr (c1 : Cond) (t1 : BlockId) (ta1 : List Nat) (f1 : BlockId) (fa1 : List Nat) : Term → Bool
  | .condBr c2 t2 ta2 f2 fa2 =>
      Cond.beq c1 c2 && Nat.beq t1 t2 && listNatBeq ta1 ta2 && Nat.beq f1 f2 && listNatBeq fa1 fa2
  | _ => false
@[expose] def eqRet (vs1 : List Nat) : Term → Bool | .ret vs2 => listNatBeq vs1 vs2 | _ => false
@[expose] def eqTailCall (s1 : SymId) (as1 : List Nat) : Term → Bool
  | .tailCall s2 as2 => Nat.beq s1 s2 && listNatBeq as1 as2 | _ => false
@[expose] def eqCallNoRet (s1 : SymId) (as1 : List Nat) : Term → Bool
  | .callNoRet s2 as2 => Nat.beq s1 s2 && listNatBeq as1 as2 | _ => false
@[expose] def eqTailCallIndirect (t1 : Nat) (as1 : List Nat) (vac1 vrc1 : Nat) : Term → Bool
  | .tailCallIndirect t2 as2 vac2 vrc2 =>
      Nat.beq t1 t2 && listNatBeq as1 as2 && Nat.beq vac1 vac2 && Nat.beq vrc1 vrc2
  | _ => false
@[expose] def eqSwitch (s1 : Nat) (cs1 : List (BitVec 64 × BlockId × List Nat)) : Term → Bool
  | .switch s2 cs2 => Nat.beq s1 s2 && listBeq switchCaseBeq cs1 cs2 | _ => false
@[expose] def eqUnreachable : Term → Bool | .unreachable => true | _ => false

end TermBeqAux

@[expose] def Term.beq : Term → Term → Bool
  | .jump t1 as1 => TermBeqAux.eqJump t1 as1
  | .condBr c1 t1 ta1 f1 fa1 => TermBeqAux.eqCondBr c1 t1 ta1 f1 fa1
  | .ret vs1 => TermBeqAux.eqRet vs1
  | .tailCall s1 as1 => TermBeqAux.eqTailCall s1 as1
  | .callNoRet s1 as1 => TermBeqAux.eqCallNoRet s1 as1
  | .tailCallIndirect t1 as1 vac1 vrc1 => TermBeqAux.eqTailCallIndirect t1 as1 vac1 vrc1
  | .switch s1 cs1 => TermBeqAux.eqSwitch s1 cs1
  | .unreachable => TermBeqAux.eqUnreachable

instance instBEqTerm : BEq Term := ⟨Term.beq⟩

instance instLawfulBEqTerm : LawfulBEq Term where
  rfl {a} := by
    cases a <;>
      simp [BEq.beq, Term.beq,
        TermBeqAux.eqJump, TermBeqAux.eqCondBr, TermBeqAux.eqRet, TermBeqAux.eqTailCall,
        TermBeqAux.eqCallNoRet, TermBeqAux.eqTailCallIndirect, TermBeqAux.eqSwitch, TermBeqAux.eqUnreachable,
        Nat.beq_refl, listNatBeq_refl,
        listBeq_refl switchCaseBeq_refl,
        show ∀ c : Cond, Cond.beq c c = true from fun c => beq_self_eq_true c]
  eq_of_beq {a b} h := by
    change Term.beq a b = true at h
    cases a <;> cases b <;>
      dsimp only [Term.beq,
        TermBeqAux.eqJump, TermBeqAux.eqCondBr, TermBeqAux.eqRet, TermBeqAux.eqTailCall,
        TermBeqAux.eqCallNoRet, TermBeqAux.eqTailCallIndirect, TermBeqAux.eqSwitch, TermBeqAux.eqUnreachable] at h
    all_goals try cases h
    all_goals try rfl
    all_goals
      try simp only [Bool.and_eq_true] at h
      try (rcases h with ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩)
      try (rcases h with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩)
      try (rcases h with ⟨h1, h2⟩)
      congr 1 <;>
        first
        | exact Nat.eq_of_beq_eq_true ‹_›
        | exact eq_of_listNatBeq ‹_›
        | exact eq_of_listBeq eq_of_switchCaseBeq ‹_›
        | exact eq_of_beq (α := Cond) ‹_›

@[expose] def BasicBlock.beq (a b : BasicBlock) : Bool :=
  listBeq Ty.beq a.params b.params &&
  listBeq Op.beq a.ops b.ops &&
  Term.beq a.term b.term

instance instBEqBasicBlock : BEq BasicBlock := ⟨BasicBlock.beq⟩

instance instLawfulBEqBasicBlock : LawfulBEq BasicBlock where
  rfl {a} := by
    simp [BEq.beq, BasicBlock.beq,
      listBeq_refl (eq := Ty.beq) (fun t => beq_self_eq_true t),
      listBeq_refl (eq := Op.beq) (fun o => beq_self_eq_true o),
      show ∀ t : Term, Term.beq t t = true from fun t => beq_self_eq_true t]
  eq_of_beq {a b} h := by
    cases a; cases b
    simp only [BEq.beq, BasicBlock.beq, Bool.and_eq_true] at h
    rcases h with ⟨⟨hp, ho⟩, ht⟩
    rw [eq_of_listBeq (eq := Ty.beq) (fun h => eq_of_beq (α := Ty) h) hp,
        eq_of_listBeq (eq := Op.beq) (fun h => eq_of_beq (α := Op) h) ho,
        eq_of_beq (α := Term) ht]

@[expose] def IRFn.beq (a b : IRFn) : Bool :=
  (a.name == b.name) &&
  Nat.beq a.entry b.entry &&
  listBeq Ty.beq a.params b.params &&
  listBeq Ty.beq a.retTys b.retTys &&
  listNatBeq a.allocas b.allocas &&
  listBeq BasicBlock.beq a.blocks b.blocks

instance instBEqIRFn : BEq IRFn := ⟨IRFn.beq⟩

instance instLawfulBEqIRFn : LawfulBEq IRFn where
  rfl {a} := by
    simp [BEq.beq, IRFn.beq, Nat.beq_refl, listNatBeq_refl,
      listBeq_refl (eq := Ty.beq) (fun t => beq_self_eq_true t),
      listBeq_refl (eq := BasicBlock.beq) (fun blk => beq_self_eq_true blk)]
  eq_of_beq {a b} h := by
    cases a; cases b
    simp only [BEq.beq, IRFn.beq, Bool.and_eq_true] at h
    rcases h with ⟨⟨⟨⟨⟨hn, he⟩, hp⟩, hr⟩, ha⟩, hb⟩
    rw [of_decide_eq_true hn, Nat.eq_of_beq_eq_true he,
        eq_of_listBeq (eq := Ty.beq) (fun h => eq_of_beq (α := Ty) h) hp,
        eq_of_listBeq (eq := Ty.beq) (fun h => eq_of_beq (α := Ty) h) hr,
        eq_of_listNatBeq ha,
        eq_of_listBeq (eq := BasicBlock.beq) (fun h => eq_of_beq (α := BasicBlock) h) hb]

/-! ## Pure Evaluators for `PureOp`, `Cond`, & Memory Decoding/Encoding -/

/-- Look up De Bruijn index `i` in `env` (structural recursion so `dsimp` reduces directly). -/
@[expose, reducible] def envGet : List Val → Nat → Val
  | [], _ => .i64 0#64
  | v :: _, 0 => v
  | _ :: rest, i + 1 => envGet rest i

/-- Evaluate a list of De Bruijn indices against `env`. -/
@[expose, reducible] def envGetList (env : List Val) : List Nat → List Val
  | [] => []
  | i :: rest => envGet env i :: envGetList env rest

/-- Evaluate a `PureOp` given concrete argument values, symbol resolver, and alloca bases. -/
@[expose, reducible] def evalPureOp (symAddr : SymId → BitVec 64)
    (allocaBase : AllocaId → BitVec 64) : PureOp → List Val → Val
  | .const32 v, _ => .i32 v
  | .const64 v, _ => .i64 v
  | .const128 v, _ => .v128 v
  | .symAddr s off, _ => .i64 (symAddr s + BitVec.ofInt 64 off)
  | .allocaAddr slot off, _ => .i64 (allocaBase slot + BitVec.ofInt 64 off)
  -- 64-bit ALU
  | .add64, [a, b] => .i64 (a.as64 + b.as64)
  | .sub64, [a, b] => .i64 (a.as64 - b.as64)
  | .mul64, [a, b] => .i64 (a.as64 * b.as64)
  | .udiv64, [a, b] => .i64 (if b.as64 == 0#64 then 0#64 else a.as64 / b.as64)
  | .sdiv64, [a, b] => .i64 (if b.as64 == 0#64 then 0#64 else BitVec.sdiv a.as64 b.as64)
  | .and64, [a, b] => .i64 (a.as64 &&& b.as64)
  | .or64, [a, b] => .i64 (a.as64 ||| b.as64)
  | .xor64, [a, b] => .i64 (a.as64 ^^^ b.as64)
  | .bic64, [a, b] => .i64 (a.as64 &&& ~~~b.as64)
  | .orn64, [a, b] => .i64 (a.as64 ||| ~~~b.as64)
  | .eon64, [a, b] => .i64 (a.as64 ^^^ ~~~b.as64)
  | .shl64, [a, b] => .i64 (a.as64 <<< (b.as64.toNat % 64))
  | .lsr64, [a, b] => .i64 (a.as64 >>> (b.as64.toNat % 64))
  | .asr64, [a, b] => .i64 (BitVec.sshiftRight a.as64 (b.as64.toNat % 64))
  | .ror64, [a, b] => .i64 (BitVec.rotateRight a.as64 (b.as64.toNat % 64))
  | .shl64Imm n, [a] => .i64 (a.as64 <<< (n % 64))
  | .lsr64Imm n, [a] => .i64 (a.as64 >>> (n % 64))
  | .asr64Imm n, [a] => .i64 (BitVec.sshiftRight a.as64 (n % 64))
  | .rbit64, [a] => .i64 (AsmCore.reverseBits a.as64)
  | .clz64, [a] => .i64 (BitVec.ofNat 64 (AsmCore.countLeadingZeros a.as64))
  | .cls64, [a] => .i64 (BitVec.ofNat 64 (AsmCore.countLeadingSigns a.as64))
  | .neg64, [a] => .i64 (0#64 - a.as64)
  | .not64, [a] => .i64 (~~~a.as64)
  | .rev64, [a] => .i64 (AsmCore.rev64 a.as64)
  | .rev16_64, [a] => .i64 (AsmCore.rev16_64 a.as64)
  | .rev32_64, [a] => .i64 (AsmCore.rev32_64 a.as64)
  -- 32-bit ALU
  | .add32, [a, b] => .i32 (a.as32 + b.as32)
  | .sub32, [a, b] => .i32 (a.as32 - b.as32)
  | .mul32, [a, b] => .i32 (a.as32 * b.as32)
  | .udiv32, [a, b] => .i32 (if b.as32 == 0#32 then 0#32 else a.as32 / b.as32)
  | .sdiv32, [a, b] => .i32 (if b.as32 == 0#32 then 0#32 else BitVec.sdiv a.as32 b.as32)
  | .and32, [a, b] => .i32 (a.as32 &&& b.as32)
  | .or32, [a, b] => .i32 (a.as32 ||| b.as32)
  | .xor32, [a, b] => .i32 (a.as32 ^^^ b.as32)
  | .bic32, [a, b] => .i32 (a.as32 &&& ~~~b.as32)
  | .orn32, [a, b] => .i32 (a.as32 ||| ~~~b.as32)
  | .eon32, [a, b] => .i32 (a.as32 ^^^ ~~~b.as32)
  | .shl32, [a, b] => .i32 (a.as32 <<< (b.as32.toNat % 32))
  | .lsr32, [a, b] => .i32 (a.as32 >>> (b.as32.toNat % 32))
  | .asr32, [a, b] => .i32 (BitVec.sshiftRight a.as32 (b.as32.toNat % 32))
  | .ror32, [a, b] => .i32 (BitVec.rotateRight a.as32 (b.as32.toNat % 32))
  | .shl32Imm n, [a] => .i32 (a.as32 <<< (n % 32))
  | .lsr32Imm n, [a] => .i32 (a.as32 >>> (n % 32))
  | .asr32Imm n, [a] => .i32 (BitVec.sshiftRight a.as32 (n % 32))
  | .rbit32, [a] => .i32 (AsmCore.reverseBits a.as32)
  | .clz32, [a] => .i32 (BitVec.ofNat 32 (AsmCore.countLeadingZeros a.as32))
  | .cls32, [a] => .i32 (BitVec.ofNat 32 (AsmCore.countLeadingSigns a.as32))
  | .neg32, [a] => .i32 (0#32 - a.as32)
  | .not32, [a] => .i32 (~~~a.as32)
  | .rev32, [a] => .i32 ((AsmCore.rev32_64 (a.as32.zeroExtend 64)).truncate 32)
  | .rev16_32, [a] => .i32 ((AsmCore.rev16_64 (a.as32.zeroExtend 64)).truncate 32)
  -- 3-source multiply-accumulate & high multiply
  | .madd64, [rn, rm, ra] => .i64 (ra.as64 + rn.as64 * rm.as64)
  | .msub64, [rn, rm, ra] => .i64 (ra.as64 - rn.as64 * rm.as64)
  | .madd32, [rn, rm, ra] => .i32 (ra.as32 + rn.as32 * rm.as32)
  | .msub32, [rn, rm, ra] => .i32 (ra.as32 - rn.as32 * rm.as32)
  | .umaddl, [rn, rm, ra] => .i64 (ra.as64 + rn.as32.zeroExtend 64 * rm.as32.zeroExtend 64)
  | .umsubl, [rn, rm, ra] => .i64 (ra.as64 - rn.as32.zeroExtend 64 * rm.as32.zeroExtend 64)
  | .smaddl, [rn, rm, ra] => .i64 (ra.as64 + rn.as32.signExtend 64 * rm.as32.signExtend 64)
  | .smsubl, [rn, rm, ra] => .i64 (ra.as64 - rn.as32.signExtend 64 * rm.as32.signExtend 64)
  | .umulh, [rn, rm] => .i64 (((rn.as64.zeroExtend 128 * rm.as64.zeroExtend 128) >>> 64).truncate 64)
  | .smulh, [rn, rm] => .i64 (((rn.as64.signExtend 128 * rm.as64.signExtend 128) >>> 64).truncate 64)
  -- General bitfield & extract
  | .ubfm64 immr imms, [a] => .i64 (AsmCore.evalBitfield .W64 .UBFM 0#64 a.as64 immr imms)
  | .ubfm32 immr imms, [a] => .i32 ((AsmCore.evalBitfield .W32 .UBFM 0#64 (a.as32.zeroExtend 64) immr imms).truncate 32)
  | .sbfm64 immr imms, [a] => .i64 (AsmCore.evalBitfield .W64 .SBFM 0#64 a.as64 immr imms)
  | .sbfm32 immr imms, [a] => .i32 ((AsmCore.evalBitfield .W32 .SBFM 0#64 (a.as32.zeroExtend 64) immr imms).truncate 32)
  | .bfm64 immr imms, [dst, src] => .i64 (AsmCore.evalBitfield .W64 .BFM dst.as64 src.as64 immr imms)
  | .bfm32 immr imms, [dst, src] => .i32 ((AsmCore.evalBitfield .W32 .BFM (dst.as32.zeroExtend 64) (src.as32.zeroExtend 64) immr imms).truncate 32)
  | .extr64 lsb, [rn, rm] => .i64 (((rn.as64 ++ rm.as64) >>> (lsb % 64)).truncate 64)
  | .extr32 lsb, [rn, rm] => .i32 (((rn.as32 ++ rm.as32) >>> (lsb % 32)).truncate 32)
  -- Width conversions
  | .zext32to64, [a] => .i64 (a.as32.zeroExtend 64)
  | .sext32to64, [a] => .i64 (a.as32.signExtend 64)
  | .trunc64to32, [a] => .i32 (a.as64.truncate 32)
  | .zext8to32, [a] => .i32 ((a.as32.truncate 8).zeroExtend 32)
  | .zext16to32, [a] => .i32 ((a.as32.truncate 16).zeroExtend 32)
  | .sext8to32, [a] => .i32 ((a.as32.truncate 8).signExtend 32)
  | .sext16to32, [a] => .i32 ((a.as32.truncate 16).signExtend 32)
  | .zext8to64, [a] => .i64 ((a.as64.truncate 8).zeroExtend 64)
  | .zext16to64, [a] => .i64 ((a.as64.truncate 16).zeroExtend 64)
  | .sext8to64, [a] => .i64 ((a.as64.truncate 8).signExtend 64)
  | .sext16to64, [a] => .i64 ((a.as64.truncate 16).signExtend 64)
  -- Flags
  | .subFlags64, [a, b] => .flags (subPState a.as64 b.as64)
  | .subFlags32, [a, b] => .flags (subPState a.as32 b.as32)
  | .addFlags64, [a, b] => .flags (addPState a.as64 b.as64)
  | .addFlags32, [a, b] => .flags (addPState a.as32 b.as32)
  | .andFlags64, [a, b] => .flags (logicalPState (a.as64 &&& b.as64))
  | .andFlags32, [a, b] => .flags (logicalPState (a.as32 &&& b.as32))
  -- Carry-chain ALU & flags
  | .adc64, [a, b, f] => .i64 (adcVal a.as64 b.as64 f.asFlags.c)
  | .adc32, [a, b, f] => .i32 (adcVal a.as32 b.as32 f.asFlags.c)
  | .sbc64, [a, b, f] => .i64 (sbcVal a.as64 b.as64 f.asFlags.c)
  | .sbc32, [a, b, f] => .i32 (sbcVal a.as32 b.as32 f.asFlags.c)
  | .adcFlags64, [a, b, f] => .flags (adcPState a.as64 b.as64 f.asFlags.c)
  | .adcFlags32, [a, b, f] => .flags (adcPState a.as32 b.as32 f.asFlags.c)
  | .sbcFlags64, [a, b, f] => .flags (sbcPState a.as64 b.as64 f.asFlags.c)
  | .sbcFlags32, [a, b, f] => .flags (sbcPState a.as32 b.as32 f.asFlags.c)
  -- Flag consumers
  | .csel64 c, [a, b, f] => .i64 (if AsmCore.ConditionHolds c f.asFlags then a.as64 else b.as64)
  | .csel32 c, [a, b, f] => .i32 (if AsmCore.ConditionHolds c f.asFlags then a.as32 else b.as32)
  | .csinc64 c, [a, b, f] => .i64 (if AsmCore.ConditionHolds c f.asFlags then a.as64 else b.as64 + 1#64)
  | .csinc32 c, [a, b, f] => .i32 (if AsmCore.ConditionHolds c f.asFlags then a.as32 else b.as32 + 1#32)
  | .csinv64 c, [a, b, f] => .i64 (if AsmCore.ConditionHolds c f.asFlags then a.as64 else ~~~b.as64)
  | .csinv32 c, [a, b, f] => .i32 (if AsmCore.ConditionHolds c f.asFlags then a.as32 else ~~~b.as32)
  | .csneg64 c, [a, b, f] => .i64 (if AsmCore.ConditionHolds c f.asFlags then a.as64 else 0#64 - b.as64)
  | .csneg32 c, [a, b, f] => .i32 (if AsmCore.ConditionHolds c f.asFlags then a.as32 else 0#32 - b.as32)
  | .ccmp64 c nzcv, [a, b, f] =>
      .flags (if AsmCore.ConditionHolds c f.asFlags then subPState a.as64 b.as64 else PState.ofBits4 nzcv)
  | .ccmp32 c nzcv, [a, b, f] =>
      .flags (if AsmCore.ConditionHolds c f.asFlags then subPState a.as32 b.as32 else PState.ofBits4 nzcv)
  | .ccmn64 c nzcv, [a, b, f] =>
      .flags (if AsmCore.ConditionHolds c f.asFlags then addPState a.as64 b.as64 else PState.ofBits4 nzcv)
  | .ccmn32 c nzcv, [a, b, f] =>
      .flags (if AsmCore.ConditionHolds c f.asFlags then addPState a.as32 b.as32 else PState.ofBits4 nzcv)
  -- SIMD
  | .dup8b, [a] => .v128 (evalDup8b a.as32)
  | .cmeq8b, [a, b] => .v128 (evalCmeq8b a.as128 b.as128)
  | .cmltZero8b, [a] => .v128 (evalCmltZero8b a.as128)
  | .umaxv8b, [a] => .v128 (evalUmaxv8b a.as128)
  | .fmov64FromD, [a] => .i64 (a.as128.truncate 64)
  | .fmov32FromS, [a] => .i32 (a.as128.truncate 32)
  | .fmovDFrom64, [a] => .v128 (a.as64.zeroExtend 128)
  | .fmovSFrom32, [a] => .v128 (a.as32.zeroExtend 128)
  | .fmov64FromHiD, [a] => .i64 ((a.as128 >>> 64).truncate 64)
  | .fmovHiDFrom64, [vd, val64] =>
      .v128 ((vd.as128 &&& 0xffffffffffffffff#128) ||| (val64.as64.zeroExtend 128 <<< 64))
  | .simdThreeSame q u size opc, [vn, vm] =>
      .v128 (evalSimdThreeSameVal q u size opc vn.as128 vm.as128 0#128)
  | .simdThreeSame q u size opc, [vn, vm, vd] =>
      .v128 (evalSimdThreeSameVal q u size opc vn.as128 vm.as128 vd.as128)
  | .simdTwoRegMisc q u size opc, [vn] =>
      .v128 (evalSimdTwoRegMiscVal q u size opc vn.as128 0#128)
  | .simdTwoRegMisc q u size opc, [vn, vd] =>
      .v128 (evalSimdTwoRegMiscVal q u size opc vn.as128 vd.as128)
  | .simdImmShift q op immh immb opc, [vn] =>
      .v128 (evalSimdImmShiftVal q op immh immb opc vn.as128 0#128)
  | .simdImmShift q op immh immb opc, [vn, vd] =>
      .v128 (evalSimdImmShiftVal q op immh immb opc vn.as128 vd.as128)
  | .simdModImmRmw q op immb opc rn, [vd] =>
      .v128 (evalSimdModImmRmwVal q op immb opc rn vd.as128)
  | .simdInsDup q op imm5 imm4, args =>
      if !op && (imm4 == 0b0111#4 || imm4 == 0b0101#4) then
        let vn := (args.getD 0 (.v128 0#128)).as128
        let res64 := evalSimdInsDupGprVal imm5 imm4 vn
        if q then .i64 res64 else .i32 (res64.truncate 32)
      else if !op && (imm4 == 0b0001#4 || imm4 == 0b0011#4) then
        let src128 := (args.getD 0 (.i64 0#64)).as64.zeroExtend 128
        let vd := (args.getD 1 (.v128 0#128)).as128
        .v128 (evalSimdInsDupVecVal q op imm5 imm4 src128 vd)
      else
        let src128 := (args.getD 0 (.v128 0#128)).as128
        let vd := (args.getD 1 (.v128 0#128)).as128
        .v128 (evalSimdInsDupVecVal q op imm5 imm4 src128 vd)
  | .simdAcrossLanes q u size opc, [vn] =>
      .v128 (evalSimdAcrossLanesVal q u size opc vn.as128)
  | .simdPermute q size opc, [vn, vm] =>
      .v128 (evalSimdPermuteVal q size opc vn.as128 vm.as128)
  | .simdExt q imm4, [vn, vm] =>
      .v128 (evalSimdExtVal q imm4 vn.as128 vm.as128)
  | .simdTbl q len isTbx, args =>
      let nTbl := len.toNat + 1
      let t0 := (args.getD 0 (.v128 0#128)).as128
      let t1 := if len == 0#2 then 0#128 else (args.getD 1 (.v128 0#128)).as128
      let t2 := if len == 2#2 || len == 3#2 then (args.getD 2 (.v128 0#128)).as128 else 0#128
      let t3 := if len == 3#2 then (args.getD 3 (.v128 0#128)).as128 else 0#128
      let vm := (args.getD nTbl (.v128 0#128)).as128
      let vd := if isTbx then (args.getD (nTbl + 1) (.v128 0#128)).as128 else 0#128
      .v128 (evalSimdTblVal q len isTbx t0 t1 t2 t3 vm vd)
  | .simdThreeDiff q u size opc, [vn, vm] =>
      .v128 (AsmCore.evalSimdThreeDiff q u size opc 0#128 vn.as128 vm.as128)
  | .simdThreeDiff q u size opc, [vn, vm, vd] =>
      .v128 (AsmCore.evalSimdThreeDiff q u size opc vd.as128 vn.as128 vm.as128)
  | .simdDupScalar imm5, [vn] =>
      .v128 (AsmCore.evalSimdDupScalar imm5 vn.as128)
  | .simdAddpScalar, [vn] =>
      .v128 ((vn.as128.extractLsb' 0 64 + vn.as128.extractLsb' 64 64).zeroExtend 128)
  | .simdShlScalar shift, [vn] =>
      .v128 (((vn.as128.truncate 64) <<< shift.toNat).zeroExtend 128)
  | .simdPmull q is64, [vn, vm] =>
      .v128 (AsmCore.evalPmull q is64 vn.as128 vm.as128)
  | .simdReplicate q w, [elem] =>
      .v128 (AsmCore.replicateSimdElem q w elem.as64)
  | .simdSetLane esize idx, [vt, elem] =>
      .v128 (AsmCore.setSimdLane vt.as128 (esize * 8) idx (elem.as64.zeroExtend 128))
  | .simdGetLane esize idx, [vt] =>
      let lane64 := (AsmCore.getSimdLane vt.as128 (esize * 8) idx).truncate 64
      if esize == 8 then .i64 lane64 else .i32 (lane64.truncate 32)
  | .simdDeinterleave q size selem sIdx, args =>
      let c0 := (args.getD 0 (.v128 0#128)).as128
      let c1 := (args.getD 1 (.v128 0#128)).as128
      let c2 := (args.getD 2 (.v128 0#128)).as128
      let c3 := (args.getD 3 (.v128 0#128)).as128
      .v128 (AsmCore.simdDeinterleaveReg q size selem sIdx c0 c1 c2 c3)
  | .simdInterleave q size selem k, args =>
      let v0 := (args.getD 0 (.v128 0#128)).as128
      let v1 := (args.getD 1 (.v128 0#128)).as128
      let v2 := (args.getD 2 (.v128 0#128)).as128
      let v3 := (args.getD 3 (.v128 0#128)).as128
      .v128 (evalSimdInterleaveVal q size selem k v0 v1 v2 v3)
  | .simdLd4rLane q size s, args =>
      let raw0 : BitVec 128 :=
        match size with
        | 0#2 => (args.getD 0 (.i32 0#32)).as32.zeroExtend 128
        | 1#2 => (args.getD 0 (.i64 0#64)).as64.zeroExtend 128
        | _   => (args.getD 0 (.v128 0#128)).as128
      let raw1 : BitVec 128 := (args.getD 1 (.v128 0#128)).as128
      .v128 (evalSimdLd4rLaneVal q size s raw0 raw1)
  | .simdPackSingle w idx, args =>
      let bits := evalSimdPackSingleBits w idx (args.map Val.as128)
      let total := args.length * w.bytes
      if total <= 4 then .i32 (bits.truncate 32)
      else if total <= 8 then .i64 (bits.truncate 64)
      else .v128 bits
  | .simdSetLaneFromChunk w idx s, [oldV, raw] =>
      let raw128 : BitVec 128 :=
        match raw with
        | .i32 x => x.zeroExtend 128
        | .i64 x => x.zeroExtend 128
        | .v128 x => x
        | _ => 0#128
      .v128 (evalSimdSetLaneFromChunkVal w idx s oldV.as128 raw128)
  -- Sub-word & extended integer ALU / flags / 128-bit SSE2 pure ops
  | .add8, [a, b] => .i32 (((a.as32.truncate 8) + (b.as32.truncate 8)).zeroExtend 32)
  | .add16, [a, b] => .i32 (((a.as32.truncate 16) + (b.as32.truncate 16)).zeroExtend 32)
  | .sub8, [a, b] => .i32 (((a.as32.truncate 8) - (b.as32.truncate 8)).zeroExtend 32)
  | .sub16, [a, b] => .i32 (((a.as32.truncate 16) - (b.as32.truncate 16)).zeroExtend 32)
  | .subFlags8, [a, b] => .flags (subPState (a.as32.truncate 8) (b.as32.truncate 8))
  | .subFlags16, [a, b] => .flags (subPState (a.as32.truncate 16) (b.as32.truncate 16))
  | .addFlags8, [a, b] => .flags (addPState (a.as32.truncate 8) (b.as32.truncate 8))
  | .addFlags16, [a, b] => .flags (addPState (a.as32.truncate 16) (b.as32.truncate 16))
  | .andFlags8, [a, b] => .flags (logicalPState ((a.as32.truncate 8) &&& (b.as32.truncate 8)))
  | .andFlags16, [a, b] => .flags (logicalPState ((a.as32.truncate 16) &&& (b.as32.truncate 16)))
  | .urem32, [a, b] => .i32 (if b.as32 == 0#32 then 0#32 else a.as32 % b.as32)
  | .urem64, [a, b] => .i64 (if b.as64 == 0#64 then 0#64 else a.as64 % b.as64)
  | .srem32, [a, b] => .i32 (if b.as32 == 0#32 then 0#32 else BitVec.srem a.as32 b.as32)
  | .srem64, [a, b] => .i64 (if b.as64 == 0#64 then 0#64 else BitVec.srem a.as64 b.as64)
  | .rol32, [a, b] => .i32 (BitVec.rotateLeft a.as32 (b.as32.toNat % 32))
  | .rol64, [a, b] => .i64 (BitVec.rotateLeft a.as64 (b.as64.toNat % 64))
  | .ctz32, [a] => .i32 (evalCtz32 a.as32)
  | .ctz64, [a] => .i64 (evalCtz64 a.as64)
  | .popcnt32, [a] => .i32 (evalPopcnt32 a.as32)
  | .popcnt64, [a] => .i64 (evalPopcnt64 a.as64)
  | .parity8, [a] => .i32 (evalParity8 (a.as32.truncate 8))
  | .ssePcmpeqb, [a, b] => .v128 (evalSsePcmpeqb a.as128 b.as128)
  | .ssePmovmskb, [a] => .i32 (evalSsePmovmskb a.as128)
  | .ssePshufd imm, [a] => .v128 (evalSsePshufd a.as128 imm)
  | .sseBitwise128 op, [a, b] => .v128 (evalSseBitwise128 op a.as128 b.as128)
  | _, _ => .i64 0#64

/-- Evaluate a `Cond` against `env`. -/
@[expose, reducible] def evalCond (env : List Val) : Cond → Bool
  | .flags c fIdx => AsmCore.ConditionHolds c (envGet env fIdx).asFlags
  | .eqZero64 vIdx => (envGet env vIdx).as64 == 0#64
  | .neZero64 vIdx => (envGet env vIdx).as64 != 0#64
  | .eqZero32 vIdx => (envGet env vIdx).as32 == 0#32
  | .neZero32 vIdx => (envGet env vIdx).as32 != 0#32
  | .bitZero64 vIdx bit => !(envGet env vIdx).as64.getLsbD bit
  | .bitOne64 vIdx bit => (envGet env vIdx).as64.getLsbD bit
  | .bitZero32 vIdx bit => !(envGet env vIdx).as32.getLsbD bit
  | .bitOne32 vIdx bit => (envGet env vIdx).as32.getLsbD bit

/-- Decode a little-endian byte list into a `LowIR` `Val` for width `w`, sign `signed`, and target width `out64`. -/
@[expose, reducible] def decodeLoadVal (w : MemWidth) (signed : Bool) (out64 : Bool)
    (bs : List (BitVec 8)) : Val :=
  match w, signed, out64 with
  | .B8,  false, false => .i32 ((bs.headD 0#8).zeroExtend 32)
  | .B8,  false, true  => .i64 ((bs.headD 0#8).zeroExtend 64)
  | .B8,  true,  false => .i32 ((bs.headD 0#8).signExtend 32)
  | .B8,  true,  true  => .i64 ((bs.headD 0#8).signExtend 64)
  | .H16, false, false => .i32 ((AsmCore.word16OfBytesLE bs 0).zeroExtend 32)
  | .H16, false, true  => .i64 ((AsmCore.word16OfBytesLE bs 0).zeroExtend 64)
  | .H16, true,  false => .i32 ((AsmCore.word16OfBytesLE bs 0).signExtend 32)
  | .H16, true,  true  => .i64 ((AsmCore.word16OfBytesLE bs 0).signExtend 64)
  | .W32, false, false => .i32 (AsmCore.word32OfBytesLE bs 0)
  | .W32, false, true  => .i64 ((AsmCore.word32OfBytesLE bs 0).zeroExtend 64)
  | .W32, true,  false => .i32 (AsmCore.word32OfBytesLE bs 0)
  | .W32, true,  true  => .i64 ((AsmCore.word32OfBytesLE bs 0).signExtend 64)
  | .X64, _,     false => .i32 ((AsmCore.word64OfBytesLE bs 0).truncate 32)
  | .X64, _,     true  => .i64 (AsmCore.word64OfBytesLE bs 0)

/-- Encode a `LowIR` `Val` to little-endian bytes for store width `w`. -/
@[expose, reducible] def encodeStoreVal (w : MemWidth) (v : Val) : List (BitVec 8) :=
  match w with
  | .B8  => [v.as32.truncate 8]
  | .H16 => leBytes16 (v.as32.truncate 16)
  | .W32 => leBytes32 v.as32
  | .X64 => leBytes64 v.as64

/-- Decode an unsigned `w`-width value from little-endian bytes `bs` as a zero-extended `BitVec 64`. -/
@[expose, reducible] def decodeUnsigned64 (w : MemWidth) (bs : List (BitVec 8)) : BitVec 64 :=
  (decodeLoadVal w false true bs).as64

/-- Compute updated little-endian bytes for `Op.atomicRmw`. -/
@[expose, reducible] def encodeAtomicRmwBytes (op : AtomicRmwOp) (w : MemWidth)
    (oldBs : List (BitVec 8)) (arg : Val) : List (BitVec 8) :=
  let old64 := decodeUnsigned64 w oldBs
  let newVal := AsmCore.evalAtomicOp op w old64 arg.as64
  encodeStoreVal w (.i64 newVal)

/-- Expected comparison value in `Op.cas`, truncated and zero-extended to `w`. -/
@[expose, reducible] def casExpectedVal (w : MemWidth) (cmp : Val) : BitVec 64 :=
  match w with
  | .B8  => (cmp.as32.truncate 8).zeroExtend 64
  | .H16 => (cmp.as32.truncate 16).zeroExtend 64
  | .W32 => cmp.as32.zeroExtend 64
  | .X64 => cmp.as64

/-- Compute updated little-endian bytes for `Op.cas`. -/
@[expose, reducible] def encodeCasBytes (w : MemWidth) (oldBs : List (BitVec 8))
    (cmp newVal : Val) : List (BitVec 8) :=
  if decodeUnsigned64 w oldBs == casExpectedVal w cmp then encodeStoreVal w newVal else oldBs

/-- Decode `n` consecutive 64-bit (`q = false`, zero-extended) or 128-bit (`q = true`) vector
    values starting at byte offset `off` in `bs`. -/
@[expose] def decodeVecNAux (q : Bool) (bs : List (BitVec 8)) : Nat → Nat → List Val
  | 0, _ => []
  | k + 1, off =>
      let v : Val :=
        if q then .v128 (AsmCore.word128OfBytesLE bs off)
        else .v128 ((AsmCore.word64OfBytesLE bs off).zeroExtend 128)
      v :: decodeVecNAux q bs k (off + (if q then 16 else 8))

/-- Decode `n` consecutive vector chunks (`0..n-1`) from a contiguous little-endian byte slice `bs`. -/
@[expose] def decodeVecN (q : Bool) (n : Nat) (bs : List (BitVec 8)) : List Val :=
  decodeVecNAux q bs n 0

/-- Encode a list of `.v128` values into contiguous 8-byte (`q = false`) or 16-byte (`q = true`)
    little-endian byte chunks for `Op.storeVecN`. -/
@[expose] def encodeVecN (q : Bool) : List Val → List (BitVec 8)
  | [] => []
  | v :: rest =>
      (if q then leBytes128 v.as128 else leBytes64 (v.as128.truncate 64)) ++ encodeVecN q rest

theorem length_decodeVecNAux (q : Bool) (bs : List (BitVec 8)) :
    ∀ n off, (decodeVecNAux q bs n off).length = n
  | 0, _ => rfl
  | k + 1, off => by simp [decodeVecNAux, length_decodeVecNAux q bs k]

theorem length_decodeVecN (q : Bool) (n : Nat) (bs : List (BitVec 8)) :
    (decodeVecN q n bs).length = n :=
  length_decodeVecNAux q bs n 0

theorem length_encodeVecN (q : Bool) :
    ∀ vals : List Val, (encodeVecN q vals).length = vals.length * (if q then 16 else 8)
  | [] => by simp [encodeVecN]
  | v :: rest => by
      cases q <;> simp [encodeVecN, leBytes64, leBytes128, length_encodeVecN, Nat.add_mul] <;> omega

end VDec.IR
