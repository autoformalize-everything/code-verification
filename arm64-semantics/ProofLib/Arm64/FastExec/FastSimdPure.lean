/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64
public import AsmCore

/-!
# Kernel-Reducible Pure SIMD / AES / CRC32 / RBIT Instruction Evaluators (`ProofLib.Arm64.FastExec.FastSimdPure`)

- **Layer / Role**: AArch64 fast-execution pure helper layer (`ProofLibFastExecArm64`, `Role::Proof`).
- **Purpose & Key Exports**:
  In Lean 4 `module` mode, `Std.Legacy.Range.forIn'` is not `@[expose]` in `Init`, so kernel
  reduction (`rfl_kernel`) gets stuck on any `Arm64.execInstPure` branch that transitively uses
  `for i in [a:b] do` loops (`AsmCore.mapSimdLanes`, `AsmCore.zipSimdLanes`, `AsmCore.reverseBits`,
  `Arm64.evalAesOp`, `Arm64.poly32Mod2`, and the inline range loops in `Arm64.execInstPure`).
  This module provides closure-free, `@[expose]` `List.range'.foldl` / unrolled replacements and
  exact equality theorems against the TCB definitions without touching `AsmCore/` or `Arm64/`:
  1. **Range-loop primitives**: `fastRangeLoop`, `fastMapSimdLanes`, `fastZipSimdLanes`,
     `fastReverseBits` and `fastRangeLoop_eq_forIn`, `fastMapSimdLanes_eq`, `fastZipSimdLanes_eq`,
     `fastReverseBits_eq`.
  2. **Extended `AsmCore` SIMD evaluators**: `fastEvalSimdImmShiftNonZeroExt`,
     `fastEvalSimdThreeSameExt`, `fastEvalSimdTwoRegMiscExt` and exact `*_eq` theorems.
  3. **AES & CRC32 evaluators**: depth-8 `Nat.blt` S-Box / Inverse S-Box decision trees
     (`fastAesSBoxByte`, `fastAesInvSBoxByte`), closed-form GF(2^8) multiplication, `fastEvalAesOp`,
     `fastPoly32Mod2`, `fastEvalCrc32` and exact `*_eq` theorems.
  4. **AdvSIMD scalar & instruction-level evaluators**: `fastEvalSimdScalar` and all 12
     `Arm64.Instr` constructors whose `Arm64.execInstPure` branch reaches `Std.Legacy.Range.forIn'`
     (`dataProc1`, `crc32`, `aes`, `simdImmShift`, `simdInsDup`, `simdThreeSame`, `simdTwoRegMisc`,
     `simdAcrossLanes`, `simdPermute`, `simdTbl`, `simdLd1r`, `simdScalar`), assembled into
     `fastExecInstPure` with `fastExecInstPure_eq`.
-/

set_option autoImplicit false

public section

namespace ProofLib.Arm64.FastExec

/-! ## 1. Range-Loop Primitives & `AsmCore` Pure Replacements -/

/-- Closure-free, `module`-reducible replacement for `Id.run (for i in [start:stop] do ...)`. -/
@[expose] def fastRangeLoop {β : Type} (start stop : Nat) (init : β) (step : Nat → β → β) : β :=
  (List.range' start (stop - start) 1).foldl (fun acc i => step i acc) init

private theorem forIn_list_yield {α β : Type} (step : α → β → β) :
    ∀ (xs : List α) (init : β),
      (forIn (m := Id) xs init (fun i acc => pure (ForInStep.yield (step i acc)))).run =
        xs.foldl (fun acc i => step i acc) init
  | [], init => by simp only [List.forIn_nil, pure, Id.run, List.foldl_nil]
  | x :: xs, init => by
    simp only [List.forIn_cons, bind, pure, List.foldl_cons]
    exact forIn_list_yield step xs (step x init)

private theorem forIn_list_yield_id {α β : Type} (step : α → β → β) :
    ∀ (xs : List α) (init : β),
      forIn (m := Id) xs init (fun i acc => ForInStep.yield (step i acc)) =
        xs.foldl (fun acc i => step i acc) init
  | [], init => by simp only [List.forIn_nil, pure, List.foldl_nil]
  | x :: xs, init => by
    simp only [List.forIn_cons, bind, List.foldl_cons]
    exact forIn_list_yield_id step xs (step x init)

theorem fastRangeLoop_eq_forIn {β : Type} (start stop : Nat) (init : β)
    (step : Nat → β → β) :
    fastRangeLoop start stop init step =
      (forIn (m := Id) ([start:stop] : Std.Legacy.Range) init
        (fun i acc => pure (ForInStep.yield (step i acc)))).run := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simp only [Std.Legacy.Range.size, Nat.add_sub_cancel, Nat.div_one]
  exact (forIn_list_yield step (List.range' start (stop - start) 1) init).symm

private theorem pure_yield_ite {β : Type} (c : Bool) (t e : β) :
    (pure (ForInStep.yield (if c then t else e)) : Id (ForInStep β)) =
      if c then pure (ForInStep.yield t) else pure (ForInStep.yield e) := by
  cases c <;> rfl

/-- Kernel-reducible replacement for `AsmCore.mapSimdLanes` / `Arm64.mapSimdLanes`. -/
@[expose] def fastMapSimdLanes (q : Bool) (esize : Nat) (v : BitVec 128)
    (f : BitVec 128 → BitVec 128) : BitVec 128 :=
  let totalBits := if q then 128 else 64
  let numLanes := totalBits / esize
  let mask : BitVec 128 := (1#128 <<< esize) - 1#128
  fastRangeLoop 0 numLanes 0#128 fun i acc =>
    let lane := (v >>> (i * esize)) &&& mask
    let outLane := (f lane) &&& mask
    acc ||| (outLane <<< (i * esize))

theorem fastMapSimdLanes_eq (q : Bool) (esize : Nat) (v : BitVec 128)
    (f : BitVec 128 → BitVec 128) :
    fastMapSimdLanes q esize v f = Arm64.mapSimdLanes q esize v f := by
  unfold fastMapSimdLanes Arm64.mapSimdLanes
  exact fastRangeLoop_eq_forIn 0 _ 0#128 _

/-- Kernel-reducible replacement for `AsmCore.zipSimdLanes` / `Arm64.zipSimdLanes`. -/
@[expose] def fastZipSimdLanes (q : Bool) (esize : Nat) (vn vm : BitVec 128)
    (f : BitVec 128 → BitVec 128 → BitVec 128) : BitVec 128 :=
  let totalBits := if q then 128 else 64
  let numLanes := totalBits / esize
  let mask : BitVec 128 := (1#128 <<< esize) - 1#128
  fastRangeLoop 0 numLanes 0#128 fun i acc =>
    let a := (vn >>> (i * esize)) &&& mask
    let b := (vm >>> (i * esize)) &&& mask
    let outLane := (f a b) &&& mask
    acc ||| (outLane <<< (i * esize))

theorem fastZipSimdLanes_eq (q : Bool) (esize : Nat) (vn vm : BitVec 128)
    (f : BitVec 128 → BitVec 128 → BitVec 128) :
    fastZipSimdLanes q esize vn vm f = Arm64.zipSimdLanes q esize vn vm f := by
  unfold fastZipSimdLanes Arm64.zipSimdLanes
  exact fastRangeLoop_eq_forIn 0 _ 0#128 _

/-- Kernel-reducible replacement for `AsmCore.reverseBits` / `Arm64.reverseBits`. -/
@[expose] def fastReverseBits {n : Nat} (bv : BitVec n) : BitVec n :=
  fastRangeLoop 0 n 0 fun i acc =>
    if bv.getLsbD i then acc ||| (BitVec.ofNat n 1 <<< (n - 1 - i)) else acc

theorem fastReverseBits_eq {n : Nat} (bv : BitVec n) :
    fastReverseBits bv = Arm64.reverseBits bv := by
  unfold fastReverseBits Arm64.reverseBits
  rw [fastRangeLoop_eq_forIn]
  dsimp only [bind, pure, Id.run]
  congr 1
  funext i acc
  cases bv.getLsbD i <;> rfl

/-! ## 2. Extended `AsmCore` SIMD Evaluators -/

/-- Kernel-reducible replacement for `AsmCore.evalSimdImmShiftNonZeroExt`. -/
@[expose] def fastEvalSimdImmShiftNonZeroExt (q op : Bool) (immh : BitVec 4) (immb : BitVec 3)
    (opc : BitVec 5) (vd vn : BitVec 128) : Except String (BitVec 128) :=
  let immhb := (immh ++ immb).toNat
  let esize := if immhb >= 64 then 64 else if immhb >= 32 then 32 else if immhb >= 16 then 16 else 8
  let shiftLeftAmt := immhb - esize
  let shiftRightAmt := 2 * esize - immhb
  if (opc == 0b00000#5 || opc == 0b00010#5 || opc == 0b00100#5 || opc == 0b00110#5) &&
      !(immh.getLsbD 3 && !q) then
    let round := opc == 0b00100#5 || opc == 0b00110#5
    let accum := opc == 0b00010#5 || opc == 0b00110#5
    let res := fastZipSimdLanes q esize vn vd (fun lane acc =>
      let val := if op then Arm64.simdLaneUInt esize lane else Arm64.simdLaneSInt esize lane
      let sh := Arm64.intToSimdLane esize (Arm64.aslRShr val shiftRightAmt round)
      if accum then acc + sh else sh)
    .ok res
  else if op && opc == 0b01100#5 && !(immh.getLsbD 3 && !q) then
    let res := fastMapSimdLanes q esize vn (fun lane =>
      Arm64.aslUnsignedSat esize ((Arm64.simdLaneSInt esize lane) * Int.ofNat (1 <<< shiftLeftAmt)))
    .ok res
  else if opc == 0b01110#5 && !(immh.getLsbD 3 && !q) then
    let res := fastMapSimdLanes q esize vn (fun lane =>
      let val := if op then Arm64.simdLaneUInt esize lane else Arm64.simdLaneSInt esize lane
      Arm64.aslSat esize (val * Int.ofNat (1 <<< shiftLeftAmt)) op)
    .ok res
  else if (opc == 0b10000#5 || opc == 0b10001#5) && !immh.getLsbD 3 then
    let round := opc.getLsbD 0
    let res := Arm64.narrowSimdLanes q esize vd vn (fun wide =>
      if !op then
        Arm64.intToSimdLane esize (Arm64.aslRShr (Arm64.simdLaneUInt (2 * esize) wide) shiftRightAmt round)
      else
        Arm64.aslUnsignedSat esize (Arm64.aslRShr (Arm64.simdLaneSInt (2 * esize) wide) shiftRightAmt round))
    .ok res
  else if (opc == 0b10010#5 || opc == 0b10011#5) && !immh.getLsbD 3 then
    let round := opc.getLsbD 0
    let res := Arm64.narrowSimdLanes q esize vd vn (fun wide =>
      let val := if op then Arm64.simdLaneUInt (2 * esize) wide else Arm64.simdLaneSInt (2 * esize) wide
      Arm64.aslSat esize (Arm64.aslRShr val shiftRightAmt round) op)
    .ok res
  else if !op && opc == 0b10100#5 && !immh.getLsbD 3 then
    let half : BitVec 128 := if q then vn >>> 64 else (vn.truncate 64).zeroExtend 128
    let dstEsize := 2 * esize
    let numLanes := 64 / esize
    let res : BitVec 128 :=
      (List.range numLanes).foldl (fun acc e =>
        let lane := Arm64.getSimdLane half esize e
        let sVal := (Arm64.simdLaneSInt esize lane) * Int.ofNat (1 <<< shiftLeftAmt)
        let wide := Arm64.intToSimdLane dstEsize sVal
        acc ||| (wide <<< (e * dstEsize))) 0#128
    .ok res
  else if (opc == 0b11100#5 || opc == 0b11111#5) && (immh.extractLsb' 2 2 != 0#2) &&
      !(immh.getLsbD 3 && !q) then
    let mnem :=
      if opc == 0b11100#5 then (if op then "UCVTF" else "SCVTF")
      else (if op then "FCVTZU" else "FCVTZS")
    .error s!"unsupported AdvSIMD: simdImmShift vector-FP fixed-point {mnem} (q={if q then 1 else 0} u={if op then 1 else 0} immh={immh.toNat} immb={immb.toNat} opcode={opc.toNat}) — vector FP not modeled in Arm64/Trusted/ISA"
  else
    .error s!"unsupported AdvSIMD: simdImmShift (q={if q then 1 else 0} u={if op then 1 else 0} immh={immh.toNat} immb={immb.toNat} opcode={opc.toNat}) — architecturally UNDEFINED"

theorem fastEvalSimdImmShiftNonZeroExt_eq (q op : Bool) (immh : BitVec 4) (immb : BitVec 3)
    (opc : BitVec 5) (vd vn : BitVec 128) :
    fastEvalSimdImmShiftNonZeroExt q op immh immb opc vd vn =
      Arm64.evalSimdImmShiftNonZeroExt q op immh immb opc vd vn := by
  unfold fastEvalSimdImmShiftNonZeroExt Arm64.evalSimdImmShiftNonZeroExt
  simp only [fastZipSimdLanes_eq, fastMapSimdLanes_eq]

/-- Kernel-reducible replacement for `AsmCore.evalSimdThreeSameExt`. -/
@[expose] def fastEvalSimdThreeSameExt (q u : Bool) (size : BitVec 2) (opcode : BitVec 5)
    (vd vn vm : BitVec 128) : Except String (BitVec 128) :=
  let esize := 8 <<< size.toNat
  let truncQ (x : BitVec 128) : BitVec 128 := if q then x else (x.truncate 64).zeroExtend 128
  if opcode == 0b00011#5 && u && (size == 0b10#2 || size == 0b11#2) then
    let mask := if size == 0b10#2 then vm else ~~~vm
    .ok (truncQ (vd ^^^ ((vd ^^^ vn) &&& mask)))
  else if (opcode == 0b00000#5 || opcode == 0b00010#5 || opcode == 0b00100#5) &&
      size != 0b11#2 then
    let round := opcode == 0b00010#5
    let isSub := opcode == 0b00100#5
    let res := fastZipSimdLanes q esize vn vm (fun a b =>
      let v1 := if u then Arm64.simdLaneUInt esize a else Arm64.simdLaneSInt esize a
      let v2 := if u then Arm64.simdLaneUInt esize b else Arm64.simdLaneSInt esize b
      let sum := if isSub then v1 - v2 else v1 + v2
      Arm64.intToSimdLane esize (Arm64.aslRShr sum 1 round))
    .ok res
  else if (opcode == 0b00001#5 || opcode == 0b00101#5) && !(size == 0b11#2 && !q) then
    let isSub := opcode == 0b00101#5
    let res := fastZipSimdLanes q esize vn vm (fun a b =>
      let v1 := if u then Arm64.simdLaneUInt esize a else Arm64.simdLaneSInt esize a
      let v2 := if u then Arm64.simdLaneUInt esize b else Arm64.simdLaneSInt esize b
      let sum := if isSub then v1 - v2 else v1 + v2
      Arm64.aslSat esize sum u)
    .ok res
  else if !(size == 0b11#2 && !q) &&
      (opcode == 0b01001#5 || opcode == 0b01010#5 || opcode == 0b01011#5) then
    let round := opcode == 0b01010#5 || opcode == 0b01011#5
    let sat := opcode == 0b01001#5 || opcode == 0b01011#5
    let maxSh : Int := Int.ofNat (esize + 1)
    let res := fastZipSimdLanes q esize vn vm (fun a b =>
      let rawShift : Int := (b.truncate 8).toInt
      let shift : Int :=
        if rawShift > maxSh then maxSh else if rawShift < -maxSh then -maxSh else rawShift
      let val : Int := if u then Arm64.simdLaneUInt esize a else Arm64.simdLaneSInt esize a
      let shifted : Int :=
        if shift >= 0 then val * Int.ofNat (1 <<< shift.toNat)
        else Arm64.aslRShr val (-shift).toNat round
      if sat then Arm64.aslSat esize shifted u else Arm64.intToSimdLane esize shifted)
    .ok res
  else if (opcode == 0b01100#5 || opcode == 0b01101#5) && size != 0b11#2 then
    let isMax := opcode == 0b01100#5
    let res := fastZipSimdLanes q esize vn vm (fun a b =>
      let v1 := if u then Arm64.simdLaneUInt esize a else Arm64.simdLaneSInt esize a
      let v2 := if u then Arm64.simdLaneUInt esize b else Arm64.simdLaneSInt esize b
      Arm64.intToSimdLane esize (if isMax then max v1 v2 else min v1 v2))
    .ok res
  else if (opcode == 0b01110#5 || opcode == 0b01111#5) && size != 0b11#2 then
    let isAcc := opcode == 0b01111#5
    let diffVec := fastZipSimdLanes q esize vn vm (fun a b =>
      let v1 := if u then Arm64.simdLaneUInt esize a else Arm64.simdLaneSInt esize a
      let v2 := if u then Arm64.simdLaneUInt esize b else Arm64.simdLaneSInt esize b
      BitVec.ofNat 128 (v1 - v2).natAbs)
    let res := if isAcc then fastZipSimdLanes q esize vd diffVec (fun acc d => acc + d) else diffVec
    .ok res
  else if opcode == 0b10010#5 && size != 0b11#2 then
    let prodVec := fastZipSimdLanes q esize vn vm (fun a b => a * b)
    let res := fastZipSimdLanes q esize vd prodVec (fun acc p => if u then acc - p else acc + p)
    .ok res
  else if opcode == 0b10011#5 && !u && size != 0b11#2 then
    .ok (fastZipSimdLanes q esize vn vm (fun a b => a * b))
  else if opcode == 0b10011#5 && u && size == 0b00#2 then
    .ok (fastZipSimdLanes q 8 vn vm (fun a b => Arm64.polyMul 8 (a.truncate 64) (b.truncate 64)))
  else if (opcode == 0b10100#5 || opcode == 0b10101#5) && size != 0b11#2 then
    let isMax := opcode == 0b10100#5
    let elems := (if q then 128 else 64) / esize
    let half := elems / 2
    let res : BitVec 128 :=
      (List.range elems).foldl (fun acc i =>
        let src := if i < half then vn else vm
        let j := if i < half then i else i - half
        let a := Arm64.getSimdLane src esize (2 * j)
        let b := Arm64.getSimdLane src esize (2 * j + 1)
        let v1 := if u then Arm64.simdLaneUInt esize a else Arm64.simdLaneSInt esize a
        let v2 := if u then Arm64.simdLaneUInt esize b else Arm64.simdLaneSInt esize b
        let lane := Arm64.intToSimdLane esize (if isMax then max v1 v2 else min v1 v2)
        acc ||| (lane <<< (i * esize))) 0#128
    .ok res
  else if opcode == 0b10110#5 && (size == 0b01#2 || size == 0b10#2) then
    let res := fastZipSimdLanes q esize vn vm (fun a b =>
      let v1 := Arm64.simdLaneSInt esize a
      let v2 := Arm64.simdLaneSInt esize b
      Arm64.aslSignedSat esize (Arm64.aslRShr (2 * v1 * v2) esize u))
    .ok res
  else
    match Arm64.simdThreeSameFpMnemonic u size opcode with
    | some mnem =>
      .error s!"unsupported AdvSIMD: simdThreeSame vector-FP {mnem} (q={if q then 1 else 0} u={if u then 1 else 0} size={size.toNat} opcode={opcode.toNat}) — vector FP not modeled in Arm64/Trusted/ISA"
    | none =>
      .error s!"unsupported AdvSIMD: simdThreeSame (q={if q then 1 else 0} u={if u then 1 else 0} size={size.toNat} opcode={opcode.toNat}) — architecturally UNDEFINED"

theorem fastEvalSimdThreeSameExt_eq (q u : Bool) (size : BitVec 2) (opcode : BitVec 5)
    (vd vn vm : BitVec 128) :
    fastEvalSimdThreeSameExt q u size opcode vd vn vm =
      Arm64.evalSimdThreeSameExt q u size opcode vd vn vm := by
  unfold fastEvalSimdThreeSameExt Arm64.evalSimdThreeSameExt
  simp only [fastZipSimdLanes_eq]
  rfl

/-- Kernel-reducible replacement for `AsmCore.evalSimdTwoRegMiscExt`. -/
@[expose] def fastEvalSimdTwoRegMiscExt (q u : Bool) (size : BitVec 2) (opcode : BitVec 5)
    (vd vn : BitVec 128) : Except String (BitVec 128) :=
  let esize := 8 <<< size.toNat
  if !u && opcode == 0b00001#5 && size == 0b00#2 then
    let lo := Arm64.rev16_64 (vn.truncate 64)
    let hi := if q then Arm64.rev16_64 (vn.extractLsb' 64 64) else 0#64
    .ok (hi ++ lo)
  else if (opcode == 0b00010#5 || opcode == 0b00110#5) && size != 0b11#2 then
    let isAcc := opcode == 0b00110#5
    let dstEsize := 2 * esize
    let numPairs := (if q then 128 else 64) / dstEsize
    let dstMask : BitVec 128 := (1#128 <<< dstEsize) - 1#128
    let res : BitVec 128 :=
      (List.range numPairs).foldl (fun acc e =>
        let p0 := Arm64.getSimdLane vn esize (2 * e)
        let p1 := Arm64.getSimdLane vn esize (2 * e + 1)
        let v0 := if u then Arm64.simdLaneUInt esize p0 else Arm64.simdLaneSInt esize p0
        let v1 := if u then Arm64.simdLaneUInt esize p1 else Arm64.simdLaneSInt esize p1
        let sum := Arm64.intToSimdLane dstEsize (v0 + v1)
        let outLane := if isAcc then (Arm64.getSimdLane vd dstEsize e + sum) &&& dstMask else sum
        acc ||| (outLane <<< (e * dstEsize))) 0#128
    .ok res
  else if opcode == 0b00011#5 && !(size == 0b11#2 && !q) then
    let res := fastZipSimdLanes q esize vn vd (fun a d =>
      if !u then
        Arm64.aslSignedSat esize (Arm64.simdLaneUInt esize a + Arm64.simdLaneSInt esize d)
      else
        Arm64.aslUnsignedSat esize (Arm64.simdLaneSInt esize a + Arm64.simdLaneUInt esize d))
    .ok res
  else if opcode == 0b00100#5 && size != 0b11#2 then
    let res := fastMapSimdLanes q esize vn (fun lane =>
      BitVec.ofNat 128 (if u then Arm64.simdClz esize lane else Arm64.simdCls esize lane))
    .ok res
  else if u && opcode == 0b00101#5 && size == 0b01#2 then
    let res := fastMapSimdLanes q 8 vn (fun a => (fastReverseBits (a.truncate 8)).zeroExtend 128)
    .ok res
  else if opcode == 0b00111#5 && !(size == 0b11#2 && !q) then
    let res := fastMapSimdLanes q esize vn (fun a =>
      let v := Arm64.simdLaneSInt esize a
      Arm64.aslSignedSat esize (if u then -v else Int.ofNat v.natAbs))
    .ok res
  else if opcode == 0b01011#5 && !(size == 0b11#2 && !q) then
    let res := fastMapSimdLanes q esize vn (fun a =>
      let v := Arm64.simdLaneSInt esize a
      Arm64.intToSimdLane esize (if u then -v else Int.ofNat v.natAbs))
    .ok res
  else if opcode == 0b01111#5 && size.getLsbD 1 && !(size == 0b11#2 && !q) then
    let signBit : BitVec 128 := 1#128 <<< (esize - 1)
    let res := fastMapSimdLanes q esize vn (fun a =>
      if u then a ^^^ signBit else a &&& (signBit - 1#128))
    .ok res
  else if opcode == 0b10010#5 && size != 0b11#2 then
    let res := Arm64.narrowSimdLanes q esize vd vn (fun wide =>
      if !u then wide
      else Arm64.aslUnsignedSat esize (Arm64.simdLaneSInt (2 * esize) wide))
    .ok res
  else if u && opcode == 0b10011#5 && size != 0b11#2 then
    let half : BitVec 128 := if q then vn >>> 64 else (vn.truncate 64).zeroExtend 128
    let dstEsize := 2 * esize
    let numLanes := 64 / esize
    let dstMask : BitVec 128 := (1#128 <<< dstEsize) - 1#128
    let res : BitVec 128 :=
      (List.range numLanes).foldl (fun acc e =>
        let lane := Arm64.getSimdLane half esize e
        let wide := (lane <<< esize) &&& dstMask
        acc ||| (wide <<< (e * dstEsize))) 0#128
    .ok res
  else if opcode == 0b10100#5 && size != 0b11#2 then
    let res := Arm64.narrowSimdLanes q esize vd vn (fun wide =>
      if !u then Arm64.aslSignedSat esize (Arm64.simdLaneSInt (2 * esize) wide)
      else Arm64.aslUnsignedSat esize (Arm64.simdLaneUInt (2 * esize) wide))
    .ok res
  else if opcode == 0b11100#5 && size == 0b10#2 then
    let res := fastMapSimdLanes q 32 vn (fun x =>
      if !u then
        if !x.getLsbD 31 then 0xffffffff#128
        else
          let scaled := (x.extractLsb' 23 9).toNat * 2 + 1
          let b := (1 <<< 19) / scaled
          let r := (b + 1) / 2
          (BitVec.ofNat 128 r) <<< 23
      else
        if (x.extractLsb' 30 2) == 0#2 then 0xffffffff#128
        else
          let a :=
            if x.getLsbD 31 then (((x.extractLsb' 24 8).toNat) * 2 + 1) * 2
            else ((x.extractLsb' 23 8).toNat) * 2 + 1
          let b := (List.range 512).foldl (fun best k =>
            let cand := 512 + k
            if a * cand * cand < (1 <<< 28) then cand else best) 512
          let r := (b + 1) / 2
          (BitVec.ofNat 128 r) <<< 23)
    .ok res
  else
    match Arm64.simdTwoRegMiscFpMnemonic u size opcode with
    | some mnem =>
      .error s!"unsupported AdvSIMD: simdTwoRegMisc vector-FP {mnem} (q={if q then 1 else 0} u={if u then 1 else 0} size={size.toNat} opcode={opcode.toNat}) — vector FP not modeled in Arm64/Trusted/ISA"
    | none =>
      .error s!"unsupported AdvSIMD: simdTwoRegMisc (q={if q then 1 else 0} u={if u then 1 else 0} size={size.toNat} opcode={opcode.toNat}) — architecturally UNDEFINED"

theorem fastEvalSimdTwoRegMiscExt_eq (q u : Bool) (size : BitVec 2) (opcode : BitVec 5)
    (vd vn : BitVec 128) :
    fastEvalSimdTwoRegMiscExt q u size opcode vd vn =
      Arm64.evalSimdTwoRegMiscExt q u size opcode vd vn := by
  unfold fastEvalSimdTwoRegMiscExt Arm64.evalSimdTwoRegMiscExt
  simp only [fastZipSimdLanes_eq, fastMapSimdLanes_eq, fastReverseBits_eq]
  rfl

/-! ## 3. Kernel-Reducible AES Round Evaluator -/

/-- Depth-8 `Nat.blt` binary decision tree for the FIPS-197 AES Forward S-Box. -/
@[expose] def fastAesSBoxByte (n : Nat) : Nat :=
  if Nat.blt n 128 then
    if Nat.blt n 64 then
      if Nat.blt n 32 then
        if Nat.blt n 16 then
          if Nat.blt n 8 then
            if Nat.blt n 4 then
              (if Nat.blt n 2 then (if Nat.blt n 1 then 0x63 else 0x7c) else (if Nat.blt n 3 then 0x77 else 0x7b))
            else
              (if Nat.blt n 6 then (if Nat.blt n 5 then 0xf2 else 0x6b) else (if Nat.blt n 7 then 0x6f else 0xc5))
          else
            if Nat.blt n 12 then
              (if Nat.blt n 10 then (if Nat.blt n 9 then 0x30 else 0x01) else (if Nat.blt n 11 then 0x67 else 0x2b))
            else
              (if Nat.blt n 14 then (if Nat.blt n 13 then 0xfe else 0xd7) else (if Nat.blt n 15 then 0xab else 0x76))
        else
          if Nat.blt n 24 then
            if Nat.blt n 20 then
              (if Nat.blt n 18 then (if Nat.blt n 17 then 0xca else 0x82) else (if Nat.blt n 19 then 0xc9 else 0x7d))
            else
              (if Nat.blt n 22 then (if Nat.blt n 21 then 0xfa else 0x59) else (if Nat.blt n 23 then 0x47 else 0xf0))
          else
            if Nat.blt n 28 then
              (if Nat.blt n 26 then (if Nat.blt n 25 then 0xad else 0xd4) else (if Nat.blt n 27 then 0xa2 else 0xaf))
            else
              (if Nat.blt n 30 then (if Nat.blt n 29 then 0x9c else 0xa4) else (if Nat.blt n 31 then 0x72 else 0xc0))
      else
        if Nat.blt n 48 then
          if Nat.blt n 40 then
            if Nat.blt n 36 then
              (if Nat.blt n 34 then (if Nat.blt n 33 then 0xb7 else 0xfd) else (if Nat.blt n 35 then 0x93 else 0x26))
            else
              (if Nat.blt n 38 then (if Nat.blt n 37 then 0x36 else 0x3f) else (if Nat.blt n 39 then 0xf7 else 0xcc))
          else
            if Nat.blt n 44 then
              (if Nat.blt n 42 then (if Nat.blt n 41 then 0x34 else 0xa5) else (if Nat.blt n 43 then 0xe5 else 0xf1))
            else
              (if Nat.blt n 46 then (if Nat.blt n 45 then 0x71 else 0xd8) else (if Nat.blt n 47 then 0x31 else 0x15))
        else
          if Nat.blt n 56 then
            if Nat.blt n 52 then
              (if Nat.blt n 50 then (if Nat.blt n 49 then 0x04 else 0xc7) else (if Nat.blt n 51 then 0x23 else 0xc3))
            else
              (if Nat.blt n 54 then (if Nat.blt n 53 then 0x18 else 0x96) else (if Nat.blt n 55 then 0x05 else 0x9a))
          else
            if Nat.blt n 60 then
              (if Nat.blt n 58 then (if Nat.blt n 57 then 0x07 else 0x12) else (if Nat.blt n 59 then 0x80 else 0xe2))
            else
              (if Nat.blt n 62 then (if Nat.blt n 61 then 0xeb else 0x27) else (if Nat.blt n 63 then 0xb2 else 0x75))
    else
      if Nat.blt n 96 then
        if Nat.blt n 80 then
          if Nat.blt n 72 then
            if Nat.blt n 68 then
              (if Nat.blt n 66 then (if Nat.blt n 65 then 0x09 else 0x83) else (if Nat.blt n 67 then 0x2c else 0x1a))
            else
              (if Nat.blt n 70 then (if Nat.blt n 69 then 0x1b else 0x6e) else (if Nat.blt n 71 then 0x5a else 0xa0))
          else
            if Nat.blt n 76 then
              (if Nat.blt n 74 then (if Nat.blt n 73 then 0x52 else 0x3b) else (if Nat.blt n 75 then 0xd6 else 0xb3))
            else
              (if Nat.blt n 78 then (if Nat.blt n 77 then 0x29 else 0xe3) else (if Nat.blt n 79 then 0x2f else 0x84))
        else
          if Nat.blt n 88 then
            if Nat.blt n 84 then
              (if Nat.blt n 82 then (if Nat.blt n 81 then 0x53 else 0xd1) else (if Nat.blt n 83 then 0x00 else 0xed))
            else
              (if Nat.blt n 86 then (if Nat.blt n 85 then 0x20 else 0xfc) else (if Nat.blt n 87 then 0xb1 else 0x5b))
          else
            if Nat.blt n 92 then
              (if Nat.blt n 90 then (if Nat.blt n 89 then 0x6a else 0xcb) else (if Nat.blt n 91 then 0xbe else 0x39))
            else
              (if Nat.blt n 94 then (if Nat.blt n 93 then 0x4a else 0x4c) else (if Nat.blt n 95 then 0x58 else 0xcf))
      else
        if Nat.blt n 112 then
          if Nat.blt n 104 then
            if Nat.blt n 100 then
              (if Nat.blt n 98 then (if Nat.blt n 97 then 0xd0 else 0xef) else (if Nat.blt n 99 then 0xaa else 0xfb))
            else
              (if Nat.blt n 102 then (if Nat.blt n 101 then 0x43 else 0x4d) else (if Nat.blt n 103 then 0x33 else 0x85))
          else
            if Nat.blt n 108 then
              (if Nat.blt n 106 then (if Nat.blt n 105 then 0x45 else 0xf9) else (if Nat.blt n 107 then 0x02 else 0x7f))
            else
              (if Nat.blt n 110 then (if Nat.blt n 109 then 0x50 else 0x3c) else (if Nat.blt n 111 then 0x9f else 0xa8))
        else
          if Nat.blt n 120 then
            if Nat.blt n 116 then
              (if Nat.blt n 114 then (if Nat.blt n 113 then 0x51 else 0xa3) else (if Nat.blt n 115 then 0x40 else 0x8f))
            else
              (if Nat.blt n 118 then (if Nat.blt n 117 then 0x92 else 0x9d) else (if Nat.blt n 119 then 0x38 else 0xf5))
          else
            if Nat.blt n 124 then
              (if Nat.blt n 122 then (if Nat.blt n 121 then 0xbc else 0xb6) else (if Nat.blt n 123 then 0xda else 0x21))
            else
              (if Nat.blt n 126 then (if Nat.blt n 125 then 0x10 else 0xff) else (if Nat.blt n 127 then 0xf3 else 0xd2))
  else
    if Nat.blt n 192 then
      if Nat.blt n 160 then
        if Nat.blt n 144 then
          if Nat.blt n 136 then
            if Nat.blt n 132 then
              (if Nat.blt n 130 then (if Nat.blt n 129 then 0xcd else 0x0c) else (if Nat.blt n 131 then 0x13 else 0xec))
            else
              (if Nat.blt n 134 then (if Nat.blt n 133 then 0x5f else 0x97) else (if Nat.blt n 135 then 0x44 else 0x17))
          else
            if Nat.blt n 140 then
              (if Nat.blt n 138 then (if Nat.blt n 137 then 0xc4 else 0xa7) else (if Nat.blt n 139 then 0x7e else 0x3d))
            else
              (if Nat.blt n 142 then (if Nat.blt n 141 then 0x64 else 0x5d) else (if Nat.blt n 143 then 0x19 else 0x73))
        else
          if Nat.blt n 152 then
            if Nat.blt n 148 then
              (if Nat.blt n 146 then (if Nat.blt n 145 then 0x60 else 0x81) else (if Nat.blt n 147 then 0x4f else 0xdc))
            else
              (if Nat.blt n 150 then (if Nat.blt n 149 then 0x22 else 0x2a) else (if Nat.blt n 151 then 0x90 else 0x88))
          else
            if Nat.blt n 156 then
              (if Nat.blt n 154 then (if Nat.blt n 153 then 0x46 else 0xee) else (if Nat.blt n 155 then 0xb8 else 0x14))
            else
              (if Nat.blt n 158 then (if Nat.blt n 157 then 0xde else 0x5e) else (if Nat.blt n 159 then 0x0b else 0xdb))
      else
        if Nat.blt n 176 then
          if Nat.blt n 168 then
            if Nat.blt n 164 then
              (if Nat.blt n 162 then (if Nat.blt n 161 then 0xe0 else 0x32) else (if Nat.blt n 163 then 0x3a else 0x0a))
            else
              (if Nat.blt n 166 then (if Nat.blt n 165 then 0x49 else 0x06) else (if Nat.blt n 167 then 0x24 else 0x5c))
          else
            if Nat.blt n 172 then
              (if Nat.blt n 170 then (if Nat.blt n 169 then 0xc2 else 0xd3) else (if Nat.blt n 171 then 0xac else 0x62))
            else
              (if Nat.blt n 174 then (if Nat.blt n 173 then 0x91 else 0x95) else (if Nat.blt n 175 then 0xe4 else 0x79))
        else
          if Nat.blt n 184 then
            if Nat.blt n 180 then
              (if Nat.blt n 178 then (if Nat.blt n 177 then 0xe7 else 0xc8) else (if Nat.blt n 179 then 0x37 else 0x6d))
            else
              (if Nat.blt n 182 then (if Nat.blt n 181 then 0x8d else 0xd5) else (if Nat.blt n 183 then 0x4e else 0xa9))
          else
            if Nat.blt n 188 then
              (if Nat.blt n 186 then (if Nat.blt n 185 then 0x6c else 0x56) else (if Nat.blt n 187 then 0xf4 else 0xea))
            else
              (if Nat.blt n 190 then (if Nat.blt n 189 then 0x65 else 0x7a) else (if Nat.blt n 191 then 0xae else 0x08))
    else
      if Nat.blt n 224 then
        if Nat.blt n 208 then
          if Nat.blt n 200 then
            if Nat.blt n 196 then
              (if Nat.blt n 194 then (if Nat.blt n 193 then 0xba else 0x78) else (if Nat.blt n 195 then 0x25 else 0x2e))
            else
              (if Nat.blt n 198 then (if Nat.blt n 197 then 0x1c else 0xa6) else (if Nat.blt n 199 then 0xb4 else 0xc6))
          else
            if Nat.blt n 204 then
              (if Nat.blt n 202 then (if Nat.blt n 201 then 0xe8 else 0xdd) else (if Nat.blt n 203 then 0x74 else 0x1f))
            else
              (if Nat.blt n 206 then (if Nat.blt n 205 then 0x4b else 0xbd) else (if Nat.blt n 207 then 0x8b else 0x8a))
        else
          if Nat.blt n 216 then
            if Nat.blt n 212 then
              (if Nat.blt n 210 then (if Nat.blt n 209 then 0x70 else 0x3e) else (if Nat.blt n 211 then 0xb5 else 0x66))
            else
              (if Nat.blt n 214 then (if Nat.blt n 213 then 0x48 else 0x03) else (if Nat.blt n 215 then 0xf6 else 0x0e))
          else
            if Nat.blt n 220 then
              (if Nat.blt n 218 then (if Nat.blt n 217 then 0x61 else 0x35) else (if Nat.blt n 219 then 0x57 else 0xb9))
            else
              (if Nat.blt n 222 then (if Nat.blt n 221 then 0x86 else 0xc1) else (if Nat.blt n 223 then 0x1d else 0x9e))
      else
        if Nat.blt n 240 then
          if Nat.blt n 232 then
            if Nat.blt n 228 then
              (if Nat.blt n 226 then (if Nat.blt n 225 then 0xe1 else 0xf8) else (if Nat.blt n 227 then 0x98 else 0x11))
            else
              (if Nat.blt n 230 then (if Nat.blt n 229 then 0x69 else 0xd9) else (if Nat.blt n 231 then 0x8e else 0x94))
          else
            if Nat.blt n 236 then
              (if Nat.blt n 234 then (if Nat.blt n 233 then 0x9b else 0x1e) else (if Nat.blt n 235 then 0x87 else 0xe9))
            else
              (if Nat.blt n 238 then (if Nat.blt n 237 then 0xce else 0x55) else (if Nat.blt n 239 then 0x28 else 0xdf))
        else
          if Nat.blt n 248 then
            if Nat.blt n 244 then
              (if Nat.blt n 242 then (if Nat.blt n 241 then 0x8c else 0xa1) else (if Nat.blt n 243 then 0x89 else 0x0d))
            else
              (if Nat.blt n 246 then (if Nat.blt n 245 then 0xbf else 0xe6) else (if Nat.blt n 247 then 0x42 else 0x68))
          else
            if Nat.blt n 252 then
              (if Nat.blt n 250 then (if Nat.blt n 249 then 0x41 else 0x99) else (if Nat.blt n 251 then 0x2d else 0x0f))
            else
              (if Nat.blt n 254 then (if Nat.blt n 253 then 0xb0 else 0x54) else (if Nat.blt n 255 then 0xbb else 0x16))

/-- Depth-8 `Nat.blt` binary decision tree for the FIPS-197 AES Inverse S-Box. -/
@[expose] def fastAesInvSBoxByte (n : Nat) : Nat :=
  if Nat.blt n 128 then
    if Nat.blt n 64 then
      if Nat.blt n 32 then
        if Nat.blt n 16 then
          if Nat.blt n 8 then
            if Nat.blt n 4 then
              (if Nat.blt n 2 then (if Nat.blt n 1 then 0x52 else 0x09) else (if Nat.blt n 3 then 0x6a else 0xd5))
            else
              (if Nat.blt n 6 then (if Nat.blt n 5 then 0x30 else 0x36) else (if Nat.blt n 7 then 0xa5 else 0x38))
          else
            if Nat.blt n 12 then
              (if Nat.blt n 10 then (if Nat.blt n 9 then 0xbf else 0x40) else (if Nat.blt n 11 then 0xa3 else 0x9e))
            else
              (if Nat.blt n 14 then (if Nat.blt n 13 then 0x81 else 0xf3) else (if Nat.blt n 15 then 0xd7 else 0xfb))
        else
          if Nat.blt n 24 then
            if Nat.blt n 20 then
              (if Nat.blt n 18 then (if Nat.blt n 17 then 0x7c else 0xe3) else (if Nat.blt n 19 then 0x39 else 0x82))
            else
              (if Nat.blt n 22 then (if Nat.blt n 21 then 0x9b else 0x2f) else (if Nat.blt n 23 then 0xff else 0x87))
          else
            if Nat.blt n 28 then
              (if Nat.blt n 26 then (if Nat.blt n 25 then 0x34 else 0x8e) else (if Nat.blt n 27 then 0x43 else 0x44))
            else
              (if Nat.blt n 30 then (if Nat.blt n 29 then 0xc4 else 0xde) else (if Nat.blt n 31 then 0xe9 else 0xcb))
      else
        if Nat.blt n 48 then
          if Nat.blt n 40 then
            if Nat.blt n 36 then
              (if Nat.blt n 34 then (if Nat.blt n 33 then 0x54 else 0x7b) else (if Nat.blt n 35 then 0x94 else 0x32))
            else
              (if Nat.blt n 38 then (if Nat.blt n 37 then 0xa6 else 0xc2) else (if Nat.blt n 39 then 0x23 else 0x3d))
          else
            if Nat.blt n 44 then
              (if Nat.blt n 42 then (if Nat.blt n 41 then 0xee else 0x4c) else (if Nat.blt n 43 then 0x95 else 0x0b))
            else
              (if Nat.blt n 46 then (if Nat.blt n 45 then 0x42 else 0xfa) else (if Nat.blt n 47 then 0xc3 else 0x4e))
        else
          if Nat.blt n 56 then
            if Nat.blt n 52 then
              (if Nat.blt n 50 then (if Nat.blt n 49 then 0x08 else 0x2e) else (if Nat.blt n 51 then 0xa1 else 0x66))
            else
              (if Nat.blt n 54 then (if Nat.blt n 53 then 0x28 else 0xd9) else (if Nat.blt n 55 then 0x24 else 0xb2))
          else
            if Nat.blt n 60 then
              (if Nat.blt n 58 then (if Nat.blt n 57 then 0x76 else 0x5b) else (if Nat.blt n 59 then 0xa2 else 0x49))
            else
              (if Nat.blt n 62 then (if Nat.blt n 61 then 0x6d else 0x8b) else (if Nat.blt n 63 then 0xd1 else 0x25))
    else
      if Nat.blt n 96 then
        if Nat.blt n 80 then
          if Nat.blt n 72 then
            if Nat.blt n 68 then
              (if Nat.blt n 66 then (if Nat.blt n 65 then 0x72 else 0xf8) else (if Nat.blt n 67 then 0xf6 else 0x64))
            else
              (if Nat.blt n 70 then (if Nat.blt n 69 then 0x86 else 0x68) else (if Nat.blt n 71 then 0x98 else 0x16))
          else
            if Nat.blt n 76 then
              (if Nat.blt n 74 then (if Nat.blt n 73 then 0xd4 else 0xa4) else (if Nat.blt n 75 then 0x5c else 0xcc))
            else
              (if Nat.blt n 78 then (if Nat.blt n 77 then 0x5d else 0x65) else (if Nat.blt n 79 then 0xb6 else 0x92))
        else
          if Nat.blt n 88 then
            if Nat.blt n 84 then
              (if Nat.blt n 82 then (if Nat.blt n 81 then 0x6c else 0x70) else (if Nat.blt n 83 then 0x48 else 0x50))
            else
              (if Nat.blt n 86 then (if Nat.blt n 85 then 0xfd else 0xed) else (if Nat.blt n 87 then 0xb9 else 0xda))
          else
            if Nat.blt n 92 then
              (if Nat.blt n 90 then (if Nat.blt n 89 then 0x5e else 0x15) else (if Nat.blt n 91 then 0x46 else 0x57))
            else
              (if Nat.blt n 94 then (if Nat.blt n 93 then 0xa7 else 0x8d) else (if Nat.blt n 95 then 0x9d else 0x84))
      else
        if Nat.blt n 112 then
          if Nat.blt n 104 then
            if Nat.blt n 100 then
              (if Nat.blt n 98 then (if Nat.blt n 97 then 0x90 else 0xd8) else (if Nat.blt n 99 then 0xab else 0x00))
            else
              (if Nat.blt n 102 then (if Nat.blt n 101 then 0x8c else 0xbc) else (if Nat.blt n 103 then 0xd3 else 0x0a))
          else
            if Nat.blt n 108 then
              (if Nat.blt n 106 then (if Nat.blt n 105 then 0xf7 else 0xe4) else (if Nat.blt n 107 then 0x58 else 0x05))
            else
              (if Nat.blt n 110 then (if Nat.blt n 109 then 0xb8 else 0xb3) else (if Nat.blt n 111 then 0x45 else 0x06))
        else
          if Nat.blt n 120 then
            if Nat.blt n 116 then
              (if Nat.blt n 114 then (if Nat.blt n 113 then 0xd0 else 0x2c) else (if Nat.blt n 115 then 0x1e else 0x8f))
            else
              (if Nat.blt n 118 then (if Nat.blt n 117 then 0xca else 0x3f) else (if Nat.blt n 119 then 0x0f else 0x02))
          else
            if Nat.blt n 124 then
              (if Nat.blt n 122 then (if Nat.blt n 121 then 0xc1 else 0xaf) else (if Nat.blt n 123 then 0xbd else 0x03))
            else
              (if Nat.blt n 126 then (if Nat.blt n 125 then 0x01 else 0x13) else (if Nat.blt n 127 then 0x8a else 0x6b))
  else
    if Nat.blt n 192 then
      if Nat.blt n 160 then
        if Nat.blt n 144 then
          if Nat.blt n 136 then
            if Nat.blt n 132 then
              (if Nat.blt n 130 then (if Nat.blt n 129 then 0x3a else 0x91) else (if Nat.blt n 131 then 0x11 else 0x41))
            else
              (if Nat.blt n 134 then (if Nat.blt n 133 then 0x4f else 0x67) else (if Nat.blt n 135 then 0xdc else 0xea))
          else
            if Nat.blt n 140 then
              (if Nat.blt n 138 then (if Nat.blt n 137 then 0x97 else 0xf2) else (if Nat.blt n 139 then 0xcf else 0xce))
            else
              (if Nat.blt n 142 then (if Nat.blt n 141 then 0xf0 else 0xb4) else (if Nat.blt n 143 then 0xe6 else 0x73))
        else
          if Nat.blt n 152 then
            if Nat.blt n 148 then
              (if Nat.blt n 146 then (if Nat.blt n 145 then 0x96 else 0xac) else (if Nat.blt n 147 then 0x74 else 0x22))
            else
              (if Nat.blt n 150 then (if Nat.blt n 149 then 0xe7 else 0xad) else (if Nat.blt n 151 then 0x35 else 0x85))
          else
            if Nat.blt n 156 then
              (if Nat.blt n 154 then (if Nat.blt n 153 then 0xe2 else 0xf9) else (if Nat.blt n 155 then 0x37 else 0xe8))
            else
              (if Nat.blt n 158 then (if Nat.blt n 157 then 0x1c else 0x75) else (if Nat.blt n 159 then 0xdf else 0x6e))
      else
        if Nat.blt n 176 then
          if Nat.blt n 168 then
            if Nat.blt n 164 then
              (if Nat.blt n 162 then (if Nat.blt n 161 then 0x47 else 0xf1) else (if Nat.blt n 163 then 0x1a else 0x71))
            else
              (if Nat.blt n 166 then (if Nat.blt n 165 then 0x1d else 0x29) else (if Nat.blt n 167 then 0xc5 else 0x89))
          else
            if Nat.blt n 172 then
              (if Nat.blt n 170 then (if Nat.blt n 169 then 0x6f else 0xb7) else (if Nat.blt n 171 then 0x62 else 0x0e))
            else
              (if Nat.blt n 174 then (if Nat.blt n 173 then 0xaa else 0x18) else (if Nat.blt n 175 then 0xbe else 0x1b))
        else
          if Nat.blt n 184 then
            if Nat.blt n 180 then
              (if Nat.blt n 178 then (if Nat.blt n 177 then 0xfc else 0x56) else (if Nat.blt n 179 then 0x3e else 0x4b))
            else
              (if Nat.blt n 182 then (if Nat.blt n 181 then 0xc6 else 0xd2) else (if Nat.blt n 183 then 0x79 else 0x20))
          else
            if Nat.blt n 188 then
              (if Nat.blt n 186 then (if Nat.blt n 185 then 0x9a else 0xdb) else (if Nat.blt n 187 then 0xc0 else 0xfe))
            else
              (if Nat.blt n 190 then (if Nat.blt n 189 then 0x78 else 0xcd) else (if Nat.blt n 191 then 0x5a else 0xf4))
    else
      if Nat.blt n 224 then
        if Nat.blt n 208 then
          if Nat.blt n 200 then
            if Nat.blt n 196 then
              (if Nat.blt n 194 then (if Nat.blt n 193 then 0x1f else 0xdd) else (if Nat.blt n 195 then 0xa8 else 0x33))
            else
              (if Nat.blt n 198 then (if Nat.blt n 197 then 0x88 else 0x07) else (if Nat.blt n 199 then 0xc7 else 0x31))
          else
            if Nat.blt n 204 then
              (if Nat.blt n 202 then (if Nat.blt n 201 then 0xb1 else 0x12) else (if Nat.blt n 203 then 0x10 else 0x59))
            else
              (if Nat.blt n 206 then (if Nat.blt n 205 then 0x27 else 0x80) else (if Nat.blt n 207 then 0xec else 0x5f))
        else
          if Nat.blt n 216 then
            if Nat.blt n 212 then
              (if Nat.blt n 210 then (if Nat.blt n 209 then 0x60 else 0x51) else (if Nat.blt n 211 then 0x7f else 0xa9))
            else
              (if Nat.blt n 214 then (if Nat.blt n 213 then 0x19 else 0xb5) else (if Nat.blt n 215 then 0x4a else 0x0d))
          else
            if Nat.blt n 220 then
              (if Nat.blt n 218 then (if Nat.blt n 217 then 0x2d else 0xe5) else (if Nat.blt n 219 then 0x7a else 0x9f))
            else
              (if Nat.blt n 222 then (if Nat.blt n 221 then 0x93 else 0xc9) else (if Nat.blt n 223 then 0x9c else 0xef))
      else
        if Nat.blt n 240 then
          if Nat.blt n 232 then
            if Nat.blt n 228 then
              (if Nat.blt n 226 then (if Nat.blt n 225 then 0xa0 else 0xe0) else (if Nat.blt n 227 then 0x3b else 0x4d))
            else
              (if Nat.blt n 230 then (if Nat.blt n 229 then 0xae else 0x2a) else (if Nat.blt n 231 then 0xf5 else 0xb0))
          else
            if Nat.blt n 236 then
              (if Nat.blt n 234 then (if Nat.blt n 233 then 0xc8 else 0xeb) else (if Nat.blt n 235 then 0xbb else 0x3c))
            else
              (if Nat.blt n 238 then (if Nat.blt n 237 then 0x83 else 0x53) else (if Nat.blt n 239 then 0x99 else 0x61))
        else
          if Nat.blt n 248 then
            if Nat.blt n 244 then
              (if Nat.blt n 242 then (if Nat.blt n 241 then 0x17 else 0x2b) else (if Nat.blt n 243 then 0x04 else 0x7e))
            else
              (if Nat.blt n 246 then (if Nat.blt n 245 then 0xba else 0x77) else (if Nat.blt n 247 then 0xd6 else 0x26))
          else
            if Nat.blt n 252 then
              (if Nat.blt n 250 then (if Nat.blt n 249 then 0xe1 else 0x69) else (if Nat.blt n 251 then 0x14 else 0x63))
            else
              (if Nat.blt n 254 then (if Nat.blt n 253 then 0x55 else 0x21) else (if Nat.blt n 255 then 0x0c else 0x7d))

/-- Multiply a byte (`< 256`) by `x` (`0x02`) in `GF(2^8)` modulo `x^8 + x^4 + x^3 + x + 1`. -/
@[expose, inline] def fastAesXtime (x : Nat) : Nat :=
  let s := (x <<< 1) &&& 0xff
  if Nat.blt 127 x then s ^^^ 0x1b else s

@[expose, inline] def fastAesMul2 (x : Nat) : Nat := fastAesXtime x
@[expose, inline] def fastAesMul3 (x : Nat) : Nat := fastAesXtime x ^^^ x

@[expose, inline] def fastAesMul9 (x : Nat) : Nat :=
  let x2 := fastAesXtime x
  let x4 := fastAesXtime x2
  let x8 := fastAesXtime x4
  x8 ^^^ x

@[expose, inline] def fastAesMul11 (x : Nat) : Nat :=
  let x2 := fastAesXtime x
  let x4 := fastAesXtime x2
  let x8 := fastAesXtime x4
  x8 ^^^ x2 ^^^ x

@[expose, inline] def fastAesMul13 (x : Nat) : Nat :=
  let x2 := fastAesXtime x
  let x4 := fastAesXtime x2
  let x8 := fastAesXtime x4
  x8 ^^^ x4 ^^^ x

@[expose, inline] def fastAesMul14 (x : Nat) : Nat :=
  let x2 := fastAesXtime x
  let x4 := fastAesXtime x2
  let x8 := fastAesXtime x4
  x8 ^^^ x4 ^^^ x2

@[expose, inline] def fastAesPack16
    (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : Nat) : BitVec 128 :=
  BitVec.ofNat 128
    (b0 ||| (b1 <<< 8) ||| (b2 <<< 16) ||| (b3 <<< 24) |||
     (b4 <<< 32) ||| (b5 <<< 40) ||| (b6 <<< 48) ||| (b7 <<< 56) |||
     (b8 <<< 64) ||| (b9 <<< 72) ||| (b10 <<< 80) ||| (b11 <<< 88) |||
     (b12 <<< 96) ||| (b13 <<< 104) ||| (b14 <<< 112) ||| (b15 <<< 120))

/-- Closure-free, `Array`-free evaluator for `AESE`, `AESD`, `AESMC`, `AESIMC`. -/
@[expose] def fastEvalAesOp (op : Arm64.AesOp) (vd vn : BitVec 128) : BitVec 128 :=
  match op with
  | .AESE =>
    let x := (vd ^^^ vn).toNat
    fastAesPack16
      (fastAesSBoxByte (x &&& 0xff))
      (fastAesSBoxByte ((x >>> 40) &&& 0xff))
      (fastAesSBoxByte ((x >>> 80) &&& 0xff))
      (fastAesSBoxByte ((x >>> 120) &&& 0xff))
      (fastAesSBoxByte ((x >>> 32) &&& 0xff))
      (fastAesSBoxByte ((x >>> 72) &&& 0xff))
      (fastAesSBoxByte ((x >>> 112) &&& 0xff))
      (fastAesSBoxByte ((x >>> 24) &&& 0xff))
      (fastAesSBoxByte ((x >>> 64) &&& 0xff))
      (fastAesSBoxByte ((x >>> 104) &&& 0xff))
      (fastAesSBoxByte ((x >>> 16) &&& 0xff))
      (fastAesSBoxByte ((x >>> 56) &&& 0xff))
      (fastAesSBoxByte ((x >>> 96) &&& 0xff))
      (fastAesSBoxByte ((x >>> 8) &&& 0xff))
      (fastAesSBoxByte ((x >>> 48) &&& 0xff))
      (fastAesSBoxByte ((x >>> 88) &&& 0xff))
  | .AESD =>
    let x := (vd ^^^ vn).toNat
    fastAesPack16
      (fastAesInvSBoxByte (x &&& 0xff))
      (fastAesInvSBoxByte ((x >>> 104) &&& 0xff))
      (fastAesInvSBoxByte ((x >>> 80) &&& 0xff))
      (fastAesInvSBoxByte ((x >>> 56) &&& 0xff))
      (fastAesInvSBoxByte ((x >>> 32) &&& 0xff))
      (fastAesInvSBoxByte ((x >>> 8) &&& 0xff))
      (fastAesInvSBoxByte ((x >>> 112) &&& 0xff))
      (fastAesInvSBoxByte ((x >>> 88) &&& 0xff))
      (fastAesInvSBoxByte ((x >>> 64) &&& 0xff))
      (fastAesInvSBoxByte ((x >>> 40) &&& 0xff))
      (fastAesInvSBoxByte ((x >>> 16) &&& 0xff))
      (fastAesInvSBoxByte ((x >>> 120) &&& 0xff))
      (fastAesInvSBoxByte ((x >>> 96) &&& 0xff))
      (fastAesInvSBoxByte ((x >>> 72) &&& 0xff))
      (fastAesInvSBoxByte ((x >>> 48) &&& 0xff))
      (fastAesInvSBoxByte ((x >>> 24) &&& 0xff))
  | .AESMC =>
    let n := vn.toNat
    let c0_0 := n &&& 0xff
    let c0_1 := (n >>> 8) &&& 0xff
    let c0_2 := (n >>> 16) &&& 0xff
    let c0_3 := (n >>> 24) &&& 0xff
    let c1_0 := (n >>> 32) &&& 0xff
    let c1_1 := (n >>> 40) &&& 0xff
    let c1_2 := (n >>> 48) &&& 0xff
    let c1_3 := (n >>> 56) &&& 0xff
    let c2_0 := (n >>> 64) &&& 0xff
    let c2_1 := (n >>> 72) &&& 0xff
    let c2_2 := (n >>> 80) &&& 0xff
    let c2_3 := (n >>> 88) &&& 0xff
    let c3_0 := (n >>> 96) &&& 0xff
    let c3_1 := (n >>> 104) &&& 0xff
    let c3_2 := (n >>> 112) &&& 0xff
    let c3_3 := (n >>> 120) &&& 0xff
    fastAesPack16
      (fastAesMul2 c0_0 ^^^ fastAesMul3 c0_1 ^^^ c0_2 ^^^ c0_3)
      (c0_0 ^^^ fastAesMul2 c0_1 ^^^ fastAesMul3 c0_2 ^^^ c0_3)
      (c0_0 ^^^ c0_1 ^^^ fastAesMul2 c0_2 ^^^ fastAesMul3 c0_3)
      (fastAesMul3 c0_0 ^^^ c0_1 ^^^ c0_2 ^^^ fastAesMul2 c0_3)
      (fastAesMul2 c1_0 ^^^ fastAesMul3 c1_1 ^^^ c1_2 ^^^ c1_3)
      (c1_0 ^^^ fastAesMul2 c1_1 ^^^ fastAesMul3 c1_2 ^^^ c1_3)
      (c1_0 ^^^ c1_1 ^^^ fastAesMul2 c1_2 ^^^ fastAesMul3 c1_3)
      (fastAesMul3 c1_0 ^^^ c1_1 ^^^ c1_2 ^^^ fastAesMul2 c1_3)
      (fastAesMul2 c2_0 ^^^ fastAesMul3 c2_1 ^^^ c2_2 ^^^ c2_3)
      (c2_0 ^^^ fastAesMul2 c2_1 ^^^ fastAesMul3 c2_2 ^^^ c2_3)
      (c2_0 ^^^ c2_1 ^^^ fastAesMul2 c2_2 ^^^ fastAesMul3 c2_3)
      (fastAesMul3 c2_0 ^^^ c2_1 ^^^ c2_2 ^^^ fastAesMul2 c2_3)
      (fastAesMul2 c3_0 ^^^ fastAesMul3 c3_1 ^^^ c3_2 ^^^ c3_3)
      (c3_0 ^^^ fastAesMul2 c3_1 ^^^ fastAesMul3 c3_2 ^^^ c3_3)
      (c3_0 ^^^ c3_1 ^^^ fastAesMul2 c3_2 ^^^ fastAesMul3 c3_3)
      (fastAesMul3 c3_0 ^^^ c3_1 ^^^ c3_2 ^^^ fastAesMul2 c3_3)
  | .AESIMC =>
    let n := vn.toNat
    let c0_0 := n &&& 0xff
    let c0_1 := (n >>> 8) &&& 0xff
    let c0_2 := (n >>> 16) &&& 0xff
    let c0_3 := (n >>> 24) &&& 0xff
    let c1_0 := (n >>> 32) &&& 0xff
    let c1_1 := (n >>> 40) &&& 0xff
    let c1_2 := (n >>> 48) &&& 0xff
    let c1_3 := (n >>> 56) &&& 0xff
    let c2_0 := (n >>> 64) &&& 0xff
    let c2_1 := (n >>> 72) &&& 0xff
    let c2_2 := (n >>> 80) &&& 0xff
    let c2_3 := (n >>> 88) &&& 0xff
    let c3_0 := (n >>> 96) &&& 0xff
    let c3_1 := (n >>> 104) &&& 0xff
    let c3_2 := (n >>> 112) &&& 0xff
    let c3_3 := (n >>> 120) &&& 0xff
    fastAesPack16
      (fastAesMul14 c0_0 ^^^ fastAesMul11 c0_1 ^^^ fastAesMul13 c0_2 ^^^ fastAesMul9 c0_3)
      (fastAesMul9 c0_0 ^^^ fastAesMul14 c0_1 ^^^ fastAesMul11 c0_2 ^^^ fastAesMul13 c0_3)
      (fastAesMul13 c0_0 ^^^ fastAesMul9 c0_1 ^^^ fastAesMul14 c0_2 ^^^ fastAesMul11 c0_3)
      (fastAesMul11 c0_0 ^^^ fastAesMul13 c0_1 ^^^ fastAesMul9 c0_2 ^^^ fastAesMul14 c0_3)
      (fastAesMul14 c1_0 ^^^ fastAesMul11 c1_1 ^^^ fastAesMul13 c1_2 ^^^ fastAesMul9 c1_3)
      (fastAesMul9 c1_0 ^^^ fastAesMul14 c1_1 ^^^ fastAesMul11 c1_2 ^^^ fastAesMul13 c1_3)
      (fastAesMul13 c1_0 ^^^ fastAesMul9 c1_1 ^^^ fastAesMul14 c1_2 ^^^ fastAesMul11 c1_3)
      (fastAesMul11 c1_0 ^^^ fastAesMul13 c1_1 ^^^ fastAesMul9 c1_2 ^^^ fastAesMul14 c1_3)
      (fastAesMul14 c2_0 ^^^ fastAesMul11 c2_1 ^^^ fastAesMul13 c2_2 ^^^ fastAesMul9 c2_3)
      (fastAesMul9 c2_0 ^^^ fastAesMul14 c2_1 ^^^ fastAesMul11 c2_2 ^^^ fastAesMul13 c2_3)
      (fastAesMul13 c2_0 ^^^ fastAesMul9 c2_1 ^^^ fastAesMul14 c2_2 ^^^ fastAesMul11 c2_3)
      (fastAesMul11 c2_0 ^^^ fastAesMul13 c2_1 ^^^ fastAesMul9 c2_2 ^^^ fastAesMul14 c2_3)
      (fastAesMul14 c3_0 ^^^ fastAesMul11 c3_1 ^^^ fastAesMul13 c3_2 ^^^ fastAesMul9 c3_3)
      (fastAesMul9 c3_0 ^^^ fastAesMul14 c3_1 ^^^ fastAesMul11 c3_2 ^^^ fastAesMul13 c3_3)
      (fastAesMul13 c3_0 ^^^ fastAesMul9 c3_1 ^^^ fastAesMul14 c3_2 ^^^ fastAesMul11 c3_3)
      (fastAesMul11 c3_0 ^^^ fastAesMul13 c3_1 ^^^ fastAesMul9 c3_2 ^^^ fastAesMul14 c3_3)

private def gfMulStep (st : UInt8 × UInt8 × UInt8) : UInt8 × UInt8 × UInt8 :=
  if (st.2.2 &&& 1 != 0) then
    if (st.2.1 &&& 128 != 0) then (st.1 ^^^ st.2.1, st.2.1 <<< 1 ^^^ 27, st.2.2 >>> 1)
    else (st.1 ^^^ st.2.1, st.2.1 <<< 1, st.2.2 >>> 1)
  else
    if (st.2.1 &&& 128 != 0) then (st.1, st.2.1 <<< 1 ^^^ 27, st.2.2 >>> 1)
    else (st.1, st.2.1 <<< 1, st.2.2 >>> 1)

private def gfMulPure (a b : UInt8) : UInt8 :=
  ((List.range' 0 8 1).foldl (fun st _ => gfMulStep st) (0, a, b)).1

private theorem gfMul_eq_pure (a b : UInt8) : Arm64.gfMul a b = gfMulPure a b := by
  unfold Arm64.gfMul gfMulPure
  dsimp only [bind, pure]
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simp only [Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
  rw [← forIn_list_yield (fun _ st => gfMulStep st) (List.range' 0 8 1) (0, a, b)]
  apply congrArg Prod.fst
  apply congrArg (fun f => Id.run (forIn (m := Id) (List.range' 0 8 1) (0, a, b) f))
  funext _ st
  dsimp only [gfMulStep, pure]
  split <;> split <;> rfl

private theorem gfMul2_toNat (b : UInt8) : (Arm64.gfMul 2 b).toNat = fastAesMul2 b.toNat := by
  rw [gfMul_eq_pure]
  have h : ∀ (x : BitVec 8), (gfMulPure 2 (UInt8.ofBitVec x)).toNat = fastAesMul2 x.toNat := by decide
  exact h b.toBitVec

private theorem gfMul3_toNat (b : UInt8) : (Arm64.gfMul 3 b).toNat = fastAesMul3 b.toNat := by
  rw [gfMul_eq_pure]
  have h : ∀ (x : BitVec 8), (gfMulPure 3 (UInt8.ofBitVec x)).toNat = fastAesMul3 x.toNat := by decide
  exact h b.toBitVec

private theorem gfMul9_toNat (b : UInt8) : (Arm64.gfMul 9 b).toNat = fastAesMul9 b.toNat := by
  rw [gfMul_eq_pure]
  have h : ∀ (x : BitVec 8), (gfMulPure 9 (UInt8.ofBitVec x)).toNat = fastAesMul9 x.toNat := by decide
  exact h b.toBitVec

private theorem gfMul11_toNat (b : UInt8) : (Arm64.gfMul 11 b).toNat = fastAesMul11 b.toNat := by
  rw [gfMul_eq_pure]
  have h : ∀ (x : BitVec 8), (gfMulPure 11 (UInt8.ofBitVec x)).toNat = fastAesMul11 x.toNat := by decide
  exact h b.toBitVec

private theorem gfMul13_toNat (b : UInt8) : (Arm64.gfMul 13 b).toNat = fastAesMul13 b.toNat := by
  rw [gfMul_eq_pure]
  have h : ∀ (x : BitVec 8), (gfMulPure 13 (UInt8.ofBitVec x)).toNat = fastAesMul13 x.toNat := by decide
  exact h b.toBitVec

private theorem gfMul14_toNat (b : UInt8) : (Arm64.gfMul 14 b).toNat = fastAesMul14 b.toNat := by
  rw [gfMul_eq_pure]
  have h : ∀ (x : BitVec 8), (gfMulPure 14 (UInt8.ofBitVec x)).toNat = fastAesMul14 x.toNat := by decide
  exact h b.toBitVec

set_option maxRecDepth 4096 in
private theorem sbox_size : Arm64.aesSBoxTable.size = 256 := by decide

set_option maxRecDepth 4096 in
private theorem invSbox_size : Arm64.aesInvSBoxTable.size = 256 := by decide

set_option maxRecDepth 4096 in
private theorem sbox_lookup_toNat (b : UInt8) :
    (Arm64.aesSBoxTable[b.toNat]!).toNat = fastAesSBoxByte b.toNat := by
  rw [getElem!_pos (h := by rw [sbox_size]; exact b.toBitVec.isLt)]
  have h : ∀ (x : BitVec 8), (Arm64.aesSBoxTable[x.toNat]'(by rw [sbox_size]; exact x.isLt)).toNat =
      fastAesSBoxByte x.toNat := by decide
  exact h b.toBitVec

set_option maxRecDepth 4096 in
private theorem invSbox_lookup_toNat (b : UInt8) :
    (Arm64.aesInvSBoxTable[b.toNat]!).toNat = fastAesInvSBoxByte b.toNat := by
  rw [getElem!_pos (h := by rw [invSbox_size]; exact b.toBitVec.isLt)]
  have h : ∀ (x : BitVec 8), (Arm64.aesInvSBoxTable[x.toNat]'(by rw [invSbox_size]; exact x.isLt)).toNat =
      fastAesInvSBoxByte x.toNat := by decide
  exact h b.toBitVec

private theorem getByte_toNat (v : BitVec 128) (k : Nat) :
    (UInt8.ofNat ((v >>> (k * 8)).truncate 8).toNat).toNat = (v.toNat >>> (k * 8)) &&& 0xff := by
  have h256 : (0xff : Nat) = 2 ^ 8 - 1 := rfl
  rw [UInt8.toNat_ofNat', BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.mod_mod,
    h256, Nat.and_two_pow_sub_one_eq_mod]

private theorem bv128_or_shl_toNat (acc : BitVec 128) (b : UInt8) (k : Nat) (hk : k < 16) :
    (acc ||| (BitVec.ofNat 128 b.toNat <<< (k * 8))).toNat = acc.toNat ||| (b.toNat <<< (k * 8)) := by
  have hlt : b.toNat <<< (k * 8) < 2 ^ 128 := by
    have hb : b.toNat < 2 ^ 8 := b.toBitVec.isLt
    rw [Nat.shiftLeft_eq]
    have hpow : 2 ^ 8 * 2 ^ (k * 8) ≤ 2 ^ 128 := by
      rw [← Nat.pow_add]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hb (Nat.two_pow_pos _)) hpow
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
  have hb128 : b.toNat < 2 ^ 128 := Nat.lt_trans b.toBitVec.isLt (by decide)
  rw [Nat.mod_eq_of_lt hb128, Nat.mod_eq_of_lt hlt]

private theorem pack16_array_eq (a : Array UInt8) :
    Id.run (forIn (m := Id) (List.range' 0 16 1) 0#128 (fun i acc =>
      ForInStep.yield (acc ||| (BitVec.ofNat 128 (a[i]!).toNat <<< (i * 8))))).run =
    fastAesPack16
      (a[0]!).toNat (a[1]!).toNat (a[2]!).toNat (a[3]!).toNat
      (a[4]!).toNat (a[5]!).toNat (a[6]!).toNat (a[7]!).toNat
      (a[8]!).toNat (a[9]!).toNat (a[10]!).toNat (a[11]!).toNat
      (a[12]!).toNat (a[13]!).toNat (a[14]!).toNat (a[15]!).toNat := by
  dsimp only [Id.run]
  rw [forIn_list_yield_id]
  dsimp only [List.range', List.foldl, fastAesPack16]
  apply BitVec.eq_of_toNat_eq
  rw [bv128_or_shl_toNat _ _ 15 (by omega), bv128_or_shl_toNat _ _ 14 (by omega),
      bv128_or_shl_toNat _ _ 13 (by omega), bv128_or_shl_toNat _ _ 12 (by omega),
      bv128_or_shl_toNat _ _ 11 (by omega), bv128_or_shl_toNat _ _ 10 (by omega),
      bv128_or_shl_toNat _ _ 9 (by omega),  bv128_or_shl_toNat _ _ 8 (by omega),
      bv128_or_shl_toNat _ _ 7 (by omega),  bv128_or_shl_toNat _ _ 6 (by omega),
      bv128_or_shl_toNat _ _ 5 (by omega),  bv128_or_shl_toNat _ _ 4 (by omega),
      bv128_or_shl_toNat _ _ 3 (by omega),  bv128_or_shl_toNat _ _ 2 (by omega),
      bv128_or_shl_toNat _ _ 1 (by omega),  bv128_or_shl_toNat _ _ 0 (by omega)]
  simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_or, Nat.zero_mul, Nat.shiftLeft_zero]
  have hbound : ∀ (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 : UInt8),
      (x0.toNat ||| (x1.toNat <<< 8) ||| (x2.toNat <<< 16) ||| (x3.toNat <<< 24) |||
       (x4.toNat <<< 32) ||| (x5.toNat <<< 40) ||| (x6.toNat <<< 48) ||| (x7.toNat <<< 56) |||
       (x8.toNat <<< 64) ||| (x9.toNat <<< 72) ||| (x10.toNat <<< 80) ||| (x11.toNat <<< 88) |||
       (x12.toNat <<< 96) ||| (x13.toNat <<< 104) ||| (x14.toNat <<< 112) ||| (x15.toNat <<< 120)) < 2 ^ 128 := by
    intro x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15
    have hlt : ∀ (x : UInt8) (k : Nat), k < 16 → x.toNat <<< (k * 8) < 2 ^ 128 := by
      intro x k hk
      rw [Nat.shiftLeft_eq]
      have hpow : 2 ^ 8 * 2 ^ (k * 8) ≤ 2 ^ 128 := by
        rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega)
      exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right x.toBitVec.isLt (Nat.two_pow_pos _)) hpow
    have hor : ∀ {a b : Nat}, a < 2 ^ 128 → b < 2 ^ 128 → a ||| b < 2 ^ 128 :=
      fun ha hb => Nat.or_lt_two_pow ha hb
    refine hor (hor (hor (hor (hor (hor (hor (hor (hor (hor (hor (hor (hor (hor (hor ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
    · exact Nat.lt_trans x0.toBitVec.isLt (by decide)
    · exact hlt x1 1 (by omega)
    · exact hlt x2 2 (by omega)
    · exact hlt x3 3 (by omega)
    · exact hlt x4 4 (by omega)
    · exact hlt x5 5 (by omega)
    · exact hlt x6 6 (by omega)
    · exact hlt x7 7 (by omega)
    · exact hlt x8 8 (by omega)
    · exact hlt x9 9 (by omega)
    · exact hlt x10 10 (by omega)
    · exact hlt x11 11 (by omega)
    · exact hlt x12 12 (by omega)
    · exact hlt x13 13 (by omega)
    · exact hlt x14 14 (by omega)
    · exact hlt x15 15 (by omega)
  rw [Nat.mod_eq_of_lt (hbound _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)]

private theorem pack16_literal (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 : UInt8) :
    let a : Array UInt8 := #[x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15]
    fastAesPack16
      (a[0]!).toNat (a[1]!).toNat (a[2]!).toNat (a[3]!).toNat
      (a[4]!).toNat (a[5]!).toNat (a[6]!).toNat (a[7]!).toNat
      (a[8]!).toNat (a[9]!).toNat (a[10]!).toNat (a[11]!).toNat
      (a[12]!).toNat (a[13]!).toNat (a[14]!).toNat (a[15]!).toNat =
    fastAesPack16
      x0.toNat x1.toNat x2.toNat x3.toNat
      x4.toNat x5.toNat x6.toNat x7.toNat
      x8.toNat x9.toNat x10.toNat x11.toNat
      x12.toNat x13.toNat x14.toNat x15.toNat := rfl

theorem fastEvalAesOp_eq (op : Arm64.AesOp) (vd vn : BitVec 128) :
    fastEvalAesOp op vd vn = Arm64.evalAesOp op vd vn := by
  cases op with
  | AESE =>
    unfold fastEvalAesOp Arm64.evalAesOp
    dsimp only [bind, pure]
    rw [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.forIn_eq_forIn_range']
    simp only [Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
    rw [pack16_array_eq, forIn_list_yield_id]
    simp only [List.range', List.foldl, Array.mkEmpty_eq, List.push_toArray,
      List.nil_append, List.cons_append]
    rw [pack16_literal]
    simp only [sbox_lookup_toNat]
    simp only [getByte_toNat]
    rfl
  | AESD =>
    unfold fastEvalAesOp Arm64.evalAesOp
    dsimp only [bind, pure]
    rw [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.forIn_eq_forIn_range']
    simp only [Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
    rw [pack16_array_eq, forIn_list_yield_id]
    simp only [List.range', List.foldl, Array.mkEmpty_eq, List.push_toArray,
      List.nil_append, List.cons_append]
    rw [pack16_literal]
    simp only [invSbox_lookup_toNat]
    simp only [getByte_toNat]
    rfl
  | AESMC =>
    unfold fastEvalAesOp Arm64.evalAesOp
    dsimp only [bind, pure]
    rw [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.forIn_eq_forIn_range']
    simp only [Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
    rw [pack16_array_eq, forIn_list_yield_id]
    simp only [List.range', List.foldl, Array.mkEmpty_eq, List.push_toArray,
      List.nil_append, List.cons_append]
    rw [pack16_literal]
    simp only [UInt8.toNat_xor, gfMul2_toNat, gfMul3_toNat, getByte_toNat]
    rfl
  | AESIMC =>
    unfold fastEvalAesOp Arm64.evalAesOp
    dsimp only [bind, pure]
    rw [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.forIn_eq_forIn_range']
    simp only [Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
    rw [pack16_array_eq, forIn_list_yield_id]
    simp only [List.range', List.foldl, Array.mkEmpty_eq, List.push_toArray,
      List.nil_append, List.cons_append]
    rw [pack16_literal]
    simp only [UInt8.toNat_xor, gfMul9_toNat, gfMul11_toNat, gfMul13_toNat,
      gfMul14_toNat, getByte_toNat]
    rfl

/-! ## 4. Kernel-Reducible CRC32 Evaluator -/

/-- Kernel-reducible replacement for `Arm64.poly32Mod2`. -/
@[expose] def fastPoly32Mod2 (n : Nat) (data : BitVec 96) (poly : BitVec 32) : BitVec 32 :=
  (fastRangeLoop 0 (n - 32) data fun j d =>
    let i := n - 1 - j
    if d.getLsbD i then d ^^^ ((poly.zeroExtend 96) <<< (i - 32)) else d).truncate 32

theorem fastPoly32Mod2_eq (n : Nat) (data : BitVec 96) (poly : BitVec 32) :
    fastPoly32Mod2 n data poly = Arm64.poly32Mod2 n data poly := by
  unfold fastPoly32Mod2 Arm64.poly32Mod2
  rw [fastRangeLoop_eq_forIn]
  dsimp only [bind, pure, Id.run]
  congr 2
  funext j d
  cases d.getLsbD (n - 1 - j) <;> rfl

/-- Kernel-reducible replacement for `Arm64.evalCrc32`. -/
@[expose] def fastEvalCrc32 (c : Bool) (sz : Arm64.MemWidth) (acc : BitVec 32) (val : BitVec 64) :
    BitVec 32 :=
  let size := sz.bytes * 8
  let poly : BitVec 32 := if c then 0x1EDC6F41#32 else 0x04C11DB7#32
  let tempacc : BitVec 96 := ((fastReverseBits acc).zeroExtend 96) <<< size
  let revVal : BitVec 64 := (fastReverseBits val) >>> (64 - size)
  let tempval : BitVec 96 := (revVal.zeroExtend 96) <<< 32
  fastReverseBits (fastPoly32Mod2 (size + 32) (tempacc ^^^ tempval) poly)

theorem fastEvalCrc32_eq (c : Bool) (sz : Arm64.MemWidth) (acc : BitVec 32) (val : BitVec 64) :
    fastEvalCrc32 c sz acc val = Arm64.evalCrc32 c sz acc val := by
  unfold fastEvalCrc32 Arm64.evalCrc32
  simp only [fastReverseBits_eq, fastPoly32Mod2_eq]

/-! ## 5. Kernel-Reducible AdvSIMD Scalar Evaluators -/

/-- Kernel-reducible replacement for `Arm64.evalSimdScalarShiftImm`. -/
@[expose] def fastEvalSimdScalarShiftImm (u : Bool) (immh : BitVec 4) (immb : BitVec 3)
    (opcode : BitVec 5) (vd vn : BitVec 128) : Except String (BitVec 128) × Option (BitVec 32) :=
  let immhb := (immh ++ immb).toNat
  let esize := if immh.getLsbD 3 then 64 else if immh.getLsbD 2 then 32
    else if immh.getLsbD 1 then 16 else 8
  match u, opcode.toNat with
  | _, 0b00000 | _, 0b00010 | _, 0b00100 | _, 0b00110 =>
    ((fastEvalSimdImmShiftNonZeroExt true u immh immb opcode
        (Arm64.simdLowBits 64 vd) (Arm64.simdLowBits 64 vn)).map (Arm64.simdLowBits 64), none)
  | true, 0b01000 =>
    let sh := 128 - immhb
    let mask := Arm64.simdLowMask 64 >>> sh
    (.ok (Arm64.simdLowBits 64 ((vd &&& ~~~mask) ||| (Arm64.simdLowBits 64 vn >>> sh))), none)
  | true, 0b01010 =>
    let sh := immhb - 64
    let mask := Arm64.simdLowBits 64 (Arm64.simdLowMask 64 <<< sh)
    (.ok (Arm64.simdLowBits 64 ((vd &&& ~~~mask) ||| (Arm64.simdLowBits 64 (vn <<< sh) &&& mask))), none)
  | true, 0b01100 | _, 0b01110 =>
    let n := Arm64.simdLowBits esize vn
    ((fastEvalSimdImmShiftNonZeroExt true u immh immb opcode (Arm64.simdLowBits esize vd) n).map
        (Arm64.simdLowBits esize),
     Arm64.evalSimdImmShiftNonZeroExtSatFlags true u immh immb opcode n)
  | true, 0b10000 | true, 0b10001 | _, 0b10010 | _, 0b10011 =>
    let n := Arm64.simdLowBits (2 * esize) vn
    ((fastEvalSimdImmShiftNonZeroExt false u immh immb opcode 0#128 n).map
        (Arm64.simdLowBits esize),
     Arm64.evalSimdImmShiftNonZeroExtSatFlags false u immh immb opcode n)
  | _, 0b11100 =>
    if esize < 32 then (.error "unsupported AdvSIMD: scalar shift-imm FP16", none)
    else
      let fmt := if esize == 64 then Arm64.fpFormat64 else Arm64.fpFormat32
      let (r, flags) := Arm64.fixedToFp fmt u .RNE (2 * esize - immhb) (BitVec.ofNat esize vn.toNat)
      (.ok (BitVec.ofNat 128 r.toNat), some flags)
  | _, 0b11111 =>
    if esize < 32 then (.error "unsupported AdvSIMD: scalar shift-imm FP16", none)
    else
      let fmt := if esize == 64 then Arm64.fpFormat64 else Arm64.fpFormat32
      let (r, flags) := Arm64.fpToInt fmt esize u .RTZ (2 * esize - immhb) (BitVec.ofNat fmt.width vn.toNat)
      (.ok (BitVec.ofNat 128 r.toNat), some flags)
  | _, _ => (.error "unsupported AdvSIMD: unallocated scalar shift-imm fields", none)

theorem fastEvalSimdScalarShiftImm_eq (u : Bool) (immh : BitVec 4) (immb : BitVec 3)
    (opcode : BitVec 5) (vd vn : BitVec 128) :
    fastEvalSimdScalarShiftImm u immh immb opcode vd vn =
      Arm64.evalSimdScalarShiftImm u immh immb opcode vd vn := by
  unfold fastEvalSimdScalarShiftImm Arm64.evalSimdScalarShiftImm
  simp only [fastEvalSimdImmShiftNonZeroExt_eq]
  split <;> simp_all

/-- Kernel-reducible replacement for `Arm64.evalSimdScalarThreeSame`. -/
@[expose] def fastEvalSimdScalarThreeSame (u : Bool) (size : BitVec 2) (opcode : BitVec 5)
    (vdFull vnFull vmFull : BitVec 128) : Except String (BitVec 128) × Option (BitVec 32) :=
  let esize := 8 <<< size.toNat
  let vn := Arm64.simdLowBits esize vnFull
  let vm := Arm64.simdLowBits esize vmFull
  let vd := Arm64.simdLowBits esize vdFull
  let a := Arm64.simdLaneSInt 64 vn
  let b := Arm64.simdLaneSInt 64 vm
  let ua := Arm64.simdLaneUInt 64 vn
  let ub := Arm64.simdLaneUInt 64 vm
  let mask (c : Bool) : BitVec 128 := if c then Arm64.simdLowMask 64 else 0#128
  let sz := size.getLsbD 0
  let fesize := if sz then 64 else 32
  let fmt := if sz then Arm64.fpFormat64 else Arm64.fpFormat32
  let fa : BitVec fmt.width := BitVec.ofNat fmt.width vnFull.toNat
  let fb : BitVec fmt.width := BitVec.ofNat fmt.width vmFull.toNat
  let fpCmp (r : Bool × BitVec 32) : Except String (BitVec 128) × Option (BitVec 32) :=
    (.ok (if r.1 then Arm64.simdLowMask fesize else 0#128), some r.2)
  let fpRes (r : BitVec fmt.width × BitVec 32) : Except String (BitVec 128) × Option (BitVec 32) :=
    (.ok (BitVec.ofNat 128 r.1.toNat), some r.2)
  match u, opcode.toNat with
  | _, 0b00001 | _, 0b00101 | _, 0b01001 | _, 0b01010 | _, 0b01011 | _, 0b10110 =>
    ((fastEvalSimdThreeSameExt true u size opcode vd vn vm).map (Arm64.simdLowBits esize),
     Arm64.evalSimdThreeSameExtSatFlags true u size opcode vn vm)
  | false, 0b00110 => (.ok (mask (a > b)), none)
  | true, 0b00110 => (.ok (mask (ua > ub)), none)
  | false, 0b00111 => (.ok (mask (a >= b)), none)
  | true, 0b00111 => (.ok (mask (ua >= ub)), none)
  | _, 0b01000 =>
    let shift : Int := (vm.truncate 8).toInt
    let val : Int := if u then ua else a
    let r : Int :=
      if shift ≥ 0 then val * Int.ofNat (1 <<< shift.toNat)
      else Arm64.aslRShr val (-shift).toNat false
    (.ok (Arm64.intToSimdLane 64 r), none)
  | false, 0b10000 => (.ok (Arm64.simdLowBits 64 (vn + vm)), none)
  | true, 0b10000 => (.ok (Arm64.simdLowBits 64 (vn - vm)), none)
  | false, 0b10001 => (.ok (mask ((vn &&& vm) != 0#128)), none)
  | true, 0b10001 => (.ok (mask (vn == vm)), none)
  | false, 0b11011 => fpRes (Arm64.fpMulX fmt fa fb)
  | false, 0b11100 => fpCmp (Arm64.fpCompareEQ fmt fa fb)
  | false, 0b11111 => fpRes (Arm64.fpStepFused fmt (size.getLsbD 1) fa fb)
  | true, 0b11100 =>
    fpCmp (if size.getLsbD 1 then Arm64.fpCompareGT fmt fa fb else Arm64.fpCompareGE fmt fa fb)
  | true, 0b11101 =>
    let xa := Arm64.fpAbs fmt fa
    let xb := Arm64.fpAbs fmt fb
    fpCmp (if size.getLsbD 1 then Arm64.fpCompareGT fmt xa xb else Arm64.fpCompareGE fmt xa xb)
  | _, _ => (.error "unsupported AdvSIMD: unallocated scalar three-same fields", none)

theorem fastEvalSimdScalarThreeSame_eq (u : Bool) (size : BitVec 2) (opcode : BitVec 5)
    (vdFull vnFull vmFull : BitVec 128) :
    fastEvalSimdScalarThreeSame u size opcode vdFull vnFull vmFull =
      Arm64.evalSimdScalarThreeSame u size opcode vdFull vnFull vmFull := by
  unfold fastEvalSimdScalarThreeSame Arm64.evalSimdScalarThreeSame
  simp only [fastEvalSimdThreeSameExt_eq]
  split <;> simp_all

/-- Kernel-reducible replacement for `Arm64.evalSimdScalarTwoRegMisc`. -/
@[expose] def fastEvalSimdScalarTwoRegMisc (u : Bool) (size : BitVec 2) (opcode : BitVec 5)
    (vdFull vnFull : BitVec 128) : Except String (BitVec 128) × Option (BitVec 32) :=
  let esize := 8 <<< size.toNat
  let vn := Arm64.simdLowBits esize vnFull
  let vd := Arm64.simdLowBits esize vdFull
  let a := Arm64.simdLaneSInt 64 vn
  let mask (c : Bool) : BitVec 128 := if c then Arm64.simdLowMask 64 else 0#128
  let sz := size.getLsbD 0
  let fesize := if sz then 64 else 32
  let fmt := if sz then Arm64.fpFormat64 else Arm64.fpFormat32
  let fx : BitVec fmt.width := BitVec.ofNat fmt.width vnFull.toNat
  let fzero : BitVec fmt.width := 0#(fmt.width)
  let fpCmp (r : Bool × BitVec 32) : Except String (BitVec 128) × Option (BitVec 32) :=
    (.ok (if r.1 then Arm64.simdLowMask fesize else 0#128), some r.2)
  let fpRes (r : BitVec fmt.width × BitVec 32) : Except String (BitVec 128) × Option (BitVec 32) :=
    (.ok (BitVec.ofNat 128 r.1.toNat), some r.2)
  let fcvt (rmode : Arm64.FpRoundMode) : Except String (BitVec 128) × Option (BitVec 32) :=
    let (r, flags) := Arm64.fpToInt fmt fesize u rmode 0 fx
    (.ok (BitVec.ofNat 128 r.toNat), some flags)
  match u, opcode.toNat with
  | _, 0b00011 | _, 0b00111 | _, 0b01011 =>
    ((fastEvalSimdTwoRegMiscExt true u size opcode vd vn).map (Arm64.simdLowBits esize),
     Arm64.evalSimdTwoRegMiscExtSatFlags true u size opcode vd vn)
  | true, 0b10010 | _, 0b10100 =>
    let n := Arm64.simdLowBits (2 * esize) vnFull
    ((fastEvalSimdTwoRegMiscExt false u size opcode 0#128 n).map (Arm64.simdLowBits esize),
     Arm64.evalSimdTwoRegMiscExtSatFlags false u size opcode 0#128 n)
  | false, 0b01000 => (.ok (mask (a > 0)), none)
  | true, 0b01000 => (.ok (mask (a >= 0)), none)
  | false, 0b01001 => (.ok (mask (a == 0)), none)
  | true, 0b01001 => (.ok (mask (a <= 0)), none)
  | false, 0b01010 => (.ok (mask (a < 0)), none)
  | true, 0b10110 =>
    let (r, flags) := Arm64.fpCvtRoundOdd (vnFull.truncate 64)
    (.ok (r.zeroExtend 128), some flags)
  | _, 0b11010 => fcvt (if size.getLsbD 1 then .RTP else .RNE)
  | _, 0b11011 => fcvt .RTN
  | _, 0b11100 => fcvt .RNA
  | _, 0b11101 =>
    fpRes (if u then Arm64.fpRSqrtEstimate fmt fx else Arm64.fpRecipEstimate fmt fx)
  | false, 0b01100 => fpCmp (Arm64.fpCompareGT fmt fx fzero)
  | true, 0b01100 => fpCmp (Arm64.fpCompareGE fmt fx fzero)
  | false, 0b01101 => fpCmp (Arm64.fpCompareEQ fmt fx fzero)
  | true, 0b01101 => fpCmp (Arm64.fpCompareGE fmt fzero fx)
  | false, 0b01110 => fpCmp (Arm64.fpCompareGT fmt fzero fx)
  | false, 0b11111 => fpRes (Arm64.fpRecpX fmt fx)
  | _, _ => (.error "unsupported AdvSIMD: unallocated scalar two-register misc fields", none)

theorem fastEvalSimdScalarTwoRegMisc_eq (u : Bool) (size : BitVec 2) (opcode : BitVec 5)
    (vdFull vnFull : BitVec 128) :
    fastEvalSimdScalarTwoRegMisc u size opcode vdFull vnFull =
      Arm64.evalSimdScalarTwoRegMisc u size opcode vdFull vnFull := by
  unfold fastEvalSimdScalarTwoRegMisc Arm64.evalSimdScalarTwoRegMisc
  simp only [fastEvalSimdTwoRegMiscExt_eq]
  split <;> simp_all

/-- Kernel-reducible replacement for `Arm64.evalSimdScalar`. -/
@[expose] def fastEvalSimdScalar (i : Arm64.SimdScalarInstr) (vd vn vm : BitVec 128) :
    Except String (BitVec 128) × Option (BitVec 32) :=
  if !Arm64.validSimdScalar i then
    (.error "unsupported AdvSIMD: invalid simdScalar field combination", none)
  else
    match i with
    | .shiftImm u immh immb opcode _ _ => fastEvalSimdScalarShiftImm u immh immb opcode vd vn
    | .threeSame u size _ opcode _ _ => fastEvalSimdScalarThreeSame u size opcode vd vn vm
    | .threeDiff size _ opcode _ _ => Arm64.evalSimdScalarThreeDiff size opcode vd vn vm
    | .twoRegMisc u size opcode _ _ => fastEvalSimdScalarTwoRegMisc u size opcode vd vn
    | .pairwise size opcode _ _ => Arm64.evalSimdScalarPairwise size opcode vn

theorem fastEvalSimdScalar_eq (i : Arm64.SimdScalarInstr) (vd vn vm : BitVec 128) :
    fastEvalSimdScalar i vd vn vm = Arm64.evalSimdScalar i vd vn vm := by
  unfold fastEvalSimdScalar Arm64.evalSimdScalar
  cases i <;> simp only [fastEvalSimdScalarShiftImm_eq, fastEvalSimdScalarThreeSame_eq,
    fastEvalSimdScalarTwoRegMisc_eq]

/-! ## 6. Per-Instruction Pure Evaluators for All Range-Loop `Arm64.Instr` Branches -/

/-- Kernel-reducible replacement for `Arm64.execDataProc1` on `Arm64.State`. -/
@[expose] def fastExecDataProc1 (w : Arm64.Width) (op : Arm64.DataProc1Op) (rd rn : Arm64.Reg)
    (s : Arm64.State) : Arm64.State :=
  let v := s.readReg w rn
  let res : BitVec 64 :=
    match w, op with
    | .W32, .RBIT  => (fastReverseBits (v.truncate 32)).zeroExtend 64
    | .W64, .RBIT  => fastReverseBits v
    | .W32, .REV16 => ((Arm64.rev16_64 v).truncate 32).zeroExtend 64
    | .W64, .REV16 => Arm64.rev16_64 v
    | .W32, .REV32 => ((Arm64.rev32_64 v).truncate 32).zeroExtend 64
    | .W64, .REV32 => Arm64.rev32_64 v
    | .W32, .REV   => ((Arm64.rev32_64 v).truncate 32).zeroExtend 64
    | .W64, .REV   => Arm64.rev64 v
    | .W32, .CLZ   => BitVec.ofNat 64 (Arm64.countLeadingZeros (v.truncate 32))
    | .W64, .CLZ   => BitVec.ofNat 64 (Arm64.countLeadingZeros v)
    | .W32, .CLS   => BitVec.ofNat 64 (Arm64.countLeadingSigns (v.truncate 32))
    | .W64, .CLS   => BitVec.ofNat 64 (Arm64.countLeadingSigns v)
  (s.writeReg w rd res).advancePC

theorem fastExecDataProc1_eq (w : Arm64.Width) (op : Arm64.DataProc1Op) (rd rn : Arm64.Reg)
    (s : Arm64.State) :
    fastExecDataProc1 w op rd rn s = Arm64.execDataProc1 w op rd rn s := by
  cases w <;> cases op <;> simp only [fastExecDataProc1, Arm64.execDataProc1, fastReverseBits_eq]

/-- Kernel-reducible replacement for `Arm64.execInstPure (.simdImmShift ...)`. -/
@[expose] def fastExecSimdImmShift (q op : Bool) (immh : BitVec 4) (immb : BitVec 3)
    (opc rn rd : BitVec 5) (s : Arm64.State) : Arm64.State :=
  if immh == 0#4 then
    if opc.getLsbD 0 then
      Arm64.applySimdResult s rd (Arm64.evalSimdModImmExt q op immb opc rn (s.readVReg128 rd))
    else
      let imm8 : BitVec 8 := immb ++ rn
      let cmode := opc.extractLsb' 1 4
      let writeD64 (d64 : BitVec 64) : Arm64.State :=
        let res128 : BitVec 128 := if q then d64 ++ d64 else d64.zeroExtend 128
        (s.writeVReg128 rd res128).advancePC
      if !op && cmode == 0b1110#4 then
        writeD64 (imm8 ++ imm8 ++ imm8 ++ imm8 ++ imm8 ++ imm8 ++ imm8 ++ imm8)
      else if op && cmode == 0b1110#4 then
        let b (i : Nat) : BitVec 8 := if imm8.getLsbD i then 0xff#8 else 0x00#8
        writeD64 (b 7 ++ b 6 ++ b 5 ++ b 4 ++ b 3 ++ b 2 ++ b 1 ++ b 0)
      else if !op && (cmode &&& 0b1001#4) == 0b0000#4 then
        let sh := (cmode.extractLsb' 1 2).toNat * 8
        let w32 : BitVec 32 := (imm8.zeroExtend 32) <<< sh
        writeD64 (w32 ++ w32)
      else if !op && (cmode &&& 0b1101#4) == 0b1000#4 then
        let sh := (cmode.extractLsb' 1 1).toNat * 8
        let h16 : BitVec 16 := (imm8.zeroExtend 16) <<< sh
        writeD64 (h16 ++ h16 ++ h16 ++ h16)
      else
        Arm64.applySimdResult s rd (Arm64.evalSimdModImmExt q op immb opc rn (s.readVReg128 rd))
  else
    let immhb := (immh ++ immb).toNat
    let esize := if immhb >= 64 then 64 else if immhb >= 32 then 32 else if immhb >= 16 then 16 else 8
    let shiftLeftAmt := immhb - esize
    let shiftRightAmt := 2 * esize - immhb
    let vn := s.readVReg128 rn
    if !op && opc == 0b01010#5 && !(immh.getLsbD 3 && !q) then
      let res := fastMapSimdLanes q esize vn (fun lane => lane <<< shiftLeftAmt)
      (s.writeVReg128 rd res).advancePC
    else if op && opc == 0b10100#5 && !immh.getLsbD 3 then
      let half : BitVec 64 := if q then vn.extractLsb' 64 64 else vn.truncate 64
      let dstEsize := 2 * esize
      let numLanes := 64 / esize
      let srcMask : BitVec 64 := (1#64 <<< esize) - 1#64
      let res : BitVec 128 :=
        fastRangeLoop 0 numLanes 0#128 fun i acc =>
          let lane64 := (half >>> (i * esize)) &&& srcMask
          let wide128 := (lane64.zeroExtend 128) <<< shiftLeftAmt
          acc ||| (wide128 <<< (i * dstEsize))
      (s.writeVReg128 rd res).advancePC
    else if op && opc == 0b00000#5 && !(immh.getLsbD 3 && !q) then
      let res := fastMapSimdLanes q esize vn (fun lane => lane >>> shiftRightAmt)
      (s.writeVReg128 rd res).advancePC
    else if op && (opc == 0b01000#5 || opc == 0b01010#5) && !(immh.getLsbD 3 && !q) then
      let isSli := opc == 0b01010#5
      let laneMask : BitVec 128 := (1#128 <<< esize) - 1#128
      let res := fastZipSimdLanes q esize vn (s.readVReg128 rd) (fun a d =>
        let m : BitVec 128 :=
          if isSli then (laneMask <<< shiftLeftAmt) &&& laneMask else laneMask >>> shiftRightAmt
        let sh := if isSli then (a <<< shiftLeftAmt) &&& laneMask else a >>> shiftRightAmt
        (d &&& ~~~m) ||| (sh &&& m))
      (s.writeVReg128 rd res).advancePC
    else
      Arm64.applySimdSatResult s rd
        (fastEvalSimdImmShiftNonZeroExt q op immh immb opc (s.readVReg128 rd) vn)
        (Arm64.evalSimdImmShiftNonZeroExtSatFlags q op immh immb opc vn)

theorem fastExecSimdImmShift_eq (q op : Bool) (immh : BitVec 4) (immb : BitVec 3)
    (opc rn rd : BitVec 5) (s : Arm64.State) :
    fastExecSimdImmShift q op immh immb opc rn rd s =
      Arm64.execInstPure (.simdImmShift q op immh immb opc rn rd) s := by
  unfold fastExecSimdImmShift Arm64.execInstPure
  simp only [fastMapSimdLanes_eq, fastZipSimdLanes_eq, fastRangeLoop_eq_forIn,
    fastEvalSimdImmShiftNonZeroExt_eq]
  rfl

/-- Kernel-reducible replacement for `Arm64.execInstPure (.simdInsDup ...)`. -/
@[expose] def fastExecSimdInsDup (q op : Bool) (imm5 : BitVec 5) (imm4 : BitVec 4)
    (rn rd : BitVec 5) (s : Arm64.State) : Arm64.State :=
  if (imm5.extractLsb' 0 4) == 0#4 then
    { s with status := .Exception s!"unsupported AdvSIMD: simdInsDup (q={if q then 1 else 0} op={if op then 1 else 0} imm5={imm5.toNat} imm4={imm4.toNat}) — architecturally UNDEFINED" }
  else
    let esize : Nat :=
      if (imm5.extractLsb' 0 1) == 1#1 then 8
      else if (imm5.extractLsb' 0 2) == 2#2 then 16
      else if (imm5.extractLsb' 0 3) == 4#3 then 32
      else 64
    let dstIdx : Nat :=
      if esize == 8 then imm5.toNat >>> 1
      else if esize == 16 then imm5.toNat >>> 2
      else if esize == 32 then imm5.toNat >>> 3
      else imm5.toNat >>> 4
    let mask : BitVec 128 := (1#128 <<< esize) - 1#128
    if !op && imm4 == 0b0001#4 && !(esize == 64 && !q) then
      let elem := ((s.readReg64 (Arm64.Reg.fromZRBits rn)).zeroExtend 128) &&& mask
      let res := fastMapSimdLanes q esize 0#128 (fun _ => elem)
      (s.writeVReg128 rd res).advancePC
    else if !op && imm4 == 0b0000#4 && !(esize == 64 && !q) then
      let elem := Arm64.getSimdLane (s.readVReg128 rn) esize dstIdx
      let res := fastMapSimdLanes q esize 0#128 (fun _ => elem)
      (s.writeVReg128 rd res).advancePC
    else if q && !op && imm4 == 0b0011#4 then
      let elem := ((s.readReg64 (Arm64.Reg.fromZRBits rn)).zeroExtend 128) &&& mask
      let old := s.readVReg128 rd
      let clearMask := ~~~(mask <<< (dstIdx * esize))
      let res := (old &&& clearMask) ||| (elem <<< (dstIdx * esize))
      (s.writeVReg128 rd res).advancePC
    else if !op && imm4 == 0b0111#4 && ((q && esize == 64) || (!q && esize < 64)) then
      let elem := (Arm64.getSimdLane (s.readVReg128 rn) esize dstIdx).truncate 64
      let w : Arm64.Width := if q then .W64 else .W32
      (s.writeReg w (Arm64.Reg.fromZRBits rd) elem).advancePC
    else if !op && imm4 == 0b0101#4 && ((q && esize < 64) || (!q && esize < 32)) then
      let elem := (Arm64.getSimdLane (s.readVReg128 rn) esize dstIdx).truncate 64
      let signExt :=
        if elem.getLsbD (esize - 1) then elem ||| ~~~((1#64 <<< esize) - 1#64) else elem
      let w : Arm64.Width := if q then .W64 else .W32
      (s.writeReg w (Arm64.Reg.fromZRBits rd) signExt).advancePC
    else if q && op then
      let srcIdx : Nat :=
        if esize == 8 then imm4.toNat
        else if esize == 16 then imm4.toNat >>> 1
        else if esize == 32 then imm4.toNat >>> 2
        else imm4.toNat >>> 3
      let elem := Arm64.getSimdLane (s.readVReg128 rn) esize srcIdx
      let old := s.readVReg128 rd
      let clearMask := ~~~(mask <<< (dstIdx * esize))
      let res := (old &&& clearMask) ||| (elem <<< (dstIdx * esize))
      (s.writeVReg128 rd res).advancePC
    else
      { s with status := .Exception s!"unsupported AdvSIMD: simdInsDup (q={if q then 1 else 0} op={if op then 1 else 0} imm5={imm5.toNat} imm4={imm4.toNat}) — architecturally UNDEFINED" }

theorem fastExecSimdInsDup_eq (q op : Bool) (imm5 : BitVec 5) (imm4 : BitVec 4)
    (rn rd : BitVec 5) (s : Arm64.State) :
    fastExecSimdInsDup q op imm5 imm4 rn rd s =
      Arm64.execInstPure (.simdInsDup q op imm5 imm4 rn rd) s := by
  unfold fastExecSimdInsDup Arm64.execInstPure
  simp only [fastMapSimdLanes_eq]

/-- Kernel-reducible replacement for `Arm64.execInstPure (.simdThreeSame ...)`. -/
@[expose] def fastExecSimdThreeSame (q u : Bool) (size : BitVec 2) (rm opcode rn rd : BitVec 5)
    (s : Arm64.State) : Arm64.State :=
  let vn := s.readVReg128 rn
  let vm := s.readVReg128 rm
  let esize := 8 <<< size.toNat
  let laneMask : BitVec 128 := (1#128 <<< esize) - 1#128
  let truncQ (v : BitVec 128) : BitVec 128 := if q then v else (v.truncate 64).zeroExtend 128
  if opcode == 0b00011#5 then
    match u, size with
    | false, 0b00#2 => (s.writeVReg128 rd (truncQ (vn &&& vm))).advancePC
    | false, 0b01#2 => (s.writeVReg128 rd (truncQ (vn &&& ~~~vm))).advancePC
    | false, 0b10#2 => (s.writeVReg128 rd (truncQ (vn ||| vm))).advancePC
    | false, 0b11#2 => (s.writeVReg128 rd (truncQ (vn ||| ~~~vm))).advancePC
    | true,  0b00#2 => (s.writeVReg128 rd (truncQ (vn ^^^ vm))).advancePC
    | true,  0b01#2 => (s.writeVReg128 rd (truncQ (((vn ^^^ vm) &&& s.readVReg128 rd) ^^^ vm))).advancePC
    | _, _ =>
      Arm64.applySimdSatResult s rd
        (fastEvalSimdThreeSameExt q u size opcode (s.readVReg128 rd) vn vm)
        (Arm64.evalSimdThreeSameExtSatFlags q u size opcode vn vm)
  else if size == 0b11#2 && !q then
    Arm64.applySimdSatResult s rd
      (fastEvalSimdThreeSameExt q u size opcode (s.readVReg128 rd) vn vm)
      (Arm64.evalSimdThreeSameExtSatFlags q u size opcode vn vm)
  else if opcode == 0b10000#5 then
    let res := fastZipSimdLanes q esize vn vm (fun a b => if u then a - b else a + b)
    (s.writeVReg128 rd res).advancePC
  else if opcode == 0b10001#5 then
    let res := fastZipSimdLanes q esize vn vm (fun a b =>
      let cond := if u then a == b else (a &&& b) != 0#128
      if cond then laneMask else 0#128)
    (s.writeVReg128 rd res).advancePC
  else if opcode == 0b00111#5 then
    let res := fastZipSimdLanes q esize vn vm (fun a b =>
      let cond :=
        if u then BitVec.ule b a
        else
          let signBit := 1#128 <<< (esize - 1)
          BitVec.ule (b ^^^ signBit) (a ^^^ signBit)
      if cond then laneMask else 0#128)
    (s.writeVReg128 rd res).advancePC
  else if opcode == 0b00110#5 then
    let res := fastZipSimdLanes q esize vn vm (fun a b =>
      let cond :=
        if u then BitVec.ult b a
        else
          let signBit := 1#128 <<< (esize - 1)
          BitVec.ult (b ^^^ signBit) (a ^^^ signBit)
      if cond then laneMask else 0#128)
    (s.writeVReg128 rd res).advancePC
  else if opcode == 0b01000#5 then
    let res := fastZipSimdLanes q esize vn vm (fun a b =>
      let shByte : BitVec 8 := b.truncate 8
      let shInt : Int := shByte.toInt
      if shInt >= 0 then
        let amt := shInt.toNat
        if amt >= esize then 0#128 else (a <<< amt) &&& laneMask
      else
        let amt := (-shInt).toNat
        if u || !a.getLsbD (esize - 1) then
          if amt >= esize then 0#128 else a >>> amt
        else
          if amt >= esize then laneMask
          else ((a >>> amt) ||| (laneMask <<< (esize - amt))) &&& laneMask)
    (s.writeVReg128 rd res).advancePC
  else if !u && opcode == 0b10111#5 then
    let elems := (if q then 128 else 64) / esize
    let half := elems / 2
    let pairLane (i : Nat) : BitVec 128 :=
      let src := if i < half then vn else vm
      let j := if i < half then i else i - half
      (Arm64.getSimdLane src esize (2 * j) + Arm64.getSimdLane src esize (2 * j + 1)) &&& laneMask
    let res : BitVec 128 :=
      fastRangeLoop 0 elems 0#128 fun i acc =>
        acc ||| (pairLane i <<< (i * esize))
    (s.writeVReg128 rd res).advancePC
  else
    Arm64.applySimdSatResult s rd
      (fastEvalSimdThreeSameExt q u size opcode (s.readVReg128 rd) vn vm)
      (Arm64.evalSimdThreeSameExtSatFlags q u size opcode vn vm)

theorem fastExecSimdThreeSame_eq (q u : Bool) (size : BitVec 2) (rm opcode rn rd : BitVec 5)
    (s : Arm64.State) :
    fastExecSimdThreeSame q u size rm opcode rn rd s =
      Arm64.execInstPure (.simdThreeSame q u size rm opcode rn rd) s := by
  unfold fastExecSimdThreeSame Arm64.execInstPure
  simp only [fastZipSimdLanes_eq, fastRangeLoop_eq_forIn, fastEvalSimdThreeSameExt_eq]
  rfl

/-- Kernel-reducible replacement for `Arm64.execInstPure (.simdTwoRegMisc ...)`. -/
@[expose] def fastExecSimdTwoRegMisc (q u : Bool) (size : BitVec 2) (opcode rn rd : BitVec 5)
    (s : Arm64.State) : Arm64.State :=
  let vn := s.readVReg128 rn
  let esize := 8 <<< size.toNat
  let laneMask : BitVec 128 := (1#128 <<< esize) - 1#128
  if !u && opcode == 0b00000#5 && size != 0b11#2 then
    let subLanes := 64 / esize
    let revDword (d : BitVec 64) : BitVec 64 :=
      let m64 : BitVec 64 := (1#64 <<< esize) - 1#64
      fastRangeLoop 0 subLanes 0#64 fun i acc =>
        let elem := (d >>> (i * esize)) &&& m64
        acc ||| (elem <<< ((subLanes - 1 - i) * esize))
    let lo := revDword (vn.truncate 64)
    let hi := if q then revDword (vn.extractLsb' 64 64) else 0#64
    (s.writeVReg128 rd (hi ++ lo)).advancePC
  else if u && opcode == 0b00000#5 && size.toNat < 2 then
    let subLanes := 32 / esize
    let revWord (w : BitVec 32) : BitVec 32 :=
      let m32 : BitVec 64 := (1#64 <<< esize) - 1#64
      fastRangeLoop 0 subLanes 0#32 fun i acc =>
        let elem := (w >>> (i * esize)) &&& (m32.truncate 32)
        acc ||| (elem <<< ((subLanes - 1 - i) * esize))
    let w0 := revWord (vn.extractLsb' 0 32)
    let w1 := revWord (vn.extractLsb' 32 32)
    let w2 := if q then revWord (vn.extractLsb' 64 32) else 0#32
    let w3 := if q then revWord (vn.extractLsb' 96 32) else 0#32
    (s.writeVReg128 rd (w3 ++ w2 ++ w1 ++ w0)).advancePC
  else if !u && opcode == 0b01000#5 && !(size == 0b11#2 && !q) then
    let res := fastMapSimdLanes q esize vn (fun a => if !a.getLsbD (esize - 1) && a != 0#128 then laneMask else 0#128)
    (s.writeVReg128 rd res).advancePC
  else if u && opcode == 0b01000#5 && !(size == 0b11#2 && !q) then
    let res := fastMapSimdLanes q esize vn (fun a => if !a.getLsbD (esize - 1) then laneMask else 0#128)
    (s.writeVReg128 rd res).advancePC
  else if !u && opcode == 0b01001#5 && !(size == 0b11#2 && !q) then
    let res := fastMapSimdLanes q esize vn (fun a => if a == 0#128 then laneMask else 0#128)
    (s.writeVReg128 rd res).advancePC
  else if u && opcode == 0b01001#5 && !(size == 0b11#2 && !q) then
    let res := fastMapSimdLanes q esize vn (fun a => if a.getLsbD (esize - 1) || a == 0#128 then laneMask else 0#128)
    (s.writeVReg128 rd res).advancePC
  else if !u && opcode == 0b01010#5 && !(size == 0b11#2 && !q) then
    let res := fastMapSimdLanes q esize vn (fun a => if a.getLsbD (esize - 1) then laneMask else 0#128)
    (s.writeVReg128 rd res).advancePC
  else if u && opcode == 0b00101#5 && size == 0b00#2 then
    let raw := ~~~vn
    let res := if q then raw else (raw.truncate 64).zeroExtend 128
    (s.writeVReg128 rd res).advancePC
  else if !u && opcode == 0b00101#5 && size == 0b00#2 then
    let res := fastMapSimdLanes q 8 vn (fun a =>
      BitVec.ofNat 128 ((List.range 8).countP (fun i => a.getLsbD i)))
    (s.writeVReg128 rd res).advancePC
  else
    let vd := s.readVReg128 rd
    Arm64.applySimdSatResult s rd
      (fastEvalSimdTwoRegMiscExt q u size opcode vd vn)
      (Arm64.evalSimdTwoRegMiscExtSatFlags q u size opcode vd vn)

theorem fastExecSimdTwoRegMisc_eq (q u : Bool) (size : BitVec 2) (opcode rn rd : BitVec 5)
    (s : Arm64.State) :
    fastExecSimdTwoRegMisc q u size opcode rn rd s =
      Arm64.execInstPure (.simdTwoRegMisc q u size opcode rn rd) s := by
  unfold fastExecSimdTwoRegMisc Arm64.execInstPure
  simp only [fastRangeLoop_eq_forIn, fastMapSimdLanes_eq, fastEvalSimdTwoRegMiscExt_eq]
  rfl

/-- Kernel-reducible replacement for `Arm64.execInstPure (.simdAcrossLanes ...)`. -/
@[expose] def fastExecSimdAcrossLanes (q u : Bool) (size : BitVec 2) (opcode rn rd : BitVec 5)
    (s : Arm64.State) : Arm64.State :=
  let vn := s.readVReg128 rn
  let esize := 8 <<< size.toNat
  let numLanes := (if q then 128 else 64) / esize
  let mask : BitVec 128 := (1#128 <<< esize) - 1#128
  if u && opcode == 0b01010#5 && !(size == 0b10#2 && !q) && size != 0b11#2 then
    let maxVal : BitVec 128 :=
      fastRangeLoop 0 numLanes 0#128 fun i cur =>
        let lane := (vn >>> (i * esize)) &&& mask
        if BitVec.ult cur lane then lane else cur
    (s.writeVReg128 rd maxVal).advancePC
  else if opcode == 0b01100#5 || opcode == 0b11100#5 || opcode == 0b01111#5 || opcode == 0b11111#5 then
    let mnem :=
      if opcode == 0b01100#5 then (if size.getLsbD 1 then "FMINNMV" else "FMAXNMV")
      else if opcode == 0b01111#5 then (if size.getLsbD 1 then "FMINV" else "FMAXV")
      else "vector-FP across-lanes"
    { s with status := .Exception s!"unsupported AdvSIMD: simdAcrossLanes vector-FP {mnem} (q={if q then 1 else 0} u={if u then 1 else 0} size={size.toNat} opcode={opcode.toNat}) — vector FP not modeled in Arm64/Trusted/ISA" }
  else if (size == 0b10#2 && !q) || size == 0b11#2 then
    { s with status := .Exception s!"unsupported AdvSIMD: simdAcrossLanes (q={if q then 1 else 0} u={if u then 1 else 0} size={size.toNat} opcode={opcode.toNat}) — architecturally UNDEFINED" }
  else if opcode == 0b00011#5 || (!u && opcode == 0b11011#5) then
    let long := opcode == 0b00011#5
    let outBits := if long then 2 * esize else esize
    let outMask : BitVec 128 := (1#128 <<< outBits) - 1#128
    let signBit : BitVec 128 := 1#128 <<< (esize - 1)
    let total : BitVec 128 :=
      fastRangeLoop 0 numLanes 0#128 fun i acc =>
        let lane := (vn >>> (i * esize)) &&& mask
        let ext := if long && !u && (lane &&& signBit) != 0#128 then lane ||| ~~~mask else lane
        acc + ext
    (s.writeVReg128 rd (total &&& outMask)).advancePC
  else if opcode == 0b01010#5 || opcode == 0b11010#5 then
    let isMin := opcode == 0b11010#5
    let signBit : BitVec 128 := 1#128 <<< (esize - 1)
    let key (x : BitVec 128) : BitVec 128 := if u then x else x ^^^ signBit
    let best : BitVec 128 :=
      fastRangeLoop 1 numLanes (vn &&& mask) fun i cur =>
        let lane := (vn >>> (i * esize)) &&& mask
        let better := if isMin then BitVec.ult (key lane) (key cur) else BitVec.ult (key cur) (key lane)
        if better then lane else cur
    (s.writeVReg128 rd best).advancePC
  else
    { s with status := .Exception s!"unsupported AdvSIMD: simdAcrossLanes (q={if q then 1 else 0} u={if u then 1 else 0} size={size.toNat} opcode={opcode.toNat}) — architecturally UNDEFINED" }

theorem fastExecSimdAcrossLanes_eq (q u : Bool) (size : BitVec 2) (opcode rn rd : BitVec 5)
    (s : Arm64.State) :
    fastExecSimdAcrossLanes q u size opcode rn rd s =
      Arm64.execInstPure (.simdAcrossLanes q u size opcode rn rd) s := by
  unfold fastExecSimdAcrossLanes Arm64.execInstPure
  simp only [fastRangeLoop_eq_forIn, pure_yield_ite]
  rfl

/-- Kernel-reducible replacement for `Arm64.execInstPure (.simdPermute ...)`. -/
@[expose] def fastExecSimdPermute (q : Bool) (size : BitVec 2) (rm : BitVec 5) (opcode : BitVec 3)
    (rn rd : BitVec 5) (s : Arm64.State) : Arm64.State :=
  if (opcode == 0b001#3 || opcode == 0b101#3 || opcode == 0b011#3 || opcode == 0b111#3) &&
      !(size == 0b11#2 && !q) then
    let vn := s.readVReg128 rn
    let vm := s.readVReg128 rm
    let esize := 8 <<< size.toNat
    let numLanes := (if q then 128 else 64) / esize
    let halfLanes := numLanes / 2
    let res : BitVec 128 :=
      if opcode == 0b001#3 then
        fastRangeLoop 0 halfLanes 0#128 fun i acc =>
          let e0 := Arm64.getSimdLane vn esize (2 * i)
          let e1 := Arm64.getSimdLane vm esize (2 * i)
          (acc ||| (e0 <<< (i * esize))) ||| (e1 <<< ((halfLanes + i) * esize))
      else if opcode == 0b101#3 then
        fastRangeLoop 0 halfLanes 0#128 fun i acc =>
          let e0 := Arm64.getSimdLane vn esize (2 * i + 1)
          let e1 := Arm64.getSimdLane vm esize (2 * i + 1)
          (acc ||| (e0 <<< (i * esize))) ||| (e1 <<< ((halfLanes + i) * esize))
      else if opcode == 0b011#3 then
        fastRangeLoop 0 halfLanes 0#128 fun i acc =>
          let e0 := Arm64.getSimdLane vn esize i
          let e1 := Arm64.getSimdLane vm esize i
          (acc ||| (e0 <<< ((2 * i) * esize))) ||| (e1 <<< ((2 * i + 1) * esize))
      else
        fastRangeLoop 0 halfLanes 0#128 fun i acc =>
          let e0 := Arm64.getSimdLane vn esize (halfLanes + i)
          let e1 := Arm64.getSimdLane vm esize (halfLanes + i)
          (acc ||| (e0 <<< ((2 * i) * esize))) ||| (e1 <<< ((2 * i + 1) * esize))
    (s.writeVReg128 rd res).advancePC
  else if (opcode == 0b010#3 || opcode == 0b110#3) && !(size == 0b11#2 && !q) then
    let vn := s.readVReg128 rn
    let vm := s.readVReg128 rm
    let esize := 8 <<< size.toNat
    let pairs := ((if q then 128 else 64) / esize) / 2
    let part := if opcode == 0b110#3 then 1 else 0
    let res : BitVec 128 :=
      fastRangeLoop 0 pairs 0#128 fun p acc =>
        (acc ||| (Arm64.getSimdLane vn esize (2 * p + part) <<< ((2 * p) * esize))) |||
          (Arm64.getSimdLane vm esize (2 * p + part) <<< ((2 * p + 1) * esize))
    (s.writeVReg128 rd res).advancePC
  else
    { s with status := .Exception s!"unsupported AdvSIMD: simdPermute (q={if q then 1 else 0} size={size.toNat} opcode={opcode.toNat}) — architecturally UNDEFINED" }

theorem fastExecSimdPermute_eq (q : Bool) (size : BitVec 2) (rm : BitVec 5) (opcode : BitVec 3)
    (rn rd : BitVec 5) (s : Arm64.State) :
    fastExecSimdPermute q size rm opcode rn rd s =
      Arm64.execInstPure (.simdPermute q size rm opcode rn rd) s := by
  unfold fastExecSimdPermute Arm64.execInstPure
  by_cases h1 : (opcode == 0b001#3) = true
  · simp only [h1, ↓reduceIte, fastRangeLoop_eq_forIn]; rfl
  · by_cases h2 : (opcode == 0b101#3) = true
    · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, fastRangeLoop_eq_forIn]; rfl
    · by_cases h3 : (opcode == 0b011#3) = true
      · simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte, fastRangeLoop_eq_forIn]; rfl
      · simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte, fastRangeLoop_eq_forIn]; rfl

/-- Kernel-reducible replacement for `Arm64.execInstPure (.simdTbl ...)`. -/
@[expose] def fastExecSimdTbl (q : Bool) (rm : BitVec 5) (len : BitVec 2) (isTbx : Bool)
    (rn rd : BitVec 5) (s : Arm64.State) : Arm64.State :=
  let nTbl := len.toNat + 1
  let tblByte (i : Nat) : BitVec 128 :=
    ((s.readVReg128 (rn + BitVec.ofNat 5 (i / 16))) >>> ((i % 16) * 8)) &&& 0xff#128
  let idxV := s.readVReg128 rm
  let vd := s.readVReg128 rd
  let elems := if q then 16 else 8
  let res : BitVec 128 :=
    fastRangeLoop 0 elems 0#128 fun i acc =>
      let idx := ((idxV >>> (i * 8)) &&& 0xff#128).toNat
      let b : BitVec 128 :=
        if idx < 16 * nTbl then tblByte idx
        else if isTbx then (vd >>> (i * 8)) &&& 0xff#128 else 0#128
      acc ||| (b <<< (i * 8))
  (s.writeVReg128 rd res).advancePC

theorem fastExecSimdTbl_eq (q : Bool) (rm : BitVec 5) (len : BitVec 2) (isTbx : Bool)
    (rn rd : BitVec 5) (s : Arm64.State) :
    fastExecSimdTbl q rm len isTbx rn rd s =
      Arm64.execInstPure (.simdTbl q rm len isTbx rn rd) s := by
  unfold fastExecSimdTbl Arm64.execInstPure
  simp only [fastRangeLoop_eq_forIn]
  rfl

/-- Kernel-reducible replacement for `Arm64.execInstPure (.simdLd1r ...)`. -/
@[expose] def fastExecSimdLd1r (q : Bool) (size : BitVec 2) (rn : Arm64.Reg) (postIdx : Bool)
    (rm vt : BitVec 5) (s : Arm64.State) : Arm64.State :=
  if !Arm64.checkRegSPAligned s rn then
    s.setStatus (.Exception "SP alignment fault")
  else
    let msz := Arm64.MemWidth.ofBits size
    let ea := s.readReg64 rn
    if !s.mem.canRead ea msz.bytes then
      s.setStatus (.Exception "permission fault")
    else
      let elem := (s.mem.readSized msz false ea).zeroExtend 128
      let res := fastMapSimdLanes q (msz.bytes * 8) 0#128 (fun _ => elem)
      let s1 := s.writeVReg128 vt res
      if postIdx then
        let inc := if rm == 31#5 then BitVec.ofNat 64 msz.bytes else s.readReg64 (Arm64.Reg.fromZRBits rm)
        (s1.writeReg64 rn (ea + inc)).advancePC
      else s1.advancePC

theorem fastExecSimdLd1r_eq (q : Bool) (size : BitVec 2) (rn : Arm64.Reg) (postIdx : Bool)
    (rm vt : BitVec 5) (s : Arm64.State) :
    fastExecSimdLd1r q size rn postIdx rm vt s =
      Arm64.execInstPure (.simdLd1r q size rn postIdx rm vt) s := by
  unfold fastExecSimdLd1r Arm64.execInstPure
  simp only [fastMapSimdLanes_eq]

/-! ## 7. Unified `module`-Reducible `Arm64.execInstPure` Dispatcher -/

/-- Drop-in `module`-reducible replacement for `Arm64.execInstPure` on `Arm64.State`.
    Handles all 12 `Arm64.Instr` constructors whose `Arm64.execInstPure` branch transitively
    reaches `Std.Legacy.Range.forIn'` (`dataProc1`, `crc32`, `aes`, `simdImmShift`, `simdInsDup`,
    `simdThreeSame`, `simdTwoRegMisc`, `simdAcrossLanes`, `simdPermute`, `simdTbl`, `simdLd1r`,
    `simdScalar`) without any range loops, and delegates all remaining constructors directly to
    `Arm64.execInstPure`. -/
@[expose] def fastExecInstPure (inst : Arm64.Instr) (s : Arm64.State) : Arm64.State :=
  match inst with
  | .dataProc1 w op rd rn =>
    fastExecDataProc1 w op rd rn s
  | .crc32 c sz rd rn rm =>
    (s.writeReg32 rd (fastEvalCrc32 c sz (s.readReg32 rn) (s.readReg64 rm))).advancePC
  | .aes op vd vn =>
    let res := fastEvalAesOp op (s.readVReg128 vd) (s.readVReg128 vn)
    (s.writeVReg128 vd res).advancePC
  | .simdImmShift q op immh immb opc rn rd =>
    fastExecSimdImmShift q op immh immb opc rn rd s
  | .simdInsDup q op imm5 imm4 rn rd =>
    fastExecSimdInsDup q op imm5 imm4 rn rd s
  | .simdThreeSame q u size rm opcode rn rd =>
    fastExecSimdThreeSame q u size rm opcode rn rd s
  | .simdTwoRegMisc q u size opcode rn rd =>
    fastExecSimdTwoRegMisc q u size opcode rn rd s
  | .simdAcrossLanes q u size opcode rn rd =>
    fastExecSimdAcrossLanes q u size opcode rn rd s
  | .simdPermute q size rm opcode rn rd =>
    fastExecSimdPermute q size rm opcode rn rd s
  | .simdTbl q rm len isTbx rn rd =>
    fastExecSimdTbl q rm len isTbx rn rd s
  | .simdLd1r q size rn postIdx rm vt =>
    fastExecSimdLd1r q size rn postIdx rm vt s
  | .simdScalar op =>
    let (rm, rn, rd) := op.regs
    let (res, flags) := fastEvalSimdScalar op (s.readVReg128 rd) (s.readVReg128 rn) (s.readVReg128 rm)
    Arm64.applySimdSatResult s rd res flags
  | _ =>
    Arm64.execInstPure inst s

theorem fastExecInstPure_eq (inst : Arm64.Instr) (s : Arm64.State) :
    fastExecInstPure inst s = Arm64.execInstPure inst s := by
  cases inst with
  | dataProc1 w op rd rn =>
    exact fastExecDataProc1_eq w op rd rn s
  | crc32 c sz rd rn rm =>
    simp only [fastExecInstPure, Arm64.execInstPure, fastEvalCrc32_eq]
  | aes op vd vn =>
    simp only [fastExecInstPure, Arm64.execInstPure, fastEvalAesOp_eq]
  | simdImmShift q op immh immb opc rn rd =>
    exact fastExecSimdImmShift_eq q op immh immb opc rn rd s
  | simdInsDup q op imm5 imm4 rn rd =>
    exact fastExecSimdInsDup_eq q op imm5 imm4 rn rd s
  | simdThreeSame q u size rm opcode rn rd =>
    exact fastExecSimdThreeSame_eq q u size rm opcode rn rd s
  | simdTwoRegMisc q u size opcode rn rd =>
    exact fastExecSimdTwoRegMisc_eq q u size opcode rn rd s
  | simdAcrossLanes q u size opcode rn rd =>
    exact fastExecSimdAcrossLanes_eq q u size opcode rn rd s
  | simdPermute q size rm opcode rn rd =>
    exact fastExecSimdPermute_eq q size rm opcode rn rd s
  | simdTbl q rm len isTbx rn rd =>
    exact fastExecSimdTbl_eq q rm len isTbx rn rd s
  | simdLd1r q size rn postIdx rm vt =>
    exact fastExecSimdLd1r_eq q size rn postIdx rm vt s
  | simdScalar op =>
    simp only [fastExecInstPure, Arm64.execInstPure, fastEvalSimdScalar_eq]
  | _ =>
    rfl

end ProofLib.Arm64.FastExec
