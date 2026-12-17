/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V4.Upper
public import ProofLib.Core.V4.Tactics
public import VerifiedLibraries.RustStd.Proofs.CcTable
public import VerifiedLibraries.RustStd.Proofs.ShallowHelpers
public import VerifiedLibraries.RustStd.Proofs.Pure.Float.Dec2FltModel
public import VerifiedLibraries.RustStd.Proofs.Float.Dec2FltBase
public import VerifiedLibraries.RustStd.Proofs.Float.Dec2FltV4
public import VerifiedLibraries.RustStd.Proofs.Float.Dec2FltV4Ops
public import VerifiedLibraries.RustStd.Proofs.Float.Dec2FltParseNumV4
public import VerifiedLibraries.RustStd.Proofs.Float.Dec2FltParseNumTailV4

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open ProofLib.V4 ProofLib.V4.Shallow ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open VerifiedLibraries.RustStd.Pure.Float.Dec2Flt

/-! ## 1. Pure BitVec & SWAR Helpers -/

private theorem pn_bv8_or20_eq65_iff (b : BitVec 8) :
    ((BitVec.zeroExtend 32 b ||| 0x20#32) == 0x65#32) = ((b ||| 0x20#8) == 0x65#8) := by
  revert b; decide

private theorem bv64_add_neg (x : BitVec 64) : x + -x = 0#64 := by bv_omega

private theorem pn_bv8_sub48_ule9_iff (s : BitVec 8) :
    decide ((BitVec.zeroExtend 32 s - 0x30#32).toNat ≤ (9#32 : BitVec 32).toNat) =
      isAsciiDigitB s := by
  revert s; decide

private def pnExpOpt (afterFrac : List (BitVec 8)) : Option (BitVec 64) :=
  match afterFrac with
  | [] => some 0#64
  | b :: rest =>
    if (b ||| 0x20#8) == 0x65#8 then
      match rest with
      | [] => none
      | s :: rest2 =>
        if s == 0x2d#8 || s == 0x2b#8 then
          match rest2 with
          | [] => none
          | d0 :: _ =>
            if !isAsciiDigitB d0 then none
            else
              let (acc, remExp) := parseSatExpDigits rest2 0
              if remExp.isEmpty then
                let v := BitVec.ofNat 64 acc
                some (if s == 0x2d#8 then -v else v)
              else none
        else
          if !isAsciiDigitB s then none
          else
            let (acc, remExp) := parseSatExpDigits rest 0
            if remExp.isEmpty then some (BitVec.ofNat 64 acc)
            else none
    else none

private def pnResFromExp (bs intBytes fracBytes : List (BitVec 8)) (mant : BitVec 64)
    (expOpt : Option (BitVec 64)) : Option PureNumber :=
  let digitCount := intBytes.length + fracBytes.length
  match expOpt with
  | none => none
  | some sciExp =>
    if digitCount < 20 then
      some ⟨sciExp - BitVec.ofNat 64 fracBytes.length, mant, false⟩
    else
      let (lzDot, _) := spanBytes (fun b => b == 0x2e#8 || b == 0x30#8) bs
      let leadingZeros := (lzDot.filter (· == 0x30#8)).length
      if digitCount - leadingZeros ≤ 19 then
        some ⟨sciExp - BitVec.ofNat 64 fracBytes.length, mant, false⟩
      else
        let (mInt, cInt) := parseCappedDigits intBytes 0
        if mInt > 999999999999999999 then
          some ⟨BitVec.ofNat 64 (intBytes.length - cInt) + sciExp, BitVec.ofNat 64 mInt, true⟩
        else
          let (mFrac, cFrac) := parseCappedDigits fracBytes mInt
          some ⟨(-BitVec.ofNat 64 cFrac) + sciExp, BitVec.ofNat 64 mFrac, true⟩

private theorem pn_pureParseNumber_dot {bs intBytes afterInt afterDot fracBytes afterFrac : List (BitVec 8)}
    (hsp : spanBytes isAsciiDigitB bs = (intBytes, afterInt))
    (hai : afterInt = 0x2e#8 :: afterDot)
    (hspf : spanBytes isAsciiDigitB afterDot = (fracBytes, afterFrac)) :
    pureParseNumber bs =
      if intBytes.length + fracBytes.length == 0 then none
      else pnResFromExp bs intBytes fracBytes (foldDigits64 0#64 (intBytes ++ fracBytes)) (pnExpOpt afterFrac) := by
  simp only [pureParseNumber, pnResFromExp, pnExpOpt, hsp, hai, hspf]
  rfl

private theorem pn_pureParseNumber_nodot {bs intBytes afterInt : List (BitVec 8)}
    {b0 : BitVec 8} {afterRest : List (BitVec 8)}
    (hsp : spanBytes isAsciiDigitB bs = (intBytes, afterInt))
    (hai : afterInt = b0 :: afterRest)
    (hne : b0 ≠ 0x2e#8) :
    pureParseNumber bs =
      if intBytes.length == 0 then none
      else pnResFromExp bs intBytes [] (foldDigits64 0#64 intBytes) (pnExpOpt afterInt) := by
  simp only [pureParseNumber, pnResFromExp, pnExpOpt, hsp, hai]
  split
  · next _ h => injection h with h1 _; exact absurd h1 hne
  · simp only [List.length_nil, Nat.add_zero, List.append_nil]; rfl

private theorem pn_bv64_slt_65536_iff (n : Nat) (hn : n < 655360) :
    BitVec.slt (BitVec.ofNat 64 n) 0x10000#64 = decide (n < 0x10000) := by
  rw [BitVec.slt_eq_decide]
  have h1 : (BitVec.ofNat 64 n).toInt = (n : Int) := by
    rw [← BitVec.ofInt_natCast, BitVec.toInt_ofInt]
    have hlo : -(2 ^ 63 : Int) ≤ (n : Int) := by omega
    have hhi : (n : Int) < 2 ^ 63 := by omega
    rw [Int.bmod_eq_of_le (by simp) (by simpa using hhi)]
  rw [h1, show (0x10000#64 : BitVec 64).toInt = 65536 from rfl]
  by_cases h : n < 65536 <;> simp [h] <;> omega

private theorem pn_bv64_slt_9_iff (n : Nat) (hn : n < 2 ^ 62) :
    BitVec.slt (BitVec.ofNat 64 n) 9#64 = decide (n < 9) := by
  rw [BitVec.slt_eq_decide]
  have h1 : (BitVec.ofNat 64 n).toInt = (n : Int) := by
    rw [← BitVec.ofInt_natCast, BitVec.toInt_ofInt]
    have hlo : -(2 ^ 63 : Int) ≤ (n : Int) := by omega
    have hhi : (n : Int) < 2 ^ 63 := by omega
    rw [Int.bmod_eq_of_le (by simp) (by simpa using hhi)]
  rw [h1, show (9#64 : BitVec 64).toInt = 9 from rfl]
  by_cases h : n < 9 <;> simp [h] <;> omega

private theorem pn_bv64_sub2_of_ge2 {n : Nat} (h2 : 2 ≤ n) (hlt : n < 2 ^ 64) :
    BitVec.ofNat 64 n - 2#64 = BitVec.ofNat 64 (n - 2) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega : n - 2 < 2 ^ 64)]
  have hlt' : n < 18446744073709551616 := hlt
  change (18446744073709551616 - 2 + n) % 18446744073709551616 = n - 2
  omega

private theorem pn_bv64_sub8_of_ge8 {n : Nat} (h8 : 8 ≤ n) (hlt : n < 2 ^ 64) :
    BitVec.ofNat 64 n - 8#64 = BitVec.ofNat 64 (n - 8) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega : n - 8 < 2 ^ 64)]
  have hlt' : n < 18446744073709551616 := hlt
  change (18446744073709551616 - 8 + n) % 18446744073709551616 = n - 8
  omega

private theorem pn_bv64_ugt7_iff (n : Nat) (hn : n < 2 ^ 64) :
    BitVec.ult 7#64 (BitVec.ofNat 64 n) = decide (8 ≤ n) := by
  rw [BitVec.ult_eq_decide]
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, show (7#64 : BitVec 64).toNat = 7 from rfl]
  by_cases h : 8 ≤ n <;> simp [h] <;> omega

private theorem pn_bv64_not_add_sub {remLen idx : Nat} (hle : idx + 1 ≤ remLen) (hlt : remLen < 2 ^ 64) :
    ~~~BitVec.ofNat 64 idx + BitVec.ofNat 64 remLen = BitVec.ofNat 64 (remLen - idx - 1) := by
  have hnot : ~~~BitVec.ofNat 64 idx = -(BitVec.ofNat 64 idx + 1#64) := by bv_omega
  rw [hnot]
  apply BitVec.eq_of_toNat_eq
  have h1 : (-(BitVec.ofNat 64 idx + 1#64) + BitVec.ofNat 64 remLen) =
      BitVec.ofNat 64 remLen - BitVec.ofNat 64 (idx + 1) := by
    rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]; bv_omega
  rw [h1]
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega : idx + 1 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : remLen - idx - 1 < 2 ^ 64)]
  have hlt' : remLen < 18446744073709551616 := hlt
  omega

private theorem pn_bv64_val_select_w64 (c : Bool) (a b : BitVec 64) :
    (if (if c = true then Val.int .w64 a else Val.int .w64 b).ty = .int .w64
     then (if c = true then Val.int .w64 a else Val.int .w64 b)
     else Val.default (.int .w64)) = Val.int .w64 (if c = true then a else b) := by
  cases c <;> simp [Val.ty]

private theorem pn_bv64_val_select_w32 (c : Bool) (a b : BitVec 32) :
    (if (if c = true then Val.int .w32 a else Val.int .w32 b).ty = .int .w32
     then (if c = true then Val.int .w32 a else Val.int .w32 b)
     else Val.default (.int .w32)) = Val.int .w32 (if c = true then a else b) := by
  cases c <;> simp [Val.ty]

private theorem pn_list_len8_exists {α : Type} {xs : List α} (h : 8 ≤ xs.length) :
    ∃ b0 b1 b2 b3 b4 b5 b6 b7 rest, xs = b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest := by
  rcases xs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, rest⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals simp at h
  exact ⟨b0, b1, b2, b3, b4, b5, b6, b7, rest, rfl⟩

theorem pn_swar_bne_false (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8)
    (d0 : isAsciiDigitB b0 = true) (d1 : isAsciiDigitB b1 = true)
    (d2 : isAsciiDigitB b2 = true) (d3 : isAsciiDigitB b3 = true)
    (d4 : isAsciiDigitB b4 = true) (d5 : isAsciiDigitB b5 = true)
    (d6 : isAsciiDigitB b6 = true) (d7 : isAsciiDigitB b7 = true) :
    let w := Arm64.word64OfBytesLE [b0, b1, b2, b3, b4, b5, b6, b7] 0
    (!((((w + 0x4646464646464646#64) ||| (w + 0xcfcfcfcfcfcfcfd0#64)) &&&
        0x8080808080808080#64) == 0#64)) = false := by
  intro w
  have hz : (((w + 0x4646464646464646#64) ||| (w + 0xcfcfcfcfcfcfcfd0#64)) &&&
      0x8080808080808080#64) = 0#64 :=
    (swar8_all_digits_iff b0 b1 b2 b3 b4 b5 b6 b7).mpr ⟨d0, d1, d2, d3, d4, d5, d6, d7⟩
  rw [hz]; rfl

theorem pn_swar_bne_true (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8)
    (hnot : ¬(isAsciiDigitB b0 = true ∧ isAsciiDigitB b1 = true ∧ isAsciiDigitB b2 = true ∧
              isAsciiDigitB b3 = true ∧ isAsciiDigitB b4 = true ∧ isAsciiDigitB b5 = true ∧
              isAsciiDigitB b6 = true ∧ isAsciiDigitB b7 = true)) :
    let w := Arm64.word64OfBytesLE [b0, b1, b2, b3, b4, b5, b6, b7] 0
    (!((((w + 0x4646464646464646#64) ||| (w + 0xcfcfcfcfcfcfcfd0#64)) &&&
        0x8080808080808080#64) == 0#64)) = true := by
  intro w
  have hne : (((w + 0x4646464646464646#64) ||| (w + 0xcfcfcfcfcfcfcfd0#64)) &&&
      0x8080808080808080#64) ≠ 0#64 := fun hz =>
    hnot ((swar8_all_digits_iff b0 b1 b2 b3 b4 b5 b6 b7).mp hz)
  simp [hne]

private theorem pn_b17_c_e8 :
    BitVec.zeroExtend 64 (bvInsertBits 16 16 (0x0000e100#32 : BitVec 32) 0x000005f5#32) = 0x05f5e100#64 := by
  decide

private theorem pn_b17_c_sub :
    bvInsertBits 0 16 (0xcfcfcfcfcfcfcfcf#64 : BitVec 64) 0x000000000000cfd0#64 = 0xcfcfcfcfcfcfcfd0#64 := by
  decide

private theorem pn_b17_c_m100 :
    bvInsertBits 48 16 (bvInsertBits 32 16 (0x0000000000000064#64 : BitVec 64) 0x0000000000004240#64)
      0x000000000000000f#64 = 0x000f424000000064#64 := by
  decide

private theorem pn_b17_c_m1 :
    bvInsertBits 32 16 (0x0000000000000001#64 : BitVec 64) 0x0000000000002710#64 = 0x0000271000000001#64 := by
  decide

/-! ## 2. Fast `rfl` Step Lemmas for Large-Env Blocks (`B47`, `B46`, `B45`, `B55`, `B17`–`B19`, `B22`, `B23`) -/

private theorem pn_blk47_step (sym : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 : BitVec 64) :
    let init : List Val :=
      [.int .w64 p0, .int .w64 p1, .int .w64 p2, .int .w64 p3, .int .w64 p4,
       .int .w64 p5, .int .w64 p6, .int .w64 p7, .int .w64 p8, .int .w64 p9]
    let env := evalPureOps sym ab tls
      [(CorePureOp.trunc W.w64 W.w32, [2]),
       (CorePureOp.const W.w32 0x2d#32, []),
       (CorePureOp.cmp CmpPred.ne W.w32, [1, 0]),
       (CorePureOp.un UnOp.neg W.w64, [4]),
       (CorePureOp.select (Ty.int W.w64), [1, 5, 0]),
       (CorePureOp.const W.w64 0#64, []),
       (CorePureOp.bin BinOp.add W.w64, [1, 9]),
       (CorePureOp.cmp CmpPred.ne W.w64, [11, 1]),
       (CorePureOp.const W.w32 0#32, []),
       (CorePureOp.const W.w32 1#32, []),
       (CorePureOp.select (Ty.int W.w32), [2, 1, 0]),
       (CorePureOp.zext W.w32 W.w64, [0])] init.reverse
    let isNeg := !(BitVec.truncate 32 p7 == 0x2d#32)
    let sciV := if isNeg = true then Val.int .w64 p8 else Val.int .w64 (-p8)
    let sciVal := if sciV.ty = .int .w64 then sciV else Val.default (.int .w64)
    let sci := Val.asInt .w64 sciVal
    let ne0 := !(p5 == 0#64)
    let valV := if ne0 = true then Val.int .w32 0#32 else Val.int .w32 1#32
    let val32 := Val.asInt .w32 (if valV.ty = .int .w32 then valV else Val.default (.int .w32))
    envGetList env [21, 20, 19, 18, 17, 0, 5, 7, 12] =
      [.int .w64 p0, .int .w64 p1, .int .w64 p2, .int .w64 p3, .int .w64 p4,
       .int .w64 (BitVec.zeroExtend 64 val32), .int .w64 (sci + p6),
       sciVal, .int .w64 p9] := rfl

private theorem pn_blk46_step (sym : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 : BitVec 64) :
    let init : List Val :=
      [.int .w64 p0, .int .w64 p1, .int .w64 p2, .int .w64 p3, .int .w64 p4,
       .int .w64 p5, .int .w64 p6, .int .w64 p7, .int .w64 p8, .int .w64 p9,
       .int .w64 p10, .int .w64 p11, .int .w64 p12, .int .w64 p13]
    let env := evalPureOps sym ab tls
      [(CorePureOp.bin BinOp.mul W.w64, [3, 0]),
       (CorePureOp.const W.w64 0x10000#64, []),
       (CorePureOp.const W.w64 1#64, []),
       (CorePureOp.bin BinOp.sub W.w64, [10, 0]),
       (CorePureOp.trunc W.w64 W.w8, [15]),
       (CorePureOp.zext W.w8 W.w64, [0]),
       (CorePureOp.bin BinOp.add W.w64, [5, 0]),
       (CorePureOp.cmp CmpPred.slt W.w64, [10, 5]),
       (CorePureOp.select (Ty.int W.w64), [0, 1, 12]),
       (CorePureOp.cmp CmpPred.slt W.w64, [12, 7]),
       (CorePureOp.select (Ty.int W.w64), [0, 3, 13]),
       (CorePureOp.cmp CmpPred.ne W.w64, [18, 8])] init.reverse
    let nextAcc := p10 * p13 + BitVec.zeroExtend 64 (BitVec.truncate 8 p2)
    let slt := BitVec.slt p10 0x10000#64
    let sel1V := if slt = true then Val.int .w64 nextAcc else Val.int .w64 p9
    let sel1 := if sel1V.ty = .int .w64 then sel1V else Val.default (.int .w64)
    let sel2V := if slt = true then Val.int .w64 nextAcc else Val.int .w64 p10
    let sel2 := if sel2V.ty = .int .w64 then sel2V else Val.default (.int .w64)
    (envGet env 0).asBool = !(p6 == 1#64) ∧
    envGetList env [25, 24, 22, 21, 20, 8, 18, 17, 3, 1, 14, 13, 12] =
      [.int .w64 p0, .int .w64 p1, .int .w64 p3, .int .w64 p4, .int .w64 p5,
       .int .w64 (p6 - 1#64), .int .w64 p7, .int .w64 p8, sel1, sel2,
       .int .w64 p11, .int .w64 p12, .int .w64 p13] ∧
    envGetList env [25, 24, 22, 21, 20, 8, 18, 17, 3, 14] =
      [.int .w64 p0, .int .w64 p1, .int .w64 p3, .int .w64 p4, .int .w64 p5,
       .int .w64 (p6 - 1#64), .int .w64 p7, .int .w64 p8, sel1, .int .w64 p11] :=
  ⟨rfl, rfl, rfl⟩

private theorem pn_blk45_step (sym : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 : BitVec 64) (b : BitVec 8) :
    let init : List Val :=
      [.int .w64 p0, .int .w64 p1, .int .w64 p2, .int .w64 p3, .int .w64 p4,
       .int .w64 p5, .int .w64 p6, .int .w64 p7, .int .w64 p8, .int .w64 p9,
       .int .w64 p10, .int .w64 p11, .int .w64 p12]
    let envPre := evalPureOps sym ab tls
      [(CorePureOp.const W.w64 1#64, []),
       (CorePureOp.bin BinOp.add W.w64, [2, 0])] init.reverse
    let env := evalPureOps sym ab tls
      [(CorePureOp.zext W.w8 W.w32, [0]),
       (CorePureOp.const W.w32 0x30#32, []),
       (CorePureOp.bin BinOp.sub W.w32, [1, 0]),
       (CorePureOp.zext W.w32 W.w64, [0]),
       (CorePureOp.const W.w32 9#32, []),
       (CorePureOp.cmp CmpPred.ugt W.w32, [2, 0])] (.int .w8 b :: envPre)
    (envGet envPre 3).as64 = p11 ∧
    (envGet env 0).asBool = BitVec.ult 9#32 (BitVec.zeroExtend 32 b - 0x30#32) ∧
    envGetList env [21, 20, 19, 18, 17, 16, 15, 14, 13, 11] =
      [.int .w64 p0, .int .w64 p1, .int .w64 p2, .int .w64 p3, .int .w64 p4,
       .int .w64 p5, .int .w64 p6, .int .w64 p7, .int .w64 p8, .int .w64 p10] ∧
    envGetList env [21, 20, 2, 19, 18, 17, 16, 15, 14, 13, 12, 11, 7, 9] =
      [.int .w64 p0, .int .w64 p1, .int .w64 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b - 0x30#32)),
       .int .w64 p2, .int .w64 p3, .int .w64 p4, .int .w64 p5, .int .w64 p6, .int .w64 p7,
       .int .w64 p8, .int .w64 p9, .int .w64 p10, .int .w64 (p11 + 1#64), .int .w64 p12] :=
  ⟨rfl, rfl, rfl, rfl⟩

private theorem pn_blk55_step (sym : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    (p0 p1 p2 p3 p4 p5 p6 p7 p8 : BitVec 64) :
    let init : List Val :=
      [.int .w64 p0, .int .w64 p1, .int .w64 p2, .int .w64 p3, .int .w64 p4,
       .int .w64 p5, .int .w64 p6, .int .w64 p7, .int .w64 p8]
    let env := evalPureOps sym ab tls
      [(CorePureOp.bin BinOp.sub W.w64, [0, 3]),
       (CorePureOp.bin BinOp.sub W.w64, [4, 1]),
       (CorePureOp.un UnOp.not W.w64, [4]),
       (CorePureOp.bin BinOp.add W.w64, [2, 5]),
       (CorePureOp.bin BinOp.add W.w64, [1, 2]),
       (CorePureOp.const W.w64 1#64, []),
       (CorePureOp.bin BinOp.add W.w64, [2, 0]),
       (CorePureOp.bin BinOp.sub W.w64, [14, 10]),
       (CorePureOp.bin BinOp.add W.w64, [3, 10]),
       (CorePureOp.bin BinOp.add W.w64, [0, 1]),
       (CorePureOp.const W.w64 0#64, []),
       (CorePureOp.cmp CmpPred.ne W.w64, [1, 0])] init.reverse
    let negFrac := (p8 - p5) + p6 + 1#64
    let digCnt := (~~~p6 + (p5 - p8)) + p6 + (p1 - p5)
    (envGet env 0).asBool = !(digCnt == 0#64) ∧
    envGetList env [20, 19, 18, 17, 16, 5, 13, 12, 2] =
      [.int .w64 p0, .int .w64 p1, .int .w64 p2, .int .w64 p3, .int .w64 p4,
       .int .w64 negFrac, .int .w64 p7, .int .w64 p8, .int .w64 digCnt] ∧
    envGetList env [18] = [.int .w64 p2] :=
  ⟨rfl, rfl, rfl⟩

private theorem pn_blk17_step (sym : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    (p0 p1 p2 p3 p4 p5 p6 p7 p8 : BitVec 64) :
    let init : List Val :=
      [.int .w64 p0, .int .w64 p1, .int .w64 p2, .int .w64 p3, .int .w64 p4,
       .int .w64 p5, .int .w64 p6, .int .w64 p7, .int .w64 p8]
    let env := evalPureOps sym ab tls
      [(CorePureOp.const W.w64 0x64#64, []),
       (CorePureOp.const W.w64 0xcfcfcfcfcfcfcfcf#64, []),
       (CorePureOp.const W.w64 0x4240#64, []),
       (CorePureOp.insertBits W.w64 32 16, [2, 0]),
       (CorePureOp.const W.w64 1#64, []),
       (CorePureOp.const W.w32 0xe100#32, []),
       (CorePureOp.const W.w64 0xcfd0#64, []),
       (CorePureOp.insertBits W.w64 0 16, [5, 0]),
       (CorePureOp.const W.w64 0x4646464646464646#64, []),
       (CorePureOp.const W.w64 0xf#64, []),
       (CorePureOp.insertBits W.w64 48 16, [6, 0]),
       (CorePureOp.const W.w64 0x2710#64, []),
       (CorePureOp.insertBits W.w64 32 16, [7, 0]),
       (CorePureOp.const W.w32 0x5f5#32, []),
       (CorePureOp.insertBits W.w32 16 16, [8, 0]),
       (CorePureOp.zext W.w32 W.w64, [0]),
       (CorePureOp.const W.w64 0xa#64, [])] init.reverse
    envGetList env [25, 24, 1, 0, 23, 22, 21, 20, 9, 19, 18, 17, 8, 6, 4] =
      [.int .w64 p0, .int .w64 p1,
       .int .w64 (BitVec.zeroExtend 64 (bvInsertBits 16 16 (0x0000e100#32 : BitVec 32) 0x000005f5#32)),
       .int .w64 10#64, .int .w64 p2, .int .w64 p3, .int .w64 p4, .int .w64 p5,
       .int .w64 (bvInsertBits 0 16 (0xcfcfcfcfcfcfcfcf#64 : BitVec 64) 0x000000000000cfd0#64),
       .int .w64 p6, .int .w64 p7, .int .w64 p8,
       .int .w64 0x4646464646464646#64,
       .int .w64 (bvInsertBits 48 16 (bvInsertBits 32 16 (0x0000000000000064#64 : BitVec 64) 0x0000000000004240#64) 0x000000000000000f#64),
       .int .w64 (bvInsertBits 32 16 (0x0000000000000001#64 : BitVec 64) 0x0000000000002710#64)] := rfl

private theorem pn_blk18_step (sym : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 w : BitVec 64) :
    let init : List Val :=
      [.int .w64 p0, .int .w64 p1, .int .w64 p2, .int .w64 p3, .int .w64 p4,
       .int .w64 p5, .int .w64 p6, .int .w64 p7, .int .w64 p8, .int .w64 p9,
       .int .w64 p10, .int .w64 p11, .int .w64 p12, .int .w64 p13, .int .w64 p14]
    let env := evalPureOps sym ab tls
      [(CorePureOp.bin BinOp.add W.w64, [0, 3]),
       (CorePureOp.bin BinOp.add W.w64, [1, 8]),
       (CorePureOp.bin BinOp.or W.w64, [1, 0]),
       (CorePureOp.const W.w64 0x8080808080808080#64, []),
       (CorePureOp.bin BinOp.and W.w64, [1, 0]),
       (CorePureOp.const W.w64 0#64, []),
       (CorePureOp.cmp CmpPred.ne W.w64, [1, 0])] (.int .w64 w :: init.reverse)
    (envGet init.reverse 4).as64 = p10 ∧
    (envGet env 0).asBool = !((((w + p12) ||| (w + p8)) &&& 0x8080808080808080#64) == 0#64) ∧
    envGetList env [22, 21, 18, 17, 16, 15, 13, 12, 11] =
      [.int .w64 p0, .int .w64 p1, .int .w64 p4, .int .w64 p5, .int .w64 p6,
       .int .w64 p7, .int .w64 p9, .int .w64 p10, .int .w64 p11] ∧
    envGetList env [22, 21, 20, 19, 5, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8] =
      [.int .w64 p0, .int .w64 p1, .int .w64 p2, .int .w64 p3, .int .w64 (w + p8),
       .int .w64 p4, .int .w64 p5, .int .w64 p6, .int .w64 p7, .int .w64 p8,
       .int .w64 p9, .int .w64 p10, .int .w64 p11, .int .w64 p12, .int .w64 p13, .int .w64 p14] :=
  ⟨rfl, rfl, rfl, rfl⟩

private theorem pn_blk19_step (sym : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 : BitVec 64) :
    let init : List Val :=
      [.int .w64 p0, .int .w64 p1, .int .w64 p2, .int .w64 p3, .int .w64 p4,
       .int .w64 p5, .int .w64 p6, .int .w64 p7, .int .w64 p8, .int .w64 p9,
       .int .w64 p10, .int .w64 p11, .int .w64 p12, .int .w64 p13, .int .w64 p14, .int .w64 p15]
    let env := evalPureOps sym ab tls
      [(CorePureOp.bin BinOp.mul W.w64, [11, 12]),
       (CorePureOp.const W.w64 8#64, []),
       (CorePureOp.bin BinOp.sub W.w64, [5, 0]),
       (CorePureOp.const W.w64 8#64, []),
       (CorePureOp.bin BinOp.add W.w64, [8, 0]),
       (CorePureOp.const W.w64 7#64, []),
       (CorePureOp.bin BinOp.mul W.w64, [15, 19]),
       (CorePureOp.const W.w64 8#64, []),
       (CorePureOp.bin BinOp.lshr W.w64, [19, 0]),
       (CorePureOp.bin BinOp.add W.w64, [8, 0]),
       (CorePureOp.const W.w64 0x000000ff000000ff#64, []),
       (CorePureOp.bin BinOp.and W.w64, [1, 0]),
       (CorePureOp.const W.w64 16#64, []),
       (CorePureOp.bin BinOp.lshr W.w64, [3, 0]),
       (CorePureOp.bin BinOp.mul W.w64, [2, 15]),
       (CorePureOp.const W.w64 0x000000ff000000ff#64, []),
       (CorePureOp.bin BinOp.and W.w64, [2, 0]),
       (CorePureOp.bin BinOp.mul W.w64, [0, 17]),
       (CorePureOp.bin BinOp.add W.w64, [3, 0]),
       (CorePureOp.const W.w64 32#64, []),
       (CorePureOp.bin BinOp.lshr W.w64, [1, 0]),
       (CorePureOp.bin BinOp.add W.w64, [14, 0]),
       (CorePureOp.cmp CmpPred.ugt W.w64, [19, 16])] init.reverse
    let part1 := p4 * p3 + (p4 >>> 8)
    let m := (part1 &&& 0x000000ff000000ff#64) * p14 +
             ((part1 >>> 16) &&& 0x000000ff000000ff#64) * p15
    let mant' := p6 * p2 + (m >>> 32)
    (envGet env 0).asBool = BitVec.ult 7#64 (p12 - 8#64) ∧
    envGetList env [38, 37, 36, 35, 33, 1, 31, 30, 29, 28, 18, 20, 25, 24, 23] =
      [.int .w64 p0, .int .w64 p1, .int .w64 p2, .int .w64 p3, .int .w64 p5,
       .int .w64 mant', .int .w64 p7, .int .w64 p8, .int .w64 p9, .int .w64 p10,
       .int .w64 (p11 + 8#64), .int .w64 (p12 - 8#64), .int .w64 p13, .int .w64 p14, .int .w64 p15] ∧
    envGetList env [38, 37, 33, 1, 31, 30, 28, 18, 20] =
      [.int .w64 p0, .int .w64 p1, .int .w64 p5, .int .w64 mant', .int .w64 p7,
       .int .w64 p8, .int .w64 p10, .int .w64 (p11 + 8#64), .int .w64 (p12 - 8#64)] :=
  ⟨rfl, rfl, rfl⟩

private theorem pn_blk22_step (sym : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 : BitVec 64) (b : BitVec 8) :
    let init : List Val :=
      [.int .w64 p0, .int .w64 p1, .int .w64 p2, .int .w64 p3, .int .w64 p4,
       .int .w64 p5, .int .w64 p6, .int .w64 p7, .int .w64 p8, .int .w64 p9, .int .w64 p10]
    let env := evalPureOps sym ab tls
      [(CorePureOp.zext W.w8 W.w32, [0]),
       (CorePureOp.const W.w32 0x30#32, []),
       (CorePureOp.bin BinOp.sub W.w32, [1, 0]),
       (CorePureOp.zext W.w32 W.w64, [0]),
       (CorePureOp.const W.w32 9#32, []),
       (CorePureOp.cmp CmpPred.ugt W.w32, [2, 0])] (.int .w8 b :: init.reverse)
    (envGet init.reverse 4).as64 = p6 ∧
    (envGet env 0).asBool = BitVec.ult 9#32 (BitVec.zeroExtend 32 b - 0x30#32) ∧
    envGetList env [17, 16, 15, 14, 13, 12, 11, 10, 8] =
      [.int .w64 p0, .int .w64 p1, .int .w64 p2, .int .w64 p3, .int .w64 p4,
       .int .w64 p5, .int .w64 p6, .int .w64 p7, .int .w64 p9] ∧
    envGetList env [17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 2] =
      [.int .w64 p0, .int .w64 p1, .int .w64 p2, .int .w64 p3, .int .w64 p4,
       .int .w64 p5, .int .w64 p6, .int .w64 p7, .int .w64 p8, .int .w64 p9, .int .w64 p10,
       .int .w64 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b - 0x30#32))] :=
  ⟨rfl, rfl, rfl, rfl⟩

private theorem pn_blk23_step (sym : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 : BitVec 64) :
    let init : List Val :=
      [.int .w64 p0, .int .w64 p1, .int .w64 p2, .int .w64 p3, .int .w64 p4,
       .int .w64 p5, .int .w64 p6, .int .w64 p7, .int .w64 p8, .int .w64 p9,
       .int .w64 p10, .int .w64 p11]
    let env := evalPureOps sym ab tls
      [(CorePureOp.bin BinOp.mul W.w64, [8, 1]),
       (CorePureOp.const W.w64 1#64, []),
       (CorePureOp.bin BinOp.sub W.w64, [4, 0]),
       (CorePureOp.const W.w64 1#64, []),
       (CorePureOp.bin BinOp.add W.w64, [9, 0]),
       (CorePureOp.trunc W.w64 W.w8, [5]),
       (CorePureOp.zext W.w8 W.w64, [0]),
       (CorePureOp.bin BinOp.add W.w64, [6, 0]),
       (CorePureOp.cmp CmpPred.ne W.w64, [10, 6])] init.reverse
    let mant' := p3 * p10 + BitVec.zeroExtend 64 (BitVec.truncate 8 p11)
    (envGet env 0).asBool = !(p9 == 1#64) ∧
    envGetList env [20, 19, 18, 1, 16, 15, 4, 13, 12, 6, 10] =
      [.int .w64 p0, .int .w64 p1, .int .w64 p2, .int .w64 mant', .int .w64 p4,
       .int .w64 p5, .int .w64 (p6 + 1#64), .int .w64 p7, .int .w64 p8,
       .int .w64 (p9 - 1#64), .int .w64 p10] ∧
    envGetList env [20, 19, 18, 1, 16, 15, 13, 12, 6] =
      [.int .w64 p0, .int .w64 p1, .int .w64 p2, .int .w64 mant', .int .w64 p4,
       .int .w64 p5, .int .w64 p7, .int .w64 p8, .int .w64 (p9 - 1#64)] :=
  ⟨rfl, rfl, rfl⟩

private theorem pn_blk40_step (sym : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 : BitVec 64) (b : BitVec 8) :
    let init : List Val :=
      [.int .w64 p0, .int .w64 p1, .int .w64 p2, .int .w64 p3, .int .w64 p4,
       .int .w64 p5, .int .w64 p6, .int .w64 p7, .int .w64 p8, .int .w64 p9]
    let envPre := evalPureOps sym ab tls
      [(CorePureOp.const W.w64 0#64, []),
       (CorePureOp.bin BinOp.or W.w64, [0, 3]),
       (CorePureOp.const W.w64 1#64, []),
       (CorePureOp.bin BinOp.add W.w64, [1, 0])] init.reverse
    let env := evalPureOps sym ab tls
      [(CorePureOp.zext W.w8 W.w64, [0]),
       (CorePureOp.zext W.w8 W.w32, [1]),
       (CorePureOp.const W.w32 0x2d#32, []),
       (CorePureOp.cmp CmpPred.eq W.w32, [1, 0])] (.int .w8 b :: envPre)
    (envGet envPre 0).as64 = (0#64 ||| p7) + 1#64 ∧
    (envGet env 0).asBool = (BitVec.zeroExtend 32 b == 0x2d#32) ∧
    envGetList env [18, 17, 16, 15, 14, 12, 3, 11, 10, 9] =
      [.int .w64 p0, .int .w64 p1, .int .w64 p2, .int .w64 p3, .int .w64 p4,
       .int .w64 p6, .int .w64 (BitVec.zeroExtend 64 b), .int .w64 p7, .int .w64 p8, .int .w64 p9] ∧
    envGetList env [18, 17, 16, 15, 14, 13, 12, 3, 11, 10, 9, 5] =
      [.int .w64 p0, .int .w64 p1, .int .w64 p2, .int .w64 p3, .int .w64 p4,
       .int .w64 p5, .int .w64 p6, .int .w64 (BitVec.zeroExtend 64 b),
       .int .w64 p7, .int .w64 p8, .int .w64 p9, .int .w64 ((0#64 ||| p7) + 1#64)] :=
  ⟨rfl, rfl, rfl, rfl⟩

private theorem pn_blk41_step (sym : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 : BitVec 64) :
    let init : List Val :=
      [.int .w64 p0, .int .w64 p1, .int .w64 p2, .int .w64 p3, .int .w64 p4, .int .w64 p5,
       .int .w64 p6, .int .w64 p7, .int .w64 p8, .int .w64 p9, .int .w64 p10, .int .w64 p11]
    let env := evalPureOps sym ab tls
      [(CorePureOp.trunc W.w64 W.w32, [4]),
       (CorePureOp.const W.w32 0x2b#32, []),
       (CorePureOp.cmp CmpPred.ne W.w32, [1, 0])] init.reverse
    (envGet env 0).asBool = !(BitVec.truncate 32 p7 == 0x2b#32) ∧
    envGetList env [14, 13, 12, 11, 10, 9, 8, 7, 4, 3] =
      [.int .w64 p0, .int .w64 p1, .int .w64 p2, .int .w64 p3, .int .w64 p4,
       .int .w64 p5, .int .w64 p6, .int .w64 p7, .int .w64 p10, .int .w64 p11] ∧
    envGetList env [14, 13, 12, 11, 10, 8, 7, 6, 5, 4] =
      [.int .w64 p0, .int .w64 p1, .int .w64 p2, .int .w64 p3, .int .w64 p4,
       .int .w64 p6, .int .w64 p7, .int .w64 p8, .int .w64 p9, .int .w64 p10] :=
  ⟨rfl, rfl, rfl⟩

private theorem pn_blk42_step (sym : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 : BitVec 64) :
    let init : List Val :=
      [.int .w64 p0, .int .w64 p1, .int .w64 p2, .int .w64 p3, .int .w64 p4,
       .int .w64 p5, .int .w64 p6, .int .w64 p7, .int .w64 p8, .int .w64 p9]
    let env := evalPureOps sym ab tls
      [(CorePureOp.const W.w64 2#64, []),
       (CorePureOp.bin BinOp.sub W.w64, [2, 0]),
       (CorePureOp.cmp CmpPred.eq W.w64, [3, 1])] init.reverse
    (envGet env 0).asBool = (p8 == 2#64) ∧
    envGetList env [10] = [.int .w64 p2] ∧
    envGetList env [12, 11, 10, 9, 8, 1, 7, 6, 5, 3] =
      [.int .w64 p0, .int .w64 p1, .int .w64 p2, .int .w64 p3, .int .w64 p4,
       .int .w64 (p8 - 2#64), .int .w64 p5, .int .w64 p6, .int .w64 p7, .int .w64 p9] :=
  ⟨rfl, rfl, rfl⟩

private theorem pn_blk43_step (sym : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 : BitVec 64) (b : BitVec 8) :
    let init : List Val :=
      [.int .w64 p0, .int .w64 p1, .int .w64 p2, .int .w64 p3, .int .w64 p4,
       .int .w64 p5, .int .w64 p6, .int .w64 p7, .int .w64 p8, .int .w64 p9]
    let envPre := evalPureOps sym ab tls
      [(CorePureOp.const W.w64 2#64, []),
       (CorePureOp.bin BinOp.add W.w64, [2, 0])] init.reverse
    let env := evalPureOps sym ab tls
      [(CorePureOp.zext W.w8 W.w32, [0]),
       (CorePureOp.const W.w32 0x30#32, []),
       (CorePureOp.bin BinOp.sub W.w32, [1, 0]),
       (CorePureOp.const W.w32 9#32, []),
       (CorePureOp.cmp CmpPred.ugt W.w32, [1, 0])] (.int .w8 b :: envPre)
    (envGet envPre 0).as64 = p8 + 2#64 ∧
    (envGet env 0).asBool = BitVec.ult 9#32 (BitVec.zeroExtend 32 b - 0x30#32) ∧
    envGetList env [15] = [.int .w64 p2] ∧
    envGetList env [17, 16, 15, 14, 13, 12, 11, 10, 8, 6] =
      [.int .w64 p0, .int .w64 p1, .int .w64 p2, .int .w64 p3, .int .w64 p4,
       .int .w64 p5, .int .w64 p6, .int .w64 p7, .int .w64 p9, .int .w64 (p8 + 2#64)] :=
  ⟨rfl, rfl, rfl, rfl⟩

private theorem pn_blk44_step (sym : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 : BitVec 64) :
    let init : List Val :=
      [.int .w64 p0, .int .w64 p1, .int .w64 p2, .int .w64 p3, .int .w64 p4,
       .int .w64 p5, .int .w64 p6, .int .w64 p7, .int .w64 p8, .int .w64 p9]
    let env := evalPureOps sym ab tls
      [(CorePureOp.const W.w64 0#64, []),
       (CorePureOp.const W.w64 0#64, []),
       (CorePureOp.const W.w64 0xa#64, [])] init.reverse
    envGetList env [12, 11, 10, 9, 8, 7, 6, 5, 2, 1, 4, 3, 0] =
      [.int .w64 p0, .int .w64 p1, .int .w64 p2, .int .w64 p3, .int .w64 p4,
       .int .w64 p5, .int .w64 p6, .int .w64 p7, .int .w64 0#64, .int .w64 0#64,
       .int .w64 p8, .int .w64 p9, .int .w64 10#64] := rfl

private theorem pn_blk66_step (sym : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 : BitVec 64) :
    let init : List Val :=
      [.int .w64 p0, .int .w64 p1, .int .w64 p2, .int .w64 p3, .int .w64 p4,
       .int .w64 p5, .int .w64 p6, .int .w64 p7, .int .w64 p8, .int .w64 p9]
    let env := evalPureOps sym ab tls
      [(CorePureOp.trunc W.w64 W.w32, [2]),
       (CorePureOp.const W.w32 0x30#32, []),
       (CorePureOp.bin BinOp.sub W.w32, [1, 0]),
       (CorePureOp.const W.w32 9#32, []),
       (CorePureOp.cmp CmpPred.ule W.w32, [1, 0])] init.reverse
    (envGet env 0).asBool = BitVec.ule (BitVec.truncate 32 p7 - 0x30#32) 9#32 ∧
    envGetList env [14, 13, 12, 11, 10, 9, 8, 7, 6, 5] =
      [.int .w64 p0, .int .w64 p1, .int .w64 p2, .int .w64 p3, .int .w64 p4,
       .int .w64 p5, .int .w64 p6, .int .w64 p7, .int .w64 p8, .int .w64 p9] ∧
    envGetList env [12] = [.int .w64 p2] :=
  ⟨rfl, rfl, rfl⟩

/-! ## 3. Exponent Loop & Parser (`B47`, `B45`/`B46`, `B37`–`B44`, `B53`, `B57`, `B66`) -/

private theorem pn_blk47_wp
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → SepProp)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (sretPtr slicePtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (intBytes afterInt fracBytes : List (BitVec 8))
    (mant : BitVec 64) (signByte : BitVec 8) (expVal remExpLen : Nat)
    (hbs_lt : bs.length < 2 ^ 62) (hrem_le : remExpLen ≤ bs.length)
    (hsp_int : spanBytes isAsciiDigitB bs = (intBytes, afterInt))
    (hfrac_def : fracBytes =
      (match afterInt with | 0x2e#8 :: afterDot => spanBytes isAsciiDigitB afterDot | _ => ([], afterInt)).1)
    (hdig_pos : 0 < intBytes.length + fracBytes.length)
    (hPost :
      let sciExp : BitVec 64 := if signByte == 0x2d#8 then -BitVec.ofNat 64 expVal else BitVec.ofNat 64 expVal
      let valid : Bool := decide (remExpLen = 0)
      let digitCount := intBytes.length + fracBytes.length
      let res :=
        if digitCount < 20 then
          some ⟨sciExp - BitVec.ofNat 64 fracBytes.length, mant, false⟩
        else
          let (lzDot, _) := spanBytes (fun b => b == 0x2e#8 || b == 0x30#8) bs
          let leadingZeros := (lzDot.filter (· == 0x30#8)).length
          if digitCount - leadingZeros ≤ 19 then
            some ⟨sciExp - BitVec.ofNat 64 fracBytes.length, mant, false⟩
          else
            let (mInt, cInt) := parseCappedDigits intBytes 0
            if mInt > 999999999999999999 then
              some ⟨BitVec.ofNat 64 (intBytes.length - cInt) + sciExp, BitVec.ofNat 64 mInt, true⟩
            else
              let (mFrac, cFrac) := parseCappedDigits fracBytes mInt
              some ⟨(-BitVec.ofNat 64 cFrac) + sciExp, BitVec.ofNat 64 mFrac, true⟩
      (PnOptionAt sretPtr (if valid then res else none) ∗ ptsTo slicePtr dq bs) ⊢ post []) :
    (ptsToUninit sretPtr 24 ∗ ptsTo slicePtr dq bs) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg parseNumber_l2 ab post tailPost onExit
        47 [.int .w64 slicePtr, .int .w64 (BitVec.ofNat 64 bs.length),
            .int .w64 sretPtr, .int .w64 mant, .int .w64 (BitVec.ofNat 64 afterInt.length),
            .int .w64 (BitVec.ofNat 64 remExpLen), .int .w64 (-BitVec.ofNat 64 fracBytes.length),
            .int .w64 (BitVec.zeroExtend 64 signByte), .int .w64 (BitVec.ofNat 64 expVal),
            .int .w64 (BitVec.ofNat 64 (intBytes.length + fracBytes.length))] := by
  refine wpBlockTerm_enter envCtx cfg parseNumber_l2 ab _ _ onExit 47 _ _ _ _ rfl _ ?_
  refine wpOps_skipPure_direct rfl ?_
  apply wpOps_nil_erased; apply wpTerm_br_erased
  have h47 := pn_blk47_step envCtx.symAddr ab cfg.tlsBase slicePtr (BitVec.ofNat 64 bs.length) sretPtr mant
    (BitVec.ofNat 64 afterInt.length) (BitVec.ofNat 64 remExpLen)
    (-BitVec.ofNat 64 fracBytes.length) (BitVec.zeroExtend 64 signByte)
    (BitVec.ofNat 64 expVal) (BitVec.ofNat 64 (intBytes.length + fracBytes.length))
  dsimp only at h47
  rw [h47]
  rw [pn_bv8_zext64_trunc32, show (0x2d#32 : BitVec 32) = BitVec.zeroExtend 32 0x2d#8 from rfl,
      pn_bv8_zext32_eq_iff, pn_bv64_val_select_w64,
      show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl,
      pn_bv64_eq_iff (by omega) (by decide), pn_bv64_val_select_w32]
  dsimp only [Val.asInt]
  simp only [↓reduceDIte]
  have hsci : (if (!(signByte == 0x2d#8)) = true then BitVec.ofNat 64 expVal else -BitVec.ofNat 64 expVal) =
      (if signByte == 0x2d#8 then -BitVec.ofNat 64 expVal else BitVec.ofNat 64 expVal) := by
    cases (signByte == 0x2d#8) <;> rfl
  have hval : BitVec.zeroExtend 64 (if (!decide (remExpLen = 0)) = true then 0#32 else 1#32) =
      (if decide (remExpLen = 0) then 1#64 else 0#64) := by
    by_cases h : remExpLen = 0 <;> simp [h]
  have hexp : (if signByte == 0x2d#8 then -BitVec.ofNat 64 expVal else BitVec.ofNat 64 expVal) +
      (-BitVec.ofNat 64 fracBytes.length) =
      (if signByte == 0x2d#8 then -BitVec.ofNat 64 expVal else BitVec.ofNat 64 expVal) -
      BitVec.ofNat 64 fracBytes.length := by bv_omega
  rw [hsci, hval, hexp]
  exact pn_blk12_wp envCtx cfg ab post tailPost onExit sretPtr slicePtr dq bs
    intBytes afterInt fracBytes mant
    ((if signByte == 0x2d#8 then -BitVec.ofNat 64 expVal else BitVec.ofNat 64 expVal) - BitVec.ofNat 64 fracBytes.length)
    (if signByte == 0x2d#8 then -BitVec.ofNat 64 expVal else BitVec.ofNat 64 expVal)
    (decide (remExpLen = 0)) hbs_lt hsp_int hfrac_def hdig_pos hPost

private theorem pn_blk45_wp
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → SepProp)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (sretPtr slicePtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (intBytes afterInt fracBytes : List (BitVec 8))
    (mant : BitVec 64) (signByte : BitVec 8)
    (hbs_lt : bs.length < 2 ^ 62)
    (hsp_int : spanBytes isAsciiDigitB bs = (intBytes, afterInt))
    (hfrac_def : fracBytes =
      (match afterInt with | 0x2e#8 :: afterDot => spanBytes isAsciiDigitB afterDot | _ => ([], afterInt)).1)
    (hdig_pos : 0 < intBytes.length + fracBytes.length) :
    ∀ (rem : List (BitVec 8)) (off acc : Nat),
      rem ≠ [] →
      acc < 655360 →
      bs.drop off = rem →
      off + rem.length = bs.length →
      (let (expVal, remExp) := parseSatExpDigits rem acc
       let sciExp : BitVec 64 := if signByte == 0x2d#8 then -BitVec.ofNat 64 expVal else BitVec.ofNat 64 expVal
       let valid : Bool := remExp.isEmpty
       let digitCount := intBytes.length + fracBytes.length
       let res :=
         if digitCount < 20 then
           some ⟨sciExp - BitVec.ofNat 64 fracBytes.length, mant, false⟩
         else
           let (lzDot, _) := spanBytes (fun b => b == 0x2e#8 || b == 0x30#8) bs
           let leadingZeros := (lzDot.filter (· == 0x30#8)).length
           if digitCount - leadingZeros ≤ 19 then
             some ⟨sciExp - BitVec.ofNat 64 fracBytes.length, mant, false⟩
           else
             let (mInt, cInt) := parseCappedDigits intBytes 0
             if mInt > 999999999999999999 then
               some ⟨BitVec.ofNat 64 (intBytes.length - cInt) + sciExp, BitVec.ofNat 64 mInt, true⟩
             else
               let (mFrac, cFrac) := parseCappedDigits fracBytes mInt
               some ⟨(-BitVec.ofNat 64 cFrac) + sciExp, BitVec.ofNat 64 mFrac, true⟩
       (PnOptionAt sretPtr (if valid then res else none) ∗ ptsTo slicePtr dq bs) ⊢ post []) →
      (ptsToUninit sretPtr 24 ∗ ptsTo slicePtr dq bs) ⊢
        wpBlockTerm arm64V4Arch .erased envCtx cfg parseNumber_l2 ab post tailPost onExit
          45 [.int .w64 slicePtr, .int .w64 (BitVec.ofNat 64 bs.length),
              .int .w64 sretPtr, .int .w64 mant, .int .w64 (BitVec.ofNat 64 afterInt.length),
              .int .w64 (BitVec.ofNat 64 rem.length), .int .w64 (-BitVec.ofNat 64 fracBytes.length),
              .int .w64 (BitVec.zeroExtend 64 signByte),
              .int .w64 (BitVec.ofNat 64 acc), .int .w64 (BitVec.ofNat 64 acc),
              .int .w64 (BitVec.ofNat 64 (intBytes.length + fracBytes.length)),
              .int .w64 (slicePtr + BitVec.ofNat 64 off), .int .w64 10#64] := by
  intro rem
  induction rem with
  | nil => intro _ _ hne; exact absurd rfl hne
  | cons b rest ih =>
    intro off acc _ hacc hdrop hoff hPost
    have hoff_lt : off < bs.length := by simp at hoff; omega
    have hget : bs.getD off 0#8 = b := by
      have h1 := congrArg (fun (l : List (BitVec 8)) => l.getD 0 0#8) hdrop
      simpa [List.getD_eq_getElem?_getD, List.getElem?_drop] using h1
    have h45 := pn_blk45_step envCtx.symAddr ab cfg.tlsBase slicePtr (BitVec.ofNat 64 bs.length) sretPtr mant
      (BitVec.ofNat 64 afterInt.length) (BitVec.ofNat 64 (b :: rest).length)
      (-BitVec.ofNat 64 fracBytes.length) (BitVec.zeroExtend 64 signByte)
      (BitVec.ofNat 64 acc) (BitVec.ofNat 64 acc)
      (BitVec.ofNat 64 (intBytes.length + fracBytes.length))
      (slicePtr + BitVec.ofNat 64 off) 10#64 b
    dsimp only at h45
    refine wpBlockTerm_enter envCtx cfg parseNumber_l2 ab _ _ onExit 45 _ _ _ _ rfl _ ?_
    refine wpOps_skipPure_direct rfl ?_
    refine Entails.trans (by sep_perm)
      (wpOps_load_byte_at_erased _ _ _ _ _ _ _ _ _ slicePtr dq bs off
        (by exact h45.1) hoff_lt ?_)
    rw [hget]
    refine wpOps_skipPure_direct rfl ?_
    apply wpOps_nil_erased; apply wpTerm_condBr_erased
    rw [h45.2.1, h45.2.2.1, h45.2.2.2, pn_bv8_sub48_gt9_iff]
    by_cases hd : isAsciiDigitB b = true
    · simp only [hd, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hdb : b.toNat - 0x30 < 10 := by
        simp only [isAsciiDigitB, Bool.and_eq_true, decide_eq_true_eq] at hd; omega
      -- Block 46
      have h46 := pn_blk46_step envCtx.symAddr ab cfg.tlsBase slicePtr (BitVec.ofNat 64 bs.length)
        (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b - 0x30#32)) sretPtr mant
        (BitVec.ofNat 64 afterInt.length) (BitVec.ofNat 64 (b :: rest).length)
        (-BitVec.ofNat 64 fracBytes.length) (BitVec.zeroExtend 64 signByte)
        (BitVec.ofNat 64 acc) (BitVec.ofNat 64 acc)
        (BitVec.ofNat 64 (intBytes.length + fracBytes.length))
        (slicePtr + BitVec.ofNat 64 off + 1#64) 10#64
      dsimp only at h46
      refine wpBlockTerm_enter envCtx cfg parseNumber_l2 ab _ _ onExit 46 _ _ _ _ rfl _ ?_
      refine wpOps_skipPure_direct rfl ?_
      apply wpOps_nil_erased; apply wpTerm_condBr_erased
      rw [h46.1, h46.2.1, h46.2.2]
      rw [pn_bv8_sub48_trunc8_zext64 hd, foldDigits64_step_digit hd acc,
          pn_bv64_slt_65536_iff acc hacc, pn_bv64_val_select_w64,
          pn_bv64_sub1_of_pos (by simp : 1 ≤ (b :: rest).length) (by omega),
          show (b :: rest).length - 1 = rest.length by simp,
          show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
          pn_bv64_eq_iff (by omega) (by decide),
          pn_bv64_add_ofNat_succ]
      let acc' := if acc < 0x10000 then acc * 10 + (b.toNat - 0x30) else acc
      have hacc'_bv : (if decide (acc < 0x10000) = true then BitVec.ofNat 64 (acc * 10 + (b.toNat - 0x30))
          else BitVec.ofNat 64 acc) = BitVec.ofNat 64 acc' := by
        dsimp only [acc']; by_cases h : acc < 0x10000 <;> simp [h]
      rw [hacc'_bv]
      have hacc'_lt : acc' < 655360 := by dsimp only [acc']; split <;> omega
      dsimp only [parseSatExpDigits] at hPost
      simp only [hd, ↓reduceIte] at hPost
      cases rest with
      | nil =>
        simp only [List.length_nil, List.length_cons, Nat.zero_add, decide_true, Bool.not_true,
          Bool.false_eq_true, ↓reduceIte]
        dsimp only [parseSatExpDigits, List.isEmpty] at hPost
        refine Entails.trans (by sep_perm)
          (pn_blk47_wp envCtx cfg ab post tailPost onExit sretPtr slicePtr dq bs
            intBytes afterInt fracBytes mant signByte acc' 0 hbs_lt (Nat.zero_le _)
            hsp_int hfrac_def hdig_pos (by simpa using hPost))
      | cons b2 rest2 =>
        have hne1 : (b :: b2 :: rest2).length ≠ 1 := by simp
        simp only [hne1, decide_false, Bool.not_false, ↓reduceIte]
        have hdrop1 : bs.drop (off + 1) = b2 :: rest2 := by rw [← List.drop_drop, hdrop]; rfl
        refine Entails.trans (by sep_perm)
          (ih (off + 1) acc' (by simp) hacc'_lt hdrop1 (by simp at hoff ⊢; omega) hPost)
    · have hnd : isAsciiDigitB b = false := by cases h : isAsciiDigitB b <;> simp_all
      simp only [hnd, Bool.not_false, ↓reduceIte]
      dsimp only [parseSatExpDigits] at hPost
      simp only [hnd, Bool.false_eq_true, ↓reduceIte, List.isEmpty] at hPost
      have hlen_ne0 : (b :: rest).length ≠ 0 := by simp
      refine Entails.trans (by sep_perm)
        (pn_blk47_wp envCtx cfg ab post tailPost onExit sretPtr slicePtr dq bs
          intBytes afterInt fracBytes mant signByte acc (b :: rest).length
          hbs_lt (by omega) hsp_int hfrac_def hdig_pos
          (by simpa [hlen_ne0] using hPost))

private theorem pn_blk37_wp
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → SepProp)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (sretPtr slicePtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (intBytes afterInt fracBytes afterFrac : List (BitVec 8))
    (mant : BitVec 64) (off : Nat)
    (hbs_lt : bs.length < 2 ^ 62)
    (hfrac_def : (fracBytes, afterFrac) =
      match afterInt with | 0x2e#8 :: afterDot => spanBytes isAsciiDigitB afterDot | _ => ([], afterInt))
    (hsp_int : spanBytes isAsciiDigitB bs = (intBytes, afterInt))
    (hdig_pos : 0 < intBytes.length + fracBytes.length)
    (hdrop : bs.drop off = afterFrac)
    (hoff : off + afterFrac.length = bs.length)
    (hPost : (PnOptionAt sretPtr (pnResFromExp bs intBytes fracBytes mant (pnExpOpt afterFrac)) ∗
              ptsTo slicePtr dq bs) ⊢ post []) :
    (ptsToUninit sretPtr 24 ∗ ptsTo slicePtr dq bs) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg parseNumber_l2 ab post tailPost onExit
        37 [.int .w64 slicePtr, .int .w64 (BitVec.ofNat 64 bs.length),
            .int .w64 sretPtr, .int .w64 mant, .int .w64 (BitVec.ofNat 64 afterInt.length),
            .int .w64 (-BitVec.ofNat 64 fracBytes.length),
            .int .w64 (slicePtr + BitVec.ofNat 64 off),
            .int .w64 (BitVec.ofNat 64 afterFrac.length),
            .int .w64 (BitVec.ofNat 64 (intBytes.length + fracBytes.length))] := by
  have hfrac_fst : fracBytes =
      (match afterInt with | 0x2e#8 :: afterDot => spanBytes isAsciiDigitB afterDot | _ => ([], afterInt)).1 := by
    have h := congrArg Prod.fst hfrac_def
    exact h
  refine wpBlockTerm_enter envCtx cfg parseNumber_l2 ab _ _ onExit 37 _ _ _ _ rfl _ ?_
  refine wpOps_skipPure_direct rfl ?_
  apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
  rw [show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl,
      pn_bv64_eq_iff (by omega) (by decide)]
  cases afterFrac with
  | nil =>
    simp only [List.length_nil, decide_true, ↓reduceIte]
    -- Block 53 -> Block 12
    refine wpBlockTerm_enter envCtx cfg parseNumber_l2 ab _ _ onExit 53 _ _ _ _ rfl _ ?_
    refine wpOps_skipPure_direct rfl ?_
    apply wpOps_nil_erased; apply wpTerm_br_erased; v4_eval
    exact pn_blk12_wp envCtx cfg ab post tailPost onExit sretPtr slicePtr dq bs
      intBytes afterInt fracBytes mant (-BitVec.ofNat 64 fracBytes.length) 0#64 true
      hbs_lt hsp_int hfrac_fst hdig_pos
      (by dsimp only [pnExpOpt, pnResFromExp] at hPost
          simpa [show (0#64 : BitVec 64) - BitVec.ofNat 64 fracBytes.length = -BitVec.ofNat 64 fracBytes.length by bv_omega] using hPost)
  | cons b rest =>
    have hne0 : (b :: rest).length ≠ 0 := by simp
    simp only [hne0, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hoff_lt : off < bs.length := by simp at hoff; omega
    have hget : bs.getD off 0#8 = b := by
      have h1 := congrArg (fun (l : List (BitVec 8)) => l.getD 0 0#8) hdrop
      simpa [List.getD_eq_getElem?_getD, List.getElem?_drop] using h1
    -- Block 38: load b, check (b | 0x20) != 'e'
    refine wpBlockTerm_enter envCtx cfg parseNumber_l2 ab _ _ onExit 38 _ _ _ _ rfl _ ?_
    refine Entails.trans (by sep_perm)
      (wpOps_load_byte_at_erased _ _ _ _ _ _ _ _ _ slicePtr dq bs off (by v4_eval) hoff_lt ?_)
    rw [hget]
    refine wpOps_skipPure_direct rfl ?_
    apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
    rw [bne, pn_bv8_or20_eq65_iff]
    by_cases he : (b ||| 0x20#8) == 0x65#8
    · simp only [he, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      -- Block 39: check afterFrac.length == 1
      refine wpBlockTerm_enter envCtx cfg parseNumber_l2 ab _ _ onExit 39 _ _ _ _ rfl _ ?_
      refine wpOps_skipPure_direct rfl ?_
      apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
      rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
          pn_bv64_eq_iff (by omega) (by decide)]
      cases rest with
      | nil =>
        simp only [List.length_cons, List.length_nil, Nat.zero_add, decide_true, ↓reduceIte]
        dsimp only [pnExpOpt, pnResFromExp] at hPost; simp only [he, ↓reduceIte] at hPost
        refine Entails.trans (by sep_perm)
          (pn_blk65_wp envCtx cfg ab post tailPost onExit sretPtr slicePtr dq bs hPost)
      | cons s rest2 =>
        have hne1 : (b :: s :: rest2).length ≠ 1 := by simp
        simp only [hne1, decide_false, Bool.false_eq_true, ↓reduceIte]
        rw [pn_bv64_sub1_of_pos (by simp : 1 ≤ (b :: s :: rest2).length) (by omega),
            show (b :: s :: rest2).length - 1 = (s :: rest2).length by simp]
        -- Block 40: load s at off + 1, check s == '-'
        have hoff1_lt : off + 1 < bs.length := by simp at hoff; omega
        have hget1 : bs.getD (off + 1) 0#8 = s := by
          have h1 := congrArg (fun (l : List (BitVec 8)) => l.getD 1 0#8) hdrop
          simpa [List.getD_eq_getElem?_getD, List.getElem?_drop] using h1
        have h40 := pn_blk40_step envCtx.symAddr ab cfg.tlsBase slicePtr (BitVec.ofNat 64 bs.length) sretPtr mant
          (BitVec.ofNat 64 afterInt.length) (BitVec.ofNat 64 (s :: rest2).length)
          (-BitVec.ofNat 64 fracBytes.length) (slicePtr + BitVec.ofNat 64 off)
          (BitVec.ofNat 64 (b :: s :: rest2).length)
          (BitVec.ofNat 64 (intBytes.length + fracBytes.length)) s
        dsimp only at h40
        refine wpBlockTerm_enter envCtx cfg parseNumber_l2 ab _ _ onExit 40 _ _ _ _ rfl _ ?_
        refine wpOps_skipPure_direct rfl ?_
        refine wpOps_load_byte_at_erased _ _ _ _ _ _ _ _ _ slicePtr dq bs (off + 1)
          (by rw [h40.1, BitVec.zero_or, pn_bv64_add_ofNat_succ]) hoff1_lt ?_
        rw [hget1]
        refine wpOps_skipPure_direct rfl ?_
        apply wpOps_nil_erased; apply wpTerm_condBr_erased
        rw [h40.2.1, h40.2.2.1, h40.2.2.2, BitVec.zero_or, pn_bv64_add_ofNat_succ,
            show (0x2d#32 : BitVec 32) = BitVec.zeroExtend 32 0x2d#8 from rfl, pn_bv8_zext32_eq_iff]
        -- Shared helper for Block 42 (signByte is '-' or '+')
        have hBlk42 : (s == 0x2d#8 || s == 0x2b#8) = true →
            (ptsTo slicePtr dq bs ∗ ptsToUninit sretPtr 24) ⊢
              wpBlockTerm arm64V4Arch .erased envCtx cfg parseNumber_l2 ab post tailPost onExit
                42 [.int .w64 slicePtr, .int .w64 (BitVec.ofNat 64 bs.length),
                    .int .w64 sretPtr, .int .w64 mant, .int .w64 (BitVec.ofNat 64 afterInt.length),
                    .int .w64 (-BitVec.ofNat 64 fracBytes.length),
                    .int .w64 (BitVec.zeroExtend 64 s),
                    .int .w64 (slicePtr + BitVec.ofNat 64 off),
                    .int .w64 (BitVec.ofNat 64 (b :: s :: rest2).length),
                    .int .w64 (BitVec.ofNat 64 (intBytes.length + fracBytes.length))] := by
          intro hs_sign
          have h42 := pn_blk42_step envCtx.symAddr ab cfg.tlsBase slicePtr (BitVec.ofNat 64 bs.length) sretPtr mant
            (BitVec.ofNat 64 afterInt.length) (-BitVec.ofNat 64 fracBytes.length)
            (BitVec.zeroExtend 64 s) (slicePtr + BitVec.ofNat 64 off)
            (BitVec.ofNat 64 (b :: s :: rest2).length)
            (BitVec.ofNat 64 (intBytes.length + fracBytes.length))
          dsimp only at h42
          refine wpBlockTerm_enter envCtx cfg parseNumber_l2 ab _ _ onExit 42 _ _ _ _ rfl _ ?_
          refine wpOps_skipPure_direct rfl ?_
          apply wpOps_nil_erased; apply wpTerm_condBr_erased
          rw [h42.1, h42.2.1, h42.2.2, show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl,
              pn_bv64_eq_iff (by omega) (by decide)]
          cases rest2 with
          | nil =>
            simp only [List.length_cons, List.length_nil, Nat.zero_add, decide_true, ↓reduceIte]
            dsimp only [pnExpOpt, pnResFromExp] at hPost; simp only [he, hs_sign, ↓reduceIte] at hPost
            refine Entails.trans (by sep_perm)
              (pn_blk65_wp envCtx cfg ab post tailPost onExit sretPtr slicePtr dq bs hPost)
          | cons d0 rest3 =>
            have hne2 : (b :: s :: d0 :: rest3).length ≠ 2 := by simp
            simp only [hne2, decide_false, Bool.false_eq_true, ↓reduceIte]
            rw [pn_bv64_sub2_of_ge2 (by simp : 2 ≤ (b :: s :: d0 :: rest3).length) (by omega),
                show (b :: s :: d0 :: rest3).length - 2 = (d0 :: rest3).length by simp]
            -- Block 43: load d0 at off + 2
            have hoff2_lt : off + 2 < bs.length := by simp at hoff; omega
            have hget2 : bs.getD (off + 2) 0#8 = d0 := by
              have h1 := congrArg (fun (l : List (BitVec 8)) => l.getD 2 0#8) hdrop
              simpa [List.getD_eq_getElem?_getD, List.getElem?_drop] using h1
            have h43 := pn_blk43_step envCtx.symAddr ab cfg.tlsBase slicePtr (BitVec.ofNat 64 bs.length) sretPtr mant
              (BitVec.ofNat 64 afterInt.length) (BitVec.ofNat 64 (d0 :: rest3).length)
              (-BitVec.ofNat 64 fracBytes.length) (BitVec.zeroExtend 64 s)
              (slicePtr + BitVec.ofNat 64 off)
              (BitVec.ofNat 64 (intBytes.length + fracBytes.length)) d0
            dsimp only at h43
            refine wpBlockTerm_enter envCtx cfg parseNumber_l2 ab _ _ onExit 43 _ _ _ _ rfl _ ?_
            refine wpOps_skipPure_direct rfl ?_
            refine wpOps_load_byte_at_erased _ _ _ _ _ _ _ _ _ slicePtr dq bs (off + 2)
              (by rw [h43.1, show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl, pn_bv64_add_assoc_ofNat]) hoff2_lt ?_
            rw [hget2]
            refine wpOps_skipPure_direct rfl ?_
            apply wpOps_nil_erased; apply wpTerm_condBr_erased
            rw [h43.2.1, h43.2.2.1, h43.2.2.2,
                show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl, pn_bv64_add_assoc_ofNat,
                pn_bv8_sub48_gt9_iff]
            by_cases hd0 : isAsciiDigitB d0 = true
            · simp only [hd0, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              -- Block 44 -> Block 45
              have h44 := pn_blk44_step envCtx.symAddr ab cfg.tlsBase slicePtr (BitVec.ofNat 64 bs.length) sretPtr mant
                (BitVec.ofNat 64 afterInt.length) (BitVec.ofNat 64 (d0 :: rest3).length)
                (-BitVec.ofNat 64 fracBytes.length) (BitVec.zeroExtend 64 s)
                (BitVec.ofNat 64 (intBytes.length + fracBytes.length))
                (slicePtr + BitVec.ofNat 64 (off + 2))
              dsimp only at h44
              refine wpBlockTerm_enter envCtx cfg parseNumber_l2 ab _ _ onExit 44 _ _ _ _ rfl _ ?_
              refine wpOps_skipPure_direct rfl ?_
              apply wpOps_nil_erased; apply wpTerm_br_erased
              rw [h44]
              have hdrop2 : bs.drop (off + 2) = d0 :: rest3 := by
                rw [← List.drop_drop, hdrop]; rfl
              refine Entails.trans (by sep_perm)
                (pn_blk45_wp envCtx cfg ab post tailPost onExit sretPtr slicePtr dq bs
                  intBytes afterInt fracBytes mant s hbs_lt hsp_int hfrac_fst hdig_pos
                  (d0 :: rest3) (off + 2) 0 (by simp) (by decide) hdrop2 (by simp at hoff ⊢; omega) (by
                    dsimp only [pnExpOpt, pnResFromExp] at hPost
                    simp only [he, hs_sign, hd0, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hPost
                    cases hpe : parseSatExpDigits (d0 :: rest3) 0 with
                    | mk acc remExp =>
                      rw [hpe] at hPost; dsimp only at hPost ⊢
                      cases hre : remExp.isEmpty <;> simp only [hre, Bool.false_eq_true, ↓reduceIte] at hPost ⊢ <;> exact hPost))
            · have hnd0 : isAsciiDigitB d0 = false := by cases h : isAsciiDigitB d0 <;> simp_all
              simp only [hnd0, Bool.not_false, ↓reduceIte]
              dsimp only [pnExpOpt, pnResFromExp] at hPost
              simp only [he, hs_sign, hnd0, Bool.not_false, ↓reduceIte] at hPost
              refine Entails.trans (by sep_perm)
                (pn_blk67_wp envCtx cfg ab post tailPost onExit sretPtr slicePtr dq bs hPost)
        by_cases hminus : s == 0x2d#8
        · simp only [hminus, ↓reduceIte]
          exact hBlk42 (by simp [hminus])
        · have hnm : (s == 0x2d#8) = false := by cases h : (s == 0x2d#8) <;> simp_all
          simp only [hnm, Bool.false_eq_true, ↓reduceIte]
          -- Block 41: check s != '+'
          have h41 := pn_blk41_step envCtx.symAddr ab cfg.tlsBase slicePtr (BitVec.ofNat 64 bs.length) sretPtr mant
            (BitVec.ofNat 64 afterInt.length) (BitVec.ofNat 64 (s :: rest2).length)
            (-BitVec.ofNat 64 fracBytes.length) (BitVec.zeroExtend 64 s)
            (slicePtr + BitVec.ofNat 64 off) (BitVec.ofNat 64 (b :: s :: rest2).length)
            (BitVec.ofNat 64 (intBytes.length + fracBytes.length))
            (slicePtr + BitVec.ofNat 64 (off + 1))
          dsimp only at h41
          refine wpBlockTerm_enter envCtx cfg parseNumber_l2 ab _ _ onExit 41 _ _ _ _ rfl _ ?_
          refine wpOps_skipPure_direct rfl ?_
          apply wpOps_nil_erased; apply wpTerm_condBr_erased
          rw [h41.1, h41.2.1, h41.2.2, pn_bv8_zext64_trunc32,
              show (0x2b#32 : BitVec 32) = BitVec.zeroExtend 32 0x2b#8 from rfl,
              pn_bv8_zext32_eq_iff]
          by_cases hplus : s == 0x2b#8
          · simp only [hplus, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            exact hBlk42 (by simp [hplus])
          · have hnp : (s == 0x2b#8) = false := by cases h : (s == 0x2b#8) <;> simp_all
            simp only [hnp, Bool.not_false, ↓reduceIte]
            -- Block 66: check isAsciiDigitB s
            have h66 := pn_blk66_step envCtx.symAddr ab cfg.tlsBase slicePtr (BitVec.ofNat 64 bs.length) sretPtr mant
              (BitVec.ofNat 64 afterInt.length) (BitVec.ofNat 64 (s :: rest2).length)
              (-BitVec.ofNat 64 fracBytes.length) (BitVec.zeroExtend 64 s)
              (BitVec.ofNat 64 (intBytes.length + fracBytes.length))
              (slicePtr + BitVec.ofNat 64 (off + 1))
            dsimp only at h66
            refine wpBlockTerm_enter envCtx cfg parseNumber_l2 ab _ _ onExit 66 _ _ _ _ rfl _ ?_
            refine wpOps_skipPure_direct rfl ?_
            apply wpOps_nil_erased; apply wpTerm_condBr_erased
            rw [h66.1, h66.2.1, h66.2.2, pn_bv8_zext64_trunc32, BitVec.ule_eq_decide, pn_bv8_sub48_ule9_iff]
            by_cases hds : isAsciiDigitB s = true
            · simp only [hds, ↓reduceIte]
              -- Block 44 -> Block 45
              have h44 := pn_blk44_step envCtx.symAddr ab cfg.tlsBase slicePtr (BitVec.ofNat 64 bs.length) sretPtr mant
                (BitVec.ofNat 64 afterInt.length) (BitVec.ofNat 64 (s :: rest2).length)
                (-BitVec.ofNat 64 fracBytes.length) (BitVec.zeroExtend 64 s)
                (BitVec.ofNat 64 (intBytes.length + fracBytes.length))
                (slicePtr + BitVec.ofNat 64 (off + 1))
              dsimp only at h44
              refine wpBlockTerm_enter envCtx cfg parseNumber_l2 ab _ _ onExit 44 _ _ _ _ rfl _ ?_
              refine wpOps_skipPure_direct rfl ?_
              apply wpOps_nil_erased; apply wpTerm_br_erased
              rw [h44]
              have hdrop1 : bs.drop (off + 1) = s :: rest2 := by
                rw [← List.drop_drop, hdrop]; rfl
              refine Entails.trans (by sep_perm)
                (pn_blk45_wp envCtx cfg ab post tailPost onExit sretPtr slicePtr dq bs
                  intBytes afterInt fracBytes mant s hbs_lt hsp_int hfrac_fst hdig_pos
                  (s :: rest2) (off + 1) 0 (by simp) (by decide) hdrop1 (by simp at hoff ⊢; omega) (by
                    dsimp only [pnExpOpt, pnResFromExp] at hPost
                    simp only [he, hnm, hnp, Bool.or_false, Bool.false_eq_true, hds, Bool.not_true, ↓reduceIte] at hPost
                    cases hpe : parseSatExpDigits (s :: rest2) 0 with
                    | mk acc remExp =>
                      rw [hpe] at hPost; dsimp only at hPost ⊢
                      simp only [hnm, Bool.false_eq_true, ↓reduceIte]
                      cases hre : remExp.isEmpty <;> simp only [hre, Bool.false_eq_true, ↓reduceIte] at hPost ⊢ <;> exact hPost))
            · have hnds : isAsciiDigitB s = false := by cases h : isAsciiDigitB s <;> simp_all
              simp only [hnds, Bool.false_eq_true, ↓reduceIte]
              dsimp only [pnExpOpt, pnResFromExp] at hPost
              simp only [he, hnm, hnp, Bool.or_false, Bool.false_eq_true, hnds, Bool.not_false, ↓reduceIte] at hPost
              refine Entails.trans (by sep_perm)
                (pn_blk67_wp envCtx cfg ab post tailPost onExit sretPtr slicePtr dq bs hPost)
    · have hne : ((b ||| 0x20#8) == 0x65#8) = false := by cases h : ((b ||| 0x20#8) == 0x65#8) <;> simp_all
      simp only [hne, Bool.not_false, ↓reduceIte]
      -- Block 57 -> Block 12 (valid = false)
      refine wpBlockTerm_enter envCtx cfg parseNumber_l2 ab _ _ onExit 57 _ _ _ _ rfl _ ?_
      refine wpOps_skipPure_direct rfl ?_
      apply wpOps_nil_erased; apply wpTerm_br_erased; v4_eval
      dsimp only [pnExpOpt, pnResFromExp] at hPost; simp only [hne, Bool.false_eq_true, ↓reduceIte] at hPost
      refine Entails.trans (by sep_perm)
        (pn_blk12_wp envCtx cfg ab post tailPost onExit sretPtr slicePtr dq bs
          intBytes afterInt fracBytes mant (-BitVec.ofNat 64 fracBytes.length) 0#64 false
          hbs_lt hsp_int hfrac_fst hdig_pos (by simpa using hPost))

/-! ## 4. Post-Integer / Post-Fraction Bridges (`B36`, `B55`, `B10`) & Fractional Loops (`B15`–`B24`, `B54`) -/

private theorem pn_blk55_wp
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → SepProp)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (sretPtr slicePtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (intBytes afterInt afterDot fracBytes afterFrac : List (BitVec 8))
    (mant : BitVec 64) (remLen idx off : Nat)
    (hbs_lt : bs.length < 2 ^ 62)
    (hsp_int : spanBytes isAsciiDigitB bs = (intBytes, afterInt))
    (hai : afterInt = 0x2e#8 :: afterDot)
    (hsp_frac : spanBytes isAsciiDigitB afterDot = (fracBytes, afterFrac))
    (hrem_idx : afterInt.length = remLen - idx)
    (hidx_le : idx + 1 ≤ remLen) (hrem_le : remLen ≤ bs.length)
    (hdrop : bs.drop off = afterFrac)
    (hoff : off + afterFrac.length = bs.length)
    (hmant : mant = foldDigits64 0#64 (intBytes ++ fracBytes))
    (hPost : (PnOptionAt sretPtr (pureParseNumber bs) ∗ ptsTo slicePtr dq bs) ⊢ post []) :
    (ptsToUninit sretPtr 24 ∗ ptsTo slicePtr dq bs) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg parseNumber_l2 ab post tailPost onExit
        55 [.int .w64 slicePtr, .int .w64 (BitVec.ofNat 64 bs.length),
            .int .w64 sretPtr, .int .w64 mant, .int .w64 (BitVec.ofNat 64 afterInt.length),
            .int .w64 (BitVec.ofNat 64 remLen), .int .w64 (BitVec.ofNat 64 idx),
            .int .w64 (slicePtr + BitVec.ofNat 64 off), .int .w64 (BitVec.ofNat 64 afterFrac.length)] := by
  have hbs_len : intBytes.length + afterInt.length = bs.length := by
    have h := congrArg List.length (pn_spanBytes_eq_append isAsciiDigitB bs)
    rw [hsp_int, List.length_append] at h; exact h
  have hfrac_len : fracBytes.length + afterFrac.length = afterDot.length := by
    have h := congrArg List.length (pn_spanBytes_eq_append isAsciiDigitB afterDot)
    rw [hsp_frac, List.length_append] at h; exact h
  have had_len : afterInt.length = afterDot.length + 1 := by rw [hai]; simp
  have hneg : BitVec.ofNat 64 afterFrac.length - BitVec.ofNat 64 remLen + BitVec.ofNat 64 idx + 1#64 =
      -BitVec.ofNat 64 fracBytes.length := by
    have hsum : afterFrac.length + fracBytes.length + idx + 1 = remLen := by omega
    rw [← hsum]
    simp only [BitVec.ofNat_add, BitVec.sub_eq_add_neg, BitVec.neg_add]
    have h : BitVec.ofNat 64 afterFrac.length +
        (-BitVec.ofNat 64 afterFrac.length + -BitVec.ofNat 64 fracBytes.length +
         -BitVec.ofNat 64 idx + -1#64) + BitVec.ofNat 64 idx + 1#64 =
        (BitVec.ofNat 64 afterFrac.length + -BitVec.ofNat 64 afterFrac.length) +
        (BitVec.ofNat 64 idx + -BitVec.ofNat 64 idx) + (1#64 + -1#64) +
        -BitVec.ofNat 64 fracBytes.length := by ac_rfl
    rw [h, bv64_add_neg, bv64_add_neg, bv64_add_neg]; simp
  have hcnt : (~~~BitVec.ofNat 64 idx + (BitVec.ofNat 64 remLen - BitVec.ofNat 64 afterFrac.length)) +
      BitVec.ofNat 64 idx + (BitVec.ofNat 64 bs.length - BitVec.ofNat 64 remLen) =
      BitVec.ofNat 64 (intBytes.length + fracBytes.length) := by
    have hnot : ~~~BitVec.ofNat 64 idx = -(BitVec.ofNat 64 idx + 1#64) := by bv_omega
    rw [hnot]
    have hsum : intBytes.length + fracBytes.length + afterFrac.length + 1 = bs.length := by omega
    rw [← hsum]
    simp only [BitVec.ofNat_add, BitVec.sub_eq_add_neg, BitVec.neg_add]
    have h : -BitVec.ofNat 64 idx + -1#64 +
        (BitVec.ofNat 64 remLen + -BitVec.ofNat 64 afterFrac.length) + BitVec.ofNat 64 idx +
        (BitVec.ofNat 64 intBytes.length + BitVec.ofNat 64 fracBytes.length +
         BitVec.ofNat 64 afterFrac.length + 1#64 + -BitVec.ofNat 64 remLen) =
        (BitVec.ofNat 64 idx + -BitVec.ofNat 64 idx) +
        (BitVec.ofNat 64 remLen + -BitVec.ofNat 64 remLen) +
        (BitVec.ofNat 64 afterFrac.length + -BitVec.ofNat 64 afterFrac.length) +
        (1#64 + -1#64) + (BitVec.ofNat 64 intBytes.length + BitVec.ofNat 64 fracBytes.length) := by ac_rfl
    rw [h, bv64_add_neg, bv64_add_neg, bv64_add_neg, bv64_add_neg]; simp
  have h55 := pn_blk55_step envCtx.symAddr ab cfg.tlsBase slicePtr (BitVec.ofNat 64 bs.length) sretPtr mant
    (BitVec.ofNat 64 afterInt.length) (BitVec.ofNat 64 remLen) (BitVec.ofNat 64 idx)
    (slicePtr + BitVec.ofNat 64 off) (BitVec.ofNat 64 afterFrac.length)
  dsimp only at h55
  refine wpBlockTerm_enter envCtx cfg parseNumber_l2 ab _ _ onExit 55 _ _ _ _ rfl _ ?_
  refine wpOps_skipPure_direct rfl ?_
  apply wpOps_nil_erased; apply wpTerm_condBr_erased
  rw [h55.1, h55.2.1, h55.2.2, hneg, hcnt,
      show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl,
      pn_bv64_eq_iff (by omega) (by decide)]
  rw [pn_pureParseNumber_dot hsp_int hai hsp_frac] at hPost
  by_cases h0 : intBytes.length + fracBytes.length = 0
  · simp only [h0, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    simp only [h0, beq_self_eq_true, ↓reduceIte] at hPost
    exact pn_blk56_wp envCtx cfg ab post tailPost onExit sretPtr slicePtr dq bs hPost
  · simp only [h0, decide_false, Bool.not_false, ↓reduceIte]
    have hbeq : (intBytes.length + fracBytes.length == 0) = false := beq_false_of_ne h0
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hPost
    rw [← hmant] at hPost
    exact pn_blk37_wp envCtx cfg ab post tailPost onExit sretPtr slicePtr dq bs
      intBytes afterInt fracBytes afterFrac mant off hbs_lt
      (by rw [hai]; exact hsp_frac.symm) hsp_int (by omega) hdrop hoff hPost

private theorem pn_blk22_wp
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → SepProp)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (sretPtr slicePtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (intBytes afterInt afterDot fracBytes afterFrac : List (BitVec 8))
    (remLen idx : Nat)
    (hbs_lt : bs.length < 2 ^ 62)
    (hsp_int : spanBytes isAsciiDigitB bs = (intBytes, afterInt))
    (hai : afterInt = 0x2e#8 :: afterDot)
    (hsp_frac : spanBytes isAsciiDigitB afterDot = (fracBytes, afterFrac))
    (hrem_idx : afterInt.length = remLen - idx)
    (hidx_le : idx + 1 ≤ remLen) (hrem_le : remLen ≤ bs.length)
    (hPost : (PnOptionAt sretPtr (pureParseNumber bs) ∗ ptsTo slicePtr dq bs) ⊢ post []) :
    ∀ (cur : List (BitVec 8)) (off : Nat) (mant : BitVec 64),
      cur ≠ [] →
      bs.drop off = cur →
      off + cur.length = bs.length →
      (spanBytes isAsciiDigitB cur).2 = afterFrac →
      foldDigits64 mant (spanBytes isAsciiDigitB cur).1 = foldDigits64 0#64 (intBytes ++ fracBytes) →
      (ptsToUninit sretPtr 24 ∗ ptsTo slicePtr dq bs) ⊢
        wpBlockTerm arm64V4Arch .erased envCtx cfg parseNumber_l2 ab post tailPost onExit
          22 [.int .w64 slicePtr, .int .w64 (BitVec.ofNat 64 bs.length),
              .int .w64 sretPtr, .int .w64 mant, .int .w64 (BitVec.ofNat 64 afterInt.length),
              .int .w64 (BitVec.ofNat 64 remLen), .int .w64 (slicePtr + BitVec.ofNat 64 off),
              .int .w64 (BitVec.ofNat 64 idx), .int .w64 (slicePtr + BitVec.ofNat 64 bs.length),
              .int .w64 (BitVec.ofNat 64 cur.length), .int .w64 10#64] := by
  intro cur
  induction cur with
  | nil => intro _ _ hne; exact absurd rfl hne
  | cons b rest ih =>
    intro off mant _ hdrop hoff hsp2 hmant
    have hoff_lt : off < bs.length := by simp at hoff; omega
    have hget : bs.getD off 0#8 = b := by
      have h1 := congrArg (fun (l : List (BitVec 8)) => l.getD 0 0#8) hdrop
      simpa [List.getD_eq_getElem?_getD, List.getElem?_drop] using h1
    have h22 := pn_blk22_step envCtx.symAddr ab cfg.tlsBase slicePtr (BitVec.ofNat 64 bs.length) sretPtr mant
      (BitVec.ofNat 64 afterInt.length) (BitVec.ofNat 64 remLen)
      (slicePtr + BitVec.ofNat 64 off) (BitVec.ofNat 64 idx)
      (slicePtr + BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 (b :: rest).length) 10#64 b
    dsimp only at h22
    refine wpBlockTerm_enter envCtx cfg parseNumber_l2 ab _ _ onExit 22 _ _ _ _ rfl _ ?_
    refine Entails.trans (by sep_perm)
      (wpOps_load_byte_at_erased _ _ _ _ _ _ _ _ _ slicePtr dq bs off h22.1 hoff_lt ?_)
    rw [hget]
    refine wpOps_skipPure_direct rfl ?_
    apply wpOps_nil_erased; apply wpTerm_condBr_erased
    rw [h22.2.1, h22.2.2.1, h22.2.2.2, pn_bv8_sub48_gt9_iff]
    by_cases hd : isAsciiDigitB b = true
    · simp only [hd, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have h23 := pn_blk23_step envCtx.symAddr ab cfg.tlsBase slicePtr (BitVec.ofNat 64 bs.length) sretPtr mant
        (BitVec.ofNat 64 afterInt.length) (BitVec.ofNat 64 remLen)
        (slicePtr + BitVec.ofNat 64 off) (BitVec.ofNat 64 idx)
        (slicePtr + BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 (b :: rest).length) 10#64
        (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b - 0x30#32))
      dsimp only at h23
      refine wpBlockTerm_enter envCtx cfg parseNumber_l2 ab _ _ onExit 23 _ _ _ _ rfl _ ?_
      refine wpOps_skipPure_direct rfl ?_
      apply wpOps_nil_erased; apply wpTerm_condBr_erased
      rw [h23.1, h23.2.1, h23.2.2, pn_bv8_sub48_trunc8_zext64 hd,
          pn_bv64_sub1_of_pos (by simp : 1 ≤ (b :: rest).length) (by omega),
          show (b :: rest).length - 1 = rest.length by simp,
          show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
          pn_bv64_eq_iff (by omega) (by decide),
          pn_bv64_add_ofNat_succ]
      let mant' := mant * 10#64 + BitVec.zeroExtend 64 (b - 0x30#8)
      have hmant_step : foldDigits64 mant' (spanBytes isAsciiDigitB rest).1 =
          foldDigits64 0#64 (intBytes ++ fracBytes) := by
        simp only [spanBytes, hd, ↓reduceIte, foldDigits64, List.foldl_cons] at hmant
        exact hmant
      have hsp2_rest : (spanBytes isAsciiDigitB rest).2 = afterFrac := by
        simp only [spanBytes, hd, ↓reduceIte] at hsp2; exact hsp2
      cases rest with
      | nil =>
        simp only [List.length_nil, List.length_cons, Nat.zero_add, decide_true, Bool.not_true,
          Bool.false_eq_true, ↓reduceIte]
        -- Block 24 -> Block 55
        refine wpBlockTerm_enter envCtx cfg parseNumber_l2 ab _ _ onExit 24 _ _ _ _ rfl _ ?_
        apply wpOps_nil_erased; apply wpTerm_br_erased; v4_eval
        have haf_nil : afterFrac = [] := by rw [← hsp2_rest]; rfl
        have hmant_eq : mant' = foldDigits64 0#64 (intBytes ++ fracBytes) := by
          simpa [spanBytes, foldDigits64] using hmant_step
        subst haf_nil
        refine Entails.trans (by sep_perm)
          (pn_blk55_wp envCtx cfg ab post tailPost onExit sretPtr slicePtr dq bs
            intBytes afterInt afterDot fracBytes [] mant' remLen idx bs.length
            hbs_lt hsp_int hai hsp_frac hrem_idx hidx_le hrem_le
            (by simp) (Nat.add_zero _) hmant_eq hPost)
      | cons b2 rest2 =>
        have hne1 : (b :: b2 :: rest2).length ≠ 1 := by simp
        simp only [hne1, decide_false, Bool.not_false, ↓reduceIte]
        have hdrop1 : bs.drop (off + 1) = b2 :: rest2 := by rw [← List.drop_drop, hdrop]; rfl
        refine Entails.trans (by sep_perm)
          (ih (off + 1) mant' (by simp) hdrop1 (by simp at hoff ⊢; omega) hsp2_rest hmant_step)
    · have hnd : isAsciiDigitB b = false := by cases h : isAsciiDigitB b <;> simp_all
      simp only [hnd, Bool.not_false, ↓reduceIte]
      -- Block 54 -> Block 55
      refine wpBlockTerm_enter envCtx cfg parseNumber_l2 ab _ _ onExit 54 _ _ _ _ rfl _ ?_
      refine wpOps_skipPure_direct rfl ?_
      apply wpOps_nil_erased; apply wpTerm_br_erased; v4_eval
      rw [BitVec.zero_or]
      have haf_eq : afterFrac = b :: rest := by
        rw [← hsp2]; simp [spanBytes, hnd]
      have hmant_eq : mant = foldDigits64 0#64 (intBytes ++ fracBytes) := by
        simpa [spanBytes, hnd, foldDigits64] using hmant
      rw [haf_eq] at hsp_frac
      refine Entails.trans (by sep_perm)
        (pn_blk55_wp envCtx cfg ab post tailPost onExit sretPtr slicePtr dq bs
          intBytes afterInt afterDot fracBytes (b :: rest) mant remLen idx off
          hbs_lt hsp_int hai hsp_frac hrem_idx hidx_le hrem_le
          hdrop hoff hmant_eq hPost)

private theorem pn_blk20_wp
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → SepProp)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (sretPtr slicePtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (intBytes afterInt afterDot fracBytes afterFrac : List (BitVec 8))
    (remLen idx off : Nat) (cur : List (BitVec 8)) (mant : BitVec 64)
    (hbs_lt : bs.length < 2 ^ 62)
    (hsp_int : spanBytes isAsciiDigitB bs = (intBytes, afterInt))
    (hai : afterInt = 0x2e#8 :: afterDot)
    (hsp_frac : spanBytes isAsciiDigitB afterDot = (fracBytes, afterFrac))
    (hrem_idx : afterInt.length = remLen - idx)
    (hidx_le : idx + 1 ≤ remLen) (hrem_le : remLen ≤ bs.length)
    (hdrop : bs.drop off = cur)
    (hoff : off + cur.length = bs.length)
    (hsp2 : (spanBytes isAsciiDigitB cur).2 = afterFrac)
    (hmant : foldDigits64 mant (spanBytes isAsciiDigitB cur).1 = foldDigits64 0#64 (intBytes ++ fracBytes))
    (hPost : (PnOptionAt sretPtr (pureParseNumber bs) ∗ ptsTo slicePtr dq bs) ⊢ post []) :
    (ptsToUninit sretPtr 24 ∗ ptsTo slicePtr dq bs) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg parseNumber_l2 ab post tailPost onExit
        20 [.int .w64 slicePtr, .int .w64 (BitVec.ofNat 64 bs.length),
            .int .w64 sretPtr, .int .w64 mant, .int .w64 (BitVec.ofNat 64 afterInt.length),
            .int .w64 (BitVec.ofNat 64 remLen), .int .w64 (BitVec.ofNat 64 idx),
            .int .w64 (slicePtr + BitVec.ofNat 64 off), .int .w64 (BitVec.ofNat 64 cur.length)] := by
  refine wpBlockTerm_enter envCtx cfg parseNumber_l2 ab _ _ onExit 20 _ _ _ _ rfl _ ?_
  refine wpOps_skipPure_direct rfl ?_
  apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
  rw [show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl,
      pn_bv64_eq_iff (by omega) (by decide)]
  cases cur with
  | nil =>
    simp only [List.length_nil, decide_true, ↓reduceIte]
    have haf_nil : afterFrac = [] := by rw [← hsp2]; rfl
    have hmant_eq : mant = foldDigits64 0#64 (intBytes ++ fracBytes) := by
      simpa [spanBytes, foldDigits64] using hmant
    subst haf_nil
    exact pn_blk55_wp envCtx cfg ab post tailPost onExit sretPtr slicePtr dq bs
      intBytes afterInt afterDot fracBytes [] mant remLen idx off
      hbs_lt hsp_int hai hsp_frac hrem_idx hidx_le hrem_le
      hdrop hoff hmant_eq hPost
  | cons b rest =>
    have hne0 : (b :: rest).length ≠ 0 := by simp
    simp only [hne0, decide_false, Bool.false_eq_true, ↓reduceIte]
    -- Block 21 -> Block 22
    refine wpBlockTerm_enter envCtx cfg parseNumber_l2 ab _ _ onExit 21 _ _ _ _ rfl _ ?_
    refine wpOps_skipPure_direct rfl ?_
    apply wpOps_nil_erased; apply wpTerm_br_erased; v4_eval
    rw [BitVec.zero_or, pn_bv64_add_assoc_ofNat, hoff]
    exact pn_blk22_wp envCtx cfg ab post tailPost onExit sretPtr slicePtr dq bs
      intBytes afterInt afterDot fracBytes afterFrac remLen idx
      hbs_lt hsp_int hai hsp_frac hrem_idx hidx_le hrem_le hPost
      (b :: rest) off mant (by simp) hdrop hoff hsp2 hmant

private theorem pn_blk18_wp
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → SepProp)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (sretPtr slicePtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (intBytes afterInt afterDot fracBytes afterFrac : List (BitVec 8))
    (remLen idx : Nat)
    (hbs_lt : bs.length < 2 ^ 62)
    (hsp_int : spanBytes isAsciiDigitB bs = (intBytes, afterInt))
    (hai : afterInt = 0x2e#8 :: afterDot)
    (hsp_frac : spanBytes isAsciiDigitB afterDot = (fracBytes, afterFrac))
    (hrem_idx : afterInt.length = remLen - idx)
    (hidx_le : idx + 1 ≤ remLen) (hrem_le : remLen ≤ bs.length)
    (hPost : (PnOptionAt sretPtr (pureParseNumber bs) ∗ ptsTo slicePtr dq bs) ⊢ post []) :
    ∀ (n : Nat) (cur : List (BitVec 8)) (off : Nat) (mant : BitVec 64),
      cur.length ≤ n →
      8 ≤ cur.length →
      bs.drop off = cur →
      off + cur.length = bs.length →
      (spanBytes isAsciiDigitB cur).2 = afterFrac →
      foldDigits64 mant (spanBytes isAsciiDigitB cur).1 = foldDigits64 0#64 (intBytes ++ fracBytes) →
      (ptsToUninit sretPtr 24 ∗ ptsTo slicePtr dq bs) ⊢
        wpBlockTerm arm64V4Arch .erased envCtx cfg parseNumber_l2 ab post tailPost onExit
          18 [.int .w64 slicePtr, .int .w64 (BitVec.ofNat 64 bs.length),
              .int .w64 0x05f5e100#64, .int .w64 10#64,
              .int .w64 sretPtr, .int .w64 mant, .int .w64 (BitVec.ofNat 64 afterInt.length),
              .int .w64 (BitVec.ofNat 64 remLen), .int .w64 0xcfcfcfcfcfcfcfd0#64,
              .int .w64 (BitVec.ofNat 64 idx), .int .w64 (slicePtr + BitVec.ofNat 64 off),
              .int .w64 (BitVec.ofNat 64 cur.length), .int .w64 0x4646464646464646#64,
              .int .w64 0x000f424000000064#64, .int .w64 0x0000271000000001#64] := by
  intro n
  induction n with
  | zero => intro cur _ _ hle h8; omega
  | succ n ih =>
    intro cur off mant hle h8 hdrop hoff hsp2 hmant
    obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, rest, hcur⟩ := pn_list_len8_exists h8
    subst hcur
    have hoff8 : off + 8 ≤ bs.length := by simp at hoff; omega
    have hslice8 : (bs.drop off).take 8 = [b0, b1, b2, b3, b4, b5, b6, b7] := by
      rw [hdrop]; rfl
    refine wpBlockTerm_enter envCtx cfg parseNumber_l2 ab _ _ onExit 18 _ _ _ _ rfl _ ?_
    refine Entails.trans (by sep_perm)
      (wpOps_load_u64_raw_at_erased _ _ _ _ _ _ _ _ _ slicePtr dq bs off
        (by exact (pn_blk18_step envCtx.symAddr ab cfg.tlsBase slicePtr (BitVec.ofNat 64 bs.length) 0x05f5e100#64 10#64
            sretPtr mant (BitVec.ofNat 64 afterInt.length) (BitVec.ofNat 64 remLen)
            0xcfcfcfcfcfcfcfd0#64 (BitVec.ofNat 64 idx) (slicePtr + BitVec.ofNat 64 off)
            (BitVec.ofNat 64 (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest).length)
            0x4646464646464646#64 0x000f424000000064#64 0x0000271000000001#64 0#64).1)
        hoff8 ?_)
    rw [hslice8]
    generalize hw : Arm64.word64OfBytesLE [b0, b1, b2, b3, b4, b5, b6, b7] 0 = w
    have h18 := pn_blk18_step envCtx.symAddr ab cfg.tlsBase slicePtr (BitVec.ofNat 64 bs.length) 0x05f5e100#64 10#64
      sretPtr mant (BitVec.ofNat 64 afterInt.length) (BitVec.ofNat 64 remLen)
      0xcfcfcfcfcfcfcfd0#64 (BitVec.ofNat 64 idx) (slicePtr + BitVec.ofNat 64 off)
      (BitVec.ofNat 64 (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest).length)
      0x4646464646464646#64 0x000f424000000064#64 0x0000271000000001#64 w
    dsimp only at h18
    refine wpOps_skipPure_direct rfl ?_
    apply wpOps_nil_erased; apply wpTerm_condBr_erased
    rw [h18.2.1, h18.2.2.1, h18.2.2.2]
    by_cases hall : isAsciiDigitB b0 = true ∧ isAsciiDigitB b1 = true ∧ isAsciiDigitB b2 = true ∧
                    isAsciiDigitB b3 = true ∧ isAsciiDigitB b4 = true ∧ isAsciiDigitB b5 = true ∧
                    isAsciiDigitB b6 = true ∧ isAsciiDigitB b7 = true
    · rcases hall with ⟨d0, d1, d2, d3, d4, d5, d6, d7⟩
      have hcond : (!((((w + 0x4646464646464646#64) ||| (w + 0xcfcfcfcfcfcfcfd0#64)) &&&
          0x8080808080808080#64) == 0#64)) = false := by
        rw [← hw]; exact pn_swar_bne_false b0 b1 b2 b3 b4 b5 b6 b7 d0 d1 d2 d3 d4 d5 d6 d7
      refine entails_ite_false hcond ?_
      -- Block 19
      have h19 := pn_blk19_step envCtx.symAddr ab cfg.tlsBase slicePtr (BitVec.ofNat 64 bs.length) 0x05f5e100#64 10#64
        (w + 0xcfcfcfcfcfcfcfd0#64) sretPtr mant (BitVec.ofNat 64 afterInt.length)
        (BitVec.ofNat 64 remLen) 0xcfcfcfcfcfcfcfd0#64 (BitVec.ofNat 64 idx)
        (slicePtr + BitVec.ofNat 64 off)
        (BitVec.ofNat 64 (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest).length)
        0x4646464646464646#64 0x000f424000000064#64 0x0000271000000001#64
      dsimp only at h19
      refine wpBlockTerm_enter envCtx cfg parseNumber_l2 ab _ _ onExit 19 _ _ _ _ rfl _ ?_
      refine wpOps_skipPure_direct rfl ?_
      apply wpOps_nil_erased; apply wpTerm_condBr_erased
      rw [h19.1, h19.2.1, h19.2.2]
      have hmant_swar : mant * 0x05f5e100#64 +
          (((((w + 0xcfcfcfcfcfcfcfd0#64) * 10#64 + ((w + 0xcfcfcfcfcfcfcfd0#64) >>> 8)) &&& 0x000000ff000000ff#64) *
            0x000f424000000064#64 +
           ((((w + 0xcfcfcfcfcfcfcfd0#64) * 10#64 + ((w + 0xcfcfcfcfcfcfcfd0#64) >>> 8)) >>> 16) &&& 0x000000ff000000ff#64) *
            0x0000271000000001#64) >>> 32) =
          foldDigits64 mant [b0, b1, b2, b3, b4, b5, b6, b7] := by
        rw [← hw]
        exact foldDigits64_eight_swar mant b0 b1 b2 b3 b4 b5 b6 b7 d0 d1 d2 d3 d4 d5 d6 d7
      rw [hmant_swar,
          pn_bv64_sub8_of_ge8 (by simp) (by omega),
          show (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest).length - 8 = rest.length by simp,
          show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
          pn_bv64_add_assoc_ofNat, pn_bv64_ugt7_iff rest.length (by simp at hoff; omega)]
      have hdrop8 : bs.drop (off + 8) = rest := by
        have h1 : bs.drop (off + 8) = (bs.drop off).drop 8 := by rw [List.drop_drop, Nat.add_comm]
        rw [h1, hdrop]; rfl
      have hsp2_rest : (spanBytes isAsciiDigitB rest).2 = afterFrac := by
        simp only [spanBytes, d0, d1, d2, d3, d4, d5, d6, d7, ↓reduceIte] at hsp2; exact hsp2
      have hmant_rest : foldDigits64 (foldDigits64 mant [b0, b1, b2, b3, b4, b5, b6, b7])
          (spanBytes isAsciiDigitB rest).1 = foldDigits64 0#64 (intBytes ++ fracBytes) := by
        simp only [spanBytes, d0, d1, d2, d3, d4, d5, d6, d7, ↓reduceIte] at hmant
        simpa [foldDigits64, List.foldl_cons] using hmant
      by_cases h8' : 8 ≤ rest.length
      · simp only [h8', decide_true, ↓reduceIte]
        refine Entails.trans (by sep_perm)
          (ih rest (off + 8) (foldDigits64 mant [b0, b1, b2, b3, b4, b5, b6, b7])
            (by simp at hle; omega) h8' hdrop8 (by simp at hoff; omega) hsp2_rest hmant_rest)
      · simp only [h8', decide_false, Bool.false_eq_true, ↓reduceIte]
        refine Entails.trans (by sep_perm)
          (pn_blk20_wp envCtx cfg ab post tailPost onExit sretPtr slicePtr dq bs
            intBytes afterInt afterDot fracBytes afterFrac remLen idx (off + 8) rest
            (foldDigits64 mant [b0, b1, b2, b3, b4, b5, b6, b7])
            hbs_lt hsp_int hai hsp_frac hrem_idx hidx_le hrem_le
            hdrop8 (by simp at hoff; omega) hsp2_rest hmant_rest hPost)
    · have hcond : (!((((w + 0x4646464646464646#64) ||| (w + 0xcfcfcfcfcfcfcfd0#64)) &&&
          0x8080808080808080#64) == 0#64)) = true := by
        rw [← hw]; exact pn_swar_bne_true b0 b1 b2 b3 b4 b5 b6 b7 hall
      refine entails_ite_true hcond ?_
      -- Block 21 -> Block 22
      refine wpBlockTerm_enter envCtx cfg parseNumber_l2 ab _ _ onExit 21 _ _ _ _ rfl _ ?_
      refine wpOps_skipPure_direct rfl ?_
      apply wpOps_nil_erased; apply wpTerm_br_erased; v4_eval
      rw [BitVec.zero_or, pn_bv64_add_assoc_ofNat, hoff]
      refine Entails.trans (by sep_perm)
        (pn_blk22_wp envCtx cfg ab post tailPost onExit sretPtr slicePtr dq bs
          intBytes afterInt afterDot fracBytes afterFrac remLen idx
          hbs_lt hsp_int hai hsp_frac hrem_idx hidx_le hrem_le hPost
          (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest) off mant
          (by simp) hdrop hoff hsp2 hmant)

/-! ## 5. Exported Post-Integer Entry Points (`B15` and `B10`) -/

theorem pn_blk15_wp
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → SepProp)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (sretPtr slicePtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (intBytes afterInt : List (BitVec 8)) (b0 : BitVec 8) (afterRest : List (BitVec 8))
    (remLen idx off : Nat)
    (hbs_lt : bs.length < 2 ^ 62)
    (hsp_int : spanBytes isAsciiDigitB bs = (intBytes, afterInt))
    (hai : afterInt = b0 :: afterRest)
    (hrem_idx : afterInt.length = remLen - idx)
    (hidx_lt : idx < remLen) (hrem_le : remLen ≤ bs.length)
    (hdrop : bs.drop off = afterInt)
    (hoff : off + afterInt.length = bs.length)
    (hPost : (PnOptionAt sretPtr (pureParseNumber bs) ∗ ptsTo slicePtr dq bs) ⊢ post []) :
    (ptsToUninit sretPtr 24 ∗ ptsTo slicePtr dq bs) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg parseNumber_l2 ab post tailPost onExit
        15 [.int .w64 slicePtr, .int .w64 (BitVec.ofNat 64 bs.length),
            .int .w64 sretPtr, .int .w64 (foldDigits64 0#64 intBytes),
            .int .w64 (slicePtr + BitVec.ofNat 64 (off - idx)),
            .int .w64 (BitVec.ofNat 64 remLen), .int .w64 (BitVec.ofNat 64 idx),
            .int .w64 (BitVec.zeroExtend 64 b0)] := by
  have hbs_len : intBytes.length + afterInt.length = bs.length := by
    have h := congrArg List.length (pn_spanBytes_eq_append isAsciiDigitB bs)
    rw [hsp_int, List.length_append] at h; exact h
  have hidx_le_off : idx ≤ off := by omega
  have hptr_eq : slicePtr + BitVec.ofNat 64 (off - idx) + BitVec.ofNat 64 idx =
      slicePtr + BitVec.ofNat 64 off := by
    rw [pn_bv64_add_assoc_ofNat, Nat.sub_add_cancel hidx_le_off]
  have hsub_eq : BitVec.ofNat 64 remLen - BitVec.ofNat 64 idx = BitVec.ofNat 64 afterInt.length := by
    rw [hrem_idx]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : remLen < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : remLen - idx < 2 ^ 64)]
    have hlt' : remLen < 18446744073709551616 := by omega
    omega
  refine wpBlockTerm_enter envCtx cfg parseNumber_l2 ab _ _ onExit 15 _ _ _ _ rfl _ ?_
  refine wpOps_skipPure_direct rfl ?_
  apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
  rw [pn_bv8_zext64_trunc32, show (0x2e#32 : BitVec 32) = BitVec.zeroExtend 32 0x2e#8 from rfl,
      bne, pn_bv8_zext32_eq_iff, hptr_eq, hsub_eq]
  by_cases hdot : b0 == 0x2e#8
  · simp only [hdot, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hb0 : b0 = 0x2e#8 := beq_iff_eq.mp hdot
    subst hb0
    cases hspf : spanBytes isAsciiDigitB afterRest with
    | mk fracBytes afterFrac =>
      have hdrop1 : bs.drop (off + 1) = afterRest := by
        rw [← List.drop_drop, hdrop, hai]; rfl
      have hoff1 : off + 1 + afterRest.length = bs.length := by
        rw [hai] at hoff; simp at hoff; omega
      have hsp2 : (spanBytes isAsciiDigitB afterRest).2 = afterFrac := by rw [hspf]
      have hmant_f : foldDigits64 (foldDigits64 0#64 intBytes) (spanBytes isAsciiDigitB afterRest).1 =
          foldDigits64 0#64 (intBytes ++ fracBytes) := by
        rw [hspf, foldDigits64_append]
      -- Block 16
      refine wpBlockTerm_enter envCtx cfg parseNumber_l2 ab _ _ onExit 16 _ _ _ _ rfl _ ?_
      refine wpOps_skipPure_direct rfl ?_
      apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
      rw [pn_bv64_add_ofNat_succ,
          pn_bv64_not_add_sub (by omega : idx + 1 ≤ remLen) (by omega),
          show remLen - idx - 1 = afterRest.length by rw [← hrem_idx, hai]; simp,
          pn_bv64_slt_9_iff afterInt.length (by omega)]
      by_cases hlt9 : afterInt.length < 9
      · simp only [hlt9, decide_true, ↓reduceIte]
        exact pn_blk20_wp envCtx cfg ab post tailPost onExit sretPtr slicePtr dq bs
          intBytes afterInt afterRest fracBytes afterFrac remLen idx (off + 1) afterRest
          (foldDigits64 0#64 intBytes) hbs_lt hsp_int hai hspf hrem_idx (by omega) hrem_le
          hdrop1 hoff1 hsp2 hmant_f hPost
      · simp only [hlt9, decide_false, Bool.false_eq_true, ↓reduceIte]
        have hge8 : 8 ≤ afterRest.length := by rw [hai] at hlt9; simp at hlt9; omega
        -- Block 17 -> Block 18
        have h17 := pn_blk17_step envCtx.symAddr ab cfg.tlsBase slicePtr (BitVec.ofNat 64 bs.length) sretPtr
          (foldDigits64 0#64 intBytes) (BitVec.ofNat 64 afterInt.length)
          (BitVec.ofNat 64 remLen) (BitVec.ofNat 64 idx)
          (slicePtr + BitVec.ofNat 64 (off + 1)) (BitVec.ofNat 64 afterRest.length)
        dsimp only at h17
        refine wpBlockTerm_enter envCtx cfg parseNumber_l2 ab _ _ onExit 17 _ _ _ _ rfl _ ?_
        refine wpOps_skipPure_direct rfl ?_
        apply wpOps_nil_erased; apply wpTerm_br_erased
        rw [h17, pn_b17_c_e8, pn_b17_c_sub, pn_b17_c_m100, pn_b17_c_m1]
        exact pn_blk18_wp envCtx cfg ab post tailPost onExit sretPtr slicePtr dq bs
          intBytes afterInt afterRest fracBytes afterFrac remLen idx
          hbs_lt hsp_int hai hspf hrem_idx (by omega) hrem_le hPost
          afterRest.length afterRest (off + 1) (foldDigits64 0#64 intBytes)
          (Nat.le_refl _) hge8 hdrop1 hoff1 hsp2 hmant_f
  · have hndot : (b0 == 0x2e#8) = false := by cases h : (b0 == 0x2e#8) <;> simp_all
    have hb0_ne : b0 ≠ 0x2e#8 := fun h => by subst h; simp at hndot
    simp only [hndot, Bool.not_false, ↓reduceIte]
    -- Block 36
    refine wpBlockTerm_enter envCtx cfg parseNumber_l2 ab _ _ onExit 36 _ _ _ _ rfl _ ?_
    refine wpOps_skipPure_direct rfl ?_
    apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
    have hcnt36 : 0#64 + BitVec.ofNat 64 idx + (BitVec.ofNat 64 bs.length - BitVec.ofNat 64 remLen) =
        BitVec.ofNat 64 intBytes.length := by
      have h3 : idx ≤ intBytes.length := by omega
      rw [show bs.length = (intBytes.length - idx) + remLen by omega, BitVec.zero_add,
          BitVec.ofNat_add, BitVec.sub_eq_add_neg]
      have h : BitVec.ofNat 64 idx + (BitVec.ofNat 64 (intBytes.length - idx) + BitVec.ofNat 64 remLen + -BitVec.ofNat 64 remLen) =
          (BitVec.ofNat 64 idx + BitVec.ofNat 64 (intBytes.length - idx)) + (BitVec.ofNat 64 remLen + -BitVec.ofNat 64 remLen) := by ac_rfl
      rw [h, bv64_add_neg, BitVec.add_zero, ← BitVec.ofNat_add, Nat.add_sub_cancel' h3]
    rw [hcnt36, hsub_eq, show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl,
        pn_bv64_eq_iff (by omega) (by decide)]
    have hmatch_nil : (match afterInt with | 0x2e#8 :: afterDot => spanBytes isAsciiDigitB afterDot | _ => ([], afterInt)) =
        ([], afterInt) := by
      rw [hai]
      split
      · next _ h => injection h with h1 _; exact absurd h1 hb0_ne
      · rfl
    rw [pn_pureParseNumber_nodot hsp_int hai hb0_ne] at hPost
    by_cases hi0 : intBytes.length = 0
    · simp only [hi0, decide_true, ↓reduceIte]
      simp only [hi0, beq_self_eq_true, ↓reduceIte] at hPost
      exact pn_blk56_wp envCtx cfg ab post tailPost onExit sretPtr slicePtr dq bs hPost
    · simp only [hi0, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hbeq : (intBytes.length == 0) = false := by simp [hi0]
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hPost
      have hzero_neg : (0#64 : BitVec 64) = -BitVec.ofNat 64 ([] : List (BitVec 8)).length := rfl
      have hcnt_nil : BitVec.ofNat 64 intBytes.length =
          BitVec.ofNat 64 (intBytes.length + ([] : List (BitVec 8)).length) := rfl
      rw [hzero_neg, hcnt_nil]
      exact pn_blk37_wp envCtx cfg ab post tailPost onExit sretPtr slicePtr dq bs
        intBytes afterInt [] afterInt (foldDigits64 0#64 intBytes) off
        hbs_lt hmatch_nil.symm hsp_int (by simp; omega) hdrop hoff hPost

theorem pn_blk10_wp
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → SepProp)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (sretPtr slicePtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (hbs_lt : bs.length < 2 ^ 62)
    (hsp_int : spanBytes isAsciiDigitB bs = (bs, []))
    (hPost : (PnOptionAt sretPtr (pureParseNumber bs) ∗ ptsTo slicePtr dq bs) ⊢ post []) :
    (ptsToUninit sretPtr 24 ∗ ptsTo slicePtr dq bs) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg parseNumber_l2 ab post tailPost onExit
        10 [.int .w64 slicePtr, .int .w64 (BitVec.ofNat 64 bs.length),
            .int .w64 sretPtr, .int .w64 (foldDigits64 0#64 bs)] := by
  refine wpBlockTerm_enter envCtx cfg parseNumber_l2 ab _ _ onExit 10 _ _ _ _ rfl _ ?_
  refine wpOps_skipPure_direct rfl ?_
  apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
  rw [show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl,
      pn_bv64_eq_iff (by omega) (by decide)]
  dsimp only [pureParseNumber] at hPost
  rw [hsp_int] at hPost; dsimp only at hPost
  simp only [List.length_nil, Nat.add_zero, List.append_nil] at hPost
  by_cases h0 : bs.length = 0
  · simp only [h0, decide_true, ↓reduceIte]
    simp only [h0, beq_self_eq_true, ↓reduceIte] at hPost
    exact pn_blk56_wp envCtx cfg ab post tailPost onExit sretPtr slicePtr dq bs hPost
  · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hbeq : (bs.length == 0) = false := by simp [h0]
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hPost
    -- Block 11 -> Block 12
    refine wpBlockTerm_enter envCtx cfg parseNumber_l2 ab _ _ onExit 11 _ _ _ _ rfl _ ?_
    refine wpOps_skipPure_direct rfl ?_
    apply wpOps_nil_erased; apply wpTerm_br_erased; v4_eval
    rw [BitVec.zero_or]
    have h12 := pn_blk12_wp envCtx cfg ab post tailPost onExit sretPtr slicePtr dq bs
      bs [] [] (foldDigits64 0#64 bs) 0#64 0#64 true hbs_lt hsp_int rfl
      (by simp; omega) (by simpa [List.length_nil, Nat.add_zero] using hPost)
    simpa only [List.length_nil, Nat.add_zero, BitVec.ofNat_eq_ofNat, ↓reduceIte] using h12

end VerifiedLibraries.RustStd
