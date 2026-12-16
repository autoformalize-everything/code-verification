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
public import VerifiedLibraries.RustStd.Proofs.Float.Dec2FltParseNumExpV4

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open ProofLib.V4 ProofLib.V4.Shallow ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open VerifiedLibraries.RustStd.Pure.Float.Dec2Flt

/-! ## 1. Pure Helpers & Fast `rfl` Step Lemmas (`B1`, `B2`, `B3`, `B8`, `B9`) -/

private theorem pn_bv64_ult8_iff (n : Nat) (hn : n < 2 ^ 64) :
    BitVec.ult (BitVec.ofNat 64 n) 8#64 = decide (n < 8) := by
  rw [BitVec.ult_eq_decide]
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, show (8#64 : BitVec 64).toNat = 8 from rfl]

private theorem pn_bv64_ugt7_iff' (n : Nat) (hn : n < 2 ^ 64) :
    BitVec.ult 7#64 (BitVec.ofNat 64 n) = decide (8 ≤ n) := by
  rw [BitVec.ult_eq_decide]
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, show (7#64 : BitVec 64).toNat = 7 from rfl]
  by_cases h : 8 ≤ n <;> simp [h] <;> omega

private theorem pn_bv64_sub8_of_ge8' {n : Nat} (h8 : 8 ≤ n) (hlt : n < 2 ^ 64) :
    BitVec.ofNat 64 n - 8#64 = BitVec.ofNat 64 (n - 8) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega : n - 8 < 2 ^ 64)]
  have hlt' : n < 18446744073709551616 := hlt
  change (18446744073709551616 - 8 + n) % 18446744073709551616 = n - 8
  omega

private theorem pn_list_len8_exists' {α : Type} {xs : List α} (h : 8 ≤ xs.length) :
    ∃ b0 b1 b2 b3 b4 b5 b6 b7 rest, xs = b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest := by
  rcases xs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, rest⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals simp at h
  exact ⟨b0, b1, b2, b3, b4, b5, b6, b7, rest, rfl⟩

private theorem pn_b1_c_e8 :
    BitVec.zeroExtend 64 (bvInsertBits 16 16 (0x0000e100#32 : BitVec 32) 0x000005f5#32) = 0x05f5e100#64 := by
  decide

private theorem pn_b1_c_sub :
    bvInsertBits 0 16 (0xcfcfcfcfcfcfcfcf#64 : BitVec 64) 0x000000000000cfd0#64 = 0xcfcfcfcfcfcfcfd0#64 := by
  decide

private theorem pn_b1_c_m100 :
    bvInsertBits 48 16 (bvInsertBits 32 16 (0x0000000000000064#64 : BitVec 64) 0x0000000000004240#64)
      0x000000000000000f#64 = 0x000f424000000064#64 := by
  decide

private theorem pn_b1_c_m1 :
    bvInsertBits 32 16 (0x0000000000000001#64 : BitVec 64) 0x0000000000002710#64 = 0x0000271000000001#64 := by
  decide

private theorem pn_blk1_step (sym : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    (p0 p1 p2 : BitVec 64) :
    let init : List Val := [.int .w64 p0, .int .w64 p1, .int .w64 p2]
    let env := evalPureOps sym ab tls
      [(CorePureOp.const W.w64 0x64#64, []),
       (CorePureOp.const W.w64 0xcfcfcfcfcfcfcfcf#64, []),
       (CorePureOp.const W.w64 0x4240#64, []),
       (CorePureOp.insertBits W.w64 32 16, [2, 0]),
       (CorePureOp.const W.w64 1#64, []),
       (CorePureOp.const W.w32 0xe100#32, []),
       (CorePureOp.const W.w64 0#64, []),
       (CorePureOp.const W.w64 0xcfd0#64, []),
       (CorePureOp.insertBits W.w64 0 16, [6, 0]),
       (CorePureOp.const W.w64 0x4646464646464646#64, []),
       (CorePureOp.const W.w64 0xf#64, []),
       (CorePureOp.insertBits W.w64 48 16, [7, 0]),
       (CorePureOp.const W.w64 0x2710#64, []),
       (CorePureOp.insertBits W.w64 32 16, [8, 0]),
       (CorePureOp.const W.w32 0x5f5#32, []),
       (CorePureOp.insertBits W.w32 16 16, [9, 0]),
       (CorePureOp.zext W.w32 W.w64, [0]),
       (CorePureOp.const W.w64 0xa#64, []),
       (CorePureOp.const W.w64 0#64, []),
       (CorePureOp.bin BinOp.or W.w64, [0, 21]),
       (CorePureOp.const W.w64 0#64, []),
       (CorePureOp.bin BinOp.or W.w64, [0, 22])] init.reverse
    envGetList env [24, 23, 22, 15, 2, 0, 13, 12, 10, 8, 5, 4] =
      [.int .w64 p0, .int .w64 p1, .int .w64 p2, .int .w64 0#64,
       .int .w64 (0#64 ||| p0), .int .w64 (0#64 ||| p1),
       .int .w64 (bvInsertBits 0 16 (0xcfcfcfcfcfcfcfcf#64 : BitVec 64) 0x000000000000cfd0#64),
       .int .w64 0x4646464646464646#64,
       .int .w64 (bvInsertBits 48 16 (bvInsertBits 32 16 (0x0000000000000064#64 : BitVec 64) 0x0000000000004240#64) 0x000000000000000f#64),
       .int .w64 (bvInsertBits 32 16 (0x0000000000000001#64 : BitVec 64) 0x0000000000002710#64),
       .int .w64 (BitVec.zeroExtend 64 (bvInsertBits 16 16 (0x0000e100#32 : BitVec 32) 0x000005f5#32)),
       .int .w64 10#64] := rfl

private theorem pn_blk2_step (sym : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 w : BitVec 64) :
    let init : List Val :=
      [.int .w64 p0, .int .w64 p1, .int .w64 p2, .int .w64 p3, .int .w64 p4, .int .w64 p5,
       .int .w64 p6, .int .w64 p7, .int .w64 p8, .int .w64 p9, .int .w64 p10, .int .w64 p11]
    let env := evalPureOps sym ab tls
      [(CorePureOp.bin BinOp.add W.w64, [0, 5]),
       (CorePureOp.bin BinOp.add W.w64, [1, 7]),
       (CorePureOp.bin BinOp.or W.w64, [1, 0]),
       (CorePureOp.const W.w64 0x8080808080808080#64, []),
       (CorePureOp.bin BinOp.and W.w64, [1, 0]),
       (CorePureOp.const W.w64 0#64, []),
       (CorePureOp.cmp CmpPred.ne W.w64, [1, 0])] (.int .w64 w :: init.reverse)
    (envGet init.reverse 7).as64 = p4 ∧
    (envGet env 0).asBool = !((((w + p7) ||| (w + p6)) &&& 0x8080808080808080#64) == 0#64) ∧
    envGetList env [19, 18, 17, 16, 15, 14] =
      [.int .w64 p0, .int .w64 p1, .int .w64 p2, .int .w64 p3, .int .w64 p4, .int .w64 p5] ∧
    envGetList env [19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 5] =
      [.int .w64 p0, .int .w64 p1, .int .w64 p2, .int .w64 p3, .int .w64 p4, .int .w64 p5,
       .int .w64 p6, .int .w64 p7, .int .w64 p8, .int .w64 p9, .int .w64 p10, .int .w64 p11,
       .int .w64 (w + p6)] :=
  ⟨rfl, rfl, rfl, rfl⟩

private theorem pn_blk3_step (sym : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 : BitVec 64) :
    let init : List Val :=
      [.int .w64 p0, .int .w64 p1, .int .w64 p2, .int .w64 p3, .int .w64 p4, .int .w64 p5,
       .int .w64 p6, .int .w64 p7, .int .w64 p8, .int .w64 p9, .int .w64 p10, .int .w64 p11, .int .w64 p12]
    let env := evalPureOps sym ab tls
      [(CorePureOp.bin BinOp.mul W.w64, [0, 1]),
       (CorePureOp.const W.w64 8#64, []),
       (CorePureOp.bin BinOp.sub W.w64, [9, 0]),
       (CorePureOp.const W.w64 8#64, []),
       (CorePureOp.bin BinOp.add W.w64, [12, 0]),
       (CorePureOp.const W.w64 7#64, []),
       (CorePureOp.bin BinOp.mul W.w64, [15, 8]),
       (CorePureOp.const W.w64 8#64, []),
       (CorePureOp.bin BinOp.lshr W.w64, [8, 0]),
       (CorePureOp.bin BinOp.add W.w64, [8, 0]),
       (CorePureOp.const W.w64 0x000000ff000000ff#64, []),
       (CorePureOp.bin BinOp.and W.w64, [1, 0]),
       (CorePureOp.const W.w64 16#64, []),
       (CorePureOp.bin BinOp.lshr W.w64, [3, 0]),
       (CorePureOp.bin BinOp.mul W.w64, [2, 18]),
       (CorePureOp.const W.w64 0x000000ff000000ff#64, []),
       (CorePureOp.bin BinOp.and W.w64, [2, 0]),
       (CorePureOp.bin BinOp.mul W.w64, [0, 20]),
       (CorePureOp.bin BinOp.add W.w64, [3, 0]),
       (CorePureOp.const W.w64 32#64, []),
       (CorePureOp.bin BinOp.lshr W.w64, [1, 0]),
       (CorePureOp.bin BinOp.add W.w64, [14, 0]),
       (CorePureOp.cmp CmpPred.ugt W.w64, [19, 16])] init.reverse
    let part1 := p12 * p11 + (p12 >>> 8)
    let m := (part1 &&& 0x000000ff000000ff#64) * p8 +
             ((part1 >>> 16) &&& 0x000000ff000000ff#64) * p9
    let mant' := p3 * p10 + (m >>> 32)
    (envGet env 0).asBool = BitVec.ult 7#64 (p5 - 8#64) ∧
    envGetList env [35, 34, 33, 1, 18, 20, 29, 28, 27, 26, 25, 24] =
      [.int .w64 p0, .int .w64 p1, .int .w64 p2, .int .w64 mant',
       .int .w64 (p4 + 8#64), .int .w64 (p5 - 8#64),
       .int .w64 p6, .int .w64 p7, .int .w64 p8, .int .w64 p9, .int .w64 p10, .int .w64 p11] ∧
    envGetList env [35, 34, 33, 1, 18, 20] =
      [.int .w64 p0, .int .w64 p1, .int .w64 p2, .int .w64 mant',
       .int .w64 (p4 + 8#64), .int .w64 (p5 - 8#64)] :=
  ⟨rfl, rfl, rfl⟩

private theorem pn_blk8_step (sym : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    (p0 p1 p2 p3 p4 p5 p6 p7 : BitVec 64) (b : BitVec 8) :
    let init : List Val :=
      [.int .w64 p0, .int .w64 p1, .int .w64 p2, .int .w64 p3,
       .int .w64 p4, .int .w64 p5, .int .w64 p6, .int .w64 p7]
    let envPre := evalPureOps sym ab tls
      [(CorePureOp.bin BinOp.add W.w64, [3, 0])] init.reverse
    let env := evalPureOps sym ab tls
      [(CorePureOp.zext W.w8 W.w64, [0]),
       (CorePureOp.zext W.w8 W.w32, [1]),
       (CorePureOp.const W.w32 0x30#32, []),
       (CorePureOp.bin BinOp.sub W.w32, [1, 0]),
       (CorePureOp.zext W.w32 W.w64, [0]),
       (CorePureOp.const W.w32 9#32, []),
       (CorePureOp.cmp CmpPred.ugt W.w32, [2, 0])] (.int .w8 b :: envPre)
    (envGet envPre 0).as64 = p4 + p7 ∧
    (envGet env 0).asBool = BitVec.ult 9#32 (BitVec.zeroExtend 32 b - 0x30#32) ∧
    envGetList env [16, 15, 14, 13, 12, 11, 9, 6] =
      [.int .w64 p0, .int .w64 p1, .int .w64 p2, .int .w64 p3,
       .int .w64 p4, .int .w64 p5, .int .w64 p7, .int .w64 (BitVec.zeroExtend 64 b)] ∧
    envGetList env [16, 15, 14, 13, 12, 11, 10, 9, 2] =
      [.int .w64 p0, .int .w64 p1, .int .w64 p2, .int .w64 p3,
       .int .w64 p4, .int .w64 p5, .int .w64 p6, .int .w64 p7,
       .int .w64 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b - 0x30#32))] :=
  ⟨rfl, rfl, rfl, rfl⟩

private theorem pn_blk9_step (sym : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    (p0 p1 p2 p3 p4 p5 p6 p7 p8 : BitVec 64) :
    let init : List Val :=
      [.int .w64 p0, .int .w64 p1, .int .w64 p2, .int .w64 p3, .int .w64 p4,
       .int .w64 p5, .int .w64 p6, .int .w64 p7, .int .w64 p8]
    let env := evalPureOps sym ab tls
      [(CorePureOp.bin BinOp.mul W.w64, [5, 2]),
       (CorePureOp.const W.w64 1#64, []),
       (CorePureOp.bin BinOp.add W.w64, [3, 0]),
       (CorePureOp.trunc W.w64 W.w8, [3]),
       (CorePureOp.zext W.w8 W.w64, [0]),
       (CorePureOp.bin BinOp.add W.w64, [4, 0]),
       (CorePureOp.cmp CmpPred.ne W.w64, [9, 3])] init.reverse
    let mant' := p3 * p6 + BitVec.zeroExtend 64 (BitVec.truncate 8 p8)
    (envGet env 0).asBool = !(p5 == p7 + 1#64) ∧
    envGetList env [15, 14, 13, 1, 11, 10, 9, 4] =
      [.int .w64 p0, .int .w64 p1, .int .w64 p2, .int .w64 mant',
       .int .w64 p4, .int .w64 p5, .int .w64 p6, .int .w64 (p7 + 1#64)] ∧
    envGetList env [15, 14, 13, 1] =
      [.int .w64 p0, .int .w64 p1, .int .w64 p2, .int .w64 mant'] :=
  ⟨rfl, rfl, rfl⟩

/-! ## 2. Integer Scalar Loop (`B7`/`B8`/`B9`) -/

private theorem pn_blk8_wp
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → SepProp)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (sretPtr slicePtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (intBytes afterInt : List (BitVec 8)) (remOff remLen : Nat)
    (hbs_lt : bs.length < 2 ^ 62)
    (hsp_int : spanBytes isAsciiDigitB bs = (intBytes, afterInt))
    (hrem_off : remOff + remLen = bs.length)
    (hPost : (PnOptionAt sretPtr (pureParseNumber bs) ∗ ptsTo slicePtr dq bs) ⊢ post []) :
    ∀ (cur : List (BitVec 8)) (idx : Nat) (mant : BitVec 64),
      cur ≠ [] →
      idx + cur.length = remLen →
      bs.drop (remOff + idx) = cur →
      (spanBytes isAsciiDigitB cur).2 = afterInt →
      foldDigits64 mant (spanBytes isAsciiDigitB cur).1 = foldDigits64 0#64 intBytes →
      (ptsToUninit sretPtr 24 ∗ ptsTo slicePtr dq bs) ⊢
        wpBlockTerm arm64V4Arch .erased envCtx cfg parseNumber_l2 ab post tailPost onExit
          8 [.int .w64 slicePtr, .int .w64 (BitVec.ofNat 64 bs.length),
             .int .w64 sretPtr, .int .w64 mant,
             .int .w64 (slicePtr + BitVec.ofNat 64 remOff),
             .int .w64 (BitVec.ofNat 64 remLen),
             .int .w64 10#64, .int .w64 (BitVec.ofNat 64 idx)] := by
  intro cur
  induction cur with
  | nil => intro _ _ hne; exact absurd rfl hne
  | cons b rest ih =>
    intro idx mant _ hidx hdrop hsp2 hmant
    have hoff_lt : remOff + idx < bs.length := by simp at hidx; omega
    have hget : bs.getD (remOff + idx) 0#8 = b := by
      have h1 := congrArg (fun (l : List (BitVec 8)) => l.getD 0 0#8) hdrop
      simpa [List.getD_eq_getElem?_getD, List.getElem?_drop] using h1
    have h8 := pn_blk8_step envCtx.symAddr ab cfg.tlsBase slicePtr (BitVec.ofNat 64 bs.length) sretPtr mant
      (slicePtr + BitVec.ofNat 64 remOff) (BitVec.ofNat 64 remLen) 10#64 (BitVec.ofNat 64 idx) b
    dsimp only at h8
    refine wpBlockTerm_enter envCtx cfg parseNumber_l2 ab _ _ onExit 8 _ _ _ _ rfl _ ?_
    refine wpOps_skipPure_direct rfl ?_
    refine Entails.trans (by sep_perm)
      (wpOps_load_byte_at_erased _ _ _ _ _ _ _ _ _ slicePtr dq bs (remOff + idx)
        (by rw [h8.1, pn_bv64_add_assoc_ofNat]) hoff_lt ?_)
    rw [hget]
    refine wpOps_skipPure_direct rfl ?_
    apply wpOps_nil_erased; apply wpTerm_condBr_erased
    rw [h8.2.1, h8.2.2.1, h8.2.2.2, pn_bv8_sub48_gt9_iff]
    by_cases hd : isAsciiDigitB b = true
    · simp only [hd, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have h9 := pn_blk9_step envCtx.symAddr ab cfg.tlsBase slicePtr (BitVec.ofNat 64 bs.length) sretPtr mant
        (slicePtr + BitVec.ofNat 64 remOff) (BitVec.ofNat 64 remLen) 10#64 (BitVec.ofNat 64 idx)
        (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b - 0x30#32))
      dsimp only at h9
      refine wpBlockTerm_enter envCtx cfg parseNumber_l2 ab _ _ onExit 9 _ _ _ _ rfl _ ?_
      refine wpOps_skipPure_direct rfl ?_
      apply wpOps_nil_erased; apply wpTerm_condBr_erased
      rw [h9.1, h9.2.1, h9.2.2, pn_bv8_sub48_trunc8_zext64 hd,
          show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
          ← BitVec.ofNat_add, pn_bv64_eq_iff (by omega) (by simp at hidx; omega)]
      let mant' := mant * 10#64 + BitVec.zeroExtend 64 (b - 0x30#8)
      have hmant_step : foldDigits64 mant' (spanBytes isAsciiDigitB rest).1 = foldDigits64 0#64 intBytes := by
        simp only [spanBytes, hd, ↓reduceIte, foldDigits64, List.foldl_cons] at hmant
        exact hmant
      have hsp2_rest : (spanBytes isAsciiDigitB rest).2 = afterInt := by
        simp only [spanBytes, hd, ↓reduceIte] at hsp2; exact hsp2
      cases rest with
      | nil =>
        have heq : remLen = idx + 1 := by simp at hidx; omega
        simp only [heq, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hai_nil : afterInt = [] := by rw [← hsp2_rest]; rfl
        have hint_eq : intBytes = bs := by
          have h := pn_spanBytes_eq_append isAsciiDigitB bs
          rw [hsp_int, hai_nil, List.append_nil] at h; exact h
        have hmant_eq : mant * 10#64 + BitVec.zeroExtend 64 (b - 0x30#8) = foldDigits64 0#64 bs := by
          rw [← hint_eq]; simpa [mant', spanBytes, foldDigits64] using hmant_step
        rw [hmant_eq]
        refine Entails.trans (by sep_perm)
          (pn_blk10_wp envCtx cfg ab post tailPost onExit sretPtr slicePtr dq bs hbs_lt
            (by rw [hint_eq, hai_nil] at hsp_int; exact hsp_int) hPost)
      | cons b2 rest2 =>
        have hne : remLen ≠ idx + 1 := by simp at hidx; omega
        simp only [hne, decide_false, Bool.not_false, ↓reduceIte]
        have hdrop1 : bs.drop (remOff + (idx + 1)) = b2 :: rest2 := by
          rw [show remOff + (idx + 1) = (remOff + idx) + 1 by omega, ← List.drop_drop, hdrop]; rfl
        refine Entails.trans (by sep_perm)
          (ih (idx + 1) mant' (by simp) (by simp at hidx ⊢; omega) hdrop1 hsp2_rest hmant_step)
    · have hnd : isAsciiDigitB b = false := by cases h : isAsciiDigitB b <;> simp_all
      simp only [hnd, Bool.not_false, ↓reduceIte]
      have hai_eq : afterInt = b :: rest := by rw [← hsp2]; simp [spanBytes, hnd]
      have hmant_eq : mant = foldDigits64 0#64 intBytes := by
        simpa [spanBytes, hnd, foldDigits64] using hmant
      rw [hmant_eq, show remOff = (remOff + idx) - idx by omega]
      refine Entails.trans (by sep_perm)
        (pn_blk15_wp envCtx cfg ab post tailPost onExit sretPtr slicePtr dq bs
          intBytes afterInt b rest remLen idx (remOff + idx)
          hbs_lt hsp_int hai_eq (by rw [hai_eq]; omega) (by simp at hidx; omega) (by omega)
          (by rw [hai_eq]; exact hdrop) (by rw [hai_eq]; omega) hPost)

private theorem pn_blk7_wp
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → SepProp)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (sretPtr slicePtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (intBytes afterInt : List (BitVec 8)) (remOff : Nat) (cur : List (BitVec 8)) (mant : BitVec 64)
    (hbs_lt : bs.length < 2 ^ 62)
    (hsp_int : spanBytes isAsciiDigitB bs = (intBytes, afterInt))
    (hcur_ne : cur ≠ [])
    (hdrop : bs.drop remOff = cur)
    (hrem_off : remOff + cur.length = bs.length)
    (hsp2 : (spanBytes isAsciiDigitB cur).2 = afterInt)
    (hmant : foldDigits64 mant (spanBytes isAsciiDigitB cur).1 = foldDigits64 0#64 intBytes)
    (hPost : (PnOptionAt sretPtr (pureParseNumber bs) ∗ ptsTo slicePtr dq bs) ⊢ post []) :
    (ptsToUninit sretPtr 24 ∗ ptsTo slicePtr dq bs) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg parseNumber_l2 ab post tailPost onExit
        7 [.int .w64 slicePtr, .int .w64 (BitVec.ofNat 64 bs.length),
           .int .w64 sretPtr, .int .w64 mant,
           .int .w64 (slicePtr + BitVec.ofNat 64 remOff),
           .int .w64 (BitVec.ofNat 64 cur.length)] := by
  refine wpBlockTerm_enter envCtx cfg parseNumber_l2 ab _ _ onExit 7 _ _ _ _ rfl _ ?_
  refine wpOps_skipPure_direct rfl ?_
  apply wpOps_nil_erased; apply wpTerm_br_erased; v4_eval
  exact pn_blk8_wp envCtx cfg ab post tailPost onExit sretPtr slicePtr dq bs
    intBytes afterInt remOff cur.length hbs_lt hsp_int hrem_off hPost
    cur 0 mant hcur_ne (Nat.zero_add _) (by simpa using hdrop) hsp2 hmant

/-! ## 3. Integer SWAR Loop (`B2`/`B3`/`B4`/`B5`) -/

private theorem pn_blk2_wp
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → SepProp)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (sretPtr slicePtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (intBytes afterInt : List (BitVec 8))
    (hbs_lt : bs.length < 2 ^ 62)
    (hsp_int : spanBytes isAsciiDigitB bs = (intBytes, afterInt))
    (hPost : (PnOptionAt sretPtr (pureParseNumber bs) ∗ ptsTo slicePtr dq bs) ⊢ post []) :
    ∀ (n : Nat) (cur : List (BitVec 8)) (off : Nat) (mant : BitVec 64),
      cur.length ≤ n →
      8 ≤ cur.length →
      bs.drop off = cur →
      off + cur.length = bs.length →
      (spanBytes isAsciiDigitB cur).2 = afterInt →
      foldDigits64 mant (spanBytes isAsciiDigitB cur).1 = foldDigits64 0#64 intBytes →
      (ptsToUninit sretPtr 24 ∗ ptsTo slicePtr dq bs) ⊢
        wpBlockTerm arm64V4Arch .erased envCtx cfg parseNumber_l2 ab post tailPost onExit
          2 [.int .w64 slicePtr, .int .w64 (BitVec.ofNat 64 bs.length),
             .int .w64 sretPtr, .int .w64 mant,
             .int .w64 (slicePtr + BitVec.ofNat 64 off),
             .int .w64 (BitVec.ofNat 64 cur.length),
             .int .w64 0xcfcfcfcfcfcfcfd0#64, .int .w64 0x4646464646464646#64,
             .int .w64 0x000f424000000064#64, .int .w64 0x0000271000000001#64,
             .int .w64 0x05f5e100#64, .int .w64 10#64] := by
  intro n
  induction n with
  | zero => intro cur _ _ hle h8; omega
  | succ n ih =>
    intro cur off mant hle h8 hdrop hoff hsp2 hmant
    obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, rest, hcur⟩ := pn_list_len8_exists' h8
    subst hcur
    have hoff8 : off + 8 ≤ bs.length := by simp at hoff; omega
    have hslice8 : (bs.drop off).take 8 = [b0, b1, b2, b3, b4, b5, b6, b7] := by
      rw [hdrop]; rfl
    refine wpBlockTerm_enter envCtx cfg parseNumber_l2 ab _ _ onExit 2 _ _ _ _ rfl _ ?_
    refine Entails.trans (by sep_perm)
      (wpOps_load_u64_raw_at_erased _ _ _ _ _ _ _ _ _ slicePtr dq bs off
        (by exact (pn_blk2_step envCtx.symAddr ab cfg.tlsBase slicePtr (BitVec.ofNat 64 bs.length) sretPtr mant
            (slicePtr + BitVec.ofNat 64 off)
            (BitVec.ofNat 64 (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest).length)
            0xcfcfcfcfcfcfcfd0#64 0x4646464646464646#64 0x000f424000000064#64
            0x0000271000000001#64 0x05f5e100#64 10#64 0#64).1)
        hoff8 ?_)
    rw [hslice8]
    generalize hw : Arm64.word64OfBytesLE [b0, b1, b2, b3, b4, b5, b6, b7] 0 = w
    have h2 := pn_blk2_step envCtx.symAddr ab cfg.tlsBase slicePtr (BitVec.ofNat 64 bs.length) sretPtr mant
      (slicePtr + BitVec.ofNat 64 off)
      (BitVec.ofNat 64 (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest).length)
      0xcfcfcfcfcfcfcfd0#64 0x4646464646464646#64 0x000f424000000064#64
      0x0000271000000001#64 0x05f5e100#64 10#64 w
    dsimp only at h2
    refine wpOps_skipPure_direct rfl ?_
    apply wpOps_nil_erased; apply wpTerm_condBr_erased
    rw [h2.2.1, h2.2.2.1, h2.2.2.2]
    by_cases hall : isAsciiDigitB b0 = true ∧ isAsciiDigitB b1 = true ∧ isAsciiDigitB b2 = true ∧
                    isAsciiDigitB b3 = true ∧ isAsciiDigitB b4 = true ∧ isAsciiDigitB b5 = true ∧
                    isAsciiDigitB b6 = true ∧ isAsciiDigitB b7 = true
    · rcases hall with ⟨d0, d1, d2, d3, d4, d5, d6, d7⟩
      have hcond : (!((((w + 0x4646464646464646#64) ||| (w + 0xcfcfcfcfcfcfcfd0#64)) &&&
          0x8080808080808080#64) == 0#64)) = false := by
        rw [← hw]; exact pn_swar_bne_false b0 b1 b2 b3 b4 b5 b6 b7 d0 d1 d2 d3 d4 d5 d6 d7
      refine entails_ite_false hcond ?_
      -- Block 3
      have h3 := pn_blk3_step envCtx.symAddr ab cfg.tlsBase slicePtr (BitVec.ofNat 64 bs.length) sretPtr mant
        (slicePtr + BitVec.ofNat 64 off)
        (BitVec.ofNat 64 (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest).length)
        0xcfcfcfcfcfcfcfd0#64 0x4646464646464646#64 0x000f424000000064#64
        0x0000271000000001#64 0x05f5e100#64 10#64 (w + 0xcfcfcfcfcfcfcfd0#64)
      dsimp only at h3
      refine wpBlockTerm_enter envCtx cfg parseNumber_l2 ab _ _ onExit 3 _ _ _ _ rfl _ ?_
      refine wpOps_skipPure_direct rfl ?_
      apply wpOps_nil_erased; apply wpTerm_condBr_erased
      rw [h3.1, h3.2.1, h3.2.2]
      have hmant_swar : mant * 0x05f5e100#64 +
          (((((w + 0xcfcfcfcfcfcfcfd0#64) * 10#64 + ((w + 0xcfcfcfcfcfcfcfd0#64) >>> 8)) &&& 0x000000ff000000ff#64) *
            0x000f424000000064#64 +
           ((((w + 0xcfcfcfcfcfcfcfd0#64) * 10#64 + ((w + 0xcfcfcfcfcfcfcfd0#64) >>> 8)) >>> 16) &&& 0x000000ff000000ff#64) *
            0x0000271000000001#64) >>> 32) =
          foldDigits64 mant [b0, b1, b2, b3, b4, b5, b6, b7] := by
        rw [← hw]
        exact foldDigits64_eight_swar mant b0 b1 b2 b3 b4 b5 b6 b7 d0 d1 d2 d3 d4 d5 d6 d7
      rw [hmant_swar,
          pn_bv64_sub8_of_ge8' (by simp) (by omega),
          show (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest).length - 8 = rest.length by simp,
          show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
          pn_bv64_add_assoc_ofNat, pn_bv64_ugt7_iff' rest.length (by simp at hoff; omega)]
      have hdrop8 : bs.drop (off + 8) = rest := by
        have h1 : bs.drop (off + 8) = (bs.drop off).drop 8 := by rw [List.drop_drop, Nat.add_comm]
        rw [h1, hdrop]; rfl
      have hsp2_rest : (spanBytes isAsciiDigitB rest).2 = afterInt := by
        simp only [spanBytes, d0, d1, d2, d3, d4, d5, d6, d7, ↓reduceIte] at hsp2; exact hsp2
      have hmant_rest : foldDigits64 (foldDigits64 mant [b0, b1, b2, b3, b4, b5, b6, b7])
          (spanBytes isAsciiDigitB rest).1 = foldDigits64 0#64 intBytes := by
        simp only [spanBytes, d0, d1, d2, d3, d4, d5, d6, d7, ↓reduceIte] at hmant
        simpa [foldDigits64, List.foldl_cons] using hmant
      by_cases h8' : 8 ≤ rest.length
      · simp only [h8', decide_true, ↓reduceIte]
        refine Entails.trans (by sep_perm)
          (ih rest (off + 8) (foldDigits64 mant [b0, b1, b2, b3, b4, b5, b6, b7])
            (by simp at hle; omega) h8' hdrop8 (by simp at hoff; omega) hsp2_rest hmant_rest)
      · simp only [h8', decide_false, Bool.false_eq_true, ↓reduceIte]
        -- Block 4: check rest.length != 0
        refine wpBlockTerm_enter envCtx cfg parseNumber_l2 ab _ _ onExit 4 _ _ _ _ rfl _ ?_
        refine wpOps_skipPure_direct rfl ?_
        apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
        rw [bne, show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl,
            pn_bv64_eq_iff (by simp at hoff; omega) (by decide)]
        cases rest with
        | nil =>
          simp only [List.length_nil, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          -- Block 5 -> Block 10
          refine wpBlockTerm_enter envCtx cfg parseNumber_l2 ab _ _ onExit 5 _ _ _ _ rfl _ ?_
          apply wpOps_nil_erased; apply wpTerm_br_erased; v4_eval
          have hai_nil : afterInt = [] := by rw [← hsp2_rest]; rfl
          have hint_eq : intBytes = bs := by
            have h := pn_spanBytes_eq_append isAsciiDigitB bs
            rw [hsp_int, hai_nil, List.append_nil] at h; exact h
          have hmant_eq : foldDigits64 mant [b0, b1, b2, b3, b4, b5, b6, b7] = foldDigits64 0#64 bs := by
            rw [← hint_eq]; simpa [spanBytes, foldDigits64] using hmant_rest
          rw [hmant_eq]
          refine Entails.trans (by sep_perm)
            (pn_blk10_wp envCtx cfg ab post tailPost onExit sretPtr slicePtr dq bs hbs_lt
              (by rw [hint_eq, hai_nil] at hsp_int; exact hsp_int) hPost)
        | cons r0 rrest =>
          have hne0 : (r0 :: rrest).length ≠ 0 := by simp
          simp only [hne0, decide_false, Bool.not_false, ↓reduceIte]
          refine Entails.trans (by sep_perm)
            (pn_blk7_wp envCtx cfg ab post tailPost onExit sretPtr slicePtr dq bs
              intBytes afterInt (off + 8) (r0 :: rrest)
              (foldDigits64 mant [b0, b1, b2, b3, b4, b5, b6, b7])
              hbs_lt hsp_int (by simp) hdrop8 (by simp at hoff ⊢; omega) hsp2_rest hmant_rest hPost)
    · have hcond : (!((((w + 0x4646464646464646#64) ||| (w + 0xcfcfcfcfcfcfcfd0#64)) &&&
          0x8080808080808080#64) == 0#64)) = true := by
        rw [← hw]; exact pn_swar_bne_true b0 b1 b2 b3 b4 b5 b6 b7 hall
      refine entails_ite_true hcond ?_
      refine Entails.trans (by sep_perm)
        (pn_blk7_wp envCtx cfg ab post tailPost onExit sretPtr slicePtr dq bs
          intBytes afterInt off (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest) mant
          hbs_lt hsp_int (by simp) hdrop hoff hsp2 hmant hPost)

/-! ## 4. Main Exported WP Theorem (`parseNumber_wp_ok`) -/

theorem parseNumber_wp_ok
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (sretPtr slicePtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (hbs_lt : bs.length < 2 ^ 62) :
    (ptsToUninit sretPtr 24 ∗ ptsTo slicePtr dq bs) ⊢
      wpFnTerm arm64V4Arch .erased envCtx cfg parseNumber_l2 ab
        (fun rets => ⌜rets = []⌝ ∗ PnOptionAt sretPtr (pureParseNumber bs) ∗ ptsTo slicePtr dq bs)
        (fun _ => ⌜False⌝) onExit
        [.int .w64 slicePtr, .int .w64 (BitVec.ofNat 64 bs.length), .int .w64 sretPtr] := by
  let post : List Val → SepProp :=
    fun rets => ⌜rets = []⌝ ∗ PnOptionAt sretPtr (pureParseNumber bs) ∗ ptsTo slicePtr dq bs
  have hPost : (PnOptionAt sretPtr (pureParseNumber bs) ∗ ptsTo slicePtr dq bs) ⊢ post [] :=
    Entails.trans (by sep_perm : _ ⊢ emp ∗ (PnOptionAt sretPtr (pureParseNumber bs) ∗ ptsTo slicePtr dq bs))
      (sepConj_mono (AtomSep.pure_intro rfl) (Entails.refl _))
  cases hsp : spanBytes isAsciiDigitB bs with
  | mk intBytes afterInt =>
    have hsp2 : (spanBytes isAsciiDigitB bs).2 = afterInt := by rw [hsp]
    have hmant0 : foldDigits64 0#64 (spanBytes isAsciiDigitB bs).1 = foldDigits64 0#64 intBytes := by
      rw [hsp]
    unfold wpFnTerm
    -- Block 0
    refine wpBlockTerm_enter envCtx cfg parseNumber_l2 ab _ _ onExit 0 _ _ _ _ rfl _ ?_
    refine wpOps_skipPure_direct rfl ?_
    apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
    rw [pn_bv64_ult8_iff bs.length (by omega)]
    by_cases hlt8 : bs.length < 8
    · simp only [hlt8, decide_true, ↓reduceIte]
      -- Block 6
      refine wpBlockTerm_enter envCtx cfg parseNumber_l2 ab _ _ onExit 6 _ _ _ _ rfl _ ?_
      refine wpOps_skipPure_direct rfl ?_
      apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
      rw [BitVec.zero_or, BitVec.zero_or,
          show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl,
          pn_bv64_eq_iff (by omega) (by decide)]
      cases bs with
      | nil =>
        simp only [List.length_nil, decide_true, ↓reduceIte]
        exact pn_blk10_wp envCtx cfg ab post (fun _ => ⌜False⌝) onExit sretPtr slicePtr dq [] hbs_lt rfl hPost
      | cons b0 brest =>
        have hne0 : (b0 :: brest).length ≠ 0 := by simp
        simp only [hne0, decide_false, Bool.false_eq_true, ↓reduceIte]
        have h7 := pn_blk7_wp envCtx cfg ab post (fun _ => ⌜False⌝) onExit sretPtr slicePtr dq (b0 :: brest)
          intBytes afterInt 0 (b0 :: brest) 0#64 hbs_lt hsp (by simp)
          List.drop_zero (Nat.zero_add _) hsp2 hmant0 hPost
        simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using h7
    · simp only [hlt8, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hge8 : 8 ≤ bs.length := by omega
      -- Block 1 -> Block 2
      have h1 := pn_blk1_step envCtx.symAddr ab cfg.tlsBase slicePtr (BitVec.ofNat 64 bs.length) sretPtr
      dsimp only at h1
      refine wpBlockTerm_enter envCtx cfg parseNumber_l2 ab _ _ onExit 1 _ _ _ _ rfl _ ?_
      refine wpOps_skipPure_direct rfl ?_
      apply wpOps_nil_erased; apply wpTerm_br_erased
      rw [h1, BitVec.zero_or, BitVec.zero_or, pn_b1_c_e8, pn_b1_c_sub, pn_b1_c_m100, pn_b1_c_m1]
      have h2 := pn_blk2_wp envCtx cfg ab post (fun _ => ⌜False⌝) onExit sretPtr slicePtr dq bs
        intBytes afterInt hbs_lt hsp hPost bs.length bs 0 0#64 (Nat.le_refl _) hge8
        List.drop_zero (Nat.zero_add _) hsp2 hmant0
      simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using h2

end VerifiedLibraries.RustStd
