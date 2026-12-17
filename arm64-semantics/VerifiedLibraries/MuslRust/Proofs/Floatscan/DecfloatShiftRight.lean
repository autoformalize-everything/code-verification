/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.MuslRust.Proofs.Floatscan.ScanFloatPure
public import VerifiedLibraries.MuslRust.Proofs.Floatscan.DecfloatPure
public import VerifiedLibraries.MuslRust.Proofs.Floatscan.DecfloatRound
import VerifiedLibraries.MuslRust.Proofs.Floatscan.DecfloatShiftRightPure
public import VerifiedLibraries.MuslRust.Generated.MuslRustAtoms

set_option autoImplicit false
set_option maxHeartbeats 600000

/-!
# Musl `decfloat` Shift-Right Machine Proof (`+0524..+0698`)

Verifies the shift-right normalization loop (`+0524..+0698`) of `decfloatAtom`,
matching `decfloatShiftRightFuel ... 60000` and chaining into `decfloat_round_69c_ok`,
and exports shared `p10s_4036` rodata and ring-buffer BitVec helpers for
`DecfloatShiftLeft`, `DecfloatShift`, and `DecfloatAfterExp`.
-/

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.Pure
open VerifiedLibraries.MuslRust

namespace VerifiedLibraries.MuslRust

/-! ## 1. Rodata & Ring-Buffer BitVec Helpers -/

public section

/-- Materialized rodata points-to for `p10s_4036` (`[10, 100, ..., 10^8]`). -/
@[expose] def decfloatP10sBytes : List (BitVec 8) :=
  (List.ofFn fun i : Fin 8 => decfloatP10s i.val).flatMap leBytes32

/-- Opaque persistent points-to for `p10s_4036Atom` (keeps `MuslRustAtoms` private). -/
@[expose] def decfloatP10sRodata (pl : LinkPlacement) : SepProp :=
  ptsTo (pl.atomAddr p10s_4036Atom.id) .discarded decfloatP10sBytes

instance instSepPersistentDecfloatP10sRodata (pl : LinkPlacement) :
    SepPersistent (decfloatP10sRodata pl) := by
  unfold decfloatP10sRodata; infer_instance

/-- Persistent code context for the shift/align core of `decfloatAtom` (`+03f4..+0698`, `+0c28..+0cd8`). -/
@[expose] def decfloatShiftCode (pl : LinkPlacement) : SepProp :=
  decfloatRoundCode pl ∗ CodeAtomLoaded decfloatAtom pl

instance instSepPersistentDecfloatShiftCode (pl : LinkPlacement) :
    SepPersistent (decfloatShiftCode pl) := by
  unfold decfloatShiftCode; infer_instance

/-- Persistent rodata atom wrapper for `p10s_4036Atom`. -/
@[expose] def decfloatP10sCodeCtx (pl : LinkPlacement) : SepProp :=
  RODataAtomLoaded p10s_4036Atom pl

instance instSepPersistentDecfloatP10sCodeCtx (pl : LinkPlacement) :
    SepPersistent (decfloatP10sCodeCtx pl) := by
  unfold decfloatP10sCodeCtx; infer_instance

/-- Materialize `decfloatP10sRodata pl` from `decfloatP10sCodeCtx pl`. -/
theorem decfloatP10sCodeCtx_to_rodata (pl : LinkPlacement) :
    decfloatP10sCodeCtx pl ⊢ decfloatP10sRodata pl := by
  have hp10 : p10s_4036Atom.relocs = [] ∧ p10s_4036Atom.bytes = decfloatP10sBytes := by decide +kernel
  unfold decfloatP10sCodeCtx decfloatP10sRodata
  rw [← hp10.2]
  exact roDataAtomLoaded_noRelocs hp10.1 rfl

theorem ptsTo_focus_p10s (base : BitVec 64) (idx : Nat) (hidx : idx < 8) :
    ptsTo base .discarded decfloatP10sBytes ⊢
      ptsTo (base + BitVec.ofNat 64 (4 * idx)) .discarded (leBytes32 (decfloatP10s idx)) := by
  have hOrig : decfloatP10sBytes =
      decfloatP10sBytes.take (4 * idx) ++
      (leBytes32 (decfloatP10s idx) ++ decfloatP10sBytes.drop (4 * idx + 4)) := by
    have : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 ∨ idx = 4 ∨ idx = 5 ∨ idx = 6 ∨ idx = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hLenTake : (decfloatP10sBytes.take (4 * idx)).length = 4 * idx := by
    have : decfloatP10sBytes.length = 32 := by decide
    rw [List.length_take]; omega
  have hLenMid : (leBytes32 (decfloatP10s idx)).length = 4 := by simp [leBytes32]
  have h1 : ptsTo base .discarded decfloatP10sBytes =
      ptsTo base .discarded (decfloatP10sBytes.take (4 * idx)) ∗
      ptsTo (base + BitVec.ofNat 64 (4 * idx)) .discarded (leBytes32 (decfloatP10s idx)) ∗
      ptsTo (base + BitVec.ofNat 64 (4 * idx + 4)) .discarded (decfloatP10sBytes.drop (4 * idx + 4)) := by
    have hLenDrop : (decfloatP10sBytes.drop (4 * idx + 4)).length ≤ 32 := by
      have : decfloatP10sBytes.length = 32 := by decide
      rw [List.length_drop]; omega
    conv => lhs; rw [hOrig]
    rw [ptsTo_append (by rw [hLenTake, List.length_append, hLenMid]; omega), hLenTake,
        ptsTo_append (by rw [hLenMid]; omega), hLenMid,
        show base + BitVec.ofNat 64 (4 * idx) + BitVec.ofNat 64 4 = base + BitVec.ofNat 64 (4 * idx + 4) by bv_omega]
  rw [h1]
  exact Entails.trans (by sep_perm) (sepConj_elim_left _ _)

theorem add_k_and_7ff_w_nat (a k : Nat) (ha : a < 2048) (hk : k ≤ 8) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 32 a + BitVec.ofNat 32 k) &&& 0x7ff000007ff#64) =
    BitVec.ofNat 32 ((a + k) % 2048) := by
  have hEq : BitVec.ofNat 32 k = BitVec.truncate 32 (BitVec.ofNat 64 k) := by
    apply BitVec.eq_of_toNat_eq; simp
  rw [hEq]
  exact add_k_and_7ff_w_eq a k ha hk

theorem trunc32_mov_w (x : BitVec 64) :
    BitVec.truncate 32
      (BitVec.zeroExtend 64
        (BitVec.truncate 32
          (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) ||| BitVec.zeroExtend 64 (BitVec.truncate 32 x)))) =
    BitVec.truncate 32 x := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate, BitVec.zeroExtend]

theorem sxtw_raw_eq (x : BitVec 64) (n : Nat) (hn : n < 2 ^ 31)
    (h : BitVec.truncate 32 x = BitVec.ofNat 32 n) :
    (x &&& BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) |||
      (if x.getLsbD 31 = true then 18446744073709551615#64 else 0#64) &&&
        ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1)) = BitVec.ofNat 64 n := by
  have hlo : x.toNat % 2 ^ 32 = n := by
    have := congrArg BitVec.toNat h
    simpa [BitVec.truncate, Nat.mod_eq_of_lt (by omega : n < 2 ^ 32)] using this
  have hbit : x.getLsbD 31 = false := by
    have hget : (BitVec.truncate 32 x).getLsbD 31 = (BitVec.ofNat 32 n).getLsbD 31 := congrArg (fun v => v.getLsbD 31) h
    rw [BitVec.truncate, BitVec.getLsbD_setWidth] at hget
    simp only [show (31 : Nat) < 32 by decide, decide_true, Bool.true_and] at hget
    rw [hget, BitVec.getLsbD_ofNat]
    simp only [show (31 : Nat) < 32 by decide, decide_true, Bool.true_and]
    exact Nat.testBit_lt_two_pow hn
  rw [hbit]
  simp only [Bool.false_eq_true, ↓reduceIte, BitVec.zero_and, BitVec.or_zero]
  have hmask : BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) = 0xffffffff#64 := by decide
  rw [hmask]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (0xffffffff#64 : BitVec 64).toNat = 2 ^ 32 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod, hlo, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem sxtw_raw_lsl2 (x : BitVec 64) (n : Nat) (hn : n < 2048)
    (h : BitVec.truncate 32 x = BitVec.ofNat 32 n) :
    (x &&& BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) |||
      (if x.getLsbD 31 = true then 18446744073709551615#64 else 0#64) &&&
        ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1)) <<< 2 = BitVec.ofNat 64 (4 * n) := by
  rw [sxtw_raw_eq x n (by omega) h]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega

theorem sub1_and_7ff_w (n : Nat) (hn : n < 2048) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 32 n - 1#32) &&& 0x7ff000007ff#64) =
    BitVec.ofNat 32 ((n + 2047) % 2048) := by
  apply BitVec.eq_of_toNat_eq
  have hmod : (BitVec.ofNat 32 n - 1#32).toNat = if n = 0 then 2 ^ 32 - 1 else n - 1 := by
    rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; split <;> omega
  simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_and, hmod]
  split
  · subst_vars; decide
  · have hlt64 : n - 1 < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt hlt64]
    have h3 : (0x7ff000007ff#64 : BitVec 64).toNat = 0x7ff * 2 ^ 32 + 2047 := by decide
    rw [h3]
    have hmask : (n - 1) &&& (0x7ff * 2 ^ 32 + 2047) = (n - 1) &&& 2047 := by
      apply Nat.eq_of_testBit_eq; intro i
      simp only [Nat.testBit_and]
      by_cases hi : i < 11
      · have h1 : (0x7ff * 2 ^ 32 + 2047).testBit i = true := by
          have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 := by omega
          rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        have h2 : (2047 : Nat).testBit i = true := by
          have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 := by omega
          rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        rw [h1, h2]
      · have h0 : (n - 1).testBit i = false := Nat.testBit_lt_two_pow (by
          have : 2 ^ 11 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
          have : 2 ^ 11 = 2048 := by decide
          omega)
        rw [h0]; simp
    rw [hmask, Nat.and_two_pow_sub_one_eq_mod (n - 1) 11]
    have hpow : 2 ^ 11 = 2048 := by decide
    rw [hpow, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega

theorem sub1_and_7ff_64 (n : Nat) (hn : n < 2048) :
    BitVec.zeroExtend 64 (BitVec.ofNat 32 n - 1#32) &&& 0x7ff#64 =
    BitVec.ofNat 64 ((n + 2047) % 2048) := by
  apply BitVec.eq_of_toNat_eq
  have hmod : (BitVec.ofNat 32 n - 1#32).toNat = if n = 0 then 2 ^ 32 - 1 else n - 1 := by
    rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; split <;> omega
  simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_and, hmod]
  have h3 : (0x7ff#64 : BitVec 64).toNat = 2047 := by decide
  rw [h3]
  split
  · subst_vars; decide
  · rw [Nat.mod_eq_of_lt (by omega : n - 1 < 2 ^ 64)]
    have hand : (n - 1) &&& 2047 = (n - 1) % 2048 := by
      have := Nat.and_two_pow_sub_one_eq_mod (n - 1) 11
      have hpow : 2 ^ 11 = 2048 := by decide
      rwa [hpow] at this
    rw [hand, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega

theorem sub1_and_7ff_64_t (n : Nat) (hn : n < 2048) :
    BitVec.zeroExtend 64 (BitVec.ofNat 32 n - BitVec.truncate 32 1#64) &&& 0x7ff#64 =
    BitVec.ofNat 64 ((n + 2047) % 2048) :=
  sub1_and_7ff_64 n hn

theorem sub1_and_7ff_w_t (n : Nat) (hn : n < 2048) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 32 n - BitVec.truncate 32 1#64) &&& 0x7ff000007ff#64) =
    BitVec.ofNat 32 ((n + 2047) % 2048) :=
  sub1_and_7ff_w n hn

theorem ringSet_self_eq (arr : List (BitVec 32)) (hlen : arr.length = 2048) (i : Nat) :
    ringSet arr i (ringGet arr i) = arr := by
  unfold ringSet ringGet
  have hlt : i % 2048 < arr.length := by omega
  simp only [List.getD, List.getElem?_eq_getElem hlt, Option.getD_some, List.set_getElem_self]

theorem trunc32_zext64 (x : BitVec 32) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 x) = x := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate, BitVec.zeroExtend]

theorem trunc32_mov_w32 (x : BitVec 32) :
    BitVec.truncate 32
      (BitVec.zeroExtend 64
        (BitVec.truncate 32
          (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) ||| BitVec.zeroExtend 64 x))) = x := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate, BitVec.zeroExtend]

theorem ofNat64_lsl2 (n : Nat) :
    BitVec.ofNat 64 n <<< 2 = BitVec.ofNat 64 (4 * n) := by bv_omega

theorem ofNat32_add_one (n : Nat) :
    BitVec.ofNat 32 (n + 1) = BitVec.ofNat 32 n + 1#32 := by bv_omega

theorem ofNat32_add_one_t (n : Nat) :
    BitVec.ofNat 32 n + BitVec.truncate 32 1#64 = BitVec.ofNat 32 (n + 1) := by bv_omega

theorem calleeSavedSimd_of_eq {rb0 rb1 rb2 : MachineRegs}
    (h : CalleeSavedSimd rb0 rb1)
    (h8 : rb1.simd.v8 = rb2.simd.v8 := by rfl) (h9 : rb1.simd.v9 = rb2.simd.v9 := by rfl)
    (h10 : rb1.simd.v10 = rb2.simd.v10 := by rfl) (h11 : rb1.simd.v11 = rb2.simd.v11 := by rfl)
    (h12 : rb1.simd.v12 = rb2.simd.v12 := by rfl) (h13 : rb1.simd.v13 = rb2.simd.v13 := by rfl)
    (h14 : rb1.simd.v14 = rb2.simd.v14 := by rfl) (h15 : rb1.simd.v15 = rb2.simd.v15 := by rfl) :
    CalleeSavedSimd rb0 rb2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← h8]; exact h.1
  · rw [← h9]; exact h.2.1
  · rw [← h10]; exact h.2.2.1
  · rw [← h11]; exact h.2.2.2.1
  · rw [← h12]; exact h.2.2.2.2.1
  · rw [← h13]; exact h.2.2.2.2.2.1
  · rw [← h14]; exact h.2.2.2.2.2.2.1
  · rw [← h15]; exact h.2.2.2.2.2.2.2

theorem cond_ne_ccmp_eq (x a b : BitVec 32) :
    ConditionHolds CondCode.NE
      (if (x == 0#32) = true then subPState a b else PState.ofBits4 0#4) =
      !(decide (x = 0#32 ∧ a = b)) := by
  by_cases hx : x = 0#32
  · subst hx
    simp only [beq_self_eq_true, ↓reduceIte, true_and, ConditionHolds, subPState, AddWithCarry]
    by_cases hab : a = b
    · subst hab; simp only [decide_true, Bool.not_true, Bool.not_eq_false', beq_iff_eq]; bv_omega
    · simp only [hab, decide_false, Bool.not_false, Bool.not_eq_true']
      rw [beq_eq_false_iff_ne]; bv_omega
  · simp [hx, ConditionHolds, PState.ofBits4]

end

private theorem decfloatAtom_id_eq : (⟨"floatscan", 4⟩ : AtomId) = decfloatAtom.id := rfl

private theorem trunc32_and_zext64 (a b : BitVec 32) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 a &&& BitVec.zeroExtend 64 b) = a &&& b := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate, BitVec.zeroExtend]

private theorem trunc32_orr_one_w (a : BitVec 32) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 a ||| 0x100000001#64) = a ||| 1#32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_or,
    hi, decide_true, Bool.true_and]
  have hbit : (0x100000001#64 : BitVec 64).getLsbD i = (1#32 : BitVec 32).getLsbD i := by
    cases i with
    | zero => decide
    | succ j =>
      have h1 : (1#32 : BitVec 32).getLsbD (j + 1) = false := by
        rw [BitVec.getLsbD_ofNat]; simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, show j + 1 < 32 by omega, decide_true, Bool.true_and]
        have hlt : 1 < 2 ^ (j + 1) := by
          have : 2 ^ 1 ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        rw [Nat.div_eq_of_lt hlt]; rfl
      have h2 : (0x100000001#64 : BitVec 64).getLsbD (j + 1) = false := by
        rw [BitVec.getLsbD_ofNat]; simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, show j + 1 < 64 by omega, decide_true, Bool.true_and]
        have hpow : 2 ^ 32 = 2 ^ (j + 1) * 2 ^ (31 - j) := by rw [← Nat.pow_add]; congr 1; omega
        have hlt : 1 < 2 ^ (j + 1) := by
          have : 2 ^ 1 ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        have hdiv : (4294967297 : Nat) / 2 ^ (j + 1) = 2 ^ (31 - j) := by
          have hpos : 0 < 2 ^ (j + 1) := Nat.pow_pos (by omega)
          have : (4294967297 : Nat) = 1 + 2 ^ (j + 1) * 2 ^ (31 - j) := by
            have : (4294967296 : Nat) = 2 ^ 32 := by decide
            omega
          rw [this, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hlt, Nat.zero_add]
        rw [hdiv]
        have heven : 2 ^ (31 - j) = 2 * 2 ^ (30 - j) := by
          rw [show 31 - j = 1 + (30 - j) by omega, Nat.pow_add, Nat.pow_one]
        rw [heven, Nat.and_comm, Nat.and_one_is_mod, Nat.mul_mod_right]; rfl
      rw [h1, h2]
  rw [hbit]; simp [show i < 64 by omega]

/-- Opaque finish-of-iteration helper so `sym_steps` never reduces `if carryF = 0` to `Bool.rec`. -/
private def dfSrFinish (zC sh : Nat) (e2C : BitVec 32)
    (st : List (BitVec 32) × Nat × BitVec 32 × BitVec 32) :
    List (BitVec 32) × Nat × Nat × BitVec 32 × BitVec 32 :=
  let (arr1, a1, rp1, carryF) := st
  if carryF = 0#32 then (arr1, a1, zC, rp1, e2C + BitVec.ofNat 32 sh)
  else if (zC + 1) % 2048 = a1 then
    let prev := (zC + 2047) % 2048
    (ringSet arr1 prev (ringGet arr1 prev ||| 1#32), a1, zC, rp1, e2C + BitVec.ofNat 32 sh)
  else (ringSet arr1 zC carryF, a1, (zC + 1) % 2048, rp1, e2C + BitVec.ofNat 32 sh)

/-- Opaque postcondition wrapper so `whnf`/`simp` never unfold `decfloatRound` inside shift loops. -/
private def dfRoundPost (ops : F128Ops) (arr : List (BitVec 32)) (a z : Nat)
    (bits emin sign e2 oldErrno : BitVec 32) (tp : BitVec 64) (rb0 : MachineRegs)
    (cap : Nat) (RPost : SepProp) (pc' : BitVec 64) : SepProp :=
  let (rv, eo) := decfloatRound ops arr a z bits emin sign e2
  ⌜pc' = rb0.x30⌝ ∗
  sepExists fun rb' =>
    ⌜CalleeSavedPreserved rb0 rb' ∧ rb'.simd.v0 = rv⌝ ∗
    regsOwn rb' ∗ StackBelow rb0.sp cap ∗
    tpidrOwn .discarded tp ∗
    ptsTo (tp - 0xa4#64) .full (leBytes32 (eo.getD oldErrno)) ∗ RPost

/-! ## 2. Shift-Right Proof (`+0524..+0698` -> `decfloat_round_69c_ok`) -/

/-- Verifies `+0524..+0698` of `decfloatAtom`, executing `decfloatShiftRightFuel ... 60000`
    and chaining into `decfloat_round_69c_ok`. -/
public theorem decfloat_shift_right_524_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ops : F128Ops} {addStk subStk mulStk divStk fmodStk shStk : Nat}
    (hPl : DecfloatPlacement pl) (C : DecfloatCallees onExit pl ops addStk subStk mulStk divStk fmodStk)
    (tp : BitVec 64) (arr : List (BitVec 32)) (a z : Nat)
    (bits emin sign rp e2 oldErrno : BitVec 32)
    (rb0 rbE : MachineRegs) (cap : Nat) (RPost : SepProp)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_le : 0x20b0 ≤ rb0.sp.toNat)
    (hCap : decfloatStackNeed addStk subStk mulStk divStk fmodStk shStk ≤ cap)
    (hInv : RingInv arr a z rp) (hRp36 : 36 ≤ rp.toInt) (hRpHi : rp.toInt ≤ 8509)
    (hspE : rbE.sp = rb0.sp - 0x20b0#64)
    (hw19E : BitVec.truncate 32 rbE.x19 = emin)
    (hw20E : BitVec.truncate 32 rbE.x20 = BitVec.ofNat 32 z)
    (hx22E : rbE.x22 = rb0.sp - 0x2000#64)
    (hw23E : BitVec.truncate 32 rbE.x23 = BitVec.ofNat 32 a)
    (hw24E : BitVec.truncate 32 rbE.x24 = rp)
    (hw28E : BitVec.truncate 32 rbE.x28 = e2)
    (hSimd : CalleeSavedSimd rb0 rbE) :
    let (arrR, aR, zR, _, e2R) := decfloatShiftRightFuel arr a z rp e2 60000
    let (rv, eo) := decfloatRound ops arrR aR zR bits emin sign e2R
    Reaches onExit (decfloatAddr pl + 0x524#64)
      (decfloatShiftCode pl ∗ decfloatRoundRodata pl ∗ C.hex.ctx ∗ C.ctxEx ∗
        regsOwn rbE ∗ StackBelow (rb0.sp - 0x20b0#64) (cap - 0x20b0) ∗
        DecfloatSavedRegs rb0.sp rb0 ∗
        ptsTo (rb0.sp - 0x2050#64) .full (leBytes32 sign) ∗ ptsToUninit (rb0.sp - 0x204c#64) 12 ∗
        ptsTo (rb0.sp - 0x2040#64) .full (leBytes32 bits) ∗ ptsToUninit (rb0.sp - 0x203c#64) 12 ∗
        ptsTo (rb0.sp - 0x2030#64) .full (leBytes128 (f128OfInt32 sign)) ∗
        ptsToUninit (rb0.sp - 0x2020#64) 16 ∗
        ptsToUninit (rb0.sp - 0x2010#64) 16 ∗
        ptsToWords32 (rb0.sp - 0x2000#64) arr ∗
        tpidrOwn .discarded tp ∗
        ptsTo (tp - 0xa4#64) .full (leBytes32 oldErrno) ∗ RPost)
      fun pc' =>
        ⌜pc' = rb0.x30⌝ ∗
        sepExists fun rb' =>
          ⌜CalleeSavedPreserved rb0 rb' ∧ rb'.simd.v0 = rv⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp cap ∗
          tpidrOwn .discarded tp ∗
          ptsTo (tp - 0xa4#64) .full (leBytes32 (eo.getD oldErrno)) ∗ RPost := by
  change let (arrR, aR, zR, _, e2R) := decfloatShiftRightFuel arr a z rp e2 60000
    Reaches onExit (decfloatAddr pl + 0x524#64) _
      (dfRoundPost ops arrR aR zR bits emin sign e2R oldErrno tp rb0 cap RPost)
  unfold decfloatShiftCode
  have hArrBd : (rb0.sp - 0x2000#64).toNat + 8192 ≤ 2 ^ 64 := by bv_omega
  have hrbE : rbE = { rbE with sp := rb0.sp - 0x20b0#64, x22 := rb0.sp - 0x2000#64 } := by
    cases rbE; simp only [MachineRegs.mk.injEq, true_and, and_true]; exact ⟨hx22E, hspE⟩
  sep_apply (Entails.of_eq (congrArg regsOwn hrbE))
  unfold decfloatAddr
  rw [decfloatAtom_id_eq]
  -- Step `+0524..+056c`: load constants into `w11..w18, w25` and `w10 = a + 1`, jump to `+059c`
  sym_steps 19
  -- Outer loop at `+059c` by induction on `fuel`
  have hLoop : ∀ (fuel : Nat) (arrC : List (BitVec 32)) (aC zC : Nat) (rpC e2C : BitVec 32) (rbL : MachineRegs),
      RingInv arrC aC zC rpC → 36 ≤ rpC.toInt → rpC.toInt ≤ 8509 →
      shiftRightMeasure arrC aC rpC ≤ fuel →
      rbL.sp = rb0.sp - 0x20b0#64 →
      BitVec.truncate 32 rbL.x10 = BitVec.ofNat 32 (aC + 1) →
      BitVec.truncate 32 rbL.x11 = 10384592#32 →
      BitVec.truncate 32 rbL.x12 = 10384593#32 →
      BitVec.truncate 32 rbL.x13 = 717069654#32 →
      BitVec.truncate 32 rbL.x14 = 717069655#32 →
      BitVec.truncate 32 rbL.x15 = 257060991#32 →
      BitVec.truncate 32 rbL.x16 = 257060992#32 →
      BitVec.truncate 32 rbL.x17 = 658440191#32 →
      BitVec.truncate 32 rbL.x18 = 500000000#32 →
      BitVec.truncate 32 rbL.x19 = emin →
      BitVec.truncate 32 rbL.x20 = BitVec.ofNat 32 zC →
      rbL.x22 = rb0.sp - 0x2000#64 →
      BitVec.truncate 32 rbL.x23 = BitVec.ofNat 32 aC →
      BitVec.truncate 32 rbL.x24 = rpC →
      BitVec.truncate 32 rbL.x25 = 1953125#32 →
      BitVec.truncate 32 rbL.x28 = e2C →
      CalleeSavedSimd rb0 rbL →
      let (arrR, aR, zR, _, e2R) := decfloatShiftRightFuel arrC aC zC rpC e2C fuel
      Reaches onExit (pl.atomAddr decfloatAtom.id + 0x59c#64)
        (decfloatRoundCode pl ∗ CodeAtomLoaded decfloatAtom pl ∗ decfloatRoundRodata pl ∗ C.hex.ctx ∗ C.ctxEx ∗
          regsOwn rbL ∗ StackBelow (rb0.sp - 0x20b0#64) (cap - 0x20b0) ∗
          DecfloatSavedRegs rb0.sp rb0 ∗
          ptsTo (rb0.sp - 0x2050#64) .full (leBytes32 sign) ∗ ptsToUninit (rb0.sp - 0x204c#64) 12 ∗
          ptsTo (rb0.sp - 0x2040#64) .full (leBytes32 bits) ∗ ptsToUninit (rb0.sp - 0x203c#64) 12 ∗
          ptsTo (rb0.sp - 0x2030#64) .full (leBytes128 (f128OfInt32 sign)) ∗
          ptsToUninit (rb0.sp - 0x2020#64) 16 ∗
          ptsToUninit (rb0.sp - 0x2010#64) 16 ∗
          ptsToWords32 (rb0.sp - 0x2000#64) arrC ∗
          tpidrOwn .discarded tp ∗
          ptsTo (tp - 0xa4#64) .full (leBytes32 oldErrno) ∗ RPost)
        (dfRoundPost ops arrR aR zR bits emin sign e2R oldErrno tp rb0 cap RPost) := by
    intro fuel
    induction fuel with
    | zero =>
      intro arrC aC _ rpC _ _ _ _ _ hMeas
      unfold shiftRightMeasure at hMeas; omega
    | succ fuel ih =>
      intro arrC aC zC rpC e2C rbL hInvC hRp36C hRpHiC hMeas hspL hw10L hw11L hw12L hw13L hw14L hw15L hw16L hw17L hw18L hw19L hw20L hx22L hw23L hw24L hw25L hw28L hSimdL
      have haMod : aC % 2048 = aC := Nat.mod_eq_of_lt hInvC.ha
      have hzMod : zC % 2048 = zC := Nat.mod_eq_of_lt hInvC.hz
      have hrbL : rbL = { rbL with sp := rb0.sp - 0x20b0#64, x22 := rb0.sp - 0x2000#64 } := by
        cases rbL; simp only [MachineRegs.mk.injEq, true_and, and_true]; exact ⟨hx22L, hspL⟩
      sep_apply (Entails.of_eq (congrArg regsOwn hrbL))
      -- Helper for `+0620`: execute one shift-right iteration (`decfloatShiftRightOnce`) and loop back to `+059c`!
      have hAt620 : ∀ (rb6 : MachineRegs),
          decfloatExceeds2_113 arrC aC zC rpC = true →
          rb6.sp = rb0.sp - 0x20b0#64 →
          BitVec.truncate 32 rb6.x10 = BitVec.ofNat 32 (aC + 1) →
          BitVec.truncate 32 rb6.x11 = 10384592#32 →
          BitVec.truncate 32 rb6.x12 = 10384593#32 →
          BitVec.truncate 32 rb6.x13 = 717069654#32 →
          BitVec.truncate 32 rb6.x14 = 717069655#32 →
          BitVec.truncate 32 rb6.x15 = 257060991#32 →
          BitVec.truncate 32 rb6.x16 = 257060992#32 →
          BitVec.truncate 32 rb6.x17 = 658440191#32 →
          BitVec.truncate 32 rb6.x18 = 500000000#32 →
          BitVec.truncate 32 rb6.x19 = emin →
          BitVec.truncate 32 rb6.x20 = BitVec.ofNat 32 zC →
          rb6.x22 = rb0.sp - 0x2000#64 →
          BitVec.truncate 32 rb6.x23 = BitVec.ofNat 32 aC →
          BitVec.truncate 32 rb6.x24 = rpC →
          BitVec.truncate 32 rb6.x25 = 1953125#32 →
          BitVec.truncate 32 rb6.x28 = e2C →
          CalleeSavedSimd rb0 rb6 →
          let (arrR, aR, zR, _, e2R) := decfloatShiftRightFuel arrC aC zC rpC e2C (fuel + 1)
          Reaches onExit (pl.atomAddr decfloatAtom.id + 0x620#64)
            (decfloatRoundCode pl ∗ CodeAtomLoaded decfloatAtom pl ∗ decfloatRoundRodata pl ∗ C.hex.ctx ∗ C.ctxEx ∗
              regsOwn rb6 ∗ StackBelow (rb0.sp - 0x20b0#64) (cap - 0x20b0) ∗
              DecfloatSavedRegs rb0.sp rb0 ∗
              ptsTo (rb0.sp - 0x2050#64) .full (leBytes32 sign) ∗ ptsToUninit (rb0.sp - 0x204c#64) 12 ∗
              ptsTo (rb0.sp - 0x2040#64) .full (leBytes32 bits) ∗ ptsToUninit (rb0.sp - 0x203c#64) 12 ∗
              ptsTo (rb0.sp - 0x2030#64) .full (leBytes128 (f128OfInt32 sign)) ∗
              ptsToUninit (rb0.sp - 0x2020#64) 16 ∗
              ptsToUninit (rb0.sp - 0x2010#64) 16 ∗
              ptsToWords32 (rb0.sp - 0x2000#64) arrC ∗
              tpidrOwn .discarded tp ∗
              ptsTo (tp - 0xa4#64) .full (leBytes32 oldErrno) ∗ RPost)
            (dfRoundPost ops arrR aR zR bits emin sign e2R oldErrno tp rb0 cap RPost) := by
        intro rb6 hExT hsp6 hw10_6 hw11_6 hw12_6 hw13_6 hw14_6 hw15_6 hw16_6 hw17_6 hw18_6 hw19_6 hw20_6 hx22_6 hw23_6 hw24_6 hw25_6 hw28_6 hSimd6
        have hStep := decfloatShiftRightOnce_inv (e2 := e2C) hInvC hRp36C hRpHiC hExT
        have hrb6 : rb6 = { rb6 with sp := rb0.sp - 0x20b0#64, x22 := rb0.sp - 0x2000#64 } := by
          cases rb6; simp only [MachineRegs.mk.injEq, true_and, and_true]; exact ⟨hx22_6, hsp6⟩
        sep_apply (Entails.of_eq (congrArg regsOwn hrb6))
        -- Unfold one fuel step
        simp only [decfloatShiftRightFuel, hExT, ↓reduceIte]
        -- Shared inner loop starting at `+0634` given `(sh, mask, mul)` in `(w7, w8, w9)`
        have hAt634 : ∀ (rbI0 : MachineRegs) (sh : Nat) (mask mul : BitVec 32),
            (sh = 1 ∧ mask = 1#32 ∧ mul = 500000000#32 ∧ rpC.toInt ≤ 45) ∨
            (sh = 9 ∧ mask = 511#32 ∧ mul = 1953125#32 ∧ ¬ (rpC.toInt ≤ 45)) →
            rbI0.sp = rb0.sp - 0x20b0#64 →
            BitVec.truncate 32 rbI0.x7 = BitVec.ofNat 32 sh →
            BitVec.truncate 32 rbI0.x8 = mask →
            BitVec.truncate 32 rbI0.x9 = mul →
            BitVec.truncate 32 rbI0.x10 = BitVec.ofNat 32 (aC + 1) →
            BitVec.truncate 32 rbI0.x11 = 10384592#32 →
            BitVec.truncate 32 rbI0.x12 = 10384593#32 →
            BitVec.truncate 32 rbI0.x13 = 717069654#32 →
            BitVec.truncate 32 rbI0.x14 = 717069655#32 →
            BitVec.truncate 32 rbI0.x15 = 257060991#32 →
            BitVec.truncate 32 rbI0.x16 = 257060992#32 →
            BitVec.truncate 32 rbI0.x17 = 658440191#32 →
            BitVec.truncate 32 rbI0.x18 = 500000000#32 →
            BitVec.truncate 32 rbI0.x19 = emin →
            BitVec.truncate 32 rbI0.x20 = BitVec.ofNat 32 zC →
            rbI0.x22 = rb0.sp - 0x2000#64 →
            BitVec.truncate 32 rbI0.x23 = BitVec.ofNat 32 aC →
            BitVec.truncate 32 rbI0.x24 = rpC →
            BitVec.truncate 32 rbI0.x25 = 1953125#32 →
            BitVec.truncate 32 rbI0.x28 = e2C →
            CalleeSavedSimd rb0 rbI0 →
            let (arr', a', z', rp', e2') := decfloatShiftRightOnce arrC aC zC rpC e2C
            let (arrR, aR, zR, _, e2R) := decfloatShiftRightFuel arr' a' z' rp' e2' fuel
            Reaches onExit (pl.atomAddr decfloatAtom.id + 0x634#64)
              (decfloatRoundCode pl ∗ CodeAtomLoaded decfloatAtom pl ∗ decfloatRoundRodata pl ∗ C.hex.ctx ∗ C.ctxEx ∗
                regsOwn rbI0 ∗ StackBelow (rb0.sp - 0x20b0#64) (cap - 0x20b0) ∗
                DecfloatSavedRegs rb0.sp rb0 ∗
                ptsTo (rb0.sp - 0x2050#64) .full (leBytes32 sign) ∗ ptsToUninit (rb0.sp - 0x204c#64) 12 ∗
                ptsTo (rb0.sp - 0x2040#64) .full (leBytes32 bits) ∗ ptsToUninit (rb0.sp - 0x203c#64) 12 ∗
                ptsTo (rb0.sp - 0x2030#64) .full (leBytes128 (f128OfInt32 sign)) ∗
                ptsToUninit (rb0.sp - 0x2020#64) 16 ∗
                ptsToUninit (rb0.sp - 0x2010#64) 16 ∗
                ptsToWords32 (rb0.sp - 0x2000#64) arrC ∗
                tpidrOwn .discarded tp ∗
                ptsTo (tp - 0xa4#64) .full (leBytes32 oldErrno) ∗ RPost)
              (dfRoundPost ops arrR aR zR bits emin sign e2R oldErrno tp rb0 cap RPost) := by
          intro rbI0 sh mask mul hSh hspI hw7I hw8I hw9I hw10I hw11I hw12I hw13I hw14I hw15I hw16I hw17I hw18I hw19I hw20I hx22I hw23I hw24I hw25I hw28I hSimdI
          rcases hOnceRes : decfloatShiftRightOnce arrC aC zC rpC e2C with ⟨arr', a', z', rp', e2'⟩
          rw [hOnceRes] at hStep
          have hrbI0 : rbI0 = { rbI0 with sp := rb0.sp - 0x20b0#64, x22 := rb0.sp - 0x2000#64 } := by
            cases rbI0; simp only [MachineRegs.mk.injEq, true_and, and_true]; exact ⟨hx22I, hspI⟩
          sep_apply (Entails.of_eq (congrArg regsOwn hrbI0))
          sym_steps 3
          -- Inner loop at `+0640` by induction on `steps`
          have hInner : ∀ (steps : Nat) (arrM : List (BitVec 32)) (aM cur : Nat) (rpM carryM : BitVec 32)
              (rbM : MachineRegs) (arr' : List (BitVec 32)) (a' z' : Nat) (rp' e2' : BitVec 32),
              arrM.length = 2048 → aM < 2048 → cur < 2048 →
              steps = (zC + 2048 - cur) % 2048 →
              (steps = 0 → cur = zC) →
              (0 < steps → cur ≠ zC) →
              rbM.sp = rb0.sp - 0x20b0#64 →
              BitVec.truncate 32 rbM.x1 = BitVec.ofNat 32 cur →
              BitVec.truncate 32 rbM.x3 = carryM →
              BitVec.truncate 32 rbM.x7 = BitVec.ofNat 32 sh →
              BitVec.truncate 32 rbM.x8 = mask →
              BitVec.truncate 32 rbM.x9 = mul →
              BitVec.truncate 32 rbM.x10 = BitVec.ofNat 32 (aM + 1) →
              BitVec.truncate 32 rbM.x11 = 10384592#32 →
              BitVec.truncate 32 rbM.x12 = 10384593#32 →
              BitVec.truncate 32 rbM.x13 = 717069654#32 →
              BitVec.truncate 32 rbM.x14 = 717069655#32 →
              BitVec.truncate 32 rbM.x15 = 257060991#32 →
              BitVec.truncate 32 rbM.x16 = 257060992#32 →
              BitVec.truncate 32 rbM.x17 = 658440191#32 →
              BitVec.truncate 32 rbM.x18 = 500000000#32 →
              BitVec.truncate 32 rbM.x19 = emin →
              BitVec.truncate 32 rbM.x20 = BitVec.ofNat 32 zC →
              rbM.x22 = rb0.sp - 0x2000#64 →
              BitVec.truncate 32 rbM.x23 = BitVec.ofNat 32 aM →
              BitVec.truncate 32 rbM.x24 = rpM →
              BitVec.truncate 32 rbM.x25 = 1953125#32 →
              BitVec.truncate 32 rbM.x28 = e2C + BitVec.ofNat 32 sh →
              CalleeSavedSimd rb0 rbM →
              dfSrFinish zC sh e2C (decfloatShiftRightInner arrM aM zC sh mask mul steps cur rpM carryM) =
                (arr', a', z', rp', e2') →
              RingInv arr' a' z' rp' → 36 ≤ rp'.toInt → rp'.toInt ≤ 8509 →
              shiftRightMeasure arr' a' rp' ≤ fuel →
              let (arrR, aR, zR, _, e2R) := decfloatShiftRightFuel arr' a' z' rp' e2' fuel
              Reaches onExit (pl.atomAddr decfloatAtom.id + 0x640#64)
                (decfloatRoundCode pl ∗ CodeAtomLoaded decfloatAtom pl ∗ decfloatRoundRodata pl ∗ C.hex.ctx ∗ C.ctxEx ∗
                  regsOwn rbM ∗ StackBelow (rb0.sp - 0x20b0#64) (cap - 0x20b0) ∗
                  DecfloatSavedRegs rb0.sp rb0 ∗
                  ptsTo (rb0.sp - 0x2050#64) .full (leBytes32 sign) ∗ ptsToUninit (rb0.sp - 0x204c#64) 12 ∗
                  ptsTo (rb0.sp - 0x2040#64) .full (leBytes32 bits) ∗ ptsToUninit (rb0.sp - 0x203c#64) 12 ∗
                  ptsTo (rb0.sp - 0x2030#64) .full (leBytes128 (f128OfInt32 sign)) ∗
                  ptsToUninit (rb0.sp - 0x2020#64) 16 ∗
                  ptsToUninit (rb0.sp - 0x2010#64) 16 ∗
                  ptsToWords32 (rb0.sp - 0x2000#64) arrM ∗
                  tpidrOwn .discarded tp ∗
                  ptsTo (tp - 0xa4#64) .full (leBytes32 oldErrno) ∗ RPost)
                (dfRoundPost ops arrR aR zR bits emin sign e2R oldErrno tp rb0 cap RPost) := by
            intro steps
            induction steps with
            | zero =>
              intro arrM aM cur rpM carryM rbM arr' a' z' rp' e2' hlenM haM hcurM _ hcurZ _ hspM hw1M hw3M hw7M hw8M hw9M hw10M hw11M hw12M hw13M hw14M hw15M hw16M hw17M hw18M hw19M hw20M hx22M hw23M hw24M hw25M hw28M hSimdM hEqOut hInvF hRp36F hRpHiF hMeasF
              have hcz : cur = zC := hcurZ rfl; subst cur
              have hrbM : rbM = { rbM with sp := rb0.sp - 0x20b0#64, x22 := rb0.sp - 0x2000#64 } := by
                cases rbM; simp only [MachineRegs.mk.injEq, true_and, and_true]; exact ⟨hx22M, hspM⟩
              sep_apply (Entails.of_eq (congrArg regsOwn hrbM))
              sym_steps 3
              rw [hw1M, hw20M]
              sym_steps 1
              -- Now at `+0580: cbz w3, +059c`
              sym_branch hC0
              · rw [hw3M] at hC0
                have hcEq0 : carryM = 0#32 := by simpa using hC0
                unfold dfSrFinish decfloatShiftRightInner at hEqOut
                simp only [hcEq0, ↓reduceIte, Prod.mk.injEq] at hEqOut
                rcases hEqOut with ⟨rfl, rfl, rfl, rfl, rfl⟩
                sym_bind_regs rbN
                exact Reaches.mono_pre (by sep_perm)
                  (ih arrM aM zC rpM (e2C + BitVec.ofNat 32 sh) rbN hInvF hRp36F hRpHiF hMeasF
                    rfl hw10M hw11M hw12M hw13M hw14M hw15M hw16M hw17M hw18M hw19M hw20M rfl hw23M hw24M hw25M hw28M hSimdM)
              · rw [hw3M] at hC0
                have hcNe0 : carryM ≠ 0#32 := by simpa using hC0
                unfold dfSrFinish decfloatShiftRightInner at hEqOut
                simp only [hcNe0, ↓reduceIte] at hEqOut
                sym_steps 3
                rw [hw20M, hw23M, add_k_and_7ff_w_eq zC 1 hInvC.hz (by omega)]
                sym_branch hWrap
                · have hWEq : (zC + 1) % 2048 = aM := by
                    have h1 : BitVec.ofNat 32 ((zC + 1) % 2048) = BitVec.ofNat 32 aM := by simpa using hWrap
                    have := congrArg BitVec.toNat h1; simp at this; omega
                  simp only [hWEq, ↓reduceIte, Prod.mk.injEq] at hEqOut
                  rcases hEqOut with ⟨rfl, rfl, rfl, rfl, rfl⟩
                  sym_steps 2
                  rw [hw20M, sub1_and_7ff_64_t zC hInvC.hz]
                  sep_apply (ptsTo_focus_u32_ring ((zC + 2047) % 2048) hlenM hArrBd)
                  sym_open_inv as ⟨Rp, hRestP⟩
                  have hpMod : (zC + 2047) % 2048 % 2048 = (zC + 2047) % 2048 := Nat.mod_eq_of_lt (by omega)
                  rw [hpMod] at hRestP ⊢
                  have hpSh := ofNat64_lsl2 ((zC + 2047) % 2048)
                  rw [← hpSh]
                  sym_steps 4
                  rw [hpSh, trunc32_orr_one_w]
                  sep_apply (hRestP (ringGet arrM ((zC + 2047) % 2048) ||| 1#32))
                  sym_bind_regs rbN
                  have hCall := ih (ringSet arrM ((zC + 2047) % 2048) (ringGet arrM ((zC + 2047) % 2048) ||| 1#32))
                    aM zC rpM (e2C + BitVec.ofNat 32 sh) rbN hInvF hRp36F hRpHiF hMeasF
                    rfl hw10M hw11M hw12M hw13M hw14M hw15M hw16M hw17M hw18M hw19M hw20M rfl hw23M hw24M hw25M hw28M
                    (calleeSavedSimd_of_eq hSimdM)
                  exact Reaches.mono_pre (by sep_perm) hCall
                · have hWNe : (zC + 1) % 2048 ≠ aM := by
                    intro heq; rw [heq] at hWrap; exact absurd hWrap (by simp)
                  simp only [hWNe, ↓reduceIte, Prod.mk.injEq] at hEqOut
                  rcases hEqOut with ⟨rfl, rfl, rfl, rfl, rfl⟩
                  sep_apply (ptsTo_focus_u32_ring zC hlenM hArrBd)
                  sym_open_inv as ⟨Rz, hRestZ⟩
                  rw [hzMod] at hRestZ ⊢
                  rw [← sxtw_lsl2_of_lt2048 zC hInvC.hz, ← hw20M]
                  sym_steps 2
                  rw [hw20M, sxtw_lsl2_of_lt2048 zC hInvC.hz, hw3M]
                  sep_apply (hRestZ carryM)
                  sym_bind_regs rbN
                  exact Reaches.mono_pre (by sep_perm)
                    (ih _ aM ((zC + 1) % 2048) rpM (e2C + BitVec.ofNat 32 sh) rbN hInvF hRp36F hRpHiF hMeasF
                      rfl hw10M hw11M hw12M hw13M hw14M hw15M hw16M hw17M hw18M hw19M
                      (by dsimp only [rbN]; exact trunc32_mov_w32 _)
                      rfl hw23M hw24M hw25M hw28M hSimdM)
            | succ s ihS =>
              intro arrM aM cur rpM carryM rbM arr' a' z' rp' e2' hlenM haM hcurM hSteps _ hNeZ hspM hw1M hw3M hw7M hw8M hw9M hw10M hw11M hw12M hw13M hw14M hw15M hw16M hw17M hw18M hw19M hw20M hx22M hw23M hw24M hw25M hw28M hSimdM hEqOut hInvF hRp36F hRpHiF hMeasF
              have hcurNeZ : cur ≠ zC := hNeZ (by omega)
              have hrbM : rbM = { rbM with sp := rb0.sp - 0x20b0#64, x22 := rb0.sp - 0x2000#64 } := by
                cases rbM; simp only [MachineRegs.mk.injEq, true_and, and_true]; exact ⟨hx22M, hspM⟩
              sep_apply (Entails.of_eq (congrArg regsOwn hrbM))
              sym_steps 3
              rw [hw1M, hw20M]
              sym_branch hCurEqZ
              · exfalso
                have h1 : BitVec.ofNat 32 cur = BitVec.ofNat 32 zC := by simpa using hCurEqZ
                have := congrArg BitVec.toNat h1; simp at this; omega
              · -- Focus `arrM[cur]`
                sep_apply (ptsTo_focus_u32_ring cur hlenM hArrBd)
                sym_open_inv as ⟨Rc, hRestC⟩
                have hcurMod : cur % 2048 = cur := Nat.mod_eq_of_lt hcurM
                rw [hcurMod] at hRestC ⊢
                rw [← sxtw_raw_lsl2 rbM.x1 cur hcurM hw1M]
                sym_steps 5
                rw [sxtw_raw_lsl2 rbM.x1 cur hcurM hw1M, hw7M, hw8M, hw3M]
                have hShMod : (BitVec.ofNat 32 sh).toNat % 32 = sh := by
                  rcases hSh with ⟨rfl, _, _, _⟩ | ⟨rfl, _, _, _⟩ <;> decide
                let curVal := ringGet arrM cur
                let nv := (curVal >>> sh) + carryM
                let carry' := (curVal &&& mask) * mul
                rw [hShMod, trunc32_and_zext64]
                sep_apply (hRestC nv)
                sym_steps! 3
                rw [hw23M, hw9M, hw1M]
                sym_branch hNotAdv
                · -- `b.ne +0640` taken: `¬ (nv = 0#32 ∧ cur = aM)`
                  rw [cond_ne_ccmp_eq] at hNotAdv
                  have hNA : ¬ (ringGet arrM cur >>> sh + carryM = 0#32 ∧ cur = aM) := by
                    intro ⟨h0, hca⟩; subst hca; simp [h0] at hNotAdv
                  simp only [decfloatShiftRightInner, hNA, ↓reduceIte] at hEqOut
                  sym_bind_regs rbM'
                  exact Reaches.mono_pre (by sep_perm)
                    (ihS (ringSet arrM cur nv) aM ((cur + 1) % 2048) rpM carry' rbM' arr' a' z' rp' e2'
                      (by rw [ringSet_length]; exact hlenM) haM (by omega) (by omega) (by omega) (by omega)
                      rfl (by dsimp only [rbM']; rw [trunc32_zext64, add_k_and_7ff_w_eq cur 1 hcurM (by omega)])
                      (by dsimp only [rbM']; rw [trunc32_zext64]; exact BitVec.zero_add _)
                      hw7M hw8M hw9M hw10M hw11M hw12M hw13M hw14M hw15M hw16M hw17M hw18M hw19M hw20M
                      rfl hw23M hw24M hw25M hw28M (calleeSavedSimd_of_eq hSimdM) hEqOut hInvF hRp36F hRpHiF hMeasF)
                · -- `b.ne +0640` not taken: `nv = 0#32 ∧ cur = aM` -> `+0674..+0680`
                  rw [cond_ne_ccmp_eq] at hNotAdv
                  have hAdv : ringGet arrM cur >>> sh + carryM = 0#32 ∧ cur = aM := by
                    have h1 : ringGet arrM cur >>> sh + carryM = 0#32 ∧ BitVec.ofNat 32 cur = BitVec.ofNat 32 aM := by
                      simpa using hNotAdv
                    refine ⟨h1.1, ?_⟩
                    have := congrArg BitVec.toNat h1.2; simp at this; omega
                  rw [decfloatShiftRightInner] at hEqOut
                  rw [ite_eq_left_iff.mpr (fun h => absurd hAdv h)] at hEqOut
                  sym_steps 4
                  sym_bind_regs rbM'
                  exact Reaches.mono_pre (by sep_perm)
                    (ihS (ringSet arrM cur nv) ((aM + 1) % 2048) ((cur + 1) % 2048) (rpM - 9#32) carry' rbM' arr' a' z' rp' e2'
                      (by rw [ringSet_length]; exact hlenM) (by omega) (by omega) (by omega) (by omega) (by omega)
                      rfl (by dsimp only [rbM']; rw [trunc32_zext64, add_k_and_7ff_w_eq cur 1 hcurM (by omega)])
                      (by dsimp only [rbM']; rw [trunc32_zext64]; exact BitVec.zero_add _) hw7M hw8M hw9M
                      (by dsimp only [rbM']; rw [trunc32_zext64, hw10M, ofNat32_add_one aM,
                        add_k_and_7ff_w_nat aM 1 haM (by omega), ofNat32_add_one_t])
                      hw11M hw12M hw13M hw14M hw15M hw16M hw17M hw18M hw19M hw20M rfl
                      (by dsimp only [rbM']; rw [trunc32_zext64, hw10M, ofNat32_add_one aM,
                        add_k_and_7ff_w_nat aM 1 haM (by omega)])
                      (by dsimp only [rbM']; rw [hw24M, trunc32_zext64]; rfl)
                      hw25M hw28M hSimdM hEqOut hInvF hRp36F hRpHiF hMeasF)
          -- Invoke `hInner` from `cur = aC`, `carry = 0`!
          sym_bind_regs rbM0
          have hEqOut0 :
              dfSrFinish zC sh e2C (decfloatShiftRightInner arrC aC zC sh mask mul ((zC + 2048 - aC) % 2048) aC rpC 0#32) =
                (arr', a', z', rp', e2') := by
            rw [← hOnceRes]
            unfold decfloatShiftRightOnce dfSrFinish; simp only [haMod, hzMod]
            rcases hSh with ⟨rfl, rfl, rfl, hle⟩ | ⟨rfl, rfl, rfl, hgt⟩
            · simp [hle]
            · simp [hgt]
          exact Reaches.mono_pre (by sep_perm)
            (hInner ((zC + 2048 - aC) % 2048) arrC aC aC rpC 0#32 rbM0 arr' a' z' rp' e2'
              hInvC.hlen hInvC.ha hInvC.ha rfl
              (by intro h0; have := hInvC.ha; have := hInvC.hz; have := hInvC.hne; omega)
              (fun _ => hInvC.hne) rfl
              (by dsimp only [rbM0]; rw [trunc32_mov_w, hw23I]) (by dsimp only [rbM0]; rfl)
              hw7I hw8I hw9I hw10I hw11I hw12I hw13I hw14I hw15I hw16I hw17I hw18I hw19I hw20I rfl
              hw23I hw24I hw25I (by dsimp only [rbM0]; rw [trunc32_zext64, hw28I, hw7I]) hSimdI
              hEqOut0 hStep.1 hStep.2.1 hStep.2.2.1 (by have := hStep.2.2.2; omega))
        sym_steps 1
        rw [hw24_6]
        sym_branch hRpLe45
        · have hLe : rpC.toInt ≤ 45 := by
            have := (BitVec.sle_iff_toInt_le (x := rpC) (y := 45#32)).mp hRpLe45
            simpa using this
          sym_steps 4
          sym_bind_regs rbI0
          exact Reaches.mono_pre (by sep_perm)
            (hAt634 rbI0 1 1#32 500000000#32 (Or.inl ⟨rfl, rfl, rfl, hLe⟩) rfl
              (by dsimp only [rbI0]; rfl) (by dsimp only [rbI0]; rfl) (by dsimp only [rbI0]; rw [trunc32_mov_w, hw18_6])
              hw10_6 hw11_6 hw12_6 hw13_6 hw14_6 hw15_6 hw16_6 hw17_6 hw18_6 hw19_6 hw20_6 rfl hw23_6 hw24_6 hw25_6 hw28_6 hSimd6)
        · have hGt : ¬ (rpC.toInt ≤ 45) := by
            intro h
            apply Bool.false_ne_true
            rw [← hRpLe45, BitVec.sle_iff_toInt_le]
            simpa using h
          sym_steps 3
          sym_bind_regs rbI0
          exact Reaches.mono_pre (by sep_perm)
            (hAt634 rbI0 9 511#32 1953125#32 (Or.inr ⟨rfl, rfl, rfl, hGt⟩) rfl
              (by dsimp only [rbI0]; rfl) (by dsimp only [rbI0]; rfl) (by dsimp only [rbI0]; rw [trunc32_mov_w, hw25_6])
              hw10_6 hw11_6 hw12_6 hw13_6 hw14_6 hw15_6 hw16_6 hw17_6 hw18_6 hw19_6 hw20_6 rfl hw23_6 hw24_6 hw25_6 hw28_6 hSimd6)
      -- Helper for `+0618`: `cmp w24, #0x24; b.eq +069c` (when top 4 limbs did NOT exceed `2^113 - 1`)
      have hAt618 : ∀ (rb18 : MachineRegs),
          decfloatExceeds2_113 arrC aC zC rpC = decide (rpC ≠ 36#32) →
          rb18.sp = rb0.sp - 0x20b0#64 →
          BitVec.truncate 32 rb18.x10 = BitVec.ofNat 32 (aC + 1) →
          BitVec.truncate 32 rb18.x11 = 10384592#32 →
          BitVec.truncate 32 rb18.x12 = 10384593#32 →
          BitVec.truncate 32 rb18.x13 = 717069654#32 →
          BitVec.truncate 32 rb18.x14 = 717069655#32 →
          BitVec.truncate 32 rb18.x15 = 257060991#32 →
          BitVec.truncate 32 rb18.x16 = 257060992#32 →
          BitVec.truncate 32 rb18.x17 = 658440191#32 →
          BitVec.truncate 32 rb18.x18 = 500000000#32 →
          BitVec.truncate 32 rb18.x19 = emin →
          BitVec.truncate 32 rb18.x20 = BitVec.ofNat 32 zC →
          rb18.x22 = rb0.sp - 0x2000#64 →
          BitVec.truncate 32 rb18.x23 = BitVec.ofNat 32 aC →
          BitVec.truncate 32 rb18.x24 = rpC →
          BitVec.truncate 32 rb18.x25 = 1953125#32 →
          BitVec.truncate 32 rb18.x28 = e2C →
          CalleeSavedSimd rb0 rb18 →
          let (arrR, aR, zR, _, e2R) := decfloatShiftRightFuel arrC aC zC rpC e2C (fuel + 1)
          Reaches onExit (pl.atomAddr decfloatAtom.id + 0x618#64)
            (decfloatRoundCode pl ∗ CodeAtomLoaded decfloatAtom pl ∗ decfloatRoundRodata pl ∗ C.hex.ctx ∗ C.ctxEx ∗
              regsOwn rb18 ∗ StackBelow (rb0.sp - 0x20b0#64) (cap - 0x20b0) ∗
              DecfloatSavedRegs rb0.sp rb0 ∗
              ptsTo (rb0.sp - 0x2050#64) .full (leBytes32 sign) ∗ ptsToUninit (rb0.sp - 0x204c#64) 12 ∗
              ptsTo (rb0.sp - 0x2040#64) .full (leBytes32 bits) ∗ ptsToUninit (rb0.sp - 0x203c#64) 12 ∗
              ptsTo (rb0.sp - 0x2030#64) .full (leBytes128 (f128OfInt32 sign)) ∗
              ptsToUninit (rb0.sp - 0x2020#64) 16 ∗
              ptsToUninit (rb0.sp - 0x2010#64) 16 ∗
              ptsToWords32 (rb0.sp - 0x2000#64) arrC ∗
              tpidrOwn .discarded tp ∗
              ptsTo (tp - 0xa4#64) .full (leBytes32 oldErrno) ∗ RPost)
            (dfRoundPost ops arrR aR zR bits emin sign e2R oldErrno tp rb0 cap RPost) := by
        intro rb18 hExEq hsp18 hw10_18 hw11_18 hw12_18 hw13_18 hw14_18 hw15_18 hw16_18 hw17_18 hw18_18 hw19_18 hw20_18 hx22_18 hw23_18 hw24_18 hw25_18 hw28_18 hSimd18
        have hrb18 : rb18 = { rb18 with sp := rb0.sp - 0x20b0#64, x22 := rb0.sp - 0x2000#64 } := by
          cases rb18; simp only [MachineRegs.mk.injEq, true_and, and_true]; exact ⟨hx22_18, hsp18⟩
        sep_apply (Entails.of_eq (congrArg regsOwn hrb18))
        sym_steps 1
        rw [hw24_18]
        sym_branch hRp36Eq
        · have hrpEq : rpC = 36#32 := by simpa using hRp36Eq
          have hExF : decfloatExceeds2_113 arrC aC zC rpC = false := by rw [hExEq, hrpEq]; decide
          simp only [decfloatShiftRightFuel, hExF, Bool.false_eq_true, ↓reduceIte]
          sym_bind_regs rbR
          unfold dfRoundPost
          exact Reaches.mono_pre (Entails.trans (by sep_perm) (sepConj_elim_left _ _))
            (decfloat_round_69c_ok onExit pl hPl C tp arrC aC zC bits emin sign e2C oldErrno rb0 rbR cap RPost
              hsp0 hsp_le hCap (hrpEq ▸ hInvC) rfl hw19_18 hw20_18 rfl hw23_18 hw10_18 hw28_18 hSimd18)
        · have hrpNe : rpC ≠ 36#32 := by simpa using hRp36Eq
          have hExT : decfloatExceeds2_113 arrC aC zC rpC = true := by rw [hExEq]; exact decide_eq_true hrpNe
          sym_bind_regs rb6
          exact Reaches.mono_pre (by sep_perm)
            (hAt620 rb6 hExT rfl hw10_18 hw11_18 hw12_18 hw13_18 hw14_18 hw15_18 hw16_18 hw17_18 hw18_18 hw19_18 hw20_18 rfl hw23_18 hw24_18 hw25_18 hw28_18 hSimd18)
      -- Now evaluate the 4-limb comparison ladder (`+059c..+0614`)
      sym_steps 1
      rw [hw23L, hw20L]
      sym_branch hAEqZ
      · exfalso
        have h1 : BitVec.ofNat 32 aC = BitVec.ofNat 32 zC := by simpa using hAEqZ
        have := congrArg BitVec.toNat h1; simp at this; have := hInvC.ha; have := hInvC.hz; exact hInvC.hne (by omega)
      · -- Limb 0 (`aC`)
        sep_apply (ptsTo_focus_u32_ring aC hInvC.hlen hArrBd)
        sym_open_inv as ⟨R0, hRest0⟩
        rw [haMod] at hRest0 ⊢
        rw [← sxtw_lsl2_of_lt2048 aC hInvC.ha, ← hw23L]
        sym_steps 1
        rw [hw23L, sxtw_lsl2_of_lt2048 aC hInvC.ha]
        sep_apply (hRest0 (ringGet arrC aC))
        rw [ringSet_self_eq arrC hInvC.hlen aC]
        sym_steps 1
        rw [hw11L]
        sym_branch hW0Le
        · have h0Le : (ringGet arrC aC).toNat ≤ 10384592 := by simpa [BitVec.le_def] using hW0Le
          have hExEq : decfloatExceeds2_113 arrC aC zC rpC = decide (rpC ≠ 36#32) := by
            unfold decfloatExceeds2_113; simp [haMod, hzMod, hInvC.hne, h0Le]
          sym_bind_regs rb18
          exact Reaches.mono_pre (by sep_perm)
            (hAt618 rb18 hExEq rfl hw10L hw11L hw12L hw13L hw14L hw15L hw16L hw17L hw18L hw19L hw20L rfl hw23L hw24L hw25L hw28L hSimdL)
        · have h0Gt : ¬ ((ringGet arrC aC).toNat ≤ 10384592) := by simpa [BitVec.le_def] using hW0Le
          sym_steps 1
          rw [hw12L]
          sym_branch hW0Ne
          · have h0Ne : (ringGet arrC aC).toNat ≠ 10384593 := by
              intro h; have hbv : ringGet arrC aC = 10384593#32 := BitVec.eq_of_toNat_eq (by rw [h]; decide)
              simp [hbv] at hW0Ne
            have hExT : decfloatExceeds2_113 arrC aC zC rpC = true := by
              unfold decfloatExceeds2_113; simp [haMod, hzMod, hInvC.hne, h0Gt, h0Ne]
            sym_bind_regs rb6
            exact Reaches.mono_pre (by sep_perm)
              (hAt620 rb6 hExT rfl hw10L hw11L hw12L hw13L hw14L hw15L hw16L hw17L hw18L hw19L hw20L rfl hw23L hw24L hw25L hw28L hSimdL)
          · have h0Eq : (ringGet arrC aC).toNat = 10384593 := by
              have h1 : ringGet arrC aC = 10384593#32 := by simpa using hW0Ne
              rw [h1]; decide
            -- Limb 1 (`(aC + 1) % 2048`)
            sym_steps 2
            rw [hw10L, hw20L, ofNat32_add_one aC,
                add_k_and_7ff_w_nat aC 1 hInvC.ha (by omega)]
            sym_branch hI1Eq
            · have h1Eq : (aC + 1) % 2048 = zC := by
                have h1 : BitVec.ofNat 32 zC = BitVec.ofNat 32 ((aC + 1) % 2048) := by simpa using hI1Eq
                have := congrArg BitVec.toNat h1; simp at this; omega
              have hExEq : decfloatExceeds2_113 arrC aC zC rpC = decide (rpC ≠ 36#32) := by
                unfold decfloatExceeds2_113; simp [haMod, hzMod, hInvC.hne, h0Eq, h1Eq]
              sym_bind_regs rb18
              exact Reaches.mono_pre (by sep_perm)
                (hAt618 rb18 hExEq rfl hw10L hw11L hw12L hw13L hw14L hw15L hw16L hw17L hw18L hw19L hw20L rfl hw23L hw24L hw25L hw28L hSimdL)
            · have h1Ne : (aC + 1) % 2048 ≠ zC := by
                intro h; rw [h] at hI1Eq; exact absurd hI1Eq (by simp)
              sep_apply (ptsTo_focus_u32_ring ((aC + 1) % 2048) hInvC.hlen hArrBd)
              sym_open_inv as ⟨R1, hRest1⟩
              have h1Mod : (aC + 1) % 2048 % 2048 = (aC + 1) % 2048 := Nat.mod_eq_of_lt (by omega)
              rw [h1Mod] at hRest1 ⊢
              rw [← sxtw_lsl2_of_lt2048 _ (by omega)]
              sym_steps 1
              rw [sxtw_lsl2_of_lt2048 _ (by omega)]
              sep_apply (hRest1 (ringGet arrC ((aC + 1) % 2048)))
              rw [ringSet_self_eq arrC hInvC.hlen ((aC + 1) % 2048)]
              sym_steps 1
              rw [hw13L]
              sym_branch hW1Le
              · have h1Le : (ringGet arrC ((aC + 1) % 2048)).toNat ≤ 717069654 := by simpa [BitVec.le_def] using hW1Le
                have hExEq : decfloatExceeds2_113 arrC aC zC rpC = decide (rpC ≠ 36#32) := by
                  unfold decfloatExceeds2_113; simp [haMod, hzMod, hInvC.hne, h0Eq, h1Ne, h1Le]
                sym_bind_regs rb18
                exact Reaches.mono_pre (by sep_perm)
                  (hAt618 rb18 hExEq rfl hw10L hw11L hw12L hw13L hw14L hw15L hw16L hw17L hw18L hw19L hw20L rfl hw23L hw24L hw25L hw28L hSimdL)
              · have h1Gt : ¬ ((ringGet arrC ((aC + 1) % 2048)).toNat ≤ 717069654) := by simpa [BitVec.le_def] using hW1Le
                sym_steps 1
                rw [hw14L]
                sym_branch hW1Ne
                · have h1NeV : (ringGet arrC ((aC + 1) % 2048)).toNat ≠ 717069655 := by
                    intro h; have hbv : ringGet arrC ((aC + 1) % 2048) = 717069655#32 := BitVec.eq_of_toNat_eq (by rw [h]; decide)
                    simp [hbv] at hW1Ne
                  have hExT : decfloatExceeds2_113 arrC aC zC rpC = true := by
                    unfold decfloatExceeds2_113; simp [haMod, hzMod, hInvC.hne, h0Eq, h1Ne, h1Gt, h1NeV]
                  sym_bind_regs rb6
                  exact Reaches.mono_pre (by sep_perm)
                    (hAt620 rb6 hExT rfl hw10L hw11L hw12L hw13L hw14L hw15L hw16L hw17L hw18L hw19L hw20L rfl hw23L hw24L hw25L hw28L hSimdL)
                · have h1EqV : (ringGet arrC ((aC + 1) % 2048)).toNat = 717069655 := by
                    have h1 : ringGet arrC ((aC + 1) % 2048) = 717069655#32 := by simpa using hW1Ne
                    rw [h1]; decide
                  -- Limb 2 (`(aC + 2) % 2048`)
                  sym_steps 3
                  rw [hw23L, hw20L, add_k_and_7ff_w_eq aC 2 hInvC.ha (by omega)]
                  sym_branch hI2Eq
                  · have h2Eq : (aC + 2) % 2048 = zC := by
                      have h1 : BitVec.ofNat 32 zC = BitVec.ofNat 32 ((aC + 2) % 2048) := by simpa using hI2Eq
                      have := congrArg BitVec.toNat h1; simp at this; omega
                    have hExEq : decfloatExceeds2_113 arrC aC zC rpC = decide (rpC ≠ 36#32) := by
                      unfold decfloatExceeds2_113; simp [haMod, hzMod, hInvC.hne, h0Eq, h1Ne, h1EqV, h2Eq]
                    sym_bind_regs rb18
                    exact Reaches.mono_pre (by sep_perm)
                      (hAt618 rb18 hExEq rfl hw10L hw11L hw12L hw13L hw14L hw15L hw16L hw17L hw18L hw19L hw20L rfl hw23L hw24L hw25L hw28L hSimdL)
                  · have h2Ne : (aC + 2) % 2048 ≠ zC := by
                      intro h; rw [h] at hI2Eq; exact absurd hI2Eq (by simp)
                    sep_apply (ptsTo_focus_u32_ring ((aC + 2) % 2048) hInvC.hlen hArrBd)
                    sym_open_inv as ⟨R2, hRest2⟩
                    have h2Mod : (aC + 2) % 2048 % 2048 = (aC + 2) % 2048 := Nat.mod_eq_of_lt (by omega)
                    rw [h2Mod] at hRest2 ⊢
                    rw [← sxtw_lsl2_of_lt2048 _ (by omega)]
                    sym_steps 1
                    rw [sxtw_lsl2_of_lt2048 _ (by omega)]
                    sep_apply (hRest2 (ringGet arrC ((aC + 2) % 2048)))
                    rw [ringSet_self_eq arrC hInvC.hlen ((aC + 2) % 2048)]
                    sym_steps 1
                    rw [hw15L]
                    sym_branch hW2Le
                    · have h2Le : (ringGet arrC ((aC + 2) % 2048)).toNat ≤ 257060991 := by simpa [BitVec.le_def] using hW2Le
                      have hExEq : decfloatExceeds2_113 arrC aC zC rpC = decide (rpC ≠ 36#32) := by
                        unfold decfloatExceeds2_113; simp [haMod, hzMod, hInvC.hne, h0Eq, h1Ne, h1EqV, h2Ne, h2Le]
                      sym_bind_regs rb18
                      exact Reaches.mono_pre (by sep_perm)
                        (hAt618 rb18 hExEq rfl hw10L hw11L hw12L hw13L hw14L hw15L hw16L hw17L hw18L hw19L hw20L rfl hw23L hw24L hw25L hw28L hSimdL)
                    · have h2Gt : ¬ ((ringGet arrC ((aC + 2) % 2048)).toNat ≤ 257060991) := by simpa [BitVec.le_def] using hW2Le
                      sym_steps 1
                      rw [hw16L]
                      sym_branch hW2Ne
                      · have h2NeV : (ringGet arrC ((aC + 2) % 2048)).toNat ≠ 257060992 := by
                          intro h; have hbv : ringGet arrC ((aC + 2) % 2048) = 257060992#32 := BitVec.eq_of_toNat_eq (by rw [h]; decide)
                          simp [hbv] at hW2Ne
                        have hExT : decfloatExceeds2_113 arrC aC zC rpC = true := by
                          unfold decfloatExceeds2_113; simp [haMod, hzMod, hInvC.hne, h0Eq, h1Ne, h1EqV, h2Ne, h2Gt, h2NeV]
                        sym_bind_regs rb6
                        exact Reaches.mono_pre (by sep_perm)
                          (hAt620 rb6 hExT rfl hw10L hw11L hw12L hw13L hw14L hw15L hw16L hw17L hw18L hw19L hw20L rfl hw23L hw24L hw25L hw28L hSimdL)
                      · have h2EqV : (ringGet arrC ((aC + 2) % 2048)).toNat = 257060992 := by
                          have h1 : ringGet arrC ((aC + 2) % 2048) = 257060992#32 := by simpa using hW2Ne
                          rw [h1]; decide
                        -- Limb 3 (`(aC + 3) % 2048`)
                        sym_steps 3
                        rw [hw23L, hw20L, add_k_and_7ff_w_eq aC 3 hInvC.ha (by omega)]
                        sym_branch hI3Eq
                        · have h3Eq : (aC + 3) % 2048 = zC := by
                            have h1 : BitVec.ofNat 32 zC = BitVec.ofNat 32 ((aC + 3) % 2048) := by simpa using hI3Eq
                            have := congrArg BitVec.toNat h1; simp at this; omega
                          have hExEq : decfloatExceeds2_113 arrC aC zC rpC = decide (rpC ≠ 36#32) := by
                            unfold decfloatExceeds2_113; simp [haMod, hzMod, hInvC.hne, h0Eq, h1Ne, h1EqV, h2Ne, h2EqV, h3Eq]
                          sym_bind_regs rb18
                          exact Reaches.mono_pre (by sep_perm)
                            (hAt618 rb18 hExEq rfl hw10L hw11L hw12L hw13L hw14L hw15L hw16L hw17L hw18L hw19L hw20L rfl hw23L hw24L hw25L hw28L hSimdL)
                        · have h3Ne : (aC + 3) % 2048 ≠ zC := by
                            intro h; rw [h] at hI3Eq; exact absurd hI3Eq (by simp)
                          sep_apply (ptsTo_focus_u32_ring ((aC + 3) % 2048) hInvC.hlen hArrBd)
                          sym_open_inv as ⟨R3, hRest3⟩
                          have h3Mod : (aC + 3) % 2048 % 2048 = (aC + 3) % 2048 := Nat.mod_eq_of_lt (by omega)
                          rw [h3Mod] at hRest3 ⊢
                          rw [← sxtw_lsl2_of_lt2048 _ (by omega)]
                          sym_steps 1
                          rw [sxtw_lsl2_of_lt2048 _ (by omega)]
                          sep_apply (hRest3 (ringGet arrC ((aC + 3) % 2048)))
                          rw [ringSet_self_eq arrC hInvC.hlen ((aC + 3) % 2048)]
                          sym_steps 1
                          rw [hw17L]
                          sym_branch hW3Hi
                          · have h3Gt : (ringGet arrC ((aC + 3) % 2048)).toNat > 658440191 := by simpa [BitVec.lt_def] using hW3Hi
                            have hExT : decfloatExceeds2_113 arrC aC zC rpC = true := by
                              unfold decfloatExceeds2_113; simp [haMod, hzMod, hInvC.hne, h0Eq, h1Ne, h1EqV, h2Ne, h2EqV, h3Ne, h3Gt]
                            sym_bind_regs rb6
                            exact Reaches.mono_pre (by sep_perm)
                              (hAt620 rb6 hExT rfl hw10L hw11L hw12L hw13L hw14L hw15L hw16L hw17L hw18L hw19L hw20L rfl hw23L hw24L hw25L hw28L hSimdL)
                          · have h3Le : ¬ ((ringGet arrC ((aC + 3) % 2048)).toNat > 658440191) := by simpa [BitVec.lt_def] using hW3Hi
                            have hExEq : decfloatExceeds2_113 arrC aC zC rpC = decide (rpC ≠ 36#32) := by
                              unfold decfloatExceeds2_113; simp [haMod, hzMod, hInvC.hne, h0Eq, h1Ne, h1EqV, h2Ne, h2EqV, h3Ne, h3Le]
                            sym_bind_regs rb18
                            exact Reaches.mono_pre (by sep_perm)
                              (hAt618 rb18 hExEq rfl hw10L hw11L hw12L hw13L hw14L hw15L hw16L hw17L hw18L hw19L hw20L rfl hw23L hw24L hw25L hw28L hSimdL)
  -- Invoke `hLoop` with `fuel = 60000`!
  sym_bind_regs rbL0
  have hMeas0 : shiftRightMeasure arr a rp ≤ 60000 := by
    have := shiftRightMeasure_le_60000 hInv hRpHi; omega
  exact Reaches.mono_pre (by sep_perm)
    (hLoop 60000 arr a z rp e2 rbL0 hInv hRp36 hRpHi hMeas0 rfl
      (by dsimp only [rbL0]; rw [hw23E, ofNat32_add_one_t, trunc32_zext64])
      (by dsimp only [rbL0]; decide) (by dsimp only [rbL0]; decide)
      (by dsimp only [rbL0]; decide) (by dsimp only [rbL0]; decide)
      (by dsimp only [rbL0]; decide) (by dsimp only [rbL0]; decide)
      (by dsimp only [rbL0]; decide) (by dsimp only [rbL0]; decide)
      hw19E hw20E rfl hw23E hw24E (by dsimp only [rbL0]; decide) hw28E hSimd)

end VerifiedLibraries.MuslRust
