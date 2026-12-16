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
public import VerifiedLibraries.MuslRust.Proofs.Floatscan.DecfloatShiftLeft
public import VerifiedLibraries.MuslRust.Generated.MuslRustAtoms

set_option autoImplicit false
set_option maxHeartbeats 600000

/-!
# Musl `decfloat` Strip-Zeros & Mod-9 Alignment Machine Proof (`+0c28..+0cd8`, `+03f4..+0408`)

Verifies `+0c28..+0cd8` and `+03f4..+0408` of `decfloatAtom`, executing `decfloatStripZeros`,
`decfloatAlign9`, and chaining into `decfloat_shift_left_40c_ok`.
-/

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.Pure
open VerifiedLibraries.MuslRust

namespace VerifiedLibraries.MuslRust

/-- Persistent code + `p10s` rodata context for strip-zeros and mod-9 alignment (`+0c28..+0cd8`, `+03f4..+0408`). -/
@[expose] public def decfloatStripCode (pl : LinkPlacement) : SepProp :=
  decfloatShiftLeftCode pl ∗ CodeAtomLoaded decfloatAtom pl ∗ RODataAtomLoaded p10s_4036Atom pl

public instance instSepPersistentDecfloatStripCode (pl : LinkPlacement) :
    SepPersistent (decfloatStripCode pl) := by
  unfold decfloatStripCode; infer_instance

private theorem decfloatAtom_id_eq : (⟨"floatscan", 4⟩ : AtomId) = decfloatAtom.id := rfl

private theorem trunc32_toInt_of_range (x : BitVec 64) (hlo : -17226 ≤ x.toInt) (hhi : x.toInt ≤ 8500) :
    (BitVec.truncate 32 x).toInt = x.toInt := by
  rw [BitVec.toInt_eq_toNat_cond] at hlo hhi ⊢
  rw [BitVec.toInt_eq_toNat_cond]
  simp only [BitVec.truncate, BitVec.toNat_setWidth]
  by_cases hneg : 2 * x.toNat < 2 ^ 64
  · simp only [hneg, ↓reduceIte] at hlo hhi ⊢
    rw [Nat.mod_eq_of_lt (by omega : x.toNat < 2 ^ 32)]
    have hlt32 : 2 * x.toNat < 2 ^ 32 := by omega
    simp only [hlt32, ↓reduceIte]
  · simp only [hneg, ↓reduceIte] at hlo hhi ⊢
    have hge : 2 ^ 64 - 17226 ≤ x.toNat := by omega
    have hlt : x.toNat < 2 ^ 64 := x.isLt
    have hmod : x.toNat % 2 ^ 32 = x.toNat - (2 ^ 64 - 2 ^ 32) := by
      have hdecomp : x.toNat = (x.toNat - (2 ^ 64 - 2 ^ 32)) + (2 ^ 32 - 1) * 2 ^ 32 := by omega
      conv => lhs; rw [hdecomp]
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod]
    have hnotlt : ¬ (2 * (x.toNat - (2 ^ 64 - 2 ^ 32)) < 2 ^ 32) := by omega
    simp only [hnotlt, ↓reduceIte]; omega

private theorem tmod9_bounds (n : Int) :
    (-8 ≤ n.tmod 9 ∧ n.tmod 9 ≤ 8) ∧ (0 ≤ n → 0 ≤ n.tmod 9) ∧ (n < 0 → n.tmod 9 ≤ 0) := by
  have hnonneg : ∀ m : Int, 0 ≤ m → 0 ≤ m.tmod 9 ∧ m.tmod 9 ≤ 8 := fun m hm => by
    have h1 : m.tmod 9 = m % 9 := Int.tmod_eq_emod_of_nonneg hm
    omega
  refine ⟨⟨?_, ?_⟩, fun h => (hnonneg n h).1, fun h => ?_⟩
  · by_cases hn : 0 ≤ n
    · have := (hnonneg n hn).1; omega
    · have h1 := hnonneg (-n) (by omega); rw [Int.neg_tmod] at h1; omega
  · by_cases hn : 0 ≤ n
    · exact (hnonneg n hn).2
    · have h1 := hnonneg (-n) (by omega); rw [Int.neg_tmod] at h1; omega
  · have h1 := hnonneg (-n) (by omega); rw [Int.neg_tmod] at h1; omega

private theorem remAdj_bv_eq (r : Int) (hrLo : -8 ≤ r) (hrHi : r ≤ 8) :
    BitVec.ofInt 32 r + 9#32 = BitVec.ofInt 32 (r + 9) := by
  apply BitVec.eq_of_toInt_eq
  have h9 : (9#32 : BitVec 32).toInt = 9 := by decide
  have hb1 : r.bmod (2 ^ 32) = r := Int.bmod_eq_of_le (by omega) (by omega)
  have hb2 : (r + 9).bmod (2 ^ 32) = r + 9 := Int.bmod_eq_of_le (by omega) (by omega)
  rw [BitVec.toInt_add, BitVec.toInt_ofInt, BitVec.toInt_ofInt, h9, hb1, hb2]

private theorem p10Idx_bv_eq (remAdj : Int) (hLo : 1 ≤ remAdj) (hHi : remAdj ≤ 8) :
    8#32 - BitVec.ofInt 32 remAdj = BitVec.ofNat 32 (8 - remAdj).toNat := by
  apply BitVec.eq_of_toInt_eq
  have h8 : (8#32 : BitVec 32).toInt = 8 := by decide
  have hb1 : remAdj.bmod (2 ^ 32) = remAdj := Int.bmod_eq_of_le (by omega) (by omega)
  have hb2 : (8 - remAdj).bmod (2 ^ 32) = 8 - remAdj := Int.bmod_eq_of_le (by omega) (by omega)
  rw [BitVec.toInt_sub, BitVec.toInt_ofInt, h8, hb1, hb2, BitVec.toInt_eq_toNat_cond]
  simp only [BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega)]
  split <;> omega

private theorem ptr_add4_sub4 (idx : Nat) :
    BitVec.ofNat 64 (4 * idx + 4 + 18446744073709551612) = BitVec.ofNat 64 (4 * idx) := by
  bv_omega

private theorem ptr_add4_next (base : BitVec 64) (idx : Nat) :
    base + BitVec.ofNat 64 (4 * idx) + 4#64 = base + BitVec.ofNat 64 (4 * (idx + 1)) := by
  bv_omega

private theorem ptr_add_zero (base : BitVec 64) :
    base = base + BitVec.ofNat 64 (4 * 0) := by
  bv_omega

private theorem sub_rem_add_9_t (rpC remAdj : BitVec 32) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (rpC - remAdj)) + BitVec.truncate 32 9#64)) =
    rpC - remAdj + 9#32 := by
  bv_omega

private theorem sub_9_t (rpC : BitVec 32) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 (rpC - BitVec.truncate 32 9#64)) = rpC - 9#32 := by
  bv_omega

private theorem k_sub1_lsl2 (k : Nat) :
    (BitVec.ofNat 64 (k + 1) - 1#64) <<< 2 = BitVec.ofNat 64 (4 * k) := by
  bv_omega

private theorem ofNat64_sub1 (k : Nat) :
    BitVec.ofNat 64 (k + 1) - 1#64 = BitVec.ofNat 64 k := by
  bv_omega

private theorem trunc32_ofNat64_succ (k : Nat) :
    BitVec.truncate 32 (BitVec.ofNat 64 (k + 1)) = BitVec.ofNat 32 (k + 1) := by
  bv_omega

private theorem sp_sub_20b0_add_b0 (sp0 : BitVec 64) :
    sp0 - 0x20b0#64 + 0xb0#64 = sp0 - 0x2000#64 := by
  bv_omega

private theorem bv32_eq_of_sub_eq_zero {a b : BitVec 32} (h : a - b = 0#32) : a = b := by
  bv_omega

private theorem smull_rem_eq_iff (rp32 : BitVec 32) (hlo : -17226 ≤ rp32.toInt) (hhi : rp32.toInt ≤ 8500) :
    (rp32 ==
      (BitVec.truncate 32 ((BitVec.signExtend 64 rp32 * 0x38e38e39#64).sshiftRight 33) - rp32.sshiftRight 31) +
      ((BitVec.truncate 32 ((BitVec.signExtend 64 rp32 * 0x38e38e39#64).sshiftRight 33) - rp32.sshiftRight 31) <<< 3)) =
    decide (rp32.toInt.tmod 9 = 0) := by
  have hRem := decfloat_rem9_smull_eq rp32 hlo hhi
  have hB := (tmod9_bounds rp32.toInt).1
  have hSext : BitVec.signExtend 64 0x38e38e39#32 = 0x38e38e39#64 := rfl
  dsimp only at hRem ⊢
  rw [hSext] at hRem
  generalize hQ : (BitVec.truncate 32 ((BitVec.signExtend 64 rp32 * 0x38e38e39#64).sshiftRight 33) - rp32.sshiftRight 31) = q at hRem ⊢
  by_cases h0 : rp32.toInt.tmod 9 = 0
  · rw [h0] at hRem
    have heq : rp32 = q + (q <<< 3) := bv32_eq_of_sub_eq_zero (by simpa using hRem)
    rw [decide_eq_true h0, heq, beq_self_eq_true]
  · have hne : rp32 ≠ q + (q <<< 3) := by
      intro heq
      have hsub : BitVec.ofInt 32 (rp32.toInt.tmod 9) = 0#32 := by
        rw [← hRem, heq, BitVec.sub_self]
      have hi := congrArg BitVec.toInt hsub
      rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)] at hi
      exact h0 (by simpa using hi)
    rw [beq_eq_false_iff_ne.mpr hne, decide_eq_false h0]

private theorem add_1_and_7ff_w_t (a : Nat) (ha : a < 2048) :
    BitVec.truncate 32
      (BitVec.zeroExtend 64
        (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 32 a + BitVec.truncate 32 1#64) &&& 0x7ff000007ff#64))) =
    BitVec.ofNat 32 ((a + 1) % 2048) := by
  rw [trunc32_zext64]; exact add_k_and_7ff_w_eq a 1 ha (by omega)

/-- Standalone 4-atom machine proof of the `decfloatAlign9Loop` (`+0c98..+0cd8`, `+03f4..+0408`). -/
private theorem decfloat_align9_loop_c98_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (p10 emin : BitVec 32) (zStrip : Nat) (remAdj : Int)
    (rb0 : MachineRegs) (RFrame : SepProp) (Q : BitVec 64 → SepProp)
    (hArrBd : (rb0.sp - 0x2000#64).toNat + 8192 ≤ 2 ^ 64)
    (hzMax : zStrip ≤ 2045) (hp10Ne0 : p10 ≠ 0#32)
    (arrA : List (BitVec 32)) (aA zA : Nat) (rpA : BitVec 32)
    (hCont : ∀ rbS : MachineRegs,
      rbS.sp = rb0.sp - 0x20b0#64 →
      BitVec.truncate 32 rbS.x19 = emin →
      BitVec.truncate 32 rbS.x20 = BitVec.ofNat 32 zA →
      rbS.x22 = rb0.sp - 0x2000#64 →
      BitVec.truncate 32 rbS.x23 = BitVec.ofNat 32 aA →
      BitVec.truncate 32 rbS.x24 = rpA →
      CalleeSavedSimd rb0 rbS →
      Reaches onExit (pl.atomAddr decfloatAtom.id + 0x40c#64)
        (CodeAtomLoaded decfloatAtom pl ∗ regsOwn rbS ∗
          ptsToWords32 (rb0.sp - 0x2000#64) arrA ∗ RFrame) Q) :
    ∀ (rem : Nat) (arrC : List (BitVec 32)) (idx a : Nat) (rpC carry : BitVec 32) (rbL : MachineRegs),
      zStrip - idx = rem → arrC.length = 2048 → idx ≤ zStrip → a < 2048 →
      rbL.sp = rb0.sp - 0x20b0#64 →
      rbL.x22 = rb0.sp - 0x2000#64 →
      rbL.x3 = (rb0.sp - 0x2000#64) + BitVec.ofNat 64 (4 * idx) →
      BitVec.truncate 32 rbL.x2 = BitVec.ofNat 32 idx →
      BitVec.truncate 32 rbL.x5 = p10 →
      BitVec.truncate 32 rbL.x7 = carry →
      BitVec.truncate 32 rbL.x8 = BitVec.ofNat 32 a →
      BitVec.truncate 32 rbL.x9 = 1000000000#32 →
      BitVec.truncate 32 rbL.x19 = emin →
      BitVec.truncate 32 rbL.x20 = BitVec.ofNat 32 zStrip →
      BitVec.truncate 32 rbL.x23 = BitVec.ofInt 32 remAdj →
      BitVec.truncate 32 rbL.x24 = rpC →
      CalleeSavedSimd rb0 rbL →
      (let (arr', a', z', rp') := decfloatAlign9Loop arrC p10 zStrip idx a rpC carry
       (arr', a', z', rp' - BitVec.ofInt 32 remAdj + 9#32) = (arrA, aA, zA, rpA)) →
      Reaches onExit (pl.atomAddr decfloatAtom.id + 0xc98#64)
        (CodeAtomLoaded decfloatAtom pl ∗ regsOwn rbL ∗
          ptsToWords32 (rb0.sp - 0x2000#64) arrC ∗ RFrame) Q := by
  intro rem
  induction rem with
  | zero =>
    intro arrC idx a rpC carry rbL hRem hlenC hidxLe haLt hspL hx22L hx3L hw2L hw5L hw7L hw8L hw9L hw19L hw20L hw23L hw24L hSimdL hEqOut
    have hidxEq : idx = zStrip := by omega
    have hrbL : rbL = { rbL with sp := rb0.sp - 0x20b0#64, x22 := rb0.sp - 0x2000#64 } := by
      cases rbL; simp only [MachineRegs.mk.injEq, true_and, and_true]; exact ⟨hx22L, hspL⟩
    sep_apply (Entails.of_eq (congrArg regsOwn hrbL))
    unfold decfloatAlign9Loop at hEqOut
    simp only [show ¬ (idx < zStrip) by omega, ↓reduceIte] at hEqOut
    sym_steps 1
    rw [hw2L, hw20L, hidxEq]
    sym_steps 1
    sym_branch hCarry0
    · rw [hw7L] at hCarry0
      have hc0 : carry = 0#32 := by simpa using hCarry0
      simp only [hc0, ↓reduceIte, Prod.mk.injEq] at hEqOut
      rcases hEqOut with ⟨rfl, rfl, rfl, rfl⟩
      sym_steps 3
      sym_bind_regs rbS
      exact Reaches.mono_pre (by sep_perm)
        (hCont rbS rfl hw19L hw20L rfl
          (by dsimp only [rbS]; rw [trunc32_mov_w, hw8L])
          (by dsimp only [rbS]; rw [trunc32_zext64, hw24L, hw23L]; rfl)
          (calleeSavedSimd_of_eq hSimdL))
    · rw [hw7L] at hCarry0
      have hcNe : carry ≠ 0#32 := by simpa using hCarry0
      simp only [hcNe, ↓reduceIte, Prod.mk.injEq] at hEqOut
      rcases hEqOut with ⟨rfl, rfl, rfl, rfl⟩
      sep_apply (ptsTo_focus_u32_ring zStrip hlenC hArrBd)
      sym_open_inv as ⟨Rz, hRestZ⟩
      have hzMod : zStrip % 2048 = zStrip := Nat.mod_eq_of_lt (by omega)
      rw [hzMod] at hRestZ ⊢
      rw [← sxtw_lsl2_of_lt2048 zStrip (by omega), ← hw20L]
      sym_steps 1
      rw [hw20L, sxtw_lsl2_of_lt2048 zStrip (by omega), hw7L]
      sep_apply (hRestZ carry)
      rw [ringSet, hzMod]
      sym_steps 4
      sym_bind_regs rbS
      exact Reaches.mono_pre (by sep_perm)
        (hCont rbS rfl hw19L
          (by dsimp only [rbS]; rw [trunc32_zext64, hw20L]; exact ofNat32_add_one_t zStrip) rfl
          (by dsimp only [rbS]; rw [trunc32_mov_w, hw8L])
          (by dsimp only [rbS]; rw [trunc32_zext64, hw24L, hw23L]; rfl)
          (calleeSavedSimd_of_eq hSimdL))
  | succ rem ih =>
    intro arrC idx a rpC carry rbL hRem hlenC hidxLe haLt hspL hx22L hx3L hw2L hw5L hw7L hw8L hw9L hw19L hw20L hw23L hw24L hSimdL hEqOut
    have hidxLt : idx < zStrip := by omega
    have hidxLt2048 : idx < 2048 := by omega
    have hrbL : rbL = { rbL with
        sp := rb0.sp - 0x20b0#64, x22 := rb0.sp - 0x2000#64,
        x3 := (rb0.sp - 0x2000#64) + BitVec.ofNat 64 (4 * idx) } := by
      cases rbL; simp only [MachineRegs.mk.injEq, true_and, and_true]; exact ⟨hx3L, hx22L, hspL⟩
    sep_apply (Entails.of_eq (congrArg regsOwn hrbL))
    unfold decfloatAlign9Loop at hEqOut
    simp only [hidxLt, ↓reduceIte] at hEqOut
    sym_steps 1
    rw [hw2L, hw20L]
    sym_branch hIdxEqZ
    · exfalso
      have h1 : BitVec.ofNat 32 idx = BitVec.ofNat 32 zStrip := by simpa using hIdxEqZ
      have := congrArg BitVec.toNat h1; simp at this; omega
    · sep_apply (ptsTo_focus_u32_ring idx hlenC hArrBd)
      sym_open_inv as ⟨Ri, hRestI⟩
      have hidxMod : idx % 2048 = idx := Nat.mod_eq_of_lt hidxLt2048
      rw [hidxMod] at hRestI ⊢
      unfold ringGet
      rw [hidxMod]
      sym_steps 6
      rw [← ptr_add4_sub4 idx]
      sym_steps 1
      rw [ptr_add4_sub4 idx]
      let cur : BitVec 32 := arrC.getD idx 0#32
      let mul : BitVec 32 := BitVec.sdiv 1000000000#32 p10
      let q : BitVec 32 := BitVec.udiv cur p10
      let r : BitVec 32 := cur - q * p10
      let nv : BitVec 32 := q + carry
      let carry' : BitVec 32 := mul * r
      rw [hw5L, hw7L, hw9L, beq_eq_false_iff_ne.mpr hp10Ne0]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hDivEq : arrC.getD idx 0#32 / p10 = q := rfl
      rw [hDivEq]
      sep_apply (hRestI nv)
      rw [ringSet, hidxMod]
      sym_steps! 3
      rw [hw2L, hw8L]
      sym_branch hNeBranch
      · rw [cond_ne_ccmp_eq] at hNeBranch
        have hNotAdv : ¬ (nv = 0#32 ∧ idx = a) := by
          rintro ⟨hnv0, hia⟩; dsimp only [nv] at hnv0; rw [hnv0, hia] at hNeBranch; simp at hNeBranch
        rw [ite_eq_right_iff.mpr (fun h => absurd h hNotAdv)] at hEqOut
        sym_bind_regs rbN
        exact Reaches.mono_pre (by sep_perm)
          (ih (arrC.set idx nv) (idx + 1) a rpC carry' rbN
            (by omega) (by simp [hlenC]) (by omega) haLt rfl rfl
            (by dsimp only [rbN]; rw [show 4 * idx + 4 = 4 * (idx + 1) by omega])
            (by dsimp only [rbN]; rw [trunc32_zext64]; exact ofNat32_add_one_t idx)
            hw5L
            (by dsimp only [rbN]; rw [trunc32_zext64]; exact BitVec.zero_add _)
            hw8L hw9L hw19L hw20L hw23L hw24L (calleeSavedSimd_of_eq hSimdL) hEqOut)
      · rw [cond_ne_ccmp_eq] at hNeBranch
        have hAdv : nv = 0#32 ∧ idx = a := Classical.byContradiction fun hna => by
          by_cases h0 : nv = 0#32
          · have hne : idx ≠ a := fun hia => hna ⟨h0, hia⟩
            have hneBv : BitVec.ofNat 32 idx ≠ BitVec.ofNat 32 a := fun h =>
              hne (by have := congrArg BitVec.toNat h; simp at this; omega)
            dsimp only [nv] at h0; rw [h0] at hNeBranch; simp [hneBv] at hNeBranch
          · dsimp only [nv] at h0; simp [h0] at hNeBranch
        rw [ite_eq_left_iff.mpr (fun h => absurd hAdv h)] at hEqOut
        sym_steps 4
        sym_bind_regs rbN
        exact Reaches.mono_pre (by sep_perm)
          (ih (arrC.set idx nv) (idx + 1) ((a + 1) % 2048) (rpC - 9#32) carry' rbN
            (by omega) (by simp [hlenC]) (by omega) (by omega) rfl rfl
            (by dsimp only [rbN]; rw [show 4 * idx + 4 = 4 * (idx + 1) by omega])
            (by dsimp only [rbN]; rw [trunc32_zext64]; exact ofNat32_add_one_t idx)
            hw5L
            (by dsimp only [rbN]; rw [trunc32_zext64]; exact BitVec.zero_add _)
            (by dsimp only [rbN]; rw [hw8L]; exact add_1_and_7ff_w_t a haLt)
            hw9L hw19L hw20L hw23L
            (by dsimp only [rbN]; rw [hw24L]; exact sub_9_t rpC)
            (calleeSavedSimd_of_eq hSimdL) hEqOut)

/-- Standalone 4-atom machine proof of the strip-zeros loop (`+0c30..+0c3c`). -/
private theorem decfloat_strip_loop_c30_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (arrP : List (BitVec 32)) (kP zStrip : Nat) (emin rp32 : BitVec 32) (rp2 : BitVec 64)
    (rb0 : MachineRegs) (RFrame : SepProp) (Q : BitVec 64 → SepProp)
    (hArrBd : (rb0.sp - 0x2000#64).toNat + 8192 ≤ 2 ^ 64)
    (hLenP : arrP.length = 2048) (hkPMax : kP ≤ 2045) (hNz0 : arrP.getD 0 0#32 ≠ 0#32)
    (hCont : ∀ rb4 : MachineRegs,
      rb4.sp = rb0.sp - 0x20b0#64 →
      rb4.x22 = rb0.sp - 0x2000#64 →
      BitVec.truncate 32 rb4.x19 = emin →
      BitVec.truncate 32 rb4.x20 = BitVec.ofNat 32 zStrip →
      BitVec.truncate 32 rb4.x24 = rp32 →
      rb4.x28 = rp2 →
      CalleeSavedSimd rb0 rb4 →
      Reaches onExit (pl.atomAddr decfloatAtom.id + 0xc40#64)
        (CodeAtomLoaded decfloatAtom pl ∗ regsOwn rb4 ∗
          ptsToWords32 (rb0.sp - 0x2000#64) arrP ∗ RFrame) Q) :
    ∀ (k : Nat) (rbS : MachineRegs),
      1 ≤ k → k ≤ kP →
      rbS.sp = rb0.sp - 0x20b0#64 →
      rbS.x22 = rb0.sp - 0x2000#64 →
      rbS.x25 = BitVec.ofNat 64 k →
      BitVec.truncate 32 rbS.x19 = emin →
      BitVec.truncate 32 rbS.x24 = rp32 →
      rbS.x28 = rp2 →
      CalleeSavedSimd rb0 rbS →
      decfloatStripZeros arrP k = zStrip →
      Reaches onExit (pl.atomAddr decfloatAtom.id + 0xc30#64)
        (CodeAtomLoaded decfloatAtom pl ∗ regsOwn rbS ∗
          ptsToWords32 (rb0.sp - 0x2000#64) arrP ∗ RFrame) Q := by
  intro k
  induction k with
  | zero => intro _ h1; omega
  | succ k ih =>
    intro rbS _ hkLe hspS hx22S hx25S hw19S hw24S hx28S hSimdS hStripEq
    have hrbS : rbS = { rbS with
        sp := rb0.sp - 0x20b0#64, x22 := rb0.sp - 0x2000#64, x25 := BitVec.ofNat 64 (k + 1) } := by
      cases rbS; simp only [MachineRegs.mk.injEq, true_and, and_true]; exact ⟨hx22S, hx25S, hspS⟩
    sep_apply (Entails.of_eq (congrArg regsOwn hrbS))
    sym_steps 2
    sep_apply (ptsTo_focus_u32_ring k hLenP hArrBd)
    sym_open_inv as ⟨Rk, hRestK⟩
    have hkMod : k % 2048 = k := Nat.mod_eq_of_lt (by omega)
    rw [hkMod] at hRestK ⊢
    rw [← k_sub1_lsl2 k]
    sym_steps 1
    rw [k_sub1_lsl2 k]
    sep_apply (hRestK (ringGet arrP k))
    rw [ringSet_self_eq arrP hLenP k]
    unfold ringGet; rw [hkMod]
    sym_branch hZeroK
    · have hk0 : arrP.getD k 0#32 = 0#32 := by simpa [trunc32_zext64] using hZeroK
      have hkPos : 1 ≤ k := by
        cases k with
        | zero => exact absurd hk0 hNz0
        | succ _ => omega
      have hStripNext : decfloatStripZeros arrP k = zStrip := by
        have h := hStripEq; rw [decfloatStripZeros] at h; simp only [hk0, ↓reduceIte] at h; exact h
      sym_bind_regs rbNext
      exact Reaches.mono_pre (by sep_perm)
        (ih rbNext hkPos (by omega) rfl rfl (by dsimp only [rbNext]; exact ofNat64_sub1 k)
          hw19S hw24S hx28S (calleeSavedSimd_of_eq hSimdS) hStripNext)
    · have hkNz : arrP.getD k 0#32 ≠ 0#32 := by simpa [trunc32_zext64] using hZeroK
      have hzEq : zStrip = k + 1 := by
        have h := hStripEq; rw [decfloatStripZeros] at h; simp only [hkNz, ↓reduceIte] at h; exact h.symm
      sym_bind_regs rb4
      exact Reaches.mono_pre (by sep_perm)
        (hCont rb4 rfl rfl hw19S
          (by dsimp only [rb4]; rw [trunc32_mov_w, hzEq]; exact trunc32_ofNat64_succ k)
          hw24S hx28S (calleeSavedSimd_of_eq hSimdS))

/-- Bundled pure result of strip-zeros + align-mod-9 + shift-left + shift-right + rounding. -/
@[expose] public def decfloatStripAlignVal (ops : F128Ops) (arrP : List (BitVec 32)) (kP : Nat)
    (bits emin sign : BitVec 32) (rp2 : BitVec 64) : BitVec 128 × Option (BitVec 32) :=
  let rp32 := BitVec.truncate 32 rp2
  let zStrip := decfloatStripZeros arrP kP
  let (arrA, aA, zA, rpA) := decfloatAlign9 arrP zStrip rp32
  let (arrL, aL, zL, rpL, e2L) := decfloatShiftLeftFuel arrA aA zA rpA 0#32 6000
  let (arrR, aR, zR, _, e2R) := decfloatShiftRightFuel arrL aL zL rpL e2L 60000
  decfloatRound ops arrR aR zR bits emin sign e2R

private theorem let4_eq {α β γ δ : Type _} {ζ : Sort _} {p : α × β × γ × δ} {a b c d}
    (h : p = (a, b, c, d)) (f : α → β → γ → δ → ζ) :
    (let (x, y, z, u) := p; f x y z u) = f a b c d := by
  subst h; rfl

private theorem let5_eq {α β γ δ ε : Type _} {ζ : Sort _} {p : α × β × γ × δ × ε} {a b c d e}
    (h : p = (a, b, c, d, e)) (f : α → β → γ → δ → ε → ζ) :
    (let (x, y, z, u, v) := p; f x y z u v) = f a b c d e := by
  subst h; rfl

private theorem decfloatStripAlignVal_eq (ops : F128Ops) (arrP : List (BitVec 32)) (kP : Nat)
    (bits emin sign : BitVec 32) (rp2 : BitVec 64)
    {arrA arrL arrR : List (BitVec 32)} {aA zA aL zL aR zR : Nat}
    {rpA rpL e2L rpR e2R : BitVec 32} {rv : BitVec 128} {eo : Option (BitVec 32)}
    (hAlignRes : decfloatAlign9 arrP (decfloatStripZeros arrP kP) (BitVec.truncate 32 rp2) = (arrA, aA, zA, rpA))
    (hSlRes : decfloatShiftLeftFuel arrA aA zA rpA 0#32 6000 = (arrL, aL, zL, rpL, e2L))
    (hSrRes : decfloatShiftRightFuel arrL aL zL rpL e2L 60000 = (arrR, aR, zR, rpR, e2R))
    (hRdRes : decfloatRound ops arrR aR zR bits emin sign e2R = (rv, eo)) :
    decfloatStripAlignVal ops arrP kP bits emin sign rp2 = (rv, eo) := by
  unfold decfloatStripAlignVal
  refine (let4_eq hAlignRes fun arrA' aA' zA' rpA' =>
    let (arrL', aL', zL', rpL', e2L') := decfloatShiftLeftFuel arrA' aA' zA' rpA' 0#32 6000
    let (arrR', aR', zR', _, e2R') := decfloatShiftRightFuel arrL' aL' zL' rpL' e2L' 60000
    decfloatRound ops arrR' aR' zR' bits emin sign e2R').trans ?_
  refine (let5_eq hSlRes fun arrL' aL' zL' rpL' e2L' =>
    let (arrR', aR', zR', _, e2R') := decfloatShiftRightFuel arrL' aL' zL' rpL' e2L' 60000
    decfloatRound ops arrR' aR' zR' bits emin sign e2R').trans ?_
  refine (let5_eq hSrRes fun arrR' aR' zR' _ e2R' =>
    decfloatRound ops arrR' aR' zR' bits emin sign e2R').trans ?_
  exact hRdRes

private theorem decfloat_shift_left_40c_direct (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ops : F128Ops} {addStk subStk mulStk divStk fmodStk shStk : Nat}
    (hPl : DecfloatPlacement pl) (C : DecfloatCallees onExit pl ops addStk subStk mulStk divStk fmodStk)
    (tp : BitVec 64) (arr : List (BitVec 32)) (a z : Nat)
    (bits emin sign rp oldErrno : BitVec 32)
    (rb0 rbE : MachineRegs) (cap : Nat) (RPost : SepProp)
    {arrL arrR : List (BitVec 32)} {aL zL aR zR : Nat}
    {rpL e2L rpR e2R : BitVec 32} {rv : BitVec 128} {eo : Option (BitVec 32)}
    (hSlRes : decfloatShiftLeftFuel arr a z rp 0#32 6000 = (arrL, aL, zL, rpL, e2L))
    (hSrRes : decfloatShiftRightFuel arrL aL zL rpL e2L 60000 = (arrR, aR, zR, rpR, e2R))
    (hRdRes : decfloatRound ops arrR aR zR bits emin sign e2R = (rv, eo))
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_le : 0x20b0 ≤ rb0.sp.toNat)
    (hCap : decfloatStackNeed addStk subStk mulStk divStk fmodStk shStk ≤ cap)
    (hInv : RingInv arr a z rp) (hRpHi : rp.toInt ≤ 8509)
    (hspE : rbE.sp = rb0.sp - 0x20b0#64)
    (hw19E : BitVec.truncate 32 rbE.x19 = emin)
    (hw20E : BitVec.truncate 32 rbE.x20 = BitVec.ofNat 32 z)
    (hx22E : rbE.x22 = rb0.sp - 0x2000#64)
    (hw23E : BitVec.truncate 32 rbE.x23 = BitVec.ofNat 32 a)
    (hw24E : BitVec.truncate 32 rbE.x24 = rp)
    (hSimd : CalleeSavedSimd rb0 rbE) :
    Reaches onExit (pl.atomAddr decfloatAtom.id + 0x40c#64)
      (decfloatShiftLeftCode pl ∗ decfloatRoundRodata pl ∗ C.hex.ctx ∗ C.ctxEx ∗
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
  have hSl := decfloat_shift_left_40c_ok onExit pl hPl C tp arr a z bits emin sign rp oldErrno rb0 rbE cap RPost
    hsp0 hsp_le hCap hInv hRpHi hspE hw19E hw20E hx22E hw23E hw24E hSimd
  unfold decfloatAddr at hSl; rw [decfloatAtom_id_eq] at hSl
  have h1 := let5_eq hSlRes (fun arrL' aL' zL' rpL' e2L' =>
    let (arrR', aR', zR', _, e2R') := decfloatShiftRightFuel arrL' aL' zL' rpL' e2L' 60000
    let (rv', eo') := decfloatRound ops arrR' aR' zR' bits emin sign e2R'
    Reaches onExit (pl.atomAddr decfloatAtom.id + 0x40c#64)
      (decfloatShiftLeftCode pl ∗ decfloatRoundRodata pl ∗ C.hex.ctx ∗ C.ctxEx ∗
        regsOwn rbE ∗ StackBelow (rb0.sp - 0x20b0#64) (cap - 0x20b0) ∗
        DecfloatSavedRegs rb0.sp rb0 ∗
        ptsTo (rb0.sp - 0x2050#64) .full (leBytes32 sign) ∗ ptsToUninit (rb0.sp - 0x204c#64) 12 ∗
        ptsTo (rb0.sp - 0x2040#64) .full (leBytes32 bits) ∗ ptsToUninit (rb0.sp - 0x203c#64) 12 ∗
        ptsTo (rb0.sp - 0x2030#64) .full (leBytes128 (f128OfInt32 sign)) ∗
        ptsToUninit (rb0.sp - 0x2020#64) 16 ∗ ptsToUninit (rb0.sp - 0x2010#64) 16 ∗
        ptsToWords32 (rb0.sp - 0x2000#64) arr ∗
        tpidrOwn .discarded tp ∗ ptsTo (tp - 0xa4#64) .full (leBytes32 oldErrno) ∗ RPost)
      fun pc' => ⌜pc' = rb0.x30⌝ ∗ sepExists fun rb' =>
        ⌜CalleeSavedPreserved rb0 rb' ∧ rb'.simd.v0 = rv'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp cap ∗
        tpidrOwn .discarded tp ∗ ptsTo (tp - 0xa4#64) .full (leBytes32 (eo'.getD oldErrno)) ∗ RPost)
  have h2 := let5_eq hSrRes (fun arrR' aR' zR' _ e2R' =>
    let (rv', eo') := decfloatRound ops arrR' aR' zR' bits emin sign e2R'
    Reaches onExit (pl.atomAddr decfloatAtom.id + 0x40c#64)
      (decfloatShiftLeftCode pl ∗ decfloatRoundRodata pl ∗ C.hex.ctx ∗ C.ctxEx ∗
        regsOwn rbE ∗ StackBelow (rb0.sp - 0x20b0#64) (cap - 0x20b0) ∗
        DecfloatSavedRegs rb0.sp rb0 ∗
        ptsTo (rb0.sp - 0x2050#64) .full (leBytes32 sign) ∗ ptsToUninit (rb0.sp - 0x204c#64) 12 ∗
        ptsTo (rb0.sp - 0x2040#64) .full (leBytes32 bits) ∗ ptsToUninit (rb0.sp - 0x203c#64) 12 ∗
        ptsTo (rb0.sp - 0x2030#64) .full (leBytes128 (f128OfInt32 sign)) ∗
        ptsToUninit (rb0.sp - 0x2020#64) 16 ∗ ptsToUninit (rb0.sp - 0x2010#64) 16 ∗
        ptsToWords32 (rb0.sp - 0x2000#64) arr ∗
        tpidrOwn .discarded tp ∗ ptsTo (tp - 0xa4#64) .full (leBytes32 oldErrno) ∗ RPost)
      fun pc' => ⌜pc' = rb0.x30⌝ ∗ sepExists fun rb' =>
        ⌜CalleeSavedPreserved rb0 rb' ∧ rb'.simd.v0 = rv'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp cap ∗
        tpidrOwn .discarded tp ∗ ptsTo (tp - 0xa4#64) .full (leBytes32 (eo'.getD oldErrno)) ∗ RPost)
  have hSl' := h2.mp (h1.mp hSl)
  rw [hRdRes] at hSl'
  exact hSl'

/-- Verifies `+0c28..+0cd8` and `+03f4..+0408` of `decfloatAtom`, executing `decfloatStripZeros`,
    `decfloatAlign9`, and chaining into `decfloat_shift_left_40c_ok`. -/
public theorem decfloat_strip_align_c28_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ops : F128Ops} {addStk subStk mulStk divStk fmodStk shStk : Nat}
    (hPl : DecfloatPlacement pl) (C : DecfloatCallees onExit pl ops addStk subStk mulStk divStk fmodStk)
    (tp : BitVec 64) (arrP : List (BitVec 32)) (kP : Nat)
    (bits emin sign : BitVec 32) (rp2 : BitVec 64) (oldErrno : BitVec 32)
    (rb0 rbE : MachineRegs) (cap : Nat) (RPost : SepProp)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_le : 0x20b0 ≤ rb0.sp.toNat)
    (hCap : decfloatStackNeed addStk subStk mulStk divStk fmodStk shStk ≤ cap)
    (hLenP : arrP.length = 2048) (hkP1 : 1 ≤ kP) (hkPMax : kP ≤ 2045)
    (hNz0 : arrP.getD 0 0#32 ≠ 0#32)
    (hLimbsP : ∀ i < kP, (arrP.getD i 0#32).toNat < 10 ^ 9)
    (hRpLo : -17226 ≤ rp2.toInt) (hRpHi : rp2.toInt ≤ 8500)
    (hspE : rbE.sp = rb0.sp - 0x20b0#64)
    (hw19E : BitVec.truncate 32 rbE.x19 = emin)
    (hw24E : BitVec.truncate 32 rbE.x24 = BitVec.truncate 32 rp2)
    (hw25E : BitVec.truncate 32 rbE.x25 = BitVec.ofNat 32 kP)
    (hx28E : rbE.x28 = rp2)
    (hSimd : CalleeSavedSimd rb0 rbE) :
    Reaches onExit (decfloatAddr pl + 0xc28#64)
      (decfloatStripCode pl ∗ decfloatRoundRodata pl ∗
        C.hex.ctx ∗ C.ctxEx ∗
        regsOwn rbE ∗ StackBelow (rb0.sp - 0x20b0#64) (cap - 0x20b0) ∗
        DecfloatSavedRegs rb0.sp rb0 ∗
        ptsTo (rb0.sp - 0x2050#64) .full (leBytes32 sign) ∗ ptsToUninit (rb0.sp - 0x204c#64) 12 ∗
        ptsTo (rb0.sp - 0x2040#64) .full (leBytes32 bits) ∗ ptsToUninit (rb0.sp - 0x203c#64) 12 ∗
        ptsTo (rb0.sp - 0x2030#64) .full (leBytes128 (f128OfInt32 sign)) ∗
        ptsToUninit (rb0.sp - 0x2020#64) 16 ∗
        ptsToUninit (rb0.sp - 0x2010#64) 16 ∗
        ptsToWords32 (rb0.sp - 0x2000#64) arrP ∗
        tpidrOwn .discarded tp ∗
        ptsTo (tp - 0xa4#64) .full (leBytes32 oldErrno) ∗ RPost)
      fun pc' =>
        let (rv, eo) := decfloatStripAlignVal ops arrP kP bits emin sign rp2
        ⌜pc' = rb0.x30⌝ ∗
        sepExists fun rb' =>
          ⌜CalleeSavedPreserved rb0 rb' ∧ rb'.simd.v0 = rv⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp cap ∗
          tpidrOwn .discarded tp ∗
          ptsTo (tp - 0xa4#64) .full (leBytes32 (eo.getD oldErrno)) ∗ RPost := by
  let rp32 : BitVec 32 := BitVec.truncate 32 rp2
  let zStrip := decfloatStripZeros arrP kP
  rcases hAlignRes : decfloatAlign9 arrP zStrip rp32 with ⟨arrA, aA, zA, rpA⟩
  rcases hSlRes : decfloatShiftLeftFuel arrA aA zA rpA 0#32 6000 with ⟨arrL, aL, zL, rpL, e2L⟩
  rcases hSrRes : decfloatShiftRightFuel arrL aL zL rpL e2L 60000 with ⟨arrR, aR, zR, rpR, e2R⟩
  rcases hRdRes : decfloatRound ops arrR aR zR bits emin sign e2R with ⟨rv, eo⟩
  simp only [decfloatStripAlignVal_eq ops arrP kP bits emin sign rp2 hAlignRes hSlRes hSrRes hRdRes]
  unfold decfloatStripCode
  have hp10 : p10s_4036Atom.relocs = [] ∧ p10s_4036Atom.bytes = decfloatP10sBytes := by decide +kernel
  have hP10sMat : RODataAtomLoaded p10s_4036Atom pl ⊢
      ptsTo (pl.atomAddr p10s_4036Atom.id) .discarded decfloatP10sBytes := by
    rw [← hp10.2]; exact roDataAtomLoaded_noRelocs hp10.1 rfl
  sep_apply hP10sMat
  have hArrBd : (rb0.sp - 0x2000#64).toNat + 8192 ≤ 2 ^ 64 := by bv_omega
  have hRp32Int : rp32.toInt = rp2.toInt := trunc32_toInt_of_range rp2 hRpLo hRpHi
  have hStripInv := decfloatStripZeros_inv arrP kP hkP1 hNz0
  have hAlignInv := decfloatAlign9_inv arrP zStrip rp32 hLenP hStripInv.1 (by omega) hNz0
    (fun i hi => hLimbsP i (by omega)) (by omega) (by omega)
  rw [hAlignRes] at hAlignInv
  have hrbE : rbE = { rbE with sp := rb0.sp - 0x20b0#64 } := by
    cases rbE; simp only [MachineRegs.mk.injEq, true_and, and_true]; exact hspE
  sep_apply (Entails.of_eq (congrArg regsOwn hrbE))
  unfold decfloatAddr
  rw [decfloatAtom_id_eq]
  -- `+0c28..+0c2c`: `sxtw x25, w25; add x22, sp, #0xb0`
  sym_steps 2
  let RShared : SepProp :=
    decfloatShiftLeftCode pl ∗ decfloatRoundRodata pl ∗ C.hex.ctx ∗ C.ctxEx ∗
    StackBelow (rb0.sp - 0x20b0#64) (cap - 0x20b0) ∗ DecfloatSavedRegs rb0.sp rb0 ∗
    ptsTo (rb0.sp - 0x2050#64) .full (leBytes32 sign) ∗ ptsToUninit (rb0.sp - 0x204c#64) 12 ∗
    ptsTo (rb0.sp - 0x2040#64) .full (leBytes32 bits) ∗ ptsToUninit (rb0.sp - 0x203c#64) 12 ∗
    ptsTo (rb0.sp - 0x2030#64) .full (leBytes128 (f128OfInt32 sign)) ∗
    ptsToUninit (rb0.sp - 0x2020#64) 16 ∗ ptsToUninit (rb0.sp - 0x2010#64) 16 ∗
    tpidrOwn .discarded tp ∗ ptsTo (tp - 0xa4#64) .full (leBytes32 oldErrno) ∗ RPost
  let RWithP10 : SepProp := ptsTo (pl.atomAddr p10s_4036Atom.id) .discarded decfloatP10sBytes ∗ RShared
  let QFin : BitVec 64 → SepProp := fun pc' =>
    ⌜pc' = rb0.x30⌝ ∗
    sepExists fun rb' =>
      ⌜CalleeSavedPreserved rb0 rb' ∧ rb'.simd.v0 = rv⌝ ∗
      regsOwn rb' ∗ StackBelow rb0.sp cap ∗
      tpidrOwn .discarded tp ∗
      ptsTo (tp - 0xa4#64) .full (leBytes32 (eo.getD oldErrno)) ∗ RPost
  -- Launch strip-zeros loop (`+0c30..+0c3c`), then prove mod-9 alignment (`+0c40..+0c94`) and launch `decfloat_align9_loop_c98_ok`!
  sym_bind_regs rbS0
  have hx25S0 : rbS0.x25 = BitVec.ofNat 64 kP := by
    dsimp only [rbS0]; exact sxtw_raw_eq rbE.x25 kP (by omega) hw25E
  refine Reaches.mono_pre (by simp only [RWithP10, RShared]; sep_perm)
    (decfloat_strip_loop_c30_ok onExit pl arrP kP zStrip emin rp32 rp2 rb0 RWithP10 QFin
      hArrBd hLenP hkPMax hNz0 ?_ kP rbS0 hkP1 (Nat.le_refl _) rfl
      (by dsimp only [rbS0]; exact sp_sub_20b0_add_b0 rb0.sp) hx25S0 hw19E hw24E hx28E
      (calleeSavedSimd_of_eq hSimd) rfl)
  intro rb4 hsp4 hx22_4 hw19_4 hw20_4 hw24_4 hx28_4 hSimd4
  have hrb4 : rb4 = { rb4 with sp := rb0.sp - 0x20b0#64, x22 := rb0.sp - 0x2000#64 } := by
    cases rb4; simp only [MachineRegs.mk.injEq, true_and, and_true]; exact ⟨hx22_4, hsp4⟩
  sep_apply (Entails.of_eq (congrArg regsOwn hrb4))
  -- `+0c40..+0c44`: load `0x38e38e39` into `w23`, normalize, then `+0c48..+0c58`: `smull` remainder mod 9
  sym_steps 2
  sym_bind_regs rbM
  have hw24M : BitVec.truncate 32 rbM.x24 = rp32 := hw24_4
  have hrbM : rbM = { rbM with x23 := 0x38e38e39#64 } := by
    simp only [rbM, MachineRegs.mk.injEq, true_and, and_true]; decide
  sep_apply (Entails.of_eq (congrArg regsOwn hrbM))
  sym_steps 5
  have hSbfm1 : (BitfieldOp.SBFM == BitfieldOp.UBFM) = false := rfl
  have hSbfm2 : (BitfieldOp.SBFM == BitfieldOp.SBFM) = true := rfl
  have hConst : BitVec.truncate 32 0x38e38e39#64 = 0x38e38e39#32 := rfl
  rw [hSbfm1, hSbfm2, hw24M, hConst]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hRemEq := decfloat_rem9_smull_eq rp32 (by omega) (by omega)
  have hSextConst : BitVec.signExtend 64 0x38e38e39#32 = 0x38e38e39#64 := rfl
  have hRemIff := smull_rem_eq_iff rp32 (by omega) (by omega)
  dsimp only at hRemEq hRemIff
  rw [hSextConst] at hRemEq
  sym_branch hRemZero
  · have hRem0 : rp32.toInt.tmod 9 = 0 := of_decide_eq_true hRemZero
    have hAlign0 : decfloatAlign9 arrP zStrip rp32 = (arrP, 0, zStrip, rp32) := by
      unfold decfloatAlign9; simp [hRem0]
    rw [hAlign0, Prod.mk.injEq] at hAlignRes
    rcases hAlignRes with ⟨rfl, rfl, rfl, rfl⟩
    sym_bind_regs rbS
    have hw23S : BitVec.truncate 32 rbS.x23 = BitVec.ofNat 32 0 := by
      dsimp only [rbS]; rw [trunc32_zext64, hRemEq, hRem0]; decide
    exact Reaches.mono_pre
      (Entails.trans (by simp only [RWithP10, RShared]; sep_perm) (sepConj_elim_left _ _))
      (decfloat_shift_left_40c_direct onExit pl hPl C tp arrP 0 zStrip bits emin sign rp32 oldErrno rb0 rbS cap RPost
        hSlRes hSrRes hRdRes hsp0 hsp_le hCap hAlignInv.1 hAlignInv.2 rfl hw19_4 hw20_4 rfl hw23S hw24_4
        (calleeSavedSimd_of_eq hSimd4))
  · have hRemNe0 : rp32.toInt.tmod 9 ≠ 0 := of_decide_eq_false hRemZero
    have hTmod := tmod9_bounds rp32.toInt
    let remSigned : Int := rp32.toInt.tmod 9
    let remAdj : Int := if rp32.toInt < 0 then remSigned + 9 else remSigned
    have hRemAdjBd : 1 ≤ remAdj ∧ remAdj ≤ 8 := by
      dsimp only [remAdj, remSigned]
      by_cases hn : rp32.toInt < 0
      · simp only [hn, ↓reduceIte]; have := hTmod.2.2 hn; omega
      · simp only [hn, ↓reduceIte]; have := hTmod.2.1 (by omega); omega
    let p10Idx : Nat := (8 - remAdj).toNat
    have hp10IdxLt : p10Idx < 8 := by omega
    let p10 : BitVec 32 := decfloatP10s p10Idx
    -- `+0c60..+0c8c` (12 insns)
    sym_steps 12
    have hW23Eq :
        (if decide (rb4.x28.toInt < 0) then BitVec.ofInt 32 remSigned + 9#32 else BitVec.ofInt 32 remSigned) =
          BitVec.ofInt 32 remAdj := by
      rw [hx28_4, ← hRp32Int]
      dsimp only [remAdj]
      by_cases hn : rp32.toInt < 0
      · simp only [hn, decide_true, ↓reduceIte]; exact remAdj_bv_eq remSigned hTmod.1.1 hTmod.1.2
      · simp only [hn, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hW1Eq : 8#32 - BitVec.ofInt 32 remAdj = BitVec.ofNat 32 p10Idx :=
      p10Idx_bv_eq remAdj hRemAdjBd.1 hRemAdjBd.2
    have hP10sFocus : RWithP10 ⊢
        ptsTo (pl.atomAddr p10s_4036Atom.id + BitVec.ofNat 64 (4 * p10Idx)) .discarded (leBytes32 p10) ∗ RShared :=
      sepConj_mono (ptsTo_focus_p10s (pl.atomAddr p10s_4036Atom.id) p10Idx hp10IdxLt) (Entails.refl _)
    sep_apply hP10sFocus
    sym_bind_regs rbPreLdr
    have hrbPreLdr_x0 : rbPreLdr.x0 = pl.atomAddr p10s_4036Atom.id := by
      dsimp only [rbPreLdr]; exact AtomSep.Pure.pageOf_add_lo12Of (pl.atomAddr p10s_4036Atom.id)
    have hrbPreLdr_w23 : BitVec.truncate 32 rbPreLdr.x23 = BitVec.ofInt 32 remAdj := by
      dsimp only [rbPreLdr]
      rw [trunc32_zext64, hRemEq]
      split <;> rename_i hSlt
      · rw [trunc32_zext64]
        have hLt : rb4.x28.toInt < 0 := by
          have := (BitVec.slt_iff_toInt_lt (x := rb4.x28) (y := 0#64)).mp hSlt
          simpa using this
        simpa [hLt, remSigned] using hW23Eq
      · rw [trunc32_zext64]
        have hGe : ¬ rb4.x28.toInt < 0 := by
          intro hLt; apply hSlt
          exact (BitVec.slt_iff_toInt_lt (x := rb4.x28) (y := 0#64)).mpr (by simpa using hLt)
        simpa [hGe, remSigned] using hW23Eq
    have hrbPreLdr_x23 : rbPreLdr.x23 = BitVec.zeroExtend 64 (BitVec.ofInt 32 remAdj) := by
      rw [← hrbPreLdr_w23]; dsimp only [rbPreLdr]; rw [trunc32_zext64]
    have hrbPreLdr_x1 : rbPreLdr.x1 = BitVec.zeroExtend 64 (BitVec.ofNat 32 p10Idx) := by
      have h23 : BitVec.truncate 32 rbPreLdr.x23 = BitVec.ofInt 32 remAdj := hrbPreLdr_w23
      dsimp only [rbPreLdr] at h23 ⊢
      rw [trunc32_zext64] at h23
      rw [h23, show BitVec.truncate 32 8#64 = 8#32 from rfl, hW1Eq]
    have hrbPreLdr : rbPreLdr = { rbPreLdr with
        x0 := pl.atomAddr p10s_4036Atom.id,
        x1 := BitVec.zeroExtend 64 (BitVec.ofNat 32 p10Idx),
        x23 := BitVec.zeroExtend 64 (BitVec.ofInt 32 remAdj) } := by
      have h0 := hrbPreLdr_x0; have h1 := hrbPreLdr_x1; have h23 := hrbPreLdr_x23
      dsimp only [rbPreLdr] at h0 h1 h23 ⊢
      simp only [MachineRegs.mk.injEq, true_and, and_true]
      exact ⟨h0, h1, h23⟩
    sep_apply (Entails.of_eq (congrArg regsOwn hrbPreLdr))
    have hP10Addr :
        pl.atomAddr p10s_4036Atom.id + BitVec.ofNat 64 (4 * p10Idx) =
        pl.atomAddr p10s_4036Atom.id + (BitVec.signExtend 64 (BitVec.ofNat 32 p10Idx) <<< 2) := by
      rw [sxtw_lsl2_of_lt2048 p10Idx (by omega)]
    rw [hP10Addr]
    -- `+0c90..+0c94`: `ldr w5, [x0, w1, sxtw #2]; movk w9, #0x3b9a, lsl #16`
    sym_steps 2
    sym_bind_regs rbL0
    have hAlignInit :
        (let (arr', a', z', rp') := decfloatAlign9Loop arrP p10 zStrip 0 0 rp32 0#32
         (arr', a', z', rp' - BitVec.ofInt 32 remAdj + 9#32) = (arrA, aA, zA, rpA)) := by
      rw [← hAlignRes]; unfold decfloatAlign9; simp only [hRemNe0, ↓reduceIte]
      rcases decfloatAlign9Loop arrP p10 zStrip 0 0 rp32 0#32 with ⟨_, _, _, _⟩; rfl
    have hp10Ne0 : p10 ≠ 0#32 := by
      dsimp only [p10]
      have : p10Idx = 0 ∨ p10Idx = 1 ∨ p10Idx = 2 ∨ p10Idx = 3 ∨ p10Idx = 4 ∨ p10Idx = 5 ∨ p10Idx = 6 ∨ p10Idx = 7 := by omega
      rcases this with h | h | h | h | h | h | h | h <;> rw [h] <;> decide
    refine Reaches.mono_pre
      (Entails.trans
        (by sep_perm : _ ⊢ ptsTo (pl.atomAddr p10s_4036Atom.id + BitVec.signExtend 64 (BitVec.ofNat 32 p10Idx) <<< 2) .discarded (leBytes32 p10) ∗
          (CodeAtomLoaded decfloatAtom pl ∗ regsOwn rbL0 ∗ ptsToWords32 (rb0.sp - 0x2000#64) arrP ∗ RShared))
        (sepConj_elim_right _ _))
      (decfloat_align9_loop_c98_ok onExit pl p10 emin zStrip remAdj rb0 RShared QFin
        hArrBd (by omega) hp10Ne0 arrA aA zA rpA ?_
        zStrip arrP 0 0 rp32 0#32 rbL0 (by omega) hLenP (by omega) (by omega) rfl rfl
        (by dsimp only [rbL0]; exact ptr_add_zero _)
        (by dsimp only [rbL0]; decide)
        (by dsimp only [rbL0]; rw [trunc32_zext64])
        (by dsimp only [rbL0]; decide)
        (by dsimp only [rbL0]; decide)
        (by dsimp only [rbL0]; decide)
        hw19_4 hw20_4
        (by dsimp only [rbL0]; exact trunc32_zext64 _)
        hw24_4 (calleeSavedSimd_of_eq hSimd4) hAlignInit)
    intro rbS hspS hw19S hw20S hx22S hw23S hw24S hSimdS
    exact Reaches.mono_pre
      (Entails.trans (by simp only [RShared]; sep_perm : _ ⊢ CodeAtomLoaded decfloatAtom pl ∗ _) (sepConj_elim_right _ _))
      (decfloat_shift_left_40c_direct onExit pl hPl C tp arrA aA zA bits emin sign rpA oldErrno rb0 rbS cap RPost
        hSlRes hSrRes hRdRes hsp0 hsp_le hCap hAlignInv.1 hAlignInv.2 hspS hw19S hw20S hx22S hw23S hw24S hSimdS)

end VerifiedLibraries.MuslRust
