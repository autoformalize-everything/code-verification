/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.MuslRust.Proofs.PrintfEngine.ParseFormat
public import VerifiedLibraries.MuslRust.Proofs.PrintfEngine.OutputTail

/-!
# `states` DFA & Decimal `getint` Loops (`PrintfEngine.ParseDfa`)

- **Layer / Role**: Untrusted machine-code proof (`Role::Proof`, zero TCB cost).
- **Purpose**: Proves musl `printf_core`'s `states[8][58]` modifier/specifier DFA loop
  (`+03cc..+0410`) and both inlined `getint` decimal-digit loops (`+0234..+027c` for width
  and `+038c..+03bc` for precision).
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.MuslRust.PrintfEngine

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VerifiedLibraries.MuslRust

private theorem states_x5_offset_eq' (x11 : BitVec 64) (ps : Nat) (hps : ps < 8)
    (hx11 : x11.truncate 32 = BitVec.ofNat 32 ps) :
    (((x11 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 8 - 1)) <<< 3 -
        BitVec.zeroExtend 64 (BitVec.truncate 8 x11)) <<< 2 +
        BitVec.zeroExtend 64 (BitVec.truncate 8 x11)) <<< 1 =
      BitVec.ofNat 64 (58 * ps) := by
  have h1 : x11 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 8 - 1) =
      (x11.truncate 32).zeroExtend 64 &&& 0xff#64 := by bv_solve
  have h2 : BitVec.zeroExtend 64 (BitVec.truncate 8 x11) =
      (x11.truncate 32).zeroExtend 64 &&& 0xff#64 := by bv_solve
  have h3 : (BitVec.ofNat 32 ps).zeroExtend 64 = BitVec.ofNat 64 ps := by
    apply BitVec.eq_of_toNat_eq; simp; omega
  rw [h1, h2, hx11, h3]
  exact states_row_offset_eq ps hps

private theorem bv8_col_se64' {ch : BitVec 8} (hle : ch.zeroExtend 32 - 0x41#32 ≤ 0x39#32) :
    (ch.zeroExtend 32 - 0x41#32).signExtend 64 =
      BitVec.ofNat 64 (ch.zeroExtend 32 - 0x41#32).toNat := by
  have hall : ∀ k : Fin 256,
      let ch : BitVec 8 := BitVec.ofNat 8 k.val
      ch.zeroExtend 32 - 0x41#32 ≤ 0x39#32 →
      (ch.zeroExtend 32 - 0x41#32).signExtend 64 =
        BitVec.ofNat 64 (ch.zeroExtend 32 - 0x41#32).toNat := by
    decide +kernel
  have hch : BitVec.ofNat 8 ch.toNat = ch := by apply BitVec.eq_of_toNat_eq; simp
  simpa [hch] using hall ⟨ch.toNat, ch.isLt⟩ (by simpa [hch] using hle)

private theorem bv8_zext32_eq_ofNat' (x : BitVec 8) :
    x.zeroExtend 32 = BitVec.ofNat 32 x.toNat := by
  apply BitVec.eq_of_toNat_eq; simp

private theorem bv8_sub1_not_gt7' {x : BitVec 8} (h1 : 1#8 ≤ x) (h2 : x ≤ 8#8) :
    ¬(7#32 < x.zeroExtend 32 - 1#32) := by bv_omega

private theorem bv8_sub1_gt7' {x : BitVec 8} (h : 8#8 < x) :
    7#32 < x.zeroExtend 32 - 1#32 := by bv_omega

private theorem trunc32_zext64_eq' (x : BitVec 32) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 x) = x := by bv_solve

private theorem trunc32_zext64_or0_u8 (x : BitVec 8) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) ||| BitVec.zeroExtend 64 x))) =
    BitVec.ofNat 32 x.toNat := by
  apply BitVec.eq_of_toNat_eq; simp

/-! ## 1. `states` DFA Loop (`+03cc..+0410`) -/

/-- `states` DFA loop (`+03cc..+040c`): starting from `ps < 8`, `w0 = (fmt ++ [0])[idx]`,
    when `parseStateDfa ps (fmt.drop idx) = some (psOut, st, convChar, rest)`, arrives at
    `+0410` with `w11 = psOut`, `w1 = st`, `x19 = fmtPtr + endIdx`, and `fmt[endIdx - 1] = convChar`. -/
theorem parseStateDfa_loop_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    {fmtPtr : BitVec 64} {dqFmt : Dfrac} {fmt : List (BitVec 8)}
    (hctx : ctx ⊢ printfCoreAtomsCtx pl)
    (hfmtBound : fmt.length < 2 ^ 31) :
    ∀ (rem : List (BitVec 8)) (idx ps psOut : Nat) (st : BitVec 32)
      (convChar : BitVec 8) (rest : List (BitVec 8)) (rb : MachineRegs)
      (hidx : idx ≤ fmt.length),
      ps < 8 →
      fmt.drop idx = rem →
      parseStateDfa ps rem = some (psOut, st, convChar, rest) →
      rb.x19 = fmtPtr + BitVec.ofNat 64 idx →
      rb.x0.truncate 32 = ((fmt ++ [0#8])[idx]'(by simp; omega)).zeroExtend 32 →
      rb.x11.truncate 32 = BitVec.ofNat 32 ps →
      rb.x20 = statesTableAddr pl →
      (∀ rb' : MachineRegs,
        let consumed := rem.length - rest.length
        rb'.sp = rb.sp →
        rb'.x19 = fmtPtr + BitVec.ofNat 64 (idx + consumed) →
        rb'.x11.truncate 32 = BitVec.ofNat 32 psOut →
        rb'.x1.truncate 32 = st →
        rb'.x2.truncate 32 = rb.x2.truncate 32 →
        rb'.x12.truncate 32 = rb.x12.truncate 32 →
        rb'.x20 = statesTableAddr pl →
        rb'.x21 = rb.x21 → rb'.x22 = rb.x22 → rb'.x23 = rb.x23 →
        rb'.x24 = rb.x24 → rb'.x25 = rb.x25 → rb'.x26 = rb.x26 →
        rb'.x27 = rb.x27 → rb'.x28 = rb.x28 → rb'.x29 = rb.x29 →
        SimdCalleeSavedEq rb rb' →
        Reaches onExit (printfCoreAddr pl + 0x410#64)
          (ctx ∗ regsOwn rb' ∗ ptsTo fmtPtr dqFmt (fmt ++ [0#8]) ∗ R)
          post) →
      Reaches onExit (printfCoreAddr pl + 0x3cc#64)
        (ctx ∗ regsOwn rb ∗ ptsTo fmtPtr dqFmt (fmt ++ [0#8]) ∗ R)
        post := by
  have hcode : ctx ⊢ CodeAtomLoaded printf_coreAtom pl :=
    Entails.trans hctx (by unfold printfCoreAtomsCtx; sep_cancel)
  intro rem
  induction rem with
  | nil =>
    intro idx ps psOut st convChar rest rb _ _ _ hdfa
    simp [parseStateDfa] at hdfa
  | cons ch bs ih =>
    intro idx ps psOut st convChar rest rb hidx hps hdrop hdfa hx19 hw0 hw11 hx20 hcont
    have hlt : idx < fmt.length := by
      have := congrArg List.length hdrop; simp at this; omega
    have hch : (fmt ++ [0#8])[idx]'(by simp; omega) = ch := by
      rw [List.getElem_append_left hlt]
      have h1 := List.drop_eq_getElem_cons hlt
      rw [hdrop] at h1; exact (List.cons.inj h1).1.symm
    have hdrop' : fmt.drop (idx + 1) = bs := by
      have h1 := List.drop_eq_getElem_cons hlt
      rw [hdrop] at h1; exact (List.cons.inj h1).2.symm
    simp only [parseStateDfa] at hdfa
    split at hdfa
    · rename_i hcolLe
      have hcolLt : (ch.zeroExtend 32 - 0x41#32).toNat < 58 := by bv_omega
      have hcolNat : 0x41 + (ch.zeroExtend 32 - 0x41#32).toNat = ch.toNat := by bv_omega
      have hchOfNat : BitVec.ofNat 8 (0x41 + (ch.zeroExtend 32 - 0x41#32).toNat) = ch := by
        rw [hcolNat]; apply BitVec.eq_of_toNat_eq; simp
      have hstSlice := statesTable_byte_at pl ps (ch.zeroExtend 32 - 0x41#32).toNat hps hcolLt
      rw [hchOfNat] at hstSlice
      have hstPers : ctx ⊢ ptsTo (statesTableAddr pl + BitVec.ofNat 64 (58 * ps + (ch.zeroExtend 32 - 0x41#32).toNat))
          .discarded [muslStateTrans ps ch] :=
        Entails.trans hctx hstSlice
      generalize hstEq : muslStateTrans ps ch = stByte at hstPers hdfa
      have hpersBoth : ctx ⊢ ctx ∗ CodeAtomLoaded printf_coreAtom pl ∗
          ptsTo (statesTableAddr pl + BitVec.ofNat 64 (58 * ps + (ch.zeroExtend 32 - 0x41#32).toNat))
            .discarded [stByte] :=
        Entails.trans (pers_extract hcode)
          (Entails.trans (sepConj_mono (pers_extract hstPers) (Entails.refl _)) (by sep_perm))
      unfold printfCoreAddr
      refine reaches_pre (Entails.trans (sepConj_mono hpersBoth (Entails.refl _)) (by sep_perm)) ?_
      sym_steps to 0x3d4
      sym_branch hbrHi
      · exfalso
        have h65 : BitVec.truncate 32 65#64 = 0x41#32 := by decide
        have h57 : BitVec.truncate 32 57#64 = 0x39#32 := by decide
        rw [hw0, hch, h65, h57] at hbrHi
        have : ¬(0x39#32 < ch.zeroExtend 32 - 0x41#32) := by bv_omega
        simp [this] at hbrHi
      · -- Compute table address `+03d8..+03ec`, bind `rb0` and clear its definition!
        sym_steps to 0x3f0
        sym_bind_regs rb0
        have hstepAddr : rb0.x5 + (BitVec.truncate 32 rb0.x0).signExtend 64 =
            statesTableAddr pl + BitVec.ofNat 64 (58 * ps + (ch.zeroExtend 32 - 0x41#32).toNat) := by
          have hx5 : rb0.x5 = statesTableAddr pl + BitVec.ofNat 64 (58 * ps) := by
            simp only [rb0, hx20, states_x5_offset_eq' rb.x11 ps hps hw11]
          have h65 : BitVec.truncate 32 65#64 = 0x41#32 := by decide
          have hw0' : BitVec.truncate 32 rb0.x0 = ch.zeroExtend 32 - 0x41#32 := by
            dsimp only [rb0]; rw [trunc32_zext64_eq', hw0, hch, h65]
          rw [hx5, hw0', bv8_col_se64' hcolLe]; bv_omega
        have hsp0 : rb0.sp = rb.sp := rfl
        have hx19_0 : rb0.x19 = fmtPtr + BitVec.ofNat 64 (idx + 1) := by
          simp only [rb0, hx19]; bv_omega
        have hw2_0 : rb0.x2.truncate 32 = rb.x2.truncate 32 := rfl
        have hw11_0 : rb0.x11.truncate 32 = BitVec.ofNat 32 ps := hw11
        have hw12_0 : rb0.x12.truncate 32 = rb.x12.truncate 32 := rfl
        have hx20_0 : rb0.x20 = statesTableAddr pl := hx20
        have hx21_0 : rb0.x21 = rb.x21 := rfl
        have hx22_0 : rb0.x22 = rb.x22 := rfl
        have hx23_0 : rb0.x23 = rb.x23 := rfl
        have hx24_0 : rb0.x24 = rb.x24 := rfl
        have hx25_0 : rb0.x25 = rb.x25 := rfl
        have hx26_0 : rb0.x26 = rb.x26 := rfl
        have hx27_0 : rb0.x27 = rb.x27 := rfl
        have hx28_0 : rb0.x28 = rb.x28 := rfl
        have hx29_0 : rb0.x29 = rb.x29 := rfl
        have hsimd0 : SimdCalleeSavedEq rb rb0 := simdCalleeSavedEq_refl rb
        clear_value rb0
        rw [← hstepAddr]
        sym_steps to 0x3fc
        split at hdfa
        · -- Intermediate state `1 ≤ stByte ≤ 8`: fallthrough to `+0400`, read next byte, recurse!
          rename_i hmid
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hmid
          have hps' : stByte.toNat < 8 := by
            rw [← hstEq]; exact muslStateTrans_lt8_of_le8 ps ch hps (hstEq.symm ▸ hmid.1) (hstEq.symm ▸ hmid.2)
          sym_branch hbrDone
          · exfalso
            have h1 : BitVec.truncate 32 1#64 = 1#32 := by decide
            have h7 : BitVec.truncate 32 7#64 = 7#32 := by decide
            rw [h1, h7] at hbrDone
            have hnotGt := bv8_sub1_not_gt7' hmid.1 hmid.2
            simp [hnotGt] at hbrDone
          · have hi1 : idx + 1 < (fmt ++ [0#8]).length := by simp; omega
            rw [fmt_byte_eq hi1, ← hx19_0]
            sym_steps to 0x3cc
            sym_bind_regs rb1
            rw [hx19_0]
            have hw11_1 : rb1.x11.truncate 32 = BitVec.ofNat 32 stByte.toNat := by
              dsimp only [rb1]; exact trunc32_zext64_or0_u8 stByte
            have hsp1 : rb1.sp = rb.sp := hsp0
            have hx20_1 : rb1.x20 = statesTableAddr pl := hx20_0
            refine reaches_pre ?_
              (ih (idx + 1) stByte.toNat psOut st convChar rest rb1
                (by omega) hps' hdrop' hdfa hx19_0 (by simp [rb1]) hw11_1 hx20_1 ?_)
            · rw [fmt_byte_eq hi1]; sep_cancel
            intro rb2; dsimp only; intro hsp2 hx19_2 hw11_2 hw1_2 hw2_2 hw12_2 hx20_2 hx21_2 hx22_2 hx23_2 hx24_2
              hx25_2 hx26_2 hx27_2 hx28_2 hx29_2 hsimd2
            have hrestLe : rest.length ≤ bs.length := Nat.le_of_lt (parseStateDfa_length_le hdfa)
            have hcons : idx + 1 + (bs.length - rest.length) = idx + ((ch :: bs).length - rest.length) := by
              simp; omega
            exact hcont rb2 (hsp2.trans hsp1) (by simpa [hcons] using hx19_2) hw11_2 hw1_2
              (hw2_2.trans hw2_0) (hw12_2.trans hw12_0) hx20_2
              (hx21_2.trans hx21_0) (hx22_2.trans hx22_0) (hx23_2.trans hx23_0)
              (hx24_2.trans hx24_0) (hx25_2.trans hx25_0) (hx26_2.trans hx26_0)
              (hx27_2.trans hx27_0) (hx28_2.trans hx28_0) (hx29_2.trans hx29_0)
              (simdCalleeSavedEq_trans hsimd0 hsimd2)
        · -- Final state (`st ≥ 9`): `b.hi 0x40c` taken, `cbz w1` not taken -> arrives at `+0410`!
          rename_i hnotMid
          split at hdfa
          · cases hdfa
          · rename_i hne0
            cases hdfa
            have hne0' : stByte ≠ 0#8 := by intro hz; simp [hz] at hne0
            have hgt8 : 8#8 < stByte := by
              simp only [Bool.and_eq_true, decide_eq_true_eq, not_and] at hnotMid
              have hge1 : 1#8 ≤ stByte := by bv_omega
              have hnotLe8 := hnotMid hge1
              bv_omega
            sym_branch hbrDone
            · sym_branch hbrZero
              · exfalso
                have := congrArg (BitVec.truncate 8) (beq_iff_eq.mp hbrZero)
                exact hne0' (by simpa using this)
              · sym_bind_regs rb1
                have hcons : idx + ((ch :: bs).length - bs.length) = idx + 1 := by simp
                exact reaches_pre (by sep_cancel)
                  (hcont rb1 hsp0 (by simpa [hcons] using hx19_0) hw11_0
                    (by simp [rb1]) hw2_0 hw12_0 hx20_0 hx21_0 hx22_0 hx23_0 hx24_0
                    hx25_0 hx26_0 hx27_0 hx28_0 hx29_0 hsimd0)
            · exfalso
              have h1 : BitVec.truncate 32 1#64 = 1#32 := by decide
              have h7 : BitVec.truncate 32 7#64 = 7#32 := by decide
              rw [h1, h7] at hbrDone
              have hgt7 := bv8_sub1_gt7' hgt8
              simp [hgt7] at hbrDone
    · cases hdfa

/-! ## 2. Inlined `getint` Loops (Width `+0234..+027c`, Precision `+038c..+03bc`) -/

theorem parseIntDigits_length_le (acc : BitVec 32) (rem : List (BitVec 8)) :
    (parseIntDigits acc rem).2.length ≤ rem.length := by
  induction rem generalizing acc with
  | nil => simp [parseIntDigits]
  | cons b bs ih =>
    simp only [parseIntDigits]; split
    · have := ih (if 0x0ccccccc#32 < acc then 0xffffffff#32
                  else if b.zeroExtend 32 - 0x30#32 ≤ 0x7fffffff#32 - 10#32 * acc
                       then 10#32 * acc + (b.zeroExtend 32 - 0x30#32) else 0xffffffff#32)
      simp at this ⊢; omega
    · simp

private theorem getint_madd_eq (acc : BitVec 32) :
    (0x7fffffff#32 : BitVec 32) + acc * 0xfffffff6#32 = 0x7fffffff#32 - 10#32 * acc := by bv_solve

private theorem getint_mul10_add_eq (acc d : BitVec 32) :
    d + ((acc + (acc <<< 2)) <<< 1) = 10#32 * acc + d := by bv_solve

private theorem bv32_toInt_of_lt (x : BitVec 32) (hx : x.toNat < 2 ^ 31) :
    x.toInt = (x.toNat : Int) := by
  rw [BitVec.toInt_eq_toNat_cond]
  have h2 : 2 * x.toNat < 2 ^ 32 := by omega
  simp [h2]

private theorem bv32_toNat_ofNat_lt (n : Nat) (hn : n < 2 ^ 32) :
    (BitVec.ofNat 32 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

private theorem bv32_sle_eq_decide_le {a b : BitVec 32} (ha : a.toNat < 2 ^ 31) (hb : b.toNat < 2 ^ 31) :
    BitVec.sle a b = decide (a ≤ b) := by
  rw [BitVec.sle_eq_decide, bv32_toInt_of_lt a ha, bv32_toInt_of_lt b hb]
  by_cases h : a ≤ b
  · have h' : a.toNat ≤ b.toNat := BitVec.le_def.mp h
    rw [decide_eq_true h, decide_eq_true (by omega)]
  · have h' : ¬(a.toNat ≤ b.toNat) := fun hl => h (BitVec.le_def.mpr hl)
    rw [decide_eq_false h, decide_eq_false (by omega)]

private theorem getint_sle_iff_le {acc d : BitVec 32} (hacc : ¬(0x0ccccccc#32 < acc)) (hd : d ≤ 9#32) :
    BitVec.sle d (0x7fffffff#32 - 10#32 * acc) = decide (d ≤ 0x7fffffff#32 - 10#32 * acc) := by
  have h1 : d.toNat ≤ 9 := by
    have := BitVec.le_def.mp hd
    rwa [bv32_toNat_ofNat_lt 9 (by omega)] at this
  have h2 : acc.toNat ≤ 0x0ccccccc := by
    have hlt : ¬(0x0ccccccc < acc.toNat) := by
      intro h; apply hacc; rw [BitVec.lt_def, bv32_toNat_ofNat_lt 0x0ccccccc (by omega)]; exact h
    omega
  have hmul : (10#32 * acc).toNat = 10 * acc.toNat := by
    rw [BitVec.toNat_mul, bv32_toNat_ofNat_lt 10 (by omega), Nat.mod_eq_of_lt (by omega)]
  have hleMul : 10#32 * acc ≤ 0x7fffffff#32 := by
    rw [BitVec.le_def, hmul, bv32_toNat_ofNat_lt 0x7fffffff (by omega)]; omega
  have h3 : (0x7fffffff#32 - 10#32 * acc).toNat = 0x7fffffff - 10 * acc.toNat := by
    rw [BitVec.toNat_sub_of_le hleMul, hmul, bv32_toNat_ofNat_lt 0x7fffffff (by omega)]
  exact bv32_sle_eq_decide_le (by omega) (by omega)

private theorem getint_step_eq (acc d : BitVec 32) (hacc : ¬(0x0ccccccc#32 < acc)) (hd : d ≤ 9#32) :
    BitVec.truncate 32
      (if BitVec.sle d ((0x7fffffff#32 : BitVec 32) + acc * 0xfffffff6#32) = true
       then BitVec.zeroExtend 64 (d + ((acc + (acc <<< 2)) <<< 1))
       else BitVec.zeroExtend 64 (0xffffffff#32 : BitVec 32)) =
    if d ≤ 0x7fffffff#32 - 10#32 * acc then 10#32 * acc + d else 0xffffffff#32 := by
  rw [getint_madd_eq, getint_mul10_add_eq, getint_sle_iff_le hacc hd]
  by_cases h : d ≤ 0x7fffffff#32 - 10#32 * acc
  · simp only [↓reduceIte, h]; exact trunc32_zext64_eq' _
  · simp only [↓reduceIte, h]; exact trunc32_zext64_eq' _

/-- Inlined width `getint` loop (`+0234..+025c` → `+027c`): matches `parseIntDigits` bit-for-bit
    (including overflow saturation to `0xffffffff#32`). -/
theorem parseIntDigits_width_loop_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    {fmtPtr : BitVec 64} {dqFmt : Dfrac} {fmt : List (BitVec 8)}
    (hctx : ctx ⊢ printfCoreAtomsCtx pl)
    (hfmtBound : fmt.length < 2 ^ 31) :
    ∀ (rem : List (BitVec 8)) (idx : Nat) (acc : BitVec 32) (rb : MachineRegs)
      (hidx : idx ≤ fmt.length)
      (hdrop : fmt.drop idx = rem),
      rb.x19 = fmtPtr + BitVec.ofNat 64 idx →
      rb.x0.truncate 32 = ((fmt ++ [0#8])[idx]'(by simp; omega)).zeroExtend 32 →
      rb.x4.truncate 32 = 0x0ccccccc#32 →
      rb.x5.truncate 32 = 0xfffffff6#32 →
      rb.x11.truncate 32 = 0x7fffffff#32 →
      rb.x12.truncate 32 = 0xffffffff#32 →
      rb.x26.truncate 32 = acc →
      (∀ rb' : MachineRegs,
        let res := parseIntDigits acc rem
        let consumed := rem.length - res.2.length
        rb'.sp = rb.sp →
        rb'.x19 = fmtPtr + BitVec.ofNat 64 (idx + consumed) →
        rb'.x0.truncate 32 = ((fmt ++ [0#8])[idx + consumed]'(by
          have hremLen : rem.length = fmt.length - idx := by rw [← hdrop, List.length_drop]
          have _hle := parseIntDigits_length_le acc rem
          simp; omega)).zeroExtend 32 →
        rb'.x2.truncate 32 = rb.x2.truncate 32 →
        rb'.x20 = rb.x20 → rb'.x21 = rb.x21 → rb'.x22 = rb.x22 →
        rb'.x23 = rb.x23 → rb'.x24 = rb.x24 → rb'.x25 = rb.x25 →
        rb'.x26.truncate 32 = res.1 →
        rb'.x28 = rb.x28 → rb'.x29 = rb.x29 →
        SimdCalleeSavedEq rb rb' →
        Reaches onExit (printfCoreAddr pl + 0x27c#64)
          (ctx ∗ regsOwn rb' ∗ ptsTo fmtPtr dqFmt (fmt ++ [0#8]) ∗ R)
          post) →
      Reaches onExit (printfCoreAddr pl + 0x234#64)
        (ctx ∗ regsOwn rb ∗ ptsTo fmtPtr dqFmt (fmt ++ [0#8]) ∗ R)
        post := by
  have hcode : ctx ⊢ CodeAtomLoaded printf_coreAtom pl :=
    Entails.trans hctx (by unfold printfCoreAtomsCtx; sep_cancel)
  intro rem
  induction rem with
  | nil =>
    intro idx acc rb hidx hdrop hx19 hw0 hw4 hw5 hw11 hw12 hw26 hcont
    have heq : idx = fmt.length := by
      have := congrArg List.length hdrop; simp at this; omega
    have hch : (fmt ++ [0#8])[idx]'(by simp; omega) = 0#8 := by subst heq; simp
    unfold printfCoreAddr
    refine reaches_pre (Entails.trans (sepConj_mono (pers_extract hcode) (Entails.refl _)) (by sep_perm)) ?_
    sym_steps to 0x23c
    sym_branch hbrHi
    · sym_bind_regs rb1
      exact reaches_pre (by sep_cancel)
        (hcont rb1 rfl (by simpa [parseIntDigits] using hx19) (by simpa [parseIntDigits] using hw0)
          rfl rfl rfl rfl rfl rfl rfl (by simpa [parseIntDigits] using hw26) rfl rfl (simdCalleeSavedEq_refl rb))
    · exfalso; rw [hw0, hch] at hbrHi; simp at hbrHi
  | cons b bs ih =>
    intro idx acc rb hidx hdrop hx19 hw0 hw4 hw5 hw11 hw12 hw26 hcont
    have hlt : idx < fmt.length := by
      have := congrArg List.length hdrop; simp at this; omega
    have hch : (fmt ++ [0#8])[idx]'(by simp; omega) = b := by
      rw [List.getElem_append_left hlt]
      have h1 := List.drop_eq_getElem_cons hlt
      rw [hdrop] at h1; exact (List.cons.inj h1).1.symm
    have hdrop' : fmt.drop (idx + 1) = bs := by
      have h1 := List.drop_eq_getElem_cons hlt
      rw [hdrop] at h1; exact (List.cons.inj h1).2.symm
    have h48 : BitVec.truncate 32 48#64 = 0x30#32 := by decide
    have h9 : BitVec.truncate 32 9#64 = 9#32 := by decide
    unfold printfCoreAddr
    refine reaches_pre (Entails.trans (sepConj_mono (pers_extract hcode) (Entails.refl _)) (by sep_perm)) ?_
    sym_steps to 0x23c
    by_cases hdig : b.zeroExtend 32 - 0x30#32 ≤ 9#32
    · sym_branch hbrHi
      · exfalso
        rw [hw0, hch, h48, h9] at hbrHi
        have : ¬(9#32 < b.zeroExtend 32 - 0x30#32) := by bv_omega
        simp [this] at hbrHi
      · sym_steps to 0x244
        have hi1 : idx + 1 < (fmt ++ [0#8]).length := by simp; omega
        have haddr : rb.x19 + 1#64 = fmtPtr + BitVec.ofNat 64 (idx + 1) := by rw [hx19]; bv_omega
        sym_branch hbrOv1
        · -- Overflow branch (`0x0ccccccc < acc`): `+022c..+0230` sets `w26 = -1`, reads next byte!
          have hov : 0x0ccccccc#32 < acc := by
            rw [hw26, hw4] at hbrOv1; simpa using hbrOv1
          rw [fmt_byte_eq hi1, ← haddr]
          sym_steps to 0x234
          sym_bind_regs rb1
          rw [haddr]
          have hw26_1 : rb1.x26.truncate 32 = 0xffffffff#32 := by simp [rb1]
          refine reaches_pre ?_
            (ih (idx + 1) 0xffffffff#32 rb1 (by omega) hdrop' (by simp [rb1, haddr]) (by simp [rb1])
              hw4 hw5 hw11 hw12 hw26_1 ?_)
          · rw [fmt_byte_eq hi1]; sep_cancel
          intro rb2; dsimp only; intro hsp2 hx19_2 hw0_2 hw2_2 hx20_2 hx21_2 hx22_2 hx23_2 hx24_2 hx25_2
            hw26_2 hx28_2 hx29_2 hsimd2
          have hparse : parseIntDigits acc (b :: bs) = parseIntDigits 0xffffffff#32 bs := by
            simp [parseIntDigits, hdig, hov]
          have hle2 := parseIntDigits_length_le 0xffffffff#32 bs
          have hcons : idx + 1 + (bs.length - (parseIntDigits 0xffffffff#32 bs).2.length) =
              idx + ((b :: bs).length - (parseIntDigits acc (b :: bs)).2.length) := by
            rw [hparse, List.length_cons]; omega
          exact hcont rb2 hsp2 (by simpa [hcons] using hx19_2) (by simpa [hcons] using hw0_2)
            hw2_2 hx20_2 hx21_2 hx22_2 hx23_2 hx24_2 hx25_2 (by simpa [hparse] using hw26_2)
            hx28_2 hx29_2 hsimd2
        · -- Non-overflow1 branch (`¬(0x0ccccccc < acc)`): `+0248..+025c`, `+0230`
          have hnotOv : ¬(0x0ccccccc#32 < acc) := by
            rw [hw26, hw4] at hbrOv1; simpa using hbrOv1
          let acc' := if b.zeroExtend 32 - 0x30#32 ≤ 0x7fffffff#32 - 10#32 * acc
                      then 10#32 * acc + (b.zeroExtend 32 - 0x30#32) else 0xffffffff#32
          rw [fmt_byte_eq hi1, ← haddr]
          sym_steps to 0x234
          sym_bind_regs rb1
          rw [haddr]
          have hw26_1 : rb1.x26.truncate 32 = acc' := by
            dsimp only [rb1, acc']
            rw [trunc32_zext64_eq', hw0, hch, h48, hw26, hw5, hw11, hw12]
            exact getint_step_eq acc (b.zeroExtend 32 - 0x30#32) hnotOv hdig
          refine reaches_pre ?_
            (ih (idx + 1) acc' rb1 (by omega) hdrop' (by simp [rb1, haddr]) (by simp [rb1])
              hw4 hw5 hw11 hw12 hw26_1 ?_)
          · rw [fmt_byte_eq hi1]; sep_cancel
          intro rb2; dsimp only; intro hsp2 hx19_2 hw0_2 hw2_2 hx20_2 hx21_2 hx22_2 hx23_2 hx24_2 hx25_2
            hw26_2 hx28_2 hx29_2 hsimd2
          have hparse : parseIntDigits acc (b :: bs) = parseIntDigits acc' bs := by
            simp [parseIntDigits, hdig, hnotOv, acc']
          have hle2 := parseIntDigits_length_le acc' bs
          have hcons : idx + 1 + (bs.length - (parseIntDigits acc' bs).2.length) =
              idx + ((b :: bs).length - (parseIntDigits acc (b :: bs)).2.length) := by
            rw [hparse, List.length_cons]; omega
          exact hcont rb2 hsp2 (by simpa [hcons] using hx19_2) (by simpa [hcons] using hw0_2)
            hw2_2 hx20_2 hx21_2 hx22_2 hx23_2 hx24_2 hx25_2 (by simpa [hparse] using hw26_2)
            hx28_2 hx29_2 hsimd2
    · -- `b` is NOT a digit -> `b.hi 0x27c` taken!
      have hparse : parseIntDigits acc (b :: bs) = (acc, b :: bs) := by
        simp [parseIntDigits, hdig]
      sym_branch hbrHi
      · sym_bind_regs rb1
        exact reaches_pre (by sep_cancel)
          (hcont rb1 rfl (by simpa [hparse] using hx19) (by simpa [hparse] using hw0)
            rfl rfl rfl rfl rfl rfl rfl (by simpa [hparse] using hw26) rfl rfl (simdCalleeSavedEq_refl rb))
      · exfalso
        rw [hw0, hch, h48, h9] at hbrHi
        have : 9#32 < b.zeroExtend 32 - 0x30#32 := by bv_omega
        simp [this] at hbrHi

/-- Inlined precision `getint` loop (`+038c..+03b8` → `+03c8`): matches `parseIntDigits` bit-for-bit
    on `w27` and sets `w12 = 1` (`xp = true`) on exit. -/
theorem parseIntDigits_prec_loop_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    {fmtPtr : BitVec 64} {dqFmt : Dfrac} {fmt : List (BitVec 8)}
    (hctx : ctx ⊢ printfCoreAtomsCtx pl)
    (hfmtBound : fmt.length < 2 ^ 31) :
    ∀ (rem : List (BitVec 8)) (idx : Nat) (acc : BitVec 32) (rb : MachineRegs)
      (hidx : idx ≤ fmt.length)
      (hdrop : fmt.drop idx = rem),
      rb.x19 = fmtPtr + BitVec.ofNat 64 idx →
      rb.x0.truncate 32 = ((fmt ++ [0#8])[idx]'(by simp; omega)).zeroExtend 32 →
      rb.x4.truncate 32 = 0x0ccccccc#32 →
      rb.x5.truncate 32 = 0xfffffff6#32 →
      rb.x11.truncate 32 = 0x7fffffff#32 →
      rb.x12.truncate 32 = 0xffffffff#32 →
      rb.x27.truncate 32 = acc →
      (∀ rb' : MachineRegs,
        let res := parseIntDigits acc rem
        let consumed := rem.length - res.2.length
        rb'.sp = rb.sp →
        rb'.x19 = fmtPtr + BitVec.ofNat 64 (idx + consumed) →
        rb'.x0.truncate 32 = ((fmt ++ [0#8])[idx + consumed]'(by
          have hremLen : rem.length = fmt.length - idx := by rw [← hdrop, List.length_drop]
          have _hle := parseIntDigits_length_le acc rem
          simp; omega)).zeroExtend 32 →
        rb'.x2.truncate 32 = rb.x2.truncate 32 →
        rb'.x12.truncate 32 = 1#32 →
        rb'.x20 = rb.x20 → rb'.x21 = rb.x21 → rb'.x22 = rb.x22 →
        rb'.x23 = rb.x23 → rb'.x24 = rb.x24 → rb'.x25 = rb.x25 →
        rb'.x26 = rb.x26 →
        rb'.x27.truncate 32 = res.1 →
        rb'.x28 = rb.x28 → rb'.x29 = rb.x29 →
        SimdCalleeSavedEq rb rb' →
        Reaches onExit (printfCoreAddr pl + 0x3c8#64)
          (ctx ∗ regsOwn rb' ∗ ptsTo fmtPtr dqFmt (fmt ++ [0#8]) ∗ R)
          post) →
      Reaches onExit (printfCoreAddr pl + 0x38c#64)
        (ctx ∗ regsOwn rb ∗ ptsTo fmtPtr dqFmt (fmt ++ [0#8]) ∗ R)
        post := by
  have hcode : ctx ⊢ CodeAtomLoaded printf_coreAtom pl :=
    Entails.trans hctx (by unfold printfCoreAtomsCtx; sep_cancel)
  intro rem
  induction rem with
  | nil =>
    intro idx acc rb hidx hdrop hx19 hw0 hw4 hw5 hw11 hw12 hw27 hcont
    have heq : idx = fmt.length := by
      have := congrArg List.length hdrop; simp at this; omega
    have hch : (fmt ++ [0#8])[idx]'(by simp; omega) = 0#8 := by subst heq; simp
    unfold printfCoreAddr
    refine reaches_pre (Entails.trans (sepConj_mono (pers_extract hcode) (Entails.refl _)) (by sep_perm)) ?_
    sym_steps to 0x394
    sym_branch hbrHi
    · sym_steps to 0x3c8
      sym_bind_regs rb1
      exact reaches_pre (by sep_cancel)
        (hcont rb1 rfl (by simpa [parseIntDigits] using hx19) (by simpa [parseIntDigits] using hw0)
          rfl (by simp [rb1]) rfl rfl rfl rfl rfl rfl rfl (by simpa [parseIntDigits] using hw27)
          rfl rfl (simdCalleeSavedEq_refl rb))
    · exfalso; rw [hw0, hch] at hbrHi; simp at hbrHi
  | cons b bs ih =>
    intro idx acc rb hidx hdrop hx19 hw0 hw4 hw5 hw11 hw12 hw27 hcont
    have hlt : idx < fmt.length := by
      have := congrArg List.length hdrop; simp at this; omega
    have hch : (fmt ++ [0#8])[idx]'(by simp; omega) = b := by
      rw [List.getElem_append_left hlt]
      have h1 := List.drop_eq_getElem_cons hlt
      rw [hdrop] at h1; exact (List.cons.inj h1).1.symm
    have hdrop' : fmt.drop (idx + 1) = bs := by
      have h1 := List.drop_eq_getElem_cons hlt
      rw [hdrop] at h1; exact (List.cons.inj h1).2.symm
    have h48 : BitVec.truncate 32 48#64 = 0x30#32 := by decide
    have h9 : BitVec.truncate 32 9#64 = 9#32 := by decide
    unfold printfCoreAddr
    refine reaches_pre (Entails.trans (sepConj_mono (pers_extract hcode) (Entails.refl _)) (by sep_perm)) ?_
    sym_steps to 0x394
    by_cases hdig : b.zeroExtend 32 - 0x30#32 ≤ 9#32
    · sym_branch hbrHi
      · exfalso
        rw [hw0, hch, h48, h9] at hbrHi
        have : ¬(9#32 < b.zeroExtend 32 - 0x30#32) := by bv_omega
        simp [this] at hbrHi
      · sym_steps to 0x39c
        have hi1 : idx + 1 < (fmt ++ [0#8]).length := by simp; omega
        have haddr : rb.x19 + 1#64 = fmtPtr + BitVec.ofNat 64 (idx + 1) := by rw [hx19]; bv_omega
        sym_branch hbrOv1
        · have hov : 0x0ccccccc#32 < acc := by
            rw [hw27, hw4] at hbrOv1; simpa using hbrOv1
          rw [fmt_byte_eq hi1, ← haddr]
          sym_steps to 0x38c
          sym_bind_regs rb1
          rw [haddr]
          have hw27_1 : rb1.x27.truncate 32 = 0xffffffff#32 := by simp [rb1]
          refine reaches_pre ?_
            (ih (idx + 1) 0xffffffff#32 rb1 (by omega) hdrop' (by simp [rb1, haddr]) (by simp [rb1])
              hw4 hw5 hw11 hw12 hw27_1 ?_)
          · rw [fmt_byte_eq hi1]; sep_cancel
          intro rb2; dsimp only; intro hsp2 hx19_2 hw0_2 hw2_2 hw12_2 hx20_2 hx21_2 hx22_2 hx23_2 hx24_2 hx25_2
            hx26_2 hw27_2 hx28_2 hx29_2 hsimd2
          have hparse : parseIntDigits acc (b :: bs) = parseIntDigits 0xffffffff#32 bs := by
            simp [parseIntDigits, hdig, hov]
          have hle2 := parseIntDigits_length_le 0xffffffff#32 bs
          have hcons : idx + 1 + (bs.length - (parseIntDigits 0xffffffff#32 bs).2.length) =
              idx + ((b :: bs).length - (parseIntDigits acc (b :: bs)).2.length) := by
            rw [hparse, List.length_cons]; omega
          exact hcont rb2 hsp2 (by simpa [hcons] using hx19_2) (by simpa [hcons] using hw0_2)
            hw2_2 hw12_2 hx20_2 hx21_2 hx22_2 hx23_2 hx24_2 hx25_2 hx26_2
            (by simpa [hparse] using hw27_2) hx28_2 hx29_2 hsimd2
        · have hnotOv : ¬(0x0ccccccc#32 < acc) := by
            rw [hw27, hw4] at hbrOv1; simpa using hbrOv1
          let acc' := if b.zeroExtend 32 - 0x30#32 ≤ 0x7fffffff#32 - 10#32 * acc
                      then 10#32 * acc + (b.zeroExtend 32 - 0x30#32) else 0xffffffff#32
          rw [fmt_byte_eq hi1, ← haddr]
          sym_steps to 0x38c
          sym_bind_regs rb1
          rw [haddr]
          have hw27_1 : rb1.x27.truncate 32 = acc' := by
            dsimp only [rb1, acc']
            rw [trunc32_zext64_eq', hw0, hch, h48, hw27, hw5, hw11, hw12]
            exact getint_step_eq acc (b.zeroExtend 32 - 0x30#32) hnotOv hdig
          refine reaches_pre ?_
            (ih (idx + 1) acc' rb1 (by omega) hdrop' (by simp [rb1, haddr]) (by simp [rb1])
              hw4 hw5 hw11 hw12 hw27_1 ?_)
          · rw [fmt_byte_eq hi1]; sep_cancel
          intro rb2; dsimp only; intro hsp2 hx19_2 hw0_2 hw2_2 hw12_2 hx20_2 hx21_2 hx22_2 hx23_2 hx24_2 hx25_2
            hx26_2 hw27_2 hx28_2 hx29_2 hsimd2
          have hparse : parseIntDigits acc (b :: bs) = parseIntDigits acc' bs := by
            simp [parseIntDigits, hdig, hnotOv, acc']
          have hle2 := parseIntDigits_length_le acc' bs
          have hcons : idx + 1 + (bs.length - (parseIntDigits acc' bs).2.length) =
              idx + ((b :: bs).length - (parseIntDigits acc (b :: bs)).2.length) := by
            rw [hparse, List.length_cons]; omega
          exact hcont rb2 hsp2 (by simpa [hcons] using hx19_2) (by simpa [hcons] using hw0_2)
            hw2_2 hw12_2 hx20_2 hx21_2 hx22_2 hx23_2 hx24_2 hx25_2 hx26_2
            (by simpa [hparse] using hw27_2) hx28_2 hx29_2 hsimd2
    · have hparse : parseIntDigits acc (b :: bs) = (acc, b :: bs) := by
        simp [parseIntDigits, hdig]
      sym_branch hbrHi
      · sym_steps to 0x3c8
        sym_bind_regs rb1
        exact reaches_pre (by sep_cancel)
          (hcont rb1 rfl (by simpa [hparse] using hx19) (by simpa [hparse] using hw0)
            rfl (by simp [rb1]) rfl rfl rfl rfl rfl rfl rfl (by simpa [hparse] using hw27)
            rfl rfl (simdCalleeSavedEq_refl rb))
      · exfalso
        rw [hw0, hch, h48, h9] at hbrHi
        have : 9#32 < b.zeroExtend 32 - 0x30#32 := by bv_omega
        simp [this] at hbrHi

end VerifiedLibraries.MuslRust.PrintfEngine
