/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.MuslRust.Proofs.PrintfEngine.Pure
public import VerifiedLibraries.MuslRust.Proofs.PrintfEngine.Atoms

/-!
# Shared Output & Padding Epilogue for `printf_core` (`PrintfEngine.OutputTail`)

- **Layer / Role**: Untrusted machine-code proof (`Role::Proof`, zero TCB cost).
- **Purpose**: Proves the 6-phase output/padding tail of `printf_core` (`+0728..+07d8`,
  `+09c8..+0a64`) and the shared integer precision/zero-handling tail (`+06c4..+0728`,
  `+0af8..+0b08`), producing `formatPaddedOutput` / `formatIntCommon` into `PrintfOutSink`
  and returning cleanly to the outer loop continuation `+009c`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.MuslRust.PrintfEngine

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VerifiedLibraries.MuslRust

/-! ## 1. Scratch Spill-Slot & BitVec Helpers -/

private theorem split_uninit_8_4 (base : BitVec 64) :
    ptsToUninit base 8 = (ptsToUninit base 4 ∗ ptsToUninit (base + 4#64) 4) :=
  (ptsToUninit_merge_eq (m := 4) (n := 4) (tot := 8) rfl rfl (by omega)).symm

private theorem split_uninit_28_4_8_16 (base : BitVec 64) :
    ptsToUninit base 0x1c =
      (ptsToUninit base 4 ∗ ptsToUninit (base + 4#64) 8 ∗ ptsToUninit (base + 12#64) 16) := by
  rw [← sepConj_assoc]
  rw [ptsToUninit_merge_eq (m := 4) (n := 8) (tot := 12) (by bv_omega) rfl (by omega)]
  rw [ptsToUninit_merge_eq (m := 12) (n := 16) (tot := 28) (by bv_omega) rfl (by omega)]

private theorem reclaim_u32_to_u8_slot (base : BitVec 64) (v : BitVec 32) :
    ptsTo base .full (AsmCore.leBytes32 v) ∗ ptsToUninit (base + 4#64) 4 ⊢
      |==> ptsToUninit base 8 := by
  have h1 := ptsTo_reclaim_len (a := base) (bs := AsmCore.leBytes32 v) (len := 4) (by simp)
  have h2 : ptsToUninit (base + 4#64) 4 ⊢ |==> ptsToUninit (base + 4#64) 4 := bupd_intro _
  refine Entails.trans (sepConj_mono h1 h2) (Entails.trans (bupd_sepConj _ _) (bupd_mono ?_))
  rw [ptsToUninit_merge_eq (m := 4) (n := 4) (tot := 8) rfl rfl (by omega)]
  exact Entails.refl _

private theorem reclaim_u64_slot (base : BitVec 64) (v : BitVec 64) :
    ptsTo base .full (AsmCore.leBytes64 v) ⊢ |==> ptsToUninit base 8 :=
  ptsTo_reclaim_len (a := base) (bs := AsmCore.leBytes64 v) (len := 8) (by simp)

private theorem reclaim_94_spill (base : BitVec 64) (v5 : BitVec 32) (v4 : BitVec 64) :
    ptsTo base .full (AsmCore.leBytes32 v5) ∗
    ptsTo (base + 4#64) .full (AsmCore.leBytes64 v4) ∗
    ptsToUninit (base + 12#64) 16 ⊢ |==> ptsToUninit base 0x1c := by
  have h1 := ptsTo_reclaim_len (a := base) (bs := AsmCore.leBytes32 v5) (len := 4) (by simp)
  have h2 := ptsTo_reclaim_len (a := base + 4#64) (bs := AsmCore.leBytes64 v4) (len := 8) (by simp)
  have h3 : ptsToUninit (base + 12#64) 16 ⊢ |==> ptsToUninit (base + 12#64) 16 := bupd_intro _
  have h23 := Entails.trans (sepConj_mono h2 h3) (bupd_sepConj _ _)
  refine Entails.trans (sepConj_mono h1 h23) (Entails.trans (bupd_sepConj _ _) (bupd_mono ?_))
  rw [← sepConj_assoc]
  rw [ptsToUninit_merge_eq (m := 4) (n := 8) (tot := 12) (by bv_omega) rfl (by omega)]
  rw [ptsToUninit_merge_eq (m := 12) (n := 16) (tot := 28) (by bv_omega) rfl (by omega)]
  exact Entails.refl _

private theorem reclaim_scratch_70_u32 (sp : BitVec 64) (v : BitVec 32) :
    ptsTo (sp + 0x70#64) .full (AsmCore.leBytes32 v) ∗
    ptsToUninit (sp + 0x70#64 + 4#64) 4 ∗
    ptsToUninit (sp + 0x88#64) 8 ∗
    ptsToUninit (sp + 0x94#64) 0x1c ⊢ |==> printfCoreScratch sp := by
  unfold printfCoreScratch
  have h1 := reclaim_u32_to_u8_slot (sp + 0x70#64) v
  have h2 : ptsToUninit (sp + 0x88#64) 8 ∗ ptsToUninit (sp + 0x94#64) 0x1c ⊢
      |==> (ptsToUninit (sp + 0x88#64) 8 ∗ ptsToUninit (sp + 0x94#64) 0x1c) := bupd_intro _
  exact Entails.trans (by sep_perm) (Entails.trans (sepConj_mono h1 h2)
    (Entails.trans (bupd_sepConj _ _) (bupd_mono (by sep_perm))))

private theorem reclaim_scratch_70_u64_88_u32 (sp : BitVec 64) (v1 : BitVec 64) (v2 : BitVec 32) :
    ptsTo (sp + 0x70#64) .full (AsmCore.leBytes64 v1) ∗
    ptsTo (sp + 0x88#64) .full (AsmCore.leBytes32 v2) ∗
    ptsToUninit (sp + 0x88#64 + 4#64) 4 ∗
    ptsToUninit (sp + 0x94#64) 0x1c ⊢ |==> printfCoreScratch sp := by
  unfold printfCoreScratch
  have h1 := reclaim_u64_slot (sp + 0x70#64) v1
  have h2 := reclaim_u32_to_u8_slot (sp + 0x88#64) v2
  have h3 : ptsToUninit (sp + 0x94#64) 0x1c ⊢ |==> ptsToUninit (sp + 0x94#64) 0x1c := bupd_intro _
  have h23 := Entails.trans (sepConj_mono h2 h3) (bupd_sepConj _ _)
  exact Entails.trans (by sep_perm) (Entails.trans (sepConj_mono h1 h23)
    (Entails.trans (bupd_sepConj _ _) (bupd_mono (by sep_perm))))

private theorem reclaim_scratch_70_u32_88_u64 (sp : BitVec 64) (v1 : BitVec 32) (v2 : BitVec 64) :
    ptsTo (sp + 0x70#64) .full (AsmCore.leBytes32 v1) ∗
    ptsToUninit (sp + 0x70#64 + 4#64) 4 ∗
    ptsTo (sp + 0x88#64) .full (AsmCore.leBytes64 v2) ∗
    ptsToUninit (sp + 0x94#64) 0x1c ⊢ |==> printfCoreScratch sp := by
  unfold printfCoreScratch
  have h1 := reclaim_u32_to_u8_slot (sp + 0x70#64) v1
  have h2 := reclaim_u64_slot (sp + 0x88#64) v2
  have h3 : ptsToUninit (sp + 0x94#64) 0x1c ⊢ |==> ptsToUninit (sp + 0x94#64) 0x1c := bupd_intro _
  have h23 := Entails.trans (sepConj_mono h2 h3) (bupd_sepConj _ _)
  exact Entails.trans (by sep_perm) (Entails.trans (sepConj_mono h1 h23)
    (Entails.trans (bupd_sepConj _ _) (bupd_mono (by sep_perm))))

private theorem reclaim_scratch_phase1 (sp : BitVec 64)
    (v1 : BitVec 32) (v2 : BitVec 64) (v3 : BitVec 32) (v4 : BitVec 64) :
    ptsTo (sp + 0x70#64) .full (AsmCore.leBytes32 v1) ∗
    ptsToUninit (sp + 0x70#64 + 4#64) 4 ∗
    ptsTo (sp + 0x88#64) .full (AsmCore.leBytes64 v2) ∗
    ptsTo (sp + 0x94#64) .full (AsmCore.leBytes32 v3) ∗
    ptsTo (sp + 0x98#64) .full (AsmCore.leBytes64 v4) ∗
    ptsToUninit (sp + 0x94#64 + 12#64) 16 ⊢ |==> printfCoreScratch sp := by
  unfold printfCoreScratch
  have h1 := reclaim_u32_to_u8_slot (sp + 0x70#64) v1
  have h2 := reclaim_u64_slot (sp + 0x88#64) v2
  have h3 := reclaim_94_spill (sp + 0x94#64) v3 v4
  have h98 : sp + 0x94#64 + 4#64 = sp + 0x98#64 := by bv_omega
  rw [h98] at h3
  have h23 := Entails.trans (sepConj_mono h2 h3) (bupd_sepConj _ _)
  exact Entails.trans (by sep_perm) (Entails.trans (sepConj_mono h1 h23)
    (Entails.trans (bupd_sepConj _ _) (bupd_mono (by sep_perm))))

private theorem padFlag_mask_eq (fl : BitVec 32) :
    (fl &&& 0x1e000#32) &&& 0xffff3fff#32 = fl &&& (FLAG_LEFT_ADJ ||| FLAG_ZERO_PAD) := by
  unfold FLAG_LEFT_ADJ FLAG_ZERO_PAD; bv_solve

theorem bv32_ofNat_toInt {n : Nat} (hn : n < 2 ^ 31) :
    (BitVec.ofNat 32 n).toInt = (n : Int) := by
  rw [BitVec.toInt_eq_toNat_cond]
  have hlt32 : n < 2 ^ 32 := by omega
  have hlt2 : 2 * n < 2 ^ 32 := by omega
  simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt32, hlt2]

private theorem bv32_diff_toNat {a b : Nat} (hle : a ≤ b) (hb : b < 2 ^ 31) :
    ((BitVec.ofNat 32 b).toInt - (BitVec.ofNat 32 a).toInt).toNat = b - a := by
  rw [bv32_ofNat_toInt hb, bv32_ofNat_toInt (by omega)]; omega

private theorem pad_ccmp_z_eq (x : BitVec 64) (fl target : BitVec 32) (w26 : BitVec 64) (cond : Bool)
    (hx : x.truncate 32 = fl)
    (hw26 : w26.truncate 32 = if cond then 0#32 else 1#32) :
    (if ((BitVec.truncate 32
            (BitVec.zeroExtend 64
                (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 x) &&& 527765581455360#64)) &&&
              18446532967476969471#64) ==
          target) = true) then
        subPState (BitVec.truncate 32 w26) (BitVec.truncate 32 0#64)
      else PState.ofBits4 0#4).z =
      ((fl &&& (FLAG_LEFT_ADJ ||| FLAG_ZERO_PAD)) == target && cond) := by
  have hmask : BitVec.truncate 32
      (BitVec.zeroExtend 64
          (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 x) &&& 527765581455360#64)) &&&
        18446532967476969471#64) =
      fl &&& (FLAG_LEFT_ADJ ||| FLAG_ZERO_PAD) := by
    rw [← padFlag_mask_eq fl, ← hx]; bv_solve
  rw [hmask, hw26]
  cases cond <;> by_cases h : (fl &&& (FLAG_LEFT_ADJ ||| FLAG_ZERO_PAD)) = target <;>
    simp [h, PState.ofBits4]

private theorem subPState_ge_iff_nat {a b : Nat} (ha : a < 2 ^ 31) (hb : b < 2 ^ 31) :
    BitVec.sle (BitVec.ofNat 32 b) (BitVec.ofNat 32 a) = decide (b ≤ a) := by
  rw [BitVec.sle_eq_decide, bv32_ofNat_toInt hb, bv32_ofNat_toInt ha]
  by_cases h : b ≤ a
  · simp [h]
  · simp [h]

theorem subPState_lt_iff_nat {a b : Nat} (ha : a < 2 ^ 31) (hb : b < 2 ^ 31) :
    BitVec.slt (BitVec.ofNat 32 a) (BitVec.ofNat 32 b) = decide (a < b) := by
  rw [BitVec.slt_eq_decide, bv32_ofNat_toInt ha, bv32_ofNat_toInt hb]
  by_cases h : a < b
  · simp [h]
  · simp [h]

theorem bv64_ofNat_toInt {n : Nat} (hn : n < 2 ^ 63) :
    (BitVec.ofNat 64 n).toInt = (n : Int) := by
  rw [BitVec.toInt_eq_toNat_cond]
  have hlt64 : n < 2 ^ 64 := by omega
  have hlt2 : 2 * n < 2 ^ 64 := by omega
  simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64, hlt2]

theorem csel_ge_max64 (a : Nat) (p : BitVec 32) (ha : a < 2 ^ 31) :
    (if BitVec.sle (p.signExtend 64) (BitVec.ofNat 64 a) = true
     then BitVec.ofNat 64 a else p.signExtend 64).truncate 32 =
    BitVec.ofNat 32 (max a (if p.toInt < 0 then 0 else p.toNat)) := by
  have hp64 : (p.signExtend 64).toInt = p.toInt := BitVec.toInt_signExtend_of_le (by omega)
  have ha64 : (BitVec.ofNat 64 a).toInt = (a : Int) := bv64_ofNat_toInt (by omega)
  rw [BitVec.sle_eq_decide, hp64, ha64]
  by_cases hneg : p.toInt < 0
  · have h1 : decide (p.toInt ≤ (a : Int)) = true := decide_eq_true (by omega)
    have hmax : max a 0 = a := Nat.max_eq_left (Nat.zero_le a)
    simp only [h1, ↓reduceIte, hneg, hmax]
    apply BitVec.eq_of_toNat_eq; simp
  · have hpEq : p.toInt = (p.toNat : Int) := by
      have hcond := BitVec.toInt_eq_toNat_cond p
      by_cases hlt2 : 2 * p.toNat < 2 ^ 32
      · simp [hlt2] at hcond; exact hcond
      · simp [hlt2] at hcond
        have hpLt : p.toNat < 2 ^ 32 := p.isLt
        omega
    by_cases hle : p.toNat ≤ a
    · have h1 : decide (p.toInt ≤ (a : Int)) = true := decide_eq_true (by rw [hpEq]; omega)
      have hmax : max a p.toNat = a := Nat.max_eq_left hle
      simp only [h1, ↓reduceIte, hneg, hmax]
      apply BitVec.eq_of_toNat_eq; simp
    · have h1 : decide (p.toInt ≤ (a : Int)) = false := decide_eq_false (by rw [hpEq]; omega)
      have hmax : max a p.toNat = p.toNat := Nat.max_eq_right (by omega)
      have hse : (p.signExtend 64).truncate 32 = p := by bv_solve
      simp [h1, hneg, hmax, hse]

theorem sxtw_eq_signExtend (x : BitVec 64) :
    (x &&& BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) |||
     (if x.getLsbD 31 = true then 0xffffffffffffffff#64 else 0#64) &&&
       ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1)) = (x.truncate 32).signExtend 64 := by
  bv_solve

private theorem sxtw_of_trunc32_lt31 {x : BitVec 64} {n : Nat}
    (hx : x.truncate 32 = BitVec.ofNat 32 n) (hn : n < 2 ^ 31) :
    (x &&& BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) |||
     (if x.getLsbD 31 = true then 0xffffffffffffffff#64 else 0#64) &&&
       ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1)) = BitVec.ofNat 64 n := by
  have hbit : x.getLsbD 31 = false := by
    have h1 : x.getLsbD 31 = (x.truncate 32).getLsbD 31 := by bv_solve
    rw [h1, hx, BitVec.getLsbD_ofNat]
    simp only [show 31 < 32 by omega, decide_true, Bool.true_and, Nat.testBit_eq_decide_div_mod_eq]
    simp [Nat.div_eq_of_lt hn]
  rw [hbit]; simp only [Bool.false_eq_true, ↓reduceIte, BitVec.zero_and, BitVec.or_zero]
  have hmask : x &&& BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) = (x.truncate 32).zeroExtend 64 := by
    bv_solve
  rw [hmask, hx]
  apply BitVec.eq_of_toNat_eq; simp; omega

/-! ## 2. Phase 6: Trailing Space Padding (`+07a8..+07d8` → `+009c`) -/

private theorem phase6_trailSpace_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    {f : BitVec 64}
    (hctx : ctx ⊢ printfCoreAtomsCtx pl)
    (hPl : PrintfCoreAtomsPlacement pl)
    (sink : PrintfOutSinkBounded onExit pl ctx (padPart0Addr pl) f)
    {rb : MachineRegs} {rem : Nat}
    {fl flags : BitVec 32} {l totalW : Nat} {acc : List (BitVec 8)}
    (hrem : sink.padStk ≤ rem)
    (hspAlign : rb.sp.toNat % 16 = 0)
    (hx24 : rb.x24 = f)
    (hw25 : rb.x25.truncate 32 = fl)
    (hw22 : rb.x22.truncate 32 = BitVec.ofNat 32 l)
    (hw10 : rb.x10.truncate 32 = BitVec.ofNat 32 totalW)
    (hw26 : rb.x26.truncate 32 = if l < totalW then 0#32 else 1#32)
    (hlLe : l ≤ totalW)
    (htotalBound : totalW < 2 ^ 31)
    (hnoErr : (flags &&& 0x20#32) = 0#32)
    (houtBd : ((fl &&& (FLAG_LEFT_ADJ ||| FLAG_ZERO_PAD)) == FLAG_LEFT_ADJ && decide (l < totalW)) = true →
      outBoundOk sink.outBound (acc.length + (totalW - l)))
    (hcont : ∀ rb' : MachineRegs,
      rb'.sp = rb.sp →
      rb'.x19 = rb.x19 →
      rb'.x20 = rb.x20 →
      rb'.x21 = rb.x21 →
      rb'.x24 = f →
      rb'.x29 = rb.x29 →
      rb'.x10.truncate 32 = BitVec.ofNat 32 totalW →
      SimdCalleeSavedEq rb rb' →
      let trail :=
        if (fl &&& (FLAG_LEFT_ADJ ||| FLAG_ZERO_PAD)) == FLAG_LEFT_ADJ && l < totalW
        then List.replicate (totalW - l) 0x20#8 else []
      Reaches onExit (printfCoreAddr pl + 0x9c#64)
        (ctx ∗ regsOwn rb' ∗ printfCoreScratch rb.sp ∗
         ptsTo f .full (AsmCore.leBytes32 flags) ∗ sink.rest (acc ++ trail) ∗
         StackBelow rb.sp rem ∗ R)
        post) :
    Reaches onExit (printfCoreAddr pl + 0x7a8#64)
      (ctx ∗ regsOwn rb ∗ printfCoreScratch rb.sp ∗
       ptsTo f .full (AsmCore.leBytes32 flags) ∗ sink.rest acc ∗
       StackBelow rb.sp rem ∗ R)
      post := by
  have hcode : ctx ⊢ CodeAtomLoaded printf_coreAtom pl :=
    Entails.trans hctx (by unfold printfCoreAtomsCtx; sep_cancel)
  have hcondEq := pad_ccmp_z_eq rb.x25 fl FLAG_LEFT_ADJ rb.x26 (decide (l < totalW)) hw25
    (by simpa using hw26)
  unfold printfCoreAddr
  refine reaches_pre (Entails.trans (sepConj_mono (pers_extract hcode) (Entails.refl _)) (by sep_perm)) ?_
  sym_steps! to 0x7b8
  sym_branch hbr
  · -- Branch taken (`b.ne 0x9c`): z = false -> no trailing pad
    sym_bind_regs rb1
    have hnot : ((fl &&& (FLAG_LEFT_ADJ ||| FLAG_ZERO_PAD)) == FLAG_LEFT_ADJ && decide (l < totalW)) = false := by
      have ht : BitVec.truncate 32 8192#64 = FLAG_LEFT_ADJ := by decide
      unfold ConditionHolds at hbr
      rw [ht, hcondEq] at hbr
      simp only [Bool.not_eq_true'] at hbr
      exact hbr
    have hcont' := hcont rb1 rfl rfl rfl rfl hx24 rfl hw10 (simdCalleeSavedEq_refl rb)
    simp only [hnot, Bool.false_eq_true, ↓reduceIte, List.append_nil] at hcont'
    exact reaches_pre (by sep_cancel) hcont'
  · -- Branch not taken: z = true -> call `pad.part.0(f, ' ', totalW, l)`
    have htrail : ((fl &&& (FLAG_LEFT_ADJ ||| FLAG_ZERO_PAD)) == FLAG_LEFT_ADJ && decide (l < totalW)) = true := by
      have ht : BitVec.truncate 32 8192#64 = FLAG_LEFT_ADJ := by decide
      unfold ConditionHolds at hbr
      rw [ht, hcondEq] at hbr
      simp only [Bool.not_eq_false'] at hbr
      exact hbr
    have hlt : l < totalW := by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at htrail; exact htrail.2
    have h0le : 0 ≤ (BitVec.ofNat 32 l).toInt := by rw [bv32_ofNat_toInt (by omega)]; omega
    have hltInt : (BitVec.ofNat 32 l).toInt < (BitVec.ofNat 32 totalW).toInt := by
      rw [bv32_ofNat_toInt (by omega), bv32_ofNat_toInt htotalBound]; omega
    unfold printfCoreScratch
    rw [split_uninit_8_4 (rb.sp + 0x70#64)]
    sym_steps to 0x7d0
    have hven : pl.veneerAt printf_coreAtom.id 0x7d0 = none :=
      veneer_none_at hPl 0x7d0 (by decide)
    have hdiff := bv32_diff_toNat hlLe htotalBound
    have hpad := sink.pad_ok 0x20#8 (BitVec.ofNat 32 totalW) (BitVec.ofNat 32 l) flags acc
      (by rw [hdiff]; exact houtBd htrail)
    unfold padPart0Addr at hpad
    sym_call hpad
    sym_steps to 0x9c
    sym_bind_regs rb2
    have hcont' := hcont rb2 rfl rfl rfl rfl hx24 rfl (by simp [rb2, hw10])
      ⟨hcs.d8_eq, hcs.d9_eq, hcs.d10_eq, hcs.d11_eq, hcs.d12_eq, hcs.d13_eq, hcs.d14_eq, hcs.d15_eq⟩
    simp only [htrail, ↓reduceIte] at hcont'
    rw [hdiff] at *
    exact reaches_pre (by sep_perm)
      (reaches_bupd_sub
        (R := ctx ∗ regsOwn rb2 ∗ CodeAtomLoaded printf_coreAtom pl ∗
              ptsTo f .full (AsmCore.leBytes32 flags) ∗
              sink.rest (acc ++ List.replicate (totalW - l) 0x20#8) ∗ StackBelow rb.sp rem ∗ R)
        (reclaim_scratch_70_u32 rb.sp (BitVec.truncate 32 rb.x10))
        (reaches_pre (by sep_cancel) hcont'))

/-! ## 3. Phase 5: Body Bytes Output (`+07a0..+07a4`, `+0a4c..+0a64` → `+07a8`) -/

private theorem phase5_bodyWrite_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    {f bodyPtr : BitVec 64} {dqBody : Dfrac} {bodyBs : List (BitVec 8)}
    (hctx : ctx ⊢ printfCoreAtomsCtx pl)
    (hPl : PrintfCoreAtomsPlacement pl)
    (sink : PrintfOutSinkBounded onExit pl ctx (padPart0Addr pl) f)
    {rb : MachineRegs} {rem : Nat}
    {fl flags : BitVec 32} {l totalW : Nat} {acc : List (BitVec 8)}
    (hrem : sink.fwritexStk ≤ rem)
    (hspAlign : rb.sp.toNat % 16 = 0)
    (hx24 : rb.x24 = f)
    (hx28 : rb.x28 = bodyPtr)
    (hx12 : rb.x12 = BitVec.ofNat 64 bodyBs.length)
    (hw25 : rb.x25.truncate 32 = fl)
    (hw22 : rb.x22.truncate 32 = BitVec.ofNat 32 l)
    (hw10 : rb.x10.truncate 32 = BitVec.ofNat 32 totalW)
    (hw26 : rb.x26.truncate 32 = if l < totalW then 0#32 else 1#32)
    (hbodyLen : bodyBs.length < 2 ^ 64)
    (hnoErr : (flags &&& 0x20#32) = 0#32)
    (houtBd : outBoundOk sink.outBound (acc.length + bodyBs.length))
    (hcont : ∀ rb' : MachineRegs,
      rb'.sp = rb.sp →
      rb'.x19 = rb.x19 →
      rb'.x20 = rb.x20 →
      rb'.x21 = rb.x21 →
      rb'.x22.truncate 32 = BitVec.ofNat 32 l →
      rb'.x24 = f →
      rb'.x25.truncate 32 = fl →
      rb'.x26.truncate 32 = (if l < totalW then 0#32 else 1#32) →
      rb'.x28 = bodyPtr →
      rb'.x29 = rb.x29 →
      rb'.x10.truncate 32 = BitVec.ofNat 32 totalW →
      SimdCalleeSavedEq rb rb' →
      Reaches onExit (printfCoreAddr pl + 0x7a8#64)
        (ctx ∗ regsOwn rb' ∗ printfCoreScratch rb.sp ∗
         ptsTo bodyPtr dqBody bodyBs ∗
         ptsTo f .full (AsmCore.leBytes32 flags) ∗ sink.rest (acc ++ bodyBs) ∗
         StackBelow rb.sp rem ∗ R)
        post) :
    Reaches onExit (printfCoreAddr pl + 0x7a0#64)
      (ctx ∗ regsOwn rb ∗ printfCoreScratch rb.sp ∗
       ptsTo bodyPtr dqBody bodyBs ∗
       ptsTo f .full (AsmCore.leBytes32 flags) ∗ sink.rest acc ∗
       StackBelow rb.sp rem ∗ R)
      post := by
  have hcode : ctx ⊢ CodeAtomLoaded printf_coreAtom pl :=
    Entails.trans hctx (by unfold printfCoreAtomsCtx; sep_cancel)
  have hbit5 : flags.getLsbD 5 = false := by
    have : (flags &&& 0x20#32).getLsbD 5 = false := by rw [hnoErr]; rfl
    simpa [BitVec.getLsbD_and] using this
  unfold printfCoreAddr printfCoreScratch
  rw [split_uninit_8_4 (rb.sp + 0x70#64)]
  refine reaches_pre (Entails.trans (sepConj_mono (pers_extract hcode) (Entails.refl _)) (by sep_perm)) ?_
  sym_steps to 0x7a4
  sym_branch hbr
  · -- `tbz w0, #5, 0xa4c` taken
    sym_steps to 0xa5c
    have hven : pl.veneerAt printf_coreAtom.id 0xa5c = none :=
      veneer_none_at hPl 0xa5c (by decide)
    have hfw := sink.fwritex_ok bodyPtr dqBody bodyBs flags acc houtBd
    sym_call hfw
    sym_steps to 0x7a8
    sym_bind_regs rb2
    have hcont' := hcont rb2 rfl rfl rfl rfl hw22 hx24 hw25 hw26 hx28 rfl
      (by simp [rb2, hw10])
      ⟨hcs.d8_eq, hcs.d9_eq, hcs.d10_eq, hcs.d11_eq, hcs.d12_eq, hcs.d13_eq, hcs.d14_eq, hcs.d15_eq⟩
    exact reaches_pre (by sep_perm)
      (reaches_bupd_sub
        (R := ctx ∗ regsOwn rb2 ∗ CodeAtomLoaded printf_coreAtom pl ∗
              ptsTo bodyPtr dqBody bodyBs ∗ ptsTo f .full (AsmCore.leBytes32 flags) ∗
              sink.rest (acc ++ bodyBs) ∗ StackBelow rb.sp rem ∗ R)
        (reclaim_scratch_70_u32 rb.sp (BitVec.truncate 32 rb.x10))
        (reaches_pre (by sep_cancel) hcont'))
  · exfalso
    have hze : (BitVec.zeroExtend 64 flags).getLsbD 5 = flags.getLsbD 5 := by bv_solve
    rw [hze, hbit5] at hbr; simp at hbr

/-! ## 4. Phase 4: Precision Zero Padding (`+0774..+079c` → `+07a0`) -/

private theorem phase4_precZero_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    {f : BitVec 64}
    (hctx : ctx ⊢ printfCoreAtomsCtx pl)
    (hPl : PrintfCoreAtomsPlacement pl)
    (sink : PrintfOutSinkBounded onExit pl ctx (padPart0Addr pl) f)
    {rb : MachineRegs} {rem : Nat}
    {fl flags : BitVec 32} {bodyLen p l totalW : Nat} {acc : List (BitVec 8)}
    (hrem : sink.padStk ≤ rem)
    (hspAlign : rb.sp.toNat % 16 = 0)
    (hx24 : rb.x24 = f)
    (hx12 : rb.x12 = BitVec.ofNat 64 bodyLen)
    (hw27 : rb.x27.truncate 32 = BitVec.ofNat 32 p)
    (hw25 : rb.x25.truncate 32 = fl)
    (hw22 : rb.x22.truncate 32 = BitVec.ofNat 32 l)
    (hw10 : rb.x10.truncate 32 = BitVec.ofNat 32 totalW)
    (hw26 : rb.x26.truncate 32 = if l < totalW then 0#32 else 1#32)
    (hbodyLe : bodyLen ≤ p)
    (hpBound : p < 2 ^ 31)
    (hnoErr : (flags &&& 0x20#32) = 0#32)
    (houtBd : outBoundOk sink.outBound (acc.length + (p - bodyLen)))
    (hcont : ∀ rb' : MachineRegs,
      rb'.sp = rb.sp →
      rb'.x12 = BitVec.ofNat 64 bodyLen →
      rb'.x19 = rb.x19 →
      rb'.x20 = rb.x20 →
      rb'.x21 = rb.x21 →
      rb'.x22.truncate 32 = BitVec.ofNat 32 l →
      rb'.x24 = f →
      rb'.x25.truncate 32 = fl →
      rb'.x26.truncate 32 = (if l < totalW then 0#32 else 1#32) →
      rb'.x28 = rb.x28 →
      rb'.x29 = rb.x29 →
      rb'.x10.truncate 32 = BitVec.ofNat 32 totalW →
      SimdCalleeSavedEq rb rb' →
      let precZero := if bodyLen < p then List.replicate (p - bodyLen) 0x30#8 else []
      Reaches onExit (printfCoreAddr pl + 0x7a0#64)
        (ctx ∗ regsOwn rb' ∗ printfCoreScratch rb.sp ∗
         ptsTo f .full (AsmCore.leBytes32 flags) ∗ sink.rest (acc ++ precZero) ∗
         StackBelow rb.sp rem ∗ R)
        post) :
    Reaches onExit (printfCoreAddr pl + 0x774#64)
      (ctx ∗ regsOwn rb ∗ printfCoreScratch rb.sp ∗
       ptsTo f .full (AsmCore.leBytes32 flags) ∗ sink.rest acc ∗
       StackBelow rb.sp rem ∗ R)
      post := by
  have hcode : ctx ⊢ CodeAtomLoaded printf_coreAtom pl :=
    Entails.trans hctx (by unfold printfCoreAtomsCtx; sep_cancel)
  have hw12 : rb.x12.truncate 32 = BitVec.ofNat 32 bodyLen := by
    rw [hx12]; apply BitVec.eq_of_toNat_eq; simp
  have hgeEq : BitVec.sle (rb.x27.truncate 32) (rb.x12.truncate 32) = decide (p ≤ bodyLen) := by
    rw [hw12, hw27]; exact subPState_ge_iff_nat (by omega) hpBound
  unfold printfCoreAddr
  refine reaches_pre (Entails.trans (sepConj_mono (pers_extract hcode) (Entails.refl _)) (by sep_perm)) ?_
  sym_steps to 0x778
  sym_branch hbr
  · -- `b.ge 0x7a0` taken -> `p ≤ bodyLen`
    sym_bind_regs rb1
    have hge : p ≤ bodyLen := decide_eq_true_eq.mp hbr
    have hnotLt : ¬(bodyLen < p) := by omega
    have hcont' := hcont rb1 rfl hx12 rfl rfl rfl hw22 hx24 hw25 hw26 rfl rfl hw10 (simdCalleeSavedEq_refl rb)
    simp only [hnotLt, ↓reduceIte, List.append_nil] at hcont'
    exact reaches_pre (by sep_cancel) hcont'
  · -- `bodyLen < p` -> call `pad.part.0(f, '0', p, bodyLen)`
    have hlt : bodyLen < p := by
      have : ¬(p ≤ bodyLen) := decide_eq_false_iff_not.mp hbr
      omega
    have h0le : 0 ≤ (BitVec.ofNat 32 bodyLen).toInt := by rw [bv32_ofNat_toInt (by omega)]; omega
    have hltInt : (BitVec.ofNat 32 bodyLen).toInt < (BitVec.ofNat 32 p).toInt := by
      rw [bv32_ofNat_toInt (by omega), bv32_ofNat_toInt hpBound]; omega
    unfold printfCoreScratch
    rw [split_uninit_8_4 (rb.sp + 0x88#64)]
    sym_steps to 0x794
    have hven : pl.veneerAt printf_coreAtom.id 0x794 = none :=
      veneer_none_at hPl 0x794 (by decide)
    have hdiff := bv32_diff_toNat hbodyLe hpBound
    have hpad := sink.pad_ok 0x30#8 (BitVec.ofNat 32 p) (BitVec.ofNat 32 bodyLen) flags acc
      (by rw [hdiff]; exact houtBd)
    unfold padPart0Addr at hpad
    sym_call hpad
    sym_steps to 0x7a0
    sym_bind_regs rb2
    have hcont' := hcont rb2 rfl (by simp [rb2, hx12]) rfl rfl rfl hw22 hx24 hw25 hw26 rfl rfl
      (by simp [rb2, hw10])
      ⟨hcs.d8_eq, hcs.d9_eq, hcs.d10_eq, hcs.d11_eq, hcs.d12_eq, hcs.d13_eq, hcs.d14_eq, hcs.d15_eq⟩
    simp only [hlt, ↓reduceIte] at hcont'
    rw [hdiff] at *
    exact reaches_pre (by sep_perm)
      (reaches_bupd_sub
        (R := ctx ∗ regsOwn rb2 ∗ CodeAtomLoaded printf_coreAtom pl ∗
              ptsTo f .full (AsmCore.leBytes32 flags) ∗
              sink.rest (acc ++ List.replicate (p - bodyLen) 0x30#8) ∗ StackBelow rb.sp rem ∗ R)
        (reclaim_scratch_70_u64_88_u32 rb.sp rb.x12 (BitVec.truncate 32 rb.x10))
        (reaches_pre (by sep_cancel) hcont'))

/-! ## 5. Phase 3: Leading Zero Padding (`+0760..+0770`, `+0a24..+0a48` → `+0774`) -/

private theorem phase3_leadZero_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    {f : BitVec 64}
    (hctx : ctx ⊢ printfCoreAtomsCtx pl)
    (hPl : PrintfCoreAtomsPlacement pl)
    (sink : PrintfOutSinkBounded onExit pl ctx (padPart0Addr pl) f)
    {rb : MachineRegs} {rem : Nat}
    {fl flags : BitVec 32} {bodyLen p l totalW : Nat} {acc : List (BitVec 8)}
    (hrem : sink.padStk ≤ rem)
    (hspAlign : rb.sp.toNat % 16 = 0)
    (hx24 : rb.x24 = f)
    (hx12 : rb.x12 = BitVec.ofNat 64 bodyLen)
    (hw27 : rb.x27.truncate 32 = BitVec.ofNat 32 p)
    (hw25 : rb.x25.truncate 32 = fl)
    (hw22 : rb.x22.truncate 32 = BitVec.ofNat 32 l)
    (hw10 : rb.x10.truncate 32 = BitVec.ofNat 32 totalW)
    (hw26 : rb.x26.truncate 32 = if l < totalW then 0#32 else 1#32)
    (hlLe : l ≤ totalW)
    (htotalBound : totalW < 2 ^ 31)
    (hnoErr : (flags &&& 0x20#32) = 0#32)
    (houtBd : ((fl &&& (FLAG_LEFT_ADJ ||| FLAG_ZERO_PAD)) == FLAG_ZERO_PAD && decide (l < totalW)) = true →
      outBoundOk sink.outBound (acc.length + (totalW - l)))
    (hcont : ∀ rb' : MachineRegs,
      rb'.sp = rb.sp →
      rb'.x12 = BitVec.ofNat 64 bodyLen →
      rb'.x19 = rb.x19 →
      rb'.x20 = rb.x20 →
      rb'.x21 = rb.x21 →
      rb'.x22.truncate 32 = BitVec.ofNat 32 l →
      rb'.x24 = f →
      rb'.x25.truncate 32 = fl →
      rb'.x26.truncate 32 = (if l < totalW then 0#32 else 1#32) →
      rb'.x27.truncate 32 = BitVec.ofNat 32 p →
      rb'.x28 = rb.x28 →
      rb'.x29 = rb.x29 →
      rb'.x10.truncate 32 = BitVec.ofNat 32 totalW →
      SimdCalleeSavedEq rb rb' →
      let leadZero :=
        if (fl &&& (FLAG_LEFT_ADJ ||| FLAG_ZERO_PAD)) == FLAG_ZERO_PAD && l < totalW
        then List.replicate (totalW - l) 0x30#8 else []
      Reaches onExit (printfCoreAddr pl + 0x774#64)
        (ctx ∗ regsOwn rb' ∗ printfCoreScratch rb.sp ∗
         ptsTo f .full (AsmCore.leBytes32 flags) ∗ sink.rest (acc ++ leadZero) ∗
         StackBelow rb.sp rem ∗ R)
        post) :
    Reaches onExit (printfCoreAddr pl + 0x760#64)
      (ctx ∗ regsOwn rb ∗ printfCoreScratch rb.sp ∗
       ptsTo f .full (AsmCore.leBytes32 flags) ∗ sink.rest acc ∗
       StackBelow rb.sp rem ∗ R)
      post := by
  have hcode : ctx ⊢ CodeAtomLoaded printf_coreAtom pl :=
    Entails.trans hctx (by unfold printfCoreAtomsCtx; sep_cancel)
  have hcondEq := pad_ccmp_z_eq rb.x25 fl FLAG_ZERO_PAD rb.x26 (decide (l < totalW)) hw25
    (by simpa using hw26)
  unfold printfCoreAddr
  refine reaches_pre (Entails.trans (sepConj_mono (pers_extract hcode) (Entails.refl _)) (by sep_perm)) ?_
  sym_steps! to 0x770
  sym_branch hbr
  · -- `b.eq 0xa24` taken -> `padFl == FLAG_ZERO_PAD && l < totalW`
    have hlead : ((fl &&& (FLAG_LEFT_ADJ ||| FLAG_ZERO_PAD)) == FLAG_ZERO_PAD && decide (l < totalW)) = true := by
      have ht : BitVec.truncate 32 65536#64 = FLAG_ZERO_PAD := by decide
      unfold ConditionHolds at hbr
      rw [ht, hcondEq] at hbr
      exact hbr
    have hlt : l < totalW := by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hlead; exact hlead.2
    have h0le : 0 ≤ (BitVec.ofNat 32 l).toInt := by rw [bv32_ofNat_toInt (by omega)]; omega
    have hltInt : (BitVec.ofNat 32 l).toInt < (BitVec.ofNat 32 totalW).toInt := by
      rw [bv32_ofNat_toInt (by omega), bv32_ofNat_toInt htotalBound]; omega
    unfold printfCoreScratch
    rw [split_uninit_8_4 (rb.sp + 0x70#64)]
    sym_steps to 0xa3c
    have hven : pl.veneerAt printf_coreAtom.id 0xa3c = none :=
      veneer_none_at hPl 0xa3c (by decide)
    have hdiff := bv32_diff_toNat hlLe htotalBound
    have hpad := sink.pad_ok 0x30#8 (BitVec.ofNat 32 totalW) (BitVec.ofNat 32 l) flags acc
      (by rw [hdiff]; exact houtBd hlead)
    unfold padPart0Addr at hpad
    sym_call hpad
    sym_steps to 0x774
    sym_bind_regs rb2
    have hcont' := hcont rb2 rfl (by simp [rb2, hx12]) rfl rfl rfl hw22 hx24 hw25 hw26 hw27 rfl rfl
      (by simp [rb2, hw10])
      ⟨hcs.d8_eq, hcs.d9_eq, hcs.d10_eq, hcs.d11_eq, hcs.d12_eq, hcs.d13_eq, hcs.d14_eq, hcs.d15_eq⟩
    simp only [hlead, ↓reduceIte] at hcont'
    rw [hdiff] at *
    exact reaches_pre (by sep_perm)
      (reaches_bupd_sub
        (R := ctx ∗ regsOwn rb2 ∗ CodeAtomLoaded printf_coreAtom pl ∗
              ptsTo f .full (AsmCore.leBytes32 flags) ∗
              sink.rest (acc ++ List.replicate (totalW - l) 0x30#8) ∗ StackBelow rb.sp rem ∗ R)
        (reclaim_scratch_70_u32_88_u64 rb.sp (BitVec.truncate 32 rb.x10) rb.x12)
        (reaches_pre (by sep_cancel) hcont'))
  · -- Not taken: no leading zero pad
    sym_bind_regs rb1
    have hnot : ((fl &&& (FLAG_LEFT_ADJ ||| FLAG_ZERO_PAD)) == FLAG_ZERO_PAD && decide (l < totalW)) = false := by
      have ht : BitVec.truncate 32 65536#64 = FLAG_ZERO_PAD := by decide
      unfold ConditionHolds at hbr
      rw [ht, hcondEq] at hbr
      exact hbr
    have hcont' := hcont rb1 rfl hx12 rfl rfl rfl hw22 hx24 hw25 hw26 hw27 rfl rfl hw10 (simdCalleeSavedEq_refl rb)
    simp only [hnot, Bool.false_eq_true, ↓reduceIte, List.append_nil] at hcont'
    exact reaches_pre (by sep_cancel) hcont'

/-! ## 6. Phase 2: Prefix Output (`+0758..+075c`, `+0a00..+0a20` → `+0760`) -/

private theorem phase2_prefixWrite_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    {f prefixPtr : BitVec 64} {dqPref : Dfrac} {prefixBs : List (BitVec 8)}
    (hctx : ctx ⊢ printfCoreAtomsCtx pl)
    (hPl : PrintfCoreAtomsPlacement pl)
    (sink : PrintfOutSinkBounded onExit pl ctx (padPart0Addr pl) f)
    {rb : MachineRegs} {rem : Nat}
    {fl flags : BitVec 32} {bodyLen p l totalW : Nat} {acc : List (BitVec 8)}
    (hrem : sink.fwritexStk ≤ rem)
    (hspAlign : rb.sp.toNat % 16 = 0)
    (hx24 : rb.x24 = f)
    (hx4 : rb.x4 = prefixPtr)
    (hw5 : rb.x5.truncate 32 = BitVec.ofNat 32 prefixBs.length)
    (hx12 : rb.x12 = BitVec.ofNat 64 bodyLen)
    (hw27 : rb.x27.truncate 32 = BitVec.ofNat 32 p)
    (hw25 : rb.x25.truncate 32 = fl)
    (hw22 : rb.x22.truncate 32 = BitVec.ofNat 32 l)
    (hw10 : rb.x10.truncate 32 = BitVec.ofNat 32 totalW)
    (hw26 : rb.x26.truncate 32 = if l < totalW then 0#32 else 1#32)
    (hprefBound : prefixBs.length < 2 ^ 31)
    (hnoErr : (flags &&& 0x20#32) = 0#32)
    (houtBd : outBoundOk sink.outBound (acc.length + prefixBs.length))
    (hcont : ∀ rb' : MachineRegs,
      rb'.sp = rb.sp →
      rb'.x12 = BitVec.ofNat 64 bodyLen →
      rb'.x19 = rb.x19 →
      rb'.x20 = rb.x20 →
      rb'.x21 = rb.x21 →
      rb'.x22.truncate 32 = BitVec.ofNat 32 l →
      rb'.x24 = f →
      rb'.x25.truncate 32 = fl →
      rb'.x26.truncate 32 = (if l < totalW then 0#32 else 1#32) →
      rb'.x27.truncate 32 = BitVec.ofNat 32 p →
      rb'.x28 = rb.x28 →
      rb'.x29 = rb.x29 →
      rb'.x10.truncate 32 = BitVec.ofNat 32 totalW →
      SimdCalleeSavedEq rb rb' →
      Reaches onExit (printfCoreAddr pl + 0x760#64)
        (ctx ∗ regsOwn rb' ∗ printfCoreScratch rb.sp ∗
         ptsTo prefixPtr dqPref prefixBs ∗
         ptsTo f .full (AsmCore.leBytes32 flags) ∗ sink.rest (acc ++ prefixBs) ∗
         StackBelow rb.sp rem ∗ R)
        post) :
    Reaches onExit (printfCoreAddr pl + 0x758#64)
      (ctx ∗ regsOwn rb ∗ printfCoreScratch rb.sp ∗
       ptsTo prefixPtr dqPref prefixBs ∗
       ptsTo f .full (AsmCore.leBytes32 flags) ∗ sink.rest acc ∗
       StackBelow rb.sp rem ∗ R)
      post := by
  have hcode : ctx ⊢ CodeAtomLoaded printf_coreAtom pl :=
    Entails.trans hctx (by unfold printfCoreAtomsCtx; sep_cancel)
  have hbit5 : flags.getLsbD 5 = false := by
    have : (flags &&& 0x20#32).getLsbD 5 = false := by rw [hnoErr]; rfl
    simpa [BitVec.getLsbD_and] using this
  have hsxtw := sxtw_of_trunc32_lt31 hw5 hprefBound
  have hpref64 : prefixBs.length < 2 ^ 64 := by omega
  unfold printfCoreAddr printfCoreScratch
  rw [split_uninit_8_4 (rb.sp + 0x70#64)]
  refine reaches_pre (Entails.trans (sepConj_mono (pers_extract hcode) (Entails.refl _)) (by sep_perm)) ?_
  sym_steps to 0x75c
  sym_branch hbr
  · -- `tbz w0, #5, 0xa00` taken
    sym_steps to 0xa14
    have hven : pl.veneerAt printf_coreAtom.id 0xa14 = none :=
      veneer_none_at hPl 0xa14 (by decide)
    have hfw := sink.fwritex_ok prefixPtr dqPref prefixBs flags acc houtBd
    sym_call hfw
    sym_steps to 0x760
    sym_bind_regs rb2
    have hcont' := hcont rb2 rfl (by simp [rb2, hx12]) rfl rfl rfl hw22 hx24 hw25 hw26 hw27 rfl rfl
      (by simp [rb2, hw10])
      ⟨hcs.d8_eq, hcs.d9_eq, hcs.d10_eq, hcs.d11_eq, hcs.d12_eq, hcs.d13_eq, hcs.d14_eq, hcs.d15_eq⟩
    exact reaches_pre (by sep_perm)
      (reaches_bupd_sub
        (R := ctx ∗ regsOwn rb2 ∗ CodeAtomLoaded printf_coreAtom pl ∗
              ptsTo prefixPtr dqPref prefixBs ∗ ptsTo f .full (AsmCore.leBytes32 flags) ∗
              sink.rest (acc ++ prefixBs) ∗ StackBelow rb.sp rem ∗ R)
        (reclaim_scratch_70_u32_88_u64 rb.sp (BitVec.truncate 32 rb.x10) rb.x12)
        (reaches_pre (by sep_cancel) hcont'))
  · exfalso
    have hze : (BitVec.zeroExtend 64 flags).getLsbD 5 = flags.getLsbD 5 := by bv_solve
    rw [hze, hbit5] at hbr; simp at hbr

/-! ## 7. Phase 1: Width Computation & Leading Space Padding (`+072c..+0754`, `+09c8..+09fc` → `+0758`) -/

private theorem phase1_leadSpace_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    {f prefixPtr : BitVec 64}
    (hctx : ctx ⊢ printfCoreAtomsCtx pl)
    (hPl : PrintfCoreAtomsPlacement pl)
    (sink : PrintfOutSinkBounded onExit pl ctx (padPart0Addr pl) f)
    {rb : MachineRegs} {rem : Nat}
    {fl flags : BitVec 32} {w prefLen bodyLen p l cnt : Nat} {acc : List (BitVec 8)}
    (hrem : sink.padStk ≤ rem)
    (hspAlign : rb.sp.toNat % 16 = 0)
    (hx24 : rb.x24 = f)
    (hx4 : rb.x4 = prefixPtr)
    (hw5 : rb.x5.truncate 32 = BitVec.ofNat 32 prefLen)
    (hx12 : rb.x12 = BitVec.ofNat 64 bodyLen)
    (hw27 : rb.x27.truncate 32 = BitVec.ofNat 32 p)
    (hw25 : rb.x25.truncate 32 = fl)
    (hw26 : rb.x26.truncate 32 = BitVec.ofNat 32 w)
    (hw22 : rb.x22.truncate 32 = BitVec.ofNat 32 l)
    (hw23 : rb.x23.truncate 32 = BitVec.ofNat 32 (0x7fffffff - cnt))
    (hwBound : w < 2 ^ 31)
    (hlBound : l < 2 ^ 31)
    (hcntRoom : cnt + max w l ≤ 0x7fffffff)
    (hnoErr : (flags &&& 0x20#32) = 0#32)
    (houtBd : outBoundOk sink.outBound (acc.length + (max w l - l)))
    (hcont : ∀ rb' : MachineRegs,
      let totalW := max w l
      rb'.sp = rb.sp →
      rb'.x4 = prefixPtr →
      rb'.x5.truncate 32 = BitVec.ofNat 32 prefLen →
      rb'.x12 = BitVec.ofNat 64 bodyLen →
      rb'.x19 = rb.x19 →
      rb'.x20 = rb.x20 →
      rb'.x21 = rb.x21 →
      rb'.x22.truncate 32 = BitVec.ofNat 32 l →
      rb'.x24 = f →
      rb'.x25.truncate 32 = fl →
      rb'.x26.truncate 32 = (if l < totalW then 0#32 else 1#32) →
      rb'.x27.truncate 32 = BitVec.ofNat 32 p →
      rb'.x28 = rb.x28 →
      rb'.x29 = rb.x29 →
      rb'.x10.truncate 32 = BitVec.ofNat 32 totalW →
      SimdCalleeSavedEq rb rb' →
      let leadSpace :=
        if (fl &&& (FLAG_LEFT_ADJ ||| FLAG_ZERO_PAD)) == 0#32 && l < totalW
        then List.replicate (totalW - l) 0x20#8 else []
      Reaches onExit (printfCoreAddr pl + 0x758#64)
        (ctx ∗ regsOwn rb' ∗ printfCoreScratch rb.sp ∗
         ptsTo f .full (AsmCore.leBytes32 flags) ∗ sink.rest (acc ++ leadSpace) ∗
         StackBelow rb.sp rem ∗ R)
        post) :
    Reaches onExit (printfCoreAddr pl + 0x72c#64)
      (ctx ∗ regsOwn rb ∗ printfCoreScratch rb.sp ∗
       ptsTo f .full (AsmCore.leBytes32 flags) ∗ sink.rest acc ∗
       StackBelow rb.sp rem ∗ R)
      post := by
  have hcode : ctx ⊢ CodeAtomLoaded printf_coreAtom pl :=
    Entails.trans hctx (by unfold printfCoreAtomsCtx; sep_cancel)
  let totalW := max w l
  have htotalBound : totalW < 2 ^ 31 := by omega
  have hcsel : (if BitVec.sle (BitVec.ofNat 32 l) (BitVec.ofNat 32 w) = true
      then BitVec.ofNat 32 w else BitVec.ofNat 32 l) = BitVec.ofNat 32 totalW := by
    rw [subPState_ge_iff_nat hwBound hlBound]
    by_cases h : l ≤ w
    · simp [h, totalW, Nat.max_eq_left h]
    · simp [h, totalW, Nat.max_eq_right (by omega : w ≤ l)]
  have hnoOv : BitVec.slt (BitVec.ofNat 32 (0x7fffffff - cnt)) (BitVec.ofNat 32 totalW) = false := by
    rw [subPState_lt_iff_nat (by omega) htotalBound]; exact decide_eq_false (by omega)
  have hcset : (if BitVec.slt (BitVec.ofNat 32 l) (BitVec.ofNat 32 totalW) = true
      then (0#32 : BitVec 32) else 1#32) = (if l < totalW then 0#32 else 1#32) := by
    rw [subPState_lt_iff_nat hlBound htotalBound]
    by_cases h : l < totalW <;> simp [h]
  unfold printfCoreAddr
  refine reaches_pre (Entails.trans (sepConj_mono (pers_extract hcode) (Entails.refl _)) (by sep_perm)) ?_
  sym_steps to 0x738
  sym_branch hbrOv
  · -- Overflow branch (`b.lt 0xb28`) impossible
    exfalso
    have h10 : BitVec.truncate 32
        (if BitVec.sle (BitVec.truncate 32 rb.x22) (BitVec.truncate 32 rb.x26) = true
         then BitVec.zeroExtend 64 (BitVec.truncate 32 rb.x26)
         else BitVec.zeroExtend 64 (BitVec.truncate 32 rb.x22)) = BitVec.ofNat 32 totalW := by
      rw [hw26, hw22]; split <;> rename_i h <;> simp [h] at hcsel ⊢ <;> exact hcsel
    rw [hw23, h10] at hbrOv
    simp [hnoOv] at hbrOv
  · sym_steps! to 0x754
    -- Extract the computed `x10` and `x26` values
    sym_bind_regs rbMid
    have hw10Mid : rbMid.x10.truncate 32 = BitVec.ofNat 32 totalW := by
      simp only [rbMid, hw26, hw22]
      split <;> rename_i h <;> simp [h] at hcsel ⊢ <;> exact hcsel
    have hw26Mid : rbMid.x26.truncate 32 = if l < totalW then 0#32 else 1#32 := by
      simp only [rbMid]
      have h10' : BitVec.truncate 32
          (if BitVec.sle (BitVec.truncate 32 rb.x22) (BitVec.truncate 32 rb.x26) = true
           then BitVec.zeroExtend 64 (BitVec.truncate 32 rb.x26)
           else BitVec.zeroExtend 64 (BitVec.truncate 32 rb.x22)) = BitVec.ofNat 32 totalW := by
        rw [hw26, hw22]; split <;> rename_i h <;> simp [h] at hcsel ⊢ <;> exact hcsel
      rw [h10', hw22]
      split <;> rename_i h <;> simpa [h] using hcset
    have hcondEq := pad_ccmp_z_eq rb.x25 fl 0#32 rbMid.x26 (decide (l < totalW)) hw25
      (by simpa using hw26Mid)
    have hspMid : rbMid.sp = rb.sp := rfl
    have hx4Mid : rbMid.x4 = prefixPtr := hx4
    have hw5Mid : rbMid.x5.truncate 32 = BitVec.ofNat 32 prefLen := hw5
    have hx12Mid : rbMid.x12 = BitVec.ofNat 64 bodyLen := hx12
    have hx19Mid : rbMid.x19 = rb.x19 := rfl
    have hx20Mid : rbMid.x20 = rb.x20 := rfl
    have hx21Mid : rbMid.x21 = rb.x21 := rfl
    have hw22Mid : rbMid.x22.truncate 32 = BitVec.ofNat 32 l := hw22
    have hx24Mid : rbMid.x24 = f := hx24
    have hw25Mid : rbMid.x25.truncate 32 = fl := hw25
    have hw27Mid : rbMid.x27.truncate 32 = BitVec.ofNat 32 p := hw27
    have hx28Mid : rbMid.x28 = rb.x28 := rfl
    have hx29Mid : rbMid.x29 = rb.x29 := rfl
    have hsimdMid : SimdCalleeSavedEq rb rbMid := simdCalleeSavedEq_refl rb
    have hpsMid : rbMid.pstate.z = ((fl &&& (FLAG_LEFT_ADJ ||| FLAG_ZERO_PAD)) == 0#32 && decide (l < totalW)) := by
      simpa [rbMid] using hcondEq
    clear_value rbMid
    sym_branch hbr
    · -- `b.eq 0x9c8` taken -> leading spaces!
      have hlead : ((fl &&& (FLAG_LEFT_ADJ ||| FLAG_ZERO_PAD)) == 0#32 && decide (l < totalW)) = true := by
        unfold ConditionHolds at hbr; rw [hpsMid] at hbr; exact hbr
      have hlt : l < totalW := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hlead; exact hlead.2
      have h0le : 0 ≤ (BitVec.ofNat 32 l).toInt := by rw [bv32_ofNat_toInt (by omega)]; omega
      have hltInt : (BitVec.ofNat 32 l).toInt < (BitVec.ofNat 32 totalW).toInt := by
        rw [bv32_ofNat_toInt (by omega), bv32_ofNat_toInt htotalBound]; omega
      unfold printfCoreScratch
      rw [split_uninit_8_4 (rb.sp + 0x70#64), split_uninit_28_4_8_16 (rb.sp + 0x94#64)]
      rw [← hspMid]
      have hspAlignMid : rbMid.sp.toNat % 16 = 0 := hspMid.symm ▸ hspAlign
      sym_steps to 0x9e8
      have hven : pl.veneerAt printf_coreAtom.id 0x9e8 = none :=
        veneer_none_at hPl 0x9e8 (by decide)
      have hdiff := bv32_diff_toNat (by omega : l ≤ totalW) htotalBound
      have hpad := sink.pad_ok 0x20#8 (BitVec.ofNat 32 totalW) (BitVec.ofNat 32 l) flags acc
        (by rw [hdiff]; exact houtBd)
      unfold padPart0Addr at hpad
      sym_call hpad
      sym_steps to 0x758
      sym_bind_regs rb2
      have hsimd2 : SimdCalleeSavedEq rb rb2 :=
        simdCalleeSavedEq_trans hsimdMid
          ⟨hcs.d8_eq, hcs.d9_eq, hcs.d10_eq, hcs.d11_eq, hcs.d12_eq, hcs.d13_eq, hcs.d14_eq, hcs.d15_eq⟩
      have hcont' := hcont rb2 hspMid (by simp [rb2, hx4Mid]) (by simp [rb2, hw5Mid])
        (by simp [rb2, hx12Mid]) hx19Mid hx20Mid hx21Mid hw22Mid hx24Mid hw25Mid hw26Mid hw27Mid
        hx28Mid hx29Mid
        (by simp only [rb2]; rw [show (BitVec.zeroExtend 64 (BitVec.truncate 32 rbMid.x10)).truncate 32 =
              rbMid.x10.truncate 32 by bv_solve, hw10Mid]) hsimd2
      simp only [totalW, hlead, ↓reduceIte] at hcont'
      rw [hdiff] at *
      rw [hspMid] at *
      exact reaches_pre (by sep_perm)
        (reaches_bupd_sub
          (R := ctx ∗ regsOwn rb2 ∗ CodeAtomLoaded printf_coreAtom pl ∗
                ptsTo f .full (AsmCore.leBytes32 flags) ∗
                sink.rest (acc ++ List.replicate (totalW - l) 0x20#8) ∗ StackBelow rb.sp rem ∗ R)
          (reclaim_scratch_phase1 rb.sp (BitVec.truncate 32 rbMid.x10) rbMid.x12
            (BitVec.truncate 32 rbMid.x5) rbMid.x4)
          (reaches_pre (by sep_cancel) hcont'))
    · -- Not taken: no leading spaces
      have hnot : ((fl &&& (FLAG_LEFT_ADJ ||| FLAG_ZERO_PAD)) == 0#32 && decide (l < totalW)) = false := by
        unfold ConditionHolds at hbr; rw [hpsMid] at hbr; exact hbr
      have hcont' := hcont rbMid hspMid hx4Mid hw5Mid hx12Mid hx19Mid hx20Mid hx21Mid hw22Mid hx24Mid
        hw25Mid hw26Mid hw27Mid hx28Mid hx29Mid hw10Mid hsimdMid
      simp only [totalW, hnot, Bool.false_eq_true, ↓reduceIte, List.append_nil] at hcont'
      exact reaches_pre (by sep_cancel) hcont'

/-! ## 8. Composed Padded Output Tail (`+072c` and `+0728` → `+009c`) -/

/-- Complete 6-phase padded output tail starting at `+072c` (with `w22 = prefixBs.length + p`). -/
theorem printfCore_paddedTail_at_72c_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    {f prefixPtr bodyPtr : BitVec 64} {dqPref dqBody : Dfrac}
    {prefixBs bodyBs : List (BitVec 8)}
    (hctx : ctx ⊢ printfCoreAtomsCtx pl)
    (hPl : PrintfCoreAtomsPlacement pl)
    (sink : PrintfOutSinkBounded onExit pl ctx (padPart0Addr pl) f)
    {rb : MachineRegs} {rem : Nat}
    {fl flags : BitVec 32} {w p cnt : Nat} {acc : List (BitVec 8)}
    (hrem : max sink.fwritexStk sink.padStk ≤ rem)
    (hspAlign : rb.sp.toNat % 16 = 0)
    (hx24 : rb.x24 = f)
    (hx4 : rb.x4 = prefixPtr)
    (hw5 : rb.x5.truncate 32 = BitVec.ofNat 32 prefixBs.length)
    (hx28 : rb.x28 = bodyPtr)
    (hx12 : rb.x12 = BitVec.ofNat 64 bodyBs.length)
    (hw27 : rb.x27.truncate 32 = BitVec.ofNat 32 p)
    (hw25 : rb.x25.truncate 32 = fl)
    (hw26 : rb.x26.truncate 32 = BitVec.ofNat 32 w)
    (hw22 : rb.x22.truncate 32 = BitVec.ofNat 32 (prefixBs.length + p))
    (hw23 : rb.x23.truncate 32 = BitVec.ofNat 32 (0x7fffffff - cnt))
    (hbodyLe : bodyBs.length ≤ p)
    (hwBound : w < 2 ^ 31)
    (hlBound : prefixBs.length + p < 2 ^ 31)
    (hcntRoom : cnt + max w (prefixBs.length + p) ≤ 0x7fffffff)
    (hnoErr : (flags &&& 0x20#32) = 0#32)
    (houtBd : outBoundOk sink.outBound (acc.length + max w (prefixBs.length + p)))
    (hcont : ∀ rb' : MachineRegs,
      let out := formatPaddedOutput fl (BitVec.ofNat 32 w) (BitVec.ofNat 32 p) prefixBs bodyBs
      rb'.sp = rb.sp →
      rb'.x19 = rb.x19 →
      rb'.x20 = rb.x20 →
      rb'.x21 = rb.x21 →
      rb'.x24 = f →
      rb'.x29 = rb.x29 →
      rb'.x10.truncate 32 = BitVec.ofNat 32 (max w (prefixBs.length + p)) →
      SimdCalleeSavedEq rb rb' →
      Reaches onExit (printfCoreAddr pl + 0x9c#64)
        (ctx ∗ regsOwn rb' ∗ printfCoreScratch rb.sp ∗
         ptsTo prefixPtr dqPref prefixBs ∗ ptsTo bodyPtr dqBody bodyBs ∗
         ptsTo f .full (AsmCore.leBytes32 flags) ∗ sink.rest (acc ++ out) ∗
         StackBelow rb.sp rem ∗ R)
        post) :
    Reaches onExit (printfCoreAddr pl + 0x72c#64)
      (ctx ∗ regsOwn rb ∗ printfCoreScratch rb.sp ∗
       ptsTo prefixPtr dqPref prefixBs ∗ ptsTo bodyPtr dqBody bodyBs ∗
       ptsTo f .full (AsmCore.leBytes32 flags) ∗ sink.rest acc ∗
       StackBelow rb.sp rem ∗ R)
      post := by
  have hremPad : sink.padStk ≤ rem := Nat.le_trans (Nat.le_max_right _ _) hrem
  have hremFw  : sink.fwritexStk ≤ rem := Nat.le_trans (Nat.le_max_left _ _) hrem
  let l := prefixBs.length + p
  let totalW := max w l
  have hpadDisj :
      (fl &&& (FLAG_LEFT_ADJ ||| FLAG_ZERO_PAD) == 0#32) = true →
        (fl &&& (FLAG_LEFT_ADJ ||| FLAG_ZERO_PAD) == FLAG_ZERO_PAD) = false ∧
        (fl &&& (FLAG_LEFT_ADJ ||| FLAG_ZERO_PAD) == FLAG_LEFT_ADJ) = false := by
    intro h0; have heq := beq_iff_eq.mp h0; rw [heq]; decide
  have hpadDisjZ :
      (fl &&& (FLAG_LEFT_ADJ ||| FLAG_ZERO_PAD) == FLAG_ZERO_PAD) = true →
        (fl &&& (FLAG_LEFT_ADJ ||| FLAG_ZERO_PAD) == 0#32) = false ∧
        (fl &&& (FLAG_LEFT_ADJ ||| FLAG_ZERO_PAD) == FLAG_LEFT_ADJ) = false := by
    intro h0; have heq := beq_iff_eq.mp h0; rw [heq]; decide
  have hpadDisjL :
      (fl &&& (FLAG_LEFT_ADJ ||| FLAG_ZERO_PAD) == FLAG_LEFT_ADJ) = true →
        (fl &&& (FLAG_LEFT_ADJ ||| FLAG_ZERO_PAD) == 0#32) = false ∧
        (fl &&& (FLAG_LEFT_ADJ ||| FLAG_ZERO_PAD) == FLAG_ZERO_PAD) = false := by
    intro h0; have heq := beq_iff_eq.mp h0; rw [heq]; decide
  have hbd1 : outBoundOk sink.outBound (acc.length + (totalW - l)) :=
    outBoundOk_mono (by omega) houtBd
  have hbd2 : outBoundOk sink.outBound
      ((acc ++ (if (fl &&& (FLAG_LEFT_ADJ ||| FLAG_ZERO_PAD)) == 0#32 && decide (l < totalW)
                then List.replicate (totalW - l) 0x20#8 else [])).length + prefixBs.length) := by
    refine outBoundOk_mono ?_ houtBd
    simp only [List.length_append]
    split <;> simp only [List.length_nil, List.length_replicate] <;> omega
  have hbd3 : ((fl &&& (FLAG_LEFT_ADJ ||| FLAG_ZERO_PAD)) == FLAG_ZERO_PAD && decide (l < totalW)) = true →
      outBoundOk sink.outBound
        ((acc ++ (if (fl &&& (FLAG_LEFT_ADJ ||| FLAG_ZERO_PAD)) == 0#32 && decide (l < totalW)
                  then List.replicate (totalW - l) 0x20#8 else []) ++ prefixBs).length + (totalW - l)) := by
    intro hZ
    have hZ0 := (Bool.and_eq_true _ _).mp hZ
    have hno0 := (hpadDisjZ hZ0.1).1
    refine outBoundOk_mono ?_ houtBd
    simp only [hno0, Bool.false_and, Bool.false_eq_true, ↓reduceIte, List.length_append, List.length_nil]
    omega
  have hbd4 : outBoundOk sink.outBound
      ((acc ++ (if (fl &&& (FLAG_LEFT_ADJ ||| FLAG_ZERO_PAD)) == 0#32 && decide (l < totalW)
                then List.replicate (totalW - l) 0x20#8 else []) ++ prefixBs ++
        (if (fl &&& (FLAG_LEFT_ADJ ||| FLAG_ZERO_PAD)) == FLAG_ZERO_PAD && decide (l < totalW)
         then List.replicate (totalW - l) 0x30#8 else [])).length + (p - bodyBs.length)) := by
    refine outBoundOk_mono ?_ houtBd
    simp only [List.length_append]
    by_cases h0 : (fl &&& (FLAG_LEFT_ADJ ||| FLAG_ZERO_PAD) == 0#32) = true
    · have hnoZ := (hpadDisj h0).1
      simp only [h0, hnoZ, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte, List.length_nil]
      split <;> simp only [List.length_nil, List.length_replicate] <;> omega
    · simp only [Bool.not_eq_true] at h0
      simp only [h0, Bool.false_and, Bool.false_eq_true, ↓reduceIte, List.length_nil]
      split <;> simp only [List.length_nil, List.length_replicate] <;> omega
  have hbd5 : outBoundOk sink.outBound
      ((acc ++ (if (fl &&& (FLAG_LEFT_ADJ ||| FLAG_ZERO_PAD)) == 0#32 && decide (l < totalW)
                then List.replicate (totalW - l) 0x20#8 else []) ++ prefixBs ++
        (if (fl &&& (FLAG_LEFT_ADJ ||| FLAG_ZERO_PAD)) == FLAG_ZERO_PAD && decide (l < totalW)
         then List.replicate (totalW - l) 0x30#8 else []) ++
        (if bodyBs.length < p then List.replicate (p - bodyBs.length) 0x30#8 else [])).length + bodyBs.length) := by
    refine outBoundOk_mono ?_ houtBd
    simp only [List.length_append]
    by_cases h0 : (fl &&& (FLAG_LEFT_ADJ ||| FLAG_ZERO_PAD) == 0#32) = true
    · have hnoZ := (hpadDisj h0).1
      simp only [h0, hnoZ, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte, List.length_nil]
      split <;> split <;> simp only [List.length_nil, List.length_replicate] <;> omega
    · simp only [Bool.not_eq_true] at h0
      simp only [h0, Bool.false_and, Bool.false_eq_true, ↓reduceIte, List.length_nil]
      split <;> split <;> simp only [List.length_nil, List.length_replicate] <;> omega
  have hbd6 : ((fl &&& (FLAG_LEFT_ADJ ||| FLAG_ZERO_PAD)) == FLAG_LEFT_ADJ && decide (l < totalW)) = true →
      outBoundOk sink.outBound
        ((acc ++ (if (fl &&& (FLAG_LEFT_ADJ ||| FLAG_ZERO_PAD)) == 0#32 && decide (l < totalW)
                  then List.replicate (totalW - l) 0x20#8 else []) ++ prefixBs ++
          (if (fl &&& (FLAG_LEFT_ADJ ||| FLAG_ZERO_PAD)) == FLAG_ZERO_PAD && decide (l < totalW)
           then List.replicate (totalW - l) 0x30#8 else []) ++
          (if bodyBs.length < p then List.replicate (p - bodyBs.length) 0x30#8 else []) ++ bodyBs).length +
          (totalW - l)) := by
    intro hL
    have hL0 := (Bool.and_eq_true _ _).mp hL
    have ⟨hno0, hnoZ⟩ := hpadDisjL hL0.1
    refine outBoundOk_mono ?_ houtBd
    simp only [hno0, hnoZ, Bool.false_and, Bool.false_eq_true, ↓reduceIte, List.length_append, List.length_nil]
    split <;> simp only [List.length_nil, List.length_replicate] <;> omega
  refine reaches_pre ?_
    (phase1_leadSpace_ok (R := ptsTo prefixPtr dqPref prefixBs ∗ ptsTo bodyPtr dqBody bodyBs ∗ R)
      (acc := acc) hctx hPl sink hremPad hspAlign hx24 hx4 hw5 hx12 hw27 hw25 hw26 hw22 hw23
      hwBound hlBound hcntRoom hnoErr hbd1 ?_)
  · sep_perm
  intro rb1; dsimp only; intro hsp1 hx4_1 hw5_1 hx12_1 hx19_1 hx20_1 hx21_1 hw22_1 hx24_1 hw25_1 hw26_1 hw27_1
    hx28_1 hx29_1 hw10_1 hsimd1
  refine reaches_pre ?_
    (phase2_prefixWrite_ok (R := ptsTo bodyPtr dqBody bodyBs ∗ R) (dqPref := dqPref)
      (acc := acc ++ (if (fl &&& (FLAG_LEFT_ADJ ||| FLAG_ZERO_PAD)) == 0#32 && decide (l < totalW)
                      then List.replicate (totalW - l) 0x20#8 else []))
      hctx hPl sink hremFw (hsp1.symm ▸ hspAlign) hx24_1 hx4_1 hw5_1 hx12_1
      hw27_1 hw25_1 hw22_1 hw10_1 hw26_1 (by omega) hnoErr hbd2 ?_)
  · rw [hsp1]; sep_perm
  intro rb2 hsp2 hx12_2 hx19_2 hx20_2 hx21_2 hw22_2 hx24_2 hw25_2 hw26_2 hw27_2 hx28_2 hx29_2
    hw10_2 hsimd2
  refine reaches_pre ?_
    (phase3_leadZero_ok (R := ptsTo prefixPtr dqPref prefixBs ∗ ptsTo bodyPtr dqBody bodyBs ∗ R)
      (acc := acc ++ (if (fl &&& (FLAG_LEFT_ADJ ||| FLAG_ZERO_PAD)) == 0#32 && decide (l < totalW)
                      then List.replicate (totalW - l) 0x20#8 else []) ++ prefixBs)
      hctx hPl sink hremPad ((hsp2.trans hsp1).symm ▸ hspAlign) hx24_2 hx12_2
      hw27_2 hw25_2 hw22_2 hw10_2 hw26_2 (Nat.le_max_right w l) (by omega) hnoErr hbd3 ?_)
  · rw [hsp2]; sep_perm
  intro rb3 hsp3 hx12_3 hx19_3 hx20_3 hx21_3 hw22_3 hx24_3 hw25_3 hw26_3 hw27_3 hx28_3 hx29_3
    hw10_3 hsimd3
  refine reaches_pre ?_
    (phase4_precZero_ok (R := ptsTo prefixPtr dqPref prefixBs ∗ ptsTo bodyPtr dqBody bodyBs ∗ R)
      (acc := acc ++ (if (fl &&& (FLAG_LEFT_ADJ ||| FLAG_ZERO_PAD)) == 0#32 && decide (l < totalW)
                      then List.replicate (totalW - l) 0x20#8 else []) ++ prefixBs ++
              (if (fl &&& (FLAG_LEFT_ADJ ||| FLAG_ZERO_PAD)) == FLAG_ZERO_PAD && decide (l < totalW)
               then List.replicate (totalW - l) 0x30#8 else []))
      hctx hPl sink hremPad ((hsp3.trans (hsp2.trans hsp1)).symm ▸ hspAlign)
      hx24_3 hx12_3 hw27_3 hw25_3 hw22_3 hw10_3 hw26_3 hbodyLe (by omega) hnoErr hbd4 ?_)
  · rw [hsp3]; sep_perm
  intro rb4 hsp4 hx12_4 hx19_4 hx20_4 hx21_4 hw22_4 hx24_4 hw25_4 hw26_4 hx28_4 hx29_4 hw10_4 hsimd4
  refine reaches_pre ?_
    (phase5_bodyWrite_ok (R := ptsTo prefixPtr dqPref prefixBs ∗ R) (dqBody := dqBody)
      (acc := acc ++ (if (fl &&& (FLAG_LEFT_ADJ ||| FLAG_ZERO_PAD)) == 0#32 && decide (l < totalW)
                      then List.replicate (totalW - l) 0x20#8 else []) ++ prefixBs ++
              (if (fl &&& (FLAG_LEFT_ADJ ||| FLAG_ZERO_PAD)) == FLAG_ZERO_PAD && decide (l < totalW)
               then List.replicate (totalW - l) 0x30#8 else []) ++
              (if bodyBs.length < p then List.replicate (p - bodyBs.length) 0x30#8 else []))
      hctx hPl sink hremFw
      ((hsp4.trans (hsp3.trans (hsp2.trans hsp1))).symm ▸ hspAlign)
      hx24_4 (hx28_4.trans (hx28_3.trans (hx28_2.trans (hx28_1.trans hx28)))) hx12_4
      hw25_4 hw22_4 hw10_4 hw26_4 (by omega) hnoErr hbd5 ?_)
  · rw [hsp4]; sep_perm
  intro rb5 hsp5 hx19_5 hx20_5 hx21_5 hw22_5 hx24_5 hw25_5 hw26_5 hx28_5 hx29_5 hw10_5 hsimd5
  refine reaches_pre ?_
    (phase6_trailSpace_ok (R := ptsTo prefixPtr dqPref prefixBs ∗ ptsTo bodyPtr dqBody bodyBs ∗ R)
      (acc := acc ++ (if (fl &&& (FLAG_LEFT_ADJ ||| FLAG_ZERO_PAD)) == 0#32 && decide (l < totalW)
                      then List.replicate (totalW - l) 0x20#8 else []) ++ prefixBs ++
              (if (fl &&& (FLAG_LEFT_ADJ ||| FLAG_ZERO_PAD)) == FLAG_ZERO_PAD && decide (l < totalW)
               then List.replicate (totalW - l) 0x30#8 else []) ++
              (if bodyBs.length < p then List.replicate (p - bodyBs.length) 0x30#8 else []) ++ bodyBs)
      hctx hPl sink hremPad
      ((hsp5.trans (hsp4.trans (hsp3.trans (hsp2.trans hsp1)))).symm ▸ hspAlign)
      hx24_5 hw25_5 hw22_5 hw10_5 hw26_5 (Nat.le_max_right w l) (by omega) hnoErr hbd6 ?_)
  · rw [hsp5]; sep_perm
  intro rb6 hsp6 hx19_6 hx20_6 hx21_6 hx24_6 hx29_6 hw10_6 hsimd6
  have hspAll : rb6.sp = rb.sp :=
    hsp6.trans (hsp5.trans (hsp4.trans (hsp3.trans (hsp2.trans hsp1))))
  have hsimdAll : SimdCalleeSavedEq rb rb6 :=
    simdCalleeSavedEq_trans hsimd1
      (simdCalleeSavedEq_trans hsimd2
        (simdCalleeSavedEq_trans hsimd3
          (simdCalleeSavedEq_trans hsimd4
            (simdCalleeSavedEq_trans hsimd5 hsimd6))))
  have houtEq : acc ++
      (if (fl &&& (FLAG_LEFT_ADJ ||| FLAG_ZERO_PAD)) == 0#32 && decide (l < totalW)
       then List.replicate (totalW - l) 0x20#8 else []) ++
      prefixBs ++
      (if (fl &&& (FLAG_LEFT_ADJ ||| FLAG_ZERO_PAD)) == FLAG_ZERO_PAD && decide (l < totalW)
       then List.replicate (totalW - l) 0x30#8 else []) ++
      (if bodyBs.length < p then List.replicate (p - bodyBs.length) 0x30#8 else []) ++
      bodyBs ++
      (if (fl &&& (FLAG_LEFT_ADJ ||| FLAG_ZERO_PAD)) == FLAG_LEFT_ADJ && decide (l < totalW)
       then List.replicate (totalW - l) 0x20#8 else []) =
      acc ++ formatPaddedOutput fl (BitVec.ofNat 32 w) (BitVec.ofNat 32 p) prefixBs bodyBs := by
    unfold formatPaddedOutput
    have hwNat : (BitVec.ofNat 32 w).toNat = w := by simp; omega
    have hpNat : (BitVec.ofNat 32 p).toNat = p := by simp; omega
    simp only [hwNat, hpNat, l, totalW, List.append_assoc]
  have hcont' := hcont rb6 hspAll
    (hx19_6.trans (hx19_5.trans (hx19_4.trans (hx19_3.trans (hx19_2.trans hx19_1)))))
    (hx20_6.trans (hx20_5.trans (hx20_4.trans (hx20_3.trans (hx20_2.trans hx20_1)))))
    (hx21_6.trans (hx21_5.trans (hx21_4.trans (hx21_3.trans (hx21_2.trans hx21_1)))))
    hx24_6
    (hx29_6.trans (hx29_5.trans (hx29_4.trans (hx29_3.trans (hx29_2.trans hx29_1)))))
    hw10_6 hsimdAll
  rw [← houtEq] at hcont'
  rw [hsp1, hsp2, hsp3, hsp4, hsp5] at *
  exact reaches_pre (by sep_perm) hcont'

/-- Complete 6-phase padded output tail starting at `+0728` (`add w22, w5, w27` then `+072c`). -/
theorem printfCore_paddedTail_at_728_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    {f prefixPtr bodyPtr : BitVec 64} {dqPref dqBody : Dfrac}
    {prefixBs bodyBs : List (BitVec 8)}
    (hctx : ctx ⊢ printfCoreAtomsCtx pl)
    (hPl : PrintfCoreAtomsPlacement pl)
    (sink : PrintfOutSinkBounded onExit pl ctx (padPart0Addr pl) f)
    {rb : MachineRegs} {rem : Nat}
    {fl flags : BitVec 32} {w p cnt : Nat} {acc : List (BitVec 8)}
    (hrem : max sink.fwritexStk sink.padStk ≤ rem)
    (hspAlign : rb.sp.toNat % 16 = 0)
    (hx24 : rb.x24 = f)
    (hx4 : rb.x4 = prefixPtr)
    (hw5 : rb.x5.truncate 32 = BitVec.ofNat 32 prefixBs.length)
    (hx28 : rb.x28 = bodyPtr)
    (hx12 : rb.x12 = BitVec.ofNat 64 bodyBs.length)
    (hw27 : rb.x27.truncate 32 = BitVec.ofNat 32 p)
    (hw25 : rb.x25.truncate 32 = fl)
    (hw26 : rb.x26.truncate 32 = BitVec.ofNat 32 w)
    (hw23 : rb.x23.truncate 32 = BitVec.ofNat 32 (0x7fffffff - cnt))
    (hbodyLe : bodyBs.length ≤ p)
    (hwBound : w < 2 ^ 31)
    (hlBound : prefixBs.length + p < 2 ^ 31)
    (hcntRoom : cnt + max w (prefixBs.length + p) ≤ 0x7fffffff)
    (hnoErr : (flags &&& 0x20#32) = 0#32)
    (houtBd : outBoundOk sink.outBound (acc.length + max w (prefixBs.length + p)))
    (hcont : ∀ rb' : MachineRegs,
      let out := formatPaddedOutput fl (BitVec.ofNat 32 w) (BitVec.ofNat 32 p) prefixBs bodyBs
      rb'.sp = rb.sp →
      rb'.x19 = rb.x19 →
      rb'.x20 = rb.x20 →
      rb'.x21 = rb.x21 →
      rb'.x24 = f →
      rb'.x29 = rb.x29 →
      rb'.x10.truncate 32 = BitVec.ofNat 32 (max w (prefixBs.length + p)) →
      SimdCalleeSavedEq rb rb' →
      Reaches onExit (printfCoreAddr pl + 0x9c#64)
        (ctx ∗ regsOwn rb' ∗ printfCoreScratch rb.sp ∗
         ptsTo prefixPtr dqPref prefixBs ∗ ptsTo bodyPtr dqBody bodyBs ∗
         ptsTo f .full (AsmCore.leBytes32 flags) ∗ sink.rest (acc ++ out) ∗
         StackBelow rb.sp rem ∗ R)
        post) :
    Reaches onExit (printfCoreAddr pl + 0x728#64)
      (ctx ∗ regsOwn rb ∗ printfCoreScratch rb.sp ∗
       ptsTo prefixPtr dqPref prefixBs ∗ ptsTo bodyPtr dqBody bodyBs ∗
       ptsTo f .full (AsmCore.leBytes32 flags) ∗ sink.rest acc ∗
       StackBelow rb.sp rem ∗ R)
      post := by
  have hcode : ctx ⊢ CodeAtomLoaded printf_coreAtom pl :=
    Entails.trans hctx (by unfold printfCoreAtomsCtx; sep_cancel)
  unfold printfCoreAddr
  refine reaches_pre (Entails.trans (sepConj_mono (pers_extract hcode) (Entails.refl _)) (by sep_perm)) ?_
  sym_steps to 0x72c
  sym_bind_regs rb1
  have hw22_1 : rb1.x22.truncate 32 = BitVec.ofNat 32 (prefixBs.length + p) := by
    simp only [rb1, hw5, hw27]
    have htr : ∀ x : BitVec 32, (x.zeroExtend 64).truncate 32 = x := fun x => by bv_solve
    rw [htr]; apply BitVec.eq_of_toNat_eq; simp
  exact reaches_pre (by sep_cancel)
    (printfCore_paddedTail_at_72c_ok (rb := rb1) hctx hPl sink hrem hspAlign hx24 hx4 hw5 hx28 hx12 hw27 hw25
      hw26 hw22_1 hw23 hbodyLe hwBound hlBound hcntRoom hnoErr houtBd hcont)

end VerifiedLibraries.MuslRust.PrintfEngine
