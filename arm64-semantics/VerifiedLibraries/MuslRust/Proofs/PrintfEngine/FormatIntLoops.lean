/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.MuslRust.Proofs.PrintfEngine.IntTail
public import VerifiedLibraries.MuslRust.Proofs.PrintfEngine.ParsePrecContract

/-!
# Jump-Table Dispatch & Backward Digit Loops (`PrintfEngine.FormatIntLoops`)

- **Layer / Role**: Untrusted machine-code proof (`Role::Proof`, zero TCB cost).
- **Purpose**: Proves:
  1. `printfCore_dispatch_ok` (`+043c..+0488` → `printfCoreAddr pl + printfCoreJumpOffset t`).
  2. Backward digit-formatting loops on `buf[32]` (`[sp+0xc0..0xe0)`): `fmt_x_loop_ok`,
     `fmt_o_loop_ok`, `fmt_u_loop_ok`.
  3. Shared `buf[32]` reclaim and magic-constant lemmas used by `FormatIntArms`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.MuslRust.PrintfEngine

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VerifiedLibraries.MuslRust

/-! ## 1. Pure BitVec & Buffer Reclaim Helpers -/

theorem reclaim_buf32_ok (sp : BitVec 64) (bodyBs : List (BitVec 8))
    (hlen : bodyBs.length ≤ 32) :
    ptsToUninit (sp + 0xc0#64) (32 - bodyBs.length) ∗
    ptsTo (sp + 0xe0#64 - BitVec.ofNat 64 bodyBs.length) .full bodyBs ⊢
      |==> ptsToUninit (sp + 0xc0#64) 32 := by
  have h1 : ptsToUninit (sp + 0xc0#64) (32 - bodyBs.length) ⊢
      |==> ptsToUninit (sp + 0xc0#64) (32 - bodyBs.length) := bupd_intro _
  have h2 := ptsTo_reclaim_len (a := sp + 0xe0#64 - BitVec.ofNat 64 bodyBs.length)
    (bs := bodyBs) (len := bodyBs.length) rfl
  refine Entails.trans (sepConj_mono h1 h2) (Entails.trans (bupd_sepConj _ _) (bupd_mono ?_))
  have haddr : sp + 0xc0#64 + BitVec.ofNat 64 (32 - bodyBs.length) =
      sp + 0xe0#64 - BitVec.ofNat 64 bodyBs.length := by
    have h32 : (32 - bodyBs.length) + bodyBs.length = 32 := by omega
    have hadd : BitVec.ofNat 64 (32 - bodyBs.length) + BitVec.ofNat 64 bodyBs.length = 32#64 := by
      rw [← BitVec.ofNat_add, h32]
    bv_solve
  rw [ptsToUninit_merge_eq (tot := 32) haddr (by omega) (by omega)]; exact Entails.refl _

private theorem buf32_step_addr (sp : BitVec 64) (k : Nat) (hk : k < 32) :
    sp + 0xc0#64 + BitVec.ofNat 64 (31 - k) = sp + 0xe0#64 - BitVec.ofNat 64 k - 1#64 := by
  have h31 : (31 - k) + k = 31 := by omega
  have hadd : BitVec.ofNat 64 (31 - k) + BitVec.ofNat 64 k = 31#64 := by
    rw [← BitVec.ofNat_add, h31]
  bv_solve

private theorem buf32_sub_one (sp : BitVec 64) (k : Nat) :
    sp + 0xe0#64 - BitVec.ofNat 64 k - 1#64 = sp + 0xe0#64 - BitVec.ofNat 64 (k + 1) := by
  rw [BitVec.ofNat_add]; bv_solve

private theorem buf32_merge_byte (sp : BitVec 64) (b : BitVec 8) (written : List (BitVec 8))
    (hlen : written.length ≤ 32) :
    ptsTo (sp + 0xe0#64 - BitVec.ofNat 64 (written.length + 1)) .full [b] ∗
    ptsTo (sp + 0xe0#64 - BitVec.ofNat 64 written.length) .full written =
    ptsTo (sp + 0xe0#64 - BitVec.ofNat 64 (written.length + 1)) .full (b :: written) := by
  have hcons : b :: written = [b] ++ written := rfl
  rw [hcons, ptsTo_append (by simp; omega)]
  have ha : sp + 0xe0#64 - BitVec.ofNat 64 (written.length + 1) + BitVec.ofNat 64 1 =
      sp + 0xe0#64 - BitVec.ofNat 64 written.length := by
    rw [BitVec.ofNat_add]; bv_solve
  simp only [List.length_singleton, ha]

private theorem dispatch_adjust_eq (ps : Nat) (ch : BitVec 8) (hps : ps < 8) :
    (if (BitVec.ofNat 32 ps == 0#32) = true then ch.zeroExtend 32
     else if ((ch.zeroExtend 32 &&& 0xf#32) == 3#32) = true then
       ch.zeroExtend 32 &&& 0xffffffdf#32
     else ch.zeroExtend 32) = (adjustConvChar ps ch).zeroExtend 32 := by
  have hall : ∀ (p : Fin 8) (c : BitVec 8),
      (if (BitVec.ofNat 32 p.val == 0#32) = true then c.zeroExtend 32
       else if ((c.zeroExtend 32 &&& 0xf#32) == 3#32) = true then
         c.zeroExtend 32 &&& 0xffffffdf#32
       else c.zeroExtend 32) = (adjustConvChar p.val c).zeroExtend 32 := by
    decide +kernel
  exact hall ⟨ps, hps⟩ ch

private theorem dispatch_norm_flags_eq (fl : BitVec 32) :
    (if ((BitVec.zeroExtend 64 fl &&& 0x2000#64) == 0#64) = false
     then fl &&& 0xfffeffff#32 else fl) = normalizeFlags fl := by
  unfold normalizeFlags FLAG_LEFT_ADJ FLAG_ZERO_PAD; bv_solve

private theorem hex_digit_or_trunc8 (d lcMask : BitVec 8) :
    BitVec.truncate 8 (BitVec.zeroExtend 64 (lcMask.zeroExtend 32 ||| d.zeroExtend 32)) = d ||| lcMask := by
  bv_solve

private theorem norm_flags_step_eq (x : BitVec 64) (fl : BitVec 32) (h : x.truncate 32 = fl) :
    BitVec.truncate 32
      (if (x &&& 8192#64 != 0#64) = true then
        BitVec.zeroExtend 64
          (BitVec.truncate 32 (BitVec.zeroExtend 64 (x.truncate 32) &&& 18446462598732775423#64))
      else BitVec.zeroExtend 64 (x.truncate 32)) = normalizeFlags fl := by
  rw [h]; unfold normalizeFlags FLAG_LEFT_ADJ FLAG_ZERO_PAD
  have hcond : (x &&& 8192#64 != 0#64) = ((fl &&& 8192#32) != 0#32) := by rw [← h]; bv_solve
  rw [hcond]; split <;> bv_solve

private theorem umulh_trunc64_eq (n : BitVec 64) :
    BitVec.truncate 64 ((BitVec.zeroExtend 128 n * BitVec.zeroExtend 128 0xcccccccccccccccd#64) >>> 64) =
      BitVec.ofNat 64 (n.toNat * (0xcccccccccccccccd#64).toNat / 2 ^ 64) := by
  have hnLt : n.toNat < 2 ^ 64 := n.isLt
  have hprod : n.toNat * 0xcccccccccccccccd < 2 ^ 128 := by
    have hmul := Nat.mul_lt_mul_of_lt_of_lt hnLt (by omega : 0xcccccccccccccccd < 2 ^ 64)
    have hpow : (2 ^ 64 : Nat) * 2 ^ 64 = 2 ^ 128 := by omega
    omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_mul,
    BitVec.toNat_setWidth, BitVec.toNat_setWidth, Nat.shiftRight_eq_div_pow,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : 0xcccccccccccccccd < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : n.toNat < 2 ^ 128),
    Nat.mod_eq_of_lt hprod]

private theorem oct_digit_trunc8 (v : BitVec 64) :
    BitVec.truncate 8 (BitVec.zeroExtend 64
      (BitVec.truncate 32 (BitVec.zeroExtend 64 (v.truncate 32) &&& 30064771079#64) +
        BitVec.truncate 32 48#64)) =
      BitVec.ofNat 8 (0x30 + (v &&& 7#64).toNat) := by
  have hle : (v &&& 7#64) ≤ 7#64 := by bv_solve
  rw [BitVec.le_def] at hle
  have hlt : (v &&& 7#64).toNat < 8 := by simp only [BitVec.toNat_ofNat] at hle; omega
  have h8 : BitVec.truncate 8 (BitVec.zeroExtend 64
      (BitVec.truncate 32 (BitVec.zeroExtend 64 (v.truncate 32) &&& 30064771079#64) +
        BitVec.truncate 32 48#64)) = 0x30#8 + (v.truncate 8 &&& 7#8) := by bv_solve
  have hmask : (v.truncate 8 &&& 7#8).toNat = (v &&& 7#64).toNat := by
    have : BitVec.zeroExtend 64 (v.truncate 8 &&& 7#8) = v &&& 7#64 := by bv_solve
    rw [← this, BitVec.toNat_setWidth]
    have : (v.truncate 8 &&& 7#8).toNat < 2 ^ 8 := (v.truncate 8 &&& 7#8).isLt
    exact (Nat.mod_eq_of_lt (by omega)).symm
  rw [h8]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, hmask]
  simp only [BitVec.toNat_ofNat]

theorem dec_magic_const_eq :
    ((0xcccccccccccccccd#64 : BitVec 64)) =
      ((14757395258967641292#64 : BitVec 64) &&& ~~~(BitVec.ofNat 64 65535 <<< 0) |||
       BitVec.ofNat 64 52429 <<< 0) := by bv_solve

private theorem dec_rem_digit_trunc8 (v : BitVec 64) :
    let q := BitVec.ofNat 64 (v.toNat / 10)
    BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 (v - ((q + (q <<< 2)) <<< 1)) + 0x30#32)) =
      BitVec.ofNat 8 (0x30 + v.toNat % 10) := by
  intro q
  have hv : v.toNat < 2 ^ 64 := v.isLt
  have hqNat : q.toNat = v.toNat / 10 := by
    dsimp only [q]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hq4 : (q <<< 2).toNat = 4 * (v.toNat / 10) := by
    rw [BitVec.toNat_shiftLeft, hqNat, Nat.shiftLeft_eq]; simp only [Nat.pow_succ, Nat.pow_zero]
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  have hq5 : (q + (q <<< 2)).toNat = 5 * (v.toNat / 10) := by
    rw [BitVec.toNat_add, hqNat, hq4, Nat.mod_eq_of_lt (by omega)]; omega
  have h10q : ((q + (q <<< 2)) <<< 1).toNat = 10 * (v.toNat / 10) := by
    rw [BitVec.toNat_shiftLeft, hq5, Nat.shiftLeft_eq]; simp only [Nat.pow_succ, Nat.pow_zero]
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  have hsub : (v - ((q + (q <<< 2)) <<< 1)).toNat = v.toNat % 10 := by
    rw [BitVec.toNat_sub, h10q]; omega
  have h8 : BitVec.truncate 8 (BitVec.zeroExtend 64
      (BitVec.truncate 32 (v - ((q + (q <<< 2)) <<< 1)) + 0x30#32)) =
      BitVec.truncate 8 (v - ((q + (q <<< 2)) <<< 1)) + 0x30#8 := by bv_solve
  rw [h8]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_setWidth, hsub]
  simp only [BitVec.toNat_ofNat]
  omega

/-! ## 2. Jump-Table Dispatch (`+043c..+0488`) -/

/-- Jump-table dispatch at `+043c`: checks `f->flags` (no error), reads `fmt[endIdx - 1]`,
    adjusts `%lc`/`%ls`, clears `FLAG_ZERO_PAD` when `FLAG_LEFT_ADJ` is set, and branches
    via `vfprintf_printf_core` jump table to `printfCoreAddr pl + printfCoreJumpOffset t`. -/
theorem printfCore_dispatch_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    {f fmtPtr : BitVec 64} {dqFmt : Dfrac} {fmt : List (BitVec 8)}
    (hctx : ctx ⊢ printfCoreAtomsCtx pl)
    {rb : MachineRegs} {endIdx ps : Nat} {fl flags : BitVec 32}
    (hendPos : 0 < endIdx)
    (hendLe : endIdx ≤ fmt.length)
    (hps : ps < 8)
    (hnoErr : (flags &&& 0x20#32) = 0#32)
    (htRange :
      let t := adjustConvChar ps (fmt[endIdx - 1]'(by omega))
      0x41#8 ≤ t ∧ t ≤ 0x78#8)
    (hx19 : rb.x19 = fmtPtr + BitVec.ofNat 64 endIdx)
    (hw11 : rb.x11.truncate 32 = BitVec.ofNat 32 ps)
    (hx24 : rb.x24 = f)
    (hw25 : rb.x25.truncate 32 = fl)
    (hcont : ∀ rb' : MachineRegs,
      let t := adjustConvChar ps (fmt[endIdx - 1]'(by omega))
      rb'.sp = rb.sp →
      rb'.x4.truncate 32 = t.zeroExtend 32 →
      rb'.x11.truncate 32 = BitVec.ofNat 32 ps →
      rb'.x12 = rb.x12 →
      rb'.x19 = fmtPtr + BitVec.ofNat 64 endIdx →
      rb'.x20 = rb.x20 → rb'.x21 = rb.x21 → rb'.x22 = rb.x22 →
      rb'.x23 = rb.x23 → rb'.x24 = f →
      rb'.x25.truncate 32 = normalizeFlags fl →
      rb'.x26 = rb.x26 → rb'.x27 = rb.x27 →
      rb'.x28 = rb.x28 → rb'.x29 = rb.x29 →
      SimdCalleeSavedEq rb rb' →
      Reaches onExit (printfCoreAddr pl + printfCoreJumpOffset t)
        (ctx ∗ regsOwn rb' ∗ ptsTo fmtPtr dqFmt (fmt ++ [0#8]) ∗
         ptsTo f .full (AsmCore.leBytes32 flags) ∗ R) post) :
    Reaches onExit (printfCoreAddr pl + 0x43c#64)
      (ctx ∗ regsOwn rb ∗ ptsTo fmtPtr dqFmt (fmt ++ [0#8]) ∗
       ptsTo f .full (AsmCore.leBytes32 flags) ∗ R)
      post := by
  have hcode : ctx ⊢ CodeAtomLoaded printf_coreAtom pl :=
    Entails.trans hctx (by unfold printfCoreAtomsCtx; sep_cancel)
  let ch := fmt[endIdx - 1]'(by omega)
  let t := adjustConvChar ps ch
  have htLoNat : 0x41 ≤ t.toNat := by have h1 := htRange.1; rw [BitVec.le_def] at h1; simpa using h1
  have htHiNat : t.toNat ≤ 0x78 := by have h2 := htRange.2; rw [BitVec.le_def] at h2; simpa using h2
  have htSubNat : (t.zeroExtend 32 - 0x41#32).toNat = t.toNat - 0x41 := by
    have hle : (0x41#32 : BitVec 32) ≤ t.zeroExtend 32 := by
      rw [BitVec.le_def, BitVec.toNat_setWidth]
      have htLt : t.toNat < 2 ^ 8 := t.isLt
      simp only [BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (by omega)]; omega
    rw [BitVec.toNat_sub_of_le hle, BitVec.toNat_setWidth]
    have htLt : t.toNat < 2 ^ 8 := t.isLt
    rw [Nat.mod_eq_of_lt (by omega)]
    simp only [BitVec.toNat_ofNat]
  have htIdxLt : (t.zeroExtend 32 - 0x41#32).toNat < 56 := by omega
  have htOfNat : BitVec.ofNat 8 (0x41 + (t.zeroExtend 32 - 0x41#32).toNat) = t := by
    rw [htSubNat, show 0x41 + (t.toNat - 0x41) = t.toNat by omega]
    apply BitVec.eq_of_toNat_eq; simp
  have hjtPers : ctx ⊢ ptsTo (jumpTableAddr pl + BitVec.ofNat 64 (2 * (t.zeroExtend 32 - 0x41#32).toNat))
      .discarded (AsmCore.leBytes16 (jumpTableWord (t.zeroExtend 32 - 0x41#32).toNat)) :=
    Entails.trans hctx (jumpTable_ptsTo_at pl _ htIdxLt)
  have hbit5 : flags.getLsbD 5 = false := by
    have : (flags &&& 0x20#32).getLsbD 5 = false := by rw [hnoErr]; rfl
    simpa [BitVec.getLsbD_and] using this
  have hiPrev : endIdx - 1 < (fmt ++ [0#8]).length := by simp; omega
  have hchEq : (fmt ++ [0#8])[endIdx - 1]'hiPrev = ch := List.getElem_append_left (by omega)
  have hprevAddr : rb.x19 + 0xffffffffffffffff#64 = fmtPtr + BitVec.ofNat 64 (endIdx - 1) := by
    have h1 : BitVec.ofNat 64 endIdx = BitVec.ofNat 64 (endIdx - 1) + 1#64 := by
      rw [← BitVec.ofNat_add, show endIdx - 1 + 1 = endIdx by omega]
    rw [hx19, h1]; bv_solve
  have hpersBoth : ctx ⊢ ctx ∗ CodeAtomLoaded printf_coreAtom pl ∗
      ptsTo (jumpTableAddr pl + BitVec.ofNat 64 (2 * (t.zeroExtend 32 - 0x41#32).toNat))
        .discarded (AsmCore.leBytes16 (jumpTableWord (t.zeroExtend 32 - 0x41#32).toNat)) :=
    Entails.trans (pers_extract hcode)
      (Entails.trans (sepConj_mono (pers_extract hjtPers) (Entails.refl _)) (by sep_perm))
  have hTail : ∀ rb0 : MachineRegs,
      rb0.sp = rb.sp →
      rb0.x4.truncate 32 = t.zeroExtend 32 →
      rb0.x11.truncate 32 = BitVec.ofNat 32 ps →
      rb0.x12 = rb.x12 →
      rb0.x19 = fmtPtr + BitVec.ofNat 64 endIdx →
      rb0.x20 = rb.x20 → rb0.x21 = rb.x21 → rb0.x22 = rb.x22 →
      rb0.x23 = rb.x23 → rb0.x24 = f →
      rb0.x25.truncate 32 = fl →
      rb0.x26 = rb.x26 → rb0.x27 = rb.x27 →
      rb0.x28 = rb.x28 → rb0.x29 = rb.x29 →
      SimdCalleeSavedEq rb rb0 →
      Reaches onExit (printfCoreAddr pl + 0x45c#64)
        (ctx ∗ regsOwn rb0 ∗ CodeAtomLoaded printf_coreAtom pl ∗
         ptsTo (jumpTableAddr pl + BitVec.ofNat 64 (2 * (t.zeroExtend 32 - 0x41#32).toNat))
           .discarded (AsmCore.leBytes16 (jumpTableWord (t.zeroExtend 32 - 0x41#32).toNat)) ∗
         ptsTo fmtPtr dqFmt (fmt ++ [0#8]) ∗
         ptsTo f .full (AsmCore.leBytes32 flags) ∗ R) post := by
    intro rb0 hsp0 hw4_0 hw11_0 hx12_0 hx19_0 hx20_0 hx21_0 hx22_0 hx23_0 hx24_0 hw25_0
      hx26_0 hx27_0 hx28_0 hx29_0 hsimd0
    unfold printfCoreAddr
    sym_steps to 0x470
    sym_branch hbrHi
    · exfalso
      have h65 : BitVec.truncate 32 65#64 = 0x41#32 := by decide
      have h55 : BitVec.truncate 32 55#64 = 0x37#32 := by decide
      rw [hw4_0, h65, h55] at hbrHi
      have hnotGt : ¬(0x37#32 < t.zeroExtend 32 - 0x41#32) := by
        rw [BitVec.lt_def]; simp only [BitVec.toNat_ofNat]; omega
      simp [hnotGt] at hbrHi
    · sym_steps to 0x47c
      sym_bind_regs rb1
      have hjtAddr : rb1.x1 + (BitVec.zeroExtend 64 (rb1.x0.truncate 32) <<< 1) =
          jumpTableAddr pl + BitVec.ofNat 64 (2 * (t.zeroExtend 32 - 0x41#32).toNat) := by
        have hx1 : rb1.x1 = jumpTableAddr pl := by
          dsimp only [rb1]; unfold jumpTableAddr; rfl
        have hx0 : rb1.x0.truncate 32 = t.zeroExtend 32 - 0x41#32 := by
          dsimp only [rb1]; rw [zext64_trunc32_eq, hw4_0]; rfl
        rw [hx1, hx0]
        apply congrArg (jumpTableAddr pl + ·)
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, Nat.shiftLeft_eq, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
      have hw4_1 : rb1.x4.truncate 32 = t.zeroExtend 32 := hw4_0
      have hw11_1 : rb1.x11.truncate 32 = BitVec.ofNat 32 ps := hw11_0
      have hx12_1 : rb1.x12 = rb.x12 := hx12_0
      have hx19_1 : rb1.x19 = fmtPtr + BitVec.ofNat 64 endIdx := hx19_0
      have hw25_1 : rb1.x25.truncate 32 = normalizeFlags fl := by
        dsimp only [rb1]; rw [zext64_trunc32_eq]; exact norm_flags_step_eq rb0.x25 fl hw25_0
      have hsp1 : rb1.sp = rb.sp := hsp0
      have hx20_1 : rb1.x20 = rb.x20 := hx20_0
      have hx21_1 : rb1.x21 = rb.x21 := hx21_0
      have hx22_1 : rb1.x22 = rb.x22 := hx22_0
      have hx23_1 : rb1.x23 = rb.x23 := hx23_0
      have hx24_1 : rb1.x24 = f := hx24_0
      have hx26_1 : rb1.x26 = rb.x26 := hx26_0
      have hx27_1 : rb1.x27 = rb.x27 := hx27_0
      have hx28_1 : rb1.x28 = rb.x28 := hx28_0
      have hx29_1 : rb1.x29 = rb.x29 := hx29_0
      have hsimd1 : SimdCalleeSavedEq rb rb1 := hsimd0
      clear_value rb1
      rw [← hjtAddr]
      sym_steps 4
      sym_bind_regs rb2
      have hpcEq : (pl.atomAddr printf_coreAtom.id + 0x48c#64) +
          ((jumpTableWord (t.zeroExtend 32 - 0x41#32).toNat).signExtend 64 <<< 2) =
          printfCoreAddr pl + printfCoreJumpOffset t := by
        unfold printfCoreAddr
        rw [BitVec.add_assoc, jumpTable_target_eq _ htIdxLt, htOfNat]
      have htr : (BitVec.zeroExtend 64 (jumpTableWord (t.zeroExtend 32 - 0x41#32).toNat)).truncate 16 =
          jumpTableWord (t.zeroExtend 32 - 0x41#32).toNat := by bv_solve
      rw [htr, hpcEq]
      exact reaches_pre (by sep_cancel)
        (hcont rb2 hsp1 hw4_1 hw11_1 hx12_1 hx19_1 hx20_1 hx21_1 hx22_1 hx23_1 hx24_1 hw25_1
          hx26_1 hx27_1 hx28_1 hx29_1 hsimd1)
  unfold printfCoreAddr
  refine reaches_pre (Entails.trans (sepConj_mono hpersBoth (Entails.refl _)) (by sep_perm)) ?_
  rw [← hx24]
  sym_steps to 0x440
  rw [hx24]
  sym_branch hbrErr
  · exfalso
    have hze : (BitVec.zeroExtend 64 flags).getLsbD 5 = flags.getLsbD 5 := by bv_solve
    rw [hze, hbit5] at hbrErr; cases hbrErr
  · rw [fmt_byte_eq hiPrev, hchEq, ← hprevAddr]
    sym_steps to 0x448
    rw [hprevAddr]
    sym_branch hbrPs0
    · sym_bind_regs rb0
      have hw4_0 : rb0.x4.truncate 32 = t.zeroExtend 32 := by
        dsimp only [rb0, t]
        have hps0 : (BitVec.ofNat 32 ps == 0#32) = true := by rw [← hw11]; exact hbrPs0
        have := dispatch_adjust_eq ps ch hps
        rw [hps0] at this; simp only [↓reduceIte] at this; rw [← this]; bv_solve
      refine reaches_pre ?_
        (hTail rb0 rfl hw4_0 hw11 rfl hx19 rfl rfl rfl rfl rfl hw25 rfl rfl rfl rfl (simdCalleeSavedEq_refl rb))
      rw [fmt_byte_eq hiPrev, hchEq]; sep_perm
    · sym_steps to 0x45c
      sym_bind_regs rb0
      have hw4_0 : rb0.x4.truncate 32 = t.zeroExtend 32 := by
        dsimp only [rb0, t]
        have hpsNe : (BitVec.ofNat 32 ps == 0#32) = false := by rw [← hw11]; exact hbrPs0
        have := dispatch_adjust_eq ps ch hps
        rw [hpsNe] at this; simp only [Bool.false_eq_true, ↓reduceIte] at this
        rw [← this]; bv_solve
      refine reaches_pre ?_
        (hTail rb0 rfl hw4_0 hw11 rfl hx19 rfl rfl rfl rfl rfl hw25 rfl rfl rfl rfl (simdCalleeSavedEq_refl rb))
      rw [fmt_byte_eq hiPrev, hchEq]; sep_perm

/-! ## 3. Backward Digit Loops on `buf[32]` (`fmt_x`, `fmt_o`, `fmt_u`) -/

/-- Hexadecimal digit loop (`+05a4` → `+05a8`): writes `fmtHexDigits n lcMask` right-to-left
    into `buf[32]` (`[sp + 0xc0 .. sp + 0xe0)`). -/
theorem fmt_x_loop_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    (hctx : ctx ⊢ printfCoreAtomsCtx pl)
    {lcMask : BitVec 8} :
    ∀ (fuel : Nat) (n : BitVec 64) (written : List (BitVec 8)) (rb : MachineRegs),
      n.toNat < 16 ^ fuel →
      fuel + written.length ≤ 32 →
      rb.x0 = n →
      rb.x2 = xdigitsTableAddr pl →
      rb.x5.truncate 32 = lcMask.zeroExtend 32 →
      rb.x28 = rb.sp + 0xe0#64 - BitVec.ofNat 64 written.length →
      (∀ rb' : MachineRegs,
        let outBs := fmtHexDigits n lcMask ++ written
        rb'.sp = rb.sp →
        rb'.x4 = rb.x4 → rb'.x10 = rb.x10 → rb'.x12 = rb.x12 →
        rb'.x19 = rb.x19 → rb'.x20 = rb.x20 → rb'.x21 = rb.x21 →
        rb'.x22 = rb.x22 → rb'.x23 = rb.x23 → rb'.x24 = rb.x24 →
        rb'.x25 = rb.x25 → rb'.x26 = rb.x26 → rb'.x27 = rb.x27 →
        rb'.x28 = rb.sp + 0xe0#64 - BitVec.ofNat 64 outBs.length →
        rb'.x29 = rb.x29 →
        SimdCalleeSavedEq rb rb' →
        Reaches onExit (printfCoreAddr pl + 0x5a8#64)
          (ctx ∗ regsOwn rb' ∗
           ptsToUninit (rb.sp + 0xc0#64) (32 - outBs.length) ∗
           ptsTo (rb.sp + 0xe0#64 - BitVec.ofNat 64 outBs.length) .full outBs ∗ R) post) →
      Reaches onExit (printfCoreAddr pl + 0x5a4#64)
        (ctx ∗ regsOwn rb ∗
         ptsToUninit (rb.sp + 0xc0#64) (32 - written.length) ∗
         ptsTo (rb.sp + 0xe0#64 - BitVec.ofNat 64 written.length) .full written ∗ R) post := by
  have hcode : ctx ⊢ CodeAtomLoaded printf_coreAtom pl :=
    Entails.trans hctx (by unfold printfCoreAtomsCtx; sep_cancel)
  intro fuel
  induction fuel with
  | zero =>
    intro n written rb hlt _ hx0 _ _ hx28 hcont
    have hn0 : n = 0#64 := BitVec.eq_of_toNat_eq (by simp only [Nat.pow_zero, BitVec.toNat_ofNat] at hlt ⊢; omega)
    unfold printfCoreAddr
    refine reaches_pre (Entails.trans (sepConj_mono (pers_extract hcode) (Entails.refl _)) (by sep_perm)) ?_
    sym_branch hbrNz
    · exfalso; rw [hx0, hn0] at hbrNz; simp at hbrNz
    · exact reaches_pre (by simp [hn0, fmtHexDigits_zero]; sep_cancel)
        (hcont rb rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
          (by simpa [hn0, fmtHexDigits_zero] using hx28) rfl (simdCalleeSavedEq_refl rb))
  | succ k ih =>
    intro n written rb hlt hfit hx0 hx2 hw5 hx28 hcont
    unfold printfCoreAddr
    by_cases hn0 : n = 0#64
    · refine reaches_pre (Entails.trans (sepConj_mono (pers_extract hcode) (Entails.refl _)) (by sep_perm)) ?_
      sym_branch hbrNz
      · exfalso; rw [hx0, hn0] at hbrNz; simp at hbrNz
      · exact reaches_pre (by simp [hn0, fmtHexDigits_zero]; sep_cancel)
          (hcont rb rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
            (by simpa [hn0, fmtHexDigits_zero] using hx28) rfl (simdCalleeSavedEq_refl rb))
    · have hdigLt : (n &&& 0xf#64).toNat < 16 := by
        have hle : (n &&& 0xf#64) ≤ 15#64 := by bv_solve
        rw [BitVec.le_def] at hle; simp only [BitVec.toNat_ofNat] at hle; omega
      have hxdPers : ctx ⊢ ptsTo (xdigitsTableAddr pl + BitVec.ofNat 64 (n &&& 0xf#64).toNat)
          .discarded [hexDigitUpper (n &&& 0xf#64).toNat] :=
        Entails.trans hctx (xdigits_byte_at pl _ hdigLt)
      have hpersBoth : ctx ⊢ ctx ∗ CodeAtomLoaded printf_coreAtom pl ∗
          ptsTo (xdigitsTableAddr pl + BitVec.ofNat 64 (n &&& 0xf#64).toNat)
            .discarded [hexDigitUpper (n &&& 0xf#64).toNat] :=
        Entails.trans (pers_extract hcode)
          (Entails.trans (sepConj_mono (pers_extract hxdPers) (Entails.refl _)) (by sep_perm))
      refine reaches_pre (Entails.trans (sepConj_mono hpersBoth (Entails.refl _)) (by sep_perm)) ?_
      sym_branch hbrNz
      · have hxdAddr : rb.x2 + (rb.x0 &&& 15#64) = xdigitsTableAddr pl + BitVec.ofNat 64 (n &&& 0xf#64).toNat := by
          rw [hx2, hx0]; congr 1; apply BitVec.eq_of_toNat_eq; simp
        have hsplit : ptsToUninit (rb.sp + 0xc0#64) (32 - written.length) =
            ptsToUninit (rb.sp + 0xc0#64) (31 - written.length) ∗
            ptsToUninit (rb.sp + 0xc0#64 + BitVec.ofNat 64 (31 - written.length)) 1 :=
          ptsToUninit_split (rb.sp + 0xc0#64) (31 - written.length) 1 (by omega) |> fun h => by
            simpa [show 31 - written.length + 1 = 32 - written.length by omega] using h
        have hbufAddr := buf32_step_addr rb.sp written.length (by omega)
        rw [hsplit, hbufAddr, ← hx28, ← hxdAddr]
        sym_steps to 0x5a4
        sym_bind_regs rb1
        let d := hexDigitUpper (n &&& 0xf#64).toNat ||| lcMask
        have hbyteEq : BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32
            (BitVec.zeroExtend 64 (BitVec.truncate 32 rb.x5) |||
              BitVec.zeroExtend 64 (hexDigitUpper (n &&& 0xf#64).toNat)))) = d := by
          rw [hw5]; dsimp only [d]; bv_solve
        have hdivLt : (n >>> 4).toNat < 16 ^ k := by
          rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
          have : 16 ^ (k + 1) = 16 ^ k * 16 := Nat.pow_succ 16 k
          omega
        have hx0_1 : rb1.x0 = n >>> 4 := by dsimp only [rb1]; rw [hx0]
        have hx28_1 : rb1.x28 = rb.sp + 0xe0#64 - BitVec.ofNat 64 (d :: written).length := by
          dsimp only [rb1]; rw [hx28, List.length_cons]; exact buf32_sub_one rb.sp written.length
        have hmerge : ptsTo (rb.x28 - 1#64) .full [d] ∗
            ptsTo (rb.sp + 0xe0#64 - BitVec.ofNat 64 written.length) .full written =
            ptsTo (rb.sp + 0xe0#64 - BitVec.ofNat 64 (d :: written).length) .full (d :: written) := by
          rw [hx28, buf32_sub_one, List.length_cons]; exact buf32_merge_byte rb.sp d written (by omega)
        refine reaches_pre ?_
          (ih (n >>> 4) (d :: written) rb1 hdivLt (by simp; omega) hx0_1 hx2 hw5 hx28_1 ?_)
        · rw [hbyteEq]
          have hsub : ptsTo (rb.x28 - 1#64) .full [d] ∗ ptsTo rb.x28 .full written =
              ptsTo (rb.sp + 0xe0#64 - BitVec.ofNat 64 (d :: written).length) .full (d :: written) := by
            simpa only [← hx28] using hmerge
          rw [show 32 - (d :: written).length = 31 - written.length by simp, ← hsub]; sep_cancel
        intro rb2; dsimp only; intro hsp2 hx4_2 hx10_2 hx12_2 hx19_2 hx20_2 hx21_2 hx22_2 hx23_2 hx24_2
          hx25_2 hx26_2 hx27_2 hx28_2 hx29_2 hsimd2
        have houtEq : fmtHexDigits (n >>> 4) lcMask ++ (d :: written) = fmtHexDigits n lcMask ++ written := by
          rw [fmtHexDigits_ne_zero hn0, List.append_assoc]; rfl
        rw [houtEq] at hx28_2 ⊢
        exact hcont rb2 hsp2 hx4_2 hx10_2 hx12_2 hx19_2 hx20_2 hx21_2 hx22_2 hx23_2 hx24_2 hx25_2 hx26_2
          hx27_2 hx28_2 hx29_2 hsimd2
      · exfalso; rw [hx0] at hbrNz; exact hn0 (beq_iff_eq.mp (by simpa using hbrNz))

/-- Octal digit loop (`+05e8` → `+05ec`): writes `fmtOctDigits n` right-to-left into `buf[32]`. -/
theorem fmt_o_loop_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    (hctx : ctx ⊢ printfCoreAtomsCtx pl) :
    ∀ (fuel : Nat) (n : BitVec 64) (written : List (BitVec 8)) (rb : MachineRegs),
      n.toNat < 8 ^ fuel →
      fuel + written.length ≤ 32 →
      rb.x1 = n →
      rb.x28 = rb.sp + 0xe0#64 - BitVec.ofNat 64 written.length →
      (∀ rb' : MachineRegs,
        let outBs := fmtOctDigits n ++ written
        rb'.sp = rb.sp →
        rb'.x10 = rb.x10 → rb'.x12 = rb.x12 →
        rb'.x19 = rb.x19 → rb'.x20 = rb.x20 → rb'.x21 = rb.x21 →
        rb'.x22 = rb.x22 → rb'.x23 = rb.x23 → rb'.x24 = rb.x24 →
        rb'.x25 = rb.x25 → rb'.x26 = rb.x26 → rb'.x27 = rb.x27 →
        rb'.x28 = rb.sp + 0xe0#64 - BitVec.ofNat 64 outBs.length →
        rb'.x29 = rb.x29 →
        SimdCalleeSavedEq rb rb' →
        Reaches onExit (printfCoreAddr pl + 0x5ec#64)
          (ctx ∗ regsOwn rb' ∗
           ptsToUninit (rb.sp + 0xc0#64) (32 - outBs.length) ∗
           ptsTo (rb.sp + 0xe0#64 - BitVec.ofNat 64 outBs.length) .full outBs ∗ R) post) →
      Reaches onExit (printfCoreAddr pl + 0x5e8#64)
        (ctx ∗ regsOwn rb ∗
         ptsToUninit (rb.sp + 0xc0#64) (32 - written.length) ∗
         ptsTo (rb.sp + 0xe0#64 - BitVec.ofNat 64 written.length) .full written ∗ R) post := by
  have hcode : ctx ⊢ CodeAtomLoaded printf_coreAtom pl :=
    Entails.trans hctx (by unfold printfCoreAtomsCtx; sep_cancel)
  intro fuel
  induction fuel with
  | zero =>
    intro n written rb hlt _ hx1 hx28 hcont
    have hn0 : n = 0#64 := BitVec.eq_of_toNat_eq (by simp only [Nat.pow_zero, BitVec.toNat_ofNat] at hlt ⊢; omega)
    unfold printfCoreAddr
    refine reaches_pre (Entails.trans (sepConj_mono (pers_extract hcode) (Entails.refl _)) (by sep_perm)) ?_
    sym_branch hbrNz
    · exfalso; rw [hx1, hn0] at hbrNz; simp at hbrNz
    · exact reaches_pre (by simp [hn0, fmtOctDigits_zero]; sep_cancel)
        (hcont rb rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
          (by simpa [hn0, fmtOctDigits_zero] using hx28) rfl (simdCalleeSavedEq_refl rb))
  | succ k ih =>
    intro n written rb hlt hfit hx1 hx28 hcont
    unfold printfCoreAddr
    refine reaches_pre (Entails.trans (sepConj_mono (pers_extract hcode) (Entails.refl _)) (by sep_perm)) ?_
    by_cases hn0 : n = 0#64
    · sym_branch hbrNz
      · exfalso; rw [hx1, hn0] at hbrNz; simp at hbrNz
      · exact reaches_pre (by simp [hn0, fmtOctDigits_zero]; sep_cancel)
          (hcont rb rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
            (by simpa [hn0, fmtOctDigits_zero] using hx28) rfl (simdCalleeSavedEq_refl rb))
    · sym_branch hbrNz
      · have hsplit : ptsToUninit (rb.sp + 0xc0#64) (32 - written.length) =
            ptsToUninit (rb.sp + 0xc0#64) (31 - written.length) ∗
            ptsToUninit (rb.sp + 0xc0#64 + BitVec.ofNat 64 (31 - written.length)) 1 :=
          ptsToUninit_split (rb.sp + 0xc0#64) (31 - written.length) 1 (by omega) |> fun h => by
            simpa [show 31 - written.length + 1 = 32 - written.length by omega] using h
        have hbufAddr := buf32_step_addr rb.sp written.length (by omega)
        rw [hsplit, hbufAddr, ← hx28]
        sym_steps to 0x5e8
        sym_bind_regs rb1
        let d := BitVec.ofNat 8 (0x30 + (n &&& 7#64).toNat)
        have hdivLt : (n >>> 3).toNat < 8 ^ k := by
          rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
          have : 8 ^ (k + 1) = 8 ^ k * 8 := Nat.pow_succ 8 k
          omega
        have hx1_1 : rb1.x1 = n >>> 3 := by dsimp only [rb1]; rw [hx1]
        have hx28_1 : rb1.x28 = rb.sp + 0xe0#64 - BitVec.ofNat 64 (d :: written).length := by
          dsimp only [rb1]; rw [hx28, List.length_cons]; exact buf32_sub_one rb.sp written.length
        have hmerge : ptsTo (rb.x28 - 1#64) .full [d] ∗
            ptsTo (rb.sp + 0xe0#64 - BitVec.ofNat 64 written.length) .full written =
            ptsTo (rb.sp + 0xe0#64 - BitVec.ofNat 64 (d :: written).length) .full (d :: written) := by
          rw [hx28, buf32_sub_one, List.length_cons]; exact buf32_merge_byte rb.sp d written (by omega)
        refine reaches_pre ?_
          (ih (n >>> 3) (d :: written) rb1 hdivLt (by simp; omega) hx1_1 hx28_1 ?_)
        · rw [hx1, oct_digit_trunc8 n]
          have hsub : ptsTo (rb.x28 - 1#64) .full [d] ∗ ptsTo rb.x28 .full written =
              ptsTo (rb.sp + 0xe0#64 - BitVec.ofNat 64 (d :: written).length) .full (d :: written) := by
            simpa only [← hx28] using hmerge
          rw [show 32 - (d :: written).length = 31 - written.length by simp, ← hsub]; sep_cancel
        intro rb2; dsimp only; intro hsp2 hx10_2 hx12_2 hx19_2 hx20_2 hx21_2 hx22_2 hx23_2 hx24_2
          hx25_2 hx26_2 hx27_2 hx28_2 hx29_2 hsimd2
        have houtEq : fmtOctDigits (n >>> 3) ++ (d :: written) = fmtOctDigits n ++ written := by
          rw [fmtOctDigits_ne_zero hn0, List.append_assoc]; rfl
        rw [houtEq] at hx28_2 ⊢
        exact hcont rb2 hsp2 hx10_2 hx12_2 hx19_2 hx20_2 hx21_2 hx22_2 hx23_2 hx24_2 hx25_2 hx26_2
          hx27_2 hx28_2 hx29_2 hsimd2
      · exfalso; rw [hx1] at hbrNz; exact hn0 (beq_iff_eq.mp (by simpa using hbrNz))

/-- Decimal digit loop (`+06b0` → `+06c4`): writes `fmtDecDigits n` right-to-left into `buf[32]`
    using `umulh x1, x2, 0xcccccccccccccccd; lsr x1, x1, #3`. -/
theorem fmt_u_loop_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    (hctx : ctx ⊢ printfCoreAtomsCtx pl) :
    ∀ (fuel : Nat) (n : BitVec 64) (written : List (BitVec 8)) (rb : MachineRegs),
      n.toNat < 10 ^ fuel →
      fuel + written.length ≤ 32 →
      rb.x2 = n →
      rb.x11 = 0xcccccccccccccccd#64 →
      rb.x28 = rb.sp + 0xe0#64 - BitVec.ofNat 64 written.length →
      (∀ rb' : MachineRegs,
        let outBs := fmtDecDigits n ++ written
        rb'.sp = rb.sp →
        rb'.x4 = rb.x4 → rb'.x5 = rb.x5 → rb'.x10 = rb.x10 → rb'.x12 = rb.x12 →
        rb'.x19 = rb.x19 → rb'.x20 = rb.x20 → rb'.x21 = rb.x21 →
        rb'.x22 = rb.x22 → rb'.x23 = rb.x23 → rb'.x24 = rb.x24 →
        rb'.x25 = rb.x25 → rb'.x26 = rb.x26 → rb'.x27 = rb.x27 →
        rb'.x28 = rb.sp + 0xe0#64 - BitVec.ofNat 64 outBs.length →
        rb'.x29 = rb.x29 →
        SimdCalleeSavedEq rb rb' →
        Reaches onExit (printfCoreAddr pl + 0x6c4#64)
          (ctx ∗ regsOwn rb' ∗
           ptsToUninit (rb.sp + 0xc0#64) (32 - outBs.length) ∗
           ptsTo (rb.sp + 0xe0#64 - BitVec.ofNat 64 outBs.length) .full outBs ∗ R) post) →
      Reaches onExit (printfCoreAddr pl + 0x6b0#64)
        (ctx ∗ regsOwn rb ∗
         ptsToUninit (rb.sp + 0xc0#64) (32 - written.length) ∗
         ptsTo (rb.sp + 0xe0#64 - BitVec.ofNat 64 written.length) .full written ∗ R) post := by
  have hcode : ctx ⊢ CodeAtomLoaded printf_coreAtom pl :=
    Entails.trans hctx (by unfold printfCoreAtomsCtx; sep_cancel)
  intro fuel
  induction fuel with
  | zero =>
    intro n written rb hlt _ hx2 _ hx28 hcont
    have hn0 : n = 0#64 := BitVec.eq_of_toNat_eq (by simp only [Nat.pow_zero, BitVec.toNat_ofNat] at hlt ⊢; omega)
    unfold printfCoreAddr
    refine reaches_pre (Entails.trans (sepConj_mono (pers_extract hcode) (Entails.refl _)) (by sep_perm)) ?_
    sym_branch hbrNz
    · exfalso; rw [hx2, hn0] at hbrNz; simp at hbrNz
    · sym_steps to 0x6c4
      exact reaches_pre (by simp [hn0, fmtDecDigits_zero]; sep_cancel)
        (hcont rb rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
          (by simpa [hn0, fmtDecDigits_zero] using hx28) rfl (simdCalleeSavedEq_refl rb))
  | succ k ih =>
    intro n written rb hlt hfit hx2 hx11 hx28 hcont
    unfold printfCoreAddr
    refine reaches_pre (Entails.trans (sepConj_mono (pers_extract hcode) (Entails.refl _)) (by sep_perm)) ?_
    by_cases hn0 : n = 0#64
    · sym_branch hbrNz
      · exfalso; rw [hx2, hn0] at hbrNz; simp at hbrNz
      · sym_steps to 0x6c4
        exact reaches_pre (by simp [hn0, fmtDecDigits_zero]; sep_cancel)
          (hcont rb rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
            (by simpa [hn0, fmtDecDigits_zero] using hx28) rfl (simdCalleeSavedEq_refl rb))
    · sym_branch hbrNz
      · have hsplit : ptsToUninit (rb.sp + 0xc0#64) (32 - written.length) =
            ptsToUninit (rb.sp + 0xc0#64) (31 - written.length) ∗
            ptsToUninit (rb.sp + 0xc0#64 + BitVec.ofNat 64 (31 - written.length)) 1 :=
          ptsToUninit_split (rb.sp + 0xc0#64) (31 - written.length) 1 (by omega) |> fun h => by
            simpa [show 31 - written.length + 1 = 32 - written.length by omega] using h
        have hbufAddr := buf32_step_addr rb.sp written.length (by omega)
        rw [hsplit, hbufAddr, ← hx28]
        sym_steps to 0x6b0
        sym_bind_regs rb1
        let q := BitVec.ofNat 64 (n.toNat / 10)
        let d := BitVec.ofNat 8 (0x30 + n.toNat % 10)
        have hqEq : BitVec.truncate 64
            ((BitVec.zeroExtend 128 rb.x2 * BitVec.zeroExtend 128 rb.x11) >>> 64) >>> 3 = q := by
          rw [hx2, hx11, umulh_trunc64_eq n]
          apply BitVec.eq_of_toNat_eq
          rw [umulh_div10_64 n]
          dsimp only [q]
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := n.isLt; omega)]
        have hdivLt : q.toNat < 10 ^ k := by
          have hv : n.toNat < 2 ^ 64 := n.isLt
          dsimp only [q]
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          have : 10 ^ (k + 1) = 10 ^ k * 10 := Nat.pow_succ 10 k
          omega
        have hx2_1 : rb1.x2 = q := by dsimp only [rb1]; exact hqEq
        have hx28_1 : rb1.x28 = rb.sp + 0xe0#64 - BitVec.ofNat 64 (d :: written).length := by
          dsimp only [rb1]; rw [hx28, List.length_cons]; exact buf32_sub_one rb.sp written.length
        have hmerge : ptsTo (rb.x28 - 1#64) .full [d] ∗
            ptsTo (rb.sp + 0xe0#64 - BitVec.ofNat 64 written.length) .full written =
            ptsTo (rb.sp + 0xe0#64 - BitVec.ofNat 64 (d :: written).length) .full (d :: written) := by
          rw [hx28, buf32_sub_one, List.length_cons]; exact buf32_merge_byte rb.sp d written (by omega)
        have h48 : BitVec.truncate 32 48#64 = 0x30#32 := by decide
        refine reaches_pre ?_
          (ih q (d :: written) rb1 hdivLt (by simp; omega) hx2_1 hx11 hx28_1 ?_)
        · rw [hqEq, hx2, h48, dec_rem_digit_trunc8 n]
          have hsub : ptsTo (rb.x28 - 1#64) .full [d] ∗ ptsTo rb.x28 .full written =
              ptsTo (rb.sp + 0xe0#64 - BitVec.ofNat 64 (d :: written).length) .full (d :: written) := by
            simpa only [← hx28] using hmerge
          rw [show 32 - (d :: written).length = 31 - written.length by simp, ← hsub]
          sep_cancel
        intro rb2; dsimp only; intro hsp2 hx4_2 hx5_2 hx10_2 hx12_2 hx19_2 hx20_2 hx21_2 hx22_2 hx23_2 hx24_2
          hx25_2 hx26_2 hx27_2 hx28_2 hx29_2 hsimd2
        have houtEq : fmtDecDigits q ++ (d :: written) = fmtDecDigits n ++ written := by
          rw [fmtDecDigits_ne_zero hn0, List.append_assoc]; rfl
        rw [houtEq] at hx28_2 ⊢
        exact hcont rb2 hsp2 hx4_2 hx5_2 hx10_2 hx12_2 hx19_2 hx20_2 hx21_2 hx22_2 hx23_2 hx24_2 hx25_2 hx26_2
          hx27_2 hx28_2 hx29_2 hsimd2
      · exfalso; rw [hx2] at hbrNz; exact hn0 (beq_iff_eq.mp (by simpa using hbrNz))

end VerifiedLibraries.MuslRust.PrintfEngine
