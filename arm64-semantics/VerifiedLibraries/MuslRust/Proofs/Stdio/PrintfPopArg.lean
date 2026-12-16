/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust.Proofs.Stdio.PrintfWrappers
public import VerifiedLibraries.MuslRust.Proofs.F128.F128Extend
import ProofLib.BV.BitOpsEval
public import VerifiedLibraries.MuslRust.Generated.MuslRustAtoms

/-!
# Musl `pop_arg` Proof

Placement-generic AtomSep machine-code proof for `vfprintf`'s `pop_arg(union arg *arg, int type, va_list *ap)`
(`pop_argAtom`, `161` insns, `18`-entry jump table in `vfprintf_pop_argAtom`, calling `__extenddftf2`
on `double` arguments). Handles all AArch64 `va_list` register-save and stack-overflow paths.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace VerifiedLibraries.MuslRust

open Arm64 Arm64.Obj Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.Rust

/-! ## 1. Pure AArch64 `va_list` Pop Model & Spec -/

public section

/-- Number of bytes read from the `va_list` argument slot for musl printf `type`. -/
@[expose] def popArgReadSize (ty : BitVec 32) : Nat :=
  if ty == 10#32 || ty == 11#32 then 4
  else if ty == 15#32 || ty == 16#32 then 2
  else if ty == 17#32 || ty == 18#32 then 1
  else if ty == 9#32 || ty == 12#32 || ty == 13#32 || ty == 14#32 ||
      (19#32 ≤ ty && ty ≤ 24#32) || ty == 25#32 then 8
  else if ty == 26#32 then 16
  else 0

/-- Number of bytes written to `*arg` for musl printf `type`. -/
@[expose] def popArgWriteSize (ty : BitVec 32) : Nat :=
  if ty == 25#32 || ty == 26#32 then 16
  else if 9#32 ≤ ty && ty ≤ 24#32 then 8
  else 0

/-- Pure AArch64 `va_list` step for musl `pop_arg`: returns
    `(srcAddr, stackPtr', grOffs', vrOffs')`. -/
@[expose] def popArgVaStep (ty : BitVec 32) (stackPtr grTop vrTop : BitVec 64)
    (grOffs vrOffs : BitVec 32) : BitVec 64 × BitVec 64 × BitVec 32 × BitVec 32 :=
  if 9#32 ≤ ty && ty ≤ 24#32 then
    let grNext := grOffs + 8#32
    let inReg := grOffs.getLsbD 31 && !decide (0 < grNext.toInt)
    let grOut := if grOffs.getLsbD 31 then grNext else grOffs
    let adv : BitVec 64 :=
      if ty == 10#32 || ty == 11#32 || ty == 15#32 || ty == 16#32 || ty == 17#32 || ty == 18#32
      then 11#64 else 15#64
    let stkOut := if inReg then stackPtr else (stackPtr + adv) &&& 0xfffffffffffffff8#64
    let src := if inReg then grTop + grOffs.signExtend 64 else stackPtr
    (src, stkOut, grOut, vrOffs)
  else if ty == 25#32 then
    let vrNext := vrOffs + 16#32
    let inReg := vrOffs.getLsbD 31 && !decide (0 < vrNext.toInt)
    let vrOut := if vrOffs.getLsbD 31 then vrNext else vrOffs
    let stkOut := if inReg then stackPtr else (stackPtr + 15#64) &&& 0xfffffffffffffff8#64
    let src := if inReg then vrTop + vrOffs.signExtend 64 else stackPtr
    (src, stkOut, grOffs, vrOut)
  else if ty == 26#32 then
    let vrNext := vrOffs + 16#32
    let inReg := vrOffs.getLsbD 31 && !decide (0 < vrNext.toInt)
    let vrOut := if vrOffs.getLsbD 31 then vrNext else vrOffs
    let aligned := (stackPtr + 15#64) &&& 0xfffffffffffffff0#64
    let stkOut := if inReg then stackPtr else aligned + 16#64
    let src := if inReg then vrTop + vrOffs.signExtend 64 else aligned
    (src, stkOut, grOffs, vrOut)
  else
    (0#64, stackPtr, grOffs, vrOffs)

/-- Pure encoding of the bytes written to `*arg` from the `rawBs` loaded at `srcAddr`. -/
@[expose] def popArgEncode (ty : BitVec 32) (rawBs : List (BitVec 8)) : List (BitVec 8) :=
  if ty == 10#32 then leBytes64 ((word32OfBytesLE rawBs 0).signExtend 64)
  else if ty == 11#32 then leBytes64 ((word32OfBytesLE rawBs 0).zeroExtend 64)
  else if ty == 15#32 then leBytes64 ((word16OfBytesLE rawBs 0).signExtend 64)
  else if ty == 16#32 then leBytes64 ((word16OfBytesLE rawBs 0).zeroExtend 64)
  else if ty == 17#32 then leBytes64 ((rawBs.getD 0 0#8).signExtend 64)
  else if ty == 18#32 then leBytes64 ((rawBs.getD 0 0#8).zeroExtend 64)
  else if ty == 9#32 || ty == 12#32 || ty == 13#32 || ty == 14#32 ||
      (19#32 ≤ ty && ty ≤ 24#32) then leBytes64 (word64OfBytesLE rawBs 0)
  else if ty == 25#32 then leBytes128 (f64ToF128 (word64OfBytesLE rawBs 0))
  else if ty == 26#32 then leBytes128 (word128OfBytesLE rawBs 0)
  else []

/-- `AbiSpec` for `pop_arg(argPtr, ty, ap)` covering all 18 jump-table types and out-of-range no-ops. -/
@[expose] def popArgSpec (argPtr ap stackPtr grTop vrTop : BitVec 64)
    (ty grOffs vrOffs : BitVec 32) (dqSrc : Dfrac)
    (oldArg rawBs : List (BitVec 8)) : AbiSpec where
  stackNeed := 48
  pre rb :=
    let step := popArgVaStep ty stackPtr grTop vrTop grOffs vrOffs
    ⌜rb.x0 = argPtr ∧ rb.x1.truncate 32 = ty ∧ rb.x2 = ap ∧
      oldArg.length = popArgWriteSize ty ∧ rawBs.length = popArgReadSize ty⌝ ∗
    aarch64VaListPtsTo ap .full stackPtr grTop vrTop grOffs vrOffs ∗
    (if popArgWriteSize ty = 0 then emp else ptsTo argPtr .full oldArg) ∗
    (if popArgReadSize ty = 0 then emp else ptsTo step.1 dqSrc rawBs)
  post _ _ :=
    let step := popArgVaStep ty stackPtr grTop vrTop grOffs vrOffs
    aarch64VaListPtsTo ap .full step.2.1 grTop vrTop step.2.2.1 step.2.2.2 ∗
    (if popArgWriteSize ty = 0 then emp else ptsTo argPtr .full (popArgEncode ty rawBs)) ∗
    (if popArgReadSize ty = 0 then emp else ptsTo step.1 dqSrc rawBs)

end

/-! ## 2. Local Helpers -/

private theorem readSlice_full_len {bs : List (BitVec 8)} {n : Nat} (h : bs.length = n) :
    AtomSep.Pure.readSlice bs 0 n = bs := by
  subst h; simp [AtomSep.Pure.readSlice]

private theorem extractLsb_zext128 (w : BitVec 64) :
    BitVec.extractLsb' 0 64 (BitVec.zeroExtend 128 w) = w := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.extractLsb', BitVec.zeroExtend, Nat.mod_eq_of_lt w.isLt]

private theorem ite_ne_zero_1 {α : Type _} (a b : α) : (if (1 : Nat) = 0 then a else b) = b := rfl
private theorem ite_ne_zero_2 {α : Type _} (a b : α) : (if (2 : Nat) = 0 then a else b) = b := rfl
private theorem ite_ne_zero_4 {α : Type _} (a b : α) : (if (4 : Nat) = 0 then a else b) = b := rfl
private theorem ite_ne_zero_8 {α : Type _} (a b : α) : (if (8 : Nat) = 0 then a else b) = b := rfl
private theorem ite_ne_zero_16 {α : Type _} (a b : α) : (if (16 : Nat) = 0 then a else b) = b := rfl

private theorem slt_zero_toInt {w : BitVec 32} (h : (BitVec.truncate 32 0#64).slt w = true) :
    0 < w.toInt := by
  have h1 : (0#32 : BitVec 32).slt w = true := h
  rw [BitVec.slt_iff_toInt_lt] at h1
  simpa using h1

private theorem slt_zero_toInt_false {w : BitVec 32} (h : (BitVec.truncate 32 0#64).slt w = false) :
    ¬ (0 < w.toInt) := by
  intro hlt
  have h1 : (0#32 : BitVec 32).slt w = true := by
    rw [BitVec.slt_iff_toInt_lt]; simpa using hlt
  exact absurd (h1.symm.trans h) (by decide)

private theorem leBytes64_append_u64_lo (a b : BitVec 64) :
    word64OfBytesLE (leBytes64 a ++ leBytes64 b) 0 = a := by simp

private theorem leBytes64_append_u64_hi (a b : BitVec 64) :
    word64OfBytesLE (leBytes64 a ++ leBytes64 b) 8 = b := by simp

private theorem va_hi_word32_8 (vrTop : BitVec 64) (grOffs vrOffs : BitVec 32) :
    word32OfBytesLE (leBytes64 vrTop ++ leBytes32 grOffs ++ leBytes32 vrOffs) 8 = grOffs := by
  have h1 : leBytes64 vrTop ++ leBytes32 grOffs ++ leBytes32 vrOffs =
      leBytes64 vrTop ++ (leBytes32 grOffs ++ leBytes32 vrOffs) := List.append_assoc _ _ _
  rw [h1]
  have h2 : word32OfBytesLE (leBytes64 vrTop ++ (leBytes32 grOffs ++ leBytes32 vrOffs)) 8 =
      word32OfBytesLE (leBytes32 grOffs ++ leBytes32 vrOffs) 0 := by
    simp [word32OfBytesLE, leBytes64]
  rw [h2]
  have h3 : word32OfBytesLE (leBytes32 grOffs ++ leBytes32 vrOffs) 0 =
      word32OfBytesLE (leBytes32 grOffs) 0 := by
    simp [word32OfBytesLE, leBytes32]
  rw [h3]; exact AtomSep.Pure.word32OfBytesLE_leBytes32 grOffs

private theorem va_hi_word32_12 (vrTop : BitVec 64) (grOffs vrOffs : BitVec 32) :
    word32OfBytesLE (leBytes64 vrTop ++ leBytes32 grOffs ++ leBytes32 vrOffs) 12 = vrOffs := by
  have h1 : word32OfBytesLE (leBytes64 vrTop ++ leBytes32 grOffs ++ leBytes32 vrOffs) 12 =
      word32OfBytesLE (leBytes32 vrOffs) 0 := by
    simp [word32OfBytesLE, leBytes64, leBytes32]
  rw [h1]; exact AtomSep.Pure.word32OfBytesLE_leBytes32 vrOffs

private theorem va_hi_word64_0 (vrTop : BitVec 64) (grOffs vrOffs : BitVec 32) :
    word64OfBytesLE (leBytes64 vrTop ++ leBytes32 grOffs ++ leBytes32 vrOffs) 0 = vrTop := by
  rw [List.append_assoc]
  exact word64OfBytesLE_append_leBytes64_zero vrTop _

private theorem va_hi_readSlice_0 (vrTop : BitVec 64) (grOffs vrOffs : BitVec 32) :
    word64OfBytesLE (AtomSep.Pure.readSlice
      (leBytes64 vrTop ++ leBytes32 grOffs ++ leBytes32 vrOffs) 0 8) 0 = vrTop := by
  have h : AtomSep.Pure.readSlice
      (leBytes64 vrTop ++ leBytes32 grOffs ++ leBytes32 vrOffs) 0 8 = leBytes64 vrTop := by
    rw [List.append_assoc]; simp [AtomSep.Pure.readSlice, leBytes64]
  rw [h]; exact word64OfBytesLE_leBytes64 vrTop

private theorem va_hi_readSlice_8 (vrTop : BitVec 64) (grOffs vrOffs : BitVec 32) :
    word32OfBytesLE (AtomSep.Pure.readSlice
      (leBytes64 vrTop ++ leBytes32 grOffs ++ leBytes32 vrOffs) 8 4) 0 = grOffs := by
  have h : AtomSep.Pure.readSlice
      (leBytes64 vrTop ++ leBytes32 grOffs ++ leBytes32 vrOffs) 8 4 = leBytes32 grOffs := by
    simp [AtomSep.Pure.readSlice, leBytes64, leBytes32]
  rw [h]; exact AtomSep.Pure.word32OfBytesLE_leBytes32 grOffs

private theorem va_lo_readSlice_8 (stackPtr grTop : BitVec 64) :
    word64OfBytesLE (AtomSep.Pure.readSlice (leBytes64 stackPtr ++ leBytes64 grTop) 8 8) 0 = grTop := by
  have h : AtomSep.Pure.readSlice (leBytes64 stackPtr ++ leBytes64 grTop) 8 8 = leBytes64 grTop := by
    simp [AtomSep.Pure.readSlice, leBytes64]
  rw [h]; exact word64OfBytesLE_leBytes64 grTop

private theorem write_va_stack (stackPtr stackPtr' grTop : BitVec 64) :
    AtomSep.Pure.writeSlice (leBytes64 stackPtr ++ leBytes64 grTop) 0 (leBytes64 stackPtr') =
      leBytes64 stackPtr' ++ leBytes64 grTop := by
  simp [AtomSep.Pure.writeSlice, leBytes64]

private theorem write_va_grOffs (vrTop : BitVec 64) (grOffs grOffs' vrOffs : BitVec 32) :
    AtomSep.Pure.writeSlice (leBytes64 vrTop ++ leBytes32 grOffs ++ leBytes32 vrOffs) 8
      (leBytes32 grOffs') =
      leBytes64 vrTop ++ leBytes32 grOffs' ++ leBytes32 vrOffs := by
  simp [AtomSep.Pure.writeSlice, leBytes64, leBytes32]

private theorem write_va_vrOffs (vrTop : BitVec 64) (grOffs vrOffs vrOffs' : BitVec 32) :
    AtomSep.Pure.writeSlice (leBytes64 vrTop ++ leBytes32 grOffs ++ leBytes32 vrOffs) 12
      (leBytes32 vrOffs') =
      leBytes64 vrTop ++ leBytes32 grOffs ++ leBytes32 vrOffs' := by
  simp [AtomSep.Pure.writeSlice, leBytes64, leBytes32]

private theorem signExtend_zext64_32 (w : BitVec 32) :
    (BitVec.zeroExtend 64 w).truncate 32 = w := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate, BitVec.zeroExtend]

private theorem getLsbD31_zext64 (w : BitVec 32) :
    (BitVec.zeroExtend 64 w).getLsbD 31 = w.getLsbD 31 := by
  simp [BitVec.zeroExtend]

private theorem sxtw_zext64 (w : BitVec 32) :
    BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 w)) = BitVec.signExtend 64 w := by
  rw [signExtend_zext64_32]

private theorem add_zext64_32 (w c : BitVec 32) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 w) + c = w + c := by
  rw [signExtend_zext64_32]

private theorem leBytes128_eq_lo_hi (v : BitVec 128) :
    leBytes128 (word128OfBytesLE (leBytes128 v) 0) = leBytes128 v := by
  simp

private theorem writeSlice_full_len {old patch : List (BitVec 8)} (h : old.length = patch.length) :
    AtomSep.Pure.writeSlice old 0 patch = patch := by
  simp [AtomSep.Pure.writeSlice, h]

/-! ## 3. Per-Arm Proofs (`+0x24`, `+0x64`, `+0xa4`, `+0xe4`, `+0x124`, `+0x164`, `+0x1a4`, `+0x1e4`, `+0x23c`) -/

private theorem popArgEncode_u64 {ty : BitVec 32} (rawBs : List (BitVec 8))
    (h : ty = 9#32 ∨ ty = 12#32 ∨ ty = 13#32 ∨ ty = 14#32 ∨ (19#32 ≤ ty ∧ ty ≤ 24#32)) :
    popArgEncode ty rawBs = leBytes64 (word64OfBytesLE rawBs 0) := by
  unfold popArgEncode
  rcases h with rfl | rfl | rfl | rfl | ⟨hlo, hhi⟩
  · rfl
  · rfl
  · rfl
  · rfl
  · have h10 : (ty == 10#32) = false := beq_eq_false_iff_ne.mpr (by bv_omega)
    have h11 : (ty == 11#32) = false := beq_eq_false_iff_ne.mpr (by bv_omega)
    have h15 : (ty == 15#32) = false := beq_eq_false_iff_ne.mpr (by bv_omega)
    have h16 : (ty == 16#32) = false := beq_eq_false_iff_ne.mpr (by bv_omega)
    have h17 : (ty == 17#32) = false := beq_eq_false_iff_ne.mpr (by bv_omega)
    have h18 : (ty == 18#32) = false := beq_eq_false_iff_ne.mpr (by bv_omega)
    simp [h10, h11, h15, h16, h17, h18, hlo, hhi]

private theorem popArgReadSize_u64 {ty : BitVec 32}
    (h : ty = 9#32 ∨ ty = 12#32 ∨ ty = 13#32 ∨ ty = 14#32 ∨ (19#32 ≤ ty ∧ ty ≤ 24#32)) :
    popArgReadSize ty = 8 := by
  unfold popArgReadSize
  rcases h with rfl | rfl | rfl | rfl | ⟨hlo, hhi⟩
  · rfl
  · rfl
  · rfl
  · rfl
  · have h10 : (ty == 10#32) = false := beq_eq_false_iff_ne.mpr (by bv_omega)
    have h11 : (ty == 11#32) = false := beq_eq_false_iff_ne.mpr (by bv_omega)
    have h15 : (ty == 15#32) = false := beq_eq_false_iff_ne.mpr (by bv_omega)
    have h16 : (ty == 16#32) = false := beq_eq_false_iff_ne.mpr (by bv_omega)
    have h17 : (ty == 17#32) = false := beq_eq_false_iff_ne.mpr (by bv_omega)
    have h18 : (ty == 18#32) = false := beq_eq_false_iff_ne.mpr (by bv_omega)
    simp [h10, h11, h15, h16, h17, h18, hlo, hhi]

private theorem popArgAdv_u64 {ty : BitVec 32}
    (h : ty = 9#32 ∨ ty = 12#32 ∨ ty = 13#32 ∨ ty = 14#32 ∨ (19#32 ≤ ty ∧ ty ≤ 24#32)) :
    (if (ty == 10#32 || ty == 11#32 || ty == 15#32 || ty == 16#32 || ty == 17#32 || ty == 18#32) = true
      then 11#64 else 15#64) = 15#64 := by
  rcases h with rfl | rfl | rfl | rfl | ⟨hlo, hhi⟩
  · rfl
  · rfl
  · rfl
  · rfl
  · have h10 : (ty == 10#32) = false := beq_eq_false_iff_ne.mpr (by bv_omega)
    have h11 : (ty == 11#32) = false := beq_eq_false_iff_ne.mpr (by bv_omega)
    have h15 : (ty == 15#32) = false := beq_eq_false_iff_ne.mpr (by bv_omega)
    have h16 : (ty == 16#32) = false := beq_eq_false_iff_ne.mpr (by bv_omega)
    have h17 : (ty == 17#32) = false := beq_eq_false_iff_ne.mpr (by bv_omega)
    have h18 : (ty == 18#32) = false := beq_eq_false_iff_ne.mpr (by bv_omega)
    simp [h10, h11, h15, h16, h17, h18]

private theorem pop_arg_gp_arm_ok
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxExt : SepProp} [SepPersistent ctxExt]
    (armOff : BitVec 64) (ty : BitVec 32)
    (hty : ty = 10#32 ∨ ty = 11#32 ∨ ty = 15#32 ∨ ty = 16#32 ∨ ty = 17#32 ∨ ty = 18#32 ∨
      ty = 9#32 ∨ ty = 12#32 ∨ ty = 13#32 ∨ ty = 14#32 ∨ (19#32 ≤ ty ∧ ty ≤ 24#32))
    (hArm :
      (ty = 10#32 → armOff = 0x24#64) ∧
      (ty = 11#32 → armOff = 0x64#64) ∧
      (ty = 15#32 → armOff = 0xa4#64) ∧
      (ty = 16#32 → armOff = 0xe4#64) ∧
      (ty = 17#32 → armOff = 0x124#64) ∧
      (ty = 18#32 → armOff = 0x164#64) ∧
      ((ty = 9#32 ∨ ty = 12#32 ∨ ty = 13#32 ∨ ty = 14#32 ∨ (19#32 ≤ ty ∧ ty ≤ 24#32)) →
        armOff = 0x1a4#64))
    (rb0 rb1 : MachineRegs) (hcs : CalleeSavedPreserved rb0 rb1)
    (argPtr ap stackPtr grTop vrTop : BitVec 64) (grOffs vrOffs : BitVec 32)
    (dqSrc : Dfrac) (oldArg rawBs : List (BitVec 8))
    (hx0 : rb1.x0 = argPtr) (hx2 : rb1.x2 = ap) (hx30 : rb1.x30 = rb0.x30)
    (hOldLen : oldArg.length = 8) (hRawLen : rawBs.length = popArgReadSize ty) :
    let step := popArgVaStep ty stackPtr grTop vrTop grOffs vrOffs
    Reaches onExit (pl.atomAddr pop_argAtom.id + armOff)
      (CodeAtomLoaded pop_argAtom pl ∗ RODataAtomLoaded vfprintf_pop_argAtom pl ∗ ctxExt ∗
        regsOwn rb1 ∗ StackBelow rb0.sp 48 ∗
        aarch64VaListPtsTo ap .full stackPtr grTop vrTop grOffs vrOffs ∗
        ptsTo argPtr .full oldArg ∗
        ptsTo step.1 dqSrc rawBs)
      fun pc' =>
        ⌜pc' = rb0.x30⌝ ∗
        sepExists fun rb' =>
          ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp 48 ∗
          aarch64VaListPtsTo ap .full step.2.1 grTop vrTop step.2.2.1 step.2.2.2 ∗
          ptsTo argPtr .full (popArgEncode ty rawBs) ∗
          ptsTo step.1 dqSrc rawBs := by
  intro step
  have hrbEq : regsOwn rb1 = regsOwn { rb1 with x0 := argPtr, x2 := ap, x30 := rb0.x30 } :=
    congrArg regsOwn (by cases rb1; simp_all)
  rw [hrbEq]
  dsimp only [aarch64VaListPtsTo]
  have hStepEq : ∀ (inReg : Bool),
      inReg = (grOffs.getLsbD 31 && !decide (0 < (grOffs + 8#32).toInt)) →
      let adv : BitVec 64 :=
        if ty == 10#32 || ty == 11#32 || ty == 15#32 || ty == 16#32 || ty == 17#32 || ty == 18#32
        then 11#64 else 15#64
      step.1 = (if inReg then grTop + grOffs.signExtend 64 else stackPtr) ∧
      step.2.1 = (if inReg then stackPtr else (stackPtr + adv) &&& 0xfffffffffffffff8#64) ∧
      step.2.2.1 = (if grOffs.getLsbD 31 then grOffs + 8#32 else grOffs) ∧
      step.2.2.2 = vrOffs := by
    intro inReg hin
    have hrange : (9#32 ≤ ty && ty ≤ 24#32) = true := by
      rcases hty with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨hlo, hhi⟩ <;>
        try decide
      have hlo' : 9#32 ≤ ty := by bv_omega
      simp [hlo', hhi]
    simp [step, popArgVaStep, hrange, hin]
  have hArmCase :
      (armOff = 0x24#64 ∧ ty = 10#32) ∨
      (armOff = 0x64#64 ∧ ty = 11#32) ∨
      (armOff = 0xa4#64 ∧ ty = 15#32) ∨
      (armOff = 0xe4#64 ∧ ty = 16#32) ∨
      (armOff = 0x124#64 ∧ ty = 17#32) ∨
      (armOff = 0x164#64 ∧ ty = 18#32) ∨
      (armOff = 0x1a4#64 ∧ (ty = 9#32 ∨ ty = 12#32 ∨ ty = 13#32 ∨ ty = 14#32 ∨ (19#32 ≤ ty ∧ ty ≤ 24#32))) := by
    rcases hty with h | h | h | h | h | h | h
    · exact Or.inl ⟨hArm.1 h, h⟩
    · exact Or.inr (Or.inl ⟨hArm.2.1 h, h⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨hArm.2.2.1 h, h⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hArm.2.2.2.1 h, h⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hArm.2.2.2.2.1 h, h⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hArm.2.2.2.2.2.1 h, h⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hArm.2.2.2.2.2.2 h, h⟩)))))
  rcases hArmCase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, hu64⟩ <;>
  · try rw [show popArgEncode 10#32 rawBs = leBytes64 ((word32OfBytesLE rawBs 0).signExtend 64) from rfl]
    try rw [show popArgEncode 11#32 rawBs = leBytes64 ((word32OfBytesLE rawBs 0).zeroExtend 64) from rfl]
    try rw [show popArgEncode 15#32 rawBs = leBytes64 ((word16OfBytesLE rawBs 0).signExtend 64) from rfl]
    try rw [show popArgEncode 16#32 rawBs = leBytes64 ((word16OfBytesLE rawBs 0).zeroExtend 64) from rfl]
    try rw [show popArgEncode 17#32 rawBs = leBytes64 ((rawBs.getD 0 0#8).signExtend 64) from rfl]
    try rw [show popArgEncode 18#32 rawBs = leBytes64 ((rawBs.getD 0 0#8).zeroExtend 64) from rfl]
    try rw [show popArgReadSize 10#32 = 4 from rfl] at hRawLen
    try rw [show popArgReadSize 11#32 = 4 from rfl] at hRawLen
    try rw [show popArgReadSize 15#32 = 2 from rfl] at hRawLen
    try rw [show popArgReadSize 16#32 = 2 from rfl] at hRawLen
    try rw [show popArgReadSize 17#32 = 1 from rfl] at hRawLen
    try rw [show popArgReadSize 18#32 = 1 from rfl] at hRawLen
    try rw [popArgEncode_u64 rawBs hu64]
    try rw [popArgReadSize_u64 hu64] at hRawLen
    sym_steps
    simp only [va_hi_readSlice_8]
    sym_branch hNeg
    · -- `grOffs[31] = true`: update `grOffs + 8`, compare with 0
      sym_steps
      sym_branch hGt
      · -- `0 < (grOffs + 8).toInt`: spill to stack
        have hpos : 0 < (grOffs + 8#32).toInt := slt_zero_toInt hGt
        have ⟨hs1, hs2, hs3, hs4⟩ := hStepEq false (by
          simp only [hNeg, hpos, decide_true, Bool.not_true, Bool.and_false])
        rw [hs1, hs2, hs3, hs4]
        simp only [hNeg, ↓reduceIte]
        sym_steps
        try simp only [write_va_stack]
        try simp only [write_va_grOffs]
        try simp only [writeSlice_full_len (by simp [hOldLen])]
        try simp only [readSlice_full_len hRawLen]
        try rw [popArgAdv_u64 hu64]
        sym_ret
      · -- `¬ (0 < (grOffs + 8).toInt)`: load from `grTop + sxtw(grOffs)`
        have hnpos : ¬ (0 < (grOffs + 8#32).toInt) := slt_zero_toInt_false hGt
        have ⟨hs1, hs2, hs3, hs4⟩ := hStepEq true (by
          simp only [hNeg, hnpos, decide_false, Bool.not_false, Bool.and_true])
        rw [hs1, hs2, hs3, hs4]
        simp only [hNeg, ↓reduceIte]
        sym_steps
        try simp only [write_va_grOffs]
        try simp only [writeSlice_full_len (by simp [hOldLen])]
        try simp only [readSlice_full_len hRawLen]
        sym_ret
    · -- `grOffs[31] = false`: load from `stackPtr`
      have ⟨hs1, hs2, hs3, hs4⟩ := hStepEq false (by simp only [hNeg, Bool.false_and])
      rw [hs1, hs2, hs3, hs4]
      simp only [hNeg, Bool.false_eq_true, ↓reduceIte]
      sym_steps
      try simp only [write_va_stack]
      try simp only [writeSlice_full_len (by simp [hOldLen])]
      try simp only [readSlice_full_len hRawLen]
      try rw [popArgAdv_u64 hu64]
      sym_ret

private theorem pop_arg_dbl_arm_ok
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxExt : SepProp} [SepPersistent ctxExt]
    (hVenExt : pl.veneerAt pop_argAtom.id 0x20c = none)
    (hExt : AbiCallOk onExit (pl.symAddr "__extenddftf2") ctxExt extenddftf2Spec)
    (rb0 rb1 : MachineRegs) (hsp : rb0.sp.toNat % 16 = 0)
    (hcs : CalleeSavedPreserved rb0 rb1) (hx30 : rb1.x30 = rb0.x30) (hsp1 : rb1.sp = rb0.sp)
    (argPtr ap stackPtr grTop vrTop : BitVec 64) (grOffs vrOffs : BitVec 32)
    (dqSrc : Dfrac) (oldArg rawBs : List (BitVec 8))
    (hx0 : rb1.x0 = argPtr) (hx2 : rb1.x2 = ap)
    (hOldLen : oldArg.length = 16) (hRawLen : rawBs.length = 8) :
    let step := popArgVaStep 25#32 stackPtr grTop vrTop grOffs vrOffs
    Reaches onExit (pl.atomAddr pop_argAtom.id + 0x1e4#64)
      (CodeAtomLoaded pop_argAtom pl ∗ RODataAtomLoaded vfprintf_pop_argAtom pl ∗ ctxExt ∗
        regsOwn rb1 ∗
        StackBelow rb0.sp 48 ∗
        aarch64VaListPtsTo ap .full stackPtr grTop vrTop grOffs vrOffs ∗
        ptsTo argPtr .full oldArg ∗
        ptsTo step.1 dqSrc rawBs)
      fun pc' =>
        ⌜pc' = rb0.x30⌝ ∗
        sepExists fun rb' =>
          ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp 48 ∗
          aarch64VaListPtsTo ap .full step.2.1 grTop vrTop step.2.2.1 step.2.2.2 ∗
          ptsTo argPtr .full (popArgEncode 25#32 rawBs) ∗
          ptsTo step.1 dqSrc rawBs := by
  intro step
  have hrbEq : regsOwn rb1 = regsOwn { rb1 with x0 := argPtr, x2 := ap, x30 := rb0.x30, sp := rb0.sp } :=
    congrArg regsOwn (by cases rb1; simp_all)
  rw [hrbEq]
  have hEnc25 : popArgEncode 25#32 rawBs = leBytes128 (f64ToF128 (word64OfBytesLE rawBs 0)) := rfl
  rw [hEnc25]
  dsimp only [aarch64VaListPtsTo]
  have hStepEq : ∀ (inReg : Bool),
      inReg = (vrOffs.getLsbD 31 && !decide (0 < (vrOffs + 16#32).toInt)) →
      step.1 = (if inReg then vrTop + vrOffs.signExtend 64 else stackPtr) ∧
      step.2.1 = (if inReg then stackPtr else (stackPtr + 15#64) &&& 0xfffffffffffffff8#64) ∧
      step.2.2.1 = grOffs ∧
      step.2.2.2 = (if vrOffs.getLsbD 31 then vrOffs + 16#32 else vrOffs) := by
    intro inReg hin; simp [step, popArgVaStep, hin]
  sym_stack_alloc 32
  sym_steps
  sym_branch hNeg
  · sym_steps
    sym_branch hGt
    · have hpos : 0 < (vrOffs + 16#32).toInt := slt_zero_toInt hGt
      have ⟨hs1, hs2, hs3, hs4⟩ := hStepEq false (by
        simp only [hNeg, hpos, decide_true, Bool.not_true, Bool.and_false])
      rw [hs1, hs2, hs3, hs4]
      simp only [hNeg, ↓reduceIte]
      sym_steps
      try simp only [write_va_stack]
      try simp only [readSlice_full_len hRawLen]
      sym_call hExt
      sym_open_inv as ⟨hv0⟩
      sym_steps
      simp only [hv0, extractLsb_zext128]
      try simp only [writeSlice_full_len (by simp [hOldLen])]
      stack_frame join (rb0.sp - 32#64)
      sym_stack_free
      sym_ret
    · have hnpos : ¬ (0 < (vrOffs + 16#32).toInt) := slt_zero_toInt_false hGt
      have ⟨hs1, hs2, hs3, hs4⟩ := hStepEq true (by
        simp only [hNeg, hnpos, decide_false, Bool.not_false, Bool.and_true])
      rw [hs1, hs2, hs3, hs4]
      simp only [hNeg, ↓reduceIte]
      sym_steps
      simp only [va_hi_readSlice_0]
      sym_steps
      try simp only [readSlice_full_len hRawLen]
      sym_call hExt
      sym_open_inv as ⟨hv0⟩
      sym_steps
      simp only [hv0, extractLsb_zext128]
      try simp only [writeSlice_full_len (by simp [hOldLen])]
      stack_frame join (rb0.sp - 32#64)
      sym_stack_free
      sym_ret
  · have ⟨hs1, hs2, hs3, hs4⟩ := hStepEq false (by simp only [hNeg, Bool.false_and])
    rw [hs1, hs2, hs3, hs4]
    simp only [hNeg, Bool.false_eq_true, ↓reduceIte]
    sym_steps
    try simp only [write_va_stack]
    try simp only [readSlice_full_len hRawLen]
    sym_call hExt
    sym_open_inv as ⟨hv0⟩
    sym_steps
    simp only [hv0, extractLsb_zext128]
    try simp only [writeSlice_full_len (by simp [hOldLen])]
    stack_frame join (rb0.sp - 32#64)
    sym_stack_free
    sym_ret

private theorem pop_arg_ldbl_arm_ok
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxExt : SepProp} [SepPersistent ctxExt]
    (rb0 rb1 : MachineRegs) (hcs : CalleeSavedPreserved rb0 rb1) (hx30 : rb1.x30 = rb0.x30)
    (argPtr ap stackPtr grTop vrTop : BitVec 64) (grOffs vrOffs : BitVec 32)
    (dqSrc : Dfrac) (oldArg rawBs : List (BitVec 8))
    (hx0 : rb1.x0 = argPtr) (hx2 : rb1.x2 = ap)
    (hOldLen : oldArg.length = 16) (hRawLen : rawBs.length = 16) :
    let step := popArgVaStep 26#32 stackPtr grTop vrTop grOffs vrOffs
    Reaches onExit (pl.atomAddr pop_argAtom.id + 0x23c#64)
      (CodeAtomLoaded pop_argAtom pl ∗ RODataAtomLoaded vfprintf_pop_argAtom pl ∗ ctxExt ∗
        regsOwn rb1 ∗ StackBelow rb0.sp 48 ∗
        aarch64VaListPtsTo ap .full stackPtr grTop vrTop grOffs vrOffs ∗
        ptsTo argPtr .full oldArg ∗
        ptsTo step.1 dqSrc rawBs)
      fun pc' =>
        ⌜pc' = rb0.x30⌝ ∗
        sepExists fun rb' =>
          ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp 48 ∗
          aarch64VaListPtsTo ap .full step.2.1 grTop vrTop step.2.2.1 step.2.2.2 ∗
          ptsTo argPtr .full (popArgEncode 26#32 rawBs) ∗
          ptsTo step.1 dqSrc rawBs := by
  intro step
  have hEnc26 : popArgEncode 26#32 rawBs = leBytes128 (word128OfBytesLE rawBs 0) := rfl
  rw [hEnc26]
  dsimp only [aarch64VaListPtsTo]
  have hStepEq : ∀ (inReg : Bool),
      inReg = (vrOffs.getLsbD 31 && !decide (0 < (vrOffs + 16#32).toInt)) →
      step.1 = (if inReg then vrTop + vrOffs.signExtend 64 else (stackPtr + 15#64) &&& 0xfffffffffffffff0#64) ∧
      step.2.1 = (if inReg then stackPtr else ((stackPtr + 15#64) &&& 0xfffffffffffffff0#64) + 16#64) ∧
      step.2.2.1 = grOffs ∧
      step.2.2.2 = (if vrOffs.getLsbD 31 then vrOffs + 16#32 else vrOffs) := by
    intro inReg hin; simp [step, popArgVaStep, hin]
  sym_steps
  sym_branch hNeg
  · sym_steps
    sym_branch hGt
    · have hpos : 0 < (vrOffs + 16#32).toInt := slt_zero_toInt hGt
      have ⟨hs1, hs2, hs3, hs4⟩ := hStepEq false (by
        simp only [hNeg, hpos, decide_true, Bool.not_true, Bool.and_false])
      rw [hs1, hs2, hs3, hs4]
      simp only [hNeg, ↓reduceIte]
      sym_steps
      try simp only [write_va_stack]
      try simp only [writeSlice_full_len (by simp [hOldLen])]
      try simp only [readSlice_full_len hRawLen]
      try rw [popArgAdv_u64 hu64]
      sym_ret
    · have hnpos : ¬ (0 < (vrOffs + 16#32).toInt) := slt_zero_toInt_false hGt
      have ⟨hs1, hs2, hs3, hs4⟩ := hStepEq true (by
        simp only [hNeg, hnpos, decide_false, Bool.not_false, Bool.and_true])
      rw [hs1, hs2, hs3, hs4]
      simp only [hNeg, ↓reduceIte]
      sym_steps
      simp only [va_hi_readSlice_0]
      sym_steps
      try simp only [writeSlice_full_len (by simp [hOldLen])]
      try simp only [readSlice_full_len hRawLen]
      sym_ret
  · have ⟨hs1, hs2, hs3, hs4⟩ := hStepEq false (by simp only [hNeg, Bool.false_and])
    rw [hs1, hs2, hs3, hs4]
    simp only [hNeg, Bool.false_eq_true, ↓reduceIte]
    sym_steps
    try simp only [write_va_stack]
    try simp only [writeSlice_full_len (by simp [hOldLen])]
    try simp only [readSlice_full_len hRawLen]
    sym_ret

/-! ## 4. Top-Level `pop_arg` Jump-Table Proof -/

private theorem pop_arg_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxExt : SepProp} [SepPersistent ctxExt]
    (hVenExt : pl.veneerAt pop_argAtom.id 0x20c = none)
    (hExt : AbiCallOk onExit (pl.symAddr "__extenddftf2") ctxExt extenddftf2Spec)
    (argPtr ap stackPtr grTop vrTop : BitVec 64)
    (ty grOffs vrOffs : BitVec 32) (dqSrc : Dfrac)
    (oldArg rawBs : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr pop_argAtom.id)
      (CodeAtomLoaded pop_argAtom pl ∗ RODataAtomLoaded vfprintf_pop_argAtom pl ∗ ctxExt)
      (popArgSpec argPtr ap stackPtr grTop vrTop ty grOffs vrOffs dqSrc oldArg rawBs) := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [popArgSpec]
  sym_open_inv as ⟨hx0, hty1, hx2, hOldLen, hRawLen⟩
  sym_steps
  -- At `b.hi 0x280` (`ty - 9 > 17`)
  sym_branch hHi
  · -- Out of range (`ty < 9 ∨ ty > 26`): immediate `ret`
    have hOob : ¬ (9#32 ≤ ty ∧ ty ≤ 26#32) := by
      have h := of_decide_eq_true hHi
      rw [hty1] at h
      bv_omega
    have hW0 : popArgWriteSize ty = 0 := by
      unfold popArgWriteSize
      split
      · rename_i hc; simp only [Bool.or_eq_true, beq_iff_eq] at hc; exfalso; apply hOob; rcases hc with rfl | rfl <;> decide
      · split
        · rename_i hc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; exfalso; exact hOob ⟨hc.1, by bv_omega⟩
        · rfl
    have hR0 : popArgReadSize ty = 0 := by
      unfold popArgReadSize
      split
      · rename_i hc; simp only [Bool.or_eq_true, beq_iff_eq] at hc; exfalso; apply hOob; rcases hc with rfl | rfl <;> decide
      · split
        · rename_i hc; simp only [Bool.or_eq_true, beq_iff_eq] at hc; exfalso; apply hOob; rcases hc with rfl | rfl <;> decide
        · split
          · rename_i hc; simp only [Bool.or_eq_true, beq_iff_eq] at hc; exfalso; apply hOob; rcases hc with rfl | rfl <;> decide
          · split
            · rename_i hc; simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
              exfalso; apply hOob
              rcases hc with ((((rfl | rfl) | rfl) | rfl) | ⟨h1, h2⟩) | rfl <;> first | decide | exact ⟨by bv_omega, by bv_omega⟩
            · split
              · rename_i hc; simp only [beq_iff_eq] at hc; subst hc; exfalso; exact hOob (by decide)
              · rfl
    have hStepId : popArgVaStep ty stackPtr grTop vrTop grOffs vrOffs =
        (0#64, stackPtr, grOffs, vrOffs) := by
      unfold popArgVaStep
      have h1 : (9#32 ≤ ty && ty ≤ 24#32) = false := by
        cases h : (9#32 ≤ ty && ty ≤ 24#32)
        · rfl
        · exfalso
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h
          exact hOob ⟨h.1, by bv_omega⟩
      have h2 : (ty == 25#32) = false := beq_eq_false_iff_ne.mpr (fun h => hOob (by subst h; decide))
      have h3 : (ty == 26#32) = false := beq_eq_false_iff_ne.mpr (fun h => hOob (by subst h; decide))
      simp [h1, h2, h3]
    simp only [hW0, hR0, ↓reduceIte, hStepId]
    sym_steps
    sym_ret
  · -- In range (`9 ≤ ty ≤ 26`): 18-way jump table dispatch
    have hIn : (ty - 9#32).toNat < 18 := by
      have h := of_decide_eq_false hHi
      rw [hty1] at h
      bv_omega
    have hIdx64 : (BitVec.zeroExtend 64 (rb0.x1.truncate 32 - BitVec.truncate 32 9#64)).toNat < 18 := by
      change (BitVec.zeroExtend 64 (rb0.x1.truncate 32 - 9#32)).toNat < 18
      rw [hty1, BitVec.zeroExtend, BitVec.toNat_setWidth]
      have hlt : (ty - 9#32).toNat < 2 ^ 64 := by omega
      rw [Nat.mod_eq_of_lt hlt]; exact hIn
    sym_br_table (BitVec.zeroExtend 64 (rb0.x1.truncate 32 - BitVec.truncate 32 9#64)) hIdx64
    -- 18 cases: ty = 9..26
    · have htyVal : ty = 9#32 := by rw [← hty1]; bv_omega
      subst htyVal
      rw [show popArgWriteSize 9#32 = 8 from rfl] at hOldLen
      simp only [show popArgWriteSize 9#32 = 8 from rfl, show popArgReadSize 9#32 = 8 from rfl,
        ite_ne_zero_8]; sym_bind_regs rbArm
      exact Reaches.mono_pre (by sep_perm) (pop_arg_gp_arm_ok onExit pl (ctxExt := ctxExt) 0x1a4#64 9#32 (by simp) (by simp)
        rb0 rbArm {} argPtr ap stackPtr grTop vrTop grOffs vrOffs dqSrc oldArg rawBs hx0 hx2 rfl hOldLen hRawLen)
    · have htyVal : ty = 10#32 := by rw [← hty1]; bv_omega
      subst htyVal
      rw [show popArgWriteSize 10#32 = 8 from rfl] at hOldLen
      simp only [show popArgWriteSize 10#32 = 8 from rfl, show popArgReadSize 10#32 = 4 from rfl,
        ite_ne_zero_4, ite_ne_zero_8]; sym_bind_regs rbArm
      exact Reaches.mono_pre (by sep_perm) (pop_arg_gp_arm_ok onExit pl (ctxExt := ctxExt) 0x24#64 10#32 (by simp) (by simp)
        rb0 rbArm {} argPtr ap stackPtr grTop vrTop grOffs vrOffs dqSrc oldArg rawBs hx0 hx2 rfl hOldLen hRawLen)
    · have htyVal : ty = 11#32 := by rw [← hty1]; bv_omega
      subst htyVal
      rw [show popArgWriteSize 11#32 = 8 from rfl] at hOldLen
      simp only [show popArgWriteSize 11#32 = 8 from rfl, show popArgReadSize 11#32 = 4 from rfl,
        ite_ne_zero_4, ite_ne_zero_8]; sym_bind_regs rbArm
      exact Reaches.mono_pre (by sep_perm) (pop_arg_gp_arm_ok onExit pl (ctxExt := ctxExt) 0x64#64 11#32 (by simp) (by simp)
        rb0 rbArm {} argPtr ap stackPtr grTop vrTop grOffs vrOffs dqSrc oldArg rawBs hx0 hx2 rfl hOldLen hRawLen)
    · have htyVal : ty = 12#32 := by rw [← hty1]; bv_omega
      subst htyVal
      rw [show popArgWriteSize 12#32 = 8 from rfl] at hOldLen
      simp only [show popArgWriteSize 12#32 = 8 from rfl, show popArgReadSize 12#32 = 8 from rfl,
        ite_ne_zero_8]; sym_bind_regs rbArm
      exact Reaches.mono_pre (by sep_perm) (pop_arg_gp_arm_ok onExit pl (ctxExt := ctxExt) 0x1a4#64 12#32 (by simp) (by simp)
        rb0 rbArm {} argPtr ap stackPtr grTop vrTop grOffs vrOffs dqSrc oldArg rawBs hx0 hx2 rfl hOldLen hRawLen)
    · have htyVal : ty = 13#32 := by rw [← hty1]; bv_omega
      subst htyVal
      rw [show popArgWriteSize 13#32 = 8 from rfl] at hOldLen
      simp only [show popArgWriteSize 13#32 = 8 from rfl, show popArgReadSize 13#32 = 8 from rfl,
        ite_ne_zero_8]; sym_bind_regs rbArm
      exact Reaches.mono_pre (by sep_perm) (pop_arg_gp_arm_ok onExit pl (ctxExt := ctxExt) 0x1a4#64 13#32 (by simp) (by simp)
        rb0 rbArm {} argPtr ap stackPtr grTop vrTop grOffs vrOffs dqSrc oldArg rawBs hx0 hx2 rfl hOldLen hRawLen)
    · have htyVal : ty = 14#32 := by rw [← hty1]; bv_omega
      subst htyVal
      rw [show popArgWriteSize 14#32 = 8 from rfl] at hOldLen
      simp only [show popArgWriteSize 14#32 = 8 from rfl, show popArgReadSize 14#32 = 8 from rfl,
        ite_ne_zero_8]; sym_bind_regs rbArm
      exact Reaches.mono_pre (by sep_perm) (pop_arg_gp_arm_ok onExit pl (ctxExt := ctxExt) 0x1a4#64 14#32 (by simp) (by simp)
        rb0 rbArm {} argPtr ap stackPtr grTop vrTop grOffs vrOffs dqSrc oldArg rawBs hx0 hx2 rfl hOldLen hRawLen)
    · have htyVal : ty = 15#32 := by rw [← hty1]; bv_omega
      subst htyVal
      rw [show popArgWriteSize 15#32 = 8 from rfl] at hOldLen
      simp only [show popArgWriteSize 15#32 = 8 from rfl, show popArgReadSize 15#32 = 2 from rfl,
        ite_ne_zero_2, ite_ne_zero_8]; sym_bind_regs rbArm
      exact Reaches.mono_pre (by sep_perm) (pop_arg_gp_arm_ok onExit pl (ctxExt := ctxExt) 0xa4#64 15#32 (by simp) (by simp)
        rb0 rbArm {} argPtr ap stackPtr grTop vrTop grOffs vrOffs dqSrc oldArg rawBs hx0 hx2 rfl hOldLen hRawLen)
    · have htyVal : ty = 16#32 := by rw [← hty1]; bv_omega
      subst htyVal
      rw [show popArgWriteSize 16#32 = 8 from rfl] at hOldLen
      simp only [show popArgWriteSize 16#32 = 8 from rfl, show popArgReadSize 16#32 = 2 from rfl,
        ite_ne_zero_2, ite_ne_zero_8]; sym_bind_regs rbArm
      exact Reaches.mono_pre (by sep_perm) (pop_arg_gp_arm_ok onExit pl (ctxExt := ctxExt) 0xe4#64 16#32 (by simp) (by simp)
        rb0 rbArm {} argPtr ap stackPtr grTop vrTop grOffs vrOffs dqSrc oldArg rawBs hx0 hx2 rfl hOldLen hRawLen)
    · have htyVal : ty = 17#32 := by rw [← hty1]; bv_omega
      subst htyVal
      rw [show popArgWriteSize 17#32 = 8 from rfl] at hOldLen
      simp only [show popArgWriteSize 17#32 = 8 from rfl, show popArgReadSize 17#32 = 1 from rfl,
        ite_ne_zero_1, ite_ne_zero_8]; sym_bind_regs rbArm
      exact Reaches.mono_pre (by sep_perm) (pop_arg_gp_arm_ok onExit pl (ctxExt := ctxExt) 0x124#64 17#32 (by simp) (by simp)
        rb0 rbArm {} argPtr ap stackPtr grTop vrTop grOffs vrOffs dqSrc oldArg rawBs hx0 hx2 rfl hOldLen hRawLen)
    · have htyVal : ty = 18#32 := by rw [← hty1]; bv_omega
      subst htyVal
      rw [show popArgWriteSize 18#32 = 8 from rfl] at hOldLen
      simp only [show popArgWriteSize 18#32 = 8 from rfl, show popArgReadSize 18#32 = 1 from rfl,
        ite_ne_zero_1, ite_ne_zero_8]; sym_bind_regs rbArm
      exact Reaches.mono_pre (by sep_perm) (pop_arg_gp_arm_ok onExit pl (ctxExt := ctxExt) 0x164#64 18#32 (by simp) (by simp)
        rb0 rbArm {} argPtr ap stackPtr grTop vrTop grOffs vrOffs dqSrc oldArg rawBs hx0 hx2 rfl hOldLen hRawLen)
    · have htyVal : ty = 19#32 := by rw [← hty1]; bv_omega
      subst htyVal
      rw [show popArgWriteSize 19#32 = 8 from rfl] at hOldLen
      simp only [show popArgWriteSize 19#32 = 8 from rfl, show popArgReadSize 19#32 = 8 from rfl,
        ite_ne_zero_8]; sym_bind_regs rbArm
      exact Reaches.mono_pre (by sep_perm) (pop_arg_gp_arm_ok onExit pl (ctxExt := ctxExt) 0x1a4#64 19#32 (by decide) (by decide)
        rb0 rbArm {} argPtr ap stackPtr grTop vrTop grOffs vrOffs dqSrc oldArg rawBs hx0 hx2 rfl hOldLen hRawLen)
    · have htyVal : ty = 20#32 := by rw [← hty1]; bv_omega
      subst htyVal
      rw [show popArgWriteSize 20#32 = 8 from rfl] at hOldLen
      simp only [show popArgWriteSize 20#32 = 8 from rfl, show popArgReadSize 20#32 = 8 from rfl,
        ite_ne_zero_8]; sym_bind_regs rbArm
      exact Reaches.mono_pre (by sep_perm) (pop_arg_gp_arm_ok onExit pl (ctxExt := ctxExt) 0x1a4#64 20#32 (by decide) (by decide)
        rb0 rbArm {} argPtr ap stackPtr grTop vrTop grOffs vrOffs dqSrc oldArg rawBs hx0 hx2 rfl hOldLen hRawLen)
    · have htyVal : ty = 21#32 := by rw [← hty1]; bv_omega
      subst htyVal
      rw [show popArgWriteSize 21#32 = 8 from rfl] at hOldLen
      simp only [show popArgWriteSize 21#32 = 8 from rfl, show popArgReadSize 21#32 = 8 from rfl,
        ite_ne_zero_8]; sym_bind_regs rbArm
      exact Reaches.mono_pre (by sep_perm) (pop_arg_gp_arm_ok onExit pl (ctxExt := ctxExt) 0x1a4#64 21#32 (by decide) (by decide)
        rb0 rbArm {} argPtr ap stackPtr grTop vrTop grOffs vrOffs dqSrc oldArg rawBs hx0 hx2 rfl hOldLen hRawLen)
    · have htyVal : ty = 22#32 := by rw [← hty1]; bv_omega
      subst htyVal
      rw [show popArgWriteSize 22#32 = 8 from rfl] at hOldLen
      simp only [show popArgWriteSize 22#32 = 8 from rfl, show popArgReadSize 22#32 = 8 from rfl,
        ite_ne_zero_8]; sym_bind_regs rbArm
      exact Reaches.mono_pre (by sep_perm) (pop_arg_gp_arm_ok onExit pl (ctxExt := ctxExt) 0x1a4#64 22#32 (by decide) (by decide)
        rb0 rbArm {} argPtr ap stackPtr grTop vrTop grOffs vrOffs dqSrc oldArg rawBs hx0 hx2 rfl hOldLen hRawLen)
    · have htyVal : ty = 23#32 := by rw [← hty1]; bv_omega
      subst htyVal
      rw [show popArgWriteSize 23#32 = 8 from rfl] at hOldLen
      simp only [show popArgWriteSize 23#32 = 8 from rfl, show popArgReadSize 23#32 = 8 from rfl,
        ite_ne_zero_8]; sym_bind_regs rbArm
      exact Reaches.mono_pre (by sep_perm) (pop_arg_gp_arm_ok onExit pl (ctxExt := ctxExt) 0x1a4#64 23#32 (by decide) (by decide)
        rb0 rbArm {} argPtr ap stackPtr grTop vrTop grOffs vrOffs dqSrc oldArg rawBs hx0 hx2 rfl hOldLen hRawLen)
    · have htyVal : ty = 24#32 := by rw [← hty1]; bv_omega
      subst htyVal
      rw [show popArgWriteSize 24#32 = 8 from rfl] at hOldLen
      simp only [show popArgWriteSize 24#32 = 8 from rfl, show popArgReadSize 24#32 = 8 from rfl,
        ite_ne_zero_8]; sym_bind_regs rbArm
      exact Reaches.mono_pre (by sep_perm) (pop_arg_gp_arm_ok onExit pl (ctxExt := ctxExt) 0x1a4#64 24#32 (by decide) (by decide)
        rb0 rbArm {} argPtr ap stackPtr grTop vrTop grOffs vrOffs dqSrc oldArg rawBs hx0 hx2 rfl hOldLen hRawLen)
    · have htyVal : ty = 25#32 := by rw [← hty1]; bv_omega
      subst htyVal
      rw [show popArgWriteSize 25#32 = 16 from rfl] at hOldLen
      rw [show popArgReadSize 25#32 = 8 from rfl] at hRawLen
      simp only [show popArgWriteSize 25#32 = 16 from rfl, show popArgReadSize 25#32 = 8 from rfl,
        ite_ne_zero_8, ite_ne_zero_16]; sym_bind_regs rbArm
      exact Reaches.mono_pre (by sep_perm) (pop_arg_dbl_arm_ok onExit pl hVenExt hExt
        rb0 rbArm hsp {} rfl rfl argPtr ap stackPtr grTop vrTop grOffs vrOffs dqSrc oldArg rawBs hx0 hx2 hOldLen hRawLen)
    · have htyVal : ty = 26#32 := by rw [← hty1]; bv_omega
      subst htyVal
      rw [show popArgWriteSize 26#32 = 16 from rfl] at hOldLen
      rw [show popArgReadSize 26#32 = 16 from rfl] at hRawLen
      simp only [show popArgWriteSize 26#32 = 16 from rfl, show popArgReadSize 26#32 = 16 from rfl,
        ite_ne_zero_16]; sym_bind_regs rbArm
      exact Reaches.mono_pre (by sep_perm) (pop_arg_ldbl_arm_ok onExit pl (ctxExt := ctxExt)
        rb0 rbArm {} rfl argPtr ap stackPtr grTop vrTop grOffs vrOffs dqSrc oldArg rawBs hx0 hx2 hOldLen hRawLen)

/-! ## 5. Public Interface -/

public section

/-- Persistent code and jump-table rodata context for `pop_arg`. -/
@[expose] def printfPopArgCodeCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded pop_argAtom pl ∗
  RODataAtomLoaded vfprintf_pop_argAtom pl

instance instSepPersistentPrintfPopArgCodeCtx (pl : LinkPlacement) :
    SepPersistent (printfPopArgCodeCtx pl) := by
  unfold printfPopArgCodeCtx; infer_instance

/-- Layout-generic placement predicates for `pop_arg`. -/
@[expose] def PrintfPopArgPlacement (pl : LinkPlacement) : Prop :=
  pl.symAddr "pop_arg" = pl.atomAddr pop_argAtom.id ∧
  pl.veneerAt pop_argAtom.id 0x20c = none

/-- Compositional interface for `pop_arg`. -/
structure PrintfPopArgIface (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) where
  Ctx : SepProp
  [isPers : SepPersistent Ctx]
  pop_arg_ok : ∀ argPtr ap stackPtr grTop vrTop ty grOffs vrOffs dqSrc oldArg rawBs,
    AbiCallOk onExit (pl.symAddr "pop_arg") Ctx
      (popArgSpec argPtr ap stackPtr grTop vrTop ty grOffs vrOffs dqSrc oldArg rawBs)

attribute [instance] PrintfPopArgIface.isPers

/-- Build `PrintfPopArgIface` from `PrintfPopArgPlacement` and `__extenddftf2`. -/
def mkPrintfPopArgIface (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxExt : SepProp} [SepPersistent ctxExt]
    (hPl : PrintfPopArgPlacement pl)
    (hExt : AbiCallOk onExit (pl.symAddr "__extenddftf2") ctxExt extenddftf2Spec) :
    PrintfPopArgIface onExit pl where
  Ctx := printfPopArgCodeCtx pl ∗ ctxExt
  pop_arg_ok argPtr ap stackPtr grTop vrTop ty grOffs vrOffs dqSrc oldArg rawBs := by
    rw [hPl.1]
    have h := pop_arg_atom_ok onExit pl hPl.2 hExt
      argPtr ap stackPtr grTop vrTop ty grOffs vrOffs dqSrc oldArg rawBs
    exact AbiCallOk.mono_ctx (by unfold printfPopArgCodeCtx; sep_perm) h

theorem mkPrintfPopArgIface_ctx (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxExt : SepProp} [SepPersistent ctxExt]
    (hPl : PrintfPopArgPlacement pl)
    (hExt : AbiCallOk onExit (pl.symAddr "__extenddftf2") ctxExt extenddftf2Spec) :
    (mkPrintfPopArgIface onExit pl hPl hExt).Ctx = printfPopArgCodeCtx pl ∗ ctxExt := by rfl


@[fn_spec "pop_arg"]
theorem pop_arg_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctxExt : SepProp} [SepPersistent ctxExt]
    (hsym : pl.symAddr "pop_arg" = pl.atomAddr pop_argAtom.id)
    (hVenExt : pl.veneerAt pop_argAtom.id 0x20c = none)
    (hExt : AbiCallOk onExit (pl.symAddr "__extenddftf2") ctxExt extenddftf2Spec)
    (argPtr ap stackPtr grTop vrTop : BitVec 64)
    (ty grOffs vrOffs : BitVec 32) (dqSrc : Dfrac)
    (oldArg rawBs : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr "pop_arg")
      (CodeAtomLoaded pop_argAtom pl ∗ RODataAtomLoaded vfprintf_pop_argAtom pl ∗ ctxExt)
      (popArgSpec argPtr ap stackPtr grTop vrTop ty grOffs vrOffs dqSrc oldArg rawBs) := by
  rw [hsym]
  exact pop_arg_atom_ok onExit pl hVenExt hExt
    argPtr ap stackPtr grTop vrTop ty grOffs vrOffs dqSrc oldArg rawBs

end

end VerifiedLibraries.MuslRust
