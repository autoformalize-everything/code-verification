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
public import VerifiedLibraries.MuslRust.Proofs.Floatscan.DecfloatShiftRight
import VerifiedLibraries.MuslRust.Proofs.Floatscan.DecfloatShiftLeftPure
public import VerifiedLibraries.MuslRust.Generated.MuslRustAtoms

set_option autoImplicit false
set_option maxHeartbeats 600000

/-!
# Musl `decfloat` Shift-Left Machine Proof (`+040c..+0520`)

Verifies the shift-left normalization loop (`+040c..+0520`) of `decfloatAtom`,
executing `decfloatShiftLeftFuel ... 6000` and chaining into `decfloat_shift_right_524_ok`.
-/

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.Pure
open VerifiedLibraries.MuslRust

namespace VerifiedLibraries.MuslRust

/-- Persistent code context for the shift-left loop (`+040c..+0520`) chaining into `decfloat_shift_right_524_ok`. -/
@[expose] public def decfloatShiftLeftCode (pl : LinkPlacement) : SepProp :=
  decfloatShiftCode pl ∗ CodeAtomLoaded decfloatAtom pl

public instance instSepPersistentDecfloatShiftLeftCode (pl : LinkPlacement) :
    SepPersistent (decfloatShiftLeftCode pl) := by
  unfold decfloatShiftLeftCode; infer_instance

private theorem decfloatAtom_id_eq : (⟨"floatscan", 4⟩ : AtomId) = decfloatAtom.id := rfl

private theorem mul29_tmp_lt (x c : BitVec 32) (hx : x.toNat < 2 ^ 30) (hc : c.toNat < 2 ^ 30) :
    (BitVec.zeroExtend 64 c + (BitVec.zeroExtend 64 x <<< 29)).toNat < 2 ^ 59 + 2 ^ 30 := by
  bv_omega

private theorem trunc32_zext64_or (x y : BitVec 32) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 x ||| BitVec.zeroExtend 64 y) = x ||| y := by
  ext i hi; simp [BitVec.truncate, BitVec.zeroExtend]

public theorem trunc32_mov32_inner (x : BitVec 32) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) ||| BitVec.zeroExtend 64 x) = x := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate, BitVec.zeroExtend]

public theorem trunc32_mov32_outer (x : BitVec 32) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) ||| BitVec.zeroExtend 64 x))) = x := by
  rw [trunc32_zext64, trunc32_mov32_inner]

private theorem mul29Step_of_le (x c : BitVec 32)
    (hle : BitVec.zeroExtend 64 c + (BitVec.zeroExtend 64 x <<< 29) ≤ 1000000000#64) :
    decfloatMul29Step x c = (BitVec.truncate 32 (BitVec.zeroExtend 64 c + (BitVec.zeroExtend 64 x <<< 29)), 0#32) := by
  unfold decfloatMul29Step; simp [hle]

private theorem mul29Step_of_gt (x c : BitVec 32)
    (hgt : ¬ (BitVec.zeroExtend 64 c + (BitVec.zeroExtend 64 x <<< 29) ≤ 1000000000#64)) :
    let tmp := BitVec.zeroExtend 64 c + (BitVec.zeroExtend 64 x <<< 29)
    let q := BitVec.truncate 32 (BitVec.ofNat 64 (tmp.toNat / 1000000000))
    decfloatMul29Step x c = (BitVec.truncate 32 tmp - q * 1000000000#32, q) := by
  unfold decfloatMul29Step; simp [hgt]

private theorem mul29Step_bounds (x c nv carry' : BitVec 32) (hx : x.toNat < 2 ^ 30) (hc : c.toNat < 2 ^ 30)
    (heq : decfloatMul29Step x c = (nv, carry')) :
    nv.toNat < 2 ^ 30 ∧ carry'.toNat < 2 ^ 30 := by
  have hlt := mul29_tmp_lt x c hx hc
  unfold decfloatMul29Step at heq
  dsimp only at heq
  split at heq
  · rename_i hle
    rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    have hleN : (BitVec.zeroExtend 64 c + (BitVec.zeroExtend 64 x <<< 29)).toNat ≤ 1000000000 := by
      simpa [BitVec.le_def] using hle
    refine ⟨?_, by decide⟩
    simp only [BitVec.truncate, BitVec.toNat_setWidth]; omega
  · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    generalize hTmpDef : BitVec.zeroExtend 64 c + (BitVec.zeroExtend 64 x <<< 29) = tmp at hlt ⊢
    have hqLt : tmp.toNat / 1000000000 < 2 ^ 30 := by
      have : (2 ^ 30 : Nat) * 1000000000 > 2 ^ 59 + 2 ^ 30 := by decide
      omega
    have hqVal : (BitVec.truncate 32 (BitVec.ofNat 64 (tmp.toNat / 1000000000))).toNat = tmp.toNat / 1000000000 := by
      simp only [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    refine ⟨?_, by omega⟩
    have hmodLt : tmp.toNat % 1000000000 < 1000000000 := Nat.mod_lt _ (by decide)
    have hrem : (BitVec.truncate 32 tmp - BitVec.truncate 32 (BitVec.ofNat 64 (tmp.toNat / 1000000000)) * 1000000000#32).toNat =
        tmp.toNat % 1000000000 := by
      have hdiv : tmp.toNat = (tmp.toNat / 1000000000) * 1000000000 + tmp.toNat % 1000000000 := by omega
      have hmodEq : (BitVec.truncate 32 tmp - BitVec.truncate 32 (BitVec.ofNat 64 (tmp.toNat / 1000000000)) * 1000000000#32) =
          BitVec.ofNat 32 (tmp.toNat % 1000000000) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub, BitVec.toNat_mul, hqVal]
        simp only [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (by omega : tmp.toNat % 1000000000 < 2 ^ 32)]
        have h1e9m : (1000000000 : Nat) % 2 ^ 32 = 1000000000 := by decide
        rw [h1e9m]
        have hcong : (2 ^ 32 - (tmp.toNat / 1000000000 * 1000000000) % 2 ^ 32 + tmp.toNat % 2 ^ 32) % 2 ^ 32 =
            tmp.toNat % 1000000000 := by
          have : tmp.toNat % 2 ^ 32 = ((tmp.toNat / 1000000000 * 1000000000) % 2 ^ 32 + tmp.toNat % 1000000000) % 2 ^ 32 := by
            conv => lhs; rw [hdiv]
            rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : tmp.toNat % 1000000000 < 2 ^ 32)]
          rw [this]; omega
        exact hcong
      rw [hmodEq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega

/-- Opaque finish-of-iteration helper so `sym_steps` never reduces `if carryF = 0` to `Bool.rec`. -/
private def dfSlFinish (aC : Nat) (rpC e2C : BitVec 32)
    (st : List (BitVec 32) × Nat × BitVec 32) :
    List (BitVec 32) × Nat × Nat × BitVec 32 × BitVec 32 :=
  let (arr1, z1, carryF) := st
  if carryF = 0#32 then (arr1, aC, z1, rpC, e2C - 29#32)
  else
    let a' := (aC + 2047) % 2048
    let rp' := rpC + 9#32
    if z1 = a' then
      let prev := (z1 + 2047) % 2048
      let prev2 := (prev + 2047) % 2048
      let arr2 := ringSet arr1 prev2 (ringGet arr1 prev2 ||| ringGet arr1 prev)
      (ringSet arr2 a' carryF, a', prev, rp', e2C - 29#32)
    else (ringSet arr1 a' carryF, a', z1, rp', e2C - 29#32)

/-- Single outer shift-left iteration (`+04f0` -> `+0454..+04d0` -> `+04d4`), parametric in frame `RFrame`
    and continuation `Q` so the inner loop has only 4 spatial atoms and zero fuel/rounding expressions. -/
private theorem decfloat_shift_left_once_4f0_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (arrC : List (BitVec 32)) (aC zC : Nat) (rpC e2C emin : BitVec 32)
    (rb0 rb4 : MachineRegs) (RFrame : SepProp) (Q : BitVec 64 → SepProp)
    (hArrBd : (rb0.sp - 0x2000#64).toNat + 8192 ≤ 2 ^ 64)
    (hInvC : RingInv arrC aC zC rpC)
    (hsp4 : rb4.sp = rb0.sp - 0x20b0#64)
    (hx8_4 : rb4.x8 = 1000000000#64)
    (hx9_4 : rb4.x9 = 0x0044b82fa09b5a53#64)
    (hw10_4 : BitVec.truncate 32 rb4.x10 = 10384592#32)
    (hw19_4 : BitVec.truncate 32 rb4.x19 = emin)
    (hw20_4 : BitVec.truncate 32 rb4.x20 = BitVec.ofNat 32 zC)
    (hx22_4 : rb4.x22 = rb0.sp - 0x2000#64)
    (hw23_4 : BitVec.truncate 32 rb4.x23 = BitVec.ofNat 32 aC)
    (hw24_4 : BitVec.truncate 32 rb4.x24 = rpC)
    (hw28_4 : BitVec.truncate 32 rb4.x28 = e2C)
    (hSimd4 : CalleeSavedSimd rb0 rb4)
    (arrF : List (BitVec 32)) (aF zF : Nat) (rpF e2F : BitVec 32)
    (hOnceRes : decfloatShiftLeftOnce arrC aC zC rpC e2C = (arrF, aF, zF, rpF, e2F))
    (hCont : ∀ rbN : MachineRegs,
      rbN.sp = rb0.sp - 0x20b0#64 →
      rbN.x8 = 1000000000#64 →
      rbN.x9 = 0x0044b82fa09b5a53#64 →
      BitVec.truncate 32 rbN.x10 = 10384592#32 →
      BitVec.truncate 32 rbN.x19 = emin →
      BitVec.truncate 32 rbN.x20 = BitVec.ofNat 32 zF →
      rbN.x22 = rb0.sp - 0x2000#64 →
      BitVec.truncate 32 rbN.x23 = BitVec.ofNat 32 aF →
      BitVec.truncate 32 rbN.x24 = rpF →
      BitVec.truncate 32 rbN.x28 = e2F →
      CalleeSavedSimd rb0 rbN →
      Reaches onExit (pl.atomAddr decfloatAtom.id + 0x4d4#64)
        (CodeAtomLoaded decfloatAtom pl ∗ regsOwn rbN ∗
          ptsToWords32 (rb0.sp - 0x2000#64) arrF ∗ RFrame) Q) :
    Reaches onExit (pl.atomAddr decfloatAtom.id + 0x4f0#64)
      (CodeAtomLoaded decfloatAtom pl ∗ regsOwn rb4 ∗
        ptsToWords32 (rb0.sp - 0x2000#64) arrC ∗ RFrame) Q := by
  have haMod : aC % 2048 = aC := Nat.mod_eq_of_lt hInvC.ha
  have hzMod : zC % 2048 = zC := Nat.mod_eq_of_lt hInvC.hz
  have hrb4 : rb4 = { rb4 with sp := rb0.sp - 0x20b0#64, x8 := 1000000000#64, x9 := 0x0044b82fa09b5a53#64, x22 := rb0.sp - 0x2000#64 } := by
    cases rb4; simp only [MachineRegs.mk.injEq, true_and, and_true]; exact ⟨hx8_4, hx9_4, hx22_4, hsp4⟩
  sep_apply (Entails.of_eq (congrArg regsOwn hrb4))
  sym_steps 5
  have hInner : ∀ (steps : Nat) (arrM : List (BitVec 32)) (zM cur : Nat) (carryM : BitVec 32)
      (rbM : MachineRegs),
      arrM.length = 2048 → zM < 2048 → cur < 2048 → aC ≠ zM →
      steps = (cur + 2048 - aC) % 2048 + 1 →
      (cur + 2048 - aC) % 2048 < (zM + 2048 - aC) % 2048 →
      carryM.toNat < 2 ^ 30 →
      (∀ i, inRing2048 aC zM i → (ringGet arrM i).toNat < 2 ^ 30) →
      rbM.sp = rb0.sp - 0x20b0#64 →
      BitVec.truncate 32 rbM.x0 = BitVec.ofNat 32 cur →
      BitVec.truncate 32 rbM.x4 = carryM →
      BitVec.truncate 32 rbM.x5 = BitVec.ofNat 32 zM - 1#32 →
      rbM.x8 = 1000000000#64 →
      rbM.x9 = 0x0044b82fa09b5a53#64 →
      BitVec.truncate 32 rbM.x10 = 10384592#32 →
      BitVec.truncate 32 rbM.x19 = emin →
      BitVec.truncate 32 rbM.x20 = BitVec.ofNat 32 zM →
      rbM.x22 = rb0.sp - 0x2000#64 →
      BitVec.truncate 32 rbM.x23 = BitVec.ofNat 32 aC →
      BitVec.truncate 32 rbM.x24 = rpC →
      BitVec.truncate 32 rbM.x28 = e2C - 29#32 →
      CalleeSavedSimd rb0 rbM →
      dfSlFinish aC rpC e2C (decfloatShiftLeftInner arrM aC zM steps cur carryM) =
        (arrF, aF, zF, rpF, e2F) →
      Reaches onExit (pl.atomAddr decfloatAtom.id + 0x454#64)
        (CodeAtomLoaded decfloatAtom pl ∗ regsOwn rbM ∗
          ptsToWords32 (rb0.sp - 0x2000#64) arrM ∗ RFrame) Q := by
    intro steps
    induction steps with
    | zero => intro _ _ _ _ _ _ _ _ _ hSteps; omega
    | succ s ihS =>
      intro arrM zM cur carryM rbM hlenM hzM hcurM hneM hSteps hCurIn hCarryLt hLimbsM hspM hw0M hw4M hw5M hx8M hx9M hw10M hw19M hw20M hx22M hw23M hw24M hw28M hSimdM hEqOut
      have hrbM : rbM = { rbM with sp := rb0.sp - 0x20b0#64, x8 := 1000000000#64, x9 := 0x0044b82fa09b5a53#64, x22 := rb0.sp - 0x2000#64 } := by
        cases rbM; simp only [MachineRegs.mk.injEq, true_and, and_true]; exact ⟨hx8M, hx9M, hx22M, hspM⟩
      sep_apply (Entails.of_eq (congrArg regsOwn hrbM))
      unfold decfloatShiftLeftInner at hEqOut
      have hCurRing : inRing2048 aC zM cur := by unfold inRing2048; simp only [haMod]; exact ⟨hcurM, hCurIn⟩
      have hCurLt : (ringGet arrM cur).toNat < 2 ^ 30 := hLimbsM cur hCurRing
      let tmp : BitVec 64 := BitVec.zeroExtend 64 carryM + (BitVec.zeroExtend 64 (ringGet arrM cur) <<< 29)
      have htmpLt : tmp.toNat < 2 ^ 60 := by
        dsimp only [tmp]; have := mul29_tmp_lt (ringGet arrM cur) carryM hCurLt hCarryLt; omega
      rcases hMulEq : decfloatMul29Step (ringGet arrM cur) carryM with ⟨nv, carry'⟩
      rw [hMulEq] at hEqOut; dsimp only at hEqOut
      -- Shared post-store continuation at `+0434` with `(w3, w4) = (nv, carry')`
      have hAt434 : ∀ (rb34 : MachineRegs),
          rb34.sp = rb0.sp - 0x20b0#64 →
          BitVec.truncate 32 rb34.x0 = BitVec.ofNat 32 cur →
          BitVec.truncate 32 rb34.x3 = nv →
          BitVec.truncate 32 rb34.x4 = carry' →
          BitVec.truncate 32 rb34.x5 = BitVec.ofNat 32 zM - 1#32 →
          rb34.x7 = BitVec.ofNat 64 cur →
          rb34.x8 = 1000000000#64 →
          rb34.x9 = 0x0044b82fa09b5a53#64 →
          BitVec.truncate 32 rb34.x10 = 10384592#32 →
          BitVec.truncate 32 rb34.x19 = emin →
          BitVec.truncate 32 rb34.x20 = BitVec.ofNat 32 zM →
          rb34.x22 = rb0.sp - 0x2000#64 →
          BitVec.truncate 32 rb34.x23 = BitVec.ofNat 32 aC →
          BitVec.truncate 32 rb34.x24 = rpC →
          BitVec.truncate 32 rb34.x28 = e2C - 29#32 →
          CalleeSavedSimd rb0 rb34 →
          Reaches onExit (pl.atomAddr decfloatAtom.id + 0x434#64)
            (CodeAtomLoaded decfloatAtom pl ∗ regsOwn rb34 ∗
              ptsToWords32 (rb0.sp - 0x2000#64) arrM ∗ RFrame) Q := by
        intro rb34 hsp34 hw0_34 hw3_34 hw4_34 hw5_34 hx7_34 hx8_34 hx9_34 hw10_34 hw19_34 hw20_34 hx22_34 hw23_34 hw24_34 hw28_34 hSimd34
        have hrb34 : rb34 = { rb34 with sp := rb0.sp - 0x20b0#64, x7 := BitVec.ofNat 64 cur, x8 := 1000000000#64, x9 := 0x0044b82fa09b5a53#64, x22 := rb0.sp - 0x2000#64 } := by
          cases rb34; simp only [MachineRegs.mk.injEq, true_and, and_true]; exact ⟨hx7_34, hx8_34, hx9_34, hx22_34, hsp34⟩
        sep_apply (Entails.of_eq (congrArg regsOwn hrb34))
        sep_apply (ptsTo_focus_u32_ring cur hlenM hArrBd)
        sym_open_inv as ⟨Rc, hRestC⟩
        have hcurMod : cur % 2048 = cur := Nat.mod_eq_of_lt hcurM
        rw [hcurMod] at hRestC ⊢
        have hcurSh := ofNat64_lsl2 cur
        rw [← hcurSh]
        sym_steps 1
        rw [hcurSh, hw3_34]
        sep_apply (hRestC nv)
        -- Shared exit at `+04b8` when `cur = aC`
        have hAt4b8 : cur = aC → ∀ (rbB : MachineRegs),
            rbB.sp = rb0.sp - 0x20b0#64 →
            BitVec.truncate 32 rbB.x0 = BitVec.ofNat 32 ((zM + 2047) % 2048) →
            BitVec.truncate 32 rbB.x4 = carry' →
            rbB.x8 = 1000000000#64 →
            rbB.x9 = 0x0044b82fa09b5a53#64 →
            BitVec.truncate 32 rbB.x10 = 10384592#32 →
            BitVec.truncate 32 rbB.x19 = emin →
            BitVec.truncate 32 rbB.x20 = BitVec.ofNat 32 zM →
            rbB.x22 = rb0.sp - 0x2000#64 →
            BitVec.truncate 32 rbB.x23 = BitVec.ofNat 32 aC →
            BitVec.truncate 32 rbB.x24 = rpC →
            BitVec.truncate 32 rbB.x28 = e2C - 29#32 →
            CalleeSavedSimd rb0 rbB →
            Reaches onExit (pl.atomAddr decfloatAtom.id + 0x4b8#64)
              (CodeAtomLoaded decfloatAtom pl ∗ regsOwn rbB ∗
                ptsToWords32 (rb0.sp - 0x2000#64) (ringSet arrM cur nv) ∗ RFrame) Q := by
          intro hca rbB hspB hw0B hw4B hx8B hx9B hw10B hw19B hw20B hx22B hw23B hw24B hw28B hSimdB
          have hrbB : rbB = { rbB with sp := rb0.sp - 0x20b0#64, x8 := 1000000000#64, x9 := 0x0044b82fa09b5a53#64, x22 := rb0.sp - 0x2000#64 } := by
            cases rbB; simp only [MachineRegs.mk.injEq, true_and, and_true]; exact ⟨hx8B, hx9B, hx22B, hspB⟩
          sep_apply (Entails.of_eq (congrArg regsOwn hrbB))
          rw [hca]
          simp only [hca, ne_eq, not_true_eq_false, and_false, ↓reduceIte] at hEqOut
          sym_branch hC0
          · rw [hw4B] at hC0
            have hc0 : carry' = 0#32 := by simpa using hC0
            unfold dfSlFinish at hEqOut
            simp only [hc0, ↓reduceIte, Prod.mk.injEq] at hEqOut
            rcases hEqOut with ⟨rfl, rfl, rfl, rfl, rfl⟩
            sym_bind_regs rbN
            exact Reaches.mono_pre (by sep_perm)
              (hCont rbN rfl rfl rfl hw10B hw19B hw20B rfl hw23B hw24B hw28B (calleeSavedSimd_of_eq hSimdB))
          · rw [hw4B] at hC0
            have hcNe : carry' ≠ 0#32 := by simpa using hC0
            unfold dfSlFinish at hEqOut
            simp only [hcNe, ↓reduceIte] at hEqOut
            sym_steps 4
            rw [hw23B, sub1_and_7ff_w_t aC hInvC.ha, hw20B]
            have hlenNew : (ringSet arrM aC nv).length = 2048 := by rw [ringSet_length]; exact hlenM
            sym_branch hFull
            · have hFEq : zM = (aC + 2047) % 2048 := by
                have h1 : BitVec.ofNat 32 zM = BitVec.ofNat 32 ((aC + 2047) % 2048) := by simpa using hFull
                have := congrArg BitVec.toNat h1; simp at this; omega
              rw [ite_eq_left_iff.mpr (fun h => absurd hFEq h)] at hEqOut
              simp only [Prod.mk.injEq] at hEqOut
              rcases hEqOut with ⟨rfl, rfl, rfl, rfl, rfl⟩
              sym_steps 1
              sep_apply (ptsTo_focus_u32_ring ((zM + 2047) % 2048) hlenNew hArrBd)
              sym_open_inv as ⟨Rp1, hRestP1⟩
              have hp1Mod : (zM + 2047) % 2048 % 2048 = (zM + 2047) % 2048 := Nat.mod_eq_of_lt (by omega)
              rw [hp1Mod] at hRestP1 ⊢
              rw [← sxtw_lsl2_of_lt2048 _ (by omega), ← hw0B]
              sym_steps 1
              rw [hw0B, sxtw_lsl2_of_lt2048 _ (by omega)]
              sep_apply (hRestP1 (ringGet (ringSet arrM aC nv) ((zM + 2047) % 2048)))
              rw [ringSet_self_eq _ hlenNew ((zM + 2047) % 2048)]
              sym_steps 2
              rw [hw0B, sub1_and_7ff_64_t ((zM + 2047) % 2048) (by omega)]
              sep_apply (ptsTo_focus_u32_ring (((zM + 2047) % 2048 + 2047) % 2048) hlenNew hArrBd)
              sym_open_inv as ⟨Rp2, hRestP2⟩
              have hp2Mod : ((zM + 2047) % 2048 + 2047) % 2048 % 2048 = ((zM + 2047) % 2048 + 2047) % 2048 :=
                Nat.mod_eq_of_lt (by omega)
              rw [hp2Mod] at hRestP2 ⊢
              have hp2Sh := ofNat64_lsl2 (((zM + 2047) % 2048 + 2047) % 2048)
              rw [← hp2Sh]
              sym_steps 4
              rw [hp2Sh, trunc32_zext64_or]
              sep_apply (hRestP2 (ringGet (ringSet arrM aC nv) (((zM + 2047) % 2048 + 2047) % 2048) |||
                ringGet (ringSet arrM aC nv) ((zM + 2047) % 2048)))
              have hlenNew2 : (ringSet (ringSet arrM aC nv) (((zM + 2047) % 2048 + 2047) % 2048)
                  (ringGet (ringSet arrM aC nv) (((zM + 2047) % 2048 + 2047) % 2048) |||
                    ringGet (ringSet arrM aC nv) ((zM + 2047) % 2048))).length = 2048 := by
                rw [ringSet_length]; exact hlenNew
              sep_apply (ptsTo_focus_u32_ring ((aC + 2047) % 2048) hlenNew2 hArrBd)
              sym_open_inv as ⟨Ra', hRestA'⟩
              have ha'Mod : (aC + 2047) % 2048 % 2048 = (aC + 2047) % 2048 := Nat.mod_eq_of_lt (by omega)
              rw [ha'Mod] at hRestA' ⊢
              rw [← sxtw_lsl2_of_lt2048 _ (by omega)]
              sym_steps 1
              rw [sxtw_lsl2_of_lt2048 _ (by omega), hw4B]
              sep_apply (hRestA' carry')
              sym_bind_regs rbN
              exact Reaches.mono_pre (by sep_perm)
                (hCont rbN rfl rfl rfl hw10B hw19B
                  (by dsimp only [rbN]; rw [trunc32_mov32_outer]) rfl
                  (by dsimp only [rbN]; exact trunc32_zext64 _)
                  (by dsimp only [rbN]; rw [hw24B]; exact trunc32_zext64 _) hw28B (calleeSavedSimd_of_eq hSimdB))
            · have hFNe : zM ≠ (aC + 2047) % 2048 := by
                intro h; rw [h] at hFull; exact absurd hFull (by simp)
              simp only [hFNe, ↓reduceIte, Prod.mk.injEq] at hEqOut
              rcases hEqOut with ⟨rfl, rfl, rfl, rfl, rfl⟩
              sep_apply (ptsTo_focus_u32_ring ((aC + 2047) % 2048) hlenNew hArrBd)
              sym_open_inv as ⟨Ra', hRestA'⟩
              have ha'Mod : (aC + 2047) % 2048 % 2048 = (aC + 2047) % 2048 := Nat.mod_eq_of_lt (by omega)
              rw [ha'Mod] at hRestA' ⊢
              rw [← sxtw_lsl2_of_lt2048 _ (by omega)]
              sym_steps 1
              rw [sxtw_lsl2_of_lt2048 _ (by omega), hw4B]
              sep_apply (hRestA' carry')
              sym_bind_regs rbN
              exact Reaches.mono_pre (by sep_perm)
                (hCont rbN rfl rfl rfl hw10B hw19B hw20B rfl
                  (by dsimp only [rbN]; exact trunc32_zext64 _)
                  (by dsimp only [rbN]; rw [hw24B]; exact trunc32_zext64 _) hw28B (calleeSavedSimd_of_eq hSimdB))
        -- Now step `+0438..+0444`: check `cur == (zM + 2047) % 2048`
        sym_steps 3
        rw [hw5_34, hw0_34, sub1_and_7ff_w zM hzM]
        sym_branch hAtLast
        · have hLastEq : cur = (zM + 2047) % 2048 := by
            have h1 : BitVec.ofNat 32 ((zM + 2047) % 2048) = BitVec.ofNat 32 cur := by simpa using hAtLast
            have := congrArg BitVec.toNat h1; simp at this; omega
          sym_steps 3
          rw [hw0_34, hw23_34]
          sym_branch hCurA
          · have hca : cur = aC := by
              have h1 : BitVec.ofNat 32 cur = BitVec.ofNat 32 aC := by simpa using hCurA
              have := congrArg BitVec.toNat h1; simp at this; omega
            sym_bind_regs rbB
            exact Reaches.mono_pre (by sep_perm)
              (hAt4b8 hca rbB rfl (by dsimp only [rbB]; rw [← hLastEq]; exact hw0_34) hw4_34
                rfl rfl hw10_34 hw19_34 hw20_34 rfl hw23_34 hw24_34 hw28_34 (calleeSavedSimd_of_eq hSimd34))
          · have hca : cur ≠ aC := by
              intro h; rw [h] at hCurA; exact absurd hCurA (by simp)
            sym_steps 6
            have hMulB := mul29Step_bounds (ringGet arrM cur) carryM nv carry' hCurLt hCarryLt hMulEq
            sym_bind_regs rbM'
            by_cases hnv0 : nv = 0#32
            · have hCondT : cur = (zM + 2047) % 2048 ∧ nv = 0#32 ∧ cur ≠ aC := ⟨hLastEq, hnv0, hca⟩
              rw [ite_eq_left_iff.mpr (fun h => absurd hCondT h),
                  ite_eq_right_iff.mpr (fun h => absurd h hca)] at hEqOut
              have hLimbsNext : ∀ i, inRing2048 aC cur i → (ringGet (ringSet arrM cur nv) i).toNat < 2 ^ 30 := by
                intro i hi
                have hiLt : i < 2048 := hi.1
                by_cases hic : i = cur
                · subst hic; rw [ringGet_ringSet_eq _ hlenM]; exact hMulB.1
                · rw [ringGet_ringSet_ne _ _ _ _ (by omega)]
                  apply hLimbsM i; unfold inRing2048 at hi ⊢; simp only [haMod] at hi ⊢; omega
              exact Reaches.mono_pre (by sep_perm)
                (ihS (ringSet arrM cur nv) cur ((cur + 2047) % 2048) carry' rbM'
                  (by rw [ringSet_length]; exact hlenM) hcurM (by omega) (Ne.symm hca) (by omega) (by omega)
                  hMulB.2 hLimbsNext rfl
                  (by dsimp only [rbM']; rw [trunc32_mov_w, sub1_and_7ff_w_t cur hcurM])
                  hw4_34
                  (by dsimp only [rbM']; rw [hw3_34, hnv0]
                      have h0 : (0#32 != BitVec.truncate 32 0#64) = false := by decide
                      rw [h0]; simp only [Bool.false_eq_true, ↓reduceIte, trunc32_zext64, trunc32_mov32_inner]; rfl)
                  rfl rfl hw10_34 hw19_34
                  (by dsimp only [rbM']; rw [trunc32_mov_w, hw3_34, hnv0]
                      have h0 : (0#32 != BitVec.truncate 32 0#64) = false := by decide
                      rw [h0]; simp only [Bool.false_eq_true, ↓reduceIte, trunc32_zext64, hw0_34])
                  rfl hw23_34 hw24_34 hw28_34 (calleeSavedSimd_of_eq hSimd34) hEqOut)
            · have hCondF : ¬ (cur = (zM + 2047) % 2048 ∧ nv = 0#32 ∧ cur ≠ aC) := fun h => hnv0 h.2.1
              rw [ite_eq_right_iff.mpr (fun h => absurd h hCondF),
                  ite_eq_right_iff.mpr (fun h => absurd h hca)] at hEqOut
              have hLimbsNext : ∀ i, inRing2048 aC zM i → (ringGet (ringSet arrM cur nv) i).toNat < 2 ^ 30 := by
                intro i hi
                have hiLt : i < 2048 := hi.1
                by_cases hic : i = cur
                · subst hic; rw [ringGet_ringSet_eq _ hlenM]; exact hMulB.1
                · rw [ringGet_ringSet_ne _ _ _ _ (by omega)]; exact hLimbsM i hi
              exact Reaches.mono_pre (by sep_perm)
                (ihS (ringSet arrM cur nv) zM ((cur + 2047) % 2048) carry' rbM'
                  (by rw [ringSet_length]; exact hlenM) hzM (by omega) hneM (by omega) (by omega)
                  hMulB.2 hLimbsNext rfl
                  (by dsimp only [rbM']; rw [trunc32_mov_w, sub1_and_7ff_w_t cur hcurM])
                  hw4_34
                  (by dsimp only [rbM']; rw [hw3_34]
                      have hne : (nv != BitVec.truncate 32 0#64) = true := bne_iff_ne.mpr hnv0
                      rw [hne]; simp only [↓reduceIte, trunc32_zext64, hw5_34])
                  rfl rfl hw10_34 hw19_34
                  (by dsimp only [rbM']; rw [trunc32_mov_w, hw3_34]
                      have hne : (nv != BitVec.truncate 32 0#64) = true := bne_iff_ne.mpr hnv0
                      rw [hne]; simp only [↓reduceIte, trunc32_zext64, hw20_34])
                  rfl hw23_34 hw24_34 hw28_34 (calleeSavedSimd_of_eq hSimd34) hEqOut)
        · have hLastNe : cur ≠ (zM + 2047) % 2048 := by
            intro h; rw [h] at hAtLast; exact absurd hAtLast (by simp)
          simp only [hLastNe, false_and, ↓reduceIte] at hEqOut
          sym_steps 1
          rw [hw0_34, hw23_34]
          sym_branch hCurA
          · have hca : cur = aC := by
              have h1 : BitVec.ofNat 32 cur = BitVec.ofNat 32 aC := by simpa using hCurA
              have := congrArg BitVec.toNat h1; simp at this; omega
            sym_steps 1
            sym_bind_regs rbB
            exact Reaches.mono_pre (by sep_perm)
              (hAt4b8 hca rbB rfl (by dsimp only [rbB]; exact trunc32_mov_w32 _) hw4_34
                rfl rfl hw10_34 hw19_34 hw20_34 rfl hw23_34 hw24_34 hw28_34 (calleeSavedSimd_of_eq hSimd34))
          · have hca : cur ≠ aC := by
              intro h; rw [h] at hCurA; exact absurd hCurA (by simp)
            simp only [hca, ↓reduceIte] at hEqOut
            sym_steps 1
            have hMulB := mul29Step_bounds (ringGet arrM cur) carryM nv carry' hCurLt hCarryLt hMulEq
            have hLimbsNext : ∀ i, inRing2048 aC zM i → (ringGet (ringSet arrM cur nv) i).toNat < 2 ^ 30 := by
              intro i hi
              have hiLt : i < 2048 := hi.1
              by_cases hic : i = cur
              · subst hic; rw [ringGet_ringSet_eq _ hlenM]; exact hMulB.1
              · rw [ringGet_ringSet_ne _ _ _ _ (by omega)]; exact hLimbsM i hi
            sym_bind_regs rbM'
            exact Reaches.mono_pre (by sep_perm)
              (ihS (ringSet arrM cur nv) zM ((cur + 2047) % 2048) carry' rbM'
                (by rw [ringSet_length]; exact hlenM) hzM (by omega) hneM (by omega) (by omega)
                hMulB.2 hLimbsNext rfl
                (by dsimp only [rbM']; rw [trunc32_zext64, sub1_and_7ff_w_t cur hcurM])
                hw4_34 hw5_34 rfl rfl hw10_34 hw19_34 hw20_34 rfl hw23_34 hw24_34 hw28_34
                (calleeSavedSimd_of_eq hSimd34) hEqOut)
      -- Execute `+0454..+0488` (`decfloatMul29Step`) and feed into `hAt434`!
      sep_apply (ptsTo_focus_u32_ring cur hlenM hArrBd)
      sym_open_inv as ⟨Rc, hRestC⟩
      have hcurMod : cur % 2048 = cur := Nat.mod_eq_of_lt hcurM
      rw [hcurMod] at hRestC ⊢
      rw [← sxtw_lsl2_of_lt2048 cur hcurM, ← hw0M]
      sym_steps 1
      rw [hw0M, sxtw_lsl2_of_lt2048 cur hcurM]
      sep_apply (hRestC (ringGet arrM cur))
      rw [ringSet_self_eq arrM hlenM cur]
      sym_steps 7
      have hUbfm : (BitfieldOp.UBFM == BitfieldOp.UBFM) = true := rfl
      rw [hw4M, trunc32_mov32_inner, hUbfm]
      simp only [↓reduceIte]
      sym_branch hTmpLe
      · have hLe : tmp ≤ 1000000000#64 := by simpa [tmp] using hTmpLe
        have hStepEq : (nv, carry') = (BitVec.truncate 32 tmp, 0#32) :=
          hMulEq.symm.trans (mul29Step_of_le (ringGet arrM cur) carryM hLe)
        rcases Prod.mk.inj hStepEq with ⟨hNvEq, hC'Eq⟩
        sym_bind_regs rb34
        exact Reaches.mono_pre (by sep_perm)
          (hAt434 rb34 rfl hw0M
            (by dsimp only [rb34]; rw [trunc32_mov32_outer, hNvEq])
            (by dsimp only [rb34]; rw [hC'Eq]; rfl)
            hw5M (by dsimp only [rb34]; exact sxtw_raw_eq rbM.x0 cur (by omega) hw0M)
            rfl rfl hw10M hw19M hw20M rfl hw23M hw24M hw28M (calleeSavedSimd_of_eq hSimdM))
      · have hGt : ¬ (tmp ≤ 1000000000#64) := by simpa [tmp] using hTmpLe
        sym_steps 5
        have hUmul := decfloat_mul29_umulh_eq tmp htmpLt
        have hStepEq : (nv, carry') =
            (BitVec.truncate 32 tmp - BitVec.truncate 32 (BitVec.ofNat 64 (tmp.toNat / 1000000000)) * 1000000000#32,
             BitVec.truncate 32 (BitVec.ofNat 64 (tmp.toNat / 1000000000))) :=
          hMulEq.symm.trans (mul29Step_of_gt (ringGet arrM cur) carryM hGt)
        rcases Prod.mk.inj hStepEq with ⟨hNvEq, hC'Eq⟩
        sym_bind_regs rb34
        exact Reaches.mono_pre (by sep_perm)
          (hAt434 rb34 rfl hw0M
            (by dsimp only [rb34]; rw [trunc32_zext64, hNvEq, ← hUmul]; rfl)
            (by dsimp only [rb34]; rw [trunc32_mov32_outer, hC'Eq, ← hUmul]; rfl)
            hw5M (by dsimp only [rb34]; exact sxtw_raw_eq rbM.x0 cur (by omega) hw0M)
            rfl rfl hw10M hw19M hw20M rfl hw23M hw24M hw28M (calleeSavedSimd_of_eq hSimdM))
  -- Launch `hInner` from `cur = (zC + 2047) % 2048`, `carry = 0`!
  sym_bind_regs rbM0
  have hEqOut0 :
      dfSlFinish aC rpC e2C (decfloatShiftLeftInner arrC aC zC ((zC + 2048 - aC) % 2048) ((zC + 2047) % 2048) 0#32) =
        (arrF, aF, zF, rpF, e2F) := by
    rw [← hOnceRes]; unfold decfloatShiftLeftOnce dfSlFinish; simp only [haMod, hzMod]
  exact Reaches.mono_pre (by sep_perm)
    (hInner ((zC + 2048 - aC) % 2048) arrC zC ((zC + 2047) % 2048) 0#32 rbM0
      hInvC.hlen hInvC.hz (by omega) hInvC.hne
      (by have := hInvC.ha; have := hInvC.hz; have := hInvC.hne; omega)
      (by have := hInvC.ha; have := hInvC.hz; have := hInvC.hne; omega)
      (by decide) hInvC.hLimbs rfl
      (by dsimp only [rbM0]; rw [trunc32_zext64, hw20_4, sub1_and_7ff_w_t zC hInvC.hz])
      (by dsimp only [rbM0]; rfl) (by dsimp only [rbM0]; rw [trunc32_zext64, hw20_4]; rfl)
      rfl rfl hw10_4 hw19_4 hw20_4 rfl hw23_4 hw24_4
      (by dsimp only [rbM0]; rw [trunc32_zext64, hw28_4]; rfl) (calleeSavedSimd_of_eq hSimd4) hEqOut0)

/-- Opaque postcondition wrapper so `whnf`/`simp` never unfold `decfloatShiftRightFuel` or
    `decfloatRound` inside the shift-left loops. -/
private def dfShiftRightPost (ops : F128Ops) (arr : List (BitVec 32)) (a z : Nat)
    (bits emin sign rp e2 oldErrno : BitVec 32) (tp : BitVec 64) (rb0 : MachineRegs)
    (cap : Nat) (RPost : SepProp) (pc' : BitVec 64) : SepProp :=
  let (arrR, aR, zR, _, e2R) := decfloatShiftRightFuel arr a z rp e2 60000
  let (rv, eo) := decfloatRound ops arrR aR zR bits emin sign e2R
  ⌜pc' = rb0.x30⌝ ∗
  sepExists fun rb' =>
    ⌜CalleeSavedPreserved rb0 rb' ∧ rb'.simd.v0 = rv⌝ ∗
    regsOwn rb' ∗ StackBelow rb0.sp cap ∗
    tpidrOwn .discarded tp ∗
    ptsTo (tp - 0xa4#64) .full (leBytes32 (eo.getD oldErrno)) ∗ RPost

private theorem decfloat_shift_right_524_post (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ops : F128Ops} {addStk subStk mulStk divStk fmodStk shStk : Nat}
    (hPl : DecfloatPlacement pl) (C : DecfloatCallees onExit pl ops addStk subStk mulStk divStk fmodStk)
    (tp : BitVec 64) (arr : List (BitVec 32)) (a z : Nat)
    (bits emin sign rp e2 oldErrno : BitVec 32)
    (rb0 rbE : MachineRegs) (cap : Nat) (RPost : SepProp)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_le : 0x20b0 ≤ rb0.sp.toNat)
    (hCap : decfloatStackNeed addStk subStk mulStk divStk fmodStk shStk ≤ cap)
    (hInv : RingInv arr a z rp) (hRpLo : 36 ≤ rp.toInt) (hRpHi : rp.toInt ≤ 8509)
    (hspE : rbE.sp = rb0.sp - 0x20b0#64)
    (hw19E : BitVec.truncate 32 rbE.x19 = emin)
    (hw20E : BitVec.truncate 32 rbE.x20 = BitVec.ofNat 32 z)
    (hx22E : rbE.x22 = rb0.sp - 0x2000#64)
    (hw23E : BitVec.truncate 32 rbE.x23 = BitVec.ofNat 32 a)
    (hw24E : BitVec.truncate 32 rbE.x24 = rp)
    (hw28E : BitVec.truncate 32 rbE.x28 = e2)
    (hSimd : CalleeSavedSimd rb0 rbE) :
    Reaches onExit (pl.atomAddr decfloatAtom.id + 0x524#64)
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
      (dfShiftRightPost ops arr a z bits emin sign rp e2 oldErrno tp rb0 cap RPost) := by
  have hSr := decfloat_shift_right_524_ok onExit pl hPl C tp arr a z bits emin sign rp e2 oldErrno rb0 rbE cap RPost
    hsp0 hsp_le hCap hInv hRpLo hRpHi hspE hw19E hw20E hx22E hw23E hw24E hw28E hSimd
  unfold decfloatAddr at hSr; rw [decfloatAtom_id_eq] at hSr
  rcases hSrRes : decfloatShiftRightFuel arr a z rp e2 60000 with ⟨arrR, aR, zR, rpR, e2R⟩
  rcases hRdRes : decfloatRound ops arrR aR zR bits emin sign e2R with ⟨rv, eo⟩
  rw [hSrRes] at hSr; dsimp only at hSr; rw [hRdRes] at hSr; dsimp only at hSr
  have hPostEq : dfShiftRightPost ops arr a z bits emin sign rp e2 oldErrno tp rb0 cap RPost =
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ sepExists fun rb' =>
        ⌜CalleeSavedPreserved rb0 rb' ∧ rb'.simd.v0 = rv⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp cap ∗
        tpidrOwn .discarded tp ∗ ptsTo (tp - 0xa4#64) .full (leBytes32 (eo.getD oldErrno)) ∗ RPost) := by
    funext pc'; unfold dfShiftRightPost; rw [hSrRes]; dsimp only; rw [hRdRes]
  rw [hPostEq]
  exact hSr

/-- Verifies `+040c..+0520` of `decfloatAtom`, executing `decfloatShiftLeftFuel ... 6000`
    and chaining into `decfloat_shift_right_524_ok`. -/
public theorem decfloat_shift_left_40c_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ops : F128Ops} {addStk subStk mulStk divStk fmodStk shStk : Nat}
    (hPl : DecfloatPlacement pl) (C : DecfloatCallees onExit pl ops addStk subStk mulStk divStk fmodStk)
    (tp : BitVec 64) (arr : List (BitVec 32)) (a z : Nat)
    (bits emin sign rp oldErrno : BitVec 32)
    (rb0 rbE : MachineRegs) (cap : Nat) (RPost : SepProp)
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
    let (arrL, aL, zL, rpL, e2L) := decfloatShiftLeftFuel arr a z rp 0#32 6000
    let (arrR, aR, zR, _, e2R) := decfloatShiftRightFuel arrL aL zL rpL e2L 60000
    let (rv, eo) := decfloatRound ops arrR aR zR bits emin sign e2R
    Reaches onExit (decfloatAddr pl + 0x40c#64)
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
  rcases hSlRes : decfloatShiftLeftFuel arr a z rp 0#32 6000 with ⟨arrL, aL, zL, rpL, e2L⟩
  dsimp only
  rcases hSrRes : decfloatShiftRightFuel arrL aL zL rpL e2L 60000 with ⟨arrR, aR, zR, rpR, e2R⟩
  dsimp only
  rcases hRdRes : decfloatRound ops arrR aR zR bits emin sign e2R with ⟨rv, eo⟩
  dsimp only
  unfold decfloatShiftLeftCode
  have hArrBd : (rb0.sp - 0x2000#64).toNat + 8192 ≤ 2 ^ 64 := by bv_omega
  have hrbE : rbE = { rbE with sp := rb0.sp - 0x20b0#64, x22 := rb0.sp - 0x2000#64 } := by
    cases rbE; simp only [MachineRegs.mk.injEq, true_and, and_true]; exact ⟨hx22E, hspE⟩
  sep_apply (Entails.of_eq (congrArg regsOwn hrbE))
  unfold decfloatAddr
  rw [decfloatAtom_id_eq]
  sym_steps 10
  have hLoop : ∀ (fuel : Nat) (arrC : List (BitVec 32)) (aC zC : Nat) (rpC e2C : BitVec 32) (rbL : MachineRegs),
      RingInv arrC aC zC rpC → rpC.toInt ≤ 8509 →
      shiftLeftMeasure arrC aC rpC ≤ fuel →
      rbL.sp = rb0.sp - 0x20b0#64 →
      rbL.x8 = 1000000000#64 →
      rbL.x9 = 0x0044b82fa09b5a53#64 →
      BitVec.truncate 32 rbL.x10 = 10384592#32 →
      BitVec.truncate 32 rbL.x19 = emin →
      BitVec.truncate 32 rbL.x20 = BitVec.ofNat 32 zC →
      rbL.x22 = rb0.sp - 0x2000#64 →
      BitVec.truncate 32 rbL.x23 = BitVec.ofNat 32 aC →
      BitVec.truncate 32 rbL.x24 = rpC →
      BitVec.truncate 32 rbL.x28 = e2C →
      CalleeSavedSimd rb0 rbL →
      let (arrL, aL, zL, rpL, e2L) := decfloatShiftLeftFuel arrC aC zC rpC e2C fuel
      Reaches onExit (pl.atomAddr decfloatAtom.id + 0x4d4#64)
        (decfloatShiftCode pl ∗ CodeAtomLoaded decfloatAtom pl ∗ decfloatRoundRodata pl ∗ C.hex.ctx ∗ C.ctxEx ∗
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
        (dfShiftRightPost ops arrL aL zL bits emin sign rpL e2L oldErrno tp rb0 cap RPost) := by
    intro fuel
    induction fuel with
    | zero =>
      intro arrC aC zC rpC e2C rbL hInvC hRpHiC hMeas hspL hx8L hx9L hw10L hw19L hw20L hx22L hw23L hw24L hw28L hSimdL
      have hNotNeed : decfloatNeedShiftLeft arrC aC rpC = false := by
        cases hN : decfloatNeedShiftLeft arrC aC rpC
        · rfl
        · exfalso; have := (decfloatShiftLeftOnce_inv (e2 := e2C) hInvC hN).2.1; omega
      have haMod : aC % 2048 = aC := Nat.mod_eq_of_lt hInvC.ha
      have hrbL : rbL = { rbL with sp := rb0.sp - 0x20b0#64, x22 := rb0.sp - 0x2000#64 } := by
        cases rbL; simp only [MachineRegs.mk.injEq, true_and, and_true]; exact ⟨hx22L, hspL⟩
      sep_apply (Entails.of_eq (congrArg regsOwn hrbL))
      dsimp only [decfloatShiftLeftFuel]
      sym_steps 1
      rw [hw24L]
      sym_branch hLe35
      · exfalso
        have hLt36 : rpC.toInt < 36 := by
          have := (BitVec.sle_iff_toInt_le (x := rpC) (y := 35#32)).mp hLe35
          have h35 : (35#32 : BitVec 32).toInt = 35 := by decide
          omega
        unfold decfloatNeedShiftLeft at hNotNeed; simp [hLt36] at hNotNeed
      · have hGe36 : 36 ≤ rpC.toInt := by
          have hNotLe : ¬ (rpC.toInt ≤ 35) := by
            intro h; apply Bool.false_ne_true; rw [← hLe35, BitVec.sle_iff_toInt_le]; simpa using h
          omega
        sym_steps 1
        rw [hw24L]
        sym_branch hNe36
        · sym_bind_regs rb5
          exact Reaches.mono_pre (Entails.trans (by sep_perm) (sepConj_elim_left _ _))
            (decfloat_shift_right_524_post onExit pl hPl C tp arrC aC zC bits emin sign rpC e2C oldErrno rb0 rb5 cap RPost
              hsp0 hsp_le hCap hInvC hGe36 hRpHiC rfl hw19L hw20L rfl hw23L hw24L hw28L (calleeSavedSimd_of_eq hSimdL))
        · have hrp36 : rpC = 36#32 := by simpa using hNe36
          sep_apply (ptsTo_focus_u32_ring aC hInvC.hlen hArrBd)
          sym_open_inv as ⟨Ra, hRestA⟩
          rw [haMod] at hRestA ⊢
          rw [← sxtw_lsl2_of_lt2048 aC hInvC.ha, ← hw23L]
          sym_steps 1
          rw [hw23L, sxtw_lsl2_of_lt2048 aC hInvC.ha]
          sep_apply (hRestA (ringGet arrC aC))
          rw [ringSet_self_eq arrC hInvC.hlen aC]
          sym_steps 1
          rw [hw10L]
          sym_branch hHi
          · sym_bind_regs rb5
            exact Reaches.mono_pre (Entails.trans (by sep_perm) (sepConj_elim_left _ _))
              (decfloat_shift_right_524_post onExit pl hPl C tp arrC aC zC bits emin sign rpC e2C oldErrno rb0 rb5 cap RPost
                hsp0 hsp_le hCap hInvC hGe36 hRpHiC rfl hw19L hw20L rfl hw23L hw24L hw28L (calleeSavedSimd_of_eq hSimdL))
          · exfalso
            have hle : (ringGet arrC aC).toNat ≤ 10384592 := by
              have : ¬ (10384592 < (ringGet arrC aC).toNat) := by simpa [BitVec.lt_def] using hHi
              omega
            unfold decfloatNeedShiftLeft at hNotNeed; simp [hrp36, hle] at hNotNeed
    | succ fuel ih =>
      intro arrC aC zC rpC e2C rbL hInvC hRpHiC hMeas hspL hx8L hx9L hw10L hw19L hw20L hx22L hw23L hw24L hw28L hSimdL
      have haMod : aC % 2048 = aC := Nat.mod_eq_of_lt hInvC.ha
      have hrbL : rbL = { rbL with sp := rb0.sp - 0x20b0#64, x22 := rb0.sp - 0x2000#64 } := by
        cases rbL; simp only [MachineRegs.mk.injEq, true_and, and_true]; exact ⟨hx22L, hspL⟩
      sep_apply (Entails.of_eq (congrArg regsOwn hrbL))
      rcases hFuelRes : decfloatShiftLeftFuel arrC aC zC rpC e2C (fuel + 1) with ⟨arrL, aL, zL, rpL, e2L⟩
      -- Helper for `+04f0` using standalone `decfloat_shift_left_once_4f0_ok`
      have hAt4f0 : ∀ (rb4 : MachineRegs),
          decfloatNeedShiftLeft arrC aC rpC = true →
          rb4.sp = rb0.sp - 0x20b0#64 →
          rb4.x8 = 1000000000#64 →
          rb4.x9 = 0x0044b82fa09b5a53#64 →
          BitVec.truncate 32 rb4.x10 = 10384592#32 →
          BitVec.truncate 32 rb4.x19 = emin →
          BitVec.truncate 32 rb4.x20 = BitVec.ofNat 32 zC →
          rb4.x22 = rb0.sp - 0x2000#64 →
          BitVec.truncate 32 rb4.x23 = BitVec.ofNat 32 aC →
          BitVec.truncate 32 rb4.x24 = rpC →
          BitVec.truncate 32 rb4.x28 = e2C →
          CalleeSavedSimd rb0 rb4 →
          Reaches onExit (pl.atomAddr decfloatAtom.id + 0x4f0#64)
            (decfloatShiftCode pl ∗ CodeAtomLoaded decfloatAtom pl ∗ decfloatRoundRodata pl ∗ C.hex.ctx ∗ C.ctxEx ∗
              regsOwn rb4 ∗ StackBelow (rb0.sp - 0x20b0#64) (cap - 0x20b0) ∗
              DecfloatSavedRegs rb0.sp rb0 ∗
              ptsTo (rb0.sp - 0x2050#64) .full (leBytes32 sign) ∗ ptsToUninit (rb0.sp - 0x204c#64) 12 ∗
              ptsTo (rb0.sp - 0x2040#64) .full (leBytes32 bits) ∗ ptsToUninit (rb0.sp - 0x203c#64) 12 ∗
              ptsTo (rb0.sp - 0x2030#64) .full (leBytes128 (f128OfInt32 sign)) ∗
              ptsToUninit (rb0.sp - 0x2020#64) 16 ∗
              ptsToUninit (rb0.sp - 0x2010#64) 16 ∗
              ptsToWords32 (rb0.sp - 0x2000#64) arrC ∗
              tpidrOwn .discarded tp ∗
              ptsTo (tp - 0xa4#64) .full (leBytes32 oldErrno) ∗ RPost)
            (dfShiftRightPost ops arrL aL zL bits emin sign rpL e2L oldErrno tp rb0 cap RPost) := by
        intro rb4 hNeedT hsp4 hx8_4 hx9_4 hw10_4 hw19_4 hw20_4 hx22_4 hw23_4 hw24_4 hw28_4 hSimd4
        have hStep := decfloatShiftLeftOnce_inv (e2 := e2C) hInvC hNeedT
        rcases hOnceRes : decfloatShiftLeftOnce arrC aC zC rpC e2C with ⟨arrF, aF, zF, rpF, e2F⟩
        rw [hOnceRes] at hStep
        have hFuelStep : decfloatShiftLeftFuel arrF aF zF rpF e2F fuel = (arrL, aL, zL, rpL, e2L) := by
          have h := hFuelRes
          rw [decfloatShiftLeftFuel, hNeedT] at h
          simp only [↓reduceIte, hOnceRes] at h
          exact h
        refine Reaches.mono_pre (by sep_perm)
          (decfloat_shift_left_once_4f0_ok onExit pl arrC aC zC rpC e2C emin rb0 rb4
            (decfloatShiftCode pl ∗ decfloatRoundRodata pl ∗ C.hex.ctx ∗ C.ctxEx ∗
              StackBelow (rb0.sp - 0x20b0#64) (cap - 0x20b0) ∗ DecfloatSavedRegs rb0.sp rb0 ∗
              ptsTo (rb0.sp - 0x2050#64) .full (leBytes32 sign) ∗ ptsToUninit (rb0.sp - 0x204c#64) 12 ∗
              ptsTo (rb0.sp - 0x2040#64) .full (leBytes32 bits) ∗ ptsToUninit (rb0.sp - 0x203c#64) 12 ∗
              ptsTo (rb0.sp - 0x2030#64) .full (leBytes128 (f128OfInt32 sign)) ∗
              ptsToUninit (rb0.sp - 0x2020#64) 16 ∗ ptsToUninit (rb0.sp - 0x2010#64) 16 ∗
              tpidrOwn .discarded tp ∗ ptsTo (tp - 0xa4#64) .full (leBytes32 oldErrno) ∗ RPost)
            (dfShiftRightPost ops arrL aL zL bits emin sign rpL e2L oldErrno tp rb0 cap RPost)
            hArrBd hInvC hsp4 hx8_4 hx9_4 hw10_4 hw19_4 hw20_4 hx22_4 hw23_4 hw24_4 hw28_4 hSimd4
            arrF aF zF rpF e2F hOnceRes ?_)
        intro rbN hspN hx8N hx9N hw10N hw19N hw20N hx22N hw23N hw24N hw28N hSimdN
        have hRec := ih arrF aF zF rpF e2F rbN hStep.1 (by have := hStep.2.2; omega) (by have := hStep.2.1; omega)
          hspN hx8N hx9N hw10N hw19N hw20N hx22N hw23N hw24N hw28N hSimdN
        rw [hFuelStep] at hRec
        exact Reaches.mono_pre (by sep_perm) hRec
      -- Loop condition at `+04d4..+04ec` (`decfloatNeedShiftLeft`)
      sym_steps 1
      rw [hw24L]
      sym_branch hLe35
      · have hLt36 : rpC.toInt < 36 := by
          have := (BitVec.sle_iff_toInt_le (x := rpC) (y := 35#32)).mp hLe35
          have h35 : (35#32 : BitVec 32).toInt = 35 := by decide
          omega
        have hNeedT : decfloatNeedShiftLeft arrC aC rpC = true := by
          unfold decfloatNeedShiftLeft; simp [hLt36]
        sym_bind_regs rb4
        exact Reaches.mono_pre (by sep_perm)
          (hAt4f0 rb4 hNeedT rfl hx8L hx9L hw10L hw19L hw20L rfl hw23L hw24L hw28L (calleeSavedSimd_of_eq hSimdL))
      · have hGe36 : 36 ≤ rpC.toInt := by
          have hNotLe : ¬ (rpC.toInt ≤ 35) := by
            intro h; apply Bool.false_ne_true; rw [← hLe35, BitVec.sle_iff_toInt_le]; simpa using h
          omega
        sym_steps 1
        rw [hw24L]
        sym_branch hNe36
        · have hNe : rpC ≠ 36#32 := by simpa using hNe36
          have hNotNeed : decfloatNeedShiftLeft arrC aC rpC = false := by
            unfold decfloatNeedShiftLeft; simp [show ¬ (rpC.toInt < 36) by omega, hNe]
          rw [decfloatShiftLeftFuel, hNotNeed] at hFuelRes
          simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hFuelRes
          rcases hFuelRes with ⟨rfl, rfl, rfl, rfl, rfl⟩
          sym_bind_regs rb5
          exact Reaches.mono_pre (Entails.trans (by sep_perm) (sepConj_elim_left _ _))
            (decfloat_shift_right_524_post onExit pl hPl C tp arrC aC zC bits emin sign rpC e2C oldErrno rb0 rb5 cap RPost
              hsp0 hsp_le hCap hInvC hGe36 hRpHiC rfl hw19L hw20L rfl hw23L hw24L hw28L (calleeSavedSimd_of_eq hSimdL))
        · have hEq36 : rpC = 36#32 := by simpa using hNe36
          sep_apply (ptsTo_focus_u32_ring aC hInvC.hlen hArrBd)
          sym_open_inv as ⟨Ra, hRestA⟩
          rw [haMod] at hRestA ⊢
          rw [← sxtw_lsl2_of_lt2048 aC hInvC.ha, ← hw23L]
          sym_steps 1
          rw [hw23L, sxtw_lsl2_of_lt2048 aC hInvC.ha]
          sep_apply (hRestA (ringGet arrC aC))
          rw [ringSet_self_eq arrC hInvC.hlen aC]
          sym_steps 1
          rw [hw10L]
          sym_branch hHi
          · have hGt : ¬ ((ringGet arrC aC).toNat ≤ 10384592) := by
              have : 10384592 < (ringGet arrC aC).toNat := by simpa [BitVec.lt_def] using hHi
              omega
            have hNotNeed : decfloatNeedShiftLeft arrC aC rpC = false := by
              unfold decfloatNeedShiftLeft; simp [hEq36, hGt]
            rw [decfloatShiftLeftFuel, hNotNeed] at hFuelRes
            simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hFuelRes
            rcases hFuelRes with ⟨rfl, rfl, rfl, rfl, rfl⟩
            sym_bind_regs rb5
            exact Reaches.mono_pre (Entails.trans (by sep_perm) (sepConj_elim_left _ _))
              (decfloat_shift_right_524_post onExit pl hPl C tp arrC aC zC bits emin sign rpC e2C oldErrno rb0 rb5 cap RPost
                hsp0 hsp_le hCap hInvC hGe36 hRpHiC rfl hw19L hw20L rfl hw23L hw24L hw28L (calleeSavedSimd_of_eq hSimdL))
          · have hLe : (ringGet arrC aC).toNat ≤ 10384592 := by
              have : ¬ (10384592 < (ringGet arrC aC).toNat) := by simpa [BitVec.lt_def] using hHi
              omega
            have hNeedT : decfloatNeedShiftLeft arrC aC rpC = true := by
              unfold decfloatNeedShiftLeft; simp [hEq36, hLe]
            sym_bind_regs rb4
            exact Reaches.mono_pre (by sep_perm)
              (hAt4f0 rb4 hNeedT rfl hx8L hx9L hw10L hw19L hw20L rfl hw23L hw24L hw28L (calleeSavedSimd_of_eq hSimdL))
  -- Invoke `hLoop` with `fuel = 6000`!
  sym_bind_regs rbL0
  have hMeas0 : shiftLeftMeasure arr a rp ≤ 6000 := by
    have := shiftLeftMeasure_le_6000 hInv; omega
  have hFin := hLoop 6000 arr a z rp 0#32 rbL0 hInv hRpHi hMeas0 rfl
    rfl rfl (by dsimp only [rbL0]; decide)
    hw19E hw20E rfl hw23E hw24E (by dsimp only [rbL0]; rfl) (calleeSavedSimd_of_eq hSimd)
  rw [hSlRes] at hFin
  dsimp only at hFin ⊢
  have hPostEq : dfShiftRightPost ops arrL aL zL bits emin sign rpL e2L oldErrno tp rb0 cap RPost =
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ sepExists fun rb' =>
        ⌜CalleeSavedPreserved rb0 rb' ∧ rb'.simd.v0 = rv⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp cap ∗
        tpidrOwn .discarded tp ∗ ptsTo (tp - 0xa4#64) .full (leBytes32 (eo.getD oldErrno)) ∗ RPost) := by
    funext pc'; unfold dfShiftRightPost; rw [hSrRes]; dsimp only; rw [hRdRes]
  rw [hPostEq] at hFin
  exact Reaches.mono_pre (by sep_perm) hFin

end VerifiedLibraries.MuslRust
