/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust.Proofs.Floatscan.DecfloatRoundBase
public import VerifiedLibraries.MuslRust.Generated.MuslRustAtoms

set_option autoImplicit false

/-!
# Musl `decfloat`: 4-Limb Accumulation & Rounding Entry (`+069c..+0858`)

Completes the `+069c..+0ac4` rounding tail of `decfloatAtom`, chaining through the staged
continuations proved in `DecfloatRoundBase.lean`:
- `decfloat_round_padZ_ok`: optional zero-pad at `+078c`/`+07a0`/`+07b4` (including `z = 2047` wrap)
- `decfloat_round_7e8_ok`: `+07e8..+0858` bias/fmod calculation -> `decfloat_round_85c_ok`
- `decfloat_round_760_ok`: `+0760..+07e4` `bits'`/`tiny0` dispatch -> `decfloat_round_7e8_ok` / `85c_ok`
- `decfloat_round_limb3_ok`, `limb2_ok`, `limb1_ok`: limbs 1–3 (`+06c0..+075c`)
- `decfloat_round_69c_ok`: public entry at `+069c` matching `decfloatRound` via `decfloatRound_eq_stage760`.
-/

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.Pure
open VerifiedLibraries.MuslRust

namespace VerifiedLibraries.MuslRust

set_option maxHeartbeats 600000

/-- Persistent code + `1e9` rodata context for `+069c..+0ac4` of `decfloatAtom`. -/
@[expose] public def decfloatRoundCode (pl : LinkPlacement) : SepProp :=
  decfloatCode pl ∗ CodeAtomLoaded decfloatAtom pl ∗ RODataAtomLoaded floatscan_cst16_off20Atom pl

public instance instSepPersistentDecfloatRoundCode (pl : LinkPlacement) :
    SepPersistent (decfloatRoundCode pl) := by
  unfold decfloatRoundCode; infer_instance

private theorem decfloatAtom_id_eq : (⟨"floatscan", 4⟩ : AtomId) = decfloatAtom.id := rfl

private theorem cst16_off20_ro_df :
    floatscan_cst16_off20Atom.relocs = [] ∧ floatscan_cst16_off20Atom.bytes = leBytes128 f128OneE9 := by
  decide

private theorem trunc32_zext64 (x : BitVec 32) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 x) = x := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate, BitVec.zeroExtend]

private theorem trunc32_orr0_zext64 (x : BitVec 32) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) ||| BitVec.zeroExtend 64 x) = x := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate, BitVec.zeroExtend]

private theorem decfloatPl_round {pl : LinkPlacement} (hPl : DecfloatPlacement pl) :
    pl.veneerAt decfloatAtom.id 0x6ac = none ∧
    pl.veneerAt decfloatAtom.id 0x6b4 = none ∧
    pl.veneerAt decfloatAtom.id 0x6cc = none ∧
    pl.veneerAt decfloatAtom.id 0x6e0 = none ∧
    pl.veneerAt decfloatAtom.id 0x6e8 = none ∧
    pl.veneerAt decfloatAtom.id 0x700 = none ∧
    pl.veneerAt decfloatAtom.id 0x714 = none ∧
    pl.veneerAt decfloatAtom.id 0x71c = none ∧
    pl.veneerAt decfloatAtom.id 0x734 = none ∧
    pl.veneerAt decfloatAtom.id 0x748 = none ∧
    pl.veneerAt decfloatAtom.id 0x750 = none ∧
    pl.veneerAt decfloatAtom.id 0x758 = none ∧
    pl.veneerAt decfloatAtom.id 0x7f0 = none ∧
    pl.veneerAt decfloatAtom.id 0x7f4 = none ∧
    pl.veneerAt decfloatAtom.id 0x804 = none ∧
    pl.veneerAt decfloatAtom.id 0x818 = none ∧
    pl.veneerAt decfloatAtom.id 0x81c = none ∧
    pl.veneerAt decfloatAtom.id 0x82c = none ∧
    pl.veneerAt decfloatAtom.id 0x844 = none ∧
    pl.veneerAt decfloatAtom.id 0x850 = none := by
  unfold DecfloatPlacement at hPl; rw [decfloatAtom_id_eq] at hPl
  have h := hPl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
    h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

private theorem ringSet_ringGet_id (arr : List (BitVec 32)) (i : Nat) (hlen : arr.length = 2048) :
    ringSet arr i (ringGet arr i) = arr := by
  unfold ringSet ringGet
  have hlt : i % 2048 < arr.length := by omega
  simp only [List.getD, List.getElem?_eq_getElem hlt, Option.getD_some, List.set_getElem_self]

private theorem add_one_and_7ff_w_eq (a : Nat) (ha : a < 2048) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 32 (a + 1)) &&& 0x7ff000007ff#64) =
    BitVec.ofNat 32 ((a + 1) % 2048) := by
  have h1 : BitVec.ofNat 32 (a + 1) = BitVec.ofNat 32 a + BitVec.truncate 32 (BitVec.ofNat 64 1) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.truncate, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : a + 1 < 2 ^ 32), Nat.mod_eq_of_lt (by omega : a < 2 ^ 32)]
    omega
  rw [h1]
  exact add_k_and_7ff_w_eq a 1 ha (by omega)

/-- Optional zero-padding at `+078c` / `+07a0` / `+07b4`, absorbing musl's `z = 2047` wraparound
    store (`x[-1] = 0`) into the 4-byte dead slot at `[sp + 0xac] = rb0.sp - 0x2004`. -/
private theorem decfloat_round_padZ_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (rb0 rbP : MachineRegs) (padPc nextPc : BitVec 64)
    (arrC : List (BitVec 32)) (zC : Nat) (R : SepProp) (post : BitVec 64 → SepProp)
    (hsp_le : 0x20b0 ≤ rb0.sp.toNat)
    (hPc : padPc = 0x78c#64 ∧ nextPc = 0x6c0#64 ∨
           padPc = 0x7a0#64 ∧ nextPc = 0x6f4#64 ∨
           padPc = 0x7b4#64 ∧ nextPc = 0x728#64)
    (hlenC : arrC.length = 2048) (hzC : zC < 2048)
    (hZ2047 : zC = 2047 → ringGet arrC 2047 = 0#32)
    (hx22P : rbP.x22 = rb0.sp - 0x2000#64)
    (hw20P : BitVec.truncate 32 rbP.x20 = BitVec.ofNat 32 zC)
    (hCont : ∀ rbP',
      rbP'.sp = rbP.sp → rbP'.x19 = rbP.x19 → rbP'.x22 = rbP.x22 →
      rbP'.x23 = rbP.x23 → rbP'.x24 = rbP.x24 → rbP'.x28 = rbP.x28 →
      rbP'.simd.v0 = rbP.simd.v0 →
      BitVec.truncate 32 rbP'.x20 = BitVec.ofNat 32 ((zC + 1) % 2048) →
      CalleeSavedSimd rb0 rbP' →
      Reaches onExit (pl.atomAddr decfloatAtom.id + nextPc)
        (CodeAtomLoaded decfloatAtom pl ∗ regsOwn rbP' ∗
          ptsToUninit (rb0.sp - 0x2004#64) 4 ∗
          ptsToWords32 (rb0.sp - 0x2000#64) (ringSet arrC zC 0#32) ∗ R) post)
    (hSimdP : CalleeSavedSimd rb0 rbP) :
    Reaches onExit (pl.atomAddr decfloatAtom.id + padPc)
      (CodeAtomLoaded decfloatAtom pl ∗ regsOwn rbP ∗
        ptsToUninit (rb0.sp - 0x2004#64) 4 ∗
        ptsToWords32 (rb0.sp - 0x2000#64) arrC ∗ R) post := by
  have hArrBd : (rb0.sp - 0x2000#64).toNat + 8192 ≤ 2 ^ 64 := by bv_omega
  have hrbP : rbP = { rbP with x22 := rb0.sp - 0x2000#64 } := by
    cases rbP; simp only [MachineRegs.mk.injEq, true_and, and_true]; exact hx22P
  sep_apply (Entails.of_eq (congrArg regsOwn hrbP))
  rcases hPc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  · sym_steps 3
    rw [hw20P, add_k_and_7ff_w_eq zC 1 hzC (by omega)]
    by_cases hz2047 : zC = 2047
    · subst hz2047
      have hSetNoop : ringSet arrC 2047 0#32 = arrC := by
        have h0 := hZ2047 rfl
        have hlt : 2047 < arrC.length := by omega
        simp only [ringGet, ringSet, show (2047 : Nat) % 2048 = 2047 by omega,
          List.getD, List.getElem?_eq_getElem hlt, Option.getD_some] at h0 ⊢
        rw [← h0]; exact List.set_getElem_self hlt
      have hSubM1 : BitVec.ofNat 32 ((2047 + 1) % 2048) - BitVec.truncate 32 1#64 = 0xffffffff#32 := by decide
      rw [hSubM1]
      have hAddr : rb0.sp - 0x2004#64 =
          (rb0.sp - 0x2000#64) + (BitVec.signExtend 64 (0xffffffff#32 : BitVec 32) <<< 2) := by
        have hse : BitVec.signExtend 64 (0xffffffff#32 : BitVec 32) <<< 2 = 0xfffffffffffffffc#64 := by decide
        rw [hse]; bv_omega
      rw [hAddr]
      sym_steps 2
      rw [← hAddr]
      sep_apply (stackFrame_ptsTo_to_uninit_len (addr := rb0.sp - 0x2004#64) (bs := leBytes32 0#32) (len := 4) (by simp))
      sym_bind_regs rbP'
      rw [hSetNoop] at hCont
      exact Reaches.mono_pre (by sep_perm)
        (hCont rbP' rfl rfl hx22P.symm rfl rfl rfl rfl (by dsimp only [rbP']; simp [BitVec.truncate]) hSimdP)
    · have hModZ : (zC + 1) % 2048 = zC + 1 := Nat.mod_eq_of_lt (by omega)
      have hSubEq : BitVec.ofNat 32 ((zC + 1) % 2048) - BitVec.truncate 32 1#64 = BitVec.ofNat 32 zC := by
        rw [hModZ]; bv_omega
      rw [hSubEq]
      sep_apply (ptsTo_focus_u32_ring zC hlenC hArrBd)
      sym_open_inv as ⟨Rz, hRestZ⟩
      have hModZC : zC % 2048 = zC := Nat.mod_eq_of_lt hzC
      rw [hModZC] at hRestZ ⊢
      rw [← sxtw_lsl2_of_lt2048 zC hzC]
      sym_steps 2
      rw [sxtw_lsl2_of_lt2048 zC hzC]
      sep_apply (hRestZ 0#32)
      sym_bind_regs rbP'
      exact Reaches.mono_pre (by sep_perm)
        (hCont rbP' rfl rfl hx22P.symm rfl rfl rfl rfl (by dsimp only [rbP']; simp [BitVec.truncate, BitVec.zeroExtend]) hSimdP)

/-- Stage `+07e8..+0858`: bias/fmod calculation when `bits' ≤ 112` -> `decfloat_round_85c_ok`. -/
private theorem decfloat_round_7e8_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ops : F128Ops} {addStk subStk mulStk divStk fmodStk shStk : Nat}
    (hPl : DecfloatPlacement pl) (C : DecfloatCallees onExit pl ops addStk subStk mulStk divStk fmodStk)
    (tp : BitVec 64) (arrF : List (BitVec 32)) (a zF : Nat)
    (yInit : BitVec 128) (bits emin sign e2 bits' bitsSub oldErrno : BitVec 32)
    (tiny0 : Bool) (rb0 rbB : MachineRegs) (cap : Nat) (RPost : SepProp)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_le : 0x20b0 ≤ rb0.sp.toNat)
    (hCap : decfloatStackNeed addStk subStk mulStk divStk fmodStk shStk ≤ cap)
    (ha : a < 2048) (hlenF : arrF.length = 2048) (hzF : zF < 2048)
    (hspB : rbB.sp = rb0.sp - 0x20b0#64)
    (hw0B : BitVec.truncate 32 rbB.x0 = 225#32 - bits')
    (hw19B : BitVec.truncate 32 rbB.x19 = emin)
    (hw20B : BitVec.truncate 32 rbB.x20 = BitVec.ofNat 32 zF)
    (hw21B : BitVec.truncate 32 rbB.x21 = 113#32 - bits')
    (hx22B : rbB.x22 = rb0.sp - 0x2000#64)
    (hw23B : BitVec.truncate 32 rbB.x23 = BitVec.ofNat 32 a)
    (hw24B : BitVec.truncate 32 rbB.x24 = e2 + 113#32)
    (hw25B : BitVec.truncate 32 rbB.x25 = bits')
    (hw26B : BitVec.truncate 32 rbB.x26 = bitsSub)
    (hw27B : BitVec.truncate 32 rbB.x27 = (if tiny0 then 1#32 else 0#32))
    (hw28B : BitVec.truncate 32 rbB.x28 = e2)
    (hv4B : rbB.simd.v4 = yInit)
    (hSimdB : CalleeSavedSimd rb0 rbB) :
    let r1 := f64ToF128 (scalbnF64Model 0x3ff0000000000000#64 (225#32 - bits'))
    let rt := f128Copysign r1 yInit
    let modArg := f64ToF128 (scalbnF64Model 0x3ff0000000000000#64 (113#32 - bits'))
    let rem := ops.fmodFn yInit modArg
    let yPlus := ops.addFn rt (ops.subFn yInit rem)
    let (rvF, eoF) := dfRoundStage85c ops arrF a zF yPlus rem rt bits emin sign e2 bits' bitsSub tiny0
    Reaches onExit (pl.atomAddr decfloatAtom.id + 0x7e8#64)
      (decfloatCode pl ∗ CodeAtomLoaded decfloatAtom pl ∗ decfloatRoundRodata pl ∗ C.hex.ctx ∗ C.ctxEx ∗
        regsOwn rbB ∗ StackBelow (rb0.sp - 0x20b0#64) (cap - 0x20b0) ∗
        DecfloatSavedRegs rb0.sp rb0 ∗
        ptsTo (rb0.sp - 0x2050#64) .full (leBytes32 sign) ∗ ptsToUninit (rb0.sp - 0x204c#64) 12 ∗
        ptsTo (rb0.sp - 0x2040#64) .full (leBytes32 bits) ∗ ptsToUninit (rb0.sp - 0x203c#64) 12 ∗
        ptsToUninit (rb0.sp - 0x2030#64) 16 ∗
        ptsToUninit (rb0.sp - 0x2020#64) 16 ∗
        ptsToUninit (rb0.sp - 0x2010#64) 16 ∗
        ptsToWords32 (rb0.sp - 0x2000#64) arrF ∗
        tpidrOwn .discarded tp ∗
        ptsTo (tp - 0xa4#64) .full (leBytes32 oldErrno) ∗ RPost)
      fun pc' =>
        ⌜pc' = rb0.x30⌝ ∗
        sepExists fun rb' =>
          ⌜CalleeSavedPreserved rb0 rb' ∧ rb'.simd.v0 = rvF⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp cap ∗
          tpidrOwn .discarded tp ∗
          ptsTo (tp - 0xa4#64) .full (leBytes32 (eoF.getD oldErrno)) ∗ RPost := by
  have hPlSave := hPl
  have hP := (decfloatPl_round hPl).2.2.2.2.2.2.2.2.2.2.2.2
  have hv7f0 := hP.1; have hv7f4 := hP.2.1; have hv804 := hP.2.2.1; have hv818 := hP.2.2.2.1
  have hv81c := hP.2.2.2.2.1; have hv82c := hP.2.2.2.2.2.1; have hv844 := hP.2.2.2.2.2.2.1
  have hv850 := hP.2.2.2.2.2.2.2
  unfold decfloatStackNeed decfloatCalleeStk at hCap
  have hsp16 : (rb0.sp - 0x20b0#64).toNat % 16 = 0 := sp_sub_20b0_align16 rb0.sp hsp0
  have hCtxHex : (decfloatCode pl ∗ CodeAtomLoaded decfloatAtom pl ∗ decfloatRoundRodata pl ∗ C.hex.ctx ∗ C.ctxEx) ⊢ C.hex.ctx :=
    Entails.trans (by sep_perm : _ ⊢ C.hex.ctx ∗ (decfloatCode pl ∗ CodeAtomLoaded decfloatAtom pl ∗ decfloatRoundRodata pl ∗ C.ctxEx)) (sepConj_elim_left _ _)
  have hCtxEx : (decfloatCode pl ∗ CodeAtomLoaded decfloatAtom pl ∗ decfloatRoundRodata pl ∗ C.hex.ctx ∗ C.ctxEx) ⊢ C.ctxEx :=
    Entails.trans (by sep_perm : _ ⊢ C.ctxEx ∗ (decfloatCode pl ∗ CodeAtomLoaded decfloatAtom pl ∗ decfloatRoundRodata pl ∗ C.hex.ctx)) (sepConj_elim_left _ _)
  have hrbB : rbB = { rbB with sp := rb0.sp - 0x20b0#64, x22 := rb0.sp - 0x2000#64 } := by
    cases rbB; simp only [MachineRegs.mk.injEq, true_and, and_true]; exact ⟨hx22B, hspB⟩
  sep_apply (Entails.of_eq (congrArg regsOwn hrbB))
  have hv112 : Arm64.vfpExpandImm64 112#8 = 0x3ff0000000000000#64 := by decide
  have hExtZext : ∀ x : BitVec 64, BitVec.extractLsb' 0 64 (BitVec.zeroExtend 128 x) = x := by
    intro x; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb'_toNat, BitVec.zeroExtend, BitVec.toNat_setWidth, Nat.shiftRight_zero]
    have hx : x.toNat < 2 ^ 64 := x.isLt
    rw [Nat.mod_eq_of_lt (by omega : x.toNat < 2 ^ 128), Nat.mod_eq_of_lt hx]
  sym_steps 2
  rw [hv4B]
  sym_call (AbiCallOk.mono_ctx hCtxHex C.hex.hScalbn)
  have hSimd1 := hSimdB.trans_cs hcs
  sym_open_inv as ⟨hSc1⟩
  sym_call (AbiCallOk.mono_ctx hCtxHex C.hex.hExtend)
  have hSimd2 := hSimd1.trans_cs hcs
  sym_open_inv as ⟨hEx1⟩
  sym_steps 3
  sym_call (AbiCallOk.mono_ctx hCtxHex C.hex.hCopysign)
  have hSimd3 := hSimd2.trans_cs hcs
  sym_open_inv as ⟨hCs1⟩
  have hRtEq := hCs1
  rw [hEx1, hSc1, hv112, hExtZext, hw0B, BitVec.or_self] at hRtEq
  sym_steps 4
  rw [hRtEq, BitVec.or_self]
  sym_call (AbiCallOk.mono_ctx hCtxHex C.hex.hScalbn)
  have hSimd4 := hSimd3.trans_cs hcs
  sym_open_inv as ⟨hSc2⟩
  sym_call (AbiCallOk.mono_ctx hCtxHex C.hex.hExtend)
  have hSimd5 := hSimd4.trans_cs hcs
  sym_open_inv as ⟨hEx2⟩
  sym_steps 3
  sym_call (AbiCallOk.mono_ctx hCtxEx C.hFmod)
  have hSimd6 := hSimd5.trans_cs hcs
  sym_open_inv as ⟨hFm1⟩
  have hFrEq := hFm1
  rw [hEx2, hSc2, hv112, hExtZext, hw21B, trunc32_orr0_zext64, BitVec.or_self, BitVec.or_self] at hFrEq
  sym_steps 5
  rw [hFrEq, BitVec.or_self, BitVec.or_self]
  sym_call (AbiCallOk.mono_ctx hCtxHex C.hex.hSub)
  have hSimd7 := hSimd6.trans_cs hcs
  sym_open_inv as ⟨hSub1⟩
  sym_steps 2
  sym_call (AbiCallOk.mono_ctx hCtxHex C.hex.hAdd)
  have hSimd8 := hSimd7.trans_cs hcs
  sym_open_inv as ⟨hAdd1⟩
  sym_steps 2
  rw [BitVec.or_self]
  sep_apply (stackFrame_ptsTo_to_uninit_len (addr := rb0.sp - 0x2020#64)
    (bs := leBytes128 (ops.fmodFn yInit (f64ToF128 (scalbnF64Model 0x3ff0000000000000#64 (113#32 - bits')))))
    (len := 16) (by simp))
  sym_bind_regs rbS
  exact Reaches.mono_pre (Entails.trans (by sep_perm) (sepConj_elim_left _ _))
    (decfloat_round_85c_ok onExit pl hPlSave C tp arrF a zF _ _ _ bits emin sign e2 bits' bitsSub oldErrno tiny0
      rb0 rbS cap RPost hsp0 hsp_le (by unfold decfloatStackNeed decfloatCalleeStk; exact hCap)
      ha hlenF hzF rfl hw19B hw20B rfl hw23B hw24B hw25B hw26B hw27B hw28B
      (by dsimp only [rbS]; rw [hAdd1, hSub1]; simp)
      (by rfl) hSimd8)

/-- Stage `+0760..+07e4`: `bits'` / `tiny0` dispatch -> `decfloat_round_7e8_ok` / `85c_ok`. -/
private theorem decfloat_round_760_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ops : F128Ops} {addStk subStk mulStk divStk fmodStk shStk : Nat}
    (hPl : DecfloatPlacement pl) (C : DecfloatCallees onExit pl ops addStk subStk mulStk divStk fmodStk)
    (tp : BitVec 64) (arr3 : List (BitVec 32)) (a z3 : Nat)
    (yInit : BitVec 128) (bits emin sign e2 oldErrno : BitVec 32)
    (rb0 rbY : MachineRegs) (cap : Nat) (RPost : SepProp)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_le : 0x20b0 ≤ rb0.sp.toNat)
    (hCap : decfloatStackNeed addStk subStk mulStk divStk fmodStk shStk ≤ cap)
    (ha : a < 2048) (hlen3 : arr3.length = 2048) (hz3 : z3 < 2048)
    (hspY : rbY.sp = rb0.sp - 0x20b0#64)
    (hw19Y : BitVec.truncate 32 rbY.x19 = emin)
    (hw20Y : BitVec.truncate 32 rbY.x20 = BitVec.ofNat 32 z3)
    (hx22Y : rbY.x22 = rb0.sp - 0x2000#64)
    (hw23Y : BitVec.truncate 32 rbY.x23 = BitVec.ofNat 32 a)
    (hw24Y : BitVec.truncate 32 rbY.x24 = e2 + 113#32)
    (hw26Y : BitVec.truncate 32 rbY.x26 = (e2 + 113#32) - emin)
    (hw28Y : BitVec.truncate 32 rbY.x28 = e2)
    (hv4Y : rbY.simd.v4 = yInit)
    (hSimdY : CalleeSavedSimd rb0 rbY) :
    let (rvF, eoF) := dfRoundStage760 ops arr3 a z3 yInit bits emin sign e2
    Reaches onExit (pl.atomAddr decfloatAtom.id + 0x760#64)
      (decfloatCode pl ∗ CodeAtomLoaded decfloatAtom pl ∗ decfloatRoundRodata pl ∗ C.hex.ctx ∗ C.ctxEx ∗
        regsOwn rbY ∗ StackBelow (rb0.sp - 0x20b0#64) (cap - 0x20b0) ∗
        DecfloatSavedRegs rb0.sp rb0 ∗
        ptsTo (rb0.sp - 0x2050#64) .full (leBytes32 sign) ∗ ptsToUninit (rb0.sp - 0x204c#64) 12 ∗
        ptsTo (rb0.sp - 0x2040#64) .full (leBytes32 bits) ∗ ptsToUninit (rb0.sp - 0x203c#64) 12 ∗
        ptsTo (rb0.sp - 0x2030#64) .full (leBytes128 (f128OfInt32 sign)) ∗
        ptsToUninit (rb0.sp - 0x2020#64) 16 ∗
        ptsToUninit (rb0.sp - 0x2010#64) 12 ∗ ptsToUninit (rb0.sp - 0x2004#64) 4 ∗
        ptsToWords32 (rb0.sp - 0x2000#64) arr3 ∗
        tpidrOwn .discarded tp ∗
        ptsTo (tp - 0xa4#64) .full (leBytes32 oldErrno) ∗ RPost)
      fun pc' =>
        ⌜pc' = rb0.x30⌝ ∗
        sepExists fun rb' =>
          ⌜CalleeSavedPreserved rb0 rb' ∧ rb'.simd.v0 = rvF⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp cap ∗
          tpidrOwn .discarded tp ∗
          ptsTo (tp - 0xa4#64) .full (leBytes32 (eoF.getD oldErrno)) ∗ RPost := by
  have hsp16 : (rb0.sp - 0x20b0#64).toNat % 16 = 0 := sp_sub_20b0_align16 rb0.sp hsp0
  have hJoinA0 : ptsToUninit (rb0.sp - 0x2010#64) 12 ∗ ptsToUninit (rb0.sp - 0x2004#64) 4 =
      ptsToUninit (rb0.sp - 0x2010#64) 16 := by
    have s := ptsToUninit_split (rb0.sp - 0x2010#64) 12 4 (by bv_omega)
    rw [show rb0.sp - 0x2010#64 + BitVec.ofNat 64 12 = rb0.sp - 0x2004#64 by bv_omega] at s
    exact s.symm
  sep_apply (Entails.of_eq hJoinA0)
  sep_apply (stackFrame_ptsTo_to_uninit_len (addr := rb0.sp - 0x2030#64) (bs := leBytes128 (f128OfInt32 sign)) (len := 16) (by simp))
  have hrbY : rbY = { rbY with sp := rb0.sp - 0x20b0#64, x22 := rb0.sp - 0x2000#64 } := by
    cases rbY; simp only [MachineRegs.mk.injEq, true_and, and_true]; exact ⟨hx22Y, hspY⟩
  sep_apply (Entails.of_eq (congrArg regsOwn hrbY))
  have hAt7d0 : ∀ (rbD : MachineRegs) (bits' : BitVec 32) (tiny0 : Bool),
      rbD.sp = rb0.sp - 0x20b0#64 →
      BitVec.truncate 32 rbD.x19 = emin →
      BitVec.truncate 32 rbD.x20 = BitVec.ofNat 32 z3 →
      rbD.x22 = rb0.sp - 0x2000#64 →
      BitVec.truncate 32 rbD.x23 = BitVec.ofNat 32 a →
      BitVec.truncate 32 rbD.x24 = e2 + 113#32 →
      BitVec.truncate 32 rbD.x25 = bits' →
      BitVec.truncate 32 rbD.x26 = (e2 + 113#32) - emin →
      BitVec.truncate 32 rbD.x27 = (if tiny0 then 1#32 else 0#32) →
      BitVec.truncate 32 rbD.x28 = e2 →
      rbD.simd.v4 = yInit →
      CalleeSavedSimd rb0 rbD →
      let (rvF, eoF) := dfRoundStage7d0 ops arr3 a z3 yInit bits emin sign e2 bits' tiny0
      Reaches onExit (pl.atomAddr decfloatAtom.id + 0x7d0#64)
        (decfloatCode pl ∗ CodeAtomLoaded decfloatAtom pl ∗ decfloatRoundRodata pl ∗ C.hex.ctx ∗ C.ctxEx ∗
          regsOwn rbD ∗ StackBelow (rb0.sp - 0x20b0#64) (cap - 0x20b0) ∗
          DecfloatSavedRegs rb0.sp rb0 ∗
          ptsTo (rb0.sp - 0x2050#64) .full (leBytes32 sign) ∗ ptsToUninit (rb0.sp - 0x204c#64) 12 ∗
          ptsTo (rb0.sp - 0x2040#64) .full (leBytes32 bits) ∗ ptsToUninit (rb0.sp - 0x203c#64) 12 ∗
          ptsToUninit (rb0.sp - 0x2030#64) 16 ∗
          ptsToUninit (rb0.sp - 0x2020#64) 16 ∗
          ptsToUninit (rb0.sp - 0x2010#64) 16 ∗
          ptsToWords32 (rb0.sp - 0x2000#64) arr3 ∗
          tpidrOwn .discarded tp ∗
          ptsTo (tp - 0xa4#64) .full (leBytes32 oldErrno) ∗ RPost)
        fun pc' =>
          ⌜pc' = rb0.x30⌝ ∗
          sepExists fun rb' =>
            ⌜CalleeSavedPreserved rb0 rb' ∧ rb'.simd.v0 = rvF⌝ ∗
            regsOwn rb' ∗ StackBelow rb0.sp cap ∗
            tpidrOwn .discarded tp ∗
            ptsTo (tp - 0xa4#64) .full (leBytes32 (eoF.getD oldErrno)) ∗ RPost := by
    intro rbD bits' tiny0 hspD hw19D hw20D hx22D hw23D hw24D hw25D hw26D hw27D hw28D hv4D hSimdD
    unfold dfRoundStage7d0
    have hrbD : rbD = { rbD with sp := rb0.sp - 0x20b0#64, x22 := rb0.sp - 0x2000#64 } := by
      cases rbD; simp only [MachineRegs.mk.injEq, true_and, and_true]; exact ⟨hx22D, hspD⟩
    sep_apply (Entails.of_eq (congrArg regsOwn hrbD))
    sym_steps 1
    rw [hw25D]
    sym_branch hGt112
    · have hGtT : 112 < bits'.toInt := by
        rw [BitVec.slt_iff_toInt_lt] at hGt112; simpa using hGt112
      simp only [hGtT, ↓reduceIte]
      sym_steps 3
      sym_bind_regs rbS
      exact Reaches.mono_pre (Entails.trans (by sep_perm) (sepConj_elim_left _ _))
        (decfloat_round_85c_ok onExit pl hPl C tp arr3 a z3 yInit 0#128 0#128 bits emin sign e2
          bits' ((e2 + 113#32) - emin) oldErrno tiny0 rb0 rbS cap RPost
          hsp0 hsp_le hCap ha hlen3 hz3 rfl
          hw19D hw20D rfl hw23D hw24D hw25D hw26D hw27D hw28D hv4D (by rfl) hSimdD)
    · have hGtF : ¬ (112 < bits'.toInt) := by
        intro h; apply Bool.false_ne_true
        rw [← hGt112, BitVec.slt_iff_toInt_lt]; simpa using h
      simp only [hGtF, ↓reduceIte]
      sym_steps 4
      sym_bind_regs rbB
      exact Reaches.mono_pre (by sep_perm)
        (decfloat_round_7e8_ok onExit pl hPl C tp arr3 a z3 yInit bits emin sign e2
          bits' ((e2 + 113#32) - emin) oldErrno tiny0 rb0 rbB cap RPost
          hsp0 hsp_le hCap ha hlen3 hz3 rfl
          (by dsimp only [rbB]; rw [hw25D]; bv_omega)
          hw19D hw20D (by dsimp only [rbB]; rw [hw25D]; bv_omega)
          rfl hw23D hw24D hw25D hw26D hw27D hw28D hv4D hSimdD)
  unfold dfRoundStage760
  sym_steps 2
  rw [hw26Y]
  sym_branch hBitsGe
  · have hLeT : bits.toInt ≤ ((e2 + 113#32) - emin).toInt := by
      rw [BitVec.sle_iff_toInt_le] at hBitsGe; simpa using hBitsGe
    simp only [hLeT, ↓reduceIte]
    sym_steps 2
    sym_bind_regs rbD
    exact Reaches.mono_pre (by sep_perm)
      (hAt7d0 rbD bits false rfl hw19Y hw20Y rfl hw23Y hw24Y
        (by dsimp only [rbD]; simp [BitVec.truncate, BitVec.zeroExtend]) hw26Y
        (by dsimp only [rbD]; rfl) hw28Y hv4Y hSimdY)
  · have hLeF : ¬ (bits.toInt ≤ ((e2 + 113#32) - emin).toInt) := by
      intro h; apply Bool.false_ne_true
      rw [← hBitsGe, BitVec.sle_iff_toInt_le]; simpa using h
    simp only [hLeF, ↓reduceIte]
    sym_branch hSubNeg
    · have hMsbT : ((e2 + 113#32) - emin).msb = true := by
        have h31 : ((e2 + 113#32) - emin).getLsbD 31 = rbY.x26.getLsbD 31 := by
          rw [← hw26Y]; simp [BitVec.truncate]
        rw [BitVec.msb_eq_getLsbD_last]; exact h31.trans hSubNeg
      have hNotGt0 : ¬ (112 < (0#32 : BitVec 32).toInt) := by decide
      simp only [hMsbT, ↓reduceIte]
      unfold dfRoundStage7d0
      simp only [hNotGt0, ↓reduceIte]
      sym_steps 5
      sym_bind_regs rbB
      exact Reaches.mono_pre (by sep_perm)
        (decfloat_round_7e8_ok onExit pl hPl C tp arr3 a z3 yInit bits emin sign e2
          0#32 ((e2 + 113#32) - emin) oldErrno true rb0 rbB cap RPost
          hsp0 hsp_le hCap ha hlen3 hz3 rfl
          (by dsimp only [rbB]; decide) hw19Y hw20Y (by dsimp only [rbB]; decide)
          rfl hw23Y hw24Y (by dsimp only [rbB]; rfl) hw26Y (by dsimp only [rbB]; rfl) hw28Y hv4Y hSimdY)
    · have hMsbF : ((e2 + 113#32) - emin).msb = false := by
        have h31 : ((e2 + 113#32) - emin).getLsbD 31 = rbY.x26.getLsbD 31 := by
          rw [← hw26Y]; simp [BitVec.truncate]
        rw [BitVec.msb_eq_getLsbD_last]; exact h31.trans hSubNeg
      simp only [hMsbF, Bool.false_eq_true, ↓reduceIte]
      sym_steps 3
      sym_bind_regs rbD
      exact Reaches.mono_pre (by sep_perm)
        (hAt7d0 rbD ((e2 + 113#32) - emin) true rfl hw19Y hw20Y rfl hw23Y hw24Y
          (by dsimp only [rbD]; simp [BitVec.truncate, BitVec.zeroExtend, hw26Y]) hw26Y
          (by dsimp only [rbD]; rfl) hw28Y hv4Y hSimdY)

/-- Stage `+0728..+075c`: Limb 3 accumulation -> `decfloat_round_760_ok`. -/
private theorem decfloat_round_limb3_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ops : F128Ops} {addStk subStk mulStk divStk fmodStk shStk : Nat}
    (hPl : DecfloatPlacement pl) (C : DecfloatCallees onExit pl ops addStk subStk mulStk divStk fmodStk)
    (tp : BitVec 64) (arr3 : List (BitVec 32)) (a z3 : Nat)
    (y2 : BitVec 128) (bits emin sign e2 oldErrno : BitVec 32)
    (rb0 rb3 : MachineRegs) (cap : Nat) (RPost : SepProp)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_le : 0x20b0 ≤ rb0.sp.toNat)
    (hCap : decfloatStackNeed addStk subStk mulStk divStk fmodStk shStk ≤ cap)
    (ha : a < 2048) (hlen3 : arr3.length = 2048) (hz3 : z3 < 2048)
    (hsp3 : rb3.sp = rb0.sp - 0x20b0#64)
    (hw19_3 : BitVec.truncate 32 rb3.x19 = emin)
    (hw20_3 : BitVec.truncate 32 rb3.x20 = BitVec.ofNat 32 z3)
    (hx22_3 : rb3.x22 = rb0.sp - 0x2000#64)
    (hw23_3 : BitVec.truncate 32 rb3.x23 = BitVec.ofNat 32 a)
    (hw24_3 : BitVec.truncate 32 rb3.x24 = BitVec.ofNat 32 ((a + 3) % 2048))
    (hw28_3 : BitVec.truncate 32 rb3.x28 = e2)
    (hv0_3 : rb3.simd.v0 = y2)
    (hSimd3 : CalleeSavedSimd rb0 rb3) :
    let (rvF, eoF) :=
      let y3 := ops.addFn (f128OfUInt32 (ringGet arr3 ((a + 3) % 2048))) (ops.mulFn y2 f128OneE9)
      let yInit := ops.mulFn y3 (f128OfInt32 sign)
      dfRoundStage760 ops arr3 a z3 yInit bits emin sign e2
    Reaches onExit (pl.atomAddr decfloatAtom.id + 0x728#64)
      (decfloatCode pl ∗ CodeAtomLoaded decfloatAtom pl ∗
        ptsTo (pl.atomAddr floatscan_cst16_off20Atom.id) .discarded (leBytes128 f128OneE9) ∗
        decfloatRoundRodata pl ∗ C.hex.ctx ∗ C.ctxEx ∗
        regsOwn rb3 ∗ StackBelow (rb0.sp - 0x20b0#64) (cap - 0x20b0) ∗
        DecfloatSavedRegs rb0.sp rb0 ∗
        ptsTo (rb0.sp - 0x2050#64) .full (leBytes32 sign) ∗ ptsToUninit (rb0.sp - 0x204c#64) 12 ∗
        ptsTo (rb0.sp - 0x2040#64) .full (leBytes32 bits) ∗ ptsToUninit (rb0.sp - 0x203c#64) 12 ∗
        ptsTo (rb0.sp - 0x2030#64) .full (leBytes128 (f128OfInt32 sign)) ∗
        ptsToUninit (rb0.sp - 0x2020#64) 16 ∗
        ptsToUninit (rb0.sp - 0x2010#64) 12 ∗ ptsToUninit (rb0.sp - 0x2004#64) 4 ∗
        ptsToWords32 (rb0.sp - 0x2000#64) arr3 ∗
        tpidrOwn .discarded tp ∗
        ptsTo (tp - 0xa4#64) .full (leBytes32 oldErrno) ∗ RPost)
      fun pc' =>
        ⌜pc' = rb0.x30⌝ ∗
        sepExists fun rb' =>
          ⌜CalleeSavedPreserved rb0 rb' ∧ rb'.simd.v0 = rvF⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp cap ∗
          tpidrOwn .discarded tp ∗
          ptsTo (tp - 0xa4#64) .full (leBytes32 (eoF.getD oldErrno)) ∗ RPost := by
  have hPlSave := hPl
  have hP := (decfloatPl_round hPl).2.2.2.2.2.2.2.2
  have hv734 := hP.1; have hv748 := hP.2.1; have hv750 := hP.2.2.1; have hv758 := hP.2.2.2.1
  unfold decfloatStackNeed decfloatCalleeStk at hCap
  have hArrBd : (rb0.sp - 0x2000#64).toNat + 8192 ≤ 2 ^ 64 := by bv_omega
  have hsp16 : (rb0.sp - 0x20b0#64).toNat % 16 = 0 := sp_sub_20b0_align16 rb0.sp hsp0
  have hCtxHex : (decfloatCode pl ∗ CodeAtomLoaded decfloatAtom pl ∗
      ptsTo (pl.atomAddr floatscan_cst16_off20Atom.id) .discarded (leBytes128 f128OneE9) ∗
      decfloatRoundRodata pl ∗ C.hex.ctx ∗ C.ctxEx) ⊢ C.hex.ctx :=
    Entails.trans (by sep_perm : _ ⊢ C.hex.ctx ∗ (decfloatCode pl ∗ CodeAtomLoaded decfloatAtom pl ∗
      ptsTo (pl.atomAddr floatscan_cst16_off20Atom.id) .discarded (leBytes128 f128OneE9) ∗ decfloatRoundRodata pl ∗ C.ctxEx)) (sepConj_elim_left _ _)
  have hrb3 : rb3 = { rb3 with sp := rb0.sp - 0x20b0#64, x22 := rb0.sp - 0x2000#64 } := by
    cases rb3; simp only [MachineRegs.mk.injEq, true_and, and_true]; exact ⟨hx22_3, hsp3⟩
  sep_apply (Entails.of_eq (congrArg regsOwn hrb3))
  sym_steps 3
  sym_call (AbiCallOk.mono_ctx hCtxHex C.hex.hMul)
  have hSimd3a := hSimd3.trans_cs hcs
  sym_open_inv as ⟨hMul3⟩
  rw [hv0_3] at hMul3
  sym_steps 1
  rw [hMul3]
  sep_apply (ptsTo_focus_u32_ring ((a + 3) % 2048) hlen3 hArrBd)
  sym_open_inv as ⟨R3, hRest3⟩
  have hMod3 : (a + 3) % 2048 % 2048 = (a + 3) % 2048 := Nat.mod_eq_of_lt (by omega)
  rw [hMod3] at hRest3 ⊢
  rw [← sxtw_lsl2_of_lt2048 _ (by omega), ← hw24_3]
  sym_steps 1
  rw [hw24_3, sxtw_lsl2_of_lt2048 _ (by omega)]
  sep_apply (hRest3 (ringGet arr3 ((a + 3) % 2048)))
  rw [ringSet_ringGet_id arr3 ((a + 3) % 2048) hlen3]
  sym_steps 2
  sym_call (AbiCallOk.mono_ctx hCtxHex C.hex.hFloatUn)
  have hSimd3b := hSimd3a.trans_cs hcs
  sym_open_inv as ⟨hFu3⟩
  sym_steps 1
  sym_call (AbiCallOk.mono_ctx hCtxHex C.hex.hAdd)
  have hSimd3c := hSimd3b.trans_cs hcs
  sym_open_inv as ⟨hAdd3⟩
  sym_steps 1
  sym_call (AbiCallOk.mono_ctx hCtxHex C.hex.hMul)
  have hSimd3d := hSimd3c.trans_cs hcs
  sym_open_inv as ⟨hInit3⟩
  sym_steps 1
  sep_apply (stackFrame_ptsTo_to_uninit_len (addr := rb0.sp - 0x2020#64)
    (bs := leBytes128 (ops.mulFn y2 f128OneE9)) (len := 16) (by simp))
  sym_bind_regs rbY
  exact Reaches.mono_pre (Entails.trans (by sep_perm) (sepConj_elim_left _ _))
    (decfloat_round_760_ok onExit pl hPlSave C tp arr3 a z3 _ bits emin sign e2 oldErrno
      rb0 rbY cap RPost hsp0 hsp_le (by unfold decfloatStackNeed decfloatCalleeStk; exact hCap)
      ha hlen3 hz3 rfl hw19_3 hw20_3 rfl hw23_3
      (by dsimp only [rbY]; rw [hw28_3]; bv_omega)
      (by dsimp only [rbY]; rw [hw28_3, hw19_3]; bv_omega)
      hw28_3
      (by dsimp only [rbY]; rw [hInit3, hAdd3, hFu3]; simp)
      hSimd3d)

/-- Stage `+06f4..+0724`: Limb 2 accumulation + optional Limb 3 zero-pad -> `decfloat_round_limb3_ok`. -/
private theorem decfloat_round_limb2_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ops : F128Ops} {addStk subStk mulStk divStk fmodStk shStk : Nat}
    (hPl : DecfloatPlacement pl) (C : DecfloatCallees onExit pl ops addStk subStk mulStk divStk fmodStk)
    (tp : BitVec 64) (arr2 : List (BitVec 32)) (a z2 : Nat)
    (y1 : BitVec 128) (bits emin sign e2 oldErrno : BitVec 32)
    (rb0 rb2 : MachineRegs) (cap : Nat) (RPost : SepProp)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_le : 0x20b0 ≤ rb0.sp.toNat)
    (hCap : decfloatStackNeed addStk subStk mulStk divStk fmodStk shStk ≤ cap)
    (ha : a < 2048) (hlen2 : arr2.length = 2048) (hz2 : z2 < 2048)
    (hZ2047_2 : z2 = 2047 → (a + 3) % 2048 = 2047 → ringGet arr2 2047 = 0#32)
    (hsp2 : rb2.sp = rb0.sp - 0x20b0#64)
    (hw19_2 : BitVec.truncate 32 rb2.x19 = emin)
    (hw20_2 : BitVec.truncate 32 rb2.x20 = BitVec.ofNat 32 z2)
    (hx22_2 : rb2.x22 = rb0.sp - 0x2000#64)
    (hw23_2 : BitVec.truncate 32 rb2.x23 = BitVec.ofNat 32 a)
    (hw24_2 : BitVec.truncate 32 rb2.x24 = BitVec.ofNat 32 ((a + 2) % 2048))
    (hw28_2 : BitVec.truncate 32 rb2.x28 = e2)
    (hv0_2 : rb2.simd.v0 = y1)
    (hSimd2 : CalleeSavedSimd rb0 rb2) :
    let (rvF, eoF) :=
      let y2 := ops.addFn (f128OfUInt32 (ringGet arr2 ((a + 2) % 2048))) (ops.mulFn y1 f128OneE9)
      let i3 := (a + 3) % 2048
      let (arr3, z3) := if i3 = z2 then (ringSet arr2 z2 0#32, (z2 + 1) % 2048) else (arr2, z2)
      let y3 := ops.addFn (f128OfUInt32 (ringGet arr3 i3)) (ops.mulFn y2 f128OneE9)
      let yInit := ops.mulFn y3 (f128OfInt32 sign)
      dfRoundStage760 ops arr3 a z3 yInit bits emin sign e2
    Reaches onExit (pl.atomAddr decfloatAtom.id + 0x6f4#64)
      (decfloatCode pl ∗ CodeAtomLoaded decfloatAtom pl ∗
        ptsTo (pl.atomAddr floatscan_cst16_off20Atom.id) .discarded (leBytes128 f128OneE9) ∗
        decfloatRoundRodata pl ∗ C.hex.ctx ∗ C.ctxEx ∗
        regsOwn rb2 ∗ StackBelow (rb0.sp - 0x20b0#64) (cap - 0x20b0) ∗
        DecfloatSavedRegs rb0.sp rb0 ∗
        ptsTo (rb0.sp - 0x2050#64) .full (leBytes32 sign) ∗ ptsToUninit (rb0.sp - 0x204c#64) 12 ∗
        ptsTo (rb0.sp - 0x2040#64) .full (leBytes32 bits) ∗ ptsToUninit (rb0.sp - 0x203c#64) 12 ∗
        ptsTo (rb0.sp - 0x2030#64) .full (leBytes128 (f128OfInt32 sign)) ∗
        ptsToUninit (rb0.sp - 0x2020#64) 16 ∗
        ptsToUninit (rb0.sp - 0x2010#64) 12 ∗ ptsToUninit (rb0.sp - 0x2004#64) 4 ∗
        ptsToWords32 (rb0.sp - 0x2000#64) arr2 ∗
        tpidrOwn .discarded tp ∗
        ptsTo (tp - 0xa4#64) .full (leBytes32 oldErrno) ∗ RPost)
      fun pc' =>
        ⌜pc' = rb0.x30⌝ ∗
        sepExists fun rb' =>
          ⌜CalleeSavedPreserved rb0 rb' ∧ rb'.simd.v0 = rvF⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp cap ∗
          tpidrOwn .discarded tp ∗
          ptsTo (tp - 0xa4#64) .full (leBytes32 (eoF.getD oldErrno)) ∗ RPost := by
  have hPlSave := hPl
  have hP := (decfloatPl_round hPl).2.2.2.2.2
  have hv700 := hP.1; have hv714 := hP.2.1; have hv71c := hP.2.2.1
  unfold decfloatStackNeed decfloatCalleeStk at hCap
  have hArrBd : (rb0.sp - 0x2000#64).toNat + 8192 ≤ 2 ^ 64 := by bv_omega
  have hsp16 : (rb0.sp - 0x20b0#64).toNat % 16 = 0 := sp_sub_20b0_align16 rb0.sp hsp0
  have hCtxHex : (decfloatCode pl ∗ CodeAtomLoaded decfloatAtom pl ∗
      ptsTo (pl.atomAddr floatscan_cst16_off20Atom.id) .discarded (leBytes128 f128OneE9) ∗
      decfloatRoundRodata pl ∗ C.hex.ctx ∗ C.ctxEx) ⊢ C.hex.ctx :=
    Entails.trans (by sep_perm : _ ⊢ C.hex.ctx ∗ (decfloatCode pl ∗ CodeAtomLoaded decfloatAtom pl ∗
      ptsTo (pl.atomAddr floatscan_cst16_off20Atom.id) .discarded (leBytes128 f128OneE9) ∗ decfloatRoundRodata pl ∗ C.ctxEx)) (sepConj_elim_left _ _)
  have hrb2 : rb2 = { rb2 with sp := rb0.sp - 0x20b0#64, x22 := rb0.sp - 0x2000#64 } := by
    cases rb2; simp only [MachineRegs.mk.injEq, true_and, and_true]; exact ⟨hx22_2, hsp2⟩
  sep_apply (Entails.of_eq (congrArg regsOwn hrb2))
  sym_steps 3
  sym_call (AbiCallOk.mono_ctx hCtxHex C.hex.hMul)
  have hSimd2a := hSimd2.trans_cs hcs
  sym_open_inv as ⟨hMul2⟩
  rw [hv0_2] at hMul2
  sym_steps 1
  rw [hMul2]
  sep_apply (ptsTo_focus_u32_ring ((a + 2) % 2048) hlen2 hArrBd)
  sym_open_inv as ⟨R2, hRest2⟩
  have hMod2 : (a + 2) % 2048 % 2048 = (a + 2) % 2048 := Nat.mod_eq_of_lt (by omega)
  rw [hMod2] at hRest2 ⊢
  rw [← sxtw_lsl2_of_lt2048 _ (by omega), ← hw24_2]
  sym_steps 1
  rw [hw24_2, sxtw_lsl2_of_lt2048 _ (by omega)]
  sep_apply (hRest2 (ringGet arr2 ((a + 2) % 2048)))
  rw [ringSet_ringGet_id arr2 ((a + 2) % 2048) hlen2]
  sym_steps 2
  sym_call (AbiCallOk.mono_ctx hCtxHex C.hex.hFloatUn)
  have hSimd2b := hSimd2a.trans_cs hcs
  sym_open_inv as ⟨hFu2⟩
  sym_steps 1
  sym_call (AbiCallOk.mono_ctx hCtxHex C.hex.hAdd)
  have hSimd2c := hSimd2b.trans_cs hcs
  sym_open_inv as ⟨hAdd2⟩
  sep_apply (stackFrame_ptsTo_to_uninit_len (addr := rb0.sp - 0x2020#64)
    (bs := leBytes128 (ops.mulFn y1 f128OneE9)) (len := 16) (by simp))
  sym_steps 1
  rw [hw23_2, hw20_2, add_k_and_7ff_w_eq a 3 ha (by omega)]
  have hy2Eq := hAdd2
  rw [hFu2] at hy2Eq
  sym_branch hI3Eq
  · have h3Eq : (a + 3) % 2048 = z2 := by
      have h1 : BitVec.ofNat 32 ((a + 3) % 2048) = BitVec.ofNat 32 z2 := by simpa using hI3Eq
      have := congrArg BitVec.toNat h1; simp at this; omega
    rw [ite_eq_left_iff.mpr (fun h => absurd h3Eq h)]
    dsimp (config := { zeta := false, zetaHave := false }) only
    sym_bind_regs rbP
    exact Reaches.mono_pre (by sep_perm)
      (decfloat_round_padZ_ok onExit pl rb0 rbP 0x7b4#64 0x728#64 arr2 z2 _ _ hsp_le
        (Or.inr (Or.inr ⟨rfl, rfl⟩)) hlen2 hz2
        (fun hz2047 => hZ2047_2 hz2047 (h3Eq.trans hz2047)) rfl
        (by dsimp only [rbP]; exact hw20_2)
        (fun rb3 hsp3 hx19_3 hx22_3 hx23_3 hx24_3 hx28_3 hv0_3 hw20_3 hSimd3 =>
          Reaches.mono_pre (by sep_perm)
            (decfloat_round_limb3_ok onExit pl hPlSave C tp (ringSet arr2 z2 0#32) a ((z2 + 1) % 2048) _
              bits emin sign e2 oldErrno rb0 rb3 cap RPost
              hsp0 hsp_le (by unfold decfloatStackNeed decfloatCalleeStk; exact hCap)
              ha ((ringSet_length _ _ _).trans hlen2) (by omega)
              hsp3 (by rw [hx19_3]; exact hw19_2) hw20_3 hx22_3
              (by rw [hx23_3]; exact hw23_2)
              (by rw [hx24_3]; dsimp only [rbP]; simp [BitVec.truncate, BitVec.zeroExtend])
              (by rw [hx28_3]; exact hw28_2) (by rw [hv0_3]; exact hy2Eq) hSimd3))
        hSimd2c)
  · have h3Ne : (a + 3) % 2048 ≠ z2 := by
      intro heq; rw [heq] at hI3Eq; exact absurd hI3Eq (by simp)
    rw [ite_eq_right_iff.mpr (fun h => absurd h h3Ne)]
    dsimp (config := { zeta := false, zetaHave := false }) only
    sym_bind_regs rb3
    exact Reaches.mono_pre (by sep_perm)
      (decfloat_round_limb3_ok onExit pl hPlSave C tp arr2 a z2 _
        bits emin sign e2 oldErrno rb0 rb3 cap RPost
        hsp0 hsp_le (by unfold decfloatStackNeed decfloatCalleeStk; exact hCap)
        ha hlen2 hz2 rfl hw19_2 hw20_2 rfl hw23_2
        (by dsimp only [rb3]; simp [BitVec.truncate, BitVec.zeroExtend])
        hw28_2 hy2Eq hSimd2c)

/-- Stage `+06c0..+06f0`: Limb 1 accumulation + optional Limb 2 zero-pad -> `decfloat_round_limb2_ok`. -/
private theorem decfloat_round_limb1_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ops : F128Ops} {addStk subStk mulStk divStk fmodStk shStk : Nat}
    (hPl : DecfloatPlacement pl) (C : DecfloatCallees onExit pl ops addStk subStk mulStk divStk fmodStk)
    (tp : BitVec 64) (arr1 : List (BitVec 32)) (a z1 : Nat)
    (y0 : BitVec 128) (bits emin sign e2 oldErrno : BitVec 32)
    (rb0 rb1 : MachineRegs) (cap : Nat) (RPost : SepProp)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_le : 0x20b0 ≤ rb0.sp.toNat)
    (hCap : decfloatStackNeed addStk subStk mulStk divStk fmodStk shStk ≤ cap)
    (ha : a < 2048) (hlen1 : arr1.length = 2048) (hz1 : z1 < 2048)
    (hZ2047_1 : (z1 = 2047 ∧ ((a + 2) % 2048 = 2047 ∨ (a + 3) % 2048 = 2047) ∨
                 z1 = 2046 ∧ (a + 2) % 2048 = 2046) → ringGet arr1 2047 = 0#32)
    (hsp1 : rb1.sp = rb0.sp - 0x20b0#64)
    (hw19_1 : BitVec.truncate 32 rb1.x19 = emin)
    (hw20_1 : BitVec.truncate 32 rb1.x20 = BitVec.ofNat 32 z1)
    (hx22_1 : rb1.x22 = rb0.sp - 0x2000#64)
    (hw23_1 : BitVec.truncate 32 rb1.x23 = BitVec.ofNat 32 a)
    (hw24_1 : BitVec.truncate 32 rb1.x24 = BitVec.ofNat 32 ((a + 1) % 2048))
    (hw28_1 : BitVec.truncate 32 rb1.x28 = e2)
    (hv0_1 : rb1.simd.v0 = y0)
    (hSimd1 : CalleeSavedSimd rb0 rb1) :
    let (rvF, eoF) :=
      let y1 := ops.addFn (f128OfUInt32 (ringGet arr1 ((a + 1) % 2048))) (ops.mulFn y0 f128OneE9)
      let i2 := (a + 2) % 2048
      let (arr2, z2) := if i2 = z1 then (ringSet arr1 z1 0#32, (z1 + 1) % 2048) else (arr1, z1)
      let y2 := ops.addFn (f128OfUInt32 (ringGet arr2 i2)) (ops.mulFn y1 f128OneE9)
      let i3 := (a + 3) % 2048
      let (arr3, z3) := if i3 = z2 then (ringSet arr2 z2 0#32, (z2 + 1) % 2048) else (arr2, z2)
      let y3 := ops.addFn (f128OfUInt32 (ringGet arr3 i3)) (ops.mulFn y2 f128OneE9)
      let yInit := ops.mulFn y3 (f128OfInt32 sign)
      dfRoundStage760 ops arr3 a z3 yInit bits emin sign e2
    Reaches onExit (pl.atomAddr decfloatAtom.id + 0x6c0#64)
      (decfloatCode pl ∗ CodeAtomLoaded decfloatAtom pl ∗
        ptsTo (pl.atomAddr floatscan_cst16_off20Atom.id) .discarded (leBytes128 f128OneE9) ∗
        decfloatRoundRodata pl ∗ C.hex.ctx ∗ C.ctxEx ∗
        regsOwn rb1 ∗ StackBelow (rb0.sp - 0x20b0#64) (cap - 0x20b0) ∗
        DecfloatSavedRegs rb0.sp rb0 ∗
        ptsTo (rb0.sp - 0x2050#64) .full (leBytes32 sign) ∗ ptsToUninit (rb0.sp - 0x204c#64) 12 ∗
        ptsTo (rb0.sp - 0x2040#64) .full (leBytes32 bits) ∗ ptsToUninit (rb0.sp - 0x203c#64) 12 ∗
        ptsTo (rb0.sp - 0x2030#64) .full (leBytes128 (f128OfInt32 sign)) ∗
        ptsToUninit (rb0.sp - 0x2020#64) 16 ∗
        ptsToUninit (rb0.sp - 0x2010#64) 12 ∗ ptsToUninit (rb0.sp - 0x2004#64) 4 ∗
        ptsToWords32 (rb0.sp - 0x2000#64) arr1 ∗
        tpidrOwn .discarded tp ∗
        ptsTo (tp - 0xa4#64) .full (leBytes32 oldErrno) ∗ RPost)
      fun pc' =>
        ⌜pc' = rb0.x30⌝ ∗
        sepExists fun rb' =>
          ⌜CalleeSavedPreserved rb0 rb' ∧ rb'.simd.v0 = rvF⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp cap ∗
          tpidrOwn .discarded tp ∗
          ptsTo (tp - 0xa4#64) .full (leBytes32 (eoF.getD oldErrno)) ∗ RPost := by
  have hPlSave := hPl
  have hP := (decfloatPl_round hPl).2.2
  have hv6cc := hP.1; have hv6e0 := hP.2.1; have hv6e8 := hP.2.2.1
  unfold decfloatStackNeed decfloatCalleeStk at hCap
  have hArrBd : (rb0.sp - 0x2000#64).toNat + 8192 ≤ 2 ^ 64 := by bv_omega
  have hsp16 : (rb0.sp - 0x20b0#64).toNat % 16 = 0 := sp_sub_20b0_align16 rb0.sp hsp0
  have hCtxHex : (decfloatCode pl ∗ CodeAtomLoaded decfloatAtom pl ∗
      ptsTo (pl.atomAddr floatscan_cst16_off20Atom.id) .discarded (leBytes128 f128OneE9) ∗
      decfloatRoundRodata pl ∗ C.hex.ctx ∗ C.ctxEx) ⊢ C.hex.ctx :=
    Entails.trans (by sep_perm : _ ⊢ C.hex.ctx ∗ (decfloatCode pl ∗ CodeAtomLoaded decfloatAtom pl ∗
      ptsTo (pl.atomAddr floatscan_cst16_off20Atom.id) .discarded (leBytes128 f128OneE9) ∗ decfloatRoundRodata pl ∗ C.ctxEx)) (sepConj_elim_left _ _)
  have hrb1 : rb1 = { rb1 with sp := rb0.sp - 0x20b0#64, x22 := rb0.sp - 0x2000#64 } := by
    cases rb1; simp only [MachineRegs.mk.injEq, true_and, and_true]; exact ⟨hx22_1, hsp1⟩
  sep_apply (Entails.of_eq (congrArg regsOwn hrb1))
  sym_steps 3
  sym_call (AbiCallOk.mono_ctx hCtxHex C.hex.hMul)
  have hSimd1a := hSimd1.trans_cs hcs
  sym_open_inv as ⟨hMul1⟩
  rw [hv0_1] at hMul1
  sym_steps 1
  rw [hMul1]
  sep_apply (ptsTo_focus_u32_ring ((a + 1) % 2048) hlen1 hArrBd)
  sym_open_inv as ⟨R1, hRest1⟩
  have hMod1 : (a + 1) % 2048 % 2048 = (a + 1) % 2048 := Nat.mod_eq_of_lt (by omega)
  rw [hMod1] at hRest1 ⊢
  rw [← sxtw_lsl2_of_lt2048 _ (by omega), ← hw24_1]
  sym_steps 1
  rw [hw24_1, sxtw_lsl2_of_lt2048 _ (by omega)]
  sep_apply (hRest1 (ringGet arr1 ((a + 1) % 2048)))
  rw [ringSet_ringGet_id arr1 ((a + 1) % 2048) hlen1]
  sym_steps 2
  sym_call (AbiCallOk.mono_ctx hCtxHex C.hex.hFloatUn)
  have hSimd1b := hSimd1a.trans_cs hcs
  sym_open_inv as ⟨hFu1⟩
  sym_steps 1
  sym_call (AbiCallOk.mono_ctx hCtxHex C.hex.hAdd)
  have hSimd1c := hSimd1b.trans_cs hcs
  sym_open_inv as ⟨hAdd1⟩
  sep_apply (stackFrame_ptsTo_to_uninit_len (addr := rb0.sp - 0x2020#64)
    (bs := leBytes128 (ops.mulFn y0 f128OneE9)) (len := 16) (by simp))
  sym_steps 1
  rw [hw23_1, hw20_1, add_k_and_7ff_w_eq a 2 ha (by omega)]
  have hy1Eq := hAdd1
  rw [hFu1] at hy1Eq
  sym_branch hI2Eq
  · have h2Eq : (a + 2) % 2048 = z1 := by
      have h1 : BitVec.ofNat 32 ((a + 2) % 2048) = BitVec.ofNat 32 z1 := by simpa using hI2Eq
      have := congrArg BitVec.toNat h1; simp at this; omega
    rw [ite_eq_left_iff.mpr (fun h => absurd h2Eq h)]
    dsimp (config := { zeta := false, zetaHave := false }) only
    sym_bind_regs rbP
    exact Reaches.mono_pre (by sep_perm)
      (decfloat_round_padZ_ok onExit pl rb0 rbP 0x7a0#64 0x6f4#64 arr1 z1 _ _ hsp_le
        (Or.inr (Or.inl ⟨rfl, rfl⟩)) hlen1 hz1
        (fun hz2047 => hZ2047_1 (Or.inl ⟨hz2047, Or.inl (h2Eq.trans hz2047)⟩)) rfl
        (by dsimp only [rbP]; exact hw20_1)
        (fun rb2 hsp2 hx19_2 hx22_2 hx23_2 hx24_2 hx28_2 hv0_2 hw20_2 hSimd2 =>
          Reaches.mono_pre (by sep_perm)
            (decfloat_round_limb2_ok onExit pl hPlSave C tp (ringSet arr1 z1 0#32) a ((z1 + 1) % 2048) _
              bits emin sign e2 oldErrno rb0 rb2 cap RPost
              hsp0 hsp_le (by unfold decfloatStackNeed decfloatCalleeStk; exact hCap)
              ha ((ringSet_length _ _ _).trans hlen1) (by omega)
              (fun hz2_2047 h3_2047 => by
                have hz1_2046 : z1 = 2046 := by omega
                have h2_2046 : (a + 2) % 2048 = 2046 := by omega
                have h0 := hZ2047_1 (Or.inr ⟨hz1_2046, h2_2046⟩)
                have hne2047 : z1 % 2048 ≠ 2047 % 2048 := by omega
                rw [ringGet_ringSet_ne arr1 z1 2047 0#32 hne2047]; exact h0)
              hsp2 (by rw [hx19_2]; exact hw19_1) hw20_2 hx22_2
              (by rw [hx23_2]; exact hw23_1)
              (by rw [hx24_2]; dsimp only [rbP]; simp [BitVec.truncate, BitVec.zeroExtend])
              (by rw [hx28_2]; exact hw28_1) (by rw [hv0_2]; exact hy1Eq) hSimd2))
        hSimd1c)
  · have h2Ne : (a + 2) % 2048 ≠ z1 := by
      intro heq; rw [heq] at hI2Eq; exact absurd hI2Eq (by simp)
    rw [ite_eq_right_iff.mpr (fun h => absurd h h2Ne)]
    dsimp (config := { zeta := false, zetaHave := false }) only
    sym_bind_regs rb2
    exact Reaches.mono_pre (by sep_perm)
      (decfloat_round_limb2_ok onExit pl hPlSave C tp arr1 a z1 _
        bits emin sign e2 oldErrno rb0 rb2 cap RPost
        hsp0 hsp_le (by unfold decfloatStackNeed decfloatCalleeStk; exact hCap)
        ha hlen1 hz1
        (fun hz2047 h3_2047 => hZ2047_1 (Or.inl ⟨hz2047, Or.inr h3_2047⟩))
        rfl hw19_1 hw20_1 rfl hw23_1
        (by dsimp only [rb2]; simp [BitVec.truncate, BitVec.zeroExtend])
        hw28_1 hy1Eq hSimd1c)

/-- Proves `+069c..+0ac4` of `decfloatAtom` matching `decfloatRound`. -/
public theorem decfloat_round_69c_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ops : F128Ops} {addStk subStk mulStk divStk fmodStk shStk : Nat}
    (hPl : DecfloatPlacement pl) (C : DecfloatCallees onExit pl ops addStk subStk mulStk divStk fmodStk)
    (tp : BitVec 64) (arr : List (BitVec 32)) (a z : Nat)
    (bits emin sign e2 oldErrno : BitVec 32)
    (rb0 rbE : MachineRegs) (cap : Nat) (RPost : SepProp)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_le : 0x20b0 ≤ rb0.sp.toNat)
    (hCap : decfloatStackNeed addStk subStk mulStk divStk fmodStk shStk ≤ cap)
    (hInv : RingInv arr a z 36#32)
    (hspE : rbE.sp = rb0.sp - 0x20b0#64)
    (hw19E : BitVec.truncate 32 rbE.x19 = emin)
    (hw20E : BitVec.truncate 32 rbE.x20 = BitVec.ofNat 32 z)
    (hx22E : rbE.x22 = rb0.sp - 0x2000#64)
    (hw23E : BitVec.truncate 32 rbE.x23 = BitVec.ofNat 32 a)
    (hw10E : BitVec.truncate 32 rbE.x10 = BitVec.ofNat 32 (a + 1))
    (hw28E : BitVec.truncate 32 rbE.x28 = e2)
    (hSimd : CalleeSavedSimd rb0 rbE) :
    let (rv, eo) := decfloatRound ops arr a z bits emin sign e2
    Reaches onExit (decfloatAddr pl + 0x69c#64)
      (decfloatRoundCode pl ∗ decfloatRoundRodata pl ∗ C.hex.ctx ∗ C.ctxEx ∗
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
  have hPlSave := hPl
  have hP := decfloatPl_round hPl
  have hv6ac := hP.1; have hv6b4 := hP.2.1
  unfold decfloatStackNeed decfloatCalleeStk at hCap
  have hStepEq : decfloatRound ops arr a z bits emin sign e2 =
      (let y0 := ops.addFn (f128OfUInt32 (ringGet arr a)) 0#128
       let (arr1, z1) := if (a + 1) % 2048 = z then (ringSet arr z 0#32, (z + 1) % 2048) else (arr, z)
       let y1 := ops.addFn (f128OfUInt32 (ringGet arr1 ((a + 1) % 2048))) (ops.mulFn y0 f128OneE9)
       let i2 := (a + 2) % 2048
       let (arr2, z2) := if i2 = z1 then (ringSet arr1 z1 0#32, (z1 + 1) % 2048) else (arr1, z1)
       let y2 := ops.addFn (f128OfUInt32 (ringGet arr2 i2)) (ops.mulFn y1 f128OneE9)
       let i3 := (a + 3) % 2048
       let (arr3, z3) := if i3 = z2 then (ringSet arr2 z2 0#32, (z2 + 1) % 2048) else (arr2, z2)
       let y3 := ops.addFn (f128OfUInt32 (ringGet arr3 i3)) (ops.mulFn y2 f128OneE9)
       let yInit := ops.mulFn y3 (f128OfInt32 sign)
       dfRoundStage760 ops arr3 a z3 yInit bits emin sign e2) :=
    decfloatRound_eq_stage760 ops arr a z bits emin sign e2 hInv.ha hInv.hz hInv.hne
  rw [hStepEq]
  have hArrBd : (rb0.sp - 0x2000#64).toNat + 8192 ≤ 2 ^ 64 := by bv_omega
  have hsp16 : (rb0.sp - 0x20b0#64).toNat % 16 = 0 := sp_sub_20b0_align16 rb0.sp hsp0
  have haMod : a % 2048 = a := Nat.mod_eq_of_lt hInv.ha
  have hCtxHex : (decfloatCode pl ∗ CodeAtomLoaded decfloatAtom pl ∗
      ptsTo (pl.atomAddr floatscan_cst16_off20Atom.id) .discarded (leBytes128 f128OneE9) ∗
      decfloatRoundRodata pl ∗ C.hex.ctx ∗ C.ctxEx) ⊢ C.hex.ctx :=
    Entails.trans (by sep_perm : _ ⊢ C.hex.ctx ∗ (decfloatCode pl ∗ CodeAtomLoaded decfloatAtom pl ∗
      ptsTo (pl.atomAddr floatscan_cst16_off20Atom.id) .discarded (leBytes128 f128OneE9) ∗ decfloatRoundRodata pl ∗ C.ctxEx)) (sepConj_elim_left _ _)
  have hRo20 : RODataAtomLoaded floatscan_cst16_off20Atom pl ⊢
      ptsTo (pl.atomAddr floatscan_cst16_off20Atom.id) .discarded (leBytes128 f128OneE9) := by
    rw [← cst16_off20_ro_df.2]; exact roDataAtomLoaded_noRelocs cst16_off20_ro_df.1 rfl
  have hSplitA0 : ptsToUninit (rb0.sp - 0x2010#64) 16 =
      ptsToUninit (rb0.sp - 0x2010#64) 12 ∗ ptsToUninit (rb0.sp - 0x2004#64) 4 := by
    have s := ptsToUninit_split (rb0.sp - 0x2010#64) 12 4 (by bv_omega)
    rw [show rb0.sp - 0x2010#64 + BitVec.ofNat 64 12 = rb0.sp - 0x2004#64 by bv_omega] at s
    exact s
  have hrbE : rbE = { rbE with sp := rb0.sp - 0x20b0#64, x22 := rb0.sp - 0x2000#64 } := by
    cases rbE; simp only [MachineRegs.mk.injEq, true_and, and_true]; exact ⟨hx22E, hspE⟩
  sep_apply (Entails.of_eq (congrArg regsOwn hrbE))
  sep_apply (Entails.of_eq hSplitA0)
  unfold decfloatAddr decfloatRoundCode
  sep_apply hRo20
  rw [decfloatAtom_id_eq]
  sym_steps 1
  rw [hw23E, hw20E]
  sym_branch hAEqZ
  · exfalso
    have h1 : BitVec.ofNat 32 a = BitVec.ofNat 32 z := by simpa using hAEqZ
    have h2 := congrArg BitVec.toNat h1
    simp only [BitVec.toNat_ofNat] at h2
    have := hInv.ha; have := hInv.hz
    exact hInv.hne (by omega)
  sep_apply (ptsTo_focus_u32_ring a hInv.hlen hArrBd)
  sym_open_inv as ⟨Ra0, hRestA0⟩
  rw [haMod] at hRestA0 ⊢
  rw [← sxtw_lsl2_of_lt2048 a hInv.ha, ← hw23E]
  sym_steps 1
  rw [hw23E, sxtw_lsl2_of_lt2048 a hInv.ha]
  sep_apply (hRestA0 (ringGet arr a))
  rw [ringSet_ringGet_id arr a hInv.hlen]
  sym_steps 1
  rw [hw10E, add_one_and_7ff_w_eq a hInv.ha]
  sym_call (AbiCallOk.mono_ctx hCtxHex C.hex.hFloatUn)
  have hSimd0a := hSimd.trans_cs hcs
  sym_open_inv as ⟨hv0_0a⟩
  sym_steps 1
  sym_call (AbiCallOk.mono_ctx hCtxHex C.hex.hAdd)
  have hSimd0b := hSimd0a.trans_cs hcs
  sym_open_inv as ⟨hv0_0b⟩
  have hy0Eq := hv0_0b
  rw [hv0_0a] at hy0Eq
  sym_steps 1
  rw [hw20E]
  sym_branch hI1Eq
  · have h1Eq : (a + 1) % 2048 = z := by
      have h1 : BitVec.ofNat 32 ((a + 1) % 2048) = BitVec.ofNat 32 z := by simpa using hI1Eq
      have := congrArg BitVec.toNat h1; simp at this; have := hInv.hz; omega
    rw [ite_eq_left_iff.mpr (fun h => absurd h1Eq h)]
    dsimp (config := { zeta := false, zetaHave := false }) only
    sym_bind_regs rbP
    exact Reaches.mono_pre (by sep_perm)
      (decfloat_round_padZ_ok onExit pl rb0 rbP 0x78c#64 0x6c0#64 arr z _ _ hsp_le
        (Or.inl ⟨rfl, rfl⟩) hInv.hlen hInv.hz
        (fun hz2047 => by
          have hg := good2047_zero_when_short (hz2047 ▸ hInv.h2047) (by omega)
          simp only [ringGet, show (2047 : Nat) % 2048 = 2047 by omega]; exact hg)
        rfl (by dsimp only [rbP]; exact hw20E)
        (fun rb1 hsp1 hx19_1 hx22_1 hx23_1 hx24_1 hx28_1 hv0_1 hw20_1 hSimd1 =>
          Reaches.mono_pre (by sep_perm)
            (decfloat_round_limb1_ok onExit pl hPlSave C tp (ringSet arr z 0#32) a ((z + 1) % 2048)
              (ops.addFn (f128OfUInt32 (ringGet arr a)) 0#128)
              bits emin sign e2 oldErrno rb0 rb1 cap RPost
              hsp0 hsp_le (by unfold decfloatStackNeed decfloatCalleeStk; exact hCap)
              hInv.ha ((ringSet_length _ _ _).trans hInv.hlen) (by omega)
              (fun hcase => by
                have hne2047 : z % 2048 ≠ 2047 % 2048 := by rcases hcase with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
                rw [ringGet_ringSet_ne arr z 2047 0#32 hne2047]
                have hg := hInv.h2047
                rcases hg with ⟨haSmall, _⟩ | hin | hzero
                · rcases hcase with ⟨_, h2 | h3⟩ | ⟨_, h2⟩ <;> omega
                · unfold inRing2048 at hin; rcases hcase with ⟨_, h2 | h3⟩ | ⟨_, h2⟩ <;> omega
                · simp only [ringGet, show (2047 : Nat) % 2048 = 2047 by omega]; exact hzero)
              hsp1 (by rw [hx19_1]; exact hw19E) hw20_1 hx22_1
              (by rw [hx23_1]; exact hw23E)
              (by rw [hx24_1]; dsimp only [rbP]; simp [BitVec.truncate, BitVec.zeroExtend])
              (by rw [hx28_1]; exact hw28E) (by rw [hv0_1]; exact hy0Eq) hSimd1))
        hSimd0b)
  · have h1Ne : (a + 1) % 2048 ≠ z := by
      intro heq; rw [heq] at hI1Eq; exact absurd hI1Eq (by simp)
    rw [ite_eq_right_iff.mpr (fun h => absurd h h1Ne)]
    dsimp (config := { zeta := false, zetaHave := false }) only
    sym_bind_regs rb1
    exact Reaches.mono_pre (by sep_perm)
      (decfloat_round_limb1_ok onExit pl hPlSave C tp arr a z
        (ops.addFn (f128OfUInt32 (ringGet arr a)) 0#128)
        bits emin sign e2 oldErrno rb0 rb1 cap RPost
        hsp0 hsp_le (by unfold decfloatStackNeed decfloatCalleeStk; exact hCap)
        hInv.ha hInv.hlen hInv.hz
        (fun hcase => by
          have hg := hInv.h2047
          rcases hg with ⟨haSmall, _⟩ | hin | hzero
          · rcases hcase with ⟨_, h2 | h3⟩ | ⟨_, h2⟩ <;> omega
          · unfold inRing2048 at hin; rcases hcase with ⟨h1, h2 | h3⟩ | ⟨h1, h2⟩ <;> omega
          · simp only [ringGet, show (2047 : Nat) % 2048 = 2047 by omega]; exact hzero)
        rfl hw19E hw20E rfl hw23E
        (by dsimp only [rb1]; simp [BitVec.truncate, BitVec.zeroExtend])
        hw28E hy0Eq hSimd0b)

end VerifiedLibraries.MuslRust
