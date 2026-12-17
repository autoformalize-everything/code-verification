/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Curve25519.Scalar52Base
public import LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base
import LibsignalBinary.Proofs.Crypto.Curve25519.SubtleCtEq
import ProofLib.VDec.Lift.AbiBridge
import ProofLib.VDec.IR.Tactics
import LibsignalBinary.Proofs.Crypto.Curve25519.ScalarLowIR
import GeneratedLean.VDec.Scalar52MontMulDecomp
meta import LibsignalBinary.Proofs.Crypto.Curve25519.ScalarLowIR

/-!
# Verification of `Scalar52::montgomery_mul` (`LibsignalBinary.Proofs.Crypto.Curve25519.Scalar52Mont`)

Verifies the 329-instruction Curve25519 `Scalar52::montgomery_mul` CIOS Montgomery multiplication
atom in `GeneratedLean.CryptoAtoms` via `ProofLib.VDec` `LowIR`, reusing the algebraic CIOS and
conditional-subtraction theorems in `Scalar52Base`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Curve25519.Scalar52Mont

open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp Dfrac AbiSpec AbiCallOk CodeAtomLoaded emp ptsTo ptsToU64 ptsToUninit
  Entails sepConj sepExists sepConj_elim_left sepConj_elim_right sepConj_mono
  sepExists_intro ptsToUninit_add)
open AtomSep.ObjLink (LinkPlacement)
open LibsignalBinary.Generated.Crypto (
  rNvMs2_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u646scalarNtB5_8Scalar5214montgomery_mulAtom
  rINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalekAtom)
open LibsignalBinary.Proofs.Crypto.Curve25519.Scalar52Base (
  Scalar52 Scalar52Limbs52 Scalar52Canonical scalar52Val scalar52Bytes scalar52PtsTo
  ptsTo_scalar52Bytes_eq pow2_260 rInvModL pair128 mask52_lt scalar52_cells_eq
  pair128_mul_lt pair128_mul_comm_lt pair128_mul_const_lt pair128_ubfx20_lsl44_lt
  adc_step_lt adc_step_cross_lt mont_div52_col split52_col pair128_split52_last
  cios_montgomery_mod_spec condSubL_spec montgomery_out_eq_mod d2_sub_norm uxtb_uxtb_eq)
open LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base (subtleBlackBoxU8Sym subtleBlackBoxU8Spec)
open LibsignalBinary.Proofs.Crypto.Curve25519.SubtleCtEq (subtle_black_box_u8_atom_ok)
open VerifiedLibraries.Common (edOrderL)
open GeneratedLean.VDec.Scalar52MontMulDecomp (
  scalar52MontMulMachCFG scalar52MontMulHints scalar52MontMulIR
  scalar52MontMul_ir_0 scalar52MontMul_ir_1 scalar52MontMul_ir_2
  scalar52MontMul_decompiled scalar52MontMul_all64)
open VDec.IR (IRFn CalleeEnv Val wpOps envGetList envGet allocasUninit sepPure_intro wpOps_conseq wpOps_pure_left
  wpOps_loadPair64_pair wpOps_load64_at wpOps_call1 wpOps_storePair64_uninit_at wpOps_store64_uninit)
open VDec.Lift (calleeEnvOfList abiCallSpec CalleeAbiEnv calleeAbiEnv_1 calleeEntryOk_abi
  liftFnAtom_abi_sound_withMaxCalleeStack irFnOk_abi3)

/-- Mangled symbol name for `curve25519_dalek::backend::serial::u64::scalar::Scalar52::montgomery_mul`. -/
@[expose] def scalar52MontgomeryMulSym : String :=
  "_RNvMs2_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u646scalarNtB5_8Scalar5214montgomery_mul"

/-- `AbiSpec` for `Scalar52::montgomery_mul(out: *mut Scalar52, a: &Scalar52, b: &Scalar52)`:
computes canonical `out = a * b * R⁻¹ mod L` (`R = 2^260`), requiring 256 bytes of stack. -/
@[expose] def scalar52MontgomeryMulSpec (outPtr aPtr bPtr : BitVec 64)
    (dqA dqB : Dfrac) (a b : Scalar52) : AbiSpec where
  stackNeed := 256
  pre := fun rb =>
    ⌜rb.x0 = outPtr ∧ rb.x1 = aPtr ∧ rb.x2 = bPtr ∧
      Scalar52Limbs52 a ∧ Scalar52Limbs52 b ∧
      scalar52Val a * scalar52Val b < pow2_260 * edOrderL⌝ ∗
    ptsToUninit outPtr 40 ∗
    ptsTo aPtr dqA (scalar52Bytes a) ∗
    ptsTo bPtr dqB (scalar52Bytes b)
  post := fun _ _ =>
    (sepExists fun out : Scalar52 =>
      ⌜Scalar52Canonical out ∧
        scalar52Val out = (scalar52Val a * scalar52Val b * rInvModL) % edOrderL ∧
        (scalar52Val out * pow2_260) % edOrderL = (scalar52Val a * scalar52Val b) % edOrderL⌝ ∗
      ptsTo outPtr .full (scalar52Bytes out)) ∗
    ptsTo aPtr dqA (scalar52Bytes a) ∗
    ptsTo bPtr dqB (scalar52Bytes b)

#derive_abi_frames scalar52MontgomeryMulSpec

/-! ## 1. Atom Proof -/

private theorem mont_relocs_eq :
    rNvMs2_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u646scalarNtB5_8Scalar5214montgomery_mulAtom.relocs =
      [{ offset := 0x4a4, kind := .call26, target := .sym subtleBlackBoxU8Sym false, addend := 0 }] := rfl

/-- Atom-level proof of `Scalar52::montgomery_mul` via `ProofLib.VDec` `LowIR`. -/
theorem scalar52_montgomery_mul_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (outPtr aPtr bPtr : BitVec 64) (dqA dqB : Dfrac) (a b : Scalar52)
    (hven : pl.veneerAt
      rNvMs2_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u646scalarNtB5_8Scalar5214montgomery_mulAtom.id
      0x4a4 = none)
    (hsym : pl.symAddr subtleBlackBoxU8Sym =
      pl.atomAddr rINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalekAtom.id) :
    AbiCallOk onExit
      (pl.atomAddr rNvMs2_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u646scalarNtB5_8Scalar5214montgomery_mulAtom.id)
      (CodeAtomLoaded rNvMs2_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u646scalarNtB5_8Scalar5214montgomery_mulAtom pl ∗
        CodeAtomLoaded rINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalekAtom pl)
      (scalar52MontgomeryMulSpec outPtr aPtr bPtr dqA dqB a b) := by
  let callees : CalleeEnv :=
    calleeEnvOfList pl scalar52MontMulMachCFG.symSigs [fun s => s = abiCallSpec 1 1 subtleBlackBoxU8Spec]
  have hcallees : CalleeAbiEnv onExit
      rNvMs2_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u646scalarNtB5_8Scalar5214montgomery_mulAtom pl
      (CodeAtomLoaded rNvMs2_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u646scalarNtB5_8Scalar5214montgomery_mulAtom pl ∗
        CodeAtomLoaded rINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalekAtom pl)
      16 scalar52MontMulMachCFG.symSigs callees := by
    apply calleeAbiEnv_1
    refine calleeEntryOk_abi (symName := subtleBlackBoxU8Sym) rfl ?_ ?_
    · intro r hr _ _
      rw [mont_relocs_eq] at hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      subst hr; exact hven
    · intro irSpec hir
      refine ⟨subtleBlackBoxU8Spec, hir, ⟨by intro _; rfl, by intro _ _; rfl⟩, by decide, ?_⟩
      rw [hsym]; exact AbiCallOk.mono_ctx (sepConj_elim_right _ _) (subtle_black_box_u8_atom_ok onExit pl)
  refine liftFnAtom_abi_sound_withMaxCalleeStack
    rNvMs2_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u646scalarNtB5_8Scalar5214montgomery_mulAtom
    scalar52MontMulMachCFG scalar52MontMulHints scalar52MontMulIR callees
    (scalar52MontgomeryMulSpec outPtr aPtr bPtr dqA dqB a b) 3 0 16
    (sepConj_elim_left _ _) scalar52MontMul_decompiled scalar52MontMul_all64 rfl rfl rfl rfl
    ⟨by intro _; rfl, by intro _ _; rfl⟩ hcallees ?_
  apply irFnOk_abi3; intro ab a0 a1 a2
  dsimp only [scalar52MontgomeryMulSpec, IRFn.allocas, IRFn.entry, allocasUninit]
  ir_enter_rev scalar52MontMul_ir_0
  apply wpOps_conseq (P2 := ⌜a0 = outPtr ∧ a1 = aPtr ∧ a2 = bPtr ∧
      Scalar52Limbs52 a ∧ Scalar52Limbs52 b ∧ scalar52Val a * scalar52Val b < pow2_260 * edOrderL⌝ ∗
    (ptsToUninit outPtr 40 ∗ ptsTo aPtr dqA (scalar52Bytes a) ∗ ptsTo bPtr dqB (scalar52Bytes b))) (by sep_cancel)
  apply wpOps_pure_left; intro ⟨h0, h1, h2, ha, hb, hab_lt⟩; subst a0; subst a1; subst a2
  refine wpOps_conseq (P2 :=
    ptsToUninit outPtr 16 ∗ ptsToUninit (outPtr + 16#64) 16 ∗ ptsToUninit (outPtr + 32#64) 8 ∗
    ptsToU64 aPtr dqA a.l0 ∗ ptsToU64 (aPtr + 8#64) dqA a.l1 ∗
    ptsToU64 (aPtr + 16#64) dqA a.l2 ∗ ptsToU64 (aPtr + 24#64) dqA a.l3 ∗ ptsToU64 (aPtr + 32#64) dqA a.l4 ∗
    ptsToU64 bPtr dqB b.l0 ∗ ptsToU64 (bPtr + 8#64) dqB b.l1 ∗
    ptsToU64 (bPtr + 16#64) dqB b.l2 ∗ ptsToU64 (bPtr + 24#64) dqB b.l3 ∗ ptsToU64 (bPtr + 32#64) dqB b.l4) ?_ ?_
  · rw [ptsTo_scalar52Bytes_eq, ptsTo_scalar52Bytes_eq]; unfold scalar52PtsTo
    rw [ptsToUninit_add (addr := outPtr) (m := 16) (n := 24) (by omega),
        ptsToUninit_add (addr := outPtr + 16#64) (m := 16) (n := 8) (by omega)]
    simp only [BitVec.add_assoc]; sep_cancel
  -- Block 0: load limbs of `a` and `b`, begin CIOS partial products
  refine wpOps_loadPair64_pair (addr1 := aPtr) (addr2 := aPtr + 8#64) (dq := dqA) (v1 := a.l0) (v2 := a.l1) rfl rfl (by ir_pull_frame) ?_
  refine wpOps_loadPair64_pair (addr1 := bPtr) (addr2 := bPtr + 8#64) (dq := dqB) (v1 := b.l0) (v2 := b.l1) rfl rfl (by ir_pull_frame) ?_
  ir_bind_pure 0 2
  refine wpOps_loadPair64_pair (addr1 := aPtr + 16#64) (addr2 := aPtr + 24#64) (dq := dqA) (v1 := a.l2) (v2 := a.l3) hv0_4 (by rw [BitVec.add_assoc]; rfl) (by ir_pull_frame) ?_
  ir_bind_pure 0 6
  refine wpOps_loadPair64_pair (addr1 := bPtr + 16#64) (addr2 := bPtr + 24#64) (dq := dqB) (v1 := b.l2) (v2 := b.l3) hv0_11 (by rw [BitVec.add_assoc]; rfl) (by ir_pull_frame) ?_
  ir_bind_pure 0 13
  refine wpOps_load64_at (addr := bPtr + 32#64) (dq := dqB) (v := b.l4) hv0_19 (by ir_pull_frame) ?_
  ir_bind_pure 0 21
  refine wpOps_load64_at (addr := aPtr + 32#64) (dq := dqA) (v := a.l4) hv0_26 (by ir_pull_frame) ?_
  ir_bind_pure 0 28; apply wpOps.nil; dsimp only [VDec.IR.wpTerm, envGetList, envGet, List.map]
  -- Block 1: pure CIOS columns 1..6
  ir_enter_rev scalar52MontMul_ir_1; ir_bind_pure 1 0
  apply wpOps.nil; dsimp only [VDec.IR.wpTerm, envGetList, envGet, List.map]
  -- Block 2: CIOS columns 7..8, conditional subtraction of L, black_box barrier, stores to outPtr
  ir_enter_rev scalar52MontMul_ir_2; ir_bind_pure 2 0
  apply wpOps_call1 (spec := abiCallSpec 1 1 subtleBlackBoxU8Spec)
    (R := ptsToUninit outPtr 16 ∗ ptsToUninit (outPtr + 16#64) 16 ∗ ptsToUninit (outPtr + 32#64) 8 ∗
      ptsToU64 aPtr dqA a.l0 ∗ ptsToU64 (aPtr + 8#64) dqA a.l1 ∗
      ptsToU64 (aPtr + 16#64) dqA a.l2 ∗ ptsToU64 (aPtr + 24#64) dqA a.l3 ∗ ptsToU64 (aPtr + 32#64) dqA a.l4 ∗
      ptsToU64 bPtr dqB b.l0 ∗ ptsToU64 (bPtr + 8#64) dqB b.l1 ∗
      ptsToU64 (bPtr + 16#64) dqB b.l2 ∗ ptsToU64 (bPtr + 24#64) dqB b.l3 ∗ ptsToU64 (bPtr + 32#64) dqB b.l4)
  · exact rfl
  · ir_abi_simp; dsimp only [subtleBlackBoxU8Spec]; sep_cancel
  · intro bbRet
    ir_abi_simp; dsimp only [subtleBlackBoxU8Spec]; apply wpOps_pure_left; intro hbb
    ir_bind_pure 2 81
    refine wpOps_storePair64_uninit_at (addr := outPtr) (new1 := v2_97) (new2 := v2_102) rfl rfl rfl (by ir_pull_frame) ?_
    ir_bind_pure 2 104
    refine wpOps_storePair64_uninit_at (addr := outPtr + 16#64) (new1 := v2_107) (new2 := v2_111) hv2_113 rfl rfl (by ir_pull_frame) ?_
    ir_bind_pure 2 115
    apply wpOps_store64_uninit (R := _)
    · dsimp only [envGet, Val.as64]; rw [hv2_118]; ir_pull_frame
    · apply wpOps.nil; dsimp only [VDec.IR.wpTerm]
      change _ ⊢ ((sepExists fun out : Scalar52 =>
          ⌜Scalar52Canonical out ∧
            scalar52Val out = (scalar52Val a * scalar52Val b * rInvModL) % edOrderL ∧
            (scalar52Val out * pow2_260) % edOrderL = (scalar52Val a * scalar52Val b) % edOrderL⌝ ∗
          ptsTo outPtr .full (scalar52Bytes out)) ∗
        ptsTo aPtr dqA (scalar52Bytes a) ∗ ptsTo bPtr dqB (scalar52Bytes b)) ∗ emp
      -- Pure CIOS 9-column arithmetic + conditional subtraction
      rcases ha with ⟨ha0, ha1, ha2, ha3, ha4⟩; rcases hb with ⟨hb0, hb1, hb2, hb3, hb4⟩
      have hL0 : (0x2631a5cf5d3ed#64 : BitVec 64).toNat = 0x2631a5cf5d3ed := by decide
      have hL1 : (0xdea2f79cd6581#64 : BitVec 64).toNat = 0xdea2f79cd6581 := by decide
      have hL2 : (0x14def9#64 : BitVec 64).toNat = 0x14def9 := by decide
      have ⟨hp00, b00⟩ := pair128_mul_comm_lt ha0 hb0 hv0_17 hv0_29
      have ⟨hp01, b01⟩ := pair128_mul_comm_lt ha0 hb1 hv0_31 hv0_28; have ⟨hp10, b10⟩ := pair128_mul_lt ha1 hb0 hv0_30 hv0_32
      have ⟨hp02, b02⟩ := pair128_mul_comm_lt ha0 hb2 hv0_34 hv0_37; have ⟨hp20, b20⟩ := pair128_mul_lt ha2 hb0 hv0_36 hv0_38
      have ⟨hp03, b03⟩ := pair128_mul_comm_lt ha0 hb3 hv0_39 hv0_42; have ⟨hp30, b30⟩ := pair128_mul_lt ha3 hb0 hv1_23 hv1_14
      have ⟨hp04, b04⟩ := pair128_mul_comm_lt ha0 hb4 hv0_45 hv0_46; have ⟨hp40, b40⟩ := pair128_mul_lt ha4 hb0 hv1_38 hv1_45
      have ⟨hp11, b11⟩ := pair128_mul_lt ha1 hb1 hv0_33 hv0_35
      have ⟨hp12, b12⟩ := pair128_mul_comm_lt ha1 hb2 hv1_7 hv1_11;  have ⟨hp21, b21⟩ := pair128_mul_lt ha2 hb1 hv0_57 hv0_58
      have ⟨hp13, b13⟩ := pair128_mul_comm_lt ha1 hb3 hv0_49 hv0_52; have ⟨hp31, b31⟩ := pair128_mul_lt ha3 hb1 hv1_32 hv1_59
      have ⟨hp14, b14⟩ := pair128_mul_comm_lt ha1 hb4 hv1_67 hv1_86; have ⟨hp41, b41⟩ := pair128_mul_lt ha4 hb1 hv1_100 hv1_105
      have ⟨hp22, b22⟩ := pair128_mul_lt ha2 hb2 hv0_130 hv0_138
      have ⟨hp23, b23⟩ := pair128_mul_comm_lt ha2 hb3 hv0_50 hv0_55; have ⟨hp32, b32⟩ := pair128_mul_lt ha3 hb2 hv1_93 hv1_99
      have ⟨hp24, b24⟩ := pair128_mul_comm_lt ha2 hb4 hv0_56 hv0_41; have ⟨hp42, b42⟩ := pair128_mul_lt ha4 hb2 hv0_51 hv0_48
      have ⟨hp33, b33⟩ := pair128_mul_lt ha3 hb3 hv0_43 hv0_40
      have ⟨hp34, b34⟩ := pair128_mul_comm_lt ha3 hb4 hv0_54 hv0_53; have ⟨hp43, b43⟩ := pair128_mul_lt ha4 hb3 hv0_44 hv0_47
      have ⟨hp44, b44⟩ := pair128_mul_lt ha4 hb4 hv2_15 hv2_6
      have ⟨hs1, bs1⟩ := adc_step_lt hp10 hp01 b10 b01 (by decide) hv0_75 hv0_68
      have ⟨hs2a, bs2a⟩ := adc_step_lt hp02 hp11 b02 b11 (by decide) hv0_78 hv0_76
      have ⟨hs2, bs2⟩ := adc_step_lt hs2a hp20 bs2a b20 (by decide) hv0_84 hv0_79
      have ⟨hs6a, bs6a⟩ := adc_step_lt hp24 hp33 b24 b33 (by decide) hv0_92 hv0_85
      have ⟨hs6, bs6⟩ := adc_step_lt hs6a hp42 bs6a b42 (by decide) hv0_101 hv0_93
      have ⟨hs7, bs7⟩ := adc_step_lt hp43 hp34 b43 b34 (by decide) hv0_113 hv0_106
      -- Col 0
      have hn0_lt : v0_83.toNat < 2 ^ 52 := by rw [hv0_83]; exact mask52_lt _
      have ⟨hm00, bm00⟩ := pair128_mul_const_lt hn0_lt hv0_100 hv0_87 hL0
      have ⟨hc0, _⟩ := adc_step_lt hm00 hp00 bm00 b00 (by decide) hv0_123 hv0_114
      have ⟨he0, hq0_lt⟩ := mont_div52_col hp00 hv0_83 hv0_74 hv0_129 hv0_128 hc0 b00 bm00
      -- Col 1
      have ⟨hm01, bm01⟩ := pair128_mul_const_lt hn0_lt hv0_116 hv0_112 hL1
      have ⟨hc1a, bc1a⟩ := adc_step_lt hs1 hm01 bs1 bm01 (by decide) hv0_141 hv0_131
      have ⟨hc1b, bc1b⟩ := adc_step_lt hc1a (rfl : pair128 v0_129 v0_128 = _) bc1a hq0_lt (by decide) hv0_145 hv0_142
      have hn1_lt : v0_151.toNat < 2 ^ 52 := by rw [hv0_151]; exact mask52_lt _
      have ⟨hm10, bm10⟩ := pair128_mul_const_lt hn1_lt hv0_153 hv0_152 hL0
      have ⟨hc1, _⟩ := adc_step_lt hm10 hc1b bm10 bc1b (by decide) hv0_158 hv0_155
      have ⟨he1, hq1_lt⟩ := mont_div52_col hc1b hv0_151 hv0_144 hv1_4 hv1_2 hc1 bc1b bm10
      -- Col 2
      have ⟨hm02, bm02⟩ := pair128_mul_const_lt hn0_lt hv0_147 hv0_149 hL2
      have ⟨hm11, bm11⟩ := pair128_mul_const_lt hn1_lt hv0_157 hv0_154 hL1
      have ⟨hc2a, bc2a⟩ := adc_step_lt hs2 hm02 bs2 bm02 (by decide) hv1_3 hv1_0
      have ⟨hc2b, bc2b⟩ := adc_step_lt hc2a hm11 bc2a bm11 (by decide) hv1_8 hv1_5
      have ⟨hc2c, bc2c⟩ := adc_step_lt hc2b (rfl : pair128 v1_4 v1_2 = _) bc2b hq1_lt (by decide) hv1_12 hv1_9
      have hn2_lt : v1_17.toNat < 2 ^ 52 := by rw [hv1_17]; exact mask52_lt _
      have ⟨hm20, bm20⟩ := pair128_mul_const_lt hn2_lt hv1_19 hv1_18 hL0
      have ⟨hc2, _⟩ := adc_step_lt hm20 hc2c bm20 bc2c (by decide) hv1_24 hv1_21
      have ⟨he2, hq2_lt⟩ := mont_div52_col hc2c hv1_17 hv1_13 hv1_27 hv1_26 hc2 bc2c bm20
      -- Col 3
      have ⟨hm12, bm12⟩ := pair128_mul_const_lt hn1_lt hv1_15 hv1_20 hL2
      have ⟨hm21, bm21⟩ := pair128_mul_const_lt hn2_lt hv1_30 hv1_25 hL1
      have ⟨hc3a, bc3a⟩ := adc_step_lt hp21 hp12 b21 b12 (by decide) hv1_31 hv1_28
      have ⟨hc3b, bc3b⟩ := adc_step_lt hc3a hp03 bc3a b03 (by decide) hv1_35 hv1_33
      have ⟨hc3c, bc3c⟩ := adc_step_lt hc3b hp30 bc3b b30 (by decide) hv1_39 hv1_36
      have ⟨hc3d, bc3d⟩ := adc_step_lt hc3c hm12 bc3c bm12 (by decide) hv1_42 hv1_40
      have ⟨hc3e, bc3e⟩ := adc_step_lt hc3d hm21 bc3d bm21 (by decide) hv1_46 hv1_43
      have ⟨hc3f, bc3f⟩ := adc_step_lt hc3e (rfl : pair128 v1_27 v1_26 = _) bc3e hq2_lt (by decide) hv1_52 hv1_47
      have hn3_lt : v1_56.toNat < 2 ^ 52 := by rw [hv1_56]; exact mask52_lt _
      have ⟨hm30, bm30⟩ := pair128_mul_const_lt hn3_lt hv1_58 hv1_57 hL0
      have ⟨hc3, _⟩ := adc_step_lt hm30 hc3f bm30 bc3f (by decide) hv1_63 hv1_60
      have ⟨he3, hq3_lt⟩ := mont_div52_col hc3f hv1_56 hv1_51 hv1_75 hv1_68 hc3 bc3f bm30
      -- Col 4
      have ⟨hm04, bm04⟩ := pair128_ubfx20_lsl44_lt hv0_83 hv1_66 hv1_70
      have ⟨hm22, bm22⟩ := pair128_mul_const_lt hn2_lt hv1_53 hv1_54 hL2
      have ⟨hm31, bm31⟩ := pair128_mul_const_lt hn3_lt hv1_74 hv1_62 hL1
      have ⟨hc4a, bc4a⟩ := adc_step_lt hp13 hp22 b13 b22 (by decide) hv1_69 hv1_64
      have ⟨hc4b, bc4b⟩ := adc_step_lt hc4a hm04 bc4a bm04 (by decide) hv1_73 hv1_71
      have ⟨hc4c, bc4c⟩ := adc_step_lt hc4b hp31 bc4b b31 (by decide) hv1_80 hv1_76
      have ⟨hc4d, bc4d⟩ := adc_step_lt hc4c hp04 bc4c b04 (by decide) hv1_83 hv1_81
      have ⟨hc4e, bc4e⟩ := adc_step_lt hc4d hp40 bc4d b40 (by decide) hv1_87 hv1_84
      have ⟨hc4f, bc4f⟩ := adc_step_lt hc4e hm22 bc4e bm22 (by decide) hv1_90 hv1_88
      have ⟨hc4g, bc4g⟩ := adc_step_lt hc4f hm31 bc4f bm31 (by decide) hv1_94 hv1_91
      have ⟨hc4h, bc4h⟩ := adc_step_lt hc4g (rfl : pair128 v1_75 v1_68 = _) bc4g hq3_lt (by decide) hv1_98 hv1_95
      have hn4_lt : v1_102.toNat < 2 ^ 52 := by rw [hv1_102]; exact mask52_lt _
      have ⟨hm40, bm40⟩ := pair128_mul_const_lt hn4_lt hv1_104 hv1_103 hL0
      have ⟨hc4, _⟩ := adc_step_lt hm40 hc4h bm40 bc4h (by decide) hv1_109 hv1_106
      have ⟨he4, hq4_lt⟩ := mont_div52_col hc4h hv1_102 hv1_97 hv1_111 hv1_110 hc4 bc4h bm40
      -- Col 5
      have ⟨hm14, bm14⟩ := pair128_ubfx20_lsl44_lt hv0_151 hv1_123 hv1_124
      have ⟨hm32, bm32⟩ := pair128_mul_const_lt hn3_lt hv1_108 hv1_114 hL2
      have ⟨hm41, bm41⟩ := pair128_mul_const_lt hn4_lt hv1_127 hv1_119 hL1
      have ⟨hc5a, bc5a⟩ := adc_step_lt hp32 hp23 b32 b23 (by decide) hv1_115 hv1_112
      have ⟨hc5b, bc5b⟩ := adc_step_lt hc5a hp14 bc5a b14 (by decide) hv1_118 hv1_116
      have ⟨hc5c, bc5c⟩ := adc_step_lt hc5b hp41 bc5b b41 (by decide) hv1_122 hv1_120
      have ⟨hc5d, bc5d⟩ := adc_step_lt hc5c hm14 bc5c bm14 (by decide) hv1_128 hv1_125
      have ⟨hc5e, bc5e⟩ := adc_step_lt hc5d hm32 bc5d bm32 (by decide) hv1_132 hv1_129
      have ⟨hc5f, bc5f⟩ := adc_step_lt hc5e hm41 bc5e bm41 (by decide) hv1_136 hv1_133
      have ⟨hc5g, bc5g⟩ := adc_step_lt hc5f (rfl : pair128 v1_111 v1_110 = _) bc5f hq4_lt (by decide) hv1_140 hv1_137
      have ⟨he5, hq5_lt⟩ := split52_col hc5g hv1_150 hv1_146 hv1_144 bc5g
      -- Col 6
      have ⟨hm24, bm24⟩ := pair128_ubfx20_lsl44_lt hv1_17 hv1_139 hv1_141
      have ⟨hm42, bm42⟩ := pair128_mul_const_lt hn4_lt hv1_135 hv1_131 hL2
      have ⟨hc6a, bc6a⟩ := adc_step_lt hs6 hm24 bs6 bm24 (by decide) hv1_145 hv1_142
      have ⟨hc6b, bc6b⟩ := adc_step_lt hc6a hm42 bc6a bm42 (by decide) hv1_151 hv1_147
      have ⟨hc6c, bc6c⟩ := adc_step_lt hc6b (rfl : pair128 v1_146 v1_144 = _) bc6b hq5_lt (by decide) hv1_154 hv1_152
      have ⟨he6, hq6_lt⟩ := split52_col hc6c hv2_2 hv2_0 hv1_156 bc6c
      -- Col 7
      have ⟨hm34, bm34⟩ := pair128_ubfx20_lsl44_lt hv1_56 hv1_155 hv2_3
      have ⟨hc7a, bc7a⟩ := adc_step_lt hs7 hm34 bs7 bm34 (by decide) hv2_7 hv2_4
      have ⟨hc7b, bc7b⟩ := adc_step_lt hc7a (rfl : pair128 v2_0 v1_156 = _) bc7a hq6_lt (by decide) hv2_20 hv2_13
      have ⟨he7, hq7_lt⟩ := split52_col hc7b hv2_49 hv2_53 hv2_50 bc7b
      -- Col 8
      have ⟨hm44, bm44⟩ := pair128_ubfx20_lsl44_lt hv1_102 hv2_44 hv2_35
      have ⟨hc8a, bc8a⟩ := adc_step_cross_lt hp44 hm44 b44 bm44 (by decide) hv2_54 hv2_36
      have ⟨hc8b, bc8b⟩ := adc_step_lt hc8a (rfl : pair128 v2_53 v2_50 = _) bc8a hq7_lt (by decide) hv2_61 hv2_55
      have he8 : v2_63.toNat + v2_66.toNat * 2 ^ 52 =
          a.l4.toNat * b.l4.toNat + v1_102.toNat * 0x100000000000 + pair128 v2_53 v2_50 := by
        rw [pair128_split52_last hv2_63 hv2_66 (Nat.lt_of_lt_of_le (hc8b.symm ▸ bc8b) (by decide)), hc8b]
      -- CIOS modular reduction + condSubL
      have ⟨hu4_lt, hU_lt, hU_mod⟩ := cios_montgomery_mod_spec
        hn0_lt hn1_lt hn2_lt hn3_lt hn4_lt hab_lt he0 he1 he2 he3 he4 he5 he6 he7 he8
      have hu0_lt : v1_150.toNat < 2 ^ 52 := by rw [hv1_150]; exact mask52_lt _
      have hu1_lt : v2_2.toNat < 2 ^ 52 := by rw [hv2_2]; exact mask52_lt _
      have hu2_lt : v2_49.toNat < 2 ^ 52 := by rw [hv2_49]; exact mask52_lt _
      have hu3_lt : v2_63.toNat < 2 ^ 52 := by rw [hv2_63]; exact mask52_lt _
      have hd1 : v2_47 = (v2_2 + v2_30.sshiftRight 63) + 0xfff215d086329a7f#64 := by rw [hv2_47, hv2_39, hv2_38]
      have hd2 : v2_65 = (v2_49 + v2_47.sshiftRight 63) + 0xffffffffffeb2107#64 := by
        rw [hv2_65, hv2_60, hv2_52, hv2_51]; exact d2_sub_norm _
      have hd3 : v2_71 = v2_63 + v2_65.sshiftRight 63 := by rw [hv2_71, hv2_70]
      have hd4 : v2_78 = (v2_66 + v2_71.sshiftRight 63) + 0xfffff00000000000#64 := by rw [hv2_78, hv2_75, hv2_74]
      have hmask : v2_85 = 0#64 - (((v2_78 >>> 63).truncate 8).zeroExtend 64) := by
        rw [hv2_85, hv2_84, hbb, hv2_79, uxtb_uxtb_eq]
      have hs0 : v2_89 = v2_46 + (v2_85 &&& 0x2631a5cf5d3ed#64) := by rw [hv2_89, hv2_86]
      have hs1' : v2_98 = (v2_85 &&& 0xdea2f79cd6581#64) + (v2_89 >>> 52) + v2_58 := by
        rw [hv2_98, hv2_94, hv2_87, hv2_93]
      have hs2' : v2_100 = (v2_73 + (v2_85 &&& 0x14def9#64)) + (v2_98 >>> 52) := by
        rw [hv2_100, hv2_90, hv2_88, hv2_99]
      have hs3' : v2_105 = v2_77 + (v2_100 >>> 52) := by rw [hv2_105, hv2_104]
      have hs4' : v2_109 = (v2_78 + (v2_85 &&& 0x100000000000#64)) + (v2_105 >>> 52) := by
        rw [hv2_109, hv2_95, hv2_92, hv2_108]
      let out : Scalar52 := ⟨v2_97, v2_102, v2_107, v2_111, v2_116⟩
      have ⟨hcan, hval_mod, _⟩ := condSubL_spec
        hu0_lt hu1_lt hu2_lt hu3_lt hu4_lt hU_lt
        hv2_30 hd1 hd2 hd3 hd4 hv2_46 hv2_58 hv2_73 hv2_77 hmask hs0 hs1' hs2' hs3' hs4'
        (out := out) (by simp only [out, hv2_97, hv2_102, hv2_107, hv2_111, hv2_116])
      have hout_mod : (scalar52Val out * pow2_260) % edOrderL = (scalar52Val a * scalar52Val b) % edOrderL := by
        rw [hval_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, hU_mod]
      have ⟨hout_eq, _⟩ := montgomery_out_eq_mod hcan hout_mod
      have hout_post : ptsTo outPtr .full (scalar52Bytes out) ⊢
          (sepExists fun out' : Scalar52 =>
            ⌜Scalar52Canonical out' ∧
              scalar52Val out' = (scalar52Val a * scalar52Val b * rInvModL) % edOrderL ∧
              (scalar52Val out' * pow2_260) % edOrderL = (scalar52Val a * scalar52Val b) % edOrderL⌝ ∗
            ptsTo outPtr .full (scalar52Bytes out')) :=
        (sepPure_intro (And.intro hcan (And.intro hout_eq hout_mod)) Entails.rfl).trans
          (sepExists_intro (fun out' : Scalar52 =>
            ⌜Scalar52Canonical out' ∧
              scalar52Val out' = (scalar52Val a * scalar52Val b * rInvModL) % edOrderL ∧
              (scalar52Val out' * pow2_260) % edOrderL = (scalar52Val a * scalar52Val b) % edOrderL⌝ ∗
            ptsTo outPtr .full (scalar52Bytes out')) out)
      refine Entails.trans (Q := ptsTo outPtr .full (scalar52Bytes out) ∗
          (ptsTo aPtr dqA (scalar52Bytes a) ∗ ptsTo bPtr dqB (scalar52Bytes b))) ?_ ?_
      · rw [← scalar52_cells_eq outPtr .full out, ← scalar52_cells_eq aPtr dqA a, ← scalar52_cells_eq bPtr dqB b]
        dsimp only [out, envGet, Val.as64]; rw [hv2_118]; simp only [BitVec.add_assoc]; sep_cancel
      · exact (sepConj_mono hout_post Entails.rfl).trans (by sep_cancel)

end LibsignalBinary.Proofs.Crypto.Curve25519.Scalar52Mont
