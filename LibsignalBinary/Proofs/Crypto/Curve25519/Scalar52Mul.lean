/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Crypto.Curve25519.Scalar52Base
public import LibsignalBinary.Proofs.Crypto.Curve25519.Scalar52MulBase -- proof-setup: allow-public-import
import GeneratedLean.VDec.Scalar52MulDecomp
import ProofLib.IPM
import ProofLib.VDec.V2
import LibsignalBinary.Proofs.Crypto.Curve25519.CurveV2Defs
import LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base
import LibsignalBinary.Proofs.Crypto.Curve25519.SubtleCtEq

/-!
# Verification of `Scalar52::mul` (`Scalar52Mul`)

Proves `0-sorry` `AbiCallOk` contracts `scalar52_mul_atom_ok` and `scalar52_mul_sym_ok` for the
662-instruction Curve25519 `Scalar52::mul` (`montgomery_mul(montgomery_mul(a, b), RR)`) via
ProofLib V2 (`GeneratedLean.VDec.Scalar52MulDecomp`), reusing the CIOS Montgomery arithmetic
and conditional-subtraction theorems in `Scalar52Base`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Curve25519.Scalar52Mul

open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp Dfrac AbiCallOk Entails emp ptsTo ptsToUninit
)
open AtomSep.ObjLink (LinkPlacement)
open AtomSep.ABI.V2 (
  CallSig CallSpec FnSpecAt AtomVeneersLoaded
  abiCallOk_of_fnSpecAt_conseq
)
open VerifiedLibraries.Common (edOrderL)
open LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base (subtleBlackBoxU8Sym)
open LibsignalBinary.Proofs.Crypto.Curve25519.SubtleCtEq (subtle_black_box_u8_atom_ok)
open LibsignalBinary.Proofs.Crypto.Curve25519.Scalar52Base (
  Scalar52 Scalar52Limbs52 Scalar52Canonical scalar52Val scalar52Bytes scalar52RR
  scalar52RR_canonical pow2_260 rInvModL rInvModL_spec pow2_520_mod_L
  mul_lt_pow2_260_edOrderL_of_canonical_right
  pair128 mask52_lt scalar52Bytes_eq_pair64
  pair128_mul_lt pair128_mul_comm_lt pair128_mul_const_lt pair128_ubfx20_lsl44_lt
  adc_step_lt adc_step_cross_lt cinc_step_lt mont_div52_col mont_div52_col_lo
  split52_col split52_col_lo pair128_split52_last
  cios_montgomery_mod_spec condSubL_spec montgomery_out_eq_mod uxtb_uxtb_eq
)
open LibsignalBinary.Proofs.Crypto.Curve25519.Scalar52MulBase (
  scalar52MulSym scalar52MulAtom Scalar52MulPlacement Scalar52MulLoadedCtx scalar52MulSpec
)
open LibsignalBinary.Proofs.Crypto.Curve25519.CurveV2Defs (
  fe51Uninit40_pair64 atomVeneersLoaded_of_offsets c3_readArgs
  subtleBlackBoxU8CallSpec subtleBlackBoxU8_fnSpecAt wpOps_call_bb
)

/-! ## 1. Montgomery Double-Round Cancellation -/

private theorem mul_RR_cancel_spec {a b m out : Scalar52}
    (hcan : Scalar52Canonical out)
    (hm_mod : (scalar52Val m * pow2_260) % edOrderL = (scalar52Val a * scalar52Val b) % edOrderL)
    (hmod2 : (scalar52Val out * pow2_260) % edOrderL =
      (scalar52Val m * scalar52Val scalar52RR) % edOrderL) :
    scalar52Val out = (scalar52Val a * scalar52Val b) % edOrderL := by
  have hout_R : (scalar52Val out * pow2_260) % edOrderL =
      ((scalar52Val a * scalar52Val b) * pow2_260) % edOrderL := by
    rw [hmod2, ← pow2_520_mod_L, Nat.mul_mod_mod, ← Nat.mul_assoc,
        ← Nat.mod_mul_mod (scalar52Val m * pow2_260), hm_mod, Nat.mod_mul_mod]
  obtain ⟨hrinv, _⟩ := montgomery_out_eq_mod hcan hout_R
  rw [hrinv, Nat.mul_assoc, ← Nat.mul_mod_mod (scalar52Val a * scalar52Val b),
      rInvModL_spec, Nat.mul_one]

/-! ## 2. V2 `CallSpec`, Shape/Call Certificates, & Block-Split Proof -/

private def scalar52MulCallSpec (outPtr aPtr bPtr : BitVec 64)
    (dqA dqB : Dfrac) (a b : Scalar52) : CallSpec :=
  CallSpec.fn3_void (stackNeed := 288)
    (pre := fun x0 x1 x2 =>
      ⌜x0 = outPtr ∧ x1 = aPtr ∧ x2 = bPtr ∧
        Scalar52Limbs52 a ∧ Scalar52Limbs52 b ∧
        scalar52Val a * scalar52Val b < pow2_260 * edOrderL⌝ ∗
      ptsToUninit outPtr 40 ∗
      ptsTo aPtr dqA (scalar52Bytes a) ∗
      ptsTo bPtr dqB (scalar52Bytes b))
    (post := fun _ _ _ =>
      (AtomSep.sepExists fun out : Scalar52 =>
        ⌜Scalar52Canonical out ∧
          scalar52Val out = (scalar52Val a * scalar52Val b) % edOrderL⌝ ∗
        ptsTo outPtr .full (scalar52Bytes out)) ∗
      ptsTo aPtr dqA (scalar52Bytes a) ∗
      ptsTo bPtr dqB (scalar52Bytes b))

private theorem scalar52Mul_chkShape :
    VDec.V2.checkFnCallSpecShape
      GeneratedLean.VDec.Scalar52MulDecomp.scalar52MulMachCFG
      GeneratedLean.VDec.Scalar52MulDecomp.scalar52MulHints
      GeneratedLean.VDec.Scalar52MulDecomp.scalar52MulIR
      (CallSig.c 3 0 288 .sysv).argLocs
      (CallSig.c 3 0 288 .sysv).retLocs = true := by
  decide

private theorem scalar52Mul_chkCall_bb (pl : LinkPlacement) :
    (VDec.V2.CallCfg.ofFn pl
      GeneratedLean.VDec.Scalar52MulDecomp.scalar52MulMachCFG
      GeneratedLean.VDec.Scalar52MulDecomp.scalar52MulHints 16 .sysv).checkCall
      (some 0) 1 1 subtleBlackBoxU8CallSpec.sig false
      ((VDec.V2.CallCfg.ofFn pl
        GeneratedLean.VDec.Scalar52MulDecomp.scalar52MulMachCFG
        GeneratedLean.VDec.Scalar52MulDecomp.scalar52MulHints 16 .sysv).symSimdSig 0).1 0 = true := by
  dsimp only [VDec.V2.CallCfg.ofFn, VDec.V2.CallCfg.checkCall, VDec.V2.symSigOfSigs,
    subtleBlackBoxU8CallSpec, CallSpec.fn1]
  rfl

/-- Blocks 4..5 (`219` IR ops): finish Round 2 CIOS (`cols 3..8`), `condSubL`, `black_box #2`,
    `mul_RR_cancel_spec`, and store canonical `out` at `a0`. -/
private theorem scalar52_mul_from4 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {allocaBase : VDec.IR.AllocaId → BitVec 64} (R : SepProp)
    {post tailPost : List VDec.IR.Val → SepProp}
    (a b m : Scalar52) (a0 : BitVec 64)
    (n0 n1 n2 w0 w1 w2 : BitVec 64) {q0 q1 : Nat}
    (c3a_lo c3a_hi hm21_lo hm21_hi q2_lo q2_hi
     s4a_lo s4a_hi p22_lo p22_hi p31_lo p31_hi
     s5_lo s5_hi s6_lo s6_hi s7_lo s7_hi : BitVec 64)
    (hm_can : Scalar52Canonical m)
    (hm_mod : (scalar52Val m * pow2_260) % edOrderL = (scalar52Val a * scalar52Val b) % edOrderL)
    (hn0 : n0 = w0 &&& 0x000f_ffff_ffff_ffff#64)
    (hn1 : n1 = w1 &&& 0x000f_ffff_ffff_ffff#64)
    (hn2 : n2 = w2 &&& 0x000f_ffff_ffff_ffff#64)
    (he0 : q0 * 2 ^ 52 = m.l0.toNat * scalar52RR.l0.toNat + n0.toNat * 0x2631a5cf5d3ed)
    (he1 : q1 * 2 ^ 52 = m.l1.toNat * scalar52RR.l0.toNat + m.l0.toNat * scalar52RR.l1.toNat +
      n0.toNat * 0xdea2f79cd6581 + q0 + n1.toNat * 0x2631a5cf5d3ed)
    (he2 : pair128 q2_hi q2_lo * 2 ^ 52 =
      m.l0.toNat * scalar52RR.l2.toNat + m.l1.toNat * scalar52RR.l1.toNat +
        m.l2.toNat * scalar52RR.l0.toNat + n0.toNat * 0x14def9 +
        n1.toNat * 0xdea2f79cd6581 + q1 + n2.toNat * 0x2631a5cf5d3ed)
    (hq2_lt : pair128 q2_hi q2_lo < 2 ^ 56)
    (hc3a : pair128 c3a_hi c3a_lo =
      m.l1.toNat * scalar52RR.l2.toNat + m.l0.toNat * scalar52RR.l3.toNat +
        m.l2.toNat * scalar52RR.l1.toNat + m.l3.toNat * scalar52RR.l0.toNat +
        n1.toNat * 0x14def9)
    (bc3a : m.l1.toNat * scalar52RR.l2.toNat + m.l0.toNat * scalar52RR.l3.toNat +
      m.l2.toNat * scalar52RR.l1.toNat + m.l3.toNat * scalar52RR.l0.toNat +
      n1.toNat * 0x14def9 < 5 * 2 ^ 104)
    (hm21 : pair128 hm21_hi hm21_lo = n2.toNat * 0xdea2f79cd6581)
    (bm21 : n2.toNat * 0xdea2f79cd6581 < 2 ^ 104)
    (hs4a : pair128 s4a_hi s4a_lo = m.l1.toNat * scalar52RR.l3.toNat + m.l0.toNat * scalar52RR.l4.toNat)
    (bs4a : m.l1.toNat * scalar52RR.l3.toNat + m.l0.toNat * scalar52RR.l4.toNat < 2 * 2 ^ 104)
    (hp22 : pair128 p22_hi p22_lo = m.l2.toNat * scalar52RR.l2.toNat)
    (b22 : m.l2.toNat * scalar52RR.l2.toNat < 2 ^ 104)
    (hp31 : pair128 p31_hi p31_lo = m.l3.toNat * scalar52RR.l1.toNat)
    (b31 : m.l3.toNat * scalar52RR.l1.toNat < 2 ^ 104)
    (hs5 : pair128 s5_hi s5_lo =
      m.l2.toNat * scalar52RR.l3.toNat + m.l1.toNat * scalar52RR.l4.toNat +
        m.l3.toNat * scalar52RR.l2.toNat + m.l4.toNat * scalar52RR.l1.toNat)
    (bs5 : m.l2.toNat * scalar52RR.l3.toNat + m.l1.toNat * scalar52RR.l4.toNat +
      m.l3.toNat * scalar52RR.l2.toNat + m.l4.toNat * scalar52RR.l1.toNat < 4 * 2 ^ 104)
    (hs6 : pair128 s6_hi s6_lo =
      m.l3.toNat * scalar52RR.l3.toNat + m.l2.toNat * scalar52RR.l4.toNat +
        m.l4.toNat * scalar52RR.l2.toNat)
    (bs6 : m.l3.toNat * scalar52RR.l3.toNat + m.l2.toNat * scalar52RR.l4.toNat +
      m.l4.toNat * scalar52RR.l2.toNat < 3 * 2 ^ 104)
    (hs7 : pair128 s7_hi s7_lo = m.l4.toNat * scalar52RR.l3.toNat + m.l3.toNat * scalar52RR.l4.toNat)
    (bs7 : m.l4.toNat * scalar52RR.l3.toNat + m.l3.toNat * scalar52RR.l4.toNat < 2 * 2 ^ 104)
    (hpost : ∀ out : Scalar52, Scalar52Canonical out →
      scalar52Val out = (scalar52Val a * scalar52Val b) % edOrderL →
      (ptsTo a0 .full (scalar52Bytes out) ∗ R) ⊢ post []) :
    (FnSpecAt onExit
        (pl.symAddr "_RINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalek")
        subtleBlackBoxU8CallSpec ∗
     ptsToUninit a0 16 ∗ ptsToUninit (a0 + 16#64) 16 ∗ ptsToUninit (a0 + 32#64) 8 ∗ R) ⊢
      VDec.V2.wpBlock onExit
        (VDec.V2.CallCfg.ofFn pl
          GeneratedLean.VDec.Scalar52MulDecomp.scalar52MulMachCFG
          GeneratedLean.VDec.Scalar52MulDecomp.scalar52MulHints 16 .sysv)
        GeneratedLean.VDec.Scalar52MulDecomp.scalar52MulIR allocaBase post
        4 [.i64 c3a_lo, .i64 hm21_lo, .i64 m.l4, .i64 0x9d265e952d13b#64,
           .i64 c3a_hi, .i64 hm21_hi, .i64 q2_lo, .i64 0x51da312547e1b#64,
           .i64 q2_hi, .i64 s4a_lo, .i64 n2, .i64 0x14def9#64,
           .i64 0x2631a5cf5d3ed#64, .i64 w0, .i64 s4a_hi, .i64 0xdea2f79cd6581#64,
           .i64 p22_lo, .i64 p22_hi, .i64 p31_lo, .i64 p31_hi,
           .i64 0x51da312547e1b#64, .i64 w1, .i64 s5_lo, .i64 s5_hi,
           .i64 w2, .i64 s6_lo, .i64 s6_hi, .i64 s7_lo,
           .i64 s7_hi, .i64 0x0#64, .i64 a0, .i64 0x2631a5cf5d3ed#64]
        tailPost := by
  have hchkBB := scalar52Mul_chkCall_bb pl
  have haddrBB : (VDec.V2.CallCfg.ofFn pl
      GeneratedLean.VDec.Scalar52MulDecomp.scalar52MulMachCFG
      GeneratedLean.VDec.Scalar52MulDecomp.scalar52MulHints 16 .sysv).symAddr 0 =
      pl.symAddr "_RINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalek" := rfl
  iStart as [#hbbCall [ho0 [ho16 [ho32 hR]]]]
  v2_enter_blk GeneratedLean.VDec.Scalar52MulDecomp.scalar52Mul_ir_4
  v2_bind_pure 4 0
  iApply (wpOps_call_bb haddrBB hchkBB); iSplitL []; · iExact hbbCall
  dsimp only [VDec.IR.envGet, VDec.V2.abiValOfVal, AtomSep.ABI.V2.AbiVal.as64]
  v2_bind_pure 4 182
  v2_jump_fast
  v2_enter_blk GeneratedLean.VDec.Scalar52MulDecomp.scalar52Mul_ir_5
  v2_bind_pure 5 0; wp_step; v2_bind_pure 5 5; wp_step; v2_bind_pure 5 15; wp_step
  wp_ret
  have hL0 : (0x2631a5cf5d3ed#64 : BitVec 64).toNat = 0x2631a5cf5d3ed := by decide
  have hL1 : (0xdea2f79cd6581#64 : BitVec 64).toNat = 0xdea2f79cd6581 := by decide
  have hL2 : (0x14def9#64 : BitVec 64).toNat = 0x14def9 := by decide
  have hRR0 : (0x9d265e952d13b#64 : BitVec 64).toNat = scalar52RR.l0.toNat := by decide
  have hRR4 : (0x9411b7c309a#64 : BitVec 64).toNat = scalar52RR.l4.toNat := by decide
  have hm_limbs : Scalar52Limbs52 m :=
    ⟨hm_can.1.1, hm_can.1.2.1, hm_can.1.2.2.1, hm_can.1.2.2.2.1,
     Nat.lt_trans hm_can.1.2.2.2.2 (by decide)⟩
  have hm_lt : scalar52Val m * scalar52Val scalar52RR < pow2_260 * edOrderL :=
    mul_lt_pow2_260_edOrderL_of_canonical_right hm_limbs scalar52RR_canonical
  have hm4 : m.l4.toNat < 2 ^ 52 := hm_limbs.2.2.2.2
  have hn0_lt : n0.toNat < 2 ^ 52 := by rw [hn0]; exact mask52_lt _
  have hn1_lt : n1.toNat < 2 ^ 52 := by rw [hn1]; exact mask52_lt _
  have hn2_lt : n2.toNat < 2 ^ 52 := by rw [hn2]; exact mask52_lt _
  have ⟨hp40, b40⟩ := pair128_mul_const_lt hm4 hv4_2 hv4_8 hRR0 (by decide)
  have ⟨hp44, b44⟩ := pair128_mul_const_lt hm4 hv4_121 hv4_109 hRR4 (by decide)
  -- Col 3 finish
  have ⟨hc3b, bc3b⟩ := adc_step_lt hc3a hm21 bc3a bm21 (by decide) hv4_3 hv4_0
  have ⟨hc3c, bc3c⟩ := adc_step_lt hc3b (rfl : pair128 q2_hi q2_lo = _) bc3b hq2_lt (by decide) hv4_7 hv4_4
  have hn3_lt : v4_11.toNat < 2 ^ 52 := by rw [hv4_11]; exact mask52_lt _
  have ⟨hm30, bm30⟩ := pair128_mul_const_lt hn3_lt hv4_13 hv4_12 hL0
  have ⟨hc3, _⟩ := adc_step_lt hm30 hc3c bm30 bc3c (by decide) hv4_17 hv4_15
  have ⟨he3', hq3_lt⟩ := mont_div52_col hc3c hv4_11 hv4_6 hv4_34 hv4_23 hc3 bc3c bm30
  have he3 : pair128 v4_34 v4_23 * 2 ^ 52 =
      m.l2.toNat * scalar52RR.l1.toNat + m.l1.toNat * scalar52RR.l2.toNat +
        m.l0.toNat * scalar52RR.l3.toNat + m.l3.toNat * scalar52RR.l0.toNat +
        n1.toNat * 0x14def9 + n2.toNat * 0xdea2f79cd6581 +
        pair128 q2_hi q2_lo + v4_11.toNat * 0x2631a5cf5d3ed :=
    he3'.trans (by simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm])
  -- Col 4
  have ⟨hm04, bm04⟩ := pair128_ubfx20_lsl44_lt hn0 hv4_18 hv4_19
  have ⟨hm22, bm22⟩ := pair128_mul_const_lt hn2_lt hv4_9 hv4_14 hL2
  have ⟨hm31, bm31⟩ := pair128_mul_const_lt hn3_lt hv4_27 hv4_22 hL1
  have ⟨hc4a, bc4a⟩ := adc_step_lt hs4a hm04 bs4a bm04 (by decide) hv4_24 hv4_20
  have ⟨hc4b, bc4b⟩ := adc_step_lt hc4a hp22 bc4a b22 (by decide) hv4_28 hv4_25
  have ⟨hc4c, bc4c⟩ := adc_step_lt hc4b hp31 bc4b b31 (by decide) hv4_31 hv4_29
  have ⟨hc4d, bc4d⟩ := adc_step_lt hc4c hp40 bc4c b40 (by decide) hv4_35 hv4_32
  have ⟨hc4e, bc4e⟩ := adc_step_lt hc4d hm22 bc4d bm22 (by decide) hv4_39 hv4_36
  have ⟨hc4f, bc4f⟩ := adc_step_lt hc4e hm31 bc4e bm31 (by decide) hv4_42 hv4_40
  have ⟨hc4g, bc4g⟩ := adc_step_lt hc4f (rfl : pair128 v4_34 v4_23 = _) bc4f hq3_lt (by decide) hv4_46 hv4_43
  have hn4_lt : v4_49.toNat < 2 ^ 52 := by rw [hv4_49]; exact mask52_lt _
  have ⟨hm40, bm40⟩ := pair128_mul_const_lt hn4_lt hv4_51 hv4_50 hL0
  have ⟨hc4, _⟩ := adc_step_lt hm40 hc4g bm40 bc4g (by decide) hv4_56 hv4_53
  have ⟨he4', hq4_lt⟩ := mont_div52_col hc4g hv4_49 hv4_47 hv4_62 hv4_61 hc4 bc4g bm40
  have he4 : pair128 v4_62 v4_61 * 2 ^ 52 =
      m.l1.toNat * scalar52RR.l3.toNat + m.l2.toNat * scalar52RR.l2.toNat +
        n0.toNat * 0x100000000000 + m.l3.toNat * scalar52RR.l1.toNat +
        m.l0.toNat * scalar52RR.l4.toNat + m.l4.toNat * scalar52RR.l0.toNat +
        n2.toNat * 0x14def9 + v4_11.toNat * 0xdea2f79cd6581 +
        pair128 v4_34 v4_23 + v4_49.toNat * 0x2631a5cf5d3ed :=
    he4'.trans (by simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm])
  -- Col 5
  have ⟨hm14, bm14⟩ := pair128_ubfx20_lsl44_lt hn1 hv4_57 hv4_58
  have ⟨hm32, bm32⟩ := pair128_mul_const_lt hn3_lt hv4_45 hv4_38 hL2
  have ⟨hm41, bm41⟩ := pair128_mul_const_lt hn4_lt hv4_52 hv4_55 hL1
  have ⟨hc5a, bc5a⟩ := adc_step_lt hs5 hm14 bs5 bm14 (by decide) hv4_63 hv4_59
  have ⟨hc5b, bc5b⟩ := adc_step_lt hc5a hm32 bc5a bm32 (by decide) hv4_67 hv4_64
  have ⟨hc5c, bc5c⟩ := adc_step_lt hc5b hm41 bc5b bm41 (by decide) hv4_71 hv4_68
  have ⟨hc5d, bc5d⟩ := adc_step_lt hc5c (rfl : pair128 v4_62 v4_61 = _) bc5c hq4_lt (by decide) hv4_75 hv4_72
  have ⟨he5', hq5_lt⟩ := split52_col hc5d hv4_83 hv4_80 hv4_79 bc5d
  have he5 : v4_83.toNat + pair128 v4_80 v4_79 * 2 ^ 52 =
      m.l3.toNat * scalar52RR.l2.toNat + m.l2.toNat * scalar52RR.l3.toNat +
        m.l1.toNat * scalar52RR.l4.toNat + m.l4.toNat * scalar52RR.l1.toNat +
        n1.toNat * 0x100000000000 + v4_11.toNat * 0x14def9 +
        v4_49.toNat * 0xdea2f79cd6581 + pair128 v4_62 v4_61 :=
    he5'.trans (by simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm])
  -- Col 6
  have ⟨hm24, bm24⟩ := pair128_ubfx20_lsl44_lt hn2 hv4_74 hv4_76
  have ⟨hm42, bm42⟩ := pair128_mul_const_lt hn4_lt hv4_70 hv4_66 hL2
  have ⟨hc6a, bc6a⟩ := adc_step_lt hs6 hm24 bs6 bm24 (by decide) hv4_81 hv4_77
  have ⟨hc6b, bc6b⟩ := adc_step_lt hc6a hm42 bc6a bm42 (by decide) hv4_86 hv4_84
  have ⟨hc6c, bc6c⟩ := adc_step_lt hc6b (rfl : pair128 v4_80 v4_79 = _) bc6b hq5_lt (by decide) hv4_89 hv4_87
  have ⟨he6', hq6_lt⟩ := split52_col hc6c hv4_115 hv4_105 hv4_95 bc6c
  have he6 : v4_115.toNat + pair128 v4_105 v4_95 * 2 ^ 52 =
      m.l2.toNat * scalar52RR.l4.toNat + m.l3.toNat * scalar52RR.l3.toNat +
        m.l4.toNat * scalar52RR.l2.toNat + n2.toNat * 0x100000000000 +
        v4_49.toNat * 0x14def9 + pair128 v4_80 v4_79 :=
    he6'.trans (by simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm])
  -- Col 7
  have ⟨hm34, bm34⟩ := pair128_ubfx20_lsl44_lt hv4_11 hv4_90 hv4_92
  have ⟨hc7a, bc7a⟩ := adc_step_lt hs7 hm34 bs7 bm34 (by decide) hv4_100 hv4_93
  have ⟨hc7b, bc7b⟩ := adc_step_lt hc7a (rfl : pair128 v4_105 v4_95 = _) bc7a hq6_lt (by decide) hv4_116 hv4_106
  have ⟨he7, hq7_lt⟩ := split52_col_lo hc7b hv4_135 hv4_140 bc7b
  -- Col 8
  have ⟨hm44, bm44⟩ := pair128_ubfx20_lsl44_lt hv4_49 hv4_141 hv4_146
  have ⟨hc8a, bc8a⟩ := adc_step_cross_lt hp44 hm44 b44 bm44 (by decide) hv4_152 hv4_147
  have ⟨hc8b, bc8b⟩ := cinc_step_lt hc8a rfl bc8a hq7_lt (by decide) hv4_162 hv4_156
  have he8 : v4_164.toNat + v4_168.toNat * 2 ^ 52 =
      m.l4.toNat * scalar52RR.l4.toNat + v4_49.toNat * 0x100000000000 + v4_140.toNat := by
    rw [pair128_split52_last hv4_164 hv4_168 (Nat.lt_of_lt_of_le (hc8b.symm ▸ bc8b) (by decide)), hc8b]
  have ⟨hu4_lt, hU_lt, hU_mod⟩ := cios_montgomery_mod_spec (a := m) (b := scalar52RR)
    hn0_lt hn1_lt hn2_lt hn3_lt hn4_lt hm_lt he0 he1 he2 he3 he4 he5 he6 he7 he8
  have hu0_lt : v4_83.toNat < 2 ^ 52 := by rw [hv4_83]; exact mask52_lt _
  have hu1_lt : v4_115.toNat < 2 ^ 52 := by rw [hv4_115]; exact mask52_lt _
  have hu2_lt : v4_135.toNat < 2 ^ 52 := by rw [hv4_135]; exact mask52_lt _
  have hu3_lt : v4_164.toNat < 2 ^ 52 := by rw [hv4_164]; exact mask52_lt _
  have hd1 : v4_151 = (v4_115 + v4_126.sshiftRight 63) + 0xfff215d086329a7f#64 := by rw [hv4_151, hv4_133, hv4_132]
  have hd2 : v4_167 = (v4_135 + v4_151.sshiftRight 63) + 0xffffffffffeb2107#64 := by rw [hv4_167, hv4_155, hv4_154]
  have hd3 : v4_170 = v4_164 + v4_167.sshiftRight 63 := by rw [hv4_170, hv4_169]
  have hd4 : v4_180 = (v4_168 + v4_170.sshiftRight 63) + 0xfffff00000000000#64 := by rw [hv4_180, hv4_177, hv4_176]
  have hmask : v4_183 = 0#64 - (((v4_180 >>> 63).truncate 8).zeroExtend 64) := by
    rw [hv4_183, hv4_182, uxtb_uxtb_eq, hv4_181]
  have hs0 : v4_187 = v4_150 + (v4_183 &&& 0x2631a5cf5d3ed#64) := by rw [hv4_187, hv4_184]
  have hs1' : v5_0 = (v4_183 &&& 0xdea2f79cd6581#64) + (v4_187 >>> 52) + v4_166 := by
    rw [hv5_0, hv4_192, hv4_185, hv4_191]
  have hs2' : v5_2 = (v4_175 + (v4_183 &&& 0x14def9#64)) + (v5_0 >>> 52) := by
    rw [hv5_2, hv4_188, hv4_186, hv5_1]
  have hs3' : v5_6 = v4_179 + (v5_2 >>> 52) := by rw [hv5_6, hv5_5]
  have hs4' : v5_10 = (v4_180 + (v4_183 &&& 0x100000000000#64)) + (v5_6 >>> 52) := by
    rw [hv5_10, hv4_193, hv4_190, hv5_9]
  let out : Scalar52 := ⟨v4_195, v5_4, v5_8, v5_12, v5_16⟩
  have ⟨hcan, hval_mod, _⟩ := condSubL_spec
    hu0_lt hu1_lt hu2_lt hu3_lt hu4_lt hU_lt
    hv4_126 hd1 hd2 hd3 hd4 hv4_150 hv4_166 hv4_175 hv4_179 hmask hs0 hs1' hs2' hs3' hs4'
    (out := out) (by simp only [out, hv4_195, hv5_4, hv5_8, hv5_12, hv5_16])
  have hmod2 : (scalar52Val out * pow2_260) % edOrderL =
      (scalar52Val m * scalar52Val scalar52RR) % edOrderL := by
    rw [hval_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, hU_mod]
  iApply (hpost out hcan (mul_RR_cancel_spec hcan hm_mod hmod2))
  rw [scalar52Bytes_eq_pair64 a0 .full out,
      show (a0 + 16#64) + 8#64 = a0 + BitVec.ofNat 64 (16 + 8) by rw [BitVec.add_assoc]; rfl]
  dsimp only [out]; iFrame

/-- Blocks 2..3 (`398` IR ops): finish Round 1 CIOS (`cols 7..8`), `condSubL` + `black_box #1`,
    start Round 2 CIOS (`cols 0..3`), and hand off to `scalar52_mul_from4`. -/
private theorem scalar52_mul_from2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {allocaBase : VDec.IR.AllocaId → BitVec 64} (R : SepProp)
    {post tailPost : List VDec.IR.Val → SepProp}
    (a b : Scalar52) (a0 : BitVec 64)
    {n0 n1 n2 n3 q0 q1 q2 q3 q4 q5 : Nat}
    (c7a_lo c7a_hi q6_lo q6_hi u0 u1 p44_lo w4 n4 : BitVec 64)
    (ha4 : a.l4.toNat < 2 ^ 52) (hb4 : b.l4.toNat < 2 ^ 52)
    (hab_lt : scalar52Val a * scalar52Val b < pow2_260 * edOrderL)
    (hn0 : n0 < 2 ^ 52) (hn1 : n1 < 2 ^ 52) (hn2 : n2 < 2 ^ 52) (hn3 : n3 < 2 ^ 52)
    (hn4_def : n4 = w4 &&& 0x000f_ffff_ffff_ffff#64)
    (hu0_lt : u0.toNat < 2 ^ 52) (hu1_lt : u1.toNat < 2 ^ 52)
    (he0 : q0 * 2 ^ 52 = a.l0.toNat * b.l0.toNat + n0 * 0x2631a5cf5d3ed)
    (he1 : q1 * 2 ^ 52 = a.l1.toNat * b.l0.toNat + a.l0.toNat * b.l1.toNat + n0 * 0xdea2f79cd6581 + q0 + n1 * 0x2631a5cf5d3ed)
    (he2 : q2 * 2 ^ 52 = a.l0.toNat * b.l2.toNat + a.l1.toNat * b.l1.toNat + a.l2.toNat * b.l0.toNat + n0 * 0x14def9 + n1 * 0xdea2f79cd6581 + q1 + n2 * 0x2631a5cf5d3ed)
    (he3 : q3 * 2 ^ 52 = a.l2.toNat * b.l1.toNat + a.l1.toNat * b.l2.toNat + a.l0.toNat * b.l3.toNat + a.l3.toNat * b.l0.toNat + n1 * 0x14def9 + n2 * 0xdea2f79cd6581 + q2 + n3 * 0x2631a5cf5d3ed)
    (he4 : q4 * 2 ^ 52 = a.l1.toNat * b.l3.toNat + a.l2.toNat * b.l2.toNat + n0 * 0x100000000000 + a.l3.toNat * b.l1.toNat + a.l0.toNat * b.l4.toNat + a.l4.toNat * b.l0.toNat + n2 * 0x14def9 + n3 * 0xdea2f79cd6581 + q3 + n4.toNat * 0x2631a5cf5d3ed)
    (he5 : u0.toNat + q5 * 2 ^ 52 = a.l3.toNat * b.l2.toNat + a.l2.toNat * b.l3.toNat + a.l1.toNat * b.l4.toNat + a.l4.toNat * b.l1.toNat + n1 * 0x100000000000 + n3 * 0x14def9 + n4.toNat * 0xdea2f79cd6581 + q4)
    (he6 : u1.toNat + pair128 q6_hi q6_lo * 2 ^ 52 = a.l2.toNat * b.l4.toNat + a.l3.toNat * b.l3.toNat + a.l4.toNat * b.l2.toNat + n2 * 0x100000000000 + n4.toNat * 0x14def9 + q5)
    (hq6_lt : pair128 q6_hi q6_lo < 2 ^ 56)
    (hc7a : pair128 c7a_hi c7a_lo = a.l4.toNat * b.l3.toNat + a.l3.toNat * b.l4.toNat + n3 * 0x100000000000)
    (bc7a : a.l4.toNat * b.l3.toNat + a.l3.toNat * b.l4.toNat + n3 * 0x100000000000 < 3 * 2 ^ 104)
    (hp44_lo : p44_lo = a.l4 * b.l4)
    (hpost : ∀ out : Scalar52, Scalar52Canonical out →
      scalar52Val out = (scalar52Val a * scalar52Val b) % edOrderL →
      (ptsTo a0 .full (scalar52Bytes out) ∗ R) ⊢ post []) :
    (FnSpecAt onExit
        (pl.symAddr "_RINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalek")
        subtleBlackBoxU8CallSpec ∗
     ptsToUninit a0 16 ∗ ptsToUninit (a0 + 16#64) 16 ∗ ptsToUninit (a0 + 32#64) 8 ∗ R) ⊢
      VDec.V2.wpBlock onExit
        (VDec.V2.CallCfg.ofFn pl
          GeneratedLean.VDec.Scalar52MulDecomp.scalar52MulMachCFG
          GeneratedLean.VDec.Scalar52MulDecomp.scalar52MulHints 16 .sysv)
        GeneratedLean.VDec.Scalar52MulDecomp.scalar52MulIR allocaBase post
        2 [.i64 c7a_lo, .i64 q6_lo, .i64 0x86329a7f#64, .i64 c7a_hi, .i64 q6_hi, .i64 u0,
           .i64 a.l4, .i64 b.l4, .i64 p44_lo, .i64 w4, .i64 u1,
           .i64 0x2631a5cf5d3ed#64, .i64 0xdea2f79cd6581#64, .i64 0x14def9#64, .i64 a0]
        tailPost := by
  have hchkBB := scalar52Mul_chkCall_bb pl
  have haddrBB : (VDec.V2.CallCfg.ofFn pl
      GeneratedLean.VDec.Scalar52MulDecomp.scalar52MulMachCFG
      GeneratedLean.VDec.Scalar52MulDecomp.scalar52MulHints 16 .sysv).symAddr 0 =
      pl.symAddr "_RINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalek" := rfl
  iStart as [#hbbCall [ho0 [ho16 [ho32 hR]]]]
  v2_enter_blk GeneratedLean.VDec.Scalar52MulDecomp.scalar52Mul_ir_2
  v2_bind_pure 2 0
  iApply (wpOps_call_bb haddrBB hchkBB); iSplitL []; · iExact hbbCall
  dsimp only [VDec.IR.envGet, VDec.V2.abiValOfVal, AtomSep.ABI.V2.AbiVal.as64]
  v2_bind_pure 2 69
  v2_jump_fast
  v2_enter_blk GeneratedLean.VDec.Scalar52MulDecomp.scalar52Mul_ir_3
  v2_bind_pure 3 0
  v2_jump_fast
  -- Finish Round 1 CIOS (cols 7..8 + condSubL → m)
  have hn4_lt : n4.toNat < 2 ^ 52 := by rw [hn4_def]; exact mask52_lt _
  have ⟨hp44, b44⟩ := pair128_mul_lt ha4 hb4 hv2_29 hp44_lo
  have ⟨hc7b, bc7b⟩ := adc_step_lt hc7a (rfl : pair128 q6_hi q6_lo = _) bc7a hq6_lt (by decide) hv2_11 hv2_0
  have ⟨he7, hq7_lt⟩ := split52_col hc7b hv2_21 hv2_27 hv2_22 bc7b
  have ⟨hm44, bm44⟩ := pair128_ubfx20_lsl44_lt hn4_def hv2_35 hv2_30
  have ⟨hc8a, bc8a⟩ := adc_step_cross_lt hp44 hm44 b44 bm44 (by decide) hv2_43 hv2_31
  have ⟨hc8b, bc8b⟩ := adc_step_lt hc8a (rfl : pair128 v2_27 v2_22 = _) bc8a hq7_lt (by decide) hv2_51 hv2_45
  have he8 : v2_53.toNat + v2_55.toNat * 2 ^ 52 =
      a.l4.toNat * b.l4.toNat + n4.toNat * 0x100000000000 + pair128 v2_27 v2_22 := by
    rw [pair128_split52_last hv2_53 hv2_55 (Nat.lt_of_lt_of_le (hc8b.symm ▸ bc8b) (by decide)), hc8b]
  have ⟨hu4_lt, hU_lt, hU_mod⟩ := cios_montgomery_mod_spec
    hn0 hn1 hn2 hn3 hn4_lt hab_lt he0 he1 he2 he3 he4 he5 he6 he7 he8
  have hu2_lt : v2_21.toNat < 2 ^ 52 := by rw [hv2_21]; exact mask52_lt _
  have hu3_lt : v2_53.toNat < 2 ^ 52 := by rw [hv2_53]; exact mask52_lt _
  have hd1 : v2_38 = (u1 + v2_28.sshiftRight 63) + 0xfff215d086329a7f#64 := by rw [hv2_38, hv2_34, hv2_33]
  have hd2 : v2_54 = (v2_21 + v2_38.sshiftRight 63) + 0xffffffffffeb2107#64 := by rw [hv2_54, hv2_40, hv2_39]
  have hd3 : v2_60 = v2_53 + v2_54.sshiftRight 63 := by rw [hv2_60, hv2_59]
  have hd4 : v2_67 = (v2_55 + v2_60.sshiftRight 63) + 0xfffff00000000000#64 := by rw [hv2_67, hv2_64, hv2_63]
  have hmask : v2_75 = 0#64 - (((v2_67 >>> 63).truncate 8).zeroExtend 64) := by
    rw [hv2_75, hv2_74, uxtb_uxtb_eq, hv2_68]
  have hs0 : v2_99 = v2_37 + (v2_75 &&& 0x2631a5cf5d3ed#64) := by rw [hv2_99, hv2_93]
  have hs1' : v2_120 = (v2_75 &&& 0xdea2f79cd6581#64) + (v2_99 >>> 52) + v2_42 := by
    rw [hv2_120, hv2_108, hv2_98, hv2_107]
  have hs2' : v2_170 = (v2_62 + (v2_75 &&& 0x14def9#64)) + (v2_120 >>> 52) := by
    rw [hv2_170, hv2_167, hv2_164, hv2_169]
  have hs3' : v2_178 = v2_66 + (v2_170 >>> 52) := by rw [hv2_178, hv2_177]
  have hs4' : v2_182 = (v2_67 + (v2_75 &&& 0x100000000000#64)) + (v2_178 >>> 52) := by
    rw [hv2_182, hv2_168, hv2_166, hv2_181]
  let m : Scalar52 := ⟨v2_106, v2_130, v2_176, v2_180, v2_190⟩
  have ⟨hm_can, hm_val_mod, _⟩ := condSubL_spec
    hu0_lt hu1_lt hu2_lt hu3_lt hu4_lt hU_lt
    hv2_28 hd1 hd2 hd3 hd4 hv2_37 hv2_42 hv2_62 hv2_66 hmask hs0 hs1' hs2' hs3' hs4'
    (out := m) (by simp only [m, hv2_106, hv2_130, hv2_176, hv2_180, hv2_190])
  have hm_mod : (scalar52Val m * pow2_260) % edOrderL = (scalar52Val a * scalar52Val b) % edOrderL := by
    rw [hm_val_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, hU_mod]
  -- Start Round 2 CIOS (cols 0..3a)
  have hL0 : (0x2631a5cf5d3ed#64 : BitVec 64).toNat = 0x2631a5cf5d3ed := by decide
  have hL1 : (0xdea2f79cd6581#64 : BitVec 64).toNat = 0xdea2f79cd6581 := by decide
  have hL2 : (0x14def9#64 : BitVec 64).toNat = 0x14def9 := by decide
  have hRR0 : (0x9d265e952d13b#64 : BitVec 64).toNat = scalar52RR.l0.toNat := by decide
  have hRR1 : (0xd63c715bea69f#64 : BitVec 64).toNat = scalar52RR.l1.toNat := by decide
  have hRR2 : (0x5be65cb687604#64 : BitVec 64).toNat = scalar52RR.l2.toNat := by decide
  have hRR3 : (0x3dceec73d217f#64 : BitVec 64).toNat = scalar52RR.l3.toNat := by decide
  have hRR4 : (0x9411b7c309a#64 : BitVec 64).toNat = scalar52RR.l4.toNat := by decide
  rcases hm_can.1 with ⟨hm0, hm1, hm2, hm3, hm4'⟩
  have hm4 : m.l4.toNat < 2 ^ 52 := Nat.lt_trans hm4' (by decide)
  dsimp only [m] at hm0 hm1 hm2 hm3 hm4
  have ⟨hp00, b00⟩ := pair128_mul_const_lt hm0 hv2_113 hv2_131 hRR0 (by decide)
  have ⟨hp01, b01⟩ := pair128_mul_const_lt hm0 hv2_152 hv2_156 hRR1 (by decide)
  have ⟨hp10, b10⟩ := pair128_mul_const_lt hm1 hv2_141 hv2_150 hRR0 (by decide)
  have ⟨hp02, b02⟩ := pair128_mul_const_lt hm0 hv2_154 hv2_151 hRR2 (by decide)
  have ⟨hp11, b11⟩ := pair128_mul_const_lt hm1 hv2_155 hv2_158 hRR1 (by decide)
  have ⟨hp20, b20⟩ := pair128_mul_const_lt hm2 hv3_135 hv3_130 hRR0 (by decide)
  have ⟨hp03, b03⟩ := pair128_mul_const_lt hm0 hv2_159 hv2_160 hRR3 (by decide)
  have ⟨hp12, b12⟩ := pair128_mul_const_lt hm1 hv2_161 hv2_157 hRR2 (by decide)
  have ⟨hp21, b21⟩ := pair128_mul_const_lt hm2 hv2_183 hv2_196 hRR1 (by decide)
  have ⟨hp30, b30⟩ := pair128_mul_const_lt hm3 hv2_184 hv2_187 hRR0 (by decide)
  have ⟨hp04, b04⟩ := pair128_mul_const_lt hm0 hv2_162 hv2_163 hRR4 (by decide)
  have ⟨hp13, b13⟩ := pair128_mul_const_lt hm1 hv2_171 hv2_172 hRR3 (by decide)
  have ⟨hp22, b22⟩ := pair128_mul_const_lt hm2 hv3_145 hv3_162 hRR2 (by decide)
  have ⟨hp31, b31⟩ := pair128_mul_const_lt hm3 hv3_176 hv3_149 hRR1 (by decide)
  have ⟨hp14, b14⟩ := pair128_mul_const_lt hm1 hv2_173 hv2_174 hRR4 (by decide)
  have ⟨hp23, b23⟩ := pair128_mul_const_lt hm2 hv2_185 hv2_186 hRR3 (by decide)
  have ⟨hp32, b32⟩ := pair128_mul_const_lt hm3 hv2_205 hv2_188 hRR2 (by decide)
  have ⟨hp41, b41⟩ := pair128_mul_const_lt hm4 hv3_4 hv2_210 hRR1 (by decide)
  have ⟨hp24, b24⟩ := pair128_mul_const_lt hm2 hv3_13 hv3_11 hRR4 (by decide)
  have ⟨hp33, b33⟩ := pair128_mul_const_lt hm3 hv2_213 hv2_214 hRR3 (by decide)
  have ⟨hp42, b42⟩ := pair128_mul_const_lt hm4 hv3_28 hv3_19 hRR2 (by decide)
  have ⟨hp34, b34⟩ := pair128_mul_const_lt hm3 hv3_34 hv3_37 hRR4 (by decide)
  have ⟨hp43, b43⟩ := pair128_mul_const_lt hm4 hv3_0 hv3_1 hRR3 (by decide)
  have ⟨hs1, bs1⟩ := adc_step_lt hp10 hp01 b10 b01 (by decide) hv2_209 hv2_207
  have ⟨hs2a, bs2a⟩ := adc_step_lt hp11 hp02 b11 b02 (by decide) hv2_215 hv2_211
  have ⟨hs3a, bs3a⟩ := adc_step_lt hp12 hp03 b12 b03 (by decide) hv3_5 hv3_2
  have ⟨hs3b, bs3b⟩ := adc_step_lt hs3a hp21 bs3a b21 (by decide) hv3_8 hv3_6
  have ⟨hs3, bs3⟩ := adc_step_lt hs3b hp30 bs3b b30 (by decide) hv3_12 hv3_9
  have ⟨hs4a, bs4a⟩ := adc_step_lt hp13 hp04 b13 b04 (by decide) hv3_29 hv3_16
  have ⟨hs5a, bs5a⟩ := adc_step_lt hp23 hp14 b23 b14 (by decide) hv3_38 hv3_35
  have ⟨hs5b, bs5b⟩ := adc_step_lt hs5a hp32 bs5a b32 (by decide) hv3_43 hv3_39
  have ⟨hs5, bs5⟩ := adc_step_lt hs5b hp41 bs5b b41 (by decide) hv3_47 hv3_44
  have ⟨hs6a, bs6a⟩ := adc_step_lt hp33 hp24 b33 b24 (by decide) hv3_56 hv3_48
  have ⟨hs6, bs6⟩ := adc_step_lt hs6a hp42 bs6a b42 (by decide) hv3_68 hv3_61
  have ⟨hs7, bs7⟩ := adc_step_lt hp43 hp34 b43 b34 (by decide) hv3_74 hv3_70
  have hn0'_lt : v3_15.toNat < 2 ^ 52 := by rw [hv3_15]; exact mask52_lt _
  have ⟨hm00, bm00⟩ := pair128_mul_const_lt hn0'_lt hv3_55 hv3_46 hL0
  have ⟨hc0, _⟩ := adc_step_lt hm00 hp00 bm00 b00 (by decide) hv3_88 hv3_75
  have ⟨he0', hq0'_lt⟩ := mont_div52_col_lo hp00 hv3_15 hv2_206 hv3_97 hc0 b00 bm00
  have ⟨hm01, bm01⟩ := pair128_mul_const_lt hn0'_lt hv3_77 hv3_69 hL1
  have ⟨hc1a, bc1a⟩ := adc_step_lt hs1 hm01 bs1 bm01 (by decide) hv3_111 hv3_98
  have ⟨hc1b, bc1b⟩ := cinc_step_lt hc1a rfl bc1a hq0'_lt (by decide) hv3_120 hv3_112
  have hn1'_lt : v3_132.toNat < 2 ^ 52 := by rw [hv3_132]; exact mask52_lt _
  have ⟨hm10, bm10⟩ := pair128_mul_const_lt hn1'_lt hv3_134 hv3_133 hL0
  have ⟨hc1, _⟩ := adc_step_lt hm10 hc1b bm10 bc1b (by decide) hv3_139 hv3_136
  have ⟨he1', hq1'_lt⟩ := mont_div52_col hc1b hv3_132 hv3_125 hv3_142 hv3_141 hc1 bc1b bm10
  have ⟨hm02, bm02⟩ := pair128_mul_const_lt hn0'_lt hv3_115 hv3_129 hL2
  have ⟨hm11, bm11⟩ := pair128_mul_const_lt hn1'_lt hv3_140 hv3_138 hL1
  have ⟨hc2a, bc2a⟩ := adc_step_lt hs2a hm02 bs2a bm02 (by decide) hv3_146 hv3_143
  have ⟨hc2b, bc2b⟩ := adc_step_lt hc2a hp20 bc2a b20 (by decide) hv3_150 hv3_147
  have ⟨hc2c, bc2c⟩ := adc_step_lt hc2b hm11 bc2b bm11 (by decide) hv3_153 hv3_151
  have ⟨hc2d, bc2d⟩ := adc_step_lt hc2c (rfl : pair128 v3_142 v3_141 = _) bc2c hq1'_lt (by decide) hv3_158 hv3_154
  have hn2'_lt : v3_166.toNat < 2 ^ 52 := by rw [hv3_166]; exact mask52_lt _
  have ⟨hm20, bm20⟩ := pair128_mul_const_lt hn2'_lt hv3_168 hv3_167 hL0
  have ⟨hc2, _⟩ := adc_step_lt hm20 hc2d bm20 bc2d (by decide) hv3_173 hv3_170
  have ⟨he2_raw, hq2'_lt⟩ := mont_div52_col hc2d hv3_166 hv3_159 hv3_178 hv3_177 hc2 bc2d bm20
  have he2' : pair128 v3_178 v3_177 * 2 ^ 52 =
      m.l0.toNat * scalar52RR.l2.toNat + m.l1.toNat * scalar52RR.l1.toNat +
        m.l2.toNat * scalar52RR.l0.toNat + v3_15.toNat * 0x14def9 +
        v3_132.toNat * 0xdea2f79cd6581 + pair128 v3_142 v3_141 + v3_166.toNat * 0x2631a5cf5d3ed :=
    he2_raw.trans (by dsimp only [m]; simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm])
  have ⟨hm12, bm12⟩ := pair128_mul_const_lt hn1'_lt hv3_157 hv3_161 hL2
  have ⟨hm21, bm21⟩ := pair128_mul_const_lt hn2'_lt hv3_172 hv3_169 hL1
  have ⟨hc3a, bc3a⟩ := adc_step_lt hs3 hm12 bs3 bm12 (by decide) hv3_179 hv3_174
  iApply (scalar52_mul_from4 R a b m a0
    v3_15 v3_132 v3_166 v2_206 v3_125 v3_159
    v3_174 v3_179 v3_169 v3_172 v3_177 v3_178
    v3_16 v3_29 v3_162 v3_145 v3_149 v3_176
    v3_44 v3_47 v3_61 v3_68 v3_70 v3_74
    hm_can hm_mod hv3_15 hv3_132 hv3_166 he0' he1' he2' hq2'_lt
    hc3a (Nat.lt_of_lt_of_le bc3a (by decide)) hm21 bm21 hs4a (Nat.lt_of_lt_of_le bs4a (by decide)) hp22 b22 hp31 b31
    hs5 (Nat.lt_of_lt_of_le bs5 (by decide)) hs6 (Nat.lt_of_lt_of_le bs6 (by decide)) hs7 (Nat.lt_of_lt_of_le bs7 (by decide)) hpost)
  iFrame

private theorem scalar52_mul_v2_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Scalar52MulPlacement pl)
    (outPtr aPtr bPtr : BitVec 64) (dqA dqB : Dfrac) (a b : Scalar52) :
    Scalar52MulLoadedCtx pl ⊢
      FnSpecAt onExit (pl.atomAddr scalar52MulAtom.id)
        (scalar52MulCallSpec outPtr aPtr bPtr dqA dqB a b) := by
  have hcov : ∀ r ∈ scalar52MulAtom.relocs,
      (r.kind = .call26 ∨ r.kind = .jump26) → r.offset ∈ ([0x0490, 0x09dc] : List Nat) := by decide
  have hvenL : Scalar52MulLoadedCtx pl ⊢ AtomVeneersLoaded scalar52MulAtom pl :=
    atomVeneersLoaded_of_offsets [0x0490, 0x09dc] hcov (fun off hoff => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff
      rcases hoff with rfl | rfl
      · exact hpl.ven_mul_490
      · exact hpl.ven_mul_9dc)
  have hbbV2 : Scalar52MulLoadedCtx pl ⊢
      FnSpecAt onExit
        (pl.symAddr "_RINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalek")
        subtleBlackBoxU8CallSpec := by
    refine subtleBlackBoxU8_fnSpecAt ?_
    change AtomSep.AbiCallOk onExit (pl.symAddr subtleBlackBoxU8Sym) _ _
    rw [hpl.sym_black_box]
    exact AbiCallOk.mono_ctx (by unfold Scalar52MulLoadedCtx; exact AtomSep.sepConj_elim_right _ _)
      (subtle_black_box_u8_atom_ok onExit pl)
  refine VDec.V2.liftFn_sound_decompiled_withMaxCalleeStack
    scalar52MulAtom
    GeneratedLean.VDec.Scalar52MulDecomp.scalar52MulMachCFG
    GeneratedLean.VDec.Scalar52MulDecomp.scalar52MulHints
    GeneratedLean.VDec.Scalar52MulDecomp.scalar52MulIR
    (scalar52MulCallSpec outPtr aPtr bPtr dqA dqB a b)
    16 (by unfold Scalar52MulLoadedCtx; exact AtomSep.sepConj_elim_left _ _) hvenL
    GeneratedLean.VDec.Scalar52MulDecomp.scalar52Mul_decompiled
    ?_
    (hstack := by dsimp only [scalar52MulCallSpec, CallSpec.fn3_void, CallSig.c,
      GeneratedLean.VDec.Scalar52MulDecomp.scalar52MulHints])
    (hnonnull := by decide)
    (hchkShape := scalar52Mul_chkShape)
  dsimp only [scalar52MulCallSpec]
  v2_start as [#hctx [%hp [hout [hA hB]]]]
  rcases hp with ⟨rfl, rfl, rfl, ha, hb, hab_lt⟩
  iDestruct (hbbV2) with [#hctx] as #hbbCall
  iDestruct (AtomSep.Entails.of_eq (fe51Uninit40_pair64 a0)) with [hout] as [ho0 [ho16 ho32]]
  iDestruct (AtomSep.Entails.of_eq (scalar52Bytes_eq_pair64 a1 dqA a)) with [hA] as [ha0 [ha8 [ha16 [ha24 ha32]]]]
  iDestruct (AtomSep.Entails.of_eq (scalar52Bytes_eq_pair64 a2 dqB b)) with [hB] as [hb0 [hb8 [hb16 [hb24 hb32]]]]
  -- Block 0: load limbs of `a` and `b`, begin Round 1 CIOS
  v2_enter_blk GeneratedLean.VDec.Scalar52MulDecomp.scalar52Mul_ir_0
  wp_step; v2_bind_pure 0 0; wp_step; wp_step; v2_bind_pure 0 2
  rw [show a2 + BitVec.ofNat 64 (16 + 8) = (a2 + 16#64) + 8#64 by rw [BitVec.add_assoc]; rfl]
  wp_step; v2_bind_pure 0 4; wp_step; v2_bind_pure 0 6
  rw [show a1 + BitVec.ofNat 64 (16 + 8) = (a1 + 16#64) + 8#64 by rw [BitVec.add_assoc]; rfl]
  wp_step; v2_bind_pure 0 8
  v2_jump_fast
  -- Block 1: Round 1 CIOS columns 2..7a
  v2_enter_blk GeneratedLean.VDec.Scalar52MulDecomp.scalar52Mul_ir_1
  v2_bind_pure 1 0
  v2_jump_fast
  -- Pure math: Round 1 cols 0..7a
  have hL0 : (0x2631a5cf5d3ed#64 : BitVec 64).toNat = 0x2631a5cf5d3ed := by decide
  have hL1 : (0xdea2f79cd6581#64 : BitVec 64).toNat = 0xdea2f79cd6581 := by decide
  have hL2 : (0x14def9#64 : BitVec 64).toNat = 0x14def9 := by decide
  rcases ha with ⟨ha0, ha1, ha2, ha3, ha4⟩; rcases hb with ⟨hb0, hb1, hb2, hb3, hb4⟩
  have ⟨hp00, b00⟩ := pair128_mul_comm_lt ha0 hb0 hv0_8 hv0_10
  have ⟨hp01, b01⟩ := pair128_mul_comm_lt ha0 hb1 hv0_12 hv0_9
  have ⟨hp10, b10⟩ := pair128_mul_lt ha1 hb0 hv0_11 hv0_16
  have ⟨hp02, b02⟩ := pair128_mul_comm_lt ha0 hb2 hv0_14 hv0_13
  have ⟨hp20, b20⟩ := pair128_mul_lt ha2 hb0 hv0_38 hv0_44
  have ⟨hp03, b03⟩ := pair128_mul_comm_lt ha0 hb3 hv0_15 hv0_17
  have ⟨hp30, b30⟩ := pair128_mul_lt ha3 hb0 hv1_10 hv1_7
  have ⟨hp04, b04⟩ := pair128_mul_comm_lt ha0 hb4 hv0_23 hv0_26
  have ⟨hp40, b40⟩ := pair128_mul_lt ha4 hb0 hv1_24 hv1_32
  have ⟨hp11, b11⟩ := pair128_mul_lt ha1 hb1 hv0_21 hv0_18
  have ⟨hp12, b12⟩ := pair128_mul_comm_lt ha1 hb2 hv1_2 hv0_163
  have ⟨hp21, b21⟩ := pair128_mul_lt ha2 hb1 hv0_53 hv0_56
  have ⟨hp13, b13⟩ := pair128_mul_comm_lt ha1 hb3 hv0_29 hv0_43
  have ⟨hp31, b31⟩ := pair128_mul_lt ha3 hb1 hv1_58 hv1_55
  have ⟨hp14, b14⟩ := pair128_mul_comm_lt ha1 hb4 hv1_65 hv1_81
  have ⟨hp41, b41⟩ := pair128_mul_lt ha4 hb1 hv1_97 hv1_102
  have ⟨hp22, b22⟩ := pair128_mul_lt ha2 hb2 hv0_131 hv0_141
  have ⟨hp23, b23⟩ := pair128_mul_comm_lt ha2 hb3 hv0_46 hv0_49
  have ⟨hp32, b32⟩ := pair128_mul_lt ha3 hb2 hv1_88 hv1_96
  have ⟨hp24, b24⟩ := pair128_mul_comm_lt ha2 hb4 hv0_69 hv0_51
  have ⟨hp42, b42⟩ := pair128_mul_lt ha4 hb2 hv0_90 hv0_86
  have ⟨hp33, b33⟩ := pair128_mul_lt ha3 hb3 hv0_52 hv0_45
  have ⟨hp34, b34⟩ := pair128_mul_comm_lt ha3 hb4 hv0_110 hv0_103
  have ⟨hp43, b43⟩ := pair128_mul_lt ha4 hb3 hv0_57 hv0_58
  have ⟨hs1, bs1⟩ := adc_step_lt hp10 hp01 b10 b01 (by decide) hv0_22 hv0_19
  have ⟨hs2a, bs2a⟩ := adc_step_lt hp02 hp11 b02 b11 (by decide) hv0_27 hv0_24
  have ⟨hs2, bs2⟩ := adc_step_lt hs2a hp20 bs2a b20 (by decide) hv0_50 hv0_47
  have ⟨hs6a, bs6a⟩ := adc_step_lt hp24 hp33 b24 b33 (by decide) hv0_88 hv0_54
  have ⟨hs6, bs6⟩ := adc_step_lt hs6a hp42 bs6a b42 (by decide) hv0_111 hv0_95
  have ⟨hs7, bs7⟩ := adc_step_lt hp43 hp34 b43 b34 (by decide) hv0_116 hv0_113
  have hn0_lt : v0_109.toNat < 2 ^ 52 := by rw [hv0_109]; exact mask52_lt _
  have ⟨hm00, bm00⟩ := pair128_mul_const_lt hn0_lt hv0_115 hv0_112 hL0
  have ⟨hc0, _⟩ := adc_step_lt hm00 hp00 bm00 b00 (by decide) hv0_121 hv0_118
  have ⟨he0, hq0_lt⟩ := mont_div52_col hp00 hv0_109 hv0_87 hv0_128 hv0_123 hc0 b00 bm00
  have ⟨hm01, bm01⟩ := pair128_mul_const_lt hn0_lt hv0_120 hv0_117 hL1
  have ⟨hc1a, bc1a⟩ := adc_step_lt hs1 hm01 bs1 bm01 (by decide) hv0_132 hv0_129
  have ⟨hc1b, bc1b⟩ := adc_step_lt hc1a (rfl : pair128 v0_128 v0_123 = _) bc1a hq0_lt (by decide) hv0_137 hv0_133
  have hn1_lt : v0_143.toNat < 2 ^ 52 := by rw [hv0_143]; exact mask52_lt _
  have ⟨hm10, bm10⟩ := pair128_mul_const_lt hn1_lt hv0_145 hv0_144 hL0
  have ⟨hc1, _⟩ := adc_step_lt hm10 hc1b bm10 bc1b (by decide) hv0_150 hv0_147
  have ⟨he1, hq1_lt⟩ := mont_div52_col hc1b hv0_143 hv0_138 hv0_155 hv0_153 hc1 bc1b bm10
  have ⟨hm02, bm02⟩ := pair128_mul_const_lt hn0_lt hv0_136 hv0_140 hL2
  have ⟨hm11, bm11⟩ := pair128_mul_const_lt hn1_lt hv0_149 hv0_146 hL1
  have ⟨hc2a, bc2a⟩ := adc_step_lt hs2 hm02 bs2 bm02 (by decide) hv0_154 hv0_151
  have ⟨hc2b, bc2b⟩ := adc_step_lt hc2a hm11 bc2a bm11 (by decide) hv0_160 hv0_156
  have ⟨hc2c, bc2c⟩ := adc_step_lt hc2b (rfl : pair128 v0_155 v0_153 = _) bc2b hq1_lt (by decide) hv0_164 hv0_161
  have hn2_lt : v1_4.toNat < 2 ^ 52 := by rw [hv1_4]; exact mask52_lt _
  have ⟨hm20, bm20⟩ := pair128_mul_const_lt hn2_lt hv1_6 hv1_5 hL0
  have ⟨hc2, _⟩ := adc_step_lt hm20 hc2c bm20 bc2c (by decide) hv1_11 hv1_8
  have ⟨he2, hq2_lt⟩ := mont_div52_col hc2c hv1_4 hv1_0 hv1_17 hv1_16 hc2 bc2c bm20
  have ⟨hm12, bm12⟩ := pair128_mul_const_lt hn1_lt hv0_159 hv1_1 hL2
  have ⟨hm21, bm21⟩ := pair128_mul_const_lt hn2_lt hv1_18 hv1_15 hL1
  have ⟨hc3a, bc3a⟩ := adc_step_lt hp21 hp12 b21 b12 (by decide) hv1_14 hv1_12
  have ⟨hc3b, bc3b⟩ := adc_step_lt hc3a hp03 bc3a b03 (by decide) hv1_21 hv1_19
  have ⟨hc3c, bc3c⟩ := adc_step_lt hc3b hp30 bc3b b30 (by decide) hv1_25 hv1_22
  have ⟨hc3d, bc3d⟩ := adc_step_lt hc3c hm12 bc3c bm12 (by decide) hv1_29 hv1_26
  have ⟨hc3e, bc3e⟩ := adc_step_lt hc3d hm21 bc3d bm21 (by decide) hv1_33 hv1_30
  have ⟨hc3f, bc3f⟩ := adc_step_lt hc3e (rfl : pair128 v1_17 v1_16 = _) bc3e hq2_lt (by decide) hv1_42 hv1_34
  have hn3_lt : v1_52.toNat < 2 ^ 52 := by rw [hv1_52]; exact mask52_lt _
  have ⟨hm30, bm30⟩ := pair128_mul_const_lt hn3_lt hv1_54 hv1_53 hL0
  have ⟨hc3, _⟩ := adc_step_lt hm30 hc3f bm30 bc3f (by decide) hv1_59 hv1_56
  have ⟨he3, hq3_lt⟩ := mont_div52_col hc3f hv1_52 hv1_37 hv1_62 hv1_61 hc3 bc3f bm30
  have ⟨hm04, bm04⟩ := pair128_ubfx20_lsl44_lt hv0_109 hv1_70 hv1_67
  have ⟨hm22, bm22⟩ := pair128_mul_const_lt hn2_lt hv1_48 hv1_50 hL2
  have ⟨hm31, bm31⟩ := pair128_mul_const_lt hn3_lt hv1_74 hv1_60 hL1
  have ⟨hc4a, bc4a⟩ := adc_step_lt hp13 hp22 b13 b22 (by decide) hv1_66 hv1_63
  have ⟨hc4b, bc4b⟩ := adc_step_lt hc4a hm04 bc4a bm04 (by decide) hv1_71 hv1_68
  have ⟨hc4c, bc4c⟩ := adc_step_lt hc4b hp31 bc4b b31 (by decide) hv1_75 hv1_72
  have ⟨hc4d, bc4d⟩ := adc_step_lt hc4c hp04 bc4c b04 (by decide) hv1_78 hv1_76
  have ⟨hc4e, bc4e⟩ := adc_step_lt hc4d hp40 bc4d b40 (by decide) hv1_82 hv1_79
  have ⟨hc4f, bc4f⟩ := adc_step_lt hc4e hm22 bc4e bm22 (by decide) hv1_85 hv1_83
  have ⟨hc4g, bc4g⟩ := adc_step_lt hc4f hm31 bc4f bm31 (by decide) hv1_89 hv1_86
  have ⟨hc4h, bc4h⟩ := adc_step_lt hc4g (rfl : pair128 v1_62 v1_61 = _) bc4g hq3_lt (by decide) hv1_95 hv1_90
  have hn4_lt : v1_99.toNat < 2 ^ 52 := by rw [hv1_99]; exact mask52_lt _
  have ⟨hm40, bm40⟩ := pair128_mul_const_lt hn4_lt hv1_101 hv1_100 hL0
  have ⟨hc4, _⟩ := adc_step_lt hm40 hc4h bm40 bc4h (by decide) hv1_107 hv1_103
  have ⟨he4, hq4_lt⟩ := mont_div52_col hc4h hv1_99 hv1_92 hv1_113 hv1_112 hc4 bc4h bm40
  have ⟨hm14, bm14⟩ := pair128_ubfx20_lsl44_lt hv0_143 hv1_122 hv1_123
  have ⟨hm32, bm32⟩ := pair128_mul_const_lt hn3_lt hv1_111 hv1_106 hL2
  have ⟨hm41, bm41⟩ := pair128_mul_const_lt hn4_lt hv1_126 hv1_120 hL1
  have ⟨hc5a, bc5a⟩ := adc_step_lt hp32 hp23 b32 b23 (by decide) hv1_114 hv1_108
  have ⟨hc5b, bc5b⟩ := adc_step_lt hc5a hp14 bc5a b14 (by decide) hv1_117 hv1_115
  have ⟨hc5c, bc5c⟩ := adc_step_lt hc5b hp41 bc5b b41 (by decide) hv1_121 hv1_118
  have ⟨hc5d, bc5d⟩ := adc_step_lt hc5c hm14 bc5c bm14 (by decide) hv1_127 hv1_124
  have ⟨hc5e, bc5e⟩ := adc_step_lt hc5d hm32 bc5d bm32 (by decide) hv1_132 hv1_128
  have ⟨hc5f, bc5f⟩ := adc_step_lt hc5e hm41 bc5e bm41 (by decide) hv1_137 hv1_133
  have ⟨hc5g, bc5g⟩ := adc_step_lt hc5f (rfl : pair128 v1_113 v1_112 = _) bc5f hq4_lt (by decide) hv1_141 hv1_138
  have ⟨he5, hq5_lt⟩ := split52_col hc5g hv1_151 hv1_147 hv1_145 bc5g
  have ⟨hm24, bm24⟩ := pair128_ubfx20_lsl44_lt hv1_4 hv1_140 hv1_142
  have ⟨hm42, bm42⟩ := pair128_mul_const_lt hn4_lt hv1_136 hv1_131 hL2
  have ⟨hc6a, bc6a⟩ := adc_step_lt hs6 hm24 bs6 bm24 (by decide) hv1_146 hv1_143
  have ⟨hc6b, bc6b⟩ := adc_step_lt hc6a hm42 bc6a bm42 (by decide) hv1_152 hv1_148
  have ⟨hc6c, bc6c⟩ := adc_step_lt hc6b (rfl : pair128 v1_147 v1_145 = _) bc6b hq5_lt (by decide) hv1_155 hv1_153
  have ⟨he6, hq6_lt⟩ := split52_col hc6c hv1_160 hv1_158 hv1_157 bc6c
  have ⟨hm34, bm34⟩ := pair128_ubfx20_lsl44_lt hv1_52 hv1_156 hv1_161
  have ⟨hc7a, bc7a⟩ := adc_step_lt hs7 hm34 bs7 bm34 (by decide) hv1_165 hv1_162
  have hu0_lt : v1_151.toNat < 2 ^ 52 := by rw [hv1_151]; exact mask52_lt _
  have hu1_lt : v1_160.toNat < 2 ^ 52 := by rw [hv1_160]; exact mask52_lt _
  rw [show a1 + BitVec.ofNat 64 (16 + 8) = (a1 + 16#64) + 8#64 by rw [BitVec.add_assoc]; rfl,
      show a2 + BitVec.ofNat 64 (16 + 8) = (a2 + 16#64) + 8#64 by rw [BitVec.add_assoc]; rfl]
  iDestruct (AtomSep.Entails.of_eq (scalar52Bytes_eq_pair64 a1 dqA a).symm) with [ha0 ha8 ha16 ha24 ha32] as hA
  iDestruct (AtomSep.Entails.of_eq (scalar52Bytes_eq_pair64 a2 dqB b).symm) with [hb0 hb8 hb16 hb24 hb32] as hB
  iApply (scalar52_mul_from2 (ptsTo a1 dqA (scalar52Bytes a) ∗ ptsTo a2 dqB (scalar52Bytes b))
    a b a0 v1_162 v1_165 v1_157 v1_158 v1_151 v1_160 v1_166 v1_92 v1_99
    ha4 hb4 hab_lt hn0_lt hn1_lt hn2_lt hn3_lt hv1_99 hu0_lt hu1_lt
    he0 he1 he2 he3 he4 he5 he6 hq6_lt hc7a (Nat.lt_of_lt_of_le bc7a (by decide)) hv1_166
    (fun out hcan hval => ?_))
  · iFrame
  · iStart as [hOut [hA hB]]
    iSplitR []
    · iSplitR [hA hB]
      · iExists out
        iSplitL []; · iPureIntro; exact ⟨hcan, hval⟩
        iExact hOut
      · iFrame
    · iPureIntro

/-- `AbiCallOk` on `scalar52MulAtom` via ProofLib V2 (`Scalar52MulDecomp`). -/
theorem scalar52_mul_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Scalar52MulPlacement pl)
    (outPtr aPtr bPtr : BitVec 64) (dqA dqB : Dfrac) (a b : Scalar52) :
    AbiCallOk onExit (pl.atomAddr scalar52MulAtom.id)
      (Scalar52MulLoadedCtx pl) (scalar52MulSpec outPtr aPtr bPtr dqA dqB a b) := by
  refine abiCallOk_of_fnSpecAt_conseq (Nat.le_refl _) (fun rb => ?_) (fun _ _ _ => AtomSep.Entails.rfl)
    (scalar52_mul_v2_ok hpl outPtr aPtr bPtr dqA dqB a b)
  dsimp only [scalar52MulSpec, scalar52MulCallSpec, CallSpec.fn3_void]
  rw [c3_readArgs]
  exact AtomSep.Entails.rfl

/-- Thin `0-sorry` symbol-addressed `AbiCallOk` for `Scalar52::mul`. -/
theorem scalar52_mul_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Scalar52MulPlacement pl)
    (outPtr aPtr bPtr : BitVec 64) (dqA dqB : Dfrac) (a b : Scalar52) :
    AbiCallOk onExit (pl.symAddr scalar52MulSym)
      (Scalar52MulLoadedCtx pl) (scalar52MulSpec outPtr aPtr bPtr dqA dqB a b) := by
  rw [hpl.sym_scalar52_mul]
  exact scalar52_mul_atom_ok hpl outPtr aPtr bPtr dqA dqB a b

end LibsignalBinary.Proofs.Crypto.Curve25519.Scalar52Mul
