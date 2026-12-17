/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V4.Upper
public import ProofLib.Core.V4.Tactics
public import VerifiedLibraries.RustStd.Proofs.CcTable
public import VerifiedLibraries.RustStd.Proofs.ShallowHelpers
public import VerifiedLibraries.RustStd.Proofs.Pure.Float.Dec2FltModel
public import VerifiedLibraries.RustStd.Proofs.Pure.Float.Dec2FltTables
public import VerifiedLibraries.RustStd.Proofs.Float.Dec2FltBase
public import VerifiedLibraries.RustStd.Proofs.Float.Dec2FltLemire
public import VerifiedLibraries.RustStd.Proofs.Float.Dec2FltFromStrV4
public import VerifiedLibraries.RustStd.Proofs.Float.Dec2FltFromStrV4Ops
public import VerifiedLibraries.RustStd.Proofs.Float.Dec2FltV4
import VerifiedLibraries.RustStd.Proofs.Pure.Float.Dec2FltDecimal
import VerifiedLibraries.RustStd.Proofs.Pure.Float.Dec2FltDecimalSound
import VerifiedLibraries.RustStd.Proofs.Float.Dec2FltV4Ops
import VerifiedLibraries.RustStd.Proofs.Float.Dec2FltFromStrSlowV4

/-!
# V4 WP for `<f64 as core::str::traits::FromStr>::from_str` (`B00`–`B33`, `B42`)

Proves the entry sign-stripping prologue, Clinger fast path, Eisel-Lemire path,
and ties together with `ffs_blk34_wp` (decimal slow path) to establish
`f64FromStr_wp_ok` for `f64FromStr_l2` on validated `lit : DecFloatLit`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open ProofLib.V4 ProofLib.V4.Shallow ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open VerifiedLibraries.RustStd.Pure.Float
open VerifiedLibraries.RustStd.Pure.Float.Dec2Flt

/-! ## 1. Pure & Memory Helpers -/

private theorem exp_sub38_add60_lt_iff (x : BitVec 64) :
    ((x - 38#64).toNat + 60 < 18446744073709551616) ↔ ¬(-22 ≤ x.toInt ∧ x.toInt ≤ 37) := by
  let y := x - 38#64
  have hy_lt := y.isLt
  have hx_lt := x.isLt
  rw [show (2 ^ 64 : Nat) = 18446744073709551616 from rfl] at hy_lt hx_lt
  have hy_nat : y.toNat = (x.toNat + 18446744073709551578) % 18446744073709551616 := by
    dsimp only [y]
    rw [BitVec.toNat_sub]
    change (18446744073709551616 - 38 + x.toNat) % 18446744073709551616 = _
    omega
  have hx_int := BitVec.toInt_eq_toNat_cond x
  rw [show (2 ^ 64 : Nat) = 18446744073709551616 from rfl] at hx_int
  change y.toNat + 60 < 18446744073709551616 ↔ ¬(-22 ≤ x.toInt ∧ x.toInt ≤ 37)
  split at hx_int <;> omega

private theorem ptsTo_lit_split (strPtr : BitVec 64) (dq : Dfrac) (lit : DecFloatLit)
    (hva : strPtr.toNat + lit.bytes.length ≤ 2 ^ 64) :
    ptsTo strPtr dq lit.bytes ⊢
      ptsTo strPtr dq lit.sign.bytes ∗
      ptsTo (strPtr + BitVec.ofNat 64 lit.sign.bytes.length) dq lit.unsignedBytes := by
  have hlen : lit.bytes.length = lit.sign.bytes.length + lit.unsignedBytes.length := by
    conv => lhs; rw [lit.bytes_eq_sign_append_unsigned]
    exact List.length_append
  conv => lhs; rw [lit.bytes_eq_sign_append_unsigned]
  rw [ptsTo_append (by omega)]
  exact Entails.refl _

private theorem ptsTo_lit_merge (strPtr : BitVec 64) (dq : Dfrac) (lit : DecFloatLit)
    (hva : strPtr.toNat + lit.bytes.length ≤ 2 ^ 64) :
    ptsTo strPtr dq lit.sign.bytes ∗
    ptsTo (strPtr + BitVec.ofNat 64 lit.sign.bytes.length) dq lit.unsignedBytes ⊢
      ptsTo strPtr dq lit.bytes := by
  have hlen : lit.bytes.length = lit.sign.bytes.length + lit.unsignedBytes.length := by
    conv => lhs; rw [lit.bytes_eq_sign_append_unsigned]
    exact List.length_append
  conv => rhs; rw [lit.bytes_eq_sign_append_unsigned]
  rw [ptsTo_append (by omega)]
  exact Entails.refl _

private theorem decFloatLit_parse_props {lit : DecFloatLit} (hV : lit.Valid) :
    0 < lit.bytes.length ∧
    0 < lit.unsignedBytes.length ∧
    (lit.sign = .none →
      lit.bytes.getD 0 0#8 ≠ 0x2d#8 ∧ lit.bytes.getD 0 0#8 ≠ 0x2b#8) ∧
    (lit.sign = .plus → lit.bytes.getD 0 0#8 = 0x2b#8) ∧
    (lit.sign = .minus → lit.bytes.getD 0 0#8 = 0x2d#8) ∧
    (BitVec.zeroExtend 32 (lit.bytes.getD 0 0#8) == 45#32) = lit.isNeg ∧
    ∃ num : PureNumber,
      pureParseNumber lit.unsignedBytes = some num ∧
      (let raw := pureFloatParseFromNum lit.unsignedBytes num
       if lit.isNeg then PureFp.fpNeg64 raw else raw) =
      decToF64 lit.isNeg lit.sig lit.decExp := by
  have ⟨num, hpn, _, _⟩ := pureParseNumber_decFloatLit hV
  have hmod := pureFloatParseModel_decFloatLit hV
  rcases lit.unsignedBytes_head_ne_sign hV with ⟨b0, utail, hutail, hne_m, hne_p⟩
  have hu_pos : 0 < lit.unsignedBytes.length := by rw [hutail]; simp
  have hb_pos : 0 < lit.bytes.length := by
    rw [lit.bytes_eq_sign_append_unsigned, List.length_append]; omega
  have hdig_ne : b0 ≠ 0x2d#8 ∧ b0 ≠ 0x2b#8 := ⟨hne_m, hne_p⟩
  have hnone_b0 : lit.sign = .none →
      lit.bytes.getD 0 0#8 ≠ 0x2d#8 ∧ lit.bytes.getD 0 0#8 ≠ 0x2b#8 := by
    intro hs
    rw [lit.bytes_eq_sign_append_unsigned, hs, hutail]
    exact hdig_ne
  have hplus_b0 : lit.sign = .plus → lit.bytes.getD 0 0#8 = 0x2b#8 := by
    intro hs; rw [lit.bytes_eq_sign_append_unsigned, hs]; rfl
  have hminus_b0 : lit.sign = .minus → lit.bytes.getD 0 0#8 = 0x2d#8 := by
    intro hs; rw [lit.bytes_eq_sign_append_unsigned, hs]; rfl
  have hisNeg_eq : (BitVec.zeroExtend 32 (lit.bytes.getD 0 0#8) == 45#32) = lit.isNeg := by
    cases hs : lit.sign
    · have ⟨hne45, _⟩ := hnone_b0 hs
      simp only [DecFloatLit.isNeg, hs]
      apply beq_false_of_ne; intro h
      apply hne45; apply BitVec.eq_of_toNat_eq
      have ht := congrArg BitVec.toNat h
      have hb := (lit.bytes.getD 0 0#8).isLt
      rw [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, show (2 ^ 32 : Nat) = 4294967296 from rfl] at ht
      rw [show (2 ^ 8 : Nat) = 256 from rfl] at hb
      change (lit.bytes.getD 0 0#8).toNat % 4294967296 = 45 at ht
      change (lit.bytes.getD 0 0#8).toNat = 45
      omega
    · rw [hplus_b0 hs]; simp [DecFloatLit.isNeg, hs]
    · rw [hminus_b0 hs]; simp [DecFloatLit.isNeg, hs]
  have hfrom_eq :
      (let raw := pureFloatParseFromNum lit.unsignedBytes num
       if lit.isNeg then PureFp.fpNeg64 raw else raw) =
      decToF64 lit.isNeg lit.sig lit.decExp := by
    rw [lit.bytes_eq_sign_append_unsigned] at hmod
    cases hs : lit.sign
    · simp only [SignChar.bytes, List.nil_append, DecFloatLit.isNeg, hs] at hmod ⊢
      rw [hutail] at hmod hpn ⊢
      unfold pureFloatParseModel at hmod
      simp only [beq_false_of_ne hdig_ne.1, beq_false_of_ne hdig_ne.2,
        Bool.or_self, Bool.false_eq_true, ↓reduceIte, hpn, Option.map_some, Option.some.injEq] at hmod
      exact hmod
    · simp only [SignChar.bytes, List.cons_append, List.nil_append, DecFloatLit.isNeg, hs] at hmod ⊢
      unfold pureFloatParseModel at hmod
      have hne_nil : lit.unsignedBytes.isEmpty = false := by rw [hutail]; rfl
      simp only [show (0x2b#8 == 0x2d#8) = false by decide,
        show (0x2b#8 == 0x2b#8) = true by decide, Bool.false_or, ↓reduceIte, hne_nil,
        Bool.false_eq_true, hpn, Option.map_some, Option.some.injEq] at hmod
      exact hmod
    · simp only [SignChar.bytes, List.cons_append, List.nil_append, DecFloatLit.isNeg, hs] at hmod ⊢
      unfold pureFloatParseModel at hmod
      have hne_nil : lit.unsignedBytes.isEmpty = false := by rw [hutail]; rfl
      simp only [show (0x2d#8 == 0x2d#8) = true by decide, Bool.true_or, ↓reduceIte, hne_nil,
        Bool.false_eq_true, hpn, Option.map_some, Option.some.injEq] at hmod
      exact hmod
  exact ⟨hb_pos, hu_pos, hnone_b0, hplus_b0, hminus_b0, hisNeg_eq, num, hpn, hfrom_eq⟩

private theorem bv64_page_recombine (a : BitVec 64) :
    (a &&& 0xfffffffffffff000#64) + (a &&& 0x0000000000000fff#64) = a := by
  have hdisj : (a &&& 0xfffffffffffff000#64) &&& (a &&& 0x0000000000000fff#64) = 0#64 := by
    ext i hi
    simp only [BitVec.getElem_and, BitVec.getElem_zero]
    have hmask : (0xfffffffffffff000#64 : BitVec 64)[i] = false ∨
        (0x0000000000000fff#64 : BitVec 64)[i] = false := by revert i hi; decide
    rcases hmask with hm | hm <;> simp [hm]
  rw [BitVec.add_eq_or_of_and_eq_zero _ _ hdisj]
  ext i hi
  simp only [BitVec.getElem_or, BitVec.getElem_and]
  have hmask : (0xfffffffffffff000#64 : BitVec 64)[i] = true ∨
      (0x0000000000000fff#64 : BitVec 64)[i] = true := by revert i hi; decide
  cases a[i] <;> rcases hmask with hm | hm <;> simp [hm]

private theorem wpOps_load_u64_slice_erased
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (addrVar : VarId) (rest : List Op) (env : List Val) (k : List Val → SepProp) (R : SepProp)
    (base : BitVec 64) (dq : Dfrac) (bytes : List (BitVec 8)) (off : Nat) (v : BitVec 64)
    (hAddr : (envGet env addrVar).as64 = base + BitVec.ofNat 64 off)
    (hLen : off + 8 ≤ bytes.length)
    (hVa : base.toNat + bytes.length ≤ 2 ^ 64)
    (hSlice : (bytes.drop off).take 8 = Arm64.leBytes64 v)
    (hRest : (ptsTo base dq bytes ∗ R) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.int .w64 v :: env) k) :
    (ptsTo base dq bytes ∗ R) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.load .w64 addrVar :: rest) env k := by
  have hdecomp : bytes = bytes.take off ++ ((bytes.drop off).take 8 ++ bytes.drop (off + 8)) := by
    rw [← List.drop_drop, List.take_append_drop, List.take_append_drop]
  have htake_len : (bytes.take off).length = off := by rw [List.length_take]; omega
  have hmid_len : ((bytes.drop off).take 8).length = 8 := by rw [List.length_take, List.length_drop]; omega
  have htail_len : (bytes.drop (off + 8)).length = bytes.length - (off + 8) := by rw [List.length_drop]
  have hLen1 : (bytes.take off).length + ((bytes.drop off).take 8 ++ bytes.drop (off + 8)).length ≤ 2 ^ 64 := by
    rw [List.length_append, htake_len, hmid_len, htail_len]; omega
  have hLen2 : ((bytes.drop off).take 8).length + (bytes.drop (off + 8)).length ≤ 2 ^ 64 := by
    rw [hmid_len, htail_len]; omega
  have hSplit : ptsTo base dq bytes ⊢
      ptsToU64 (base + BitVec.ofNat 64 off) dq v ∗
      (ptsTo base dq (bytes.take off) ∗
       ptsTo ((base + BitVec.ofNat 64 off) + 8#64) dq (bytes.drop (off + 8))) := by
    conv => lhs; rw [hdecomp]
    rw [ptsTo_append hLen1, htake_len, ptsTo_append hLen2, hmid_len, hSlice]
    change _ ⊢ ptsTo (base + BitVec.ofNat 64 off) dq (Arm64.leBytes64 v) ∗ _
    sep_perm
  have hMerge :
      (ptsToU64 (base + BitVec.ofNat 64 off) dq v ∗
       (ptsTo base dq (bytes.take off) ∗
        ptsTo ((base + BitVec.ofNat 64 off) + 8#64) dq (bytes.drop (off + 8)))) ⊢
      ptsTo base dq bytes := by
    conv => rhs; rw [hdecomp]
    rw [ptsTo_append hLen1, htake_len, ptsTo_append hLen2, hmid_len, hSlice]
    change ptsTo (base + BitVec.ofNat 64 off) dq (Arm64.leBytes64 v) ∗ _ ⊢ _
    sep_perm
  refine Entails.trans (sepConj_mono_left _ hSplit) ?_
  refine Entails.trans (by sep_perm) ?_
  refine wpOps_load_u64_erased envCtx cfg ab onExit addrVar rest env k _
    (base + BitVec.ofNat 64 off) dq v hAddr ?_
  refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ hMerge) hRest)

private theorem bv32_msb_eq_and_signbit (x : BitVec 32) :
    ((BitVec.zeroExtend 64 x &&& 0x0000000080000000#64) == 0#64) = !x.msb := by
  have hbit : ((BitVec.zeroExtend 64 x &&& 0x0000000080000000#64) == 0#64) =
      !(BitVec.zeroExtend 64 x).getLsbD 31 := by
    cases hb : (BitVec.zeroExtend 64 x).getLsbD 31
    · have hz : (BitVec.zeroExtend 64 x &&& 0x0000000080000000#64) = 0#64 := by
        ext i hi
        simp only [BitVec.getElem_and, BitVec.getElem_zero]
        by_cases h31 : i = 31
        · subst h31
          have : (BitVec.zeroExtend 64 x)[31] = false := by
            rw [← BitVec.getLsbD_eq_getElem]; exact hb
          simp [this]
        · have hmask : (0x0000000080000000#64 : BitVec 64)[i] = false := by
            revert i hi h31; decide
          simp [hmask]
      simp [hz]
    · have hnz : (BitVec.zeroExtend 64 x &&& 0x0000000080000000#64) ≠ 0#64 := by
        intro hc
        have h31 := congrArg (fun v : BitVec 64 => v.getLsbD 31) hc
        simp only [BitVec.getLsbD_and, hb, Bool.true_and] at h31
        exact absurd h31 (by decide)
      simp [beq_false_of_ne hnz]
  rw [hbit, BitVec.msb_eq_getLsbD_last, BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth]
  simp

private theorem packLemireResult_eq (r : BitVec 64 × BitVec 32) :
    r.1 ||| (BitVec.zeroExtend 64 r.2 <<< 52) = packLemireResult r := by
  unfold packLemireResult; exact BitVec.or_comm _ _

private theorem optionNumberAt_unfold_some (ptr : BitVec 64) (num : PureNumber) :
    OptionNumberAt ptr (some num) =
      (ptsToU64 ptr .full num.exponent ∗
       ptsToU64 (ptr + 8#64) .full num.mantissa ∗
       ptsToU8 (ptr + 16#64) .full 0#8 ∗
       ptsToU8 (ptr + 17#64) .full (if num.manyDigits then 1#8 else 0#8) ∗
       ptsToUninit (ptr + 18#64) 6) := by
  simp only [OptionNumberAt]

private theorem trunc32_zext64 (x : BitVec 32) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 x) = x := by
  ext i hi; simp [BitVec.truncate_eq_setWidth]

/-! ## 2. Eisel-Lemire Path (`B18`–`B22`, `B28`–`B29`) -/

private theorem ffs_blk18_wp
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → SepProp)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (outPtr uPtr shiftTabAddr : BitVec 64) (dq : Dfrac)
    (uBs : List (BitVec 8)) (shiftBytes : List (BitVec 8))
    (num : PureNumber) (b0 : BitVec 8) (isNeg : Bool) (R : SepProp)
    (hCompFloat : envCtx.calls 1 (ccId_gpr 2 2) computeFloatV4Spec)
    (hParseDec : envCtx.calls 2 (ccId_sret 2) (parseDecimalSeqFromOptNumV4Spec (ab 0) uPtr dq uBs (some num)))
    (hRightShift : ∀ ds sh, envCtx.calls 3 (ccId_gpr 2 0) (decRightShiftV4Spec (ab 0) ds sh))
    (hLeftShift : ∀ ds sh, envCtx.calls 4 (ccId_gpr 2 0) (decLeftShiftV4Spec (ab 0) ds sh))
    (hRound : ∀ ds, envCtx.calls 5 (ccId_gpr 1 1) (decRoundV4Spec (ab 0) ds))
    (hShiftSym : envCtx.symAddr 13 = shiftTabAddr)
    (hShiftLen : shiftBytes.length = 19)
    (hShiftGet : ∀ k, k < 19 → shiftBytes.getD k 0#8 = shiftTable k)
    (huLen : uBs.length < 2 ^ 62) (huVa : uPtr.toNat + uBs.length ≤ 2 ^ 64)
    (habVa : (ab 0).toNat + 784 ≤ 2 ^ 64)
    (hisNeg : (BitVec.zeroExtend 32 b0 == 45#32) = isNeg)
    (hPostOpt :
      let r := pureComputeFloat num.exponent.toInt num.mantissa.toNat
      let rawBits :=
        if num.manyDigits && !r.2.msb then
          let r2 := pureComputeFloat num.exponent.toInt (num.mantissa + 1#64).toNat
          if r == r2 then packLemireResult r
          else pureDecimalToF64 (pureParseDecimalSeq uBs)
        else if !r.2.msb then packLemireResult r
        else pureDecimalToF64 (pureParseDecimalSeq uBs)
      let finalBits := if isNeg then PureFp.fpNeg64 rawBits else rawBits
      (ptsTo outPtr .full [0#8] ∗ ptsToUninit (outPtr + 1#64) 7 ∗
       ptsToU64 (outPtr + 8#64) .full finalBits ∗
       OptionNumberAt (ab 0) (some num) ∗ ptsToUninit (ab 0 + 24#64) 760 ∗
       ptsTo uPtr dq uBs ∗ ptsTo shiftTabAddr .discarded shiftBytes ∗ R) ⊢ post [])
    (hPostDec : ∀ dsFinal : PureDecSeq,
      let r := pureComputeFloat num.exponent.toInt num.mantissa.toNat
      let rawBits :=
        if num.manyDigits && !r.2.msb then
          let r2 := pureComputeFloat num.exponent.toInt (num.mantissa + 1#64).toNat
          if r == r2 then packLemireResult r
          else pureDecimalToF64 (pureParseDecimalSeq uBs)
        else if !r.2.msb then packLemireResult r
        else pureDecimalToF64 (pureParseDecimalSeq uBs)
      let finalBits := if isNeg then PureFp.fpNeg64 rawBits else rawBits
      (ptsTo outPtr .full [0#8] ∗ ptsToUninit (outPtr + 1#64) 7 ∗
       ptsToU64 (outPtr + 8#64) .full finalBits ∗ DecimalSeqAt (ab 0) .full dsFinal ∗
       ptsTo uPtr dq uBs ∗ ptsTo shiftTabAddr .discarded shiftBytes ∗ R) ⊢ post []) :
    (ptsToUninit outPtr 16 ∗ OptionNumberAt (ab 0) (some num) ∗ ptsToUninit (ab 0 + 24#64) 760 ∗
     ptsTo uPtr dq uBs ∗ ptsTo shiftTabAddr .discarded shiftBytes ∗ R) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg f64FromStr_l2 ab post tailPost onExit 18
        [.int .w64 outPtr, .int .w64 uPtr, .int .w64 (BitVec.ofNat 64 uBs.length),
         .int .w64 num.exponent, .int .w64 num.mantissa, .int .w64 (BitVec.zeroExtend 64 b0),
         .int .w64 (BitVec.zeroExtend 64 (if num.manyDigits then 1#8 else 0#8))] := by
  let r := pureComputeFloat num.exponent.toInt num.mantissa.toNat
  refine wpBlockTerm_enter envCtx cfg f64FromStr_l2 ab post tailPost onExit 18 _ _ _ _ rfl _ ?_
  refine wpOps_skipPure_direct rfl ?_; v4_eval
  -- Call compute_float(num.exponent, num.mantissa)
  refine Entails.trans ?_
    (wpOps_cons_call_erased envCtx cfg ab onExit 1 12 [2, 0] _ _ _
      computeFloatV4Spec
      (ptsToUninit outPtr 16 ∗ OptionNumberAt (ab 0) (some num) ∗ ptsToUninit (ab 0 + 24#64) 760 ∗
       ptsTo uPtr dq uBs ∗ ptsTo shiftTabAddr .discarded shiftBytes ∗ R)
      hCompFloat ?_)
  · dsimp only [computeFloatV4Spec]; v4_eval
    refine Entails.trans (by sep_perm : _ ⊢ emp ∗ _) ?_
    exact sepConj_mono_left _ (pure_intro ⟨num.exponent, num.mantissa, by simp [BitVec.zero_or]⟩)
  intro rets1
  dsimp only [computeFloatV4Spec]
  rw [sepConj_comm]
  refine pure_sepConj_elim_left fun hrets1 => ?_
  have hr1 := hrets1 num.exponent num.mantissa (by v4_eval; simp [BitVec.zero_or])
  subst hr1
  refine wpOps_skipPure_direct rfl ?_
  apply wpOps_nil_erased; apply wpTerm_condBr_erased
  v4_eval; simp only [List.cons_append, List.nil_append]; v4_eval
  rw [BitVec.zero_or, trunc32_zext64]
  -- Shared Block 28 handler (used when !manyDigits OR when manyDigits && r.2.msb)
  have hBlk28 :
      (num.manyDigits = false ∨ r.2.msb = true) →
      (ptsToUninit outPtr 16 ∗ OptionNumberAt (ab 0) (some num) ∗ ptsToUninit (ab 0 + 24#64) 760 ∗
       ptsTo uPtr dq uBs ∗ ptsTo shiftTabAddr .discarded shiftBytes ∗ R) ⊢
        wpBlockTerm arm64V4Arch .erased envCtx cfg f64FromStr_l2 ab post tailPost onExit 28
          [.int .w64 outPtr, .int .w64 uPtr, .int .w64 (BitVec.ofNat 64 uBs.length),
           .int .w64 r.1, .int .w64 (BitVec.zeroExtend 64 r.2),
           .int .w64 (BitVec.zeroExtend 64 b0)] := by
    intro hnot_sand
    have hsand_false : (num.manyDigits && !r.2.msb) = false := by
      rcases hnot_sand with hf | ht
      · rw [hf, Bool.false_and]
      · rw [ht]; simp
    refine wpBlockTerm_enter envCtx cfg f64FromStr_l2 ab post tailPost onExit 28 _ _ _ _ rfl _ ?_
    refine wpOps_skipPure_direct rfl ?_
    apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
    rw [bv32_msb_eq_and_signbit]
    cases hmsb : r.2.msb
    · simp only [Bool.not_false, ↓reduceIte]
      refine ffs_blk38_wp envCtx cfg ab post tailPost onExit outPtr b0 r.1
        (BitVec.zeroExtend 64 r.2) isNeg
        (OptionNumberAt (ab 0) (some num) ∗ ptsToUninit (ab 0 + 24#64) 760 ∗
         ptsTo uPtr dq uBs ∗ ptsTo shiftTabAddr .discarded shiftBytes ∗ R) hisNeg ?_
      have hp := hPostOpt
      dsimp only [r] at hsand_false hmsb
      dsimp only at hp ⊢
      rw [hsand_false] at hp
      simp only [hmsb, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at hp
      rw [packLemireResult_eq]
      exact hp
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      -- Block 29 -> Block 34
      refine wpBlockTerm_enter envCtx cfg f64FromStr_l2 ab post tailPost onExit 29 _ _ _ _ rfl _ ?_
      apply wpOps_nil_erased; apply wpTerm_br_erased; v4_eval
      refine ffs_blk34_wp envCtx cfg ab post tailPost onExit outPtr uPtr shiftTabAddr dq uBs
        shiftBytes num b0 isNeg R hParseDec hRightShift hLeftShift hRound
        hShiftSym hShiftLen hShiftGet huLen huVa habVa hisNeg ?_
      intro dsFinal
      have hp := hPostDec dsFinal
      dsimp only [r] at hsand_false hmsb
      dsimp only at hp ⊢
      rw [hsand_false] at hp
      simp only [hmsb, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hp
      exact hp
  have hmd_eq : ((BitVec.zeroExtend 64 (if num.manyDigits then 1#8 else 0#8) &&& 1#64) == 0#64) =
      !num.manyDigits := by
    cases num.manyDigits <;> decide
  rw [hmd_eq]
  cases hmd : num.manyDigits
  · simp only [Bool.not_false, ↓reduceIte]
    exact hBlk28 (Or.inl hmd)
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    -- Block 19: check (zext64 r.2 &&& 0x80000000) != 0
    refine wpBlockTerm_enter envCtx cfg f64FromStr_l2 ab post tailPost onExit 19 _ _ _ _ rfl _ ?_
    refine wpOps_skipPure_direct rfl ?_
    apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
    have hmsb_ne : ((BitVec.zeroExtend 64 r.2 &&& 0x0000000080000000#64) != 0#64) = r.2.msb := by
      have h := bv32_msb_eq_and_signbit r.2
      rw [bne]
      rw [h, Bool.not_not]
    rw [hmsb_ne]
    cases hmsb : r.2.msb
    · simp only [Bool.false_eq_true, ↓reduceIte]
      -- Block 20: call compute_float(num.exponent, num.mantissa + 1)
      let r2 := pureComputeFloat num.exponent.toInt (num.mantissa + 1#64).toNat
      refine wpBlockTerm_enter envCtx cfg f64FromStr_l2 ab post tailPost onExit 20 _ _ _ _ rfl _ ?_
      refine wpOps_skipPure_direct rfl ?_; v4_eval
      refine Entails.trans ?_
        (wpOps_cons_call_erased envCtx cfg ab onExit 1 12 [0, 2] _ _ _
          computeFloatV4Spec
          (ptsToUninit outPtr 16 ∗ OptionNumberAt (ab 0) (some num) ∗ ptsToUninit (ab 0 + 24#64) 760 ∗
           ptsTo uPtr dq uBs ∗ ptsTo shiftTabAddr .discarded shiftBytes ∗ R)
          hCompFloat ?_)
      · dsimp only [computeFloatV4Spec]; v4_eval
        refine Entails.trans (by sep_perm : _ ⊢ emp ∗ _) ?_
        exact sepConj_mono_left _ (pure_intro ⟨num.exponent, num.mantissa + 1#64, by simp [BitVec.zero_or]⟩)
      intro rets2
      dsimp only [computeFloatV4Spec]
      rw [sepConj_comm]
      refine pure_sepConj_elim_left fun hrets2 => ?_
      have hr2 := hrets2 num.exponent (num.mantissa + 1#64) (by v4_eval; simp [BitVec.zero_or])
      subst hr2
      refine wpOps_skipPure_direct rfl ?_
      apply wpOps_nil_erased; apply wpTerm_condBr_erased
      v4_eval; simp only [List.cons_append, List.nil_append]; v4_eval
      dsimp only [r] at hmsb
      by_cases h1 : (pureComputeFloat num.exponent.toInt num.mantissa.toNat).1 =
          (pureComputeFloat num.exponent.toInt (num.mantissa + 1#64).toNat).1
      · simp only [h1, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        -- Block 21: check trunc32 (zext64 r.2) == trunc32 (zext64 r2.2)
        refine wpBlockTerm_enter envCtx cfg f64FromStr_l2 ab post tailPost onExit 21 _ _ _ _ rfl _ ?_
        refine wpOps_skipPure_direct rfl ?_
        apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
        rw [trunc32_zext64, trunc32_zext64]
        by_cases h2 : (pureComputeFloat num.exponent.toInt num.mantissa.toNat).2 =
            (pureComputeFloat num.exponent.toInt (num.mantissa + 1#64).toNat).2
        · simp only [h2, beq_self_eq_true, ↓reduceIte]
          have hreq : (r == r2) = true := by
            have : r = r2 := Prod.ext h1 h2
            simp [this]
          refine ffs_blk38_wp envCtx cfg ab post tailPost onExit outPtr b0 r2.1
            (BitVec.zeroExtend 64 r2.2) isNeg
            (OptionNumberAt (ab 0) (some num) ∗ ptsToUninit (ab 0 + 24#64) 760 ∗
             ptsTo uPtr dq uBs ∗ ptsTo shiftTabAddr .discarded shiftBytes ∗ R) hisNeg ?_
          have hp := hPostOpt
          dsimp only at hp ⊢
          simp only [hmd, hmsb, Bool.not_false, Bool.and_self, ↓reduceIte] at hp
          rw [show (pureComputeFloat num.exponent.toInt num.mantissa.toNat ==
              pureComputeFloat num.exponent.toInt (num.mantissa + 1#64).toNat) = true from hreq] at hp
          simp only [↓reduceIte] at hp
          rw [show r2.1 = r.1 from h1.symm, show r2.2 = r.2 from h2.symm, packLemireResult_eq]
          exact hp
        · simp only [beq_false_of_ne h2, Bool.false_eq_true, ↓reduceIte]
          have hrne : (r == r2) = false := by
            apply beq_false_of_ne; intro hc; exact h2 (congrArg Prod.snd hc)
          -- Block 22 -> Block 34
          refine wpBlockTerm_enter envCtx cfg f64FromStr_l2 ab post tailPost onExit 22 _ _ _ _ rfl _ ?_
          apply wpOps_nil_erased; apply wpTerm_br_erased; v4_eval
          refine ffs_blk34_wp envCtx cfg ab post tailPost onExit outPtr uPtr shiftTabAddr dq uBs
            shiftBytes num b0 isNeg R hParseDec hRightShift hLeftShift hRound
            hShiftSym hShiftLen hShiftGet huLen huVa habVa hisNeg ?_
          intro dsFinal
          have hp := hPostDec dsFinal
          dsimp only at hp ⊢
          simp only [hmd, hmsb, Bool.not_false, Bool.and_self, ↓reduceIte] at hp
          rw [show (pureComputeFloat num.exponent.toInt num.mantissa.toNat ==
              pureComputeFloat num.exponent.toInt (num.mantissa + 1#64).toNat) = false from hrne] at hp
          simp only [Bool.false_eq_true, ↓reduceIte] at hp
          exact hp
      · simp only [bne_iff_ne.mpr h1, ↓reduceIte]
        have hrne : (r == r2) = false := by
          apply beq_false_of_ne; intro hc; exact h1 (congrArg Prod.fst hc)
        refine ffs_blk34_wp envCtx cfg ab post tailPost onExit outPtr uPtr shiftTabAddr dq uBs
          shiftBytes num b0 isNeg R hParseDec hRightShift hLeftShift hRound
          hShiftSym hShiftLen hShiftGet huLen huVa habVa hisNeg ?_
        intro dsFinal
        have hp := hPostDec dsFinal
        dsimp only at hp ⊢
        simp only [hmd, hmsb, Bool.not_false, Bool.and_self, ↓reduceIte] at hp
        rw [show (pureComputeFloat num.exponent.toInt num.mantissa.toNat ==
            pureComputeFloat num.exponent.toInt (num.mantissa + 1#64).toNat) = false from hrne] at hp
        simp only [Bool.false_eq_true, ↓reduceIte] at hp
        exact hp
    · simp only [↓reduceIte]
      exact hBlk28 (Or.inr hmsb)

/-! ## 3. Clinger Fast Path (`B11`–`B16`, `B30`–`B33`, `B42`) -/

private theorem ffs_blk11_wp
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → SepProp)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (outPtr uPtr pow10F64Addr intPow10Addr oneE22Addr shiftTabAddr : BitVec 64) (dq : Dfrac)
    (uBs pow10F64Bytes intPow10Bytes shiftBytes : List (BitVec 8))
    (num : PureNumber) (b0 : BitVec 8) (isNeg : Bool) (R : SepProp)
    (hCompFloat : envCtx.calls 1 (ccId_gpr 2 2) computeFloatV4Spec)
    (hParseDec : envCtx.calls 2 (ccId_sret 2) (parseDecimalSeqFromOptNumV4Spec (ab 0) uPtr dq uBs (some num)))
    (hRightShift : ∀ ds sh, envCtx.calls 3 (ccId_gpr 2 0) (decRightShiftV4Spec (ab 0) ds sh))
    (hLeftShift : ∀ ds sh, envCtx.calls 4 (ccId_gpr 2 0) (decLeftShiftV4Spec (ab 0) ds sh))
    (hRound : ∀ ds, envCtx.calls 5 (ccId_gpr 1 1) (decRoundV4Spec (ab 0) ds))
    (hPow10Sym : envCtx.symAddr 10 = pow10F64Addr)
    (hIntPow10Sym : envCtx.symAddr 11 = intPow10Addr)
    (hOneE22Sym : envCtx.symAddr 12 = oneE22Addr)
    (hShiftSym : envCtx.symAddr 13 = shiftTabAddr)
    (hPow10Len : pow10F64Bytes.length = 184)
    (hPow10Va : pow10F64Addr.toNat + 184 ≤ 2 ^ 64)
    (hPow10Slice : ∀ k, k < 23 → (pow10F64Bytes.drop (8 * k)).take 8 = Arm64.leBytes64 (pow10F64 k))
    (hIntPow10Len : intPow10Bytes.length = 128)
    (hIntPow10Va : intPow10Addr.toNat + 128 ≤ 2 ^ 64)
    (hIntPow10Slice : ∀ k, k < 16 → (intPow10Bytes.drop (8 * k)).take 8 = Arm64.leBytes64 (intPow10 k))
    (hShiftLen : shiftBytes.length = 19)
    (hShiftGet : ∀ k, k < 19 → shiftBytes.getD k 0#8 = shiftTable k)
    (huLen : uBs.length < 2 ^ 62) (huVa : uPtr.toNat + uBs.length ≤ 2 ^ 64)
    (habVa : (ab 0).toNat + 784 ≤ 2 ^ 64)
    (hisNeg : (BitVec.zeroExtend 32 b0 == 45#32) = isNeg)
    (hPostOpt :
      let rawBits := pureFloatParseFromNum uBs num
      let finalBits := if isNeg then PureFp.fpNeg64 rawBits else rawBits
      (ptsTo outPtr .full [0#8] ∗ ptsToUninit (outPtr + 1#64) 7 ∗
       ptsToU64 (outPtr + 8#64) .full finalBits ∗
       OptionNumberAt (ab 0) (some num) ∗ ptsToUninit (ab 0 + 24#64) 760 ∗
       ptsTo uPtr dq uBs ∗ ptsTo pow10F64Addr .discarded pow10F64Bytes ∗
       ptsTo intPow10Addr .discarded intPow10Bytes ∗ ptsToU64 oneE22Addr .discarded oneE22 ∗
       ptsTo shiftTabAddr .discarded shiftBytes ∗ R) ⊢ post [])
    (hPostDec : ∀ dsFinal : PureDecSeq,
      let rawBits := pureFloatParseFromNum uBs num
      let finalBits := if isNeg then PureFp.fpNeg64 rawBits else rawBits
      (ptsTo outPtr .full [0#8] ∗ ptsToUninit (outPtr + 1#64) 7 ∗
       ptsToU64 (outPtr + 8#64) .full finalBits ∗ DecimalSeqAt (ab 0) .full dsFinal ∗
       ptsTo uPtr dq uBs ∗ ptsTo pow10F64Addr .discarded pow10F64Bytes ∗
       ptsTo intPow10Addr .discarded intPow10Bytes ∗ ptsToU64 oneE22Addr .discarded oneE22 ∗
       ptsTo shiftTabAddr .discarded shiftBytes ∗ R) ⊢ post []) :
    (ptsToUninit outPtr 16 ∗ OptionNumberAt (ab 0) (some num) ∗ ptsToUninit (ab 0 + 24#64) 760 ∗
     ptsTo uPtr dq uBs ∗ ptsTo pow10F64Addr .discarded pow10F64Bytes ∗
     ptsTo intPow10Addr .discarded intPow10Bytes ∗ ptsToU64 oneE22Addr .discarded oneE22 ∗
     ptsTo shiftTabAddr .discarded shiftBytes ∗ R) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg f64FromStr_l2 ab post tailPost onExit 11
        [.int .w64 outPtr, .int .w64 uPtr, .int .w64 (BitVec.ofNat 64 uBs.length),
         .int .w64 (BitVec.zeroExtend 64 b0),
         .int .w64 (BitVec.zeroExtend 64 (if num.manyDigits then 1#8 else 0#8))] := by
  let Rro := ptsTo pow10F64Addr .discarded pow10F64Bytes ∗
    ptsTo intPow10Addr .discarded intPow10Bytes ∗ ptsToU64 oneE22Addr .discarded oneE22 ∗ R
  -- Helper: enter Block 18 when fast-path condition is false
  have hTo18 :
      ¬(-22 ≤ num.exponent.toInt ∧ num.exponent.toInt ≤ 37 ∧ num.mantissa.toNat ≤ 2 ^ 53 ∧ !num.manyDigits) →
      (ptsToUninit outPtr 16 ∗ OptionNumberAt (ab 0) (some num) ∗ ptsToUninit (ab 0 + 24#64) 760 ∗
       ptsTo uPtr dq uBs ∗ ptsTo pow10F64Addr .discarded pow10F64Bytes ∗
       ptsTo intPow10Addr .discarded intPow10Bytes ∗ ptsToU64 oneE22Addr .discarded oneE22 ∗
       ptsTo shiftTabAddr .discarded shiftBytes ∗ R) ⊢
        wpBlockTerm arm64V4Arch .erased envCtx cfg f64FromStr_l2 ab post tailPost onExit 18
          [.int .w64 outPtr, .int .w64 uPtr, .int .w64 (BitVec.ofNat 64 uBs.length),
           .int .w64 num.exponent, .int .w64 num.mantissa, .int .w64 (BitVec.zeroExtend 64 b0),
           .int .w64 (BitVec.zeroExtend 64 (if num.manyDigits then 1#8 else 0#8))] := by
    intro hnot_fast
    refine Entails.trans (by dsimp only [Rro]; sep_perm :
        _ ⊢ ptsToUninit outPtr 16 ∗ OptionNumberAt (ab 0) (some num) ∗ ptsToUninit (ab 0 + 24#64) 760 ∗
          ptsTo uPtr dq uBs ∗ ptsTo shiftTabAddr .discarded shiftBytes ∗ Rro) ?_
    refine ffs_blk18_wp envCtx cfg ab post tailPost onExit outPtr uPtr shiftTabAddr dq uBs
      shiftBytes num b0 isNeg Rro hCompFloat hParseDec hRightShift hLeftShift hRound
      hShiftSym hShiftLen hShiftGet huLen huVa habVa hisNeg ?_ ?_
    · have hp := hPostOpt
      dsimp only at hp ⊢
      unfold pureFloatParseFromNum at hp
      simp only [hnot_fast, ↓reduceIte] at hp
      exact Entails.trans (by dsimp only [Rro]; sep_perm) hp
    · intro dsFinal
      have hp := hPostDec dsFinal
      dsimp only at hp ⊢
      unfold pureFloatParseFromNum at hp
      simp only [hnot_fast, ↓reduceIte] at hp
      exact Entails.trans (by dsimp only [Rro]; sep_perm) hp
  -- Enter Block 11: load exp = *(ab 0) and mant = *(ab 0 + 8)
  refine wpBlockTerm_enter envCtx cfg f64FromStr_l2 ab post tailPost onExit 11 _ _ _ _ rfl _ ?_
  refine wpOps_skipPure_direct rfl ?_; v4_eval
  rw [optionNumberAt_unfold_some]
  refine Entails.trans (by sep_perm :
      _ ⊢ ptsToU64 (ab 0) .full num.exponent ∗
        (ptsToU64 (ab 0 + 8#64) .full num.mantissa ∗
         ptsToU8 (ab 0 + 16#64) .full 0#8 ∗
         ptsToU8 (ab 0 + 17#64) .full (if num.manyDigits then 1#8 else 0#8) ∗
         ptsToUninit (ab 0 + 18#64) 6 ∗
         ptsToUninit outPtr 16 ∗ ptsToUninit (ab 0 + 24#64) 760 ∗
         ptsTo uPtr dq uBs ∗ ptsTo pow10F64Addr .discarded pow10F64Bytes ∗
         ptsTo intPow10Addr .discarded intPow10Bytes ∗ ptsToU64 oneE22Addr .discarded oneE22 ∗
         ptsTo shiftTabAddr .discarded shiftBytes ∗ R)) ?_
  refine wpOps_load_u64_erased envCtx cfg ab onExit 0 _ _ _ _ (ab 0) .full num.exponent
    (by v4_eval; simp [BitVec.add_zero]) ?_
  refine wpOps_skipPure_direct rfl ?_; v4_eval
  refine Entails.trans (by sep_perm :
      _ ⊢ ptsToU64 (ab 0 + 8#64) .full num.mantissa ∗
        (ptsToU64 (ab 0) .full num.exponent ∗
         ptsToU8 (ab 0 + 16#64) .full 0#8 ∗
         ptsToU8 (ab 0 + 17#64) .full (if num.manyDigits then 1#8 else 0#8) ∗
         ptsToUninit (ab 0 + 18#64) 6 ∗
         ptsToUninit outPtr 16 ∗ ptsToUninit (ab 0 + 24#64) 760 ∗
         ptsTo uPtr dq uBs ∗ ptsTo pow10F64Addr .discarded pow10F64Bytes ∗
         ptsTo intPow10Addr .discarded intPow10Bytes ∗ ptsToU64 oneE22Addr .discarded oneE22 ∗
         ptsTo shiftTabAddr .discarded shiftBytes ∗ R)) ?_
  refine wpOps_load_u64_erased envCtx cfg ab onExit 0 _ _ _ _ (ab 0 + 8#64) .full num.mantissa
    (by v4_eval; simp [BitVec.add_zero]) ?_
  refine wpOps_skipPure_direct rfl ?_
  apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
  -- Re-pack OptionNumberAt (ab 0) (some num)
  refine Entails.trans (by
      rw [optionNumberAt_unfold_some]; sep_perm :
      _ ⊢ ptsToUninit outPtr 16 ∗ OptionNumberAt (ab 0) (some num) ∗ ptsToUninit (ab 0 + 24#64) 760 ∗
        ptsTo uPtr dq uBs ∗ ptsTo pow10F64Addr .discarded pow10F64Bytes ∗
        ptsTo intPow10Addr .discarded intPow10Bytes ∗ ptsToU64 oneE22Addr .discarded oneE22 ∗
        ptsTo shiftTabAddr .discarded shiftBytes ∗ R) ?_
  have hcond11 : decide (2 ^ 64 ≤ (num.exponent - 0x26#64).toNat + (0x3c#64 : BitVec 64).toNat) =
      decide (-22 ≤ num.exponent.toInt ∧ num.exponent.toInt ≤ 37) := by
    have hiff := exp_sub38_add60_lt_iff num.exponent
    change decide (18446744073709551616 ≤ (num.exponent - 38#64).toNat + 60) =
      decide (-22 ≤ num.exponent.toInt ∧ num.exponent.toInt ≤ 37)
    by_cases h : -22 ≤ num.exponent.toInt ∧ num.exponent.toInt ≤ 37
    · simp only [h]
      exact decide_eq_true (by have : ¬((num.exponent - 38#64).toNat + 60 < 18446744073709551616) := fun hlt => hiff.mp hlt h; omega)
    · simp only [h, decide_false]
      exact decide_eq_false (by have := hiff.mpr h; omega)
  change _ ⊢ if decide (2 ^ 64 ≤ (num.exponent - 0x26#64).toNat + (0x3c#64 : BitVec 64).toNat) = true then _ else _
  rw [hcond11]
  by_cases hexp_rng : -22 ≤ num.exponent.toInt ∧ num.exponent.toInt ≤ 37
  · simp only [hexp_rng]
    -- Block 12: check mant > 2^53
    refine wpBlockTerm_enter envCtx cfg f64FromStr_l2 ab post tailPost onExit 12 _ _ _ _ rfl _ ?_
    refine wpOps_skipPure_direct rfl ?_
    apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
    have hgt53 : BitVec.ult 0x0020000000000000#64 num.mantissa = decide (¬(num.mantissa.toNat ≤ 2 ^ 53)) := by
      rw [BitVec.ult]
      change decide (2 ^ 53 < num.mantissa.toNat) = decide (¬(num.mantissa.toNat ≤ 2 ^ 53))
      by_cases h : num.mantissa.toNat ≤ 2 ^ 53 <;> simp [h] <;> omega
    rw [hgt53]
    by_cases hmant : num.mantissa.toNat ≤ 2 ^ 53
    · simp only [hmant, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
      -- Block 13: check manyDigits != 0
      refine wpBlockTerm_enter envCtx cfg f64FromStr_l2 ab post tailPost onExit 13 _ _ _ _ rfl _ ?_
      refine wpOps_skipPure_direct rfl ?_
      apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
      have hmd_ne : ((BitVec.zeroExtend 64 (if num.manyDigits then 1#8 else 0#8) &&& 1#64) != 0#64) =
          num.manyDigits := by
        cases num.manyDigits <;> decide
      rw [hmd_ne]
      cases hmd : num.manyDigits
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hfast : -22 ≤ num.exponent.toInt ∧ num.exponent.toInt ≤ 37 ∧ num.mantissa.toNat ≤ 2 ^ 53 ∧ !num.manyDigits :=
          ⟨hexp_rng.1, hexp_rng.2, hmant, by simp [hmd]⟩
        -- Block 14: check exp >s 22
        refine wpBlockTerm_enter envCtx cfg f64FromStr_l2 ab post tailPost onExit 14 _ _ _ _ rfl _ ?_
        refine wpOps_skipPure_direct rfl ?_
        apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
        have hsgt22 : BitVec.slt 0x0000000000000016#64 num.exponent = decide (¬(num.exponent.toInt ≤ 22)) := by
          rw [BitVec.slt_eq_decide]
          change decide (22 < num.exponent.toInt) = decide (¬(num.exponent.toInt ≤ 22))
          by_cases h : num.exponent.toInt ≤ 22 <;> simp [h] <;> omega
        rw [hsgt22]
        by_cases hle22 : num.exponent.toInt ≤ 22
        · simp only [hle22, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
          -- Block 15: ucvtf d0, mant; pow10 = symAddr 10; check exp < 0
          refine wpBlockTerm_enter envCtx cfg f64FromStr_l2 ab post tailPost onExit 15 _ _ _ _ rfl _ ?_
          refine wpOps_ucvtfF64U64_erased envCtx cfg ab onExit 1 _ _ _ _ num.mantissa rfl ?_
          refine wpOps_skipPure_direct rfl ?_
          apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
          rw [hPow10Sym]
          have hsign64 : ((num.exponent &&& 0x8000000000000000#64) != 0#64) =
              decide (num.exponent.toInt < 0) := by
            have hmsb : ((num.exponent &&& 0x8000000000000000#64) != 0#64) = num.exponent.msb := by
              cases hb : num.exponent.msb
              · have hz : (num.exponent &&& 0x8000000000000000#64) = 0#64 := by
                  ext i hi; simp only [BitVec.getElem_and, BitVec.getElem_zero]
                  by_cases h63 : i = 63
                  · subst h63; rw [BitVec.msb_eq_getLsbD_last] at hb
                    have : num.exponent[63] = false := by rw [← BitVec.getLsbD_eq_getElem]; exact hb
                    simp [this]
                  · have hmask : (0x8000000000000000#64 : BitVec 64)[i] = false := by
                      revert i hi h63; decide
                    simp [hmask]
                simp [hz]
              · have hnz : (num.exponent &&& 0x8000000000000000#64) ≠ 0#64 := by
                  intro hc; have h63 := congrArg (fun v : BitVec 64 => v.getLsbD 63) hc
                  rw [BitVec.msb_eq_getLsbD_last] at hb
                  simp only [BitVec.getLsbD_and, hb, Bool.true_and] at h63
                  exact absurd h63 (by decide)
                simp [bne_iff_ne.mpr hnz]
            rw [hmsb, BitVec.msb_eq_toInt]
          rw [hsign64]
          by_cases hneg : num.exponent.toInt < 0
          · simp only [hneg, decide_true, ↓reduceIte]
            -- Block 42: fdiv by pow10F64 (-exp).toNat
            let k := (-num.exponent.toInt).toNat
            have hk : k < 23 := by dsimp [k]; omega
            refine wpBlockTerm_enter envCtx cfg f64FromStr_l2 ab post tailPost onExit 42 _ _ _ _ rfl _ ?_
            refine wpOps_skipPure_direct rfl ?_; v4_eval
            have hAddr42 : pow10F64Addr + BitVec.ofInt 64 0 - (num.exponent <<< ((3#64 : BitVec 64).toNat % 64)) =
                pow10F64Addr + BitVec.ofNat 64 (8 * k) := by
              rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero,
                  show ((3#64 : BitVec 64).toNat % 64) = 3 from rfl, BitVec.sub_eq_add_neg]
              congr 1
              have hne_toInt : num.exponent.toInt = -(k : Int) := by dsimp [k]; omega
              have hne_bv : num.exponent = -(BitVec.ofNat 64 k) := by
                apply BitVec.eq_of_toInt_eq
                have hkI : (BitVec.ofNat 64 k).toInt = (k : Int) := by
                  rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat,
                      Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)]
                  simp [show 2 * k < 2 ^ 64 by omega]
                have hne_min : BitVec.ofNat 64 k ≠ BitVec.intMin 64 := by
                  intro h; have := congrArg BitVec.toInt h
                  rw [hkI, show (BitVec.intMin 64).toInt = -9223372036854775808 from rfl] at this
                  omega
                rw [BitVec.toInt_neg_of_ne_intMin hne_min, hkI, hne_toInt]
              rw [hne_bv]
              have hsh : ((-(BitVec.ofNat 64 k)) <<< 3) = -(BitVec.ofNat 64 (8 * k)) := by
                apply BitVec.eq_of_toNat_eq
                rw [BitVec.toNat_shiftLeft, BitVec.toNat_neg, BitVec.toNat_neg,
                    BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                    Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
                    Nat.mod_eq_of_lt (by omega : 8 * k < 2 ^ 64)]
                have hk0 : 0 < k := by dsimp [k]; omega
                rw [Nat.mod_eq_of_lt (by omega : 2 ^ 64 - k < 2 ^ 64),
                    Nat.mod_eq_of_lt (by omega : 2 ^ 64 - 8 * k < 2 ^ 64)]
                have : (2 ^ 64 - k) <<< 3 = (2 ^ 64 - 8 * k) + 7 * 2 ^ 64 := by
                  rw [Nat.shiftLeft_eq]; omega
                rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega : 2 ^ 64 - 8 * k < 2 ^ 64)]
              rw [hsh, BitVec.neg_neg]
            refine Entails.trans (by sep_perm :
                _ ⊢ ptsTo pow10F64Addr .discarded pow10F64Bytes ∗
                  (ptsToUninit outPtr 16 ∗ OptionNumberAt (ab 0) (some num) ∗
                   ptsToUninit (ab 0 + 24#64) 760 ∗ ptsTo uPtr dq uBs ∗
                   ptsTo intPow10Addr .discarded intPow10Bytes ∗ ptsToU64 oneE22Addr .discarded oneE22 ∗
                   ptsTo shiftTabAddr .discarded shiftBytes ∗ R)) ?_
            refine wpOps_load_u64_slice_erased envCtx cfg ab onExit 0 _ _ _ _ pow10F64Addr .discarded
              pow10F64Bytes (8 * k) (pow10F64 k) (by v4_eval; exact hAddr42) (by omega)
              (by rw [hPow10Len]; exact hPow10Va) (hPow10Slice k hk) ?_
            refine wpOps_cons_scalarToV128_erased (w := .w64) rfl ?_
            refine wpOps_fdivF64_erased envCtx cfg ab onExit 5 0 _ _ _ _
              (PureFp.evalIntToFp64_64 true num.mantissa) (pow10F64 k) rfl ?_
            apply wpOps_nil_erased; apply wpTerm_br_erased; v4_eval
            refine Entails.trans (by sep_perm :
                _ ⊢ ptsToUninit outPtr 16 ∗
                  (OptionNumberAt (ab 0) (some num) ∗ ptsToUninit (ab 0 + 24#64) 760 ∗
                   ptsTo uPtr dq uBs ∗ ptsTo pow10F64Addr .discarded pow10F64Bytes ∗
                   ptsTo intPow10Addr .discarded intPow10Bytes ∗ ptsToU64 oneE22Addr .discarded oneE22 ∗
                   ptsTo shiftTabAddr .discarded shiftBytes ∗ R)) ?_
            refine ffs_blk40_wp envCtx cfg ab post tailPost onExit outPtr b0
              (PureFp.fpDiv64 (PureFp.evalIntToFp64_64 true num.mantissa) (pow10F64 k)) isNeg _ hisNeg ?_
            have hp := hPostOpt
            dsimp only at hp ⊢
            unfold pureFloatParseFromNum at hp
            simp only [hfast, hle22, hneg, ↓reduceIte] at hp
            exact hp
          · simp only [hneg, decide_false, Bool.false_eq_true, ↓reduceIte]
            -- Block 16: fmul by pow10F64 exp.toNat
            let k := num.exponent.toInt.toNat
            have hk : k < 23 := by dsimp [k]; omega
            refine wpBlockTerm_enter envCtx cfg f64FromStr_l2 ab post tailPost onExit 16 _ _ _ _ rfl _ ?_
            refine wpOps_skipPure_direct rfl ?_; v4_eval
            have hAddr16 : pow10F64Addr + BitVec.ofInt 64 0 + (num.exponent <<< ((3#64 : BitVec 64).toNat % 64)) =
                pow10F64Addr + BitVec.ofNat 64 (8 * k) := by
              rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero,
                  show ((3#64 : BitVec 64).toNat % 64) = 3 from rfl]
              congr 1; apply BitVec.eq_of_toNat_eq
              have hmsb : num.exponent.msb = false := by
                rw [BitVec.msb_eq_toInt]; exact decide_eq_false hneg
              have hnat : num.exponent.toNat = k := by
                have h := BitVec.toInt_eq_toNat_of_msb hmsb
                dsimp [k]; omega
              rw [BitVec.toNat_shiftLeft, hnat, Nat.shiftLeft_eq, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (by omega : k * 2 ^ 3 < 2 ^ 64),
                  Nat.mod_eq_of_lt (by omega : 8 * k < 2 ^ 64)]
              omega
            refine Entails.trans (by sep_perm :
                _ ⊢ ptsTo pow10F64Addr .discarded pow10F64Bytes ∗
                  (ptsToUninit outPtr 16 ∗ OptionNumberAt (ab 0) (some num) ∗
                   ptsToUninit (ab 0 + 24#64) 760 ∗ ptsTo uPtr dq uBs ∗
                   ptsTo intPow10Addr .discarded intPow10Bytes ∗ ptsToU64 oneE22Addr .discarded oneE22 ∗
                   ptsTo shiftTabAddr .discarded shiftBytes ∗ R)) ?_
            refine wpOps_load_u64_slice_erased envCtx cfg ab onExit 0 _ _ _ _ pow10F64Addr .discarded
              pow10F64Bytes (8 * k) (pow10F64 k) (by v4_eval; exact hAddr16) (by omega)
              (by rw [hPow10Len]; exact hPow10Va) (hPow10Slice k hk) ?_
            refine wpOps_cons_scalarToV128_erased (w := .w64) rfl ?_
            refine wpOps_fmulF64_erased envCtx cfg ab onExit 0 5 _ _ _ _
              (pow10F64 k) (PureFp.evalIntToFp64_64 true num.mantissa) rfl ?_
            apply wpOps_nil_erased; apply wpTerm_br_erased; v4_eval
            refine Entails.trans (by sep_perm :
                _ ⊢ ptsToUninit outPtr 16 ∗
                  (OptionNumberAt (ab 0) (some num) ∗ ptsToUninit (ab 0 + 24#64) 760 ∗
                   ptsTo uPtr dq uBs ∗ ptsTo pow10F64Addr .discarded pow10F64Bytes ∗
                   ptsTo intPow10Addr .discarded intPow10Bytes ∗ ptsToU64 oneE22Addr .discarded oneE22 ∗
                   ptsTo shiftTabAddr .discarded shiftBytes ∗ R)) ?_
            refine ffs_blk40_wp envCtx cfg ab post tailPost onExit outPtr b0
              (PureFp.fpMul64 (pow10F64 k) (PureFp.evalIntToFp64_64 true num.mantissa)) isNeg _ hisNeg ?_
            have hp := hPostOpt
            dsimp only at hp ⊢
            unfold pureFloatParseFromNum at hp
            simp only [hfast, hle22, hneg, ↓reduceIte] at hp
            exact hp
        · simp only [hle22, not_false_eq_true, decide_true, ↓reduceIte]
          -- Block 30: exp ∈ [23, 37], load intPow10 (exp - 22), umulh, check overflow
          let k := (num.exponent.toInt - 22).toNat
          have hk : k < 16 := by dsimp [k]; omega
          let prodNat := num.mantissa.toNat * (intPow10 k).toNat
          -- Shared Block 33 handler (when prodNat > 2^53)
          have hBlk33 :
              ¬(prodNat ≤ 2 ^ 53) →
              (ptsToUninit outPtr 16 ∗ OptionNumberAt (ab 0) (some num) ∗ ptsToUninit (ab 0 + 24#64) 760 ∗
               ptsTo uPtr dq uBs ∗ ptsTo pow10F64Addr .discarded pow10F64Bytes ∗
               ptsTo intPow10Addr .discarded intPow10Bytes ∗ ptsToU64 oneE22Addr .discarded oneE22 ∗
               ptsTo shiftTabAddr .discarded shiftBytes ∗ R) ⊢
                wpBlockTerm arm64V4Arch .erased envCtx cfg f64FromStr_l2 ab post tailPost onExit 33
                  [.int .w64 outPtr, .int .w64 uPtr, .int .w64 (BitVec.ofNat 64 uBs.length),
                   .int .w64 num.exponent, .int .w64 num.mantissa, .int .w64 (BitVec.zeroExtend 64 b0)] := by
            intro hgt_prod
            let r := pureComputeFloat num.exponent.toInt num.mantissa.toNat
            refine wpBlockTerm_enter envCtx cfg f64FromStr_l2 ab post tailPost onExit 33 _ _ _ _ rfl _ ?_
            refine wpOps_skipPure_direct rfl ?_; v4_eval
            refine Entails.trans ?_
              (wpOps_cons_call_erased envCtx cfg ab onExit 1 12 [2, 0] _ _ _
                computeFloatV4Spec
                (ptsToUninit outPtr 16 ∗ OptionNumberAt (ab 0) (some num) ∗ ptsToUninit (ab 0 + 24#64) 760 ∗
                 ptsTo uPtr dq uBs ∗ ptsTo pow10F64Addr .discarded pow10F64Bytes ∗
                 ptsTo intPow10Addr .discarded intPow10Bytes ∗ ptsToU64 oneE22Addr .discarded oneE22 ∗
                 ptsTo shiftTabAddr .discarded shiftBytes ∗ R)
                hCompFloat ?_)
            · dsimp only [computeFloatV4Spec]; v4_eval
              refine Entails.trans (by sep_perm : _ ⊢ emp ∗ _) ?_
              exact sepConj_mono_left _ (pure_intro ⟨num.exponent, num.mantissa, by simp [BitVec.zero_or]⟩)
            intro rets
            dsimp only [computeFloatV4Spec]
            rw [sepConj_comm]
            refine pure_sepConj_elim_left fun hrets => ?_
            have hr := hrets num.exponent num.mantissa (by v4_eval; simp [BitVec.zero_or])
            subst hr
            refine wpOps_skipPure_direct rfl ?_
            apply wpOps_nil_erased; apply wpTerm_condBr_erased
            v4_eval; simp only [List.cons_append, List.nil_append]; v4_eval
            rw [BitVec.zero_or, trunc32_zext64, bv32_msb_eq_and_signbit]
            cases hmsb : r.2.msb
            · simp only [Bool.not_false, ↓reduceIte]
              refine ffs_blk38_wp envCtx cfg ab post tailPost onExit outPtr b0 r.1
                (BitVec.zeroExtend 64 r.2) isNeg _ hisNeg ?_
              have hp := hPostOpt
              unfold pureFloatParseFromNum at hp
              dsimp only [r] at hmsb
              dsimp only at hp ⊢
              simp only [hfast, hle22, show ¬(num.mantissa.toNat * (intPow10 (num.exponent.toInt - 22).toNat).toNat ≤ 2 ^ 53) from hgt_prod,
                hmsb, Bool.not_false, ↓reduceIte] at hp
              rw [packLemireResult_eq]
              exact hp
            · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              refine Entails.trans (by dsimp only [Rro]; sep_perm :
                  _ ⊢ ptsToUninit outPtr 16 ∗ OptionNumberAt (ab 0) (some num) ∗ ptsToUninit (ab 0 + 24#64) 760 ∗
                    ptsTo uPtr dq uBs ∗ ptsTo shiftTabAddr .discarded shiftBytes ∗ Rro) ?_
              refine ffs_blk34_wp envCtx cfg ab post tailPost onExit outPtr uPtr shiftTabAddr dq uBs
                shiftBytes num b0 isNeg Rro hParseDec hRightShift hLeftShift hRound
                hShiftSym hShiftLen hShiftGet huLen huVa habVa hisNeg ?_
              intro dsFinal
              have hp := hPostDec dsFinal
              unfold pureFloatParseFromNum at hp
              dsimp only [r] at hmsb
              dsimp only at hp ⊢
              simp only [hfast, hle22, show ¬(num.mantissa.toNat * (intPow10 (num.exponent.toInt - 22).toNat).toNat ≤ 2 ^ 53) from hgt_prod,
                hmsb, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hp
              exact Entails.trans (by dsimp only [Rro]; sep_perm) hp
          refine wpBlockTerm_enter envCtx cfg f64FromStr_l2 ab post tailPost onExit 30 _ _ _ _ rfl _ ?_
          refine wpOps_skipPure_direct rfl ?_; v4_eval
          rw [hIntPow10Sym]
          have hAddr30 : (intPow10Addr + BitVec.ofInt 64 0 + (num.exponent <<< ((3#64 : BitVec 64).toNat % 64))) + 0xffffffffffffff50#64 =
              intPow10Addr + BitVec.ofNat 64 (8 * k) := by
            have hadd_assoc : ∀ x y z : BitVec 64, (x + y) + z = x + (y + z) := fun x y z => by
              apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, Nat.add_assoc]
            rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero,
                show ((3#64 : BitVec 64).toNat % 64) = 3 from rfl,
                hadd_assoc]
            apply congrArg (intPow10Addr + ·)
            apply BitVec.eq_of_toNat_eq
            have hmsb : num.exponent.msb = false := by
              rw [BitVec.msb_eq_toInt]; exact decide_eq_false (by omega)
            have hnat : num.exponent.toNat = k + 22 := by
              have h := BitVec.toInt_eq_toNat_of_msb hmsb
              dsimp [k]; omega
            rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, hnat, Nat.shiftLeft_eq,
                show (0xffffffffffffff50#64 : BitVec 64).toNat = 2 ^ 64 - 176 from rfl,
                Nat.mod_eq_of_lt (by omega : (k + 22) * 2 ^ 3 < 2 ^ 64),
                BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 8 * k < 2 ^ 64)]
            have : (k + 22) * 2 ^ 3 + (2 ^ 64 - 176) = 8 * k + 2 ^ 64 := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : 8 * k < 2 ^ 64)]
          refine Entails.trans (by sep_perm :
              _ ⊢ ptsTo intPow10Addr .discarded intPow10Bytes ∗
                (ptsToUninit outPtr 16 ∗ OptionNumberAt (ab 0) (some num) ∗
                 ptsToUninit (ab 0 + 24#64) 760 ∗ ptsTo uPtr dq uBs ∗
                 ptsTo pow10F64Addr .discarded pow10F64Bytes ∗ ptsToU64 oneE22Addr .discarded oneE22 ∗
                 ptsTo shiftTabAddr .discarded shiftBytes ∗ R)) ?_
          refine wpOps_load_u64_slice_erased envCtx cfg ab onExit 0 _ _ _ _ intPow10Addr .discarded
            intPow10Bytes (8 * k) (intPow10 k) (by v4_eval; exact hAddr30) (by omega)
            (by rw [hIntPow10Len]; exact hIntPow10Va) (hIntPow10Slice k hk) ?_
          refine wpOps_cons_umulh_erased rfl ?_
          refine wpOps_skipPure_direct rfl ?_
          apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
          refine Entails.trans (by sep_perm :
              _ ⊢ ptsToUninit outPtr 16 ∗ OptionNumberAt (ab 0) (some num) ∗ ptsToUninit (ab 0 + 24#64) 760 ∗
                ptsTo uPtr dq uBs ∗ ptsTo pow10F64Addr .discarded pow10F64Bytes ∗
                ptsTo intPow10Addr .discarded intPow10Bytes ∗ ptsToU64 oneE22Addr .discarded oneE22 ∗
                ptsTo shiftTabAddr .discarded shiftBytes ∗ R) ?_
          have humulh_eq : BitVec.truncate 64
              ((BitVec.zeroExtend 128 num.mantissa * BitVec.zeroExtend 128 (intPow10 k)) >>> 64) =
              BitVec.ofNat 64 (prodNat / 2 ^ 64) := by
            apply BitVec.eq_of_toNat_eq
            have h1 := num.mantissa.isLt; have h2 := (intPow10 k).isLt
            have hmul_lt : num.mantissa.toNat * (intPow10 k).toNat < 2 ^ 128 :=
              Nat.lt_of_lt_of_eq (Nat.mul_lt_mul'' h1 h2) (by decide)
            rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
                BitVec.toNat_mul, BitVec.zeroExtend_eq_setWidth, BitVec.zeroExtend_eq_setWidth,
                BitVec.toNat_setWidth_of_le (by decide), BitVec.toNat_setWidth_of_le (by decide),
                Nat.mod_eq_of_lt hmul_lt, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
          rw [humulh_eq]
          have hhi_eq : (0#64 != BitVec.ofNat 64 (prodNat / 2 ^ 64)) = decide (2 ^ 64 ≤ prodNat) := by
            have hdiv_lt : prodNat / 2 ^ 64 < 2 ^ 64 := by
              have h1 := num.mantissa.isLt; have h2 := (intPow10 k).isLt
              dsimp [prodNat]; exact Nat.div_lt_of_lt_mul (Nat.mul_lt_mul'' h1 h2)
            by_cases h : 2 ^ 64 ≤ prodNat
            · have hnz : 0#64 ≠ BitVec.ofNat 64 (prodNat / 2 ^ 64) := by
                intro hc; have ht := congrArg BitVec.toNat hc
                rw [show (0#64 : BitVec 64).toNat = 0 from rfl, BitVec.toNat_ofNat,
                    Nat.mod_eq_of_lt hdiv_lt] at ht
                have : 1 ≤ prodNat / 2 ^ 64 := Nat.div_pos h (by decide)
                omega
              simp [bne_iff_ne.mpr hnz, h]
            · have hz : prodNat / 2 ^ 64 = 0 := Nat.div_eq_of_lt (by omega)
              simp [hz, h]
          rw [hhi_eq]
          by_cases hovf64 : 2 ^ 64 ≤ prodNat
          · simp only [hovf64, decide_true, ↓reduceIte]
            exact hBlk33 (by omega)
          · simp only [hovf64, decide_false, Bool.false_eq_true, ↓reduceIte]
            -- Block 31: prod = mant * intPow10 k, check prod ≥ 2^53 + 1
            refine wpBlockTerm_enter envCtx cfg f64FromStr_l2 ab post tailPost onExit 31 _ _ _ _ rfl _ ?_
            refine wpOps_skipPure_direct rfl ?_
            apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
            have hmul_eq : num.mantissa * intPow10 k = BitVec.ofNat 64 prodNat := by
              apply BitVec.eq_of_toNat_eq
              rw [BitVec.toNat_mul, BitVec.toNat_ofNat]
            rw [hmul_eq]
            have hconst53 : bvInsertBits 48 16 1#64 32#64 = 0x0020000000000001#64 := by decide
            rw [hconst53]
            have huge53 : BitVec.ule 0x0020000000000001#64 (BitVec.ofNat 64 prodNat) =
                decide (¬(prodNat ≤ 2 ^ 53)) := by
              rw [BitVec.ule, show (0x0020000000000001#64 : BitVec 64).toNat = 2 ^ 53 + 1 from rfl,
                  BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : prodNat < 2 ^ 64)]
              by_cases h : prodNat ≤ 2 ^ 53 <;> simp [h] <;> omega
            rw [huge53]
            by_cases hle53 : prodNat ≤ 2 ^ 53
            · simp only [hle53, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
              -- Block 32: ucvtf d0, prod; load oneE22; fmul d0, oneE22 -> Block 40
              refine wpBlockTerm_enter envCtx cfg f64FromStr_l2 ab post tailPost onExit 32 _ _ _ _ rfl _ ?_
              refine wpOps_ucvtfF64U64_erased envCtx cfg ab onExit 2 _ _ _ _ (BitVec.ofNat 64 prodNat) rfl ?_
              refine wpOps_skipPure_direct rfl ?_; v4_eval
              rw [hOneE22Sym, bv64_page_recombine, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
              refine Entails.trans (by sep_perm :
                  _ ⊢ ptsToU64 oneE22Addr .discarded oneE22 ∗
                    (ptsToUninit outPtr 16 ∗ OptionNumberAt (ab 0) (some num) ∗
                     ptsToUninit (ab 0 + 24#64) 760 ∗ ptsTo uPtr dq uBs ∗
                     ptsTo pow10F64Addr .discarded pow10F64Bytes ∗
                     ptsTo intPow10Addr .discarded intPow10Bytes ∗
                     ptsTo shiftTabAddr .discarded shiftBytes ∗ R)) ?_
              refine wpOps_load_u64_erased envCtx cfg ab onExit 0 _ _ _ _ oneE22Addr .discarded oneE22 rfl ?_
              refine wpOps_cons_scalarToV128_erased (w := .w64) rfl ?_
              refine wpOps_fmulF64_erased envCtx cfg ab onExit 9 0 _ _ _ _
                (PureFp.evalIntToFp64_64 true (BitVec.ofNat 64 prodNat)) oneE22 rfl ?_
              apply wpOps_nil_erased; apply wpTerm_br_erased; v4_eval
              refine Entails.trans (by sep_perm :
                  _ ⊢ ptsToUninit outPtr 16 ∗
                    (OptionNumberAt (ab 0) (some num) ∗ ptsToUninit (ab 0 + 24#64) 760 ∗
                     ptsTo uPtr dq uBs ∗ ptsTo pow10F64Addr .discarded pow10F64Bytes ∗
                     ptsTo intPow10Addr .discarded intPow10Bytes ∗ ptsToU64 oneE22Addr .discarded oneE22 ∗
                     ptsTo shiftTabAddr .discarded shiftBytes ∗ R)) ?_
              refine ffs_blk40_wp envCtx cfg ab post tailPost onExit outPtr b0
                (PureFp.fpMul64 (PureFp.evalIntToFp64_64 true (BitVec.ofNat 64 prodNat)) oneE22) isNeg _ hisNeg ?_
              have hp := hPostOpt
              dsimp only at hp ⊢
              unfold pureFloatParseFromNum at hp
              simp only [hfast, hle22, show num.mantissa.toNat * (intPow10 (num.exponent.toInt - 22).toNat).toNat ≤ 2 ^ 53 from hle53,
                ↓reduceIte] at hp
              exact hp
            · simp only [hle53, not_false_eq_true, decide_true, ↓reduceIte]
              exact hBlk33 hle53
      · simp only [↓reduceIte]
        have hmd' : num.manyDigits = true := hmd
        simpa only [hmd', ↓reduceIte] using
          hTo18 (by intro ⟨_, _, _, hm⟩; rw [hmd'] at hm; exact absurd hm (by decide))
    · simp only [hmant, not_false_eq_true, decide_true, ↓reduceIte]
      exact hTo18 (fun ⟨_, _, h, _⟩ => hmant h)
  · simp only [hexp_rng, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact hTo18 (fun ⟨h1, h2, _, _⟩ => hexp_rng ⟨h1, h2⟩)

/-! ## 4. Top-Level V4 WP Theorem (`f64FromStr_wp_ok`) -/

/-- Full V4 WP proof of `f64FromStr_l2` on validated decimal float literals `lit : DecFloatLit`. -/
theorem f64FromStr_wp_ok
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (outPtr strPtr pow10F64Addr intPow10Addr oneE22Addr shiftTabAddr : BitVec 64)
    (dq : Dfrac) (lit : DecFloatLit)
    (pow10F64Bytes intPow10Bytes shiftBytes : List (BitVec 8))
    (hV : lit.Valid)
    (hAbMod : (ab 0).toNat % 16 = 0)
    (hParseNum : envCtx.calls 0 (ccId_sret 2)
      (parseNumberV4Spec (ab 0) (strPtr + BitVec.ofNat 64 lit.sign.bytes.length) dq lit.unsignedBytes))
    (hCompFloat : envCtx.calls 1 (ccId_gpr 2 2) computeFloatV4Spec)
    (hParseDec : ∀ num, envCtx.calls 2 (ccId_sret 2)
      (parseDecimalSeqFromOptNumV4Spec (ab 0) (strPtr + BitVec.ofNat 64 lit.sign.bytes.length) dq
        lit.unsignedBytes (some num)))
    (hRightShift : ∀ ds sh, envCtx.calls 3 (ccId_gpr 2 0) (decRightShiftV4Spec (ab 0) ds sh))
    (hLeftShift : ∀ ds sh, envCtx.calls 4 (ccId_gpr 2 0) (decLeftShiftV4Spec (ab 0) ds sh))
    (hRound : ∀ ds, envCtx.calls 5 (ccId_gpr 1 1) (decRoundV4Spec (ab 0) ds))
    (hPow10Sym : envCtx.symAddr 10 = pow10F64Addr)
    (hIntPow10Sym : envCtx.symAddr 11 = intPow10Addr)
    (hOneE22Sym : envCtx.symAddr 12 = oneE22Addr)
    (hShiftSym : envCtx.symAddr 13 = shiftTabAddr)
    (hPow10Len : pow10F64Bytes.length = 184)
    (hPow10Va : pow10F64Addr.toNat + 184 ≤ 2 ^ 64)
    (hPow10Slice : ∀ k, k < 23 → (pow10F64Bytes.drop (8 * k)).take 8 = Arm64.leBytes64 (pow10F64 k))
    (hIntPow10Len : intPow10Bytes.length = 128)
    (hIntPow10Va : intPow10Addr.toNat + 128 ≤ 2 ^ 64)
    (hIntPow10Slice : ∀ k, k < 16 → (intPow10Bytes.drop (8 * k)).take 8 = Arm64.leBytes64 (intPow10 k))
    (hShiftLen : shiftBytes.length = 19)
    (hShiftGet : ∀ k, k < 19 → shiftBytes.getD k 0#8 = shiftTable k) :
    (allocaRes f64FromStr_l2.allocas ab ∗
     ptsToUninit outPtr 16 ∗ ptsTo strPtr dq lit.bytes ∗
     ptsTo pow10F64Addr .discarded pow10F64Bytes ∗
     ptsTo intPow10Addr .discarded intPow10Bytes ∗
     ptsToU64 oneE22Addr .discarded oneE22 ∗
     ptsTo shiftTabAddr .discarded shiftBytes) ⊢
      wpFnTerm arm64V4Arch .erased envCtx cfg f64FromStr_l2 ab
        (fun rets => |==> (allocaRes f64FromStr_l2.allocas ab ∗
          ⌜rets = []⌝ ∗
          ptsTo outPtr .full [0#8] ∗
          ptsToUninit (outPtr + 1#64) 7 ∗
          ptsToU64 (outPtr + 8#64) .full (decToF64 lit.isNeg lit.sig lit.decExp) ∗
          ptsTo strPtr dq lit.bytes ∗
          ptsTo pow10F64Addr .discarded pow10F64Bytes ∗
          ptsTo intPow10Addr .discarded intPow10Bytes ∗
          ptsToU64 oneE22Addr .discarded oneE22 ∗
          ptsTo shiftTabAddr .discarded shiftBytes))
        (fun _ => ⌜False⌝) onExit
        [.int .w64 strPtr, .int .w64 (BitVec.ofNat 64 lit.bytes.length), .int .w64 outPtr] := by
  have ⟨hb_pos, hu_pos, hnone_b0, hplus_b0, hminus_b0, hisNeg_eq, num, hpn, hfrom_eq⟩ :=
    decFloatLit_parse_props hV
  have hu_le : lit.unsignedBytes.length ≤ 2 ^ 28 := lit.unsignedBytes_length_le hV
  have hlen_split : lit.bytes.length = lit.sign.bytes.length + lit.unsignedBytes.length := by
    conv => lhs; rw [lit.bytes_eq_sign_append_unsigned]
    exact List.length_append
  have hsign_le1 : lit.sign.bytes.length ≤ 1 := by cases lit.sign <;> decide
  have hb_lt64 : lit.bytes.length < 2 ^ 64 := by omega
  have hu_lt62 : lit.unsignedBytes.length < 2 ^ 62 := by omega
  have hAllocaEq : allocaRes f64FromStr_l2.allocas ab =
      (⌜(ab 0).toNat + 784 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 784 ∗ emp) := by
    change allocaRes [{ size := 784, align := 8 }] ab = _
    exact allocaRes_singleton _ ab
  rw [hAllocaEq]
  refine Entails.trans (by sep_perm :
      _ ⊢ ⌜(ab 0).toNat + 784 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 784 ∗
        ptsToUninit outPtr 16 ∗ ptsTo strPtr dq lit.bytes ∗
        ptsTo pow10F64Addr .discarded pow10F64Bytes ∗
        ptsTo intPow10Addr .discarded intPow10Bytes ∗
        ptsToU64 oneE22Addr .discarded oneE22 ∗
        ptsTo shiftTabAddr .discarded shiftBytes) ?_
  refine pure_sepConj_elim_left fun habVa => ?_
  have habMod8 : (ab 0).toNat % 8 = 0 := by omega
  have hlit_ne : lit.bytes ≠ [] := List.ne_nil_of_length_pos hb_pos
  refine Entails.trans (by sep_perm :
      _ ⊢ ptsTo strPtr dq lit.bytes ∗
        (ptsToUninit (ab 0) 784 ∗ ptsToUninit outPtr 16 ∗
         ptsTo pow10F64Addr .discarded pow10F64Bytes ∗
         ptsTo intPow10Addr .discarded intPow10Bytes ∗
         ptsToU64 oneE22Addr .discarded oneE22 ∗
         ptsTo shiftTabAddr .discarded shiftBytes)) ?_
  refine Entails.trans (sepConj_mono_left _ (assert_pure_left (ptsTo_va_bound hlit_ne))) ?_
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun hstr_va_lim => ?_
  have hstrVa : strPtr.toNat + lit.bytes.length ≤ 2 ^ 64 := by
    have : USER_VA_LIMIT ≤ 2 ^ 64 := by decide
    omega
  let uPtr := strPtr + BitVec.ofNat 64 lit.sign.bytes.length
  have huVa : uPtr.toNat + lit.unsignedBytes.length ≤ 2 ^ 64 := by
    dsimp only [uPtr]
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : lit.sign.bytes.length < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : strPtr.toNat + lit.sign.bytes.length < 2 ^ 64)]
    omega
  -- Shared Block 5 handler (calls parse_number, loads tag != 2, enters Block 11)
  have hBlk5 :
      (ptsToUninit (ab 0) 784 ∗ ptsToUninit outPtr 16 ∗ ptsTo strPtr dq lit.bytes ∗
       ptsTo pow10F64Addr .discarded pow10F64Bytes ∗
       ptsTo intPow10Addr .discarded intPow10Bytes ∗
       ptsToU64 oneE22Addr .discarded oneE22 ∗
       ptsTo shiftTabAddr .discarded shiftBytes) ⊢
        wpBlockTerm arm64V4Arch .erased envCtx cfg f64FromStr_l2 ab
          (fun rets => |==> ((⌜(ab 0).toNat + 784 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 784 ∗ emp) ∗
            ⌜rets = []⌝ ∗
            ptsTo outPtr .full [0#8] ∗
            ptsToUninit (outPtr + 1#64) 7 ∗
            ptsToU64 (outPtr + 8#64) .full (decToF64 lit.isNeg lit.sig lit.decExp) ∗
            ptsTo strPtr dq lit.bytes ∗
            ptsTo pow10F64Addr .discarded pow10F64Bytes ∗
            ptsTo intPow10Addr .discarded intPow10Bytes ∗
            ptsToU64 oneE22Addr .discarded oneE22 ∗
            ptsTo shiftTabAddr .discarded shiftBytes))
          (fun _ => ⌜False⌝) onExit 5
          [.int .w64 outPtr, .int .w64 uPtr, .int .w64 (BitVec.ofNat 64 lit.unsignedBytes.length),
           .int .w64 (BitVec.zeroExtend 64 (lit.bytes.getD 0 0#8))] := by
    -- Split ab 0 (784 = 24 + 760) and lit.bytes (sign ++ unsignedBytes)
    rw [show (784 : Nat) = 24 + 760 from rfl, ptsToUninit_add (by decide)]
    refine Entails.trans (by sep_perm :
        _ ⊢ ptsTo strPtr dq lit.bytes ∗
          (ptsToUninit (ab 0) 24 ∗ ptsToUninit (ab 0 + 24#64) 760 ∗ ptsToUninit outPtr 16 ∗
           ptsTo pow10F64Addr .discarded pow10F64Bytes ∗
           ptsTo intPow10Addr .discarded intPow10Bytes ∗
           ptsToU64 oneE22Addr .discarded oneE22 ∗
           ptsTo shiftTabAddr .discarded shiftBytes)) ?_
    refine Entails.trans (sepConj_mono_left _ (ptsTo_lit_split strPtr dq lit hstrVa)) ?_
    refine wpBlockTerm_enter envCtx cfg f64FromStr_l2 ab _ _ onExit 5 _ _ _ _ rfl _ ?_
    refine wpOps_skipPure_direct rfl ?_; v4_eval
    -- Call parse_number(uPtr, uLen, ab 0)
    refine Entails.trans ?_
      (wpOps_cons_call_erased envCtx cfg ab onExit 0 52 [2, 0, 4] _ _ _
        (parseNumberV4Spec (ab 0) uPtr dq lit.unsignedBytes)
        (ptsTo strPtr dq lit.sign.bytes ∗ ptsToUninit (ab 0 + 24#64) 760 ∗ ptsToUninit outPtr 16 ∗
         ptsTo pow10F64Addr .discarded pow10F64Bytes ∗
         ptsTo intPow10Addr .discarded intPow10Bytes ∗
         ptsToU64 oneE22Addr .discarded oneE22 ∗
         ptsTo shiftTabAddr .discarded shiftBytes)
        hParseNum ?_)
    · dsimp only [parseNumberV4Spec]; v4_eval
      refine Entails.trans (by sep_perm :
          _ ⊢ (emp ∗ ptsToUninit (ab 0) 24 ∗ ptsTo uPtr dq lit.unsignedBytes) ∗
            (ptsTo strPtr dq lit.sign.bytes ∗ ptsToUninit (ab 0 + 24#64) 760 ∗ ptsToUninit outPtr 16 ∗
             ptsTo pow10F64Addr .discarded pow10F64Bytes ∗
             ptsTo intPow10Addr .discarded intPow10Bytes ∗
             ptsToU64 oneE22Addr .discarded oneE22 ∗
             ptsTo shiftTabAddr .discarded shiftBytes)) ?_
      exact sepConj_mono_left _ (sepConj_mono_left _
        (pure_intro ⟨by simp [BitVec.add_zero, BitVec.zero_or], hu_lt62, habMod8, by omega, huVa⟩))
    intro rets
    dsimp only [parseNumberV4Spec]
    rw [hpn]
    refine Entails.trans (by sep_perm :
        _ ⊢ ⌜rets = []⌝ ∗ OptionNumberAt (ab 0) (some num) ∗
          (ptsTo uPtr dq lit.unsignedBytes ∗ ptsTo strPtr dq lit.sign.bytes ∗
           ptsToUninit (ab 0 + 24#64) 760 ∗ ptsToUninit outPtr 16 ∗
           ptsTo pow10F64Addr .discarded pow10F64Bytes ∗
           ptsTo intPow10Addr .discarded intPow10Bytes ∗
           ptsToU64 oneE22Addr .discarded oneE22 ∗
           ptsTo shiftTabAddr .discarded shiftBytes)) ?_
    refine pure_sepConj_elim_left fun hrets => ?_; subst hrets
    refine wpOps_skipPure_direct rfl ?_; v4_eval
    -- Load manyDigits/tag at ab 0 + 17
    rw [optionNumberAt_unfold_some]
    refine Entails.trans (by sep_perm :
        _ ⊢ ptsToU8 (ab 0 + 17#64) .full (if num.manyDigits then 1#8 else 0#8) ∗
          (ptsToU64 (ab 0) .full num.exponent ∗ ptsToU64 (ab 0 + 8#64) .full num.mantissa ∗
           ptsToU8 (ab 0 + 16#64) .full 0#8 ∗ ptsToUninit (ab 0 + 18#64) 6 ∗
           ptsTo uPtr dq lit.unsignedBytes ∗ ptsTo strPtr dq lit.sign.bytes ∗
           ptsToUninit (ab 0 + 24#64) 760 ∗ ptsToUninit outPtr 16 ∗
           ptsTo pow10F64Addr .discarded pow10F64Bytes ∗
           ptsTo intPow10Addr .discarded intPow10Bytes ∗
           ptsToU64 oneE22Addr .discarded oneE22 ∗
           ptsTo shiftTabAddr .discarded shiftBytes)) ?_
    refine wpOps_load_u8_erased envCtx cfg ab onExit 0 _ _ _ _ (ab 0 + 17#64) .full
      (if num.manyDigits then 1#8 else 0#8) (by v4_eval; rfl) ?_
    refine wpOps_skipPure_direct rfl ?_
    apply wpOps_nil_erased; apply wpTerm_condBr_erased
    dsimp only [HAppend.hAppend, Append.append, List.append]; v4_eval
    have hne2 : (BitVec.zeroExtend 32 (if num.manyDigits then 1#8 else 0#8) != 2#32) = true := by
      cases num.manyDigits <;> decide
    rw [hne2]; simp only [↓reduceIte]
    refine Entails.trans (by
        rw [optionNumberAt_unfold_some]; sep_perm :
        _ ⊢ ptsToUninit outPtr 16 ∗ OptionNumberAt (ab 0) (some num) ∗ ptsToUninit (ab 0 + 24#64) 760 ∗
          ptsTo uPtr dq lit.unsignedBytes ∗ ptsTo pow10F64Addr .discarded pow10F64Bytes ∗
          ptsTo intPow10Addr .discarded intPow10Bytes ∗ ptsToU64 oneE22Addr .discarded oneE22 ∗
          ptsTo shiftTabAddr .discarded shiftBytes ∗ ptsTo strPtr dq lit.sign.bytes) ?_
    refine ffs_blk11_wp envCtx cfg ab _ _ onExit outPtr uPtr pow10F64Addr intPow10Addr
      oneE22Addr shiftTabAddr dq lit.unsignedBytes pow10F64Bytes intPow10Bytes shiftBytes
      num (lit.bytes.getD 0 0#8) lit.isNeg (ptsTo strPtr dq lit.sign.bytes)
      hCompFloat (hParseDec num) hRightShift hLeftShift hRound
      hPow10Sym hIntPow10Sym hOneE22Sym hShiftSym
      hPow10Len hPow10Va hPow10Slice hIntPow10Len hIntPow10Va hIntPow10Slice
      hShiftLen hShiftGet hu_lt62 huVa habVa hisNeg_eq ?_ ?_
    · -- Postcondition from OptionNumberAt path: reclaim OptionNumberAt -> ptsToUninit (ab 0) 784 and re-merge lit.bytes
      dsimp only
      rw [hfrom_eq]
      refine Entails.trans (by sep_perm :
          _ ⊢ OptionNumberAt (ab 0) (some num) ∗
            ((ptsTo strPtr dq lit.sign.bytes ∗ ptsTo uPtr dq lit.unsignedBytes) ∗
             (ptsToUninit (ab 0 + 24#64) 760 ∗
              ptsTo outPtr .full [0#8] ∗ ptsToUninit (outPtr + 1#64) 7 ∗
              ptsToU64 (outPtr + 8#64) .full (decToF64 lit.isNeg lit.sig lit.decExp) ∗
              ptsTo pow10F64Addr .discarded pow10F64Bytes ∗
              ptsTo intPow10Addr .discarded intPow10Bytes ∗
              ptsToU64 oneE22Addr .discarded oneE22 ∗
              ptsTo shiftTabAddr .discarded shiftBytes))) ?_
      refine Entails.trans (sepConj_mono (optionNumberAt_to_uninit (ab 0) (some num))
        (sepConj_mono_left _ (ptsTo_lit_merge strPtr dq lit hstrVa))) ?_
      refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
      refine Entails.trans (by sep_perm : _ ⊢ emp ∗ emp ∗ _) ?_
      refine Entails.trans (sepConj_mono (pure_intro (by omega : (ab 0).toNat + (24 + 760) ≤ 2 ^ 64))
        (sepConj_mono_left _ (pure_intro (rfl : ([] : List Val) = [])))) ?_
      sep_perm
    · -- Postcondition from DecimalSeqAt path: reclaim DecimalSeqAt -> ptsToUninit (ab 0) 784 and re-merge lit.bytes
      intro dsFinal
      dsimp only
      rw [hfrom_eq]
      refine Entails.trans (by sep_perm :
          _ ⊢ DecimalSeqAt (ab 0) .full dsFinal ∗
            ((ptsTo strPtr dq lit.sign.bytes ∗ ptsTo uPtr dq lit.unsignedBytes) ∗
             (ptsTo outPtr .full [0#8] ∗ ptsToUninit (outPtr + 1#64) 7 ∗
              ptsToU64 (outPtr + 8#64) .full (decToF64 lit.isNeg lit.sig lit.decExp) ∗
              ptsTo pow10F64Addr .discarded pow10F64Bytes ∗
              ptsTo intPow10Addr .discarded intPow10Bytes ∗
              ptsToU64 oneE22Addr .discarded oneE22 ∗
              ptsTo shiftTabAddr .discarded shiftBytes))) ?_
      refine Entails.trans (sepConj_mono (decimalSeqAt_to_uninit (ab 0) dsFinal)
        (sepConj_mono_left _ (ptsTo_lit_merge strPtr dq lit hstrVa))) ?_
      refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
      conv => lhs; rw [show (784 : Nat) = 24 + 760 from rfl, ptsToUninit_add (by decide)]
      refine Entails.trans (by sep_perm : _ ⊢ emp ∗ emp ∗ _) ?_
      refine Entails.trans (sepConj_mono (pure_intro (by omega : (ab 0).toNat + (24 + 760) ≤ 2 ^ 64))
        (sepConj_mono_left _ (pure_intro (rfl : ([] : List Val) = [])))) ?_
      sep_perm
  -- Enter Block 0: check len == 0
  change _ ⊢ wpBlockTerm arm64V4Arch .erased envCtx cfg f64FromStr_l2 ab _ _ onExit 0 _
  refine wpBlockTerm_enter envCtx cfg f64FromStr_l2 ab _ _ onExit 0 _ _ _ _ rfl _ ?_
  refine wpOps_skipPure_direct rfl ?_
  apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
  rw [BitVec.zero_or]
  have hlen_ne0 : (BitVec.ofNat 64 lit.bytes.length == 0#64) = false := by
    apply beq_false_of_ne; intro hc
    have ht := congrArg BitVec.toNat hc
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb_lt64] at ht
    change lit.bytes.length = 0 at ht; omega
  rw [hlen_ne0]; simp only [Bool.false_eq_true, ↓reduceIte]
  -- Block 1: load b0 = *(strPtr), check b0 == '-' (0x2d)
  refine wpBlockTerm_enter envCtx cfg f64FromStr_l2 ab _ _ onExit 1 _ _ _ _ rfl _ ?_
  refine wpOps_load_byte_at_erased envCtx cfg ab onExit 2 _ _ _ _ strPtr dq lit.bytes 0
    (by v4_eval; simp [BitVec.add_zero]) hb_pos ?_
  refine wpOps_skipPure_direct rfl ?_
  apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
  rw [BitVec.zero_or, BitVec.zero_or]
  -- Helper for Block 3 -> Block 4 -> Block 5 (when sign = plus or minus)
  have hBlk3 :
      lit.sign.bytes.length = 1 →
      (ptsTo strPtr dq lit.bytes ∗ ptsToUninit (ab 0) 784 ∗ ptsToUninit outPtr 16 ∗
       ptsTo pow10F64Addr .discarded pow10F64Bytes ∗
       ptsTo intPow10Addr .discarded intPow10Bytes ∗
       ptsToU64 oneE22Addr .discarded oneE22 ∗
       ptsTo shiftTabAddr .discarded shiftBytes) ⊢
        wpBlockTerm arm64V4Arch .erased envCtx cfg f64FromStr_l2 ab
          (fun rets => |==> ((⌜(ab 0).toNat + 784 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 784 ∗ emp) ∗
            ⌜rets = []⌝ ∗
            ptsTo outPtr .full [0#8] ∗
            ptsToUninit (outPtr + 1#64) 7 ∗
            ptsToU64 (outPtr + 8#64) .full (decToF64 lit.isNeg lit.sig lit.decExp) ∗
            ptsTo strPtr dq lit.bytes ∗
            ptsTo pow10F64Addr .discarded pow10F64Bytes ∗
            ptsTo intPow10Addr .discarded intPow10Bytes ∗
            ptsToU64 oneE22Addr .discarded oneE22 ∗
            ptsTo shiftTabAddr .discarded shiftBytes))
          (fun _ => ⌜False⌝) onExit 3
          [.int .w64 outPtr, .int .w64 strPtr, .int .w64 (BitVec.ofNat 64 lit.bytes.length),
           .int .w64 (BitVec.zeroExtend 64 (lit.bytes.getD 0 0#8))] := by
    intro hsign1
    refine wpBlockTerm_enter envCtx cfg f64FromStr_l2 ab _ _ onExit 3 _ _ _ _ rfl _ ?_
    refine wpOps_skipPure_direct rfl ?_
    apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
    have hlen_ne1 : (BitVec.ofNat 64 lit.bytes.length == 1#64) = false := by
      apply beq_false_of_ne; intro hc
      have ht := congrArg BitVec.toNat hc
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb_lt64] at ht
      change lit.bytes.length = 1 at ht; omega
    rw [hlen_ne1]; simp only [Bool.false_eq_true, ↓reduceIte]
    -- Block 4: strPtr + 1 -> Block 5
    refine wpBlockTerm_enter envCtx cfg f64FromStr_l2 ab _ _ onExit 4 _ _ _ _ rfl _ ?_
    refine wpOps_skipPure_direct rfl ?_
    apply wpOps_nil_erased; apply wpTerm_br_erased; v4_eval
    have hsub1 : BitVec.ofNat 64 lit.bytes.length - 1#64 = BitVec.ofNat 64 lit.unsignedBytes.length := by
      apply BitVec.eq_of_toNat_eq
      have h1 : (1#64 : BitVec 64).toNat = 1 := rfl
      have hle1 : (1#64 : BitVec 64) ≤ BitVec.ofNat 64 lit.bytes.length := by
        rw [BitVec.le_def, h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb_lt64]; omega
      rw [BitVec.toNat_sub_of_le hle1, h1, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hb_lt64,
          Nat.mod_eq_of_lt (by omega : lit.unsignedBytes.length < 2 ^ 64)]
      omega
    have hptr1 : strPtr + 1#64 = uPtr := by dsimp [uPtr]; rw [hsign1]
    rw [hsub1, hptr1]
    exact Entails.trans (by sep_perm) hBlk5
  cases hs : lit.sign
  · -- SignChar.none: b0 ≠ 0x2d and b0 ≠ 0x2b -> B2 -> B5
    have ⟨hne45, hne43⟩ := hnone_b0 hs
    have hne45_32 : (BitVec.zeroExtend 32 (lit.bytes.getD 0 0#8) == 0x2d#32) = false := by
      apply beq_false_of_ne; intro hc; apply hne45
      apply BitVec.eq_of_toNat_eq
      have ht := congrArg BitVec.toNat hc
      rw [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth_of_le (by decide)] at ht
      exact ht
    rw [hne45_32]; simp only [Bool.false_eq_true, ↓reduceIte]
    -- Block 2: check b0 != '+' (0x2b)
    refine wpBlockTerm_enter envCtx cfg f64FromStr_l2 ab _ _ onExit 2 _ _ _ _ rfl _ ?_
    refine wpOps_skipPure_direct rfl ?_
    apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
    have hne43_32 : (BitVec.truncate 32 (BitVec.zeroExtend 64 (lit.bytes.getD 0 0#8)) != 0x2b#32) = true := by
      apply bne_iff_ne.mpr; intro hc; apply hne43
      apply BitVec.eq_of_toNat_eq
      have ht := congrArg BitVec.toNat hc
      rw [BitVec.truncate_eq_setWidth, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth,
          BitVec.toNat_setWidth_of_le (by decide),
          Nat.mod_eq_of_lt (by have := (lit.bytes.getD 0 0#8).isLt; omega)] at ht
      exact ht
    rw [hne43_32]; simp only [↓reduceIte]
    have hptr0 : strPtr = uPtr := by dsimp [uPtr]; rw [hs]; simp [SignChar.bytes, BitVec.add_zero]
    have hlen0 : lit.bytes.length = lit.unsignedBytes.length := by rw [hlen_split, hs]; simp [SignChar.bytes]
    have h5 := hBlk5
    rw [← hptr0, ← hlen0] at h5
    exact Entails.trans (by sep_perm) h5
  · -- SignChar.plus: b0 = 0x2b -> B2 -> B3 -> B4 -> B5
    have hb0_eq := hplus_b0 hs
    rw [hb0_eq]; simp only [show (BitVec.zeroExtend 32 0x2b#8 == 0x2d#32) = false by decide,
      Bool.false_eq_true, ↓reduceIte]
    refine wpBlockTerm_enter envCtx cfg f64FromStr_l2 ab _ _ onExit 2 _ _ _ _ rfl _ ?_
    refine wpOps_skipPure_direct rfl ?_
    apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
    simp only [show (BitVec.truncate 32 (BitVec.zeroExtend 64 0x2b#8) != 0x2b#32) = false by decide,
      Bool.false_eq_true, ↓reduceIte]
    have h3 := hBlk3 (by rw [hs]; rfl)
    rw [hb0_eq] at h3
    exact h3
  · -- SignChar.minus: b0 = 0x2d -> B3 -> B4 -> B5
    have hb0_eq := hminus_b0 hs
    rw [hb0_eq]; simp only [show (BitVec.zeroExtend 32 0x2d#8 == 0x2d#32) = true by decide, ↓reduceIte]
    have h3 := hBlk3 (by rw [hs]; rfl)
    rw [hb0_eq] at h3
    exact h3

end VerifiedLibraries.RustStd
