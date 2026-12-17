/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.RustStd.Proofs.Fmt.FmtNumParam
public import VerifiedLibraries.RustStd.Proofs.Pure.Hex
public import VerifiedLibraries.RustStd.Generated.RustStdAtoms

/-!
# Parametric Lowercase Hexadecimal Formatting Specs: `u16` and `u64`/`usize` (`VerifiedLibraries.RustStd.Proofs.Fmt.FmtHexU16U64Param`)

Verifies the nibble-shift lowercase hexadecimal digit formatting loops for:
- `<u16 as core::fmt::LowerHex>::fmt` (`_RNvXsm_NtNtCs2kXltWtc1W_4core3fmt3numtNtB7_8LowerHex3fmt`,
  4-byte stack buffer, `sub sp, sp, #0x20`, `lsr w13, w11, #4`)
- `<u64 / usize as core::fmt::LowerHex>::fmt` (`_RNvXs6_...j...` / `_RNvXsC_...y...`,
  `rNvXs6_...jNtB7_8LowerHex3fmtAtom`, 16-byte stack buffer, `sub sp, sp, #0x20`, `lsr x9, x9, #4`)

Both atoms use `cst16_off80Atom` (`"0123456789abcdef"`) and
`lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_401AtomId` (`"0x"` prefix) and delegate padding to
`Formatter::pad_integral` via `padIntegralParamSpec`, supporting arbitrary `Formatter` width/flags
(including zero-padded widths).
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open VerifiedLibraries.RustStd.Pure

public abbrev u16LowerHexAtom : CodeAtom :=
  rNvXsm_NtNtCs2kXltWtc1W_4core3fmt3numtNtB7_8LowerHex3fmtAtom

public abbrev u64LowerHexAtom : CodeAtom :=
  rNvXs6_NtNtCs2kXltWtc1W_4core3fmt3numjNtB7_8LowerHex3fmtAtom

public abbrev hexLutAtomStd : ObjDataAtom :=
  cst16_off80Atom

public abbrev hexLutAtomStdId : AtomId :=
  cst16_off80AtomId

public abbrev hexPrefixAtomStdId : AtomId :=
  lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_401AtomId

public section

abbrev u16LowerHexSym : String :=
  "_RNvXsm_NtNtCs2kXltWtc1W_4core3fmt3numtNtB7_8LowerHex3fmt"

abbrev u64LowerHexSym : String :=
  "_RNvXs6_NtNtCs2kXltWtc1W_4core3fmt3numjNtB7_8LowerHex3fmt"

abbrev usizeLowerHexSym : String :=
  "_RNvXsC_NtNtCs2kXltWtc1W_4core3fmt3numyNtB7_8LowerHex3fmt"

@[expose] def hexLutCtxStd (pl : LinkPlacement) : SepProp :=
  RODataAtomLoaded hexLutAtomStd pl

@[expose] def hexPrefixAddrStd (pl : LinkPlacement) : BitVec 64 :=
  pl.atomAddr hexPrefixAtomStdId

instance instSepPersistentHexLutCtxStd (pl : LinkPlacement) :
    SepPersistent (hexLutCtxStd pl) :=
  inferInstanceAs (SepPersistent (RODataAtomLoaded _ _))

@[expose] def u16LowerHexCode (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded u16LowerHexAtom pl

instance instSepPersistentU16LowerHexCode (pl : LinkPlacement) :
    SepPersistent (u16LowerHexCode pl) :=
  inferInstanceAs (SepPersistent (CodeAtomLoaded _ _))

@[expose] def u16LowerHexPlacementOk (pl : LinkPlacement) : Prop :=
  pl.symAddr u16LowerHexSym = pl.atomAddr u16LowerHexAtom.id ∧
  pl.veneerAt u16LowerHexAtom.id 0x64 = none

@[expose] def fmtU16LowerHexSpec (padStack : Nat) (valPtr fmtPtr : BitVec 64)
    (vdq : Dfrac) (v : BitVec 16) (preFmt : SepProp) (retBool : BitVec 8)
    (postFmt : SepProp) : AbiSpec where
  stackNeed := 32 + padStack
  pre := fun rb =>
    ⌜rb.x0 = valPtr ∧ rb.x1 = fmtPtr⌝ ∗ ptsToU16 valPtr vdq v ∗ preFmt
  post := fun _ rb' =>
    ⌜BitVec.truncate 8 rb'.x0 = retBool⌝ ∗ ptsToU16 valPtr vdq v ∗ postFmt

#derive_abi_frames fmtU16LowerHexSpec

@[expose] def u64LowerHexCode (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded u64LowerHexAtom pl

instance instSepPersistentU64LowerHexCode (pl : LinkPlacement) :
    SepPersistent (u64LowerHexCode pl) :=
  inferInstanceAs (SepPersistent (CodeAtomLoaded _ _))

@[expose] def u64LowerHexPlacementOk (pl : LinkPlacement) : Prop :=
  pl.symAddr u64LowerHexSym = pl.atomAddr u64LowerHexAtom.id ∧
  pl.veneerAt u64LowerHexAtom.id 0x60 = none

@[expose] def usizeLowerHexPlacementOk (pl : LinkPlacement) : Prop :=
  pl.symAddr usizeLowerHexSym = pl.atomAddr u64LowerHexAtom.id ∧
  pl.veneerAt u64LowerHexAtom.id 0x60 = none

@[expose] def fmtU64LowerHexSpec (padStack : Nat) (valPtr fmtPtr : BitVec 64)
    (vdq : Dfrac) (v : BitVec 64) (preFmt : SepProp) (retBool : BitVec 8)
    (postFmt : SepProp) : AbiSpec where
  stackNeed := 32 + padStack
  pre := fun rb =>
    ⌜rb.x0 = valPtr ∧ rb.x1 = fmtPtr⌝ ∗ ptsToU64 valPtr vdq v ∗ preFmt
  post := fun _ rb' =>
    ⌜BitVec.truncate 8 rb'.x0 = retBool⌝ ∗ ptsToU64 valPtr vdq v ∗ postFmt

#derive_abi_frames fmtU64LowerHexSpec

end

/-! ### Private pure and ROData lookup helpers -/

private theorem hexLutAtomStd_bytes_eq : hexLutAtomStd.bytes = hexLowerLut := by
  decide

private theorem hexLowerLut_split_byte (d : Nat) (hd : d < 16) :
    hexLowerLut = hexLowerLut.take d ++ ([lowerHexDigit d] ++ hexLowerLut.drop (d + 1)) := by
  have h0 : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨
            d = 8 ∨ d = 9 ∨ d = 10 ∨ d = 11 ∨ d = 12 ∨ d = 13 ∨ d = 14 ∨ d = 15 := by omega
  rcases h0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                 rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem hexLutCtxStd_byte (pl : LinkPlacement) (d : Nat) (hd : d < 16) :
    hexLutCtxStd pl ⊢
      ptsTo (pl.atomAddr hexLutAtomStd.id + BitVec.ofNat 64 d) .discarded [lowerHexDigit d] := by
  have hro : hexLutCtxStd pl ⊢ ptsTo (pl.atomAddr hexLutAtomStd.id) .discarded hexLowerLut := by
    dsimp only [hexLutCtxStd]
    have h1 := roDataAtomLoaded_noRelocs (atom := hexLutAtomStd) (pl := pl) (by decide) (by decide)
    rw [hexLutAtomStd_bytes_eq] at h1
    exact h1
  have htake_len : (hexLowerLut.take d).length = d := by
    rw [List.length_take, hexLowerLut_length]; omega
  have hdrop_len : (hexLowerLut.drop (d + 1)).length = 16 - (d + 1) := by
    rw [List.length_drop, hexLowerLut_length]
  rw [hexLowerLut_split_byte d hd] at hro
  rw [ptsTo_append (by rw [htake_len, List.length_append, List.length_singleton, hdrop_len]; omega)] at hro
  rw [htake_len] at hro
  have hmid := Entails.trans hro (sepConj_elim_right _ _)
  rw [ptsTo_append (by rw [List.length_singleton, hdrop_len]; omega)] at hmid
  exact Entails.trans hmid (sepConj_elim_left _ _)

private theorem formatLowerHexNat_length_le_pow {n k : Nat} (h : n < 16 ^ k) (hk : 1 ≤ k) :
    (formatLowerHexNat n).length ≤ k := by
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
    by_cases hlt : n < 16
    · rw [formatLowerHexNat_lt16 hlt]; simp
    · have hge : 16 ≤ n := by omega
      have hk1 : 1 ≤ k := by
        cases k with
        | zero => simp at h; omega
        | succ _ => omega
      have hdiv : n / 16 < 16 ^ k := by
        have hpow : 16 ^ (k + 1) = 16 ^ k * 16 := by rw [Nat.pow_succ]
        omega
      rw [formatLowerHexNat_ge16 hge, List.length_append, List.length_singleton]
      have := ih hdiv hk1
      omega

private theorem bv64_and_0xf (n : Nat) (hn : n < 2 ^ 64) :
    (BitVec.ofNat 64 n &&& 15#64) = BitVec.ofNat 64 (n % 16) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  have h1 : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hn
  have h2 : (15#64 : BitVec 64).toNat = 15 := rfl
  have h3 : (BitVec.ofNat 64 (n % 16)).toNat = n % 16 := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  rw [h1, h2, h3]
  have h15 : 15 = 2 ^ 4 - 1 := rfl
  rw [h15, Nat.and_two_pow_sub_one_eq_mod]

private theorem bv32_lsr_4_u16 (n : Nat) (hn : n < 2 ^ 32) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 n)) >>> 4) =
      BitVec.ofNat 32 (n / 16) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_setWidth,
      BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  simp [Nat.mod_eq_of_lt (by omega : n < 2 ^ 64), Nat.mod_eq_of_lt hn,
        Nat.mod_eq_of_lt (by omega : n / 16 < 2 ^ 32), Nat.shiftRight_eq_div_pow]

private theorem bv64_mov_w_ofNat (k : Nat) (hk : k < 2 ^ 32) :
    BitVec.zeroExtend 64
      (BitVec.truncate 32
        (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
          BitVec.zeroExtend 64 (BitVec.ofNat 32 k))) = BitVec.ofNat 64 k := by
  have h0 : BitVec.zeroExtend 64 (BitVec.truncate 32 (0#64 : BitVec 64)) = 0#64 := rfl
  rw [h0, BitVec.zero_or]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  simp [Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)]

private theorem bv64_lsr_4 (n : Nat) (hn : n < 2 ^ 64) :
    (BitVec.ofNat 64 n >>> 4) = BitVec.ofNat 64 (n / 16) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight]
  have h1 : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hn
  have h2 : (BitVec.ofNat 64 (n / 16)).toNat = n / 16 := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  rw [h1, h2, Nat.shiftRight_eq_div_pow]

private theorem bv64_zext8 (b : BitVec 8) :
    BitVec.truncate 8 (BitVec.zeroExtend 64 b) = b := by
  bv_solve

private theorem bv64_buf_store_addr (bufBase : BitVec 64) (bufLen k : Nat) (hk : k < bufLen) :
    bufBase + (0#64 - BitVec.ofNat 64 k) + BitVec.ofNat 64 (bufLen - 1) =
      bufBase + BitVec.ofNat 64 (bufLen - 1 - k) := by
  bv_solve

private theorem bv64_buf_end_addr (bufBase : BitVec 64) (bufLen k : Nat) (hk : k ≤ bufLen) :
    bufBase + (0#64 - BitVec.ofNat 64 k) + BitVec.ofNat 64 bufLen =
      bufBase + BitVec.ofNat 64 (bufLen - k) := by
  bv_solve

private theorem bv64_sub_neg_step (k : Nat) :
    (0#64 - BitVec.ofNat 64 k) - 1#64 = 0#64 - BitVec.ofNat 64 (k + 1) := by
  bv_solve

private theorem bv64_neg_sub_zero (k : Nat) :
    0#64 - (0#64 - BitVec.ofNat 64 k) = BitVec.ofNat 64 k := by
  bv_solve

private theorem bv64_ofNat_sub_add_one (bufBase : BitVec 64) (n k : Nat) (hk : k < n) :
    bufBase + BitVec.ofNat 64 (n - 1 - k) + 1#64 = bufBase + BitVec.ofNat 64 (n - k) := by
  bv_solve

private theorem bv64_zext16_eq_ofNat (v : BitVec 16) :
    BitVec.zeroExtend 64 v = BitVec.ofNat 64 v.toNat := by
  bv_solve

private theorem ctx_dup_entails {ctx : SepProp} [SepPersistent ctx] :
    ctx ⊢ ctx ∗ ctx := by
  rw [← pers_dup ctx]; exact Entails.refl _

/-! ### `u16::LowerHex::fmt` proof -/

private theorem u16_lower_hex_loop_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ u16LowerHexCode pl) (hlut : ctx ⊢ hexLutCtxStd pl)
    (bufBase fmtPtr : BitVec 64) (post : BitVec 64 → SepProp) :
    ∀ (rem : Nat) (acc : List (BitVec 8)) {rb : MachineRegs},
      acc.length < 4 →
      rem < 16 ^ (4 - acc.length) →
      rb.x11 = BitVec.ofNat 64 rem →
      rb.x8 = 0#64 - BitVec.ofNat 64 acc.length →
      rb.x9 = bufBase →
      rb.x10 = pl.atomAddr hexLutAtomStd.id →
      rb.x1 = fmtPtr →
      (∀ {rb' : MachineRegs},
        rb'.x8 = 0#64 - BitVec.ofNat 64 (formatLowerHexNat rem ++ acc).length →
        rb'.x9 = bufBase →
        rb'.x1 = fmtPtr →
        rb'.x19 = rb.x19 ∧ rb'.x20 = rb.x20 ∧ rb'.x21 = rb.x21 ∧ rb'.x22 = rb.x22 ∧
        rb'.x23 = rb.x23 ∧ rb'.x24 = rb.x24 ∧ rb'.x25 = rb.x25 ∧ rb'.x26 = rb.x26 ∧
        rb'.x27 = rb.x27 ∧ rb'.x28 = rb.x28 ∧ rb'.x29 = rb.x29 ∧ rb'.x30 = rb.x30 ∧
        rb'.sp = rb.sp ∧ rb'.simd = rb.simd →
        Reaches onExit (pl.atomAddr u16LowerHexAtom.id + 0x40#64)
          (regsOwn rb' ∗ ctx ∗
           ptsToUninit bufBase (4 - (formatLowerHexNat rem ++ acc).length) ∗
           ptsTo (bufBase + BitVec.ofNat 64 (4 - (formatLowerHexNat rem ++ acc).length)) .full
             (formatLowerHexNat rem ++ acc) ∗ R)
          post) →
      Reaches onExit (pl.atomAddr u16LowerHexAtom.id + 0x20#64)
        (regsOwn rb ∗ ctx ∗
         ptsToUninit bufBase (4 - acc.length) ∗
         ptsTo (bufBase + BitVec.ofNat 64 (4 - acc.length)) .full acc ∗ R)
        post := by
  intro rem
  induction rem using Nat.strongRecOn with
  | ind rem ih =>
    intro acc rb hacc_lt hrem_lt hx11 hx8 hx9 hx10 hx1 hDone
    have hrem_u16 : rem < 2 ^ 16 := by
      have : 16 ^ (4 - acc.length) ≤ 16 ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hd_lt : rem % 16 < 16 := Nat.mod_lt _ (by omega)
    have hld_eq : rb.x10 + (rb.x11 &&& 15#64) =
        pl.atomAddr hexLutAtomStd.id + BitVec.ofNat 64 (rem % 16) := by
      rw [hx10, hx11, bv64_and_0xf rem (by omega)]
    have hst_eq : rb.x9 + rb.x8 + 3#64 = bufBase + BitVec.ofNat 64 (3 - acc.length) := by
      rw [hx9, hx8]; exact bv64_buf_store_addr bufBase 4 acc.length hacc_lt
    have hctx_byte : ctx ⊢ ctx ∗
        ptsTo (rb.x10 + (rb.x11 &&& 15#64)) .discarded [lowerHexDigit (rem % 16)] := by
      rw [hld_eq]
      refine Entails.trans ctx_dup_entails ?_
      exact sepConj_mono (Entails.refl _) (Entails.trans hlut (hexLutCtxStd_byte pl (rem % 16) hd_lt))
    have hcarve : ptsToUninit bufBase (4 - acc.length) ⊢
        ptsToUninit (rb.x9 + rb.x8 + 3#64) 1 ∗ ptsToUninit bufBase (3 - acc.length) := by
      rw [hst_eq]; exact spatial_ptsToUninit_carve_suffix rfl (by omega)
    apply Reaches.mono_pre (P' :=
      regsOwn rb ∗ ctx ∗
      ptsTo (rb.x10 + (rb.x11 &&& 15#64)) .discarded [lowerHexDigit (rem % 16)] ∗
      ptsToUninit (rb.x9 + rb.x8 + 3#64) 1 ∗
      ptsToUninit bufBase (3 - acc.length) ∗
      ptsTo (bufBase + BitVec.ofNat 64 (4 - acc.length)) .full acc ∗ R)
    · refine Entails.trans (sepConj_mono (Entails.refl _)
        (sepConj_mono hctx_byte (sepConj_mono hcarve (Entails.refl _)))) ?_
      sep_perm
    have hcode' : ctx ⊢ CodeAtomLoaded u16LowerHexAtom pl := hcode
    sym_steps to 0x3c
    have hstore_byte :
        BitVec.truncate 8 (BitVec.zeroExtend 64 (lowerHexDigit (rem % 16))) =
          lowerHexDigit (rem % 16) := bv64_zext8 _
    sym_branch hbr
    · sym_bind_regs rbStep
      have hw13_val :
          BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 rb.x11) >>> 4) =
            BitVec.ofNat 32 (rem / 16) := by
        rw [hx11]; exact bv32_lsr_4_u16 rem (by omega)
      have hdiv_ne : rem / 16 ≠ 0 := by
        intro hzero
        have : BitVec.ofNat 32 (rem / 16) = 0#32 := by rw [hzero]
        rw [hw13_val, this] at hbr
        simp at hbr
      have hrem_ge16 : 16 ≤ rem := by omega
      have hdiv_lt_rem : rem / 16 < rem := by omega
      have hacc1_lt : (lowerHexDigit (rem % 16) :: acc).length < 4 := by
        have hge2 : 4 - acc.length ≥ 2 := by
          by_cases h1 : 4 - acc.length = 1
          · rw [h1] at hrem_lt; simp at hrem_lt; omega
          · omega
        simp; omega
      have hdiv_pow : rem / 16 < 16 ^ (4 - (lowerHexDigit (rem % 16) :: acc).length) := by
        have hlen : 4 - acc.length = (4 - (lowerHexDigit (rem % 16) :: acc).length) + 1 := by
          simp; omega
        rw [hlen, Nat.pow_succ] at hrem_lt
        omega
      have hjoin :
          ptsTo (rb.x9 + rb.x8 + 3#64) .full
            [BitVec.truncate 8 (BitVec.zeroExtend 64 (lowerHexDigit (rem % 16)))] ∗
          ptsTo (bufBase + BitVec.ofNat 64 (4 - acc.length)) .full acc ⊢
          ptsTo (bufBase + BitVec.ofNat 64 (4 - (lowerHexDigit (rem % 16) :: acc).length)) .full
            (lowerHexDigit (rem % 16) :: acc) := by
        rw [hst_eq, hstore_byte]
        have hidx : 4 - (lowerHexDigit (rem % 16) :: acc).length = 3 - acc.length := by simp
        rw [hidx]
        refine ptsTo_coalesce_entails ?_
        simp only [List.length_singleton]
        exact bv64_ofNat_sub_add_one bufBase 4 acc.length hacc_lt
      have hfmt_eq : formatLowerHexNat (rem / 16) ++ (lowerHexDigit (rem % 16) :: acc) =
          formatLowerHexNat rem ++ acc := by
        rw [formatLowerHexNat_ge16 hrem_ge16, List.append_assoc, List.singleton_append]
      apply Reaches.mono_pre (P' :=
        regsOwn rbStep ∗ ctx ∗
        ptsToUninit bufBase (4 - (lowerHexDigit (rem % 16) :: acc).length) ∗
        ptsTo (bufBase + BitVec.ofNat 64 (4 - (lowerHexDigit (rem % 16) :: acc).length)) .full
          (lowerHexDigit (rem % 16) :: acc) ∗ R)
      · have h3eq : 4 - (lowerHexDigit (rem % 16) :: acc).length = 3 - acc.length := by simp
        rw [h3eq] at hjoin ⊢
        have hdrop :
            ptsTo (rb.x10 + (rb.x11 &&& 15#64)) .discarded [lowerHexDigit (rem % 16)] ∗
            ptsToUninit bufBase (3 - acc.length) ⊢ ptsToUninit bufBase (3 - acc.length) :=
          sepConj_elim_right _ _
        refine Entails.trans ?_ (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
          (sepConj_mono hdrop (sepConj_mono hjoin (Entails.refl _)))))
        sep_perm
      apply ih (rem / 16) hdiv_lt_rem (lowerHexDigit (rem % 16) :: acc) hacc1_lt hdiv_pow
      · dsimp only [rbStep]; rw [hw13_val]; exact bv64_mov_w_ofNat (rem / 16) (by omega)
      · dsimp only [rbStep]; rw [hx8]; simp only [List.length_cons]; exact bv64_sub_neg_step acc.length
      · exact hx9
      · exact hx10
      · exact hx1
      · intro rb' hx8' hx9' hx1' hpres'
        rw [hfmt_eq] at hx8' ⊢
        exact hDone hx8' hx9' hx1' (by simpa [rbStep] using hpres')
    · sym_bind_regs rbStep
      have hw13_val :
          BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 rb.x11) >>> 4) =
            BitVec.ofNat 32 (rem / 16) := by
        rw [hx11]; exact bv32_lsr_4_u16 rem (by omega)
      have hrem_lt16 : rem < 16 := by
        have hzero : BitVec.ofNat 32 (rem / 16) = 0#32 := by
          rw [hw13_val] at hbr
          simpa using hbr
        have htoNat := congrArg BitVec.toNat hzero
        rw [BitVec.toNat_ofNat] at htoNat
        have : rem / 16 < 2 ^ 32 := by omega
        rw [Nat.mod_eq_of_lt this] at htoNat
        simp at htoNat
        omega
      have hfmt_eq : formatLowerHexNat rem ++ acc = lowerHexDigit rem :: acc := by
        rw [formatLowerHexNat_lt16 hrem_lt16, List.singleton_append]
      have hmod_eq : rem % 16 = rem := Nat.mod_eq_of_lt hrem_lt16
      have hjoin :
          ptsTo (rb.x9 + rb.x8 + 3#64) .full
            [BitVec.truncate 8 (BitVec.zeroExtend 64 (lowerHexDigit (rem % 16)))] ∗
          ptsTo (bufBase + BitVec.ofNat 64 (4 - acc.length)) .full acc ⊢
          ptsTo (bufBase + BitVec.ofNat 64 (4 - (formatLowerHexNat rem ++ acc).length)) .full
            (formatLowerHexNat rem ++ acc) := by
        rw [hst_eq, hstore_byte, hfmt_eq, hmod_eq]
        have hidx : 4 - (lowerHexDigit rem :: acc).length = 3 - acc.length := by simp
        rw [hidx]
        refine ptsTo_coalesce_entails ?_
        simp only [List.length_singleton]
        exact bv64_ofNat_sub_add_one bufBase 4 acc.length hacc_lt
      apply Reaches.mono_pre (P' :=
        regsOwn rbStep ∗ ctx ∗
        ptsToUninit bufBase (4 - (formatLowerHexNat rem ++ acc).length) ∗
        ptsTo (bufBase + BitVec.ofNat 64 (4 - (formatLowerHexNat rem ++ acc).length)) .full
          (formatLowerHexNat rem ++ acc) ∗ R)
      · have h3eq : 4 - (formatLowerHexNat rem ++ acc).length = 3 - acc.length := by
          rw [hfmt_eq]; simp
        rw [h3eq] at hjoin ⊢
        have hdrop :
            ptsTo (rb.x10 + (rb.x11 &&& 15#64)) .discarded [lowerHexDigit (rem % 16)] ∗
            ptsToUninit bufBase (3 - acc.length) ⊢ ptsToUninit bufBase (3 - acc.length) :=
          sepConj_elim_right _ _
        refine Entails.trans ?_ (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
          (sepConj_mono hdrop (sepConj_mono hjoin (Entails.refl _)))))
        sep_perm
      apply hDone
      · dsimp only [rbStep]; rw [hfmt_eq, hx8]; simp only [List.length_cons]; exact bv64_sub_neg_step acc.length
      · exact hx9
      · exact hx1
      · simp [rbStep]

public section

@[fn_spec "_RNvXsm_NtNtCs2kXltWtc1W_4core3fmt3numtNtB7_8LowerHex3fmt"]
theorem fmt_u16_lower_hex_param_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (padStack : Nat) (valPtr fmtPtr : BitVec 64) (vdq : Dfrac) (v : BitVec 16)
    (preFmt : SepProp) (retBool : BitVec 8) (postFmt : SepProp)
    (hpl : u16LowerHexPlacementOk pl)
    (hcode : ctx ⊢ u16LowerHexCode pl)
    (hlut : ctx ⊢ hexLutCtxStd pl)
    (hpad : AbiCallOk onExit
      (pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integral") ctx
      (padIntegralParamSpec padStack fmtPtr (hexPrefixAddrStd pl)
        (formatLowerHexNat v.toNat) preFmt retBool postFmt)) :
    AbiCallOk onExit (pl.symAddr u16LowerHexSym) ctx
      (fmtU16LowerHexSpec padStack valPtr fmtPtr vdq v preFmt retBool postFmt) := by
  rcases hpl with ⟨hsym, hven⟩
  rw [hsym]
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [fmtU16LowerHexSpec]
  apply Reaches.mono_pre (P' :=
    ⌜rb.x0 = valPtr ∧ rb.x1 = fmtPtr⌝ ∗
    (ctx ∗ regsOwn rb ∗ StackBelow rb.sp (32 + padStack) ∗ ptsToU16 valPtr vdq v ∗ preFmt))
  · sep_perm
  apply Reaches.pure_left
  rintro ⟨hx0, hx1⟩
  have hcode' : ctx ⊢ CodeAtomLoaded u16LowerHexAtom pl := hcode
  sym_stack_alloc 32
  stack_frame split (rb.sp - 32#64) [12, 4, 16]
  sym_steps to 0x20
  sym_bind_regs rbEntry
  have h12 : rb.sp - 32#64 + 12#64 = rb.sp - 20#64 := by bv_solve
  have h16 : rb.sp - 32#64 + 16#64 = rb.sp - 16#64 := by bv_solve
  apply Reaches.mono_pre (P' :=
    regsOwn rbEntry ∗ ctx ∗
    ptsToUninit (rb.sp - 20#64) (4 - ([] : List (BitVec 8)).length) ∗
    ptsTo (rb.sp - 20#64 + BitVec.ofNat 64 (4 - ([] : List (BitVec 8)).length)) .full [] ∗
    (ptsToUninit (rb.sp - 32#64) 12 ∗
     ptsTo (rb.sp - 16#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
     ptsToU16 valPtr vdq v ∗ preFmt ∗ StackBelow (rb.sp - 32#64) padStack))
  · simp only [List.length_nil, Nat.sub_zero, ptsTo_nil, Nat.add_sub_cancel_left]
    rw [h12, h16]
    sep_perm
  apply u16_lower_hex_loop_ok hcode hlut (rb.sp - 20#64) fmtPtr _
    v.toNat [] (by simp) (by simp; exact v.isLt)
  · dsimp only [rbEntry]; exact bv64_zext16_eq_ofNat v
  · simp [rbEntry]
  · dsimp only [rbEntry]; bv_solve
  · rfl
  · exact hx1
  · intro rb1 hx8_1 hx9_1 hx1_1 hpres1
    have hdigits_le : (formatLowerHexNat v.toNat).length ≤ 4 :=
      formatLowerHexNat_length_le_pow (by exact v.isLt) (by omega)
    simp only [List.append_nil] at hx8_1 ⊢
    rcases hpres1 with ⟨hx19_1, hx20_1, hx21_1, hx22_1, hx23_1, hx24_1, hx25_1, hx26_1,
      hx27_1, hx28_1, hx29_1, hx30_1, hsp_1, hsimd_1⟩
    dsimp only [rbEntry] at hx19_1 hx20_1 hx21_1 hx22_1 hx23_1 hx24_1 hx25_1 hx26_1 hx27_1 hx28_1 hx29_1 hx30_1 hsp_1 hsimd_1
    rw [h16] at hx29_1
    sym_steps to 0x64
    rw [hsp_1, hx29_1, hx1_1, hx19_1, hx20_1, hx21_1, hx22_1, hx23_1, hx24_1, hx25_1, hx26_1,
        hx27_1, hx28_1, hsimd_1]
    have hx4_eq : rb.sp - 16#64 - 4#64 + rb1.x8 + 4#64 =
        rb.sp - 20#64 + BitVec.ofNat 64 (4 - (formatLowerHexNat v.toNat).length) := by
      rw [hx8_1]
      have : rb.sp - 16#64 - 4#64 = rb.sp - 20#64 := by bv_solve
      rw [this]
      exact bv64_buf_end_addr (rb.sp - 20#64) 4 (formatLowerHexNat v.toNat).length hdigits_le
    have hx5_eq : 0#64 - rb1.x8 = BitVec.ofNat 64 (formatLowerHexNat v.toNat).length := by
      rw [hx8_1]; exact bv64_neg_sub_zero _
    rw [hx4_eq, hx5_eq]
    sym_call hpad
    sym_bupd [stackFrame_ptsTo_to_uninit_len (len := (formatLowerHexNat v.toNat).length) rfl]
    have hremerge :
        ptsToUninit (rb.sp - 20#64) (4 - (formatLowerHexNat v.toNat).length) ∗
        ptsToUninit (rb.sp - 20#64 + BitVec.ofNat 64 (4 - (formatLowerHexNat v.toNat).length))
          (formatLowerHexNat v.toNat).length ⊢
        ptsToUninit (rb.sp - 20#64) 4 := by
      have h := ptsToUninit_coalesce_entails (addr1 := rb.sp - 20#64)
        (addr2 := rb.sp - 20#64 + BitVec.ofNat 64 (4 - (formatLowerHexNat v.toNat).length))
        (m := 4 - (formatLowerHexNat v.toNat).length)
        (n := (formatLowerHexNat v.toNat).length) rfl
      have hsum : 4 - (formatLowerHexNat v.toNat).length + (formatLowerHexNat v.toNat).length = 4 := by
        omega
      rw [hsum] at h
      exact h
    sep_apply hremerge
    sym_steps to 0x70
    stack_frame join (rb.sp - 32#64)
    sym_stack_free
    sym_ret

end

/-! ### `u64`/`usize::LowerHex::fmt` proof -/

private theorem u64_lower_hex_loop_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ u64LowerHexCode pl) (hlut : ctx ⊢ hexLutCtxStd pl)
    (bufBase fmtPtr : BitVec 64) (post : BitVec 64 → SepProp) :
    ∀ (rem : Nat) (acc : List (BitVec 8)) {rb : MachineRegs},
      acc.length < 16 →
      rem < 16 ^ (16 - acc.length) →
      rb.x9 = BitVec.ofNat 64 rem →
      rb.x8 = 0#64 - BitVec.ofNat 64 acc.length →
      rb.x10 = bufBase →
      rb.x11 = pl.atomAddr hexLutAtomStd.id →
      rb.x1 = fmtPtr →
      (∀ {rb' : MachineRegs},
        rb'.x8 = 0#64 - BitVec.ofNat 64 (formatLowerHexNat rem ++ acc).length →
        rb'.x1 = fmtPtr →
        rb'.x19 = rb.x19 ∧ rb'.x20 = rb.x20 ∧ rb'.x21 = rb.x21 ∧ rb'.x22 = rb.x22 ∧
        rb'.x23 = rb.x23 ∧ rb'.x24 = rb.x24 ∧ rb'.x25 = rb.x25 ∧ rb'.x26 = rb.x26 ∧
        rb'.x27 = rb.x27 ∧ rb'.x28 = rb.x28 ∧ rb'.x29 = rb.x29 ∧ rb'.x30 = rb.x30 ∧
        rb'.sp = rb.sp ∧ rb'.simd = rb.simd →
        Reaches onExit (pl.atomAddr u64LowerHexAtom.id + 0x3c#64)
          (regsOwn rb' ∗ ctx ∗
           ptsToUninit bufBase (16 - (formatLowerHexNat rem ++ acc).length) ∗
           ptsTo (bufBase + BitVec.ofNat 64 (16 - (formatLowerHexNat rem ++ acc).length)) .full
             (formatLowerHexNat rem ++ acc) ∗ R)
          post) →
      Reaches onExit (pl.atomAddr u64LowerHexAtom.id + 0x20#64)
        (regsOwn rb ∗ ctx ∗
         ptsToUninit bufBase (16 - acc.length) ∗
         ptsTo (bufBase + BitVec.ofNat 64 (16 - acc.length)) .full acc ∗ R)
        post := by
  intro rem
  induction rem using Nat.strongRecOn with
  | ind rem ih =>
    intro acc rb hacc_lt hrem_lt hx9 hx8 hx10 hx11 hx1 hDone
    have hrem_u64 : rem < 2 ^ 64 := by
      have : 16 ^ (16 - acc.length) ≤ 16 ^ 16 := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hd_lt : rem % 16 < 16 := Nat.mod_lt _ (by omega)
    have hld_eq : rb.x11 + (rb.x9 &&& 15#64) =
        pl.atomAddr hexLutAtomStd.id + BitVec.ofNat 64 (rem % 16) := by
      rw [hx11, hx9, bv64_and_0xf rem hrem_u64]
    have hst_eq : rb.x10 + rb.x8 + 15#64 = bufBase + BitVec.ofNat 64 (15 - acc.length) := by
      rw [hx10, hx8]; exact bv64_buf_store_addr bufBase 16 acc.length hacc_lt
    have hctx_byte : ctx ⊢ ctx ∗
        ptsTo (rb.x11 + (rb.x9 &&& 15#64)) .discarded [lowerHexDigit (rem % 16)] := by
      rw [hld_eq]
      refine Entails.trans ctx_dup_entails ?_
      exact sepConj_mono (Entails.refl _) (Entails.trans hlut (hexLutCtxStd_byte pl (rem % 16) hd_lt))
    have hcarve : ptsToUninit bufBase (16 - acc.length) ⊢
        ptsToUninit (rb.x10 + rb.x8 + 15#64) 1 ∗ ptsToUninit bufBase (15 - acc.length) := by
      rw [hst_eq]; exact spatial_ptsToUninit_carve_suffix rfl (by omega)
    apply Reaches.mono_pre (P' :=
      regsOwn rb ∗ ctx ∗
      ptsTo (rb.x11 + (rb.x9 &&& 15#64)) .discarded [lowerHexDigit (rem % 16)] ∗
      ptsToUninit (rb.x10 + rb.x8 + 15#64) 1 ∗
      ptsToUninit bufBase (15 - acc.length) ∗
      ptsTo (bufBase + BitVec.ofNat 64 (16 - acc.length)) .full acc ∗ R)
    · refine Entails.trans (sepConj_mono (Entails.refl _)
        (sepConj_mono hctx_byte (sepConj_mono hcarve (Entails.refl _)))) ?_
      sep_perm
    have hcode' : ctx ⊢ CodeAtomLoaded u64LowerHexAtom pl := hcode
    sym_steps to 0x38
    have hstore_byte :
        BitVec.truncate 8 (BitVec.zeroExtend 64 (lowerHexDigit (rem % 16))) =
          lowerHexDigit (rem % 16) := bv64_zext8 _
    sym_branch hbr
    · sym_bind_regs rbStep
      have hx9_val : rb.x9 >>> 4 = BitVec.ofNat 64 (rem / 16) := by
        rw [hx9]; exact bv64_lsr_4 rem hrem_u64
      have hdiv_ne : rem / 16 ≠ 0 := by
        intro hzero
        have : BitVec.ofNat 64 (rem / 16) = 0#64 := by rw [hzero]
        rw [hx9_val, this] at hbr
        simp at hbr
      have hrem_ge16 : 16 ≤ rem := by omega
      have hdiv_lt_rem : rem / 16 < rem := by omega
      have hacc1_lt : (lowerHexDigit (rem % 16) :: acc).length < 16 := by
        have hge2 : 16 - acc.length ≥ 2 := by
          by_cases h1 : 16 - acc.length = 1
          · rw [h1] at hrem_lt; simp at hrem_lt; omega
          · omega
        simp; omega
      have hdiv_pow : rem / 16 < 16 ^ (16 - (lowerHexDigit (rem % 16) :: acc).length) := by
        have hlen : 16 - acc.length = (16 - (lowerHexDigit (rem % 16) :: acc).length) + 1 := by
          simp; omega
        rw [hlen, Nat.pow_succ] at hrem_lt
        omega
      have hjoin :
          ptsTo (rb.x10 + rb.x8 + 15#64) .full
            [BitVec.truncate 8 (BitVec.zeroExtend 64 (lowerHexDigit (rem % 16)))] ∗
          ptsTo (bufBase + BitVec.ofNat 64 (16 - acc.length)) .full acc ⊢
          ptsTo (bufBase + BitVec.ofNat 64 (16 - (lowerHexDigit (rem % 16) :: acc).length)) .full
            (lowerHexDigit (rem % 16) :: acc) := by
        rw [hst_eq, hstore_byte]
        have hidx : 16 - (lowerHexDigit (rem % 16) :: acc).length = 15 - acc.length := by simp
        rw [hidx]
        refine ptsTo_coalesce_entails ?_
        simp only [List.length_singleton]
        exact bv64_ofNat_sub_add_one bufBase 16 acc.length hacc_lt
      have hfmt_eq : formatLowerHexNat (rem / 16) ++ (lowerHexDigit (rem % 16) :: acc) =
          formatLowerHexNat rem ++ acc := by
        rw [formatLowerHexNat_ge16 hrem_ge16, List.append_assoc, List.singleton_append]
      apply Reaches.mono_pre (P' :=
        regsOwn rbStep ∗ ctx ∗
        ptsToUninit bufBase (16 - (lowerHexDigit (rem % 16) :: acc).length) ∗
        ptsTo (bufBase + BitVec.ofNat 64 (16 - (lowerHexDigit (rem % 16) :: acc).length)) .full
          (lowerHexDigit (rem % 16) :: acc) ∗ R)
      · have h15eq : 16 - (lowerHexDigit (rem % 16) :: acc).length = 15 - acc.length := by simp
        rw [h15eq] at hjoin ⊢
        have hdrop :
            ptsTo (rb.x11 + (rb.x9 &&& 15#64)) .discarded [lowerHexDigit (rem % 16)] ∗
            ptsToUninit bufBase (15 - acc.length) ⊢ ptsToUninit bufBase (15 - acc.length) :=
          sepConj_elim_right _ _
        refine Entails.trans ?_ (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
          (sepConj_mono hdrop (sepConj_mono hjoin (Entails.refl _)))))
        sep_perm
      apply ih (rem / 16) hdiv_lt_rem (lowerHexDigit (rem % 16) :: acc) hacc1_lt hdiv_pow
      · exact hx9_val
      · dsimp only [rbStep]; rw [hx8]; simp only [List.length_cons]; exact bv64_sub_neg_step acc.length
      · exact hx10
      · exact hx11
      · exact hx1
      · intro rb' hx8' hx1' hpres'
        rw [hfmt_eq] at hx8' ⊢
        exact hDone hx8' hx1' (by simpa [rbStep] using hpres')
    · sym_bind_regs rbStep
      have hx9_val : rb.x9 >>> 4 = BitVec.ofNat 64 (rem / 16) := by
        rw [hx9]; exact bv64_lsr_4 rem hrem_u64
      have hrem_lt16 : rem < 16 := by
        have hzero : BitVec.ofNat 64 (rem / 16) = 0#64 := by
          rw [hx9_val] at hbr
          simpa using hbr
        have htoNat := congrArg BitVec.toNat hzero
        rw [BitVec.toNat_ofNat] at htoNat
        have : rem / 16 < 2 ^ 64 := by omega
        rw [Nat.mod_eq_of_lt this] at htoNat
        simp at htoNat
        omega
      have hfmt_eq : formatLowerHexNat rem ++ acc = lowerHexDigit rem :: acc := by
        rw [formatLowerHexNat_lt16 hrem_lt16, List.singleton_append]
      have hmod_eq : rem % 16 = rem := Nat.mod_eq_of_lt hrem_lt16
      have hjoin :
          ptsTo (rb.x10 + rb.x8 + 15#64) .full
            [BitVec.truncate 8 (BitVec.zeroExtend 64 (lowerHexDigit (rem % 16)))] ∗
          ptsTo (bufBase + BitVec.ofNat 64 (16 - acc.length)) .full acc ⊢
          ptsTo (bufBase + BitVec.ofNat 64 (16 - (formatLowerHexNat rem ++ acc).length)) .full
            (formatLowerHexNat rem ++ acc) := by
        rw [hst_eq, hstore_byte, hfmt_eq, hmod_eq]
        have hidx : 16 - (lowerHexDigit rem :: acc).length = 15 - acc.length := by simp
        rw [hidx]
        refine ptsTo_coalesce_entails ?_
        simp only [List.length_singleton]
        exact bv64_ofNat_sub_add_one bufBase 16 acc.length hacc_lt
      apply Reaches.mono_pre (P' :=
        regsOwn rbStep ∗ ctx ∗
        ptsToUninit bufBase (16 - (formatLowerHexNat rem ++ acc).length) ∗
        ptsTo (bufBase + BitVec.ofNat 64 (16 - (formatLowerHexNat rem ++ acc).length)) .full
          (formatLowerHexNat rem ++ acc) ∗ R)
      · have h15eq : 16 - (formatLowerHexNat rem ++ acc).length = 15 - acc.length := by
          rw [hfmt_eq]; simp
        rw [h15eq] at hjoin ⊢
        have hdrop :
            ptsTo (rb.x11 + (rb.x9 &&& 15#64)) .discarded [lowerHexDigit (rem % 16)] ∗
            ptsToUninit bufBase (15 - acc.length) ⊢ ptsToUninit bufBase (15 - acc.length) :=
          sepConj_elim_right _ _
        refine Entails.trans ?_ (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
          (sepConj_mono hdrop (sepConj_mono hjoin (Entails.refl _)))))
        sep_perm
      apply hDone
      · dsimp only [rbStep]; rw [hfmt_eq, hx8]; simp only [List.length_cons]; exact bv64_sub_neg_step acc.length
      · exact hx1
      · simp [rbStep]

public section

theorem fmt_u64_lower_hex_param_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (padStack : Nat) (valPtr fmtPtr : BitVec 64) (vdq : Dfrac) (v : BitVec 64)
    (preFmt : SepProp) (retBool : BitVec 8) (postFmt : SepProp)
    (hven : pl.veneerAt u64LowerHexAtom.id 0x60 = none)
    (hcode : ctx ⊢ u64LowerHexCode pl)
    (hlut : ctx ⊢ hexLutCtxStd pl)
    (hpad : AbiCallOk onExit
      (pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integral") ctx
      (padIntegralParamSpec padStack fmtPtr (hexPrefixAddrStd pl)
        (formatLowerHexNat v.toNat) preFmt retBool postFmt)) :
    AbiCallOk onExit (pl.atomAddr u64LowerHexAtom.id) ctx
      (fmtU64LowerHexSpec padStack valPtr fmtPtr vdq v preFmt retBool postFmt) := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [fmtU64LowerHexSpec]
  apply Reaches.mono_pre (P' :=
    ⌜rb.x0 = valPtr ∧ rb.x1 = fmtPtr⌝ ∗
    (ctx ∗ regsOwn rb ∗ StackBelow rb.sp (32 + padStack) ∗ ptsToU64 valPtr vdq v ∗ preFmt))
  · sep_perm
  apply Reaches.pure_left
  rintro ⟨hx0, hx1⟩
  have hcode' : ctx ⊢ CodeAtomLoaded u64LowerHexAtom pl := hcode
  sym_stack_alloc 32
  stack_frame split (rb.sp - 32#64) [16, 16]
  sym_steps to 0x20
  sym_bind_regs rbEntry
  have h16 : rb.sp - 32#64 + 16#64 = rb.sp - 16#64 := by bv_solve
  apply Reaches.mono_pre (P' :=
    regsOwn rbEntry ∗ ctx ∗
    ptsToUninit (rb.sp - 32#64) (16 - ([] : List (BitVec 8)).length) ∗
    ptsTo (rb.sp - 32#64 + BitVec.ofNat 64 (16 - ([] : List (BitVec 8)).length)) .full [] ∗
    (ptsTo (rb.sp - 16#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
     ptsToU64 valPtr vdq v ∗ preFmt ∗ StackBelow (rb.sp - 32#64) padStack))
  · simp only [List.length_nil, Nat.sub_zero, ptsTo_nil, Nat.add_sub_cancel_left]
    rw [h16]
    sep_perm
  apply u64_lower_hex_loop_ok hcode hlut (rb.sp - 32#64) fmtPtr _
    v.toNat [] (by simp) (by simp; exact v.isLt)
  · simp [rbEntry]
  · simp [rbEntry]
  · rfl
  · rfl
  · exact hx1
  · intro rb1 hx8_1 hx1_1 hpres1
    have hdigits_le : (formatLowerHexNat v.toNat).length ≤ 16 := formatLowerHexNat_length_le_16 v.isLt
    simp only [List.append_nil] at hx8_1 ⊢
    rcases hpres1 with ⟨hx19_1, hx20_1, hx21_1, hx22_1, hx23_1, hx24_1, hx25_1, hx26_1,
      hx27_1, hx28_1, hx29_1, hx30_1, hsp_1, hsimd_1⟩
    dsimp only [rbEntry] at hx19_1 hx20_1 hx21_1 hx22_1 hx23_1 hx24_1 hx25_1 hx26_1 hx27_1 hx28_1 hx29_1 hx30_1 hsp_1 hsimd_1
    sym_steps to 0x60
    rw [hsp_1, hx1_1, hx19_1, hx20_1, hx21_1, hx22_1, hx23_1, hx24_1, hx25_1, hx26_1,
        hx27_1, hx28_1, hsimd_1]
    have hx4_eq : rb.sp - 32#64 + rb1.x8 + 16#64 =
        rb.sp - 32#64 + BitVec.ofNat 64 (16 - (formatLowerHexNat v.toNat).length) := by
      rw [hx8_1]
      exact bv64_buf_end_addr (rb.sp - 32#64) 16 (formatLowerHexNat v.toNat).length hdigits_le
    have hx5_eq : 0#64 - rb1.x8 = BitVec.ofNat 64 (formatLowerHexNat v.toNat).length := by
      rw [hx8_1]; exact bv64_neg_sub_zero _
    rw [hx4_eq, hx5_eq]
    sym_call hpad
    sym_bupd [stackFrame_ptsTo_to_uninit_len (len := (formatLowerHexNat v.toNat).length) rfl]
    have hremerge :
        ptsToUninit (rb.sp - 32#64) (16 - (formatLowerHexNat v.toNat).length) ∗
        ptsToUninit (rb.sp - 32#64 + BitVec.ofNat 64 (16 - (formatLowerHexNat v.toNat).length))
          (formatLowerHexNat v.toNat).length ⊢
        ptsToUninit (rb.sp - 32#64) 16 := by
      have h := ptsToUninit_coalesce_entails (addr1 := rb.sp - 32#64)
        (addr2 := rb.sp - 32#64 + BitVec.ofNat 64 (16 - (formatLowerHexNat v.toNat).length))
        (m := 16 - (formatLowerHexNat v.toNat).length)
        (n := (formatLowerHexNat v.toNat).length) rfl
      have hsum : 16 - (formatLowerHexNat v.toNat).length + (formatLowerHexNat v.toNat).length = 16 := by
        omega
      rw [hsum] at h
      exact h
    sep_apply hremerge
    sym_steps to 0x6c
    stack_frame join (rb.sp - 32#64)
    sym_stack_free
    sym_ret

@[fn_spec "_RNvXs6_NtNtCs2kXltWtc1W_4core3fmt3numjNtB7_8LowerHex3fmt"]
theorem fmt_u64_lower_hex_param_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (padStack : Nat) (valPtr fmtPtr : BitVec 64) (vdq : Dfrac) (v : BitVec 64)
    (preFmt : SepProp) (retBool : BitVec 8) (postFmt : SepProp)
    (hpl : u64LowerHexPlacementOk pl)
    (hcode : ctx ⊢ u64LowerHexCode pl)
    (hlut : ctx ⊢ hexLutCtxStd pl)
    (hpad : AbiCallOk onExit
      (pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integral") ctx
      (padIntegralParamSpec padStack fmtPtr (hexPrefixAddrStd pl)
        (formatLowerHexNat v.toNat) preFmt retBool postFmt)) :
    AbiCallOk onExit (pl.symAddr u64LowerHexSym) ctx
      (fmtU64LowerHexSpec padStack valPtr fmtPtr vdq v preFmt retBool postFmt) := by
  rcases hpl with ⟨hsym, hven⟩
  rw [hsym]
  exact fmt_u64_lower_hex_param_atom_ok padStack valPtr fmtPtr vdq v preFmt retBool postFmt hven hcode hlut hpad

@[fn_spec "_RNvXsC_NtNtCs2kXltWtc1W_4core3fmt3numyNtB7_8LowerHex3fmt"]
theorem fmt_usize_lower_hex_param_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (padStack : Nat) (valPtr fmtPtr : BitVec 64) (vdq : Dfrac) (v : BitVec 64)
    (preFmt : SepProp) (retBool : BitVec 8) (postFmt : SepProp)
    (hpl : usizeLowerHexPlacementOk pl)
    (hcode : ctx ⊢ u64LowerHexCode pl)
    (hlut : ctx ⊢ hexLutCtxStd pl)
    (hpad : AbiCallOk onExit
      (pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integral") ctx
      (padIntegralParamSpec padStack fmtPtr (hexPrefixAddrStd pl)
        (formatLowerHexNat v.toNat) preFmt retBool postFmt)) :
    AbiCallOk onExit (pl.symAddr usizeLowerHexSym) ctx
      (fmtU64LowerHexSpec padStack valPtr fmtPtr vdq v preFmt retBool postFmt) := by
  rcases hpl with ⟨hsym, hven⟩
  rw [hsym]
  exact fmt_u64_lower_hex_param_atom_ok padStack valPtr fmtPtr vdq v preFmt retBool postFmt hven hcode hlut hpad

end

end VerifiedLibraries.RustStd
