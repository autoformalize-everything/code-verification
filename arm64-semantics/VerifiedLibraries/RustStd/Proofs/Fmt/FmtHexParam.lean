/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.RustStd.Proofs.Pure.Hex
public import VerifiedLibraries.RustStd.Proofs.Fmt.FmtNumParam
public import VerifiedLibraries.RustStd.Generated.RustStdAtoms

/-!
# Parametric LowerHex Formatters (`u8` and `u32`) (`VerifiedLibraries.RustStd.Proofs.Fmt.FmtHexParam`)

Placement-generic `AtomSep` specifications for `<u8 as core::fmt::LowerHex>::fmt` (`116 B`)
and `<u32 as core::fmt::LowerHex>::fmt` (`116 B`), parametric over `Formatter::pad_integral`
via `padIntegralParamSpec`.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open VerifiedLibraries.RustStd.Pure

/-! ## Atom Aliases & Private Helpers -/

public abbrev u8LowerHexAtom : CodeAtom :=
  rNvXse_NtNtCs2kXltWtc1W_4core3fmt3numhNtB7_8LowerHex3fmtAtom

public abbrev u32LowerHexAtom : CodeAtom :=
  rNvXsu_NtNtCs2kXltWtc1W_4core3fmt3nummNtB7_8LowerHex3fmtAtom

public abbrev hexLutAtom : ObjDataAtom := core_fmt_extra_cst16_off80Atom
public abbrev hexLutAtomId : AtomId := core_fmt_extra_cst16_off80AtomId
public abbrev hexPrefixAtomId : AtomId := core_fmt_extra_lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_401AtomId

private theorem hex_lut_byte_fh (k : Nat) (hk : k < 16) :
    hexLutAtom.bytes[k]'(by
      have hlen : hexLutAtom.bytes.length = 16 := by decide
      omega) = lowerHexDigit k := by
  match k with
  | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl
  | 4 => rfl | 5 => rfl | 6 => rfl | 7 => rfl
  | 8 => rfl | 9 => rfl | 10 => rfl | 11 => rfl
  | 12 => rfl | 13 => rfl | 14 => rfl | 15 => rfl
  | n + 16 => omega

private theorem roData_hex_byte_fh (pl : LinkPlacement) (d : BitVec 64) (hd : d.toNat < 16) :
    RODataAtomLoaded hexLutAtom pl ⊢
      ptsToU8 (pl.atomAddr hexLutAtomId + d) .discarded (lowerHexDigit d.toNat) := by
  have hlen16 : hexLutAtom.bytes.length = 16 := by decide
  have hsize16 : hexLutAtom.size = 16 := by decide
  have hslice := RODataAtomLoaded.to_ptsTo_slice (atom := hexLutAtom) (pl := pl)
    (off := d.toNat) (len := 1) (hnorel := rfl) (hlen := by decide) (hsub := by omega)
  have haddr : BitVec.ofNat 64 d.toNat = d := by simp
  have hlist : (hexLutAtom.bytes.drop d.toNat).take 1 = [lowerHexDigit d.toNat] := by
    rw [List.drop_eq_getElem_cons (by omega)]
    change [hexLutAtom.bytes[d.toNat]'(by omega)] = [lowerHexDigit d.toNat]
    exact congrArg (· :: []) (hex_lut_byte_fh d.toNat hd)
  change RODataAtomLoaded hexLutAtom pl ⊢
    ptsTo (pl.atomAddr hexLutAtomId + d) .discarded [lowerHexDigit d.toNat]
  rw [haddr, hlist] at hslice
  exact hslice

private theorem bv_and15_eq (n : Nat) (hn : n < 2 ^ 64) :
    (BitVec.ofNat 64 n &&& 15#64).toNat = n % 16 := by
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
  change (n &&& 15) = n % 16
  exact Nat.and_two_pow_sub_one_eq_mod n 4

private theorem ubfm32_shr4_eq (n : Nat) (hn : n < 2 ^ 32) :
    (if (BitfieldOp.UBFM == BitfieldOp.UBFM) = true then
      BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 n)) >>> 4))
    else
      if (BitfieldOp.UBFM == BitfieldOp.SBFM) = true then
        BitVec.zeroExtend 64 ((BitVec.truncate 32 (BitVec.ofNat 64 n)).sshiftRight 4)
      else
        BitVec.zeroExtend 64
          (BitVec.truncate 32
            (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 n)) >>> 4 &&&
              BitVec.ofNat 64 (Nat.shiftLeft 1 28 - 1)))) =
    BitVec.ofNat 64 (n / 16) := by
  have hcond : (BitfieldOp.UBFM == BitfieldOp.UBFM) = true := rfl
  simp only [hcond, ↓reduceIte]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
    BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  omega

private theorem uninit_of_ptsTo_fh {onExit : ProcessOutcome → Prop} {pc addr : BitVec 64}
    {bs : List (BitVec 8)} {n : Nat} {P R : SepProp} {post : BitVec 64 → SepProp}
    (hperm : P ⊢ ptsTo addr .full bs ∗ R) (hlen : bs.length = n)
    (h : Reaches onExit pc (ptsToUninit addr n ∗ R) post) : Reaches onExit pc P post := by
  subst hlen
  exact Reaches.bupd_left (Entails.trans hperm
    (Entails.trans (sepConj_mono (ptsTo_uninit_of_full addr bs) Entails.rfl) (bupd_frame_r _ _))) h

private theorem buf_slot_fh (bufBase : BitVec 64) (cap accLen : Nat) (hle : accLen + 1 ≤ cap)
    (hcap : cap < 2 ^ 64) :
    bufBase + BitVec.ofNat 64 (cap - accLen - 1) =
      bufBase + -(BitVec.ofNat 64 accLen) + BitVec.ofNat 64 (cap - 1) := by
  rw [BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_neg, BitVec.toNat_ofNat]; omega

private theorem buf_prepend_fh (bufBase : BitVec 64) (cap : Nat) (hcap : cap < 2 ^ 64)
    (cap1 : BitVec 64) (hcap1 : cap1 = BitVec.ofNat 64 (cap - 1))
    (d : BitVec 8) (acc : List (BitVec 8)) (hle : acc.length + 1 ≤ cap) :
    (ptsTo (bufBase + -(BitVec.ofNat 64 acc.length) + cap1) .full [d] ∗
      ptsTo (bufBase + BitVec.ofNat 64 (cap - acc.length)) .full acc) =
    ptsTo (bufBase + BitVec.ofNat 64 (cap - (d :: acc).length)) .full (d :: acc) := by
  subst hcap1
  have hcons : d :: acc = [d] ++ acc := rfl
  rw [hcons, ptsTo_append (by simp; omega)]
  simp only [List.length_singleton, List.singleton_append]
  have ha1 : bufBase + BitVec.ofNat 64 (cap - (d :: acc).length) =
      bufBase + -(BitVec.ofNat 64 acc.length) + BitVec.ofNat 64 (cap - 1) := by
    simp only [List.length_cons]
    have : cap - (acc.length + 1) = cap - acc.length - 1 := by omega
    rw [this]; exact buf_slot_fh bufBase cap acc.length hle hcap
  have ha2 : bufBase + BitVec.ofNat 64 (cap - (d :: acc).length) + 1#64 =
      bufBase + BitVec.ofNat 64 (cap - acc.length) := by
    rw [BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [List.length_cons, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [ha1, ← ha1, ha2]

private theorem neg_sub_one_fh (k : Nat) :
    -(BitVec.ofNat 64 k) - 1#64 = -(BitVec.ofNat 64 (k + 1)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_neg, BitVec.toNat_ofNat]; omega

private theorem formatLowerHexNat_length_le_fh {n k : Nat} (h : n < 16 ^ k) (hk : 1 ≤ k) :
    (formatLowerHexNat n).length ≤ k := by
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
    by_cases hlt : n < 16
    · rw [formatLowerHexNat_lt16 hlt]; simp
    · rw [formatLowerHexNat_ge16 (by omega), List.length_append, List.length_singleton]
      have hk' : 1 ≤ k := by cases k with | zero => simp at h; omega | succ _ => omega
      have hdiv : n / 16 < 16 ^ k := by have hpow : 16 ^ (k + 1) = 16 ^ k * 16 := Nat.pow_succ 16 k; omega
      have := ih hdiv hk'; omega

private theorem mov_w_eq (n : Nat) (hn : n < 2 ^ 32) :
    BitVec.zeroExtend 64
      (BitVec.truncate 32
        (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
          BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 n)))) =
    BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_or,
    BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_or]
  omega

public section

abbrev u8LowerHexSym : String := "_RNvXse_NtNtCs2kXltWtc1W_4core3fmt3numhNtB7_8LowerHex3fmt"
abbrev u32LowerHexSym : String := "_RNvXsu_NtNtCs2kXltWtc1W_4core3fmt3nummNtB7_8LowerHex3fmt"

@[expose] def hexLutCtx (pl : LinkPlacement) : SepProp := RODataAtomLoaded hexLutAtom pl
@[expose] def hexPrefixAddr (pl : LinkPlacement) : BitVec 64 := pl.atomAddr hexPrefixAtomId
instance instSepPersistentHexLutCtx (pl : LinkPlacement) : SepPersistent (hexLutCtx pl) := by
  unfold hexLutCtx; infer_instance

/-! ## 1. `<u8 as core::fmt::LowerHex>::fmt` (`116 B`) -/

@[expose] def u8LowerHexCode (pl : LinkPlacement) : SepProp := CodeAtomLoaded u8LowerHexAtom pl
instance instSepPersistentU8LowerHexCode (pl : LinkPlacement) : SepPersistent (u8LowerHexCode pl) := by
  unfold u8LowerHexCode; infer_instance

@[expose] def u8LowerHexPlacementOk (pl : LinkPlacement) : Prop :=
  pl.symAddr u8LowerHexSym = pl.atomAddr u8LowerHexAtom.id ∧
  pl.veneerAt u8LowerHexAtom.id 0x64 = none

@[expose] def fmtU8LowerHexSpec (padStack : Nat) (valPtr fmtPtr : BitVec 64)
    (vdq : Dfrac) (v : BitVec 8) (preFmt : SepProp) (retBool : BitVec 8) (postFmt : SepProp) : AbiSpec where
  stackNeed := 32 + padStack
  pre := fun rb => ⌜rb.x0 = valPtr ∧ rb.x1 = fmtPtr⌝ ∗ ptsToU8 valPtr vdq v ∗ preFmt
  post := fun _ rb' => ⌜rb'.x0.truncate 8 = retBool⌝ ∗ ptsToU8 valPtr vdq v ∗ postFmt

#derive_abi_frames fmtU8LowerHexSpec

end

private theorem u8_hex_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded u8LowerHexAtom pl)
    (hlut : ctx ⊢ RODataAtomLoaded hexLutAtom pl)
    (bufBase : BitVec 64) :
    ∀ (steps : Nat) (n : Nat) (acc : List (BitVec 8)) (rb : MachineRegs),
      n < 16 ^ steps → 1 ≤ steps → acc.length + steps ≤ 2 →
      rb.x9 = bufBase → rb.x10 = pl.atomAddr hexLutAtomId →
      rb.x11 = BitVec.ofNat 64 n → rb.x8 = -(BitVec.ofNat 64 acc.length) →
      Reaches onExit (pl.atomAddr u8LowerHexAtom.id + 0x20#64)
        (ctx ∗ regsOwn rb ∗ ptsToUninit bufBase (2 - acc.length) ∗
          ptsTo (bufBase + BitVec.ofNat 64 (2 - acc.length)) .full acc)
        (fun pc' =>
          ⌜pc' = pl.atomAddr u8LowerHexAtom.id + 0x40#64⌝ ∗
          ∃ₛ rb',
            ⌜CalleeSavedPreserved rb rb' ∧ rb'.x1 = rb.x1 ∧ rb'.x30 = rb.x30 ∧
              rb'.x8 = -(BitVec.ofNat 64 (formatLowerHexNat n ++ acc).length)⌝ ∗
            regsOwn rb' ∗
            ptsToUninit bufBase (2 - (formatLowerHexNat n ++ acc).length) ∗
            ptsTo (bufBase + BitVec.ofNat 64 (2 - (formatLowerHexNat n ++ acc).length)) .full
              (formatLowerHexNat n ++ acc)) := by
  intro steps; induction steps with
  | zero => intro _ _ _ _ h1; omega
  | succ k ih =>
    intro n acc rb hlt _ hlen hx9 hx10 hx11 hx8
    have hn32 : n < 2 ^ 32 := by have : 16 ^ (k + 1) ≤ 16 ^ 2 := Nat.pow_le_pow_right (by omega) (by omega); omega
    have hsplit_u : ptsToUninit bufBase (2 - acc.length) =
        ptsToUninit bufBase (2 - acc.length - 1) ∗ ptsToUninit (bufBase + BitVec.ofNat 64 (2 - acc.length - 1)) 1 := by
      have htmp := ptsToUninit_split bufBase (2 - acc.length - 1) 1 (by omega)
      rwa [show 2 - acc.length - 1 + 1 = 2 - acc.length by omega] at htmp
    have hslot : bufBase + BitVec.ofNat 64 (2 - acc.length - 1) = rb.x9 + rb.x8 + 1#64 := by
      rw [hx9, hx8]; exact buf_slot_fh bufBase 2 acc.length (by omega) (by omega)
    have hmod_eq : (BitVec.ofNat 64 n &&& 15#64).toNat = n % 16 := bv_and15_eq n (by omega)
    have hdup : ctx ⊢ ctx ∗ ptsToU8 (pl.atomAddr hexLutAtomId + (BitVec.ofNat 64 n &&& 15#64))
        .discarded (lowerHexDigit (n % 16)) := by
      refine Entails.trans (by sep_perm : ctx ⊢ ctx ∗ ctx) (sepConj_mono Entails.rfl (Entails.trans hlut ?_))
      have hro := roData_hex_byte_fh pl (BitVec.ofNat 64 n &&& 15#64) (by omega)
      rwa [hmod_eq] at hro
    rw [hsplit_u, hslot]
    refine Reaches.mono_pre (Entails.trans (sepConj_mono hdup Entails.rfl) (by sep_perm)) ?_
    sym_step; sym_step; rw [hx10, hx11]; sym_steps
    have hubfm := ubfm32_shr4_eq n hn32
    have htr8 : BitVec.truncate 8 (BitVec.zeroExtend 64 (lowerHexDigit (n % 16))) = lowerHexDigit (n % 16) := by bv_omega
    rw [hubfm, htr8]
    have hjoin := buf_prepend_fh bufBase 2 (by omega) 1#64 rfl (lowerHexDigit (n % 16)) acc (by omega)
    have hsub1 : rb.x8 - 1#64 = -(BitVec.ofNat 64 (lowerHexDigit (n % 16) :: acc).length) := by
      rw [hx8, List.length_cons]; exact neg_sub_one_fh acc.length
    have htrunc_div : (BitVec.truncate 32 (BitVec.ofNat 64 (n / 16))).toNat = n / 16 := by
      simp only [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
    let rbNext : MachineRegs :=
      { rb with
        x8 := rb.x8 - 1#64, x10 := pl.atomAddr hexLutAtomId,
        x11 := BitVec.zeroExtend 64 (BitVec.truncate 32
          (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
            BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 (n / 16))))),
        x12 := rb.x9 + rb.x8,
        x13 := BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 (n / 16))) }
    sym_branch hnz
    · have hge16 : 16 ≤ n := by
        have hnz' : n / 16 ≠ 0 := by
          intro hz; apply (bne_iff_ne.mp hnz)
          apply BitVec.eq_of_toNat_eq; rw [htrunc_div, hz]; rfl
        omega
      have hk1 : 1 ≤ k := by cases k with | zero => simp at hlt; omega | succ _ => omega
      have hlt' : n / 16 < 16 ^ k := by rw [Nat.pow_succ] at hlt; omega
      rw [formatLowerHexNat_ge16 hge16, List.append_assoc, List.singleton_append]
      have hx11' : rbNext.x11 = BitVec.ofNat 64 (n / 16) := mov_w_eq (n / 16) (by omega)
      have hstep := ih (n / 16) (lowerHexDigit (n % 16) :: acc) rbNext hlt' hk1 (by simp; omega) hx9 rfl hx11' hsub1
      have hjoin_ent :
          ptsTo (rb.x9 + rb.x8 + 1#64) .full [lowerHexDigit (n % 16)] ∗
          ptsTo (bufBase + BitVec.ofNat 64 (2 - acc.length)) .full acc ⊢
          ptsTo (bufBase + BitVec.ofNat 64 (2 - (lowerHexDigit (n % 16) :: acc).length)) .full
            (lowerHexDigit (n % 16) :: acc) := by
        rw [hx9, hx8]; exact Entails.of_eq hjoin
      have hsimd_eq :
          (SimdRegs.mk rb.simd.v0 rb.simd.v1 rb.simd.v2 rb.simd.v3 rb.simd.v4 rb.simd.v5 rb.simd.v6 rb.simd.v7
            rb.simd.v8 rb.simd.v9 rb.simd.v10 rb.simd.v11 rb.simd.v12 rb.simd.v13 rb.simd.v14 rb.simd.v15
            rb.simd.v16 rb.simd.v17 rb.simd.v18 rb.simd.v19 rb.simd.v20 rb.simd.v21 rb.simd.v22 rb.simd.v23
            rb.simd.v24 rb.simd.v25 rb.simd.v26 rb.simd.v27 rb.simd.v28 rb.simd.v29 rb.simd.v30 rb.simd.v31) =
          rb.simd := rfl
      rw [hsimd_eq]
      refine Reaches.mono_pre
        (Entails.trans (by sep_perm : _ ⊢
            (ptsTo (rb.x9 + rb.x8 + 1#64) .full [lowerHexDigit (n % 16)] ∗
              ptsTo (bufBase + BitVec.ofNat 64 (2 - acc.length)) .full acc) ∗
            (ctx ∗ regsOwn rbNext ∗ ptsToUninit bufBase (2 - acc.length - 1) ∗
              ptsToU8 (pl.atomAddr hexLutAtomId + (BitVec.ofNat 64 n &&& 15#64)) .discarded (lowerHexDigit (n % 16))))
          (Entails.trans (sepConj_mono hjoin_ent Entails.rfl)
            (by rw [show 2 - acc.length - 1 = 2 - (lowerHexDigit (n % 16) :: acc).length by simp; omega]; sep_frame)))
        (Reaches.mono_post (fun pc' => ?_) hstep)
      refine sepConj_mono Entails.rfl (sepExists_mono fun rb' => ?_)
      exact sepConj_mono (pure_elim fun ⟨hcs', h1', h30', h8'⟩ =>
        pure_intro ⟨CalleeSavedPreserved.trans (by constructor <;> rfl) hcs', h1', h30', h8'⟩) Entails.rfl
    · have hlt16 : n < 16 := by
        have hz : (BitVec.truncate 32 (BitVec.ofNat 64 (n / 16))).toNat = 0 := by
          have := congrArg BitVec.toNat (by simpa using hnz); simpa using this
        omega
      rw [formatLowerHexNat_lt16 hlt16, List.singleton_append]
      have hmodn : n % 16 = n := Nat.mod_eq_of_lt hlt16
      simp only [hmodn] at hjoin hsub1 ⊢
      have hsimd_eq :
          (SimdRegs.mk rb.simd.v0 rb.simd.v1 rb.simd.v2 rb.simd.v3 rb.simd.v4 rb.simd.v5 rb.simd.v6 rb.simd.v7
            rb.simd.v8 rb.simd.v9 rb.simd.v10 rb.simd.v11 rb.simd.v12 rb.simd.v13 rb.simd.v14 rb.simd.v15
            rb.simd.v16 rb.simd.v17 rb.simd.v18 rb.simd.v19 rb.simd.v20 rb.simd.v21 rb.simd.v22 rb.simd.v23
            rb.simd.v24 rb.simd.v25 rb.simd.v26 rb.simd.v27 rb.simd.v28 rb.simd.v29 rb.simd.v30 rb.simd.v31) =
          rb.simd := rfl
      rw [hsimd_eq]
      have hjoin_ent :
          ptsTo (rb.x9 + rb.x8 + 1#64) .full [lowerHexDigit n] ∗
          ptsTo (bufBase + BitVec.ofNat 64 (2 - acc.length)) .full acc ⊢
          ptsTo (bufBase + BitVec.ofNat 64 (2 - (lowerHexDigit n :: acc).length)) .full
            (lowerHexDigit n :: acc) := by
        rw [hx9, hx8]; exact Entails.of_eq hjoin
      refine Reaches.mono_pre ?_ (Reaches.refl_post _ _ _)
      refine Entails.trans (by sep_perm : _ ⊢ emp ∗ _) (sepConj_mono (pure_intro rfl) ?_)
      refine Entails.trans ?_ (sepExists_intro _ rbNext)
      refine Entails.trans (by sep_perm : _ ⊢ emp ∗ regsOwn rbNext ∗ _)
        (sepConj_mono (pure_intro ⟨by constructor <;> rfl, rfl, rfl, hsub1⟩) (sepConj_mono Entails.rfl ?_))
      refine Entails.trans (by sep_perm : _ ⊢
          (ptsTo (rb.x9 + rb.x8 + 1#64) .full [lowerHexDigit n] ∗
            ptsTo (bufBase + BitVec.ofNat 64 (2 - acc.length)) .full acc) ∗
          (ptsToUninit bufBase (2 - acc.length - 1) ∗
            ctx ∗ ptsToU8 (pl.atomAddr hexLutAtomId + (BitVec.ofNat 64 n &&& 15#64)) .discarded (lowerHexDigit n)))
        (Entails.trans (sepConj_mono hjoin_ent Entails.rfl)
          (by rw [show 2 - acc.length - 1 = 2 - (lowerHexDigit n :: acc).length by simp; omega]; sep_frame))

public section

@[fn_spec "_RNvXse_NtNtCs2kXltWtc1W_4core3fmt3numhNtB7_8LowerHex3fmt"]
theorem fmt_u8_lower_hex_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (padStack : Nat) (valPtr fmtPtr : BitVec 64) (vdq : Dfrac) (v : BitVec 8)
    (preFmt : SepProp) (retBool : BitVec 8) (postFmt : SepProp)
    (hpl : u8LowerHexPlacementOk pl)
    (hcode : ctx ⊢ u8LowerHexCode pl)
    (hlut : ctx ⊢ hexLutCtx pl)
    (hpad : AbiCallOk onExit (pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integral") ctx
      (padIntegralParamSpec padStack fmtPtr (hexPrefixAddr pl) (formatLowerHexNat v.toNat) preFmt retBool postFmt)) :
    AbiCallOk onExit (pl.symAddr u8LowerHexSym) ctx
      (fmtU8LowerHexSpec padStack valPtr fmtPtr vdq v preFmt retBool postFmt) := by
  obtain ⟨hsym, hven64⟩ := hpl
  unfold u8LowerHexCode at hcode; unfold hexLutCtx at hlut; unfold hexPrefixAddr at hpad
  rw [hsym]
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [fmtU8LowerHexSpec]
  refine Reaches.mono_pre
    (P' := ⌜rb0.x0 = valPtr ∧ rb0.x1 = fmtPtr⌝ ∗
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (32 + padStack) ∗ ptsToU8 valPtr vdq v ∗ preFmt))
    (by sep_perm) (Reaches.pure_left fun ⟨hx0, hx1⟩ => ?_)
  rw [← hx0]
  sym_stack_alloc 32
  sym_steps 7
  let bufBase : BitVec 64 := rb0.sp - 32#64 + 14#64
  have hbuf_eq : rb0.sp - 32#64 + 16#64 - 2#64 = bufBase := by dsimp [bufBase]; bv_omega
  have hsplit_sp : ptsToUninit (rb0.sp - 32#64) 16 =
      ptsToUninit (rb0.sp - 32#64) 14 ∗ ptsToUninit bufBase 2 :=
    ptsToUninit_split (rb0.sp - 32#64) 14 2 (by omega)
  let rbStart : MachineRegs :=
    { rb0 with
      x8 := 0#64, x9 := bufBase, x10 := pl.atomAddr hexLutAtomId,
      x11 := BitVec.zeroExtend 64 v, x29 := rb0.sp - 32#64 + 16#64, sp := rb0.sp - 32#64 }
  have hloop := u8_hex_loop (onExit := onExit) hcode hlut bufBase 2 v.toNat [] rbStart
    (by have := v.isLt; omega) (by omega) (by simp) rfl rfl
    (by apply BitVec.eq_of_toNat_eq; simp [rbStart, BitVec.zeroExtend, BitVec.toNat_setWidth]) rfl
  simp only [List.append_nil, List.length_nil, Nat.sub_zero] at hloop
  have hsimd_eq :
      (SimdRegs.mk rb0.simd.v0 rb0.simd.v1 rb0.simd.v2 rb0.simd.v3 rb0.simd.v4 rb0.simd.v5 rb0.simd.v6 rb0.simd.v7
        rb0.simd.v8 rb0.simd.v9 rb0.simd.v10 rb0.simd.v11 rb0.simd.v12 rb0.simd.v13 rb0.simd.v14 rb0.simd.v15
        rb0.simd.v16 rb0.simd.v17 rb0.simd.v18 rb0.simd.v19 rb0.simd.v20 rb0.simd.v21 rb0.simd.v22 rb0.simd.v23
        rb0.simd.v24 rb0.simd.v25 rb0.simd.v26 rb0.simd.v27 rb0.simd.v28 rb0.simd.v29 rb0.simd.v30 rb0.simd.v31) =
      rb0.simd := rfl
  rw [hsimd_eq, hbuf_eq, hsplit_sp]
  have hemp : ptsTo (bufBase + BitVec.ofNat 64 2) .full [] = emp := ptsTo_nil _ _
  refine Reaches.mono_pre
    (Entails.trans (by sep_perm : _ ⊢ emp ∗ _)
      (Entails.trans (sepConj_mono (Entails.of_eq hemp.symm) Entails.rfl) (by sep_perm)))
    (Reaches.bind (Reaches.frame
      (ctx ∗ StackBelow (rb0.sp - 32#64) (32 + padStack - 32) ∗
        ptsTo (rb0.sp - 32#64 + 16#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        ptsToUninit (rb0.sp - 32#64) 14 ∗ ptsToU8 rb0.x0 vdq v ∗ preFmt) hloop) fun pc' => ?_)
  refine Reaches.mono_pre (Entails.of_eq (sepConj_assoc _ _ _)) (Reaches.pure_left fun hpc' => ?_)
  rw [hpc']
  refine Reaches.mono_pre (Entails.of_eq (sepExists_sepConj_left _ _)) (Reaches.exists_left fun rb1 => ?_)
  refine Reaches.mono_pre (Entails.of_eq (sepConj_assoc _ _ _)) (Reaches.pure_left fun ⟨hcs1, h1', h30', h8'⟩ => ?_)
  have hlen_le : (formatLowerHexNat v.toNat).length ≤ 2 :=
    formatLowerHexNat_length_le_fh (by have := v.isLt; omega) (by omega)
  have hx1_1 : rb1.x1 = fmtPtr := h1'.trans hx1
  have hx29_1 : rb1.x29 = rb0.sp - 32#64 + 16#64 := hcs1.x29_eq
  have hsp_1 : rb1.sp = rb0.sp - 32#64 := hcs1.sp_eq
  have hrb1 : rb1 = { rb1 with
      x1 := fmtPtr, x8 := -(BitVec.ofNat 64 (formatLowerHexNat v.toNat).length),
      x29 := rb0.sp - 32#64 + 16#64, sp := rb0.sp - 32#64 } := by
    cases rb1; simp_all
  rw [hrb1]
  sym_steps
  have hneg : 0#64 - -(BitVec.ofNat 64 (formatLowerHexNat v.toNat).length) =
      BitVec.ofNat 64 (formatLowerHexNat v.toNat).length := by bv_omega
  have hptr : rb0.sp - 32#64 + 16#64 - 2#64 + -(BitVec.ofNat 64 (formatLowerHexNat v.toNat).length) + 2#64 =
      bufBase + BitVec.ofNat 64 (2 - (formatLowerHexNat v.toNat).length) := by
    rw [hbuf_eq, BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_neg, BitVec.toNat_ofNat]; omega
  rw [hneg, hptr]
  dsimp only [padIntegralParamSpec] at hpad
  sym_call (hpad)
  apply Reaches.assert_pure (φ := rb_ret.x0.truncate 8 = retBool) (by sep_frame); intro hret
  sym_steps
  refine uninit_of_ptsTo_fh
    (addr := bufBase + BitVec.ofNat 64 (2 - (formatLowerHexNat v.toNat).length))
    (bs := formatLowerHexNat v.toNat) (n := (formatLowerHexNat v.toNat).length)
    (by sep_perm) rfl ?_
  have hm_buf : ptsToUninit bufBase (2 - (formatLowerHexNat v.toNat).length) ∗
      ptsToUninit (bufBase + BitVec.ofNat 64 (2 - (formatLowerHexNat v.toNat).length))
        (formatLowerHexNat v.toNat).length ⊢ ptsToUninit bufBase 2 := by
    have h := (ptsToUninit_split bufBase (2 - (formatLowerHexNat v.toNat).length)
      (formatLowerHexNat v.toNat).length (by omega)).symm
    rw [show 2 - (formatLowerHexNat v.toNat).length + (formatLowerHexNat v.toNat).length = 2 by omega] at h
    rw [← h]; exact Entails.rfl
  have hm_all : ptsToUninit (rb0.sp - 32#64) 14 ∗ ptsToUninit bufBase 2 ⊢ ptsToUninit (rb0.sp - 32#64) 16 := by
    rw [← hsplit_sp]; exact Entails.rfl
  refine Reaches.mono_pre (P' := ptsToUninit (rb0.sp - 32#64) 16 ∗ _)
    (Entails.trans (by sep_perm) (sepConj_mono (Entails.trans (sepConj_mono Entails.rfl hm_buf) hm_all) Entails.rfl)) ?_
  sym_stack_free
  sym_ret!

/-! ## 2. `<u32 as core::fmt::LowerHex>::fmt` (`116 B`) -/

@[expose] def u32LowerHexCode (pl : LinkPlacement) : SepProp := CodeAtomLoaded u32LowerHexAtom pl
instance instSepPersistentU32LowerHexCode (pl : LinkPlacement) : SepPersistent (u32LowerHexCode pl) := by
  unfold u32LowerHexCode; infer_instance

@[expose] def u32LowerHexPlacementOk (pl : LinkPlacement) : Prop :=
  pl.symAddr u32LowerHexSym = pl.atomAddr u32LowerHexAtom.id ∧
  pl.veneerAt u32LowerHexAtom.id 0x64 = none

@[expose] def fmtU32LowerHexSpec (padStack : Nat) (valPtr fmtPtr : BitVec 64)
    (vdq : Dfrac) (v : BitVec 32) (preFmt : SepProp) (retBool : BitVec 8) (postFmt : SepProp) : AbiSpec where
  stackNeed := 32 + padStack
  pre := fun rb => ⌜rb.x0 = valPtr ∧ rb.x1 = fmtPtr⌝ ∗ ptsToU32 valPtr vdq v ∗ preFmt
  post := fun _ rb' => ⌜rb'.x0.truncate 8 = retBool⌝ ∗ ptsToU32 valPtr vdq v ∗ postFmt

#derive_abi_frames fmtU32LowerHexSpec

end

private theorem u32_hex_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded u32LowerHexAtom pl)
    (hlut : ctx ⊢ RODataAtomLoaded hexLutAtom pl)
    (bufBase : BitVec 64) :
    ∀ (steps : Nat) (n : Nat) (acc : List (BitVec 8)) (rb : MachineRegs),
      n < 16 ^ steps → n < 2 ^ 32 → 1 ≤ steps → acc.length + steps ≤ 8 →
      rb.x9 = bufBase → rb.x10 = pl.atomAddr hexLutAtomId →
      rb.x11 = BitVec.ofNat 64 n → rb.x8 = -(BitVec.ofNat 64 acc.length) →
      Reaches onExit (pl.atomAddr u32LowerHexAtom.id + 0x20#64)
        (ctx ∗ regsOwn rb ∗ ptsToUninit bufBase (8 - acc.length) ∗
          ptsTo (bufBase + BitVec.ofNat 64 (8 - acc.length)) .full acc)
        (fun pc' =>
          ⌜pc' = pl.atomAddr u32LowerHexAtom.id + 0x40#64⌝ ∗
          ∃ₛ rb',
            ⌜CalleeSavedPreserved rb rb' ∧ rb'.x1 = rb.x1 ∧ rb'.x30 = rb.x30 ∧
              rb'.x8 = -(BitVec.ofNat 64 (formatLowerHexNat n ++ acc).length)⌝ ∗
            regsOwn rb' ∗
            ptsToUninit bufBase (8 - (formatLowerHexNat n ++ acc).length) ∗
            ptsTo (bufBase + BitVec.ofNat 64 (8 - (formatLowerHexNat n ++ acc).length)) .full
              (formatLowerHexNat n ++ acc)) := by
  intro steps; induction steps with
  | zero => intro _ _ _ _ _ _ h1; omega
  | succ k ih =>
    intro n acc rb hlt hn32 _ hlen hx9 hx10 hx11 hx8
    have hsplit_u : ptsToUninit bufBase (8 - acc.length) =
        ptsToUninit bufBase (8 - acc.length - 1) ∗ ptsToUninit (bufBase + BitVec.ofNat 64 (8 - acc.length - 1)) 1 := by
      have htmp := ptsToUninit_split bufBase (8 - acc.length - 1) 1 (by omega)
      rwa [show 8 - acc.length - 1 + 1 = 8 - acc.length by omega] at htmp
    have hslot : bufBase + BitVec.ofNat 64 (8 - acc.length - 1) = rb.x9 + rb.x8 + 7#64 := by
      rw [hx9, hx8]; exact buf_slot_fh bufBase 8 acc.length (by omega) (by omega)
    have hmod_eq : (BitVec.ofNat 64 n &&& 15#64).toNat = n % 16 := bv_and15_eq n (by omega)
    have hdup : ctx ⊢ ctx ∗ ptsToU8 (pl.atomAddr hexLutAtomId + (BitVec.ofNat 64 n &&& 15#64))
        .discarded (lowerHexDigit (n % 16)) := by
      refine Entails.trans (by sep_perm : ctx ⊢ ctx ∗ ctx) (sepConj_mono Entails.rfl (Entails.trans hlut ?_))
      have hro := roData_hex_byte_fh pl (BitVec.ofNat 64 n &&& 15#64) (by omega)
      rwa [hmod_eq] at hro
    rw [hsplit_u, hslot]
    refine Reaches.mono_pre (Entails.trans (sepConj_mono hdup Entails.rfl) (by sep_perm)) ?_
    sym_step; sym_step; rw [hx10, hx11]; sym_steps
    have hubfm := ubfm32_shr4_eq n hn32
    have htr8 : BitVec.truncate 8 (BitVec.zeroExtend 64 (lowerHexDigit (n % 16))) = lowerHexDigit (n % 16) := by bv_omega
    rw [hubfm, htr8]
    have hjoin := buf_prepend_fh bufBase 8 (by omega) 7#64 rfl (lowerHexDigit (n % 16)) acc (by omega)
    have hsub1 : rb.x8 - 1#64 = -(BitVec.ofNat 64 (lowerHexDigit (n % 16) :: acc).length) := by
      rw [hx8, List.length_cons]; exact neg_sub_one_fh acc.length
    have htrunc_div : (BitVec.truncate 32 (BitVec.ofNat 64 (n / 16))).toNat = n / 16 := by
      simp only [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
    let rbNext : MachineRegs :=
      { rb with
        x8 := rb.x8 - 1#64, x10 := pl.atomAddr hexLutAtomId,
        x11 := BitVec.zeroExtend 64 (BitVec.truncate 32
          (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
            BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 (n / 16))))),
        x12 := rb.x9 + rb.x8,
        x13 := BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 (n / 16))) }
    sym_branch hnz
    · have hge16 : 16 ≤ n := by
        have hnz' : n / 16 ≠ 0 := by
          intro hz; apply (bne_iff_ne.mp hnz)
          apply BitVec.eq_of_toNat_eq; rw [htrunc_div, hz]; rfl
        omega
      have hk1 : 1 ≤ k := by cases k with | zero => simp at hlt; omega | succ _ => omega
      have hlt' : n / 16 < 16 ^ k := by rw [Nat.pow_succ] at hlt; omega
      rw [formatLowerHexNat_ge16 hge16, List.append_assoc, List.singleton_append]
      have hx11' : rbNext.x11 = BitVec.ofNat 64 (n / 16) := mov_w_eq (n / 16) (by omega)
      have hstep := ih (n / 16) (lowerHexDigit (n % 16) :: acc) rbNext hlt' (by omega) hk1 (by simp; omega) hx9 rfl hx11' hsub1
      have hjoin_ent :
          ptsTo (rb.x9 + rb.x8 + 7#64) .full [lowerHexDigit (n % 16)] ∗
          ptsTo (bufBase + BitVec.ofNat 64 (8 - acc.length)) .full acc ⊢
          ptsTo (bufBase + BitVec.ofNat 64 (8 - (lowerHexDigit (n % 16) :: acc).length)) .full
            (lowerHexDigit (n % 16) :: acc) := by
        rw [hx9, hx8]; exact Entails.of_eq hjoin
      have hsimd_eq :
          (SimdRegs.mk rb.simd.v0 rb.simd.v1 rb.simd.v2 rb.simd.v3 rb.simd.v4 rb.simd.v5 rb.simd.v6 rb.simd.v7
            rb.simd.v8 rb.simd.v9 rb.simd.v10 rb.simd.v11 rb.simd.v12 rb.simd.v13 rb.simd.v14 rb.simd.v15
            rb.simd.v16 rb.simd.v17 rb.simd.v18 rb.simd.v19 rb.simd.v20 rb.simd.v21 rb.simd.v22 rb.simd.v23
            rb.simd.v24 rb.simd.v25 rb.simd.v26 rb.simd.v27 rb.simd.v28 rb.simd.v29 rb.simd.v30 rb.simd.v31) =
          rb.simd := rfl
      rw [hsimd_eq]
      refine Reaches.mono_pre
        (Entails.trans (by sep_perm : _ ⊢
            (ptsTo (rb.x9 + rb.x8 + 7#64) .full [lowerHexDigit (n % 16)] ∗
              ptsTo (bufBase + BitVec.ofNat 64 (8 - acc.length)) .full acc) ∗
            (ctx ∗ regsOwn rbNext ∗ ptsToUninit bufBase (8 - acc.length - 1) ∗
              ptsToU8 (pl.atomAddr hexLutAtomId + (BitVec.ofNat 64 n &&& 15#64)) .discarded (lowerHexDigit (n % 16))))
          (Entails.trans (sepConj_mono hjoin_ent Entails.rfl)
            (by rw [show 8 - acc.length - 1 = 8 - (lowerHexDigit (n % 16) :: acc).length by simp; omega]; sep_frame)))
        (Reaches.mono_post (fun pc' => ?_) hstep)
      refine sepConj_mono Entails.rfl (sepExists_mono fun rb' => ?_)
      exact sepConj_mono (pure_elim fun ⟨hcs', h1', h30', h8'⟩ =>
        pure_intro ⟨CalleeSavedPreserved.trans (by constructor <;> rfl) hcs', h1', h30', h8'⟩) Entails.rfl
    · have hlt16 : n < 16 := by
        have hz : (BitVec.truncate 32 (BitVec.ofNat 64 (n / 16))).toNat = 0 := by
          have := congrArg BitVec.toNat (by simpa using hnz); simpa using this
        omega
      rw [formatLowerHexNat_lt16 hlt16, List.singleton_append]
      have hmodn : n % 16 = n := Nat.mod_eq_of_lt hlt16
      simp only [hmodn] at hjoin hsub1 ⊢
      have hsimd_eq :
          (SimdRegs.mk rb.simd.v0 rb.simd.v1 rb.simd.v2 rb.simd.v3 rb.simd.v4 rb.simd.v5 rb.simd.v6 rb.simd.v7
            rb.simd.v8 rb.simd.v9 rb.simd.v10 rb.simd.v11 rb.simd.v12 rb.simd.v13 rb.simd.v14 rb.simd.v15
            rb.simd.v16 rb.simd.v17 rb.simd.v18 rb.simd.v19 rb.simd.v20 rb.simd.v21 rb.simd.v22 rb.simd.v23
            rb.simd.v24 rb.simd.v25 rb.simd.v26 rb.simd.v27 rb.simd.v28 rb.simd.v29 rb.simd.v30 rb.simd.v31) =
          rb.simd := rfl
      rw [hsimd_eq]
      have hjoin_ent :
          ptsTo (rb.x9 + rb.x8 + 7#64) .full [lowerHexDigit n] ∗
          ptsTo (bufBase + BitVec.ofNat 64 (8 - acc.length)) .full acc ⊢
          ptsTo (bufBase + BitVec.ofNat 64 (8 - (lowerHexDigit n :: acc).length)) .full
            (lowerHexDigit n :: acc) := by
        rw [hx9, hx8]; exact Entails.of_eq hjoin
      refine Reaches.mono_pre ?_ (Reaches.refl_post _ _ _)
      refine Entails.trans (by sep_perm : _ ⊢ emp ∗ _) (sepConj_mono (pure_intro rfl) ?_)
      refine Entails.trans ?_ (sepExists_intro _ rbNext)
      refine Entails.trans (by sep_perm : _ ⊢ emp ∗ regsOwn rbNext ∗ _)
        (sepConj_mono (pure_intro ⟨by constructor <;> rfl, rfl, rfl, hsub1⟩) (sepConj_mono Entails.rfl ?_))
      refine Entails.trans (by sep_perm : _ ⊢
          (ptsTo (rb.x9 + rb.x8 + 7#64) .full [lowerHexDigit n] ∗
            ptsTo (bufBase + BitVec.ofNat 64 (8 - acc.length)) .full acc) ∗
          (ptsToUninit bufBase (8 - acc.length - 1) ∗
            ctx ∗ ptsToU8 (pl.atomAddr hexLutAtomId + (BitVec.ofNat 64 n &&& 15#64)) .discarded (lowerHexDigit n)))
        (Entails.trans (sepConj_mono hjoin_ent Entails.rfl)
          (by rw [show 8 - acc.length - 1 = 8 - (lowerHexDigit n :: acc).length by simp; omega]; sep_frame))

public section

@[fn_spec "_RNvXsu_NtNtCs2kXltWtc1W_4core3fmt3nummNtB7_8LowerHex3fmt"]
theorem fmt_u32_lower_hex_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (padStack : Nat) (valPtr fmtPtr : BitVec 64) (vdq : Dfrac) (v : BitVec 32)
    (preFmt : SepProp) (retBool : BitVec 8) (postFmt : SepProp)
    (hpl : u32LowerHexPlacementOk pl)
    (hcode : ctx ⊢ u32LowerHexCode pl)
    (hlut : ctx ⊢ hexLutCtx pl)
    (hpad : AbiCallOk onExit (pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integral") ctx
      (padIntegralParamSpec padStack fmtPtr (hexPrefixAddr pl) (formatLowerHexNat v.toNat) preFmt retBool postFmt)) :
    AbiCallOk onExit (pl.symAddr u32LowerHexSym) ctx
      (fmtU32LowerHexSpec padStack valPtr fmtPtr vdq v preFmt retBool postFmt) := by
  obtain ⟨hsym, hven64⟩ := hpl
  unfold u32LowerHexCode at hcode; unfold hexLutCtx at hlut; unfold hexPrefixAddr at hpad
  rw [hsym]
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [fmtU32LowerHexSpec]
  refine Reaches.mono_pre
    (P' := ⌜rb0.x0 = valPtr ∧ rb0.x1 = fmtPtr⌝ ∗
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (32 + padStack) ∗ ptsToU32 valPtr vdq v ∗ preFmt))
    (by sep_perm) (Reaches.pure_left fun ⟨hx0, hx1⟩ => ?_)
  rw [← hx0]
  sym_stack_alloc 32
  sym_steps 7
  let bufBase : BitVec 64 := rb0.sp - 32#64 + 8#64
  have hsplit_sp : ptsToUninit (rb0.sp - 32#64) 16 =
      ptsToUninit (rb0.sp - 32#64) 8 ∗ ptsToUninit bufBase 8 :=
    ptsToUninit_split (rb0.sp - 32#64) 8 8 (by omega)
  let rbStart : MachineRegs :=
    { rb0 with
      x8 := 0#64, x9 := bufBase, x10 := pl.atomAddr hexLutAtomId,
      x11 := BitVec.zeroExtend 64 v, x29 := rb0.sp - 32#64 + 16#64, sp := rb0.sp - 32#64 }
  have hloop := u32_hex_loop (onExit := onExit) hcode hlut bufBase 8 v.toNat [] rbStart
    (by have := v.isLt; omega) v.isLt (by omega) (by simp) rfl rfl
    (by apply BitVec.eq_of_toNat_eq; simp [rbStart, BitVec.zeroExtend, BitVec.toNat_setWidth]) rfl
  simp only [List.append_nil, List.length_nil, Nat.sub_zero] at hloop
  have hsimd_eq :
      (SimdRegs.mk rb0.simd.v0 rb0.simd.v1 rb0.simd.v2 rb0.simd.v3 rb0.simd.v4 rb0.simd.v5 rb0.simd.v6 rb0.simd.v7
        rb0.simd.v8 rb0.simd.v9 rb0.simd.v10 rb0.simd.v11 rb0.simd.v12 rb0.simd.v13 rb0.simd.v14 rb0.simd.v15
        rb0.simd.v16 rb0.simd.v17 rb0.simd.v18 rb0.simd.v19 rb0.simd.v20 rb0.simd.v21 rb0.simd.v22 rb0.simd.v23
        rb0.simd.v24 rb0.simd.v25 rb0.simd.v26 rb0.simd.v27 rb0.simd.v28 rb0.simd.v29 rb0.simd.v30 rb0.simd.v31) =
      rb0.simd := rfl
  rw [hsimd_eq, hsplit_sp]
  have hemp : ptsTo (bufBase + BitVec.ofNat 64 8) .full [] = emp := ptsTo_nil _ _
  refine Reaches.mono_pre
    (Entails.trans (by sep_perm : _ ⊢ emp ∗ _)
      (Entails.trans (sepConj_mono (Entails.of_eq hemp.symm) Entails.rfl) (by sep_perm)))
    (Reaches.bind (Reaches.frame
      (ctx ∗ StackBelow (rb0.sp - 32#64) (32 + padStack - 32) ∗
        ptsTo (rb0.sp - 32#64 + 16#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        ptsToUninit (rb0.sp - 32#64) 8 ∗ ptsToU32 rb0.x0 vdq v ∗ preFmt) hloop) fun pc' => ?_)
  refine Reaches.mono_pre (Entails.of_eq (sepConj_assoc _ _ _)) (Reaches.pure_left fun hpc' => ?_)
  rw [hpc']
  refine Reaches.mono_pre (Entails.of_eq (sepExists_sepConj_left _ _)) (Reaches.exists_left fun rb1 => ?_)
  refine Reaches.mono_pre (Entails.of_eq (sepConj_assoc _ _ _)) (Reaches.pure_left fun ⟨hcs1, h1', h30', h8'⟩ => ?_)
  have hlen_le : (formatLowerHexNat v.toNat).length ≤ 8 :=
    formatLowerHexNat_length_le_fh (by have := v.isLt; omega) (by omega)
  have hx1_1 : rb1.x1 = fmtPtr := h1'.trans hx1
  have hx29_1 : rb1.x29 = rb0.sp - 32#64 + 16#64 := hcs1.x29_eq
  have hsp_1 : rb1.sp = rb0.sp - 32#64 := hcs1.sp_eq
  have hrb1 : rb1 = { rb1 with
      x1 := fmtPtr, x8 := -(BitVec.ofNat 64 (formatLowerHexNat v.toNat).length),
      x29 := rb0.sp - 32#64 + 16#64, sp := rb0.sp - 32#64 } := by
    cases rb1; simp_all
  rw [hrb1]
  sym_steps
  have hneg : 0#64 - -(BitVec.ofNat 64 (formatLowerHexNat v.toNat).length) =
      BitVec.ofNat 64 (formatLowerHexNat v.toNat).length := by bv_omega
  have hptr : rb0.sp - 32#64 + 8#64 + -(BitVec.ofNat 64 (formatLowerHexNat v.toNat).length) + 8#64 =
      bufBase + BitVec.ofNat 64 (8 - (formatLowerHexNat v.toNat).length) := by
    dsimp only [bufBase]; rw [BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_neg, BitVec.toNat_ofNat]; omega
  rw [hneg, hptr]
  dsimp only [padIntegralParamSpec] at hpad
  sym_call (hpad)
  apply Reaches.assert_pure (φ := rb_ret.x0.truncate 8 = retBool) (by sep_frame); intro hret
  sym_steps
  refine uninit_of_ptsTo_fh
    (addr := bufBase + BitVec.ofNat 64 (8 - (formatLowerHexNat v.toNat).length))
    (bs := formatLowerHexNat v.toNat) (n := (formatLowerHexNat v.toNat).length)
    (by sep_perm) rfl ?_
  have hm_buf : ptsToUninit bufBase (8 - (formatLowerHexNat v.toNat).length) ∗
      ptsToUninit (bufBase + BitVec.ofNat 64 (8 - (formatLowerHexNat v.toNat).length))
        (formatLowerHexNat v.toNat).length ⊢ ptsToUninit bufBase 8 := by
    have h := (ptsToUninit_split bufBase (8 - (formatLowerHexNat v.toNat).length)
      (formatLowerHexNat v.toNat).length (by omega)).symm
    rw [show 8 - (formatLowerHexNat v.toNat).length + (formatLowerHexNat v.toNat).length = 8 by omega] at h
    rw [← h]; exact Entails.rfl
  have hm_all : ptsToUninit (rb0.sp - 32#64) 8 ∗ ptsToUninit bufBase 8 ⊢ ptsToUninit (rb0.sp - 32#64) 16 := by
    rw [← hsplit_sp]; exact Entails.rfl
  refine Reaches.mono_pre (P' := ptsToUninit (rb0.sp - 32#64) 16 ∗ _)
    (Entails.trans (by sep_perm) (sepConj_mono (Entails.trans (sepConj_mono Entails.rfl hm_buf) hm_all) Entails.rfl)) ?_
  sym_stack_free
  sym_ret!

end

end VerifiedLibraries.RustStd
