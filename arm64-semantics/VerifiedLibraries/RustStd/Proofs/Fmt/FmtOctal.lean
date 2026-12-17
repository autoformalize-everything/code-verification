/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.RustStd.Proofs.Fmt.FmtNumParam
public import VerifiedLibraries.RustStd.Generated.RustStdAtoms

/-!
# Octal Formatting Specs: `u16` and `u32` (`VerifiedLibraries.RustStd.Proofs.Fmt.FmtOctal`)

Verifies the 32-bit shift octal digit formatting loops for `<u16 as core::fmt::Octal>::fmt`
and `<u32 as core::fmt::Octal>::fmt` against `cst8_off40Atom` (`"01234567"`), delegating
padding to `Formatter::pad_integral` via `padIntegralParamSpec`.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink

public abbrev octalLutAtom : ObjDataAtom := cst8_off40Atom
public abbrev octalLutAtomId : AtomId := cst8_off40AtomId
public abbrev octalPrefixAtomId : AtomId := lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_387AtomId

public abbrev u16OctalAtom : CodeAtom := rNvXsk_NtNtCs2kXltWtc1W_4core3fmt3numtNtB7_5Octal3fmtAtom
public abbrev u32OctalAtom : CodeAtom := rNvXss_NtNtCs2kXltWtc1W_4core3fmt3nummNtB7_5Octal3fmtAtom

public section

@[expose] def u16OctalSym : String := "_RNvXsk_NtNtCs2kXltWtc1W_4core3fmt3numtNtB7_5Octal3fmt"
@[expose] def u32OctalSym : String := "_RNvXss_NtNtCs2kXltWtc1W_4core3fmt3nummNtB7_5Octal3fmt"

@[expose] def octalLutCtx (pl : LinkPlacement) : SepProp := RODataAtomLoaded octalLutAtom pl
instance instSepPersistentOctalLutCtx (pl : LinkPlacement) : SepPersistent (octalLutCtx pl) :=
  inferInstanceAs (SepPersistent (RODataAtomLoaded _ _))
@[expose] def octalPrefixAddr (pl : LinkPlacement) : BitVec 64 := pl.atomAddr octalPrefixAtomId

@[expose] def u16OctalCode (pl : LinkPlacement) : SepProp := CodeAtomLoaded u16OctalAtom pl
instance instSepPersistentU16OctalCode (pl : LinkPlacement) : SepPersistent (u16OctalCode pl) :=
  inferInstanceAs (SepPersistent (CodeAtomLoaded _ _))
@[expose] def u16OctalPlacementOk (pl : LinkPlacement) : Prop :=
  pl.symAddr u16OctalSym = pl.atomAddr u16OctalAtom.id ∧ pl.veneerAt u16OctalAtom.id 0x64 = none

@[expose] def u32OctalCode (pl : LinkPlacement) : SepProp := CodeAtomLoaded u32OctalAtom pl
instance instSepPersistentU32OctalCode (pl : LinkPlacement) : SepPersistent (u32OctalCode pl) :=
  inferInstanceAs (SepPersistent (CodeAtomLoaded _ _))
@[expose] def u32OctalPlacementOk (pl : LinkPlacement) : Prop :=
  pl.symAddr u32OctalSym = pl.atomAddr u32OctalAtom.id ∧ pl.veneerAt u32OctalAtom.id 0x64 = none

@[expose] def fmtU16OctalSpec (padStack : Nat) (valPtr fmtPtr : BitVec 64) (vdq : Dfrac) (v : BitVec 16)
    (preFmt : SepProp) (retBool : BitVec 8) (postFmt : SepProp) : AbiSpec where
  stackNeed := 32 + padStack
  pre rb :=
    ⌜rb.x0 = valPtr ∧ rb.x1 = fmtPtr⌝ ∗ ptsToU16 valPtr vdq v ∗ preFmt
  post _ rb :=
    ⌜BitVec.truncate 8 rb.x0 = retBool⌝ ∗ ptsToU16 valPtr vdq v ∗ postFmt

#derive_abi_frames fmtU16OctalSpec

@[expose] def fmtU32OctalSpec (padStack : Nat) (valPtr fmtPtr : BitVec 64) (vdq : Dfrac) (v : BitVec 32)
    (preFmt : SepProp) (retBool : BitVec 8) (postFmt : SepProp) : AbiSpec where
  stackNeed := 32 + padStack
  pre rb :=
    ⌜rb.x0 = valPtr ∧ rb.x1 = fmtPtr⌝ ∗ ptsToU32 valPtr vdq v ∗ preFmt
  post _ rb :=
    ⌜BitVec.truncate 8 rb.x0 = retBool⌝ ∗ ptsToU32 valPtr vdq v ∗ postFmt

#derive_abi_frames fmtU32OctalSpec

end

private theorem roData_octal_byte_fo (pl : LinkPlacement) (idx : BitVec 64) (hidx : idx.toNat < 8) :
    RODataAtomLoaded octalLutAtom pl ⊢
    ptsToU8 (pl.atomAddr octalLutAtomId + idx) .discarded (octalDigit idx.toNat) := by
  have hbytes : octalLutAtom.bytes.length = 8 := by decide
  have hsize : octalLutAtom.size = 8 := by decide
  have hslice := RODataAtomLoaded.to_ptsTo_slice (atom := octalLutAtom) (pl := pl)
    (off := idx.toNat) (len := 1) (hnorel := rfl) (hlen := by decide) (hsub := by omega)
  have haddr : BitVec.ofNat 64 idx.toNat = idx := by simp
  have hval : (octalLutAtom.bytes.drop idx.toNat).take 1 = [octalDigit idx.toNat] := by
    have : idx.toNat = 0 ∨ idx.toNat = 1 ∨ idx.toNat = 2 ∨ idx.toNat = 3 ∨
        idx.toNat = 4 ∨ idx.toNat = 5 ∨ idx.toNat = 6 ∨ idx.toNat = 7 := by omega
    rcases this with h | h | h | h | h | h | h | h <;> rw [h] <;> decide
  change RODataAtomLoaded octalLutAtom pl ⊢
    ptsTo (pl.atomAddr octalLutAtomId + idx) .discarded [octalDigit idx.toNat]
  rw [haddr, hval] at hslice
  exact hslice

private theorem bv_and7_eq_fo (n : Nat) (hn : n < 2 ^ 64) :
    (BitVec.ofNat 64 n &&& 7#64).toNat = n % 8 := by
  have h7 : (7#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 3 - 1) := rfl
  rw [h7, BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by omega : 2 ^ 3 - 1 < 2 ^ 64)]
  exact Nat.and_two_pow_sub_one_eq_mod n 3

private theorem ubfm32_shr3_eq_fo (n : Nat) (hn32 : n < 2 ^ 32) :
    (if (BitfieldOp.UBFM == BitfieldOp.UBFM) = true then
      BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 n)) >>> 3))
    else
      if (BitfieldOp.UBFM == BitfieldOp.SBFM) = true then
        BitVec.zeroExtend 64 ((BitVec.truncate 32 (BitVec.ofNat 64 n)).sshiftRight 3)
      else
        BitVec.zeroExtend 64
          (BitVec.truncate 32
            (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 n)) >>> 3 &&&
              BitVec.ofNat 64 (Nat.shiftLeft 1 29 - 1)))) =
    BitVec.ofNat 64 (n / 8) := by
  have hcond : (BitfieldOp.UBFM == BitfieldOp.UBFM) = true := rfl
  simp only [hcond, ↓reduceIte]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
    BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  omega

private theorem mov_w_eq_fo (m : Nat) (hm : m < 2 ^ 32) :
    BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
        BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 m)))) =
    BitVec.ofNat 64 m := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_or,
    BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_or]
  omega

private theorem buf_slot_fo (bufBase : BitVec 64) (cap accLen : Nat) (hle : accLen + 1 ≤ cap)
    (hcap : cap < 2 ^ 64) :
    bufBase + BitVec.ofNat 64 (cap - accLen - 1) =
      bufBase + -(BitVec.ofNat 64 accLen) + BitVec.ofNat 64 (cap - 1) := by
  rw [BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_neg, BitVec.toNat_ofNat]; omega

private theorem buf_prepend_fo (bufBase : BitVec 64) (cap : Nat) (hcap : cap < 2 ^ 64)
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
    rw [this]; exact buf_slot_fo bufBase cap acc.length hle hcap
  have ha2 : bufBase + BitVec.ofNat 64 (cap - (d :: acc).length) + 1#64 =
      bufBase + BitVec.ofNat 64 (cap - acc.length) := by
    rw [BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [List.length_cons, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [ha1, ← ha1, ha2]

private theorem neg_sub_one_fo (k : Nat) :
    -(BitVec.ofNat 64 k) - 1#64 = -(BitVec.ofNat 64 (k + 1)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_neg, BitVec.toNat_ofNat]; omega

private theorem uninit_of_ptsTo_fo {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp}
    {addr : BitVec 64} {bs : List (BitVec 8)} {n : Nat}
    (hp : P ⊢ ptsTo addr .full bs ∗ R) (hlen : bs.length = n)
    (h : Reaches onExit pc (ptsToUninit addr n ∗ R) post) :
    Reaches onExit pc P post := by
  subst hlen
  exact Reaches.bupd_left (Entails.trans hp
    (Entails.trans (sepConj_mono (ptsTo_uninit_of_full addr bs) Entails.rfl) (bupd_frame_r _ _))) h

set_option maxHeartbeats 600000 in
private theorem u16_octal_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded u16OctalAtom pl)
    (hlut : ctx ⊢ RODataAtomLoaded octalLutAtom pl)
    (bufBase : BitVec 64) :
    ∀ (k n : Nat) (acc : List (BitVec 8)) (rb : MachineRegs),
      n < 8 ^ k → 1 ≤ k → k + acc.length ≤ 6 →
      rb.x9 = bufBase → rb.x10 = pl.atomAddr octalLutAtomId →
      rb.x11 = BitVec.ofNat 64 n → rb.x8 = -(BitVec.ofNat 64 acc.length) →
      Reaches onExit (pl.atomAddr u16OctalAtom.id + 0x20#64)
        (ctx ∗ regsOwn rb ∗
          ptsToUninit bufBase (6 - acc.length) ∗
          ptsTo (bufBase + BitVec.ofNat 64 (6 - acc.length)) .full acc)
        (fun pc' =>
          ⌜pc' = pl.atomAddr u16OctalAtom.id + 0x40#64⌝ ∗
          ∃ₛ rb',
            ⌜CalleeSavedPreserved rb rb' ∧ rb'.x1 = rb.x1 ∧ rb'.x30 = rb.x30 ∧
              rb'.x8 = -(BitVec.ofNat 64 (formatOctalNat n ++ acc).length)⌝ ∗
            regsOwn rb' ∗
            ptsToUninit bufBase (6 - (formatOctalNat n ++ acc).length) ∗
            ptsTo (bufBase + BitVec.ofNat 64 (6 - (formatOctalNat n ++ acc).length)) .full
              (formatOctalNat n ++ acc)) := by
  intro k
  induction k with
  | zero => intro _ _ _ _ hk; omega
  | succ k ih =>
    intro n acc rb hlt _ hcap hx9 hx10 hx11 hx8
    have hn32 : n < 2 ^ 32 := by have : 8 ^ (k + 1) ≤ 8 ^ 6 := Nat.pow_le_pow_right (by omega) (by omega); omega
    have hsplit_u : ptsToUninit bufBase (6 - acc.length) =
        ptsToUninit bufBase (6 - acc.length - 1) ∗ ptsToUninit (bufBase + BitVec.ofNat 64 (6 - acc.length - 1)) 1 := by
      have htmp := ptsToUninit_split bufBase (6 - acc.length - 1) 1 (by omega)
      rwa [show 6 - acc.length - 1 + 1 = 6 - acc.length by omega] at htmp
    have hslot : bufBase + BitVec.ofNat 64 (6 - acc.length - 1) = rb.x9 + rb.x8 + 5#64 := by
      rw [hx9, hx8]; exact buf_slot_fo bufBase 6 acc.length (by omega) (by omega)
    have hmod_eq : (BitVec.ofNat 64 n &&& 7#64).toNat = n % 8 := bv_and7_eq_fo n (by omega)
    have hdup : ctx ⊢ ctx ∗ ptsToU8 (pl.atomAddr octalLutAtomId + (BitVec.ofNat 64 n &&& 7#64))
        .discarded (octalDigit (n % 8)) := by
      refine Entails.trans (by sep_perm : ctx ⊢ ctx ∗ ctx) (sepConj_mono Entails.rfl (Entails.trans hlut ?_))
      have hro := roData_octal_byte_fo pl (BitVec.ofNat 64 n &&& 7#64) (by omega)
      rwa [hmod_eq] at hro
    rw [hsplit_u, hslot]
    refine Reaches.mono_pre (Entails.trans (sepConj_mono hdup Entails.rfl) (by sep_perm)) ?_
    sym_step; sym_step; rw [hx10, hx11]; sym_steps
    have hubfm := ubfm32_shr3_eq_fo n hn32
    have htr8 : BitVec.truncate 8 (BitVec.zeroExtend 64 (octalDigit (n % 8))) = octalDigit (n % 8) := by bv_omega
    rw [hubfm, htr8]
    have hjoin := buf_prepend_fo bufBase 6 (by omega) 5#64 rfl (octalDigit (n % 8)) acc (by omega)
    have hsub1 : rb.x8 - 1#64 = -(BitVec.ofNat 64 (octalDigit (n % 8) :: acc).length) := by
      rw [hx8, List.length_cons]; exact neg_sub_one_fo acc.length
    have htrunc_div : (BitVec.truncate 32 (BitVec.ofNat 64 (n / 8))).toNat = n / 8 := by
      simp only [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
    let rbNext : MachineRegs :=
      { rb with
        x8 := rb.x8 - 1#64, x10 := pl.atomAddr octalLutAtomId,
        x11 := BitVec.zeroExtend 64 (BitVec.truncate 32
          (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
            BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 (n / 8))))),
        x12 := rb.x9 + rb.x8,
        x13 := BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 (n / 8))) }
    sym_branch hnz
    · have hge8 : 8 ≤ n := by
        have hnz' : n / 8 ≠ 0 := by
          intro hz; apply (bne_iff_ne.mp hnz)
          apply BitVec.eq_of_toNat_eq; rw [htrunc_div, hz]; rfl
        omega
      have hk1 : 1 ≤ k := by cases k with | zero => simp at hlt; omega | succ _ => omega
      have hlt' : n / 8 < 8 ^ k := by rw [Nat.pow_succ] at hlt; omega
      rw [formatOctalNat_ge8 hge8, List.append_assoc, List.singleton_append]
      have hx11' : rbNext.x11 = BitVec.ofNat 64 (n / 8) := mov_w_eq_fo (n / 8) (by omega)
      have hstep := ih (n / 8) (octalDigit (n % 8) :: acc) rbNext hlt' hk1 (by simp; omega) hx9 rfl hx11' hsub1
      have hjoin_ent :
          ptsTo (rb.x9 + rb.x8 + 5#64) .full [octalDigit (n % 8)] ∗
          ptsTo (bufBase + BitVec.ofNat 64 (6 - acc.length)) .full acc ⊢
          ptsTo (bufBase + BitVec.ofNat 64 (6 - (octalDigit (n % 8) :: acc).length)) .full
            (octalDigit (n % 8) :: acc) := by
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
            (ptsTo (rb.x9 + rb.x8 + 5#64) .full [octalDigit (n % 8)] ∗
              ptsTo (bufBase + BitVec.ofNat 64 (6 - acc.length)) .full acc) ∗
            (ctx ∗ regsOwn rbNext ∗ ptsToUninit bufBase (6 - acc.length - 1) ∗
              ptsToU8 (pl.atomAddr octalLutAtomId + (BitVec.ofNat 64 n &&& 7#64)) .discarded (octalDigit (n % 8))))
          (Entails.trans (sepConj_mono hjoin_ent Entails.rfl)
            (by rw [show 6 - acc.length - 1 = 6 - (octalDigit (n % 8) :: acc).length by simp; omega]; sep_frame)))
        (Reaches.mono_post (fun pc' => ?_) hstep)
      refine sepConj_mono Entails.rfl (sepExists_mono fun rb' => ?_)
      exact sepConj_mono (pure_elim fun ⟨hcs', h1', h30', h8'⟩ =>
        pure_intro ⟨CalleeSavedPreserved.trans (by constructor <;> rfl) hcs', h1', h30', h8'⟩) Entails.rfl
    · have hlt8 : n < 8 := by
        have hz : (BitVec.truncate 32 (BitVec.ofNat 64 (n / 8))).toNat = 0 := by
          have := congrArg BitVec.toNat (by simpa using hnz); simpa using this
        omega
      rw [formatOctalNat_lt8 hlt8, List.singleton_append]
      have hmodn : n % 8 = n := Nat.mod_eq_of_lt hlt8
      simp only [hmodn] at hjoin hsub1 ⊢
      have hsimd_eq :
          (SimdRegs.mk rb.simd.v0 rb.simd.v1 rb.simd.v2 rb.simd.v3 rb.simd.v4 rb.simd.v5 rb.simd.v6 rb.simd.v7
            rb.simd.v8 rb.simd.v9 rb.simd.v10 rb.simd.v11 rb.simd.v12 rb.simd.v13 rb.simd.v14 rb.simd.v15
            rb.simd.v16 rb.simd.v17 rb.simd.v18 rb.simd.v19 rb.simd.v20 rb.simd.v21 rb.simd.v22 rb.simd.v23
            rb.simd.v24 rb.simd.v25 rb.simd.v26 rb.simd.v27 rb.simd.v28 rb.simd.v29 rb.simd.v30 rb.simd.v31) =
          rb.simd := rfl
      rw [hsimd_eq]
      have hjoin_ent :
          ptsTo (rb.x9 + rb.x8 + 5#64) .full [octalDigit n] ∗
          ptsTo (bufBase + BitVec.ofNat 64 (6 - acc.length)) .full acc ⊢
          ptsTo (bufBase + BitVec.ofNat 64 (6 - (octalDigit n :: acc).length)) .full
            (octalDigit n :: acc) := by
        rw [hx9, hx8]; exact Entails.of_eq hjoin
      refine Reaches.mono_pre ?_ (Reaches.refl_post _ _ _)
      refine Entails.trans (by sep_perm : _ ⊢ emp ∗ _) (sepConj_mono (pure_intro rfl) ?_)
      refine Entails.trans ?_ (sepExists_intro _ rbNext)
      refine Entails.trans (by sep_perm : _ ⊢ emp ∗ regsOwn rbNext ∗ _)
        (sepConj_mono (pure_intro ⟨by constructor <;> rfl, rfl, rfl, hsub1⟩) (sepConj_mono Entails.rfl ?_))
      refine Entails.trans (by sep_perm : _ ⊢
          (ptsTo (rb.x9 + rb.x8 + 5#64) .full [octalDigit n] ∗
            ptsTo (bufBase + BitVec.ofNat 64 (6 - acc.length)) .full acc) ∗
          (ptsToUninit bufBase (6 - acc.length - 1) ∗
            ctx ∗ ptsToU8 (pl.atomAddr octalLutAtomId + (BitVec.ofNat 64 n &&& 7#64)) .discarded (octalDigit n)))
        (Entails.trans (sepConj_mono hjoin_ent Entails.rfl)
          (by rw [show 6 - acc.length - 1 = 6 - (octalDigit n :: acc).length by simp; omega]; sep_frame))

public section

@[fn_spec "_RNvXsk_NtNtCs2kXltWtc1W_4core3fmt3numtNtB7_5Octal3fmt"]
theorem fmt_u16_octal_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (padStack : Nat) (valPtr fmtPtr : BitVec 64) (vdq : Dfrac) (v : BitVec 16)
    (preFmt : SepProp) (retBool : BitVec 8) (postFmt : SepProp)
    (hpl : u16OctalPlacementOk pl)
    (hcode : ctx ⊢ u16OctalCode pl)
    (hlut : ctx ⊢ octalLutCtx pl)
    (hpad : AbiCallOk onExit (pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integral") ctx
      (padIntegralParamSpec padStack fmtPtr (octalPrefixAddr pl) (formatOctalNat v.toNat) preFmt retBool postFmt)) :
    AbiCallOk onExit (pl.symAddr u16OctalSym) ctx
      (fmtU16OctalSpec padStack valPtr fmtPtr vdq v preFmt retBool postFmt) := by
  obtain ⟨hsym, hven64⟩ := hpl
  unfold u16OctalCode at hcode; unfold octalLutCtx at hlut; unfold octalPrefixAddr at hpad
  rw [hsym]
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [fmtU16OctalSpec]
  refine Reaches.mono_pre
    (P' := ⌜rb0.x0 = valPtr ∧ rb0.x1 = fmtPtr⌝ ∗
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (32 + padStack) ∗ ptsToU16 valPtr vdq v ∗ preFmt))
    (by sep_perm) (Reaches.pure_left fun ⟨hx0, hx1⟩ => ?_)
  rw [← hx0]
  sym_stack_alloc 32
  sym_steps 7
  let bufBase : BitVec 64 := rb0.sp - 32#64 + 10#64
  have hbuf_eq : rb0.sp - 32#64 + 16#64 - 6#64 = bufBase := by dsimp [bufBase]; bv_omega
  have hsplit_sp : ptsToUninit (rb0.sp - 32#64) 16 =
      ptsToUninit (rb0.sp - 32#64) 10 ∗ ptsToUninit bufBase 6 :=
    ptsToUninit_split (rb0.sp - 32#64) 10 6 (by omega)
  let rbStart : MachineRegs :=
    { rb0 with
      x8 := 0#64, x9 := bufBase, x10 := pl.atomAddr octalLutAtomId,
      x11 := BitVec.zeroExtend 64 v, x29 := rb0.sp - 32#64 + 16#64, sp := rb0.sp - 32#64 }
  have hloop := u16_octal_loop (onExit := onExit) hcode hlut bufBase 6 v.toNat [] rbStart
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
  have hemp : ptsTo (bufBase + BitVec.ofNat 64 6) .full [] = emp := ptsTo_nil _ _
  refine Reaches.mono_pre
    (Entails.trans (by sep_perm : _ ⊢ emp ∗ _)
      (Entails.trans (sepConj_mono (Entails.of_eq hemp.symm) Entails.rfl) (by sep_perm)))
    (Reaches.bind (Reaches.frame
      (ctx ∗ StackBelow (rb0.sp - 32#64) (32 + padStack - 32) ∗
        ptsTo (rb0.sp - 32#64 + 16#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        ptsToUninit (rb0.sp - 32#64) 10 ∗ ptsToU16 rb0.x0 vdq v ∗ preFmt) hloop) fun pc' => ?_)
  refine Reaches.mono_pre (Entails.of_eq (sepConj_assoc _ _ _)) (Reaches.pure_left fun hpc' => ?_)
  rw [hpc']
  refine Reaches.mono_pre (Entails.of_eq (sepExists_sepConj_left _ _)) (Reaches.exists_left fun rb1 => ?_)
  refine Reaches.mono_pre (Entails.of_eq (sepConj_assoc _ _ _)) (Reaches.pure_left fun ⟨hcs1, h1', h30', h8'⟩ => ?_)
  have hlen_le : (formatOctalNat v.toNat).length ≤ 6 :=
    formatOctalNat_length_le (by have := v.isLt; omega) (by omega)
  have hx1_1 : rb1.x1 = fmtPtr := h1'.trans hx1
  have hx29_1 : rb1.x29 = rb0.sp - 32#64 + 16#64 := hcs1.x29_eq
  have hsp_1 : rb1.sp = rb0.sp - 32#64 := hcs1.sp_eq
  have hrb1 : rb1 = { rb1 with
      x1 := fmtPtr, x8 := -(BitVec.ofNat 64 (formatOctalNat v.toNat).length),
      x29 := rb0.sp - 32#64 + 16#64, sp := rb0.sp - 32#64 } := by
    cases rb1; simp_all
  rw [hrb1]
  sym_steps
  have hneg : 0#64 - -(BitVec.ofNat 64 (formatOctalNat v.toNat).length) =
      BitVec.ofNat 64 (formatOctalNat v.toNat).length := by bv_omega
  have hptr : rb0.sp - 32#64 + 16#64 - 6#64 + -(BitVec.ofNat 64 (formatOctalNat v.toNat).length) + 6#64 =
      bufBase + BitVec.ofNat 64 (6 - (formatOctalNat v.toNat).length) := by
    rw [hbuf_eq, BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_neg, BitVec.toNat_ofNat]; omega
  rw [hneg, hptr]
  dsimp only [padIntegralParamSpec] at hpad
  sym_call (hpad)
  apply Reaches.assert_pure (φ := rb_ret.x0.truncate 8 = retBool) (by sep_frame); intro hret
  sym_steps
  refine uninit_of_ptsTo_fo
    (addr := bufBase + BitVec.ofNat 64 (6 - (formatOctalNat v.toNat).length))
    (bs := formatOctalNat v.toNat) (n := (formatOctalNat v.toNat).length)
    (by sep_perm) rfl ?_
  have hm_buf : ptsToUninit bufBase (6 - (formatOctalNat v.toNat).length) ∗
      ptsToUninit (bufBase + BitVec.ofNat 64 (6 - (formatOctalNat v.toNat).length))
        (formatOctalNat v.toNat).length ⊢ ptsToUninit bufBase 6 := by
    have h := (ptsToUninit_split bufBase (6 - (formatOctalNat v.toNat).length)
      (formatOctalNat v.toNat).length (by omega)).symm
    rw [show 6 - (formatOctalNat v.toNat).length + (formatOctalNat v.toNat).length = 6 by omega] at h
    exact Entails.of_eq h
  have hm_sp : ptsToUninit (rb0.sp - 32#64) 10 ∗ ptsToUninit bufBase 6 ⊢ ptsToUninit (rb0.sp - 32#64) 16 :=
    Entails.of_eq hsplit_sp.symm
  refine Reaches.mono_pre
    (Entails.trans (by sep_perm : _ ⊢
        (ptsToUninit bufBase (6 - (formatOctalNat v.toNat).length) ∗
          ptsToUninit (bufBase + BitVec.ofNat 64 (6 - (formatOctalNat v.toNat).length))
            (formatOctalNat v.toNat).length) ∗ _)
      (Entails.trans (sepConj_mono hm_buf Entails.rfl)
        (Entails.trans (by sep_perm : _ ⊢ (ptsToUninit (rb0.sp - 32#64) 10 ∗ ptsToUninit bufBase 6) ∗ _)
          (sepConj_mono hm_sp Entails.rfl)))) ?_
  sym_stack_free
  sym_ret!

end

set_option maxHeartbeats 600000 in
private theorem u32_octal_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded u32OctalAtom pl)
    (hlut : ctx ⊢ RODataAtomLoaded octalLutAtom pl)
    (bufBase : BitVec 64) :
    ∀ (k n : Nat) (acc : List (BitVec 8)) (rb : MachineRegs),
      n < 8 ^ k → n < 2 ^ 32 → 1 ≤ k → k + acc.length ≤ 11 →
      rb.x9 = bufBase → rb.x10 = pl.atomAddr octalLutAtomId →
      rb.x11 = BitVec.ofNat 64 n → rb.x8 = -(BitVec.ofNat 64 acc.length) →
      Reaches onExit (pl.atomAddr u32OctalAtom.id + 0x20#64)
        (ctx ∗ regsOwn rb ∗
          ptsToUninit bufBase (11 - acc.length) ∗
          ptsTo (bufBase + BitVec.ofNat 64 (11 - acc.length)) .full acc)
        (fun pc' =>
          ⌜pc' = pl.atomAddr u32OctalAtom.id + 0x40#64⌝ ∗
          ∃ₛ rb',
            ⌜CalleeSavedPreserved rb rb' ∧ rb'.x1 = rb.x1 ∧ rb'.x30 = rb.x30 ∧
              rb'.x8 = -(BitVec.ofNat 64 (formatOctalNat n ++ acc).length)⌝ ∗
            regsOwn rb' ∗
            ptsToUninit bufBase (11 - (formatOctalNat n ++ acc).length) ∗
            ptsTo (bufBase + BitVec.ofNat 64 (11 - (formatOctalNat n ++ acc).length)) .full
              (formatOctalNat n ++ acc)) := by
  intro k
  induction k with
  | zero => intro _ _ _ _ _ _ hk; omega
  | succ k ih =>
    intro n acc rb hlt hn32 _ hcap hx9 hx10 hx11 hx8
    have hsplit_u : ptsToUninit bufBase (11 - acc.length) =
        ptsToUninit bufBase (11 - acc.length - 1) ∗ ptsToUninit (bufBase + BitVec.ofNat 64 (11 - acc.length - 1)) 1 := by
      have htmp := ptsToUninit_split bufBase (11 - acc.length - 1) 1 (by omega)
      rwa [show 11 - acc.length - 1 + 1 = 11 - acc.length by omega] at htmp
    have hslot : bufBase + BitVec.ofNat 64 (11 - acc.length - 1) = rb.x9 + rb.x8 + 10#64 := by
      rw [hx9, hx8]; exact buf_slot_fo bufBase 11 acc.length (by omega) (by omega)
    have hmod_eq : (BitVec.ofNat 64 n &&& 7#64).toNat = n % 8 := bv_and7_eq_fo n (by omega)
    have hdup : ctx ⊢ ctx ∗ ptsToU8 (pl.atomAddr octalLutAtomId + (BitVec.ofNat 64 n &&& 7#64))
        .discarded (octalDigit (n % 8)) := by
      refine Entails.trans (by sep_perm : ctx ⊢ ctx ∗ ctx) (sepConj_mono Entails.rfl (Entails.trans hlut ?_))
      have hro := roData_octal_byte_fo pl (BitVec.ofNat 64 n &&& 7#64) (by omega)
      rwa [hmod_eq] at hro
    rw [hsplit_u, hslot]
    refine Reaches.mono_pre (Entails.trans (sepConj_mono hdup Entails.rfl) (by sep_perm)) ?_
    sym_step; sym_step; rw [hx10, hx11]; sym_steps
    have hubfm := ubfm32_shr3_eq_fo n hn32
    have htr8 : BitVec.truncate 8 (BitVec.zeroExtend 64 (octalDigit (n % 8))) = octalDigit (n % 8) := by bv_omega
    rw [hubfm, htr8]
    have hjoin := buf_prepend_fo bufBase 11 (by omega) 10#64 rfl (octalDigit (n % 8)) acc (by omega)
    have hsub1 : rb.x8 - 1#64 = -(BitVec.ofNat 64 (octalDigit (n % 8) :: acc).length) := by
      rw [hx8, List.length_cons]; exact neg_sub_one_fo acc.length
    have htrunc_div : (BitVec.truncate 32 (BitVec.ofNat 64 (n / 8))).toNat = n / 8 := by
      simp only [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
    let rbNext : MachineRegs :=
      { rb with
        x8 := rb.x8 - 1#64, x10 := pl.atomAddr octalLutAtomId,
        x11 := BitVec.zeroExtend 64 (BitVec.truncate 32
          (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
            BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 (n / 8))))),
        x12 := rb.x9 + rb.x8,
        x13 := BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 (n / 8))) }
    sym_branch hnz
    · have hge8 : 8 ≤ n := by
        have hnz' : n / 8 ≠ 0 := by
          intro hz; apply (bne_iff_ne.mp hnz)
          apply BitVec.eq_of_toNat_eq; rw [htrunc_div, hz]; rfl
        omega
      have hk1 : 1 ≤ k := by cases k with | zero => simp at hlt; omega | succ _ => omega
      have hlt' : n / 8 < 8 ^ k := by rw [Nat.pow_succ] at hlt; omega
      rw [formatOctalNat_ge8 hge8, List.append_assoc, List.singleton_append]
      have hx11' : rbNext.x11 = BitVec.ofNat 64 (n / 8) := mov_w_eq_fo (n / 8) (by omega)
      have hstep := ih (n / 8) (octalDigit (n % 8) :: acc) rbNext hlt' (by omega) hk1 (by simp; omega) hx9 rfl hx11' hsub1
      have hjoin_ent :
          ptsTo (rb.x9 + rb.x8 + 10#64) .full [octalDigit (n % 8)] ∗
          ptsTo (bufBase + BitVec.ofNat 64 (11 - acc.length)) .full acc ⊢
          ptsTo (bufBase + BitVec.ofNat 64 (11 - (octalDigit (n % 8) :: acc).length)) .full
            (octalDigit (n % 8) :: acc) := by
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
            (ptsTo (rb.x9 + rb.x8 + 10#64) .full [octalDigit (n % 8)] ∗
              ptsTo (bufBase + BitVec.ofNat 64 (11 - acc.length)) .full acc) ∗
            (ctx ∗ regsOwn rbNext ∗ ptsToUninit bufBase (11 - acc.length - 1) ∗
              ptsToU8 (pl.atomAddr octalLutAtomId + (BitVec.ofNat 64 n &&& 7#64)) .discarded (octalDigit (n % 8))))
          (Entails.trans (sepConj_mono hjoin_ent Entails.rfl)
            (by rw [show 11 - acc.length - 1 = 11 - (octalDigit (n % 8) :: acc).length by simp; omega]; sep_frame)))
        (Reaches.mono_post (fun pc' => ?_) hstep)
      refine sepConj_mono Entails.rfl (sepExists_mono fun rb' => ?_)
      exact sepConj_mono (pure_elim fun ⟨hcs', h1', h30', h8'⟩ =>
        pure_intro ⟨CalleeSavedPreserved.trans (by constructor <;> rfl) hcs', h1', h30', h8'⟩) Entails.rfl
    · have hlt8 : n < 8 := by
        have hz : (BitVec.truncate 32 (BitVec.ofNat 64 (n / 8))).toNat = 0 := by
          have := congrArg BitVec.toNat (by simpa using hnz); simpa using this
        omega
      rw [formatOctalNat_lt8 hlt8, List.singleton_append]
      have hmodn : n % 8 = n := Nat.mod_eq_of_lt hlt8
      simp only [hmodn] at hjoin hsub1 ⊢
      have hsimd_eq :
          (SimdRegs.mk rb.simd.v0 rb.simd.v1 rb.simd.v2 rb.simd.v3 rb.simd.v4 rb.simd.v5 rb.simd.v6 rb.simd.v7
            rb.simd.v8 rb.simd.v9 rb.simd.v10 rb.simd.v11 rb.simd.v12 rb.simd.v13 rb.simd.v14 rb.simd.v15
            rb.simd.v16 rb.simd.v17 rb.simd.v18 rb.simd.v19 rb.simd.v20 rb.simd.v21 rb.simd.v22 rb.simd.v23
            rb.simd.v24 rb.simd.v25 rb.simd.v26 rb.simd.v27 rb.simd.v28 rb.simd.v29 rb.simd.v30 rb.simd.v31) =
          rb.simd := rfl
      rw [hsimd_eq]
      have hjoin_ent :
          ptsTo (rb.x9 + rb.x8 + 10#64) .full [octalDigit n] ∗
          ptsTo (bufBase + BitVec.ofNat 64 (11 - acc.length)) .full acc ⊢
          ptsTo (bufBase + BitVec.ofNat 64 (11 - (octalDigit n :: acc).length)) .full
            (octalDigit n :: acc) := by
        rw [hx9, hx8]; exact Entails.of_eq hjoin
      refine Reaches.mono_pre ?_ (Reaches.refl_post _ _ _)
      refine Entails.trans (by sep_perm : _ ⊢ emp ∗ _) (sepConj_mono (pure_intro rfl) ?_)
      refine Entails.trans ?_ (sepExists_intro _ rbNext)
      refine Entails.trans (by sep_perm : _ ⊢ emp ∗ regsOwn rbNext ∗ _)
        (sepConj_mono (pure_intro ⟨by constructor <;> rfl, rfl, rfl, hsub1⟩) (sepConj_mono Entails.rfl ?_))
      refine Entails.trans (by sep_perm : _ ⊢
          (ptsTo (rb.x9 + rb.x8 + 10#64) .full [octalDigit n] ∗
            ptsTo (bufBase + BitVec.ofNat 64 (11 - acc.length)) .full acc) ∗
          (ptsToUninit bufBase (11 - acc.length - 1) ∗
            ctx ∗ ptsToU8 (pl.atomAddr octalLutAtomId + (BitVec.ofNat 64 n &&& 7#64)) .discarded (octalDigit n)))
        (Entails.trans (sepConj_mono hjoin_ent Entails.rfl)
          (by rw [show 11 - acc.length - 1 = 11 - (octalDigit n :: acc).length by simp; omega]; sep_frame))

public section

@[fn_spec "_RNvXss_NtNtCs2kXltWtc1W_4core3fmt3nummNtB7_5Octal3fmt"]
theorem fmt_u32_octal_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (padStack : Nat) (valPtr fmtPtr : BitVec 64) (vdq : Dfrac) (v : BitVec 32)
    (preFmt : SepProp) (retBool : BitVec 8) (postFmt : SepProp)
    (hpl : u32OctalPlacementOk pl)
    (hcode : ctx ⊢ u32OctalCode pl)
    (hlut : ctx ⊢ octalLutCtx pl)
    (hpad : AbiCallOk onExit (pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integral") ctx
      (padIntegralParamSpec padStack fmtPtr (octalPrefixAddr pl) (formatOctalNat v.toNat) preFmt retBool postFmt)) :
    AbiCallOk onExit (pl.symAddr u32OctalSym) ctx
      (fmtU32OctalSpec padStack valPtr fmtPtr vdq v preFmt retBool postFmt) := by
  obtain ⟨hsym, hven64⟩ := hpl
  unfold u32OctalCode at hcode; unfold octalLutCtx at hlut; unfold octalPrefixAddr at hpad
  rw [hsym]
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [fmtU32OctalSpec]
  refine Reaches.mono_pre
    (P' := ⌜rb0.x0 = valPtr ∧ rb0.x1 = fmtPtr⌝ ∗
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (32 + padStack) ∗ ptsToU32 valPtr vdq v ∗ preFmt))
    (by sep_perm) (Reaches.pure_left fun ⟨hx0, hx1⟩ => ?_)
  rw [← hx0]
  sym_stack_alloc 32
  sym_steps 7
  let bufBase : BitVec 64 := rb0.sp - 32#64 + 5#64
  have hsplit_sp : ptsToUninit (rb0.sp - 32#64) 16 =
      ptsToUninit (rb0.sp - 32#64) 5 ∗ ptsToUninit bufBase 11 :=
    ptsToUninit_split (rb0.sp - 32#64) 5 11 (by omega)
  let rbStart : MachineRegs :=
    { rb0 with
      x8 := 0#64, x9 := bufBase, x10 := pl.atomAddr octalLutAtomId,
      x11 := BitVec.zeroExtend 64 v, x29 := rb0.sp - 32#64 + 16#64, sp := rb0.sp - 32#64 }
  have hloop := u32_octal_loop (onExit := onExit) hcode hlut bufBase 11 v.toNat [] rbStart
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
  have hemp : ptsTo (bufBase + BitVec.ofNat 64 11) .full [] = emp := ptsTo_nil _ _
  refine Reaches.mono_pre
    (Entails.trans (by sep_perm : _ ⊢ emp ∗ _)
      (Entails.trans (sepConj_mono (Entails.of_eq hemp.symm) Entails.rfl) (by sep_perm)))
    (Reaches.bind (Reaches.frame
      (ctx ∗ StackBelow (rb0.sp - 32#64) (32 + padStack - 32) ∗
        ptsTo (rb0.sp - 32#64 + 16#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        ptsToUninit (rb0.sp - 32#64) 5 ∗ ptsToU32 rb0.x0 vdq v ∗ preFmt) hloop) fun pc' => ?_)
  refine Reaches.mono_pre (Entails.of_eq (sepConj_assoc _ _ _)) (Reaches.pure_left fun hpc' => ?_)
  rw [hpc']
  refine Reaches.mono_pre (Entails.of_eq (sepExists_sepConj_left _ _)) (Reaches.exists_left fun rb1 => ?_)
  refine Reaches.mono_pre (Entails.of_eq (sepConj_assoc _ _ _)) (Reaches.pure_left fun ⟨hcs1, h1', h30', h8'⟩ => ?_)
  have hlen_le : (formatOctalNat v.toNat).length ≤ 11 :=
    formatOctalNat_length_le (by have := v.isLt; omega) (by omega)
  have hx1_1 : rb1.x1 = fmtPtr := h1'.trans hx1
  have hx29_1 : rb1.x29 = rb0.sp - 32#64 + 16#64 := hcs1.x29_eq
  have hsp_1 : rb1.sp = rb0.sp - 32#64 := hcs1.sp_eq
  have hrb1 : rb1 = { rb1 with
      x1 := fmtPtr, x8 := -(BitVec.ofNat 64 (formatOctalNat v.toNat).length),
      x29 := rb0.sp - 32#64 + 16#64, sp := rb0.sp - 32#64 } := by
    cases rb1; simp_all
  rw [hrb1]
  sym_steps
  have hneg : 0#64 - -(BitVec.ofNat 64 (formatOctalNat v.toNat).length) =
      BitVec.ofNat 64 (formatOctalNat v.toNat).length := by bv_omega
  have hptr : rb0.sp - 32#64 + 5#64 + -(BitVec.ofNat 64 (formatOctalNat v.toNat).length) + 11#64 =
      bufBase + BitVec.ofNat 64 (11 - (formatOctalNat v.toNat).length) := by
    dsimp only [bufBase]; rw [BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_neg, BitVec.toNat_ofNat]; omega
  rw [hneg, hptr]
  dsimp only [padIntegralParamSpec] at hpad
  sym_call (hpad)
  apply Reaches.assert_pure (φ := rb_ret.x0.truncate 8 = retBool) (by sep_frame); intro hret
  sym_steps
  refine uninit_of_ptsTo_fo
    (addr := bufBase + BitVec.ofNat 64 (11 - (formatOctalNat v.toNat).length))
    (bs := formatOctalNat v.toNat) (n := (formatOctalNat v.toNat).length)
    (by sep_perm) rfl ?_
  have hm_buf : ptsToUninit bufBase (11 - (formatOctalNat v.toNat).length) ∗
      ptsToUninit (bufBase + BitVec.ofNat 64 (11 - (formatOctalNat v.toNat).length))
        (formatOctalNat v.toNat).length ⊢ ptsToUninit bufBase 11 := by
    have h := (ptsToUninit_split bufBase (11 - (formatOctalNat v.toNat).length)
      (formatOctalNat v.toNat).length (by omega)).symm
    rw [show 11 - (formatOctalNat v.toNat).length + (formatOctalNat v.toNat).length = 11 by omega] at h
    exact Entails.of_eq h
  have hm_sp : ptsToUninit (rb0.sp - 32#64) 5 ∗ ptsToUninit bufBase 11 ⊢ ptsToUninit (rb0.sp - 32#64) 16 :=
    Entails.of_eq hsplit_sp.symm
  refine Reaches.mono_pre
    (Entails.trans (by sep_perm : _ ⊢
        (ptsToUninit bufBase (11 - (formatOctalNat v.toNat).length) ∗
          ptsToUninit (bufBase + BitVec.ofNat 64 (11 - (formatOctalNat v.toNat).length))
            (formatOctalNat v.toNat).length) ∗ _)
      (Entails.trans (sepConj_mono hm_buf Entails.rfl)
        (Entails.trans (by sep_perm : _ ⊢ (ptsToUninit (rb0.sp - 32#64) 5 ∗ ptsToUninit bufBase 11) ∗ _)
          (sepConj_mono hm_sp Entails.rfl)))) ?_
  sym_stack_free
  sym_ret!

end

end VerifiedLibraries.RustStd
