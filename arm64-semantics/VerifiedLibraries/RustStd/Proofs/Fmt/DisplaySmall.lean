/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.RustStd.Generated.RustStdAtoms
public import VerifiedLibraries.RustStd.Proofs.Fmt.PadIntegral
public import VerifiedLibraries.RustStd.Proofs.Pure.Decimal
import ProofLib.ABI.V2
import ProofLib.Arm64.V4.Upper
import ProofLib.Core.V4.Tactics
import VerifiedLibraries.RustStd.Proofs.ShallowHelpers
import VerifiedLibraries.RustStd.Proofs.Fmt.DisplaySmallV4

/-!
# `<u8 / u16 as core::fmt::Display>::fmt` (`VerifiedLibraries.RustStd.Proofs.Fmt.DisplaySmall`)

Verifies the small unsigned decimal `Display` implementations in `core::fmt::num::imp` via
ProofLib V4 Shallow:
1. `<u8 as Display>::fmt` (`rNvXNtNtNtCs2kXltWtc1W_4core3fmt3num3imphNtB6_7Display3fmtAtom`,
   `@[fn_spec "_RNvXNtNtNtCs2kXltWtc1W_4core3fmt3num3imphNtB6_7Display3fmt"]`)
2. `<u16 as Display>::fmt` (`rNvXs3_NtNtNtCs2kXltWtc1W_4core3fmt3num3imptNtB9_7Display3fmtAtom`,
   `@[fn_spec "_RNvXs3_NtNtNtCs2kXltWtc1W_4core3fmt3num3imptNtB9_7Display3fmt"]`)
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink

/-! ## 1. Specifications -/

public section

/-- AAPCS64 contract for `<u8 as core::fmt::Display>::fmt` on an unpadded `Formatter`
    (`SIGN_PLUS` bit 21 = 0, `ALTERNATE` bit 23 = 0, `width = 0#16`). -/
@[expose] def displayU8Spec {onExit : ProcessOutcome → Prop} {ctx : SepProp} {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ)
    (valPtr : BitVec 64) (vdq : Dfrac) (v : BitVec 8)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (prec : BitVec 16)
    (s : σ) : AbiSpec where
  stackNeed := 32 + Nat.max 160 vt.stackNeed
  pre := fun rb =>
    ⌜rb.x0 = valPtr ∧
      rb.x1 = fmtPtr ∧
      fmtPtr.toNat % 8 = 0 ∧
      fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧
      flags &&& 0x200000#32 = 0#32 ∧
      flags &&& 0x800000#32 = 0#32⌝ ∗
    ptsToU8 valPtr vdq v ∗
    ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
    vt.recv dataPtr s false
  post := fun _ rb' =>
    ptsToU8 valPtr vdq v ∗
    ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
    ∃ₛ failed : Bool, ∃ₛ s' : σ,
      ⌜vt.onWrite s (formatDecimalNat v.toNat) s' failed ∧
        rb'.x0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
      vt.recv dataPtr s' failed

#derive_abi_frames displayU8Spec

/-- AAPCS64 contract for `<u16 as core::fmt::Display>::fmt` on an unpadded `Formatter`
    (`SIGN_PLUS` bit 21 = 0, `ALTERNATE` bit 23 = 0, `width = 0#16`). -/
@[expose] def displayU16Spec {onExit : ProcessOutcome → Prop} {ctx : SepProp} {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ)
    (valPtr : BitVec 64) (vdq : Dfrac) (v : BitVec 16)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (prec : BitVec 16)
    (s : σ) : AbiSpec where
  stackNeed := 32 + Nat.max 160 vt.stackNeed
  pre := fun rb =>
    ⌜rb.x0 = valPtr ∧
      rb.x1 = fmtPtr ∧
      fmtPtr.toNat % 8 = 0 ∧
      fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧
      flags &&& 0x200000#32 = 0#32 ∧
      flags &&& 0x800000#32 = 0#32⌝ ∗
    ptsToU16 valPtr vdq v ∗
    ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
    vt.recv dataPtr s false
  post := fun _ rb' =>
    ptsToU16 valPtr vdq v ∗
    ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
    ∃ₛ failed : Bool, ∃ₛ s' : σ,
      ⌜vt.onWrite s (formatDecimalNat v.toNat) s' failed ∧
        rb'.x0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
      vt.recv dataPtr s' failed

#derive_abi_frames displayU16Spec

end

/-! ## 2. Private Arithmetic, Spatial, & Shallow Helpers -/

open ProofLib.V4 ProofLib.V4.Tactics ProofLib.V4.Shallow ProofLib.Arm64.V4
  ProofLib.Arm64.V4.Bridges AtomSep.ABI.V2

private abbrev decLutAtom : ObjDataAtom :=
  lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom

private theorem decDigitsLut_atom_eq :
    decLutAtom.bytes = Pure.decDigitsLut := by
  decide +kernel

private def decLutMem (pl : LinkPlacement) : MemState :=
  memStateSingleImmut .discarded (pl.atomAddr decLutAtom.id) Pure.decDigitsLut

private theorem decLutMem_wellSized (pl : LinkPlacement) : (decLutMem pl).WellSized :=
  memStateSingleImmut_wellSized .discarded (pl.atomAddr decLutAtom.id) Pure.decDigitsLut

private theorem decLutMem_loadVal_w16 (pl : LinkPlacement) {k : Nat} (hk : k < 100) :
    (decLutMem pl).loadVal .w16 ⟨0, 2 * k, 2⟩ = Val.decodeLE .w16 (Pure.twoDigitsAscii k) := by
  have hslice : (decLutMem pl).readSlice ⟨0, 2 * k, 2⟩ = Pure.twoDigitsAscii k := by
    simp only [decLutMem, memStateSingleImmut, memStateOfEntries, MemState.readSlice,
      List.getElem?_cons_zero]
    exact Pure.decDigitsLut_pair hk
  simp [MemState.loadVal, hslice]

private theorem decLutMem_loadVal_w8_odd (pl : LinkPlacement) {d : Nat} (hd : d < 10) :
    (decLutMem pl).loadVal .w8 ⟨0, 2 * d + 1, 1⟩ = .int .w8 (Pure.digitAscii d) := by
  refine loadVal_w8_eq ?_
  have hlen : 2 * d + 1 < Pure.decDigitsLut.length := by rw [Pure.decDigitsLut_length]; omega
  simp only [decLutMem, memStateSingleImmut, memStateOfEntries, MemState.readSlice,
    List.getElem?_cons_zero]
  apply List.ext_getElem
  · simp [Pure.decDigitsLut_length]; omega
  · intro i _ h2
    have hi : i = 0 := by simp at h2; omega
    subst hi
    have hodd := Pure.decDigitsLut_odd (by omega : d < 100)
    rw [Nat.mod_eq_of_lt hd] at hodd
    simp only [List.getElem_take, List.getElem_drop, Nat.add_zero, List.getElem_cons_zero]
    simpa [List.getD_eq_getElem?_getD, hlen] using hodd

private theorem wpOps_store_uninit_arm64
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {w : MemW} {addrVar valVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {a : BitVec 64} {F : SepProp}
    (hAddr : (envGet env addrVar).as64 = a)
    (hCont : (ptsTo a .full (Val.encodeLE w (envGet env valVar)) ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    (ptsToUninit a w.bytes ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.store w addrVar valVar :: rest) env k :=
  wpOps_store_uninit_erased (A := arm64V4Arch) hAddr hCont

private theorem abiCallOk_intro_ctx {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx] {spec : AbiSpec} {flavor : AbiFlavor}
    (h : AbiCallOk onExit entry ctx
      { stackNeed := spec.stackNeed, pre := fun rb => ctx ∗ spec.pre rb, post := spec.post } flavor) :
    AbiCallOk onExit entry ctx spec flavor := by
  rw [AbiCallOk.def_iff] at h ⊢
  intro rb cap hsp hcap
  refine Reaches.mono_pre ?_ (h rb cap hsp hcap)
  dsimp only
  have hdup : ctx ⊢ ctx ∗ ctx := Entails.of_eq (pers_dup ctx)
  exact Entails.trans (sepConj_mono_left _ hdup) (by sep_perm)

private theorem encodeLE_decodeLE_w16_twoDigits (k : Nat) :
    Val.encodeLE .w16 (Val.decodeLE .w16 (Pure.twoDigitsAscii k)) =
      Pure.twoDigitsAscii k := by
  change leBytes16 (word16OfBytesLE (Pure.twoDigitsAscii k) 0) = Pure.twoDigitsAscii k
  have h := AtomSep.Pure.leBytes16_word16OfBytesLE (xs := Pure.twoDigitsAscii k) (off := 0)
    (by rw [Pure.twoDigitsAscii_length]; decide)
  rw [List.drop_zero, List.take_of_length_le (by rw [Pure.twoDigitsAscii_length]; decide)] at h
  exact h

private theorem u8_div100_magic (v : BitVec 8) :
    ((BitVec.zeroExtend 32 v * 0x29#32) >>> 12) = BitVec.ofNat 32 (v.toNat / 100) := by
  have hv := v.isLt
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend, BitVec.toNat_ushiftRight, BitVec.toNat_mul, BitVec.toNat_setWidth,
    BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt (by omega : v.toNat < 2 ^ 32),
    show (0x29 : Nat) % 2 ^ 32 = 41 by decide,
    Nat.mod_eq_of_lt (by omega : v.toNat * 41 < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : v.toNat / 100 < 2 ^ 32)]
  omega

private theorem u8_rem100_magic (v : BitVec 8) :
    (BitVec.zeroExtend 32 v - BitVec.ofNat 32 (v.toNat / 100) * 0x64#32) =
      BitVec.ofNat 32 (v.toNat % 100) := by
  have hv := v.isLt
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend, BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_setWidth,
    BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : v.toNat < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : v.toNat / 100 < 2 ^ 32),
    show (0x64 : Nat) % 2 ^ 32 = 100 by decide,
    Nat.mod_eq_of_lt (by omega : v.toNat / 100 * 100 < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : v.toNat % 100 < 2 ^ 32)]
  omega

private theorem u16_div10000_magic (v : BitVec 16) :
    (((BitVec.zeroExtend 32 v >>> 4) * 0x347#32) >>> 19) = BitVec.ofNat 32 (v.toNat / 10000) := by
  have hv := v.isLt
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend, BitVec.toNat_ushiftRight, BitVec.toNat_mul, BitVec.toNat_setWidth,
    BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt (by omega : v.toNat < 2 ^ 32),
    show (0x347 : Nat) % 2 ^ 32 = 839 by decide,
    Nat.mod_eq_of_lt (by omega : v.toNat / 2 ^ 4 * 839 < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : v.toNat / 10000 < 2 ^ 32)]
  omega

private theorem u16_rem10000_magic (v : BitVec 16) :
    (BitVec.zeroExtend 32 v -
      BitVec.ofNat 32 (v.toNat / 10000) * 0x2710#32) =
      BitVec.ofNat 32 (v.toNat % 10000) := by
  have hv := v.isLt
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend, BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_setWidth,
    BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : v.toNat < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : v.toNat / 10000 < 2 ^ 32),
    show (0x2710 : Nat) % 2 ^ 32 = 10000 by decide,
    Nat.mod_eq_of_lt (by omega : v.toNat / 10000 * 10000 < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : v.toNat % 10000 < 2 ^ 32)]
  omega

private theorem u16_div100_magic {r : Nat} (hr : r < 10000) :
    (((BitVec.ofNat 32 r >>> 2 &&& 0x3fff#32) * 0x147b#32) >>> 17) =
      BitVec.ofNat 32 (r / 100) := by
  have h1 : (BitVec.ofNat 32 r >>> 2 &&& 0x3fff#32).toNat = r / 4 := by
    have hlt : r / 4 < 2 ^ 14 := by omega
    rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.shiftRight_eq_div_pow]
    have hm : r % 2 ^ 32 = r := Nat.mod_eq_of_lt (by omega)
    rw [hm, show (0x3fff : Nat) % 2 ^ 32 = 2 ^ 14 - 1 by decide]
    rw [Nat.and_two_pow_sub_one_eq_mod, show 2 ^ 2 = 4 by decide, Nat.mod_eq_of_lt hlt]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_mul, h1, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow]
  rw [show (0x147b : Nat) % 2 ^ 32 = 5243 by decide,
    Nat.mod_eq_of_lt (by omega : r / 4 * 5243 < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : r / 100 < 2 ^ 32)]
  omega

private theorem u16_div100_magic_nomask {r : Nat} (hr : r < 1000) :
    (((BitVec.ofNat 32 r >>> 2) * 0x147b#32) >>> 17) = BitVec.ofNat 32 (r / 100) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_mul, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt (by omega : r < 2 ^ 32),
    show (0x147b : Nat) % 2 ^ 32 = 5243 by decide,
    Nat.mod_eq_of_lt (by omega : r / 2 ^ 2 * 5243 < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : r / 100 < 2 ^ 32)]
  omega

private theorem u16_rem100_magic {r : Nat} (hr : r < 10000) :
    BitVec.ofNat 32 r - BitVec.ofNat 32 (r / 100) * 0x64#32 = BitVec.ofNat 32 (r % 100) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : r < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : r / 100 < 2 ^ 32),
    show (0x64 : Nat) % 2 ^ 32 = 100 by decide,
    Nat.mod_eq_of_lt (by omega : r / 100 * 100 < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : r % 100 < 2 ^ 32)]
  omega

private theorem zext64_ofNat32 {n : Nat} (hn : n < 2 ^ 32) :
    BitVec.zeroExtend 64 (BitVec.ofNat 32 n) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]

private theorem zext64_and8_shl1 {k : Nat} (hk : k < 100) :
    (BitVec.zeroExtend 64 (BitVec.ofNat 32 k) &&& 0xff#64) <<< 1 = BitVec.ofNat 64 (2 * k) := by
  apply BitVec.eq_of_toNat_eq
  have h1 : (BitVec.zeroExtend 64 (BitVec.ofNat 32 k) &&& 0xff#64).toNat = k := by
    rw [BitVec.toNat_and, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
      show (0xff : Nat) % 2 ^ 64 = 2 ^ 8 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega : k < 2 ^ 8)]
  simp only [BitVec.toNat_shiftLeft, h1, BitVec.toNat_ofNat]
  omega

private theorem zext64_shl1 {k : Nat} (hk : k < 100) :
    BitVec.zeroExtend 64 (BitVec.ofNat 32 k) <<< 1 = BitVec.ofNat 64 (2 * k) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : k < 2 ^ 32), Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)]
  omega

private theorem zext64_and16_shl1 {k : Nat} (hk : k < 100) :
    (BitVec.zeroExtend 64 (BitVec.ofNat 32 k) &&& 0xffff#64) <<< 1 = BitVec.ofNat 64 (2 * k) := by
  apply BitVec.eq_of_toNat_eq
  have h1 : (BitVec.zeroExtend 64 (BitVec.ofNat 32 k) &&& 0xffff#64).toNat = k := by
    rw [BitVec.toNat_and, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
      show (0xffff : Nat) % 2 ^ 64 = 2 ^ 16 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega : k < 2 ^ 16)]
  simp only [BitVec.toNat_shiftLeft, h1, BitVec.toNat_ofNat]
  omega

private theorem bv64_and7f_shl1 {d : Nat} (hd : d < 10) :
    (BitVec.ofNat 64 d &&& 0x7f#64) <<< 1 = BitVec.ofNat 64 (2 * d) := by
  match d with
  | 0 => decide | 1 => decide | 2 => decide | 3 => decide | 4 => decide
  | 5 => decide | 6 => decide | 7 => decide | 8 => decide | 9 => decide

private theorem bv32_andf_shl1_zext64 {d : Nat} (hd : d < 10) :
    (((BitVec.ofNat 64 d).truncate 32 &&& 0xf#32) <<< 1).zeroExtend 64 = BitVec.ofNat 64 (2 * d) := by
  match d with
  | 0 => decide | 1 => decide | 2 => decide | 3 => decide | 4 => decide
  | 5 => decide | 6 => decide | 7 => decide | 8 => decide | 9 => decide

private theorem formatDecimalNat_1000_to_9999 {n : Nat} (hlo : 1000 ≤ n) (hhi : n < 10000) :
    formatDecimalNat n = Pure.twoDigitsAscii (n / 100) ++ Pure.twoDigitsAscii (n % 100) := by
  have h := Pure.formatDecimalNat_ge_1000 hlo
  have hdiv : n / 10000 = 0 := Nat.div_eq_of_lt hhi
  have hmod : n % 10000 = n := Nat.mod_eq_of_lt hhi
  simp only [hdiv, ite_true, List.nil_append, hmod, Pure.fourDigitsAscii] at h
  exact h

private theorem formatDecimalNat_10000_to_65535 {n : Nat} (hlo : 10000 ≤ n) (hhi : n < 65536) :
    formatDecimalNat n =
      Pure.digitAscii (n / 10000) ::
        (Pure.twoDigitsAscii ((n % 10000) / 100) ++ Pure.twoDigitsAscii ((n % 10000) % 100)) := by
  have h := Pure.formatDecimalNat_ge_1000 (by omega : 1000 ≤ n)
  have hdiv0 : n / 10000 ≠ 0 := by omega
  have hdiv10 : n / 10000 < 10 := by omega
  simp only [hdiv0, ite_false, Pure.formatDecimalNat_lt_10 hdiv10, Pure.fourDigitsAscii,
    List.singleton_append] at h
  exact h

private theorem ptsTo_cons_merge (p : BitVec 64) (a : BitVec 8) (bs : List (BitVec 8))
    (hbnd : 1 + bs.length ≤ 2 ^ 64) :
    (ptsTo p .full [a] ∗ ptsTo (p + 1#64) .full bs) ⊢ ptsTo p .full (a :: bs) := by
  have h := ptsTo_append (addr := p) (dq := .full) (bs1 := [a]) (bs2 := bs) (by simpa using hbnd)
  simpa using Entails.of_eq h.symm

private theorem ptsTo_pair2_merge (p : BitVec 64) (ab cd : List (BitVec 8))
    (hab : ab.length = 2) (hbnd : ab.length + cd.length ≤ 2 ^ 64) :
    (ptsTo p .full ab ∗ ptsTo (p + 2#64) .full cd) ⊢ ptsTo p .full (ab ++ cd) := by
  have h := ptsTo_append (addr := p) (dq := .full) (bs1 := ab) (bs2 := cd) hbnd
  simpa [hab] using Entails.of_eq h.symm

private theorem reclaim_alloca {N : Nat} (s : BitVec 64) {off : Nat} (bs : List (BitVec 8))
    (hsum : off + bs.length = N) (hN : N ≤ 2 ^ 64) :
    (ptsToUninit s off ∗ ptsTo (s + BitVec.ofNat 64 off) .full bs) ⊢ |==> ptsToUninit s N := by
  refine Entails.trans (sepConj_mono_right _ (ptsTo_uninit_of_full _ bs)) ?_
  refine Entails.trans (bupd_frame_l _ _) ?_
  rw [← ptsToUninit_add (by omega : off + bs.length ≤ 2 ^ 64), hsum]
  exact Entails.refl _

private theorem split_uninit_buf {N : Nat} (s : BitVec 64) {off : Nat} (hoff : off ≤ N)
    (hN : N ≤ 2 ^ 64) :
    ptsToUninit s N ⊢ ptsToUninit s off ∗ ptsToUninit (s + BitVec.ofNat 64 off) (N - off) := by
  rw [← ptsToUninit_add (by omega : off + (N - off) ≤ 2 ^ 64), show off + (N - off) = N by omega]
  exact Entails.refl _

private theorem lut_extract_shallow {pl : LinkPlacement} :
    RODataAtomLoaded decLutAtom pl ⊢
      ⌜(pl.atomAddr decLutAtom.id).toNat + 200 ≤ 2 ^ 64⌝ ∗
      ptsTo (pl.atomAddr decLutAtom.id) .discarded Pure.decDigitsLut := by
  refine Entails.trans (Entails.of_eq (pers_dup _)) ?_
  refine sepConj_mono (Entails.trans (roDataAtomLoaded_bounds decLutAtom pl) ?_)
    (by rw [← decDigitsLut_atom_eq]; exact roData_ptsTo_discarded decLutAtom pl (hlen := by decide +kernel))
  exact pure_elim fun ⟨_, hle⟩ =>
    pure_intro (by change (pl.atomAddr decLutAtom.id).toNat + 200 ≤ 2 ^ 48 at hle; omega)

private def padIntegralV4Spec {onExit : ProcessOutcome → Prop} {ctx : SepProp} {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (prec : BitVec 16)
    (digitsPtr : BitVec 64) (digits : List (BitVec 8)) (s : σ) :
    V4CallSpec SepProp where
  cc := ccId_gpr 6 1
  pre args :=
    match args with
    | [Val.int .w64 a0, Val.int .w64 a1, Val.int .w64 _, Val.int .w64 a3, Val.int .w64 a4, Val.int .w64 a5] =>
        ⌜a0 = fmtPtr ∧ a1.truncate 32 = 1#32 ∧ a3 = 0#64 ∧
          a4 = digitsPtr ∧ a5 = BitVec.ofNat 64 digits.length ∧
          fmtPtr.toNat % 8 = 0 ∧ fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧
          digitsPtr.toNat + digits.length ≤ 2 ^ 64 ∧
          flags &&& 0x200000#32 = 0#32 ∧ flags &&& 0x800000#32 = 0#32⌝ ∗
        ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
        ptsTo digitsPtr .full digits ∗
        vt.recv dataPtr s false
    | _ => ⌜False⌝
  post _ rets :=
    match rets with
    | [Val.int .w64 r0] =>
        ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
        ptsTo digitsPtr .full digits ∗
        ∃ₛ failed : Bool, ∃ₛ s' : σ,
          ⌜vt.onWrite s digits s' failed ∧ r0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
          vt.recv dataPtr s' failed
    | _ => ⌜False⌝

/-! ## 3. `<u8 as core::fmt::Display>::fmt` -/

private abbrev dispU8RetPost {onExit : ProcessOutcome → Prop} {ctx : SepProp} {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ)
    (valPtr : BitVec 64) (vdq : Dfrac) (v : BitVec 8)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (prec : BitVec 16)
    (s : σ) (ab : AllocaId → BitVec 64) : List Val → SepProp :=
  fun rets =>
    |==> (allocaRes displayU8_l2.allocas ab ∗
      match rets with
      | [Val.int .w64 ret] =>
          ptsToU8 valPtr vdq v ∗
          ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
          ∃ₛ failed : Bool, ∃ₛ s' : σ,
            ⌜vt.onWrite s (formatDecimalNat v.toNat) s' failed ∧
              ret.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
            vt.recv dataPtr s' failed
      | _ => ⌜False⌝)

private theorem display_u8_block6 {onExit : ProcessOutcome → Prop} {ctx : SepProp} {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ)
    (valPtr : BitVec 64) (vdq : Dfrac) (v : BitVec 8)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (prec : BitVec 16) (s : σ)
    (envCtx : Arm64EnvCtx) (ab : AllocaId → BitVec 64)
    (hfmt_al : fmtPtr.toNat % 8 = 0) (hfmt_bnd : fmtPtr.toNat + 24 ≤ 2 ^ 64)
    (hf21 : flags &&& 0x200000#32 = 0#32) (hf23 : flags &&& 0x800000#32 = 0#32)
    (hab_bnd : (ab 0).toNat + 3 ≤ 2 ^ 64)
    (hCallPad : ∀ digitsPtr, envCtx.calls 0 (ccId_gpr 6 1)
      (padIntegralV4Spec vt fmtPtr dataPtr fdq flags prec digitsPtr (formatDecimalNat v.toNat) s))
    (curr : Nat) (hcurr : curr + (formatDecimalNat v.toNat).length = 3) :
    (ptsToU8 valPtr vdq v ∗
     ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
     vt.recv dataPtr s false ∗
     ptsToUninit (ab 0) curr ∗
     ptsTo (ab 0 + BitVec.ofNat 64 curr) .full (formatDecimalNat v.toNat)) ⊢
    wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } displayU8_l2 ab
      (dispU8RetPost vt valPtr vdq v fmtPtr dataPtr fdq flags prec s ab)
      (dispU8RetPost vt valPtr vdq v fmtPtr dataPtr fdq flags prec s ab)
      (fun out _ => onExit out) 6
      [Val.int .w64 fmtPtr, Val.int .w64 (BitVec.ofNat 64 curr), Val.int .w64 (ab 0 + 3#64)] := by
  let digits := formatDecimalNat v.toNat
  let digitsPtr := ab 0 + BitVec.ofNat 64 curr
  let pSpec := padIntegralV4Spec vt fmtPtr dataPtr fdq flags prec digitsPtr digits s
  have hdig_bnd : digitsPtr.toNat + digits.length ≤ 2 ^ 64 := by
    have hcurr' : curr + digits.length = 3 := hcurr
    by_cases h0 : digits.length = 0
    · rw [h0, Nat.add_zero]; exact Nat.le_of_lt digitsPtr.isLt
    · have hlo : (ab 0).toNat + curr < 2 ^ 64 := by omega
      have hto : digitsPtr.toNat = (ab 0).toNat + curr := by
        dsimp only [digitsPtr]
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : curr < 2 ^ 64),
          Nat.mod_eq_of_lt hlo]
      omega
  let world0 : WorldState SepProp :=
    { mem := memStateEmpty
      user := ptsToU8 valPtr vdq v ∗
        ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
        vt.recv dataPtr s false ∗ ptsToUninit (ab 0) curr ∗ ptsTo digitsPtr .full digits }
  refine Entails.trans (Q := Shallow.interpWorld (L := arm64V4Arch.logic) shallowStateOfSep world0 ∗ emp)
    (by
      dsimp only [Shallow.interpWorld, shallowStateOfSep, world0, digitsPtr, digits]
      change _ ⊢ (emp ∗ _) ∗ emp; sep_perm) ?_
  wp_erased_steps
  refine wpOps_cons_call_world_sep_erased (stSpec := shallowStateOfSep) (world := world0)
    (spec := pSpec) (F' := ptsToU8 valPtr vdq v ∗ ptsToUninit (ab 0) curr)
    (hCallPad digitsPtr)
    (by
      dsimp only [pSpec, padIntegralV4Spec, Shallow.interpWorld, shallowStateOfSep, world0]
      change (emp ∗ _) ∗ emp ⊢ _
      refine Entails.trans (Q := (ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
          ptsTo digitsPtr .full digits ∗ vt.recv dataPtr s false) ∗
          (ptsToU8 valPtr vdq v ∗ ptsToUninit (ab 0) curr)) (by sep_perm) ?_
      have hbase : (ab 0 + 3#64) - 3#64 = ab 0 := by bv_solve
      have hlen : 3#64 - BitVec.ofNat 64 curr = BitVec.ofNat 64 digits.length := by
        have h3 : (3#64 : BitVec 64) = BitVec.ofNat 64 (curr + digits.length) := by rw [hcurr]
        rw [h3, BitVec.ofNat_add]; bv_solve
      exact sepConj_mono_left _ (pure_sepConj_intro_left
        ⟨by simp [BitVec.zero_or], rfl, rfl, by rw [hbase], hlen,
          hfmt_al, hfmt_bnd, hdig_bnd, hf21, hf23⟩ (Entails.refl _)))
    fun retVals => ?_
  dsimp only [pSpec, padIntegralV4Spec]
  match hrv : retVals with
  | [] | .int .w8 _ :: _ | .int .w16 _ :: _ | .int .w32 _ :: _ | .bool _ :: _ | .v128 _ :: _ | .int .w64 _ :: _ :: _ =>
    subst hrv; exact Entails.trans (sepConj_elim_left _ _) (pure_elim False.elim)
  | [.int .w64 r0] =>
    subst hrv
    wp_erased_steps
    dsimp only [dispU8RetPost]
    have hAll : allocaRes displayU8_l2.allocas ab =
        (⌜(ab 0).toNat + 3 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 3) := by
      dsimp only [allocaRes, allocaResAux, displayU8_l2]; rw [sepConj_emp]
    rw [hAll]
    refine Entails.trans (Q := (ptsToUninit (ab 0) curr ∗ ptsTo digitsPtr .full digits) ∗
        (ptsToU8 valPtr vdq v ∗
         ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
         ∃ₛ failed : Bool, ∃ₛ s' : σ,
           ⌜vt.onWrite s digits s' failed ∧ r0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
           vt.recv dataPtr s' failed)) (by sep_perm) ?_
    refine Entails.trans (sepConj_mono_left _ (reclaim_alloca (N := 3) (ab 0) digits hcurr (by decide))) ?_
    refine Entails.trans (bupd_frame_r _ _) ?_
    refine bupd_mono ?_
    exact sepConj_mono_left _ (pure_sepConj_intro_left hab_bnd (Entails.refl _))

private theorem display_u8_block5 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ)
    (valPtr : BitVec 64) (vdq : Dfrac) (v : BitVec 8)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (prec : BitVec 16) (s : σ)
    (envCtx : Arm64EnvCtx) (ab : AllocaId → BitVec 64)
    (hlut_nw : (pl.atomAddr decLutAtom.id).toNat + 200 ≤ 2 ^ 64)
    (hfmt_al : fmtPtr.toNat % 8 = 0) (hfmt_bnd : fmtPtr.toNat + 24 ≤ 2 ^ 64)
    (hf21 : flags &&& 0x200000#32 = 0#32) (hf23 : flags &&& 0x800000#32 = 0#32)
    (hab_bnd : (ab 0).toNat + 3 ≤ 2 ^ 64)
    (hCallPad : ∀ digitsPtr, envCtx.calls 0 (ccId_gpr 6 1)
      (padIntegralV4Spec vt fmtPtr dataPtr fdq flags prec digitsPtr (formatDecimalNat v.toNat) s))
    (d : Nat) (hd : d < 10) (curr : Nat) (hcurr_pos : 1 ≤ curr)
    (suffix : List (BitVec 8)) (hcurr_sum : curr + suffix.length = 3)
    (hfmt_eq : formatDecimalNat v.toNat = Pure.digitAscii d :: suffix) :
    (ptsTo (pl.atomAddr decLutAtom.id) .discarded Pure.decDigitsLut ∗
     ptsToU8 valPtr vdq v ∗
     ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
     vt.recv dataPtr s false ∗
     ptsToUninit (ab 0) curr ∗
     ptsTo (ab 0 + BitVec.ofNat 64 curr) .full suffix) ⊢
    wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } displayU8_l2 ab
      (dispU8RetPost vt valPtr vdq v fmtPtr dataPtr fdq flags prec s ab)
      (dispU8RetPost vt valPtr vdq v fmtPtr dataPtr fdq flags prec s ab)
      (fun out _ => onExit out) 5
      [Val.int .w64 fmtPtr, Val.int .w64 (BitVec.ofNat 64 curr),
       Val.int .w64 (pl.atomAddr decLutAtom.id),
       Val.int .w64 (BitVec.ofNat 64 d), Val.int .w64 (ab 0 + 3#64)] := by
  let world0 : WorldState SepProp :=
    { mem := decLutMem pl
      user := ptsToU8 valPtr vdq v ∗
        ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
        vt.recv dataPtr s false ∗ ptsToUninit (ab 0) curr ∗
        ptsTo (ab 0 + BitVec.ofNat 64 curr) .full suffix }
  refine Entails.trans (Q := Shallow.interpWorld (L := arm64V4Arch.logic) shallowStateOfSep world0 ∗ emp)
    (by
      dsimp only [Shallow.interpWorld, shallowStateOfSep, world0]
      change _ ⊢ ((ptsTo (pl.atomAddr decLutAtom.id) .discarded Pure.decDigitsLut ∗ emp) ∗ _) ∗ emp
      sep_perm) ?_
  wp_erased_steps
  refine wpOps_cons_load_world_off_erased (stSpec := shallowStateOfSep) (world := world0)
    (oid := 0) (off := 2 * d + 1) rfl hlut_nw (decLutMem_wellSized pl)
    (by
      change (pl.atomAddr decLutAtom.id + (BitVec.ofNat 64 d &&& 0x7f#64) <<< 1) + 1#64 =
        pl.atomAddr decLutAtom.id + BitVec.ofNat 64 (2 * d + 1)
      rw [bv64_and7f_shl1 hd, BitVec.add_assoc, ← BitVec.ofNat_add])
    (by change 2 * d + 1 + 1 ≤ 200; omega) ?_
  rw [decLutMem_loadVal_w8_odd pl hd]
  wp_erased_steps
  have hsplit := split_uninit_buf (N := curr) (ab 0) (off := curr - 1) (by omega) (by omega)
  rw [show curr - (curr - 1) = 1 by omega] at hsplit
  refine Entails.trans (Q := ptsToUninit (ab 0 + BitVec.ofNat 64 (curr - 1)) 1 ∗
      (ptsToU8 valPtr vdq v ∗
       ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
       vt.recv dataPtr s false ∗ ptsToUninit (ab 0) (curr - 1) ∗
       ptsTo (ab 0 + BitVec.ofNat 64 curr) .full suffix))
    (by
      dsimp only [Shallow.interpWorld, shallowStateOfSep, world0]
      change ((ptsTo (pl.atomAddr decLutAtom.id) .discarded Pure.decDigitsLut ∗ emp) ∗ _) ∗ emp ⊢ _
      refine Entails.trans (Q := (ptsToUninit (ab 0) curr ∗
          (ptsToU8 valPtr vdq v ∗
           ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
           vt.recv dataPtr s false ∗ ptsTo (ab 0 + BitVec.ofNat 64 curr) .full suffix)) ∗
          ptsTo (pl.atomAddr decLutAtom.id) .discarded Pure.decDigitsLut) (by sep_perm) ?_
      refine Entails.trans (sepConj_elim_left _ _) ?_
      exact Entails.trans (sepConj_mono_left _ hsplit) (by sep_perm)) ?_
  have hcurr_sub : BitVec.ofNat 64 curr - 1#64 = BitVec.ofNat 64 (curr - 1) := by
    rw [show curr = (curr - 1) + 1 by omega, BitVec.ofNat_add]
    exact BitVec.add_sub_cancel _ _
  have hbase : (ab 0 + 3#64) - 3#64 = ab 0 := by bv_solve
  refine wpOps_store_uninit_arm64 (w := .w8) (a := ab 0 + BitVec.ofNat 64 (curr - 1)) ?_ ?_
  · change ((ab 0 + 3#64) - 3#64) + (BitVec.ofNat 64 curr - 1#64) = ab 0 + BitVec.ofNat 64 (curr - 1)
    rw [hbase, hcurr_sub]
  wp_erased_steps
  rw [hcurr_sub]
  have hnext : ab 0 + BitVec.ofNat 64 (curr - 1) + 1#64 = ab 0 + BitVec.ofNat 64 curr := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, show curr - 1 + 1 = curr by omega]
  refine Entails.trans (Q := (ptsTo (ab 0 + BitVec.ofNat 64 (curr - 1)) .full [Pure.digitAscii d] ∗
      ptsTo (ab 0 + BitVec.ofNat 64 (curr - 1) + 1#64) .full suffix) ∗
      (ptsToU8 valPtr vdq v ∗
       ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
       vt.recv dataPtr s false ∗ ptsToUninit (ab 0) (curr - 1)))
    (by rw [hnext]; sep_perm) ?_
  refine Entails.trans (sepConj_mono_left _ (ptsTo_cons_merge _ _ _ (by omega))) ?_
  rw [← hfmt_eq]
  exact Entails.trans (by sep_perm)
    (display_u8_block6 vt valPtr vdq v fmtPtr dataPtr fdq flags prec s envCtx ab
      hfmt_al hfmt_bnd hf21 hf23 hab_bnd hCallPad (curr - 1) (by rw [hfmt_eq]; simp; omega))

/-- Atom-level verification of `<u8 as core::fmt::Display>::fmt`. -/
public theorem display_u8_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ)
    (valPtr : BitVec 64) (vdq : Dfrac) (v : BitVec 8)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (prec : BitVec 16) (s : σ)
    (hcode_disp : ctx ⊢
      CodeAtomLoaded rNvXNtNtNtCs2kXltWtc1W_4core3fmt3num3imphNtB6_7Display3fmtAtom pl)
    (hlut : ctx ⊢ RODataAtomLoaded lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom pl)
    (hsym_pad : pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integral" =
      pl.atomAddr rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id)
    (hcode_pad : ctx ⊢
      CodeAtomLoaded rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom pl)
    (hcode_wp : ctx ⊢
      CodeAtomLoaded rNvNvMsa_NtCs2kXltWtc1W_4core3fmtNtB7_9Formatter12pad_integral12write_prefixAtom pl)
    (hven_pad : pl.veneerAt
      rNvXNtNtNtCs2kXltWtc1W_4core3fmt3num3imphNtB6_7Display3fmtAtom.id 0x94 = none)
    (hven_wp : pl.veneerAt
      rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id 0x88 = none) :
    AbiCallOk onExit
      (pl.atomAddr rNvXNtNtNtCs2kXltWtc1W_4core3fmt3num3imphNtB6_7Display3fmtAtom.id)
      ctx
      (displayU8Spec vt valPtr vdq v fmtPtr dataPtr fdq flags prec s) := by
  let lutAddr := pl.atomAddr decLutAtom.id
  let padStack := Nat.max 160 vt.stackNeed
  have hven : ctx ⊢ AtomVeneersLoaded
      rNvXNtNtNtCs2kXltWtc1W_4core3fmt3num3imphNtB6_7Display3fmtAtom pl := by
    have hall : rNvXNtNtNtCs2kXltWtc1W_4core3fmt3num3imphNtB6_7Display3fmtAtom.relocs.all (fun r =>
        !(r.kind == .call26 || r.kind == .jump26) || decide (r.offset = 0x94)) = true := by
      decide +kernel
    refine Entails.trans (affine_elim ctx) (atomVeneersLoaded_of_relocs fun r hr hkind => ?_)
    have h1 := List.all_eq_true.mp hall r hr
    have hk : (r.kind == .call26 || r.kind == .jump26) = true := by
      rcases hkind with h | h <;> simp [h]
    have hoff : r.offset = 0x94 := by simpa [hk] using h1
    rw [hoff]; exact hven_pad
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun _ => lutAddr
      calls := fun sym cc spec =>
        sym = 0 ∧ cc = ccId_gpr 6 1 ∧
        ∃ digitsPtr : BitVec 64,
          spec = padIntegralV4Spec vt fmtPtr dataPtr fdq flags prec digitsPtr (formatDecimalNat v.toNat) s
      callsInd := fun _ _ _ => False }
  have hLower := displayU8_lower_l2 (onExit := onExit) pl ctx envCtx padStack hcode_disp hven rfl
    (fun sig spec hSig ⟨_, _, digitsPtr, hsp⟩ => by
      subst hsp
      refine ⟨rfl, ?_⟩
      have hPadOk := pad_integral_sym_ok onExit pl ctx vt fmtPtr dataPtr fdq flags prec
        digitsPtr .full (formatDecimalNat v.toNat) s hsym_pad hcode_pad hcode_wp hven_wp
      simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase, BitVec.add_zero] using
        fnSpecAt_of_abiCallOk_v4 (cc := cc6_1) (stackNeed := padStack) hSig (Nat.le_refl _)
          (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hPadOk)
  let v4Spec : V4CallSpec SepProp :=
    { cc := ccId_gpr 2 1
      pre := fun args =>
        match args with
        | [Val.int .w64 a0, Val.int .w64 a1] =>
            ctx ∗
            ⌜a0 = valPtr ∧ a1 = fmtPtr ∧ fmtPtr.toNat % 8 = 0 ∧ fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧
              flags &&& 0x200000#32 = 0#32 ∧ flags &&& 0x800000#32 = 0#32⌝ ∗
            ptsToU8 valPtr vdq v ∗
            ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
            vt.recv dataPtr s false
        | _ => ⌜False⌝
      post := fun _ rets =>
        match rets with
        | [Val.int .w64 ret] =>
            ptsToU8 valPtr vdq v ∗
            ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
            ∃ₛ failed : Bool, ∃ₛ s' : σ,
              ⌜vt.onWrite s (formatDecimalNat v.toNat) s' failed ∧
                ret.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
              vt.recv dataPtr s' failed
        | _ => ⌜False⌝ }
  refine abiCallOk_intro_ctx ?_
  refine abiCallOk_of_v4_noTpidr (envCtx := envCtx) (cc := cc2_1)
    (stackNeed := 32 + padStack) (fn := displayU8_l2) (v4Spec := v4Spec)
    (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hLower ?_
  intro args ab
  dsimp only [v4Spec]
  have hAll : allocaRes displayU8_l2.allocas ab =
      (⌜(ab 0).toNat + 3 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 3) := by
    dsimp only [allocaRes, allocaResAux, displayU8_l2]; rw [sepConj_emp]
  rw [hAll]
  split
  · rename_i a0 a1
    refine Entails.trans (Q := ⌜a0 = valPtr ∧ a1 = fmtPtr ∧ fmtPtr.toNat % 8 = 0 ∧
        fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧ flags &&& 0x200000#32 = 0#32 ∧ flags &&& 0x800000#32 = 0#32⌝ ∗
      (⌜(ab 0).toNat + 3 ≤ 2 ^ 64⌝ ∗
      (ctx ∗ ptsToU8 valPtr vdq v ∗
       ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
       vt.recv dataPtr s false ∗ ptsToUninit (ab 0) 3))) (by sep_perm) ?_
    refine pure_sepConj_elim_left fun ⟨ha0, ha1, hfmt_al, hfmt_bnd, hf21, hf23⟩ => ?_
    refine pure_sepConj_elim_left fun hab_bnd => ?_
    rw [ha0, ha1]
    refine Entails.trans (Q := ⌜lutAddr.toNat + 200 ≤ 2 ^ 64⌝ ∗
        (ptsTo lutAddr .discarded Pure.decDigitsLut ∗ ptsToU8 valPtr vdq v ∗
         ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
         vt.recv dataPtr s false ∗ ptsToUninit (ab 0) 3))
      (by
        refine Entails.trans (sepConj_mono_left _ (Entails.trans hlut lut_extract_shallow)) ?_
        sep_perm) ?_
    refine pure_sepConj_elim_left fun hlut_nw => ?_
    have hValNw : valPtr.toNat + 1 ≤ 2 ^ 64 := valPtr.isLt
    let valMem := memStateSingleImmut vdq valPtr [v]
    have hValWs : valMem.WellSized := memStateSingleImmut_wellSized vdq valPtr [v]
    have hLoadVal : valMem.loadVal .w8 ⟨0, 0, 1⟩ = .int .w8 v := by
      refine loadVal_w8_eq ?_; rfl
    let world0 : WorldState SepProp :=
      { mem := valMem
        user := ptsTo lutAddr .discarded Pure.decDigitsLut ∗
          ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
          vt.recv dataPtr s false ∗ ptsToUninit (ab 0) 3 }
    refine Entails.trans (Q := Shallow.interpWorld (L := arm64V4Arch.logic) shallowStateOfSep world0 ∗ emp)
      (by
        dsimp only [Shallow.interpWorld, shallowStateOfSep, world0, ptsToU8]
        change _ ⊢ ((ptsTo valPtr vdq [v] ∗ emp) ∗ _) ∗ emp; sep_perm) ?_
    -- Block 0: load v, check v < 10
    wp_erased_steps
    refine wpOps_cons_load_world_off_erased (stSpec := shallowStateOfSep) (world := world0)
      (oid := 0) (off := 0) rfl hValNw hValWs (by simp) (by change 0 + 1 ≤ 1; decide) ?_
    rw [hLoadVal]
    wp_erased_steps
    rw [← hAll, show arm64V4Arch.symAddr envCtx 1 = lutAddr from rfl]
    have hcond0 : (BitVec.zeroExtend 32 v).ult 10#32 = decide (v.toNat < 10) := by
      have hv := v.isLt
      simp only [BitVec.ult, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : v.toNat < 2 ^ 32)]
    rw [hcond0]
    by_cases hv10 : v.toNat < 10
    · -- v < 10 -> Block 3
      simp only [decide_eq_true hv10, ↓reduceIte]
      wp_erased_steps
      have htr : ((v.zeroExtend 64).truncate 32).zeroExtend 64 = BitVec.ofNat 64 v.toNat := by
        have hv := v.isLt; apply BitVec.eq_of_toNat_eq
        simp [BitVec.truncate_eq_setWidth, BitVec.zeroExtend,
          Nat.mod_eq_of_lt (by omega : v.toNat < 2 ^ 64)]
      have hcond3 : ((v.zeroExtend 64).truncate 32 == 0#32) = decide (v.toNat = 0) := by
        have hv := v.isLt
        by_cases h0 : v.toNat = 0
        · have hv0 : v = 0#8 := BitVec.eq_of_toNat_eq h0
          subst hv0; decide
        · rw [decide_eq_false h0, beq_eq_false_iff_ne]
          intro heq
          have ht := congrArg BitVec.toNat heq
          simp [BitVec.truncate_eq_setWidth, BitVec.zeroExtend,
            Nat.mod_eq_of_lt (by omega : v.toNat < 2 ^ 32)] at ht
          omega
      rw [hcond3, htr]
      have hfmt_lt10 : formatDecimalNat v.toNat = Pure.digitAscii v.toNat :: [] :=
        Pure.formatDecimalNat_lt_10 hv10
      by_cases hv0 : v.toNat = 0
      · simp only [decide_eq_true hv0, ↓reduceIte]
        refine Entails.trans (Q := (ptsTo lutAddr .discarded Pure.decDigitsLut ∗
            ptsToU8 valPtr vdq v ∗
            ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
            vt.recv dataPtr s false ∗ ptsToUninit (ab 0) 3 ∗
            ptsTo (ab 0 + BitVec.ofNat 64 3) .full []))
          (by
            dsimp only [Shallow.interpWorld, shallowStateOfSep, world0, ptsToU8]
            change ((ptsTo valPtr vdq [v] ∗ emp) ∗ _) ∗ emp ⊢ _
            rw [ptsTo_nil]; sep_perm) ?_
        exact display_u8_block5 vt valPtr vdq v fmtPtr dataPtr fdq flags prec s envCtx ab
          hlut_nw hfmt_al hfmt_bnd hf21 hf23 hab_bnd (fun dp => ⟨rfl, rfl, dp, rfl⟩)
          v.toNat hv10 3 (by omega) [] rfl hfmt_lt10
      · simp only [decide_eq_false hv0, Bool.false_eq_true, ↓reduceIte]
        -- Block 4: v ≠ 0 -> Block 5
        wp_erased_steps
        have hcond4 : ((BitVec.ofNat 64 v.toNat).truncate 32 == 0#32) = false := by
          rw [beq_eq_false_iff_ne]; intro heq
          have ht := congrArg BitVec.toNat heq
          simp [BitVec.truncate_eq_setWidth, Nat.mod_eq_of_lt (by omega : v.toNat < 2 ^ 32)] at ht
          omega
        simp only [hcond4, Bool.false_eq_true, ↓reduceIte]
        refine Entails.trans (Q := (ptsTo lutAddr .discarded Pure.decDigitsLut ∗
            ptsToU8 valPtr vdq v ∗
            ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
            vt.recv dataPtr s false ∗ ptsToUninit (ab 0) 3 ∗
            ptsTo (ab 0 + BitVec.ofNat 64 3) .full []))
          (by
            dsimp only [Shallow.interpWorld, shallowStateOfSep, world0, ptsToU8]
            change ((ptsTo valPtr vdq [v] ∗ emp) ∗ _) ∗ emp ⊢ _
            rw [ptsTo_nil]; sep_perm) ?_
        exact display_u8_block5 vt valPtr vdq v fmtPtr dataPtr fdq flags prec s envCtx ab
          hlut_nw hfmt_al hfmt_bnd hf21 hf23 hab_bnd (fun dp => ⟨rfl, rfl, dp, rfl⟩)
          v.toNat hv10 3 (by omega) [] rfl hfmt_lt10
    · -- 10 ≤ v < 256 -> Block 1
      simp only [decide_eq_false hv10, Bool.false_eq_true, ↓reduceIte]
      have hv_ge10 : 10 ≤ v.toNat := by omega
      have hv_lt256 : v.toNat < 256 := v.isLt
      have hq_lt10 : v.toNat / 100 < 10 := by omega
      have hr_lt100 : v.toNat % 100 < 100 := Nat.mod_lt _ (by decide)
      have htr_v : (v.zeroExtend 64).truncate 32 = v.zeroExtend 32 := by
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.truncate_eq_setWidth, BitVec.zeroExtend,
          Nat.mod_eq_of_lt (by omega : v.toNat < 2 ^ 32)]
      let world1 : WorldState SepProp :=
        { mem := decLutMem pl
          user := ptsToU8 valPtr vdq v ∗
            ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
            vt.recv dataPtr s false ∗ ptsToUninit (ab 0) 3 }
      refine Entails.trans (Q := Shallow.interpWorld (L := arm64V4Arch.logic) shallowStateOfSep world1 ∗ emp)
        (by
          dsimp only [Shallow.interpWorld, shallowStateOfSep, world0, world1, ptsToU8]
          change ((ptsTo valPtr vdq [v] ∗ emp) ∗ _) ∗ emp ⊢
            ((ptsTo lutAddr .discarded Pure.decDigitsLut ∗ emp) ∗ _) ∗ emp
          sep_perm) ?_
      wp_erased_steps
      rw [htr_v, u8_div100_magic v, zext64_ofNat32 (n := v.toNat / 100) (by omega),
          u8_rem100_magic v, zext64_and8_shl1 hr_lt100]
      refine wpOps_cons_load_world_off_erased (stSpec := shallowStateOfSep) (world := world1)
        (oid := 0) (off := 2 * (v.toNat % 100)) rfl hlut_nw (decLutMem_wellSized pl)
        (by simp [lutAddr]) (by change 2 * (v.toNat % 100) + 2 ≤ 200; omega) ?_
      rw [decLutMem_loadVal_w16 pl hr_lt100]
      wp_erased_steps
      have hsplit := split_uninit_buf (N := 3) (ab 0) (off := 1) (by decide) (by decide)
      rw [show (3 - 1 : Nat) = 2 by decide] at hsplit
      refine Entails.trans (Q := ptsToUninit (ab 0 + 1#64) 2 ∗
          (ptsTo lutAddr .discarded Pure.decDigitsLut ∗
           ptsToU8 valPtr vdq v ∗
           ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
           vt.recv dataPtr s false ∗ ptsToUninit (ab 0) 1))
        (by
          dsimp only [Shallow.interpWorld, shallowStateOfSep, world1]
          change ((ptsTo lutAddr .discarded Pure.decDigitsLut ∗ emp) ∗ _) ∗ emp ⊢ _
          refine Entails.trans (Q := ptsToUninit (ab 0) 3 ∗
            (ptsTo lutAddr .discarded Pure.decDigitsLut ∗
             ptsToU8 valPtr vdq v ∗
             ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
             vt.recv dataPtr s false)) (by sep_perm) ?_
          exact Entails.trans (sepConj_mono_left _ hsplit) (by sep_perm)) ?_
      refine wpOps_store_uninit_arm64 (w := .w16) (a := ab 0 + 1#64) ?_ ?_
      · change (ab 0 + 3#64) + 0xfffffffffffffffe#64 = ab 0 + 1#64; bv_solve
      wp_erased_steps
      change (ptsTo (ab 0 + 1#64) .full (Val.encodeLE .w16 (Val.decodeLE .w16 (Pure.twoDigitsAscii (v.toNat % 100)))) ∗ _) ⊢ _
      rw [encodeLE_decodeLE_w16_twoDigits]
      have hcond1 : (v.zeroExtend 32 != 0#32) = true := by
        rw [bne_iff_ne]; intro heq
        have ht := congrArg BitVec.toNat heq
        simp [BitVec.zeroExtend, Nat.mod_eq_of_lt (by omega : v.toNat < 2 ^ 32)] at ht
        omega
      simp only [htr_v, hcond1, ↓reduceIte]
      -- Block 4: branch on q = v / 100 == 0
      wp_erased_steps
      have hcond4 : ((BitVec.ofNat 64 (v.toNat / 100)).truncate 32 == 0#32) = decide (v.toNat < 100) := by
        by_cases h100 : v.toNat < 100
        · rw [decide_eq_true h100, show v.toNat / 100 = 0 by omega]; decide
        · rw [decide_eq_false h100, beq_eq_false_iff_ne]; intro heq
          have ht := congrArg BitVec.toNat heq
          simp [BitVec.truncate_eq_setWidth, Nat.mod_eq_of_lt (by omega : v.toNat / 100 < 2 ^ 32)] at ht
          omega
      rw [hcond4]
      by_cases hv100 : v.toNat < 100
      · -- 10 ≤ v < 100 -> Block 6
        simp only [decide_eq_true hv100, ↓reduceIte]
        have hfmt_eq : formatDecimalNat v.toNat = Pure.twoDigitsAscii (v.toNat % 100) := by
          rw [Nat.mod_eq_of_lt hv100]; exact Pure.formatDecimalNat_10_to_99 hv_ge10 hv100
        rw [← hfmt_eq]
        refine Entails.trans (Q := (ptsToU8 valPtr vdq v ∗
            ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
            vt.recv dataPtr s false ∗ ptsToUninit (ab 0) 1 ∗
            ptsTo (ab 0 + BitVec.ofNat 64 1) .full (formatDecimalNat v.toNat)) ∗
            ptsTo lutAddr .discarded Pure.decDigitsLut) (by sep_perm) ?_
        refine Entails.trans (sepConj_elim_left _ _) ?_
        exact display_u8_block6 vt valPtr vdq v fmtPtr dataPtr fdq flags prec s envCtx ab
          hfmt_al hfmt_bnd hf21 hf23 hab_bnd (fun dp => ⟨rfl, rfl, dp, rfl⟩) 1
          (by rw [hfmt_eq, Pure.twoDigitsAscii_length])
      · -- 100 ≤ v < 256 -> Block 5
        simp only [decide_eq_false hv100, Bool.false_eq_true, ↓reduceIte]
        have hfmt_eq : formatDecimalNat v.toNat =
            Pure.digitAscii (v.toNat / 100) :: Pure.twoDigitsAscii (v.toNat % 100) :=
          Pure.formatDecimalNat_100_to_999 (by omega) (by omega)
        exact Entails.trans (by sep_perm)
          (display_u8_block5 vt valPtr vdq v fmtPtr dataPtr fdq flags prec s envCtx ab
            hlut_nw hfmt_al hfmt_bnd hf21 hf23 hab_bnd (fun dp => ⟨rfl, rfl, dp, rfl⟩)
            (v.toNat / 100) hq_lt10 1 (by omega) (Pure.twoDigitsAscii (v.toNat % 100))
            (by rw [Pure.twoDigitsAscii_length]) hfmt_eq)
  · exact pure_sepConj_elim_left False.elim

#derive_fn_specs sym "_RNvXNtNtNtCs2kXltWtc1W_4core3fmt3num3imphNtB6_7Display3fmt"
  from display_u8_atom_ok as display_u8_sym_ok

/-! ## 4. `<u16 as core::fmt::Display>::fmt` -/

private abbrev dispU16RetPost {onExit : ProcessOutcome → Prop} {ctx : SepProp} {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ)
    (valPtr : BitVec 64) (vdq : Dfrac) (v : BitVec 16)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (prec : BitVec 16)
    (s : σ) (ab : AllocaId → BitVec 64) : List Val → SepProp :=
  fun rets =>
    |==> (allocaRes displayU16_l2.allocas ab ∗
      match rets with
      | [Val.int .w64 ret] =>
          ptsToU16 valPtr vdq v ∗
          ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
          ∃ₛ failed : Bool, ∃ₛ s' : σ,
            ⌜vt.onWrite s (formatDecimalNat v.toNat) s' failed ∧
              ret.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
            vt.recv dataPtr s' failed
      | _ => ⌜False⌝)

private theorem display_u16_block9 {onExit : ProcessOutcome → Prop} {ctx : SepProp} {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ)
    (valPtr : BitVec 64) (vdq : Dfrac) (v : BitVec 16)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (prec : BitVec 16) (s : σ)
    (envCtx : Arm64EnvCtx) (ab : AllocaId → BitVec 64)
    (hfmt_al : fmtPtr.toNat % 8 = 0) (hfmt_bnd : fmtPtr.toNat + 24 ≤ 2 ^ 64)
    (hf21 : flags &&& 0x200000#32 = 0#32) (hf23 : flags &&& 0x800000#32 = 0#32)
    (hab_bnd : (ab 0).toNat + 5 ≤ 2 ^ 64)
    (hCallPad : ∀ digitsPtr, envCtx.calls 0 (ccId_gpr 6 1)
      (padIntegralV4Spec vt fmtPtr dataPtr fdq flags prec digitsPtr (formatDecimalNat v.toNat) s))
    (curr : Nat) (hcurr : curr + (formatDecimalNat v.toNat).length = 5) :
    (ptsToU16 valPtr vdq v ∗
     ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
     vt.recv dataPtr s false ∗
     ptsToUninit (ab 0) curr ∗
     ptsTo (ab 0 + BitVec.ofNat 64 curr) .full (formatDecimalNat v.toNat)) ⊢
    wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } displayU16_l2 ab
      (dispU16RetPost vt valPtr vdq v fmtPtr dataPtr fdq flags prec s ab)
      (dispU16RetPost vt valPtr vdq v fmtPtr dataPtr fdq flags prec s ab)
      (fun out _ => onExit out) 9
      [Val.int .w64 fmtPtr, Val.int .w64 (BitVec.ofNat 64 curr), Val.int .w64 (ab 0 + 5#64)] := by
  let digits := formatDecimalNat v.toNat
  let digitsPtr := ab 0 + BitVec.ofNat 64 curr
  let pSpec := padIntegralV4Spec vt fmtPtr dataPtr fdq flags prec digitsPtr digits s
  have hdig_bnd : digitsPtr.toNat + digits.length ≤ 2 ^ 64 := by
    have hcurr' : curr + digits.length = 5 := hcurr
    by_cases h0 : digits.length = 0
    · rw [h0, Nat.add_zero]; exact Nat.le_of_lt digitsPtr.isLt
    · have hlo : (ab 0).toNat + curr < 2 ^ 64 := by omega
      have hto : digitsPtr.toNat = (ab 0).toNat + curr := by
        dsimp only [digitsPtr]
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : curr < 2 ^ 64),
          Nat.mod_eq_of_lt hlo]
      omega
  let world0 : WorldState SepProp :=
    { mem := memStateEmpty
      user := ptsToU16 valPtr vdq v ∗
        ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
        vt.recv dataPtr s false ∗ ptsToUninit (ab 0) curr ∗ ptsTo digitsPtr .full digits }
  refine Entails.trans (Q := Shallow.interpWorld (L := arm64V4Arch.logic) shallowStateOfSep world0 ∗ emp)
    (by
      dsimp only [Shallow.interpWorld, shallowStateOfSep, world0, digitsPtr, digits]
      change _ ⊢ (emp ∗ _) ∗ emp; sep_perm) ?_
  wp_erased_steps
  refine wpOps_cons_call_world_sep_erased (stSpec := shallowStateOfSep) (world := world0)
    (spec := pSpec) (F' := ptsToU16 valPtr vdq v ∗ ptsToUninit (ab 0) curr)
    (hCallPad digitsPtr)
    (by
      dsimp only [pSpec, padIntegralV4Spec, Shallow.interpWorld, shallowStateOfSep, world0]
      change (emp ∗ _) ∗ emp ⊢ _
      refine Entails.trans (Q := (ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
          ptsTo digitsPtr .full digits ∗ vt.recv dataPtr s false) ∗
          (ptsToU16 valPtr vdq v ∗ ptsToUninit (ab 0) curr)) (by sep_perm) ?_
      have hbase : (ab 0 + 5#64) - 5#64 = ab 0 := by bv_solve
      have hlen : 5#64 - BitVec.ofNat 64 curr = BitVec.ofNat 64 digits.length := by
        have h5 : (5#64 : BitVec 64) = BitVec.ofNat 64 (curr + digits.length) := by rw [hcurr]
        rw [h5, BitVec.ofNat_add]; bv_solve
      exact sepConj_mono_left _ (pure_sepConj_intro_left
        ⟨by simp [BitVec.zero_or], rfl, rfl, by rw [hbase], hlen,
          hfmt_al, hfmt_bnd, hdig_bnd, hf21, hf23⟩ (Entails.refl _)))
    fun retVals => ?_
  dsimp only [pSpec, padIntegralV4Spec]
  match hrv : retVals with
  | [] | .int .w8 _ :: _ | .int .w16 _ :: _ | .int .w32 _ :: _ | .bool _ :: _ | .v128 _ :: _ | .int .w64 _ :: _ :: _ =>
    subst hrv; exact Entails.trans (sepConj_elim_left _ _) (pure_elim False.elim)
  | [.int .w64 r0] =>
    subst hrv
    wp_erased_steps
    dsimp only [dispU16RetPost]
    have hAll : allocaRes displayU16_l2.allocas ab =
        (⌜(ab 0).toNat + 5 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 5) := by
      dsimp only [allocaRes, allocaResAux, displayU16_l2]; rw [sepConj_emp]
    rw [hAll]
    refine Entails.trans (Q := (ptsToUninit (ab 0) curr ∗ ptsTo digitsPtr .full digits) ∗
        (ptsToU16 valPtr vdq v ∗
         ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
         ∃ₛ failed : Bool, ∃ₛ s' : σ,
           ⌜vt.onWrite s digits s' failed ∧ r0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
           vt.recv dataPtr s' failed)) (by sep_perm) ?_
    refine Entails.trans (sepConj_mono_left _ (reclaim_alloca (N := 5) (ab 0) digits hcurr (by decide))) ?_
    refine Entails.trans (bupd_frame_r _ _) ?_
    refine bupd_mono ?_
    exact sepConj_mono_left _ (pure_sepConj_intro_left hab_bnd (Entails.refl _))

private theorem display_u16_block8 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ)
    (valPtr : BitVec 64) (vdq : Dfrac) (v : BitVec 16)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (prec : BitVec 16) (s : σ)
    (envCtx : Arm64EnvCtx) (ab : AllocaId → BitVec 64)
    (hlut_nw : (pl.atomAddr decLutAtom.id).toNat + 200 ≤ 2 ^ 64)
    (hfmt_al : fmtPtr.toNat % 8 = 0) (hfmt_bnd : fmtPtr.toNat + 24 ≤ 2 ^ 64)
    (hf21 : flags &&& 0x200000#32 = 0#32) (hf23 : flags &&& 0x800000#32 = 0#32)
    (hab_bnd : (ab 0).toNat + 5 ≤ 2 ^ 64)
    (hCallPad : ∀ digitsPtr, envCtx.calls 0 (ccId_gpr 6 1)
      (padIntegralV4Spec vt fmtPtr dataPtr fdq flags prec digitsPtr (formatDecimalNat v.toNat) s))
    (d : Nat) (hd : d < 10) (curr : Nat) (hcurr_pos : 1 ≤ curr)
    (suffix : List (BitVec 8)) (hcurr_sum : curr + suffix.length = 5)
    (hfmt_eq : formatDecimalNat v.toNat = Pure.digitAscii d :: suffix) :
    (ptsTo (pl.atomAddr decLutAtom.id) .discarded Pure.decDigitsLut ∗
     ptsToU16 valPtr vdq v ∗
     ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
     vt.recv dataPtr s false ∗
     ptsToUninit (ab 0) curr ∗
     ptsTo (ab 0 + BitVec.ofNat 64 curr) .full suffix) ⊢
    wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } displayU16_l2 ab
      (dispU16RetPost vt valPtr vdq v fmtPtr dataPtr fdq flags prec s ab)
      (dispU16RetPost vt valPtr vdq v fmtPtr dataPtr fdq flags prec s ab)
      (fun out _ => onExit out) 8
      [Val.int .w64 fmtPtr,
       Val.int .w64 (pl.atomAddr decLutAtom.id),
       Val.int .w64 (BitVec.ofNat 64 curr),
       Val.int .w64 (BitVec.ofNat 64 d),
       Val.int .w64 (ab 0 + 5#64)] := by
  let world0 : WorldState SepProp :=
    { mem := decLutMem pl
      user := ptsToU16 valPtr vdq v ∗
        ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
        vt.recv dataPtr s false ∗ ptsToUninit (ab 0) curr ∗
        ptsTo (ab 0 + BitVec.ofNat 64 curr) .full suffix }
  refine Entails.trans (Q := Shallow.interpWorld (L := arm64V4Arch.logic) shallowStateOfSep world0 ∗ emp)
    (by
      dsimp only [Shallow.interpWorld, shallowStateOfSep, world0]
      change _ ⊢ ((ptsTo (pl.atomAddr decLutAtom.id) .discarded Pure.decDigitsLut ∗ emp) ∗ _) ∗ emp
      sep_perm) ?_
  wp_erased_steps
  refine wpOps_cons_load_world_off_erased (stSpec := shallowStateOfSep) (world := world0)
    (oid := 0) (off := 2 * d + 1) rfl hlut_nw (decLutMem_wellSized pl)
    (by
      change (pl.atomAddr decLutAtom.id +
        (((BitVec.ofNat 64 d).truncate 32 &&& 0xf#32) <<< 1).zeroExtend 64) + 1#64 =
        pl.atomAddr decLutAtom.id + BitVec.ofNat 64 (2 * d + 1)
      rw [bv32_andf_shl1_zext64 hd, BitVec.add_assoc, ← BitVec.ofNat_add])
    (by change 2 * d + 1 + 1 ≤ 200; omega) ?_
  rw [decLutMem_loadVal_w8_odd pl hd]
  wp_erased_steps
  have hsplit := split_uninit_buf (N := curr) (ab 0) (off := curr - 1) (by omega) (by omega)
  rw [show curr - (curr - 1) = 1 by omega] at hsplit
  refine Entails.trans (Q := ptsToUninit (ab 0 + BitVec.ofNat 64 (curr - 1)) 1 ∗
      (ptsToU16 valPtr vdq v ∗
       ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
       vt.recv dataPtr s false ∗ ptsToUninit (ab 0) (curr - 1) ∗
       ptsTo (ab 0 + BitVec.ofNat 64 curr) .full suffix))
    (by
      dsimp only [Shallow.interpWorld, shallowStateOfSep, world0]
      change ((ptsTo (pl.atomAddr decLutAtom.id) .discarded Pure.decDigitsLut ∗ emp) ∗ _) ∗ emp ⊢ _
      refine Entails.trans (Q := (ptsToUninit (ab 0) curr ∗
          (ptsToU16 valPtr vdq v ∗
           ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
           vt.recv dataPtr s false ∗ ptsTo (ab 0 + BitVec.ofNat 64 curr) .full suffix)) ∗
          ptsTo (pl.atomAddr decLutAtom.id) .discarded Pure.decDigitsLut) (by sep_perm) ?_
      refine Entails.trans (sepConj_elim_left _ _) ?_
      exact Entails.trans (sepConj_mono_left _ hsplit) (by sep_perm)) ?_
  have hcurr_sub : BitVec.ofNat 64 curr - 1#64 = BitVec.ofNat 64 (curr - 1) := by
    rw [show curr = (curr - 1) + 1 by omega, BitVec.ofNat_add]
    exact BitVec.add_sub_cancel _ _
  have hbase : (ab 0 + 5#64) - 5#64 = ab 0 := by bv_solve
  refine wpOps_store_uninit_arm64 (w := .w8) (a := ab 0 + BitVec.ofNat 64 (curr - 1)) ?_ ?_
  · change ((ab 0 + 5#64) - 5#64) + (BitVec.ofNat 64 curr - 1#64) = ab 0 + BitVec.ofNat 64 (curr - 1)
    rw [hbase, hcurr_sub]
  wp_erased_steps
  rw [hcurr_sub]
  have hnext : ab 0 + BitVec.ofNat 64 (curr - 1) + 1#64 = ab 0 + BitVec.ofNat 64 curr := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, show curr - 1 + 1 = curr by omega]
  refine Entails.trans (Q := (ptsTo (ab 0 + BitVec.ofNat 64 (curr - 1)) .full [Pure.digitAscii d] ∗
      ptsTo (ab 0 + BitVec.ofNat 64 (curr - 1) + 1#64) .full suffix) ∗
      (ptsToU16 valPtr vdq v ∗
       ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
       vt.recv dataPtr s false ∗ ptsToUninit (ab 0) (curr - 1)))
    (by rw [hnext]; sep_perm) ?_
  refine Entails.trans (sepConj_mono_left _ (ptsTo_cons_merge _ _ _ (by omega))) ?_
  rw [← hfmt_eq]
  exact Entails.trans (by sep_perm)
    (display_u16_block9 vt valPtr vdq v fmtPtr dataPtr fdq flags prec s envCtx ab
      hfmt_al hfmt_bnd hf21 hf23 hab_bnd hCallPad (curr - 1) (by rw [hfmt_eq]; simp; omega))

private theorem display_u16_block7 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ)
    (valPtr : BitVec 64) (vdq : Dfrac) (v : BitVec 16)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (prec : BitVec 16) (s : σ)
    (envCtx : Arm64EnvCtx) (ab : AllocaId → BitVec 64)
    (hlut_nw : (pl.atomAddr decLutAtom.id).toNat + 200 ≤ 2 ^ 64)
    (hfmt_al : fmtPtr.toNat % 8 = 0) (hfmt_bnd : fmtPtr.toNat + 24 ≤ 2 ^ 64)
    (hf21 : flags &&& 0x200000#32 = 0#32) (hf23 : flags &&& 0x800000#32 = 0#32)
    (hab_bnd : (ab 0).toNat + 5 ≤ 2 ^ 64)
    (hCallPad : ∀ digitsPtr, envCtx.calls 0 (ccId_gpr 6 1)
      (padIntegralV4Spec vt fmtPtr dataPtr fdq flags prec digitsPtr (formatDecimalNat v.toNat) s))
    (q : Nat) (hq_lt10 : q < 10) (curr : Nat) (hcurr_pos : 1 ≤ curr)
    (suffix : List (BitVec 8)) (hcurr_sum : curr + suffix.length = 5)
    (hfmt_eq0 : q = 0 → formatDecimalNat v.toNat = suffix)
    (hfmt_ne0 : q ≠ 0 → formatDecimalNat v.toNat = Pure.digitAscii q :: suffix) :
    (ptsTo (pl.atomAddr decLutAtom.id) .discarded Pure.decDigitsLut ∗
     ptsToU16 valPtr vdq v ∗
     ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
     vt.recv dataPtr s false ∗
     ptsToUninit (ab 0) curr ∗
     ptsTo (ab 0 + BitVec.ofNat 64 curr) .full suffix) ⊢
    wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } displayU16_l2 ab
      (dispU16RetPost vt valPtr vdq v fmtPtr dataPtr fdq flags prec s ab)
      (dispU16RetPost vt valPtr vdq v fmtPtr dataPtr fdq flags prec s ab)
      (fun out _ => onExit out) 7
      [Val.int .w64 fmtPtr,
       Val.int .w64 (pl.atomAddr decLutAtom.id),
       Val.int .w64 (BitVec.ofNat 64 curr),
       Val.int .w64 (BitVec.ofNat 64 q),
       Val.int .w64 (ab 0 + 5#64)] := by
  wp_erased_steps
  have hcond7 : ((BitVec.ofNat 64 q).truncate 32 == 0#32) = decide (q = 0) := by
    by_cases hq0 : q = 0
    · subst hq0; decide
    · rw [decide_eq_false hq0, beq_eq_false_iff_ne]; intro heq
      have ht := congrArg BitVec.toNat heq
      simp [BitVec.truncate_eq_setWidth, Nat.mod_eq_of_lt (by omega : q < 2 ^ 32)] at ht
      omega
  rw [hcond7]
  by_cases hq0 : q = 0
  · simp only [decide_eq_true hq0, ↓reduceIte]
    have hfmt_eq := hfmt_eq0 hq0
    rw [← hfmt_eq]
    refine Entails.trans (sepConj_elim_right _ _) ?_
    exact display_u16_block9 vt valPtr vdq v fmtPtr dataPtr fdq flags prec s envCtx ab
      hfmt_al hfmt_bnd hf21 hf23 hab_bnd hCallPad curr (by rw [hfmt_eq]; exact hcurr_sum)
  · simp only [decide_eq_false hq0, Bool.false_eq_true, ↓reduceIte]
    exact display_u16_block8 vt valPtr vdq v fmtPtr dataPtr fdq flags prec s envCtx ab
      hlut_nw hfmt_al hfmt_bnd hf21 hf23 hab_bnd hCallPad q hq_lt10 curr hcurr_pos suffix hcurr_sum (hfmt_ne0 hq0)

private theorem display_u16_block4 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ)
    (valPtr : BitVec 64) (vdq : Dfrac) (v : BitVec 16)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (prec : BitVec 16) (s : σ)
    (envCtx : Arm64EnvCtx) (ab : AllocaId → BitVec 64)
    (hlut_nw : (pl.atomAddr decLutAtom.id).toNat + 200 ≤ 2 ^ 64)
    (hfmt_al : fmtPtr.toNat % 8 = 0) (hfmt_bnd : fmtPtr.toNat + 24 ≤ 2 ^ 64)
    (hf21 : flags &&& 0x200000#32 = 0#32) (hf23 : flags &&& 0x800000#32 = 0#32)
    (hab_bnd : (ab 0).toNat + 5 ≤ 2 ^ 64)
    (hCallPad : ∀ digitsPtr, envCtx.calls 0 (ccId_gpr 6 1)
      (padIntegralV4Spec vt fmtPtr dataPtr fdq flags prec digitsPtr (formatDecimalNat v.toNat) s))
    (hv_ge10 : 10 ≤ v.toNat) (hv1000 : v.toNat < 1000) :
    (ptsTo (pl.atomAddr decLutAtom.id) .discarded Pure.decDigitsLut ∗
     ptsToU16 valPtr vdq v ∗
     ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
     vt.recv dataPtr s false ∗
     ptsToUninit (ab 0) 5) ⊢
    wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } displayU16_l2 ab
      (dispU16RetPost vt valPtr vdq v fmtPtr dataPtr fdq flags prec s ab)
      (dispU16RetPost vt valPtr vdq v fmtPtr dataPtr fdq flags prec s ab)
      (fun out _ => onExit out) 4
      [Val.int .w64 fmtPtr,
       Val.int .w64 (pl.atomAddr decLutAtom.id),
       Val.int .w64 (v.zeroExtend 64),
       Val.int .w64 (ab 0 + 5#64)] := by
  have hq_lt10 : v.toNat / 100 < 10 := by omega
  have hr_lt100 : v.toNat % 100 < 100 := Nat.mod_lt _ (by decide)
  have htr_v : (v.zeroExtend 64).truncate 32 = v.zeroExtend 32 := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.truncate_eq_setWidth, BitVec.zeroExtend,
      Nat.mod_eq_of_lt (by omega : v.toNat < 2 ^ 32)]
  have hv32_eq : v.zeroExtend 32 = BitVec.ofNat 32 v.toNat := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.zeroExtend, Nat.mod_eq_of_lt (by omega : v.toNat < 2 ^ 32)]
  let world0 : WorldState SepProp :=
    { mem := decLutMem pl
      user := ptsToU16 valPtr vdq v ∗
        ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
        vt.recv dataPtr s false ∗ ptsToUninit (ab 0) 5 }
  refine Entails.trans (Q := Shallow.interpWorld (L := arm64V4Arch.logic) shallowStateOfSep world0 ∗ emp)
    (by
      dsimp only [Shallow.interpWorld, shallowStateOfSep, world0]
      change _ ⊢ ((ptsTo (pl.atomAddr decLutAtom.id) .discarded Pure.decDigitsLut ∗ emp) ∗ _) ∗ emp
      sep_perm) ?_
  wp_erased_steps
  rw [htr_v, hv32_eq, u16_div100_magic_nomask hv1000,
      zext64_ofNat32 (n := v.toNat / 100) (by omega),
      u16_rem100_magic (by omega : v.toNat < 10000),
      zext64_and16_shl1 hr_lt100]
  refine wpOps_cons_load_world_off_erased (stSpec := shallowStateOfSep) (world := world0)
    (oid := 0) (off := 2 * (v.toNat % 100)) rfl hlut_nw (decLutMem_wellSized pl)
    (by simp) (by change 2 * (v.toNat % 100) + 2 ≤ 200; omega) ?_
  rw [decLutMem_loadVal_w16 pl hr_lt100]
  wp_erased_steps
  have hsplit := split_uninit_buf (N := 5) (ab 0) (off := 3) (by decide) (by decide)
  rw [show (5 - 3 : Nat) = 2 by decide] at hsplit
  refine Entails.trans (Q := ptsToUninit (ab 0 + 3#64) 2 ∗
      (ptsTo (pl.atomAddr decLutAtom.id) .discarded Pure.decDigitsLut ∗
       ptsToU16 valPtr vdq v ∗
       ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
       vt.recv dataPtr s false ∗ ptsToUninit (ab 0) 3))
    (by
      dsimp only [Shallow.interpWorld, shallowStateOfSep, world0]
      change ((ptsTo (pl.atomAddr decLutAtom.id) .discarded Pure.decDigitsLut ∗ emp) ∗ _) ∗ emp ⊢ _
      refine Entails.trans (Q := ptsToUninit (ab 0) 5 ∗
        (ptsTo (pl.atomAddr decLutAtom.id) .discarded Pure.decDigitsLut ∗
         ptsToU16 valPtr vdq v ∗
         ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
         vt.recv dataPtr s false)) (by sep_perm) ?_
      exact Entails.trans (sepConj_mono_left _ hsplit) (by sep_perm)) ?_
  refine wpOps_store_uninit_arm64 (w := .w16) (a := ab 0 + 3#64) ?_ ?_
  · change (ab 0 + 5#64) + 0xfffffffffffffffe#64 = ab 0 + 3#64; bv_solve
  wp_erased_steps
  change (ptsTo (ab 0 + 3#64) .full (Val.encodeLE .w16 (Val.decodeLE .w16 (Pure.twoDigitsAscii (v.toNat % 100)))) ∗ _) ⊢ _
  rw [encodeLE_decodeLE_w16_twoDigits]
  have hcond4 : (BitVec.ofNat 32 v.toNat != 0#32) = true := by
    rw [bne_iff_ne]; intro heq
    have ht := congrArg BitVec.toNat heq
    simp [Nat.mod_eq_of_lt (by omega : v.toNat < 2 ^ 32)] at ht
    omega
  simp only [htr_v, hv32_eq, hcond4, ↓reduceIte]
  exact Entails.trans (by sep_perm)
    (display_u16_block7 vt valPtr vdq v fmtPtr dataPtr fdq flags prec s envCtx ab
      hlut_nw hfmt_al hfmt_bnd hf21 hf23 hab_bnd hCallPad (v.toNat / 100) hq_lt10 3 (by omega)
      (Pure.twoDigitsAscii (v.toNat % 100)) (by rw [Pure.twoDigitsAscii_length])
      (fun hq0 => by
        have hv100 : v.toNat < 100 := by omega
        rw [Nat.mod_eq_of_lt hv100]; exact Pure.formatDecimalNat_10_to_99 hv_ge10 hv100)
      (fun hqne => Pure.formatDecimalNat_100_to_999 (by omega) hv1000))

private theorem display_u16_block1 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ)
    (valPtr : BitVec 64) (vdq : Dfrac) (v : BitVec 16)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (prec : BitVec 16) (s : σ)
    (envCtx : Arm64EnvCtx) (ab : AllocaId → BitVec 64)
    (hlut_nw : (pl.atomAddr decLutAtom.id).toNat + 200 ≤ 2 ^ 64)
    (hfmt_al : fmtPtr.toNat % 8 = 0) (hfmt_bnd : fmtPtr.toNat + 24 ≤ 2 ^ 64)
    (hf21 : flags &&& 0x200000#32 = 0#32) (hf23 : flags &&& 0x800000#32 = 0#32)
    (hab_bnd : (ab 0).toNat + 5 ≤ 2 ^ 64)
    (hCallPad : ∀ digitsPtr, envCtx.calls 0 (ccId_gpr 6 1)
      (padIntegralV4Spec vt fmtPtr dataPtr fdq flags prec digitsPtr (formatDecimalNat v.toNat) s))
    (hv_ge1000 : 1000 ≤ v.toNat) :
    (ptsTo (pl.atomAddr decLutAtom.id) .discarded Pure.decDigitsLut ∗
     ptsToU16 valPtr vdq v ∗
     ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
     vt.recv dataPtr s false ∗
     ptsToUninit (ab 0) 5) ⊢
    wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } displayU16_l2 ab
      (dispU16RetPost vt valPtr vdq v fmtPtr dataPtr fdq flags prec s ab)
      (dispU16RetPost vt valPtr vdq v fmtPtr dataPtr fdq flags prec s ab)
      (fun out _ => onExit out) 1
      [Val.int .w64 fmtPtr,
       Val.int .w64 (pl.atomAddr decLutAtom.id),
       Val.int .w64 (v.zeroExtend 64),
       Val.int .w64 (ab 0 + 5#64)] := by
  have hv_lt65536 : v.toNat < 65536 := v.isLt
  have htr_v : (v.zeroExtend 64).truncate 32 = v.zeroExtend 32 := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.truncate_eq_setWidth, BitVec.zeroExtend,
      Nat.mod_eq_of_lt (by omega : v.toNat < 2 ^ 32)]
  let r := v.toNat % 10000
  have hr10000 : r < 10000 := Nat.mod_lt _ (by decide)
  have hd1_lt : r / 100 < 100 := by omega
  have hd2_lt : r % 100 < 100 := Nat.mod_lt _ (by decide)
  have hq10 : v.toNat / 10000 < 10 := by omega
  have hsplit1 := split_uninit_buf (N := 5) (ab 0) (off := 1) (by decide) (by decide)
  rw [show (5 - 1 : Nat) = 4 by decide] at hsplit1
  have hsplit2 := split_uninit_buf (N := 4) (ab 0 + 1#64) (off := 2) (by decide) (by decide)
  rw [show (4 - 2 : Nat) = 2 by decide] at hsplit2
  have hab3 : ab 0 + 1#64 + 2#64 = ab 0 + 3#64 := by bv_solve
  rw [hab3] at hsplit2
  let world0 : WorldState SepProp :=
    { mem := decLutMem pl
      user := ptsToU16 valPtr vdq v ∗
        ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
        vt.recv dataPtr s false ∗ ptsToUninit (ab 0) 1 ∗
        ptsToUninit (ab 0 + 1#64) 2 ∗ ptsToUninit (ab 0 + 3#64) 2 }
  refine Entails.trans (Q := Shallow.interpWorld (L := arm64V4Arch.logic) shallowStateOfSep world0 ∗ emp)
    (by
      dsimp only [Shallow.interpWorld, shallowStateOfSep, world0]
      change _ ⊢ ((ptsTo (pl.atomAddr decLutAtom.id) .discarded Pure.decDigitsLut ∗ emp) ∗ _) ∗ emp
      refine Entails.trans (Q := ptsToUninit (ab 0) 5 ∗
        (ptsTo (pl.atomAddr decLutAtom.id) .discarded Pure.decDigitsLut ∗
         ptsToU16 valPtr vdq v ∗
         ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
         vt.recv dataPtr s false)) (by sep_perm) ?_
      exact Entails.trans (sepConj_mono_left _ (Entails.trans hsplit1 (sepConj_mono_right _ hsplit2)))
        (by sep_perm)) ?_
  wp_erased_steps
  rw [htr_v, u16_div10000_magic v, zext64_ofNat32 (n := v.toNat / 10000) (by omega),
      u16_rem10000_magic v, u16_div100_magic hr10000, u16_rem100_magic hr10000,
      zext64_shl1 hd1_lt]
  refine wpOps_cons_load_world_off_erased (stSpec := shallowStateOfSep) (world := world0)
    (oid := 0) (off := 2 * (r / 100)) rfl hlut_nw (decLutMem_wellSized pl)
    (by simp) (by change 2 * (r / 100) + 2 ≤ 200; omega) ?_
  rw [decLutMem_loadVal_w16 pl hd1_lt]
  wp_erased_steps
  refine Entails.trans (Q := ptsToUninit (ab 0 + 1#64) 2 ∗
      (ptsTo (pl.atomAddr decLutAtom.id) .discarded Pure.decDigitsLut ∗
       ptsToU16 valPtr vdq v ∗
       ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
       vt.recv dataPtr s false ∗ ptsToUninit (ab 0) 1 ∗ ptsToUninit (ab 0 + 3#64) 2))
    (by
      dsimp only [Shallow.interpWorld, shallowStateOfSep, world0]
      change ((ptsTo (pl.atomAddr decLutAtom.id) .discarded Pure.decDigitsLut ∗ emp) ∗ _) ∗ emp ⊢ _
      sep_perm) ?_
  refine wpOps_store_uninit_arm64 (w := .w16) (a := ab 0 + 1#64) ?_ ?_
  · change (ab 0 + 5#64) + 0xfffffffffffffffc#64 = ab 0 + 1#64; bv_solve
  wp_erased_steps
  change (ptsTo (ab 0 + 1#64) .full (Val.encodeLE .w16 (Val.decodeLE .w16 (Pure.twoDigitsAscii (r / 100)))) ∗ _) ⊢ _
  rw [encodeLE_decodeLE_w16_twoDigits, zext64_and16_shl1 hd2_lt]
  let world1 : WorldState SepProp :=
    { mem := decLutMem pl
      user := ptsTo (ab 0 + 1#64) .full (Pure.twoDigitsAscii (r / 100)) ∗
        ptsToU16 valPtr vdq v ∗
        ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
        vt.recv dataPtr s false ∗ ptsToUninit (ab 0) 1 ∗ ptsToUninit (ab 0 + 3#64) 2 }
  refine Entails.trans (Q := Shallow.interpWorld (L := arm64V4Arch.logic) shallowStateOfSep world1 ∗ emp)
    (by
      dsimp only [Shallow.interpWorld, shallowStateOfSep, world1]
      change _ ⊢ ((ptsTo (pl.atomAddr decLutAtom.id) .discarded Pure.decDigitsLut ∗ emp) ∗ _) ∗ emp
      sep_perm) ?_
  refine wpOps_cons_load_world_off_erased (stSpec := shallowStateOfSep) (world := world1)
    (oid := 0) (off := 2 * (r % 100)) rfl hlut_nw (decLutMem_wellSized pl)
    (by simp) (by change 2 * (r % 100) + 2 ≤ 200; omega) ?_
  rw [decLutMem_loadVal_w16 pl hd2_lt]
  wp_erased_steps
  refine Entails.trans (Q := ptsToUninit (ab 0 + 3#64) 2 ∗
      (ptsTo (pl.atomAddr decLutAtom.id) .discarded Pure.decDigitsLut ∗
       ptsTo (ab 0 + 1#64) .full (Pure.twoDigitsAscii (r / 100)) ∗
       ptsToU16 valPtr vdq v ∗
       ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
       vt.recv dataPtr s false ∗ ptsToUninit (ab 0) 1))
    (by
      dsimp only [Shallow.interpWorld, shallowStateOfSep, world1]
      change ((ptsTo (pl.atomAddr decLutAtom.id) .discarded Pure.decDigitsLut ∗ emp) ∗ _) ∗ emp ⊢ _
      sep_perm) ?_
  refine wpOps_store_uninit_arm64 (w := .w16) (a := ab 0 + 3#64) ?_ ?_
  · change (ab 0 + 5#64) + 0xfffffffffffffffe#64 = ab 0 + 3#64; bv_solve
  wp_erased_steps
  change (ptsTo (ab 0 + 3#64) .full (Val.encodeLE .w16 (Val.decodeLE .w16 (Pure.twoDigitsAscii (r % 100)))) ∗ _) ⊢ _
  rw [encodeLE_decodeLE_w16_twoDigits]
  have hcond1 : (v.zeroExtend 32 != 0#32) = true := by
    rw [bne_iff_ne]; intro heq
    have ht := congrArg BitVec.toNat heq
    simp [BitVec.zeroExtend, Nat.mod_eq_of_lt (by omega : v.toNat < 2 ^ 32)] at ht
    omega
  simp only [htr_v, hcond1, ↓reduceIte]
  -- Merge 2+2 bytes at [ab 0 + 1..5)
  refine Entails.trans (Q := (ptsTo (ab 0 + 1#64) .full (Pure.twoDigitsAscii (r / 100)) ∗
      ptsTo (ab 0 + 1#64 + 2#64) .full (Pure.twoDigitsAscii (r % 100))) ∗
      (ptsTo (pl.atomAddr decLutAtom.id) .discarded Pure.decDigitsLut ∗
       ptsToU16 valPtr vdq v ∗
       ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
       vt.recv dataPtr s false ∗ ptsToUninit (ab 0) 1)) (by rw [hab3]; sep_perm) ?_
  refine Entails.trans (sepConj_mono_left _ (ptsTo_pair2_merge (ab 0 + 1#64) _ _
    (Pure.twoDigitsAscii_length _) (by simp))) ?_
  exact Entails.trans (by sep_perm)
    (display_u16_block7 vt valPtr vdq v fmtPtr dataPtr fdq flags prec s envCtx ab
      hlut_nw hfmt_al hfmt_bnd hf21 hf23 hab_bnd hCallPad (v.toNat / 10000) hq10 1 (by omega)
      (Pure.twoDigitsAscii (r / 100) ++ Pure.twoDigitsAscii (r % 100)) (by simp)
      (fun hq0 => by
        have hv10k : v.toNat < 10000 := by omega
        rw [show r = v.toNat from Nat.mod_eq_of_lt hv10k]
        exact formatDecimalNat_1000_to_9999 hv_ge1000 hv10k)
      (fun hqne => formatDecimalNat_10000_to_65535 (by omega) hv_lt65536))

/-- Atom-level verification of `<u16 as core::fmt::Display>::fmt`. -/
public theorem display_u16_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ)
    (valPtr : BitVec 64) (vdq : Dfrac) (v : BitVec 16)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (prec : BitVec 16) (s : σ)
    (hcode_disp : ctx ⊢
      CodeAtomLoaded rNvXs3_NtNtNtCs2kXltWtc1W_4core3fmt3num3imptNtB9_7Display3fmtAtom pl)
    (hlut : ctx ⊢ RODataAtomLoaded lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom pl)
    (hsym_pad : pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integral" =
      pl.atomAddr rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id)
    (hcode_pad : ctx ⊢
      CodeAtomLoaded rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom pl)
    (hcode_wp : ctx ⊢
      CodeAtomLoaded rNvNvMsa_NtCs2kXltWtc1W_4core3fmtNtB7_9Formatter12pad_integral12write_prefixAtom pl)
    (hven_pad : pl.veneerAt
      rNvXs3_NtNtNtCs2kXltWtc1W_4core3fmt3num3imptNtB9_7Display3fmtAtom.id 0xf0 = none)
    (hven_wp : pl.veneerAt
      rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id 0x88 = none) :
    AbiCallOk onExit
      (pl.atomAddr rNvXs3_NtNtNtCs2kXltWtc1W_4core3fmt3num3imptNtB9_7Display3fmtAtom.id)
      ctx
      (displayU16Spec vt valPtr vdq v fmtPtr dataPtr fdq flags prec s) := by
  let lutAddr := pl.atomAddr decLutAtom.id
  let padStack := Nat.max 160 vt.stackNeed
  have hven : ctx ⊢ AtomVeneersLoaded
      rNvXs3_NtNtNtCs2kXltWtc1W_4core3fmt3num3imptNtB9_7Display3fmtAtom pl := by
    have hall : rNvXs3_NtNtNtCs2kXltWtc1W_4core3fmt3num3imptNtB9_7Display3fmtAtom.relocs.all (fun r =>
        !(r.kind == .call26 || r.kind == .jump26) || decide (r.offset = 0xf0)) = true := by
      decide +kernel
    refine Entails.trans (affine_elim ctx) (atomVeneersLoaded_of_relocs fun r hr hkind => ?_)
    have h1 := List.all_eq_true.mp hall r hr
    have hk : (r.kind == .call26 || r.kind == .jump26) = true := by
      rcases hkind with h | h <;> simp [h]
    have hoff : r.offset = 0xf0 := by simpa [hk] using h1
    rw [hoff]; exact hven_pad
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun _ => lutAddr
      calls := fun sym cc spec =>
        sym = 0 ∧ cc = ccId_gpr 6 1 ∧
        ∃ digitsPtr : BitVec 64,
          spec = padIntegralV4Spec vt fmtPtr dataPtr fdq flags prec digitsPtr (formatDecimalNat v.toNat) s
      callsInd := fun _ _ _ => False }
  have hLower := displayU16_lower_l2 (onExit := onExit) pl ctx envCtx padStack hcode_disp hven rfl
    (fun sig spec hSig ⟨_, _, digitsPtr, hsp⟩ => by
      subst hsp
      refine ⟨rfl, ?_⟩
      have hPadOk := pad_integral_sym_ok onExit pl ctx vt fmtPtr dataPtr fdq flags prec
        digitsPtr .full (formatDecimalNat v.toNat) s hsym_pad hcode_pad hcode_wp hven_wp
      simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase, BitVec.add_zero] using
        fnSpecAt_of_abiCallOk_v4 (cc := cc6_1) (stackNeed := padStack) hSig (Nat.le_refl _)
          (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hPadOk)
  let v4Spec : V4CallSpec SepProp :=
    { cc := ccId_gpr 2 1
      pre := fun args =>
        match args with
        | [Val.int .w64 a0, Val.int .w64 a1] =>
            ctx ∗
            ⌜a0 = valPtr ∧ a1 = fmtPtr ∧ fmtPtr.toNat % 8 = 0 ∧ fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧
              flags &&& 0x200000#32 = 0#32 ∧ flags &&& 0x800000#32 = 0#32⌝ ∗
            ptsToU16 valPtr vdq v ∗
            ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
            vt.recv dataPtr s false
        | _ => ⌜False⌝
      post := fun _ rets =>
        match rets with
        | [Val.int .w64 ret] =>
            ptsToU16 valPtr vdq v ∗
            ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
            ∃ₛ failed : Bool, ∃ₛ s' : σ,
              ⌜vt.onWrite s (formatDecimalNat v.toNat) s' failed ∧
                ret.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
              vt.recv dataPtr s' failed
        | _ => ⌜False⌝ }
  refine abiCallOk_intro_ctx ?_
  refine abiCallOk_of_v4_noTpidr (envCtx := envCtx) (cc := cc2_1)
    (stackNeed := 32 + padStack) (fn := displayU16_l2) (v4Spec := v4Spec)
    (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hLower ?_
  intro args ab
  dsimp only [v4Spec]
  have hAll : allocaRes displayU16_l2.allocas ab =
      (⌜(ab 0).toNat + 5 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 5) := by
    dsimp only [allocaRes, allocaResAux, displayU16_l2]; rw [sepConj_emp]
  rw [hAll]
  split
  · rename_i a0 a1
    refine Entails.trans (Q := ⌜a0 = valPtr ∧ a1 = fmtPtr ∧ fmtPtr.toNat % 8 = 0 ∧
        fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧ flags &&& 0x200000#32 = 0#32 ∧ flags &&& 0x800000#32 = 0#32⌝ ∗
      (⌜(ab 0).toNat + 5 ≤ 2 ^ 64⌝ ∗
      (ctx ∗ ptsToU16 valPtr vdq v ∗
       ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
       vt.recv dataPtr s false ∗ ptsToUninit (ab 0) 5))) (by sep_perm) ?_
    refine pure_sepConj_elim_left fun ⟨ha0, ha1, hfmt_al, hfmt_bnd, hf21, hf23⟩ => ?_
    refine pure_sepConj_elim_left fun hab_bnd => ?_
    rw [ha0, ha1]
    refine Entails.trans (Q := ⌜lutAddr.toNat + 200 ≤ 2 ^ 64⌝ ∗
        (ptsTo valPtr vdq (leBytes16 v) ∗
         (ptsTo lutAddr .discarded Pure.decDigitsLut ∗
          ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
          vt.recv dataPtr s false ∗ ptsToUninit (ab 0) 5)))
      (by
        refine Entails.trans (sepConj_mono_left _ (Entails.trans hlut lut_extract_shallow)) ?_
        dsimp only [ptsToU16]; sep_perm) ?_
    refine pure_sepConj_elim_left fun hlut_nw => ?_
    -- Block 0: load v (u16), check v < 1000
    wp_erased_steps
    rw [← hAll, show arm64V4Arch.symAddr envCtx 1 = lutAddr from rfl]
    have hv_lt65536 : v.toNat < 65536 := v.isLt
    have htr_v : (v.zeroExtend 64).truncate 32 = v.zeroExtend 32 := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.truncate_eq_setWidth, BitVec.zeroExtend,
        Nat.mod_eq_of_lt (by omega : v.toNat < 2 ^ 32)]
    have hcond0 : (v.zeroExtend 32).ult 1000#32 = decide (v.toNat < 1000) := by
      simp only [BitVec.ult, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : v.toNat < 2 ^ 32)]
    rw [hcond0]
    by_cases hv1000 : v.toNat < 1000
    · -- v < 1000 -> Block 3: check v < 10
      simp only [decide_eq_true hv1000, ↓reduceIte]
      wp_erased_steps
      have hcond3 : ((v.zeroExtend 64).truncate 32).ult 10#32 = decide (v.toNat < 10) := by
        rw [htr_v]
        simp only [BitVec.ult, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : v.toNat < 2 ^ 32)]
      rw [hcond3]
      by_cases hv10 : v.toNat < 10
      · -- v < 10 -> Block 6
        simp only [decide_eq_true hv10, ↓reduceIte]
        wp_erased_steps
        have htr : ((v.zeroExtend 64).truncate 32).zeroExtend 64 = BitVec.ofNat 64 v.toNat := by
          apply BitVec.eq_of_toNat_eq
          simp [BitVec.truncate_eq_setWidth, BitVec.zeroExtend,
            Nat.mod_eq_of_lt (by omega : v.toNat < 2 ^ 64)]
        have hcond6 : ((v.zeroExtend 64).truncate 32 == 0#32) = decide (v.toNat = 0) := by
          by_cases h0 : v.toNat = 0
          · have hv0 : v = 0#16 := BitVec.eq_of_toNat_eq h0
            subst hv0; decide
          · rw [decide_eq_false h0, beq_eq_false_iff_ne]; intro heq
            have ht := congrArg BitVec.toNat heq
            simp [BitVec.truncate_eq_setWidth, BitVec.zeroExtend,
              Nat.mod_eq_of_lt (by omega : v.toNat < 2 ^ 32)] at ht
            omega
        rw [hcond6, htr]
        have hfmt_lt10 : formatDecimalNat v.toNat = Pure.digitAscii v.toNat :: [] :=
          Pure.formatDecimalNat_lt_10 hv10
        by_cases hv0 : v.toNat = 0
        · simp only [decide_eq_true hv0, ↓reduceIte]
          refine Entails.trans (Q := (ptsTo lutAddr .discarded Pure.decDigitsLut ∗
              ptsToU16 valPtr vdq v ∗
              ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
              vt.recv dataPtr s false ∗ ptsToUninit (ab 0) 5 ∗
              ptsTo (ab 0 + BitVec.ofNat 64 5) .full [])) (by rw [ptsTo_nil]; dsimp only [ptsToU16]; sep_perm) ?_
          exact display_u16_block8 vt valPtr vdq v fmtPtr dataPtr fdq flags prec s envCtx ab
            hlut_nw hfmt_al hfmt_bnd hf21 hf23 hab_bnd (fun dp => ⟨rfl, rfl, dp, rfl⟩)
            v.toNat hv10 5 (by omega) [] rfl hfmt_lt10
        · simp only [decide_eq_false hv0, Bool.false_eq_true, ↓reduceIte]
          wp_erased_steps
          have hcond7 : ((BitVec.ofNat 64 v.toNat).truncate 32 == 0#32) = false := by
            rw [beq_eq_false_iff_ne]; intro heq
            have ht := congrArg BitVec.toNat heq
            simp [BitVec.truncate_eq_setWidth, Nat.mod_eq_of_lt (by omega : v.toNat < 2 ^ 32)] at ht
            omega
          simp only [hcond7, Bool.false_eq_true, ↓reduceIte]
          refine Entails.trans (Q := (ptsTo lutAddr .discarded Pure.decDigitsLut ∗
              ptsToU16 valPtr vdq v ∗
              ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
              vt.recv dataPtr s false ∗ ptsToUninit (ab 0) 5 ∗
              ptsTo (ab 0 + BitVec.ofNat 64 5) .full [])) (by rw [ptsTo_nil]; dsimp only [ptsToU16]; sep_perm) ?_
          exact display_u16_block8 vt valPtr vdq v fmtPtr dataPtr fdq flags prec s envCtx ab
            hlut_nw hfmt_al hfmt_bnd hf21 hf23 hab_bnd (fun dp => ⟨rfl, rfl, dp, rfl⟩)
            v.toNat hv10 5 (by omega) [] rfl hfmt_lt10
      · -- 10 ≤ v < 1000 -> Block 4
        simp only [decide_eq_false hv10, Bool.false_eq_true, ↓reduceIte]
        refine Entails.trans (by dsimp only [ptsToU16]; sep_perm)
          (display_u16_block4 vt valPtr vdq v fmtPtr dataPtr fdq flags prec s envCtx ab
            hlut_nw hfmt_al hfmt_bnd hf21 hf23 hab_bnd (fun dp => ⟨rfl, rfl, dp, rfl⟩) (by omega) hv1000)
    · -- 1000 ≤ v < 65536 -> Block 1
      simp only [decide_eq_false hv1000, Bool.false_eq_true, ↓reduceIte]
      refine Entails.trans (by dsimp only [ptsToU16]; sep_perm)
        (display_u16_block1 vt valPtr vdq v fmtPtr dataPtr fdq flags prec s envCtx ab
          hlut_nw hfmt_al hfmt_bnd hf21 hf23 hab_bnd (fun dp => ⟨rfl, rfl, dp, rfl⟩) (by omega))
  · exact pure_sepConj_elim_left False.elim

#derive_fn_specs sym "_RNvXs3_NtNtNtCs2kXltWtc1W_4core3fmt3num3imptNtB9_7Display3fmt"
  from display_u16_atom_ok as display_u16_sym_ok

end VerifiedLibraries.RustStd
