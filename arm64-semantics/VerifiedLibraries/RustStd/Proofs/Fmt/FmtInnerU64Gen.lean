/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.RustStd.Generated.RustStdAtoms
public import VerifiedLibraries.RustStd.Proofs.Pure.Decimal

import ProofLib.Arm64.V4.Upper
import ProofLib.Arm64.V4.Arm64ErasedSteps
import ProofLib.Core.V4.Tactics
import ProofLib.Sep.Tactics
import VerifiedLibraries.RustStd.Proofs.Fmt.FmtInnerU64V4

/-!
# Generalized `core::fmt::num::imp::_fmt_inner` (`VerifiedLibraries.RustStd.Proofs.Fmt.FmtInnerU64Gen`)

Verifies `<u64 as core::fmt::num::imp::DisplayInt>::_fmt_inner` via ProofLib V4
(`FmtInnerU64V4.fmtInnerU64_lower_l2`) for an arbitrary buffer length `bufLen`
satisfying `(formatDecimalNat v.toNat).length ≤ bufLen` (covering `bufLen = 19` for
signed 64-bit magnitudes, `bufLen = 20` for unsigned 64-bit integers, and larger
buffers alike): formats `v` into the suffix of `[bufPtr, bufPtr + bufLen)`, returning
`bufLen - digits.length` in `x0`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open ProofLib.V4 ProofLib.V4.Tactics ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open VerifiedLibraries.RustStd.Pure

public section

/-- Generalized AAPCS64 contract for `core::fmt::num::imp::_fmt_inner` on a caller-sized
    scratch buffer of `bufLen` bytes (`(formatDecimalNat v.toNat).length ≤ bufLen`). -/
@[expose] def fmtInnerU64SpecGen (v bufPtr : BitVec 64) (bufLen : Nat) : AbiSpec where
  stackNeed := 16
  pre := fun rb =>
    ⌜rb.x0 = v ∧
      rb.x1 = bufPtr ∧
      rb.x2 = BitVec.ofNat 64 bufLen ∧
      (formatDecimalNat v.toNat).length ≤ bufLen ∧
      bufLen < 2 ^ 64 ∧
      bufPtr.toNat + bufLen ≤ 2 ^ 64⌝ ∗
    ptsToUninit bufPtr bufLen
  post := fun _ rb' =>
    let digits := formatDecimalNat v.toNat
    let off := bufLen - digits.length
    ⌜rb'.x0 = BitVec.ofNat 64 off⌝ ∗
    ptsToUninit bufPtr off ∗
    ptsTo (bufPtr + BitVec.ofNat 64 off) .full digits

#derive_abi_frames fmtInnerU64SpecGen

/-- Any unsigned integer `< 10 ^ 19` (including every signed 64-bit magnitude `≤ 2 ^ 63`)
    formats to at most 19 decimal digits. -/
theorem formatDecimalNat_length_le_19 {n : Nat} (hn : n < 10 ^ 19) :
    (formatDecimalNat n).length ≤ 19 :=
  formatDecimalNat_length_le_pow 19 n (by decide) hn

/-- Any signed 64-bit magnitude `n ≤ 2 ^ 63` formats to at most 19 decimal digits. -/
theorem formatDecimalNat_i64_mag_length_le_19 {n : Nat} (hn : n ≤ 2 ^ 63) :
    (formatDecimalNat n).length ≤ 19 :=
  formatDecimalNat_length_le_19 (by omega)

end

private theorem abiCallOk_inject_ctx {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx P : SepProp} [SepPersistent ctx] {spec : AbiSpec}
    (hP : ctx ⊢ P)
    (hok : AbiCallOk onExit entry ctx { spec with pre := fun rb => P ∗ spec.pre rb }) :
    AbiCallOk onExit entry ctx spec := by
  intro rb cap hsp hcap
  have h := hok rb cap hsp hcap
  refine Reaches.dupl_pers ?_
  refine Reaches.conseq ?_ (fun _ => Entails.refl _) h
  dsimp only
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ hP)) ?_
  sep_perm

private theorem wp_nil_e {envCtx : Arm64EnvCtx} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {env : List Val} {k : List Val → SepProp} {P : SepProp}
    (h : P ⊢ k env) :
    P ⊢ wpOps arm64V4Arch .erased envCtx { tlsBase := 0#64 } ab onExit [] env k :=
  ProofLib.Arm64.V4.ErasedSteps.wpOps_nil_erased envCtx { tlsBase := 0#64 } ab onExit env k P h

private theorem wp_load_e {envCtx : Arm64EnvCtx} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {w : MemW} {addrVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {P : SepProp} {addr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    (hAddr : (envGet env addrVar).as64 = addr)
    (hLen : bs.length = w.bytes)
    (hRest : (P ∗ ptsTo addr dq bs) ⊢
      wpOps arm64V4Arch .erased envCtx { tlsBase := 0#64 } ab onExit rest (Val.decodeLE w bs :: env) k) :
    (ptsTo addr dq bs ∗ P) ⊢
      wpOps arm64V4Arch .erased envCtx { tlsBase := 0#64 } ab onExit (Op.load w addrVar :: rest) env k :=
  ProofLib.Arm64.V4.ErasedSteps.wpOps_cons_load_erased envCtx { tlsBase := 0#64 } ab onExit w addrVar rest env k
    P addr dq bs hAddr hLen hRest

private theorem wp_store_u_e {envCtx : Arm64EnvCtx} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {w : MemW} {addrVar valVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {P : SepProp} {addr : BitVec 64} {n : Nat} {bs : List (BitVec 8)}
    (hLen : n = w.bytes)
    (hAddr : (envGet env addrVar).as64 = addr)
    (hVal : envGet env valVar = Val.decodeLE w bs)
    (hBsLen : bs.length = w.bytes)
    (hRest : (P ∗ ptsTo addr .full bs) ⊢
      wpOps arm64V4Arch .erased envCtx { tlsBase := 0#64 } ab onExit rest env k) :
    (ptsToUninit addr n ∗ P) ⊢
      wpOps arm64V4Arch .erased envCtx { tlsBase := 0#64 } ab onExit (Op.store w addrVar valVar :: rest) env k := by
  subst hLen
  refine ProofLib.Arm64.V4.ErasedSteps.wpOps_cons_store_uninit_erased envCtx { tlsBase := 0#64 } ab onExit w addrVar valVar rest env k
    P addr hAddr ?_
  rw [hVal, Val.encodeLE_decodeLE w hBsLen]
  exact hRest

private theorem wp_umulh_e {envCtx : Arm64EnvCtx} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {v1 v2 : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {P : SepProp} {vn vm : BitVec 64}
    (hIns : envGetList env [v1, v2] = [.int .w64 vn, .int .w64 vm])
    (hRest : P ⊢
      wpOps arm64V4Arch .erased envCtx { tlsBase := 0#64 } ab onExit rest
        (.int .w64 (((vn.zeroExtend 128 * vm.zeroExtend 128) >>> 64).truncate 64) :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx { tlsBase := 0#64 } ab onExit (Op.isaRaw 10 [v1, v2] :: rest) env k :=
  ProofLib.Arm64.V4.ErasedSteps.wpOps_cons_umulh_erased envCtx { tlsBase := 0#64 } ab onExit v1 v2 rest env k P vn vm hIns hRest

private theorem pure_sep_intro {P Q : SepProp} {φ : Prop} (hφ : φ) (hPQ : P ⊢ Q) :
    P ⊢ ⌜φ⌝ ∗ Q :=
  Entails.trans (Entails.of_eq (emp_sepConj _).symm) (sepConj_mono (pure_intro hφ) hPQ)

private theorem pers_dup_extract {P Q : SepProp} [SepPersistent P] (hPQ : P ⊢ Q) :
    P ⊢ P ∗ Q :=
  Entails.trans (Entails.of_eq (pers_dup P)) (sepConj_mono_right _ hPQ)

private theorem decLut_bytes_eq :
    lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom.bytes = decDigitsLut := by
  decide +kernel

private theorem decLut_relocs_nil :
    lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom.relocs = [] := by
  decide

private theorem decLut_size :
    lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom.size = 200 := by
  decide

private theorem decLut_byte_ptsTo (pl : LinkPlacement) (idx : Nat) (hidx : idx < 200) :
    RODataAtomLoaded lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom pl ⊢
      ptsTo (pl.atomAddr lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203AtomId + BitVec.ofNat 64 idx)
        .discarded [decDigitsLut.getD idx 0#8] := by
  have h1 := RODataAtomLoaded.to_ptsTo_slice
    (atom := lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom) (pl := pl)
    (off := idx) (len := 1) decLut_relocs_nil
    (by rw [decLut_bytes_eq, decDigitsLut_length, decLut_size])
    (by rw [decLut_size]; omega)
  have hslice : ((lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom.bytes.drop idx).take 1) =
      [decDigitsLut.getD idx 0#8] := by
    rw [decLut_bytes_eq]
    have hlen : idx < decDigitsLut.length := by rw [decDigitsLut_length]; exact hidx
    rw [List.getD, List.getElem?_eq_getElem hlen, Option.getD_some, List.drop_eq_getElem_cons hlen]
    rfl
  rw [hslice] at h1
  exact h1

private theorem decLut_pair_ptsTo (pl : LinkPlacement) (k : Nat) (hk : k < 100) :
    RODataAtomLoaded lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom pl ⊢
      ptsTo (pl.atomAddr lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203AtomId + BitVec.ofNat 64 (2 * k))
        .discarded (twoDigitsAscii k) := by
  have h1 := RODataAtomLoaded.to_ptsTo_slice
    (atom := lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom) (pl := pl)
    (off := 2 * k) (len := 2) decLut_relocs_nil
    (by rw [decLut_bytes_eq, decDigitsLut_length, decLut_size])
    (by rw [decLut_size]; omega)
  have hslice : ((lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom.bytes.drop (2 * k)).take 2) =
      twoDigitsAscii k := by
    rw [decLut_bytes_eq, decDigitsLut_pair hk]
    rfl
  rw [hslice] at h1
  exact h1

private theorem ptsTo_cons_eq {addr : BitVec 64} {dq : Dfrac} {b : BitVec 8} {bs : List (BitVec 8)}
    (hlen : bs.length + 1 ≤ 2 ^ 64) :
    ptsTo addr dq (b :: bs) = (ptsTo addr dq [b] ∗ ptsTo (addr + 1#64) dq bs) := by
  have h := ptsTo_split_prefix (addr := addr) (dq := dq) (bs := b :: bs) (n := 1)
    (by simp) (by simp; omega)
  simpa using h

private theorem ptsTo_pair_cons_eq {addr : BitVec 64} {dq : Dfrac}
    {b0 b1 : BitVec 8} {bs : List (BitVec 8)}
    (hlen : bs.length + 2 ≤ 2 ^ 64) :
    ptsTo addr dq (b0 :: b1 :: bs) =
      (ptsTo addr dq [b0, b1] ∗ ptsTo (addr + 2#64) dq bs) := by
  have h := ptsTo_split_prefix (addr := addr) (dq := dq) (bs := b0 :: b1 :: bs) (n := 2)
    (by simp) (by simp; omega)
  simpa using h

private theorem formatDecimalNat_length_ge_4 {n : Nat} (hn : 1000 ≤ n) :
    4 ≤ (formatDecimalNat n).length := by
  rw [formatDecimalNat_ge_1000 hn]
  simp only [List.length_append, fourDigitsAscii_length]
  omega

private theorem formatDecimalNat_length_ge_2 {n : Nat} (hn : 10 ≤ n) :
    2 ≤ (formatDecimalNat n).length := by
  rw [formatDecimalNat_ge_10 hn]
  have hpos := formatDecimalNat_length_pos (n / 10)
  simp only [List.length_append, List.length_singleton]
  omega

private theorem formatDecimalNat_length_ge_3 {n : Nat} (hn : 100 ≤ n) :
    3 ≤ (formatDecimalNat n).length := by
  rw [formatDecimalNat_ge_10 (by omega)]
  have h2 := formatDecimalNat_length_ge_2 (n := n / 10) (by omega)
  simp only [List.length_append, List.length_singleton]
  omega

/-- Pure arithmetic helper matching the 32-bit `rem / 100` magic multiplier used in
    Blocks 3 and 10 of `fmtInnerU64_l2`. -/
private theorem bv_div100_magic (r : BitVec 64) (hr : r.toNat < 10000) :
    ((((r.truncate 32 >>> 2) &&& 0x3fff#32) * 0x147b#32) >>> 17).zeroExtend 64 =
      BitVec.ofNat 64 (r.toNat / 100) := by
  have hdiv := div_100_magic hr
  apply BitVec.eq_of_toNat_eq
  have h1 : (r.truncate 32).toNat = r.toNat := by
    rw [BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (by omega)
  have h2 : (r.truncate 32 >>> 2).toNat = r.toNat / 4 := by
    rw [BitVec.toNat_ushiftRight, h1, Nat.shiftRight_eq_div_pow]
  have h3 : ((r.truncate 32 >>> 2) &&& 0x3fff#32).toNat = r.toNat / 4 := by
    have hlt : (r.truncate 32 >>> 2).toNat < 16384 := by rw [h2]; omega
    have hEq : ((r.truncate 32 >>> 2) &&& 0x3fff#32) = (r.truncate 32 >>> 2) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and]
      have : (0x3fff#32 : BitVec 32).toNat = 2 ^ 14 - 1 := by decide
      rw [this, Nat.and_two_pow_sub_one_eq_mod]
      exact Nat.mod_eq_of_lt (by omega)
    rw [hEq, h2]
  have h4 : (((r.truncate 32 >>> 2) &&& 0x3fff#32) * 0x147b#32).toNat = (r.toNat / 4) * 5243 := by
    rw [BitVec.toNat_mul, h3]
    exact Nat.mod_eq_of_lt (by change (r.toNat / 4) * 5243 < 2 ^ 32; omega)
  have h5 : ((((r.truncate 32 >>> 2) &&& 0x3fff#32) * 0x147b#32) >>> 17).toNat = r.toNat / 100 := by
    rw [BitVec.toNat_ushiftRight, h4, Nat.shiftRight_eq_div_pow]
    simpa using hdiv
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, h5]

/-- Pure arithmetic helper matching the 64-bit `UMULH + LSR #11` `v / 10000` magic multiplier
    used in Block 3 of `fmtInnerU64_l2`. -/
private theorem bv_div10000_magic (n : BitVec 64) :
    (((n.zeroExtend 128 * (0x346dc5d63886594b#64 : BitVec 64).zeroExtend 128) >>> 64).truncate 64) >>> 11 =
      BitVec.ofNat 64 (n.toNat / 10000) := by
  have hdiv := div_10000_magic n.isLt
  apply BitVec.eq_of_toNat_eq
  have hmul : (n.zeroExtend 128 * (0x346dc5d63886594b#64 : BitVec 64).zeroExtend 128).toNat =
      n.toNat * 0x346dc5d63886594b := by
    rw [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_setWidth]
    have hlt1 : n.toNat < 2 ^ 64 := n.isLt
    have h1 : n.toNat % 2 ^ 128 = n.toNat := Nat.mod_eq_of_lt (by omega)
    have h2 : (0x346dc5d63886594b#64 : BitVec 64).toNat % 2 ^ 128 = 0x346dc5d63886594b := by decide
    rw [h1, h2]
    exact Nat.mod_eq_of_lt (by omega)
  have hhi : (((n.zeroExtend 128 * (0x346dc5d63886594b#64 : BitVec 64).zeroExtend 128) >>> 64).truncate 64).toNat =
      (n.toNat * 0x346dc5d63886594b) / 2 ^ 64 := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, hmul, Nat.shiftRight_eq_div_pow]
    have hlt : (n.toNat * 0x346dc5d63886594b) / 2 ^ 64 < 2 ^ 64 := by
      have := n.isLt; omega
    exact Nat.mod_eq_of_lt hlt
  rw [BitVec.toNat_ushiftRight, hhi, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
  rw [hdiv]
  exact (Nat.mod_eq_of_lt (by have := n.isLt; omega)).symm

private theorem bv64_sub_ofNat {a b : Nat} (hb : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

private theorem bv64_add_ofNat {a b : Nat} :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

private theorem bv64_shl1_ofNat {k : Nat} :
    BitVec.ofNat 64 k <<< 1 = BitVec.ofNat 64 (2 * k) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

private theorem bv64_mod10000_sub32 (n : BitVec 64) :
    n.truncate 32 - (BitVec.ofNat 64 (n.toNat / 10000)).truncate 32 *
      (0x2710#64 : BitVec 64).truncate 32 =
    BitVec.ofNat 32 (n.toNat % 10000) := by
  have hEq : n.truncate 32 = (BitVec.ofNat 64 (n.toNat / 10000)).truncate 32 *
      (0x2710#64 : BitVec 64).truncate 32 + BitVec.ofNat 32 (n.toNat % 10000) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    have hq : n.toNat / 10000 % 2 ^ 64 = n.toNat / 10000 := Nat.mod_eq_of_lt (by have := n.isLt; omega)
    have h10 : 10000 % 2 ^ 64 % 2 ^ 32 = 10000 := by decide
    have hr : n.toNat % 10000 % 2 ^ 32 = n.toNat % 10000 := Nat.mod_eq_of_lt (by omega)
    rw [hq, h10, hr, Nat.mod_add_mod, Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod,
        show n.toNat / 10000 * 10000 + n.toNat % 10000 = n.toNat by omega]
  rw [hEq, BitVec.add_comm, BitVec.add_sub_cancel]

private theorem bv64_d2_shl1 {rem4 : Nat} (_h : rem4 < 10000) :
    (((((BitVec.ofNat 32 rem4).zeroExtend 64).truncate 32 -
      (BitVec.ofNat 64 (rem4 / 100)).truncate 32 * (0x64#64 : BitVec 64).truncate 32).truncate 16).zeroExtend 64) <<< 1 =
    BitVec.ofNat 64 (2 * (rem4 % 100)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_sub,
    BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  have h1 : 100 % 2 ^ 64 % 2 ^ 32 = 100 := by decide
  rw [h1]
  omega

private theorem bv64_sub_right_comm (a b c : BitVec 64) : (a - b) - c = (a - c) - b := by bv_omega
private theorem bv64_ptr_step4 (p d : BitVec 64) : (p + d - 2#64) - 4#64 = p + (d - 4#64) - 2#64 := by bv_omega
private theorem bv64_add_sub_sub (a b c : BitVec 64) : b + ((a - b) - c) = a - c := by bv_omega

private theorem bv64_offset_sub_add {bufLen curOff k : Nat}
    (hk : k ≤ curOff) (hcur : curOff ≤ bufLen) (hbl : bufLen < 2 ^ 64) :
    BitVec.ofNat 64 bufLen + (BitVec.ofNat 64 curOff - BitVec.ofNat 64 bufLen) - BitVec.ofNat 64 k =
    BitVec.ofNat 64 (curOff - k) := by
  have h1 : BitVec.ofNat 64 bufLen + (BitVec.ofNat 64 curOff - BitVec.ofNat 64 bufLen) =
      BitVec.ofNat 64 curOff := by bv_omega
  rw [h1, bv64_sub_ofNat hk (by omega)]

private theorem bv64_ptr_sub_k (bufPtr : BitVec 64) {bufLen curOff : Nat}
    (h4 : 4 ≤ curOff) (hcur : curOff ≤ bufLen) (hbl : bufLen < 2 ^ 64) :
    (((bufPtr + (BitVec.ofNat 64 curOff - BitVec.ofNat 64 bufLen) - 2#64) + BitVec.ofNat 64 bufLen) +
        0xfffffffffffffffe#64 = bufPtr + BitVec.ofNat 64 (curOff - 4)) ∧
    (((bufPtr + (BitVec.ofNat 64 curOff - BitVec.ofNat 64 bufLen) - 2#64) + BitVec.ofNat 64 bufLen) +
        0xffffffffffffffff#64 = bufPtr + BitVec.ofNat 64 (curOff - 3)) ∧
    ((bufPtr + (BitVec.ofNat 64 curOff - BitVec.ofNat 64 bufLen) - 2#64) + BitVec.ofNat 64 bufLen =
        bufPtr + BitVec.ofNat 64 (curOff - 2)) ∧
    (((bufPtr + (BitVec.ofNat 64 curOff - BitVec.ofNat 64 bufLen) - 2#64) + BitVec.ofNat 64 bufLen) +
        1#64 = bufPtr + BitVec.ofNat 64 (curOff - 1)) := by
  have hsub2 : BitVec.ofNat 64 curOff - 2#64 = BitVec.ofNat 64 (curOff - 2) :=
    bv64_sub_ofNat (by omega) (by omega)
  have hmid : (bufPtr + (BitVec.ofNat 64 curOff - BitVec.ofNat 64 bufLen) - 2#64) + BitVec.ofNat 64 bufLen =
      bufPtr + BitVec.ofNat 64 (curOff - 2) := by
    rw [← hsub2]; bv_omega
  refine ⟨?_, ?_, hmid, ?_⟩
  · rw [hmid, BitVec.add_assoc]; refine congrArg (bufPtr + ·) ?_
    rw [show (0xfffffffffffffffe#64 : BitVec 64) = -(BitVec.ofNat 64 2) by decide,
      ← BitVec.sub_eq_add_neg, bv64_sub_ofNat (by omega) (by omega), show curOff - 2 - 2 = curOff - 4 by omega]
  · rw [hmid, BitVec.add_assoc]; refine congrArg (bufPtr + ·) ?_
    rw [show (0xffffffffffffffff#64 : BitVec 64) = -(BitVec.ofNat 64 1) by decide,
      ← BitVec.sub_eq_add_neg, bv64_sub_ofNat (by omega) (by omega), show curOff - 2 - 1 = curOff - 3 by omega]
  · rw [hmid, BitVec.add_assoc]; refine congrArg (bufPtr + ·) ?_
    rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, bv64_add_ofNat, show curOff - 2 + 1 = curOff - 1 by omega]

/-- Block 11..14 epilogue: given `rem < 10` and `written` at `[bufPtr + curOff .. bufPtr + bufLen)`,
    either emits one final digit (Block 14) or returns `curOff` directly (Block 13). -/
private theorem block11_ok
    {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (envCtx : Arm64EnvCtx) (ab : AllocaId → BitVec 64)
    (v bufPtr : BitVec 64) (bufLen : Nat)
    (hBufLenLt : bufLen < 2 ^ 64)
    (vFlag rem : BitVec 64) (curOff : Nat) (written : List (BitVec 8))
    (hRemLt : rem.toNat < 10)
    (hCurLe : curOff ≤ bufLen)
    (hWLen : written.length = bufLen - curOff)
    (hInv :
      (vFlag = 0#64 ∧ v = 0#64 ∧ rem = 0#64 ∧ written = [] ∧ 1 ≤ curOff) ∨
      (vFlag ≠ 0#64 ∧ rem = 0#64 ∧ written = formatDecimalNat v.toNat) ∨
      (vFlag ≠ 0#64 ∧ 1 ≤ rem.toNat ∧ 1 ≤ curOff ∧
        digitAscii rem.toNat :: written = formatDecimalNat v.toNat)) :
    let digits := formatDecimalNat v.toNat
    let off := bufLen - digits.length
    let post : List Val → SepProp := fun rs =>
      ⌜rs = [.int .w64 (BitVec.ofNat 64 off)]⌝ ∗
      ptsToUninit bufPtr off ∗
      ptsTo (bufPtr + BitVec.ofNat 64 off) .full digits
    (RODataAtomLoaded lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom pl ∗
      ptsToUninit bufPtr curOff ∗
      ptsTo (bufPtr + BitVec.ofNat 64 curOff) .full written) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } fmtInnerU64_l2 ab post post
        (fun out _ => onExit out) 11
        [.int .w64 vFlag, .int .w64 bufPtr, .int .w64 (BitVec.ofNat 64 curOff),
         .int .w64 (pl.atomAddr lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203AtomId),
         .int .w64 rem] := by
  intro digits off post
  -- Enter Block 11: compares `vFlag == 0#64`
  wp_erased_enter
  wp_erased_pure
  refine wp_nil_e ?_
  wp_erased_term
  rcases hInv with ⟨rfl, rfl, rfl, rfl, h1⟩ | ⟨hVfNe, rfl, hW⟩ | ⟨hVfNe, hRemPos, h1, hW⟩
  · -- Case 1: v = 0, vFlag = 0, rem = 0 -> Block 14 (write '0')
    simp only [beq_self_eq_true, ↓reduceIte]
    wp_erased_enter
    wp_erased_pure
    have hLutByte : RODataAtomLoaded lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom pl ⊢
        ptsTo (pl.atomAddr lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203AtomId + 1#64)
          .discarded [digitAscii 0] := by
      have h := decLut_byte_ptsTo pl 1 (by omega)
      have heq : decDigitsLut.getD 1 0#8 = digitAscii 0 := by
        simpa using decDigitsLut_odd (k := 0) (by omega)
      rwa [heq] at h
    refine Entails.trans (sepConj_mono_left _ (pers_dup_extract hLutByte)) ?_
    refine Entails.trans (by sep_perm : _ ⊢
      ptsTo (pl.atomAddr lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203AtomId + 1#64) .discarded [digitAscii 0] ∗
      (RODataAtomLoaded lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom pl ∗
        ptsToUninit bufPtr curOff ∗ ptsTo (bufPtr + BitVec.ofNat 64 curOff) .full [])) ?_
    have hLoad0 : pl.atomAddr lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203AtomId +
        ((0#64 &&& 0xf#64 : BitVec 64) <<< 1) + 1#64 =
        pl.atomAddr lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203AtomId + 1#64 := by
      rw [show ((0#64 &&& 0xf#64 : BitVec 64) <<< 1) = 0#64 by rfl, BitVec.add_zero]
    refine wp_load_e hLoad0 rfl ?_
    wp_erased_pure
    have hSplit : ptsToUninit bufPtr curOff =
        (ptsToUninit bufPtr (curOff - 1) ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 (curOff - 1)) 1) := by
      have h := ptsToUninit_split bufPtr (curOff - 1) 1 (by omega)
      have hsum : curOff - 1 + 1 = curOff := by omega
      rwa [hsum] at h
    rw [hSplit]
    refine Entails.trans (by sep_perm : _ ⊢
      ptsToUninit (bufPtr + BitVec.ofNat 64 (curOff - 1)) 1 ∗
      (ptsToUninit bufPtr (curOff - 1) ∗
        RODataAtomLoaded lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom pl ∗
        ptsTo (pl.atomAddr lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203AtomId + 1#64) .discarded [digitAscii 0] ∗
        ptsTo (bufPtr + BitVec.ofNat 64 curOff) .full [])) ?_
    have hStoreAddr : bufPtr + (BitVec.ofNat 64 curOff - 1#64) = bufPtr + BitVec.ofNat 64 (curOff - 1) := by
      rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, bv64_sub_ofNat h1 (by omega)]
    refine wp_store_u_e rfl (by dsimp only [envGet, Val.as64]; exact hStoreAddr) rfl rfl ?_
    refine wp_nil_e ?_
    wp_erased_term
    have hCurEq : curOff = bufLen := by simp at hWLen; omega
    have hDig : digits = [digitAscii 0] := by
      dsimp only [digits]
      exact formatDecimalNat_lt_10 (by omega)
    have hOffEq : off = curOff - 1 := by
      dsimp only [off]; rw [hDig, hCurEq]; rfl
    have hRetEq : BitVec.ofNat 64 curOff - 1#64 = BitVec.ofNat 64 off := by
      rw [hOffEq, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, bv64_sub_ofNat h1 (by omega)]
    rw [← hDig, ← hOffEq]
    dsimp only [post]
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsToUninit bufPtr off ∗ ptsTo (bufPtr + BitVec.ofNat 64 off) .full digits) ∗
      (RODataAtomLoaded lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom pl ∗
        ptsTo (pl.atomAddr lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203AtomId + 1#64) .discarded [digitAscii 0] ∗
        ptsTo (bufPtr + BitVec.ofNat 64 curOff) .full [])) ?_
    refine Entails.trans (sepConj_mono_right _ (affine_elim _)) ?_
    refine Entails.trans (Entails.of_eq (sepConj_emp _)) ?_
    refine pure_sep_intro ?_ (Entails.refl _)
    simp [hRetEq]
  · -- Case 2: vFlag ≠ 0, rem = 0 -> Block 12 -> Block 13 -> ret curOff
    have hVfF : (vFlag == 0#64) = false := beq_false_of_ne hVfNe
    simp only [hVfF, Bool.false_eq_true, ↓reduceIte]
    wp_erased_enter
    wp_erased_pure
    refine wp_nil_e ?_
    wp_erased_term
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    wp_erased_enter
    wp_erased_pure
    refine wp_nil_e ?_
    wp_erased_term
    have hOffEq : off = curOff := by
      dsimp only [off, digits]; rw [← hW]; omega
    rw [hW, ← hOffEq]
    dsimp only [post]
    refine Entails.trans (sepConj_mono_left _ (affine_elim _)) ?_
    refine Entails.trans (Entails.of_eq (emp_sepConj _)) ?_
    refine pure_sep_intro ?_ (Entails.refl _)
    simp [BitVec.zero_or]
  · -- Case 3: vFlag ≠ 0, 1 ≤ rem < 10 -> Block 12 -> Block 14 (write digitAscii rem)
    have hVfF : (vFlag == 0#64) = false := beq_false_of_ne hVfNe
    simp only [hVfF, Bool.false_eq_true, ↓reduceIte]
    wp_erased_enter
    wp_erased_pure
    refine wp_nil_e ?_
    wp_erased_term
    have hRemNe : rem ≠ 0#64 := by intro h; rw [h] at hRemPos; simp at hRemPos
    have hRemT : (rem != 0#64) = true := bne_iff_ne.mpr hRemNe
    simp only [hRemT, ↓reduceIte]
    wp_erased_enter
    wp_erased_pure
    have hLutIdx : 2 * rem.toNat + 1 < 200 := by omega
    have hLutByte : RODataAtomLoaded lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom pl ⊢
        ptsTo (pl.atomAddr lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203AtomId +
          BitVec.ofNat 64 (2 * rem.toNat + 1)) .discarded [digitAscii rem.toNat] := by
      have h := decLut_byte_ptsTo pl (2 * rem.toNat + 1) hLutIdx
      have heq : decDigitsLut.getD (2 * rem.toNat + 1) 0#8 = digitAscii rem.toNat := by
        have ho := decDigitsLut_odd (k := rem.toNat) (by omega)
        rw [Nat.mod_eq_of_lt hRemLt] at ho
        exact ho
      rwa [heq] at h
    refine Entails.trans (sepConj_mono_left _ (pers_dup_extract hLutByte)) ?_
    refine Entails.trans (by sep_perm : _ ⊢
      ptsTo (pl.atomAddr lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203AtomId +
        BitVec.ofNat 64 (2 * rem.toNat + 1)) .discarded [digitAscii rem.toNat] ∗
      (RODataAtomLoaded lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom pl ∗
        ptsToUninit bufPtr curOff ∗ ptsTo (bufPtr + BitVec.ofNat 64 curOff) .full written)) ?_
    have hLoadAddr :
        pl.atomAddr lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203AtomId + ((rem &&& 0xf#64) <<< 1) + 1#64 =
        pl.atomAddr lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203AtomId + BitVec.ofNat 64 (2 * rem.toNat + 1) := by
      have hmask : (rem &&& 0xf#64) = rem := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_and]
        have h15 : (0xf#64 : BitVec 64).toNat = 2 ^ 4 - 1 := by decide
        rw [h15, Nat.and_two_pow_sub_one_eq_mod]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hmask, BitVec.add_assoc]; refine congrArg (_ + ·) ?_
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
      omega
    refine wp_load_e (by dsimp only [envGet, Val.as64]; exact hLoadAddr) rfl ?_
    wp_erased_pure
    have hSplit : ptsToUninit bufPtr curOff =
        (ptsToUninit bufPtr (curOff - 1) ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 (curOff - 1)) 1) := by
      have h := ptsToUninit_split bufPtr (curOff - 1) 1 (by omega)
      have hsum : curOff - 1 + 1 = curOff := by omega
      rwa [hsum] at h
    rw [hSplit]
    refine Entails.trans (by sep_perm : _ ⊢
      ptsToUninit (bufPtr + BitVec.ofNat 64 (curOff - 1)) 1 ∗
      (ptsToUninit bufPtr (curOff - 1) ∗
        ptsTo (bufPtr + BitVec.ofNat 64 curOff) .full written ∗
        RODataAtomLoaded lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom pl ∗
        ptsTo (pl.atomAddr lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203AtomId +
          BitVec.ofNat 64 (2 * rem.toNat + 1)) .discarded [digitAscii rem.toNat])) ?_
    have hStoreAddr : bufPtr + (BitVec.ofNat 64 curOff - 1#64) = bufPtr + BitVec.ofNat 64 (curOff - 1) := by
      rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, bv64_sub_ofNat h1 (by omega)]
    refine wp_store_u_e rfl (by dsimp only [envGet, Val.as64]; exact hStoreAddr) rfl rfl ?_
    refine wp_nil_e ?_
    wp_erased_term
    have hJoinAddr : (bufPtr + BitVec.ofNat 64 (curOff - 1)) + 1#64 = bufPtr + BitVec.ofNat 64 curOff := by
      rw [BitVec.add_assoc, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, bv64_add_ofNat,
        show curOff - 1 + 1 = curOff by omega]
    have hJoin : (ptsTo (bufPtr + BitVec.ofNat 64 (curOff - 1)) .full [digitAscii rem.toNat] ∗
        ptsTo (bufPtr + BitVec.ofNat 64 curOff) .full written) =
        ptsTo (bufPtr + BitVec.ofNat 64 (curOff - 1)) .full (digitAscii rem.toNat :: written) := by
      rw [← hJoinAddr]
      exact (ptsTo_cons_eq (bs := written) (by omega)).symm
    have hOffEq : off = curOff - 1 := by
      dsimp only [off, digits]
      have hlen : (formatDecimalNat v.toNat).length = written.length + 1 := by
        rw [← hW]; simp
      omega
    have hRetEq : BitVec.ofNat 64 curOff - 1#64 = BitVec.ofNat 64 off := by
      rw [hOffEq, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, bv64_sub_ofNat h1 (by omega)]
    dsimp only [post]
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsToUninit bufPtr (curOff - 1) ∗
      (ptsTo (bufPtr + BitVec.ofNat 64 (curOff - 1)) .full [digitAscii rem.toNat] ∗
        ptsTo (bufPtr + BitVec.ofNat 64 curOff) .full written)) ∗
      (RODataAtomLoaded lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom pl ∗
        ptsTo (pl.atomAddr lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203AtomId +
          BitVec.ofNat 64 (2 * rem.toNat + 1)) .discarded [digitAscii rem.toNat])) ?_
    rw [hJoin, hW, ← hOffEq]
    refine Entails.trans (sepConj_mono_right _ (affine_elim _)) ?_
    refine Entails.trans (Entails.of_eq (sepConj_emp _)) ?_
    refine pure_sep_intro ?_ (Entails.refl _)
    simp [hRetEq]

/-- Block 10 -> Block 11: writes the 2 low decimal digits of `rem` (`10 ≤ rem < 1000`)
    via a 16-bit load/store from the decimal pair LUT, then transfers to `block11_ok`. -/
private theorem block10_ok
    {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (envCtx : Arm64EnvCtx) (ab : AllocaId → BitVec 64)
    (v bufPtr : BitVec 64) (bufLen : Nat)
    (hBufLenLt : bufLen < 2 ^ 64)
    (vFlag rem : BitVec 64) (curOff : Nat) (written : List (BitVec 8))
    (hVfNe : vFlag ≠ 0#64)
    (hRemLo : 10 ≤ rem.toNat) (hRemHi : rem.toNat < 1000)
    (hCurLe : curOff ≤ bufLen)
    (hWLen : written.length = bufLen - curOff)
    (hDigitsLe : (formatDecimalNat rem.toNat).length ≤ curOff)
    (hInv : formatDecimalNat rem.toNat ++ written = formatDecimalNat v.toNat) :
    let digits := formatDecimalNat v.toNat
    let off := bufLen - digits.length
    let post : List Val → SepProp := fun rs =>
      ⌜rs = [.int .w64 (BitVec.ofNat 64 off)]⌝ ∗
      ptsToUninit bufPtr off ∗
      ptsTo (bufPtr + BitVec.ofNat 64 off) .full digits
    (RODataAtomLoaded lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom pl ∗
      ptsToUninit bufPtr curOff ∗
      ptsTo (bufPtr + BitVec.ofNat 64 curOff) .full written) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } fmtInnerU64_l2 ab post post
        (fun out _ => onExit out) 10
        [.int .w64 vFlag, .int .w64 bufPtr, .int .w64 (BitVec.ofNat 64 curOff),
         .int .w64 (pl.atomAddr lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203AtomId),
         .int .w64 rem] := by
  intro digits off post
  have h2Le : 2 ≤ curOff := Nat.le_trans (formatDecimalNat_length_ge_2 hRemLo) hDigitsLe
  wp_erased_enter
  wp_erased_pure
  have hq2 : ((((rem.truncate 32 >>> 2) &&& 0x3fff#32) * 0x147b#32) >>> 17).zeroExtend 64 =
      BitVec.ofNat 64 (rem.toNat / 100) :=
    bv_div100_magic rem (by omega)
  let r2 : Nat := rem.toNat % 100
  have hr2Lt : r2 < 100 := Nat.mod_lt _ (by omega)
  have hLutPair := decLut_pair_ptsTo pl r2 hr2Lt
  refine Entails.trans (sepConj_mono_left _ (pers_dup_extract hLutPair)) ?_
  refine Entails.trans (by sep_perm : _ ⊢
    ptsTo (pl.atomAddr lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203AtomId + BitVec.ofNat 64 (2 * r2))
      .discarded (twoDigitsAscii r2) ∗
    (RODataAtomLoaded lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom pl ∗
      ptsToUninit bufPtr curOff ∗ ptsTo (bufPtr + BitVec.ofNat 64 curOff) .full written)) ?_
  have hr2Bv :
      (((rem.truncate 32 - ((((rem.truncate 32 >>> 2) &&& 0x3fff#32) * 0x147b#32) >>> 17) * 0x64#32).zeroExtend 64)
        &&& 0xffff#64) <<< 1 = BitVec.ofNat 64 (2 * r2) := by
    have hq32 : ((((rem.truncate 32 >>> 2) &&& 0x3fff#32) * 0x147b#32) >>> 17) =
        BitVec.ofNat 32 (rem.toNat / 100) := by
      apply BitVec.eq_of_toNat_eq
      have h := congrArg BitVec.toNat hq2
      rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h
      rw [BitVec.toNat_ofNat]
      have hlt : ((((rem.truncate 32 >>> 2) &&& 0x3fff#32) * 0x147b#32) >>> 17).toNat < 2 ^ 32 := BitVec.isLt _
      omega
    rw [hq32]
    have hSub : (rem.truncate 32 - BitVec.ofNat 32 (rem.toNat / 100) * 0x64#32).zeroExtend 64 =
        BitVec.ofNat 64 r2 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_setWidth,
          BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      dsimp only [r2]
      have h1 : rem.toNat % 2 ^ 32 = rem.toNat := Nat.mod_eq_of_lt (by omega)
      have h2 : rem.toNat / 100 % 2 ^ 32 = rem.toNat / 100 := Nat.mod_eq_of_lt (by omega)
      have h3 : (rem.toNat / 100 * 100) % 2 ^ 32 = rem.toNat / 100 * 100 := Nat.mod_eq_of_lt (by omega)
      have h4 : 100 % 2 ^ 32 = 100 := by decide
      rw [h1, h2, h4, h3]
      omega
    rw [hSub]
    have hMask : (BitVec.ofNat 64 r2 &&& 0xffff#64) = BitVec.ofNat 64 r2 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and, BitVec.toNat_ofNat]
      have h16 : (0xffff#64 : BitVec 64).toNat = 2 ^ 16 - 1 := by decide
      rw [h16, Nat.and_two_pow_sub_one_eq_mod]
      exact Nat.mod_eq_of_lt (by omega)
    rw [hMask]
    exact bv64_shl1_ofNat
  have hLoadAddr :
      pl.atomAddr lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203AtomId +
        ((((rem.truncate 32 - ((((rem.truncate 32 >>> 2) &&& 0x3fff#32) * 0x147b#32) >>> 17) * 0x64#32).zeroExtend 64)
          &&& 0xffff#64) <<< 1) =
      pl.atomAddr lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203AtomId + BitVec.ofNat 64 (2 * r2) := by
    rw [hr2Bv]
  refine wp_load_e (by dsimp only [envGet, Val.as64]; exact hLoadAddr) (by simp [twoDigitsAscii_length, MemW.bytes]) ?_
  wp_erased_pure
  have hSplit : ptsToUninit bufPtr curOff =
      (ptsToUninit bufPtr (curOff - 2) ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 (curOff - 2)) 2) := by
    have h := ptsToUninit_split bufPtr (curOff - 2) 2 (by omega)
    have hsum : curOff - 2 + 2 = curOff := by omega
    rwa [hsum] at h
  rw [hSplit]
  refine Entails.trans (by sep_perm : _ ⊢
    ptsToUninit (bufPtr + BitVec.ofNat 64 (curOff - 2)) 2 ∗
    (ptsToUninit bufPtr (curOff - 2) ∗
      ptsTo (bufPtr + BitVec.ofNat 64 curOff) .full written ∗
      RODataAtomLoaded lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom pl ∗
      ptsTo (pl.atomAddr lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203AtomId + BitVec.ofNat 64 (2 * r2))
        .discarded (twoDigitsAscii r2))) ?_
  have hOffBv : BitVec.ofNat 64 curOff - 2#64 = BitVec.ofNat 64 (curOff - 2) := by
    rw [show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl, bv64_sub_ofNat h2Le (by omega)]
  have hStoreAddr : bufPtr + (BitVec.ofNat 64 curOff - 2#64) = bufPtr + BitVec.ofNat 64 (curOff - 2) := by
    rw [hOffBv]
  refine wp_store_u_e rfl
    (by dsimp only [envGet, Val.as64]; exact hStoreAddr) rfl
    (by simp [twoDigitsAscii_length, MemW.bytes]) ?_
  refine wp_nil_e ?_
  wp_erased_term
  have hJoinAddr : (bufPtr + BitVec.ofNat 64 (curOff - 2)) + 2#64 = bufPtr + BitVec.ofNat 64 curOff := by
    rw [BitVec.add_assoc, show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl, bv64_add_ofNat,
      show curOff - 2 + 2 = curOff by omega]
  have hJoin : (ptsTo (bufPtr + BitVec.ofNat 64 (curOff - 2)) .full (twoDigitsAscii r2) ∗
      ptsTo (bufPtr + BitVec.ofNat 64 curOff) .full written) =
      ptsTo (bufPtr + BitVec.ofNat 64 (curOff - 2)) .full (twoDigitsAscii r2 ++ written) := by
    dsimp only [twoDigitsAscii]
    rw [← hJoinAddr]
    exact (ptsTo_pair_cons_eq (bs := written) (by omega)).symm
  refine Entails.trans (by sep_perm : _ ⊢
    (RODataAtomLoaded lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom pl ∗
      ptsToUninit bufPtr (curOff - 2) ∗
      (ptsTo (bufPtr + BitVec.ofNat 64 (curOff - 2)) .full (twoDigitsAscii r2) ∗
        ptsTo (bufPtr + BitVec.ofNat 64 curOff) .full written)) ∗
    ptsTo (pl.atomAddr lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203AtomId + BitVec.ofNat 64 (2 * r2))
      .discarded (twoDigitsAscii r2)) ?_
  rw [hJoin]
  refine Entails.trans (sepConj_mono_right _ (affine_elim _)) ?_
  refine Entails.trans (Entails.of_eq (sepConj_emp _)) ?_
  have hArgsEq :
      [Val.int .w64 vFlag, Val.int .w64 bufPtr, Val.int .w64 (BitVec.ofNat 64 curOff - 2#64),
       Val.int .w64 (pl.atomAddr lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203AtomId),
       Val.int .w64 (((((rem.truncate 32 >>> 2) &&& 0x3fff#32) * 0x147b#32) >>> 17).zeroExtend 64)] =
      [Val.int .w64 vFlag, Val.int .w64 bufPtr, Val.int .w64 (BitVec.ofNat 64 (curOff - 2)),
       Val.int .w64 (pl.atomAddr lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203AtomId),
       Val.int .w64 (BitVec.ofNat 64 (rem.toNat / 100))] := by
    rw [hOffBv, hq2]
  rw [hArgsEq]
  refine block11_ok pl envCtx ab v bufPtr bufLen hBufLenLt vFlag
    (BitVec.ofNat 64 (rem.toNat / 100)) (curOff - 2) (twoDigitsAscii r2 ++ written)
    (by rw [BitVec.toNat_ofNat]; omega) (by omega) (by simp [twoDigitsAscii_length]; omega) ?_
  by_cases h100 : rem.toNat < 100
  · right; left
    refine ⟨hVfNe, ?_, ?_⟩
    · have : rem.toNat / 100 = 0 := by omega
      simp [this]
    · have hf := formatDecimalNat_10_to_99 hRemLo h100
      have hr2eq : r2 = rem.toNat := Nat.mod_eq_of_lt h100
      rw [hr2eq, ← hf, hInv]
  · right; right
    have hge100 : 100 ≤ rem.toNat := by omega
    have h3Le : 3 ≤ curOff := Nat.le_trans (formatDecimalNat_length_ge_3 hge100) hDigitsLe
    refine ⟨hVfNe, ?_, by omega, ?_⟩
    · rw [BitVec.toNat_ofNat]; omega
    · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hf := formatDecimalNat_100_to_999 hge100 hRemHi
      have : digitAscii (rem.toNat / 100) :: (twoDigitsAscii r2 ++ written) =
          formatDecimalNat rem.toNat ++ written := by
        rw [hf]; rfl
      rw [this, hInv]

/-- Block 2..7 loop: emits 4 decimal digits per iteration while `curRem ≥ 1000`,
    then exits via Block 7 -> (Block 10 or Block 8 -> Block 11). -/
private theorem block2_loop_ok
    {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (envCtx : Arm64EnvCtx) (ab : AllocaId → BitVec 64)
    (v bufPtr : BitVec 64) (bufLen : Nat)
    (hBufLenLt : bufLen < 2 ^ 64)
    (hvNe : v ≠ 0#64) :
    let digits := formatDecimalNat v.toNat
    let off := bufLen - digits.length
    let post : List Val → SepProp := fun rs =>
      ⌜rs = [.int .w64 (BitVec.ofNat 64 off)]⌝ ∗
      ptsToUninit bufPtr off ∗
      ptsTo (bufPtr + BitVec.ofNat 64 off) .full digits
    ∀ (curRem : BitVec 64) (curOff : Nat) (written : List (BitVec 8)),
      1000 ≤ curRem.toNat →
      curOff ≤ bufLen →
      written.length = bufLen - curOff →
      (formatDecimalNat curRem.toNat).length ≤ curOff →
      formatDecimalNat curRem.toNat ++ written = formatDecimalNat v.toNat →
      (RODataAtomLoaded lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom pl ∗
        ptsToUninit bufPtr curOff ∗
        ptsTo (bufPtr + BitVec.ofNat 64 curOff) .full written) ⊢
        wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } fmtInnerU64_l2 ab post post
          (fun out _ => onExit out) 2
          [.int .w64 v, .int .w64 bufPtr, .int .w64 (BitVec.ofNat 64 bufLen),
           .int .w64 (pl.atomAddr lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203AtomId),
           .int .w64 (BitVec.ofNat 64 curOff - BitVec.ofNat 64 bufLen),
           .int .w64 (bufPtr + (BitVec.ofNat 64 curOff - BitVec.ofNat 64 bufLen) - 2#64),
           .int .w64 0x346dc5d63886594b#64, .int .w64 0x2710#64,
           .int .w64 0x147b#64, .int .w64 0x64#64, .int .w64 0x98967f#64,
           .int .w64 curRem] := by
  intro digits off post curRem
  revert curRem
  refine fun curRem => ?_
  suffices hMain : ∀ (n : Nat) (curRem : BitVec 64), curRem.toNat = n →
      ∀ (curOff : Nat) (written : List (BitVec 8)),
      1000 ≤ curRem.toNat →
      curOff ≤ bufLen →
      written.length = bufLen - curOff →
      (formatDecimalNat curRem.toNat).length ≤ curOff →
      formatDecimalNat curRem.toNat ++ written = formatDecimalNat v.toNat →
      (RODataAtomLoaded lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom pl ∗
        ptsToUninit bufPtr curOff ∗
        ptsTo (bufPtr + BitVec.ofNat 64 curOff) .full written) ⊢
        wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } fmtInnerU64_l2 ab post post
          (fun out _ => onExit out) 2
          [.int .w64 v, .int .w64 bufPtr, .int .w64 (BitVec.ofNat 64 bufLen),
           .int .w64 (pl.atomAddr lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203AtomId),
           .int .w64 (BitVec.ofNat 64 curOff - BitVec.ofNat 64 bufLen),
           .int .w64 (bufPtr + (BitVec.ofNat 64 curOff - BitVec.ofNat 64 bufLen) - 2#64),
           .int .w64 0x346dc5d63886594b#64, .int .w64 0x2710#64,
           .int .w64 0x147b#64, .int .w64 0x64#64, .int .w64 0x98967f#64,
           .int .w64 curRem] from hMain curRem.toNat curRem rfl
  intro n
  refine Nat.strongRecOn n fun n ih => ?_
  intro curRem hN curOff written hGe1000 hCurLe hWLen hDigLe hInv
  have h4Le : 4 ≤ curOff := Nat.le_trans (formatDecimalNat_length_ge_4 hGe1000) hDigLe
  let lutAtom := lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom
  let lutAddr := pl.atomAddr lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203AtomId
  let P_lut := RODataAtomLoaded lutAtom pl
  have hSub4 := bv64_offset_sub_add (bufLen := bufLen) (curOff := curOff) (k := 4) h4Le hCurLe hBufLenLt
  have hSub3 := bv64_offset_sub_add (bufLen := bufLen) (curOff := curOff) (k := 3) (by omega) hCurLe hBufLenLt
  have hSub2 := bv64_offset_sub_add (bufLen := bufLen) (curOff := curOff) (k := 2) (by omega) hCurLe hBufLenLt
  have hSub1 := bv64_offset_sub_add (bufLen := bufLen) (curOff := curOff) (k := 1) (by omega) hCurLe hBufLenLt
  obtain ⟨hAddrS0, hAddrS1, hAddrS2, hAddrS3⟩ := bv64_ptr_sub_k bufPtr h4Le hCurLe hBufLenLt
  -- Block 2: bounds check 0
  wp_erased_enter
  wp_erased_pure
  refine wp_nil_e ?_
  wp_erased_term
  have hChk0 : (BitVec.ofNat 64 bufLen).ule
      (BitVec.ofNat 64 bufLen + (BitVec.ofNat 64 curOff - BitVec.ofNat 64 bufLen) - 4#64) = false := by
    simp only [BitVec.ule, decide_eq_false_iff_not]
    rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, hSub4, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  simp only [hChk0, Bool.false_eq_true, ↓reduceIte]
  -- Block 3: UMULH division by 10000 and first digit load/store
  wp_erased_enter
  refine wp_umulh_e rfl ?_
  wp_erased_pure
  have hQ : (((curRem.zeroExtend 128 * (0x346dc5d63886594b#64 : BitVec 64).zeroExtend 128) >>> 64).truncate 64) >>> 11 =
      BitVec.ofNat 64 (curRem.toNat / 10000) :=
    bv_div10000_magic curRem
  let q : Nat := curRem.toNat / 10000
  let rem4 : Nat := curRem.toNat % 10000
  let d1 : Nat := rem4 / 100
  let d2 : Nat := rem4 % 100
  have hRem4Lt : rem4 < 10000 := Nat.mod_lt _ (by omega)
  have hd1Lt : d1 < 100 := by omega
  have hd2Lt : d2 < 100 := Nat.mod_lt _ (by omega)
  have hRem4Bv : curRem.truncate 32 - (BitVec.ofNat 64 q).truncate 32 * (0x2710#64 : BitVec 64).truncate 32 =
      BitVec.ofNat 32 rem4 := bv64_mod10000_sub32 curRem
  have hD1Bv : ((((BitVec.ofNat 32 rem4 >>> 2) &&& 0x3fff#32) * (0x147b#64 : BitVec 64).truncate 32) >>> 17).zeroExtend 64 =
      BitVec.ofNat 64 d1 := by
    have h1 := bv_div100_magic (BitVec.ofNat 64 rem4) (by rw [BitVec.toNat_ofNat]; omega)
    have htr : (BitVec.ofNat 64 rem4).truncate 32 = BitVec.ofNat 32 rem4 := by
      apply BitVec.eq_of_toNat_eq; simp
    have h147b : (0x147b#64 : BitVec 64).truncate 32 = 0x147b#32 := by decide
    rw [htr] at h1; rw [h147b]
    simpa [d1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : rem4 < 2 ^ 64)] using h1
  -- Immediately collapse giant umulh/rem4/d1 expressions in the V4 env!
  rw [hQ, hRem4Bv, hD1Bv]
  let L0 := ptsTo (lutAddr + BitVec.ofNat 64 (2 * d1)) .discarded [digitAscii (d1 / 10)]
  let L1 := ptsTo (lutAddr + BitVec.ofNat 64 (2 * d1 + 1)) .discarded [digitAscii (d1 % 10)]
  let L2 := ptsTo (lutAddr + BitVec.ofNat 64 (2 * d2)) .discarded [digitAscii (d2 / 10)]
  let L3 := ptsTo (lutAddr + BitVec.ofNat 64 (2 * d2 + 1)) .discarded [digitAscii (d2 % 10)]
  let U0 := ptsToUninit (bufPtr + BitVec.ofNat 64 (curOff - 4)) 1
  let U1 := ptsToUninit (bufPtr + BitVec.ofNat 64 (curOff - 3)) 1
  let U2 := ptsToUninit (bufPtr + BitVec.ofNat 64 (curOff - 2)) 1
  let U3 := ptsToUninit (bufPtr + BitVec.ofNat 64 (curOff - 1)) 1
  let S0 := ptsTo (bufPtr + BitVec.ofNat 64 (curOff - 4)) .full [digitAscii (d1 / 10)]
  let S1 := ptsTo (bufPtr + BitVec.ofNat 64 (curOff - 3)) .full [digitAscii (d1 % 10)]
  let S2 := ptsTo (bufPtr + BitVec.ofNat 64 (curOff - 2)) .full [digitAscii (d2 / 10)]
  let S3 := ptsTo (bufPtr + BitVec.ofNat 64 (curOff - 1)) .full [digitAscii (d2 % 10)]
  let Urest := ptsToUninit bufPtr (curOff - 4)
  let W := ptsTo (bufPtr + BitVec.ofNat 64 curOff) .full written
  have hLutAll : P_lut ⊢ (P_lut ∗ L0 ∗ L1 ∗ L2 ∗ L3) := by
    have h0 : P_lut ⊢ L0 := by have h := decLut_byte_ptsTo pl (2 * d1) (by omega); rwa [decDigitsLut_even hd1Lt] at h
    have h1 : P_lut ⊢ L1 := by have h := decLut_byte_ptsTo pl (2 * d1 + 1) (by omega); rwa [decDigitsLut_odd hd1Lt] at h
    have h2 : P_lut ⊢ L2 := by have h := decLut_byte_ptsTo pl (2 * d2) (by omega); rwa [decDigitsLut_even hd2Lt] at h
    have h3 : P_lut ⊢ L3 := by have h := decLut_byte_ptsTo pl (2 * d2 + 1) (by omega); rwa [decDigitsLut_odd hd2Lt] at h
    refine pers_dup_extract ?_
    refine Entails.trans (pers_dup_extract ?_) (sepConj_mono h0 (Entails.refl _))
    refine Entails.trans (pers_dup_extract ?_) (sepConj_mono h1 (Entails.refl _))
    refine Entails.trans (pers_dup_extract h3) (sepConj_mono h2 (Entails.refl _))
  have hstep : ∀ {a b : Nat}, a + 1 = b → (bufPtr + BitVec.ofNat 64 a) + 1#64 = bufPtr + BitVec.ofNat 64 b := fun h => by
    rw [BitVec.add_assoc, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, bv64_add_ofNat, h]
  have ha01 := hstep (show curOff - 4 + 1 = curOff - 3 by omega)
  have ha12 := hstep (show curOff - 3 + 1 = curOff - 2 by omega)
  have ha23 := hstep (show curOff - 2 + 1 = curOff - 1 by omega)
  have ha34 := hstep (show curOff - 1 + 1 = curOff by omega)
  have hUninitSplit : ptsToUninit bufPtr curOff = (Urest ∗ U0 ∗ U1 ∗ U2 ∗ U3) := by
    have s1 := ptsToUninit_split bufPtr (curOff - 4) 4 (by omega)
    have s2 := ptsToUninit_split (bufPtr + BitVec.ofNat 64 (curOff - 4)) 1 3 (by omega)
    have s3 := ptsToUninit_split (bufPtr + BitVec.ofNat 64 (curOff - 3)) 1 2 (by omega)
    have s4 := ptsToUninit_split (bufPtr + BitVec.ofNat 64 (curOff - 2)) 1 1 (by omega)
    have heq0 : curOff - 4 + 4 = curOff := by omega
    rw [← heq0, s1, s2, ha01, s3, ha12, s4, ha23]
  rw [hUninitSplit]
  refine Entails.trans (sepConj_mono_left _ hLutAll) ?_
  -- Load L0, store S0
  refine Entails.trans (by sep_perm : _ ⊢ L0 ∗ (P_lut ∗ L1 ∗ L2 ∗ L3 ∗ Urest ∗ U0 ∗ U1 ∗ U2 ∗ U3 ∗ W)) ?_
  have hLoadL0 : lutAddr + (BitVec.ofNat 64 d1 <<< 1) = lutAddr + BitVec.ofNat 64 (2 * d1) := by
    rw [bv64_shl1_ofNat]
  refine wp_load_e hLoadL0 rfl ?_
  wp_erased_pure
  refine Entails.trans (by sep_perm : _ ⊢ U0 ∗ (P_lut ∗ L0 ∗ L1 ∗ L2 ∗ L3 ∗ Urest ∗ U1 ∗ U2 ∗ U3 ∗ W)) ?_
  refine wp_store_u_e rfl hAddrS0 rfl rfl ?_
  refine wp_nil_e ?_
  wp_erased_term
  have hChk1 : (BitVec.ofNat 64 bufLen).ule
      (BitVec.ofNat 64 bufLen + (BitVec.ofNat 64 curOff - BitVec.ofNat 64 bufLen) - 3#64) = false := by
    simp only [BitVec.ule, decide_eq_false_iff_not]
    rw [show (3#64 : BitVec 64) = BitVec.ofNat 64 3 from rfl, hSub3, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  simp only [hChk1, Bool.false_eq_true, ↓reduceIte]
  -- Block 4: load L1, store S1
  wp_erased_enter
  wp_erased_pure
  refine Entails.trans (by sep_perm : _ ⊢ L1 ∗ (P_lut ∗ L0 ∗ L2 ∗ L3 ∗ Urest ∗ S0 ∗ U1 ∗ U2 ∗ U3 ∗ W)) ?_
  have hLoadL1 : lutAddr + (BitVec.ofNat 64 d1 <<< 1) + 1#64 = lutAddr + BitVec.ofNat 64 (2 * d1 + 1) := by
    rw [bv64_shl1_ofNat, BitVec.add_assoc, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, bv64_add_ofNat]
  refine wp_load_e hLoadL1 rfl ?_
  wp_erased_pure
  refine Entails.trans (by sep_perm : _ ⊢ U1 ∗ (P_lut ∗ L0 ∗ L1 ∗ L2 ∗ L3 ∗ Urest ∗ S0 ∗ U2 ∗ U3 ∗ W)) ?_
  refine wp_store_u_e rfl hAddrS1 rfl rfl ?_
  refine wp_nil_e ?_
  wp_erased_term
  have hChk2 : (BitVec.ofNat 64 bufLen).ule
      (BitVec.ofNat 64 bufLen + (BitVec.ofNat 64 curOff - BitVec.ofNat 64 bufLen) - 2#64) = false := by
    simp only [BitVec.ule, decide_eq_false_iff_not]
    rw [show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl, hSub2, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  simp only [hChk2, Bool.false_eq_true, ↓reduceIte]
  -- Block 5: compute d2, load L2, store S2
  wp_erased_enter
  wp_erased_pure
  have hD2Bv := bv64_d2_shl1 hRem4Lt
  rw [hD2Bv]
  refine Entails.trans (by sep_perm : _ ⊢ L2 ∗ (P_lut ∗ L0 ∗ L1 ∗ L3 ∗ Urest ∗ S0 ∗ S1 ∗ U2 ∗ U3 ∗ W)) ?_
  refine wp_load_e rfl rfl ?_
  wp_erased_pure
  refine Entails.trans (by sep_perm : _ ⊢ U2 ∗ (P_lut ∗ L0 ∗ L1 ∗ L2 ∗ L3 ∗ Urest ∗ S0 ∗ S1 ∗ U3 ∗ W)) ?_
  refine wp_store_u_e rfl hAddrS2 rfl rfl ?_
  refine wp_nil_e ?_
  wp_erased_term
  have hChk3 : (BitVec.ofNat 64 bufLen).ule
      (BitVec.ofNat 64 bufLen + (BitVec.ofNat 64 curOff - BitVec.ofNat 64 bufLen) - 1#64) = false := by
    simp only [BitVec.ule, decide_eq_false_iff_not]
    rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, hSub1, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  simp only [hChk3, Bool.false_eq_true, ↓reduceIte]
  -- Block 6: load L3, store S3, decide whether to loop
  wp_erased_enter
  wp_erased_pure
  refine Entails.trans (by sep_perm : _ ⊢ L3 ∗ (P_lut ∗ L0 ∗ L1 ∗ L2 ∗ Urest ∗ S0 ∗ S1 ∗ S2 ∗ U3 ∗ W)) ?_
  have hLoadL3 : lutAddr + BitVec.ofNat 64 (2 * d2) + 1#64 = lutAddr + BitVec.ofNat 64 (2 * d2 + 1) := by
    rw [BitVec.add_assoc, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, bv64_add_ofNat]
  refine wp_load_e hLoadL3 rfl ?_
  wp_erased_pure
  refine Entails.trans (by sep_perm : _ ⊢ U3 ∗ (P_lut ∗ L0 ∗ L1 ∗ L2 ∗ L3 ∗ Urest ∗ S0 ∗ S1 ∗ S2 ∗ W)) ?_
  refine wp_store_u_e rfl hAddrS3 rfl rfl ?_
  wp_erased_pure
  refine wp_nil_e ?_
  wp_erased_term
  let written' : List (BitVec 8) := fourDigitsAscii rem4 ++ written
  have hMerge4 : (S0 ∗ S1 ∗ S2 ∗ S3 ∗ W) = ptsTo (bufPtr + BitVec.ofNat 64 (curOff - 4)) .full written' := by
    have hc3 := ptsTo_cons_eq (addr := bufPtr + BitVec.ofNat 64 (curOff - 1)) (dq := .full)
      (b := digitAscii (d2 % 10)) (bs := written) (by omega)
    have hc2 := ptsTo_cons_eq (addr := bufPtr + BitVec.ofNat 64 (curOff - 2)) (dq := .full)
      (b := digitAscii (d2 / 10)) (bs := digitAscii (d2 % 10) :: written) (by simp; omega)
    have hc1 := ptsTo_cons_eq (addr := bufPtr + BitVec.ofNat 64 (curOff - 3)) (dq := .full)
      (b := digitAscii (d1 % 10)) (bs := digitAscii (d2 / 10) :: digitAscii (d2 % 10) :: written) (by simp; omega)
    have hc0 := ptsTo_cons_eq (addr := bufPtr + BitVec.ofNat 64 (curOff - 4)) (dq := .full)
      (b := digitAscii (d1 / 10)) (bs := digitAscii (d1 % 10) :: digitAscii (d2 / 10) :: digitAscii (d2 % 10) :: written) (by simp; omega)
    dsimp only [written', fourDigitsAscii, twoDigitsAscii, d1, d2, S0, S1, S2, S3, W]
    simp only [List.cons_append, List.nil_append]
    rw [hc0, ha01, hc1, ha12, hc2, ha23, hc3, ha34]
  refine Entails.trans (by sep_perm : _ ⊢ (P_lut ∗ Urest ∗ (S0 ∗ S1 ∗ S2 ∗ S3 ∗ W)) ∗ (L0 ∗ L1 ∗ L2 ∗ L3)) ?_
  rw [hMerge4]
  refine Entails.trans (sepConj_mono_right _ (affine_elim _)) ?_
  refine Entails.trans (Entails.of_eq (sepConj_emp _)) ?_
  have hInvStep := formatDecimalNat_ge_1000 hGe1000
  have hWLen' : written'.length = bufLen - (curOff - 4) := by
    simp [written', fourDigitsAscii_length]; omega
  rw [BitVec.zero_or]
  by_cases hLoop : 9999999 < curRem.toNat
  · have hGt : (0x98967f#64 : BitVec 64).ult curRem = true := by
      simp only [BitVec.ult, decide_eq_true_eq]; change 9999999 < curRem.toNat; omega
    simp only [hGt, ↓reduceIte]
    have hqGe1000 : 1000 ≤ q := by omega
    have hqNe0 : q ≠ 0 := by omega
    have hqLt : q < n := by omega
    have hInv' : formatDecimalNat q ++ written' = formatDecimalNat v.toNat := by
      rw [← hInv, hInvStep]; simp [q, rem4, hqNe0, written', List.append_assoc]
    have hDigLe' : (formatDecimalNat q).length ≤ curOff - 4 := by
      have hlen : (formatDecimalNat curRem.toNat).length = (formatDecimalNat q).length + 4 := by
        rw [hInvStep]; simp [q, hqNe0, fourDigitsAscii_length]
      omega
    have hdSub : (BitVec.ofNat 64 curOff - BitVec.ofNat 64 bufLen) - 4#64 =
        BitVec.ofNat 64 (curOff - 4) - BitVec.ofNat 64 bufLen := by
      rw [bv64_sub_right_comm, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, bv64_sub_ofNat h4Le (by omega)]
    have hm2Sub : (bufPtr + (BitVec.ofNat 64 curOff - BitVec.ofNat 64 bufLen) - 2#64) - 4#64 =
        bufPtr + (BitVec.ofNat 64 (curOff - 4) - BitVec.ofNat 64 bufLen) - 2#64 := by
      rw [bv64_ptr_step4, hdSub]
    rw [hdSub, hm2Sub]
    exact ih q hqLt (BitVec.ofNat 64 q) (by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega))
      (curOff - 4) written'
      (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hqGe1000)
      (by omega) hWLen'
      (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hDigLe')
      (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hInv')
  · have hNotGt : (0x98967f#64 : BitVec 64).ult curRem = false := by
      simp only [BitVec.ult, decide_eq_false_iff_not]; change ¬ (9999999 < curRem.toNat); omega
    simp only [hNotGt, Bool.false_eq_true, ↓reduceIte]
    have hqLt1000 : q < 1000 := by omega
    wp_erased_enter
    wp_erased_pure
    refine wp_nil_e ?_
    wp_erased_term
    have hOff' : BitVec.ofNat 64 bufLen + ((BitVec.ofNat 64 curOff - BitVec.ofNat 64 bufLen) - 4#64) =
        BitVec.ofNat 64 (curOff - 4) := by
      rw [bv64_add_sub_sub, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, bv64_sub_ofNat h4Le (by omega)]
    rw [hOff']
    by_cases hqGe10 : 10 ≤ q
    · have hGe10Bv : (0xa#64 : BitVec 64).ule (BitVec.ofNat 64 (curRem.toNat / 10000)) = true := by
        simp only [BitVec.ule, decide_eq_true_eq, BitVec.toNat_ofNat]
        change 10 ≤ (curRem.toNat / 10000) % 2 ^ 64; omega
      simp only [hGe10Bv, ↓reduceIte]
      have hqNe0 : q ≠ 0 := by omega
      have hInv' : formatDecimalNat q ++ written' = formatDecimalNat v.toNat := by
        rw [← hInv, hInvStep]; simp [q, rem4, hqNe0, written', List.append_assoc]
      have hDigLe' : (formatDecimalNat q).length ≤ curOff - 4 := by
        have hlen : (formatDecimalNat curRem.toNat).length = (formatDecimalNat q).length + 4 := by
          rw [hInvStep]; simp [q, hqNe0, fourDigitsAscii_length]
        omega
      exact block10_ok pl envCtx ab v bufPtr bufLen hBufLenLt v (BitVec.ofNat 64 q)
        (curOff - 4) written' hvNe
        (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hqGe10)
        (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hqLt1000)
        (by omega) hWLen'
        (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hDigLe')
        (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hInv')
    · have hNotGe10Bv : (0xa#64 : BitVec 64).ule (BitVec.ofNat 64 (curRem.toNat / 10000)) = false := by
        simp only [BitVec.ule, decide_eq_false_iff_not, BitVec.toNat_ofNat]
        change ¬ (10 ≤ (curRem.toNat / 10000) % 2 ^ 64); omega
      simp only [hNotGe10Bv, Bool.false_eq_true, ↓reduceIte]
      wp_erased_enter
      refine wp_nil_e ?_
      wp_erased_term
      refine block11_ok pl envCtx ab v bufPtr bufLen hBufLenLt v (BitVec.ofNat 64 q)
        (curOff - 4) written'
        (by rw [BitVec.toNat_ofNat]; omega) (by omega) hWLen' ?_
      by_cases hq0 : q = 0
      · right; left
        refine ⟨hvNe, by simp [hq0], ?_⟩
        rw [← hInv, hInvStep]; simp [q, rem4, hq0, written']
      · right; right
        have hlen : (formatDecimalNat curRem.toNat).length = (formatDecimalNat q).length + 4 := by
          rw [hInvStep]; simp [q, hq0, fourDigitsAscii_length]
        have hqPos := formatDecimalNat_length_pos q
        refine ⟨hvNe, by rw [BitVec.toNat_ofNat]; omega, by omega, ?_⟩
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        have hf := formatDecimalNat_lt_10 (d := q) (by omega)
        have : digitAscii q :: written' = formatDecimalNat q ++ written' := by rw [hf]; rfl
        rw [this, ← hInv, hInvStep]
        simp [q, rem4, hq0, written', List.append_assoc]

public section

/-- Atom-level proof of `fmtInnerU64SpecGen` for arbitrary `bufLen` satisfying
    `(formatDecimalNat v.toNat).length ≤ bufLen`. -/
theorem fmt_inner_u64_gen_atom_ok
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (v bufPtr : BitVec 64) (bufLen : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded rNvMsf_NtNtNtCs2kXltWtc1W_4core3fmt3num3impy10_fmt_innerAtom pl)
    (hlut : ctx ⊢ RODataAtomLoaded lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom pl) :
    AbiCallOk onExit
      (pl.atomAddr rNvMsf_NtNtNtCs2kXltWtc1W_4core3fmt3num3impy10_fmt_innerAtom.id)
      ctx (fmtInnerU64SpecGen v bufPtr bufLen) := by
  let lutAddr := pl.atomAddr lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203AtomId
  let envCtx : Arm64EnvCtx := {
    symAddr := fun _ => lutAddr
    calls := fun _ _ _ => False
    callsInd := fun _ _ _ => False
  }
  have hLower := fmtInnerU64_lower_l2 (onExit := onExit) pl ctx envCtx hcode rfl
  let digits := formatDecimalNat v.toNat
  let off := bufLen - digits.length
  let v4Spec : V4CallSpec SepProp := {
    cc := ccId_gpr 3 1
    pre := fun args =>
      ⌜args = [.int .w64 v, .int .w64 bufPtr, .int .w64 (BitVec.ofNat 64 bufLen)] ∧
        digits.length ≤ bufLen ∧ bufLen < 2 ^ 64 ∧ bufPtr.toNat + bufLen ≤ 2 ^ 64⌝ ∗
      RODataAtomLoaded lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom pl ∗
      ptsToUninit bufPtr bufLen
    post := fun _ rs =>
      ⌜rs = [.int .w64 (BitVec.ofNat 64 off)]⌝ ∗
      ptsToUninit bufPtr off ∗
      ptsTo (bufPtr + BitVec.ofNat 64 off) .full digits
  }
  refine abiCallOk_inject_ctx hlut ?_
  have hV4 := ProofLib.Arm64.V4.Bridges.abiCallOk_of_abiLowerSoundTermNoTpidr_noAllocas
    (spec := v4Spec) rfl hLower (fun args ab => ?_)
  · refine AbiCallOk.conseq (Nat.le_refl 16) (fun rb => ?_) (fun rb rb' => ?_) hV4
    · dsimp only [fmtInnerU64SpecGen, V4CallSpec.toAbiSpec, v4Spec]
      refine Entails.trans (by sep_perm : _ ⊢
        ⌜rb.x0 = v ∧ rb.x1 = bufPtr ∧ rb.x2 = BitVec.ofNat 64 bufLen ∧
          digits.length ≤ bufLen ∧ bufLen < 2 ^ 64 ∧ bufPtr.toNat + bufLen ≤ 2 ^ 64⌝ ∗
        (RODataAtomLoaded lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom pl ∗
          ptsToUninit bufPtr bufLen)) ?_
      refine pure_sepConj_elim_left fun ⟨hx0, hx1, hx2, hdl, hbl, hnw⟩ => ?_
      have hRead : readCallConvArgs cc3_1 rb = [Val.int .w64 v, Val.int .w64 bufPtr, Val.int .w64 (BitVec.ofNat 64 bufLen)] := by
        change [Val.int .w64 rb.x0, Val.int .w64 rb.x1, Val.int .w64 rb.x2] = _
        rw [hx0, hx1, hx2]
      exact pure_sep_intro ⟨hRead, hdl, hbl, hnw⟩ (Entails.refl _)
    · dsimp only [fmtInnerU64SpecGen, V4CallSpec.toAbiSpec, v4Spec]
      refine pure_sepConj_elim_left fun hEq => ?_
      change [Val.int .w64 rb'.x0] = [Val.int .w64 (BitVec.ofNat 64 off)] at hEq
      injection hEq with h0 _
      injection h0 with _ h0
      exact pure_sep_intro h0 (Entails.refl _)
  · dsimp only [v4Spec]
    refine pure_sepConj_elim_left fun ⟨hArgs, hDigLe, hBufLenLt, _⟩ => ?_
    subst hArgs
    -- Add empty `ptsTo (bufPtr + bufLen) .full []` to match our loop/epilogue state
    have hAddNil :
        (RODataAtomLoaded lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom pl ∗
          ptsToUninit bufPtr bufLen) ⊢
        (RODataAtomLoaded lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom pl ∗
          ptsToUninit bufPtr bufLen ∗
          ptsTo (bufPtr + BitVec.ofNat 64 bufLen) .full []) := by
      have hNil : (emp : SepProp) ⊢ ptsTo (bufPtr + BitVec.ofNat 64 bufLen) .full [] :=
        Entails.of_eq (ptsTo_nil _ _).symm
      refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) ?_
      refine Entails.trans (sepConj_mono_right _ hNil) ?_
      sep_perm
    refine Entails.trans hAddNil ?_
    -- Enter Block 0 (`wpFnTerm` -> `wpBlockTerm ... 0`): compares `v < 1000`
    dsimp only [wpFnTerm]
    wp_erased_enter
    wp_erased_pure
    refine wp_nil_e ?_
    wp_erased_term
    by_cases hvLt1000 : v.toNat < 1000
    · have hLtBv : v.ult 0x3e8#64 = true := by
        simp only [BitVec.ult, decide_eq_true_eq]; change v.toNat < 1000; omega
      simp only [hLtBv, ↓reduceIte]
      -- Block 9: compares `v < 10`
      wp_erased_enter
      wp_erased_pure
      refine wp_nil_e ?_
      wp_erased_term
      have hSym0 : arm64V4Arch.symAddr envCtx 0 = lutAddr := rfl
      by_cases hvLt10 : v.toNat < 10
      · have hLt10Bv : v.ult 0xa#64 = true := by
          simp only [BitVec.ult, decide_eq_true_eq]; change v.toNat < 10; omega
        simp only [hLt10Bv, ↓reduceIte]
        have hArgs11 :
            [Val.int .w64 v, Val.int .w64 bufPtr, Val.int .w64 (BitVec.ofNat 64 bufLen),
             Val.int .w64 (arm64V4Arch.symAddr envCtx 0),
             Val.int .w64 (0#64 ||| v)] =
            [Val.int .w64 v, Val.int .w64 bufPtr, Val.int .w64 (BitVec.ofNat 64 bufLen),
             Val.int .w64 lutAddr, Val.int .w64 v] := by
          rw [hSym0, BitVec.zero_or]
        rw [hArgs11]
        have h1Le : 1 ≤ bufLen := Nat.le_trans (formatDecimalNat_length_pos v.toNat) hDigLe
        refine block11_ok pl envCtx ab v bufPtr bufLen hBufLenLt v v bufLen []
          hvLt10 (Nat.le_refl _) (by simp) ?_
        by_cases hv0 : v = 0#64
        · left; exact ⟨hv0, hv0, hv0, rfl, h1Le⟩
        · right; right
          have hvPos : 1 ≤ v.toNat := by
            have hne : v.toNat ≠ 0 := fun h0 => hv0 (BitVec.eq_of_toNat_eq (by simpa using h0))
            omega
          exact ⟨hv0, hvPos, h1Le, (formatDecimalNat_lt_10 hvLt10).symm⟩
      · have hNotLt10Bv : v.ult 0xa#64 = false := by
          simp only [BitVec.ult, decide_eq_false_iff_not]; change ¬ (v.toNat < 10); omega
        simp only [hNotLt10Bv, Bool.false_eq_true, ↓reduceIte]
        have hArgs10 :
            [Val.int .w64 v, Val.int .w64 bufPtr, Val.int .w64 (BitVec.ofNat 64 bufLen),
             Val.int .w64 (arm64V4Arch.symAddr envCtx 0),
             Val.int .w64 (0#64 ||| v)] =
            [Val.int .w64 v, Val.int .w64 bufPtr, Val.int .w64 (BitVec.ofNat 64 bufLen),
             Val.int .w64 lutAddr, Val.int .w64 v] := by
          rw [hSym0, BitVec.zero_or]
        rw [hArgs10]
        have hvNe : v ≠ 0#64 := by
          intro h; rw [h] at hvLt10; exact hvLt10 (by decide)
        exact block10_ok pl envCtx ab v bufPtr bufLen hBufLenLt v v bufLen []
          hvNe (by omega) hvLt1000 (Nat.le_refl _) (by simp) hDigLe (by simp)
    · have hNotLtBv : v.ult 0x3e8#64 = false := by
        simp only [BitVec.ult, decide_eq_false_iff_not]; change ¬ (v.toNat < 1000); omega
      simp only [hNotLtBv, Bool.false_eq_true, ↓reduceIte]
      -- Block 1: initializes constants and jumps to Block 2
      wp_erased_enter
      wp_erased_pure
      refine wp_nil_e ?_
      wp_erased_term
      have hSym0 : arm64V4Arch.symAddr envCtx 0 = lutAddr := rfl
      have hvNe : v ≠ 0#64 := by
        intro h; rw [h] at hvLt1000; exact hvLt1000 (by decide)
      have hDelta0 : BitVec.ofNat 64 bufLen - BitVec.ofNat 64 bufLen = 0#64 := BitVec.sub_self _
      have hC1 : bvInsertBits 48 16 (bvInsertBits 32 16 (bvInsertBits 16 16 22859#64 14470#64) 50646#64) 13421#64 =
          0x346dc5d63886594b#64 := by decide +kernel
      have hC2 : BitVec.setWidth 64 (bvInsertBits 16 16 38527#32 152#32) = 0x98967f#64 := by decide +kernel
      have hB2 := block2_loop_ok (onExit := onExit) pl envCtx ab v bufPtr bufLen hBufLenLt hvNe
        v bufLen [] (by omega) (Nat.le_refl _) (by simp) hDigLe (by simp)
      have hBuf0 : bufPtr + 0#64 = bufPtr := BitVec.add_zero bufPtr
      simpa [hSym0, hDelta0, hBuf0, hC1, hC2, BitVec.zero_or] using hB2

/-- Symbol-level proof of `fmtInnerU64SpecGen` for `_RNvMsf_NtNtNtCs2kXltWtc1W_4core3fmt3num3impy10__fmt_inner`. -/
theorem fmt_inner_u64_gen_sym_ok
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (v bufPtr : BitVec 64) (bufLen : Nat)
    (hsym : pl.symAddr "_RNvMsf_NtNtNtCs2kXltWtc1W_4core3fmt3num3impy10__fmt_inner" =
      pl.atomAddr rNvMsf_NtNtNtCs2kXltWtc1W_4core3fmt3num3impy10_fmt_innerAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded rNvMsf_NtNtNtCs2kXltWtc1W_4core3fmt3num3impy10_fmt_innerAtom pl)
    (hlut : ctx ⊢ RODataAtomLoaded lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom pl) :
    AbiCallOk onExit
      (pl.symAddr "_RNvMsf_NtNtNtCs2kXltWtc1W_4core3fmt3num3impy10__fmt_inner")
      ctx (fmtInnerU64SpecGen v bufPtr bufLen) := by
  rw [hsym]
  exact fmt_inner_u64_gen_atom_ok onExit pl ctx v bufPtr bufLen hcode hlut

end

end VerifiedLibraries.RustStd
