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
import VerifiedLibraries.RustStd.Proofs.Pure.Decimal
import ProofLib.Arm64.V4.Upper
import ProofLib.Core.V4.Tactics
import VerifiedLibraries.RustStd.Proofs.ShallowHelpers
import VerifiedLibraries.RustStd.Proofs.Fmt.DisplayU32V4

/-!
# `<u32 as core::fmt::Display>::fmt` (`VerifiedLibraries.RustStd.Proofs.Fmt.DisplayU32`)

Verifies `rNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmtAtom`
(`@[fn_spec "_RNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmt"]`) via ProofLib V4
Shallow: loads `*valPtr : u32`, formats its decimal representation into the 10-byte stack scratch
buffer using the 200-byte lookup table `lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom`, and
delegates to `core::fmt::Formatter::pad_integral` on the unpadded non-negative fast path.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink

/-- AAPCS64 contract for `<u32 as core::fmt::Display>::fmt` on an unpadded `Formatter`
    (`SIGN_PLUS` bit 21 = 0, `ALTERNATE` bit 23 = 0, `width = 0#16`). -/
@[expose] def displayU32Spec {onExit : ProcessOutcome → Prop} {ctx : SepProp} {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ)
    (valPtr : BitVec 64) (vdq : Dfrac) (v : BitVec 32)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (prec : BitVec 16)
    (s : σ) : AbiSpec where
  stackNeed := 32 + Nat.max 160 vt.stackNeed
  pre := fun rb =>
    ⌜rb.x0 = valPtr ∧
      rb.x1 = fmtPtr ∧
      valPtr.toNat % 4 = 0 ∧
      fmtPtr.toNat % 8 = 0 ∧
      fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧
      flags &&& 0x200000#32 = 0#32 ∧
      flags &&& 0x800000#32 = 0#32⌝ ∗
    ptsToU32 valPtr vdq v ∗
    ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
    vt.recv dataPtr s false
  post := fun _ rb' =>
    ptsToU32 valPtr vdq v ∗
    ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
    ∃ₛ failed : Bool, ∃ₛ s' : σ,
      ⌜vt.onWrite s (formatDecimalNat v.toNat) s' failed ∧
        rb'.x0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
      vt.recv dataPtr s' failed

#derive_abi_frames displayU32Spec

/-! ## Shallow LUT Memory & Pure Arithmetic Helpers -/

open ProofLib.V4 ProofLib.V4.Tactics ProofLib.V4.Shallow ProofLib.Arm64.V4
  ProofLib.Arm64.V4.Bridges

private abbrev dispU32Atom : CodeAtom :=
  rNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmtAtom

private abbrev decLutAtom : ObjDataAtom :=
  lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom

private theorem lut_atom_bytes_eq : decLutAtom.bytes = Pure.decDigitsLut := by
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

private theorem decLutMem_loadVal_w8_odd (pl : LinkPlacement) {k : Nat} (hk : k < 100) :
    (decLutMem pl).loadVal .w8 ⟨0, 2 * k + 1, 1⟩ = .int .w8 (Pure.digitAscii (k % 10)) := by
  refine loadVal_w8_eq ?_
  have hlen : 2 * k + 1 < Pure.decDigitsLut.length := by rw [Pure.decDigitsLut_length]; omega
  simp only [decLutMem, memStateSingleImmut, memStateOfEntries, MemState.readSlice,
    List.getElem?_cons_zero]
  apply List.ext_getElem
  · simp [Pure.decDigitsLut_length]; omega
  · intro i _ h2
    have hi : i = 0 := by simp at h2; omega
    subst hi
    have hodd := Pure.decDigitsLut_odd hk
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

private theorem truncate32_ofNat64 (n : Nat) :
    BitVec.truncate 32 (BitVec.ofNat 64 n) = BitVec.ofNat 32 n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  rw [Nat.mod_mod_of_dvd _ (by decide : 2 ^ 32 ∣ 2 ^ 64)]

private theorem zext64_ofNat32 {n : Nat} (hn : n < 2 ^ 32) :
    BitVec.zeroExtend 64 (BitVec.ofNat 32 n) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by omega)]

private theorem div_10000_magic_u32 {n : Nat} (hn : n < 2 ^ 32) :
    (n * 0xd1b71759) / 2 ^ 45 = n / 10000 := by
  have hq : n / 10000 < 429497 := by omega
  have hr : n % 10000 < 10000 := Nat.mod_lt n (by decide)
  have hdecomp : n = 10000 * (n / 10000) + n % 10000 := (Nat.div_add_mod n 10000).symm
  have hmul : n * 0xd1b71759 =
      (n / 10000) * 2 ^ 45 + (1168 * (n / 10000) + (n % 10000) * 0xd1b71759) := by
    have hconst : 10000 * 0xd1b71759 = 2 ^ 45 + 1168 := by decide
    calc
      n * 0xd1b71759 = (10000 * (n / 10000) + n % 10000) * 0xd1b71759 := by rw [← hdecomp]
      _ = (n / 10000) * (10000 * 0xd1b71759) + (n % 10000) * 0xd1b71759 := by
        rw [Nat.add_mul, Nat.mul_comm 10000, Nat.mul_assoc]
      _ = (n / 10000) * (2 ^ 45 + 1168) + (n % 10000) * 0xd1b71759 := by rw [hconst]
      _ = (n / 10000) * 2 ^ 45 + (1168 * (n / 10000) + (n % 10000) * 0xd1b71759) := by
        rw [Nat.mul_add, Nat.add_assoc, Nat.mul_comm (n / 10000) 1168]
  have hrem_lt : 1168 * (n / 10000) + (n % 10000) * 0xd1b71759 < 2 ^ 45 := by omega
  rw [hmul, Nat.add_comm, Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt hrem_lt,
    Nat.zero_add]

private theorem umull_lsr45_div10000 {n : Nat} (hn : n < 2 ^ 32) :
    (BitVec.ofNat 64 n * 0xd1b71759#64) >>> 45 = BitVec.ofNat 64 (n / 10000) := by
  apply BitVec.eq_of_toNat_eq
  have hp64 : (2 ^ 64 : Nat) = 18446744073709551616 := rfl
  have hm : (0xd1b71759#64 : BitVec 64).toNat = 0xd1b71759 := rfl
  have hprod_lt : n * 0xd1b71759 < 2 ^ 64 := by omega
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_mul, BitVec.toNat_ofNat, hm, BitVec.toNat_ofNat,
    hp64, Nat.mod_eq_of_lt (show n < 18446744073709551616 by omega),
    Nat.mod_eq_of_lt hprod_lt,
    Nat.mod_eq_of_lt (show n / 10000 < 18446744073709551616 by omega),
    Nat.shiftRight_eq_div_pow]
  exact div_10000_magic_u32 hn

private theorem div100_chain_w32 {r : Nat} (hr : r < 10000) :
    (((BitVec.ofNat 32 r >>> 2) &&& 0x3fff#32) * 5243#32) >>> 17 =
      BitVec.ofNat 32 (r / 100) := by
  have hdiv_toNat : (BitVec.ofNat 32 r >>> 2).toNat = r / 4 := by
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
      show (2 ^ 32 : Nat) = 4294967296 by rfl,
      Nat.mod_eq_of_lt (by omega : r < 4294967296), Nat.shiftRight_eq_div_pow]
  have hand_eq : (BitVec.ofNat 32 r >>> 2) &&& 0x3fff#32 = BitVec.ofNat 32 (r / 4) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, hdiv_toNat,
      show (0x3fff#32 : BitVec 32).toNat = 2 ^ 14 - 1 by rfl,
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega : r / 4 < 2 ^ 14),
      BitVec.toNat_ofNat, show (2 ^ 32 : Nat) = 4294967296 by rfl,
      Nat.mod_eq_of_lt (by omega : r / 4 < 4294967296)]
  rw [hand_eq]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_mul,
    show (5243#32 : BitVec 32).toNat = 5243 by rfl,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    show (2 ^ 32 : Nat) = 4294967296 by rfl,
    Nat.mod_eq_of_lt (by omega : r / 4 < 4294967296),
    Nat.mod_eq_of_lt (by omega : (r / 4) * 5243 < 4294967296),
    Nat.mod_eq_of_lt (by omega : r / 100 < 4294967296),
    Nat.shiftRight_eq_div_pow]
  have h5243 : (r / 4) * 5243 / 131072 = r / 100 := by omega
  exact h5243

private theorem mod10000_msub_w32 (n : Nat) :
    BitVec.ofNat 32 n - BitVec.ofNat 32 (n / 10000) * 10000#32 = BitVec.ofNat 32 (n % 10000) := by
  have h1 : BitVec.ofNat 32 n = BitVec.ofNat 32 (n / 10000) * 10000#32 + BitVec.ofNat 32 (n % 10000) := by
    rw [show (10000#32 : BitVec 32) = BitVec.ofNat 32 10000 from rfl,
      ← BitVec.ofNat_mul, ← BitVec.ofNat_add, Nat.mul_comm, Nat.div_add_mod]
  rw [h1, BitVec.add_comm, BitVec.add_sub_cancel]

private theorem mod100_msub_w32 (r : Nat) :
    BitVec.ofNat 32 r - BitVec.ofNat 32 (r / 100) * 100#32 = BitVec.ofNat 32 (r % 100) := by
  have h1 : BitVec.ofNat 32 r = BitVec.ofNat 32 (r / 100) * 100#32 + BitVec.ofNat 32 (r % 100) := by
    rw [show (100#32 : BitVec 32) = BitVec.ofNat 32 100 from rfl,
      ← BitVec.ofNat_mul, ← BitVec.ofNat_add, Nat.mul_comm, Nat.div_add_mod]
  rw [h1, BitVec.add_comm, BitVec.add_sub_cancel]

private theorem bv64_sub_ofNat {a b : Nat} (hle : b ≤ a) (_ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  have h : BitVec.ofNat 64 (a - b) + BitVec.ofNat 64 b = BitVec.ofNat 64 a := by
    rw [← BitVec.ofNat_add, Nat.sub_add_cancel hle]
  rw [← h, BitVec.add_sub_cancel]

private theorem bv64_and_ffff_small {k : Nat} (hk : k < 100) :
    BitVec.ofNat 64 k &&& 0xffff#64 = BitVec.ofNat 64 k := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat,
    show (0xffff#64 : BitVec 64).toNat = 2 ^ 16 - 1 by rfl,
    Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
    Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_eq_of_lt (by omega : k < 2 ^ 16)]

private theorem shl1_ofNat64 {k : Nat} (hk : k < 100) :
    BitVec.ofNat 64 k <<< 1 = BitVec.ofNat 64 (2 * k) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 2 * k < 2 ^ 64),
    Nat.shiftLeft_eq]
  omega

private theorem digit_mask_shl1 {d : Nat} (hd : d < 10) :
    BitVec.zeroExtend 64 ((BitVec.ofNat 32 d &&& 0xf#32) <<< 1) =
      BitVec.ofNat 64 (2 * d) := by
  have hand : BitVec.ofNat 32 d &&& 0xf#32 = BitVec.ofNat 32 d := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_ofNat,
      show (0xf#32 : BitVec 32).toNat = 2 ^ 4 - 1 by rfl,
      Nat.mod_eq_of_lt (by omega : d < 2 ^ 32),
      Nat.and_two_pow_sub_one_eq_mod,
      Nat.mod_eq_of_lt (by omega : d < 2 ^ 4)]
  rw [hand]
  have hshl : BitVec.ofNat 32 d <<< 1 = BitVec.ofNat 32 (2 * d) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : d < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : 2 * d < 2 ^ 32), Nat.shiftLeft_eq]
    omega
  rw [hshl]
  exact zext64_ofNat32 (by omega)

private theorem bv64_add_ofNat_step (base : BitVec 64) {a b : Nat} (_hab : a + b < 2 ^ 64) :
    (base + BitVec.ofNat 64 a) + BitVec.ofNat 64 b = base + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem bv64_loop_slot6 (buf : BitVec 64) {pos : Nat} (h4 : 4 ≤ pos) (h10 : pos ≤ 10) :
    (buf + (BitVec.ofNat 64 pos - 10#64)) + 6#64 = buf + BitVec.ofNat 64 (pos - 4) := by
  have h : (BitVec.ofNat 64 pos - 10#64) + 6#64 = BitVec.ofNat 64 (pos - 4) := by
    have h10' : (10#64 : BitVec 64) = 4#64 + 6#64 := rfl
    rw [h10', ← BitVec.sub_sub, BitVec.sub_add_cancel]
    exact bv64_sub_ofNat h4 (by omega)
  rw [BitVec.add_assoc, h]

private theorem bv64_loop_slot8 (buf : BitVec 64) {pos : Nat} (h4 : 4 ≤ pos) (h10 : pos ≤ 10) :
    (buf + (BitVec.ofNat 64 pos - 10#64)) + 8#64 = buf + BitVec.ofNat 64 (pos - 2) := by
  have h : (BitVec.ofNat 64 pos - 10#64) + 8#64 = BitVec.ofNat 64 (pos - 2) := by
    have h10' : (10#64 : BitVec 64) = 2#64 + 8#64 := rfl
    rw [h10', ← BitVec.sub_sub, BitVec.sub_add_cancel]
    exact bv64_sub_ofNat (by omega) (by omega)
  rw [BitVec.add_assoc, h]

private theorem bv64_sub10_sub4 {pos : Nat} (h4 : 4 ≤ pos) (h10 : pos ≤ 10) :
    (BitVec.ofNat 64 pos - 10#64) - 4#64 = BitVec.ofNat 64 (pos - 4) - 10#64 := by
  have h : BitVec.ofNat 64 (pos - 4) = BitVec.ofNat 64 pos - 4#64 :=
    (bv64_sub_ofNat h4 (by omega)).symm
  rw [h, BitVec.sub_sub, BitVec.sub_sub, BitVec.add_comm (10#64) (4#64)]

private theorem bv64_sub10_add10 (x : BitVec 64) : (x - 10#64) + 10#64 = x :=
  BitVec.sub_add_cancel x 10#64

private theorem alloca_tail_bound {base : BitVec 64} {N len : Nat}
    (hbnd : base.toNat + N ≤ 2 ^ 64) (hlen : len ≤ N) (hpos : 1 ≤ len) :
    (base + BitVec.ofNat 64 (N - len)).toNat + len ≤ 2 ^ 64 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : N - len < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : base.toNat + (N - len) < 2 ^ 64)]
  omega

private theorem formatDecimalNat_twoDigits {n : Nat} (hn : 10 ≤ n) :
    formatDecimalNat n =
      (if n / 100 = 0 then [] else formatDecimalNat (n / 100)) ++ Pure.twoDigitsAscii (n % 100) := by
  have h1 := Pure.formatDecimalNat_ge_10 hn
  rw [h1]
  unfold Pure.twoDigitsAscii
  have hm1 : (n % 100) / 10 = (n / 10) % 10 := by omega
  have hm2 : (n % 100) % 10 = n % 10 := by omega
  rw [hm1, hm2]
  by_cases h100 : n / 100 = 0
  · simp only [h100, ↓reduceIte, List.nil_append]
    have hlt10 : n / 10 < 10 := by omega
    rw [Pure.formatDecimalNat_lt_10 hlt10, Nat.mod_eq_of_lt hlt10]; rfl
  · simp only [h100, ↓reduceIte]
    have hge10 : 10 ≤ n / 10 := by omega
    rw [Pure.formatDecimalNat_ge_10 hge10, show (n / 10) / 10 = n / 100 by omega]
    simp only [List.append_assoc, List.cons_append, List.nil_append]

private theorem formatDecimalNat_u32_length {n : Nat} (hn : n < 2 ^ 32) :
    1 ≤ (formatDecimalNat n).length ∧ (formatDecimalNat n).length ≤ 10 := by
  have hle : ∀ (k m : Nat), m < 10 ^ k → 1 ≤ k → (formatDecimalNat m).length ≤ k := by
    intro k
    induction k with
    | zero => intro _ _ h; omega
    | succ k ih =>
      intro m hlt _
      by_cases h10 : m < 10
      · rw [Pure.formatDecimalNat_lt_10 h10]; simp
      · have hge : 10 ≤ m := by omega
        rw [Pure.formatDecimalNat_ge_10 hge]
        simp only [List.length_append, List.length_cons, List.length_nil]
        cases k with
        | zero => simp at hlt; omega
        | succ k' =>
          have hpow : 10 ^ (k' + 2) = 10 ^ (k' + 1) * 10 := Nat.pow_succ 10 (k' + 1)
          have hq : m / 10 < 10 ^ (k' + 1) := by omega
          have := ih (m / 10) hq (by omega)
          omega
  refine ⟨(Pure.formatDecimalNat_u64_length (by omega : n < 2 ^ 64)).1,
    hle 10 n (by change n < 10000000000; omega) (by decide)⟩

private theorem ptsTo_merge_suffix (base : BitVec 64) {off : Nat} (bs1 bs2 : List (BitVec 8))
    (h : bs1.length + bs2.length ≤ 2 ^ 64) :
    (ptsTo (base + BitVec.ofNat 64 off) .full bs1 ∗
      ptsTo (base + BitVec.ofNat 64 (off + bs1.length)) .full bs2) =
      ptsTo (base + BitVec.ofNat 64 off) .full (bs1 ++ bs2) := by
  rw [ptsTo_append h, BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem ptsToUninit_split_tail (base : BitVec 64) {pos k : Nat}
    (hk : k ≤ pos) (hpos : pos ≤ 10) :
    ptsToUninit base pos =
      (ptsToUninit base (pos - k) ∗ ptsToUninit (base + BitVec.ofNat 64 (pos - k)) k) := by
  conv => lhs; rw [show pos = (pos - k) + k by omega]
  exact ptsToUninit_add (by omega)

private theorem ptsToUninit_split_four2 (base : BitVec 64) {pos : Nat}
    (h4 : 4 ≤ pos) (h10 : pos ≤ 10) :
    ptsToUninit base pos =
      (ptsToUninit base (pos - 4) ∗
       ptsToUninit (base + BitVec.ofNat 64 (pos - 4)) 2 ∗
       ptsToUninit (base + BitVec.ofNat 64 (pos - 2)) 2) := by
  have h1 := ptsToUninit_split_tail base (pos := pos) (k := 2) (by omega) h10
  have h2 := ptsToUninit_split_tail base (pos := pos - 2) (k := 2) (by omega) (by omega)
  rw [show pos - 2 - 2 = pos - 4 by omega] at h2
  rw [h1, h2, sepConj_assoc]

/-! ## Modular Shallow V4 Block WP Proofs (`displayU32_l2`) -/

private abbrev padCallV4Spec {onExit : ProcessOutcome → Prop} {ctx : SepProp} {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (prec : BitVec 16)
    (digitsPtr : BitVec 64) (digits : List (BitVec 8)) (s : σ) : V4CallSpec SepProp where
  cc := ccId_gpr 6 1
  pre := fun args =>
    ⌜args = [.int .w64 fmtPtr, .int .w64 1#64, .int .w64 1#64, .int .w64 0#64,
        .int .w64 digitsPtr, .int .w64 (BitVec.ofNat 64 digits.length)] ∧
      fmtPtr.toNat % 8 = 0 ∧ fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧
      digitsPtr.toNat + digits.length ≤ 2 ^ 64 ∧
      flags &&& 0x200000#32 = 0#32 ∧ flags &&& 0x800000#32 = 0#32⌝ ∗
    ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
    ptsTo digitsPtr .full digits ∗
    vt.recv dataPtr s false
  post := fun _ rets =>
    ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
    ptsTo digitsPtr .full digits ∗
    ∃ₛ r0 : BitVec 64, ∃ₛ failed : Bool, ∃ₛ s' : σ,
      ⌜rets = [.int .w64 r0] ∧
        vt.onWrite s digits s' failed ∧
        r0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
      vt.recv dataPtr s' failed

private abbrev dispU32RetPost {onExit : ProcessOutcome → Prop} {ctx : SepProp} {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ)
    (valPtr : BitVec 64) (vdq : Dfrac) (v : BitVec 32)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (prec : BitVec 16)
    (s : σ) (ab : AllocaId → BitVec 64) : List Val → SepProp :=
  fun rets =>
    |==> (allocaRes displayU32_l2.allocas ab ∗
      (ptsToU32 valPtr vdq v ∗
       ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
       ∃ₛ r0 : BitVec 64, ∃ₛ failed : Bool, ∃ₛ s' : σ,
         ⌜rets = [.int .w64 r0] ∧
           vt.onWrite s (formatDecimalNat v.toNat) s' failed ∧
           r0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
         vt.recv dataPtr s' failed))

private theorem displayU32_blk10_ok {onExit : ProcessOutcome → Prop} {ctx : SepProp} {σ : Type}
    {envCtx : Arm64EnvCtx} {ab : AllocaId → BitVec 64}
    (vt : FmtWriteVtable onExit ctx σ)
    (valPtr : BitVec 64) (vdq : Dfrac) (v : BitVec 32)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (prec : BitVec 16) (s : σ)
    (off : Nat) (hoff : off = 10 - (formatDecimalNat v.toNat).length)
    (hab_bnd : (ab 0).toNat + 10 ≤ 2 ^ 64)
    (hfmt_al : fmtPtr.toNat % 8 = 0) (hfmt_bnd : fmtPtr.toNat + 24 ≤ 2 ^ 64)
    (hf21 : flags &&& 0x200000#32 = 0#32) (hf23 : flags &&& 0x800000#32 = 0#32)
    (hCallPad : envCtx.calls 0 31
      (padCallV4Spec vt fmtPtr dataPtr fdq flags prec
        (ab 0 + BitVec.ofNat 64 off) (formatDecimalNat v.toNat) s)) :
    (ptsToU32 valPtr vdq v ∗
     ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
     vt.recv dataPtr s false ∗
     ptsToUninit (ab 0) off ∗
     ptsTo (ab 0 + BitVec.ofNat 64 off) .full (formatDecimalNat v.toNat)) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } displayU32_l2 ab
        (dispU32RetPost vt valPtr vdq v fmtPtr dataPtr fdq flags prec s ab)
        (dispU32RetPost vt valPtr vdq v fmtPtr dataPtr fdq flags prec s ab)
        (fun out _ => onExit out) 10
        [.int .w64 fmtPtr, .int .w64 (BitVec.ofNat 64 off)] := by
  have hlen := formatDecimalNat_u32_length v.isLt
  have hoff_le : off ≤ 10 := by omega
  have h10_sub : 10 - off = (formatDecimalNat v.toNat).length := by omega
  let world0 : WorldState SepProp :=
    { mem := memStateEmpty
      user := ptsToU32 valPtr vdq v ∗
        ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
        vt.recv dataPtr s false ∗
        ptsToUninit (ab 0) off ∗
        ptsTo (ab 0 + BitVec.ofNat 64 off) .full (formatDecimalNat v.toNat) }
  refine Entails.trans (Q := Shallow.interpWorld (L := arm64V4Arch.logic) shallowStateOfSep world0 ∗ emp)
    (by
      change _ ⊢ (emp ∗ (ptsToU32 valPtr vdq v ∗ _)) ∗ emp
      sep_perm) ?_
  wp_erased_steps
  let spec := padCallV4Spec vt fmtPtr dataPtr fdq flags prec
    (ab 0 + BitVec.ofNat 64 off) (formatDecimalNat v.toNat) s
  have hdig_bnd : (ab 0 + BitVec.ofNat 64 off).toNat + (formatDecimalNat v.toNat).length ≤ 2 ^ 64 := by
    rw [hoff]; exact alloca_tail_bound hab_bnd hlen.2 hlen.1
  refine wpOps_cons_call_world_sep_erased (stSpec := shallowStateOfSep) (world := world0)
    (spec := spec) (F' := ptsToU32 valPtr vdq v ∗ ptsToUninit (ab 0) off)
    hCallPad
    (by
      dsimp only [spec, padCallV4Spec]
      change (emp ∗ (ptsToU32 valPtr vdq v ∗
        ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
        vt.recv dataPtr s false ∗ ptsToUninit (ab 0) off ∗
        ptsTo (ab 0 + BitVec.ofNat 64 off) .full (formatDecimalNat v.toNat))) ∗ emp ⊢ _
      refine Entails.trans (Q := (ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
          ptsTo (ab 0 + BitVec.ofNat 64 off) .full (formatDecimalNat v.toNat) ∗
          vt.recv dataPtr s false) ∗
          (ptsToU32 valPtr vdq v ∗ ptsToUninit (ab 0) off)) (by sep_perm) ?_
      exact sepConj_mono_left _ (pure_sepConj_intro_left
        ⟨by
          simp only [BitVec.zero_or, bv64_sub_ofNat hoff_le (by decide), h10_sub]
          rfl,
         hfmt_al, hfmt_bnd, hdig_bnd, hf21, hf23⟩ (Entails.refl _)))
    fun retVals => ?_
  dsimp only [spec, padCallV4Spec]
  refine Entails.trans (Q := (∃ₛ r0 : BitVec 64, ∃ₛ failed : Bool, ∃ₛ s' : σ,
        ⌜retVals = [.int .w64 r0] ∧
          vt.onWrite s (formatDecimalNat v.toNat) s' failed ∧
          r0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
        vt.recv dataPtr s' failed) ∗
      (ptsToU32 valPtr vdq v ∗ ptsToUninit (ab 0) off ∗
       ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
       ptsTo (ab 0 + BitVec.ofNat 64 off) .full (formatDecimalNat v.toNat))) (by sep_perm) ?_
  refine Entails.trans (Entails.of_eq (sepExists_sepConj_left _ _)) (sepExists_elim fun r0 => ?_)
  refine Entails.trans (Entails.of_eq (sepExists_sepConj_left _ _)) (sepExists_elim fun failed => ?_)
  refine Entails.trans (Entails.of_eq (sepExists_sepConj_left _ _)) (sepExists_elim fun s' => ?_)
  refine Entails.trans (Q := ⌜retVals = [.int .w64 r0] ∧
        vt.onWrite s (formatDecimalNat v.toNat) s' failed ∧
        r0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
      (vt.recv dataPtr s' failed ∗ ptsToU32 valPtr vdq v ∗ ptsToUninit (ab 0) off ∗
       ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
       ptsTo (ab 0 + BitVec.ofNat 64 off) .full (formatDecimalNat v.toNat))) (by sep_perm) ?_
  refine pure_sepConj_elim_left fun ⟨hret, hwr, hr0⟩ => ?_
  subst hret
  wp_erased_steps
  dsimp only [dispU32RetPost]
  have hAll : allocaRes displayU32_l2.allocas ab =
      (⌜(ab 0).toNat + 10 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 10) := by
    dsimp only [allocaRes, allocaResAux, displayU32_l2]; rw [sepConj_emp]
  rw [hAll]
  have hreclaim : (ptsToUninit (ab 0) off ∗
      ptsTo (ab 0 + BitVec.ofNat 64 off) .full (formatDecimalNat v.toNat)) ⊢
      |==> ptsToUninit (ab 0) 10 := by
    refine Entails.trans (sepConj_mono_right _ (stackFrame_ptsTo_to_uninit_len rfl)) ?_
    refine Entails.trans (bupd_frame_l _ _) (bupd_mono ?_)
    have hadd := (ptsToUninit_add (addr := ab 0) (m := off)
      (n := (formatDecimalNat v.toNat).length) (by omega)).symm
    rw [show off + (formatDecimalNat v.toNat).length = 10 by omega] at hadd
    exact Entails.of_eq hadd
  refine Entails.trans (Q := (ptsToUninit (ab 0) off ∗
      ptsTo (ab 0 + BitVec.ofNat 64 off) .full (formatDecimalNat v.toNat)) ∗
      (ptsToU32 valPtr vdq v ∗
       ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
       vt.recv dataPtr s' failed)) (by sep_perm) ?_
  refine Entails.trans (sepConj_mono_left _ hreclaim) ?_
  refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
  rw [sepConj_assoc]
  refine pure_sepConj_intro_left hab_bnd ?_
  refine Entails.trans (Q := ptsToUninit (ab 0) 10 ∗
      (ptsToU32 valPtr vdq v ∗
       ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
       vt.recv dataPtr s' failed)) (by sep_perm) ?_
  refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
  refine Entails.trans ?_ (sepExists_intro _ r0)
  refine Entails.trans ?_ (sepExists_intro _ failed)
  refine Entails.trans ?_ (sepExists_intro _ s')
  exact pure_sepConj_intro_left ⟨rfl, hwr, hr0⟩ (Entails.refl _)

private theorem displayU32_blk9_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {σ : Type} {envCtx : Arm64EnvCtx} {ab : AllocaId → BitVec 64}
    (vt : FmtWriteVtable onExit ctx σ)
    (valPtr : BitVec 64) (vdq : Dfrac) (v : BitVec 32)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (prec : BitVec 16) (s : σ)
    (n pos : Nat) (suffixBs : List (BitVec 8))
    (h1 : 1 ≤ pos) (h10 : pos ≤ 10) (hn : n < 10)
    (hfmt : Pure.digitAscii n :: suffixBs = formatDecimalNat v.toNat)
    (hsum : pos + suffixBs.length = 10)
    (hlut_nw : (pl.atomAddr decLutAtom.id).toNat + 200 ≤ 2 ^ 64)
    (hab_bnd : (ab 0).toNat + 10 ≤ 2 ^ 64)
    (hfmt_al : fmtPtr.toNat % 8 = 0) (hfmt_bnd : fmtPtr.toNat + 24 ≤ 2 ^ 64)
    (hf21 : flags &&& 0x200000#32 = 0#32) (hf23 : flags &&& 0x800000#32 = 0#32)
    (hCallPad : envCtx.calls 0 31
      (padCallV4Spec vt fmtPtr dataPtr fdq flags prec
        (ab 0 + BitVec.ofNat 64 (10 - (formatDecimalNat v.toNat).length))
        (formatDecimalNat v.toNat) s)) :
    (ptsTo (pl.atomAddr decLutAtom.id) .discarded Pure.decDigitsLut ∗
     ptsToU32 valPtr vdq v ∗
     ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
     vt.recv dataPtr s false ∗
     ptsToUninit (ab 0) pos ∗
     ptsTo (ab 0 + BitVec.ofNat 64 pos) .full suffixBs) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } displayU32_l2 ab
        (dispU32RetPost vt valPtr vdq v fmtPtr dataPtr fdq flags prec s ab)
        (dispU32RetPost vt valPtr vdq v fmtPtr dataPtr fdq flags prec s ab)
        (fun out _ => onExit out) 9
        [.int .w64 fmtPtr, .int .w64 (pl.atomAddr decLutAtom.id),
         .int .w64 (BitVec.ofNat 64 pos), .int .w64 (BitVec.ofNat 64 n)] := by
  let world0 : WorldState SepProp :=
    { mem := decLutMem pl
      user := ptsToU32 valPtr vdq v ∗
        ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
        vt.recv dataPtr s false ∗
        ptsToUninit (ab 0) pos ∗
        ptsTo (ab 0 + BitVec.ofNat 64 pos) .full suffixBs }
  refine Entails.trans (Q := Shallow.interpWorld (L := arm64V4Arch.logic) shallowStateOfSep world0 ∗ emp)
    (by
      change _ ⊢ ((ptsTo (pl.atomAddr decLutAtom.id) .discarded Pure.decDigitsLut ∗ emp) ∗
        (ptsToU32 valPtr vdq v ∗ _)) ∗ emp
      sep_perm) ?_
  wp_erased_steps
  refine wpOps_cons_load_world_off_erased (stSpec := shallowStateOfSep) (world := world0)
    (oid := 0) (off := 2 * n + 1) rfl hlut_nw (decLutMem_wellSized pl)
    (by
      change (pl.atomAddr decLutAtom.id +
        BitVec.zeroExtend 64 ((BitVec.truncate 32 (BitVec.ofNat 64 n) &&& 15#32) <<< 1)) + 1#64 =
        pl.atomAddr decLutAtom.id + BitVec.ofNat 64 (2 * n + 1)
      rw [truncate32_ofNat64, digit_mask_shl1 hn]
      exact bv64_add_ofNat_step _ (a := 2 * n) (b := 1) (by omega))
    (by change 2 * n + 1 + 1 ≤ 200; omega) ?_
  rw [decLutMem_loadVal_w8_odd pl (by omega : n < 100), Nat.mod_eq_of_lt hn]
  wp_erased_steps
  have hsplit := ptsToUninit_split_tail (ab 0) (pos := pos) (k := 1) h1 h10
  refine Entails.trans (Q := ptsToUninit (ab 0 + BitVec.ofNat 64 (pos - 1)) 1 ∗
      (ptsToU32 valPtr vdq v ∗
       ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
       vt.recv dataPtr s false ∗
       ptsToUninit (ab 0) (pos - 1) ∗
       ptsTo (ab 0 + BitVec.ofNat 64 pos) .full suffixBs))
    (by
      change ((ptsTo (pl.atomAddr decLutAtom.id) .discarded Pure.decDigitsLut ∗ emp) ∗
        (ptsToU32 valPtr vdq v ∗ _)) ∗ emp ⊢ _
      rw [hsplit]
      refine Entails.trans (Q := (ptsToUninit (ab 0 + BitVec.ofNat 64 (pos - 1)) 1 ∗
        (ptsToU32 valPtr vdq v ∗
         ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
         vt.recv dataPtr s false ∗
         ptsToUninit (ab 0) (pos - 1) ∗
         ptsTo (ab 0 + BitVec.ofNat 64 pos) .full suffixBs)) ∗
        ptsTo (pl.atomAddr decLutAtom.id) .discarded Pure.decDigitsLut) (by sep_perm) ?_
      exact sepConj_elim_left _ _) ?_
  refine wpOps_store_uninit_arm64 (w := .w8) (a := ab 0 + BitVec.ofNat 64 (pos - 1)) ?_ ?_
  · change ab 0 + (BitVec.ofNat 64 pos - 1#64) = ab 0 + BitVec.ofNat 64 (pos - 1)
    rw [bv64_sub_ofNat h1 (by omega)]
  wp_erased_steps
  have hmerge := ptsTo_merge_suffix (ab 0) (off := pos - 1) [Pure.digitAscii n] suffixBs (by simp; omega)
  simp only [List.length_cons, List.length_nil, Nat.zero_add,
    show pos - 1 + 1 = pos by omega, List.cons_append, List.nil_append] at hmerge
  have hoff : pos - 1 = 10 - (formatDecimalNat v.toNat).length := by
    have hlen := congrArg List.length hfmt; simp at hlen; omega
  rw [bv64_sub_ofNat h1 (by omega)]
  refine Entails.trans ?_
    (displayU32_blk10_ok vt valPtr vdq v fmtPtr dataPtr fdq flags prec s (pos - 1) hoff
      hab_bnd hfmt_al hfmt_bnd hf21 hf23 (by rwa [hoff]))
  rw [← hfmt, ← hmerge]
  sep_perm

private theorem displayU32_blk7_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {σ : Type} {envCtx : Arm64EnvCtx} {ab : AllocaId → BitVec 64}
    (vt : FmtWriteVtable onExit ctx σ)
    (valPtr : BitVec 64) (vdq : Dfrac) (v : BitVec 32)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (prec : BitVec 16) (s : σ)
    (n pos : Nat) (suffixBs : List (BitVec 8))
    (h10 : pos ≤ 10) (hn : n < 10) (hsum : pos + suffixBs.length = 10)
    (hcases :
      (v = 0#32 ∧ n = 0 ∧ pos = 10 ∧ suffixBs = []) ∨
      (v ≠ 0#32 ∧ n = 0 ∧ suffixBs = formatDecimalNat v.toNat) ∨
      (v ≠ 0#32 ∧ 1 ≤ n ∧ Pure.digitAscii n :: suffixBs = formatDecimalNat v.toNat))
    (hlut_nw : (pl.atomAddr decLutAtom.id).toNat + 200 ≤ 2 ^ 64)
    (hab_bnd : (ab 0).toNat + 10 ≤ 2 ^ 64)
    (hfmt_al : fmtPtr.toNat % 8 = 0) (hfmt_bnd : fmtPtr.toNat + 24 ≤ 2 ^ 64)
    (hf21 : flags &&& 0x200000#32 = 0#32) (hf23 : flags &&& 0x800000#32 = 0#32)
    (hCallPad : envCtx.calls 0 31
      (padCallV4Spec vt fmtPtr dataPtr fdq flags prec
        (ab 0 + BitVec.ofNat 64 (10 - (formatDecimalNat v.toNat).length))
        (formatDecimalNat v.toNat) s)) :
    (ptsTo (pl.atomAddr decLutAtom.id) .discarded Pure.decDigitsLut ∗
     ptsToU32 valPtr vdq v ∗
     ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
     vt.recv dataPtr s false ∗
     ptsToUninit (ab 0) pos ∗
     ptsTo (ab 0 + BitVec.ofNat 64 pos) .full suffixBs) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } displayU32_l2 ab
        (dispU32RetPost vt valPtr vdq v fmtPtr dataPtr fdq flags prec s ab)
        (dispU32RetPost vt valPtr vdq v fmtPtr dataPtr fdq flags prec s ab)
        (fun out _ => onExit out) 7
        [.int .w64 fmtPtr, .int .w64 (pl.atomAddr decLutAtom.id),
         .int .w64 (v.zeroExtend 64), .int .w64 (BitVec.ofNat 64 pos),
         .int .w64 (BitVec.ofNat 64 n)] := by
  wp_erased_steps
  have htrv : BitVec.truncate 32 (v.zeroExtend 64) = v := by
    apply BitVec.eq_of_toNat_eq; simp
  rw [htrv]
  rcases hcases with ⟨rfl, rfl, rfl, rfl⟩ | ⟨hv_ne, rfl, hfmt⟩ | ⟨hv_ne, hn1, hfmt⟩
  · simp only [beq_self_eq_true, ↓reduceIte]
    exact displayU32_blk9_ok vt valPtr vdq 0#32 fmtPtr dataPtr fdq flags prec s 0 10 []
      (by omega) (by omega) (by omega) rfl rfl hlut_nw hab_bnd hfmt_al hfmt_bnd hf21 hf23 hCallPad
  · simp only [beq_false_of_ne hv_ne, Bool.false_eq_true, ↓reduceIte]
    -- Block 8
    wp_erased_steps
    rw [truncate32_ofNat64]
    simp only [beq_self_eq_true, ↓reduceIte]
    have hoff : pos = 10 - (formatDecimalNat v.toNat).length := by rw [← hfmt]; omega
    refine Entails.trans (sepConj_elim_right _ _) ?_
    rw [hfmt]
    exact displayU32_blk10_ok vt valPtr vdq v fmtPtr dataPtr fdq flags prec s pos hoff
      hab_bnd hfmt_al hfmt_bnd hf21 hf23 (by rwa [hoff])
  · simp only [beq_false_of_ne hv_ne, Bool.false_eq_true, ↓reduceIte]
    -- Block 8
    wp_erased_steps
    rw [truncate32_ofNat64]
    have hne : (BitVec.ofNat 32 n == 0#32) = false := by
      rw [beq_eq_false_iff_ne]; intro heq
      have ht := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 32),
        show (0#32 : BitVec 32).toNat = 0 from rfl] at ht
      omega
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    have h1 : 1 ≤ pos := by
      have hlen := congrArg List.length hfmt
      have hle := (formatDecimalNat_u32_length v.isLt).2
      simp at hlen; omega
    exact displayU32_blk9_ok vt valPtr vdq v fmtPtr dataPtr fdq flags prec s n pos suffixBs
      h1 h10 hn hfmt hsum hlut_nw hab_bnd hfmt_al hfmt_bnd hf21 hf23 hCallPad

private theorem displayU32_blk6_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {σ : Type} {envCtx : Arm64EnvCtx} {ab : AllocaId → BitVec 64}
    (vt : FmtWriteVtable onExit ctx σ)
    (valPtr : BitVec 64) (vdq : Dfrac) (v : BitVec 32)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (prec : BitVec 16) (s : σ)
    (n pos : Nat) (suffixBs : List (BitVec 8))
    (hn_lo : 10 ≤ n) (hn_hi : n < 1000) (h10 : pos ≤ 10)
    (hsum : pos + suffixBs.length = 10)
    (hfmt : formatDecimalNat n ++ suffixBs = formatDecimalNat v.toNat)
    (hlut_nw : (pl.atomAddr decLutAtom.id).toNat + 200 ≤ 2 ^ 64)
    (hab_bnd : (ab 0).toNat + 10 ≤ 2 ^ 64)
    (hfmt_al : fmtPtr.toNat % 8 = 0) (hfmt_bnd : fmtPtr.toNat + 24 ≤ 2 ^ 64)
    (hf21 : flags &&& 0x200000#32 = 0#32) (hf23 : flags &&& 0x800000#32 = 0#32)
    (hCallPad : envCtx.calls 0 31
      (padCallV4Spec vt fmtPtr dataPtr fdq flags prec
        (ab 0 + BitVec.ofNat 64 (10 - (formatDecimalNat v.toNat).length))
        (formatDecimalNat v.toNat) s)) :
    (ptsTo (pl.atomAddr decLutAtom.id) .discarded Pure.decDigitsLut ∗
     ptsToU32 valPtr vdq v ∗
     ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
     vt.recv dataPtr s false ∗
     ptsToUninit (ab 0) pos ∗
     ptsTo (ab 0 + BitVec.ofNat 64 pos) .full suffixBs) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } displayU32_l2 ab
        (dispU32RetPost vt valPtr vdq v fmtPtr dataPtr fdq flags prec s ab)
        (dispU32RetPost vt valPtr vdq v fmtPtr dataPtr fdq flags prec s ab)
        (fun out _ => onExit out) 6
        [.int .w64 fmtPtr, .int .w64 (pl.atomAddr decLutAtom.id),
         .int .w64 (v.zeroExtend 64), .int .w64 (BitVec.ofNat 64 pos),
         .int .w64 (BitVec.ofNat 64 n)] := by
  have h2 : 2 ≤ pos := by
    have hlen := congrArg List.length hfmt
    have hle := (formatDecimalNat_u32_length v.isLt).2
    have hfn := formatDecimalNat_twoDigits hn_lo
    have hge2 : 2 ≤ (formatDecimalNat n).length := by
      rw [hfn]; simp only [List.length_append, Pure.twoDigitsAscii_length]; omega
    simp only [List.length_append] at hlen; omega
  let world0 : WorldState SepProp :=
    { mem := decLutMem pl
      user := ptsToU32 valPtr vdq v ∗
        ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
        vt.recv dataPtr s false ∗
        ptsToUninit (ab 0) pos ∗
        ptsTo (ab 0 + BitVec.ofNat 64 pos) .full suffixBs }
  refine Entails.trans (Q := Shallow.interpWorld (L := arm64V4Arch.logic) shallowStateOfSep world0 ∗ emp)
    (by
      change _ ⊢ ((ptsTo (pl.atomAddr decLutAtom.id) .discarded Pure.decDigitsLut ∗ emp) ∗
        (ptsToU32 valPtr vdq v ∗ _)) ∗ emp
      sep_perm) ?_
  wp_erased_steps
  have hq32 : (((BitVec.truncate 32 (BitVec.ofNat 64 n) >>> 2) &&& 0x3fff#32) * 5243#32) >>> 17 =
      BitVec.ofNat 32 (n / 100) := by
    rw [truncate32_ofNat64]; exact div100_chain_w32 (by omega)
  have hrem32 : BitVec.truncate 32 (BitVec.ofNat 64 n) - BitVec.ofNat 32 (n / 100) * 100#32 =
      BitVec.ofNat 32 (n % 100) := by
    rw [truncate32_ofNat64]; exact mod100_msub_w32 n
  have hrem64 : BitVec.zeroExtend 64 (BitVec.ofNat 32 (n % 100)) = BitVec.ofNat 64 (n % 100) :=
    zext64_ofNat32 (by omega)
  have hmod_lt : n % 100 < 100 := Nat.mod_lt n (by decide)
  rw [hq32, hrem32, hrem64, bv64_and_ffff_small hmod_lt, shl1_ofNat64 hmod_lt,
      bv64_sub_ofNat h2 (by omega)]
  refine wpOps_cons_load_world_off_erased (stSpec := shallowStateOfSep) (world := world0)
    (oid := 0) (off := 2 * (n % 100)) rfl hlut_nw (decLutMem_wellSized pl)
    (by simp) (by change 2 * (n % 100) + 2 ≤ 200; omega) ?_
  rw [decLutMem_loadVal_w16 pl hmod_lt]
  wp_erased_steps
  have hsplit := ptsToUninit_split_tail (ab 0) (pos := pos) (k := 2) h2 h10
  refine Entails.trans (Q := ptsToUninit (ab 0 + BitVec.ofNat 64 (pos - 2)) 2 ∗
      (ptsTo (pl.atomAddr decLutAtom.id) .discarded Pure.decDigitsLut ∗ ptsToU32 valPtr vdq v ∗
       ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
       vt.recv dataPtr s false ∗ ptsToUninit (ab 0) (pos - 2) ∗
       ptsTo (ab 0 + BitVec.ofNat 64 pos) .full suffixBs))
    (by
      change ((ptsTo (pl.atomAddr decLutAtom.id) .discarded Pure.decDigitsLut ∗ emp) ∗
        (ptsToU32 valPtr vdq v ∗ _)) ∗ emp ⊢ _
      rw [hsplit]; sep_perm) ?_
  refine wpOps_store_uninit_arm64 (w := .w16) (a := ab 0 + BitVec.ofNat 64 (pos - 2)) ?_ ?_
  · rfl
  wp_erased_steps
  have henc : Val.encodeLE .w16 (Val.decodeLE .w16 (Pure.twoDigitsAscii (n % 100))) =
      Pure.twoDigitsAscii (n % 100) := Val.encodeLE_decodeLE .w16 (by simp [Pure.twoDigitsAscii])
  have hmerge := ptsTo_merge_suffix (ab 0) (off := pos - 2) (Pure.twoDigitsAscii (n % 100)) suffixBs
    (by simp [Pure.twoDigitsAscii_length]; omega)
  rw [show (pos - 2) + (Pure.twoDigitsAscii (n % 100)).length = pos by
      simp [Pure.twoDigitsAscii_length]; omega] at hmerge
  have hv_ne : v ≠ 0#32 := by
    intro h0; subst h0
    have hlen := congrArg List.length hfmt
    have hfn := formatDecimalNat_twoDigits hn_lo
    rw [hfn, Pure.formatDecimalNat_lt_10 (show (0#32 : BitVec 32).toNat < 10 by decide)] at hlen
    simp only [List.length_append, Pure.twoDigitsAscii_length, List.length_cons, List.length_nil] at hlen
    omega
  have hcases :
      (v = 0#32 ∧ n / 100 = 0 ∧ pos - 2 = 10 ∧ Pure.twoDigitsAscii (n % 100) ++ suffixBs = []) ∨
      (v ≠ 0#32 ∧ n / 100 = 0 ∧ Pure.twoDigitsAscii (n % 100) ++ suffixBs = formatDecimalNat v.toNat) ∨
      (v ≠ 0#32 ∧ 1 ≤ n / 100 ∧
        Pure.digitAscii (n / 100) :: (Pure.twoDigitsAscii (n % 100) ++ suffixBs) = formatDecimalNat v.toNat) := by
    by_cases hq0 : n / 100 = 0
    · right; left; refine ⟨hv_ne, hq0, ?_⟩
      have hfn := formatDecimalNat_twoDigits hn_lo
      simp only [hq0, ↓reduceIte, List.nil_append] at hfn; rw [← hfn, hfmt]
    · right; right; refine ⟨hv_ne, by omega, ?_⟩
      have hfn := formatDecimalNat_twoDigits hn_lo
      simp only [hq0, ↓reduceIte, Pure.formatDecimalNat_lt_10 (show n / 100 < 10 by omega)] at hfn
      rw [← List.singleton_append, ← List.append_assoc, ← hfn, hfmt]
  rw [henc, zext64_ofNat32 (by omega : n / 100 < 2 ^ 32)]
  refine Entails.trans ?_
    (displayU32_blk7_ok vt valPtr vdq v fmtPtr dataPtr fdq flags prec s
      (n / 100) (pos - 2) (Pure.twoDigitsAscii (n % 100) ++ suffixBs)
      (by omega) (by omega) (by simp [Pure.twoDigitsAscii_length]; omega) hcases
      hlut_nw hab_bnd hfmt_al hfmt_bnd hf21 hf23 hCallPad)
  rw [← hmerge]; sep_perm

private theorem displayU32_loop_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {σ : Type} {envCtx : Arm64EnvCtx} {ab : AllocaId → BitVec 64}
    (vt : FmtWriteVtable onExit ctx σ)
    (valPtr : BitVec 64) (vdq : Dfrac) (v : BitVec 32)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (prec : BitVec 16) (s : σ)
    (hlut_nw : (pl.atomAddr decLutAtom.id).toNat + 200 ≤ 2 ^ 64)
    (hab_bnd : (ab 0).toNat + 10 ≤ 2 ^ 64)
    (hfmt_al : fmtPtr.toNat % 8 = 0) (hfmt_bnd : fmtPtr.toNat + 24 ≤ 2 ^ 64)
    (hf21 : flags &&& 0x200000#32 = 0#32) (hf23 : flags &&& 0x800000#32 = 0#32)
    (hCallPad : envCtx.calls 0 31
      (padCallV4Spec vt fmtPtr dataPtr fdq flags prec
        (ab 0 + BitVec.ofNat 64 (10 - (formatDecimalNat v.toNat).length))
        (formatDecimalNat v.toNat) s)) :
    ∀ (n : Nat), 1000 ≤ n → n < 2 ^ 32 →
    ∀ (pos : Nat) (suffixBs : List (BitVec 8)),
      pos ≤ 10 →
      pos + suffixBs.length = 10 →
      formatDecimalNat n ++ suffixBs = formatDecimalNat v.toNat →
      (ptsTo (pl.atomAddr decLutAtom.id) .discarded Pure.decDigitsLut ∗
       ptsToU32 valPtr vdq v ∗
       ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
       vt.recv dataPtr s false ∗
       ptsToUninit (ab 0) pos ∗
       ptsTo (ab 0 + BitVec.ofNat 64 pos) .full suffixBs) ⊢
        wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } displayU32_l2 ab
          (dispU32RetPost vt valPtr vdq v fmtPtr dataPtr fdq flags prec s ab)
          (dispU32RetPost vt valPtr vdq v fmtPtr dataPtr fdq flags prec s ab)
          (fun out _ => onExit out) 2
          [.int .w64 fmtPtr, .int .w64 (pl.atomAddr decLutAtom.id),
           .int .w64 (v.zeroExtend 64),
           .int .w64 (BitVec.ofNat 64 pos - 10#64),
           .int .w64 (BitVec.ofNat 64 n),
           .int .w64 0xd1b71759#64, .int .w64 10000#64, .int .w64 5243#64,
           .int .w64 100#64, .int .w64 (ab 0), .int .w64 9999999#64] := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn_lo hn_hi pos suffixBs h10 hsum hfmt
    have h4 : 4 ≤ pos := by
      have hlen := congrArg List.length hfmt
      have hle := (formatDecimalNat_u32_length v.isLt).2
      have hfn := Pure.formatDecimalNat_ge_1000 hn_lo
      have hge4 : 4 ≤ (formatDecimalNat n).length := by
        rw [hfn]; simp only [List.length_append, Pure.fourDigitsAscii_length]; omega
      simp only [List.length_append] at hlen; omega
    let rem4 := n % 10000
    let hi2 := rem4 / 100
    let lo2 := rem4 % 100
    have hhi2_lt : hi2 < 100 := by dsimp [hi2, rem4]; omega
    have hlo2_lt : lo2 < 100 := by dsimp [lo2, rem4]; omega
    have hsplit4 := ptsToUninit_split_four2 (ab 0) h4 h10
    let world0 : WorldState SepProp :=
      { mem := decLutMem pl
        user := ptsToU32 valPtr vdq v ∗
          ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
          vt.recv dataPtr s false ∗
          ptsToUninit (ab 0) (pos - 4) ∗
          ptsToUninit (ab 0 + BitVec.ofNat 64 (pos - 4)) 2 ∗
          ptsToUninit (ab 0 + BitVec.ofNat 64 (pos - 2)) 2 ∗
          ptsTo (ab 0 + BitVec.ofNat 64 pos) .full suffixBs }
    refine Entails.trans (Q := Shallow.interpWorld (L := arm64V4Arch.logic) shallowStateOfSep world0 ∗ emp)
      (by
        change _ ⊢ ((ptsTo (pl.atomAddr decLutAtom.id) .discarded Pure.decDigitsLut ∗ emp) ∗
          (ptsToU32 valPtr vdq v ∗ _)) ∗ emp
        rw [hsplit4]; sep_perm) ?_
    wp_erased_steps
    have hq10000 : (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 n)) *
        BitVec.zeroExtend 64 (BitVec.truncate 32 0xd1b71759#64)) >>> 45 =
        BitVec.ofNat 64 (n / 10000) := by
      rw [truncate32_ofNat64, zext64_ofNat32 hn_hi]
      exact umull_lsr45_div10000 hn_hi
    have hrem4 : BitVec.truncate 32 (BitVec.ofNat 64 n) -
        BitVec.truncate 32 (BitVec.ofNat 64 (n / 10000)) * BitVec.truncate 32 10000#64 =
        BitVec.ofNat 32 rem4 := by
      rw [truncate32_ofNat64, truncate32_ofNat64]
      exact mod10000_msub_w32 n
    have hhi32 : (((BitVec.ofNat 32 rem4 >>> 2) &&& 0x3fff#32) * BitVec.truncate 32 5243#64) >>> 17 =
        BitVec.ofNat 32 hi2 :=
      div100_chain_w32 (by dsimp [rem4]; omega)
    have hlo32 : BitVec.ofNat 32 rem4 - BitVec.ofNat 32 hi2 * BitVec.truncate 32 100#64 =
        BitVec.ofNat 32 lo2 :=
      mod100_msub_w32 rem4
    rw [hq10000, hrem4, hhi32, hlo32,
        zext64_ofNat32 (by dsimp [hi2, rem4]; omega),
        zext64_ofNat32 (by dsimp [lo2, rem4]; omega),
        shl1_ofNat64 hhi2_lt,
        bv64_sub10_sub4 h4 h10]
    refine wpOps_cons_load_world_off_erased (stSpec := shallowStateOfSep) (world := world0)
      (oid := 0) (off := 2 * hi2) rfl hlut_nw (decLutMem_wellSized pl)
      (by simp) (by change 2 * hi2 + 2 ≤ 200; omega) ?_
    rw [decLutMem_loadVal_w16 pl hhi2_lt]
    wp_erased_steps
    refine Entails.trans (Q := ptsToUninit (ab 0 + BitVec.ofNat 64 (pos - 4)) 2 ∗
        (ptsTo (pl.atomAddr decLutAtom.id) .discarded Pure.decDigitsLut ∗
         ptsToU32 valPtr vdq v ∗
         ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
         vt.recv dataPtr s false ∗
         ptsToUninit (ab 0) (pos - 4) ∗
         ptsToUninit (ab 0 + BitVec.ofNat 64 (pos - 2)) 2 ∗
         ptsTo (ab 0 + BitVec.ofNat 64 pos) .full suffixBs))
      (by
        change ((ptsTo (pl.atomAddr decLutAtom.id) .discarded Pure.decDigitsLut ∗ emp) ∗
          (ptsToU32 valPtr vdq v ∗ _)) ∗ emp ⊢ _
        sep_perm) ?_
    refine wpOps_store_uninit_arm64 (w := .w16) (a := ab 0 + BitVec.ofNat 64 (pos - 4)) ?_ ?_
    · change (ab 0 + (BitVec.ofNat 64 pos - 10#64)) + 6#64 = ab 0 + BitVec.ofNat 64 (pos - 4)
      exact bv64_loop_slot6 (ab 0) h4 h10
    wp_erased_steps
    have henc_hi : Val.encodeLE .w16 (Val.decodeLE .w16 (Pure.twoDigitsAscii hi2)) =
        Pure.twoDigitsAscii hi2 := Val.encodeLE_decodeLE .w16 (by simp [Pure.twoDigitsAscii])
    let world1 : WorldState SepProp :=
      { mem := decLutMem pl
        user := ptsTo (ab 0 + BitVec.ofNat 64 (pos - 4)) .full (Pure.twoDigitsAscii hi2) ∗
          ptsToU32 valPtr vdq v ∗
          ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
          vt.recv dataPtr s false ∗
          ptsToUninit (ab 0) (pos - 4) ∗
          ptsToUninit (ab 0 + BitVec.ofNat 64 (pos - 2)) 2 ∗
          ptsTo (ab 0 + BitVec.ofNat 64 pos) .full suffixBs }
    refine Entails.trans (Q := Shallow.interpWorld (L := arm64V4Arch.logic) shallowStateOfSep world1 ∗ emp)
      (by
        dsimp only [Shallow.interpWorld, shallowStateOfSep, world1]
        change (ptsTo (ab 0 + BitVec.ofNat 64 (pos - 4)) .full
          (Val.encodeLE .w16 (Val.decodeLE .w16 (Pure.twoDigitsAscii hi2))) ∗ _) ⊢
          ((ptsTo (pl.atomAddr decLutAtom.id) .discarded Pure.decDigitsLut ∗ emp) ∗ _) ∗ emp
        rw [henc_hi]; sep_perm) ?_
    rw [bv64_and_ffff_small hlo2_lt, shl1_ofNat64 hlo2_lt]
    refine wpOps_cons_load_world_off_erased (stSpec := shallowStateOfSep) (world := world1)
      (oid := 0) (off := 2 * lo2) rfl hlut_nw (decLutMem_wellSized pl)
      (by simp) (by change 2 * lo2 + 2 ≤ 200; omega) ?_
    rw [decLutMem_loadVal_w16 pl hlo2_lt]
    wp_erased_steps
    refine Entails.trans (Q := ptsToUninit (ab 0 + BitVec.ofNat 64 (pos - 2)) 2 ∗
        (ptsTo (pl.atomAddr decLutAtom.id) .discarded Pure.decDigitsLut ∗
         ptsTo (ab 0 + BitVec.ofNat 64 (pos - 4)) .full (Pure.twoDigitsAscii hi2) ∗
         ptsToU32 valPtr vdq v ∗
         ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
         vt.recv dataPtr s false ∗
         ptsToUninit (ab 0) (pos - 4) ∗
         ptsTo (ab 0 + BitVec.ofNat 64 pos) .full suffixBs))
      (by
        dsimp only [Shallow.interpWorld, shallowStateOfSep, world1]
        change ((ptsTo (pl.atomAddr decLutAtom.id) .discarded Pure.decDigitsLut ∗ emp) ∗ _) ∗ emp ⊢ _
        sep_perm) ?_
    refine wpOps_store_uninit_arm64 (w := .w16) (a := ab 0 + BitVec.ofNat 64 (pos - 2)) ?_ ?_
    · change (ab 0 + (BitVec.ofNat 64 pos - 10#64)) + 8#64 = ab 0 + BitVec.ofNat 64 (pos - 2)
      exact bv64_loop_slot8 (ab 0) h4 h10
    wp_erased_steps
    have henc_lo : Val.encodeLE .w16 (Val.decodeLE .w16 (Pure.twoDigitsAscii lo2)) =
        Pure.twoDigitsAscii lo2 := Val.encodeLE_decodeLE .w16 (by simp [Pure.twoDigitsAscii])
    have hmerge4 :
        (ptsTo (ab 0 + BitVec.ofNat 64 (pos - 4)) .full (Pure.twoDigitsAscii hi2) ∗
         ptsTo (ab 0 + BitVec.ofNat 64 (pos - 2)) .full (Pure.twoDigitsAscii lo2) ∗
         ptsTo (ab 0 + BitVec.ofNat 64 pos) .full suffixBs) =
        ptsTo (ab 0 + BitVec.ofNat 64 (pos - 4)) .full
          (Pure.fourDigitsAscii (n % 10000) ++ suffixBs) := by
      have hm1 := ptsTo_merge_suffix (ab 0) (off := pos - 2) (Pure.twoDigitsAscii lo2) suffixBs
        (by simp [Pure.twoDigitsAscii_length]; omega)
      rw [show pos - 2 + (Pure.twoDigitsAscii lo2).length = pos by
        simp [Pure.twoDigitsAscii_length]; omega] at hm1
      have hm2 := ptsTo_merge_suffix (ab 0) (off := pos - 4) (Pure.twoDigitsAscii hi2)
        (Pure.twoDigitsAscii lo2 ++ suffixBs) (by simp [Pure.twoDigitsAscii_length]; omega)
      rw [show pos - 4 + (Pure.twoDigitsAscii hi2).length = pos - 2 by
        simp [Pure.twoDigitsAscii_length]; omega] at hm2
      rw [hm1, hm2, ← List.append_assoc]
      rfl
    rw [henc_lo, show BitVec.truncate 32 (9999999#64 : BitVec 64) = 9999999#32 from rfl,
        truncate32_ofNat64]
    by_cases hgt : 9999999 < n
    · have hgt_bv : (9999999#32 : BitVec 32).ult (BitVec.ofNat 32 n) = true := by
        rw [BitVec.ult, decide_eq_true_iff]
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn_hi]; exact hgt
      simp only [hgt_bv, ↓reduceIte]
      have hfn := Pure.formatDecimalNat_ge_1000 hn_lo
      have hq_ne : n / 10000 ≠ 0 := by omega
      simp only [hq_ne, ↓reduceIte] at hfn
      refine Entails.trans ?_
        (ih (n / 10000) (by omega) (by omega) (by omega) (pos - 4)
          (Pure.fourDigitsAscii (n % 10000) ++ suffixBs) (by omega)
          (by simp [Pure.fourDigitsAscii_length]; omega)
          (by rw [← List.append_assoc, ← hfn, hfmt]))
      rw [← hmerge4]; sep_perm
    · have hgt_bv : (9999999#32 : BitVec 32).ult (BitVec.ofNat 32 n) = false := by
        rw [BitVec.ult, decide_eq_false_iff_not]
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn_hi]; omega
      simp only [hgt_bv, Bool.false_eq_true, ↓reduceIte]
      -- Block 3
      wp_erased_steps
      rw [bv64_sub10_add10, truncate32_ofNat64]
      by_cases hq9 : 9 < n / 10000
      · have hgt9 : (9#32 : BitVec 32).ult (BitVec.ofNat 32 (n / 10000)) = true := by
          rw [BitVec.ult, decide_eq_true_iff]
          simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n / 10000 < 2 ^ 32)]
          exact hq9
        simp only [hgt9, ↓reduceIte]
        have hfn := Pure.formatDecimalNat_ge_1000 hn_lo
        have hq_ne : n / 10000 ≠ 0 := by omega
        simp only [hq_ne, ↓reduceIte] at hfn
        refine Entails.trans ?_
          (displayU32_blk6_ok vt valPtr vdq v fmtPtr dataPtr fdq flags prec s
            (n / 10000) (pos - 4) (Pure.fourDigitsAscii (n % 10000) ++ suffixBs)
            (by omega) (by omega) (by omega) (by simp [Pure.fourDigitsAscii_length]; omega)
            (by rw [← List.append_assoc, ← hfn, hfmt])
            hlut_nw hab_bnd hfmt_al hfmt_bnd hf21 hf23 hCallPad)
        rw [← hmerge4]; sep_perm
      · have hgt9 : (9#32 : BitVec 32).ult (BitVec.ofNat 32 (n / 10000)) = false := by
          rw [BitVec.ult, decide_eq_false_iff_not]
          simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n / 10000 < 2 ^ 32)]
          omega
        simp only [hgt9, Bool.false_eq_true, ↓reduceIte]
        -- Block 4 -> Block 7
        wp_erased_steps
        have hv_ne : v ≠ 0#32 := by
          intro h0; subst h0
          have hlen := congrArg List.length hfmt
          have hfn := Pure.formatDecimalNat_ge_1000 hn_lo
          rw [hfn, Pure.formatDecimalNat_lt_10 (show (0#32 : BitVec 32).toNat < 10 by decide)] at hlen
          simp only [List.length_append, Pure.fourDigitsAscii_length, List.length_cons, List.length_nil] at hlen
          omega
        have hcases :
            (v = 0#32 ∧ n / 10000 = 0 ∧ pos - 4 = 10 ∧ Pure.fourDigitsAscii (n % 10000) ++ suffixBs = []) ∨
            (v ≠ 0#32 ∧ n / 10000 = 0 ∧ Pure.fourDigitsAscii (n % 10000) ++ suffixBs = formatDecimalNat v.toNat) ∨
            (v ≠ 0#32 ∧ 1 ≤ n / 10000 ∧
              Pure.digitAscii (n / 10000) :: (Pure.fourDigitsAscii (n % 10000) ++ suffixBs) = formatDecimalNat v.toNat) := by
          by_cases hq0 : n / 10000 = 0
          · right; left; refine ⟨hv_ne, hq0, ?_⟩
            have hfn := Pure.formatDecimalNat_ge_1000 hn_lo
            simp only [hq0, ↓reduceIte, List.nil_append] at hfn; rw [← hfn, hfmt]
          · right; right; refine ⟨hv_ne, by omega, ?_⟩
            have hfn := Pure.formatDecimalNat_ge_1000 hn_lo
            simp only [hq0, ↓reduceIte, Pure.formatDecimalNat_lt_10 (show n / 10000 < 10 by omega)] at hfn
            rw [← List.singleton_append, ← List.append_assoc, ← hfn, hfmt]
        refine Entails.trans ?_
          (displayU32_blk7_ok vt valPtr vdq v fmtPtr dataPtr fdq flags prec s
            (n / 10000) (pos - 4) (Pure.fourDigitsAscii (n % 10000) ++ suffixBs)
            (by omega) (by omega) (by simp [Pure.fourDigitsAscii_length]; omega) hcases
            hlut_nw hab_bnd hfmt_al hfmt_bnd hf21 hf23 hCallPad)
        rw [← hmerge4]; sep_perm

/-! ## Top-Level Atom & Symbol Theorems -/

/-- Atom-level verification of `<u32 as core::fmt::Display>::fmt`. -/
theorem display_u32_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ)
    (valPtr : BitVec 64) (vdq : Dfrac) (v : BitVec 32)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (prec : BitVec 16) (s : σ)
    (hcode_disp : ctx ⊢
      CodeAtomLoaded rNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmtAtom pl)
    (hlut : ctx ⊢ RODataAtomLoaded lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom pl)
    (hsym_pad : pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integral" =
      pl.atomAddr rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id)
    (hcode_pad : ctx ⊢
      CodeAtomLoaded rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom pl)
    (hcode_wp : ctx ⊢
      CodeAtomLoaded rNvNvMsa_NtCs2kXltWtc1W_4core3fmtNtB7_9Formatter12pad_integral12write_prefixAtom pl)
    (hven_pad : pl.veneerAt
      rNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmtAtom.id 0x11c = none)
    (hven_wp : pl.veneerAt
      rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id 0x88 = none) :
    AbiCallOk onExit
      (pl.atomAddr rNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmtAtom.id)
      ctx
      (displayU32Spec vt valPtr vdq v fmtPtr dataPtr fdq flags prec s) := by
  let extSpec : AbiSpec := {
    displayU32Spec vt valPtr vdq v fmtPtr dataPtr fdq flags prec s with
    pre := fun rb =>
      RODataAtomLoaded decLutAtom pl ∗
      (displayU32Spec vt valPtr vdq v fmtPtr dataPtr fdq flags prec s).pre rb
  }
  let padStack := Nat.max 160 vt.stackNeed
  let envCtx : Arm64EnvCtx := {
    callConvs := rustStdCallConvTable
    symAddr := fun sid => if sid = 1 then pl.atomAddr decLutAtom.id else 0#64
    calls := fun idx ccId spec =>
      idx = 0 ∧ ccId = 31 ∧
      ∃ digitsPtr : BitVec 64,
        spec = padCallV4Spec vt fmtPtr dataPtr fdq flags prec digitsPtr (formatDecimalNat v.toNat) s
    callsInd := fun _ _ _ => False
  }
  let v4Spec : V4CallSpec SepProp := {
    cc := ccId_gpr 2 1
    pre := fun args =>
      ⌜args = [.int .w64 valPtr, .int .w64 fmtPtr] ∧
        valPtr.toNat % 4 = 0 ∧ fmtPtr.toNat % 8 = 0 ∧ fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧
        flags &&& 0x200000#32 = 0#32 ∧ flags &&& 0x800000#32 = 0#32⌝ ∗
      RODataAtomLoaded decLutAtom pl ∗
      ptsToU32 valPtr vdq v ∗
      ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
      vt.recv dataPtr s false
    post := fun _ rets =>
      ptsToU32 valPtr vdq v ∗
      ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
      ∃ₛ r0 : BitVec 64, ∃ₛ failed : Bool, ∃ₛ s' : σ,
        ⌜rets = [.int .w64 r0] ∧
          vt.onWrite s (formatDecimalNat v.toNat) s' failed ∧
          r0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
        vt.recv dataPtr s' failed
  }
  have hVen : ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded dispU32Atom pl := by
    refine Entails.trans (affine_elim ctx) (AtomSep.ABI.V2.atomVeneersLoaded_of_relocs ?_)
    intro r hr hkind
    have hr' : r ∈ dispU32Atom.relocs := hr
    have hcases : r.offset = 0x11c := by
      revert r hr' hkind
      decide +kernel
    rw [hcases]; exact hven_pad
  have hLower := displayU32_lower_l2 (onExit := onExit) pl ctx envCtx padStack
    hcode_disp hVen rfl (fun sig spec hSig hCall => by
      rcases hCall with ⟨_, _, digitsPtr, rfl⟩
      refine ⟨rfl, ?_⟩
      have hpad_ok := pad_integral_any_prefix_atom_ok onExit pl ctx vt fmtPtr dataPtr fdq flags prec
        digitsPtr .full (formatDecimalNat v.toNat) s hcode_pad hcode_wp hven_wp
      have hres : pl.resolveTarget (.sym "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integral" false) 0 =
          pl.atomAddr rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id := by
        simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase, hsym_pad]
      rw [hres]
      refine fnSpecAt_of_abiCallOk_v4 (cc := cc6_1) (stackNeed := padStack) hSig (Nat.le_refl padStack)
        (fun rb => ?_) (fun rb rb' => ?_) hpad_ok
      · dsimp only [padCallV4Spec, padIntegralAnyPrefixSpec]
        refine pure_sepConj_elim_left fun ⟨hargs, hfa, hfb, hdb, h21, h23⟩ => ?_
        have hargs' : [Val.int .w64 rb.x0, Val.int .w64 rb.x1, Val.int .w64 rb.x2,
            Val.int .w64 rb.x3, Val.int .w64 rb.x4, Val.int .w64 rb.x5] =
            [.int .w64 fmtPtr, .int .w64 1#64, .int .w64 1#64, .int .w64 0#64,
             .int .w64 digitsPtr, .int .w64 (BitVec.ofNat 64 (formatDecimalNat v.toNat).length)] := hargs
        have hx0 : rb.x0 = fmtPtr := by injection hargs' with h1; injection h1
        have hx1 : rb.x1 = 1#64 := by injection hargs' with _ h2; injection h2 with h3; injection h3
        have hx4 : rb.x4 = digitsPtr := by
          injection hargs' with _ h2; injection h2 with _ h3; injection h3 with _ h4
          injection h4 with _ h5; injection h5 with h6; injection h6
        have hx5 : rb.x5 = BitVec.ofNat 64 (formatDecimalNat v.toNat).length := by
          injection hargs' with _ h2; injection h2 with _ h3; injection h3 with _ h4
          injection h4 with _ h5; injection h5 with _ h6; injection h6 with h7; injection h7
        exact pure_sepConj_intro_left ⟨hx0, by rw [hx1]; rfl, hx4, hx5, hfa, hfb, hdb, h21, h23⟩
          (Entails.refl _)
      · dsimp only [padCallV4Spec, padIntegralAnyPrefixSpec]
        refine sepConj_mono_right _ (sepConj_mono_right _ ?_)
        refine sepExists_elim fun failed => sepExists_elim fun s' => ?_
        refine pure_sepConj_elim_left fun ⟨hwr, hr0⟩ => ?_
        refine Entails.trans ?_ (sepExists_intro _ rb'.x0)
        refine Entails.trans ?_ (sepExists_intro _ failed)
        refine Entails.trans ?_ (sepExists_intro _ s')
        exact pure_sepConj_intro_left ⟨rfl, hwr, hr0⟩ (Entails.refl _))
  have hOk : AbiCallOk onExit (pl.atomAddr dispU32Atom.id) ctx extSpec := by
    refine abiCallOk_of_v4_noTpidr (envCtx := envCtx) (cc := cc2_1)
      (stackNeed := 32 + padStack) (fn := displayU32_l2) (v4Spec := v4Spec)
      (Nat.le_refl _) (fun rb => ?_) (fun rb rb' => ?_) hLower (fun args ab => ?_)
    · dsimp only [extSpec, displayU32Spec, v4Spec]
      refine Entails.trans (Q := ⌜rb.x0 = valPtr ∧ rb.x1 = fmtPtr ∧ valPtr.toNat % 4 = 0 ∧
          fmtPtr.toNat % 8 = 0 ∧ fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧
          flags &&& 0x200000#32 = 0#32 ∧ flags &&& 0x800000#32 = 0#32⌝ ∗
          (RODataAtomLoaded decLutAtom pl ∗ ptsToU32 valPtr vdq v ∗
           ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
           vt.recv dataPtr s false)) (by sep_perm) ?_
      refine pure_sepConj_elim_left fun ⟨hx0, hx1, hva, hfa, hfb, h21, h23⟩ => ?_
      exact pure_sepConj_intro_left
        ⟨by change [Val.int .w64 rb.x0, Val.int .w64 rb.x1] = _; rw [hx0, hx1],
         hva, hfa, hfb, h21, h23⟩ (Entails.refl _)
    · dsimp only [extSpec, displayU32Spec, v4Spec]
      refine sepConj_mono_right _ (sepConj_mono_right _ ?_)
      refine sepExists_elim fun r0 => sepExists_elim fun failed => sepExists_elim fun s' => ?_
      refine pure_sepConj_elim_left fun ⟨hret, hwr, hr0⟩ => ?_
      have hr0_eq : rb'.x0 = r0 := by
        have h : [Val.int .w64 rb'.x0] = [Val.int .w64 r0] := hret
        injection h with h1; injection h1
      subst hr0_eq
      refine Entails.trans ?_ (sepExists_intro _ failed)
      refine Entails.trans ?_ (sepExists_intro _ s')
      exact pure_sepConj_intro_left ⟨hwr, hr0⟩ (Entails.refl _)
    · dsimp only [v4Spec]
      have hAll : allocaRes displayU32_l2.allocas ab =
          (⌜(ab 0).toNat + 10 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 10) := by
        dsimp only [allocaRes, allocaResAux, displayU32_l2]; rw [sepConj_emp]
      rw [hAll]
      refine Entails.trans (Q := ⌜args = [.int .w64 valPtr, .int .w64 fmtPtr] ∧
          valPtr.toNat % 4 = 0 ∧ fmtPtr.toNat % 8 = 0 ∧ fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧
          flags &&& 0x200000#32 = 0#32 ∧ flags &&& 0x800000#32 = 0#32⌝ ∗
          (⌜(ab 0).toNat + 10 ≤ 2 ^ 64⌝ ∗
           (RODataAtomLoaded decLutAtom pl ∗ ptsToU32 valPtr vdq v ∗
            ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
            vt.recv dataPtr s false ∗ ptsToUninit (ab 0) 10))) (by sep_perm) ?_
      refine pure_sepConj_elim_left fun ⟨hargs, hva, hfa, hfb, h21, h23⟩ => ?_
      refine pure_sepConj_elim_left fun hab_bnd => ?_
      subst hargs
      have hLutExtract : RODataAtomLoaded decLutAtom pl ⊢
          ⌜(pl.atomAddr decLutAtom.id).toNat + 200 ≤ 2 ^ 64⌝ ∗
          ptsTo (pl.atomAddr decLutAtom.id) .discarded Pure.decDigitsLut := by
        refine Entails.trans (Entails.of_eq (pers_dup _)) ?_
        refine sepConj_mono (Entails.trans (roDataAtomLoaded_bounds decLutAtom pl) ?_)
          (by rw [← lut_atom_bytes_eq]; exact roData_ptsTo_discarded decLutAtom pl (hlen := by decide +kernel))
        exact pure_elim fun ⟨_, hle⟩ => pure_intro (by change (pl.atomAddr decLutAtom.id).toNat + 200 ≤ 2 ^ 48 at hle; omega)
      refine Entails.trans (Q := ⌜(pl.atomAddr decLutAtom.id).toNat + 200 ≤ 2 ^ 64⌝ ∗
          (ptsTo (pl.atomAddr decLutAtom.id) .discarded Pure.decDigitsLut ∗
           ptsToU32 valPtr vdq v ∗
           ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
           vt.recv dataPtr s false ∗ ptsToUninit (ab 0) 10))
        (by
          refine Entails.trans (sepConj_mono_left _ hLutExtract) ?_
          sep_perm) ?_
      refine pure_sepConj_elim_left fun hlut_nw => ?_
      have hValNw : valPtr.toNat + 4 ≤ 2 ^ 64 := by have := valPtr.isLt; omega
      let valMem := memStateSingleImmut vdq valPtr (leBytes32 v)
      have hValWs : valMem.WellSized := memStateSingleImmut_wellSized vdq valPtr (leBytes32 v)
      have hLoadVal : valMem.loadVal .w32 ⟨0, 0, 4⟩ = .int .w32 v := by
        refine loadVal_w32_eq ?_
        simp [valMem, memStateSingleImmut, memStateOfEntries, MemState.readSlice, leBytes32]
      let world0 : WorldState SepProp :=
        { mem := valMem
          user := ptsTo (pl.atomAddr decLutAtom.id) .discarded Pure.decDigitsLut ∗
            ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
            vt.recv dataPtr s false ∗ ptsToUninit (ab 0) 10 }
      refine Entails.trans (Q := Shallow.interpWorld (L := arm64V4Arch.logic) shallowStateOfSep world0 ∗ emp)
        (by
          dsimp only [Shallow.interpWorld, shallowStateOfSep, world0, ptsToU32]
          change _ ⊢ ((ptsTo valPtr vdq (leBytes32 v) ∗ emp) ∗
            (ptsTo (pl.atomAddr decLutAtom.id) .discarded Pure.decDigitsLut ∗
              ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
              vt.recv dataPtr s false ∗ ptsToUninit (ab 0) 10)) ∗ emp
          sep_perm) ?_
      wp_erased_steps
      refine wpOps_cons_load_world_off_erased (stSpec := shallowStateOfSep) (world := world0)
        (oid := 0) (off := 0) rfl hValNw hValWs (by simp) (by change 0 + 4 ≤ 4; decide) ?_
      rw [hLoadVal]
      wp_erased_steps
      rw [← hAll, show arm64V4Arch.symAddr envCtx 1 = pl.atomAddr decLutAtom.id from rfl]
      have hCallPad : envCtx.calls 0 31
          (padCallV4Spec vt fmtPtr dataPtr fdq flags prec
            (ab 0 + BitVec.ofNat 64 (10 - (formatDecimalNat v.toNat).length))
            (formatDecimalNat v.toNat) s) :=
        ⟨rfl, rfl, ab 0 + BitVec.ofNat 64 (10 - (formatDecimalNat v.toNat).length), rfl⟩
      have hv_zext : v.zeroExtend 64 = BitVec.ofNat 64 v.toNat := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by have := v.isLt; omega)]
      have hnil : ptsTo (ab 0 + BitVec.ofNat 64 10) .full ([] : List (BitVec 8)) = emp :=
        ptsTo_nil _ _
      by_cases hv1000 : v.toNat < 1000
      · have hlt : v.ult 1000#32 = true := by
          rw [BitVec.ult, decide_eq_true_iff]; exact hv1000
        simp only [hlt, ↓reduceIte]
        -- Block 5
        wp_erased_steps
        have htrv : BitVec.truncate 32 (v.zeroExtend 64) = v := by
          apply BitVec.eq_of_toNat_eq; simp
        rw [htrv]
        by_cases hv9 : v.toNat ≤ 9
        · have hle9 : v.ule 9#32 = true := by
            rw [BitVec.ule, decide_eq_true_iff]; exact hv9
          simp only [hle9, ↓reduceIte]
          have hcases :
              (v = 0#32 ∧ v.toNat = 0 ∧ 10 = 10 ∧ ([] : List (BitVec 8)) = []) ∨
              (v ≠ 0#32 ∧ v.toNat = 0 ∧ ([] : List (BitVec 8)) = formatDecimalNat v.toNat) ∨
              (v ≠ 0#32 ∧ 1 ≤ v.toNat ∧ Pure.digitAscii v.toNat :: [] = formatDecimalNat v.toNat) := by
            by_cases hv0 : v = 0#32
            · left; subst hv0; exact ⟨rfl, rfl, rfl, rfl⟩
            · right; right; refine ⟨hv0, ?_, (Pure.formatDecimalNat_lt_10 (by omega)).symm⟩
              exact Nat.pos_of_ne_zero fun hz => hv0 (BitVec.eq_of_toNat_eq hz)
          have h7 := displayU32_blk7_ok (onExit := onExit) (pl := pl) (envCtx := envCtx) (ab := ab)
            vt valPtr vdq v fmtPtr dataPtr fdq flags prec s v.toNat 10 []
            (by omega) (by omega) rfl hcases hlut_nw hab_bnd hfa hfb h21 h23 hCallPad
          rw [← hv_zext] at h7
          refine Entails.trans ?_ h7
          dsimp only [Shallow.interpWorld, shallowStateOfSep, world0, ptsToU32]
          change ((ptsTo valPtr vdq (leBytes32 v) ∗ emp) ∗ _) ∗ emp ⊢ _
          rw [hnil]; sep_perm
        · have hle9 : v.ule 9#32 = false := by
            rw [BitVec.ule, decide_eq_false_iff_not]; simp only [BitVec.toNat_ofNat]; omega
          simp only [hle9, Bool.false_eq_true, ↓reduceIte]
          have h6 := displayU32_blk6_ok (onExit := onExit) (pl := pl) (envCtx := envCtx) (ab := ab)
            vt valPtr vdq v fmtPtr dataPtr fdq flags prec s v.toNat 10 []
            (by omega) hv1000 (by omega) rfl (List.append_nil _)
            hlut_nw hab_bnd hfa hfb h21 h23 hCallPad
          rw [← hv_zext] at h6
          refine Entails.trans ?_ h6
          dsimp only [Shallow.interpWorld, shallowStateOfSep, world0, ptsToU32]
          change ((ptsTo valPtr vdq (leBytes32 v) ∗ emp) ∗ _) ∗ emp ⊢ _
          rw [hnil]; sep_perm
      · have hlt : v.ult 1000#32 = false := by
          rw [BitVec.ult, decide_eq_false_iff_not]; simp only [BitVec.toNat_ofNat]; omega
        simp only [hlt, Bool.false_eq_true, ↓reduceIte]
        -- Block 1
        wp_erased_steps
        have htrv : BitVec.truncate 32 (v.zeroExtend 64) = v := by
          apply BitVec.eq_of_toNat_eq; simp
        rw [show BitVec.zeroExtend 64 (bvInsertBits 16 16 0x1759#32 0xd1b7#32) = 0xd1b71759#64 from rfl,
            show BitVec.zeroExtend 64 (bvInsertBits 16 16 0x967f#32 0x98#32) = 9999999#64 from rfl,
            htrv]
        have hloop := displayU32_loop_ok (onExit := onExit) (pl := pl) (envCtx := envCtx) (ab := ab)
          vt valPtr vdq v fmtPtr dataPtr fdq flags prec s
          hlut_nw hab_bnd hfa hfb h21 h23 hCallPad
          v.toNat (by omega) v.isLt 10 [] (by omega) rfl (List.append_nil _)
        rw [← hv_zext, show BitVec.ofNat 64 10 - 10#64 = 0#64 by decide] at hloop
        refine Entails.trans ?_ hloop
        dsimp only [Shallow.interpWorld, shallowStateOfSep, world0, ptsToU32]
        change ((ptsTo valPtr vdq (leBytes32 v) ∗ emp) ∗ _) ∗ emp ⊢ _
        rw [hnil]; sep_perm
  rw [AbiCallOk.def_iff] at hOk ⊢
  intro rb cap hsp hcap
  refine Reaches.mono_pre ?_ (hOk rb cap hsp hcap)
  have hdup : ctx ⊢ ctx ∗ RODataAtomLoaded decLutAtom pl :=
    Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono_right _ hlut)
  dsimp only [extSpec]
  exact Entails.trans (sepConj_mono_left _ hdup) (by sep_perm)

#derive_fn_specs sym "_RNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmt"
  from display_u32_atom_ok as display_u32_sym_ok

end VerifiedLibraries.RustStd

end
