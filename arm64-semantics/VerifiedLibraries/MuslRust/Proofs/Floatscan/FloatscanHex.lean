/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.MuslRust.Proofs.Floatscan.ScanFloatPure
public import VerifiedLibraries.MuslRust.Generated.MuslRustAtoms

set_option autoImplicit false
set_option maxHeartbeats 600000

/-!
# Musl `__floatscan` Hexfloat Branch (`+0404..+09a8`) & Shared Epilogue (`+0234`)

Placement-generic AtomSep machine proofs for:
- `floatscan_ret_234_ok`: shared `+0234..+0244` epilogue restoring `x19..x22, x27..x30`
- `floatscan_hex_404_ok`: inlined `hexfloat` branch (`+0404..+09a8`, `+09b4..+09f4`),
  matching `floatscanHexPure` in `ScanFloatPure.lean`.
-/

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.Pure
open VerifiedLibraries.MuslRust

namespace VerifiedLibraries.MuslRust

/-! ## 1. Public Context, Placement, & Callee Bundle -/

public section

/-- Persistent code-only context for `__floatscan` (used by `Floatscan.lean` and `FloatscanHex.lean`). -/
@[expose] def floatscanCodeOnlyCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded floatscanAtom pl

instance instSepPersistentFloatscanCodeOnlyCtx (pl : LinkPlacement) :
    SepPersistent (floatscanCodeOnlyCtx pl) := by
  unfold floatscanCodeOnlyCtx; infer_instance

/-- Persistent code + hex-branch rodata context for `__floatscan`. -/
@[expose] def floatscanHexCodeCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded floatscanAtom pl ∗
  RODataAtomLoaded floatscan_cst16_off0Atom pl ∗
  RODataAtomLoaded floatscan_cst16_off10Atom pl ∗
  RODataAtomLoaded cst16_off30Atom pl ∗
  RODataAtomLoaded cst16_off50Atom pl ∗
  RODataAtomLoaded cst16_off90Atom pl

instance instSepPersistentFloatscanHexCodeCtx (pl : LinkPlacement) :
    SepPersistent (floatscanHexCodeCtx pl) := by
  unfold floatscanHexCodeCtx; infer_instance

/-- Veneer-free call/tail-call placement obligations for the hexfloat branch of `__floatscan`. -/
@[expose] def FloatscanHexPlacement (pl : LinkPlacement) : Prop :=
  pl.symAddr "__floatscan" = pl.atomAddr floatscanAtom.id ∧
  pl.veneerAt floatscanAtom.id 0x5c0 = none ∧
  pl.veneerAt floatscanAtom.id 0x5cc = none ∧
  pl.veneerAt floatscanAtom.id 0x5d4 = none ∧
  pl.veneerAt floatscanAtom.id 0x5e0 = none ∧
  pl.veneerAt floatscanAtom.id 0x60c = none ∧
  pl.veneerAt floatscanAtom.id 0x618 = none ∧
  pl.veneerAt floatscanAtom.id 0x6f8 = none ∧
  pl.veneerAt floatscanAtom.id 0x70c = none ∧
  pl.veneerAt floatscanAtom.id 0x71c = none ∧
  pl.veneerAt floatscanAtom.id 0x72c = none ∧
  pl.veneerAt floatscanAtom.id 0x76c = none ∧
  pl.veneerAt floatscanAtom.id 0x77c = none ∧
  pl.veneerAt floatscanAtom.id 0x79c = none ∧
  pl.veneerAt floatscanAtom.id 0x7c0 = none ∧
  pl.veneerAt floatscanAtom.id 0x7dc = none ∧
  pl.veneerAt floatscanAtom.id 0x7f0 = none ∧
  pl.veneerAt floatscanAtom.id 0x800 = none ∧
  pl.veneerAt floatscanAtom.id 0x810 = none ∧
  pl.veneerAt floatscanAtom.id 0x820 = none ∧
  pl.veneerAt floatscanAtom.id 0x844 = none ∧
  pl.veneerAt floatscanAtom.id 0x868 = none ∧
  pl.veneerAt floatscanAtom.id 0x874 = none ∧
  pl.veneerAt floatscanAtom.id 0x8b4 = none ∧
  pl.veneerAt floatscanAtom.id 0x8c0 = none ∧
  pl.veneerAt floatscanAtom.id 0x8d0 = none ∧
  pl.veneerAt floatscanAtom.id 0x8d8 = none ∧
  pl.veneerAt floatscanAtom.id 0x8f4 = none ∧
  pl.veneerAt floatscanAtom.id 0x914 = none ∧
  pl.veneerAt floatscanAtom.id 0x920 = none ∧
  pl.veneerAt floatscanAtom.id 0x92c = none ∧
  pl.veneerAt floatscanAtom.id 0x938 = none ∧
  pl.veneerAt floatscanAtom.id 0x940 = none ∧
  pl.veneerAt floatscanAtom.id 0x94c = none ∧
  pl.veneerAt floatscanAtom.id 0x954 = none ∧
  pl.veneerAt floatscanAtom.id 0x960 = none ∧
  pl.veneerAt floatscanAtom.id 0x968 = none ∧
  pl.veneerAt floatscanAtom.id 0x994 = none

/-- Upper bound on callee stack usage inside the hexfloat branch of `__floatscan`. -/
@[expose] def hexCalleeStk (addStk subStk mulStk shStk : Nat) : Nat :=
  max 64 (max (max addStk subStk) (max (48 + mulStk) shStk))

/-- Bundled callee `AbiCallOk` contracts for the hexfloat branch of `__floatscan`. -/
structure FloatscanHexCallees (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ops : F128Ops) (addStk subStk mulStk : Nat) where
  ctx : SepProp
  [isPers : SepPersistent ctx]
  hAdd      : AbiCallOk onExit (pl.symAddr "__addtf3") ctx (f128BinOpSpec ops.addFn addStk)
  hSub      : AbiCallOk onExit (pl.symAddr "__subtf3") ctx (f128BinOpSpec ops.subFn subStk)
  hMul      : AbiCallOk onExit (pl.symAddr "__multf3") ctx (f128BinOpSpec ops.mulFn mulStk)
  hFloatSi  : AbiCallOk onExit (pl.symAddr "__floatsitf") ctx floatsitfSpec
  hFloatUn  : AbiCallOk onExit (pl.symAddr "__floatunsitf") ctx floatunsitfSpec
  hExtend   : AbiCallOk onExit (pl.symAddr "__extenddftf2") ctx extenddftf2Spec
  hGe       : AbiCallOk onExit (pl.symAddr "__getf2") ctx getf2Spec
  hNe       : AbiCallOk onExit (pl.symAddr "__netf2") ctx cmpLeTf2Spec
  hEq       : AbiCallOk onExit (pl.symAddr "__eqtf2") ctx cmpLeTf2Spec
  hCopysign : AbiCallOk onExit (pl.symAddr "copysignl") ctx copysignlSpec
  hScalbn   : AbiCallOk onExit (pl.symAddr "scalbn") ctx scalbnSpec
  hScalbnl  : AbiCallOk onExit (pl.symAddr "scalbnl") ctx (scalbnlSpec ops.mulFn mulStk)
  hErrno    : ∀ tp, AbiCallOk onExit (pl.symAddr "___errno_location") ctx (errnoLocationSpec tp)
  hScanexp  : ∀ f rpos shend shlim pok dqBuf dqShend dqShlim bs,
    AbiCallOk onExit (floatscanScanexpAddr pl) ctx
      (scanexpSpec f rpos shend shlim pok dqBuf dqShend dqShlim bs)

attribute [instance] FloatscanHexCallees.isPers

end

/-! ## 2. Private Helpers & Rodata Materialization -/

private theorem cst16_off0_ro :
    floatscan_cst16_off0Atom.relocs = [] ∧ floatscan_cst16_off0Atom.bytes = leBytes128 f128LdblMax := by decide +kernel

private theorem cst16_off10_ro :
    floatscan_cst16_off10Atom.relocs = [] ∧ floatscan_cst16_off10Atom.bytes = leBytes128 f128LdblMin := by decide +kernel

private theorem cst16_off30_ro :
    cst16_off30Atom.relocs = [] ∧ cst16_off30Atom.bytes = leBytes128 f128One := by decide +kernel

private theorem cst16_off50_ro :
    cst16_off50Atom.relocs = [] ∧ cst16_off50Atom.bytes = leBytes128 f128Half := by decide +kernel

private theorem cst16_off90_ro :
    cst16_off90Atom.relocs = [] ∧ cst16_off90Atom.bytes = leBytes128 f128Sixteenth := by decide +kernel

private def hexRodataPts (pl : LinkPlacement) : SepProp :=
  ptsTo (pl.atomAddr floatscan_cst16_off0Atom.id) .discarded (leBytes128 f128LdblMax) ∗
  ptsTo (pl.atomAddr floatscan_cst16_off10Atom.id) .discarded (leBytes128 f128LdblMin) ∗
  ptsTo (pl.atomAddr cst16_off30Atom.id) .discarded (leBytes128 f128One) ∗
  ptsTo (pl.atomAddr cst16_off50Atom.id) .discarded (leBytes128 f128Half) ∗
  ptsTo (pl.atomAddr cst16_off90Atom.id) .discarded (leBytes128 f128Sixteenth)

private instance instSepPersistentHexRodataPts (pl : LinkPlacement) :
    SepPersistent (hexRodataPts pl) := by
  unfold hexRodataPts; infer_instance

private theorem hexCodeCtx_entails_pts (pl : LinkPlacement) :
    floatscanHexCodeCtx pl ⊢ CodeAtomLoaded floatscanAtom pl ∗ hexRodataPts pl := by
  unfold floatscanHexCodeCtx hexRodataPts
  have h0 : RODataAtomLoaded floatscan_cst16_off0Atom pl ⊢
      ptsTo (pl.atomAddr floatscan_cst16_off0Atom.id) .discarded (leBytes128 f128LdblMax) := by
    rw [← cst16_off0_ro.2]; exact roDataAtomLoaded_noRelocs cst16_off0_ro.1 rfl
  have h10 : RODataAtomLoaded floatscan_cst16_off10Atom pl ⊢
      ptsTo (pl.atomAddr floatscan_cst16_off10Atom.id) .discarded (leBytes128 f128LdblMin) := by
    rw [← cst16_off10_ro.2]; exact roDataAtomLoaded_noRelocs cst16_off10_ro.1 rfl
  have h30 : RODataAtomLoaded cst16_off30Atom pl ⊢
      ptsTo (pl.atomAddr cst16_off30Atom.id) .discarded (leBytes128 f128One) := by
    rw [← cst16_off30_ro.2]; exact roDataAtomLoaded_noRelocs cst16_off30_ro.1 rfl
  have h50 : RODataAtomLoaded cst16_off50Atom pl ⊢
      ptsTo (pl.atomAddr cst16_off50Atom.id) .discarded (leBytes128 f128Half) := by
    rw [← cst16_off50_ro.2]; exact roDataAtomLoaded_noRelocs cst16_off50_ro.1 rfl
  have h90 : RODataAtomLoaded cst16_off90Atom pl ⊢
      ptsTo (pl.atomAddr cst16_off90Atom.id) .discarded (leBytes128 f128Sixteenth) := by
    rw [← cst16_off90_ro.2]; exact roDataAtomLoaded_noRelocs cst16_off90_ro.1 rfl
  exact sepConj_mono (Entails.refl _)
    (sepConj_mono h0 (sepConj_mono h10 (sepConj_mono h30 (sepConj_mono h50 h90))))

private theorem word64_pair_lo_fh (a b : BitVec 64) :
    word64OfBytesLE (readSlice (leBytes64 a ++ leBytes64 b) 0 16) 0 = a := by
  have htake : readSlice (leBytes64 a ++ leBytes64 b) 0 16 = leBytes64 a ++ leBytes64 b := by
    simp only [readSlice, List.drop_zero]
    exact List.take_of_length_le (by simp [AtomSep.Pure.leBytes64_length])
  rw [htake]; exact word64OfBytesLE_append_leBytes64_zero a (leBytes64 b)

private theorem word64_pair_hi_fh (a b : BitVec 64) :
    word64OfBytesLE (readSlice (leBytes64 a ++ leBytes64 b) 0 16) 8 = b := by
  have htake : readSlice (leBytes64 a ++ leBytes64 b) 0 16 = leBytes64 a ++ leBytes64 b := by
    simp only [readSlice, List.drop_zero]
    exact List.take_of_length_le (by simp [AtomSep.Pure.leBytes64_length])
  rw [htake, word64OfBytesLE_append_leBytes64_eight, AtomSep.Pure.word64OfBytesLE_leBytes64]

private theorem word128_leBytes128_fh (v : BitVec 128) :
    word128OfBytesLE (readSlice (leBytes128 v) 0 16) 0 = v := by
  have htake : readSlice (leBytes128 v) 0 16 = leBytes128 v := by
    simp only [readSlice, List.drop_zero]
    exact List.take_of_length_le (by simp)
  rw [htake]; exact AtomSep.Pure.word128OfBytesLE_leBytes128 v

private theorem word64_leBytes64_fh (v : BitVec 64) :
    word64OfBytesLE (readSlice (leBytes64 v) 0 8) 0 = v := by
  have htake : readSlice (leBytes64 v) 0 8 = leBytes64 v := by
    simp only [readSlice, List.drop_zero]
    exact List.take_of_length_le (by simp [AtomSep.Pure.leBytes64_length])
  rw [htake]; exact AtomSep.Pure.word64OfBytesLE_leBytes64 v

private theorem word32_leBytes32_fh (v : BitVec 32) :
    word32OfBytesLE (readSlice (leBytes32 v) 0 4) 0 = v := by
  have htake : readSlice (leBytes32 v) 0 4 = leBytes32 v := by
    simp only [readSlice, List.drop_zero]
    exact List.take_of_length_le (by simp [leBytes32])
  rw [htake]; exact AtomSep.Pure.word32OfBytesLE_leBytes32 v

private theorem leBytes64_zero_pair :
    leBytes64 0#64 ++ leBytes64 0#64 = leBytes128 0#128 := by decide

private theorem sp_sub_0xb0_align16 {sp : BitVec 64} (hsp0 : sp.toNat % 16 = 0) :
    (sp - 0xb0#64).toNat % 16 = 0 := by bv_omega

private theorem truncate32_zext64_fh (x : BitVec 32) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 x) = x := by bv_omega

private theorem truncate64_eq_extractLsb'_fh (v : BitVec 128) :
    BitVec.truncate 64 v = v.extractLsb' 0 64 := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate, BitVec.extractLsb']

private theorem extractLsb64_zext128_fh (v : BitVec 64) :
    BitVec.extractLsb' 0 64 (BitVec.zeroExtend 128 v) = v := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.extractLsb']; exact v.isLt

private theorem truncate64_zext128_fh (v : BitVec 64) :
    BitVec.truncate 64 (BitVec.zeroExtend 128 v) = v := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate]

private theorem and_one_eq_zero_of_lsb_false_fh (x : BitVec 32) (h : x.getLsbD 0 = false) :
    (x &&& 1#32) = 0#32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
  cases i with
  | zero => rw [h]; rfl
  | succ k =>
    have h1 : (1#32 : BitVec 32).getLsbD (k + 1) = false := by
      simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.reducePow, Nat.one_mod,
        Nat.testBit, Nat.shiftRight_eq_div_pow]
      rw [Nat.div_eq_of_lt (Nat.one_lt_two_pow (Nat.succ_ne_zero k))]; rfl
    simp [h1]

private theorem and_one_ne_zero_of_lsb_true_fh (x : BitVec 32) (h : x.getLsbD 0 = true) :
    (x &&& 1#32) ≠ 0#32 := by
  intro heq
  have h0 := congrArg (fun v : BitVec 32 => v.getLsbD 0) heq
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero] at h0
  rw [h] at h0; cases h0

private theorem sub64_toInt_fh (e2N : BitVec 64) (emin : BitVec 32)
    (h1 : -20000 ≤ e2N.toInt ∧ e2N.toInt ≤ 20000) (h2 : -20000 ≤ emin.toInt ∧ emin.toInt ≤ 0) :
    (e2N + 0x20#64 - BitVec.signExtend 64 emin).toInt = e2N.toInt + 32 - emin.toInt := by
  have hse : (BitVec.signExtend 64 emin).toInt = emin.toInt := BitVec.toInt_signExtend_of_le (by omega)
  have hadd : (e2N + 0x20#64).toInt = e2N.toInt + 32 := by
    rw [BitVec.toInt_add, show (0x20#64 : BitVec 64).toInt = 32 from rfl]
    exact Int.bmod_eq_of_le (by omega) (by omega)
  rw [BitVec.toInt_sub, hadd, hse]
  exact Int.bmod_eq_of_le (by omega) (by omega)

private theorem bitsSub_u32_eq_fh (e2N : BitVec 64) (emin : BitVec 32)
    (h1 : -20000 ≤ e2N.toInt ∧ e2N.toInt ≤ 20000) (h2 : -20000 ≤ emin.toInt ∧ emin.toInt ≤ 0) :
    (BitVec.truncate 32 e2N - emin) + 0x20#32 = BitVec.ofInt 32 (e2N.toInt + 32 - emin.toInt) := by
  apply BitVec.eq_of_toInt_eq
  have htr : (BitVec.truncate 32 e2N).toInt = e2N.toInt := by
    rw [BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond]
    simp only [BitVec.truncate, BitVec.toNat_setWidth]
    by_cases hneg : 2 * e2N.toNat < 2 ^ 64
    · have hlt : e2N.toNat ≤ 20000 := by
        rw [BitVec.toInt_eq_toNat_cond] at h1; split at h1 <;> omega
      have hmod : e2N.toNat % 2 ^ 32 = e2N.toNat := Nat.mod_eq_of_lt (by omega)
      rw [hmod]; split <;> omega
    · have hge : 2 ^ 64 - 20000 ≤ e2N.toNat := by
        rw [BitVec.toInt_eq_toNat_cond] at h1; split at h1 <;> omega
      have hlt64 := e2N.isLt
      have hmod : e2N.toNat % 2 ^ 32 = e2N.toNat - (2 ^ 64 - 2 ^ 32) := by
        have hEq : e2N.toNat = (2 ^ 32 - 1) * 2 ^ 32 + (e2N.toNat - (2 ^ 64 - 2 ^ 32)) := by omega
        conv => lhs; rw [hEq]
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      rw [hmod]; split <;> omega
  have hsub : (BitVec.truncate 32 e2N - emin).toInt = e2N.toInt - emin.toInt := by
    rw [BitVec.toInt_sub, htr]
    exact Int.bmod_eq_of_le (by omega) (by omega)
  rw [BitVec.toInt_add, hsub, show (0x20#32 : BitVec 32).toInt = 32 from rfl, BitVec.toInt_ofInt]
  rw [Int.bmod_eq_of_le (by omega) (by omega), Int.bmod_eq_of_le (by omega) (by omega)]
  omega

private theorem bitsSub_toInt_fh (e2N : BitVec 64) (emin : BitVec 32)
    (h1 : -20000 ≤ e2N.toInt ∧ e2N.toInt ≤ 20000) (h2 : -20000 ≤ emin.toInt ∧ emin.toInt ≤ 0) :
    (BitVec.ofInt 32 (e2N.toInt + 32 - emin.toInt)).toInt = e2N.toInt + 32 - emin.toInt := by
  rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)

private theorem toInt_lt_zero_of_msb_true_fh (x : BitVec 32) (h : x.msb = true) : x.toInt < 0 := by
  rw [BitVec.msb_eq_toInt] at h; exact of_decide_eq_true h

private theorem toInt_nonneg_of_msb_false_fh (x : BitVec 32) (h : x.msb = false) : 0 ≤ x.toInt := by
  rw [BitVec.msb_eq_toInt] at h; have h1 := of_decide_eq_false h; omega

private theorem shl1_add1_bit_fh (x : BitVec 32) (k : Nat) (hk : 1 ≤ k) (hklt : k < 32)
    (h : (x <<< 1).getLsbD k = true) : ((x <<< 1) + 1#32).getLsbD k = true := by
  have heven : (x <<< 1).toNat % 2 = 0 := by
    simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  have hlt : (x <<< 1).toNat < 2 ^ 32 - 1 := by have := (x <<< 1).isLt; omega
  have htoNat : ((x <<< 1) + 1#32).toNat = (x <<< 1).toNat + 1 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  simp only [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow] at h ⊢
  rw [htoNat]
  have h2div : 2 ∣ 2 ^ k := by
    cases k with
    | zero => omega
    | succ m => exact ⟨2 ^ m, by rw [Nat.pow_succ, Nat.mul_comm]⟩
  have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  have hrem_even : ((x <<< 1).toNat % 2 ^ k) % 2 = 0 := by
    rw [Nat.mod_mod_of_dvd _ h2div]; exact heven
  have hrem_lt : (x <<< 1).toNat % 2 ^ k < 2 ^ k := Nat.mod_lt _ hpos
  have hpow_even : (2 ^ k) % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp h2div
  have hmod : (x <<< 1).toNat % 2 ^ k + 1 < 2 ^ k := by omega
  have hdiv : ((x <<< 1).toNat + 1) / 2 ^ k = (x <<< 1).toNat / 2 ^ k := by
    have hsplit : (x <<< 1).toNat + 1 = 2 ^ k * ((x <<< 1).toNat / 2 ^ k) + ((x <<< 1).toNat % 2 ^ k + 1) := by
      have := Nat.div_add_mod (x <<< 1).toNat (2 ^ k); omega
    rw [hsplit, Nat.mul_add_div hpos, Nat.div_eq_of_lt hmod, Nat.add_zero]
  rw [hdiv]; exact h

private theorem e2_sub1_toInt_fh (e2 : BitVec 64) (h : -20000 ≤ e2.toInt ∧ e2.toInt ≤ 20000) :
    (e2 - 1#64).toInt = e2.toInt - 1 := by
  rw [BitVec.toInt_sub, show (1#64 : BitVec 64).toInt = 1 from rfl]
  exact Int.bmod_eq_of_le (by omega) (by omega)

private theorem neg_emin_sext64_fh (emin : BitVec 32) (h : -17000 ≤ emin.toInt ∧ emin.toInt ≤ 0) :
    (BitVec.signExtend 64 (0#32 - emin)).toInt = -emin.toInt := by
  rw [BitVec.toInt_signExtend_of_le (by omega), BitVec.toInt_sub,
    show (0#32 : BitVec 32).toInt = 0 from rfl]
  rw [Int.bmod_eq_of_le (by omega) (by omega)]; omega

private theorem sub226_sext64_fh (emin : BitVec 32) (h : -17000 ≤ emin.toInt ∧ emin.toInt ≤ 0) :
    (BitVec.signExtend 64 (emin - 0xe2#32)).toInt = emin.toInt - 226 := by
  rw [BitVec.toInt_signExtend_of_le (by omega), BitVec.toInt_sub,
    show (0xe2#32 : BitVec 32).toInt = 226 from rfl]
  exact Int.bmod_eq_of_le (by omega) (by omega)

private theorem rpos_sub_one_fh (rpos : BitVec 64) (a b : Nat) (hb : 1 ≤ b) :
    rpos + BitVec.ofNat 64 (a + b) - 1#64 = rpos + BitVec.ofNat 64 (a + (b - 1)) := by
  have : a + (b - 1) + 1 = a + b := by omega
  bv_omega

private theorem rpos_add_add_fh (rpos : BitVec 64) (a b : Nat) :
    rpos + BitVec.ofNat 64 a + BitVec.ofNat 64 b = rpos + BitVec.ofNat 64 (a + b) := by bv_omega

private theorem zext32_eq_70_fh (x : BitVec 8) (h : BitVec.zeroExtend 32 x = 0x70#32) :
    x = 0x70#8 := by bv_omega

private theorem add_ofNat_lt_fh (rpos : BitVec 64) (n len : Nat) (hle : n ≤ len)
    (hbd : rpos.toNat + len ≤ 2 ^ 64) :
    (rpos + BitVec.ofNat 64 n).toNat + (len - n) ≤ 2 ^ 64 := by bv_omega

private theorem option_getD_ite_some_fh {P : Prop} [Decidable P] (a b : BitVec 32) :
    (if P then some a else none).getD b = if P then a else b := by
  split <;> rfl

private theorem mem_zero_drop_lt_fh (bs : List (BitVec 8)) (idx : Nat) (h : 0#8 ∈ bs.drop idx) :
    idx < bs.length := by
  by_cases hlt : idx < bs.length
  · exact hlt
  · have hnil : bs.drop idx = [] := List.drop_eq_nil_of_le (by omega)
    rw [hnil] at h; cases h

private theorem mem_zero_drop_succ_fh {bs : List (BitVec 8)} {idx : Nat}
    (hlt : idx < bs.length) (hZero : 0#8 ∈ bs.drop idx) (hne : bs[idx]'hlt ≠ 0#8) :
    0#8 ∈ bs.drop (idx + 1) := by
  rw [List.drop_eq_getElem_cons hlt] at hZero
  rcases List.mem_cons.mp hZero with h0 | htail
  · exact absurd h0.symm hne
  · exact htail

private theorem scanexpHasStop_of_mem_zero {bs : List (BitVec 8)} (h : 0#8 ∈ bs) :
    ScanexpHasStop bs := by
  cases bs with
  | nil => cases h
  | cons b0 rest =>
    unfold ScanexpHasStop
    by_cases hsign : b0 = 0x2b#8 ∨ b0 = 0x2d#8
    · simp only [hsign, ↓reduceIte]
      have hne : b0 ≠ 0#8 := by rcases hsign with rfl | rfl <;> decide
      have hrest : 0#8 ∈ rest := by
        rcases List.mem_cons.mp h with h0 | hr
        · exact absurd h0.symm hne
        · exact hr
      exact ⟨0#8, hrest, by decide⟩
    · simp only [hsign, ↓reduceIte]
      exact ⟨0#8, h, by decide⟩

private theorem ptsTo_focus_byte_fh (base : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (idx : Nat) (hlt : idx < bs.length) (hbd : base.toNat + bs.length ≤ 2 ^ 64) :
    ptsTo base dq bs ⊢
      ptsTo (base + BitVec.ofNat 64 idx) dq [bs[idx]'hlt] ∗
      sepExists fun R => R ∗
        ⌜ptsTo (base + BitVec.ofNat 64 idx) dq [bs[idx]'hlt] ∗ R ⊢ ptsTo base dq bs⌝ := by
  have hSplit : bs = bs.take idx ++ ([bs[idx]'hlt] ++ bs.drop (idx + 1)) := by
    have h1 := (List.take_append_drop idx bs).symm
    rw [List.drop_eq_getElem_cons hlt] at h1; exact h1
  have hLenTake : (bs.take idx).length = idx := by simp [List.length_take]; omega
  have hLenRest : (bs.drop (idx + 1)).length = bs.length - (idx + 1) := by simp [List.length_drop]
  have h1 : ptsTo base dq bs =
      ptsTo base dq (bs.take idx) ∗
      ptsTo (base + BitVec.ofNat 64 idx) dq [bs[idx]'hlt] ∗
      ptsTo (base + BitVec.ofNat 64 (idx + 1)) dq (bs.drop (idx + 1)) := by
    rw [show ptsTo base dq bs = ptsTo base dq (bs.take idx ++ ([bs[idx]'hlt] ++ bs.drop (idx + 1))) from
      congrArg (ptsTo base dq) hSplit]
    rw [ptsTo_append (by simp only [List.length_append, List.length_singleton, hLenTake, hLenRest]; omega), hLenTake,
        ptsTo_append (by simp only [List.length_singleton, hLenRest]; bv_omega)]
    rw [List.length_singleton, show base + BitVec.ofNat 64 idx + BitVec.ofNat 64 1 =
        base + BitVec.ofNat 64 (idx + 1) by bv_omega]
  rw [h1]
  let R := ptsTo base dq (bs.take idx) ∗ ptsTo (base + BitVec.ofNat 64 (idx + 1)) dq (bs.drop (idx + 1))
  refine Entails.trans (by dsimp only [R]; sep_perm : _ ⊢ ptsTo (base + BitVec.ofNat 64 idx) dq [bs[idx]'hlt] ∗ R)
    (sepConj_mono (Entails.refl _) (Entails.trans ?_ (sepExists_intro _ R)))
  refine Entails.trans (by sep_perm : _ ⊢ R ∗ emp)
    (sepConj_mono (Entails.refl _) (pure_intro (by dsimp only [R]; sep_perm)))

private theorem ptsTo_split_drop_fh (base : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (idx : Nat) (hle : idx ≤ bs.length) (hbd : base.toNat + bs.length ≤ 2 ^ 64) :
    ptsTo base dq bs =
      ptsTo base dq (bs.take idx) ∗ ptsTo (base + BitVec.ofNat 64 idx) dq (bs.drop idx) := by
  have hSplit : bs = bs.take idx ++ bs.drop idx := (List.take_append_drop idx bs).symm
  have hLenTake : (bs.take idx).length = idx := by simp [List.length_take]; omega
  have hLenDrop : (bs.drop idx).length = bs.length - idx := by simp [List.length_drop]
  rw [show ptsTo base dq bs = ptsTo base dq (bs.take idx ++ bs.drop idx) from congrArg (ptsTo base dq) hSplit]
  rw [ptsTo_append (by simp only [hLenTake, hLenDrop]; omega), hLenTake]

private theorem ubfm_beq_self_fh : (Arm64.BitfieldOp.UBFM == Arm64.BitfieldOp.UBFM) = true := rfl

private theorem sbfm_beq_ubfm_fh : (Arm64.BitfieldOp.UBFM == Arm64.BitfieldOp.SBFM) = false := rfl

/-- Standard hexfloat postcondition predicate (handles both normal return and `didResetShlim` reset). -/
@[expose] public def hexPostPred (f rpos shend shlim tp : BitVec 64)
    (dqBuf dqShend dqShlim : Dfrac) (bs : List (BitVec 8))
    (oldErrno : BitVec 32) (baseCons : Nat) (res : FloatscanResult)
    (PSh QSh P : SepProp) : SepProp :=
  ptsTo rpos dqBuf bs ∗
  tpidrOwn .discarded tp ∗
  ptsTo (tp - 0xa4#64) .full (leBytes32 (res.errnoOpt.getD oldErrno)) ∗
  (if res.didResetShlim then QSh
   else
     ptsTo (f + 0x08#64) .full (leBytes64 (rpos + BitVec.ofNat 64 (baseCons + res.consumed))) ∗
     ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
     ptsTo (f + 0xc0#64) dqShlim (leBytes64 shlim) ∗ PSh) ∗ P

/-! ## 3. Shared Epilogue (`+0234..+0244`) & Hex Epilogue (`+0730..+0738`) -/

public theorem floatscan_ret_234_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hPl : FloatscanHexPlacement pl)
    (rb0 rbE : MachineRegs) (retV0 : BitVec 128)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_le : 0xb0 ≤ rb0.sp.toNat)
    (hsp : rbE.sp = rb0.sp - 0xb0#64)
    (hv0 : rbE.simd.v0 = retV0)
    (hcs : CalleeSavedPreserved rb0 { rbE with
      x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21, x22 := rb0.x22,
      x27 := rb0.x27, x28 := rb0.x28, x29 := rb0.x29, sp := rb0.sp })
    (cap : Nat) (P : SepProp) :
    Reaches onExit (pl.symAddr "__floatscan" + 0x234#64)
      (floatscanCodeOnlyCtx pl ∗ regsOwn rbE ∗
        StackBelow (rb0.sp - 0xb0#64) cap ∗
        ptsTo (rb0.sp - 0xb0#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        ptsTo (rb0.sp - 0xa0#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
        ptsTo (rb0.sp - 0x90#64) .full (leBytes64 rb0.x21 ++ leBytes64 rb0.x22) ∗
        ptsToUninit (rb0.sp - 0x80#64) 32 ∗
        ptsTo (rb0.sp - 0x60#64) .full (leBytes64 rb0.x27 ++ leBytes64 rb0.x28) ∗
        ptsToUninit (rb0.sp - 0x50#64) 80 ∗ P)
      fun pc' =>
        ⌜pc' = rb0.x30⌝ ∗
        sepExists fun rb' =>
          ⌜CalleeSavedPreserved rb0 rb' ∧ rb'.simd.v0 = retV0⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp (cap + 0xb0) ∗ P := by
  rw [hPl.1]; unfold floatscanCodeOnlyCtx
  have hrbE : rbE = { rbE with sp := rb0.sp - 0xb0#64 } := by
    cases rbE; simp only [MachineRegs.mk.injEq, true_and, and_true]; exact hsp
  sep_apply (Entails.of_eq (congrArg regsOwn hrbE))
  have hPairLen : ∀ a b : BitVec 64, (leBytes64 a ++ leBytes64 b).length = 16 := by
    intro a b; simp [AtomSep.Pure.leBytes64_length]
  sym_steps 4
  simp only [word64_pair_lo_fh, word64_pair_hi_fh]
  sep_apply (stackFrame_ptsTo_to_uninit_len (addr := rb0.sp - 0xa0#64)
    (bs := leBytes64 rb0.x19 ++ leBytes64 rb0.x20) (len := 16) (hPairLen _ _))
  sep_apply (stackFrame_ptsTo_to_uninit_len (addr := rb0.sp - 0x90#64)
    (bs := leBytes64 rb0.x21 ++ leBytes64 rb0.x22) (len := 16) (hPairLen _ _))
  sep_apply (stackFrame_ptsTo_to_uninit_len (addr := rb0.sp - 0x60#64)
    (bs := leBytes64 rb0.x27 ++ leBytes64 rb0.x28) (len := 16) (hPairLen _ _))
  sep_apply (stackFrame_ptsTo_to_uninit_len (addr := rb0.sp - 0xb0#64)
    (bs := leBytes64 rb0.x29 ++ leBytes64 rb0.x30) (len := 16) (hPairLen _ _))
  stack_frame join (rb0.sp - 0xb0#64)
  sym_stack_free
  sym_steps 1
  sym_bind_regs rbRet
  refine Reaches.mono_post (fun pc' => by
    refine pure_sepConj_elim_left fun hpc => ?_
    refine Entails.trans (by sep_perm : _ ⊢ emp ∗ _) (sepConj_mono (pure_intro hpc) ?_)
    refine Entails.trans ?_ (sepExists_intro _ rbRet)
    refine Entails.trans (by sep_perm : _ ⊢ emp ∗ _) (sepConj_mono (pure_intro ?_) (by sep_perm))
    exact ⟨{ x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
             x23_eq := hcs.x23_eq, x24_eq := hcs.x24_eq, x25_eq := hcs.x25_eq, x26_eq := hcs.x26_eq,
             x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
             d8_eq := hcs.d8_eq, d9_eq := hcs.d9_eq, d10_eq := hcs.d10_eq, d11_eq := hcs.d11_eq,
             d12_eq := hcs.d12_eq, d13_eq := hcs.d13_eq, d14_eq := hcs.d14_eq, d15_eq := hcs.d15_eq }, hv0⟩)
    (Reaches.refl _ _ _)

private theorem hex_ret_730_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hPl : FloatscanHexPlacement pl)
    (pcOff : BitVec 64) (hPc : pcOff = 0x730#64 ∨ pcOff = 0x780#64 ∨ pcOff = 0x814#64)
    (rb0 rbE : MachineRegs) (retV0 : BitVec 128)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_le : 0xb0 ≤ rb0.sp.toNat)
    (hsp : rbE.sp = rb0.sp - 0xb0#64)
    (hv0 : rbE.simd.v0 = retV0)
    (hcs : CalleeSavedPreserved rb0 { rbE with
      x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21, x22 := rb0.x22,
      x23 := rb0.x23, x24 := rb0.x24, x25 := rb0.x25, x26 := rb0.x26,
      x27 := rb0.x27, x28 := rb0.x28, x29 := rb0.x29, sp := rb0.sp })
    (cap : Nat) (P : SepProp) :
    Reaches onExit (pl.atomAddr floatscanAtom.id + pcOff)
      (CodeAtomLoaded floatscanAtom pl ∗ regsOwn rbE ∗
        StackBelow (rb0.sp - 0xb0#64) cap ∗
        ptsTo (rb0.sp - 0xb0#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        ptsTo (rb0.sp - 0xa0#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
        ptsTo (rb0.sp - 0x90#64) .full (leBytes64 rb0.x21 ++ leBytes64 rb0.x22) ∗
        ptsTo (rb0.sp - 0x80#64) .full (leBytes64 rb0.x23 ++ leBytes64 rb0.x24) ∗
        ptsTo (rb0.sp - 0x70#64) .full (leBytes64 rb0.x25 ++ leBytes64 rb0.x26) ∗
        ptsTo (rb0.sp - 0x60#64) .full (leBytes64 rb0.x27 ++ leBytes64 rb0.x28) ∗
        ptsToUninit (rb0.sp - 0x50#64) 80 ∗ P)
      fun pc' =>
        ⌜pc' = rb0.x30⌝ ∗
        sepExists fun rb' =>
          ⌜CalleeSavedPreserved rb0 rb' ∧ rb'.simd.v0 = retV0⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp (cap + 0xb0) ∗ P := by
  have hrbE : rbE = { rbE with sp := rb0.sp - 0xb0#64 } := by
    cases rbE; simp only [MachineRegs.mk.injEq, true_and, and_true]; exact hsp
  sep_apply (Entails.of_eq (congrArg regsOwn hrbE))
  rcases hPc with rfl | rfl | rfl <;>
  · sym_steps 3
    sep_apply (stackFrame_ptsTo_to_uninit_len (addr := rb0.sp - 0x80#64)
      (bs := leBytes64 rb0.x23 ++ leBytes64 rb0.x24) (len := 16) (by simp [AtomSep.Pure.leBytes64_length]))
    sep_apply (stackFrame_ptsTo_to_uninit_len (addr := rb0.sp - 0x70#64)
      (bs := leBytes64 rb0.x25 ++ leBytes64 rb0.x26) (len := 16) (by simp [AtomSep.Pure.leBytes64_length]))
    have hJoin32 : ptsToUninit (rb0.sp - 0x80#64) 16 ∗ ptsToUninit (rb0.sp - 0x70#64) 16 =
        ptsToUninit (rb0.sp - 0x80#64) 32 := by
      have h := ptsToUninit_split (rb0.sp - 0x80#64) 16 16 (by bv_omega)
      rw [show rb0.sp - 0x80#64 + BitVec.ofNat 64 16 = rb0.sp - 0x70#64 by bv_omega] at h
      exact h.symm
    sym_bind_regs rb234
    have hPc234 : pl.atomAddr floatscanAtom.id + 0x234#64 = pl.symAddr "__floatscan" + 0x234#64 := by
      rw [hPl.1]
    rw [hPc234]
    exact Reaches.mono_pre (by unfold floatscanCodeOnlyCtx; rw [← hJoin32]; sep_perm)
      (floatscan_ret_234_ok onExit pl hPl rb0 rb234 retV0 hsp0 hsp_le rfl hv0
        { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
          x23_eq := word64_pair_lo_fh rb0.x23 rb0.x24,
          x24_eq := word64_pair_hi_fh rb0.x23 rb0.x24,
          x25_eq := word64_pair_lo_fh rb0.x25 rb0.x26,
          x26_eq := word64_pair_hi_fh rb0.x25 rb0.x26,
          x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
          d8_eq := hcs.d8_eq, d9_eq := hcs.d9_eq, d10_eq := hcs.d10_eq, d11_eq := hcs.d11_eq,
          d12_eq := hcs.d12_eq, d13_eq := hcs.d13_eq, d14_eq := hcs.d14_eq, d15_eq := hcs.d15_eq }
        cap P)

public theorem floatscan_hex_ret_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hPl : FloatscanHexPlacement pl)
    (pcOff : BitVec 64) (hPc : pcOff = 0x730#64 ∨ pcOff = 0x780#64 ∨ pcOff = 0x814#64)
    (rb0 rbE : MachineRegs) (retV0 : BitVec 128)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_le : 0xb0 ≤ rb0.sp.toNat)
    (hsp : rbE.sp = rb0.sp - 0xb0#64)
    (hv0 : rbE.simd.v0 = retV0)
    (hcs : CalleeSavedPreserved rb0 { rbE with
      x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21, x22 := rb0.x22,
      x23 := rb0.x23, x24 := rb0.x24, x25 := rb0.x25, x26 := rb0.x26,
      x27 := rb0.x27, x28 := rb0.x28, x29 := rb0.x29, sp := rb0.sp })
    (cap : Nat) (P : SepProp) :
    Reaches onExit (pl.symAddr "__floatscan" + pcOff)
      (floatscanHexCodeCtx pl ∗ regsOwn rbE ∗
        StackBelow (rb0.sp - 0xb0#64) cap ∗
        ptsTo (rb0.sp - 0xb0#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        ptsTo (rb0.sp - 0xa0#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
        ptsTo (rb0.sp - 0x90#64) .full (leBytes64 rb0.x21 ++ leBytes64 rb0.x22) ∗
        ptsTo (rb0.sp - 0x80#64) .full (leBytes64 rb0.x23 ++ leBytes64 rb0.x24) ∗
        ptsTo (rb0.sp - 0x70#64) .full (leBytes64 rb0.x25 ++ leBytes64 rb0.x26) ∗
        ptsTo (rb0.sp - 0x60#64) .full (leBytes64 rb0.x27 ++ leBytes64 rb0.x28) ∗
        ptsToUninit (rb0.sp - 0x50#64) 80 ∗ P)
      fun pc' =>
        ⌜pc' = rb0.x30⌝ ∗
        sepExists fun rb' =>
          ⌜CalleeSavedPreserved rb0 rb' ∧ rb'.simd.v0 = retV0⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp (cap + 0xb0) ∗ P := by
  rw [hPl.1]
  exact Reaches.mono_pre (by unfold floatscanHexCodeCtx; sep_frame)
    (hex_ret_730_ok onExit pl hPl pcOff hPc rb0 rbE retV0 hsp0 hsp_le hsp hv0 hcs cap P)

/-! ## 4. Rounding, `ERANGE`, and `scalbnl` Tail-Call (`+0880..+09a8`) -/

private theorem hex_round_880_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ops : F128Ops} {addStk subStk mulStk : Nat}
    (hPl : FloatscanHexPlacement pl)
    (C : FloatscanHexCallees onExit pl ops addStk subStk mulStk)
    (tp : BitVec 64) (oldErrno : BitVec 32)
    (bits emin sign mantN : BitVec 32) (fracN : BitVec 128) (e2N : BitVec 64)
    (hE2Sub : -20000 ≤ e2N.toInt ∧ e2N.toInt ≤ 20000)
    (hEmin : -20000 ≤ emin.toInt ∧ emin.toInt ≤ 0)
    (rb0 rbR : MachineRegs) (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_le : 0xb0 ≤ rb0.sp.toNat)
    (cap : Nat) (hCap : hexCalleeStk addStk subStk mulStk 0 ≤ cap)
    (hsp : rbR.sp = rb0.sp - 0xb0#64)
    (hx19 : rbR.x19 = e2N)
    (hx21 : BitVec.truncate 32 rbR.x21 = bits)
    (hx22 : BitVec.truncate 32 rbR.x22 = emin)
    (hx26 : BitVec.truncate 32 rbR.x26 = mantN)
    (hx27 : BitVec.truncate 32 rbR.x27 = sign)
    (hcs : CalleeSavedPreserved rb0 { rbR with
      x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21, x22 := rb0.x22,
      x23 := rb0.x23, x24 := rb0.x24, x25 := rb0.x25, x26 := rb0.x26,
      x27 := rb0.x27, x28 := rb0.x28, x29 := rb0.x29, sp := rb0.sp })
    (P : SepProp) :
    let bitsSub := e2N.toInt + 32 - emin.toInt
    let bits' : BitVec 32 :=
      if bits.toInt ≤ bitsSub then bits
      else if bitsSub < 0 then 0#32
      else BitVec.ofInt 32 bitsSub
    let roundTerm :=
      if 112 < bits'.toInt then 0#128
      else
        let r1 := f64ToF128 (scalbnF64Model 0x3ff0000000000000#64 (144#32 - bits'))
        f128Copysign r1 (f128OfInt32 sign)
    let (mantR, fracR) :=
      if bits'.toInt ≤ 31 ∧ f128CmpLe fracN 0#128 ≠ 0#32 ∧ (mantN &&& 1#32) = 0#32 then
        (mantN + 1#32, 0#128)
      else (mantN, fracN)
    let signF := f128OfInt32 sign
    let yFrac := ops.mulFn signF fracR
    let yMant := ops.mulFn (f128OfUInt32 mantR) signF
    let yFinal := ops.subFn (ops.addFn (ops.addFn yMant roundTerm) yFrac) roundTerm
    let isErr := f128CmpLe yFinal 0#128 = 0#32
    Reaches onExit (pl.atomAddr floatscanAtom.id + 0x880#64)
      (CodeAtomLoaded floatscanAtom pl ∗ C.ctx ∗ regsOwn rbR ∗
        StackBelow (rb0.sp - 0xb0#64) cap ∗
        ptsTo (rb0.sp - 0xb0#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        ptsTo (rb0.sp - 0xa0#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
        ptsTo (rb0.sp - 0x90#64) .full (leBytes64 rb0.x21 ++ leBytes64 rb0.x22) ∗
        ptsTo (rb0.sp - 0x80#64) .full (leBytes64 rb0.x23 ++ leBytes64 rb0.x24) ∗
        ptsTo (rb0.sp - 0x70#64) .full (leBytes64 rb0.x25 ++ leBytes64 rb0.x26) ∗
        ptsTo (rb0.sp - 0x60#64) .full (leBytes64 rb0.x27 ++ leBytes64 rb0.x28) ∗
        ptsToUninit (rb0.sp - 0x50#64) 16 ∗
        ptsTo (rb0.sp - 0x40#64) .full (leBytes128 fracN) ∗
        ptsToUninit (rb0.sp - 0x30#64) 48 ∗
        tpidrOwn .discarded tp ∗
        ptsTo (tp - 0xa4#64) .full (leBytes32 oldErrno) ∗ P)
      fun pc' =>
        ⌜pc' = rb0.x30⌝ ∗
        sepExists fun rb' =>
          ⌜CalleeSavedPreserved rb0 rb' ∧
            rb'.simd.v0 = scalbnlModel ops.mulFn yFinal (BitVec.truncate 32 e2N)⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp (cap + 0xb0) ∗
          tpidrOwn .discarded tp ∗
          ptsTo (tp - 0xa4#64) .full (leBytes32 (if isErr then 34#32 else oldErrno)) ∗ P := by
  have ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        hv8b4, hv8c0, hv8d0, hv8d8, hv8f4, hv914, hv920, hv92c, hv938, hv940,
        hv94c, hv954, hv960, hv968, hv994⟩ := hPl
  have hsp16 : (rb0.sp - 0xb0#64).toNat % 16 = 0 := sp_sub_0xb0_align16 hsp0
  have hCapGe : hexCalleeStk addStk subStk mulStk 0 ≤ cap := hCap
  dsimp only [hexCalleeStk] at hCapGe
  let bitsSub := e2N.toInt + 32 - emin.toInt
  let bits' : BitVec 32 :=
    if bits.toInt ≤ bitsSub then bits
    else if bitsSub < 0 then 0#32
    else BitVec.ofInt 32 bitsSub
  let roundTerm :=
    if 112 < bits'.toInt then 0#128
    else
      let r1 := f64ToF128 (scalbnF64Model 0x3ff0000000000000#64 (144#32 - bits'))
      f128Copysign r1 (f128OfInt32 sign)
  let pairR : BitVec 32 × BitVec 128 :=
    if bits'.toInt ≤ 31 ∧ f128CmpLe fracN 0#128 ≠ 0#32 ∧ (mantN &&& 1#32) = 0#32 then
      (mantN + 1#32, 0#128)
    else (mantN, fracN)
  let mantR := pairR.1
  let fracR := pairR.2
  let signF := f128OfInt32 sign
  let yFrac := ops.mulFn signF fracR
  let yMant := ops.mulFn (f128OfUInt32 mantR) signF
  let yFinal := ops.subFn (ops.addFn (ops.addFn yMant roundTerm) yFrac) roundTerm
  let isErr := f128CmpLe yFinal 0#128 = 0#32
  -- Shared continuation from `+08e4` with `[sp+0x80] = roundTerm` and `w21 = bits'`
  have hAt8e4 : ∀ (rbM : MachineRegs),
      rbM.sp = rb0.sp - 0xb0#64 →
      rbM.x19 = e2N →
      BitVec.truncate 32 rbM.x21 = bits' →
      BitVec.truncate 32 rbM.x26 = mantN →
      BitVec.truncate 32 rbM.x27 = sign →
      CalleeSavedPreserved rb0 { rbM with
        x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21, x22 := rb0.x22,
        x23 := rb0.x23, x24 := rb0.x24, x25 := rb0.x25, x26 := rb0.x26,
        x27 := rb0.x27, x28 := rb0.x28, x29 := rb0.x29, sp := rb0.sp } →
      Reaches onExit (pl.atomAddr floatscanAtom.id + 0x8e4#64)
        (CodeAtomLoaded floatscanAtom pl ∗ C.ctx ∗ regsOwn rbM ∗
          StackBelow (rb0.sp - 0xb0#64) cap ∗
          ptsTo (rb0.sp - 0xb0#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
          ptsTo (rb0.sp - 0xa0#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
          ptsTo (rb0.sp - 0x90#64) .full (leBytes64 rb0.x21 ++ leBytes64 rb0.x22) ∗
          ptsTo (rb0.sp - 0x80#64) .full (leBytes64 rb0.x23 ++ leBytes64 rb0.x24) ∗
          ptsTo (rb0.sp - 0x70#64) .full (leBytes64 rb0.x25 ++ leBytes64 rb0.x26) ∗
          ptsTo (rb0.sp - 0x60#64) .full (leBytes64 rb0.x27 ++ leBytes64 rb0.x28) ∗
          ptsToUninit (rb0.sp - 0x50#64) 16 ∗
          ptsTo (rb0.sp - 0x40#64) .full (leBytes128 fracN) ∗
          ptsTo (rb0.sp - 0x30#64) .full (leBytes128 roundTerm) ∗
          ptsToUninit (rb0.sp - 0x20#64) 32 ∗
          tpidrOwn .discarded tp ∗
          ptsTo (tp - 0xa4#64) .full (leBytes32 oldErrno) ∗ P)
        fun pc' =>
          ⌜pc' = rb0.x30⌝ ∗
          sepExists fun rb' =>
            ⌜CalleeSavedPreserved rb0 rb' ∧
              rb'.simd.v0 = scalbnlModel ops.mulFn yFinal (BitVec.truncate 32 e2N)⌝ ∗
            regsOwn rb' ∗ StackBelow rb0.sp (cap + 0xb0) ∗
            tpidrOwn .discarded tp ∗
            ptsTo (tp - 0xa4#64) .full (leBytes32 (if isErr then 34#32 else oldErrno)) ∗ P := by
    intro rbM hspM hx19M hx21M hx26M hx27M hcsM
    -- Continuation from `+0910` with `w26 = mantR`, `[sp+0x70] = fracR`
    have hAt910 : ∀ (rb9 : MachineRegs),
        rb9.sp = rb0.sp - 0xb0#64 →
        rb9.x19 = e2N →
        BitVec.truncate 32 rb9.x26 = mantR →
        BitVec.truncate 32 rb9.x27 = sign →
        CalleeSavedPreserved rb0 { rb9 with
          x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21, x22 := rb0.x22,
          x23 := rb0.x23, x24 := rb0.x24, x25 := rb0.x25, x26 := rb0.x26,
          x27 := rb0.x27, x28 := rb0.x28, x29 := rb0.x29, sp := rb0.sp } →
        Reaches onExit (pl.atomAddr floatscanAtom.id + 0x910#64)
          (CodeAtomLoaded floatscanAtom pl ∗ C.ctx ∗ regsOwn rb9 ∗
            StackBelow (rb0.sp - 0xb0#64) cap ∗
            ptsTo (rb0.sp - 0xb0#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
            ptsTo (rb0.sp - 0xa0#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
            ptsTo (rb0.sp - 0x90#64) .full (leBytes64 rb0.x21 ++ leBytes64 rb0.x22) ∗
            ptsTo (rb0.sp - 0x80#64) .full (leBytes64 rb0.x23 ++ leBytes64 rb0.x24) ∗
            ptsTo (rb0.sp - 0x70#64) .full (leBytes64 rb0.x25 ++ leBytes64 rb0.x26) ∗
            ptsTo (rb0.sp - 0x60#64) .full (leBytes64 rb0.x27 ++ leBytes64 rb0.x28) ∗
            ptsToUninit (rb0.sp - 0x50#64) 16 ∗
            ptsTo (rb0.sp - 0x40#64) .full (leBytes128 fracR) ∗
            ptsTo (rb0.sp - 0x30#64) .full (leBytes128 roundTerm) ∗
            ptsToUninit (rb0.sp - 0x20#64) 32 ∗
            tpidrOwn .discarded tp ∗
            ptsTo (tp - 0xa4#64) .full (leBytes32 oldErrno) ∗ P)
          fun pc' =>
            ⌜pc' = rb0.x30⌝ ∗
            sepExists fun rb' =>
              ⌜CalleeSavedPreserved rb0 rb' ∧
                rb'.simd.v0 = scalbnlModel ops.mulFn yFinal (BitVec.truncate 32 e2N)⌝ ∗
              regsOwn rb' ∗ StackBelow rb0.sp (cap + 0xb0) ∗
              tpidrOwn .discarded tp ∗
              ptsTo (tp - 0xa4#64) .full (leBytes32 (if isErr then 34#32 else oldErrno)) ∗ P := by
      intro rb9 hsp9 hx19_9 hx26_9 hx27_9 hcs9
      have hrb9 : rb9 = { rb9 with sp := rb0.sp - 0xb0#64 } := by
        cases rb9; simp only [MachineRegs.mk.injEq, true_and, and_true]; exact hsp9
      sep_apply (Entails.of_eq (congrArg regsOwn hrb9))
      stack_frame split (rb0.sp - 0x20#64) [16, 16]
      sym_steps 1
      have hCtx : (CodeAtomLoaded floatscanAtom pl ∗ C.ctx) ⊢ C.ctx := by sep_perm
      sym_call (AbiCallOk.mono_ctx hCtx C.hFloatSi)
      have hcs1 := hcs
      sym_open_inv as ⟨hV0_1⟩
      have hSF : rb_ret.simd.v0 = signF := by
        rw [hV0_1]; dsimp only [signF]
        rw [show BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
          BitVec.zeroExtend 64 (BitVec.truncate 32 rb9.x27)) = sign by
          rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) = 0#64 from rfl, BitVec.zero_or,
            truncate32_zext64_fh, hx27_9]]
      sym_steps 2
      rw [hSF]
      sym_call (AbiCallOk.mono_ctx hCtx C.hMul)
      have hcs2 := hcs
      sym_open_inv as ⟨hV0_2⟩
      have hYF : rb_ret.simd.v0 = yFrac := by rw [hV0_2]
      sym_steps 2
      rw [hYF]
      sym_call (AbiCallOk.mono_ctx hCtx C.hFloatUn)
      have hcs3 := hcs
      sym_open_inv as ⟨hV0_3⟩
      have hMF : rb_ret.simd.v0 = f128OfUInt32 mantR := by
        rw [hV0_3]
        rw [show BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
          BitVec.zeroExtend 64 (BitVec.truncate 32 rb9.x26)) = mantR by
          rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) = 0#64 from rfl, BitVec.zero_or,
            truncate32_zext64_fh, hx26_9]]
      sym_steps 2
      rw [hMF]
      sym_call (AbiCallOk.mono_ctx hCtx C.hMul)
      have hcs4 := hcs
      sym_open_inv as ⟨hV0_4⟩
      have hYM : rb_ret.simd.v0 = yMant := by rw [hV0_4, BitVec.or_self]
      sym_steps 1
      rw [hYM]
      sym_call (AbiCallOk.mono_ctx hCtx C.hAdd)
      have hcs5 := hcs
      sym_open_inv as ⟨hV0_5⟩
      have hT1 : rb_ret.simd.v0 = ops.addFn yMant roundTerm := by rw [hV0_5]
      sym_steps 2
      rw [hT1]
      sym_call (AbiCallOk.mono_ctx hCtx C.hAdd)
      have hcs6 := hcs
      sym_open_inv as ⟨hV0_6⟩
      have hT2 : rb_ret.simd.v0 = ops.addFn (ops.addFn yMant roundTerm) yFrac := by rw [hV0_6, BitVec.or_self]
      sym_steps 1
      rw [hT2]
      sym_call (AbiCallOk.mono_ctx hCtx C.hSub)
      have hcs7 := hcs
      sym_open_inv as ⟨hV0_7⟩
      have hYFin : rb_ret.simd.v0 = yFinal := by rw [hV0_7]
      sym_steps 2
      rw [hYFin]
      sym_call (AbiCallOk.mono_ctx hCtx C.hEq)
      have hcs8 := hcs
      sym_open_inv as ⟨hEqRet⟩
      -- Shared tail-call helper from `+0974`
      have hTail974 : ∀ (rbT : MachineRegs) (errV : BitVec 32),
          errV = (if isErr then 34#32 else oldErrno) →
          rbT.sp = rb0.sp - 0xb0#64 →
          rbT.x19 = e2N →
          CalleeSavedPreserved rb0 { rbT with
            x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21, x22 := rb0.x22,
            x23 := rb0.x23, x24 := rb0.x24, x25 := rb0.x25, x26 := rb0.x26,
            x27 := rb0.x27, x28 := rb0.x28, x29 := rb0.x29, sp := rb0.sp } →
          Reaches onExit (pl.atomAddr floatscanAtom.id + 0x974#64)
            (CodeAtomLoaded floatscanAtom pl ∗ C.ctx ∗ regsOwn rbT ∗
              StackBelow (rb0.sp - 0xb0#64) cap ∗
              ptsTo (rb0.sp - 0xb0#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
              ptsTo (rb0.sp - 0xa0#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
              ptsTo (rb0.sp - 0x90#64) .full (leBytes64 rb0.x21 ++ leBytes64 rb0.x22) ∗
              ptsTo (rb0.sp - 0x80#64) .full (leBytes64 rb0.x23 ++ leBytes64 rb0.x24) ∗
              ptsTo (rb0.sp - 0x70#64) .full (leBytes64 rb0.x25 ++ leBytes64 rb0.x26) ∗
              ptsTo (rb0.sp - 0x60#64) .full (leBytes64 rb0.x27 ++ leBytes64 rb0.x28) ∗
              ptsToUninit (rb0.sp - 0x50#64) 16 ∗
              ptsTo (rb0.sp - 0x40#64) .full (leBytes128 yFinal) ∗
              ptsTo (rb0.sp - 0x30#64) .full (leBytes128 roundTerm) ∗
              ptsTo (rb0.sp - 0x20#64) .full (leBytes128 signF) ∗
              ptsToUninit (rb0.sp - 0x10#64) 16 ∗
              tpidrOwn .discarded tp ∗
              ptsTo (tp - 0xa4#64) .full (leBytes32 errV) ∗ P)
            fun pc' =>
              ⌜pc' = rb0.x30⌝ ∗
              sepExists fun rb' =>
                ⌜CalleeSavedPreserved rb0 rb' ∧
                  rb'.simd.v0 = scalbnlModel ops.mulFn yFinal (BitVec.truncate 32 e2N)⌝ ∗
                regsOwn rb' ∗ StackBelow rb0.sp (cap + 0xb0) ∗
                tpidrOwn .discarded tp ∗
                ptsTo (tp - 0xa4#64) .full (leBytes32 (if isErr then 34#32 else oldErrno)) ∗ P := by
        intro rbT errV hErrV hspT hx19T hcsT
        subst hErrV
        have hrbT : rbT = { rbT with x19 := e2N, sp := rb0.sp - 0xb0#64 } := by
          cases rbT; simp only [MachineRegs.mk.injEq, true_and, and_true]; exact ⟨hx19T, hspT⟩
        sep_apply (Entails.of_eq (congrArg regsOwn hrbT))
        sym_steps 7
        sep_apply (stackFrame_ptsTo_to_uninit_len (addr := rb0.sp - 0xa0#64)
          (bs := leBytes64 rb0.x19 ++ leBytes64 rb0.x20) (len := 16) (by simp [AtomSep.Pure.leBytes64_length]))
        sep_apply (stackFrame_ptsTo_to_uninit_len (addr := rb0.sp - 0x90#64)
          (bs := leBytes64 rb0.x21 ++ leBytes64 rb0.x22) (len := 16) (by simp [AtomSep.Pure.leBytes64_length]))
        sep_apply (stackFrame_ptsTo_to_uninit_len (addr := rb0.sp - 0x80#64)
          (bs := leBytes64 rb0.x23 ++ leBytes64 rb0.x24) (len := 16) (by simp [AtomSep.Pure.leBytes64_length]))
        sep_apply (stackFrame_ptsTo_to_uninit_len (addr := rb0.sp - 0x70#64)
          (bs := leBytes64 rb0.x25 ++ leBytes64 rb0.x26) (len := 16) (by simp [AtomSep.Pure.leBytes64_length]))
        sep_apply (stackFrame_ptsTo_to_uninit_len (addr := rb0.sp - 0x60#64)
          (bs := leBytes64 rb0.x27 ++ leBytes64 rb0.x28) (len := 16) (by simp [AtomSep.Pure.leBytes64_length]))
        sep_apply (stackFrame_ptsTo_to_uninit_len (addr := rb0.sp - 0x40#64)
          (bs := leBytes128 yFinal) (len := 16) (by simp))
        sep_apply (stackFrame_ptsTo_to_uninit_len (addr := rb0.sp - 0x30#64)
          (bs := leBytes128 roundTerm) (len := 16) (by simp))
        sep_apply (stackFrame_ptsTo_to_uninit_len (addr := rb0.sp - 0x20#64)
          (bs := leBytes128 signF) (len := 16) (by simp))
        sym_steps 1
        sep_apply (stackFrame_ptsTo_to_uninit_len (addr := rb0.sp - 0xb0#64)
          (bs := leBytes64 rb0.x29 ++ leBytes64 rb0.x30) (len := 16) (by simp [AtomSep.Pure.leBytes64_length]))
        stack_frame join (rb0.sp - 0xb0#64)
        sym_stack_free
        sym_steps 1
        sym_bind_regs rbSc
        have hScSp : rbSc.sp = rb0.sp := rfl
        have hScX30 : rbSc.x30 = rb0.x30 := rfl
        have hScV0 : rbSc.simd.v0 = yFinal := rfl
        have hScX0 : BitVec.truncate 32 rbSc.x0 = BitVec.truncate 32 e2N := by
          dsimp only [rbSc]
          apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate, BitVec.zeroExtend]
        have hScCs : CalleeSavedPreserved rb0 rbSc :=
          { x19_eq := word64_pair_lo_fh rb0.x19 rb0.x20,
            x20_eq := word64_pair_hi_fh rb0.x19 rb0.x20,
            x21_eq := word64_pair_lo_fh rb0.x21 rb0.x22,
            x22_eq := word64_pair_hi_fh rb0.x21 rb0.x22,
            x23_eq := word64_pair_lo_fh rb0.x23 rb0.x24,
            x24_eq := word64_pair_hi_fh rb0.x23 rb0.x24,
            x25_eq := word64_pair_lo_fh rb0.x25 rb0.x26,
            x26_eq := word64_pair_hi_fh rb0.x25 rb0.x26,
            x27_eq := word64_pair_lo_fh rb0.x27 rb0.x28,
            x28_eq := word64_pair_hi_fh rb0.x27 rb0.x28,
            x29_eq := rfl,
            sp_eq := hScSp,
            d8_eq := hcsT.d8_eq, d9_eq := hcsT.d9_eq, d10_eq := hcsT.d10_eq, d11_eq := hcsT.d11_eq,
            d12_eq := hcsT.d12_eq, d13_eq := hcsT.d13_eq, d14_eq := hcsT.d14_eq, d15_eq := hcsT.d15_eq }
        have hScCall := C.hScalbnl rbSc (cap + 0xb0) (by rw [hScSp]; exact hsp0) (by dsimp only [scalbnlSpec]; omega)
        dsimp only [scalbnlSpec] at hScCall
        have hFramed := Reaches.frame (R := CodeAtomLoaded floatscanAtom pl ∗ tpidrOwn .discarded tp ∗
          ptsTo (tp - 0xa4#64) .full (leBytes32 (if isErr then 34#32 else oldErrno)) ∗ P) hScCall
        refine Reaches.mono_pre (by rw [hScSp]; sep_frame) (Reaches.mono_post ?_ hFramed)
        intro pc'
        refine Entails.trans (by sep_perm : _ ⊢
          (⌜pc' = rbSc.x30⌝ ∗ sepExists fun rb' => ⌜CalleeSavedPreserved rbSc rb'⌝ ∗
            regsOwn rb' ∗ StackBelow rbSc.sp (cap + 0xb0) ∗
            ⌜rb'.simd.v0 = scalbnlModel ops.mulFn rbSc.simd.v0 (BitVec.truncate 32 rbSc.x0)⌝) ∗
          (CodeAtomLoaded floatscanAtom pl ∗ tpidrOwn .discarded tp ∗
            ptsTo (tp - 0xa4#64) .full (leBytes32 (if isErr then 34#32 else oldErrno)) ∗ P)) ?_
        rw [hScX30, hScSp, hScV0, hScX0, sepConj_assoc]
        refine sepConj_mono (Entails.refl _) ?_
        refine Entails.trans (Entails.of_eq (sepExists_sepConj_left _ _)) (sepExists_mono fun rb' => ?_)
        rw [sepConj_assoc]
        refine pure_sepConj_elim_left fun hcsFin => ?_
        refine Entails.trans (by sep_perm : _ ⊢
          ⌜rb'.simd.v0 = scalbnlModel ops.mulFn yFinal (BitVec.truncate 32 e2N)⌝ ∗
          (regsOwn rb' ∗ StackBelow rb0.sp (cap + 0xb0) ∗
            CodeAtomLoaded floatscanAtom pl ∗ tpidrOwn .discarded tp ∗
            ptsTo (tp - 0xa4#64) .full (leBytes32 (if isErr then 34#32 else oldErrno)) ∗ P))
          (pure_sepConj_elim_left fun hvFin => ?_)
        refine Entails.trans (by sep_perm : _ ⊢ emp ∗ _) (sepConj_mono (pure_intro ⟨hScCs.trans hcsFin, hvFin⟩) (by sep_frame))
      have hcs8All : CalleeSavedPreserved rb0 { rb_ret with
          x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21, x22 := rb0.x22,
          x23 := rb0.x23, x24 := rb0.x24, x25 := rb0.x25, x26 := rb0.x26,
          x27 := rb0.x27, x28 := rb0.x28, x29 := rb0.x29, sp := rb0.sp } :=
        { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
          x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl,
          x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
          d8_eq := hcs8.d8_eq.trans (hcs7.d8_eq.trans (hcs6.d8_eq.trans (hcs5.d8_eq.trans
            (hcs4.d8_eq.trans (hcs3.d8_eq.trans (hcs2.d8_eq.trans (hcs1.d8_eq.trans hcs9.d8_eq))))))),
          d9_eq := hcs8.d9_eq.trans (hcs7.d9_eq.trans (hcs6.d9_eq.trans (hcs5.d9_eq.trans
            (hcs4.d9_eq.trans (hcs3.d9_eq.trans (hcs2.d9_eq.trans (hcs1.d9_eq.trans hcs9.d9_eq))))))),
          d10_eq := hcs8.d10_eq.trans (hcs7.d10_eq.trans (hcs6.d10_eq.trans (hcs5.d10_eq.trans
            (hcs4.d10_eq.trans (hcs3.d10_eq.trans (hcs2.d10_eq.trans (hcs1.d10_eq.trans hcs9.d10_eq))))))),
          d11_eq := hcs8.d11_eq.trans (hcs7.d11_eq.trans (hcs6.d11_eq.trans (hcs5.d11_eq.trans
            (hcs4.d11_eq.trans (hcs3.d11_eq.trans (hcs2.d11_eq.trans (hcs1.d11_eq.trans hcs9.d11_eq))))))),
          d12_eq := hcs8.d12_eq.trans (hcs7.d12_eq.trans (hcs6.d12_eq.trans (hcs5.d12_eq.trans
            (hcs4.d12_eq.trans (hcs3.d12_eq.trans (hcs2.d12_eq.trans (hcs1.d12_eq.trans hcs9.d12_eq))))))),
          d13_eq := hcs8.d13_eq.trans (hcs7.d13_eq.trans (hcs6.d13_eq.trans (hcs5.d13_eq.trans
            (hcs4.d13_eq.trans (hcs3.d13_eq.trans (hcs2.d13_eq.trans (hcs1.d13_eq.trans hcs9.d13_eq))))))),
          d14_eq := hcs8.d14_eq.trans (hcs7.d14_eq.trans (hcs6.d14_eq.trans (hcs5.d14_eq.trans
            (hcs4.d14_eq.trans (hcs3.d14_eq.trans (hcs2.d14_eq.trans (hcs1.d14_eq.trans hcs9.d14_eq))))))),
          d15_eq := hcs8.d15_eq.trans (hcs7.d15_eq.trans (hcs6.d15_eq.trans (hcs5.d15_eq.trans
            (hcs4.d15_eq.trans (hcs3.d15_eq.trans (hcs2.d15_eq.trans (hcs1.d15_eq.trans hcs9.d15_eq))))))) }
      sym_branch hEqNz
      · have hErrF : ¬ isErr := by
          dsimp only [isErr]
          have h1 : BitVec.truncate 32 rb_ret.x0 ≠ 0#32 := by simpa using hEqNz
          rw [hEqRet, truncate32_zext64_fh] at h1
          exact h1
        sym_bind_regs rbT0
        exact Reaches.mono_pre (by sep_perm)
          (hTail974 rbT0 oldErrno (by simp [hErrF]) rfl hx19_9
            { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
              x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl,
              x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
              d8_eq := hcs8All.d8_eq, d9_eq := hcs8All.d9_eq, d10_eq := hcs8All.d10_eq, d11_eq := hcs8All.d11_eq,
              d12_eq := hcs8All.d12_eq, d13_eq := hcs8All.d13_eq, d14_eq := hcs8All.d14_eq, d15_eq := hcs8All.d15_eq })
      · have hErrT : isErr := by
          dsimp only [isErr]
          have h1 : BitVec.truncate 32 rb_ret.x0 = 0#32 := by simpa using hEqNz
          rw [hEqRet, truncate32_zext64_fh] at h1
          exact h1
        sym_call (AbiCallOk.mono_ctx hCtx (C.hErrno tp))
        have hcs9e := hcs
        sym_open_inv as ⟨hErrPtr⟩
        rw [hErrPtr]
        sym_steps 2
        sym_bind_regs rbTE
        exact Reaches.mono_pre (by sep_perm)
          (hTail974 rbTE 34#32 (by simp [hErrT]) rfl hx19_9
            { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
              x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl,
              x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
              d8_eq := hcs9e.d8_eq.trans hcs8All.d8_eq, d9_eq := hcs9e.d9_eq.trans hcs8All.d9_eq,
              d10_eq := hcs9e.d10_eq.trans hcs8All.d10_eq, d11_eq := hcs9e.d11_eq.trans hcs8All.d11_eq,
              d12_eq := hcs9e.d12_eq.trans hcs8All.d12_eq, d13_eq := hcs9e.d13_eq.trans hcs8All.d13_eq,
              d14_eq := hcs9e.d14_eq.trans hcs8All.d14_eq, d15_eq := hcs9e.d15_eq.trans hcs8All.d15_eq })
    -- Execute `+08e4..+090c` (`__netf2(fracN, 0)` + conditional odd-bit sticky bump)
    have hrbM : rbM = { rbM with sp := rb0.sp - 0xb0#64 } := by
      cases rbM; simp only [MachineRegs.mk.injEq, true_and, and_true]; exact hspM
    sep_apply (Entails.of_eq (congrArg regsOwn hrbM))
    sym_steps 4
    have hCtx : (CodeAtomLoaded floatscanAtom pl ∗ C.ctx) ⊢ C.ctx := by sep_perm
    sym_call (AbiCallOk.mono_ctx hCtx C.hNe)
    have hcsNe : CalleeSavedPreserved _ rb_ret := hcs
    sym_open_inv as ⟨hNeRet⟩
    sym_steps 2
    have hGt31 : (BitVec.truncate 32 0x1f#64).slt (BitVec.truncate 32 rbM.x21) =
        decide (31 < bits'.toInt) := by
      rw [hx21M]
      have h31 : (BitVec.truncate 32 0x1f#64).toInt = 31 := by decide
      by_cases h : 31 < bits'.toInt
      · simp only [h, decide_true]; exact BitVec.slt_iff_toInt_lt.mpr (by omega)
      · simp only [h, decide_false]
        cases hlt : (BitVec.truncate 32 0x1f#64).slt bits' with
        | false => rfl
        | true => exfalso; have := BitVec.slt_iff_toInt_lt.mp hlt; omega
    have hNe32 : BitVec.truncate 32 rb_ret.x0 = f128CmpLe fracN 0#128 := by
      rw [hNeRet, truncate32_zext64_fh]
    have hcsNeAll : CalleeSavedPreserved rb0 { rb_ret with
        x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21, x22 := rb0.x22,
        x23 := rb0.x23, x24 := rb0.x24, x25 := rb0.x25, x26 := rb0.x26,
        x27 := rb0.x27, x28 := rb0.x28, x29 := rb0.x29, sp := rb0.sp } :=
      { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
        x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl,
        x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
        d8_eq := hcsNe.d8_eq.trans hcsM.d8_eq, d9_eq := hcsNe.d9_eq.trans hcsM.d9_eq,
        d10_eq := hcsNe.d10_eq.trans hcsM.d10_eq, d11_eq := hcsNe.d11_eq.trans hcsM.d11_eq,
        d12_eq := hcsNe.d12_eq.trans hcsM.d12_eq, d13_eq := hcsNe.d13_eq.trans hcsM.d13_eq,
        d14_eq := hcsNe.d14_eq.trans hcsM.d14_eq, d15_eq := hcsNe.d15_eq.trans hcsM.d15_eq }
    sym_branch hW20z
    · have hCondF : ¬ (bits'.toInt ≤ 31 ∧ f128CmpLe fracN 0#128 ≠ 0#32 ∧ (mantN &&& 1#32) = 0#32) := by
        intro ⟨h1, h2, _⟩
        rw [hNe32, show BitVec.truncate 32 0#64 = 0#32 from rfl, bne_iff_ne.mpr h2,
          decide_eq_false (by omega : ¬ (31 < bits'.toInt))] at hW20z
        exact absurd hW20z (by decide)
      have hMR : mantR = mantN := by dsimp only [mantR, pairR]; simp [hCondF]
      have hFR : fracR = fracN := by dsimp only [fracR, pairR]; simp [hCondF]
      sym_bind_regs rb9
      exact Reaches.mono_pre (by rw [hFR]; sep_perm)
        (hAt910 rb9 rfl hx19M (by dsimp only [rb9]; rw [hMR, hx26M]) hx27M
          { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
            x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl,
            x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
            d8_eq := hcsNeAll.d8_eq, d9_eq := hcsNeAll.d9_eq, d10_eq := hcsNeAll.d10_eq, d11_eq := hcsNeAll.d11_eq,
            d12_eq := hcsNeAll.d12_eq, d13_eq := hcsNeAll.d13_eq, d14_eq := hcsNeAll.d14_eq, d15_eq := hcsNeAll.d15_eq })
    · have ⟨hLeTrue, hNeTrue⟩ : bits'.toInt ≤ 31 ∧ f128CmpLe fracN 0#128 ≠ 0#32 := by
        rw [hNe32, show BitVec.truncate 32 0#64 = 0#32 from rfl] at hW20z
        by_cases h1 : f128CmpLe fracN 0#128 = 0#32
        · simp only [h1, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hW20z
          exact absurd hW20z (by decide)
        · by_cases h2 : 31 < bits'.toInt
          · simp only [bne_iff_ne.mpr h1, decide_eq_true h2, ↓reduceIte] at hW20z
            exact absurd hW20z (by decide)
          · exact ⟨by omega, h1⟩
      sym_branch hOdd
      · have hOddBit : (mantN &&& 1#32) ≠ 0#32 := by
          apply and_one_ne_zero_of_lsb_true_fh
          rw [← hx26M, BitVec.truncate, BitVec.getLsbD_setWidth]
          simpa using hOdd
        have hCondF : ¬ (bits'.toInt ≤ 31 ∧ f128CmpLe fracN 0#128 ≠ 0#32 ∧ (mantN &&& 1#32) = 0#32) :=
          fun ⟨_, _, h3⟩ => hOddBit h3
        have hMR : mantR = mantN := by dsimp only [mantR, pairR]; simp [hCondF]
        have hFR : fracR = fracN := by dsimp only [fracR, pairR]; simp [hCondF]
        sym_bind_regs rb9
        exact Reaches.mono_pre (by rw [hFR]; sep_perm)
          (hAt910 rb9 rfl hx19M (by dsimp only [rb9]; rw [hMR, hx26M]) hx27M
            { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
              x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl,
              x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
              d8_eq := hcsNeAll.d8_eq, d9_eq := hcsNeAll.d9_eq, d10_eq := hcsNeAll.d10_eq, d11_eq := hcsNeAll.d11_eq,
              d12_eq := hcsNeAll.d12_eq, d13_eq := hcsNeAll.d13_eq, d14_eq := hcsNeAll.d14_eq, d15_eq := hcsNeAll.d15_eq })
      · have hEvenBit : (mantN &&& 1#32) = 0#32 := by
          apply and_one_eq_zero_of_lsb_false_fh
          rw [← hx26M, BitVec.truncate, BitVec.getLsbD_setWidth]
          simpa using hOdd
        have hCondT : bits'.toInt ≤ 31 ∧ f128CmpLe fracN 0#128 ≠ 0#32 ∧ (mantN &&& 1#32) = 0#32 :=
          ⟨hLeTrue, hNeTrue, hEvenBit⟩
        have hMR : mantR = mantN + 1#32 := by dsimp only [mantR, pairR]; simp [hCondT]
        have hFR : fracR = 0#128 := by dsimp only [fracR, pairR]; simp [hCondT]
        sym_steps 2
        sym_bind_regs rb9
        exact Reaches.mono_pre (by rw [leBytes64_zero_pair, ← hFR]; sep_perm)
          (hAt910 rb9 rfl hx19M
            (by dsimp only [rb9]; rw [hMR, truncate32_zext64_fh, hx26M]; rfl) hx27M
            { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
              x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl,
              x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
              d8_eq := hcsNeAll.d8_eq, d9_eq := hcsNeAll.d9_eq, d10_eq := hcsNeAll.d10_eq, d11_eq := hcsNeAll.d11_eq,
              d12_eq := hcsNeAll.d12_eq, d13_eq := hcsNeAll.d13_eq, d14_eq := hcsNeAll.d14_eq, d15_eq := hcsNeAll.d15_eq })
  -- Shared continuation from `+08a8` when `bits'.toInt ≤ 112` and `[sp+0x60]` holds `d8`
  have hAt8a8 : ∀ (rbS : MachineRegs),
      rbS.sp = rb0.sp - 0xb0#64 →
      rbS.x19 = e2N →
      BitVec.truncate 32 rbS.x21 = bits' →
      bits'.toInt ≤ 112 →
      BitVec.truncate 32 rbS.x26 = mantN →
      BitVec.truncate 32 rbS.x27 = sign →
      CalleeSavedPreserved rb0 { rbS with
        x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21, x22 := rb0.x22,
        x23 := rb0.x23, x24 := rb0.x24, x25 := rb0.x25, x26 := rb0.x26,
        x27 := rb0.x27, x28 := rb0.x28, x29 := rb0.x29, sp := rb0.sp } →
      Reaches onExit (pl.atomAddr floatscanAtom.id + 0x8a8#64)
        (CodeAtomLoaded floatscanAtom pl ∗ C.ctx ∗ regsOwn rbS ∗
          StackBelow (rb0.sp - 0xb0#64) cap ∗
          ptsTo (rb0.sp - 0xb0#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
          ptsTo (rb0.sp - 0xa0#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
          ptsTo (rb0.sp - 0x90#64) .full (leBytes64 rb0.x21 ++ leBytes64 rb0.x22) ∗
          ptsTo (rb0.sp - 0x80#64) .full (leBytes64 rb0.x23 ++ leBytes64 rb0.x24) ∗
          ptsTo (rb0.sp - 0x70#64) .full (leBytes64 rb0.x25 ++ leBytes64 rb0.x26) ∗
          ptsTo (rb0.sp - 0x60#64) .full (leBytes64 rb0.x27 ++ leBytes64 rb0.x28) ∗
          ptsTo (rb0.sp - 0x50#64) .full (leBytes64 (BitVec.truncate 64 rbS.simd.v8)) ∗
          ptsToUninit (rb0.sp - 0x48#64) 8 ∗
          ptsTo (rb0.sp - 0x40#64) .full (leBytes128 fracN) ∗
          ptsToUninit (rb0.sp - 0x30#64) 48 ∗
          tpidrOwn .discarded tp ∗
          ptsTo (tp - 0xa4#64) .full (leBytes32 oldErrno) ∗ P)
        fun pc' =>
          ⌜pc' = rb0.x30⌝ ∗
          sepExists fun rb' =>
            ⌜CalleeSavedPreserved rb0 rb' ∧
              rb'.simd.v0 = scalbnlModel ops.mulFn yFinal (BitVec.truncate 32 e2N)⌝ ∗
            regsOwn rb' ∗ StackBelow rb0.sp (cap + 0xb0) ∗
            tpidrOwn .discarded tp ∗
            ptsTo (tp - 0xa4#64) .full (leBytes32 (if isErr then 34#32 else oldErrno)) ∗ P := by
    intro rbS hspS hx19S hx21S hLe112 hx26S hx27S hcsS
    have hrbS : rbS = { rbS with sp := rb0.sp - 0xb0#64 } := by
      cases rbS; simp only [MachineRegs.mk.injEq, true_and, and_true]; exact hspS
    sep_apply (Entails.of_eq (congrArg regsOwn hrbS))
    stack_frame split (rb0.sp - 0x30#64) [16, 32]
    sym_steps 3
    have hCtx : (CodeAtomLoaded floatscanAtom pl ∗ C.ctx) ⊢ C.ctx := by sep_perm
    sym_call (AbiCallOk.mono_ctx hCtx C.hScalbn)
    have hcs1 := hcs
    sym_open_inv as ⟨hScRet⟩
    have hScVal : BitVec.truncate 64 rb_ret.simd.v0 = scalbnF64Model 0x3ff0000000000000#64 (144#32 - bits') := by
      rw [truncate64_eq_extractLsb'_fh, hScRet]; congr 1
      rw [hx21S]; rfl
    sym_steps 2
    rw [hScVal]
    sym_call (AbiCallOk.mono_ctx hCtx C.hFloatSi)
    have hcs2 := hcs
    sym_open_inv as ⟨hSiRet⟩
    have hSiVal : rb_ret.simd.v0 = f128OfInt32 sign := by
      rw [hSiRet]
      rw [show BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
        BitVec.zeroExtend 64 (BitVec.truncate 32 rbS.x27)) = sign by
        rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) = 0#64 from rfl, BitVec.zero_or,
          truncate32_zext64_fh, hx27S]]
    have hD8Val : BitVec.truncate 64 rb_ret.simd.v8 = scalbnF64Model 0x3ff0000000000000#64 (144#32 - bits') := by
      have hd8 := hcs2.d8_eq
      simpa [BitVec.truncate, BitVec.extractLsb'] using hd8
    sym_steps 3
    rw [hSiVal, hD8Val]
    sym_call (AbiCallOk.mono_ctx hCtx C.hExtend)
    have hcs3 := hcs
    sym_open_inv as ⟨hExtRet⟩
    have hExtVal : rb_ret.simd.v0 = f64ToF128 (scalbnF64Model 0x3ff0000000000000#64 (144#32 - bits')) := by
      rw [hExtRet, extractLsb64_zext128_fh]
    sym_steps 1
    rw [hExtVal]
    sym_call (AbiCallOk.mono_ctx hCtx C.hCopysign)
    have hcs4 := hcs
    sym_open_inv as ⟨hCsRet⟩
    have hRtEq : rb_ret.simd.v0 = roundTerm := by
      rw [hCsRet, BitVec.or_self]
      dsimp only [roundTerm]; simp only [show ¬ (112 < bits'.toInt) by omega, ↓reduceIte]
    rw [hRtEq]
    sym_steps 2
    sep_apply (stackFrame_ptsTo_to_uninit_len (addr := rb0.sp - 0x50#64)
      (bs := leBytes64 (BitVec.truncate 64 rbS.simd.v8)) (len := 8) (by simp [AtomSep.Pure.leBytes64_length]))
    have hJoin16 : ptsToUninit (rb0.sp - 0x50#64) 8 ∗ ptsToUninit (rb0.sp - 0x48#64) 8 ⊢
        ptsToUninit (rb0.sp - 0x50#64) 16 := by
      have hs := ptsToUninit_split (rb0.sp - 0x50#64) 8 8 (by bv_omega)
      rw [show rb0.sp - 0x50#64 + BitVec.ofNat 64 8 = rb0.sp - 0x48#64 by bv_omega] at hs
      exact Entails.of_eq hs.symm
    sep_apply hJoin16
    sym_bind_regs rbM
    exact Reaches.mono_pre (by sep_perm)
      (hAt8e4 rbM rfl hx19S hx21S hx26S hx27S
        { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
          x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl,
          x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
          d8_eq := by dsimp only [rbM]; rw [truncate64_zext128_fh]; exact hcsS.d8_eq,
          d9_eq := hcs4.d9_eq.trans (hcs3.d9_eq.trans (hcs2.d9_eq.trans (hcs1.d9_eq.trans hcsS.d9_eq))),
          d10_eq := hcs4.d10_eq.trans (hcs3.d10_eq.trans (hcs2.d10_eq.trans (hcs1.d10_eq.trans hcsS.d10_eq))),
          d11_eq := hcs4.d11_eq.trans (hcs3.d11_eq.trans (hcs2.d11_eq.trans (hcs1.d11_eq.trans hcsS.d11_eq))),
          d12_eq := hcs4.d12_eq.trans (hcs3.d12_eq.trans (hcs2.d12_eq.trans (hcs1.d12_eq.trans hcsS.d12_eq))),
          d13_eq := hcs4.d13_eq.trans (hcs3.d13_eq.trans (hcs2.d13_eq.trans (hcs1.d13_eq.trans hcsS.d13_eq))),
          d14_eq := hcs4.d14_eq.trans (hcs3.d14_eq.trans (hcs2.d14_eq.trans (hcs1.d14_eq.trans hcsS.d14_eq))),
          d15_eq := hcs4.d15_eq.trans (hcs3.d15_eq.trans (hcs2.d15_eq.trans (hcs1.d15_eq.trans hcsS.d15_eq))) })
  -- Shared continuation from `+089c` with `w21 = bits'`
  have hAt89c : ∀ (rbC : MachineRegs),
      rbC.sp = rb0.sp - 0xb0#64 →
      rbC.x19 = e2N →
      BitVec.truncate 32 rbC.x21 = bits' →
      BitVec.truncate 32 rbC.x26 = mantN →
      BitVec.truncate 32 rbC.x27 = sign →
      CalleeSavedPreserved rb0 { rbC with
        x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21, x22 := rb0.x22,
        x23 := rb0.x23, x24 := rb0.x24, x25 := rb0.x25, x26 := rb0.x26,
        x27 := rb0.x27, x28 := rb0.x28, x29 := rb0.x29, sp := rb0.sp } →
      Reaches onExit (pl.atomAddr floatscanAtom.id + 0x89c#64)
        (CodeAtomLoaded floatscanAtom pl ∗ C.ctx ∗ regsOwn rbC ∗
          StackBelow (rb0.sp - 0xb0#64) cap ∗
          ptsTo (rb0.sp - 0xb0#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
          ptsTo (rb0.sp - 0xa0#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
          ptsTo (rb0.sp - 0x90#64) .full (leBytes64 rb0.x21 ++ leBytes64 rb0.x22) ∗
          ptsTo (rb0.sp - 0x80#64) .full (leBytes64 rb0.x23 ++ leBytes64 rb0.x24) ∗
          ptsTo (rb0.sp - 0x70#64) .full (leBytes64 rb0.x25 ++ leBytes64 rb0.x26) ∗
          ptsTo (rb0.sp - 0x60#64) .full (leBytes64 rb0.x27 ++ leBytes64 rb0.x28) ∗
          ptsToUninit (rb0.sp - 0x50#64) 16 ∗
          ptsTo (rb0.sp - 0x40#64) .full (leBytes128 fracN) ∗
          ptsToUninit (rb0.sp - 0x30#64) 48 ∗
          tpidrOwn .discarded tp ∗
          ptsTo (tp - 0xa4#64) .full (leBytes32 oldErrno) ∗ P)
        fun pc' =>
          ⌜pc' = rb0.x30⌝ ∗
          sepExists fun rb' =>
            ⌜CalleeSavedPreserved rb0 rb' ∧
              rb'.simd.v0 = scalbnlModel ops.mulFn yFinal (BitVec.truncate 32 e2N)⌝ ∗
            regsOwn rb' ∗ StackBelow rb0.sp (cap + 0xb0) ∗
            tpidrOwn .discarded tp ∗
            ptsTo (tp - 0xa4#64) .full (leBytes32 (if isErr then 34#32 else oldErrno)) ∗ P := by
    intro rbC hspC hx19C hx21C hx26C hx27C hcsC
    have hrbC : rbC = { rbC with sp := rb0.sp - 0xb0#64 } := by
      cases rbC; simp only [MachineRegs.mk.injEq, true_and, and_true]; exact hspC
    sep_apply (Entails.of_eq (congrArg regsOwn hrbC))
    sym_steps 1
    sym_branch hGt112
    · have hGt : 112 < bits'.toInt := by
        rw [hx21C] at hGt112
        have h1 := BitVec.slt_iff_toInt_lt.mp hGt112
        have h112 : (BitVec.truncate 32 112#64).toInt = 112 := by decide
        omega
      have hRt0 : roundTerm = 0#128 := by dsimp only [roundTerm]; simp only [hGt, ↓reduceIte]
      stack_frame split (rb0.sp - 0x30#64) [16, 32]
      sym_steps 2
      sym_bind_regs rbM
      exact Reaches.mono_pre (by rw [leBytes64_zero_pair, ← hRt0]; sep_perm)
        (hAt8e4 rbM rfl hx19C hx21C hx26C hx27C
          { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
            x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl,
            x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
            d8_eq := hcsC.d8_eq, d9_eq := hcsC.d9_eq, d10_eq := hcsC.d10_eq, d11_eq := hcsC.d11_eq,
            d12_eq := hcsC.d12_eq, d13_eq := hcsC.d13_eq, d14_eq := hcsC.d14_eq, d15_eq := hcsC.d15_eq })
    · have hLe : bits'.toInt ≤ 112 := by
        rw [hx21C] at hGt112
        have h1 : ¬ (BitVec.truncate 32 112#64).toInt < bits'.toInt := by
          intro hlt; have ht := BitVec.slt_iff_toInt_lt.mpr hlt; rw [hGt112] at ht; cases ht
        have h112 : (BitVec.truncate 32 112#64).toInt = 112 := by decide
        omega
      stack_frame split (rb0.sp - 0x50#64) [8, 8]
      sym_steps 1
      sym_bind_regs rbS
      exact Reaches.mono_pre (by sep_perm) (hAt8a8 rbS rfl hx19C hx21C hLe hx26C hx27C
        { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
          x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl,
          x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
          d8_eq := hcsC.d8_eq, d9_eq := hcsC.d9_eq, d10_eq := hcsC.d10_eq, d11_eq := hcsC.d11_eq,
          d12_eq := hcsC.d12_eq, d13_eq := hcsC.d13_eq, d14_eq := hcsC.d14_eq, d15_eq := hcsC.d15_eq })
  -- Entry `+0880..+0898`: compare `e2N + 32 - emin` against `bits`
  have hrbR : rbR = { rbR with x19 := e2N, sp := rb0.sp - 0xb0#64 } := by
    cases rbR; simp only [MachineRegs.mk.injEq, true_and, and_true]; exact ⟨hx19, hsp⟩
  sep_apply (Entails.of_eq (congrArg regsOwn hrbR))
  sym_steps 3
  have hSub64 : (e2N + 0x20#64 - BitVec.signExtend 64 emin).toInt = bitsSub :=
    sub64_toInt_fh e2N emin hE2Sub hEmin
  have hBits64 : (BitVec.signExtend 64 bits).toInt = bits.toInt := BitVec.toInt_signExtend_of_le (by omega)
  sym_branch hGeBits
  · have hGe : bits.toInt ≤ bitsSub := by
      rw [hx21, hx22] at hGeBits
      have h1 := BitVec.sle_iff_toInt_le.mp hGeBits
      omega
    have hB : bits' = bits := by dsimp only [bits']; simp only [hGe, ↓reduceIte]
    sym_bind_regs rbC
    exact Reaches.mono_pre (by sep_perm)
      (hAt89c rbC rfl rfl (by dsimp only [rbC]; rw [hB, hx21]) hx26 hx27
        { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
          x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl,
          x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
          d8_eq := hcs.d8_eq, d9_eq := hcs.d9_eq, d10_eq := hcs.d10_eq, d11_eq := hcs.d11_eq,
          d12_eq := hcs.d12_eq, d13_eq := hcs.d13_eq, d14_eq := hcs.d14_eq, d15_eq := hcs.d15_eq })
  · have hLt : bitsSub < bits.toInt := by
      rw [hx21, hx22] at hGeBits
      have h1 : ¬ (BitVec.signExtend 64 bits).toInt ≤ (e2N + 0x20#64 - BitVec.signExtend 64 emin).toInt := by
        intro hle; have ht := BitVec.sle_iff_toInt_le.mpr hle; rw [hGeBits] at ht; cases ht
      omega
    sym_steps 2
    have hW21 : (BitVec.truncate 32 e2N - emin) + 0x20#32 = BitVec.ofInt 32 bitsSub :=
      bitsSub_u32_eq_fh e2N emin hE2Sub hEmin
    have hW21Int : (BitVec.ofInt 32 bitsSub).toInt = bitsSub :=
      bitsSub_toInt_fh e2N emin hE2Sub hEmin
    sym_branch hNegSub
    · have hNeg : bitsSub < 0 := by
        have h1 : ((BitVec.truncate 32 e2N - BitVec.truncate 32 rbR.x22) + 0x20#32).msb = true := by
          simpa [subPState, addPState] using hNegSub
        rw [hx22, hW21] at h1
        have h2 := toInt_lt_zero_of_msb_true_fh _ h1
        omega
      have hB : bits' = 0#32 := by
        dsimp only [bits']; simp only [show ¬ (bits.toInt ≤ bitsSub) by omega, hNeg, ↓reduceIte]
      stack_frame split (rb0.sp - 0x50#64) [8, 8]
      sym_steps 3
      sym_bind_regs rbS
      exact Reaches.mono_pre (by sep_perm)
        (hAt8a8 rbS rfl rfl (by dsimp only [rbS]; rw [hB]; rfl) (by rw [hB]; decide) hx26 hx27
          { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
            x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl,
            x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
            d8_eq := hcs.d8_eq, d9_eq := hcs.d9_eq, d10_eq := hcs.d10_eq, d11_eq := hcs.d11_eq,
            d12_eq := hcs.d12_eq, d13_eq := hcs.d13_eq, d14_eq := hcs.d14_eq, d15_eq := hcs.d15_eq })
    · have hNonNeg : 0 ≤ bitsSub := by
        have h1 : ((BitVec.truncate 32 e2N - BitVec.truncate 32 rbR.x22) + 0x20#32).msb = false := by
          simpa [subPState, addPState] using hNegSub
        rw [hx22, hW21] at h1
        have h2 := toInt_nonneg_of_msb_false_fh _ h1
        omega
      have hB : bits' = BitVec.ofInt 32 bitsSub := by
        dsimp only [bits']
        simp only [show ¬ (bits.toInt ≤ bitsSub) by omega, show ¬ (bitsSub < 0) by omega, ↓reduceIte]
      sym_bind_regs rbC
      exact Reaches.mono_pre (by sep_perm)
        (hAt89c rbC rfl rfl
          (by dsimp only [rbC]; rw [hB, truncate32_zext64_fh, show BitVec.truncate 32 32#64 = 0x20#32 from rfl, hx22, hW21]) hx26 hx27
          { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
            x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl,
            x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
            d8_eq := hcs.d8_eq, d9_eq := hcs.d9_eq, d10_eq := hcs.d10_eq, d11_eq := hcs.d11_eq,
            d12_eq := hcs.d12_eq, d13_eq := hcs.d13_eq, d14_eq := hcs.d14_eq, d15_eq := hcs.d15_eq })

/-! ## 5. Normalization Loop (`+0820..+087c`) -/

private theorem hex_norm_82c_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ops : F128Ops} {addStk subStk mulStk : Nat}
    (hPl : FloatscanHexPlacement pl)
    (C : FloatscanHexCallees onExit pl ops addStk subStk mulStk)
    (tp : BitVec 64) (oldErrno : BitVec 32)
    (bits emin sign : BitVec 32)
    (hEmin : -20000 ≤ emin.toInt ∧ emin.toInt ≤ 0)
    (rb0 : MachineRegs) (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_le : 0xb0 ≤ rb0.sp.toNat)
    (cap : Nat) (hCap : hexCalleeStk addStk subStk mulStk 0 ≤ cap) (P : SepProp) :
    ∀ (fuel : Nat) (mant : BitVec 32) (frac : BitVec 128) (e2 : BitVec 64),
      (∃ j < fuel, j ≤ 31 ∧ mant.getLsbD (31 - j) = true) →
      -19900 + (fuel : Int) ≤ e2.toInt ∧ e2.toInt ≤ 19900 →
      ∀ (rbN : MachineRegs),
        rbN.sp = rb0.sp - 0xb0#64 →
        rbN.x19 = e2 →
        BitVec.truncate 32 rbN.x21 = bits →
        BitVec.truncate 32 rbN.x22 = emin →
        BitVec.truncate 32 rbN.x26 = mant →
        BitVec.truncate 32 rbN.x27 = sign →
        CalleeSavedPreserved rb0 { rbN with
          x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21, x22 := rb0.x22,
          x23 := rb0.x23, x24 := rb0.x24, x25 := rb0.x25, x26 := rb0.x26,
          x27 := rb0.x27, x28 := rb0.x28, x29 := rb0.x29, sp := rb0.sp } →
        let (mantN, fracN, e2N) := floatscanHexNorm ops mant frac e2 fuel
        let bitsSub := e2N.toInt + 32 - emin.toInt
        let bits' : BitVec 32 :=
          if bits.toInt ≤ bitsSub then bits
          else if bitsSub < 0 then 0#32
          else BitVec.ofInt 32 bitsSub
        let roundTerm :=
          if 112 < bits'.toInt then 0#128
          else
            let r1 := f64ToF128 (scalbnF64Model 0x3ff0000000000000#64 (144#32 - bits'))
            f128Copysign r1 (f128OfInt32 sign)
        let (mantR, fracR) :=
          if bits'.toInt ≤ 31 ∧ f128CmpLe fracN 0#128 ≠ 0#32 ∧ (mantN &&& 1#32) = 0#32 then
            (mantN + 1#32, 0#128)
          else (mantN, fracN)
        let signF := f128OfInt32 sign
        let yFrac := ops.mulFn signF fracR
        let yMant := ops.mulFn (f128OfUInt32 mantR) signF
        let yFinal := ops.subFn (ops.addFn (ops.addFn yMant roundTerm) yFrac) roundTerm
        let isErr := f128CmpLe yFinal 0#128 = 0#32
        Reaches onExit (pl.atomAddr floatscanAtom.id + 0x82c#64)
          (CodeAtomLoaded floatscanAtom pl ∗ hexRodataPts pl ∗ C.ctx ∗ regsOwn rbN ∗
            StackBelow (rb0.sp - 0xb0#64) cap ∗
            ptsTo (rb0.sp - 0xb0#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
            ptsTo (rb0.sp - 0xa0#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
            ptsTo (rb0.sp - 0x90#64) .full (leBytes64 rb0.x21 ++ leBytes64 rb0.x22) ∗
            ptsTo (rb0.sp - 0x80#64) .full (leBytes64 rb0.x23 ++ leBytes64 rb0.x24) ∗
            ptsTo (rb0.sp - 0x70#64) .full (leBytes64 rb0.x25 ++ leBytes64 rb0.x26) ∗
            ptsTo (rb0.sp - 0x60#64) .full (leBytes64 rb0.x27 ++ leBytes64 rb0.x28) ∗
            ptsToUninit (rb0.sp - 0x50#64) 16 ∗
            ptsTo (rb0.sp - 0x40#64) .full (leBytes128 frac) ∗
            ptsToUninit (rb0.sp - 0x30#64) 48 ∗
            tpidrOwn .discarded tp ∗
            ptsTo (tp - 0xa4#64) .full (leBytes32 oldErrno) ∗ P)
          fun pc' =>
            ⌜pc' = rb0.x30⌝ ∗
            sepExists fun rb' =>
              ⌜CalleeSavedPreserved rb0 rb' ∧
                rb'.simd.v0 = scalbnlModel ops.mulFn yFinal (BitVec.truncate 32 e2N)⌝ ∗
              regsOwn rb' ∗ StackBelow rb0.sp (cap + 0xb0) ∗
              tpidrOwn .discarded tp ∗
              ptsTo (tp - 0xa4#64) .full (leBytes32 (if isErr then 34#32 else oldErrno)) ∗ P := by
  have ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hv820, hv844, hv868, hv874, _⟩ := hPl
  have hsp16 : (rb0.sp - 0xb0#64).toNat % 16 = 0 := sp_sub_0xb0_align16 hsp0
  have hCapGe : hexCalleeStk addStk subStk mulStk 0 ≤ cap := hCap
  dsimp only [hexCalleeStk] at hCapGe
  intro fuel
  induction fuel with
  | zero => intro _ _ _ ⟨j, hj, _⟩; omega
  | succ fuel ih =>
    intro mant frac e2 hBit hE2 rbN hspN hx19N hx21N hx22N hx26N hx27N hcsN
    have hrbN : rbN = { rbN with x19 := e2, sp := rb0.sp - 0xb0#64 } := by
      cases rbN; simp only [MachineRegs.mk.injEq, true_and, and_true]; exact ⟨hx19N, hspN⟩
    sep_apply (Entails.of_eq (congrArg regsOwn hrbN))
    sym_branch hMsb
    · have hMTrue : mant.msb = true := by
        rw [← hx26N, BitVec.msb_eq_getLsbD_last, BitVec.truncate, BitVec.getLsbD_setWidth]
        simpa using hMsb
      simp only [floatscanHexNorm, hMTrue, ↓reduceIte]
      sym_bind_regs rbR0
      exact Reaches.mono_pre (by sep_frame)
        (Reaches.mono_post (fun _ => sepConj_mono (Entails.refl _) (sepExists_mono fun _ => by dsimp only; sep_frame <;> assumption))
        (hex_round_880_ok onExit pl hPl C tp oldErrno bits emin sign mant frac e2
          (by omega) hEmin rb0 rbR0 hsp0 hsp_le cap hCap rfl rfl hx21N hx22N hx26N hx27N
          { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
            x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl,
            x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
            d8_eq := hcsN.d8_eq, d9_eq := hcsN.d9_eq, d10_eq := hcsN.d10_eq, d11_eq := hcsN.d11_eq,
            d12_eq := hcsN.d12_eq, d13_eq := hcsN.d13_eq, d14_eq := hcsN.d14_eq, d15_eq := hcsN.d15_eq }
          (hexRodataPts pl ∗ P)))
    · have hMFalse : mant.msb = false := by
        rw [← hx26N, BitVec.msb_eq_getLsbD_last, BitVec.truncate, BitVec.getLsbD_setWidth]
        simpa using hMsb
      simp only [floatscanHexNorm, hMFalse, Bool.false_eq_true, ↓reduceIte]
      have hNextBit : ∀ (b : BitVec 32), (b = mant <<< 1 ∨ b = (mant <<< 1) + 1#32) →
          ∃ j < fuel, j ≤ 31 ∧ b.getLsbD (31 - j) = true := by
        intro b hb
        obtain ⟨j, hjLt, hj31, hjBit⟩ := hBit
        have hjNe0 : j ≠ 0 := by
          intro h0; subst h0
          rw [BitVec.msb_eq_getLsbD_last] at hMFalse
          exact Bool.false_ne_true (hMFalse.symm.trans hjBit)
        refine ⟨j - 1, by omega, by omega, ?_⟩
        have hSh : (mant <<< 1).getLsbD (31 - (j - 1)) = true := by
          rw [BitVec.getLsbD_shiftLeft]
          have hGe1 : 1 ≤ 31 - (j - 1) := by omega
          have hLt32 : 31 - (j - 1) < 32 := by omega
          have hEq : 31 - (j - 1) - 1 = 31 - j := by omega
          simp [hLt32, show ¬ (31 - (j - 1) < 1) by omega, hEq, hjBit]
        rcases hb with rfl | rfl
        · exact hSh
        · exact shl1_add1_bit_fh mant (31 - (j - 1)) (by omega) (by omega) hSh
      have hE2Next : -19900 + (fuel : Int) ≤ (e2 - 1#64).toInt ∧ (e2 - 1#64).toInt ≤ 19900 := by
        have h1 := e2_sub1_toInt_fh e2 (by omega)
        omega
      unfold hexRodataPts
      sym_steps 5
      have hCtx : (CodeAtomLoaded floatscanAtom pl ∗ C.ctx) ⊢ C.ctx := by sep_perm
      sym_call (AbiCallOk.mono_ctx hCtx C.hGe)
      have hcsGe := hcs
      sym_open_inv as ⟨hGeRet⟩
      have hGe32 : BitVec.truncate 32 rb_ret.x0 = f128CmpGe frac f128Half := by
        rw [hGeRet, truncate32_zext64_fh]
      sym_steps 3
      sym_branch hLtHalf
      · have hGeFalse : (!(f128CmpGe frac f128Half).msb) = false := by
          have h1 : (f128CmpGe frac f128Half).msb = true := by
            rw [← hGe32, BitVec.msb_eq_getLsbD_last, BitVec.truncate, BitVec.getLsbD_setWidth]
            simpa using hLtHalf
          simp [h1]
        simp only [hGeFalse, Bool.false_eq_true, ↓reduceIte]
        sym_call (AbiCallOk.mono_ctx hCtx C.hAdd)
        have hcsAdd := hcs
        sym_open_inv as ⟨hAddRet⟩
        have hFrac' : rb_ret.simd.v0 = ops.addFn frac frac := by rw [hAddRet, BitVec.or_self]
        sym_steps 2
        sym_bind_regs rbNext
        exact Reaches.mono_pre (by unfold hexRodataPts; rw [hFrac']; sep_perm)
          (ih (mant <<< 1) (ops.addFn frac frac) (e2 - 1#64) (hNextBit _ (Or.inl rfl)) hE2Next rbNext
            rfl rfl hx21N hx22N
            (by dsimp only [rbNext]; simp only [ubfm_beq_self_fh, decide_true, Bool.and_self, ↓reduceIte, truncate32_zext64_fh]; rw [hx26N]; bv_omega)
            hx27N
            { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
              x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl,
              x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
              d8_eq := hcsAdd.d8_eq.trans (hcsGe.d8_eq.trans hcsN.d8_eq),
              d9_eq := hcsAdd.d9_eq.trans (hcsGe.d9_eq.trans hcsN.d9_eq),
              d10_eq := hcsAdd.d10_eq.trans (hcsGe.d10_eq.trans hcsN.d10_eq),
              d11_eq := hcsAdd.d11_eq.trans (hcsGe.d11_eq.trans hcsN.d11_eq),
              d12_eq := hcsAdd.d12_eq.trans (hcsGe.d12_eq.trans hcsN.d12_eq),
              d13_eq := hcsAdd.d13_eq.trans (hcsGe.d13_eq.trans hcsN.d13_eq),
              d14_eq := hcsAdd.d14_eq.trans (hcsGe.d14_eq.trans hcsN.d14_eq),
              d15_eq := hcsAdd.d15_eq.trans (hcsGe.d15_eq.trans hcsN.d15_eq) })
      · have hGeTrue : (!(f128CmpGe frac f128Half).msb) = true := by
          have h1 : (f128CmpGe frac f128Half).msb = false := by
            rw [← hGe32, BitVec.msb_eq_getLsbD_last, BitVec.truncate, BitVec.getLsbD_setWidth]
            simpa using hLtHalf
          simp [h1]
        simp only [hGeTrue, ↓reduceIte]
        sym_steps 4
        sym_call (AbiCallOk.mono_ctx hCtx C.hSub)
        have hcsSub := hcs
        sym_open_inv as ⟨hSubRet⟩
        have hSubV : rb_ret.simd.v0 = ops.subFn frac f128One := by rw [hSubRet, BitVec.or_self]
        sym_steps 2
        rw [hSubV]
        sym_call (AbiCallOk.mono_ctx hCtx C.hAdd)
        have hcsAdd := hcs
        sym_open_inv as ⟨hAddRet⟩
        have hFrac' : rb_ret.simd.v0 = ops.addFn frac (ops.subFn frac f128One) := by rw [hAddRet, BitVec.or_self]
        sym_steps 3
        sym_bind_regs rbNext
        exact Reaches.mono_pre (by unfold hexRodataPts; rw [hFrac']; sep_perm)
          (ih ((mant <<< 1) + 1#32) (ops.addFn frac (ops.subFn frac f128One)) (e2 - 1#64)
            (hNextBit _ (Or.inr rfl)) hE2Next rbNext
            rfl rfl hx21N hx22N
            (by dsimp only [rbNext]; simp only [ubfm_beq_self_fh, decide_true, Bool.and_self, ↓reduceIte, truncate32_zext64_fh]; rw [hx26N]; bv_omega)
            hx27N
            { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
              x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl,
              x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
              d8_eq := hcsAdd.d8_eq.trans (hcsSub.d8_eq.trans (hcsGe.d8_eq.trans hcsN.d8_eq)),
              d9_eq := hcsAdd.d9_eq.trans (hcsSub.d9_eq.trans (hcsGe.d9_eq.trans hcsN.d9_eq)),
              d10_eq := hcsAdd.d10_eq.trans (hcsSub.d10_eq.trans (hcsGe.d10_eq.trans hcsN.d10_eq)),
              d11_eq := hcsAdd.d11_eq.trans (hcsSub.d11_eq.trans (hcsGe.d11_eq.trans hcsN.d11_eq)),
              d12_eq := hcsAdd.d12_eq.trans (hcsSub.d12_eq.trans (hcsGe.d12_eq.trans hcsN.d12_eq)),
              d13_eq := hcsAdd.d13_eq.trans (hcsSub.d13_eq.trans (hcsGe.d13_eq.trans hcsN.d13_eq)),
              d14_eq := hcsAdd.d14_eq.trans (hcsSub.d14_eq.trans (hcsGe.d14_eq.trans hcsN.d14_eq)),
              d15_eq := hcsAdd.d15_eq.trans (hcsSub.d15_eq.trans (hcsGe.d15_eq.trans hcsN.d15_eq)) })

/-! ## 6. Exponent Parse, Overflow/Underflow, & Main Hex Digit Loop (`+0404..+081c`) -/

private theorem hex_post_6b4_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ops : F128Ops} {addStk subStk mulStk shStk : Nat} {ctxSh : SepProp} [SepPersistent ctxSh]
    (hPl : FloatscanHexPlacement pl)
    (C : FloatscanHexCallees onExit pl ops addStk subStk mulStk)
    (f rpos shend shlim tp : BitVec 64) (dqBuf dqShend dqShlim : Dfrac)
    (bs : List (BitVec 8)) (bits emin sign pok : BitVec 32) (oldErrno : BitVec 32)
    (hEmin : -17000 ≤ emin.toInt ∧ emin.toInt ≤ 0)
    (hshlim : shlim.msb = false)
    (hbd : rpos.toNat + bs.length ≤ 2 ^ 64)
    (hNoShend : ∀ i < bs.length, rpos + BitVec.ofNat 64 i ≠ shend)
    (rb0 rbE : MachineRegs) (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_le : 0xb0 ≤ rb0.sp.toNat)
    (cap : Nat) (hCap : hexCalleeStk addStk subStk mulStk shStk ≤ cap)
    (PSh QSh P : SepProp)
    (hShlim : ∀ idx, AbiCallOk onExit (pl.symAddr "__shlim") ctxSh
      { stackNeed := shStk,
        pre := fun rb => ⌜rb.x0 = f ∧ rb.x1 = 0#64⌝ ∗
          ptsTo (f + 0x08#64) .full (leBytes64 (rpos + BitVec.ofNat 64 idx)) ∗
          ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
          ptsTo (f + 0xc0#64) dqShlim (leBytes64 shlim) ∗ PSh,
        post := fun _ _ => QSh })
    (baseCons stCons : Nat) (hConsGe : 1 ≤ stCons) (hConsLe : baseCons + stCons ≤ bs.length)
    (cLast : BitVec 8)
    (hZeroAfter : (cLast ||| 0x20#8) = 0x70#8 → 0#8 ∈ bs.drop (baseCons + stCons))
    (rp1 : BitVec 64) (mantSh : BitVec 32) (frac : BitVec 128)
    (from6bc : Bool) (h6bc : from6bc = true → (cLast ||| 0x20#8) ≠ 0x70#8)
    (hsp : rbE.sp = rb0.sp - 0xb0#64)
    (hx0 : from6bc = false → BitVec.truncate 32 rbE.x0 = BitVec.zeroExtend 32 (cLast ||| 0x20#8))
    (hx19 : rbE.x19 = f)
    (hx20 : BitVec.truncate 32 rbE.x20 = pok)
    (hx21 : BitVec.truncate 32 rbE.x21 = bits)
    (hx22 : BitVec.truncate 32 rbE.x22 = emin)
    (hx24 : rbE.x24 = rp1)
    (hx26 : BitVec.truncate 32 rbE.x26 = mantSh)
    (hx27 : BitVec.truncate 32 rbE.x27 = sign)
    (hcs : CalleeSavedPreserved rb0 { rbE with
      x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21, x22 := rb0.x22,
      x23 := rb0.x23, x24 := rb0.x24, x25 := rb0.x25, x26 := rb0.x26,
      x27 := rb0.x27, x28 := rb0.x28, x29 := rb0.x29, sp := rb0.sp }) :
    let bsAfter := bs.drop (baseCons + stCons)
    let (expVal, consAfter, abortShlim) :=
      if (cLast ||| 0x20#8) = 0x70#8 then
        let (e, ec) := scanexpPure bsAfter pok
        if e = 0x8000000000000000#64 then
          if pok ≠ 0#32 then (0#64, stCons + ec - 1, false)
          else (0#64, stCons + ec, true)
        else (e, stCons + ec, false)
      else (0#64, stCons - 1, false)
    let res : FloatscanResult :=
      if abortShlim then
        { retVal := 0#128, consumed := consAfter, errnoOpt := none, didResetShlim := true }
      else if mantSh = 0#32 then
        { retVal := f128SignMulF64 sign 0#64, consumed := consAfter,
          errnoOpt := none, didResetShlim := false }
      else
        let e2Init : BitVec 64 := expVal + ((rp1 - 8#64) <<< 2)
        if (-emin.toInt) < e2Init.toInt then
          let sF := f128OfInt32 sign
          { retVal := ops.mulFn (ops.mulFn sF f128LdblMax) f128LdblMax,
            consumed := consAfter, errnoOpt := some 34#32, didResetShlim := false }
        else if e2Init.toInt < emin.toInt - 226 then
          let sF := f128OfInt32 sign
          { retVal := ops.mulFn (ops.mulFn sF f128LdblMin) f128LdblMin,
            consumed := consAfter, errnoOpt := some 34#32, didResetShlim := false }
        else
          let (mantN, fracN, e2N) := floatscanHexNorm ops mantSh frac e2Init 32
          let bitsSub := e2N.toInt + 32 - emin.toInt
          let bits' : BitVec 32 :=
            if bits.toInt ≤ bitsSub then bits
            else if bitsSub < 0 then 0#32
            else BitVec.ofInt 32 bitsSub
          let roundTerm :=
            if 112 < bits'.toInt then 0#128
            else
              let r1 := f64ToF128 (scalbnF64Model 0x3ff0000000000000#64 (144#32 - bits'))
              f128Copysign r1 (f128OfInt32 sign)
          let (mantR, fracR) :=
            if bits'.toInt ≤ 31 ∧ f128CmpLe fracN 0#128 ≠ 0#32 ∧ (mantN &&& 1#32) = 0#32 then
              (mantN + 1#32, 0#128)
            else (mantN, fracN)
          let signF := f128OfInt32 sign
          let yFrac := ops.mulFn signF fracR
          let yMant := ops.mulFn (f128OfUInt32 mantR) signF
          let yFinal := ops.subFn (ops.addFn (ops.addFn yMant roundTerm) yFrac) roundTerm
          let isErr := f128CmpLe yFinal 0#128 = 0#32
          { retVal := scalbnlModel ops.mulFn yFinal (BitVec.truncate 32 e2N),
            consumed := consAfter,
            errnoOpt := if isErr then some 34#32 else none,
            didResetShlim := false }
    Reaches onExit (pl.atomAddr floatscanAtom.id + if from6bc then 0x6bc#64 else 0x6b4#64)
      (CodeAtomLoaded floatscanAtom pl ∗ hexRodataPts pl ∗ C.ctx ∗ ctxSh ∗ regsOwn rbE ∗
        StackBelow (rb0.sp - 0xb0#64) cap ∗
        ptsTo (rb0.sp - 0xb0#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        ptsTo (rb0.sp - 0xa0#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
        ptsTo (rb0.sp - 0x90#64) .full (leBytes64 rb0.x21 ++ leBytes64 rb0.x22) ∗
        ptsTo (rb0.sp - 0x80#64) .full (leBytes64 rb0.x23 ++ leBytes64 rb0.x24) ∗
        ptsTo (rb0.sp - 0x70#64) .full (leBytes64 rb0.x25 ++ leBytes64 rb0.x26) ∗
        ptsTo (rb0.sp - 0x60#64) .full (leBytes64 rb0.x27 ++ leBytes64 rb0.x28) ∗
        ptsToUninit (rb0.sp - 0x50#64) 16 ∗
        ptsTo (rb0.sp - 0x40#64) .full (leBytes128 frac) ∗
        ptsToUninit (rb0.sp - 0x30#64) 48 ∗
        ptsTo (f + 0x08#64) .full (leBytes64 (rpos + BitVec.ofNat 64 (baseCons + stCons))) ∗
        ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
        ptsTo (f + 0xc0#64) dqShlim (leBytes64 shlim) ∗
        ptsTo rpos dqBuf bs ∗
        tpidrOwn .discarded tp ∗
        ptsTo (tp - 0xa4#64) .full (leBytes32 oldErrno) ∗ PSh ∗ P)
      fun pc' =>
        ⌜pc' = rb0.x30⌝ ∗
        sepExists fun rb' =>
          ⌜CalleeSavedPreserved rb0 rb' ∧ rb'.simd.v0 = res.retVal⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp (cap + 0xb0) ∗
          hexPostPred f rpos shend shlim tp dqBuf dqShend dqShlim bs oldErrno baseCons res PSh QSh P := by
  have ⟨hSym, _, _, _, _, _, _, hv6f8, hv70c, hv71c, hv72c, _, hv77c, hv79c, hv7c0,
        hv7dc, hv7f0, hv800, hv810, _⟩ := hPl
  have hsp16 : (rb0.sp - 0xb0#64).toNat % 16 = 0 := sp_sub_0xb0_align16 hsp0
  have hCap0 : hexCalleeStk addStk subStk mulStk 0 ≤ cap := by
    dsimp only [hexCalleeStk] at hCap ⊢; omega
  have hCapGe : hexCalleeStk addStk subStk mulStk shStk ≤ cap := hCap
  dsimp only [hexCalleeStk] at hCapGe
  -- Continuation from `+06d4` given `x0 = expVal`, `rpos = rpos + (baseCons + consFin)`
  have hAt6d4 : ∀ (expV : BitVec 64) (consFin : Nat) (rbD : MachineRegs),
      rbD.sp = rb0.sp - 0xb0#64 →
      rbD.x0 = expV →
      BitVec.truncate 32 rbD.x21 = bits →
      BitVec.truncate 32 rbD.x22 = emin →
      rbD.x24 = rp1 →
      BitVec.truncate 32 rbD.x26 = mantSh →
      BitVec.truncate 32 rbD.x27 = sign →
      CalleeSavedPreserved rb0 { rbD with
        x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21, x22 := rb0.x22,
        x23 := rb0.x23, x24 := rb0.x24, x25 := rb0.x25, x26 := rb0.x26,
        x27 := rb0.x27, x28 := rb0.x28, x29 := rb0.x29, sp := rb0.sp } →
      let resD : FloatscanResult :=
        if mantSh = 0#32 then
          { retVal := f128SignMulF64 sign 0#64, consumed := consFin,
            errnoOpt := none, didResetShlim := false }
        else
          let e2Init : BitVec 64 := expV + ((rp1 - 8#64) <<< 2)
          if (-emin.toInt) < e2Init.toInt then
            let sF := f128OfInt32 sign
            { retVal := ops.mulFn (ops.mulFn sF f128LdblMax) f128LdblMax,
              consumed := consFin, errnoOpt := some 34#32, didResetShlim := false }
          else if e2Init.toInt < emin.toInt - 226 then
            let sF := f128OfInt32 sign
            { retVal := ops.mulFn (ops.mulFn sF f128LdblMin) f128LdblMin,
              consumed := consFin, errnoOpt := some 34#32, didResetShlim := false }
          else
            let (mantN, fracN, e2N) := floatscanHexNorm ops mantSh frac e2Init 32
            let bitsSub := e2N.toInt + 32 - emin.toInt
            let bits' : BitVec 32 :=
              if bits.toInt ≤ bitsSub then bits
              else if bitsSub < 0 then 0#32
              else BitVec.ofInt 32 bitsSub
            let roundTerm :=
              if 112 < bits'.toInt then 0#128
              else
                let r1 := f64ToF128 (scalbnF64Model 0x3ff0000000000000#64 (144#32 - bits'))
                f128Copysign r1 (f128OfInt32 sign)
            let (mantR, fracR) :=
              if bits'.toInt ≤ 31 ∧ f128CmpLe fracN 0#128 ≠ 0#32 ∧ (mantN &&& 1#32) = 0#32 then
                (mantN + 1#32, 0#128)
              else (mantN, fracN)
            let signF := f128OfInt32 sign
            let yFrac := ops.mulFn signF fracR
            let yMant := ops.mulFn (f128OfUInt32 mantR) signF
            let yFinal := ops.subFn (ops.addFn (ops.addFn yMant roundTerm) yFrac) roundTerm
            let isErr := f128CmpLe yFinal 0#128 = 0#32
            { retVal := scalbnlModel ops.mulFn yFinal (BitVec.truncate 32 e2N),
              consumed := consFin,
              errnoOpt := if isErr then some 34#32 else none,
              didResetShlim := false }
      Reaches onExit (pl.atomAddr floatscanAtom.id + 0x6d4#64)
        (CodeAtomLoaded floatscanAtom pl ∗ hexRodataPts pl ∗ C.ctx ∗ regsOwn rbD ∗
          StackBelow (rb0.sp - 0xb0#64) cap ∗
          ptsTo (rb0.sp - 0xb0#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
          ptsTo (rb0.sp - 0xa0#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
          ptsTo (rb0.sp - 0x90#64) .full (leBytes64 rb0.x21 ++ leBytes64 rb0.x22) ∗
          ptsTo (rb0.sp - 0x80#64) .full (leBytes64 rb0.x23 ++ leBytes64 rb0.x24) ∗
          ptsTo (rb0.sp - 0x70#64) .full (leBytes64 rb0.x25 ++ leBytes64 rb0.x26) ∗
          ptsTo (rb0.sp - 0x60#64) .full (leBytes64 rb0.x27 ++ leBytes64 rb0.x28) ∗
          ptsToUninit (rb0.sp - 0x50#64) 16 ∗
          ptsTo (rb0.sp - 0x40#64) .full (leBytes128 frac) ∗
          ptsToUninit (rb0.sp - 0x30#64) 48 ∗
          ptsTo (f + 0x08#64) .full (leBytes64 (rpos + BitVec.ofNat 64 (baseCons + consFin))) ∗
          ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
          ptsTo (f + 0xc0#64) dqShlim (leBytes64 shlim) ∗
          ptsTo rpos dqBuf bs ∗
          tpidrOwn .discarded tp ∗
          ptsTo (tp - 0xa4#64) .full (leBytes32 oldErrno) ∗ PSh ∗ P)
        fun pc' =>
          ⌜pc' = rb0.x30⌝ ∗
          sepExists fun rb' =>
            ⌜CalleeSavedPreserved rb0 rb' ∧ rb'.simd.v0 = resD.retVal⌝ ∗
            regsOwn rb' ∗ StackBelow rb0.sp (cap + 0xb0) ∗
            hexPostPred f rpos shend shlim tp dqBuf dqShend dqShlim bs oldErrno baseCons resD PSh QSh P := by
    intro expV consFin rbD hspD hx0D hx21D hx22D hx24D hx26D hx27D hcsD
    have hrbD : rbD = { rbD with x0 := expV, x24 := rp1, sp := rb0.sp - 0xb0#64 } := by
      cases rbD; simp only [MachineRegs.mk.injEq, true_and, and_true]; exact ⟨hx0D, hx24D, hspD⟩
    sep_apply (Entails.of_eq (congrArg regsOwn hrbD))
    have hCtx : (CodeAtomLoaded floatscanAtom pl ∗ C.ctx) ⊢ C.ctx := by sep_perm
    sym_branch hMant0
    · have hM0 : mantSh = 0#32 := by rw [← hx26D]; simpa using hMant0
      simp only [hM0, ↓reduceIte]
      sym_steps 3
      sym_call (AbiCallOk.mono_ctx hCtx C.hExtend)
      have hcsE : CalleeSavedPreserved _ rb_ret := hcs
      sym_open_inv as ⟨hExtRet⟩
      have hV0 : rb_ret.simd.v0 = f128SignMulF64 sign 0#64 := by
        rw [hExtRet, hx27D, extractLsb64_zext128_fh]
        rfl
      sep_apply (stackFrame_ptsTo_to_uninit_len (addr := rb0.sp - 0x40#64) (bs := leBytes128 frac) (len := 16) (by simp))
      stack_frame join (rb0.sp - 0x50#64)
      sym_bind_regs rbRetZ
      exact Reaches.mono_pre (by sep_frame)
        (Reaches.mono_post (fun _ => sepConj_mono (Entails.refl _) (sepExists_mono fun _ => by
          unfold hexPostPred; simp only [Bool.false_eq_true, ↓reduceIte, Option.getD]; sep_frame))
        (hex_ret_730_ok onExit pl hPl 0x780#64 (Or.inr (Or.inl rfl)) rb0 rbRetZ
          (f128SignMulF64 sign 0#64) hsp0 hsp_le rfl hV0
          { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
            x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl,
            x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
            d8_eq := hcsE.d8_eq.trans hcsD.d8_eq, d9_eq := hcsE.d9_eq.trans hcsD.d9_eq,
            d10_eq := hcsE.d10_eq.trans hcsD.d10_eq, d11_eq := hcsE.d11_eq.trans hcsD.d11_eq,
            d12_eq := hcsE.d12_eq.trans hcsD.d12_eq, d13_eq := hcsE.d13_eq.trans hcsD.d13_eq,
            d14_eq := hcsE.d14_eq.trans hcsD.d14_eq, d15_eq := hcsE.d15_eq.trans hcsD.d15_eq }
          cap (ptsTo (f + 0x08#64) .full (leBytes64 (rpos + BitVec.ofNat 64 (baseCons + consFin))) ∗
            ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
            ptsTo (f + 0xc0#64) dqShlim (leBytes64 shlim) ∗
            ptsTo rpos dqBuf bs ∗ tpidrOwn .discarded tp ∗
            ptsTo (tp - 0xa4#64) .full (leBytes32 oldErrno) ∗ PSh ∗ P)))
    · have hMNe0 : mantSh ≠ 0#32 := by rw [← hx26D]; simpa using hMant0
      simp only [hMNe0, ↓reduceIte]
      sym_steps 4
      have hNegEmin := neg_emin_sext64_fh emin hEmin
      sym_branch hOvf
      · have hGtOvf : (-emin.toInt) < (expV + ((rp1 - 8#64) <<< 2)).toInt := by
          rw [hx22D, show BitVec.truncate 32 0#64 = 0#32 from rfl] at hOvf
          have h1 := BitVec.slt_iff_toInt_lt.mp hOvf
          omega
        simp only [hGtOvf, ↓reduceIte]
        unfold hexRodataPts
        sym_call (AbiCallOk.mono_ctx hCtx (C.hErrno tp))
        have hcsE1 := hcs
        sym_open_inv as ⟨hErrPtr⟩
        rw [hErrPtr]
        sym_steps 4
        sym_call (AbiCallOk.mono_ctx hCtx C.hFloatSi)
        have hcsE2 := hcs
        sym_open_inv as ⟨hSiRet⟩
        have hSF : rb_ret.simd.v0 = f128OfInt32 sign := by
          rw [hSiRet]
          rw [show BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
            BitVec.zeroExtend 64 (BitVec.truncate 32 rbD.x27)) = sign by
            rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) = 0#64 from rfl, BitVec.zero_or,
              truncate32_zext64_fh, hx27D]]
        sym_steps 3
        rw [hSF]
        sym_call (AbiCallOk.mono_ctx hCtx C.hMul)
        have hcsE3 := hcs
        sym_open_inv as ⟨hM1Ret⟩
        sym_steps 3
        rw [hM1Ret]
        sym_call (AbiCallOk.mono_ctx hCtx C.hMul)
        have hcsE4 := hcs
        sym_open_inv as ⟨hM2Ret⟩
        have hV0 : rb_ret.simd.v0 = ops.mulFn (ops.mulFn (f128OfInt32 sign) f128LdblMax) f128LdblMax := hM2Ret
        sep_apply (stackFrame_ptsTo_to_uninit_len (addr := rb0.sp - 0x40#64) (bs := leBytes128 frac) (len := 16) (by simp))
        stack_frame join (rb0.sp - 0x50#64)
        sym_bind_regs rbRetOvf
        exact Reaches.mono_pre (by sep_frame)
          (Reaches.mono_post (fun _ => sepConj_mono (Entails.refl _) (sepExists_mono fun _ => by
            unfold hexPostPred; simp only [Bool.false_eq_true, ↓reduceIte, Option.getD]; sep_frame))
          (hex_ret_730_ok onExit pl hPl 0x814#64 (Or.inr (Or.inr rfl)) rb0 rbRetOvf _ hsp0 hsp_le
            rfl hV0
            { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
              x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl,
              x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
              d8_eq := hcsE4.d8_eq.trans (hcsE3.d8_eq.trans (hcsE2.d8_eq.trans (hcsE1.d8_eq.trans hcsD.d8_eq))),
              d9_eq := hcsE4.d9_eq.trans (hcsE3.d9_eq.trans (hcsE2.d9_eq.trans (hcsE1.d9_eq.trans hcsD.d9_eq))),
              d10_eq := hcsE4.d10_eq.trans (hcsE3.d10_eq.trans (hcsE2.d10_eq.trans (hcsE1.d10_eq.trans hcsD.d10_eq))),
              d11_eq := hcsE4.d11_eq.trans (hcsE3.d11_eq.trans (hcsE2.d11_eq.trans (hcsE1.d11_eq.trans hcsD.d11_eq))),
              d12_eq := hcsE4.d12_eq.trans (hcsE3.d12_eq.trans (hcsE2.d12_eq.trans (hcsE1.d12_eq.trans hcsD.d12_eq))),
              d13_eq := hcsE4.d13_eq.trans (hcsE3.d13_eq.trans (hcsE2.d13_eq.trans (hcsE1.d13_eq.trans hcsD.d13_eq))),
              d14_eq := hcsE4.d14_eq.trans (hcsE3.d14_eq.trans (hcsE2.d14_eq.trans (hcsE1.d14_eq.trans hcsD.d14_eq))),
              d15_eq := hcsE4.d15_eq.trans (hcsE3.d15_eq.trans (hcsE2.d15_eq.trans (hcsE1.d15_eq.trans hcsD.d15_eq))) }
            cap (ptsTo (f + 0x08#64) .full (leBytes64 (rpos + BitVec.ofNat 64 (baseCons + consFin))) ∗
              ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
              ptsTo (f + 0xc0#64) dqShlim (leBytes64 shlim) ∗
              ptsTo rpos dqBuf bs ∗ tpidrOwn .discarded tp ∗
              ptsTo (tp - 0xa4#64) .full (leBytes32 34#32) ∗ PSh ∗ P)))
      · have hNotOvf : ¬ ((-emin.toInt) < (expV + ((rp1 - 8#64) <<< 2)).toInt) := by
          rw [hx22D, show BitVec.truncate 32 0#64 = 0#32 from rfl] at hOvf
          intro hlt
          have ht := BitVec.slt_iff_toInt_lt.mpr (by omega : (BitVec.signExtend 64 (0#32 - emin)).toInt < (expV + ((rp1 - 8#64) <<< 2)).toInt)
          rw [hOvf] at ht; cases ht
        simp only [hNotOvf, ↓reduceIte]
        sym_steps 2
        have hSub226 := sub226_sext64_fh emin hEmin
        sym_branch hGeUnd
        · have hNotUnd : ¬ ((expV + ((rp1 - 8#64) <<< 2)).toInt < emin.toInt - 226) := by
            rw [hx22D, show BitVec.truncate 32 0xe2#64 = 0xe2#32 from rfl] at hGeUnd
            have h1 := BitVec.sle_iff_toInt_le.mp hGeUnd
            omega
          simp only [hNotUnd, ↓reduceIte]
          have hHasBit : ∃ j < 32, j ≤ 31 ∧ mantSh.getLsbD (31 - j) = true := by
            refine Classical.byContradiction fun hall => hMNe0 ?_
            apply BitVec.eq_of_getLsbD_eq; intro i hi
            rw [BitVec.getLsbD_zero]
            cases hbi : mantSh.getLsbD i with
            | false => rfl
            | true =>
              exfalso; apply hall; refine ⟨31 - i, by omega, by omega, ?_⟩
              rw [show 31 - (31 - i) = i by omega]; exact hbi
          have hPostNorm : ∀ (normT : BitVec 32 × BitVec 128 × BitVec 64) (rb' : MachineRegs),
              let (mantN, fracN, e2N) := normT
              let bitsSub := e2N.toInt + 32 - emin.toInt
              let bits' : BitVec 32 :=
                if bits.toInt ≤ bitsSub then bits
                else if bitsSub < 0 then 0#32
                else BitVec.ofInt 32 bitsSub
              let roundTerm :=
                if 112 < bits'.toInt then 0#128
                else
                  let r1 := f64ToF128 (scalbnF64Model 0x3ff0000000000000#64 (144#32 - bits'))
                  f128Copysign r1 (f128OfInt32 sign)
              let (mantR, fracR) :=
                if bits'.toInt ≤ 31 ∧ f128CmpLe fracN 0#128 ≠ 0#32 ∧ (mantN &&& 1#32) = 0#32 then
                  (mantN + 1#32, 0#128)
                else (mantN, fracN)
              let signF := f128OfInt32 sign
              let yFrac := ops.mulFn signF fracR
              let yMant := ops.mulFn (f128OfUInt32 mantR) signF
              let yFinal := ops.subFn (ops.addFn (ops.addFn yMant roundTerm) yFrac) roundTerm
              let isErr := f128CmpLe yFinal 0#128 = 0#32
              (⌜CalleeSavedPreserved rb0 rb' ∧
                  rb'.simd.v0 = scalbnlModel ops.mulFn yFinal (BitVec.truncate 32 e2N)⌝ ∗
                regsOwn rb' ∗ StackBelow rb0.sp (cap + 0xb0) ∗
                tpidrOwn .discarded tp ∗
                ptsTo (tp - 0xa4#64) .full (leBytes32 (if isErr then 34#32 else oldErrno)) ∗
                (ptsTo (f + 0x08#64) .full (leBytes64 (rpos + BitVec.ofNat 64 (baseCons + consFin))) ∗
                  ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
                  ptsTo (f + 0xc0#64) dqShlim (leBytes64 shlim) ∗
                  ptsTo rpos dqBuf bs ∗ PSh ∗ P)) ⊢
              (⌜CalleeSavedPreserved rb0 rb' ∧
                  rb'.simd.v0 = scalbnlModel ops.mulFn yFinal (BitVec.truncate 32 e2N)⌝ ∗
                regsOwn rb' ∗ StackBelow rb0.sp (cap + 0xb0) ∗
                hexPostPred f rpos shend shlim tp dqBuf dqShend dqShlim bs oldErrno baseCons
                  { retVal := scalbnlModel ops.mulFn yFinal (BitVec.truncate 32 e2N),
                    consumed := consFin,
                    errnoOpt := if isErr then some 34#32 else none,
                    didResetShlim := false } PSh QSh P) := by
            intro ⟨mN, fN, eN⟩ rb'
            unfold hexPostPred
            simp only [Bool.false_eq_true, ↓reduceIte, option_getD_ite_some_fh]
            sep_frame
          sym_bind_regs rbN
          exact Reaches.mono_pre (by sep_perm)
            (Reaches.mono_post (fun _ => sepConj_mono (Entails.refl _)
              (sepExists_mono fun rb' => hPostNorm (floatscanHexNorm ops mantSh frac (expV + ((rp1 - 8#64) <<< 2)) 32) rb'))
            (hex_norm_82c_ok onExit pl hPl C tp oldErrno bits emin sign (by omega) rb0 hsp0 hsp_le cap hCap0
              (ptsTo (f + 0x08#64) .full (leBytes64 (rpos + BitVec.ofNat 64 (baseCons + consFin))) ∗
                ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
                ptsTo (f + 0xc0#64) dqShlim (leBytes64 shlim) ∗
                ptsTo rpos dqBuf bs ∗ PSh ∗ P)
              32 mantSh frac (expV + ((rp1 - 8#64) <<< 2)) hHasBit (by omega)
              rbN rfl rfl hx21D hx22D hx26D hx27D
              { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
                x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl,
                x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
                d8_eq := hcsD.d8_eq, d9_eq := hcsD.d9_eq, d10_eq := hcsD.d10_eq, d11_eq := hcsD.d11_eq,
                d12_eq := hcsD.d12_eq, d13_eq := hcsD.d13_eq, d14_eq := hcsD.d14_eq, d15_eq := hcsD.d15_eq }))
        · have hUnd : (expV + ((rp1 - 8#64) <<< 2)).toInt < emin.toInt - 226 := by
            rw [hx22D, show BitVec.truncate 32 0xe2#64 = 0xe2#32 from rfl] at hGeUnd
            have h1 : ¬ (BitVec.signExtend 64 (emin - 0xe2#32)).toInt ≤ (expV + ((rp1 - 8#64) <<< 2)).toInt := by
              intro hle; have ht := BitVec.sle_iff_toInt_le.mpr hle; rw [hGeUnd] at ht; cases ht
            omega
          simp only [hUnd, ↓reduceIte]
          unfold hexRodataPts
          sym_call (AbiCallOk.mono_ctx hCtx (C.hErrno tp))
          have hcsU1 := hcs
          sym_open_inv as ⟨hErrPtr⟩
          rw [hErrPtr]
          sym_steps 4
          sym_call (AbiCallOk.mono_ctx hCtx C.hFloatSi)
          have hcsU2 := hcs
          sym_open_inv as ⟨hSiRet⟩
          have hSF : rb_ret.simd.v0 = f128OfInt32 sign := by
            rw [hSiRet]
            rw [show BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
              BitVec.zeroExtend 64 (BitVec.truncate 32 rbD.x27)) = sign by
              rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) = 0#64 from rfl, BitVec.zero_or,
                truncate32_zext64_fh, hx27D]]
          sym_steps 3
          rw [hSF]
          sym_call (AbiCallOk.mono_ctx hCtx C.hMul)
          have hcsU3 := hcs
          sym_open_inv as ⟨hM1Ret⟩
          sym_steps 3
          rw [hM1Ret]
          sym_call (AbiCallOk.mono_ctx hCtx C.hMul)
          have hcsU4 := hcs
          sym_open_inv as ⟨hM2Ret⟩
          have hV0 : rb_ret.simd.v0 = ops.mulFn (ops.mulFn (f128OfInt32 sign) f128LdblMin) f128LdblMin := hM2Ret
          sep_apply (stackFrame_ptsTo_to_uninit_len (addr := rb0.sp - 0x40#64) (bs := leBytes128 frac) (len := 16) (by simp))
          stack_frame join (rb0.sp - 0x50#64)
          sym_bind_regs rbRetUnd
          exact Reaches.mono_pre (by sep_frame)
            (Reaches.mono_post (fun _ => sepConj_mono (Entails.refl _) (sepExists_mono fun _ => by
              unfold hexPostPred; simp only [Bool.false_eq_true, ↓reduceIte, Option.getD]; sep_frame))
            (hex_ret_730_ok onExit pl hPl 0x730#64 (Or.inl rfl) rb0 rbRetUnd _ hsp0 hsp_le
              rfl hV0
              { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
                x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl,
                x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
                d8_eq := hcsU4.d8_eq.trans (hcsU3.d8_eq.trans (hcsU2.d8_eq.trans (hcsU1.d8_eq.trans hcsD.d8_eq))),
                d9_eq := hcsU4.d9_eq.trans (hcsU3.d9_eq.trans (hcsU2.d9_eq.trans (hcsU1.d9_eq.trans hcsD.d9_eq))),
                d10_eq := hcsU4.d10_eq.trans (hcsU3.d10_eq.trans (hcsU2.d10_eq.trans (hcsU1.d10_eq.trans hcsD.d10_eq))),
                d11_eq := hcsU4.d11_eq.trans (hcsU3.d11_eq.trans (hcsU2.d11_eq.trans (hcsU1.d11_eq.trans hcsD.d11_eq))),
                d12_eq := hcsU4.d12_eq.trans (hcsU3.d12_eq.trans (hcsU2.d12_eq.trans (hcsU1.d12_eq.trans hcsD.d12_eq))),
                d13_eq := hcsU4.d13_eq.trans (hcsU3.d13_eq.trans (hcsU2.d13_eq.trans (hcsU1.d13_eq.trans hcsD.d13_eq))),
                d14_eq := hcsU4.d14_eq.trans (hcsU3.d14_eq.trans (hcsU2.d14_eq.trans (hcsU1.d14_eq.trans hcsD.d14_eq))),
                d15_eq := hcsU4.d15_eq.trans (hcsU3.d15_eq.trans (hcsU2.d15_eq.trans (hcsU1.d15_eq.trans hcsD.d15_eq))) }
              cap (ptsTo (f + 0x08#64) .full (leBytes64 (rpos + BitVec.ofNat 64 (baseCons + consFin))) ∗
                ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
                ptsTo (f + 0xc0#64) dqShlim (leBytes64 shlim) ∗
                ptsTo rpos dqBuf bs ∗ tpidrOwn .discarded tp ∗
                ptsTo (tp - 0xa4#64) .full (leBytes32 34#32) ∗ PSh ∗ P)))
  -- Unget helper at `+06bc` (when `shlim.msb = false`, decrements `rpos` by 1 and sets `x0 := 0`)
  have hAt6bc : ∀ (consCur : Nat) (hGe1 : 1 ≤ consCur) (rbU : MachineRegs),
      rbU.sp = rb0.sp - 0xb0#64 →
      rbU.x19 = f →
      BitVec.truncate 32 rbU.x21 = bits →
      BitVec.truncate 32 rbU.x22 = emin →
      rbU.x24 = rp1 →
      BitVec.truncate 32 rbU.x26 = mantSh →
      BitVec.truncate 32 rbU.x27 = sign →
      CalleeSavedPreserved rb0 { rbU with
        x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21, x22 := rb0.x22,
        x23 := rb0.x23, x24 := rb0.x24, x25 := rb0.x25, x26 := rb0.x26,
        x27 := rb0.x27, x28 := rb0.x28, x29 := rb0.x29, sp := rb0.sp } →
      let resU : FloatscanResult :=
        if mantSh = 0#32 then
          { retVal := f128SignMulF64 sign 0#64, consumed := consCur - 1,
            errnoOpt := none, didResetShlim := false }
        else
          let e2Init : BitVec 64 := 0#64 + ((rp1 - 8#64) <<< 2)
          if (-emin.toInt) < e2Init.toInt then
            let sF := f128OfInt32 sign
            { retVal := ops.mulFn (ops.mulFn sF f128LdblMax) f128LdblMax,
              consumed := consCur - 1, errnoOpt := some 34#32, didResetShlim := false }
          else if e2Init.toInt < emin.toInt - 226 then
            let sF := f128OfInt32 sign
            { retVal := ops.mulFn (ops.mulFn sF f128LdblMin) f128LdblMin,
              consumed := consCur - 1, errnoOpt := some 34#32, didResetShlim := false }
          else
            let (mantN, fracN, e2N) := floatscanHexNorm ops mantSh frac e2Init 32
            let bitsSub := e2N.toInt + 32 - emin.toInt
            let bits' : BitVec 32 :=
              if bits.toInt ≤ bitsSub then bits
              else if bitsSub < 0 then 0#32
              else BitVec.ofInt 32 bitsSub
            let roundTerm :=
              if 112 < bits'.toInt then 0#128
              else
                let r1 := f64ToF128 (scalbnF64Model 0x3ff0000000000000#64 (144#32 - bits'))
                f128Copysign r1 (f128OfInt32 sign)
            let (mantR, fracR) :=
              if bits'.toInt ≤ 31 ∧ f128CmpLe fracN 0#128 ≠ 0#32 ∧ (mantN &&& 1#32) = 0#32 then
                (mantN + 1#32, 0#128)
              else (mantN, fracN)
            let signF := f128OfInt32 sign
            let yFrac := ops.mulFn signF fracR
            let yMant := ops.mulFn (f128OfUInt32 mantR) signF
            let yFinal := ops.subFn (ops.addFn (ops.addFn yMant roundTerm) yFrac) roundTerm
            let isErr := f128CmpLe yFinal 0#128 = 0#32
            { retVal := scalbnlModel ops.mulFn yFinal (BitVec.truncate 32 e2N),
              consumed := consCur - 1,
              errnoOpt := if isErr then some 34#32 else none,
              didResetShlim := false }
      Reaches onExit (pl.atomAddr floatscanAtom.id + 0x6bc#64)
        (CodeAtomLoaded floatscanAtom pl ∗ hexRodataPts pl ∗ C.ctx ∗ regsOwn rbU ∗
          StackBelow (rb0.sp - 0xb0#64) cap ∗
          ptsTo (rb0.sp - 0xb0#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
          ptsTo (rb0.sp - 0xa0#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
          ptsTo (rb0.sp - 0x90#64) .full (leBytes64 rb0.x21 ++ leBytes64 rb0.x22) ∗
          ptsTo (rb0.sp - 0x80#64) .full (leBytes64 rb0.x23 ++ leBytes64 rb0.x24) ∗
          ptsTo (rb0.sp - 0x70#64) .full (leBytes64 rb0.x25 ++ leBytes64 rb0.x26) ∗
          ptsTo (rb0.sp - 0x60#64) .full (leBytes64 rb0.x27 ++ leBytes64 rb0.x28) ∗
          ptsToUninit (rb0.sp - 0x50#64) 16 ∗
          ptsTo (rb0.sp - 0x40#64) .full (leBytes128 frac) ∗
          ptsToUninit (rb0.sp - 0x30#64) 48 ∗
          ptsTo (f + 0x08#64) .full (leBytes64 (rpos + BitVec.ofNat 64 (baseCons + consCur))) ∗
          ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
          ptsTo (f + 0xc0#64) dqShlim (leBytes64 shlim) ∗
          ptsTo rpos dqBuf bs ∗
          tpidrOwn .discarded tp ∗
          ptsTo (tp - 0xa4#64) .full (leBytes32 oldErrno) ∗ PSh ∗ P)
        fun pc' =>
          ⌜pc' = rb0.x30⌝ ∗
          sepExists fun rb' =>
            ⌜CalleeSavedPreserved rb0 rb' ∧ rb'.simd.v0 = resU.retVal⌝ ∗
            regsOwn rb' ∗ StackBelow rb0.sp (cap + 0xb0) ∗
            hexPostPred f rpos shend shlim tp dqBuf dqShend dqShlim bs oldErrno baseCons resU PSh QSh P := by
    intro consCur hGe1 rbU hspU hx19U hx21U hx22U hx24U hx26U hx27U hcsU
    have hrbU : rbU = { rbU with x19 := f, sp := rb0.sp - 0xb0#64 } := by
      cases rbU; simp only [MachineRegs.mk.injEq, true_and, and_true]; exact ⟨hx19U, hspU⟩
    sep_apply (Entails.of_eq (congrArg regsOwn hrbU))
    sym_steps 1
    sym_branch hShNeg
    · exfalso
      rw [← BitVec.msb_eq_getLsbD_last, hshlim] at hShNeg; cases hShNeg
    · sym_steps 4
      have hRposSub := rpos_sub_one_fh rpos baseCons consCur hGe1
      sym_bind_regs rbD
      exact Reaches.mono_pre (by rw [hRposSub]; sep_perm)
        (hAt6d4 0#64 (consCur - 1) rbD rfl rfl hx21U hx22U hx24U hx26U hx27U
          { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
            x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl,
            x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
            d8_eq := hcsU.d8_eq, d9_eq := hcsU.d9_eq, d10_eq := hcsU.d10_eq, d11_eq := hcsU.d11_eq,
            d12_eq := hcsU.d12_eq, d13_eq := hcsU.d13_eq, d14_eq := hcsU.d14_eq, d15_eq := hcsU.d15_eq })
  -- Entry `+06b4` or `+06bc`:
  cases from6bc with
  | true =>
    have hPNe : (cLast ||| 0x20#8) ≠ 0x70#8 := h6bc rfl
    simp only [hPNe, ↓reduceIte]
    exact Reaches.mono_pre (by sep_frame)
      (hAt6bc stCons hConsGe rbE hsp hx19 hx21 hx22 hx24 hx26 hx27 hcs)
  | false =>
    have hx0' := hx0 rfl
    have hrbE : rbE = { rbE with x19 := f, sp := rb0.sp - 0xb0#64 } := by
      cases rbE; simp only [MachineRegs.mk.injEq, true_and, and_true]; exact ⟨hx19, hsp⟩
    sep_apply (Entails.of_eq (congrArg regsOwn hrbE))
    sym_steps 1
    sym_branch hIsP
    · have hPEq : (cLast ||| 0x20#8) = 0x70#8 := by
        have h1 : BitVec.truncate 32 rbE.x0 = 0x70#32 := by simpa using hIsP
        rw [hx0'] at h1; exact zext32_eq_70_fh _ h1
      simp only [hPEq, ↓reduceIte]
      have hZeroP : 0#8 ∈ bs.drop (baseCons + stCons) := hZeroAfter hPEq
      have hStop : ScanexpHasStop (bs.drop (baseCons + stCons)) := scanexpHasStop_of_mem_zero hZeroP
      sym_steps 2
      have hSplitBuf := ptsTo_split_drop_fh rpos dqBuf bs (baseCons + stCons) hConsLe hbd
      sep_apply (Entails.of_eq hSplitBuf)
      have hCtx : (CodeAtomLoaded floatscanAtom pl ∗ hexRodataPts pl ∗ C.ctx ∗ ctxSh) ⊢ C.ctx := by sep_perm
      have hScan : AbiCallOk onExit (pl.atomAddr scanexpAtom.id) C.ctx
          (scanexpSpec f (rpos + BitVec.ofNat 64 (baseCons + stCons)) shend shlim pok
            dqBuf dqShend dqShlim (bs.drop (baseCons + stCons))) :=
        C.hScanexp f (rpos + BitVec.ofNat 64 (baseCons + stCons)) shend shlim pok
          dqBuf dqShend dqShlim (bs.drop (baseCons + stCons))
      have hDropBd : (rpos + BitVec.ofNat 64 (baseCons + stCons)).toNat +
          (bs.drop (baseCons + stCons)).length ≤ 2 ^ 64 := by
        rw [List.length_drop]; exact add_ofNat_lt_fh rpos (baseCons + stCons) bs.length hConsLe hbd
      have hDropNoShend : ∀ i < (bs.drop (baseCons + stCons)).length,
          rpos + BitVec.ofNat 64 (baseCons + stCons + i) ≠ shend := by
        intro i hi; simp only [List.length_drop] at hi
        exact hNoShend (baseCons + stCons + i) (by omega)
      have hcs0 := hcs
      sym_call (AbiCallOk.mono_ctx hCtx hScan)
      have hcsSc : CalleeSavedPreserved _ rb_ret := hcs
      sym_open_inv as ⟨hExpRet⟩
      sep_apply (Entails.of_eq hSplitBuf.symm)
      rw [Nat.add_assoc baseCons stCons]
      sym_steps 2
      have hcsScAll : CalleeSavedPreserved rb0 { rb_ret with
          x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21, x22 := rb0.x22,
          x23 := rb0.x23, x24 := rb0.x24, x25 := rb0.x25, x26 := rb0.x26,
          x27 := rb0.x27, x28 := rb0.x28, x29 := rb0.x29, sp := rb0.sp } :=
        { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
          x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl,
          x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
          d8_eq := hcsSc.d8_eq.trans hcs0.d8_eq, d9_eq := hcsSc.d9_eq.trans hcs0.d9_eq,
          d10_eq := hcsSc.d10_eq.trans hcs0.d10_eq, d11_eq := hcsSc.d11_eq.trans hcs0.d11_eq,
          d12_eq := hcsSc.d12_eq.trans hcs0.d12_eq, d13_eq := hcsSc.d13_eq.trans hcs0.d13_eq,
          d14_eq := hcsSc.d14_eq.trans hcs0.d14_eq, d15_eq := hcsSc.d15_eq.trans hcs0.d15_eq }
      sym_branch hExpOk
      · have hNotMin : (scanexpPure (bs.drop (baseCons + stCons)) pok).1 ≠ 0x8000000000000000#64 := by
          rw [← hExpRet]; simpa using hExpOk
        simp only [hNotMin, ↓reduceIte]
        sym_bind_regs rbScD
        exact Reaches.mono_pre (by sep_frame)
          (hAt6d4 (scanexpPure (bs.drop (baseCons + stCons)) pok).1
            (stCons + (scanexpPure (bs.drop (baseCons + stCons)) pok).2) rbScD
            rfl hExpRet hx21 hx22 hx24 hx26 hx27
            { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
              x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl,
              x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
              d8_eq := hcsScAll.d8_eq, d9_eq := hcsScAll.d9_eq, d10_eq := hcsScAll.d10_eq, d11_eq := hcsScAll.d11_eq,
              d12_eq := hcsScAll.d12_eq, d13_eq := hcsScAll.d13_eq, d14_eq := hcsScAll.d14_eq, d15_eq := hcsScAll.d15_eq })
      · have hIsMin : (scanexpPure (bs.drop (baseCons + stCons)) pok).1 = 0x8000000000000000#64 := by
          rw [← hExpRet]; simpa using hExpOk
        simp only [hIsMin, ↓reduceIte]
        sym_branch hPokNz
        · have hPokNe0 : pok ≠ 0#32 := by rw [← hx20]; simpa using hPokNz
          simp only [ne_eq, hPokNe0, not_false_eq_true, ↓reduceIte]
          sym_bind_regs rbScU
          exact Reaches.mono_pre (by sep_frame)
            (hAt6bc (stCons + (scanexpPure (bs.drop (baseCons + stCons)) pok).2) (by omega) rbScU
              rfl rfl hx21 hx22 hx24 hx26 hx27
              { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
                x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl,
                x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
                d8_eq := hcsScAll.d8_eq, d9_eq := hcsScAll.d9_eq, d10_eq := hcsScAll.d10_eq, d11_eq := hcsScAll.d11_eq,
                d12_eq := hcsScAll.d12_eq, d13_eq := hcsScAll.d13_eq, d14_eq := hcsScAll.d14_eq, d15_eq := hcsScAll.d15_eq })
        · have hPokEq0 : pok = 0#32 := by rw [← hx20]; simpa using hPokNz
          subst hPokEq0
          simp only [ne_eq, not_true_eq_false, ↓reduceIte]
          sym_steps 4
          have hShCtx : (CodeAtomLoaded floatscanAtom pl ∗ hexRodataPts pl ∗ C.ctx ∗ ctxSh) ⊢ ctxSh := by sep_perm
          sym_call (AbiCallOk.mono_ctx hShCtx (hShlim (baseCons + (stCons + (scanexpPure (bs.drop (baseCons + stCons)) 0#32).2))))
          have hcsSh : CalleeSavedPreserved _ rb_ret := hcs
          sym_steps 4
          sep_apply (stackFrame_ptsTo_to_uninit_len (addr := rb0.sp - 0x80#64)
            (bs := leBytes64 rb0.x23 ++ leBytes64 rb0.x24) (len := 16) (by simp [AtomSep.Pure.leBytes64_length]))
          sep_apply (stackFrame_ptsTo_to_uninit_len (addr := rb0.sp - 0x70#64)
            (bs := leBytes64 rb0.x25 ++ leBytes64 rb0.x26) (len := 16) (by simp [AtomSep.Pure.leBytes64_length]))
          sep_apply (stackFrame_ptsTo_to_uninit_len (addr := rb0.sp - 0x40#64)
            (bs := leBytes128 0#128) (len := 16) (by simp))
          have hJoin32 : ptsToUninit (rb0.sp - 0x80#64) 16 ∗ ptsToUninit (rb0.sp - 0x70#64) 16 =
              ptsToUninit (rb0.sp - 0x80#64) 32 := by
            have h := ptsToUninit_split (rb0.sp - 0x80#64) 16 16 (by bv_omega)
            rw [show rb0.sp - 0x80#64 + BitVec.ofNat 64 16 = rb0.sp - 0x70#64 by bv_omega] at h
            exact h.symm
          have hJoin80 : ptsToUninit (rb0.sp - 0x50#64) 16 ∗ ptsToUninit (rb0.sp - 0x40#64) 16 ∗
              ptsToUninit (rb0.sp - 0x30#64) 48 = ptsToUninit (rb0.sp - 0x50#64) 80 := by
            have h1 := ptsToUninit_split (rb0.sp - 0x50#64) 16 64 (by bv_omega)
            have h2 := ptsToUninit_split (rb0.sp - 0x40#64) 16 48 (by bv_omega)
            rw [show rb0.sp - 0x50#64 + BitVec.ofNat 64 16 = rb0.sp - 0x40#64 by bv_omega] at h1
            rw [show rb0.sp - 0x40#64 + BitVec.ofNat 64 16 = rb0.sp - 0x30#64 by bv_omega] at h2
            rw [h1, h2]
          sym_bind_regs rb234
          have hPc234 : pl.atomAddr floatscanAtom.id + 0x234#64 = pl.symAddr "__floatscan" + 0x234#64 := by rw [hSym]
          rw [hPc234]
          exact Reaches.mono_pre (by unfold floatscanCodeOnlyCtx; rw [← hJoin32, ← hJoin80]; sep_frame)
            (Reaches.mono_post (fun _ => sepConj_mono (Entails.refl _) (sepExists_mono fun _ => by
              unfold hexPostPred; simp only [↓reduceIte, Option.getD]; sep_frame))
            (floatscan_ret_234_ok onExit pl hPl rb0 rb234 0#128 hsp0 hsp_le
              rfl rfl
              { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
                x23_eq := by dsimp only [rb234]; first | rfl | exact word64_pair_lo_fh _ _,
                x24_eq := by dsimp only [rb234]; first | rfl | exact word64_pair_hi_fh _ _,
                x25_eq := by dsimp only [rb234]; first | rfl | exact word64_pair_lo_fh _ _,
                x26_eq := by dsimp only [rb234]; first | rfl | exact word64_pair_hi_fh _ _,
                x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
                d8_eq := hcsSh.d8_eq.trans hcsScAll.d8_eq, d9_eq := hcsSh.d9_eq.trans hcsScAll.d9_eq,
                d10_eq := hcsSh.d10_eq.trans hcsScAll.d10_eq, d11_eq := hcsSh.d11_eq.trans hcsScAll.d11_eq,
                d12_eq := hcsSh.d12_eq.trans hcsScAll.d12_eq, d13_eq := hcsSh.d13_eq.trans hcsScAll.d13_eq,
                d14_eq := hcsSh.d14_eq.trans hcsScAll.d14_eq, d15_eq := hcsSh.d15_eq.trans hcsScAll.d15_eq }
              cap (ptsTo rpos dqBuf bs ∗ tpidrOwn .discarded tp ∗
                ptsTo (tp - 0xa4#64) .full (leBytes32 oldErrno) ∗ QSh ∗ P)))
    · have hPNe : (cLast ||| 0x20#8) ≠ 0x70#8 := by
        intro heq
        rw [hx0', heq] at hIsP
        exact absurd hIsP (by decide)
      simp only [hPNe, ↓reduceIte]
      sym_bind_regs rbU0
      exact Reaches.mono_pre (by sep_frame)
        (hAt6bc stCons hConsGe rbU0 rfl rfl hx21 hx22 hx24 hx26 hx27
          { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
            x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl,
            x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
            d8_eq := hcs.d8_eq, d9_eq := hcs.d9_eq, d10_eq := hcs.d10_eq, d11_eq := hcs.d11_eq,
            d12_eq := hcs.d12_eq, d13_eq := hcs.d13_eq, d14_eq := hcs.d14_eq, d15_eq := hcs.d15_eq })

/-- Public entry at `+06b4` for `FloatscanHexParse.lean` using `pl.symAddr "__floatscan"` and `floatscanHexCodeCtx`. -/
public theorem floatscan_hex_post_6b4_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ops : F128Ops} {addStk subStk mulStk shStk : Nat} {ctxSh : SepProp} [SepPersistent ctxSh]
    (hPl : FloatscanHexPlacement pl)
    (C : FloatscanHexCallees onExit pl ops addStk subStk mulStk)
    (f rpos shend shlim tp : BitVec 64) (dqBuf dqShend dqShlim : Dfrac)
    (bs : List (BitVec 8)) (bits emin sign pok : BitVec 32) (oldErrno : BitVec 32)
    (hEmin : -17000 ≤ emin.toInt ∧ emin.toInt ≤ 0)
    (hshlim : shlim.msb = false)
    (hbd : rpos.toNat + bs.length ≤ 2 ^ 64)
    (hNoShend : ∀ i < bs.length, rpos + BitVec.ofNat 64 i ≠ shend)
    (rb0 rbE : MachineRegs) (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_le : 0xb0 ≤ rb0.sp.toNat)
    (cap : Nat) (hCap : hexCalleeStk addStk subStk mulStk shStk ≤ cap)
    (PSh QSh P : SepProp)
    (hShlim : ∀ idx, AbiCallOk onExit (pl.symAddr "__shlim") ctxSh
      { stackNeed := shStk,
        pre := fun rb => ⌜rb.x0 = f ∧ rb.x1 = 0#64⌝ ∗
          ptsTo (f + 0x08#64) .full (leBytes64 (rpos + BitVec.ofNat 64 idx)) ∗
          ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
          ptsTo (f + 0xc0#64) dqShlim (leBytes64 shlim) ∗ PSh,
        post := fun _ _ => QSh })
    (baseCons stCons : Nat) (hConsGe : 1 ≤ stCons) (hConsLe : baseCons + stCons ≤ bs.length)
    (cLast : BitVec 8)
    (hZeroAfter : (cLast ||| 0x20#8) = 0x70#8 → 0#8 ∈ bs.drop (baseCons + stCons))
    (rp1 : BitVec 64) (mantSh : BitVec 32) (frac : BitVec 128)
    (from6bc : Bool) (h6bc : from6bc = true → (cLast ||| 0x20#8) ≠ 0x70#8)
    (hsp : rbE.sp = rb0.sp - 0xb0#64)
    (hx0 : from6bc = false → BitVec.truncate 32 rbE.x0 = BitVec.zeroExtend 32 (cLast ||| 0x20#8))
    (hx19 : rbE.x19 = f)
    (hx20 : BitVec.truncate 32 rbE.x20 = pok)
    (hx21 : BitVec.truncate 32 rbE.x21 = bits)
    (hx22 : BitVec.truncate 32 rbE.x22 = emin)
    (hx24 : rbE.x24 = rp1)
    (hx26 : BitVec.truncate 32 rbE.x26 = mantSh)
    (hx27 : BitVec.truncate 32 rbE.x27 = sign)
    (hcs : CalleeSavedPreserved rb0 { rbE with
      x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21, x22 := rb0.x22,
      x23 := rb0.x23, x24 := rb0.x24, x25 := rb0.x25, x26 := rb0.x26,
      x27 := rb0.x27, x28 := rb0.x28, x29 := rb0.x29, sp := rb0.sp }) :
    let bsAfter := bs.drop (baseCons + stCons)
    let (expVal, consAfter, abortShlim) :=
      if (cLast ||| 0x20#8) = 0x70#8 then
        let (e, ec) := scanexpPure bsAfter pok
        if e = 0x8000000000000000#64 then
          if pok ≠ 0#32 then (0#64, stCons + ec - 1, false)
          else (0#64, stCons + ec, true)
        else (e, stCons + ec, false)
      else (0#64, stCons - 1, false)
    let res : FloatscanResult :=
      if abortShlim then
        { retVal := 0#128, consumed := consAfter, errnoOpt := none, didResetShlim := true }
      else if mantSh = 0#32 then
        { retVal := f128SignMulF64 sign 0#64, consumed := consAfter,
          errnoOpt := none, didResetShlim := false }
      else
        let e2Init : BitVec 64 := expVal + ((rp1 - 8#64) <<< 2)
        if (-emin.toInt) < e2Init.toInt then
          let sF := f128OfInt32 sign
          { retVal := ops.mulFn (ops.mulFn sF f128LdblMax) f128LdblMax,
            consumed := consAfter, errnoOpt := some 34#32, didResetShlim := false }
        else if e2Init.toInt < emin.toInt - 226 then
          let sF := f128OfInt32 sign
          { retVal := ops.mulFn (ops.mulFn sF f128LdblMin) f128LdblMin,
            consumed := consAfter, errnoOpt := some 34#32, didResetShlim := false }
        else
          let (mantN, fracN, e2N) := floatscanHexNorm ops mantSh frac e2Init 32
          let bitsSub := e2N.toInt + 32 - emin.toInt
          let bits' : BitVec 32 :=
            if bits.toInt ≤ bitsSub then bits
            else if bitsSub < 0 then 0#32
            else BitVec.ofInt 32 bitsSub
          let roundTerm :=
            if 112 < bits'.toInt then 0#128
            else
              let r1 := f64ToF128 (scalbnF64Model 0x3ff0000000000000#64 (144#32 - bits'))
              f128Copysign r1 (f128OfInt32 sign)
          let (mantR, fracR) :=
            if bits'.toInt ≤ 31 ∧ f128CmpLe fracN 0#128 ≠ 0#32 ∧ (mantN &&& 1#32) = 0#32 then
              (mantN + 1#32, 0#128)
            else (mantN, fracN)
          let signF := f128OfInt32 sign
          let yFrac := ops.mulFn signF fracR
          let yMant := ops.mulFn (f128OfUInt32 mantR) signF
          let yFinal := ops.subFn (ops.addFn (ops.addFn yMant roundTerm) yFrac) roundTerm
          let isErr := f128CmpLe yFinal 0#128 = 0#32
          { retVal := scalbnlModel ops.mulFn yFinal (BitVec.truncate 32 e2N),
            consumed := consAfter,
            errnoOpt := if isErr then some 34#32 else none,
            didResetShlim := false }
    Reaches onExit (pl.symAddr "__floatscan" + if from6bc then 0x6bc#64 else 0x6b4#64)
      (floatscanHexCodeCtx pl ∗ C.ctx ∗ ctxSh ∗ regsOwn rbE ∗
        StackBelow (rb0.sp - 0xb0#64) cap ∗
        ptsTo (rb0.sp - 0xb0#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        ptsTo (rb0.sp - 0xa0#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
        ptsTo (rb0.sp - 0x90#64) .full (leBytes64 rb0.x21 ++ leBytes64 rb0.x22) ∗
        ptsTo (rb0.sp - 0x80#64) .full (leBytes64 rb0.x23 ++ leBytes64 rb0.x24) ∗
        ptsTo (rb0.sp - 0x70#64) .full (leBytes64 rb0.x25 ++ leBytes64 rb0.x26) ∗
        ptsTo (rb0.sp - 0x60#64) .full (leBytes64 rb0.x27 ++ leBytes64 rb0.x28) ∗
        ptsToUninit (rb0.sp - 0x50#64) 16 ∗
        ptsTo (rb0.sp - 0x40#64) .full (leBytes128 frac) ∗
        ptsToUninit (rb0.sp - 0x30#64) 48 ∗
        ptsTo (f + 0x08#64) .full (leBytes64 (rpos + BitVec.ofNat 64 (baseCons + stCons))) ∗
        ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
        ptsTo (f + 0xc0#64) dqShlim (leBytes64 shlim) ∗
        ptsTo rpos dqBuf bs ∗
        tpidrOwn .discarded tp ∗
        ptsTo (tp - 0xa4#64) .full (leBytes32 oldErrno) ∗ PSh ∗ P)
      fun pc' =>
        ⌜pc' = rb0.x30⌝ ∗
        sepExists fun rb' =>
          ⌜CalleeSavedPreserved rb0 rb' ∧ rb'.simd.v0 = res.retVal⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp (cap + 0xb0) ∗
          hexPostPred f rpos shend shlim tp dqBuf dqShend dqShlim bs oldErrno baseCons res PSh QSh P := by
  rw [hPl.1]
  exact Reaches.mono_pre (sepConj_mono (hexCodeCtx_entails_pts pl) (Entails.refl _) |>.trans (by sep_perm))
    (hex_post_6b4_ok onExit pl hPl C f rpos shend shlim tp dqBuf dqShend dqShlim bs bits emin sign pok
      oldErrno hEmin hshlim hbd hNoShend rb0 rbE hsp0 hsp_le cap hCap PSh QSh P hShlim
      baseCons stCons hConsGe hConsLe cLast hZeroAfter rp1 mantSh frac from6bc h6bc
      hsp hx0 hx19 hx20 hx21 hx22 hx24 hx26 hx27 hcs)

end VerifiedLibraries.MuslRust
